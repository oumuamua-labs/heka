// SPDX-FileCopyrightText: 2026 Andrei Kochergin <andrei@oumuamua.dev>
// SPDX-FileCopyrightText: 2026 Oumuamua Labs <info@oumuamua.dev>
// SPDX-License-Identifier: MIT OR Apache-2.0

use std::borrow::Cow;
use std::ops::Range;

use super::field::{Limbs, Tower};

/// Type of one fixed column's values, as `Store` packs them.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub(crate) enum Pack {
    /// Bit, 64 to each `u64`.
    Bit,

    /// Word of up to 64 bits, one `u64` each.
    Word,

    /// Element of this field, one `u128` each, two for `gf256`.
    Field(Tower),
}

/// Values of every fixed column, packed by type. Bits take one bit each,
/// words one `u64`, field elements one `u128` and `gf256` two, low first.
#[derive(Debug, Default, PartialEq, Eq)]
pub(crate) struct Store<'s> {
    bits: Cow<'s, [u64]>,
    bit_count: u32,
    words: Cow<'s, [u64]>,
    fields: Cow<'s, [u128]>,
    wides: Cow<'s, [Limbs]>,
}

impl<'s> Store<'s> {
    pub(crate) fn push(&mut self, pack: Pack, value: Limbs) -> u32 {
        match pack {
            Pack::Bit => {
                let at = self.bit_count;
                let bits = self.bits.to_mut();

                if at.is_multiple_of(64) {
                    bits.push(0);
                }

                if value[0] != 0 {
                    bits[(at / 64) as usize] |= 1 << (at % 64);
                }

                self.bit_count += 1;

                at
            }
            Pack::Field(Tower::B256) => {
                let wides = self.wides.to_mut();

                wides.push(value);

                wides.len() as u32 - 1
            }
            Pack::Field(_) => {
                let fields = self.fields.to_mut();

                fields.push(value[0]);

                fields.len() as u32 - 1
            }
            Pack::Word => {
                let words = self.words.to_mut();

                words.push(value[0] as u64);

                words.len() as u32 - 1
            }
        }
    }

    pub(crate) fn get(&self, pack: Pack, at: u32) -> Limbs {
        match pack {
            Pack::Bit => [
                u128::from((self.bits[(at / 64) as usize] >> (at % 64)) & 1),
                0,
            ],
            Pack::Field(Tower::B256) => self.wides[at as usize],
            Pack::Field(_) => [self.fields[at as usize], 0],
            Pack::Word => [u128::from(self.words[at as usize]), 0],
        }
    }

    pub(crate) fn len(&self, pack: Pack) -> u32 {
        match pack {
            Pack::Bit => self.bit_count,
            Pack::Field(Tower::B256) => self.wides.len() as u32,
            Pack::Field(_) => self.fields.len() as u32,
            Pack::Word => self.words.len() as u32,
        }
    }

    pub(crate) fn truncate(&mut self, pack: Pack, len: u32) {
        match pack {
            Pack::Bit => {
                self.bit_count = len;

                let bits = self.bits.to_mut();

                bits.truncate(len.div_ceil(64) as usize);

                if let Some(last) = bits.last_mut()
                    && !len.is_multiple_of(64)
                {
                    *last &= (1 << (len % 64)) - 1;
                }
            }
            Pack::Field(Tower::B256) => self.wides.to_mut().truncate(len as usize),
            Pack::Field(_) => self.fields.to_mut().truncate(len as usize),
            Pack::Word => self.words.to_mut().truncate(len as usize),
        }
    }

    pub(crate) fn same(&self, pack: Pack, a: (u32, u32), b: (u32, u32)) -> bool {
        a.1 == b.1 && (0..a.1).all(|at| self.get(pack, a.0 + at) == self.get(pack, b.0 + at))
    }

    /// Lends the values of this store to a store of the borrow's lifetime.
    pub(crate) fn view(&self) -> Store<'_> {
        Store::borrowed(
            &self.bits,
            self.bit_count,
            &self.words,
            &self.fields,
            &self.wides,
        )
    }

    /// Builds store over borrowed values, `bit_count` of them
    /// bits, as emitted plans hold their stores in constants.
    pub(crate) const fn borrowed(
        bits: &'s [u64],
        bit_count: u32,
        words: &'s [u64],
        fields: &'s [u128],
        wides: &'s [Limbs],
    ) -> Self {
        Self {
            bits: Cow::Borrowed(bits),
            bit_count,
            words: Cow::Borrowed(words),
            fields: Cow::Borrowed(fields),
            wides: Cow::Borrowed(wides),
        }
    }
}

/// The values of each fixed column over its loop's rows, counted from
/// the loop's first row. Each range is one run of values in the store.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub(crate) enum Shape {
    /// `values[(row - origin) % stride]` on rows
    /// `[origin, origin + stride·count)`, zero elsewhere.
    Cadence {
        stride: u32,
        count: u32,
        origin: u32,
        values: (u32, u32),
    },

    /// Disjoint runs of one value each, given as
    /// `(origin, count)` pairs with one value per run.
    Segments {
        runs: (u32, u32),
        values: (u32, u32),
    },

    /// Value on each of few rows, zero elsewhere.
    Sparse {
        rows: (u32, u32),
        values: (u32, u32),
    },

    /// Value on every row.
    Dense((u32, u32)),
}

impl Shape {
    /// Reads the value the shape holds on row `row`, zero on each row it gives none.
    pub(crate) fn at(
        self,
        pack: Pack,
        (store, runs, rows): (&Store, &[(u32, u32)], &[u32]),
        row: u32,
    ) -> Limbs {
        match self {
            Self::Cadence {
                stride,
                count,
                origin,
                values,
            } => match row.checked_sub(origin) {
                Some(offset) if offset / stride < count => {
                    store.get(pack, values.0 + offset % stride)
                }
                _ => [0, 0],
            },
            Self::Segments { runs: at, values } => {
                let runs = &runs[range(at)];
                let after = runs.partition_point(|&(origin, _)| origin <= row);

                match after.checked_sub(1) {
                    Some(at) if row - runs[at].0 < runs[at].1 => {
                        store.get(pack, values.0 + at as u32)
                    }
                    _ => [0, 0],
                }
            }
            Self::Sparse { rows: at, values } => match rows[range(at)].binary_search(&row) {
                Ok(at) => store.get(pack, values.0 + at as u32),
                Err(_) => [0, 0],
            },
            Self::Dense(values) if row < values.1 => store.get(pack, values.0 + row),
            Self::Dense(_) => [0, 0],
        }
    }

    /// Tells whether the shape pairs each stride row, run or row with
    /// one value, its runs and rows ascending apart below `u32::MAX`.
    pub(crate) fn well_formed(self, runs: &[(u32, u32)], rows: &[u32]) -> bool {
        match self {
            Self::Cadence {
                stride,
                count,
                origin,
                values,
            } => {
                let end = u64::from(origin) + u64::from(stride) * u64::from(count);

                stride > 0 && values.1 == stride && end <= u64::from(u32::MAX)
            }
            Self::Segments { runs: at, values } => {
                let runs = &runs[range(at)];

                values.1 == at.1
                    && runs
                        .iter()
                        .all(|&(origin, count)| count > 0 && origin.checked_add(count).is_some())
                    && runs
                        .windows(2)
                        .all(|pair| pair[0].0 + pair[0].1 <= pair[1].0)
            }
            Self::Sparse { rows: at, values } => {
                values.1 == at.1 && rows[range(at)].windows(2).all(|pair| pair[0] < pair[1])
            }
            Self::Dense(_) => true,
        }
    }

    /// Counts the rows on which the shape of bit column holds 1.
    pub(crate) fn ones(self, store: &Store, pack: Pack, runs: &[(u32, u32)]) -> u64 {
        let sum = |(start, len): (u32, u32)| {
            (start..start + len)
                .map(|at| store.get(pack, at)[0] as u64)
                .sum::<u64>()
        };

        match self {
            Self::Cadence { count, values, .. } => u64::from(count) * sum(values),
            Self::Segments { runs: at, values } => runs[range(at)]
                .iter()
                .zip(values.0..)
                .map(|(&(_, count), at)| u64::from(count) * store.get(pack, at)[0] as u64)
                .sum(),
            Self::Sparse { values, .. } | Self::Dense(values) => sum(values),
        }
    }
}

/// What each fixed column settles to when its loop ends.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub(crate) enum Settled {
    /// The one value it takes on every row.
    Constant(Limbs),

    /// Its shape.
    Shaped(Shape),
}

pub(crate) fn range((start, len): (u32, u32)) -> Range<usize> {
    start as usize..(start + len) as usize
}
