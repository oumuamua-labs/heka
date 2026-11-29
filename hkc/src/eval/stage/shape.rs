// SPDX-FileCopyrightText: 2026 Andrei Kochergin <andrei@oumuamua.dev>
// SPDX-FileCopyrightText: 2026 Oumuamua Labs <info@oumuamua.dev>
// SPDX-License-Identifier: MIT OR Apache-2.0

use std::hash::{DefaultHasher, Hash, Hasher};
use std::mem;

use crate::eval::term::Scalar;
use crate::rt::field::{Limbs, Tower};
use crate::rt::shape::{Settled, Shape, Store, range};

/// The dense rows the period search tabulates. Periods up
/// to half of them are found in columns of any length.
const PERIOD_ROWS: usize = 1 << 20;

/// The 8-byte words one encoder run takes.
const RUN_WORDS: i64 = (mem::size_of::<(Limbs, u32)>() / 8) as i64;

/// The values each fixed column takes while the slice runs. It keeps runs of
/// equal values and switches to one value per row once runs stop saving space.
pub(in crate::eval) struct Encoder {
    ty: Scalar,
    rows: u32,
    runs: Vec<(Limbs, u32)>,
    cells: Option<Cells>,
}

impl Encoder {
    pub(in crate::eval) fn new(ty: Scalar) -> Self {
        Self {
            ty,
            rows: 0,
            runs: Vec::new(),
            cells: None,
        }
    }

    /// The value of the last row pushed, zero before the first.
    pub(super) fn last(&self) -> Limbs {
        match &self.cells {
            Some(cells) => cells.get(self.rows as usize - 1),
            None => self.runs.last().map_or([0, 0], |&(value, _)| value),
        }
    }

    /// Adds the value of the next row and returns how many 8-byte words
    /// the column's storage grew by, below zero where cells replace runs.
    pub(in crate::eval) fn push(&mut self, value: Limbs) -> i64 {
        self.rows += 1;

        if let Some(cells) = &mut self.cells {
            return cells.push(value);
        }

        match self.runs.last_mut() {
            Some((last, count)) if *last == value => {
                *count += 1;
                return 0;
            }
            _ => self.runs.push((value, 1)),
        }

        let held = self.runs.len() as i64 * RUN_WORDS;

        let dense = match self.ty {
            Scalar::Word(1) => i64::from(self.rows.div_ceil(64)),
            Scalar::Field(Tower::B256) => 4 * i64::from(self.rows),
            Scalar::Field(_) => 2 * i64::from(self.rows),
            _ => i64::from(self.rows),
        };

        if self.runs.len() <= 64 || held <= dense {
            return RUN_WORDS;
        }

        let mut cells = Cells::new(self.ty, self.rows as usize);
        let mut grown = 0;

        for &(value, count) in &self.runs {
            for _ in 0..count {
                grown += cells.push(value);
            }
        }

        self.runs = Vec::new();
        self.cells = Some(cells);

        grown - (held - RUN_WORDS)
    }

    /// Picks the shape the verifier evaluates at least cost, bounded
    /// at any height where bus counts emits over the column, writing
    /// its values to `store`, its runs to `runs` and its rows to `rows`.
    pub(in crate::eval) fn settle(
        self,
        counted: bool,
        store: &mut Store,
        runs: &mut Vec<(u32, u32)>,
        rows: &mut Vec<u32>,
    ) -> Settled {
        let column = Column::new(&self);

        if let Some(value) = column.constant()
            && (value == [0, 0] || !counted)
        {
            return Settled::Constant(value);
        }

        // Costs follow hekate's `FixedShape::evaluate`, two residue passes per cadence
        // class and one weight per sparse or dense row, with ties to fewest stored bits.
        let width = match self.ty {
            Scalar::Word(1) => 1,
            Scalar::Field(_) => 128,
            _ => 64,
        };

        let (nonzero, nonzero_runs) = (u64::from(column.nonzero), u64::from(column.nonzero_runs));

        let period = column.period();
        let cadence = period.map(|(stride, _, _)| {
            let stride = u64::from(stride);

            (2 * stride, stride * width)
        });

        let segments = (2 * nonzero_runs, nonzero_runs * (width + 64));
        let sparse = (nonzero, nonzero * (width + 32));
        let dense = (u64::from(self.rows), u64::from(self.rows) * width);

        let least = [
            cadence,
            Some(segments),
            Some(sparse),
            (!counted).then_some(dense),
        ]
        .into_iter()
        .flatten()
        .min()
        .unwrap_or(dense);

        let shape = match period {
            Some((stride, count, origin)) if cadence == Some(least) => {
                let start = store.len(self.ty.pack());

                let mut left = stride;

                column.walk(origin, |value| {
                    store.push(self.ty.pack(), value);
                    left -= 1;

                    left > 0
                });

                Shape::Cadence {
                    stride,
                    count,
                    origin,
                    values: (start, stride),
                }
            }
            _ if segments == least => {
                let (first_run, first_value) = (runs.len() as u32, store.len(self.ty.pack()));

                column.each_run(|origin, count, value| {
                    runs.push((origin, count));
                    store.push(self.ty.pack(), value);
                });

                Shape::Segments {
                    runs: (first_run, runs.len() as u32 - first_run),
                    values: (first_value, store.len(self.ty.pack()) - first_value),
                }
            }
            _ if sparse == least => {
                let (first_row, first_value) = (rows.len() as u32, store.len(self.ty.pack()));

                column.each_run(|origin, count, value| {
                    for row in origin..origin + count {
                        rows.push(row);
                        store.push(self.ty.pack(), value);
                    }
                });

                Shape::Sparse {
                    rows: (first_row, rows.len() as u32 - first_row),
                    values: (first_value, store.len(self.ty.pack()) - first_value),
                }
            }
            _ => {
                let start = store.len(self.ty.pack());

                column.walk(0, |value| {
                    store.push(self.ty.pack(), value);

                    true
                });

                Shape::Dense((start, self.rows))
            }
        };

        Settled::Shaped(shape)
    }
}

/// The dense values of one column, packed by its type.
enum Cells {
    /// One bit per row.
    Bits(Vec<u64>, usize),

    /// One word per row.
    Words(Vec<u64>),

    /// One flat field element per row.
    Fields(Vec<u128>),

    /// One flat `gf256` element per row.
    Wides(Vec<Limbs>),
}

impl Cells {
    fn new(ty: Scalar, rows: usize) -> Self {
        match ty {
            Scalar::Word(1) => Self::Bits(Vec::with_capacity(rows.div_ceil(64)), 0),
            Scalar::Field(Tower::B256) => Self::Wides(Vec::with_capacity(rows)),
            Scalar::Field(_) => Self::Fields(Vec::with_capacity(rows)),
            _ => Self::Words(Vec::with_capacity(rows)),
        }
    }

    fn push(&mut self, value: Limbs) -> i64 {
        match self {
            Self::Bits(bits, count) => {
                let fresh = *count % 64 == 0;

                if fresh {
                    bits.push(0);
                }

                if value[0] != 0 {
                    bits[*count / 64] |= 1 << (*count % 64);
                }

                *count += 1;

                i64::from(fresh)
            }
            Self::Words(words) => {
                words.push(value[0] as u64);

                1
            }
            Self::Fields(fields) => {
                fields.push(value[0]);

                2
            }
            Self::Wides(wides) => {
                wides.push(value);

                4
            }
        }
    }

    fn get(&self, row: usize) -> Limbs {
        match self {
            Self::Bits(bits, _) => [u128::from((bits[row / 64] >> (row % 64)) & 1), 0],
            Self::Words(words) => [u128::from(words[row]), 0],
            Self::Fields(fields) => [fields[row], 0],
            Self::Wides(wides) => wides[row],
        }
    }
}

/// Finished column read row by row, with the counts its shapes cost.
struct Column<'a> {
    encoder: &'a Encoder,
    first: u32,
    last: u32,
    nonzero: u32,
    nonzero_runs: u32,
}

impl<'a> Column<'a> {
    fn new(encoder: &'a Encoder) -> Self {
        let mut column = Self {
            encoder,
            first: u32::MAX,
            last: 0,
            nonzero: 0,
            nonzero_runs: 0,
        };

        let (mut first, mut last, mut nonzero, mut runs) = (u32::MAX, 0, 0, 0);

        column.each_run(|origin, count, _| {
            first = first.min(origin);
            last = last.max(origin + count - 1);
            nonzero += count;
            runs += 1;
        });

        column.first = first;
        column.last = last;
        column.nonzero = nonzero;
        column.nonzero_runs = runs;

        column
    }

    /// Calls `visit` on the value of each row from
    /// `from` on, in order, until it returns false.
    fn walk(&self, from: u32, mut visit: impl FnMut(Limbs) -> bool) {
        match &self.encoder.cells {
            Some(cells) => {
                for row in from..self.encoder.rows {
                    if !visit(cells.get(row as usize)) {
                        return;
                    }
                }
            }
            None => {
                let mut start = 0;
                for &(value, count) in &self.encoder.runs {
                    let end = start + count;
                    for _ in from.max(start)..end {
                        if !visit(value) {
                            return;
                        }
                    }

                    start = end;
                }
            }
        }
    }

    fn constant(&self) -> Option<Limbs> {
        let mut first = None;
        let mut equal = true;

        self.walk(0, |value| {
            let head = *first.get_or_insert(value);
            equal = value == head;

            equal
        });

        first.filter(|_| equal)
    }

    /// Calls `visit` on each maximal run of one nonzero value.
    fn each_run(&self, mut visit: impl FnMut(u32, u32, Limbs)) {
        match &self.encoder.cells {
            Some(cells) => {
                let mut row = 0;
                while row < self.encoder.rows {
                    let value = cells.get(row as usize);
                    let start = row;

                    while row < self.encoder.rows && cells.get(row as usize) == value {
                        row += 1;
                    }

                    if value != [0, 0] {
                        visit(start, row - start, value);
                    }
                }
            }
            None => {
                let mut start = 0;
                for &(value, count) in &self.encoder.runs {
                    if value != [0, 0] {
                        visit(start, count, value);
                    }

                    start += count;
                }
            }
        }
    }

    /// Returns the least stride, count and origin of the cadence that
    /// holds the column. The stride is one period of the nonzero
    /// region, and the pattern must be zero past the region's end.
    fn period(&self) -> Option<(u32, u32, u32)> {
        if self.nonzero == 0 {
            return None;
        }

        let length = (self.last - self.first + 1) as usize;

        if self.nonzero_runs == 1 && self.nonzero as usize == length {
            return Some((1, length as u32, self.first));
        }

        let stride = match &self.encoder.cells {
            Some(cells) => self.dense_stride(cells, length)?,
            None => self.run_stride(length),
        };

        self.cadence(stride, length)
            .or_else(|| self.cadence(length, length))
    }

    fn cadence(&self, stride: usize, length: usize) -> Option<(u32, u32, u32)> {
        let count = length.div_ceil(stride);
        let tail = length - stride * (count - 1);

        let mut left = stride - tail;
        let mut padded = true;

        if left > 0 {
            self.walk(self.first + tail as u32, |value| {
                padded &= value == [0, 0];
                left -= 1;

                padded && left > 0
            });
        }

        let past =
            (self.first as usize + stride * count).saturating_sub(self.encoder.rows as usize);
        let fits = past <= (stride - tail).min(self.first as usize);

        (padded && fits).then(|| (stride as u32, count as u32, self.first - past as u32))
    }

    /// Returns the least period of the nonzero region of the dense column,
    /// reading its cells in place. It tabulates the region's first rows
    /// and returns `None` where their least period fails past them.
    fn dense_stride(&self, cells: &Cells, length: usize) -> Option<usize> {
        let at = |offset: usize| cells.get(self.first as usize + offset);
        let searched = length.min(PERIOD_ROWS);

        let mut border = vec![0u32; searched];
        for offset in 1..searched {
            let mut k = border[offset - 1] as usize;
            while k > 0 && at(offset) != at(k) {
                k = border[k - 1] as usize;
            }

            if at(offset) == at(k) {
                k += 1;
            }

            border[offset] = k as u32;
        }

        let stride = searched - border[searched - 1] as usize;

        (searched..length)
            .all(|offset| at(offset) == at(offset - stride))
            .then_some(stride)
    }

    /// Returns the least period of the nonzero region of the run-length
    /// column that cadences can hold. Such periods span whole runs,
    /// and the region's last run may stop short of the run it repeats.
    fn run_stride(&self, length: usize) -> usize {
        let runs = &self.encoder.runs;

        let (Some(first), Some(last)) = (
            runs.iter().position(|&(value, _)| value != [0, 0]),
            runs.iter().rposition(|&(value, _)| value != [0, 0]),
        ) else {
            return length;
        };

        let region = &runs[first..=last];

        let Some((&tail, whole)) = region.split_last() else {
            return length;
        };

        if whole.is_empty() {
            return length;
        }

        let mut border = vec![0u32; whole.len()];
        for at in 1..whole.len() {
            let mut k = border[at - 1] as usize;
            while k > 0 && whole[at] != whole[k] {
                k = border[k - 1] as usize;
            }

            if whole[at] == whole[k] {
                k += 1;
            }

            border[at] = k as u32;
        }

        let mut k = border[whole.len() - 1] as usize;
        loop {
            let period = whole.len() - k;
            let (value, count) = region[whole.len() - period];

            if value == tail.0 && tail.1 <= count {
                return whole[..period]
                    .iter()
                    .map(|&(_, count)| count as usize)
                    .sum();
            }

            if k == 0 {
                return length;
            }

            k = border[k - 1] as usize;
        }
    }
}

/// Tells whether two shapes of columns of type `ty` hold the same values.
pub(super) fn same(
    store: &Store,
    runs: &[(u32, u32)],
    rows: &[u32],
    ty: Scalar,
    x: Shape,
    y: Shape,
) -> bool {
    match (x, y) {
        (
            Shape::Cadence {
                stride,
                count,
                origin,
                values,
            },
            Shape::Cadence {
                stride: other_stride,
                count: other_count,
                origin: other_origin,
                values: other_values,
            },
        ) => {
            (stride, count, origin) == (other_stride, other_count, other_origin)
                && store.same(ty.pack(), values, other_values)
        }
        (
            Shape::Segments { runs: a, values },
            Shape::Segments {
                runs: b,
                values: other_values,
            },
        ) => runs[range(a)] == runs[range(b)] && store.same(ty.pack(), values, other_values),
        (
            Shape::Sparse { rows: a, values },
            Shape::Sparse {
                rows: b,
                values: other_values,
            },
        ) => rows[range(a)] == rows[range(b)] && store.same(ty.pack(), values, other_values),
        (Shape::Dense(values), Shape::Dense(other_values)) => {
            store.same(ty.pack(), values, other_values)
        }
        _ => false,
    }
}

/// Hashes what `same` compares, which buckets the columns
/// each new one may share before their values are compared.
pub(super) fn key(
    store: &Store,
    runs: &[(u32, u32)],
    rows: &[u32],
    ty: Scalar,
    owner: u32,
    shape: Shape,
) -> u64 {
    let mut hasher = DefaultHasher::new();

    owner.hash(&mut hasher);

    match ty {
        Scalar::Word(width) => (0u8, u32::from(width)).hash(&mut hasher),
        Scalar::Field(tower) => (1u8, tower.bits()).hash(&mut hasher),
        Scalar::Int(var) => (2u8, var).hash(&mut hasher),
    }

    let values = match shape {
        Shape::Cadence {
            stride,
            count,
            origin,
            values,
        } => {
            (0u8, stride, count, origin).hash(&mut hasher);
            values
        }
        Shape::Segments { runs: at, values } => {
            (1u8, &runs[range(at)]).hash(&mut hasher);
            values
        }
        Shape::Sparse { rows: at, values } => {
            (2u8, &rows[range(at)]).hash(&mut hasher);
            values
        }
        Shape::Dense(values) => {
            3u8.hash(&mut hasher);
            values
        }
    };

    for at in values.0..values.0 + values.1 {
        store.get(ty.pack(), at).hash(&mut hasher);
    }

    hasher.finish()
}
