// SPDX-FileCopyrightText: 2026 Andrei Kochergin <andrei@oumuamua.dev>
// SPDX-FileCopyrightText: 2026 Oumuamua Labs <info@oumuamua.dev>
// SPDX-License-Identifier: MIT OR Apache-2.0

use hekate_math::{
    Block8, Block16, Block32, Block64, Block128, Block256, Flat, FlatPromote, HardwareField,
};

use super::codec::choice;

/// Reads and writes the bits a hekate-math field type holds.
pub trait Raw: HardwareField {
    fn of(limbs: Limbs) -> Self;
    fn raw(self) -> Limbs;
}

/// Bits of one field element, low 128 first, the high limb zero below `gf256`.
pub type Limbs = [u128; 2];

macro_rules! impl_raw {
    ($($block:ty),*) => {
        $(
            impl Raw for $block {
                fn of(limbs: Limbs) -> Self {
                    Self::from(limbs[0])
                }

                fn raw(self) -> Limbs {
                    [u128::from(self.0), 0]
                }
            }
        )*
    };
}

impl_raw!(Block8, Block16, Block32, Block64, Block128);

impl Raw for Block256 {
    fn of(limbs: Limbs) -> Self {
        Self(limbs)
    }

    fn raw(self) -> Limbs {
        self.0
    }
}

/// The fields of the binary tower, by their degree.
#[derive(Clone, Copy, Debug, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub enum Tower {
    /// GF(2^8), hekate-math's `Block8`.
    B8,

    /// GF(2^16), hekate-math's `Block16`.
    B16,

    /// GF(2^32), hekate-math's `Block32`.
    B32,

    /// GF(2^64), hekate-math's `Block64`.
    B64,

    /// GF(2^128), hekate-math's `Block128`.
    B128,

    /// GF(2^256), hekate-math's `Block256`.
    B256,
}

impl Tower {
    pub fn bits(self) -> u32 {
        match self {
            Self::B8 => 8,
            Self::B16 => 16,
            Self::B32 => 32,
            Self::B64 => 64,
            Self::B128 => 128,
            Self::B256 => 256,
        }
    }

    pub fn limbs(self) -> u32 {
        match self {
            Self::B8 | Self::B16 | Self::B32 | Self::B64 | Self::B128 => 1,
            Self::B256 => 2,
        }
    }

    pub fn name(self) -> &'static str {
        match self {
            Self::B8 => "gf8",
            Self::B16 => "gf16",
            Self::B32 => "gf32",
            Self::B64 => "gf64",
            Self::B128 => "gf128",
            Self::B256 => "gf256",
        }
    }
}

choice!(Tower { 0 => B8, 1 => B16, 2 => B32, 3 => B64, 4 => B128, 5 => B256 });

pub fn flat(tower: Tower, coordinates: Limbs) -> Limbs {
    match tower {
        Tower::B8 => to_flat::<Block8>(coordinates),
        Tower::B16 => to_flat::<Block16>(coordinates),
        Tower::B32 => to_flat::<Block32>(coordinates),
        Tower::B64 => to_flat::<Block64>(coordinates),
        Tower::B128 => to_flat::<Block128>(coordinates),
        Tower::B256 => to_flat::<Block256>(coordinates),
    }
}

pub fn coordinates(tower: Tower, flat: Limbs) -> Limbs {
    match tower {
        Tower::B8 => to_tower::<Block8>(flat),
        Tower::B16 => to_tower::<Block16>(flat),
        Tower::B32 => to_tower::<Block32>(flat),
        Tower::B64 => to_tower::<Block64>(flat),
        Tower::B128 => to_tower::<Block128>(flat),
        Tower::B256 => to_tower::<Block256>(flat),
    }
}

pub fn mul(tower: Tower, a: Limbs, b: Limbs) -> Limbs {
    match tower {
        Tower::B8 => flat_mul::<Block8>(a, b),
        Tower::B16 => flat_mul::<Block16>(a, b),
        Tower::B32 => flat_mul::<Block32>(a, b),
        Tower::B64 => flat_mul::<Block64>(a, b),
        Tower::B128 => flat_mul::<Block128>(a, b),
        Tower::B256 => flat_mul::<Block256>(a, b),
    }
}

pub fn invert(tower: Tower, flat: Limbs) -> Limbs {
    match tower {
        Tower::B8 => flat_invert::<Block8>(flat),
        Tower::B16 => flat_invert::<Block16>(flat),
        Tower::B32 => flat_invert::<Block32>(flat),
        Tower::B64 => flat_invert::<Block64>(flat),
        Tower::B128 => flat_invert::<Block128>(flat),
        Tower::B256 => flat_invert::<Block256>(flat),
    }
}

/// Takes the square root of flat element `flat`, `x^(2^(k-1))`
/// in `gf(2^k)`, by `k - 1` squarings set by `tower` alone.
pub fn root(tower: Tower, flat: Limbs) -> Limbs {
    let mut root = flat;
    for _ in 1..tower.bits() {
        root = mul(tower, root, root);
    }

    root
}

/// Embeds flat element `flat` of `from` into the flat basis
/// of `to`, none where `to` is narrower than `from`.
pub fn promote(from: Tower, to: Tower, flat: Limbs) -> Option<Limbs> {
    let promoted = match (from, to) {
        (Tower::B8, Tower::B8)
        | (Tower::B16, Tower::B16)
        | (Tower::B32, Tower::B32)
        | (Tower::B64, Tower::B64)
        | (Tower::B128, Tower::B128)
        | (Tower::B256, Tower::B256) => flat,
        (Tower::B8, Tower::B16) => flat_promote::<Block8, Block16>(flat),
        (Tower::B8, Tower::B32) => flat_promote::<Block8, Block32>(flat),
        (Tower::B8, Tower::B64) => flat_promote::<Block8, Block64>(flat),
        (Tower::B8, Tower::B128) => flat_promote::<Block8, Block128>(flat),
        (Tower::B8, Tower::B256) => flat_promote::<Block8, Block256>(flat),
        (Tower::B16, Tower::B32) => flat_promote::<Block16, Block32>(flat),
        (Tower::B16, Tower::B64) => flat_promote::<Block16, Block64>(flat),
        (Tower::B16, Tower::B128) => flat_promote::<Block16, Block128>(flat),
        (Tower::B16, Tower::B256) => flat_promote::<Block16, Block256>(flat),
        (Tower::B32, Tower::B64) => flat_promote::<Block32, Block64>(flat),
        (Tower::B32, Tower::B128) => flat_promote::<Block32, Block128>(flat),
        (Tower::B32, Tower::B256) => flat_promote::<Block32, Block256>(flat),
        (Tower::B64, Tower::B128) => flat_promote::<Block64, Block128>(flat),
        (Tower::B64, Tower::B256) => flat_promote::<Block64, Block256>(flat),
        (Tower::B128, Tower::B256) => flat_promote::<Block128, Block256>(flat),
        (Tower::B16, Tower::B8)
        | (Tower::B32, Tower::B8 | Tower::B16)
        | (Tower::B64, Tower::B8 | Tower::B16 | Tower::B32)
        | (Tower::B128, Tower::B8 | Tower::B16 | Tower::B32 | Tower::B64)
        | (Tower::B256, Tower::B8 | Tower::B16 | Tower::B32 | Tower::B64 | Tower::B128) => {
            return None;
        }
    };

    Some(promoted)
}

/// Gives coordinates whose bit `place` alone is set.
///
/// # Panics
/// Place past bit 255.
pub fn bit(place: usize) -> Limbs {
    let mut limbs = [0; 2];
    limbs[place / 128] = 1 << (place % 128);

    limbs
}

/// Reads `width` bits, at most 128, of `limbs` from bit `at` on.
///
/// # Panics
/// Bits past 255.
pub fn bits(limbs: Limbs, at: u32, width: u32) -> u128 {
    let (limb, shift) = ((at / 128) as usize, at % 128);

    let shifted = match shift + width > 128 {
        true => (limbs[limb] >> shift) | (limbs[limb + 1] << (128 - shift)),
        false => limbs[limb] >> shift,
    };

    match width {
        0 => 0,
        128.. => shifted,
        _ => shifted & ((1u128 << width) - 1),
    }
}

/// ORs `width` bits of `chunk`, at most 128, into `limbs` from bit `at` on.
///
/// # Panics
/// Bits past 255.
pub fn place(limbs: &mut Limbs, chunk: u128, at: u32, width: u32) {
    let (limb, shift) = ((at / 128) as usize, at % 128);

    limbs[limb] |= chunk << shift;

    if shift + width > 128 {
        limbs[limb + 1] |= chunk >> (128 - shift);
    }
}

/// Reads bit `at` of the tower coordinates of flat element `flat`.
pub fn tower_bit(tower: Tower, flat: Limbs, at: u32) -> u128 {
    match tower {
        Tower::B8 => flat_tower_bit::<Block8>(flat, at),
        Tower::B16 => flat_tower_bit::<Block16>(flat, at),
        Tower::B32 => flat_tower_bit::<Block32>(flat, at),
        Tower::B64 => flat_tower_bit::<Block64>(flat, at),
        Tower::B128 => flat_tower_bit::<Block128>(flat, at),
        Tower::B256 => flat_tower_bit::<Block256>(flat, at),
    }
}

fn to_flat<F: Raw>(coordinates: Limbs) -> Limbs {
    F::of(coordinates).to_hardware().into_raw().raw()
}

fn to_tower<F: Raw>(flat: Limbs) -> Limbs {
    Flat::from_raw(F::of(flat)).to_tower().raw()
}

fn flat_mul<F: Raw>(a: Limbs, b: Limbs) -> Limbs {
    (Flat::from_raw(F::of(a)) * Flat::from_raw(F::of(b)))
        .into_raw()
        .raw()
}

fn flat_invert<F: Raw>(flat: Limbs) -> Limbs {
    Flat::from_raw(F::of(flat))
        .to_tower()
        .invert()
        .to_hardware()
        .into_raw()
        .raw()
}

fn flat_promote<F: Raw, T: Raw + FlatPromote<F>>(flat: Limbs) -> Limbs {
    T::promote_flat(Flat::from_raw(F::of(flat)))
        .into_raw()
        .raw()
}

fn flat_tower_bit<F: Raw>(flat: Limbs, at: u32) -> u128 {
    u128::from(F::tower_bit_from_hardware(
        Flat::from_raw(F::of(flat)),
        at as usize,
    ))
}
