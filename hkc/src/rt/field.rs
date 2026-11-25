// SPDX-FileCopyrightText: 2026 Andrei Kochergin <andrei@oumuamua.dev>
// SPDX-FileCopyrightText: 2026 Oumuamua Labs <info@oumuamua.dev>
// SPDX-License-Identifier: MIT OR Apache-2.0

use hekate_math::{Block8, Block16, Block32, Block64, Block128, Flat, FlatPromote, HardwareField};

/// Reads the bits a hekate-math field type holds,
/// the inverse of its `From<u128>`.
pub(crate) trait Raw: HardwareField {
    fn raw(self) -> u128;
}

macro_rules! impl_raw {
    ($($block:ty),*) => {
        $(
            impl Raw for $block {
                fn raw(self) -> u128 {
                    u128::from(self.0)
                }
            }
        )*
    };
}

impl_raw!(Block8, Block16, Block32, Block64, Block128);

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
}

impl Tower {
    pub fn bits(self) -> u32 {
        match self {
            Self::B8 => 8,
            Self::B16 => 16,
            Self::B32 => 32,
            Self::B64 => 64,
            Self::B128 => 128,
        }
    }

    pub(crate) fn name(self) -> &'static str {
        match self {
            Self::B8 => "gf8",
            Self::B16 => "gf16",
            Self::B32 => "gf32",
            Self::B64 => "gf64",
            Self::B128 => "gf128",
        }
    }
}

pub(crate) fn flat(tower: Tower, coordinates: u128) -> u128 {
    match tower {
        Tower::B8 => to_flat::<Block8>(coordinates),
        Tower::B16 => to_flat::<Block16>(coordinates),
        Tower::B32 => to_flat::<Block32>(coordinates),
        Tower::B64 => to_flat::<Block64>(coordinates),
        Tower::B128 => to_flat::<Block128>(coordinates),
    }
}

pub(crate) fn coordinates(tower: Tower, flat: u128) -> u128 {
    match tower {
        Tower::B8 => to_tower::<Block8>(flat),
        Tower::B16 => to_tower::<Block16>(flat),
        Tower::B32 => to_tower::<Block32>(flat),
        Tower::B64 => to_tower::<Block64>(flat),
        Tower::B128 => to_tower::<Block128>(flat),
    }
}

pub(crate) fn mul(tower: Tower, a: u128, b: u128) -> u128 {
    match tower {
        Tower::B8 => flat_mul::<Block8>(a, b),
        Tower::B16 => flat_mul::<Block16>(a, b),
        Tower::B32 => flat_mul::<Block32>(a, b),
        Tower::B64 => flat_mul::<Block64>(a, b),
        Tower::B128 => flat_mul::<Block128>(a, b),
    }
}

pub(crate) fn invert(tower: Tower, flat: u128) -> u128 {
    match tower {
        Tower::B8 => flat_invert::<Block8>(flat),
        Tower::B16 => flat_invert::<Block16>(flat),
        Tower::B32 => flat_invert::<Block32>(flat),
        Tower::B64 => flat_invert::<Block64>(flat),
        Tower::B128 => flat_invert::<Block128>(flat),
    }
}

/// Embeds flat element `flat` of `from` into the flat
/// basis of `to`, which is no narrower than `from`.
pub(crate) fn promote(from: Tower, to: Tower, flat: u128) -> u128 {
    match (from, to) {
        (Tower::B8, Tower::B16) => flat_promote::<Block8, Block16>(flat),
        (Tower::B8, Tower::B32) => flat_promote::<Block8, Block32>(flat),
        (Tower::B8, Tower::B64) => flat_promote::<Block8, Block64>(flat),
        (Tower::B8, Tower::B128) => flat_promote::<Block8, Block128>(flat),
        (Tower::B16, Tower::B32) => flat_promote::<Block16, Block32>(flat),
        (Tower::B16, Tower::B64) => flat_promote::<Block16, Block64>(flat),
        (Tower::B16, Tower::B128) => flat_promote::<Block16, Block128>(flat),
        (Tower::B32, Tower::B64) => flat_promote::<Block32, Block64>(flat),
        (Tower::B32, Tower::B128) => flat_promote::<Block32, Block128>(flat),
        (Tower::B64, Tower::B128) => flat_promote::<Block64, Block128>(flat),
        _ => flat,
    }
}

/// Reads bit `at` of the tower coordinates of flat element `flat`.
pub(crate) fn tower_bit(tower: Tower, flat: u128, at: u32) -> u128 {
    match tower {
        Tower::B8 => flat_tower_bit::<Block8>(flat, at),
        Tower::B16 => flat_tower_bit::<Block16>(flat, at),
        Tower::B32 => flat_tower_bit::<Block32>(flat, at),
        Tower::B64 => flat_tower_bit::<Block64>(flat, at),
        Tower::B128 => flat_tower_bit::<Block128>(flat, at),
    }
}

fn to_flat<F: Raw>(coordinates: u128) -> u128 {
    F::from(coordinates).to_hardware().into_raw().raw()
}

fn to_tower<F: Raw>(flat: u128) -> u128 {
    Flat::from_raw(F::from(flat)).to_tower().raw()
}

fn flat_mul<F: Raw>(a: u128, b: u128) -> u128 {
    (Flat::from_raw(F::from(a)) * Flat::from_raw(F::from(b)))
        .into_raw()
        .raw()
}

fn flat_invert<F: Raw>(flat: u128) -> u128 {
    Flat::from_raw(F::from(flat))
        .to_tower()
        .invert()
        .to_hardware()
        .into_raw()
        .raw()
}

fn flat_promote<F: Raw, T: Raw + FlatPromote<F>>(flat: u128) -> u128 {
    T::promote_flat(Flat::from_raw(F::from(flat)))
        .into_raw()
        .raw()
}

fn flat_tower_bit<F: Raw>(flat: u128, at: u32) -> u128 {
    u128::from(F::tower_bit_from_hardware(
        Flat::from_raw(F::from(flat)),
        at as usize,
    ))
}
