// SPDX-FileCopyrightText: 2026 Andrei Kochergin <andrei@oumuamua.dev>
// SPDX-FileCopyrightText: 2026 Oumuamua Labs <info@oumuamua.dev>
// SPDX-License-Identifier: MIT OR Apache-2.0

use subtle::{ConditionallySelectable, ConstantTimeGreater};

/// Divides `x` by `y` as `width`-bit words, past 64 as 64, in time set
/// by `width` alone, zero `y` giving all-ones quotient and `x` as remainder.
pub fn words(width: u16, x: u64, y: u64) -> (u64, u64) {
    let (x, y) = (u128::from(x), u128::from(y));

    let mut quotient = 0;
    let mut remainder = 0;

    for bit in (0..width.min(64)).rev() {
        remainder = (remainder << 1) | ((x >> bit) & 1);

        let fits = !y.ct_gt(&remainder);

        remainder = u128::conditional_select(&remainder, &remainder.wrapping_sub(y), fits);
        quotient = (quotient << 1) | u128::from(fits.unwrap_u8());
    }

    (quotient as u64, remainder as u64)
}
