// SPDX-FileCopyrightText: 2026 Andrei Kochergin <andrei@oumuamua.dev>
// SPDX-FileCopyrightText: 2026 Oumuamua Labs <info@oumuamua.dev>
// SPDX-License-Identifier: MIT OR Apache-2.0

use heka_rt::field::Tower;
use heka_rt::kernel::{Cell, Kernel, Lowering, Operand};
use hekate_math::{Block8, Block16, Block32, Block64, Block128, Block256, Flat};

const BELOW: Lowering = Lowering::Below {
    swap: false,
    flip: false,
};

pub fn division(width: u16, y: u128, q: u128, r: u128) -> Vec<[u128; 2]> {
    let mut groups = vec![[q, 0], [r, 0]];

    let low = part(&mut groups, Lowering::Mul { checked: true }, width, q, y);

    part(&mut groups, Lowering::Add { checked: true }, width, low, r);
    part(&mut groups, BELOW, width, r, y);
    part(&mut groups, Lowering::Equal, width, y, 0);

    groups
}

pub fn scaled(width: u16, divisor: u128, q: u128, r: u128) -> Vec<[u128; 2]> {
    let mut groups = vec![[q, 0], [r, 0]];
    let mut product = None;

    for place in (0..=divisor.ilog2()).filter(|place| divisor >> place & 1 == 1) {
        let term = q << place;

        product = Some(match product {
            None => term,
            Some(sum) => part(
                &mut groups,
                Lowering::Add { checked: true },
                width,
                sum,
                term,
            ),
        });
    }

    let product = product.unwrap_or(0);

    part(
        &mut groups,
        Lowering::Add { checked: true },
        width,
        product,
        r,
    );
    part(&mut groups, BELOW, width, r, divisor);

    groups
}

pub fn coordinates(tower: Tower, flat: [u128; 2]) -> [u128; 2] {
    let low = flat[0];
    let narrow = match tower {
        Tower::B8 => u128::from(Flat::from_raw(Block8::from(low as u8)).to_tower().0),
        Tower::B16 => u128::from(Flat::from_raw(Block16::from(low as u16)).to_tower().0),
        Tower::B32 => u128::from(Flat::from_raw(Block32::from(low as u32)).to_tower().0),
        Tower::B64 => u128::from(Flat::from_raw(Block64::from(low as u64)).to_tower().0),
        Tower::B128 => Flat::from_raw(Block128::from(low)).to_tower().0,
        Tower::B256 => return Flat::from_raw(Block256(flat)).to_tower().0,
    };

    [narrow, 0]
}

fn part(groups: &mut Vec<[u128; 2]>, lowering: Lowering, width: u16, a: u128, b: u128) -> u128 {
    let word = |value| Operand {
        value: [value, 0],
        width,
        field: None,
    };

    let kernel = Kernel { lowering, width };

    let mut cells = vec![[0u128; 2]; kernel.cells().count()];
    let value = kernel.fill(&[word(a), word(b)], &mut cells).unwrap();

    for (group, cell) in kernel.cells().zip(cells) {
        groups.push(match group {
            Cell::Field(tower) => coordinates(tower, cell),
            Cell::Bits(_) => cell,
        });
    }

    value[0]
}
