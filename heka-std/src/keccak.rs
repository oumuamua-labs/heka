// SPDX-FileCopyrightText: 2026 Andrei Kochergin <andrei@oumuamua.dev>
// SPDX-FileCopyrightText: 2026 Oumuamua Labs <info@oumuamua.dev>
// SPDX-License-Identifier: MIT OR Apache-2.0

use hekate_core::errors;
use hekate_core::trace::{ColumnTrace, TraceCompatibleField};
use hekate_keccak::{KeccakChiplet, KeccakWitness, generate_keccak_trace};
use hekate_math::{Block64, HardwareField, PackableField, TowerField};
use hekate_program::chiplet::ChipletDef;
use hekate_program::permutation::Service;
use zeroize::{Zeroize, Zeroizing};

use crate::{NativeChiplet, Protocol};

const PATH: &str = "heka_std::keccak::F1600";

const LANES: usize = 25;

const MISCOUNT: errors::Error = errors::Error::Protocol {
    protocol: PATH,
    message: "call other than 25 lanes",
};

const WIDE: errors::Error = errors::Error::Protocol {
    protocol: PATH,
    message: "lane wider than 64 bits",
};

const ROWS: errors::Error = errors::Error::Protocol {
    protocol: PATH,
    message: "rows other than power of two",
};

const OVERFLOW: errors::Error = errors::Error::Protocol {
    protocol: PATH,
    message: "calls overflow the rows the table holds",
};

/// Keccak-f[1600] as native, hekate's `KeccakChiplet` answering its calls.
pub struct F1600;

impl NativeChiplet for F1600 {
    const PATH: &'static str = PATH;
    const PROTOCOL: Protocol = Protocol::Pair;
    const BLOCK: usize = KeccakChiplet::BLOCK_ROWS;
    const ARGS: &'static [u8] = &[64; LANES];
    const RESULTS: &'static [u8] = &[64; LANES];
    const TABLES: usize = 1;

    fn service() -> Service {
        KeccakChiplet::service()
    }

    fn call(args: &[[u128; 2]], results: &mut [[u128; 2]]) -> errors::Result<()> {
        if results.len() != LANES {
            return Err(MISCOUNT);
        }

        let mut state = lanes(args)?;
        for rc in KeccakChiplet::ROUND_CONSTANTS {
            state = KeccakWitness::keccak_f_round(state, rc);
        }

        for (result, &lane) in results.iter_mut().zip(&state) {
            *result = [u128::from(lane), 0];
        }

        state.zeroize();

        Ok(())
    }

    fn defs<F>(rows: usize, calls: usize) -> errors::Result<Vec<ChipletDef<F>>>
    where
        F: TowerField + TraceCompatibleField + PackableField + HardwareField + 'static,
        <F as PackableField>::Packed: Copy + Send + Sync,
    {
        if !rows.is_power_of_two() {
            return Err(ROWS);
        }

        if calls
            .checked_mul(Self::BLOCK)
            .is_none_or(|span| span > rows)
        {
            return Err(OVERFLOW);
        }

        let chiplet = KeccakChiplet::new(rows, calls);

        Ok(vec![ChipletDef::from_air(&chiplet)?])
    }

    fn traces(args: &[[u128; 2]], rows: usize) -> errors::Result<Vec<ColumnTrace>> {
        if !rows.is_power_of_two() {
            return Err(ROWS);
        }

        let (asked, rest) = args.as_chunks::<LANES>();

        if !rest.is_empty() {
            return Err(MISCOUNT);
        }

        let mut calls = Zeroizing::new(Vec::with_capacity(asked.len()));
        for call in asked {
            let mut state = lanes(call)?;

            calls.push(state.map(Block64::from));
            state.zeroize();
        }

        Ok(vec![generate_keccak_trace(&calls, rows)?])
    }
}

fn lanes(call: &[[u128; 2]]) -> errors::Result<[u64; LANES]> {
    if call.len() != LANES {
        return Err(MISCOUNT);
    }

    let wide = call
        .iter()
        .fold(0, |wide, &[low, high]| wide | high | (low >> 64));

    if wide != 0 {
        return Err(WIDE);
    }

    let mut state = [0; LANES];
    for (lane, &[low, _]) in state.iter_mut().zip(call) {
        *lane = low as u64;
    }

    Ok(state)
}
