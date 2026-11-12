// SPDX-FileCopyrightText: 2026 Andrei Kochergin <andrei@oumuamua.dev>
// SPDX-FileCopyrightText: 2026 Oumuamua Labs <info@oumuamua.dev>
// SPDX-License-Identifier: MIT OR Apache-2.0

use hkc::eval::{Interpreter, Limits};
use hkc::source::SourceMap;
use proptest::prelude::*;

const BLAKE3: &str = include_str!("programs/chiplets/blake3.hk");
const KECCAK: &str = include_str!("programs/bench/keccak.hk");

const CHUNK_START_END_ROOT: u32 = 11;

const ZERO_STATE_PERMUTED: [u64; 25] = [
    0xF1258F7940E1DDE7,
    0x84D5CCF933C0478A,
    0xD598261EA65AA9EE,
    0xBD1547306F80494D,
    0x8B284E056253D057,
    0xFF97A42D7F8E6FD4,
    0x90FEE5A0A44647C4,
    0x8C5BDA0CD6192E76,
    0xAD30A6F71B19059C,
    0x30935AB7D08FFC64,
    0xEB5AA93F2317D635,
    0xA9A6E6260D712103,
    0x81A57C16DBCF555F,
    0x43B831CD0347C826,
    0x01F22F1A11A5569F,
    0x05E5635A21D9AE61,
    0x64BEFEF28CC970F2,
    0x613670957BC46611,
    0xB87C5A554FD00ECB,
    0x8C3EE88A1CCF32C8,
    0x940C7922AE3A2614,
    0x1841F924A2C509E4,
    0x16F53526E70465C2,
    0x75F644E97F30A13B,
    0xEAF1FF7B5CECA249,
];

fn words(program: &str, call: &str) -> Vec<u64> {
    let mut sources = SourceMap::default();
    let mut interp = Interpreter::new(Limits::default()).unwrap();

    let text = format!("{program}\n{call}");
    let file = sources.load("test.hk", text.into_bytes()).unwrap();

    let value = interp
        .load(&sources, file)
        .unwrap_or_else(|diagnostic| panic!("{}", diagnostic.display(&sources)));

    value
        .items()
        .unwrap()
        .iter()
        .map(|item| item.word().unwrap().1)
        .collect()
}

fn compress(message: &[u8]) -> Vec<u8> {
    let mut block = [0u8; 64];
    block[..message.len()].copy_from_slice(message);

    let block: Vec<String> = block
        .chunks(4)
        .map(|chunk| u32::from_le_bytes(chunk.try_into().unwrap()).to_string())
        .collect();

    let call = format!(
        "(vec (take 8 (compress IV [{}] 0 {} {CHUNK_START_END_ROOT})))",
        block.join(" "),
        message.len()
    );

    words(BLAKE3, &call)
        .iter()
        .flat_map(|&word| (word as u32).to_le_bytes())
        .collect()
}

fn keccak_twin(state: &[u64; 25]) -> Vec<u64> {
    let lanes: Vec<String> = state.iter().map(u64::to_string).collect();

    words(KECCAK, &format!("(keccak-f [{}])", lanes.join(" ")))
}

fn keccak_reference(mut state: [u64; 25]) -> [u64; 25] {
    keccak::Keccak::new().with_f1600(|f1600| f1600(&mut state));

    state
}

#[test]
fn keccak_twin_maps_zero_state_to_fips_202_vector() {
    assert_eq!(keccak_twin(&[0; 25]), ZERO_STATE_PERMUTED);
}

proptest! {
    #![proptest_config(ProptestConfig::with_cases(32))]

    #[test]
    fn blake3_compression_matches_reference(message in prop::collection::vec(any::<u8>(), 0..=64)) {
        prop_assert_eq!(compress(&message), blake3::hash(&message).as_bytes().to_vec());
    }

    #[test]
    fn keccak_twin_matches_reference_permutation(state in prop::array::uniform25(any::<u64>())) {
        prop_assert_eq!(keccak_twin(&state), keccak_reference(state).to_vec());
    }
}
