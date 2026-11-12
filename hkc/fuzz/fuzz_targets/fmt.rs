// SPDX-FileCopyrightText: 2026 Andrei Kochergin <andrei@oumuamua.dev>
// SPDX-FileCopyrightText: 2026 Oumuamua Labs <info@oumuamua.dev>
// SPDX-License-Identifier: MIT OR Apache-2.0

#![no_main]

use hkc::fmt::format;
use hkc::source::SourceMap;
use hkc::syntax::forest::Forest;
use hkc::syntax::reader::read;
use libfuzzer_sys::fuzz_target;

fuzz_target!(|bytes: &[u8]| {
    let mut sources = SourceMap::default();

    let Ok(file) = sources.load("fuzz.hk", bytes.to_vec()) else {
        return;
    };

    let mut forest = Forest::default();
    let readable = read(&mut forest, &sources, file).is_ok();

    match format(&sources, file) {
        Ok(text) => {
            assert!(readable);

            let copy = sources
                .load("formatted.hk", text.clone().into_bytes())
                .unwrap();

            assert_eq!(format(&sources, copy).unwrap(), text);
        }
        Err(diagnostic) => assert!(!readable, "{}", diagnostic.message),
    }
});
