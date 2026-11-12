// SPDX-FileCopyrightText: 2026 Andrei Kochergin <andrei@oumuamua.dev>
// SPDX-FileCopyrightText: 2026 Oumuamua Labs <info@oumuamua.dev>
// SPDX-License-Identifier: MIT OR Apache-2.0

#![no_main]

use std::fmt::Write as _;

use hkc::source::SourceMap;
use hkc::syntax::forest::Forest;
use hkc::syntax::reader::read;
use libfuzzer_sys::fuzz_target;

fuzz_target!(|bytes: &[u8]| {
    let mut sources = SourceMap::default();
    let mut forest = Forest::default();

    let Ok(file) = sources.load("fuzz.hk", bytes.to_vec()) else {
        return;
    };
    let Ok(forms) = read(&mut forest, &sources, file) else {
        return;
    };

    let mut printed = String::new();

    for &form in &forms {
        writeln!(printed, "{}", forest.display(form)).unwrap();
    }

    let copy = sources.load("printed.hk", printed.into_bytes()).unwrap();
    let again = read(&mut forest, &sources, copy).unwrap();

    assert_eq!(again.len(), forms.len());
    assert!(
        forms
            .iter()
            .zip(&again)
            .all(|(&form, &copy)| forest.equal(form, copy))
    );
});
