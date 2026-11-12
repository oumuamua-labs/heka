// SPDX-FileCopyrightText: 2026 Andrei Kochergin <andrei@oumuamua.dev>
// SPDX-FileCopyrightText: 2026 Oumuamua Labs <info@oumuamua.dev>
// SPDX-License-Identifier: MIT OR Apache-2.0

#![no_main]

use hkc::eval::{Interpreter, Limits};
use hkc::source::{FileId, SourceMap};
use libfuzzer_sys::fuzz_target;

const LIMITS: Limits = Limits {
    steps: 1 << 16,
    items: 1 << 10,
    depth: 1 << 10,
    cells: 1 << 16,
};

fuzz_target!(|bytes: &[u8]| {
    let mut sources = SourceMap::default();
    let Ok(file) = sources.load("fuzz.hk", bytes.to_vec()) else {
        return;
    };

    assert_eq!(outcome(&sources, file), outcome(&sources, file));
});

fn outcome(sources: &SourceMap, file: FileId) -> String {
    let mut interp = Interpreter::new(LIMITS).unwrap();
    match interp.load(sources, file) {
        Ok(value) => match interp.print(&value) {
            Ok(text) => text,
            Err(diagnostic) => diagnostic.message,
        },
        Err(diagnostic) => diagnostic.display(sources).to_string(),
    }
}
