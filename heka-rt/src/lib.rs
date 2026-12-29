// SPDX-FileCopyrightText: 2026 Andrei Kochergin <andrei@oumuamua.dev>
// SPDX-FileCopyrightText: 2026 Oumuamua Labs <info@oumuamua.dev>
// SPDX-License-Identifier: MIT OR Apache-2.0

mod frame;

pub mod ast;
pub mod circuit;
pub mod codec;
pub mod divide;
pub mod field;
pub mod fill;
pub mod kernel;
pub mod plan;
pub mod shape;

/// Version every emitted package pins `heka-rt` to exactly, since
/// `program()` and `witness()` read files of that hkc version alone.
pub const VERSION: &str = env!("CARGO_PKG_VERSION");
