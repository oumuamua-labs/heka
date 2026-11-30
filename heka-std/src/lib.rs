// SPDX-FileCopyrightText: 2026 Andrei Kochergin <andrei@oumuamua.dev>
// SPDX-FileCopyrightText: 2026 Oumuamua Labs <info@oumuamua.dev>
// SPDX-License-Identifier: MIT OR Apache-2.0

pub mod keccak;

use hekate_core::errors;
use hekate_core::trace::{ColumnTrace, TraceCompatibleField};
use hekate_math::{HardwareField, PackableField, TowerField};
use hekate_program::chiplet::ChipletDef;
use hekate_program::permutation::Service;

/// Hekate chiplet Heka bindings call through `defnative`,
/// each call's leaves words in `[u128; 2]`, low limb first.
pub trait NativeChiplet {
    /// Rust path the binding's `{:rust ..}` names.
    const PATH: &'static str;

    /// Call shape the chiplet serves its hosts in.
    const PROTOCOL: Protocol;

    /// Rows one call takes in the chiplet's table.
    const BLOCK: usize;

    /// Widths in bits of one call's argument words.
    const ARGS: &'static [u8];

    /// Widths in bits of one call's result words.
    const RESULTS: &'static [u8];

    /// Tables `defs` builds and `traces` fills, one trace per table.
    const TABLES: usize;

    /// Gives the bus hosts request on, as the chiplet answers it.
    fn service() -> Service;

    /// Writes one call's results from its arguments.
    ///
    /// # Errors
    /// Leaves other in count or width than `ARGS` and `RESULTS`.
    fn call(args: &[[u128; 2]], results: &mut [[u128; 2]]) -> errors::Result<()>;

    /// Builds the chiplet's tables for `calls` in `rows`.
    ///
    /// # Errors
    /// Rows other than power of two, or fewer than the calls take.
    fn defs<F>(rows: usize, calls: usize) -> errors::Result<Vec<ChipletDef<F>>>
    where
        F: TowerField + TraceCompatibleField + PackableField + HardwareField + 'static,
        <F as PackableField>::Packed: Copy + Send + Sync;

    /// Fills the chiplet's traces in `rows`
    /// from every call's arguments, in block order.
    ///
    /// # Errors
    /// Rows other than power of two, arguments other
    /// than whole calls, or more calls than `rows` holds.
    fn traces(args: &[[u128; 2]], rows: usize) -> errors::Result<Vec<ColumnTrace>>;
}

/// Version every package calling a native pins `heka-std` to
/// exactly, since `program()` attaches the tables it builds.
pub const VERSION: &str = env!("CARGO_PKG_VERSION");

/// Call shape natives serve their hosts in.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Protocol {
    /// Request then response on one ordered endpoint, two host rows per
    /// call, its arguments and results of equal widths, as Keccak serves.
    Pair,
}

/// Checks the word widths binding declares against those of native `N`.
///
/// # Errors
/// Argument or result widths other than `N::ARGS` and `N::RESULTS`.
pub fn check<N: NativeChiplet>(args: &[u8], results: &[u8]) -> errors::Result<()> {
    match args == N::ARGS && results == N::RESULTS {
        true => Ok(()),
        false => Err(errors::Error::Protocol {
            protocol: N::PATH,
            message: "binding widths differ from the native's",
        }),
    }
}
