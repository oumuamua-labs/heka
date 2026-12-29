// SPDX-FileCopyrightText: 2026 Andrei Kochergin <andrei@oumuamua.dev>
// SPDX-FileCopyrightText: 2026 Oumuamua Labs <info@oumuamua.dev>
// SPDX-License-Identifier: MIT OR Apache-2.0

use std::collections::BTreeMap;

use heka_rt::field::Limbs;
use heka_rt::plan::Values;
use heka_rt::shape::{Settled, range};

use crate::eval::check::EffectKind;
use crate::eval::fault::Result;
use crate::eval::layout::fault::LayoutFault;
use crate::eval::layout::{Band, Blocks};
use crate::eval::schedule::{Height, Schedule};
use crate::eval::stage::shape::Encoder;
use crate::eval::stage::{Rows, Staged, Table};
use crate::eval::term::Scalar;

/// Blocks of one table and the row each iteration of each
/// of its loops starts on in a block, in the order staging
/// counts the rows of the loop's fixed columns.
#[derive(Debug)]
pub(in crate::eval) struct Grid {
    pub(in crate::eval) height: Height,

    first: u32,
    loops: Vec<(u32, u32, u32)>,
    starts: Vec<u32>,
    items: Vec<Item>,
    scopes: Vec<(u32, u32)>,
}

impl Grid {
    /// Lists the rows each iteration of loop `looped` starts on in one block.
    pub(in crate::eval) fn starts(&self, looped: u32) -> &[u32] {
        let (first, count, _) = self.loops[(looped - self.first) as usize];

        &self.starts[first as usize..(first + count) as usize]
    }

    pub(in crate::eval) fn new(schedule: &Schedule, table: usize) -> Self {
        let staged = schedule.staged();
        let data = staged.tables()[table];

        let mut grid = Self {
            height: schedule.height(table),
            first: data.loops.0,
            loops: Vec::with_capacity(data.loops.1 as usize),
            starts: Vec::new(),
            items: Vec::new(),
            scopes: Vec::new(),
        };

        for at in range(data.loops) {
            let looped = &staged.loops()[at];
            let index = at as u32;
            let (start, block) = (schedule.start(index), schedule.block(index));
            let first = grid.starts.len() as u32;

            match looped.parent {
                None if looped.runs > 0 => grid.run(start, block, looped.trip),
                None => {}
                Some(parent) => {
                    let (from, count, _) = grid.loops[(parent - grid.first) as usize];
                    for iteration in 0..count {
                        if marks(staged, looped.rows, iteration) {
                            let origin = grid.starts[(from + iteration) as usize];
                            grid.run(origin + start, block, looped.trip);
                        }
                    }
                }
            }

            grid.loops
                .push((first, grid.starts.len() as u32 - first, block));
        }

        grid.order(staged, &data);

        grid
    }

    /// Pushes the first and last row of each run of rows that
    /// `band` marks onto `spans`, in one block of the table.
    pub(in crate::eval) fn spans(&self, staged: &Staged, band: Band, spans: &mut Vec<(u32, u32)>) {
        match band.scope {
            None if marks(staged, band.rows, 0) => spans.push((band.from, band.to)),
            None => {}
            Some(scope) => {
                for (iteration, &origin) in self.starts(scope).iter().enumerate() {
                    if marks(staged, band.rows, iteration as u32) {
                        spans.push((origin + band.from, origin + band.to));
                    }
                }
            }
        }
    }

    /// Settles the bit column holding 1 only on the rows of sorted `spans` in
    /// each block of `run`, or of every block where `run` is none, its values
    /// written to `values`. `counted` keeps the shape one bus counts at any height.
    pub(super) fn selector(
        &self,
        spans: &[(u32, u32)],
        run: Option<Blocks>,
        counted: bool,
        values: &mut Values,
    ) -> Result<Settled> {
        let Height {
            block,
            blocks,
            height,
        } = self.height;

        let run = run.unwrap_or(Blocks {
            first: 0,
            step: 1,
            count: blocks,
        });

        let mut fill = Fill::new(Scalar::Word(1), height);
        for at in (0..run.count).map(|k| run.first + k * run.step) {
            for &(from, to) in spans {
                fill.put(at * block + from, at * block + to, [1, 0])?;
            }
        }

        Ok(fill.settle(counted, values))
    }

    /// Settles the column holding, on every row of each
    /// iteration of loop `owner`, `map` of that iteration.
    pub(super) fn fixed(
        &self,
        owner: u32,
        ty: Scalar,
        map: impl Fn(u32) -> Limbs,
        values: &mut Values,
    ) -> Result<Settled> {
        let Height {
            block,
            blocks,
            height,
        } = self.height;

        let length = self.loops[(owner - self.first) as usize].2;

        let mut fill = Fill::new(ty, height);
        for at in 0..blocks {
            for (iteration, &origin) in self.starts(owner).iter().enumerate() {
                let row = at * block + origin;
                let value = map(iteration as u32);

                fill.put(row, row + length - 1, value)?;
            }
        }

        Ok(fill.settle(false, values))
    }

    /// Settles the column holding each row of `rows` on the row it
    /// is keyed by and 0 elsewhere, its values written to `values`.
    pub(super) fn link(&self, rows: &BTreeMap<u32, u32>, values: &mut Values) -> Result<Settled> {
        let mut fill = Fill::new(Scalar::Word(32), self.height.height);
        for (&at, &row) in rows {
            fill.put(at, at, [u128::from(row), 0])?;
        }

        Ok(fill.settle(false, values))
    }

    /// Calls `emit` with each publish of the table and the iteration
    /// of its loop it runs on, in the order the evaluator runs them.
    pub(super) fn publishes(&self, staged: &Staged, emit: &mut impl FnMut(u32, u32)) {
        let mut runs = vec![0; self.loops.len()];

        self.walk(staged, None, 0, &mut runs, emit);
    }

    fn walk(
        &self,
        staged: &Staged,
        scope: Option<u32>,
        iteration: u32,
        runs: &mut [u32],
        emit: &mut impl FnMut(u32, u32),
    ) {
        let slot = scope.map_or(0, |at| at - self.first + 1);
        let (first, count) = self.scopes[slot as usize];

        for at in first..first + count {
            match self.items[at as usize] {
                Item::Effect(effect) => {
                    if marks(
                        staged,
                        staged.effects()[effect as usize].selector,
                        iteration,
                    ) {
                        emit(effect, iteration);
                    }
                }
                Item::Loop(looped) => {
                    let data = &staged.loops()[looped as usize];

                    let reached = match scope {
                        None => data.runs > 0,
                        Some(_) => marks(staged, data.rows, iteration),
                    };

                    if !reached {
                        continue;
                    }

                    let run = &mut runs[(looped - self.first) as usize];
                    let per = data.trip + 1;
                    let base = *run * per;

                    *run += 1;

                    for k in 0..per {
                        self.walk(staged, Some(looped), base + k, runs, emit);
                    }
                }
            }
        }
    }

    fn order(&mut self, staged: &Staged, table: &Table) {
        let loops = table.loops;
        for slot in 0..=loops.1 {
            let scope = slot.checked_sub(1).map(|at| loops.0 + at);
            let first = self.items.len() as u32;

            let mut effects = range(table.effects)
                .map(|at| at as u32)
                .filter(|&at| {
                    let effect = &staged.effects()[at as usize];

                    effect.owner == scope && matches!(effect.kind, EffectKind::Publish)
                })
                .peekable();

            for looped in range(loops).map(|at| at as u32) {
                let data = &staged.loops()[looped as usize];

                if data.parent != scope {
                    continue;
                }

                while let Some(&effect) = effects.peek()
                    && staged.effects()[effect as usize].at <= data.nodes.0
                {
                    self.items.push(Item::Effect(effect));
                    effects.next();
                }

                self.items.push(Item::Loop(looped));
            }

            self.items.extend(effects.map(Item::Effect));
            self.scopes.push((first, self.items.len() as u32 - first));
        }
    }

    fn run(&mut self, origin: u32, block: u32, trip: u32) {
        self.starts.extend((0..=trip).map(|k| origin + k * block));
    }
}

/// Step of one scope in the order it runs, a `publish` effect or a loop.
#[derive(Clone, Copy, Debug)]
enum Item {
    Effect(u32),
    Loop(u32),
}

/// Fixed column in progress, whose runs come in ascending
/// row order, every row never put holding zero.
struct Fill {
    encoder: Encoder,
    row: u32,
    height: u32,
}

impl Fill {
    fn new(ty: Scalar, height: u32) -> Self {
        Self {
            encoder: Encoder::new(ty),
            row: 0,
            height,
        }
    }

    fn put(&mut self, from: u32, to: u32, value: Limbs) -> Result<()> {
        if from < self.row || to >= self.height {
            return Err(LayoutFault::Rows.into());
        }

        while self.row < from {
            self.encoder.push([0, 0]);

            self.row += 1;
        }

        while self.row <= to {
            self.encoder.push(value);

            self.row += 1;
        }

        Ok(())
    }

    fn settle(mut self, counted: bool, values: &mut Values) -> Settled {
        while self.row < self.height {
            self.encoder.push([0, 0]);

            self.row += 1;
        }

        self.encoder.settle(
            counted,
            &mut values.store,
            &mut values.runs,
            &mut values.rows,
        )
    }
}

/// Tells whether `rows` marks row `row` of its loop.
pub(in crate::eval) fn marks(staged: &Staged, rows: Rows, row: u32) -> bool {
    match rows {
        Rows::Every => true,
        Rows::Marked(column) => staged.value(column, row) != [0, 0],
        Rows::Never => false,
    }
}
