// SPDX-FileCopyrightText: 2026 Andrei Kochergin <andrei@oumuamua.dev>
// SPDX-FileCopyrightText: 2026 Oumuamua Labs <info@oumuamua.dev>
// SPDX-License-Identifier: MIT OR Apache-2.0

use std::iter;

use heka_rt::circuit::{self, Bus, Key};
use heka_rt::field::Tower;
use heka_rt::shape::range;
use hekate_program::permutation::Side;

use crate::eval::fault::{Error, Result};
use crate::eval::layout::{Layout, Number, Ports, Role};
use crate::eval::stage::Constant;
use crate::eval::term::{Arg, Op, Scalar};
use crate::source::Span;

use super::fault::AssemblyFault;
use super::{Placed, Sheet, intern, ordinal, whole};

/// Bus endpoints of all tables, each table's in one run.
#[derive(Debug, Default)]
pub(super) struct Buses {
    pub(super) endpoints: Vec<Endpoint>,
}

impl Buses {
    /// Records the endpoints of table `table`, one request on each
    /// service of each of its calls, one answer on each service it serves,
    /// then its binds on the main table's tape, and gives their range.
    pub(super) fn record(
        &mut self,
        layout: &Layout,
        sheets: &[Sheet],
        placed: &Placed,
        table: usize,
    ) -> Result<(u32, u32)> {
        let staged = layout.schedule().staged();
        let selection = layout.selection();
        let data = &staged.tables()[table];
        let args = staged.args();
        let first = self.endpoints.len() as u32;

        for at in range(data.calls) {
            let call = &staged.calls()[at];
            let name = &sheets[call.table as usize].name;
            let results = range(call.results).map(|node| column(layout, placed, node as u32));

            match selection.requests[at] {
                Ports::Args { args: sent, ret } => {
                    let keys = args[range(call.args)]
                        .iter()
                        .enumerate()
                        .filter(|&(at, _)| layout.schedule().keyed(call.table, at))
                        .map(|(_, &arg)| key(layout, placed, arg));

                    let span = Some(call.span);

                    self.push(
                        service(name, "args"),
                        Side::Request,
                        span,
                        sent,
                        placed,
                        keys,
                    )?;
                    self.push(
                        service(name, "ret"),
                        Side::Request,
                        span,
                        ret,
                        placed,
                        results,
                    )?;
                }
                Ports::Pair(port) => {
                    let span = Some(call.span);
                    let bus = match ordinal(staged, call.table as usize) {
                        Some(native) => Bus::Native(native),
                        None => service(name, "pair"),
                    };

                    self.push(bus, Side::Request, span, port, placed, results)?;
                }
            }
        }

        let name = &sheets[table].name;
        let results = args[range(data.results)]
            .iter()
            .map(|&arg| key(layout, placed, arg));

        match selection.answers[table] {
            Ports::Args { args: taken, ret } => {
                let inputs = range(data.nodes)
                    .filter(|&at| matches!(staged.nodes()[at].op, Op::Input(_)))
                    .filter(|&at| !layout.schedule().by_tape(at as u32))
                    .map(|at| column(layout, placed, at as u32));

                self.push(
                    service(name, "args"),
                    Side::Response,
                    None,
                    taken,
                    placed,
                    inputs,
                )?;
                self.push(
                    service(name, "ret"),
                    Side::Response,
                    None,
                    ret,
                    placed,
                    results,
                )?;
            }
            Ports::Pair(port) => {
                self.push(
                    service(name, "pair"),
                    Side::Response,
                    None,
                    port,
                    placed,
                    results,
                )?;
            }
        }

        let bus = Bus::Tape(intern(&format!("{}::tape", sheets[0].name)));
        let bound = selection.binds.iter().zip(&selection.bound);

        for (bind, &selector) in bound.filter(|(bind, _)| bind.table as usize == table) {
            let side = match bind.role {
                Role::Holder => Side::Response,
                Role::Follower => Side::Request,
            };

            let opening = bind.key.map(|number| match number {
                Number::Row => Ok((Key::Row, None)),
                Number::Constant(value) => Ok((Key::Constant(value), None)),
                Number::Link(link) => Ok((Key::Column(placed.links[link as usize]), None)),
            });

            let keys = opening
                .into_iter()
                .chain(iter::once(column(layout, placed, bind.cell)));

            let span = Some(staged.nodes()[bind.node as usize].span);

            self.push(bus, side, span, Some(selector), placed, keys)?;
        }

        Ok((first, self.endpoints.len() as u32 - first))
    }

    /// Labels the slots of a bus key by their place, as many as the longest
    /// key has. hekate charges each distinct label against a bundle's
    /// label budget, and a slot's position alone fixes its β power.
    pub(super) fn labels(&self) -> Vec<&'static str> {
        let slots = self
            .endpoints
            .iter()
            .map(|endpoint| endpoint.port.keys.len())
            .max()
            .unwrap_or(0);

        (0..slots).map(|slot| intern(&slot.to_string())).collect()
    }

    fn push(
        &mut self,
        bus: Bus<'static>,
        side: Side,
        span: Option<Span>,
        selector: Option<u32>,
        placed: &Placed,
        slots: impl Iterator<Item = Result<(Key, Option<Key>)>>,
    ) -> Result<()> {
        let Some(selector) = selector else {
            return Ok(());
        };

        let mut keys = Vec::new();
        for slot in slots {
            let (low, high) = slot?;

            keys.push(low);
            keys.extend(high);
        }

        let port = circuit::Endpoint {
            bus,
            side,
            selector: placed.gates[selector as usize],
            keys,
        };

        self.endpoints.push(Endpoint { port, span });

        Ok(())
    }
}

/// Endpoint of one table as `program()` builds it, with the span
/// its refusal points at, none for a service the table answers.
#[derive(Clone, Debug)]
pub(super) struct Endpoint {
    pub(super) port: circuit::Endpoint<'static>,
    pub(super) span: Option<Span>,
}

fn service(table: &str, name: &str) -> Bus<'static> {
    Bus::Table(intern(&format!("{table}::{name}")))
}

fn key(layout: &Layout, placed: &Placed, arg: Arg) -> Result<(Key, Option<Key>)> {
    match arg {
        Arg::Term(term) => column(layout, placed, term.index() as u32),
        Arg::Const(at) => {
            let constant = layout.schedule().staged().consts()[at as usize];
            let [low, high] = constant.coordinates();

            Ok(match constant {
                Constant::Field(field) if field.tower() == Tower::B256 => {
                    (Key::Constant(low), Some(Key::Constant(high)))
                }
                _ => (Key::Constant(low), None),
            })
        }
    }
}

fn column(layout: &Layout, placed: &Placed, node: u32) -> Result<(Key, Option<Key>)> {
    let data = &layout.schedule().staged().nodes()[node as usize];

    let column = match data.op {
        Op::Column(column) => whole(placed.fixed[column as usize]),
        _ => super::column(layout, placed, node),
    };

    let column = column.ok_or_else(|| Error::from(AssemblyFault::Unplaced("bus")).at(data.span))?;

    Ok(match data.ty {
        Scalar::Field(Tower::B256) => (Key::Column(column), Some(Key::Column(column + 1))),
        _ => (Key::Column(column), None),
    })
}
