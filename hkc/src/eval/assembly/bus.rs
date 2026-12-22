// SPDX-FileCopyrightText: 2026 Andrei Kochergin <andrei@oumuamua.dev>
// SPDX-FileCopyrightText: 2026 Oumuamua Labs <info@oumuamua.dev>
// SPDX-License-Identifier: MIT OR Apache-2.0

use heka_rt::field::Tower;
use heka_rt::shape::range;
use hekate_core::errors;
use hekate_program::circuit::Col;
use hekate_program::permutation::{EMIT_RANK_LABEL, PermutationCheckSpec, Side, Source};

use crate::eval::fault::{Error, Result};
use crate::eval::layout::{Layout, Ports};
use crate::eval::native::LINKED;
use crate::eval::stage::Constant;
use crate::eval::term::{Arg, Op, Scalar};
use crate::source::Span;

use super::fault::AssemblyFault;
use super::{Placed, Sheet, intern, whole};

#[derive(Debug, Default)]
pub(super) struct Buses {
    pub(super) endpoints: Vec<Endpoint>,
    keys: Vec<Key>,
}

impl Buses {
    /// Records the endpoints of table `table`, one request
    /// on each service of each of its calls, then one answer
    /// on each service it serves, and gives their range.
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
                        .map(|&arg| key(layout, placed, arg));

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
                    let bus = match staged.tables()[call.table as usize].native {
                        Some(at) => Bus::Native {
                            at,
                            name: (LINKED[at as usize].service)().bus_id,
                        },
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

        Ok((first, self.endpoints.len() as u32 - first))
    }

    /// Builds the spec of `endpoint` over the circuit
    /// columns `cols`, its rank slot after every value
    /// slot, or the request a native's service builds.
    ///
    /// # Errors
    /// Native request its service refuses, or one keyed by constant.
    pub(super) fn spec(
        &self,
        endpoint: &Endpoint,
        cols: &[Col],
    ) -> errors::Result<PermutationCheckSpec> {
        let keys = self.keys(endpoint);
        let selector = cols[endpoint.selector as usize].index();

        if let Bus::Native { at, .. } = endpoint.bus {
            let values: Vec<usize> = self
                .columns(endpoint)?
                .into_iter()
                .map(|column| cols[column as usize].index())
                .collect();

            return (LINKED[at as usize].service)().request(&values, selector);
        }

        let mut sources = Vec::with_capacity(keys.len() + 1);
        for (slot, &key) in keys.iter().enumerate() {
            let source = match key {
                Key::Column(column) => Source::Column(cols[column as usize].index()),
                Key::Constant(value) => Source::Const(value),
            };

            sources.push((source, intern(slot_label(slot)).as_bytes()));
        }

        sources.push((Source::EmitRank(endpoint.side), EMIT_RANK_LABEL));

        Ok(PermutationCheckSpec::new(sources, Some(selector)))
    }

    pub(super) fn keys(&self, endpoint: &Endpoint) -> &[Key] {
        &self.keys[range(endpoint.keys)]
    }

    /// Gives the columns a native request keys, `spec`
    /// and the emitted request reading the one list.
    ///
    /// # Errors
    /// Key fixed on every emit, which no service request takes.
    pub(super) fn columns(&self, endpoint: &Endpoint) -> errors::Result<Vec<u32>> {
        self.keys(endpoint)
            .iter()
            .map(|&key| match key {
                Key::Column(column) => Ok(column),
                Key::Constant(_) => Err(errors::Error::Protocol {
                    protocol: endpoint.bus.name(),
                    message: "native request keyed by constant",
                }),
            })
            .collect()
    }

    fn push(
        &mut self,
        bus: Bus,
        side: Side,
        span: Option<Span>,
        selector: Option<u32>,
        placed: &Placed,
        keys: impl Iterator<Item = Result<(Key, Option<Key>)>>,
    ) -> Result<()> {
        let Some(selector) = selector else {
            return Ok(());
        };

        let start = self.keys.len() as u32;
        for key in keys {
            let (low, high) = key?;

            self.keys.push(low);
            self.keys.extend(high);
        }

        self.endpoints.push(Endpoint {
            bus,
            side,
            span,
            selector: placed.gates[selector as usize],
            keys: (start, self.keys.len() as u32 - start),
        });

        Ok(())
    }
}

/// One endpoint of table on bus `bus`, emitting one key per
/// value slot on the rows its selector's virtual column marks.
#[derive(Clone, Copy, Debug)]
pub(super) struct Endpoint {
    pub(super) bus: Bus,
    pub(super) side: Side,
    pub(super) span: Option<Span>,
    pub(super) selector: u32,

    keys: (u32, u32),
}

/// Bus of endpoint, service of Heka table
/// or bus of linked native that answers it.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub(super) enum Bus {
    Heka(&'static str),
    Native { at: u16, name: &'static str },
}

impl Bus {
    pub(super) fn name(self) -> &'static str {
        match self {
            Self::Heka(name) | Self::Native { name, .. } => name,
        }
    }
}

/// Value slot of bus key, read from virtual column
/// holding the value whole or fixed on every emit.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub(super) enum Key {
    Column(u32),
    Constant(u128),
}

/// Label of value slot `slot` on every bus. hekate charges
/// each distinct label against a bundle's label budget, and
/// a slot's position alone fixes its β power.
pub(super) fn slot_label(slot: usize) -> String {
    slot.to_string()
}

fn service(table: &str, name: &str) -> Bus {
    Bus::Heka(intern(format!("{table}::{name}")))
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
