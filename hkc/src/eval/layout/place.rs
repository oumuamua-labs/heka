// SPDX-FileCopyrightText: 2026 Andrei Kochergin <andrei@oumuamua.dev>
// SPDX-FileCopyrightText: 2026 Oumuamua Labs <info@oumuamua.dev>
// SPDX-License-Identifier: MIT OR Apache-2.0

use std::iter;

use heka_rt::field::Tower;
use heka_rt::kernel::Cell;
use heka_rt::shape::range;

use crate::eval::prim::{Entry, Need};
use crate::eval::schedule::Schedule;
use crate::eval::stage::{Staged, Table};
use crate::eval::term::{Op, Scalar};

use super::demand::Demand;
use super::{Expansion, Families, Holder, Layout, Plan, Storage, distinct};

const ARENA: u32 = 32;

const EXPANDED: [Storage; 4] = [Storage::B8, Storage::B16, Storage::B32, Storage::B64];

const WHOLE: [Storage; 5] = [
    Storage::B8,
    Storage::B16,
    Storage::B32,
    Storage::B64,
    Storage::B128,
];

/// Holder of `columns` expanded columns, viewed whole as well where
/// `viewed`, each column with `spare` high bits that no value uses,
/// fixed at zero where `fixed` and held at zero by root elsewhere.
#[derive(Clone, Copy)]
struct Item {
    holder: Holder,
    columns: u32,
    viewed: bool,
    spare: u32,
    fixed: bool,
}

#[derive(Default)]
struct Groups {
    expanded: [Vec<Item>; 4],
    arena: Vec<(Holder, u32)>,
    hot: Vec<(Holder, u32)>,
    fixed: [Vec<Item>; 4],
    whole: [Vec<Holder>; 5],
    control: Vec<Holder>,
}

impl Groups {
    fn cells(&mut self, node: u32, entry: Entry) {
        let mut bits = 0;
        for cell in entry.kernel().cells() {
            match cell {
                Cell::Bits(width) => bits += u32::from(width),
                Cell::Field(tower) => {
                    let count = tower.limbs();

                    self.whole[tower_slot(tower)].push(Holder::Cells { node, count })
                }
            }
        }

        if bits > 0 {
            self.arena.push((Holder::Cells { node, count: bits }, bits));
        }
    }

    fn value(
        &mut self,
        node: u32,
        ty: Scalar,
        need: Need,
        whole: bool,
        store: Option<Storage>,
        forced: bool,
    ) {
        let holder = Holder::Value { node, need, forced };

        if let Some(slot) = store.and_then(|store| WHOLE.iter().position(|&each| each == store)) {
            return self.pinned(holder, width(ty), slot, need);
        }

        match ty {
            Scalar::Word(1) => self.arena.push((holder, 1)),
            Scalar::Word(width) => match exact(u32::from(width)) {
                Some(slot) => self.full(holder, slot, need),
                None => {
                    self.arena.push((holder, u32::from(width)));

                    if whole {
                        self.whole[above(u32::from(width))].push(Holder::Packed { node });
                    }
                }
            },
            Scalar::Field(tower @ (Tower::B128 | Tower::B256)) if need.bits => {
                self.expanded[3].push(Item {
                    holder,
                    columns: tower.bits() / 64,
                    viewed: false,
                    spare: 0,
                    fixed: false,
                });

                if whole {
                    self.whole[4].push(Holder::Packed { node });
                }
            }
            Scalar::Field(tower) => self.full(holder, tower_slot(tower), need),
            Scalar::Int(_) => {}
        }
    }

    fn full(&mut self, holder: Holder, slot: usize, need: Need) {
        match need.bits {
            true => self.expanded[slot].push(Item {
                holder,
                columns: 1,
                viewed: need.word,
                spare: 0,
                fixed: false,
            }),
            false => self.whole[slot].push(holder),
        }
    }

    fn pinned(&mut self, holder: Holder, width: u32, slot: usize, need: Need) {
        match need.bits {
            true => self.expanded[slot].push(Item {
                holder,
                columns: 1,
                viewed: need.word,
                spare: WHOLE[slot].bits() - width,
                fixed: false,
            }),
            false => self.whole[slot].push(holder),
        }
    }

    /// Places fixed column `column` as one-hot bits where gather
    /// indexes it or bits cost fewer bytes for column none reads
    /// whole, and as its own column where read whole or not one-hot.
    fn fixed(
        &mut self,
        families: &mut Families,
        staged: &Staged,
        column: u32,
        ty: Scalar,
        (need, whole): (Need, bool),
        gathered: bool,
    ) {
        let (slot, width) = match ty {
            Scalar::Word(1) => {
                self.control.push(Holder::Column { column });
                return;
            }
            Scalar::Word(width) => (above(u32::from(width)), u32::from(width)),
            Scalar::Field(tower) => (tower_slot(tower), tower.bits()),
            Scalar::Int(_) => return,
        };

        let count = families.record(staged, column);
        let own = WHOLE[slot].bytes() * ty.limbs();
        let cheap = count.div_ceil(ARENA) * Storage::B32.bytes() < own;
        let hot = count > 0 && (gathered || (cheap && !whole));

        if hot {
            self.hot.push((Holder::OneHot { column, count }, count));
        }

        if hot && !whole {
            return;
        }

        let holder = Holder::Column { column };

        match slot {
            4 if need.bits => {
                self.fixed[3].push(Item {
                    holder,
                    columns: width / 64,
                    viewed: false,
                    spare: 0,
                    fixed: true,
                });

                if whole {
                    self.whole[4].push(holder);
                }
            }
            _ if need.bits => self.fixed[slot].push(Item {
                holder,
                columns: 1,
                viewed: need.word,
                spare: EXPANDED[slot].bits() - width,
                fixed: true,
            }),
            _ => self.whole[slot].push(holder),
        }
    }
}

struct Placer {
    plans: Vec<Plan>,
    expansions: Vec<Expansion>,
    held: Vec<(u32, u32)>,
    holders: Vec<Holder>,
}

impl Placer {
    fn emit(&mut self, staged: &Staged, mut groups: Groups) -> Plan {
        let first = self.expansions.len();

        let mut physical = 0;
        let mut views = Vec::new();

        for (slot, items) in groups.expanded.iter_mut().enumerate() {
            physical += self.expand(items, EXPANDED[slot], physical, &mut views);
        }

        physical += self.arena(&groups.arena, |count| Holder::Tail { count });
        physical += self.arena(&groups.hot, |count| Holder::Zero { count });

        for (slot, items) in groups.fixed.iter_mut().enumerate() {
            physical += self.expand(items, EXPANDED[slot], physical, &mut views);
        }

        for (slot, holders) in groups.whole.iter().enumerate() {
            if !holders.is_empty() {
                let count = holders.iter().map(|holder| holder.columns(staged)).sum();

                self.push(
                    Expansion::PassThrough {
                        count,
                        storage: WHOLE[slot],
                    },
                    holders.iter().copied(),
                );
            }
        }

        for &(start, count) in &views {
            self.push(Expansion::ReusePassThrough { start, count }, iter::empty());
        }

        if !groups.control.is_empty() {
            let count = groups.control.len() as u32;
            self.push(
                Expansion::ControlBits { count },
                groups.control.iter().copied(),
            );
        }

        let expansions = &self.expansions[first..];

        Plan {
            expansions: (first as u32, expansions.len() as u32),
            physical: expansions.iter().map(|entry| entry.physical()).sum(),
            virtuals: expansions.iter().map(|entry| entry.virtuals()).sum(),
            bytes: expansions.iter().map(|entry| entry.bytes()).sum(),
        }
    }

    fn expand(
        &mut self,
        items: &mut [Item],
        storage: Storage,
        start: u32,
        views: &mut Vec<(u32, u32)>,
    ) -> u32 {
        if items.is_empty() {
            return 0;
        }

        items.sort_by_key(|item| !item.viewed);

        let count = items.iter().map(|item| item.columns).sum();
        let viewed: u32 = items
            .iter()
            .filter(|item| item.viewed)
            .map(|item| item.columns)
            .sum();

        let holders = items.iter().flat_map(|item| {
            let spare = (item.spare > 0).then_some(match item.fixed {
                true => Holder::Zero { count: item.spare },
                false => Holder::Tail { count: item.spare },
            });

            iter::once(item.holder).chain(spare)
        });

        self.push(Expansion::ExpandBits { count, storage }, holders);

        if viewed > 0 {
            views.push((start, viewed));
        }

        count
    }

    fn arena(&mut self, items: &[(Holder, u32)], spare: fn(u32) -> Holder) -> u32 {
        if items.is_empty() {
            return 0;
        }

        let bits: u32 = items.iter().map(|&(_, bits)| bits).sum();
        let words = bits.div_ceil(ARENA);
        let tail = words * ARENA - bits;

        let holders = items
            .iter()
            .map(|&(holder, _)| holder)
            .chain((tail > 0).then(|| spare(tail)));

        self.push(
            Expansion::ExpandBits {
                count: words,
                storage: Storage::B32,
            },
            holders,
        );

        words
    }

    fn push(&mut self, expansion: Expansion, holders: impl IntoIterator<Item = Holder>) {
        let start = self.holders.len() as u32;

        self.holders.extend(holders);
        self.held.push((start, self.holders.len() as u32 - start));
        self.expansions.push(expansion);
    }
}

pub(super) fn place(schedule: Schedule, demand: Demand) -> Layout {
    let mut placer = Placer {
        plans: Vec::new(),
        expansions: Vec::new(),
        held: Vec::new(),
        holders: Vec::new(),
    };

    let staged = schedule.staged();

    let mut families = Families {
        values: Vec::new(),
        ranges: vec![(0, 0); staged.columns().len()],
        rides: vec![false; staged.columns().len()],
        offsets: Vec::new(),
        clocks: vec![(0, 0); staged.loops().len()],
    };

    let mut reads = vec![(Need::default(), false); staged.columns().len()];
    for (at, table) in staged.tables().iter().enumerate() {
        let groups = sort(staged, &demand, at, table, &mut reads, &mut families);
        let plan = placer.emit(staged, groups);

        placer.plans.push(plan);
    }

    Layout {
        schedule,
        plans: placer.plans,
        expansions: placer.expansions,
        held: placer.held,
        holders: placer.holders,
        selection: demand.selection,
        entries: demand.entries,
        needs: demand.needs,
        commits: demand.commits,
        asserted: demand.asserted,
        degrees: demand.degrees,
        crosses: demand.crosses,
        families,
    }
}

fn sort(
    staged: &Staged,
    demand: &Demand,
    table_at: usize,
    table: &Table,
    reads: &mut [(Need, bool)],
    families: &mut Families,
) -> Groups {
    let mut groups = Groups::default();

    reads.fill((Need::default(), false));

    for at in range(table.nodes) {
        let node = &staged.nodes()[at];
        let need = demand.needs[at];
        let index = at as u32;

        if let Op::Column(column) = node.op {
            let (fixed, whole) = &mut reads[column as usize];

            fixed.word |= need.word;
            fixed.bits |= need.bits;

            *whole |= demand.whole[at];

            continue;
        }

        if demand.asserted[at] {
            continue;
        }

        if let Some(entry) = demand.entries[at]
            && !(entry.result_cell() && demand.commits[at] && !demand.crosses[at])
        {
            groups.cells(index, entry);
        }

        if demand.commits[at] {
            let (store, forced) = (demand.stores[at], demand.forced[at]);

            groups.value(index, node.ty, need, demand.whole[at], store, forced);
        }
    }

    for owner in range(table.loops).map(|owner| owner as u32) {
        if let Some(count) = clock(staged, owner, reads, &demand.gathered, families) {
            groups.hot.push((Holder::Clock { owner, count }, count));
        }
    }

    for (column, fixed) in staged.columns().iter().enumerate() {
        let (need, whole) = reads[column];
        let gathered = demand.gathered[column];

        let read = need != Need::default() || whole || gathered;
        let owned = range(table.loops).contains(&(fixed.owner as usize));

        if read && owned && !families.rides[column] {
            groups.fixed(
                families,
                staged,
                column as u32,
                fixed.ty,
                (need, whole),
                gathered,
            );
        }
    }

    for selector in range(demand.selection.tables[table_at]) {
        groups.control.push(Holder::Gate {
            selector: selector as u32,
        });
    }

    let links = demand
        .selection
        .links
        .iter()
        .enumerate()
        .filter(|(_, link)| link.table as usize == table_at)
        .map(|(column, _)| Holder::Link {
            column: column as u32,
        });

    groups.whole[above(u32::BITS)].extend(links);

    groups
}

/// Puts the fixed columns of loop `owner` read only through their
/// faces on its clock, one bit per row of its run where one holds
/// nonzero value, where that costs no more bytes than they take alone.
fn clock(
    staged: &Staged,
    owner: u32,
    reads: &[(Need, bool)],
    gathered: &[bool],
    families: &mut Families,
) -> Option<u32> {
    let looped = &staged.loops()[owner as usize];
    let period = looped.trip + 1;

    let (mut riders, mut alone) = (Vec::new(), 0);
    for (column, fixed) in staged.columns().iter().enumerate() {
        let (need, whole) = reads[column];

        if fixed.owner != owner || need == Need::default() || whole || gathered[column] {
            continue;
        }

        let slot = match fixed.ty {
            Scalar::Word(1) | Scalar::Int(_) => continue,
            Scalar::Word(width) => above(u32::from(width)),
            Scalar::Field(tower) => tower_slot(tower),
        };

        let (at, reads) = (column as u32, fixed.reads());
        let count = distinct(staged, at).len() as u32;

        let periodic = (period..period * looped.runs).all(|row| {
            let (read, first) = (staged.marks(reads, row), row % period);

            read == staged.marks(reads, first)
                && (!read || staged.value(at, row) == staged.value(at, first))
        });

        if count == 0 || !periodic {
            continue;
        }

        let tags = count.div_ceil(ARENA) * Storage::B32.bytes();
        let own = WHOLE[slot].bytes() * fixed.ty.limbs();

        alone += tags.min(own);

        riders.push(at);
    }

    let offsets: Vec<u32> = (0..period)
        .filter(|&row| {
            riders.iter().any(|&column| {
                let reads = staged.columns()[column as usize].reads();

                staged.marks(reads, row) && staged.value(column, row) != [0, 0]
            })
        })
        .collect();

    let count = offsets.len() as u32;

    if count == 0 || count.div_ceil(ARENA) * Storage::B32.bytes() > alone {
        return None;
    }

    families.clock(staged, owner, &offsets, &riders);

    Some(count)
}

fn exact(width: u32) -> Option<usize> {
    match width {
        8 => Some(0),
        16 => Some(1),
        32 => Some(2),
        64 => Some(3),
        _ => None,
    }
}

/// Slot of the narrowest storage holding `width` bits of word.
fn above(width: u32) -> usize {
    match width {
        0..=8 => 0,
        9..=16 => 1,
        17..=32 => 2,
        _ => 3,
    }
}

fn width(ty: Scalar) -> u32 {
    match ty {
        Scalar::Word(width) => u32::from(width),
        Scalar::Field(tower) => tower.bits(),
        Scalar::Int(_) => 0,
    }
}

fn tower_slot(tower: Tower) -> usize {
    match tower {
        Tower::B8 => 0,
        Tower::B16 => 1,
        Tower::B32 => 2,
        Tower::B64 => 3,
        Tower::B128 | Tower::B256 => 4,
    }
}
