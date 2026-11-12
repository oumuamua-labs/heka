// SPDX-FileCopyrightText: 2026 Andrei Kochergin <andrei@oumuamua.dev>
// SPDX-FileCopyrightText: 2026 Oumuamua Labs <info@oumuamua.dev>
// SPDX-License-Identifier: MIT OR Apache-2.0

use hkc::source::Span;
use hkc::syntax::forest::{Datum, Forest, Int, Quote, Radix};
use proptest::prelude::*;

pub const PROGRAMS: [(&str, &str); 10] = [
    (
        "examples/fib.hk",
        include_str!("../programs/examples/fib.hk"),
    ),
    (
        "examples/itype.hk",
        include_str!("../programs/examples/itype.hk"),
    ),
    (
        "chiplets/blake3.hk",
        include_str!("../programs/chiplets/blake3.hk"),
    ),
    ("lib/merkle.hk", include_str!("../programs/lib/merkle.hk")),
    ("app/claim.hk", include_str!("../programs/app/claim.hk")),
    ("app/sig.hk", include_str!("../programs/app/sig.hk")),
    (
        "hekate/sponge.hk",
        include_str!("../programs/hekate/sponge.hk"),
    ),
    (
        "hekate/keccak.hk",
        include_str!("../programs/hekate/keccak.hk"),
    ),
    (
        "hekate/pqc/mldsa.hk",
        include_str!("../programs/hekate/pqc/mldsa.hk"),
    ),
    (
        "bench/keccak.hk",
        include_str!("../programs/bench/keccak.hk"),
    ),
];

#[derive(Clone, Debug)]
pub enum Tree {
    Nil,
    Bool(bool),
    Int(bool, u128, bool),
    Str(String),
    Symbol(String),
    Keyword(String),
    List(Vec<Tree>),
    Vector(Vec<Tree>),
    Map(Vec<(Tree, Tree)>),
    Set(Vec<Tree>),
    AnonFn(Vec<Tree>),
    Quoted(usize, Box<Tree>),
    Meta(Vec<Tree>, Box<Tree>),
}

pub fn tree() -> impl Strategy<Value = Tree> {
    let name = prop_oneof![
        "[a-zA-Z*+!?<>=_&%.-][a-zA-Z0-9*+!?<>=_&%.'#:/-]{0,8}",
        Just(String::from("m'")),
        Just(String::from("hekate_keccak::KeccakChiplet")),
        Just(String::from("->")),
        Just(String::from("σ")),
    ];

    let leaf = prop_oneof![
        Just(Tree::Nil),
        any::<bool>().prop_map(Tree::Bool),
        (any::<bool>(), any::<u128>(), any::<bool>())
            .prop_map(|(negative, magnitude, hex)| Tree::Int(negative, magnitude, hex)),
        any::<String>().prop_map(Tree::Str),
        name.clone().prop_map(Tree::Symbol),
        name.prop_map(Tree::Keyword),
    ];

    leaf.prop_recursive(6, 48, 5, |inner| {
        prop_oneof![
            prop::collection::vec(inner.clone(), 0..5).prop_map(Tree::List),
            prop::collection::vec(inner.clone(), 0..5).prop_map(Tree::Vector),
            prop::collection::vec((inner.clone(), inner.clone()), 0..3).prop_map(Tree::Map),
            prop::collection::vec(inner.clone(), 0..4).prop_map(Tree::Set),
            prop::collection::vec(inner.clone(), 0..4).prop_map(Tree::AnonFn),
            (0..4usize, inner.clone())
                .prop_map(|(quote, tree)| Tree::Quoted(quote, Box::new(tree))),
            (prop::collection::vec(inner.clone(), 1..3), inner)
                .prop_map(|(meta, tree)| Tree::Meta(meta, Box::new(tree))),
        ]
    })
}

pub fn build(forest: &mut Forest, at: Span, tree: &Tree) -> Datum {
    match tree {
        Tree::Nil => forest.nil(at).unwrap(),
        Tree::Bool(value) => forest.boolean(*value, at).unwrap(),
        Tree::Int(negative, magnitude, hex) => {
            let radix = if *hex { Radix::Hex } else { Radix::Decimal };

            forest
                .int(Int::new(*negative, *magnitude, radix), at)
                .unwrap()
        }
        Tree::Str(text) => forest.string(text, at).unwrap(),
        Tree::Symbol(name) => forest
            .symbol(name, at)
            .or_else(|_| forest.symbol("x", at))
            .unwrap(),
        Tree::Keyword(name) => forest
            .keyword(name, at)
            .or_else(|_| forest.keyword("x", at))
            .unwrap(),
        Tree::List(trees) => {
            let items = build_all(forest, at, trees);

            forest.list(&items, at).unwrap()
        }
        Tree::Vector(trees) => {
            let items = build_all(forest, at, trees);

            forest.vector(&items, at).unwrap()
        }
        Tree::Map(pairs) => {
            let items: Vec<Datum> = pairs
                .iter()
                .flat_map(|(key, value)| [key, value])
                .map(|tree| build(forest, at, tree))
                .collect();

            forest.map(&items, at).unwrap()
        }
        Tree::Set(trees) => {
            let items = build_all(forest, at, trees);

            forest.set(&items, at).unwrap()
        }
        Tree::AnonFn(trees) => {
            let items = build_all(forest, at, trees);

            forest
                .anon_fn(&items, at)
                .or_else(|_| forest.list(&items, at))
                .unwrap()
        }
        Tree::Quoted(quote, inner) => {
            let inner = build(forest, at, inner);
            let quote = [Quote::Plain, Quote::Syntax, Quote::Unquote, Quote::Splice][*quote];

            forest.quoted(quote, inner, at).unwrap()
        }
        Tree::Meta(meta, target) => {
            let meta = build_all(forest, at, meta);
            let target = build(forest, at, target);

            forest.with_meta(&meta, target).unwrap_or(target)
        }
    }
}

fn build_all(forest: &mut Forest, at: Span, trees: &[Tree]) -> Vec<Datum> {
    trees.iter().map(|tree| build(forest, at, tree)).collect()
}
