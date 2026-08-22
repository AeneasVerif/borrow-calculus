//! `ce5_search` battery — search for transitivity failures over the
//! loan/borrow/⊥ fragment and the recursive-ADT shapes.  Port of
//! `reports/ce5_search.py`'s scenarios + `main`.
//!
//! These scenarios include exactly the shapes `composeFuel`'s remaining `sorry`
//! must handle (§13): `loans_only` is the pure loan/borrow/⊥ fragment with the
//! kill rules, and `rec_struct`/`rec_pair`/`triple` are the unfolded-ADT shapes.

use std::collections::HashMap;

use super::core::*;
use super::decl::DeclCtx;
use super::declwf::{decl_rec_struct, decl_triple};
use super::gen::*;
use super::lft::LftCtx;
use super::prover::{Cap, TyVarCtx};

type Scen = (&'static str, DeclCtx, TyVarCtx, LftCtx, Vec<Val>, i64, i64);

fn dctx(t: &str, td: super::decl::TypeDecl) -> DeclCtx {
    let mut m = HashMap::new();
    m.insert(intern(t), td);
    DeclCtx::new(m)
}

fn useset(items: &[&'static str]) -> std::collections::HashSet<&'static str> {
    items.iter().copied().collect()
}

fn scen(nm: &str) -> Scen {
    let x = intern("X");
    let (a, b, g) = (intern("a"), intern("b"), intern("g"));
    match nm {
        "rec_struct_cov" => {
            let d = dctx("T", decl_rec_struct(Var::Cov));
            let delta = TyVarCtx::new([x].into_iter().collect(), Default::default());
            let gc = std_ctx();
            let v = gen_values(
                &d,
                &[u32v(), b32v()],
                &[None, Some(a), Some(b), Some(g)],
                2,
                &[intern("T")],
                4000,
                &useset(&["mutLoan", "shrLoan", "bot", "adt", "cons", "box"]),
            );
            ("rec_struct_cov", d, delta, gc, v, 5, 14)
        }
        "rec_struct_inv" => {
            let d = dctx("T", decl_rec_struct(Var::Inv));
            let delta = TyVarCtx::new([x].into_iter().collect(), Default::default());
            let gc = std_ctx();
            let v = gen_values(
                &d,
                &[u32v(), b32v()],
                &[None, Some(a), Some(b), Some(g)],
                2,
                &[intern("T")],
                4000,
                &useset(&["mutLoan", "shrLoan", "bot", "adt", "cons", "box"]),
            );
            ("rec_struct_inv", d, delta, gc, v, 5, 14)
        }
        "rec_pair_cov" => {
            let d = dctx("T", decl_rec_pair(Var::Cov));
            let delta = TyVarCtx::new([x].into_iter().collect(), Default::default());
            let gc = std_ctx();
            let v = gen_values(
                &d,
                &[u32v(), b32v()],
                &[None, Some(a), Some(g)],
                2,
                &[intern("T")],
                4000,
                &useset(&["mutLoan", "shrLoan", "bot", "adt", "cons"]),
            );
            ("rec_pair_cov", d, delta, gc, v, 5, 14)
        }
        "triple_struct" => {
            let d = dctx("T", decl_triple(Var::Cov));
            let delta = TyVarCtx::new([x].into_iter().collect(), Default::default());
            let gc = std_ctx();
            let v = gen_values(
                &d,
                &[u32v(), b32v()],
                &[None, Some(a), Some(b), Some(g)],
                2,
                &[intern("T")],
                4000,
                &useset(&["mutLoan", "shrLoan", "bot", "adt", "cons", "tuple"]),
            );
            ("triple_struct", d, delta, gc, v, 5, 14)
        }
        "loans_only" => {
            let y = intern("Y");
            let d = DeclCtx::empty();
            let delta = TyVarCtx::new(
                [x, y].into_iter().collect(),
                [(x, Cap::Forget(false)), (y, Cap::Forget(true))]
                    .into_iter()
                    .collect(),
            );
            let gc = std_ctx();
            let v = gen_values(
                &d,
                &[u32v(), b32v(), var(x), var(y)],
                &[None, Some(a), Some(b), Some(g)],
                2,
                &[],
                4000,
                &useset(&["mutLoan", "shrLoan", "mutBorrow", "shrBorrow", "bot", "box"]),
            );
            ("loans_only", d, delta, gc, v, 5, 14)
        }
        _ => panic!("unknown ce5_search scenario {nm}"),
    }
}

pub const SCENARIOS: [&str; 5] = [
    "rec_struct_cov",
    "rec_struct_inv",
    "rec_pair_cov",
    "triple_struct",
    "loans_only",
];

pub fn main(which: &str) -> usize {
    let names: Vec<&str> = if which == "all" {
        SCENARIOS.to_vec()
    } else {
        vec![which]
    };
    let mut total_fail = 0;
    for nm in names {
        let (name_, d, delta, g, v, k, big_k) = scen(nm);
        let (_, _, fails) = transitivity_scan(&d, name_, &g, &delta, &v, k, big_k);
        total_fail += fails.len();
        for (a, b, c) in fails.iter().take(10) {
            println!("  FAILURE:");
            report_fail(&d, &delta, &g, a, b, c, big_k + 8);
        }
        println!();
    }
    total_fail
}
