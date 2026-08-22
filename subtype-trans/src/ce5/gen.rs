//! ce5 shared battery machinery — `gen_values`, `transitivity_scan`,
//! `report_fail`, the extra declaration constructors and `std_ctx`.
//! Ports of `reports/ce5_search.py` lines 24-186.

use std::collections::{HashMap, HashSet};

use super::compat::{compat, well_formed};
use super::core::*;
use super::decl::{field_types, DeclCtx, TypeDecl};
use super::lft::{set_universe, LftCtx};
use super::prover::{Prover, TyVarCtx};

pub fn u32v() -> Val {
    litn("u32")
}
pub fn b32v() -> Val {
    litn("bool")
}

/// The default constructor set of `gen_values`.
pub fn default_use() -> HashSet<&'static str> {
    ["mutBorrow", "shrBorrow", "mutLoan", "shrLoan", "box", "tuple", "bot", "adt", "cons"]
        .into_iter()
        .collect()
}

/// `gen_values` — layered value generation.  Deterministic order, matching the
/// Python `add`/`new`/`layers` sequence exactly.
#[allow(clippy::too_many_arguments)]
pub fn gen_values(
    d: &DeclCtx,
    atoms: &[Val],
    lfts: &[Lft],
    depth: usize,
    adts: &[Sym],
    cap: usize,
    use_: &HashSet<&str>,
) -> Vec<Val> {
    let mut layers: Vec<Vec<Val>> = vec![atoms.to_vec()];
    let mut seen: HashSet<Val> = atoms.iter().cloned().collect();

    for _ in 0..depth {
        let prev = layers.last().unwrap().clone();
        let allv: Vec<Val> = layers.iter().flatten().cloned().collect();
        let mut new: Vec<Val> = Vec::new();

        macro_rules! add {
            ($v:expr) => {{
                let v = $v;
                if !seen.contains(&v) && seen.len() < cap {
                    seen.insert(v.clone());
                    new.push(v);
                }
            }};
        }

        for v in &prev {
            if use_.contains("box") {
                add!(boxed(v.clone()));
            }
            if use_.contains("bot") {
                add!(bot(v.clone()));
            }
            for &a in lfts {
                if use_.contains("mutLoan") {
                    add!(ml(a, v.clone()));
                }
                if use_.contains("shrLoan") {
                    add!(sl(a, v.clone()));
                }
                if use_.contains("shrBorrow") {
                    add!(sb(a, v.clone()));
                }
                if use_.contains("mutBorrow") {
                    add!(mb(a, v.clone(), v.clone()));
                }
            }
            for &tname in adts {
                let td = d.lookup(tname);
                if td.type_vars.len() == 1 && td.lifetimes.is_empty() {
                    if use_.contains("adt") {
                        add!(adt(tname, vec![], vec![v.clone()]));
                    }
                    if use_.contains("cons") {
                        for n in 0..td.constructors.len() {
                            let tf = field_types(d, tname, n, &[], &[v.clone()]);
                            add!(cons(tname, n, vec![], vec![v.clone()], tf));
                        }
                    }
                }
            }
        }
        if use_.contains("tuple") {
            for v in &prev {
                for w in &allv {
                    add!(tup(vec![v.clone(), w.clone()]));
                }
            }
        }
        layers.push(new);
    }
    layers.into_iter().flatten().collect()
}

/// `transitivity_scan` — the core check.  Returns `(|V|, ntriples, fails)`.
pub fn transitivity_scan(
    d: &DeclCtx,
    name_: &str,
    g: &LftCtx,
    delta: &TyVarCtx,
    vv: &[Val],
    k: i64,
    big_k: i64,
) -> (usize, usize, Vec<(Val, Val, Val)>) {
    let mut p = Prover::new(d, delta.clone());
    let names: HashSet<Sym> = delta.names.iter().copied().collect();
    let wf: HashMap<Val, bool> = vv.iter().map(|v| (v.clone(), well_formed(d, &names, v))).collect();
    println!("[{}] |V| = {}, k={}, K={}", name_, vv.len(), k, big_k);
    let mut up: HashMap<Val, Vec<Val>> = vv.iter().map(|v| (v.clone(), Vec::new())).collect();
    let mut down: HashMap<Val, Vec<Val>> = vv.iter().map(|v| (v.clone(), Vec::new())).collect();
    let mut npairs = 0usize;
    for a in vv {
        for b in vv {
            if p.subtype(g, a, b, k) {
                up.get_mut(a).unwrap().push(b.clone());
                down.get_mut(b).unwrap().push(a.clone());
                npairs += 1;
            }
        }
    }
    println!("    {} provable pairs (height<={})", npairs, k);
    let mut fails: Vec<(Val, Val, Val)> = Vec::new();
    let mut ntriples = 0usize;
    for b in vv {
        for a in &down[b] {
            if !wf[a] {
                continue;
            }
            for c in &up[b] {
                ntriples += 1;
                if !p.subtype(g, a, c, big_k) {
                    fails.push((a.clone(), b.clone(), c.clone()));
                }
            }
        }
    }
    println!(
        "    {} triples with wf source; {} FAILURES",
        ntriples,
        fails.len()
    );
    (vv.len(), ntriples, fails)
}

/// `report_fail` — dump a candidate counterexample in the demos' style and
/// search for the height at which `a<=c` becomes derivable.
pub fn report_fail(d: &DeclCtx, delta: &TyVarCtx, g: &LftCtx, a: &Val, b: &Val, c: &Val, big_k: i64) {
    let mut p = Prover::new(d, delta.clone());
    println!("  a = {}", pp(a));
    println!("  b = {}", pp(b));
    println!("  c = {}", pp(c));
    for kk in 1..=big_k {
        if p.subtype(g, a, c, kk) {
            println!("  ... a<=c found at height {kk}");
            return;
        }
    }
    println!("  ... a<=c NOT found up to height {big_k}");
}

// -- extra declaration constructors --------------------------------------

/// `struct T<X^variance> { (T<X>, T<X>) }`.
pub fn decl_rec_pair(variance: Var) -> TypeDecl {
    let x = intern("X");
    let t = intern("T");
    TypeDecl {
        type_vars: vec![(x, variance)],
        constructors: vec![vec![tup(vec![
            adt(t, vec![], vec![var(x)]),
            adt(t, vec![], vec![var(x)]),
        ])]],
        end: vec![true],
        ..Default::default()
    }
    .finish()
}

/// `struct T<X^variance> { X }`.
pub fn decl_id(variance: Var) -> TypeDecl {
    let x = intern("X");
    TypeDecl {
        type_vars: vec![(x, variance)],
        constructors: vec![vec![var(x)]],
        end: vec![true],
        ..Default::default()
    }
    .finish()
}

/// `ce5_search.std_ctx`: `a,b live, a<=b ; g dead`.
pub fn std_ctx() -> LftCtx {
    let (a, b, g) = (intern("a"), intern("b"), intern("g"));
    set_universe(&[a, b, g]);
    LftCtx::new(
        [a, b].into_iter().collect(),
        Default::default(),
        [(a, b)].into_iter().collect(),
    )
}

/// A `Compat`-free helper the batteries reuse: whether `a` and `b` are Compat.
pub fn compat_pub(d: &DeclCtx, a: &Val, b: &Val) -> bool {
    compat(d, a, b)
}
