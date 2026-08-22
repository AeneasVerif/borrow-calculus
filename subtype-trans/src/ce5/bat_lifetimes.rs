//! `ce5_lifetimes` battery — all 8 live-subsets of {a,b,c} × 5 constraint sets,
//! over the loan/borrow/box/⊥/tuple/tyvar fragment with distinct-Compat mutable
//! borrows.  Port of `reports/ce5_lifetimes.py`.

use std::collections::{HashMap, HashSet};

use super::compat::{compat, layout, well_formed};
use super::core::*;
use super::decl::DeclCtx;
use super::fmt::{lftctx_repr, pylist_sorted_constraints, pylist_sorted_names};
use super::gen::{b32v, u32v};
use super::lft::{set_universe, LftCtx};
use super::prover::{Cap, Prover, TyVarCtx};

fn opts() -> Vec<Lft> {
    vec![None, Some(intern("a")), Some(intern("b")), Some(intern("c"))]
}

/// `itertools.permutations(cls, 2)` in CPython order.
fn permutations2(cls: &[Val]) -> Vec<(Val, Val)> {
    let mut out = Vec::new();
    for i in 0..cls.len() {
        for j in 0..cls.len() {
            if i != j {
                out.push((cls[i].clone(), cls[j].clone()));
            }
        }
    }
    out
}

fn build_values() -> Vec<Val> {
    let x = intern("X");
    let y = intern("Y");
    let base = vec![u32v(), b32v(), var(x), var(y)];
    let mut lvl1 = base.clone();
    for v in &base {
        for l in opts() {
            lvl1.push(ml(l, v.clone()));
            lvl1.push(sl(l, v.clone()));
            lvl1.push(sb(l, v.clone()));
            lvl1.push(mb(l, v.clone(), v.clone()));
        }
        lvl1.push(boxed(v.clone()));
        lvl1.push(bot(v.clone()));
    }
    let mut lvl2 = lvl1.clone();
    for v in lvl1.iter().take(28) {
        for l in opts() {
            lvl2.push(ml(l, v.clone()));
            lvl2.push(sl(l, v.clone()));
            lvl2.push(sb(l, v.clone()));
        }
        lvl2.push(boxed(v.clone()));
        lvl2.push(bot(v.clone()));
    }
    // mutable borrows with distinct-but-Compat promise/current (group by layout,
    // preserving first-seen order like a Python dict).
    let mut order: Vec<Val> = Vec::new();
    let mut byl: HashMap<Val, Vec<Val>> = HashMap::new();
    for v in &lvl1 {
        let key = layout(v);
        byl.entry(key.clone()).or_insert_with(|| {
            order.push(key.clone());
            Vec::new()
        });
        byl.get_mut(&key).unwrap().push(v.clone());
    }
    for key in &order {
        let cls = &byl[key];
        if cls.len() > 1 {
            for (p, c) in permutations2(cls).into_iter().take(6) {
                for l in opts() {
                    lvl2.push(mb(l, p.clone(), c.clone()));
                }
            }
        }
    }
    let mut seen = HashSet::new();
    lvl2.retain(|v| seen.insert(v.clone()));
    lvl2
}

/// `itertools.combinations(names, r)` in CPython order.
fn combinations(names: &[Sym], r: usize) -> Vec<Vec<Sym>> {
    let n = names.len();
    if r > n {
        return vec![];
    }
    let mut idx: Vec<usize> = (0..r).collect();
    let mut out = Vec::new();
    loop {
        out.push(idx.iter().map(|&i| names[i]).collect());
        // advance
        let mut i = r as isize - 1;
        while i >= 0 && idx[i as usize] == i as usize + n - r {
            i -= 1;
        }
        if i < 0 {
            break;
        }
        idx[i as usize] += 1;
        for j in (i as usize + 1)..r {
            idx[j] = idx[j - 1] + 1;
        }
    }
    out
}

fn contexts() -> Vec<LftCtx> {
    let (a, b, c) = (intern("a"), intern("b"), intern("c"));
    let lfts = [a, b, c];
    let csets: Vec<Vec<(Sym, Sym)>> = vec![
        vec![],
        vec![(a, b)],
        vec![(a, b), (b, c)],
        vec![(a, b), (b, a)],
        vec![(a, c), (b, c)],
    ];
    let mut out = Vec::new();
    for r in 0..4 {
        for live in combinations(&lfts, r) {
            for cst in &csets {
                out.push(LftCtx::new(
                    live.iter().copied().collect(),
                    Default::default(),
                    cst.iter().copied().collect(),
                ));
            }
        }
    }
    out
}

pub fn main() {
    let (a, b, c) = (intern("a"), intern("b"), intern("c"));
    set_universe(&[a, b, c]);
    let d = DeclCtx::empty();
    let (x, y) = (intern("X"), intern("Y"));
    let delta = TyVarCtx::new(
        [x, y].into_iter().collect(),
        [(x, Cap::Forget(false)), (y, Cap::Forget(true))].into_iter().collect(),
    );
    let vv = build_values();
    let ctxs = contexts();
    println!("|V| = {}, {} contexts", vv.len(), ctxs.len());
    let names: HashSet<Sym> = delta.names.iter().copied().collect();

    let (mut tot_pair, mut tot_tri, mut tot_fail) = (0i64, 0i64, 0i64);
    let (mut tot_cfail, mut tot_ffail) = (0i64, 0i64);
    for (i, g) in ctxs.iter().enumerate() {
        let mut p = Prover::new(&d, delta.clone());
        let wf: HashMap<Val, bool> = vv.iter().map(|v| (v.clone(), well_formed(&d, &names, v))).collect();
        let mut up: HashMap<Val, Vec<Val>> = vv.iter().map(|v| (v.clone(), Vec::new())).collect();
        let mut down: HashMap<Val, Vec<Val>> = vv.iter().map(|v| (v.clone(), Vec::new())).collect();
        let mut npair = 0i64;
        for av in &vv {
            for bv in &vv {
                if p.subtype(g, av, bv, 5) {
                    up.get_mut(av).unwrap().push(bv.clone());
                    down.get_mut(bv).unwrap().push(av.clone());
                    npair += 1;
                }
            }
        }
        // Subtype.toCompat
        let mut cfail = 0i64;
        for av in &vv {
            if !wf[av] {
                continue;
            }
            for bv in &up[av] {
                if !compat(&d, av, bv) {
                    cfail += 1;
                    if cfail <= 2 {
                        println!("   *** toCompat FAILS  a={}  b={}", pp(av), pp(bv));
                    }
                }
            }
        }
        // transitivity
        let (mut tfail, mut ffail, mut ntr) = (0i64, 0i64, 0i64);
        for bv in &vv {
            let downs = down[bv].clone();
            for av in &downs {
                if !wf[av] {
                    continue;
                }
                let ups = up[bv].clone();
                for cv in &ups {
                    ntr += 1;
                    if !p.subtype(g, av, cv, 14) {
                        tfail += 1;
                        if tfail <= 2 {
                            println!("   *** TRANS FAILS Γ={}", lftctx_repr(g));
                            println!("       a={} | b={} | c={}", pp(av), pp(bv), pp(cv));
                        }
                    }
                }
            }
        }
        // Forgettable.of_subtype
        for av in &vv {
            if !wf[av] {
                continue;
            }
            let ups = up[av].clone();
            for bv in &ups {
                for ins in [false, true] {
                    if p.forgettable(g, ins, bv, 5) && !p.forgettable(g, ins, av, 14) {
                        ffail += 1;
                        if ffail <= 2 {
                            println!("   *** FORGET.of_subtype FAILS Γ={} ins={}", lftctx_repr(g), pybool_(ins));
                            println!("       a={} | b={}", pp(av), pp(bv));
                        }
                    }
                }
            }
        }
        tot_pair += npair;
        tot_tri += ntr;
        tot_fail += tfail;
        tot_cfail += cfail;
        tot_ffail += ffail;
        println!(
            "  ctx {:2} live={:<12} C={:<28} pairs={:6} triples={:8} trans={} compat={} forget={}",
            i,
            pylist_sorted_names(g.live().iter().copied()),
            pylist_sorted_constraints(g.cons().iter().copied()),
            npair,
            ntr,
            tfail,
            cfail,
            ffail
        );
    }
    println!();
    println!(
        "TOTAL pairs={} triples={}  trans-fail={}  toCompat-fail={}  forget-fail={}",
        tot_pair, tot_tri, tot_fail, tot_cfail, tot_ffail
    );
}

fn pybool_(b: bool) -> &'static str {
    if b {
        "True"
    } else {
        "False"
    }
}
