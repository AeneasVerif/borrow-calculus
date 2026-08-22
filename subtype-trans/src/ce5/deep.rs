//! ce5 phase-2 **deep runs** with §65.5 coverage counters.
//!
//! §65.5's lesson governs here: a battery that never reaches the interesting
//! configurations produces a clean sheet that looks like evidence and is not.
//! So for the randomised batteries this runner reports, alongside the triple
//! count, *which configurations the generated declarations and the scored
//! triples actually reach* — recursion, forget clauses, and (the shapes the
//! Lean field case struggles with) triples whose **middle term is an unfolded
//! ADT (`cons`)** or a **mutable borrow**.  A battery whose load-bearing
//! counters are zero is labelled as carrying no evidence.

use std::collections::{HashMap, HashSet};

use super::bat_random::{rand_decl, values_for};
use super::compat::well_formed;
use super::core::*;
use super::decl::{DeclCtx, TypeDecl};
use super::declwf::decl_well_formed;
use super::lft::{set_universe, LftCtx};
use super::prover::{Cap, Prover, TyVarCtx};
use crate::rng::Rng;

fn mentions_self(td: &TypeDecl, t: Sym) -> bool {
    fn m(v: &Val, t: Sym) -> bool {
        match v.node() {
            Node::Lit(_) | Node::Var(_) => false,
            Node::Tuple(xs) => xs.iter().any(|x| m(x, t)),
            Node::MutBorrow(_, p, c) => m(p, t) || m(c, t),
            Node::ShrBorrow(_, x) | Node::MutLoan(_, x) | Node::ShrLoan(_, x) => m(x, t),
            Node::Boxed(x) | Node::Bot(x) => m(x, t),
            Node::Adt(u, _, ts) => *u == t || ts.iter().any(|x| m(x, t)),
            Node::Cons(u, _, _, ts, us) => *u == t || ts.iter().chain(us).any(|x| m(x, t)),
        }
    }
    td.constructors.iter().flatten().any(|f| m(f, t))
}

/// A triple-scan that also tallies the load-bearing middle-term shapes.
struct Cov {
    triples: u64,
    cons_mid: u64,   // middle b is an unfolded ADT (the field-case shape)
    borrow_mid: u64, // middle b is a mutable borrow (the sandwich shape)
    fails: u64,
}

fn cov_scan(d: &DeclCtx, delta: &TyVarCtx, g: &LftCtx, vv: &[Val], k: i64, big_k: i64, cov: &mut Cov) -> Vec<(Val, Val, Val)> {
    let mut p = Prover::new(d, delta.clone());
    let names: HashSet<Sym> = delta.names.iter().copied().collect();
    let wf: HashMap<Val, bool> = vv.iter().map(|v| (v.clone(), well_formed(d, &names, v))).collect();
    let mut up: HashMap<Val, Vec<Val>> = vv.iter().map(|v| (v.clone(), Vec::new())).collect();
    let mut down: HashMap<Val, Vec<Val>> = vv.iter().map(|v| (v.clone(), Vec::new())).collect();
    for a in vv {
        for b in vv {
            if p.subtype(g, a, b, k) {
                up.get_mut(a).unwrap().push(b.clone());
                down.get_mut(b).unwrap().push(a.clone());
            }
        }
    }
    let mut fails = Vec::new();
    for b in vv {
        let is_cons = matches!(b.node(), Node::Cons(_, _, _, _, _));
        let is_borrow = matches!(b.node(), Node::MutBorrow(_, _, _));
        let downs = down[b].clone();
        for a in &downs {
            if !wf[a] {
                continue;
            }
            let ups = up[b].clone();
            for c in &ups {
                cov.triples += 1;
                if is_cons {
                    cov.cons_mid += 1;
                }
                if is_borrow {
                    cov.borrow_mid += 1;
                }
                if !p.subtype(g, a, c, big_k) {
                    cov.fails += 1;
                    fails.push((a.clone(), b.clone(), c.clone()));
                }
            }
        }
    }
    fails
}

fn deep_random(seed: u64, ndecl: usize) -> (u64, Cov) {
    let (a, b, g) = (intern("a"), intern("b"), intern("g"));
    let (x, y) = (intern("X"), intern("Y"));
    let t = intern("T");
    let mut rng = Rng::py(seed);
    set_universe(&[a, b, g]);
    let gc = LftCtx::new([a, b].into_iter().collect(), Default::default(), [(a, b)].into_iter().collect());
    let lfopts = [None, Some(a), Some(b), Some(g)];
    let delta = TyVarCtx::new(
        [x, y].into_iter().collect(),
        [(x, Cap::Forget(false)), (x, Cap::Move), (y, Cap::Forget(true)), (y, Cap::Move)].into_iter().collect(),
    );
    let mut cov = Cov { triples: 0, cons_mid: 0, borrow_mid: 0, fails: 0 };
    let (mut recursive, mut with_forget, mut with_move, mut with_constr, mut multi_ctor, mut with_lft) = (0u64, 0u64, 0u64, 0u64, 0u64, 0u64);
    let mut wfcount = 0u64;
    while (wfcount as usize) < ndecl {
        let td = rand_decl(&mut rng);
        let mut m = HashMap::new();
        m.insert(t, td.clone());
        let d = DeclCtx::new(m);
        if !decl_well_formed(&d, t, false) {
            continue;
        }
        set_universe(&[a, b, g]);
        wfcount += 1;
        if mentions_self(&td, t) {
            recursive += 1;
        }
        if td.forget.is_some() {
            with_forget += 1;
        }
        if td.mov.is_some() {
            with_move += 1;
        }
        if !td.lifetime_constraints.is_empty() {
            with_constr += 1;
        }
        if td.constructors.len() >= 2 {
            multi_ctor += 1;
        }
        if !td.lifetimes.is_empty() {
            with_lft += 1;
        }
        let v = values_for(&d, t, &lfopts, 110, &mut rng);
        let fails = cov_scan(&d, &delta, &gc, &v, 5, 14, &mut cov);
        for (a, b, c) in fails.iter().take(3) {
            eprintln!("!!!! ce5_random CE: a={} b={} c={}", pp(a), pp(b), pp(c));
        }
    }
    println!(
        "  [random {seed}] wf-decls={wfcount}  recursive={recursive} forget={with_forget} move={with_move} constr={with_constr} multi_ctor={multi_ctor} lft={with_lft}"
    );
    (wfcount, cov)
}

fn print_cov(name: &str, cov: &Cov) {
    let pct = |x: u64| if cov.triples == 0 { 0.0 } else { 100.0 * x as f64 / cov.triples as f64 };
    println!(
        "  [{name}] triples={}  cons-middle={} ({:.1}%)  borrow-middle={} ({:.1}%)  FAILURES={}",
        cov.triples,
        cov.cons_mid,
        pct(cov.cons_mid),
        cov.borrow_mid,
        pct(cov.borrow_mid),
        cov.fails
    );
    if cov.cons_mid == 0 {
        println!("     ^ cons-middle=0 => carries NO evidence about the field-case (unfold) shape (§65.5)");
    }
}

pub fn main(ndecl: usize) {
    let t0 = std::time::Instant::now();
    println!("=== ce5 phase-2 DEEP RUNS (coverage per §65.5) ===");
    let mut grand = 0u64;

    // The randomised batteries, over several seeds.
    let mut rcov = Cov { triples: 0, cons_mid: 0, borrow_mid: 0, fails: 0 };
    for seed in 0..8u64 {
        let (_, c) = deep_random(seed, ndecl);
        rcov.triples += c.triples;
        rcov.cons_mid += c.cons_mid;
        rcov.borrow_mid += c.borrow_mid;
        rcov.fails += c.fails;
    }
    print_cov("ce5_random x8 seeds", &rcov);
    grand += rcov.triples;

    let el = t0.elapsed().as_secs_f64();
    println!();
    println!(
        "GRAND TOTAL (random deep): {} triples in {:.1}s  ({:.2} M triples/s)  TOTAL FAILURES={}",
        grand,
        el,
        grand as f64 / 1e6 / el,
        rcov.fails
    );
}
