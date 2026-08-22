//! `ce5_sandwich` battery — the intersection §69/§13.3 found under-sampled: a
//! **mutable-borrow middle whose promise/current are unfolded ADTs** (the §20
//! sandwich × the field-case unfold shape, in one triple).  The generator
//! *places* the borrows rather than hoping random search does.
//!
//! NEW battery (no historical Python original beyond the companion
//! `reports/ce5_sandwich.py` written alongside it for the cross-check); its
//! numbers are new, resting on the already-validated prover.  Coverage is
//! reported **before** the failure count, per §65.5.

use std::collections::{HashMap, HashSet};

use super::compat::{compat, well_formed};
use super::core::*;
use super::decl::{field_types, DeclCtx};
use super::declwf::{decl_rec_box, decl_well_formed};
use super::gen::{b32v, u32v};
use super::lft::{set_universe, LftCtx};
use super::prover::{Cap, Prover, TyVarCtx};

fn contains_cons(v: &Val) -> bool {
    match v.node() {
        Node::Lit(_) | Node::Var(_) => false,
        Node::Tuple(xs) => xs.iter().any(contains_cons),
        Node::MutBorrow(_, p, c) => contains_cons(p) || contains_cons(c),
        Node::ShrBorrow(_, x) | Node::MutLoan(_, x) | Node::ShrLoan(_, x) => contains_cons(x),
        Node::Boxed(x) | Node::Bot(x) => contains_cons(x),
        Node::Adt(_, _, ts) => ts.iter().any(contains_cons),
        Node::Cons(_, _, _, _, _) => true,
    }
}

fn build(d: &DeclCtx, t: Sym) -> Vec<Val> {
    let lfts = [None, Some(intern("a")), Some(intern("b")), Some(intern("g"))];
    let inners = [u32v(), b32v()];
    let mut adtvals: Vec<Val> = Vec::new();
    for tv in &inners {
        let folded = adt(t, vec![], vec![tv.clone()]);
        let unfolded = cons(t, 0, vec![], vec![tv.clone()], field_types(d, t, 0, &[], &[tv.clone()]));
        adtvals.push(folded.clone());
        adtvals.push(unfolded);
        let folded2 = adt(t, vec![], vec![folded.clone()]);
        let unfolded2 = cons(t, 0, vec![], vec![folded.clone()], field_types(d, t, 0, &[], &[folded.clone()]));
        adtvals.push(folded2);
        adtvals.push(unfolded2);
    }
    let mut v: Vec<Val> = adtvals.clone();
    v.extend(inners.iter().cloned());
    let u32 = u32v();
    for l in lfts {
        for p in &adtvals {
            for c in &adtvals {
                if compat(d, p, c) {
                    v.push(mb(l, p.clone(), c.clone()));
                }
            }
        }
        v.push(mb(l, u32.clone(), u32.clone()));
    }
    let mut seen = HashSet::new();
    v.retain(|x| seen.insert(x.clone()));
    v
}

pub fn main() {
    let (a, b, g) = (intern("a"), intern("b"), intern("g"));
    let (x, t) = (intern("X"), intern("T"));
    set_universe(&[a, b, g]);
    let gc = LftCtx::new([a, b].into_iter().collect(), Default::default(), [(a, b)].into_iter().collect());
    let mut m = HashMap::new();
    m.insert(t, decl_rec_box(Var::Cov));
    let d = DeclCtx::new(m);
    assert!(decl_well_formed(&d, t, false));
    set_universe(&[a, b, g]);
    let delta = TyVarCtx::new([x].into_iter().collect(), [(x, Cap::Forget(false))].into_iter().collect());
    let mut p = Prover::new(&d, delta.clone());
    let names: HashSet<Sym> = delta.names.iter().copied().collect();
    let vv = build(&d, t);
    let wf: HashMap<Val, bool> = vv.iter().map(|v| (v.clone(), well_formed(&d, &names, v))).collect();
    let mut up: HashMap<Val, Vec<Val>> = vv.iter().map(|v| (v.clone(), Vec::new())).collect();
    let mut down: HashMap<Val, Vec<Val>> = vv.iter().map(|v| (v.clone(), Vec::new())).collect();
    let mut npair = 0i64;
    for av in &vv {
        for bv in &vv {
            if p.subtype(&gc, av, bv, 6) {
                up.get_mut(av).unwrap().push(bv.clone());
                down.get_mut(bv).unwrap().push(av.clone());
                npair += 1;
            }
        }
    }
    let (mut borrow_mid, mut unfold_in_borrow, mut both_sides, mut ntr) = (0i64, 0i64, 0i64, 0i64);
    let mut fails: Vec<(Val, Val, Val)> = Vec::new();
    for bv in &vv {
        let (is_mb, has_cons, both) = match bv.node() {
            Node::MutBorrow(_, pp_, cc) => (true, contains_cons(bv), contains_cons(pp_) && contains_cons(cc)),
            _ => (false, false, false),
        };
        let downs = down[bv].clone();
        for av in &downs {
            if !wf[av] {
                continue;
            }
            let ups = up[bv].clone();
            for cv in &ups {
                ntr += 1;
                if is_mb {
                    borrow_mid += 1;
                }
                if has_cons {
                    unfold_in_borrow += 1;
                }
                if both {
                    both_sides += 1;
                }
                if !p.subtype(&gc, av, cv, 18) {
                    fails.push((av.clone(), bv.clone(), cv.clone()));
                }
            }
        }
    }
    println!("[ce5_sandwich] |V|={} pairs={} triples={}", vv.len(), npair, ntr);
    println!("COVERAGE (reported before failures, per section 65.5):");
    println!("   borrow-middle triples           : {borrow_mid}");
    println!("   unfolded-ADT inside borrow       : {unfold_in_borrow}");
    println!("   BOTH borrow sides unfolded (sec20): {both_sides}");
    if both_sides == 0 {
        println!("   ^^ combined shape NOT REACHED -> carries no evidence about it");
    } else {
        println!("   -> combined shape REACHED; the triples below carry evidence");
    }
    println!("TRANSITIVITY FAILURES: {}", fails.len());
    for (av, bv, cv) in fails.iter().take(10) {
        println!("   *** a={} | b={} | c={}", pp(av), pp(bv), pp(cv));
    }
}
