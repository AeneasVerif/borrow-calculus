//! `ce5_forgetattack` battery — hunts for a `Forgettable b` with a field that is
//! not forgettable, which combined with `Subtype-Bot` (`a<=b<=⊥`) would be a
//! transitivity counterexample.  Port of `reports/ce5_forgetattack.py`.
//! Reuses `rand_decl`/`decl_str` from `ce5_random`.

use std::collections::HashSet;

use super::compat::well_formed;
use super::core::*;
use super::decl::{field_types, DeclCtx};
use super::declwf::decl_well_formed;
use super::bat_random::rand_decl;
use super::fmt::{decl_str, lftctx_repr};
use super::gen::{b32v, u32v};
use super::lft::{set_universe, LftCtx};
use super::prover::{Cap, Prover, TyVarCtx};
use crate::rng::Rng;

const K: i64 = 14;

fn product<T: Clone>(items: &[T], n: usize, take: usize) -> Vec<Vec<T>> {
    let mut acc: Vec<Vec<T>> = vec![vec![]];
    for _ in 0..n {
        let mut next = Vec::new();
        for row in &acc {
            for it in items {
                let mut r = row.clone();
                r.push(it.clone());
                next.push(r);
            }
        }
        acc = next;
    }
    acc.truncate(take);
    acc
}

type Hit = (bool, Val, Val, Vec<Val>);

fn try_decl(d: &DeclCtx, t: Sym, g: &LftCtx, delta: &TyVarCtx, argpool: &[Val], lfopts: &[Lft]) -> Vec<Hit> {
    let td = d.lookup(t).clone();
    if td.forget.is_none() {
        return vec![];
    }
    let mut p = Prover::new(d, delta.clone());
    let names: HashSet<Sym> = delta.names.iter().copied().collect();
    let mut hits: Vec<Hit> = Vec::new();
    let (nlf, ntv) = (td.lifetimes.len(), td.type_vars.len());
    let lchoices = product(lfopts, nlf, 40);
    for al in &lchoices {
        for ts in product(argpool, ntv, 40) {
            let b = adt(t, al.clone(), ts.clone());
            if !well_formed(d, &names, &b) {
                continue;
            }
            for ins in [false, true] {
                if !p.forgettable(g, ins, &b, K) {
                    continue;
                }
                for n in 0..td.constructors.len() {
                    let tf = field_types(d, t, n, al, &ts);
                    let bad: Vec<Val> = tf.iter().filter(|f| !p.forgettable(g, ins, f, K)).cloned().collect();
                    if !bad.is_empty() {
                        let a = cons(t, n, al.clone(), ts.clone(), tf.clone());
                        hits.push((ins, a, b.clone(), bad));
                    }
                }
            }
        }
    }
    hits
}

fn confirm(d: &DeclCtx, delta: &TyVarCtx, g: &LftCtx, a: &Val, b: &Val) -> (bool, bool, bool, bool) {
    let mut p = Prover::new(d, delta.clone());
    let names: HashSet<Sym> = delta.names.iter().copied().collect();
    let c = bot(b.clone());
    (
        p.subtype(g, a, b, 20),
        p.subtype(g, b, &c, 20),
        p.subtype(g, a, &c, 24),
        well_formed(d, &names, a),
    )
}

fn pyb(b: bool) -> &'static str {
    if b {
        "True"
    } else {
        "False"
    }
}

pub fn main(seed: u64, ndecl: usize) {
    let (a, b, g) = (intern("a"), intern("b"), intern("g"));
    let (x, y) = (intern("X"), intern("Y"));
    let t = intern("T");
    let mut rng = Rng::py(seed);
    let lfopts = [None, Some(a), Some(b), Some(g)];
    let u32 = u32v();
    let argpool = vec![
        u32.clone(),
        b32v(),
        boxed(u32.clone()),
        ml(Some(a), u32.clone()),
        ml(Some(g), u32.clone()),
        bot(u32.clone()),
        sb(Some(a), u32.clone()),
        mb(Some(a), u32.clone(), u32.clone()),
        var(x),
        var(y),
    ];
    let delta = TyVarCtx::new(
        [x, y].into_iter().collect(),
        [
            (x, Cap::Forget(false)),
            (x, Cap::Move),
            (y, Cap::Forget(true)),
            (y, Cap::Move),
        ]
        .into_iter()
        .collect(),
    );
    let ctxs = vec![
        LftCtx::new([a, b].into_iter().collect(), Default::default(), [(a, b)].into_iter().collect()),
        LftCtx::new([a].into_iter().collect(), Default::default(), Default::default()),
        LftCtx::new(Default::default(), Default::default(), Default::default()),
        LftCtx::new([a, b].into_iter().collect(), Default::default(), [(a, g)].into_iter().collect()),
    ];
    let (mut tried, mut wfc, mut withforget) = (0usize, 0usize, 0usize);
    let mut total_hits = 0usize;
    while wfc < ndecl {
        tried += 1;
        let td = rand_decl(&mut rng);
        let mut m = std::collections::HashMap::new();
        m.insert(t, td.clone());
        let d = DeclCtx::new(m);
        set_universe(&[a, b, g]);
        if !decl_well_formed(&d, t, false) {
            continue;
        }
        wfc += 1;
        if td.forget.is_none() {
            continue;
        }
        withforget += 1;
        for gc in &ctxs {
            set_universe(&[a, b, g]);
            let hits = try_decl(&d, t, gc, &delta, &argpool, &lfopts);
            for (ins, av, bv, bad) in hits.iter().take(2) {
                if *ins {
                    continue; // Subtype-Bot needs Forgettable at inside=false
                }
                let r = confirm(&d, &delta, gc, av, bv);
                total_hits += 1;
                println!("!!!! CANDIDATE");
                println!("   {}", decl_str(&td, "T"));
                println!("   Γ = {}", lftctx_repr(gc));
                println!("   a = {}", pp(av));
                println!("   b = {}", pp(bv));
                println!("   c = ⊥⟨{}⟩", pp(bv));
                let badp: Vec<String> = bad.iter().map(pp).collect();
                let badq: Vec<String> = badp.iter().map(|s| format!("'{s}'")).collect();
                println!("   non-forgettable field types: [{}]", badq.join(", "));
                println!(
                    "   (a<=b, b<=c, a<=c, wf a) = ({}, {}, {}, {})",
                    pyb(r.0),
                    pyb(r.1),
                    pyb(r.2),
                    pyb(r.3)
                );
            }
        }
    }
    println!();
    println!(
        "sampled {} decls, {} well formed, {} with a forget clause; {} candidates",
        tried, wfc, withforget, total_hits
    );
}
