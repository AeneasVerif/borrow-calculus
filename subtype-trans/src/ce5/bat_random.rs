//! `ce5_random` battery — randomised search for transitivity failures over
//! random *well-formed* declarations.  Port of `reports/ce5_random.py`.
//!
//! **The RNG call order is load-bearing** and is reproduced exactly (argument
//! evaluation is left-to-right in both Python and here), so with `Rng::py` the
//! two models draw the identical sequence.  `rand_decl`/`decl_str` are shared
//! with `ce5_two_decls` and `ce5_forgetattack`.

use std::collections::{HashMap, HashSet};

use super::compat::well_formed;
use super::core::*;
use super::decl::{field_types, DeclCtx, TypeDecl};
use super::declwf::decl_well_formed;
use super::fmt::decl_str;
use super::gen::{b32v, u32v};
use super::lft::{set_universe, LftCtx};
use super::prover::{Cap, Prover, TyVarCtx};
use crate::rng::Rng;

const VARS: [Var; 3] = [Var::Cov, Var::Contra, Var::Inv];

fn lit_choice(rng: &mut Rng) -> Val {
    // rng.choice([u32, b32])
    if *rng.choice(&[0u8, 1]) == 0 {
        u32v()
    } else {
        b32v()
    }
}

/// `ce5_random.rand_field`.
#[allow(clippy::too_many_arguments)]
pub fn rand_field(rng: &mut Rng, lfts: &[Sym], tvs: &[Sym], t: Sym, nlf: usize, ntv: usize, depth: i64) -> Val {
    // choices in Python order
    let mut choices: Vec<&str> = vec!["lit", "var"];
    if depth > 0 {
        choices.push("box");
        choices.push("tuple");
        choices.push("adtself");
        if !lfts.is_empty() {
            choices.push("sb");
            choices.push("mb");
            choices.push("ml");
            choices.push("sl");
        }
    }
    let k = *rng.choice(&choices);
    match k {
        "lit" => lit_choice(rng),
        "var" => {
            if !tvs.is_empty() {
                var(*rng.choice(tvs))
            } else {
                lit_choice(rng)
            }
        }
        "box" => boxed(rand_field(rng, lfts, tvs, t, nlf, ntv, depth - 1)),
        "tuple" => {
            let a = rand_field(rng, lfts, tvs, t, nlf, ntv, depth - 1);
            let b = rand_field(rng, lfts, tvs, t, nlf, ntv, depth - 1);
            tup(vec![a, b])
        }
        "sb" => {
            let l = *rng.choice(lfts);
            let f = rand_field(rng, lfts, tvs, t, nlf, ntv, depth - 1);
            sb(Some(l), f)
        }
        "mb" => {
            let f = rand_field(rng, lfts, tvs, t, nlf, ntv, depth - 1);
            let l = *rng.choice(lfts);
            mb(Some(l), f.clone(), f)
        }
        "ml" => {
            let l = *rng.choice(lfts);
            let f = rand_field(rng, lfts, tvs, t, nlf, ntv, depth - 1);
            ml(Some(l), f)
        }
        "sl" => {
            let l = *rng.choice(lfts);
            let f = rand_field(rng, lfts, tvs, t, nlf, ntv, depth - 1);
            sl(Some(l), f)
        }
        "adtself" => {
            let als: Vec<Lft> = if !lfts.is_empty() {
                (0..nlf).map(|_| Some(*rng.choice(lfts))).collect()
            } else {
                vec![]
            };
            let ts: Vec<Val> = (0..ntv).map(|_| rand_field(rng, lfts, tvs, t, nlf, ntv, depth - 1)).collect();
            adt(t, als, ts)
        }
        _ => unreachable!(),
    }
}

/// `ce5_random.rand_decl`.
pub fn rand_decl(rng: &mut Rng) -> TypeDecl {
    let t = intern("T");
    let nlf = *rng.choice(&[0usize, 1, 1, 2]);
    let ntv = *rng.choice(&[1usize, 1, 2]);
    let all_lfts = [intern("p"), intern("q")];
    let all_tvs = [intern("X"), intern("Y")];
    let lfts = &all_lfts[..nlf];
    let tvs = &all_tvs[..ntv];
    let lifetimes: Vec<(Sym, Var)> = lfts.iter().map(|&l| (l, *rng.choice(&VARS))).collect();
    let type_vars: Vec<(Sym, Var)> = tvs.iter().map(|&tv| (tv, *rng.choice(&VARS))).collect();
    let nct = *rng.choice(&[1usize, 1, 1, 2]);
    let mut ctors: Vec<Vec<Val>> = Vec::new();
    for _ in 0..nct {
        let nf = *rng.choice(&[1usize, 1, 2]);
        let ctor: Vec<Val> = (0..nf).map(|_| rand_field(rng, lfts, tvs, t, nlf, ntv, 2)).collect();
        ctors.push(ctor);
    }
    let mov: Option<Vec<bool>> = if rng.unit() < 0.3 {
        Some(tvs.iter().map(|_| rng.unit() < 0.5).collect())
    } else {
        None
    };
    let forget: Option<(bool, Vec<Option<bool>>)> = if rng.unit() < 0.5 {
        let ins = rng.unit() < 0.5;
        let cvars: Vec<Option<bool>> = tvs
            .iter()
            .map(|_| *rng.choice(&[None, Some(false), Some(true)]))
            .collect();
        Some((ins, cvars))
    } else {
        None
    };
    let end: Vec<bool> = tvs.iter().map(|_| rng.unit() < 0.7).collect();
    let mut cons = std::collections::BTreeSet::new();
    if nlf == 2 && rng.unit() < 0.4 {
        cons.insert((intern("p"), intern("q")));
    }
    TypeDecl {
        lifetimes,
        type_vars,
        constructors: ctors,
        mov,
        forget,
        end,
        lifetime_constraints: cons,
    }
    .finish()
}

/// `itertools.product(items, repeat=n)`, first `take` results.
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

pub fn values_for(d: &DeclCtx, t: Sym, lfopts: &[Lft], nval: usize, rng: &mut Rng) -> Vec<Val> {
    let td = d.lookup(t);
    let (nlf, ntv) = (td.lifetimes.len(), td.type_vars.len());
    let nctors = td.constructors.len();
    let u32 = u32v();
    let base = vec![u32v(), b32v()];
    let mut args = base.clone();
    for &l in lfopts {
        args.push(ml(l, u32.clone()));
        args.push(sl(l, u32.clone()));
        args.push(sb(l, u32.clone()));
    }
    args.push(boxed(u32.clone()));
    args.push(bot(u32.clone()));
    args.push(mb(*lfopts.last().unwrap(), u32.clone(), u32.clone()));

    let mut v: Vec<Val> = base.clone();
    v.extend(args.clone());

    let lchoices = product(lfopts, nlf, 24);
    for al in &lchoices {
        for ts in product(&args, ntv, 8) {
            v.push(adt(t, al.clone(), ts.clone()));
            for n in 0..nctors {
                let tf = field_types(d, t, n, al, &ts);
                v.push(cons(t, n, al.clone(), ts.clone(), tf));
            }
        }
    }
    // one nesting layer
    let inner: Vec<Val> = v
        .iter()
        .filter(|x| matches!(x.node(), Node::Adt(_, _, _)))
        .take(6)
        .cloned()
        .collect();
    for al in lchoices.iter().take(4) {
        for ts in product(&inner, ntv, 4) {
            v.push(adt(t, al.clone(), ts.clone()));
            for n in 0..nctors {
                let tf = field_types(d, t, n, al, &ts);
                v.push(cons(t, n, al.clone(), ts.clone(), tf));
            }
        }
    }
    // dedup preserving order
    let mut seen = HashSet::new();
    v.retain(|x| seen.insert(x.clone()));

    let head_count = base.len() + args.len();
    if v.len() > nval {
        let head: Vec<Val> = v[..head_count].to_vec();
        let tail: Vec<Val> = v[head_count..].to_vec();
        let sampled = rng.sample(&tail, nval - head_count);
        let mut out = head;
        out.extend(sampled);
        return out;
    }
    v
}

pub fn scan_triples(
    d: &DeclCtx,
    delta: &TyVarCtx,
    g: &LftCtx,
    vv: &[Val],
    k: i64,
    big_k: i64,
) -> (i64, i64, Vec<(Val, Val, Val)>) {
    let mut p = Prover::new(d, delta.clone());
    let names: HashSet<Sym> = delta.names.iter().copied().collect();
    let wf: HashMap<Val, bool> = vv.iter().map(|v| (v.clone(), well_formed(d, &names, v))).collect();
    let mut up: HashMap<Val, Vec<Val>> = vv.iter().map(|v| (v.clone(), Vec::new())).collect();
    let mut down: HashMap<Val, Vec<Val>> = vv.iter().map(|v| (v.clone(), Vec::new())).collect();
    let mut npair = 0i64;
    for a in vv {
        for b in vv {
            if p.subtype(g, a, b, k) {
                up.get_mut(a).unwrap().push(b.clone());
                down.get_mut(b).unwrap().push(a.clone());
                npair += 1;
            }
        }
    }
    let mut fails = Vec::new();
    let mut ntr = 0i64;
    for b in vv {
        let downs = down[b].clone();
        for a in &downs {
            if !wf[a] {
                continue;
            }
            let ups = up[b].clone();
            for c in &ups {
                ntr += 1;
                if !p.subtype(g, a, c, big_k) {
                    fails.push((a.clone(), b.clone(), c.clone()));
                }
            }
        }
    }
    (npair, ntr, fails)
}

pub fn main(seed: u64, ndecl: usize) {
    let (a, b, g) = (intern("a"), intern("b"), intern("g"));
    let (x, y) = (intern("X"), intern("Y"));
    let mut rng = Rng::py(seed);
    set_universe(&[a, b, g]);
    let gc = LftCtx::new([a, b].into_iter().collect(), Default::default(), [(a, b)].into_iter().collect());
    let lfopts = [None, Some(a), Some(b), Some(g)];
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
    let t = intern("T");
    let (mut tried, mut wfcount) = (0usize, 0usize);
    let (mut tot_pairs, mut tot_tri, mut tot_fail) = (0i64, 0i64, 0i64);
    while wfcount < ndecl {
        tried += 1;
        let td = rand_decl(&mut rng);
        let mut m = HashMap::new();
        m.insert(t, td.clone());
        let d = DeclCtx::new(m);
        if !decl_well_formed(&d, t, false) {
            continue;
        }
        set_universe(&[a, b, g]);
        wfcount += 1;
        let v = values_for(&d, t, &lfopts, 110, &mut rng);
        let (npair, ntr, fails) = scan_triples(&d, &delta, &gc, &v, 5, 14);
        tot_pairs += npair;
        tot_tri += ntr;
        tot_fail += fails.len() as i64;
        let flag = if fails.is_empty() {
            String::new()
        } else {
            format!("   <<<<<< {} FAILURES", fails.len())
        };
        println!("{:3}  |V|={:3} pairs={:6} triples={:8}{}", wfcount, v.len(), npair, ntr, flag);
        println!("     {}", decl_str(&td, "T"));
        for (a, b, c) in fails.iter().take(3) {
            println!("     *** a={}", pp(a));
            println!("         b={}", pp(b));
            println!("         c={}", pp(c));
        }
    }
    println!();
    println!(
        "sampled {} declarations, {} well formed; {} pairs, {} triples, {} FAILURES",
        tried, wfcount, tot_pairs, tot_tri, tot_fail
    );
}
