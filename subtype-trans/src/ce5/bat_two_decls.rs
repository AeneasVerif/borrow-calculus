//! `ce5_two_decls` battery — random *two-declaration* contexts (`T` may hold
//! `U`-typed fields), checking transitivity, `Forgettable.of_subtype`, and a
//! forget-clause attack.  Port of `reports/ce5_two_decls.py`.  Reuses
//! `decl_str` from `ce5_random`; iterates `D.types` in insertion order (U, T).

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
    if *rng.choice(&[0u8, 1]) == 0 {
        u32v()
    } else {
        b32v()
    }
}

type Arity = HashMap<Sym, (usize, usize)>;

#[allow(clippy::too_many_arguments)]
fn rand_field(rng: &mut Rng, lfts: &[Sym], tvs: &[Sym], self_t: Sym, others: &[Sym], arity: &Arity, depth: i64) -> Val {
    let mut ch: Vec<&str> = vec!["lit", "var"];
    if depth > 0 {
        ch.push("box");
        ch.push("tuple");
        ch.push("adtself");
        if !others.is_empty() {
            ch.push("adtother");
        }
        if !lfts.is_empty() {
            ch.push("sb");
            ch.push("mb");
            ch.push("ml");
            ch.push("sl");
        }
    }
    let k = *rng.choice(&ch);
    match k {
        "lit" => lit_choice(rng),
        "var" => {
            if !tvs.is_empty() {
                var(*rng.choice(tvs))
            } else {
                u32v()
            }
        }
        "box" => boxed(rand_field(rng, lfts, tvs, self_t, others, arity, depth - 1)),
        "tuple" => {
            let a = rand_field(rng, lfts, tvs, self_t, others, arity, depth - 1);
            let b = rand_field(rng, lfts, tvs, self_t, others, arity, depth - 1);
            tup(vec![a, b])
        }
        "sb" => {
            let l = *rng.choice(lfts);
            let f = rand_field(rng, lfts, tvs, self_t, others, arity, depth - 1);
            sb(Some(l), f)
        }
        "mb" => {
            let f = rand_field(rng, lfts, tvs, self_t, others, arity, depth - 1);
            let l = *rng.choice(lfts);
            mb(Some(l), f.clone(), f)
        }
        "ml" => {
            let l = *rng.choice(lfts);
            let f = rand_field(rng, lfts, tvs, self_t, others, arity, depth - 1);
            ml(Some(l), f)
        }
        "sl" => {
            let l = *rng.choice(lfts);
            let f = rand_field(rng, lfts, tvs, self_t, others, arity, depth - 1);
            sl(Some(l), f)
        }
        "adtself" | "adtother" => {
            let u = if k == "adtself" { self_t } else { *rng.choice(others) };
            let (nl, nt) = arity[&u];
            if nl > 0 && lfts.is_empty() {
                return rand_field(rng, lfts, tvs, self_t, others, arity, depth - 1);
            }
            let als: Vec<Lft> = (0..nl).map(|_| Some(*rng.choice(lfts))).collect();
            let ts: Vec<Val> = (0..nt).map(|_| rand_field(rng, lfts, tvs, self_t, others, arity, depth - 1)).collect();
            adt(u, als, ts)
        }
        _ => unreachable!(),
    }
}

fn rand_decl2(rng: &mut Rng, t: Sym, others: &[Sym], arity: &Arity, force_forget: bool, force_constr: bool) -> TypeDecl {
    let (nlf, ntv) = arity[&t];
    let all_lfts = [intern("p"), intern("q")];
    let all_tvs = [intern("X"), intern("Y")];
    let lfts = &all_lfts[..nlf];
    let tvs = &all_tvs[..ntv];
    let lifetimes: Vec<(Sym, Var)> = lfts.iter().map(|&l| (l, *rng.choice(&VARS))).collect();
    let type_vars: Vec<(Sym, Var)> = tvs.iter().map(|&tv| (tv, *rng.choice(&VARS))).collect();
    let nct = *rng.choice(&[1usize, 1, 2]);
    let mut ctors: Vec<Vec<Val>> = Vec::new();
    for _ in 0..nct {
        let nf = *rng.choice(&[1usize, 1, 2]);
        let ctor: Vec<Val> = (0..nf).map(|_| rand_field(rng, lfts, tvs, t, others, arity, 2)).collect();
        ctors.push(ctor);
    }
    let mov: Option<Vec<bool>> = if rng.unit() < 0.3 {
        Some(tvs.iter().map(|_| rng.unit() < 0.5).collect())
    } else {
        None
    };
    let forget: Option<(bool, Vec<Option<bool>>)> = if force_forget || rng.unit() < 0.6 {
        let ins = rng.unit() < 0.4;
        let cvars: Vec<Option<bool>> = tvs.iter().map(|_| *rng.choice(&[None, Some(false), Some(true)])).collect();
        Some((ins, cvars))
    } else {
        None
    };
    let end: Vec<bool> = tvs.iter().map(|_| rng.unit() < 0.7).collect();
    let mut cons = std::collections::BTreeSet::new();
    if nlf == 2 && (force_constr || rng.unit() < 0.5) {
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

fn values_for(d: &DeclCtx, lfopts: &[Lft], argpool: &[Val], rng: &mut Rng, nval: usize) -> Vec<Val> {
    let mut v: Vec<Val> = argpool.to_vec();
    for &t in &d.order {
        let td = d.lookup(t);
        let (nl, nt) = (td.lifetimes.len(), td.type_vars.len());
        let nctors = td.constructors.len();
        for al in product(lfopts, nl, 16) {
            for ts in product(argpool, nt, 8) {
                v.push(adt(t, al.clone(), ts.clone()));
                for n in 0..nctors {
                    let tf = field_types(d, t, n, &al, &ts);
                    v.push(cons(t, n, al.clone(), ts.clone(), tf));
                }
            }
        }
    }
    let mut seen = HashSet::new();
    v.retain(|x| seen.insert(x.clone()));
    if v.len() > nval {
        let head: Vec<Val> = v[..argpool.len()].to_vec();
        let tail: Vec<Val> = v[argpool.len()..].to_vec();
        let sampled = rng.sample(&tail, nval - head.len());
        let mut out = head;
        out.extend(sampled);
        return out;
    }
    v
}

fn mentions(v: &Val, t: Sym) -> bool {
    match v.node() {
        Node::Lit(_) | Node::Var(_) => false,
        Node::Tuple(xs) => xs.iter().any(|x| mentions(x, t)),
        Node::MutBorrow(_, p, c) => mentions(p, t) || mentions(c, t),
        Node::ShrBorrow(_, x) | Node::MutLoan(_, x) | Node::ShrLoan(_, x) => mentions(x, t),
        Node::Boxed(x) | Node::Bot(x) => mentions(x, t),
        Node::Adt(u, _, ts) => *u == t || ts.iter().any(|x| mentions(x, t)),
        Node::Cons(u, _, _, ts, us) => *u == t || ts.iter().chain(us).any(|x| mentions(x, t)),
    }
}

type Run = (i64, i64, Vec<(Val, Val, Val)>, Vec<(Val, Val, bool)>, Vec<(Val, usize, Vec<Val>)>);

fn run(d: &DeclCtx, delta: &TyVarCtx, g: &LftCtx, vv: &[Val]) -> Run {
    let mut p = Prover::new(d, delta.clone());
    let names: HashSet<Sym> = delta.names.iter().copied().collect();
    let wf: HashMap<Val, bool> = vv.iter().map(|v| (v.clone(), well_formed(d, &names, v))).collect();
    let mut up: HashMap<Val, Vec<Val>> = vv.iter().map(|v| (v.clone(), Vec::new())).collect();
    let mut down: HashMap<Val, Vec<Val>> = vv.iter().map(|v| (v.clone(), Vec::new())).collect();
    let mut npair = 0i64;
    for a in vv {
        for b in vv {
            if p.subtype(g, a, b, 5) {
                up.get_mut(a).unwrap().push(b.clone());
                down.get_mut(b).unwrap().push(a.clone());
                npair += 1;
            }
        }
    }
    let mut tfail = Vec::new();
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
                if !p.subtype(g, a, c, 15) {
                    tfail.push((a.clone(), b.clone(), c.clone()));
                }
            }
        }
    }
    let mut ffail = Vec::new();
    for a in vv {
        if !wf[a] {
            continue;
        }
        let ups = up[a].clone();
        for b in &ups {
            for ins in [false, true] {
                if p.forgettable(g, ins, b, 5) && !p.forgettable(g, ins, a, 15) {
                    ffail.push((a.clone(), b.clone(), ins));
                }
            }
        }
    }
    // forget-clause attack
    let mut afail = Vec::new();
    for &t in &d.order {
        let td = d.lookup(t).clone();
        if td.forget.is_none() {
            continue;
        }
        for v in vv {
            let (u, als, ts) = match v.node() {
                Node::Adt(u, als, ts) => (*u, als.clone(), ts.clone()),
                _ => continue,
            };
            if u != t || !well_formed(d, &names, v) {
                continue;
            }
            if !p.forgettable(g, false, v, 15) {
                continue;
            }
            for n in 0..td.constructors.len() {
                let tf = field_types(d, t, n, &als, &ts);
                if tf.iter().any(|f| !p.forgettable(g, false, f, 15)) {
                    afail.push((v.clone(), n, tf));
                }
            }
        }
    }
    (npair, ntr, tfail, ffail, afail)
}

pub fn main(seed: u64, nctx: usize, force_ref: bool) {
    let (a, b, g) = (intern("a"), intern("b"), intern("g"));
    let (x, y) = (intern("X"), intern("Y"));
    let (u, t) = (intern("U"), intern("T"));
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
        var(x),
    ];
    let delta = TyVarCtx::new(
        [x, y].into_iter().collect(),
        [(x, Cap::Forget(false)), (x, Cap::Move), (y, Cap::Forget(true)), (y, Cap::Move)]
            .into_iter()
            .collect(),
    );
    let ctxs = vec![
        LftCtx::new([a, b].into_iter().collect(), Default::default(), [(a, b)].into_iter().collect()),
        LftCtx::new([a].into_iter().collect(), Default::default(), Default::default()),
        LftCtx::new([a, b].into_iter().collect(), Default::default(), [(a, g)].into_iter().collect()),
    ];
    let (mut tried, mut ok) = (0usize, 0usize);
    let (mut tp, mut tt) = (0i64, 0i64);
    while ok < nctx {
        tried += 1;
        let arity: Arity = [
            (u, (*rng.choice(&[0usize, 1, 2]), *rng.choice(&[1usize, 2]))),
            (t, (*rng.choice(&[0usize, 1, 2]), *rng.choice(&[1usize, 2]))),
        ]
        .into_iter()
        .collect();
        set_universe(&[a, b, g]);
        let ud = rand_decl2(&mut rng, u, &[], &arity, true, true);
        let d_u = DeclCtx::ordered(vec![(u, ud.clone())]);
        if !decl_well_formed(&d_u, u, false) {
            continue;
        }
        set_universe(&[a, b, g]);
        let tdd = rand_decl2(&mut rng, t, &[u], &arity, true, false);
        if force_ref && !tdd.constructors.iter().flatten().any(|f| mentions(f, u)) {
            continue;
        }
        let d = DeclCtx::ordered(vec![(u, ud.clone()), (t, tdd.clone())]);
        set_universe(&[a, b, g]);
        if !(decl_well_formed(&d, u, false) && decl_well_formed(&d, t, false)) {
            continue;
        }
        ok += 1;
        for gc in &ctxs {
            set_universe(&[a, b, g]);
            let v = values_for(&d, &lfopts, &argpool, &mut rng, 120);
            let (npair, ntr, tf, ff, af) = run(&d, &delta, gc, &v);
            tp += npair;
            tt += ntr;
            if !tf.is_empty() || !ff.is_empty() || !af.is_empty() {
                println!(
                    "!!!! {} {} {}",
                    if !tf.is_empty() { "trans" } else { "" },
                    if !ff.is_empty() { "forget-of-subtype" } else { "" },
                    if !af.is_empty() { "adt-vs-cons" } else { "" }
                );
                println!("   U: {}", decl_str(&ud, "U"));
                println!("   T: {}", decl_str(&tdd, "T"));
                println!("   Γ = {}", super::fmt::lftctx_repr(gc));
                for (a, b, c) in tf.iter().take(2) {
                    println!("   TRANS a={} | b={} | c={}", pp(a), pp(b), pp(c));
                }
                for (a, b, i) in ff.iter().take(2) {
                    println!("   FORGET({}) a={} | b={}", if *i { "True" } else { "False" }, pp(a), pp(b));
                }
                for (v, n, tfs) in af.iter().take(2) {
                    let items: Vec<String> = tfs.iter().map(pp).collect();
                    let q: Vec<String> = items.iter().map(|s| format!("'{s}'")).collect();
                    println!("   ATTACK v={} n={} fields=[{}]", pp(v), n, q.join(", "));
                }
            }
        }
        if ok % 10 == 0 {
            println!("  ... {} contexts ({} sampled), {} pairs, {} triples", ok, tried, tp, tt);
        }
    }
    println!();
    println!(
        "{} two-declaration well-formed contexts ({} sampled); {} pairs, {} triples",
        ok, tried, tp, tt
    );
}
