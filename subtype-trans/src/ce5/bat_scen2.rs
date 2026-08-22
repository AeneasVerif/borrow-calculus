//! `ce5_scen2` battery — five hand-built scenarios: distinct-Compat borrows, an
//! ADT with lifetime params at every variance + constraints, a two-constructor
//! enum, ill-formed middles/targets in both Compat modes, and contra/invariant
//! recursive parameters.  Port of `reports/ce5_scen2.py`.

use std::collections::{HashMap, HashSet};

use super::compat::{layout, set_compat_mode, well_formed};
use super::core::*;
use super::decl::{field_types, DeclCtx, TypeDecl};
use super::gen::{b32v, u32v};
use super::lft::{set_universe, LftCtx};
use super::prover::{Cap, Prover, TyVarCtx};

fn product_lft(items: &[Lft], n: usize) -> Vec<Vec<Lft>> {
    let mut acc = vec![vec![]];
    for _ in 0..n {
        let mut next = Vec::new();
        for row in &acc {
            for &it in items {
                let mut r = row.clone();
                r.push(it);
                next.push(r);
            }
        }
        acc = next;
    }
    acc
}

fn dedup(mut v: Vec<Val>) -> Vec<Val> {
    let mut seen = HashSet::new();
    v.retain(|x| seen.insert(x.clone()));
    v
}

struct Result {
    name: String,
    nv: usize,
    npair: i64,
    ntr: i64,
    tf: usize,
    ff: usize,
}

fn scan(
    results: &mut Vec<Result>,
    name_: &str,
    d: &DeclCtx,
    delta: &TyVarCtx,
    g: &LftCtx,
    vv: &[Val],
    k: i64,
    big_k: i64,
    show: usize,
    check_forget: bool,
) {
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
    let mut fails: Vec<(Val, Val, Val)> = Vec::new();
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
    let mut ffails: Vec<(Val, Val, bool)> = Vec::new();
    if check_forget {
        for a in vv {
            if !wf[a] {
                continue;
            }
            let ups = up[a].clone();
            for b in &ups {
                for ins in [false, true] {
                    if p.forgettable(g, ins, b, k) && !p.forgettable(g, ins, a, big_k) {
                        ffails.push((a.clone(), b.clone(), ins));
                    }
                }
            }
        }
    }
    println!(
        "[{}] |V|={} pairs={} triples={}  TRANS-FAIL={}  FORGET-FAIL={}",
        name_,
        vv.len(),
        npair,
        ntr,
        fails.len(),
        ffails.len()
    );
    for (a, b, c) in fails.iter().take(show) {
        println!("   *** TRANS  a={} | b={} | c={}", pp(a), pp(b), pp(c));
    }
    for (a, b, ins) in ffails.iter().take(show) {
        println!("   *** FORGET(inside={})  a={} | b={}", pyb(*ins), pp(a), pp(b));
    }
    results.push(Result {
        name: name_.to_string(),
        nv: vv.len(),
        npair,
        ntr,
        tf: fails.len(),
        ff: ffails.len(),
    });
}

fn pyb(b: bool) -> &'static str {
    if b {
        "True"
    } else {
        "False"
    }
}

fn scen_borrows(results: &mut Vec<Result>) {
    let (a, b, g) = (intern("a"), intern("b"), intern("g"));
    set_universe(&[a, b, g]);
    let gc = LftCtx::new([a, b].into_iter().collect(), Default::default(), [(a, b)].into_iter().collect());
    let d = DeclCtx::empty();
    let (x, y) = (intern("X"), intern("Y"));
    let delta = TyVarCtx::new(
        [x, y].into_iter().collect(),
        [(x, Cap::Forget(false)), (y, Cap::Forget(true))].into_iter().collect(),
    );
    let lfts = [None, Some(a), Some(b), Some(g)];
    let base = vec![u32v(), b32v(), var(x), var(y)];
    let mut lvl1 = base.clone();
    for v in &base {
        for l in lfts {
            lvl1.push(ml(l, v.clone()));
            lvl1.push(sl(l, v.clone()));
            lvl1.push(sb(l, v.clone()));
        }
        lvl1.push(boxed(v.clone()));
        lvl1.push(bot(v.clone()));
    }
    let mut order: Vec<Val> = Vec::new();
    let mut byl: HashMap<Val, Vec<Val>> = HashMap::new();
    for v in &lvl1 {
        let key = layout(v);
        if !byl.contains_key(&key) {
            order.push(key.clone());
            byl.insert(key.clone(), Vec::new());
        }
        byl.get_mut(&key).unwrap().push(v.clone());
    }
    let mut vv = lvl1.clone();
    for key in &order {
        let cls = &byl[key];
        for p in cls {
            for c in cls {
                for l in lfts {
                    vv.push(mb(l, p.clone(), c.clone()));
                }
            }
        }
    }
    let vv = dedup(vv);
    scan(results, "borrows(distinct promise/current)", &d, &delta, &gc, &vv, 5, 14, 6, true);
}

fn scen_lft_adt(results: &mut Vec<Result>) {
    let (a, b, g) = (intern("a"), intern("b"), intern("g"));
    let (p, q, r, x, s) = (intern("p"), intern("q"), intern("r"), intern("X"), intern("S"));
    set_universe(&[a, b, g]);
    let gc = LftCtx::new([a, b].into_iter().collect(), Default::default(), [(a, b)].into_iter().collect());
    let sd = TypeDecl {
        lifetimes: vec![(p, Var::Cov), (q, Var::Contra), (r, Var::Inv)],
        type_vars: vec![(x, Var::Cov)],
        constructors: vec![vec![tup(vec![
            sb(Some(p), var(x)),
            ml(Some(q), var(x)),
            mb(Some(r), var(x), var(x)),
        ])]],
        forget: Some((false, vec![Some(false)])),
        end: vec![true],
        mov: None,
        lifetime_constraints: [(p, q)].into_iter().collect(),
    }
    .finish();
    let mut m = HashMap::new();
    m.insert(s, sd);
    let d = DeclCtx::new(m);
    let delta = TyVarCtx::new([x].into_iter().collect(), [(x, Cap::Forget(false))].into_iter().collect());
    let lf = [None, Some(a), Some(b), Some(g)];
    let mut vv = vec![u32v(), b32v()];
    let args = vec![u32v(), b32v(), boxed(u32v()), ml(Some(a), u32v()), bot(u32v())];
    for al in product_lft(&lf, 3) {
        for t in &args {
            vv.push(adt(s, al.clone(), vec![t.clone()]));
            let tf = field_types(&d, s, 0, &al, &[t.clone()]);
            vv.push(cons(s, 0, al.clone(), vec![t.clone()], tf));
        }
    }
    let vv = dedup(vv);
    scan(results, "adt with lifetime params + constraints", &d, &delta, &gc, &vv, 5, 14, 6, true);
}

fn scen_enum(results: &mut Vec<Result>) {
    let (a, g) = (intern("a"), intern("g"));
    let (x, e) = (intern("X"), intern("E"));
    set_universe(&[a, g]);
    let gc = LftCtx::new([a].into_iter().collect(), Default::default(), Default::default());
    let ed = TypeDecl {
        type_vars: vec![(x, Var::Cov)],
        constructors: vec![vec![var(x)], vec![adt(e, vec![], vec![var(x)]), var(x)]],
        end: vec![true],
        ..Default::default()
    }
    .finish();
    let mut m = HashMap::new();
    m.insert(e, ed);
    let d = DeclCtx::new(m);
    let delta = TyVarCtx::new([x].into_iter().collect(), Default::default());
    let args = vec![u32v(), b32v(), ml(Some(a), u32v()), ml(Some(g), u32v()), bot(u32v()), boxed(u32v())];
    let mut vv = vec![u32v(), b32v()];
    for t in &args {
        vv.push(adt(e, vec![], vec![t.clone()]));
        for n in [0usize, 1] {
            let tf = field_types(&d, e, n, &[], &[t.clone()]);
            vv.push(cons(e, n, vec![], vec![t.clone()], tf));
        }
    }
    for t in args.iter().take(3) {
        let inner = adt(e, vec![], vec![t.clone()]);
        vv.push(adt(e, vec![], vec![inner.clone()]));
        for n in [0usize, 1] {
            let tf = field_types(&d, e, n, &[], &[inner.clone()]);
            vv.push(cons(e, n, vec![], vec![inner.clone()], tf));
        }
    }
    let vv = dedup(vv);
    scan(results, "enum (2 ctors, recursive)", &d, &delta, &gc, &vv, 6, 16, 6, true);
}

fn scen_illformed(results: &mut Vec<Result>) {
    let (a, g) = (intern("a"), intern("g"));
    let (x, t, u) = (intern("X"), intern("T"), intern("U"));
    set_universe(&[a, g]);
    let gc = LftCtx::new([a].into_iter().collect(), Default::default(), Default::default());
    let td = TypeDecl {
        type_vars: vec![(x, Var::Cov)],
        constructors: vec![vec![boxed(adt(t, vec![], vec![var(x)]))]],
        end: vec![true],
        ..Default::default()
    }
    .finish();
    let mut m = HashMap::new();
    m.insert(t, td);
    let d = DeclCtx::new(m);
    let delta = TyVarCtx::new([x].into_iter().collect(), Default::default());
    let args = vec![u32v(), b32v(), ml(Some(a), u32v()), bot(u32v())];
    let mut vv = vec![u32v(), b32v(), boxed(u32v()), bot(u32v()), ml(Some(a), u32v()), ml(Some(g), u32v())];
    for tt in &args {
        vv.push(adt(t, vec![], vec![tt.clone()]));
        let tf = field_types(&d, t, 0, &[], &[tt.clone()]);
        vv.push(cons(t, 0, vec![], vec![tt.clone()], tf));
    }
    for tt in args.iter().take(2) {
        vv.push(cons(t, 0, vec![], vec![tt.clone()], vec![tt.clone()])); // field not Compat
        vv.push(cons(t, 0, vec![], vec![tt.clone()], vec![boxed(adt(t, vec![], vec![tt.clone()])), tt.clone()])); // 2 fields
        vv.push(adt(t, vec![], vec![tt.clone(), tt.clone()])); // wrong arity
        vv.push(adt(u, vec![], vec![tt.clone()])); // undeclared
        vv.push(cons(u, 0, vec![], vec![tt.clone()], vec![tt.clone()])); // undeclared
        vv.push(adt(u, vec![Some(a)], vec![]));
    }
    let vv = dedup(vv);
    let xs: HashSet<Sym> = [x].into_iter().collect();
    let nill = vv.iter().filter(|v| !well_formed(&d, &xs, v)).count();
    println!("   ({} of {} values are ill formed)", nill, vv.len());
    scan(results, "ill-formed middles/targets, undeclared ADTs", &d, &delta, &gc, &vv, 6, 16, 6, true);
    println!("   -- rerun with the exact (height-bounded) Compat --");
    set_compat_mode(true, 8);
    scan(results, "ill-formed, exact Compat", &d, &delta, &gc, &vv, 6, 16, 6, true);
    set_compat_mode(false, 8);
}

fn scen_variance(results: &mut Vec<Result>) {
    let (a, b, g) = (intern("a"), intern("b"), intern("g"));
    let (x, t) = (intern("X"), intern("T"));
    set_universe(&[a, b, g]);
    let gc = LftCtx::new([a, b].into_iter().collect(), Default::default(), [(a, b)].into_iter().collect());
    for (nm, vnc) in [("contravariant", Var::Contra), ("invariant", Var::Inv)] {
        let td = TypeDecl {
            type_vars: vec![(x, vnc)],
            constructors: vec![vec![boxed(adt(t, vec![], vec![var(x)]))]],
            end: vec![true],
            ..Default::default()
        }
        .finish();
        let mut m = HashMap::new();
        m.insert(t, td);
        let d = DeclCtx::new(m);
        let delta = TyVarCtx::new([x].into_iter().collect(), Default::default());
        let args = vec![
            u32v(), b32v(), ml(Some(a), u32v()), ml(Some(g), u32v()), bot(u32v()), boxed(u32v()),
            sb(Some(a), u32v()), sb(Some(b), u32v()),
        ];
        let mut vv = vec![u32v(), b32v()];
        for t2 in &args {
            vv.push(adt(t, vec![], vec![t2.clone()]));
            let tf = field_types(&d, t, 0, &[], &[t2.clone()]);
            vv.push(cons(t, 0, vec![], vec![t2.clone()], tf));
        }
        for t2 in args.iter().take(4) {
            let inner = adt(t, vec![], vec![t2.clone()]);
            vv.push(adt(t, vec![], vec![inner.clone()]));
            let tf = field_types(&d, t, 0, &[], &[inner.clone()]);
            vv.push(cons(t, 0, vec![], vec![inner.clone()], tf));
        }
        let vv = dedup(vv);
        scan(results, &format!("recursive T with {nm} parameter"), &d, &delta, &gc, &vv, 6, 16, 6, true);
    }
}

pub fn main(which: &str) {
    let mut results: Vec<Result> = Vec::new();
    let all: [(&str, fn(&mut Vec<Result>)); 5] = [
        ("scen_borrows", scen_borrows),
        ("scen_lft_adt", scen_lft_adt),
        ("scen_enum", scen_enum),
        ("scen_illformed", scen_illformed),
        ("scen_variance", scen_variance),
    ];
    for (nm, f) in all {
        if which == "all" || which == nm {
            f(&mut results);
        }
    }
    println!();
    println!("SUMMARY  name | |V| | pairs | triples | trans-fail | forget-fail");
    for r in &results {
        println!(
            "   {:<42} {:5} {:7} {:9} {:6} {:6}",
            r.name, r.nv, r.npair, r.ntr, r.tf, r.ff
        );
    }
}
