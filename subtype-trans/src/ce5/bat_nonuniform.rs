//! `ce5_nonuniform` battery — non-uniform recursion `struct T⟨=p ; +X⟩ =
//! C0( T⟨p, Box⟨X⟩⟩ )`, whose unfolding is non-stationary.  Port of
//! `reports/ce5_nonuniform.py`.  The unfolded-ADT shape the field case must
//! terminate on.

use std::collections::{HashMap, HashSet};

use super::compat::well_formed;
use super::core::*;
use super::decl::{field_types, DeclCtx, TypeDecl};
use super::declwf::decl_well_formed;
use super::fmt::{pybool, pylist, pylist_quoted};
use super::gen::{b32v, u32v};
use super::lft::{set_universe, LftCtx};
use super::prover::{Cap, Prover, TyVarCtx};

fn decl_nonuniform() -> TypeDecl {
    let (p, x, t) = (intern("p"), intern("X"), intern("T"));
    TypeDecl {
        lifetimes: vec![(p, Var::Inv)],
        type_vars: vec![(x, Var::Cov)],
        constructors: vec![vec![adt(t, vec![Some(p)], vec![boxed(var(x))])]],
        end: vec![true],
        ..Default::default()
    }
    .finish()
}

fn hmin(p: &mut Prover, g: &LftCtx, a: &Val, b: &Val, kmax: i64) -> Option<i64> {
    if a == b {
        return Some(0);
    }
    for k in 1..=kmax {
        if p.subtype(g, a, b, k) {
            return Some(k);
        }
    }
    None
}

fn opt_i(x: Option<i64>) -> String {
    match x {
        None => "None".to_string(),
        Some(v) => v.to_string(),
    }
}

pub fn main() {
    let (a, b, g) = (intern("a"), intern("b"), intern("g"));
    let (x, t) = (intern("X"), intern("T"));
    set_universe(&[a, b, g]);
    let gc = LftCtx::new(
        [a, b].into_iter().collect(),
        Default::default(),
        [(a, b)].into_iter().collect(),
    );
    let mut m = HashMap::new();
    m.insert(t, decl_nonuniform());
    let d = DeclCtx::new(m);
    println!("declaration: struct T⟨=p ; +X⟩ = C0( T⟨p, Box⟨X⟩⟩ )");
    let ok = decl_well_formed(&d, t, true);
    println!("  D.WellFormed = {}", pybool(ok));
    set_universe(&[a, b, g]);
    let delta = TyVarCtx::new([x].into_iter().collect(), [(x, Cap::Forget(false))].into_iter().collect());
    let mut p = Prover::new(&d, delta.clone());

    let u32 = u32v();
    let b32 = b32v();
    let xs: HashSet<Sym> = [x].into_iter().collect();

    println!();
    println!("unfolding is non-stationary:");
    let mut tv = u32.clone();
    for _ in 0..4 {
        let v = adt(t, vec![Some(a)], vec![tv.clone()]);
        let fts = field_types(&d, t, 0, &[Some(a)], &[tv.clone()]);
        let items: Vec<String> = fts.iter().map(pp).collect();
        println!("   fieldTypes({}) = {}", pp(&v), pylist_quoted(&items));
        tv = boxed(tv);
    }

    // W_n(t): the n-fold unfolded, well-formed constructor value
    fn w(n: usize, tval: &Val, t: Sym, a: Sym) -> Val {
        if n == 0 {
            adt(t, vec![Some(a)], vec![tval.clone()])
        } else {
            cons(t, 0, vec![Some(a)], vec![tval.clone()], vec![w(n - 1, &boxed(tval.clone()), t, a)])
        }
    }

    println!();
    println!("the n-fold unfolded values (all Value.WellFormed?):");
    for n in 0..5 {
        let wn = w(n, &u32, t, a);
        println!("   W_{} = {}   wf={}", n, pp(&wn), pybool(well_formed(&d, &xs, &wn)));
    }

    println!();
    println!("Forgettable of the folded ADT (only Forgettable-Struct applies,");
    println!("since forget = none) -- height needed, if any:");
    let folded = adt(t, vec![Some(a)], vec![u32.clone()]);
    let mut found = false;
    for k in 1..25 {
        if p.forgettable(&gc, false, &folded, k) {
            println!("   derivable at height {k}");
            found = true;
            break;
        }
    }
    if !found {
        println!("   NOT derivable up to height 24  <-- infinite-regress witness");
    }

    let km = 24;
    println!();
    println!("h(W_n(u32), W_m(u32)):");
    for n in 0..6 {
        let row: Vec<String> = (0..6)
            .map(|mm| opt_i(hmin(&mut p, &gc, &w(n, &u32, t, a), &w(mm, &u32, t, a), km)))
            .collect();
        println!("   n={} : {}", n, pylist(&row));
    }

    println!();
    println!("transitivity over the family (a=W_n, b=W_N, c=W_m):");
    let mut bad = 0;
    // worst = (excess, Option<(n,N,m,h,hab,hbc)>)
    let mut worst_e: i64 = 0;
    let mut worst_inner: Option<(usize, usize, usize, i64, Option<i64>, Option<i64>)> = None;
    for nn in 0..7 {
        for n in 0..6 {
            for mm in 0..6 {
                let (av, bv, cv) = (w(n, &u32, t, a), w(nn, &u32, t, a), w(mm, &u32, t, a));
                if p.subtype(&gc, &av, &bv, km) && p.subtype(&gc, &bv, &cv, km) {
                    match hmin(&mut p, &gc, &av, &cv, km) {
                        None => {
                            println!("   *** FAILURE n={n} N={nn} m={mm}");
                            bad += 1;
                        }
                        Some(h) => {
                            let hab = hmin(&mut p, &gc, &av, &bv, km);
                            let hbc = hmin(&mut p, &gc, &bv, &cv, km);
                            let e = h - hab.unwrap_or(0).max(hbc.unwrap_or(0));
                            if e > worst_e {
                                worst_e = e;
                                worst_inner = Some((n, nn, mm, h, hab, hbc));
                            }
                        }
                    }
                }
            }
        }
    }
    let worst_repr = match worst_inner {
        None => format!("({worst_e}, None)"),
        Some((n, nn, mm, h, hab, hbc)) => format!(
            "({}, ({}, {}, {}, {}, {}, {}))",
            worst_e, n, nn, mm, h, opt_i(hab), opt_i(hbc)
        ),
    };
    println!(
        "   failures: {bad} ; worst excess h(a,c)-max(h(a,b),h(b,c)) = {worst_repr}"
    );

    // full scan over a mixed value set built on this declaration
    println!();
    println!("full triple scan over a value set for this declaration:");
    let args = vec![
        u32.clone(),
        b32.clone(),
        boxed(u32.clone()),
        ml(Some(a), u32.clone()),
        ml(Some(g), u32.clone()),
        bot(u32.clone()),
        sb(Some(a), u32.clone()),
    ];
    let mut vv: Vec<Val> = Vec::new();
    for l in [None, Some(a), Some(b), Some(g)] {
        for tt in &args {
            vv.push(adt(t, vec![l], vec![tt.clone()]));
            let fts = field_types(&d, t, 0, &[l], &[tt.clone()]);
            vv.push(cons(t, 0, vec![l], vec![tt.clone()], fts));
        }
    }
    vv.extend(args.iter().cloned());
    for n in 0..4 {
        vv.push(w(n, &u32, t, a));
    }
    for n in 0..3 {
        vv.push(w(n, &b32, t, a));
    }
    // dedup preserving order
    let mut seen = HashSet::new();
    vv.retain(|v| seen.insert(v.clone()));

    let wf: HashMap<Val, bool> = vv.iter().map(|v| (v.clone(), well_formed(&d, &xs, v))).collect();
    let mut up: HashMap<Val, Vec<Val>> = vv.iter().map(|v| (v.clone(), Vec::new())).collect();
    let mut down: HashMap<Val, Vec<Val>> = vv.iter().map(|v| (v.clone(), Vec::new())).collect();
    let mut npair = 0;
    for aa in &vv {
        for bb in &vv {
            if p.subtype(&gc, aa, bb, 6) {
                up.get_mut(aa).unwrap().push(bb.clone());
                down.get_mut(bb).unwrap().push(aa.clone());
                npair += 1;
            }
        }
    }
    let mut fails = 0;
    let mut ntr = 0;
    for bb in &vv {
        let downs = down[bb].clone();
        for aa in &downs {
            if !wf[aa] {
                continue;
            }
            let ups = up[bb].clone();
            for cc in &ups {
                ntr += 1;
                if !p.subtype(&gc, aa, cc, 18) {
                    fails += 1;
                    println!("   *** a={} | b={} | c={}", pp(aa), pp(bb), pp(cc));
                }
            }
        }
    }
    println!("   |V|={} pairs={} triples={} FAILURES={}", vv.len(), npair, ntr, fails);
}
