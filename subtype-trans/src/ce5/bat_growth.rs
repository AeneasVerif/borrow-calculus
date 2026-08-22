//! `ce5_growth` battery — how the minimal derivation height grows through a big
//! middle term, over the unbounded-unfolding ADT families.  Port of
//! `reports/ce5_growth.py`.  Directly relevant to the termination measure the
//! Lean field case needs.

use std::collections::{HashMap, HashSet};

use super::compat::well_formed;
use super::core::*;
use super::decl::DeclCtx;
use super::declwf::{decl_rec_box, decl_rec_struct};
use super::gen::*;
use super::lft::LftCtx;
use super::prover::{Prover, TyVarCtx};

fn dctx(td: super::decl::TypeDecl) -> DeclCtx {
    let mut m = HashMap::new();
    m.insert(intern("T"), td);
    DeclCtx::new(m)
}

/// `hmin` — the minimal derivation height for `a<=b`, or `None`.
pub fn hmin(p: &mut Prover, g: &LftCtx, a: &Val, b: &Val, kmax: i64) -> Option<i64> {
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

type Worst = (i64, i64, i64, i64, Val, Val, Val);

fn scan(name_: &str, d: &DeclCtx, delta: &TyVarCtx, g: &LftCtx, vv: &[Val], k: i64, kmax: i64, top: usize) {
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
    let mut worst: Vec<Worst> = Vec::new();
    let mut fails: Vec<(Val, Val, Val, Option<i64>, Option<i64>)> = Vec::new();
    let mut ntr = 0usize;
    for b in vv {
        let downs = down[b].clone();
        for a in &downs {
            if !wf[a] {
                continue;
            }
            let hab = hmin(&mut p, g, a, b, kmax);
            let ups = up[b].clone();
            for c in &ups {
                ntr += 1;
                let hbc = hmin(&mut p, g, b, c, kmax);
                let hac = hmin(&mut p, g, a, c, kmax);
                match hac {
                    None => fails.push((a.clone(), b.clone(), c.clone(), hab, hbc)),
                    Some(hac) => {
                        let excess = hac - hab.unwrap_or(0).max(hbc.unwrap_or(0));
                        worst.push((excess, hac, hab.unwrap_or(0), hbc.unwrap_or(0), a.clone(), b.clone(), c.clone()));
                    }
                }
            }
        }
    }
    // `worst.sort(key=lambda t: (-t[0], -t[1]))` — stable.
    worst.sort_by(|x, y| (-x.0, -x.1).cmp(&(-y.0, -y.1)));
    println!("[{}] |V|={} triples={} failures={}", name_, vv.len(), ntr, fails.len());
    if !worst.is_empty() {
        let maxc = worst.iter().map(|w| w.1).max().unwrap();
        println!("   max height of composite      : {maxc}");
        println!("   max excess h(a,c)-max(h,h)   : {}", worst[0].0);
        for w in worst.iter().take(top) {
            println!("   excess={} h(a,c)={} h(a,b)={} h(b,c)={}", w.0, w.1, w.2, w.3);
            println!("       a = {}", pp(&w.4));
            println!("       b = {}", pp(&w.5));
            println!("       c = {}", pp(&w.6));
        }
    }
    for f in fails.iter().take(5) {
        println!(
            "   *** FAILURE  a={}  b={}  c={} (h_ab={} h_bc={})",
            pp(&f.0),
            pp(&f.1),
            pp(&f.2),
            opt_i(f.3),
            opt_i(f.4)
        );
    }
}

fn opt_i(x: Option<i64>) -> String {
    match x {
        None => "None".to_string(),
        Some(v) => v.to_string(),
    }
}

fn useset(items: &[&'static str]) -> HashSet<&'static str> {
    items.iter().copied().collect()
}

fn deep_family() {
    let (a, b, g) = (intern("a"), intern("b"), intern("g"));
    let _ = (a, b, g);
    let x = intern("X");
    let t = intern("T");
    let d = dctx(decl_rec_box(Var::Cov));
    let delta = TyVarCtx::new([x].into_iter().collect(), Default::default());
    let gc = std_ctx();
    let mut p = Prover::new(&d, delta.clone());

    let u = |n: usize, tval: &Val| -> Val {
        let mut v = adt(t, vec![], vec![tval.clone()]);
        for _ in 0..n {
            v = cons(t, 0, vec![], vec![tval.clone()], vec![boxed(v)]);
        }
        v
    };
    let u32 = u32v();
    let xs: HashSet<Sym> = [x].into_iter().collect();

    println!("well-formedness of the family:");
    for n in 0..5 {
        println!(
            "   U_{}(u32) wf = {}   {}",
            n,
            crate::ce5::fmt::pybool(well_formed(&d, &xs, &u(n, &u32))),
            pp(&u(n, &u32))
        );
    }
    println!();
    println!("minimal heights h(U_n(u32), U_m(u32)):");
    let km = 26;
    for n in 0..6 {
        let row: Vec<String> = (0..6).map(|m| opt_i(hmin(&mut p, &gc, &u(n, &u32), &u(m, &u32), km))).collect();
        println!("   n={} : {}", n, crate::ce5::fmt::pylist(&row));
    }
    println!();
    println!("transitivity through a big middle:  U_n <= U_N <= U_m  (N large)");
    let mut bad = 0;
    for nn in 0..7 {
        for n in 0..5 {
            for m in 0..5 {
                let (av, bv, cv) = (u(n, &u32), u(nn, &u32), u(m, &u32));
                if p.subtype(&gc, &av, &bv, km) && p.subtype(&gc, &bv, &cv, km) {
                    if hmin(&mut p, &gc, &av, &cv, km).is_none() {
                        println!("   *** FAILURE n={n} N={nn} m={m}");
                        bad += 1;
                    }
                }
            }
        }
    }
    println!("   failures: {bad}");
}

pub fn main(which: &str) {
    let x = intern("X");
    match which {
        "rec_box" => {
            let (a, g) = (intern("a"), intern("g"));
            let d = dctx(decl_rec_box(Var::Cov));
            let delta = TyVarCtx::new([x].into_iter().collect(), Default::default());
            let gc = std_ctx();
            let v = gen_values(
                &d,
                &[u32v(), b32v()],
                &[None, Some(a), Some(g)],
                2,
                &[intern("T")],
                4000,
                &useset(&["mutLoan", "bot", "adt", "cons", "box"]),
            );
            scan("rec_box", &d, &delta, &gc, &v, 5, 18, 8);
        }
        "rec_struct" => {
            let (a, g) = (intern("a"), intern("g"));
            let d = dctx(decl_rec_struct(Var::Cov));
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
            scan("rec_struct", &d, &delta, &gc, &v, 5, 18, 8);
        }
        "deep" => deep_family(),
        _ => panic!("unknown ce5_growth mode {which}"),
    }
}
