//! ce5 harnesses — `ce5_validate` (the 5-theorem gate) and `ce5_sanity`
//! (33 oracle cases).  Ports of `reports/ce5_validate.py` and
//! `reports/ce5_sanity.py`.  Output must match the Python byte-for-byte.

use std::collections::{BTreeSet, HashMap, HashSet};

thread_local! {
    static QUIET: std::cell::Cell<bool> = const { std::cell::Cell::new(false) };
}
fn quiet() -> bool {
    QUIET.with(|q| q.get())
}
macro_rules! qprintln {
    ($($a:tt)*) => { if !quiet() { println!($($a)*); } };
}

use super::compat::{compat, compat_exact, well_formed};
use super::core::*;
use super::decl::{field_types, DeclCtx, TypeDecl};
use super::declwf::{decl_rec_box, decl_rec_struct, decl_triple, decl_well_formed};
use super::lft::{set_universe, universe, LftCtx};
use super::prover::{Cap, Prover, TyVarCtx};

// ---------------------------------------------------------------------------
// helpers shared with the Python
// ---------------------------------------------------------------------------

/// Python `sorted(names)` printed as a list literal: `['a', 'b']`.
fn pylist_names(syms: &BTreeSet<Sym>) -> String {
    let mut ns: Vec<String> = syms.iter().map(|s| name(*s).to_string()).collect();
    ns.sort();
    let q: Vec<String> = ns.iter().map(|s| format!("'{s}'")).collect();
    format!("[{}]", q.join(", "))
}

/// `itertools.product(items, repeat=n)` in CPython order (rightmost fastest).
fn product<T: Clone>(items: &[T], n: usize) -> Vec<Vec<T>> {
    let mut acc: Vec<Vec<T>> = vec![vec![]];
    for _ in 0..n {
        let mut next = Vec::with_capacity(acc.len() * items.len());
        for row in &acc {
            for it in items {
                let mut r = row.clone();
                r.push(it.clone());
                next.push(r);
            }
        }
        acc = next;
    }
    acc
}

fn dedup_vals(v: Vec<Val>) -> Vec<Val> {
    let mut seen: HashSet<Val> = HashSet::new();
    let mut out = Vec::new();
    for x in v {
        if seen.insert(x.clone()) {
            out.push(x);
        }
    }
    out
}

fn names_set(items: &[&str]) -> BTreeSet<Sym> {
    items.iter().map(|s| intern(s)).collect()
}

// ---------------------------------------------------------------------------
// ce5_validate
// ---------------------------------------------------------------------------

fn build(d: &DeclCtx, t: Option<Sym>, lfopts: &[Lft], args: &[Val], extra_illformed: bool) -> Vec<Val> {
    let mut v: Vec<Val> = args.to_vec();
    if let Some(t) = t {
        let td = d.lookup(t);
        let (nl, nt) = (td.lifetimes.len(), td.type_vars.len());
        let nctors = td.constructors.len();
        for al in product(lfopts, nl).into_iter().take(12) {
            for ts in product(args, nt).into_iter().take(6) {
                v.push(adt(t, al.clone(), ts.clone()));
                for n in 0..nctors {
                    let fts = field_types(d, t, n, &al, &ts);
                    v.push(cons(t, n, al.clone(), ts.clone(), fts));
                }
            }
        }
        if extra_illformed {
            for ts in product(args, nt).into_iter().take(3) {
                let al: Vec<Lft> = (0..nl).map(|_| lfopts[1]).collect();
                v.push(cons(t, 0, al.clone(), ts.clone(), ts.clone())); // bad field
                let mut al2 = al.clone();
                al2.push(None);
                v.push(adt(t, al2, ts.clone())); // bad arity
            }
        }
    }
    dedup_vals(v)
}

#[allow(clippy::too_many_arguments)]
fn run(name_: &str, d: &DeclCtx, delta: &TyVarCtx, g: &LftCtx, vv: &[Val], k: i64, big_k: i64) -> i64 {
    let mut p = Prover::new(d, delta.clone());
    let names: HashSet<Sym> = delta.names.iter().copied().collect();
    let wf: HashMap<Val, bool> = vv
        .iter()
        .map(|v| (v.clone(), well_formed(d, &names, v)))
        .collect();
    let (mut v1, mut v2, mut v3, mut v4, mut v5) = (0i64, 0i64, 0i64, 0i64, 0i64);
    let mut npair = 0i64;

    // al list `[None] + sorted(UNIVERSE)` for V4.
    let mut kills: Vec<Lft> = vec![None];
    kills.extend(universe().into_iter().map(Some)); // universe() is name-sorted

    for a in vv {
        for b in vv {
            if p.subtype(g, a, b, k) {
                npair += 1;
                if wf[a] != wf[b] {
                    v1 += 1;
                    if v1 <= 2 {
                        println!(
                            "   V1 FAIL a={} (wf={}) b={} (wf={})",
                            pp(a),
                            pybool(wf[a]),
                            pp(b),
                            pybool(wf[b])
                        );
                    }
                }
                if wf[a] && !compat(d, a, b) {
                    v2 += 1;
                    if v2 <= 2 {
                        println!("   V2 FAIL a={} b={}", pp(a), pp(b));
                    }
                }
                for &al in &kills {
                    if !p.subtype(&g.kill(al), a, b, big_k) {
                        v4 += 1;
                        if v4 <= 2 {
                            println!(
                                "   V4 FAIL kill({}) a={} b={}",
                                match al {
                                    None => "None".to_string(),
                                    Some(s) => name(s).to_string(),
                                },
                                pp(a),
                                pp(b)
                            );
                        }
                    }
                }
            }
        }
    }

    // V3 : SharedSubtype transitivity.
    let mut sup: HashMap<Val, Vec<Val>> = vv.iter().map(|v| (v.clone(), Vec::new())).collect();
    let mut sdown: HashMap<Val, Vec<Val>> = vv.iter().map(|v| (v.clone(), Vec::new())).collect();
    for a in vv {
        for b in vv {
            if p.shared_subtype(g, a, b, k) {
                sup.get_mut(a).unwrap().push(b.clone());
                sdown.get_mut(b).unwrap().push(a.clone());
            }
        }
    }
    let mut nstr = 0i64;
    for b in vv {
        for a in &sdown[b] {
            for c in &sup[b] {
                nstr += 1;
                if !p.shared_subtype(g, a, c, big_k) {
                    v3 += 1;
                    if v3 <= 2 {
                        println!("   V3 FAIL a={} b={} c={}", pp(a), pp(b), pp(c));
                    }
                }
            }
        }
    }

    for v in vv {
        if p.forgettable(g, false, v, k) && !p.forgettable(g, true, v, big_k) {
            v5 += 1;
            if v5 <= 2 {
                println!("   V5 FAIL v={}", pp(v));
            }
        }
    }

    qprintln!(
        "[{}] |V|={} pairs={} shrtriples={}  V1={} V2={} V3={} V4={} V5={}",
        name_,
        vv.len(),
        npair,
        nstr,
        v1,
        v2,
        v3,
        v4,
        v5
    );
    v1 + v2 + v3 + v4 + v5
}

fn pybool(b: bool) -> &'static str {
    if b {
        "True"
    } else {
        "False"
    }
}

pub fn validate() -> i64 {
    let mut total = 0i64;
    let a = intern("a");
    let b = intern("b");
    let g_ = intern("g");
    let x = intern("X");
    let u32v = litn("u32");
    let b32v = litn("bool");

    let lfopts: Vec<Lft> = vec![None, Some(a), Some(b), Some(g_)];
    let args: Vec<Val> = vec![
        u32v.clone(),
        b32v.clone(),
        boxed(u32v.clone()),
        ml(Some(a), u32v.clone()),
        ml(Some(g_), u32v.clone()),
        sl(Some(a), u32v.clone()),
        bot(u32v.clone()),
        sb(Some(a), u32v.clone()),
        mb(Some(a), u32v.clone(), u32v.clone()),
        mb(Some(a), u32v.clone(), ml(Some(g_), u32v.clone())),
        var(x),
    ];
    let delta = TyVarCtx::new(
        names_set(&["X"]),
        [(x, Cap::Forget(false)), (x, Cap::Move)].into_iter().collect(),
    );
    set_universe(&[a, b, g_]);
    let gs = vec![
        LftCtx::new(
            names_set(&["a", "b"]),
            BTreeSet::new(),
            [(a, b)].into_iter().collect(),
        ),
        LftCtx::new(names_set(&["a"]), BTreeSet::new(), BTreeSet::new()),
    ];
    let empty = DeclCtx::empty();
    for g in &gs {
        let label = format!("no ADT {}", pylist_names(g.live()));
        let v = build(&empty, None, &lfopts, &args, true);
        total += run(&label, &empty, &delta, g, &v, 5, 15);
    }

    let decls: [(&str, TypeDecl); 3] = [
        ("rec_box", decl_rec_box(Var::Cov)),
        ("rec_struct", decl_rec_struct(Var::Cov)),
        ("triple", decl_triple(Var::Cov)),
    ];
    let t = intern("T");
    for (nm, mk) in decls {
        let mut map = HashMap::new();
        map.insert(t, mk);
        let d = DeclCtx::new(map);
        set_universe(&[a, b, g_]);
        assert!(decl_well_formed(&d, t, false), "{nm}");
        set_universe(&[a, b, g_]);
        for g in &gs {
            let label = format!("{} {}", nm, pylist_names(g.live()));
            let v = build(&d, Some(t), &lfopts, &args[..8], true);
            total += run(&label, &d, &delta, g, &v, 5, 15);
        }
    }
    qprintln!();
    qprintln!("TOTAL VALIDATION FAILURES: {total}");
    total
}

/// Repeat the validate compute `n` times with output suppressed — a fair
/// prover-throughput measurement that amortises process startup.
pub fn bench(n: usize) -> i64 {
    QUIET.with(|q| q.set(true));
    let mut total = 0;
    for _ in 0..n {
        total += validate();
    }
    QUIET.with(|q| q.set(false));
    total
}

// ---------------------------------------------------------------------------
// ce5_sanity
// ---------------------------------------------------------------------------

struct Checks {
    rows: Vec<(String, String, String, bool)>,
}
impl Checks {
    fn new() -> Checks {
        Checks { rows: Vec::new() }
    }
    fn chk_bool(&mut self, name_: &str, got: bool, want: bool) {
        self.rows.push((
            name_.to_string(),
            pybool(got).to_string(),
            pybool(want).to_string(),
            got == want,
        ));
    }
    fn chk_repr(&mut self, name_: &str, got: &[Val], want: &[Val]) {
        self.rows.push((
            name_.to_string(),
            repr_val_tuple(got),
            repr_val_tuple(want),
            got == want,
        ));
    }
}

pub fn sanity() -> bool {
    let a = intern("a");
    let b = intern("b");
    let g_ = intern("g");
    let x = intern("X");
    let t = intern("T");

    set_universe(&[a, b, g_]);
    let g = LftCtx::new(
        names_set(&["a", "b"]),
        BTreeSet::new(),
        [(a, b)].into_iter().collect(),
    );
    let d0 = DeclCtx::empty();
    let mut p0 = Prover::new(
        &d0,
        TyVarCtx::new(names_set(&["X"]), [(x, Cap::Forget(false))].into_iter().collect()),
    );

    use super::lft::{lft_dead, lft_le};
    let mut c = Checks::new();

    // -- lifetimes
    c.chk_bool("LftLe a b", lft_le(&g, Some(a), Some(b)), true);
    c.chk_bool("LftLe b a", lft_le(&g, Some(b), Some(a)), false);
    c.chk_bool("LftDead g", lft_dead(&g, Some(g_)), true);
    c.chk_bool("LftDead None", lft_dead(&g, None), true);
    c.chk_bool("LftDead a", lft_dead(&g, Some(a)), false);
    c.chk_bool("LftLe g a (dead-le)", lft_le(&g, Some(g_), Some(a)), true);
    c.chk_bool("LftLe a g", lft_le(&g, Some(a), Some(g_)), false);

    let g2 = LftCtx::new(
        names_set(&["a", "b"]),
        BTreeSet::new(),
        [(a, g_)].into_iter().collect(),
    );
    c.chk_bool("Lft-Le-Dead: a dead in G2", lft_dead(&g2, Some(a)), true);

    // -- basic subtyping
    let u32v = litn("u32");
    c.chk_bool("refl", p0.subtype(&g, &u32v, &u32v, 3), true);
    c.chk_bool("u32 </= bool", p0.subtype(&g, &u32v, &litn("bool"), 6), false);
    c.chk_bool(
        "mutBorrow a->b",
        p0.subtype(&g, &mb(Some(a), u32v.clone(), u32v.clone()), &mb(Some(b), u32v.clone(), u32v.clone()), 6),
        false,
    );
    c.chk_bool(
        "mutBorrow b->a",
        p0.subtype(&g, &mb(Some(b), u32v.clone(), u32v.clone()), &mb(Some(a), u32v.clone(), u32v.clone()), 6),
        true,
    );
    c.chk_bool(
        "mutLoan a->b",
        p0.subtype(&g, &ml(Some(a), u32v.clone()), &ml(Some(b), u32v.clone()), 6),
        true,
    );
    c.chk_bool(
        "mutLoan b->a",
        p0.subtype(&g, &ml(Some(b), u32v.clone()), &ml(Some(a), u32v.clone()), 6),
        false,
    );
    c.chk_bool("bot", p0.subtype(&g, &u32v, &bot(u32v.clone()), 6), true);
    c.chk_bool(
        "mutLoanSame",
        p0.subtype(&g, &u32v, &ml(Some(a), u32v.clone()), 6),
        true,
    );
    c.chk_bool(
        "mutLoanDeadLeft live",
        p0.subtype(&g, &ml(Some(a), u32v.clone()), &u32v, 6),
        false,
    );
    c.chk_bool(
        "mutLoanDeadLeft dead",
        p0.subtype(&g, &ml(Some(g_), u32v.clone()), &u32v, 6),
        true,
    );

    // -- Forgettable
    c.chk_bool("forget lit", p0.forgettable(&g, false, &u32v, 4), true);
    c.chk_bool("forget var X (false)", p0.forgettable(&g, false, &var(x), 4), true);
    c.chk_bool(
        "forget mutLoan live outside",
        p0.forgettable(&g, false, &ml(Some(a), u32v.clone()), 4),
        false,
    );
    c.chk_bool(
        "forget mutLoan live inside",
        p0.forgettable(&g, true, &ml(Some(a), u32v.clone()), 4),
        true,
    );
    c.chk_bool(
        "forget mutLoan dead outside",
        p0.forgettable(&g, false, &ml(Some(g_), u32v.clone()), 4),
        true,
    );

    // -- Compat
    c.chk_bool("Compat loan strip", compat(&d0, &ml(Some(a), u32v.clone()), &u32v), true);
    c.chk_bool(
        "Compat exact loan strip",
        compat_exact(&d0, &ml(Some(a), u32v.clone()), &u32v, 5),
        true,
    );
    c.chk_bool("Compat bot strip", compat(&d0, &bot(u32v.clone()), &u32v), true);
    c.chk_bool("Compat differ", compat(&d0, &u32v, &litn("bool")), false);
    c.chk_bool("Compat exact differ", compat_exact(&d0, &u32v, &litn("bool"), 5), false);

    // -- a declaration:  struct T<+X> { T<X> }  (recursive!)
    let t_rec = TypeDecl {
        type_vars: vec![(x, Var::Cov)],
        constructors: vec![vec![adt(t, vec![], vec![var(x)])]],
        end: vec![true],
        ..Default::default()
    }
    .finish();
    let mut map = HashMap::new();
    map.insert(t, t_rec);
    let d1 = DeclCtx::new(map);
    let mut p1 = Prover::new(&d1, TyVarCtx::new(names_set(&["X"]), BTreeSet::new()));

    let ta = adt(t, vec![], vec![u32v.clone()]);
    c.chk_repr(
        "fieldTypes T [u32]",
        &field_types(&d1, t, 0, &[], &[u32v.clone()]),
        &[ta.clone()],
    );
    let cons_rec = cons(t, 0, vec![], vec![u32v.clone()], vec![ta.clone()]);
    c.chk_bool("adtStruct rec", p1.subtype(&g, &ta, &cons_rec, 6), true);
    c.chk_bool("consAdt rec", p1.subtype(&g, &cons_rec, &ta, 6), true);
    c.chk_bool(
        "wf T<u32>",
        well_formed(&d1, &names_set(&["X"]).into_iter().collect(), &ta),
        true,
    );
    c.chk_bool(
        "wf T.C0<u32>(T<u32>)",
        well_formed(&d1, &names_set(&["X"]).into_iter().collect(), &cons_rec),
        true,
    );

    let nbad = c.rows.iter().filter(|r| !r.3).count();
    for (n, got, want, okb) in &c.rows {
        println!(
            "{} {} -> {} (want {} )",
            if *okb { "ok  " } else { "FAIL" },
            n,
            got,
            want
        );
    }
    println!();
    println!("{}/{} passed", c.rows.len() - nbad, c.rows.len());
    nbad == 0
}
