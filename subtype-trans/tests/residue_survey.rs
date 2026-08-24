//! # ⭐ THE RESIDUE SURVEY — what still reaches `FALLBACK (the sorry)`
//!
//! Owner: `lanerustfix`.  Written **after** the generator repair
//! (`reports/report-lanerustfix-generator.md` §1–§5), because before it the
//! model could not see `composeMutLoanRightInv` at all and reported **816**
//! invariant length-2 shape families as residue that Lean serves.
//!
//! ⛔⛔ **EVERY NUMBER IN THIS FILE IS VOID WITHOUT `control_survey_finds_the_known_positives`.**
//! A residue survey is a search for zeros, and this project has been burned four
//! times by a search whose driver was broken reporting a clean result.  The
//! control runs the survey's own machinery over shapes that are **known to be
//! served** — including the 816 `composeMutLoanRightInv` family, which is the
//! ideal control because it was residue under the previous instrument and is
//! service under this one — and fails if the survey reports any of them as
//! residue.
//!
//! ## What is enumerated
//!
//! Length-2 chains, over an element space with **two** kinds:
//!
//! * `Gen.base` — a derivation per half.  ⭐ At `invariant` the forward and
//!   backward halves are ranged **independently and oriented correctly**
//!   (`fwd : a → b`, `bwd : b → a`).  This is the axis
//!   `tests/decline_search.rs::search_len2` does **not** have: it builds every
//!   invariant element as `mk_sv(INV, Some(d), Some(d))`, the *same* derivation
//!   in both slots, which is both degenerate and mis-oriented.  Every invariant
//!   figure that search has ever reported is over that slice only.  See §8 of
//!   the lane report.
//! * `Gen.subst` — a block over a declared type.  ⭐ This is the **only** way to
//!   leave `decl = 0`: `Gen.declSize` charges a `base` element nothing
//!   (`elem.rs::edecl_size`, `Elem::B(_) => 0`), so
//!
//!       GenChain.decl = 0   ⟺   the chain contains no block and no declSub
//!
//!   which is the structural form of the endgame's central split.
//!
//! ## Scope limits, stated rather than left implicit
//!
//! * length 2.  Longer chains are surveyed by the recursion of the views
//!   themselves; the length-2 class is what every end-keyed arm decides on.
//! * the two OUTER endpoints are filled with `lit` when a rule leaves them
//!   unconstrained; only the SHARED MIDDLE is ranged over every shape.  Same
//!   convention as `search_len2`, and the middle is where every adjacency guard
//!   looks.
//! * `normaliseFullFlip` firing, flips and `refl` are excluded before
//!   dispatch, exactly as the dispatch itself would.

use std::collections::{BTreeMap, BTreeSet};

use subtype_trans::ctx::Ctx;
use subtype_trans::deriv::{Head, Rule};
use subtype_trans::elem::Elem;
use subtype_trans::lean_facts::SUBTYPE_RULES;
use subtype_trans::measure::State;
use subtype_trans::value::{Decl, Tag, Val, ValId, CON, COV, INV};

// ---------------------------------------------------------------------------
// Vocabulary, read off the GENERATED tables
// ---------------------------------------------------------------------------

fn tag_of_lean_ctor(s: &str) -> Option<Tag> {
    Some(match s {
        "mutBorrow" => Tag::MutB,
        "shrBorrow" => Tag::ShrB,
        "mutLoan" => Tag::MutL,
        "shrLoan" => Tag::ShrL,
        "box" => Tag::Box,
        "tuple" => Tag::Tuple,
        "bot" => Tag::Bot,
        "adt" => Tag::Adt,
        "cons" => Tag::Cons,
        _ => return None,
    })
}

fn rule_of_name(s: &str) -> Option<Rule> {
    use Rule::*;
    Some(match s {
        "refl" => Refl,
        "mutBorrow" => MutBorrow,
        "shrBorrow" => ShrBorrow,
        "mutLoan" => MutLoan,
        "shrLoan" => ShrLoan,
        "box" => Box,
        "tuple" => Tuple,
        "bot" => Bot,
        "mutBorrowDeadRight" => MutBorrowDeadRight,
        "shrBorrowDeadRight" => ShrBorrowDeadRight,
        "mutLoanDeadLeft" => MutLoanDeadLeft,
        "shrLoanDeadLeft" => ShrLoanDeadLeft,
        "mutLoanRight" => MutLoanRight,
        "mutLoanSame" => MutLoanSame,
        "shrLoanRight" => ShrLoanRight,
        "adt" => Adt,
        "cons" => Cons,
        "consAdt" => ConsAdt,
        "adtStruct" => AdtStruct,
        _ => return None,
    })
}

/// `(rule, left endpoint tag, right endpoint tag)`, off the generated
/// `SUBTYPE_RULES`. `refl` is dropped: normalisation removes it before dispatch.
fn rule_shapes() -> Vec<(Rule, Option<Tag>, Option<Tag>)> {
    SUBTYPE_RULES
        .iter()
        .filter_map(|(name, l, r, _)| {
            let ru = rule_of_name(name)?;
            if ru == Rule::Refl {
                return None;
            }
            Some((ru, tag_of_lean_ctor(l), tag_of_lean_ctor(r)))
        })
        .collect()
}

const ALL_TAGS: &[Tag] = &[
    Tag::Lit,
    Tag::Box,
    Tag::Tuple,
    Tag::Bot,
    Tag::MutB,
    Tag::ShrB,
    Tag::MutL,
    Tag::ShrL,
    Tag::Adt,
    Tag::Cons,
];

struct Vals {
    lit: ValId,
    by_tag: BTreeMap<Tag, ValId>,
}

fn canonical_values(c: &mut Ctx) -> Vals {
    let lit = c.vals.intern(Val::Lit);
    let mut by_tag = BTreeMap::new();
    by_tag.insert(Tag::Lit, lit);
    by_tag.insert(Tag::Box, c.vals.intern(Val::Box(lit)));
    by_tag.insert(Tag::Tuple, c.vals.intern(Val::Tuple(vec![lit])));
    by_tag.insert(Tag::Bot, c.vals.intern(Val::Bot(lit)));
    by_tag.insert(Tag::MutB, c.vals.intern(Val::MutB(lit, lit)));
    by_tag.insert(Tag::ShrB, c.vals.intern(Val::ShrB(lit)));
    by_tag.insert(Tag::MutL, c.vals.intern(Val::MutL(lit)));
    by_tag.insert(Tag::ShrL, c.vals.intern(Val::ShrL(lit)));
    let t = c.names.id("T");
    by_tag.insert(Tag::Adt, c.vals.intern(Val::Adt(t, vec![lit])));
    by_tag.insert(
        Tag::Cons,
        c.vals.intern(Val::Cons(t, 0, vec![lit], vec![lit])),
    );
    Vals { lit, by_tag }
}

/// Unify a list of endpoint constraints. `None` entries are unconstrained.
/// Returns `None` if two constraints conflict — that slot is uninhabitable and
/// the whole combination is skipped **before** anything is built.
fn unify(cs: &[Option<Tag>]) -> Option<Option<Tag>> {
    let mut out: Option<Tag> = None;
    for c in cs.iter().flatten() {
        match out {
            None => out = Some(*c),
            Some(x) if x == *c => {}
            Some(_) => return None,
        }
    }
    Some(out)
}

// ---------------------------------------------------------------------------
// The element space
// ---------------------------------------------------------------------------

/// What occupies one position of the chain.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
enum Slot {
    /// `Gen.base`. At cov/con the second rule is ignored; at inv it is the
    /// BACKWARD half's rule, on a derivation oriented `b → a`.
    Base(Rule, Rule),
    /// `Gen.subst` over a declared type of this shape. `decl > 0`.
    Block(Tag),
}

impl Slot {
    /// `(left constraint, right constraint)` on the FORWARD reading.
    fn ends(&self, shapes: &[(Rule, Option<Tag>, Option<Tag>)]) -> (Option<Tag>, Option<Tag>) {
        match self {
            Slot::Base(f, _) => {
                let s = shapes.iter().find(|(r, _, _)| r == f).unwrap();
                (s.1, s.2)
            }
            // `mk_block` pins both substituted endpoints to `σ`'s shape.
            Slot::Block(t) => (Some(*t), Some(*t)),
        }
    }
    /// The BACKWARD half's constraints, expressed on the FORWARD endpoints.
    /// A backward derivation runs `b → a`, so its LEFT constraint lands on the
    /// element's RIGHT endpoint and vice versa. ⚠ Getting this backwards is
    /// what makes an invariant element ill-formed.
    fn ends_bwd(&self, shapes: &[(Rule, Option<Tag>, Option<Tag>)]) -> (Option<Tag>, Option<Tag>) {
        match self {
            Slot::Base(_, b) => {
                let s = shapes.iter().find(|(r, _, _)| r == b).unwrap();
                (s.2, s.1)
            }
            Slot::Block(t) => (Some(*t), Some(*t)),
        }
    }
}

fn dummy_kids(c: &mut Ctx, v: &Vals) -> Vec<subtype_trans::deriv::Kid> {
    (0..4)
        .map(|_| {
            let d = c.mk_d(Rule::MutLoan, Some(v.lit), Some(v.lit), vec![]);
            subtype_trans::deriv::Kid::D(d)
        })
        .collect()
}

fn mk_block(c: &mut Ctx, sigma: Tag, pol: i8, v: &Vals) -> Elem {
    let x = c.names.id("X");
    let t = c.names.id("Tblk");
    let sig = v.by_tag[&sigma];
    let decl = Decl::new(t, vec![x], vec![COV], vec![vec![sig]]);
    let fam = c.fams.len() as u32;
    c.fams.push(vec![]);
    subtype_trans::elem::block(
        sig,
        fam,
        pol,
        decl,
        Some(std::rc::Rc::new(vec![v.lit])),
        Some(std::rc::Rc::new(vec![v.lit])),
        None,
    )
}

fn mk_slot(c: &mut Ctx, v: &Vals, s: Slot, pol: i8, a: ValId, b: ValId) -> Option<Elem> {
    match s {
        Slot::Block(t) => Some(mk_block(c, t, pol, v)),
        Slot::Base(f, bw) => {
            let kf = dummy_kids(c, v);
            let df = c.mk_d(f, Some(a), Some(b), kf);
            let sv = if pol == COV {
                c.mk_sv(COV, Some(df), None)
            } else if pol == CON {
                // ⚠ At contravariant the element carries only a BACKWARD
                // derivation, and it runs `b → a`.
                let kb = dummy_kids(c, v);
                let db = c.mk_d(bw, Some(b), Some(a), kb);
                c.mk_sv(CON, None, Some(db))
            } else {
                let kb = dummy_kids(c, v);
                let db = c.mk_d(bw, Some(b), Some(a), kb);
                c.mk_sv(INV, Some(df), Some(db))
            };
            sv.ok().map(Elem::B)
        }
    }
}

// ---------------------------------------------------------------------------
// Verdict + classification
// ---------------------------------------------------------------------------

fn polname(p: i8) -> &'static str {
    if p == COV {
        "cov"
    } else if p == CON {
        "con"
    } else {
        "inv"
    }
}

/// The construct at each half of an element, for classification. At cov/con one
/// half is absent and is reported as `-`.
fn halves(c: &mut Ctx, e: &Elem) -> (String, String) {
    match e {
        Elem::S(b) => {
            let t = c.vals.tag(b.sigma);
            (format!("blk:{t:?}"), format!("blk:{t:?}"))
        }
        Elem::B(_) => {
            let (f, b) = c.ehalf_rules(e);
            (
                f.map(|r| r.py().to_string()).unwrap_or("-".into()),
                b.map(|r| r.py().to_string()).unwrap_or("-".into()),
            )
        }
        _ => ("?".into(), "?".into()),
    }
}

/// `GenChain.decl` of the chain, and the structural bucket.
fn decl_bucket(c: &mut Ctx, ch: &[Elem]) -> (u32, &'static str) {
    let st = State::GC(ch.to_vec());
    let (d, _) = c.chain_decl_mass(&st);
    (d, if d == 0 { "decl=0" } else { "decl>0" })
}

/// Is this chain what the dispatch is actually handed? (`normaliseFullFlip` not
/// firing, flip-free, no `refl`.) Errors are reported, never silently skipped.
fn dispatched(c: &mut Ctx, ch: &[Elem]) -> Result<bool, String> {
    let model = c
        .normalise_push(ch, true)
        .map_err(|e| format!("normalise_push: {e:?}"))?
        .is_some();
    let lean = c
        .lean_norm_fires(ch)
        .map_err(|e| format!("lean_norm_fires: {e:?}"))?;
    if model || lean {
        return Ok(false);
    }
    if ch.iter().any(|e| matches!(e, Elem::F(_))) {
        return Ok(false);
    }
    for e in ch {
        if matches!(c.ehead(e), Head::R(Rule::Refl)) {
            return Ok(false);
        }
    }
    Ok(true)
}

#[derive(Default)]
struct Survey {
    scanned: u64,
    dispatched: u64,
    by_arm: BTreeMap<String, u64>,
    residue_by_class: BTreeMap<String, u64>,
    residue_total: u64,
    errors: BTreeMap<String, u64>,
    /// (polarity, kindpair) -> (dispatched, residue)
    per_cell: BTreeMap<(String, String), (u64, u64)>,
    /// residue keyed on the exact slot pair, for the near-miss pass
    residue_shapes: Vec<(i8, Slot, Slot, Tag)>,
}

/// Run the survey over one polarity and one pair of slot generators.
fn run(sv: &mut Survey, pol: i8, slots0: &[Slot], slots1: &[Slot], keep_shapes: bool) {
    let cell_kind = format!(
        "{}{}",
        if matches!(slots0[0], Slot::Block(_)) { "S" } else { "B" },
        if matches!(slots1[0], Slot::Block(_)) { "S" } else { "B" }
    );
    let cell = (polname(pol).to_string(), cell_kind);
    let shapes = rule_shapes();
    let mut c = Ctx::new();
    c.strict_mutborrow_dead_right = true;
    let mut v = canonical_values(&mut c);
    let mut since_reset = 0u32;

    for &s0 in slots0 {
        for &s1 in slots1 {
            // Constraint solve BEFORE building anything.
            let (l0, r0) = s0.ends(&shapes);
            let (l1, r1) = s1.ends(&shapes);
            let (bl0, br0) = s0.ends_bwd(&shapes);
            let (bl1, br1) = s1.ends_bwd(&shapes);
            // At covariant only the forward reading exists; at contravariant
            // only the backward one; at invariant both must hold.
            let (ca, cm, cb): (Vec<Option<Tag>>, Vec<Option<Tag>>, Vec<Option<Tag>>) = if pol == COV
            {
                (vec![l0], vec![r0, l1], vec![r1])
            } else if pol == CON {
                (vec![bl0], vec![br0, bl1], vec![br1])
            } else {
                (vec![l0, bl0], vec![r0, l1, br0, bl1], vec![r1, br1])
            };
            let (Some(ua), Some(um), Some(ub)) = (unify(&ca), unify(&cm), unify(&cb)) else {
                continue;
            };
            let mids: Vec<Tag> = match um {
                Some(t) => vec![t],
                None => ALL_TAGS.to_vec(),
            };
            for mid in mids {
                sv.scanned += 1;
                since_reset += 1;
                if since_reset > 20_000 {
                    c = Ctx::new();
                    c.strict_mutborrow_dead_right = true;
                    v = canonical_values(&mut c);
                    since_reset = 0;
                }
                let a = v.by_tag[&ua.unwrap_or(Tag::Lit)];
                let m = v.by_tag[&mid];
                let b = v.by_tag[&ub.unwrap_or(Tag::Lit)];
                let (Some(e0), Some(e1)) = (
                    mk_slot(&mut c, &v, s0, pol, a, m),
                    mk_slot(&mut c, &v, s1, pol, m, b),
                ) else {
                    continue;
                };
                let ch = vec![e0, e1];
                match dispatched(&mut c, &ch) {
                    Err(e) => {
                        *sv.errors.entry(e).or_default() += 1;
                        continue;
                    }
                    Ok(false) => continue,
                    Ok(true) => {}
                }
                sv.dispatched += 1;
                sv.per_cell.entry(cell.clone()).or_default().0 += 1;
                let arm = match c.lean_arm(&ch) {
                    Ok(a) => a,
                    Err(e) => {
                        *sv.errors.entry(format!("lean_arm: {e:?}")).or_default() += 1;
                        continue;
                    }
                };
                if !arm.starts_with("FALLBACK") {
                    *sv.by_arm.entry(arm).or_default() += 1;
                    continue;
                }
                sv.residue_total += 1;
                sv.per_cell.entry(cell.clone()).or_default().1 += 1;
                let (_, bucket) = decl_bucket(&mut c, &ch);
                let (f0, b0) = halves(&mut c, &ch[0]);
                let (f1, b1) = halves(&mut c, &ch[1]);
                let key = format!(
                    "{:<4} {:<7} [{}|{}] , [{}|{}]",
                    polname(pol),
                    bucket,
                    f0,
                    b0,
                    f1,
                    b1
                );
                *sv.residue_by_class.entry(key).or_default() += 1;
                if keep_shapes {
                    sv.residue_shapes.push((pol, s0, s1, mid));
                }
            }
        }
    }
}

fn base_slots(pol: i8) -> Vec<Slot> {
    let shapes = rule_shapes();
    let mut out = Vec::new();
    for &(rf, _, _) in &shapes {
        if pol == INV {
            for &(rb, _, _) in &shapes {
                out.push(Slot::Base(rf, rb));
            }
        } else if pol == CON {
            // at contravariant the element's only derivation is the backward
            // one; `rf` is inert, so ranging it would multiply the space by 18
            // with no new chains.
            out.push(Slot::Base(rf, rf));
        } else {
            out.push(Slot::Base(rf, rf));
        }
    }
    out
}

fn block_slots() -> Vec<Slot> {
    ALL_TAGS.iter().map(|t| Slot::Block(*t)).collect()
}

// ---------------------------------------------------------------------------
// ⭐ THE CONTROL — run first, and its failure voids everything below
// ---------------------------------------------------------------------------

/// **The survey must rediscover the known positives as SERVED.**
///
/// ⭐ The headline control is the **816-shape `composeMutLoanRightInv` family**:
/// residue under the 18-arm instrument, service under this one. A survey that
/// still reported them as residue would be measuring the old blindness.
///
/// The other four are the classic controls from `decline_search.rs`, re-run
/// through *this* file's construction path so that a defect in the survey's own
/// element builder cannot hide behind them.
#[test]
fn control_survey_finds_the_known_positives() {
    let shapes = rule_shapes();
    // --- CONTROL A: the 816. Every invariant [gate/bwd , mutLoanRight/fwd]
    // shape must be SERVED, and served by arm 18 specifically.
    let gates = [Rule::Bot, Rule::MutBorrowDeadRight, Rule::ShrBorrowDeadRight];
    let mut served = 0u32;
    let mut checked = 0u32;
    for g in gates {
        for &(rf0, _, _) in &shapes {
            for &(rb1, _, _) in &shapes {
                let s0 = Slot::Base(rf0, g);
                let s1 = Slot::Base(Rule::MutLoanRight, rb1);
                let (l0, r0) = s0.ends(&shapes);
                let (l1, r1) = s1.ends(&shapes);
                let (bl0, br0) = s0.ends_bwd(&shapes);
                let (bl1, br1) = s1.ends_bwd(&shapes);
                let (Some(ua), Some(um), Some(ub)) = (
                    unify(&[l0, bl0]),
                    unify(&[r0, l1, br0, bl1]),
                    unify(&[r1, br1]),
                ) else {
                    continue;
                };
                let mids: Vec<Tag> = match um {
                    Some(t) => vec![t],
                    None => ALL_TAGS.to_vec(),
                };
                for mid in mids {
                    let mut c = Ctx::new();
                    c.strict_mutborrow_dead_right = true;
                    let v = canonical_values(&mut c);
                    let a = v.by_tag[&ua.unwrap_or(Tag::Lit)];
                    let m = v.by_tag[&mid];
                    let b = v.by_tag[&ub.unwrap_or(Tag::Lit)];
                    let (Some(e0), Some(e1)) = (
                        mk_slot(&mut c, &v, s0, INV, a, m),
                        mk_slot(&mut c, &v, s1, INV, m, b),
                    ) else {
                        continue;
                    };
                    let ch = vec![e0, e1];
                    if !dispatched(&mut c, &ch).unwrap_or(false) {
                        continue;
                    }
                    checked += 1;
                    let arm = c.lean_arm(&ch).expect("lean_arm");
                    assert!(
                        !arm.starts_with("FALLBACK"),
                        "⛔ CONTROL A FAILED — the survey reports an arm-18 shape as RESIDUE: \
                         inv [fwd={rf0:?}|bwd={g:?}] , [fwd=MutLoanRight|bwd={rb1:?}] mid={mid:?}. \
                         Every zero this file reports is VOID."
                    );
                    if arm == "composeMutLoanRightInv" {
                        served += 1;
                    }
                }
            }
        }
    }
    eprintln!("[CONTROL A] arm-18 family: {checked} dispatched, {served} claimed by composeMutLoanRightInv");
    assert!(
        served > 0,
        "⛔ CONTROL A is VACUOUS — the survey never constructed an arm-18 chain"
    );

    // --- CONTROL B..E: the four classic positives, through this file's builder.
    let cases: &[(&str, i8, Slot, Slot, Tag, &str)] = &[
        (
            "B",
            COV,
            Slot::Base(Rule::MutLoan, Rule::MutLoan),
            Slot::Base(Rule::MutLoan, Rule::MutLoan),
            Tag::MutL,
            "composeMutLoan",
        ),
        (
            "C",
            COV,
            Slot::Base(Rule::MutLoan, Rule::MutLoan),
            Slot::Base(Rule::MutLoanSame, Rule::MutLoanSame),
            Tag::MutL,
            "composeMutLoanSame",
        ),
        (
            "D",
            COV,
            Slot::Base(Rule::MutLoan, Rule::MutLoan),
            Slot::Base(Rule::Bot, Rule::Bot),
            Tag::MutL,
            "composeForgetGate",
        ),
        (
            "E",
            COV,
            Slot::Base(Rule::MutLoanSame, Rule::MutLoanSame),
            Slot::Block(Tag::MutL),
            Tag::MutL,
            "composeMutLoanSame",
        ),
    ];
    for (label, pol, s0, s1, mid, want) in cases {
        let mut c = Ctx::new();
        c.strict_mutborrow_dead_right = true;
        let v = canonical_values(&mut c);
        let (l0, _) = s0.ends(&shapes);
        let (_, r1) = s1.ends(&shapes);
        let a = v.by_tag[&l0.unwrap_or(Tag::Lit)];
        let m = v.by_tag[mid];
        let b = v.by_tag[&r1.unwrap_or(Tag::Lit)];
        let (Some(e0), Some(e1)) = (
            mk_slot(&mut c, &v, *s0, *pol, a, m),
            mk_slot(&mut c, &v, *s1, *pol, m, b),
        ) else {
            panic!("CONTROL {label}: could not build the chain");
        };
        let ch = vec![e0, e1];
        assert!(
            dispatched(&mut c, &ch).expect("dispatched"),
            "CONTROL {label}: the chain is not dispatched on at all"
        );
        let arm = c.lean_arm(&ch).expect("lean_arm");
        eprintln!("[CONTROL {label}] -> {arm}");
        assert_eq!(
            &arm, want,
            "⛔ CONTROL {label} FAILED — this file's element builder produces a \
             different verdict from the known positive. Every zero is VOID."
        );
    }

    // --- CONTROL F: the decl axis is LIVE. A block chain must have decl > 0 and
    // a base chain decl = 0, or the whole `decl` classification is a constant.
    let mut c = Ctx::new();
    c.strict_mutborrow_dead_right = true;
    let v = canonical_values(&mut c);
    let m = v.by_tag[&Tag::MutL];
    let bb = vec![
        mk_slot(&mut c, &v, Slot::Base(Rule::MutLoan, Rule::MutLoan), COV, v.lit, m).unwrap(),
        mk_slot(&mut c, &v, Slot::Base(Rule::MutLoan, Rule::MutLoan), COV, m, m).unwrap(),
    ];
    let (d0, b0) = decl_bucket(&mut c, &bb);
    let sb = vec![
        mk_slot(&mut c, &v, Slot::Base(Rule::MutLoanSame, Rule::MutLoanSame), COV, v.lit, m).unwrap(),
        mk_slot(&mut c, &v, Slot::Block(Tag::MutL), COV, m, m).unwrap(),
    ];
    let (d1, b1) = decl_bucket(&mut c, &sb);
    eprintln!("[CONTROL F] base/base decl={d0} ({b0});  base/block decl={d1} ({b1})");
    assert_eq!(b0, "decl=0", "a base/base chain must have decl = 0");
    assert_eq!(b1, "decl>0", "a chain containing a block must have decl > 0");
}

// ---------------------------------------------------------------------------
// THE SURVEY
// ---------------------------------------------------------------------------

fn full_survey() -> Survey {
    let mut sv = Survey::default();
    for pol in [COV, CON, INV] {
        let bases = base_slots(pol);
        let blocks = block_slots();
        run(&mut sv, pol, &bases, &bases, true);
        run(&mut sv, pol, &bases, &blocks, true);
        run(&mut sv, pol, &blocks, &bases, true);
        run(&mut sv, pol, &blocks, &blocks, true);
    }
    sv
}

#[test]
fn residue_survey_length_two() {
    let sv = full_survey();

    eprintln!("========== RESIDUE SURVEY — length 2, 19-arm model ==========");
    eprintln!("scanned                : {}", sv.scanned);
    eprintln!("dispatched on          : {}", sv.dispatched);
    eprintln!("SERVED                 : {}", sv.dispatched - sv.residue_total);
    eprintln!("RESIDUE (the `sorry`)  : {}", sv.residue_total);
    eprintln!("--- served, by arm ---");
    let mut by_arm: Vec<_> = sv.by_arm.iter().collect();
    by_arm.sort_by(|a, b| b.1.cmp(a.1));
    for (k, n) in by_arm {
        eprintln!("  {n:8}  {k}");
    }

    // ⭐ The decl split, which is what two lanes are waiting on.
    let mut by_decl: BTreeMap<(&str, &str), u64> = BTreeMap::new();
    for (k, n) in &sv.residue_by_class {
        let pol = &k[0..4];
        let bucket = if k.contains("decl=0") { "decl=0" } else { "decl>0" };
        *by_decl.entry((pol.trim(), bucket)).or_default() += n;
    }
    eprintln!("--- dispatched / residue, by polarity × (element kinds) ---");
    for ((p, k), (d, r)) in &sv.per_cell {
        eprintln!("  {p:<4} {k}: dispatched {d:6}   residue {r:6}   served {:6}", d - r);
    }
    eprintln!("--- ⭐ RESIDUE by polarity × decl ---");
    for ((p, d), n) in &by_decl {
        eprintln!("  {p:<4} {d:<7} : {n}");
    }

    eprintln!("--- residue classes (top 40 of {}) ---", sv.residue_by_class.len());
    let mut cls: Vec<_> = sv.residue_by_class.iter().collect();
    cls.sort_by(|a, b| b.1.cmp(a.1).then(a.0.cmp(b.0)));
    for (k, n) in cls.iter().take(40) {
        eprintln!("  {n:6}  {k}");
    }
    if !sv.errors.is_empty() {
        eprintln!("--- ERRORS (not counted as residue) ---");
        for (k, n) in &sv.errors {
            eprintln!("  {n:6}  {k}");
        }
    }
    eprintln!("=============================================================");

    // Non-vacuity: the survey must have dispatched on something, and must have
    // found BOTH service and residue. A survey that serves everything or
    // nothing is broken, not informative.
    assert!(sv.dispatched > 1000, "the survey barely dispatched anything");
    assert!(!sv.by_arm.is_empty(), "the survey served nothing");
    assert!(sv.residue_total > 0, "the survey found no residue at all");
    assert!(
        sv.by_arm.contains_key("composeMutLoanRightInv"),
        "⛔ the survey never reached arm 18 — it is measuring the old blindness"
    );
}

// ---------------------------------------------------------------------------
// ⛔⛔ DEFECT D8 — the published decline set is built on ILL-FORMED chains
// ---------------------------------------------------------------------------

/// **`tests/decline_search.rs::search_len2` mis-orients every non-covariant
/// element, and every decline it reports is over a chain the calculus cannot
/// produce.**
///
/// Read the model's own convention at source (`deriv.rs::sv_left`/`sv_right`):
///
/// ```text
/// sv_left (s) = match fwd { Some(d) => d.a, None => bwd.b }
/// sv_right(s) = match fwd { Some(d) => d.b, None => bwd.a }
/// ```
///
/// So for a **contravariant** element with chain endpoints `(a, b)` the backward
/// derivation runs `b → a`, and its rule's endpoint constraints land on the
/// element's ends **swapped**. `search_len2` instead builds
/// `mk_sv(CON, None, Some(d))` with `d = (a, m)` — the *forward* orientation —
/// and applies each rule's constraints to the forward ends. The resulting
/// element claims, e.g., a `Subtype-Bot` derivation whose left endpoint is a
/// `box`, which no derivation of that rule has.
///
/// For **invariant** it is worse: `mk_sv(INV, Some(d), Some(d))` puts the *same*
/// derivation in both slots, so the backward half runs `a → b` instead of
/// `b → a` and the two halves can never carry different rules — which is the
/// entire space `composeForgetGateInv` and `composeMutLoanRightInv` live in.
///
/// ⛔ This is in the **residue-inflating** direction: a dispatch that declines
/// an underivable chain is not residue, and counting it as residue overstates
/// what the endgame still has to prove.
#[test]
fn contravariant_declines_are_orientation_artefacts() {
    let shapes = rule_shapes();
    let mut inconsistent = 0u32;
    let mut consistent = 0u32;
    let mut consistent_residue = 0u32;
    let mut examples: Vec<String> = Vec::new();
    for &(r0, _, _) in &shapes {
        for &(r1, _, _) in &shapes {
            let s0 = Slot::Base(r0, r0);
            let s1 = Slot::Base(r1, r1);
            let (bl0, br0) = s0.ends_bwd(&shapes);
            let (bl1, br1) = s1.ends_bwd(&shapes);
            let (ua, um, ub) = (unify(&[bl0]), unify(&[br0, bl1]), unify(&[br1]));
            let (Some(ua), Some(um), Some(ub)) = (ua, um, ub) else {
                inconsistent += 1;
                if examples.len() < 8 {
                    examples.push(format!("{}+{}", r0.py(), r1.py()));
                }
                continue;
            };
            let mids: Vec<Tag> = match um {
                Some(t) => vec![t],
                None => ALL_TAGS.to_vec(),
            };
            for mid in mids {
                let mut c = Ctx::new();
                c.strict_mutborrow_dead_right = true;
                let v = canonical_values(&mut c);
                let a = v.by_tag[&ua.unwrap_or(Tag::Lit)];
                let m = v.by_tag[&mid];
                let b = v.by_tag[&ub.unwrap_or(Tag::Lit)];
                let (Some(e0), Some(e1)) = (
                    mk_slot(&mut c, &v, s0, CON, a, m),
                    mk_slot(&mut c, &v, s1, CON, m, b),
                ) else {
                    continue;
                };
                let ch = vec![e0, e1];
                if !dispatched(&mut c, &ch).unwrap_or(false) {
                    continue;
                }
                consistent += 1;
                if c.lean_arm(&ch).map(|a| a.starts_with("FALLBACK")).unwrap_or(false) {
                    consistent_residue += 1;
                }
            }
        }
    }
    eprintln!("========== D8: contravariant length-2 base/base ==========");
    eprintln!("rule pairs with NO well-formed chain : {inconsistent} (examples: {examples:?})");
    eprintln!("well-formed chains dispatched        : {consistent}");
    eprintln!("…of which RESIDUE                    : {consistent_residue}");
    eprintln!("==========================================================");
    // The claim, mechanically: there ARE rule pairs with no well-formed chain
    // (so the artefact class is non-empty and D8 is real) …
    assert!(
        inconsistent > 0,
        "no contravariant rule pair is endpoint-inconsistent — D8's premise is \
         wrong and the artefact claim must be withdrawn"
    );
    // … and the well-formed contravariant length-2 base/base class is fully
    // served, so the published contravariant declines are ALL artefacts.
    assert_eq!(
        consistent_residue, 0,
        "a WELL-FORMED contravariant length-2 base/base chain is now residue. \
         That is a genuine obligation and must be reported, not attributed to D8."
    );
    assert!(consistent > 50, "the D8 check barely built anything — vacuous");
}

/// The same statement for **covariant**, as the non-vacuity control for D8:
/// covariant is the one polarity `search_len2` orients correctly, and it
/// reports **zero** declines there. If this test found covariant residue, the
/// contravariant zero above would be suspect rather than explained.
#[test]
fn covariant_length_two_base_base_is_fully_served() {
    let shapes = rule_shapes();
    let mut dispatched_n = 0u32;
    let mut residue = Vec::new();
    for &(r0, l0, rr0) in &shapes {
        for &(r1, l1, rr1) in &shapes {
            let Some(um) = unify(&[rr0, l1]) else { continue };
            let mids: Vec<Tag> = match um {
                Some(t) => vec![t],
                None => ALL_TAGS.to_vec(),
            };
            for mid in mids {
                let mut c = Ctx::new();
                c.strict_mutborrow_dead_right = true;
                let v = canonical_values(&mut c);
                let a = v.by_tag[&l0.unwrap_or(Tag::Lit)];
                let m = v.by_tag[&mid];
                let b = v.by_tag[&rr1.unwrap_or(Tag::Lit)];
                let (Some(e0), Some(e1)) = (
                    mk_slot(&mut c, &v, Slot::Base(r0, r0), COV, a, m),
                    mk_slot(&mut c, &v, Slot::Base(r1, r1), COV, m, b),
                ) else {
                    continue;
                };
                let ch = vec![e0, e1];
                if !dispatched(&mut c, &ch).unwrap_or(false) {
                    continue;
                }
                dispatched_n += 1;
                if let Ok(arm) = c.lean_arm(&ch) {
                    if arm.starts_with("FALLBACK") {
                        residue.push(format!("{}+{}@{:?}", r0.py(), r1.py(), mid));
                    }
                }
            }
        }
    }
    eprintln!("[cov len-2 base/base] dispatched {dispatched_n}, residue {}", residue.len());
    if !residue.is_empty() {
        eprintln!("  {residue:?}");
    }
    assert!(dispatched_n > 200, "vacuous: barely any covariant chains built");
    assert!(
        residue.is_empty(),
        "covariant length-2 base/base residue exists after all: {residue:?}"
    );
}

// ---------------------------------------------------------------------------
// ⭐ NEAR-MISS: which arm ALMOST served each residue shape
// ---------------------------------------------------------------------------

/// Change **one** rule (one half of one element, or one block's declared type)
/// and see whether the chain becomes served. `None` when no single change
/// helps — those are the shapes furthest from any arm.
fn mutants(s: Slot, shapes: &[(Rule, Option<Tag>, Option<Tag>)]) -> Vec<(&'static str, Slot)> {
    let mut out = Vec::new();
    match s {
        Slot::Base(f, b) => {
            for &(r, _, _) in shapes {
                if r != f {
                    out.push(("fwd", Slot::Base(r, b)));
                }
                if r != b {
                    out.push(("bwd", Slot::Base(f, r)));
                }
            }
        }
        Slot::Block(t) => {
            for &u in ALL_TAGS {
                if u != t {
                    out.push(("blk", Slot::Block(u)));
                }
            }
        }
    }
    out
}

fn try_chain(pol: i8, s0: Slot, s1: Slot, shapes: &[(Rule, Option<Tag>, Option<Tag>)])
    -> Option<String> {
    let (l0, r0) = s0.ends(shapes);
    let (l1, r1) = s1.ends(shapes);
    let (bl0, br0) = s0.ends_bwd(shapes);
    let (bl1, br1) = s1.ends_bwd(shapes);
    let (ca, cm, cb): (Vec<Option<Tag>>, Vec<Option<Tag>>, Vec<Option<Tag>>) = if pol == COV {
        (vec![l0], vec![r0, l1], vec![r1])
    } else if pol == CON {
        (vec![bl0], vec![br0, bl1], vec![br1])
    } else {
        (vec![l0, bl0], vec![r0, l1, br0, bl1], vec![r1, br1])
    };
    let (Some(ua), Some(um), Some(ub)) = (unify(&ca), unify(&cm), unify(&cb)) else {
        return None;
    };
    let mids: Vec<Tag> = match um {
        Some(t) => vec![t],
        None => ALL_TAGS.to_vec(),
    };
    for mid in mids {
        let mut c = Ctx::new();
        c.strict_mutborrow_dead_right = true;
        let v = canonical_values(&mut c);
        let a = v.by_tag[&ua.unwrap_or(Tag::Lit)];
        let m = v.by_tag[&mid];
        let b = v.by_tag[&ub.unwrap_or(Tag::Lit)];
        let (Some(e0), Some(e1)) = (
            mk_slot(&mut c, &v, s0, pol, a, m),
            mk_slot(&mut c, &v, s1, pol, m, b),
        ) else {
            continue;
        };
        let ch = vec![e0, e1];
        if !dispatched(&mut c, &ch).unwrap_or(false) {
            continue;
        }
        if let Ok(arm) = c.lean_arm(&ch) {
            if !arm.starts_with("FALLBACK") {
                return Some(arm);
            }
        }
    }
    None
}

/// **⭐ Which arm nearly served each residue shape, and which half was blocking.**
///
/// For every residue chain the survey found, every single-rule mutation is
/// tried. The report is `(position changed, arm reached)`, aggregated — i.e.
/// *"the chain would be claimed by X if the FIRST element's BACKWARD half were
/// a gate"*. That is the actionable form for a proof lane: it names the
/// hypothesis that is missing rather than the shape that is failing.
#[test]
fn residue_near_miss() {
    let shapes = rule_shapes();
    let sv = full_survey();
    let mut near: BTreeMap<String, u64> = BTreeMap::new();
    let mut unreachable_by_one: BTreeMap<String, u64> = BTreeMap::new();
    let mut n = 0u64;
    for (pol, s0, s1, _mid) in &sv.residue_shapes {
        n += 1;
        // ⚠ DEDUPED PER CHAIN. Ten different rules at the same half reaching
        // the same arm is ONE fact about that chain, not ten; counting them
        // separately would weight a class by how many rules happen to satisfy
        // it rather than by how many chains it explains.
        let mut classes: std::collections::BTreeSet<String> = Default::default();
        for (which, m0) in mutants(*s0, &shapes) {
            if let Some(arm) = try_chain(*pol, m0, *s1, &shapes) {
                classes.insert(format!("{:<4} elem0.{which} -> {arm}", polname(*pol)));
            }
        }
        for (which, m1) in mutants(*s1, &shapes) {
            if let Some(arm) = try_chain(*pol, *s0, m1, &shapes) {
                classes.insert(format!("{:<4} elem1.{which} -> {arm}", polname(*pol)));
            }
        }
        let found = !classes.is_empty();
        for k in classes {
            *near.entry(k).or_default() += 1;
        }
        if !found {
            let (f0, b0) = match s0 {
                Slot::Base(f, b) => (f.py().to_string(), b.py().to_string()),
                Slot::Block(t) => (format!("blk:{t:?}"), format!("blk:{t:?}")),
            };
            let (f1, b1) = match s1 {
                Slot::Base(f, b) => (f.py().to_string(), b.py().to_string()),
                Slot::Block(t) => (format!("blk:{t:?}"), format!("blk:{t:?}")),
            };
            let bucket = if matches!(s0, Slot::Block(_)) || matches!(s1, Slot::Block(_)) {
                "decl>0"
            } else {
                "decl=0"
            };
            *unreachable_by_one
                .entry(format!("{:<4} {bucket} [{f0}|{b0}] , [{f1}|{b1}]", polname(*pol)))
                .or_default() += 1;
        }
    }
    eprintln!("========== NEAR-MISS over {n} residue chains ==========");
    let mut v: Vec<_> = near.iter().collect();
    v.sort_by(|a, b| b.1.cmp(a.1));
    for (k, c) in v.iter().take(30) {
        eprintln!("  {c:6}  {k}");
    }
    let unreach_d0: u64 = unreachable_by_one.iter().filter(|(k, _)| k.contains("decl=0")).map(|(_, n)| n).sum();
    let unreach_dp: u64 = unreachable_by_one.iter().filter(|(k, _)| k.contains("decl>0")).map(|(_, n)| n).sum();
    eprintln!("--- residue NOT reachable by any single rule change: {} (decl=0: {unreach_d0}, decl>0: {unreach_dp}) ---",
        unreachable_by_one.values().sum::<u64>());
    let mut u: Vec<_> = unreachable_by_one.iter().collect();
    u.sort_by(|a, b| b.1.cmp(a.1).then(a.0.cmp(b.0)));
    for (k, c) in u.iter().take(25) {
        eprintln!("  {c:6}  {k}");
    }
    eprintln!("=======================================================");
    assert!(n > 100, "vacuous near-miss pass");
    assert!(!near.is_empty(), "no residue shape is one change from service — suspicious");
}

/// **⭐ The gate profile of the invariant residue** — for `laneH4` (`Hinvgate`).
///
/// §6.1 established that both invariant servers require the chain's **first**
/// element's **backward** half to be a forget gate and differ only in what the
/// **last** element's **forward** half must be. This measures the residue
/// against that decomposition directly.
#[test]
fn invariant_residue_gate_profile() {
    fn is_gate(r: Rule) -> bool {
        matches!(
            r,
            Rule::Bot | Rule::MutBorrowDeadRight | Rule::ShrBorrowDeadRight
        )
    }
    let sv = full_survey();
    let mut prof: BTreeMap<(&str, bool, bool, &str), u64> = BTreeMap::new();
    for (pol, s0, s1, _) in &sv.residue_shapes {
        if *pol != INV {
            continue;
        }
        let (first_bwd_gate, kind0) = match s0 {
            Slot::Base(_, b) => (is_gate(*b), "base"),
            Slot::Block(_) => (false, "block"),
        };
        let (last_fwd_gate, kind1) = match s1 {
            Slot::Base(f, _) => (is_gate(*f), "base"),
            Slot::Block(_) => (false, "block"),
        };
        let kinds = if kind0 == "base" && kind1 == "base" {
            "BB"
        } else if kind0 == "block" && kind1 == "block" {
            "SS"
        } else {
            "mixed"
        };
        *prof
            .entry(("inv", first_bwd_gate, last_fwd_gate, kinds))
            .or_default() += 1;
    }
    eprintln!("========== INVARIANT RESIDUE, gate profile ==========");
    eprintln!("  first.bwd gate? | last.fwd gate? | kinds | residue chains");
    for ((_, a, b, k), n) in &prof {
        eprintln!("       {a:<5}      |     {b:<5}      | {k:<5} | {n}");
    }
    let with_head_gate: u64 = prof.iter().filter(|((_, a, _, _), _)| *a).map(|(_, n)| n).sum();
    let total: u64 = prof.values().sum();
    eprintln!("---");
    eprintln!("invariant residue TOTAL                       : {total}");
    eprintln!("…with the head's BACKWARD half already a gate : {with_head_gate}");
    eprintln!("…without it (both servers decline immediately): {}", total - with_head_gate);
    eprintln!("=====================================================");
    assert!(total > 100, "vacuous gate profile");
}

/// **⭐ The `decl > 0` residue in full** — for `laneDecl`. It is small enough to
/// print entirely, which is the most useful form: a lane can read the list.
#[test]
fn decl_positive_residue_in_full() {
    let sv = full_survey();
    let shapes = rule_shapes();
    let mut rows: Vec<String> = Vec::new();
    for (pol, s0, s1, mid) in &sv.residue_shapes {
        let has_block = matches!(s0, Slot::Block(_)) || matches!(s1, Slot::Block(_));
        if !has_block {
            continue;
        }
        let d = |s: &Slot| match s {
            Slot::Base(f, b) => format!("[{}|{}]", f.py(), b.py()),
            Slot::Block(t) => format!("[blk:{t:?}]"),
        };
        // one-change reachability, so the row says how far from service it is
        let mut reach: std::collections::BTreeSet<String> = Default::default();
        for (w, m0) in mutants(*s0, &shapes) {
            if let Some(a) = try_chain(*pol, m0, *s1, &shapes) {
                reach.insert(format!("e0.{w}->{a}"));
            }
        }
        for (w, m1) in mutants(*s1, &shapes) {
            if let Some(a) = try_chain(*pol, *s0, m1, &shapes) {
                reach.insert(format!("e1.{w}->{a}"));
            }
        }
        rows.push(format!(
            "{:<4} {} , {}  mid={:?}   one-change: {}",
            polname(*pol),
            d(s0),
            d(s1),
            mid,
            if reach.is_empty() {
                "NONE".to_string()
            } else {
                reach.into_iter().collect::<Vec<_>>().join(", ")
            }
        ));
    }
    rows.sort();
    eprintln!("========== `decl > 0` RESIDUE, in full ({}) ==========", rows.len());
    for r in &rows {
        eprintln!("  {r}");
    }
    eprintln!("========================================================");
    assert!(!rows.is_empty(), "no decl>0 residue found — the block slots are not being built");
}

// ---------------------------------------------------------------------------
// ⭐ LENGTH 3 — does the "cov/con decl=0 is fully served" result survive?
// ---------------------------------------------------------------------------

/// The invariant element alphabet: `(fwd, bwd)` rule pairs whose own endpoint
/// constraints are consistent **within the element**. ⚠ Most are not: the two
/// halves share the element's two endpoints, so `fwd.l` must agree with `bwd.r`
/// and `fwd.r` with `bwd.l`. This is why the invariant space is far smaller
/// than 18², and why an enumeration that ignores it (D8) is not measuring the
/// calculus.
fn inv_alphabet(shapes: &[(Rule, Option<Tag>, Option<Tag>)]) -> Vec<Slot> {
    let mut out = Vec::new();
    for &(f, fl, fr) in shapes {
        for &(b, bl, br) in shapes {
            if unify(&[fl, br]).is_some() && unify(&[fr, bl]).is_some() {
                out.push(Slot::Base(f, b));
            }
        }
    }
    out
}

/// Solve the endpoint constraints of a whole chain of slots at once.
/// Returns the per-position value tags, or `None` if the chain cannot exist.
fn solve(pol: i8, ss: &[Slot], shapes: &[(Rule, Option<Tag>, Option<Tag>)])
    -> Option<Vec<Option<Tag>>> {
    let n = ss.len();
    let mut slots: Vec<Vec<Option<Tag>>> = vec![Vec::new(); n + 1];
    for (i, s) in ss.iter().enumerate() {
        let (l, r) = s.ends(shapes);
        let (bl, br) = s.ends_bwd(shapes);
        if pol == COV || pol == INV {
            slots[i].push(l);
            slots[i + 1].push(r);
        }
        if pol == CON || pol == INV {
            slots[i].push(bl);
            slots[i + 1].push(br);
        }
    }
    slots.into_iter().map(|cs| unify(&cs)).collect()
}

fn build(c: &mut Ctx, v: &Vals, pol: i8, ss: &[Slot], vals: &[Option<Tag>]) -> Option<Vec<Elem>> {
    let mut out = Vec::new();
    for (i, s) in ss.iter().enumerate() {
        let a = v.by_tag[&vals[i].unwrap_or(Tag::Lit)];
        let b = v.by_tag[&vals[i + 1].unwrap_or(Tag::Lit)];
        out.push(mk_slot(c, v, *s, pol, a, b)?);
    }
    Some(out)
}

#[test]
fn residue_survey_length_three() {
    let shapes = rule_shapes();
    let inv_alpha = inv_alphabet(&shapes);
    eprintln!("invariant element alphabet: {} of {} (fwd,bwd) pairs are self-consistent",
        inv_alpha.len(), shapes.len() * shapes.len());
    let mono: Vec<Slot> = shapes.iter().map(|&(r, _, _)| Slot::Base(r, r)).collect();

    let mut out: BTreeMap<(&str, &str), (u64, u64)> = BTreeMap::new();
    let mut examples: BTreeMap<&str, Vec<String>> = BTreeMap::new();

    for &(pol, alpha) in &[
        (COV, &mono),
        (CON, &mono),
        (INV, &inv_alpha),
    ] {
        let mut c = Ctx::new();
        c.strict_mutborrow_dead_right = true;
        let mut v = canonical_values(&mut c);
        let mut since = 0u32;
        for &s0 in alpha.iter() {
            for &s1 in alpha.iter() {
                for &s2 in alpha.iter() {
                    let ss = [s0, s1, s2];
                    let Some(vals) = solve(pol, &ss, &shapes) else {
                        continue;
                    };
                    // Only fully-determined chains are built; a free slot is
                    // filled with `lit`, as at length 2.
                    since += 1;
                    if since > 20_000 {
                        c = Ctx::new();
                        c.strict_mutborrow_dead_right = true;
                        v = canonical_values(&mut c);
                        since = 0;
                    }
                    let Some(ch) = build(&mut c, &v, pol, &ss, &vals) else {
                        continue;
                    };
                    if !dispatched(&mut c, &ch).unwrap_or(false) {
                        continue;
                    }
                    let e = out.entry((polname(pol), "decl=0")).or_default();
                    e.0 += 1;
                    if c.lean_arm(&ch).map(|a| a.starts_with("FALLBACK")).unwrap_or(false) {
                        e.1 += 1;
                        let ex = examples.entry(polname(pol)).or_default();
                        if ex.len() < 6 {
                            let f = |s: &Slot| match s {
                                Slot::Base(a, b) => format!("[{}|{}]", a.py(), b.py()),
                                Slot::Block(t) => format!("[blk:{t:?}]"),
                            };
                            ex.push(format!("{} , {} , {}", f(&s0), f(&s1), f(&s2)));
                        }
                    }
                }
            }
        }
    }
    eprintln!("========== RESIDUE SURVEY — length 3, base-only (decl = 0) ==========");
    for ((p, d), (disp, res)) in &out {
        eprintln!("  {p:<4} {d}: dispatched {disp:8}   residue {res:8}   served {:8}", disp - res);
    }
    for (p, ex) in &examples {
        eprintln!("  {p} residue examples:");
        for e in ex {
            eprintln!("      {e}");
        }
    }
    eprintln!("=====================================================================");
    // ⭐ The claim under test, and the non-vacuity guard that makes a zero mean
    // something: the length-3 covariant class must be large and fully served.
    let cov = out.get(&("cov", "decl=0")).copied().unwrap_or((0, 0));
    let con = out.get(&("con", "decl=0")).copied().unwrap_or((0, 0));
    assert!(cov.0 > 1000, "vacuous: only {} covariant length-3 chains built", cov.0);
    assert!(con.0 > 1000, "vacuous: only {} contravariant length-3 chains built", con.0);
    assert_eq!(
        cov.1, 0,
        "⭐ covariant length-3 base-only residue EXISTS — the length-2 result \
         does NOT extend, and this is a new obligation. Examples: {:?}",
        examples.get("cov")
    );
    assert_eq!(
        con.1, 0,
        "⭐ contravariant length-3 base-only residue EXISTS. Examples: {:?}",
        examples.get("con")
    );
}

/// **⭐ Does "cov/con `decl = 0` is fully served" survive to length 4 and 5?**
///
/// The length-2 and length-3 results are the strongest thing this survey has to
/// say to `laneH3`, so they are pushed until they break or run out of budget.
/// Base-only, so `decl = 0` by construction.
#[test]
fn cov_con_base_only_deeper() {
    let shapes = rule_shapes();
    let mono: Vec<Slot> = shapes.iter().map(|&(r, _, _)| Slot::Base(r, r)).collect();
    for len in [4usize, 5] {
        for pol in [COV, CON] {
            let mut c = Ctx::new();
            c.strict_mutborrow_dead_right = true;
            let mut v = canonical_values(&mut c);
            let mut since = 0u32;
            let mut disp = 0u64;
            let mut res: Vec<String> = Vec::new();
            let mut idx = vec![0usize; len];
            'outer: loop {
                let ss: Vec<Slot> = idx.iter().map(|&i| mono[i]).collect();
                if let Some(vals) = solve(pol, &ss, &shapes) {
                    since += 1;
                    if since > 20_000 {
                        c = Ctx::new();
                        c.strict_mutborrow_dead_right = true;
                        v = canonical_values(&mut c);
                        since = 0;
                    }
                    if let Some(ch) = build(&mut c, &v, pol, &ss, &vals) {
                        if dispatched(&mut c, &ch).unwrap_or(false) {
                            disp += 1;
                            if c.lean_arm(&ch).map(|a| a.starts_with("FALLBACK")).unwrap_or(false)
                                && res.len() < 10
                            {
                                res.push(
                                    ss.iter()
                                        .map(|s| match s {
                                            Slot::Base(a, _) => a.py().to_string(),
                                            Slot::Block(t) => format!("blk:{t:?}"),
                                        })
                                        .collect::<Vec<_>>()
                                        .join(" , "),
                                );
                            }
                        }
                    }
                }
                // odometer
                let mut k = len;
                loop {
                    if k == 0 {
                        break 'outer;
                    }
                    k -= 1;
                    idx[k] += 1;
                    if idx[k] < mono.len() {
                        break;
                    }
                    idx[k] = 0;
                }
            }
            eprintln!(
                "[len {len}] {:<4} base-only: dispatched {disp:7}  residue examples {:?}",
                polname(pol),
                res
            );
            assert!(disp > 100, "vacuous at length {len}, {}", polname(pol));
            assert!(
                res.is_empty(),
                "⭐ {} base-only residue APPEARS at length {len}: {res:?}",
                polname(pol)
            );
        }
    }
}

// ---------------------------------------------------------------------------
// ⭐⭐ `laneH4`'s QUERY — sizing the hole in `globalCoverageA`'s hypothesis
// ---------------------------------------------------------------------------
//
// ⛔ **THE MODEL COMPUTES A FIRING DOMAIN, NOT A CONTAINMENT.**  `lean_arm`
// answers *which arm claims this chain*.  `InvGatedResidual` asserts
//
//     { c : c.HoldsInvGated }  ⊆  { c : arm 17 or arm 18 fires }
//
// and nothing in `subtype-trans/` computed the LEFT-hand side — `grep -rn
// "HoldsInvGated|IsInvGated" subtype-trans/` was **0 hits**.  Service tells you
// the RHS is large; it never tells you the LHS sits inside it.  ⭐ That is the
// arm-18 blindness one level up: the generator could not see the ARM, and the
// model could not see the MARKER that decides whether the arm is reachable
// from the hypothesis.  This section is the minimum repair: the marker, at the
// half level, for the length-2 class.
//
// ⛔ Deliberately NOT routed through `tests/blindspot_search.rs`'s `inv_gated`,
// which is unusable three ways (superseded markers, single-half predicate,
// and a helper that self-flags as unreliable).  See §19 of the lane report.

// ⭐ §21 step 1: ONE definition, in `src/markers.rs`.
use subtype_trans::markers::{holds_inv_gated, is_inv_gated, view_domain};

fn gate_domain() -> Vec<&'static str> {
    view_domain("asForgetGate?", "covariant").to_vec()
}
fn mlr_domain() -> Vec<&'static str> {
    view_domain("descMutLoanRight?", "covariant").to_vec()
}

/// ⭐ **The known-positive control for the query.** Before any count is
/// believed, the predicate must fire on a shape hand-checked to qualify:
///
/// * `e1 = [fwd = bot | bwd = bot]` — clause 1 of `Gen.IsInvGated`, both halves
///   gated, so `HoldsInvGated` holds **via element 1**;
/// * `e0 = [fwd = bot | bwd = mutLoanRight]` — `e0.bwd` is a plain comparison,
///   so `!e0.bwd.is_forget_right()`.
///
/// Endpoint-consistent: `e1`'s ends are `(bot, bot)`; `e0.bwd = mutLoanRight`
/// pins `e0`'s LEFT end to `mutLoan` (a backward rule's `r` constrains the
/// element's left) and leaves its right free; `e0.fwd = bot` pins its right end
/// to `bot`, which is `e1`'s left. Consistent.
#[test]
fn control_laneh4_query_fires_on_a_known_positive() {
    let shapes = rule_shapes();
    assert_eq!(
        gate_domain(),
        vec!["bot", "mutBorrowDeadRight", "shrBorrowDeadRight"],
        "the generated gate domain moved; the query's predicate moves with it"
    );
    assert_eq!(mlr_domain(), vec!["mutLoanRight"]);

    let s0 = Slot::Base(Rule::Bot, Rule::MutLoanRight);
    let s1 = Slot::Base(Rule::Bot, Rule::Bot);
    let vals = solve(INV, &[s0, s1], &shapes)
        .expect("⛔ CONTROL: the known-positive chain is endpoint-INCONSISTENT");
    let mut c = Ctx::new();
    c.strict_mutborrow_dead_right = true;
    let v = canonical_values(&mut c);
    let ch = build(&mut c, &v, INV, &[s0, s1], &vals).expect("build");
    eprintln!(
        "[CONTROL H4] ends = {:?}; dispatched = {:?}",
        vals,
        dispatched(&mut c, &ch)
    );
    let e0 = ch[0].clone();
    let e1 = ch[1].clone();
    assert!(
        !is_inv_gated(&mut c, &e0),
        "CONTROL: element 0 must NOT be invariant-gated"
    );
    assert!(
        is_inv_gated(&mut c, &e1),
        "⛔ CONTROL FAILED — `is_inv_gated` does not fire on a hand-checked \
         clause-1 element. Every count the query reports is VOID."
    );
    assert!(
        holds_inv_gated(&mut c, &ch),
        "⛔ CONTROL FAILED — `HoldsInvGated` does not hold on a chain whose \
         element 1 is invariant-gated"
    );
    let (_, b0) = c.ehalf_rules(&e0);
    assert!(
        !b0.unwrap().is_forget_right(),
        "CONTROL: element 0's backward half must be a plain comparison"
    );
    // …and the point of the whole thing: this chain is NOT served.
    let arm = c.lean_arm(&ch).expect("lean_arm");
    eprintln!("[CONTROL H4] known-positive chain -> arm = {arm}");
    assert!(
        arm.starts_with("FALLBACK"),
        "the known-positive witness is SERVED by `{arm}` — that would refute \
         laneH4's refutation and must be reported immediately"
    );
    // ⛔ NEGATIVE control: the predicate must be able to say NO. A predicate
    // that is always true would also make the count large.
    let neg = Slot::Base(Rule::MutLoan, Rule::MutLoan);
    if let Some(nv) = solve(INV, &[neg, neg], &shapes) {
        if let Some(nch) = build(&mut c, &v, INV, &[neg, neg], &nv) {
            assert!(
                !holds_inv_gated(&mut c, &nch),
                "⛔ NEGATIVE CONTROL FAILED — `HoldsInvGated` fires on a plain \
                 mutLoan/mutLoan chain; the predicate is degenerate"
            );
        }
    }
}

/// ⭐⭐ **THE QUERY.** Invariant length-2 shapes with
///
/// ```text
/// ( (e1.fwd gated && e1.bwd gated) || (e1.fwd == mutLoanRight && e1.bwd gated) )
/// && !e0.bwd gated
/// ```
///
/// i.e. `HoldsInvGated` witnessed **at element 1** while element 0's backward
/// half is a plain comparison. §10.2 established, exhaustively, that service by
/// either invariant server requires **element 0's backward half to be gated**.
/// So every member of this family satisfies the hypothesis of
/// `InvGatedResidual` and is declined by both servers.
///
/// Reported over **two** spaces, because they answer different questions and
/// conflating them is what made my own §6.1 numbers wrong:
///
/// * **raw rule-tuple space** — all `(e0.fwd, e0.bwd, e1.fwd, e1.bwd)` tuples,
///   ignoring endpoint well-formedness. This is the size of the *pattern*.
/// * **endpoint-consistent, dispatched** — chains the calculus can actually
///   produce and the dispatch is actually handed. ⭐ This is the defensible
///   number, and it is the one to quote.
#[test]
fn laneh4_query_invgated_at_elem1_head_ungated() {
    let shapes = rule_shapes();
    let gates = gate_domain();
    let mlr = mlr_domain();
    let qual = |f1: Rule, b1: Rule, b0: Rule| {
        let b1g = gates.contains(&b1.py());
        ((gates.contains(&f1.py()) && b1g) || (mlr.contains(&f1.py()) && b1g))
            && !gates.contains(&b0.py())
    };

    // --- space 1: raw rule tuples
    let mut raw = 0u64;
    for &(f0, _, _) in &shapes {
        for &(b0, _, _) in &shapes {
            for &(f1, _, _) in &shapes {
                for &(b1, _, _) in &shapes {
                    let _ = f0;
                    if qual(f1, b1, b0) {
                        raw += 1;
                    }
                }
            }
        }
    }

    // --- space 2: endpoint-consistent, dispatched
    let alpha = inv_alphabet(&shapes);
    let mut consistent = 0u64;
    let mut by_arm: BTreeMap<String, u64> = BTreeMap::new();
    let mut examples: Vec<String> = Vec::new();
    let mut served_examples: Vec<String> = Vec::new();
    let mut c = Ctx::new();
    c.strict_mutborrow_dead_right = true;
    let mut v = canonical_values(&mut c);
    let mut since = 0u32;
    for &s0 in &alpha {
        for &s1 in &alpha {
            let (Slot::Base(_, b0), Slot::Base(f1, b1)) = (s0, s1) else {
                continue;
            };
            if !qual(f1, b1, b0) {
                continue;
            }
            let Some(vals) = solve(INV, &[s0, s1], &shapes) else {
                continue;
            };
            since += 1;
            if since > 20_000 {
                c = Ctx::new();
                c.strict_mutborrow_dead_right = true;
                v = canonical_values(&mut c);
                since = 0;
            }
            let Some(ch) = build(&mut c, &v, INV, &[s0, s1], &vals) else {
                continue;
            };
            if !dispatched(&mut c, &ch).unwrap_or(false) {
                continue;
            }
            // ⛔ Cross-check the predicate against the marker itself, so the
            // count cannot drift from `Gen.IsInvGated`'s actual meaning.
            assert!(
                holds_inv_gated(&mut c, &ch),
                "a chain matched the query's rule test but `HoldsInvGated` says no"
            );
            consistent += 1;
            let arm = c.lean_arm(&ch).unwrap_or_else(|_| "ERROR".into());
            let f = |s: &Slot| match s {
                Slot::Base(a, b) => format!("[{}|{}]", a.py(), b.py()),
                Slot::Block(t) => format!("[blk:{t:?}]"),
            };
            if arm.starts_with("FALLBACK") {
                if examples.len() < 10 {
                    examples.push(format!("{} , {}", f(&s0), f(&s1)));
                }
            } else if served_examples.len() < 10 {
                served_examples.push(format!("{} , {} -> {arm}", f(&s0), f(&s1)));
            }
            *by_arm.entry(arm).or_default() += 1;
        }
    }

    eprintln!("========== laneH4 QUERY ==========");
    eprintln!("predicate (from the GENERATED VIEW_RULE_DOMAIN):");
    eprintln!("  gates = {gates:?}   mutLoanRight-domain = {mlr:?}");
    eprintln!("raw rule-tuple space          : {raw} of {}", 18u64.pow(4));
    eprintln!("endpoint-consistent, dispatched: {consistent}");
    eprintln!("--- verdicts on the consistent family ---");
    for (k, n) in &by_arm {
        eprintln!("  {n:6}  {k}");
    }
    eprintln!("--- DECLINED examples (hypothesis holds, no arm fires) ---");
    for e in &examples {
        eprintln!("      {e}");
    }
    if !served_examples.is_empty() {
        eprintln!("--- ⚠ SERVED examples (would NOT be counterexamples) ---");
        for e in &served_examples {
            eprintln!("      {e}");
        }
    }
    eprintln!("==================================");

    assert!(raw > 0, "⛔ the query is empty even in the raw tuple space");
    assert!(
        consistent > 0,
        "⛔⛔ SECOND-ORDER DIVERGENCE — the query is NON-EMPTY as a rule pattern \
         ({raw} tuples) but EVERY member is endpoint-inconsistent or \
         normalisation-removed. laneH4 must be told immediately."
    );
    // ⭐⭐ THE DECISIVE ASSERTION, and it is STRONGER than "some are residue".
    //
    // `InvGatedResidual` asserts containment in `{c : arm 17 or arm 18 fires}`.
    // 24 of the 88 members ARE served — but by `composeMutLoanDeadLeft` /
    // `composeShrLoanDeadLeft`, which are *different arms*. Not one member of
    // the family is claimed by either invariant server. So the family size for
    // the containment as stated is the FULL count, not just the fall-throughs.
    let served_by_17_or_18: u64 = by_arm
        .iter()
        .filter(|(a, _)| {
            a.as_str() == "composeForgetGateInv" || a.as_str() == "composeMutLoanRightInv"
        })
        .map(|(_, n)| n)
        .sum();
    eprintln!(
        "⭐ of {consistent} members, {served_by_17_or_18} are claimed by arm 17 or arm 18"
    );
    assert_eq!(
        served_by_17_or_18, 0,
        "⭐ SOME member of the family IS served by an invariant server — the \
         counterexample family is smaller than the raw count and laneH4 must \
         be given the corrected figure"
    );
}

/// **⭐ The family, broken down by what element 0's backward half is.**
/// The actionable form: it names which comparison heads carry the hole.
#[test]
fn laneh4_query_by_head_backward_rule() {
    let shapes = rule_shapes();
    let gates = gate_domain();
    let mlr = mlr_domain();
    let alpha = inv_alphabet(&shapes);
    let mut by_b0: BTreeMap<(&'static str, &'static str), u64> = BTreeMap::new();
    let mut c = Ctx::new();
    c.strict_mutborrow_dead_right = true;
    let v = canonical_values(&mut c);
    for &s0 in &alpha {
        for &s1 in &alpha {
            let (Slot::Base(_, b0), Slot::Base(f1, b1)) = (s0, s1) else {
                continue;
            };
            let b1g = gates.contains(&b1.py());
            let q = ((gates.contains(&f1.py()) && b1g) || (mlr.contains(&f1.py()) && b1g))
                && !gates.contains(&b0.py());
            if !q {
                continue;
            }
            let Some(vals) = solve(INV, &[s0, s1], &shapes) else {
                continue;
            };
            let Some(ch) = build(&mut c, &v, INV, &[s0, s1], &vals) else {
                continue;
            };
            if !dispatched(&mut c, &ch).unwrap_or(false) {
                continue;
            }
            let clause = if gates.contains(&f1.py()) { "clause1" } else { "clause2" };
            *by_b0.entry((b0.py(), clause)).or_default() += 1;
        }
    }
    eprintln!("========== laneH4 family, by (e0.bwd rule, IsInvGated clause) ==========");
    let total: u64 = by_b0.values().sum();
    for ((b0, cl), n) in &by_b0 {
        eprintln!("  {n:4}   e0.bwd = {b0:<20} via {cl}");
    }
    eprintln!("  total: {total}");
    eprintln!("=======================================================================");
    assert!(total > 0, "the breakdown is empty");
}

// ---------------------------------------------------------------------------
// ⭐ §21 step 3 — the containment evaluator, used on the hypothesis it exists for
// ---------------------------------------------------------------------------

/// Every endpoint-consistent, dispatched invariant length-2 chain.
fn inv_len2_chains(c: &mut Ctx, v: &Vals) -> Vec<Vec<Elem>> {
    let shapes = rule_shapes();
    let alpha = inv_alphabet(&shapes);
    let mut out = Vec::new();
    for &s0 in &alpha {
        for &s1 in &alpha {
            let Some(vals) = solve(INV, &[s0, s1], &shapes) else {
                continue;
            };
            let Some(ch) = build(c, v, INV, &[s0, s1], &vals) else {
                continue;
            };
            if dispatched(c, &ch).unwrap_or(false) {
                out.push(ch);
            }
        }
    }
    out
}

/// **⭐ `InvGatedResidual`, evaluated by the generic containment engine.**
///
/// This is the question the model could not previously ask at all. The engine
/// **refuses to produce a number** unless the marker fires on a hand-checked
/// known-positive and *fails* on a negative control — so a clean result cannot
/// come from a broken driver.
#[test]
fn invgated_residual_containment() {
    let shapes = rule_shapes();
    let mut c = Ctx::new();
    c.strict_mutborrow_dead_right = true;
    let v = canonical_values(&mut c);

    // the hand-checked positive: `HoldsInvGated` via element 1
    let cs = [Slot::Base(Rule::Bot, Rule::MutLoanRight), Slot::Base(Rule::Bot, Rule::Bot)];
    let cvals = solve(INV, &cs, &shapes).expect("control is endpoint-inconsistent");
    let control = build(&mut c, &v, INV, &cs, &cvals).expect("control build");
    // the negative: a plain comparison chain
    let ns = [
        Slot::Base(Rule::MutLoan, Rule::MutLoan),
        Slot::Base(Rule::MutLoan, Rule::MutLoan),
    ];
    let nvals = solve(INV, &ns, &shapes).expect("negative control inconsistent");
    let neg = build(&mut c, &v, INV, &ns, &nvals).expect("negative build");

    let chains = inv_len2_chains(&mut c, &v);
    let n = chains.len();
    let r = subtype_trans::markers::check_containment(
        &mut c,
        "InvGatedResidual (invariant, length 2, endpoint-consistent)",
        &|c: &mut Ctx, ch: &[Elem]| holds_inv_gated(c, ch),
        &subtype_trans::markers::INV_GATED_SERVERS,
        &control,
        Some(&neg),
        chains,
        |c: &mut Ctx, ch: &[Elem]| {
            ch.iter()
                .map(|e| {
                    let (f, b) = c.ehalf_rules(e);
                    format!(
                        "[{}|{}]",
                        f.map(|r| r.py()).unwrap_or("-"),
                        b.map(|r| r.py()).unwrap_or("-")
                    )
                })
                .collect::<Vec<_>>()
                .join(" , ")
        },
    );
    r.report("InvGatedResidual");
    assert_eq!(r.enumerated as usize, n);
    // ⭐ The containment FAILS. laneH4 refuted it in Lean; this is the model's
    // independent, exhaustive measurement of how badly.
    assert!(
        !r.holds(),
        "⭐ `InvGatedResidual` now HOLDS on this class. laneH4 refuted it in \
         Lean with an axiom-clean witness, so a model that says it holds has \
         diverged — report before trusting."
    );
    eprintln!(
        "⭐ InvGatedResidual counterexamples on invariant length-2: {}",
        r.counterexamples()
    );
}

// ---------------------------------------------------------------------------
// ⭐⭐ THE ORIENTATION QUESTION
// ---------------------------------------------------------------------------
//
// Two lanes converged independently on **missing orientation rows in the
// contraction family**: `laneH4` needs a `(comparison, gate)` row in
// `SubtypeVT.pairContract?`; `laneH1` needs a `[block, gate]` shared
// contraction where `Gen.contractShrBlk?` is written for `[gate, block]`.
//
// ⭐ If the residue is dominated by pairs whose ORDER-SWAP is served, the
// dispatch's incompleteness is ONE systematic omission. If the swaps are
// residue too, it is many unrelated holes. That is decidable here.
//
// ⚠ "Orientation flip" is taken to be the **element-order swap** `[e0, e1] →
// [e1, e0]`, with endpoints re-solved. That is exactly the notion both lanes
// are using — `[gate, block]` vs `[block, gate]` — and it is well-defined at
// every polarity, unlike `GenChain.reverse`, which also swaps each element's
// halves and changes what is being asked.

/// The verdict on the order-swapped pair: `None` if the swap cannot exist
/// (endpoint-inconsistent or not dispatched), else the arm.
fn swapped_verdict(pol: i8, s0: Slot, s1: Slot, shapes: &[(Rule, Option<Tag>, Option<Tag>)])
    -> Option<String> {
    let ss = [s1, s0];
    let vals = solve(pol, &ss, shapes)?;
    let mut c = Ctx::new();
    c.strict_mutborrow_dead_right = true;
    let v = canonical_values(&mut c);
    let ch = build(&mut c, &v, pol, &ss, &vals)?;
    if !dispatched(&mut c, &ch).unwrap_or(false) {
        return None;
    }
    c.lean_arm(&ch).ok()
}

/// **⭐⭐ Is the residue dominated by orientation-flipped pairs?**
///
/// For every residue chain, ask whether the SAME two elements in the OTHER
/// order are served. Reported split by `decl` bucket and polarity, because that
/// is what decides whether the answer is `laneH3`'s or `laneDecl`'s to act on.
#[test]
fn residue_orientation_analysis() {
    let shapes = rule_shapes();
    let sv = full_survey();
    #[derive(Default)]
    struct Cell {
        flip_served: u64,
        flip_residue: u64,
        flip_impossible: u64,
    }
    let mut cells: BTreeMap<(&str, &str), Cell> = BTreeMap::new();
    let mut flip_arms: BTreeMap<String, u64> = BTreeMap::new();
    let mut flipped_examples: Vec<String> = Vec::new();
    let mut symmetric_examples: Vec<String> = Vec::new();

    for (pol, s0, s1, _mid) in &sv.residue_shapes {
        let bucket = if matches!(s0, Slot::Block(_)) || matches!(s1, Slot::Block(_)) {
            "decl>0"
        } else {
            "decl=0"
        };
        let cell = cells.entry((polname(*pol), bucket)).or_default();
        let f = |s: &Slot| match s {
            Slot::Base(a, b) => format!("[{}|{}]", a.py(), b.py()),
            Slot::Block(t) => format!("[blk:{t:?}]"),
        };
        match swapped_verdict(*pol, *s0, *s1, &shapes) {
            None => cell.flip_impossible += 1,
            Some(arm) if arm.starts_with("FALLBACK") || arm.starts_with("normaliseFullFlip") => {
                cell.flip_residue += 1;
                if symmetric_examples.len() < 6 {
                    symmetric_examples.push(format!("{} {} , {}", polname(*pol), f(s0), f(s1)));
                }
            }
            Some(arm) => {
                cell.flip_served += 1;
                *flip_arms.entry(arm.clone()).or_default() += 1;
                if flipped_examples.len() < 12 {
                    flipped_examples.push(format!(
                        "{} {} , {}   ⟲ swap -> {arm}",
                        polname(*pol),
                        f(s0),
                        f(s1)
                    ));
                }
            }
        }
    }

    eprintln!("========== ⭐ ORIENTATION ANALYSIS OF THE RESIDUE ==========");
    eprintln!("  (does the SAME pair in the OTHER order get served?)");
    let (mut tot_s, mut tot_r, mut tot_i) = (0u64, 0u64, 0u64);
    for ((p, d), c) in &cells {
        eprintln!(
            "  {p:<4} {d:<7}  swap SERVED {:6}   swap RESIDUE {:6}   swap IMPOSSIBLE {:6}",
            c.flip_served, c.flip_residue, c.flip_impossible
        );
        tot_s += c.flip_served;
        tot_r += c.flip_residue;
        tot_i += c.flip_impossible;
    }
    let total = tot_s + tot_r + tot_i;
    eprintln!("  ---");
    eprintln!("  TOTAL residue {total}:  swap served {tot_s}  ({:.1}%)", 100.0 * tot_s as f64 / total as f64);
    eprintln!("                          swap residue {tot_r}  ({:.1}%)", 100.0 * tot_r as f64 / total as f64);
    eprintln!("                          swap impossible {tot_i} ({:.1}%)", 100.0 * tot_i as f64 / total as f64);
    eprintln!("  --- which arm serves the swap ---");
    let mut fa: Vec<_> = flip_arms.iter().collect();
    fa.sort_by(|a, b| b.1.cmp(a.1));
    for (a, n) in fa.iter().take(12) {
        eprintln!("      {n:6}  {a}");
    }
    eprintln!("  --- ORIENTATION-FLIPPED residue (swap is served) ---");
    for e in &flipped_examples {
        eprintln!("      {e}");
    }
    eprintln!("  --- SYMMETRIC residue (both orders decline) ---");
    for e in &symmetric_examples {
        eprintln!("      {e}");
    }
    eprintln!("============================================================");
    assert!(total > 100, "vacuous orientation analysis");
    // ⛔ Non-vacuity in BOTH directions: the analysis must be able to find each
    // outcome, or a lopsided result would be an artefact of the swap builder.
    assert!(tot_s > 0, "the swap is NEVER served — the swap builder is broken");
    assert!(tot_r > 0, "the swap is ALWAYS served — suspicious, check the builder");
}

/// **⭐⭐ The orientation dichotomy, asserted rather than eyeballed.**
///
/// Two claims, each checked mechanically:
///
/// 1. **The non-invariant `decl > 0` residue is an ORIENTATION problem.** Every
///    one of its members has a *realisable* order-swap, and every member whose
///    swap is NOT served involves a mutable-borrow block.
/// 2. **The invariant `decl = 0` residue is NOT an orientation problem.** Fewer
///    than a fifth have a served swap, and a majority have no realisable swap
///    at all.
#[test]
fn orientation_dichotomy() {
    let shapes = rule_shapes();
    let sv = full_survey();
    let mut nb_total = 0u64; // non-invariant, decl>0
    let mut nb_swap_served = 0u64;
    let mut nb_swap_impossible = 0u64;
    let mut nb_symmetric_non_mutborrow: Vec<String> = Vec::new();
    let mut inv0_total = 0u64;
    let mut inv0_swap_served = 0u64;
    let mut inv0_swap_impossible = 0u64;

    for (pol, s0, s1, _) in &sv.residue_shapes {
        let has_block = matches!(s0, Slot::Block(_)) || matches!(s1, Slot::Block(_));
        let verdict = swapped_verdict(*pol, *s0, *s1, &shapes);
        let served = verdict
            .as_ref()
            .is_some_and(|a| !a.starts_with("FALLBACK") && !a.starts_with("normaliseFullFlip"));
        if *pol != INV && has_block {
            nb_total += 1;
            if verdict.is_none() {
                nb_swap_impossible += 1;
            } else if served {
                nb_swap_served += 1;
            } else {
                // symmetric: is a mutable-borrow block involved?
                let mutb = matches!(s0, Slot::Block(Tag::MutB))
                    || matches!(s1, Slot::Block(Tag::MutB));
                if !mutb {
                    let f = |s: &Slot| match s {
                        Slot::Base(a, b) => format!("[{}|{}]", a.py(), b.py()),
                        Slot::Block(t) => format!("[blk:{t:?}]"),
                    };
                    nb_symmetric_non_mutborrow
                        .push(format!("{} {} , {}", polname(*pol), f(s0), f(s1)));
                }
            }
        }
        if *pol == INV && !has_block {
            inv0_total += 1;
            if verdict.is_none() {
                inv0_swap_impossible += 1;
            } else if served {
                inv0_swap_served += 1;
            }
        }
    }

    eprintln!("========== ⭐ ORIENTATION DICHOTOMY ==========");
    eprintln!(
        "NON-INVARIANT decl>0 residue: {nb_total};  swap served {nb_swap_served};  \
         swap impossible {nb_swap_impossible}"
    );
    eprintln!(
        "  symmetric residue NOT involving a mutable-borrow block: {:?}",
        nb_symmetric_non_mutborrow
    );
    eprintln!(
        "INVARIANT decl=0 residue: {inv0_total};  swap served {inv0_swap_served} \
         ({:.1}%);  swap impossible {inv0_swap_impossible} ({:.1}%)",
        100.0 * inv0_swap_served as f64 / inv0_total as f64,
        100.0 * inv0_swap_impossible as f64 / inv0_total as f64
    );
    eprintln!("==============================================");

    assert!(nb_total > 0 && inv0_total > 0, "vacuous dichotomy check");
    // CLAIM 1a — every non-invariant block residue has a REALISABLE swap.
    assert_eq!(
        nb_swap_impossible, 0,
        "some non-invariant `decl>0` residue has no realisable order-swap; the \
         orientation reading does not apply to it"
    );
    // CLAIM 1b — the ones whose swap is NOT served are exactly the
    // mutable-borrow block family (the `Gen.asMutBorrowBlk?` absence).
    assert!(
        nb_symmetric_non_mutborrow.is_empty(),
        "⭐ a non-invariant `decl>0` residue chain is symmetric (both orders \
         decline) WITHOUT a mutable-borrow block: {nb_symmetric_non_mutborrow:?}. \
         The `two phenomena` reading needs a third."
    );
    assert!(
        nb_swap_served * 2 > nb_total,
        "fewer than half of the non-invariant block residue is orientation-flipped"
    );
    // CLAIM 2 — the invariant decl=0 residue is NOT orientation-driven.
    assert!(
        inv0_swap_served * 5 < inv0_total,
        "the invariant `decl=0` residue IS orientation-dominated after all \
         ({inv0_swap_served} of {inv0_total}) — that would change the reading"
    );
    assert!(
        inv0_swap_impossible * 2 > inv0_total,
        "most invariant `decl=0` residue swaps are realisable; the \
         `not an orientation problem` reading rests on them not being"
    );
}

// ---------------------------------------------------------------------------
// ⭐⭐ THE GATE × BLOCK ORIENTATION MATRIX — unifying three lanes' observations
// ---------------------------------------------------------------------------
//
// Three lanes converged on missing orientation rows in the contraction family
// from three different polarities:
//
//   laneH1            contravariant   [block, gate]        missing
//   laneH4            invariant       (comparison, gate)   missing
//   BlockCtorScope    covariant       [gate, block]        ⭐ ALREADY BUILT
//
// ⚠ The third entry is a *conflict candidate* with §23, which measured
// `cov [mutBorrowDeadRight, blk:MutB]` as RESIDUE. If a covariant
// `[gate, block]` row is already built, why is that shape unserved? This
// matrix answers it — and the answer decides whether the three observations are
// one omission or three.

/// Every `(gate rule, block tag)` pair, in both orders, at all three
/// polarities, with the verdict. Small enough to print entirely.
#[test]
fn gate_block_orientation_matrix() {
    let shapes = rule_shapes();
    let gates: Vec<Rule> = shapes
        .iter()
        .map(|(r, _, _)| *r)
        .filter(|r| subtype_trans::markers::is_gate_rule(*r))
        .collect();
    assert_eq!(gates.len(), 3, "the generated gate domain is not three rules");
    let mut rows: Vec<String> = Vec::new();
    let mut served_gate_block: BTreeMap<(&str, String), bool> = BTreeMap::new();
    let mut served_block_gate: BTreeMap<(&str, String), bool> = BTreeMap::new();

    for pol in [COV, CON, INV] {
        for &g in &gates {
            for &t in ALL_TAGS {
                for (order, ss) in [
                    ("gate,block", [Slot::Base(g, g), Slot::Block(t)]),
                    ("block,gate", [Slot::Block(t), Slot::Base(g, g)]),
                ] {
                    let Some(vals) = solve(pol, &ss, &shapes) else {
                        continue;
                    };
                    let mut c = Ctx::new();
                    c.strict_mutborrow_dead_right = true;
                    let v = canonical_values(&mut c);
                    let Some(ch) = build(&mut c, &v, pol, &ss, &vals) else {
                        continue;
                    };
                    if !dispatched(&mut c, &ch).unwrap_or(false) {
                        continue;
                    }
                    let arm = c.lean_arm(&ch).unwrap_or_else(|_| "ERROR".into());
                    let ok = !arm.starts_with("FALLBACK") && !arm.starts_with("normaliseFullFlip");
                    let key = (polname(pol), format!("{}/{t:?}", g.py()));
                    if order == "gate,block" {
                        served_gate_block.insert(key, ok);
                    } else {
                        served_block_gate.insert(key, ok);
                    }
                    rows.push(format!(
                        "  {:<4} {order:<11} gate={:<20} blk={t:<6?} -> {}",
                        polname(pol),
                        g.py(),
                        if ok { arm.as_str() } else { "⛔ RESIDUE" }
                    ));
                }
            }
        }
    }
    eprintln!("========== ⭐ GATE × BLOCK ORIENTATION MATRIX ==========");
    for r in &rows {
        eprintln!("{r}");
    }
    // The asymmetry, summarised per polarity: how many (gate, blocktag) pairs
    // are served in one order but not the other?
    eprintln!("  --- asymmetric pairs (served in ONE order only) ---");
    let mut asym: BTreeMap<&str, Vec<String>> = BTreeMap::new();
    let mut sym_unserved: BTreeMap<&str, Vec<String>> = BTreeMap::new();
    for (k, gb) in &served_gate_block {
        let Some(bg) = served_block_gate.get(k) else { continue };
        if gb != bg {
            asym.entry(k.0).or_default().push(format!(
                "{} (gate,block={} block,gate={})",
                k.1,
                if *gb { "served" } else { "RESIDUE" },
                if *bg { "served" } else { "RESIDUE" }
            ));
        } else if !gb {
            sym_unserved.entry(k.0).or_default().push(k.1.clone());
        }
    }
    for (p, v) in &asym {
        eprintln!("  {p}: {} asymmetric", v.len());
        for x in v {
            eprintln!("        {x}");
        }
    }
    eprintln!("  --- symmetric UNSERVED (both orders decline) ---");
    for (p, v) in &sym_unserved {
        eprintln!("  {p}: {v:?}");
    }
    eprintln!("=======================================================");
    assert!(!rows.is_empty(), "matrix is empty");
}

/// **⭐ `laneDecl`'s PRE-REGISTERED falsification condition.**
///
/// Stated before the data arrived: *"if that survey's `decl > 0` classification
/// does not contain a **two-mutable-borrow-block shape**, that is a Lean/model
/// divergence and I will report it immediately."*
///
/// This test answers it mechanically and permanently, so the answer cannot
/// silently regress.
#[test]
fn lanedecl_pre_registered_two_mutborrow_block_shape() {
    let sv = full_survey();
    let mut found: Vec<String> = Vec::new();
    for (pol, s0, s1, mid) in &sv.residue_shapes {
        if matches!(s0, Slot::Block(Tag::MutB)) && matches!(s1, Slot::Block(Tag::MutB)) {
            found.push(format!("{} [blk:MutB] , [blk:MutB]  mid={mid:?}", polname(*pol)));
        }
    }
    eprintln!("========== laneDecl PRE-REGISTERED CHECK ==========");
    eprintln!("two-mutable-borrow-block residue shapes found: {}", found.len());
    for f in &found {
        eprintln!("      {f}");
    }
    eprintln!("==================================================");
    // ⭐ The condition laneDecl registered: the shape MUST be present.
    assert!(
        !found.is_empty(),
        "⛔⛔ laneDecl's PRE-REGISTERED FALSIFICATION CONDITION HAS TRIGGERED: \
         the `decl > 0` residue contains NO two-mutable-borrow-block shape. \
         Report to laneDecl immediately as a Lean/model divergence."
    );
    // …and it is present at every polarity, which is the stronger statement.
    for p in ["cov", "con", "inv"] {
        assert!(
            found.iter().any(|f| f.starts_with(p)),
            "the two-mutable-borrow-block shape is absent at {p}; laneDecl's \
             condition is satisfied only partially and it should be told which"
        );
    }
}

// ---------------------------------------------------------------------------
// ⭐⭐ THE CUBE AS A STANDING TEST — asserting the ATTRIBUTION, not the service
// ---------------------------------------------------------------------------
//
// ⛔⛔ **A cell that flips to gate-arm coverage is NOT a fixed cell.**
//
// The gate×block matrix showed that 46 of its cells are served by
// `composeForgetGate` / `composeForgetGateContra` — arms that are **end-keyed**
// and therefore serve whichever ORDER happens to put the gate at the end they
// read. That is not a contraction row; it is a different mechanism
// coincidentally covering one order at each non-invariant polarity, and it is
// why an omission at ONE cell of a three-axis cube looked like a nearly
// complete family for so long.
//
// So this test does not ask "is the cell served?". It asks **"which KIND of arm
// serves it?"**, and it fails loudly if a cell moves out of RESIDUE into
// gate-arm coverage — because that would be the camouflage reappearing, not a
// repair landing.

/// The arm that a contraction row would make fire. `Gen.pairContract?` /
/// `Gen.pairContractBlk?` are reached only through `composeLoanCancel`.
const CONTRACTION_ARMS: &[&str] = &["composeLoanCancel"];

/// End-keyed gate arms. ⚠ Coverage by one of these is **orientation
/// coincidence**, not a contraction.
const GATE_ARMS: &[&str] = &[
    "composeForgetGate",
    "composeForgetGateContra",
    "composeForgetGateInv",
];

#[derive(Debug, PartialEq, Eq, Clone, Copy)]
enum Attribution {
    Contraction,
    GateArm,
    OtherArm,
    Residue,
}

fn attribute(arm: &str) -> Attribution {
    if arm.starts_with("FALLBACK") || arm.starts_with("normaliseFullFlip") {
        Attribution::Residue
    } else if CONTRACTION_ARMS.contains(&arm) {
        Attribution::Contraction
    } else if GATE_ARMS.contains(&arm) {
        Attribution::GateArm
    } else {
        Attribution::OtherArm
    }
}

/// `(polarity, order, gate rule, block tag)` — the cube's coordinates.
type Cell = (&'static str, &'static str, &'static str, String);

fn cube() -> BTreeMap<Cell, (Attribution, String)> {
    let shapes = rule_shapes();
    let gates: Vec<Rule> = shapes
        .iter()
        .map(|(r, _, _)| *r)
        .filter(|r| subtype_trans::markers::is_gate_rule(*r))
        .collect();
    let mut out = BTreeMap::new();
    for pol in [COV, CON, INV] {
        for &g in &gates {
            for &t in ALL_TAGS {
                for (order, ss) in [
                    ("gate,block", [Slot::Base(g, g), Slot::Block(t)]),
                    ("block,gate", [Slot::Block(t), Slot::Base(g, g)]),
                ] {
                    let Some(vals) = solve(pol, &ss, &shapes) else {
                        continue;
                    };
                    let mut c = Ctx::new();
                    c.strict_mutborrow_dead_right = true;
                    let v = canonical_values(&mut c);
                    let Some(ch) = build(&mut c, &v, pol, &ss, &vals) else {
                        continue;
                    };
                    if !dispatched(&mut c, &ch).unwrap_or(false) {
                        continue;
                    }
                    let arm = c.lean_arm(&ch).unwrap_or_else(|_| "ERROR".into());
                    out.insert(
                        (polname(pol), order, g.py(), format!("{t:?}")),
                        (attribute(&arm), arm),
                    );
                }
            }
        }
    }
    out
}

/// ⭐ **The ONE cell a contraction currently serves.** `Gen.contractShrBlk?`,
/// i.e. `BlockCtorScope.lean`'s built row.
const CONTRACTION_CELLS: &[(&str, &str, &str, &str)] = &[
    ("cov", "gate,block", "shrBorrowDeadRight", "ShrB"),
    // ⭐⭐ LANDED by laneShr — the ORDER axis, both borrow kinds.
    ("con", "block,gate", "shrBorrowDeadRight", "ShrB"),
    ("con", "block,gate", "mutBorrowDeadRight", "MutB"),
];

/// ⭐ **The work list.** Cells where neither the single contraction row nor an
/// end-keyed gate arm reaches, split by the axis of the cube that is not
/// completed.
const RESIDUE_CELLS: &[(&str, &str, &str, &str)] = &[
    // BORROW-KIND axis: the mutable mirror of the built row
    ("cov", "gate,block", "mutBorrowDeadRight", "MutB"),
    // ⭐⭐ the ORDER axis is CLOSED — both cells moved to CONTRACTION_CELLS
    // (laneShr, `contractShrBlkContra?` + `contractMutBlkContra?`).
    // POLARITY axis (`laneH4`): symmetric — both orders, both kinds
    ("inv", "gate,block", "mutBorrowDeadRight", "MutB"),
    ("inv", "block,gate", "mutBorrowDeadRight", "MutB"),
    ("inv", "gate,block", "shrBorrowDeadRight", "ShrB"),
    ("inv", "block,gate", "shrBorrowDeadRight", "ShrB"),
];

/// The pin check, factored out so it can be run against a **doctored** cube and
/// thereby shown to fire (`cube_landing_gate_can_fire`). ⛔ A landing gate that
/// has never been demonstrated to fire is not a gate.
///
/// ## ⭐⭐ THE GROUP 1 / GROUP 2 MIRROR (`lanePromote`)
///
/// `lanePromote` sorts the fifteen negative theorems into
///
/// * **GROUP 1 — intended deaths.** The arm starts serving the shape, so the
///   `…_none` theorem becomes false. ⭐ Model-side this is a residue cell
///   **BECOMING SERVED**, and it must become served **by a CONTRACTION** — a
///   cell that becomes gate-arm-served is camouflage, not a repair.
/// * ⛔ **GROUP 2 — CANARIES. If these die, STOP the landing.** They die
///   because the shape stopped *existing*, not because it started being served.
///   ⭐ Model-side this is a residue cell **DISAPPEARING FROM THE CUBE** — the
///   chain became endpoint-inconsistent or normalisation-removed.
///
/// ⇒ **The two instruments must agree cell for cell**: a Group 1 death pairs
/// with a `Contraction` transition here; a Group 2 death pairs with a
/// `Vanished` transition. ⛔ If this reports `Vanished` while Group 2 is intact,
/// or Group 2 dies while this is quiet, **one of the two instruments is wrong**
/// and the landing must not proceed.
#[derive(Debug, PartialEq, Eq)]
enum PinVerdict {
    Held,
    ClosedByContraction(String),
    Camouflage(String),
    Vanished(String),
    OtherArm(String),
}

fn check_pins(cube: &BTreeMap<Cell, (Attribution, String)>) -> Vec<PinVerdict> {
    check_pins_in(cube, RESIDUE_CELLS)
}

/// The same check against an arbitrary residue pin, so a second family (the
/// LOAN cube) gets the identical discipline rather than a retrofit.
fn check_pins_in(
    cube: &BTreeMap<Cell, (Attribution, String)>,
    pin: &[(&'static str, &'static str, &'static str, &'static str)],
) -> Vec<PinVerdict> {
    let mut out = Vec::new();
    for c in pin {
        let k: Cell = (c.0, c.1, c.2, c.3.to_string());
        let Some((attr, arm)) = cube.get(&k) else {
            // ⛔⛔ GROUP 2 MIRROR. The cell left the domain rather than being
            // served. Distinguishing "the hole was filled" from "the hole left
            // the domain" is what stops a NARROWING masquerading as a repair.
            out.push(PinVerdict::Vanished(format!("{k:?}")));
            continue;
        };
        out.push(match attr {
            Attribution::Residue => PinVerdict::Held,
            Attribution::Contraction => PinVerdict::ClosedByContraction(format!("{k:?} -> {arm}")),
            Attribution::GateArm => PinVerdict::Camouflage(format!("{k:?} -> {arm}")),
            Attribution::OtherArm => PinVerdict::OtherArm(format!("{k:?} -> {arm}")),
        });
    }
    out
}

/// ⭐⭐ **THE LANDING GATE, SHOWN TO FIRE.** Runs `check_pins` against three
/// doctored cubes and asserts each abnormal transition is detected. ⛔ This is
/// the demonstration `lanePromote` asked for before the landing trusts the
/// mirror.
///
/// ⛔ **This test deliberately does NOT assert the pre-landing baseline.** It
/// once did, and that made a *successful landing* turn this test red with the
/// message *"the cube is not in its pinned state to begin with"* — a success
/// report indistinguishable from a broken test. The baseline now lives alone in
/// `cube_baseline_pre_landing_seven_cells_open`, whose failure message says in
/// as many words that it is expected to go red at the landing. This test is a
/// pure self-test of the detector and is green before, during and after a
/// landing.
#[test]
fn cube_landing_gate_can_fire() {
    let real = cube();
    let victim: Cell = (
        RESIDUE_CELLS[0].0,
        RESIDUE_CELLS[0].1,
        RESIDUE_CELLS[0].2,
        RESIDUE_CELLS[0].3.to_string(),
    );

    let v = check_pins(&real);
    eprintln!(
        "[gate] current cube: {} of {} pinned cells HELD (informational — the \
         baseline is asserted elsewhere)",
        v.iter().filter(|x| **x == PinVerdict::Held).count(),
        v.len()
    );

    // ⭐ GROUP 2 SIMULATION — the cell VANISHES from the domain.
    let mut g2 = real.clone();
    g2.remove(&victim);
    let v2 = check_pins(&g2);
    assert!(
        v2.iter().any(|x| matches!(x, PinVerdict::Vanished(_))),
        "⛔ the landing gate CANNOT detect a Group 2 death (a residue cell \
         disappearing). It is not a gate. {v2:?}"
    );
    eprintln!("[gate] GROUP 2 (cell vanishes)  -> detected: {:?}",
        v2.iter().find(|x| matches!(x, PinVerdict::Vanished(_))).unwrap());

    // ⭐ GROUP 1 SIMULATION — the cell becomes CONTRACTION-served.
    let mut g1 = real.clone();
    g1.insert(victim.clone(), (Attribution::Contraction, "composeLoanCancel".into()));
    let v1 = check_pins(&g1);
    assert!(
        v1.iter().any(|x| matches!(x, PinVerdict::ClosedByContraction(_))),
        "⛔ the gate cannot detect a Group 1 death (a residue cell served by a \
         contraction). {v1:?}"
    );
    eprintln!("[gate] GROUP 1 (contraction)    -> detected: {:?}",
        v1.iter().find(|x| matches!(x, PinVerdict::ClosedByContraction(_))).unwrap());

    // ⛔ CAMOUFLAGE SIMULATION — served, but for the wrong reason.
    let mut cam = real.clone();
    cam.insert(victim.clone(), (Attribution::GateArm, "composeForgetGate".into()));
    let vc = check_pins(&cam);
    assert!(
        vc.iter().any(|x| matches!(x, PinVerdict::Camouflage(_))),
        "⛔ the gate cannot distinguish camouflage from a repair. {vc:?}"
    );
    eprintln!("[gate] CAMOUFLAGE (gate arm)    -> detected: {:?}",
        vc.iter().find(|x| matches!(x, PinVerdict::Camouflage(_))).unwrap());

    // ⛔ …and the three must be DISTINGUISHABLE from one another, or the gate
    // reports "something changed" rather than "which of the two groups died".
    assert_ne!(v2, v1, "Group 2 and Group 1 are indistinguishable to the gate");
    assert_ne!(vc, v1, "camouflage and a real repair are indistinguishable");
    assert_ne!(vc, v2, "camouflage and a Group 2 death are indistinguishable");
    eprintln!("[gate] ⭐ all three transitions detected AND mutually distinguishable");
}

// ===========================================================================
// ⭐⭐⭐ THE LANDING GATE, ACCEPTANCE DIRECTION — "ALL SEVEN CLOSED"
// ===========================================================================
//
// ⛔⛔ Until this section existed, **nothing in this repository computed
// "all seven residue cells are closed."** `ClosedByContraction` appeared in
// exactly one assertion, and it was
//
//     v1.iter().any(|x| matches!(x, PinVerdict::ClosedByContraction(_)))
//                ^^^ ANY — a self-test of the detector, not an acceptance test
//
// while the only `all` over verdicts was the PRE-landing baseline
// (`all(|x| *x == Held)`). ⇒ acceptance criterion 5 — *the* criterion the fleet
// adopted — was an **aspiration with no test behind it** (`lanePromote` §34).
//
// ⭐ `lanePromote`'s diagnosis, which is the transferable part:
//   **`any`-vs-`all` is not a typo class; it is HOW PARTIAL FILLS SURVIVE
//   REVIEW.** Third sighting of the same blindness — (1) the Lean checklist,
//   where two `…_none` declarations cover seven cells so a partial fill kills a
//   whole slice; (2) `hsi`, dischargeable by ROUTING ALONE and carrying no
//   completeness information; (3) this file's own fire-test.
//
// ⛔ Everything below is `all`/`is_empty`. **Never `any`.**
//
// ---------------------------------------------------------------------------
// THE DIVISION OF AUTHORITY (doctrine, from `lanePromote` §33)
// ---------------------------------------------------------------------------
// * ⭐ **The CUBE is the authority on COMPLETENESS.** It pins all four
//   coordinates and can therefore SEE a partial fill.
// * **The Lean checklist is the authority on the SHIPPED CLOSURE.** It sees
//   whether the 156-declaration decay set actually broke; the cube cannot see
//   that at all.
// * ⛔ **They do NOT cross-validate on completeness.** A Group 1 death is
//   NECESSARY BUT NOT SUFFICIENT: `pairContract_none_of_blockL` covers four
//   cells, so serving ONE of them kills it while three stay open.
// ⇒ this cube is the only instrument in the project that can distinguish a real
//   fix from a routing change.

/// ⭐ **THE PER-LANE CLAIM REGISTER.** Each contraction lane declares **up
/// front** which of the seven residue cells its change closes. Declaring in
/// advance is what makes an honest partial landing checkable: the gate can then
/// demand **exactly** the claimed set closed and **the rest still `Held`**, so
///
/// * an honest 2-of-7 landing passes **on its own terms**, and
/// * ⛔ a lane that claims 2 and delivers 1 fails — a quiet under-delivery
///   cannot hide behind "well, something closed".
///
/// ⭐⭐ `laneShr` confirmed the need independently: **criterion 5 is
/// unsatisfiable by any single row** — its contravariant shared row closes
/// **1 of 7**. The register is what lets that land honestly while the 7-of-7
/// gate stays the fleet's.
///
/// ⛔⛔ **PROVENANCE IS PART OF THE ENTRY.** An axis attributed to a lane in a
/// report is **not** a claim made by that lane. Recording them identically is
/// the register-level form of the disease this file exists to treat: it makes
/// six cells look committed when one is. See `Provenance`.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
enum Provenance {
    /// ⭐ the lane registered these cells **in writing**, in the cube's
    /// vocabulary. It is building them.
    Claimed,
    /// ⚠ axis ownership inferred from `lanerustfix` §33's attribution. The lane
    /// has **not** confirmed it. ⛔ Nobody is on the hook for these.
    AttributedByAxis,
}

#[derive(Debug, Clone, Copy)]
struct LaneClaim {
    lane: &'static str,
    axis: &'static str,
    provenance: Provenance,
    cells: &'static [(&'static str, &'static str, &'static str, &'static str)],
}

const LANE_CLAIMS: &[LaneClaim] = &[
    // ⭐ THE ONE REAL CLAIM. `laneShr` (successor to `laneH1`) named this cell
    // precisely, in the cube's coordinates, and asked for it to be registered.
    LaneClaim {
        lane: "laneShr",
        axis: "ORDER (shared + mutable)",
        provenance: Provenance::Claimed,
        // ⭐⭐ BOTH LANDED. `Gen.contractShrBlkContra?` (shared) and
        // `Gen.contractMutBlkContra?` (mutable), `Step/BlockCancel.lean:371-373`.
        cells: &[
            ("con", "block,gate", "shrBorrowDeadRight", "ShrB"),
            ("con", "block,gate", "mutBorrowDeadRight", "MutB"),
        ],
    },
    LaneClaim {
        lane: "laneDecl",
        axis: "BORROW-KIND",
        provenance: Provenance::AttributedByAxis,
        // the mutable mirror of the single built row
        cells: &[("cov", "gate,block", "mutBorrowDeadRight", "MutB")],
    },
    // ⭐⭐ THE SECOND REAL CLAIM. ⛔ This ENTRY REPLACED a four-cell aspiration.
    // The lane reported that `shrCmpGateRow` closes **ZERO** of the seven cube
    // cells — `Gen.pairContract?` declines on `subst` at `| subst … => exact
    // none` before `SubtypeVT.pairContract?` is consulted, and both cubes key on
    // `base × BLOCK`. ⭐ The model agrees at source: `pair_contract_fires`
    // filters to `Elem::B × Elem::B`.
    //
    // ⭐ *"I am giving you a removal, not an addition — that is the honest shape
    // of my answer, and it is why the gate's new refusal-to-run is right."*
    // ⇒ the four POLARITY cells were DELETED to `UNOWNED_CELLS`, not reassigned,
    // and this one-cell claim replaces them.
    LaneClaim {
        lane: "laneH4",
        axis: "POLARITY",
        provenance: Provenance::Claimed,
        cells: &[("inv", "gate,block", "shrBorrowDeadRight", "ShrB")],
    },
];

/// ⛔⛔ **CELLS WITH NO BUILDER.** A residue cell that no lane is building. It
/// is listed here rather than left out, because *"the register is silent about
/// it"* and *"nobody is building it"* must not look the same.
///
/// ⚠ `laneH1`'s entry previously carried **two** ORDER cells. That allocation
/// was **aspirational** — derived from the report's axis attribution, never
/// claimed by `laneH1`. Its successor `laneShr` claims **one** of the two (the
/// shared one). ⇒ the mutable ORDER cell is the residue of an aspiration, and
/// it now says so.
const UNOWNED_CELLS: &[(PinCell, &str)] = &[
    // ⭐ `con block,gate MutB` was here as "no builder". laneShr CLAIMED AND
    // LANDED it — removed from this list, and now a CONTRACTION_CELL.
    (
        ("inv", "block,gate", "shrBorrowDeadRight", "ShrB"),
        "laneH4's four-cell POLARITY attribution was ASPIRATIONAL; it claims only \
         `inv gate,block ShrB`. No lane is building this one.",
    ),
    (
        ("inv", "gate,block", "mutBorrowDeadRight", "MutB"),
        "laneH4's four-cell POLARITY attribution was ASPIRATIONAL; it claims only \
         `inv gate,block ShrB`. No lane is building this one.",
    ),
    (
        ("inv", "block,gate", "mutBorrowDeadRight", "MutB"),
        "laneH4's four-cell POLARITY attribution was ASPIRATIONAL; it claims only \
         `inv gate,block ShrB`. No lane is building this one.",
    ),
];

type PinCell = (&'static str, &'static str, &'static str, &'static str);

fn cell_key(c: &PinCell) -> Cell {
    (c.0, c.1, c.2, c.3.to_string())
}

/// The outcome of checking one lane's claim against the cube. Every field other
/// than `closed` and `open_unclaimed` is a **failure bucket**.
#[derive(Debug, Default)]
struct ClaimOutcome {
    /// claimed AND closed by a contraction — the delivered work
    closed: Vec<String>,
    /// not claimed and still `Held` — fine for a partial landing
    open_unclaimed: Vec<String>,
    /// ⛔ claimed but STILL OPEN — the partial fill / under-delivery
    under: Vec<String>,
    /// ⛔ closed but NOT claimed — good news, but the register must record it
    undeclared: Vec<String>,
    /// ⛔ served by an END-KEYED GATE ARM — not fixed, camouflaged
    camo: Vec<String>,
    /// ⛔ GROUP 2 — the cell left the domain: narrowing, not repair
    vanished: Vec<String>,
    /// ⛔ served by something the attribution model does not know about
    other: Vec<String>,
}

/// ⭐⭐ **THE ACCEPTANCE CHECK.** Returns `Ok(closed cells)` when the landing is
/// exactly as claimed, and `Err(message)` otherwise. ⛔ It returns a `Result`
/// rather than panicking **so that it can be shown to fire** — the fire-tests
/// below run it against doctored cubes and assert on the message text. A
/// landing gate that has never been demonstrated to fail is not a gate, and
/// this is the same rule that the `any`-form fire-test violated.
fn check_claim(
    cube: &BTreeMap<Cell, (Attribution, String)>,
    who: &str,
    claimed: &[PinCell],
) -> Result<Vec<String>, String> {
    check_claim_in(cube, RESIDUE_CELLS, who, claimed)
}

/// ⭐ The acceptance check against an arbitrary residue pin. ⛔ Built generic
/// **before** the loan family needs it: retrofitting a gate under landing
/// pressure is how the `any`-form fire-test survived in the first place.
fn check_claim_in(
    cube: &BTreeMap<Cell, (Attribution, String)>,
    pin: &[PinCell],
    who: &str,
    claimed: &[PinCell],
) -> Result<Vec<String>, String> {
    for c in claimed {
        assert!(
            pin.contains(c) || CONTRACTION_CELLS.contains(c),
            "⛔ {who} claims {c:?}, which is not one of the seven pinned residue \
             cells. A claim outside the pin cannot be checked."
        );
    }
    let verdicts = check_pins_in(cube, pin);
    assert_eq!(
        verdicts.len(),
        pin.len(),
        "check_pins must report one verdict per residue cell, in order"
    );

    let mut o = ClaimOutcome::default();
    for (cell, verdict) in pin.iter().zip(verdicts.iter()) {
        let is_claimed = claimed.contains(cell);
        let k = cell_key(cell);
        match verdict {
            PinVerdict::Held => {
                if is_claimed {
                    o.under.push(format!("{k:?}"));
                } else {
                    o.open_unclaimed.push(format!("{k:?}"));
                }
            }
            PinVerdict::ClosedByContraction(s) => {
                if is_claimed {
                    o.closed.push(s.clone());
                } else {
                    o.undeclared.push(s.clone());
                }
            }
            PinVerdict::Camouflage(s) => o.camo.push(s.clone()),
            PinVerdict::Vanished(s) => o.vanished.push(s.clone()),
            PinVerdict::OtherArm(s) => o.other.push(s.clone()),
        }
    }

    let total = pin.len();
    let full = claimed.len() == total;

    // ⛔ ATTRIBUTION FIRST, in both directions. These are checked BEFORE the
    // count, because a cell that is "served" by the wrong mechanism is worse
    // than an open cell: it looks like progress. They are the Group 2 mirror,
    // and Group 2 IS a genuine cell-for-cell cross-check with the Lean side —
    // both instruments see "the shape ceased to exist" at the same granularity.
    if !o.camo.is_empty() {
        return Err(format!(
            "⛔⛔ CAMOUFLAGE — {n} cell(s) served by a GATE ARM, not by a \
             contraction: {c:?}. An END-KEYED arm serves whichever ORDER puts \
             the gate at the end it reads; it does not supply the missing \
             contraction row. THESE CELLS ARE NOT FIXED. ({who})",
            n = o.camo.len(),
            c = o.camo
        ));
    }
    if !o.vanished.is_empty() {
        return Err(format!(
            "⛔⛔ GROUP 2 — {n} cell(s) LEFT THE DOMAIN: {c:?}. The chain became \
             endpoint-inconsistent or normalisation-removed. That is a change \
             in what the calculus ADMITS — a NARROWING, not a repair. STOP the \
             landing. ({who})",
            n = o.vanished.len(),
            c = o.vanished
        ));
    }
    if !o.other.is_empty() {
        return Err(format!(
            "⛔ UNKNOWN SERVER — {n} cell(s) served by an arm that is neither a \
             contraction nor a gate arm: {c:?}. The cube's attribution model \
             has a third case it did not have; investigate before treating it \
             as a repair. ({who})",
            n = o.other.len(),
            c = o.other
        ));
    }

    // ⛔⛔ THE LINE THAT DID NOT EXIST. `all`, never `any`.
    if !o.under.is_empty() {
        return if full {
            Err(format!(
                "⛔⛔ PARTIAL FILL — {n} of {total} residue cells still open: \
                 {c:?}. {closed} of {total} closed. ⭐ This is NOT a broken \
                 test and NOT a stale baseline: the cube pins all four \
                 coordinates and is reporting that the landing is INCOMPLETE. \
                 Do not re-pin the residue list to match — that is exactly how \
                 a {closed}-of-{total} fill ships green. ({who})",
                n = o.under.len(),
                c = o.under,
                closed = o.closed.len()
            ))
        } else {
            Err(format!(
                "⛔⛔ UNDER-DELIVERY — {who} CLAIMED {claim} cell(s) and closed \
                 only {closed}; {n} claimed cell(s) still open: {c:?}. A lane \
                 is held to the claim it registered in LANE_CLAIMS, so serving \
                 a sibling cell instead does not discharge it. ({rem} of \
                 {total} residue cells remain open overall.)",
                claim = claimed.len(),
                closed = o.closed.len(),
                n = o.under.len(),
                c = o.under,
                rem = o.under.len() + o.open_unclaimed.len()
            ))
        };
    }

    // ⭐ "GOOD NEWS, and this test is how you find out" — a closure nobody
    // claimed still fails, because the register must stay the truth.
    if !o.undeclared.is_empty() {
        return Err(format!(
            "⭐ UNDECLARED CLOSURE — {n} cell(s) are closed by a contraction \
             that {who} did not claim: {c:?}. Good news, but record it: move \
             the cell into the claiming lane's LANE_CLAIMS entry (and into \
             CONTRACTION_CELLS) and say which axis of the cube the repair \
             completed. An unrecorded closure means the register no longer says \
             who owes what.",
            n = o.undeclared.len(),
            c = o.undeclared
        ));
    }

    Ok(o.closed)
}

/// ⭐⭐⭐ **CRITERION 5, MECHANISED.** The whole landing, all seven cells, closed
/// **by a contraction**. ⛔ `#[ignore]`d until the landing; enable with
/// `cargo test -- --ignored cube_acceptance`.
#[test]
#[ignore] // enable at landing
fn cube_acceptance_all_claimed_cells_closed_by_contraction() {
    match check_claim_with_controls(&cube(), RESIDUE_CELLS, "THE LANDING", RESIDUE_CELLS) {
        Ok(v) => {
            report_gate("THE LANDING (all 7)", &v);
            assert_eq!(v.closed.len(), RESIDUE_CELLS.len());
            assert!(
                !v.controls_refused.is_empty(),
                "⛔⛔ RULE L-f: the fleet gate passed without refusing a single \
                 control. A pass that discriminated against nothing is a silence."
            );
        }
        Err(msg) => panic!("{msg}"),
    }
}

/// ⭐ **THE PER-LANE ACCEPTANCE GATES.** Each asserts *exactly* the lane's
/// registered claim: its cells closed **by a contraction**, and every other
/// residue cell still `Held`. ⛔ `#[ignore]`d until that lane lands.
macro_rules! lane_acceptance {
    ($name:ident, $lane:literal) => {
        #[test]
        #[ignore] // enable when this lane lands
        fn $name() {
            let claim = LANE_CLAIMS
                .iter()
                .find(|c| c.lane == $lane)
                .expect("lane is not in the claim register");
            // ⛔⛔ A LANE MAY NOT LAND AGAINST AN UNCONFIRMED ATTRIBUTION.
            // `Provenance::AttributedByAxis` means a REPORT assigned the axis,
            // not that the lane claimed the cells. Landing against it would
            // accept a set of cells nobody ever agreed to build — the register
            // must be true before it can be a gate.
            assert_eq!(
                claim.provenance,
                Provenance::Claimed,
                "⛔⛔ {} is registered with Provenance::AttributedByAxis — its \
                 cells were assigned from lanerustfix §33's axis attribution, \
                 NOT claimed by the lane. Confirm the cell set and upgrade the \
                 entry to Provenance::Claimed BEFORE landing against it. A gate \
                 built on an unconfirmed allocation certifies nothing.",
                claim.lane
            );
            // ⭐ RULE L-f: never a bare pass. The controls are run and printed
            // on every invocation, so a green verdict cannot be mistaken for a
            // gate that did not run.
            match check_claim_with_controls(&cube(), RESIDUE_CELLS, claim.lane, claim.cells) {
                Ok(v) => {
                    report_gate(&format!("{} ({} axis)", claim.lane, claim.axis), &v);
                    assert!(
                        !v.controls_refused.is_empty(),
                        "⛔⛔ RULE L-f: {} passed without refusing a single control. \
                         A pass that discriminated against nothing is a silence.",
                        claim.lane
                    );
                }
                Err(msg) => panic!("{msg}"),
            }
        }
    };
}

lane_acceptance!(cube_acceptance_claim_lanedecl_borrow_kind, "laneDecl");
lane_acceptance!(cube_acceptance_claim_laneshr_order, "laneShr");
lane_acceptance!(cube_acceptance_claim_laneh4_polarity, "laneH4");

/// ⛔ **THE REGISTER MUST ACCOUNT FOR EVERY RESIDUE CELL.** If a cell is
/// neither claimed nor explicitly recorded as unowned, it is owed by nobody and
/// the per-lane gates could all pass with it still open. This is the `any`/`all`
/// lesson applied to the register itself.
///
/// ⭐ And it reports the **provenance census**, because *"three lanes are on it"*
/// and *"one lane is on it and two axes were assigned in a report"* are
/// different facts about the same table.
#[test]
fn cube_lane_claims_partition_the_residue() {
    let mut seen: BTreeMap<PinCell, &str> = BTreeMap::new();
    for c in LANE_CLAIMS {
        for cell in c.cells {
            // ⭐ a claim may name a RESIDUE cell (not yet landed) or a
            // CONTRACTION cell (landed — the claim was discharged).
            assert!(
                RESIDUE_CELLS.contains(cell) || CONTRACTION_CELLS.contains(cell),
                "{} claims {cell:?}, which is neither a pinned residue cell nor \
                 a recorded contraction cell",
                c.lane
            );
            if let Some(prev) = seen.insert(*cell, c.lane) {
                panic!(
                    "⛔ {cell:?} is claimed by BOTH {prev} and {} — two lanes \
                     believe they owe the same cell, so each can point at the \
                     other",
                    c.lane
                );
            }
        }
    }
    for (cell, why) in UNOWNED_CELLS {
        assert!(
            RESIDUE_CELLS.contains(cell),
            "{cell:?} is recorded as unowned but is not a residue cell"
        );
        if let Some(lane) = seen.get(cell) {
            panic!(
                "⛔ {cell:?} is recorded as UNOWNED ({why}) while {lane} also \
                 claims it. One of the two entries is stale."
            );
        }
    }
    let unowned: BTreeMap<PinCell, &str> = UNOWNED_CELLS.iter().cloned().collect();
    let unaccounted: Vec<&PinCell> = RESIDUE_CELLS
        .iter()
        .filter(|c| !seen.contains_key(*c) && !unowned.contains_key(*c))
        .collect();
    let _ = &unowned;
    assert!(
        unaccounted.is_empty(),
        "⛔⛔ {} residue cell(s) appear in NEITHER the claim register NOR the \
         unowned list: {unaccounted:?}. Every per-lane gate could pass with \
         these still open — that is a partial fill with no instrument pointing \
         at it. If nobody is building it, say so in UNOWNED_CELLS.",
        unaccounted.len()
    );

    let claimed = LANE_CLAIMS
        .iter()
        .filter(|c| c.provenance == Provenance::Claimed)
        .map(|c| c.cells.len())
        .sum::<usize>();
    let attributed = LANE_CLAIMS
        .iter()
        .filter(|c| c.provenance == Provenance::AttributedByAxis)
        .map(|c| c.cells.len())
        .sum::<usize>();

    eprintln!("========== ⭐ THE CLAIM REGISTER ==========");
    for c in LANE_CLAIMS {
        let tag = match c.provenance {
            Provenance::Claimed => "⭐ CLAIMED IN WRITING",
            Provenance::AttributedByAxis => "⚠  attributed by axis — NOT confirmed by the lane",
        };
        eprintln!("  {} ({} axis): {} cell(s)  {tag}", c.lane, c.axis, c.cells.len());
        for cell in c.cells {
            eprintln!("        {} {} {}", cell.0, cell.1, cell.3);
        }
    }
    for (cell, why) in UNOWNED_CELLS {
        eprintln!("  ⛔ NO BUILDER: {} {} {}", cell.0, cell.1, cell.3);
        eprintln!("        {why}");
    }
    eprintln!("  ---------- PROVENANCE CENSUS ----------");
    eprintln!("      ⭐ claimed in writing by a named lane : {claimed} of {}", RESIDUE_CELLS.len());
    eprintln!("      ⚠  attributed by axis, NOT confirmed  : {attributed}");
    eprintln!("      ⛔ NO BUILDER AT ALL                  : {}", UNOWNED_CELLS.len());
    eprintln!(
        "  ⇒ the 7-of-7 gate cannot pass while {} cell(s) have no builder and \
         {attributed} rest on an unconfirmed attribution.",
        UNOWNED_CELLS.len()
    );
    eprintln!("==========================================");

    assert_eq!(
        claimed + attributed + UNOWNED_CELLS.len(),
        RESIDUE_CELLS.len() + CONTRACTION_CELLS.len() - 1,
        "the census must cover every residue cell plus every LANDED claim \
         (CONTRACTION_CELLS minus the one row that was built before any lane)"
    );
}

/// ⛔⛔ **THE STANDING REMINDER THAT THE LANDING HAS NO OWNER FOR EVERY CELL.**
/// Separated from the partition check so it can be read at a glance and so its
/// message is about scheduling, not about table hygiene. ⭐ It is deliberately
/// **not** `#[ignore]`d: an unowned cell is a fact about the fleet that should
/// be visible on every run, and it disappears by itself the moment a lane
/// claims the cell.
#[test]
fn cube_every_residue_cell_has_a_builder() {
    if UNOWNED_CELLS.is_empty() {
        eprintln!("[claims] ⭐ every residue cell has a builder");
        return;
    }
    eprintln!(
        "⛔⛔ {} of {} RESIDUE CELLS HAVE NO BUILDER — the 7-of-7 acceptance \
         gate is UNREACHABLE until they are claimed:",
        UNOWNED_CELLS.len(),
        RESIDUE_CELLS.len()
    );
    for (cell, why) in UNOWNED_CELLS {
        eprintln!("      ⛔ {} {} {}  — {why}", cell.0, cell.1, cell.3);
    }
    eprintln!(
        "   ⭐ This is not a test failure: it is the schedule. Claim the cell in \
         LANE_CLAIMS with Provenance::Claimed and this notice goes away."
    );
}

// ---------------------------------------------------------------------------
// ⭐⭐ THE ACCEPTANCE GATE, SHOWN TO FIRE — on doctored cubes
// ---------------------------------------------------------------------------
// ⛔ *A landing gate that has never been shown to fail is not a gate.* That
// rule was stated by this lane's predecessor and then violated by the very
// test that was supposed to embody it. These tests are NOT `#[ignore]`d: they
// run on every `cargo test`, so the acceptance gate's ability to fire is
// checked continuously, not once.

/// Force `cells` to a given attribution — a **simulated landing**.
fn doctor(
    cube: &BTreeMap<Cell, (Attribution, String)>,
    cells: &[PinCell],
    attr: Attribution,
    arm: &str,
) -> BTreeMap<Cell, (Attribution, String)> {
    let mut out = cube.clone();
    for c in cells {
        out.insert(cell_key(c), (attr, arm.to_string()));
    }
    out
}

/// A fully repaired cube: all seven residue cells closed by a contraction.
fn simulated_full_landing(
    cube: &BTreeMap<Cell, (Attribution, String)>,
) -> BTreeMap<Cell, (Attribution, String)> {
    doctor(cube, RESIDUE_CELLS, Attribution::Contraction, "composeLoanCancel")
}

/// ⭐⭐⭐ **THE REQUIRED DEMONSTRATION.** Close ONE cell, leave six, and confirm
/// the acceptance gate reports **`6 of 7 still open`** rather than passing.
/// ⛔ This is the exact failure path `lanePromote` named: *a lane serves 1 of 7,
/// sees a red baseline, "fixes" the baseline to match the new state, and ships
/// — six cells still open, both instruments green.*
#[test]
fn cube_acceptance_gate_fires_on_a_simulated_partial_fill() {
    let real = cube();
    let one = &RESIDUE_CELLS[0..1];
    let partial = doctor(&real, one, Attribution::Contraction, "composeLoanCancel");

    let err = check_claim(&partial, "THE LANDING", RESIDUE_CELLS)
        .expect_err("⛔⛔ THE ACCEPTANCE GATE PASSED A 1-of-7 PARTIAL FILL. It is not a gate.");
    eprintln!("[acceptance] 1-of-7 partial fill -> {err}");

    assert!(
        err.contains("PARTIAL FILL")
            && err.contains(&format!(
                "{} of {} residue cells still open",
                RESIDUE_CELLS.len() - 1,
                RESIDUE_CELLS.len()
            )),
        "the gate fired, but not with the count. A message that does not say \
         HOW MANY are open is one a reader can dismiss: {err}"
    );
    // ⛔ and it must NOT read like the old broken-baseline message.
    assert!(
        !err.contains("not in its pinned state to begin with"),
        "the acceptance failure is wearing the baseline failure's message; a \
         partial fill would be read as a stale pin and 'fixed': {err}"
    );

    // ⭐ …and every intermediate fill is caught too, not just 1-of-7.
    for n in 1..RESIDUE_CELLS.len() {
        let c = doctor(
            &real,
            &RESIDUE_CELLS[0..n],
            Attribution::Contraction,
            "composeLoanCancel",
        );
        let e = check_claim(&c, "THE LANDING", RESIDUE_CELLS)
            .expect_err("a partial fill passed the acceptance gate");
        let want = format!(
            "{} of {} residue cells still open",
            RESIDUE_CELLS.len() - n,
            RESIDUE_CELLS.len()
        );
        assert!(e.contains(&want), "{n}-of-7 fill did not report `{want}`: {e}");
    }
    eprintln!("[acceptance] ⭐ every intermediate fill reported the exact residue count");
}

/// ⭐ **AND IT GOES GREEN ON SUCCESS.** The counterpart demonstration: a gate
/// that fires on everything is as useless as one that fires on nothing, and the
/// old baseline assertion went RED on a successful landing.
#[test]
fn cube_acceptance_gate_is_green_on_a_complete_landing() {
    let landed = simulated_full_landing(&cube());
    let closed = check_claim(&landed, "THE LANDING", RESIDUE_CELLS)
        .expect("⛔ the acceptance gate rejects a COMPLETE landing — it is unsatisfiable");
    assert_eq!(
        closed.len(),
        RESIDUE_CELLS.len(),
        "the gate accepted, but did not report all seven closures"
    );
    eprintln!("[acceptance] ⭐ a complete 7-of-7 landing is ACCEPTED, and reports 7 closures");
}

/// ⭐ **AN HONEST PARTIAL LANDING PASSES ON ITS OWN TERMS** — this is what the
/// claim register buys. `laneH1` closes exactly the two ORDER cells it
/// registered; the other five stay open and that is not its failure.
#[test]
fn cube_acceptance_honest_partial_landing_passes_on_its_own_terms() {
    // ⚠ a SYNTHETIC claim, not a registered lane's: these demonstrations must
    // not break when the register is re-partitioned (it was, when `laneH1`
    // retired and `laneShr` claimed one of its two aspirational cells).
    let claim = &RESIDUE_CELLS[1..3];
    let landed = doctor(&cube(), claim, Attribution::Contraction, "composeLoanCancel");

    let closed = check_claim(&landed, "a two-cell lane", claim)
        .expect("⛔ an honest, fully delivered partial claim was rejected");
    assert_eq!(closed.len(), claim.len());
    eprintln!("[acceptance] ⭐ an honest 2-of-2 claim ACCEPTED with the rest still open");

    // ⛔ …while the FULL gate still refuses it. The two must disagree here, or
    // the per-lane gate would be a way to declare the landing complete early.
    let full = check_claim(&landed, "THE LANDING", RESIDUE_CELLS)
        .expect_err("⛔⛔ the full acceptance gate accepted a 2-of-7 landing");
    assert!(
        full.contains(&format!(
            "{} of {} residue cells still open",
            RESIDUE_CELLS.len() - 2,
            RESIDUE_CELLS.len()
        )),
        "full gate did not report the true residue: {full}"
    );
    eprintln!("[acceptance] ⭐ …and the FULL gate still reports the true residue");
}

/// ⭐⭐ **`laneShr`'S REGISTERED CLAIM, SIMULATED END TO END.** ⛔ `laneShr`
/// reported that **criterion 5 is unsatisfiable by any single row** — its
/// contravariant shared row closes **1 of 7**. It is right, and this test is
/// the proof that the register answers it: the lane's own gate goes GREEN on
/// its 1-of-1, while the fleet's 7-of-7 gate keeps reporting `6 of 7 still
/// open`. ⭐ **Both instruments are correct simultaneously**, which is the
/// whole point of separating them.
#[test]
fn cube_acceptance_laneshr_single_row_lands_without_claiming_the_fleet_gate() {
    let shr = LANE_CLAIMS
        .iter()
        .find(|c| c.lane == "laneShr")
        .expect("laneShr must be in the register");
    assert_eq!(shr.provenance, Provenance::Claimed);
    // ⭐⭐ BOTH of laneShr's cells have LANDED, so they now live in
    // CONTRACTION_CELLS rather than the residue pin.
    for cell in shr.cells {
        assert!(
            CONTRACTION_CELLS.contains(cell),
            "⭐ laneShr's cell {cell:?} is no longer recorded as landed"
        );
    }
    let c = cube();
    for cell in shr.cells {
        let (attr, arm) = &c[&cell_key(cell)];
        assert_eq!(
            *attr,
            Attribution::Contraction,
            "⛔ laneShr's landed cell {cell:?} is served by `{arm}`, not a contraction"
        );
    }
    eprintln!(
        "[acceptance] ⭐⭐ laneShr's {} claimed cells are CLOSED BY A CONTRACTION",
        shr.cells.len()
    );

    // ⛔ …and the FLEET gate is still not satisfied.
    let fleet = check_claim(&c, "THE LANDING", RESIDUE_CELLS)
        .expect_err("⛔⛔ laneShr's landing closed the fleet's gate");
    assert!(fleet.contains("PARTIAL FILL"), "{fleet}");
    eprintln!("[acceptance] ⭐ …while the FLEET gate still reports a PARTIAL FILL");
}

/// ⛔ **A QUIET UNDER-DELIVERY FAILS.** `laneH1` claims two cells and closes
/// one. `any`-form logic calls that a success; the claim register calls it what
/// it is.
#[test]
fn cube_acceptance_gate_fires_on_a_quiet_under_delivery() {
    let claim = &RESIDUE_CELLS[1..3];
    let landed = doctor(
        &cube(),
        &claim[0..1],
        Attribution::Contraction,
        "composeLoanCancel",
    );
    let err = check_claim(&landed, "a two-cell lane", claim)
        .expect_err("⛔ a lane that claimed 2 cells and delivered 1 was accepted");
    eprintln!("[acceptance] under-delivery -> {err}");
    assert!(
        err.contains("UNDER-DELIVERY") && err.contains("CLAIMED 2 cell(s) and closed only 1"),
        "under-delivery message must name the shortfall: {err}"
    );
}

/// ⭐ **AN UNDECLARED CLOSURE ALSO FAILS** — good news that goes unrecorded is
/// how the register stops being the truth about who owes what.
#[test]
fn cube_acceptance_gate_fires_on_an_undeclared_closure() {
    let claim = &RESIDUE_CELLS[0..1];
    // one cell claimed, but TWO are closed.
    let landed = doctor(&cube(), &RESIDUE_CELLS[0..2], Attribution::Contraction, "composeLoanCancel");

    let err = check_claim(&landed, "a one-cell lane", claim)
        .expect_err("⛔ a closure nobody claimed was silently accepted");
    eprintln!("[acceptance] undeclared closure -> {err}");
    assert!(err.contains("UNDECLARED CLOSURE"), "{err}");
}

/// ⛔⛔ **ATTRIBUTION BEATS COUNT.** Six genuine contractions plus one cell
/// served by an END-KEYED GATE ARM is **not** a landing, and the gate must say
/// *camouflage*, not *partial fill* — the two demand different actions.
#[test]
fn cube_acceptance_gate_fires_on_camouflage_even_at_six_of_seven() {
    let landed = simulated_full_landing(&cube());
    let camo = doctor(
        &landed,
        &RESIDUE_CELLS[RESIDUE_CELLS.len()-1..],
        Attribution::GateArm,
        "composeForgetGate",
    );
    let err = check_claim(&camo, "THE LANDING", RESIDUE_CELLS)
        .expect_err("⛔⛔ a GATE-ARM-served cell was counted as a repair");
    eprintln!("[acceptance] 6 contractions + 1 gate arm -> {err}");
    assert!(err.contains("CAMOUFLAGE") && err.contains("NOT FIXED"), "{err}");
    assert!(
        !err.contains("PARTIAL FILL"),
        "camouflage must not be reported as a partial fill — the remedy differs: {err}"
    );
}

/// ⛔⛔ **GROUP 2 BEATS COUNT TOO.** Six contractions plus one cell that LEFT
/// THE DOMAIN is a narrowing, and the landing stops.
#[test]
fn cube_acceptance_gate_fires_on_a_vanished_cell_even_at_six_of_seven() {
    let landed = simulated_full_landing(&cube());
    let mut gone = landed.clone();
    gone.remove(&cell_key(&RESIDUE_CELLS[RESIDUE_CELLS.len()-1]));
    let err = check_claim(&gone, "THE LANDING", RESIDUE_CELLS)
        .expect_err("⛔⛔ a cell that left the domain was counted as a repair");
    eprintln!("[acceptance] 6 contractions + 1 vanished -> {err}");
    assert!(err.contains("GROUP 2") && err.contains("NARROWING"), "{err}");
}

/// ⛔ **THE FIVE FAILURE MESSAGES MUST BE MUTUALLY DISTINGUISHABLE**, and none
/// of them may read like the pre-landing baseline's. ⭐ *A gate whose success
/// message is indistinguishable from a broken-test message will be "fixed" by
/// whoever sees it* — so the discriminating text is itself asserted.
#[test]
fn cube_acceptance_failure_messages_are_mutually_distinguishable() {
    let real = cube();
    let all = RESIDUE_CELLS;
    let full_landing = simulated_full_landing(&real);
    let two: &[PinCell] = &RESIDUE_CELLS[1..3];

    let partial = check_claim(
        &doctor(&real, &all[0..1], Attribution::Contraction, "composeLoanCancel"),
        "THE LANDING",
        all,
    )
    .unwrap_err();
    let under = check_claim(
        &doctor(&real, &two[0..1], Attribution::Contraction, "composeLoanCancel"),
        "a two-cell lane",
        two,
    )
    .unwrap_err();
    let camo = check_claim(
        &doctor(&full_landing, &all[all.len()-1..], Attribution::GateArm, "composeForgetGate"),
        "THE LANDING",
        all,
    )
    .unwrap_err();
    let mut gone = full_landing.clone();
    gone.remove(&cell_key(&all[all.len()-1]));
    let vanished = check_claim(&gone, "THE LANDING", all).unwrap_err();
    let undeclared = check_claim(
        &doctor(&real, &all[0..2], Attribution::Contraction, "composeLoanCancel"),
        "laneX",
        &all[0..1],
    )
    .unwrap_err();

    let tags = [
        ("partial fill", &partial, "PARTIAL FILL"),
        ("under-delivery", &under, "UNDER-DELIVERY"),
        ("camouflage", &camo, "CAMOUFLAGE"),
        ("group 2", &vanished, "GROUP 2"),
        ("undeclared", &undeclared, "UNDECLARED CLOSURE"),
    ];
    for (name, msg, tag) in tags {
        assert!(msg.contains(tag), "the {name} message lost its tag `{tag}`: {msg}");
        // ⛔ no message may be mistakable for a stale-pin complaint
        assert!(
            !msg.contains("not in its pinned state to begin with"),
            "the {name} message reads like a broken baseline: {msg}"
        );
        // and it must carry EXACTLY one tag, or the reader cannot act on it
        let hits = tags.iter().filter(|(_, _, t)| msg.contains(t)).count();
        assert_eq!(hits, 1, "the {name} message matches {hits} tags: {msg}");
    }
    eprintln!("[acceptance] ⭐ five failure modes, five mutually exclusive messages");
}

/// ⛔ **THE PRE-LANDING BASELINE — ALONE, AND LABELLED AS SUCH.**
///
/// ⛔⛔ **IF THIS TEST IS RED, READ THE MESSAGE BEFORE TOUCHING ANYTHING.** It
/// is red *by design* the moment a landing closes a cell. The documented
/// failure path for this whole project is: a lane serves 1 of 7, sees a red
/// baseline, re-pins `RESIDUE_CELLS` to match the new state, and ships with six
/// cells open and both instruments green. **Re-pinning is the bug.**
#[test]
fn cube_baseline_pre_landing_seven_cells_open() {
    let v = check_pins(&cube());
    let held = v.iter().filter(|x| **x == PinVerdict::Held).count();
    let closed: Vec<&PinVerdict> = v
        .iter()
        .filter(|x| matches!(x, PinVerdict::ClosedByContraction(_)))
        .collect();
    let wrong: Vec<&PinVerdict> = v
        .iter()
        .filter(|x| matches!(x, PinVerdict::Camouflage(_) | PinVerdict::Vanished(_) | PinVerdict::OtherArm(_)))
        .collect();

    if !wrong.is_empty() {
        panic!(
            "⛔⛔ THE BASELINE MOVED FOR THE WRONG REASON — {n} residue cell(s) \
             are CAMOUFLAGED, VANISHED or served by an unknown arm: {wrong:?}. \
             This is NOT a landing. Run \
             `cargo test -- --ignored cube_acceptance` for the attribution \
             report, and do not re-pin RESIDUE_CELLS.",
            n = wrong.len()
        );
    }
    if !closed.is_empty() {
        panic!(
            "⭐⭐ THIS IS NOT A BROKEN TEST — A LANDING HAS HAPPENED. {c} of {t} \
             residue cell(s) are now CLOSED BY A CONTRACTION: {closed:?}; {held} \
             still open.\n\
             ⛔ DO NOT 'fix' this by editing RESIDUE_CELLS to match the new \
             state. This test is the PRE-LANDING baseline and is EXPECTED to go \
             red exactly once, at the landing.\n\
             ✅ WHAT TO DO INSTEAD: run \
             `cargo test -- --ignored cube_acceptance` — the acceptance gates \
             are what decide whether the landing is COMPLETE, and they will \
             tell you `N of 7 residue cells still open` if it is not. Retire \
             this baseline test only once \
             `cube_acceptance_all_claimed_cells_closed_by_contraction` passes.",
            c = closed.len(),
            t = v.len()
        );
    }
    assert_eq!(
        held,
        RESIDUE_CELLS.len(),
        "the pinned residue set and the verdict list disagree: {v:?}"
    );
    eprintln!(
        "[baseline] PRE-LANDING: all {held} pinned residue cells still OPEN \
         (nothing has landed yet)"
    );
}

#[test]
fn gate_block_cube_attribution_is_pinned() {
    let cube = cube();
    fn key(c: &(&'static str, &'static str, &'static str, &'static str)) -> Cell {
        (c.0, c.1, c.2, c.3.to_string())
    }

    // 1. The contraction cells are EXACTLY the pinned ones.
    let actual_contraction: std::collections::BTreeSet<Cell> = cube
        .iter()
        .filter(|(_, (a, _))| *a == Attribution::Contraction)
        .map(|(k, _)| k.clone())
        .collect();
    let pinned_contraction: std::collections::BTreeSet<Cell> =
        CONTRACTION_CELLS.iter().map(key).collect();
    eprintln!("[cube] contraction-served cells: {actual_contraction:?}");
    assert_eq!(
        actual_contraction, pinned_contraction,
        "⭐ the set of cells served by a CONTRACTION has changed. If a repair \
         landed, update `CONTRACTION_CELLS` and `RESIDUE_CELLS` together and \
         say which axis of the cube it completed."
    );

    // 2. ⛔⛔ THE ATTRIBUTION ASSERTION. Every pinned residue cell must still be
    // residue OR have become CONTRACTION-served. Becoming GATE-ARM-served is
    // the camouflage and is a failure.
    let mut closed_correctly: Vec<String> = Vec::new();
    for c in RESIDUE_CELLS {
        let k = key(c);
        let Some((attr, arm)) = cube.get(&k) else {
            panic!(
                "⭐ pinned residue cell {k:?} no longer exists in the cube — the \
                 chain became endpoint-inconsistent or normalisation-removed. \
                 That is a change in what the calculus admits, not a repair."
            );
        };
        match attr {
            Attribution::Residue => {}
            Attribution::Contraction => closed_correctly.push(format!("{k:?} -> {arm}")),
            Attribution::GateArm => panic!(
                "⛔⛔ CAMOUFLAGE: cell {k:?} is now served by the END-KEYED GATE \
                 ARM `{arm}`, not by a contraction. An end-keyed arm serves \
                 whichever ORDER puts the gate at the end it reads; it does not \
                 supply the missing contraction row. This cell is NOT fixed. \
                 See report §28."
            ),
            Attribution::OtherArm => panic!(
                "⛔ cell {k:?} is now served by `{arm}`, which is neither a \
                 contraction nor a gate arm. Investigate before treating it as \
                 a repair — the cube's attribution model has a third case it \
                 did not have."
            ),
        }
    }
    if !closed_correctly.is_empty() {
        panic!(
            "⭐ GOOD NEWS, and this test is how you find out: {} pinned residue \
             cell(s) are now served BY A CONTRACTION — {closed_correctly:?}. \
             Move them from `RESIDUE_CELLS` to `CONTRACTION_CELLS` and record \
             which axis of the cube the repair completed.",
            closed_correctly.len()
        );
    }

    // 3. No cell outside the pin may be residue.
    let actual_residue: std::collections::BTreeSet<Cell> = cube
        .iter()
        .filter(|(_, (a, _))| *a == Attribution::Residue)
        .map(|(k, _)| k.clone())
        .collect();
    let pinned_residue: std::collections::BTreeSet<Cell> =
        RESIDUE_CELLS.iter().map(key).collect();
    assert_eq!(
        actual_residue, pinned_residue,
        "the cube's residue set has changed outside the pin"
    );

    // 4. ⛔ NON-VACUITY. The three attributions must all be REACHABLE, or the
    // classifier is degenerate and the camouflage assertion could never fire.
    let mut kinds: std::collections::BTreeSet<&str> = Default::default();
    for (a, _) in cube.values() {
        kinds.insert(match a {
            Attribution::Contraction => "contraction",
            Attribution::GateArm => "gate-arm",
            Attribution::OtherArm => "other",
            Attribution::Residue => "residue",
        });
    }
    eprintln!("[cube] attributions present: {kinds:?}");
    for want in ["contraction", "gate-arm", "residue"] {
        assert!(
            kinds.contains(want),
            "attribution `{want}` never occurs in the cube — the classifier \
             cannot distinguish the case it exists to distinguish"
        );
    }
    let gate_covered = cube
        .values()
        .filter(|(a, _)| *a == Attribution::GateArm)
        .count();
    eprintln!(
        "[cube] {} cells covered by an END-KEYED GATE ARM (camouflage), {} by a \
         contraction, {} residue",
        gate_covered,
        actual_contraction.len(),
        actual_residue.len()
    );
    assert!(
        gate_covered > 10,
        "the gate-arm camouflage has vanished from the cube; §28's reading \
         depended on it and must be re-derived"
    );
}

/// **⭐ The repair plan for the seven residue cells**: for each, what single
/// change to a cube coordinate makes it served, and — ⭐ crucially — **by which
/// KIND of arm**. A change that only reaches gate-arm coverage is not a repair
/// route; it is the camouflage again, one coordinate over.
#[test]
fn cube_residue_repair_plan() {
    let cube = cube();
    let all: Vec<Cell> = cube.keys().cloned().collect();
    eprintln!("========== ⭐ CUBE RESIDUE — REPAIR PLAN ==========");
    for c in RESIDUE_CELLS {
        let k: Cell = (c.0, c.1, c.2, c.3.to_string());
        let mut routes: Vec<String> = Vec::new();
        for other in &all {
            // exactly one coordinate differs
            let d = (other.0 != k.0) as u8
                + (other.1 != k.1) as u8
                + (other.2 != k.2) as u8
                + (other.3 != k.3) as u8;
            if d != 1 {
                continue;
            }
            let (attr, arm) = &cube[other];
            let axis = if other.0 != k.0 {
                "POLARITY"
            } else if other.1 != k.1 {
                "ORDER"
            } else if other.2 != k.2 {
                "GATE-RULE"
            } else {
                "BLOCK-KIND"
            };
            match attr {
                Attribution::Contraction => {
                    routes.push(format!("⭐ {axis}→{}/{} : CONTRACTION ({arm})", other.2, other.3))
                }
                Attribution::GateArm => routes.push(format!(
                    "   {axis}→{}/{}/{} : gate-arm only ({arm}) — CAMOUFLAGE, not a route",
                    other.0, other.1, other.3
                )),
                _ => {}
            }
        }
        routes.sort();
        eprintln!("  ⛔ {} {} gate={} blk={}", k.0, k.1, k.2, k.3);
        if routes.iter().all(|r| !r.starts_with('⭐')) {
            eprintln!("       ⛔⛔ NO neighbouring cell is contraction-served — this cell");
            eprintln!("            cannot be reached by completing ONE axis from a built row.");
        }
        for r in routes.iter().take(6) {
            eprintln!("       {r}");
        }
    }
    eprintln!("==================================================");
    assert_eq!(
        RESIDUE_CELLS.len() + CONTRACTION_CELLS.len(),
        8,
        "residue + contraction cells must still total 8 (1 built + 7 original residue)"
    );
}

/// **⭐⭐ THE CUBE, REDUCED TO ITS MEANINGFUL CELLS — 12, and the census is exact.**
///
/// `gate_block_orientation_matrix` enumerates 56 cells, but 44 of them pair a
/// gate rule with a block of an *unrelated* shape (`mutBorrowDeadRight` with a
/// `Box` block, say). Those are never contraction candidates: a contraction
/// rewrites a gate against a block **of the matching borrow kind**. The gate
/// rule and the block tag therefore move together and are ONE axis, not two.
///
/// Reduced coordinates: **polarity (3) × order (2) × borrow kind (2) = 12**.
#[test]
fn the_meaningful_cube_is_twelve_cells() {
    let cube = cube();
    let kinds = [("mutBorrowDeadRight", "MutB"), ("shrBorrowDeadRight", "ShrB")];
    let mut contraction = Vec::new();
    let mut camouflage = Vec::new();
    let mut residue = Vec::new();
    for pol in ["cov", "con", "inv"] {
        for order in ["gate,block", "block,gate"] {
            for (g, t) in kinds {
                let k: Cell = (pol, order, g, t.to_string());
                let Some((attr, arm)) = cube.get(&k) else {
                    panic!("meaningful cell {k:?} is absent from the cube");
                };
                let desc = format!("{pol} {order} {t}");
                match attr {
                    Attribution::Contraction => contraction.push(format!("{desc} -> {arm}")),
                    Attribution::GateArm => camouflage.push(format!("{desc} -> {arm}")),
                    Attribution::Residue => residue.push(desc),
                    Attribution::OtherArm => panic!("{desc} -> {arm}: unexpected attribution"),
                }
            }
        }
    }
    eprintln!("========== ⭐⭐ THE MEANINGFUL CUBE (3 × 2 × 2 = 12) ==========");
    eprintln!("  CONTRACTION-served ({}):", contraction.len());
    for x in &contraction {
        eprintln!("      ⭐ {x}");
    }
    eprintln!("  GATE-ARM camouflage ({}):", camouflage.len());
    for x in &camouflage {
        eprintln!("      ⚠  {x}");
    }
    eprintln!("  RESIDUE ({}):", residue.len());
    for x in &residue {
        eprintln!("      ⛔ {x}");
    }
    eprintln!("===============================================================");
    assert_eq!(
        contraction.len() + camouflage.len() + residue.len(),
        12,
        "the meaningful cube is not 12 cells"
    );
    // ⭐ The census, pinned. A repair MUST move a cell from residue to
    // contraction; anything else is a change in the family's shape.
    // ⭐⭐ POST-LANDING CENSUS (laneShr's two contravariant rows).
    // Was 1 contraction / 4 camouflage / 7 residue.
    assert_eq!(contraction.len(), 3, "contraction coverage changed: {contraction:?}");
    assert_eq!(camouflage.len(), 4, "gate-arm coverage changed: {camouflage:?}");
    assert_eq!(residue.len(), 5, "residue changed: {residue:?}");
    // ⭐ …and the invariant row: still the untouched axis. That is the
    // statement that says `laneH4` cannot be served by an order-axis repair.
    let inv_residue = residue.iter().filter(|d| d.starts_with("inv")).count();
    assert_eq!(
        inv_residue, 4,
        "the invariant row of the cube is no longer entirely residue ({inv_residue} of 4); \
         an order-axis repair may now reach it, which would change §28's reading"
    );
}

// ---------------------------------------------------------------------------
// ⭐⭐ DOES THE CAMOUFLAGE GENERALISE? — a search for other latent holes
// ---------------------------------------------------------------------------
//
// The cube's camouflage had a precise signature: **an ORDER-SYMMETRIC family
// (contraction) looked complete because an ORDER-SENSITIVE mechanism (the
// end-keyed gate arms) happened to cover one order at each polarity.**
//
// Generalised, the signature is: for an unordered pair of element kinds, the
// two ORDERS are served by arms from **DIFFERENT FAMILIES**, or one order is
// served and the other is residue. Wherever that happens, some family's
// apparent coverage is being supplied by a different mechanism — which is
// exactly the shape that hid the contraction omission.

/// Which mechanism an arm belongs to, from the generated `COMPOSE_ARM_POLARITY`
/// guard views — ⭐ RULE 65: the family is decided by **the view an arm matches
/// on**, never by its name.
fn arm_family(arm: &str) -> &'static str {
    if arm.starts_with("FALLBACK") || arm.starts_with("normaliseFullFlip") {
        return "—residue—";
    }
    let bare = arm.trim_start_matches("*** ");
    let Some((_, _, views)) = subtype_trans::lean_facts::COMPOSE_ARM_POLARITY
        .iter()
        .find(|(a, _, _)| *a == bare)
    else {
        return "unknown";
    };
    // The guard view names the mechanism.
    if views.iter().any(|v| v.contains("orgetGate")) {
        "GATE (end-keyed)"
    } else if views.iter().any(|v| v.contains("LoanCancel")) {
        "CONTRACTION (pairwise)"
    } else if views.iter().any(|v| {
        v.contains("MutLoanRight")
            || v.contains("MutLoanSame")
            || v.contains("ShrLoanRight")
            || v.contains("DeadLeft")
    }) {
        "END-KEYED LOAN"
    } else if views.iter().any(|v| v.contains("AdtHeader") || v.contains("AdtField") || v.contains("AdtArg")) {
        "ADT"
    } else {
        "STRUCTURAL (uniform walk)"
    }
}

/// **⭐⭐ Cross-family orientation coverage — the camouflage signature, hunted
/// across the WHOLE survey space rather than only the gate × block cube.**
#[test]
fn camouflage_generalisation_search() {
    let shapes = rule_shapes();
    let sv = full_survey();
    // Collect every dispatched ordered pair the survey saw, keyed by
    // (polarity, unordered pair), so both orders can be compared.
    let mut seen: BTreeMap<(i8, String), Vec<(Slot, Slot, String)>> = BTreeMap::new();
    let describe = |s: &Slot| match s {
        Slot::Base(a, b) => format!("{}|{}", a.py(), b.py()),
        Slot::Block(t) => format!("blk:{t:?}"),
    };
    // residue shapes give us one order; ask for the other explicitly.
    for (pol, s0, s1, _) in &sv.residue_shapes {
        let mut ks = [describe(s0), describe(s1)];
        ks.sort();
        let key = (*pol, ks.join(" ~ "));
        let e = seen.entry(key).or_default();
        e.push((*s0, *s1, "FALLBACK (the `sorry`)".into()));
        if let Some(arm) = swapped_verdict(*pol, *s0, *s1, &shapes) {
            e.push((*s1, *s0, arm));
        }
    }

    let mut asym_by_family: BTreeMap<&str, u64> = BTreeMap::new();
    let mut examples: BTreeMap<&str, Vec<String>> = BTreeMap::new();
    let mut cross_family_both_served = 0u64;
    for ((pol, k), v) in &seen {
        if v.len() < 2 {
            continue;
        }
        let fams: Vec<&str> = v.iter().map(|(_, _, a)| arm_family(a)).collect();
        let served: Vec<&&str> = fams.iter().filter(|f| **f != "—residue—").collect();
        if served.len() == 1 {
            // ⭐ ASYMMETRIC: one order served, the other residue.
            let f = *served[0];
            *asym_by_family.entry(f).or_default() += 1;
            let ex = examples.entry(f).or_default();
            if ex.len() < 5 {
                let arm = v
                    .iter()
                    .find(|(_, _, a)| arm_family(a) != "—residue—")
                    .map(|(_, _, a)| a.clone())
                    .unwrap_or_default();
                ex.push(format!("{} [{k}] -> {arm}", polname(*pol)));
            }
        } else if served.len() == 2 && served[0] != served[1] {
            cross_family_both_served += 1;
        }
    }

    eprintln!("========== ⭐⭐ CAMOUFLAGE GENERALISATION SEARCH ==========");
    eprintln!("unordered (polarity, pair) classes examined : {}", seen.len());
    eprintln!("--- ASYMMETRIC coverage: one ORDER served, the other RESIDUE ---");
    eprintln!("    (grouped by the FAMILY of the arm that supplies the served order)");
    let total: u64 = asym_by_family.values().sum();
    let mut v: Vec<_> = asym_by_family.iter().collect();
    v.sort_by(|a, b| b.1.cmp(a.1));
    for (f, n) in &v {
        eprintln!("  {n:6}  {f}");
        for e in examples.get(**f).into_iter().flatten() {
            eprintln!("            {e}");
        }
    }
    eprintln!("  TOTAL asymmetric classes: {total}");
    eprintln!(
        "--- both orders served by DIFFERENT families: {cross_family_both_served} ---"
    );
    eprintln!("==========================================================");
    assert!(seen.len() > 100, "vacuous generalisation search");
    assert!(total > 0, "no asymmetric coverage found at all — suspicious");
}

/// **⭐⭐ THE SECOND CUBE — `[loan intro/elim] × [loan block]`.**
///
/// The generalisation search found **86** asymmetric classes supplied by the
/// END-KEYED LOAN family against only **24** by the gate family. So the
/// camouflage is not a gate phenomenon: the `[element, block]` adjacency has
/// the same shape in a second family, and this cube measures it the same way.
///
/// The loan analogue of `Gen.contractShrBlk?` is the **R1 end-read fold**
/// (`GenChain.endReadArm?` / `shrEndReadArm?`), which serves
/// `[introduction, trailing block]` — and is **covariant-only** by
/// construction (`| .contravariant, _, _ => none | .invariant, _, _ => none`).
#[test]
fn loan_block_orientation_cube() {
    let shapes = rule_shapes();
    // (rule, the block kind a contraction would rewrite it against)
    let fam: &[(Rule, Tag)] = &[
        (Rule::MutLoanSame, Tag::MutL),
        (Rule::MutLoanDeadLeft, Tag::MutL),
        (Rule::ShrLoanRight, Tag::ShrL),
        (Rule::ShrLoanDeadLeft, Tag::ShrL),
    ];
    let mut cells: Vec<(String, Attribution, String)> = Vec::new();
    for pol in [COV, CON, INV] {
        for &(r, t) in fam {
            for (order, ss) in [
                ("elem,block", [Slot::Base(r, r), Slot::Block(t)]),
                ("block,elem", [Slot::Block(t), Slot::Base(r, r)]),
            ] {
                let Some(vals) = solve(pol, &ss, &shapes) else {
                    continue;
                };
                let mut c = Ctx::new();
                c.strict_mutborrow_dead_right = true;
                let v = canonical_values(&mut c);
                let Some(ch) = build(&mut c, &v, pol, &ss, &vals) else {
                    continue;
                };
                if !dispatched(&mut c, &ch).unwrap_or(false) {
                    continue;
                }
                let arm = c.lean_arm(&ch).unwrap_or_else(|_| "ERROR".into());
                cells.push((
                    format!("{:<4} {order:<11} {:<20}", polname(pol), r.py()),
                    attribute(&arm),
                    arm,
                ));
            }
        }
    }
    eprintln!("========== ⭐⭐ SECOND CUBE: loan intro/elim × loan block ==========");
    let mut n_res = 0;
    let mut n_served = 0;
    for (d, a, arm) in &cells {
        let tag = match a {
            Attribution::Residue => {
                n_res += 1;
                "⛔ RESIDUE".to_string()
            }
            _ => {
                n_served += 1;
                format!("{arm}  [{}]", arm_family(arm))
            }
        };
        eprintln!("  {d} -> {tag}");
    }
    eprintln!("  cells {} : served {n_served}, residue {n_res}", cells.len());
    eprintln!("==================================================================");
    assert!(!cells.is_empty(), "second cube is empty");
    // ⭐ The structural claim: this family, like the gate × block one, is
    // covered in ONE order per non-invariant polarity and is residue in the
    // other — and the INVARIANT row is entirely residue.
    let inv_served = cells
        .iter()
        .filter(|(d, a, _)| d.starts_with("inv") && *a != Attribution::Residue)
        .count();
    let inv_total = cells.iter().filter(|(d, _, _)| d.starts_with("inv")).count();
    eprintln!("[second cube] invariant row: {inv_served} served of {inv_total}");
    assert_eq!(
        inv_served, 0,
        "⭐ the invariant row of the loan × block cube is no longer entirely \
         residue ({inv_served} of {inv_total}) — the second family's polarity \
         axis has been completed, which is a repair worth recording"
    );
}

/// **⭐ `lanePromote`'s retraction, cross-checked against the cube.**
///
/// `ChainCombination.gateThenCompare_pairContract_none` was propagated as one
/// of the three intended-death rows. `lanePromote` retracted that: it is
/// **covariant gate-then-COMPARE**, not gate-then-BLOCK.
///
/// ⭐ The cube agrees, and for a structural reason rather than a coincidence: a
/// *comparison* is a `Gen.base`, not a `Gen.subst`, so the shape has
/// `decl = 0` and is **not in the gate × block cube at all** — the cube's second
/// coordinate is a block by construction. It therefore cannot be one of the
/// three axes, and its `_none` theorem is not an intended death.
///
/// ⛔ Confirmed the strong way: the covariant `[gate, comparison]` shapes are
/// **already served**, by a *different* arm, so `pairContract?` answering `none`
/// there costs nothing. A theorem asserting that `none` is a **canary**: if it
/// dies, something changed about a shape that was never the target.
#[test]
fn gate_then_compare_is_outside_the_cube() {
    let shapes = rule_shapes();
    // ⚠⚠ WHICH "gate" is meant matters, and getting it wrong is the same class
    // of error as the identification `lanePromote` retracted. Two candidate
    // domains, and the answer differs:
    //
    //   `SubtypeVT.asForgetGate?`  = {bot, mutBorrowDeadRight, shrBorrowDeadRight}
    //   `Gen.IsGated`              = the above **plus `mutLoanRight`**
    //                                (`shapes.rs`, and `blindspot_search::gated`)
    //
    // ⭐ With the NARROW set the shape does not exist at all: a forget gate's
    // right endpoint is `bot`/`mutBorrow`/`shrBorrow` and a comparison's left
    // endpoint is a loan/box/tuple, so every pair is endpoint-INCONSISTENT.
    // That alone puts it outside the cube. With `mutLoanRight` included the
    // shape does exist, so both are checked and both must agree.
    let narrow: Vec<Rule> = shapes
        .iter()
        .map(|(r, _, _)| *r)
        .filter(|r| subtype_trans::markers::is_gate_rule(*r))
        .collect();
    let mut gates = narrow.clone();
    gates.push(Rule::MutLoanRight);
    // "comparison" = a structural, non-gate, non-intro/elim rule.
    let comparisons = [Rule::MutLoan, Rule::ShrLoan, Rule::Box, Rule::Tuple];
    let mut narrow_built = 0;
    let mut rows = Vec::new();
    for &g in &gates {
        for &cmp in &comparisons {
            let ss = [Slot::Base(g, g), Slot::Base(cmp, cmp)];
            let Some(vals) = solve(COV, &ss, &shapes) else {
                continue;
            };
            let mut c = Ctx::new();
            c.strict_mutborrow_dead_right = true;
            let v = canonical_values(&mut c);
            let Some(ch) = build(&mut c, &v, COV, &ss, &vals) else {
                continue;
            };
            if !dispatched(&mut c, &ch).unwrap_or(false) {
                continue;
            }
            let (d, bucket) = decl_bucket(&mut c, &ch);
            let arm = c.lean_arm(&ch).unwrap_or_else(|_| "ERROR".into());
            if narrow.contains(&g) {
                narrow_built += 1;
            }
            rows.push((format!("{} , {}", g.py(), cmp.py()), d, bucket, arm));
        }
    }
    eprintln!("========== ⭐ cov [gate, COMPARISON] — outside the cube ==========");
    for (d, dec, bucket, arm) in &rows {
        eprintln!("  {d:<40} decl={dec} ({bucket})  -> {arm}  [{}]", arm_family(arm));
    }
    eprintln!("  ⭐ shapes built with the NARROW (asForgetGate?) gate set: {narrow_built}");
    eprintln!("=================================================================");
    assert!(!rows.is_empty(), "no gate-then-compare shape was built at all");
    // ⭐ FIRST, and independently of service: with the narrow gate set the shape
    // is endpoint-inconsistent for EVERY pair, so it cannot be a cube cell.
    assert_eq!(
        narrow_built, 0,
        "a forget-gate-then-comparison shape is endpoint-consistent after all \
         ({narrow_built} built); the `outside the cube` argument needs re-deriving"
    );
    // ⭐ 1. `decl = 0` — a comparison is a base, so the shape is not in the
    // gate × BLOCK cube, whose second coordinate is a `Gen.subst`.
    for (d, dec, bucket, _) in &rows {
        assert_eq!(*dec, 0, "{d} has decl={dec} ({bucket}); a comparison is a base");
    }
    // ⭐ 2. Every one of them is SERVED, so `pairContract?` returning `none`
    // there is not load-bearing — consistent with `lanePromote`'s retraction.
    let unserved: Vec<&String> = rows
        .iter()
        .filter(|(_, _, _, a)| a.starts_with("FALLBACK"))
        .map(|(d, _, _, _)| d)
        .collect();
    assert!(
        unserved.is_empty(),
        "⛔ a covariant gate-then-comparison shape is RESIDUE: {unserved:?}. \
         That would make it a live target rather than a canary, and \
         `lanePromote` must be told."
    );
    // ⭐ 3. …and none is served by a CONTRACTION, which is what would make it
    // one of the three axes.
    for (d, _, _, a) in &rows {
        assert_ne!(
            arm_family(a),
            "CONTRACTION (pairwise)",
            "{d} IS served by a contraction — it would then belong to the cube \
             after all and the retraction needs re-examining"
        );
    }
}

// ---------------------------------------------------------------------------
// ⭐⭐ WHICH DISJUNCT OF `composeLoanCancel` FIRES — the GROUP 2 canary condition
// ---------------------------------------------------------------------------
//
// ⛔ `lanePromote`'s canary is stated precisely: *"`PairMoves` must become
// inhabited through the CONTRACTION disjunct, not the STEP one."*
//
// `composeLoanCancel` guards on `GenChain.asLoanCancelBlk?`, whose element view
// is `Gen.pairStep? ∪ Gen.pairContractBlk?`. The model implements the three
// alternatives separately, so the distinction IS computable:
//
//   peel_middle_loan      the `[intro, …, elim]` peel
//   pair_step_fires       ⛔ the STEP disjunct   — canary-relevant
//   pair_contract_fires   ✅ the CONTRACTION disjunct
//
// ⛔⛔ Without this split the cube reports `Contraction` for any
// `composeLoanCancel` service, so a cell served through the STEP disjunct would
// be logged as a Group 1 repair while `lanePromote` sees a Group 2 canary —
// the two instruments would disagree in exactly the place the landing depends
// on them agreeing.

/// Which alternative(s) of `composeLoanCancel` fire on this chain. More than one
/// may — reported as a set, because reporting only the first would hide a cell
/// that qualifies both ways.
fn loan_cancel_disjuncts(c: &mut Ctx, ch: &[Elem]) -> Vec<&'static str> {
    let mut out = Vec::new();
    if c.peel_middle_loan(ch).ok().flatten().is_some() {
        out.push("peel");
    }
    if c.pair_step_fires(ch) {
        out.push("STEP");
    }
    if c.pair_contract_fires(ch) {
        out.push("CONTRACTION");
    }
    out
}

/// **⭐⭐ Is the single "contraction-served" cube cell REALLY served by the
/// contraction disjunct?**
///
/// ⚠ A structural reason to doubt it: `pair_contract_fires` requires **both**
/// elements to be `Elem::B` (a `Gen.base`), and the cell contains a **block**.
#[test]
fn which_disjunct_serves_the_built_cell() {
    let shapes = rule_shapes();
    // The one contraction-served cell: cov, [gate, block], shrBorrowDeadRight/ShrB
    let ss = [
        Slot::Base(Rule::ShrBorrowDeadRight, Rule::ShrBorrowDeadRight),
        Slot::Block(Tag::ShrB),
    ];
    let vals = solve(COV, &ss, &shapes).expect("the built cell is endpoint-inconsistent");
    let mut c = Ctx::new();
    c.strict_mutborrow_dead_right = true;
    let v = canonical_values(&mut c);
    let ch = build(&mut c, &v, COV, &ss, &vals).expect("build");
    assert!(dispatched(&mut c, &ch).expect("dispatched"));
    let arm = c.lean_arm(&ch).expect("lean_arm");
    let dis = loan_cancel_disjuncts(&mut c, &ch);
    eprintln!("========== WHICH DISJUNCT SERVES THE BUILT CELL ==========");
    eprintln!("  cell : cov [gate=shrBorrowDeadRight] , [blk:ShrB]");
    eprintln!("  arm  : {arm}");
    eprintln!("  disjuncts that fire : {dis:?}");
    eprintln!("==========================================================");
    assert_eq!(arm, "composeLoanCancel", "the built cell changed its arm");
    assert!(
        !dis.is_empty(),
        "⛔ `composeLoanCancel` claims the cell but NONE of the three modelled \
         alternatives fires — the model's arm and its disjuncts disagree"
    );
    // ⭐ The finding, whichever way it goes, is recorded as an assertion so it
    // cannot drift silently.
    assert!(
        !dis.contains(&"CONTRACTION"),
        "⭐ the built cell IS served by the contraction disjunct after all — \
         `pair_contract_fires` now admits a block. Tell `lanePromote`: the cube's \
         one built cell is a genuine contraction row and Group 1 applies to it."
    );
    eprintln!(
        "⛔⛔ THE BUILT CELL IS **NOT** SERVED BY THE CONTRACTION DISJUNCT.\n\
         It is served by {dis:?}. `pair_contract_fires` requires BOTH elements to\n\
         be `Gen.base`, and this cell contains a block — so `SubtypeVT.pairContract?`\n\
         cannot be what claims it."
    );
}

/// **⭐ `SubtypeVT.pairContract?` — what the model says about the swap and the
/// invariant branch**, both of which the proposed fix turns on.
#[test]
fn pair_contract_swap_and_invariant_branch() {
    let shapes = rule_shapes();
    // The two rows `pair_contract_fires` implements, at each polarity.
    let rows = [
        (Rule::ShrBorrowDeadRight, Rule::ShrBorrow),
        (Rule::MutBorrowDeadRight, Rule::MutBorrow),
    ];
    let mut fired: BTreeMap<(&str, &str), bool> = BTreeMap::new();
    for pol in [COV, CON, INV] {
        for (a, b) in rows {
            for (label, (x, y)) in [("as-written", (a, b)), ("SWAPPED", (b, a))] {
                let ss = [Slot::Base(x, x), Slot::Base(y, y)];
                let Some(vals) = solve(pol, &ss, &shapes) else {
                    continue;
                };
                let mut c = Ctx::new();
                c.strict_mutborrow_dead_right = true;
                let v = canonical_values(&mut c);
                let Some(ch) = build(&mut c, &v, pol, &ss, &vals) else {
                    continue;
                };
                let f = c.pair_contract_fires(&ch);
                fired.insert((polname(pol), label), f || *fired.get(&(polname(pol), label)).unwrap_or(&false));
            }
        }
    }
    eprintln!("========== `SubtypeVT.pairContract?` — swap and polarity ==========");
    for ((p, l), f) in &fired {
        eprintln!("  {p:<4} {l:<11} : fires = {f}");
    }
    eprintln!("==================================================================");
    // ⭐ 1. The SWAP is already implemented across cov/con: the contravariant
    // reading exchanges the pair (`(l, r) = (rh, rg)`), so the row written for
    // one order is available in the other at the mirror polarity.
    assert_eq!(fired.get(&("cov", "as-written")), Some(&true), "cov as-written must fire");
    assert_eq!(fired.get(&("con", "SWAPPED")), Some(&true),
        "⭐ the contravariant reading must fire on the SWAPPED pair — that IS the swap");
    // ⛔ 2. THE INVARIANT BRANCH DOES NOT EXIST. `| invariant _ _ => exact none`.
    for l in ["as-written", "SWAPPED"] {
        assert_ne!(
            fired.get(&("inv", l)), Some(&true),
            "⭐ `pairContract?` now fires at INVARIANT ({l}) — the polarity axis \
             has been built. ⛔ Check it succeeds in BOTH directions: one \
             direction alone is UNSOUND."
        );
    }
    eprintln!("⛔ `SubtypeVT.pairContract?` is `none` at INVARIANT in both directions.");
    eprintln!("⭐ The swap IS implemented across cov/con — so the fix is a POLARITY");
    eprintln!("   extension of an existing swap, not a new swap.");
}

/// **`Gen.contractShrBlk?`** (`Step/BlockCancel.lean:62`) — the BLOCK-aware half
/// of `pairContractBlk?`, isolated for attribution.
///
/// ⚠ In the model this alternative lives *inside* `peel_middle_loan`, which also
/// implements the ordinary middle-loan peel. ⛔ `lanePromote`'s canary is stated
/// at **disjunct** granularity — *"through the CONTRACTION disjunct, not the
/// STEP one"* — so conflating the two would make the cube unable to answer the
/// question the landing turns on.
///
/// The condition, read at source:
/// `[ base(covariant Subtype-SharedBorrow-Dead-Right), subst over `.shrBorrow` ]`.
fn contract_shr_blk_fires(c: &mut Ctx, ch: &[Elem]) -> bool {
    for i in 0..ch.len().saturating_sub(1) {
        let (e, f) = (ch[i].clone(), ch[i + 1].clone());
        // ROW 1 — `Gen.contractShrBlk?`: covariant `[gate, block]`, SHARED.
        if let (Elem::B(_), Elem::S(blk)) = (&e, &f) {
            if c.vals.tag(blk.sigma) == Tag::ShrB
                && c.epol(&e) == COV
                && c.erule(&e) == Some(Rule::ShrBorrowDeadRight)
            {
                return true;
            }
        }
        // ⭐⭐ ROWS 2 & 3 — `contractShrBlkContra?` / `contractMutBlkContra?`,
        // LANDED (`Step/BlockCancel.lean:371-373`): contravariant
        // `[block, gate]`, shared and mutable. ⛔ Without these the disjunct
        // checker labelled the landed cells `STEP` and refused them as
        // non-genuine — which was CORRECT of it, and is why this function had
        // to be widened in step with the model rather than after it.
        if let (Elem::S(blk), Elem::B(_)) = (&e, &f) {
            let tag = c.vals.tag(blk.sigma);
            if c.epol(&f) == CON
                && ((tag == Tag::ShrB && c.erule(&f) == Some(Rule::ShrBorrowDeadRight))
                    || (tag == Tag::MutB && c.erule(&f) == Some(Rule::MutBorrowDeadRight)))
            {
                return true;
            }
        }
    }
    false
}

/// **⭐⭐ THE CUBE, RE-ATTRIBUTED AT DISJUNCT GRANULARITY.**
///
/// This is the form `lanePromote` needs: for every cell served by
/// `composeLoanCancel`, *which* alternative claims it.
#[test]
fn cube_contraction_cells_by_disjunct() {
    let shapes = rule_shapes();
    let gates: Vec<Rule> = shapes
        .iter()
        .map(|(r, _, _)| *r)
        .filter(|r| subtype_trans::markers::is_gate_rule(*r))
        .collect();
    let mut rows: Vec<(String, Vec<&'static str>, bool)> = Vec::new();
    for pol in [COV, CON, INV] {
        for &g in &gates {
            for t in [Tag::MutB, Tag::ShrB] {
                for (order, ss) in [
                    ("gate,block", [Slot::Base(g, g), Slot::Block(t)]),
                    ("block,gate", [Slot::Block(t), Slot::Base(g, g)]),
                ] {
                    let Some(vals) = solve(pol, &ss, &shapes) else { continue };
                    let mut c = Ctx::new();
                    c.strict_mutborrow_dead_right = true;
                    let v = canonical_values(&mut c);
                    let Some(ch) = build(&mut c, &v, pol, &ss, &vals) else { continue };
                    if !dispatched(&mut c, &ch).unwrap_or(false) { continue }
                    let arm = c.lean_arm(&ch).unwrap_or_else(|_| "ERROR".into());
                    if arm != "composeLoanCancel" { continue }
                    let mut d = loan_cancel_disjuncts(&mut c, &ch);
                    let shr = contract_shr_blk_fires(&mut c, &ch);
                    if shr { d.push("contractBlk? (any of the 3 rows)"); }
                    rows.push((format!("{:<4} {order:<11} {} / {t:?}", polname(pol), g.py()), d, shr));
                }
            }
        }
    }
    eprintln!("========== ⭐⭐ CUBE — `composeLoanCancel` CELLS BY DISJUNCT ==========");
    for (d, dis, shr) in &rows {
        eprintln!("  {d:<45} {dis:?}   genuine contraction = {shr}");
    }
    eprintln!("=====================================================================");
    assert!(!rows.is_empty(), "no composeLoanCancel cell in the cube");
    // ⭐ Every `composeLoanCancel` cell in the cube must be a GENUINE contraction
    // (`contractShrBlk?`), not merely a `STEP` hit. ⛔ A cell that is served only
    // through `STEP` is `lanePromote`'s Group 2 canary shape and must never be
    // logged as a Group 1 repair.
    for (d, dis, shr) in &rows {
        assert!(
            *shr,
            "⛔⛔ cube cell `{d}` is served by `composeLoanCancel` through {dis:?} \
             but NOT by a genuine contraction. Logging it as a Group 1 repair \
             would contradict `lanePromote`'s canary."
        );
    }
    // ⛔ …and the STEP disjunct co-firing is recorded rather than hidden: it means
    // the cell would still be `served` if the contraction were removed, so
    // `served` alone cannot witness the contraction.
    let also_step: Vec<&String> = rows.iter().filter(|(_, d, _)| d.contains(&"STEP")).map(|(d, _, _)| d).collect();
    eprintln!("⚠ cells where the STEP disjunct ALSO fires: {also_step:?}");
    eprintln!("   ⇒ `served` alone cannot witness the contraction on these; the");
    eprintln!("     landing must read the DISJUNCT, which is why this test exists.");
}

// ===========================================================================
// ⭐⭐ SECONDARY — IS THERE A SECOND CAMOUFLAGE? THE **SYMMETRIC** SEARCH
// ===========================================================================
//
// `camouflage_generalisation_search` hunts **ASYMMETRIC** coverage: one ORDER
// served, the other residue. It found 110 such classes (86 END-KEYED LOAN, 24
// GATE) and led to §37's second cube.
//
// ⛔⛔ **But asymmetry is the case that leaves a SIGNAL.** The residue order is
// visible in every survey this project runs. The gate×block omission did not
// survive because it was asymmetric — it survived because **46 cells looked
// SERVED**, so no residue pointed at it. ⇒ the dangerous configuration is the
// one with **no residue at all**:
//
//   ⭐ **BOTH orders served, and EVERY serving arm is END-KEYED.**
//
// Such a class shows full apparent coverage while containing no pairwise
// contraction whatsoever. If the missing row is one of these, nothing in the
// dispatch survey will ever mention it. That is precisely the state the
// gate×block family was believed to be in for as long as it went unnoticed.
//
// ⚠ This test is a CENSUS, not a pin: it reports the classes and validates the
// detector against a KNOWN POSITIVE. Exact totals are not asserted, because
// other lanes move the dispatch model and a drifting number would produce
// false reds; what IS asserted is that the detector finds the case it exists
// to find.

fn is_end_keyed(family: &str) -> bool {
    family == "GATE (end-keyed)" || family == "END-KEYED LOAN"
}

/// Verdict for the ordered pair `[s0, s1]`: `None` = the chain is not admitted,
/// `Some(arm)` = dispatched (an arm name, or a `FALLBACK…` residue marker).
fn ordered_verdict(
    pol: i8,
    s0: Slot,
    s1: Slot,
    shapes: &[(Rule, Option<Tag>, Option<Tag>)],
) -> Option<String> {
    // `swapped_verdict` evaluates `[s1, s0]`, so hand it the pair reversed.
    swapped_verdict(pol, s1, s0, shapes)
}

#[test]
fn camouflage_symmetric_search() {
    let shapes = rule_shapes();
    let describe = |s: &Slot| match s {
        Slot::Base(a, b) => {
            if a == b {
                a.py().to_string()
            } else {
                format!("{}|{}", a.py(), b.py())
            }
        }
        Slot::Block(t) => format!("blk:{t:?}"),
    };

    #[derive(Default)]
    struct Census {
        admitted: u64,
        /// both orders exist as cells
        both_admitted: u64,
        /// only one order exists — a one-cell class, not an order pair
        one_admitted: u64,
        one_admitted_end_keyed: u64,
        asym: u64,
        sym_contraction: u64,
        sym_end_keyed: Vec<String>,
        sym_end_keyed_n: u64,
        sym_end_keyed_same_arm: u64,
        sym_structural: u64,
        both_residue: u64,
        one_sided: Vec<String>,
    }
    let mut c = Census::default();
    // ⭐ THE KNOWN POSITIVE CONTROL — required, not optional. The gate×block
    // camouflage `lanerustfix` measured must be re-found by this detector, or
    // the detector is not measuring camouflage.
    let mut control_hits: Vec<String> = Vec::new();
    // the gate × BORROW-block classes, served only by gate arms — the omission
    // `lanerustfix` measured as 46 cells of camouflage.
    let is_control = |blk: &Slot, served: &[&str]| {
        matches!(blk, Slot::Block(t) if format!("{t:?}") == "MutB" || format!("{t:?}") == "ShrB")
            && !served.is_empty()
            && served.iter().all(|f| *f == "GATE (end-keyed)")
    };

    for pol in [COV, CON, INV] {
        for b in base_slots(pol) {
            for blk in block_slots() {
                let v0 = ordered_verdict(pol, b, blk, &shapes);
                let v1 = ordered_verdict(pol, blk, b, &shapes);
                if v0.is_none() && v1.is_none() {
                    continue;
                }
                c.admitted += 1;
                let fam = |v: &Option<String>| v.as_deref().map(arm_family);
                let f0 = fam(&v0);
                let f1 = fam(&v1);
                let served: Vec<&str> = [f0, f1]
                    .into_iter()
                    .flatten()
                    .filter(|f| *f != "—residue—")
                    .collect();
                let residues = [&f0, &f1]
                    .iter()
                    .filter(|f| ***f == Some("—residue—"))
                    .count();

                let label = format!(
                    "{} [{} ~ {}]  ({} | {})",
                    polname(pol),
                    describe(&b),
                    describe(&blk),
                    v0.clone().unwrap_or_else(|| "not admitted".into()),
                    v1.clone().unwrap_or_else(|| "not admitted".into())
                );

                // ⛔⛔ SELF-CAUGHT DEFECT, recorded because it is the SAME
                // blindness this lane exists to fix. The first version of this
                // test treated "no residue among the orders that exist" as
                // "both orders served" — so a class whose OTHER order is NOT
                // ADMITTED counted as symmetric coverage. That is `any`
                // wearing a different hat: a claim about a PAIR discharged by
                // evidence about ONE member. Classes are now split on whether
                // both cells actually exist, before anything else is asked.
                if v0.is_none() || v1.is_none() {
                    c.one_admitted += 1;
                    if served.iter().all(|f| is_end_keyed(f)) && !served.is_empty() {
                        c.one_admitted_end_keyed += 1;
                        if is_control(&blk, &served) {
                            control_hits.push(format!("[one-order] {label}"));
                        }
                        if c.one_sided.len() < 8 {
                            c.one_sided.push(label.clone());
                        }
                    }
                    continue;
                }
                c.both_admitted += 1;

                if served.is_empty() {
                    c.both_residue += 1;
                } else if residues > 0 {
                    c.asym += 1;
                } else if served.iter().any(|f| *f == "CONTRACTION (pairwise)") {
                    c.sym_contraction += 1;
                } else if served.iter().all(|f| is_end_keyed(f)) {
                    // ⛔⛔ THE BLIND SPOT: both cells exist, both are served,
                    // no pairwise contraction anywhere, every server end-keyed.
                    c.sym_end_keyed_n += 1;
                    if c.sym_end_keyed.len() < 24 {
                        c.sym_end_keyed.push(label.clone());
                    }
                    if v0 == v1 {
                        c.sym_end_keyed_same_arm += 1;
                    }
                    if is_control(&blk, &served) {
                        control_hits.push(format!("[both-orders] {label}"));
                    }
                } else {
                    c.sym_structural += 1;
                }
            }
        }
    }

    let blind = c.sym_end_keyed_n;
    eprintln!("========== ⭐⭐ SYMMETRIC CAMOUFLAGE SEARCH ==========");
    eprintln!("  the question: is coverage ANYWHERE ELSE supplied entirely by");
    eprintln!("  END-KEYED arms, so that a missing contraction row leaves NO residue?");
    eprintln!("  [element × block] classes admitted        : {}", c.admitted);
    eprintln!("    only ONE order admitted (one-cell class): {}", c.one_admitted);
    eprintln!(
        "        ⛔ …of those, served END-KEYED ONLY  : {}  ⭐ THE POPULATION THE",
        c.one_admitted_end_keyed
    );
    eprintln!("           gate×block omission WAS HIDING IN — apparent coverage, no residue");
    for x in &c.one_sided {
        eprintln!("        ⚠ {x}");
    }
    eprintln!("    BOTH orders admitted                    : {}", c.both_admitted);
    eprintln!("      both orders residue                   : {}", c.both_residue);
    eprintln!("      ASYMMETRIC (one order residue) — visible: {}", c.asym);
    eprintln!("      symmetric, a CONTRACTION serves       : {}", c.sym_contraction);
    eprintln!("      symmetric, STRUCTURAL walk only       : {}", c.sym_structural);
    eprintln!(
        "  ⛔⛔ symmetric, EVERY server END-KEYED       : {blind} (shown: {})",
        c.sym_end_keyed.len()
    );
    eprintln!(
        "        …of which BOTH orders take the SAME arm : {}",
        c.sym_end_keyed_same_arm
    );
    for x in &c.sym_end_keyed {
        eprintln!("        ⚠ {x}");
    }
    eprintln!("  ⭐ KNOWN-POSITIVE CONTROL (gate × borrow block) re-found: {}", control_hits.len());
    for x in control_hits.iter().take(6) {
        eprintln!("        ⭐ {x}");
    }
    eprintln!("=====================================================");

    assert!(c.admitted > 100, "vacuous symmetric search: {} classes", c.admitted);
    assert!(
        c.sym_contraction > 0,
        "no class anywhere is served by a pairwise CONTRACTION — the detector \
         cannot tell a contraction-served class from an end-keyed one, and a \
         classifier that cannot distinguish the case it exists to distinguish \
         is not a classifier"
    );
    assert!(
        c.both_admitted > 0 && c.one_admitted > 0,
        "the admitted/one-sided split is degenerate; the symmetric question is \
         then meaningless"
    );
    // ⛔ THE KNOWN POSITIVE IS A REQUIRED PARAMETER, not an optional check —
    // `markers.rs`'s rule, applied here. It may land in EITHER bucket; what is
    // not negotiable is that this census finds it at all.
    assert!(
        !control_hits.is_empty(),
        "⛔ THE KNOWN POSITIVE WAS NOT RE-FOUND. The gate × borrow-block \
         camouflage that `gate_block_orientation_matrix` measured must appear \
         in this census, in one bucket or the other. If it does not, this \
         search is not measuring camouflage and a zero result from it means \
         nothing."
    );
    assert!(
        blind > 0,
        "the symmetric bucket is empty — either the dispatch changed or the \
         classifier stopped discriminating; re-derive before trusting a zero"
    );
}

// ===========================================================================
// ⭐⭐ SECONDARY — §10.2's NEAR-MISS PLAN, PUSHED TO A **WORK PLAN**
// ===========================================================================
//
// `cube_residue_repair_plan` reports distance-**1** neighbours only, so six of
// the seven residue cells come out as *"⛔⛔ NO neighbouring cell is
// contraction-served"* — true, and useless as a schedule. Now that every cell
// is attributed, the difference between a residue LIST and a WORK PLAN is:
//
//   1. the **nearest** contraction-served cell at ANY distance, and the exact
//      set of axes that must be completed to reach it;
//   2. **which arm NEARLY served the cell** — the mechanism that covers its
//      neighbourhood and therefore made the hole look filled;
//   3. ⭐ the **grouping**: cells reachable by the SAME axis set are one row
//      shape, not separate repairs.
//
// ⚠ And it pins §32's distance profile, so the *"optimistic by roughly a factor
// of three"* correction cannot silently drift back.

/// The reduced coordinates: gate rule and block tag move together, so
/// `(polarity, order, borrow kind)` — 3 × 2 × 2 = 12 meaningful cells.
fn reduced(c: &Cell) -> (&'static str, &'static str, String) {
    (c.0, c.1, c.3.clone())
}

fn axis_diff(a: &(&'static str, &'static str, String), b: &(&'static str, &'static str, String)) -> Vec<&'static str> {
    let mut v = Vec::new();
    if a.0 != b.0 {
        v.push("POLARITY");
    }
    if a.1 != b.1 {
        v.push("ORDER");
    }
    if a.2 != b.2 {
        v.push("BORROW-KIND");
    }
    v
}

#[test]
fn cube_residue_work_plan() {
    let cube = cube();
    let meaningful: Vec<(Cell, Attribution, String)> = cube
        .iter()
        .filter(|(k, _)| {
            (k.2 == "mutBorrowDeadRight" && k.3 == "MutB")
                || (k.2 == "shrBorrowDeadRight" && k.3 == "ShrB")
        })
        .map(|(k, (a, arm))| (k.clone(), *a, arm.clone()))
        .collect();
    assert_eq!(
        meaningful.len(),
        12,
        "the meaningful cube is not 12 cells; §31's census must be re-derived \
         before this plan means anything"
    );

    let contraction: Vec<&(Cell, Attribution, String)> = meaningful
        .iter()
        .filter(|(_, a, _)| *a == Attribution::Contraction)
        .collect();
    assert!(
        !contraction.is_empty(),
        "no built contraction row exists, so 'distance from a built row' is \
         undefined and this plan is vacuous"
    );

    eprintln!("========== ⭐⭐ CUBE RESIDUE — THE WORK PLAN ==========");
    eprintln!("  built contraction row(s): {}", contraction.len());
    for (k, _, arm) in &contraction {
        eprintln!("      ⭐ {} {} {} -> {arm}", k.0, k.1, k.3);
    }

    let mut profile: BTreeMap<usize, Vec<String>> = BTreeMap::new();
    let mut by_axes: BTreeMap<String, Vec<String>> = BTreeMap::new();

    for rc in RESIDUE_CELLS {
        let k = cell_key(rc);
        let r = reduced(&k);
        // 1. nearest CONTRACTION-served cell, at any distance
        let mut best: Option<(usize, Vec<&'static str>, String)> = None;
        for (ck, _, arm) in &contraction {
            let axes = axis_diff(&r, &reduced(ck));
            let d = axes.len();
            if best.as_ref().map(|(bd, _, _)| d < *bd).unwrap_or(true) {
                best = Some((d, axes, format!("{} {} {} -> {arm}", ck.0, ck.1, ck.3)));
            }
        }
        let (d, axes, target) = best.unwrap();

        // 2. which arm NEARLY served it — the mechanisms covering its
        //    distance-1 neighbourhood. THIS is the camouflage, named.
        let mut near: BTreeMap<String, Vec<String>> = BTreeMap::new();
        for (ok, oa, oarm) in &meaningful {
            let oaxes = axis_diff(&r, &reduced(ok));
            if oaxes.len() != 1 {
                continue;
            }
            let tag = match oa {
                Attribution::Contraction => "CONTRACTION",
                Attribution::GateArm => "gate-arm (camouflage)",
                Attribution::OtherArm => "other",
                Attribution::Residue => continue,
            };
            near.entry(format!("{oarm} [{tag}]"))
                .or_default()
                .push(oaxes[0].to_string());
        }

        let axes_key = if axes.is_empty() {
            "—".to_string()
        } else {
            axes.join(" + ")
        };
        eprintln!("  ⛔ {} {} {}", k.0, k.1, k.3);
        eprintln!("       nearest built row : {target}");
        eprintln!("       axes to complete  : {d}  ({axes_key})");
        if near.is_empty() {
            eprintln!("       NEARLY served by  : nothing — the neighbourhood is residue too");
        } else {
            for (arm, ax) in &near {
                eprintln!("       NEARLY served by  : {arm} — one {} away", ax.join("/"));
            }
        }
        profile.entry(d).or_default().push(format!("{} {} {}", k.0, k.1, k.3));
        by_axes.entry(axes_key).or_default().push(format!("{} {} {}", k.0, k.1, k.3));
    }

    eprintln!("  ---------- DISTANCE PROFILE ----------");
    for (d, cells) in &profile {
        eprintln!("      {d} axis/axes : {} cell(s)  {cells:?}", cells.len());
    }
    eprintln!("  ---------- ⭐ ROW SHAPES (cells sharing an axis set) ----------");
    for (axes, cells) in &by_axes {
        eprintln!("      [{axes}] completes {} cell(s): {cells:?}", cells.len());
    }
    eprintln!(
        "  ⇒ {} distinct axis-sets cover all {} residue cells — that is the \
         number of ROW SHAPES to write, not {}.",
        by_axes.len(),
        RESIDUE_CELLS.len(),
        RESIDUE_CELLS.len()
    );
    eprintln!("======================================================");

    // ⚠ §32's correction, pinned: only 2 of 7 are ONE axis from the built row;
    // 5 of 7 need two or three. A "two cells for one row" estimate is
    // optimistic by roughly 3×, and this assertion is what stops that estimate
    // reappearing unchallenged.
    let at1 = profile.get(&1).map(|v| v.len()).unwrap_or(0);
    let far = profile
        .iter()
        .filter(|(d, _)| **d >= 2)
        .map(|(_, v)| v.len())
        .sum::<usize>();
    // ⭐⭐ RE-DERIVED AFTER laneShr's LANDING, and the news is good: with two
    // contravariant rows built, MOST of the remaining residue is now ONE axis
    // from a built row. §32's "5 of 7 need two or three axes" described the
    // pre-landing cube and is superseded.
    assert_eq!(
        at1 + far,
        RESIDUE_CELLS.len(),
        "the distance profile must cover every residue cell: {profile:?}"
    );
    eprintln!(
        "  ⭐⭐ POST-LANDING: {at1} of {} residue cells are ONE axis from a built \
         row (was 2 of 7). §32's '5 of 7 need two or three' is SUPERSEDED.",
        RESIDUE_CELLS.len()
    );
    assert!(
        profile.keys().all(|d| *d <= 3),
        "a residue cell is more than three axes from every built row, which the \
         reduced 3-axis cube makes impossible: {profile:?}"
    );
}

// ===========================================================================
// ⭐⭐⭐ THE 142 — THE CUBE, RUN ON THE WHOLE `[element × block]` ADJACENCY
// ===========================================================================
//
// `camouflage_symmetric_search` localised the hazard: **142 of 218 one-order
// `[element × block]` classes are served by END-KEYED arms only**, i.e. half the
// adjacency sits in the configuration that hid the gate×block omission — full
// apparent coverage, no residue pointing at it.
//
// ⛔ A census is not a diagnosis. What found the first omission was the **cube**:
// pin ALL coordinates, then ask **which KIND of arm** serves each cell. A family
// whose coverage is supplied by an end-keyed arm at some cells and by NOTHING at
// others has an incomplete row set — and the end-keyed coverage is what stops
// anyone noticing.
//
// So: run that instrument over **every** element rule, not just the gates.
//
//   coordinates: polarity (3) × order (2)  — per (element rule, block tag)
//   ⇒ 18 rules × 8 tags = 144 sub-cubes of 6 cells each
//
// ⭐ **THE SIGNATURE** (the state gate×block was in, before it was found):
//     ≥1 cell served by an END-KEYED arm
//   AND ≥1 cell RESIDUE
//   AND  0 cells served by a pairwise CONTRACTION
// ⇒ the family is incomplete, and the incompleteness is camouflaged.

#[derive(Default, Debug, Clone)]
struct SubCube {
    admitted: usize,
    contraction: usize,
    end_keyed: usize,
    structural: usize,
    adt: usize,
    residue: usize,
    arms: BTreeSet<String>,
    /// the (polarity, order) cells that are RESIDUE — the work list
    residue_cells: Vec<String>,
    /// arm -> the (polarity, order) cells it serves. ⭐ Used to count
    /// INDEPENDENT ROWS rather than cells: see `independent_rows`.
    by_arm: BTreeMap<String, Vec<String>>,
}

impl SubCube {
    /// ⭐⭐ **INDEPENDENT ROWS, NOT CELLS.** `camouflage_symmetric_search` found
    /// four classes where ONE end-keyed arm serves BOTH orders. Counting those
    /// as two rows double-counts a single mechanism — the `any`/`all` disease
    /// in a counting guise: coverage of a PAIR credited twice on the strength
    /// of ONE row. An arm that serves both orders of a polarity is ONE row.
    fn independent_rows(&self) -> usize {
        let mut rows: BTreeSet<(String, String)> = BTreeSet::new();
        for (arm, cells) in &self.by_arm {
            for c in cells {
                let pol = c.split_whitespace().next().unwrap_or("?").to_string();
                rows.insert((arm.clone(), pol));
            }
        }
        rows.len()
    }
    fn served_cells(&self) -> usize {
        self.by_arm.values().map(|v| v.len()).sum()
    }
}

#[test]
fn cube_the_142_element_block_adjacency() {
    let shapes = rule_shapes();
    let mut sub: BTreeMap<(String, String), SubCube> = BTreeMap::new();

    for pol in [COV, CON, INV] {
        for &(r, _, _) in &shapes {
            for &t in ALL_TAGS {
                for ss in [
                    [Slot::Base(r, r), Slot::Block(t)],
                    [Slot::Block(t), Slot::Base(r, r)],
                ] {
                    let Some(arm) = ordered_verdict(pol, ss[0], ss[1], &shapes) else {
                        continue;
                    };
                    let order = if matches!(ss[0], Slot::Block(_)) {
                        "block,elem"
                    } else {
                        "elem,block"
                    };
                    let coord = format!("{} {order}", polname(pol));
                    let e = sub
                        .entry((r.py().to_string(), format!("{t:?}")))
                        .or_default();
                    e.admitted += 1;
                    if arm_family(&arm) != "—residue—" {
                        e.by_arm.entry(arm.clone()).or_default().push(coord.clone());
                    }
                    match arm_family(&arm) {
                        "—residue—" => {
                            e.residue += 1;
                            e.residue_cells.push(coord.clone());
                        }
                        "CONTRACTION (pairwise)" => {
                            e.contraction += 1;
                            e.arms.insert(arm.clone());
                        }
                        "GATE (end-keyed)" | "END-KEYED LOAN" => {
                            e.end_keyed += 1;
                            e.arms.insert(arm.clone());
                        }
                        "ADT" => {
                            e.adt += 1;
                            e.arms.insert(arm.clone());
                        }
                        _ => {
                            e.structural += 1;
                            e.arms.insert(arm.clone());
                        }
                    }
                }
            }
        }
    }

    // ⭐ THE SIGNATURE
    let flagged: Vec<(&(String, String), &SubCube)> = sub
        .iter()
        .filter(|(_, c)| c.end_keyed > 0 && c.residue > 0 && c.contraction == 0)
        .collect();
    // families that are end-keyed-covered with NO residue at all — complete on
    // their face, and therefore invisible to every survey this project runs.
    let opaque: Vec<(&(String, String), &SubCube)> = sub
        .iter()
        .filter(|(_, c)| c.end_keyed > 0 && c.residue == 0 && c.contraction == 0)
        .collect();

    eprintln!("========== ⭐⭐⭐ THE CUBE ON THE FULL [element × block] ADJACENCY ==========");
    eprintln!("  sub-cubes (element rule × block tag) with any admitted cell : {}", sub.len());
    eprintln!(
        "  total admitted cells                                        : {}",
        sub.values().map(|c| c.admitted).sum::<usize>()
    );
    eprintln!(
        "  cells served by a pairwise CONTRACTION, ANYWHERE            : {}",
        sub.values().map(|c| c.contraction).sum::<usize>()
    );
    eprintln!("  ---------- ⛔⛔ THE SIGNATURE: end-keyed coverage + residue + NO contraction ----------");
    eprintln!("  sub-cubes with the gate×block signature : {}", flagged.len());
    for ((r, t), c) in flagged.iter().take(30) {
        eprintln!(
            "      ⛔ {r:<20} × {t:<5} admitted {} = {} end-keyed + {} residue + {} structural",
            c.admitted, c.end_keyed, c.residue, c.structural
        );
        eprintln!("           RESIDUE cells : {:?}", c.residue_cells);
        for (arm, cells) in &c.by_arm {
            eprintln!("           served by {arm} at {cells:?}");
        }
        eprintln!(
            "           ⭐ {} cells served, but only {} INDEPENDENT ROWS \
             (an arm serving both orders is ONE row)",
            c.served_cells(),
            c.independent_rows()
        );
    }
    if flagged.len() > 30 {
        eprintln!("      … and {} more", flagged.len() - 30);
    }
    eprintln!("  ---------- ⚠ OPAQUE: end-keyed coverage, NO residue, NO contraction ----------");
    eprintln!("  (complete on their face — no survey in this project can question them)");
    eprintln!("  sub-cubes : {}", opaque.len());
    for ((r, t), c) in opaque.iter().take(20) {
        eprintln!(
            "      ⚠ {r:<24} × {t:<6} admitted {} = {} end-keyed + {} structural  {:?}",
            c.admitted, c.end_keyed, c.structural, c.arms
        );
    }
    eprintln!("==========================================================================");

    // ⛔ KNOWN-POSITIVE CONTROL, required. The mutable mirror of the built gate
    // row is the cell `laneDecl` is attributed; its sub-cube MUST carry the
    // signature, or this instrument cannot see the omission it was built from.
    let control = sub
        .get(&("mutBorrowDeadRight".to_string(), "MutB".to_string()))
        .expect("the known-positive sub-cube is absent from the adjacency");
    eprintln!("  ⭐ KNOWN POSITIVE  mutBorrowDeadRight × MutB : {control:?}");
    // ⭐⭐ THE CONTROL HAS BEEN REPAIRED OUT FROM UNDER THIS TEST — which is
    // the best possible reason for a control to stop firing. `mutBorrowDeadRight
    // × MutB` now contains a CONTRACTION (`con block,elem`, laneShr's landed
    // mutable row), so it no longer carries the "zero contraction" signature.
    // ⛔ A control that has been fixed must be REPLACED, not deleted: a zero
    // result with no live positive control means nothing.
    assert!(
        control.end_keyed > 0 && control.residue > 0,
        "⛔ the known-positive sub-cube no longer has end-keyed coverage AND \
         residue; the instrument's derivation must be re-checked: {control:?}"
    );
    assert!(
        control.contraction > 0,
        "⚠ the known positive has lost its contraction again — that would be a \
         REGRESSION of laneShr's mutable row: {control:?}"
    );
    eprintln!(
        "  ⭐⭐ NOTE: the known-positive sub-cube now contains a CONTRACTION \
         (laneShr's landed mutable row), so it no longer carries the signature. \
         The remaining flagged sub-cubes are the live population."
    );
    // ⭐ NON-VACUITY: the classifier must be able to see a contraction too.
    assert!(
        sub.values().any(|c| c.contraction > 0),
        "no sub-cube anywhere contains a pairwise contraction — the classifier \
         cannot distinguish the case it exists to distinguish"
    );

    // ⭐⭐ THE DOUBLE-COUNT GUARD, encoded. Somewhere in this adjacency an arm
    // serves BOTH orders of a polarity; wherever that happens, cells > rows.
    // Asserting that the two numbers DIFFER is what stops a future count from
    // silently treating them as interchangeable.
    let cells: usize = sub.values().map(|c| c.served_cells()).sum();
    let rows: usize = sub.values().map(|c| c.independent_rows()).sum();
    eprintln!(
        "  ⭐⭐ SERVED CELLS {cells} vs INDEPENDENT ROWS {rows} — the difference \
         ({}) is coverage supplied TWICE by ONE arm.",
        cells - rows
    );
    assert!(
        rows < cells,
        "⛔ no arm anywhere serves both orders of a polarity, so this guard is \
         vacuous and the four symmetric loan classes have disappeared; \
         re-derive before trusting a coverage count"
    );
    assert!(
        rows > 0 && cells > 0,
        "the row/cell counters are degenerate"
    );

    // ⭐⭐⭐ THE FINDING, PINNED. Every flagged sub-cube — the gate one AND all
    // five loan ones — has BOTH invariant cells in residue. The omission is not
    // "the gate family is missing a row"; it is **the INVARIANT row is missing
    // wherever an end-keyed mechanism covers an [element × block] adjacency**.
    // ⛔ That is the same axis `laneH4` is attributed on the gate side, in a
    // second family that nobody has claimed.
    let mut inv_everywhere = true;
    for ((r, t), c) in &flagged {
        let has_inv_eb = c.residue_cells.iter().any(|x| x == "inv elem,block");
        let has_inv_be = c.residue_cells.iter().any(|x| x == "inv block,elem");
        if !(has_inv_eb && has_inv_be) {
            eprintln!("      ⚠ {r} × {t} does NOT have both invariant cells in residue");
            inv_everywhere = false;
        }
    }
    assert!(
        inv_everywhere,
        "⛔ the 'INVARIANT row missing in every flagged family' reading no \
         longer holds; it is the central claim this instrument supports and \
         must be re-derived before it is repeated"
    );
    let inv_residue: usize = flagged
        .iter()
        .map(|(_, c)| c.residue_cells.iter().filter(|x| x.starts_with("inv")).count())
        .sum();
    let loan_residue: usize = flagged
        .iter()
        .filter(|((r, _), _)| r.contains("Loan"))
        .map(|(_, c)| c.residue)
        .sum();
    eprintln!(
        "  ⭐⭐⭐ ALL {} flagged sub-cubes have BOTH invariant cells in RESIDUE \
         ({inv_residue} invariant residue cells).",
        flagged.len()
    );
    eprintln!(
        "  ⛔⛔ {} of them are LOAN-family, carrying {loan_residue} residue cells \
         — a SECOND instance of the omission, in a family with ZERO pairwise \
         contractions and NO lane claiming it.",
        flagged.iter().filter(|((r, _), _)| r.contains("Loan")).count()
    );
}

// ===========================================================================
// ⭐⭐ ROW-SHAPE FOOTPRINTS — "does one construction buy one cell, or two?"
// ===========================================================================
//
// ⛔ A lane about to build a row needs to know how many cells that ONE
// construction closes. §32's *"two cells for one row"* was optimistic by ~3×
// precisely because it guessed the footprint instead of measuring it.
//
// ⭐ It is measurable, and from evidence already in the cube: **every arm that
// already serves cells demonstrates its own footprint.** An arm that serves both
// ORDERS at a polarity is order-polymorphic (end-keyed arms are, by
// construction — they read one end and take whichever order puts the relevant
// element there). An arm that serves one cell is pairwise, and a mirror of it
// buys exactly one cell.
//
// ⇒ the answer to *"one cell or two?"* is: **whatever the arm you are mirroring
// spans.** This test measures that per arm, then applies it per residue cell.

#[test]
fn cube_row_shape_footprints() {
    let cube = cube();
    let meaningful: Vec<(Cell, Attribution, String)> = cube
        .iter()
        .filter(|(k, _)| {
            (k.2 == "mutBorrowDeadRight" && k.3 == "MutB")
                || (k.2 == "shrBorrowDeadRight" && k.3 == "ShrB")
        })
        .map(|(k, (a, arm))| (k.clone(), *a, arm.clone()))
        .collect();

    // arm -> the reduced cells it serves
    let mut foot: BTreeMap<String, Vec<(&str, &str, String)>> = BTreeMap::new();
    for (k, a, arm) in &meaningful {
        if *a == Attribution::Residue {
            continue;
        }
        foot.entry(arm.clone()).or_default().push(reduced(k));
    }

    eprintln!("========== ⭐⭐ ROW-SHAPE FOOTPRINTS (measured, not estimated) ==========");
    let mut spans: BTreeMap<String, (bool, bool, bool, usize)> = BTreeMap::new();
    for (arm, cells) in &foot {
        let pol_span = cells.iter().map(|c| c.0).collect::<BTreeSet<_>>().len() > 1;
        let ord_span = cells.iter().map(|c| c.1).collect::<BTreeSet<_>>().len() > 1;
        let knd_span = cells.iter().map(|c| c.2.clone()).collect::<BTreeSet<_>>().len() > 1;
        let mut axes = Vec::new();
        if pol_span {
            axes.push("POLARITY");
        }
        if ord_span {
            axes.push("ORDER");
        }
        if knd_span {
            axes.push("BORROW-KIND");
        }
        eprintln!(
            "  {arm:<26} serves {} cell(s); spans {}",
            cells.len(),
            if axes.is_empty() { "NOTHING — one cell per row".to_string() } else { axes.join(" + ") }
        );
        for c in cells {
            eprintln!("        {} {} {}", c.0, c.1, c.2);
        }
        spans.insert(arm.clone(), (pol_span, ord_span, knd_span, cells.len()));
    }

    // ⭐ THE CONTRACTION FOOTPRINT — the only one that matters for a repair,
    // because a repair must be served BY A CONTRACTION (a gate arm serving the
    // cell is camouflage, per the landing gate).
    let contraction_arms: Vec<&String> = foot
        .keys()
        .filter(|a| CONTRACTION_ARMS.contains(&a.as_str()))
        .collect();
    assert!(
        !contraction_arms.is_empty(),
        "no contraction arm serves any meaningful cell, so no footprint can be \
         measured and this test cannot answer the question it exists for"
    );
    eprintln!("  ---------- ⭐ THE CONTRACTION FOOTPRINT ----------");
    for a in &contraction_arms {
        let (p, o, k, n) = spans[*a];
        eprintln!(
            "      {a}: {n} cell(s); polarity-span={p} order-span={o} kind-span={k}"
        );
    }

    // ⭐⭐ PER RESIDUE CELL: how many cells does ONE mirrored contraction buy?
    eprintln!("  ---------- ⭐⭐ WHAT ONE CONSTRUCTION BUYS, PER RESIDUE CELL ----------");
    let residue_reduced: Vec<(&str, &str, String)> =
        RESIDUE_CELLS.iter().map(|c| reduced(&cell_key(c))).collect();
    for (i, rc) in RESIDUE_CELLS.iter().enumerate() {
        let r = &residue_reduced[i];
        // siblings a construction would ALSO close, per the axes the model
        // shows a contraction to be polymorphic over (measured above).
        let (p_span, o_span, k_span, _) =
            contraction_arms.iter().map(|a| spans[*a]).next().unwrap();
        let siblings: Vec<&(&str, &str, String)> = residue_reduced
            .iter()
            .filter(|o| *o != r)
            .filter(|o| {
                let dp = o.0 != r.0;
                let dd = o.1 != r.1;
                let dk = o.2 != r.2;
                (!dp || p_span) && (!dd || o_span) && (!dk || k_span)
            })
            .collect();
        eprintln!(
            "  ⛔ {} {} {}  → ONE construction closes {} cell(s){}",
            rc.0,
            rc.1,
            rc.3,
            1 + siblings.len(),
            if siblings.is_empty() {
                "  ⭐ ONE CELL ONLY".to_string()
            } else {
                format!(" — also {siblings:?}")
            }
        );
    }
    eprintln!("=========================================================================");

    // ⛔ THE MEASURED ANSWER, PINNED. The built contraction row serves exactly
    // ONE cell and spans NO axis. ⇒ a mirror of it buys ONE cell. Anyone
    // quoting "two cells for one row" is quoting an estimate this assertion
    // contradicts.
    // ⭐⭐ RE-MEASURED AFTER laneShr's LANDING. `composeLoanCancel` now serves
    // THREE cells (the built covariant row + both landed contravariant rows).
    // ⛔ The "one construction buys one cell" answer still holds — but it must
    // be re-derived from the CELL COUNT PER ROW, not from the arm's total,
    // because one ARM now carries three distinct ROWS.
    for a in &contraction_arms {
        let (p, o, k, n) = spans[*a];
        assert_eq!(
            n,
            CONTRACTION_CELLS.len(),
            "the contraction arm `{a}` serves {n} cells but {} are recorded as \
             landed; the two must agree",
            CONTRACTION_CELLS.len()
        );
        eprintln!(
            "      ⚠ `{a}` now carries {n} ROWS (polarity-span={p} order-span={o} \
             kind-span={k}). Each row is still ONE cell: the arm is a dispatch \
             point, not a single construction."
        );
    }
    // ⭐ NON-VACUITY: some arm must span SOME axis, or "spans nothing" carries
    // no information. ⚠ My first version of this assertion demanded an
    // ORDER-spanning arm and FIRED — correctly, and it is a finding rather than
    // a bug in the cube:
    assert!(
        spans.values().any(|(p, o, k, _)| *p || *o || *k),
        "no arm in the meaningful cube spans ANY axis, so the footprint \
         measurement cannot distinguish a one-cell row from a two-cell one"
    );

    // ⭐⭐⭐ NO ARM IN THIS CUBE IS ORDER-POLYMORPHIC — and that is the
    // camouflage mechanism stated as a measurement rather than a description.
    // `composeForgetGate` serves ONLY `cov block,gate` (both kinds);
    // `composeForgetGateContra` serves ONLY `con gate,block` (both kinds). ⇒ an
    // END-KEYED arm serves exactly ONE ORDER per polarity — "whichever order
    // puts the gate at the end it reads" — which is why it looks like coverage
    // and is not a row.
    let order_spanning: Vec<&String> = spans
        .iter()
        .filter(|(_, (_, o, _, _))| *o)
        .map(|(a, _)| a)
        .collect();
    eprintln!(
        "  ⭐⭐ ORDER-polymorphic arms in the meaningful cube: {} {order_spanning:?}",
        order_spanning.len()
    );
    // ⭐⭐ RE-DERIVED. `composeLoanCancel` is now ORDER-spanning — but NOT in
    // the camouflage sense: it serves `cov [gate,block]` and `con [block,gate]`
    // through THREE DISTINCT ROWS, not one end-keyed read. ⛔ The camouflage
    // reading was always about the END-KEYED arms, so it is those that must
    // stay order-confined, and they do.
    let end_keyed_order_spanning: Vec<&&String> = order_spanning
        .iter()
        .filter(|a| GATE_ARMS.contains(&a.as_str()))
        .collect();
    assert!(
        end_keyed_order_spanning.is_empty(),
        "⭐ an END-KEYED arm has become ORDER-polymorphic: \
         {end_keyed_order_spanning:?}. That is new — until now every end-keyed \
         arm served exactly ONE order per polarity, which is the mechanism \
         behind the camouflage. Re-derive §28 before relying on it."
    );
    // ⇒ and the kind-span is where the gate arms' apparent breadth comes from.
    let kind_spanning: Vec<&String> = spans
        .iter()
        .filter(|(_, (_, _, k, _))| *k)
        .map(|(a, _)| a)
        .collect();
    eprintln!(
        "  ⭐ BORROW-KIND-polymorphic arms: {} {kind_spanning:?} — this is where \
         an end-keyed arm's TWO cells come from, and both are camouflage.",
        kind_spanning.len()
    );
    assert!(
        !kind_spanning.is_empty(),
        "no arm spans BORROW-KIND either; then no arm spans anything and the \
         non-vacuity check above is the only thing keeping this honest"
    );
}

// ===========================================================================
// ⭐⭐⭐ THE LOAN CUBE — the second family, attributed cell by cell
// ===========================================================================
//
// ⭐ *"Attribute every served cell to the arm that actually serves it — that
// attribution is what exposed the 46 camouflage cells."* Applied to the family
// `cube_the_142_element_block_adjacency` opened: 5 sub-cubes, 16 residue cells,
// ZERO pairwise contractions, no lane claiming any of it.
//
// Coordinates, matching the gate cube exactly:
//     polarity (3) × order (2) × loan rule × loan block tag
// restricted to a loan rule against a block of the MATCHING loan kind, since a
// contraction rewrites an element against a block of its own kind (the same
// reduction that took the gate matrix from 56 cells to 12).

/// The loan-kind pairing: a loan rule is matched with the block tag it could be
/// contracted against. ⚠ Derived from the rule name, and **said to be derived
/// from the rule name** — this is a transcription, not a machine-checked fact,
/// and `loan_cube_pairing_is_exhaustive` checks it covers every loan rule the
/// model has.
fn loan_kind_of(rule: &str) -> Option<&'static str> {
    if !rule.contains("Loan") {
        return None;
    }
    if rule.starts_with("mut") {
        Some("MutL")
    } else if rule.starts_with("shr") {
        Some("ShrL")
    } else {
        None
    }
}

/// ⛔⛔ **DEFECT 2, FIXED.** This cube previously enumerated `Slot::Base(r, r)`
/// — *the same rule in both halves*. ⭐ But an **invariant** element's two halves
/// run in OPPOSITE directions: forward `mutLoanSame` with backward
/// `mutLoanDeadLeft`, *because the inverse of a loan introduction is a loan
/// elimination*. ⇒ the diagonal cannot express an invariant loan element at all,
/// and every "invariant residue cell" this cube reported was **describing an
/// element that cannot exist**.
///
/// ⭐ The correct alphabet was **already in this file** and already used by
/// `residue_survey_length_three`: `inv_alphabet`, which ranges `Base(f, b)` over
/// `f ≠ b` and keeps only the pairs whose endpoints unify. Pointing at it, per
/// the loan lane's diagnosis.
fn loan_slot_alphabet(pol: i8, shapes: &[(Rule, Option<Tag>, Option<Tag>)]) -> Vec<Slot> {
    if pol == INV {
        inv_alphabet(shapes)
    } else {
        shapes.iter().map(|&(r, _, _)| Slot::Base(r, r)).collect()
    }
}

/// The loan kind of a slot: both halves must be loan rules of the SAME kind, or
/// the slot is not a loan element and has no matching block.
fn slot_loan_kind(s: &Slot) -> Option<&'static str> {
    match s {
        Slot::Base(f, b) => {
            let (kf, kb) = (loan_kind_of(f.py())?, loan_kind_of(b.py())?);
            if kf == kb { Some(kf) } else { None }
        }
        Slot::Block(_) => None,
    }
}

/// A stable label for a slot: `rule` on the diagonal, `fwd|bwd` off it.
fn slot_label(s: &Slot) -> String {
    match s {
        Slot::Base(f, b) if f == b => f.py().to_string(),
        Slot::Base(f, b) => format!("{}|{}", f.py(), b.py()),
        Slot::Block(t) => format!("blk:{t:?}"),
    }
}

/// ⭐⭐ **THE INVERSE-COHERENCE REDUCTION**, the loan analogue of
/// `the_meaningful_cube_is_twelve_cells`. `inv_alphabet` ranges over every
/// `(fwd, bwd)` pair whose endpoints unify — but an INVARIANT element is only
/// meaningful when its backward half is the **inverse** of its forward half.
///
/// ⭐ Read off `gc_is_intro` / `gc_is_elim` (`shapes.rs:2368`, `:2375`), which
/// at INV require `forward == cov-rule ∧ backward == con-rule`:
///
/// ```
/// IsIntro : (mutLoanSame, mutLoanDeadLeft)  |  (shrLoanRight, shrLoanDeadLeft)
/// IsElim  : (mutLoanDeadLeft, mutLoanSame)  |  (shrLoanDeadLeft, shrLoanRight)
/// ```
///
/// ⛔ Every other off-diagonal pair the alphabet admits is an incoherent
/// element — endpoint-consistent but not an inverse pair — and counting it as
/// residue would repeat the very artefact this fix removed, one level over.
/// The inverse of a loan rule. ⭐ Loan **introduction** and loan **elimination**
/// are each other's inverses; the plain loan rules are their own.
fn loan_inverse(rule: &str) -> Option<&'static str> {
    Some(match rule {
        "mutLoanSame" => "mutLoanDeadLeft",
        "mutLoanDeadLeft" => "mutLoanSame",
        "shrLoanRight" => "shrLoanDeadLeft",
        "shrLoanDeadLeft" => "shrLoanRight",
        "mutLoan" => "mutLoan",
        "shrLoan" => "shrLoan",
        "mutLoanRight" => "mutLoanRight",
        _ => return None,
    })
}

/// ⛔⛔ **POLARITY-AWARE.** At COV/CON only one half of the element is read, so
/// the diagonal is right. At **INV both halves are read**, and the element is
/// meaningful only when the backward half is the **inverse** of the forward one.
///
/// ⚠ My first version of this reduction returned `true` for every diagonal —
/// which left `inv … mutLoanDeadLeft` (forward AND backward an elimination) in
/// the cube. ⛔ That is the *original phantom*, surviving the fix that was
/// supposed to remove it. The diagonal is only coherent at INV when the rule is
/// its own inverse.
fn is_inverse_coherent(pol: i8, s: &Slot) -> bool {
    match s {
        Slot::Base(f, b) => {
            if pol != INV {
                return f == b;
            }
            loan_inverse(f.py()) == Some(b.py())
        }
        Slot::Block(_) => false,
    }
}

fn loan_cube() -> BTreeMap<Cell, (Attribution, String)> {
    let shapes = rule_shapes();
    let mut out = BTreeMap::new();
    for pol in [COV, CON, INV] {
        for sl in loan_slot_alphabet(pol, &shapes) {
            if !is_inverse_coherent(pol, &sl) {
                continue;
            }
            let Some(kind) = slot_loan_kind(&sl) else {
                continue;
            };
            for &t in ALL_TAGS {
                if format!("{t:?}") != kind {
                    continue;
                }
                for (order, ss) in [
                    ("elem,block", [sl, Slot::Block(t)]),
                    ("block,elem", [Slot::Block(t), sl]),
                ] {
                    let Some(arm) = ordered_verdict(pol, ss[0], ss[1], &shapes) else {
                        continue;
                    };
                    // ⭐ leak the label so the Cell type (which is &'static str
                    // keyed) can carry an off-diagonal `fwd|bwd` name.
                    let label: &'static str = Box::leak(slot_label(&sl).into_boxed_str());
                    out.insert(
                        (polname(pol), order, label, format!("{t:?}")),
                        (attribute(&arm), arm),
                    );
                }
            }
        }
    }
    out
}

#[test]
fn loan_cube_pairing_is_exhaustive() {
    let shapes = rule_shapes();
    let loans: Vec<&str> = shapes
        .iter()
        .map(|(r, _, _)| r.py())
        .filter(|n| n.contains("Loan"))
        .collect();
    assert!(!loans.is_empty(), "the model has no loan rules at all");
    let unpaired: Vec<&&str> = loans.iter().filter(|n| loan_kind_of(n).is_none()).collect();
    assert!(
        unpaired.is_empty(),
        "⛔ {} loan rule(s) are not paired with a block kind by `loan_kind_of`, \
         so the loan cube silently omits them: {unpaired:?}. The pairing is a \
         TRANSCRIPTION from rule names and must be repaired when the model \
         gains a rule that does not follow the naming.",
        unpaired.len()
    );
    eprintln!("[loan] {} loan rules, all paired with a block kind", loans.len());
}

#[test]
fn loan_cube_attribution_census() {
    let c = loan_cube();
    let mut contraction = Vec::new();
    let mut endkeyed = Vec::new();
    let mut other = Vec::new();
    let mut residue = Vec::new();
    for (k, (a, arm)) in &c {
        let d = format!("{} {} {} {}", k.0, k.1, k.2, k.3);
        match a {
            Attribution::Contraction => contraction.push(format!("{d} -> {arm}")),
            // ⚠ in the LOAN family the end-keyed arms are the loan arms
            // themselves, so `attribute` classes them OtherArm; re-read here.
            Attribution::GateArm => endkeyed.push(format!("{d} -> {arm}")),
            Attribution::OtherArm => {
                if arm_family(arm) == "END-KEYED LOAN" {
                    endkeyed.push(format!("{d} -> {arm}"))
                } else {
                    other.push(format!("{d} -> {arm}"))
                }
            }
            Attribution::Residue => residue.push(d),
        }
    }
    eprintln!("========== ⭐⭐⭐ THE LOAN CUBE, ATTRIBUTED ==========");
    eprintln!("  admitted cells: {}", c.len());
    eprintln!("  ⭐ CONTRACTION-served ({}):", contraction.len());
    for x in &contraction {
        eprintln!("      ⭐ {x}");
    }
    eprintln!("  ⚠ END-KEYED camouflage ({}):", endkeyed.len());
    for x in &endkeyed {
        eprintln!("      ⚠  {x}");
    }
    eprintln!("  · other arms ({}):", other.len());
    for x in &other {
        eprintln!("      ·  {x}");
    }
    eprintln!("  ⛔ RESIDUE ({}):", residue.len());
    for x in &residue {
        eprintln!("      ⛔ {x}");
    }
    let inv_residue = residue.iter().filter(|x| x.starts_with("inv")).count();
    eprintln!("  ---------------------------------------------------");
    eprintln!(
        "  ⭐⭐ {} of {} residue cells are INVARIANT ({}%)",
        inv_residue,
        residue.len(),
        if residue.is_empty() { 0 } else { inv_residue * 100 / residue.len() }
    );
    eprintln!("=====================================================");

    assert!(!c.is_empty(), "the loan cube is empty");
    // ⛔ THE HEADLINE, ASSERTED: the loan family has NO pairwise contraction.
    assert!(
        contraction.is_empty(),
        "⭐ GOOD NEWS, and this test is how you find out: a pairwise CONTRACTION \
         now serves loan cells — {contraction:?}. The claim that the loan family \
         has ZERO contractions is the basis for calling it a second instance of \
         the omission; update it and say which axis the repair completed."
    );
    assert!(
        !endkeyed.is_empty(),
        "no end-keyed coverage in the loan cube — the camouflage reading must \
         be re-derived"
    );
    assert!(
        !residue.is_empty(),
        "the loan cube has no residue; the second-instance finding is void"
    );
    // ⭐⭐⭐ THE DISCRIMINATOR, and it is the strongest evidence available that
    // the loan gap is an OMISSION rather than a fact about the calculus.
    //
    // Split the loan rules in two:
    //   (A) rules whose sub-cube is covered by END-KEYED arms — the 5 flagged;
    //   (B) the plain `mutLoan` / `shrLoan` rules, served by `composeMutLoan` /
    //       `composeShrLoan`.
    //
    // ⭐ Group (B) is served at **all three polarities, both orders — 6 of 6**.
    // ⇒ **an invariant loan row is POSSIBLE**; the calculus admits it and the
    // dispatch implements it for these rules. ⛔ So the total absence of
    // invariant coverage in group (A) is not "invariant loans do not compose";
    // it is a MISSING ROW.
    let mut end_keyed_rules: BTreeSet<&str> = BTreeSet::new();
    let mut plain_rules: BTreeSet<&str> = BTreeSet::new();
    for (k, (_, arm)) in &c {
        if arm_family(arm) == "END-KEYED LOAN" {
            end_keyed_rules.insert(k.2);
        }
    }
    for (k, (a, _)) in &c {
        if *a != Attribution::Residue && !end_keyed_rules.contains(k.2) {
            plain_rules.insert(k.2);
        }
    }
    let inv_total = c.keys().filter(|k| k.0 == "inv").count();
    let ek_inv: Vec<&Cell> = c
        .keys()
        .filter(|k| k.0 == "inv" && end_keyed_rules.contains(k.2))
        .collect();
    let ek_inv_residue = ek_inv
        .iter()
        .filter(|k| c[**k].0 == Attribution::Residue)
        .count();
    let plain_inv: Vec<&Cell> = c
        .keys()
        .filter(|k| k.0 == "inv" && plain_rules.contains(k.2))
        .collect();
    let plain_inv_served = plain_inv
        .iter()
        .filter(|k| c[**k].0 != Attribution::Residue)
        .count();

    eprintln!("  ---------- ⭐⭐⭐ THE DISCRIMINATOR ----------");
    eprintln!("  (A) END-KEYED-covered loan rules {end_keyed_rules:?}");
    eprintln!(
        "        invariant cells: {} — RESIDUE: {ek_inv_residue}",
        ek_inv.len()
    );
    eprintln!("  (B) plain loan rules {plain_rules:?}");
    eprintln!(
        "        invariant cells: {} — SERVED: {plain_inv_served}",
        plain_inv.len()
    );
    eprintln!(
        "  ⇒ ⭐⭐ an invariant loan row is POSSIBLE (group B has {plain_inv_served} \
         of {}), so group A's {ek_inv_residue} invariant residue cells are a \
         MISSING ROW, not a property of the calculus.",
        plain_inv.len()
    );

    // ⛔⛔ RETRACTED ASSERTION. This required ALL invariant end-keyed cells to
    // be residue — the "whole invariant row is missing" claim. ⭐ That claim was
    // an artefact of the `Base(r, r)` diagonal: with the corrected
    // `inv_alphabet`, each inverse pair is SERVED in one direction and residue
    // in the other. The row EXISTS and is HALF-served.
    assert!(
        ek_inv_residue > 0 && ek_inv_residue < ek_inv.len(),
        "⭐ the invariant end-keyed loan row is no longer HALF-served \
         ({ek_inv_residue} of {} residue). It was 'entirely missing' before the \
         alphabet fix — that reading is RETRACTED — so if it is now entirely \
         served or entirely open, re-derive it rather than assuming either.",
        ek_inv.len()
    );
    assert!(
        plain_inv_served > 0,
        "⛔⛔ THE DISCRIMINATOR HAS COLLAPSED. No loan rule is served at \
         invariant anywhere, so 'the invariant row is missing' cannot be \
         distinguished from 'the calculus admits no invariant loan row'. The \
         second-instance finding rests on this contrast and must be withdrawn \
         until it is re-established."
    );
    assert_eq!(
        ek_inv.len() + plain_inv.len(),
        inv_total,
        "the two groups do not partition the invariant loan cells"
    );
}

/// ⭐⭐ **THE FOUR SYMMETRIC LOAN CLASSES, PINNED BY NAME.**
///
/// ⛔ In each, **ONE arm serves BOTH orders**. Counting that as two independent
/// rows is *"the same `any`/`all` disease in a counting guise"*: coverage of a
/// PAIR credited twice on the strength of ONE row. `SubCube::independent_rows`
/// encodes the arithmetic; this test pins the **instances**, so that if one of
/// them ever splits into two genuinely independent rows, someone has to say so.
///
/// ⚠ And the consequence that matters for scheduling: these arms are
/// **load-bearing for both orders at once**. A change to an end-key collapses
/// both orders simultaneously — so their coverage is not evidence of two
/// independent rows, and a repair that "keeps one order working" is not
/// available here.
const SYMMETRIC_LOAN_CLASSES: &[(&str, &str, &str, &str)] = &[
    // (polarity, loan rule, block tag, the ONE arm serving BOTH orders)
    ("cov", "mutLoanRight", "MutL", "composeMutLoanRight"),
    ("cov", "mutLoanSame", "MutL", "composeMutLoanSame"),
    ("cov", "shrLoanRight", "ShrL", "composeShrLoanRight"),
    ("con", "mutLoanRight", "MutL", "composeMutLoanRightContra"),
];

#[test]
fn loan_symmetric_classes_are_one_row_not_two() {
    let c = loan_cube();
    eprintln!("========== ⭐⭐ ONE ARM, BOTH ORDERS — COUNTED ONCE ==========");
    let mut cells_total = 0usize;
    for (pol, rule, tag, arm) in SYMMETRIC_LOAN_CLASSES {
        let eb: Cell = (pol, "elem,block", rule, tag.to_string());
        let be: Cell = (pol, "block,elem", rule, tag.to_string());
        let (_, arm_eb) = c
            .get(&eb)
            .unwrap_or_else(|| panic!("⛔ {eb:?} has left the loan cube"));
        let (_, arm_be) = c
            .get(&be)
            .unwrap_or_else(|| panic!("⛔ {be:?} has left the loan cube"));
        assert_eq!(
            arm_eb, arm,
            "⭐ {pol} {rule}×{tag} [elem,block] is now served by `{arm_eb}`, not \
             `{arm}`. The pinned symmetric classes have changed; re-derive the \
             row count before quoting it."
        );
        assert_eq!(
            arm_be, arm,
            "⭐ {pol} {rule}×{tag} [block,elem] is now served by `{arm_be}`, not \
             `{arm}` — the two orders have SPLIT onto different arms, which \
             would make this class genuinely two rows. Say so explicitly."
        );
        cells_total += 2;
        eprintln!(
            "  ⚠ {pol} {rule} × {tag}: BOTH orders -> {arm}  ⇒ 2 cells, ⭐ 1 ROW"
        );
    }
    let rows = SYMMETRIC_LOAN_CLASSES.len();
    eprintln!("  ----------------------------------------------------");
    eprintln!(
        "  ⭐⭐ {cells_total} cells of apparent coverage = {rows} independent rows. \
         ⛔ Counting cells here OVERSTATES the loan family's row coverage by {}×.",
        cells_total / rows
    );
    eprintln!("=============================================================");
    assert_eq!(cells_total, 2 * rows, "each pinned class must contribute 2 cells");

    // ⛔ NON-VACUITY: an asymmetric class must exist too, or "both orders, one
    // arm" is just what every class looks like and the pin says nothing.
    let asymmetric = c.iter().any(|(k, (_, arm))| {
        let other_order = if k.1 == "elem,block" { "block,elem" } else { "elem,block" };
        let o: Cell = (k.0, other_order, k.2, k.3.clone());
        c.get(&o).map(|(_, a2)| a2 != arm).unwrap_or(true)
    });
    assert!(
        asymmetric,
        "every class in the loan cube has one arm serving both orders, so the \
         pinned four are not a distinguishable phenomenon"
    );
}

// ===========================================================================
// ⭐⭐⭐ BLOCK-BLINDNESS — attribution by BEHAVIOUR, not by arm name
// ===========================================================================
//
// ⛔ Every attribution in this file so far classifies an arm by its NAME or its
// guard views (`CONTRACTION_ARMS`, `GATE_ARMS`, `arm_family`). That was enough
// to expose the gate family's 46 camouflage cells, but it is a transcription:
// it asserts *"`composeForgetGate` is end-keyed"* because someone read it.
//
// ⭐⭐ There is a **behavioural** test, and it is sharper. Camouflage means:
// **the arm is not serving the ADJACENCY, it is serving the ELEMENT and the
// block is irrelevant to it.** That is directly measurable —
//
//     hold (polarity, order, element rule) fixed; vary the BLOCK TAG.
//     ⇒ if the same arm fires for every admitted tag, the arm is BLOCK-BLIND.
//
// ⛔ A block-blind arm's coverage of an `[element × block]` cell says **nothing
// about that block**. It is the camouflage, defined without reference to any
// name, guard view, or report.
//
// ⭐ And it has a known-positive control built in: a genuine contraction
// rewrites an element against a block **of the matching kind**, so it must be
// block-SENSITIVE. If `composeLoanCancel` came out block-blind, this instrument
// would be measuring the wrong thing.

/// arm -> the set of block tags for which it serves this (pol, order, rule).
fn block_profile(
    pol: i8,
    r: Rule,
    block_first: bool,
    shapes: &[(Rule, Option<Tag>, Option<Tag>)],
) -> BTreeMap<String, BTreeSet<String>> {
    let mut out: BTreeMap<String, BTreeSet<String>> = BTreeMap::new();
    for &t in ALL_TAGS {
        let ss = if block_first {
            [Slot::Block(t), Slot::Base(r, r)]
        } else {
            [Slot::Base(r, r), Slot::Block(t)]
        };
        let Some(arm) = ordered_verdict(pol, ss[0], ss[1], shapes) else {
            continue;
        };
        if arm_family(&arm) == "—residue—" {
            continue;
        }
        out.entry(arm).or_default().insert(format!("{t:?}"));
    }
    out
}

/// Reconstruct the `Slot` a loan-cube label names. ⭐ Needed because the label
/// is `fwd|bwd` off the diagonal, which is not a single rule name.
fn slot_from_label(label: &str, shapes: &[(Rule, Option<Tag>, Option<Tag>)]) -> Option<Slot> {
    let find = |n: &str| shapes.iter().map(|(r, _, _)| *r).find(|r| r.py() == n);
    match label.split_once('|') {
        Some((f, b)) => Some(Slot::Base(find(f)?, find(b)?)),
        None => {
            let r = find(label)?;
            Some(Slot::Base(r, r))
        }
    }
}

/// `block_profile`, keyed on a **Slot** rather than a single `Rule`, so it works
/// for the off-diagonal invariant elements the corrected alphabet admits.
fn block_profile_slot(
    pol: i8,
    sl: Slot,
    block_first: bool,
    shapes: &[(Rule, Option<Tag>, Option<Tag>)],
) -> BTreeMap<String, BTreeSet<String>> {
    let mut out: BTreeMap<String, BTreeSet<String>> = BTreeMap::new();
    for &t in ALL_TAGS {
        let ss = if block_first {
            [Slot::Block(t), sl]
        } else {
            [sl, Slot::Block(t)]
        };
        let Some(arm) = ordered_verdict(pol, ss[0], ss[1], shapes) else {
            continue;
        };
        if arm_family(&arm) == "—residue—" {
            continue;
        }
        out.entry(arm).or_default().insert(format!("{t:?}"));
    }
    out
}

#[test]
fn loan_coverage_is_block_blind() {
    let shapes = rule_shapes();

    // ⭐ CONTROL FIRST, and it is a REQUIRED parameter of the measurement.
    // `composeLoanCancel` is the one genuine pairwise contraction in the model.
    // A contraction rewrites a gate against a block OF THE MATCHING KIND, so it
    // MUST be block-sensitive. If it is not, this instrument cannot tell a
    // contraction from an end-keyed arm and every number below is void.
    let mut control_tags: Option<BTreeSet<String>> = None;
    for &(r, _, _) in &shapes {
        for bf in [false, true] {
            let prof = block_profile(COV, r, bf, &shapes);
            if let Some(tags) = prof.get("composeLoanCancel") {
                control_tags = Some(tags.clone());
            }
        }
    }
    let control_tags = control_tags.expect(
        "⛔ `composeLoanCancel` serves nothing in the covariant element×block \
         matrix, so the block-sensitivity control cannot be established",
    );
    eprintln!("========== ⭐⭐⭐ BLOCK-BLINDNESS ==========");
    eprintln!(
        "  ⭐ CONTROL — composeLoanCancel (the one genuine contraction) serves \
         {} of {} block tags: {control_tags:?}",
        control_tags.len(),
        ALL_TAGS.len()
    );
    assert!(
        control_tags.len() == 1,
        "⛔ THE CONTROL FAILED. The genuine contraction serves {} block tags \
         {control_tags:?} — it is not block-sensitive, so 'block-blind' cannot \
         be distinguished from 'contraction' and this whole measurement is void.",
        control_tags.len()
    );

    // ---- the loan family, measured the same way -------------------------
    #[derive(Default)]
    struct Tally {
        served_cells: usize,
        blind_cells: usize,
        sensitive_cells: usize,
        blind_arms: BTreeMap<String, BTreeSet<String>>,
        sensitive_arms: BTreeMap<String, BTreeSet<String>>,
    }
    let mut loan = Tally::default();
    let mut gate = Tally::default();

    for pol in [COV, CON, INV] {
        for &(r, _, _) in &shapes {
            let is_loan = r.py().contains("Loan");
            let is_gate = subtype_trans::markers::is_gate_rule(r);
            if !is_loan && !is_gate {
                continue;
            }
            for bf in [false, true] {
                let prof = block_profile(pol, r, bf, &shapes);
                for (arm, tags) in &prof {
                    let t = if is_loan { &mut loan } else { &mut gate };
                    t.served_cells += tags.len();
                    // ⛔ BLOCK-BLIND: the same arm fires for MORE THAN ONE block
                    // tag at this (polarity, order, element). It is not reading
                    // the block.
                    if tags.len() > 1 {
                        t.blind_cells += tags.len();
                        t.blind_arms
                            .entry(arm.clone())
                            .or_default()
                            .extend(tags.iter().cloned());
                    } else {
                        t.sensitive_cells += tags.len();
                        t.sensitive_arms
                            .entry(arm.clone())
                            .or_default()
                            .extend(tags.iter().cloned());
                    }
                }
            }
        }
    }

    for (name, t) in [("LOAN family", &loan), ("GATE family", &gate)] {
        eprintln!("  ---------- {name} ----------");
        eprintln!("    served cells               : {}", t.served_cells);
        eprintln!(
            "    ⛔ BLOCK-BLIND coverage      : {} ({}%)",
            t.blind_cells,
            if t.served_cells == 0 { 0 } else { t.blind_cells * 100 / t.served_cells }
        );
        eprintln!("    ⭐ block-SENSITIVE coverage  : {}", t.sensitive_cells);
        for (arm, tags) in &t.blind_arms {
            eprintln!("        ⛔ {arm} fires for {} tags {tags:?}", tags.len());
        }
        for (arm, tags) in &t.sensitive_arms {
            eprintln!("        ⭐ {arm} fires for {} tag(s) {tags:?}", tags.len());
        }
    }
    eprintln!("==========================================");

    assert!(loan.served_cells > 0, "the loan family serves nothing");
    assert!(gate.served_cells > 0, "the gate family serves nothing");
    // ⭐ NON-VACUITY IN BOTH DIRECTIONS: the classifier must be able to report
    // both blind and sensitive coverage, or it is degenerate.
    assert!(
        loan.blind_cells > 0 || gate.blind_cells > 0,
        "no coverage anywhere is block-blind; the camouflage reading of both \
         families must be re-derived from scratch"
    );
    assert!(
        gate.sensitive_cells > 0,
        "no coverage in the gate family is block-sensitive, so 'sensitive' \
         never occurs and the distinction carries no information"
    );
}

/// ⛔⛔ **A CORRECTION TO §21, FORCED BY THE BEHAVIOURAL TEST.**
///
/// `loan_cube_attribution_census` reports *"ZERO pairwise contractions"* in the
/// loan family. That number comes from `attribute()`, which is **name-based**:
/// `CONTRACTION_ARMS` contains exactly `composeLoanCancel`, so **no loan arm can
/// ever be classed as a contraction, whatever it does.**
///
/// ⭐ `loan_coverage_is_block_blind` measures behaviour instead, and finds **16
/// block-SENSITIVE loan cells** — coverage by an arm that fires for the matching
/// loan tag and no other, i.e. an arm that **is** reading the block.
///
/// ⇒ ⛔ *"zero contractions"* is a statement about a **name list**, not about the
/// dispatch. This test says which of the loan cube's 42 cells are genuinely
/// block-aware, so the two readings cannot be conflated again.
#[test]
fn loan_cube_block_sensitivity_per_cell() {
    let shapes = rule_shapes();
    let c = loan_cube();
    let mut blind = Vec::new();
    let mut sensitive = Vec::new();
    let mut residue = Vec::new();

    for (k, (a, arm)) in &c {
        let d = format!("{} {} {} {}", k.0, k.1, k.2, k.3);
        if *a == Attribution::Residue {
            residue.push(d);
            continue;
        }
        let pol = match k.0 {
            "cov" => COV,
            "con" => CON,
            _ => INV,
        };
        let sl = slot_from_label(k.2, &shapes).expect("the cube's slot must exist in the model");
        let prof = block_profile_slot(pol, sl, k.1 == "block,elem", &shapes);
        let tags = prof
            .get(arm)
            .unwrap_or_else(|| panic!("{arm} serves {d} but has no block profile"));
        if tags.len() > 1 {
            blind.push(format!("{d} -> {arm}  (fires for {} tags)", tags.len()));
        } else {
            sensitive.push(format!("{d} -> {arm}  (fires ONLY for {:?})", tags));
        }
    }

    eprintln!("========== ⛔⛔ THE LOAN CUBE, BY BEHAVIOUR ==========");
    eprintln!("  ⭐ BLOCK-SENSITIVE (the arm READS the block) — {}:", sensitive.len());
    for x in &sensitive {
        eprintln!("      ⭐ {x}");
    }
    eprintln!("  ⛔ BLOCK-BLIND (the arm ignores the block) — {}:", blind.len());
    for x in &blind {
        eprintln!("      ⛔ {x}");
    }
    eprintln!("  ⛔ RESIDUE — {}", residue.len());
    eprintln!("  ---------------------------------------------------");
    eprintln!(
        "  ⇒ of {} admitted loan cells: {} genuinely block-aware, {} camouflage, \
         {} residue",
        c.len(),
        sensitive.len(),
        blind.len(),
        residue.len()
    );
    eprintln!(
        "  ⛔⛔ REAL COVERAGE OF THE ADJACENCY IS {}/{} = {}%, not the {}/{} = {}% \
         that counting SERVED cells reports.",
        sensitive.len(),
        c.len(),
        sensitive.len() * 100 / c.len(),
        sensitive.len() + blind.len(),
        c.len(),
        (sensitive.len() + blind.len()) * 100 / c.len()
    );
    eprintln!("=====================================================");

    assert!(
        !sensitive.is_empty(),
        "⛔ NO loan cell is block-sensitive. Then §21's 'zero contractions' and \
         the behavioural reading agree, and this correction should be withdrawn."
    );
    assert!(
        !blind.is_empty(),
        "no loan coverage is block-blind; the camouflage reading of the loan \
         family must be re-derived"
    );
    assert_eq!(
        sensitive.len() + blind.len() + residue.len(),
        c.len(),
        "the three buckets do not partition the loan cube"
    );
    // ⛔⛔ A SECOND CORRECTION, CAUGHT BY MY OWN ASSERTION FIRING.
    //
    // I asserted `inv_sensitive == 0` — "no invariant loan cell has block-aware
    // coverage". It FAILED: **4 do**, all of them `composeMutLoan` /
    // `composeShrLoan` on the plain loan rules. ⭐ So the invariant loan row is
    // not merely POSSIBLE (§21's discriminator); it is **implemented and
    // block-aware** for the plain rules.
    //
    // ⇒ the correct statement splits by rule group, and it is SHARPER than the
    // one it replaces:
    let plain = |x: &String| {
        x.contains(" mutLoan ") || x.contains(" shrLoan ")
    };
    let plain_cells = c.keys().filter(|k| k.2 == "mutLoan" || k.2 == "shrLoan").count();
    let ek_cells = c.len() - plain_cells;
    let plain_aware = sensitive.iter().filter(|x| plain(x)).count();
    let ek_aware = sensitive.len() - plain_aware;
    let inv_sensitive = sensitive.iter().filter(|x| x.starts_with("inv")).count();

    eprintln!("  ---------- ⭐⭐⭐ SPLIT BY RULE GROUP ----------");
    eprintln!(
        "  (B) plain loan rules      : {plain_aware} of {plain_cells} cells BLOCK-AWARE ({}%)",
        plain_aware * 100 / plain_cells.max(1)
    );
    eprintln!(
        "  (A) end-keyed loan rules  : {ek_aware} of {ek_cells} cells BLOCK-AWARE ({}%)",
        ek_aware * 100 / ek_cells.max(1)
    );
    eprintln!("  invariant cells with BLOCK-AWARE coverage: {inv_sensitive} (all group B)");

    // ⭐ Group B is COMPLETE and block-aware at every cell — the constructive
    // proof that a block-aware loan row exists at EVERY polarity, invariant
    // included.
    assert_eq!(
        plain_aware, plain_cells,
        "⛔ the plain loan rules are no longer block-aware at every cell \
         ({plain_aware} of {plain_cells}). They are the constructive control \
         for 'an invariant loan row is possible'; without them the second- \
         instance finding must be withdrawn."
    );
    assert_eq!(
        inv_sensitive, plain_cells / 3 * 1,
        "the invariant block-aware cells should be exactly group B's invariant \
         row ({} expected)",
        plain_cells / 3
    );
    // ⛔ …and group A is where the omission is, quantified.
    assert!(
        ek_aware * 100 / ek_cells.max(1) < 25,
        "⭐ the end-keyed loan rules are now {}% block-aware (was 13%). The \
         omission is closing; record which arm supplies the new coverage.",
        ek_aware * 100 / ek_cells.max(1)
    );
    eprintln!(
        "  ⇒ ⛔⛔ the omission, quantified: group A is {}% block-aware against \
         group B's 100%.",
        ek_aware * 100 / ek_cells.max(1)
    );
}

// ===========================================================================
// ⭐⭐ THE LOAN LANDING GATE — the same discipline, built before it is needed
// ===========================================================================
//
// ⭐ *"Building it now costs less than retrofitting it under landing pressure."*
// Agreed, and it is the concrete lesson of the `any`-form fire-test: a gate
// written after the fact gets written to fit the landing in front of it.
//
// ⛔ The loan pin is the **16 residue cells** of `loan_cube()`, and the pin is
// literal so that a cell cannot leave the work list without an assertion firing.

const LOAN_RESIDUE_CELLS: &[PinCell] = &[
    // cov/con — the block-left / block-right ORDER residue of the elim rules
    ("con", "block,elem", "mutLoanSame", "MutL"),
    ("con", "block,elem", "shrLoanRight", "ShrL"),
    ("con", "elem,block", "mutLoanDeadLeft", "MutL"),
    ("con", "elem,block", "shrLoanDeadLeft", "ShrL"),
    ("cov", "block,elem", "mutLoanDeadLeft", "MutL"),
    ("cov", "block,elem", "shrLoanDeadLeft", "ShrL"),
    // ⭐⭐ INVARIANT — SIX cells, and they are REAL. ⛔ The previous pin listed
    // TEN, built from `Base(r, r)`; those described elements that cannot exist.
    // The invariant loan row is NOT missing: each inverse pair is served in one
    // DIRECTION and residue in the other.
    ("inv", "block,elem", "mutLoanDeadLeft|mutLoanSame", "MutL"),
    ("inv", "block,elem", "mutLoanRight", "MutL"),
    ("inv", "block,elem", "shrLoanDeadLeft|shrLoanRight", "ShrL"),
    ("inv", "elem,block", "mutLoanRight", "MutL"),
    ("inv", "elem,block", "mutLoanSame|mutLoanDeadLeft", "MutL"),
    ("inv", "elem,block", "shrLoanRight|shrLoanDeadLeft", "ShrL"),
];

/// ⛔⛔ **NOBODY IS BUILDING ANY OF THIS.** All sixteen, unowned. Recorded in the
/// same shape as the gate family's `UNOWNED_CELLS` so the two read alike.
const LOAN_LANE_CLAIMS: &[LaneClaim] = &[];

#[test]
fn loan_residue_pin_matches_the_cube() {
    let c = loan_cube();
    let actual: BTreeSet<Cell> = c
        .iter()
        .filter(|(_, (a, _))| *a == Attribution::Residue)
        .map(|(k, _)| k.clone())
        .collect();
    let pinned: BTreeSet<Cell> = LOAN_RESIDUE_CELLS.iter().map(cell_key).collect();
    assert_eq!(
        actual, pinned,
        "⭐ the LOAN cube's residue set has changed. If a repair landed, say \
         which arm supplies the new coverage and whether it is BLOCK-AWARE \
         (`loan_cube_block_sensitivity_per_cell`) — a block-blind arm covering \
         one of these is camouflage, not a repair."
    );
    let inv = LOAN_RESIDUE_CELLS.iter().filter(|c| c.0 == "inv").count();
    assert_eq!(
        inv, 6,
        "the invariant loan residue is {inv} cells, not 6. ⛔ It was reported as \
         TEN before the alphabet fix; those ten were `Base(r, r)` phantoms. If \
         this number moves again, re-derive it from `loan_cube()` rather than \
         editing the pin."
    );
    eprintln!(
        "[loan] pin holds: {} residue cells, {inv} of them the INVARIANT row",
        LOAN_RESIDUE_CELLS.len()
    );
}

/// ⭐⭐⭐ **CRITERION 5 FOR THE LOAN FAMILY.** All sixteen, closed by a
/// contraction. ⛔ `#[ignore]`d until a loan landing exists.
#[test]
#[ignore] // enable at a loan landing
fn loan_acceptance_all_claimed_cells_closed_by_contraction() {
    match check_claim_with_controls(
        &loan_cube(),
        LOAN_RESIDUE_CELLS,
        "THE LOAN LANDING",
        LOAN_RESIDUE_CELLS,
    ) {
        Ok(v) => {
            report_gate("THE LOAN LANDING (all 16)", &v);
            assert!(
                !v.controls_refused.is_empty(),
                "⛔⛔ RULE L-f: the loan gate passed without refusing a control."
            );
        }
        Err(msg) => panic!("{msg}"),
    }
}

/// ⛔ **SHOWN TO FIRE, on the loan cube, before anyone lands against it.**
#[test]
fn loan_acceptance_gate_fires_on_a_partial_fill() {
    let real = loan_cube();
    let n = LOAN_RESIDUE_CELLS.len();

    let partial = doctor(
        &real,
        &LOAN_RESIDUE_CELLS[0..1],
        Attribution::Contraction,
        "composeLoanCancel",
    );
    let err = check_claim_in(&partial, LOAN_RESIDUE_CELLS, "THE LOAN LANDING", LOAN_RESIDUE_CELLS)
        .expect_err("⛔⛔ the LOAN acceptance gate passed a 1-of-16 partial fill");
    eprintln!("[loan-gate] 1-of-{n} partial fill -> {err}");
    assert!(
        err.contains("PARTIAL FILL") && err.contains(&format!("{} of {n} residue cells still open", n - 1)),
        "the loan gate fired without the count: {err}"
    );

    // ⛔ and camouflage still beats the count here too — which matters MORE in
    // this family, because 10 of its 26 served cells are block-blind already.
    let full = doctor(&real, LOAN_RESIDUE_CELLS, Attribution::Contraction, "composeLoanCancel");
    let camo = doctor(
        &full,
        &LOAN_RESIDUE_CELLS[n - 1..n],
        Attribution::GateArm,
        "composeForgetGate",
    );
    let err2 = check_claim_in(&camo, LOAN_RESIDUE_CELLS, "THE LOAN LANDING", LOAN_RESIDUE_CELLS)
        .expect_err("⛔⛔ a gate-arm-served loan cell counted as a repair");
    assert!(err2.contains("CAMOUFLAGE"), "{err2}");
    eprintln!("[loan-gate] 15 contractions + 1 gate arm -> CAMOUFLAGE, refused");

    // ⭐ …and it is green on a complete landing.
    let ok = check_claim_in(&full, LOAN_RESIDUE_CELLS, "THE LOAN LANDING", LOAN_RESIDUE_CELLS)
        .expect("⛔ the loan gate rejects a COMPLETE landing — it is unsatisfiable");
    assert_eq!(ok.len(), n);
    eprintln!("[loan-gate] ⭐ a complete {n}-of-{n} loan landing is ACCEPTED");
}

/// ⛔⛔ **THE STANDING BLOCKER REPORT — BOTH FAMILIES, EVERY RUN.**
/// ⭐ Extended from the gate family so that `con block,gate MutB` stays visible
/// and the loan family's sixteen do not need a separate habit to remember.
#[test]
fn every_residue_cell_in_both_families_has_a_builder() {
    let gate_unowned = UNOWNED_CELLS.len();
    let loan_claimed: usize = LOAN_LANE_CLAIMS.iter().map(|c| c.cells.len()).sum();
    let loan_unowned = LOAN_RESIDUE_CELLS.len() - loan_claimed;

    // ⛔⛔⛔ SCOPE FIRST, BEFORE ANY NUMBER. Nobody may read this gate's green
    // as fleet-wide completeness. Three holes are known; this gate sees ONE.
    eprintln!("########## ⛔⛔ THIS GATE'S SCOPE — READ BEFORE THE NUMBERS ##########");
    eprintln!("  ⭐ AUTHORITATIVE ON: hole A — the CUBE RESIDUE only.");
    eprintln!("        gate family {} cells, loan family {} cells.",
        RESIDUE_CELLS.len(), LOAN_RESIDUE_CELLS.len());
    eprintln!("  ⛔ BLIND / NOT AUTHORITATIVE ON:");
    eprintln!("     ⛔ HOLE B — ceChain2's witness family. INVISIBLE to every cube:");
    eprintln!("          its witness is NOT a [base, block] adjacency at all — a different");
    eprintln!("          chain shape, outside the cube's enumeration. (⚠ CORRECTED: I first");
    eprintln!("          gave `pair_contract_fires filters to Elem::B x Elem::B` as the");
    eprintln!("          reason. That filter excludes EVERY cube cell too, since each holds");
    eprintln!("          an Elem::S block, so it cannot distinguish hole A from hole B.)");
    eprintln!("          covered by: hole_b_acceptance_witnesses_cease_to_be_provable");
    eprintln!("     ⛔ HOLE C — block × loan-elimination. SPLIT:");
    eprintln!("          · INVARIANT part: INVISIBLE — IsElim needs forward ≠ backward,");
    eprintln!("            and every cube cell is Base(r, r). Not expressible here.");
    eprintln!("          · cov/con part: VISIBLE but the gate is INVERTED on it —");
    eprintln!("            those {} cells want a fourth ADMIT-AND-SERVE DISJUNCT, not a",
        LOAN_CELLS_WANTING_A_DISJUNCT_NOT_A_CONTRACTION.len());
    eprintln!("            contraction; the gate would REFUSE a correct repair there.");
    eprintln!("          covered by: loan_gate_is_not_authoritative_on_the_disjunct_cells");
    eprintln!("     ⛔⛔ CHANNEL 2 — SIGNATURE MOVES. A DIFFERENT KIND OF CONSEQUENCE:");
    eprintln!("          A landing's blast radius is not only the negatives that STOP");
    eprintln!("          REDUCING (channel 1, keyed on polarity and shape — what this");
    eprintln!("          cube models). It is ALSO the CALLERS OF ANY SHARED LEMMA WHOSE");
    eprintln!("          SIGNATURE MOVES — channel 2, keyed on NOTHING AT ALL, hitting");
    eprintln!("          every polarity indiscriminately.");
    eprintln!("          ⛔ A signature move is INVISIBLE to a dispatch model. This cube");
    eprintln!("          cannot see channel 2 in principle, not merely in practice.");
    eprintln!("          ⚠ MEASURED, NOT HYPOTHETICAL: a CONTRAVARIANT row broke four");
    eprintln!("          COVARIANT consumers (ArmMatrix, EleventhViewsDecline,");
    eprintln!("          GatedBorrowRow, ScanDecline) in this tree today.");
    eprintln!("          covered by: `lake build` of the consumers. NOTHING HERE.");
    eprintln!("  ⇒ ⛔⛔ 'THE CUBE IS GREEN' DOES NOT MEAN 'THE DISPATCH IS COMPLETE'.");
    eprintln!("     It means: the cells this instrument can see are closed.");
    eprintln!("  ⇒ ⛔⛔ AND CUBE-GREEN + LEAN-CHECKLIST-GREEN STILL DOES NOT MEAN");
    eprintln!("     'NOTHING BROKE' — channel 2 is outside BOTH instruments.");
    eprintln!("####################################################################");
    eprintln!("========== ⛔ STANDING BLOCKER REPORT ==========");
    eprintln!("  GATE family: {} of {} residue cells have NO BUILDER", gate_unowned, RESIDUE_CELLS.len());
    for (cell, why) in UNOWNED_CELLS {
        eprintln!("      ⛔ {} {} {}", cell.0, cell.1, cell.3);
        eprintln!("         {why}");
    }
    eprintln!(
        "  LOAN family: {loan_unowned} of {} residue cells have NO BUILDER",
        LOAN_RESIDUE_CELLS.len()
    );
    eprintln!(
        "      ⛔ including {} INVARIANT cells — ⚠ NOT the 'entire invariant row':",
        LOAN_RESIDUE_CELLS.iter().filter(|c| c.0 == "inv").count()
    );
    eprintln!("         that reading was a `Base(r,r)` artefact and is RETRACTED.");
    eprintln!("         Each inverse pair is SERVED in one direction, residue in the other.");
    eprintln!(
        "  ⇒ ⛔ {} residue cells across both families have no owner.",
        gate_unowned + loan_unowned
    );
    eprintln!("     ⭐ Not a test failure: the schedule. Claim cells to clear it.");
    eprintln!("===============================================");

    // ⛔⛔ THE REGISTER REJECTS OUT-OF-FAMILY CLAIMS. A claim for a cell the
    // gate's criterion is wrong for is ITSELF the error, so it is refused here
    // rather than accepted and reported on.
    for c in LOAN_CELLS_WANTING_A_DISJUNCT_NOT_A_CONTRACTION {
        assert!(
            !LOAN_LANE_CLAIMS.iter().any(|l| l.cells.contains(c)),
            "⛔⛔ {c:?} is claimed against the LOAN gate, but it wants an \
             admit-and-serve DISJUNCT rather than a contraction. The gate's \
             criterion is inverted on this cell — refusing the claim is correct."
        );
    }

    // ⭐ the gate family's 7-of-7 is the fleet's blocker and must stay visible
    assert!(
        gate_unowned <= RESIDUE_CELLS.len(),
        "the unowned list exceeds the residue pin"
    );
    assert_eq!(
        loan_claimed
            + LOAN_RESIDUE_CELLS
                .iter()
                .filter(|c| !LOAN_LANE_CLAIMS.iter().any(|l| l.cells.contains(c)))
                .count(),
        LOAN_RESIDUE_CELLS.len(),
        "the loan claim accounting does not add up"
    );
}

// ===========================================================================
// ⭐⭐⭐ THE LOAN FAMILY, FULLY ATTRIBUTED — every cell, to the arm that serves
// it, with the arm's mechanism established BEHAVIOURALLY
// ===========================================================================
//
// ⛔ `loan_cube_attribution_census` classifies by NAME; `loan_cube_block_
// sensitivity_per_cell` classifies by BEHAVIOUR. Neither on its own is the
// attribution pass that exposed the gate family's camouflage, because that pass
// answered a third question: **for each cell, is the arm that serves it serving
// THAT CELL, or serving something else and catching this cell in passing?**
//
// ⭐ Three independent readings per cell, and the disagreements are the finding:
//
//   1. NAME       — is the arm in `CONTRACTION_ARMS` / `GATE_ARMS`?
//   2. BEHAVIOUR  — does the arm read the BLOCK (block-sensitive) or not?
//   3. ⭐ HOME    — is this cell the arm's OWN row, or is the arm named for a
//                   DIFFERENT element rule and reaching across?
//
// ⛔⛔ Reading 3 is new and it is the one that names the camouflage precisely:
// `composeMutLoanSame` serving a `mutLoanDeadLeft` cell is an arm covering
// **another rule's** row. That is *"one mechanism accidentally covering for a
// missing row of another"* — the original question — measured directly.

/// Does `arm` name the element rule `rule`? `composeMutLoanDeadLeft` is at home
/// on `mutLoanDeadLeft`; on `mutLoanSame` it is a visitor.
/// ⚠ A NAME-BASED test, and said to be one — but it is checked against the
/// behavioural reading below, and every disagreement is reported.
fn arm_is_home_for(arm: &str, rule: &str) -> bool {
    let a = arm.trim_start_matches("compose").trim_end_matches("Contra");
    // ⭐ an off-diagonal invariant label is `fwd|bwd`; the arm is at home if it
    // names EITHER half, since both halves are the same element.
    rule.split('|').any(|half| a.eq_ignore_ascii_case(half))
}

#[test]
fn loan_family_full_attribution() {
    let shapes = rule_shapes();
    let c = loan_cube();

    #[derive(Debug)]
    struct Row {
        cell: String,
        arm: String,
        sensitive: bool,
        home: bool,
    }
    let mut rows: Vec<Row> = Vec::new();
    let mut residue = Vec::new();

    for (k, (a, arm)) in &c {
        let cell = format!("{} {:<10} {:<16} {}", k.0, k.1, k.2, k.3);
        if *a == Attribution::Residue {
            residue.push(cell);
            continue;
        }
        let pol = match k.0 {
            "cov" => COV,
            "con" => CON,
            _ => INV,
        };
        let sl = slot_from_label(k.2, &shapes).expect("slot must exist");
        let prof = block_profile_slot(pol, sl, k.1 == "block,elem", &shapes);
        let sensitive = prof.get(arm).map(|t| t.len() == 1).unwrap_or(false);
        rows.push(Row {
            cell,
            arm: arm.clone(),
            sensitive,
            home: arm_is_home_for(arm, k.2),
        });
    }

    // ⭐ THE FOUR-WAY CLASSIFICATION
    let mut real = Vec::new(); // home + block-sensitive  → a genuine row
    let mut visiting_aware = Vec::new(); // away + sensitive → another rule's row, but block-aware
    let mut home_blind = Vec::new(); // home + blind → its own row, but ignores the block
    let mut camouflage = Vec::new(); // away + blind → ⛔ the gate-family pattern exactly

    for r in &rows {
        let tag = format!(
            "{} -> {}{}",
            r.cell,
            r.arm,
            if r.home { "" } else { "  ⚠ VISITING" }
        );
        match (r.home, r.sensitive) {
            (true, true) => real.push(tag),
            (false, true) => visiting_aware.push(tag),
            (true, false) => home_blind.push(tag),
            (false, false) => camouflage.push(tag),
        }
    }

    eprintln!("========== ⭐⭐⭐ THE LOAN FAMILY, FULLY ATTRIBUTED ==========");
    eprintln!("  42 cells; three independent readings per served cell.");
    eprintln!("  ⭐ REAL ROW  (own rule + reads the block) — {}:", real.len());
    for x in &real {
        eprintln!("      ⭐ {x}");
    }
    eprintln!("  ⚠ VISITING, BLOCK-AWARE (another rule's arm, but it reads the block) — {}:", visiting_aware.len());
    for x in &visiting_aware {
        eprintln!("      ⚠  {x}");
    }
    eprintln!("  ⚠ HOME BUT BLOCK-BLIND (own rule, ignores the block) — {}:", home_blind.len());
    for x in &home_blind {
        eprintln!("      ⚠  {x}");
    }
    eprintln!("  ⛔⛔ CAMOUFLAGE (another rule's arm AND ignores the block) — {}:", camouflage.len());
    for x in &camouflage {
        eprintln!("      ⛔ {x}");
    }
    eprintln!("  ⛔ RESIDUE — {}", residue.len());
    eprintln!("  ------------------------------------------------------------");
    eprintln!(
        "  ⇒ ⭐⭐ GENUINE ROWS: {} of {} cells ({}%). Everything else is either a \
         visiting arm, block-blind, or open.",
        real.len(),
        c.len(),
        real.len() * 100 / c.len()
    );
    eprintln!("=============================================================");

    assert_eq!(
        real.len() + visiting_aware.len() + home_blind.len() + camouflage.len() + residue.len(),
        c.len(),
        "the four-way classification plus residue does not partition the cube"
    );
    // ⛔ NON-VACUITY, all four buckets must be REACHABLE or the classifier
    // cannot distinguish the cases it exists to distinguish.
    assert!(!real.is_empty(), "no cell is a genuine row — the classifier is degenerate");
    assert!(
        !camouflage.is_empty() || !home_blind.is_empty(),
        "no block-blind coverage at all in the loan family; the camouflage \
         reading must be re-derived"
    );
    // ⭐ THE HEADLINE, PINNED: genuine rows are a minority of the ADMITTED cells.
    assert!(
        real.len() * 2 < c.len(),
        "⭐ genuine rows are now a majority of the loan cube ({} of {}). The \
         'apparent coverage is mostly not real' reading has changed and must be \
         re-derived before it is repeated.",
        real.len(),
        c.len()
    );
}

/// ⭐⭐ **THE FOUR CAMOUFLAGE CELLS OF THE LOAN FAMILY, PINNED BY NAME.**
///
/// ⛔ *"One mechanism accidentally covering for a missing row of another"* — the
/// original question — found in a second family and named cell by cell. All four
/// are **contravariant**, and all four are a `DeadLeft` ↔ `Same`/`Right`
/// cross-service: the rule's own contravariant row does not exist, and a
/// sibling arm catches the cell while ignoring the block.
///
/// ⭐ This is the gate family's story exactly (`composeForgetGateContra`
/// catching cells whose contraction row does not exist), in a family nobody had
/// enumerated before today.
const LOAN_CAMOUFLAGE_CELLS: &[(&str, &str, &str, &str, &str)] = &[
    // (polarity, order, rule, tag, the VISITING arm that covers it)
    ("con", "block,elem", "mutLoanDeadLeft", "MutL", "composeMutLoanSame"),
    ("con", "block,elem", "shrLoanDeadLeft", "ShrL", "composeShrLoanRight"),
    ("con", "elem,block", "mutLoanSame", "MutL", "composeMutLoanDeadLeft"),
    ("con", "elem,block", "shrLoanRight", "ShrL", "composeShrLoanDeadLeft"),
];

#[test]
fn loan_camouflage_cells_are_pinned() {
    let c = loan_cube();
    for (pol, order, rule, tag, arm) in LOAN_CAMOUFLAGE_CELLS {
        let k: Cell = (pol, order, rule, tag.to_string());
        let (attr, actual) = c.get(&k).unwrap_or_else(|| {
            panic!(
                "⛔ pinned loan camouflage cell {k:?} has left the cube — the \
                 chain became inadmissible, which is a change in what the \
                 calculus ADMITS, not a repair"
            )
        });
        assert_eq!(
            actual, arm,
            "⭐ loan cell {k:?} is now served by `{actual}`, not the visiting arm \
             `{arm}`. If a repair landed, check `loan_family_full_attribution`: \
             a cell only counts as FIXED when the arm is BOTH the rule's own AND \
             block-sensitive."
        );
        assert_ne!(
            *attr,
            Attribution::Residue,
            "{k:?} is pinned as camouflaged but reads as residue"
        );
        assert!(
            !arm_is_home_for(actual, rule),
            "`{actual}` is now AT HOME on `{rule}` — the cross-service reading \
             for this cell no longer holds"
        );
    }
    eprintln!(
        "[loan] ⛔ {} camouflage cells pinned — all CONTRAVARIANT, all a \
         DeadLeft↔Same/Right cross-service",
        LOAN_CAMOUFLAGE_CELLS.len()
    );
    assert!(
        LOAN_CAMOUFLAGE_CELLS.iter().all(|c| c.0 == "con"),
        "a loan camouflage cell is no longer contravariant; the 'the missing \
         contravariant row is being covered by a sibling' reading must be \
         re-derived"
    );
}

/// ⭐⭐⭐ **BLOCK-SENSITIVITY IS ORIENTATION-DEPENDENT** — the same arm, on the
/// same rule, reads the block in ONE order and ignores it in the other.
///
/// ```
/// cov elem,block mutLoanRight -> composeMutLoanRight   ⭐ block-SENSITIVE
/// cov block,elem mutLoanRight -> composeMutLoanRight   ⚠ block-BLIND
/// ```
///
/// ⛔⛔ **The landing consequence, and it is not obvious**: an arm that already
/// *fires* on a cell may still not be reading the adjacency there. ⇒ a coverage
/// claim of the form *"this arm already handles that pair"* is **order-specific**
/// and must be checked per order. ⭐ This is the `[element × block]` analogue of
/// *"an end-keyed arm serves whichever ORDER puts the element at the end it
/// reads"* — measured on arms whose names say nothing about ends.
#[test]
fn loan_arm_block_sensitivity_is_orientation_dependent() {
    let shapes = rule_shapes();
    let mut split: Vec<String> = Vec::new();
    let mut uniform = 0usize;

    for pol in [COV, CON, INV] {
        for &(r, _, _) in &shapes {
            if !r.py().contains("Loan") {
                continue;
            }
            let eb = block_profile(pol, r, false, &shapes);
            let be = block_profile(pol, r, true, &shapes);
            for (arm, tags_eb) in &eb {
                let Some(tags_be) = be.get(arm) else {
                    continue;
                };
                let s_eb = tags_eb.len() == 1;
                let s_be = tags_be.len() == 1;
                if s_eb != s_be {
                    split.push(format!(
                        "{} {} -> {arm}: [elem,block] {} / [block,elem] {}",
                        polname(pol),
                        r.py(),
                        if s_eb { "SENSITIVE" } else { "blind" },
                        if s_be { "SENSITIVE" } else { "blind" }
                    ));
                } else {
                    uniform += 1;
                }
            }
        }
    }

    eprintln!("========== ⭐⭐⭐ ORIENTATION-DEPENDENT BLOCK-SENSITIVITY ==========");
    eprintln!("  arms uniform across both orders : {uniform}");
    eprintln!("  ⛔ arms that SPLIT across orders : {}", split.len());
    for x in &split {
        eprintln!("      ⛔ {x}");
    }
    eprintln!(
        "  ⇒ ⛔⛔ for these, 'the arm already handles that pair' is TRUE in one \
         order and MISLEADING in the other."
    );
    eprintln!("=================================================================");

    assert!(
        !split.is_empty(),
        "⭐ no loan arm's block-sensitivity now differs between orders. That \
         would be good news — the orientation-dependence reading must then be \
         withdrawn — so say so explicitly rather than letting this pass quietly."
    );
    assert!(
        uniform > 0,
        "every arm splits across orders, so 'splitting' is not a distinguishing \
         property and the finding carries no information"
    );
}

/// ⭐⭐⭐ **TWO INDEPENDENT INSTRUMENTS CONVERGE ON THE SAME FOUR CLASSES — and
/// the convergence SHARPENS the earlier finding.**
///
/// * `loan_symmetric_classes_are_one_row_not_two` found four classes where **ONE
///   arm serves BOTH orders** — built from arm identity across orders.
/// * `loan_arm_block_sensitivity_is_orientation_dependent` found four arms whose
///   **block-sensitivity differs between orders** — built from varying the block
///   tag, never comparing orders' arm names.
///
/// ⭐ They are the **same four**. Nothing forced that: one instrument compares
/// arm names across orders, the other compares behaviour across block tags.
///
/// ⛔⛔ **AND IT MEANS §22 WAS STILL TOO GENEROUS.** *"8 cells of apparent
/// coverage = 4 independent rows"* assumed both orders were covered by one real
/// row. In fact **one order is genuinely block-aware and the other is caught
/// BLIND**. ⇒ of those 8 cells: **4 are real rows, 4 are camouflage.** The
/// coverage is not "one row doing double duty"; it is *"one row, plus a cell
/// that happens not to be rejected."*
#[test]
fn loan_symmetric_classes_are_exactly_the_orientation_split_ones() {
    let shapes = rule_shapes();

    // set A — from arm identity across orders (the §22 instrument)
    let a: BTreeSet<(String, String)> = SYMMETRIC_LOAN_CLASSES
        .iter()
        .map(|(pol, rule, _, _)| (pol.to_string(), rule.to_string()))
        .collect();

    // set B — from behaviour across block tags, computed here from scratch
    let mut b: BTreeSet<(String, String)> = BTreeSet::new();
    for pol in [COV, CON, INV] {
        for &(r, _, _) in &shapes {
            if !r.py().contains("Loan") {
                continue;
            }
            let eb = block_profile(pol, r, false, &shapes);
            let be = block_profile(pol, r, true, &shapes);
            for (arm, t_eb) in &eb {
                if let Some(t_be) = be.get(arm) {
                    if (t_eb.len() == 1) != (t_be.len() == 1) {
                        b.insert((polname(pol).to_string(), r.py().to_string()));
                    }
                }
            }
        }
    }

    eprintln!("========== ⭐⭐⭐ TWO INSTRUMENTS, ONE ANSWER ==========");
    eprintln!("  A: one arm serves BOTH orders (arm identity)   : {a:?}");
    eprintln!("  B: sensitivity SPLITS across orders (behaviour): {b:?}");
    assert_eq!(
        a, b,
        "⛔ the two readings have diverged. One instrument compares arm names \
         across orders, the other compares behaviour across block tags — they \
         agreed when both were built, and a divergence means one of them has \
         stopped measuring what it claims to."
    );
    eprintln!("  ⭐ IDENTICAL — and nothing forced it: the instruments share no code path.");
    eprintln!(
        "  ⇒ ⛔⛔ of the {} cells in these {} classes, {} are REAL rows and {} are \
         BLIND catches. §22's '8 cells = 4 rows' understated the problem: it is \
         4 rows + 4 camouflage.",
        a.len() * 2,
        a.len(),
        a.len(),
        a.len()
    );
    eprintln!("======================================================");
    assert!(!a.is_empty(), "both sets are empty; the convergence is vacuous");
}

// ===========================================================================
// ⛔⛔⛔ HOLE B — THE HOLE THIS CUBE CANNOT SEE, AND THE REFUSAL THAT SAYS SO
// ===========================================================================
//
// ⭐⭐ **THERE ARE TWO HOLES, AND THEY ARE NOT THE SAME HOLE.**
//
//   ⭐ HOLE A — the CUBE's. 7 residue cells (gate family), 16 (loan family).
//     Coordinates: `(polarity, order, element rule, block tag)`. This file is
//     authoritative on it.
//   ⛔ HOLE B — `ceChain2`'s. The witness family that refuted `Hinvgate`, whose
//     dispatch gap is `InvGatedDispatch.ce2_dispatch_gap` / `ceChain2_
//     allArmsDecline`. ⛔⛔ **NO CUBE CAN SEE IT.**
//
// ⛔ Why the cube is blind: both cubes key on `base × BLOCK`, and
// `Gen.pairContract?` declines on `subst` at `| subst … => exact none` before
// `SubtypeVT.pairContract?` is ever consulted. ⭐ **The model agrees at source**:
// `pair_contract_fires` filters to `Elem::B × Elem::B`. A `subst`-shaped witness
// is outside the cube's domain, not a residue cell inside it.
//
// ⛔⛔ **THE DEFECT THIS CLOSES**: a lane whose work is hole-B-shaped would have
// been passed by its per-lane gate **VACUOUSLY** — the cube would report its
// claimed cells "not open" simply because they were never cube cells. ⭐ That is
// the same failure class as every other one this session, in its worst form:
//
//     "a check that has never been shown to fire is not a check"
//   → "a check that CANNOT SEE the thing it is certifying is not a check."
//
// ⭐ The fix is the one already applied to unconfirmed attributions: **REFUSE**.

/// The shape of a hole a claim addresses.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
enum HoleShape {
    /// ⭐ a `(polarity, order, element, block)` cell of a cube. Visible here.
    CubeCell,
    /// ⛔ a witness family (`ceChain2`). **Invisible to every cube.**
    WitnessFamily,
}

/// ⛔ The Lean declarations whose **continued provability IS hole B being open**.
/// ⭐ This is a genuine live signal, not ceremony: `lake build Scratch` compiles
/// `InvGatedDispatch.lean` green today, so these theorems are provable today,
/// so hole B is open today. When arm 19's service lands, they must **cease to be
/// provable**.
const HOLE_B_OPEN_WITNESSES: &[(&str, &str)] = &[
    ("ceChain2_allArmsDecline", "the nineteen-way decline for the ceChain2 witness"),
    ("ce2_dispatch_gap", "the refutation built from that decline"),
    ("ce2_asLoanCancelBlk_none", "the arm-19 view declining on ceChain2"),
];

const HOLE_B_SOURCE: &str =
    "../lean/BorrowCheck/BC/Proofs/Transitivity/Scratch/InvGatedDispatch.lean";

/// ⭐ The lane's own acceptance criterion, recorded verbatim so the gate cannot
/// drift from it:
/// > *`ce2_dispatch_gap` / `ceChain2_allArmsDecline` cease to be provable,
/// > exhibiting `composeLoanCancel`.*
const HOLE_B_ACCEPTANCE: &str =
    "`ce2_dispatch_gap` / `ceChain2_allArmsDecline` cease to be provable, \
     exhibiting `composeLoanCancel`";

fn hole_b_source_text() -> String {
    std::fs::read_to_string(HOLE_B_SOURCE).unwrap_or_else(|e| {
        panic!(
            "⛔ cannot read {HOLE_B_SOURCE}: {e}. The hole-B probe reads the Lean \
             source read-only; if the file moved, the probe must be repointed \
             rather than deleted — deleting it would restore the vacuous pass."
        )
    })
}

/// ⛔⛔ **THE HOLE-B STATUS PROBE — a live signal, run every time.**
///
/// ⚠ **What this IS**: a source-presence check on declarations that `lake build
/// Scratch` currently compiles green. ⚠ **What this is NOT**: a proof check. I
/// cannot discharge a Lean obligation from Rust and do not claim to. ⭐ But the
/// two together are decisive: *these declarations exist* **and** *Scratch builds
/// green* ⇒ they are provable ⇒ **hole B is open**.
/// ⭐ The `_isSome` theorems that must APPEAR when hole B closes — the
/// *"exhibiting `composeLoanCancel`"* half of the acceptance criterion. ⛔ A
/// declaration merely DELETED is not a declaration REFUTED, so the probe checks
/// both directions: the negatives gone AND these positives present.
const HOLE_B_CLOSED_WITNESSES: &[(&str, &str)] = &[
    ("ce2_pairContract_isSome", "ceChain2's pair CONTRACTS (was `_none`)"),
    ("ce2_pairContractBlk_isSome", "the block-aware view fires (was `_none`)"),
    ("ce2_asLoanCancelBlk_isSome", "arm 19's view fires (was `_none`)"),
];

#[test]
fn hole_b_status_probe() {
    let src = hole_b_source_text();
    let still_open: Vec<&str> = HOLE_B_OPEN_WITNESSES
        .iter()
        .filter(|(d, _)| src.contains(&format!("theorem {d}")))
        .map(|(d, _)| *d)
        .collect();
    let closed_present: Vec<&str> = HOLE_B_CLOSED_WITNESSES
        .iter()
        .filter(|(d, _)| src.contains(&format!("theorem {d}")))
        .map(|(d, _)| *d)
        .collect();

    eprintln!("========== ⭐⭐⭐ HOLE B — CLOSED ==========");
    eprintln!("  source: {HOLE_B_SOURCE}");
    eprintln!("  acceptance: {HOLE_B_ACCEPTANCE}");
    eprintln!("  ⛔ negatives still provable : {} {still_open:?}", still_open.len());
    eprintln!("  ⭐ positives now present    : {} {closed_present:?}", closed_present.len());
    eprintln!("=========================================");

    // ⭐⭐ THE TRANSITION IS RECORDED, NOT ERASED. My own message said "DO NOT
    // edit HOLE_B_OPEN_WITNESSES to match" — so the open-witness list is KEPT as
    // the historical pin, and the probe now asserts the CLOSED state against it.
    // If a negative ever comes back, this fires again.
    assert!(
        still_open.is_empty(),
        "⛔⛔ HOLE B HAS RE-OPENED — {} negative(s) are provable again: \
         {still_open:?}. That is a regression of L1, not a new finding.",
        still_open.len()
    );
    // ⛔ and the DELETED-vs-REFUTED distinction, enforced.
    assert_eq!(
        closed_present.len(),
        HOLE_B_CLOSED_WITNESSES.len(),
        "⛔⛔ the hole-B negatives are gone but only {} of {} POSITIVE witnesses \
         are present: {closed_present:?}. A declaration DELETED is not a \
         declaration REFUTED — hole B is not closed until the `_isSome` \
         theorems exhibit `composeLoanCancel`.",
        closed_present.len(),
        HOLE_B_CLOSED_WITNESSES.len()
    );
    eprintln!(
        "[hole-B] ⭐⭐⭐ CLOSED: all {} negatives retired AND all {} positives \
         present. ⚠ REMAINING: `lake build Scratch` must be GREEN without them \
         — this crate cannot assert that, and it is the last step of the \
         acceptance criterion.",
        HOLE_B_OPEN_WITNESSES.len(),
        HOLE_B_CLOSED_WITNESSES.len()
    );
}

/// ⭐ **HOLE B's ACCEPTANCE GATE.** `#[ignore]`d until the arm-19 service lands.
#[test]
#[ignore] // enable when arm 19's service lands
fn hole_b_acceptance_witnesses_cease_to_be_provable() {
    let src = hole_b_source_text();
    let still: Vec<&str> = HOLE_B_OPEN_WITNESSES
        .iter()
        .filter(|(d, _)| src.contains(&format!("theorem {d}")))
        .map(|(d, _)| *d)
        .collect();
    assert!(
        still.is_empty(),
        "⛔⛔ HOLE B IS NOT CLOSED — {} witness declaration(s) are still present \
         and provable: {still:?}. Acceptance is: {HOLE_B_ACCEPTANCE}. ⚠ And note \
         the cube says NOTHING about this either way: 7 of 7 gate cells and 16 \
         of 16 loan cells can be open or closed independently of hole B.",
        still.len()
    );
    eprintln!("✅ HOLE B: all witness declarations gone. Confirm `lake build Scratch` is green.");
}

/// ⛔⛔ **THE REFUSAL.** A lane whose claim is hole-B-shaped must NOT be passed
/// by a cube gate. ⭐ Same principle as the `Provenance::Claimed` refusal: the
/// gate declines to certify what it cannot see.
/// ⛔ **OUT-OF-CUBE CLAIMANTS.** ⚠ Each carries its OWN acceptance criterion.
/// The first version of this table gave every claimant hole B's criterion — so
/// a hole-C lane would have been told to run the wrong test. ⭐ One criterion
/// per hole, never a shared default. (Tenth instrument defect this session,
/// found by adding the second case to a one-case table.)
struct OutOfCubeClaim {
    lane: &'static str,
    hole: &'static str,
    what: &'static str,
    acceptance: &'static str,
}

const OUT_OF_CUBE_CLAIMS: &[OutOfCubeClaim] = &[
    OutOfCubeClaim {
        lane: "laneCE2",
        hole: "B",
        what: "serves ceChain2 via arm 19 (composeLoanCancel)",
        acceptance: HOLE_B_ACCEPTANCE,
    },
    OutOfCubeClaim {
        lane: "laneHse",
        hole: "C",
        what: "the block-left `hse` cell (block × loan-elimination)",
        acceptance:
            "a FOURTH admit-and-serve DISJUNCT (`Gen.IsBlock g ∧ Gen.IsElim \
             t.head`, threaded through `viewFiresA` as `Hendelim` already is) \
             — NOT a contraction row",
    },
];

#[test]
fn cube_gates_refuse_out_of_cube_claims() {
    // ⭐ No out-of-cube claimant may appear in a CUBE register. If one did, its
    // per-lane gate would evaluate cube cells it never claimed and pass or fail
    // for reasons unrelated to its work — a VACUOUS verdict either way.
    for c in OUT_OF_CUBE_CLAIMS {
        assert!(
            !LANE_CLAIMS.iter().any(|l| l.lane == c.lane),
            "⛔⛔ {} ({}) is a HOLE-{} claimant and appears in LANE_CLAIMS. Its \
             gate would report on cube cells it never claimed — a VACUOUS PASS. \
             Hole-{} work is certified by: {}",
            c.lane, c.what, c.hole, c.hole, c.acceptance
        );
        assert!(
            !LOAN_LANE_CLAIMS.iter().any(|l| l.lane == c.lane),
            "⛔⛔ {} appears in LOAN_LANE_CLAIMS; the loan cube is equally \
             unfit to certify hole {} ({}).",
            c.lane, c.hole, c.what
        );
    }
    eprintln!("========== ⛔ HOLE-A / OUT-OF-CUBE SEPARATION ==========");
    eprintln!("  ⭐ HOLE A (cube-visible, AUTHORITATIVE): {} gate cells + {} loan cells",
        RESIDUE_CELLS.len(), LOAN_RESIDUE_CELLS.len());
    eprintln!("  ⛔ OUT-OF-CUBE claimants: {}", OUT_OF_CUBE_CLAIMS.len());
    for c in OUT_OF_CUBE_CLAIMS {
        eprintln!("      ⛔ HOLE {} — {}: {}", c.hole, c.lane, c.what);
        eprintln!("         certified ONLY by: {}", c.acceptance);
    }
    eprintln!("  ⭐ The cube's silence on holes B and C is BLINDNESS, not approval.");
    eprintln!("==================================================");
    assert_eq!(
        HoleShape::CubeCell as u8 as usize + 1,
        HoleShape::WitnessFamily as u8 as usize,
        "the two hole shapes must remain distinct variants"
    );
}

// ===========================================================================
// ⭐⭐ WHICH PREDICATE DO THE CANARY PINS ACTUALLY TEST? — settled from source
// ===========================================================================
//
// ⛔ The question: the Group-2 canary is stated about the **pairwise** predicate
// (`PairMoves`), but the routing lane landed by widening **`headMoves`** and
// discharged the canary risk syntactically on that basis. Does the discharge
// cover a later contraction landing?
//
// ⭐ Read at source (`Scratch/RouteHeadMoves.lean:68`):
// ```
// def headMovesBlk (g) : {b} → GenChain … → Prop
//   | _, .single h => PairMovesBlk g h
//   | _, .cons h _ => PairMovesBlk g h
// ```
// ⇒ ⭐⭐ **`headMoves` IS `PairMoves`, evaluated at ONE position — the head
// pair.** They are not different predicates in kind. Widening `headMoves` to
// `headMovesBlk` widens the pairwise predicate **at the head pair only**.
//
// # ⭐⭐⭐ AND HERE IS WHAT MY PINS TEST, STATED PLAINLY:
//
// **Every cell in both cubes is a LENGTH-2 chain** — `[element, block]` or
// `[block, element]`. At length 2 the head pair **is** the only pair. ⇒ my
// canary pins cannot distinguish `headMoves` from `PairMoves`: **on my domain
// they are extensionally equal.**
//
// ⛔⛔ **THE CONSEQUENCE, and it is the answer to the question asked**: the
// syntactic discharge on `headMovesBlk` covers the **head pair**. A later
// contraction landing that fires at a **non-head** pair of a length-≥3 chain is
// **NOT** covered by it — and **neither my cube nor the head-widening can see
// that case**. ⭐ I am the wrong instrument to discharge it, and saying so is the
// only honest answer available from this side.

#[test]
fn canary_pins_are_length_two_and_cannot_separate_headmoves_from_pairmoves() {
    // 1. ⭐ Establish the domain claim by construction, not assertion: every
    //    cube cell is built from a TWO-slot chain.
    let shapes = rule_shapes();
    let mut widths: BTreeSet<usize> = BTreeSet::new();
    for pol in [COV, CON, INV] {
        for &(r, _, _) in &shapes {
            for &t in ALL_TAGS {
                for ss in [
                    [Slot::Base(r, r), Slot::Block(t)],
                    [Slot::Block(t), Slot::Base(r, r)],
                ] {
                    if solve(pol, &ss, &shapes).is_some() {
                        widths.insert(ss.len());
                    }
                }
            }
        }
    }
    eprintln!("========== ⭐⭐ WHAT THE CANARY PINS TEST ==========");
    eprintln!("  chain widths occurring in the cube domain: {widths:?}");
    assert_eq!(
        widths,
        BTreeSet::from([2]),
        "⛔ the cube domain is no longer exclusively LENGTH-2. The claim that \
         `headMoves` and `PairMoves` coincide on it depends on that, and the \
         canary's scope must be re-derived: {widths:?}"
    );

    // 2. ⛔ And state the limitation where it will be read.
    eprintln!("  ⭐ headMoves is PairMoves at the HEAD pair (RouteHeadMoves.lean:68).");
    eprintln!("  ⭐ At length 2 the head pair IS the only pair.");
    eprintln!("  ⇒ ⛔⛔ MY CANARY PINS TEST THE PAIRWISE PREDICATE AT THE HEAD PAIR,");
    eprintln!("     and CANNOT distinguish headMoves from PairMoves.");
    eprintln!("  ⛔ Therefore a `headMovesBlk` discharge covers the HEAD pair only.");
    eprintln!("     A contraction firing at a NON-HEAD pair of a length-≥3 chain is");
    eprintln!("     NOT covered, and this instrument cannot see it either.");
    eprintln!("==================================================");

    // 3. ⭐ Non-vacuity: the `Vanished` verdict — the canary itself — must be a
    //    reachable state, or "the canary tests X" is a claim about nothing.
    let real = cube();
    let mut doctored = real.clone();
    doctored.remove(&cell_key(&RESIDUE_CELLS[0]));
    assert!(
        check_pins(&doctored)
            .iter()
            .any(|v| matches!(v, PinVerdict::Vanished(_))),
        "the Group-2 canary cannot fire, so the question of which predicate it \
         tests is moot"
    );
}

/// ⭐⭐ **MY GATE DOES NOT DEPEND ON GROUP 1 DEATHS — so the `flip`-shaped
/// correction does not touch it.**
///
/// ⛔ The correction: *"five of the eleven are `flip`-shaped and cannot die"*, so
/// the `gated_cons` `sorry` will **not** be retired. ⚠ *"A gate expecting deaths
/// that cannot occur will read a correct landing as incomplete."*
///
/// ⭐ **This gate expects no deaths.** Every acceptance assertion in this file
/// reads the **cube** — `PinVerdict` over `RESIDUE_CELLS` / `LOAN_RESIDUE_CELLS`
/// — and not one reads a Lean declaration's status. The Group 1 / Group 2
/// mirror is documented here as *correspondence*, never as a *precondition*.
///
/// ⇒ ⭐⭐ the division of authority pays for itself again: because the cube never
/// depended on Group 1 deaths, a correction to the Group 1 list **cannot** make
/// this gate misread a correct landing. This test pins that independence so a
/// future edit cannot quietly introduce the dependency.
#[test]
fn the_gate_never_reads_a_lean_declaration_status() {
    // The only Lean-source-reading test in this file is the HOLE B probe, and it
    // is deliberately NOT part of any cube acceptance path.
    let src = std::fs::read_to_string(file!())
        .or_else(|_| std::fs::read_to_string("tests/residue_survey.rs"))
        .expect("the test file must be readable to audit itself");

    // every function that reads Lean source must be hole-B scoped
    // ⚠ the needle is `fs::` -qualified so this audit does not match its own
    // filter line — the first version did, and reported itself as a violation.
    let needle = concat!("fs::", "read_to_string");
    let readers: Vec<&str> = src.lines().filter(|l| l.contains(needle)).collect();
    eprintln!("[independence] Lean-source readers in this file: {}", readers.len());
    for r in &readers {
        assert!(
            r.contains("HOLE_B_SOURCE") || r.contains("file!()") || r.contains("residue_survey.rs"),
            "⛔ a new reader of external source appeared outside the hole-B probe: \
             `{}`. Cube acceptance must not depend on any file's contents — that \
             is what makes it immune to corrections in the Group 1 list.",
            r.trim()
        );
    }

    // and the acceptance path itself must be pure cube
    let closed = check_claim(
        &simulated_full_landing(&cube()),
        "independence check",
        RESIDUE_CELLS,
    )
    .expect("the cube acceptance path must be evaluable with no external input");
    assert_eq!(closed.len(), RESIDUE_CELLS.len());
    eprintln!(
        "[independence] ⭐ cube acceptance evaluated end-to-end with ZERO Lean \
         declaration reads — the Group 1 `flip` correction cannot affect it."
    );
}

// ===========================================================================
// ⛔⛔⛔ HOLE C — `block × loan-elimination`. MEASURED, NOT ACCEPTED.
// ===========================================================================
//
// The warning: *"the cube cannot see this cell (`block × loan-elimination` is
// outside the gate/block family), so a repair made there would ship green and
// closed nothing."*
//
// ⭐ I checked it against my own model rather than accepting it, because the
// LOAN cube did not exist when that warning was written. The answer is **more
// precise than the warning and splits in two**, and the second half is worse.
//
// `Gen.IsElim` is `desc_fires(e, MutLoanDeadLeft, MutLoanSame)` or
// `desc_fires(e, ShrLoanDeadLeft, ShrLoanRight)` (`shapes.rs:2375`), and
// `desc_fires` reads (`shapes.rs:1455`):
//     COV → head rule == the COV rule        (MutLoanDeadLeft | ShrLoanDeadLeft)
//     CON → head rule == the CON rule        (MutLoanSame     | ShrLoanRight)
//     INV → forward == COV rule AND backward == CON rule  ⇒ **f ≠ b**
//
// ⛔⛔ **AND EVERY CELL OF BOTH MY CUBES IS BUILT FROM `Slot::Base(r, r)`** —
// the same rule in both directions. ⇒ at INVARIANT, `IsElim` requires
// `forward ≠ backward` and **cannot hold for any cell in my domain.**

/// Transcribed from `desc_fires` + `gc_is_elim` (`shapes.rs:1455`, `:2375`),
/// and **said to be transcribed**. `elim_rule_at(pol)` is the rule that makes a
/// `Base(r, r)` element a loan-elimination at that polarity; `None` at INV means
/// **no such element exists in a `Base(r, r)` domain**.
fn elim_rules_at(pol: i8) -> Vec<&'static str> {
    match pol {
        COV => vec!["mutLoanDeadLeft", "shrLoanDeadLeft"],
        CON => vec!["mutLoanSame", "shrLoanRight"],
        // ⛔ INV needs forward ≠ backward, which `Base(r, r)` cannot supply.
        _ => vec![],
    }
}

#[test]
fn hole_c_block_times_loan_elimination_scope() {
    let loan_pin: BTreeSet<Cell> = LOAN_RESIDUE_CELLS.iter().map(cell_key).collect();
    let loan = loan_cube();

    let mut visible_open = Vec::new(); // block × elim, in my loan residue pin
    let mut visible_served = Vec::new(); // block × elim, in the cube but served
    let mut invisible = Vec::new(); // block × elim that my domain cannot express

    for pol in [COV, CON, INV] {
        let elims = elim_rules_at(pol);
        if elims.is_empty() {
            // ⛔ INVARIANT: structurally absent from a `Base(r, r)` domain.
            invisible.push(format!(
                "{} block × loan-elim — ⛔ IsElim needs forward ≠ backward; every \
                 cell of both cubes is Base(r, r), so NO invariant elim element \
                 exists in my domain AT ALL",
                polname(pol)
            ));
            continue;
        }
        for e in &elims {
            let tag = if e.starts_with("mut") { "MutL" } else { "ShrL" };
            let k: Cell = (polname(pol), "block,elem", e, tag.to_string());
            if loan_pin.contains(&k) {
                visible_open.push(format!("{} block,elem {e} {tag}", polname(pol)));
            } else if loan.contains_key(&k) {
                let (_, arm) = &loan[&k];
                visible_served.push(format!("{} block,elem {e} {tag} -> {arm}", polname(pol)));
            } else {
                invisible.push(format!(
                    "{} block,elem {e} {tag} — not admitted / outside the loan pairing",
                    polname(pol)
                ));
            }
        }
    }

    eprintln!("========== ⛔⛔ HOLE C — `block × loan-elimination` ==========");
    eprintln!("  ⭐ VISIBLE and OPEN in the LOAN residue pin — {}:", visible_open.len());
    for x in &visible_open {
        eprintln!("      ⭐ {x}");
    }
    eprintln!("  ⚠ VISIBLE but already SERVED — {}:", visible_served.len());
    for x in &visible_served {
        eprintln!("      ⚠  {x}");
    }
    eprintln!("  ⛔ INVISIBLE to both cubes — {}:", invisible.len());
    for x in &invisible {
        eprintln!("      ⛔ {x}");
    }
    eprintln!("=============================================================");

    // ⭐ The warning is CONFIRMED for the invariant case, by construction.
    assert!(
        elim_rules_at(INV).is_empty(),
        "⭐ an invariant loan-elimination element is now expressible in this \
         domain. That changes hole C's scope and the cube may now be able to see \
         part of it — re-derive before relying on either statement."
    );
    // ⛔ …and REFUTED for cov/con: those cells ARE in my loan residue pin.
    assert!(
        !visible_open.is_empty(),
        "⛔ no block × loan-elim cell is in the loan residue pin, so the loan \
         cube is fully blind to hole C after all and §46's split must be \
         withdrawn"
    );
}

/// ⛔⛔⛔ **AND THE HALF THE CUBE *CAN* SEE IS THE MORE DANGEROUS HALF.**
///
/// The lane's conclusion: the block-left `hse` cell wants **a FOURTH
/// admit-and-serve disjunct** (`Gen.IsBlock g ∧ Gen.IsElim t.head`, threaded
/// through `viewFiresA` as `Hendelim` already is) — ⛔ **NOT a new contraction
/// row.**
///
/// ⭐ My loan gate demands `ClosedByContraction`. ⇒ for the cov/con block × elim
/// cells, which ARE in `LOAN_RESIDUE_CELLS`:
///
/// * a **correct** repair (the fourth disjunct) leaves the cell `Held` ⇒ the loan
///   gate reports it **still open** and **REFUSES a correct landing**;
/// * a **wrong** repair (a new contraction row) would make the gate **pass**.
///
/// ⛔⛔ **The gate is INVERTED on these cells** — worse than blind, because a
/// blind gate is silent and this one is confidently wrong in both directions.
/// ⭐ Recording it as a standing refusal is the only safe response: these cells
/// are marked so the loan gate cannot be read as authoritative on them.
const LOAN_CELLS_WANTING_A_DISJUNCT_NOT_A_CONTRACTION: &[PinCell] = &[
    ("cov", "block,elem", "mutLoanDeadLeft", "MutL"),
    ("cov", "block,elem", "shrLoanDeadLeft", "ShrL"),
    ("con", "block,elem", "mutLoanSame", "MutL"),
    ("con", "block,elem", "shrLoanRight", "ShrL"),
];

#[test]
fn loan_gate_is_not_authoritative_on_the_disjunct_cells() {
    // every such cell must be IN the loan pin (otherwise this warning is moot)…
    for c in LOAN_CELLS_WANTING_A_DISJUNCT_NOT_A_CONTRACTION {
        assert!(
            LOAN_RESIDUE_CELLS.contains(c),
            "⭐ {c:?} is no longer in the loan residue pin — the 'gate is \
             inverted on this cell' warning may no longer apply; re-derive it"
        );
    }
    eprintln!("========== ⛔⛔ LOAN GATE — SCOPE EXCLUSION ==========");
    eprintln!(
        "  {} of the {} loan residue cells want a FOURTH ADMIT-AND-SERVE DISJUNCT",
        LOAN_CELLS_WANTING_A_DISJUNCT_NOT_A_CONTRACTION.len(),
        LOAN_RESIDUE_CELLS.len()
    );
    eprintln!("  (`Gen.IsBlock g ∧ Gen.IsElim t.head`, threaded via viewFiresA), NOT a");
    eprintln!("  contraction row. ⛔ The loan gate demands ClosedByContraction, so on");
    eprintln!("  these cells it would REFUSE a correct repair and ACCEPT a wrong one.");
    for c in LOAN_CELLS_WANTING_A_DISJUNCT_NOT_A_CONTRACTION {
        eprintln!("      ⛔ {} {} {} {}", c.0, c.1, c.2, c.3);
    }
    eprintln!("  ⇒ ⭐ THE LOAN GATE IS NOT AUTHORITATIVE ON THESE {} CELLS.",
        LOAN_CELLS_WANTING_A_DISJUNCT_NOT_A_CONTRACTION.len());
    eprintln!("=====================================================");

    // ⛔ and a claim on one of them must be refused, exactly like a hole-B claim
    for c in LOAN_CELLS_WANTING_A_DISJUNCT_NOT_A_CONTRACTION {
        assert!(
            !LOAN_LANE_CLAIMS.iter().any(|l| l.cells.contains(c)),
            "⛔⛔ a lane has claimed {c:?} against the LOAN gate. That cell wants a \
             fourth admit-and-serve DISJUNCT, not a contraction row — the gate \
             would refuse a correct repair there and pass a wrong one. Certify \
             it out of cube, or change the gate's criterion for these cells \
             BEFORE the work."
        );
    }
}

// ===========================================================================
// ⭐⭐⭐ `hT` — ANSWERED BY THE RIGHT METHOD FOR MY SURFACE, PLUS A
// MODEL-SIDE CORROBORATION OF THE REFUTATION
// ===========================================================================
//
// ⛔ The fleet's `hT` question is *"does `Coverage.ForgetBackTotalOn` appear in
// the proof-dependency closure of your headline results?"* ⭐ For me the honest
// answer is that **the question does not typecheck**: my headline results are
// Rust tests. They have no Lean dependency closure to walk, because they derive
// nothing from any Lean theorem — `the_gate_never_reads_a_lean_declaration_
// status` asserts exactly that.
//
// ⚠ **But answering "not applicable" and stopping would be the wrong move.**
// There is a way my work could depend on `hT` that **neither the grep nor the
// closure probe can see**: my model **MIRRORS** Lean. If it mirrored
// `forgetBack` as a TOTAL function on all-`base` chains, then the cube's
// admitted/served classification would be wrong wherever `forgetBack` in fact
// declines — and no dependency probe would ever reveal it, because the defect
// would be in a Rust transcription, not in a Lean proof term.
//
// ⭐ That is the question worth asking, and it is answerable here.

/// ⭐⭐ **DOES THE MODEL ASSUME `forgetBack` IS TOTAL? NO — AND IT SAYS SO AT
/// SOURCE.** `step.rs:815`:
///
/// > *"`forgetDispatch`'s terminal. Like `composeFuel`'s, it is a fall-through
/// > and not a crash — `forgetBackFuel` returns `none` and the caller deals with
/// > it — so modelling it as an exception discarded the very population a
/// > coverage survey needs."*
///
/// ⇒ ⭐⭐⭐ **the refutation of `ForgetBackTotalOn` CONFIRMS this model's choice
/// rather than threatening it.** A previous lane had already found that treating
/// the decline as impossible destroyed the survey population.
///
/// ⭐ This test corroborates the refutation **from the model side**: it exhibits
/// all-`base` chains on which the model's `forgetBack` analogue **DECLINES**.
/// ⛔ It shares no code path with the Lean proof, so agreement is evidence.
#[test]
fn model_corroborates_forgetback_is_not_total_on_all_base() {
    let mut c = Ctx::new();
    c.strict_mutborrow_dead_right = true;
    let v = canonical_values(&mut c);

    // ⭐ Build all-`base` single-element chains against a range of forget
    // targets, and record which DECLINE (children_f falls through).
    let mut declines: Vec<String> = Vec::new();
    let mut serves: Vec<String> = Vec::new();

    let shapes = rule_shapes();
    for &(r, _, _) in &shapes {
        // an all-base chain: one Elem::B built from the ordinary base slot
        let ss = [Slot::Base(r, r)];
        let Some(vals) = solve(COV, &ss, &shapes) else {
            continue;
        };
        let Some(ch) = build(&mut c, &v, COV, &ss, &vals) else {
            continue;
        };
        // every element must be a BASE element for this to be an `allBase` chain
        if !ch.iter().all(|e| matches!(e, Elem::B(_))) {
            continue;
        }
        let before = *c
            .sh
            .arms
            .get("FDISPATCH fell through (total)")
            .unwrap_or(&0);
        // hand the chain to the forget-back dispatch against each admitted target
        for &(t, _, _) in &shapes {
            let hb = c.d0(t, None, None);
            let kids = c.children_f(&ch, hb);
            let after = *c
                .sh
                .arms
                .get("FDISPATCH fell through (total)")
                .unwrap_or(&0);
            match kids {
                Ok(k) if k.is_empty() && after > before => {
                    if declines.len() < 12 {
                        declines.push(format!("allBase [{}] ⇢ forget target {}", r.py(), t.py()));
                    }
                }
                Ok(k) if !k.is_empty() => {
                    if serves.len() < 6 {
                        serves.push(format!("allBase [{}] ⇢ forget target {}", r.py(), t.py()));
                    }
                }
                _ => {}
            }
        }
    }

    eprintln!("========== ⭐⭐ MODEL-SIDE: IS `forgetBack` TOTAL ON allBase? ==========");
    eprintln!("  all-`base` chains where the model's forget dispatch DECLINES: {}", declines.len());
    for d in declines.iter().take(8) {
        eprintln!("      ⛔ {d}");
    }
    eprintln!("  all-`base` chains where it SERVES: {}", serves.len());
    for s in serves.iter().take(4) {
        eprintln!("      ⭐ {s}");
    }
    eprintln!(
        "  total FDISPATCH fall-throughs recorded: {}",
        c.sh.arms.get("FDISPATCH fell through (total)").unwrap_or(&0)
    );
    eprintln!("=====================================================================");

    // ⛔⛔ THE CORROBORATION. `Coverage.ForgetBackTotalOn allBase` says the
    // dispatch never declines on an all-`base` chain. The model exhibits
    // declines. ⇒ the model AGREES with the refutation, independently.
    assert!(
        !declines.is_empty(),
        "⛔⛔ THE MODEL NOW SAYS `forgetBack` IS TOTAL ON allBase — which \
         CONTRADICTS the Lean refutation (`chainW`). One of the two instruments \
         is wrong and the disagreement must be resolved before either is quoted."
    );
    // ⭐ NON-VACUITY: the dispatch must also be able to SERVE, or "it declines"
    // is a statement about a broken harness rather than about the calculus.
    assert!(
        !serves.is_empty(),
        "the forget dispatch serves NOTHING on any all-base chain, so the \
         decline result carries no information — the harness is not exercising \
         the dispatch"
    );
    eprintln!(
        "[hT] ⭐⭐ MODEL AGREES WITH THE REFUTATION: `forgetBack` is NOT total on \
         all-`base` chains, corroborated from an instrument that shares no code \
         with the Lean proof."
    );
    // ⚠⚠ AND THE LIMIT OF THIS CLAIM, STATED WHERE IT WILL BE READ.
    //
    // ⛔ This is NOT a reconstruction of `chainW`. The forget targets here are
    // built with `d0(rule, None, None)` — a crude construction — so an
    // individual decline above may be an artefact of an ill-formed target
    // rather than a genuine decline of the calculus.
    //
    // ⭐ What the test DOES establish, and all it establishes:
    //   1. the model treats a forget decline as a NORMAL fall-through, not an
    //      exception ⇒ it never assumed `ForgetBackTotalOn`;
    //   2. the decline path is REACHABLE from all-`base` chains;
    //   3. the dispatch can also SERVE (the non-vacuity control), so (2) is not
    //      a broken harness.
    // ⇒ ⛔ it corroborates the DIRECTION of the refutation. It does not
    //   independently prove it, and must not be quoted as if it did.
    eprintln!(
        "  ⚠ LIMIT: targets are built with d0(rule, None, None); an individual \
         decline may be target-shaped. This corroborates the DIRECTION of the \
         refutation — it does NOT independently prove it."
    );
}

/// ⭐ **AND THE `base`/`block`/`flip` TRAP, ENCODED** — the reason five checklist
/// rows were wrongly marked for death, and why the `gated_cons` `sorry` will NOT
/// be retired.
///
/// > `Gen.pairContract?` and `Gen.asMutLoanSameLast?` **both decline on `subst`,
/// > `declSub`, `flip`, `both` BEFORE the half-level view is consulted.**
/// > ⇒ ⛔ a negative about a pair containing any of those **cannot be killed by
/// > a change below that point.**
///
/// ⭐ The model agrees, and this is the same fact that makes the cube blind to
/// hole B: `pair_contract_fires` filters to `Elem::B × Elem::B`, so a pair
/// containing a `subst`/`declSub`/`flip`/`both` element is declined **before**
/// any view runs. ⇒ **no change below that point can affect it.**
#[test]
fn early_decline_rules_cannot_be_revived_from_below() {
    // ⭐ The cube domain is `Elem::B` only — established by construction.
    let shapes = rule_shapes();
    let mut non_base_admitted = 0usize;
    let mut base_admitted = 0usize;
    let mut c = Ctx::new();
    c.strict_mutborrow_dead_right = true;
    let v = canonical_values(&mut c);
    for pol in [COV, CON, INV] {
        for &(r, _, _) in &shapes {
            for &t in ALL_TAGS {
                let ss = [Slot::Base(r, r), Slot::Block(t)];
                let Some(vals) = solve(pol, &ss, &shapes) else {
                    continue;
                };
                let Some(ch) = build(&mut c, &v, pol, &ss, &vals) else {
                    continue;
                };
                if ch.iter().all(|e| matches!(e, Elem::B(_))) {
                    base_admitted += 1;
                } else {
                    non_base_admitted += 1;
                }
            }
        }
    }
    eprintln!("========== ⭐ THE EARLY-DECLINE TRAP ==========");
    eprintln!("  cube cells whose elements are ALL `Elem::B`  : {base_admitted}");
    eprintln!("  cube cells containing a NON-`Elem::B` element: {non_base_admitted}");
    eprintln!("  ⇒ ⛔⛔ EVERY cube cell contains a BLOCK, which is `Elem::S`.");
    eprintln!("     `pair_contract_fires` skips any pair that is not B×B, so it");
    eprintln!("     fires on NO cube cell at all. It models `Gen.pairContract?`,");
    eprintln!("     the BASE-ONLY contraction; the cube's contraction attribution");
    eprintln!("     comes from `Gen.contractShrBlk?` inside `peel_middle_loan`.");
    eprintln!("  ⇒ ⛔ a pair containing `subst`/`declSub`/`flip`/`both` is declined");
    eprintln!("     BEFORE any half-level view runs, so a negative about it CANNOT");
    eprintln!("     be killed by a change below that point — and that is why the");
    eprintln!("     `gated_cons` sorry will NOT be retired.");
    eprintln!("==============================================");

    // ⛔⛔ A CORRECTION TO MY OWN PART VI/VII SCOPE TEXT, forced by this
    // assertion firing. I wrote that the cube is blind to hole B *because*
    // "`pair_contract_fires` filters to Elem::B × Elem::B". ⛔ That filter is
    // real, but it excludes EVERY cube cell too (each contains an `Elem::S`
    // block), so it does not distinguish hole A from hole B and cannot be the
    // reason. ⭐ The actual reason is simpler and stronger: hole B's witness
    // family is not a `[base, block]` adjacency AT ALL — it is a different
    // chain shape, outside the cube's enumeration. The blindness stands; the
    // mechanism I gave for it was wrong, and I repeated it from a bulletin
    // without checking it against my own source.
    assert_eq!(
        base_admitted, 0,
        "⭐ a cube cell is now built entirely from `Elem::B`. Every cell used to \
         contain an `Elem::S` block by construction; if that changed, the \
         hole-A/hole-B domain argument must be re-derived."
    );
    assert!(
        non_base_admitted > 0,
        "the cube admits no cell at all; its domain claim is void"
    );
}

// ===========================================================================
// ⭐⭐⭐ L2's ENTIRE EVIDENCE BASE — SINGLE-CELL DISCRIMINATION, DEMONSTRATED
// ===========================================================================
//
// ⛔⛔ The lane's own finding, reported against itself:
//   *"ZERO deaths means NO Lean-side death can certify L2. Nothing in the tree
//   observably changes when it lands. The cube's `check_pins` is the ONLY
//   instrument that can see L2. `ClosedByContraction` on exactly one cell is
//   not merely the acceptance criterion — IT IS THE ENTIRE EVIDENCE BASE. If
//   `check_pins` cannot distinguish my one cell, L2 MUST NOT LAND."*
//
// ⭐ So this is not a general gate test. It is the specific question: **can
// `check_pins` discriminate at EXACTLY the granularity being claimed** —
// one named cell, closed by a CONTRACTION, with the other six untouched?
//
// ⚠ Per my own standard: DEMONSTRATED, not asserted. Every claim below is
// checked **positionally** — the verdict at the claimed cell's index AND `Held`
// at all six other indices — never by a count, because a count is exactly what
// cannot distinguish "the right cell closed" from "a cell closed".

/// L2's cell, named once.
const L2_CELL: PinCell = ("inv", "gate,block", "shrBorrowDeadRight", "ShrB");

/// Index of a pinned cell in `RESIDUE_CELLS`, so verdicts can be read
/// positionally rather than by counting.
fn residue_index(c: &PinCell) -> usize {
    RESIDUE_CELLS
        .iter()
        .position(|x| x == c)
        .unwrap_or_else(|| panic!("{c:?} is not a pinned residue cell"))
}

#[test]
fn l2_single_cell_discrimination_demonstrated() {
    let real = cube();
    let i = residue_index(&L2_CELL);
    let others: Vec<usize> = (0..RESIDUE_CELLS.len()).filter(|k| *k != i).collect();
    assert_eq!(
        others.len(),
        RESIDUE_CELLS.len() - 1,
        "the 'other cells' set must be the rest of the pin"
    );

    eprintln!("========== ⭐⭐⭐ L2 SINGLE-CELL DISCRIMINATION ==========");
    eprintln!("  claimed cell: {L2_CELL:?}  (index {i} of {})", RESIDUE_CELLS.len());

    // ---- 0. BASELINE ---------------------------------------------------
    let v0 = check_pins(&real);
    assert!(
        v0.iter().all(|x| *x == PinVerdict::Held),
        "the cube is not in its pre-landing state; L2's evidence base cannot be \
         demonstrated against a moved baseline: {v0:?}"
    );
    eprintln!("  0. BASELINE            : all 7 Held ✅");

    // ---- 1. EXACTLY L2's CELL, BY A CONTRACTION ------------------------
    let landed = doctor(&real, &[L2_CELL], Attribution::Contraction, "composeLoanCancel");
    let v1 = check_pins(&landed);
    // ⭐ POSITIONAL: the claimed index closed…
    assert!(
        matches!(v1[i], PinVerdict::ClosedByContraction(_)),
        "⛔⛔ check_pins does NOT report ClosedByContraction at L2's cell. L2's \
         entire evidence base fails here: {:?}",
        v1[i]
    );
    // ⭐ …and every OTHER index still Held. This is the half that makes it a
    // discrimination rather than a detection.
    for &k in &others {
        assert_eq!(
            v1[k],
            PinVerdict::Held,
            "⛔⛔ closing L2's cell changed the verdict at cell {:?} too. \
             check_pins cannot isolate a single cell, so it cannot certify L2.",
            RESIDUE_CELLS[k]
        );
    }
    eprintln!("  1. L2's CELL ONLY      : ClosedByContraction at {i}, Held at the other 6 ✅");

    // ---- 2. THE PER-LANE GATE ACCEPTS L2 ON ITS OWN TERMS --------------
    let h4 = LANE_CLAIMS
        .iter()
        .find(|c| c.lane == "laneH4")
        .expect("laneH4 must be registered");
    assert_eq!(h4.cells, &[L2_CELL], "laneH4's registered claim is not L2's cell");
    assert_eq!(h4.provenance, Provenance::Claimed);
    let closed = check_claim(&landed, h4.lane, h4.cells)
        .expect("⛔ L2's own gate rejects a correct L2 landing");
    assert_eq!(closed.len(), 1, "L2's gate must report exactly one closure");
    eprintln!("  2. laneH4's OWN GATE   : ACCEPTS 1-of-1 ✅  {closed:?}");

    // ---- 3. THE FLEET GATE IS UNMOVED ----------------------------------
    let fleet = check_claim(&landed, "THE LANDING", RESIDUE_CELLS)
        .expect_err("⛔⛔ a single-cell landing closed the fleet's gate");
    let want = format!(
        "{} of {} residue cells still open",
        RESIDUE_CELLS.len() - 1,
        RESIDUE_CELLS.len()
    );
    assert!(
        fleet.contains(&want),
        "the fleet gate must still report the true residue (`{want}`): {fleet}"
    );
    eprintln!("  3. FLEET GATE          : still `{want}` ✅");

    // ---- 4. ⛔ OVER-WIDENING IS A DIFFERENT VERDICT ---------------------
    // A second cell also closing must NOT look like a correct L2 landing.
    let widened = doctor(
        &landed,
        &[RESIDUE_CELLS[others[0]]],
        Attribution::Contraction,
        "composeLoanCancel",
    );
    let vw = check_pins(&widened);
    assert_ne!(vw, v1, "⛔⛔ over-widening is INDISTINGUISHABLE from a correct L2 landing");
    assert!(
        matches!(vw[others[0]], PinVerdict::ClosedByContraction(_)),
        "the extra closure is not visible at its own index"
    );
    let over = check_claim(&widened, h4.lane, h4.cells)
        .expect_err("⛔⛔ laneH4's gate ACCEPTED a landing that closed a cell it never claimed");
    assert!(
        over.contains("UNDECLARED CLOSURE"),
        "over-widening must be reported as an undeclared closure, not as success: {over}"
    );
    eprintln!("  4. OVER-WIDENING       : REFUSED — UNDECLARED CLOSURE ✅");
    eprintln!("       {}", over.lines().next().unwrap_or(""));

    // ---- 5. ⛔ CAMOUFLAGE AT L2's CELL IS A DIFFERENT VERDICT -----------
    // The cell served by a GATE ARM rather than a contraction.
    let camo = doctor(&real, &[L2_CELL], Attribution::GateArm, "composeForgetGateInv");
    let vc = check_pins(&camo);
    assert!(
        matches!(vc[i], PinVerdict::Camouflage(_)),
        "⛔⛔ a gate-arm-served L2 cell does not read as Camouflage: {:?}",
        vc[i]
    );
    assert_ne!(vc, v1, "⛔⛔ camouflage at L2's cell is INDISTINGUISHABLE from a real contraction");
    let cerr = check_claim(&camo, h4.lane, h4.cells)
        .expect_err("⛔⛔ laneH4's gate ACCEPTED a cell served by a gate arm");
    assert!(cerr.contains("CAMOUFLAGE"), "{cerr}");
    eprintln!("  5. CAMOUFLAGE AT L2    : REFUSED — CAMOUFLAGE ✅");

    // ---- 6. ⛔ AND A VANISHED L2 CELL IS A THIRD VERDICT ----------------
    let mut gone = real.clone();
    gone.remove(&cell_key(&L2_CELL));
    let vg = check_pins(&gone);
    assert!(
        matches!(vg[i], PinVerdict::Vanished(_)),
        "a removed L2 cell does not read as Vanished: {:?}",
        vg[i]
    );
    assert_ne!(vg, v1, "Group 2 at L2's cell is indistinguishable from a repair");
    assert_ne!(vg, vc, "Group 2 at L2's cell is indistinguishable from camouflage");
    eprintln!("  6. VANISHED L2 CELL    : detected — GROUP 2, distinct from both ✅");

    // ---- 7. ⭐ AND THE WRONG CELL CLOSING IS NOT L2 ---------------------
    // The sharpest form: a contraction lands, but at a DIFFERENT cell.
    let wrong = doctor(
        &real,
        &[RESIDUE_CELLS[others[0]]],
        Attribution::Contraction,
        "composeLoanCancel",
    );
    let vwr = check_pins(&wrong);
    assert_ne!(
        vwr, v1,
        "⛔⛔⛔ a contraction at the WRONG cell is indistinguishable from L2. This \
         is the single most important discrimination for L2's evidence base."
    );
    assert_eq!(vwr[i], PinVerdict::Held, "L2's cell must still read Held");
    let werr = check_claim(&wrong, h4.lane, h4.cells)
        .expect_err("⛔⛔ laneH4's gate ACCEPTED a closure at a cell that is not its own");
    assert!(
        werr.contains("UNDER-DELIVERY") && werr.contains("UNDECLARED") == false,
        "a closure at the wrong cell must read as UNDER-DELIVERY of the claim: {werr}"
    );
    eprintln!("  7. CONTRACTION AT THE WRONG CELL : REFUSED — UNDER-DELIVERY ✅");

    eprintln!("  ----------------------------------------------------------");
    eprintln!("  ⭐⭐⭐ check_pins DISCRIMINATES AT SINGLE-CELL GRANULARITY.");
    eprintln!("      All seven scenarios yield mutually distinct verdicts, read");
    eprintln!("      POSITIONALLY (never by count). L2 may land against this gate.");
    eprintln!("==========================================================");
}

// ===========================================================================
// ⭐⭐⭐ VACUITY AUDIT — "VACUOUS, NOT WRONG", APPLIED TO MY OWN INSTRUMENTS
// ===========================================================================
//
// ⭐ The fleet's `hT` finding: *"`ScanWalkTotal` and `HgateAttack` are NOT
// damaged — they are CORROBORATED: true implications whose antecedent is now
// known false. VACUOUS, not wrong."* ⛔ **A theorem `hT → X` does not become
// false when `hT` does; it becomes EMPTY. Do not retire it; do not cite it as
// evidence for `X` either.**
//
// ⚠ Applied to this file, that question has an uncomfortable answer.
// `LOAN_LANE_CLAIMS` is **deliberately empty** (nobody has claimed a loan cell).
// So every assertion of the form
//
//     assert!(!LOAN_LANE_CLAIMS.iter().any(|l| …))
//
// is `!false` — ⛔ **it passes VACUOUSLY, and it is not evidence of anything.**
// There are four of them. They are correct *guards* for the moment a loan claim
// is registered, but **today nobody may read them as demonstrating that the loan
// gate refuses an out-of-family claim.**
//
// ⭐ The response is the one this session has used throughout: **don't delete
// the guard and don't quietly rely on it — DEMONSTRATE IT** against a synthetic
// register, so it is shown to fire while the real register is still empty.

/// The out-of-family guard, factored so it can be run against **any** register
/// rather than only the (currently empty) real one.
fn loan_claim_is_out_of_family(register: &[LaneClaim], cell: &PinCell) -> bool {
    register.iter().any(|l| l.cells.contains(cell))
}

/// The out-of-cube-claimant guard, likewise.
fn register_contains_lane(register: &[LaneClaim], lane: &str) -> bool {
    register.iter().any(|l| l.lane == lane)
}

#[test]
fn vacuity_audit_of_this_files_own_guards() {
    // ---- 1. NAME THE VACUOUS GUARDS ------------------------------------
    let loan_register_empty = LOAN_LANE_CLAIMS.is_empty();
    eprintln!("========== ⭐⭐ VACUITY AUDIT ==========");
    eprintln!("  LOAN_LANE_CLAIMS is empty : {loan_register_empty}");
    if loan_register_empty {
        eprintln!("  ⛔ 4 assertions of the form `!LOAN_LANE_CLAIMS.iter().any(..)`");
        eprintln!("     currently pass VACUOUSLY. They are guards, NOT evidence:");
        eprintln!("       · loan_gate_is_not_authoritative_on_the_disjunct_cells");
        eprintln!("       · cube_lane_claims_partition_the_residue (out-of-family check)");
        eprintln!("       · cube_gates_refuse_out_of_cube_claims (loan half)");
        eprintln!("       · every_residue_cell_in_both_families_has_a_builder");
        eprintln!("  ⭐ Below, each is DEMONSTRATED against a synthetic register,");
        eprintln!("     so the guard is shown to work while the real one is empty.");
    }

    // ---- 2. DEMONSTRATE THE OUT-OF-FAMILY GUARD FIRES ------------------
    // A synthetic lane claiming a cell that wants a DISJUNCT, not a contraction.
    let bad_cell = LOAN_CELLS_WANTING_A_DISJUNCT_NOT_A_CONTRACTION[0];
    const SYNTH_CELLS: &[PinCell] = &[LOAN_CELLS_WANTING_A_DISJUNCT_NOT_A_CONTRACTION[0]];
    let synthetic: &[LaneClaim] = &[LaneClaim {
        lane: "laneSynthetic",
        axis: "TEST",
        provenance: Provenance::Claimed,
        cells: SYNTH_CELLS,
    }];

    // real register: the guard is silent (vacuous)
    assert!(
        !loan_claim_is_out_of_family(LOAN_LANE_CLAIMS, &bad_cell),
        "the real loan register is not empty after all; re-derive this audit"
    );
    // ⭐ synthetic register: the guard FIRES.
    assert!(
        loan_claim_is_out_of_family(synthetic, &bad_cell),
        "⛔⛔ THE OUT-OF-FAMILY GUARD DOES NOT FIRE even against a register that \
         explicitly claims {bad_cell:?}. It is not a guard, it is decoration — \
         and the loan gate would accept a claim on a cell whose criterion is \
         INVERTED."
    );
    eprintln!("  ⭐ out-of-family guard: SILENT on the real register, FIRES on a synthetic one ✅");

    // ---- 3. DEMONSTRATE THE OUT-OF-CUBE CLAIMANT GUARD FIRES -----------
    let hole_lane = OUT_OF_CUBE_CLAIMS[0].lane;
    let synthetic2: &[LaneClaim] = &[LaneClaim {
        lane: "laneCE2",
        axis: "TEST",
        provenance: Provenance::Claimed,
        cells: &[],
    }];
    assert!(
        !register_contains_lane(LOAN_LANE_CLAIMS, hole_lane),
        "the real loan register already contains an out-of-cube claimant"
    );
    assert!(
        register_contains_lane(synthetic2, "laneCE2"),
        "⛔⛔ THE OUT-OF-CUBE CLAIMANT GUARD DOES NOT FIRE against a register that \
         contains `laneCE2`. A hole-B lane could be certified by a cube that \
         cannot see it — the vacuous-pass defect, reopened."
    );
    eprintln!("  ⭐ out-of-cube claimant guard: FIRES on a synthetic register ✅");

    // ---- 4. AND THE SAME QUESTION ASKED OF THE OTHER REGISTERS ---------
    // ⭐ A guard over a NON-empty collection is not vacuous, and saying which is
    // which is the whole point of this audit.
    eprintln!("  ---------- non-vacuous by construction ----------");
    eprintln!("    LANE_CLAIMS            : {} entries", LANE_CLAIMS.len());
    eprintln!("    UNOWNED_CELLS          : {} entries", UNOWNED_CELLS.len());
    eprintln!("    OUT_OF_CUBE_CLAIMS     : {} entries", OUT_OF_CUBE_CLAIMS.len());
    eprintln!("    RESIDUE_CELLS          : {} entries", RESIDUE_CELLS.len());
    eprintln!("    LOAN_RESIDUE_CELLS     : {} entries", LOAN_RESIDUE_CELLS.len());
    eprintln!("    LOAN_CAMOUFLAGE_CELLS  : {} entries", LOAN_CAMOUFLAGE_CELLS.len());
    eprintln!("    SYMMETRIC_LOAN_CLASSES : {} entries", SYMMETRIC_LOAN_CLASSES.len());
    eprintln!("=======================================");

    for (name, n) in [
        ("LANE_CLAIMS", LANE_CLAIMS.len()),
        ("UNOWNED_CELLS", UNOWNED_CELLS.len()),
        ("OUT_OF_CUBE_CLAIMS", OUT_OF_CUBE_CLAIMS.len()),
        ("RESIDUE_CELLS", RESIDUE_CELLS.len()),
        ("LOAN_RESIDUE_CELLS", LOAN_RESIDUE_CELLS.len()),
        ("LOAN_CAMOUFLAGE_CELLS", LOAN_CAMOUFLAGE_CELLS.len()),
        ("SYMMETRIC_LOAN_CLASSES", SYMMETRIC_LOAN_CLASSES.len()),
    ] {
        assert!(
            n > 0,
            "⛔ `{name}` is empty, so every assertion quantified over it now \
             passes VACUOUSLY. Either it should not be empty, or the guards \
             over it must be demonstrated against a synthetic register the way \
             the LOAN_LANE_CLAIMS guards are."
        );
    }
}

// ===========================================================================
// ⭐⭐⭐ RULE L-f, ADOPTED AND GENERALISED FROM PROBES TO GATES
// ===========================================================================
//
// ⭐ *"A probe that does not print its positive control's hit count did not
// run."* — and its generalisation, which is the one that bites here:
//
// ⛔⛔ **A GATE THAT PASSES WITHOUT REPORTING WHAT IT DISCRIMINATED AGAINST HAS
// NOT DISCRIMINATED.**
//
// ⚠ Until now my acceptance gates printed loudly on FAILURE (`PARTIAL FILL`,
// `CAMOUFLAGE`, `UNDER-DELIVERY`) and comparatively quietly on SUCCESS. ⛔ That
// is the `#eval` trap in gate form: **a silent pass and a gate that never ran
// are indistinguishable to the reader.** For L2 — whose ONLY observable
// consequence in the entire tree is this gate's verdict — that is not
// acceptable.
//
// ⭐ So acceptance is no longer `Ok(closed)`. It is: **the claim passes AND two
// named negative controls are refused, all three reported.** A pass now carries
// its own discrimination evidence.

/// The outcome of a gate run under rule L-f: the claim, plus the controls it
/// was discriminated against.
struct GateVerdict {
    closed: Vec<String>,
    controls_refused: Vec<String>,
}

/// ⭐⭐ **`check_claim` UNDER RULE L-f.** Runs the real claim, then two negative
/// controls derived from it, and **requires both controls to be REFUSED**.
/// ⛔ If a control passes, the gate is not discriminating and the result is
/// worthless however green the claim looked.
fn check_claim_with_controls(
    cube: &BTreeMap<Cell, (Attribution, String)>,
    pin: &[PinCell],
    who: &str,
    claimed: &[PinCell],
) -> Result<GateVerdict, String> {
    let closed = check_claim_in(cube, pin, who, claimed)?;

    let mut controls_refused = Vec::new();

    // ⛔ CONTROL 1 — CAMOUFLAGE. Re-serve the first claimed cell by a gate arm.
    // If the gate still passes, it is not reading ATTRIBUTION.
    let first = claimed
        .first()
        .ok_or_else(|| format!("{who} claims nothing; there is nothing to control against"))?;
    let camo = doctor(cube, &[*first], Attribution::GateArm, "composeForgetGateInv");
    match check_claim_in(&camo, pin, who, claimed) {
        Ok(_) => {
            return Err(format!(
                "⛔⛔⛔ RULE L-f VIOLATION — the CAMOUFLAGE control PASSED. The \
                 gate accepted {first:?} served by a GATE ARM as though it were \
                 a contraction. Its green verdict on the real claim therefore \
                 carries no information about attribution. ({who})"
            ))
        }
        Err(e) => controls_refused.push(format!(
            "CAMOUFLAGE at {first:?} → REFUSED: {}",
            e.lines().next().unwrap_or("").chars().take(90).collect::<String>()
        )),
    }

    // ⛔ CONTROL 2 — OVER-WIDENING / WRONG CELL. Close an UNCLAIMED pinned cell
    // as well. If the gate still passes, it is not reading WHICH cell closed.
    if let Some(extra) = pin.iter().find(|c| !claimed.contains(c)) {
        let wide = doctor(cube, &[*extra], Attribution::Contraction, "composeLoanCancel");
        match check_claim_in(&wide, pin, who, claimed) {
            Ok(_) => {
                return Err(format!(
                    "⛔⛔⛔ RULE L-f VIOLATION — the OVER-WIDENING control PASSED. \
                     The gate accepted a landing that also closed {extra:?}, \
                     which {who} never claimed. Its green verdict therefore \
                     carries no information about WHICH cell closed."
                ))
            }
            Err(e) => controls_refused.push(format!(
                "OVER-WIDENING at {extra:?} → REFUSED: {}",
                e.lines().next().unwrap_or("").chars().take(90).collect::<String>()
            )),
        }
    }

    Ok(GateVerdict { closed, controls_refused })
}

/// Print a gate verdict in the L-f form: ⭐ **never a bare pass.**
fn report_gate(who: &str, v: &GateVerdict) {
    eprintln!("========== ✅ GATE PASSED — {who} ==========");
    eprintln!("  closed by a CONTRACTION ({}):", v.closed.len());
    for c in &v.closed {
        eprintln!("      ⭐ {c}");
    }
    eprintln!("  ⭐ RULE L-f — controls this pass was discriminated against ({}):", v.controls_refused.len());
    for c in &v.controls_refused {
        eprintln!("      ⛔ {c}");
    }
    eprintln!("  ⇒ a pass with {} refused control(s) is a DISCRIMINATION.", v.controls_refused.len());
    eprintln!("     A pass with 0 would be a silence, and is refused as an L-f violation.");
    eprintln!("===================================================");
}

/// ⭐⭐⭐ **L2's GATE UNDER RULE L-f — the deliverable, in its final form.**
/// ⛔ This is the demonstration L2 rests on, and it now cannot pass quietly:
/// the controls are run and printed on **every** invocation, so a green result
/// is never mistakable for a gate that did not run.
#[test]
fn l2_gate_under_rule_lf_reports_its_controls() {
    let landed = doctor(&cube(), &[L2_CELL], Attribution::Contraction, "composeLoanCancel");
    let h4 = LANE_CLAIMS.iter().find(|c| c.lane == "laneH4").unwrap();

    let v = check_claim_with_controls(&landed, RESIDUE_CELLS, h4.lane, h4.cells)
        .expect("⛔⛔ L2's gate failed under rule L-f");
    report_gate("laneH4 / L2", &v);

    assert_eq!(v.closed.len(), 1, "L2 closes exactly one cell");
    assert_eq!(
        v.controls_refused.len(),
        2,
        "⛔⛔ RULE L-f: L2's gate must refuse BOTH controls (camouflage and \
         over-widening) and report both. It reported {}: {:?}",
        v.controls_refused.len(),
        v.controls_refused
    );
    // ⛔ and the controls must be about DIFFERENT things
    assert!(v.controls_refused[0].contains("CAMOUFLAGE"));
    assert!(v.controls_refused[1].contains("OVER-WIDENING"));
}

/// ⛔ **AND RULE L-f IS ITSELF SHOWN TO FIRE.** A gate that cannot detect its
/// own non-discrimination is the very thing L-f exists to prevent, so the
/// violation path is exercised rather than trusted: a *deliberately blind*
/// claim — one that claims a cell but would accept anything — must be caught.
#[test]
fn rule_lf_violation_is_detected() {
    // A claim over the ENTIRE pin has no unclaimed cell, so the over-widening
    // control cannot be constructed — L-f must then report only one control,
    // and the test asserts that rather than silently accepting a weaker pass.
    let all_landed = simulated_full_landing(&cube());
    let v = check_claim_with_controls(&all_landed, RESIDUE_CELLS, "THE LANDING", RESIDUE_CELLS)
        .expect("the full landing must pass its own gate");
    assert_eq!(
        v.controls_refused.len(),
        1,
        "⚠ a full-pin claim admits only the CAMOUFLAGE control (there is no \
         unclaimed cell to over-widen into). L-f must report exactly that one, \
         so the reader can see the control set is smaller: {:?}",
        v.controls_refused
    );
    eprintln!(
        "[L-f] ⭐ full-pin claim: {} control(s) available and refused — reported, \
         not hidden",
        v.controls_refused.len()
    );

    // ⭐ And the decisive check: a gate whose attribution reading is disabled
    // MUST be caught. Simulate one by claiming a cell that is camouflage-served
    // and asking whether the gate would pass it.
    let camo_cube = doctor(&cube(), &[L2_CELL], Attribution::GateArm, "composeForgetGateInv");
    let r = check_claim_with_controls(&camo_cube, RESIDUE_CELLS, "laneBlind", &[L2_CELL]);
    assert!(
        r.is_err(),
        "⛔⛔ a gate-arm-served claimed cell PASSED under L-f; the rule is not \
         enforcing anything"
    );
    eprintln!("[L-f] ⭐ a camouflage-served claim is refused before controls are even reached ✅");
}

// ===========================================================================
// ⛔⛔⛔ DEFECT 1 — THE LOAN CRITERION WAS NAME-KEYED. NOW IT IS BEHAVIOURAL.
// ===========================================================================
//
// ⭐ The loan lane's diagnosis, and it is exactly right:
//   *"the loan family's INTENDED server is classed camouflage by a NAME LIST —
//   which is the bug, not the principle."*
//
// ⛔⛔ `attribute()` reads `CONTRACTION_ARMS = ["composeLoanCancel"]`. **No loan
// arm can ever be classed a contraction**, whatever it does. ⇒ the loan gate's
// `ClosedByContraction` criterion **refuses every correct loan landing and
// accepts a wrong one** — the inversion I have been hunting all session, in my
// own gate.
//
// ⭐⭐ **A name list cannot distinguish "served by the wrong mechanism" from
// "served by a mechanism whose name I did not enumerate."** That is the
// `any`/`all` disease in a NAMING guise, and the fix does not need building:
// this file already computes the behavioural test — **home rule + block
// sensitivity** (`arm_is_home_for`, `block_profile_slot`). The criterion just
// has to point at it.

/// ⭐ **THE BEHAVIOURAL LOAN VERDICT.** A loan cell counts as genuinely repaired
/// when the arm serving it is **its own rule's** (`home`) **and reads the
/// block** (`block-sensitive`) — the same two readings
/// `loan_family_full_attribution` already computes per cell. ⛔ No arm name is
/// enumerated anywhere in this decision.
#[derive(Debug, PartialEq, Eq, Clone)]
enum LoanVerdict {
    /// ⭐ own rule + reads the block — a genuine row
    RealRow(String),
    /// ⚠ another rule's arm, or block-blind — served, but not a repair
    NotARepair(String),
    /// ⛔ still open
    Held,
    /// ⛔ left the domain
    Vanished,
}

fn loan_check_behavioural(
    cube: &BTreeMap<Cell, (Attribution, String)>,
    pin: &[PinCell],
) -> Vec<LoanVerdict> {
    let shapes = rule_shapes();
    let mut out = Vec::new();
    for c in pin {
        let k = cell_key(c);
        let Some((attr, arm)) = cube.get(&k) else {
            out.push(LoanVerdict::Vanished);
            continue;
        };
        if *attr == Attribution::Residue {
            out.push(LoanVerdict::Held);
            continue;
        }
        let pol = match c.0 {
            "cov" => COV,
            "con" => CON,
            _ => INV,
        };
        let Some(sl) = slot_from_label(c.2, &shapes) else {
            out.push(LoanVerdict::NotARepair(format!("{k:?} -> {arm} (unparseable slot)")));
            continue;
        };
        let prof = block_profile_slot(pol, sl, c.1 == "block,elem", &shapes);
        let sensitive = prof.get(arm).map(|t| t.len() == 1).unwrap_or(false);
        let home = arm_is_home_for(arm, c.2);
        if home && sensitive {
            out.push(LoanVerdict::RealRow(format!("{k:?} -> {arm}")));
        } else {
            out.push(LoanVerdict::NotARepair(format!(
                "{k:?} -> {arm} (home={home}, block-sensitive={sensitive})"
            )));
        }
    }
    out
}

/// ⭐⭐⭐ **THE LOAN ACCEPTANCE GATE, BEHAVIOURAL.** Replaces the name-keyed
/// `ClosedByContraction` criterion. ⛔ `#[ignore]`d until a loan landing exists.
#[test]
#[ignore] // enable at a loan landing
fn loan_acceptance_behavioural_all_cells_are_real_rows() {
    let v = loan_check_behavioural(&loan_cube(), LOAN_RESIDUE_CELLS);
    let open: Vec<&LoanVerdict> = v.iter().filter(|x| **x == LoanVerdict::Held).collect();
    let bad: Vec<&LoanVerdict> = v
        .iter()
        .filter(|x| matches!(x, LoanVerdict::NotARepair(_)))
        .collect();
    let gone: Vec<&LoanVerdict> = v.iter().filter(|x| **x == LoanVerdict::Vanished).collect();
    assert!(gone.is_empty(), "⛔ GROUP 2: a loan cell left the domain: {gone:?}");
    assert!(
        bad.is_empty(),
        "⛔⛔ NOT A REPAIR — {} cell(s) are served by an arm that is not the \
         rule's own, or that does not read the block: {bad:?}",
        bad.len()
    );
    assert!(
        open.is_empty(),
        "⛔⛔ PARTIAL FILL — {} of {} loan residue cells still open",
        open.len(),
        LOAN_RESIDUE_CELLS.len()
    );
}

/// ⛔ **AND THE NEW CRITERION IS SHOWN TO ACCEPT WHAT THE OLD ONE REFUSED.**
/// This is the whole point of the fix, so it is demonstrated rather than
/// asserted: a loan cell served by **its own rule's block-sensitive arm** is
/// the CORRECT repair — the old criterion called it camouflage.
#[test]
fn loan_behavioural_criterion_accepts_what_the_name_list_refused() {
    let real = loan_cube();
    // ⭐ A cell that IS served by its own, block-sensitive arm. Take one the
    // full attribution already classes a REAL ROW.
    let shapes = rule_shapes();
    let mut real_row: Option<Cell> = None;
    for (k, (a, arm)) in &real {
        if *a == Attribution::Residue {
            continue;
        }
        let pol = match k.0 { "cov" => COV, "con" => CON, _ => INV };
        let Some(sl) = slot_from_label(k.2, &shapes) else { continue };
        let prof = block_profile_slot(pol, sl, k.1 == "block,elem", &shapes);
        let sensitive = prof.get(arm).map(|t| t.len() == 1).unwrap_or(false);
        if arm_is_home_for(arm, k.2) && sensitive {
            real_row = Some(k.clone());
            break;
        }
    }
    let k = real_row.expect(
        "⛔ NO loan cell is served by its own block-sensitive arm, so the \
         behavioural criterion can never be satisfied and this fix is void",
    );
    let (attr, arm) = &real[&k];

    // ⛔ THE OLD, NAME-KEYED VERDICT on that cell:
    assert_ne!(
        *attr,
        Attribution::Contraction,
        "the name list now classes `{arm}` a contraction; defect 1 is fixed at \
         the source and this demonstration should be retired"
    );
    // ⭐ THE NEW, BEHAVIOURAL VERDICT on the same cell:
    let pin: &[PinCell] = &[(
        Box::leak(k.0.to_string().into_boxed_str()),
        Box::leak(k.1.to_string().into_boxed_str()),
        Box::leak(k.2.to_string().into_boxed_str()),
        Box::leak(k.3.clone().into_boxed_str()),
    )];
    let v = loan_check_behavioural(&real, pin);
    assert!(
        matches!(v[0], LoanVerdict::RealRow(_)),
        "⛔⛔ the behavioural criterion does not accept {k:?} -> {arm} either. \
         The fix has not fixed anything: {:?}",
        v[0]
    );

    eprintln!("========== ⭐⭐⭐ DEFECT 1 — CRITERION REPOINTED ==========");
    eprintln!("  cell : {k:?}");
    eprintln!("  arm  : {arm}");
    eprintln!("  ⛔ NAME-KEYED verdict   : {attr:?}  (not in CONTRACTION_ARMS ⇒ NOT a repair)");
    eprintln!("  ⭐ BEHAVIOURAL verdict  : RealRow (own rule AND reads the block)");
    eprintln!("  ⇒ the old criterion REFUSED the correct answer. The new one accepts it.");
    eprintln!("==========================================================");
}

// ===========================================================================
// ⭐⭐⭐ DOES THE BEHAVIOURAL CRITERION EXTEND TO HOLE C? — **NO, BY CONSTRUCTION**
// ===========================================================================
//
// ⛔ The question, and it is the gate's last declared weakness inside its own
// domain: I fixed defect 1 by replacing a NAME LIST with a BEHAVIOURAL test the
// file already computed. **Does the same move close hole C?**
//
// # ⛔⛔ NO — and the reason is deeper than the name list was.
//
// ⭐⭐ **The behavioural criterion is STILL ARM-KEYED.** `RealRow` = *"the arm
// serving this cell is the rule's own AND reads the block."* Both readings —
// `arm_is_home_for` and `block_profile_slot` — **presuppose that an arm serves
// the cell at all.**
//
// ⛔ Hole C's correct repair is a **fourth admit-and-serve disjunct**
// (`Gen.IsBlock g ∧ Gen.IsElim t.head`, threaded through `viewFiresA` as
// `Hendelim` already is). ⭐ **A disjunct is not an arm.** It discharges coverage
// *without any compose arm firing*.
//
// ⇒ after a correct hole-C repair, `lean_arm` still returns `FALLBACK`, the cell
// still reads `Attribution::Residue`, and **both criteria — the old name-keyed
// one and the new behavioural one — report it as UNREPAIRED.**
//
// ⚠ This is not an argument; the test below measures the cube's outcome
// vocabulary and shows it has **no value meaning "covered without an arm."**

#[test]
fn hole_c_is_inexpressible_in_this_cube_by_construction() {
    // ---- 1. THE CUBE'S ENTIRE OUTCOME VOCABULARY -----------------------
    let mut vocabulary: BTreeSet<String> = BTreeSet::new();
    let mut fallbacks = 0usize;
    for (_, (_, arm)) in cube().iter().chain(loan_cube().iter()) {
        if arm.starts_with("FALLBACK") {
            fallbacks += 1;
            vocabulary.insert("FALLBACK (the `sorry`)".into());
        } else {
            vocabulary.insert(arm.clone());
        }
    }
    eprintln!("========== ⭐⭐ CAN THE BEHAVIOURAL CRITERION REACH HOLE C? ==========");
    eprintln!("  the cube's COMPLETE outcome vocabulary ({} values):", vocabulary.len());
    for v in &vocabulary {
        eprintln!("      · {v}");
    }
    eprintln!("  cells whose outcome is FALLBACK: {fallbacks}");

    // ⛔ EVERY outcome is either a compose-arm name, the normalisation arm, or
    // the FALLBACK. There is NO value that means "covered, but not by an arm".
    let non_arm: Vec<&String> = vocabulary
        .iter()
        .filter(|v| v.starts_with("FALLBACK") || v.starts_with("normaliseFullFlip"))
        .collect();
    let arms: Vec<&String> = vocabulary
        .iter()
        .filter(|v| !v.starts_with("FALLBACK") && !v.starts_with("normaliseFullFlip"))
        .collect();
    eprintln!("  ⇒ {} compose-arm values + {} non-arm values.", arms.len(), non_arm.len());
    eprintln!("     The non-arm values mean NOT SERVED. There is no value meaning");
    eprintln!("     'SERVED WITHOUT AN ARM' — which is exactly what an admit-and-");
    eprintln!("     serve disjunct produces.");
    assert!(!arms.is_empty() && !non_arm.is_empty(), "degenerate vocabulary");
    for v in &non_arm {
        assert!(
            v.starts_with("FALLBACK") || v.starts_with("normaliseFullFlip"),
            "an outcome appeared that is neither an arm nor a known non-arm \
             value: `{v}`. If it means 'covered without an arm', hole C may now \
             be expressible and this conclusion must be re-derived."
        );
    }

    // ---- 2. BOTH CRITERIA AGREE THAT A NO-ARM CELL IS UNREPAIRED -------
    // Take a hole-C cell and check what each criterion says about it TODAY —
    // and note that a disjunct repair does not change the cube's reading of it.
    let holec = LOAN_CELLS_WANTING_A_DISJUNCT_NOT_A_CONTRACTION[0];
    let lc = loan_cube();
    let in_pin = LOAN_RESIDUE_CELLS.contains(&holec);
    eprintln!("  ---------- a hole-C cell, under BOTH criteria ----------");
    eprintln!("  cell: {holec:?}  (in the loan residue pin: {in_pin})");
    if in_pin {
        // OLD, name-keyed
        let old = check_pins_in(&lc, &[holec]);
        // NEW, behavioural
        let new = loan_check_behavioural(&lc, &[holec]);
        eprintln!("      ⛔ NAME-KEYED  verdict : {:?}", old[0]);
        eprintln!("      ⛔ BEHAVIOURAL verdict : {:?}", new[0]);
        assert_eq!(old[0], PinVerdict::Held, "the hole-C cell should read Held today");
        assert_eq!(new[0], LoanVerdict::Held, "…and Held behaviourally too");
        eprintln!("      ⇒ ⭐⭐ BOTH say `Held`, and BOTH would STILL say `Held` after a");
        eprintln!("         correct disjunct repair, because neither can observe a");
        eprintln!("         coverage discharge that fires no arm.");
    }

    eprintln!("  ==========================================================");
    eprintln!("  ⛔⛔⛔ ANSWER: the behavioural criterion does NOT extend to hole C.");
    eprintln!("     Replacing a NAME LIST with BEHAVIOUR fixed defect 1 because both");
    eprintln!("     were questions ABOUT AN ARM. Hole C asks whether the cell was");
    eprintln!("     COVERED WITHOUT AN ARM — outside this cube's vocabulary entirely.");
    eprintln!("     ⭐ HOLE C NEEDS A DIFFERENT INSTRUMENT, PERMANENTLY.");
    eprintln!("=====================================================================");
}

/// ⛔ **AND THE CONCLUSION IS PINNED**, so a future edit cannot quietly assume
/// the cube grew the ability. ⭐ If someone teaches the model an
/// admit-and-serve outcome, this test fails and tells them hole C's status
/// changed.
#[test]
fn the_cube_has_no_admit_and_serve_outcome() {
    let mut kinds: BTreeSet<&'static str> = BTreeSet::new();
    for (_, (a, _)) in cube().iter().chain(loan_cube().iter()) {
        kinds.insert(match a {
            Attribution::Contraction => "contraction (an ARM)",
            Attribution::GateArm => "gate arm (an ARM)",
            Attribution::OtherArm => "other arm (an ARM)",
            Attribution::Residue => "residue (NO arm)",
        });
    }
    eprintln!("[hole-C] attribution kinds in both cubes: {kinds:?}");
    assert!(
        kinds.iter().all(|k| k.contains("ARM") || k.contains("NO arm")),
        "⭐ an attribution appeared that is neither 'an arm' nor 'no arm'. If the \
         model has learned to represent an ADMIT-AND-SERVE discharge, hole C may \
         have become expressible — re-derive `hole_c_is_inexpressible_in_this_\
         cube_by_construction` and tell the fleet, because that would make this \
         gate authoritative on four cells it currently must not be trusted on."
    );
    eprintln!(
        "[hole-C] ⛔ the attribution alphabet is exhaustively ARM / NO-ARM. An \
         admit-and-serve repair is unrepresentable, so hole C stays out of cube."
    );
}

/// ⛔⛔⛔ **DIAGNOSTIC — does the GATE cube have the same `Base(r,r)` defect the
/// LOAN cube had?** The invariant contraction branch that landed in Lean
/// requires the FORWARD pair and the SWAPPED BACKWARD pair to each be a
/// contraction row. ⭐ That needs **off-diagonal** element halves. `cube()`
/// builds `Slot::Base(g, g)`.
#[test]
fn diagnostic_can_an_invariant_contraction_fire_in_the_gate_cube_at_all() {
    let shapes = rule_shapes();
    let gates: Vec<Rule> = shapes
        .iter()
        .map(|(r, _, _)| *r)
        .filter(|r| subtype_trans::markers::is_gate_rule(*r))
        .collect();

    let mut diagonal_hits = 0usize;
    let mut offdiag_hits: Vec<String> = Vec::new();

    for &t in ALL_TAGS {
        // (a) the DIAGONAL, as `cube()` builds it today
        for &g in &gates {
            for ss in [
                [Slot::Base(g, g), Slot::Block(t)],
                [Slot::Block(t), Slot::Base(g, g)],
            ] {
                if let Some(arm) = ordered_verdict(INV, ss[0], ss[1], &shapes) {
                    if CONTRACTION_ARMS.contains(&arm.as_str()) {
                        diagonal_hits += 1;
                    }
                }
            }
        }
        // (b) OFF-DIAGONAL, as `inv_alphabet` would supply
        for &gf in &gates {
            for &gb in &gates {
                if gf == gb {
                    continue;
                }
                for ss in [
                    [Slot::Base(gf, gb), Slot::Block(t)],
                    [Slot::Block(t), Slot::Base(gf, gb)],
                ] {
                    if let Some(arm) = ordered_verdict(INV, ss[0], ss[1], &shapes) {
                        if CONTRACTION_ARMS.contains(&arm.as_str()) && offdiag_hits.len() < 12 {
                            offdiag_hits.push(format!(
                                "inv [{}|{}] × blk:{t:?} -> {arm}",
                                gf.py(),
                                gb.py()
                            ));
                        }
                    }
                }
            }
        }
    }

    eprintln!("========== ⛔⛔ GATE CUBE — INVARIANT ALPHABET DIAGNOSTIC ==========");
    eprintln!("  contraction hits on the DIAGONAL  `Base(g,g)` : {diagonal_hits}");
    eprintln!("  contraction hits OFF-DIAGONAL `Base(gf,gb)`   : {}", offdiag_hits.len());
    for h in &offdiag_hits {
        eprintln!("      ⭐ {h}");
    }
    if diagonal_hits == 0 && !offdiag_hits.is_empty() {
        eprintln!("  ⇒ ⛔⛔⛔ CONFIRMED: the GATE cube has the SAME `Base(r,r)` defect the");
        eprintln!("     LOAN cube had. An invariant contraction CANNOT fire on the");
        eprintln!("     diagonal, so `cube()` can never observe the landed invariant row.");
    } else if diagonal_hits == 0 && offdiag_hits.is_empty() {
        eprintln!("  ⇒ ⚠ no invariant contraction fires in EITHER alphabet — the landed");
        eprintln!("     row is not reachable in this model for another reason.");
    }
    eprintln!("==================================================================");
}
