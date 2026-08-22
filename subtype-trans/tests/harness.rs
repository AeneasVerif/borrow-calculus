//! **THE REPLACEMENT FOR `crosscheck.sh`.**
//!
//! Python is retired as of §41, so model-vs-model comparison is gone.  It was
//! the single most effective defect detector in this project — it caught two
//! defects on its last day alive, both with Rust correct — so it is replaced
//! deliberately rather than simply dropped.
//!
//! The replacement is **internal redundancy**: statements that must hold of any
//! generated population, checked on every run, so that a wrong number is
//! *inconsistent* rather than merely unfamiliar.  Three layers:
//!
//! 1. **Liveness** — no driver starves, no probe is silent, no error is
//!    swallowed.  This is "coverage before counts" (§65.5) turned from a
//!    discipline into a gate.
//! 2. **Arithmetic identities** — strata must partition, sub-buckets must sum
//!    to their parent.  §206's global-stamp-counter bug was caught *only*
//!    because two counters disagreed in an arithmetically impossible way; this
//!    layer makes that the normal case rather than a lucky one.
//! 3. **Lean theorems, exhibited** — the model must display behaviour Lean has
//!    *proved*.  This is differential testing against Lean in the cheap
//!    direction, and it is the only layer with outside authority.
//!
//! ⚠ **What this does NOT catch**, stated plainly: a definition transcribed
//! wrongly *at birth* from a Lean comment rather than from Lean source — §141's
//! `Ψ` key, which omitted `ForgetState.comp₁`.  `crosscheck.sh` never caught it
//! either (both implementations shared the wrong key); it was caught by reading
//! Lean.  **Nothing automated here closes that class.  The mitigation is the
//! fidelity audit, and that is an argument for doing the audit properly rather
//! than for building more harness.**

use subtype_trans::ctx::Ctx;
use subtype_trans::with_big_stack;

const TRIALS: usize = 40;
const DEPTH: i32 = 3;
const SEEDS: [u64; 3] = [1, 2, 3];

/// The twelve `shapes` drivers, by index into `drive_shapes`' table.
const DRIVERS: [(u8, &str); 12] = [
    (0, "struct"),
    (1, "gate"),
    (2, "mutb"),
    (3, "splice"),
    (4, "bsplice"),
    (5, "bsplcX"),
    (6, "bsplcF"),
    (7, "wall"),
    (8, "wallF"),
    (9, "wallG"),
    (10, "wild"),
    (11, "consume"),
];

// ---------------------------------------------------------------------------
// Layer 1 — liveness
// ---------------------------------------------------------------------------

/// **No driver may starve.**
///
/// ⚠ This is the invariant that would have caught the defect live at the
/// changeover: after §40's flip fix, Rust completed **0 of 800** `fg40` trials
/// while Python completed 6.  With Python retired nothing else would have
/// noticed.  A driver that completes nothing scores nothing, and every count it
/// contributes to is silently a zero.
#[test]
fn no_driver_starves() {
    with_big_stack(|| {
        let mut bad = Vec::new();
        for (which, name) in DRIVERS {
            let mut c = Ctx::new();
            c.use_pyrng = true;
            let (ok, aborted, _, _) = c.drive_shapes(which, TRIALS, DEPTH, &SEEDS, false);
            if ok == 0 {
                bad.push(format!("{name}: completed=0 aborted={aborted}"));
            }
        }
        assert!(
            bad.is_empty(),
            "drivers that completed no trials at all: {bad:?}"
        );
    });
}

/// **Every probe must fire.**  A probe that never fires is worse than useless
/// (§65.5) — it has misled this project at least five times, and a zero from an
/// unreachable branch looks exactly like an answer.
#[test]
fn every_probe_fires() {
    with_big_stack(|| {
        let mut c = Ctx::new();
        c.use_pyrng = true;
        for (which, _) in DRIVERS {
            c.drive_shapes(which, TRIALS, DEPTH, &SEEDS, false);
        }
        let silent: Vec<&str> = [
            ("fire", c.sh.fire.len()),
            ("splice", c.sh.splice.len()),
            ("wall", c.sh.wall.len()),
            ("stampq", c.sh.stampq.len()),
            ("fresh", c.sh.fresh.len()),
            ("consume", c.sh.consume.len()),
            ("arms", c.sh.arms.len()),
            ("lever", c.sh.lever.len()),
        ]
        .iter()
        .filter(|(_, n)| *n == 0)
        .map(|(k, _)| *k)
        .collect();
        assert!(silent.is_empty(), "probes that never fired: {silent:?}");
    });
}

/// **No probe may swallow an error.**
///
/// §29's failure mode: an `IndexError` inside a probe was caught by the
/// driver's generic handler, the trial was counted as aborted, and the probe's
/// counter stayed at 0 — a clean zero that looked like an answer.  §39.8 made
/// the probes pure instrumentation and gave them an explicit
/// `probe raised (ignored)` counter, so the condition is now *observable*
/// instead of invisible.  It must be zero.
#[test]
fn no_probe_raised() {
    with_big_stack(|| {
        let mut c = Ctx::new();
        c.use_pyrng = true;
        for (which, _) in DRIVERS {
            c.drive_shapes(which, TRIALS, DEPTH, &SEEDS, false);
        }
        let n = c
            .sh
            .consume
            .get("probe raised (ignored)")
            .copied()
            .unwrap_or(0);
        assert_eq!(n, 0, "a probe raised and its error was discarded {n} times");
    });
}

// ---------------------------------------------------------------------------
// Layer 2 — arithmetic identities between counters
// ---------------------------------------------------------------------------

/// **Strata must partition.**
///
/// Every consumption site is either downstream of a splice or not; every one
/// downstream is either below a `Fresh` splice or a not-`Fresh` one; and the
/// per-arm and per-driver breakdowns must sum to their totals.  §206's
/// global-vs-per-entry stamp counter was caught *only* because two counters
/// disagreed in an arithmetically impossible way — this makes that check
/// systematic rather than lucky.
#[test]
fn strata_partition() {
    with_big_stack(|| {
        let mut c = Ctx::new();
        c.use_pyrng = true;
        for (which, _) in DRIVERS {
            c.drive_shapes(which, TRIALS, DEPTH, &SEEDS, false);
        }
        let g = |k: &str| c.sh.consume.get(k).copied().unwrap_or(0);
        let d = g("D. consumption sites (>=1 unfolding node consumed)");
        let out = g("  NOT downstream of a splice");
        let inn = g("  downstream of a splice");
        assert_eq!(d, out + inn, "consumption sites must partition on `downstream of a splice`");

        let fresh = g("    downstream of a FRESH splice");
        let nfresh = g("    downstream of a NOT-Fresh splice");
        assert_eq!(
            inn,
            fresh + nfresh,
            "splice-downstream sites must partition on `Fresh`"
        );

        let dup = g("    *** CONSUMES A DUPLICATED STAMP");
        let notdup = g("    consumed stamp NOT in the duplicated family");
        assert_eq!(
            nfresh,
            dup + notdup,
            "not-Fresh sites must partition on whether the consumed stamp is duplicated"
        );

        // the `comp₁` split and the multiplicity split must describe the same
        // population — this is §39.5's biconditional as a *gate*
        let drop = g("      and comp1 dropped anyway");
        let nodrop = g("      and comp1 did NOT drop");
        assert_eq!(dup, drop + nodrop, "duplicated-stamp sites must partition on `comp₁`");
        let m1 = g("      CTRL parent multiplicity of consumed dup = 1");
        let m2 = g("      CTRL parent multiplicity of consumed dup = 2");
        assert_eq!(
            dup,
            m1 + m2,
            "multiplicity buckets must cover every duplicated-stamp site"
        );

        // §40's arm strata
        let a = |k: &str| c.sh.arms.get(k).copied().unwrap_or(0);
        let tot = a("A. GC states downstream of a splice");
        let flip = a("C. ... carrying a SURVIVING Gen.flip");
        let noflip = a("C. ... flip-free");
        assert_eq!(tot, flip + noflip, "arm strata must partition on flip survival");
        let arms: u64 = c
            .sh
            .arms
            .iter()
            .filter(|(k, _)| k.starts_with("  arm: "))
            .map(|(_, v)| *v)
            .sum();
        assert_eq!(tot, arms, "every state downstream of a splice must be assigned exactly one arm");
    });
}

/// **The negative controls must stay silent.**  A control that fires means the
/// taint set is wrong and every count that reads it is meaningless.
#[test]
fn controls_silent() {
    with_big_stack(|| {
        let mut c = Ctx::new();
        c.use_pyrng = true;
        for (which, _) in DRIVERS {
            c.drive_shapes(which, TRIALS, DEPTH, &SEEDS, false);
        }
        for k in [
            "    !!! CTRL VIOLATION: dup under a Fresh splice",
            "probe raised (ignored)",
        ] {
            assert_eq!(
                c.sh.consume.get(k).copied().unwrap_or(0),
                0,
                "negative control fired: {k}"
            );
        }
    });
}

// ---------------------------------------------------------------------------
// Layer 3 — Lean theorems, exhibited
// ---------------------------------------------------------------------------

/// **`SubtypeT.stamps_skel_stampAt`** (`SubtypeTNodes.lean:1168`) —
/// `stamps (h.stampAt n).skel.nodes = rng n h.npromo`.  The model must exhibit
/// it on **every** entry chain.
///
/// ⚠ This is the check that would have caught §206's global stamp counter
/// directly rather than by luck, and it is the check that was *missing* when the
/// model had no stamp machinery at all (§206's capability failure).
#[test]
fn lean_stamps_are_consecutive() {
    with_big_stack(|| {
        let mut c = Ctx::new();
        c.use_pyrng = true;
        for (which, _) in DRIVERS {
            c.drive_shapes(which, TRIALS, DEPTH, &SEEDS, false);
        }
        let g = |k: &str| c.sh.stampq.get(k).copied().unwrap_or(0);
        let stamped = g("entry chains stamped");
        let consec = g("entry stamps = rng 0 npromo (stamps_skel_stampAt)");
        assert!(stamped > 0, "no entry chain was stamped at all");
        assert_eq!(
            stamped, consec,
            "stamps_skel_stampAt failed on {} entry chains",
            stamped - consec
        );
    });
}

/// **`Gen.pushFlip?` declines on `subst` and `declSub`** (`PushFlip.lean:95`,
/// `| .subst … => none`, `| .declSub … => none`), so a `Gen.flip` over a block
/// **survives normalisation** — by `rfl`.
///
/// ⚠ The model pre-applied every flip until §40, which made the whole
/// obstruction invisible.  Pinning the decline as a test stops that regressing.
#[test]
fn lean_pushflip_declines_on_subst() {
    with_big_stack(|| {
        let mut c = Ctx::new();
        let mut rng = subtype_trans::rng::Rng::py(1);
        c.make_decls(&mut rng, 4, 2, false).unwrap();
        let st = c.place_bsplice(&mut rng, 3).unwrap().unwrap();
        // a flip over a *base* pushes; a flip over a *block* does not
        let base = st.chain()[0].clone();
        let fb = subtype_trans::elem::Elem::F(std::rc::Rc::new(base));
        assert!(
            c.push_flip(&fb).unwrap().is_some(),
            "pushFlip? must push a flip over a Gen.base"
        );
        // a block, built by the driver that puts one in the entry chain
        let stx = c.place_bsplice_decl_x(&mut rng, 3).unwrap().unwrap();
        let blk = stx
            .chain()
            .iter()
            .find(|e| matches!(e, subtype_trans::elem::Elem::S(_)))
            .expect("place_bsplice_decl_x must put a Gen.subst in the chain")
            .clone();
        let fs = subtype_trans::elem::Elem::F(std::rc::Rc::new(blk));
        assert!(
            c.push_flip(&fs).unwrap().is_none(),
            "pushFlip? must DECLINE a flip over a Gen.subst (PushFlip.lean:95)"
        );
    });
}

/// **`Gen.nodes (.both g g') = g.nodes ++ g'.nodes`** (`SubtypeTNodes.lean:957`)
/// — a concatenation, which is why regrouping the borrow sides as a `Gen.both`
/// cannot remove §36's duplication (§37's refutation of reading 2).
#[test]
fn lean_both_nodes_concatenate() {
    with_big_stack(|| {
        let mut c = Ctx::new();
        let mut rng = subtype_trans::rng::Rng::py(1);
        c.make_decls(&mut rng, 4, 2, false).unwrap();
        let st = c.place_bsplice(&mut rng, 3).unwrap().unwrap();
        let ch = st.chain();
        let g = ch[0].clone();
        let gp = ch[ch.len() - 1].clone();
        let both = subtype_trans::shapes::bothw(g.clone(), gp.clone());
        let mut v = Vec::new();
        c.elem_nodes_list(&g, &mut v);
        let n_g = v.len();
        v.clear();
        c.elem_nodes_list(&gp, &mut v);
        let n_gp = v.len();
        v.clear();
        c.elem_nodes_list(&both, &mut v);
        let n_both = v.len();
        assert_eq!(
            n_both,
            n_g + n_gp,
            "Gen.nodes of a `both` must be the concatenation of the two sides"
        );
    });
}

/// **`Gen.handOut?` RECURSES through `flip` and `both`** — the opposite of
/// `Gen.pushFlip?` above, and the distinction is load-bearing.
/// `Step/Normalise.lean:244`, read at source:
///
/// ```text
///   | .flip g₀    => (Gen.handOut? g₀).map fun w => ⟨.flip w.1, …⟩
///   | .both g₀ g₁ => ((Gen.handOut? g₀).map (.both · g₁)).orElse
///                      (fun _ => (Gen.handOut? g₁).map (.both g₀ ·))
///   | _ => none
/// ```
///
/// ⚠ The model matched the **raw** element, so a `.flip (.subst …)` was a
/// premise-family reference no normalisation could ever discharge.  Since §40
/// gave `promise_chain_rev` real flips, every `fg` chain carried a mirrored
/// flipped block — the family's *last* reference could never be handed out, and
/// the §32.5 `comp₁` rise was unreachable by model defect rather than by the
/// calculus.  `Gen.handOut?` admits no equational theorems
/// (`Step/Normalise.lean:284`), so it cannot join `GEN_FLIP_CLAUSES`; this test
/// is what pins it instead.
#[test]
fn lean_handout_recurses_through_flip_and_both() {
    with_big_stack(|| {
        use subtype_trans::elem::Elem;
        let mut c = Ctx::new();
        let mut rng = subtype_trans::rng::Rng::py(1);
        c.make_decls(&mut rng, 4, 2, false).unwrap();
        let stx = c.place_bsplice_decl_x(&mut rng, 3).unwrap().unwrap();
        let blk = stx
            .chain()
            .iter()
            .find(|e| matches!(e, Elem::S(_)))
            .expect("place_bsplice_decl_x must put a Gen.subst in the chain")
            .clone();
        // Re-aim the block at a type *variable* at a polarity the premise
        // admits — the `.subst _ (.var x) …` arm is the one `handOut?` fires on.
        // Searched rather than assumed, so the test cannot go vacuous.
        let Elem::S(b) = &blk else { unreachable!() };
        let names: Vec<_> = b.td.tyvars.clone();
        let mut found = None;
        'outer: for nm in names {
            for cpol in [
                subtype_trans::value::COV,
                subtype_trans::value::CON,
                subtype_trans::value::INV,
            ] {
                let sigma = c.var(nm);
                let cand = subtype_trans::elem::block(
                    sigma,
                    b.pbar,
                    b.pol,
                    b.td.clone(),
                    b.ts.clone(),
                    b.ts2.clone(),
                    Some(cpol),
                );
                if c.hand_out(&cand).unwrap().is_some() {
                    found = Some(cand);
                    break 'outer;
                }
            }
        }
        let blk = found.expect("no hand-out-able `Gen.subst` could be built");
        // The block must be one `handOut?` accepts bare, or the test is vacuous.
        let bare = c
            .hand_out(&blk)
            .unwrap()
            .expect("handOut? must fire on this bare Gen.subst");
        let fam_bare = c.last_handout_fam;
        assert!(fam_bare.is_some(), "a var hand-out must record its family");

        let fs = Elem::F(std::rc::Rc::new(blk.clone()));
        let got = c
            .hand_out(&fs)
            .unwrap()
            .expect("handOut? must RECURSE through Gen.flip (Step/Normalise.lean:244)");
        assert!(
            matches!(&got, Elem::F(w) if w.kind() == bare.kind()),
            "the result must be re-wrapped as `.flip w`, got kind {}",
            got.kind()
        );
        assert_eq!(
            c.last_handout_fam, fam_bare,
            "the family handed out under a flip must be the same one"
        );

        // `both` takes the LEFT side first, then falls back to the right.
        let base = stx
            .chain()
            .iter()
            .find(|e| matches!(e, Elem::B(_)))
            .expect("the entry chain must hold a Gen.base")
            .clone();
        let left = subtype_trans::shapes::bothw(blk.clone(), base.clone());
        let got = c
            .hand_out(&left)
            .unwrap()
            .expect("handOut? must recurse into a `both`'s LEFT side");
        assert!(
            matches!(&got, Elem::O(g, gp) if g.kind() == bare.kind() && gp.kind() == 'b'),
            "the left side must be replaced and the right side kept"
        );
        let right = subtype_trans::shapes::bothw(base.clone(), blk.clone());
        let got = c
            .hand_out(&right)
            .unwrap()
            .expect("handOut? must fall back to a `both`'s RIGHT side");
        assert!(
            matches!(&got, Elem::O(g, gp) if g.kind() == 'b' && gp.kind() == bare.kind()),
            "the right side must be replaced and the left side kept"
        );
        // …and it still declines where Lean declines.
        assert!(
            c.hand_out(&base).unwrap().is_none(),
            "handOut? must answer `none` on a Gen.base"
        );
        assert!(
            c.hand_out(&Elem::F(std::rc::Rc::new(base))).unwrap().is_none(),
            "handOut? under a flip must answer `none` when the payload declines"
        );
    });
}

/// §44.4 diagnostic (temporary): are `union`'s violations on flip-bearing chains?
#[test]
fn diag_union_violations() {
    with_big_stack(|| {
        let mut c = Ctx::new();
        let seeds = [1u64, 2, 3, 5, 7, 11, 13];
        c.driver_main(300, 4, &seeds, false);
        for (k, v) in c.stats.skipped.iter() {
            if k.starts_with("VIOL union") {
                println!("  {k}: {v}");
            }
        }
        println!("  union={} ustruct={}", c.nviol("union"), c.nviol("ustruct"));
    });
}
