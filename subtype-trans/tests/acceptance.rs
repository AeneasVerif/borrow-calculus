//! THE ACCEPTANCE TEST, mirrored as `#[test]`s.
//!
//! `cargo run --release -- validate` and `cargo test` assert the same things.
//! A failure here is a **finding**: it means the port no longer catches a
//! counterexample the Python model catches.  Do not "fix" the model to make it
//! pass — report it.

use subtype_trans::ctx::{Ctx, MEASURES};
use subtype_trans::measure::M;
use subtype_trans::with_big_stack;

/// Budgets small enough for a debug-profile `cargo test`, large enough that the
/// asserted signs are stable.  `cargo run --release -- validate` uses larger
/// ones; the release run at 5 000 trials is in the report.
const BLOCKS_TRIALS: usize = 200;
const FG_TRIALS: usize = 200;
const MAIN_TRIALS: usize = 300;

#[test]
fn demos_exact_numbers() {
    with_big_stack(|| {
        let mut c = Ctx::new();

        // ---- demo_48: §48, descending a block into an ADT argument --------
        let (p, ch) = c.demo_48(false).unwrap();
        let want: [(M, M); 9] = [
            ((0, 2, 3), (1, 1, 3)),
            ((1, 2, 3), (1, 1, 3)),
            ((1, 2, 3), (1, 1, 3)),
            ((1, 2, 3), (1, 1, 3)),
            ((1, 2, 3), (1, 1, 3)),
            ((1, 2, 3), (1, 1, 3)),
            ((1, 2, 3), (1, 1, 3)),
            ((1, 2, 3), (1, 1, 3)),
            ((1, 2, 3), (1, 1, 3)),
        ];
        for (i, name) in MEASURES.iter().enumerate() {
            let mp = c.measure(name, &p).unwrap();
            let mc = c.measure(name, &ch).unwrap();
            assert_eq!((mp, mc), want[i], "demo_48 [{name}]");
        }
        // only `pol` rises
        assert!(
            c.measure("pol", &ch).unwrap().0 > c.measure("pol", &p).unwrap().0,
            "demo_48: pol must RISE — §48 is the refutation of the polarity charge"
        );

        // ---- demo_sandwich: §49 residue, the fmutBorrow sandwich ----------
        let (p, ch) = c.demo_sandwich(false).unwrap();
        let want: [(u32, u32); 9] = [
            (1, 1),
            (1, 2),
            (1, 1),
            (1, 2),
            (1, 1),
            (1, 1),
            (1, 1),
            (1, 1),
            (1, 1),
        ];
        for (i, name) in MEASURES.iter().enumerate() {
            let mp = c.measure(name, &p).unwrap().0;
            let mc = c.measure(name, &ch).unwrap().0;
            assert_eq!((mp, mc), want[i], "demo_sandwich [{name}] comp1");
        }

        // ---- demo_handout: §32.5, handing out the last family element -----
        let (p, ch) = c.demo_handout(false).unwrap();
        let want: [(u32, u32); 9] = [
            (2, 2),
            (2, 2),
            (1, 2),
            (2, 2),
            (2, 2),
            (1, 0),
            (1, 1),
            (1, 1),
            (1, 1),
        ];
        for (i, name) in MEASURES.iter().enumerate() {
            let mp = c.measure(name, &p).unwrap().0;
            let mc = c.measure(name, &ch).unwrap().0;
            assert_eq!((mp, mc), want[i], "demo_handout [{name}] comp1");
        }

        // ---- demo_promote: §44.15 -----------------------------------------
        let (p, ch) = c.demo_promote(false).unwrap();
        for name in MEASURES {
            assert_eq!(c.measure(name, &p).unwrap(), (1, 2, 3), "demo_promote [{name}] parent");
            assert_eq!(c.measure(name, &ch).unwrap(), (1, 1, 3), "demo_promote [{name}] child");
        }

        // ---- demo_birth: §43.5 --------------------------------------------
        let (p, kids) = c.demo_birth(false).unwrap();
        assert!(
            kids.iter()
                .any(|k| k.chain().iter().any(|x| matches!(x, subtype_trans::elem::Elem::S(_)))),
            "demo_birth: a field chain must be born"
        );
        for name in MEASURES {
            assert_eq!(c.measure(name, &p).unwrap(), (2, 0, 11), "demo_birth [{name}] parent");
            let mut worst = (0, 0, 0);
            for k in &kids {
                let m = c.measure(name, k).unwrap();
                if m > worst {
                    worst = m;
                }
            }
            assert_eq!(worst, (1, 1, 5), "demo_birth [{name}] worst child");
        }
    })
}

#[test]
fn driver_blocks_signs() {
    with_big_stack(|| {
        let mut c = Ctx::new();
        let seeds: Vec<u64> = (1..=20).collect();
        c.driver_blocks(BLOCKS_TRIALS, &seeds, 2);
        assert!(c.nviol("pol") > 0, "blocks: pol must be refuted, got 0");
        assert!(c.nviol("famg") > 0, "blocks: famg must be refuted, got 0");
        assert!(c.nviol("ghost") > 0, "blocks: ghost must be refuted, got 0");
        assert_eq!(c.nviol("union"), 0, "blocks: union must survive");
        assert_eq!(c.nviol("ustruct"), 0, "blocks: ustruct must survive");
        assert!(
            c.stats.aborts.keys().all(|k| !k.starts_with("BUG")),
            "blocks: a `Bug` abort is a port divergence, not a model result: {:?}",
            c.stats.aborts
        );
    })
}

#[test]
fn driver_fg_signs() {
    with_big_stack(|| {
        let mut c = Ctx::new();
        let seeds: Vec<u64> = (1..=20).collect();
        c.driver_fg(FG_TRIALS, &seeds, 2);
        assert!(c.nviol("occ") > 0, "fg: occ must be refuted, got 0");
        assert_eq!(c.nviol("union"), 0, "fg: union must survive");
        assert_eq!(c.nviol("ustruct"), 0, "fg: ustruct must survive");
        assert!(
            c.stats.aborts.keys().all(|k| !k.starts_with("BUG")),
            "fg: a `Bug` abort is a port divergence: {:?}",
            c.stats.aborts
        );
    })
}

#[test]
fn driver_main_signs() {
    with_big_stack(|| {
        let mut c = Ctx::new();
        let seeds = [1u64, 2, 3, 5, 7, 11, 13];
        c.driver_main(MAIN_TRIALS, 4, &seeds, false);
        assert_eq!(c.nviol("union"), 0, "main: union must survive");
        assert_eq!(c.nviol("ustruct"), 0, "main: ustruct must survive");
        assert!(
            c.stats.aborts.keys().all(|k| !k.starts_with("BUG")),
            "main: a `Bug` abort is a port divergence: {:?}",
            c.stats.aborts
        );
    })
}

#[test]
fn probes_reproduce() {
    with_big_stack(|| {
        let mut c = Ctx::new();
        assert!(
            c.probe_declsub().unwrap(),
            "ce_declsub_probe: §21.3 must reproduce (no component decreases)"
        );
        let mut c = Ctx::new();
        assert!(c.probe_declderiv_a().unwrap(), "ce_declderiv_probe (a)");
        assert!(c.probe_declderiv_b().unwrap(), "ce_declderiv_probe (b)");
        c.probe_declderiv_c().unwrap();
        let mut c = Ctx::new();
        let d = c.probe_bothfolded().unwrap();
        assert!(d.iter().all(|&x| x > 0), "bothfolded: comp4 must rise at every depth");
        assert!(d[d.len() - 1] > d[0], "bothfolded: the rise must grow in s");
    })
}

/// §4 — the coverage goal.  These are the configurations the Python drivers
/// could not reach; the port must reach them **by search**.
#[test]
fn coverage_targets_reached() {
    with_big_stack(|| {
        let seeds: Vec<u64> = (1..=20).collect();

        // §4.2 the sandwich, §4.3 the §32.5 hand-out, §4.4 the declSub
        let mut c = Ctx::new();
        c.driver_fg(FG_TRIALS, &seeds, 2);
        for k in [
            "fmutBorrow sandwich",
            "hand-out of the LAST family element (§32.5 shape)",
            "declSub born",
            "declSub both folded (§61)",
            "polarity-changing block descent",
        ] {
            assert!(
                c.stats.cov.get(k).copied().unwrap_or(0) > 0,
                "fg driver did not reach: {k}"
            );
        }

        // §4.4a the §59 laundering shape needs the EXTENDED generator; the
        // ported `random_decl_type` cannot build a `cons` declared type.
        let mut c = Ctx::new();
        c.driver_fgx(FG_TRIALS, &seeds, 2);
        assert!(
            c.stats
                .cov
                .get("declSub laundering foldedness (§59)")
                .copied()
                .unwrap_or(0)
                > 0,
            "the extended generator must reach the §59 laundering declSub"
        );
    })
}

/// §4.1 — a polarity-changing block descent found by the **`main`** driver,
/// which is the coverage failure the port exists to fix.  The Python model
/// prints `polarity-changing block descents: NONE` here.
#[test]
fn main_driver_reaches_polarity_flip() {
    with_big_stack(|| {
        let mut c = Ctx::new();
        let seeds: Vec<u64> = (1..=40).collect();
        c.driver_main(4000, 4, &seeds, false);
        let n = c
            .stats
            .cov
            .get("polarity-changing block descent")
            .copied()
            .unwrap_or(0);
        assert!(
            n > 0,
            "the `main` driver must reach a polarity-changing block descent by search"
        );
    })
}

/// ce5 phase-1 gate: the 5-theorem validation reproduces (0 failures) and the
/// 33 oracle cases all pass.  A failure here means the ported prover has
/// drifted from the calculus — worse than no prover.
#[test]
fn ce5_validate_zero_failures() {
    with_big_stack(|| {
        assert_eq!(subtype_trans::ce5::validate(), 0, "ce5 validation must find 0 failures");
    });
}

#[test]
fn ce5_sanity_all_pass() {
    with_big_stack(|| {
        assert!(subtype_trans::ce5::sanity(), "all 33 ce5 oracle cases must pass");
    });
}
