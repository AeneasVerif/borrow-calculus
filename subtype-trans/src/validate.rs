//! **THE ACCEPTANCE TEST.**
//!
//! Every counterexample and hole found so far must still be caught.  The five
//! demos are hand-built and deterministic, so the port must reproduce the
//! supervisor's measured numbers **exactly**; the randomised drivers are
//! asserted on *signs* only, because the counts depend on the trial budget and
//! this port uses its own RNG.
//!
//! A failing assertion is a **finding**, not a bug to paper over.

use crate::ctx::{Ctx, MEASURES};
use crate::err::Res;
use crate::measure::M;

pub struct Report {
    pub failures: Vec<String>,
    pub notes: Vec<String>,
}

impl Report {
    fn new() -> Report {
        Report {
            failures: Vec::new(),
            notes: Vec::new(),
        }
    }
    fn check(&mut self, ok: bool, what: String) {
        if ok {
            println!("  PASS  {what}");
        } else {
            println!("  FAIL  {what}");
            self.failures.push(what);
        }
    }
}

/// `demo_48` — every measure's exact `(comp₁, comp₂, comp₃)` transition.
const D48: [(M, M); 9] = [
    ((0, 2, 3), (1, 1, 3)), // pol      — RISES
    ((1, 2, 3), (1, 1, 3)), // occ
    ((1, 2, 3), (1, 1, 3)), // fam
    ((1, 2, 3), (1, 1, 3)), // chainsum
    ((1, 2, 3), (1, 1, 3)), // state
    ((1, 2, 3), (1, 1, 3)), // famg
    ((1, 2, 3), (1, 1, 3)), // ghost
    ((1, 2, 3), (1, 1, 3)), // union
    ((1, 2, 3), (1, 1, 3)), // ustruct
];

/// `demo_sandwich` — `comp₁` before/after.
const DSAND: [(u32, u32); 9] = [
    (1, 1), // pol
    (1, 2), // occ      — RISES
    (1, 1), // fam
    (1, 2), // chainsum — RISES
    (1, 1), // state
    (1, 1), // famg
    (1, 1), // ghost
    (1, 1), // union
    (1, 1), // ustruct
];

/// `demo_handout` — `comp₁` before/after.
const DHAND: [(u32, u32); 9] = [
    (2, 2), // pol
    (2, 2), // occ
    (1, 2), // fam  — RISES
    (2, 2), // chainsum
    (2, 2), // state
    (1, 0), // famg
    (1, 1), // ghost
    (1, 1), // union
    (1, 1), // ustruct
];

/// The measures whose `comp₁` must be reported as RISING at each demo — this
/// is what "the counterexample is still caught" means.
const D48_RISERS: [&str; 1] = ["pol"];
const DSAND_RISERS: [&str; 2] = ["occ", "chainsum"];
const DHAND_RISERS: [&str; 1] = ["fam"];

pub fn validate(blocks_trials: usize, fg_trials: usize, main_trials: usize) -> Res<Report> {
    let mut rep = Report::new();

    // -- the five deterministic demos, in one Ctx and in Python's order ------
    println!("=== deterministic demos (exact numbers) ===");
    let mut c = Ctx::new();

    let (p, ch) = c.demo_48(false)?;
    for (i, name) in MEASURES.iter().enumerate() {
        let (mp, mc) = (c.measure(name, &p)?, c.measure(name, &ch)?);
        rep.check(
            (mp, mc) == D48[i],
            format!(
                "demo_48 [{name}] {mp:?} -> {mc:?}  (expected {:?} -> {:?})",
                D48[i].0, D48[i].1
            ),
        );
        let rises = mc.0 > mp.0;
        rep.check(
            rises == D48_RISERS.contains(name),
            format!("demo_48 [{name}] comp1 rises = {rises}"),
        );
    }

    let (p, ch) = c.demo_sandwich(false)?;
    for (i, name) in MEASURES.iter().enumerate() {
        let (mp, mc) = (c.measure(name, &p)?, c.measure(name, &ch)?);
        rep.check(
            (mp.0, mc.0) == DSAND[i],
            format!(
                "demo_sandwich [{name}] comp1 {} -> {}  (expected {} -> {})",
                mp.0, mc.0, DSAND[i].0, DSAND[i].1
            ),
        );
        let rises = mc.0 > mp.0;
        rep.check(
            rises == DSAND_RISERS.contains(name),
            format!("demo_sandwich [{name}] comp1 rises = {rises}"),
        );
    }

    let (p, ch) = c.demo_handout(false)?;
    for (i, name) in MEASURES.iter().enumerate() {
        let (mp, mc) = (c.measure(name, &p)?, c.measure(name, &ch)?);
        rep.check(
            (mp.0, mc.0) == DHAND[i],
            format!(
                "demo_handout [{name}] comp1 {} -> {}  (expected {} -> {})",
                mp.0, mc.0, DHAND[i].0, DHAND[i].1
            ),
        );
        let rises = mc.0 > mp.0;
        rep.check(
            rises == DHAND_RISERS.contains(name),
            format!("demo_handout [{name}] comp1 rises = {rises}"),
        );
    }

    let (p, ch) = c.demo_promote(false)?;
    for name in MEASURES {
        let (mp, mc) = (c.measure(name, &p)?, c.measure(name, &ch)?);
        rep.check(
            mp == (1, 2, 3) && mc == (1, 1, 3),
            format!("demo_promote [{name}] {mp:?} -> {mc:?}  (expected (1,2,3) -> (1,1,3))"),
        );
    }

    let (p, kids) = c.demo_birth(false)?;
    let field_chain = kids
        .iter()
        .any(|k| k.chain().iter().any(|x| matches!(x, crate::elem::Elem::S(_))));
    rep.check(field_chain, "demo_birth: a field chain is born".to_string());
    for name in MEASURES {
        let mp = c.measure(name, &p)?;
        let mut worst: Option<M> = None;
        for k in &kids {
            let mc = c.measure(name, k)?;
            if worst.is_none() || mc > worst.unwrap() {
                worst = Some(mc);
            }
        }
        let w = worst.unwrap_or((0, 0, 0));
        rep.check(
            mp == (2, 0, 11) && w == (1, 1, 5),
            format!(
                "demo_birth [{name}] {mp:?} -> worst child {w:?}  (expected (2,0,11) -> (1,1,5))"
            ),
        );
    }

    // -- the randomised drivers: signs only ---------------------------------
    let seeds: Vec<u64> = (1..=20).collect();

    println!("=== randomised driver: blocks ({blocks_trials} trials x 20 seeds) ===");
    let mut c = Ctx::new();
    let s = c.driver_blocks(blocks_trials, &seeds, 2);
    println!(
        "  completed {} aborted {} transitions {}",
        s.ok, s.bad, c.total
    );
    let v: Vec<(&str, usize)> = MEASURES.iter().map(|m| (*m, c.nviol(m))).collect();
    println!("  violations: {v:?}");
    rep.check(c.nviol("pol") > 0, format!("blocks: pol > 0 (= {})", c.nviol("pol")));
    rep.check(c.nviol("famg") > 0, format!("blocks: famg > 0 (= {})", c.nviol("famg")));
    rep.check(
        c.nviol("ghost") > 0,
        format!("blocks: ghost > 0 (= {})", c.nviol("ghost")),
    );
    rep.check(
        c.nviol("union") == 0,
        format!("blocks: union == 0 (= {})", c.nviol("union")),
    );
    rep.check(
        c.nviol("ustruct") == 0,
        format!("blocks: ustruct == 0 (= {})", c.nviol("ustruct")),
    );
    rep.notes.push(format!(
        "blocks {blocks_trials}x20: transitions {} violations {v:?}",
        c.total
    ));
    let bugs = c.stats.aborts.keys().filter(|k| k.starts_with("BUG")).count();
    rep.check(bugs == 0, format!("blocks: no BUG aborts (= {bugs})"));

    println!("=== randomised driver: fg ({fg_trials} trials x 20 seeds) ===");
    let mut c = Ctx::new();
    let s = c.driver_fg(fg_trials, &seeds, 2);
    println!(
        "  completed {} aborted {} transitions {}",
        s.ok, s.bad, c.total
    );
    let v: Vec<(&str, usize)> = MEASURES.iter().map(|m| (*m, c.nviol(m))).collect();
    println!("  violations: {v:?}");
    rep.check(c.nviol("occ") > 0, format!("fg: occ > 0 (= {})", c.nviol("occ")));
    rep.check(
        c.nviol("union") == 0,
        format!("fg: union == 0 (= {})", c.nviol("union")),
    );
    rep.check(
        c.nviol("ustruct") == 0,
        format!("fg: ustruct == 0 (= {})", c.nviol("ustruct")),
    );
    rep.notes
        .push(format!("fg {fg_trials}x20: transitions {} violations {v:?}", c.total));
    let bugs = c.stats.aborts.keys().filter(|k| k.starts_with("BUG")).count();
    rep.check(bugs == 0, format!("fg: no BUG aborts (= {bugs})"));

    println!("=== randomised driver: main ({main_trials} trials x 7 seeds) ===");
    let mut c = Ctx::new();
    let mseeds = [1u64, 2, 3, 5, 7, 11, 13];
    let s = c.driver_main(main_trials, 4, &mseeds, false);
    println!(
        "  completed {} aborted {} transitions {}",
        s.ok, s.bad, c.total
    );
    let v: Vec<(&str, usize)> = MEASURES.iter().map(|m| (*m, c.nviol(m))).collect();
    println!("  violations: {v:?}");
    rep.check(
        c.nviol("union") == 0,
        format!("main: union == 0 (= {})", c.nviol("union")),
    );
    rep.check(
        c.nviol("ustruct") == 0,
        format!("main: ustruct == 0 (= {})", c.nviol("ustruct")),
    );
    rep.notes.push(format!(
        "main {main_trials}x7: transitions {} violations {v:?}",
        c.total
    ));
    let bugs = c.stats.aborts.keys().filter(|k| k.starts_with("BUG")).count();
    rep.check(bugs == 0, format!("main: no BUG aborts (= {bugs})"));

    // -- the three probes still reproduce -----------------------------------
    println!("=== hand-built probes ===");
    let mut c = Ctx::new();
    let r = c.probe_declsub()?;
    rep.check(r, "ce_declsub_probe: reproduces (no component decreases)".to_string());
    let mut c = Ctx::new();
    let a = c.probe_declderiv_a()?;
    let b = c.probe_declderiv_b()?;
    rep.check(a, "ce_declderiv_probe (a): field descent drops comp4".to_string());
    rep.check(b, "ce_declderiv_probe (b): birth drops comp4".to_string());
    let mut c = Ctx::new();
    let deltas = c.probe_bothfolded()?;
    rep.check(
        deltas.iter().all(|&d| d > 0) && deltas[deltas.len() - 1] > deltas[0],
        format!("ce_declsub_bothfolded: comp4 rises without bound (deltas {deltas:?})"),
    );

    Ok(rep)
}
