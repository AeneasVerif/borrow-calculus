//! The randomised drivers: `main`, `main_blocks`, `main_fg`.
//!
//! Port of `genchain_model_v2.py` lines 1990-2050 (`main`), 2375-2400
//! (`main_blocks`) and 2403-2425 (`main_fg`).

use crate::ctx::Ctx;
use crate::deriv::Rule;
use crate::elem::Elem;
use crate::err::Res;
use crate::measure::State;
use crate::rng::Rng;
use crate::value::COV;

pub struct RunSummary {
    pub ok: u64,
    pub bad: u64,
}

impl Ctx {
    fn mk_rng(&self, seed: u64) -> Rng {
        if self.use_pyrng {
            Rng::py(seed)
        } else {
            Rng::new(seed)
        }
    }

    /// One trial of the `main` driver: a two-element chain built by shrinking
    /// and growing a random type.
    fn main_trial(&mut self, rng: &mut Rng, depth: i32, stress: bool) -> Res<()> {
        self.make_decls(rng, 4, 2, stress)?;
        let b = self.random_type(rng, depth)?;
        let (h0, _) = self.shrink(rng, b, depth)?;
        let (h1, _) = self.grow(rng, b, depth)?;
        let s0 = self.mk_sv(COV, Some(h0), None)?;
        let s1 = self.mk_sv(COV, Some(h1), None)?;
        self.run(&State::GC(vec![Elem::B(s0), Elem::B(s1)]), 0)
    }

    pub fn driver_main(
        &mut self,
        trials: usize,
        depth: i32,
        seeds: &[u64],
        stress: bool,
    ) -> RunSummary {
        let (mut ok, mut bad) = (0, 0);
        for &seed in seeds {
            let mut rng = self.mk_rng(seed);
            for _ in 0..trials {
                match self.main_trial(&mut rng, depth, stress) {
                    Ok(()) => ok += 1,
                    Err(e) => {
                        bad += 1;
                        self.record_abort(&e);
                    }
                }
            }
        }
        RunSummary { ok, bad }
    }

    pub fn driver_blocks(&mut self, trials: usize, seeds: &[u64], depth: i32) -> RunSummary {
        let (mut ok, mut bad) = (0, 0);
        for &seed in seeds {
            let mut rng = self.mk_rng(seed);
            for _ in 0..trials {
                let r = self
                    .random_block_state(&mut rng, depth)
                    .and_then(|st| self.run(&st, 0));
                match r {
                    Ok(()) => ok += 1,
                    Err(e) => {
                        bad += 1;
                        self.record_abort(&e);
                    }
                }
            }
        }
        RunSummary { ok, bad }
    }

    /// The extended `fg` driver — see the note at the end of `gen.rs`.  Not
    /// part of the Python model; it exists only to settle whether the §59
    /// laundering `declSub` is unreachable by *budget* or by *generator*.
    pub fn driver_fgx(&mut self, trials: usize, seeds: &[u64], depth: i32) -> RunSummary {
        let (mut ok, mut bad) = (0, 0);
        for &seed in seeds {
            let mut rng = self.mk_rng(seed);
            for _ in 0..trials {
                let r = self
                    .random_fg_state_ext(&mut rng, depth)
                    .and_then(|st| self.run(&st, 0));
                match r {
                    Ok(()) => ok += 1,
                    Err(e) => {
                        bad += 1;
                        self.record_abort(&e);
                    }
                }
            }
        }
        RunSummary { ok, bad }
    }

    pub fn driver_fg(&mut self, trials: usize, seeds: &[u64], depth: i32) -> RunSummary {
        let (mut ok, mut bad) = (0, 0);
        for &seed in seeds {
            let mut rng = self.mk_rng(seed);
            for _ in 0..trials {
                let r = self
                    .random_fg_state(&mut rng, depth)
                    .and_then(|st| self.run(&st, 0));
                match r {
                    Ok(()) => ok += 1,
                    Err(e) => {
                        bad += 1;
                        self.record_abort(&e);
                    }
                }
            }
        }
        RunSummary { ok, bad }
    }

    // -----------------------------------------------------------------------
    // Reporting, matching the Python drivers' output line for line
    // -----------------------------------------------------------------------

    pub fn report_main(&self, s: &RunSummary) {
        println!("completed          : {}", s.ok);
        println!("aborted            : {}", s.bad);
        println!("transitions checked: {}", self.total);
        self.print_counter("states  : ", &self.stats.kinds);
        self.print_counter("aborts  : ", &self.stats.aborts);
        self.print_counter("declared variances seen: ", &self.stats.decl);
        self.print_counter("blocks born (declared-type shape): ", &self.stats.born);
        self.print_counter("block descents by tag: ", &self.stats.blockdesc);
        self.print_counter(
            "polarity-changing block descents: ",
            &self.stats.flip,
        );
        // Python's `main()` prints the counts, then the `unhandled`
        // histogram, then the violation examples (`genchain_model_v2.py:2029`).
        self.print_violation_counts();
        self.print_probes();
        self.print_unhandled(10);
        self.print_violation_examples(4);
        self.print_coverage();
    }

    pub fn report_blocks(&self, s: &RunSummary) {
        println!("completed          : {}", s.ok);
        println!("aborted            : {}", s.bad);
        println!("transitions checked: {}", self.total);
        self.print_counter("aborts  : ", &self.stats.aborts);
        self.print_counter("block descents by tag: ", &self.stats.blockdesc);
        self.print_counter("polarity-changing block descents: ", &self.stats.flip);
        self.print_counter(
            "skipped (non-composable children): ",
            &self.stats.skipreason,
        );
        self.print_violation_counts();
        self.print_probes();
        self.print_violation_examples(3);
        self.print_unhandled(10);
        self.print_coverage();
    }

    pub fn report_fg(&self, s: &RunSummary) {
        println!("completed          : {}", s.ok);
        println!("aborted            : {}", s.bad);
        println!("transitions checked: {}", self.total);
        self.print_counter("states  : ", &self.stats.kinds);
        self.print_counter("block descents by tag: ", &self.stats.blockdesc);
        self.print_violation_counts();
        self.print_probes();
        self.print_violation_examples(3);
        self.print_unhandled(10);
        self.print_coverage();
    }

    /// §4.3 — the `demo_handout` shape.
    ///
    /// Two conditions, both from `measure_fam`'s docstring (Python line 727):
    /// the family stops being *referred to* by any `subst` element, **and** at
    /// least two base elements of the new chain are wholly inside that family's
    /// node set.  With one such element the charge moves 1 → 1 and nothing
    /// happens; with two it moves 1 → 2, which is the §32.5 rise.
    pub fn note_handout_last(&mut self, chain: &[Elem], fam: crate::deriv::FamId) {
        let still = chain.iter().any(|e| match e {
            Elem::S(b) => b.pbar == fam,
            _ => false,
        });
        if still {
            return;
        }
        self.cov_hit("hand-out of the last reference to a family");
        let Some(ns) = self.fam_nodes.get(&fam) else {
            return;
        };
        let ns = ns.clone();
        let inside = chain
            .iter()
            .filter(|e| match e {
                Elem::B(s) => {
                    let h = self.sv_halves(*s);
                    !h.is_empty() && h.iter().all(|d| ns.contains(d))
                }
                _ => false,
            })
            .count();
        if inside >= 2 {
            self.cov_hit("hand-out of the LAST family element (§32.5 shape)");
        }
    }

    /// Whether any element of the chain is a `declSub` — used by the coverage
    /// driver to confirm the shape was reached by search.
    pub fn chain_has_declsub(&self, chain: &[Elem]) -> bool {
        chain.iter().any(|e| matches!(e, Elem::D(_, _, _)))
    }

    /// Whether the chain holds a base element whose rule is an unfold — the
    /// shape `demo_birth` consumes.
    pub fn chain_has_unfold(&self, chain: &[Elem]) -> bool {
        chain.iter().any(|e| {
            matches!(self.erule(e), Some(r) if r.is_unfold() || r == Rule::Adt)
        })
    }
}
