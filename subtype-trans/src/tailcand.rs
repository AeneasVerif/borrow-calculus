//! §21 — candidate **duplication-insensitive tails**.
//!
//! The current tail `(comp₂, comp₃) = (decl, mass)` is a **plain sum over the
//! chain's elements** (`SubtypeTMeasure.lean:838,:844`, ported in
//! `measure.rs::decl_mass`).  At the field descent a substituted declaration
//! field type can *duplicate* — a constructor with fields `(X, X)` at a large
//! `X` — so the child's tail can strictly **exceed** the parent's, killing any
//! `Descends` and forcing `comp₁` to pay.
//!
//! `comp₁` had exactly this disease (§64.2) and was cured by making it the
//! **cardinality of a set** of context-free skeletons (§65).  This module
//! scores the analogous cure for the tail: replace the sum by a
//! duplication-insensitive aggregate, and ask (a) does it ever rise, (b) does
//! it give a genuine `Descends` at the FIELD case, (c) does the lexicographic
//! whole `(comp₁, comp₂', comp₃')` strictly decrease everywhere.
//!
//! Values are **hash-consed** (`ValArena`), so structural identity of a value
//! *is* `ValId` equality; a `HashSet<ValId>` reachability walk yields the
//! set of distinct subterm-values for free — the exact `ustruct`-style
//! deduplication the supervisor asked for.

use std::collections::HashSet;

use crate::ctx::{Ctx, Weight};
use crate::elem::Elem;
use crate::measure::State;
use crate::value::{Val, ValId};

/// The five candidate tails, each a `(comp₂', comp₃')` pair.
///
/// * `sum`     — the current measure (control).
/// * `max`     — `(max_e edecl_size, max_e emass)`.
/// * `setcard` — `(|distinct decl subterm-values|, |distinct mass subterm-values|)`.
/// * `dmass`   — fix **only** `mass` to `setcard`, keep `decl = sum`.
/// * `xmass`   — fix **only** `mass` to `max`, keep `decl = sum`.
pub const TAIL_CANDS: [&str; 5] = ["sum", "max", "setcard", "dmass", "xmass"];

pub struct Tail {
    pub sum: (u32, u32),
    pub max: (u32, u32),
    pub setcard: (u32, u32),
}

impl Tail {
    /// The five candidate `(comp₂', comp₃')` pairs, aligned with `TAIL_CANDS`.
    pub fn vec(&self) -> [(u32, u32); 5] {
        [
            self.sum,
            self.max,
            self.setcard,
            (self.sum.0, self.setcard.1),
            (self.sum.0, self.max.1),
        ]
    }
}

impl Ctx {
    /// Walk the value DAG from `roots`, inserting every distinct subterm `ValId`
    /// into `acc`.  Interning makes structural identity `ValId` equality, so the
    /// final `acc.len()` is the count of **distinct** subterm-values.
    fn walk_vals(&self, roots: &[ValId], acc: &mut HashSet<ValId>) {
        let mut stack: Vec<ValId> = roots.to_vec();
        while let Some(v) = stack.pop() {
            if !acc.insert(v) {
                continue;
            }
            match self.vals.get(v) {
                Val::Lit | Val::Var(_) => {}
                Val::Box(a) | Val::Bot(a) | Val::MutL(a) | Val::ShrL(a) | Val::ShrB(a) => {
                    stack.push(*a)
                }
                Val::MutB(a, b) => {
                    stack.push(*a);
                    stack.push(*b);
                }
                Val::Tuple(xs) | Val::Adt(_, xs) => stack.extend(xs.iter().copied()),
                Val::Cons(_, _, xs, fs) => {
                    stack.extend(xs.iter().copied());
                    stack.extend(fs.iter().copied());
                }
            }
        }
    }

    /// Compute all three tail aggregates for `st`.  `sum` is exactly the current
    /// `decl_mass`; `max`/`setcard` draw from the *same* per-element sources the
    /// sum draws from (`edecl_size`/`emass` for the element pieces, and the
    /// same `F`/`FG` head extras), only aggregated differently.
    pub fn tail_cands(&mut self, st: &State) -> Tail {
        let sum = self.decl_mass(st);

        let mut decl_max = 0u32;
        let mut mass_max = 0u32;
        let mut decl_roots: Vec<ValId> = Vec::new();
        let mut mass_roots: Vec<ValId> = Vec::new();

        for e in st.chain() {
            decl_max = decl_max.max(self.edecl_size(e));
            mass_max = mass_max.max(self.emass(e));
            match e {
                // decl draws from the declaration-type values; mass from the
                // endpoint values the derivations range over.
                Elem::S(b) => {
                    decl_roots.push(b.sigma);
                    mass_roots.push(b.sigma);
                }
                Elem::F(_) => {}
                Elem::O(_, _) => {}
                Elem::D(sc, sp, _) => {
                    decl_roots.push(*sc);
                    decl_roots.push(*sp);
                }
                Elem::B(s) => {
                    if let Some(v) = self.sv_left(*s) {
                        mass_roots.push(v);
                    }
                    if let Some(v) = self.sv_right(*s) {
                        mass_roots.push(v);
                    }
                }
            }
        }

        // The `F`/`FG` head extras, mirroring `decl_mass`.
        match st {
            State::GC(_) => {}
            State::F(_, d) => {
                mass_max = mass_max.max(self.dsize(*d));
                if let Some(v) = self.d(*d).a {
                    mass_roots.push(v);
                }
                if let Some(v) = self.d(*d).b {
                    mass_roots.push(v);
                }
            }
            State::FG(_, sigma, qbar, td) => {
                decl_max = decl_max.max(self.vals.size_of(*sigma));
                let hw = self.occ_w(*sigma, &Weight::Qbar(qbar, td));
                mass_max = mass_max.max(hw);
                decl_roots.push(*sigma);
                mass_roots.push(*sigma);
                for &q in qbar.iter() {
                    if let Some(v) = self.d(q).a {
                        mass_roots.push(v);
                    }
                    if let Some(v) = self.d(q).b {
                        mass_roots.push(v);
                    }
                }
            }
        }

        let mut ds: HashSet<ValId> = HashSet::new();
        self.walk_vals(&decl_roots, &mut ds);
        let mut ms: HashSet<ValId> = HashSet::new();
        self.walk_vals(&mass_roots, &mut ms);

        Tail {
            sum,
            max: (decl_max, mass_max),
            setcard: (ds.len() as u32, ms.len() as u32),
        }
    }
}
