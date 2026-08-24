//! Normalisation and the transition relation.
//!
//! Port of `genchain_model_v2.py` lines 1171-1470 (`note`, `_hand_out`,
//! `_refl_sv`, `_bot_sv`, `_normalise`, `_peel_middle_loan`, `children`,
//! `children_GC`, `_loan_children`, `_promise_chain`, `_promise_chain_rev`)
//! and 1330-1660 (`children_adt`, `children_F`, `children_FG`).

use std::collections::BTreeSet;
use std::rc::Rc;

use crate::ctx::Ctx;
use crate::ctx::bump;
use crate::deriv::*;
use crate::elem::Elem;
use crate::err::{idx, Err, Res};
use crate::measure::State;
use crate::value::*;

/// Python renders a `set` of head names as a *sorted tuple* in the `unhandled`
/// histogram; a one-element tuple keeps its trailing comma.
fn heads_key(heads: &BTreeSet<Head>) -> String {
    // Python writes `tuple(sorted(heads))`, i.e. sorted by the rule **name**,
    // not by any internal order (`genchain_model_v2.py:1391`).
    let mut names: Vec<&str> = heads.iter().map(|h| h.py()).collect();
    names.sort_unstable();
    let parts: Vec<String> = names.iter().map(|h| format!("'{h}'")).collect();
    if parts.len() == 1 {
        format!("({},)", parts[0])
    } else {
        format!("({})", parts.join(", "))
    }
}

fn all_are(heads: &BTreeSet<Head>, f: impl Fn(Rule) -> bool) -> bool {
    heads.iter().all(|h| match h {
        Head::R(r) => f(*r),
        Head::Flip => false,
        Head::Both => false,
        Head::Mixed => false,
    })
}

impl Ctx {
    fn heads(&self, chain: &[Elem]) -> BTreeSet<Head> {
        chain.iter().map(|e| self.ehead(e)).collect()
    }

    // -----------------------------------------------------------------------
    // Normalisation, as Lean performs it — Python lines 1180-1275
    // -----------------------------------------------------------------------

    /// `_refl_sv` — Python line 1225.
    fn refl_sv(&mut self, pol: i8, a: ValId, b: ValId) -> Res<SvId> {
        let f = self.d0(Rule::Refl, Some(a), Some(b));
        let g = self.d0(Rule::Refl, Some(b), Some(a));
        self.mk_sv_desc(pol, Some(f), Some(g))
    }

    /// `_bot_sv`: `Gen.botTrivial`.  Python lines 1228-1244.
    ///
    /// The endpoints are left unknown: the model does not carry the argument
    /// lists a block is instantiated at for this element, so `_left_end` /
    /// `_right_end` report `None` and `check_composable` skips it.
    fn bot_sv(&mut self, pol: i8) -> Res<SvId> {
        let one = |c: &mut Ctx| {
            let f = c.d0(Rule::FBot, None, None);
            c.mk_d(Rule::Bot, None, None, vec![Kid::D(f)])
        };
        // Python evaluates `one()` **twice**, so the two halves are distinct
        // objects; `measure_union` counts by identity and `ustruct` by shape.
        let a = one(self);
        let b = one(self);
        self.mk_sv_desc(pol, Some(a), Some(b))
    }

    /// `_hand_out`: `Gen.handOut?` — Python lines 1187-1222.
    ///
    /// ⚠⚠ **`Gen.handOut?` recurses through `flip` and `both`**, read at source
    /// (`Step/Normalise.lean:244`):
    /// ```text
    ///   | .flip g₀   => (Gen.handOut? g₀).map fun w => ⟨.flip w.1, …⟩
    ///   | .both g₀ g₁ => ((Gen.handOut? g₀).map (.both · g₁)).orElse
    ///                      (fun _ => (Gen.handOut? g₁).map (.both g₀ ·))
    ///   | _ => none
    /// ```
    /// The model used to match the **raw** element (`let Elem::S(b) = e else
    /// none`), so a `.flip (.subst …)` was a *permanent* premise-family
    /// reference no normalisation could ever discharge.  §40 gave the
    /// `fmutBorrow` splice real flips (`promise_chain_rev`), and from then on
    /// every `fg` chain carried a mirrored flipped block: the family's last
    /// reference could never be handed out, so §32.5's 1 → 2 rise on `comp₁`
    /// was unreachable **by model defect**, not by the calculus.
    ///
    /// ⚠ Do not confuse this with `Gen.pushFlip?`, whose `.subst` arm really is
    /// `none` under a flip (`push_flip` below) — that is a *different* view.
    pub fn hand_out(&mut self, e: &Elem) -> Res<Option<Elem>> {
        self.last_handout_fam = None;
        match e {
            Elem::F(inner) => {
                let inner = inner.clone();
                return Ok(self
                    .hand_out(&inner)?
                    .map(|w| Elem::F(std::rc::Rc::new(w))));
            }
            Elem::O(g0, g1) => {
                let (g0, g1) = (g0.clone(), g1.clone());
                if let Some(w) = self.hand_out(&g0)? {
                    return Ok(Some(Elem::O(std::rc::Rc::new(w), g1)));
                }
                return Ok(self
                    .hand_out(&g1)?
                    .map(|v| Elem::O(g0, std::rc::Rc::new(v))));
            }
            _ => {}
        }
        let Elem::S(b) = e else { return Ok(None) };
        let b = b.clone();
        match self.vals.get(b.sigma).clone() {
            Val::Var(nm) => {
                let Some(j) = b.td.tyvar_index(nm) else {
                    return Ok(None);
                };
                if j >= self.fam(b.pbar).len() {
                    return Ok(None);
                }
                let p = self.fam(b.pbar)[j];
                if !vle(b.cpol, self.sv(p).variance) {
                    return Ok(None);
                }
                let out = self.sv_of_le(p, b.cpol)?;
                // the element is a premise of `pbar`, handed out: record the
                // family it came from, which is what a dedicated `Gen`
                // constructor would carry
                self.handed.insert(out, b.pbar);
                self.families.insert(b.pbar);
                self.cov_hit("family hand-out");
                self.last_handout_fam = Some(b.pbar);
                Ok(Some(Elem::B(out)))
            }
            Val::Lit => {
                // `Gen.litRefl`
                let l = self.lit();
                let sv = self.refl_sv(b.pol, l, l)?;
                Ok(Some(Elem::B(sv)))
            }
            Val::Bot(_) => {
                // `Gen.botTrivial`: NOT reflexivity — the endpoints differ
                // (defect 4) — so this element survives the reflexivity drop.
                let sv = self.bot_sv(b.pol)?;
                Ok(Some(Elem::B(sv)))
            }
            _ => Ok(None),
        }
    }

    /// `_normalise`: one normalisation step, or `None`.  Python lines 1247-1268.
    ///
    /// Hand out **before** dropping, matching `GenChain.normaliseFull`.
    /// `keep_one` is set for a `GC` state, where a one-element chain is the
    /// answer (`Gen.denote`) and is never dropped.
    /// **`Gen.pushFlip?`** (`PushFlip.lean:95`), read at source.  The arms that
    /// matter: `.base`, `.subst` and `.declSub` all answer `none`, and
    /// `.flip g₀` recurses — so `.flip (.subst …)` is `none` **by `rfl`** and
    /// the flip survives normalisation.  A `.flip (.base h)` pushes to
    /// `.base h.reverseVariance` unless that is reflexive.
    pub fn push_flip(&mut self, e: &Elem) -> Res<Option<Elem>> {
        let Elem::F(inner) = e else { return Ok(None) };
        match inner.as_ref() {
            Elem::B(_) => {
                let r = self.eflip(inner)?;
                Ok(if self.ehead(&r).py() == "refl" {
                    None
                } else {
                    Some(r)
                })
            }
            Elem::F(_) => Ok(self
                .push_flip(inner)?
                .map(|w| Elem::F(std::rc::Rc::new(w)))),
            _ => Ok(None),
        }
    }

    /// `GenChain.pushFlips` — one pass; `None` when nothing moved.
    pub fn push_flips(&mut self, chain: &[Elem]) -> Res<Option<Vec<Elem>>> {
        let mut out = Vec::with_capacity(chain.len());
        let mut moved = false;
        for e in chain {
            match self.push_flip(e)? {
                Some(w) => {
                    out.push(w);
                    moved = true;
                }
                None => out.push(e.clone()),
            }
        }
        Ok(if moved { Some(out) } else { None })
    }

    pub fn normalise_push(&mut self, chain: &[Elem], keep_one: bool) -> Res<Option<Vec<Elem>>> {
        // `composeFuel` runs `normaliseFullFlip`; `forgetBackFuel` runs
        // `normaliseFull`, which does **not** push — `forgetDispatch` wants a
        // `Sublist` and `normaliseFullFlip` yields only a `Subperm`.
        if let Some(c) = self.push_flips(chain)? {
            return Ok(Some(c));
        }
        self.normalise(chain, keep_one)
    }

    fn normalise(&mut self, chain: &[Elem], keep_one: bool) -> Res<Option<Vec<Elem>>> {
        for i in 0..chain.len() {
            if let Some(h) = self.hand_out(&chain[i])? {
                let mut c: Vec<Elem> = chain[..i].to_vec();
                c.push(h);
                c.extend_from_slice(&chain[i + 1..]);
                if let Some(f) = self.last_handout_fam {
                    self.note_handout_last(&c, f);
                }
                return Ok(Some(c));
            }
        }
        if chain.len() > 1 || !keep_one {
            for i in 0..chain.len() {
                let e = chain[i].clone();
                if self.is_refl_deep(&e) {
                    let mut c: Vec<Elem> = chain[..i].to_vec();
                    c.extend_from_slice(&chain[i + 1..]);
                    return Ok(Some(c));
                }
            }
        }
        Ok(None)
    }

    /// **`Gen.isRefl?` (`Step/Normalise.lean:486`), read through `flip` and
    /// `both`.**
    ///
    /// ⚠⚠ **M2 (the refl half).** Lean's `isRefl?` has explicit
    ///
    /// ```lean
    /// | .flip g     => match g.isRefl? with | none => none | some h => some ⟨h.down.symm⟩
    /// | .both g g'  => match g.isRefl?, g'.isRefl? with
    ///                  | some h, _ => some ⟨h.down⟩ | _, some h => some ⟨h.down.symm⟩
    ///                  | _, _ => none
    /// ```
    ///
    /// arms — so a `flip(refl)` **is** reflexivity to Lean, and a `both` is
    /// reflexivity if **either** half is. The model's normalisation tested
    /// `ehead(e) == Head::R(Rule::Refl)`, and `ehead` answers `Head::Flip` on a
    /// flip and `Head::Both` on a `both`, so it called those chains
    /// normalisation-**stable** and handed them to the dispatch — where they
    /// were counted as fall-through. Every count taken from `lean_arm` without
    /// this correction is inflated.
    ///
    /// ⚠⚠ **The evidence was in the model's own generated table**:
    /// `GEN_FLIP_CLAUSES` records `("Gen.isRefl?", "Rec1")` — recursive under
    /// `flip`. Two files away, and unread. That is the same failure as M3's
    /// "evidence this function cannot supply".
    ///
    /// ⚠ Note the `both` arm is a **disjunction**, not a conjunction: matching
    /// it with `&&` would under-normalise exactly where the `.both` rewrite of
    /// `Gen.pushFlip?` puts things.
    pub fn is_refl_deep(&mut self, e: &Elem) -> bool {
        match e {
            Elem::F(x) => {
                let x = x.as_ref().clone();
                self.is_refl_deep(&x)
            }
            Elem::O(x, y) => {
                let (x, y) = (x.as_ref().clone(), y.as_ref().clone());
                self.is_refl_deep(&x) || self.is_refl_deep(&y)
            }
            _ => self.ehead(e) == Head::R(Rule::Refl),
        }
    }

    /// `_peel_middle_loan`: a loan strictly inside a chain (defect 6, §47.6).
    /// Python lines 1271-1295.
    pub fn peel_middle_loan(&mut self, chain: &[Elem]) -> Res<Option<Vec<Elem>>> {
        if chain.is_empty() {
            return Ok(None);
        }
        for i in 0..chain.len() - 1 {
            let (e, f) = (&chain[i], &chain[i + 1]);
            // ⚠⚠ **`Gen.pairContractBlk?` (`Step/BlockCancel.lean:125`).**
            //
            // `composeLoanCancel` was repointed from `GenChain.asLoanCancel?` to
            // `GenChain.asLoanCancelBlk?` (generated `COMPOSE_ARM_POLARITY`),
            // and `pairContractBlk? = pairContract? ∪ contractShrBlk?`.
            // `Gen.contractShrBlk?` (`:62`) fires on
            //
            //     [ base(covariant Subtype-SharedBorrow-Dead-Right),
            //       subst over a `.shrBorrow` declared type ]
            //
            // — a dead-right shared-borrow gate followed by a **block**. The
            // shipped `Gen.pairContract?` is base-only in every arm (`subst`,
            // `declSub`, `flip`, `both` all `exact none`), so this pair used to
            // reach the fall-through and now does not.
            //
            // ⚠ The right element being a `Gen.subst` is the whole point: the
            // model's pre-existing loop demanded `Elem::B` on *both* sides and
            // so could not represent this pair at all.
            // ⭐ ROW 1 — `Gen.contractShrBlk?`: COVARIANT `[gate, block]`, SHARED.
            if let (Elem::B(_), Elem::S(blk)) = (e, f) {
                let sigma_is_shr = self.vals.tag(blk.sigma) == Tag::ShrB;
                if sigma_is_shr
                    && self.epol(e) == COV
                    && self.erule(e) == Some(Rule::ShrBorrowDeadRight)
                {
                    // The contraction replaces the pair by a single re-applied
                    // gate element, reusing the gate's own `ForgettableT`.
                    let mut c: Vec<Elem> = chain[..i].to_vec();
                    c.push(e.clone());
                    c.extend_from_slice(&chain[i + 2..]);
                    return Ok(Some(c));
                }
            }
            // ⭐⭐ ROWS 2 AND 3 — **LANDED IN LEAN, PORTED HERE**
            // (`Step/BlockCancel.lean:371-373`):
            //
            //   ((contractShrBlk?  g h).orElse
            //     (fun _ => contractShrBlkContra? g h)).orElse
            //     (fun _ => contractMutBlkContra? g h)
            //
            // ⛔ Both new rows are CONTRAVARIANT `[block, gate]` — the BLOCK is
            // the LEFT element (`⚠ the **left** element must be the block: that
            // is what makes `comp₂` strict`), which is the mirror of row 1's
            // orientation. Row 2 is SHARED (`shrBorrowDeadRight`), row 3 is
            // MUTABLE (`mutBorrowDeadRight`).
            //
            // ⚠ The model previously had ONLY row 1, so both landed rows were
            // invisible to every instrument built on this dispatch.
            if let (Elem::S(blk), Elem::B(_)) = (e, f) {
                let tag = self.vals.tag(blk.sigma);
                let gate_pol_ok = self.epol(f) == CON;
                let shared_row =
                    tag == Tag::ShrB && self.erule(f) == Some(Rule::ShrBorrowDeadRight);
                let mutable_row =
                    tag == Tag::MutB && self.erule(f) == Some(Rule::MutBorrowDeadRight);
                if gate_pol_ok && (shared_row || mutable_row) {
                    let mut c: Vec<Elem> = chain[..i].to_vec();
                    c.push(f.clone());
                    c.extend_from_slice(&chain[i + 2..]);
                    return Ok(Some(c));
                }
            }
            let (Elem::B(se), Elem::B(sf)) = (e, f) else {
                continue;
            };
            let (se, sf) = (*se, *sf);
            if self.epol(e) != COV {
                continue;
            }
            match self.erule(f) {
                Some(r) if r.is_left_elim() => {}
                _ => continue,
            }
            match self.erule(e) {
                Some(r) if r.is_right_intro() => {
                    let a = self.sv_kid(se, 0)?;
                    let b = self.sv_kid(sf, 0)?;
                    let mut c: Vec<Elem> = chain[..i].to_vec();
                    c.push(Elem::B(a));
                    c.push(Elem::B(b));
                    c.extend_from_slice(&chain[i + 2..]);
                    return Ok(Some(c));
                }
                _ => {}
            }
        }
        Ok(None)
    }

    // -----------------------------------------------------------------------
    // Transitions
    // -----------------------------------------------------------------------

    pub fn children(&mut self, st: &State) -> Res<Vec<State>> {
        self.norm_step = false;
        match st {
            State::GC(c) => self.children_gc(c),
            State::F(c, hb) => self.children_f(c, *hb),
            State::FG(c, sigma, qbar, td) => {
                self.children_fg(c, *sigma, qbar.clone(), td.clone())
            }
        }
    }

    /// `children_GC` — Python lines 1310-1394.
    pub fn children_gc(&mut self, chain: &[Elem]) -> Res<Vec<State>> {
        if chain.len() <= 1 {
            return Ok(vec![]);
        }
        if let Some(c) = self.normalise_push(chain, true)? {
            self.norm_step = true;
            return Ok(vec![State::GC(c)]);
        }
        if let Some(c) = self.peel_middle_loan(chain)? {
            return Ok(vec![State::GC(c)]);
        }
        let last = chain[chain.len() - 1].clone();
        let first = chain[0].clone();
        if let Elem::B(sl) = last {
            if self.epol(&chain[chain.len() - 1]) == COV {
                let r = self.erule(&chain[chain.len() - 1]);
                let fwd = self.sv(sl).fwd;
                if let Some(r) = r {
                    if r.is_forget_right() {
                        let k = self.fwd_kid(fwd, 0)?;
                        return Ok(vec![State::F(chain[..chain.len() - 1].to_vec(), k)]);
                    }
                    if r == Rule::MutLoanRight {
                        let a = self.sv_kid(sl, 0)?;
                        let mut c: Vec<Elem> = chain[..chain.len() - 1].to_vec();
                        c.push(Elem::B(a));
                        let k = self.fwd_kid(fwd, 1)?;
                        return Ok(vec![
                            State::GC(c),
                            State::F(chain[..chain.len() - 1].to_vec(), k),
                        ]);
                    }
                    if r == Rule::MutLoanSame || r == Rule::ShrLoanRight {
                        let a = self.sv_kid(sl, 0)?;
                        let mut c: Vec<Elem> = chain[..chain.len() - 1].to_vec();
                        c.push(Elem::B(a));
                        return Ok(vec![State::GC(c)]);
                    }
                }
            }
        }
        if let Elem::B(sf) = first {
            if self.epol(&chain[0]) == COV {
                if let Some(r) = self.erule(&chain[0]) {
                    if r.is_left_elim() {
                        let a = self.sv_kid(sf, 0)?;
                        let mut c = vec![Elem::B(a)];
                        c.extend_from_slice(&chain[1..]);
                        return Ok(vec![State::GC(c)]);
                    }
                }
            }
        }
        let heads = self.heads(chain);
        if all_are(&heads, |r| r == Rule::ShrBorrow) {
            // `Subtype-SharedBorrow` has no `SubtypeT` premise; no recursion.
            return Ok(vec![]);
        }
        if all_are(&heads, |r| {
            r == Rule::MutBorrow || r == Rule::MutBorrowDeadRight
        }) {
            for (i, e) in chain.iter().enumerate() {
                if let Elem::B(s) = e {
                    if self.erule(e) == Some(Rule::MutBorrowDeadRight) && self.epol(e) == COV {
                        // the borrow is introduced here and only descended
                        // afterwards, so the composite is the same rule applied
                        // to the prefix
                        let fwd = self.sv(*s).fwd;
                        let k = self.fwd_kid(fwd, 0)?;
                        return Ok(vec![State::F(chain[..i].to_vec(), k)]);
                    }
                }
            }
            let curs = self.desc_all(chain, Tag::MutB, 1)?;
            let proms = self.promise_chain(chain)?;
            self.cov_hit("mutBorrow chain split");
            return Ok(vec![State::GC(proms), State::GC(curs)]);
        }
        if all_are(&heads, |r| r == Rule::Box) {
            let c = self.desc_all(chain, Tag::Box, 0)?;
            return Ok(vec![State::GC(c)]);
        }
        if all_are(&heads, Rule::is_mutloan_right) {
            return self.loan_children(chain, Tag::MutL);
        }
        if all_are(&heads, Rule::is_shrloan_right) {
            return self.loan_children(chain, Tag::ShrL);
        }
        if all_are(&heads, |r| r == Rule::Tuple) {
            let n = self.arity(&chain[0], Tag::Tuple)?;
            let mut out = Vec::with_capacity(n);
            for i in 0..n {
                out.push(State::GC(self.desc_all(chain, Tag::Tuple, i)?));
            }
            return Ok(out);
        }
        // ⚠⚠ **The ADT family reads *through* `Gen.flip`; the others do not.**
        // `asAdtArg?` / `asAdtField?` recurse under a flip and re-wrap the
        // result; `asMutLoan?` and friends carry a bare `| flip _ => none`.
        // Testing this arm against `ehead` (which answers `FLIP`) made the model
        // refuse where Lean accepts, and after §40 gave flips to the splice it
        // aborted every `bsplcF` and `consume` trial.
        let aheads: BTreeSet<Head> = chain
            .iter()
            .map(|e| self.ehead(crate::shapes::unflip(e)))
            .collect();
        if all_are(&aheads, |r| {
            matches!(r, Rule::Adt | Rule::Cons | Rule::AdtStruct | Rule::ConsAdt)
        }) {
            return self.children_adt(chain);
        }
        // ⚠⚠ **Lean's `composeFuel` does not crash when no arm applies — it
        // returns the `sorry`.**  Modelling that as an exception aborted the
        // whole trial, so after §40 gave the splice its flips the entire
        // `bsplcF` population (120/120) was discarded rather than *measured* as
        // reaching the fallback.  A chain carrying a `Gen.flip` over a `subst`
        // matches no structural guard except the ADT family, and every other
        // guard is a bare `| flip _ => none`; that is a **finding**, and it is
        // only visible if the walk survives it.
        self.note("GC", heads_key(&heads));
        bump(
            &mut self.sh.arms,
            format!("SORRY reached: GC {}", heads_key(&heads)),
        );
        bump(&mut self.sh.arms, "SORRY reached (total)");
        Ok(vec![])
    }

    /// `d.fwd.kids[i]` as a `D` — Python writes `last[1].fwd.kids[0]`, which is
    /// an `AttributeError` (uncaught) when `fwd` is `None`.
    fn fwd_kid(&self, fwd: Option<DId>, i: usize) -> Res<DId> {
        let d = fwd.ok_or_else(|| Err::Bug("fwd_kid: no forward half".into()))?;
        match idx(&self.d(d).kids, i, "fwd_kid")? {
            Kid::D(k) => Ok(*k),
            Kid::Sv(_) => Err(Err::Bug("fwd_kid: SV where D expected".into())),
        }
    }

    fn desc_all(&mut self, chain: &[Elem], tag: Tag, i: usize) -> Res<Vec<Elem>> {
        let mut out = Vec::with_capacity(chain.len());
        for e in chain {
            out.push(self.edesc(e, tag, i)?);
        }
        Ok(out)
    }

    /// `_loan_children` — Python lines 1167-1211 (after `MUTLOAN_RIGHT`).
    fn loan_children(&mut self, chain: &[Elem], tag: Tag) -> Res<Vec<State>> {
        let mut seen_struct = false;
        for e in chain {
            let intro = matches!(e, Elem::B(_))
                && self.erule(e).map(Rule::is_right_intro).unwrap_or(false);
            if intro && seen_struct {
                // an introduction's premise starts at the loan's *outside* and
                // a structural element's at its content, so the premise chain
                // does not compose
                self.note("GC", "('loan-chain', 'intro-after-struct')".to_string());
                return Err(Err::Unhandled(
                    "loan chain: introduction after a structural rule".into(),
                ));
            }
            seen_struct = seen_struct || !intro;
        }
        let mut inner = Vec::with_capacity(chain.len());
        for e in chain {
            let intro = matches!(e, Elem::B(_))
                && self.erule(e).map(Rule::is_right_intro).unwrap_or(false);
            if intro {
                let Elem::B(s) = e else { unreachable!() };
                let k = self.sv_kid(*s, 0)?;
                inner.push(Elem::B(k));
            } else {
                inner.push(self.edesc(e, tag, 0)?);
            }
        }
        let mut out = vec![State::GC(inner)];
        for (i, e) in chain.iter().enumerate() {
            if let Elem::B(s) = e {
                if self.erule(e) == Some(Rule::MutLoanRight) && self.epol(e) == COV {
                    let fwd = self.sv(*s).fwd;
                    let k = self.fwd_kid(fwd, 1)?;
                    out.push(State::F(chain[..i].to_vec(), k));
                }
            }
        }
        Ok(out)
    }

    /// `_promise_chain` — Python lines 1236-1249 (after `eflip`).
    fn promise_chain(&mut self, chain: &[Elem]) -> Res<Vec<Elem>> {
        self.desc_all(chain, Tag::MutB, 0)
    }

    /// `_promise_chain_rev`: reversed and flipped — the order the
    /// `Forgettable-MutableBorrow` sandwich needs.
    fn promise_chain_rev(&mut self, chain: &[Elem]) -> Res<Vec<Elem>> {
        let mut out = Vec::with_capacity(chain.len());
        // ⚠⚠ **`GenChain.reverse` wraps every element in a real `Gen.flip`**
        // (`SubtypeTGen.lean:447` — `.cons g.flip acc`), read at source.  This
        // used to call `eflip`, which *pre-applies* the flip and so made it
        // invisible.  §205.5 named the trigger "any driver putting a flip into a
        // `GC` chain"; the splice is exactly that.
        for e in chain.iter().rev() {
            let d = self.edesc(e, Tag::MutB, 0)?;
            out.push(Elem::F(std::rc::Rc::new(d)));
        }
        Ok(out)
    }

    /// `children_adt` — Python lines 1330-1360.
    fn children_adt(&mut self, chain: &[Elem]) -> Res<Vec<State>> {
        let (t, n) = self.decl_of(chain);
        let Some(t) = t.filter(|t| self.decls.contains(*t)) else {
            self.note("GC", "('adt', 'no-decl')".to_string());
            return Err(Err::Unhandled("GC adt no decl".into()));
        };
        let td = self.decls.get(t)?.clone();
        let mut hdr = Vec::with_capacity(chain.len());
        for e in chain {
            hdr.push(self.header(e)?);
        }
        let mut out = Vec::new();
        for i in 0..td.tyvars.len() {
            out.push(State::GC(self.desc_all(&hdr, Tag::Adt, i)?));
        }
        // The fields are compared whenever *either* end is a constructor value.
        let left_cons = self.eshape(&chain[0]).0 == Some(Tag::Cons);
        let right_cons = self.eshape(&chain[chain.len() - 1]).1 == Some(Tag::Cons);
        if !(left_cons || right_cons) {
            return Ok(out);
        }
        let Some(n) = n.filter(|n| *n < td.ctors.len()) else {
            self.note("GC", "('adt', 'no-ctor')".to_string());
            return Err(Err::Unhandled("GC adt no ctor".into()));
        };
        for k in 0..td.ctors[n].len() {
            let mut c = Vec::with_capacity(chain.len());
            for e in chain {
                c.push(self.field(e, &td, n, k)?);
            }
            // §50 link 3: probe the **field chain** as it is built — this is
            // exactly the population `composeFuel` demands `Fresh` of.
            self.dfield_probe(&c);
            out.push(State::GC(c));
        }
        Ok(out)
    }

    /// `_struct_ctor` — the constructor index a `Forgettable-Struct` target
    /// names.
    ///
    /// ⚠ **The first half of §76.4's blindness.**  `forgetStructFront`
    /// (`ForgetBack.lean:678`) runs on a chain that is a **folded ADT at both
    /// ends** — `Subtype-Adt` carrying `Forgettable-Struct` — and
    /// `Forgettable-Struct`'s own `hone : (D.lookup T).constructors.length = 1`
    /// names constructor `0` with no `.cons` value anywhere.  `decl_of` reports
    /// a constructor index only when some *endpoint* is a `.cons`, so the model
    /// raised `Unhandled("F adt no ctor")` on exactly the state the arm exists
    /// for.
    fn struct_ctor(hrule: Rule, td: &Decl, n: Option<usize>) -> Option<usize> {
        if n.is_none() && hrule == Rule::FStruct && td.ctors.len() == 1 {
            return Some(0);
        }
        n
    }

    /// `children_F`: transport forgettability backwards along a mixed chain.
    /// Python lines 1363-1449.
    pub fn children_f(&mut self, chain: &[Elem], hb: DId) -> Res<Vec<State>> {
        if chain.is_empty() {
            return Ok(vec![]);
        }
        let hrule = self.d(hb).rule;
        if matches!(
            hrule,
            Rule::FLit | Rule::FVar | Rule::FShrBorrow | Rule::FBot
        ) {
            return Ok(vec![]);
        }
        if let Some(c) = { let r = self.normalise(chain, false)?; if r.is_some() { self.norm_step = true; } r } {
            return Ok(vec![State::F(c, hb)]);
        }
        if let Some(c) = self.peel_middle_loan(chain)? {
            return Ok(vec![State::F(c, hb)]);
        }
        let lastix = chain.len() - 1;
        if let Elem::B(sl) = chain[lastix] {
            if self.epol(&chain[lastix]) == COV {
                let fwd = self.sv(sl).fwd;
                if let Some(r) = self.erule(&chain[lastix]) {
                    if r.is_forget_right() {
                        let k = self.fwd_kid(fwd, 0)?;
                        return Ok(vec![State::F(chain[..lastix].to_vec(), k)]);
                    }
                    if r == Rule::MutLoanSame || r == Rule::ShrLoanRight {
                        // the chain now ends at the loan's *content*, so the
                        // forgettability target must be peeled with it
                        if !matches!(hrule, Rule::FMutLoan | Rule::FShrLoan) {
                            self.note(
                                "F",
                                format!("('{}', '{}', 'loan-peel-target')", r.py(), hrule.py()),
                            );
                            return Err(Err::Unhandled("F loan peel: target is not a loan".into()));
                        }
                        let a = self.sv_kid(sl, 0)?;
                        let mut c: Vec<Elem> = chain[..lastix].to_vec();
                        c.push(Elem::B(a));
                        let k = self.hb_kid(hb, 0)?;
                        return Ok(vec![State::F(c, k)]);
                    }
                    if r == Rule::MutLoanRight {
                        let k = self.fwd_kid(fwd, 1)?;
                        return Ok(vec![State::F(chain[..lastix].to_vec(), k)]);
                    }
                }
            }
        }
        if let Elem::B(sf) = chain[0] {
            if self.epol(&chain[0]) == COV {
                if let Some(r) = self.erule(&chain[0]) {
                    if r.is_left_elim() {
                        let a = self.sv_kid(sf, 0)?;
                        let mut c = vec![Elem::B(a)];
                        c.extend_from_slice(&chain[1..]);
                        return Ok(vec![State::F(c, hb)]);
                    }
                }
            }
        }
        let heads = self.heads(chain);
        if hrule == Rule::FBox && all_are(&heads, |r| r == Rule::Box) {
            let c = self.desc_all(chain, Tag::Box, 0)?;
            let k = self.hb_kid(hb, 0)?;
            return Ok(vec![State::F(c, k)]);
        }
        if hrule == Rule::FMutLoan && all_are(&heads, |r| r == Rule::MutLoan) {
            let c = self.desc_all(chain, Tag::MutL, 0)?;
            let k = self.hb_kid(hb, 0)?;
            return Ok(vec![State::F(c, k)]);
        }
        if hrule == Rule::FShrLoan && all_are(&heads, |r| r == Rule::ShrLoan) {
            let c = self.desc_all(chain, Tag::ShrL, 0)?;
            let k = self.hb_kid(hb, 0)?;
            return Ok(vec![State::F(c, k)]);
        }
        if hrule == Rule::FTuple && all_are(&heads, |r| r == Rule::Tuple) {
            let nk = self.d(hb).kids.len();
            let mut out = Vec::with_capacity(nk);
            for i in 0..nk {
                let c = self.desc_all(chain, Tag::Tuple, i)?;
                let k = self.hb_kid(hb, i)?;
                out.push(State::F(c, k));
            }
            return Ok(out);
        }
        if matches!(hrule, Rule::FMutBorrow | Rule::FMutBorrowEndable)
            && all_are(&heads, |r| r == Rule::MutBorrow)
        {
            let proms = self.promise_chain_rev(chain)?;
            let curs = self.desc_all(chain, Tag::MutB, 1)?;
            let k0 = self.hb_kid(hb, 0)?;
            let sv = self.mk_sv(COV, Some(k0), None)?;
            let mut c = curs.clone();
            c.push(Elem::B(sv));
            c.extend(proms);
            self.cov_hit("fmutBorrow sandwich");
            let mut res = vec![State::GC(c)];
            if hrule == Rule::FMutBorrow {
                let k1 = self.hb_kid(hb, 1)?;
                res.push(State::F(curs, k1));
            }
            return Ok(res);
        }
        if matches!(hrule, Rule::FAdt | Rule::FCons | Rule::FStruct)
            && all_are(&heads, |r| {
                matches!(r, Rule::Adt | Rule::Cons | Rule::AdtStruct | Rule::ConsAdt)
            })
        {
            let (t, n) = self.decl_of(chain);
            let Some(t) = t.filter(|t| self.decls.contains(*t)) else {
                self.note("F", format!("('{}', 'no-decl')", hrule.py()));
                return Err(Err::Unhandled("F adt no decl".into()));
            };
            let td = self.decls.get(t)?.clone();
            let nkids = self.d(hb).kids.len();
            if self.eshape(&chain[0]).0 == Some(Tag::Adt) {
                if hrule == Rule::FAdt {
                    let mut hdr = Vec::with_capacity(chain.len());
                    for e in chain {
                        hdr.push(self.header(e)?);
                    }
                    let mut out = Vec::new();
                    for i in 0..nkids.min(td.tyvars.len()) {
                        let c = self.desc_all(&hdr, Tag::Adt, i)?;
                        let k = self.hb_kid(hb, i)?;
                        out.push(State::F(c, k));
                    }
                    return Ok(out);
                }
                let n = Self::struct_ctor(hrule, &td, n);
                let Some(n) = n.filter(|n| *n < td.ctors.len()) else {
                    self.note("F", format!("('{}', 'no-ctor')", hrule.py()));
                    return Err(Err::Unhandled("F adt no ctor".into()));
                };
                let mut out = Vec::new();
                for k in 0..nkids.min(td.ctors[n].len()) {
                    let mut c = Vec::with_capacity(chain.len());
                    for e in chain {
                        c.push(self.field(e, &td, n, k)?);
                    }
                    let kk = self.hb_kid(hb, k)?;
                    out.push(State::F(c, kk));
                }
                return Ok(out);
            }
            let Some(n) = n.filter(|n| *n < td.ctors.len()) else {
                self.note("F", format!("('{}', 'no-ctor')", hrule.py()));
                return Err(Err::Unhandled("F adt no ctor".into()));
            };
            if matches!(hrule, Rule::FCons | Rule::FStruct) {
                let mut out = Vec::new();
                for k in 0..nkids.min(td.ctors[n].len()) {
                    let mut c = Vec::with_capacity(chain.len());
                    for e in chain {
                        c.push(self.field(e, &td, n, k)?);
                    }
                    let kk = self.hb_kid(hb, k)?;
                    out.push(State::F(c, kk));
                }
                return Ok(out);
            }
            // `Forgettable-Cons` on the head needs its fields forgettable, but
            // the target is folded: the field types are forgettable only
            // through a forgettability **block** (§23.1).
            let qbar: Rc<Vec<DId>> = Rc::new(
                self.d(hb)
                    .kids
                    .iter()
                    .map(|k| match k {
                        Kid::D(x) => Ok(*x),
                        Kid::Sv(_) => Err(Err::Bug("children_f: SV kid in qbar".into())),
                    })
                    .collect::<Res<Vec<DId>>>()?,
            );
            let mut out = Vec::new();
            for k in 0..td.ctors[n].len() {
                let mut c = Vec::with_capacity(chain.len());
                for e in chain {
                    c.push(self.field(e, &td, n, k)?);
                }
                let sigma = td.ctors[n][k];
                out.push(State::FG(c, sigma, qbar.clone(), td.clone()));
            }
            return Ok(out);
        }
        // ⚠ §49: `forgetDispatch`'s terminal.  Like `composeFuel`'s, it is a
        // fall-through and not a crash — `forgetBackFuel` returns `none` and the
        // caller deals with it — so modelling it as an exception discarded the
        // very population a coverage survey needs.  `children_f` already
        // dispatches on the **normalised** chain (`normalise`, *not*
        // `normalise_push`), matching `forgetBackFuel`, which runs
        // `normaliseFull` and not `normaliseFullFlip` (§35).
        self.note("F", format!("('{}', {})", hrule.py(), heads_key(&heads)));
        bump(
            &mut self.sh.arms,
            format!("FDISPATCH fell through: F ('{}', {})", hrule.py(), heads_key(&heads)),
        );
        bump(&mut self.sh.arms, "FDISPATCH fell through (total)");
        Ok(vec![])
    }

    fn hb_kid(&self, hb: DId, i: usize) -> Res<DId> {
        match idx(&self.d(hb).kids, i, "hb.kids")? {
            Kid::D(k) => Ok(*k),
            Kid::Sv(_) => Err(Err::Bug("hb_kid: SV where D expected".into())),
        }
    }

    /// `children_FG`: as `F`, but the target's forgettability is a **block**.
    /// Python lines 1452-1530.
    pub fn children_fg(
        &mut self,
        chain: &[Elem],
        sigma: ValId,
        qbar: Rc<Vec<DId>>,
        td: Rc<Decl>,
    ) -> Res<Vec<State>> {
        let tag = self.vals.tag(sigma);
        if tag == Tag::Var {
            let Val::Var(nm) = *self.vals.get(sigma) else {
                unreachable!()
            };
            let Some(j) = td.tyvar_index(nm) else {
                return Ok(vec![]);
            };
            return Ok(if !chain.is_empty() && j < qbar.len() {
                vec![State::F(chain.to_vec(), qbar[j])]
            } else {
                vec![]
            });
        }
        if tag == Tag::Lit || tag == Tag::Bot {
            return Ok(vec![]);
        }
        if chain.is_empty() {
            return Ok(vec![]);
        }
        if let Some(c) = { let r = self.normalise(chain, false)?; if r.is_some() { self.norm_step = true; } r } {
            return Ok(vec![State::FG(c, sigma, qbar, td)]);
        }
        if let Some(c) = self.peel_middle_loan(chain)? {
            return Ok(vec![State::FG(c, sigma, qbar, td)]);
        }
        let lastix = chain.len() - 1;
        if let Elem::B(sl) = chain[lastix] {
            if self.epol(&chain[lastix]) == COV {
                let fwd = self.sv(sl).fwd;
                if let Some(r) = self.erule(&chain[lastix]) {
                    if r.is_forget_right() {
                        let k = self.fwd_kid(fwd, 0)?;
                        return Ok(vec![State::F(chain[..lastix].to_vec(), k)]);
                    }
                    if r == Rule::MutLoanSame || r == Rule::ShrLoanRight {
                        if tag != Tag::MutL && tag != Tag::ShrL {
                            self.note(
                                "FG",
                                format!("('{}', '{}', 'loan-peel-target')", r.py(), tag.py()),
                            );
                            return Err(Err::Unhandled(
                                "FG loan peel: target is not a loan".into(),
                            ));
                        }
                        let a = self.sv_kid(sl, 0)?;
                        let mut c: Vec<Elem> = chain[..lastix].to_vec();
                        c.push(Elem::B(a));
                        let inner = self.component(sigma, tag, 0)?;
                        return Ok(vec![State::FG(c, inner, qbar, td)]);
                    }
                    if r == Rule::MutLoanRight {
                        let k = self.fwd_kid(fwd, 1)?;
                        return Ok(vec![State::F(chain[..lastix].to_vec(), k)]);
                    }
                }
            }
        }
        if let Elem::B(sf) = chain[0] {
            if self.epol(&chain[0]) == COV {
                if let Some(r) = self.erule(&chain[0]) {
                    if r.is_left_elim() {
                        let a = self.sv_kid(sf, 0)?;
                        let mut c = vec![Elem::B(a)];
                        c.extend_from_slice(&chain[1..]);
                        return Ok(vec![State::FG(c, sigma, qbar, td)]);
                    }
                }
            }
        }
        let heads = self.heads(chain);
        if tag == Tag::Box && all_are(&heads, |r| r == Rule::Box) {
            let c = self.desc_all(chain, Tag::Box, 0)?;
            let inner = self.component(sigma, Tag::Box, 0)?;
            return Ok(vec![State::FG(c, inner, qbar, td)]);
        }
        if tag == Tag::MutL && all_are(&heads, |r| r == Rule::MutLoan) {
            let c = self.desc_all(chain, Tag::MutL, 0)?;
            let inner = self.component(sigma, Tag::MutL, 0)?;
            return Ok(vec![State::FG(c, inner, qbar, td)]);
        }
        if tag == Tag::ShrL && all_are(&heads, |r| r == Rule::ShrLoan) {
            let c = self.desc_all(chain, Tag::ShrL, 0)?;
            let inner = self.component(sigma, Tag::ShrL, 0)?;
            return Ok(vec![State::FG(c, inner, qbar, td)]);
        }
        if tag == Tag::Tuple && all_are(&heads, |r| r == Rule::Tuple) {
            let Val::Tuple(xs) = self.vals.get(sigma).clone() else {
                unreachable!()
            };
            let mut out = Vec::with_capacity(xs.len());
            for (i, s) in xs.iter().enumerate() {
                let c = self.desc_all(chain, Tag::Tuple, i)?;
                out.push(State::FG(c, *s, qbar.clone(), td.clone()));
            }
            return Ok(out);
        }
        if tag == Tag::MutB && all_are(&heads, |r| r == Rule::MutBorrow) {
            // `Forgettable-MutableBorrow` needs `σ_c[A] ≤ σ_p[A]`: the
            // declaration's own derivation, carried symbolically as a `("d", …)`
            // element rather than materialised (§26.2).
            let Val::MutB(sp, sc) = *self.vals.get(sigma) else {
                unreachable!()
            };
            let proms = self.promise_chain_rev(chain)?;
            let curs = self.desc_all(chain, Tag::MutB, 1)?;
            let mut c = curs.clone();
            c.push(Elem::D(sc, sp, COV));
            c.extend(proms);
            self.cov_hit("fmutBorrow sandwich");
            self.note_declsub(sc, sp);
            return Ok(vec![
                State::GC(c),
                State::FG(curs, sc, qbar, td),
            ]);
        }
        if tag == Tag::Adt
            && all_are(&heads, |r| {
                matches!(r, Rule::Adt | Rule::Cons | Rule::AdtStruct | Rule::ConsAdt)
            })
        {
            let (t, n) = self.decl_of(chain);
            let Val::Adt(uname, uargs) = self.vals.get(sigma).clone() else {
                unreachable!()
            };
            let ud = self.decls.get(uname)?.clone();
            if self.eshape(&chain[lastix]).1 == Some(Tag::Adt) {
                let mut hdr = Vec::with_capacity(chain.len());
                for e in chain {
                    hdr.push(self.header(e)?);
                }
                let mut out = Vec::with_capacity(uargs.len());
                for (i, s) in uargs.iter().enumerate() {
                    let c = self.desc_all(&hdr, Tag::Adt, i)?;
                    out.push(State::FG(c, *s, qbar.clone(), td.clone()));
                }
                return Ok(out);
            }
            let ok = match (t, n) {
                (Some(t), Some(n)) => {
                    self.decls.contains(t) && n < self.decls.get(t)?.ctors.len()
                }
                _ => false,
            };
            if !ok {
                self.note("FG", "('adt', 'no-ctor')".to_string());
                return Err(Err::Unhandled("FG adt no ctor".into()));
            }
            let (t, n) = (t.unwrap(), n.unwrap());
            let ctd = self.decls.get(t)?.clone();
            let nf = idx(&ud.ctors, n, "FG adt: inner ctor")?.len();
            let mut out = Vec::with_capacity(nf);
            for k in 0..nf {
                let mut c = Vec::with_capacity(chain.len());
                for e in chain {
                    c.push(self.field(e, &ctd, n, k)?);
                }
                let ft = ud.ctors[n][k];
                let s2 = self.subst_decl(&ud, &uargs, ft);
                out.push(State::FG(c, s2, qbar.clone(), td.clone()));
            }
            return Ok(out);
        }
        self.note("FG", format!("('{}', {})", tag.py(), heads_key(&heads)));
        Err(Err::Unhandled(format!(
            "FG {} {}",
            tag.py(),
            heads_key(&heads)
        )))
    }

    /// §4 coverage: classify a newly born `declSub` element.
    fn note_declsub(&mut self, sc: ValId, sp: ValId) {
        self.cov_hit("declSub born");
        let (a, b) = (self.vals.tag(sc), self.vals.tag(sp));
        if (a == Tag::Cons) != (b == Tag::Cons) && (a == Tag::Adt || b == Tag::Adt) {
            self.cov_hit("declSub laundering foldedness (§59)");
            if self.declsub_witness.len() < 5 {
                let sw = format!(
                    "declSub laundering: σ_c = {}   σ_p = {}",
                    self.fmt_val(sc),
                    self.fmt_val(sp)
                );
                self.declsub_witness.push(sw);
            }
        }
        if a == Tag::Adt && b == Tag::Adt {
            self.cov_hit("declSub both folded (§61)");
        }
    }
}
