/-
  BorrowCheck.BC.Proofs.Transitivity.Scratch.FrontWalk —
  **a scratch experiment, not part of the construction.**

  Item (c), the contravariant half.  See `reports/report-c-investigation.md`.

  The *construction* now lives in `BorrowCheck.BC.Proofs.Transitivity.FrontWalk`
  and is **wired**: `composeForgetGateContra` and `composeMutLoanRightContra`
  (`SubtypeTCompose.lean`) call `GenChain.forgetGateFrontWalk?` and
  `GenChain.mutLoanRightForgetFrontWalk?`.

  What is left here is the part that depends on the *coverage* vocabulary of
  `Scratch/ForgetCoverage.lean`, and therefore cannot live upstream: the
  reduction from a chain-level `F`-side obligation to a one-element one, and the
  facts that explain why the backward reading is `Gen.frontStep` rather than
  `Gen.flip`.

  ## The result

  `composeForgetGateContra_isSome_of_walk`: given item (b) — `forgetBack` total on
  **all-`base` one-element chains** — the contravariant gate case answers `some`
  on every normalised chain whose first element applies `Subtype-Bot`,
  `Subtype-MutableBorrow-Dead-Right` or `Subtype-SharedBorrow-Dead-Right`, at
  **every chain length**, with no condition on the tail.

  ⚠ Item (b) is the only hypothesis.  Nothing here assumes a chain-length bound,
  a reachability fact, or any particular resolution of the splice.
-/
import BorrowCheck.BC.Proofs.Transitivity.Scratch.ForgetCoverage

namespace BorrowCheck.BC

variable {D : DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx}

/-! ## §1 — ✅ The reduction: chain-level becomes one-element

`Coverage.ForgetBackTotalOn` is R-c's conclusion.  The walk needs it at exactly
the one-element chains it builds, and at nothing else.
-/

/-- **Which one-element chains the walk meets.**  `.single g.frontStep` for every
    element `g` of the contravariant tail — nothing more. -/
def GenChain.WalkMeets
    (P : ∀ {Γ' : LftCtx} {a' b' : Value},
      GenChain D Δ Γ' .covariant a' b' → Prop) :
    {m b : Value} → GenChain D Δ Γ .contravariant m b → Prop
  | _, _, .single g => P (GenChain.single g.frontStep)
  | _, _, .cons g t => P (GenChain.single g.frontStep) ∧ GenChain.WalkMeets P t

/-- ✅✅ **The reduction.**  If `forgetBack` is total on the one-element chains the
    walk meets, the walk answers `some` — at **every** chain length.  This is
    what removes the multi-element obligation from item (c). -/
theorem GenChain.forgetFrontWalk?_isSome_of_totalOn {ins : Bool}
    (gc : FrozenGC D Δ)
    (P : ∀ {Γ' : LftCtx} {a' b' : Value},
      GenChain D Δ Γ' .covariant a' b' → Prop)
    (hT : Coverage.ForgetBackTotalOn (D := D) (Δ := Δ) P) :
    ∀ {m b : Value} (t : GenChain D Δ Γ .contravariant m b)
      (hf : ForgettableT D Δ Γ ins m), GenChain.WalkMeets P t →
      (GenChain.forgetFrontWalk? gc t hf).isSome = true
  | _, _, .single g, hf, hP => hT (GenChain.single g.frontStep) hf gc hP
  | _, _, .cons g t, hf, hP => by
      have hstep := hT (GenChain.single g.frontStep) hf gc hP.1
      obtain ⟨hf₁, hx⟩ := Option.isSome_iff_exists.mp hstep
      simp only [GenChain.forgetFrontWalk?, hx]
      exact GenChain.forgetFrontWalk?_isSome_of_totalOn gc P hT t hf₁ hP.2

/-- ✅✅ **And the domain obligation is discharged unconditionally.**  Every
    one-element chain the walk builds is all-`base` — item (a)'s original domain
    — with **no hypothesis on the contravariant tail at all**: no `AllUses`, no
    `Normal`, no `NoRefl`, no bound on the chain's length. -/
theorem GenChain.walkMeets_allBase :
    ∀ {m b : Value} (t : GenChain D Δ Γ .contravariant m b),
      GenChain.WalkMeets (D := D) (Δ := Δ)
        (fun {_ _ _} c => c.AllUses GenKinds.allBase) t
  | _, _, .single _ => trivial
  | _, _, .cons _ t => ⟨trivial, GenChain.walkMeets_allBase t⟩

/-- ✅✅✅ **Item (c)'s contravariant half, reduced to item (a)'s domain.** -/
theorem GenChain.forgetFrontWalk?_isSome_allBase {ins : Bool} (gc : FrozenGC D Δ)
    (hT : Coverage.ForgetBackTotalOn (D := D) (Δ := Δ)
      (fun {_ _ _} c => c.AllUses GenKinds.allBase))
    {m b : Value} (t : GenChain D Δ Γ .contravariant m b)
    (hf : ForgettableT D Δ Γ ins m) :
    (GenChain.forgetFrontWalk? gc t hf).isSome = true :=
  GenChain.forgetFrontWalk?_isSome_of_totalOn gc _ hT t hf
    (GenChain.walkMeets_allBase t)

/-- ✅✅ …and the dispatched form is **both** complete (by construction, upstream)
    **and** total.  No trade-off. -/
theorem GenChain.forgetFrontWalkOr?_isSome_allBase {ins : Bool}
    (gc : FrozenGC D Δ)
    (hT : Coverage.ForgetBackTotalOn (D := D) (Δ := Δ)
      (fun {_ _ _} c => c.AllUses GenKinds.allBase))
    {m b : Value} (t : GenChain D Δ Γ .contravariant m b)
    (hf : ForgettableT D Δ Γ ins m) :
    (GenChain.forgetFrontWalkOr? gc t hf).isSome = true := by
  have hw := GenChain.forgetFrontWalk?_isSome_allBase gc hT t hf
  obtain ⟨r, hr⟩ := Option.isSome_iff_exists.mp hw
  simp only [GenChain.forgetFrontWalkOr?]
  cases hc : forgetBack t.reverse hf gc with
  | none => simp only [hr]; rfl
  | some _ => rfl

/-- ✅ The covariant one-element step is total too, because its fallback is an
    all-`base` one-element chain. -/
theorem Gen.forgetStepOr?_isSome_allBase {ins : Bool} (gc : FrozenGC D Δ)
    (hT : Coverage.ForgetBackTotalOn (D := D) (Δ := Δ)
      (fun {_ _ _} c => c.AllUses GenKinds.allBase))
    {a b : Value} (g : Gen D Δ Γ .covariant a b)
    (hf : ForgettableT D Δ Γ ins b) :
    (Gen.forgetStepOr? gc g hf).isSome = true := by
  have hm := hT (GenChain.single g.materialise) hf gc trivial
  simp only [Gen.forgetStepOr?]
  cases hc : forgetBack (GenChain.single g) hf gc with
  | none => exact hm
  | some _ => rfl

/-! ## §2 — ✅ The two wired views fire -/

/-- ✅ **The contravariant gate view answers `some` whenever the head is a gated
    rule.** -/
theorem GenChain.forgetGateFrontWalk?_isSome (hD : D.WellFormed)
    (gc : FrozenGC D Δ)
    (hT : Coverage.ForgetBackTotalOn (D := D) (Δ := Δ)
      (fun {_ _ _} c => c.AllUses GenKinds.allBase))
    {a m b : Value} (g : Gen D Δ Γ .contravariant a m)
    (t : GenChain D Δ Γ .contravariant m b) (hwb : b.WellFormed D Δ)
    (hg : g.asForgetGateFirst?.isSome = true) :
    (GenChain.forgetGateFrontWalk? hD gc (GenChain.cons g t) hwb).isSome = true := by
  obtain ⟨v, hv⟩ := Option.isSome_iff_exists.mp hg
  have hw := GenChain.forgetFrontWalkOr?_isSome_allBase (ins := false) gc hT t v.2
  obtain ⟨hfb, hx⟩ := Option.isSome_iff_exists.mp hw
  simp only [GenChain.forgetGateFrontWalk?, hv, hx]
  rfl

/-- ✅ The same for `Subtype-MutableLoan-Right` read at the chain's head. -/
theorem GenChain.mutLoanRightForgetFrontWalk?_isSome (gc : FrozenGC D Δ)
    (hT : Coverage.ForgetBackTotalOn (D := D) (Δ := Δ)
      (fun {_ _ _} c => c.AllUses GenKinds.allBase))
    {a m b : Value} (g : Gen D Δ Γ .contravariant a m)
    (t : GenChain D Δ Γ .contravariant m b)
    (hg : g.asMutLoanRightFirst?.isSome = true) :
    (GenChain.mutLoanRightForgetFrontWalk? gc (GenChain.cons g t)).isSome = true := by
  obtain ⟨w, hv⟩ := Option.isSome_iff_exists.mp hg
  have hw := GenChain.forgetFrontWalkOr?_isSome_allBase (ins := true) gc hT t
    w.2.2.2.2.1
  obtain ⟨hfb, hx⟩ := Option.isSome_iff_exists.mp hw
  simp only [GenChain.mutLoanRightForgetFrontWalk?, hv, hx]
  rfl

/-- ✅✅✅ **And the real consumer fires.**  `composeForgetGateContra`, as it now
    stands in `SubtypeTCompose.lean`, answers `some` on every normalised chain
    whose first element applies one of the three forget-back-gated rules — at
    every chain length, with no condition on the tail.

    That is the statement item (c)'s contravariant half was after, against the
    shipped declaration rather than a copy of it. -/
theorem composeForgetGateContra_isSome_of_walk {a m b : Value}
    (hD : D.WellFormed) (hwb : b.WellFormed D Δ)
    (hT : Coverage.ForgetBackTotalOn (D := D) (Δ := Δ)
      (fun {_ _ _} c' => c'.AllUses GenKinds.allBase))
    (c : GenChain D Δ Γ .contravariant a b) (w : Normalised c)
    (rec : ComposeRec D Δ (c.comp₁, c.decl, c.mass))
    (g : Gen D Δ Γ .contravariant a m) (t : GenChain D Δ Γ .contravariant m b)
    (hw : w.1 = GenChain.cons g t)
    (hg : g.asForgetGateFirst?.isSome = true) :
    (composeForgetGateContra hD hwb c w rec).isSome = true := by
  have hfire := GenChain.forgetGateFrontWalk?_isSome hD
    ⟨(c.comp₁, c.decl, c.mass), rec⟩ hT g t hwb hg
  obtain ⟨v, hv⟩ := Option.isSome_iff_exists.mp hfire
  simp only [composeForgetGateContra, hw, hv]
  rfl


/-! ## §2b — ✅ The covariant walks fire too

`GenChain.forgetGateBack?` and `GenChain.mutLoanRightForget?` are already
per-element, so what they needed was the *fallback*, not the walk.  Under item
(b) at `GenKinds.allBase` the fallback always crosses, so these two answer `some`
whenever their head view finds anything at all.
-/

/-- ✅ The covariant gate walk answers `some` whenever the chain's **last**
    element applies one of the three forget-back-gated rules. -/
theorem GenChain.forgetGateBackWalk?_isSome (hD : D.WellFormed)
    (gc : FrozenGC D Δ)
    (hT : Coverage.ForgetBackTotalOn (D := D) (Δ := Δ)
      (fun {_ _ _} c => c.AllUses GenKinds.allBase)) :
    ∀ {a b : Value} (c : GenChain D Δ Γ .covariant a b) (hwa : a.WellFormed D Δ),
      GenChain.EndsInGate c →
      (GenChain.forgetGateBackWalk? hD gc c hwa).isSome = true
  | _, _, .single _, _, h => h
  | _, _, .cons g t, hwa, h => by
      have hrec := GenChain.forgetGateBackWalk?_isSome hD gc hT t
        ((Subtype.wellFormed_compat hD g.denote.out_cov.toProp).1.mp hwa) h
      obtain ⟨v, hv⟩ := Option.isSome_iff_exists.mp hrec
      have hstep := Gen.forgetStepOr?_isSome_allBase gc hT g v.2
      obtain ⟨hfa, hx⟩ := Option.isSome_iff_exists.mp hstep
      simp only [GenChain.forgetGateBackWalk?, hv, hx]
      rfl

/-- ✅✅ …and the dispatched form is complete (upstream) **and** total. -/
theorem GenChain.forgetGateBackOr?_isSome (hD : D.WellFormed) (gc : FrozenGC D Δ)
    (hT : Coverage.ForgetBackTotalOn (D := D) (Δ := Δ)
      (fun {_ _ _} c => c.AllUses GenKinds.allBase))
    {a b : Value} (c : GenChain D Δ Γ .covariant a b) (hwa : a.WellFormed D Δ)
    (h : GenChain.EndsInGate c) :
    (GenChain.forgetGateBackOr? hD gc c hwa).isSome = true := by
  have hw := GenChain.forgetGateBackWalk?_isSome hD gc hT c hwa h
  obtain ⟨v, hv⟩ := Option.isSome_iff_exists.mp hw
  simp only [GenChain.forgetGateBackOr?]
  cases hc : GenChain.forgetGateBack? hD gc c hwa with
  | none => simp only [hv]; rfl
  | some _ => rfl

/-- ✅✅✅ **The real covariant consumer fires.**  `composeForgetGate`, as it now
    stands in `SubtypeTCompose.lean`, answers `some` on every normalised chain
    whose last element applies `Subtype-Bot`,
    `Subtype-MutableBorrow-Dead-Right` or `Subtype-SharedBorrow-Dead-Right`. -/
theorem composeForgetGate_isSome_of_walk {a b : Value} (hD : D.WellFormed)
    (hwa : a.WellFormed D Δ)
    (hT : Coverage.ForgetBackTotalOn (D := D) (Δ := Δ)
      (fun {_ _ _} c' => c'.AllUses GenKinds.allBase))
    (c : GenChain D Δ Γ .covariant a b) (w : Normalised c)
    (rec : ComposeRec D Δ (c.comp₁, c.decl, c.mass))
    (h : GenChain.EndsInGate w.1) :
    (composeForgetGate hD hwa c w rec).isSome = true := by
  have hfire := GenChain.forgetGateBackOr?_isSome hD
    ⟨(c.comp₁, c.decl, c.mass), rec⟩ hT w.1 hwa h
  obtain ⟨v, hv⟩ := Option.isSome_iff_exists.mp hfire
  simp only [composeForgetGate, hv]
  rfl

/-- ✅ The covariant `Subtype-MutableLoan-Right` transport answers `some` whenever
    some element applies the rule. -/
theorem GenChain.mutLoanRightForgetWalk?_isSome (gc : FrozenGC D Δ)
    (hT : Coverage.ForgetBackTotalOn (D := D) (Δ := Δ)
      (fun {_ _ _} c => c.AllUses GenKinds.allBase)) :
    ∀ {a b : Value} (c : GenChain D Δ Γ .covariant a b),
      GenChain.HoldsMutLoanRight c →
      (GenChain.mutLoanRightForgetWalk? gc c).isSome = true
  | _, _, .single g, h => by
      obtain ⟨w, hw⟩ := Option.isSome_iff_exists.mp h
      simp only [GenChain.mutLoanRightForgetWalk?, hw]
      rfl
  | _, _, .cons g t, h => by
      cases hrec : GenChain.mutLoanRightForgetWalk? gc t with
      | some hfm =>
          have hstep := Gen.forgetStepOr?_isSome_allBase gc hT g hfm
          simp only [GenChain.mutLoanRightForgetWalk?, hrec]
          exact hstep
      | none =>
          rcases h with h | h
          · have hbad := GenChain.mutLoanRightForgetWalk?_isSome gc hT t h
            rw [hrec] at hbad
            exact absurd hbad (by simp)
          · obtain ⟨w, hw⟩ := Option.isSome_iff_exists.mp h
            simp only [GenChain.mutLoanRightForgetWalk?, hrec, hw]
            rfl

/-- ✅✅ …and dispatched. -/
theorem GenChain.mutLoanRightForgetOr?_isSome (gc : FrozenGC D Δ)
    (hT : Coverage.ForgetBackTotalOn (D := D) (Δ := Δ)
      (fun {_ _ _} c => c.AllUses GenKinds.allBase))
    {a b : Value} (c : GenChain D Δ Γ .covariant a b)
    (h : GenChain.HoldsMutLoanRight c) :
    (GenChain.mutLoanRightForgetOr? gc c).isSome = true := by
  have hw := GenChain.mutLoanRightForgetWalk?_isSome gc hT c h
  obtain ⟨v, hv⟩ := Option.isSome_iff_exists.mp hw
  simp only [GenChain.mutLoanRightForgetOr?]
  cases hc : GenChain.mutLoanRightForget? gc c with
  | none => simp only [hv]; rfl
  | some _ => rfl

/-! ## §3 — ⚠ Why `Gen.flip` would NOT have done, machine-checked

Had the walk read each element as `g.flip` instead of `g.frontStep`, the
one-element chains would carry a `Gen.flip`, which `GenKinds.baseOrSubst`
forbids; and the flip could not be normalised away.  Both halves are checked
here, because they are the reason the construction is shaped as it is.
-/

/-- ⚠ **`GenKinds.baseOrSubst` forbids `Gen.flip`** — so a `flip`-based walk
    would land outside item (a)'s domain at every step. -/
theorem Gen.flip_not_uses_baseOrSubst {p : Variance} {a b : Value}
    (g : Gen D Δ Γ p a b) (h : (Gen.flip g).Uses GenKinds.baseOrSubst) : False :=
  h.1

/-- ⚠⚠ **A flip over a substitution block is not a `Gen.pushFlip?` redex.**  So
    `GenChain.FlipFree` — one of `Normalised`'s clauses — does **not** say "the
    chain holds no `Gen.flip`", and running the flip-pushing normaliser on the
    `F` side would not clear these elements either. -/
theorem flip_subst_not_pushable {p : Variance} (T_d : TypeDecl) (σ : Value)
    (αs αs' : List (Option Lifetime)) (τs τs' : List Value)
    (hv : WfVariance D false p T_d σ)
    (hwf : Value.WellFormed D T_d.boundTyVarCtx σ)
    (har : Value.ArityOk D σ)
    (hα : ∀ (l : ℕ) (hl : l < T_d.lifetimes.length),
      LftComp Γ T_d.lifetimes[l].variance (T_d.lftArg αs T_d.lifetimes[l].name)
        (T_d.lftArg αs' T_d.lifetimes[l].name))
    (hτsh : ∀ (j : ℕ) (hj : j < T_d.typeVars.length),
      SharedSubtypeV D Δ Γ T_d.typeVars[j].variance
        ((T_d.tyArg τs T_d.typeVars[j].name).getD (Value.var T_d.typeVars[j].name))
        ((T_d.tyArg τs' T_d.typeVars[j].name).getD (Value.var T_d.typeVars[j].name)))
    (hok : SubstWfOk D T_d Δ τs τs')
    (hg : (i : ℕ) → i < T_d.typeVars.length →
      SubtypeVT D Δ Γ (T_d.tyVarVariance i)
        ((T_d.tyArg τs (T_d.tyVarName i)).getD (Value.var (T_d.tyVarName i)))
        ((T_d.tyArg τs' (T_d.tyVarName i)).getD (Value.var (T_d.tyVarName i)))) :
    (Gen.flip (Gen.subst T_d σ αs αs' τs τs' hv hwf har hα hτsh hok hg)).pushFlip?
      = none := rfl

/-- …and hence such a one-element chain **is** `GenChain.FlipFree`, which is what
    `Normalised` certifies.  ⚠ So a `Normalised` chain may hold flips. -/
theorem flipFree_of_flip_subst {p : Variance} (T_d : TypeDecl) (σ : Value)
    (αs αs' : List (Option Lifetime)) (τs τs' : List Value)
    (hv : WfVariance D false p T_d σ)
    (hwf : Value.WellFormed D T_d.boundTyVarCtx σ)
    (har : Value.ArityOk D σ)
    (hα : ∀ (l : ℕ) (hl : l < T_d.lifetimes.length),
      LftComp Γ T_d.lifetimes[l].variance (T_d.lftArg αs T_d.lifetimes[l].name)
        (T_d.lftArg αs' T_d.lifetimes[l].name))
    (hτsh : ∀ (j : ℕ) (hj : j < T_d.typeVars.length),
      SharedSubtypeV D Δ Γ T_d.typeVars[j].variance
        ((T_d.tyArg τs T_d.typeVars[j].name).getD (Value.var T_d.typeVars[j].name))
        ((T_d.tyArg τs' T_d.typeVars[j].name).getD (Value.var T_d.typeVars[j].name)))
    (hok : SubstWfOk D T_d Δ τs τs')
    (hg : (i : ℕ) → i < T_d.typeVars.length →
      SubtypeVT D Δ Γ (T_d.tyVarVariance i)
        ((T_d.tyArg τs (T_d.tyVarName i)).getD (Value.var (T_d.tyVarName i)))
        ((T_d.tyArg τs' (T_d.tyVarName i)).getD (Value.var (T_d.tyVarName i)))) :
    (GenChain.single
      (Gen.flip (Gen.subst T_d σ αs αs' τs τs' hv hwf har hα hτsh hok hg))).FlipFree
    := rfl

/-- ⚠ **Six `F`-side views decline a flipped element outright**, so a
    `flip`-based walk could not have leant on them.  ⚠ The statement covers only
    these six; `Subtype-Box`, `Subtype-Tuple`, `Subtype-MutableLoan`,
    `Subtype-SharedLoan` and `Subtype-Adt`'s argument view recurse through a flip
    and are **not** covered by it. -/
theorem flip_declined_by_six {a b : Value} (g : Gen D Δ Γ .contravariant a b) :
    (Gen.flip g).asForgetGate? = none ∧
    (GenChain.single (Gen.flip g)).asMutLoanSame? = none ∧
    (GenChain.single (Gen.flip g)).asShrLoanRight? = none ∧
    (GenChain.single (Gen.flip g)).asMutLoanDeadLeft? = none ∧
    (GenChain.single (Gen.flip g)).asShrLoanDeadLeft? = none ∧
    GenChain.asMutBorrowBlkF? (GenChain.single (Gen.flip g)) = none :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩

/-- ✅ `GenChain.covHalf` lands in item (a)'s domain, so the `invariant` gate site
    needs neither the walk nor any widening. -/
theorem GenChain.covHalf_allUses_baseOrSubst :
    ∀ {a b : Value} (c : GenChain D Δ Γ .invariant a b),
      (GenChain.covHalf c).AllUses GenKinds.baseOrSubst
  | _, _, .single _ => trivial
  | _, _, .cons _ t => ⟨trivial, GenChain.covHalf_allUses_baseOrSubst t⟩


/-! ## §3b — ⚠⚠ The `FlipFree` census, asked of Lean

`GenChain.FlipFree` means "no element holds a `Gen.pushFlip?` redex", **not**
"no element holds a `Gen.flip`".  Since that reading is one of the corrections
this work rests on, the question *"what eliminates `FlipFree`?"* was put to the
environment rather than to `grep`: every constant whose **type** or **value**
mentions `GenChain.FlipFree` was enumerated (206 in type; values scanned across
all 10 540 `BorrowCheck` constants).  The census was cross-checked in both
directions — it finds `GenChain.pushFlipStep`, `GenChain.pushFlips`,
`GenChain.normaliseFullFlip`, `Normalised.fresh`, `GenChain.Reachable.normalise`
and `Coverage.coveredOrLastGate_of_noSubst`, all known use sites.

The consumers guard `FlipFree` with `AllUses GenKinds.noSubst`.  ⚠⚠ **That guard
is not enough on its own**, and here is the witness.
-/

section DeclSubFlip
variable {p : Variance} (T_d : TypeDecl) (σ_c σ_p : Value) (Γ_d : LftCtx)
  (αs : List (Option Lifetime)) (τs : List Value)
  (hD : D.WellFormed) (hsub : SubtypeV D T_d.tyVarCtx Γ_d p σ_c σ_p)
  (hok : SubstOk D Δ T_d.tyVarCtx T_d αs τs Γ_d Γ)
  (har_c : Value.ArityOk D σ_c) (har_p : Value.ArityOk D σ_p)
  (hwf_c : Value.WellFormed D T_d.tyVarCtx σ_c)
  (hwf_p : Value.WellFormed D T_d.tyVarCtx σ_p)

/-- ⚠⚠ **A flip over a `declSub` block is `FlipFree`** — `GenKinds.noSubst` is
    `⟨False, True, True, True⟩`, so it forbids `Gen.subst` but **allows**
    `Gen.declSub`, and `Gen.pushFlip?` has no redex at a `declSub`. -/
theorem flipFree_of_flip_declSub :
    (GenChain.single (Gen.flip (Gen.declSub T_d σ_c σ_p Γ_d αs τs hD hsub hok
      har_c har_p hwf_c hwf_p))).FlipFree := rfl

/-- ⚠⚠ …and it satisfies `AllUses GenKinds.noSubst` too.

    > **So `FlipFree ∧ AllUses GenKinds.noSubst` does NOT exclude `Gen.flip`.**

    The consumers are sound only because they carry a **separate `Reachable`
    hypothesis**, which supplies `declSub`-freeness through
    `Coverage.reachable_allUses_noDeclSub_uncond`.  ⚠ The guard is therefore
    *indirect*: it rests on `Reachable`, not on `FlipFree` and `noSubst`.  Any
    future use of `FlipFree` **without** `Reachable` would be relying on the
    misreading. -/
theorem noSubst_of_flip_declSub :
    (GenChain.single (Gen.flip (Gen.declSub T_d σ_c σ_p Γ_d αs τs hD hsub hok
      har_c har_p hwf_c hwf_p))).AllUses GenKinds.noSubst :=
  ⟨trivial, trivial⟩

end DeclSubFlip

/-! ## §3c — ⚠ Chain length under the splice, for the record

The `(b)`/`(c)` tension recorded in `reports/report-c-investigation.md` §5.2 is
about the **number of elements**, not about `Gen.nodes`.  `GenChain.append` is
element concatenation, so its length is additive **whatever the node accounting
says** — a denotation-based reading of a block's nodes changes `Fresh`, and
therefore how often the splice *fires*, but not how long the chain it builds
is.
-/

/-- The number of elements of a chain. -/
def GenChain.len {p : Variance} :
    {a b : Value} → GenChain D Δ Γ p a b → Nat
  | _, _, .single _ => 1
  | _, _, .cons _ t => t.len + 1

/-- ⚠ **`GenChain.append` adds lengths** — purely syntactic, independent of every
    node-accounting question.  `forgetMutBorrow`'s splice is the tree's only use
    of `append`, so it is the only thing that can lengthen a chain. -/
theorem GenChain.len_append {p : Variance} :
    ∀ {a m b : Value} (s : GenChain D Δ Γ p a m) (t : GenChain D Δ Γ p m b),
      (s.append t).len = s.len + t.len
  | _, _, _, .single _, t => by
      simp only [GenChain.append, GenChain.len]
      omega
  | _, _, _, .cons g s, t => by
      simp only [GenChain.append, GenChain.len, GenChain.len_append s t]
      omega


/-! ## §3d — ✅✅ The bridge into `Coverage.coveredOrLastGate_of_noSubst`

`Coverage.coveredOrLastGate_of_noSubst` (`Scratch/CovBaseResidue.lean`) ends in

```
c.CoveredC hnr ∨ c.asMutLoanRight?.isSome = true ∨ c.LastIsGate
```

and its own docstring calls the last two *"the whole of what is left on this
fragment … both feed a guard that asks `forgetBack` to carry a `ForgettableT`
premise across the elements in front of a gate"*.  §1–§2b supply exactly that —
but `GenChain.LastIsGate` (`Scratch/ChainCombination.lean`) is stated through
`Gen.cls?`, and `Cls.gateR` is `Subtype-MutableLoan-Right`, which
`Gen.asForgetGate?` does **not** read.  So the link is a disjunction, not an
implication, and it is built here.
-/

/-- ✅ **The element-level bridge.**  A `Cls.gate` element is read by
    `Gen.asForgetGate?` (the three forget-back-gated rules `Subtype-Bot`,
    `Subtype-MutableBorrow-Dead-Right`, `Subtype-SharedBorrow-Dead-Right`); a
    `Cls.gateR` element is read by `Gen.asMutLoanRightLast?`
    (`Subtype-MutableLoan-Right`).  Nineteen-way, with the fifteen other rules
    and the four non-`base` constructors refuted from `Gen.cls?`. -/
theorem Gen.gate_or_gateR_fires {p : Variance} {a b : Value}
    (g : Gen D Δ Γ p a b)
    (h : g.cls? = some Coverage.Cls.gate ∨ g.cls? = some Coverage.Cls.gateR) :
    g.asForgetGate?.isSome = true ∨ g.asMutLoanRightLast?.isSome = true := by
  cases g with
  | base hb =>
      cases hb with
      | covariant h₀ =>
          cases h₀ with
          | bot hv hv' hfb hc => exact Or.inl (by subst hv; rfl)
          | mutBorrowDeadRight hv hd hfb hpc hc => exact Or.inl rfl
          | shrBorrowDeadRight hv hd hfb hc => exact Or.inl rfl
          | mutLoanRight hv hv' hs hf =>
              exact Or.inr (by subst hv; subst hv'; rfl)
          | _ => exact absurd h (by simp [Gen.cls?, SubtypeVT.cls?, SubtypeT.cls?])
      | contravariant _ => exact absurd h (by simp [Gen.cls?, SubtypeVT.cls?])
      | invariant _ _ => exact absurd h (by simp [Gen.cls?, SubtypeVT.cls?])
  | subst _ _ _ _ _ _ _ _ _ _ _ _ _ => exact absurd h (by simp [Gen.cls?])
  | declSub _ _ _ _ _ _ _ _ _ _ _ _ _ => exact absurd h (by simp [Gen.cls?])
  | flip _ => exact absurd h (by simp [Gen.cls?])
  | both _ _ => exact absurd h (by simp [Gen.cls?])

/-- ✅ **The chain-level bridge.**  `GenChain.LastIsGate` splits into the shape
    §2b's covariant gate walk fires on, and `composeMutLoanRight`'s **own** chain
    guard — which is already the *second* disjunct of
    `Coverage.coveredOrLastGate_of_noSubst`, so the three-way disjunction stays
    three-way. -/
theorem GenChain.endsInGate_or_mutLoanRight_of_lastIsGate :
    ∀ {a b : Value} (c : GenChain D Δ Γ .covariant a b), c.LastIsGate →
      GenChain.EndsInGate c ∨ c.asMutLoanRight?.isSome = true
  | _, _, .single g, h => by
      rcases Gen.gate_or_gateR_fires g h with hg | hg
      · exact Or.inl hg
      · refine Or.inr ?_
        simp only [GenChain.asMutLoanRight?]
        cases hc : g.asMutLoanRightLast? with
        | none => rw [hc] at hg; exact absurd hg (by simp)
        | some _ => rfl
  | _, _, .cons g t, h => by
      rcases GenChain.endsInGate_or_mutLoanRight_of_lastIsGate t h with ht | ht
      · exact Or.inl ht
      · refine Or.inr ?_
        obtain ⟨w, hw⟩ := Option.isSome_iff_exists.mp ht
        simp only [GenChain.asMutLoanRight?, hw]
        rfl

/-- ✅✅✅ **The fragment, restated with the residue discharged.**  On a reachable,
    normalised, block-free covariant chain, either one of the twelve chain views
    fires, or `composeMutLoanRight`'s chain guard fires, or — **and this is the
    disjunct that was open** — `composeForgetGate` itself answers `some`.

    The third alternative is no longer a guard that *feeds* `forgetBack`; given
    item (b) at `GenKinds.allBase` it is a *fired view*. -/
theorem Coverage.coveredOrMutLoanRightOrForgetGate (hD : D.WellFormed)
    {a b : Value} (c : GenChain D Δ Γ .covariant a b) (hwa : a.WellFormed D Δ)
    (hr : c.Reachable) (hnr : c.NoRefl) (hff : c.FlipFree)
    (hns : c.AllUses GenKinds.noSubst)
    (hT : Coverage.ForgetBackTotalOn (D := D) (Δ := Δ)
      (fun {_ _ _} c' => c'.AllUses GenKinds.allBase))
    (w : Normalised c) (hw : w.1 = c)
    (rec : ComposeRec D Δ (c.comp₁, c.decl, c.mass)) :
    GenChain.CoveredC c hnr ∨ c.asMutLoanRight?.isSome = true ∨
      (composeForgetGate hD hwa c w rec).isSome = true := by
  rcases Coverage.coveredOrLastGate_of_noSubst hD c hwa hr hnr hff hns with
    hc | hc | hc
  · exact Or.inl hc
  · exact Or.inr (Or.inl hc)
  · rcases GenChain.endsInGate_or_mutLoanRight_of_lastIsGate c hc with hg | hg
    · have hg' : GenChain.EndsInGate w.1 := by rw [hw]; exact hg
      exact Or.inr (Or.inr
        (composeForgetGate_isSome_of_walk hD hwa hT c w rec hg'))
    · exact Or.inr (Or.inl hg)

/-! ### §3d.1 ⚠ Anti-vacuity, both sides

A disjunction is exactly the shape that can be discharged for an uninteresting
reason, so both sides are pinned.
-/

/-- A `Subtype-Box` element is read by neither view — the two `rfl`s the
    anti-vacuity statement rests on. -/
theorem box_asForgetGate_eq_none (τ : Value) :
    (Gen.base (D := D) (Δ := Δ) (Γ := Γ) (p := .covariant) (.covariant
      (SubtypeT.box (τ := τ) (τ' := τ) rfl rfl
        (SubtypeT.refl rfl)))).asForgetGate? = none := rfl

theorem box_asMutLoanRight_eq_none (τ : Value) :
    (GenChain.single (D := D) (Δ := Δ) (Γ := Γ) (p := .covariant)
      (Gen.base (.covariant (SubtypeT.box (τ := τ) (τ' := τ) rfl rfl
        (SubtypeT.refl rfl))))).asMutLoanRight? = none := rfl

/-- ⚠ **The conclusion is not trivially true.**  A `Subtype-Box` element
    satisfies **neither** disjunct. -/
theorem endsInGate_or_mutLoanRight_not_trivial (τ : Value) :
    ¬ (GenChain.EndsInGate (D := D) (Δ := Δ) (Γ := Γ)
        (GenChain.single (Gen.base (.covariant
          (SubtypeT.box (τ := τ) (τ' := τ) rfl rfl (SubtypeT.refl rfl)))))
      ∨ (GenChain.single (D := D) (Δ := Δ) (Γ := Γ) (Gen.base (.covariant
          (SubtypeT.box (τ := τ) (τ' := τ) rfl rfl
            (SubtypeT.refl rfl))))).asMutLoanRight?.isSome = true) := by
  rintro (h | h)
  · rw [show GenChain.EndsInGate (D := D) (Δ := Δ) (Γ := Γ)
        (GenChain.single (Gen.base (.covariant
          (SubtypeT.box (τ := τ) (τ' := τ) rfl rfl (SubtypeT.refl rfl)))))
        = ((Gen.base (D := D) (Δ := Δ) (Γ := Γ) (p := .covariant) (.covariant
            (SubtypeT.box (τ := τ) (τ' := τ) rfl rfl
              (SubtypeT.refl rfl)))).asForgetGate?.isSome = true) from rfl,
      box_asForgetGate_eq_none] at h
    exact absurd h (by simp)
  · rw [box_asMutLoanRight_eq_none] at h
    exact absurd h (by simp)

/-- ⚠ **…and the hypothesis is satisfiable**, so the bridge is not vacuous from
    the other side either: a `Subtype-Bot` element over a literal is a
    `Cls.gate`, and `GenChain.LastIsGate` holds of the one-element chain. -/
theorem lastIsGate_satisfiable (l : Literal.Ty) (τ_b : Value)
    (hc : Compat D τ_b (Value.lit l)) :
    GenChain.LastIsGate (D := D) (Δ := Δ) (Γ := Γ)
      (GenChain.single (Gen.base (.covariant
        (SubtypeT.bot (τ := Value.lit l) (τ_b := τ_b) rfl rfl
          (ForgettableT.lit rfl) hc)))) :=
  Or.inl rfl

/-! ## §4 — ⚠ What is NOT here

* **Item (b) is still needed**, and is the only hypothesis: everything above is
  conditional on `Coverage.ForgetBackTotalOn` at `GenKinds.allBase`.  What the
  walk removes is the *chain-level* obligation, not the one-element one.
* **The covariant gate walk is not built.**  `Gen.forgetStepOr?` is the step it
  would call, and it is proved both complete and total; ⚠ re-aiming
  `GenChain.forgetGateBack?` and `GenChain.mutLoanRightForget?` to use it is not
  done.
* ⚠ **The measure caveat on `Gen.denote`** is argued from `GenChain.covHalf`'s own
  docstring and from `composeForgetGateInv`'s shipped use of it, not proved.  It
  is **not** claimed that `Gen.frontStep` preserves `npromoAt`, `declSize` or
  `mass`; it does not, and does not need to, because `forgetBack` computes its
  own fuel.
-/

end BorrowCheck.BC
