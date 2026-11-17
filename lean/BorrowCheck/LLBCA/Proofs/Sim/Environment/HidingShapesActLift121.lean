module

public import BorrowCheck.LLBCA.Proofs.Sim.Environment.HidingShapesDesign117

@[expose] public section

/-! # ACT-LIFT at the node: the side conditions of the class step (round m121D)

Proof-only (`reports/bc3-wD-m121.md`, design `reports/bc3-wC-m117.md` §1). ACT-LIFT rewrites the
live reservation `N = RL(true, ℓ, α₀, α, τ_p){v_c}` of a reservation-mode state into
`u = SL(γ₁){ … SL(γ_k){ RL(false, ℓ, α₀, ∅, τ_p){v_c'} } … }` (`Value.shrWrap_m117C`), one step of
the class `rewriteAt` of `Env.RealStepClass_m75D` (which no longer asks `hxr`). This file reduces
the side conditions of that class step AT THE NODE to facts about the relaxed CONTENT `v_c'`
(`Value.ActContentKept_m121D`):

* the relaxed rider (at F‴ₕ's contexts since round m126D) `Value.MbFoldBackLeK_m126D Γh N u` from
  the content's (`Value.MbFoldBackLeK_m126D.actLift_m126D`);
* the unreserved loans kept, `N.ResKept u` (`Value.ResKept.actLift_m121D`);
* the fold anchors, `hanc` (`Value.actLift_anchors_m121D`);
* the decrease: `openMbCount u ≤ openMbCount N` and `rlTrueCount u < rlTrueCount N`
  (`Value.actLift_counts_m121D`) from the content's counts not rising.

None of these content facts follows from the LLBCα subtyping `v_c ≤ v_c'` alone: the two count
lemmas are false for unrestricted subtyping (`Tests/M121DCountScratch.lean`), and the rider asks
that every live mutable borrow of `v_c'` be one of `v_c` with the same header. They are what the
content construction (round m117C's value-level guided erasure VGE) must supply.
-/

namespace BorrowCheck.LLBCA

open BorrowCheck.LLBCA.HidingShapes

variable {D : BC.DeclCtx}

/-! ## Reads through the wraps -/

/-- The path of `L.length` loan steps (through the wraps of `Value.shrWrap_m117C`). -/
def shrWrapPath_m121D (L : List (LoanId × Option Lifetime)) : PathElems :=
  List.replicate L.length .loan

theorem Value.shrWrap_readInner_m121D (w : Value) :
    ∀ L : List (LoanId × Option Lifetime), Read (Value.shrWrap_m117C L w) (shrWrapPath_m121D L) w
  | [] => .base rfl rfl
  | (ℓ, γ) :: L => Read.cons_iff.mpr ⟨Value.shrWrap_m117C L w,
      (rfl : (Value.shrLoan true ℓ γ (Value.shrWrap_m117C L w)).childAt .loan = _),
      Value.shrWrap_readInner_m121D w L⟩

/-- **A read through the wraps of a value that is no visible shared loan passes all of them.** -/
theorem Value.shrWrap_read_m121D {w y : Value} (hy : ∀ ℓ γ x, y ≠ .shrLoan true ℓ γ x) :
    ∀ (L : List (LoanId × Option Lifetime)) {R : PathElems},
      Read (Value.shrWrap_m117C L w) R y → ∃ R₁, R = shrWrapPath_m121D L ++ R₁ ∧ Read w R₁ y
  | [], R, h => ⟨R, rfl, h⟩
  | (ℓ, γ) :: L, R, h => by
      rcases Read.head_cases_frf h with ⟨-, he⟩ | ⟨e, R', c, rfl, hc, hcr⟩
      · exact absurd he (hy ℓ γ _)
      · cases e with
        | loan =>
            have hc' : c = Value.shrWrap_m117C L w := by
              simp only [Value.shrWrap_m117C, Value.childAt, Option.some.injEq] at hc
              exact hc.symm
            subst hc'
            obtain ⟨R₁, rfl, hr₁⟩ := Value.shrWrap_read_m121D hy L hcr
            exact ⟨R₁, rfl, hr₁⟩
        | var | deref | bot | cycle | field | ifThenElse =>
            simp [Value.shrWrap_m117C, Value.childAt] at hc

/-- **A read in a reserved loan of a value that is not the loan itself enters its content.** -/
theorem Value.resLoan_read_m121D {res : Bool} {ℓ : LoanId} {α₀ β₀ : Lifetime}
    {α β : Option Lifetime} {τ_p τ_f : BC.Ty} {v_c : Value} {vis : Bool} {τs : List BC.Ty}
    {y : Value} (hy : y ≠ .resLoan res ℓ α₀ α τ_p v_c vis β₀ β τ_f τs) {R : PathElems}
    (h : Read (.resLoan res ℓ α₀ α τ_p v_c vis β₀ β τ_f τs) R y) :
    ∃ R₁, R = .loan :: R₁ ∧ Read v_c R₁ y := by
  rcases Read.head_cases_frf h with ⟨-, he⟩ | ⟨e, R', c, rfl, hc, hcr⟩
  · exact absurd he hy
  · cases e with
    | loan =>
        have hc' : c = v_c := by
          simp only [Value.childAt, Option.some.injEq] at hc
          exact hc.symm
        subst hc'
        exact ⟨R', rfl, hcr⟩
    | var | deref | bot | cycle | field | ifThenElse => simp [Value.childAt] at hc

/-! ## Folds hiding a chain along a prefix -/

/-- A fold hiding a chain above a position of a sub-value is one of the value. -/
theorem Value.InsideFoldedHidingIn.prefix_m121D {u c : Value} {S R : PathElems} {α₀ : Lifetime}
    {ch : Finset Lifetime} (hS : Read u S c) (h : c.InsideFoldedHidingIn α₀ ch R) :
    u.InsideFoldedHidingIn α₀ ch (S ++ R) := by
  obtain ⟨Q_f, e, S', T, n, αs, τs, υs, ηs, ζ, φ, hR, hrf, hη⟩ := h
  exact ⟨S ++ Q_f, e, S', T, n, αs, τs, υs, ηs, ζ, φ, by rw [hR]; simp, hS.append hrf, hη⟩

/-- A fold hiding a chain above a position of a reserved loan's content is one of the content (a
    reserved loan is no fold). -/
theorem Value.InsideFoldedHidingIn.resLoan_m121D {res : Bool} {ℓ : LoanId} {α₀' β₀ : Lifetime}
    {α β : Option Lifetime} {τ_p τ_f : BC.Ty} {v_c : Value} {vis : Bool} {τs : List BC.Ty}
    {R : PathElems} {α₀ : Lifetime} {ch : Finset Lifetime}
    (h : (Value.resLoan res ℓ α₀' α τ_p v_c vis β₀ β τ_f τs).InsideFoldedHidingIn α₀ ch
      (.loan :: R)) :
    v_c.InsideFoldedHidingIn α₀ ch R := by
  obtain ⟨Q_f, e, S', T, n, αs, τs', υs, ηs, ζ, φ, hR, hrf, hη⟩ := h
  cases Q_f with
  | nil =>
      have := Read.det hrf (.base rfl rfl)
      cases this
  | cons e₁ Q₁ =>
      simp only [List.cons_append, List.cons.injEq] at hR
      obtain ⟨rfl, rfl⟩ := hR
      obtain ⟨c, hc, hcr⟩ := Read.cons_iff.mp hrf
      have hc' : c = v_c := by
        simp only [Value.childAt, Option.some.injEq] at hc
        exact hc.symm
      subst hc'
      exact ⟨Q₁, e, S', T, n, αs, τs', υs, ηs, ζ, φ, rfl, hcr, hη⟩

/-! ## The rider at the node -/

/-- **The relaxed rider of ACT-LIFT at the node from the content's** (round m121D, proved): if
    every live mutable borrow (resp. variable node) of the relaxed content `v_c'` is one of the
    content `v_c` in the sense of `Value.MbFoldBackLeK_m126D` (round m126D: at F‴ₕ's contexts;
    round m121D's every-context form before), then so is every one of the rewritten node (the
    wraps and the de-reserved reservation add none, and the reservation is no fold). -/
theorem Value.MbFoldBackLeK_m126D.actLift_m126D {Δ : TyVarCtx} {Γh : BC.LftCtx} {ℓ : LoanId}
    {α₀ β₀ : Lifetime} {α β : Option Lifetime} {τ_p τ_f : BC.Ty} {v_c v_c' : Value} {vis : Bool}
    {τs : List BC.Ty} (L : List (LoanId × Option Lifetime))
    (h : Value.MbFoldBackLeK_m126D D Δ Γh v_c v_c') :
    Value.MbFoldBackLeK_m126D D Δ Γh (.resLoan true ℓ α₀ α τ_p v_c vis β₀ β τ_f τs)
      (Value.shrWrap_m117C L (.resLoan false ℓ α₀ none τ_p v_c' vis β₀ β τ_f τs)) := by
  refine ⟨fun R ℓb αb a τ_p_0 τ_pb w' hr => ?_, fun R name w hr => ?_⟩
  · obtain ⟨R₂, rfl, hr₂⟩ := Value.shrWrap_read_m121D (fun _ _ _ he => by cases he) L hr
    obtain ⟨R₁, rfl, hr₁⟩ := Value.resLoan_read_m121D (fun he => by cases he) hr₂
    obtain ⟨R₁', w, hR₁', htr, hback⟩ := h.1 R₁ ℓb αb a τ_p_0 τ_pb w' hr₁
    refine ⟨.loan :: R₁', w, Read.cons_iff.mpr ⟨v_c, rfl, hR₁'⟩, htr, fun ch hi => ?_⟩
    have hin := hback ch hi.resLoan_m121D
    have hin₁ := Value.InsideFoldedHidingIn.prefix_m121D (S := [.loan])
      (u := .resLoan false ℓ α₀ none τ_p v_c' vis β₀ β τ_f τs)
      (Read.cons_iff.mpr ⟨v_c', rfl, .base rfl rfl⟩) hin
    exact Value.InsideFoldedHidingIn.prefix_m121D (Value.shrWrap_readInner_m121D _ L) hin₁
  · obtain ⟨R₂, rfl, hr₂⟩ := Value.shrWrap_read_m121D (fun _ _ _ he => by cases he) L hr
    obtain ⟨R₁, rfl, hr₁⟩ := Value.resLoan_read_m121D (fun he => by cases he) hr₂
    obtain ⟨R₁', hR₁'⟩ := h.2 R₁ name w hr₁
    exact ⟨.loan :: R₁', Read.cons_iff.mpr ⟨v_c, rfl, hR₁'⟩⟩

/-! ## Unreserved loans, anchors, counts -/

theorem Value.shrWrap_resFalseLoans_m121D (w : Value) :
    ∀ L : List (LoanId × Option Lifetime),
      (Value.shrWrap_m117C L w).resFalseLoans = w.resFalseLoans
  | [] => rfl
  | (ℓ, γ) :: L => by
      simp only [Value.shrWrap_m117C, Value.resFalseLoans]
      exact Value.shrWrap_resFalseLoans_m121D w L

/-- **The unreserved loans of the node are kept** (round m121D, proved) when those of the content
    are: the old node contributes none of its own, the new one its (now unreserved) loan. -/
theorem Value.ResKept.actLift_m121D {ℓ : LoanId} {α₀ β₀ : Lifetime} {α β : Option Lifetime}
    {τ_p τ_f : BC.Ty} {v_c v_c' : Value} {vis : Bool} {τs : List BC.Ty}
    (L : List (LoanId × Option Lifetime)) (h : v_c.ResKept v_c') :
    (Value.resLoan true ℓ α₀ α τ_p v_c vis β₀ β τ_f τs).ResKept
      (Value.shrWrap_m117C L (.resLoan false ℓ α₀ none τ_p v_c' vis β₀ β τ_f τs)) := by
  intro r hr
  rw [Value.shrWrap_resFalseLoans_m121D]
  simp only [Value.resFalseLoans, if_true, List.nil_append] at hr
  simp only [Value.resFalseLoans, Bool.false_eq_true, if_false, List.cons_append,
    List.nil_append, List.mem_cons]
  exact .inr (h r hr)

theorem Value.shrWrap_anchorsDead_m121D (Γa : BC.LftCtx) (w : Value) :
    ∀ L : List (LoanId × Option Lifetime),
      (Value.shrWrap_m117C L w).AnchorsDead Γa ↔ w.AnchorsDead Γa
  | [] => Iff.rfl
  | (ℓ, γ) :: L => by
      simp only [Value.shrWrap_m117C, Value.AnchorsDead]
      exact Value.shrWrap_anchorsDead_m121D Γa w L

theorem Value.shrWrap_anchorsContained_m121D (Γa : BC.LftCtx) (w : Value) :
    ∀ L : List (LoanId × Option Lifetime),
      (Value.shrWrap_m117C L w).AnchorsContained Γa ↔ w.AnchorsContained Γa
  | [] => Iff.rfl
  | (ℓ, γ) :: L => by
      simp only [Value.shrWrap_m117C, Value.AnchorsContained]
      exact Value.shrWrap_anchorsContained_m121D Γa w L

/-- **The fold anchors of the node** (round m121D, proved) from those of the content: dead and
    contained anchors are read through the wraps and the reservation (at the content, in the
    context with the initial lifetime killed for the contained clause). -/
theorem Value.actLift_anchors_m121D {ℓ : LoanId} {α₀ β₀ : Lifetime} {α β : Option Lifetime}
    {τ_p τ_f : BC.Ty} {v_c v_c' : Value} {vis : Bool} {τs : List BC.Ty}
    (L : List (LoanId × Option Lifetime))
    (hc : ∀ {Γa : BC.LftCtx},
      (v_c.AnchorsDead Γa → v_c'.AnchorsDead Γa) ∧
        (v_c.AnchorsContained Γa → v_c'.AnchorsContained Γa)) {Γa : BC.LftCtx} :
    ((Value.resLoan true ℓ α₀ α τ_p v_c vis β₀ β τ_f τs).AnchorsDead Γa →
        (Value.shrWrap_m117C L (.resLoan false ℓ α₀ none τ_p v_c' vis β₀ β τ_f τs)).AnchorsDead
          Γa) ∧
      ((Value.resLoan true ℓ α₀ α τ_p v_c vis β₀ β τ_f τs).AnchorsContained Γa →
        (Value.shrWrap_m117C L
          (.resLoan false ℓ α₀ none τ_p v_c' vis β₀ β τ_f τs)).AnchorsContained Γa) := by
  refine ⟨fun h => ?_, fun h => ?_⟩
  · rw [Value.shrWrap_anchorsDead_m121D]
    simp only [Value.AnchorsDead] at h ⊢
    exact hc.1 h
  · rw [Value.shrWrap_anchorsContained_m121D]
    simp only [Value.AnchorsContained] at h ⊢
    exact ⟨hc.1 h.1, hc.2 h.2⟩

theorem Value.shrWrap_openMbCount_m121D (w : Value) :
    ∀ L : List (LoanId × Option Lifetime),
      (Value.shrWrap_m117C L w).openMbCount = w.openMbCount
  | [] => rfl
  | (ℓ, γ) :: L => by
      simp only [Value.shrWrap_m117C, Value.openMbCount]
      exact Value.shrWrap_openMbCount_m121D w L

theorem Value.shrWrap_rlTrueCount_m121D (w : Value) :
    ∀ L : List (LoanId × Option Lifetime),
      (Value.shrWrap_m117C L w).rlTrueCount = w.rlTrueCount
  | [] => rfl
  | (ℓ, γ) :: L => by
      simp only [Value.shrWrap_m117C, Value.rlTrueCount]
      exact Value.shrWrap_rlTrueCount_m121D w L

/-- **The decrease at the node** (round m121D, proved): if the relaxed content raises neither
    `openMbCount` nor `rlTrueCount`, the rewritten node does not raise the first and lowers the
    second (the flip of the reservation). -/
theorem Value.actLift_counts_m121D {ℓ : LoanId} {α₀ β₀ : Lifetime} {α β : Option Lifetime}
    {τ_p τ_f : BC.Ty} {v_c v_c' : Value} {vis : Bool} {τs : List BC.Ty}
    (L : List (LoanId × Option Lifetime)) (hmb : v_c'.openMbCount ≤ v_c.openMbCount)
    (hrl : v_c'.rlTrueCount ≤ v_c.rlTrueCount) :
    (Value.shrWrap_m117C L (.resLoan false ℓ α₀ none τ_p v_c' vis β₀ β τ_f τs)).openMbCount ≤
        (Value.resLoan true ℓ α₀ α τ_p v_c vis β₀ β τ_f τs).openMbCount ∧
      (Value.shrWrap_m117C L (.resLoan false ℓ α₀ none τ_p v_c' vis β₀ β τ_f τs)).rlTrueCount <
        (Value.resLoan true ℓ α₀ α τ_p v_c vis β₀ β τ_f τs).rlTrueCount := by
  rw [Value.shrWrap_openMbCount_m121D, Value.shrWrap_rlTrueCount_m121D]
  simp only [Value.openMbCount, Value.rlTrueCount]
  exact ⟨hmb, by omega⟩

/-! ## The content facts ACT-LIFT needs -/

/-- Proof-only (round m121D): **what the relaxed content of ACT-LIFT must keep** besides its LLBCα
    subtyping and view: the unreserved loans, the fold anchors, the two counts not raised, and
    the relaxed rider (every live mutable borrow / variable node of `v_c'` one of `v_c`, same
    header, content typings at `∅` transported — round m126D: in the killed hidden context
    `Γh.killOpt (some a)` only —, folds hiding a chain kept). Not implied by
    `Subtype … v_c v_c'` (`Tests/M121DCountScratch.lean`); the content construction (VGE) owes
    it. -/
structure Value.ActContentKept_m121D (D : BC.DeclCtx) (Δ : TyVarCtx) (Γh : BC.LftCtx)
    (v_c v_c' : Value) : Prop where
  resKept : v_c.ResKept v_c'
  anchors : ∀ {Γa : BC.LftCtx},
    (v_c.AnchorsDead Γa → v_c'.AnchorsDead Γa) ∧
      (v_c.AnchorsContained Γa → v_c'.AnchorsContained Γa)
  openMb : v_c'.openMbCount ≤ v_c.openMbCount
  rlTrue : v_c'.rlTrueCount ≤ v_c.rlTrueCount
  rider : Value.MbFoldBackLeK_m126D D Δ Γh v_c v_c'

/-- **The node's side conditions of the class step from the content's** (round m121D, proved):
    with `N` the live reservation and `u` its ACT-LIFT rewrite, `N.ResKept u`, the fold anchors,
    the relaxed rider, and the decrease at the node. -/
theorem Value.ActContentKept_m121D.node {Δ : TyVarCtx} {Γh : BC.LftCtx} {ℓ : LoanId}
    {α₀ β₀ : Lifetime} {α β : Option Lifetime} {τ_p τ_f : BC.Ty} {v_c v_c' : Value} {vis : Bool}
    {τs : List BC.Ty} (L : List (LoanId × Option Lifetime))
    (h : Value.ActContentKept_m121D D Δ Γh v_c v_c') :
    (Value.resLoan true ℓ α₀ α τ_p v_c vis β₀ β τ_f τs).ResKept
        (Value.shrWrap_m117C L (.resLoan false ℓ α₀ none τ_p v_c' vis β₀ β τ_f τs)) ∧
      (∀ {Γa : BC.LftCtx},
        ((Value.resLoan true ℓ α₀ α τ_p v_c vis β₀ β τ_f τs).AnchorsDead Γa →
          (Value.shrWrap_m117C L
            (.resLoan false ℓ α₀ none τ_p v_c' vis β₀ β τ_f τs)).AnchorsDead Γa) ∧
        ((Value.resLoan true ℓ α₀ α τ_p v_c vis β₀ β τ_f τs).AnchorsContained Γa →
          (Value.shrWrap_m117C L
            (.resLoan false ℓ α₀ none τ_p v_c' vis β₀ β τ_f τs)).AnchorsContained Γa)) ∧
      Value.MbFoldBackLeK_m126D D Δ Γh (.resLoan true ℓ α₀ α τ_p v_c vis β₀ β τ_f τs)
        (Value.shrWrap_m117C L (.resLoan false ℓ α₀ none τ_p v_c' vis β₀ β τ_f τs)) ∧
      (Value.shrWrap_m117C L (.resLoan false ℓ α₀ none τ_p v_c' vis β₀ β τ_f τs)).openMbCount ≤
        (Value.resLoan true ℓ α₀ α τ_p v_c vis β₀ β τ_f τs).openMbCount ∧
      (Value.shrWrap_m117C L (.resLoan false ℓ α₀ none τ_p v_c' vis β₀ β τ_f τs)).rlTrueCount <
        (Value.resLoan true ℓ α₀ α τ_p v_c vis β₀ β τ_f τs).rlTrueCount :=
  ⟨Value.ResKept.actLift_m121D L h.resKept, Value.actLift_anchors_m121D L h.anchors,
    h.rider.actLift_m126D L, Value.actLift_counts_m121D L h.openMb h.rlTrue⟩

/-! ## The value-level hypothesis and the environment-level row -/

/-- Proof-only (round m121D): **the content lift of ACT-LIFT can be chosen keeping the content
    facts** — round m117C's `Value.actLiftContentErase_m117C` (proved) with, in addition,
    `Value.ActContentKept_m121D` (the unreserved loans, the fold anchors, the two counts not
    raised, the relaxed rider) and the LLBCα forgettability of the relaxed content at `∅` from
    that of its view. A value-level, state-independent statement. Round m123D dropped the clause
    "`e₀` is a `BC.SnapErasure` of `v_c.toBC`", which `Env.actLift_m121D` never used and which an
    in-place unfold does not meet (the unfolded value's view carries the field VIEWS, not the
    erased declared field types). Round m123D: PROVED from the value-level guided erasure VGE up to
    the rider, `Value.actLiftContentKept_m123D` (`HidingShapesVGE123Lift.lean`), whose only
    hypothesis is `Value.VGERider_m123D` (verdict there). -/
def Value.ActLiftContentKept_m121D (D : BC.DeclCtx) (Δ : TyVarCtx) : Prop :=
  ∀ (Γ : BC.LftCtx) (Α' A : BC.LftSet) (Λ : Finset LoanId) (v_c : Value) (e : BC.Ty),
    D.WellFormed → v_c.loanSet ⊆ Λ → v_c.WellFormed D Δ Γ A → v_c.AllValidLifetimes Γ →
    BC.Subtype D Δ.toBC Γ Α' v_c.toBC e → BC.AlphaRetarget Γ Α' A →
    v_c.HiddenLive Γ → v_c.AnchorsDead Γ →
    ∃ (v_c' : Value) (e₀ : BC.Ty), Subtype D Δ Γ A Λ v_c v_c' ∧ v_c'.toBC = e₀ ∧
      v_c'.WellFormed D Δ Γ A ∧ v_c'.AllValidLifetimes Γ ∧ BC.Subtype D Δ.toBC Γ ∅ e₀ e ∧
      (BC.Forgettable D Δ.toBC Γ ∅ true e₀ → Forgettable D Δ Γ ∅ true v_c') ∧
      Value.ActContentKept_m121D D Δ Γ v_c v_c'

/-- Fresh, pairwise distinct loan ids for a list of lifetimes. -/
theorem exists_shrWrapFresh_m121D :
    ∀ (γs : List (Option Lifetime)) (Λ : Finset LoanId),
      ∃ L : List (LoanId × Option Lifetime), shrWrapFresh_m117C L Λ ∧ L.map Prod.snd = γs ∧
        ∀ p ∈ L, p.1 ∉ Λ
  | [], _ => ⟨[], trivial, rfl, fun p hp => by cases hp⟩
  | γ :: γs, Λ => by
      obtain ⟨ℓ, hℓ⟩ := exists_freshLoanSet Λ
      obtain ⟨L, hf, hmap, hout⟩ := exists_shrWrapFresh_m121D γs (insert ℓ Λ)
      refine ⟨(ℓ, γ) :: L, ⟨hℓ, hf⟩, by simp [hmap], fun p hp => ?_⟩
      rcases List.mem_cons.mp hp with rfl | hp
      · exact hℓ
      · exact fun h => hout p hp (Finset.mem_insert_of_mem h)

theorem shrWrapLoans_sub_m121D :
    ∀ (L : List (LoanId × Option Lifetime)) (Λ : Finset LoanId), Λ ⊆ shrWrapLoans_m117C L Λ
  | [], _ => fun _ h => h
  | (ℓ, _) :: L, Λ =>
      (Finset.subset_insert ℓ Λ).trans (shrWrapLoans_sub_m121D L (insert ℓ Λ))

/-- **The wraps of a well-formed node are well formed** (visible loans). -/
theorem Value.shrWrap_wf_m121D {Δ : TyVarCtx} {Γ : BC.LftCtx} {w : Value} :
    ∀ (L : List (LoanId × Option Lifetime)) (V : BC.LftSet),
      w.WellFormed D Δ Γ (shrWrapIdx_m117C L V) → (Value.shrWrap_m117C L w).WellFormed D Δ Γ V
  | [], _, h => h
  | (ℓ, γ) :: L, V, h => by
      refine ⟨fun hf => Bool.noConfusion hf, ?_⟩
      simpa only [if_true] using Value.shrWrap_wf_m121D L (insert γ V) h

/-- **The wraps of a valid node are valid** when their lifetimes are. -/
theorem Value.shrWrap_valid_m121D {Γ : BC.LftCtx} {w : Value} :
    ∀ (L : List (LoanId × Option Lifetime)), (∀ p ∈ L, BC.LftValid Γ p.2) →
      w.AllValidLifetimes Γ → (Value.shrWrap_m117C L w).AllValidLifetimes Γ
  | [], _, h => h
  | (ℓ, γ) :: L, hL, h =>
      ⟨hL (ℓ, γ) List.mem_cons_self,
        Value.shrWrap_valid_m121D L (fun p hp => hL p (List.mem_cons_of_mem _ hp)) h⟩

/-- **ACT-LIFT at a reservation-mode state of either kind** (round m121D, proved from the
    value-level hypothesis `Value.ActLiftContentKept_m121D`): at a live reservation
    `RL(true, ℓ, α₀, α, τ_p){v_c}` related to the target by Subtype-ReservedLoan-Activate with
    the guard `v_c.toBC ≤ e` at the derivation's filtered index `filterLe α Αn` (ANY index — no
    alignment, no covered-reader case split), one step of the class `rewriteAt` rewrites the node
    into the non-dead members `γ₁ … γ_k` of `Αn` materialized as fresh visible shared loans
    around the de-reserved reservation with the relaxed content (round m117C's design, §1):
    * the LLBCα leaf: Subtype-SharedLoan-Right at each wrap (`Subtype.shrWrap_m117C`), then
      Subtype-ReservedLoan with `res' = false`, its content step at the content's value index
      below the wraps, which the guard's index retargets to (`shrWrapIdx_align_m117C`);
    * the field re-check: the de-reserved view does not depend on the content
      (`Value.resLoan_flip_toBC_frf`), the wraps are absorbed by Subtype-SharedLoan-Subsumed
      (`shrWrapTy_subtypeTF_m117C`), then the state's rebuild;
    * the class side conditions and the decrease from the content's
      (`Value.ActContentKept_m121D.node`): `openMbCount` not raised, `rlTrueCount` lowered. -/
theorem Env.actLift_m121D {b : Bool} {Δ : TyVarCtx} {Γ : BC.LftCtx} {Ω : Env} {i : Nat}
    (hK : Value.ActLiftContentKept_m121D D Δ)
    (hs : Env.RealState_m68D D Δ Γ Ω) (F : Env.FoldSite_m73D D Ω i) {P : PathElems}
    {a : Lifetime} {u : Value} {R : PathElems} {R' : BC.PathElems} {Rrest : PathElems}
    {π : List HStep_m61D} {t : BC.Ty} {Αn : BC.LftSet} {Γw : BC.LftCtx} {ℓ : LoanId}
    {α₀ β₀ : Lifetime} {α β : Option Lifetime} {τ_p τ_f e : BC.Ty} {τs_l : List BC.Ty}
    {v_c : Value} {vis : Bool}
    (hst : Env.ResStateB_m102D b D Δ Γ Ω i F P a u R R'
      (.resLoan true ℓ α₀ α τ_p v_c vis β₀ β τ_f τs_l) Rrest π t Αn Γw)
    (hrel : BC.Subtype D Δ.toBC (Env.hctx Γ Ω) (BC.LftSet.filterLe (Env.hctx Γ Ω) α Αn)
      v_c.toBC e)
    (hce : BC.Compat D v_c.toBC e)
    (hfg : BC.Forgettable D Δ.toBC (Env.hctx Γ Ω) ∅ false (.mutBorrow none τ_p e))
    (hcont : BC.SubtypeTF D Δ.toBC (Env.hctx Γ Ω) Αn (.mutLoan β (latestFuture τ_f τs_l)) t) :
    Env.RealDecL_m89A D Δ Γ Env.lt6_m97D Ω := by
  have hwf := hs.1
  have hD : D.WellFormed := hwf.declsWf
  have hVwf := hst.viewWf hs
  simp only [Value.toBC] at hVwf
  obtain ⟨hpath, hread, -, -, -, hreb, -⟩ := hst
  set Γh := Env.hctx Γ Ω
  have hP : F.fld.LoanSpineAlong false R := hpath.loanSpine
  obtain ⟨hNwf, hNal, hNhl⟩ := Env.spineNode_wf_m81D hs F.hget F.hQ F.hrK F.hk hP hread
  set V := Value.alphaAt Γh (Value.alphaAt Γh ∅ F.root F.Q₀) F.fld R
  have hNwf' := hNwf
  simp only [Value.WellFormed] at hNwf'
  obtain ⟨hαα₀, hβ₀β, hα₀β₀, hcwf, hcty, hpf, hseq, -, hvis, hwtp, hwtf, hwts⟩ := hNwf'
  have hNal' := hNal
  simp only [Value.AllValidLifetimes] at hNal'
  obtain ⟨hlα₀, -, hlβ₀, hlβ, hcal, hvtp, hvtf, hvts⟩ := hNal'
  /- the wraps: the non-dead members of the derivation's index, with fresh ids -/
  obtain ⟨L, hfresh, hmap, hout⟩ := exists_shrWrapFresh_m121D
    (Αn.filter fun γ => ¬ BC.LftDead Γh γ).toList Ω.loanSet
  have hLmem : ∀ p ∈ L, p.2 ∈ Αn ∧ ¬ BC.LftDead Γh p.2 := fun p hp => by
    have hm : p.2 ∈ L.map Prod.snd := List.mem_map_of_mem hp
    rw [hmap] at hm
    simpa using hm
  have hLcov : ∀ γ ∈ Αn, BC.LftDead Γh γ ∨ ∃ p ∈ L, p.2 = γ := fun γ hγ => by
    by_cases hd : BC.LftDead Γh γ
    · exact .inl hd
    · have hm : γ ∈ L.map Prod.snd := by
        rw [hmap]
        simpa using And.intro hγ hd
      obtain ⟨p, hp, hpe⟩ := List.mem_map.mp hm
      exact .inr ⟨p, hp, hpe⟩
  have hLval : ∀ p ∈ L, BC.LftValid Γh p.2 := fun p hp => by
    have hnd := (hLmem p hp).2
    cases hq : p.2 with
    | none => exact absurd (.emptyDead hq) hnd
    | some γ =>
        refine .inr ?_
        by_contra hn
        exact hnd (.dead hq hn)
  have hrAll : Read F.root (F.Q₀ ++ .field F.k :: R)
      (.resLoan true ℓ α₀ α τ_p v_c vis β₀ β τ_f τs_l) :=
    F.hrK.append (.fieldAdt rfl (List.getElem?_eq_getElem F.hk) rfl hread)
  have hl : Ω.lookup i = some F.root := by simp [Env.lookup, F.hget]
  have hNloans : (Value.resLoan true ℓ α₀ α τ_p v_c vis β₀ β τ_f τs_l).loanSet ⊆ Ω.loanSet :=
    (EnvRead.base (π := ⟨i, F.Q₀ ++ .field F.k :: R⟩) hl hrAll).loanSet_subset
  have hnotN : ∀ p ∈ L, p.1 ∉ (Value.resLoan true ℓ α₀ α τ_p v_c vis β₀ β τ_f τs_l).loanSet :=
    fun p hp h => hout p hp (hNloans h)
  /- the content step, at the content's value index below the wraps -/
  set Ac := BC.LftSet.filterLe Γh (some α₀) (shrWrapIdx_m117C L V)
  have hVsub : BC.AlphaRetarget Γh V (shrWrapIdx_m117C L V) :=
    BC.AlphaRetarget.insertMembers_m117C fun γ hγ => .inr (mem_shrWrapIdx_m117C L V γ (.inl hγ))
  have hcHL : v_c.HiddenLive Γh := fun η hη => hNhl η (by simpa [Value.hidden] using hη)
  have hcwf' : v_c.WellFormed D Δ Γh Ac :=
    hcwf.retarget (BC.AlphaRetarget.filterLe_m117C hVsub BC.LftLe.refl) hcHL
  have hb : PathElem.bot ∉ F.Q₀ ++ .field F.k :: R := by
    simp only [List.mem_append, List.mem_cons, reduceCtorEq, false_or, not_or]
    exact ⟨F.hQ.var_bot_not_mem.2, (Value.LoanSpineAlong.foldedSpine R hP).var_bot_not_mem.2⟩
  have hcAD : v_c.AnchorsDead Γh := by
    have h := Read.anchorsDead_of_binding (Γ' := Γh) hs.2.1 (List.mem_of_getElem? F.hget) hrAll hb
    simpa [Value.AnchorsDead] using h
  have hcloans : v_c.loanSet ⊆ insert ℓ (shrWrapLoans_m117C L Ω.loanSet) := fun x hx =>
    Finset.mem_insert_of_mem (shrWrapLoans_sub_m121D L Ω.loanSet
      (hNloans ((Read.cons_iff.mpr ⟨v_c, rfl, .base rfl rfl⟩ :
        Read (.resLoan true ℓ α₀ α τ_p v_c vis β₀ β τ_f τs_l) [.loan] v_c).loanSet_subset hx)))
  obtain ⟨v_c', e₀, hsc, hto, hw', hv', he0, hfcK, hkeep⟩ :=
    hK Γh (BC.LftSet.filterLe Γh α Αn) Ac _ v_c e hD hcloans hcwf' hcal hrel
      (shrWrapIdx_align_m117C L hLcov hαα₀) hcHL hcAD
  /- the guard of the de-reserved reservation: `e₀ ≤ e ≤ τ_p` at `∅`, `e₀` forgettable inside -/
  obtain ⟨hpc, -, hwp, hwc, hwfF, -, hβc⟩ := BC.Ty.WellFormed.resLoan_iff.mp hVwf
  have hM0 : (BC.Ty.mutBorrow none τ_p v_c.toBC).WellFormed D Δ.toBC :=
    BC.Ty.WellFormed.mutBorrow_iff.mpr ⟨hpc, hwp, hwc, by simp [BC.LftVar.ClosedIn]⟩
  have hcomp : BC.Compat D (.mutBorrow none τ_p v_c.toBC) (.mutBorrow none τ_p e) :=
    .mutBorrow (α := none) (β := none) rfl rfl (BC.Compat.reflOld rfl) hce
  obtain ⟨hep, hfe⟩ := BC.Forgettable.mutBorrow_inv' hD
    ((BC.Compat.wellFormedL_iff hD hcomp hM0.closed).mp hM0.toL)
    ((BC.Compat.closed_iff hD hcomp).mp hM0.closed) hfg
  have hep' : BC.Subtype D Δ.toBC Γh ∅ e τ_p := hep
  have hfe' : BC.Forgettable D Δ.toBC Γh ∅ true e := hfe.change_alpha_inside
  have hg : BC.Subtype D Δ.toBC Γh ∅ v_c'.toBC τ_p := by
    rw [hto]
    exact BC.SubtypeM.trans he0 hep'
  have hfc' : Forgettable D Δ Γh ∅ true v_c' := hfcK (BC.Forgettable.subtype he0 hfe')
  /- the LLBCα leaf -/
  have hseq' : subtypeSequence D Δ Γh (shrWrapIdx_m117C L V) τ_f τs_l :=
    hseq.retarget_alpha fun β' hβ' =>
      .inr ⟨β', mem_shrWrapIdx_m117C L V β' (.inl hβ'), BC.LftLe.refl⟩
  have hinner : Subtype D Δ Γh (shrWrapIdx_m117C L V) (shrWrapLoans_m117C L Ω.loanSet)
      (.resLoan true ℓ α₀ α τ_p v_c vis β₀ β τ_f τs_l)
      (.resLoan false ℓ α₀ none τ_p v_c' vis β₀ β τ_f τs_l) :=
    Subtype.resLoan rfl rfl (BC.LftLe.deadLe (.emptyDead rfl)) BC.LftLe.refl BC.SubtypeM.refl
      hsc (List.prefix_refl _) hseq' (fun _ => .emptyDead rfl) (fun _ => hfc') (fun _ => hg) hvis
  have hleaf := Subtype.shrWrap_m117C L V Ω.loanSet hfresh hnotN hinner
  /- the new node is well formed and valid -/
  have hcty' : CompatType D v_c' τ_p :=
    BC.Compat.trans (BC.Compat.symm (Subtype.weak_compat hsc hD (hcwf'.weak hD)).2) hcty
  have hRLwf : (Value.resLoan false ℓ α₀ none τ_p v_c' vis β₀ β τ_f τs_l).WellFormed D Δ Γh
      (shrWrapIdx_m117C L V) :=
    ⟨BC.LftLe.deadLe (.emptyDead rfl), hβ₀β, hα₀β₀, hw', hcty', hpf, hseq',
      fun _ => ⟨.emptyDead rfl, hg, hfc'⟩, hvis, hwtp, hwtf, hwts⟩
  have hwwf := Value.shrWrap_wf_m121D L V hRLwf
  have hwal := Value.shrWrap_valid_m121D L hLval
    (show (Value.resLoan false ℓ α₀ none τ_p v_c' vis β₀ β τ_f τs_l).AllValidLifetimes Γh from
      ⟨hlα₀, .inl rfl, hlβ₀, hlβ, hv', hvtp, hvtf, hvts⟩)
  /- the field re-check: the de-reserved view does not depend on the content -/
  have hX : BC.SubtypeTF D Δ.toBC Γh Αn
      (Value.resLoan false ℓ α₀ none τ_p v_c' vis β₀ β τ_f τs_l).toBC t := by
    cases vis with
    | true =>
        rw [Value.resLoan_flip_toBC_frf]
        exact hcont
    | false =>
        simp only [Value.toBC]
        exact deadLoanPeel_m74D hD (BC.Ty.WellFormed.mutLoan_iff.mpr ⟨hwfF, hβc⟩) _ _ rfl _ _
          (hvis rfl) hcont
  have hXw : BC.SubtypeTF D Δ.toBC Γh Αn
      (Value.shrWrap_m117C L (.resLoan false ℓ α₀ none τ_p v_c' vis β₀ β τ_f τs_l)).toBC t := by
    rw [Value.shrWrap_toBC_m117C]
    exact shrWrapTy_subtypeTF_m117C hX L fun p hp => ⟨p.2, (hLmem p hp).1, BC.LftLe.refl⟩
  obtain ⟨f', hwP⟩ := read_write_exists hread
    (Value.shrWrap_m117C L (.resLoan false ℓ α₀ none τ_p v_c' vis β₀ β τ_f τs_l))
  obtain ⟨out, hwK⟩ := read_write_exists F.hrK
    (.adt F.T F.n false (some (F.αs, F.θ₀)) F.τs (F.vs.set F.k f') F.ηs none F.φ)
  have hFR : Env.FoldFieldRewriteAt_m109C D Δ Γ (.resLoan true ℓ α₀ α τ_p v_c vis β₀ β τ_f τs_l)
      (Value.shrWrap_m117C L (.resLoan false ℓ α₀ none τ_p v_c' vis β₀ β τ_f τs_l)) Ω
      (Ω.update i out) :=
    ⟨i, F.x, F.root, out, F.Q₀, F.T, F.n, F.αs, F.θ₀, F.τs, F.vs, F.ηs, F.φ, F.k, F.hk, R, f',
      F.hcur, F.hget, F.hQ, F.hrK, hwK, hP, hread, hwP, hleaf, hwwf, hwal,
      fun T_d hT' hk' => by
        cases F.hT.unique hT'
        exact (hreb _ f'.toBC (hpath.write_toBC hread hwP) hXw).toSubtype,
      rfl⟩
  /- the class step and the decrease -/
  obtain ⟨hkeptN, hancN, hrider, hmbN, hrlN⟩ := Value.ActContentKept_m121D.node (ℓ := ℓ)
    (α₀ := α₀) (α := α) (β₀ := β₀) (β := β) (τ_p := τ_p) (τ_f := τ_f) (vis := vis) (τs := τs_l)
    L hkeep
  have hstep : Env.RealStepClass_m75D D Δ Γ Ω (Ω.update i out) :=
    .rewriteAt hFR hancN hkeptN hrider
  have hwAll : Write F.root (F.Q₀ ++ .field F.k :: R)
      (Value.shrWrap_m117C L (.resLoan false ℓ α₀ none τ_p v_c' vis β₀ β τ_f τs_l)) out :=
    Write.append F.hrK (.fieldAdt rfl (List.getElem?_eq_getElem F.hk) rfl rfl hwP) hwK
  have hsK : (Value.adt F.T F.n false (some (F.αs, F.θ₀)) F.τs F.vs F.ηs none F.φ).FoldedSpineAlong
      (.field F.k :: R) :=
    show ∃ v, F.vs[F.k]? = some v ∧ v.FoldedSpineAlong R from
      ⟨_, List.getElem?_eq_getElem F.hk, Value.LoanSpineAlong.foldedSpine R hP⟩
  have hsp : F.root.FoldedSpineAlong (F.Q₀ ++ .field F.k :: R) :=
    (Value.FoldedSpineAlong.append_iff_tuD F.hrK).mpr ⟨F.hQ, hsK⟩
  have h1 := hwAll.openMbCount_add hrAll hb hsp.noVml
  have h2 : (Ω.update i out).rlTrueCount +
      (Value.resLoan true ℓ α₀ α τ_p v_c vis β₀ β τ_f τs_l).rlTrueCount =
      Ω.rlTrueCount + (Value.shrWrap_m117C L
        (.resLoan false ℓ α₀ none τ_p v_c' vis β₀ β τ_f τs_l)).rlTrueCount :=
    EnvWrite.rlTrueCount_add (π := ⟨i, F.Q₀ ++ .field F.k :: R⟩) (.base hl hrAll)
      (.base hl hwAll rfl)
  refine ⟨Ω.update i out, .single hstep, ?_⟩
  by_cases hlt : (Value.shrWrap_m117C L
      (.resLoan false ℓ α₀ none τ_p v_c' vis β₀ β τ_f τs_l)).openMbCount <
      (Value.resLoan true ℓ α₀ α τ_p v_c vis β₀ β τ_f τs_l).openMbCount
  · exact (Env.lt6_m97D.rowLt (D := D) (Δ := Δ) (Γ := Γ)).openMb
      (Env.openMbCount_update_lt F.hget (by omega))
  · exact (Env.lt6_m97D.rowLt (D := D) (Δ := Δ) (Γ := Γ)).rlTrue
      (Env.openMbCount_update_eq F.hget (by omega)) (by omega)

/-- **`act` is closed from the value-level hypothesis** (round m121D, proved): every instance of
    round m116C's residue `Env.ActRes_m116C`, of either kind, is ACT-LIFT
    (`Env.actLift_m121D`); none of the residue's case conditions is needed. -/
theorem Env.actRes_of_contentKept_m121D {b : Bool} {Δ : TyVarCtx} {Γ : BC.LftCtx} {Ω : Env}
    {i : Nat} (hK : Value.ActLiftContentKept_m121D D Δ) (hs : Env.RealState_m68D D Δ Γ Ω)
    (F : Env.FoldSite_m73D D Ω i) (P : PathElems) (a : Lifetime) (u : Value) :
    Env.ActRes_m116C b D Δ Γ Ω i F P a u :=
  fun _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ hst hrel hce hfg hcont _ _ _ _ =>
    Env.actLift_m121D hK hs F hst hrel hce hfg hcont

/-- Proof-only (round m121D): **the open parts of the realization pass at a state, without
    `act`**: `Env.FoldOpen_m116C`'s `hideNt` and `botStruct` (verdicts there; both TRUE-argued,
    design UNFOLD-ERASE of round m117C). Its `act` is closed by ACT-LIFT from the value-level
    `Value.ActLiftContentKept_m121D` (`Env.actRes_of_contentKept_m121D`). -/
structure Env.FoldOpenNA_m121D (D : BC.DeclCtx) (Δ : TyVarCtx) (Γ : BC.LftCtx) (Ω : Env) :
    Prop where
  hideNt : Env.HideNtUnc_m116C D Δ Γ Ω
  botStruct : ∀ (b : Bool) (i : Nat) (F : Env.FoldSite_m73D D Ω i) (P : PathElems)
    (a : Lifetime) (u : Value), a ∈ Ω.hidden → F.root.FoldedSpineAlong P →
    ¬ F.root.InArlArbContent P → u.LandNode_m62D a →
    Env.BotStructUnc_m116C b D Δ Γ Ω i F P u

/-- Round m116C's open parts from the reduced ones and the value-level hypothesis (proved). -/
theorem Env.FoldOpenNA_m121D.toM116C {Δ : TyVarCtx} {Γ : BC.LftCtx} {Ω : Env}
    (h : Env.FoldOpenNA_m121D D Δ Γ Ω) (hK : Value.ActLiftContentKept_m121D D Δ)
    (hs : Env.RealState_m68D D Δ Γ Ω) : Env.FoldOpen_m116C D Δ Γ Ω :=
  ⟨h.hideNt, h.botStruct, fun _ _ F P a u _ _ _ _ => Env.actRes_of_contentKept_m121D hK hs F P a u⟩

/-- **The realization pass before a call, round m121D** (proved): `Env.callRealizeFO_m121D`
    (round m119D's pass with the two BC replay hypotheses discharged) with `act` closed by
    ACT-LIFT. Hypotheses:
    * `hK` — `Value.ActLiftContentKept_m121D` (value-level, state-independent; TRUE-argued: the
      structural content construction VGE of round m117C);
    * `hO` — `Env.FoldOpenNA_m121D` at the EC states of the run related to the start:
      `hideNt` (`Env.HideNtUnc_m116C`), `botStruct` (`Env.BotStructUnc_m116C`, both kinds);
      TRUE-argued (UNFOLD-ERASE, round m117C). -/
theorem Env.callRealize_m121D {Δ : TyVarCtx} {Γ : BC.LftCtx} {Ω₀ : Env}
    (hK : Value.ActLiftContentKept_m121D D Δ)
    (hO : ∀ Ω, Env.SimInvariantEC_m68D D Δ Γ [] Ω → Env.RealRel_m68D Ω₀ Ω →
      Env.FoldOpenNA_m121D D Δ Γ Ω) :
    Env.CallRealizeECI_m119D D Δ Γ (Env.VarBack_m119D Ω₀) Ω₀ :=
  Env.callRealizeFO_m121D fun Ω hinv hrel => (hO Ω hinv hrel).toM116C hK hinv.realState_m68D

/-- **The row `Env.SimKitOpen.callRealize_m106I` from the pass of round m121D** (round m121D,
    proved; round m126D: every hypothesis is a theorem, `Value.actLiftContentKept_m126D`,
    `Env.FoldOpenNA_m121D.of_realState_m126D`, and the row is the theorem
    `Env.SimInvariant.callRealize_m106I` of `HidingShapesUE126Row.lean`). Hypotheses: `hK` — `Value.ActLiftContentKept_m121D`
    (value-level); `hO` — `Env.FoldOpenNA_m121D` (`hideNt`: `Env.HideNtUnc_m116C`;
    `botStruct`: `Env.BotStructUnc_m116C`, both kinds), asked at the EC states of the run related
    to the start. No longer asked: `act` (`Env.ActRes_m116C`, closed by ACT-LIFT); the two pure-BC
    replay hypotheses (round m117C's theorems); `hkeep`, the side invariant, `hvar` (round m119D).
    Supersedes `Env.SimInvariant.callRealize_of_fo_m121D`. -/
theorem Env.SimInvariant.callRealize_of_m121D_m121D {Δ : TyVarCtx} {Γ : BC.LftCtx} {Ω : Env}
    (hK : Value.ActLiftContentKept_m121D D Δ)
    (hO : ∀ Ω₁, Env.SimInvariantEC_m68D D Δ Γ [] Ω₁ → Env.RealRel_m68D Ω Ω₁ →
      Env.FoldOpenNA_m121D D Δ Γ Ω₁)
    (h : Env.SimInvariant D Δ Γ [] Ω) :
    ∃ Ω', Reorg D Δ Γ Ω Γ Ω' ∧ Env.SimInvariant D Δ Γ [] Ω' ∧
      Env.LoansLanded D Γ Ω' ∧ Env.PromiseLandedInv D Γ Ω' ∧
      Ω'.toBC = Ω.toBC ∧ Ω'.hidden = Ω.hidden ∧ Ω'.anchors = Ω.anchors ∧
      Ω'.outFrames = Ω.outFrames ∧
      ∀ Γ₀ : BC.LftCtx,
        (∀ q ∈ Ω.bindings, ∀ {P name w}, Read q.2 P (.var name w) → w.Frozen Γ₀) →
        ∀ q ∈ Ω'.bindings, ∀ {P name w}, Read q.2 P (.var name w) → w.Frozen Γ₀ := by
  obtain ⟨Ω', hr, hec, hHR, hPR, hto, hhid, hanc, hout, -, -, hvb⟩ :=
    Env.callRealize_m121D hK hO h.toEC_m90I
  exact ⟨Ω', hr, hec.toSim_m68D, hec.loansLandedHS.toOld hHR, hec.promiseLandedHS.toOld hPR,
    hto, hhid, hanc, hout, hvb.frozen⟩

end BorrowCheck.LLBCA

end
