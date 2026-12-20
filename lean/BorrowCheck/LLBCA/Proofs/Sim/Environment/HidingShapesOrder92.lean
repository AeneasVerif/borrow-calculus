module

public import BorrowCheck.LLBCA.Proofs.Sim.Environment.HidingShapesPromise
public import BorrowCheck.LLBCA.Proofs.Sim.Environment.HidingShapesResInClose

@[expose] public section

/-! # One termination order for the realization pass (round m92C)

`reports/bc3-wC-m92.md`. Four measures coexist for REAL (`Env.realLt3_m72D`,
`Env.realLt3P_m79C`, round m89A's four-component tie-break, round m81D's five components), and
one step, the header retarget of a nested fold, lowers none of them. This file fixes

* **the order** `Env.realLtJ_m92C μ₅ μ₆`: lexicographic on the key
  `(openMbCount, rlTrueCount, openNodesP_m79C, openNodes_m72D, μ₅, μ₆)`, to be instantiated at
  `μ₅ := Env.foldedCnt_m81D`, `μ₆ := Env.visShr_m81D` (round m81D's counts, not in this base);
  every step class of the pass lowers one component and keeps the earlier ones, except the header
  retarget, which keeps the whole key;
* **order-neutral steps** (`Env.NeutralJ_m92C`) and **the pass step** (`Env.StepJ_m92C`): a
  composite step of the restricted classes that lowers the order *or reaches the goal*; neutral
  steps may be put in front of a pass step (`Env.StepJ_m92C.afterNeutral`,
  `Env.StepJ_m92C.ofNeutral`);
* **the cover obligation** `Env.JointCover_m92C` and **the pass** from it
  (`Env.callRealizeEC_of_order_m92C`): no step is asked to keep either half of the goal, and a
  retarget that realizes the last pair ends the pass;
* **the carried state across a header retarget** (`SpineTo_m62D.retargetCarry_m92C`): what the
  continuation inside the retargeted fold starts from; it is read off the descent state before
  the retarget and the value, not off the goal at the retargeted state.

The header retarget is bounded by the cover's own induction: inside one composite step every
retarget is followed by a selection strictly inside the retargeted fold. -/

namespace BorrowCheck.LLBCA

open BorrowCheck.LLBCA.HidingShapes

variable {D : BC.DeclCtx}

/-! ## The order -/

/-- Proof-only (round m92C): **the key of the order**: `openMbCount`, `rlTrueCount`, round m79C's
    count (a `⊥(some _)` node is a wrapper), round m72D's count (the tie-break when a wrap hits a
    `⊥(some _)` node), then two further counts `μ₅`, `μ₆`. -/
def Env.keyJ_m92C (μ₅ μ₆ : Env → Nat) (Ω : Env) : Nat × Nat × Nat × Nat × Nat × Nat :=
  (Ω.openMbCount, Ω.rlTrueCount, Env.openNodesP_m79C Ω, Env.openNodes_m72D Ω, μ₅ Ω, μ₆ Ω)

/-- Proof-only (round m92C): **the order of the realization pass**: the key, lexicographically. -/
def Env.realLtJ_m92C (μ₅ μ₆ : Env → Nat) (Ω' Ω : Env) : Prop :=
  Prod.Lex (· < ·) (Prod.Lex (· < ·) (Prod.Lex (· < ·) (Prod.Lex (· < ·)
    (Prod.Lex (· < ·) (· < ·)))))
    (Env.keyJ_m92C μ₅ μ₆ Ω') (Env.keyJ_m92C μ₅ μ₆ Ω)

/-- The order is well founded. -/
theorem Env.realLtJ_m92C.wf (μ₅ μ₆ : Env → Nat) : WellFounded (Env.realLtJ_m92C μ₅ μ₆) := by
  have hw : WellFounded (fun (p q : Nat × Nat × Nat × Nat × Nat × Nat) =>
      Prod.Lex (· < ·) (Prod.Lex (· < ·) (Prod.Lex (· < ·) (Prod.Lex (· < ·)
        (Prod.Lex (· < ·) (· < ·))))) p q) :=
    (Prod.lex Nat.lt_wfRel (Prod.lex Nat.lt_wfRel (Prod.lex Nat.lt_wfRel
      (Prod.lex Nat.lt_wfRel (Prod.lex Nat.lt_wfRel Nat.lt_wfRel))))).wf
  exact InvImage.wf (Env.keyJ_m92C μ₅ μ₆) hw

theorem Env.realLtJ_m92C.iff {μ₅ μ₆ : Env → Nat} {Ω' Ω : Env} :
    Env.realLtJ_m92C μ₅ μ₆ Ω' Ω ↔ Ω'.openMbCount < Ω.openMbCount ∨
      (Ω'.openMbCount = Ω.openMbCount ∧ (Ω'.rlTrueCount < Ω.rlTrueCount ∨
        (Ω'.rlTrueCount = Ω.rlTrueCount ∧
          (Env.openNodesP_m79C Ω' < Env.openNodesP_m79C Ω ∨
            (Env.openNodesP_m79C Ω' = Env.openNodesP_m79C Ω ∧
              (Env.openNodes_m72D Ω' < Env.openNodes_m72D Ω ∨
                (Env.openNodes_m72D Ω' = Env.openNodes_m72D Ω ∧
                  (μ₅ Ω' < μ₅ Ω ∨ (μ₅ Ω' = μ₅ Ω ∧ μ₆ Ω' < μ₆ Ω))))))))) := by
  simp only [Env.realLtJ_m92C, Env.keyJ_m92C, Prod.lex_def]

/-- The key, componentwise. -/
theorem Env.keyJ_m92C.ext {μ₅ μ₆ : Env → Nat} {Ω' Ω : Env}
    (h1 : Ω'.openMbCount = Ω.openMbCount) (h2 : Ω'.rlTrueCount = Ω.rlTrueCount)
    (h3 : Env.openNodesP_m79C Ω' = Env.openNodesP_m79C Ω)
    (h4 : Env.openNodes_m72D Ω' = Env.openNodes_m72D Ω) (h5 : μ₅ Ω' = μ₅ Ω)
    (h6 : μ₆ Ω' = μ₆ Ω) : Env.keyJ_m92C μ₅ μ₆ Ω' = Env.keyJ_m92C μ₅ μ₆ Ω := by
  simp only [Env.keyJ_m92C, h1, h2, h3, h4, h5, h6]

/-- The order only reads the key (left). -/
theorem Env.realLtJ_m92C.of_key_left {μ₅ μ₆ : Env → Nat} {Ω' Ω₁ Ω : Env}
    (he : Env.keyJ_m92C μ₅ μ₆ Ω' = Env.keyJ_m92C μ₅ μ₆ Ω₁)
    (h : Env.realLtJ_m92C μ₅ μ₆ Ω₁ Ω) : Env.realLtJ_m92C μ₅ μ₆ Ω' Ω := by
  unfold Env.realLtJ_m92C at h ⊢
  rw [he]
  exact h

/-- The order only reads the key (right): a decrease below a state with the same key. -/
theorem Env.realLtJ_m92C.of_key_right {μ₅ μ₆ : Env → Nat} {Ω' Ω₁ Ω : Env}
    (he : Env.keyJ_m92C μ₅ μ₆ Ω₁ = Env.keyJ_m92C μ₅ μ₆ Ω)
    (h : Env.realLtJ_m92C μ₅ μ₆ Ω' Ω₁) : Env.realLtJ_m92C μ₅ μ₆ Ω' Ω := by
  unfold Env.realLtJ_m92C at h ⊢
  rw [← he]
  exact h

/-! ### Per-component decrease lemmas

One lemma per component: the step classes of the pass are listed with the component they lower
in the report (DEAD-RIGHT-F in its three forms and the EC wrap of a node holding an open borrow:
first; D-RES: second; the EC wrap, ARL-WRAP and the `⊥` wrap at an open site: third, or fourth
when the wrapped node is a `⊥(some _)` node; the in-place unfold: fifth; the hide of a covered
shared loan: sixth). -/

/-- First component (DEAD-RIGHT-F: structure, loan, and the reserved-content `rewriteK` twin; the
    EC wrap of a node holding an open borrow). -/
theorem Env.realLtJ_m92C.of_openMb {μ₅ μ₆ : Env → Nat} {Ω' Ω : Env}
    (h : Ω'.openMbCount < Ω.openMbCount) : Env.realLtJ_m92C μ₅ μ₆ Ω' Ω :=
  Env.realLtJ_m92C.iff.mpr (.inl h)

/-- Second component (D-RES). -/
theorem Env.realLtJ_m92C.of_rlTrue {μ₅ μ₆ : Env → Nat} {Ω' Ω : Env}
    (he : Ω'.openMbCount = Ω.openMbCount) (h : Ω'.rlTrueCount < Ω.rlTrueCount) :
    Env.realLtJ_m92C μ₅ μ₆ Ω' Ω :=
  Env.realLtJ_m92C.iff.mpr (.inr ⟨he, .inl h⟩)

/-- Round m70D's measure at `rlTrueCount` (the conclusion of the rows `dr`, `drs`, `ta`,
    `dres`). -/
theorem Env.realLt_m70D.toLtJ_m92C {μ₅ μ₆ : Env → Nat} {Ω' Ω : Env}
    (h : Env.realLt_m70D Env.rlTrueCount Ω' Ω) : Env.realLtJ_m92C μ₅ μ₆ Ω' Ω := by
  rcases h with h | ⟨he, h⟩
  · exact .of_openMb h
  · exact .of_rlTrue he h

/-- Third component (the `⊥` wrap; the EC wrap and ARL-WRAP at a node that is not a
    `⊥(some _)` node). -/
theorem Env.realLtJ_m92C.of_openNodesP {μ₅ μ₆ : Env → Nat} {Ω' Ω : Env}
    (h1 : Ω'.openMbCount = Ω.openMbCount) (h2 : Ω'.rlTrueCount = Ω.rlTrueCount)
    (h : Env.openNodesP_m79C Ω' < Env.openNodesP_m79C Ω) : Env.realLtJ_m92C μ₅ μ₆ Ω' Ω :=
  Env.realLtJ_m92C.iff.mpr (.inr ⟨h1, .inr ⟨h2, .inl h⟩⟩)

/-- Round m79C's measure going down lowers the order (the `⊥` row,
    `Env.BotWrapAt_m79C.realLt3P`). -/
theorem Env.realLt3P_m79C.toLtJ_m92C {μ₅ μ₆ : Env → Nat} {Ω' Ω : Env}
    (h : Env.realLt3P_m79C Ω' Ω) : Env.realLtJ_m92C μ₅ μ₆ Ω' Ω := by
  rw [Env.realLt3P_m79C.iff] at h
  rcases h with h | ⟨h1, h | ⟨h2, h⟩⟩
  · exact .of_openMb h
  · exact .of_rlTrue h1 h
  · exact .of_openNodesP h1 h2 h

/-- Fourth component (the EC wrap and ARL-WRAP at a `⊥(some _)` node: round m79C's count is
    unchanged there, round m72D's goes down). -/
theorem Env.realLtJ_m92C.of_openNodes {μ₅ μ₆ : Env → Nat} {Ω' Ω : Env}
    (h1 : Ω'.openMbCount = Ω.openMbCount) (h2 : Ω'.rlTrueCount = Ω.rlTrueCount)
    (h3 : Env.openNodesP_m79C Ω' = Env.openNodesP_m79C Ω)
    (h : Env.openNodes_m72D Ω' < Env.openNodes_m72D Ω) : Env.realLtJ_m92C μ₅ μ₆ Ω' Ω :=
  Env.realLtJ_m92C.iff.mpr (.inr ⟨h1, .inr ⟨h2, .inr ⟨h3, .inl h⟩⟩⟩)

/-- **The first four components going down lexicographically lower the order** (the shape of
    round m89A's four-component measure `Env.realLt4P_m89A.iff`, so that every row proved for it
    is a row of this order). -/
theorem Env.realLtJ_m92C.of_lt4 {μ₅ μ₆ : Env → Nat} {Ω' Ω : Env}
    (h : Ω'.openMbCount < Ω.openMbCount ∨
      (Ω'.openMbCount = Ω.openMbCount ∧ (Ω'.rlTrueCount < Ω.rlTrueCount ∨
        (Ω'.rlTrueCount = Ω.rlTrueCount ∧
          (Env.openNodesP_m79C Ω' < Env.openNodesP_m79C Ω ∨
            (Env.openNodesP_m79C Ω' = Env.openNodesP_m79C Ω ∧
              Env.openNodes_m72D Ω' < Env.openNodes_m72D Ω)))))) :
    Env.realLtJ_m92C μ₅ μ₆ Ω' Ω := by
  rcases h with h | ⟨h1, h | ⟨h2, h | ⟨h3, h⟩⟩⟩
  · exact .of_openMb h
  · exact .of_rlTrue h1 h
  · exact .of_openNodesP h1 h2 h
  · exact .of_openNodes h1 h2 h3 h

/-- Fifth component (at `μ₅ := Env.foldedCnt_m81D`: the in-place unfold of a nested structure,
    which keeps the fields, hence the first four counts). -/
theorem Env.realLtJ_m92C.of_fifth {μ₅ μ₆ : Env → Nat} {Ω' Ω : Env}
    (h1 : Ω'.openMbCount = Ω.openMbCount) (h2 : Ω'.rlTrueCount = Ω.rlTrueCount)
    (h3 : Env.openNodesP_m79C Ω' = Env.openNodesP_m79C Ω)
    (h4 : Env.openNodes_m72D Ω' = Env.openNodes_m72D Ω) (h : μ₅ Ω' < μ₅ Ω) :
    Env.realLtJ_m92C μ₅ μ₆ Ω' Ω :=
  Env.realLtJ_m92C.iff.mpr (.inr ⟨h1, .inr ⟨h2, .inr ⟨h3, .inr ⟨h4, .inl h⟩⟩⟩⟩)

/-- Sixth component (at `μ₆ := Env.visShr_m81D`: the hide of a covered visible shared loan, which
    only flips a visibility flag). -/
theorem Env.realLtJ_m92C.of_sixth {μ₅ μ₆ : Env → Nat} {Ω' Ω : Env}
    (h1 : Ω'.openMbCount = Ω.openMbCount) (h2 : Ω'.rlTrueCount = Ω.rlTrueCount)
    (h3 : Env.openNodesP_m79C Ω' = Env.openNodesP_m79C Ω)
    (h4 : Env.openNodes_m72D Ω' = Env.openNodes_m72D Ω) (h5 : μ₅ Ω' = μ₅ Ω)
    (h : μ₆ Ω' < μ₆ Ω) : Env.realLtJ_m92C μ₅ μ₆ Ω' Ω :=
  Env.realLtJ_m92C.iff.mpr (.inr ⟨h1, .inr ⟨h2, .inr ⟨h3, .inr ⟨h4, .inr ⟨h5, h⟩⟩⟩⟩⟩)

/-! ### Round m79C's count across the rewrites that keep the fields

The header retarget, the in-place unfold and the hide replace a node by one with the same
children. Round m79C's count is the only component of the key for which no "same count at the
node ⇒ same count of the environment" lemma existed; unlike `Write.openNodesP_add_m79C` it holds
at **every** path (below a wrapper both sides count `0`). -/

/-- **A write of a node with the same count keeps the count**, at any path. -/
theorem Write.openNodesP_eq_m92C {w w' nv : Value} {P : PathElems} (hw : Write w P nv w') :
    ∀ {old : Value}, Read w P old → nv.openNodesP_m79C = old.openNodesP_m79C →
      w'.openNodesP_m79C = w.openNodesP_m79C := by
  induction hw with
  | base hP hout =>
      intro old hr he
      subst hP hout
      cases Read.det hr (.base rfl rfl)
      exact he
  | virtualMutLoan hv _ hout _ _ =>
      intro _ _ _
      subst hv hout
      simp only [Value.openNodesP_m79C]
  | activatedResLoan hv _ hout _ _ =>
      intro _ _ _
      subst hv hout
      simp only [Value.openNodesP_m79C]
  | bot hv _ hout _ _ =>
      intro _ _ _
      subst hv hout
      simp only [Value.openNodesP_m79C]
  | deadMutBorrow hv hP hout _ ih | deadShrBorrow hv hP hout _ ih
  | var hv hP hout _ ih | derefBox hv hP hout _ ih | derefMutBorrow hv hP hout _ ih
  | cyclicMutBorrow hv hP hout _ ih | pinnedMutBorrow hv hP hout _ ih
  | fakeMutLoan hv hP hout _ ih | shrLoan hv hP hout _ ih | activatedResBorrow hv hP hout _ ih
  | resLoan hv hP hout _ ih | cyclicResLoan hv hP hout _ ih | ifThenElse hv hP hout _ ih =>
      intro old hr he
      subst hv hP hout
      obtain ⟨c, hc, hrc⟩ := Read.cons_iff.mp hr
      simp only [Value.childAt, Option.some.injEq] at hc
      subst hc
      have := ih hrc he
      simp only [Value.openNodesP_m79C]
      omega
  | @fieldTuple v₀ v_n out₀ v_i v_i' vs i projs Pi hv hi hP hout _ ih =>
      intro old hr he
      subst hv hP hout
      obtain ⟨c, hc, hrc⟩ := Read.cons_iff.mp hr
      simp only [Value.childAt] at hc
      rw [hi] at hc
      cases hc
      have := ih hrc he
      have hs := Values.openNodesP_set_m79C (x := v_i') hi
      simp only [Value.openNodesP_m79C]
      omega
  | @fieldAdt v₀ v_n out₀ υ_f υ' T n cons αs? τs υs ηs ζ φ f projs Pi hv hf hP hout _ ih =>
      intro old hr he
      subst hv hP hout
      obtain ⟨c, hc, hrc⟩ := Read.cons_iff.mp hr
      simp only [Value.childAt] at hc
      rw [hf] at hc
      cases hc
      have := ih hrc he
      have hs := Values.openNodesP_set_m79C (x := υ') hf
      simp only [Value.openNodesP_m79C]
      omega
  | @fieldVariants v₀ v_n out₀ υ_f υ' T n τs υs V f projs Pi hv hf hP hout _ ih =>
      intro old hr he
      subst hv hP hout
      obtain ⟨c, hc, hrc⟩ := Read.cons_iff.mp hr
      simp only [Value.childAt] at hc
      rw [hf] at hc
      cases hc
      have := ih hrc he
      have hs := Values.openNodesP_set_m79C (x := υ') hf
      simp only [Value.openNodesP_m79C]
      omega

/-- **A rewrite of a node of a folded field by a node with the same count keeps round m79C's
    count of the environment** (header retarget, in-place unfold, hide). -/
theorem Env.FoldFieldRewrite.openNodesP_eq_m92C {Δ : TyVarCtx} {Γ : BC.LftCtx} {N u : Value}
    {Ω Ω' : Env} (h : Env.FoldFieldRewrite D Δ Γ N u Ω Ω')
    (he : u.openNodesP_m79C = N.openNodesP_m79C) :
    Env.openNodesP_m79C Ω' = Env.openNodesP_m79C Ω := by
  obtain ⟨i, x, root, out, Q, T, n, αs, θ₀, τs, vs, ηs, φ, k, hk, P, f', -, hget, -, hrK, hwK,
    -, hrN, hwP, -, -, -, -, rfl⟩ := h
  have hrAll : Read root (Q ++ .field k :: P) N :=
    hrK.append (.fieldAdt rfl (List.getElem?_eq_getElem hk) rfl hrN)
  have hwAll : Write root (Q ++ .field k :: P) u out :=
    Write.append hrK (.fieldAdt rfl (List.getElem?_eq_getElem hk) rfl rfl hwP) hwK
  have e1 := hwAll.openNodesP_eq_m92C hrAll he
  have e2 := Env.openNodesP_update_m79C (out := out) hget
  omega

/-- The count of an ADT node reads its fields only: the header retarget (other header and type
    arguments) and the in-place unfold (other constructor flag, header and existential
    instantiation) keep it. -/
theorem Value.openNodesP_adt_m92C {T : String} {n : Nat} {c : Bool} {hd : Option AdtHeader}
    {τs : List BC.Ty} {vs : List Value} {ηs : List Lifetime} {ζ : Option Lifetime} {φ : Bool} :
    (Value.adt T n c hd τs vs ηs ζ φ).openNodesP_m79C = Values.openNodesP_m79C vs + 1 := by
  simp only [Value.openNodesP_m79C]

/-- The count is blind to the visibility flag of a shared loan (the hide keeps it). -/
theorem Value.openNodesP_shrLoan_m92C {vis : Bool} {ℓ : LoanId} {α : Option Lifetime}
    {w : Value} : (Value.shrLoan vis ℓ α w).openNodesP_m79C = w.openNodesP_m79C + 1 := by
  simp only [Value.openNodesP_m79C]

/-- **The header retarget keeps round m79C's count**: a rewrite of a nested folded node into the
    same node with another header and other type arguments. -/
theorem Env.FoldFieldRewrite.openNodesP_retarget_m92C {Δ : TyVarCtx} {Γ : BC.LftCtx}
    {Ω Ω' : Env} {T : String} {n : Nat} {c c' : Bool} {hd hd' : Option AdtHeader}
    {τs τs' : List BC.Ty} {ws : List Value} {ηs ηs' : List Lifetime} {ζ ζ' : Option Lifetime}
    {φ φ' : Bool}
    (h : Env.FoldFieldRewrite D Δ Γ (.adt T n c hd τs ws ηs ζ φ)
      (.adt T n c' hd' τs' ws ηs' ζ' φ') Ω Ω') :
    Env.openNodesP_m79C Ω' = Env.openNodesP_m79C Ω :=
  h.openNodesP_eq_m92C (by rw [Value.openNodesP_adt_m92C, Value.openNodesP_adt_m92C])

/-- **The hide keeps round m79C's count.** -/
theorem Env.FoldFieldRewrite.openNodesP_hide_m92C {Δ : TyVarCtx} {Γ : BC.LftCtx}
    {Ω Ω' : Env} {vis vis' : Bool} {ℓ : LoanId} {α : Option Lifetime} {w : Value}
    (h : Env.FoldFieldRewrite D Δ Γ (.shrLoan vis ℓ α w) (.shrLoan vis' ℓ α w) Ω Ω') :
    Env.openNodesP_m79C Ω' = Env.openNodesP_m79C Ω :=
  h.openNodesP_eq_m92C (by rw [Value.openNodesP_shrLoan_m92C, Value.openNodesP_shrLoan_m92C])

/-! ## Order-neutral steps and the pass step -/

/-- Proof-only (round m92C): **an order-neutral step**: a step of the restricted classes keeping
    the whole key. The header retarget of a nested fold is one (it keeps the fields). It is never
    a step of the pass by itself. -/
def Env.NeutralJ_m92C (μ₅ μ₆ : Env → Nat) (D : BC.DeclCtx) (Δ : TyVarCtx) (Γ : BC.LftCtx)
    (Ω Ω' : Env) : Prop :=
  Env.RealStepClass_m75D D Δ Γ Ω Ω' ∧ Env.keyJ_m92C μ₅ μ₆ Ω' = Env.keyJ_m92C μ₅ μ₆ Ω

/-- A neutral step of round m76D that also keeps the three other counts is order-neutral. -/
theorem Env.NeutralStep_m76D.toJ_m92C {μ₅ μ₆ : Env → Nat} {Δ : TyVarCtx} {Γ : BC.LftCtx}
    {Ω Ω' : Env} (h : Env.NeutralStep_m76D D Δ Γ Ω Ω')
    (h3 : Env.openNodesP_m79C Ω' = Env.openNodesP_m79C Ω) (h5 : μ₅ Ω' = μ₅ Ω)
    (h6 : μ₆ Ω' = μ₆ Ω) : Env.NeutralJ_m92C μ₅ μ₆ D Δ Γ Ω Ω' := by
  have hcl := h.toClass
  obtain ⟨-, -, -, -, -, -, -, e1, e2, e4, -⟩ := h
  exact ⟨hcl, Env.keyJ_m92C.ext e1 e2 h3 e4 h5 h6⟩

/-- **A chain of order-neutral steps** keeps `Env.RealState_m68D`, the relation to the start and
    the key, and is empty or a composite restricted step. -/
theorem Env.neutralChainJ_m92C {μ₅ μ₆ : Env → Nat} {Δ : TyVarCtx} {Γ : BC.LftCtx} {Ω Ω₁ : Env}
    (hs : Env.RealState_m68D D Δ Γ Ω)
    (h : Relation.ReflTransGen (Env.NeutralJ_m92C μ₅ μ₆ D Δ Γ) Ω Ω₁) :
    Env.RealState_m68D D Δ Γ Ω₁ ∧ Env.RealRel_m68D Ω Ω₁ ∧
      (Ω₁ = Ω ∨ Relation.TransGen (Env.RealStepClass_m75D D Δ Γ) Ω Ω₁) ∧
      Env.keyJ_m92C μ₅ μ₆ Ω₁ = Env.keyJ_m92C μ₅ μ₆ Ω := by
  induction h with
  | refl => exact ⟨hs, Env.RealRel_m68D.refl Ω, .inl rfl, rfl⟩
  | tail _ hst ih =>
      obtain ⟨hs₁, hrel₁, hor, hk⟩ := ih
      obtain ⟨hcl, he⟩ := hst
      obtain ⟨-, hs₂, hrel₂⟩ := hcl.realStep hs₁
      refine ⟨hs₂, hrel₁.trans hrel₂, ?_, he.trans hk⟩
      rcases hor with rfl | htg
      · exact .inr (.single hcl)
      · exact .inr (.tail htg hcl)

/-- Proof-only (round m92C): the goal of the pass. -/
def Env.JointRealized_m92C (D : BC.DeclCtx) (Ω : Env) : Prop :=
  Env.HiddenRealized_m65D D Ω ∧ Env.PromiseRealized_m65D D Ω

/-- Proof-only (round m92C): **a strict step**: a composite step of the restricted classes
    lowering the order (what every row gives). -/
def Env.StepLtJ_m92C (μ₅ μ₆ : Env → Nat) (D : BC.DeclCtx) (Δ : TyVarCtx) (Γ : BC.LftCtx)
    (Ω : Env) : Prop :=
  ∃ Ω', Relation.TransGen (Env.RealStepClass_m75D D Δ Γ) Ω Ω' ∧ Env.realLtJ_m92C μ₅ μ₆ Ω' Ω

/-- Proof-only (round m92C): **a step of the pass**: a composite step of the restricted classes
    that lowers the order or reaches the goal. -/
def Env.StepJ_m92C (μ₅ μ₆ : Env → Nat) (D : BC.DeclCtx) (Δ : TyVarCtx) (Γ : BC.LftCtx)
    (Ω : Env) : Prop :=
  ∃ Ω', Relation.TransGen (Env.RealStepClass_m75D D Δ Γ) Ω Ω' ∧
    (Env.realLtJ_m92C μ₅ μ₆ Ω' Ω ∨ Env.JointRealized_m92C D Ω')

/-- A strict step is a step of the pass. -/
theorem Env.StepLtJ_m92C.toStepJ {μ₅ μ₆ : Env → Nat} {Δ : TyVarCtx} {Γ : BC.LftCtx} {Ω : Env}
    (h : Env.StepLtJ_m92C μ₅ μ₆ D Δ Γ Ω) : Env.StepJ_m92C μ₅ μ₆ D Δ Γ Ω := by
  obtain ⟨Ω', hst, hlt⟩ := h
  exact ⟨Ω', hst, .inl hlt⟩

/-- **A strict step after a chain of order-neutral steps is a strict step** (the composite row:
    header retargets, then a row). -/
theorem Env.StepLtJ_m92C.afterNeutral {μ₅ μ₆ : Env → Nat} {Δ : TyVarCtx} {Γ : BC.LftCtx}
    {Ω Ω₁ : Env} (hs : Env.RealState_m68D D Δ Γ Ω)
    (hch : Relation.ReflTransGen (Env.NeutralJ_m92C μ₅ μ₆ D Δ Γ) Ω Ω₁)
    (h : Env.StepLtJ_m92C μ₅ μ₆ D Δ Γ Ω₁) : Env.StepLtJ_m92C μ₅ μ₆ D Δ Γ Ω := by
  obtain ⟨-, -, hor, hk⟩ := Env.neutralChainJ_m92C hs hch
  obtain ⟨Ω', hst, hlt⟩ := h
  refine ⟨Ω', ?_, hlt.of_key_right hk⟩
  rcases hor with rfl | htg
  · exact hst
  · exact htg.trans hst

/-- **A step of the pass after a chain of order-neutral steps is a step of the pass.** -/
theorem Env.StepJ_m92C.afterNeutral {μ₅ μ₆ : Env → Nat} {Δ : TyVarCtx} {Γ : BC.LftCtx}
    {Ω Ω₁ : Env} (hs : Env.RealState_m68D D Δ Γ Ω)
    (hch : Relation.ReflTransGen (Env.NeutralJ_m92C μ₅ μ₆ D Δ Γ) Ω Ω₁)
    (h : Env.StepJ_m92C μ₅ μ₆ D Δ Γ Ω₁) : Env.StepJ_m92C μ₅ μ₆ D Δ Γ Ω := by
  obtain ⟨-, -, hor, hk⟩ := Env.neutralChainJ_m92C hs hch
  obtain ⟨Ω', hst, hlt | hj⟩ := h
  · refine ⟨Ω', ?_, .inl (hlt.of_key_right hk)⟩
    rcases hor with rfl | htg
    · exact hst
    · exact htg.trans hst
  · refine ⟨Ω', ?_, .inr hj⟩
    rcases hor with rfl | htg
    · exact hst
    · exact htg.trans hst

/-- **After an order-neutral step: "realized, or a step exists" is a step of the pass** — the true
    form of the residue left at the retargeted state: a header retarget that realizes the last
    pair is a step of the pass by itself, and otherwise the step found at the retargeted state is
    composed with it. -/
theorem Env.StepJ_m92C.ofNeutral {μ₅ μ₆ : Env → Nat} {Δ : TyVarCtx} {Γ : BC.LftCtx}
    {Ω Ω₁ : Env} (hs : Env.RealState_m68D D Δ Γ Ω)
    (hst : Env.NeutralJ_m92C μ₅ μ₆ D Δ Γ Ω Ω₁)
    (h : Env.JointRealized_m92C D Ω₁ ∨ Env.StepJ_m92C μ₅ μ₆ D Δ Γ Ω₁) :
    Env.StepJ_m92C μ₅ μ₆ D Δ Γ Ω := by
  rcases h with hj | h
  · exact ⟨Ω₁, .single hst.1, .inr hj⟩
  · exact h.afterNeutral hs (.single hst)

/-! ## The cover obligation and the pass -/

/-- Proof-only (round m92C): **the cover obligation of the single pass**: at every EC state of the
    run (satisfying the side invariant `I`, e.g. the view fact) that misses
    `HiddenRealized ∧ PromiseRealized`, a step of the pass exists. -/
def Env.JointCover_m92C (μ₅ μ₆ : Env → Nat) (D : BC.DeclCtx) (Δ : TyVarCtx) (Γ : BC.LftCtx)
    (I : Env → Prop) (Ω₀ : Env) : Prop :=
  ∀ Ω, Env.SimInvariantEC_m68D D Δ Γ [] Ω → I Ω → Env.RealRel_m68D Ω₀ Ω →
    ¬ Env.JointRealized_m92C D Ω → Env.StepJ_m92C μ₅ μ₆ D Δ Γ Ω

/-- The cover from a hidden cover and a promise cover (the promise cover may assume the hidden
    half and need not keep it; either may return a strict step or a step reaching the goal). -/
theorem Env.jointCover_of_halves_m92C {μ₅ μ₆ : Env → Nat} {Δ : TyVarCtx} {Γ : BC.LftCtx}
    {I : Env → Prop} {Ω₀ : Env}
    (hL : ∀ Ω, Env.SimInvariantEC_m68D D Δ Γ [] Ω → I Ω → Env.RealRel_m68D Ω₀ Ω →
      ¬ Env.HiddenRealized_m65D D Ω → Env.StepJ_m92C μ₅ μ₆ D Δ Γ Ω)
    (hP : ∀ Ω, Env.SimInvariantEC_m68D D Δ Γ [] Ω → I Ω → Env.RealRel_m68D Ω₀ Ω →
      Env.HiddenRealized_m65D D Ω → ¬ Env.PromiseRealized_m65D D Ω →
      Env.StepJ_m92C μ₅ μ₆ D Δ Γ Ω) :
    Env.JointCover_m92C μ₅ μ₆ D Δ Γ I Ω₀ := by
  intro Ω hinv hi hrel hn
  by_cases hh : Env.HiddenRealized_m65D D Ω
  · exact hP Ω hinv hi hrel hh fun hp => hn ⟨hh, hp⟩
  · exact hL Ω hinv hi hrel hh

/-- A composite restricted step keeps the EC `sim_inv`, the relation and the side invariant. -/
theorem Env.RealStepKeeps_m76D.transGenI_m92C {Δ : TyVarCtx} {Γ : BC.LftCtx} {I : Env → Prop}
    (hkeep : Env.RealStepKeeps_m76D D Δ Γ)
    (hI : ∀ Ω Ω', Env.SimInvariantEC_m68D D Δ Γ [] Ω → I Ω →
      Env.RealStepClass_m75D D Δ Γ Ω Ω' → I Ω') {Ω Ω' : Env}
    (h : Relation.TransGen (Env.RealStepClass_m75D D Δ Γ) Ω Ω')
    (hinv : Env.SimInvariantEC_m68D D Δ Γ [] Ω) (hi : I Ω) :
    Reorg D Δ Γ Ω Γ Ω' ∧ Env.SimInvariantEC_m68D D Δ Γ [] Ω' ∧ Env.RealRel_m68D Ω Ω' ∧ I Ω' := by
  induction h with
  | single hs =>
      obtain ⟨hr, hinv', hrel⟩ := hkeep _ _ hinv hs
      exact ⟨hr, hinv', hrel, hI _ _ hinv hi hs⟩
  | tail _ hs ih =>
      obtain ⟨hr₁, hinv₁, hrel₁, hi₁⟩ := ih
      obtain ⟨hr₂, hinv₂, hrel₂⟩ := hkeep _ _ hinv₁ hs
      exact ⟨hr₁.trans hr₂, hinv₂, hrel₁.trans hrel₂, hI _ _ hinv₁ hi₁ hs⟩

/-- **REAL before a call from the cover obligation over the single order** (round m79C's single
    pass over `Env.realLtJ_m92C`, with a side invariant `I` kept by the restricted classes and a
    cover that may return a step reaching the goal). Termination is the order only: the goal is
    re-tested after each composite step, and a step reaching the goal ends the pass. -/
theorem Env.callRealizeEC_of_order_m92C {μ₅ μ₆ : Env → Nat} {Δ : TyVarCtx} {Γ : BC.LftCtx}
    {Ω₀ : Env} (I : Env → Prop) (hkeep : Env.RealStepKeeps_m76D D Δ Γ)
    (hI : ∀ Ω Ω', Env.SimInvariantEC_m68D D Δ Γ [] Ω → I Ω →
      Env.RealStepClass_m75D D Δ Γ Ω Ω' → I Ω')
    (hcov : Env.JointCover_m92C μ₅ μ₆ D Δ Γ I Ω₀) (h₀ : I Ω₀) :
    Env.CallRealizeEC_m68D D Δ Γ Ω₀ := by
  intro hinv
  have key : ∀ Ω, Env.SimInvariantEC_m68D D Δ Γ [] Ω → I Ω → Env.RealRel_m68D Ω₀ Ω →
      ∃ Ω', Reorg D Δ Γ Ω Γ Ω' ∧ Env.SimInvariantEC_m68D D Δ Γ [] Ω' ∧
        Env.RealRel_m68D Ω₀ Ω' ∧ Env.JointRealized_m92C D Ω' := by
    intro Ω
    induction Ω using (Env.realLtJ_m92C.wf μ₅ μ₆).induction with
    | _ Ω ih =>
        intro hinvΩ hi hrel
        by_cases hg : Env.JointRealized_m92C D Ω
        · exact ⟨Ω, .refl, hinvΩ, hrel, hg⟩
        · obtain ⟨Ω₁, hst, hor⟩ := hcov Ω hinvΩ hi hrel hg
          obtain ⟨hr, hinv₁, hrel₁, hi₁⟩ := hkeep.transGenI_m92C hI hst hinvΩ hi
          rcases hor with hlt | hj
          · obtain ⟨Ω₂, hr₂, hinv₂, hrel₂, hg₂⟩ := ih Ω₁ hlt hinv₁ hi₁ (hrel.trans hrel₁)
            exact ⟨Ω₂, hr.trans hr₂, hinv₂, hrel₂, hg₂⟩
          · exact ⟨Ω₁, hr, hinv₁, hrel.trans hrel₁, hj⟩
  obtain ⟨Ω', hr, hinv', hrel, hh, hp⟩ := key Ω₀ hinv h₀ (Env.RealRel_m68D.refl Ω₀)
  obtain ⟨hto, hhid, hanc, hout, -⟩ := hrel
  exact ⟨Ω', hr, hinv', hh, hp, hto, hhid, hanc, hout,
    fun _ _ hP3 => hP3.of_outFrames_eq hout
      (Env.ChainSubTuD.of_perm (fun a => by rw [hhid]) fun q => by rw [hanc]),
    fun _ _ hX => hX.of_outFrames_eq hout⟩

/-! ## The carried state across a header retarget -/

/-- **What the continuation inside a retargeted fold starts from** (round m79C's P3, replacing the
    residue "a step exists at the retargeted state"). Before the retarget the descent is at a
    nested folded node `T⟨…⟩{ws}` whose target `T⟨αs', τs'⟩` does not reflect the subject along
    `π` in the walk context `Γw`. The retarget changes the header only, so afterwards, with the
    same fields `ws`: the subject's path goes on into a field `ws[j]`; the field type of the *new*
    header does not reflect the subject along the rest `π₂` of the path; and either the field's
    own view reflects it (a descent state at the root of the field of the retargeted fold, now a
    fold site), or there is an innermost fold drop strictly inside the field. Both cases are
    selections strictly inside the retargeted fold, with a strictly shorter rest of the path.
    Nothing is read off the goal at the retargeted state: the subject may be realized there. -/
theorem SpineTo_m62D.retargetCarry_m92C {Δ : TyVarCtx} {Γ Γw : BC.LftCtx} (hD : D.WellFormed)
    {T : String} {n : Nat} {hd : Option AdtHeader} {τs : List BC.Ty} {ws : List Value}
    {ηs : List Lifetime} {φ : Bool} {Rrest : PathElems} {π : List HStep_m61D} {u : Value}
    {a : Lifetime} {αs' : List (Option Lifetime)} {τs' : List BC.Ty} {T_d : BC.TypeDecl}
    (hsp : SpineTo_m62D (.adt T n false hd τs ws ηs none φ) Rrest π u)
    (hn : u.LandNode_m62D a) (hT : D.HasTypeDecl T T_d)
    (hns : ¬ Sees_m61D D Γw (.adt T (αs'.map BC.LftVar.ofOpt) τs') π (some a))
    (hwf : ∀ (j : Nat) (w : Value), ws[j]? = some w → ∃ Α ad, w.WellFormed D Δ Γ Α ad)
    (hah : ∀ (j : Nat) (w : Value), ws[j]? = some w → w.AnchorsHidden) (hΓ : BC.Ctx.Le Γ Γw) :
    ∃ (j : Nat) (w : Value) (R₂ : PathElems) (π₂ : List HStep_m61D),
      Rrest = .field j :: R₂ ∧ π = .field n (ηs.map some) j :: π₂ ∧ ws[j]? = some w ∧
      SpineTo_m62D w R₂ π₂ u ∧
      (∀ τ, (T_d.fieldTypesExists n αs' τs' (ηs.map some))[j]? = some τ →
        ¬ Sees_m61D D Γw τ π₂ (some a)) ∧
      ((Sees_m61D D Γw w.toBC π₂ (some a) ∧ Value.NoDropBelow_m76D D Γw w R₂ u a) ∨
        Value.FoldDropIn_m76D D Δ Γ Γw w R₂ u a) := by
  cases hsp with
  | nil => simp only [Value.LandNode_m62D] at hn
  | @adt _ _ _ _ _ _ _ _ j w _ R₂ π₂ hw hsp' =>
      refine ⟨j, w, R₂, π₂, rfl, by simp, hw, hsp', ?_, ?_⟩
      · rintro τ hτ ⟨Γe, τe, hwalk, hdead⟩
        exact hns ⟨Γe, τe, .adt rfl hT hτ hwalk, hdead⟩
      · obtain ⟨Α, ad, hwfw⟩ := hwf j w hw
        exact SpineTo_m62D.seesOrDropIn_m76D hD hsp' hn hwfw (hah j w hw) hΓ

end BorrowCheck.LLBCA

end
