module

public import BorrowCheck.LLBCA.Proofs.Sim.Environment.HidingShapesSelect
public import BorrowCheck.LLBCA.Proofs.Sim.Reorg.FoldWrapV

@[expose] public section

/-! # WRAP-V-F as a REAL step: the RightForget row needs no `hfn` (round m71D)

`reports/bc3-wD-m71.md`. Round m70D found that the premise `hfn` of `Env.realRightForget_m69D`
(the field stays forgettable once the Dead-Right leaf below Subtype-MutableLoan-RightForget is
replaced by a dead borrow) is false (crate RFX), and argued that no REAL step exists there. That
argument only considered field values whose BC view is a borrow tree. The existing step
**WRAP-V-F₀** (`Env.FoldWrapVStep₀`, `Reorg/FoldWrapV.lean`: the node typed by RightForget at a
live `ρ` is wrapped as `VML(ρ, ρ, N, τ_N, [])`) realizes the shape at the RightForget node itself:

* its premises are exactly RightForget's (`ρ` live, the killed typing, the forgettability of the
  node as it is — nothing about a rewritten leaf);
* the new node's BC view is the field type's node `mut_loan ρ τ_N`, so the field re-checks by
  reflexivity at that position;
* no folded spine enters a virtual mutable loan (`Value.FoldedSpineAlong`), so every subject of
  the wrapped node is landed by the first disjunct of `Value.LandedAt`, and every mutable borrow
  of the wrapped node is unexposed (`Value.ExposedMB`).

Here (all additive, with no open obligation in this file; nothing is used by the build):

* `Value.landedAt_below_vml_m71D`: every path strictly below a virtual mutable loan is landed;
* `Env.FoldWrapVStepM.realStep_m71D`: WRAP-V-F (any side condition) is a REAL step for
  `Env.RealState_m68D` and the relation `Env.RealRel_m68D`;
* `Env.FoldWrapVStepM.landed_below_m71D`: after it, every path strictly below the written
  virtual loan is landed;
* `Env.FoldWrapVStep.openMbCount_lt_m71D`: the fold-pass form (the wrapped node holds a counted
  mutable borrow) lowers `Env.openMbCount`;
* `Env.RealStepClass_m71D` (round m68D's classes and WRAP-V-F₀), `Env.RealStepKeeps_m71D`,
  `Env.RealCover_m71D`, `Env.hiddenPhase_of_cover_m71D`;
* `Env.realRightForget_wrapV_m71D`: the RightForget row with RightForget's own premises only
  (no `hfn`), for a node at a structural path holding a counted mutable borrow;
* `Env.FoldWrapVStepM.of_killTyped_struct_m71D`, `Env.realRightForget_wrapV_struct_m71D`: the
  same at a fold reached structurally (residue-free; round m144A deleted the scope rows);
* `Env.DropRow_m71D` (round m70D's rows and the two WRAP-V-F rows), `Env.DropRow_m71D.step`,
  `Env.DropSelect_m71D`, `Env.realCover_of_dropSelect_m71D`, `Env.hiddenPhase_of_dropSelect_m71D`.
-/

namespace BorrowCheck.LLBCA

open BorrowCheck.LLBCA.HidingShapes

variable {D : BC.DeclCtx}

/-! ## A virtual mutable loan lands what it holds -/

/-- No folded spine passes strictly below a virtual mutable loan. -/
theorem Value.not_foldedSpine_below_vml_m71D {v : Value} {N R : PathElems} {e : PathElem}
    {a b : Lifetime} {m : Value} {τ : BC.Ty} {l : List BC.Ty}
    (hr : Read v N (.virtualMutLoan a b m τ l)) : ¬ v.FoldedSpineAlong (N ++ e :: R) := by
  intro h
  have hs := Value.FoldedSpineAlong.suffix_m68D h hr
  cases e with
  | var | deref | loan | cycle | bot | field | ifThenElse =>
      simp [Value.FoldedSpineAlong] at hs

/-- **Every subject strictly below a virtual mutable loan is landed** (off the folded spine: the
    first disjunct of `Value.LandedAt`), in every environment and for every lifetime. -/
theorem Value.landedAt_below_vml_m71D {Ω : Env} {v : Value} {N R : PathElems} {e : PathElem}
    {a b : Lifetime} {m : Value} {τ : BC.Ty} {l : List BC.Ty} {c : Lifetime}
    (hr : Read v N (.virtualMutLoan a b m τ l)) : v.LandedAt D Ω (N ++ e :: R) c :=
  .inl (Value.not_foldedSpine_below_vml_m71D hr)

/-- **No mutable borrow strictly below a virtual mutable loan is exposed** (`Value.ExposedMB`
    asks for a folded spine): the promise clause is vacuous for the borrows of a wrapped node. -/
theorem Value.not_exposedMB_below_vml_m71D {v : Value} {N R : PathElems} {e : PathElem}
    {a b : Lifetime} {m : Value} {τ : BC.Ty} {l : List BC.Ty}
    (hr : Read v N (.virtualMutLoan a b m τ l)) : ¬ v.ExposedMB D (N ++ e :: R) :=
  fun h => Value.not_foldedSpine_below_vml_m71D hr h.1

/-! ## WRAP-V-F in the vocabulary of the realization pass -/

/-- **WRAP-V-F is a REAL step** (for the part of the EC `sim_inv` in `Env.RealState_m68D`, and the
    relation with the start state), for any side condition on the wrapped node. The `Reorg` and the
    structural part are `Env.FoldWrapVStepM.reorg`; `hidden_wf` and `outer_revealed_covered` by
    `Env.RetargetFacts.updateCur` (the binding's BC view is unchanged, the unreserved loans are
    kept); the EC landing clauses by `Env.landingHS_of_outer_eq_m68D` (the frames below the current
    one are unchanged; the current-frame clauses are re-derived from well-formedness). -/
theorem Env.FoldWrapVStepM.realStep_m71D {Mb : Value → Prop} {Δ : TyVarCtx} {Γ : BC.LftCtx}
    {Ω Ω' : Env} (hs : Env.RealState_m68D D Δ Γ Ω) (h : Env.FoldWrapVStepM Mb D Δ Γ Ω Ω') :
    Reorg D Δ Γ Ω Γ Ω' ∧ Env.RealState_m68D D Δ Γ Ω' ∧ Env.RealRel_m68D Ω Ω' := by
  obtain ⟨hwf, hhw, hacyc, hcc, horc, hLL, hPL, hup⟩ := hs
  obtain ⟨hreorg, hwf', hacyc', hcc', hto, hb, hhid, hanc⟩ := h.reorg hwf hhw hacyc hcc
  obtain ⟨i, x, root, out, Q, T, n, αs, θ₀, τs, vs, ηs, ζ, φ, k, hk, P, N, f', ρ, τ_N, hcur, hget,
    -, hrK, hwK, -, -, hrN, hwP, -, -, -, -, -, -, -, -, rfl⟩ := h
  have hrAll : Read root (Q ++ .field k :: P) N :=
    hrK.append (.fieldAdt rfl (List.getElem?_eq_getElem hk) rfl hrN)
  have hwAll : Write root (Q ++ .field k :: P) (.virtualMutLoan ρ ρ N τ_N []) out :=
    Write.append hrK (.fieldAdt rfl (List.getElem?_eq_getElem hk) rfl rfl hwP) hwK
  have hres : root.ResKept out :=
    Write.resKept_of_kept hwAll hrAll fun r hr' => by simpa [Value.resFalseLoans] using hr'
  have hf := Env.RetargetFacts.updateCur hhw horc hget hcur hb hhid
    (hwK.toBC_congr hrK (Value.toBC_wrapFoldedField k _)) hres
  have hout : (Ω.update i out).outFrames = Ω.outFrames := Env.outFrames_update_of_lt Ω i out hcur
  have hlen : (Ω.update i out).curFrame.bindings.length = Ω.curFrame.bindings.length :=
    Env.curFrame_bindings_length_update Ω i out
  have houtB : ∀ j, Ω.curFrame.bindings.length ≤ j →
      (Ω.update i out).bindings[j]? = Ω.bindings[j]? := fun j hj =>
    Env.update_rest hget out j (by omega)
  have hup' : Env.UpWf Γ (Ω.update i out) :=
    hup.update (fun c hc => by rw [hhid]; exact List.mem_toFinset.mp (hup.1 c hc).1)
      (fun p hp => by rw [hanc] at hp; exact hp)
      (fun x' old hg c hc β hle => by
        rw [hget] at hg
        cases hg
        rw [hwK.toBC_congr hrK (Value.toBC_wrapFoldedField k _)]
        exact hup.2.1 c hc β hle x root (List.mem_of_getElem? hget))
  obtain ⟨hLL', hPL'⟩ := Env.landingHS_of_outer_eq_m68D hwf'.toWellFormed hf.hiddenWf hup' hlen
    houtB hhid hanc hLL hPL
  exact ⟨hreorg, ⟨hwf', hf.hiddenWf, hacyc', hcc', hf.orc, hLL', hPL', hup'⟩,
    ⟨hto, hhid, hanc, hout, rfl⟩⟩

/-- **After WRAP-V-F every path strictly below the written virtual loan is landed**: the new root
    of the (current-frame) binding reads the virtual loan at the written path. -/
theorem Env.FoldWrapVStepM.landed_below_m71D {Mb : Value → Prop} {Δ : TyVarCtx} {Γ : BC.LftCtx}
    {Ω Ω' : Env} (h : Env.FoldWrapVStepM Mb D Δ Γ Ω Ω') :
    ∃ (i : Nat) (x : String) (root' : Value) (N : PathElems),
      i < Ω.curFrame.bindings.length ∧ Ω'.bindings[i]? = some (.named x, root') ∧
      ∀ (e : PathElem) (R : PathElems) (a : Lifetime) (E : Env),
        root'.LandedAt D E (N ++ e :: R) a := by
  obtain ⟨i, x, root, out, Q, T, n, αs, θ₀, τs, vs, ηs, ζ, φ, k, hk, P, N, f', ρ, τ_N, hcur, hget,
    -, hrK, hwK, -, -, -, hwP, -, -, -, -, -, -, -, -, rfl⟩ := h
  have hwAll : Write root (Q ++ .field k :: P) (.virtualMutLoan ρ ρ N τ_N []) out :=
    Write.append hrK (.fieldAdt rfl (List.getElem?_eq_getElem hk) rfl rfl hwP) hwK
  refine ⟨i, x, out, Q ++ .field k :: P, hcur, ?_, fun e R a E =>
    Value.landedAt_below_vml_m71D hwAll.readback⟩
  rw [Env.bindings_update Ω i out hget]
  simp [List.getElem?_set_self (List.getElem?_eq_some_iff.mp hget).1]

/-- **The fold-pass form of WRAP-V-F lowers `openMbCount`** (the wrapped node holds a counted
    mutable borrow, which stops counting at the virtual loan; the computation of
    `fold_pass_wrapV`, without `sim_inv`). -/
theorem Env.FoldWrapVStep.openMbCount_lt_m71D {Δ : TyVarCtx} {Γ : BC.LftCtx} {Ω Ω' : Env}
    (h : Env.FoldWrapVStep D Δ Γ Ω Ω') : Ω'.openMbCount < Ω.openMbCount := by
  obtain ⟨i, x, root, out, Q, T, n, αs, θ₀, τs, vs, ηs, ζ, φ, k, hk, P, N, f', ρ, τ_N, -, hget,
    hQ, hrK, hwK, -, hP, hrN, hwP, -, -, -, -, -, -, -, ⟨R, ℓ, α₀, α, τ_p_0, τ_p, w, hR, hbR,
    hvR⟩, rfl⟩ := h
  have hPf := Value.LoanSpineAlong.foldedSpine P hP
  have hbQ : PathElem.bot ∉ Q := hQ.var_bot_not_mem.2
  have hbP : PathElem.bot ∉ P := hPf.var_bot_not_mem.2
  have h1 := hwK.openMbCount_add hrK hbQ (Value.FoldedSpineAlong.noVml hQ)
  have h2 := hwP.openMbCount_add hrN hbP (Value.FoldedSpineAlong.noVml hPf)
  have h3 := Values.openMbCount_set (x := f') (List.getElem?_eq_getElem hk)
  have h4 := hR.openMbCount_le hbR hvR
  simp only [Value.openMbCount] at h1 h2 h4
  exact Env.openMbCount_update_lt hget (by omega)

/-! ## The step classes, the coverage and the pass with WRAP-V-F -/

/-- **The REAL step classes, with WRAP-V-F₀** (round m71D): the classes of round m68D, and the
    virtual-loan wrap of a node of a current-frame folded field typed through
    Subtype-MutableLoan-RightForget at a live lifetime (`Env.FoldWrapVStep₀`). -/
inductive Env.RealStepClass_m71D (D : BC.DeclCtx) (Δ : TyVarCtx) (Γ : BC.LftCtx) :
    Env → Env → Prop
  | old {Ω Ω' : Env} : Env.RealStepClass_m68D D Δ Γ Ω Ω' → Env.RealStepClass_m71D D Δ Γ Ω Ω'
  | wrapV {Ω Ω' : Env} : Env.FoldWrapVStep₀ D Δ Γ Ω Ω' → Env.RealStepClass_m71D D Δ Γ Ω Ω'

/-- A chain of round m68D's steps is a chain of round m71D's. -/
theorem Env.RealStepClass_m68D.transGen_m71D {Δ : TyVarCtx} {Γ : BC.LftCtx} {Ω Ω' : Env}
    (h : Relation.TransGen (Env.RealStepClass_m68D D Δ Γ) Ω Ω') :
    Relation.TransGen (Env.RealStepClass_m71D D Δ Γ) Ω Ω' := by
  induction h with
  | single hs => exact .single (.old hs)
  | tail _ hs ih => exact .tail ih (.old hs)

/-- **What each REAL step class owes the pass** (round m71D; the preservation part). For the
    classes of round m68D this is `Env.RealStepKeeps_m68D` (open except `dr`). For `wrapV`:
    the `Reorg`, the relation and the part of the EC `sim_inv` in `Env.RealState_m68D` are
    **proved** (`Env.FoldWrapVStepM.realStep_m71D`); the other conjuncts are TRUE-argued, and
    proved for today's `sim_inv` when the wrapped node holds a counted mutable borrow
    (`fold_pass_wrapV`, through `Env.RetargetFacts.simInvariantKept`, whose proof reads the
    landing conjuncts only through its `hllf` argument). -/
def Env.RealStepKeeps_m71D (D : BC.DeclCtx) (Δ : TyVarCtx) (Γ : BC.LftCtx) : Prop :=
  ∀ Ω Ω', Env.SimInvariantEC_m68D D Δ Γ [] Ω → Env.RealStepClass_m71D D Δ Γ Ω Ω' →
    Reorg D Δ Γ Ω Γ Ω' ∧ Env.SimInvariantEC_m68D D Δ Γ [] Ω' ∧ Env.RealRel_m68D Ω Ω'

/-- The preservation obligation of round m71D contains round m68D's. -/
theorem Env.RealStepKeeps_m71D.toM68D {Δ : TyVarCtx} {Γ : BC.LftCtx}
    (h : Env.RealStepKeeps_m71D D Δ Γ) : Env.RealStepKeeps_m68D D Δ Γ :=
  fun Ω Ω' hI hs => h Ω Ω' hI (.old hs)

/-- A composite REAL step keeps what a single one keeps. -/
theorem Env.RealStepKeeps_m71D.transGen {Δ : TyVarCtx} {Γ : BC.LftCtx}
    (hkeep : Env.RealStepKeeps_m71D D Δ Γ) {Ω Ω' : Env}
    (h : Relation.TransGen (Env.RealStepClass_m71D D Δ Γ) Ω Ω')
    (hI : Env.SimInvariantEC_m68D D Δ Γ [] Ω) :
    Reorg D Δ Γ Ω Γ Ω' ∧ Env.SimInvariantEC_m68D D Δ Γ [] Ω' ∧ Env.RealRel_m68D Ω Ω' := by
  induction h with
  | single hs => exact hkeep _ _ hI hs
  | tail _ hs ih =>
      obtain ⟨hr₁, hI₁, hrel₁⟩ := ih
      obtain ⟨hr₂, hI₂, hrel₂⟩ := hkeep _ _ hI₁ hs
      exact ⟨hr₁.trans hr₂, hI₂, hrel₁.trans hrel₂⟩

/-- **The coverage obligation of REAL's hidden phase, with WRAP-V-F₀** (round m71D): every EC
    state related to the start that misses the hidden half has a composite step of
    `Env.RealStepClass_m71D` ending lower in the well-founded relation `lt`.
    Verdict: **UNKNOWN** (no counterexample known: crate RFX, which refuted round m70D's form, is
    realized by one WRAP-V-F₀ step, `Tests/WD71RFXLLScratch.lean`). -/
def Env.RealCover_m71D (D : BC.DeclCtx) (Δ : TyVarCtx) (Γ : BC.LftCtx)
    (lt : Env → Env → Prop) (Ω₀ : Env) : Prop :=
  ∀ Ω, Env.SimInvariantEC_m68D D Δ Γ [] Ω → Env.RealRel_m68D Ω₀ Ω →
    ¬ Env.HiddenRealized_m65D D Ω →
    ∃ Ω', Relation.TransGen (Env.RealStepClass_m71D D Δ Γ) Ω Ω' ∧ lt Ω' Ω

/-- Round m70D's coverage is an instance. -/
theorem Env.RealCover_m70D.toM71D {Δ : TyVarCtx} {Γ : BC.LftCtx} {lt : Env → Env → Prop}
    {Ω₀ : Env} (h : Env.RealCover_m70D D Δ Γ lt Ω₀) : Env.RealCover_m71D D Δ Γ lt Ω₀ := by
  intro Ω hI hrel hn
  obtain ⟨Ω', hst, hlt⟩ := h Ω hI hrel hn
  exact ⟨Ω', Env.RealStepClass_m68D.transGen_m71D hst, hlt⟩

/-- **The hidden phase of the full REAL from the coverage with WRAP-V-F₀** (proved). -/
theorem Env.hiddenPhase_of_cover_m71D {Δ : TyVarCtx} {Γ : BC.LftCtx} {Ω₀ : Env}
    (lt : Env → Env → Prop) (hlt : WellFounded lt)
    (hcov : Env.RealCover_m71D D Δ Γ lt Ω₀) (hkeep : Env.RealStepKeeps_m71D D Δ Γ)
    (h₀ : Env.SimInvariantEC_m68D D Δ Γ [] Ω₀) :
    ∃ Ω', Reorg D Δ Γ Ω₀ Γ Ω' ∧ Env.SimInvariantEC_m68D D Δ Γ [] Ω' ∧
      Env.RealRel_m68D Ω₀ Ω' ∧ Env.HiddenRealized_m65D D Ω' := by
  obtain ⟨Ω', hr, ⟨hs, hrel⟩, hh⟩ := reorgPassWf_m70D (Δ := Δ) (Γ := Γ)
    (Env.HiddenRealized_m65D D)
    (fun Ω => Env.SimInvariantEC_m68D D Δ Γ [] Ω ∧ Env.RealRel_m68D Ω₀ Ω) lt hlt
    (fun Ω hI hn => by
      obtain ⟨Ω', hst, hl⟩ := hcov Ω hI.1 hI.2 hn
      obtain ⟨hr, hs', hrel'⟩ := hkeep.transGen hst hI.1
      exact ⟨Ω', hr, ⟨hs', hI.2.trans hrel'⟩, hl⟩)
    Ω₀ ⟨h₀, Env.RealRel_m68D.refl Ω₀⟩
  exact ⟨Ω', hr, hs, hrel, hh⟩

/-! ## The rows with WRAP-V-F -/

/-- Proof-only (round m71D): **the realization rows at the current-frame binding `i`, with
    WRAP-V-F**. Round m70D's rows (`Env.DropRow_m70D`), and
    * `wrapv`: a WRAP-V-F step whose wrapped node holds a counted mutable borrow
      (`Env.FoldWrapVStep`; producers `Env.FoldWrapVStep.of_rightForget`,
      `Env.FoldWrapVStep.of_selfTyped`): it lowers `openMbCount`;
    * `wrapv₀`: a WRAP-V-F₀ step with the measure lowered (a wrapped node holding no counted
      mutable borrow: `openMbCount` is kept, so the second component must go down).
    These replace the RightForget row S-d of round m69D, whose premise `hfn` is false (crate
    RFX). -/
def Env.DropRow_m71D (D : BC.DeclCtx) (Δ : TyVarCtx) (Γ : BC.LftCtx) (μ₂ : Env → Nat) (Ω : Env)
    (i : Nat) : Prop :=
  Env.DropRow_m70D D Δ Γ μ₂ Ω i ∨
  (∃ Ω', Env.FoldWrapVStep D Δ Γ Ω Ω') ∨
  (∃ Ω', Env.FoldWrapVStep₀ D Δ Γ Ω Ω' ∧ Env.realLt_m70D μ₂ Ω' Ω)

/-- **Every row gives a composite REAL step lowering the measure** (proved). -/
theorem Env.DropRow_m71D.step {Δ : TyVarCtx} {Γ : BC.LftCtx} {μ₂ : Env → Nat} {Ω : Env}
    {i : Nat} (hs : Env.RealState_m68D D Δ Γ Ω) (hcur : i < Ω.curFrame.bindings.length)
    (h : Env.DropRow_m71D D Δ Γ μ₂ Ω i) :
    ∃ Ω', Relation.TransGen (Env.RealStepClass_m71D D Δ Γ) Ω Ω' ∧ Env.realLt_m70D μ₂ Ω' Ω := by
  rcases h with h | ⟨Ω', hst⟩ | ⟨Ω', hst, hlt⟩
  · obtain ⟨Ω', hst, hlt⟩ := h.step hs hcur
    exact ⟨Ω', Env.RealStepClass_m68D.transGen_m71D hst, hlt⟩
  · exact ⟨Ω', .single (.wrapV hst.to₀), .inl hst.openMbCount_lt_m71D⟩
  · exact ⟨Ω', .single (.wrapV hst), hlt⟩

/-- **WRAP-V-F exists, at a fold reached structurally, with no residue** (round m71D: the proof of
    `Env.FoldWrapVStepM.of_killTyped` at a structural `Q`; since round m144A, which deleted the
    step's scope conjunct, `of_killTyped` itself is residue-free and this lemma is its instance).
    Crate RFX is an instance (the fold is the binding's root). -/
theorem Env.FoldWrapVStepM.of_killTyped_struct_m71D {Mb : Value → Prop} {Δ : TyVarCtx}
    {Γ : BC.LftCtx}
    {Ω : Env} (hwf : Env.WellFormedAndLive D Δ Γ Ω) (hhw : Env.HiddenWf Γ Ω) {i : Nat}
    {x : String} {root : Value} {Q : PathElems} {T : String} {n : Nat}
    {αs : List (Option Lifetime)} {θ₀ : BC.Ty} {τs : List BC.Ty} {vs : List Value}
    {ηs : List Lifetime} {φ : Bool} {k : Nat} {P : PathElems} {N : Value} {ρ : Lifetime}
    {τ_N : BC.Ty}
    (hcur : i < Ω.curFrame.bindings.length) (hget : Ω.bindings[i]? = some (.named x, root))
    (hQs : root.StructAlong Q)
    (hrK : Read root Q (.adt T n false (some (αs, θ₀)) τs vs ηs none φ)) (hk : k < vs.length)
    (hP : vs[k].StructAlong P) (hrN : Read vs[k] P N)
    (hρ : BC.LftLive (Env.hctx Γ Ω) ρ)
    (hτ : ∀ T_d, D.HasTypeDecl T T_d →
      ∀ (hk' : k < (T_d.fieldTypesExists n αs τs (ηs.map some)).length),
        BC.Ty.StructAt (T_d.fieldTypesExists n αs τs (ηs.map some))[k] (PathElems.toBCS P)
          (.mutLoan (BC.LftVar.ofOpt (some ρ)) τ_N))
    (hfN : BC.Forgettable D Δ.toBC (Env.hctx Γ Ω)
      (BC.Ty.alphaS (Env.hctx Γ Ω) (Value.alphaAt (Env.hctx Γ Ω) ∅ root Q) vs[k].toBC
        (PathElems.toBCS P)) true N.toBC)
    (hkf : BC.SubtypeTF D Δ.toBC (Env.hctx Γ Ω) (BC.Ty.alphaS (Env.hctx Γ Ω)
        (Value.alphaAt (Env.hctx Γ Ω) ∅ root Q) vs[k].toBC (PathElems.toBCS P))
      N.toBC (.mutLoan (BC.LftVar.ofOpt (some ρ)) τ_N) →
      BC.Subtype D Δ.toBC ((Env.hctx Γ Ω).killOpt (some ρ)) (BC.Ty.alphaS (Env.hctx Γ Ω)
        (Value.alphaAt (Env.hctx Γ Ω) ∅ root Q) vs[k].toBC (PathElems.toBCS P)) N.toBC τ_N)
    (hmb : Mb N) :
    (∃ out, Env.FoldWrapVStepM Mb D Δ Γ Ω (Ω.update i out)) ∨
      ∃ out, Env.FoldDeadRightStep D Δ Γ Ω (Ω.update i out) := by
  have hQ : root.FoldedSpineAlong Q := hQs.foldedSpine
  have hD : D.WellFormed := hwf.declsWf
  have hmem : (BC.Binder.named x, root) ∈ Ω.bindings := List.mem_of_getElem? hget
  have hl : Ω.lookup i = some root := by simp [Env.lookup, hget]
  set Γh := Env.hctx Γ Ω
  set ΑK := Value.alphaAt Γh ∅ root Q
  have hwfK := Value.WellFormed.read_at_spine hrK (hwf.bindingsWf _ hmem) hQ
  have hwfK₀ := hwfK
  obtain ⟨T_d, hT, -, -, hτs, -, -, -, hlen, -, hty, hvs, hτwf⟩ := hwfK₀
  simp only [Bool.false_eq_true, if_false, Option.map_some, Option.getD_some] at hlen hty
  have hk' : k < (T_d.fieldTypesExists n αs τs (ηs.map some)).length := hlen ▸ hk
  have hwfk := Values.WellFormed.get hvs k hk
  have hfwf : vs[k].toBC.WellFormed D Δ.toBC := (hwfk.weak hD).toBCWF
  have hsubBC : BC.Subtype D Δ.toBC Γh ΑK vs[k].toBC
      (T_d.fieldTypesExists n αs τs (ηs.map some))[k] := hty trivial k hk hk'
  have hτk := hτ T_d hT hk'
  have hσP := Read.structAt_toBC hrN hP
  have hτkwf : (T_d.fieldTypesExists n αs τs (ηs.map some))[k].WellFormed D Δ.toBC :=
    BC.TypeDecl.fieldTypesExists_wellFormed_of_args hD hT hτs.symm hτwf k hk'
  have hτNwf : τ_N.WellFormed D Δ.toBC :=
    (BC.Ty.WellFormed.mutLoan_iff.mp (hτk.wellFormed hτkwf)).1
  rcases BC.SubtypeTF.structPath_inv hσP hfwf (hsubBC.toTransFree hD hfwf) with
    ⟨τu, hstu, hleaf, hrepc⟩ | ⟨Q₁, e, Q₂, τ₂, hQe, hst₁, hn⟩ | hdr
  rotate_left
  · rw [hQe] at hτk
    exact absurd (hτk.prefix_structHead hst₁) hn
  · exact .inr (Env.FoldDeadRightStep.of_deadRightAlong hwf hhw hcur hget hQ hrK hk hP hT hk' hdr)
  cases hstu.det hτk
  -- the killed typing, at `N`'s LLBCα index
  have hkillBC : BC.Subtype D Δ.toBC (Γh.killOpt (some ρ))
      (BC.Ty.alphaS Γh ΑK vs[k].toBC (PathElems.toBCS P)) N.toBC τ_N := hkf hleaf
  have hret := Value.alphaS_retarget (Γ := Γh) (Α' := ΑK) (f := vs[k]) P hwfk hP
    (fun β hβ => .inr ⟨β, hβ, .reflOld rfl⟩)
  have hkill : BC.Subtype D Δ.toBC (Γh.killOpt (some ρ)) (Value.alphaAt Γh ΑK vs[k] P) N.toBC τ_N :=
    hkillBC.retarget_alpha fun b hb => (hret b hb).elim
      (fun hd => .inl ((BC.Ctx.Le.kill_self _ _).lftDead hd))
      (fun ⟨g, hg, hbg⟩ => .inr ⟨g, hg, (BC.Ctx.Le.kill_self _ _).lftLe hbg⟩)
  -- the node's forgettability and well-formedness
  have hKspine : (Value.adt T n false (some (αs, θ₀)) τs vs ηs none φ).FoldedSpineAlong
      (.field k :: P) :=
    ⟨vs[k], List.getElem?_eq_getElem hk, Value.StructAlong.foldedSpine P hP⟩
  have hnwf := Value.WellFormed.read_at_spine
    (Read.cons_iff.mpr ⟨vs[k], by simp [Value.childAt, hk], hrN⟩) hwfK hKspine
  simp only [Value.alphaAt, List.getElem?_eq_getElem hk] at hnwf
  have hrAll : Read root (Q ++ .field k :: P) N :=
    hrK.append (.fieldAdt rfl (List.getElem?_eq_getElem hk) rfl hrN)
  have hEN : EnvRead Ω ⟨i, Q ++ .field k :: P⟩ N := .base hl hrAll
  have halN : N.AllValidLifetimes Γh :=
    (hwf.allLive_read_hctx (EnvRead.base (π := ⟨i, []⟩) hl (.base rfl rfl))).read hrAll
  have hHLN : N.HiddenLive Γh := fun η hη =>
    (Env.hctx_live_mem_iff Γ Ω η).mpr (.inr (hEN.hidden_subset η hη))
  have hbot : PathElem.bot ∉ Q ++ .field k :: P := by
    simp only [List.mem_append, List.mem_cons, reduceCtorEq, false_or, not_or]
    exact ⟨hQ.var_bot_not_mem.2, (Value.StructAlong.foldedSpine P hP).var_bot_not_mem.2⟩
  have hancN : N.AnchorsDead Γh := Read.anchorsDead_of_binding hhw hmem hrAll hbot
  have hforg := Forgettable.of_toBC hD hnwf halN rfl hfN.change_alpha_inside hHLN hancN
  -- the stored type's validity
  have halK : (Value.adt T n false (some (αs, θ₀)) τs vs ηs none φ).AllValidLifetimes Γh :=
    (hwf.allLive_read_hctx (EnvRead.base (π := ⟨i, []⟩) hl (.base rfl rfl))).read hrK
  obtain ⟨hαs, hτsv, -, -, -⟩ := halK
  have hηs : ∀ γ ∈ ηs.map some, BC.LftLiveOpt Γh γ := by
    intro γ hγ
    obtain ⟨η, hη, rfl⟩ := List.mem_map.mp hγ
    exact (Env.hctx_live_mem_iff _ Ω η).mpr
      (.inr ((EnvRead.base (π := ⟨i, Q⟩) hl hrK).hidden_subset η (by simp [Value.hidden, hη])))
  have hτf := BC.TypeDecl.fieldTypesExists_allLive hαs hτsv n (fun γ hγ => (hηs γ hγ).valid)
    (List.getElem_mem hk')
  have hτNal : τ_N.ValidLifetimes Γh :=
    (BC.Ty.ValidLifetimes_mutLoan.mp (hτk.allValid_wvs hτf)).2
  -- the write and the new field's re-check
  obtain ⟨f', hwP⟩ := read_write_exists hrN (.virtualMutLoan ρ ρ N τ_N [])
  obtain ⟨out, hwK⟩ := read_write_exists hrK
    (.adt T n false (some (αs, θ₀)) τs (vs.set k f') ηs none φ)
  have hrep := Write.toBC_replaceAt_struct P hP hrN hwP
  have hre : ∀ T_d', D.HasTypeDecl T T_d' →
      ∀ (hk'' : k < (T_d'.fieldTypesExists n αs τs (ηs.map some)).length),
        BC.Subtype D Δ.toBC (Γh.killOpt none) ΑK f'.toBC
          (T_d'.fieldTypesExists n αs τs (ηs.map some))[k] := by
    intro T_d' hT' hk''
    cases hT.unique hT'
    have hleaf' : BC.SubtypeTF D Δ.toBC Γh (BC.Ty.alphaS Γh ΑK vs[k].toBC (PathElems.toBCS P))
        (Value.virtualMutLoan ρ ρ N τ_N []).toBC (.mutLoan (BC.LftVar.ofOpt (some ρ)) τ_N) :=
      .refl (by simp [Value.toBC, latestFuture])
    exact (hrepc _ _ hrep hleaf').toSubtype
  exact .inl ⟨out, i, x, root, out, Q, T, n, αs, θ₀, τs, vs, ηs, none, φ, k, hk, P, N, f', ρ, τ_N,
    hcur, hget, hQ, hrK, hwK, hwfK, Value.StructAlong.loanSpine P hP, hrN, hwP, hnwf, hρ, hkill,
    hforg, hτNwf, hτNal, hre, hmb, rfl⟩

/-- **The RightForget row, without `hfn`** (round m71D; replaces `Env.realRightForget_m69D`, whose
    premise `hfn` is false at crate RFX). A node `N` at a structural path `P` of the field `k` of a
    current-frame folded value, whose field type at `P` is `mut_loan ρ τ_N` with `ρ` live, which is
    BC-forgettable as it is (`hfN`) and typed at `τ_N` in `kill(Γ^Ω, ρ)` (`hkill`) — the two
    premises of Subtype-MutableLoan-RightForget — and which holds a counted mutable borrow, has a
    REAL step lowering `openMbCount`: WRAP-V-F, or DEAD-RIGHT-F at a mutable borrow crossed by `P`
    that the field type relates only by Dead-Right (`Env.FoldWrapVStepM.of_killTyped`). Nothing is
    asked of the node once a leaf below it is rewritten. (It depended on `sorryAx` through the row
    `Env.FoldPassOpen.vmlScope` until round m144A deleted the step's scope conjunct; round m72D's
    `Env.realRightForget_wrapV_m72D` is the EC twin.) -/
theorem Env.realRightForget_wrapV_m71D {Δ : TyVarCtx} {Γ : BC.LftCtx} {Ω : Env}
    (hs : Env.RealState_m68D D Δ Γ Ω) {i : Nat} {x : String} {root : Value} {Q : PathElems}
    {T : String} {n : Nat} {αs : List (Option Lifetime)} {θ₀ : BC.Ty} {τs : List BC.Ty}
    {vs : List Value} {ηs : List Lifetime} {φ : Bool} {k : Nat} {P : PathElems} {N : Value}
    {ρ : Lifetime} {τ_N : BC.Ty}
    (hcur : i < Ω.curFrame.bindings.length) (hget : Ω.bindings[i]? = some (.named x, root))
    (hQ : root.FoldedSpineAlong Q)
    (hrK : Read root Q (.adt T n false (some (αs, θ₀)) τs vs ηs none φ)) (hk : k < vs.length)
    (hP : vs[k].StructAlong P) (hrN : Read vs[k] P N)
    (hρ : BC.LftLive (Env.hctx Γ Ω) ρ)
    (hτ : ∀ T_d, D.HasTypeDecl T T_d →
      ∀ (hk' : k < (T_d.fieldTypesExists n αs τs (ηs.map some)).length),
        BC.Ty.StructAt (T_d.fieldTypesExists n αs τs (ηs.map some))[k] (PathElems.toBCS P)
          (.mutLoan (BC.LftVar.ofOpt (some ρ)) τ_N))
    (hfN : BC.Forgettable D Δ.toBC (Env.hctx Γ Ω)
      (BC.Ty.alphaS (Env.hctx Γ Ω) (Value.alphaAt (Env.hctx Γ Ω) ∅ root Q) vs[k].toBC
        (PathElems.toBCS P)) true N.toBC)
    (hkill : BC.Subtype D Δ.toBC ((Env.hctx Γ Ω).killOpt (some ρ)) (BC.Ty.alphaS (Env.hctx Γ Ω)
        (Value.alphaAt (Env.hctx Γ Ω) ∅ root Q) vs[k].toBC (PathElems.toBCS P)) N.toBC τ_N)
    (hmb : N.HoldsOpenMb) :
    ∃ Ω', Relation.TransGen (Env.RealStepClass_m71D D Δ Γ) Ω Ω' ∧
      Ω'.openMbCount < Ω.openMbCount := by
  rcases Env.FoldWrapVStepM.of_killTyped (Mb := Value.HoldsOpenMb) hs.1 hs.2.1 hcur hget hQ hrK hk
    hP hrN hρ hτ hfN (fun _ => hkill) hmb with ⟨out, -, h⟩ | ⟨⟨out, h⟩, -⟩
  · have h' : Env.FoldWrapVStep D Δ Γ Ω (Ω.update i out) := h
    exact ⟨_, .single (.wrapV h'.to₀), h'.openMbCount_lt_m71D⟩
  · obtain ⟨-, -, -, hlt⟩ := h.realStep_m68D hs
    exact ⟨_, .single (.old (.dr h)), hlt⟩

/-- **The RightForget row at a fold reached structurally, with no residue** (round m71D): as
    `Env.realRightForget_wrapV_m71D`, through `Env.FoldWrapVStepM.of_killTyped_struct_m71D`. -/
theorem Env.realRightForget_wrapV_struct_m71D {Δ : TyVarCtx} {Γ : BC.LftCtx} {Ω : Env}
    (hs : Env.RealState_m68D D Δ Γ Ω) {i : Nat} {x : String} {root : Value} {Q : PathElems}
    {T : String} {n : Nat} {αs : List (Option Lifetime)} {θ₀ : BC.Ty} {τs : List BC.Ty}
    {vs : List Value} {ηs : List Lifetime} {φ : Bool} {k : Nat} {P : PathElems} {N : Value}
    {ρ : Lifetime} {τ_N : BC.Ty}
    (hcur : i < Ω.curFrame.bindings.length) (hget : Ω.bindings[i]? = some (.named x, root))
    (hQs : root.StructAlong Q)
    (hrK : Read root Q (.adt T n false (some (αs, θ₀)) τs vs ηs none φ)) (hk : k < vs.length)
    (hP : vs[k].StructAlong P) (hrN : Read vs[k] P N)
    (hρ : BC.LftLive (Env.hctx Γ Ω) ρ)
    (hτ : ∀ T_d, D.HasTypeDecl T T_d →
      ∀ (hk' : k < (T_d.fieldTypesExists n αs τs (ηs.map some)).length),
        BC.Ty.StructAt (T_d.fieldTypesExists n αs τs (ηs.map some))[k] (PathElems.toBCS P)
          (.mutLoan (BC.LftVar.ofOpt (some ρ)) τ_N))
    (hfN : BC.Forgettable D Δ.toBC (Env.hctx Γ Ω)
      (BC.Ty.alphaS (Env.hctx Γ Ω) (Value.alphaAt (Env.hctx Γ Ω) ∅ root Q) vs[k].toBC
        (PathElems.toBCS P)) true N.toBC)
    (hkill : BC.Subtype D Δ.toBC ((Env.hctx Γ Ω).killOpt (some ρ)) (BC.Ty.alphaS (Env.hctx Γ Ω)
        (Value.alphaAt (Env.hctx Γ Ω) ∅ root Q) vs[k].toBC (PathElems.toBCS P)) N.toBC τ_N)
    (hmb : N.HoldsOpenMb) :
    ∃ Ω', Relation.TransGen (Env.RealStepClass_m71D D Δ Γ) Ω Ω' ∧
      Ω'.openMbCount < Ω.openMbCount ∧ Reorg D Δ Γ Ω Γ Ω' ∧ Env.RealState_m68D D Δ Γ Ω' ∧
      Env.RealRel_m68D Ω Ω' := by
  rcases Env.FoldWrapVStepM.of_killTyped_struct_m71D (Mb := Value.HoldsOpenMb) hs.1 hs.2.1 hcur
    hget hQs hrK hk hP hrN hρ hτ hfN (fun _ => hkill) hmb with ⟨out, h⟩ | ⟨out, h⟩
  · have h' : Env.FoldWrapVStep D Δ Γ Ω (Ω.update i out) := h
    obtain ⟨hr, hs', hrel⟩ := h.realStep_m71D hs
    exact ⟨_, .single (.wrapV h'.to₀), h'.openMbCount_lt_m71D, hr, hs', hrel⟩
  · obtain ⟨hr, hs', hrel, hlt⟩ := h.realStep_m68D hs
    exact ⟨_, .single (.old (.dr h)), hlt, hr, hs', hrel⟩

/-- **The selection obligation with WRAP-V-F (round m71D; open).** As `Env.DropSelect_m70D`, with
    the rows of `Env.DropRow_m71D`. Verdict: **UNKNOWN** (TRUE-argued per rule of the field typing
    met on the subject's path, `reports/bc3-wD-m71.md`: a congruence continues; Dead-Right,
    ReservedLoan-Activate and the reservation retypings are the rows of round m70D;
    RightForget at a live lifetime is `wrapv` / `wrapv₀`, with RightForget's own premises;
    RightForget at `∅` re-checks by MutableLoan-Right). Not mechanized: the decomposition of the
    field typing along the path. -/
def Env.DropSelect_m71D (D : BC.DeclCtx) (Δ : TyVarCtx) (Γ : BC.LftCtx) (μ₂ : Env → Nat)
    (Ω : Env) : Prop :=
  ∀ (i : Nat) (x : String) (root : Value) (P : PathElems) (a : Lifetime) (u : Value),
    Ω.bindings[i]? = some (.named x, root) → i < Ω.curFrame.bindings.length →
    root.LandSubjectAt P a → a ∈ Ω.hidden → ¬ root.LandedAt D Ω P a → u.LandNode_m62D a →
    root.FoldedSpineAlong P →
    Value.FoldDrop_m70D D Δ (Env.hctx Γ Ω) (Env.hctx Γ Ω) root P u a →
    ∃ j, j < Ω.curFrame.bindings.length ∧ Env.DropRow_m71D D Δ Γ μ₂ Ω j

/-- Round m70D's selection is an instance. -/
theorem Env.DropSelect_m70D.toM71D {Δ : TyVarCtx} {Γ : BC.LftCtx} {μ₂ : Env → Nat} {Ω : Env}
    (h : Env.DropSelect_m70D D Δ Γ μ₂ Ω) : Env.DropSelect_m71D D Δ Γ μ₂ Ω :=
  fun i x root P a u hb hi hl ha hla hun hsp hdrop => by
    obtain ⟨j, hj, hrow⟩ := h i x root P a u hb hi hl ha hla hun hsp hdrop
    exact ⟨j, hj, .inl hrow⟩

/-- **Assembly: the coverage from the selection on fold drops** (proved). -/
theorem Env.realCover_of_dropSelect_m71D {Δ : TyVarCtx} {Γ : BC.LftCtx} {μ₂ : Env → Nat}
    {Ω₀ : Env}
    (hsel : ∀ Ω, Env.SimInvariantEC_m68D D Δ Γ [] Ω → Env.RealRel_m68D Ω₀ Ω →
      ¬ Env.HiddenRealized_m65D D Ω → Env.DropSelect_m71D D Δ Γ μ₂ Ω) :
    Env.RealCover_m71D D Δ Γ (Env.realLt_m70D μ₂) Ω₀ := by
  intro Ω hI hrel hn
  have hs := hI.realState_m68D
  have hex : ∃ (i : Nat) (x : String) (root : Value) (P : PathElems) (a : Lifetime),
      Ω.bindings[i]? = some (.named x, root) ∧ root.LandSubjectAt P a ∧
      i < Ω.curFrame.bindings.length ∧ a ∈ Ω.hidden ∧ ¬ root.LandedAt D Ω P a := by
    by_contra hno
    exact hn fun i x root P a hb hl hi ha => by
      by_contra hla
      exact hno ⟨i, x, root, P, a, hb, hl, hi, ha, hla⟩
  obtain ⟨i, x, root, P, a, hb, hl, hi, ha, hla⟩ := hex
  obtain ⟨hsp, u, hun, hdrop⟩ := Env.unrealized_foldDrop_m70D hs.1.toWellFormed hs.2.1
    hs.2.2.2.2.2.2.2 hb hl ha hla
  obtain ⟨j, hj, hrow⟩ := hsel Ω hI hrel hn i x root P a u hb hi hl ha hla hun hsp hdrop
  exact hrow.step hs hj

/-- **The hidden phase of REAL from the selection with WRAP-V-F** (proved; the open parts are the
    two named obligations `Env.DropSelect_m71D` and `Env.RealStepKeeps_m71D`). -/
theorem Env.hiddenPhase_of_dropSelect_m71D {Δ : TyVarCtx} {Γ : BC.LftCtx} {μ₂ : Env → Nat}
    {Ω₀ : Env}
    (hsel : ∀ Ω, Env.SimInvariantEC_m68D D Δ Γ [] Ω → Env.RealRel_m68D Ω₀ Ω →
      ¬ Env.HiddenRealized_m65D D Ω → Env.DropSelect_m71D D Δ Γ μ₂ Ω)
    (hkeep : Env.RealStepKeeps_m71D D Δ Γ) (h₀ : Env.SimInvariantEC_m68D D Δ Γ [] Ω₀) :
    ∃ Ω', Reorg D Δ Γ Ω₀ Γ Ω' ∧ Env.SimInvariantEC_m68D D Δ Γ [] Ω' ∧
      Env.RealRel_m68D Ω₀ Ω' ∧ Env.HiddenRealized_m65D D Ω' :=
  Env.hiddenPhase_of_cover_m71D (Env.realLt_m70D μ₂) (Env.realLt_m70D.wf μ₂)
    (Env.realCover_of_dropSelect_m71D hsel) hkeep h₀

end BorrowCheck.LLBCA

end
