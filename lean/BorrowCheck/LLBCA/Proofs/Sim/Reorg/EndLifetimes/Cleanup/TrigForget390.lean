module

public import BorrowCheck.LLBCA.Proofs.Sim.Reorg.EndLifetimes.Cleanup.PostWalk

/-!
# DP-CH and FORG-INV: the outside and inside premises of a trigger's Dead-Right leaf (round m396B)

Port (round m396B, R-DP of `reports/bc3-wI-m390.md` cp. 4–5) of the kernel-checked scratch lemmas of
investigator m390I (`w4/…/Tests/M390IGateScratch.lean`).

* **DP-CH** (`Env.trigKillView_m396B`, `Env.trigForgettable_m396B`): at a walk trigger
  `MB(ℓ, α₀, some a, τ_p_0, τ_p, w)` (not visible, `α₀` hidden unprotected, off the folds hiding its
  chain), premise (i) of LLBCα Forgettable-MutableBorrow at the VIEW `a`
  (`w : τ_p` in `(Γ^Ω).killOpt (some a)`) holds: from the pre-wrap FKS when `a = α₀` and from the
  stored F‴ₕ (`Env.FksViewHidUnprot_m112D`) when `a ≠ α₀`. So the trigger is LLBCα-forgettable
  outside as soon as its content is forgettable inside.
* **FORG-INV** (`BC.Forgettable.structAt_m396B`, `BC.Forgettable.adtField_m396B`,
  `BC.Forgettable.inv_m396B`): BC forgettability passes to every structural subterm and from a
  forgettable ADT type to its instantiated field types; composed with the trigger's congruence
  (BC Forgettable-Subtype, the inside index inert) it gives the inside premise (ii).

Proof-side; no rule, invariant or definition of the simulation is changed.
-/

@[expose] public section

namespace BorrowCheck.LLBCA

variable {D : BC.DeclCtx}

/-- **DP-CH: premise (i) of LLBCα Forgettable-MutableBorrow at a trigger's VIEW** — from the
    pre-wrap FKS (`a = α₀`) and F‴ₕ (`Env.FksViewHidUnprot_m112D`, `a ≠ α₀`). Port of m390I's
    `killView_m390I`. -/
theorem Env.trigKillView_m396B {Δ : TyVarCtx} {Γ : BC.LftCtx} {Ω : Env} {π : Path} {ℓ : LoanId}
    {α₀ a : Lifetime} {τ_p_0 τ_p : BC.Ty} {w : Value}
    (hfks : Env.FrozenKillStepsPreWrap D Δ Γ Ω) (hfv : Env.FksViewHidUnprot_m112D D Δ Γ Ω)
    (hr : EnvRead Ω π (.mutBorrow ℓ α₀ (some a) τ_p_0 τ_p w)) (hnv : ¬ Ω.VisiblePath π)
    (hα : α₀ ∈ Ω.hidden.toFinset \ Env.prot Γ Ω) (hch : ¬ Ω.InsideFoldedHidingChain π α₀) :
    HasType D Δ ((Env.hctx Γ Ω).killOpt (some a)) ∅ w τ_p := by
  by_cases ha : a = α₀
  · subst ha
    exact (hfks π ℓ a (some a) τ_p_0 τ_p w ⟨hr, hnv, .inl hα, hch⟩).2 (by simp)
  · exact hfv π ℓ α₀ a τ_p_0 τ_p w hr hnv ha
      (.inl ⟨(Finset.mem_sdiff.mp hα).1, (Finset.mem_sdiff.mp hα).2, hch⟩)

/-- **A trigger is LLBCα-forgettable outside once its content is forgettable inside** (DP-CH
    closed; what remains of DP-FG is the inside premise, FORG-INV). Port of m390I's
    `forgettable_trig_m390I`. -/
theorem Env.trigForgettable_m396B {Δ : TyVarCtx} {Γ : BC.LftCtx} {Ω : Env} {π : Path}
    {ℓ : LoanId} {α₀ a : Lifetime} {τ_p_0 τ_p : BC.Ty} {w : Value} {Α : BC.LftSet}
    (hfks : Env.FrozenKillStepsPreWrap D Δ Γ Ω) (hfv : Env.FksViewHidUnprot_m112D D Δ Γ Ω)
    (hr : EnvRead Ω π (.mutBorrow ℓ α₀ (some a) τ_p_0 τ_p w)) (hnv : ¬ Ω.VisiblePath π)
    (hα : α₀ ∈ Ω.hidden.toFinset \ Env.prot Γ Ω) (hch : ¬ Ω.InsideFoldedHidingChain π α₀)
    (hin : Forgettable D Δ (Env.hctx Γ Ω) (BC.LftSet.filterLe (Env.hctx Γ Ω) (some a) Α) true w) :
    Forgettable D Δ (Env.hctx Γ Ω) Α false (.mutBorrow ℓ α₀ (some a) τ_p_0 τ_p w) :=
  .mutBorrow rfl (Env.trigKillView_m396B hfks hfv hr hnv hα hch) hin

/-- **FORG-INV, path half**: forgettability of a type gives forgettability (at some index and
    flag) of every structural subterm (boxes, tuples, constructor fields, mutable-borrow
    currents), through `BC.Forgettable.forgetHead`. Port of m390I's `forg_structAt`. -/
theorem BC.Forgettable.structAt_m396B {Δ : BC.TyVarCtx} {Γ : BC.LftCtx} (hD : D.WellFormed) :
    ∀ {σ : BC.Ty} {Q : BC.PathElems} {u : BC.Ty}, BC.Ty.StructAt σ Q u →
      ∀ {Α : BC.LftSet} {inside : Bool}, σ.WellFormed D Δ → BC.Forgettable D Δ Γ Α inside σ →
        ∃ (Α' : BC.LftSet) (inside' : Bool), BC.Forgettable D Δ Γ Α' inside' u := by
  intro σ Q u hst
  induction hst with
  | nil => exact fun {Α inside} _ h => ⟨Α, inside, h⟩
  | @box τ u P _ ih =>
      intro Α inside hw h
      have hf := h.forgetHead hD hw
      simp only [BC.ForgetHead] at hf
      exact ih ((BC.Ty.StructAt.box .nil).wellFormed hw) hf
  | @tuple τs i τ u P hget _ ih =>
      intro Α inside hw h
      have hf := h.forgetHead hD hw
      simp only [BC.ForgetHead] at hf
      exact ih ((BC.Ty.StructAt.tuple hget .nil).wellFormed hw) (hf τ (List.mem_of_getElem? hget))
  | @cons T n τs υs k υ u P hget _ ih =>
      intro Α inside hw h
      have hf := h.forgetHead hD hw
      simp only [BC.ForgetHead] at hf
      exact ih ((BC.Ty.StructAt.cons hget .nil).wellFormed hw) (hf υ (List.mem_of_getElem? hget))
  | @mutBorrow α τ_p τ_c u P _ ih =>
      intro Α inside hw h
      have hf := h.forgetHead hD hw
      simp only [BC.ForgetHead] at hf
      exact ih ((BC.Ty.StructAt.mutBorrow .nil).wellFormed hw) hf.2

/-- **FORG-INV, ADT half**: forgettability of a folded ADT type gives that of each instantiated
    field type (the step from an enclosing forgetting position into a NESTED header). Port of
    m390I's `forg_adtField`. -/
theorem BC.Forgettable.adtField_m396B {Δ : BC.TyVarCtx} {Γ : BC.LftCtx} (hD : D.WellFormed)
    {Α : BC.LftSet} {inside : Bool} {T : String} {αs : List (Option BC.LftVar)}
    {τs : List BC.Ty} (hw : (BC.Ty.adt T αs τs).WellFormed D Δ)
    (h : BC.Forgettable D Δ Γ Α inside (.adt T αs τs)) {T_d : BC.TypeDecl}
    (hT : D.HasTypeDecl T T_d) (n : Nat) (γs : List (Option Lifetime)) {τ : BC.Ty}
    (hτ : τ ∈ T_d.fieldTypesExists n (αs.map BC.LftVar.toFree?) τs γs) :
    BC.Forgettable D Δ Γ Α inside τ := by
  have hf := h.forgetHead hD hw
  simp only [BC.ForgetHead] at hf
  exact hf T_d hT n γs τ hτ

/-- **FORG-INV, composed** (DP-FG's premise (ii) at a trigger once an enclosing typing forgets a
    type `σ` above the trigger's header node `u = &β mut (p | c)`): the trigger's content `τw` (BC
    view), below `c` by the congruence at ANY index `I`, is forgettable inside at `I`. Port of
    m390I's `forgInv_m390I`. -/
theorem BC.Forgettable.inv_m396B {Δ : BC.TyVarCtx} {Γ : BC.LftCtx} (hD : D.WellFormed)
    {Α : BC.LftSet} {inside : Bool} {σ : BC.Ty} {Q : BC.PathElems} {β : Option BC.LftVar}
    {p c τw : BC.Ty} {I : BC.LftSet} (hσ : σ.WellFormed D Δ)
    (hf : BC.Forgettable D Δ Γ Α inside σ) (hst : BC.Ty.StructAt σ Q (.mutBorrow β p c))
    (hs : BC.Subtype D Δ Γ I τw c) : BC.Forgettable D Δ Γ I true τw := by
  obtain ⟨Α', ins, hu⟩ := BC.Forgettable.structAt_m396B hD hst hσ hf
  have hfu := hu.forgetHead hD (hst.wellFormed hσ)
  simp only [BC.ForgetHead] at hfu
  exact .subtype hs hfu.2.change_alpha_inside

end BorrowCheck.LLBCA
