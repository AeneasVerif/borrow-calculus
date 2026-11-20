module

public import BorrowCheck.LLBCA.Proofs.Typing.RealizedSteps266
public import BorrowCheck.LLBCA.Proofs.Sim.Environment.ActRealizedSteps269

/-!
# Wiring the realized retarget at the binding-level call sites (round m269A, task 2)

`reports/bc3-wA-m269.md`. The realized twins of the retarget entries (`…R_m257I.holds_m266A`,
round m266A) are stated here at the shape of their call sites, without changing any existing
statement and without replacing any existing call:

* `BC.Subtype.retargetValueResFfk_realized_m269A` / `BC.Subtype.retargetValue_realized_m269A`:
  the conclusion of `BC.Subtype.retargetValueResFfk` (the Reorg-Subtype step, `Reorg/Subtype.lean`;
  the return's output, `Call/Return/Output.lean`) and of `BC.Subtype.retargetValue`, with the
  realized target;
* `Env.ActRealized0_m257I.retargetBinding_m269A`: at a binding of a realized environment, the
  target of the realized twin can be written back, and the new environment is realized — the
  `act_realized` half of every producer that retargets one binding and builds its
  `RetargetedBindings` by `RetargetedBindings.updateNamed`.
-/

@[expose] public section

namespace BorrowCheck.LLBCA
open BorrowCheck
open BorrowCheck.BC (LftCtx)

variable {D : BC.DeclCtx}

/-- **The realized twin of `BC.Subtype.retargetValueResFfk`** (`retargetValueResFfkR_m257I`, proved
    in round m266A): the same target facts, and the target is `act_realized` when the source is. -/
theorem BC.Subtype.retargetValueResFfk_realized_m269A {Δ : TyVarCtx} {Γ : LftCtx}
    {Α : BC.LftSet} {allowDead : Bool} {τ τ' : BC.Ty} (hsub : BC.Subtype D Δ.toBC Γ Α τ τ')
    {Ω : Env} {Λ : Finset LoanId} {v : Value} (hto : v.toBC = τ)
    (hal : Value.AllValidLifetimes Γ v) (hwt : Value.WellFormed D Δ Γ Α v allowDead)
    (hmb : v.MutBorrowLinked D Δ Γ Ω) (hsb : v.SharedBorrowLinked D Δ Γ Ω) (hΛ : v.loanSet ⊆ Λ)
    (hal' : BC.Ty.ValidLifetimes Γ τ') (hD : D.WellFormed) (hHL : v.HiddenLive Γ)
    (hAD : v.AnchorsDead Γ) (hact : v.ActRealized0_m257I) :
    ∃ target : Value,
      Subtype D Δ Γ Α Λ v target ∧ target.toBC = τ' ∧ Value.AllValidLifetimes Γ target ∧
      Value.WellFormed D Δ Γ Α target allowDead ∧ target.MutLoanLinked D Δ Γ ∧
      target.MutBorrowLinked D Δ Γ Ω ∧ target.SharedBorrowLinked D Δ Γ Ω ∧
      v.ResKept target ∧ v.ACKept target ∧ v.FoldFieldsKept target ∧
      target.ActRealized0_m257I :=
  retargetValueResFfkR_m257I.holds_m266A hsub hto hal hwt hmb hsb hΛ hal' hD hHL hAD hact

/-- **The realized twin of `BC.Subtype.retargetValue`** (`Value.Retargets` on the same witness). -/
theorem BC.Subtype.retargetValue_realized_m269A {Δ : TyVarCtx} {Γ : LftCtx}
    {Α : BC.LftSet} {allowDead : Bool} {τ τ' : BC.Ty} (hsub : BC.Subtype D Δ.toBC Γ Α τ τ')
    {Ω : Env} {Λ : Finset LoanId} {v : Value} (hto : v.toBC = τ)
    (hal : Value.AllValidLifetimes Γ v) (hwt : Value.WellFormed D Δ Γ Α v allowDead)
    (hmb : v.MutBorrowLinked D Δ Γ Ω) (hsb : v.SharedBorrowLinked D Δ Γ Ω) (hΛ : v.loanSet ⊆ Λ)
    (hal' : BC.Ty.ValidLifetimes Γ τ') (hD : D.WellFormed) (hHL : v.HiddenLive Γ)
    (hAD : v.AnchorsDead Γ) (hact : v.ActRealized0_m257I) :
    ∃ target : Value, (Subtype D Δ Γ Α Λ v target ∧ target.toBC = τ' ∧
      Value.AllValidLifetimes Γ target ∧ Value.WellFormed D Δ Γ Α target allowDead ∧
      target.MutLoanLinked D Δ Γ ∧ target.MutBorrowLinked D Δ Γ Ω ∧
      target.SharedBorrowLinked D Δ Γ Ω) ∧ target.ActRealized0_m257I :=
  retargetValueR_m257I.holds_m266A.retargets hsub hto hal hwt hmb hsb hΛ hal' hD hHL hAD hact

/-- **The realized retarget of one binding, written back** (the `act_realized` half of a
    single-binding retarget producer): from a realized environment, the binding `i` (value `v`)
    retargeted by the realized twin of `BC.Subtype.retargetValueResFfk` gives a target with all
    the facts `RetargetedBindings.updateNamed` reads, and the updated environment is realized. -/
theorem Env.ActRealized0_m257I.retargetBinding_m269A {Δ : TyVarCtx} {Γ : LftCtx}
    {Α : BC.LftSet} {allowDead : Bool} {τ' : BC.Ty} {Ω : Env} {i : Nat} {b : BC.Binder}
    {v : Value} (hR : Env.ActRealized0_m257I Ω) (hget : Ω.bindings[i]? = some (b, v))
    (hsub : BC.Subtype D Δ.toBC Γ Α v.toBC τ') {Λ : Finset LoanId}
    (hal : Value.AllValidLifetimes Γ v) (hwt : Value.WellFormed D Δ Γ Α v allowDead)
    (hmb : v.MutBorrowLinked D Δ Γ Ω) (hsb : v.SharedBorrowLinked D Δ Γ Ω) (hΛ : v.loanSet ⊆ Λ)
    (hal' : BC.Ty.ValidLifetimes Γ τ') (hD : D.WellFormed) (hHL : v.HiddenLive Γ)
    (hAD : v.AnchorsDead Γ) :
    ∃ target : Value,
      (Subtype D Δ Γ Α Λ v target ∧ target.toBC = τ' ∧ Value.AllValidLifetimes Γ target ∧
        Value.WellFormed D Δ Γ Α target allowDead ∧ target.MutLoanLinked D Δ Γ ∧
        target.MutBorrowLinked D Δ Γ Ω ∧ target.SharedBorrowLinked D Δ Γ Ω ∧
        v.ResKept target ∧ v.ACKept target ∧ v.FoldFieldsKept target) ∧
      Env.ActRealized0_m257I (Ω.update i target) := by
  obtain ⟨t, h₁, h₂, h₃, h₄, h₅, h₆, h₇, h₈, h₉, h₁₀, h₁₁⟩ :=
    BC.Subtype.retargetValueResFfk_realized_m269A hsub rfl hal hwt hmb hsb hΛ hal' hD hHL hAD
      (hR b v (List.mem_of_getElem? hget))
  exact ⟨t, ⟨h₁, h₂, h₃, h₄, h₅, h₆, h₇, h₈, h₉, h₁₀⟩, hR.update_m269A h₁₁⟩

end BorrowCheck.LLBCA

end
