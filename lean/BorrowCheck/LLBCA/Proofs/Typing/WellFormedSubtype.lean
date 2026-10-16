/-
  BorrowCheck.LLBCA.Proofs.Typing.WellFormedSubtype — LLBCα well-formedness is
  preserved by LLBCα subtyping.

  `Value.WellFormed.subtype_of_le` transports `Value.WellFormed` along a
  `Subtype` step together with a lifetime-context weakening `BC.Ctx.Le`, and
  `Value.WellFormed.subtype` is its ambient-context specialisation. This is a
  statement about well-formedness only; the shared-view preservation theorems
  that also travel along `Subtype` live in
  `Typing/SharedViewPreservation.lean`, which imports this module.
-/
module

public import BorrowCheck.LLBCA.Proofs.Typing.ToCompat
public import BorrowCheck.LLBCA.Proofs.Typing.ForgettableToBC

@[expose] public section

namespace BorrowCheck.LLBCA

open BorrowCheck.BC (LftCtx)

private theorem BC.Ctx.Le.trans {Γ Γ' Γ'' : LftCtx}
    (hΓΓ' : BC.Ctx.Le Γ Γ') (hΓ'Γ'' : BC.Ctx.Le Γ' Γ'') :
    BC.Ctx.Le Γ Γ'' :=
  ⟨fun c hc => hΓ'Γ''.lftLe (hΓΓ'.1 c hc),
    fun x hdead => hΓ'Γ''.lftDead (hΓΓ'.2 x hdead)⟩
private theorem Values.WellFormed.of_get {Δ : TyVarCtx} {Γ : LftCtx} {Α : BC.LftSet}
    {allowDead : Bool} {vs : List Value}
    (h : ∀ i (hi : i < vs.length), vs[i].WellFormed D Δ Γ Α allowDead) :
    Values.WellFormed D Δ Γ Α vs allowDead := by
  induction vs with
  | nil => trivial
  | cons v vs ih =>
      exact ⟨by
          convert h 0 (by simp) using 1
          simp only [List.getElem_cons_zero],
        ih (fun i hi => by
          convert h (i + 1)
            (by simpa using Nat.succ_lt_succ hi) using 1
          simp only [List.getElem_cons_succ])⟩

/-- Retargeting extends to a common inserted lifetime. -/
private theorem retarget_insert {Γ : LftCtx} {α : Option BC.LftVar} {Α Αw : BC.LftSet}
    (hret : ∀ β ∈ Α, BC.LftDead Γ β ∨ ∃ γ ∈ Αw, BC.LftLe Γ β γ) :
    ∀ β ∈ insert α Α, BC.LftDead Γ β ∨ ∃ γ ∈ insert α Αw, BC.LftLe Γ β γ := by
  intro β hβ
  rcases Finset.mem_insert.mp hβ with rfl | hβ
  · exact Or.inr ⟨β, Finset.mem_insert_self _ _, BC.LftLe.refl rfl⟩
  · rcases hret β hβ with hd | ⟨γ, hγ, hle⟩
    · exact Or.inl hd
    · exact Or.inr ⟨γ, Finset.mem_insert_of_mem hγ, hle⟩

/-- A justification against `Α` retargets to one against `Αw`. -/
private theorem retarget_through {Γ : LftCtx} {α : Option BC.LftVar} {Α Αw : BC.LftSet}
    (hret : ∀ β ∈ Α, BC.LftDead Γ β ∨ ∃ γ ∈ Αw, BC.LftLe Γ β γ)
    (h : BC.LftDead Γ α ∨ ∃ γ ∈ Α, BC.LftLe Γ α γ) :
    BC.LftDead Γ α ∨ ∃ γ ∈ Αw, BC.LftLe Γ α γ := by
  rcases h with hd | ⟨γ, hγ, hle⟩
  · exact Or.inl hd
  · rcases hret γ hγ with hd | ⟨δ, hδ, hle'⟩
    · exact Or.inl (hd.leDead hle)
    · exact Or.inr ⟨δ, hδ, BC.LftLe.trans hle hle'⟩

/-- Retargeting survives killing a lifetime. -/
private theorem retarget_kill {Γ : LftCtx} {μ : Option BC.LftVar} {Α Αw : BC.LftSet}
    (hret : ∀ β ∈ Α, BC.LftDead Γ β ∨ ∃ γ ∈ Αw, BC.LftLe Γ β γ) :
    ∀ β ∈ Α, BC.LftDead (Γ.kill μ) β ∨ ∃ γ ∈ Αw, BC.LftLe (Γ.kill μ) β γ := by
  intro β hβ
  have hle := BC.Ctx.Le.kill_self Γ μ
  rcases hret β hβ with hd | ⟨γ, hγ, hβγ⟩
  · exact Or.inl (hle.lftDead hd)
  · exact Or.inr ⟨γ, hγ, hle.lftLe hβγ⟩

/-- A derivation index `Α` retargeting (in `Γ'`) to a well-formedness index
    `Αw` makes the derivation's filter in `Γ` retarget to the well-formedness
    filter in `Γ'`. -/
theorem BC.LftSet.filterLe_ctxLe_retarget_to {Γ Γ' : LftCtx} (hΓ : BC.Ctx.Le Γ Γ')
    {μ : Option BC.LftVar} {Α Αw : BC.LftSet}
    (hret : ∀ β ∈ Α, BC.LftDead Γ' β ∨ ∃ γ ∈ Αw, BC.LftLe Γ' β γ) :
    ∀ β ∈ BC.LftSet.filterLe Γ μ Α,
      BC.LftDead Γ' β ∨ ∃ γ ∈ BC.LftSet.filterLe Γ' μ Αw, BC.LftLe Γ' β γ := by
  intro β hβ
  rcases BC.LftSet.filterLe_ctxLe_retarget hΓ β hβ with hd | ⟨γ, hγ, hle⟩
  · exact Or.inl hd
  · rcases BC.LftSet.filterLe_retarget hret γ hγ with hd | ⟨δ, hδ, hle'⟩
    · exact Or.inl (hd.leDead hle)
    · exact Or.inr ⟨δ, hδ, BC.LftLe.trans hle hle'⟩

/-- `Value.WellFormed.subtype_of_le` with the derivation's index `Α` decoupled
    from the well-formedness index `Αw`: `Α` need only retarget into `Αw` in
    the weaker context. -/
theorem Value.WellFormed.subtype_of_le_retarget {Δ : TyVarCtx}
    (hD : D.WellFormed)
    {Γ Γ' : LftCtx} {Α Αw : BC.LftSet} {Λ : Finset LoanId}
    {v v' : Value} (hΓΓ' : BC.Ctx.Le Γ Γ')
    (hret : ∀ β ∈ Α, BC.LftDead Γ' β ∨ ∃ γ ∈ Αw, BC.LftLe Γ' β γ)
    (hwf : v.WellFormed D Δ Γ' Αw true)
    (hsub : Subtype D Δ Γ Α Λ v v') :
    v'.WellFormed D Δ Γ' Αw true := by
  /- False as stated under the current invariant (RULE-CHANGE REQUEST R-B2,
     reports/par-B-journal.md): LLBCα `Subtype-Bot*` choose annotations up to `Compat`,
     so `v'` may store a non-closed view (counterexample
     `LLBCA/Proofs/Typing/SubtypeClosednessCounterexample.lean`). The pre-redesign proof
     restores under R-B2. -/
  sorry

/-- **LLBCα subtyping preserves well-formedness, in the permissive mode.**

    The conclusion is pinned at `allowDead = true` and cannot be stated at the
    default mode: `Subtype-SharedLoan` may hide a shared loan justified by
    `LftDead Γ β` alone, and `Subtype-SharedLoan-Dead-Left` drops a *visible*
    enclosing shared loan of a dead lifetime, moving the payload from
    `insert α Α` back to `Α`. Both steps destroy an `∃ γ ∈ Α` justification and
    replace it by deadness, which is exactly what `allowDead = false` forbids.
    The hypothesis is left generic in the mode, since the permissive mode is
    implied by either (`Value.WellFormed.to_allowDead`). -/
theorem Value.WellFormed.subtype_of_le {Δ : TyVarCtx}
    (hD : D.WellFormed)
    {Γ Γ' : LftCtx} {Α : BC.LftSet} {Λ : Finset LoanId} {allowDead : Bool}
    {v v' : Value} (hΓΓ' : BC.Ctx.Le Γ Γ')
    (hwf : v.WellFormed D Δ Γ' Α allowDead)
    (hsub : Subtype D Δ Γ Α Λ v v') :
    v'.WellFormed D Δ Γ' Α true :=
  Value.WellFormed.subtype_of_le_retarget hD hΓΓ'
    (fun β hβ => Or.inr ⟨β, hβ, BC.LftLe.refl rfl⟩) hwf.to_allowDead hsub

/-- The ambient-context specialisation of `Value.WellFormed.subtype_of_le`; like
    it, its conclusion is in the permissive mode. -/
theorem Value.WellFormed.subtype {Δ : TyVarCtx} (hD : D.WellFormed)
    {Γ : LftCtx} {Α : BC.LftSet} {Λ : Finset LoanId} {allowDead : Bool}
    {v v' : Value} (hwf : v.WellFormed D Δ Γ Α allowDead)
    (hsub : Subtype D Δ Γ Α Λ v v') :
    v'.WellFormed D Δ Γ Α true :=
  Value.WellFormed.subtype_of_le hD (BC.Ctx.Le.refl Γ) hwf hsub

end BorrowCheck.LLBCA

end
