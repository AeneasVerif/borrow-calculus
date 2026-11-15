import BorrowCheck.BC.Tactics.WellFormed
import BorrowCheck.BC.Proofs.TransFree

/-! Scratch (never imported, never committed): `reports/evidence-less-reads.md` §2, (F3).
The framing rule alone gives no endable source: a BC view whose lifetimes are all frozen (or
`∅`) need not be endable. The view is `report-wf1.md` Checkpoint 19's
`mutb(∅, shrb(ρ, u32), shrb(∅, u32))`, reachable by Subtype-MutableBorrow + Subtype-SharedBorrow
(Lft-Dead-Le). -/

namespace BorrowCheck.BC.EvLessFrozen

abbrev ρ : Lifetime := ⟨"rho"⟩
abbrev tU32 : Value := .lit (.int IntTy.u32)

abbrev D : DeclCtx := ⟨[], []⟩

theorem wf : D.WellFormed := by
  refine ⟨?_, fun _ h => by simp at h, by decide, by decide⟩
  intro T_d h
  simp at h

/-- `ρ` is live and frozen, nothing else. -/
def Γ : LftCtx where
  live := {ρ}
  frozen := {ρ}
  constraints := ∅
  frozenLive := by simp
  liveValid := by simp

abbrev Δ0 : TyVarCtx := .empty

/-- The frozen-only dead-borrow view. -/
abbrev V : Value := .mutBorrow none (.shrBorrow (some (.free ρ)) tU32) (.shrBorrow none tU32)

theorem V_frozen : V.lifetimes ⊆ Γ.frozen := by
  intro x hx
  simp [V, Value.lifetimes, LftVar.freeLifetimes, LftVar.toFree?] at hx
  simp [Γ, hx]

theorem le_inv0 {Γ : LftCtx} (hC : Γ.constraints = ∅) {x y : Option Lifetime}
    (h : LftLe Γ x y) : x = y ∨ LftDead Γ x := by
  induction h with
  | refl he => exact Or.inl he
  | assum hc => rw [hC] at hc; simp at hc
  | deadLe hd => exact Or.inr hd
  | trans _ _ ih₁ ih₂ =>
      rcases ih₁ with rfl | hd
      · exact ih₂
      · exact Or.inr hd

theorem not_le : ¬ LftLe Γ (some ρ) none := by
  intro h
  rcases le_inv0 (Γ := Γ) rfl h with h | h
  · simp at h
  · cases h with | mem hn => exact hn (by simp [Γ])

/-- The give-back `shrb(∅, u32) ≤ shrb(ρ, u32)` of the dead-borrow clause fails. -/
theorem not_sub : ¬ Subtype D Δ0 Γ ∅ (.shrBorrow none tU32) (.shrBorrow (some (.free ρ)) tU32) := by
  intro h
  have htf := h.toTransFree wf (by bc_solve)
  cases htf
  all_goals first
    | (simp at *; done)
    | skip
  rename_i α β τ τ' hge _ h0 h1
  have hα := congrArg (fun v => match v with | .shrBorrow l _ => LftVar.toFree? l | _ => none) h0
  have hβ := congrArg (fun v => match v with | .shrBorrow l _ => LftVar.toFree? l | _ => none) h1
  simp only [LftVar.toFree?_bind_free] at hα hβ
  simp [LftVar.toFree?] at hα
  subst hα; subst hβ
  exact not_le hge

/-- **(F3)** The frozen-only view is not endable (dead-borrow clause), in the frozen context
    itself, hence in no context with the same dead lifetimes and fewer constraints. -/
theorem not_endable : ¬ Value.Endable D Δ0 Γ V := by
  intro h
  cases h with
  | mutBorrow heq hsub _ =>
      simp only [Value.mutBorrow.injEq] at heq
      obtain ⟨h1, h2, h3⟩ := heq
      subst h2; subst h3
      rename_i α _
      cases α with
      | none => exact not_sub (hsub .empty)
      | some a => simp at h1
  | lit heq => simp at heq
  | var heq => simp at heq
  | tuple heq => simp at heq
  | shrBorrow heq => simp at heq
  | mutLoan heq => simp at heq
  | shrLoan heq => simp at heq
  | resBorrow heq => simp at heq
  | resLoan heq => simp at heq
  | box heq => simp at heq
  | bot heq => simp at heq
  | fnPtr heq => simp at heq
  | adtPending heq => simp at heq
  | adt heq => simp at heq
  | cons heq => simp at heq
  | symbolic heq => simp at heq
  | ifThenElse heq => simp at heq

end BorrowCheck.BC.EvLessFrozen

#print axioms BorrowCheck.BC.EvLessFrozen.not_endable
