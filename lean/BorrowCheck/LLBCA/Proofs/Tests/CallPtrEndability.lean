module

public import BorrowCheck.BC.Proofs.TransFree
public import BorrowCheck.LLBCA.Proofs.Sim.Reorg.EndLifetimes.Core.Endable

@[expose] public section

/-! Counterexample material for blocker 23 (function-pointer proof report, Round 6).

`Eval-CallPtr-Body-Return` (`doc/Proofs/llbca.typ`) ends its run with a
reorganization `(Γ₀, Ω'₆) ⟹ (Γ, Ω'')` that must remove the fresh lifetime `γ`
introduced before the call. The only reorganization that removes a live
lifetime is `Reorg-EndLifetimes`, which requires the *whole* environment to be
endable. Environment endability is not preserved by `Reorg-Subtype`: the dead
mutable borrow `mut_borrow ∅ (&β u32) (&β u32)` is endable, it widens by
`Subtype-MutBorrow` to `mut_borrow ∅ (&β u32) (&∅ u32)`, and the latter is not
endable in any context in which `β` is live. In an environment containing it
(with `β` frozen, so that it can never be ended), no lifetime can be ended any
more, so `Eval-CallPtr-Body-Return` cannot return to `Γ` whenever the call needs
a fresh `γ`. -/

namespace BorrowCheck.Tests.CallPtrEndability

open BorrowCheck.BC

variable (D : DeclCtx) (Δ : TyVarCtx) (Γ : LftCtx) (β : Lifetime)

/-- `&β u32`. -/
abbrev promised (β : Lifetime) : Value := .shrBorrow (some β) (.lit .u32)

/-- `&∅ u32`. -/
abbrev widened : Value := .shrBorrow none (.lit .u32)

/-- The dead mutable borrow before the widening is endable in every context. -/
example : (Value.mutBorrow none (promised β) (promised β)).Endable D Δ Γ := by
  simp only [Value.Endable]
  exact ⟨fun _ => .refl rfl, trivial⟩

/-- `Reorg-Subtype` may widen its current type: `&β u32 ≤ &∅ u32` because
    `Γ ⊢ ∅ ≤ β`. -/
example :
    Subtype D Δ Γ ∅ (.mutBorrow none (promised β) (promised β))
      (.mutBorrow none (promised β) widened) :=
  .mutBorrow rfl rfl (.refl rfl) (.refl rfl)
    (.shrBorrow rfl rfl (.deadLe .empty) (.refl rfl))

/-- The widened value is not endable while `β` is live: endability of the dead
    borrow requires `Γ ⊢ &∅ u32 ≤ &β u32`, i.e. `Γ ⊢ β ≤ ∅`, which forces `β`
    to be dead. -/
theorem widened_not_endable (hD : D.WellFormed) (hβ : LftLive Γ β) :
    ¬ (Value.mutBorrow none (promised β) widened).Endable D Δ Γ := by
  intro h
  simp only [Value.Endable] at h
  have hsub := h.1 .empty
  have hw : widened.WellFormed D Δ := by
    simp only [widened, Value.WellFormed.shrBorrow_iff, Value.WellFormed.lit_iff]
  have htf := Subtype.toTransFree hD hw hsub
  have hlive_dead : LftLe Γ (some β) none → False := by
    intro hle
    cases LftDead.leDead .empty hle with
    | mem hn => exact hn hβ
  cases htf with
  | refl he => cases he
  | shrBorrow h₀ h₁ hle _ =>
      cases h₀
      cases h₁
      exact hlive_dead hle
  | literalValue h₀ | symbolicElim h₀ | symbolicSubtype h₀ | ifThenElse h₀
  | symbolicLeft h₀ | mutBorrow h₀ | mutLoan h₀ | shrLoan h₀ | resLoan h₀
  | resBorrow h₀ | resLoanLeft h₀ | resBorrowLeft h₀ | shrLoanSubsumed h₀
  | box h₀ | tuple h₀ | mutLoanDeadLeft h₀ | shrLoanDeadLeft h₀ | adt h₀
  | cons h₀ | consAdt h₀ | adtStruct h₀ | adtStructAdt h₀ | fnPtr h₀ =>
      cases h₀
  | resLoanRight h₁ | resBorrowRight h₁ =>
      cases h₁
  | bot _ h₁ | mutLoanRight _ h₁
  | mutLoanSame _ h₁ | shrLoanRight _ h₁ =>
      cases h₁

/-- Consequently no seed set whose killing keeps `β` live can be ended in an
    environment containing the widened borrow (`Reorg-EndLifetimes` requires
    `Endable(Γ.killSet Alpha, Ω)` for the whole environment). -/
theorem no_end_with_widened (hD : D.WellFormed) {Ω : Env} {Alpha : Finset Lifetime}
    (hβ : LftLive (Γ.killSet Alpha) β) {x : String}
    (hx : (x, Value.mutBorrow none (promised β) widened) ∈ Ω.bindings) :
    ¬ Endable D Δ (Γ.killSet Alpha) Ω := by
  intro h
  exact widened_not_endable D Δ (Γ.killSet Alpha) β hD hβ (h (x, _) hx)

/-- The same holds for LLBCα's `Reorg-EndLifetimes` (`DirectReorg.endLifetimes`,
    premise `Endable D Δ (Γ.killSet Alpha) Ω`): a well-formed named binding of the
    current frame whose BC projection is the widened borrow blocks every ending
    that keeps `β` live, since LLBCα endability implies BC endability of the
    projection (`Value.Endable.toBC`). -/
theorem no_llbca_end_with_widened (hD : D.WellFormed) {Ω : LLBCA.Env}
    {Alpha : Finset Lifetime} (hβ : LftLive (Γ.killSet Alpha) β)
    {x : String} {v : LLBCA.Value} {Δ' : LLBCA.TyVarCtx} {Γwf : LftCtx} {Α : LftSet}
    {allowDead : Bool}
    (hx : (.named x, v) ∈ Ω.curFrame.bindings)
    (hwf : v.WellFormed D Δ' Γwf Α allowDead)
    (hto : v.toBC = .mutBorrow none (promised β) widened) :
    ¬ LLBCA.Endable D Δ' (Γ.killSet Alpha) Ω := by
  intro h
  have hbc := LLBCA.Value.Endable.toBC hwf (h hx)
  rw [hto] at hbc
  exact widened_not_endable D Δ'.toBC (Γ.killSet Alpha) β hD hβ hbc

end BorrowCheck.Tests.CallPtrEndability

end
