import BorrowCheck.LLBCA.Proofs.ReorganizationEnding
import BorrowCheck.LLBCA.Proofs.PartialSubtyping
import BorrowCheck.LLBCA.Proofs.Sim.Operand.Held

namespace BorrowCheck.LLBCA

open BorrowCheck.BC

theorem Env.WellFormed.partialMutBorrowLinked_of_envRead
    {Γ : LftCtx} {Ω : Env} {π : BC.Path} {v : Value}
    (hwf : Env.WellFormed Γ Ω)
    (hread : EnvRead Ω π v) :
    v.PartialMutBorrowLinked Γ Ω := by
  intro Q ℓ β τ_p v_c hr
  obtain ⟨π_l, α_s, α, τ_s, τ_f, τ_c,
    hloan, hto, hdisj, hrel⟩ :=
    hwf.mbToMl (hread.append hr)
  exact ⟨π_l, α_s, α, τ_s, τ_f, hloan,
    hrel.2.2.2.2.1⟩

theorem HasType.toPartialSubtypeVT
    {Γ : LftCtx} {Ω : Env} {v : Value} {τ : BC.Value}
    (hlinked : v.PartialMutBorrowLinked Γ Ω)
    (h : HasType Γ Ω v τ) :
    PartialSubtypeVT Γ Ω v τ :=
  .typed (ToBC.total v) h.toBCPartial hlinked

theorem PartialHasType.toPartialSubtypeVT
    {Γ : LftCtx} {Ω : Env} {v : Value} {τ : BC.Value}
    (h : PartialHasType Γ Ω v τ) :
    PartialSubtypeVT Γ Ω v τ :=
  .typed (ToBC.total v) h.1 h.2

theorem Forgettable.toPartial
    {Γ : LftCtx} {Ω : Env} {track : Option Lifetime} {v : Value}
    (h : Forgettable Γ Ω track v) :
    PartialForgettable Γ Ω track v := by
  induction hd : v.depth using Nat.strong_induction_on
      generalizing v track with
  | h n ih =>
      cases h with
      | lit hv => exact .lit hv
      | pair hv h₀ h₁ =>
          subst hv
          exact .pair rfl
            (ih _ (by simp [Value.depth] at hd ⊢; omega)
              h₀ rfl)
            (ih _ (by simp [Value.depth] at hd ⊢; omega)
              h₁ rfl)
      | mutLoan hv hforget => exact .mutLoan hv hforget
      | mutBorrow hv hloan hpartial hinner =>
          subst hv
          exact .mutBorrow rfl hloan hpartial.toPartialSubtypeVT
            (ih _ (by simp [Value.depth] at hd ⊢; omega)
              hinner rfl)
      | virtualMutLoan hv hforget hinner =>
          exact .virtualMutLoan hv hforget
      | shrLoan hv hto hforget hinner =>
          subst hv
          rw [← hto.toBC_eq] at hforget
          exact .shrLoan rfl hforget
            (ih _ (by simp [Value.depth] at hd ⊢; omega)
              hinner rfl)
      | shrBorrow hv => exact .shrBorrow hv
      | box hv hinner =>
          subst hv
          exact .box rfl
            (ih _ (by simp [Value.depth] at hd ⊢; omega)
              hinner rfl)
      | botNone hv => exact .botNone hv
      | botSome hv hinner =>
          subst hv
          exact .botSome rfl
            (ih _ (by simp [Value.depth] at hd ⊢; omega)
              hinner rfl)

def Env.VirtualBottomPartiallyForgettable
    (Γ : LftCtx) (Ω : Env) : Prop :=
  ∀ {π : BC.Path} {v : Value} {τ : BC.Value},
    EnvRead Ω π (.bot (some v) τ) →
    PartialForgettable Γ Ω none v

def Env.PartialAnonDroppable
    (Γ : LftCtx) (held : List Value) (Ω : Env) : Prop :=
  ∀ {b : TypedBinder} {v : Value},
    (b, v) ∈ Ω.bindings →
    b.binder = .anon →
    PartialForgettable Γ (Env.consAnonList held Ω) none v

def Env.PartialSimInvariant
    (Γ : LftCtx) (Ω : Env) : Prop :=
  Env.SimInvariant Γ [] Ω ∧
  Env.VirtualBottomPartiallyForgettable Γ Ω ∧
  Env.PartialAnonDroppable Γ [] Ω

theorem Env.SimInvariant.toPartial
    {Γ : LftCtx} {Ω : Env}
    (hinv : Env.SimInvariant Γ [] Ω) :
    Env.PartialSimInvariant Γ Ω := by
  let hwf := hinv.1.1
  let hanon : Env.AnonDroppable Γ Ω := hinv.1.2.2.2
  refine ⟨hinv, ?_, ?_⟩
  · intro π v τ hread
    exact (hwf.virtualBottomForgettable hread).toPartial
  · intro b v hmem hb
    exact (hanon hmem hb).toPartial

end BorrowCheck.LLBCA
