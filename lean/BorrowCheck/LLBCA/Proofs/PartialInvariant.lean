import BorrowCheck.LLBCA.Proofs.ReorganizationEnding
import BorrowCheck.LLBCA.Proofs.PartialSubtyping
import BorrowCheck.LLBCA.Proofs.Sim.Operand.Held

namespace BorrowCheck.LLBCA

open BorrowCheck.BC

theorem Env.WellFormedAndLive.partialMutBorrowLinked_of_envRead
    {Γ : LftCtx} {Ω : Env} {π : BC.Path} {v : Value}
    (hwf : Env.WellFormedAndLive Γ Ω)
    (hread : EnvRead Ω π v) :
    v.PartialMutBorrowLinked Γ Ω := by
  intro Q ℓ β τ_p v_c hr
  obtain ⟨π_l, α_s, α, τ_s, τ_f, τ_c,
    hloan, hto, hdisj, hrel⟩ :=
    hwf.mbToMl (hread.append hr)
  exact ⟨π_l, α_s, α, τ_s, τ_f, hloan,
    hrel.2.2.2.2.1⟩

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
  let hpartial : Env.VirtualBottomPartiallyForgettable Γ Ω :=
    hinv.1.2.2.2.1
  let hanon : Env.AnonDroppable Γ Ω := hinv.1.2.2.2.2
  refine ⟨hinv, ?_, ?_⟩
  · exact hpartial
  · intro b v hmem hb
    exact (hanon hmem hb).toPartial

end BorrowCheck.LLBCA
