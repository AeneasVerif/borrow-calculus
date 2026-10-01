module

public import BorrowCheck.LLBCA.Proofs.Sim.Core.Contracts

@[expose] public section

namespace BorrowCheck.LLBCA

/-- The actual held operand witness, with an additional proof-local property
of the complete output stack. The public simulation contract is unchanged. -/
def OpSimHeldWith (D : BC.DeclCtx) (Δ : TyVarCtx) (Γ : BC.LftCtx)
    (P : Env → Prop) (held : List Value) (Ω : Env)
    (op : BC.Operand) (τ : BC.Value) (Ω_r' : BC.Env) : Prop :=
  ∃ Ω' v,
    EvalOp D Δ Γ (Env.consAnonList held Ω) op v (Env.consAnonList held Ω') ∧
    Env.SimInvariant D Δ Γ (v :: held) Ω' ∧
    Ω'.toBC = Ω_r' ∧ v.toBC = τ ∧ P (Env.consAnonList (v :: held) Ω')

theorem OpSimHeldWith.sim {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : BC.LftCtx}
    {P : Env → Prop} {held : List Value} {Ω : Env} {op : BC.Operand}
    {τ : BC.Value} {Ω_r' : BC.Env}
    (h : OpSimHeldWith D Δ Γ P held Ω op τ Ω_r') :
    OpSimHeld D Δ Γ held Ω op τ Ω_r' := by
  obtain ⟨Ω', v, he, hi, hb, ht, hp⟩ := h
  exact ⟨Ω', v, he, hi, hb, ht⟩

/-- Proof-local construction choices for every primitive operand rule, including
both opaque and singleton literal results, and preservation under the actual
held-stack packing operations. This is not a maintained state invariant.
No composite operand witness is assumed: the simulation builds those recursively
from the BC derivation. -/
structure OperandRealization (D : BC.DeclCtx) (Δ : TyVarCtx) (Γ : BC.LftCtx)
    (P : Env → Prop) : Prop where
  move : ∀ {held Ω p τ π Ω_r'},
    Env.SimInvariant D Δ Γ held Ω →
    P (Env.consAnonList held Ω) →
    BC.EnvAccess Γ Ω.toBC p .mut τ π →
    τ.isMoveable D Δ.toBC →
    BC.EnvWrite Ω.toBC π (.bot τ) Ω_r' →
    OpSimHeldWith D Δ Γ P held Ω (.move p) τ Ω_r'
  copy : ∀ {held Ω p τ τ' π},
    Env.SimInvariant D Δ Γ held Ω →
    P (Env.consAnonList held Ω) →
    BC.EnvAccess Γ Ω.toBC p .immut τ π →
    BC.Copy Δ.toBC τ τ' →
    OpSimHeldWith D Δ Γ P held Ω (.copy p) τ' Ω.toBC
  lit : ∀ {held Ω lv},
    Env.SimInvariant D Δ Γ held Ω →
    P (Env.consAnonList held Ω) →
    OpSimHeldWith D Δ Γ P held Ω (.lit lv) lv.toType Ω.toBC
  literalValue : ∀ {held Ω lv},
    Env.SimInvariant D Δ Γ held Ω →
    P (Env.consAnonList held Ω) →
    OpSimHeldWith D Δ Γ P held Ω (.lit lv) (.lit (.val lv)) Ω.toBC
  tuple : ∀ {Ω vals}, P (Env.consAnonList vals.reverse Ω) →
    P (Env.consAnon (.tuple vals) Ω)
  cons : ∀ {Ω vals T n αs τargs}, P (Env.consAnonList vals.reverse Ω) →
    P (Env.consAnon (.adt T n true αs τargs vals) Ω)

end BorrowCheck.LLBCA
