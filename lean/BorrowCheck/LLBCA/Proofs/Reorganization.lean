import BorrowCheck.LLBCA.Reorganization

namespace BorrowCheck.LLBCA

open BorrowCheck.BC (LftCtx LftLive LftDead)

namespace ReorgEnd

theorem refl {Δ : TyVarCtx} {Γ : LftCtx} {Alpha : Finset Lifetime} {Ω : Env} :
    ReorgEnd Δ Γ Alpha Ω Ω :=
  Relation.ReflTransGen.refl

theorem trans {Δ : TyVarCtx} {Γ : LftCtx} {Alpha : Finset Lifetime}
    {Ω Ω₁ Ω' : Env}
    (h₀ : ReorgEnd Δ Γ Alpha Ω Ω₁)
    (h₁ : ReorgEnd Δ Γ Alpha Ω₁ Ω') :
    ReorgEnd Δ Γ Alpha Ω Ω' :=
  Relation.ReflTransGen.trans h₀ h₁

theorem single {Δ : TyVarCtx} {Γ : LftCtx} {Alpha : Finset Lifetime}
    {Ω Ω' : Env}
    (h : DirectReorgEnd Δ Γ Alpha Ω Ω') :
    ReorgEnd Δ Γ Alpha Ω Ω' :=
  Relation.ReflTransGen.single h

end ReorgEnd

namespace Reorg

theorem refl {Δ : TyVarCtx} {Γ : LftCtx} {Ω : Env} : Reorg Δ Γ Ω Γ Ω :=
  Relation.ReflTransGen.refl

theorem trans {Δ : TyVarCtx} {Γ Γ₁ Γ' : LftCtx} {Ω Ω₁ Ω' : Env}
    (h₀ : Reorg Δ Γ Ω Γ₁ Ω₁) (h₁ : Reorg Δ Γ₁ Ω₁ Γ' Ω') :
    Reorg Δ Γ Ω Γ' Ω' :=
  Relation.ReflTransGen.trans h₀ h₁

theorem single {Δ : TyVarCtx} {Γ Γ' : LftCtx} {Ω Ω' : Env}
    (h : DirectReorg Δ Γ Ω Γ' Ω') : Reorg Δ Γ Ω Γ' Ω' :=
  Relation.ReflTransGen.single h

end Reorg

end BorrowCheck.LLBCA
