import BorrowCheck.LLBCA.Reorganization

namespace BorrowCheck.LLBCA

open BorrowCheck.BC (LftCtx LftLive LftDead)

namespace ReorgEnd

theorem refl {Γ : LftCtx} {Alpha : Finset Lifetime} {Ω : Env} :
    ReorgEnd Γ Alpha Ω Ω :=
  Relation.ReflTransGen.refl

theorem trans {Γ : LftCtx} {Alpha : Finset Lifetime}
    {Ω Ω₁ Ω' : Env}
    (h₀ : ReorgEnd Γ Alpha Ω Ω₁)
    (h₁ : ReorgEnd Γ Alpha Ω₁ Ω') :
    ReorgEnd Γ Alpha Ω Ω' :=
  Relation.ReflTransGen.trans h₀ h₁

theorem single {Γ : LftCtx} {Alpha : Finset Lifetime}
    {Ω Ω' : Env}
    (h : DirectReorgEnd Γ Alpha Ω Ω') :
    ReorgEnd Γ Alpha Ω Ω' :=
  Relation.ReflTransGen.single h

end ReorgEnd

namespace Reorg

theorem refl {Γ : LftCtx} {Ω : Env} : Reorg Γ Ω Γ Ω :=
  Relation.ReflTransGen.refl

theorem trans {Γ Γ₁ Γ' : LftCtx} {Ω Ω₁ Ω' : Env}
    (h₀ : Reorg Γ Ω Γ₁ Ω₁) (h₁ : Reorg Γ₁ Ω₁ Γ' Ω') :
    Reorg Γ Ω Γ' Ω' :=
  Relation.ReflTransGen.trans h₀ h₁

theorem single {Γ Γ' : LftCtx} {Ω Ω' : Env}
    (h : DirectReorg Γ Ω Γ' Ω') : Reorg Γ Ω Γ' Ω' :=
  Relation.ReflTransGen.single h

end Reorg

end BorrowCheck.LLBCA
