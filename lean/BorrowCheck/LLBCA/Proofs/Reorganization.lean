module

public import BorrowCheck.LLBCA.Reorganization
public import BorrowCheck.LLBCA.Proofs.ToBC

@[expose] public section

namespace BorrowCheck.LLBCA

open BorrowCheck.BC (LftCtx LftLive LftDead)

namespace ReorgEnd

theorem refl {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx} {Alpha : Finset Lifetime} {Ω : Env} :
    ReorgEnd D Δ Γ Alpha Ω Ω :=
  Relation.ReflTransGen.refl

theorem trans {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx} {Alpha : Finset Lifetime}
    {Ω Ω₁ Ω' : Env}
    (h₀ : ReorgEnd D Δ Γ Alpha Ω Ω₁)
    (h₁ : ReorgEnd D Δ Γ Alpha Ω₁ Ω') :
    ReorgEnd D Δ Γ Alpha Ω Ω' :=
  Relation.ReflTransGen.trans h₀ h₁

theorem single {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx} {Alpha : Finset Lifetime}
    {Ω Ω' : Env}
    (h : DirectReorgEnd D Δ Γ Alpha Ω Ω') :
    ReorgEnd D Δ Γ Alpha Ω Ω' :=
  Relation.ReflTransGen.single h

end ReorgEnd

namespace Reorg

theorem refl {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx} {Ω : Env} : Reorg D Δ Γ Ω Γ Ω :=
  Relation.ReflTransGen.refl

theorem trans {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ Γ₁ Γ' : LftCtx} {Ω Ω₁ Ω' : Env}
    (h₀ : Reorg D Δ Γ Ω Γ₁ Ω₁) (h₁ : Reorg D Δ Γ₁ Ω₁ Γ' Ω') :
    Reorg D Δ Γ Ω Γ' Ω' :=
  Relation.ReflTransGen.trans h₀ h₁

theorem single {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ Γ' : LftCtx} {Ω Ω' : Env}
    (h : DirectReorg D Δ Γ Ω Γ' Ω') : Reorg D Δ Γ Ω Γ' Ω' :=
  Relation.ReflTransGen.single h

end Reorg

/-- Ending a lifetime group preserves convertibility to BC: the rules keep the
    constructor index and the `cons` flag of every ADT sub-value. -/
theorem Value.EndLifetimes.consIndexed {D : BC.DeclCtx} {Alpha : Finset Lifetime} :
    ∀ {v v' : Value}, v.EndLifetimes D Alpha v' → v.ConsIndexed → v'.ConsIndexed := by
  intro v v' hend
  induction hend with
  | lit hs ho => intro _; subst_vars; trivial
  | var hs ho _ _ => intro _; subst_vars; trivial
  | tuple hs ho hlen _ ih =>
      intro h
      subst_vars
      refine Values.ConsIndexed.of_get _ (fun i hi => ?_)
      exact ih i (by omega) (Values.ConsIndexed.get h i (by omega))
  | mutLoan hs ho _ _ _ => intro _; subst_vars; trivial
  | mutBorrow hs ho _ _ ih => intro h; subst_vars; exact ih h
  | deadMutBorrowNone hs ho _ _ => intro _; subst_vars; trivial
  | deadMutBorrowSome hs ho _ _ _ _ => intro _; subst_vars; trivial
  | cyclicMutLoan hs ho _ _ _ => intro _; subst_vars; trivial
  | cyclicMutBorrow hs ho _ _ _ _ => intro _; subst_vars; trivial
  | virtualMutLoan hs ho _ _ _ _ _ => intro _; subst_vars; trivial
  | fakeMutLoan hs ho _ ih => intro h; subst_vars; exact ih h
  | shrLoan hs ho _ ih => intro h; subst_vars; exact ih h
  | shrBorrow hs ho _ _ => intro _; subst_vars; trivial
  | deadShrBorrowNone hs ho _ => intro _; subst_vars; trivial
  | deadShrBorrowSome hs ho _ _ _ => intro _; subst_vars; trivial
  | box hs ho _ ih => intro h; subst_vars; exact ih h
  | adt hs ho hlenτ _ hlenυ _ ih =>
      intro h
      subst_vars
      intro hc
      obtain ⟨hn, hυ⟩ := h hc
      refine ⟨hn, Values.ConsIndexed.of_get _ (fun k hk => ?_)⟩
      exact ih k (by omega) (Values.ConsIndexed.get hυ k (by omega))
  | botNone hs ho _ => intro _; subst_vars; trivial
  | botSome hs ho _ _ _ => intro _; subst_vars; trivial

end BorrowCheck.LLBCA

end
