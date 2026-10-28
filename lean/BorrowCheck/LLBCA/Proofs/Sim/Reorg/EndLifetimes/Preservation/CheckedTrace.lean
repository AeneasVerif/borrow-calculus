module

public import BorrowCheck.LLBCA.Proofs.Sim.Reorg.EndLifetimes.Preservation.PreserveSimple

@[expose] public section

namespace BorrowCheck.LLBCA

/-- Proof-only bookkeeping for a real cleanup construction: retain the
source WF and the approved under-variable parity of each operational step. -/
def ReorgEnd.Checked (D : BC.DeclCtx) (Δ : TyVarCtx) (Γ : LftCtx)
    (Ω Ω' : Env) : Prop :=
  Relation.ReflTransGen
    (fun source target => Env.WellFormed D Δ Γ source true ∧
      source.CyclicResPairsUnderVar ∧
      DirectReorgEnd D Δ Γ source target) Ω Ω'

theorem ReorgEnd.Checked.toReorgEnd {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx}
    {Ω Ω' : Env} (h : ReorgEnd.Checked D Δ Γ Ω Ω') :
    ReorgEnd D Δ Γ Ω Ω' := by
  induction h with
  | refl => exact .refl
  | tail hprefix hlast ih => exact ih.tail hlast.2.2

theorem ReorgEnd.Checked.single {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx}
    {Ω Ω' : Env} (hw : Env.WellFormed D Δ Γ Ω true)
    (hp : Ω.CyclicResPairsUnderVar)
    (h : DirectReorgEnd D Δ Γ Ω Ω') :
    ReorgEnd.Checked D Δ Γ Ω Ω' :=
  Relation.ReflTransGen.single ⟨hw, hp, h⟩

theorem ReorgEnd.Checked.trans {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx}
    {Ω Ω₁ Ω₂ : Env} (h : ReorgEnd.Checked D Δ Γ Ω Ω₁)
    (h' : ReorgEnd.Checked D Δ Γ Ω₁ Ω₂) :
    ReorgEnd.Checked D Δ Γ Ω Ω₂ :=
  Relation.ReflTransGen.trans h h'

theorem SimpleReorgEnd.checked {D : BC.DeclCtx} {Δ : TyVarCtx}
    {Γ : LftCtx} {Alpha : Finset Lifetime} {Ω Ω' : Env} {Ω_r : BC.Env}
    (h : SimpleReorgEnd (Γ.killSet Alpha) Ω Ω')
    (hi : Env.ReorgInvariant D Δ Γ Alpha Ω_r Ω) (hhid : Alpha ∩ Γ.hidden = ∅)
    (hn : Ω.NoHardShrBorrow (Γ.killSet Alpha)) :
    ReorgEnd.Checked D Δ (Γ.killSet Alpha) Ω Ω' := by
  induction h with
  | refl => exact .refl
  | tail hprefix hlast ih =>
      obtain ⟨hi', hn'⟩ := SimpleReorgEnd.preserve hprefix hi hhid hn
      exact ih.tail ⟨hi'.wellFormed, hi'.cyclicResPairsUnderVar, hlast.toDirect⟩

end BorrowCheck.LLBCA

end
