module

public import BorrowCheck.LLBCA.Proofs.Sim.Reorg.EndLifetimes.Preservation.PreserveSimple

@[expose] public section

namespace BorrowCheck.LLBCA

/-- Proof-only bookkeeping for a real cleanup construction: retain the
source WF, the approved under-variable parity of each operational step, and the
Reorg-EndLifetimes invariant at its source (for the caller framing). -/
def ReorgEnd.Checked (D : BC.DeclCtx) (Δ : TyVarCtx) (Γ : LftCtx)
    (Ω Ω' : Env) : Prop :=
  Relation.ReflTransGen
    (fun source target => Env.WellFormed D Δ Γ source true ∧
      source.CyclicResPairsUnderVar ∧
      DirectReorgEnd D Δ Γ source target ∧
      ∃ (Γ₀ : LftCtx) (Alpha : Finset Lifetime) (Ω_r : BC.Env),
        Γ = Γ₀.killSet Alpha ∧ Env.ReorgInvariant D Δ Γ₀ Alpha Ω_r source) Ω Ω'

theorem ReorgEnd.Checked.toReorgEnd {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx}
    {Ω Ω' : Env} (h : ReorgEnd.Checked D Δ Γ Ω Ω') :
    ReorgEnd D Δ Γ Ω Ω' := by
  induction h with
  | refl => exact .refl
  | tail hprefix hlast ih => exact ih.tail hlast.2.2.1

theorem ReorgEnd.Checked.single {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx}
    {Alpha : Finset Lifetime} {Ω Ω' : Env} {Ω_r : BC.Env}
    (hinv : Env.ReorgInvariant D Δ Γ Alpha Ω_r Ω)
    (h : DirectReorgEnd D Δ (Γ.killSet Alpha) Ω Ω') :
    ReorgEnd.Checked D Δ (Γ.killSet Alpha) Ω Ω' :=
  Relation.ReflTransGen.single
    ⟨hinv.wellFormed, hinv.cyclicResPairsUnderVar, h, Γ, Alpha, Ω_r, rfl, hinv⟩

theorem ReorgEnd.Checked.trans {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx}
    {Ω Ω₁ Ω₂ : Env} (h : ReorgEnd.Checked D Δ Γ Ω Ω₁)
    (h' : ReorgEnd.Checked D Δ Γ Ω₁ Ω₂) :
    ReorgEnd.Checked D Δ Γ Ω Ω₂ :=
  Relation.ReflTransGen.trans h h'

theorem SimpleReorgEnd.checked {D : BC.DeclCtx} {Δ : TyVarCtx}
    {Γ : LftCtx} {Alpha : Finset Lifetime} {Ω Ω' : Env} {Ω_r : BC.Env}
    (h : SimpleReorgEnd (Γ.killSet Alpha) Ω Ω')
    (hi : Env.ReorgInvariant D Δ Γ Alpha Ω_r Ω)
    (hn : Ω.NoHardShrBorrow (Γ.killSet Alpha)) :
    ReorgEnd.Checked D Δ (Γ.killSet Alpha) Ω Ω' := by
  induction h with
  | refl => exact .refl
  | tail hprefix hlast ih =>
      obtain ⟨hi', hn'⟩ := SimpleReorgEnd.preserve hprefix hi hn
      exact ih.tail ⟨hi'.wellFormed, hi'.cyclicResPairsUnderVar, hlast.toDirect, Γ, Alpha, Ω_r,
        rfl, hi'⟩

end BorrowCheck.LLBCA

end
