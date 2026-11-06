module

public import BorrowCheck.LLBCA.Proofs.Sim.Reorg.EndLifetimes.Preservation.PreserveSimple

@[expose] public section

namespace BorrowCheck.LLBCA

/-- Proof-only bookkeeping for a real cleanup construction: retain the
source WF, the approved under-variable parity and the reorganization invariant (for a phase
context `Γ = kill(Γ₀, Α) ∪ {hidden(source), ∅}`) of each operational step. -/
def ReorgEnd.Checked (D : BC.DeclCtx) (Δ : TyVarCtx) (Γ : BC.LftCtx)
    (Ω Ω' : Env) : Prop :=
  Relation.ReflTransGen
    (fun source target => Env.WellFormed D Δ Γ source true ∧
      source.CyclicResPairsUnderVar ∧
      DirectReorgEnd D Δ Γ source target ∧
      ∃ (Γ₀ : BC.LftCtx) (Alpha : Finset Lifetime) (Ω_r : BC.Env),
        Γ = (Γ₀.killSet Alpha).extend source.hidden [] ∧
        Env.ReorgInvariant D Δ Γ₀ Alpha Ω_r source) Ω Ω'

theorem ReorgEnd.Checked.toReorgEnd {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : BC.LftCtx}
    {Ω Ω' : Env} (h : ReorgEnd.Checked D Δ Γ Ω Ω') :
    ReorgEnd D Δ Γ Ω Ω' := by
  induction h with
  | refl => exact .refl
  | tail hprefix hlast ih => exact ih.tail hlast.2.2.1

theorem ReorgEnd.Checked.single {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ₀ : BC.LftCtx}
    {Alpha : Finset Lifetime} {Ω_r : BC.Env} {Ω Ω' : Env}
    (hw : Env.WellFormed D Δ ((Γ₀.killSet Alpha).extend Ω.hidden []) Ω true)
    (hp : Ω.CyclicResPairsUnderVar)
    (h : DirectReorgEnd D Δ ((Γ₀.killSet Alpha).extend Ω.hidden []) Ω Ω')
    (hinv : Env.ReorgInvariant D Δ Γ₀ Alpha Ω_r Ω) :
    ReorgEnd.Checked D Δ ((Γ₀.killSet Alpha).extend Ω.hidden []) Ω Ω' :=
  Relation.ReflTransGen.single ⟨hw, hp, h, Γ₀, Alpha, Ω_r, rfl, hinv⟩

theorem ReorgEnd.Checked.trans {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : BC.LftCtx}
    {Ω Ω₁ Ω₂ : Env} (h : ReorgEnd.Checked D Δ Γ Ω Ω₁)
    (h' : ReorgEnd.Checked D Δ Γ Ω₁ Ω₂) :
    ReorgEnd.Checked D Δ Γ Ω Ω₂ :=
  Relation.ReflTransGen.trans h h'

theorem SimpleReorgEnd.checked {D : BC.DeclCtx} {Δ : TyVarCtx}
    {Γ : BC.LftCtx} {Alpha : Finset Lifetime} {Ω Ω' : Env} {Ω_r : BC.Env}
    (h : SimpleReorgEnd ((Γ.killSet Alpha).extend Ω.hidden []) Ω Ω')
    (hi : Env.ReorgInvariant D Δ Γ Alpha Ω_r Ω)
    (hn : Ω.NoHardShrBorrow ((Γ.killSet Alpha).extend Ω.hidden [])) :
    ReorgEnd.Checked D Δ ((Γ.killSet Alpha).extend Ω.hidden []) Ω Ω' := by
  induction h with
  | refl => exact .refl
  | @tail b c hprefix hlast ih =>
      obtain ⟨hi', -⟩ := SimpleReorgEnd.preserve hprefix hi hn
      have hhid := SimpleReorgEnd.hidden_eq hprefix
      have hwf : Env.WellFormed D Δ ((Γ.killSet Alpha).extend Ω.hidden []) b true := by
        rw [← hhid]
        exact (Env.WellFormed.extend_hidden_iff
          (Env.HiddenWfEnd.not_live_killSet hi'.hiddenWf Alpha)).mpr hi'.wellFormed
      exact ih.tail ⟨hwf, hi'.cyclicResPairsUnderVar, hlast.toDirect, Γ, Alpha, _, by rw [hhid], hi'⟩

end BorrowCheck.LLBCA

end
