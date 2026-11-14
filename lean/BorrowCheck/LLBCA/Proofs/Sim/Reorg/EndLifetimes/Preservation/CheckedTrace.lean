module

public import BorrowCheck.LLBCA.Proofs.Sim.Reorg.EndLifetimes.Preservation.PreserveSimple
public import BorrowCheck.LLBCA.Proofs.WfCtxP3

@[expose] public section

namespace BorrowCheck.LLBCA

/-- Proof-only bookkeeping for a real cleanup construction: retain the
source WF, the approved under-variable parity and the reorganization invariant (for a phase
context `Γ = Env.hctx (kill(Γ₀, Α)) source`) of each operational step. -/
def ReorgEnd.Checked (D : BC.DeclCtx) (Δ : TyVarCtx) (Γ : BC.LftCtx)
    (Ω Ω' : Env) : Prop :=
  Relation.ReflTransGen
    (fun source target => Env.WellFormed D Δ Γ source true ∧
      source.CyclicResPairsUnderVar ∧
      DirectReorgEnd D Δ Γ source target ∧
      ∃ (Γ₀ : BC.LftCtx) (Alpha : Finset Lifetime) (Ω_r : BC.Env),
        Γ = Env.hctx (Γ₀.killSet Alpha) source ∧
        Env.ReorgInvariant D Δ Γ₀ Alpha Ω_r source) Ω Ω'

theorem ReorgEnd.Checked.toReorgEnd {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : BC.LftCtx}
    {Ω Ω' : Env} (h : ReorgEnd.Checked D Δ Γ Ω Ω') :
    ReorgEnd D Δ Γ Ω Ω' := by
  induction h with
  | refl => exact .refl
  | tail hprefix hlast ih => exact ih.tail hlast.2.2.1

theorem ReorgEnd.Checked.single {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ₀ : BC.LftCtx}
    {Alpha : Finset Lifetime} {Ω_r : BC.Env} {Ω Ω' : Env}
    (hw : Env.WellFormed D Δ (Env.hctx (Γ₀.killSet Alpha) Ω) Ω true)
    (hp : Ω.CyclicResPairsUnderVar)
    (h : DirectReorgEnd D Δ (Env.hctx (Γ₀.killSet Alpha) Ω) Ω Ω')
    (hinv : Env.ReorgInvariant D Δ Γ₀ Alpha Ω_r Ω) :
    ReorgEnd.Checked D Δ (Env.hctx (Γ₀.killSet Alpha) Ω) Ω Ω' :=
  Relation.ReflTransGen.single ⟨hw, hp, h, Γ₀, Alpha, Ω_r, rfl, hinv⟩

theorem ReorgEnd.Checked.trans {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : BC.LftCtx}
    {Ω Ω₁ Ω₂ : Env} (h : ReorgEnd.Checked D Δ Γ Ω Ω₁)
    (h' : ReorgEnd.Checked D Δ Γ Ω₁ Ω₂) :
    ReorgEnd.Checked D Δ Γ Ω Ω₂ :=
  Relation.ReflTransGen.trans h h'

/-- Proof-only: **one checked step of a run at a fixed phase witness** (round 31,
    `reports/bc3-w1-r30.md` proposal): a `ReorgEnd.Checked` step whose witness is the run's own
    `(Γ₀, Alpha)` — the source is well formed in `Ξ = Env.hctx (kill(Γ₀, Α)) source`, satisfies
    the under-variable parity, steps by `DirectReorgEnd` in `Ξ`, and the reorganization invariant
    at `(Γ₀, Alpha)` holds at it. -/
def ReorgEnd.CheckedAtStep (D : BC.DeclCtx) (Δ : TyVarCtx) (Ξ Γ₀ : BC.LftCtx)
    (Alpha : Finset Lifetime) (source target : Env) : Prop :=
  Env.WellFormed D Δ Ξ source true ∧ source.CyclicResPairsUnderVar ∧
    DirectReorgEnd D Δ Ξ source target ∧ Ξ = Env.hctx (Γ₀.killSet Alpha) source ∧
    ∃ Ω_r : BC.Env, Env.ReorgInvariant D Δ Γ₀ Alpha Ω_r source

/-- Proof-only: **a checked run at a fixed phase witness** `(Γ₀, Alpha)`: `ReorgEnd.Checked`
    with every step's existential witness pinned to the run's own. Every producer of a checked
    trace (the hard run, the simple runs, the dissolution of cyclic pairs) builds one; it forgets to
    `ReorgEnd.Checked` (`ReorgEnd.CheckedAt.toChecked`). -/
def ReorgEnd.CheckedAt (D : BC.DeclCtx) (Δ : TyVarCtx) (Ξ Γ₀ : BC.LftCtx)
    (Alpha : Finset Lifetime) (Ω Ω' : Env) : Prop :=
  Relation.ReflTransGen (ReorgEnd.CheckedAtStep D Δ Ξ Γ₀ Alpha) Ω Ω'

theorem ReorgEnd.CheckedAt.toChecked {D : BC.DeclCtx} {Δ : TyVarCtx} {Ξ Γ₀ : BC.LftCtx}
    {Alpha : Finset Lifetime} {Ω Ω' : Env} (h : ReorgEnd.CheckedAt D Δ Ξ Γ₀ Alpha Ω Ω') :
    ReorgEnd.Checked D Δ Ξ Ω Ω' := by
  induction h with
  | refl => exact .refl
  | tail _ hlast ih =>
      obtain ⟨hw, hp, hs, he, Ω_r, hi⟩ := hlast
      exact ih.tail ⟨hw, hp, hs, Γ₀, Alpha, Ω_r, he, hi⟩

theorem ReorgEnd.CheckedAt.toReorgEnd {D : BC.DeclCtx} {Δ : TyVarCtx} {Ξ Γ₀ : BC.LftCtx}
    {Alpha : Finset Lifetime} {Ω Ω' : Env} (h : ReorgEnd.CheckedAt D Δ Ξ Γ₀ Alpha Ω Ω') :
    ReorgEnd D Δ Ξ Ω Ω' :=
  h.toChecked.toReorgEnd

theorem ReorgEnd.CheckedAt.single {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ₀ : BC.LftCtx}
    {Alpha : Finset Lifetime} {Ω_r : BC.Env} {Ω Ω' : Env}
    (hw : Env.WellFormed D Δ (Env.hctx (Γ₀.killSet Alpha) Ω) Ω true)
    (hp : Ω.CyclicResPairsUnderVar)
    (h : DirectReorgEnd D Δ (Env.hctx (Γ₀.killSet Alpha) Ω) Ω Ω')
    (hinv : Env.ReorgInvariant D Δ Γ₀ Alpha Ω_r Ω) :
    ReorgEnd.CheckedAt D Δ (Env.hctx (Γ₀.killSet Alpha) Ω) Γ₀ Alpha Ω Ω' :=
  Relation.ReflTransGen.single ⟨hw, hp, h, rfl, Ω_r, hinv⟩

theorem ReorgEnd.CheckedAt.trans {D : BC.DeclCtx} {Δ : TyVarCtx} {Ξ Γ₀ : BC.LftCtx}
    {Alpha : Finset Lifetime} {Ω Ω₁ Ω₂ : Env} (h : ReorgEnd.CheckedAt D Δ Ξ Γ₀ Alpha Ω Ω₁)
    (h' : ReorgEnd.CheckedAt D Δ Ξ Γ₀ Alpha Ω₁ Ω₂) :
    ReorgEnd.CheckedAt D Δ Ξ Γ₀ Alpha Ω Ω₂ :=
  Relation.ReflTransGen.trans h h'

theorem SimpleReorgEnd.checkedAt {D : BC.DeclCtx} {Δ : TyVarCtx}
    {Γ : BC.LftCtx} {Alpha : Finset Lifetime} {Ω Ω' : Env} {Ω_r : BC.Env}
    (h : SimpleReorgEnd (Env.hctx (Γ.killSet Alpha) Ω) Ω Ω')
    (hi : Env.ReorgInvariant D Δ Γ Alpha Ω_r Ω)
    (hn : Ω.NoHardShrBorrow (Env.hctx (Γ.killSet Alpha) Ω)) :
    ReorgEnd.CheckedAt D Δ (Env.hctx (Γ.killSet Alpha) Ω) Γ Alpha Ω Ω' := by
  induction h with
  | refl => exact .refl
  | @tail b c hprefix hlast ih =>
      obtain ⟨hi', -⟩ := SimpleReorgEnd.preserve hprefix hi hn
      have hP5 : ∀ Γ' : BC.LftCtx, Env.hctx Γ' b = Env.hctx Γ' Ω := fun _ =>
        ReorgEnd.hctx_eq (SimpleReorgEnd.toReorgEnd (D := D) (Δ := Δ) hprefix)
      have hWb : Env.hctx (Γ.killSet Alpha) b = Env.hctx (Γ.killSet Alpha) Ω :=
        id (hP5 _)
      have hwf : Env.WellFormed D Δ (Env.hctx (Γ.killSet Alpha) Ω) b true :=
        hi'.wellFormed.congr_hctx (hWb.trans (Env.hctx_hctx_of_hctx_eq _ (hP5 _)).symm)
          (hWb ▸ TyVarCtx.WellFormed.hctx_of_declsWf hi'.wellFormed.declsWf
            (Env.HiddenWfEnd.not_live_killSet hi'.hiddenWf Alpha) hi'.wellFormed.tyVarsWf)
      exact ih.tail ⟨hwf, hi'.cyclicResPairsUnderVar, hlast.toDirect, hWb.symm, _, hi'⟩

theorem SimpleReorgEnd.checked {D : BC.DeclCtx} {Δ : TyVarCtx}
    {Γ : BC.LftCtx} {Alpha : Finset Lifetime} {Ω Ω' : Env} {Ω_r : BC.Env}
    (h : SimpleReorgEnd (Env.hctx (Γ.killSet Alpha) Ω) Ω Ω')
    (hi : Env.ReorgInvariant D Δ Γ Alpha Ω_r Ω)
    (hn : Ω.NoHardShrBorrow (Env.hctx (Γ.killSet Alpha) Ω)) :
    ReorgEnd.Checked D Δ (Env.hctx (Γ.killSet Alpha) Ω) Ω Ω' :=
  (h.checkedAt hi hn).toChecked

end BorrowCheck.LLBCA

end
