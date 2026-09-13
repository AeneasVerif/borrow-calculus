module

public import BorrowCheck.LLBCA.Proofs.Sim.Call.Framing.Support.InitialSupport
public import BorrowCheck.LLBCA.Proofs.Sim.Call.Framing.Support.CyclicSupport
public import BorrowCheck.LLBCA.Proofs.Sim.Refinement.Preparation.MixedPreparation

@[expose] public section

namespace BorrowCheck.LLBCA.Call

structure SupportedInitialPreparation (D : BC.DeclCtx) (Δ : TyVarCtx) (Γ : BC.LftCtx)
    (Ω Ω' : Env) : Prop extends InitialPreparation D Δ Γ Ω Ω' where
  support : PreparationSupport Ω Ω'

structure SupportedCyclicPreparation (D : BC.DeclCtx) (Δ : TyVarCtx) (Γ : BC.LftCtx)
    (Ω Ω' : Env) : Prop extends CyclicPreparation D Δ Γ Ω Ω' where
  support : PreparationSupport Ω Ω'

structure SupportedMatchPreparation (D : BC.DeclCtx) (Δ : TyVarCtx) (Γ : BC.LftCtx)
    (Ω Ω' : Env) : Prop where
  preparation : MatchPreparation D Δ Γ Ω Ω'
  support : PreparationSupport Ω Ω'

instance {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : BC.LftCtx} {Ω Ω' : Env} :
    Coe (SupportedInitialPreparation D Δ Γ Ω Ω') (InitialPreparation D Δ Γ Ω Ω') :=
  ⟨SupportedInitialPreparation.toInitialPreparation⟩

instance {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : BC.LftCtx} {Ω Ω' : Env} :
    Coe (SupportedMatchPreparation D Δ Γ Ω Ω') (MatchPreparation D Δ Γ Ω Ω') :=
  ⟨SupportedMatchPreparation.preparation⟩

theorem SupportedInitialPreparation.toBC_eq
    {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : BC.LftCtx} {Ω Ω' : Env}
    (h : SupportedInitialPreparation D Δ Γ Ω Ω') : Ω'.toBC = Ω.toBC :=
  h.toInitialPreparation.toBC_eq

theorem SupportedMatchPreparation.refl
    {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : BC.LftCtx} (Ω : Env) :
    SupportedMatchPreparation D Δ Γ Ω Ω :=
  ⟨.refl Ω, .refl Ω⟩

theorem SupportedMatchPreparation.initial
    {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : BC.LftCtx} {Ω Ω' : Env}
    (h : SupportedInitialPreparation D Δ Γ Ω Ω') :
    SupportedMatchPreparation D Δ Γ Ω Ω' :=
  ⟨.initial h.toInitialPreparation, h.support⟩

theorem SupportedMatchPreparation.cyclic
    {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : BC.LftCtx} {Ω Ω' : Env}
    (h : SupportedCyclicPreparation D Δ Γ Ω Ω') :
    SupportedMatchPreparation D Δ Γ Ω Ω' :=
  ⟨.cyclic h.toCyclicPreparation, h.support⟩

theorem SupportedMatchPreparation.trans
    {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : BC.LftCtx} {Ω Ω₁ Ω₂ : Env}
    (h : SupportedMatchPreparation D Δ Γ Ω Ω₁)
    (h' : SupportedMatchPreparation D Δ Γ Ω₁ Ω₂) :
    SupportedMatchPreparation D Δ Γ Ω Ω₂ :=
  ⟨h.preparation.trans h'.preparation, h.support.trans h'.support⟩

theorem SupportedMatchPreparation.refinement
    {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : BC.LftCtx} {Ω Ω' : Env}
    (h : SupportedMatchPreparation D Δ Γ Ω Ω') : Refine D Δ Γ Ω Ω' :=
  h.preparation.refinement

theorem SupportedMatchPreparation.frameLength
    {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : BC.LftCtx} {Ω Ω' : Env}
    (h : SupportedMatchPreparation D Δ Γ Ω Ω') :
    Ω'.curFrame.bindings.length = Ω.curFrame.bindings.length :=
  h.preparation.frameLength

theorem SupportedMatchPreparation.toBC_eq
    {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : BC.LftCtx} {Ω Ω' : Env}
    (h : SupportedMatchPreparation D Δ Γ Ω Ω') : Ω'.toBC = Ω.toBC :=
  h.preparation.toBC_eq

theorem SupportedMatchPreparation.findVarPos_eq
    {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : BC.LftCtx} {Ω Ω' : Env}
    (h : SupportedMatchPreparation D Δ Γ Ω Ω') (x : String) :
    Ω'.findVarPos x = Ω.findVarPos x :=
  h.preparation.findVarPos_eq x

theorem SupportedMatchPreparation.snapshot
    {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : BC.LftCtx} {Ω : Env} {i : Nat} {v : Value}
    (hinv : Env.SimInvariant D Δ Γ [] Ω) (hacyc : Ω.BorrowDepAcyclic)
    (hl : Ω.lookup i = some v) :
    ∃ bases : LoanId → BC.Value,
      SupportedMatchPreparation D Δ Γ Ω (Ω.update i (v.cyclicSnapshot bases false)) ∧
      (∀ {π : Path} {ℓ : LoanId} {β : Option Lifetime} {τp τc : BC.Value} {c : Value},
        EnvRead Ω π (.cyclicMutBorrow ℓ β τp τc c) → bases ℓ = c.toBC) ∧
      Env.SimInvariant D Δ Γ [] (Ω.update i (v.cyclicSnapshot bases false)) ∧
      (Ω.update i (v.cyclicSnapshot bases false)).BorrowDepAcyclic := by
  obtain ⟨bases, hp, ht, hi, ha⟩ := MatchPreparation.snapshot hinv hacyc hl
  exact ⟨bases, ⟨hp, cyclic_snapshot_root_support hinv ht hl⟩, ht, hi, ha⟩

theorem SupportedMatchPreparation.snapshot_all
    {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : BC.LftCtx} {Ω : Env}
    (hinv : Env.SimInvariant D Δ Γ [] Ω) (hacyc : Ω.BorrowDepAcyclic) :
    ∃ bases : LoanId → BC.Value,
      SupportedMatchPreparation D Δ Γ Ω (Ω.cyclicSnapshot bases) ∧
      (∀ {π : Path} {ℓ : LoanId} {β : Option Lifetime} {τp τc : BC.Value} {c : Value},
        EnvRead Ω π (.cyclicMutBorrow ℓ β τp τc c) → bases ℓ = c.toBC) ∧
      Env.SimInvariant D Δ Γ [] (Ω.cyclicSnapshot bases) ∧
      (Ω.cyclicSnapshot bases).BorrowDepAcyclic := by
  obtain ⟨bases, hp, ht, hi, ha⟩ := MatchPreparation.snapshot_all hinv hacyc
  exact ⟨bases, ⟨hp, cyclic_snapshot_support hinv ht⟩, ht, hi, ha⟩

theorem SupportedMatchPreparation.of_snapshotTables
    {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : BC.LftCtx}
    {Ω : Env} {tables : List (LoanId → BC.Value)}
    (ht : Ω.SnapshotTables tables)
    (hinv : Env.SimInvariant D Δ Γ [] Ω) (hacyc : Ω.BorrowDepAcyclic) :
    SupportedMatchPreparation D Δ Γ Ω (Ω.cyclicSnapshots tables) := by
  induction ht with
  | nil he =>
      subst he
      exact .refl _
  | @cons source tables bases tail he hs ht ih =>
      subst he
      obtain ⟨hr, hi, ha⟩ := hinv.cyclicSnapshotPrefix_refines hacyc hs source.bindings.length
      obtain ⟨hv, himages⟩ := hinv.cyclicSnapshotPrefix_views hs source.bindings.length
      have hp : SupportedMatchPreparation D Δ Γ source (source.cyclicSnapshot bases) :=
        .cyclic ⟨⟨hr, hv, himages, source.cyclicSnapshotPrefix_frameLength bases _⟩,
          cyclic_snapshot_support hinv hs⟩
      exact hp.trans (ih hi ha)

end BorrowCheck.LLBCA.Call
