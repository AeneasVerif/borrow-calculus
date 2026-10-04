module

public import BorrowCheck.LLBCA.Proofs.Sim.Call.Framing.Support.InitialSupport
public import BorrowCheck.LLBCA.Proofs.Sim.Call.Framing.Support.CyclicSupport
public import BorrowCheck.LLBCA.Proofs.Sim.Refinement.Preparation.MixedPreparation

@[expose] public section

namespace BorrowCheck.LLBCA.Call

structure SupportedInitialPreparation (D : BC.DeclCtx) (Δ : TyVarCtx) (Γ : BC.LftCtx) (S : SymbolFacts)
    (Ω Ω' : Env) : Prop extends InitialPreparation D Δ Γ S Ω Ω' where
  support : PreparationSupport Ω Ω'

structure SupportedCyclicPreparation (D : BC.DeclCtx) (Δ : TyVarCtx) (Γ : BC.LftCtx) (S : SymbolFacts)
    (Ω Ω' : Env) : Prop extends CyclicPreparation D Δ Γ S Ω Ω' where
  support : PreparationSupport Ω Ω'

structure SupportedMatchPreparation (D : BC.DeclCtx) (Δ : TyVarCtx) (Γ : BC.LftCtx) (S : SymbolFacts)
    (Ω Ω' : Env) : Prop where
  preparation : MatchPreparation D Δ Γ S Ω Ω'
  support : PreparationSupport Ω Ω'

instance {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : BC.LftCtx} {Ω Ω' : Env} :
    Coe (SupportedInitialPreparation D Δ Γ S Ω Ω') (InitialPreparation D Δ Γ S Ω Ω') :=
  ⟨SupportedInitialPreparation.toInitialPreparation⟩

instance {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : BC.LftCtx} {Ω Ω' : Env} :
    Coe (SupportedMatchPreparation D Δ Γ S Ω Ω') (MatchPreparation D Δ Γ S Ω Ω') :=
  ⟨SupportedMatchPreparation.preparation⟩

theorem SupportedInitialPreparation.toBC_eq
    {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : BC.LftCtx} {Ω Ω' : Env}
    (h : SupportedInitialPreparation D Δ Γ S Ω Ω') : Ω'.toBC = Ω.toBC :=
  h.toInitialPreparation.toBC_eq

theorem SupportedMatchPreparation.refl
    {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : BC.LftCtx} (Ω : Env) :
    SupportedMatchPreparation D Δ Γ S Ω Ω :=
  ⟨.refl Ω, .refl Ω⟩

theorem SupportedMatchPreparation.initial
    {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : BC.LftCtx} {Ω Ω' : Env}
    (h : SupportedInitialPreparation D Δ Γ S Ω Ω') :
    SupportedMatchPreparation D Δ Γ S Ω Ω' :=
  ⟨.initial h.toInitialPreparation, h.support⟩

theorem SupportedMatchPreparation.cyclic
    {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : BC.LftCtx} {Ω Ω' : Env}
    (h : SupportedCyclicPreparation D Δ Γ S Ω Ω') :
    SupportedMatchPreparation D Δ Γ S Ω Ω' :=
  ⟨.cyclic h.toCyclicPreparation, h.support⟩

theorem SupportedMatchPreparation.trans
    {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : BC.LftCtx} {Ω Ω₁ Ω₂ : Env}
    (h : SupportedMatchPreparation D Δ Γ S Ω Ω₁)
    (h' : SupportedMatchPreparation D Δ Γ S Ω₁ Ω₂) :
    SupportedMatchPreparation D Δ Γ S Ω Ω₂ :=
  ⟨h.preparation.trans h'.preparation, h.support.trans h'.support⟩

theorem SupportedMatchPreparation.refinement
    {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : BC.LftCtx} {Ω Ω' : Env}
    (h : SupportedMatchPreparation D Δ Γ S Ω Ω') : Refine D Δ Γ S Ω Ω' :=
  h.preparation.refinement

theorem SupportedMatchPreparation.frameLength
    {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : BC.LftCtx} {Ω Ω' : Env}
    (h : SupportedMatchPreparation D Δ Γ S Ω Ω') :
    Ω'.curFrame.bindings.length = Ω.curFrame.bindings.length :=
  h.preparation.frameLength

theorem SupportedMatchPreparation.toBC_eq
    {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : BC.LftCtx} {Ω Ω' : Env}
    (h : SupportedMatchPreparation D Δ Γ S Ω Ω') : Ω'.toBC = Ω.toBC :=
  h.preparation.toBC_eq

theorem SupportedMatchPreparation.findVarPos_eq
    {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : BC.LftCtx} {Ω Ω' : Env}
    (h : SupportedMatchPreparation D Δ Γ S Ω Ω') (x : String) :
    Ω'.findVarPos x = Ω.findVarPos x :=
  h.preparation.findVarPos_eq x

theorem SupportedMatchPreparation.snapshot
    {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : BC.LftCtx} {Ω : Env} {i : Nat} {v : Value}
    (hinv : Env.SimInvariant D Δ Γ S [] Ω)
    (hl : Ω.lookup i = some v) :
    ∃ bases : LoanId → BC.Value,
      SupportedMatchPreparation D Δ Γ S Ω (Ω.update i (v.cyclicSnapshot bases false)) ∧
      (∀ {π : Path} {ℓ : LoanId} {β : Option Lifetime} {τp τc : BC.Value} {c : Value},
        EnvRead Ω π (.cyclicMutBorrow ℓ β τp τc c) → bases ℓ = c.toBC) ∧
      Env.SimInvariant D Δ Γ S [] (Ω.update i (v.cyclicSnapshot bases false)) := by
  obtain ⟨bases, hp, ht, hi⟩ := MatchPreparation.snapshot hinv hl
  exact ⟨bases, ⟨hp, cyclic_snapshot_root_support hinv ht hl⟩, ht, hi⟩

theorem SupportedMatchPreparation.snapshot_all
    {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : BC.LftCtx} {Ω : Env}
    (hinv : Env.SimInvariant D Δ Γ S [] Ω) :
    ∃ bases : LoanId → BC.Value,
      SupportedMatchPreparation D Δ Γ S Ω (Ω.cyclicSnapshot bases) ∧
      (∀ {π : Path} {ℓ : LoanId} {β : Option Lifetime} {τp τc : BC.Value} {c : Value},
        EnvRead Ω π (.cyclicMutBorrow ℓ β τp τc c) → bases ℓ = c.toBC) ∧
      Env.SimInvariant D Δ Γ S [] (Ω.cyclicSnapshot bases) := by
  obtain ⟨bases, hp, ht, hi⟩ := MatchPreparation.snapshot_all hinv
  exact ⟨bases, ⟨hp, cyclic_snapshot_support hinv ht⟩, ht, hi⟩

theorem SupportedMatchPreparation.of_snapshotTables
    {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : BC.LftCtx}
    {Ω : Env} {tables : List (LoanId → BC.Value)}
    (ht : Ω.SnapshotTables tables)
    (hinv : Env.SimInvariant D Δ Γ S [] Ω) :
    SupportedMatchPreparation D Δ Γ S Ω (Ω.cyclicSnapshots tables) := by
  induction ht with
  | nil he =>
      subst he
      exact .refl _
  | @cons source tables bases tail he hs ht ih =>
      subst he
      obtain ⟨hr, hi⟩ := hinv.cyclicSnapshotPrefix_refines hs source.bindings.length
      obtain ⟨hv, himages⟩ := hinv.cyclicSnapshotPrefix_views hs source.bindings.length
      have hp : SupportedMatchPreparation D Δ Γ S source (source.cyclicSnapshot bases) :=
        .cyclic ⟨⟨hr, hv, himages, source.cyclicSnapshotPrefix_frameLength bases _⟩,
          cyclic_snapshot_support hinv hs⟩
      exact hp.trans (ih hi)

end BorrowCheck.LLBCA.Call
