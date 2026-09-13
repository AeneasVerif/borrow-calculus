module

public import BorrowCheck.LLBCA.Proofs.Sim.Call.Framing.Support.SupportedPreparation
public import BorrowCheck.LLBCA.Proofs.Sim.Refinement.Preparation.CyclicAccessPreparation

@[expose] public section

namespace BorrowCheck.LLBCA.Call

theorem prepare_shared_constructor_supported
    {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : BC.LftCtx} {Ω : Env}
    {pre π : Path} {v : Value} {k : Capa}
    {T : String} {T_d : BC.TypeDecl} {c : Nat} {cons : Bool}
    {αs αs' : List (Option Lifetime)} {τs τs' : List BC.Value} {vs : List Value}
    (hinv : Env.SimInvariant D Δ Γ [] Ω) (hacyc : Ω.BorrowDepAcyclic)
    (hp : PlaceEval Γ Ω pre v [] k (.adt T (some c) cons αs τs vs) π)
    (hr : EnvRead Ω pre v) (hT : D.HasTypeDecl T T_d)
    (hs : SharedSubtypeVT D Δ Γ v (.adt T αs' τs')) :
    ∃ Ω₁ w, SupportedMatchPreparation D Δ Γ Ω Ω₁ ∧ EnvRead Ω₁ pre w ∧
      SharedSubtypeVT D Δ Γ w (.cons T c αs' τs' (T_d.fieldTypes c αs' τs')) ∧
      Env.SimInvariant D Δ Γ [] Ω₁ ∧ Ω₁.BorrowDepAcyclic ∧ Ω₁.toBC = Ω.toBC := by
  obtain ⟨tables, ht, hobs, href, hi, ha, hbc⟩ :=
    hp.snapshot_shared_constructor hinv hacyc hr hT hs
  exact ⟨Ω.cyclicSnapshots tables, _, .of_snapshotTables ht hinv hacyc,
    hr.cyclicSnapshots tables, hobs, hi, ha, hbc⟩

theorem SupportedMatchPreparation.finish_cyclic_observation
    {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : BC.LftCtx} {Ω Ω₁ : Env}
    {pre π_b : Path} {vis : Bool} {ℓ : LoanId} {α β : Option Lifetime}
    {future promise current τ₀ η : BC.Value} {suffix : List BC.Value} {child w : Value}
    (hinv : Env.SimInvariant D Δ Γ [] Ω) (hacyc : Ω.BorrowDepAcyclic)
    (hr : EnvRead Ω pre (.cyclicMutLoan vis ℓ α future suffix))
    (hborrow : EnvRead Ω π_b (.cyclicMutBorrow ℓ β promise current child))
    (himage : BC.SharedSubtype D Δ.toBC Γ child.toBC τ₀)
    (hl : τ₀.AllValidLifetimes Γ)
    (hprep : SupportedMatchPreparation D Δ Γ Ω Ω₁)
    (hwread : EnvRead Ω₁ (π_b ++ [PathElem.cycle]) w)
    (hs : SharedSubtypeVT D Δ Γ w η) (hcf : BC.ConstructorRefines D τ₀ η) :
    ∃ Ω' root, SupportedMatchPreparation D Δ Γ Ω Ω' ∧ EnvRead Ω' pre root ∧
      SharedSubtypeVT D Δ Γ root η := by
  obtain ⟨hi₁, ha₁⟩ := hprep.refinement.preserves hinv hacyc
  have hwf₁ : Env.WellFormedAndLive D Δ Γ Ω₁ := by
    simpa only [Env.consAnonList_nil] using hi₁.core.wellFormedAndLive
  have hchild := hborrow.append (Read.cyclicMutBorrow rfl rfl (.base rfl rfl))
  obtain ⟨w', hwread', himage'⟩ :=
    hprep.preparation.shared_image_bound hinv hacyc hchild himage
  cases hwread.det hwread'
  obtain ⟨c, hborrow₁⟩ := hprep.preparation.read_cmb hborrow
  cases (hborrow₁.append (Read.cyclicMutBorrow rfl rfl (.base rfl rfl))).det hwread
  obtain ⟨bases₁, hsnap₁, htable₁, hi₂, ha₂⟩ := SupportedMatchPreparation.snapshot_all hi₁ ha₁
  have hbounds : w.SnapshotBounds D Δ Γ bases₁ := by
    cases hwread with
    | base hlook hread =>
        exact (hwf₁.toWellFormed.snapshot_bounds htable₁ hlook).subread hread
  have hreflect := Value.cyclicSnapshot_constructor_reflection hwf₁.declsWf
    (Env.wellFormed_read_at hwf₁.bindingsWf hwread)
    (hwf₁.allLive_of_envRead hwread) hl hbounds himage' hs hcf
  have hborrow₂ : EnvRead (Ω₁.cyclicSnapshot bases₁) π_b
      (.cyclicMutBorrow ℓ β promise current (w.cyclicSnapshot bases₁ true)) :=
    hborrow₁.cyclicSnapshot_cmb bases₁
  obtain ⟨bases₂, hsnap₂, htable₂, hi₃, ha₃⟩ := SupportedMatchPreparation.snapshot_all hi₂ ha₂
  obtain ⟨f, s, hr₂⟩ := (hprep.trans hsnap₁).preparation.read_cml hr
  have hentry := htable₂ hborrow₂
  have hroot : EnvRead ((Ω₁.cyclicSnapshot bases₁).cyclicSnapshot bases₂) pre
      (.cyclicMutLoan vis ℓ α (bases₂ ℓ) (List.replicate s.length (bases₂ ℓ))) :=
    hr₂.cyclicSnapshot_cml bases₂
  refine ⟨_, _, hprep.trans (hsnap₁.trans hsnap₂), hroot, ?_⟩
  refine .cyclicMutLoan (β := none) rfl (List.mem_cons_self) ?_
  apply BC.SharedSubtype.mutLoanDeadLeft rfl rfl (.empty)
  simpa only [hentry] using hreflect

end BorrowCheck.LLBCA.Call
