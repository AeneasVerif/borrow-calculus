module

public import BorrowCheck.LLBCA.Proofs.Sim.Call.Framing.Support.SupportedPreparation
public import BorrowCheck.LLBCA.Proofs.Sim.Refinement.Preparation.CyclicAccessPreparation
public import BorrowCheck.LLBCA.Proofs.Sim.Refinement.Constructors.SourceConstructorReflection

@[expose] public section

namespace BorrowCheck.LLBCA.Call

theorem prepare_shared_constructor_supported
    {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : BC.LftCtx} {Ω : Env}
    {pre π : Path} {v : Value} {k : Capa}
    {T : String} {T_d : BC.TypeDecl} {c : Nat} {cons : Bool}
    {αs : Option (List (Option Lifetime))} {αs' : List (Option Lifetime)}
    {τs τs' : List BC.Value} {vs : List Value}
    (hinv : Env.SimInvariant D Δ Γ S [] Ω)
    (hp : PlaceEval Γ Ω pre v [] k (.adt T c cons αs τs vs) π)
    (hr : EnvRead Ω pre v) (hT : D.HasTypeDecl T T_d)
    (hs : SharedSubtypeVT D Δ Γ S v (.adt T αs' τs')) :
    ∃ Ω₁ w, SupportedMatchPreparation D Δ Γ S Ω Ω₁ ∧ EnvRead Ω₁ pre w ∧
      SharedSubtypeVT D Δ Γ S w (.cons T c τs' (T_d.fieldTypes c αs' τs')) ∧
      Env.SimInvariant D Δ Γ S [] Ω₁ ∧ Ω₁.toBC = Ω.toBC := by
  obtain ⟨tables, ht, hobs, href, hi, hbc⟩ :=
    hp.snapshot_shared_constructor hinv hr hT hs
  exact ⟨Ω.cyclicSnapshots tables, _, .of_snapshotTables ht hinv,
    hr.cyclicSnapshots tables, hobs, hi, hbc⟩

theorem SupportedMatchPreparation.finish_cyclic_observation
    {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : BC.LftCtx} {Ω Ω₁ : Env}
    {pre π_b : Path} {vis : Bool} {ℓ : LoanId} {α β : Option Lifetime}
    {future promise current τ₀ η : BC.Value} {suffix : List BC.Value} {child w : Value}
    (hinv : Env.SimInvariant D Δ Γ S [] Ω)
    (hr : EnvRead Ω pre (.cyclicMutLoan vis ℓ α future suffix))
    (hborrow : EnvRead Ω π_b (.cyclicMutBorrow ℓ β promise current child))
    (himage : ResolvedSharedSubtype D Δ.toBC Γ S child.toBC τ₀)
    (hl : τ₀.AllValidLifetimes Γ)
    (hprep : SupportedMatchPreparation D Δ Γ S Ω Ω₁)
    (hwread : EnvRead Ω₁ (π_b ++ [PathElem.cycle]) w)
    (hs : SharedSubtypeVT D Δ Γ S w η) (hcf : BC.SourceConstructorRefines D Γ τ₀ η) :
    ∃ Ω' root, SupportedMatchPreparation D Δ Γ S Ω Ω' ∧ EnvRead Ω' pre root ∧
      SharedSubtypeVT D Δ Γ S root η := by
  have hi₁ := hprep.refinement.preserves hinv
  have hwf₁ : Env.WellFormedAndLive D Δ Γ S Ω₁ := by
    simpa only [Env.consAnonList_nil] using hi₁.core.wellFormedAndLive
  have hchild := hborrow.append (Read.cyclicMutBorrow rfl rfl (.base rfl rfl))
  obtain ⟨w', hwread', himage'⟩ :=
    hprep.preparation.shared_image_bound_resolved hinv hchild himage
  cases hwread.det hwread'
  obtain ⟨c, hborrow₁⟩ := hprep.preparation.read_cmb hborrow
  cases (hborrow₁.append (Read.cyclicMutBorrow rfl rfl (.base rfl rfl))).det hwread
  obtain ⟨bases₁, hsnap₁, htable₁, hi₂⟩ := SupportedMatchPreparation.snapshot_all hi₁
  have hbounds : w.SnapshotBounds D Δ Γ bases₁ := by
    cases hwread with
    | base hlook hread =>
        exact (hwf₁.snapshot_bounds htable₁ hlook).subread hread
  have hreflect := Value.source_constructor_reflection hwf₁ hi₁.borrowDepAcyclic
    hwread hl hbounds himage' hs hcf
  have hborrow₂ : EnvRead (Ω₁.cyclicSnapshot bases₁) π_b
      (.cyclicMutBorrow ℓ β promise current (w.cyclicSnapshot bases₁ true)) :=
    hborrow₁.cyclicSnapshot_cmb bases₁
  obtain ⟨bases₂, hsnap₂, htable₂, hi₃⟩ := SupportedMatchPreparation.snapshot_all hi₂
  obtain ⟨f, s, hr₂⟩ := (hprep.trans hsnap₁).preparation.read_cml hr
  have hentry := htable₂ hborrow₂
  have hroot : EnvRead ((Ω₁.cyclicSnapshot bases₁).cyclicSnapshot bases₂) pre
      (.cyclicMutLoan vis ℓ α (bases₂ ℓ) (List.replicate s.length (bases₂ ℓ))) :=
    hr₂.cyclicSnapshot_cml bases₂
  refine ⟨_, _, hprep.trans (hsnap₁.trans hsnap₂), hroot, ?_⟩
  refine .cyclicMutLoan (β := none) rfl (List.mem_cons_self) ?_
    (hs.wellFormed hwf₁.declsWf (Env.wellFormed_read_at hwf₁.bindingsWf hwread))
  simp only [ResolvedSharedSubtype, SymbolFacts.resolve] at hreflect ⊢
  apply BC.SharedSubtype.mutLoanDeadLeft rfl rfl (.empty)
  simpa only [hentry] using hreflect

end BorrowCheck.LLBCA.Call
