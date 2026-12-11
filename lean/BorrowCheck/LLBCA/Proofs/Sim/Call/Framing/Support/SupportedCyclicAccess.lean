module

public import BorrowCheck.LLBCA.Proofs.Sim.Call.Framing.Support.SupportedPreparation
public import BorrowCheck.LLBCA.Proofs.Sim.Refinement.Preparation.CyclicAccessPreparation
public import BorrowCheck.LLBCA.Proofs.Sim.Refinement.Constructors.SourceConstructorReflection

@[expose] public section

namespace BorrowCheck.LLBCA.Call

theorem prepare_shared_constructor_supported_target
    {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : BC.LftCtx} {Ω : Env}
    {pre π : Path} {v : Value} {k : Capa}
    {T : String} {T_d : BC.TypeDecl} {c : Nat} {τ_p τ_n : BC.Ty} {out : Value}
    (hinv : Env.SimInvariant D Δ Γ [] Ω)
    (hp : PlaceEval (Env.hctx Γ Ω) Ω pre v [] k out π) (hleaf : out.ConsLeaf T c)
    (hr : EnvRead Ω pre v) (hT : D.HasTypeDecl T T_d)
    (htgt : BC.Ty.MatchTarget T T_d c τ_p τ_n)
    (hs : SharedSubtypeVT D Δ (Env.hctx Γ Ω) v τ_p) :
    ∃ Ω₁ w, SupportedMatchPreparation D Δ Γ Ω Ω₁ ∧ EnvRead Ω₁ pre w ∧
      SharedSubtypeVT D Δ (Env.hctx Γ Ω) w τ_n ∧
      Env.SimInvariant D Δ Γ [] Ω₁ ∧ Ω₁.toBC = Ω.toBC := by
  obtain ⟨tables, w, ht, hr', hobs, -, hi, hbc⟩ :=
    hp.snapshot_shared_constructor_target hinv hleaf hr hT htgt hs
  exact ⟨Ω.cyclicSnapshots tables, w, .of_snapshotTables ht hinv, hr', hobs, hi, hbc⟩

theorem prepare_shared_constructor_supported
    {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : BC.LftCtx} {Ω : Env}
    {pre π : Path} {v : Value} {k : Capa}
    {T : String} {T_d : BC.TypeDecl} {c : Nat} {cons : Bool}
    {αs : Option AdtHeader} {αs' : List (Option Lifetime)}
    {τs τs' : List BC.Ty} {vs : List Value}
    (hinv : Env.SimInvariant D Δ Γ [] Ω)
    (hp : PlaceEval (Env.hctx Γ Ω) Ω pre v [] k (.adt T c cons αs τs vs ηs ζ φ) π)
    (hr : EnvRead Ω pre v) (hT : D.HasTypeDecl T T_d) (hex : T_d.ctorExists c = [])
    (hs : SharedSubtypeVT D Δ (Env.hctx Γ Ω) v (.adt T (αs'.map BC.LftVar.ofOpt) τs')) :
    ∃ Ω₁ w, SupportedMatchPreparation D Δ Γ Ω Ω₁ ∧ EnvRead Ω₁ pre w ∧
      SharedSubtypeVT D Δ (Env.hctx Γ Ω) w (.cons T c τs' (T_d.fieldTypes c αs' τs')) ∧
      Env.SimInvariant D Δ Γ [] Ω₁ ∧ Ω₁.toBC = Ω.toBC :=
  prepare_shared_constructor_supported_target hinv hp (Or.inl ⟨_, _, _, _, _, _, _, rfl⟩) hr hT
    (Or.inl ⟨αs', τs', rfl, rfl, hex⟩) hs

theorem SupportedMatchPreparation.finish_cyclic_observation
    {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : BC.LftCtx} {Ω Ω₁ : Env}
    {pre π_b : Path} {vis : Bool} {ℓ : LoanId} {α β : Option Lifetime}
    {future promise₀ promise current₀ current τ₀ η : BC.Ty} {suffix : List BC.Ty} {child w : Value}
    (hinv : Env.SimInvariant D Δ Γ [] Ω)
    (hr : EnvRead Ω pre (.cyclicMutLoan vis ℓ Α_c α future suffix))
    (hborrow : EnvRead Ω π_b (.cyclicMutBorrow ℓ Α_c β promise₀ promise current₀ current child))
    (himage : BC.SharedSubtype D Δ.toBC (Env.hctx Γ Ω) child.toBC τ₀)
    (hl : τ₀.ValidLifetimes (Env.hctx Γ Ω))
    (hprep : SupportedMatchPreparation D Δ Γ Ω Ω₁)
    (hwread : EnvRead Ω₁ (π_b ++ [PathElem.cycle]) w)
    (hs : SharedSubtypeVT D Δ (Env.hctx Γ Ω) w η)
    (hcf : BC.SourceConstructorRefines D (Env.hctx Γ Ω) τ₀ η) :
    ∃ Ω' root, SupportedMatchPreparation D Δ Γ Ω Ω' ∧ EnvRead Ω' pre root ∧
      SharedSubtypeVT D Δ (Env.hctx Γ Ω) root η := by
  have hi₁ := hprep.refinement.preserves hinv
  have hD : D.WellFormed := hinv.core.wellFormedAndLive.declsWf
  have hW : Env.hctx Γ Ω₁ = Env.hctx Γ Ω := id (hprep.refinement.hctx_eq hD)
  have hwf₁ : Env.WellFormedAndLive D Δ Γ Ω₁ := by
    simpa only [Env.consAnonList_nil] using hi₁.core.wellFormedAndLive
  have hwfH : Env.WellFormedAndLive D Δ (Env.hctx Γ Ω) Ω₁ := by
    have h := hwf₁.hctx_self
      (by simpa only [Env.consAnonList_nil] using hi₁.hiddenWf.not_live)
    simpa only [hW] using h
  have hchild := hborrow.append (Read.cyclicMutBorrow rfl rfl (.base rfl rfl))
  obtain ⟨w', hwread', himage'⟩ :=
    hprep.preparation.shared_image_bound_le hinv (BC.Ctx.Le.refl _) hchild himage
  cases hwread.det hwread'
  obtain ⟨c, hborrow₁⟩ := hprep.preparation.read_cmb hborrow
  cases (hborrow₁.append (Read.cyclicMutBorrow rfl rfl (.base rfl rfl))).det hwread
  obtain ⟨bases₁, hsnap₁, htable₁, hi₂⟩ := SupportedMatchPreparation.snapshot_all hi₁
  rw [hW] at htable₁
  have hreflect := Value.source_constructor_reflection hwfH
    (by rw [← hW]; simp only [Env.hctx_idem]) hi₁.borrowDepAcyclic hwread hl htable₁
    himage' hs hcf
  have hborrow₂ : EnvRead (Ω₁.cyclicSnapshot bases₁) π_b
      (.cyclicMutBorrow ℓ Α_c β promise₀ promise current₀ current (w.cyclicSnapshot bases₁ true Α_c)) :=
    hborrow₁.cyclicSnapshot_cmb bases₁
  obtain ⟨bases₂, hsnap₂, htable₂, hi₃⟩ := SupportedMatchPreparation.snapshot_all hi₂
  obtain ⟨f, s, hr₂⟩ := (hprep.trans hsnap₁).preparation.read_cml hr
  have hentry := htable₂ hborrow₂
  obtain ⟨xs, hroot, -⟩ := hr₂.cyclicSnapshot_cml bases₂
  refine ⟨_, _, hprep.trans (hsnap₁.trans hsnap₂), hroot, ?_⟩
  refine .cyclicMutLoan (β := none) rfl (List.mem_cons_self) ?_
  apply BC.SubtypeM.mutLoanDeadLeftOld rfl rfl (by decide) (.emptyDead rfl)
  rw [Env.alphaAt_append hborrow₁] at hreflect
  simpa only [hentry, Value.alphaAt] using hreflect

end BorrowCheck.LLBCA.Call
