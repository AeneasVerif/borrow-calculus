/- Well-formed relational transport through semantic lifetime morphisms. -/
module

public import BorrowCheck.LLBCA.Proofs.Sim.Environment.KillRelEnding
public import BorrowCheck.BC.Proofs.SymbolsSubtyping
public import BorrowCheck.BC.Proofs.KillLifetimes

@[expose] public section

namespace BorrowCheck.LLBCA.FrozenForget


/-- Well-formed relational normalization is ordinary ending, so shared
    transport follows from BC's checked semantic-context ending theorem. -/
theorem sharedSubtype_morphism {D : BC.DeclCtx} (hD : D.WellFormed)
    {Δ : BC.TyVarCtx} {Ξ Γ : BC.LftCtx} {a b : BC.Value}
    (h : BC.SharedSubtype D Δ Γ a b) :
    ∀ Γ_f, LftMorphism (killOptFree Ξ) Γ Γ_f →
    ∀ {a' b' : BC.Value}, a.WellFormed D Δ → b.WellFormed D Δ →
      a'.WellFormed D Δ → b'.WellFormed D Δ →
      BC.KillRel Ξ a a' → BC.KillRel Ξ b b' →
      BC.SharedSubtype D Δ Γ_f a' b' := by
  intro Γ_f hm a' b' hwa hwb hwa' hwb' hra hrb
  exact h.endLifetimesRec hD hm.endCtx hwa.toL hwa.toCS
    (killRel_endLifetimes hD hwa hwa' hra) (killRel_endLifetimes hD hwb hwb' hrb)
    (BC.Value.WellFormed.closed _ hwa)
    (BC.Value.WellFormed.closed _ hwb)

/-- The ambient index is transported by the same optional-lifetime map used
    by the relational endpoints. -/
theorem subtype_morphism {D : BC.DeclCtx} (hD : D.WellFormed)
    {Δ : BC.TyVarCtx} {Ξ Γ : BC.LftCtx} {Α : BC.LftSet} {a b : BC.Value}
    (h : BC.Subtype D Δ Γ Α a b) :
    ∀ Γ_f, LftMorphism (killOptFree Ξ) Γ Γ_f →
    ∀ {a' b' : BC.Value}, a.WellFormed D Δ → b.WellFormed D Δ →
      a'.WellFormed D Δ → b'.WellFormed D Δ →
      BC.KillRel Ξ a a' → BC.KillRel Ξ b b' →
      BC.Subtype D Δ Γ_f (Α.image Ξ.endLft) a' b' := by
  intro Γ_f hm a' b' hwa hwb hwa' hwb' hra hrb
  exact h.endLifetimesCtx_imageRec hD hm.endCtx hwa.toL hwa.toCS
    (killRel_endLifetimes hD hwa hwa' hra) (killRel_endLifetimes hD hwb hwb' hrb)
    (BC.Value.WellFormed.closed _ hwa)
    (BC.Value.WellFormed.closed _ hwb)

/-- The forgettability projection uses the same checked ending bridge. -/
theorem forgettable_morphism {D : BC.DeclCtx} (hD : D.WellFormed)
    {Δ : BC.TyVarCtx} {Ξ Γ : BC.LftCtx} {Α : BC.LftSet}
    {inside : Bool} {τ : BC.Value} (h : BC.Forgettable D Δ Γ Α inside τ) :
    ∀ Γ_f, LftMorphism (killOptFree Ξ) Γ Γ_f →
    ∀ {σ : BC.Value}, τ.WellFormed D Δ → σ.WellFormed D Δ →
      BC.KillRel Ξ τ σ →
      BC.Forgettable D Δ Γ_f (Α.image Ξ.endLft) inside σ := by
  intro Γ_f hm σ hwτ hwσ hr
  exact h.endLifetimesCtx_image hD hm.endCtx hwτ
    (killRel_endLifetimes hD hwτ hwσ hr)

/-- `sharedSubtype_morphism` under structural well-formedness only. -/
theorem sharedSubtypeRec_morphism {D : BC.DeclCtx} (hD : D.WellFormed)
    {Δ : BC.TyVarCtx} {Ξ Γ : BC.LftCtx} {a b : BC.Value}
    (h : BC.SharedSubtype D Δ Γ a b) :
    ∀ Γ_f, LftMorphism (killOptFree Ξ) Γ Γ_f →
    ∀ {a' b' : BC.Value}, a.WellFormedL D Δ → b.WellFormedL D Δ →
      a'.WellFormedL D Δ → b'.WellFormedL D Δ →
      BC.KillRel Ξ a a' → BC.KillRel Ξ b b' → a.Closed → b.Closed → a'.Closed → b'.Closed →
      a.WellFormedCS D Δ → a'.WellFormedCS D Δ → b'.WellFormedCS D Δ →
      BC.SharedSubtype D Δ Γ_f a' b' := by
  intro Γ_f hm a' b' hwa hwb hwa' hwb' hra hrb hca hcb hca' hcb' hcsa hcsa' hcsb'
  exact h.endLifetimesRec hD hm.endCtx hwa hcsa
    (killRel_endLifetimesRec hD hwa hwa' hra hca hca' hcsa')
    (killRel_endLifetimesRec hD hwb hwb' hrb hcb hcb' hcsb') hca hcb

/-- `subtype_morphism` under structural well-formedness only. -/
theorem subtypeRec_morphism {D : BC.DeclCtx} (hD : D.WellFormed)
    {Δ : BC.TyVarCtx} {Ξ Γ : BC.LftCtx} {Α : BC.LftSet} {a b : BC.Value}
    (h : BC.Subtype D Δ Γ Α a b) :
    ∀ Γ_f, LftMorphism (killOptFree Ξ) Γ Γ_f →
    ∀ {a' b' : BC.Value}, a.WellFormedL D Δ → b.WellFormedL D Δ →
      a'.WellFormedL D Δ → b'.WellFormedL D Δ →
      BC.KillRel Ξ a a' → BC.KillRel Ξ b b' → a.Closed → b.Closed → a'.Closed → b'.Closed →
      a.WellFormedCS D Δ → a'.WellFormedCS D Δ → b'.WellFormedCS D Δ →
      BC.Subtype D Δ Γ_f (Α.image Ξ.endLft) a' b' := by
  intro Γ_f hm a' b' hwa hwb hwa' hwb' hra hrb hca hcb hca' hcb' hcsa hcsa' hcsb'
  exact h.endLifetimesCtx_imageRec hD hm.endCtx hwa hcsa
    (killRel_endLifetimesRec hD hwa hwa' hra hca hca' hcsa')
    (killRel_endLifetimesRec hD hwb hwb' hrb hcb hcb' hcsb') hca hcb

/-- `forgettable_morphism` under structural well-formedness only. -/
theorem forgettableRec_morphism {D : BC.DeclCtx} (hD : D.WellFormed)
    {Δ : BC.TyVarCtx} {Ξ Γ : BC.LftCtx} {Α : BC.LftSet}
    {inside : Bool} {τ : BC.Value} (h : BC.Forgettable D Δ Γ Α inside τ) :
    ∀ Γ_f, LftMorphism (killOptFree Ξ) Γ Γ_f →
    ∀ {σ : BC.Value}, τ.WellFormedL D Δ → σ.WellFormedL D Δ →
      BC.KillRel Ξ τ σ → τ.Closed → σ.Closed → τ.WellFormedCS D Δ → σ.WellFormedCS D Δ →
      BC.Forgettable D Δ Γ_f (Α.image Ξ.endLft) inside σ := by
  intro Γ_f hm σ hwτ hwσ hr hcτ hcσ hcsτ hcsσ
  exact h.endLifetimesCtx_imageRec hD hm.endCtx hwτ hcsτ
    (killRel_endLifetimesRec hD hwτ hwσ hr hcτ hcσ hcsσ) hcτ

/-- The free lifetimes of a type whose inspected lifetimes are frozen are frozen. -/
theorem _root_.BorrowCheck.BC.Value.AllFrozen.lifetimes_frozen {Γ : BC.LftCtx} {τ : BC.Value}
    (h : τ.AllFrozen Γ) : ∀ α ∈ τ.lifetimes, α ∈ Γ.frozen := by
  have hopt : ∀ {x : Option BC.LftVar}, BC.LftFrozenOptOrBound Γ x →
      ∀ α ∈ BC.LftVar.freeLifetimes x, α ∈ Γ.frozen := by
    intro x hx α hα
    rcases x with _ | (a | b)
    · simp [BC.LftVar.freeLifetimes, BC.LftVar.toFree?] at hα
    · simp only [BC.LftVar.freeLifetimes, BC.LftVar.toFree?, Option.toList_some,
        List.toFinset_cons, List.toFinset_nil, insert_empty_eq, Finset.mem_singleton] at hα
      subst hα
      exact hx
    · simp [BC.LftVar.freeLifetimes, BC.LftVar.toFree?] at hα
  induction τ using BC.Value.induct with
  | lit | var | symbolic => intro α hα; simp [BC.Value.lifetimes] at hα
  | bot => intro α hα; simp [BC.Value.lifetimes] at hα
  | tuple τs ih =>
      simp only [BC.Value.AllFrozen] at h
      intro α hα
      simp only [BC.Value.lifetimes] at hα
      obtain hα | ⟨τ, hτ, hατ⟩ := BC.Values.mem_foldl_lifetimes_iff.mp hα
      · simp at hα
      · exact ih τ hτ (h τ hτ) α hατ
  | mutBorrow a p c ihp ihc =>
      simp only [BC.Value.AllFrozen] at h
      intro α hα
      simp only [BC.Value.lifetimes, Finset.mem_union] at hα
      rcases hα with (hα | hα) | hα
      · exact hopt h.1 α hα
      · exact ihp h.2.1 α hα
      · exact ihc h.2.2 α hα
  | shrBorrow a t ih | mutLoan a t ih | shrLoan a t ih =>
      simp only [BC.Value.AllFrozen] at h
      intro α hα
      simp only [BC.Value.lifetimes, Finset.mem_union] at hα
      rcases hα with hα | hα
      · exact hopt h.1 α hα
      · exact ih h.2 α hα
  | resLoan a p c b f ihp ihc ihf =>
      simp only [BC.Value.AllFrozen] at h
      intro α hα
      simp only [BC.Value.lifetimes, Finset.mem_union] at hα
      rcases hα with (((hα | hα) | hα) | hα) | hα
      · exact hopt h.1 α hα
      · exact ihp h.2.2.1 α hα
      · exact ihc h.2.2.2.1 α hα
      · exact hopt h.2.1 α hα
      · exact ihf h.2.2.2.2 α hα
  | resBorrow a p b f ihp ihf =>
      simp only [BC.Value.AllFrozen] at h
      intro α hα
      simp only [BC.Value.lifetimes, Finset.mem_union] at hα
      rcases hα with ((hα | hα) | hα) | hα
      · exact hopt h.1 α hα
      · exact ihp h.2.2.1 α hα
      · exact hopt h.2.1 α hα
      · exact ihf h.2.2.2 α hα
  | box t ih =>
      simp only [BC.Value.AllFrozen] at h
      intro α hα
      simp only [BC.Value.lifetimes] at hα
      exact ih h α hα
  | adt T as τs ih =>
      simp only [BC.Value.AllFrozen] at h
      intro α hα
      simp only [BC.Value.lifetimes, Finset.mem_union] at hα
      rcases hα with hα | hα
      · simp only [List.mem_toFinset, List.mem_flatMap] at hα
        obtain ⟨x, hx, hαx⟩ := hα
        exact hopt (h.1 x hx) α (by simpa [BC.LftVar.freeLifetimes] using hαx)
      · obtain hα | ⟨τ, hτ, hατ⟩ := BC.Values.mem_foldl_lifetimes_iff.mp hα
        · simp at hα
        · exact ih τ hτ (h.2 τ hτ) α hατ
  | cons T n τs υs _ ihυ =>
      simp only [BC.Value.AllFrozen] at h
      intro α hα
      simp only [BC.Value.lifetimes] at hα
      obtain hα | ⟨υ, hυ, hαυ⟩ := BC.Values.mem_foldl_lifetimes_iff.mp hα
      · simp at hα
      · exact ihυ υ hυ (h υ hυ) α hαυ
  | fnPtr n C τs t ihs ih =>
      simp only [BC.Value.AllFrozen] at h
      intro α hα
      simp only [BC.Value.lifetimes, Finset.mem_union] at hα
      rcases hα with (hα | hα) | hα
      · exact h.1 α hα
      · obtain hα | ⟨τ, hτ, hατ⟩ := BC.Values.mem_foldl_lifetimes_iff.mp hα
        · simp at hα
        · exact ihs τ hτ (h.2.1 τ hτ) α hατ
      · exact ih h.2.2 α hα
  | ifThenElse s t₀ t₁ ih₀ ih₁ =>
      simp only [BC.Value.AllFrozen] at h
      intro α hα
      simp only [BC.Value.lifetimes, Finset.mem_union] at hα
      rcases hα with hα | hα
      · exact ih₀ h.1 α hα
      · exact ih₁ h.2 α hα

/-- A closed type whose inspected lifetimes are frozen is valid in the frozen-only
    context. -/
theorem allFrozen_allValid {Γ : BC.LftCtx} (τ : BC.Value) (hfrozen : τ.AllFrozen Γ)
    (hc : τ.Closed) : τ.AllValidLifetimes Γ.frozenOnly :=
  BC.Value.allLive_of_lifetimes τ hc (fun α hα => hfrozen.lifetimes_frozen α hα)

theorem frozenOnly_killOptFree (Γ : BC.LftCtx) :
    killOptFree Γ.frozenOnly = keepFrozen Γ := by
  funext α
  cases α with
  | none => exact ite_self none
  | some a =>
      show (if BC.LftDead Γ.frozenOnly (some a) then none else some a) = _
      by_cases h : a ∈ Γ.frozen
      · have h' : ¬ BC.LftDead Γ.frozenOnly (some a) :=
          fun hd => BC.LftDead.some_iff.mp hd h
        rw [if_neg h', keepFrozen, if_pos h]
      · have h' : BC.LftDead Γ.frozenOnly (some a) := BC.LftDead.some_iff.mpr h
        rw [if_pos h', keepFrozen, if_neg h]

/-- Frozen-only forget constraints survive lifetime-context growth for
    well-formed concretizations, without restricting growth of the frozen set. -/
theorem forget_frozenOnly_mono {D : BC.DeclCtx} {Γ Γ_f : BC.LftCtx}
    {τ : BC.Value} {inside : Bool}
    (hD : D.WellFormed) (hle : Γ.Le Γ_f)
    (hw : τ.WellFormed D BC.TyVarCtx.empty) (hfrozen : τ.AllFrozen Γ)
    (h : BC.Forgettable D BC.TyVarCtx.empty Γ.frozenOnly ∅ inside τ) :
    BC.Forgettable D BC.TyVarCtx.empty Γ_f.frozenOnly ∅ inside τ := by
  /- Through `killOutside`, which is the identity on this frozen type. -/
  have hm : LftMorphism (killOptFree Γ.frozenOnly) Γ.frozenOnly Γ_f.frozenOnly := by
    rw [frozenOnly_killOptFree]
    exact keepFrozen_morphism hle
  have hv := allFrozen_allValid τ hfrozen hw.closed
  have hw' : (τ.killOutside Γ.frozenOnly).WellFormed D BC.TyVarCtx.empty := by
    rw [BC.Value.killOutside_eq_of_valid hv]
    exact hw
  have hf' := forgettable_morphism hD h _ hm hw hw' (BC.KillRel.killOutside Γ.frozenOnly τ)
  rw [Finset.image_empty, BC.Value.killOutside_eq_of_valid hv] at hf'
  exact hf'

end BorrowCheck.LLBCA.FrozenForget

end
