/- Well-formed relational transport through semantic lifetime morphisms. -/
module

public import BorrowCheck.LLBCA.Proofs.Sim.Environment.KillRelEnding
public import BorrowCheck.BC.Proofs.HR.TrivEq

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
  exact h.endLifetimes hD hm.endCtx hwa
    (killRel_endLifetimes hwa hwa' hra) (killRel_endLifetimes hwb hwb' hrb)

/-- The ambient index is transported by the same optional-lifetime map used
    by the relational endpoints. -/
theorem subtype_morphism {D : BC.DeclCtx} (hD : D.WellFormed)
    {Δ : BC.TyVarCtx} {Ξ Γ : BC.LftCtx} {Α : BC.LftSet} {a b : BC.Value}
    (h : BC.Subtype D Δ Γ Α a b) :
    ∀ Γ_f, LftMorphism (killOptFree Ξ) Γ Γ_f →
    ∀ {a' b' : BC.Value}, a.WellFormed D Δ → b.WellFormed D Δ →
      a'.WellFormed D Δ → b'.WellFormed D Δ →
      BC.KillRel Ξ a a' → BC.KillRel Ξ b b' →
      BC.Subtype D Δ Γ_f (Α.image Ξ.killOpt) a' b' := by
  intro Γ_f hm a' b' hwa hwb hwa' hwb' hra hrb
  have he : Ξ.killOpt = BC.endLifetime Ξ := funext (killOpt_eq_endLifetime Ξ)
  simpa only [he] using h.endLifetimesCtx_image hD hm.endCtx hwa
    (killRel_endLifetimes hwa hwa' hra) (killRel_endLifetimes hwb hwb' hrb)

/-- The forgettability projection uses the same checked ending bridge. -/
theorem forgettable_morphism {D : BC.DeclCtx} (hD : D.WellFormed)
    {Δ : BC.TyVarCtx} {Ξ Γ : BC.LftCtx} {Α : BC.LftSet}
    {inside : Bool} {τ : BC.Value} (h : BC.Forgettable D Δ Γ Α inside τ) :
    ∀ Γ_f, LftMorphism (killOptFree Ξ) Γ Γ_f →
    ∀ {σ : BC.Value}, τ.WellFormed D Δ → σ.WellFormed D Δ →
      BC.KillRel Ξ τ σ →
      BC.Forgettable D Δ Γ_f (Α.image Ξ.killOpt) inside σ := by
  intro Γ_f hm σ hwτ hwσ hr
  have he : Ξ.killOpt = BC.endLifetime Ξ := funext (killOpt_eq_endLifetime Ξ)
  simpa only [he] using h.endLifetimesCtx_image hD hm.endCtx hwτ
    (killRel_endLifetimes hwτ hwσ hr)

/-- `sharedSubtype_morphism` under structural well-formedness only. -/
theorem sharedSubtypeRec_morphism {D : BC.DeclCtx} (hD : D.WellFormed)
    {Δ : BC.TyVarCtx} {Ξ Γ : BC.LftCtx} {a b : BC.Value}
    (h : BC.SharedSubtype D Δ Γ a b) :
    ∀ Γ_f, LftMorphism (killOptFree Ξ) Γ Γ_f →
    ∀ {a' b' : BC.Value}, a.WellFormedRec D Δ → b.WellFormedRec D Δ →
      a'.WellFormedRec D Δ → b'.WellFormedRec D Δ →
      BC.KillRel Ξ a a' → BC.KillRel Ξ b b' → a.LCv [] → b.LCv [] →
      BC.SharedSubtype D Δ Γ_f a' b' := by
  intro Γ_f hm a' b' hwa hwb hwa' hwb' hra hrb hla hlb
  exact h.endLifetimesRec hD hm.endCtx hwa
    (killRel_endLifetimesRec hwa hwa' hra) (killRel_endLifetimesRec hwb hwb' hrb) hla hlb

/-- `subtype_morphism` under structural well-formedness only. -/
theorem subtypeRec_morphism {D : BC.DeclCtx} (hD : D.WellFormed)
    {Δ : BC.TyVarCtx} {Ξ Γ : BC.LftCtx} {Α : BC.LftSet} {a b : BC.Value}
    (h : BC.Subtype D Δ Γ Α a b) :
    ∀ Γ_f, LftMorphism (killOptFree Ξ) Γ Γ_f →
    ∀ {a' b' : BC.Value}, a.WellFormedRec D Δ → b.WellFormedRec D Δ →
      a'.WellFormedRec D Δ → b'.WellFormedRec D Δ →
      BC.KillRel Ξ a a' → BC.KillRel Ξ b b' → a.LCv [] → b.LCv [] →
      BC.Subtype D Δ Γ_f (Α.image Ξ.killOpt) a' b' := by
  intro Γ_f hm a' b' hwa hwb hwa' hwb' hra hrb hla hlb
  have he : Ξ.killOpt = BC.endLifetime Ξ := funext (killOpt_eq_endLifetime Ξ)
  simpa only [he] using h.endLifetimesCtx_imageRec hD hm.endCtx hwa
    (killRel_endLifetimesRec hwa hwa' hra) (killRel_endLifetimesRec hwb hwb' hrb) hla hlb

/-- `forgettable_morphism` under structural well-formedness only. -/
theorem forgettableRec_morphism {D : BC.DeclCtx} (hD : D.WellFormed)
    {Δ : BC.TyVarCtx} {Ξ Γ : BC.LftCtx} {Α : BC.LftSet}
    {inside : Bool} {τ : BC.Value} (h : BC.Forgettable D Δ Γ Α inside τ) :
    ∀ Γ_f, LftMorphism (killOptFree Ξ) Γ Γ_f →
    ∀ {σ : BC.Value}, τ.WellFormedRec D Δ → σ.WellFormedRec D Δ →
      BC.KillRel Ξ τ σ → τ.LCv [] →
      BC.Forgettable D Δ Γ_f (Α.image Ξ.killOpt) inside σ := by
  intro Γ_f hm σ hwτ hwσ hr hl
  have he : Ξ.killOpt = BC.endLifetime Ξ := funext (killOpt_eq_endLifetime Ξ)
  simpa only [he] using h.endLifetimesCtx_imageRec hD hm.endCtx hwτ
    (killRel_endLifetimesRec hwτ hwσ hr) hl

private theorem killRels_self {Ξ : BC.LftCtx} {τs : List BC.Value}
    (h : ∀ τ ∈ τs, BC.KillRel Ξ τ τ) : BC.KillRels Ξ τs τs := by
  induction τs with
  | nil => trivial
  | cons τ τs ih =>
      exact ⟨h τ (by simp), ih (fun υ hυ => h υ (by simp [hυ]))⟩

theorem frozenOnly_killOptFree (Γ : BC.LftCtx) :
    killOptFree Γ.frozenOnly = keepFrozen Γ := by
  funext α
  cases α with
  | none => exact ite_self none
  | some a =>
      show (if BC.LftDead Γ.frozenOnly (some (.free a)) then none else some a) = _
      by_cases h : a ∈ Γ.frozen
      · have h' : ¬ BC.LftDead Γ.frozenOnly (some (.free a)) :=
          fun hd => BC.LftDead.some_iff.mp hd h
        rw [if_neg h', keepFrozen, if_pos h]
      · have h' : BC.LftDead Γ.frozenOnly (some (.free a)) := BC.LftDead.some_iff.mpr h
        rw [if_pos h', keepFrozen, if_neg h]

/-- Frozen support fixes observable lifetime positions. The bottom case is
    reflexive shape equality, so no claim is made about its hidden lifetimes. -/
theorem allFrozen_killRel {Γ : BC.LftCtx} {τ : BC.Value}
    (h : τ.AllFrozen Γ) :
    BC.KillRel Γ.frozenOnly τ τ := by
  have hopt : ∀ {α}, BC.LftFrozenOptOrBound Γ α → α = Γ.frozenOnly.killOpt α := by
    intro α hα
    rw [← mapFree_killOptFree, frozenOnly_killOptFree]
    exact (keepFrozen_fixed hα).symm
  have hmap : ∀ {αs : List (Option BC.LftVar)},
      (∀ α ∈ αs, BC.LftFrozenOptOrBound Γ α) → αs = αs.map Γ.frozenOnly.killOpt := by
    intro αs hf
    calc
      αs = αs.map id := by simp
      _ = αs.map Γ.frozenOnly.killOpt :=
        List.map_congr_left (fun α hα => hopt (hf α hα))
  induction τ using BC.Value.induct with
  | lit | var | bot => rfl
  | symbolic s l => exact ⟨rfl, rfl⟩
  | ifThenElse s τ₀ τ₁ ih₀ ih₁ =>
      rw [BC.Value.AllFrozen] at h
      exact ⟨rfl, ih₀ h.1, ih₁ h.2⟩
  | tuple τs ih =>
      rw [BC.Value.AllFrozen] at h
      exact killRels_self (fun τ hτ => ih τ hτ (h τ hτ))
  | fnPtr n C τs τ ihs ih =>
      rw [BC.Value.AllFrozen] at h
      exact ⟨rfl, (BC.endConstraints_eq_self h.1).symm,
        killRels_self (fun τ hτ => ihs τ hτ (h.2.1 τ hτ)), ih h.2.2⟩
  | mutBorrow α τ_p τ_c ihp ihc =>
      rw [BC.Value.AllFrozen] at h
      exact ⟨hopt h.1, ihp h.2.1, ihc h.2.2⟩
  | shrBorrow α τ ih | mutLoan α τ ih | shrLoan α τ ih =>
      rw [BC.Value.AllFrozen] at h
      exact ⟨hopt h.1, ih h.2⟩
  | resLoan α p c β f ihp ihc ihf =>
      simp only [BC.Value.AllFrozen] at h
      exact ⟨hopt h.1, hopt h.2.1, ihp h.2.2.1, ihc h.2.2.2.1,
        ihf h.2.2.2.2⟩
  | resBorrow α p β f ihp ihf =>
      simp only [BC.Value.AllFrozen] at h
      exact ⟨hopt h.1, hopt h.2.1, ihp h.2.2.1, ihf h.2.2.2⟩
  | box τ ih =>
      rw [BC.Value.AllFrozen] at h
      exact ih h
  | adt T αs τs ih =>
      rw [BC.Value.AllFrozen] at h
      exact ⟨rfl, hmap h.1,
        killRels_self (fun τ hτ => ih τ hτ (h.2 τ hτ))⟩
  | cons T n τs υs ihτ ihυ =>
      rw [BC.Value.AllFrozen.eq_def] at h
      exact ⟨rfl, rfl, rfl,
        killRels_self (fun υ hυ => ihυ υ hυ (h υ hυ))⟩

/-- A frozen lifetime, or a bound one under the binders `A`, is valid in the
    frozen-only context. -/
private theorem frozen_validOrBound {Γ : BC.LftCtx} {α : Option BC.LftVar} {A : List Nat}
    (h : BC.LftFrozenOptOrBound Γ α) (hlc : BC.LftVar.LC A α) :
    BC.LftValidOrBound Γ.frozenOnly α A := by
  rcases α with _ | ⟨a | b⟩
  · trivial
  · exact h
  · exact hlc

private theorem values_allValid_of_mem {Γ : BC.LftCtx} {A : List Nat} :
    ∀ {τs : List BC.Value}, (∀ τ ∈ τs, τ.AllValidLifetimes Γ A) →
      BC.Values.AllValidLifetimes Γ τs A
  | [], _ => trivial
  | τ :: τs, h => ⟨h τ (by simp), values_allValid_of_mem (fun υ hυ => h υ (by simp [hυ]))⟩

/-- A locally closed type whose inspected lifetimes are frozen is valid in the
    frozen-only context. -/
theorem allFrozen_allValid {Γ : BC.LftCtx} (τ : BC.Value) :
    ∀ {A : List Nat}, τ.AllFrozen Γ → τ.LC A → τ.AllValidLifetimes Γ.frozenOnly A := by
  induction τ using BC.Value.induct with
  | lit | var | bot | symbolic => intro A _ _; simp only [BC.Value.AllValidLifetimes]
  | ifThenElse s τ₀ τ₁ ih₀ ih₁ =>
      intro A h hlc
      rw [BC.Value.AllFrozen] at h
      simp only [BC.Value.LC] at hlc
      exact ⟨ih₀ h.1 hlc.1, ih₁ h.2 hlc.2⟩
  | tuple τs ih =>
      intro A h hlc
      rw [BC.Value.AllFrozen] at h
      simp only [BC.Value.LC] at hlc
      exact values_allValid_of_mem (fun τ hτ => ih τ hτ (h τ hτ) (BC.Values.LC_iff.mp hlc τ hτ))
  | fnPtr n C τs τ ihs ih =>
      intro A h hlc
      rw [BC.Value.AllFrozen] at h
      simp only [BC.Value.LC] at hlc
      exact ⟨h.1, hlc.1, values_allValid_of_mem
        (fun υ hυ => ihs υ hυ (h.2.1 υ hυ) (BC.Values.LC_iff.mp hlc.2.1 υ hυ)),
        ih h.2.2 hlc.2.2⟩
  | mutBorrow α τ_p τ_c ihp ihc =>
      intro A h hlc
      rw [BC.Value.AllFrozen] at h
      simp only [BC.Value.LC] at hlc
      exact ⟨frozen_validOrBound h.1 hlc.1, ihp h.2.1 hlc.2.1, ihc h.2.2 hlc.2.2⟩
  | shrBorrow α τ ih | mutLoan α τ ih | shrLoan α τ ih =>
      intro A h hlc
      rw [BC.Value.AllFrozen] at h
      simp only [BC.Value.LC] at hlc
      exact ⟨frozen_validOrBound h.1 hlc.1, ih h.2 hlc.2⟩
  | resLoan α p c β f ihp ihc ihf =>
      intro A h hlc
      simp only [BC.Value.AllFrozen] at h
      simp only [BC.Value.LC] at hlc
      exact ⟨frozen_validOrBound h.1 hlc.1, frozen_validOrBound h.2.1 hlc.2.2.2.1,
        ihp h.2.2.1 hlc.2.1, ihc h.2.2.2.1 hlc.2.2.1, ihf h.2.2.2.2 hlc.2.2.2.2⟩
  | resBorrow α p β f ihp ihf =>
      intro A h hlc
      simp only [BC.Value.AllFrozen] at h
      simp only [BC.Value.LC] at hlc
      exact ⟨frozen_validOrBound h.1 hlc.1, frozen_validOrBound h.2.1 hlc.2.2.1,
        ihp h.2.2.1 hlc.2.1, ihf h.2.2.2 hlc.2.2.2⟩
  | box τ ih =>
      intro A h hlc
      rw [BC.Value.AllFrozen] at h
      simp only [BC.Value.LC] at hlc
      exact ih h hlc
  | adt T αs τs ih =>
      intro A h hlc
      rw [BC.Value.AllFrozen] at h
      simp only [BC.Value.LC] at hlc
      exact ⟨fun α hα => frozen_validOrBound (h.1 α hα) (hlc.1 α hα),
        values_allValid_of_mem
          (fun τ hτ => ih τ hτ (h.2 τ hτ) (BC.Values.LC_iff.mp hlc.2 τ hτ))⟩
  | cons T n τs υs _ ihυ =>
      intro A h hlc
      rw [BC.Value.AllFrozen] at h
      simp only [BC.Value.LC] at hlc
      exact values_allValid_of_mem
        (fun υ hυ => ihυ υ hυ (h υ hυ) (BC.Values.LC_iff.mp hlc.2 υ hυ))

/-- Frozen-only forget constraints survive lifetime-context growth for
    well-formed concretizations, without restricting growth of the frozen set. -/
theorem forget_frozenOnly_mono {D : BC.DeclCtx} {Γ Γ_f : BC.LftCtx}
    {τ : BC.Value} {inside : Bool}
    (hD : D.WellFormed) (hle : Γ.Le Γ_f)
    (hw : τ.WellFormed D BC.TyVarCtx.empty) (hfrozen : τ.AllFrozen Γ)
    (h : BC.Forgettable D BC.TyVarCtx.empty Γ.frozenOnly ∅ inside τ) :
    BC.Forgettable D BC.TyVarCtx.empty Γ_f.frozenOnly ∅ inside τ := by
  /- Through `killOutside`, which only changes the layout annotations of this
     frozen type (`TrivEquivalent`). -/
  have hm : LftMorphism (killOptFree Γ.frozenOnly) Γ.frozenOnly Γ_f.frozenOnly := by
    rw [frozenOnly_killOptFree]
    exact keepFrozen_morphism hle
  have hw' := BC.Value.wellFormed_killOutside hD (Γ' := Γ.frozenOnly) hw
  have hf' := forgettable_morphism hD h _ hm hw hw' (BC.KillRel.killOutside Γ.frozenOnly τ)
  rw [Finset.image_empty] at hf'
  exact BC.Forgettable.of_subtypeRecV hD hw.2 hw.1.toLCv
    ((BC.Value.TrivEquivalent.of_killRel τ (BC.KillRel.killOutside Γ.frozenOnly τ)
      (allFrozen_allValid τ hfrozen hw.1) hw.2 hw'.2).subtypeRec hD _ _ ∅ hw.1.toLCv hw.2
      hw'.2).1 hf'

end BorrowCheck.LLBCA.FrozenForget

end
