/- Support-sensitive lifetime transport for frozen concretizations. -/
module

public import BorrowCheck.LLBCA.Proofs.Lifetime
public import BorrowCheck.BC.Proofs.Frozen
public import BorrowCheck.BC.Proofs.Substitution
public import BorrowCheck.LLBCA.Proofs.Sim.Refinement.Constructors.ConstructorViewFrozen

@[expose] public section

namespace BorrowCheck.LLBCA.FrozenForget

/-- A substitution of optional (free) lifetimes together with its semantic
    context action. Keeping the empty lifetime fixed is essential under
    `kill`. -/
structure LftMorphism (σ : Option Lifetime → Option Lifetime)
    (Γ Γ' : BC.LftCtx) : Prop where
  empty : σ none = none
  le : ∀ {α β}, BC.LftLe Γ α β → BC.LftLe Γ' (σ α) (σ β)
  dead : ∀ {α}, BC.LftDead Γ α → BC.LftDead Γ' (σ α)

/-- Morphisms transport the exact context used by a mutable-borrow
    forgettability premise, including when its lifetime maps to empty. -/
theorem LftMorphism.kill
    {σ : Option Lifetime → Option Lifetime} {Γ Γ' : BC.LftCtx}
    (h : LftMorphism σ Γ Γ') (a : Option Lifetime) :
    LftMorphism σ (Γ.kill a) (Γ'.kill (σ a)) := by
  have hkilled : BC.LftDead (Γ'.kill (σ a)) (σ a) := BC.LftDead.killed Γ' (σ a)
  have hdead : ∀ {β}, BC.LftDead (Γ.kill a) β → BC.LftDead (Γ'.kill (σ a)) (σ β) := by
    intro β hd
    cases hd with
    | @mem b hb =>
        by_cases halive : BC.LftLive Γ b
        · have hle := h.le (BC.LftLive.le_of_not_live_kill halive hb)
          exact .leDead hkilled (hle.kill_mono _)
        · exact (h.dead (.mem halive)).kill_mono _
    | empty =>
        rw [h.empty]
        exact .empty
  have hle : ∀ {β γ}, BC.LftLe (Γ.kill a) β γ →
      BC.LftLe (Γ'.kill (σ a)) (σ β) (σ γ) := by
    intro β γ hβγ
    induction hβγ with
    | refl heq =>
        exact .refl (congrArg _ heq)
    | assum hc =>
        exact (h.le (.assum (Γ.kill_constraints_subset _ hc))).kill_mono _
    | trans h₁ h₂ ihab ihbc =>
        exact .trans ihab ihbc
    | deadLe hd =>
        exact .deadLe (hdead hd)
  exact ⟨h.empty, hle, hdead⟩

open scoped Classical

/-- Only old frozen names are retained. Bottom payloads are deliberately not
    mentioned here: a lifetime morphism is not a claim of type equality. -/
noncomputable def keepFrozen (Γ : BC.LftCtx) : Option Lifetime → Option Lifetime
  | none => none
  | some a => if a ∈ Γ.frozen then some a else none

theorem keepFrozen_fixed {Γ : BC.LftCtx} {α : Option Lifetime}
    (h : BC.LftFrozenOpt Γ α) : keepFrozen Γ α = α := by
  rcases α with _ | a
  · exact h.elim
  · change (if a ∈ Γ.frozen then some a else none) = _
    rw [if_pos (show a ∈ Γ.frozen from h)]

/-- The source frozen-only constraints already contain semantic old-context
    order between frozen endpoints. Both endpoints are retained, so their
    images are target frozen-only assumptions, not merely raw Γ_f records. -/
theorem keepFrozen_morphism {Γ Γ_f : BC.LftCtx} (hle : Γ.Le Γ_f) :
    LftMorphism (keepFrozen Γ) Γ.frozenOnly Γ_f.frozenOnly := by
  have hdead : ∀ {α}, BC.LftDead Γ.frozenOnly α →
      BC.LftDead Γ_f.frozenOnly (keepFrozen Γ α) := by
    intro α hd
    cases hd with
    | @mem a ha =>
        change _ ∉ Γ.frozen at ha
        change BC.LftDead _ (if a ∈ Γ.frozen then some a else none)
        rw [if_neg ha]
        exact .empty
    | empty => exact .empty
  have horder : ∀ {α β}, BC.LftLe Γ.frozenOnly α β →
      BC.LftLe Γ_f.frozenOnly (keepFrozen Γ α) (keepFrozen Γ β) := by
    intro α β hαβ
    induction hαβ with
    | refl heq =>
        exact .refl (congrArg _ heq)
    | @assum a b hc =>
        have hc := BorrowCheck.BC.LftCtx.mem_constraints_frozenOnly.mp hc
        change BC.LftLe _ (if a ∈ Γ.frozen then some a else none)
          (if b ∈ Γ.frozen then some b else none)
        rw [if_pos hc.1, if_pos hc.2.1]
        exact .assum (BorrowCheck.BC.LftCtx.mem_constraints_frozenOnly.mpr
          ⟨hle.2.1 a hc.1, hle.2.1 b hc.2.1, hle.2.2 _ _ hc.2.2⟩)
    | trans h₁ h₂ ihab ihbc =>
        exact .trans ihab ihbc
    | deadLe hd =>
        exact .deadLe (hdead hd)
  exact ⟨rfl, horder, hdead⟩

theorem LftMorphism.comp
    {σ : Option Lifetime → Option Lifetime} {Γ Γ' : BC.LftCtx}
    (h : LftMorphism σ Γ Γ') {p : BC.Variance} {α β : Option Lifetime}
    (hcomp : BC.LftComp Γ p α β) :
    BC.LftComp Γ' p (σ α) (σ β) := by
  cases p with
  | covariant => exact h.le hcomp
  | contravariant => exact h.le hcomp
  | invariant => exact ⟨h.le hcomp.1, h.le hcomp.2⟩

/-- Morphisms transport the lifetime condition of the structural ADT forget
    rule, at arguments that the morphism fixes. -/
theorem LftMorphism.adtLftForgettable
    {σ : Option Lifetime → Option Lifetime} {D : BC.DeclCtx} {Γ Γ' : BC.LftCtx}
    {T : String} {αs : List (Option Lifetime)}
    (hm : LftMorphism σ Γ Γ')
    (hfixed : ∀ α ∈ αs, σ α = α)
    (h : BC.AdtLftForgettable D Γ T αs) :
    BC.AdtLftForgettable D Γ' T αs := by
  obtain ⟨T_d, hd, βs, hlen, hcomp, hconstraints⟩ := h
  refine ⟨T_d, hd, βs.map σ, by simpa using hlen, ?_, ?_⟩
  · intro i hi
    have hc := hm.comp (hcomp i hi)
    rw [hfixed _ (List.getElem_mem hi)] at hc
    simpa only [List.getElem_map] using hc
  · intro c hc
    rw [← BC.TypeDecl.lftArg_map hm.empty, ← BC.TypeDecl.lftArg_map hm.empty]
    exact hm.le (hconstraints c hc)

/-- Existential ADT lifetime witnesses may use names outside the old frozen
    set. Lower those witnesses, not the original frozen header arguments. -/
theorem adtLftForgettable
    {D : BC.DeclCtx} {Γ Γ_f : BC.LftCtx} {T : String}
    {αs : List (Option Lifetime)}
    (hle : Γ.Le Γ_f)
    (hfrozen : ∀ α ∈ αs, BC.LftFrozenOpt Γ α)
    (h : BC.AdtLftForgettable D Γ.frozenOnly T αs) :
    BC.AdtLftForgettable D Γ_f.frozenOnly T αs :=
  (keepFrozen_morphism hle).adtLftForgettable
    (fun α hα => keepFrozen_fixed (hfrozen α hα)) h

private theorem frozenOrBound_shift {Γ : BC.LftCtx} {c : Nat} {a : Option BC.LftVar}
    (h : BC.LftFrozenOptOrBound Γ a) :
    BC.LftFrozenOptOrBound Γ (a.map (BC.LftVar.shift c)) := by
  match a with
  | none => exact h
  | some (.free α) => exact h
  | some (.bound ⟨d, i⟩) =>
      simp only [Option.map_some, BC.LftVar.shift]
      split
      · trivial
      · trivial

private theorem allFrozen_shiftLft {Γ : BC.LftCtx} (τ : BC.Value) :
    ∀ c, τ.AllFrozen Γ → (τ.shiftLft c).AllFrozen Γ := by
  induction τ using BC.Value.induct with
  | lit l => intro _ h; simpa only [BC.Value.shiftLft] using h
  | var a => intro _ h; simpa only [BC.Value.shiftLft] using h
  | symbolic s l => intro _ h; simpa only [BC.Value.shiftLft] using h
  | bot τ ih =>
      intro _ _
      simp only [BC.Value.shiftLft, BC.Value.AllFrozen]
  | box τ ih =>
      intro c h
      simp only [BC.Value.shiftLft, BC.Value.AllFrozen] at h ⊢
      exact ih c h
  | ifThenElse s τ₀ τ₁ ih₀ ih₁ =>
      intro c h
      simp only [BC.Value.shiftLft, BC.Value.AllFrozen] at h ⊢
      exact ⟨ih₀ c h.1, ih₁ c h.2⟩
  | tuple τs ih =>
      intro c h
      simp only [BC.Value.shiftLft, BC.Value.AllFrozen, List.mem_map] at h ⊢
      rintro _ ⟨τ, hτ, rfl⟩
      exact ih τ hτ c (h τ hτ)
  | mutBorrow α τ_p τ_c ihp ihc =>
      intro c h
      simp only [BC.Value.shiftLft, BC.Value.AllFrozen] at h ⊢
      exact ⟨frozenOrBound_shift h.1, ihp c h.2.1, ihc c h.2.2⟩
  | shrBorrow α τ ih =>
      intro c h
      simp only [BC.Value.shiftLft, BC.Value.AllFrozen] at h ⊢
      exact ⟨frozenOrBound_shift h.1, ih c h.2⟩
  | mutLoan α τ ih =>
      intro c h
      simp only [BC.Value.shiftLft, BC.Value.AllFrozen] at h ⊢
      exact ⟨frozenOrBound_shift h.1, ih c h.2⟩
  | shrLoan α τ ih =>
      intro c h
      simp only [BC.Value.shiftLft, BC.Value.AllFrozen] at h ⊢
      exact ⟨frozenOrBound_shift h.1, ih c h.2⟩
  | resLoan α τ_p τ_c β τ_f ihp ihc ihf =>
      intro c h
      simp only [BC.Value.shiftLft, BC.Value.AllFrozen] at h ⊢
      exact ⟨frozenOrBound_shift h.1, frozenOrBound_shift h.2.1, ihp c h.2.2.1,
        ihc c h.2.2.2.1, ihf c h.2.2.2.2⟩
  | resBorrow α τ_p β τ_f ihp ihf =>
      intro c h
      simp only [BC.Value.shiftLft, BC.Value.AllFrozen] at h ⊢
      exact ⟨frozenOrBound_shift h.1, frozenOrBound_shift h.2.1, ihp c h.2.2.1,
        ihf c h.2.2.2⟩
  | adt T αs τs ih =>
      intro c h
      simp only [BC.Value.shiftLft, BC.Value.AllFrozen, List.mem_map] at h ⊢
      refine ⟨?_, ?_⟩
      · rintro _ ⟨α, hα, rfl⟩
        exact frozenOrBound_shift (h.1 α hα)
      · rintro _ ⟨τ, hτ, rfl⟩
        exact ih τ hτ c (h.2 τ hτ)
  | cons T n τs υs iht ihv =>
      intro c h
      simp only [BC.Value.shiftLft, BC.Value.AllFrozen, List.mem_map] at h ⊢
      rintro _ ⟨υ, hυ, rfl⟩
      exact ihv υ hυ c (h υ hυ)
  | fnPtr n C τs τ ihs ih =>
      intro c h
      simp only [BC.Value.shiftLft, BC.Value.AllFrozen, List.mem_map,
        BC.LftVarConstraint.lifetimes_shift] at h ⊢
      refine ⟨h.1, ?_, ih (c + 1) h.2.2⟩
      rintro _ ⟨τ', hτ', rfl⟩
      exact ihs τ' hτ' (c + 1) (h.2.1 τ' hτ')

private theorem frozen_substLftVar {Γ : BC.LftCtx} {T_d : BC.TypeDecl}
    {αs : List (Option BC.LftVar)} {α : Option BC.LftVar}
    (hnone : α ≠ none)
    (hlft : ∀ a ∈ BC.LftVar.freeLifetimes α,
      BC.LftFrozenOptOrBound Γ (T_d.lftArg αs a)) :
    BC.LftFrozenOptOrBound Γ (T_d.substLftVar αs α) := by
  match α with
  | none => exact (hnone rfl).elim
  | some (.bound b) => trivial
  | some (.free a) => exact hlft a (by simp)

private theorem frozen_substLftVars {Γ : BC.LftCtx} {T_d : BC.TypeDecl}
    {αs βs : List (Option BC.LftVar)}
    (hnone : ∀ β ∈ βs, β ≠ none)
    (hlft : ∀ b ∈ (βs.flatMap (fun β => (BC.LftVar.toFree? β).toList)).toFinset,
      BC.LftFrozenOptOrBound Γ (T_d.lftArg αs b)) :
    ∀ β ∈ βs.map (T_d.substLftVar αs), BC.LftFrozenOptOrBound Γ β := by
  intro β hβ
  obtain ⟨b, hb, rfl⟩ := List.mem_map.mp hβ
  refine frozen_substLftVar (hnone b hb) (fun a ha => hlft a ?_)
  simp only [List.mem_toFinset, List.mem_flatMap]
  exact ⟨b, hb, by simpa [BC.LftVar.freeLifetimes] using ha⟩

/-- The free lifetimes of instantiated constraints are frozen when every
    substituted binder is frozen (or bound). -/
private theorem frozen_substConstraints {Γ : BC.LftCtx} {T_d : BC.TypeDecl}
    {αs : List (Option BC.LftVar)} {C : List BC.LftVarConstraint}
    (hlft : ∀ a ∈ BC.LftVarConstraint.lifetimes C,
      BC.LftFrozenOptOrBound Γ (T_d.lftArg αs a)) :
    ∀ α ∈ BC.LftVarConstraint.lifetimes (T_d.substConstraints αs C), α ∈ Γ.frozen := by
  have hend : ∀ e : Option BC.LftVar,
      (∀ a ∈ BC.LftVar.freeLifetimes e, BC.LftFrozenOptOrBound Γ (T_d.lftArg αs a)) →
      ∀ α ∈ BC.LftVar.freeLifetimes (T_d.substLftVar αs e), α ∈ Γ.frozen := by
    intro e he α hα
    match e with
    | none => simp [BC.TypeDecl.substLftVar] at hα
    | some (.bound b) => simp [BC.TypeDecl.substLftVar] at hα
    | some (.free a) =>
        have hfa := he a (by simp)
        simp only [BC.TypeDecl.substLftVar, BC.LftVar.mem_freeLifetimes] at hα
        rw [hα] at hfa
        exact hfa
  intro α hα
  obtain ⟨c', hc', hα⟩ := BC.LftVarConstraint.mem_lifetimes_iff.mp hα
  obtain ⟨c, hc, rfl⟩ := List.mem_map.mp hc'
  rcases hα with hα | hα
  · exact hend c.shorter (fun a ha => hlft a
      (BC.LftVarConstraint.mem_lifetimes_iff.mpr ⟨c, hc, .inl ha⟩)) α hα
  · exact hend c.longer (fun a ha => hlft a
      (BC.LftVarConstraint.mem_lifetimes_iff.mpr ⟨c, hc, .inr ha⟩)) α hα

/-- Field instantiation introduces no non-frozen lifetime when declared fields
    contain no empty lifetimes and every substituted binder is frozen. -/
private theorem allFrozen_substDecl {Γ : BC.LftCtx} {T_d : BC.TypeDecl}
    {αs : List (Option BC.LftVar)} {τs : List BC.Value} {ρ : BC.Value}
    (hnone : ρ.noEmptyLifetime)
    (hlft : ∀ a ∈ ρ.allLifetimes, BC.LftFrozenOptOrBound Γ (T_d.lftArg αs a))
    (hty : ∀ τ ∈ τs, τ.AllFrozen Γ) :
    (ρ.substDecl T_d αs τs).AllFrozen Γ := by
  cases ρ with
  | lit l => simp only [BC.Value.substDecl, BC.Value.AllFrozen]
  | symbolic s l => simp only [BC.Value.substDecl, BC.Value.AllFrozen]
  | ifThenElse s τ₀ τ₁ =>
      simp only [BC.Value.substDecl, BC.Value.AllFrozen,
        BC.Value.noEmptyLifetime, BC.Value.allLifetimes] at hnone hlft ⊢
      exact ⟨allFrozen_substDecl hnone.1
        (fun a ha => hlft a (Finset.mem_union_left _ ha)) hty,
        allFrozen_substDecl hnone.2
          (fun a ha => hlft a (Finset.mem_union_right _ ha)) hty⟩
  | var x =>
      cases hi : T_d.typeVars.findIdx? (fun b => b.name = x) with
      | none =>
          simp only [BC.Value.substDecl, BC.TypeDecl.tyArg, hi, Option.getD_none,
            BC.Value.AllFrozen]
      | some i =>
          cases hg : τs[i]? with
          | none =>
              simp only [BC.Value.substDecl, BC.TypeDecl.tyArg, hi, hg, Option.getD_none,
                BC.Value.AllFrozen]
          | some τ =>
              simpa only [BC.Value.substDecl, BC.TypeDecl.tyArg, hi, hg, Option.getD_some]
                using hty τ (List.mem_of_getElem? hg)
  | tuple σs =>
      simp only [BC.Value.substDecl, BC.Value.AllFrozen,
        BC.Value.noEmptyLifetime, BC.Value.allLifetimes] at hnone hlft ⊢
      intro η hη
      obtain ⟨σ, hσ, rfl⟩ := List.mem_map.mp hη
      have hsize := List.sizeOf_lt_of_mem hσ
      exact allFrozen_substDecl (hnone σ hσ)
        (fun a ha => hlft a (BC.Values.mem_foldl_allLifetimes hσ ha)) hty
  | mutBorrow β σ_p σ_c =>
      simp only [BC.Value.substDecl, BC.Value.AllFrozen,
        BC.Value.noEmptyLifetime, BC.Value.allLifetimes, Finset.mem_union] at hnone hlft ⊢
      exact ⟨frozen_substLftVar hnone.1 (fun a ha => hlft a (.inl (.inl ha))),
        allFrozen_substDecl hnone.2.1 (fun a ha => hlft a (.inl (.inr ha))) hty,
        allFrozen_substDecl hnone.2.2 (fun a ha => hlft a (.inr ha)) hty⟩
  | shrBorrow β σ | mutLoan β σ | shrLoan β σ =>
      simp only [BC.Value.substDecl, BC.Value.AllFrozen,
        BC.Value.noEmptyLifetime, BC.Value.allLifetimes, Finset.mem_union] at hnone hlft ⊢
      exact ⟨frozen_substLftVar hnone.1 (fun a ha => hlft a (.inl ha)),
        allFrozen_substDecl hnone.2 (fun a ha => hlft a (.inr ha)) hty⟩
  | box σ =>
      simp only [BC.Value.substDecl, BC.Value.AllFrozen,
        BC.Value.noEmptyLifetime, BC.Value.allLifetimes] at hnone hlft ⊢
      exact allFrozen_substDecl hnone hlft hty
  | resLoan α σ_p σ_c β σ_f =>
      simp only [BC.Value.noEmptyLifetime] at hnone
      simp only [BC.Value.substDecl, BC.Value.AllFrozen]
      refine ⟨frozen_substLftVar hnone.1 ?_, frozen_substLftVar hnone.2.1 ?_,
        allFrozen_substDecl hnone.2.2.1 ?_ hty,
        allFrozen_substDecl hnone.2.2.2.1 ?_ hty,
        allFrozen_substDecl hnone.2.2.2.2 ?_ hty⟩
      · exact fun a ha => hlft a (by simp [BC.Value.allLifetimes, ha])
      · exact fun a ha => hlft a (by simp [BC.Value.allLifetimes, ha])
      · exact fun a ha => hlft a (by simp [BC.Value.allLifetimes, ha])
      · exact fun a ha => hlft a (by simp [BC.Value.allLifetimes, ha])
      · exact fun a ha => hlft a (by simp [BC.Value.allLifetimes, ha])
  | resBorrow α σ_p β σ_f =>
      simp only [BC.Value.noEmptyLifetime] at hnone
      simp only [BC.Value.substDecl, BC.Value.AllFrozen]
      refine ⟨frozen_substLftVar hnone.1 ?_, frozen_substLftVar hnone.2.1 ?_,
        allFrozen_substDecl hnone.2.2.1 ?_ hty,
        allFrozen_substDecl hnone.2.2.2 ?_ hty⟩
      · exact fun a ha => hlft a (by simp [BC.Value.allLifetimes, ha])
      · exact fun a ha => hlft a (by simp [BC.Value.allLifetimes, ha])
      · exact fun a ha => hlft a (by simp [BC.Value.allLifetimes, ha])
      · exact fun a ha => hlft a (by simp [BC.Value.allLifetimes, ha])
  | adt U βs σs =>
      simp only [BC.Value.substDecl, BC.Value.AllFrozen,
        BC.Value.noEmptyLifetime, BC.Value.allLifetimes, Finset.mem_union] at hnone hlft ⊢
      refine ⟨frozen_substLftVars hnone.1 (fun a ha => hlft a (.inl ha)), ?_⟩
      intro η hη
      obtain ⟨σ, hσ, rfl⟩ := List.mem_map.mp hη
      have hsize := List.sizeOf_lt_of_mem hσ
      exact allFrozen_substDecl (hnone.2 σ hσ)
        (fun a ha => hlft a (.inr (BC.Values.mem_foldl_allLifetimes hσ ha))) hty
  | cons U c σs υs =>
      simp only [BC.Value.substDecl, BC.Value.AllFrozen,
        BC.Value.noEmptyLifetime, BC.Value.allLifetimes, Finset.mem_union] at hnone hlft ⊢
      intro η hη
      obtain ⟨υ, hυ, rfl⟩ := List.mem_map.mp hη
      have hsize := List.sizeOf_lt_of_mem hυ
      exact allFrozen_substDecl (hnone.2 υ hυ)
        (fun a ha => hlft a (.inr (BC.Values.mem_foldl_allLifetimes hυ ha))) hty
  | bot σ => simp only [BC.Value.substDecl, BC.Value.AllFrozen]
  | fnPtr m C σs σ =>
      have hlft' : ∀ a ∈ (BC.Value.fnPtr m C σs σ).allLifetimes,
          BC.LftFrozenOptOrBound Γ
            (T_d.lftArg (αs.map (·.map (BC.LftVar.shift 0))) a) := by
        intro a ha
        rw [← BC.TypeDecl.lftArg_map rfl]
        exact frozenOrBound_shift (hlft a ha)
      have hty' : ∀ τ ∈ τs.map (BC.Value.shiftLft 0), τ.AllFrozen Γ := by
        intro τ hτ
        obtain ⟨τ₀, hτ₀, rfl⟩ := List.mem_map.mp hτ
        exact allFrozen_shiftLft τ₀ 0 (hty τ₀ hτ₀)
      simp only [BC.Value.noEmptyLifetime] at hnone
      simp only [BC.Value.substDecl, BC.Value.AllFrozen]
      refine ⟨frozen_substConstraints (fun a ha => hlft' a ?_), fun η hη => ?_, ?_⟩
      · simp only [BC.Value.allLifetimes, Finset.mem_union]
        exact .inl (.inl ha)
      · obtain ⟨υ, hυ, rfl⟩ := List.mem_map.mp hη
        have hsize := List.sizeOf_lt_of_mem hυ
        exact allFrozen_substDecl (hnone.2.1 υ hυ)
          (fun a ha => hlft' a (by
            simp only [BC.Value.allLifetimes, Finset.mem_union]
            exact .inl (.inr (BC.Values.mem_foldl_allLifetimes hυ ha)))) hty'
      · exact allFrozen_substDecl hnone.2.2 (fun a ha => hlft' a (by
          simp only [BC.Value.allLifetimes, Finset.mem_union]
          exact .inr ha)) hty'
termination_by sizeOf ρ
decreasing_by
  all_goals
    remove_invImage_assumptions
    subst_vars
    simp_wf <;> omega

/-- Declaration consistency supplies exactly the lifetime support needed by
    the structural ADT forget rule. No well-formedness of type arguments or
    of their bottom metadata is assumed. -/
theorem fields_allFrozen
    {D : BC.DeclCtx} {Γ : BC.LftCtx} {T : String} {T_d : BC.TypeDecl}
    {αs γs : List (Option Lifetime)} {τs : List BC.Value} {n : Nat}
    (hD : D.WellFormed) (hd : D.HasTypeDecl T T_d)
    (hn : n < T_d.constructors.length) (hex : T_d.ctorExists n = [])
    (hlen : T_d.lifetimes.length = αs.length)
    (hfrozen : (BC.Value.adt T (αs.map BC.LftVar.ofOpt) τs).AllFrozen Γ)
    {ρ : BC.Value} (hρ : ρ ∈ T_d.fieldTypes n αs τs γs) :
    ρ.AllFrozen Γ := by
  simp only [BC.Value.AllFrozen] at hfrozen
  rw [BC.TypeDecl.fieldTypes_of_ctorExists_nil hex] at hρ
  obtain ⟨υ, hυ, rfl⟩ := List.mem_map.mp hρ
  have hbound := ((hD.consistent hd).1 _ (BC.TypeDecl.ctor_mem hn) _ hυ).1
  have hnone := (hD.consistent hd).2.1 _ (BC.TypeDecl.ctor_mem hn) _ hυ
  exact allFrozen_substDecl hnone
    (fun a ha => hfrozen.1 _ (T_d.lftArg_mem
      (by simpa [show (T_d.ctor n).exists = [] from hex] using hbound ha) (by simpa using hlen)))
    hfrozen.2

/-- A sufficient subtyping transport obligation. All outer forget
    constructors, including structurally unfolded ADTs, reduce to it.
    It is quantified over checking contexts because nested reserved loans
    recursively kill frozen lifetimes before checking their future guards.
    This predicate does not assert that the obligation has been proved. -/
def SubtypeTransport (D : BC.DeclCtx) (Γ : BC.LftCtx) : Prop :=
  ∀ {K K' : BC.LftCtx}, LftMorphism (keepFrozen Γ) K K' →
  ∀ {α : Option Lifetime} {τ_c τ_p : BC.Value},
    BC.LftFrozenOpt Γ α →
    τ_c.AllFrozen Γ → τ_p.AllFrozen Γ →
    BC.Forgettable D BC.TyVarCtx.empty K ∅ true τ_c →
    BC.Forgettable D BC.TyVarCtx.empty K' ∅ true τ_c →
    BC.Subtype D BC.TyVarCtx.empty (K.kill α) ∅ τ_c τ_p →
    BC.Subtype D BC.TyVarCtx.empty (K'.kill α) ∅ τ_c τ_p

/-- Constructor-by-constructor reduction to the precise mutable-borrow
    subtype obligation. This is a conditional support theorem, not the
    completed loop transport theorem. -/
theorem forget_of_subtypeTransport
    {D : BC.DeclCtx} {Γ Γ_f : BC.LftCtx} {τ : BC.Value} {inside : Bool}
    (hD : D.WellFormed) (hle : Γ.Le Γ_f)
    (hsub : SubtypeTransport D Γ)
    (h : BC.Forgettable D BC.TyVarCtx.empty Γ.frozenOnly ∅ inside τ)
    (hfrozen : τ.AllFrozen Γ) :
    BC.Forgettable D BC.TyVarCtx.empty Γ_f.frozenOnly ∅ inside τ := by
  /- The index is either irrelevant (`inside = true`) or made of lifetimes that
     `keepFrozen Γ` fixes. -/
  have key : ∀ {K : BC.LftCtx} {Α : BC.LftSet} {inside : Bool} {τ : BC.Value},
      BC.Forgettable D BC.TyVarCtx.empty K Α inside τ →
      ∀ K', LftMorphism (keepFrozen Γ) K K' →
        (inside = true ∨ ∀ a ∈ Α, keepFrozen Γ a = a) → τ.AllFrozen Γ →
        BC.Forgettable D BC.TyVarCtx.empty K' Α inside τ := by
    intro K Α inside τ h
    apply BC.Forgettable.recSub (t := h)
      (motive_1 := fun _ _ _ _ _ => True)
      (motive_2 := fun _ _ _ _ _ => True)
      (motive_3 := fun Γ₀ Α inside τ _ =>
        ∀ K', LftMorphism (keepFrozen Γ) Γ₀ K' →
          (inside = true ∨ ∀ a ∈ Α, keepFrozen Γ a = a) → τ.AllFrozen Γ →
          BC.Forgettable D BC.TyVarCtx.empty K' Α inside τ)
    case refl | transRule | mutBorrow | shrBorrow | mutLoan | shrLoan
      | shrLoanSubsumed | box | tuple | bot
      | mutLoanDeadLeft | shrLoanDeadLeft | mutLoanRight | mutLoanSame | shrLoanRight
      | adt | cons | consAdt | adtStruct | resLoan | resBorrow | resLoanActivate
      | resBorrowActivate | resLoanDeadRight | resBorrowRight | covariant | contravariant | invariant
      | literalValue | symbolicElim | symbolicSubtype | ifThenElse | fnPtr =>
        intros; trivial
    case fFnPtr =>
        intros
        exact .fnPtr (by assumption)
    case fVar =>
        intros
        rename_i hc K' hm hΑ hf
        exact hc.elim
    case fBox =>
        intro K Α inside v τ hv ht ih K' hm hΑ hf
        subst v
        simp only [BC.Value.AllFrozen] at hf
        exact .box rfl (ih K' hm (.inl rfl) hf)
    case fTuple =>
        intro K Α inside v ts hv ht ih K' hm hΑ hf
        subst v
        simp only [BC.Value.AllFrozen] at hf
        exact .tuple rfl (fun i hi => ih i hi K' hm hΑ (hf _ (List.getElem_mem hi)))
    case fLit =>
        intros
        exact .lit (by assumption)
    case fMutBorrow =>
        intro K Α inside v α p c hv hc hf ihc ihf K' hm hΑ hall
        subst v
        simp only [BC.Value.AllFrozen, BC.LftVar.monadLift_eq_ofOpt,
          BC.LftFrozenOptOrBound_ofOpt] at hall
        have hfc := (ihf K' hm (.inl rfl) hall.2.2).change_alpha_inside (Α' := ∅)
        exact .mutBorrow rfl (hsub hm hall.1 hall.2.2 hall.2.1 hf.change_alpha_inside hfc hc)
          hfc.change_alpha_inside
    case fShrBorrow =>
        intros
        exact .shrBorrow (by assumption)
    case fMutLoan =>
        intro K Α inside v α τ hv hf ha ih K' hm hΑ hall
        subst v
        simp only [BC.Value.AllFrozen, BC.LftVar.monadLift_eq_ofOpt,
          BC.LftFrozenOptOrBound_ofOpt] at hall
        refine .mutLoan rfl (ih K' hm hΑ hall.2) ?_
        rcases ha with hi | hd
        · exact .inl hi
        · exact .inr (by simpa only [keepFrozen_fixed hall.1] using hm.dead hd)
    case fShrLoan =>
        intro K Α inside v α τ hv hf ha ih K' hm hΑ hall
        subst v
        simp only [BC.Value.AllFrozen, BC.LftVar.monadLift_eq_ofOpt,
          BC.LftFrozenOptOrBound_ofOpt] at hall
        have hΑ' : inside = true ∨ ∀ a ∈ insert α Α, keepFrozen Γ a = a := by
          refine hΑ.imp_right fun hfix a ha => ?_
          rcases Finset.mem_insert.mp ha with rfl | ha
          · exact keepFrozen_fixed hall.1
          · exact hfix a ha
        refine .shrLoan rfl (ih K' hm hΑ' hall.2) ?_
        rcases ha with hi | hd | ⟨β, hβ, hleβ⟩
        · exact .inl hi
        · exact .inr (.inl (by simpa only [keepFrozen_fixed hall.1] using hm.dead hd))
        · rcases hΑ with hi | hfix
          · exact .inl hi
          · exact .inr (.inr ⟨β, hβ, by
              simpa only [keepFrozen_fixed hall.1, hfix β hβ] using hm.le hleβ⟩)
    case fResLoan =>
        intro K Α inside v α β p c f hv hmb hfl ihmb ihfl K' hm hΑ hall
        subst v
        simp only [BC.Value.AllFrozen] at hall
        exact .resLoan rfl
          (ihmb K' hm hΑ (by
            simp only [BC.Value.AllFrozen]
            exact ⟨hall.1, hall.2.2.1, hall.2.2.2.1⟩))
          (ihfl K' hm hΑ (by
            simp only [BC.Value.AllFrozen]
            exact ⟨hall.2.1, hall.2.2.2.2⟩))
    case fResBorrow =>
        intro K Α inside v α β p f hv hf ih K' hm hΑ hall
        subst v
        simp only [BC.Value.AllFrozen] at hall
        exact .resBorrow rfl (ih K' hm hΑ (by
          simp only [BC.Value.AllFrozen]
          exact ⟨hall.2.1, hall.2.2.2, hall.2.2.1⟩))
    case fAdt =>
        intro K Α inside v T Td as ts hv hd hlenA hlenT hlft hargs ih K' hm hΑ hall
        subst v
        simp only [BC.Value.AllFrozen] at hall
        have hlf : BC.AdtLftForgettable D K' T as :=
          hm.adtLftForgettable (fun α hα => keepFrozen_fixed (by
            simpa using hall.1 _ (List.mem_map_of_mem hα))) hlft
        exact .adt rfl hd hlenA hlenT hlf
          (fun j hj hs => ih j hj hs K' hm (.inr fun a ha => absurd ha (Finset.notMem_empty a))
            (hall.2 _ (List.getElem_mem hj)))
    case fCons =>
        intro K Α inside v T Td n ts vs hv hd hlenT hn hlenV hf ih K' hm hΑ hall
        subst v
        simp only [BC.Value.AllFrozen] at hall
        exact .cons rfl hd hlenT hn hlenV
          (fun i hi => ih i hi K' hm hΑ (hall _ (List.getElem_mem hi)))
    case fStruct =>
        intro K Α inside v T Td as ts fs hv hd hlenA hlenT hn hex hfs hf ih K' hm hΑ hall
        subst v; subst fs
        exact .struct rfl hd hlenA hlenT hn hex rfl (fun i hi =>
          ih i hi K' hm hΑ
            (fields_allFrozen hD hd (by omega) hex hlenA hall (List.getElem_mem hi)))
    case fBot =>
        intros
        exact .bot (by assumption)
    case fSymbolic =>
        intros
        exact .symbolic (by assumption)
    case fIfThenElse =>
        intro K Α inside v τ₀ τ₁ s hv h₀ h₁ ih₀ ih₁ K' hm hΑ hall
        subst v
        simp only [BC.Value.AllFrozen] at hall
        exact .ifThenElse rfl (ih₀ K' hm hΑ hall.1) (ih₁ K' hm hΑ hall.2)
  exact key h Γ_f.frozenOnly (keepFrozen_morphism hle)
    (.inr fun a ha => absurd ha (Finset.notMem_empty a)) hfrozen

end BorrowCheck.LLBCA.FrozenForget

end
