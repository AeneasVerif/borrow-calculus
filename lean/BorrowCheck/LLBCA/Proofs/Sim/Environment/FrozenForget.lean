/- Support-sensitive lifetime transport for frozen concretizations. -/
module

public import BorrowCheck.LLBCA.Proofs.Lifetime
public import BorrowCheck.BC.Proofs.Frozen
public import BorrowCheck.BC.Proofs.Substitution
public import BorrowCheck.LLBCA.Proofs.Sim.Refinement.Constructors.ConstructorViewFrozen
public import BorrowCheck.BC.Proofs.Basic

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
    LftMorphism σ (Γ.killOpt a) (Γ'.killOpt (σ a)) := by
  have hkilled : BC.LftDead (Γ'.killOpt (σ a)) (σ a) := BC.LftDead.killed Γ' (σ a)
  have hdead : ∀ {β}, BC.LftDead (Γ.killOpt a) β → BC.LftDead (Γ'.killOpt (σ a)) (σ β) := by
    intro β hd
    cases hd with
    | @dead b hβ hb =>
        subst hβ
        by_cases halive : BC.LftLive Γ b
        · have hle := h.le (BC.LftLive.le_of_not_live_kill halive hb)
          exact .leDead hkilled (hle.kill_mono _)
        · exact (h.dead (.dead rfl halive)).kill_mono _
    | emptyDead hβ =>
        subst hβ
        rw [h.empty]
        exact .emptyDead rfl
  have hle : ∀ {β γ}, BC.LftLe (Γ.killOpt a) β γ →
      BC.LftLe (Γ'.killOpt (σ a)) (σ β) (σ γ) := by
    intro β γ hβγ
    induction hβγ with
    | refl heq =>
        exact .reflOld (congrArg _ heq)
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
    | @dead a hα ha =>
        subst hα
        change _ ∉ Γ.frozen at ha
        change BC.LftDead _ (if a ∈ Γ.frozen then some a else none)
        rw [if_neg ha]
        exact .emptyDead rfl
    | emptyDead hα =>
        subst hα
        exact .emptyDead rfl
  have horder : ∀ {α β}, BC.LftLe Γ.frozenOnly α β →
      BC.LftLe Γ_f.frozenOnly (keepFrozen Γ α) (keepFrozen Γ β) := by
    intro α β hαβ
    induction hαβ with
    | refl heq =>
        exact .reflOld (congrArg _ heq)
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
  obtain ⟨T_d, hd, hconstraints⟩ := BC.AdtLftForgettable.iff.mp h
  have hmap : αs.map σ = αs := (List.map_congr_left hfixed).trans (List.map_id αs)
  refine BC.AdtLftForgettable.iff.mpr ⟨T_d, hd, fun c hc => ?_⟩
  have hle := hm.le (hconstraints c hc)
  rw [BC.TypeDecl.lftArg_map hm.empty, BC.TypeDecl.lftArg_map hm.empty, hmap] at hle
  exact hle

/-- The ADT lifetime condition at frozen arguments survives lowering to a
    weaker frozen-only context. -/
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

private theorem allFrozen_shiftLft {Γ : BC.LftCtx} (τ : BC.Ty) :
    ∀ c, τ.AllFrozen Γ → (τ.shiftLft c).AllFrozen Γ := by
  induction τ using BC.Ty.induct with
  | lit l => intro _ h; simpa only [BC.Ty.shiftLft] using h
  | var a => intro _ h; simpa only [BC.Ty.shiftLft] using h
  | symbolic s l => intro _ h; simpa only [BC.Ty.shiftLft] using h
  | bot τ ih =>
      intro _ _
      simp only [BC.Ty.shiftLft, BC.Ty.AllFrozen]
  | box τ ih =>
      intro c h
      simp only [BC.Ty.shiftLft, BC.Ty.AllFrozen] at h ⊢
      exact ih c h
  | ifThenElse s τ₀ τ₁ ih₀ ih₁ =>
      intro c h
      simp only [BC.Ty.shiftLft, BC.Ty.AllFrozen] at h ⊢
      exact ⟨ih₀ c h.1, ih₁ c h.2⟩
  | tuple τs ih =>
      intro c h
      simp only [BC.Ty.shiftLft, BC.Ty.AllFrozen, List.mem_map] at h ⊢
      rintro _ ⟨τ, hτ, rfl⟩
      exact ih τ hτ c (h τ hτ)
  | mutBorrow α τ_p τ_c ihp ihc =>
      intro c h
      simp only [BC.Ty.shiftLft, BC.Ty.AllFrozen] at h ⊢
      exact ⟨frozenOrBound_shift h.1, ihp c h.2.1, ihc c h.2.2⟩
  | shrBorrow α τ ih =>
      intro c h
      simp only [BC.Ty.shiftLft, BC.Ty.AllFrozen] at h ⊢
      exact ⟨frozenOrBound_shift h.1, ih c h.2⟩
  | mutLoan α τ ih =>
      intro c h
      simp only [BC.Ty.shiftLft, BC.Ty.AllFrozen] at h ⊢
      exact ⟨frozenOrBound_shift h.1, ih c h.2⟩
  | shrLoan α τ ih =>
      intro c h
      simp only [BC.Ty.shiftLft, BC.Ty.AllFrozen] at h ⊢
      exact ⟨frozenOrBound_shift h.1, ih c h.2⟩
  | resLoan α τ_p τ_c β τ_f ihp ihc ihf =>
      intro c h
      simp only [BC.Ty.shiftLft, BC.Ty.AllFrozen] at h ⊢
      exact ⟨frozenOrBound_shift h.1, frozenOrBound_shift h.2.1, ihp c h.2.2.1,
        ihc c h.2.2.2.1, ihf c h.2.2.2.2⟩
  | resBorrow α τ_p β τ_f ihp ihf =>
      intro c h
      simp only [BC.Ty.shiftLft, BC.Ty.AllFrozen] at h ⊢
      exact ⟨frozenOrBound_shift h.1, frozenOrBound_shift h.2.1, ihp c h.2.2.1,
        ihf c h.2.2.2⟩
  | adt T αs τs ih =>
      intro c h
      simp only [BC.Ty.shiftLft, BC.Ty.AllFrozen, List.mem_map] at h ⊢
      refine ⟨?_, ?_⟩
      · rintro _ ⟨α, hα, rfl⟩
        exact frozenOrBound_shift (h.1 α hα)
      · rintro _ ⟨τ, hτ, rfl⟩
        exact ih τ hτ c (h.2 τ hτ)
  | cons T n τs υs iht ihv =>
      intro c h
      simp only [BC.Ty.shiftLft, BC.Ty.AllFrozen, List.mem_map] at h ⊢
      rintro _ ⟨υ, hυ, rfl⟩
      exact ihv υ hυ c (h υ hυ)
  | fnPtr n C τs τ ihs ih =>
      intro c h
      simp only [BC.Ty.shiftLft, BC.Ty.AllFrozen, List.mem_map,
        BC.LftVarConstraint.lifetimes_shift] at h ⊢
      refine ⟨h.1, ?_, ih (c + 1) h.2.2⟩
      rintro _ ⟨τ', hτ', rfl⟩
      exact ihs τ' hτ' (c + 1) (h.2.1 τ' hτ')
  | variants T τs V _ ihV =>
      intro c h
      rw [BC.Ty.shiftLft_variants]
      simp only [BC.Ty.AllFrozen] at h ⊢
      exact BC.Variants.forall_map_optMap_of (fun υs hυs υ hυ hf => ihV υs hυs υ hυ c hf) h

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
    {αs : List (Option BC.LftVar)} {τs : List BC.Ty} {ρ : BC.Ty}
    (hnone : ρ.noEmptyLifetime)
    (hlft : ∀ a ∈ ρ.lifetimes, BC.LftFrozenOptOrBound Γ (T_d.lftArg αs a))
    (hty : ∀ τ ∈ τs, τ.AllFrozen Γ) :
    (ρ.substDecl T_d αs τs).AllFrozen Γ := by
  cases ρ with
  | lit l => simp only [BC.Ty.substDecl, BC.Ty.AllFrozen]
  | symbolic s l => simp only [BC.Ty.substDecl, BC.Ty.AllFrozen]
  | ifThenElse s τ₀ τ₁ =>
      simp only [BC.Ty.substDecl, BC.Ty.AllFrozen,
        BC.Ty.noEmptyLifetime, BC.Ty.lifetimes] at hnone hlft ⊢
      exact ⟨allFrozen_substDecl hnone.1
        (fun a ha => hlft a (Finset.mem_union_left _ ha)) hty,
        allFrozen_substDecl hnone.2
          (fun a ha => hlft a (Finset.mem_union_right _ ha)) hty⟩
  | var x =>
      cases hi : T_d.typeVars.findIdx? (fun b => b.name = x) with
      | none =>
          simp only [BC.Ty.substDecl, BC.TypeDecl.tyArg, hi, Option.getD_none,
            BC.Ty.AllFrozen]
      | some i =>
          cases hg : τs[i]? with
          | none =>
              simp only [BC.Ty.substDecl, BC.TypeDecl.tyArg, hi, hg, Option.getD_none,
                BC.Ty.AllFrozen]
          | some τ =>
              simpa only [BC.Ty.substDecl, BC.TypeDecl.tyArg, hi, hg, Option.getD_some]
                using hty τ (List.mem_of_getElem? hg)
  | tuple σs =>
      simp only [BC.Ty.substDecl, BC.Ty.AllFrozen,
        BC.Ty.noEmptyLifetime, BC.Ty.lifetimes] at hnone hlft ⊢
      intro η hη
      obtain ⟨σ, hσ, rfl⟩ := List.mem_map.mp hη
      have hsize := List.sizeOf_lt_of_mem hσ
      exact allFrozen_substDecl (hnone σ hσ)
        (fun a ha => hlft a (BC.Tys.mem_foldl_lifetimes hσ ha)) hty
  | mutBorrow β σ_p σ_c =>
      simp only [BC.Ty.substDecl, BC.Ty.AllFrozen,
        BC.Ty.noEmptyLifetime, BC.Ty.lifetimes, Finset.mem_union] at hnone hlft ⊢
      exact ⟨frozen_substLftVar hnone.1 (fun a ha => hlft a (.inl (.inl ha))),
        allFrozen_substDecl hnone.2.1 (fun a ha => hlft a (.inl (.inr ha))) hty,
        allFrozen_substDecl hnone.2.2 (fun a ha => hlft a (.inr ha)) hty⟩
  | shrBorrow β σ | mutLoan β σ | shrLoan β σ =>
      simp only [BC.Ty.substDecl, BC.Ty.AllFrozen,
        BC.Ty.noEmptyLifetime, BC.Ty.lifetimes, Finset.mem_union] at hnone hlft ⊢
      exact ⟨frozen_substLftVar hnone.1 (fun a ha => hlft a (.inl ha)),
        allFrozen_substDecl hnone.2 (fun a ha => hlft a (.inr ha)) hty⟩
  | box σ =>
      simp only [BC.Ty.substDecl, BC.Ty.AllFrozen,
        BC.Ty.noEmptyLifetime, BC.Ty.lifetimes] at hnone hlft ⊢
      exact allFrozen_substDecl hnone hlft hty
  | resLoan α σ_p σ_c β σ_f =>
      simp only [BC.Ty.noEmptyLifetime] at hnone
      simp only [BC.Ty.substDecl, BC.Ty.AllFrozen]
      refine ⟨frozen_substLftVar hnone.1 ?_, frozen_substLftVar hnone.2.1 ?_,
        allFrozen_substDecl hnone.2.2.1 ?_ hty,
        allFrozen_substDecl hnone.2.2.2.1 ?_ hty,
        allFrozen_substDecl hnone.2.2.2.2 ?_ hty⟩
      · exact fun a ha => hlft a (by simp [BC.Ty.lifetimes, ha])
      · exact fun a ha => hlft a (by simp [BC.Ty.lifetimes, ha])
      · exact fun a ha => hlft a (by simp [BC.Ty.lifetimes, ha])
      · exact fun a ha => hlft a (by simp [BC.Ty.lifetimes, ha])
      · exact fun a ha => hlft a (by simp [BC.Ty.lifetimes, ha])
  | resBorrow α σ_p β σ_f =>
      simp only [BC.Ty.noEmptyLifetime] at hnone
      simp only [BC.Ty.substDecl, BC.Ty.AllFrozen]
      refine ⟨frozen_substLftVar hnone.1 ?_, frozen_substLftVar hnone.2.1 ?_,
        allFrozen_substDecl hnone.2.2.1 ?_ hty,
        allFrozen_substDecl hnone.2.2.2 ?_ hty⟩
      · exact fun a ha => hlft a (by simp [BC.Ty.lifetimes, ha])
      · exact fun a ha => hlft a (by simp [BC.Ty.lifetimes, ha])
      · exact fun a ha => hlft a (by simp [BC.Ty.lifetimes, ha])
      · exact fun a ha => hlft a (by simp [BC.Ty.lifetimes, ha])
  | adt U βs σs =>
      simp only [BC.Ty.substDecl, BC.Ty.AllFrozen,
        BC.Ty.noEmptyLifetime, BC.Ty.lifetimes, Finset.mem_union] at hnone hlft ⊢
      refine ⟨frozen_substLftVars hnone.1 (fun a ha => hlft a (.inl ha)), ?_⟩
      intro η hη
      obtain ⟨σ, hσ, rfl⟩ := List.mem_map.mp hη
      have hsize := List.sizeOf_lt_of_mem hσ
      exact allFrozen_substDecl (hnone.2 σ hσ)
        (fun a ha => hlft a (.inr (BC.Tys.mem_foldl_lifetimes hσ ha))) hty
  | cons U c σs υs =>
      simp only [BC.Ty.substDecl, BC.Ty.AllFrozen,
        BC.Ty.noEmptyLifetime, BC.Ty.lifetimes] at hnone hlft ⊢
      intro η hη
      obtain ⟨υ, hυ, rfl⟩ := List.mem_map.mp hη
      have hsize := List.sizeOf_lt_of_mem hυ
      exact allFrozen_substDecl (hnone.2 υ hυ)
        (fun a ha => hlft a (BC.Tys.mem_foldl_lifetimes hυ ha)) hty
  | bot σ => simp only [BC.Ty.substDecl, BC.Ty.AllFrozen]
  | fnPtr m C σs σ =>
      have hlft' : ∀ a ∈ (BC.Ty.fnPtr m C σs σ).lifetimes,
          BC.LftFrozenOptOrBound Γ
            (T_d.lftArg (αs.map (·.map (BC.LftVar.shift 0))) a) := by
        intro a ha
        rw [← BC.TypeDecl.lftArg_map rfl]
        exact frozenOrBound_shift (hlft a ha)
      have hty' : ∀ τ ∈ τs.map (BC.Ty.shiftLft 0), τ.AllFrozen Γ := by
        intro τ hτ
        obtain ⟨τ₀, hτ₀, rfl⟩ := List.mem_map.mp hτ
        exact allFrozen_shiftLft τ₀ 0 (hty τ₀ hτ₀)
      simp only [BC.Ty.noEmptyLifetime] at hnone
      simp only [BC.Ty.substDecl, BC.Ty.AllFrozen]
      refine ⟨frozen_substConstraints (fun a ha => hlft' a ?_), fun η hη => ?_, ?_⟩
      · simp only [BC.Ty.lifetimes, Finset.mem_union]
        exact .inl (.inl ha)
      · obtain ⟨υ, hυ, rfl⟩ := List.mem_map.mp hη
        have hsize := List.sizeOf_lt_of_mem hυ
        exact allFrozen_substDecl (hnone.2.1 υ hυ)
          (fun a ha => hlft' a (by
            simp only [BC.Ty.lifetimes, Finset.mem_union]
            exact .inl (.inr (BC.Tys.mem_foldl_lifetimes hυ ha)))) hty'
      · exact allFrozen_substDecl hnone.2.2 (fun a ha => hlft' a (by
          simp only [BC.Ty.lifetimes, Finset.mem_union]
          exact .inr ha)) hty'
  | variants U σs V =>
      simp only [BC.Ty.noEmptyLifetime] at hnone
      rw [BC.Ty.substDecl_variants]
      simp only [BC.Ty.AllFrozen]
      intro υs' hυs' υ' hυ'
      obtain ⟨υs, hυs, rfl⟩ := BC.Variants.some_mem_map_optMap.mp hυs'
      obtain ⟨υ, hυ, rfl⟩ := List.mem_map.mp hυ'
      have hsize := List.sizeOf_lt_of_mem hυ
      have hsizeV : sizeOf υs < sizeOf V := by
        have := List.sizeOf_lt_of_mem hυs
        simp only [Option.some.sizeOf_spec] at this
        omega
      exact allFrozen_substDecl (hnone.2 υs hυs υ hυ)
        (fun a ha => hlft a (BC.Ty.mem_lifetimes_variants.mpr ⟨υs, hυs, υ, hυ, ha⟩)) hty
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
    {αs : List (Option Lifetime)} {τs : List BC.Ty} {n : Nat}
    (hD : D.WellFormed) (hd : D.HasTypeDecl T T_d)
    (hn : n < T_d.constructors.length)
    (hlen : T_d.lifetimes.length = αs.length) (hex : T_d.ctorExists n = [])
    (hfrozen : (BC.Ty.adt T (αs.map BC.LftVar.ofOpt) τs).AllFrozen Γ)
    {ρ : BC.Ty} (hρ : ρ ∈ T_d.fieldTypes n αs τs) :
    ρ.AllFrozen Γ := by
  simp only [BC.Ty.AllFrozen] at hfrozen
  rw [BC.TypeDecl.fieldTypes_eq_substDecl] at hρ
  obtain ⟨υ, hυ, rfl⟩ := List.mem_map.mp hρ
  have hbound : υ.lifetimes ⊆ T_d.boundLifetimes := by
    have h := ((hD.consistent hd).1 _ (BC.TypeDecl.ctor_mem hn) _ hυ).1
    rwa [show (T_d.ctor n).exists = [] from hex, List.toFinset_nil,
      Finset.union_empty] at h
  have hnone := (hD.consistent hd).2.2.1 _ (BC.TypeDecl.ctor_mem hn) _ hυ
  exact allFrozen_substDecl hnone
    (fun a ha => hfrozen.1 _ (T_d.lftArg_mem (hbound ha) (by simpa using hlen))) hfrozen.2

end BorrowCheck.LLBCA.FrozenForget

end
