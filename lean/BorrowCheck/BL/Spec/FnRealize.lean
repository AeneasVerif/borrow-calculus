module

public import BorrowCheck.BL.Spec.FnServeOpen
public import BorrowCheck.BL.Spec.FnReading

@[expose] public section

set_option linter.unusedSectionVars false
set_option linter.concreteInstances false

/-! The realisation of the type variables (`CodesOk`, §70 as revised): readings are renamed apart, chosen for
    finitely many variables, read for a substituted type, and kept by the substitution of a call. -/

namespace BorrowCheck.BL

open BorrowCheck.BC FromBC

theorem Subst.ofParams_tyVars_of {P : Ty → Prop} {ls : List Lifetime} {vs : List String}
    {αs : List (Option Lifetime)} {τs : List Ty} (hv : ∀ a, P (.var a)) (hτ : ∀ τ ∈ τs, P τ) (a : String) :
    P ((Subst.ofParams ls vs αs τs).tyVars a) := by
  simp only [Subst.ofParams]
  split
  · rename_i j _
    cases h : τs[j]? with
    | none => exact hv a
    | some τ => exact hτ τ (List.mem_of_getElem? h)
  · exact hv a

theorem Ty.symbolicIds_subst_empty : ∀ τ : Ty, ∀ σ : Subst, τ.symbolicIds = ∅ →
    (∀ a, (σ.tyVars a).symbolicIds = ∅) → (τ.subst σ).symbolicIds = ∅ := by
  apply Ty.induct
  case lit => intros; simp [Ty.subst, Ty.symbolicIds]
  case var => intro a σ _ hσ; simp only [Ty.subst]; exact hσ a
  case symbolic => intros; simp_all [Ty.symbolicIds]
  case ifThenElse => intros; simp_all [Ty.symbolicIds]
  case bot => intros; simp [Ty.subst, Ty.symbolicIds]
  case mutBorrow =>
    intro _ _ _ ih₁ ih₂ σ hs hσ; simp only [Ty.symbolicIds, Finset.union_eq_empty] at hs
    simp only [Ty.subst, Ty.symbolicIds, ih₁ σ hs.1 hσ, ih₂ σ hs.2 hσ, Finset.union_empty]
  case mutLoan | shrBorrow | shrLoan =>
    intro _ _ ih σ hs hσ; simp only [Ty.symbolicIds] at hs; simp only [Ty.subst, Ty.symbolicIds, ih σ hs hσ]
  case box => intro _ ih σ hs hσ; simp only [Ty.symbolicIds] at hs; simp only [Ty.subst, Ty.symbolicIds, ih σ hs hσ]
  case resBorrow =>
    intro _ _ _ _ ih₁ ih₂ σ hs hσ; simp only [Ty.symbolicIds, Finset.union_eq_empty] at hs
    simp only [Ty.subst, Ty.symbolicIds, ih₁ σ hs.1 hσ, ih₂ σ hs.2 hσ, Finset.union_empty]
  case resLoan =>
    intro _ _ _ _ _ ih₁ ih₂ ih₃ σ hs hσ; simp only [Ty.symbolicIds, Finset.union_eq_empty] at hs
    simp only [Ty.subst, Ty.symbolicIds, ih₁ σ hs.1.1 hσ, ih₂ σ hs.1.2 hσ, ih₃ σ hs.2 hσ, Finset.union_empty]
  case tuple =>
    intro τs ih σ hs hσ; simp only [Ty.symbolicIds] at hs
    have hs' := ((Tys.foldl_symbolicIds_eq_empty τs ∅).1 hs).2
    simp only [Ty.subst, Ty.symbolicIds]
    refine (Tys.foldl_symbolicIds_eq_empty _ ∅).2 ⟨rfl, fun τ hτ => ?_⟩
    obtain ⟨τ₀, h₀, rfl⟩ := List.mem_map.1 hτ
    exact ih τ₀ h₀ σ (hs' τ₀ h₀) hσ
  case adt =>
    intro _ _ τs ih σ hs hσ; simp only [Ty.symbolicIds] at hs
    have hs' := ((Tys.foldl_symbolicIds_eq_empty τs ∅).1 hs).2
    simp only [Ty.subst, Ty.symbolicIds]
    refine (Tys.foldl_symbolicIds_eq_empty _ ∅).2 ⟨rfl, fun τ hτ => ?_⟩
    obtain ⟨τ₀, h₀, rfl⟩ := List.mem_map.1 hτ
    exact ih τ₀ h₀ σ (hs' τ₀ h₀) hσ
  case cons =>
    intro _ _ τs υs _ ih σ hs hσ; simp only [Ty.symbolicIds] at hs
    have hs' := ((Tys.foldl_symbolicIds_eq_empty υs ∅).1 hs).2
    simp only [Ty.subst, Ty.symbolicIds]
    refine (Tys.foldl_symbolicIds_eq_empty _ ∅).2 ⟨rfl, fun τ hτ => ?_⟩
    obtain ⟨τ₀, h₀, rfl⟩ := List.mem_map.1 hτ
    exact ih τ₀ h₀ σ (hs' τ₀ h₀) hσ
  case fnPtr =>
    intro _ _ τs τ ihs ih σ hs hσ; simp only [Ty.symbolicIds, Finset.union_eq_empty] at hs
    have hs' := ((Tys.foldl_symbolicIds_eq_empty τs ∅).1 hs.1).2
    have hσ' : ∀ a, (σ.shift.tyVars a).symbolicIds = ∅ := fun a => by
      simp only [Subst.shift, Ty.symbolicIds_shiftLft, hσ a]
    simp only [Ty.subst, Ty.symbolicIds, ih σ.shift hs.2 hσ', Finset.union_empty]
    refine (Tys.foldl_symbolicIds_eq_empty _ ∅).2 ⟨rfl, fun τ' hτ' => ?_⟩
    obtain ⟨τ₀, h₀, rfl⟩ := List.mem_map.1 hτ'
    exact ihs τ₀ h₀ σ.shift (hs' τ₀ h₀) hσ'
  case variants =>
    intro T τs V _ ihV σ hs hσ
    rw [Ty.subst_variants]
    refine Finset.eq_empty_iff_forall_notMem.mpr fun x hx => ?_
    obtain ⟨υs', hυs', υ', hυ', hx⟩ := Ty.mem_symbolicIds_variants.mp hx
    obtain ⟨υs, hυs, rfl⟩ := Variants.some_mem_map_optMap.mp hυs'
    obtain ⟨υ, hυ, rfl⟩ := List.mem_map.mp hυ'
    have hsυ : υ.symbolicIds = ∅ := Finset.eq_empty_iff_forall_notMem.mpr fun y hy => by
      have : y ∈ (Ty.variants T τs V).symbolicIds := Ty.mem_symbolicIds_variants.mpr ⟨υs, hυs, υ, hυ, hy⟩
      simp [hs] at this
    rw [ihV υs hυs υ hυ σ hsυ hσ] at hx
    exact Finset.notMem_empty x hx

theorem LftVar.slot_live {Γ : LftCtx} {α : Option LftVar}
    (h : (match α with | some (.bound _) => True | α => LftLiveOpt Γ (LftVar.toFree? α)))
    : ∀ x ∈ LftVar.slot α, LftLiveOpt Γ x := by
  rcases α with _ | ⟨β⟩ | ⟨n⟩ <;> simp_all [LftVar.slot]

/-- The slots of a type whose lifetimes are live are live (`∅` included: it is not live). -/
theorem Ty.slots_live {Γ : LftCtx} : ∀ τ : Ty, τ.LiveLifetimes Γ → ∀ x ∈ τ.slots, LftLiveOpt Γ x := by
  apply Ty.induct
  case lit | var | symbolic => intros; simp_all [Ty.slots]
  case bot => intros; simp_all [Ty.slots]
  case mutBorrow =>
    intro α _ _ ih₁ ih₂ h x hx
    simp only [Ty.LiveLifetimes, Ty.allLifetimes] at h
    simp only [Ty.slots, List.mem_append] at hx
    rcases hx with (hx | hx) | hx
    · exact LftVar.slot_live h.1 x hx
    · exact ih₁ h.2.1 x hx
    · exact ih₂ h.2.2 x hx
  case mutLoan | shrBorrow | shrLoan =>
    intro α _ ih h x hx
    simp only [Ty.LiveLifetimes, Ty.allLifetimes] at h
    simp only [Ty.slots, List.mem_append] at hx
    rcases hx with hx | hx
    · exact LftVar.slot_live h.1 x hx
    · exact ih h.2 x hx
  case box =>
    intro _ ih h x hx; simp only [Ty.LiveLifetimes, Ty.allLifetimes] at h; simp only [Ty.slots] at hx; exact ih h x hx
  case resBorrow =>
    intro α _ β _ ih₁ ih₂ h x hx
    simp only [Ty.LiveLifetimes, Ty.allLifetimes] at h
    simp only [Ty.slots, List.mem_append] at hx
    rcases hx with ((hx | hx) | hx) | hx
    · exact LftVar.slot_live h.1 x hx
    · exact ih₁ h.2.1 x hx
    · exact LftVar.slot_live h.2.2.1 x hx
    · exact ih₂ h.2.2.2 x hx
  case resLoan =>
    intro α _ _ β _ ih₁ ih₂ ih₃ h x hx
    simp only [Ty.LiveLifetimes, Ty.allLifetimes] at h
    simp only [Ty.slots, List.mem_append] at hx
    rcases hx with (((hx | hx) | hx) | hx) | hx
    · exact LftVar.slot_live h.1 x hx
    · exact ih₁ h.2.1 x hx
    · exact ih₂ h.2.2.1 x hx
    · exact LftVar.slot_live h.2.2.2.1 x hx
    · exact ih₃ h.2.2.2.2 x hx
  case tuple =>
    intro τs ih h x hx
    simp only [Ty.LiveLifetimes, Ty.allLifetimes] at h
    simp only [Ty.slots, Tys.slots_eq, List.mem_flatMap] at hx
    obtain ⟨τ, hτ, hx⟩ := hx
    exact ih τ hτ (h τ hτ) x hx
  case adt =>
    intro _ αs τs ih h x hx
    simp only [Ty.LiveLifetimes, Ty.allLifetimes] at h
    simp only [Ty.slots, Tys.slots_eq, List.mem_append, List.mem_flatMap] at hx
    rcases hx with ⟨α, hα, hx⟩ | ⟨τ, hτ, hx⟩
    · exact LftVar.slot_live (h.1 α hα) x hx
    · exact ih τ hτ (h.2 τ hτ) x hx
  case cons =>
    intro _ _ _ υs _ ih h x hx
    simp only [Ty.LiveLifetimes, Ty.allLifetimes] at h
    simp only [Ty.slots, Tys.slots_eq, List.mem_flatMap] at hx
    obtain ⟨τ, hτ, hx⟩ := hx
    exact ih τ hτ (h τ hτ) x hx
  case fnPtr =>
    intro _ C τs τ ihs ih h x hx
    simp only [Ty.LiveLifetimes, Ty.allLifetimes] at h
    simp only [Ty.slots, Tys.slots_eq, List.mem_append, List.mem_flatMap, LftVarConstraint.slots] at hx
    rcases hx with (⟨c, hc, hx | hx⟩ | ⟨τ', hτ', hx⟩) | hx
    · exact LftVar.slot_live (h.1 c hc).1 x hx
    · exact LftVar.slot_live (h.1 c hc).2 x hx
    · exact ihs τ' hτ' (h.2.1 τ' hτ') x hx
    · exact ih h.2.2 x hx
  case ifThenElse =>
    intro _ _ _ ih₀ ih₁ h x hx
    simp only [Ty.LiveLifetimes, Ty.allLifetimes] at h
    simp only [Ty.slots, List.mem_append] at hx
    rcases hx with hx | hx
    · exact ih₀ h.1 x hx
    · exact ih₁ h.2 x hx
  case variants =>
    intro _ _ V _ ihV h x hx
    simp only [Ty.LiveLifetimes, Ty.allLifetimes] at h
    simp only [Ty.slots, Variants.slots_eq, List.mem_flatMap] at hx
    obtain ⟨υs?, hυs?, υ, hυ, hx⟩ := hx
    cases υs? with
    | none => simp at hυ
    | some υs =>
        simp only [Option.getD_some] at hυ
        exact ihV υs hυs? υ hυ (h υs hυs? υ hυ) x hx

/-- A property of every atom of a type's code: of each slot's atom and of each variable's atoms. -/
theorem Ty.atomsIn_forall {X : Type*} {P : X → Prop} {f : Option Lifetime → X} {va : String → List X} (τ : Ty)
    (hs : ∀ x ∈ τ.slots, P (f x)) (hv : ∀ a ∈ τ.allTypeVars, ∀ b ∈ va a, P b) : ∀ b ∈ τ.atomsIn f va, P b := by
  classical
  intro b hb
  have e1 := Ty.atomsIn_map (fun b => decide (P b)) f va τ
  have e2 := Ty.atomsIn_map (fun _ => true) f va τ
  have e3 : τ.atomsIn ((fun b => decide (P b)) ∘ f) (fun a => (va a).map fun b => decide (P b)) =
      τ.atomsIn ((fun _ => true) ∘ f) (fun a => (va a).map fun _ => true) :=
    Ty.atomsIn_congr τ (fun x hx => by simp [hs x hx]) (fun a ha => List.map_congr_left fun c hc => by simp [hv a ha c hc])
  rw [e1, e2] at e3
  have h' : ∀ y ∈ (τ.atomsIn f va).map (fun b => decide (P b)), y = true := by rw [e3]; simp
  simpa using h' _ (List.mem_map_of_mem hb)

theorem LftVar.slot_of_mem_freeLifetimes {α : Option LftVar} {x : Lifetime} (h : x ∈ LftVar.freeLifetimes α) :
    some x ∈ LftVar.slot α := by
  rcases α with _ | (y | b) <;> simp_all [LftVar.slot, LftVar.toFree?, LftVar.freeLifetimes]

/-- Every lifetime of a type sits at one of its slots. -/
theorem Ty.slot_of_mem_lifetimes : ∀ (τ : Ty) {x : Lifetime}, x ∈ τ.lifetimes → some x ∈ τ.slots := by
  apply Ty.induct
  case lit | var | symbolic | bot => intros; simp_all [Ty.lifetimes]
  case mutBorrow =>
    intro α _ _ ih₁ ih₂ x h
    simp only [Ty.lifetimes, Finset.mem_union] at h
    simp only [Ty.slots, List.mem_append]
    rcases h with (h | h) | h
    exacts [.inl (.inl (LftVar.slot_of_mem_freeLifetimes h)), .inl (.inr (ih₁ h)), .inr (ih₂ h)]
  case mutLoan | shrBorrow | shrLoan =>
    intro α _ ih x h
    simp only [Ty.lifetimes, Finset.mem_union] at h
    simp only [Ty.slots, List.mem_append]
    rcases h with h | h
    exacts [.inl (LftVar.slot_of_mem_freeLifetimes h), .inr (ih h)]
  case box => intro _ ih x h; simp only [Ty.lifetimes] at h; simp only [Ty.slots]; exact ih h
  case resBorrow =>
    intro α _ β _ ih₁ ih₂ x h
    simp only [Ty.lifetimes, Finset.mem_union] at h
    simp only [Ty.slots, List.mem_append]
    rcases h with ((h | h) | h) | h
    exacts [.inl (.inl (.inl (LftVar.slot_of_mem_freeLifetimes h))), .inl (.inl (.inr (ih₁ h))),
      .inl (.inr (LftVar.slot_of_mem_freeLifetimes h)), .inr (ih₂ h)]
  case resLoan =>
    intro α _ _ β _ ih₁ ih₂ ih₃ x h
    simp only [Ty.lifetimes, Finset.mem_union] at h
    simp only [Ty.slots, List.mem_append]
    rcases h with (((h | h) | h) | h) | h
    exacts [.inl (.inl (.inl (.inl (LftVar.slot_of_mem_freeLifetimes h)))), .inl (.inl (.inl (.inr (ih₁ h)))),
      .inl (.inl (.inr (ih₂ h))), .inl (.inr (LftVar.slot_of_mem_freeLifetimes h)), .inr (ih₃ h)]
  case ifThenElse =>
    intro _ _ _ ih₁ ih₂ x h
    simp only [Ty.lifetimes, Finset.mem_union] at h
    simp only [Ty.slots, List.mem_append]
    rcases h with h | h
    exacts [.inl (ih₁ h), .inr (ih₂ h)]
  case tuple =>
    intro τs ih x h
    simp only [Ty.lifetimes] at h
    obtain h | ⟨τ, hτ, h⟩ := Tys.mem_foldl_union_iff.1 h
    · simp at h
    · simp only [Ty.slots, Tys.slots_eq, List.mem_flatMap]; exact ⟨τ, hτ, ih τ hτ h⟩
  case adt =>
    intro _ αs τs ih x h
    simp only [Ty.lifetimes, Finset.mem_union] at h
    simp only [Ty.slots, Tys.slots_eq, List.mem_append, List.mem_flatMap]
    rcases h with h | h
    · obtain ⟨α, hα, h⟩ := List.mem_flatMap.1 (List.mem_toFinset.1 h)
      exact .inl ⟨α, hα, LftVar.slot_of_mem_freeLifetimes (by simpa [LftVar.freeLifetimes] using h)⟩
    · obtain h | ⟨τ, hτ, h⟩ := Tys.mem_foldl_union_iff.1 h
      · simp at h
      · exact .inr ⟨τ, hτ, ih τ hτ h⟩
  case cons =>
    intro _ _ _ υs _ ih x h
    simp only [Ty.lifetimes] at h
    obtain h | ⟨τ, hτ, h⟩ := Tys.mem_foldl_union_iff.1 h
    · simp at h
    · simp only [Ty.slots, Tys.slots_eq, List.mem_flatMap]; exact ⟨τ, hτ, ih τ hτ h⟩
  case fnPtr =>
    intro _ C τs τ ihs ih x h
    simp only [Ty.lifetimes, Finset.mem_union] at h
    simp only [Ty.slots, Tys.slots_eq, List.mem_append, List.mem_flatMap, LftVarConstraint.slots]
    rcases h with (h | h) | h
    · obtain ⟨c, hc, h | h⟩ := LftVarConstraint.mem_lifetimes_iff.1 h
      · exact .inl (.inl ⟨c, hc, .inl (LftVar.slot_of_mem_freeLifetimes h)⟩)
      · exact .inl (.inl ⟨c, hc, .inr (LftVar.slot_of_mem_freeLifetimes h)⟩)
    · obtain h | ⟨τ', hτ', h⟩ := Tys.mem_foldl_union_iff.1 h
      · simp at h
      · exact .inl (.inr ⟨τ', hτ', ihs τ' hτ' h⟩)
    · exact .inr (ih h)
  case variants =>
    intro _ _ V _ ihV x h
    obtain ⟨υs, hυs, υ, hυ, hx⟩ := Ty.mem_lifetimes_variants.mp h
    simp only [Ty.slots, Variants.slots_eq, List.mem_flatMap]
    exact ⟨some υs, hυs, υ, hυ, ihV υs hυs υ hυ hx⟩

theorem Ty.allLifetimes_resolveIte {P : Option LftVar → Prop} (s : SymbolicId → Literal.Ty → Literal.Val) :
    ∀ τ : Ty, τ.allLifetimes P → (τ.resolveIte s).allLifetimes P := by
  apply Ty.induct
  case ifThenElse =>
    intro _ _ _ ih₀ ih₁ h
    simp only [Ty.resolveIte, Ty.allLifetimes] at h ⊢
    split
    · exact ih₀ h.1
    · exact ih₁ h.2
  case tuple => intro τs ih h; simp only [Ty.resolveIte, Ty.allLifetimes, List.mem_map] at h ⊢; rintro _ ⟨τ, hτ, rfl⟩; exact ih τ hτ (h τ hτ)
  case adt => intro _ _ τs ih h; simp only [Ty.resolveIte, Ty.allLifetimes, List.mem_map] at h ⊢; exact ⟨h.1, by rintro _ ⟨τ, hτ, rfl⟩; exact ih τ hτ (h.2 τ hτ)⟩
  case cons => intro _ _ _ υs _ ih h; simp only [Ty.resolveIte, Ty.allLifetimes, List.mem_map] at h ⊢; rintro _ ⟨τ, hτ, rfl⟩; exact ih τ hτ (h τ hτ)
  case fnPtr =>
    intro _ _ τs τ ihs ih h
    simp only [Ty.resolveIte, Ty.allLifetimes, List.mem_map] at h ⊢
    exact ⟨h.1, by rintro _ ⟨τ', hτ', rfl⟩; exact ihs τ' hτ' (h.2.1 τ' hτ'), ih h.2.2⟩
  case variants =>
    intro _ _ V _ ihV h
    rw [Ty.resolveIte_variants]
    simp only [Ty.allLifetimes] at h ⊢
    intro υs' hυs' υ' hυ'
    obtain ⟨υs, hυs, rfl⟩ := Variants.some_mem_map_optMap.mp hυs'
    obtain ⟨υ, hυ, rfl⟩ := List.mem_map.mp hυ'
    exact ihV υs hυs υ hυ (h υs hυs υ hυ)
  all_goals intros; simp_all [Ty.resolveIte, Ty.allLifetimes]

theorem Ty.LiveLifetimes.resolveIte {Γ : LftCtx} {τ : Ty} (s : SymbolicId → Literal.Ty → Literal.Val)
    (h : τ.LiveLifetimes Γ) : (τ.resolveIte s).LiveLifetimes Γ :=
  Ty.allLifetimes_resolveIte s τ h

theorem Ty.subst_inst_eq_substTy (ns : List Lifetime) (vs : List String) (θs : List Ty)
    (hθ : ∀ t ∈ θs, t.Closed) (T : Ty) (hT : ∀ x ∈ T.fullLifetimes, x ∈ ns) :
    T.subst ((instDecl ns vs).substParams (ns.map some) θs) = T.substTy (instDecl ns vs) θs := by
  rw [Ty.subst_substParams, Ty.substDecl_eq_substTy_mapOpt (T := instDecl ns vs) rfl (ns.map some)
    (Tys.shiftLft_of_closed hθ 0) T, Ty.mapOptLifetimes_congr (g := fun a => a) rfl T (fun x hx => ?_),
    Ty.mapOptLifetimes_id]
  rw [Option.bind_some, instDecl_lftArg, ite_eq_left (hT x hx)]

theorem LftVar.live_of_slot {Γ : LftCtx} {α : Option LftVar} (h : ∀ x ∈ LftVar.slot α, LftLiveOpt Γ x) :
    LftLiveOptV Γ α := by
  rcases α with _ | ⟨β⟩ | ⟨n⟩
  · exact h _ (List.mem_singleton_self _)
  · exact h _ (List.mem_singleton_self _)
  · trivial

private theorem Ty.allLifetimes_of_slots {Γ : LftCtx} :
    ∀ τ : Ty, (∀ x ∈ τ.slots, LftLiveOpt Γ x) → τ.allLifetimes (LftLiveOptV Γ) := by
  apply Ty.induct
  case lit | var | symbolic | bot => intros; simp [Ty.allLifetimes]
  case mutBorrow =>
    intro α _ _ ih₁ ih₂ h
    simp only [Ty.slots, List.mem_append] at h
    simp only [Ty.allLifetimes]
    exact ⟨LftVar.live_of_slot fun x hx => h x (.inl (.inl hx)), ih₁ fun x hx => h x (.inl (.inr hx)),
      ih₂ fun x hx => h x (.inr hx)⟩
  case mutLoan | shrBorrow | shrLoan =>
    intro α _ ih h
    simp only [Ty.slots, List.mem_append] at h
    simp only [Ty.allLifetimes]
    exact ⟨LftVar.live_of_slot fun x hx => h x (.inl hx), ih fun x hx => h x (.inr hx)⟩
  case box =>
    intro _ ih h; simp only [Ty.slots] at h; simp only [Ty.allLifetimes]; exact ih h
  case resBorrow =>
    intro α _ β _ ih₁ ih₂ h
    simp only [Ty.slots, List.mem_append] at h
    simp only [Ty.allLifetimes]
    exact ⟨LftVar.live_of_slot fun x hx => h x (.inl (.inl (.inl hx))), ih₁ fun x hx => h x (.inl (.inl (.inr hx))),
      LftVar.live_of_slot fun x hx => h x (.inl (.inr hx)), ih₂ fun x hx => h x (.inr hx)⟩
  case resLoan =>
    intro α _ _ β _ ih₁ ih₂ ih₃ h
    simp only [Ty.slots, List.mem_append] at h
    simp only [Ty.allLifetimes]
    exact ⟨LftVar.live_of_slot fun x hx => h x (.inl (.inl (.inl (.inl hx)))),
      ih₁ fun x hx => h x (.inl (.inl (.inl (.inr hx)))), ih₂ fun x hx => h x (.inl (.inl (.inr hx))),
      LftVar.live_of_slot fun x hx => h x (.inl (.inr hx)), ih₃ fun x hx => h x (.inr hx)⟩
  case tuple =>
    intro τs ih h
    simp only [Ty.slots, Tys.slots_eq, List.mem_flatMap] at h
    simp only [Ty.allLifetimes]
    exact fun τ hτ => ih τ hτ fun x hx => h x ⟨τ, hτ, hx⟩
  case adt =>
    intro _ αs τs ih h
    simp only [Ty.slots, Tys.slots_eq, List.mem_append, List.mem_flatMap] at h
    simp only [Ty.allLifetimes]
    exact ⟨fun α hα => LftVar.live_of_slot fun x hx => h x (.inl ⟨α, hα, hx⟩),
      fun τ hτ => ih τ hτ fun x hx => h x (.inr ⟨τ, hτ, hx⟩)⟩
  case cons =>
    intro _ _ _ υs _ ih h
    simp only [Ty.slots, Tys.slots_eq, List.mem_flatMap] at h
    simp only [Ty.allLifetimes]
    exact fun τ hτ => ih τ hτ fun x hx => h x ⟨τ, hτ, hx⟩
  case fnPtr =>
    intro _ C τs τ ihs ih h
    simp only [Ty.slots, Tys.slots_eq, List.mem_append, List.mem_flatMap, LftVarConstraint.slots] at h
    simp only [Ty.allLifetimes]
    exact ⟨fun c hc => ⟨LftVar.live_of_slot fun x hx => h x (.inl (.inl ⟨c, hc, .inl hx⟩)),
      LftVar.live_of_slot fun x hx => h x (.inl (.inl ⟨c, hc, .inr hx⟩))⟩,
      fun τ' hτ' => ihs τ' hτ' fun x hx => h x (.inl (.inr ⟨τ', hτ', hx⟩)), ih fun x hx => h x (.inr hx)⟩
  case ifThenElse =>
    intro _ _ _ ih₀ ih₁ h
    simp only [Ty.slots, List.mem_append] at h
    simp only [Ty.allLifetimes]
    exact ⟨ih₀ fun x hx => h x (.inl hx), ih₁ fun x hx => h x (.inr hx)⟩
  case variants =>
    intro _ _ V _ ihV h
    simp only [Ty.slots, Variants.slots_eq, List.mem_flatMap] at h
    simp only [Ty.allLifetimes]
    intro υs hυs υ hυ
    exact ihV υs hυs υ hυ fun x hx => h x ⟨some υs, hυs, υ, hυ, hx⟩

/-- A type whose slots are live has its lifetimes live. -/
theorem Ty.liveLifetimes_of_slots {Γ : LftCtx} (τ : Ty) (h : ∀ x ∈ τ.slots, LftLiveOpt Γ x) : τ.LiveLifetimes Γ :=
  Ty.allLifetimes_mono (fun _ hx => hx) τ (Ty.allLifetimes_of_slots τ h)

theorem fnPtr_inst {σ : Subst} {Td : TypeDecl} {θs : List Ty} {X : Finset Lifetime}
    (hs : ∀ U : Ty, (∀ x ∈ U.fullLifetimes, x ∈ X) → U.subst σ = U.substTy Td θs) {n : Nat}
    {C : List LftVarConstraint} {τs : List Ty} {τo : Ty} (hX : ∀ x ∈ (Ty.fnPtr n C τs τo).fullLifetimes, x ∈ X)
    (s : SymbolicId → Literal.Ty → Literal.Val) :
    ((Ty.fnPtr n C τs τo).subst σ).resolveIte s =
      .fnPtr n C (τs.map fun t => (t.substTy Td θs).resolveIte s) ((τo.substTy Td θs).resolveIte s) := by
  rw [hs _ hX]; simp [Ty.substTy, Ty.resolveIte, List.map_map]

theorem inst_open {σ : Subst} {Td : TypeDecl} {θs : List Ty} {X : Finset Lifetime} (hθ : ∀ t ∈ θs, t.Closed)
    (hs : ∀ U : Ty, (∀ x ∈ U.fullLifetimes, x ∈ X) → U.subst σ = U.substTy Td θs) {t : Ty}
    (ht : ∀ x ∈ t.fullLifetimes, x ∈ X) {αs : List Lifetime} (hα : ∀ x ∈ αs, x ∈ X)
    (s : SymbolicId → Literal.Ty → Literal.Val) :
    ((t.substTy Td θs).resolveIte s).open (αs.map some) = ((t.open (αs.map some)).subst σ).resolveIte s := by
  rw [← Ty.resolveIte_open, ← Ty.substTy_openLft hθ,
    hs _ (fun x hx => (Ty.mem_fullLifetimes_openBody hx).elim (ht x) (hα x))]

theorem fnPtr_fullLifetimes_arg {n : Nat} {C : List LftVarConstraint} {τs : List Ty} {τo t : Ty} (ht : t ∈ τs)
    {x : Lifetime} (hx : x ∈ t.fullLifetimes) : x ∈ (Ty.fnPtr n C τs τo).fullLifetimes := by
  simp only [Ty.fullLifetimes, Finset.mem_union]
  exact .inl (.inr (Tys.mem_foldl_union_iff.2 (.inr ⟨t, ht, hx⟩)))

theorem fnPtr_fullLifetimes_out {n : Nat} {C : List LftVarConstraint} {τs : List Ty} {τo : Ty}
    {x : Lifetime} (hx : x ∈ τo.fullLifetimes) : x ∈ (Ty.fnPtr n C τs τo).fullLifetimes := by
  simp only [Ty.fullLifetimes, Finset.mem_union]
  exact .inr hx

/-- An ordering between names outside `N` survives the widening of the context by the fresh live names `N`. -/
theorem lftLe_addLives_fresh {Γ : LftCtx} {N : List Lifetime} (hN : ∀ x ∈ N, x ∉ Γ.live) {a b : Option Lifetime}
    (ha : ∀ x, a = some x → x ∉ N) (hb : ∀ x, b = some x → x ∉ N) (h : LftLe Γ a b) :
    LftLe (Γ.addLives N) a b := by
  obtain ⟨z, hz⟩ := Lifetime.exists_fresh ((Γ.addLives N).live ∪ N.toFinset)
  simp only [Finset.mem_union, not_or] at hz
  have hle : Ctx.LeExcept N.toFinset Γ (Γ.addLives N) := by
    refine ⟨fun c hc => .assum (by rw [LftCtx.addLives_constraints]; exact hc), fun x hx hl => .dead rfl ?_⟩
    rw [LftCtx.addLives_live, Finset.mem_union, not_or]
    exact ⟨hl, hx⟩
  have hm := (LftMorph.ofLeExcept hle (fun x hx => hN x (List.mem_toFinset.1 hx)) hz.1).lftLe h
  have e : ∀ o : Option Lifetime, (∀ x, o = some x → x ∉ N) →
      Option.map (fun x => if x ∈ N.toFinset then z else x) o = o := by
    rintro (_ | x) h
    · rfl
    · simp [h x rfl]
  rwa [e a ha, e b hb] at hm

/-- The constraints of a pointer type opened at `αs` stay satisfied in `Γ` widened by fresh names. -/
theorem satisfies_addLives_fresh {Γ : LftCtx} {N : List Lifetime} (hN : ∀ x ∈ N, x ∉ Γ.live)
    {αs : List Lifetime} {C : List LftVarConstraint} (hα : ∀ x ∈ αs, x ∉ N)
    (hC : ∀ x ∈ LftVarConstraint.lifetimes C, x ∉ N)
    (h : Γ.SatisfiesList (LftVarConstraint.openFree (αs.map some) C)) :
    (Γ.addLives N).SatisfiesList (LftVarConstraint.openFree (αs.map some) C) := fun c hc => by
  have hx : ∀ x, (c.shorter = some x ∨ c.longer = some x) → x ∉ N := fun x hx =>
    (LftVarConstraint.mem_openFree hc hx).elim (hC x) (hα x)
  exact lftLe_addLives_fresh hN (fun x e => hx x (.inl e)) (fun x e => hx x (.inr e)) (h c hc)

theorem fnPtr_fullLifetimes_constraints {n : Nat} {C : List LftVarConstraint} {τs : List Ty} {τo : Ty}
    {x : Lifetime} (hx : x ∈ LftVarConstraint.lifetimes C) : x ∈ (Ty.fnPtr n C τs τo).fullLifetimes := by
  simp only [Ty.fullLifetimes, Finset.mem_union]
  exact .inl (.inl hx)

theorem Ty.mem_allTypeVars_open (ws : List (Option Lifetime)) {a : String} :
    ∀ (t : Ty) (k : Nat), a ∈ (t.open ws k).allTypeVars ↔ a ∈ t.allTypeVars := by
  apply Ty.induct
  case tuple =>
    intro τs ih k
    simp only [Ty.open, Ty.allTypeVars, mem_foldl_allTypeVars_empty, List.mem_map]
    exact ⟨fun ⟨_, ⟨τ, hτ, rfl⟩, h⟩ => ⟨τ, hτ, (ih τ hτ k).1 h⟩, fun ⟨τ, hτ, h⟩ => ⟨_, ⟨τ, hτ, rfl⟩, (ih τ hτ k).2 h⟩⟩
  case adt =>
    intro _ _ τs ih k
    simp only [Ty.open, Ty.allTypeVars, mem_foldl_allTypeVars_empty, List.mem_map]
    exact ⟨fun ⟨_, ⟨τ, hτ, rfl⟩, h⟩ => ⟨τ, hτ, (ih τ hτ k).1 h⟩, fun ⟨τ, hτ, h⟩ => ⟨_, ⟨τ, hτ, rfl⟩, (ih τ hτ k).2 h⟩⟩
  case cons =>
    intro _ _ τs υs ihτ ihυ k
    simp only [Ty.open, Ty.allTypeVars, Finset.mem_union, mem_foldl_allTypeVars_empty, List.mem_map]
    constructor
    · rintro (⟨_, ⟨τ, hτ, rfl⟩, h⟩ | ⟨_, ⟨τ, hτ, rfl⟩, h⟩)
      · exact .inl ⟨τ, hτ, (ihτ τ hτ k).1 h⟩
      · exact .inr ⟨τ, hτ, (ihυ τ hτ k).1 h⟩
    · rintro (⟨τ, hτ, h⟩ | ⟨τ, hτ, h⟩)
      · exact .inl ⟨_, ⟨τ, hτ, rfl⟩, (ihτ τ hτ k).2 h⟩
      · exact .inr ⟨_, ⟨τ, hτ, rfl⟩, (ihυ τ hτ k).2 h⟩
  case fnPtr =>
    intro _ _ τs τ ihs ih k
    simp only [Ty.open, Ty.allTypeVars, Finset.mem_union, mem_foldl_allTypeVars_empty, List.mem_map, ih]
    constructor
    · rintro (⟨_, ⟨τ', hτ', rfl⟩, h⟩ | h)
      · exact .inl ⟨τ', hτ', (ihs τ' hτ' _).1 h⟩
      · exact .inr h
    · rintro (⟨τ', hτ', h⟩ | h)
      · exact .inl ⟨_, ⟨τ', hτ', rfl⟩, (ihs τ' hτ' _).2 h⟩
      · exact .inr h
  case variants =>
    intro _ τs V ihτ ihV k
    rw [Ty.open_variants, Ty.mem_allTypeVars_variants, Ty.mem_allTypeVars_variants]
    refine or_congr ?_ ?_
    · simp only [mem_foldl_allTypeVars_empty, List.mem_map]
      exact ⟨fun ⟨_, ⟨τ, hτ, rfl⟩, h⟩ => ⟨τ, hτ, (ihτ τ hτ k).1 h⟩,
        fun ⟨τ, hτ, h⟩ => ⟨_, ⟨τ, hτ, rfl⟩, (ihτ τ hτ k).2 h⟩⟩
    · simp only [Variants.some_mem_map_optMap]
      constructor
      · rintro ⟨_, ⟨υs, hυs, rfl⟩, υ', hυ', h⟩
        obtain ⟨υ, hυ, rfl⟩ := List.mem_map.mp hυ'
        exact ⟨υs, hυs, υ, hυ, (ihV υs hυs υ hυ k).1 h⟩
      · rintro ⟨υs, hυs, υ, hυ, h⟩
        exact ⟨_, ⟨υs, hυs, rfl⟩, _, List.mem_map_of_mem hυ, (ihV υs hυs υ hυ k).2 h⟩
  all_goals intros; simp_all [Ty.open, Ty.allTypeVars]

section Realize
open Classical
variable [Adts] {W A : Type} [Worlds W A] {ι : Interp A} {w : W}

/-- A realisation renamed apart from any finite set. -/
theorem CodeReading.renameIte {sk : Ty} {as : List A} {a₀ : A}
    {s : Share A FromBC.BCLeaf Shape} {τ : Ty} {ρ : Option Lifetime → A} (h : CodeReading sk as a₀ s τ ρ)
    (hi : τ.resolveIte (fun _ _ => default) = τ) (hn : none ∉ τ.slots) (X : Finset Lifetime) :
    ∃ (τ' : Ty) (ρ' : Option Lifetime → A), (∀ x ∈ τ'.fullLifetimes, x ∉ X) ∧
      τ'.resolveIte (fun _ _ => default) = τ' ∧ none ∉ τ'.slots ∧ CodeReading sk as a₀ s τ' ρ' := by
  obtain ⟨hw, hk, hs, h0, hsh, hsy⟩ := h
  set βs := τ.fullLifetimes.toList
  obtain ⟨βs', hlen, hnd', hfr⟩ := Lifetime.exists_fresh_list (X ∪ τ.fullLifetimes) βs.length
  obtain ⟨p, hp, -, -⟩ := Fresh.exists_perm_supp (X := ∅) (n := βs.length) (βs := βs) (βs' := βs')
    ⟨rfl, τ.fullLifetimes.nodup_toList, by simp⟩ ⟨hlen, hnd', by simp⟩
  refine ⟨τ.substLifetimes p, fun x => ρ (x.map p.symm), fun x hx hX => ?_,
    by rw [Ty.substLifetimes_eq_mapOpt, Ty.resolveIte_mapOptLifetimes, hi], fun h => hn (by
      rw [Ty.substLifetimes_eq_mapOpt, Ty.slots_mapOptLifetimes] at h
      obtain ⟨x, hx, e⟩ := List.mem_map.1 h
      cases x with
      | none => exact hx
      | some _ => simp at e), Ty.WellFormed.substLifetimes p hw,
    by rw [Ty.substLifetimes_eq_mapOpt, Ty.resolve_mapOptLifetimes, Ty.skel_mapOptLifetimes, hk], ?_,
    by simpa using h0, ?_, by rw [Ty.substLifetimes_eq_mapOpt, Ty.symbolicIds_mapOptLifetimes, hsy]⟩
  · rw [Ty.fullLifetimes_substLifetimes] at hx
    obtain ⟨y, hy, rfl⟩ := Finset.mem_image.1 hx
    have hm : p y ∈ βs' := hp ▸ List.mem_map_of_mem (Finset.mem_toList.2 hy)
    exact hfr _ hm (Finset.mem_union_left _ hX)
  · rw [Ty.substLifetimes_eq_mapOpt, Ty.slots_mapOptLifetimes, List.map_map, ← hs]
    exact List.map_congr_left fun x _ => by simp [Option.map_map]
  · rw [hsh, shareIn_substLifetimes_all]
    congr 1
    simp only [Interp.relabel]
    congr 1
    funext x
    show ρ x = ρ ((x.map p).map p.symm)
    rw [Option.map_map]; simp

/-- Readings for finitely many variables of closed layout, pairwise apart and apart from `X`. -/
theorem CodesOk.choose (hc : CodesOk ι w) : ∀ (vs : List String), vs.Nodup → (∀ a ∈ vs, (ι.args.shp a).Closed) →
    ∀ X : Finset Lifetime, ∃ R : String → Ty × (Option Lifetime → A),
      (∀ a ∈ vs, (∀ x ∈ (R a).1.fullLifetimes, x ∉ X) ∧ (R a).1.resolveIte (fun _ _ => default) = (R a).1 ∧
        none ∉ (R a).1.slots ∧ CodeReading (ι.args.codeSk a) (ι.args.codeAtoms a) (ι.lft none) (ι.args.ty a) (R a).1 (R a).2) ∧
      (∀ a ∈ vs, ∀ b ∈ vs, a ≠ b → ∀ x ∈ (R a).1.fullLifetimes, x ∉ (R b).1.fullLifetimes)
  | [], _, _, _ => ⟨fun _ => (.lit .bool, fun _ => ι.lft none), by simp, by simp⟩
  | a :: vs, hnd, hcl, X => by
    obtain ⟨R, hR, hdis⟩ := CodesOk.choose hc vs (List.nodup_cons.1 hnd).2 (fun b hb => hcl b (.tail _ hb)) X
    obtain ⟨τ₀, ρ₀, hi₀, hn₀, hrd₀⟩ := hc a (hcl a (.head _))
    obtain ⟨τ, ρ, hav, hi, hn, hrd⟩ :=
      hrd₀.renameIte hi₀ hn₀ (X ∪ vs.toFinset.biUnion fun b => (R b).1.fullLifetimes)
    have ha : a ∉ vs := (List.nodup_cons.1 hnd).1
    have hupd : ∀ b ∈ vs, Function.update R a (τ, ρ) b = R b := fun b hb =>
      Function.update_of_ne (fun (e : b = a) => ha (e ▸ hb)) _ _
    refine ⟨Function.update R a (τ, ρ), fun b hb => ?_, fun b hb c hc' hbc x hx => ?_⟩
    · rcases List.mem_cons.1 hb with rfl | hb
      · simp only [Function.update_self]
        exact ⟨fun x hx hX => hav x hx (Finset.mem_union_left _ hX), hi, hn, hrd⟩
      · rw [hupd b hb]; exact hR b hb
    · have hapart : ∀ d ∈ vs, ∀ y ∈ τ.fullLifetimes, y ∉ (R d).1.fullLifetimes := fun d hd y hy hy' =>
        hav y hy (Finset.mem_union_right _ (Finset.mem_biUnion.2 ⟨d, List.mem_toFinset.2 hd, hy'⟩))
      rcases List.mem_cons.1 hb with hb₀ | hb₁ <;> rcases List.mem_cons.1 hc' with hc₀ | hc₁
      · exact absurd (hb₀.trans hc₀.symm) hbc
      · subst hb₀; simp only [Function.update_self] at hx; rw [hupd c hc₁]; exact hapart c hc₁ x hx
      · subst hc₀; rw [hupd b hb₁] at hx; simp only [Function.update_self]; exact fun h => hapart b hb₁ x h hx
      · rw [hupd b hb₁] at hx; rw [hupd c hc₁]; exact hdis b hb₁ c hc₁ hbc x hx

/-- A closed type without symbol is translated alike by any two interpretations with the same naming. -/
theorem shareIn_closed_congr {ι₁ ι₂ : Interp A} {τ : Ty} (hl : ι₁.lft = ι₂.lft) (hv : τ.allTypeVars = ∅)
    (hs : τ.symbolicIds = ∅) : shareIn ι₁ τ = shareIn ι₂ τ := by
  unfold shareIn
  rw [hl, shareR_congr_codes (ck' := ι₂.args.codeSk) (ca' := ι₂.args.codeAtoms) τ (by simp [hv])]
  exact shareR_congr_vars (by simp [hv]) (by simp [hv]) hs

/-- **The instance of the realised variables.** For variables of closed layout `Tv` among the variables `vs`, a
    substitution sending each to a realisation, all read by ONE naming `ρ`, which agrees with `ι` on `X`. -/
theorem CodesOk.inst (hD : Adts.decls.WellFormed) (hc : CodesOk ι w) (Tv vs : List String) (hnd : Tv.Nodup)
    (hTv : ∀ a ∈ Tv, (ι.args.shp a).Closed) (hTvs : ∀ a ∈ Tv, a ∈ vs) (X : Finset Lifetime) :
    ∃ (σ : Subst) (ρ : Option Lifetime → A), ρ none = ι.lft none ∧
      (∀ x ∈ X, σ.lftVars x = some x ∧ ρ (some x) = ι.lft (some x)) ∧
      (∀ x, (∀ a ∈ Tv, x ∉ (σ.tyVars a).lifetimes) → ρ (some x) = ι.lft (some x)) ∧
      (∀ a, (σ.tyVars a).symbolicIds = ∅ ∧ ∀ s, (σ.tyVars a).resolveIte s = σ.tyVars a) ∧
      (∀ a ∈ Tv, a ∈ vs → (σ.tyVars a).allTypeVars = ∅ ∧ none ∉ (σ.tyVars a).slots ∧
        (∀ x ∈ (σ.tyVars a).fullLifetimes, x ∉ X) ∧
        CodeReading (ι.args.codeSk a) (ι.args.codeAtoms a) (ι.lft none) (ι.args.ty a) (σ.tyVars a) ρ) ∧
      (∀ {Δ : TyVarCtx} {U : Ty}, U.WellFormed Adts.decls Δ → (∀ a ∈ Δ.names, a ∈ vs) →
        (U.subst σ).WellFormed Adts.decls TyVarCtx.empty) ∧
      ∃ (Td : TypeDecl) (θs : List Ty), (∀ t ∈ θs, t.Closed) ∧
        ∀ U : Ty, (∀ x ∈ U.fullLifetimes, x ∈ X) → U.subst σ = U.substTy Td θs := by
  obtain ⟨R, hR, hdis⟩ := hc.choose Tv hnd hTv X
  set ρ : Option Lifetime → A := fun o => match o with
    | some x => if ∃ a ∈ Tv, x ∈ (R a).1.lifetimes then combName ι Tv R (some x) else ι.lft (some x)
    | none => ι.lft none with hρ
  have hρin : ∀ a ∈ Tv, ∀ x ∈ (R a).1.lifetimes, ρ (some x) = (R a).2 (some x) := fun a ha x hx => by
    simp only [hρ, ite_eq_left (⟨a, ha, hx⟩ : ∃ a ∈ Tv, x ∈ (R a).1.lifetimes)]
    exact combName_in hdis ha (Ty.lifetimes_subset_fullLifetimes _ hx)
  set θ : String → Ty := fun a => if a ∈ Tv then (R a).1 else .lit .bool with hθ
  set ns := X.toList with hns
  set σ := (instDecl ns vs).substParams (ns.map some) (vs.map θ) with hσ
  have hσty : ∀ a ∈ Tv, a ∈ vs → σ.tyVars a = (R a).1 := fun a ha hav => by
    rw [hσ, instDecl_substParams_ty ns vs θ hav]
    simp [θ, ha]
  have hθ' : ∀ t ∈ vs.map θ, t.WellFormed Adts.decls TyVarCtx.empty ∧ t.symbolicIds = ∅ ∧
      ∀ s, t.resolveIte s = t := fun t ht => by
    obtain ⟨a, -, rfl⟩ := List.mem_map.1 ht
    by_cases ha : a ∈ Tv
    · obtain ⟨-, hi, -, hw, -, -, -, -, hsy⟩ := hR a ha
      simp only [θ, ha, ite_true]
      exact ⟨hw, hsy, fun s => by rw [← hi, Ty.resolveIte_resolveIte_any]⟩
    · simp only [θ, ha, ite_false]
      exact ⟨.lit rfl, by simp [Ty.symbolicIds], fun s => by simp [Ty.resolveIte]⟩
  have hcl : ∀ a ∈ Tv, (R a).1.allTypeVars = ∅ := fun a ha => by
    obtain ⟨-, -, -, hw, -⟩ := hR a ha
    exact Finset.eq_empty_of_forall_notMem fun b hb => by
      simpa [TyVarCtx.empty, TyVarCtx.names] using allTypeVars_of_wellFormed hw b hb
  refine ⟨σ, ρ, rfl, fun x hx => ⟨?_, ?_⟩, fun x hx => ?_, fun a => ⟨?_, fun s => ?_⟩, fun a ha hav => ?_,
    fun {Δ U} hU hvs => ?_, instDecl ns vs, vs.map θ, fun t ht => (hθ' t ht).1.closed,
    fun U hU => Ty.subst_inst_eq_substTy ns vs _ (fun t ht => (hθ' t ht).1.closed) U
      fun x hx => Finset.mem_toList.2 (hU x hx)⟩
  · rw [hσ, instDecl_substParams_lft]; simp [ns, hx]
  · simp only [hρ]
    split_ifs
    · exact combName_out fun a ha h => (hR a ha).1 x h hx
    · rfl
  · simp only [hρ]
    rw [ite_eq_right]
    rintro ⟨a, ha, h⟩
    exact hx a ha (by rw [hσty a ha (hTvs a ha)]; exact h)
  · exact Subst.ofParams_tyVars_of (P := fun t => t.symbolicIds = ∅) (fun _ => by simp [Ty.symbolicIds])
      (fun t ht => (hθ' t ht).2.1) a
  · exact Subst.ofParams_tyVars_of (P := fun t => t.resolveIte s = t) (fun _ => by simp [Ty.resolveIte])
      (fun t ht => (hθ' t ht).2.2 s) a
  · obtain ⟨hX, -, hn, hw, hk, hs, h0, hsh, hsy⟩ := hR a ha
    rw [hσty a ha hav]
    refine ⟨hcl a ha, hn, hX, hw, hk, ?_, rfl, ?_, hsy⟩
    · rw [← hs]
      refine List.map_congr_left fun x hx => ?_
      rcases x with _ | n
      · exact h0.symm
      · exact hρin a ha n (Ty.mem_lifetimes_of_slot _ hx)
    · rw [hsh]
      exact (shareIn_lft_congr_all (ι := Interp.ofLft (R a).2) (ρ := ρ) h0.symm
        fun α hα => hρin a ha α hα).symm
  · rw [hσ, Ty.subst_substParams]
    refine Ty.WellFormed.substDecl hD (fun α hα => ?_) (by simp [instDecl]) (fun t ht => (hθ' t ht).1)
      (Ty.WellFormed.names_mono (fun a ha => ?_) U hU)
    · simp only [List.map_map, List.mem_map, Function.comp_def] at hα
      obtain ⟨x, -, rfl⟩ := hα
      trivial
    · simpa [TypeDecl.boundTyVarCtx, TypeDecl.boundTypeVars, instDecl] using hvs a ha

/-- **The translation of a realised type.** A well-formed type whose variables are sent to realisations read by
    `ρ`, and whose lifetimes are kept and read by `ρ` as by `ι`, is translated by `ι` as its instance by `ρ`. -/
theorem shareIn_subst_real {σ : Subst} {ρ : Option Lifetime → A} (h0 : ρ none = ι.lft none) {Δ : TyVarCtx}
    {U : Ty} (hU : U.WellFormed Adts.decls Δ)
    (hl : ∀ x ∈ U.fullLifetimes, σ.lftVars x = some x ∧ ρ (some x) = ι.lft (some x))
    (hR : ∀ a ∈ U.allTypeVars, (σ.tyVars a).allTypeVars = ∅ ∧
      (σ.tyVars a).resolveIte (fun _ _ => default) = σ.tyVars a ∧
      CodeReading (ι.args.codeSk a) (ι.args.codeAtoms a) (ι.lft none) (ι.args.ty a) (σ.tyVars a) ρ) :
    shareIn ι U = shareIn { ι with lft := ρ } (U.subst σ) := by
  set ι' : Interp A := { ι with lft := ρ } with hι'
  have hty : ∀ a ∈ U.allTypeVars, shareIn ι' (σ.tyVars a) = ι.args.ty a := fun a ha => by
    obtain ⟨hv, -, -, -, -, -, hsh, hsy⟩ := hR a ha
    rw [hsh]; exact shareIn_closed_congr rfl hv hsy
  have hshp : ∀ a ∈ U.allTypeVars, ι'.shapeOf (σ.tyVars a) = ι.args.shp a := fun a ha => by
    have hl := congrArg Share.layout (hty a ha)
    rw [layout_shareIn, ι.args.ty_layout] at hl
    exact Layout.ofShape_injective hl
  have hcodes : ∀ a ∈ U.allTypeVars, (ι'.subst σ).args.codeSk a = ι.args.codeSk a ∧
      (ι'.subst σ).args.codeAtoms a = ι.args.codeAtoms a := fun a ha => by
    obtain ⟨hv, hi, -, hk, hs, -⟩ := hR a ha
    have hv' : ∀ b ∈ ((σ.tyVars a).resolve ι.sym).allTypeVars, False := fun b hb => by
      have := Ty.allTypeVars_resolve ι.sym _ hb; rw [hv] at this; exact Finset.notMem_empty _ this
    simp only [Interp.subst_codeSk, Interp.subst_codeAtoms]
    refine ⟨?_, ?_⟩
    · show ((σ.tyVars a).resolve ι.sym).subst ⟨fun _ => none, ι.args.codeSk⟩ = _
      rw [subst_congr_allTypeVars _ ⟨fun _ => none, ι.args.codeSk⟩ ⟨fun _ => none, Ty.var⟩ rfl
        (fun b hb => (hv' b hb).elim), ← Ty.skel_eq_subst, Ty.resolve_of_iteFree _ _ hi, hk]
    · rw [Ty.atomsIn_congr (g := ι'.lft) (vb := fun _ => []) _ (fun _ _ => rfl) (fun b hb => (hv' b hb).elim),
        ← Ty.slots_map_eq_atomsIn, Ty.resolve_of_iteFree _ _ hi, ← Ty.slots_resolveIte_eq_resolve, hi, ← hs]
  rw [shareIn_subst_wf (ι := ι') hU]
  unfold shareIn
  rw [shareR_congr_codes (ck' := ι.args.codeSk) (ca' := ι.args.codeAtoms) U hcodes]
  simp only [Interp.subst]
  rw [shareR_congr_vars_sym (shp' := ι.args.shp) (ty' := ι.args.ty) hshp hty]
  symm
  refine shareR_lft_congr (ρ := fun a => ι'.lft (a.bind σ.lftVars)) h0 fun α hα => ?_
  have hα' := Ty.lifetimes_subset_fullLifetimes U hα
  simp only [Option.bind_some, (hl α hα').1]
  exact (hl α hα').2

/-- **`CodesOk` at a call.** The realisation is kept by a substitution whose images are well formed in the
    caller's variables (all among `vs`) and without symbol, or variables. -/
theorem CodesOk.subst (hD : Adts.decls.WellFormed) (hc : CodesOk ι w) {σ : Subst} {Δ : TyVarCtx}
    {vs : List String} (hvs : ∀ a ∈ Δ.names, a ∈ vs)
    (hσ : ∀ b, ((σ.tyVars b).WellFormed Adts.decls Δ ∧ (σ.tyVars b).symbolicIds = ∅ ∧ none ∉ (σ.tyVars b).slots) ∨
      ∃ c, σ.tyVars b = .var c) :
    CodesOk (ι.subst σ) w := by
  intro b hcl
  rcases hσ b with ⟨hT, hsT, hnT⟩ | ⟨c, hcv⟩
  · set T := σ.tyVars b with hTdef
    have hcl' : (ι.shapeOf T).Closed := hcl
    have hTv : ∀ a ∈ T.allTypeVars.toList, (ι.args.shp a).Closed := fun a ha => by
      by_contra hn
      exact Shape.not_closed_shapeSubst (hT.mentions hD a (Finset.mem_toList.1 ha)) hn hcl'
    have hTvs : ∀ a ∈ T.allTypeVars, a ∈ vs := fun a ha => hvs a (allTypeVars_of_wellFormed hT a ha)
    obtain ⟨σ', ρ, h0, hX, -, hall, hR, hwfU, -⟩ :=
      hc.inst hD T.allTypeVars.toList vs (Finset.nodup_toList _) hTv
        (fun a ha => hTvs a (Finset.mem_toList.1 ha)) T.fullLifetimes
    have hRT : ∀ a ∈ T.allTypeVars, (σ'.tyVars a).allTypeVars = ∅ ∧
        (σ'.tyVars a).resolveIte (fun _ _ => default) = σ'.tyVars a ∧
        CodeReading (ι.args.codeSk a) (ι.args.codeAtoms a) (ι.lft none) (ι.args.ty a) (σ'.tyVars a) ρ :=
      fun a ha => let h := hR a (Finset.mem_toList.2 ha) (hTvs a ha); ⟨h.1, (hall a).2 _, h.2.2.2⟩
    have hw := hwfU hT hvs
    have hfix : ∀ s, (T.subst σ').resolveIte s = T.subst σ' := fun s =>
      Ty.resolveIte_subst_fix s T σ' hsT fun a => (hall a).2 s
    have hsy : (T.subst σ').symbolicIds = ∅ := Ty.symbolicIds_subst_empty T σ' hsT fun a => (hall a).1
    have hv : (T.subst σ').allTypeVars = ∅ := Finset.eq_empty_of_forall_notMem fun b hb => by
      simpa [TyVarCtx.empty, TyVarCtx.names] using allTypeVars_of_wellFormed hw b hb
    have hnS : none ∉ (T.subst σ').slots := by
      have e : (T.subst σ').slots = T.atomsIn (fun x => id (x.bind σ'.lftVars))
          (fun a => (σ'.tyVars a).atomsIn id (fun _ => [])) := by
        rw [← Ty.atomsIn_subst, ← Ty.slots_map_eq_atomsIn, List.map_id]
      rw [e]
      intro hm
      refine Ty.atomsIn_forall (P := fun x : Option Lifetime => x ≠ none) T (fun x hx => ?_)
        (fun a ha y hy => ?_) none hm rfl
      · rcases x with _ | n
        · exact absurd hx hnT
        · simp only [id, Option.bind_some, (hX n (Ty.mem_fullLifetimes_of_slot _ hx)).1]; simp
      · rw [← Ty.slots_map_eq_atomsIn, List.map_id] at hy
        rintro rfl
        exact (hR a (Finset.mem_toList.2 ha) (hTvs a ha)).2.1 hy
    refine ⟨T.subst σ', ρ, hfix _, hnS, hw, ?_, ?_, h0, ?_, hsy⟩
    · simp only [Interp.subst_codeSk]
      rw [Ty.resolve_of_iteFree ι.sym _ (hfix _), Ty.resolve_subst, Ty.skel_eq_subst, Ty.skelIn,
        Ty.subst_comp (T.resolve ι.sym) (σ'.resolve ι.sym) _
          ⟨fun _ => none, fun a => ((σ'.resolve ι.sym).tyVars a).subst ⟨fun _ => none, Ty.var⟩⟩
          (fun α => by cases (σ'.resolve ι.sym).lftVars α <;> rfl) (fun _ => rfl)]
      refine subst_congr_allTypeVars _ _ _ rfl fun a ha => ?_
      have ha' := Ty.allTypeVars_resolve ι.sym T ha
      change ((σ'.tyVars a).resolve ι.sym).subst _ = _
      rw [← Ty.skel_eq_subst, Ty.resolve_of_iteFree _ _ (hRT a ha').2.1]
      exact (hRT a ha').2.2.2.1
    · simp only [Interp.subst_codeAtoms]
      rw [← hfix ι.sym, Ty.slots_resolveIte_eq_resolve, Ty.resolve_subst, Ty.slots_map_eq_atomsIn, Ty.atomsIn_subst]
      refine Ty.atomsIn_congr _ (fun x hx => ?_) (fun a ha => ?_)
      · rcases x with _ | n
        · exact h0
        · have hn : n ∈ T.fullLifetimes :=
            Ty.lifetimes_subset_fullLifetimes _ (Ty.mem_lifetimes_of_slot_resolve (sym := ι.sym) T hx)
          change ρ ((some n).bind (σ'.resolve ι.sym).lftVars) = ι.lft (some n)
          have e : (σ'.resolve ι.sym).lftVars n = σ'.lftVars n := rfl
          rw [Option.bind_some, e, (hX n hn).1]
          exact (hX n hn).2
      · have ha' := Ty.allTypeVars_resolve ι.sym T ha
        obtain ⟨-, hi, -, -, hs, -⟩ := hRT a ha'
        change ((σ'.tyVars a).resolve ι.sym).atomsIn _ _ = _
        rw [← Ty.slots_map_eq_atomsIn, Ty.resolve_of_iteFree _ _ hi, ← Ty.slots_resolveIte_eq_resolve, hi, hs]
    · rw [Interp.subst_ty, shareIn_subst_real h0 hT (fun x hx => hX x hx) hRT]
      exact shareIn_closed_congr rfl hv hsy
  · have hcl' : (ι.args.shp c).Closed := by
      have : (ι.subst σ).args.shp b = ι.args.shp c := by
        show ι.shapeOf (σ.tyVars b) = _
        simp [hcv, Interp.shapeOf, Ty.shape, shapeSubst]
      rw [← this]; exact hcl
    obtain ⟨τ, ρ, hi, hn, hrd⟩ := hc c hcl'
    have e₁ : (ι.subst σ).args.codeSk b = ι.args.codeSk c := by
      simp [hcv, Ty.resolve, Ty.skelIn, Ty.subst]
    have e₂ : (ι.subst σ).args.codeAtoms b = ι.args.codeAtoms c := by
      simp [hcv, Ty.resolve, Ty.atomsIn]
    have e₃ : (ι.subst σ).args.ty b = ι.args.ty c := by
      rw [Interp.subst_ty, hcv, shareIn_var]
    refine ⟨τ, ρ, hi, hn, ?_⟩
    rw [e₁, e₂, e₃]
    exact hrd

/-- **The reading of an instance is live** in the context widened by the readings' names. -/
theorem inst_live {σ : Subst} {N : List Lifetime} {Γ : LftCtx} {U : Ty} (hU : U.LiveLifetimes Γ)
    (hΓ : ∀ x ∈ Γ.live, σ.lftVars x = some x)
    (hR : ∀ a ∈ U.allTypeVars, none ∉ (σ.tyVars a).slots ∧ ∀ x ∈ (σ.tyVars a).lifetimes, x ∈ N)
    (s : SymbolicId → Literal.Ty → Literal.Val) :
    ((U.subst σ).resolveIte s).LiveLifetimes (Γ.addLives N) := by
  apply Ty.LiveLifetimes.resolveIte
  apply Ty.liveLifetimes_of_slots
  have e : (U.subst σ).slots = U.atomsIn (fun x => id (x.bind σ.lftVars))
      (fun a => (σ.tyVars a).atomsIn id (fun _ => [])) := by
    rw [← Ty.atomsIn_subst, ← Ty.slots_map_eq_atomsIn, List.map_id]
  rw [e]
  refine Ty.atomsIn_forall U (fun x hx => ?_) (fun a ha y hy => ?_)
  · have hl := Ty.slots_live U hU x hx
    rcases x with _ | y
    · exact absurd hl (by simp [LftLiveOpt])
    · have hy : y ∈ Γ.live := hl
      simp only [id, Option.bind_some, hΓ y hy]
      show y ∈ (Γ.addLives N).live
      rw [LftCtx.addLives_live]; exact Finset.mem_union_left _ hy
  · rw [← Ty.slots_map_eq_atomsIn, List.map_id] at hy
    rcases y with _ | y
    · exact absurd hy (hR a ha).1
    · show y ∈ (Γ.addLives N).live
      rw [LftCtx.addLives_live]
      exact Finset.mem_union_right _ (List.mem_toFinset.2 ((hR a ha).2 y (Ty.mem_lifetimes_of_slot _ hy)))

/-- **The code of an instance's reading** is the code of the type: the variables' codes read through `ρ`. -/
theorem inst_code {σ : Subst} {ρ : Option Lifetime → A} (h0 : ρ none = ι.lft none) {T : Ty}
    (hX : ∀ x ∈ T.fullLifetimes, σ.lftVars x = some x ∧ ρ (some x) = ι.lft (some x))
    (hR : ∀ a ∈ T.allTypeVars, (σ.tyVars a).resolveIte (fun _ _ => default) = σ.tyVars a ∧
      ((σ.tyVars a).resolve fun _ _ => default).skel = ι.args.codeSk a ∧
      (σ.tyVars a).slots.map ρ = ι.args.codeAtoms a) :
    ((((T.subst σ).resolveIte ι.sym).resolve fun _ _ => default).skel = (T.resolve ι.sym).skelIn ι.args.codeSk) ∧
      ((T.subst σ).resolveIte ι.sym).slots.map ρ = (T.resolve ι.sym).atomsIn ι.lft ι.args.codeAtoms := by
  refine ⟨?_, ?_⟩
  · rw [Ty.resolve_resolveIte_any, Ty.resolve_subst, Ty.skel_eq_subst, Ty.skelIn,
      Ty.subst_comp (T.resolve ι.sym) (σ.resolve ι.sym) _
        ⟨fun _ => none, fun a => ((σ.resolve ι.sym).tyVars a).subst ⟨fun _ => none, Ty.var⟩⟩
        (fun α => by cases (σ.resolve ι.sym).lftVars α <;> rfl) (fun _ => rfl)]
    refine subst_congr_allTypeVars _ _ _ rfl fun a ha => ?_
    have ha' := Ty.allTypeVars_resolve ι.sym T ha
    change ((σ.tyVars a).resolve ι.sym).subst _ = _
    rw [← Ty.skel_eq_subst, Ty.resolve_of_iteFree _ _ (hR a ha').1]
    exact (hR a ha').2.1
  · rw [Ty.slots_resolveIte_eq_resolve, Ty.resolve_subst, Ty.slots_map_eq_atomsIn, Ty.atomsIn_subst]
    refine Ty.atomsIn_congr _ (fun x hx => ?_) (fun a ha => ?_)
    · rcases x with _ | n
      · exact h0
      · have hn : n ∈ T.fullLifetimes :=
          Ty.lifetimes_subset_fullLifetimes _ (Ty.mem_lifetimes_of_slot_resolve (sym := ι.sym) T hx)
        change ρ ((some n).bind (σ.resolve ι.sym).lftVars) = ι.lft (some n)
        have e : (σ.resolve ι.sym).lftVars n = σ.lftVars n := rfl
        rw [Option.bind_some, e, (hX n hn).1]
        exact (hX n hn).2
    · have ha' := Ty.allTypeVars_resolve ι.sym T ha
      obtain ⟨hi, -, hs⟩ := hR a ha'
      change ((σ.tyVars a).resolve ι.sym).atomsIn _ _ = _
      rw [← Ty.slots_map_eq_atomsIn, Ty.resolve_of_iteFree _ _ hi, ← Ty.slots_resolveIte_eq_resolve, hi, hs]

/-- **The reading of a pointer type at a call** (§70 as revised). The variables of a well-formed type of closed layout
    are sent to their realisations, read by ONE naming `ρ` which is `ι`'s on `X` and outside the readings' names
    `N` (apart from `X`, read at code atoms); the instance, its conditionals resolved, reads the node of the type, and
    every subterm is translated alike by `ι` and by its instance under `ρ`, its liveness carried to `Γ` widened by
    `N`. -/
theorem CodesOk.ptrPack (hD : Adts.decls.WellFormed) (hc : CodesOk ι w) {Δ : TyVarCtx} {vs : List String}
    (hvs : ∀ a ∈ Δ.names, a ∈ vs) {T : Ty} (hT : T.WellFormed Adts.decls Δ) (hcl : (ι.shapeOf T).Closed)
    (X : Finset Lifetime) (hXT : ∀ x ∈ T.fullLifetimes, x ∈ X) :
    ∃ (σ : Subst) (ρ : Option Lifetime → A) (N : List Lifetime),
      ρ none = ι.lft none ∧
      (∀ x ∈ X, σ.lftVars x = some x ∧ ρ (some x) = ι.lft (some x)) ∧
      (∀ x ∈ N, x ∉ X) ∧
      (∀ x, x ∉ N → ρ (some x) = ι.lft (some x)) ∧
      (∀ x ∈ N, ∃ a, ρ (some x) ∈ ι.args.codeAtoms a) ∧
      ((T.subst σ).resolveIte ι.sym).WellFormed Adts.decls TyVarCtx.empty ∧
      ((T.subst σ).resolveIte ι.sym).ReadsCode ((T.resolve ι.sym).skelIn ι.args.codeSk) (ι.shapeOf T) ∧
      ((T.subst σ).resolveIte ι.sym).slots.map ρ = (T.resolve ι.sym).atomsIn ι.lft ι.args.codeAtoms ∧
      (∀ {U : Ty}, U.WellFormed Adts.decls Δ → U.allTypeVars ⊆ T.allTypeVars → (∀ x ∈ U.fullLifetimes, x ∈ X) →
        shareIn ι U = shareIn { ι with lft := ρ } ((U.subst σ).resolveIte ι.sym)) ∧
      (∀ {U : Ty} {Γ : LftCtx}, U.allTypeVars ⊆ T.allTypeVars → U.LiveLifetimes Γ → (∀ x ∈ Γ.live, x ∈ X) →
        ((U.subst σ).resolveIte ι.sym).LiveLifetimes (Γ.addLives N)) ∧
      ∃ (Td : TypeDecl) (θs : List Ty), (∀ t ∈ θs, t.Closed) ∧
        ∀ U : Ty, (∀ x ∈ U.fullLifetimes, x ∈ X) → U.subst σ = U.substTy Td θs := by
  classical
  set Tv := T.allTypeVars.toList with hTvdef
  have hTv : ∀ a ∈ Tv, (ι.args.shp a).Closed := fun a ha => by
    by_contra hn
    exact Shape.not_closed_shapeSubst (hT.mentions hD a (Finset.mem_toList.1 ha)) hn hcl
  have hTvs : ∀ a ∈ T.allTypeVars, a ∈ vs := fun a ha => hvs a (allTypeVars_of_wellFormed hT a ha)
  obtain ⟨σ, ρ, h0, hX, hout, hall, hR, hwfU, hTd⟩ :=
    hc.inst hD Tv vs (Finset.nodup_toList _) hTv (fun a ha => hTvs a (Finset.mem_toList.1 ha)) X
  have hRa : ∀ a ∈ T.allTypeVars, (σ.tyVars a).allTypeVars = ∅ ∧ none ∉ (σ.tyVars a).slots ∧
      (∀ x ∈ (σ.tyVars a).fullLifetimes, x ∉ X) ∧
      CodeReading (ι.args.codeSk a) (ι.args.codeAtoms a) (ι.lft none) (ι.args.ty a) (σ.tyVars a) ρ :=
    fun a ha => hR a (Finset.mem_toList.2 ha) (hTvs a ha)
  set N : List Lifetime := Tv.flatMap fun a => (σ.tyVars a).lifetimes.toList with hNdef
  have hmemN : ∀ x, x ∈ N ↔ ∃ a ∈ T.allTypeVars, x ∈ (σ.tyVars a).lifetimes := fun x => by
    simp [hNdef, Tv]
  have hshp : ∀ a ∈ T.allTypeVars, (σ.tyVars a).shape = ι.args.shp a := fun a ha => by
    obtain ⟨hv, -, -, -, -, -, -, hsh, -⟩ := hRa a ha
    have hl := congrArg Share.layout hsh
    rw [layout_shareIn, ι.args.ty_layout] at hl
    rw [Layout.ofShape_injective hl]
    exact (shapeSubst_var _).symm
  have hw := hwfU hT hvs
  refine ⟨σ, ρ, N, h0, hX, fun x hx hxX => ?_, fun x hx => hout x fun a ha h => hx ((hmemN x).2 ⟨a,
    Finset.mem_toList.1 ha, h⟩), fun x hx => ?_, hw.resolveIte ι.sym, ⟨Ty.resolveIte_resolveIte_any _ _ _, ?_, ?_⟩,
    ?_, fun {U} hU hUv hUX => ?_, fun {U Γ} hUv hU hΓ => ?_, hTd⟩
  · obtain ⟨a, ha, hxa⟩ := (hmemN x).1 hx
    exact (hRa a ha).2.2.1 x (Ty.lifetimes_subset_fullLifetimes _ hxa) hxX
  · obtain ⟨a, ha, hxa⟩ := (hmemN x).1 hx
    refine ⟨a, ?_⟩
    rw [← (hRa a ha).2.2.2.2.2.1]
    exact List.mem_map_of_mem (Ty.slot_of_mem_lifetimes _ hxa)
  · exact (inst_code h0 (fun x hx => hX x (hXT x hx)) fun a ha =>
      ⟨(hall a).2 _, (hRa a ha).2.2.2.2.1, (hRa a ha).2.2.2.2.2.1⟩).1
  · rw [hw.formed.shape_resolveIte, Ty.shape_subst]
    unfold Interp.shapeOf
    exact shapeSubst_shape_congr T fun a ha => hshp a ha
  · exact (inst_code h0 (fun x hx => hX x (hXT x hx)) fun a ha =>
      ⟨(hall a).2 _, (hRa a ha).2.2.2.2.1, (hRa a ha).2.2.2.2.2.1⟩).2
  · rw [shareIn_resolveIte { ι with lft := ρ } (hwfU hU hvs).formed]
    exact shareIn_subst_real h0 hU (fun x hx => hX x (hUX x hx)) fun a ha =>
      ⟨(hRa a (hUv ha)).1, (hall a).2 _, (hRa a (hUv ha)).2.2.2⟩
  · exact inst_live hU (fun x hx => (hX x (hΓ x hx)).1) (fun a ha =>
      ⟨(hRa a (hUv ha)).2.1, fun x hx => (hmemN x).2 ⟨a, hUv ha, hx⟩⟩) ι.sym

theorem shapeOf_of_shareIn_eq {ρ : Option Lifetime → A} {U R : Ty}
    (h : shareIn ι U = shareIn { ι with lft := ρ } R) : ι.shapeOf U = ι.shapeOf R := by
  have hl := congrArg Share.layout h
  rw [layout_shareIn, layout_shareIn] at hl
  exact Layout.ofShape_injective hl

theorem fnPtr_allTypeVars_arg {n : Nat} {C : List LftVarConstraint} {τs : List Ty} {τo t : Ty} (ht : t ∈ τs) :
    t.allTypeVars ⊆ (Ty.fnPtr n C τs τo).allTypeVars := fun a ha => by
  simp only [Ty.allTypeVars, Finset.mem_union, mem_foldl_allTypeVars_empty]
  exact .inl ⟨t, ht, ha⟩

theorem fnPtr_allTypeVars_out {n : Nat} {C : List LftVarConstraint} {τs : List Ty} {τo : Ty} :
    τo.allTypeVars ⊆ (Ty.fnPtr n C τs τo).allTypeVars := fun a ha => by
  simp only [Ty.allTypeVars, Finset.mem_union]
  exact .inr ha

end Realize

end BorrowCheck.BL
