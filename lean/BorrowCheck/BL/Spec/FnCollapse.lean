module

public import BorrowCheck.BL.Spec.FnCode
public import BorrowCheck.BL.Spec.AnnEq
public import BorrowCheck.BC.Proofs.SigRename

@[expose] public section

set_option linter.unusedSectionVars false

/-! Two readings of one pointer code: a type is determined, under a renaming of its free lifetimes, by its skeleton
    and the renamed slots. Readings with equal skeletons whose slots the renaming sends to the same names become
    one type. -/

namespace BorrowCheck.BC

theorem List.map_append_inj {α β : Type*} {f g : α → β} {l₁ l₂ m₁ m₂ : List α} (hl : l₁.length = m₁.length)
    (h : (l₁ ++ l₂).map f = (m₁ ++ m₂).map g) : l₁.map f = m₁.map g ∧ l₂.map f = m₂.map g := by
  rw [List.map_append, List.map_append] at h
  exact List.append_inj h (by simp [hl])

theorem LftVar.slot_length_of_erase {α₁ α : Option LftVar}
    (h : LftVar.mapFree (fun _ => none) α₁ = LftVar.mapFree (fun _ => none) α) :
    (LftVar.slot α₁).length = (LftVar.slot α).length := by
  have := congrArg (fun x => (LftVar.slot x).length) h
  simpa only [LftVar.slot_mapFree, List.length_map] using this

theorem LftVar.mapFree_eq_of_slot {c₁ c₂ : Option Lifetime → Option Lifetime} :
    ∀ {α₁ α : Option LftVar}, LftVar.mapFree (fun _ => none) α₁ = LftVar.mapFree (fun _ => none) α →
      (LftVar.slot α₁).map c₁ = (LftVar.slot α).map c₂ → LftVar.mapFree c₁ α₁ = LftVar.mapFree c₂ α
  | some (.bound _), some (.bound _), h, _ => h
  | some (.bound _), some (.free _), h, _ | some (.bound _), none, h, _ => by
    simp [LftVar.mapFree, LftVar.ofOpt] at h
  | some (.free _), some (.bound _), h, _ | none, some (.bound _), h, _ => by
    simp [LftVar.mapFree, LftVar.ofOpt] at h
  | some (.free _), some (.free _), _, hs | some (.free _), none, _, hs | none, some (.free _), _, hs
  | none, none, _, hs => by
    simp only [LftVar.slot, LftVar.toFree?, List.map_cons, List.map_nil, List.cons.injEq, and_true] at hs
    simp only [LftVar.mapFree, hs]

theorem LftVars.mapFree_eq_of_slots {c₁ c₂ : Option Lifetime → Option Lifetime} :
    ∀ {αs₁ αs : List (Option LftVar)}, αs₁.map (LftVar.mapFree fun _ => none) = αs.map (LftVar.mapFree fun _ => none) →
      (αs₁.flatMap LftVar.slot).map c₁ = (αs.flatMap LftVar.slot).map c₂ →
      αs₁.map (LftVar.mapFree c₁) = αs.map (LftVar.mapFree c₂)
  | [], [], _, _ => rfl
  | [], _ :: _, h, _ | _ :: _, [], h, _ => by simp at h
  | α₁ :: αs₁, α :: αs, h, hs => by
    simp only [List.map_cons, List.cons.injEq] at h
    simp only [List.flatMap_cons] at hs
    have e := List.map_append_inj (LftVar.slot_length_of_erase h.1) hs
    simp only [List.map_cons, List.cons.injEq]
    exact ⟨LftVar.mapFree_eq_of_slot h.1 e.1, LftVars.mapFree_eq_of_slots h.2 e.2⟩

theorem Ty.slots_length_of_skel {τ₁ τ : Ty} (h : τ₁.skel = τ.skel) : τ₁.slots.length = τ.slots.length := by
  have := congrArg (fun x => x.slots.length) h
  simpa only [Ty.skel, Ty.slots_mapOptLifetimes, List.length_map] using this

theorem LftVarConstraint.slots_length_of_erase {C₁ C : List LftVarConstraint}
    (h : LftVarConstraint.mapFree (fun _ => none) C₁ = LftVarConstraint.mapFree (fun _ => none) C) :
    (LftVarConstraint.slots C₁).length = (LftVarConstraint.slots C).length := by
  have := congrArg (fun x => (LftVarConstraint.slots x).length) h
  simpa only [LftVarConstraint.slots_mapFree, List.length_map] using this

theorem LftVarConstraint.mapFree_eq_of_slots {c₁ c₂ : Option Lifetime → Option Lifetime} :
    ∀ {C₁ C : List LftVarConstraint},
      LftVarConstraint.mapFree (fun _ => none) C₁ = LftVarConstraint.mapFree (fun _ => none) C →
      (LftVarConstraint.slots C₁).map c₁ = (LftVarConstraint.slots C).map c₂ →
      LftVarConstraint.mapFree c₁ C₁ = LftVarConstraint.mapFree c₂ C
  | [], [], _, _ => rfl
  | [], _ :: _, h, _ | _ :: _, [], h, _ => by simp [LftVarConstraint.mapFree] at h
  | x₁ :: C₁, x :: C, h, hs => by
    simp only [LftVarConstraint.mapFree, List.map_cons, List.cons.injEq, LftVarConstraint.mk.injEq] at h
    obtain ⟨⟨hs₁, hl₁⟩, ht⟩ := h
    simp only [LftVarConstraint.slots, List.flatMap_cons] at hs
    have e₁ := List.map_append_inj (by
      simp only [List.length_append, LftVar.slot_length_of_erase hs₁, LftVar.slot_length_of_erase hl₁]) hs
    have e₂ := List.map_append_inj (LftVar.slot_length_of_erase hs₁) e₁.1
    have ih := LftVarConstraint.mapFree_eq_of_slots (C₁ := C₁) (C := C) (by simpa [LftVarConstraint.mapFree] using ht)
      (by simpa [LftVarConstraint.slots] using e₁.2)
    simp only [LftVarConstraint.mapFree, List.map_cons, List.cons.injEq, LftVarConstraint.mk.injEq]
    exact ⟨⟨LftVar.mapFree_eq_of_slot hs₁ e₂.1, LftVar.mapFree_eq_of_slot hl₁ e₂.2⟩,
      by simpa [LftVarConstraint.mapFree] using ih⟩

section Determined
variable {c₁ c₂ : Option Lifetime → Option Lifetime}

/-- The statement for one type: under `c₁` and `c₂`, a type is determined by its skeleton and its renamed slots,
    up to annotation lifetimes. -/
def Ty.SlotDet (c₁ c₂ : Option Lifetime → Option Lifetime) (τ₁ : Ty) : Prop :=
  ∀ τ : Ty, τ₁.mapOptLifetimes (fun _ => none) = τ.mapOptLifetimes (fun _ => none) →
    τ₁.slots.map c₁ = τ.slots.map c₂ → Ty.AnnEq (τ₁.mapOptLifetimes c₁) (τ.mapOptLifetimes c₂)

theorem Ty.slots_length_of_erase {τ₁ τ : Ty}
    (h : τ₁.mapOptLifetimes (fun _ => none) = τ.mapOptLifetimes (fun _ => none)) :
    τ₁.slots.length = τ.slots.length := Ty.slots_length_of_skel h

theorem Tys.slotDet : ∀ {τs₁ : List Ty}, (∀ τ₁ ∈ τs₁, Ty.SlotDet c₁ c₂ τ₁) → ∀ {τs : List Ty},
    τs₁.map (Ty.mapOptLifetimes fun _ => none) = τs.map (Ty.mapOptLifetimes fun _ => none) →
    (τs₁.flatMap Ty.slots).map c₁ = (τs.flatMap Ty.slots).map c₂ →
    τs₁.map (fun x => (x.mapOptLifetimes c₁).eraseAnn) = τs.map (fun x => (x.mapOptLifetimes c₂).eraseAnn)
  | [], _, [], _, _ => rfl
  | [], _, _ :: _, h, _ | _ :: _, _, [], h, _ => by simp at h
  | τ₁ :: τs₁, ih, τ :: τs, h, hs => by
    simp only [List.map_cons, List.cons.injEq] at h
    simp only [List.flatMap_cons] at hs
    have e := List.map_append_inj (Ty.slots_length_of_erase h.1) hs
    simp only [List.map_cons, List.cons.injEq]
    exact ⟨ih τ₁ List.mem_cons_self τ h.1 e.1,
      Tys.slotDet (fun x hx => ih x (List.mem_cons_of_mem _ hx)) h.2 e.2⟩

theorem Variants.slotDet : ∀ {V₁ : List (Option (List Ty))},
    (∀ υs, some υs ∈ V₁ → ∀ υ ∈ υs, Ty.SlotDet c₁ c₂ υ) → ∀ {V : List (Option (List Ty))},
    V₁.map (Option.map (List.map (Ty.mapOptLifetimes fun _ => none))) =
      V.map (Option.map (List.map (Ty.mapOptLifetimes fun _ => none))) →
    (Variants.slots V₁).map c₁ = (Variants.slots V).map c₂ →
    V₁.map (Option.map (List.map (Ty.eraseAnn ∘ Ty.mapOptLifetimes c₁))) =
      V.map (Option.map (List.map (Ty.eraseAnn ∘ Ty.mapOptLifetimes c₂)))
  | [], _, [], _, _ => rfl
  | [], _, _ :: _, h, _ | _ :: _, _, [], h, _ => by simp at h
  | none :: V₁, ih, none :: V, h, hs => by
      simp only [List.map_cons, List.cons.injEq, Option.map_none, true_and] at h ⊢
      exact Variants.slotDet (fun υs hυs => ih υs (List.mem_cons_of_mem _ hυs)) h hs
  | none :: _, _, some _ :: _, h, _ | some _ :: _, _, none :: _, h, _ => by simp at h
  | some υs₁ :: V₁, ih, some υs :: V, h, hs => by
      simp only [List.map_cons, Option.map_some, Option.some.injEq, List.cons.injEq] at h ⊢
      simp only [Variants.slots, Tys.slots_eq] at hs
      have hlen : (υs₁.flatMap Ty.slots).length = (υs.flatMap Ty.slots).length := by
        have := congrArg (fun x => (x.flatMap Ty.slots).length) h.1
        simpa [List.flatMap_map, Ty.slots_mapOptLifetimes] using this
      have e := List.map_append_inj hlen hs
      exact ⟨Tys.slotDet (ih υs₁ List.mem_cons_self) h.1 e.1,
        Variants.slotDet (fun υs' hυs' => ih υs' (List.mem_cons_of_mem _ hυs')) h.2 e.2⟩

theorem Ty.slotDet : ∀ τ₁ : Ty, Ty.SlotDet c₁ c₂ τ₁ := by
  intro τ₁
  induction τ₁ using Ty.induct with
  | lit l => intro τ h _; cases τ <;> simp_all [Ty.AnnEq, Ty.eraseAnn, Ty.mapOptLifetimes]
  | var x => intro τ h _; cases τ <;> simp_all [Ty.AnnEq, Ty.eraseAnn, Ty.mapOptLifetimes]
  | symbolic s l => intro τ h _; cases τ <;> simp_all [Ty.AnnEq, Ty.eraseAnn, Ty.mapOptLifetimes]
  | box τ₁ ih =>
    intro τ h hs; cases τ <;> simp only [Ty.AnnEq, Ty.eraseAnn, Ty.mapOptLifetimes, reduceCtorEq, Ty.box.injEq] at h ⊢
    exact ih _ h hs
  | bot τ₁ _ =>
    intro τ h _; cases τ <;> simp only [Ty.AnnEq, Ty.eraseAnn, Ty.mapOptLifetimes, reduceCtorEq, Ty.bot.injEq] at h ⊢
    rw [Ty.skel_mapOptLifetimes, Ty.skel_mapOptLifetimes]; exact h
  | mutLoan α τ₁ ih =>
    intro τ h hs; cases τ <;> simp only [Ty.AnnEq, Ty.eraseAnn, Ty.mapOptLifetimes, reduceCtorEq, Ty.mutLoan.injEq] at h ⊢
    simp only [Ty.slots] at hs
    have e := List.map_append_inj (LftVar.slot_length_of_erase h.1) hs
    exact ⟨LftVar.mapFree_eq_of_slot h.1 e.1, ih _ h.2 e.2⟩
  | shrBorrow α τ₁ ih =>
    intro τ h hs; cases τ <;> simp only [Ty.AnnEq, Ty.eraseAnn, Ty.mapOptLifetimes, reduceCtorEq, Ty.shrBorrow.injEq] at h ⊢
    simp only [Ty.slots] at hs
    have e := List.map_append_inj (LftVar.slot_length_of_erase h.1) hs
    exact ⟨LftVar.mapFree_eq_of_slot h.1 e.1, ih _ h.2 e.2⟩
  | shrLoan α τ₁ ih =>
    intro τ h hs; cases τ <;> simp only [Ty.AnnEq, Ty.eraseAnn, Ty.mapOptLifetimes, reduceCtorEq, Ty.shrLoan.injEq] at h ⊢
    simp only [Ty.slots] at hs
    have e := List.map_append_inj (LftVar.slot_length_of_erase h.1) hs
    exact ⟨LftVar.mapFree_eq_of_slot h.1 e.1, ih _ h.2 e.2⟩
  | mutBorrow α p q ihp ihq =>
    intro τ h hs; cases τ <;> simp only [Ty.AnnEq, Ty.eraseAnn, Ty.mapOptLifetimes, reduceCtorEq, Ty.mutBorrow.injEq] at h ⊢
    simp only [Ty.slots] at hs
    have e := List.map_append_inj (by simp only [List.length_append, LftVar.slot_length_of_erase h.1,
      Ty.slots_length_of_erase h.2.1]) hs
    have e' := List.map_append_inj (LftVar.slot_length_of_erase h.1) e.1
    exact ⟨LftVar.mapFree_eq_of_slot h.1 e'.1, ihp _ h.2.1 e'.2, ihq _ h.2.2 e.2⟩
  | resBorrow α p β f ihp ihf =>
    intro τ h hs; cases τ <;> simp only [Ty.AnnEq, Ty.eraseAnn, Ty.mapOptLifetimes, reduceCtorEq, Ty.resBorrow.injEq] at h ⊢
    simp only [Ty.slots] at hs
    have e := List.map_append_inj (by simp only [List.length_append, LftVar.slot_length_of_erase h.1,
      Ty.slots_length_of_erase h.2.1, LftVar.slot_length_of_erase h.2.2.1]) hs
    have e₁ := List.map_append_inj (by simp only [List.length_append, LftVar.slot_length_of_erase h.1,
      Ty.slots_length_of_erase h.2.1]) e.1
    have e₂ := List.map_append_inj (LftVar.slot_length_of_erase h.1) e₁.1
    exact ⟨LftVar.mapFree_eq_of_slot h.1 e₂.1, ihp _ h.2.1 e₂.2, LftVar.mapFree_eq_of_slot h.2.2.1 e₁.2,
      ihf _ h.2.2.2 e.2⟩
  | resLoan α p q β f ihp ihq ihf =>
    intro τ h hs; cases τ <;> simp only [Ty.AnnEq, Ty.eraseAnn, Ty.mapOptLifetimes, reduceCtorEq, Ty.resLoan.injEq] at h ⊢
    simp only [Ty.slots] at hs
    have e := List.map_append_inj (by simp only [List.length_append, LftVar.slot_length_of_erase h.1,
      Ty.slots_length_of_erase h.2.1, Ty.slots_length_of_erase h.2.2.1, LftVar.slot_length_of_erase h.2.2.2.1]) hs
    have e₁ := List.map_append_inj (by simp only [List.length_append, LftVar.slot_length_of_erase h.1,
      Ty.slots_length_of_erase h.2.1, Ty.slots_length_of_erase h.2.2.1]) e.1
    have e₂ := List.map_append_inj (by simp only [List.length_append, LftVar.slot_length_of_erase h.1,
      Ty.slots_length_of_erase h.2.1]) e₁.1
    have e₃ := List.map_append_inj (LftVar.slot_length_of_erase h.1) e₂.1
    exact ⟨LftVar.mapFree_eq_of_slot h.1 e₃.1, ihp _ h.2.1 e₃.2, ihq _ h.2.2.1 e₂.2,
      LftVar.mapFree_eq_of_slot h.2.2.2.1 e₁.2, ihf _ h.2.2.2.2 e.2⟩
  | ifThenElse s τ₀ τ₁ ih₀ ih₁ =>
    intro τ h hs; cases τ <;> simp only [Ty.AnnEq, Ty.eraseAnn, Ty.mapOptLifetimes, reduceCtorEq, Ty.ifThenElse.injEq] at h ⊢
    simp only [Ty.slots] at hs
    have e := List.map_append_inj (Ty.slots_length_of_erase h.2.1) hs
    exact ⟨h.1, ih₀ _ h.2.1 e.1, ih₁ _ h.2.2 e.2⟩
  | tuple τs₁ ih =>
    intro τ h hs; cases τ <;> simp only [Ty.AnnEq, Ty.eraseAnn, Ty.mapOptLifetimes, reduceCtorEq, List.map_map, Function.comp_def, Ty.tuple.injEq] at h ⊢
    simp only [Ty.slots, Tys.slots_eq] at hs
    exact Tys.slotDet ih h hs
  | adt T αs τs₁ ih =>
    intro τ h hs; cases τ <;> simp only [Ty.AnnEq, Ty.eraseAnn, Ty.mapOptLifetimes, reduceCtorEq, List.map_map, Function.comp_def, Ty.adt.injEq] at h ⊢
    rename_i T' αs' τs'
    simp only [Ty.slots, Tys.slots_eq] at hs
    have hl : (αs.flatMap LftVar.slot).length = (αs'.flatMap LftVar.slot).length := by
      have := congrArg (fun x => (x.flatMap LftVar.slot).length) h.2.1
      simpa [List.flatMap_map, LftVar.slot_mapFree] using this
    have e := List.map_append_inj hl hs
    exact ⟨h.1, LftVars.mapFree_eq_of_slots h.2.1 e.1, Tys.slotDet ih h.2.2 e.2⟩
  | cons T n τs₁ υs₁ _ ihυ =>
    intro τ h hs; cases τ <;> simp only [Ty.AnnEq, Ty.eraseAnn, Ty.mapOptLifetimes, reduceCtorEq, List.map_map, Function.comp_def, Ty.cons.injEq] at h ⊢
    simp only [Ty.slots, Tys.slots_eq] at hs
    refine ⟨h.1, h.2.1, ?_, Tys.slotDet ihυ h.2.2.2 hs⟩
    simp only [Ty.skel_mapOptLifetimes]
    exact h.2.2.1
  | fnPtr n C τs₁ τ₁ ihs ih =>
    intro τ h hs; cases τ <;> simp only [Ty.AnnEq, Ty.eraseAnn, Ty.mapOptLifetimes, reduceCtorEq, List.map_map, Function.comp_def, Ty.fnPtr.injEq] at h ⊢
    rename_i n' C' τs' τ'
    simp only [Ty.slots, Tys.slots_eq] at hs
    have hl : (τs₁.flatMap Ty.slots).length = (τs'.flatMap Ty.slots).length := by
      have := congrArg (fun x => (x.flatMap Ty.slots).length) h.2.2.1
      simpa [List.flatMap_map, Ty.slots_mapOptLifetimes] using this
    have e := List.map_append_inj (by simp only [List.length_append,
      LftVarConstraint.slots_length_of_erase h.2.1, hl]) hs
    have e' := List.map_append_inj (LftVarConstraint.slots_length_of_erase h.2.1) e.1
    exact ⟨h.1, LftVarConstraint.mapFree_eq_of_slots h.2.1 e'.1, Tys.slotDet ihs h.2.2.1 e'.2, ih _ h.2.2.2 e.2⟩
  | variants T τs₁ V₁ _ ihV =>
    intro τ h hs
    cases τ with
    | variants T' τs' V' =>
        rw [Ty.mapOptLifetimes_variants, Ty.mapOptLifetimes_variants] at h
        simp only [Ty.variants.injEq] at h
        rw [Ty.AnnEq, Ty.mapOptLifetimes_variants, Ty.mapOptLifetimes_variants,
          Ty.eraseAnn_variants, Ty.eraseAnn_variants, Variants.map_optMap_map, Variants.map_optMap_map]
        simp only [Ty.variants.injEq, List.map_map]
        simp only [Ty.slots] at hs
        refine ⟨h.1, ?_, Variants.slotDet ihV h.2.2 hs⟩
        simp only [Function.comp_def, Ty.skel_mapOptLifetimes]
        exact h.2.1
    | _ => simp [Ty.mapOptLifetimes] at h

/-- Two readings with equal skeletons whose slots `c` sends to the same names are one type after `c`, up to
    annotation lifetimes. -/
theorem Ty.annEq_of_reading {τ₁ τ : Ty} (hk : τ₁.skel = τ.skel) (hs : τ₁.slots.map c₁ = τ.slots.map c₂) :
    Ty.AnnEq (τ₁.mapOptLifetimes c₁) (τ.mapOptLifetimes c₂) :=
  Ty.slotDet τ₁ τ hk hs

end Determined

/-! ### The signature under a collapse that keeps its binders -/

section SigCollapse
variable {σ : Lifetime → Lifetime} {βs : List Lifetime}

theorem LftVar.closeLft_rename' (hidx : ∀ α, (βs.map σ).idxOf? (σ α) = βs.idxOf? α) (k : Nat) (a : LftVar) :
    (LftVar.close βs k a).rename σ = LftVar.close (βs.map σ) k (a.rename σ) := by
  cases a with
  | free α =>
    simp only [LftVar.close, LftVar.rename, hidx]
    cases βs.idxOf? α <;> rfl
  | bound b => rfl

theorem LftVarConstraint.closeLft_substLifetimes' (hidx : ∀ α, (βs.map σ).idxOf? (σ α) = βs.idxOf? α)
    (k : Nat) (C : List LftVarConstraint) :
    LftVarConstraint.substLifetimes σ (LftVarConstraint.close βs k C) =
      LftVarConstraint.close (βs.map σ) k (LftVarConstraint.substLifetimes σ C) := by
  simp only [LftVarConstraint.substLifetimes, LftVarConstraint.close, List.map_map,
    Function.comp_def, Option.map_map]
  refine List.map_congr_left (fun c _ => ?_)
  simp only [LftVar.closeLft_rename' hidx]

theorem Ty.closeLft_substLifetimes' (hidx : ∀ α, (βs.map σ).idxOf? (σ α) = βs.idxOf? α) (τ : Ty) :
    ∀ k, (τ.close βs k).substLifetimes σ = (τ.substLifetimes σ).close (βs.map σ) k := by
  have hopt : ∀ k (a : Option LftVar),
      (a.map (LftVar.close βs k)).map (LftVar.rename σ) =
        (a.map (LftVar.rename σ)).map (LftVar.close (βs.map σ) k) := by
    intro k a
    cases a with
    | none => rfl
    | some a => simp only [Option.map_some, LftVar.closeLft_rename' hidx]
  have hlist : ∀ (τs : List Ty),
      (∀ τ ∈ τs, ∀ k, (τ.close βs k).substLifetimes σ =
        (τ.substLifetimes σ).close (βs.map σ) k) →
      ∀ k, (τs.map (Ty.close βs k)).map (Ty.substLifetimes σ) =
        (τs.map (Ty.substLifetimes σ)).map (Ty.close (βs.map σ) k) := by
    intro τs ih k
    simp only [List.map_map]
    exact List.map_congr_left (fun τ hτ => ih τ hτ k)
  induction τ using Ty.induct with
  | lit | var | symbolic => intro k; simp only [Ty.close, Ty.substLifetimes]
  | tuple τs ih =>
      intro k; simp only [Ty.close, Ty.substLifetimes, hlist τs ih k]
  | mutBorrow α p c ihp ihc =>
      intro k; simp only [Ty.close, Ty.substLifetimes, hopt, ihp, ihc]
  | shrBorrow α τ ih =>
      intro k; simp only [Ty.close, Ty.substLifetimes, hopt, ih]
  | mutLoan α τ ih =>
      intro k; simp only [Ty.close, Ty.substLifetimes, hopt, ih]
  | shrLoan α τ ih =>
      intro k; simp only [Ty.close, Ty.substLifetimes, hopt, ih]
  | resLoan α p c β f ihp ihc ihf =>
      intro k; simp only [Ty.close, Ty.substLifetimes, hopt, ihp, ihc, ihf]
  | resBorrow α p β f ihp ihf =>
      intro k; simp only [Ty.close, Ty.substLifetimes, hopt, ihp, ihf]
  | box τ ih => intro k; simp only [Ty.close, Ty.substLifetimes, ih]
  | bot τ ih => intro k; simp only [Ty.close, Ty.substLifetimes, ih]
  | adt T αs τs ih =>
      intro k
      simp only [Ty.close, Ty.substLifetimes, hlist τs ih k, List.map_map,
        Function.comp_def, hopt]
  | cons T n τs υs ihτ ihυ =>
      intro k; simp only [Ty.close, Ty.substLifetimes, hlist τs ihτ k, hlist υs ihυ k]
  | fnPtr n C τs τ ihs ih =>
      intro k
      simp only [Ty.close, Ty.substLifetimes_fnPtr, hlist τs ihs (k + 1), ih (k + 1),
        LftVarConstraint.closeLft_substLifetimes' hidx]
  | ifThenElse s τ₀ τ₁ ih₀ ih₁ =>
      intro k; simp only [Ty.close, Ty.substLifetimes, ih₀, ih₁]
  | variants T τs V ihτ ihV =>
      intro k
      rw [Ty.close_variants, Ty.substLifetimes_variants, Ty.substLifetimes_variants, Ty.close_variants,
        hlist τs ihτ k]
      congr 1
      exact Variants.map_optMap_comm fun υs hυs => hlist υs (ihV υs hυs) k

theorem ofOpt_rename' (σ : Lifetime → Lifetime) (a : Option Lifetime) :
    (LftVar.ofOpt a).map (LftVar.rename σ) = LftVar.ofOpt (a.map σ) := by
  rcases a with _ | a <;> rfl

/-- The instantiated signature under a renaming that keeps its binders apart (not necessarily injective). -/
theorem FunDecl.sig_substLifetimes' (hidx : ∀ α, (βs.map σ).idxOf? (σ α) = βs.idxOf? α)
    (f_d : FunDecl) (αs : List (Option Lifetime)) (τs : List Ty) :
    (f_d.sig βs αs τs).substLifetimes σ =
      f_d.sig (βs.map σ) (αs.map (Option.map σ)) (τs.map (Ty.substLifetimes σ)) := by
  simp only [FunDecl.sig_eq, Ty.substLifetimes_fnPtr, List.length_map, LftOptConstraint.close,
    LftVarConstraint.closeLft_substLifetimes' hidx, LftOptConstraint.toVar_substLifetimes,
    FunDecl.instConstraints_substLifetimes, List.map_map, Function.comp_def,
    fun τ => Ty.closeLft_substLifetimes' hidx τ 0, Ty.substDecl_substLifetimes, ofOpt_rename']

/-- A collapse that fixes the binders and sends nothing else onto them keeps their indices. -/
theorem idxOf_of_fix (hfix : ∀ β ∈ βs, σ β = β) (hback : ∀ α, σ α ∈ βs → α ∈ βs) :
    ∀ α, (βs.map σ).idxOf? (σ α) = βs.idxOf? α := by
  intro α
  have e : βs.map σ = βs := by
    conv => rhs; rw [← List.map_id βs]
    exact List.map_congr_left fun β hβ => hfix β hβ
  rw [e]
  by_cases h : α ∈ βs
  · rw [hfix α h]
  · rw [List.idxOf?_eq_none_iff.2 h, List.idxOf?_eq_none_iff.2 fun h' => h (hback α h')]

/-- A signature collapses to a signature: binders fixed and not hit, arguments collapsed. -/
theorem FunDecl.sig_collapse (hfix : ∀ β ∈ βs, σ β = β) (hback : ∀ α, σ α ∈ βs → α ∈ βs)
    (f_d : FunDecl) (κs : List (Option Lifetime)) (τs : List Ty) :
    (f_d.sig βs κs τs).substLifetimes σ = f_d.sig βs (κs.map (Option.map σ)) (τs.map (Ty.substLifetimes σ)) := by
  rw [FunDecl.sig_substLifetimes' (idxOf_of_fix hfix hback)]
  have e : βs.map σ = βs := by
    conv => rhs; rw [← List.map_id βs]
    exact List.map_congr_left fun β hβ => hfix β hβ
  rw [e]

end SigCollapse

/-! ### The image of a context under a collapse -/

section Image
variable (σ : Lifetime → Lifetime) (Γ : LftCtx) (E : Finset Lifetime)

/-- The context whose live names and constraints are the images of those of `Γ`, with the names `E` live too. -/
noncomputable def LftCtx.image : LftCtx where
  live := Γ.live.image σ ∪ E
  frozen := ∅
  constraints := Γ.constraints.image fun c => ⟨σ c.shorter, σ c.longer⟩
  frozenLive := Finset.empty_subset _
  liveValid := fun c hc => by
    obtain ⟨c₀, hc₀, rfl⟩ := Finset.mem_image.1 hc
    exact ⟨Finset.mem_union_left _ (Finset.mem_image_of_mem σ (Γ.liveValid c₀ hc₀).1),
      Finset.mem_union_left _ (Finset.mem_image_of_mem σ (Γ.liveValid c₀ hc₀).2)⟩

variable {σ Γ E}

/-- The collapse is a morphism onto the image, when it sends no name of `Γ` that is not live onto a live image and
    fixes all but finitely many names. -/
theorem LftMorph.image (hdead : ∀ x, x ∉ Γ.live → σ x ∉ Γ.live.image σ ∪ E)
    (hcof : ∃ S : Finset Lifetime, ∀ x, x ∉ S → LftMorph.FreshFor (Option.map σ) x) :
    LftMorph (Option.map σ) Γ (Γ.image σ E) where
  le _ hk := .assum (show _ ∈ Finset.image _ _ from Finset.mem_image_of_mem _ hk)
  dead x hx := .dead rfl (hdead x hx)
  none := rfl
  cofin := hcof

end Image

end BorrowCheck.BC

namespace BorrowCheck.BL.FromBC

open BorrowCheck.BC

section Image
variable {W : Type*} {A : Type} [Worlds W A] {σ : Lifetime → Lifetime} {Γ : LftCtx} {E : Finset Lifetime}
  {ρ ρ' : Option Lifetime → A} {w : W}

/-- The image is modelled by a naming that gives each name the deaths of its preimages, and dead atoms elsewhere. -/
theorem dead_image (hnone : Worlds.dead w (ρ' none) = true)
    (hout : ∀ z, z ∉ (Γ.image σ E).live → Worlds.dead w (ρ' (some z)) = true) :
    ∀ {α}, LftDead (Γ.image σ E) α → Worlds.dead w (ρ' α) = true
  | _, .dead e hx => by subst e; exact hout _ hx
  | _, .emptyDead e => by subst e; exact hnone

theorem le_image (hm : Models ρ Γ w)
    (hρ : ∀ x, ∀ u, w ≤ u → Worlds.dead u (ρ' (some (σ x))) = Worlds.dead u (ρ (some x)))
    (hnone : Worlds.dead w (ρ' none) = true)
    (hout : ∀ z, z ∉ (Γ.image σ E).live → Worlds.dead w (ρ' (some z)) = true) :
    ∀ {α β}, LftLe (Γ.image σ E) α β → ∀ u, w ≤ u → Worlds.dead u (ρ' β) = true → Worlds.dead u (ρ' α) = true
  | _, _, .refl => fun _ _ h => h
  | _, _, .assum hcm => by
    obtain ⟨c, hc, e⟩ := Finset.mem_image.1 hcm
    simp only [LftConstraint.mk.injEq] at e
    obtain ⟨rfl, rfl⟩ := e
    intro u hu h
    rw [hρ _ u hu] at h ⊢
    exact hm.le (.assum hc) u hu h
  | _, _, .trans k₁ k₂ => fun u hu h =>
    le_image hm hρ hnone hout k₁ u hu (le_image hm hρ hnone hout k₂ u hu h)
  | _, _, .deadLe h => fun _ hu _ => Worlds.dead_mono hu (dead_image hnone hout h)

/-- The image is modelled by a naming that gives each name the deaths of its preimages, and dead atoms elsewhere. -/
theorem Models.image (hm : Models ρ Γ w)
    (hρ : ∀ x, ∀ u, w ≤ u → Worlds.dead u (ρ' (some (σ x))) = Worlds.dead u (ρ (some x)))
    (hnone : Worlds.dead w (ρ' none) = true)
    (hout : ∀ z, z ∉ (Γ.image σ E).live → Worlds.dead w (ρ' (some z)) = true) :
    Models ρ' (Γ.image σ E) w :=
  ⟨fun hl => le_image hm hρ hnone hout hl, fun hα => dead_image hnone hout hα⟩

end Image

end BorrowCheck.BL.FromBC

