module

public import BorrowCheck.LLBCA.Proofs.Sim.Refinement.Constructors.ConstructorInitial
public import BorrowCheck.LLBCA.Proofs.Sim.Refinement.Constructors.ConstructorRefinesDefs
public import BorrowCheck.BC.Proofs.HR.WellFormedV
public import BorrowCheck.BC.Proofs.HR.LayoutRename
public import BorrowCheck.LLBCA.Proofs.Sim.Paths.BCUnfold

@[expose] public section

namespace BorrowCheck.BC

theorem ConstructorRefines.refl (D : DeclCtx) (v : Ty) : ConstructorRefines D v v := by
  cases v with
  | lit l | var x | adt T αs τs | bot σ | symbolic s l | ifThenElse s τ₀ τ₁ | fnPtr τs τ
  | variants T τs V =>
      simp [ConstructorRefines]
  | resLoan α p c β f =>
      cases β with
      | none => rw [ConstructorRefines]; exact ⟨rfl, rfl, rfl, ConstructorRefines.refl D f⟩
      | some β => simp [ConstructorRefines]
  | resBorrow α p β f =>
      cases β with
      | none => simp [ConstructorRefines]
      | some β => rw [ConstructorRefines]; exact ⟨rfl, rfl, rfl, ConstructorRefines.refl D p⟩
  | box σ => rw [ConstructorRefines]; exact ConstructorRefines.refl D σ
  | mutBorrow α promise σ =>
      cases α with
      | none => simp [ConstructorRefines]
      | some α => rw [ConstructorRefines]; exact ⟨rfl, rfl, ConstructorRefines.refl D σ⟩
  | shrBorrow α σ =>
      cases α with
      | none => simp [ConstructorRefines]
      | some α => rw [ConstructorRefines]; exact ⟨rfl, ConstructorRefines.refl D σ⟩
  | mutLoan α σ =>
      cases α with
      | none => rw [ConstructorRefines]; exact ConstructorRefines.refl D σ
      | some α => simp [ConstructorRefines]
  | shrLoan α σ => rw [ConstructorRefines]; exact ⟨rfl, ConstructorRefines.refl D σ⟩
  | tuple σs =>
      rw [ConstructorRefines]
      exact ⟨rfl, fun i hi hi' => ConstructorRefines.refl D σs[i]⟩
  | cons T c τs σs =>
      rw [ConstructorRefines]
      exact ⟨rfl, rfl, rfl, rfl, fun i hi hi' => ConstructorRefines.refl D σs[i]⟩
termination_by sizeOf v
decreasing_by
  all_goals
    remove_invImage_assumptions
    simp_wf <;> first
    | omega
    | have hsize := List.sizeOf_lt_of_mem (List.getElem_mem hi)
      omega

@[simp] private theorem map_toFree?_map_ofOpt (αs : List (Option Lifetime)) :
    (αs.map LftVar.ofOpt).map LftVar.toFree? = αs := by
  simp only [List.map_map, Function.comp_def, LftVar.toFree?_ofOpt, List.map_id']

/-- Constructor-only changes are shared decreases, not an assumed conversion
    from shared to ordinary subtyping. -/
theorem ConstructorRefines.sharedSubtypeRec
    {D : DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx} {old new : Ty}
    (h : ConstructorRefines D old new) (hD : D.WellFormed)
    (hw : old.WellFormed D Δ) : SharedSubtype D Δ Γ new old := by
  unfold ConstructorRefines at h
  split at h
  case h_1 =>
      exact .box rfl rfl (h.sharedSubtypeRec hD (Ty.WellFormed.box_iff.mp hw))
  case h_2 =>
      obtain ⟨rfl, rfl, h⟩ := h
      have hw' := Ty.WellFormed.mutBorrow_iff.mp hw
      obtain ⟨a, ha⟩ := LftVar.exists_monadLift_of_closed hw'.2.2.2
      rw [ha]
      exact .mutBorrow rfl rfl (.refl) (.refl) (h.sharedSubtypeRec hD
          hw'.2.2.1).of_empty_alpha
  case h_3 =>
      obtain ⟨rfl, h⟩ := h
      have hw' := Ty.WellFormed.shrBorrow_iff.mp hw
      obtain ⟨a, ha⟩ := LftVar.exists_monadLift_of_closed hw'.2
      rw [ha]
      exact .shrBorrow rfl rfl (.refl) (h.sharedSubtypeRec hD hw'.1)
  case h_4 =>
      exact .mutLoan (α := none) (β := none) rfl rfl (.refl)
        (h.sharedSubtypeRec hD (Ty.WellFormed.mutLoan_iff.mp hw).1)
  case h_5 =>
      obtain ⟨rfl, h⟩ := h
      have hw' := Ty.WellFormed.shrLoan_iff.mp hw
      obtain ⟨a, ha⟩ := LftVar.exists_monadLift_of_closed hw'.2
      rw [ha]
      exact BC.SubtypeM.shrLoan_shared (h.sharedSubtypeRec hD hw'.1)
  case h_6 =>
      obtain ⟨hlen, h⟩ := h
      exact .tuple rfl rfl hlen.symm (fun i hi => (h i hi (by omega)).sharedSubtypeRec hD
        (Ty.WellFormed.tuple_iff.mp hw _ (List.getElem_mem (by omega))))
  case h_7 =>
      obtain ⟨rfl, rfl, rfl, hlen, h⟩ := h
      exact .cons rfl rfl rfl (fun _ _ => .refl)
        hlen.symm
        (fun i hi => (h i hi (by omega)).sharedSubtypeRec hD
          ((Ty.WellFormed.cons_iff.mp hw).2.2 _ (List.getElem_mem (by omega))))
  case h_8 =>
      obtain ⟨rfl, rfl, T_d, hT, hc, hex, hlen, h⟩ := h
      have hadt := Ty.WellFormed.adt_iff.mp hw
      obtain ⟨as, rfl⟩ := LftVar.exists_map_ofOpt_of_closed hadt.2.2
      simp only [map_toFree?_map_ofOpt] at hlen h
      obtain ⟨⟨Td, hd, ha, hτarity⟩, -, _⟩ := id hadt
      obtain rfl := hT.unique hd
      exact .consAdtOld rfl rfl hT (by simpa only [List.length_map] using ha.symm) rfl
        (fun _ _ => .refl) hc rfl
        hlen.symm (fun i hi => (h i hi (by omega)).sharedSubtypeRec hD
          (TypeDecl.fieldTypes_wellFormed hD hT hw i (by omega))) hτarity.symm hex
  case h_9 =>
      obtain ⟨rfl, rfl, rfl, h⟩ := h
      have hw' := Ty.WellFormed.resLoan_iff.mp hw
      obtain ⟨a, ha⟩ := LftVar.exists_monadLift_of_closed hw'.2.2.2.2.2.1
      rw [ha]
      exact .resLoan (β := none) (β' := none) rfl rfl (.refl) (.refl) (.refl)
        (.refl) (h.sharedSubtypeRec hD hw'.2.2.2.2.1)
  case h_10 =>
      obtain ⟨rfl, rfl, rfl, h⟩ := h
      have hw' := Ty.WellFormed.resBorrow_iff.mp hw
      obtain ⟨a, ha⟩ := LftVar.exists_monadLift_of_closed hw'.2.2.2.1
      obtain ⟨b, hb⟩ := LftVar.exists_monadLift_of_closed hw'.2.2.2.2
      rw [ha, hb]
      exact .resBorrow rfl rfl (.refl) (.refl)
        (h.sharedSubtypeRec hD hw'.2.1).of_empty_alpha (.refl)
  case h_11 =>
      obtain ⟨rfl, rfl, σs, hσ, hlen, h⟩ := h
      have hfw := (Ty.WellFormed.variants_inv hw).2 _ σs hσ
      exact SubtypeM.trans (SubtypeM.cons rfl rfl rfl (fun _ _ => .refl) hlen.symm
          (fun i hi => (h i hi (by omega)).sharedSubtypeRec hD (hfw i (by omega))))
        (BC.SubtypeM.cons_to_variants_lookup hw hσ)
  case h_12 =>
      subst new
      exact .refl
termination_by sizeOf new
decreasing_by
  all_goals
    remove_invImage_assumptions
    subst_vars
    simp_wf <;> first
    | omega
    | have hsize := List.sizeOf_lt_of_mem (List.getElem_mem hi)
      omega

/-- `ConstructorRefines.sharedSubtypeRec` for fully well-formed values. -/
theorem ConstructorRefines.sharedSubtype
    {D : DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx} {old new : Ty}
    (h : ConstructorRefines D old new) (hD : D.WellFormed)
    (hw : old.WellFormed D Δ) : SharedSubtype D Δ Γ new old :=
  h.sharedSubtypeRec hD hw

/-- Constructor-only changes keep a well-formed value locally closed: the only new
    types are the declared field types of a folded ADT, closed at its arguments. -/
theorem ConstructorRefines.closedIn
    {D : DeclCtx} {Δ : TyVarCtx} {old new : Ty}
    (h : ConstructorRefines D old new) (hD : D.WellFormed)
    (hw : old.WellFormed D Δ) : new.ClosedIn [] := by
  unfold ConstructorRefines at h
  split at h
  case h_1 =>
      exact h.closedIn hD (Ty.WellFormed.box_iff.mp hw)
  case h_2 =>
      obtain ⟨rfl, rfl, h⟩ := h
      exact ⟨hw.closed.1, hw.closed.2.1, h.closedIn hD (Ty.WellFormed.mutBorrow_iff.mp hw).2.2.1⟩
  case h_3 =>
      obtain ⟨rfl, h⟩ := h
      exact ⟨hw.closed.1, h.closedIn hD (Ty.WellFormed.shrBorrow_iff.mp hw).1⟩
  case h_4 =>
      exact ⟨hw.closed.1, h.closedIn hD (Ty.WellFormed.mutLoan_iff.mp hw).1⟩
  case h_5 =>
      obtain ⟨rfl, h⟩ := h
      exact ⟨hw.closed.1, h.closedIn hD (Ty.WellFormed.shrLoan_iff.mp hw).1⟩
  case h_6 =>
      obtain ⟨hlen, h⟩ := h
      refine Tys.LC_iff.mpr fun v hv => ?_
      obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hv
      exact (h i hi (by omega)).closedIn hD
        (Ty.WellFormed.tuple_iff.mp hw _ (List.getElem_mem (by omega)))
  case h_7 =>
      obtain ⟨rfl, rfl, rfl, hlen, h⟩ := h
      refine ⟨hw.closed.1, Tys.LC_iff.mpr fun v hv => ?_⟩
      obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hv
      exact (h i hi (by omega)).closedIn hD
        ((Ty.WellFormed.cons_iff.mp hw).2.2 _ (List.getElem_mem (by omega)))
  case h_8 =>
      obtain ⟨rfl, rfl, T_d, hT, hc, -, hlen, h⟩ := h
      refine ⟨hw.closed.2, Tys.LC_iff.mpr fun v hv => ?_⟩
      obtain ⟨as, rfl⟩ := LftVar.exists_map_ofOpt_of_closed (Ty.WellFormed.adt_iff.mp hw).2.2
      simp only [map_toFree?_map_ofOpt] at hlen h
      obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hv
      exact (h i hi (by omega)).closedIn hD
        (TypeDecl.fieldTypes_wellFormed hD hT hw i (by omega))
  case h_9 =>
      obtain ⟨rfl, rfl, rfl, h⟩ := h
      exact ⟨hw.closed.1, hw.closed.2.1, hw.closed.2.2.1, hw.closed.2.2.2.1,
        h.closedIn hD (Ty.WellFormed.resLoan_iff.mp hw).2.2.2.2.1⟩
  case h_10 =>
      obtain ⟨rfl, rfl, rfl, h⟩ := h
      exact ⟨hw.closed.1, h.closedIn hD (Ty.WellFormed.resBorrow_iff.mp hw).2.1, hw.closed.2.2.1,
        hw.closed.2.2.2⟩
  case h_11 =>
      obtain ⟨rfl, rfl, σs, hσ, hlen, h⟩ := h
      have hfw := (Ty.WellFormed.variants_inv hw).2 _ σs hσ
      refine ⟨hw.closed.1, Tys.LC_iff.mpr fun v hv => ?_⟩
      obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hv
      exact (h i hi (by omega)).closedIn hD (hfw i (by omega))
  case h_12 =>
      subst new
      exact hw.closed
termination_by sizeOf new
decreasing_by
  all_goals
    remove_invImage_assumptions
    subst_vars
    simp_wf <;> first
    | omega
    | have hsize := List.sizeOf_lt_of_mem (List.getElem_mem hi)
      omega

/-- The field types of a well-formed ADT type are closed. -/
theorem TypeDecl.fieldTypes_closed_of_wellFormedV {D : DeclCtx} (hD : D.WellFormed)
    {Δ : TyVarCtx} {T : String} {T_d : TypeDecl} {n : Nat} {αs : List (Option Lifetime)}
    {τs : List Ty} (hd : D.HasTypeDecl T T_d)
    (hw : (Ty.adt T (αs.map LftVar.ofOpt) τs).WellFormedV D Δ) :
    ∀ k (hk : k < (T_d.fieldTypes n αs τs).length), (T_d.fieldTypes n αs τs)[k].Closed :=
  have hadt := Ty.WellFormedV.adt_iff.mp hw
  TypeDecl.fieldTypes_getElem_closed hD hd (Tys.LC_iff.mpr fun τ hτ => (hadt.2.1 τ hτ).1)

/-- Constructor-only changes keep a value well formed. -/
theorem ConstructorRefines.wellFormed
    {D : DeclCtx} {Δ : TyVarCtx} {old new : Ty}
    (h : ConstructorRefines D old new) (hD : D.WellFormed)
    (hw : old.WellFormed D Δ) : new.WellFormed D Δ :=
  (h.sharedSubtypeRec (Γ := .empty) hD hw).wf_bwd hD hw

/-- `ConstructorRefines.wellFormed` outside the layout annotations. -/
theorem ConstructorRefines.wellFormedV
    {D : DeclCtx} {Δ : TyVarCtx} {old new : Ty}
    (h : ConstructorRefines D old new) (hD : D.WellFormed)
    (hw : old.WellFormed D Δ) : new.WellFormedV D Δ :=
  (h.wellFormed hD hw).toV

theorem ConstructorRefines.fold
    {D : DeclCtx} {T : String} {T_d : TypeDecl} {c : Nat}
    {αs : List (Option Lifetime)} {τs : List Ty}
    (hT : D.HasTypeDecl T T_d) (hc : c < T_d.constructors.length)
    (hex : T_d.ctorExists c = []) :
    ConstructorRefines D (.adt T (αs.map LftVar.ofOpt) τs)
      (.cons T c τs (T_d.fieldTypes c αs τs)) := by
  rw [ConstructorRefines]
  simp only [map_toFree?_map_ofOpt, true_and]
  exact ⟨T_d, hT, hc, hex, rfl,
    fun i hi hi' => ConstructorRefines.refl D _⟩

/-- A set of variants refines to the view of one of its present constructors. -/
theorem ConstructorRefines.variants_refl
    {D : DeclCtx} {T : String} {c : Nat} {τs σs : List Ty} {V : List (Option (List Ty))}
    (h : Variants.lookup V c = some σs) :
    ConstructorRefines D (.variants T τs V) (.cons T c τs σs) := by
  rw [ConstructorRefines]
  exact ⟨rfl, rfl, σs, h, rfl, fun i _ _ => ConstructorRefines.refl D _⟩

theorem ResStable.refl (D : DeclCtx) (Γ : LftCtx) (v : Ty) : ResStable D Γ v v := by
  cases v with
  | lit l | var x | adt T αs τs | bot σ | symbolic s l | ifThenElse s τ₀ τ₁ | fnPtr τs τ
  | variants T τs V =>
      simp [ResStable]
  | resLoan α p c β f =>
      cases β with
      | none => rw [ResStable]; exact ResStable.refl D Γ f
      | some β => simp [ResStable]
  | resBorrow α p β f =>
      cases β with
      | none => simp [ResStable]
      | some β => rw [ResStable]; exact ⟨.inr rfl, ResStable.refl D Γ p⟩
  | box σ => rw [ResStable]; exact ResStable.refl D Γ σ
  | mutBorrow α promise σ =>
      cases α with
      | none => simp [ResStable]
      | some α => rw [ResStable]; exact ResStable.refl D Γ σ
  | shrBorrow α σ =>
      cases α with
      | none => simp [ResStable]
      | some α => rw [ResStable]; exact ResStable.refl D Γ σ
  | mutLoan α σ =>
      cases α with
      | none => rw [ResStable]; exact ResStable.refl D Γ σ
      | some α => simp [ResStable]
  | shrLoan α σ => rw [ResStable]; exact ResStable.refl D Γ σ
  | tuple σs =>
      rw [ResStable]
      exact fun i hi hi' => ResStable.refl D Γ σs[i]
  | cons T c τs σs =>
      rw [ResStable]
      exact fun i hi hi' => ResStable.refl D Γ σs[i]
termination_by sizeOf v
decreasing_by
  all_goals
    remove_invImage_assumptions
    simp_wf <;> first
    | omega
    | have hsize := List.sizeOf_lt_of_mem (List.getElem_mem hi)
      omega

theorem ResStable.fold
    {D : DeclCtx} {Γ : LftCtx} {T : String} {T_d : TypeDecl} {c : Nat}
    {αs : List (Option Lifetime)} {τs : List Ty} (hT : D.HasTypeDecl T T_d) :
    ResStable D Γ (.adt T (αs.map LftVar.ofOpt) τs) (.cons T c τs (T_d.fieldTypes c αs τs)) := by
  rw [ResStable]
  intro T_d' hT' i hi hi'
  cases hT.unique hT'
  simp only [map_toFree?_map_ofOpt]
  exact ResStable.refl D Γ _

theorem ResStable.variants_refl
    {D : DeclCtx} {Γ : LftCtx} {T : String} {c : Nat} {τs σs : List Ty}
    {V : List (Option (List Ty))} (h : Variants.lookup V c = some σs) :
    ResStable D Γ (.variants T τs V) (.cons T c τs σs) := by
  rw [ResStable]
  intro σs' h' i hi hi'
  cases h.symm.trans h'
  exact ResStable.refl D Γ _

/-- `ResStable` through a fold: the refinement of a constructor view of an ADT is stable when
    the refinement of its fields is. -/
theorem ResStable.of_fold_cons
    {D : DeclCtx} {Γ : LftCtx} {T : String} {T_d : TypeDecl} {c : Nat}
    {αs : List (Option Lifetime)} {τs ηs : List Ty} (hT : D.HasTypeDecl T T_d)
    (h : ResStable D Γ (.cons T c τs (T_d.fieldTypes c αs τs)) (.cons T c τs ηs)) :
    ResStable D Γ (.adt T (αs.map LftVar.ofOpt) τs) (.cons T c τs ηs) := by
  simp only [ResStable] at h ⊢
  intro T_d' hT' i hi hi'
  cases hT.unique hT'
  simp only [map_toFree?_map_ofOpt] at hi' ⊢
  exact h i hi hi'

/-- `ResStable.of_fold_cons` for a set of variants and one of its present constructors. -/
theorem ResStable.of_variants_cons
    {D : DeclCtx} {Γ : LftCtx} {T : String} {c : Nat} {τs σs ηs : List Ty}
    {V : List (Option (List Ty))} (hσ : Variants.lookup V c = some σs)
    (h : ResStable D Γ (.cons T c τs σs) (.cons T c τs ηs)) :
    ResStable D Γ (.variants T τs V) (.cons T c τs ηs) := by
  simp only [ResStable] at h ⊢
  intro σs' h' i hi hi'
  cases hσ.symm.trans h'
  exact h i hi hi'

/-- A refinement of the reservation view of a reserved borrow whose reservation is dead. -/
theorem ResStable.resBorrow_dead
    {D : DeclCtx} {Γ : LftCtx} {a : Option Lifetime} {β : LftVar} {f old new : Ty}
    (hd : LftDead Γ a) (h : ResStable D Γ old new) :
    ResStable D Γ (.resBorrow (a >>= fun x => pure (LftVar.free x)) old (some β) f)
      (.resBorrow (a >>= fun x => pure (LftVar.free x)) new (some β) f) := by
  rw [ResStable, LftVar.toFree?_monadLift]
  exact ⟨.inl hd, h⟩

theorem ConstructorRefines.tuple_set
    {D : DeclCtx} {vs : List Ty} {i : Nat} {new : Ty} (hi : i < vs.length)
    (h : ConstructorRefines D vs[i] new) :
    ConstructorRefines D (.tuple vs) (.tuple (vs.set i new)) := by
  rw [ConstructorRefines]
  refine ⟨by simp, ?_⟩
  intro j hj hj'
  by_cases heq : j = i
  · subst j
    simpa only [List.getElem_set_self] using h
  · simp only [List.getElem_set, if_neg (Ne.symm heq)]
    exact .refl D _

theorem ConstructorRefines.cons_set
    {D : DeclCtx} {T : String} {c i : Nat}
    {τs vs : List Ty} {new : Ty} (hi : i < vs.length)
    (h : ConstructorRefines D vs[i] new) :
    ConstructorRefines D (.cons T c τs vs) (.cons T c τs (vs.set i new)) := by
  rw [ConstructorRefines]
  refine ⟨rfl, rfl, rfl, by simp, ?_⟩
  intro j hj hj'
  by_cases heq : j = i
  · subst j
    simpa only [List.getElem_set_self] using h
  · simp only [List.getElem_set, if_neg (Ne.symm heq)]
    exact .refl D _


theorem ConstructorRefines.mutLoan
    {D : DeclCtx} {Γ : LftCtx} {α : Option Lifetime} {old new : Ty}
    (hd : LftDead Γ α)
    (hl : (Ty.mutLoan α old).ValidLifetimes Γ)
    (h : ConstructorRefines D old new) :
    ConstructorRefines D (.mutLoan α old) (.mutLoan α new) := by
  cases α with
  | none =>
      change ConstructorRefines D (.mutLoan none old) (.mutLoan none new)
      rw [ConstructorRefines]
      exact h
  | some α =>
      have hlive := (BC.Ty.ValidLifetimes_mutLoan.mp hl).1
      simp only [LftVar.monadLift_eq_ofOpt, LftValidV_ofOpt] at hlive
      exact (hd.not_live (BC.LftValid_some.mp hlive)).elim

theorem ConstructorRefines.resLoan_future
    {D : DeclCtx} {α : Option LftVar} {p c old new : Ty}
    (h : ConstructorRefines D old new) :
    ConstructorRefines D (.resLoan α p c none old) (.resLoan α p c none new) := by
  rw [ConstructorRefines]
  exact ⟨rfl, rfl, rfl, h⟩

theorem ConstructorRefines.resBorrow_current
    {D : DeclCtx} {α : Option LftVar} {β : LftVar} {f old new : Ty}
    (h : ConstructorRefines D old new) :
    ConstructorRefines D (.resBorrow α old (some β) f) (.resBorrow α new (some β) f) := by
  rw [ConstructorRefines]
  exact ⟨rfl, rfl, rfl, h⟩

set_option maxRecDepth 4096 in
theorem ConstructorRefines.trans
    {D : DeclCtx} {old middle new : Ty}
    (h₀ : ConstructorRefines D old middle) (h₁ : ConstructorRefines D middle new) :
    ConstructorRefines D old new := by
  have hwhole := h₁
  unfold ConstructorRefines at h₁
  split at h₁
  case h_1 =>
      unfold ConstructorRefines at h₀
      split at h₀
      case h_1 =>
          rename_i heq
          cases heq
          rw [ConstructorRefines]
          exact h₀.trans h₁
      case h_2 | h_3 | h_4 | h_5 | h_6 | h_7 | h_8 | h_9 | h_10 | h_11 =>
          rename_i heq
          cases heq
      case h_12 =>
          subst h₀
          exact hwhole
  case h_2 =>
      obtain ⟨rfl, rfl, h₁⟩ := h₁
      unfold ConstructorRefines at h₀
      split at h₀
      case h_2 =>
          rename_i heq
          cases heq
          obtain ⟨rfl, rfl, h₀⟩ := h₀
          rw [ConstructorRefines]
          exact ⟨rfl, rfl, h₀.trans h₁⟩
      case h_1 | h_3 | h_4 | h_5 | h_6 | h_7 | h_8 | h_9 | h_10 | h_11 =>
          rename_i heq
          cases heq
      case h_12 =>
          subst h₀
          exact hwhole
  case h_3 =>
      obtain ⟨rfl, h₁⟩ := h₁
      unfold ConstructorRefines at h₀
      split at h₀
      case h_3 =>
          rename_i heq
          cases heq
          obtain ⟨rfl, h₀⟩ := h₀
          rw [ConstructorRefines]
          exact ⟨rfl, h₀.trans h₁⟩
      case h_1 | h_2 | h_4 | h_5 | h_6 | h_7 | h_8 | h_9 | h_10 | h_11 =>
          rename_i heq
          cases heq
      case h_12 =>
          subst h₀
          exact hwhole
  case h_4 =>
      unfold ConstructorRefines at h₀
      split at h₀
      case h_4 =>
          rename_i heq
          cases heq
          rw [ConstructorRefines]
          exact h₀.trans h₁
      case h_1 | h_2 | h_3 | h_5 | h_6 | h_7 | h_8 | h_9 | h_10 | h_11 =>
          rename_i heq
          cases heq
      case h_12 =>
          subst h₀
          exact hwhole
  case h_5 =>
      obtain ⟨rfl, h₁⟩ := h₁
      unfold ConstructorRefines at h₀
      split at h₀
      case h_5 =>
          rename_i heq
          cases heq
          obtain ⟨rfl, h₀⟩ := h₀
          rw [ConstructorRefines]
          exact ⟨rfl, h₀.trans h₁⟩
      case h_1 | h_2 | h_3 | h_4 | h_6 | h_7 | h_8 | h_9 | h_10 | h_11 =>
          rename_i heq
          cases heq
      case h_12 =>
          subst h₀
          exact hwhole
  case h_6 =>
      obtain ⟨hlen₁, h₁⟩ := h₁
      unfold ConstructorRefines at h₀
      split at h₀
      case h_6 =>
          rename_i heq
          cases heq
          obtain ⟨hlen₀, h₀⟩ := h₀
          rw [ConstructorRefines]
          refine ⟨hlen₀.trans hlen₁, ?_⟩
          intro i hi hi'
          exact (h₀ i (by omega) hi').trans (h₁ i hi (by omega))
      case h_1 | h_2 | h_3 | h_4 | h_5 | h_7 | h_8 | h_9 | h_10 | h_11 =>
          rename_i heq
          cases heq
      case h_12 =>
          subst h₀
          exact hwhole
  case h_7 =>
      obtain ⟨rfl, rfl, rfl, hlen₁, h₁⟩ := h₁
      unfold ConstructorRefines at h₀
      split at h₀
      case h_7 =>
          rename_i heq
          cases heq
          obtain ⟨rfl, rfl, rfl, hlen₀, h₀⟩ := h₀
          rw [ConstructorRefines]
          refine ⟨rfl, rfl, rfl, hlen₀.trans hlen₁, ?_⟩
          intro i hi hi'
          exact (h₀ i (by omega) hi').trans (h₁ i hi (by omega))
      case h_8 =>
          rename_i heq
          cases heq
          obtain ⟨rfl, rfl, T_d, hT, hc, hex, hlen₀, h₀⟩ := h₀
          rw [ConstructorRefines]
          refine ⟨rfl, rfl, T_d, hT, hc, hex, hlen₀.trans hlen₁, ?_⟩
          intro i hi hi'
          exact (h₀ i (by omega) hi').trans (h₁ i hi (by omega))
      case h_11 =>
          rename_i heq
          cases heq
          obtain ⟨rfl, rfl, σs, hσ, hlen₀, h₀⟩ := h₀
          rw [ConstructorRefines]
          refine ⟨rfl, rfl, σs, hσ, hlen₀.trans hlen₁, ?_⟩
          intro i hi hi'
          exact (h₀ i (by omega) hi').trans (h₁ i hi (by omega))
      case h_1 | h_2 | h_3 | h_4 | h_5 | h_6 | h_9 | h_10 =>
          rename_i heq
          cases heq
      case h_12 =>
          subst h₀
          exact hwhole
  case h_8 =>
      unfold ConstructorRefines at h₀
      split at h₀
      case h_1 | h_2 | h_3 | h_4 | h_5 | h_6 | h_7 | h_8 | h_9 | h_10 | h_11 =>
          rename_i heq
          cases heq
      case h_12 =>
          subst h₀
          exact hwhole
  case h_9 =>
      obtain ⟨rfl, rfl, rfl, h₁⟩ := h₁
      unfold ConstructorRefines at h₀
      split at h₀
      case h_9 =>
          rename_i heq
          cases heq
          obtain ⟨rfl, rfl, rfl, h₀⟩ := h₀
          rw [ConstructorRefines]
          exact ⟨rfl, rfl, rfl, h₀.trans h₁⟩
      case h_1 | h_2 | h_3 | h_4 | h_5 | h_6 | h_7 | h_8 | h_10 | h_11 =>
          rename_i heq
          cases heq
      case h_12 =>
          subst h₀
          exact hwhole
  case h_10 =>
      obtain ⟨rfl, rfl, rfl, h₁⟩ := h₁
      unfold ConstructorRefines at h₀
      split at h₀
      case h_10 =>
          rename_i heq
          cases heq
          obtain ⟨rfl, rfl, rfl, h₀⟩ := h₀
          rw [ConstructorRefines]
          exact ⟨rfl, rfl, rfl, h₀.trans h₁⟩
      case h_1 | h_2 | h_3 | h_4 | h_5 | h_6 | h_7 | h_8 | h_9 | h_11 =>
          rename_i heq
          cases heq
      case h_12 =>
          subst h₀
          exact hwhole
  case h_11 =>
      unfold ConstructorRefines at h₀
      split at h₀
      case h_1 | h_2 | h_3 | h_4 | h_5 | h_6 | h_7 | h_8 | h_9 | h_10 | h_11 =>
          rename_i heq
          cases heq
      case h_12 =>
          subst h₀
          exact hwhole
  case h_12 =>
      subst h₁
      exact h₀
termination_by sizeOf new
decreasing_by
  all_goals
    remove_invImage_assumptions
    subst_vars
    simp_wf <;> first
    | omega
    | have hsize := List.sizeOf_lt_of_mem (List.getElem_mem hi)
      omega

end BorrowCheck.BC

end
