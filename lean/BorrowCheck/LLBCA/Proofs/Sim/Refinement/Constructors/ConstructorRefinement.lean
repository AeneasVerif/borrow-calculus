module

public import BorrowCheck.LLBCA.Proofs.Sim.Refinement.Constructors.ConstructorInitial
public import BorrowCheck.LLBCA.Proofs.Sim.Refinement.Constructors.ConstructorRefinesDefs
public import BorrowCheck.BC.Proofs.HR.WellFormedV
public import BorrowCheck.BC.Proofs.HR.LayoutRename
public import BorrowCheck.LLBCA.Proofs.Sim.Paths.BCUnfold

@[expose] public section

namespace BorrowCheck.BC

theorem ConstructorRefines.refl (D : DeclCtx) (v : Value) : ConstructorRefines D v v := by
  cases v with
  | lit l | var x | adt T αs τs | bot σ | symbolic s l | ifThenElse s τ₀ τ₁ | fnPtr τs τ =>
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
    {D : DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx} {old new : Value}
    (h : ConstructorRefines D old new) (hD : D.WellFormed)
    (hw : old.WellFormed D Δ) : SharedSubtype D Δ Γ new old := by
  unfold ConstructorRefines at h
  split at h
  case h_1 =>
      exact .box rfl rfl (h.sharedSubtypeRec hD (Value.WellFormed.box_iff.mp hw))
  case h_2 =>
      obtain ⟨rfl, rfl, h⟩ := h
      have hw' := Value.WellFormed.mutBorrow_iff.mp hw
      obtain ⟨a, ha⟩ := LftVar.exists_monadLift_of_closed hw'.2.2.2
      rw [ha]
      exact .mutBorrow rfl rfl (.refl rfl) (.refl rfl) hw'.2.1 (h.sharedSubtypeRec hD
          hw'.2.2.1).of_empty_alpha
  case h_3 =>
      obtain ⟨rfl, h⟩ := h
      have hw' := Value.WellFormed.shrBorrow_iff.mp hw
      obtain ⟨a, ha⟩ := LftVar.exists_monadLift_of_closed hw'.2
      rw [ha]
      exact .shrBorrow rfl rfl (.refl rfl) (h.sharedSubtypeRec hD hw'.1)
  case h_4 =>
      exact .mutLoan (α := none) (β := none) rfl rfl (.refl rfl)
        (h.sharedSubtypeRec hD (Value.WellFormed.mutLoan_iff.mp hw).1)
  case h_5 =>
      obtain ⟨rfl, h⟩ := h
      have hw' := Value.WellFormed.shrLoan_iff.mp hw
      obtain ⟨a, ha⟩ := LftVar.exists_monadLift_of_closed hw'.2
      rw [ha]
      exact BC.SubtypeM.shrLoan_shared (h.sharedSubtypeRec hD hw'.1)
  case h_6 =>
      obtain ⟨hlen, h⟩ := h
      exact .tuple rfl rfl hlen.symm (fun i hi => (h i hi (by omega)).sharedSubtypeRec hD
        (Value.WellFormed.tuple_iff.mp hw _ (List.getElem_mem (by omega))))
  case h_7 =>
      obtain ⟨rfl, rfl, rfl, hlen, h⟩ := h
      exact .cons rfl rfl rfl (fun _ _ => .refl rfl)
        (fun j hj => (Value.WellFormed.cons_iff.mp hw).1 _ (List.getElem_mem hj)) hlen.symm
        (fun i hi => (h i hi (by omega)).sharedSubtypeRec hD
          ((Value.WellFormed.cons_iff.mp hw).2.2 _ (List.getElem_mem (by omega))))
  case h_8 =>
      obtain ⟨rfl, rfl, T_d, hT, hc, hlen, h⟩ := h
      have hadt := Value.WellFormed.adt_iff.mp hw
      obtain ⟨as, rfl⟩ := LftVar.exists_map_ofOpt_of_closed hadt.2.2
      simp only [map_toFree?_map_ofOpt] at hlen h
      obtain ⟨⟨Td, hd, ha, _, hcall⟩, hargs, _⟩ := id hadt
      obtain rfl := hT.unique hd
      exact .consAdt rfl rfl hT (by simpa only [List.length_map] using ha.symm) rfl
        (fun _ _ => .refl rfl) hcall (fun j hj => hargs _ (List.getElem_mem hj)) hc rfl
        hlen.symm (fun i hi => (h i hi (by omega)).sharedSubtypeRec hD
          (TypeDecl.fieldTypes_wellFormed hD hT hw i (by omega)))
  case h_9 =>
      obtain ⟨rfl, rfl, rfl, h⟩ := h
      have hw' := Value.WellFormed.resLoan_iff.mp hw
      obtain ⟨a, ha⟩ := LftVar.exists_monadLift_of_closed hw'.2.2.2.2.2.1
      rw [ha]
      exact .resLoan (β := none) (β' := none) rfl rfl (.refl rfl) (.refl rfl) (.refl rfl)
        hw'.2.2.1 (.refl rfl) (h.sharedSubtypeRec hD hw'.2.2.2.2.1)
  case h_10 =>
      obtain ⟨rfl, rfl, rfl, h⟩ := h
      have hw' := Value.WellFormed.resBorrow_iff.mp hw
      obtain ⟨a, ha⟩ := LftVar.exists_monadLift_of_closed hw'.2.2.2.1
      obtain ⟨b, hb⟩ := LftVar.exists_monadLift_of_closed hw'.2.2.2.2
      rw [ha, hb]
      exact .resBorrow rfl rfl (.refl rfl) (.refl rfl)
        (h.sharedSubtypeRec hD hw'.2.1).of_empty_alpha (.refl rfl) hw'.2.2.1
  case h_11 =>
      subst new
      exact .refl rfl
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
    {D : DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx} {old new : Value}
    (h : ConstructorRefines D old new) (hD : D.WellFormed)
    (hw : old.WellFormed D Δ) : SharedSubtype D Δ Γ new old :=
  h.sharedSubtypeRec hD hw

/-- Constructor-only changes keep a well-formed value locally closed: the only new
    types are the declared field types of a folded ADT, closed at its arguments. -/
theorem ConstructorRefines.closedIn
    {D : DeclCtx} {Δ : TyVarCtx} {old new : Value}
    (h : ConstructorRefines D old new) (hD : D.WellFormed)
    (hw : old.WellFormed D Δ) : new.ClosedIn [] := by
  unfold ConstructorRefines at h
  split at h
  case h_1 =>
      exact h.closedIn hD (Value.WellFormed.box_iff.mp hw)
  case h_2 =>
      obtain ⟨rfl, rfl, h⟩ := h
      exact ⟨hw.closed.1, hw.closed.2.1, h.closedIn hD (Value.WellFormed.mutBorrow_iff.mp hw).2.2.1⟩
  case h_3 =>
      obtain ⟨rfl, h⟩ := h
      exact ⟨hw.closed.1, h.closedIn hD (Value.WellFormed.shrBorrow_iff.mp hw).1⟩
  case h_4 =>
      exact ⟨hw.closed.1, h.closedIn hD (Value.WellFormed.mutLoan_iff.mp hw).1⟩
  case h_5 =>
      obtain ⟨rfl, h⟩ := h
      exact ⟨hw.closed.1, h.closedIn hD (Value.WellFormed.shrLoan_iff.mp hw).1⟩
  case h_6 =>
      obtain ⟨hlen, h⟩ := h
      refine Values.LC_iff.mpr fun v hv => ?_
      obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hv
      exact (h i hi (by omega)).closedIn hD
        (Value.WellFormed.tuple_iff.mp hw _ (List.getElem_mem (by omega)))
  case h_7 =>
      obtain ⟨rfl, rfl, rfl, hlen, h⟩ := h
      refine ⟨hw.closed.1, Values.LC_iff.mpr fun v hv => ?_⟩
      obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hv
      exact (h i hi (by omega)).closedIn hD
        ((Value.WellFormed.cons_iff.mp hw).2.2 _ (List.getElem_mem (by omega)))
  case h_8 =>
      obtain ⟨rfl, rfl, T_d, hT, hc, hlen, h⟩ := h
      refine ⟨hw.closed.2, Values.LC_iff.mpr fun v hv => ?_⟩
      obtain ⟨as, rfl⟩ := LftVar.exists_map_ofOpt_of_closed (Value.WellFormed.adt_iff.mp hw).2.2
      simp only [map_toFree?_map_ofOpt] at hlen h
      obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hv
      exact (h i hi (by omega)).closedIn hD
        (TypeDecl.fieldTypes_wellFormed hD hT hw i (by omega))
  case h_9 =>
      obtain ⟨rfl, rfl, rfl, h⟩ := h
      exact ⟨hw.closed.1, hw.closed.2.1, hw.closed.2.2.1, hw.closed.2.2.2.1,
        h.closedIn hD (Value.WellFormed.resLoan_iff.mp hw).2.2.2.2.1⟩
  case h_10 =>
      obtain ⟨rfl, rfl, rfl, h⟩ := h
      exact ⟨hw.closed.1, h.closedIn hD (Value.WellFormed.resBorrow_iff.mp hw).2.1, hw.closed.2.2.1,
        hw.closed.2.2.2⟩
  case h_11 =>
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
    {τs : List Value} (hd : D.HasTypeDecl T T_d)
    (hw : (Value.adt T (αs.map LftVar.ofOpt) τs).WellFormedV D Δ) :
    ∀ k (hk : k < (T_d.fieldTypes n αs τs).length), (T_d.fieldTypes n αs τs)[k].Closed :=
  have hadt := Value.WellFormedV.adt_iff.mp hw
  TypeDecl.fieldTypes_getElem_closed hD hd (Values.LC_iff.mpr fun τ hτ => (hadt.2.1 τ hτ).1)

/-- Constructor-only changes keep the `callable` part of well-formedness: the only
    new types are the declared field types of a folded ADT, well formed at its
    arguments. -/
theorem ConstructorRefines.wellFormedCS
    {D : DeclCtx} {Δ : TyVarCtx} {old new : Value}
    (h : ConstructorRefines D old new) (hD : D.WellFormed)
    (hw : old.WellFormed D Δ) : new.WellFormedCS D Δ := by
  unfold ConstructorRefines at h
  split at h
  case h_1 =>
      exact Value.WellFormedCS.box_iff.mpr (h.wellFormedCS hD (Value.WellFormed.box_iff.mp hw))
  case h_2 =>
      obtain ⟨rfl, rfl, h⟩ := h
      exact Value.WellFormedCS.mutBorrow_iff.mpr ⟨(Value.WellFormed.mutBorrow_iff.mp hw).2.1.toCS,
        h.wellFormedCS hD (Value.WellFormed.mutBorrow_iff.mp hw).2.2.1⟩
  case h_3 =>
      obtain ⟨rfl, h⟩ := h
      exact Value.WellFormedCS.shrBorrow_iff.mpr
        (h.wellFormedCS hD (Value.WellFormed.shrBorrow_iff.mp hw).1)
  case h_4 =>
      exact Value.WellFormedCS.mutLoan_iff.mpr
        (h.wellFormedCS hD (Value.WellFormed.mutLoan_iff.mp hw).1)
  case h_5 =>
      obtain ⟨rfl, h⟩ := h
      exact Value.WellFormedCS.shrLoan_iff.mpr
        (h.wellFormedCS hD (Value.WellFormed.shrLoan_iff.mp hw).1)
  case h_6 =>
      obtain ⟨hlen, h⟩ := h
      refine Value.WellFormedCS.tuple_iff.mpr fun v hv => ?_
      obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hv
      exact (h i hi (by omega)).wellFormedCS hD
        (Value.WellFormed.tuple_iff.mp hw _ (List.getElem_mem (by omega)))
  case h_7 =>
      obtain ⟨rfl, rfl, rfl, hlen, h⟩ := h
      refine Value.WellFormedCS.cons_iff.mpr
        ⟨fun τ hτ => ((Value.WellFormed.cons_iff.mp hw).1 τ hτ).toCS, fun v hv => ?_⟩
      obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hv
      exact (h i hi (by omega)).wellFormedCS hD
        ((Value.WellFormed.cons_iff.mp hw).2.2 _ (List.getElem_mem (by omega)))
  case h_8 =>
      obtain ⟨rfl, rfl, T_d, hT, hc, hlen, h⟩ := h
      refine Value.WellFormedCS.cons_iff.mpr
        ⟨fun τ hτ => ((Value.WellFormed.adt_iff.mp hw).2.1 τ hτ).toCS, fun v hv => ?_⟩
      obtain ⟨as, rfl⟩ := LftVar.exists_map_ofOpt_of_closed (Value.WellFormed.adt_iff.mp hw).2.2
      simp only [map_toFree?_map_ofOpt] at hlen h
      obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hv
      exact (h i hi (by omega)).wellFormedCS hD
        (TypeDecl.fieldTypes_wellFormed hD hT hw i (by omega))
  case h_9 =>
      obtain ⟨rfl, rfl, rfl, h⟩ := h
      have hw' := Value.WellFormed.resLoan_iff.mp hw
      exact Value.WellFormedCS.resLoan_iff.mpr ⟨hw'.2.2.1.toCS, hw'.2.2.2.1.toCS,
        h.wellFormedCS hD hw'.2.2.2.2.1⟩
  case h_10 =>
      obtain ⟨rfl, rfl, rfl, h⟩ := h
      have hw' := Value.WellFormed.resBorrow_iff.mp hw
      exact Value.WellFormedCS.resBorrow_iff.mpr ⟨h.wellFormedCS hD hw'.2.1, hw'.2.2.1.toCS⟩
  case h_11 =>
      subst new
      exact hw.toCS
termination_by sizeOf new
decreasing_by
  all_goals
    remove_invImage_assumptions
    subst_vars
    simp_wf <;> first
    | omega
    | have hsize := List.sizeOf_lt_of_mem (List.getElem_mem hi)
      omega

/-- Constructor-only changes keep a value well formed. -/
theorem ConstructorRefines.wellFormed
    {D : DeclCtx} {Δ : TyVarCtx} {old new : Value}
    (h : ConstructorRefines D old new) (hD : D.WellFormed)
    (hw : old.WellFormed D Δ) : new.WellFormed D Δ :=
  (h.sharedSubtypeRec (Γ := .empty) hD hw).wf_bwd hD hw (h.wellFormedCS hD hw)

/-- `ConstructorRefines.wellFormed` outside the layout annotations. -/
theorem ConstructorRefines.wellFormedV
    {D : DeclCtx} {Δ : TyVarCtx} {old new : Value}
    (h : ConstructorRefines D old new) (hD : D.WellFormed)
    (hw : old.WellFormed D Δ) : new.WellFormedV D Δ :=
  (h.wellFormed hD hw).toV

theorem ConstructorRefines.fold
    {D : DeclCtx} {T : String} {T_d : TypeDecl} {c : Nat}
    {αs : List (Option Lifetime)} {τs : List Value}
    (hT : D.HasTypeDecl T T_d) (hc : c < T_d.constructors.length) :
    ConstructorRefines D (.adt T (αs.map LftVar.ofOpt) τs)
      (.cons T c τs (T_d.fieldTypes c αs τs)) := by
  rw [ConstructorRefines]
  simp only [map_toFree?_map_ofOpt, true_and]
  exact ⟨T_d, hT, hc, rfl,
    fun i hi hi' => ConstructorRefines.refl D _⟩

theorem ConstructorRefines.tuple_set
    {D : DeclCtx} {vs : List Value} {i : Nat} {new : Value} (hi : i < vs.length)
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
    {τs vs : List Value} {new : Value} (hi : i < vs.length)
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
    {D : DeclCtx} {Γ : LftCtx} {α : Option Lifetime} {old new : Value}
    (hd : LftDead Γ α)
    (hl : (Value.mutLoan α old).AllValidLifetimes Γ)
    (h : ConstructorRefines D old new) :
    ConstructorRefines D (.mutLoan α old) (.mutLoan α new) := by
  cases α with
  | none =>
      change ConstructorRefines D (.mutLoan none old) (.mutLoan none new)
      rw [ConstructorRefines]
      exact h
  | some α =>
      have hlive := (BC.Value.AllValidLifetimes_mutLoan.mp hl).1
      simp only [LftVar.monadLift_eq_ofOpt, LftLiveOptV_ofOpt] at hlive
      exact (hd.not_live hlive).elim

theorem ConstructorRefines.resLoan_future
    {D : DeclCtx} {α : Option LftVar} {p c old new : Value}
    (h : ConstructorRefines D old new) :
    ConstructorRefines D (.resLoan α p c none old) (.resLoan α p c none new) := by
  rw [ConstructorRefines]
  exact ⟨rfl, rfl, rfl, h⟩

theorem ConstructorRefines.resBorrow_current
    {D : DeclCtx} {α : Option LftVar} {β : LftVar} {f old new : Value}
    (h : ConstructorRefines D old new) :
    ConstructorRefines D (.resBorrow α old (some β) f) (.resBorrow α new (some β) f) := by
  rw [ConstructorRefines]
  exact ⟨rfl, rfl, rfl, h⟩

set_option maxRecDepth 4096 in
theorem ConstructorRefines.trans
    {D : DeclCtx} {old middle new : Value}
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
      case h_2 | h_3 | h_4 | h_5 | h_6 | h_7 | h_8 | h_9 | h_10 =>
          rename_i heq
          cases heq
      case h_11 =>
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
      case h_1 | h_3 | h_4 | h_5 | h_6 | h_7 | h_8 | h_9 | h_10 =>
          rename_i heq
          cases heq
      case h_11 =>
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
      case h_1 | h_2 | h_4 | h_5 | h_6 | h_7 | h_8 | h_9 | h_10 =>
          rename_i heq
          cases heq
      case h_11 =>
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
      case h_1 | h_2 | h_3 | h_5 | h_6 | h_7 | h_8 | h_9 | h_10 =>
          rename_i heq
          cases heq
      case h_11 =>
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
      case h_1 | h_2 | h_3 | h_4 | h_6 | h_7 | h_8 | h_9 | h_10 =>
          rename_i heq
          cases heq
      case h_11 =>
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
      case h_1 | h_2 | h_3 | h_4 | h_5 | h_7 | h_8 | h_9 | h_10 =>
          rename_i heq
          cases heq
      case h_11 =>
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
          obtain ⟨rfl, rfl, T_d, hT, hc, hlen₀, h₀⟩ := h₀
          rw [ConstructorRefines]
          refine ⟨rfl, rfl, T_d, hT, hc, hlen₀.trans hlen₁, ?_⟩
          intro i hi hi'
          exact (h₀ i (by omega) hi').trans (h₁ i hi (by omega))
      case h_1 | h_2 | h_3 | h_4 | h_5 | h_6 | h_9 | h_10 =>
          rename_i heq
          cases heq
      case h_11 =>
          subst h₀
          exact hwhole
  case h_8 =>
      unfold ConstructorRefines at h₀
      split at h₀
      case h_1 | h_2 | h_3 | h_4 | h_5 | h_6 | h_7 | h_8 | h_9 | h_10 =>
          rename_i heq
          cases heq
      case h_11 =>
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
      case h_1 | h_2 | h_3 | h_4 | h_5 | h_6 | h_7 | h_8 | h_10 =>
          rename_i heq
          cases heq
      case h_11 =>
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
      case h_1 | h_2 | h_3 | h_4 | h_5 | h_6 | h_7 | h_8 | h_9 =>
          rename_i heq
          cases heq
      case h_11 =>
          subst h₀
          exact hwhole
  case h_11 =>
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
