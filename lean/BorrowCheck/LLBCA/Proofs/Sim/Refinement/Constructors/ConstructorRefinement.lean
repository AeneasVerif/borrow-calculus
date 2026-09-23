module

public import BorrowCheck.LLBCA.Proofs.Sim.Refinement.Constructors.ConstructorInitial

@[expose] public section

namespace BorrowCheck.BC

/-- Constructor information added to an initial annotation, preserving its own
    arguments, borrow/loan lifetimes, and promises. Only empty mutable loans and nonempty
    borrows admit changes underneath; the remaining opaque forms stay fixed. -/
def ConstructorRefines (D : DeclCtx) (old new : Value) : Prop :=
  match old, new with
  | .box σ, .box η => ConstructorRefines D σ η
  | .mutBorrow (some α) promise σ, .mutBorrow (some β) promise' η =>
      β = α ∧ promise' = promise ∧ ConstructorRefines D σ η
  | .shrBorrow (some α) σ, .shrBorrow (some β) η =>
      β = α ∧ ConstructorRefines D σ η
  | .mutLoan none σ, .mutLoan none η => ConstructorRefines D σ η
  | .shrLoan α σ, .shrLoan β η => β = α ∧ ConstructorRefines D σ η
  | .tuple σs, .tuple ηs =>
      σs.length = ηs.length ∧
      ∀ i (hi : i < ηs.length) (hi' : i < σs.length), ConstructorRefines D σs[i] ηs[i]
  | .cons T c τs σs, .cons U n υs ηs =>
      U = T ∧ n = c ∧ υs = τs ∧
      σs.length = ηs.length ∧
      ∀ i (hi : i < ηs.length) (hi' : i < σs.length), ConstructorRefines D σs[i] ηs[i]
  | .adt T αs τs, .cons U n υs ηs =>
      U = T ∧ υs = τs ∧ ∃ T_d, D.HasTypeDecl T T_d ∧
      n < T_d.constructors.length ∧
      (T_d.fieldTypes n αs τs).length = ηs.length ∧
      ∀ i (hi : i < ηs.length) (hi' : i < (T_d.fieldTypes n αs τs).length),
        ConstructorRefines D (T_d.fieldTypes n αs τs)[i] ηs[i]
  | _, _ => new = old
termination_by sizeOf new
decreasing_by
  all_goals
    simp_wf <;> first
    | omega
    | have hsize := List.sizeOf_lt_of_mem (List.getElem_mem hi)
      omega

theorem ConstructorRefines.refl (D : DeclCtx) (v : Value) : ConstructorRefines D v v := by
  cases v with
  | lit l | var x | adt T αs τs | bot σ => simp [ConstructorRefines]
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

/-- Constructor-only changes are shared decreases, not an assumed conversion
    from shared to ordinary subtyping. -/
theorem ConstructorRefines.sharedSubtype
    {D : DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx} {old new : Value}
    (h : ConstructorRefines D old new) (hD : D.WellFormed)
    (hw : old.WellFormed D Δ) : SharedSubtype D Δ Γ new old := by
  unfold ConstructorRefines at h
  split at h
  case h_1 =>
      exact .box rfl rfl (h.sharedSubtype hD (Value.WellFormed.box_iff.mp hw))
  case h_2 =>
      obtain ⟨rfl, rfl, h⟩ := h
      exact .mutBorrow rfl rfl (.refl rfl) (.refl rfl)
        (h.sharedSubtype hD (Value.WellFormed.mutBorrow_iff.mp hw).2.2)
  case h_3 =>
      obtain ⟨rfl, h⟩ := h
      exact .shrBorrow rfl rfl (.refl rfl)
        (h.sharedSubtype hD (Value.WellFormed.shrBorrow_iff.mp hw))
  case h_4 =>
      exact .mutLoan rfl rfl (.refl rfl)
        (h.sharedSubtype hD (Value.WellFormed.mutLoan_iff.mp hw))
  case h_5 =>
      obtain ⟨rfl, h⟩ := h
      exact .shrLoan rfl rfl (h.sharedSubtype hD (Value.WellFormed.shrLoan_iff.mp hw))
  case h_6 =>
      obtain ⟨hlen, h⟩ := h
      exact .tuple rfl rfl hlen.symm (fun i hi => (h i hi (by omega)).sharedSubtype hD
        (Value.WellFormed.tuple_iff.mp hw _ (List.getElem_mem (by omega))))
  case h_7 =>
      obtain ⟨rfl, rfl, rfl, hlen, h⟩ := h
      exact .cons rfl rfl rfl (fun _ _ => .refl rfl) hlen.symm
        (fun i hi => (h i hi (by omega)).sharedSubtype hD
          ((Value.WellFormed.cons_iff.mp hw).2.2 _ (List.getElem_mem (by omega))))
  case h_8 =>
      obtain ⟨rfl, rfl, T_d, hT, hc, hlen, h⟩ := h
      obtain ⟨⟨Td, hd, ha, _⟩, _⟩ := Value.WellFormed.adt_iff.mp hw
      obtain rfl := hT.unique hd
      exact .consAdt rfl rfl hT ha.symm rfl (fun _ _ => .refl rfl) hc rfl hlen.symm
        (fun i hi => (h i hi (by omega)).sharedSubtype hD
          (TypeDecl.fieldTypes_wellFormed hD hT hw i (by omega)))
  case h_9 =>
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

theorem ConstructorRefines.fold
    {D : DeclCtx} {T : String} {T_d : TypeDecl} {c : Nat}
    {αs : List (Option Lifetime)} {τs : List Value}
    (hT : D.HasTypeDecl T T_d) (hc : c < T_d.constructors.length) :
    ConstructorRefines D (.adt T αs τs)
      (.cons T c τs (T_d.fieldTypes c αs τs)) := by
  rw [ConstructorRefines]
  exact ⟨rfl, rfl, T_d, hT, hc, rfl,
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
  | none => rw [ConstructorRefines]; exact h
  | some α => exact (hd.not_live hl.1).elim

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
      case h_2 | h_3 | h_4 | h_5 | h_6 | h_7 | h_8 =>
          rename_i heq
          cases heq
      case h_9 =>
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
      case h_1 | h_3 | h_4 | h_5 | h_6 | h_7 | h_8 =>
          rename_i heq
          cases heq
      case h_9 =>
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
      case h_1 | h_2 | h_4 | h_5 | h_6 | h_7 | h_8 =>
          rename_i heq
          cases heq
      case h_9 =>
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
      case h_1 | h_2 | h_3 | h_5 | h_6 | h_7 | h_8 =>
          rename_i heq
          cases heq
      case h_9 =>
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
      case h_1 | h_2 | h_3 | h_4 | h_6 | h_7 | h_8 =>
          rename_i heq
          cases heq
      case h_9 =>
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
      case h_1 | h_2 | h_3 | h_4 | h_5 | h_7 | h_8 =>
          rename_i heq
          cases heq
      case h_9 =>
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
      case h_1 | h_2 | h_3 | h_4 | h_5 | h_6 =>
          rename_i heq
          cases heq
      case h_9 =>
          subst h₀
          exact hwhole
  case h_8 =>
      unfold ConstructorRefines at h₀
      split at h₀
      case h_1 | h_2 | h_3 | h_4 | h_5 | h_6 | h_7 | h_8 =>
          rename_i heq
          cases heq
      case h_9 =>
          subst h₀
          exact hwhole
  case h_9 =>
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
