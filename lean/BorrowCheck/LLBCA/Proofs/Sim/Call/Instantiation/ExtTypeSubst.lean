/-
  BorrowCheck.LLBCA.Proofs.Sim.Call.Instantiation.ExtTypeSubst — the type-variable half of the
  callee instantiation of extended subtyping and extended forgettability.

  A substitution `⟨id, θ⟩` instantiates the type variables by closed types and leaves the
  lifetimes. This file gathers its interaction with lifetime maps (`replace_dead`, renamings)
  and with the lifetimes and forbidden lifetimes of a value. Proof-only.
-/
module

public import BorrowCheck.LLBCA.Proofs.Sim.Call.Instantiation.TotalSubstitution
public import BorrowCheck.BC.Proofs.ExtInstantiateRec

@[expose] public section

namespace BorrowCheck.BC

/-! ### Type-only substitutions -/

theorem optLftVar_map_rename_id (α : Option LftVar) : α.map (LftVar.rename id) = α := by
  simp [LftVar.rename_id_fun]

theorem lftVarConstraints_rename_id (C : List LftVarConstraint) :
    C.map (fun c => (⟨c.shorter.map (LftVar.rename id), c.longer.map (LftVar.rename id)⟩ :
      LftVarConstraint)) = C := by
  conv_rhs => rw [← List.map_id C]
  apply List.map_congr_left
  intro c _
  simp only [optLftVar_map_rename_id, id]

theorem Subst.shift_id_of_closed {θ : String → Value} (hθ : ∀ a, (θ a).ClosedIn []) :
    (⟨id, θ⟩ : Subst).shift = ⟨id, θ⟩ :=
  Subst.shift_eq_of_LC hθ

/-- **Type substitution commutes with a lifetime map**, for closed types. -/
theorem Value.subst_mapOptLifetimes {θ : String → Value} (hθ : ∀ a, (θ a).ClosedIn [])
    (g : Option Lifetime → Option Lifetime) (v : Value) :
    (v.subst ⟨id, θ⟩).mapOptLifetimes g =
      (v.mapOptLifetimes g).subst ⟨id, fun a => (θ a).mapOptLifetimes g⟩ := by
  have hθ' : ∀ a, ((fun a => (θ a).mapOptLifetimes g) a).ClosedIn [] := fun a =>
    (Value.closedIn_mapOptLifetimes_iff g (θ a)).mpr (hθ a)
  have hsh := Subst.shift_id_of_closed hθ
  have hsh' := Subst.shift_id_of_closed hθ'
  apply Value.rec
    (motive_1 := fun v => (v.subst ⟨id, θ⟩).mapOptLifetimes g =
      (v.mapOptLifetimes g).subst ⟨id, fun a => (θ a).mapOptLifetimes g⟩)
    (motive_2 := fun vs => (vs.map (Value.subst ⟨id, θ⟩)).map (Value.mapOptLifetimes g) =
      (vs.map (Value.mapOptLifetimes g)).map (Value.subst ⟨id, fun a => (θ a).mapOptLifetimes g⟩))
    (t := v)
  case lit | symbolic => intros; simp only [Value.subst, Value.mapOptLifetimes]
  case var => intro a; simp only [Value.subst, Value.mapOptLifetimes]
  case tuple =>
    intro τs ih
    simp only [Value.subst, Value.mapOptLifetimes, ih]
  case mutBorrow =>
    intro α p q ihp ihq
    simp only [Value.subst, Value.mapOptLifetimes, ihp, ihq, optLftVar_map_rename_id]
  case shrBorrow | mutLoan | shrLoan =>
    intros
    rename_i ih
    simp only [Value.subst, Value.mapOptLifetimes, ih, optLftVar_map_rename_id]
  case box | bot =>
    intros
    rename_i ih
    simp only [Value.subst, Value.mapOptLifetimes, ih]
  case resBorrow =>
    intro α p β f ihp ihf
    simp only [Value.subst, Value.mapOptLifetimes, ihp, ihf, optLftVar_map_rename_id]
  case resLoan =>
    intro α p q β f ihp ihq ihf
    simp only [Value.subst, Value.mapOptLifetimes, ihp, ihq, ihf, optLftVar_map_rename_id]
  case adt =>
    intro T αs τs ih
    simp only [Value.subst, Value.mapOptLifetimes, ih, optLftVar_map_rename_id, List.map_id']
  case cons =>
    intro T n τs υs ih ihυ
    simp only [Value.subst, Value.mapOptLifetimes, ih, ihυ]
  case fnPtr =>
    intro n C τs τ ihs ih
    simp only [Value.subst, Value.mapOptLifetimes, hsh, hsh', ihs, ih,
      lftVarConstraints_rename_id]
  case ifThenElse =>
    intro s τ₀ τ₁ ih₀ ih₁
    simp only [Value.subst, Value.mapOptLifetimes, ih₀, ih₁]
  case nil => rfl
  case cons =>
    intro τ τs ih ihs
    simp only [List.map_cons, ih, ihs]

/-- **The lifetimes of a type-substituted value**: those of the value and those of the
    substituted types (outside the layout annotations). -/
theorem Value.mem_lifetimes_subst_id {θ : String → Value} (hθ : ∀ a, (θ a).ClosedIn [])
    {x : Lifetime} (v : Value) (hx : x ∈ (v.subst ⟨id, θ⟩).lifetimes) :
    x ∈ v.lifetimes ∨ ∃ a, x ∈ (θ a).lifetimes := by
  have hsh := Subst.shift_id_of_closed hθ
  revert hx
  apply Value.rec
    (motive_1 := fun v => x ∈ (v.subst ⟨id, θ⟩).lifetimes →
      x ∈ v.lifetimes ∨ ∃ a, x ∈ (θ a).lifetimes)
    (motive_2 := fun vs => ∀ v ∈ vs, x ∈ (v.subst ⟨id, θ⟩).lifetimes →
      x ∈ v.lifetimes ∨ ∃ a, x ∈ (θ a).lifetimes)
    (t := v)
  case lit | symbolic => intros; simp_all [Value.subst, Value.lifetimes]
  case var => intro a h; exact Or.inr ⟨a, by simpa [Value.subst] using h⟩
  case tuple =>
    intro τs ih h
    simp only [Value.subst, Value.lifetimes, mem_foldl_union, Finset.notMem_empty, false_or,
      List.mem_map] at h ⊢
    obtain ⟨_, ⟨v, hv, rfl⟩, hx⟩ := h
    rcases ih v hv hx with h | h
    · exact Or.inl ⟨v, hv, h⟩
    · exact Or.inr h
  case mutBorrow =>
    intro α p q ihp ihq h
    simp only [Value.subst, Value.lifetimes, optLftVar_map_rename_id, Finset.mem_union] at h ⊢
    rcases h with (h | h) | h
    · exact Or.inl (Or.inl (Or.inl h))
    · exact (ihp h).imp (fun h => Or.inl (Or.inr h)) id
    · exact (ihq h).imp (fun h => Or.inr h) id
  case shrBorrow | mutLoan | shrLoan =>
    intro α p ih h
    simp only [Value.subst, Value.lifetimes, optLftVar_map_rename_id, Finset.mem_union] at h ⊢
    rcases h with h | h
    · exact Or.inl (Or.inl h)
    · exact (ih h).imp (fun h => Or.inr h) id
  case box =>
    intro p ih h
    simp only [Value.subst, Value.lifetimes] at h ⊢
    exact ih h
  case bot =>
    intro p _ h
    simp [Value.subst, Value.lifetimes] at h
  case resBorrow =>
    intro α p β f ihp ihf h
    simp only [Value.subst, Value.lifetimes, optLftVar_map_rename_id, Finset.mem_union] at h ⊢
    rcases h with ((h | h) | h) | h
    · left; simp only [h, true_or]
    · rcases ihp h with h' | h'
      · left; simp only [h', true_or, or_true]
      · exact Or.inr h'
    · left; simp only [h, true_or, or_true]
    · rcases ihf h with h' | h'
      · left; simp only [h', or_true]
      · exact Or.inr h'
  case resLoan =>
    intro α p q β f ihp ihq ihf h
    simp only [Value.subst, Value.lifetimes, optLftVar_map_rename_id, Finset.mem_union] at h ⊢
    rcases h with (((h | h) | h) | h) | h
    · left; simp only [h, true_or]
    · rcases ihp h with h' | h'
      · left; simp only [h', true_or, or_true]
      · exact Or.inr h'
    · rcases ihq h with h' | h'
      · left; simp only [h', true_or, or_true]
      · exact Or.inr h'
    · left; simp only [h, true_or, or_true]
    · rcases ihf h with h' | h'
      · left; simp only [h', or_true]
      · exact Or.inr h'
  case adt =>
    intro T αs τs ih h
    simp only [Value.subst, Value.lifetimes, Finset.mem_union, mem_foldl_union,
      Finset.notMem_empty, false_or, List.mem_map] at h ⊢
    rcases h with h | ⟨_, ⟨v, hv, rfl⟩, hx⟩
    · left; left
      simpa only [optLftVar_map_rename_id, List.map_id'] using h
    · rcases ih v hv hx with h | h
      · exact Or.inl (Or.inr ⟨v, hv, h⟩)
      · exact Or.inr h
  case cons =>
    intro T n τs υs _ ihυ h
    simp only [Value.subst, Value.lifetimes, mem_foldl_union, Finset.notMem_empty, false_or,
      List.mem_map] at h ⊢
    obtain ⟨_, ⟨v, hv, rfl⟩, hx⟩ := h
    rcases ihυ v hv hx with h | h
    · exact Or.inl ⟨v, hv, h⟩
    · exact Or.inr h
  case fnPtr =>
    intro n C τs τ ihs ih h
    simp only [Value.subst, Value.lifetimes, hsh, lftVarConstraints_rename_id, Finset.mem_union,
      mem_foldl_union, Finset.notMem_empty, false_or, List.mem_map] at h ⊢
    rcases h with (h | ⟨_, ⟨v, hv, rfl⟩, hx⟩) | h
    · exact Or.inl (Or.inl (Or.inl h))
    · rcases ihs v hv hx with h | h
      · exact Or.inl (Or.inl (Or.inr ⟨v, hv, h⟩))
      · exact Or.inr h
    · exact (ih h).imp (fun h => Or.inr h) id
  case ifThenElse =>
    intro s τ₀ τ₁ ih₀ ih₁ h
    simp only [Value.subst, Value.lifetimes, Finset.mem_union] at h ⊢
    rcases h with h | h
    · exact (ih₀ h).imp Or.inl id
    · exact (ih₁ h).imp Or.inr id
  case nil => intro v hv; cases hv
  case cons =>
    intro τ τs ih ihs v hv
    rcases List.mem_cons.mp hv with rfl | hv
    · exact ih
    · exact ihs v hv

/-- A type substitution by types without forbidden lifetimes keeps a value free of forbidden
    lifetimes. -/
theorem ExtLftCtx.noForbidden_subst_id {Γ : ExtLftCtx} {θ : String → Value}
    (hθ : ∀ a, (θ a).ClosedIn []) (hθF : ∀ a, Γ.NoForbidden (θ a)) {v : Value}
    (hv : Γ.NoForbidden v) : Γ.NoForbidden (v.subst ⟨id, θ⟩) := by
  apply Finset.eq_empty_of_forall_notMem
  intro x hx
  obtain ⟨hx₁, hx₂⟩ := Finset.mem_inter.mp hx
  rcases Value.mem_lifetimes_subst_id hθ v hx₁ with h | ⟨a, h⟩
  · exact Finset.notMem_empty x (hv ▸ Finset.mem_inter.mpr ⟨h, hx₂⟩)
  · exact Finset.notMem_empty x (hθF a ▸ Finset.mem_inter.mpr ⟨h, hx₂⟩)

end BorrowCheck.BC

end
