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

open Classical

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

/-- **All the lifetimes of a type-substituted value** (layout annotations included). -/
theorem Value.mem_allLifetimes_subst_id {θ : String → Value} (hθ : ∀ a, (θ a).ClosedIn [])
    {x : Lifetime} (v : Value) (hx : x ∈ (v.subst ⟨id, θ⟩).allLifetimes) :
    x ∈ v.allLifetimes ∨ ∃ a, x ∈ (θ a).allLifetimes := by
  have hsh := Subst.shift_id_of_closed hθ
  have hlist : ∀ vs : List Value, (∀ v ∈ vs, x ∈ (v.subst ⟨id, θ⟩).allLifetimes →
      x ∈ v.allLifetimes ∨ ∃ a, x ∈ (θ a).allLifetimes) →
      x ∈ (vs.map (Value.subst ⟨id, θ⟩)).foldl (fun acc τ => acc ∪ τ.allLifetimes) ∅ →
      x ∈ vs.foldl (fun acc τ => acc ∪ τ.allLifetimes) ∅ ∨ ∃ a, x ∈ (θ a).allLifetimes := by
    intro vs ih h
    obtain ⟨_, hv', hx⟩ := (Values.mem_foldl_allLifetimes_iff.mp h).resolve_left
      (Finset.notMem_empty x)
    obtain ⟨v, hv, rfl⟩ := List.mem_map.mp hv'
    rcases ih v hv hx with h | h
    · exact Or.inl (Values.mem_foldl_allLifetimes_iff.mpr (Or.inr ⟨v, hv, h⟩))
    · exact Or.inr h
  revert hx
  apply Value.rec
    (motive_1 := fun v => x ∈ (v.subst ⟨id, θ⟩).allLifetimes →
      x ∈ v.allLifetimes ∨ ∃ a, x ∈ (θ a).allLifetimes)
    (motive_2 := fun vs => ∀ v ∈ vs, x ∈ (v.subst ⟨id, θ⟩).allLifetimes →
      x ∈ v.allLifetimes ∨ ∃ a, x ∈ (θ a).allLifetimes)
    (t := v)
  case lit | symbolic => intros; simp_all [Value.subst, Value.allLifetimes]
  case var => intro a h; exact Or.inr ⟨a, by simpa [Value.subst] using h⟩
  case tuple =>
    intro τs ih h
    simp only [Value.subst, Value.allLifetimes] at h ⊢
    exact hlist τs ih h
  case mutBorrow =>
    intro α p q ihp ihq h
    simp only [Value.subst, Value.allLifetimes, optLftVar_map_rename_id, Finset.mem_union] at h ⊢
    rcases h with (h | h) | h
    · left; simp only [h, true_or]
    · rcases ihp h with h' | h'
      · left; simp only [h', true_or, or_true]
      · exact Or.inr h'
    · rcases ihq h with h' | h'
      · left; simp only [h', or_true]
      · exact Or.inr h'
  case shrBorrow | mutLoan | shrLoan =>
    intro α p ih h
    simp only [Value.subst, Value.allLifetimes, optLftVar_map_rename_id, Finset.mem_union] at h ⊢
    rcases h with h | h
    · left; simp only [h, true_or]
    · rcases ih h with h' | h'
      · left; simp only [h', or_true]
      · exact Or.inr h'
  case box | bot =>
    intro p ih h
    simp only [Value.subst, Value.allLifetimes] at h ⊢
    exact ih h
  case resBorrow =>
    intro α p β f ihp ihf h
    simp only [Value.subst, Value.allLifetimes, optLftVar_map_rename_id, Finset.mem_union] at h ⊢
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
    simp only [Value.subst, Value.allLifetimes, optLftVar_map_rename_id, Finset.mem_union] at h ⊢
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
    simp only [Value.subst, Value.allLifetimes, Finset.mem_union] at h ⊢
    rcases h with h | h
    · left; left
      simpa only [optLftVar_map_rename_id, List.map_id'] using h
    · rcases hlist τs ih h with h' | h'
      · left; simp only [h', or_true]
      · exact Or.inr h'
  case cons =>
    intro T n τs υs ih ihυ h
    simp only [Value.subst, Value.allLifetimes, Finset.mem_union] at h ⊢
    rcases h with h | h
    · rcases hlist τs ih h with h' | h'
      · left; simp only [h', true_or]
      · exact Or.inr h'
    · rcases hlist υs ihυ h with h' | h'
      · left; simp only [h', or_true]
      · exact Or.inr h'
  case fnPtr =>
    intro n C τs τ ihs ih h
    simp only [Value.subst, Value.allLifetimes, hsh, lftVarConstraints_rename_id,
      Finset.mem_union] at h ⊢
    rcases h with (h | h) | h
    · left; simp only [h, true_or]
    · rcases hlist τs ihs h with h' | h'
      · left; simp only [h', true_or, or_true]
      · exact Or.inr h'
    · rcases ih h with h' | h'
      · left; simp only [h', or_true]
      · exact Or.inr h'
  case ifThenElse =>
    intro s τ₀ τ₁ ih₀ ih₁ h
    simp only [Value.subst, Value.allLifetimes, Finset.mem_union] at h ⊢
    rcases h with h | h
    · exact (ih₀ h).imp Or.inl id
    · exact (ih₁ h).imp Or.inr id
  case nil => intro v hv; cases hv
  case cons =>
    intro τ τs ih ihs v hv
    rcases List.mem_cons.mp hv with rfl | hv
    · exact ih
    · exact ihs v hv

/-! ### Contexts in which a substituted type variable stays forgettable -/

/-- The bindable lifetimes of `Γ` are live, not consumed, and below no other lifetime.
    Proof-only. -/
def ExtLftCtx.Good (Γ : ExtLftCtx) : Prop :=
  Γ.exists ⊆ Γ.ctx.live ∧ Γ.exists ∩ Γ.consumed = ∅ ∧ ∀ x ∈ Γ.exists, Γ.ctx.OnlyBelowSelf x

/-- `Γ₂` is reached from `Γ`: its lifetime context weakens that of `Γ`, it forbids no more,
    and it is good. Proof-only. -/
def ExtLftCtx.Below (Γ Γ₂ : ExtLftCtx) : Prop :=
  Ctx.Le Γ.ctx Γ₂.ctx ∧ Γ₂.forbidden ⊆ Γ.forbidden ∧ Γ₂.Good

/-- The types `θ a` of the forgettable type variables are extended-forgettable in every context
    reached from `Γ`. Proof-only. -/
def TyForgetOk (D : DeclCtx) (Δ Δ_d : TyVarCtx) (θ : String → Value) (Γ : ExtLftCtx) : Prop :=
  ∀ Γ₂, Γ.Below Γ₂ → ∀ a, TyVarForget Δ_d a → ∀ (μ : Option Lifetime) (Α : LftSet)
    (inside : Bool), Γ₂.NotForbidden μ → ExtForgettable D Δ Γ₂ μ Α inside (θ a)

namespace ExtLftCtx.Good

variable {Γ : ExtLftCtx}

theorem sealed (_ : Γ.Good) : Γ.seal.Good :=
  ⟨Finset.empty_subset _, Finset.empty_inter _, fun x hx => absurd hx (Finset.notMem_empty x)⟩

theorem of_exists_empty {Γ : ExtLftCtx} (h : Γ.exists = ∅) : Γ.Good := by
  refine ⟨?_, ?_, ?_⟩
  · rw [h]; exact Finset.empty_subset _
  · rw [h]; exact Finset.empty_inter _
  · intro x hx; rw [h] at hx; exact absurd hx (Finset.notMem_empty x)

theorem restrict (h : Γ.Good) (α : Option Lifetime) : (Γ.restrict α).Good := by
  refine ⟨fun x hx => h.1 (Finset.mem_filter.mp hx).1, ?_,
    fun x hx => h.2.2 x (Finset.mem_filter.mp hx).1⟩
  apply Finset.eq_empty_of_forall_notMem
  intro x hx
  simp only [ExtLftCtx.restrict, Finset.mem_inter, Finset.mem_union, Finset.mem_filter] at hx
  rcases hx.2 with hc | hc
  · exact Finset.notMem_empty x (h.2.1 ▸ Finset.mem_inter.mpr ⟨hx.1.1, hc⟩)
  · exact hc.2 hx.1.2

theorem withExists_diff (h : Γ.Good) (s : Finset Lifetime) :
    (Γ.withExists (Γ.exists \ s)).Good := by
  refine ⟨fun x hx => h.1 (Finset.mem_sdiff.mp hx).1, ?_,
    fun x hx => h.2.2 x (Finset.mem_sdiff.mp hx).1⟩
  apply Finset.eq_empty_of_forall_notMem
  intro x hx
  simp only [ExtLftCtx.withExists, Finset.mem_inter, Finset.mem_sdiff] at hx
  exact Finset.notMem_empty x (h.2.1 ▸ Finset.mem_inter.mpr ⟨hx.1.1, hx.2⟩)

theorem kill (h : Γ.Good) (α : Option Lifetime) : (Γ.kill α).Good := by
  refine ⟨fun x hx => (Finset.mem_inter.mp hx).2, ?_, fun x hx c hc hs => ?_⟩
  · apply Finset.eq_empty_of_forall_notMem
    intro x hx
    simp only [ExtLftCtx.kill, Finset.mem_inter] at hx
    exact Finset.notMem_empty x (h.2.1 ▸ Finset.mem_inter.mpr ⟨hx.1.1, hx.2⟩)
  · have hx' := (Finset.mem_inter.mp hx).1
    rcases α with _ | a
    · exact h.2.2 x hx' c hc hs
    · exact h.2.2 x hx' c (Finset.mem_filter.mp hc).1 hs

theorem split (h : Γ.Good) {Γs : List ExtLftCtx} (hs : Γ.Split Γs) (k : Nat)
    (hk : k < Γs.length) : Γs[k].Good := by
  have hsub : Γs[k].exists ⊆ Γ.exists := fun y hy =>
    hs.2.1 (Finset.mem_biUnion.mpr ⟨⟨k, hk⟩, Finset.mem_univ _, hy⟩)
  have hctx : Γs[k].ctx = Γ.ctx := by simpa using hs.1 ⟨k, hk⟩
  have hcons : Γs[k].consumed = Γ.consumed ∪ (Γ.exists \ Γs[k].exists) := by
    simpa using hs.2.2.2 ⟨k, hk⟩
  refine ⟨fun x hx => by rw [hctx]; exact h.1 (hsub hx), ?_,
    fun x hx => by rw [hctx]; exact h.2.2 x (hsub hx)⟩
  apply Finset.eq_empty_of_forall_notMem
  intro x hx
  rw [hcons] at hx
  simp only [Finset.mem_inter, Finset.mem_union, Finset.mem_sdiff] at hx
  rcases hx.2 with hc | hc
  · exact Finset.notMem_empty x (h.2.1 ▸ Finset.mem_inter.mpr ⟨hsub hx.1, hc⟩)
  · exact hc.2 hx.1

/-- The context of ExtForgettable-Cons-Exists, for `μ^?` not forbidden. -/
theorem consExists (h : Γ.Good) {μ : Option Lifetime} (hμ : Γ.NotForbidden μ)
    {γs : List Lifetime} :
    ((Γ.withExists (Γ.exists \ γs.toFinset)).extendC (LftOptConstraint.leEach μ γs)).Good := by
  have hW := h.withExists_diff γs.toFinset
  refine ⟨fun x hx => (Finset.mem_inter.mp hx).2, ?_, fun x hx c hc hs => ?_⟩
  · apply Finset.eq_empty_of_forall_notMem
    intro x hx
    simp only [ExtLftCtx.extendC, ExtLftCtx.extend, Finset.mem_inter] at hx
    exact Finset.notMem_empty x (hW.2.1 ▸ Finset.mem_inter.mpr ⟨hx.1.1, hx.2⟩)
  · have hx' : x ∈ Γ.exists := (Finset.mem_sdiff.mp (Finset.mem_inter.mp hx).1).1
    simp only [ExtLftCtx.extendC, ExtLftCtx.extend, ExtLftCtx.withExists] at hc
    rw [LftCtx.extend_eq_killSet] at hc
    obtain ⟨u, v⟩ := c
    simp only at hs
    subst hs
    rcases LftCtx.mem_extendPre_constraints (Finset.mem_filter.mp hc).1 with hc | ⟨⟨e, he, hu, -⟩, -⟩
    · exact h.2.2 u hx' _ hc rfl
    · exfalso
      simp only [LftOptConstraint.leEach, List.mem_map] at he
      obtain ⟨γ, -, rfl⟩ := he
      exact hμ u hu (Finset.mem_union_left _ hx')

end ExtLftCtx.Good

namespace ExtLftCtx.Below

theorem refl {Γ : ExtLftCtx} (h : Γ.Good) : Γ.Below Γ := ⟨Ctx.Le.refl _, subset_rfl, h⟩

theorem trans {Γ Γ₁ Γ₂ : ExtLftCtx} (h₁ : Γ.Below Γ₁) (h₂ : Γ₁.Below Γ₂) : Γ.Below Γ₂ :=
  ⟨h₁.1.trans h₂.1, h₂.2.1.trans h₁.2.1, h₂.2.2⟩

end ExtLftCtx.Below

namespace TyForgetOk

variable {D : DeclCtx} {Δ Δ_d : TyVarCtx} {θ : String → Value} {Γ : ExtLftCtx}

theorem mono (h : TyForgetOk D Δ Δ_d θ Γ) {Γ₁ : ExtLftCtx} (h₁ : Γ.Below Γ₁) :
    TyForgetOk D Δ Δ_d θ Γ₁ := fun Γ₂ h₂ => h Γ₂ (h₁.trans h₂)

theorem apply (h : TyForgetOk D Δ Δ_d θ Γ) (hg : Γ.Good) {a : String} (ha : TyVarForget Δ_d a)
    {μ : Option Lifetime} (hμ : Γ.NotForbidden μ) (Α : LftSet) (inside : Bool) :
    ExtForgettable D Δ Γ μ Α inside (θ a) := h Γ (.refl hg) a ha μ Α inside hμ

end TyForgetOk

namespace ExtLftCtx.Good

variable {Γ : ExtLftCtx}

theorem below_seal (h : Γ.Good) : Γ.Below Γ.seal :=
  ⟨Ctx.Le.refl _, (ExtLftCtx.forbidden_seal Γ).le, h.sealed⟩

theorem below_restrict (h : Γ.Good) (α : Option Lifetime) : Γ.Below (Γ.restrict α) :=
  ⟨Ctx.Le.refl _, (ExtLftCtx.forbidden_restrict Γ α).le, h.restrict α⟩

theorem below_kill (h : Γ.Good) (α : Option Lifetime) : Γ.Below (Γ.kill α) :=
  ⟨Ctx.Le.kill_self _ _, ExtLftCtx.forbidden_kill_subset Γ α, h.kill α⟩

theorem below_sealKill (h : Γ.Good) (α : Option Lifetime) : Γ.Below (Γ.seal.kill α) :=
  h.below_seal.trans (h.sealed.below_kill α)

theorem below_split (h : Γ.Good) {Γs : List ExtLftCtx} (hs : Γ.Split Γs) (k : Nat)
    (hk : k < Γs.length) : Γ.Below Γs[k] :=
  ⟨by rw [hs.ctx_eq k hk]; exact Ctx.Le.refl _, hs.forbidden_subset k hk, h.split hs k hk⟩

theorem below_withExists (h : Γ.Good) (s : Finset Lifetime) :
    Γ.Below (Γ.withExists (Γ.exists \ s)) :=
  ⟨Ctx.Le.refl _, ExtLftCtx.forbidden_withExists_diff_subset Γ s, h.withExists_diff s⟩

theorem below_consExists (h : Γ.Good) {μ : Option Lifetime} (hμ : Γ.NotForbidden μ)
    (γs : List Lifetime) :
    Γ.Below ((Γ.withExists (Γ.exists \ γs.toFinset)).extendC (LftOptConstraint.leEach μ γs)) :=
  ⟨Ctx.Le.self_extend_nil _ _, (ExtLftCtx.forbidden_extendC_subset _ _).trans
    (ExtLftCtx.forbidden_withExists_diff_subset Γ _), h.consExists hμ⟩

end ExtLftCtx.Good

/-- The field types of a constructor under a type substitution. -/
theorem TypeDecl.fieldTypes_subst_id {D : DeclCtx} (hD : D.WellFormed) {θ : String → Value}
    {T : String} {T_d : TypeDecl} (hd : D.HasTypeDecl T T_d) {n : Nat}
    {αs γs : List (Option Lifetime)} {τs : List Value}
    (hlen : T_d.typeVars.length ≤ τs.length) :
    (T_d.fieldTypes n αs τs γs).map (Value.subst ⟨id, θ⟩) =
      T_d.fieldTypes n αs (τs.map (Value.subst ⟨id, θ⟩)) γs := by
  have h := LLBCA.Call.fieldTypes_subst (σ := ⟨id, θ⟩) (n := n) (αs := αs) (γs := γs) hD hd hlen
  simpa only [Option.map_id, List.map_id] using h

end BorrowCheck.BC

end
