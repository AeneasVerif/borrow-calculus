module

public import BorrowCheck.LLBC.Proofs.Sim.Weak.Operands
public import BorrowCheck.LLBCA.Proofs.Typing.HiddenDistinct
public import BorrowCheck.LLBCA.Proofs.Typing.SharedHiddenConstraints
public import BorrowCheck.LLBCA.Proofs.Sim.Environment.Invariant
public import BorrowCheck.LLBCA.Proofs.Sim.Environment.HiddenConsAnon
public import BorrowCheck.LLBCA.Proofs.Sim.Operand.Operand
public import BorrowCheck.LLBCA.Proofs.EnlargeCyclicSets
public import BorrowCheck.LLBCA.Proofs.ExpandTyping
public import BorrowCheck.LLBCA.Proofs.ExpandFn
public import BorrowCheck.LLBCA.Refinement
public import BorrowCheck.LLBCA.Reorganization
@[expose] public section

/-! # The ADT hidden lifetimes of the LLBC execution state

The LLBC simulation records, in `ExecutionState`, that the hidden lifetimes of the ADT values
of the environment are hidden in the lifetime context: `hidden_adt(Ω) ⊆ Γ.hidden` (Lean-only).
This file proves that the operand, rvalue and reorganization steps preserve it. -/

namespace BorrowCheck.LLBCA

/-! ### Environments -/

private theorem mem_foldl_union_iff' {α : Type} (f : α → Finset Lifetime) {x : Lifetime} :
    ∀ (l : List α) (s : Finset Lifetime),
      x ∈ l.foldl (fun acc a => acc ∪ f a) s ↔ x ∈ s ∨ ∃ a ∈ l, x ∈ f a
  | [], s => by simp
  | a :: l, s => by
      rw [List.foldl_cons, mem_foldl_union_iff' f l, Finset.mem_union]
      simp only [List.mem_cons, exists_eq_or_imp]
      tauto

theorem Env.mem_hiddenAdt_iff {Ω : Env} {x : Lifetime} :
    x ∈ Ω.hiddenAdt ↔ ∃ bv ∈ Ω.bindings, x ∈ bv.2.hiddenAdt := by
  unfold Env.hiddenAdt
  rw [mem_foldl_union_iff']
  simp

theorem Env.hiddenAdt_subset_iff {Ω : Env} {H : Finset Lifetime} :
    Ω.hiddenAdt ⊆ H ↔ ∀ bv ∈ Ω.bindings, bv.2.hiddenAdt ⊆ H := by
  constructor
  · intro h bv hbv x hx
    exact h (Env.mem_hiddenAdt_iff.mpr ⟨bv, hbv, hx⟩)
  · intro h x hx
    obtain ⟨bv, hbv, hx⟩ := Env.mem_hiddenAdt_iff.mp hx
    exact h bv hbv hx

theorem Value.mem_hiddenAdt_tuple {vs : List Value} {x : Lifetime} :
    x ∈ (Value.tuple vs).hiddenAdt ↔ ∃ v ∈ vs, x ∈ v.hiddenAdt := by
  simp only [Value.hiddenAdt]
  rw [mem_foldl_union_iff']
  simp

theorem Value.mem_hiddenAdt_adt {T : String} {n : Nat} {cons : Bool}
    {αs? : Option (List (Option Lifetime))} {τs : List BC.Value} {vs : List Value}
    {ηs : List Lifetime} {x : Lifetime} :
    x ∈ (Value.adt T n cons αs? τs vs ηs).hiddenAdt ↔ (∃ v ∈ vs, x ∈ v.hiddenAdt) ∨ x ∈ ηs := by
  simp only [Value.hiddenAdt, Finset.mem_union, List.mem_toFinset]
  rw [mem_foldl_union_iff']
  simp

theorem Value.hiddenAdt_eq_of_hiddenAdtM {v w : Value} (h : v.hiddenAdtM = w.hiddenAdtM) :
    v.hiddenAdt = w.hiddenAdt := by
  ext x
  rw [← Value.mem_hiddenAdtM, ← Value.mem_hiddenAdtM, h]

private theorem write_exists_read {v new out : Value} {P : PathElems}
    (hwrite : Write v P new out) : ∃ old, Read v P old := by
  induction hwrite with
  | base hP hout => exact ⟨_, .base hP rfl⟩
  | var hv hP hout hinner ih =>
      obtain ⟨old, hr⟩ := ih
      exact ⟨old, .var hv hP hr⟩
  | derefBox hv hP hout hinner ih =>
      obtain ⟨old, hr⟩ := ih
      exact ⟨old, .derefBox hv hP hr⟩
  | derefMutBorrow hv hP hout hinner ih =>
      obtain ⟨old, hr⟩ := ih
      exact ⟨old, .derefMutBorrow hv hP hr⟩
  | cyclicMutBorrow hv hP hout hinner ih =>
      obtain ⟨old, hr⟩ := ih
      exact ⟨old, .cyclicMutBorrow hv hP hr⟩
  | virtualMutLoan hv hP hout hinner ih =>
      obtain ⟨old, hr⟩ := ih
      exact ⟨old, .virtualMutLoan hv hP hr⟩
  | fakeMutLoan hv hP hout hinner ih =>
      obtain ⟨old, hr⟩ := ih
      exact ⟨old, .fakeMutLoan hv hP hr⟩
  | bot hv hP hout hinner ih =>
      obtain ⟨old, hr⟩ := ih
      exact ⟨old, .bot hv hP hr⟩
  | shrLoan hv hP hout hinner ih =>
      obtain ⟨old, hr⟩ := ih
      exact ⟨old, .shrLoan hv hP hr⟩
  | activatedResBorrow hv hP hout hinner ih =>
      obtain ⟨old, hr⟩ := ih
      exact ⟨old, .activatedResBorrow hv hP hr⟩
  | resLoan hv hP hout hinner ih =>
      obtain ⟨old, hr⟩ := ih
      exact ⟨old, .resLoan hv hP hr⟩
  | activatedResLoan hv hP hout hinner ih =>
      obtain ⟨old, hr⟩ := ih
      exact ⟨old, .activatedResLoan hv hP hr⟩
  | ghost hv hP hout hinner ih =>
      obtain ⟨old, hr⟩ := ih
      exact ⟨old, .ghost hv hP hr⟩
  | cyclicResLoan hv hP hout hinner ih =>
      obtain ⟨old, hr⟩ := ih
      exact ⟨old, .cyclicResLoan hv hP hr⟩
  | ifThenElse hv hP hout hinner ih =>
      obtain ⟨old, hr⟩ := ih
      exact ⟨old, .ifThenElse hv hP hr⟩
  | fieldTuple hv hget hP hout hinner ih =>
      obtain ⟨old, hr⟩ := ih
      exact ⟨old, .fieldTuple hv hget hP hr⟩
  | fieldAdt hv hget hP hout hinner ih =>
      obtain ⟨old, hr⟩ := ih
      exact ⟨old, .fieldAdt hv hget hP hr⟩

/-- A write adds to the ADT hidden lifetimes of the environment at most those of the written
    value. -/
theorem EnvWrite.hiddenAdt_subset {Ω Ω' : Env} {π : Path} {new : Value} {H : Finset Lifetime}
    (hw : EnvWrite Ω π new Ω') (hΩ : Ω.hiddenAdt ⊆ H) (hnew : new.hiddenAdt ⊆ H) :
    Ω'.hiddenAdt ⊆ H := by
  obtain ⟨hlook, hwrite, hΩ'⟩ := hw
  obtain ⟨old, hread⟩ := write_exists_read hwrite
  have hadd := EnvWrite.hiddenAdtM_add (EnvWrite.base hlook hwrite hΩ') (EnvRead.base hlook hread)
  intro x hx
  have hx' : x ∈ Ω'.hiddenAdtM + old.hiddenAdtM :=
    Multiset.mem_add.mpr (Or.inl (Env.mem_hiddenAdtM.mpr hx))
  rw [hadd] at hx'
  rcases Multiset.mem_add.mp hx' with hx'' | hx''
  case inl => exact hΩ (Env.mem_hiddenAdtM.mp hx'')
  case inr => exact hnew ((Value.mem_hiddenAdtM _).mp hx'')

theorem EnvRead.hiddenAdt_subset_of {Ω : Env} {π : Path} {w : Value} {H : Finset Lifetime}
    (hr : EnvRead Ω π w) (hΩ : Ω.hiddenAdt ⊆ H) : w.hiddenAdt ⊆ H :=
  hr.hiddenAdt_subset.trans hΩ

theorem Env.hiddenAdt_consAnon_subset {Ω : Env} {v : Value} {H : Finset Lifetime} :
    (Env.consAnon v Ω).hiddenAdt ⊆ H ↔ v.hiddenAdt ⊆ H ∧ Ω.hiddenAdt ⊆ H := by
  rw [Env.hiddenAdt_consAnon, Finset.union_subset_iff]

theorem Env.hiddenAdt_pushAnon_subset {Ω : Env} {v : Value} {H : Finset Lifetime} :
    (Ω.pushAnon v).hiddenAdt ⊆ H ↔ v.hiddenAdt ⊆ H ∧ Ω.hiddenAdt ⊆ H := by
  rw [← Env.hiddenAdt_consAnon_subset]
  rfl

theorem Env.hiddenAdt_consAnonList_subset {Ω : Env} {vs : List Value} {H : Finset Lifetime} :
    (Env.consAnonList vs Ω).hiddenAdt ⊆ H ↔ (∀ v ∈ vs, v.hiddenAdt ⊆ H) ∧ Ω.hiddenAdt ⊆ H := by
  induction vs with
  | nil => simp [Env.consAnonList]
  | cons v vs ih =>
      show (Env.consAnon v (Env.consAnonList vs Ω)).hiddenAdt ⊆ H ↔ _
      rw [Env.hiddenAdt_consAnon_subset, ih]
      simp only [List.mem_cons, forall_eq_or_imp]
      tauto

/-- An environment whose values each have at most the ADT hidden lifetimes of a value of
    another environment has at most its ADT hidden lifetimes. -/
theorem Env.hiddenAdt_subset_of_bindings {Ω Ω' : Env}
    (h : ∀ bv' ∈ Ω'.bindings, ∃ bv ∈ Ω.bindings, bv'.2.hiddenAdt ⊆ bv.2.hiddenAdt) :
    Ω'.hiddenAdt ⊆ Ω.hiddenAdt := by
  refine Env.hiddenAdt_subset_iff.mpr fun bv' hbv' => ?_
  obtain ⟨bv, hbv, hsub⟩ := h bv' hbv'
  exact hsub.trans (Env.hiddenAdt_subset_iff.mp (subset_refl _) bv hbv)

private theorem forall₂_exists_left {α β : Type} {R : α → β → Prop} {l₁ : List α} {l₂ : List β}
    (h : List.Forall₂ R l₁ l₂) : ∀ b ∈ l₂, ∃ a ∈ l₁, R a b := by
  induction h with
  | nil => intro b hb; simp at hb
  | cons hab _ ih =>
      intro b hb
      rcases List.mem_cons.mp hb with rfl | hb
      case inl => exact ⟨_, List.mem_cons_self, hab⟩
      case inr =>
        obtain ⟨a, ha, hr⟩ := ih b hb
        exact ⟨a, List.mem_cons_of_mem _ ha, hr⟩

theorem Env.hiddenAdt_subset_of_forall₂ {Ω Ω' : Env}
    (h : List.Forall₂ (fun bv bv' : Binder × Value => bv'.2.hiddenAdt ⊆ bv.2.hiddenAdt)
      Ω.bindings Ω'.bindings) :
    Ω'.hiddenAdt ⊆ Ω.hiddenAdt := by
  apply Env.hiddenAdt_subset_of_bindings
  intro bv' hbv'
  obtain ⟨bv, hbv, hsub⟩ := forall₂_exists_left h bv' hbv'
  exact ⟨bv, hbv, hsub⟩

private theorem mem_bindings_mapValues (f : Value → Value) :
    ∀ (el : List EnvElem) (bv' : Binder × Value),
      bv' ∈ (Env.mk (el.map fun e => match e with
        | .binding b v => .binding b (f v)
        | .frame => .frame)).bindings →
      ∃ bv ∈ (Env.mk el).bindings, bv'.2 = f bv.2
  | [], bv', h => by simp at h
  | .frame :: el, bv', h => by
      simp only [List.map_cons, Env.bindings_cons_frame] at h ⊢
      exact mem_bindings_mapValues f el bv' h
  | .binding b v :: el, bv', h => by
      simp only [List.map_cons, Env.bindings_cons_binding, List.mem_cons] at h ⊢
      rcases h with rfl | h
      case inl => exact ⟨(b, v), Or.inl rfl, rfl⟩
      case inr =>
        obtain ⟨bv, hbv, he⟩ := mem_bindings_mapValues f el bv' h
        exact ⟨bv, Or.inr hbv, he⟩

theorem Env.hiddenAdt_expandFn_subset (s : SymbolId) (b : Bool) (Ω : Env) :
    (Ω.expandFn s b).hiddenAdt ⊆ Ω.hiddenAdt := by
  apply Env.hiddenAdt_subset_of_bindings
  intro bv' hbv'
  obtain ⟨bv, hbv, he⟩ := mem_bindings_mapValues (Value.expandFn s b) Ω.elems bv' hbv'
  refine ⟨bv, hbv, ?_⟩
  rw [he, Value.hiddenAdt_expandFn]

/-! ### Subtyping, ending lifetimes and substitutions keep the ADT hidden lists -/

theorem Subtype.hiddenAdt_eq {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : BC.ExtLftCtx}
    {Α : BC.LftSet} {Λ : Finset LoanId} {v v' : Value}
    (h : Subtype D Δ Γ Α Λ v v') : v'.hiddenAdt = v.hiddenAdt :=
  Value.hiddenAdt_eq_of_hiddenAdtM h.hiddenAdtM_eq

private theorem envSubtypeAux_forall₂ {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : BC.ExtLftCtx} :
    ∀ (Λ : Finset LoanId) (el el' : List EnvElem), EnvSubtypeAux D Δ Γ Λ el el' →
      List.Forall₂ (fun bv bv' : Binder × Value => bv'.2.hiddenAdt ⊆ bv.2.hiddenAdt)
        (Env.mk el).bindings (Env.mk el').bindings
  | _, [], [], _ => by simp
  | Λ, .binding b v :: el, .binding b' v' :: el', h => by
      obtain ⟨-, hsub, hrest⟩ := h
      simp only [Env.bindings_cons_binding]
      exact List.Forall₂.cons (by rw [hsub.hiddenAdt_eq])
        (envSubtypeAux_forall₂ _ el el' hrest)
  | Λ, .frame :: el, .frame :: el', h => by
      simp only [Env.bindings_cons_frame]
      exact envSubtypeAux_forall₂ Λ el el' h
  | _, [], .binding _ _ :: _, h => h.elim
  | _, [], .frame :: _, h => h.elim
  | _, .binding _ _ :: _, [], h => h.elim
  | _, .binding _ _ :: _, .frame :: _, h => h.elim
  | _, .frame :: _, [], h => h.elim
  | _, .frame :: _, .binding _ _ :: _, h => h.elim

theorem EnvSubtype.hiddenAdt_subset {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : BC.ExtLftCtx}
    {Ω Ω' : Env} (h : EnvSubtype D Δ Γ Ω Ω') : Ω'.hiddenAdt ⊆ Ω.hiddenAdt :=
  Env.hiddenAdt_subset_of_forall₂ (envSubtypeAux_forall₂ _ Ω.elems Ω'.elems h)

theorem Value.EndLifetimes.hiddenAdtM_eq {D : BC.DeclCtx} {Γ : LftCtx} {v v' : Value}
    (h : Value.EndLifetimes D Γ v v') : v'.hiddenAdtM = v.hiddenAdtM := by
  induction h with
  | lit hv hv' | mutLoan hv hv' | cyclicMutLoan hv hv' | shrBorrow hv hv'
  | deadShrBorrow hv hv' | resBorrow hv hv' | cyclicResBorrow hv hv' | botNone hv hv'
  | deadMutBorrow hv hv' | fnPtr hv hv' =>
      subst hv hv'
      simp only [Value.hiddenAdtM]
  | var hv hv' _ ih | fakeMutLoan hv hv' _ ih | shrLoan hv hv' _ ih
  | activatedResBorrow hv hv' _ _ _ ih | resLoan hv hv' _ _ _ _ _ ih
  | activatedResLoan hv hv' _ _ _ _ ih | ghost hv hv' _ ih
  | cyclicResLoan hv hv' _ _ _ _ ih | box hv hv' _ ih | botSome hv hv' _ _ ih
  | mutBorrow hv hv' _ _ _ ih | cyclicMutBorrow hv hv' _ _ _ _ _ ih
  | virtualMutLoan hv hv' _ _ _ _ ih | ifThenElse hv hv' _ _ _ ih =>
      subst hv hv'
      simpa only [Value.hiddenAdtM] using ih
  | tuple hv hv' hlen _ ih =>
      subst hv hv'
      simp only [Value.hiddenAdtM]
      congr 1
      refine List.ext_getElem (by simp [hlen]) (fun i h₁ h₂ => ?_)
      simp only [List.getElem_map]
      exact ih i (by simpa using h₂)
  | adt hv hv' _ _ _ _ hlen _ ih | cons hv hv' _ _ hlen _ ih =>
      subst hv hv'
      simp only [Value.hiddenAdtM]
      congr 2
      refine List.ext_getElem (by simp [hlen]) (fun i h₁ h₂ => ?_)
      simp only [List.getElem_map]
      exact ih i (by simpa using h₂)

theorem Env.EndLifetimes.hiddenAdt_subset {D : BC.DeclCtx} {Γ : LftCtx} {Ω Ω' : Env}
    (h : Env.EndLifetimes D Γ Ω Ω') : Ω'.hiddenAdt ⊆ Ω.hiddenAdt := by
  apply Env.hiddenAdt_subset_of_forall₂
  refine List.Forall₂.imp ?_ h.2
  intro bv bv' hbv
  rw [Value.hiddenAdt_eq_of_hiddenAdtM hbv.2.hiddenAdtM_eq]

mutual
theorem Value.hiddenAdtM_substLifetimes (σ : Lifetime → Lifetime) :
    ∀ v : Value, (v.substLifetimes σ).hiddenAdtM = v.hiddenAdtM.map σ
  | .lit .. | .mutLoan .. | .deadMutBorrow .. | .cyclicMutLoan .. | .shrBorrow ..
  | .deadShrBorrow .. | .resBorrow .. | .cyclicResBorrow .. | .bot none _ | .fnPtr .. => by
      simp only [Value.substLifetimes, Value.hiddenAdtM, Multiset.map_zero]
  | .var _ v | .mutBorrow _ _ _ _ _ v | .cyclicMutBorrow _ _ _ _ _ _ _ v
  | .virtualMutLoan _ _ v _ _ | .fakeMutLoan _ v | .shrLoan _ _ _ v
  | .activatedResBorrow _ _ _ _ v | .resLoan _ _ _ _ _ v _ _ _ _ _
  | .activatedResLoan _ _ _ _ _ v _ | .cyclicResLoan _ _ _ _ _ _ _ v | .box v
  | .ghost v _ | .bot (some v) _ | .ifThenElse _ _ v _ _ => by
      simp only [Value.substLifetimes, Value.hiddenAdtM]
      exact Value.hiddenAdtM_substLifetimes σ v
  | .tuple vs => by
      simp only [Value.substLifetimes, Value.hiddenAdtM]
      exact Values.hiddenAdtM_substLifetimes σ vs
  | .adt _ _ _ _ _ vs ηs => by
      simp only [Value.substLifetimes, Value.hiddenAdtM, Multiset.map_add, Multiset.map_coe]
      rw [Values.hiddenAdtM_substLifetimes σ vs]

theorem Values.hiddenAdtM_substLifetimes (σ : Lifetime → Lifetime) :
    ∀ vs : List Value, ((vs.map (Value.substLifetimes σ)).map fun v : Value => v.hiddenAdtM).sum =
      ((vs.map fun v : Value => v.hiddenAdtM).sum).map σ
  | [] => by simp
  | v :: vs => by
      simp only [List.map_cons, List.sum_cons, Multiset.map_add]
      rw [Value.hiddenAdtM_substLifetimes σ v, Values.hiddenAdtM_substLifetimes σ vs]
end

mutual
theorem Value.hiddenAdtM_substLifetimesNL (σ : Lifetime → Lifetime) :
    ∀ v : Value, (v.substLifetimesNL σ).hiddenAdtM = v.hiddenAdtM.map σ
  | .lit .. | .mutLoan .. | .deadMutBorrow .. | .cyclicMutLoan .. | .shrBorrow ..
  | .deadShrBorrow .. | .resBorrow .. | .cyclicResBorrow .. | .bot none _ | .fnPtr .. => by
      simp only [Value.substLifetimesNL, Value.hiddenAdtM, Multiset.map_zero]
  | .var _ v | .mutBorrow _ _ _ _ _ v | .cyclicMutBorrow _ _ _ _ _ _ _ v
  | .virtualMutLoan _ _ v _ _ | .fakeMutLoan _ v | .shrLoan _ _ _ v
  | .activatedResBorrow _ _ _ _ v | .resLoan _ _ _ _ _ v _ _ _ _ _
  | .activatedResLoan _ _ _ _ _ v _ | .cyclicResLoan _ _ _ _ _ _ _ v | .box v
  | .ghost v _ | .bot (some v) _ | .ifThenElse _ _ v _ _ => by
      simp only [Value.substLifetimesNL, Value.hiddenAdtM]
      exact Value.hiddenAdtM_substLifetimesNL σ v
  | .tuple vs => by
      simp only [Value.substLifetimesNL, Value.hiddenAdtM]
      exact Values.hiddenAdtM_substLifetimesNL σ vs
  | .adt _ _ _ _ _ vs ηs => by
      simp only [Value.substLifetimesNL, Value.hiddenAdtM, Multiset.map_add, Multiset.map_coe]
      rw [Values.hiddenAdtM_substLifetimesNL σ vs]

theorem Values.hiddenAdtM_substLifetimesNL (σ : Lifetime → Lifetime) :
    ∀ vs : List Value, ((vs.map (Value.substLifetimesNL σ)).map fun v : Value => v.hiddenAdtM).sum =
      ((vs.map fun v : Value => v.hiddenAdtM).sum).map σ
  | [] => by simp
  | v :: vs => by
      simp only [List.map_cons, List.sum_cons, Multiset.map_add]
      rw [Value.hiddenAdtM_substLifetimesNL σ v, Values.hiddenAdtM_substLifetimesNL σ vs]
end

private theorem hiddenAdt_subset_image_of_hiddenAdtM {v w : Value} {σ : Lifetime → Lifetime}
    (h : w.hiddenAdtM = v.hiddenAdtM.map σ) : w.hiddenAdt ⊆ v.hiddenAdt.image σ := by
  intro x hx
  rw [← Value.mem_hiddenAdtM, h] at hx
  obtain ⟨y, hy, rfl⟩ := Multiset.mem_map.mp hx
  exact Finset.mem_image_of_mem σ ((Value.mem_hiddenAdtM _).mp hy)

private theorem hiddenAdt_image_mono {Ω : Env} {v : Value} {σ : Lifetime → Lifetime}
    (hv : ∃ bv ∈ Ω.bindings, v = bv.2) : v.hiddenAdt.image σ ⊆ Ω.hiddenAdt.image σ := by
  obtain ⟨bv, hbv, rfl⟩ := hv
  exact Finset.image_subset_image (Env.hiddenAdt_subset_iff.mp (subset_refl _) bv hbv)

theorem Env.hiddenAdt_substLifetimes_subset (σ : Lifetime → Lifetime) (Ω : Env) :
    (Env.substLifetimes σ Ω).hiddenAdt ⊆ Ω.hiddenAdt.image σ := by
  refine Env.hiddenAdt_subset_iff.mpr fun bv' hbv' => ?_
  obtain ⟨bv, hbv, he⟩ := mem_bindings_mapValues (Value.substLifetimes σ) Ω.elems bv' hbv'
  rw [he]
  exact (hiddenAdt_subset_image_of_hiddenAdtM (Value.hiddenAdtM_substLifetimes σ bv.2)).trans
    (hiddenAdt_image_mono ⟨bv, hbv, rfl⟩)

theorem Env.hiddenAdt_substLifetimesNL_subset (σ : Lifetime → Lifetime) (Ω : Env) :
    (Env.substLifetimesNL σ Ω).hiddenAdt ⊆ Ω.hiddenAdt.image σ := by
  refine Env.hiddenAdt_subset_iff.mpr fun bv' hbv' => ?_
  obtain ⟨bv, hbv, he⟩ := mem_bindings_mapValues (Value.substLifetimesNL σ) Ω.elems bv' hbv'
  rw [he]
  exact (hiddenAdt_subset_image_of_hiddenAdtM (Value.hiddenAdtM_substLifetimesNL σ bv.2)).trans
    (hiddenAdt_image_mono ⟨bv, hbv, rfl⟩)

/-! ### Ending loans and borrows -/

theorem subtypedValSequence.hiddenAdt_eq {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : BC.ExtLftCtx}
    {Α : BC.LftSet} {Λ : Finset LoanId} {v v_f : Value} {τs : List BC.Value}
    (h : subtypedValSequence D Δ Γ Α Λ v τs v_f) : v_f.hiddenAdt = v.hiddenAdt :=
  Value.hiddenAdt_eq_of_hiddenAdtM h.hiddenAdtM_eq

theorem Write.hiddenAdt_subset_union' {source target new : Value} {P : PathElems}
    (hwrite : Write source P new target) :
    target.hiddenAdt ⊆ source.hiddenAdt ∪ new.hiddenAdt := by
  obtain ⟨old, hread⟩ := write_exists_read hwrite
  exact hwrite.hiddenAdt_subset_union hread

theorem DirectEnlargeCyclicSets.hiddenAdt_subset {Γ : LftCtx} {Ω Ω' : Env}
    {H : Finset Lifetime} (h : DirectEnlargeCyclicSets Γ Ω Ω') (hΩ : Ω.hiddenAdt ⊆ H) :
    Ω'.hiddenAdt ⊆ H := by
  cases h with
  | mutable hb hl hsub hlive hw₁ hw₂ =>
      have hΩ₁ := hw₁.hiddenAdt_subset hΩ
        (by simpa only [Value.hiddenAdt] using hb.hiddenAdt_subset_of hΩ)
      exact hw₂.hiddenAdt_subset hΩ₁ (by simp [Value.hiddenAdt])
  | reserved hl hb hsub hlive hw₁ hw₂ =>
      have hΩ₁ := hw₁.hiddenAdt_subset hΩ
        (by simpa only [Value.hiddenAdt] using hl.hiddenAdt_subset_of hΩ)
      exact hw₂.hiddenAdt_subset hΩ₁ (by simp [Value.hiddenAdt])

theorem EnlargeCyclicSets.hiddenAdt_subset {Γ : LftCtx} {Ω Ω' : Env} {H : Finset Lifetime}
    (h : EnlargeCyclicSets Γ Ω Ω') (hΩ : Ω.hiddenAdt ⊆ H) : Ω'.hiddenAdt ⊆ H :=
  EnlargeCyclicSets.preserve (P := fun Ω₀ => Ω₀.hiddenAdt ⊆ H)
    (fun hd hP => hd.hiddenAdt_subset hP) h hΩ

private theorem hiddenAdt_ite_fake {c : Bool} {α : Option Lifetime} {v : Value} :
    (if c then Value.fakeMutLoan α v else v).hiddenAdt = v.hiddenAdt := by
  cases c with
  | false => simp
  | true => simp [Value.hiddenAdt]

theorem DirectReorgEnd.hiddenAdt_subset {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx}
    {Ω Ω' : Env} {H : Finset Lifetime} (h : DirectReorgEnd D Δ Γ Ω Ω')
    (hΩ : Ω.hiddenAdt ⊆ H) : Ω'.hiddenAdt ⊆ H := by
  cases h with
  | deadMutBorrow hr hw =>
      exact hw.hiddenAdt_subset hΩ (by simp [Value.hiddenAdt])
  | deadShrBorrow hr hw =>
      exact hw.hiddenAdt_subset hΩ (by simp [Value.hiddenAdt])
  | shrBorrowKeep hr hdead hlive hw =>
      exact hw.hiddenAdt_subset hΩ (by simp [Value.hiddenAdt])
  | shrBorrowKill hr hdead hw =>
      exact hw.hiddenAdt_subset hΩ (by simp [Value.hiddenAdt])
  | shrLoan hr hdead hw =>
      exact hw.hiddenAdt_subset hΩ (by simpa only [Value.hiddenAdt] using hr.hiddenAdt_subset_of hΩ)
  | mutBorrowKeep hr hdead hlive hw =>
      exact hw.hiddenAdt_subset hΩ (by simpa only [Value.hiddenAdt] using hr.hiddenAdt_subset_of hΩ)
  | mutBorrowKill hb hl hdisj hdead hα hw₁ hsrc hout hseq hw₂ =>
      have hΩ₁ := hw₁.hiddenAdt_subset hΩ (by simp [Value.hiddenAdt])
      refine hw₂.hiddenAdt_subset hΩ₁ ?_
      rw [hiddenAdt_ite_fake, hseq.hiddenAdt_eq]
      simpa only [Value.hiddenAdt] using hb.hiddenAdt_subset_of hΩ
  | virtualMutLoan hl hdead hα hsrc hout hseq hw =>
      refine hw.hiddenAdt_subset hΩ ?_
      simp only [Value.hiddenAdt]
      rw [hseq.hiddenAdt_eq]
      simpa only [Value.hiddenAdt] using hl.hiddenAdt_subset_of hΩ
  | fakeMutLoan hr hdead hw =>
      exact hw.hiddenAdt_subset hΩ (by simpa only [Value.hiddenAdt] using hr.hiddenAdt_subset_of hΩ)
  | cyclicMutBorrowKeep hr hw =>
      exact hw.hiddenAdt_subset hΩ (by simpa only [Value.hiddenAdt] using hr.hiddenAdt_subset_of hΩ)
  | cyclicMutLoan hr hdead hw =>
      exact hw.hiddenAdt_subset hΩ (by simp [Value.hiddenAdt])
  | mutBorrowCyclic hb hl hdead hα hwrite hw =>
      refine hw.hiddenAdt_subset hΩ ?_
      simp only [Value.hiddenAdt]
      refine hwrite.hiddenAdt_subset_union'.trans (Finset.union_subset ?_ (by simp [Value.hiddenAdt]))
      simpa only [Value.hiddenAdt] using hb.hiddenAdt_subset_of hΩ
  | cyclicMutBorrow hb hl hdisj hw₁ hsrc hout hseq hw₂ =>
      have hΩ₁ := hw₁.hiddenAdt_subset hΩ (by simp [Value.hiddenAdt])
      refine hw₂.hiddenAdt_subset hΩ₁ ?_
      rw [hiddenAdt_ite_fake, hseq.hiddenAdt_eq]
      simpa only [Value.hiddenAdt] using hb.hiddenAdt_subset_of hΩ
  | resBorrowKeep hr hdead hlive hw =>
      exact hw.hiddenAdt_subset hΩ (by simp [Value.hiddenAdt])
  | resBorrowActivate hl hb hdead hdisj hsrc hout hseq hvb hv'b hβ hvis hvl hv'l hv''l hw₁ hw₂ =>
      rename_i res_l res_b vis vis' ℓ α₀ α_b β₀ β'_l α_l β_b β_l τ_p_l τ_f_l τ_p_b τ_f_b_0 τ_f_b
        τ_s_l τ_s_b v_c v_p v_b v'_b v_l v'_l v''_l v_src Ω₁ P_src Α_b
      have hl₀ : v''_l.hiddenAdt = ∅ := by
        subst hv''l hv'l hvl
        cases res_l with
        | false =>
            simp only [Bool.false_eq_true, if_false, Value.hiddenAdt]
            rw [hiddenAdt_ite_fake]
            simp [Value.hiddenAdt]
        | true =>
            simp only [if_true, Value.hiddenAdt]
            rw [hiddenAdt_ite_fake]
            simp [Value.hiddenAdt]
      have hΩ₁ := hw₁.hiddenAdt_subset hΩ (by simp [hl₀])
      refine hw₂.hiddenAdt_subset hΩ₁ ?_
      have hb₀ : v'_b.hiddenAdt = v_p.hiddenAdt := by
        subst hv'b hvb
        cases res_b with
        | false => simp [Value.hiddenAdt]
        | true => simp [Value.hiddenAdt]
      rw [hb₀, hseq.hiddenAdt_eq]
      simpa only [Value.hiddenAdt] using hl.hiddenAdt_subset_of hΩ
  | resBorrowCyclic hl hrb hdead hvb hv'b hwrite hβ hvis hvl hv'l hv''l hw =>
      rename_i π_l Pi_b res_l res_b vis vis' ℓ Α_c α₀ α_b β₀ β'_l α_l β_b β_l τ_p_l τ_f_l τ_p_b
        τ_f_b_0 τ_f_b τ_s_l τ_s_b v_c v'_c v_b v'_b v_l v'_l v''_l
      have hb₀ : v'_b.hiddenAdt = ∅ := by
        subst hv'b hvb
        cases res_b with
        | false => simp [Value.hiddenAdt]
        | true => simp [Value.hiddenAdt]
      have hl₀ : v''_l.hiddenAdt = v'_c.hiddenAdt := by
        subst hv''l hv'l hvl
        cases res_l with
        | false =>
            simp only [Bool.false_eq_true, if_false]
            rw [hiddenAdt_ite_fake]
            simp [Value.hiddenAdt]
        | true =>
            simp only [if_true, Value.hiddenAdt]
            rw [hiddenAdt_ite_fake]
            simp [Value.hiddenAdt]
      refine hw.hiddenAdt_subset hΩ ?_
      rw [hl₀]
      refine hwrite.hiddenAdt_subset_union'.trans (Finset.union_subset ?_ (by simp [hb₀]))
      simpa only [Value.hiddenAdt] using hl.hiddenAdt_subset_of hΩ
  | cyclicResBorrow hl hb hdisj hsrc hout hseq hw₁ hw₂ =>
      have hΩ₁ := hw₁.hiddenAdt_subset hΩ (by simp [Value.hiddenAdt])
      refine hw₂.hiddenAdt_subset hΩ₁ ?_
      simp only [Value.hiddenAdt]
      rw [hseq.hiddenAdt_eq]
      simpa only [Value.hiddenAdt] using hl.hiddenAdt_subset_of hΩ
  | cyclicResBorrowMutReturn hl hrb hdead hwrite hseq₁ hsrc hout hseq₂ hβ hv'f hw =>
      subst hv'f
      refine hw.hiddenAdt_subset hΩ ?_
      rw [hiddenAdt_ite_fake, hseq₂.hiddenAdt_eq, hseq₁.hiddenAdt_eq]
      refine hwrite.hiddenAdt_subset_union'.trans (Finset.union_subset ?_ (by simp [Value.hiddenAdt]))
      simpa only [Value.hiddenAdt] using hl.hiddenAdt_subset_of hΩ
  | cyclicResBorrowKeep hr hdead hlive hw =>
      exact hw.hiddenAdt_subset hΩ (by simp [Value.hiddenAdt])
  | activatedResBorrow hr hα hβ hw =>
      exact hw.hiddenAdt_subset hΩ (by simpa only [Value.hiddenAdt] using hr.hiddenAdt_subset_of hΩ)
  | resLoanKeep hr hdead hlive hw =>
      exact hw.hiddenAdt_subset hΩ (by simpa only [Value.hiddenAdt] using hr.hiddenAdt_subset_of hΩ)
  | activatedResLoan hr hα hβ hw =>
      exact hw.hiddenAdt_subset hΩ (by simpa only [Value.hiddenAdt] using hr.hiddenAdt_subset_of hΩ)
  | enlargeCyclicSets he =>
      exact he.hiddenAdt_subset hΩ

theorem ReorgEnd.hiddenAdt_subset {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx}
    {Ω Ω' : Env} {H : Finset Lifetime} (h : ReorgEnd D Δ Γ Ω Ω') (hΩ : Ω.hiddenAdt ⊆ H) :
    Ω'.hiddenAdt ⊆ H := by
  induction h with
  | refl => exact hΩ
  | tail _ hlast ih => exact hlast.hiddenAdt_subset ih

/-! ### Reorganizations -/

theorem DirectReorg.hiddenAdt_preservation {D : BC.DeclCtx} {Δ : TyVarCtx}
    {Γ Γ' : LftCtx} {Ω Ω' : Env} (he : DirectReorg D Δ Γ Ω Γ' Ω')
    (hΩ : Ω.hiddenAdt ⊆ Γ.hidden) : Ω'.hiddenAdt ⊆ Γ'.hidden := by
  cases he with
  | equiv hle hge hΩ' =>
      subst hΩ'
      rw [← hle.2]
      exact hΩ
  | freshLifetime hfresh _ hΓ hΩ' =>
      subst hΓ hΩ'
      exact hΩ
  | addConstraint hα hβ hΓ hΩ' =>
      subst hΓ hΩ'
      exact hΩ
  | addHiddenConstraint hlive hη hΓ hhcv hΩ' =>
      subst hΓ hΩ'
      exact hΩ
  | collapseLifetimes hmap heq hnot hfixed hΓ hΩ' =>
      rename_i σ α β
      subst hΩ'
      rw [hΓ.2]
      exact (Env.hiddenAdt_substLifetimes_subset σ Ω).trans (Finset.image_subset_image hΩ)
  | substLifetimes hinj hfixes hΓ hΩ' =>
      rename_i σ
      subst hΩ'
      rw [hΓ.2]
      exact (Env.hiddenAdt_substLifetimes_subset σ Ω).trans (Finset.image_subset_image hΩ)
  | renameHidden hη hη' hσ hΓ hΩ' =>
      rename_i η η' σ
      subst hΩ'
      rw [hΓ.2]
      exact (Env.hiddenAdt_substLifetimesNL_subset σ Ω).trans (Finset.image_subset_image hΩ)
  | unwrapGhost hΓ hr hdisj hw hun =>
      subst hΓ
      exact hw.hiddenAdt_subset hΩ (by simpa only [Value.hiddenAdt] using hr.hiddenAdt_subset_of hΩ)
  | subtype hΓ hsub hvalid =>
      subst hΓ
      exact hsub.hiddenAdt_subset.trans hΩ
  | subtypeExists hΑ hΑf hΑc hΒ hC hCH hrehide hΓ₁ hsub hrec hle hvalid hhw hΓ' =>
      subst hΓ'
      exact (Env.hiddenAdt_subset_hiddenOf _).trans hhw.2.1.2.2
  | enlargeCyclicSets he hΓ =>
      subst hΓ
      exact he.hiddenAdt_subset hΩ
  | endLifetimes hgroup hhid hendable hΓ hcleanup hno hclosed hmetadata =>
      subst hΓ
      exact hmetadata.hiddenAdt_subset.trans
        (hcleanup.hiddenAdt_subset (hΩ.trans (LftCtx.hidden_subset_killSet hhid)))
  | freshSymbolic hs hp hq hw hΓ =>
      subst hΓ
      exact hw.hiddenAdt_subset hΩ (by simp [Value.hiddenAdt])
  | addIfThenElseTrue hp hun hp' hc hl ht hw hΓ =>
      subst hΓ
      exact hw.hiddenAdt_subset hΩ
        (by simpa only [Value.hiddenAdt] using hp'.read_at_output.hiddenAdt_subset_of hΩ)
  | addIfThenElseFalse hp hun hp' hc hl ht hw hΓ =>
      subst hΓ
      exact hw.hiddenAdt_subset hΩ
        (by simpa only [Value.hiddenAdt] using hp'.read_at_output.hiddenAdt_subset_of hΩ)

theorem Reorg.hiddenAdt_preservation {D : BC.DeclCtx} {Δ : TyVarCtx}
    {Γ Γ' : LftCtx} {Ω Ω' : Env} (he : Reorg D Δ Γ Ω Γ' Ω')
    (hΩ : Ω.hiddenAdt ⊆ Γ.hidden) : Ω'.hiddenAdt ⊆ Γ'.hidden := by
  have preserve : ∀ {s t : LftCtx × Env},
      Relation.ReflTransGen
        (fun s t : LftCtx × Env => DirectReorg D Δ s.1 s.2 t.1 t.2) s t →
      s.2.hiddenAdt ⊆ s.1.hidden → t.2.hiddenAdt ⊆ t.1.hidden := by
    intro s t hst
    induction hst with
    | refl => exact fun h => h
    | tail _ hlast ih => exact fun h => hlast.hiddenAdt_preservation (ih h)
  exact preserve he hΩ

/-! ### Operands and rvalues -/

theorem Value.hiddenAdt_unghost_subset : ∀ v : Value, v.unghost.hiddenAdt ⊆ v.hiddenAdt
  | .ghost v ηs => by
      simp only [Value.unghost]
      split
      case h_1 => simp [Value.hiddenAdt]
      case h_2 => simp [Value.hiddenAdt]
      case h_3 => exact subset_refl _
  | .lit .. | .var .. | .tuple .. | .mutLoan .. | .mutBorrow .. | .deadMutBorrow ..
  | .cyclicMutLoan .. | .cyclicMutBorrow .. | .virtualMutLoan .. | .fakeMutLoan ..
  | .shrLoan .. | .shrBorrow .. | .deadShrBorrow .. | .resBorrow .. | .activatedResBorrow ..
  | .cyclicResBorrow .. | .resLoan .. | .activatedResLoan .. | .cyclicResLoan .. | .box ..
  | .adt .. | .bot .. | .fnPtr .. | .ifThenElse .. => by
      simp only [Value.unghost]
      exact subset_refl _

private theorem hidden_sequence_preserves {S : Env → Prop}
    {ops : List BC.Operand} {vs : List Value}
    {Ωs : List Env} (henvs : Ωs.length = ops.length + 1)
    (hvalues : vs.length = ops.length)
    (hc : S Ωs[0])
    (hstep : ∀ i (hi : i < ops.length),
      S (Env.consAnonList (vs.take i).reverse Ωs[i]) →
      S (Env.consAnon vs[i] (Env.consAnonList (vs.take i).reverse Ωs[i + 1]))) :
    S (Env.consAnonList vs.reverse Ωs[ops.length]) := by
  have loop : ∀ i (hi : i ≤ ops.length),
      S (Env.consAnonList (vs.take i).reverse Ωs[i]) := by
    intro i
    induction i with
    | zero =>
        intro hi
        simpa only [List.take_zero, List.reverse_nil, Env.consAnonList] using hc
    | succ i ih =>
        intro hi
        have hcur := hstep i (by omega) (ih (by omega))
        have ht : (vs.take (i + 1)).reverse = vs[i] :: (vs.take i).reverse := by
          rw [List.take_add_one, List.getElem?_eq_getElem (by omega)]
          simp
        simpa only [ht, Env.consAnonList] using hcur
  simpa only [← hvalues, List.take_length] using loop ops.length le_rfl

theorem EvalOp.hiddenAdt_subset {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx}
    {Ω Ω' : Env} {op : BC.Operand} {v : Value} {H : Finset Lifetime}
    (h : EvalOp D Δ Γ Ω op v Ω') (hΩ : Ω.hiddenAdt ⊆ H) :
    (Env.consAnon v Ω').hiddenAdt ⊆ H := by
  induction h with
  | move hop hp hm hc hw hv' =>
      subst hv'
      rw [Env.hiddenAdt_consAnon_subset]
      exact ⟨(Value.hiddenAdt_unghost_subset _).trans (hp.read_at_output.hiddenAdt_subset_of hΩ),
        hw.hiddenAdt_subset hΩ (by simp [Value.hiddenAdt])⟩
  | copy hop hp hc _ hΩ' =>
      subst hΩ'
      rw [Env.hiddenAdt_consAnon_subset, hc.hiddenAdt_eq_empty]
      exact ⟨Finset.empty_subset _, hΩ⟩
  | lit hop hv hΩ' | literalValue hop hv hΩ' =>
      subst hv hΩ'
      rw [Env.hiddenAdt_consAnon_subset]
      exact ⟨by simp [Value.hiddenAdt], hΩ⟩
  | @tuple Ω op v Ω' ops vs Ωs hop hv henvs hstart hend hvalues hsteps ih =>
      subst hv
      have hstack := hidden_sequence_preserves (S := fun Ω => Ω.hiddenAdt ⊆ H) henvs hvalues
        (hstart ▸ hΩ) (fun i hi hcur => ih i hi hcur)
      rw [hend, Env.hiddenAdt_consAnonList_subset] at hstack
      rw [Env.hiddenAdt_consAnon_subset]
      refine ⟨?_, hstack.2⟩
      intro x hx
      obtain ⟨w, hw, hx⟩ := Value.mem_hiddenAdt_tuple.mp hx
      exact hstack.1 w (List.mem_reverse.mpr hw) hx
  | @cons Ω op v Ω' T n αs τs ops vs τf Ωs Td
      hop hv hd hn hα hτ hl hargs henvs hstart hend hvalues hsteps heq hlen hf ih =>
      subst hv
      have hstack := hidden_sequence_preserves (S := fun Ω => Ω.hiddenAdt ⊆ H) henvs hvalues
        (hstart ▸ hΩ) (fun i hi hcur => ih i hi hcur)
      rw [hend, Env.hiddenAdt_consAnonList_subset] at hstack
      rw [Env.hiddenAdt_consAnon_subset]
      refine ⟨?_, hstack.2⟩
      intro x hx
      rcases Value.mem_hiddenAdt_adt.mp hx with ⟨w, hw, hx⟩ | hx
      case inl => exact hstack.1 w (List.mem_reverse.mpr hw) hx
      case inr => simp at hx

theorem EvalOp.hiddenAdt_tail {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx}
    {Ω Ω' : Env} {op : BC.Operand} {v : Value} {H : Finset Lifetime}
    (h : EvalOp D Δ Γ Ω op v Ω') (hΩ : Ω.hiddenAdt ⊆ H) : Ω'.hiddenAdt ⊆ H :=
  (Env.hiddenAdt_consAnon_subset.mp (h.hiddenAdt_subset hΩ)).2

theorem EvalRv.hiddenAdt_subset {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ Γ' : LftCtx}
    {Ω Ω' : Env} {rv : BC.Rvalue} {v : Value} {H : Finset Lifetime}
    (h : EvalRv D Δ Γ Ω rv v Γ' Ω') (hΩ : Ω.hiddenAdt ⊆ H) :
    (Env.consAnon v Ω').hiddenAdt ⊆ H := by
  rw [Env.hiddenAdt_consAnon_subset]
  cases h with
  | op hrv hop =>
      exact Env.hiddenAdt_consAnon_subset.mp (hop.hiddenAdt_subset hΩ)
  | mutBorrow hrv hp hc hvalid hβ hα hfresh hw hv =>
      subst hv
      exact ⟨by simpa only [Value.hiddenAdt] using hp.read_at_output.hiddenAdt_subset_of hΩ,
        hw.hiddenAdt_subset hΩ (by simp [Value.hiddenAdt])⟩
  | resBorrow hrv hp hfresh hα hβ hle hpc hpf hpLive hfLive hw hv =>
      subst hv
      exact ⟨by simp [Value.hiddenAdt], hw.hiddenAdt_subset hΩ
        (by simpa only [Value.hiddenAdt] using hp.read_at_output.hiddenAdt_subset_of hΩ)⟩
  | shrBorrowFresh hrv hp hβ hα hΓ' _ hview hvalid hfresh hw hv =>
      subst hv
      exact ⟨by simp [Value.hiddenAdt], hw.hiddenAdt_subset hΩ
        (by simpa only [Value.hiddenAdt] using hp.read_at_output.hiddenAdt_subset_of hΩ)⟩
  | shrBorrowBorrow hrv he hp hr hβ hα hproj hΓ' _ hview hvalid hfresh hw hv =>
      subst hv
      have hΩ₁ := he.hiddenAdt_subset hΩ
      have hread := hproj.read_at_output (hr.append (.shrLoan rfl rfl (.base rfl rfl)))
      exact ⟨by simp [Value.hiddenAdt], hw.hiddenAdt_subset hΩ₁
        (by simpa only [Value.hiddenAdt] using hread.hiddenAdt_subset_of hΩ₁)⟩
  | shrBorrowLoan hrv he hp hβ hα hproj hΓ' _ hview hvalid hfresh hw hv =>
      subst hv
      have hΩ₁ := he.hiddenAdt_subset hΩ
      have hread := hproj.read_at_output
        (hp.read_at_output.append (.shrLoan rfl rfl (.base rfl rfl)))
      exact ⟨by simp [Value.hiddenAdt], hw.hiddenAdt_subset hΩ₁
        (by simpa only [Value.hiddenAdt] using hread.hiddenAdt_subset_of hΩ₁)⟩
  | boolNot hrv hop hscalar hv =>
      subst hv
      exact ⟨by simp [Value.hiddenAdt], hop.hiddenAdt_tail hΩ⟩
  | binOpArith hrv hop₁ hscalar₁ hop₂ hscalar₂ hab hv =>
      subst hv
      exact ⟨by simp [Value.hiddenAdt], hop₂.hiddenAdt_tail (hop₁.hiddenAdt_tail hΩ)⟩
  | binOpCmp hrv hop₁ hscalar₁ hop₂ hscalar₂ hv =>
      subst hv
      exact ⟨by simp [Value.hiddenAdt], hop₂.hiddenAdt_tail (hop₁.hiddenAdt_tail hΩ)⟩
  | binOpBoolCmp hrv hop₁ hscalar₁ hop₂ hscalar₂ hv =>
      subst hv
      exact ⟨by simp [Value.hiddenAdt], hop₂.hiddenAdt_tail (hop₁.hiddenAdt_tail hΩ)⟩
  | new hrv hop hv =>
      subst hv
      simpa only [Value.hiddenAdt, Env.hiddenAdt_consAnon_subset] using hop.hiddenAdt_subset hΩ
  | fnPtr hrv hf hlα hlτ hfresh hsig hτ hκ hΓ' hlive hwτ hmove hforget hsym hv hΩ' =>
      subst hv hΩ'
      exact ⟨by simp [Value.hiddenAdt], hΩ⟩

/-! ### Refinements -/

theorem EqModComp.hiddenAdtM_eq {D : BC.DeclCtx} {v v' : Value} (h : EqModComp D v v') :
    v'.hiddenAdtM = v.hiddenAdtM := by
  apply EqModComp.rec (t := h)
    (motive_1 := fun v v' _ => v'.hiddenAdtM = v.hiddenAdtM)
    (motive_2 := fun vs vs' _ =>
      (vs'.map fun v : Value => v.hiddenAdtM).sum = (vs.map fun v : Value => v.hiddenAdtM).sum)
    (motive_3 := fun w w' _ =>
      ∀ τ τ' : BC.Value, (Value.bot w' τ').hiddenAdtM = (Value.bot w τ).hiddenAdtM)
  case lit | mutLoan | deadMutBorrow | cyclicMutLoan | shrBorrow | deadShrBorrow | resBorrow |
    cyclicResBorrow | fnPtr =>
    intros
    subst_vars
    simp only [Value.hiddenAdtM]
  case var | box | mutBorrow | cyclicMutBorrow | virtualMutLoan | fakeMutLoan | shrLoan |
    activatedResBorrow | resLoan | activatedResLoan | ghost | cyclicResLoan | ifThenElse | tuple =>
    intros
    subst_vars
    simp only [Value.hiddenAdtM]
    assumption
  case adt =>
    intros
    subst_vars
    simp only [Value.hiddenAdtM]
    congr 1
  case bot =>
    intros
    subst_vars
    rename_i ih
    exact ih _ _
  case nil =>
    intros
    subst_vars
    rfl
  case cons =>
    intros
    subst_vars
    rename_i ih₁ ih₂
    simp only [List.map_cons, List.sum_cons]
    rw [ih₁, ih₂]
  case none =>
    intros
    subst_vars
    simp only [Value.hiddenAdtM]
  case some =>
    intros
    subst_vars
    simp only [Value.hiddenAdtM]
    assumption

theorem EnvEqModComp.hiddenAdt_subset {D : BC.DeclCtx} {Ω Ω' : Env}
    (h : EnvEqModComp D Ω Ω') : Ω'.hiddenAdt ⊆ Ω.hiddenAdt := by
  apply Env.hiddenAdt_subset_of_forall₂
  induction h with
  | empty hΩ hΩ' =>
      subst hΩ hΩ'
      exact List.Forall₂.nil
  | frame hΩ _ hΩ' ih =>
      subst hΩ hΩ'
      simpa only [Env.bindings_pushFrame] using ih
  | binding hΩ hv _ hΩ' ih =>
      subst hΩ hΩ'
      exact List.Forall₂.cons (by rw [Value.hiddenAdt_eq_of_hiddenAdtM hv.hiddenAdtM_eq]) ih

theorem RawRefine.hiddenAdt_subset {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx}
    {Ω Ω' : Env} (h : RawRefine D Δ Γ Ω Ω') : Ω'.hiddenAdt ⊆ Ω.hiddenAdt := by
  induction h with
  | subtype hsub => exact hsub.hiddenAdt_subset
  | eqModComp heq => exact heq.hiddenAdt_subset
  | refl hΩ => subst hΩ; exact subset_refl _
  | trans _ _ ih₁ ih₂ => exact ih₂.trans ih₁

/-! ### Frames -/

private theorem mem_bindings_popFrameElems :
    ∀ (el : List EnvElem) (bv' : Binder × Value),
      bv' ∈ (Env.mk (Env.popFrameElems el)).bindings →
      ∃ bv ∈ (Env.mk el).bindings, bv'.2 = bv.2
  | [], bv', h => by simp [Env.popFrameElems] at h
  | .frame :: el, bv', h => ⟨bv', by simpa [Env.popFrameElems] using h, rfl⟩
  | .binding b v :: el, bv', h => by
      simp only [Env.popFrameElems, Env.bindings_cons_binding, List.mem_cons] at h ⊢
      rcases h with rfl | h
      case inl => exact ⟨(b, v), Or.inl rfl, rfl⟩
      case inr =>
        obtain ⟨bv, hbv, he⟩ := mem_bindings_popFrameElems el bv' h
        exact ⟨bv, Or.inr hbv, he⟩

theorem Env.hiddenAdt_popFrame_subset (Ω : Env) : Ω.popFrame.hiddenAdt ⊆ Ω.hiddenAdt := by
  apply Env.hiddenAdt_subset_of_bindings
  intro bv' hbv'
  obtain ⟨bv, hbv, he⟩ := mem_bindings_popFrameElems Ω.elems bv' hbv'
  exact ⟨bv, hbv, by rw [he]⟩

theorem Env.bindings_pushCallFrame (Ω_c Ω : Env) :
    (Ω_c.pushCallFrame Ω).bindings = Ω_c.bindings ++ Ω.bindings := by
  simp [Env.pushCallFrame, Env.bindings, List.filterMap_append]

theorem Env.hiddenAdt_pushCallFrame_subset {Ω_c Ω : Env} {H : Finset Lifetime} :
    (Ω_c.pushCallFrame Ω).hiddenAdt ⊆ H ↔ Ω_c.hiddenAdt ⊆ H ∧ Ω.hiddenAdt ⊆ H := by
  simp only [Env.hiddenAdt_subset_iff, Env.bindings_pushCallFrame, List.mem_append]
  constructor
  · intro h
    exact ⟨fun bv hbv => h bv (Or.inl hbv), fun bv hbv => h bv (Or.inr hbv)⟩
  · rintro ⟨h₁, h₂⟩ bv (hbv | hbv)
    case inl => exact h₁ bv hbv
    case inr => exact h₂ bv hbv

end BorrowCheck.LLBCA

end
