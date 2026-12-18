module

public import BorrowCheck.BC.Env
public import BorrowCheck.BC.Proofs.ExpandFn
public import BorrowCheck.BC.Proofs.VariantsBasic
public import BorrowCheck.BC.EvalRvalue
public import Mathlib.Data.Finset.Lattice.Fold
public import Mathlib.Logic.Equiv.Basic

@[expose] public section

namespace BorrowCheck

theorem mem_foldl_union {α β : Type*} [DecidableEq β]
    (f : α → Finset β) (xs : List α) (a : Finset β) (b : β) :
    b ∈ xs.foldl (fun acc x => acc ∪ f x) a ↔
      b ∈ a ∨ ∃ x ∈ xs, b ∈ f x := by
  induction xs generalizing a with
  | nil => simp
  | cons x xs ih => simp [List.foldl_cons, ih, or_assoc]

theorem foldl_union_cons {α β : Type*} [DecidableEq β]
    (f : α → Finset β) (x : α) (xs : List α) :
    (x :: xs).foldl (fun acc y => acc ∪ f y) ∅ =
      f x ∪ xs.foldl (fun acc y => acc ∪ f y) ∅ := by
  ext b
  simp [mem_foldl_union]

namespace BC

@[simp] theorem Ty.substSymbolicIds_id (v : Ty) : v.substSymbolicIds id = v := by
  apply Ty.rec
    (motive_1 := fun v => v.substSymbolicIds id = v)
    (motive_2 := fun vs => vs.map (Ty.substSymbolicIds id) = vs)
    (motive_3 := fun V => ∀ υs, some υs ∈ V → υs.map (Ty.substSymbolicIds id) = υs)
    (motive_4 := fun υs? => ∀ υs, υs? = some υs → υs.map (Ty.substSymbolicIds id) = υs)
    (t := v)
  case lit | var | bot => intros; simp only [Ty.substSymbolicIds]
  case symbolic => intros; simp only [Ty.substSymbolicIds, id_eq]
  case tuple =>
    intro vs ih
    simp only [Ty.substSymbolicIds, ih]
  case mutBorrow =>
    intro α p c ihp ihc
    simp only [Ty.substSymbolicIds, ihp, ihc]
  case shrBorrow | mutLoan | shrLoan | box =>
    intros
    rename_i ih
    simp only [Ty.substSymbolicIds, ih]
  case resBorrow =>
    intro α p β f ihp ihf
    simp only [Ty.substSymbolicIds, ihp, ihf]
  case resLoan =>
    intro α p c β f ihp ihc ihf
    simp only [Ty.substSymbolicIds, ihp, ihc, ihf]
  case adt =>
    intro T αs vs ih
    simp only [Ty.substSymbolicIds, ih]
  case cons =>
    intro T n ts vs iht ihv
    simp only [Ty.substSymbolicIds, ihv]
  case fnPtr =>
    intro n C τs τ ihs ih
    simp only [Ty.substSymbolicIds, ihs, ih]
  case ifThenElse =>
    intro s τ₀ τ₁ ih₀ ih₁
    simp only [Ty.substSymbolicIds, id_eq, ih₀, ih₁]
  case variants =>
    intro T τs V _ ihV
    rw [Ty.substSymbolicIds_variants, Variants.map_optMap_id ihV]
  case nil => rfl
  case cons =>
    intro v vs ih iht
    simp only [List.map_cons, ih, iht]
  case nil => exact Variants.forall_nil
  case cons =>
    intro υs? V h₀ h
    exact Variants.forall_cons h₀ h
  case none => exact OptTys.forall_none
  case some =>
    intro υs h
    exact OptTys.forall_some h

theorem Ty.substSymbolicIds_comp (σ ρ : SymbolicId → SymbolicId) (v : Ty) :
    (v.substSymbolicIds σ).substSymbolicIds ρ = v.substSymbolicIds (ρ ∘ σ) := by
  apply Ty.rec
    (motive_1 := fun v => (v.substSymbolicIds σ).substSymbolicIds ρ = v.substSymbolicIds (ρ ∘ σ))
    (motive_2 := fun vs => (vs.map (Ty.substSymbolicIds σ)).map (Ty.substSymbolicIds ρ) =
      vs.map (Ty.substSymbolicIds (ρ ∘ σ)))
    (motive_3 := fun V => ∀ υs, some υs ∈ V →
      (υs.map (Ty.substSymbolicIds σ)).map (Ty.substSymbolicIds ρ) =
        υs.map (Ty.substSymbolicIds (ρ ∘ σ)))
    (motive_4 := fun υs? => ∀ υs, υs? = some υs →
      (υs.map (Ty.substSymbolicIds σ)).map (Ty.substSymbolicIds ρ) =
        υs.map (Ty.substSymbolicIds (ρ ∘ σ)))
    (t := v)
  case lit | var | bot => intros; simp only [Ty.substSymbolicIds]
  case symbolic => intros; simp only [Ty.substSymbolicIds, Function.comp_apply]
  case tuple =>
    intro vs ih
    simp only [Ty.substSymbolicIds, ih]
  case mutBorrow =>
    intro α p c ihp ihc
    simp only [Ty.substSymbolicIds, ihp, ihc]
  case shrBorrow | mutLoan | shrLoan | box =>
    intros
    rename_i ih
    simp only [Ty.substSymbolicIds, ih]
  case resBorrow =>
    intro α p β f ihp ihf
    simp only [Ty.substSymbolicIds, ihp, ihf]
  case resLoan =>
    intro α p c β f ihp ihc ihf
    simp only [Ty.substSymbolicIds, ihp, ihc, ihf]
  case adt =>
    intro T αs vs ih
    simp only [Ty.substSymbolicIds, ih]
  case cons =>
    intro T n ts vs iht ihv
    simp only [Ty.substSymbolicIds, ihv]
  case fnPtr =>
    intro n C τs τ ihs ih
    simp only [Ty.substSymbolicIds, ihs, ih]
  case ifThenElse =>
    intro s τ₀ τ₁ ih₀ ih₁
    simp only [Ty.substSymbolicIds, Function.comp_apply, ih₀, ih₁]
  case variants =>
    intro T τs V _ ihV
    rw [Ty.substSymbolicIds_variants, Ty.substSymbolicIds_variants, Ty.substSymbolicIds_variants,
      Variants.map_optMap_map]
    congr 1
    apply Variants.map_optMap_congr
    intro υs hυs
    rw [← ihV υs hυs, List.map_map]
  case nil => rfl
  case cons =>
    intro v vs ih iht
    simp only [List.map_cons, ih, iht]
  case nil => exact Variants.forall_nil
  case cons =>
    intro υs? V h₀ h
    exact Variants.forall_cons h₀ h
  case none => exact OptTys.forall_none
  case some =>
    intro υs h
    exact OptTys.forall_some h

/-- Only non-layout symbol occurrences constrain the renaming. -/
theorem Ty.substSymbolicIds_congr (v : Ty) {σ ρ : SymbolicId → SymbolicId}
    (h : ∀ s ∈ v.symbolicIds, σ s = ρ s) :
    v.substSymbolicIds σ = v.substSymbolicIds ρ := by
  revert h
  apply Ty.rec
    (motive_1 := fun v => (∀ s ∈ v.symbolicIds, σ s = ρ s) →
      v.substSymbolicIds σ = v.substSymbolicIds ρ)
    (motive_2 := fun vs =>
      (∀ s ∈ vs.foldl (fun acc v => acc ∪ v.symbolicIds) ∅, σ s = ρ s) →
      vs.map (Ty.substSymbolicIds σ) = vs.map (Ty.substSymbolicIds ρ))
    (motive_3 := fun V => ∀ υs, some υs ∈ V →
      (∀ s ∈ υs.foldl (fun acc v => acc ∪ v.symbolicIds) ∅, σ s = ρ s) →
      υs.map (Ty.substSymbolicIds σ) = υs.map (Ty.substSymbolicIds ρ))
    (motive_4 := fun υs? => ∀ υs, υs? = some υs →
      (∀ s ∈ υs.foldl (fun acc v => acc ∪ v.symbolicIds) ∅, σ s = ρ s) →
      υs.map (Ty.substSymbolicIds σ) = υs.map (Ty.substSymbolicIds ρ))
    (t := v)
  case lit | var | bot => intros; simp only [Ty.substSymbolicIds]
  case symbolic =>
    intro s l h
    have hs := h s (by simp [Ty.symbolicIds])
    simp only [Ty.substSymbolicIds, hs]
  case tuple =>
    intro vs ih h
    simp only [Ty.symbolicIds] at h
    simp only [Ty.substSymbolicIds, ih h]
  case mutBorrow =>
    intro α p c ihp ihc h
    simp only [Ty.symbolicIds, Finset.mem_union, or_imp, forall_and] at h
    simp only [Ty.substSymbolicIds, ihp h.1, ihc h.2]
  case shrBorrow | mutLoan | shrLoan | box =>
    intros
    rename_i ih h
    simp only [Ty.symbolicIds] at h
    simp only [Ty.substSymbolicIds, ih h]
  case resBorrow =>
    intro α p β f ihp ihf h
    simp only [Ty.symbolicIds, Finset.mem_union, or_imp, forall_and] at h
    simp only [Ty.substSymbolicIds, ihp h.1, ihf h.2]
  case resLoan =>
    intro α p c β f ihp ihc ihf h
    simp only [Ty.symbolicIds, Finset.mem_union, or_imp, forall_and] at h
    simp only [Ty.substSymbolicIds, ihp h.1.1, ihc h.1.2, ihf h.2]
  case adt =>
    intro T αs vs ih h
    simp only [Ty.symbolicIds] at h
    simp only [Ty.substSymbolicIds, ih h]
  case cons =>
    intro T n ts vs iht ihv h
    simp only [Ty.symbolicIds] at h
    simp only [Ty.substSymbolicIds, ihv h]
  case fnPtr =>
    intro n C τs τ ihs ih h
    simp only [Ty.symbolicIds, Finset.mem_union, or_imp, forall_and] at h
    simp only [Ty.substSymbolicIds, ihs h.1, ih h.2]
  case ifThenElse =>
    intro s τ₀ τ₁ ih₀ ih₁ h
    have hs := h s (by simp [Ty.symbolicIds])
    have h₀ := ih₀ (fun u hu => h u (by simp [Ty.symbolicIds, hu]))
    have h₁ := ih₁ (fun u hu => h u (by simp [Ty.symbolicIds, hu]))
    simp only [Ty.substSymbolicIds, hs, h₀, h₁]
  case variants =>
    intro T τs V _ ihV h
    rw [Ty.substSymbolicIds_variants, Ty.substSymbolicIds_variants,
      Variants.map_optMap_congr fun υs hυs => ihV υs hυs fun u hu => h u
        (Ty.mem_symbolicIds_variants.mpr ⟨υs, hυs, by
          simpa using (mem_foldl_union Ty.symbolicIds υs ∅ u).mp hu⟩)]
  case nil => intros; rfl
  case cons =>
    intro v vs ih iht h
    simp only [foldl_union_cons, Finset.mem_union, or_imp, forall_and] at h
    simp only [List.map_cons, ih h.1, iht h.2]
  case nil => exact Variants.forall_nil
  case cons =>
    intro υs? V h₀ h
    exact Variants.forall_cons h₀ h
  case none => exact OptTys.forall_none
  case some =>
    intro υs h
    exact OptTys.forall_some h

theorem Ty.symbolicIds_substSymbolicIds (σ : SymbolicId → SymbolicId) (v : Ty) :
    (v.substSymbolicIds σ).symbolicIds = v.symbolicIds.image σ := by
  apply Ty.rec
    (motive_1 := fun v => (v.substSymbolicIds σ).symbolicIds = v.symbolicIds.image σ)
    (motive_2 := fun (vs : List Ty) =>
      (vs.map (Ty.substSymbolicIds σ)).foldl (fun acc v => acc ∪ v.symbolicIds) ∅ =
        (vs.foldl (fun acc (v : Ty) => acc ∪ v.symbolicIds) ∅).image σ)
    (motive_3 := fun V => ∀ υs, some υs ∈ V →
      (υs.map (Ty.substSymbolicIds σ)).foldl (fun acc v => acc ∪ v.symbolicIds) ∅ =
        (υs.foldl (fun acc (v : Ty) => acc ∪ v.symbolicIds) ∅).image σ)
    (motive_4 := fun υs? => ∀ υs, υs? = some υs →
      (υs.map (Ty.substSymbolicIds σ)).foldl (fun acc v => acc ∪ v.symbolicIds) ∅ =
        (υs.foldl (fun acc (v : Ty) => acc ∪ v.symbolicIds) ∅).image σ)
    (t := v)
  case lit | var | bot => intros; simp only [Ty.substSymbolicIds, Ty.symbolicIds, Finset.image_empty]
  case symbolic => intros; simp only [Ty.substSymbolicIds, Ty.symbolicIds, Finset.image_singleton]
  case tuple =>
    intro vs ih
    simp only [Ty.substSymbolicIds, Ty.symbolicIds, ih]
  case mutBorrow =>
    intro α p c ihp ihc
    simp only [Ty.substSymbolicIds, Ty.symbolicIds, ihp, ihc, Finset.image_union]
  case shrBorrow | mutLoan | shrLoan | box =>
    intros
    rename_i ih
    simpa only [Ty.substSymbolicIds, Ty.symbolicIds] using ih
  case resBorrow =>
    intro α p β f ihp ihf
    simp only [Ty.substSymbolicIds, Ty.symbolicIds, ihp, ihf, Finset.image_union]
  case resLoan =>
    intro α p c β f ihp ihc ihf
    simp only [Ty.substSymbolicIds, Ty.symbolicIds, ihp, ihc, ihf, Finset.image_union]
  case adt =>
    intro T αs vs ih
    simp only [Ty.substSymbolicIds, Ty.symbolicIds, ih]
  case cons =>
    intro T n ts vs iht ihv
    simp only [Ty.substSymbolicIds, Ty.symbolicIds, ihv]
  case fnPtr =>
    intro n C τs τ ihs ih
    simp only [Ty.substSymbolicIds, Ty.symbolicIds, ihs, ih, Finset.image_union]
  case ifThenElse =>
    intro s τ₀ τ₁ ih₀ ih₁
    simp only [Ty.substSymbolicIds, Ty.symbolicIds, ih₀, ih₁, Finset.image_union, Finset.image_singleton]
  case variants =>
    intro T τs V _ ihV
    ext u
    rw [Ty.substSymbolicIds_variants, Ty.mem_symbolicIds_variants, Finset.mem_image]
    constructor
    · rintro ⟨υs', hυs', υ', hυ', hu⟩
      obtain ⟨υs, hυs, rfl⟩ := Variants.some_mem_map_optMap.mp hυs'
      have hu' : u ∈ (υs.map (Ty.substSymbolicIds σ)).foldl
          (fun acc v => acc ∪ v.symbolicIds) ∅ :=
        (mem_foldl_union Ty.symbolicIds _ ∅ u).mpr (Or.inr ⟨υ', hυ', hu⟩)
      rw [ihV υs hυs, Finset.mem_image] at hu'
      obtain ⟨s, hs, rfl⟩ := hu'
      obtain ⟨υ, hυ, hs⟩ := by simpa using (mem_foldl_union Ty.symbolicIds υs ∅ s).mp hs
      exact ⟨s, Ty.mem_symbolicIds_variants.mpr ⟨υs, hυs, υ, hυ, hs⟩, rfl⟩
    · rintro ⟨s, hs, rfl⟩
      obtain ⟨υs, hυs, υ, hυ, hs⟩ := Ty.mem_symbolicIds_variants.mp hs
      have hu : σ s ∈ (υs.map (Ty.substSymbolicIds σ)).foldl
          (fun acc v => acc ∪ v.symbolicIds) ∅ := by
        rw [ihV υs hυs, Finset.mem_image]
        exact ⟨s, (mem_foldl_union Ty.symbolicIds υs ∅ s).mpr (Or.inr ⟨υ, hυ, hs⟩), rfl⟩
      obtain ⟨υ', hυ', hu⟩ := by simpa using (mem_foldl_union Ty.symbolicIds _ ∅ (σ s)).mp hu
      exact ⟨υs.map (Ty.substSymbolicIds σ),
        Variants.some_mem_map_optMap.mpr ⟨υs, hυs, rfl⟩, _, List.mem_map_of_mem hυ', hu⟩
  case nil => simp only [List.map_nil, List.foldl_nil, Finset.image_empty]
  case cons =>
    intro v vs ih iht
    simp only [List.map_cons, foldl_union_cons, ih, iht, Finset.image_union]
  case nil => exact Variants.forall_nil
  case cons =>
    intro υs? V h₀ h
    exact Variants.forall_cons h₀ h
  case none => exact OptTys.forall_none
  case some =>
    intro υs h
    exact OptTys.forall_some h

@[simp] theorem Env.substSymbolicIds_id (Ω : Env) : Ω.substSymbolicIds id = Ω := by
  cases Ω
  simp [Env.substSymbolicIds]

theorem Env.substSymbolicIds_comp (σ ρ : SymbolicId → SymbolicId) (Ω : Env) :
    (Ω.substSymbolicIds σ).substSymbolicIds ρ = Ω.substSymbolicIds (ρ ∘ σ) := by
  cases Ω
  simp [Env.substSymbolicIds, Ty.substSymbolicIds_comp, List.map_map, Function.comp_def]

theorem Env.substSymbolicIds_congr (Ω : Env) {σ ρ : SymbolicId → SymbolicId}
    (h : ∀ s ∈ Ω.symbolicIds, σ s = ρ s) :
    Ω.substSymbolicIds σ = Ω.substSymbolicIds ρ := by
  cases Ω with
  | mk bs =>
      apply congrArg Env.mk
      apply List.map_congr_left
      intro p hp
      apply congrArg (Prod.mk p.1)
      apply Ty.substSymbolicIds_congr
      intro s hs
      exact h s ((mem_foldl_union (fun p : String × Ty => p.2.symbolicIds) bs ∅ s).mpr
        (Or.inr ⟨p, hp, hs⟩))

theorem Env.symbolicIds_substSymbolicIds (σ : SymbolicId → SymbolicId) (Ω : Env) :
    (Ω.substSymbolicIds σ).symbolicIds = Ω.symbolicIds.image σ := by
  cases Ω with
  | mk bs =>
      induction bs with
      | nil => simp [Env.substSymbolicIds, Env.symbolicIds]
      | cons p bs ih =>
          simp only [Env.substSymbolicIds, Env.symbolicIds] at ih
          simp only [Env.substSymbolicIds, Env.symbolicIds, List.map_cons, foldl_union_cons,
            Ty.symbolicIds_substSymbolicIds, Finset.image_union, ih]

private theorem values_closedIn_mem {A : List Nat} :
    ∀ {τs : List Ty} {τ : Ty}, Tys.ClosedIn A τs → τ ∈ τs → τ.ClosedIn A
  | [], _, _, h => absurd h List.not_mem_nil
  | _ :: _, _, hc, h => by
      rcases List.mem_cons.mp h with rfl | h
      · exact hc.1
      · exact values_closedIn_mem hc.2 h

/-- Projecting into a closed BC type yields a closed BC type. -/
theorem Ty.PlaceProj.closed {Γ : LftCtx} {τ τ' : Ty} {P : Projs} {k : Capa} {Pi : PathElems}
    (hacc : Ty.PlaceProj Γ τ P k τ' Pi) (hcl : τ.Closed) : τ'.Closed := by
  induction hacc with
  | enterResLoan hv _ _ _ _ ih => subst hv; exact ih hcl.2.2.1
  | base _ _ => exact hcl
  | derefBox hv _ _ _ ih => subst hv; exact ih hcl
  | derefMutBorrow hv _ _ _ _ ih => subst hv; exact ih hcl.2.2
  | derefShrBorrow hv _ _ _ _ ih => subst hv; exact ih hcl.2
  | enterMutLoan hv _ _ _ ih => subst hv; exact ih hcl.2
  | enterShrLoan hv _ _ _ ih => subst hv; exact ih hcl.2
  | fieldTuple hv _ _ hi _ ih =>
      subst hv
      exact ih (values_closedIn_mem hcl (List.getElem_mem hi))
  | fieldCons hv _ _ hf _ ih =>
      subst hv
      exact ih (values_closedIn_mem hcl.2 (List.getElem_mem hf))

/-- A fresh internal name can realize any BC name fresh for the visible image.
    Hidden images may collide with the requested name; only visible images
    are fixed by the target-side swap. -/
theorem SymbolicId.fresh_namespace {σ : SymbolicId → SymbolicId}
    (hinj : Function.Injective σ) {U V : Finset SymbolicId} (hVU : V ⊆ U)
    {s : SymbolicId} (hs : s ∉ V.image σ) :
    ∃ t σ', t ∉ U ∧ Function.Injective σ' ∧ σ' t = s ∧
      ∀ u ∈ V, σ' u = σ u := by
  let t : SymbolicId := ⟨U.sup SymbolicId.id + 1⟩
  have ht : t ∉ U := by
    intro hm
    have hb := Finset.le_sup (f := SymbolicId.id) hm
    change U.sup SymbolicId.id + 1 ≤ U.sup SymbolicId.id at hb
    omega
  let σ' : SymbolicId → SymbolicId := Equiv.swap s (σ t) ∘ σ
  refine ⟨t, σ', ht, (Equiv.swap s (σ t)).injective.comp hinj, ?_, ?_⟩
  · exact Equiv.swap_apply_right s (σ t)
  · intro u hu
    have h₀ : σ u ≠ s := by
      intro he
      exact hs (Finset.mem_image.mpr ⟨u, hu, he⟩)
    have h₁ : σ u ≠ σ t := by
      intro he
      exact ht (hinj he ▸ hVU hu)
    exact Equiv.swap_apply_of_ne_of_ne h₀ h₁

theorem Ty.Read.substSymbolicIds {v w : Ty} {P : PathElems}
    (h : Ty.Read v P w) (σ : SymbolicId → SymbolicId) :
    Ty.Read (v.substSymbolicIds σ) P (w.substSymbolicIds σ) := by
  induction h with
  | empty hp => exact .empty hp
  | derefBox hv hp hi ih => subst hv; simp only [Ty.substSymbolicIds]; exact .derefBox rfl hp ih
  | mutBorrow hv hp hi ih => subst hv; simp only [Ty.substSymbolicIds]; exact .mutBorrow rfl hp ih
  | shrBorrow hv hp hi ih => subst hv; simp only [Ty.substSymbolicIds]; exact .shrBorrow rfl hp ih
  | mutLoan hv hp hi ih => subst hv; simp only [Ty.substSymbolicIds]; exact .mutLoan rfl hp ih
  | shrLoan hv hp hi ih => subst hv; simp only [Ty.substSymbolicIds]; exact .shrLoan rfl hp ih
  | resLoan hv hp hi ih => subst hv; simp only [Ty.substSymbolicIds]; exact .resLoan rfl hp ih
  | fieldTuple hv hp hf hi ih =>
      subst hv
      simp only [Ty.substSymbolicIds]
      exact .fieldTuple rfl hp (by simpa using hf) (by simpa using ih)
  | fieldCons hv hp hf hi ih =>
      subst hv
      simp only [Ty.substSymbolicIds]
      exact .fieldCons rfl hp (by simpa using hf) (by simpa using ih)

theorem Ty.Write.substSymbolicIds {v new out : Ty} {P : PathElems}
    (h : Ty.Write v P new out) (σ : SymbolicId → SymbolicId) :
    Ty.Write (v.substSymbolicIds σ) P (new.substSymbolicIds σ) (out.substSymbolicIds σ) := by
  induction h with
  | empty hp => exact .empty hp
  | derefBox hv hp ho hi ih =>
      subst hv; subst ho
      simp only [Ty.substSymbolicIds]
      exact .derefBox rfl hp rfl ih
  | mutBorrow hv hp ho hi ih =>
      subst hv; subst ho
      simp only [Ty.substSymbolicIds]
      exact .mutBorrow rfl hp rfl ih
  | shrBorrow hv hp ho hi ih =>
      subst hv; subst ho
      simp only [Ty.substSymbolicIds]
      exact .shrBorrow rfl hp rfl ih
  | mutLoan hv hp ho hi ih =>
      subst hv; subst ho
      simp only [Ty.substSymbolicIds]
      exact .mutLoan rfl hp rfl ih
  | shrLoan hv hp ho hi ih =>
      subst hv; subst ho
      simp only [Ty.substSymbolicIds]
      exact .shrLoan rfl hp rfl ih
  | resLoan hv hp ho hi ih =>
      subst hv; subst ho
      simp only [Ty.substSymbolicIds]
      exact .resLoan rfl hp rfl ih
  | fieldTuple hv hp ho hf hi ih =>
      subst hv; subst ho
      simp only [Ty.substSymbolicIds, List.map_set]
      exact .fieldTuple rfl hp rfl (by simpa using hf) (by simpa using ih)
  | fieldCons hv hp ho hf hi ih =>
      subst hv; subst ho
      simp only [Ty.substSymbolicIds, List.map_set]
      exact .fieldCons rfl hp rfl (by simpa using hf) (by simpa using ih)

@[simp] theorem Env.lookup_substSymbolicIds (Ω : Env) (σ : SymbolicId → SymbolicId) (i : Nat) :
    (Ω.substSymbolicIds σ).lookup i = (Ω.lookup i).map (Ty.substSymbolicIds σ) := by
  simp [Env.lookup, Env.substSymbolicIds, List.getElem?_map, Option.map_map, Function.comp_def]

theorem Env.update_substSymbolicIds (Ω : Env) (σ : SymbolicId → SymbolicId) (i : Nat) (v : Ty) :
    (Ω.update i v).substSymbolicIds σ = (Ω.substSymbolicIds σ).update i (v.substSymbolicIds σ) := by
  cases h : Ω.bindings[i]? with
  | none => simp [Env.update, Env.substSymbolicIds, List.getElem?_map, h]
  | some p => simp [Env.update, Env.substSymbolicIds, List.getElem?_map, h, List.map_set]

@[simp] theorem Env.findVarPos_substSymbolicIds (Ω : Env) (σ : SymbolicId → SymbolicId) (x : String) :
    (Ω.substSymbolicIds σ).pos x = Ω.pos x := by
  simp [Env.pos, Env.substSymbolicIds, List.findIdx?_map, Function.comp_def]

theorem Env.Read.substSymbolicIds {Ω : Env} {π : Path} {v : Ty}
    (h : Env.Read Ω π v) (σ : SymbolicId → SymbolicId) :
    Env.Read (Ω.substSymbolicIds σ) π (v.substSymbolicIds σ) := by
  cases h with
  | base hπ hl hr =>
      exact .base hπ (by simp only [Env.lookup_substSymbolicIds, hl, Option.map_some])
        (hr.substSymbolicIds σ)

theorem Env.Write.substSymbolicIds {Ω Ω' : Env} {π : Path} {v : Ty}
    (h : Env.Write Ω π v Ω') (σ : SymbolicId → SymbolicId) :
    Env.Write (Ω.substSymbolicIds σ) π (v.substSymbolicIds σ) (Ω'.substSymbolicIds σ) := by
  cases h with
  | base hπ he hl hw =>
      subst Ω'
      exact .base hπ (Env.update_substSymbolicIds _ _ _ _)
        (by simp only [Env.lookup_substSymbolicIds, hl, Option.map_some]) (hw.substSymbolicIds σ)

theorem Ty.PlaceProj.substSymbolicIds {Γ : LftCtx} {v w : Ty} {P : List Proj} {k : Capa}
    {Pi : PathElems} (h : Ty.PlaceProj Γ v P k w Pi) (σ : SymbolicId → SymbolicId) :
    Ty.PlaceProj Γ (v.substSymbolicIds σ) P k (w.substSymbolicIds σ) Pi := by
  induction h with
  | base hp hpi => exact .base hp hpi
  | derefBox hv hp hpi hi ih => subst hv; simp only [Ty.substSymbolicIds]; exact .derefBox rfl hp hpi ih
  | derefMutBorrow hv hp hpi hi hk ih =>
      subst hv
      simp only [Ty.substSymbolicIds]
      exact .derefMutBorrow rfl hp hpi ih hk
  | derefShrBorrow hv hp hpi hi hk ih =>
      subst hv
      simp only [Ty.substSymbolicIds]
      exact .derefShrBorrow rfl hp hpi ih hk
  | enterMutLoan hv hpi hd hi ih =>
      subst hv
      simp only [Ty.substSymbolicIds]
      exact .enterMutLoan rfl hpi hd ih
  | enterShrLoan hv hpi hk hi ih =>
      subst hv
      simp only [Ty.substSymbolicIds]
      exact .enterShrLoan rfl hpi hk ih
  | enterResLoan hv hpi hl hk hi ih =>
      subst hv
      simp only [Ty.substSymbolicIds]
      exact .enterResLoan rfl hpi hl hk ih
  | fieldTuple hv hp hpi hf hi ih =>
      subst hv
      simp only [Ty.substSymbolicIds]
      exact .fieldTuple rfl hp hpi (by simpa using hf) (by simpa using ih)
  | fieldCons hv hp hpi hf hi ih =>
      subst hv
      simp only [Ty.substSymbolicIds]
      exact .fieldCons rfl hp hpi (by simpa using hf) (by simpa using ih)

theorem Env.PlaceProj.substSymbolicIds {Γ : LftCtx} {Ω : Env} {p : Place} {k : Capa}
    {v : Ty} {π : Path} (h : Env.PlaceProj Γ Ω p k v π) (σ : SymbolicId → SymbolicId) :
    Env.PlaceProj Γ (Ω.substSymbolicIds σ) p k (v.substSymbolicIds σ) π := by
  cases h with
  | base hp hπ hf hl ha =>
      exact .base hp hπ (by simpa only [Env.findVarPos_substSymbolicIds] using hf)
        (by simp only [Env.lookup_substSymbolicIds, hl, Option.map_some]) (ha.substSymbolicIds σ)

theorem Copyable.substSymbolicIds {D : DeclCtx} {Δ : TyVarCtx} {v : Ty}
    (h : Copyable D Δ v) (σ : SymbolicId → SymbolicId) : Copyable D Δ (v.substSymbolicIds σ) := by
  induction h with
  | lit hv => subst hv; simp only [Ty.substSymbolicIds]; exact .lit rfl
  | var hv hc => subst hv; simp only [Ty.substSymbolicIds]; exact .var rfl hc
  | shrBorrow hv => subst hv; simp only [Ty.substSymbolicIds]; exact .shrBorrow rfl
  | tuple hv hs ih =>
      subst hv
      simp only [Ty.substSymbolicIds]
      refine .tuple rfl ?_
      intro i hi
      simpa only [List.getElem_map] using ih i (by simpa only [List.length_map] using hi)
  | shrLoan hv hi ih => subst hv; simp only [Ty.substSymbolicIds]; exact .shrLoan rfl ih
  | symbolic hv => subst hv; simp only [Ty.substSymbolicIds]; exact .symbolic rfl
  | ifThenElse hv h₀ h₁ ih₀ ih₁ =>
      subst hv
      simp only [Ty.substSymbolicIds]
      exact .ifThenElse rfl ih₀ ih₁
  | fnPtr hv => subst hv; simp only [Ty.substSymbolicIds]; exact .fnPtr rfl
  | adt hv hT hC hτs hargs ih =>
      subst hv
      simp only [Ty.substSymbolicIds]
      refine .adt rfl hT hC (by simpa only [List.length_map] using hτs) ?_
      intro j hj hCj
      simpa only [List.getElem_map] using ih j (by simpa only [List.length_map] using hj) hCj
  | cons hv hυs ih =>
      subst hv
      simp only [Ty.substSymbolicIds]
      refine .cons rfl ?_
      intro k hk
      simpa only [List.getElem_map] using ih k (by simpa only [List.length_map] using hk)
  | variants hv hυs ih =>
      subst hv
      rw [Ty.substSymbolicIds_variants]
      refine .variants rfl fun n υs h k hk => ?_
      obtain ⟨υs₀, h₀, rfl⟩ := Variants.lookup_map_optMap_eq_some.mp h
      simpa only [List.getElem_map] using ih n υs₀ h₀ k (by simpa only [List.length_map] using hk)

theorem Copy.substSymbolicIds {D : DeclCtx} {Δ : TyVarCtx} {v w : Ty}
    (h : Copy D Δ v w) (σ : SymbolicId → SymbolicId) :
    Copy D Δ (v.substSymbolicIds σ) (w.substSymbolicIds σ) := by
  induction h with
  | lit hv hw => subst hv; subst hw; simp only [Ty.substSymbolicIds]; exact .lit rfl rfl
  | var hv hw hc => subst hv; subst hw; simp only [Ty.substSymbolicIds]; exact .var rfl rfl hc
  | shrBorrow hv hw => subst hv; subst hw; simp only [Ty.substSymbolicIds]; exact .shrBorrow rfl rfl
  | tuple hv hw hlen hs ih =>
      subst hv; subst hw
      simp only [Ty.substSymbolicIds]
      refine .tuple rfl rfl
        (by simpa only [List.length_map] using hlen) ?_
      intro i hi
      simpa only [List.getElem_map] using ih i (by simpa only [List.length_map] using hi)
  | shrLoan hv hi ih => subst hv; simp only [Ty.substSymbolicIds]; exact .shrLoan rfl ih
  | symbolic hv hw =>
      subst hv; subst hw
      simp only [Ty.substSymbolicIds]
      exact .symbolic rfl rfl
  | ifThenElse hv hw h₀ h₁ ih₀ ih₁ =>
      subst hv; subst hw
      simp only [Ty.substSymbolicIds]
      exact .ifThenElse rfl rfl ih₀ ih₁
  | fnPtr hv hw =>
      subst hv; subst hw
      simp only [Ty.substSymbolicIds]
      exact .fnPtr rfl rfl
  | adt hv hw hT hC hτs hargs =>
      subst hv; subst hw
      simp only [Ty.substSymbolicIds]
      refine .adt rfl rfl hT hC (by simpa only [List.length_map] using hτs) ?_
      intro j hj hCj
      simpa only [List.getElem_map] using
        (hargs j (by simpa only [List.length_map] using hj) hCj).substSymbolicIds σ
  | cons hv hw hlen hυs ih =>
      subst hv; subst hw
      simp only [Ty.substSymbolicIds]
      refine .cons rfl rfl (by simpa only [List.length_map] using hlen) ?_
      intro k hk
      simpa only [List.getElem_map] using ih k (by simpa only [List.length_map] using hk)
  | variants hv hw hlen hnone hlenυ hυs ih =>
      subst hv; subst hw
      rw [Ty.substSymbolicIds_variants, Ty.substSymbolicIds_variants]
      refine .variants rfl rfl (by simpa only [List.length_map] using hlen)
        (fun n => by
          rw [Variants.lookup_map_optMap_eq_none, Variants.lookup_map_optMap_eq_none]
          exact hnone n) ?_ ?_
      · rintro n υs υs' ⟨h, h'⟩
        obtain ⟨υs₀, h₀, rfl⟩ := Variants.lookup_map_optMap_eq_some.mp h
        obtain ⟨υs₀', h₀', rfl⟩ := Variants.lookup_map_optMap_eq_some.mp h'
        simpa only [List.length_map] using hlenυ n υs₀ υs₀' ⟨h₀, h₀'⟩
      · rintro n υs υs' ⟨h, h'⟩ k hk hk'
        obtain ⟨υs₀, h₀, rfl⟩ := Variants.lookup_map_optMap_eq_some.mp h
        obtain ⟨υs₀', h₀', rfl⟩ := Variants.lookup_map_optMap_eq_some.mp h'
        simpa only [List.getElem_map] using ih n υs₀ υs₀' ⟨h₀, h₀'⟩ k
          (by simpa only [List.length_map] using hk) (by simpa only [List.length_map] using hk')

theorem Ty.substSymbolicIds_expand (σ : SymbolicId → SymbolicId)
    (hinj : Function.Injective σ) (s : SymbolicId) (b : Bool) (v : Ty) :
    (v.expandFn s b).substSymbolicIds σ = (v.substSymbolicIds σ).expandFn (σ s) b := by
  apply Ty.rec
    (motive_1 := fun v =>
      (v.expandFn s b).substSymbolicIds σ = (v.substSymbolicIds σ).expandFn (σ s) b)
    (motive_2 := fun vs =>
      (vs.map (Ty.expandFn s b)).map (Ty.substSymbolicIds σ) =
        (vs.map (Ty.substSymbolicIds σ)).map (Ty.expandFn (σ s) b))
    (motive_3 := fun V => ∀ υs, some υs ∈ V →
      (υs.map (Ty.expandFn s b)).map (Ty.substSymbolicIds σ) =
        (υs.map (Ty.substSymbolicIds σ)).map (Ty.expandFn (σ s) b))
    (motive_4 := fun υs? => ∀ υs, υs? = some υs →
      (υs.map (Ty.expandFn s b)).map (Ty.substSymbolicIds σ) =
        (υs.map (Ty.substSymbolicIds σ)).map (Ty.expandFn (σ s) b))
    (t := v)
  case lit | var | bot | symbolic => intros; simp only [Ty.expandFn, Ty.substSymbolicIds]
  case tuple =>
    intro vs ih
    simp only [Ty.expandFn, Ty.substSymbolicIds, ih]
  case mutBorrow =>
    intro α p c ihp ihc
    simp only [Ty.expandFn, Ty.substSymbolicIds, ihp, ihc]
  case shrBorrow | mutLoan | shrLoan | box =>
    intros
    rename_i ih
    simp only [Ty.expandFn, Ty.substSymbolicIds, ih]
  case resBorrow =>
    intro α p β f ihp ihf
    simp only [Ty.expandFn, Ty.substSymbolicIds, ihp, ihf]
  case resLoan =>
    intro α p c β f ihp ihc ihf
    simp only [Ty.expandFn, Ty.substSymbolicIds, ihp, ihc, ihf]
  case adt =>
    intro T αs vs ih
    simp only [Ty.expandFn, Ty.substSymbolicIds, ih]
  case cons =>
    intro T n ts vs iht ihv
    simp only [Ty.expandFn, Ty.substSymbolicIds, ihv]
  case fnPtr =>
    intro n C τs τ ihs ih
    simp only [Ty.expandFn, Ty.substSymbolicIds, ihs, ih]
  case ifThenElse =>
    intro s' τ₀ τ₁ ih₀ ih₁
    by_cases he : s = s'
    · subst s'
      cases b with
      | false => simpa only [Ty.expandFn, Ty.substSymbolicIds, ↓reduceIte, Bool.false_eq_true] using ih₁
      | true => simpa only [Ty.expandFn, Ty.substSymbolicIds, ↓reduceIte] using ih₀
    · have hne : σ s ≠ σ s' := fun h => he (hinj h)
      simp only [Ty.expandFn, he, hne, ↓reduceIte, Ty.substSymbolicIds, ih₀, ih₁]
  case variants =>
    intro T τs V _ ihV
    rw [Ty.expandFn_variants, Ty.substSymbolicIds_variants, Ty.substSymbolicIds_variants,
      Ty.expandFn_variants, Variants.map_optMap_map, Variants.map_optMap_map]
    congr 1
    apply Variants.map_optMap_congr
    intro υs hυs
    rw [← List.map_map, ← List.map_map]
    exact ihV υs hυs
  case nil => rfl
  case cons =>
    intro v vs ih iht
    simp only [List.map_cons, ih, iht]
  case nil => exact Variants.forall_nil
  case cons =>
    intro υs? V h₀ h
    exact Variants.forall_cons h₀ h
  case none => exact OptTys.forall_none
  case some =>
    intro υs h
    exact OptTys.forall_some h

theorem Env.substSymbolicIds_expand (σ : SymbolicId → SymbolicId)
    (hinj : Function.Injective σ) (s : SymbolicId) (b : Bool) (Ω : Env) :
    (Ω.expandFn s b).substSymbolicIds σ = (Ω.substSymbolicIds σ).expandFn (σ s) b := by
  cases Ω
  simp [Env.expandFn, Env.substSymbolicIds, List.map_map, Function.comp_def,
    Ty.substSymbolicIds_expand σ hinj]

/-- Realize every requested external name. Names already visible retain their
    existing preimage; every other requested name gets a distinct fresh
    internal preimage outside U. -/
theorem SymbolicId.finite_namespace {σ : SymbolicId → SymbolicId}
    (hinj : Function.Injective σ) {U V : Finset SymbolicId} (hVU : V ⊆ U)
    (T : Finset SymbolicId) :
    ∃ (σ' ι : SymbolicId → SymbolicId), Function.Injective σ' ∧
      (∀ u ∈ V, σ' u = σ u) ∧
      (∀ s ∈ T, σ' (ι s) = s) ∧
      (∀ s ∈ T, s ∉ V.image σ → ι s ∉ U) := by
  classical
  induction T using Finset.induction_on with
  | empty => exact ⟨σ, (fun s => s), hinj, fun _ _ => rfl, by simp, by simp⟩
  | @insert s T hs ih =>
      obtain ⟨ρ, ι, hρ, hfix, hpre, hfresh⟩ := ih
      by_cases hvis : s ∈ V.image σ
      · obtain ⟨u, hu, he⟩ := Finset.mem_image.mp hvis
        let ι' : SymbolicId → SymbolicId := Function.update ι s u
        refine ⟨ρ, ι', hρ, hfix, ?_, ?_⟩
        · intro x hx
          rcases Finset.mem_insert.mp hx with rfl | hx
          · simpa [ι'] using (hfix u hu).trans he
          · have hxs : x ≠ s := fun h => hs (h ▸ hx)
            simpa [ι', hxs] using hpre x hx
        · intro x hx hnv
          rcases Finset.mem_insert.mp hx with rfl | hx
          · exact (hnv (Finset.mem_image.mpr ⟨u, hu, he⟩)).elim
          · have hxs : x ≠ s := fun h => hs (h ▸ hx)
            simpa [ι', hxs] using hfresh x hx hnv
      · have hprotected : V ∪ T.image ι ⊆ U ∪ T.image ι :=
          Finset.union_subset_union hVU (Finset.Subset.refl _)
        have hsρ : s ∉ (V ∪ T.image ι).image ρ := by
          intro hm
          obtain ⟨u, hu, he⟩ := Finset.mem_image.mp hm
          rcases Finset.mem_union.mp hu with hu | hu
          · exact hvis (Finset.mem_image.mpr ⟨u, hu, (hfix u hu).symm.trans he⟩)
          · obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hu
            exact hs ((hpre x hx).symm.trans he ▸ hx)
        obtain ⟨t, ρ', ht, hi, he, hkeep⟩ :=
          SymbolicId.fresh_namespace hρ hprotected hsρ
        let ι' : SymbolicId → SymbolicId := Function.update ι s t
        refine ⟨ρ', ι', hi, ?_, ?_, ?_⟩
        · intro u hu
          exact (hkeep u (Finset.mem_union_left _ hu)).trans (hfix u hu)
        · intro x hx
          rcases Finset.mem_insert.mp hx with rfl | hx
          · simpa [ι'] using he
          · have hxs : x ≠ s := fun h => hs (h ▸ hx)
            have hkept := hkeep (ι x) (Finset.mem_union_right _ (Finset.mem_image.mpr ⟨x, hx, rfl⟩))
            simpa [ι', hxs] using hkept.trans (hpre x hx)
        · intro x hx hnv
          rcases Finset.mem_insert.mp hx with rfl | hx
          · simpa [ι'] using fun hu => ht (Finset.mem_union_left _ hu)
          · have hxs : x ≠ s := fun h => hs (h ▸ hx)
            simpa [ι', hxs] using hfresh x hx hnv

end BC
end BorrowCheck

end
