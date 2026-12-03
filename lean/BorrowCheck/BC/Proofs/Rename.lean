/-
  BorrowCheck.BC.Proofs.Rename — renaming lifetimes along a permutation.

  The rules which go under a function-pointer binder open it with lifetimes
  `β⃗` that are fresh for the lifetimes of the context and of the compared types
  (`Fresh`). A derivation obtained for one choice of fresh lifetimes is
  transported to any other choice by renaming the lifetimes along a
  permutation exchanging the two choices (`Lifetime.swapList`), which fixes the
  lifetimes of the context and of the types. This file provides the renaming
  operations on contexts and types (`LftCtx.substLifetimes`,
  `Ty.substLifetimes`), and their commutation with opening, closing, and
  extending a context. Proof-only.
-/
module

public import BorrowCheck.BC.Reorganization
public import BorrowCheck.BC.Proofs.HR.Ctx
public import BorrowCheck.BC.Proofs.Binders
public import BorrowCheck.BC.Proofs.SubstDeclSyntax
public import BorrowCheck.BC.Proofs.SubtypingBase
public import Mathlib.Logic.Equiv.Basic

@[expose] public section

namespace BorrowCheck.BC

/-! ### Swapping two lists of lifetimes -/

/-- The permutation exchanging `βs[i]` and `βs'[i]`, for every `i`. Proof-only. -/
def Lifetime.swapList : List Lifetime → List Lifetime → Equiv.Perm Lifetime
  | β :: βs, β' :: βs' => (Lifetime.swapList βs βs').trans (Equiv.swap β β')
  | _, _ => Equiv.refl _

/-- `Lifetime.swapList` fixes the lifetimes of neither list. -/
theorem Lifetime.swapList_fix :
    ∀ {βs βs' : List Lifetime} {x : Lifetime}, x ∉ βs → x ∉ βs' →
      Lifetime.swapList βs βs' x = x
  | [], _, _, _, _ => rfl
  | _ :: _, [], _, _, _ => rfl
  | β :: βs, β' :: βs', x, hx, hx' => by
      simp only [List.mem_cons, not_or] at hx hx'
      simp only [Lifetime.swapList, Equiv.trans_apply]
      rw [Lifetime.swapList_fix hx.2 hx'.2]
      exact Equiv.swap_apply_of_ne_of_ne hx.1 hx'.1

/-- `Lifetime.swapList` sends `βs[i]` to `βs'[i]`, for disjoint lists without
    duplicates of the same length. -/
theorem Lifetime.swapList_getElem :
    ∀ {βs βs' : List Lifetime}, βs.Nodup → βs'.Nodup → (∀ β ∈ βs, β ∉ βs') →
      (hlen : βs.length = βs'.length) → ∀ (i : Nat) (hi : i < βs.length),
      Lifetime.swapList βs βs' βs[i] = βs'[i]'(hlen ▸ hi)
  | [], _, _, _, _, _, i, hi => by simp at hi
  | _ :: _, [], _, _, _, hlen, _, _ => by simp at hlen
  | β :: βs, β' :: βs', hnd, hnd', hdisj, hlen, i, hi => by
      simp only [List.nodup_cons] at hnd hnd'
      have hdisj' : ∀ γ ∈ βs, γ ∉ βs' := fun γ hγ hγ' =>
        hdisj γ (List.mem_cons_of_mem _ hγ) (List.mem_cons_of_mem _ hγ')
      simp only [Lifetime.swapList, Equiv.trans_apply]
      cases i with
      | zero =>
          simp only [List.getElem_cons_zero]
          rw [Lifetime.swapList_fix hnd.1
            (fun h => hdisj β (List.mem_cons_self ..) (List.mem_cons_of_mem _ h))]
          exact Equiv.swap_apply_left β β'
      | succ i =>
          simp only [List.getElem_cons_succ]
          have hi' : i < βs.length := by simp at hi; omega
          rw [Lifetime.swapList_getElem hnd.2 hnd'.2 hdisj' (by simpa using hlen) i hi']
          have h₁ : βs'[i]'(by simp at hlen; omega) ≠ β := fun h =>
            hdisj β (List.mem_cons_self ..)
              (List.mem_cons_of_mem _ (h ▸ List.getElem_mem _))
          have h₂ : βs'[i]'(by simp at hlen; omega) ≠ β' := fun h =>
            hnd'.1 (h ▸ List.getElem_mem _)
          exact Equiv.swap_apply_of_ne_of_ne h₁ h₂

/-- `Lifetime.swapList` maps `βs` to `βs'`. -/
theorem Lifetime.swapList_map {βs βs' : List Lifetime} (hnd : βs.Nodup) (hnd' : βs'.Nodup)
    (hdisj : ∀ β ∈ βs, β ∉ βs') (hlen : βs.length = βs'.length) :
    βs.map (Lifetime.swapList βs βs') = βs' := by
  apply List.ext_getElem (by simpa using hlen)
  intro i hi hi'
  simp only [List.getElem_map]
  exact Lifetime.swapList_getElem hnd hnd' hdisj hlen i (by simpa using hi)

/-! ### Renaming the lifetimes of a type -/

theorem LftVar.rename_id (α : LftVar) : LftVar.rename id α = α := by
  rcases α with α | b
  · rfl
  · rfl

theorem LftVar.rename_id_fun : LftVar.rename id = id := funext LftVar.rename_id

theorem LftVar.rename_comp (f g : Lifetime → Lifetime) (α : LftVar) :
    LftVar.rename f (LftVar.rename g α) = LftVar.rename (f ∘ g) α := by
  rcases α with α | b
  · rfl
  · rfl

@[simp] theorem LftVar.map_rename_ofOpt (f : Lifetime → Lifetime) (a : Option Lifetime) :
    (LftVar.ofOpt a).map (LftVar.rename f) = LftVar.ofOpt (a.map f) := by
  cases a with
  | none => rfl
  | some α => rfl

@[simp] theorem LftVar.map_rename_monadLift (f : Lifetime → Lifetime) (a : Option Lifetime) :
    (a >>= fun α => pure (LftVar.free α)).map (LftVar.rename f) = LftVar.ofOpt (a.map f) := by
  cases a with
  | none => rfl
  | some α => rfl

/-- `LftVar.map_rename_monadLift` keeping the coercion in the do-form produced by
    the elaboration of the rules, so that `exact Rule rfl …` applies after
    rewriting. -/
theorem LftVar.map_rename_bind (f : Lifetime → Lifetime) (a : Option Lifetime) :
    (a >>= fun α => pure (LftVar.free α)).map (LftVar.rename f) =
      (a.map f >>= fun α => pure (LftVar.free α)) := by
  cases a with
  | none => rfl
  | some α => rfl

@[simp] theorem LftVar.map_map_ofOpt_rename (f : Lifetime → Lifetime)
    (αs : List (Option Lifetime)) :
    (αs.map LftVar.ofOpt).map (fun α => α.map (LftVar.rename f)) =
      (αs.map (Option.map f)).map LftVar.ofOpt := by
  simp only [List.map_map]
  apply List.map_congr_left
  intro a _
  exact LftVar.map_rename_ofOpt f a

/-- Renaming the free lifetimes of a value composes. -/
theorem Ty.substLifetimes_comp (f g : Lifetime → Lifetime) (τ : Ty) :
    (τ.substLifetimes g).substLifetimes f = τ.substLifetimes (f ∘ g) := by
  induction τ using Ty.induct_open with
  | lit => simp only [Ty.substLifetimes]
  | var => simp only [Ty.substLifetimes]
  | symbolic => simp only [Ty.substLifetimes]
  | tuple τs ih =>
      simp only [Ty.substLifetimes, List.map_map, Ty.tuple.injEq]
      exact List.map_congr_left fun τ hτ => ih τ hτ
  | mutBorrow α p c ihp ihc =>
      simp only [Ty.substLifetimes, ihp, ihc, Option.map_map, Function.comp_def,
        LftVar.rename_comp]
  | shrBorrow α τ ih =>
      simp only [Ty.substLifetimes, ih, Option.map_map, Function.comp_def, LftVar.rename_comp]
  | mutLoan α τ ih =>
      simp only [Ty.substLifetimes, ih, Option.map_map, Function.comp_def, LftVar.rename_comp]
  | shrLoan α τ ih =>
      simp only [Ty.substLifetimes, ih, Option.map_map, Function.comp_def, LftVar.rename_comp]
  | resLoan α p c β fr ihp ihc ihf =>
      simp only [Ty.substLifetimes, ihp, ihc, ihf, Option.map_map, Function.comp_def,
        LftVar.rename_comp]
  | resBorrow α p β fr ihp ihf =>
      simp only [Ty.substLifetimes, ihp, ihf, Option.map_map, Function.comp_def,
        LftVar.rename_comp]
  | box τ ih => simp only [Ty.substLifetimes, ih]
  | bot τ ih => simp only [Ty.substLifetimes, ih]
  | adt T αs τs ih =>
      simp only [Ty.substLifetimes, List.map_map, Function.comp_def, Option.map_map,
        LftVar.rename_comp, Ty.adt.injEq, true_and]
      exact List.map_congr_left fun τ hτ => ih τ hτ
  | cons T n τs υs ihτ ihυ =>
      simp only [Ty.substLifetimes, List.map_map, Ty.cons.injEq, true_and]
      exact ⟨List.map_congr_left fun τ hτ => ihτ τ hτ,
        List.map_congr_left fun τ hτ => ihυ τ hτ⟩
  | fnPtr n C τs τ ihs ih _ =>
      simp only [Ty.substLifetimes, List.map_map, Function.comp_def, Option.map_map,
        LftVar.rename_comp, ih, Ty.fnPtr.injEq, true_and, and_true]
      exact List.map_congr_left fun τ hτ => ihs τ hτ
  | ifThenElse s τ₀ τ₁ ih₀ ih₁ => simp only [Ty.substLifetimes, ih₀, ih₁]
  | variants T τs V ihτ ihV =>
      simp only [Ty.substLifetimes_variants]
      rw [Variants.map_optMap_map]
      congr 1
      · simp only [List.map_map]
        exact List.map_congr_left fun τ hτ => ihτ τ hτ
      · exact Variants.map_optMap_congr fun υs hυs => List.map_congr_left (ihV υs hυs)

/-- Renaming by the identity is the identity. -/
theorem Ty.substLifetimes_id (τ : Ty) : τ.substLifetimes id = τ := by
  induction τ using Ty.induct_open with
  | lit => simp only [Ty.substLifetimes]
  | var => simp only [Ty.substLifetimes]
  | symbolic => simp only [Ty.substLifetimes]
  | tuple τs ih =>
      simp only [Ty.substLifetimes, Ty.tuple.injEq]
      exact (List.map_congr_left fun τ hτ => ih τ hτ).trans (List.map_id' τs)
  | mutBorrow α p c ihp ihc =>
      simp only [Ty.substLifetimes, ihp, ihc, LftVar.rename_id_fun, Option.map_id, id_eq]
  | shrBorrow α τ ih => simp only [Ty.substLifetimes, ih, LftVar.rename_id_fun, Option.map_id, id_eq]
  | mutLoan α τ ih => simp only [Ty.substLifetimes, ih, LftVar.rename_id_fun, Option.map_id, id_eq]
  | shrLoan α τ ih => simp only [Ty.substLifetimes, ih, LftVar.rename_id_fun, Option.map_id, id_eq]
  | resLoan α p c β fr ihp ihc ihf =>
      simp only [Ty.substLifetimes, ihp, ihc, ihf, LftVar.rename_id_fun, Option.map_id, id_eq]
  | resBorrow α p β fr ihp ihf =>
      simp only [Ty.substLifetimes, ihp, ihf, LftVar.rename_id_fun, Option.map_id, id_eq]
  | box τ ih => simp only [Ty.substLifetimes, ih]
  | bot τ ih => simp only [Ty.substLifetimes, ih]
  | adt T αs τs ih =>
      simp only [Ty.substLifetimes, LftVar.rename_id_fun, Option.map_id, id_eq, List.map_id',
        Ty.adt.injEq, true_and]
      exact (List.map_congr_left fun τ hτ => ih τ hτ).trans (List.map_id' τs)
  | cons T n τs υs ihτ ihυ =>
      simp only [Ty.substLifetimes, Ty.cons.injEq, true_and]
      exact ⟨(List.map_congr_left fun τ hτ => ihτ τ hτ).trans (List.map_id' τs),
        (List.map_congr_left fun τ hτ => ihυ τ hτ).trans (List.map_id' υs)⟩
  | fnPtr n C τs τ ihs ih _ =>
      simp only [Ty.substLifetimes, LftVar.rename_id_fun, Option.map_id, id_eq, ih, Ty.fnPtr.injEq,
        true_and, and_true]
      exact ⟨(List.map_id' C), (List.map_congr_left fun τ hτ => ihs τ hτ).trans (List.map_id' τs)⟩
  | ifThenElse s τ₀ τ₁ ih₀ ih₁ => simp only [Ty.substLifetimes, ih₀, ih₁]
  | variants T τs V ihτ ihV =>
      simp only [Ty.substLifetimes_variants, Ty.variants.injEq, true_and]
      exact ⟨(List.map_congr_left fun τ hτ => ihτ τ hτ).trans (List.map_id' τs),
        Variants.map_optMap_id fun υs hυs =>
          (List.map_congr_left (ihV υs hυs)).trans (List.map_id' υs)⟩


/-- Renaming the free lifetimes of constraints. Proof-only. -/
def LftVarConstraint.substLifetimes (σ : Lifetime → Lifetime) (C : List LftVarConstraint) :
    List LftVarConstraint :=
  C.map (fun c => ⟨c.shorter.map (LftVar.rename σ), c.longer.map (LftVar.rename σ)⟩)

theorem Ty.substLifetimes_fnPtr (σ : Lifetime → Lifetime) (n : Nat)
    (C : List LftVarConstraint) (τs : List Ty) (τ : Ty) :
    (Ty.fnPtr n C τs τ).substLifetimes σ =
      .fnPtr n (LftVarConstraint.substLifetimes σ C) (τs.map (Ty.substLifetimes σ))
        (τ.substLifetimes σ) := by
  simp only [Ty.substLifetimes, LftVarConstraint.substLifetimes]

theorem LftVarConstraint.mem_substLifetimes {σ : Lifetime → Lifetime}
    {C : List LftVarConstraint} {c : LftVarConstraint} :
    c ∈ LftVarConstraint.substLifetimes σ C ↔
      ∃ c₀ ∈ C, c = ⟨c₀.shorter.map (LftVar.rename σ), c₀.longer.map (LftVar.rename σ)⟩ := by
  simp only [LftVarConstraint.substLifetimes, List.mem_map]
  exact ⟨fun ⟨c₀, h, e⟩ => ⟨c₀, h, e.symm⟩, fun ⟨c₀, h, e⟩ => ⟨c₀, h, e.symm⟩⟩

/-- Renaming the lifetimes of constraints between optional free lifetimes.
    Proof-only. -/
def LftOptConstraint.substLifetimes (σ : Lifetime → Lifetime) (C : List LftOptConstraint) :
    List LftOptConstraint :=
  C.map (fun c => ⟨c.shorter.map σ, c.longer.map σ⟩)

theorem LftOptConstraint.mem_substLifetimes {σ : Lifetime → Lifetime}
    {C : List LftOptConstraint} {c : LftOptConstraint} :
    c ∈ LftOptConstraint.substLifetimes σ C ↔
      ∃ c₀ ∈ C, c = ⟨c₀.shorter.map σ, c₀.longer.map σ⟩ := by
  simp only [LftOptConstraint.substLifetimes, List.mem_map]
  exact ⟨fun ⟨c₀, h, e⟩ => ⟨c₀, h, e.symm⟩, fun ⟨c₀, h, e⟩ => ⟨c₀, h, e.symm⟩⟩

/-- Renaming a lifetime only depends on its free lifetime. -/
theorem LftVar.map_rename_congr {f g : Lifetime → Lifetime} (α : Option LftVar)
    (h : ∀ x ∈ LftVar.freeLifetimes α, f x = g x) :
    α.map (LftVar.rename f) = α.map (LftVar.rename g) := by
  rcases α with _ | ⟨a⟩ | ⟨b⟩
  · rfl
  · simp only [LftVar.freeLifetimes, LftVar.toFree?, Option.toList_some, List.toFinset_cons,
      List.toFinset_nil, insert_empty_eq, Finset.mem_singleton, forall_eq] at h
    simp only [Option.map_some, LftVar.rename, h]
  · rfl

/-- Renaming constraints only depends on their free lifetimes. -/
theorem LftVarConstraint.map_rename_congr {f g : Lifetime → Lifetime}
    (C : List LftVarConstraint) (h : ∀ x ∈ LftVarConstraint.lifetimes C, f x = g x) :
    C.map (fun c => (⟨c.shorter.map (LftVar.rename f), c.longer.map (LftVar.rename f)⟩ :
        LftVarConstraint)) =
      C.map (fun c => ⟨c.shorter.map (LftVar.rename g), c.longer.map (LftVar.rename g)⟩) := by
  refine List.map_congr_left (fun c hc => ?_)
  rw [LftVar.map_rename_congr c.shorter (fun x hx =>
      h x (LftVarConstraint.mem_lifetimes_iff.mpr ⟨c, hc, Or.inl hx⟩)),
    LftVar.map_rename_congr c.longer (fun x hx =>
      h x (LftVarConstraint.mem_lifetimes_iff.mpr ⟨c, hc, Or.inr hx⟩))]

/-- Renaming a list of values only depends on their free lifetimes. -/
theorem Tys.substLifetimes_congr {f g : Lifetime → Lifetime} {τs : List Ty}
    (ih : ∀ τ ∈ τs, (∀ x ∈ τ.fullLifetimes, f x = g x) →
      τ.substLifetimes f = τ.substLifetimes g)
    (h : ∀ x ∈ τs.foldl (fun acc τ => acc ∪ τ.fullLifetimes) ∅, f x = g x) :
    τs.map (Ty.substLifetimes f) = τs.map (Ty.substLifetimes g) :=
  List.map_congr_left (fun τ hτ =>
    ih τ hτ (fun x hx => h x (Tys.mem_foldl_fullLifetimes hτ hx)))

/-- Renaming a value only depends on its free lifetimes. -/
theorem Ty.substLifetimes_congr {f g : Lifetime → Lifetime} :
    ∀ τ : Ty, (∀ x ∈ τ.fullLifetimes, f x = g x) →
      τ.substLifetimes f = τ.substLifetimes g := by
  intro τ
  induction τ using Ty.induct with
  | lit => intro; simp only [Ty.substLifetimes]
  | var => intro; simp only [Ty.substLifetimes]
  | symbolic => intro; simp only [Ty.substLifetimes]
  | tuple τs ih =>
      intro h
      simp only [Ty.fullLifetimes] at h
      simp only [Ty.substLifetimes, Tys.substLifetimes_congr ih h]
  | mutBorrow α p c ihp ihc =>
      intro h
      simp only [Ty.fullLifetimes, Finset.mem_union] at h
      simp only [Ty.substLifetimes,
        LftVar.map_rename_congr α (fun x hx => h x (Or.inl (Or.inl hx))),
        ihp (fun x hx => h x (Or.inl (Or.inr hx))), ihc (fun x hx => h x (Or.inr hx))]
  | shrBorrow α τ ih =>
      intro h
      simp only [Ty.fullLifetimes, Finset.mem_union] at h
      simp only [Ty.substLifetimes, LftVar.map_rename_congr α (fun x hx => h x (Or.inl hx)),
        ih (fun x hx => h x (Or.inr hx))]
  | mutLoan α τ ih =>
      intro h
      simp only [Ty.fullLifetimes, Finset.mem_union] at h
      simp only [Ty.substLifetimes, LftVar.map_rename_congr α (fun x hx => h x (Or.inl hx)),
        ih (fun x hx => h x (Or.inr hx))]
  | shrLoan α τ ih =>
      intro h
      simp only [Ty.fullLifetimes, Finset.mem_union] at h
      simp only [Ty.substLifetimes, LftVar.map_rename_congr α (fun x hx => h x (Or.inl hx)),
        ih (fun x hx => h x (Or.inr hx))]
  | resLoan α p c β fr ihp ihc ihf =>
      intro h
      simp only [Ty.fullLifetimes, Finset.mem_union] at h
      simp only [Ty.substLifetimes,
        LftVar.map_rename_congr α (fun x hx => h x (Or.inl (Or.inl (Or.inl (Or.inl hx))))),
        ihp (fun x hx => h x (Or.inl (Or.inl (Or.inl (Or.inr hx))))),
        ihc (fun x hx => h x (Or.inl (Or.inl (Or.inr hx)))),
        LftVar.map_rename_congr β (fun x hx => h x (Or.inl (Or.inr hx))),
        ihf (fun x hx => h x (Or.inr hx))]
  | resBorrow α p β fr ihp ihf =>
      intro h
      simp only [Ty.fullLifetimes, Finset.mem_union] at h
      simp only [Ty.substLifetimes,
        LftVar.map_rename_congr α (fun x hx => h x (Or.inl (Or.inl (Or.inl hx)))),
        ihp (fun x hx => h x (Or.inl (Or.inl (Or.inr hx)))),
        LftVar.map_rename_congr β (fun x hx => h x (Or.inl (Or.inr hx))),
        ihf (fun x hx => h x (Or.inr hx))]
  | box τ ih =>
      intro h
      simp only [Ty.fullLifetimes] at h
      simp only [Ty.substLifetimes, ih h]
  | bot τ ih =>
      intro h
      simp only [Ty.fullLifetimes] at h
      simp only [Ty.substLifetimes, ih h]
  | adt T αs τs ih =>
      intro h
      simp only [Ty.fullLifetimes, Finset.mem_union] at h
      have hα : αs.map (fun α => α.map (LftVar.rename f)) =
          αs.map (fun α => α.map (LftVar.rename g)) := by
        refine List.map_congr_left (fun α hα => LftVar.map_rename_congr α (fun x hx => ?_))
        refine h x (Or.inl ?_)
        simp only [LftVar.freeLifetimes, List.mem_toFinset] at hx
        simp only [List.mem_toFinset, List.mem_flatMap]
        exact ⟨α, hα, hx⟩
      simp only [Ty.substLifetimes, hα,
        Tys.substLifetimes_congr ih (fun x hx => h x (Or.inr hx))]
  | cons T n τs υs ihτ ihυ =>
      intro h
      simp only [Ty.fullLifetimes, Finset.mem_union] at h
      simp only [Ty.substLifetimes,
        Tys.substLifetimes_congr ihτ (fun x hx => h x (Or.inl hx)),
        Tys.substLifetimes_congr ihυ (fun x hx => h x (Or.inr hx))]
  | fnPtr n C τs τ ihs ih =>
      intro h
      simp only [Ty.fullLifetimes, Finset.mem_union] at h
      simp only [Ty.substLifetimes,
        LftVarConstraint.map_rename_congr C (fun x hx => h x (Or.inl (Or.inl hx))),
        Tys.substLifetimes_congr ihs (fun x hx => h x (Or.inl (Or.inr hx))),
        ih (fun x hx => h x (Or.inr hx))]
  | ifThenElse s τ₀ τ₁ ih₀ ih₁ =>
      intro h
      simp only [Ty.fullLifetimes, Finset.mem_union] at h
      simp only [Ty.substLifetimes, ih₀ (fun x hx => h x (Or.inl hx)),
        ih₁ (fun x hx => h x (Or.inr hx))]
  | variants T τs V ihτ ihV =>
      intro h
      rw [Ty.substLifetimes_variants, Ty.substLifetimes_variants,
        Tys.substLifetimes_congr ihτ
          (fun x hx => h x (Ty.mem_fullLifetimes_variants.mpr (Or.inl hx))),
        Variants.map_optMap_congr fun υs hυs => List.map_congr_left fun υ hυ =>
          ihV υs hυs υ hυ fun x hx =>
            h x (Ty.mem_fullLifetimes_variants.mpr (Or.inr ⟨υs, hυs, υ, hυ, hx⟩))]

/-- Opening commutes with renaming the free lifetimes. -/
theorem Ty.substLifetimes_openLft (f : Lifetime → Lifetime)
    (βs : List (Option Lifetime)) (τ : Ty) :
    ∀ k, (τ.open βs k).substLifetimes f =
      (τ.substLifetimes f).open (βs.map (·.map f)) k := by
  apply Ty.rec
    (motive_1 := fun τ => ∀ k, (τ.open βs k).substLifetimes f =
      (τ.substLifetimes f).open (βs.map (·.map f)) k)
    (motive_2 := fun vs => ∀ k,
      (vs.map (Ty.open βs k)).map (Ty.substLifetimes f) =
        (vs.map (Ty.substLifetimes f)).map (Ty.open (βs.map (·.map f)) k))
    (motive_3 := fun V => ∀ υs, some υs ∈ V → ∀ k,
      (υs.map (Ty.open βs k)).map (Ty.substLifetimes f) =
        (υs.map (Ty.substLifetimes f)).map (Ty.open (βs.map (·.map f)) k))
    (motive_4 := fun υs? => ∀ υs, υs? = some υs → ∀ k,
      (υs.map (Ty.open βs k)).map (Ty.substLifetimes f) =
        (υs.map (Ty.substLifetimes f)).map (Ty.open (βs.map (·.map f)) k))
    (t := τ)
  case lit | var | symbolic => intros; simp only [Ty.open, Ty.substLifetimes]
  case tuple =>
    intro vs ih k
    simp only [Ty.open, Ty.substLifetimes, ih]
  case mutBorrow =>
    intro α p q ihp ihq k
    simp only [Ty.open, Ty.substLifetimes, ihp, ihq, LftVar.openLft_rename]
  case shrBorrow | mutLoan | shrLoan =>
    intro α v ih k
    simp only [Ty.open, Ty.substLifetimes, ih, LftVar.openLft_rename]
  case resBorrow =>
    intro α p β fr ihp ihf k
    simp only [Ty.open, Ty.substLifetimes, ihp, ihf, LftVar.openLft_rename]
  case resLoan =>
    intro α p q β fr ihp ihq ihf k
    simp only [Ty.open, Ty.substLifetimes, ihp, ihq, ihf, LftVar.openLft_rename]
  case box | bot =>
    intro v ih k
    simp only [Ty.open, Ty.substLifetimes, ih]
  case adt =>
    intro T αs vs ih k
    simp only [Ty.open, Ty.substLifetimes, ih, List.map_map, Function.comp_def,
      LftVar.openLft_rename]
  case cons =>
    intro T n vs ws ihv ihw k
    simp only [Ty.open, Ty.substLifetimes, ihv, ihw]
  case fnPtr =>
    intro n C vs v ihs ih k
    simp only [Ty.open, Ty.substLifetimes, ihs, ih, LftVarConstraint.openLft_rename]
  case ifThenElse =>
    intro s v w ihv ihw k
    simp only [Ty.open, Ty.substLifetimes, ihv, ihw]
  case variants =>
    intro T vs V ih ihV k
    simp only [Ty.open_variants, Ty.substLifetimes_variants]
    rw [ih k, Variants.map_optMap_comm fun υs hυs => ihV υs hυs k]
  case nil => intro k; rfl
  case cons =>
    intro v vs ih ihs k
    simp only [List.map_cons, ih, ihs]
  case nil => exact Variants.forall_nil
  case cons =>
    intro υs? V h₀ h
    exact Variants.forall_cons h₀ h
  case none => exact OptTys.forall_none
  case some =>
    intro υs h
    exact OptTys.forall_some h


/-- Opening a body commutes with renaming. -/
theorem Ty.substLifetimes_openBody (f : Lifetime → Lifetime) (βs : List Lifetime)
    (τ : Ty) :
    (τ.open (βs.map some)).substLifetimes f =
      (τ.substLifetimes f).open ((βs.map f).map some) := by
  simp only [Ty.substLifetimes_openLft, List.map_map, Function.comp_def,
    Option.map_some]

/-- Opening constraints commutes with renaming. -/
theorem LftVarConstraint.substLifetimes_openBody (f : Lifetime → Lifetime) (βs : List Lifetime)
    (C : List LftVarConstraint) :
    LftVarConstraint.substLifetimes f (LftVarConstraint.open (βs.map some) 0 C) =
      LftVarConstraint.open ((βs.map f).map some) 0 (LftVarConstraint.substLifetimes f C) := by
  simp only [LftVarConstraint.substLifetimes]
  rw [LftVarConstraint.openLft_rename]
  simp only [List.map_map, Function.comp_def, Option.map_some]

theorem LftVar.toFree?_map_rename (f : Lifetime → Lifetime) (α : Option LftVar) :
    LftVar.toFree? (α.map (LftVar.rename f)) = (LftVar.toFree? α).map f := by
  rcases α with _ | ⟨a⟩ | b
  · rfl
  · rfl
  · rfl

/-- Renaming commutes with opening constraints as constraints between optional
    free lifetimes. -/
theorem LftVarConstraint.substLifetimes_openFree (f : Lifetime → Lifetime) (βs : List Lifetime)
    (C : List LftVarConstraint) :
    LftOptConstraint.substLifetimes f (LftVarConstraint.openFree (βs.map some) C) =
      LftVarConstraint.openFree ((βs.map f).map some) (LftVarConstraint.substLifetimes f C) := by
  simp only [LftVarConstraint.openFree, ← LftVarConstraint.substLifetimes_openBody]
  simp only [LftOptConstraint.substLifetimes, LftVarConstraint.substLifetimes, List.map_map]
  apply List.map_congr_left
  intro c _
  simp [LftVarConstraint.toFree, LftVar.toFree?_map_rename]

theorem LftVar.closedIn_map_rename {f : Lifetime → Lifetime} {A : List Nat}
    {α : Option LftVar} : LftVar.ClosedIn A (α.map (LftVar.rename f)) ↔ LftVar.ClosedIn A α := by
  rcases α with _ | ⟨a⟩ | b
  · rfl
  · rfl
  · rfl

/-- Renaming preserves the closedness of constraints. -/
theorem LftVarConstraint.closed_substLifetimes_iff {f : Lifetime → Lifetime}
    {C : List LftVarConstraint} :
    LftVarConstraint.Closed (LftVarConstraint.substLifetimes f C) ↔ LftVarConstraint.Closed C := by
  simp only [LftVarConstraint.Closed, LftVarConstraint.ClosedIn, LftVarConstraint.substLifetimes,
    List.forall_mem_map, LftVar.closedIn_map_rename]

/-- The lifetimes of a renamed list of values. -/
theorem Tys.foldl_lifetimes_substLifetimes (f : Lifetime → Lifetime) (τs : List Ty)
    (ih : ∀ τ ∈ τs, (τ.substLifetimes f).lifetimes = τ.lifetimes.image f) :
    (τs.map (Ty.substLifetimes f)).foldl
        (fun (acc : Finset Lifetime) (τ : Ty) => acc ∪ τ.lifetimes) ∅ =
      (τs.foldl (fun (acc : Finset Lifetime) (τ : Ty) => acc ∪ τ.lifetimes) ∅).image f := by
  have gen : ∀ (τs : List Ty) (acc : Finset Lifetime),
      (∀ τ ∈ τs, (τ.substLifetimes f).lifetimes = τ.lifetimes.image f) →
      (τs.map (Ty.substLifetimes f)).foldl
          (fun (acc : Finset Lifetime) (τ : Ty) => acc ∪ τ.lifetimes) (acc.image f) =
        (τs.foldl (fun (acc : Finset Lifetime) (τ : Ty) => acc ∪ τ.lifetimes) acc).image f := by
    intro τs
    induction τs with
    | nil => intro acc _; rfl
    | cons τ τs ihs =>
        intro acc h
        simp only [List.map_cons, List.foldl_cons]
        rw [h τ (List.mem_cons_self ..), ← Finset.image_union]
        exact ihs _ (fun τ' hτ' => h τ' (List.mem_cons_of_mem _ hτ'))
  simpa using gen τs ∅ ih

/-- The lifetimes of a renamed list of values. -/
theorem Tys.foldl_fullLifetimes_substLifetimes (f : Lifetime → Lifetime) (τs : List Ty)
    (ih : ∀ τ ∈ τs, (τ.substLifetimes f).fullLifetimes = τ.fullLifetimes.image f) :
    (τs.map (Ty.substLifetimes f)).foldl
        (fun (acc : Finset Lifetime) (τ : Ty) => acc ∪ τ.fullLifetimes) ∅ =
      (τs.foldl (fun (acc : Finset Lifetime) (τ : Ty) => acc ∪ τ.fullLifetimes) ∅).image f := by
  have gen : ∀ (τs : List Ty) (acc : Finset Lifetime),
      (∀ τ ∈ τs, (τ.substLifetimes f).fullLifetimes = τ.fullLifetimes.image f) →
      (τs.map (Ty.substLifetimes f)).foldl
          (fun (acc : Finset Lifetime) (τ : Ty) => acc ∪ τ.fullLifetimes) (acc.image f) =
        (τs.foldl (fun (acc : Finset Lifetime) (τ : Ty) => acc ∪ τ.fullLifetimes) acc).image f := by
    intro τs
    induction τs with
    | nil => intro acc _; rfl
    | cons τ τs ihs =>
        intro acc h
        simp only [List.map_cons, List.foldl_cons]
        rw [h τ (List.mem_cons_self ..), ← Finset.image_union]
        exact ihs _ (fun τ' hτ' => h τ' (List.mem_cons_of_mem _ hτ'))
  simpa using gen τs ∅ ih

theorem LftVar.freeLifetimes_map_rename (f : Lifetime → Lifetime) (α : Option LftVar) :
    LftVar.freeLifetimes (α.map (LftVar.rename f)) = (LftVar.freeLifetimes α).image f := by
  rcases α with _ | ⟨a⟩ | b
  · rfl
  · simp [LftVar.freeLifetimes, LftVar.toFree?, LftVar.rename]
  · rfl

theorem LftVarConstraint.lifetimes_substLifetimes (f : Lifetime → Lifetime)
    (C : List LftVarConstraint) :
    LftVarConstraint.lifetimes (LftVarConstraint.substLifetimes f C) =
      (LftVarConstraint.lifetimes C).image f := by
  ext x
  simp only [LftVarConstraint.mem_lifetimes_iff, LftVarConstraint.mem_substLifetimes,
    Finset.mem_image]
  constructor
  · rintro ⟨c, ⟨c₀, hc₀, rfl⟩, hx | hx⟩
    · rw [LftVar.freeLifetimes_map_rename, Finset.mem_image] at hx
      obtain ⟨y, hy, rfl⟩ := hx
      exact ⟨y, ⟨c₀, hc₀, Or.inl hy⟩, rfl⟩
    · rw [LftVar.freeLifetimes_map_rename, Finset.mem_image] at hx
      obtain ⟨y, hy, rfl⟩ := hx
      exact ⟨y, ⟨c₀, hc₀, Or.inr hy⟩, rfl⟩
  · rintro ⟨y, ⟨c₀, hc₀, hy | hy⟩, rfl⟩
    · exact ⟨_, ⟨c₀, hc₀, rfl⟩, Or.inl (by
        rw [LftVar.freeLifetimes_map_rename]; exact Finset.mem_image_of_mem _ hy)⟩
    · exact ⟨_, ⟨c₀, hc₀, rfl⟩, Or.inr (by
        rw [LftVar.freeLifetimes_map_rename]; exact Finset.mem_image_of_mem _ hy)⟩

/-- The lifetimes of a renamed value. -/
theorem Ty.lifetimes_substLifetimes (f : Lifetime → Lifetime) (τ : Ty) :
    (τ.substLifetimes f).lifetimes = τ.lifetimes.image f := by
  induction τ using Ty.induct_open with
  | lit => simp [Ty.substLifetimes, Ty.lifetimes]
  | var => simp [Ty.substLifetimes, Ty.lifetimes]
  | symbolic => simp [Ty.substLifetimes, Ty.lifetimes]
  | tuple τs ih =>
      simp only [Ty.substLifetimes, Ty.lifetimes]
      exact Tys.foldl_lifetimes_substLifetimes f τs ih
  | mutBorrow α p c ihp ihc =>
      simp only [Ty.substLifetimes, Ty.lifetimes, ihp, ihc,
        LftVar.freeLifetimes_map_rename, Finset.image_union]
  | shrBorrow α τ ih =>
      simp only [Ty.substLifetimes, Ty.lifetimes, ih, LftVar.freeLifetimes_map_rename,
        Finset.image_union]
  | mutLoan α τ ih =>
      simp only [Ty.substLifetimes, Ty.lifetimes, ih, LftVar.freeLifetimes_map_rename,
        Finset.image_union]
  | shrLoan α τ ih =>
      simp only [Ty.substLifetimes, Ty.lifetimes, ih, LftVar.freeLifetimes_map_rename,
        Finset.image_union]
  | resLoan α p c β fr ihp ihc ihf =>
      simp only [Ty.substLifetimes, Ty.lifetimes, ihp, ihc, ihf,
        LftVar.freeLifetimes_map_rename, Finset.image_union]
  | resBorrow α p β fr ihp ihf =>
      simp only [Ty.substLifetimes, Ty.lifetimes, ihp, ihf,
        LftVar.freeLifetimes_map_rename, Finset.image_union]
  | box τ ih => simp only [Ty.substLifetimes, Ty.lifetimes, ih]
  | bot τ ih => simp only [Ty.substLifetimes, Ty.lifetimes, Finset.image_empty]
  | adt T αs τs ih =>
      simp only [Ty.substLifetimes, Ty.lifetimes, Finset.image_union,
        Tys.foldl_lifetimes_substLifetimes f τs ih]
      congr 1
      ext x
      simp only [List.mem_toFinset, List.mem_flatMap, List.mem_map, Finset.mem_image]
      constructor
      · rintro ⟨_, ⟨α, hα, rfl⟩, hx⟩
        rcases α with _ | ⟨a⟩ | b
        · simp [LftVar.toFree?] at hx
        · simp only [Option.map_some, LftVar.rename, LftVar.toFree?, Option.toList_some,
            List.mem_singleton] at hx
          subst hx
          exact ⟨a, ⟨some (.free a), hα, by simp [LftVar.toFree?]⟩, rfl⟩
        · simp [LftVar.rename, LftVar.toFree?] at hx
      · rintro ⟨y, ⟨α, hα, hy⟩, rfl⟩
        rcases α with _ | ⟨a⟩ | b
        · simp [LftVar.toFree?] at hy
        · simp only [LftVar.toFree?, Option.toList_some, List.mem_singleton] at hy
          subst hy
          exact ⟨_, ⟨some (.free y), hα, rfl⟩, by simp [LftVar.rename, LftVar.toFree?]⟩
        · simp [LftVar.toFree?] at hy
  | cons T n τs υs _ ihυ =>
      simp only [Ty.substLifetimes, Ty.lifetimes,
        Tys.foldl_lifetimes_substLifetimes f υs ihυ]
  | fnPtr n C τs τ ihs ih _ =>
      rw [Ty.substLifetimes_fnPtr]
      simp only [Ty.lifetimes, Finset.image_union, ih,
        Tys.foldl_lifetimes_substLifetimes f τs ihs,
        LftVarConstraint.lifetimes_substLifetimes]
  | ifThenElse s τ₀ τ₁ ih₀ ih₁ =>
      simp only [Ty.substLifetimes, Ty.lifetimes, ih₀, ih₁, Finset.image_union]
  | variants T τs V _ ihV =>
      rw [Ty.substLifetimes_variants, Ty.lifetimes_variants, Ty.lifetimes_variants,
        Variants.unionMap_map_optMap, Variants.image_unionMap]
      exact Variants.unionMap_congr fun υs hυs =>
        Tys.foldl_lifetimes_substLifetimes f υs (ihV υs hυs)

/-- The lifetimes of a renamed value. -/
theorem Ty.fullLifetimes_substLifetimes (f : Lifetime → Lifetime) (τ : Ty) :
    (τ.substLifetimes f).fullLifetimes = τ.fullLifetimes.image f := by
  induction τ using Ty.induct_open with
  | lit => simp [Ty.substLifetimes, Ty.fullLifetimes]
  | var => simp [Ty.substLifetimes, Ty.fullLifetimes]
  | symbolic => simp [Ty.substLifetimes, Ty.fullLifetimes]
  | tuple τs ih =>
      simp only [Ty.substLifetimes, Ty.fullLifetimes]
      exact Tys.foldl_fullLifetimes_substLifetimes f τs ih
  | mutBorrow α p c ihp ihc =>
      simp only [Ty.substLifetimes, Ty.fullLifetimes, ihp, ihc,
        LftVar.freeLifetimes_map_rename, Finset.image_union]
  | shrBorrow α τ ih =>
      simp only [Ty.substLifetimes, Ty.fullLifetimes, ih, LftVar.freeLifetimes_map_rename,
        Finset.image_union]
  | mutLoan α τ ih =>
      simp only [Ty.substLifetimes, Ty.fullLifetimes, ih, LftVar.freeLifetimes_map_rename,
        Finset.image_union]
  | shrLoan α τ ih =>
      simp only [Ty.substLifetimes, Ty.fullLifetimes, ih, LftVar.freeLifetimes_map_rename,
        Finset.image_union]
  | resLoan α p c β fr ihp ihc ihf =>
      simp only [Ty.substLifetimes, Ty.fullLifetimes, ihp, ihc, ihf,
        LftVar.freeLifetimes_map_rename, Finset.image_union]
  | resBorrow α p β fr ihp ihf =>
      simp only [Ty.substLifetimes, Ty.fullLifetimes, ihp, ihf,
        LftVar.freeLifetimes_map_rename, Finset.image_union]
  | box τ ih => simp only [Ty.substLifetimes, Ty.fullLifetimes, ih]
  | bot τ ih => simp only [Ty.substLifetimes, Ty.fullLifetimes, ih]
  | adt T αs τs ih =>
      simp only [Ty.substLifetimes, Ty.fullLifetimes, Finset.image_union,
        Tys.foldl_fullLifetimes_substLifetimes f τs ih]
      congr 1
      ext x
      simp only [List.mem_toFinset, List.mem_flatMap, List.mem_map, Finset.mem_image]
      constructor
      · rintro ⟨_, ⟨α, hα, rfl⟩, hx⟩
        rcases α with _ | ⟨a⟩ | b
        · simp [LftVar.toFree?] at hx
        · simp only [Option.map_some, LftVar.rename, LftVar.toFree?, Option.toList_some,
            List.mem_singleton] at hx
          subst hx
          exact ⟨a, ⟨some (.free a), hα, by simp [LftVar.toFree?]⟩, rfl⟩
        · simp [LftVar.rename, LftVar.toFree?] at hx
      · rintro ⟨y, ⟨α, hα, hy⟩, rfl⟩
        rcases α with _ | ⟨a⟩ | b
        · simp [LftVar.toFree?] at hy
        · simp only [LftVar.toFree?, Option.toList_some, List.mem_singleton] at hy
          subst hy
          exact ⟨_, ⟨some (.free y), hα, rfl⟩, by simp [LftVar.rename, LftVar.toFree?]⟩
        · simp [LftVar.toFree?] at hy
  | cons T n τs υs ihτ ihυ =>
      simp only [Ty.substLifetimes, Ty.fullLifetimes, Finset.image_union,
        Tys.foldl_fullLifetimes_substLifetimes f τs ihτ,
        Tys.foldl_fullLifetimes_substLifetimes f υs ihυ]
  | fnPtr n C τs τ ihs ih _ =>
      rw [Ty.substLifetimes_fnPtr]
      simp only [Ty.fullLifetimes, Finset.image_union, ih,
        Tys.foldl_fullLifetimes_substLifetimes f τs ihs,
        LftVarConstraint.lifetimes_substLifetimes]
  | ifThenElse s τ₀ τ₁ ih₀ ih₁ =>
      simp only [Ty.substLifetimes, Ty.fullLifetimes, ih₀, ih₁, Finset.image_union]
  | variants T τs V ihτ ihV =>
      rw [Ty.substLifetimes_variants, Ty.fullLifetimes_variants, Ty.fullLifetimes_variants,
        Variants.unionMap_map_optMap, Finset.image_union, Variants.image_unionMap,
        Tys.foldl_fullLifetimes_substLifetimes f τs ihτ]
      congr 1
      exact Variants.unionMap_congr fun υs hυs =>
        Tys.foldl_fullLifetimes_substLifetimes f υs (ihV υs hυs)

/-- A renaming fixing the lifetimes of a value leaves it unchanged. -/
theorem Ty.substLifetimes_eq_self {f : Lifetime → Lifetime} {τ : Ty}
    (h : ∀ x ∈ τ.fullLifetimes, f x = x) : τ.substLifetimes f = τ := by
  rw [Ty.substLifetimes_congr τ h]
  exact Ty.substLifetimes_id τ

/-! ### Renaming the lifetimes of a context along a permutation -/

section perm
variable (ρ : Equiv.Perm Lifetime)

@[simp] theorem LftConstraint.substLifetimes_symm (c : LftConstraint) :
    LftConstraint.substLifetimes ρ.symm (LftConstraint.substLifetimes ρ c) = c := by
  cases c
  simp [LftConstraint.substLifetimes]

@[simp] theorem LftConstraint.substLifetimes_symm' (c : LftConstraint) :
    LftConstraint.substLifetimes ρ (LftConstraint.substLifetimes ρ.symm c) = c := by
  cases c
  simp [LftConstraint.substLifetimes]

theorem LftConstraint.substLifetimes_injective :
    Function.Injective (LftConstraint.substLifetimes ρ) := by
  intro c c' h
  have := congrArg (LftConstraint.substLifetimes ρ.symm) h
  simpa using this

@[simp] theorem LftCtx.substLifetimes_live' (σ : Lifetime → Lifetime) (Γ : LftCtx) :
    (Γ.substLifetimes σ).live = Γ.live.image σ := rfl

@[simp] theorem LftCtx.substLifetimes_frozen' (σ : Lifetime → Lifetime) (Γ : LftCtx) :
    (Γ.substLifetimes σ).frozen = Γ.frozen.image σ := rfl

@[simp] theorem LftCtx.substLifetimes_constraints' (σ : Lifetime → Lifetime) (Γ : LftCtx) :
    (Γ.substLifetimes σ).constraints =
      Γ.constraints.image (LftConstraint.substLifetimes σ) := rfl

/-- Renaming a context back along the inverse permutation. -/
@[simp] theorem LftCtx.substLifetimes_symm (Γ : LftCtx) :
    (Γ.substLifetimes ρ).substLifetimes ρ.symm = Γ := by
  ext x
  · simp [LftCtx.substLifetimes, Finset.mem_image]
  · simp [LftCtx.substLifetimes, Finset.mem_image]
  · simp only [LftCtx.substLifetimes, Finset.image_image, Function.comp_def,
      LftConstraint.substLifetimes_symm, Finset.image_id']

@[simp] theorem LftCtx.substLifetimes_symm' (Γ : LftCtx) :
    (Γ.substLifetimes ρ.symm).substLifetimes ρ = Γ := by
  simpa using LftCtx.substLifetimes_symm ρ.symm Γ

theorem LftLive.substLifetimes_iff {Γ : LftCtx} {α : Lifetime} :
    LftLive (Γ.substLifetimes ρ) (ρ α) ↔ LftLive Γ α := by
  simp only [LftLive, LftCtx.substLifetimes, Finset.mem_image]
  constructor
  · rintro ⟨β, hβ, h⟩
    rw [ρ.injective h] at hβ
    exact hβ
  · exact fun h => ⟨α, h, rfl⟩

/-- Renaming along a permutation preserves dead lifetimes. -/
theorem LftDead.substLifetimes {Γ : LftCtx} {a : Option Lifetime} (h : LftDead Γ a) :
    LftDead (Γ.substLifetimes ρ) (a.map ρ) := by
  cases h with
  | dead hdeq hn =>
      cases hdeq
      exact .dead rfl (fun hl => hn ((LftLive.substLifetimes_iff ρ).mp hl))
  | emptyDead hdeq =>
      cases hdeq
      exact (.emptyDead rfl)

/-- Renaming along a permutation preserves the lifetime ordering. -/
theorem LftLe.substLifetimes {Γ : LftCtx} {a b : Option Lifetime} (h : LftLe Γ a b) :
    LftLe (Γ.substLifetimes ρ) (a.map ρ) (b.map ρ) := by
  induction h with
  | refl heq => exact .reflOld (congrArg _ heq)
  | assum hc =>
      exact .assum (Finset.mem_image.mpr ⟨_, hc, rfl⟩)
  | trans _ _ ih₁ ih₂ => exact .trans ih₁ ih₂
  | deadLe hd => exact .deadLe (hd.substLifetimes ρ)

@[simp] theorem LftVar.rename_symm (α : LftVar) :
    LftVar.rename ρ.symm (LftVar.rename ρ α) = α := by
  rcases α with α | b
  · simp [LftVar.rename]
  · rfl

@[simp] theorem LftVar.rename_symm_comp :
    LftVar.rename ρ.symm ∘ LftVar.rename ρ = id := funext (LftVar.rename_symm ρ)

@[simp] theorem LftVar.map_rename_symm (α : Option LftVar) :
    (α.map (LftVar.rename ρ)).map (LftVar.rename ρ.symm) = α := by
  rcases α with _ | α
  · rfl
  · simp

theorem LftLe.substLifetimes_iff {Γ : LftCtx} {a b : Option Lifetime} :
    LftLe (Γ.substLifetimes ρ) (a.map ρ) (b.map ρ) ↔
      LftLe Γ a b := by
  refine ⟨fun h => ?_, LftLe.substLifetimes ρ⟩
  have := h.substLifetimes ρ.symm
  simpa [Option.map_map] using this

theorem LftDead.substLifetimes_iff {Γ : LftCtx} {a : Option Lifetime} :
    LftDead (Γ.substLifetimes ρ) (a.map ρ) ↔ LftDead Γ a := by
  refine ⟨fun h => ?_, LftDead.substLifetimes ρ⟩
  have := h.substLifetimes ρ.symm
  simpa [Option.map_map] using this

/-- Killing a set of lifetimes commutes with renaming along a permutation. -/
theorem LftCtx.killSet_substLifetimes (Γ : LftCtx) (A : Finset Lifetime) :
    (Γ.kill A).substLifetimes ρ = (Γ.substLifetimes ρ).kill (A.image ρ) := by
  have hle : ∀ x y : Lifetime, LftLe (Γ.substLifetimes ρ) (some (ρ x))
      (some (ρ y)) ↔ LftLe Γ (some x) (some y) :=
    fun x y => LftLe.substLifetimes_iff ρ (a := some x) (b := some y)
  ext x
  · simp only [LftCtx.substLifetimes_live', LftCtx.kill, Finset.mem_image, Finset.mem_filter]
    constructor
    · rintro ⟨y, ⟨hy, hnot⟩, rfl⟩
      refine ⟨⟨y, hy, rfl⟩, ?_⟩
      rintro ⟨_, ⟨z, hz, rfl⟩, hle'⟩
      exact hnot ⟨z, hz, (hle y z).mp hle'⟩
    · rintro ⟨⟨y, hy, rfl⟩, hnot⟩
      exact ⟨y, ⟨hy, fun ⟨z, hz, h⟩ => hnot ⟨ρ z, ⟨z, hz, rfl⟩, (hle y z).mpr h⟩⟩, rfl⟩
  · simp only [LftCtx.substLifetimes_frozen', LftCtx.kill, Finset.mem_image,
      Finset.mem_filter]
    constructor
    · rintro ⟨y, ⟨hy, hnot⟩, rfl⟩
      refine ⟨⟨y, hy, rfl⟩, ?_⟩
      rintro ⟨_, ⟨z, hz, rfl⟩, hle'⟩
      exact hnot ⟨z, hz, (hle y z).mp hle'⟩
    · rintro ⟨⟨y, hy, rfl⟩, hnot⟩
      exact ⟨y, ⟨hy, fun ⟨z, hz, h⟩ => hnot ⟨ρ z, ⟨z, hz, rfl⟩, (hle y z).mpr h⟩⟩, rfl⟩
  · simp only [LftCtx.substLifetimes_constraints', LftCtx.kill, Finset.mem_image,
      Finset.mem_filter]
    constructor
    · rintro ⟨c, ⟨hc, hnot⟩, rfl⟩
      refine ⟨⟨c, hc, rfl⟩, ?_⟩
      rintro ⟨_, ⟨z, hz, rfl⟩, hle'⟩
      rcases hle' with h | h
      · exact hnot ⟨z, hz, Or.inl ((hle c.shorter z).mp h)⟩
      · exact hnot ⟨z, hz, Or.inr ((hle c.longer z).mp h)⟩
    · rintro ⟨⟨c, hc, rfl⟩, hnot⟩
      refine ⟨c, ⟨hc, fun ⟨z, hz, h⟩ => hnot ⟨ρ z, ⟨z, hz, rfl⟩, ?_⟩⟩, rfl⟩
      rcases h with h | h
      · exact Or.inl ((hle c.shorter z).mpr h)
      · exact Or.inr ((hle c.longer z).mpr h)

/-- Killing a lifetime commutes with renaming along a permutation. -/
theorem LftCtx.kill_substLifetimes (Γ : LftCtx) (a : Option Lifetime) :
    (Γ.killOpt a).substLifetimes ρ = (Γ.substLifetimes ρ).killOpt (a.map ρ) := by
  rcases a with _ | α
  · rfl
  · simp only [LftCtx.killOpt, Option.map_some]
    rw [LftCtx.killSet_substLifetimes]
    simp

/-- The lifetimes of a renamed context. -/
theorem LftCtx.lifetimes_substLifetimes (Γ : LftCtx) :
    (Γ.substLifetimes ρ).lifetimes = Γ.lifetimes.image ρ := by
  ext x
  simp only [LftCtx.lifetimes, LftCtx.substLifetimes, Finset.mem_union, Finset.mem_image]
  constructor
  · rintro (⟨y, hy, rfl⟩ | ⟨y, hy, rfl⟩)
    · exact ⟨y, Or.inl hy, rfl⟩
    · exact ⟨y, Or.inr hy, rfl⟩
  · rintro ⟨y, (hy | hy), rfl⟩
    · exact Or.inl ⟨y, hy, rfl⟩
    · exact Or.inr ⟨y, hy, rfl⟩

/-- A permutation fixing the lifetimes of a context leaves it unchanged. -/
theorem LftCtx.substLifetimes_eq_self {Γ : LftCtx} (h : ∀ x ∈ Γ.lifetimes, ρ x = x) :
    Γ.substLifetimes ρ = Γ := by
  have hl : ∀ x ∈ Γ.live, ρ x = x := fun x hx =>
    h x (by simp [LftCtx.lifetimes, hx])
  have hf : ∀ x ∈ Γ.frozen, ρ x = x := fun x hx =>
    h x (by simp [LftCtx.lifetimes, hx])
  have hc : ∀ c ∈ Γ.constraints, LftConstraint.substLifetimes ρ c = c := by
    intro c hc
    have h₁ : ρ c.shorter = c.shorter :=
      h _ (by simp [LftCtx.lifetimes, (Γ.liveValid c hc).1])
    have h₂ : ρ c.longer = c.longer :=
      h _ (by simp [LftCtx.lifetimes, (Γ.liveValid c hc).2])
    cases c
    simp_all [LftConstraint.substLifetimes]
  ext x
  · simp only [LftCtx.substLifetimes, Finset.mem_image]
    constructor
    · rintro ⟨y, hy, rfl⟩; rwa [hl y hy]
    · intro hx; exact ⟨x, hx, hl x hx⟩
  · simp only [LftCtx.substLifetimes, Finset.mem_image]
    constructor
    · rintro ⟨y, hy, rfl⟩; rwa [hf y hy]
    · intro hx; exact ⟨x, hx, hf x hx⟩
  · simp only [LftCtx.substLifetimes, Finset.mem_image]
    constructor
    · rintro ⟨c, hc', rfl⟩; rwa [hc c hc']
    · intro hx; exact ⟨x, hx, hc x hx⟩

/-- Freshness is preserved by renaming along a permutation. -/
theorem Fresh.substLifetimes {n : Nat} {βs : List Lifetime} {X : Finset Lifetime}
    (h : Fresh n βs X) : Fresh n (βs.map ρ) (X.image ρ) := by
  obtain ⟨hlen, hnd, hdisj⟩ := h
  refine ⟨by simp [hlen], hnd.map ρ.injective, ?_⟩
  ext x
  simp only [Finset.mem_inter, List.mem_toFinset, List.mem_map, Finset.mem_image,
    Finset.notMem_empty, iff_false, not_and]
  rintro ⟨β, hβ, rfl⟩ ⟨y, hy, hyx⟩
  rw [ρ.injective hyx] at hy
  have : β ∈ βs.toFinset ∩ X := Finset.mem_inter.mpr ⟨List.mem_toFinset.mpr hβ, hy⟩
  rw [hdisj] at this
  exact Finset.notMem_empty _ this


theorem LftCtx.mem_extendPre_constraints_iff {Γ : LftCtx} {βs : List Lifetime}
    {C : List LftOptConstraint} {u v : Lifetime} :
    (⟨u, v⟩ : LftConstraint) ∈ (Γ.extendPre βs C).constraints ↔
      ⟨u, v⟩ ∈ Γ.constraints ∨
        ((∃ c ∈ C, c.shorter = some u ∧ c.longer = some v) ∧
          u ∈ (Γ.extendPre βs C).live ∧ v ∈ (Γ.extendPre βs C).live) := by
  constructor
  · exact LftCtx.mem_extendPre_constraints
  · rintro (h | ⟨⟨c, hc, hu, hv⟩, hul, hvl⟩)
    · simp only [LftCtx.extendPre, Finset.mem_union]
      exact Or.inl h
    · exact LftCtx.mem_extendPre_constraints_of hc hu hv hul hvl

theorem Option.map_perm_eq_some {a : Option Lifetime} {x : Lifetime} :
    a.map ρ = some (ρ x) ↔ a = some x := by
  rcases a with _ | y
  · simp
  · simp only [Option.map_some, Option.some.injEq]
    exact ⟨fun h => by rw [ρ.injective h], fun h => by rw [h]⟩

theorem LftCtx.extendPre_substLifetimes (Γ : LftCtx) (βs : List Lifetime)
    (C : List LftOptConstraint) :
    (Γ.extendPre βs C).substLifetimes ρ =
      (Γ.substLifetimes ρ).extendPre (βs.map ρ) (LftOptConstraint.substLifetimes ρ C) := by
  have hlive : ∀ x, ρ x ∈ ((Γ.substLifetimes ρ).extendPre (βs.map ρ)
      (LftOptConstraint.substLifetimes ρ C)).live ↔ x ∈ (Γ.extendPre βs C).live := by
    intro x
    simp only [LftCtx.mem_extendPre_live, LftCtx.substLifetimes_live', Finset.mem_image,
      List.mem_map, EmbeddingLike.apply_eq_iff_eq, exists_eq_right]
  ext x
  · simp only [LftCtx.substLifetimes_live', Finset.mem_image]
    constructor
    · rintro ⟨y, hy, rfl⟩
      exact (hlive y).mpr hy
    · intro hx
      refine ⟨ρ.symm x, (hlive _).mp (by simpa using hx), by simp⟩
  · simp only [LftCtx.substLifetimes_frozen', LftCtx.extendPre]
  · obtain ⟨u', v'⟩ := x
    simp only [LftCtx.substLifetimes_constraints', Finset.mem_image]
    rw [show (⟨u', v'⟩ : LftConstraint) = ⟨ρ (ρ.symm u'), ρ (ρ.symm v')⟩ by simp]
    generalize ρ.symm u' = u
    generalize ρ.symm v' = v
    rw [LftCtx.mem_extendPre_constraints_iff, hlive, hlive]
    simp only [LftCtx.substLifetimes_constraints', Finset.mem_image]
    constructor
    · rintro ⟨⟨u₀, v₀⟩, hc, he⟩
      simp only [LftConstraint.substLifetimes, LftConstraint.mk.injEq,
        EmbeddingLike.apply_eq_iff_eq] at he
      obtain ⟨rfl, rfl⟩ := he
      rcases LftCtx.mem_extendPre_constraints hc with h | ⟨⟨c, hcC, hu, hv⟩, hul, hvl⟩
      · exact Or.inl ⟨⟨u₀, v₀⟩, h, rfl⟩
      · refine Or.inr ⟨⟨_, LftOptConstraint.mem_substLifetimes.mpr ⟨c, hcC, rfl⟩, ?_, ?_⟩,
          hul, hvl⟩
        · simp [hu]
        · simp [hv]
    · rintro (⟨⟨u₀, v₀⟩, hc, he⟩ | ⟨⟨c, hcC, hu, hv⟩, hul, hvl⟩)
      · refine ⟨⟨u₀, v₀⟩, ?_, he⟩
        simp only [LftCtx.extendPre, Finset.mem_union]
        exact Or.inl hc
      · obtain ⟨c₀, hc₀, rfl⟩ := LftOptConstraint.mem_substLifetimes.mp hcC
        refine ⟨⟨u, v⟩, LftCtx.mem_extendPre_constraints_of hc₀
          ((Option.map_perm_eq_some ρ).mp hu) ((Option.map_perm_eq_some ρ).mp hv) hul hvl,
          rfl⟩

/-- Extending a context commutes with renaming along a permutation. -/
theorem LftCtx.extend_substLifetimes (Γ : LftCtx) (βs : List Lifetime)
    (C : List LftOptConstraint) :
    (Γ.extend βs C).substLifetimes ρ =
      (Γ.substLifetimes ρ).extend (βs.map ρ) (LftOptConstraint.substLifetimes ρ C) := by
  rw [LftCtx.extend_eq_killSet, LftCtx.extend_eq_killSet, LftCtx.killSet_substLifetimes,
    LftCtx.extendPre_substLifetimes]
  congr 1
  ext x
  simp only [Finset.mem_image, LftCtx.mem_extendKilled]
  constructor
  · rintro ⟨y, ⟨hy, c, hc, hs, hd⟩, rfl⟩
    rw [← LftCtx.extendPre_substLifetimes]
    refine ⟨by rw [LftCtx.substLifetimes_live']; exact Finset.mem_image.mpr ⟨y, hy, rfl⟩, _,
      LftOptConstraint.mem_substLifetimes.mpr ⟨c, hc, rfl⟩, by simp [hs], ?_⟩
    exact hd.substLifetimes ρ
  · rintro ⟨hx, c', hc', hs, hd⟩
    rw [← LftCtx.extendPre_substLifetimes] at hx hd
    obtain ⟨c, hc, rfl⟩ := LftOptConstraint.mem_substLifetimes.mp hc'
    refine ⟨ρ.symm x, ⟨?_, c, hc, ?_, ?_⟩, by simp⟩
    · rw [LftCtx.substLifetimes_live', Finset.mem_image] at hx
      obtain ⟨a, ha, rfl⟩ := hx
      simpa using ha
    · rw [← Option.map_perm_eq_some ρ]
      simpa using hs
    · exact (LftDead.substLifetimes_iff ρ).mp hd

/-- Adding live lifetimes commutes with renaming along a permutation. -/
theorem LftCtx.addLives_substLifetimes (Γ : LftCtx) (βs : List Lifetime) :
    (Γ.addLives βs).substLifetimes ρ = (Γ.substLifetimes ρ).addLives (βs.map ρ) := by
  simp only [LftCtx.addLives]
  rw [LftCtx.extend_substLifetimes]
  rfl

end perm

end BorrowCheck.BC

end
