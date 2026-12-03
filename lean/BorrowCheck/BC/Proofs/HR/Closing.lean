/-
  BorrowCheck.BC.Proofs.HR.Closing — closing the intermediate types of
  subtyping derivations.

  `Ty.sanitize A τ` replaces by `∅` every bound lifetime of `τ` that does not
  refer to an enclosing binder, the arities of the binders enclosing `τ` being
  `A` (innermost first), in every position: layout annotations and
  function-pointer constraints included. Its image is locally closed.

  At top level (`A = []`) it is a homomorphism of the subtyping judgements
  (`subtypeBlock_sanitize`, in `HR.ClosingFill`): the lifetimes of the rules are free, which
  sanitizing leaves unchanged, and the opened constraints of a function pointer
  are closed. A type locally closed outside its layout annotations is
  layout-equivalent to its image. Proof-only.
-/
module

public import BorrowCheck.BC.Proofs.LayoutEquivalentSubtyping
public import BorrowCheck.BC.Proofs.ToShared
public import BorrowCheck.BC.Proofs.Substitution

@[expose] public section

namespace BorrowCheck.BC

/-! ### Definitions -/

/-- Replace a bound lifetime that does not refer to an enclosing binder by `∅`.
    Proof-only. -/
def LftVar.sanitize (A : List Nat) : Option LftVar → Option LftVar
  | some (.bound ⟨d, i⟩) =>
      match A[d]? with
      | some m => if i < m then some (.bound ⟨d, i⟩) else none
      | none => none
  | α => α

/-- `LftVar.sanitize` on both ends of every constraint. Proof-only. -/
def LftVarConstraint.sanitize (A : List Nat) (C : List LftVarConstraint) :
    List LftVarConstraint :=
  C.map (fun c => ⟨LftVar.sanitize A c.shorter, LftVar.sanitize A c.longer⟩)

/-- Replace every dangling bound lifetime of a value by `∅`. Proof-only. -/
def Ty.sanitize (A : List Nat) : Ty → Ty
  | .lit τ => .lit τ
  | .var a => .var a
  | .tuple τs => .tuple (τs.map (sanitize A))
  | .mutBorrow α τ_p τ_c =>
      .mutBorrow (LftVar.sanitize A α) (sanitize A τ_p) (sanitize A τ_c)
  | .shrBorrow α τ => .shrBorrow (LftVar.sanitize A α) (sanitize A τ)
  | .mutLoan α τ => .mutLoan (LftVar.sanitize A α) (sanitize A τ)
  | .shrLoan α τ => .shrLoan (LftVar.sanitize A α) (sanitize A τ)
  | .resBorrow α τ_p β τ_f =>
      .resBorrow (LftVar.sanitize A α) (sanitize A τ_p) (LftVar.sanitize A β) (sanitize A τ_f)
  | .resLoan α τ_p τ_c β τ_f =>
      .resLoan (LftVar.sanitize A α) (sanitize A τ_p) (sanitize A τ_c)
        (LftVar.sanitize A β) (sanitize A τ_f)
  | .box τ => .box (sanitize A τ)
  | .adt T αs τs => .adt T (αs.map (LftVar.sanitize A)) (τs.map (sanitize A))
  | .cons T n τs υs => .cons T n (τs.map (sanitize A)) (υs.map (sanitize A))
  | .bot τ => .bot (sanitize A τ)
  | .fnPtr n C τs τ =>
      .fnPtr n (LftVarConstraint.sanitize (n :: A) C)
        (τs.map (sanitize (n :: A))) (sanitize (n :: A) τ)
  | .symbolic s τ => .symbolic s τ
  | .ifThenElse s τ₀ τ₁ => .ifThenElse s (sanitize A τ₀) (sanitize A τ₁)
  | .variants T τs V =>
      .variants T (τs.map (sanitize A)) (V.map fun υs? => match _ : υs? with
        | none => none
        | some υs => some (υs.map (sanitize A)))

theorem Ty.sanitize_variants (A : List Nat) (T : String) (τs : List Ty)
    (V : List (Option (List Ty))) :
    (Ty.variants T τs V).sanitize A =
      .variants T (τs.map (Ty.sanitize A)) (V.map (Option.map (List.map (Ty.sanitize A)))) := by
  simp only [Ty.sanitize, Ty.variants.injEq, true_and]
  congr 1
  funext υs?
  cases υs? with
  | none => rfl
  | some υs => rfl

/-! ### Lifetimes -/

theorem LftVar.closedIn_sanitize (A : List Nat) (α : Option LftVar) :
    LftVar.ClosedIn A (LftVar.sanitize A α) := by
  rcases α with _ | ⟨α⟩ | ⟨d, i⟩
  · trivial
  · trivial
  · simp only [LftVar.sanitize]
    cases h : A[d]? with
    | none => trivial
    | some m =>
        simp only
        split
        · rename_i hi
          exact (LftVar.LC_bound_iff A ⟨d, i⟩).mpr ⟨m, h, hi⟩
        · trivial

theorem LftVar.sanitize_of_LC {A : List Nat} {α : Option LftVar} (h : LftVar.ClosedIn A α) :
    LftVar.sanitize A α = α := by
  rcases α with _ | ⟨α⟩ | ⟨d, i⟩
  · rfl
  · rfl
  · obtain ⟨m, hm, hi⟩ := (LftVar.LC_bound_iff A ⟨d, i⟩).mp h
    simp only [LftVar.sanitize, hm]
    simp [hi]

@[simp] theorem LftVar.sanitize_none (A : List Nat) : LftVar.sanitize A none = none := rfl

@[simp] theorem LftVar.sanitize_free (A : List Nat) (γ : Lifetime) :
    LftVar.sanitize A (some (.free γ)) = some (.free γ) := rfl

theorem LftVar.sanitize_nil_ne_bound (α : Option LftVar) (b : BoundLft) :
    LftVar.sanitize [] α ≠ some (.bound b) := by
  rcases α with _ | ⟨α⟩ | ⟨d, i⟩
  · simp
  · simp
  · simp [LftVar.sanitize]

theorem LftVar.sanitize_nil_bound (b : BoundLft) :
    LftVar.sanitize [] (some (.bound b)) = none := by
  rcases b with ⟨d, i⟩
  simp [LftVar.sanitize]

/-- Sanitizing does not change an optional free lifetime. -/
@[simp] theorem LftVar.sanitize_ofOpt (A : List Nat) (a : Option Lifetime) :
    LftVar.sanitize A (LftVar.ofOpt a) = LftVar.ofOpt a := by
  cases a with
  | none => rfl
  | some α => rfl

@[simp] theorem LftVar.sanitize_bind_free (A : List Nat) (a : Option Lifetime) :
    LftVar.sanitize A (a >>= fun α => pure (LftVar.free α)) =
      (a >>= fun α => pure (LftVar.free α)) := by
  rw [LftVar.monadLift_eq_ofOpt, LftVar.sanitize_ofOpt]

@[simp] theorem LftVar.map_sanitize_ofOpt (A : List Nat) (αs : List (Option Lifetime)) :
    (αs.map LftVar.ofOpt).map (LftVar.sanitize A) = αs.map LftVar.ofOpt := by
  simp only [List.map_map, Function.comp_def, LftVar.sanitize_ofOpt]

/-- Sanitizing leaves constraints closed under the enclosing binders unchanged. -/
theorem LftVarConstraint.sanitize_of_LC {A : List Nat} {C : List LftVarConstraint}
    (h : LftVarConstraint.ClosedIn A C) : LftVarConstraint.sanitize A C = C := by
  induction C with
  | nil => rfl
  | cons c C ih =>
      have hc := h c (List.mem_cons_self ..)
      simp only [LftVarConstraint.sanitize, List.map_cons] at ih ⊢
      rw [ih (fun c' hc' => h c' (List.mem_cons_of_mem _ hc')),
        LftVar.sanitize_of_LC hc.1, LftVar.sanitize_of_LC hc.2]

/-- Sanitizing then shifting, or shifting then sanitizing under one more
    binder. -/
theorem LftVar.sanitize_shift (B A : List Nat) (m : Nat) (α : Option LftVar) :
    LftVar.sanitize (B ++ m :: A) (α.map (LftVar.shift B.length)) =
      (LftVar.sanitize (B ++ A) α).map (LftVar.shift B.length) := by
  rcases α with _ | ⟨α⟩ | ⟨d, i⟩
  · rfl
  · rfl
  · by_cases hd : B.length ≤ d
    · have h₁ : (B ++ m :: A)[d + 1]? = (B ++ A)[d]? := by
        rw [List.getElem?_append_right (by omega), List.getElem?_append_right hd]
        rw [show d + 1 - B.length = (d - B.length) + 1 by omega]
        rfl
      simp only [Option.map_some, LftVar.shift, if_pos hd, LftVar.sanitize, h₁]
      cases (B ++ A)[d]? with
      | none => rfl
      | some k =>
          simp only
          split
          · simp [LftVar.shift, hd]
          · rfl
    · have hlt : d < B.length := by omega
      have h₁ : (B ++ m :: A)[d]? = (B ++ A)[d]? := by
        rw [List.getElem?_append_left hlt, List.getElem?_append_left hlt]
      simp only [Option.map_some, LftVar.shift, if_neg hd, LftVar.sanitize, h₁]
      cases (B ++ A)[d]? with
      | none => rfl
      | some k =>
          simp only
          split
          · simp [LftVar.shift, hd]
          · rfl

/-- Sanitizing an opened lifetime, or opening a sanitized one. -/
theorem LftVar.sanitize_open (B : List Nat) {n : Nat} {βs : List (Option Lifetime)}
    (hβ : βs.length = n) (α : Option LftVar) :
    LftVar.sanitize B (α.bind (LftVar.open βs B.length)) =
      (LftVar.sanitize (B ++ [n]) α).bind (LftVar.open βs B.length) := by
  rcases α with _ | ⟨α⟩ | ⟨d, i⟩
  · rfl
  · rfl
  · rcases Nat.lt_trichotomy d B.length with hlt | heq | hgt
    · have h₁ : (B ++ [n])[d]? = B[d]? := List.getElem?_append_left hlt
      simp only [Option.bind_some, LftVar.open, if_neg (Nat.ne_of_lt hlt), LftVar.sanitize,
        h₁]
      cases B[d]? with
      | none => rfl
      | some k =>
          simp only
          split
          · simp [LftVar.open, Nat.ne_of_lt hlt]
          · rfl
    · subst heq
      have h₁ : (B ++ [n])[B.length]? = some n := by simp
      simp only [Option.bind_some, LftVar.open, LftVar.sanitize, h₁]
      by_cases hi : i < n
      · have hβi : βs[i]? = some βs[i] := List.getElem?_eq_getElem (by omega)
        simp only [hβi, if_pos hi, Option.bind_some, LftVar.open]
        rcases βs[i] with _ | β
        · rfl
        · rfl
      · have hβi : βs[i]? = none := List.getElem?_eq_none (by omega)
        simp [hβi, hi]
    · have h₁ : (B ++ [n])[d]? = none := List.getElem?_eq_none (by simp; omega)
      have h₂ : B[d]? = none := List.getElem?_eq_none (by omega)
      simp [LftVar.open, Nat.ne_of_gt hgt, LftVar.sanitize, h₁, h₂]

/-! ### Values -/

theorem LftVarConstraint.sanitize_eq_map (A : List Nat) (C : List LftVarConstraint) :
    LftVarConstraint.sanitize A C =
      C.map (fun c => ⟨LftVar.sanitize A c.shorter, LftVar.sanitize A c.longer⟩) := rfl

@[simp] theorem Ty.shape_sanitize (τ : Ty) : ∀ A, (τ.sanitize A).shape = τ.shape := by
  induction τ using Ty.induct with
  | lit | var | symbolic => intro A; simp only [Ty.sanitize]
  | tuple τs ih =>
      intro A
      simp only [Ty.sanitize, Ty.shape, List.map_map, Function.comp_def]
      exact congrArg Shape.tuple (List.map_congr_left (fun τ hτ => ih τ hτ A))
  | mutBorrow α p c ihp ihc => intro A; simp only [Ty.sanitize, Ty.shape, ihp, ihc]
  | shrBorrow α τ ih => intro A; simp only [Ty.sanitize, Ty.shape, ih]
  | mutLoan α τ ih => intro A; simp only [Ty.sanitize, Ty.shape, ih]
  | shrLoan α τ ih => intro A; simp only [Ty.sanitize, Ty.shape, ih]
  | resLoan α p c β f _ ihc _ => intro A; simp only [Ty.sanitize, Ty.shape, ihc]
  | resBorrow α p β f ihp ihf => intro A; simp only [Ty.sanitize, Ty.shape, ihp, ihf]
  | box τ ih => intro A; simp only [Ty.sanitize, Ty.shape, ih]
  | adt T αs τs ih =>
      intro A
      simp only [Ty.sanitize, Ty.shape, List.map_map, Function.comp_def]
      exact congrArg (Shape.adt T) (List.map_congr_left (fun τ hτ => ih τ hτ A))
  | cons T n τs υs ih _ =>
      intro A
      simp only [Ty.sanitize, Ty.shape, List.map_map, Function.comp_def]
      exact congrArg (Shape.adt T) (List.map_congr_left (fun τ hτ => ih τ hτ A))
  | bot τ ih => intro A; simp only [Ty.sanitize, Ty.shape, ih]
  | fnPtr n C τs τ ihs ih =>
      intro A
      simp only [Ty.sanitize, Ty.shape, List.map_map, Function.comp_def, ih]
      exact congrArg (Shape.fnPtr · τ.shape)
        (List.map_congr_left (fun τ hτ => ihs τ hτ (n :: A)))
  | ifThenElse s τ₀ τ₁ ih₀ _ => intro A; simp only [Ty.sanitize, Ty.shape, ih₀]
  | variants T τs V ihτ _ =>
      intro A
      rw [Ty.sanitize_variants]
      simp only [Ty.shape, List.map_map, Function.comp_def]
      exact congrArg (Shape.adt T) (List.map_congr_left (fun τ hτ => ihτ τ hτ A))

/-- Sanitizing closes a value under the enclosing binders. -/
theorem Ty.closedIn_sanitize (τ : Ty) : ∀ A, (τ.sanitize A).ClosedIn A := by
  induction τ using Ty.induct with
  | lit | var | symbolic => intro A; simp only [Ty.sanitize, Ty.ClosedIn]
  | tuple τs ih =>
      intro A
      simp only [Ty.sanitize, Ty.ClosedIn, Tys.LC_iff, List.forall_mem_map]
      exact fun τ hτ => ih τ hτ A
  | mutBorrow α p c ihp ihc =>
      intro A
      simp only [Ty.sanitize, Ty.ClosedIn]
      exact ⟨LftVar.closedIn_sanitize A α, ihp A, ihc A⟩
  | shrBorrow α τ ih => intro A; simp only [Ty.sanitize, Ty.ClosedIn]; exact ⟨LftVar.closedIn_sanitize A α, ih A⟩
  | mutLoan α τ ih => intro A; simp only [Ty.sanitize, Ty.ClosedIn]; exact ⟨LftVar.closedIn_sanitize A α, ih A⟩
  | shrLoan α τ ih => intro A; simp only [Ty.sanitize, Ty.ClosedIn]; exact ⟨LftVar.closedIn_sanitize A α, ih A⟩
  | resLoan α p c β f ihp ihc ihf =>
      intro A
      simp only [Ty.sanitize, Ty.ClosedIn]
      exact ⟨LftVar.closedIn_sanitize A α, ihp A, ihc A, LftVar.closedIn_sanitize A β, ihf A⟩
  | resBorrow α p β f ihp ihf =>
      intro A
      simp only [Ty.sanitize, Ty.ClosedIn]
      exact ⟨LftVar.closedIn_sanitize A α, ihp A, LftVar.closedIn_sanitize A β, ihf A⟩
  | box τ ih => intro A; simp only [Ty.sanitize, Ty.ClosedIn]; exact ih A
  | adt T αs τs ih =>
      intro A
      simp only [Ty.sanitize, Ty.ClosedIn, Tys.LC_iff, List.forall_mem_map]
      exact ⟨fun α _ => LftVar.closedIn_sanitize A α, fun τ hτ => ih τ hτ A⟩
  | cons T n τs υs ihτ ihυ =>
      intro A
      simp only [Ty.sanitize, Ty.ClosedIn, Tys.LC_iff, List.forall_mem_map]
      exact ⟨fun τ hτ => ihτ τ hτ A, fun υ hυ => ihυ υ hυ A⟩
  | bot τ ih => intro A; simp only [Ty.sanitize, Ty.ClosedIn]; exact ih A
  | fnPtr n C τs τ ihs ih =>
      intro A
      simp only [Ty.sanitize, Ty.ClosedIn, Tys.LC_iff, List.forall_mem_map,
        LftVarConstraint.sanitize_eq_map]
      exact ⟨fun c _ => ⟨LftVar.closedIn_sanitize _ _, LftVar.closedIn_sanitize _ _⟩,
        fun τ hτ => ihs τ hτ (n :: A), ih (n :: A)⟩
  | ifThenElse s τ₀ τ₁ ih₀ ih₁ => intro A; simp only [Ty.sanitize, Ty.ClosedIn]; exact ⟨ih₀ A, ih₁ A⟩
  | variants T τs V ihτ ihV =>
      intro A
      rw [Ty.sanitize_variants]
      simp only [Ty.ClosedIn, Tys.LC_iff, List.forall_mem_map, Variants.LC_iff]
      refine ⟨fun τ hτ => ihτ τ hτ A, fun υs' hυs' υ' hυ' => ?_⟩
      obtain ⟨υs, h₀, rfl⟩ := Variants.some_mem_map_optMap.mp hυs'
      obtain ⟨υ, hυ, rfl⟩ := List.mem_map.mp hυ'
      exact ihV υs h₀ υ hυ A

theorem Ty.sanitize_of_LC (τ : Ty) : ∀ A, τ.ClosedIn A → τ.sanitize A = τ := by
  have hlist : ∀ (τs : List Ty) (A : List Nat),
      (∀ τ ∈ τs, ∀ A, τ.ClosedIn A → τ.sanitize A = τ) → Tys.ClosedIn A τs →
        τs.map (Ty.sanitize A) = τs := by
    intro τs A ih h
    rw [Tys.LC_iff] at h
    exact (List.map_congr_left (g := id) (fun τ hτ => ih τ hτ A (h τ hτ))).trans (List.map_id _)
  induction τ using Ty.induct with
  | lit | var | symbolic => intro A _; simp only [Ty.sanitize]
  | tuple τs ih =>
      intro A h
      simp only [Ty.sanitize, hlist τs A ih h]
  | mutBorrow α p c ihp ihc =>
      intro A h
      simp only [Ty.sanitize, LftVar.sanitize_of_LC h.1, ihp A h.2.1, ihc A h.2.2]
  | shrBorrow α τ ih =>
      intro A h
      simp only [Ty.sanitize, LftVar.sanitize_of_LC h.1, ih A h.2]
  | mutLoan α τ ih =>
      intro A h
      simp only [Ty.sanitize, LftVar.sanitize_of_LC h.1, ih A h.2]
  | shrLoan α τ ih =>
      intro A h
      simp only [Ty.sanitize, LftVar.sanitize_of_LC h.1, ih A h.2]
  | resLoan α p c β f ihp ihc ihf =>
      intro A h
      simp only [Ty.sanitize, LftVar.sanitize_of_LC h.1, ihp A h.2.1, ihc A h.2.2.1,
        LftVar.sanitize_of_LC h.2.2.2.1, ihf A h.2.2.2.2]
  | resBorrow α p β f ihp ihf =>
      intro A h
      simp only [Ty.sanitize, LftVar.sanitize_of_LC h.1, ihp A h.2.1,
        LftVar.sanitize_of_LC h.2.2.1, ihf A h.2.2.2]
  | box τ ih => intro A h; simp only [Ty.sanitize, ih A h]
  | adt T αs τs ih =>
      intro A h
      have hαs : αs.map (LftVar.sanitize A) = αs :=
        (List.map_congr_left (g := id) (fun α hα => LftVar.sanitize_of_LC (h.1 α hα))).trans
          (List.map_id _)
      simp only [Ty.sanitize, hαs, hlist τs A ih h.2]
  | cons T n τs υs ihτ ihυ =>
      intro A h
      simp only [Ty.sanitize, hlist τs A ihτ h.1, hlist υs A ihυ h.2]
  | bot τ ih => intro A h; simp only [Ty.sanitize, ih A h]
  | fnPtr n C τs τ ihs ih =>
      intro A h
      have hC : LftVarConstraint.sanitize (n :: A) C = C := by
        rw [LftVarConstraint.sanitize_eq_map]
        refine (List.map_congr_left (g := id) (fun c hc => ?_)).trans (List.map_id _)
        rw [LftVar.sanitize_of_LC (h.1 c hc).1, LftVar.sanitize_of_LC (h.1 c hc).2]
        rfl
      simp only [Ty.sanitize, hC, hlist τs (n :: A) ihs h.2.1, ih (n :: A) h.2.2]
  | ifThenElse s τ₀ τ₁ ih₀ ih₁ =>
      intro A h
      simp only [Ty.sanitize, ih₀ A h.1, ih₁ A h.2]
  | variants T τs V ihτ ihV =>
      intro A h
      rw [Ty.sanitize_variants, hlist τs A ihτ h.1, Variants.map_optMap_id fun υs hυs =>
        hlist υs A (ihV υs hυs) (Variants.closedIn_iff_tys.mp h.2 υs hυs)]

/-- Sanitizing then shifting, or shifting then sanitizing under one more
    binder. -/
theorem Ty.sanitize_shiftLft (A : List Nat) (m : Nat) (τ : Ty) :
    ∀ B : List Nat, (τ.shiftLft B.length).sanitize (B ++ m :: A) =
      (τ.sanitize (B ++ A)).shiftLft B.length := by
  have hlist : ∀ (τs : List Ty) (B : List Nat),
      (∀ τ ∈ τs, ∀ B : List Nat, (τ.shiftLft B.length).sanitize (B ++ m :: A) =
        (τ.sanitize (B ++ A)).shiftLft B.length) →
      (τs.map (Ty.shiftLft B.length)).map (Ty.sanitize (B ++ m :: A)) =
        (τs.map (Ty.sanitize (B ++ A))).map (Ty.shiftLft B.length) := by
    intro τs B ih
    simp only [List.map_map]
    exact List.map_congr_left (fun τ hτ => ih τ hτ B)
  have hα := LftVar.sanitize_shift
  induction τ using Ty.induct with
  | lit | var | symbolic => intro B; simp only [Ty.shiftLft, Ty.sanitize]
  | tuple τs ih => intro B; simp only [Ty.shiftLft, Ty.sanitize, hlist τs B ih]
  | mutBorrow α p c ihp ihc =>
      intro B; simp only [Ty.shiftLft, Ty.sanitize, hα, ihp B, ihc B]
  | shrBorrow α τ ih => intro B; simp only [Ty.shiftLft, Ty.sanitize, hα, ih B]
  | mutLoan α τ ih => intro B; simp only [Ty.shiftLft, Ty.sanitize, hα, ih B]
  | shrLoan α τ ih => intro B; simp only [Ty.shiftLft, Ty.sanitize, hα, ih B]
  | resLoan α p c β f ihp ihc ihf =>
      intro B; simp only [Ty.shiftLft, Ty.sanitize, hα, ihp B, ihc B, ihf B]
  | resBorrow α p β f ihp ihf =>
      intro B; simp only [Ty.shiftLft, Ty.sanitize, hα, ihp B, ihf B]
  | box τ ih => intro B; simp only [Ty.shiftLft, Ty.sanitize, ih B]
  | adt T αs τs ih =>
      intro B
      simp only [Ty.shiftLft, Ty.sanitize, hlist τs B ih, List.map_map,
        Function.comp_def, hα]
  | cons T n τs υs ihτ ihυ =>
      intro B; simp only [Ty.shiftLft, Ty.sanitize, hlist τs B ihτ, hlist υs B ihυ]
  | bot τ ih => intro B; simp only [Ty.shiftLft, Ty.sanitize, ih B]
  | fnPtr n C τs τ ihs ih =>
      intro B
      have h₁ := hlist τs (n :: B) ihs
      have h₂ := ih (n :: B)
      simp only [List.length_cons, List.cons_append] at h₁ h₂
      simp only [Ty.shiftLft, Ty.sanitize, h₁, h₂, LftVarConstraint.sanitize_eq_map,
        LftVarConstraint.shift, List.map_map, Function.comp_def]
      congr 2
      funext c
      have e₁ := hα (n :: B) A m c.shorter
      have e₂ := hα (n :: B) A m c.longer
      simp only [List.length_cons, List.cons_append] at e₁ e₂
      rw [e₁, e₂]
  | ifThenElse s τ₀ τ₁ ih₀ ih₁ =>
      intro B; simp only [Ty.shiftLft, Ty.sanitize, ih₀ B, ih₁ B]
  | variants T τs V ihτ ihV =>
      intro B
      rw [Ty.shiftLft_variants, Ty.sanitize_variants, Ty.sanitize_variants, Ty.shiftLft_variants,
        hlist τs B ihτ, Variants.map_optMap_comm fun υs hυs => hlist υs B (ihV υs hυs)]

/-- Sanitizing an opened value, or opening a sanitized one. -/
theorem Ty.sanitize_openLft {n : Nat} {βs : List (Option Lifetime)}
    (hβ : βs.length = n) (τ : Ty) :
    ∀ B : List Nat, (τ.open βs B.length).sanitize B =
      (τ.sanitize (B ++ [n])).open βs B.length := by
  have hlist : ∀ (τs : List Ty) (B : List Nat),
      (∀ τ ∈ τs, ∀ B : List Nat, (τ.open βs B.length).sanitize B =
        (τ.sanitize (B ++ [n])).open βs B.length) →
      (τs.map (Ty.open βs B.length)).map (Ty.sanitize B) =
        (τs.map (Ty.sanitize (B ++ [n]))).map (Ty.open βs B.length) := by
    intro τs B ih
    simp only [List.map_map]
    exact List.map_congr_left (fun τ hτ => ih τ hτ B)
  have hα := fun B => LftVar.sanitize_open B hβ
  induction τ using Ty.induct with
  | lit | var | symbolic => intro B; simp only [Ty.open, Ty.sanitize]
  | tuple τs ih => intro B; simp only [Ty.open, Ty.sanitize, hlist τs B ih]
  | mutBorrow α p c ihp ihc =>
      intro B; simp only [Ty.open, Ty.sanitize, hα, ihp B, ihc B]
  | shrBorrow α τ ih => intro B; simp only [Ty.open, Ty.sanitize, hα, ih B]
  | mutLoan α τ ih => intro B; simp only [Ty.open, Ty.sanitize, hα, ih B]
  | shrLoan α τ ih => intro B; simp only [Ty.open, Ty.sanitize, hα, ih B]
  | resLoan α p c β f ihp ihc ihf =>
      intro B; simp only [Ty.open, Ty.sanitize, hα, ihp B, ihc B, ihf B]
  | resBorrow α p β f ihp ihf =>
      intro B; simp only [Ty.open, Ty.sanitize, hα, ihp B, ihf B]
  | box τ ih => intro B; simp only [Ty.open, Ty.sanitize, ih B]
  | adt T αs τs ih =>
      intro B
      simp only [Ty.open, Ty.sanitize, hlist τs B ih, List.map_map,
        Function.comp_def, hα]
  | cons T k τs υs ihτ ihυ =>
      intro B; simp only [Ty.open, Ty.sanitize, hlist τs B ihτ, hlist υs B ihυ]
  | bot τ ih => intro B; simp only [Ty.open, Ty.sanitize, ih B]
  | fnPtr k C τs τ ihs ih =>
      intro B
      have h₁ := hlist τs (k :: B) ihs
      have h₂ := ih (k :: B)
      simp only [List.length_cons, List.cons_append] at h₁ h₂
      simp only [Ty.open, Ty.sanitize, h₁, h₂, LftVarConstraint.sanitize_eq_map,
        LftVarConstraint.open, List.map_map, Function.comp_def]
      congr 2
      funext c
      have e₁ := hα (k :: B) c.shorter
      have e₂ := hα (k :: B) c.longer
      simp only [List.length_cons, List.cons_append] at e₁ e₂
      rw [e₁, e₂]
  | ifThenElse s τ₀ τ₁ ih₀ ih₁ =>
      intro B; simp only [Ty.open, Ty.sanitize, ih₀ B, ih₁ B]
  | variants T τs V ihτ ihV =>
      intro B
      rw [Ty.open_variants, Ty.sanitize_variants, Ty.sanitize_variants, Ty.open_variants,
        hlist τs B ihτ, Variants.map_optMap_comm fun υs hυs => hlist υs B (ihV υs hυs)]

theorem Ty.sanitize_openBody {n : Nat} {βs : List (Option Lifetime)}
    (hβ : βs.length = n) (τ : Ty) :
    (τ.open βs).sanitize [] = (τ.sanitize [n]).open βs :=
  Ty.sanitize_openLft hβ τ []

theorem LftVarConstraint.sanitize_openBody {n : Nat} {βs : List (Option Lifetime)}
    (hβ : βs.length = n) (C : List LftVarConstraint) :
    LftVarConstraint.sanitize [] (LftVarConstraint.open βs 0 C) =
      LftVarConstraint.open βs 0 (LftVarConstraint.sanitize [n] C) := by
  simp only [LftVarConstraint.sanitize_eq_map,
    LftVarConstraint.open, List.map_map, Function.comp_def]
  refine List.map_congr_left (fun c _ => ?_)
  have e := LftVar.sanitize_open [] hβ
  simp only [List.length_nil, List.nil_append] at e
  rw [e, e]

/-- Sanitizing leaves constraints whose opening is closed unchanged, once
    opened. -/
theorem LftVarConstraint.openBody_sanitize_of_closed {n : Nat} {βs : List (Option Lifetime)}
    (hβ : βs.length = n) {C : List LftVarConstraint}
    (h : LftVarConstraint.Closed (LftVarConstraint.open βs 0 C)) :
    LftVarConstraint.open βs 0 (LftVarConstraint.sanitize [n] C) =
      LftVarConstraint.open βs 0 C := by
  rw [← LftVarConstraint.sanitize_openBody hβ, LftVarConstraint.sanitize_of_LC h]

theorem LftVarConstraint.openFree_sanitize_of_closed {n : Nat} {βs : List (Option Lifetime)}
    (hβ : βs.length = n) {C : List LftVarConstraint}
    (h : LftVarConstraint.Closed (LftVarConstraint.open βs 0 C)) :
    LftVarConstraint.openFree βs (LftVarConstraint.sanitize [n] C) =
      LftVarConstraint.openFree βs C := by
  simp only [LftVarConstraint.openFree, LftVarConstraint.openBody_sanitize_of_closed hβ h]

/-! ### Instantiation -/

private theorem TypeDecl.tyArg_map_sanitize {T_d : TypeDecl} {τs : List Ty}
    {e : Ty → Ty} {a : String} :
    T_d.tyArg (τs.map e) a = (T_d.tyArg τs a).map e := by
  cases h : T_d.typeVars.findIdx? (fun b => b.name = a) with
  | none => simp [TypeDecl.tyArg, h]
  | some j => simp [TypeDecl.tyArg, h, List.getElem?_map]

theorem LftVar.sanitize_substLftVar {T_d : TypeDecl} {A : List Nat}
    {αs : List (Option LftVar)} {α : Option LftVar} (h : LftVar.ClosedIn A α) :
    LftVar.sanitize A (T_d.substLftVar αs α) =
      T_d.substLftVar (αs.map (LftVar.sanitize A)) α := by
  rcases α with _ | ⟨γ⟩ | b
  · rfl
  · exact TypeDecl.lftArg_map rfl
  · exact LftVar.sanitize_of_LC h

/-- A type closed under no binder is closed under any binders. -/
theorem Ty.closedIn_of_closed {τ : Ty} (h : τ.Closed) : ∀ A : List Nat, τ.ClosedIn A := by
  intro A
  induction A using List.reverseRecOn with
  | nil => exact h
  | append_singleton B m ih =>
      have hlc := Ty.LC_shiftLft τ B B.length m ih
      rwa [Ty.shiftLft_of_LC τ B B.length ih (Nat.le_refl _),
        List.insertIdx_length_self] at hlc

/-- `Ty.sanitize_substDecl` for a type closed under the binders `A`. -/
private theorem Ty.sanitize_substDecl_gen (T_d : TypeDecl) (f : Ty) :
    ∀ (A : List Nat) (αs : List (Option LftVar)) (τs : List Ty), f.ClosedIn A →
      (f.substDecl T_d αs τs).sanitize A =
        f.substDecl T_d (αs.map (LftVar.sanitize A)) (τs.map (Ty.sanitize A)) := by
  have hlist : ∀ (fs : List Ty) (A : List Nat) (αs : List (Option LftVar))
      (τs : List Ty),
      (∀ f ∈ fs, ∀ (A : List Nat) (αs : List (Option LftVar)) (τs : List Ty), f.ClosedIn A →
        (f.substDecl T_d αs τs).sanitize A =
          f.substDecl T_d (αs.map (LftVar.sanitize A)) (τs.map (Ty.sanitize A))) →
      Tys.ClosedIn A fs →
      (fs.map (Ty.substDecl T_d αs τs)).map (Ty.sanitize A) =
        fs.map (Ty.substDecl T_d (αs.map (LftVar.sanitize A)) (τs.map (Ty.sanitize A))) := by
    intro fs A αs τs ih h
    rw [Tys.LC_iff] at h
    simp only [List.map_map]
    exact List.map_congr_left (fun f hf => ih f hf A αs τs (h f hf))
  have hl := fun {A αs α} (h : LftVar.ClosedIn A α) =>
    LftVar.sanitize_substLftVar (T_d := T_d) (αs := αs) h
  induction f using Ty.induct with
  | lit | symbolic => intro A αs τs _; simp only [Ty.substDecl, Ty.sanitize]
  | var a =>
      intro A αs τs _
      simp only [Ty.substDecl, TypeDecl.tyArg_map_sanitize]
      cases T_d.tyArg τs a with
      | none => simp only [Option.getD_none, Option.map_none, Ty.sanitize]
      | some τ => simp only [Option.getD_some, Option.map_some]
  | tuple fs ih =>
      intro A αs τs h
      simp only [Ty.substDecl, Ty.sanitize, hlist fs A αs τs ih h]
  | mutBorrow α p c ihp ihc =>
      intro A αs τs h
      simp only [Ty.substDecl, Ty.sanitize, hl h.1, ihp A αs τs h.2.1,
        ihc A αs τs h.2.2]
  | shrBorrow α τ ih =>
      intro A αs τs h
      simp only [Ty.substDecl, Ty.sanitize, hl h.1, ih A αs τs h.2]
  | mutLoan α τ ih =>
      intro A αs τs h
      simp only [Ty.substDecl, Ty.sanitize, hl h.1, ih A αs τs h.2]
  | shrLoan α τ ih =>
      intro A αs τs h
      simp only [Ty.substDecl, Ty.sanitize, hl h.1, ih A αs τs h.2]
  | resLoan α p c β f ihp ihc ihf =>
      intro A αs τs h
      simp only [Ty.substDecl, Ty.sanitize, hl h.1, ihp A αs τs h.2.1,
        ihc A αs τs h.2.2.1, hl h.2.2.2.1, ihf A αs τs h.2.2.2.2]
  | resBorrow α p β f ihp ihf =>
      intro A αs τs h
      simp only [Ty.substDecl, Ty.sanitize, hl h.1, ihp A αs τs h.2.1, hl h.2.2.1,
        ihf A αs τs h.2.2.2]
  | box τ ih =>
      intro A αs τs h
      simp only [Ty.substDecl, Ty.sanitize, ih A αs τs h]
  | adt U βs fs ih =>
      intro A αs τs h
      simp only [Ty.substDecl, Ty.sanitize, hlist fs A αs τs ih h.2, List.map_map,
        Function.comp_def]
      congr 1
      exact List.map_congr_left (fun β hβ => hl (h.1 β hβ))
  | cons U k fs gs ihf ihg =>
      intro A αs τs h
      simp only [Ty.substDecl, Ty.sanitize, hlist fs A αs τs ihf h.1,
        hlist gs A αs τs ihg h.2]
  | bot τ ih =>
      intro A αs τs h
      simp only [Ty.substDecl, Ty.sanitize, ih A αs τs h]
  | fnPtr n C fs τ ihs ih =>
      intro A αs τs h
      have hαs : (αs.map (·.map (LftVar.shift 0))).map (LftVar.sanitize (n :: A)) =
          (αs.map (LftVar.sanitize A)).map (·.map (LftVar.shift 0)) := by
        simp only [List.map_map]
        refine List.map_congr_left (fun α _ => ?_)
        exact LftVar.sanitize_shift [] A n α
      have hτs : (τs.map (Ty.shiftLft 0)).map (Ty.sanitize (n :: A)) =
          (τs.map (Ty.sanitize A)).map (Ty.shiftLft 0) := by
        simp only [List.map_map]
        refine List.map_congr_left (fun τ _ => ?_)
        exact Ty.sanitize_shiftLft A n τ []
      simp only [Ty.substDecl, Ty.sanitize, hlist fs (n :: A) _ _ ihs h.2.1,
        ih (n :: A) _ _ h.2.2, hαs, hτs, LftVarConstraint.sanitize_eq_map,
        TypeDecl.substConstraints, List.map_map, Function.comp_def]
      congr 1
      refine List.map_congr_left (fun c hc => ?_)
      rw [hl (h.1 c hc).1, hl (h.1 c hc).2, hαs, List.map_map]
      rfl
  | ifThenElse s τ₀ τ₁ ih₀ ih₁ =>
      intro A αs τs h
      simp only [Ty.substDecl, Ty.sanitize, ih₀ A αs τs h.1, ih₁ A αs τs h.2]
  | variants U gs V ihg ihV =>
      intro A αs τs h
      rw [Ty.substDecl_variants, Ty.sanitize_variants, Ty.substDecl_variants,
        hlist gs A αs τs ihg h.1, Variants.map_optMap_map]
      congr 1
      refine Variants.map_optMap_congr fun υs hυs => ?_
      rw [← List.map_map]
      exact hlist υs A αs τs (ihV υs hυs) (Variants.closedIn_iff_tys.mp h.2 υs hυs)

/-- Instantiating a locally closed declared type commutes with sanitizing. -/
theorem Ty.sanitize_substDecl (T_d : TypeDecl) (f : Ty) :
    ∀ (A : List Nat) (αs : List (Option LftVar)) (τs : List Ty), f.Closed →
      (f.substDecl T_d αs τs).sanitize A =
        f.substDecl T_d (αs.map (LftVar.sanitize A)) (τs.map (Ty.sanitize A)) :=
  fun A αs τs h => Ty.sanitize_substDecl_gen T_d f A αs τs (Ty.closedIn_of_closed h A)

/-- The fields of a well-formed declaration are locally closed. -/
private theorem TypeDecl.ctor_fields_LC' {D : DeclCtx} (hD : D.WellFormed)
    {T : String} {T_d : TypeDecl} (hd : D.HasTypeDecl T T_d) (n : Nat)
    {f : Ty} (hf : f ∈ (T_d.ctor n).types) : f.ClosedIn [] := by
  have hctor : T_d.ctor n ∈ T_d.constructors := by
    simp only [TypeDecl.ctor] at hf ⊢
    cases hn : T_d.constructors[n]? with
    | none => rw [hn] at hf; simp at hf
    | some Ctor => simpa using List.mem_of_getElem? hn
  obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hf
  exact ((hD.typeDecl hd).2.1.types hctor i hi).closed

/-- The field types of a declared constructor commute with sanitizing. -/
theorem TypeDecl.sanitize_fieldTypes {D : DeclCtx} (hD : D.WellFormed) {T : String}
    {T_d : TypeDecl} (hd : D.HasTypeDecl T T_d) (n : Nat) (αs : List (Option Lifetime))
    (τs : List Ty) :
    (T_d.fieldTypes n αs τs).map (Ty.sanitize []) =
      T_d.fieldTypes n αs (τs.map (Ty.sanitize [])) := by
  simp only [TypeDecl.fieldTypes_eq_substDecl, List.map_map]
  refine List.map_congr_left (fun f hf => ?_)
  simp only [Function.comp_apply]
  rw [Ty.sanitize_substDecl T_d f [] (αs.map LftVar.ofOpt) τs
    (TypeDecl.ctor_fields_LC' hD hd n hf), LftVar.map_sanitize_ofOpt]

/-- A declared field instantiated by `Ty.subst` commutes with sanitizing. -/
theorem TypeDecl.sanitize_subst_field {D : DeclCtx} (hD : D.WellFormed) {T : String}
    {T_d : TypeDecl} (hd : D.HasTypeDecl T T_d) {n k : Nat}
    (hk : k < (T_d.ctor n).fields.length) (αs : List (Option Lifetime)) (τs : List Ty) :
    (Ty.subst (T_d.substParams αs τs) (T_d.ctor n).fields[k]).sanitize [] =
      Ty.subst (T_d.substParams αs (τs.map (Ty.sanitize []))) (T_d.ctor n).fields[k] := by
  have hkf : k < (T_d.fieldTypes n αs τs).length := by
    simpa [TypeDecl.fieldTypes, Constructor.types] using hk
  have hkg : k < (T_d.fieldTypes n αs (τs.map (Ty.sanitize []))).length := by
    simpa [TypeDecl.fieldTypes, Constructor.types] using hk
  rw [← TypeDecl.getElem_fieldTypes hkf hk, ← TypeDecl.getElem_fieldTypes hkg hk]
  simp only [← TypeDecl.sanitize_fieldTypes hD hd, List.getElem_map]

/-! ### Well-formedness and compatibility -/

/-- Sanitizing both sides preserves compatibility. -/
theorem Compat.sanitize_nil {D : DeclCtx} (hD : D.WellFormed) {τ τ' : Ty}
    (h : Compat D τ τ') : Compat D (τ.sanitize []) (τ'.sanitize []) := by
  induction h with
  | refl he => subst he; exact .refl
  | symm _ ih => exact ih.symm
  | trans _ _ ih₁ ih₂ => exact ih₁.trans ih₂
  | tuple h₀ h₁ hlen _ ih =>
      subst h₀ h₁
      simp only [Ty.sanitize]
      exact .tuple rfl rfl (by simpa using hlen) (fun i hi => by
        simp only [List.getElem_map]; exact ih i (by simpa using hi))
  | literalValue h₀ h₁ =>
      subst h₀ h₁
      simp only [Ty.sanitize, Literal.Val.toType]
      exact .literalValue rfl rfl
  | mutBorrow h₀ h₁ _ _ ih₁ ih₂ =>
      subst h₀ h₁
      simp only [Ty.sanitize, LftVar.sanitize_bind_free]
      exact .mutBorrow rfl rfl ih₁ ih₂
  | shrBorrow h₀ h₁ _ ih =>
      subst h₀ h₁
      simp only [Ty.sanitize, LftVar.sanitize_bind_free]
      exact .shrBorrow rfl rfl ih
  | box h₀ h₁ _ ih =>
      subst h₀ h₁
      simp only [Ty.sanitize]
      exact .box rfl rfl ih
  | mutLoan h₀ _ ih =>
      subst h₀
      simp only [Ty.sanitize, LftVar.sanitize_bind_free]
      exact .mutLoan rfl ih
  | shrLoan h₀ _ ih =>
      subst h₀
      simp only [Ty.sanitize, LftVar.sanitize_bind_free]
      exact .shrLoan rfl ih
  | resBorrow h₀ _ ih =>
      subst h₀
      simp only [Ty.sanitize, LftVar.sanitize_bind_free] at ih ⊢
      exact .resBorrow rfl ih
  | resLoan h₀ _ _ _ ihpc ihcf ihc =>
      subst h₀
      simp only [Ty.sanitize, LftVar.sanitize_bind_free]
      exact .resLoan rfl ihpc ihcf ihc
  | bot h₀ _ ih =>
      subst h₀
      simp only [Ty.sanitize]
      exact .bot rfl ih
  | adt h₀ h₁ hlenα hlen _ ih =>
      subst h₀ h₁
      simp only [Ty.sanitize, LftVar.map_sanitize_ofOpt]
      exact .adt rfl rfl hlenα (by simpa using hlen) (fun j hj => by
        simp only [List.getElem_map]; exact ih j (by simpa using hj))
  | consAdt h₀ h₁ hd hlenα hlenτ _ hn hτf hlenυ _ ihτ ihυ harity =>
      subst h₀ h₁ hτf
      simp only [Ty.sanitize, LftVar.map_sanitize_ofOpt]
      refine .consAdtOld rfl rfl hd hlenα (by simpa using hlenτ) (fun j hj => by
          simp only [List.getElem_map]; exact ihτ j (by simpa using hj)) hn
        (TypeDecl.sanitize_fieldTypes hD hd _ _ _).symm (by simpa using hlenυ) (fun k hk => ?_)
          (by simpa using harity)
      simp only [List.getElem_map]
      exact ihυ k (by simpa using hk)
  | @fnPtr _ _ n n' C C' τs τs' τ τ' γs γs' h₀ h₁ hγ hγ' hlen hC hC' _ _ ihs ih =>
      subst h₀ h₁
      have hγl : (γs.map some).length = n := by simpa using hγ
      have hγl' : (γs'.map some).length = n' := by simpa using hγ'
      simp only [Ty.sanitize]
      refine .fnPtr rfl rfl hγ hγ' (by simpa using hlen)
        (by rw [LftVarConstraint.openBody_sanitize_of_closed hγl hC]; exact hC)
        (by rw [LftVarConstraint.openBody_sanitize_of_closed hγl' hC']; exact hC')
        (fun k hk => ?_) ?_
      · simp only [List.getElem_map, ← Ty.sanitize_openBody hγl, ← Ty.sanitize_openBody hγl']
        exact ihs k (by simpa using hk)
      · rw [← Ty.sanitize_openBody hγl, ← Ty.sanitize_openBody hγl']
        exact ih
  | symbolic h₀ _ ih =>
      subst h₀
      simp only [Ty.sanitize] at ih ⊢
      exact .symbolic rfl ih
  | ifThenElse h₀ _ _ ih₀ ih₁ =>
      subst h₀
      simp only [Ty.sanitize]
      exact .ifThenElse rfl ih₀ ih₁
  | @variantsAdt _ _ T T_d αs' τs τs' V σ h₀ h₁ hd hlenα hlenτ harity _ hV hne hσ hlenυ _ ihτ ihυ =>
      subst h₀ h₁ hσ
      rw [Ty.sanitize_variants]
      simp only [Ty.sanitize, LftVar.map_sanitize_ofOpt]
      refine .variantsAdt rfl rfl hd hlenα (by simpa using hlenτ) (by simpa using harity)
        (fun j hj => ?_) (by simpa using hV)
        (Variants.exists_ne_none_map_optMap hne) rfl (fun n υs h => ?_) (fun n υs h k hk hk' => ?_)
      · simp only [List.getElem_map]
        exact ihτ j (by simpa using hj)
      · obtain ⟨υs₀, h₀', rfl⟩ := Variants.lookup_map_optMap_eq_some.mp h
        simpa using hlenυ n υs₀ h₀'
      · obtain ⟨υs₀, h₀', rfl⟩ := Variants.lookup_map_optMap_eq_some.mp h
        rw [List.length_map] at hk
        rw [← TypeDecl.sanitize_subst_field hD hd hk', List.getElem_map]
        exact ihυ n υs₀ h₀' k hk hk'


/-- Sanitizing preserves well-formedness. -/
theorem Ty.WellFormedL.sanitize {D : DeclCtx} (hD : D.WellFormed) {Δ : TyVarCtx} :
    ∀ (τ : Ty), τ.WellFormedL D Δ → (τ.sanitize []).WellFormedL D Δ := by
  intro τ
  induction τ using Ty.induct_open with
  | lit => intro h; simpa only [Ty.sanitize] using h
  | var => intro h; simpa only [Ty.sanitize] using h
  | symbolic => intro h; simpa only [Ty.sanitize] using h
  | tuple τs ih =>
      intro h
      rw [Ty.WellFormedL.tuple_iff] at h
      simp only [Ty.sanitize, Ty.WellFormedL.tuple_iff, List.mem_map]
      rintro _ ⟨τ, hτ, rfl⟩
      exact ih τ hτ (h τ hτ)
  | mutBorrow α τ_p τ_c ihp ihc =>
      intro h
      rw [Ty.WellFormedL.mutBorrow_iff] at h
      simp only [Ty.sanitize, Ty.WellFormedL.mutBorrow_iff]
      exact ⟨Compat.sanitize_nil hD h.1, ihp h.2.1, ihc h.2.2⟩
  | shrBorrow α τ ih =>
      intro h
      simp only [Ty.sanitize, Ty.WellFormedL.shrBorrow_iff] at h ⊢
      exact ih h
  | mutLoan α τ ih =>
      intro h
      simp only [Ty.sanitize, Ty.WellFormedL.mutLoan_iff] at h ⊢
      exact ih h
  | shrLoan α τ ih =>
      intro h
      simp only [Ty.sanitize, Ty.WellFormedL.shrLoan_iff] at h ⊢
      exact ih h
  | resBorrow α τ_p β τ_f ihp ihf =>
      intro h
      rw [Ty.WellFormedL.resBorrow_iff] at h
      simp only [Ty.sanitize, Ty.WellFormedL.resBorrow_iff]
      exact ⟨Compat.sanitize_nil hD h.1, ihp h.2.1, ihf h.2.2⟩
  | resLoan α τ_p τ_c β τ_f ihp ihc ihf =>
      intro h
      rw [Ty.WellFormedL.resLoan_iff] at h
      simp only [Ty.sanitize, Ty.WellFormedL.resLoan_iff]
      exact ⟨Compat.sanitize_nil hD h.1, Compat.sanitize_nil hD h.2.1, ihp h.2.2.1,
        ihc h.2.2.2.1, ihf h.2.2.2.2⟩
  | box τ ih =>
      intro h
      simp only [Ty.sanitize, Ty.WellFormedL.box_iff] at h ⊢
      exact ih h
  | bot τ ih =>
      intro h
      simp only [Ty.sanitize, Ty.WellFormedL.bot_iff] at h ⊢
      exact ih h
  | ifThenElse s τ₀ τ₁ ih₀ ih₁ =>
      intro h
      rw [Ty.WellFormedL.ifThenElse_iff] at h
      simp only [Ty.sanitize, Ty.WellFormedL.ifThenElse_iff]
      exact ⟨Compat.sanitize_nil hD h.1, ih₀ h.2.1, ih₁ h.2.2⟩
  | adt T αs τs ih =>
      intro h
      rw [Ty.WellFormedL.adt_iff] at h
      simp only [Ty.sanitize]
      rw [Ty.WellFormedL.adt_iff]
      refine ⟨by simpa only [List.length_map] using h.1, ?_⟩
      simp only [List.mem_map]
      rintro _ ⟨τ, hτ, rfl⟩
      exact ih τ hτ (h.2 τ hτ)
  | cons T m τs υs ihτ ihυ =>
      intro h
      rw [Ty.WellFormedL.cons_iff] at h
      obtain ⟨hτs, ⟨T_d, hd, hlenτ, hm, hlen, hcomp⟩, hυs⟩ := h
      simp only [Ty.sanitize]
      have hf := TypeDecl.sanitize_fieldTypes hD hd m
        (List.replicate T_d.lifetimes.length none) τs
      rw [Ty.WellFormedL.cons_iff]
      refine ⟨?_, ⟨T_d, hd, by simpa using hlenτ, hm, ?_, ?_⟩, ?_⟩
      · simp only [List.mem_map]
        rintro _ ⟨τ, hτ, rfl⟩
        exact ihτ τ hτ (hτs τ hτ)
      · rw [← hf]; simpa using hlen
      · intro k hk hk'
        have hk₀ : k < (T_d.fieldTypes m (List.replicate T_d.lifetimes.length none) τs).length := by
          rw [← hf] at hk; simpa using hk
        simp only [← hf, List.getElem_map]
        exact Compat.sanitize_nil hD (hcomp k hk₀ (by simpa using hk'))
      · simp only [List.mem_map]
        rintro _ ⟨υ, hυ, rfl⟩
        exact ihυ υ hυ (hυs υ hυ)
  | fnPtr n C τs τ _ _ ihopen =>
      intro h
      rw [Ty.WellFormedL.fnPtr_iff] at h
      obtain ⟨βs, hlen, hC, hτs, hτ⟩ := h
      have hlen' : (βs.map some).length = n := by simp [hlen]
      simp only [Ty.sanitize]
      rw [Ty.WellFormedL.fnPtr_iff]
      refine ⟨βs, hlen, by rw [LftVarConstraint.openBody_sanitize_of_closed hlen' hC]; exact hC,
        ?_, ?_⟩
      · simp only [List.mem_map]
        rintro _ ⟨τ', hτ', rfl⟩
        rw [← Ty.sanitize_openBody hlen']
        exact (ihopen 0 (βs.map some)).1 τ' hτ' (hτs τ' hτ')
      · rw [← Ty.sanitize_openBody hlen']
        exact (ihopen 0 (βs.map some)).2 hτ
  | variants T τs V ihτ ihV =>
      intro h
      obtain ⟨hτs, ⟨T_d, hd, hlenτ, hV, hne, hlen, hcomp⟩, hυs⟩ := Ty.WellFormedL.variants_iff.mp h
      rw [Ty.sanitize_variants, Ty.WellFormedL.variants_iff]
      refine ⟨?_, ⟨T_d, hd, by simpa using hlenτ, by simpa using hV,
        Variants.exists_ne_none_map_optMap hne, fun n υs h => ?_,
        fun n υs h k hk hk' => ?_⟩, ?_⟩
      · simp only [List.mem_map]
        rintro _ ⟨τ, hτ, rfl⟩
        exact ihτ τ hτ (hτs τ hτ)
      · obtain ⟨υs₀, h₀, rfl⟩ := Variants.lookup_map_optMap_eq_some.mp h
        simpa using hlen n υs₀ h₀
      · obtain ⟨υs₀, h₀, rfl⟩ := Variants.lookup_map_optMap_eq_some.mp h
        rw [List.length_map] at hk
        rw [← TypeDecl.sanitize_subst_field hD hd hk', List.getElem_map]
        exact Compat.sanitize_nil hD (hcomp n υs₀ h₀ k hk hk')
      · intro υs' hυs' υ' hυ'
        obtain ⟨υs, h₀, rfl⟩ := Variants.some_mem_map_optMap.mp hυs'
        obtain ⟨υ, hυ, rfl⟩ := List.mem_map.mp hυ'
        exact ihV υs h₀ υ hυ (hυs υs h₀ υ hυ)

/-- A closed value is compatible with its sanitized form, which is itself.
    (For a value with a dangling bound lifetime this fails: the rules of `Compat`
    only relate free lifetimes, `Compat-Refl` aside.) -/
theorem Ty.compat_sanitize {D : DeclCtx} {τ : Ty} (hc : τ.Closed) (A : List Nat) :
    Compat D τ (τ.sanitize A) := by
  rw [Ty.sanitize_of_LC τ A (Ty.closedIn_of_closed hc A)]
  exact .refl

/-- A closed value is layout-equivalent to its sanitized form, which is itself. -/
theorem Ty.layoutEquivalent_sanitize {D : DeclCtx} (τ : Ty) (A : List Nat)
    (hc : τ.Closed) : Ty.LayoutEquivalent D τ (τ.sanitize A) := by
  rw [Ty.sanitize_of_LC τ A (Ty.closedIn_of_closed hc A)]
  exact .refl rfl

/-! ### Contexts -/

/-- Sanitizing does not change the free lifetime. -/
theorem LftVar.toFree?_sanitize (A : List Nat) (α : Option LftVar) :
    LftVar.toFree? (LftVar.sanitize A α) = LftVar.toFree? α := by
  rcases α with _ | ⟨α⟩ | ⟨d, i⟩
  · rfl
  · rfl
  · simp only [LftVar.sanitize]
    cases A[d]? with
    | none => rfl
    | some m =>
        by_cases h : i < m
        · simp only [if_pos h]
        · simp only [if_neg h]; rfl

theorem LftVar.freeLifetimes_sanitize (A : List Nat) (α : Option LftVar) :
    LftVar.freeLifetimes (LftVar.sanitize A α) = LftVar.freeLifetimes α := by
  simp only [LftVar.freeLifetimes, LftVar.toFree?_sanitize]

theorem LftVarConstraint.lifetimes_sanitize (A : List Nat) (C : List LftVarConstraint) :
    LftVarConstraint.lifetimes (LftVarConstraint.sanitize A C) = LftVarConstraint.lifetimes C := by
  simp only [LftVarConstraint.lifetimes, LftVarConstraint.sanitize, List.foldl_map,
    LftVar.freeLifetimes_sanitize]

/-- Sanitizing does not change the free lifetimes of a value. -/
theorem Ty.lifetimes_sanitize (τ : Ty) :
    ∀ A, (τ.sanitize A).lifetimes = τ.lifetimes := by
  have hlist : ∀ (τs : List Ty) (A : List Nat),
      (∀ τ ∈ τs, (τ.sanitize A).lifetimes = τ.lifetimes) →
      (τs.map (Ty.sanitize A)).foldl (fun acc τ => acc ∪ τ.lifetimes) ∅ =
        τs.foldl (fun acc τ => acc ∪ τ.lifetimes) ∅ := by
    intro τs A ih
    rw [List.foldl_map]
    exact List.foldl_ext _ _ _ (fun acc τ hτ => by rw [ih τ hτ])
  induction τ using Ty.induct with
  | lit => intro A; simp only [Ty.sanitize]
  | var => intro A; simp only [Ty.sanitize]
  | symbolic => intro A; simp only [Ty.sanitize]
  | tuple vs ih =>
      intro A; simp only [Ty.sanitize, Ty.lifetimes, hlist vs A (fun v hv => ih v hv A)]
  | mutBorrow α p q ihp ihq =>
      intro A
      simp only [Ty.sanitize, Ty.lifetimes, ihp A, ihq A, LftVar.freeLifetimes_sanitize]
  | shrBorrow α v ih =>
      intro A; simp only [Ty.sanitize, Ty.lifetimes, ih A, LftVar.freeLifetimes_sanitize]
  | mutLoan α v ih =>
      intro A; simp only [Ty.sanitize, Ty.lifetimes, ih A, LftVar.freeLifetimes_sanitize]
  | shrLoan α v ih =>
      intro A; simp only [Ty.sanitize, Ty.lifetimes, ih A, LftVar.freeLifetimes_sanitize]
  | resBorrow α p β f ihp ihf =>
      intro A
      simp only [Ty.sanitize, Ty.lifetimes, ihp A, ihf A, LftVar.freeLifetimes_sanitize]
  | resLoan α p q β f ihp ihq ihf =>
      intro A
      simp only [Ty.sanitize, Ty.lifetimes, ihp A, ihq A, ihf A,
        LftVar.freeLifetimes_sanitize]
  | box v ih => intro A; simp only [Ty.sanitize, Ty.lifetimes, ih A]
  | adt T αs vs ih =>
      intro A
      simp only [Ty.sanitize, Ty.lifetimes, hlist vs A (fun v hv => ih v hv A),
        List.flatMap_map, LftVar.toFree?_sanitize]
  | cons T n ts vs _ ihv =>
      intro A
      simp only [Ty.sanitize, Ty.lifetimes, hlist vs A (fun v hv => ihv v hv A)]
  | bot v _ => intro A; simp only [Ty.sanitize, Ty.lifetimes]
  | fnPtr n C τs τ ihs ih =>
      intro A
      simp only [Ty.sanitize, Ty.lifetimes,
        hlist τs (n :: A) (fun v hv => ihs v hv (n :: A)), ih (n :: A),
        LftVarConstraint.lifetimes_sanitize]
  | ifThenElse s a b iha ihb =>
      intro A; simp only [Ty.sanitize, Ty.lifetimes, iha A, ihb A]
  | variants T τs V _ ihV =>
      intro A
      ext x
      rw [Ty.sanitize_variants, Ty.mem_lifetimes_variants, Ty.mem_lifetimes_variants]
      constructor
      · rintro ⟨υs', hυs', υ', hυ', hx⟩
        obtain ⟨υs, h₀, rfl⟩ := Variants.some_mem_map_optMap.mp hυs'
        obtain ⟨υ, hυ, rfl⟩ := List.mem_map.mp hυ'
        exact ⟨υs, h₀, υ, hυ, by rwa [ihV υs h₀ υ hυ A] at hx⟩
      · rintro ⟨υs, h₀, υ, hυ, hx⟩
        exact ⟨_, Variants.some_mem_map_optMap.mpr ⟨υs, h₀, rfl⟩, _, List.mem_map_of_mem hυ,
          by rwa [ihV υs h₀ υ hυ A]⟩

/-! ### Sanitizing preserves subtyping -/

/-- Compatibility survives sanitizing both sides. -/
theorem Compat.sanitize {D : DeclCtx} (hD : D.WellFormed) {τ τ' : Ty}
    (h : Compat D τ τ') :
    Compat D (τ.sanitize []) (τ'.sanitize []) :=
  Compat.sanitize_nil hD h

end BorrowCheck.BC

end
