/-
  BorrowCheck.BC.Proofs.HR.ClosingFill — `Ty.sanitize` with an arbitrary filler.

  `Ty.sanitizeW δ A τ` is `Ty.sanitize A τ` (`HR.Closing`) with every dangling bound
  lifetime replaced by the optional free lifetime `δ` instead of `∅`. The subtyping
  judgements are preserved for every filler (`subtypeBlock_sanitizeW`): dangling bound
  lifetimes never meet a lifetime-comparing premise. The function-pointer cases need the
  generality: under `replace_dead(Γ, γ, ·)` the filler `∅` becomes `γ`. `subtypeBlock_sanitize`
  is the instance `δ = ∅`. Proof-only.
-/
module

public import BorrowCheck.BC.Proofs.HR.Closing
public import BorrowCheck.BC.Proofs.FnPtrOpen
public import BorrowCheck.BC.Proofs.SubstDeclSyntax
public import BorrowCheck.BC.Proofs.SubstDead
public import BorrowCheck.BC.Proofs.OpenMap

@[expose] public section

namespace BorrowCheck.BC

variable {δ : Option Lifetime}

/-- Replace a bound lifetime that does not refer to an enclosing binder by `δ`.
    Proof-only. -/
def LftVar.sanitizeW (δ : Option Lifetime) (A : List Nat) : Option LftVar → Option LftVar
  | some (.bound ⟨d, i⟩) =>
      match A[d]? with
      | some m => if i < m then some (.bound ⟨d, i⟩) else LftVar.ofOpt δ
      | none => LftVar.ofOpt δ
  | α => α

/-- `LftVar.sanitizeW δ` on both ends of every constraint. Proof-only. -/
def LftVarConstraint.sanitizeW (δ : Option Lifetime) (A : List Nat) (C : List LftVarConstraint) :
    List LftVarConstraint :=
  C.map (fun c => ⟨LftVar.sanitizeW δ A c.shorter, LftVar.sanitizeW δ A c.longer⟩)

/-- Replace every dangling bound lifetime of a value by `δ`. Proof-only. -/
def Ty.sanitizeW (δ : Option Lifetime) (A : List Nat) : Ty → Ty
  | .lit τ => .lit τ
  | .var a => .var a
  | .tuple τs => .tuple (τs.map (sanitizeW δ A))
  | .mutBorrow α τ_p τ_c =>
      .mutBorrow (LftVar.sanitizeW δ A α) (sanitizeW δ A τ_p) (sanitizeW δ A τ_c)
  | .shrBorrow α τ => .shrBorrow (LftVar.sanitizeW δ A α) (sanitizeW δ A τ)
  | .mutLoan α τ => .mutLoan (LftVar.sanitizeW δ A α) (sanitizeW δ A τ)
  | .shrLoan α τ => .shrLoan (LftVar.sanitizeW δ A α) (sanitizeW δ A τ)
  | .resBorrow α τ_p β τ_f =>
      .resBorrow (LftVar.sanitizeW δ A α) (sanitizeW δ A τ_p) (LftVar.sanitizeW δ A β) (sanitizeW δ A τ_f)
  | .resLoan α τ_p τ_c β τ_f =>
      .resLoan (LftVar.sanitizeW δ A α) (sanitizeW δ A τ_p) (sanitizeW δ A τ_c)
        (LftVar.sanitizeW δ A β) (sanitizeW δ A τ_f)
  | .box τ => .box (sanitizeW δ A τ)
  | .adt T αs τs => .adt T (αs.map (LftVar.sanitizeW δ A)) (τs.map (sanitizeW δ A))
  | .cons T n τs υs => .cons T n (τs.map (sanitizeW δ A)) (υs.map (sanitizeW δ A))
  | .bot τ => .bot (sanitizeW δ A τ)
  | .fnPtr n C τs τ =>
      .fnPtr n (LftVarConstraint.sanitizeW δ (n :: A) C)
        (τs.map (sanitizeW δ (n :: A))) (sanitizeW δ (n :: A) τ)
  | .symbolic s τ => .symbolic s τ
  | .ifThenElse s τ₀ τ₁ => .ifThenElse s (sanitizeW δ A τ₀) (sanitizeW δ A τ₁)
  | .variants T τs V =>
      .variants T (τs.map (sanitizeW δ A)) (V.map fun υs? => match _ : υs? with
        | none => none
        | some υs => some (υs.map (sanitizeW δ A)))

theorem Ty.sanitizeW_variants (A : List Nat) (T : String) (τs : List Ty)
    (V : List (Option (List Ty))) :
    (Ty.variants T τs V).sanitizeW δ A =
      .variants T (τs.map (Ty.sanitizeW δ A)) (V.map (Option.map (List.map
          (Ty.sanitizeW δ A)))) := by
  simp only [Ty.sanitizeW, Ty.variants.injEq, true_and]
  congr 1
  funext υs?
  cases υs? with
  | none => rfl
  | some υs => rfl

/-! ### Lifetimes -/

theorem LftVar.closedIn_sanitizeW (A : List Nat) (α : Option LftVar) :
    LftVar.ClosedIn A (LftVar.sanitizeW δ A α) := by
  rcases α with _ | ⟨α⟩ | ⟨d, i⟩
  · trivial
  · trivial
  · simp only [LftVar.sanitizeW]
    cases h : A[d]? with
    | none => exact LftVar.closedIn_ofOpt A δ
    | some m =>
        simp only
        split
        · rename_i hi
          exact (LftVar.LC_bound_iff A ⟨d, i⟩).mpr ⟨m, h, hi⟩
        · exact LftVar.closedIn_ofOpt A δ

theorem LftVar.sanitizeW_of_LC {A : List Nat} {α : Option LftVar} (h : LftVar.ClosedIn A α) :
    LftVar.sanitizeW δ A α = α := by
  rcases α with _ | ⟨α⟩ | ⟨d, i⟩
  · rfl
  · rfl
  · obtain ⟨m, hm, hi⟩ := (LftVar.LC_bound_iff A ⟨d, i⟩).mp h
    simp only [LftVar.sanitizeW, hm]
    simp [hi]

@[simp] theorem LftVar.sanitizeW_none (A : List Nat) : LftVar.sanitizeW δ A none = none := rfl

@[simp] theorem LftVar.sanitizeW_free (A : List Nat) (γ : Lifetime) :
    LftVar.sanitizeW δ A (some (.free γ)) = some (.free γ) := rfl

theorem LftVar.sanitizeW_nil_ne_bound (α : Option LftVar) (b : BoundLft) :
    LftVar.sanitizeW δ [] α ≠ some (.bound b) := by
  rcases α with _ | ⟨α⟩ | ⟨d, i⟩
  · simp
  · simp
  · cases δ <;> simp [LftVar.sanitizeW, LftVar.ofOpt]

theorem LftVar.sanitizeW_nil_bound (b : BoundLft) :
    LftVar.sanitizeW δ [] (some (.bound b)) = LftVar.ofOpt δ := by
  rcases b with ⟨d, i⟩
  simp [LftVar.sanitizeW]

/-- Sanitizing does not change an optional free lifetime. -/
@[simp] theorem LftVar.sanitizeW_ofOpt (A : List Nat) (a : Option Lifetime) :
    LftVar.sanitizeW δ A (LftVar.ofOpt a) = LftVar.ofOpt a := by
  cases a with
  | none => rfl
  | some α => rfl

@[simp] theorem LftVar.sanitizeW_bind_free (A : List Nat) (a : Option Lifetime) :
    LftVar.sanitizeW δ A (a >>= fun α => pure (LftVar.free α)) =
      (a >>= fun α => pure (LftVar.free α)) := by
  rw [LftVar.monadLift_eq_ofOpt, LftVar.sanitizeW_ofOpt]

@[simp] theorem LftVar.map_sanitizeW_ofOpt (A : List Nat) (αs : List (Option Lifetime)) :
    (αs.map LftVar.ofOpt).map (LftVar.sanitizeW δ A) = αs.map LftVar.ofOpt := by
  simp only [List.map_map, Function.comp_def, LftVar.sanitizeW_ofOpt]

/-- Sanitizing leaves constraints closed under the enclosing binders unchanged. -/
theorem LftVarConstraint.sanitizeW_of_LC {A : List Nat} {C : List LftVarConstraint}
    (h : LftVarConstraint.ClosedIn A C) : LftVarConstraint.sanitizeW δ A C = C := by
  induction C with
  | nil => rfl
  | cons c C ih =>
      have hc := h c (List.mem_cons_self ..)
      simp only [LftVarConstraint.sanitizeW, List.map_cons] at ih ⊢
      rw [ih (fun c' hc' => h c' (List.mem_cons_of_mem _ hc')),
        LftVar.sanitizeW_of_LC hc.1, LftVar.sanitizeW_of_LC hc.2]

/-- Sanitizing then shifting, or shifting then sanitizing under one more
    binder. -/
theorem LftVar.sanitizeW_shift (B A : List Nat) (m : Nat) (α : Option LftVar) :
    LftVar.sanitizeW δ (B ++ m :: A) (α.map (LftVar.shift B.length)) =
      (LftVar.sanitizeW δ (B ++ A) α).map (LftVar.shift B.length) := by
  rcases α with _ | ⟨α⟩ | ⟨d, i⟩
  · rfl
  · rfl
  · by_cases hd : B.length ≤ d
    · have h₁ : (B ++ m :: A)[d + 1]? = (B ++ A)[d]? := by
        rw [List.getElem?_append_right (by omega), List.getElem?_append_right hd]
        rw [show d + 1 - B.length = (d - B.length) + 1 by omega]
        rfl
      simp only [Option.map_some, LftVar.shift, ite_eq_left hd, LftVar.sanitizeW, h₁]
      cases (B ++ A)[d]? with
      | none => simp
      | some k =>
          simp only
          split
          · simp [LftVar.shift, hd]
          · simp
    · have hlt : d < B.length := by omega
      have h₁ : (B ++ m :: A)[d]? = (B ++ A)[d]? := by
        rw [List.getElem?_append_left hlt, List.getElem?_append_left hlt]
      simp only [Option.map_some, LftVar.shift, ite_eq_right hd, LftVar.sanitizeW, h₁]
      cases (B ++ A)[d]? with
      | none => simp
      | some k =>
          simp only
          split
          · simp [LftVar.shift, hd]
          · simp

/-- Sanitizing an opened lifetime, or opening a sanitized one. -/
theorem LftVar.sanitizeW_open (B : List Nat) {n : Nat} {βs : List (Option Lifetime)}
    (hβ : βs.length = n) (α : Option LftVar) :
    LftVar.sanitizeW δ B (α.bind (LftVar.open βs B.length)) =
      (LftVar.sanitizeW δ (B ++ [n]) α).bind (LftVar.open βs B.length) := by
  rcases α with _ | ⟨α⟩ | ⟨d, i⟩
  · rfl
  · rfl
  · rcases Nat.lt_trichotomy d B.length with hlt | heq | hgt
    · have h₁ : (B ++ [n])[d]? = B[d]? := List.getElem?_append_left hlt
      simp only [Option.bind_some, LftVar.open, ite_eq_right (Nat.ne_of_lt hlt), LftVar.sanitizeW,
        h₁]
      cases B[d]? with
      | none => simp
      | some k =>
          simp only
          split
          · simp [LftVar.open, Nat.ne_of_lt hlt]
          · simp
    · subst heq
      have h₁ : (B ++ [n])[B.length]? = some n := by simp
      simp only [Option.bind_some, LftVar.open, LftVar.sanitizeW, h₁]
      by_cases hi : i < n
      · have hβi : βs[i]? = some βs[i] := List.getElem?_eq_getElem (by omega)
        simp only [hβi, ite_eq_left hi, Option.bind_some, LftVar.open]
        rcases βs[i] with _ | β
        · rfl
        · rfl
      · have hβi : βs[i]? = none := List.getElem?_eq_none (by omega)
        simp [hβi, hi]
    · have h₁ : (B ++ [n])[d]? = none := List.getElem?_eq_none (by simp; omega)
      have h₂ : B[d]? = none := List.getElem?_eq_none (by omega)
      simp [LftVar.open, Nat.ne_of_gt hgt, LftVar.sanitizeW, h₁, h₂]

/-! ### Values -/

theorem LftVarConstraint.sanitizeW_eq_map (A : List Nat) (C : List LftVarConstraint) :
    LftVarConstraint.sanitizeW δ A C =
      C.map (fun c => ⟨LftVar.sanitizeW δ A c.shorter, LftVar.sanitizeW δ A c.longer⟩) := rfl

@[simp] theorem Ty.shape_sanitizeW (τ : Ty) : ∀ A, (τ.sanitizeW δ A).shape = τ.shape := by
  induction τ using Ty.induct with
  | lit | var | symbolic => intro A; simp only [Ty.sanitizeW]
  | tuple τs ih =>
      intro A
      simp only [Ty.sanitizeW, Ty.shape, List.map_map, Function.comp_def]
      exact congrArg Shape.tuple (List.map_congr_left (fun τ hτ => ih τ hτ A))
  | mutBorrow α p c ihp ihc => intro A; simp only [Ty.sanitizeW, Ty.shape, ihp, ihc]
  | shrBorrow α τ ih => intro A; simp only [Ty.sanitizeW, Ty.shape, ih]
  | mutLoan α τ ih => intro A; simp only [Ty.sanitizeW, Ty.shape, ih]
  | shrLoan α τ ih => intro A; simp only [Ty.sanitizeW, Ty.shape, ih]
  | resLoan α p c β f _ ihc _ => intro A; simp only [Ty.sanitizeW, Ty.shape, ihc]
  | resBorrow α p β f ihp ihf => intro A; simp only [Ty.sanitizeW, Ty.shape, ihp, ihf]
  | box τ ih => intro A; simp only [Ty.sanitizeW, Ty.shape, ih]
  | adt T αs τs ih =>
      intro A
      simp only [Ty.sanitizeW, Ty.shape, List.map_map, Function.comp_def]
      exact congrArg (Shape.adt T) (List.map_congr_left (fun τ hτ => ih τ hτ A))
  | cons T n τs υs ih _ =>
      intro A
      simp only [Ty.sanitizeW, Ty.shape, List.map_map, Function.comp_def]
      exact congrArg (Shape.adt T) (List.map_congr_left (fun τ hτ => ih τ hτ A))
  | bot τ ih => intro A; simp only [Ty.sanitizeW, Ty.shape, ih]
  | fnPtr n C τs τ ihs ih =>
      intro A
      simp only [Ty.sanitizeW, Ty.shape, List.map_map, Function.comp_def, ih]
      exact congrArg (Shape.fnPtr · τ.shape)
        (List.map_congr_left (fun τ hτ => ihs τ hτ (n :: A)))
  | ifThenElse s τ₀ τ₁ ih₀ _ => intro A; simp only [Ty.sanitizeW, Ty.shape, ih₀]
  | variants T τs V ihτ _ =>
      intro A
      rw [Ty.sanitizeW_variants]
      simp only [Ty.shape, List.map_map, Function.comp_def]
      exact congrArg (Shape.adt T) (List.map_congr_left (fun τ hτ => ihτ τ hτ A))

/-- Sanitizing closes a value under the enclosing binders. -/
theorem Ty.closedIn_sanitizeW (τ : Ty) : ∀ A, (τ.sanitizeW δ A).ClosedIn A := by
  induction τ using Ty.induct with
  | lit | var | symbolic => intro A; simp only [Ty.sanitizeW, Ty.ClosedIn]
  | tuple τs ih =>
      intro A
      simp only [Ty.sanitizeW, Ty.ClosedIn, Tys.LC_iff, List.forall_mem_map]
      exact fun τ hτ => ih τ hτ A
  | mutBorrow α p c ihp ihc =>
      intro A
      simp only [Ty.sanitizeW, Ty.ClosedIn]
      exact ⟨LftVar.closedIn_sanitizeW A α, ihp A, ihc A⟩
  | shrBorrow α τ ih => intro A; simp only [Ty.sanitizeW, Ty.ClosedIn]; exact ⟨LftVar.closedIn_sanitizeW A α, ih A⟩
  | mutLoan α τ ih => intro A; simp only [Ty.sanitizeW, Ty.ClosedIn]; exact ⟨LftVar.closedIn_sanitizeW A α, ih A⟩
  | shrLoan α τ ih => intro A; simp only [Ty.sanitizeW, Ty.ClosedIn]; exact ⟨LftVar.closedIn_sanitizeW A α, ih A⟩
  | resLoan α p c β f ihp ihc ihf =>
      intro A
      simp only [Ty.sanitizeW, Ty.ClosedIn]
      exact ⟨LftVar.closedIn_sanitizeW A α, ihp A, ihc A, LftVar.closedIn_sanitizeW A β, ihf A⟩
  | resBorrow α p β f ihp ihf =>
      intro A
      simp only [Ty.sanitizeW, Ty.ClosedIn]
      exact ⟨LftVar.closedIn_sanitizeW A α, ihp A, LftVar.closedIn_sanitizeW A β, ihf A⟩
  | box τ ih => intro A; simp only [Ty.sanitizeW, Ty.ClosedIn]; exact ih A
  | adt T αs τs ih =>
      intro A
      simp only [Ty.sanitizeW, Ty.ClosedIn, Tys.LC_iff, List.forall_mem_map]
      exact ⟨fun α _ => LftVar.closedIn_sanitizeW A α, fun τ hτ => ih τ hτ A⟩
  | cons T n τs υs ihτ ihυ =>
      intro A
      simp only [Ty.sanitizeW, Ty.ClosedIn, Tys.LC_iff, List.forall_mem_map]
      exact ⟨fun τ hτ => ihτ τ hτ A, fun υ hυ => ihυ υ hυ A⟩
  | bot τ ih => intro A; simp only [Ty.sanitizeW, Ty.ClosedIn]; exact ih A
  | fnPtr n C τs τ ihs ih =>
      intro A
      simp only [Ty.sanitizeW, Ty.ClosedIn, Tys.LC_iff, List.forall_mem_map,
        LftVarConstraint.sanitizeW_eq_map]
      exact ⟨fun c _ => ⟨LftVar.closedIn_sanitizeW _ _, LftVar.closedIn_sanitizeW _ _⟩,
        fun τ hτ => ihs τ hτ (n :: A), ih (n :: A)⟩
  | ifThenElse s τ₀ τ₁ ih₀ ih₁ => intro A; simp only [Ty.sanitizeW, Ty.ClosedIn]; exact ⟨ih₀ A, ih₁ A⟩
  | variants T τs V ihτ ihV =>
      intro A
      rw [Ty.sanitizeW_variants]
      simp only [Ty.ClosedIn, Tys.LC_iff, List.forall_mem_map, Variants.LC_iff]
      refine ⟨fun τ hτ => ihτ τ hτ A, fun υs' hυs' υ' hυ' => ?_⟩
      obtain ⟨υs, h₀, rfl⟩ := Variants.some_mem_map_optMap.mp hυs'
      obtain ⟨υ, hυ, rfl⟩ := List.mem_map.mp hυ'
      exact ihV υs h₀ υ hυ A

theorem Ty.sanitizeW_of_LC (τ : Ty) : ∀ A, τ.ClosedIn A → τ.sanitizeW δ A = τ := by
  have hlist : ∀ (τs : List Ty) (A : List Nat),
      (∀ τ ∈ τs, ∀ A, τ.ClosedIn A → τ.sanitizeW δ A = τ) → Tys.ClosedIn A τs →
        τs.map (Ty.sanitizeW δ A) = τs := by
    intro τs A ih h
    rw [Tys.LC_iff] at h
    exact (List.map_congr_left (g := id) (fun τ hτ => ih τ hτ A (h τ hτ))).trans (List.map_id _)
  induction τ using Ty.induct with
  | lit | var | symbolic => intro A _; simp only [Ty.sanitizeW]
  | tuple τs ih =>
      intro A h
      simp only [Ty.sanitizeW, hlist τs A ih h]
  | mutBorrow α p c ihp ihc =>
      intro A h
      simp only [Ty.sanitizeW, LftVar.sanitizeW_of_LC h.1, ihp A h.2.1, ihc A h.2.2]
  | shrBorrow α τ ih =>
      intro A h
      simp only [Ty.sanitizeW, LftVar.sanitizeW_of_LC h.1, ih A h.2]
  | mutLoan α τ ih =>
      intro A h
      simp only [Ty.sanitizeW, LftVar.sanitizeW_of_LC h.1, ih A h.2]
  | shrLoan α τ ih =>
      intro A h
      simp only [Ty.sanitizeW, LftVar.sanitizeW_of_LC h.1, ih A h.2]
  | resLoan α p c β f ihp ihc ihf =>
      intro A h
      simp only [Ty.sanitizeW, LftVar.sanitizeW_of_LC h.1, ihp A h.2.1, ihc A h.2.2.1,
        LftVar.sanitizeW_of_LC h.2.2.2.1, ihf A h.2.2.2.2]
  | resBorrow α p β f ihp ihf =>
      intro A h
      simp only [Ty.sanitizeW, LftVar.sanitizeW_of_LC h.1, ihp A h.2.1,
        LftVar.sanitizeW_of_LC h.2.2.1, ihf A h.2.2.2]
  | box τ ih => intro A h; simp only [Ty.sanitizeW, ih A h]
  | adt T αs τs ih =>
      intro A h
      have hαs : αs.map (LftVar.sanitizeW δ A) = αs :=
        (List.map_congr_left (g := id) (fun α hα => LftVar.sanitizeW_of_LC (h.1 α hα))).trans
          (List.map_id _)
      simp only [Ty.sanitizeW, hαs, hlist τs A ih h.2]
  | cons T n τs υs ihτ ihυ =>
      intro A h
      simp only [Ty.sanitizeW, hlist τs A ihτ h.1, hlist υs A ihυ h.2]
  | bot τ ih => intro A h; simp only [Ty.sanitizeW, ih A h]
  | fnPtr n C τs τ ihs ih =>
      intro A h
      have hC : LftVarConstraint.sanitizeW δ (n :: A) C = C := by
        rw [LftVarConstraint.sanitizeW_eq_map]
        refine (List.map_congr_left (g := id) (fun c hc => ?_)).trans (List.map_id _)
        rw [LftVar.sanitizeW_of_LC (h.1 c hc).1, LftVar.sanitizeW_of_LC (h.1 c hc).2]
        rfl
      simp only [Ty.sanitizeW, hC, hlist τs (n :: A) ihs h.2.1, ih (n :: A) h.2.2]
  | ifThenElse s τ₀ τ₁ ih₀ ih₁ =>
      intro A h
      simp only [Ty.sanitizeW, ih₀ A h.1, ih₁ A h.2]
  | variants T τs V ihτ ihV =>
      intro A h
      rw [Ty.sanitizeW_variants, hlist τs A ihτ h.1, Variants.map_optMap_id fun υs hυs =>
        hlist υs A (ihV υs hυs) (Variants.closedIn_iff_tys.mp h.2 υs hυs)]

/-- Sanitizing a well-formed (hence closed) type leaves it unchanged. -/
theorem Ty.WellFormed.sanitizeW {D : DeclCtx} {Δ : TyVarCtx} {x : Ty}
    (h : x.WellFormed D Δ) : (x.sanitizeW δ []).WellFormed D Δ := by
  rw [Ty.sanitizeW_of_LC x [] (h.closed _)]
  exact h

/-- Sanitizing then shifting, or shifting then sanitizing under one more
    binder. -/
theorem Ty.sanitizeW_shiftLft (A : List Nat) (m : Nat) (τ : Ty) :
    ∀ B : List Nat, (τ.shiftLft B.length).sanitizeW δ (B ++ m :: A) =
      (τ.sanitizeW δ (B ++ A)).shiftLft B.length := by
  have hlist : ∀ (τs : List Ty) (B : List Nat),
      (∀ τ ∈ τs, ∀ B : List Nat, (τ.shiftLft B.length).sanitizeW δ (B ++ m :: A) =
        (τ.sanitizeW δ (B ++ A)).shiftLft B.length) →
      (τs.map (Ty.shiftLft B.length)).map (Ty.sanitizeW δ (B ++ m :: A)) =
        (τs.map (Ty.sanitizeW δ (B ++ A))).map (Ty.shiftLft B.length) := by
    intro τs B ih
    simp only [List.map_map]
    exact List.map_congr_left (fun τ hτ => ih τ hτ B)
  have hα := LftVar.sanitizeW_shift (δ := δ)
  induction τ using Ty.induct with
  | lit | var | symbolic => intro B; simp only [Ty.shiftLft, Ty.sanitizeW]
  | tuple τs ih => intro B; simp only [Ty.shiftLft, Ty.sanitizeW, hlist τs B ih]
  | mutBorrow α p c ihp ihc =>
      intro B; simp only [Ty.shiftLft, Ty.sanitizeW, hα, ihp B, ihc B]
  | shrBorrow α τ ih => intro B; simp only [Ty.shiftLft, Ty.sanitizeW, hα, ih B]
  | mutLoan α τ ih => intro B; simp only [Ty.shiftLft, Ty.sanitizeW, hα, ih B]
  | shrLoan α τ ih => intro B; simp only [Ty.shiftLft, Ty.sanitizeW, hα, ih B]
  | resLoan α p c β f ihp ihc ihf =>
      intro B; simp only [Ty.shiftLft, Ty.sanitizeW, hα, ihp B, ihc B, ihf B]
  | resBorrow α p β f ihp ihf =>
      intro B; simp only [Ty.shiftLft, Ty.sanitizeW, hα, ihp B, ihf B]
  | box τ ih => intro B; simp only [Ty.shiftLft, Ty.sanitizeW, ih B]
  | adt T αs τs ih =>
      intro B
      simp only [Ty.shiftLft, Ty.sanitizeW, hlist τs B ih, List.map_map,
        Function.comp_def, hα]
  | cons T n τs υs ihτ ihυ =>
      intro B; simp only [Ty.shiftLft, Ty.sanitizeW, hlist τs B ihτ, hlist υs B ihυ]
  | bot τ ih => intro B; simp only [Ty.shiftLft, Ty.sanitizeW, ih B]
  | fnPtr n C τs τ ihs ih =>
      intro B
      have h₁ := hlist τs (n :: B) ihs
      have h₂ := ih (n :: B)
      simp only [List.length_cons, List.cons_append] at h₁ h₂
      simp only [Ty.shiftLft, Ty.sanitizeW, h₁, h₂, LftVarConstraint.sanitizeW_eq_map,
        LftVarConstraint.shift, List.map_map, Function.comp_def]
      congr 2
      funext c
      have e₁ := hα (n :: B) A m c.shorter
      have e₂ := hα (n :: B) A m c.longer
      simp only [List.length_cons, List.cons_append] at e₁ e₂
      rw [e₁, e₂]
  | ifThenElse s τ₀ τ₁ ih₀ ih₁ =>
      intro B; simp only [Ty.shiftLft, Ty.sanitizeW, ih₀ B, ih₁ B]
  | variants T τs V ihτ ihV =>
      intro B
      rw [Ty.shiftLft_variants, Ty.sanitizeW_variants, Ty.sanitizeW_variants, Ty.shiftLft_variants,
        hlist τs B ihτ, Variants.map_optMap_comm fun υs hυs => hlist υs B (ihV υs hυs)]

/-- Sanitizing an opened value, or opening a sanitized one. -/
theorem Ty.sanitizeW_openLft {n : Nat} {βs : List (Option Lifetime)}
    (hβ : βs.length = n) (τ : Ty) :
    ∀ B : List Nat, (τ.open βs B.length).sanitizeW δ B =
      (τ.sanitizeW δ (B ++ [n])).open βs B.length := by
  have hlist : ∀ (τs : List Ty) (B : List Nat),
      (∀ τ ∈ τs, ∀ B : List Nat, (τ.open βs B.length).sanitizeW δ B =
        (τ.sanitizeW δ (B ++ [n])).open βs B.length) →
      (τs.map (Ty.open βs B.length)).map (Ty.sanitizeW δ B) =
        (τs.map (Ty.sanitizeW δ (B ++ [n]))).map (Ty.open βs B.length) := by
    intro τs B ih
    simp only [List.map_map]
    exact List.map_congr_left (fun τ hτ => ih τ hτ B)
  have hα := fun B => LftVar.sanitizeW_open (δ := δ) B hβ
  induction τ using Ty.induct with
  | lit | var | symbolic => intro B; simp only [Ty.open, Ty.sanitizeW]
  | tuple τs ih => intro B; simp only [Ty.open, Ty.sanitizeW, hlist τs B ih]
  | mutBorrow α p c ihp ihc =>
      intro B; simp only [Ty.open, Ty.sanitizeW, hα, ihp B, ihc B]
  | shrBorrow α τ ih => intro B; simp only [Ty.open, Ty.sanitizeW, hα, ih B]
  | mutLoan α τ ih => intro B; simp only [Ty.open, Ty.sanitizeW, hα, ih B]
  | shrLoan α τ ih => intro B; simp only [Ty.open, Ty.sanitizeW, hα, ih B]
  | resLoan α p c β f ihp ihc ihf =>
      intro B; simp only [Ty.open, Ty.sanitizeW, hα, ihp B, ihc B, ihf B]
  | resBorrow α p β f ihp ihf =>
      intro B; simp only [Ty.open, Ty.sanitizeW, hα, ihp B, ihf B]
  | box τ ih => intro B; simp only [Ty.open, Ty.sanitizeW, ih B]
  | adt T αs τs ih =>
      intro B
      simp only [Ty.open, Ty.sanitizeW, hlist τs B ih, List.map_map,
        Function.comp_def, hα]
  | cons T k τs υs ihτ ihυ =>
      intro B; simp only [Ty.open, Ty.sanitizeW, hlist τs B ihτ, hlist υs B ihυ]
  | bot τ ih => intro B; simp only [Ty.open, Ty.sanitizeW, ih B]
  | fnPtr k C τs τ ihs ih =>
      intro B
      have h₁ := hlist τs (k :: B) ihs
      have h₂ := ih (k :: B)
      simp only [List.length_cons, List.cons_append] at h₁ h₂
      simp only [Ty.open, Ty.sanitizeW, h₁, h₂, LftVarConstraint.sanitizeW_eq_map,
        LftVarConstraint.open, List.map_map, Function.comp_def]
      congr 2
      funext c
      have e₁ := hα (k :: B) c.shorter
      have e₂ := hα (k :: B) c.longer
      simp only [List.length_cons, List.cons_append] at e₁ e₂
      rw [e₁, e₂]
  | ifThenElse s τ₀ τ₁ ih₀ ih₁ =>
      intro B; simp only [Ty.open, Ty.sanitizeW, ih₀ B, ih₁ B]
  | variants T τs V ihτ ihV =>
      intro B
      rw [Ty.open_variants, Ty.sanitizeW_variants, Ty.sanitizeW_variants, Ty.open_variants,
        hlist τs B ihτ, Variants.map_optMap_comm fun υs hυs => hlist υs B (ihV υs hυs)]

theorem Ty.sanitizeW_openBody {n : Nat} {βs : List (Option Lifetime)}
    (hβ : βs.length = n) (τ : Ty) :
    (τ.open βs).sanitizeW δ [] = (τ.sanitizeW δ [n]).open βs :=
  Ty.sanitizeW_openLft hβ τ []

theorem LftVarConstraint.sanitizeW_openBody {n : Nat} {βs : List (Option Lifetime)}
    (hβ : βs.length = n) (C : List LftVarConstraint) :
    LftVarConstraint.sanitizeW δ [] (LftVarConstraint.open βs 0 C) =
      LftVarConstraint.open βs 0 (LftVarConstraint.sanitizeW δ [n] C) := by
  simp only [LftVarConstraint.sanitizeW_eq_map,
    LftVarConstraint.open, List.map_map, Function.comp_def]
  refine List.map_congr_left (fun c _ => ?_)
  have e := LftVar.sanitizeW_open (δ := δ) [] hβ
  simp only [List.length_nil, List.nil_append] at e
  rw [e, e]

/-- Sanitizing leaves constraints whose opening is closed unchanged, once
    opened. -/
theorem LftVarConstraint.openBody_sanitizeW_of_closed {n : Nat} {βs : List (Option Lifetime)}
    (hβ : βs.length = n) {C : List LftVarConstraint}
    (h : LftVarConstraint.Closed (LftVarConstraint.open βs 0 C)) :
    LftVarConstraint.open βs 0 (LftVarConstraint.sanitizeW δ [n] C) =
      LftVarConstraint.open βs 0 C := by
  rw [← LftVarConstraint.sanitizeW_openBody hβ, LftVarConstraint.sanitizeW_of_LC h]

theorem LftVarConstraint.openFree_sanitizeW_of_closed {n : Nat} {βs : List (Option Lifetime)}
    (hβ : βs.length = n) {C : List LftVarConstraint}
    (h : LftVarConstraint.Closed (LftVarConstraint.open βs 0 C)) :
    LftVarConstraint.openFree βs (LftVarConstraint.sanitizeW δ [n] C) =
      LftVarConstraint.openFree βs C := by
  simp only [LftVarConstraint.openFree, LftVarConstraint.openBody_sanitizeW_of_closed hβ h]

/-! ### Instantiation -/

private theorem TypeDecl.tyArg_map_sanitizeW {T_d : TypeDecl} {τs : List Ty}
    {e : Ty → Ty} {a : String} :
    T_d.tyArg (τs.map e) a = (T_d.tyArg τs a).map e := by
  cases h : T_d.typeVars.findIdx? (fun b => b.name = a) with
  | none => simp [TypeDecl.tyArg, h]
  | some j => simp [TypeDecl.tyArg, h, List.getElem?_map]

theorem LftVar.sanitizeW_substLftVar {T_d : TypeDecl} {A : List Nat}
    {αs : List (Option LftVar)} {α : Option LftVar} (h : LftVar.ClosedIn A α) :
    LftVar.sanitizeW δ A (T_d.substLftVar αs α) =
      T_d.substLftVar (αs.map (LftVar.sanitizeW δ A)) α := by
  rcases α with _ | ⟨γ⟩ | b
  · rfl
  · exact TypeDecl.lftArg_map rfl
  · exact LftVar.sanitizeW_of_LC h

/-- `Ty.sanitizeW_substDecl` for a type closed under the binders `A`. -/
private theorem Ty.sanitizeW_substDecl_gen (T_d : TypeDecl) (f : Ty) :
    ∀ (A : List Nat) (αs : List (Option LftVar)) (τs : List Ty), f.ClosedIn A →
      (f.substDecl T_d αs τs).sanitizeW δ A =
        f.substDecl T_d (αs.map (LftVar.sanitizeW δ A)) (τs.map (Ty.sanitizeW δ A)) := by
  have hlist : ∀ (fs : List Ty) (A : List Nat) (αs : List (Option LftVar))
      (τs : List Ty),
      (∀ f ∈ fs, ∀ (A : List Nat) (αs : List (Option LftVar)) (τs : List Ty), f.ClosedIn A →
        (f.substDecl T_d αs τs).sanitizeW δ A =
          f.substDecl T_d (αs.map (LftVar.sanitizeW δ A)) (τs.map (Ty.sanitizeW δ A))) →
      Tys.ClosedIn A fs →
      (fs.map (Ty.substDecl T_d αs τs)).map (Ty.sanitizeW δ A) =
        fs.map (Ty.substDecl T_d (αs.map (LftVar.sanitizeW δ A)) (τs.map (Ty.sanitizeW δ A))) := by
    intro fs A αs τs ih h
    rw [Tys.LC_iff] at h
    simp only [List.map_map]
    exact List.map_congr_left (fun f hf => ih f hf A αs τs (h f hf))
  have hl := fun {A αs α} (h : LftVar.ClosedIn A α) =>
    LftVar.sanitizeW_substLftVar (δ := δ) (T_d := T_d) (αs := αs) h
  induction f using Ty.induct with
  | lit | symbolic => intro A αs τs _; simp only [Ty.substDecl, Ty.sanitizeW]
  | var a =>
      intro A αs τs _
      simp only [Ty.substDecl, TypeDecl.tyArg_map_sanitizeW]
      cases T_d.tyArg τs a with
      | none => simp only [Option.getD_none, Option.map_none, Ty.sanitizeW]
      | some τ => simp only [Option.getD_some, Option.map_some]
  | tuple fs ih =>
      intro A αs τs h
      simp only [Ty.substDecl, Ty.sanitizeW, hlist fs A αs τs ih h]
  | mutBorrow α p c ihp ihc =>
      intro A αs τs h
      simp only [Ty.substDecl, Ty.sanitizeW, hl h.1, ihp A αs τs h.2.1,
        ihc A αs τs h.2.2]
  | shrBorrow α τ ih =>
      intro A αs τs h
      simp only [Ty.substDecl, Ty.sanitizeW, hl h.1, ih A αs τs h.2]
  | mutLoan α τ ih =>
      intro A αs τs h
      simp only [Ty.substDecl, Ty.sanitizeW, hl h.1, ih A αs τs h.2]
  | shrLoan α τ ih =>
      intro A αs τs h
      simp only [Ty.substDecl, Ty.sanitizeW, hl h.1, ih A αs τs h.2]
  | resLoan α p c β f ihp ihc ihf =>
      intro A αs τs h
      simp only [Ty.substDecl, Ty.sanitizeW, hl h.1, ihp A αs τs h.2.1,
        ihc A αs τs h.2.2.1, hl h.2.2.2.1, ihf A αs τs h.2.2.2.2]
  | resBorrow α p β f ihp ihf =>
      intro A αs τs h
      simp only [Ty.substDecl, Ty.sanitizeW, hl h.1, ihp A αs τs h.2.1, hl h.2.2.1,
        ihf A αs τs h.2.2.2]
  | box τ ih =>
      intro A αs τs h
      simp only [Ty.substDecl, Ty.sanitizeW, ih A αs τs h]
  | adt U βs fs ih =>
      intro A αs τs h
      simp only [Ty.substDecl, Ty.sanitizeW, hlist fs A αs τs ih h.2, List.map_map,
        Function.comp_def]
      congr 1
      exact List.map_congr_left (fun β hβ => hl (h.1 β hβ))
  | cons U k fs gs ihf ihg =>
      intro A αs τs h
      simp only [Ty.substDecl, Ty.sanitizeW, hlist fs A αs τs ihf h.1,
        hlist gs A αs τs ihg h.2]
  | bot τ ih =>
      intro A αs τs h
      simp only [Ty.substDecl, Ty.sanitizeW, ih A αs τs h]
  | fnPtr n C fs τ ihs ih =>
      intro A αs τs h
      have hαs : (αs.map (·.map (LftVar.shift 0))).map (LftVar.sanitizeW δ (n :: A)) =
          (αs.map (LftVar.sanitizeW δ A)).map (·.map (LftVar.shift 0)) := by
        simp only [List.map_map]
        refine List.map_congr_left (fun α _ => ?_)
        exact LftVar.sanitizeW_shift [] A n α
      have hτs : (τs.map (Ty.shiftLft 0)).map (Ty.sanitizeW δ (n :: A)) =
          (τs.map (Ty.sanitizeW δ A)).map (Ty.shiftLft 0) := by
        simp only [List.map_map]
        refine List.map_congr_left (fun τ _ => ?_)
        exact Ty.sanitizeW_shiftLft A n τ []
      simp only [Ty.substDecl, Ty.sanitizeW, hlist fs (n :: A) _ _ ihs h.2.1,
        ih (n :: A) _ _ h.2.2, hαs, hτs, LftVarConstraint.sanitizeW_eq_map,
        TypeDecl.substConstraints, List.map_map, Function.comp_def]
      congr 1
      refine List.map_congr_left (fun c hc => ?_)
      rw [hl (h.1 c hc).1, hl (h.1 c hc).2, hαs, List.map_map]
      rfl
  | ifThenElse s τ₀ τ₁ ih₀ ih₁ =>
      intro A αs τs h
      simp only [Ty.substDecl, Ty.sanitizeW, ih₀ A αs τs h.1, ih₁ A αs τs h.2]
  | variants U gs V ihg ihV =>
      intro A αs τs h
      rw [Ty.substDecl_variants, Ty.sanitizeW_variants, Ty.substDecl_variants,
        hlist gs A αs τs ihg h.1, Variants.map_optMap_map]
      congr 1
      refine Variants.map_optMap_congr fun υs hυs => ?_
      rw [← List.map_map]
      exact hlist υs A αs τs (ihV υs hυs) (Variants.closedIn_iff_tys.mp h.2 υs hυs)

/-- Instantiating a locally closed declared type commutes with sanitizing. -/
theorem Ty.sanitizeW_substDecl (T_d : TypeDecl) (f : Ty) :
    ∀ (A : List Nat) (αs : List (Option LftVar)) (τs : List Ty), f.Closed →
      (f.substDecl T_d αs τs).sanitizeW δ A =
        f.substDecl T_d (αs.map (LftVar.sanitizeW δ A)) (τs.map (Ty.sanitizeW δ A)) :=
  fun A αs τs h => Ty.sanitizeW_substDecl_gen T_d f A αs τs (Ty.closedIn_of_closed h A)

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
theorem TypeDecl.sanitizeW_fieldTypes {D : DeclCtx} (hD : D.WellFormed) {T : String}
    {T_d : TypeDecl} (hd : D.HasTypeDecl T T_d) (n : Nat) (αs : List (Option Lifetime))
    (τs : List Ty) :
    (T_d.fieldTypes n αs τs).map (Ty.sanitizeW δ []) =
      T_d.fieldTypes n αs (τs.map (Ty.sanitizeW δ [])) := by
  simp only [TypeDecl.fieldTypes_eq_substDecl, List.map_map]
  refine List.map_congr_left (fun f hf => ?_)
  simp only [Function.comp_apply]
  rw [Ty.sanitizeW_substDecl T_d f [] (αs.map LftVar.ofOpt) τs
    (TypeDecl.ctor_fields_LC' hD hd n hf), LftVar.map_sanitizeW_ofOpt]

/-- A declared field instantiated by `Ty.subst` commutes with sanitizing. -/
theorem TypeDecl.sanitizeW_subst_field {D : DeclCtx} (hD : D.WellFormed) {T : String}
    {T_d : TypeDecl} (hd : D.HasTypeDecl T T_d) {n k : Nat}
    (hk : k < (T_d.ctor n).fields.length) (αs : List (Option Lifetime)) (τs : List Ty) :
    (Ty.subst (T_d.substParams αs τs) (T_d.ctor n).fields[k]).sanitizeW δ [] =
      Ty.subst (T_d.substParams αs (τs.map (Ty.sanitizeW δ []))) (T_d.ctor n).fields[k] := by
  have hkf : k < (T_d.fieldTypes n αs τs).length := by
    simpa [TypeDecl.fieldTypes, Constructor.types] using hk
  have hkg : k < (T_d.fieldTypes n αs (τs.map (Ty.sanitizeW δ []))).length := by
    simpa [TypeDecl.fieldTypes, Constructor.types] using hk
  rw [← TypeDecl.getElem_fieldTypes hkf hk, ← TypeDecl.getElem_fieldTypes hkg hk]
  simp only [← TypeDecl.sanitizeW_fieldTypes hD hd, List.getElem_map]

/-! ### Well-formedness and compatibility -/

/-- Sanitizing both sides preserves compatibility. -/
theorem Compat.sanitizeW_nil {D : DeclCtx} (hD : D.WellFormed) {τ τ' : Ty}
    (h : Compat D τ τ') : Compat D (τ.sanitizeW δ []) (τ'.sanitizeW δ []) := by
  induction h with
  | refl he => subst he; exact .refl
  | symm _ ih => exact ih.symm
  | trans _ _ ih₁ ih₂ => exact ih₁.trans ih₂
  | tuple h₀ h₁ hlen _ ih =>
      subst h₀ h₁
      simp only [Ty.sanitizeW]
      exact .tuple rfl rfl (by simpa using hlen) (fun i hi => by
        simp only [List.getElem_map]; exact ih i (by simpa using hi))
  | literalValue h₀ h₁ =>
      subst h₀ h₁
      simp only [Ty.sanitizeW, Literal.Val.toType]
      exact .literalValue rfl rfl
  | mutBorrow h₀ h₁ _ _ ih₁ ih₂ =>
      subst h₀ h₁
      simp only [Ty.sanitizeW, LftVar.sanitizeW_bind_free]
      exact .mutBorrow rfl rfl ih₁ ih₂
  | shrBorrow h₀ h₁ _ ih =>
      subst h₀ h₁
      simp only [Ty.sanitizeW, LftVar.sanitizeW_bind_free]
      exact .shrBorrow rfl rfl ih
  | box h₀ h₁ _ ih =>
      subst h₀ h₁
      simp only [Ty.sanitizeW]
      exact .box rfl rfl ih
  | mutLoan h₀ _ ih =>
      subst h₀
      simp only [Ty.sanitizeW, LftVar.sanitizeW_bind_free]
      exact .mutLoan rfl ih
  | shrLoan h₀ _ ih =>
      subst h₀
      simp only [Ty.sanitizeW, LftVar.sanitizeW_bind_free]
      exact .shrLoan rfl ih
  | resBorrow h₀ _ ih =>
      subst h₀
      simp only [Ty.sanitizeW, LftVar.sanitizeW_bind_free] at ih ⊢
      exact .resBorrow rfl ih
  | resLoan h₀ _ _ _ ihpc ihcf ihc =>
      subst h₀
      simp only [Ty.sanitizeW, LftVar.sanitizeW_bind_free]
      exact .resLoan rfl ihpc ihcf ihc
  | bot h₀ _ ih =>
      subst h₀
      simp only [Ty.sanitizeW]
      exact .bot rfl ih
  | adt h₀ h₁ hlenα hlen _ ih =>
      subst h₀ h₁
      simp only [Ty.sanitizeW, LftVar.map_sanitizeW_ofOpt]
      exact .adt rfl rfl hlenα (by simpa using hlen) (fun j hj => by
        simp only [List.getElem_map]; exact ih j (by simpa using hj))
  | consAdt h₀ h₁ hd hlenα hlenτ _ hn hτf hlenυ _ ihτ ihυ harity =>
      subst h₀ h₁ hτf
      simp only [Ty.sanitizeW, LftVar.map_sanitizeW_ofOpt]
      refine .consAdtOld rfl rfl hd hlenα (by simpa using hlenτ) (fun j hj => by
          simp only [List.getElem_map]; exact ihτ j (by simpa using hj)) hn
        (TypeDecl.sanitizeW_fieldTypes hD hd _ _ _).symm (by simpa using hlenυ) (fun k hk => ?_)
          (by simpa using harity)
      simp only [List.getElem_map]
      exact ihυ k (by simpa using hk)
  | @fnPtr _ _ n n' C C' τs τs' τ τ' γs γs' h₀ h₁ hγ hγ' hlen hC hC' _ _ ihs ih =>
      subst h₀ h₁
      have hγl : (γs.map some).length = n := by simpa using hγ
      have hγl' : (γs'.map some).length = n' := by simpa using hγ'
      simp only [Ty.sanitizeW]
      refine .fnPtr rfl rfl hγ hγ' (by simpa using hlen)
        (by rw [LftVarConstraint.openBody_sanitizeW_of_closed hγl hC]; exact hC)
        (by rw [LftVarConstraint.openBody_sanitizeW_of_closed hγl' hC']; exact hC')
        (fun k hk => ?_) ?_
      · simp only [List.getElem_map, ← Ty.sanitizeW_openBody hγl, ← Ty.sanitizeW_openBody hγl']
        exact ihs k (by simpa using hk)
      · rw [← Ty.sanitizeW_openBody hγl, ← Ty.sanitizeW_openBody hγl']
        exact ih
  | symbolic h₀ _ ih =>
      subst h₀
      simp only [Ty.sanitizeW] at ih ⊢
      exact .symbolic rfl ih
  | ifThenElse h₀ _ _ ih₀ ih₁ =>
      subst h₀
      simp only [Ty.sanitizeW]
      exact .ifThenElse rfl ih₀ ih₁
  | @variantsAdt _ _ T T_d αs' τs τs' V σ h₀ h₁ hd hlenα hlenτ harity _ hV hσ hlenυ _ ihτ ihυ =>
      subst h₀ h₁ hσ
      rw [Ty.sanitizeW_variants]
      simp only [Ty.sanitizeW, LftVar.map_sanitizeW_ofOpt]
      refine .variantsAdt rfl rfl hd hlenα (by simpa using hlenτ) (by simpa using harity)
        (fun j hj => ?_) (by simpa using hV)
        rfl (fun n υs h => ?_) (fun n υs h k hk hk' => ?_)
      · simp only [List.getElem_map]
        exact ihτ j (by simpa using hj)
      · obtain ⟨υs₀, h₀', rfl⟩ := Variants.lookup_map_optMap_eq_some.mp h
        simpa using hlenυ n υs₀ h₀'
      · obtain ⟨υs₀, h₀', rfl⟩ := Variants.lookup_map_optMap_eq_some.mp h
        rw [List.length_map] at hk
        rw [← TypeDecl.sanitizeW_subst_field hD hd hk', List.getElem_map]
        exact ihυ n υs₀ h₀' k hk hk'


/-- Sanitizing preserves well-formedness. -/
theorem Ty.WellFormedL.sanitizeW {D : DeclCtx} (hD : D.WellFormed) {Δ : TyVarCtx} :
    ∀ (τ : Ty), τ.WellFormedL D Δ → (τ.sanitizeW δ []).WellFormedL D Δ := by
  intro τ
  induction τ using Ty.induct_open with
  | lit => intro h; simpa only [Ty.sanitizeW] using h
  | var => intro h; simpa only [Ty.sanitizeW] using h
  | symbolic => intro h; simpa only [Ty.sanitizeW] using h
  | tuple τs ih =>
      intro h
      rw [Ty.WellFormedL.tuple_iff] at h
      simp only [Ty.sanitizeW, Ty.WellFormedL.tuple_iff, List.mem_map]
      rintro _ ⟨τ, hτ, rfl⟩
      exact ih τ hτ (h τ hτ)
  | mutBorrow α τ_p τ_c ihp ihc =>
      intro h
      rw [Ty.WellFormedL.mutBorrow_iff] at h
      simp only [Ty.sanitizeW, Ty.WellFormedL.mutBorrow_iff]
      exact ⟨Compat.sanitizeW_nil hD h.1, ihp h.2.1, ihc h.2.2⟩
  | shrBorrow α τ ih =>
      intro h
      simp only [Ty.sanitizeW, Ty.WellFormedL.shrBorrow_iff] at h ⊢
      exact ih h
  | mutLoan α τ ih =>
      intro h
      simp only [Ty.sanitizeW, Ty.WellFormedL.mutLoan_iff] at h ⊢
      exact ih h
  | shrLoan α τ ih =>
      intro h
      simp only [Ty.sanitizeW, Ty.WellFormedL.shrLoan_iff] at h ⊢
      exact ih h
  | resBorrow α τ_p β τ_f ihp ihf =>
      intro h
      rw [Ty.WellFormedL.resBorrow_iff] at h
      simp only [Ty.sanitizeW, Ty.WellFormedL.resBorrow_iff]
      exact ⟨Compat.sanitizeW_nil hD h.1, ihp h.2.1, ihf h.2.2⟩
  | resLoan α τ_p τ_c β τ_f ihp ihc ihf =>
      intro h
      rw [Ty.WellFormedL.resLoan_iff] at h
      simp only [Ty.sanitizeW, Ty.WellFormedL.resLoan_iff]
      exact ⟨Compat.sanitizeW_nil hD h.1, Compat.sanitizeW_nil hD h.2.1, ihp h.2.2.1,
        ihc h.2.2.2.1, ihf h.2.2.2.2⟩
  | box τ ih =>
      intro h
      simp only [Ty.sanitizeW, Ty.WellFormedL.box_iff] at h ⊢
      exact ih h
  | bot τ ih =>
      intro h
      simp only [Ty.sanitizeW, Ty.WellFormedL.bot_iff] at h ⊢
      exact ih h
  | ifThenElse s τ₀ τ₁ ih₀ ih₁ =>
      intro h
      rw [Ty.WellFormedL.ifThenElse_iff] at h
      simp only [Ty.sanitizeW, Ty.WellFormedL.ifThenElse_iff]
      exact ⟨Compat.sanitizeW_nil hD h.1, ih₀ h.2.1, ih₁ h.2.2⟩
  | adt T αs τs ih =>
      intro h
      rw [Ty.WellFormedL.adt_iff] at h
      simp only [Ty.sanitizeW]
      rw [Ty.WellFormedL.adt_iff]
      refine ⟨by simpa only [List.length_map] using h.1, ?_⟩
      simp only [List.mem_map]
      rintro _ ⟨τ, hτ, rfl⟩
      exact ih τ hτ (h.2 τ hτ)
  | cons T m τs υs ihτ ihυ =>
      intro h
      rw [Ty.WellFormedL.cons_iff] at h
      obtain ⟨hτs, ⟨T_d, hd, hlenτ, hm, hlen, hcomp⟩, hυs⟩ := h
      simp only [Ty.sanitizeW]
      have hf := TypeDecl.sanitizeW_fieldTypes (δ := δ) hD hd m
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
        exact Compat.sanitizeW_nil hD (hcomp k hk₀ (by simpa using hk'))
      · simp only [List.mem_map]
        rintro _ ⟨υ, hυ, rfl⟩
        exact ihυ υ hυ (hυs υ hυ)
  | fnPtr n C τs τ _ _ ihopen =>
      intro h
      rw [Ty.WellFormedL.fnPtr_iff] at h
      obtain ⟨βs, hlen, hC, hτs, hτ⟩ := h
      have hlen' : (βs.map some).length = n := by simp [hlen]
      simp only [Ty.sanitizeW]
      rw [Ty.WellFormedL.fnPtr_iff]
      refine ⟨βs, hlen, by rw [LftVarConstraint.openBody_sanitizeW_of_closed hlen' hC]; exact hC,
        ?_, ?_⟩
      · simp only [List.mem_map]
        rintro _ ⟨τ', hτ', rfl⟩
        rw [← Ty.sanitizeW_openBody hlen']
        exact (ihopen 0 (βs.map some)).1 τ' hτ' (hτs τ' hτ')
      · rw [← Ty.sanitizeW_openBody hlen']
        exact (ihopen 0 (βs.map some)).2 hτ
  | variants T τs V ihτ ihV =>
      intro h
      obtain ⟨hτs, ⟨T_d, hd, hlenτ, hV, hlen, hcomp⟩, hυs⟩ := Ty.WellFormedL.variants_iff.mp h
      rw [Ty.sanitizeW_variants, Ty.WellFormedL.variants_iff]
      refine ⟨?_, ⟨T_d, hd, by simpa using hlenτ, by simpa using hV, fun n υs h => ?_,
        fun n υs h k hk hk' => ?_⟩, ?_⟩
      · simp only [List.mem_map]
        rintro _ ⟨τ, hτ, rfl⟩
        exact ihτ τ hτ (hτs τ hτ)
      · obtain ⟨υs₀, h₀, rfl⟩ := Variants.lookup_map_optMap_eq_some.mp h
        simpa using hlen n υs₀ h₀
      · obtain ⟨υs₀, h₀, rfl⟩ := Variants.lookup_map_optMap_eq_some.mp h
        rw [List.length_map] at hk
        rw [← TypeDecl.sanitizeW_subst_field hD hd hk', List.getElem_map]
        exact Compat.sanitizeW_nil hD (hcomp n υs₀ h₀ k hk hk')
      · intro υs' hυs' υ' hυ'
        obtain ⟨υs, h₀, rfl⟩ := Variants.some_mem_map_optMap.mp hυs'
        obtain ⟨υ, hυ, rfl⟩ := List.mem_map.mp hυ'
        exact ihV υs h₀ υ hυ (hυs υs h₀ υ hυ)

/-- A closed value is compatible with its sanitized form, which is itself.
    (For a value with a dangling bound lifetime this fails: the rules of `Compat`
    only relate free lifetimes, `Compat-Refl` aside.) -/
theorem Ty.compat_sanitizeW {D : DeclCtx} {τ : Ty} (hc : τ.Closed) (A : List Nat) :
    Compat D τ (τ.sanitizeW δ A) := by
  rw [Ty.sanitizeW_of_LC τ A (Ty.closedIn_of_closed hc A)]
  exact .refl

/-- A closed value is layout-equivalent to its sanitized form, which is itself. -/
theorem Ty.layoutEquivalent_sanitizeW {D : DeclCtx} (τ : Ty) (A : List Nat)
    (hc : τ.Closed) : Ty.LayoutEquivalent D τ (τ.sanitizeW δ A) := by
  rw [Ty.sanitizeW_of_LC τ A (Ty.closedIn_of_closed hc A)]
  exact .refl rfl

/-! ### Contexts -/

/-! ### Sanitizing and lifetime maps -/

theorem LftVar.mapFree_sanitizeW (g : Option Lifetime → Option Lifetime) (A : List Nat)
    (α : Option LftVar) :
    LftVar.mapFree g (LftVar.sanitizeW δ A α) = LftVar.sanitizeW (g δ) A (LftVar.mapFree g α) := by
  rcases α with _ | ⟨α⟩ | ⟨d, i⟩
  · simp [LftVar.sanitizeW, LftVar.mapFree]
  · simp [LftVar.sanitizeW, LftVar.mapFree]
  · have hb : LftVar.mapFree g (some (.bound ⟨d, i⟩)) = some (.bound ⟨d, i⟩) := rfl
    cases hA : A[d]? with
    | none => simp only [LftVar.sanitizeW, hA, LftVar.mapFree_ofOpt, hb]
    | some m =>
        by_cases h : i < m
        · simp only [LftVar.sanitizeW, hA, h, ite_true, hb]
        · simp only [LftVar.sanitizeW, hA, h, ite_false, LftVar.mapFree_ofOpt, hb]

theorem LftVarConstraint.mapFree_sanitizeW (g : Option Lifetime → Option Lifetime)
    (A : List Nat) (C : List LftVarConstraint) :
    LftVarConstraint.mapFree g (LftVarConstraint.sanitizeW δ A C) =
      LftVarConstraint.sanitizeW (g δ) A (LftVarConstraint.mapFree g C) := by
  simp only [LftVarConstraint.mapFree, LftVarConstraint.sanitizeW, List.map_map,
    Function.comp_def, LftVar.mapFree_sanitizeW]

/-- Mapping the free lifetimes commutes with sanitizing, the filler being mapped too. -/
theorem Ty.mapOpt_sanitizeW (g : Option Lifetime → Option Lifetime) (τ : Ty) :
    ∀ A, (τ.sanitizeW δ A).mapOptLifetimes g = (τ.mapOptLifetimes g).sanitizeW (g δ) A := by
  have hlist : ∀ (τs : List Ty) (A : List Nat),
      (∀ τ ∈ τs, (τ.sanitizeW δ A).mapOptLifetimes g = (τ.mapOptLifetimes g).sanitizeW (g δ) A) →
      (τs.map (Ty.sanitizeW δ A)).map (Ty.mapOptLifetimes g) =
        (τs.map (Ty.mapOptLifetimes g)).map (Ty.sanitizeW (g δ) A) := by
    intro τs A ih
    simp only [List.map_map]
    exact List.map_congr_left (fun τ hτ => ih τ hτ)
  induction τ using Ty.induct with
  | lit => intro A; simp only [Ty.sanitizeW, Ty.mapOptLifetimes]
  | var => intro A; simp only [Ty.sanitizeW, Ty.mapOptLifetimes]
  | symbolic => intro A; simp only [Ty.sanitizeW, Ty.mapOptLifetimes]
  | tuple vs ih =>
      intro A
      simp only [Ty.sanitizeW, Ty.mapOptLifetimes, hlist vs A (fun v hv => ih v hv A)]
  | mutBorrow α p q ihp ihq =>
      intro A
      simp only [Ty.sanitizeW, Ty.mapOptLifetimes, ihp A, ihq A, LftVar.mapFree_sanitizeW]
  | shrBorrow α v ih =>
      intro A
      simp only [Ty.sanitizeW, Ty.mapOptLifetimes, ih A, LftVar.mapFree_sanitizeW]
  | mutLoan α v ih =>
      intro A
      simp only [Ty.sanitizeW, Ty.mapOptLifetimes, ih A, LftVar.mapFree_sanitizeW]
  | shrLoan α v ih =>
      intro A
      simp only [Ty.sanitizeW, Ty.mapOptLifetimes, ih A, LftVar.mapFree_sanitizeW]
  | resBorrow α p β f ihp ihf =>
      intro A
      simp only [Ty.sanitizeW, Ty.mapOptLifetimes, ihp A, ihf A, LftVar.mapFree_sanitizeW]
  | resLoan α p q β f ihp ihq ihf =>
      intro A
      simp only [Ty.sanitizeW, Ty.mapOptLifetimes, ihp A, ihq A, ihf A,
        LftVar.mapFree_sanitizeW]
  | box v ih => intro A; simp only [Ty.sanitizeW, Ty.mapOptLifetimes, ih A]
  | adt T αs vs ih =>
      intro A
      simp only [Ty.sanitizeW, Ty.mapOptLifetimes, hlist vs A (fun v hv => ih v hv A),
        List.map_map, Function.comp_def, LftVar.mapFree_sanitizeW]
  | cons T n ts vs iht ihv =>
      intro A
      simp only [Ty.sanitizeW, Ty.mapOptLifetimes, hlist ts A (fun v hv => iht v hv A),
        hlist vs A (fun v hv => ihv v hv A)]
  | bot v ih => intro A; simp only [Ty.sanitizeW, Ty.mapOptLifetimes, ih A]
  | fnPtr n C τs τ ihs ih =>
      intro A
      simp only [Ty.sanitizeW, Ty.mapOptLifetimes,
        hlist τs (n :: A) (fun v hv => ihs v hv (n :: A)), ih (n :: A),
        LftVarConstraint.mapFree_sanitizeW]
  | ifThenElse s a b iha ihb =>
      intro A; simp only [Ty.sanitizeW, Ty.mapOptLifetimes, iha A, ihb A]
  | variants T τs V ihτ ihV =>
      intro A
      rw [Ty.sanitizeW_variants, Ty.mapOptLifetimes_variants, Ty.mapOptLifetimes_variants,
        Ty.sanitizeW_variants, hlist τs A (fun v hv => ihτ v hv A),
        Variants.map_optMap_comm fun υs hυs => hlist υs A (fun v hv => ihV υs hυs v hv A)]

theorem LftVar.freeLifetimes_sanitizeW_subset (A : List Nat) (α : Option LftVar) :
    LftVar.freeLifetimes (LftVar.sanitizeW δ A α) ⊆
      LftVar.freeLifetimes α ∪ LftVar.freeLifetimes (LftVar.ofOpt δ) := by
  rcases α with _ | ⟨α⟩ | ⟨d, i⟩
  · simp [LftVar.sanitizeW]
  · simp [LftVar.sanitizeW]
  · simp only [LftVar.sanitizeW]
    cases A[d]? with
    | none => exact Finset.subset_union_right
    | some m =>
        simp only
        split
        · exact Finset.subset_union_left
        · exact Finset.subset_union_right

private theorem mem_foldl_unionW {α : Type*} (f : α → Finset Lifetime) (xs : List α)
    (a : Finset Lifetime) (b : Lifetime) :
    b ∈ xs.foldl (fun acc x => acc ∪ f x) a ↔ b ∈ a ∨ ∃ x ∈ xs, b ∈ f x := by
  induction xs generalizing a with
  | nil => simp
  | cons x xs ih => simp [List.foldl_cons, ih, or_assoc]

private theorem foldl_union_subsetW {α : Type*} (f g : α → Finset Lifetime) (xs : List α)
    (S : Finset Lifetime) (h : ∀ x ∈ xs, f x ⊆ g x ∪ S) :
    xs.foldl (fun acc x => acc ∪ f x) ∅ ⊆ xs.foldl (fun acc x => acc ∪ g x) ∅ ∪ S := by
  intro b hb
  rw [mem_foldl_unionW] at hb
  rcases hb with hb | ⟨x, hx, hb⟩
  · simp at hb
  · rcases Finset.mem_union.mp (h x hx hb) with hb | hb
    · exact Finset.mem_union_left _ ((mem_foldl_unionW g xs ∅ b).mpr (Or.inr ⟨x, hx, hb⟩))
    · exact Finset.mem_union_right _ hb

theorem LftVarConstraint.lifetimes_sanitizeW_subset (A : List Nat) (C : List LftVarConstraint) :
    LftVarConstraint.lifetimes (LftVarConstraint.sanitizeW δ A C) ⊆
      LftVarConstraint.lifetimes C ∪ LftVar.freeLifetimes (LftVar.ofOpt δ) := by
  have h := foldl_union_subsetW
    (fun c : LftVarConstraint => LftVar.freeLifetimes (LftVar.sanitizeW δ A c.shorter) ∪
      LftVar.freeLifetimes (LftVar.sanitizeW δ A c.longer))
    (fun c : LftVarConstraint => LftVar.freeLifetimes c.shorter ∪ LftVar.freeLifetimes c.longer)
    C (LftVar.freeLifetimes (LftVar.ofOpt δ)) (fun c _ => by
      have h₁ := LftVar.freeLifetimes_sanitizeW_subset (δ := δ) A c.shorter
      have h₂ := LftVar.freeLifetimes_sanitizeW_subset (δ := δ) A c.longer
      intro b hb
      simp only [Finset.mem_union] at hb ⊢
      rcases hb with hb | hb
      · rcases Finset.mem_union.mp (h₁ hb) with hb | hb <;> tauto
      · rcases Finset.mem_union.mp (h₂ hb) with hb | hb <;> tauto)
  simp only [LftVarConstraint.lifetimes, LftVarConstraint.sanitizeW, List.foldl_map,
    Finset.union_assoc] at h ⊢
  exact h

/-- The free lifetimes of a sanitized value: those of the value, and the filler. -/
theorem Ty.fullLifetimes_sanitizeW_subset (τ : Ty) :
    ∀ A, (τ.sanitizeW δ A).fullLifetimes ⊆
      τ.fullLifetimes ∪ LftVar.freeLifetimes (LftVar.ofOpt δ) := by
  have hlist : ∀ (τs : List Ty) (A : List Nat),
      (∀ τ ∈ τs, (τ.sanitizeW δ A).fullLifetimes ⊆
        τ.fullLifetimes ∪ LftVar.freeLifetimes (LftVar.ofOpt δ)) →
      (τs.map (Ty.sanitizeW δ A)).foldl (fun acc τ => acc ∪ τ.fullLifetimes) ∅ ⊆
        τs.foldl (fun acc τ => acc ∪ τ.fullLifetimes) ∅ ∪ LftVar.freeLifetimes (LftVar.ofOpt δ) := by
    intro τs A ih
    rw [List.foldl_map]
    exact foldl_union_subsetW _ _ τs _ ih
  have hα := LftVar.freeLifetimes_sanitizeW_subset (δ := δ)
  induction τ using Ty.induct with
  | lit => intro A; simp [Ty.sanitizeW, Ty.fullLifetimes]
  | var => intro A; simp [Ty.sanitizeW, Ty.fullLifetimes]
  | symbolic => intro A; simp [Ty.sanitizeW, Ty.fullLifetimes]
  | tuple vs ih =>
      intro A
      simpa only [Ty.sanitizeW, Ty.fullLifetimes] using hlist vs A (fun v hv => ih v hv A)
  | mutBorrow α p q ihp ihq =>
      intro A x hx
      simp only [Ty.sanitizeW, Ty.fullLifetimes, Finset.mem_union] at hx ⊢
      rcases hx with (hx | hx) | hx
      · rcases Finset.mem_union.mp (hα A α hx) with h | h <;> tauto
      · rcases Finset.mem_union.mp (ihp A hx) with h | h <;> tauto
      · rcases Finset.mem_union.mp (ihq A hx) with h | h <;> tauto
  | shrBorrow α v ih | mutLoan α v ih | shrLoan α v ih =>
      intro A x hx
      simp only [Ty.sanitizeW, Ty.fullLifetimes, Finset.mem_union] at hx ⊢
      rcases hx with hx | hx
      · rcases Finset.mem_union.mp (hα A α hx) with h | h <;> tauto
      · rcases Finset.mem_union.mp (ih A hx) with h | h <;> tauto
  | resBorrow α p β f ihp ihf =>
      intro A x hx
      simp only [Ty.sanitizeW, Ty.fullLifetimes, Finset.mem_union] at hx ⊢
      rcases hx with ((hx | hx) | hx) | hx
      · rcases Finset.mem_union.mp (hα A α hx) with h | h <;> tauto
      · rcases Finset.mem_union.mp (ihp A hx) with h | h <;> tauto
      · rcases Finset.mem_union.mp (hα A β hx) with h | h <;> tauto
      · rcases Finset.mem_union.mp (ihf A hx) with h | h <;> tauto
  | resLoan α p q β f ihp ihq ihf =>
      intro A x hx
      simp only [Ty.sanitizeW, Ty.fullLifetimes, Finset.mem_union] at hx ⊢
      rcases hx with (((hx | hx) | hx) | hx) | hx
      · rcases Finset.mem_union.mp (hα A α hx) with h | h <;> tauto
      · rcases Finset.mem_union.mp (ihp A hx) with h | h <;> tauto
      · rcases Finset.mem_union.mp (ihq A hx) with h | h <;> tauto
      · rcases Finset.mem_union.mp (hα A β hx) with h | h <;> tauto
      · rcases Finset.mem_union.mp (ihf A hx) with h | h <;> tauto
  | box v ih | bot v ih =>
      intro A; simpa only [Ty.sanitizeW, Ty.fullLifetimes] using ih A
  | adt T αs vs ih =>
      intro A x hx
      simp only [Ty.sanitizeW, Ty.fullLifetimes, Finset.mem_union] at hx ⊢
      rcases hx with hx | hx
      · simp only [List.mem_toFinset, List.mem_flatMap, List.mem_map] at hx
        obtain ⟨_, ⟨α, hαm, rfl⟩, hx⟩ := hx
        have hx' : x ∈ LftVar.freeLifetimes (LftVar.sanitizeW δ A α) := by
          simpa [LftVar.freeLifetimes] using hx
        rcases Finset.mem_union.mp (hα A α hx') with h | h
        · left; left
          simp only [List.mem_toFinset, List.mem_flatMap]
          exact ⟨α, hαm, by simpa [LftVar.freeLifetimes] using h⟩
        · right; exact h
      · rcases Finset.mem_union.mp (hlist vs A (fun v hv => ih v hv A) hx) with h | h <;> tauto
  | cons T n ts vs iht ihv =>
      intro A x hx
      simp only [Ty.sanitizeW, Ty.fullLifetimes, Finset.mem_union] at hx ⊢
      rcases hx with hx | hx
      · rcases Finset.mem_union.mp (hlist ts A (fun v hv => iht v hv A) hx) with h | h <;> tauto
      · rcases Finset.mem_union.mp (hlist vs A (fun v hv => ihv v hv A) hx) with h | h <;> tauto
  | fnPtr n C τs τ ihs ih =>
      intro A x hx
      simp only [Ty.sanitizeW, Ty.fullLifetimes, Finset.mem_union] at hx ⊢
      rcases hx with (hx | hx) | hx
      · rcases Finset.mem_union.mp (LftVarConstraint.lifetimes_sanitizeW_subset (n :: A) C hx)
          with h | h <;> tauto
      · rcases Finset.mem_union.mp (hlist τs (n :: A) (fun v hv => ihs v hv (n :: A)) hx)
          with h | h <;> tauto
      · rcases Finset.mem_union.mp (ih (n :: A) hx) with h | h <;> tauto
  | ifThenElse s a b iha ihb =>
      intro A x hx
      simp only [Ty.sanitizeW, Ty.fullLifetimes, Finset.mem_union] at hx ⊢
      rcases hx with hx | hx
      · rcases Finset.mem_union.mp (iha A hx) with h | h <;> tauto
      · rcases Finset.mem_union.mp (ihb A hx) with h | h <;> tauto
  | variants T τs V ihτ ihV =>
      intro A x hx
      rw [Ty.sanitizeW_variants, Ty.mem_fullLifetimes_variants] at hx
      rw [Finset.mem_union, Ty.mem_fullLifetimes_variants]
      rcases hx with hx | ⟨υs', hυs', υ', hυ', hx⟩
      · rcases Finset.mem_union.mp (hlist τs A (fun v hv => ihτ v hv A) hx) with h | h
        · exact .inl (.inl h)
        · exact .inr h
      · obtain ⟨υs, h₀, rfl⟩ := Variants.some_mem_map_optMap.mp hυs'
        obtain ⟨υ, hυ, rfl⟩ := List.mem_map.mp hυ'
        rcases Finset.mem_union.mp (ihV υs h₀ υ hυ A hx) with h | h
        · exact .inl (.inr ⟨υs, h₀, υ, hυ, h⟩)
        · exact .inr h

/-- Sanitizing commutes with erasing the layout annotations. -/
theorem Ty.eraseLayout_sanitizeW (τ : Ty) :
    ∀ A, (τ.sanitizeW δ A).eraseLayout = (τ.eraseLayout).sanitizeW δ A := by
  have hlist : ∀ (τs : List Ty) (A : List Nat), (∀ τ ∈ τs,
      (τ.sanitizeW δ A).eraseLayout = (τ.eraseLayout).sanitizeW δ A) →
      (τs.map (Ty.sanitizeW δ A)).map Ty.eraseLayout =
        (τs.map Ty.eraseLayout).map (Ty.sanitizeW δ A) := by
    intro τs A ih
    simp only [List.map_map]
    exact List.map_congr_left fun τ hτ => ih τ hτ
  induction τ using Ty.induct with
  | lit | var | symbolic => intro A; simp only [Ty.sanitizeW, Ty.eraseLayout]
  | tuple vs ih =>
      intro A
      simp only [Ty.sanitizeW, Ty.eraseLayout, hlist vs A (fun v hv => ih v hv A)]
  | mutBorrow α p q ihp ihq =>
      intro A; simp only [Ty.sanitizeW, Ty.eraseLayout, ihp A, ihq A]
  | shrBorrow α v ih => intro A; simp only [Ty.sanitizeW, Ty.eraseLayout, ih A]
  | mutLoan α v ih => intro A; simp only [Ty.sanitizeW, Ty.eraseLayout, ih A]
  | shrLoan α v ih => intro A; simp only [Ty.sanitizeW, Ty.eraseLayout, ih A]
  | resBorrow α p β f ihp ihf =>
      intro A; simp only [Ty.sanitizeW, Ty.eraseLayout, ihp A, ihf A]
  | resLoan α p q β f ihp ihq ihf =>
      intro A; simp only [Ty.sanitizeW, Ty.eraseLayout, ihp A, ihq A, ihf A]
  | box v ih => intro A; simp only [Ty.sanitizeW, Ty.eraseLayout, ih A]
  | bot v _ => intro A; simp only [Ty.sanitizeW, Ty.eraseLayout, List.map_nil]
  | adt T αs vs ih =>
      intro A
      simp only [Ty.sanitizeW, Ty.eraseLayout, hlist vs A (fun v hv => ih v hv A)]
  | cons T n ts vs _ ihv =>
      intro A
      simp only [Ty.sanitizeW, Ty.eraseLayout, List.map_nil,
        hlist vs A (fun v hv => ihv v hv A)]
  | fnPtr n C τs τ ihs ih =>
      intro A
      simp only [Ty.sanitizeW, Ty.eraseLayout,
        hlist τs (n :: A) (fun v hv => ihs v hv (n :: A)), ih (n :: A)]
  | ifThenElse s a b iha ihb =>
      intro A; simp only [Ty.sanitizeW, Ty.eraseLayout, iha A, ihb A]
  | variants T τs V _ ihV =>
      intro A
      rw [Ty.sanitizeW_variants, Ty.eraseLayout_variants, Ty.eraseLayout_variants,
        Ty.sanitizeW_variants, List.map_nil,
        Variants.map_optMap_comm fun υs hυs => hlist υs A (fun v hv => ihV υs hυs v hv A)]

/-- The lifetimes of a sanitized value (outside its layout annotations): those of the
    value, and the filler. -/
theorem Ty.lifetimes_sanitizeW_subset (τ : Ty) (A : List Nat) :
    (τ.sanitizeW δ A).lifetimes ⊆ τ.lifetimes ∪ LftVar.freeLifetimes (LftVar.ofOpt δ) := by
  intro x hx
  rw [← Ty.lifetimes_eraseLayout_eq, Ty.eraseLayout_sanitizeW] at hx
  rcases Finset.mem_union.mp (Ty.fullLifetimes_sanitizeW_subset τ.eraseLayout A
    (Ty.lifetimes_subset_fullLifetimes _ hx)) with h | h
  · exact Finset.mem_union_left _ (Ty.fullLifetimes_eraseLayout τ x h)
  · exact Finset.mem_union_right _ h

/-- The `Subtype-FnPtr` case of `subtypeBlock_sanitizeW`: the premises of the source rule,
    sanitized with the filler `replace_dead(Γ, γ, δ)`, are the premises of the rule for the
    `δ`-sanitized pointers (up to re-choosing `γ` and `β⃗`). -/
theorem SubtypeM.fnPtr_sanitizeW {D : DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx} {Α : LftSet} {m :
    SubtypeMode}
    {τ_fn τ'_fn : Ty} {γ η : Lifetime} {n n' : Nat} {C C' : List LftVarConstraint}
    {τs τs' : List Ty} {τ τ' : Ty} {βs ιs : List Lifetime}
    (hγ : γ ∉ Γ.lifetimes ∪ τ_fn.lifetimes ∪ τ'_fn.lifetimes)
    (hv₀ : Ty.replaceDead Γ γ τ_fn = .fnPtr n C τs τ)
    (hv₁ : Ty.replaceDead Γ γ τ'_fn = .fnPtr n' C' τs' τ')
    (hlen : τs.length = τs'.length)
    (hfr : Fresh n' βs ((Γ.freshBelow γ).lifetimes ∪ τ_fn.lifetimes ∪ τ'_fn.lifetimes))
    (hcl' : LftVarConstraint.Closed (LftVarConstraint.open (βs.map some) 0 C'))
    (hη : η ∉ ((Γ.freshBelow γ).extend βs (LftVarConstraint.openFree (βs.map some) C')).lifetimes ∪
      τ_fn.lifetimes ∪ τ'_fn.lifetimes)
    (hιlen : ιs.length = n) (hιlive : ∀ ι ∈ ιs, LftLive (((Γ.freshBelow γ).extend βs (LftVarConstraint.openFree (βs.map some) C')).freshBelow η) ι)
    (hcl : LftVarConstraint.Closed (LftVarConstraint.open (ιs.map some) 0 C))
    (hsat : (((Γ.freshBelow γ).extend βs (LftVarConstraint.openFree (βs.map some) C')).freshBelow η).SatisfiesList
      (LftVarConstraint.openFree (ιs.map some) C))
    (ihargs : ∀ k (hk : k < τs.length) (ε : Option Lifetime),
      SubtypeM D Δ (((Γ.freshBelow γ).extend βs (LftVarConstraint.openFree (βs.map some)
          C')).freshBelow η) ∅ .fnptr
        (((τs'[k]'(hlen ▸ hk)).open (βs.map some)).sanitizeW ε [])
        ((τs[k].open (ιs.map some)).sanitizeW ε []))
    (ihret : ∀ ε : Option Lifetime,
      SubtypeM D Δ (((Γ.freshBelow γ).extend βs (LftVarConstraint.openFree (βs.map some)
          C')).freshBelow η) ∅ .fnptr
        ((τ.open (ιs.map some)).sanitizeW ε []) ((τ'.open (βs.map some)).sanitizeW ε []))
    (δ : Option Lifetime) :
    SubtypeM D Δ Γ Α m (τ_fn.sanitizeW δ []) (τ'_fn.sanitizeW δ []) := by
  have hβn : (βs.map some).length = n' := by simpa using hfr.1
  have hιn : (ιs.map some).length = n := by simpa using hιlen
  -- `η` avoids `Γ' = Γ.freshBelow γ` (the premise context kills nothing)
  have hηΓ : η ∉ (Γ.freshBelow γ).lifetimes := by
    have hv₁r : τ'_fn.mapOptLifetimes (Γ.replaceDead γ) = .fnPtr n' C' τs' τ' := hv₁
    obtain ⟨C₁, τs₁, τ₁, hτ'⟩ := Ty.eq_fnPtr_of_mapOptLifetimes hv₁r
    rw [hτ'] at hv₁r
    simp only [Ty.mapOptLifetimes, Ty.fnPtr.injEq] at hv₁r
    obtain ⟨-, hC', -, -⟩ := hv₁r
    subst hC'
    exact (fnPrem_δ_fresh hcl' (fun hm => hη (Finset.mem_union_left _
      (Finset.mem_union_left _ hm)))).1
  obtain ⟨x₀, hx₀⟩ := Lifetime.exists_fresh (Γ.lifetimes ∪ insert γ βs.toFinset ∪ {η})
  have hx₀Γ : x₀ ∉ Γ.live := fun h =>
    hx₀ (Finset.mem_union_left _ (Finset.mem_union_left _ (LftCtx.live_sub_lifetimes Γ x₀ h)))
  -- the filler `δ₀` has the image of `δ` under every `substDead`, and avoids `γ` and `β⃗`
  let δ₀ : Option Lifetime := if LftDead Γ δ then some x₀ else δ
  have hδ₀ : ∀ γ₁, Γ.replaceDead γ₁ δ₀ = Γ.replaceDead γ₁ δ := by
    intro γ₁
    by_cases hd : LftDead Γ δ
    · simp only [δ₀, ite_eq_left hd, LftCtx.replaceDead, ite_eq_left (LftDead.dead rfl hx₀Γ)]
    · simp only [δ₀, ite_eq_right hd]
  have hδ₀av : ∀ y ∈ LftVar.freeLifetimes (LftVar.ofOpt δ₀), y ≠ γ ∧ y ∉ βs ∧ y ≠ η := by
    intro y hy
    by_cases hd : LftDead Γ δ
    · simp only [δ₀, ite_eq_left hd, LftVar.freeLifetimes_ofOpt, Option.toList_some,
        List.toFinset_cons, List.toFinset_nil, insert_empty_eq, Finset.mem_singleton] at hy
      subst hy
      refine ⟨fun h => hx₀ (Finset.mem_union_left _ (Finset.mem_union_right _ (h ▸ Finset.mem_insert_self _ _))), fun h =>
        hx₀ (Finset.mem_union_left _ (Finset.mem_union_right _ (Finset.mem_insert_of_mem (List.mem_toFinset.mpr h)))),
        fun h => hx₀ (Finset.mem_union_right _ (Finset.mem_singleton.mpr h))⟩
    · simp only [δ₀, ite_eq_right hd] at hy
      rcases δ with _ | z
      · exact absurd (LftDead.emptyDead rfl) hd
      · simp only [LftVar.freeLifetimes_ofOpt, Option.toList_some, List.toFinset_cons,
          List.toFinset_nil, insert_empty_eq, Finset.mem_singleton] at hy
        subst hy
        have hz : y ∈ Γ.live := by
          by_contra hn
          exact hd (LftDead.dead rfl hn)
        refine ⟨fun h => hγ (by
          subst h
          simp only [Finset.mem_union]
          exact Or.inl (Or.inl (LftCtx.live_sub_lifetimes Γ _ hz))), fun h => ?_,
          fun h => hηΓ (h ▸ LftCtx.live_sub_lifetimes _ _ (Finset.mem_insert_of_mem hz))⟩
        exact hfr.not_mem h (by
          simp only [Finset.mem_union]
          exact Or.inl (Or.inl (LftCtx.live_sub_lifetimes (Γ.freshBelow γ) y
            (Finset.mem_insert_of_mem hz))))
  have hv₀' : τ_fn.mapOptLifetimes (Γ.replaceDead γ) = .fnPtr n C τs τ := hv₀
  have hv₁' : τ'_fn.mapOptLifetimes (Γ.replaceDead γ) = .fnPtr n' C' τs' τ' := hv₁
  have hf₀ : (τ_fn.sanitizeW δ₀ []).mapOptLifetimes (Γ.replaceDead γ) = .fnPtr n
      (LftVarConstraint.sanitizeW (Γ.replaceDead γ δ) [n] C) (τs.map (Ty.sanitizeW (Γ.replaceDead γ δ) [n]))
      (τ.sanitizeW (Γ.replaceDead γ δ) [n]) := by
    rw [Ty.mapOpt_sanitizeW, hδ₀, hv₀']
    simp only [Ty.sanitizeW]
  have hf₁ : (τ'_fn.sanitizeW δ₀ []).mapOptLifetimes (Γ.replaceDead γ) = .fnPtr n'
      (LftVarConstraint.sanitizeW (Γ.replaceDead γ δ) [n'] C')
      (τs'.map (Ty.sanitizeW (Γ.replaceDead γ δ) [n'])) (τ'.sanitizeW (Γ.replaceDead γ δ) [n']) := by
    rw [Ty.mapOpt_sanitizeW, hδ₀, hv₁']
    simp only [Ty.sanitizeW]
  have hprem : FnPremAt (ModeR D Δ .fnptr) (Γ.freshBelow γ) n βs η
      (LftVarConstraint.sanitizeW (Γ.replaceDead γ δ) [n] C)
      (τs.map (Ty.sanitizeW (Γ.replaceDead γ δ) [n])) (τ.sanitizeW (Γ.replaceDead γ δ) [n])
      (LftVarConstraint.sanitizeW (Γ.replaceDead γ δ) [n'] C')
      (τs'.map (Ty.sanitizeW (Γ.replaceDead γ δ) [n'])) (τ'.sanitizeW (Γ.replaceDead γ δ) [n']) := by
    refine ⟨by simpa using hlen, ?_, ιs, hιlen, ?_, ?_, ?_, fun k hk => ?_, ?_⟩
    · rw [LftVarConstraint.openBody_sanitizeW_of_closed hβn hcl']; exact hcl'
    · rw [LftVarConstraint.openFree_sanitizeW_of_closed hβn hcl']; exact hιlive
    · rw [LftVarConstraint.openBody_sanitizeW_of_closed hιn hcl]; exact hcl
    · rw [LftVarConstraint.openFree_sanitizeW_of_closed hβn hcl',
        LftVarConstraint.openFree_sanitizeW_of_closed hιn hcl]
      exact hsat
    · have hk' : k < τs.length := by simpa using hk
      simp only [ModeR, List.getElem_map]
      rw [LftVarConstraint.openFree_sanitizeW_of_closed hβn hcl',
        ← Ty.sanitizeW_openBody hβn, ← Ty.sanitizeW_openBody hιn]
      exact ihargs k hk' (Γ.replaceDead γ δ)
    · simp only [ModeR]
      rw [LftVarConstraint.openFree_sanitizeW_of_closed hβn hcl',
        ← Ty.sanitizeW_openBody hβn, ← Ty.sanitizeW_openBody hιn]
      exact ihret (Γ.replaceDead γ δ)
  have havoid : ∀ (v : Ty) {y : Lifetime}, y ∈ (v.sanitizeW δ₀ []).lifetimes →
      y ∈ v.lifetimes ∨ (y ≠ γ ∧ y ∉ βs ∧ y ≠ η) := by
    intro v y hy
    rcases Finset.mem_union.mp (Ty.lifetimes_sanitizeW_subset v [] hy) with h | h
    · exact Or.inl h
    · exact Or.inr (hδ₀av y h)
  have hγ₀ : γ ∉ Γ.lifetimes ∪ (τ_fn.sanitizeW δ₀ []).lifetimes ∪
      (τ'_fn.sanitizeW δ₀ []).lifetimes := by
    intro hm
    simp only [Finset.mem_union] at hm hγ
    rcases hm with (hm | hm) | hm
    · exact hγ (Or.inl (Or.inl hm))
    · rcases havoid τ_fn hm with h | h
      · exact hγ (Or.inl (Or.inr h))
      · exact h.1 rfl
    · rcases havoid τ'_fn hm with h | h
      · exact hγ (Or.inr h)
      · exact h.1 rfl
  have hβ₀ : Fresh n' βs ((Γ.freshBelow γ).lifetimes ∪ (τ_fn.sanitizeW δ₀ []).lifetimes ∪
      (τ'_fn.sanitizeW δ₀ []).lifetimes) := by
    refine ⟨hfr.1, hfr.2.1, ?_⟩
    rw [Finset.eq_empty_iff_forall_notMem]
    intro y hy
    obtain ⟨hyβ, hyX⟩ := Finset.mem_inter.mp hy
    have hyβ' : y ∈ βs := List.mem_toFinset.mp hyβ
    have hno := hfr.not_mem hyβ'
    simp only [Finset.mem_union] at hyX hno
    rcases hyX with (h | h) | h
    · exact hno (Or.inl (Or.inl h))
    · rcases havoid τ_fn h with h | h
      · exact hno (Or.inl (Or.inr h))
      · exact h.2.1 hyβ'
    · rcases havoid τ'_fn h with h | h
      · exact hno (Or.inr h)
      · exact h.2.1 hyβ'
  have hη₀ : η ∉ ((Γ.freshBelow γ).extend βs (LftVarConstraint.openFree (βs.map some)
      (LftVarConstraint.sanitizeW (Γ.replaceDead γ δ) [n'] C'))).lifetimes ∪
      (τ_fn.sanitizeW δ₀ []).lifetimes ∪ (τ'_fn.sanitizeW δ₀ []).lifetimes := by
    rw [LftVarConstraint.openFree_sanitizeW_of_closed hβn hcl']
    intro hm
    simp only [Finset.mem_union] at hm hη
    rcases hm with (hm | hm) | hm
    · exact hη (Or.inl (Or.inl hm))
    · rcases havoid τ_fn hm with h | h
      · exact hη (Or.inl (Or.inr h))
      · exact h.2.2 rfl
    · rcases havoid τ'_fn hm with h | h
      · exact hη (Or.inr h)
      · exact h.2.2 rfl
  have hrel := FnRel.of_at (ModeR.ops D Δ .fnptr) hγ₀ hf₀ hf₁ hβ₀ hη₀ hprem
  obtain ⟨γ', hγ'⟩ := Lifetime.exists_fresh (Γ.lifetimes ∪ (τ_fn.sanitizeW δ₀ []).fullLifetimes ∪
    (τ'_fn.sanitizeW δ₀ []).fullLifetimes ∪
    ((τ_fn.sanitizeW δ []).fullLifetimes ∪ (τ'_fn.sanitizeW δ []).fullLifetimes))
  obtain ⟨n₂, n₂', C₂, C₂', τs₂, τs₂', τ₂, τ₂', h₂, h₂', hall⟩ :=
    hrel γ' (fun h => hγ' (Finset.mem_union_left _ h))
  have hsame : ∀ v : Ty, (v.sanitizeW δ []).mapOptLifetimes (Γ.replaceDead γ') =
      (v.sanitizeW δ₀ []).mapOptLifetimes (Γ.replaceDead γ') := fun v => by
    rw [Ty.mapOpt_sanitizeW, Ty.mapOpt_sanitizeW, hδ₀]
  obtain ⟨βs', hβs'⟩ := Fresh.exists ((Γ.freshBelow γ').lifetimes ∪
    (τ_fn.sanitizeW δ₀ []).fullLifetimes ∪ (τ'_fn.sanitizeW δ₀ []).fullLifetimes ∪
    ((τ_fn.sanitizeW δ []).fullLifetimes ∪ (τ'_fn.sanitizeW δ []).fullLifetimes)) n₂'
  obtain ⟨η', hη'⟩ := Lifetime.exists_fresh (((Γ.freshBelow γ').extend βs'
    (LftVarConstraint.openFree (βs'.map some) C₂')).lifetimes ∪
    (τ_fn.sanitizeW δ₀ []).fullLifetimes ∪ (τ'_fn.sanitizeW δ₀ []).fullLifetimes ∪
    ((τ_fn.sanitizeW δ []).fullLifetimes ∪ (τ'_fn.sanitizeW δ []).fullLifetimes))
  obtain ⟨hlen₂, hcl₂', ιs₂, hιlen₂, hlive₂, hcl₂, hsat₂, hargs₂, hret₂⟩ :=
    hall βs' (hβs'.mono (fun x hx => Finset.mem_union_left _ hx)) η'
      (fun h => hη' (Finset.mem_union_left _ h))
  have hγ'f : γ' ∉ Γ.lifetimes ∪ (τ_fn.sanitizeW δ []).fullLifetimes ∪
      (τ'_fn.sanitizeW δ []).fullLifetimes := fun h => hγ' (by
    rcases Finset.mem_union.mp h with h | h
    · rcases Finset.mem_union.mp h with h | h
      · exact Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_left _ h))
      · exact Finset.mem_union_right _ (Finset.mem_union_left _ h)
    · exact Finset.mem_union_right _ (Finset.mem_union_right _ h))
  have hβf : Fresh n₂' βs' ((Γ.freshBelow γ').lifetimes ∪ (τ_fn.sanitizeW δ []).fullLifetimes ∪
      (τ'_fn.sanitizeW δ []).fullLifetimes) := hβs'.mono (fun x hx => by
    rcases Finset.mem_union.mp hx with hx | hx
    · rcases Finset.mem_union.mp hx with hx | hx
      · exact Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_left _ hx))
      · exact Finset.mem_union_right _ (Finset.mem_union_left _ hx)
    · exact Finset.mem_union_right _ (Finset.mem_union_right _ hx))
  have hηf : η' ∉ ((Γ.freshBelow γ').extend βs'
      (LftVarConstraint.openFree (βs'.map some) C₂')).lifetimes ∪
      (τ_fn.sanitizeW δ []).fullLifetimes ∪ (τ'_fn.sanitizeW δ []).fullLifetimes := fun h => hη' (by
    rcases Finset.mem_union.mp h with h | h
    · rcases Finset.mem_union.mp h with h | h
      · exact Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_left _ h))
      · exact Finset.mem_union_right _ (Finset.mem_union_left _ h)
    · exact Finset.mem_union_right _ (Finset.mem_union_right _ h))
  have hr₀ : Ty.replaceDead Γ γ' (τ_fn.sanitizeW δ []) = .fnPtr n₂ C₂ τs₂ τ₂ :=
    (hsame τ_fn).trans h₂
  have hr₁ : Ty.replaceDead Γ γ' (τ'_fn.sanitizeW δ []) = .fnPtr n₂' C₂' τs₂' τ₂' :=
    (hsame τ'_fn).trans h₂'
  exact SubtypeM.fnPtrOld (Ty.not_mem_union_lifetimes_of_full hγ'f) rfl hr₀ hr₁ hlen₂
      (hβf.mono (Ty.union_lifetimes_subset_fullLifetimes _ _ _)) hcl₂' rfl
    (Ty.not_mem_union_lifetimes_of_full hηf) rfl hιlen₂ hlive₂ hcl₂ hsat₂ hargs₂ hret₂

/-- Compatibility survives sanitizing both sides. -/
theorem Compat.sanitizeW {D : DeclCtx} (hD : D.WellFormed) {τ τ' : Ty}
    (h : Compat D τ τ') :
    Compat D (τ.sanitizeW δ []) (τ'.sanitizeW δ []) :=
  Compat.sanitizeW_nil hD h

/-- **Sanitizing preserves subtyping** between well-formed values.

    Every dangling bound lifetime becomes `∅`; the opened contexts of
    function-pointer rules only kill more lifetimes, and lifetime comparisons
    on a dangling bound lifetime only ever relate it to itself or to dead
    lifetimes. -/
theorem subtypeMBlock_sanitizeW {D : DeclCtx} {Δ : TyVarCtx} (hD : D.WellFormed) :
    (∀ {Γ : LftCtx} {Α : LftSet} {m : SubtypeMode} {v₀ v₁ : Ty}
      (h : SubtypeM D Δ Γ Α m v₀ v₁),
      (fun Γ Α m v₀ v₁ _ =>
        ∀ {δ : Option Lifetime}, SubtypeM D Δ Γ Α m (v₀.sanitizeW δ []) (v₁.sanitizeW δ [])) Γ Α m
            v₀ v₁ h) ∧
    (∀ {Γ : LftCtx} {Α : LftSet} {inside : Bool} {v : Ty}
      (h : Forgettable D Δ Γ Α inside v),
      (fun Γ Α inside v _ =>
        ∀ {δ : Option Lifetime}, Forgettable D Δ Γ Α inside (v.sanitizeW δ [])) Γ Α inside v h) :=
            by
  refine ⟨@SubtypeM.recAll D Δ
      (fun Γ Α m v₀ v₁ _ =>
        ∀ {δ : Option Lifetime}, SubtypeM D Δ Γ Α m (v₀.sanitizeW δ []) (v₁.sanitizeW δ []))
      (fun Γ m p τ τ' _ =>
        ∀ {δ : Option Lifetime}, SubtypeMV D Δ Γ m p (τ.sanitizeW δ []) (τ'.sanitizeW δ []))
      (fun Γ Α inside v _ =>
        ∀ {δ : Option Lifetime}, Forgettable D Δ Γ Α inside (v.sanitizeW δ []))
      ?refl ?transRule ?literalValue ?mutBorrow ?shrBorrow ?mutLoan
      ?shrLoan ?resBorrow ?resBorrowActivate ?resBorrowRight ?resLoan ?resLoanActivate
      ?resLoanDeadRight ?shrLoanSubsumed ?box ?tuple ?bot ?mutLoanDeadLeft
      ?shrLoanDeadLeft ?mutLoanRightForget ?mutLoanRight ?shrLoanRight
      ?mutBorrowDeadRight ?shrBorrowDeadRight ?adt ?cons ?consAdt
      ?adtStruct ?fnPtr ?symbolicElim ?symbolicSubtype ?ifThenElse ?variants ?consVariants
          ?variantsCons ?variantsAdt
      ?sharedShrLoanLeft ?sharedBot
      ?sharedMutBorrowDeadRight ?sharedShrBorrowDeadRight
      ?sharedMutLoanRight ?sharedResLoan ?sharedResLoanActivate
      ?covariant ?contravariant ?invariant ?fSubtype ?fVar ?fBox ?fTuple ?fLit ?fMutBorrow ?fShrBorrow
      ?fMutLoan ?fShrLoan ?fResBorrow ?fResLoan ?fAdt ?fCons ?fStruct ?fBot ?fFnPtr
      ?fSymbolic ?fIfThenElse ?fVariants,
    @Forgettable.recAll D Δ
      (fun Γ Α m v₀ v₁ _ =>
        ∀ {δ : Option Lifetime}, SubtypeM D Δ Γ Α m (v₀.sanitizeW δ []) (v₁.sanitizeW δ []))
      (fun Γ m p τ τ' _ =>
        ∀ {δ : Option Lifetime}, SubtypeMV D Δ Γ m p (τ.sanitizeW δ []) (τ'.sanitizeW δ []))
      (fun Γ Α inside v _ =>
        ∀ {δ : Option Lifetime}, Forgettable D Δ Γ Α inside (v.sanitizeW δ []))
      ?refl ?transRule ?literalValue ?mutBorrow ?shrBorrow ?mutLoan
      ?shrLoan ?resBorrow ?resBorrowActivate ?resBorrowRight ?resLoan ?resLoanActivate
      ?resLoanDeadRight ?shrLoanSubsumed ?box ?tuple ?bot ?mutLoanDeadLeft
      ?shrLoanDeadLeft ?mutLoanRightForget ?mutLoanRight ?shrLoanRight
      ?mutBorrowDeadRight ?shrBorrowDeadRight ?adt ?cons ?consAdt
      ?adtStruct ?fnPtr ?symbolicElim ?symbolicSubtype ?ifThenElse ?variants ?consVariants
          ?variantsCons ?variantsAdt
      ?sharedShrLoanLeft ?sharedBot
      ?sharedMutBorrowDeadRight ?sharedShrBorrowDeadRight
      ?sharedMutLoanRight ?sharedResLoan ?sharedResLoanActivate
      ?covariant ?contravariant ?invariant ?fSubtype ?fVar ?fBox ?fTuple ?fLit ?fMutBorrow ?fShrBorrow
      ?fMutLoan ?fShrLoan ?fResBorrow ?fResLoan ?fAdt ?fCons ?fStruct ?fBot ?fFnPtr
      ?fSymbolic ?fIfThenElse ?fVariants⟩
  case literalValue =>
      intros; rename_i he₀ he₁ δ
      subst he₀; subst he₁
      simp only [Ty.sanitizeW, Literal.Val.toType]
      exact .literalValue rfl rfl
  case symbolicElim =>
      intros; rename_i he₀ he₁ hne δ
      subst he₀; subst he₁
      simp only [Ty.sanitizeW]
      exact .symbolicElim rfl rfl hne
  case symbolicSubtype =>
      intros; rename_i he₀ he₁ hne hs ih δ
      subst he₀; subst he₁
      simp only [Ty.sanitizeW]
      exact .symbolicSubtype rfl rfl hne
        (by simpa only [Ty.sanitizeW, LftVar.sanitizeW_bind_free, LftVar.map_sanitizeW_ofOpt] using
          ih (δ := δ))
  case ifThenElse =>
      intros; rename_i he₀ he₁ hs₀ hs₁ ih₀ ih₁ δ
      subst he₀; subst he₁
      simp only [Ty.sanitizeW]
      exact .ifThenElse rfl rfl (ih₀) (ih₁)
  case fSymbolic =>
      intros; subst_vars
      simp only [Ty.sanitizeW]
      exact .symbolic rfl
  case fIfThenElse =>
      intros; rename_i he hs₀ hs₁ ih₀ ih₁ δ
      subst he
      simp only [Ty.sanitizeW]
      exact .ifThenElse rfl (ih₀) (ih₁)
  case resLoan =>
      intros; rename_i he₀ he₁ hα hβ _ _ _ ihp ihc ihf δ
      subst he₀; subst he₁
      simp only [Ty.sanitizeW, LftVar.sanitizeW_bind_free]
      have hp := ihp (δ := δ)
      exact .resLoan rfl rfl hα hβ hp
        ((ihc)) (ihf)
  case resBorrow =>
      intros; rename_i he₀ he₁ hα hβ _ _ ihp ihf δ
      subst he₀; subst he₁
      simp only [Ty.sanitizeW, LftVar.sanitizeW_bind_free]
      have hf := ihf (δ := δ)
      exact .resBorrow rfl rfl hα hβ
        ((ihp)) hf
  case resLoanActivate =>
      intros; rename_i he₀ he₁ hne hd hcf _ ih δ
      subst he₀; subst he₁
      simp only [Ty.sanitizeW, LftVar.sanitizeW_bind_free]
      apply SubtypeM.resLoanActivate rfl rfl hne hd (Compat.sanitizeW hD hcf)
      simpa only [Ty.sanitizeW, LftVar.sanitizeW_bind_free, LftVar.map_sanitizeW_ofOpt] using
        ih
  case resBorrowActivate =>
      intros; rename_i he₀ he₁ hne hd δ
      subst he₀; subst he₁
      simp only [Ty.sanitizeW, LftVar.sanitizeW_bind_free]
      exact .resBorrowActivate rfl rfl hne hd
  case resLoanDeadRight =>
      intros; rename_i he₀ he₁ hne hd hpc hcf δ
      subst he₀; subst he₁
      simp only [Ty.sanitizeW, LftVar.sanitizeW_bind_free]
      exact .resLoanDeadRight rfl rfl hne hd (Compat.sanitizeW hD hpc) (Compat.sanitizeW hD hcf)
  case resBorrowRight =>
      intros; rename_i he₀ he₁ δ
      subst he₀; subst he₁
      simp only [Ty.sanitizeW, LftVar.sanitizeW_bind_free]
      exact .resBorrowRight rfl rfl
  case fResLoan =>
      intros; rename_i hv _ _ ihc ihf δ
      subst hv
      simp only [Ty.sanitizeW, LftVar.sanitizeW_bind_free]
      apply Forgettable.resLoan rfl
      · simpa only [Ty.sanitizeW, LftVar.sanitizeW_bind_free, LftVar.map_sanitizeW_ofOpt] using
          ihc
      · simpa only [Ty.sanitizeW, LftVar.sanitizeW_bind_free, LftVar.map_sanitizeW_ofOpt] using
          ihf
  case fResBorrow =>
      intros; rename_i hv _ ih δ
      subst hv
      simp only [Ty.sanitizeW, LftVar.sanitizeW_bind_free]
      apply Forgettable.resBorrow rfl
      simpa only [Ty.sanitizeW, LftVar.sanitizeW_bind_free, LftVar.map_sanitizeW_ofOpt] using
        ih
  case refl =>
      intros; rename_i he₀ δ
      exact .reflOld (by rw [he₀])
  case transRule =>
      intros; rename_i hs₀ _ ih₀ ih₁ δ
      exact SubtypeM.trans (ih₀) (ih₁)
  case mutBorrow =>
      intros; rename_i hv₀ hv₁ hge _ _ ihp ihc δ
      subst hv₀; subst hv₁
      simp only [Ty.sanitizeW, LftVar.sanitizeW_bind_free]
      have hsp := ihp (δ := δ)
      exact .mutBorrow rfl rfl hge hsp
        ((ihc))
  case shrBorrow =>
      intros; rename_i hv₀ hv₁ hge _ ihs δ
      subst hv₀; subst hv₁
      simp only [Ty.sanitizeW, LftVar.sanitizeW_bind_free]
      exact .shrBorrow rfl rfl hge (ihs)
  case mutLoan =>
      intros; rename_i hv₀ hv₁ hle _ ih δ
      subst hv₀; subst hv₁
      simp only [Ty.sanitizeW, LftVar.sanitizeW_bind_free]
      exact .mutLoan rfl rfl hle (ih)
  case shrLoan =>
      intros; rename_i hv₀ hv₁ hle _ ih δ
      subst hv₀; subst hv₁
      simp only [Ty.sanitizeW, LftVar.sanitizeW_bind_free]
      have hin := ih (δ := δ)
      exact .shrLoanOld rfl rfl hle hin
  case shrLoanSubsumed =>
      intros; rename_i hv₀ hv₁ hne hmem hle _ ih δ
      subst hv₀; subst hv₁
      simp only [Ty.sanitizeW, LftVar.sanitizeW_bind_free]
      exact .shrLoanSubsumedOld rfl rfl hne hmem
        hle (ih)
  case box =>
      intros; rename_i hv₀ hv₁ _ ih δ
      subst hv₀; subst hv₁
      simp only [Ty.sanitizeW]
      exact .box rfl rfl (ih)
  case tuple =>
      intros; rename_i hv₀ hv₁ hlen _ ih δ
      subst hv₀; subst hv₁
      simp only [Ty.sanitizeW]
      refine .tuple rfl rfl (by simpa using hlen) (fun i hi => ?_)
      simp only [List.length_map] at hi
      simp only [List.getElem_map]
      exact ih i hi
  case bot =>
      intros; rename_i hv₀ hv₁ _ hcp hbot ihf δ
      subst hv₀; subst hv₁
      simp only [Ty.sanitizeW]
      refine .botOld rfl rfl (ihf) (Compat.sanitizeW hD hcp) fun hm => ?_
      obtain ⟨τ'', rfl⟩ := hbot hm
      simp only [Ty.sanitizeW]
      exact ⟨_, rfl⟩
  case mutLoanDeadLeft =>
      intros; rename_i hv₀ hv₁ hne hdead _ ih δ
      subst hv₀; subst hv₁
      simp only [Ty.sanitizeW, LftVar.sanitizeW_bind_free]
      exact .mutLoanDeadLeftOld rfl rfl hne hdead (ih)
  case shrLoanDeadLeft =>
      intros; rename_i hv₀ hv₁ hne hdead _ ih δ
      subst hv₀; subst hv₁
      simp only [Ty.sanitizeW, LftVar.sanitizeW_bind_free]
      exact .shrLoanDeadLeftOld rfl rfl hne hdead (ih)
  case mutLoanRightForget =>
      intros; rename_i hv₀ hv₁ hne _ _ ihsub ihf δ
      subst hv₀; subst hv₁
      simp only [Ty.sanitizeW, LftVar.sanitizeW_bind_free]
      refine .mutLoanRightForgetOld rfl rfl hne ?_ (ihf)
      exact ihsub
  case mutLoanRight =>
      intros; rename_i hv₀ hv₁ _ ih δ
      subst hv₀; subst hv₁
      simp only [Ty.sanitizeW, LftVar.sanitizeW_bind_free]
      exact .mutLoanRightOld rfl rfl (ih)
  case shrLoanRight =>
      intros; rename_i hv₀ hv₁ _ ih δ
      subst hv₀; subst hv₁
      simp only [Ty.sanitizeW, LftVar.sanitizeW_bind_free]
      have hin := ih (δ := δ)
      exact .shrLoanRightOld rfl rfl hin
  case mutBorrowDeadRight =>
      intros; rename_i hv₀ hv₁ hne hdead _ hpc hc ihf δ
      subst hv₀; subst hv₁
      have hc' := Compat.sanitizeW hD hc (δ := δ)
      simp only [Ty.sanitizeW, LftVar.sanitizeW_bind_free] at hc' ⊢
      exact .mutBorrowDeadRightOld rfl rfl hne hdead ihf (Compat.sanitizeW hD hpc) hc'
  case shrBorrowDeadRight =>
      intros; rename_i hv₀ hv₁ hne hdead _ hc ihf δ
      subst hv₀; subst hv₁
      have hc' := Compat.sanitizeW hD hc (δ := δ)
      simp only [Ty.sanitizeW, LftVar.sanitizeW_bind_free] at hc' ⊢
      exact .shrBorrowDeadRightOld rfl rfl hne hdead ihf hc'
  case adt =>
      intros; rename_i hv₀ hv₁ hd hlenα hcomp hlenτ _ ih δ
      subst hv₀; subst hv₁
      simp only [Ty.sanitizeW, LftVar.map_sanitizeW_ofOpt]
      refine .adtOld rfl rfl hd (by simpa using hlenα) (fun i hi => ?_)
        (by simpa using hlenτ) (fun j hj => ?_)
      · exact hcomp i hi
      · simp only [List.length_map] at hj
        simp only [List.getElem_map]
        exact ih j hj
  case cons =>
      intros; rename_i hv₀ hv₁ hlenτ hcompat hlenυ _ ih δ
      subst hv₀; subst hv₁
      simp only [Ty.sanitizeW]
      refine .cons rfl rfl (by simpa using hlenτ) ?_ (by simpa using hlenυ) (fun k hk => ?_)
      · intro j hj
        simp only [List.length_map] at hj
        simp only [List.getElem_map]
        exact Compat.sanitizeW hD (hcompat j hj)
      · simp only [List.length_map] at hk
        simp only [List.getElem_map]
        exact ih k hk
  case consAdt =>
      intros; rename_i τf hv₀ hv₁ hd hlenα hlenτ hcompat hn hτf hlenυ _ ih harity hex δ
      subst hv₀; subst hv₁
      simp only [Ty.sanitizeW, LftVar.map_sanitizeW_ofOpt]
      refine .consAdtOld rfl rfl hd (by simpa using hlenα) (by simpa using hlenτ) ?_ hn rfl ?_ ?_
          (by simpa using harity) hex
      · intro j hj
        simp only [List.length_map] at hj
        simp only [List.getElem_map]
        exact Compat.sanitizeW hD (hcompat j hj)
      · rw [← TypeDecl.sanitizeW_fieldTypes hD hd, hτf]
        simpa using hlenυ
      · intro k hk
        simp only [List.length_map] at hk
        simp only [← TypeDecl.sanitizeW_fieldTypes hD hd, hτf, List.getElem_map]
        exact ih k hk
  case adtStruct =>
      intros; rename_i τf hv₀ hv₁ hd hlenα hone hlenτ hcompat hτf hlenυ _ ih harity hex δ
      subst hv₀; subst hv₁
      simp only [Ty.sanitizeW, LftVar.map_sanitizeW_ofOpt]
      refine .adtStructOld rfl rfl hd (by simpa using hlenα) hone (by simpa using hlenτ) ?_ rfl
        ?_ ?_ (by simpa using harity) hex
      · intro j hj
        simp only [List.length_map] at hj
        simp only [List.getElem_map]
        exact Compat.sanitizeW hD (hcompat j hj)
      · rw [← TypeDecl.sanitizeW_fieldTypes hD hd, hτf]
        simpa using hlenυ
      · intro k hk
        simp only [← TypeDecl.sanitizeW_fieldTypes hD hd, hτf,
          List.length_map] at hk
        simp only [← TypeDecl.sanitizeW_fieldTypes hD hd, hτf, List.getElem_map]
        exact ih k hk
  case covariant =>
      intros; rename_i _ ih δ
      have hs := ih (δ := δ)
      exact .covariant hs
  case contravariant =>
      intros; rename_i _ ih δ
      have hs := ih (δ := δ)
      exact .contravariant hs
  case invariant =>
      intros; rename_i _ _ ih₀ ih₁ δ
      have hs₀ := ih₀ (δ := δ)
      have hs₁ := ih₁ (δ := δ)
      exact .invariant hs₀ hs₁
  case fSubtype =>
      intros; rename_i ihs ihf δ
      exact .subtype (ihs (δ := δ)) (ihf (δ := δ))
  case fVar =>
      intros; rename_i hv htv δ
      subst hv
      simp only [Ty.sanitizeW]
      exact .var rfl htv
  case fBox =>
      intros; rename_i hv _ ih δ
      subst hv
      simp only [Ty.sanitizeW]
      exact .box rfl (ih)
  case fTuple =>
      intros; rename_i hv _ ih δ
      subst hv
      simp only [Ty.sanitizeW]
      refine .tuple rfl (fun i hi => ?_)
      simp only [List.length_map] at hi
      simp only [List.getElem_map]
      exact ih i hi
  case fLit =>
      intros; rename_i hv δ
      subst hv
      simp only [Ty.sanitizeW]
      exact .lit rfl
  case fMutBorrow =>
      intros; rename_i hv _ _ ihsub ihf δ
      subst hv
      simp only [Ty.sanitizeW, LftVar.sanitizeW_bind_free]
      have hsub := ihsub (δ := δ)
      have hfc := ihf (δ := δ)
      refine .mutBorrow rfl ?_ hfc
      exact hsub
  case fShrBorrow =>
      intros; rename_i hv δ
      subst hv
      simp only [Ty.sanitizeW, LftVar.sanitizeW_bind_free]
      exact .shrBorrow rfl
  case fMutLoan =>
      intros; rename_i hv _ hcond ih δ
      subst hv
      simp only [Ty.sanitizeW, LftVar.sanitizeW_bind_free]
      exact .mutLoan rfl (ih) hcond
  case fShrLoan =>
      intros; rename_i hv _ hcond ih δ
      subst hv
      simp only [Ty.sanitizeW, LftVar.sanitizeW_bind_free]
      exact .shrLoanOld rfl (ih) hcond
  case fAdt =>
      intros; rename_i hv hd hlenα hlenτ hlftE _ ih δ
      subst hv
      simp only [Ty.sanitizeW, LftVar.map_sanitizeW_ofOpt]
      refine .adt rfl hd (by simpa only [List.length_map] using hlenα)
        (by simpa only [List.length_map] using hlenτ) ?_
        (fun j hj hcj => ?_)
      · exact hlftE
      · simp only [List.length_map] at hj
        simp only [List.getElem_map]
        have hfj := ih j hj hcj (δ := δ)
        exact hfj
  case fCons =>
      intros; rename_i hv hd hlenτ hn hlenυ _ ih δ
      subst hv
      simp only [Ty.sanitizeW]
      refine .cons rfl hd (by simpa only [List.length_map] using hlenτ) hn
        (by simpa only [List.length_map] using hlenυ) (fun k hk => ?_)
      simp only [List.length_map] at hk
      simp only [List.getElem_map]
      exact ih k hk
  case fStruct =>
      intros; rename_i τf hv hd hlenα hlenτ hone hτf _ ih hex δ
      subst hv; subst hτf
      simp only [Ty.sanitizeW, LftVar.map_sanitizeW_ofOpt]
      refine .structOld rfl hd (by simpa only [List.length_map] using hlenα)
        (by simpa only [List.length_map] using hlenτ) hone
        (TypeDecl.sanitizeW_fieldTypes hD hd _ _ _).symm
        (fun k hk => ?_) hex
      simp only [List.length_map] at hk
      simp only [List.getElem_map]
      exact ih k hk
  case variants =>
      intros; rename_i hv₀ hv₁ hd hlenτ harity hargs hV hV' hnone hlenυ _ hσ hlen' hcomp ih δ
      subst hv₀ hv₁ hσ
      rw [Ty.sanitizeW_variants, Ty.sanitizeW_variants]
      refine .variants rfl rfl hd (by simpa using hlenτ) (by simpa using harity)
        (fun j hj => ?_) (by simpa using hV) (by simpa using hV')
        (fun n hn => ?_)
        (fun n υs υs' h => ?_) (fun n υs υs' h k hk hk' => ?_) rfl (fun n υs' h => ?_)
        (fun n υs' h k hk hk' => ?_)
      · simp only [List.length_map] at hj
        simp only [List.getElem_map]
        exact Compat.sanitizeW hD (hargs j hj)
      · rw [Ne, Variants.lookup_map_optMap_eq_none] at hn ⊢
        exact hnone n hn
      · obtain ⟨hl, hl'⟩ := h
        obtain ⟨υs₀, h₀, rfl⟩ := Variants.lookup_map_optMap_eq_some.mp hl
        obtain ⟨υs₀', h₀', rfl⟩ := Variants.lookup_map_optMap_eq_some.mp hl'
        simpa using hlenυ n υs₀ υs₀' ⟨h₀, h₀'⟩
      · obtain ⟨hl, hl'⟩ := h
        obtain ⟨υs₀, h₀, rfl⟩ := Variants.lookup_map_optMap_eq_some.mp hl
        obtain ⟨υs₀', h₀', rfl⟩ := Variants.lookup_map_optMap_eq_some.mp hl'
        rw [List.length_map] at hk hk'
        simp only [List.getElem_map]
        exact ih n υs₀ υs₀' ⟨h₀, h₀'⟩ k hk hk'
      · obtain ⟨hl, hl'⟩ := h
        obtain ⟨υs₀', h₀', rfl⟩ := Variants.lookup_map_optMap_eq_some.mp hl'
        simpa using hlen' n υs₀' ⟨Variants.lookup_map_optMap_eq_none.mp hl, h₀'⟩
      · obtain ⟨hl, hl'⟩ := h
        obtain ⟨υs₀', h₀', rfl⟩ := Variants.lookup_map_optMap_eq_some.mp hl'
        rw [List.length_map] at hk
        simp only [List.getElem_map]
        rw [← TypeDecl.sanitizeW_subst_field hD hd hk']
        exact Compat.sanitizeW hD
          (hcomp n υs₀' ⟨Variants.lookup_map_optMap_eq_none.mp hl, h₀'⟩ k hk hk')
  case consVariants =>
      intros; rename_i hv₀ hv₁ hd hV hn hnone δ
      subst hv₀ hv₁
      rw [Ty.sanitizeW_variants]
      simp only [Ty.sanitizeW]
      refine .consVariants rfl rfl hd (by simpa using hV) ?_ (fun n' hn' => ?_)
      · rw [Variants.lookup_map_optMap, hn]
        rfl
      · rw [Variants.lookup_map_optMap, hnone n' hn']
        rfl
  case variantsCons =>
      intros; rename_i V hv₀ hv₁ hd hV hlenτ hargs hn hnone hlenυ _ ih δ
      subst hv₀ hv₁
      rw [Ty.sanitizeW_variants]
      simp only [Ty.sanitizeW]
      refine .variantsCons rfl rfl hd (by simpa using hV) (by simpa using hlenτ) (fun j hj => ?_)
        ((Variants.lookup_map_optMap _ V _).trans (congrArg (Option.map (List.map _)) hn))
        (fun n' hn' => ?_) (by simpa using hlenυ) (fun k hk => ?_)
      · simp only [List.length_map] at hj
        simp only [List.getElem_map]
        exact Compat.sanitizeW hD (hargs j hj)
      · rw [Variants.lookup_map_optMap, hnone n' hn']
        rfl
      · rw [List.length_map] at hk
        simp only [List.getElem_map]
        exact ih k hk
  case variantsAdt =>
      intros; rename_i hv₀ hv₁ hd hα hlenτ harity hargs hV hex hσ hlen _ ih δ
      subst hv₀ hv₁ hσ
      rw [Ty.sanitizeW_variants]
      simp only [Ty.sanitizeW, LftVar.map_sanitizeW_ofOpt]
      refine .variantsAdt rfl rfl hd (by simpa using hα) (by simpa using hlenτ)
        (by simpa using harity) (fun j hj => ?_) (by simpa using hV) (fun n υs h => ?_)
        rfl (fun n υs h => ?_)
        (fun n υs h k hk hk' => ?_)
      · simp only [List.length_map] at hj
        simp only [List.getElem_map]
        exact Compat.sanitizeW hD (hargs j hj)
      · obtain ⟨υs₀, h₀, rfl⟩ := Variants.lookup_map_optMap_eq_some.mp h
        exact hex n υs₀ h₀
      · obtain ⟨υs₀, h₀, rfl⟩ := Variants.lookup_map_optMap_eq_some.mp h
        simpa using hlen n υs₀ h₀
      · obtain ⟨υs₀, h₀, rfl⟩ := Variants.lookup_map_optMap_eq_some.mp h
        rw [List.length_map] at hk
        simp only [List.getElem_map]
        rw [← TypeDecl.sanitizeW_subst_field hD hd hk']
        exact ih n υs₀ h₀ k hk hk'
  case fVariants =>
      intros; rename_i hv hd hτ hV hlen _ ih δ
      subst hv
      rw [Ty.sanitizeW_variants]
      refine .variants rfl hd (by simpa using hτ) (by simpa using hV) (fun n υs h => ?_)
        (fun n υs h k hk => ?_)
      · obtain ⟨υs₀, h₀, rfl⟩ := Variants.lookup_map_optMap_eq_some.mp h
        simpa using hlen n υs₀ h₀
      · obtain ⟨υs₀, h₀, rfl⟩ := Variants.lookup_map_optMap_eq_some.mp h
        rw [List.length_map] at hk
        simp only [List.getElem_map]
        exact ih n υs₀ h₀ k hk
  case fBot =>
      intros; rename_i hv δ
      subst hv
      simp only [Ty.sanitizeW]
      exact .bot rfl
  case fnPtr =>
      intros
      rename_i hγ hΓ' hv₀ hv₁ hlen hfr hcl' hΓ'' hη hΓ₃ hιlen hιlive hcl hsat _ _ ihargs ihret δ
      subst hΓ' hΓ'' hΓ₃
      exact SubtypeM.fnPtr_sanitizeW hγ hv₀ hv₁ hlen hfr hcl' hη hιlen hιlive hcl hsat
        (fun k hk ε => ihargs k hk (δ := ε)) (fun ε => ihret (δ := ε)) δ
  case fFnPtr =>
      intros; rename_i hv δ
      subst hv
      simp only [Ty.sanitizeW]
      exact .fnPtr rfl
  case sharedResLoan =>
      intros; rename_i he₀ he₁ hα hβ hp _ _ ihc ihf δ
      subst he₀; subst he₁
      simp only [Ty.sanitizeW, LftVar.sanitizeW_bind_free]
      exact .sharedResLoan ‹_› rfl rfl hα hβ (Compat.sanitizeW hD hp)
        (ihc) (ihf)
  case sharedResLoanActivate =>
      intros; rename_i he₀ he₁ hd hpc hcf δ
      subst he₀; subst he₁
      simp only [Ty.sanitizeW, LftVar.sanitizeW_bind_free]
      exact .sharedResLoanActivate ‹_› rfl rfl hd
        (Compat.sanitizeW hD hpc) (Compat.sanitizeW hD hcf)
  case sharedBot =>
      intros; rename_i hv₀ hv₁ hcp δ
      subst hv₀; subst hv₁
      simp only [Ty.sanitizeW]
      exact .sharedBotOld ‹_› rfl rfl (Compat.sanitizeW hD hcp)
  case sharedMutBorrowDeadRight =>
      intros; rename_i hv₀ hv₁ hdead hc δ
      subst hv₀; subst hv₁
      have hc' := Compat.sanitizeW hD hc (δ := δ)
      simp only [Ty.sanitizeW, LftVar.sanitizeW_bind_free] at hc' ⊢
      exact .sharedMutBorrowDeadRightOld ‹_› rfl rfl hdead hc'
  case sharedShrBorrowDeadRight =>
      intros; rename_i hv₀ hv₁ hdead hc δ
      subst hv₀; subst hv₁
      have hc' := Compat.sanitizeW hD hc (δ := δ)
      simp only [Ty.sanitizeW, LftVar.sanitizeW_bind_free] at hc' ⊢
      exact .sharedShrBorrowDeadRightOld ‹_› rfl rfl hdead hc'
  case sharedShrLoanLeft =>
      intros; rename_i hv₀ hv₁ _ ih δ
      subst hv₀; subst hv₁
      simp only [Ty.sanitizeW, LftVar.sanitizeW_bind_free]
      exact .sharedShrLoanLeftOld ‹_› rfl rfl (ih)
  case sharedMutLoanRight =>
      intros; rename_i hv₀ hv₁ _ ih δ
      subst hv₀; subst hv₁
      simp only [Ty.sanitizeW, LftVar.sanitizeW_bind_free]
      refine .sharedMutLoanRightOld ‹_› rfl rfl ?_
      exact ih

/-- The block of `subtypeMBlock_sanitizeW`, with shared subtyping at `Α = ∅`. -/
theorem subtypeBlock_sanitizeW {D : DeclCtx} {Δ : TyVarCtx} (hD : D.WellFormed) :
    (∀ {Γ : LftCtx} {v₀ v₁ : Ty} (h : SharedSubtype D Δ Γ v₀ v₁),
      (fun Γ v₀ v₁ _ =>
        ∀ {δ : Option Lifetime}, SharedSubtype D Δ Γ (v₀.sanitizeW δ []) (v₁.sanitizeW δ [])) Γ v₀ v₁ h) ∧
    (∀ {Γ : LftCtx} {Α : LftSet} {v₀ v₁ : Ty} (h : Subtype D Δ Γ Α v₀ v₁),
      (fun Γ Α v₀ v₁ _ =>
        ∀ {δ : Option Lifetime}, Subtype D Δ Γ Α (v₀.sanitizeW δ []) (v₁.sanitizeW δ []))
        Γ Α v₀ v₁ h) ∧
    (∀ {Γ : LftCtx} {Α : LftSet} {inside : Bool} {v : Ty}
      (h : Forgettable D Δ Γ Α inside v),
      (fun Γ Α inside v _ =>
        ∀ {δ : Option Lifetime}, Forgettable D Δ Γ Α inside (v.sanitizeW δ []))
        Γ Α inside v h) :=
  ⟨fun h => (subtypeMBlock_sanitizeW hD).1 h, fun h => (subtypeMBlock_sanitizeW hD).1 h, fun h =>
      (subtypeMBlock_sanitizeW hD).2 h⟩


/-! ### The filler `∅` -/

theorem LftVar.sanitizeW_none_eq (A : List Nat) (α : Option LftVar) :
    LftVar.sanitizeW none A α = LftVar.sanitize A α := by
  rcases α with _ | ⟨α⟩ | ⟨d, i⟩
  · rfl
  · rfl
  · simp only [LftVar.sanitizeW, LftVar.sanitize]
    cases A[d]? with
    | none => rfl
    | some m => rfl

theorem Ty.sanitizeW_none_eq (τ : Ty) :
    ∀ A, τ.sanitizeW none A = τ.sanitize A := by
  have hC : ∀ (A : List Nat) (C : List LftVarConstraint),
      LftVarConstraint.sanitizeW none A C = LftVarConstraint.sanitize A C := by
    intro A C
    simp only [LftVarConstraint.sanitizeW, LftVarConstraint.sanitize, LftVar.sanitizeW_none_eq]
  have hlist : ∀ (τs : List Ty) (A : List Nat),
      (∀ τ ∈ τs, τ.sanitizeW none A = τ.sanitize A) →
      τs.map (Ty.sanitizeW none A) = τs.map (Ty.sanitize A) :=
    fun τs A ih => List.map_congr_left (fun τ hτ => ih τ hτ)
  induction τ using Ty.induct with
  | lit => intro A; simp only [Ty.sanitizeW, Ty.sanitize]
  | var => intro A; simp only [Ty.sanitizeW, Ty.sanitize]
  | symbolic => intro A; simp only [Ty.sanitizeW, Ty.sanitize]
  | tuple vs ih =>
      intro A
      simp only [Ty.sanitizeW, Ty.sanitize, hlist vs A (fun v hv => ih v hv A)]
  | mutBorrow α p q ihp ihq =>
      intro A
      simp only [Ty.sanitizeW, Ty.sanitize, ihp A, ihq A, LftVar.sanitizeW_none_eq]
  | shrBorrow α v ih | mutLoan α v ih | shrLoan α v ih =>
      intro A
      simp only [Ty.sanitizeW, Ty.sanitize, ih A, LftVar.sanitizeW_none_eq]
  | resBorrow α p β f ihp ihf =>
      intro A
      simp only [Ty.sanitizeW, Ty.sanitize, ihp A, ihf A, LftVar.sanitizeW_none_eq]
  | resLoan α p q β f ihp ihq ihf =>
      intro A
      simp only [Ty.sanitizeW, Ty.sanitize, ihp A, ihq A, ihf A, LftVar.sanitizeW_none_eq]
  | box v ih | bot v ih =>
      intro A
      simp only [Ty.sanitizeW, Ty.sanitize, ih A]
  | adt T αs vs ih =>
      intro A
      have hα : αs.map (LftVar.sanitizeW none A) = αs.map (LftVar.sanitize A) :=
        List.map_congr_left (fun α _ => LftVar.sanitizeW_none_eq A α)
      simp only [Ty.sanitizeW, Ty.sanitize, hlist vs A (fun v hv => ih v hv A), hα]
  | cons T n ts vs iht ihv =>
      intro A
      simp only [Ty.sanitizeW, Ty.sanitize, hlist ts A (fun v hv => iht v hv A),
        hlist vs A (fun v hv => ihv v hv A)]
  | fnPtr n C τs τ ihs ih =>
      intro A
      simp only [Ty.sanitizeW, Ty.sanitize,
        hlist τs (n :: A) (fun v hv => ihs v hv (n :: A)), ih (n :: A), hC]
  | ifThenElse s a b iha ihb =>
      intro A
      simp only [Ty.sanitizeW, Ty.sanitize, iha A, ihb A]
  | variants T τs V ihτ ihV =>
      intro A
      rw [Ty.sanitizeW_variants, Ty.sanitize_variants, hlist τs A (fun v hv => ihτ v hv A),
        Variants.map_optMap_congr fun υs hυs => hlist υs A (fun v hv => ihV υs hυs v hv A)]

/-- **Sanitizing preserves subtyping** (in both modes): the instance `δ = ∅` of
    `subtypeMBlock_sanitizeW`. -/
theorem SubtypeM.sanitize {D : DeclCtx} {Δ : TyVarCtx} (hD : D.WellFormed) {Γ : LftCtx}
    {Α : LftSet} {m : SubtypeMode} {v₀ v₁ : Ty} (h : SubtypeM D Δ Γ Α m v₀ v₁) :
    SubtypeM D Δ Γ Α m (v₀.sanitize []) (v₁.sanitize []) := by
  simpa only [Ty.sanitizeW_none_eq] using (subtypeMBlock_sanitizeW hD).1 h (δ := none)

/-- **Sanitizing preserves subtyping** between well-formed values.

    Every dangling bound lifetime becomes `∅`: the instance `δ = ∅` of
    `subtypeBlock_sanitizeW`. -/
theorem subtypeBlock_sanitize {D : DeclCtx} {Δ : TyVarCtx} (hD : D.WellFormed) :
    (∀ {Γ : LftCtx} {v₀ v₁ : Ty} (h : SharedSubtype D Δ Γ v₀ v₁),
      (fun Γ v₀ v₁ _ =>
        SharedSubtype D Δ Γ (v₀.sanitize []) (v₁.sanitize [])) Γ v₀ v₁ h) ∧
    (∀ {Γ : LftCtx} {Α : LftSet} {v₀ v₁ : Ty} (h : Subtype D Δ Γ Α v₀ v₁),
      (fun Γ Α v₀ v₁ _ =>
        Subtype D Δ Γ Α (v₀.sanitize []) (v₁.sanitize []))
        Γ Α v₀ v₁ h) ∧
    (∀ {Γ : LftCtx} {Α : LftSet} {inside : Bool} {v : Ty}
      (h : Forgettable D Δ Γ Α inside v),
      (fun Γ Α inside v _ =>
        Forgettable D Δ Γ Α inside (v.sanitize []))
        Γ Α inside v h) := by
  obtain ⟨h₁, h₂, h₃⟩ := subtypeBlock_sanitizeW (D := D) (Δ := Δ) hD
  refine ⟨fun h => ?_, fun h => ?_, fun h => ?_⟩
  · simpa only [Ty.sanitizeW_none_eq] using h₁ h (δ := none)
  · simpa only [Ty.sanitizeW_none_eq] using h₂ h (δ := none)
  · simpa only [Ty.sanitizeW_none_eq] using h₃ h (δ := none)

end BorrowCheck.BC

end
