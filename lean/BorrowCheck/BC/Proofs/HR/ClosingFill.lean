/-
  BorrowCheck.BC.Proofs.HR.ClosingFill — `Value.sanitize` with an arbitrary filler.

  `Value.sanitizeW δ A τ` is `Value.sanitize A τ` (`HR.Closing`) with every dangling bound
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
public import BorrowCheck.BC.Proofs.CallableShape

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
def Value.sanitizeW (δ : Option Lifetime) (A : List Nat) : Value → Value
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
        · simp [LftVar.ClosedIn, *]
        · exact LftVar.closedIn_ofOpt A δ

theorem LftVar.sanitizeW_of_LC {A : List Nat} {α : Option LftVar} (h : LftVar.ClosedIn A α) :
    LftVar.sanitizeW δ A α = α := by
  rcases α with _ | ⟨α⟩ | ⟨d, i⟩
  · rfl
  · rfl
  · simp only [LftVar.ClosedIn] at h
    simp only [LftVar.sanitizeW]
    cases hd : A[d]? with
    | none => simp [hd] at h
    | some m =>
        simp only [hd] at h
        simp [h]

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
      simp only [Option.map_some, LftVar.shift, if_pos hd, LftVar.sanitizeW, h₁]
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
      simp only [Option.map_some, LftVar.shift, if_neg hd, LftVar.sanitizeW, h₁]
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
    LftVar.sanitizeW δ B (α.bind (LftVar.openLft B.length βs)) =
      (LftVar.sanitizeW δ (B ++ [n]) α).bind (LftVar.openLft B.length βs) := by
  rcases α with _ | ⟨α⟩ | ⟨d, i⟩
  · rfl
  · rfl
  · rcases Nat.lt_trichotomy d B.length with hlt | heq | hgt
    · have h₁ : (B ++ [n])[d]? = B[d]? := List.getElem?_append_left hlt
      simp only [Option.bind_some, LftVar.openLft, if_neg (Nat.ne_of_lt hlt), LftVar.sanitizeW,
        h₁]
      cases B[d]? with
      | none => simp
      | some k =>
          simp only
          split
          · simp [LftVar.openLft, Nat.ne_of_lt hlt]
          · simp
    · subst heq
      have h₁ : (B ++ [n])[B.length]? = some n := by simp
      simp only [Option.bind_some, LftVar.openLft, LftVar.sanitizeW, h₁]
      by_cases hi : i < n
      · have hβi : βs[i]? = some βs[i] := List.getElem?_eq_getElem (by omega)
        simp only [hβi, if_pos hi, Option.bind_some, LftVar.openLft]
        rcases βs[i] with _ | β
        · rfl
        · rfl
      · have hβi : βs[i]? = none := List.getElem?_eq_none (by omega)
        simp [hβi, hi]
    · have h₁ : (B ++ [n])[d]? = none := List.getElem?_eq_none (by simp; omega)
      have h₂ : B[d]? = none := List.getElem?_eq_none (by omega)
      simp [LftVar.openLft, Nat.ne_of_gt hgt, LftVar.sanitizeW, h₁, h₂]

/-! ### Values -/

theorem LftVarConstraint.sanitizeW_eq_map (A : List Nat) (C : List LftVarConstraint) :
    LftVarConstraint.sanitizeW δ A C =
      C.map (fun c => ⟨LftVar.sanitizeW δ A c.shorter, LftVar.sanitizeW δ A c.longer⟩) := rfl

@[simp] theorem Value.shape_sanitizeW (τ : Value) : ∀ A, (τ.sanitizeW δ A).shape = τ.shape := by
  induction τ using Value.induct with
  | lit | var | symbolic => intro A; simp only [Value.sanitizeW]
  | tuple τs ih =>
      intro A
      simp only [Value.sanitizeW, Value.shape, List.map_map, Function.comp_def]
      exact congrArg Shape.tuple (List.map_congr_left (fun τ hτ => ih τ hτ A))
  | mutBorrow α p c ihp ihc => intro A; simp only [Value.sanitizeW, Value.shape, ihp, ihc]
  | shrBorrow α τ ih => intro A; simp only [Value.sanitizeW, Value.shape, ih]
  | mutLoan α τ ih => intro A; simp only [Value.sanitizeW, Value.shape, ih]
  | shrLoan α τ ih => intro A; simp only [Value.sanitizeW, Value.shape, ih]
  | resLoan α p c β f _ ihc _ => intro A; simp only [Value.sanitizeW, Value.shape, ihc]
  | resBorrow α p β f ihp ihf => intro A; simp only [Value.sanitizeW, Value.shape, ihp, ihf]
  | box τ ih => intro A; simp only [Value.sanitizeW, Value.shape, ih]
  | adt T αs τs ih =>
      intro A
      simp only [Value.sanitizeW, Value.shape, List.map_map, Function.comp_def]
      exact congrArg (Shape.adt T) (List.map_congr_left (fun τ hτ => ih τ hτ A))
  | cons T n τs υs ih _ =>
      intro A
      simp only [Value.sanitizeW, Value.shape, List.map_map, Function.comp_def]
      exact congrArg (Shape.adt T) (List.map_congr_left (fun τ hτ => ih τ hτ A))
  | bot τ ih => intro A; simp only [Value.sanitizeW, Value.shape, ih]
  | fnPtr n C τs τ ihs ih =>
      intro A
      simp only [Value.sanitizeW, Value.shape, List.map_map, Function.comp_def, ih]
      exact congrArg (Shape.fnPtr · τ.shape)
        (List.map_congr_left (fun τ hτ => ihs τ hτ (n :: A)))
  | ifThenElse s τ₀ τ₁ ih₀ _ => intro A; simp only [Value.sanitizeW, Value.shape, ih₀]

/-- Sanitizing closes a value under the enclosing binders. -/
theorem Value.closedIn_sanitizeW (τ : Value) : ∀ A, (τ.sanitizeW δ A).ClosedIn A := by
  induction τ using Value.induct with
  | lit | var | symbolic => intro A; simp only [Value.sanitizeW, Value.ClosedIn]
  | tuple τs ih =>
      intro A
      simp only [Value.sanitizeW, Value.ClosedIn, Values.LC_iff, List.forall_mem_map]
      exact fun τ hτ => ih τ hτ A
  | mutBorrow α p c ihp ihc =>
      intro A
      simp only [Value.sanitizeW, Value.ClosedIn]
      exact ⟨LftVar.closedIn_sanitizeW A α, ihp A, ihc A⟩
  | shrBorrow α τ ih => intro A; simp only [Value.sanitizeW, Value.ClosedIn]; exact ⟨LftVar.closedIn_sanitizeW A α, ih A⟩
  | mutLoan α τ ih => intro A; simp only [Value.sanitizeW, Value.ClosedIn]; exact ⟨LftVar.closedIn_sanitizeW A α, ih A⟩
  | shrLoan α τ ih => intro A; simp only [Value.sanitizeW, Value.ClosedIn]; exact ⟨LftVar.closedIn_sanitizeW A α, ih A⟩
  | resLoan α p c β f ihp ihc ihf =>
      intro A
      simp only [Value.sanitizeW, Value.ClosedIn]
      exact ⟨LftVar.closedIn_sanitizeW A α, ihp A, ihc A, LftVar.closedIn_sanitizeW A β, ihf A⟩
  | resBorrow α p β f ihp ihf =>
      intro A
      simp only [Value.sanitizeW, Value.ClosedIn]
      exact ⟨LftVar.closedIn_sanitizeW A α, ihp A, LftVar.closedIn_sanitizeW A β, ihf A⟩
  | box τ ih => intro A; simp only [Value.sanitizeW, Value.ClosedIn]; exact ih A
  | adt T αs τs ih =>
      intro A
      simp only [Value.sanitizeW, Value.ClosedIn, Values.LC_iff, List.forall_mem_map]
      exact ⟨fun α _ => LftVar.closedIn_sanitizeW A α, fun τ hτ => ih τ hτ A⟩
  | cons T n τs υs ihτ ihυ =>
      intro A
      simp only [Value.sanitizeW, Value.ClosedIn, Values.LC_iff, List.forall_mem_map]
      exact ⟨fun τ hτ => ihτ τ hτ A, fun υ hυ => ihυ υ hυ A⟩
  | bot τ ih => intro A; simp only [Value.sanitizeW, Value.ClosedIn]; exact ih A
  | fnPtr n C τs τ ihs ih =>
      intro A
      simp only [Value.sanitizeW, Value.ClosedIn, Values.LC_iff, List.forall_mem_map,
        LftVarConstraint.sanitizeW_eq_map]
      exact ⟨fun c _ => ⟨LftVar.closedIn_sanitizeW _ _, LftVar.closedIn_sanitizeW _ _⟩,
        fun τ hτ => ihs τ hτ (n :: A), ih (n :: A)⟩
  | ifThenElse s τ₀ τ₁ ih₀ ih₁ => intro A; simp only [Value.sanitizeW, Value.ClosedIn]; exact ⟨ih₀ A, ih₁ A⟩

theorem Value.sanitizeW_of_LC (τ : Value) : ∀ A, τ.ClosedIn A → τ.sanitizeW δ A = τ := by
  have hlist : ∀ (τs : List Value) (A : List Nat),
      (∀ τ ∈ τs, ∀ A, τ.ClosedIn A → τ.sanitizeW δ A = τ) → Values.ClosedIn A τs →
        τs.map (Value.sanitizeW δ A) = τs := by
    intro τs A ih h
    rw [Values.LC_iff] at h
    exact (List.map_congr_left (g := id) (fun τ hτ => ih τ hτ A (h τ hτ))).trans (List.map_id _)
  induction τ using Value.induct with
  | lit | var | symbolic => intro A _; simp only [Value.sanitizeW]
  | tuple τs ih =>
      intro A h
      simp only [Value.sanitizeW, hlist τs A ih h]
  | mutBorrow α p c ihp ihc =>
      intro A h
      simp only [Value.sanitizeW, LftVar.sanitizeW_of_LC h.1, ihp A h.2.1, ihc A h.2.2]
  | shrBorrow α τ ih =>
      intro A h
      simp only [Value.sanitizeW, LftVar.sanitizeW_of_LC h.1, ih A h.2]
  | mutLoan α τ ih =>
      intro A h
      simp only [Value.sanitizeW, LftVar.sanitizeW_of_LC h.1, ih A h.2]
  | shrLoan α τ ih =>
      intro A h
      simp only [Value.sanitizeW, LftVar.sanitizeW_of_LC h.1, ih A h.2]
  | resLoan α p c β f ihp ihc ihf =>
      intro A h
      simp only [Value.sanitizeW, LftVar.sanitizeW_of_LC h.1, ihp A h.2.1, ihc A h.2.2.1,
        LftVar.sanitizeW_of_LC h.2.2.2.1, ihf A h.2.2.2.2]
  | resBorrow α p β f ihp ihf =>
      intro A h
      simp only [Value.sanitizeW, LftVar.sanitizeW_of_LC h.1, ihp A h.2.1,
        LftVar.sanitizeW_of_LC h.2.2.1, ihf A h.2.2.2]
  | box τ ih => intro A h; simp only [Value.sanitizeW, ih A h]
  | adt T αs τs ih =>
      intro A h
      have hαs : αs.map (LftVar.sanitizeW δ A) = αs :=
        (List.map_congr_left (g := id) (fun α hα => LftVar.sanitizeW_of_LC (h.1 α hα))).trans
          (List.map_id _)
      simp only [Value.sanitizeW, hαs, hlist τs A ih h.2]
  | cons T n τs υs ihτ ihυ =>
      intro A h
      simp only [Value.sanitizeW, hlist τs A ihτ h.1, hlist υs A ihυ h.2]
  | bot τ ih => intro A h; simp only [Value.sanitizeW, ih A h]
  | fnPtr n C τs τ ihs ih =>
      intro A h
      have hC : LftVarConstraint.sanitizeW δ (n :: A) C = C := by
        rw [LftVarConstraint.sanitizeW_eq_map]
        refine (List.map_congr_left (g := id) (fun c hc => ?_)).trans (List.map_id _)
        rw [LftVar.sanitizeW_of_LC (h.1 c hc).1, LftVar.sanitizeW_of_LC (h.1 c hc).2]
        rfl
      simp only [Value.sanitizeW, hC, hlist τs (n :: A) ihs h.2.1, ih (n :: A) h.2.2]
  | ifThenElse s τ₀ τ₁ ih₀ ih₁ =>
      intro A h
      simp only [Value.sanitizeW, ih₀ A h.1, ih₁ A h.2]

/-- Sanitizing a well-formed (hence closed) type leaves it unchanged. -/
theorem Value.WellFormed.sanitizeW {D : DeclCtx} {Δ : TyVarCtx} {x : Value}
    (h : x.WellFormed D Δ) : (x.sanitizeW δ []).WellFormed D Δ := by
  rw [Value.sanitizeW_of_LC x [] (h.closed _)]
  exact h

/-- Sanitizing then shifting, or shifting then sanitizing under one more
    binder. -/
theorem Value.sanitizeW_shiftLft (A : List Nat) (m : Nat) (τ : Value) :
    ∀ B : List Nat, (τ.shiftLft B.length).sanitizeW δ (B ++ m :: A) =
      (τ.sanitizeW δ (B ++ A)).shiftLft B.length := by
  have hlist : ∀ (τs : List Value) (B : List Nat),
      (∀ τ ∈ τs, ∀ B : List Nat, (τ.shiftLft B.length).sanitizeW δ (B ++ m :: A) =
        (τ.sanitizeW δ (B ++ A)).shiftLft B.length) →
      (τs.map (Value.shiftLft B.length)).map (Value.sanitizeW δ (B ++ m :: A)) =
        (τs.map (Value.sanitizeW δ (B ++ A))).map (Value.shiftLft B.length) := by
    intro τs B ih
    simp only [List.map_map]
    exact List.map_congr_left (fun τ hτ => ih τ hτ B)
  have hα := LftVar.sanitizeW_shift (δ := δ)
  induction τ using Value.induct with
  | lit | var | symbolic => intro B; simp only [Value.shiftLft, Value.sanitizeW]
  | tuple τs ih => intro B; simp only [Value.shiftLft, Value.sanitizeW, hlist τs B ih]
  | mutBorrow α p c ihp ihc =>
      intro B; simp only [Value.shiftLft, Value.sanitizeW, hα, ihp B, ihc B]
  | shrBorrow α τ ih => intro B; simp only [Value.shiftLft, Value.sanitizeW, hα, ih B]
  | mutLoan α τ ih => intro B; simp only [Value.shiftLft, Value.sanitizeW, hα, ih B]
  | shrLoan α τ ih => intro B; simp only [Value.shiftLft, Value.sanitizeW, hα, ih B]
  | resLoan α p c β f ihp ihc ihf =>
      intro B; simp only [Value.shiftLft, Value.sanitizeW, hα, ihp B, ihc B, ihf B]
  | resBorrow α p β f ihp ihf =>
      intro B; simp only [Value.shiftLft, Value.sanitizeW, hα, ihp B, ihf B]
  | box τ ih => intro B; simp only [Value.shiftLft, Value.sanitizeW, ih B]
  | adt T αs τs ih =>
      intro B
      simp only [Value.shiftLft, Value.sanitizeW, hlist τs B ih, List.map_map,
        Function.comp_def, hα]
  | cons T n τs υs ihτ ihυ =>
      intro B; simp only [Value.shiftLft, Value.sanitizeW, hlist τs B ihτ, hlist υs B ihυ]
  | bot τ ih => intro B; simp only [Value.shiftLft, Value.sanitizeW, ih B]
  | fnPtr n C τs τ ihs ih =>
      intro B
      have h₁ := hlist τs (n :: B) ihs
      have h₂ := ih (n :: B)
      simp only [List.length_cons, List.cons_append] at h₁ h₂
      simp only [Value.shiftLft, Value.sanitizeW, h₁, h₂, LftVarConstraint.sanitizeW_eq_map,
        LftVarConstraint.shift, List.map_map, Function.comp_def]
      congr 2
      funext c
      have e₁ := hα (n :: B) A m c.shorter
      have e₂ := hα (n :: B) A m c.longer
      simp only [List.length_cons, List.cons_append] at e₁ e₂
      rw [e₁, e₂]
  | ifThenElse s τ₀ τ₁ ih₀ ih₁ =>
      intro B; simp only [Value.shiftLft, Value.sanitizeW, ih₀ B, ih₁ B]

/-- Sanitizing an opened value, or opening a sanitized one. -/
theorem Value.sanitizeW_openLft {n : Nat} {βs : List (Option Lifetime)}
    (hβ : βs.length = n) (τ : Value) :
    ∀ B : List Nat, (τ.openLft B.length βs).sanitizeW δ B =
      (τ.sanitizeW δ (B ++ [n])).openLft B.length βs := by
  have hlist : ∀ (τs : List Value) (B : List Nat),
      (∀ τ ∈ τs, ∀ B : List Nat, (τ.openLft B.length βs).sanitizeW δ B =
        (τ.sanitizeW δ (B ++ [n])).openLft B.length βs) →
      (τs.map (Value.openLft B.length βs)).map (Value.sanitizeW δ B) =
        (τs.map (Value.sanitizeW δ (B ++ [n]))).map (Value.openLft B.length βs) := by
    intro τs B ih
    simp only [List.map_map]
    exact List.map_congr_left (fun τ hτ => ih τ hτ B)
  have hα := fun B => LftVar.sanitizeW_open (δ := δ) B hβ
  induction τ using Value.induct with
  | lit | var | symbolic => intro B; simp only [Value.openLft, Value.sanitizeW]
  | tuple τs ih => intro B; simp only [Value.openLft, Value.sanitizeW, hlist τs B ih]
  | mutBorrow α p c ihp ihc =>
      intro B; simp only [Value.openLft, Value.sanitizeW, hα, ihp B, ihc B]
  | shrBorrow α τ ih => intro B; simp only [Value.openLft, Value.sanitizeW, hα, ih B]
  | mutLoan α τ ih => intro B; simp only [Value.openLft, Value.sanitizeW, hα, ih B]
  | shrLoan α τ ih => intro B; simp only [Value.openLft, Value.sanitizeW, hα, ih B]
  | resLoan α p c β f ihp ihc ihf =>
      intro B; simp only [Value.openLft, Value.sanitizeW, hα, ihp B, ihc B, ihf B]
  | resBorrow α p β f ihp ihf =>
      intro B; simp only [Value.openLft, Value.sanitizeW, hα, ihp B, ihf B]
  | box τ ih => intro B; simp only [Value.openLft, Value.sanitizeW, ih B]
  | adt T αs τs ih =>
      intro B
      simp only [Value.openLft, Value.sanitizeW, hlist τs B ih, List.map_map,
        Function.comp_def, hα]
  | cons T k τs υs ihτ ihυ =>
      intro B; simp only [Value.openLft, Value.sanitizeW, hlist τs B ihτ, hlist υs B ihυ]
  | bot τ ih => intro B; simp only [Value.openLft, Value.sanitizeW, ih B]
  | fnPtr k C τs τ ihs ih =>
      intro B
      have h₁ := hlist τs (k :: B) ihs
      have h₂ := ih (k :: B)
      simp only [List.length_cons, List.cons_append] at h₁ h₂
      simp only [Value.openLft, Value.sanitizeW, h₁, h₂, LftVarConstraint.sanitizeW_eq_map,
        LftVarConstraint.openLft, List.map_map, Function.comp_def]
      congr 2
      funext c
      have e₁ := hα (k :: B) c.shorter
      have e₂ := hα (k :: B) c.longer
      simp only [List.length_cons, List.cons_append] at e₁ e₂
      rw [e₁, e₂]
  | ifThenElse s τ₀ τ₁ ih₀ ih₁ =>
      intro B; simp only [Value.openLft, Value.sanitizeW, ih₀ B, ih₁ B]

theorem Value.sanitizeW_openBody {n : Nat} {βs : List (Option Lifetime)}
    (hβ : βs.length = n) (τ : Value) :
    (τ.openBody βs).sanitizeW δ [] = (τ.sanitizeW δ [n]).openBody βs :=
  Value.sanitizeW_openLft hβ τ []

theorem LftVarConstraint.sanitizeW_openBody {n : Nat} {βs : List (Option Lifetime)}
    (hβ : βs.length = n) (C : List LftVarConstraint) :
    LftVarConstraint.sanitizeW δ [] (LftVarConstraint.openBody βs C) =
      LftVarConstraint.openBody βs (LftVarConstraint.sanitizeW δ [n] C) := by
  simp only [LftVarConstraint.sanitizeW_eq_map, LftVarConstraint.openBody,
    LftVarConstraint.openLft, List.map_map, Function.comp_def]
  refine List.map_congr_left (fun c _ => ?_)
  have e := LftVar.sanitizeW_open (δ := δ) [] hβ
  simp only [List.length_nil, List.nil_append] at e
  rw [e, e]

/-- Sanitizing leaves constraints whose opening is closed unchanged, once
    opened. -/
theorem LftVarConstraint.openBody_sanitizeW_of_closed {n : Nat} {βs : List (Option Lifetime)}
    (hβ : βs.length = n) {C : List LftVarConstraint}
    (h : LftVarConstraint.Closed (LftVarConstraint.openBody βs C)) :
    LftVarConstraint.openBody βs (LftVarConstraint.sanitizeW δ [n] C) =
      LftVarConstraint.openBody βs C := by
  rw [← LftVarConstraint.sanitizeW_openBody hβ, LftVarConstraint.sanitizeW_of_LC h]

theorem LftVarConstraint.openFree_sanitizeW_of_closed {n : Nat} {βs : List (Option Lifetime)}
    (hβ : βs.length = n) {C : List LftVarConstraint}
    (h : LftVarConstraint.Closed (LftVarConstraint.openBody βs C)) :
    LftVarConstraint.openFree βs (LftVarConstraint.sanitizeW δ [n] C) =
      LftVarConstraint.openFree βs C := by
  simp only [LftVarConstraint.openFree, LftVarConstraint.openBody_sanitizeW_of_closed hβ h]

/-! ### Instantiation -/

private theorem TypeDecl.tyArg_map_sanitizeW {T_d : TypeDecl} {τs : List Value}
    {e : Value → Value} {a : String} :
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

/-- `Value.sanitizeW_substDecl` for a type closed under the binders `A`. -/
private theorem Value.sanitizeW_substDecl_gen (T_d : TypeDecl) (f : Value) :
    ∀ (A : List Nat) (αs : List (Option LftVar)) (τs : List Value), f.ClosedIn A →
      (f.substDecl T_d αs τs).sanitizeW δ A =
        f.substDecl T_d (αs.map (LftVar.sanitizeW δ A)) (τs.map (Value.sanitizeW δ A)) := by
  have hlist : ∀ (fs : List Value) (A : List Nat) (αs : List (Option LftVar))
      (τs : List Value),
      (∀ f ∈ fs, ∀ (A : List Nat) (αs : List (Option LftVar)) (τs : List Value), f.ClosedIn A →
        (f.substDecl T_d αs τs).sanitizeW δ A =
          f.substDecl T_d (αs.map (LftVar.sanitizeW δ A)) (τs.map (Value.sanitizeW δ A))) →
      Values.ClosedIn A fs →
      (fs.map (Value.substDecl T_d αs τs)).map (Value.sanitizeW δ A) =
        fs.map (Value.substDecl T_d (αs.map (LftVar.sanitizeW δ A)) (τs.map (Value.sanitizeW δ A))) := by
    intro fs A αs τs ih h
    rw [Values.LC_iff] at h
    simp only [List.map_map]
    exact List.map_congr_left (fun f hf => ih f hf A αs τs (h f hf))
  have hl := fun {A αs α} (h : LftVar.ClosedIn A α) =>
    LftVar.sanitizeW_substLftVar (δ := δ) (T_d := T_d) (αs := αs) h
  induction f using Value.induct with
  | lit | symbolic => intro A αs τs _; simp only [Value.substDecl, Value.sanitizeW]
  | var a =>
      intro A αs τs _
      simp only [Value.substDecl, TypeDecl.tyArg_map_sanitizeW]
      cases T_d.tyArg τs a with
      | none => simp only [Option.getD_none, Option.map_none, Value.sanitizeW]
      | some τ => simp only [Option.getD_some, Option.map_some]
  | tuple fs ih =>
      intro A αs τs h
      simp only [Value.substDecl, Value.sanitizeW, hlist fs A αs τs ih h]
  | mutBorrow α p c ihp ihc =>
      intro A αs τs h
      simp only [Value.substDecl, Value.sanitizeW, hl h.1, ihp A αs τs h.2.1,
        ihc A αs τs h.2.2]
  | shrBorrow α τ ih =>
      intro A αs τs h
      simp only [Value.substDecl, Value.sanitizeW, hl h.1, ih A αs τs h.2]
  | mutLoan α τ ih =>
      intro A αs τs h
      simp only [Value.substDecl, Value.sanitizeW, hl h.1, ih A αs τs h.2]
  | shrLoan α τ ih =>
      intro A αs τs h
      simp only [Value.substDecl, Value.sanitizeW, hl h.1, ih A αs τs h.2]
  | resLoan α p c β f ihp ihc ihf =>
      intro A αs τs h
      simp only [Value.substDecl, Value.sanitizeW, hl h.1, ihp A αs τs h.2.1,
        ihc A αs τs h.2.2.1, hl h.2.2.2.1, ihf A αs τs h.2.2.2.2]
  | resBorrow α p β f ihp ihf =>
      intro A αs τs h
      simp only [Value.substDecl, Value.sanitizeW, hl h.1, ihp A αs τs h.2.1, hl h.2.2.1,
        ihf A αs τs h.2.2.2]
  | box τ ih =>
      intro A αs τs h
      simp only [Value.substDecl, Value.sanitizeW, ih A αs τs h]
  | adt U βs fs ih =>
      intro A αs τs h
      simp only [Value.substDecl, Value.sanitizeW, hlist fs A αs τs ih h.2, List.map_map,
        Function.comp_def]
      congr 1
      exact List.map_congr_left (fun β hβ => hl (h.1 β hβ))
  | cons U k fs gs ihf ihg =>
      intro A αs τs h
      simp only [Value.substDecl, Value.sanitizeW, hlist fs A αs τs ihf h.1,
        hlist gs A αs τs ihg h.2]
  | bot τ ih =>
      intro A αs τs h
      simp only [Value.substDecl, Value.sanitizeW, ih A αs τs h]
  | fnPtr n C fs τ ihs ih =>
      intro A αs τs h
      have hαs : (αs.map (·.map (LftVar.shift 0))).map (LftVar.sanitizeW δ (n :: A)) =
          (αs.map (LftVar.sanitizeW δ A)).map (·.map (LftVar.shift 0)) := by
        simp only [List.map_map]
        refine List.map_congr_left (fun α _ => ?_)
        exact LftVar.sanitizeW_shift [] A n α
      have hτs : (τs.map (Value.shiftLft 0)).map (Value.sanitizeW δ (n :: A)) =
          (τs.map (Value.sanitizeW δ A)).map (Value.shiftLft 0) := by
        simp only [List.map_map]
        refine List.map_congr_left (fun τ _ => ?_)
        exact Value.sanitizeW_shiftLft A n τ []
      simp only [Value.substDecl, Value.sanitizeW, hlist fs (n :: A) _ _ ihs h.2.1,
        ih (n :: A) _ _ h.2.2, hαs, hτs, LftVarConstraint.sanitizeW_eq_map,
        TypeDecl.substConstraints, List.map_map, Function.comp_def]
      congr 1
      refine List.map_congr_left (fun c hc => ?_)
      rw [hl (h.1 c hc).1, hl (h.1 c hc).2, hαs, List.map_map]
      rfl
  | ifThenElse s τ₀ τ₁ ih₀ ih₁ =>
      intro A αs τs h
      simp only [Value.substDecl, Value.sanitizeW, ih₀ A αs τs h.1, ih₁ A αs τs h.2]

/-- Instantiating a locally closed declared type commutes with sanitizing. -/
theorem Value.sanitizeW_substDecl (T_d : TypeDecl) (f : Value) :
    ∀ (A : List Nat) (αs : List (Option LftVar)) (τs : List Value), f.Closed →
      (f.substDecl T_d αs τs).sanitizeW δ A =
        f.substDecl T_d (αs.map (LftVar.sanitizeW δ A)) (τs.map (Value.sanitizeW δ A)) :=
  fun A αs τs h => Value.sanitizeW_substDecl_gen T_d f A αs τs (Value.closedIn_of_closed h A)

/-- The fields of a well-formed declaration are locally closed. -/
private theorem TypeDecl.ctor_fields_LC' {D : DeclCtx} (hD : D.WellFormed)
    {T : String} {T_d : TypeDecl} (hd : D.HasTypeDecl T T_d) (n : Nat)
    {f : Value} (hf : f ∈ (T_d.ctor n).fields) : f.ClosedIn [] := by
  have hctor : T_d.ctor n ∈ T_d.constructors := by
    simp only [TypeDecl.ctor] at hf ⊢
    cases hn : T_d.constructors[n]? with
    | none => rw [hn] at hf; simp at hf
    | some Ctor => simpa using List.mem_of_getElem? hn
  obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hf
  exact ((hD.1 T T_d hd).2.1 _ hctor i hi).closed

/-- The field types of a declared constructor commute with sanitizing. -/
theorem TypeDecl.sanitizeW_fieldTypes {D : DeclCtx} (hD : D.WellFormed) {T : String}
    {T_d : TypeDecl} (hd : D.HasTypeDecl T T_d) (n : Nat) (αs : List (Option Lifetime))
    (τs : List Value) :
    (T_d.fieldTypes n αs τs).map (Value.sanitizeW δ []) =
      T_d.fieldTypes n αs (τs.map (Value.sanitizeW δ [])) := by
  simp only [TypeDecl.fieldTypes, List.map_map]
  refine List.map_congr_left (fun f hf => ?_)
  simp only [Function.comp_apply]
  rw [Value.sanitizeW_substDecl T_d f [] (αs.map LftVar.ofOpt) τs
    (TypeDecl.ctor_fields_LC' hD hd n hf), LftVar.map_sanitizeW_ofOpt]

/-! ### Well-formedness and compatibility -/

/-- Sanitizing both sides preserves compatibility. -/
theorem Compat.sanitizeW_nil {D : DeclCtx} (hD : D.WellFormed) {τ τ' : Value}
    (h : Compat D τ τ') : Compat D (τ.sanitizeW δ []) (τ'.sanitizeW δ []) := by
  induction h with
  | refl he => subst he; exact .refl rfl
  | symm _ ih => exact ih.symm
  | trans _ _ ih₁ ih₂ => exact ih₁.trans ih₂
  | tuple h₀ h₁ hlen _ ih =>
      subst h₀ h₁
      simp only [Value.sanitizeW]
      exact .tuple rfl rfl (by simpa using hlen) (fun i hi => by
        simp only [List.getElem_map]; exact ih i (by simpa using hi))
  | literalValue h₀ h₁ =>
      subst h₀ h₁
      simp only [Value.sanitizeW, Literal.Val.toType]
      exact .literalValue rfl rfl
  | mutBorrow h₀ h₁ _ _ ih₁ ih₂ =>
      subst h₀ h₁
      simp only [Value.sanitizeW, LftVar.sanitizeW_bind_free]
      exact .mutBorrow rfl rfl ih₁ ih₂
  | shrBorrow h₀ h₁ _ ih =>
      subst h₀ h₁
      simp only [Value.sanitizeW, LftVar.sanitizeW_bind_free]
      exact .shrBorrow rfl rfl ih
  | box h₀ h₁ _ ih =>
      subst h₀ h₁
      simp only [Value.sanitizeW]
      exact .box rfl rfl ih
  | mutLoan h₀ _ ih =>
      subst h₀
      simp only [Value.sanitizeW, LftVar.sanitizeW_bind_free]
      exact .mutLoan rfl ih
  | shrLoan h₀ _ ih =>
      subst h₀
      simp only [Value.sanitizeW, LftVar.sanitizeW_bind_free]
      exact .shrLoan rfl ih
  | resBorrow h₀ _ ih =>
      subst h₀
      simp only [Value.sanitizeW, LftVar.sanitizeW_bind_free] at ih ⊢
      exact .resBorrow rfl ih
  | resLoan h₀ _ _ _ ihpc ihcf ihc =>
      subst h₀
      simp only [Value.sanitizeW, LftVar.sanitizeW_bind_free]
      exact .resLoan rfl ihpc ihcf ihc
  | bot h₀ _ ih =>
      subst h₀
      simp only [Value.sanitizeW]
      exact .bot rfl ih
  | adt h₀ h₁ hlenα hlen _ ih =>
      subst h₀ h₁
      simp only [Value.sanitizeW, LftVar.map_sanitizeW_ofOpt]
      exact .adt rfl rfl hlenα (by simpa using hlen) (fun j hj => by
        simp only [List.getElem_map]; exact ih j (by simpa using hj))
  | consAdt h₀ h₁ hd hlenα hlenτ _ hn hτf hlenυ _ ihτ ihυ =>
      subst h₀ h₁ hτf
      simp only [Value.sanitizeW, LftVar.map_sanitizeW_ofOpt]
      refine .consAdt rfl rfl hd hlenα (by simpa using hlenτ) (fun j hj => by
          simp only [List.getElem_map]; exact ihτ j (by simpa using hj)) hn
        (TypeDecl.sanitizeW_fieldTypes hD hd _ _ _).symm (by simpa using hlenυ) (fun k hk => ?_)
      simp only [List.getElem_map]
      exact ihυ k (by simpa using hk)
  | @fnPtr _ _ n n' C C' τs τs' τ τ' γs γs' h₀ h₁ hγ hγ' hlen hC hC' _ _ ihs ih =>
      subst h₀ h₁
      have hγl : (γs.map some).length = n := by simpa using hγ
      have hγl' : (γs'.map some).length = n' := by simpa using hγ'
      simp only [Value.sanitizeW]
      refine .fnPtr rfl rfl hγ hγ' (by simpa using hlen)
        (by rw [LftVarConstraint.openBody_sanitizeW_of_closed hγl hC]; exact hC)
        (by rw [LftVarConstraint.openBody_sanitizeW_of_closed hγl' hC']; exact hC')
        (fun k hk => ?_) ?_
      · simp only [List.getElem_map, ← Value.sanitizeW_openBody hγl, ← Value.sanitizeW_openBody hγl']
        exact ihs k (by simpa using hk)
      · rw [← Value.sanitizeW_openBody hγl, ← Value.sanitizeW_openBody hγl']
        exact ih
  | symbolic h₀ _ ih =>
      subst h₀
      simp only [Value.sanitizeW] at ih ⊢
      exact .symbolic rfl ih
  | ifThenElse h₀ _ _ ih₀ ih₁ =>
      subst h₀
      simp only [Value.sanitizeW]
      exact .ifThenElse rfl ih₀ ih₁


/-- Sanitizing preserves well-formedness. -/
theorem Value.WellFormedL.sanitizeW {D : DeclCtx} (hD : D.WellFormed) {Δ : TyVarCtx} :
    ∀ (τ : Value), τ.WellFormedL D Δ → (τ.sanitizeW δ []).WellFormedL D Δ := by
  intro τ
  induction τ using Value.induct_open with
  | lit => intro h; simpa only [Value.sanitizeW] using h
  | var => intro h; simpa only [Value.sanitizeW] using h
  | symbolic => intro h; simpa only [Value.sanitizeW] using h
  | tuple τs ih =>
      intro h
      rw [Value.WellFormedL.tuple_iff] at h
      simp only [Value.sanitizeW, Value.WellFormedL.tuple_iff, List.mem_map]
      rintro _ ⟨τ, hτ, rfl⟩
      exact ih τ hτ (h τ hτ)
  | mutBorrow α τ_p τ_c ihp ihc =>
      intro h
      rw [Value.WellFormedL.mutBorrow_iff] at h
      simp only [Value.sanitizeW, Value.WellFormedL.mutBorrow_iff]
      exact ⟨Compat.sanitizeW_nil hD h.1, ihp h.2.1, ihc h.2.2⟩
  | shrBorrow α τ ih =>
      intro h
      simp only [Value.sanitizeW, Value.WellFormedL.shrBorrow_iff] at h ⊢
      exact ih h
  | mutLoan α τ ih =>
      intro h
      simp only [Value.sanitizeW, Value.WellFormedL.mutLoan_iff] at h ⊢
      exact ih h
  | shrLoan α τ ih =>
      intro h
      simp only [Value.sanitizeW, Value.WellFormedL.shrLoan_iff] at h ⊢
      exact ih h
  | resBorrow α τ_p β τ_f ihp ihf =>
      intro h
      rw [Value.WellFormedL.resBorrow_iff] at h
      simp only [Value.sanitizeW, Value.WellFormedL.resBorrow_iff]
      exact ⟨Compat.sanitizeW_nil hD h.1, ihp h.2.1, ihf h.2.2⟩
  | resLoan α τ_p τ_c β τ_f ihp ihc ihf =>
      intro h
      rw [Value.WellFormedL.resLoan_iff] at h
      simp only [Value.sanitizeW, Value.WellFormedL.resLoan_iff]
      exact ⟨Compat.sanitizeW_nil hD h.1, Compat.sanitizeW_nil hD h.2.1, ihp h.2.2.1,
        ihc h.2.2.2.1, ihf h.2.2.2.2⟩
  | box τ ih =>
      intro h
      simp only [Value.sanitizeW, Value.WellFormedL.box_iff] at h ⊢
      exact ih h
  | bot τ ih =>
      intro h
      simp only [Value.sanitizeW, Value.WellFormedL.bot_iff] at h ⊢
      exact ih h
  | ifThenElse s τ₀ τ₁ ih₀ ih₁ =>
      intro h
      rw [Value.WellFormedL.ifThenElse_iff] at h
      simp only [Value.sanitizeW, Value.WellFormedL.ifThenElse_iff]
      exact ⟨Compat.sanitizeW_nil hD h.1, ih₀ h.2.1, ih₁ h.2.2⟩
  | adt T αs τs ih =>
      intro h
      rw [Value.WellFormedL.adt_iff] at h
      simp only [Value.sanitizeW]
      rw [Value.WellFormedL.adt_iff]
      refine ⟨by simpa only [List.length_map] using h.1, ?_⟩
      simp only [List.mem_map]
      rintro _ ⟨τ, hτ, rfl⟩
      exact ih τ hτ (h.2 τ hτ)
  | cons T m τs υs ihτ ihυ =>
      intro h
      rw [Value.WellFormedL.cons_iff] at h
      obtain ⟨hτs, ⟨T_d, hd, hlenτ, hm, hlen, hcomp⟩, hυs⟩ := h
      simp only [Value.sanitizeW]
      have hf := TypeDecl.sanitizeW_fieldTypes (δ := δ) hD hd m
        (List.replicate T_d.lifetimes.length none) τs
      rw [Value.WellFormedL.cons_iff]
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
      rw [Value.WellFormedL.fnPtr_iff] at h
      obtain ⟨βs, hlen, hC, hτs, hτ⟩ := h
      have hlen' : (βs.map some).length = n := by simp [hlen]
      simp only [Value.sanitizeW]
      rw [Value.WellFormedL.fnPtr_iff]
      refine ⟨βs, hlen, by rw [LftVarConstraint.openBody_sanitizeW_of_closed hlen' hC]; exact hC,
        ?_, ?_⟩
      · simp only [List.mem_map]
        rintro _ ⟨τ', hτ', rfl⟩
        rw [← Value.sanitizeW_openBody hlen']
        exact (ihopen 0 (βs.map some)).1 τ' hτ' (hτs τ' hτ')
      · rw [← Value.sanitizeW_openBody hlen']
        exact (ihopen 0 (βs.map some)).2 hτ

/-- A closed value is compatible with its sanitized form, which is itself.
    (For a value with a dangling bound lifetime this fails: the rules of `Compat`
    only relate free lifetimes, `Compat-Refl` aside.) -/
theorem Value.compat_sanitizeW {D : DeclCtx} {τ : Value} (hc : τ.Closed) (A : List Nat) :
    Compat D τ (τ.sanitizeW δ A) := by
  rw [Value.sanitizeW_of_LC τ A (Value.closedIn_of_closed hc A)]
  exact .refl rfl

/-- A closed value is layout-equivalent to its sanitized form, which is itself. -/
theorem Value.layoutEquivalent_sanitizeW {D : DeclCtx} (τ : Value) (A : List Nat)
    (hc : τ.Closed) : Value.LayoutEquivalent D τ (τ.sanitizeW δ A) := by
  rw [Value.sanitizeW_of_LC τ A (Value.closedIn_of_closed hc A)]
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
        · simp only [LftVar.sanitizeW, hA, h, if_true, hb]
        · simp only [LftVar.sanitizeW, hA, h, if_false, LftVar.mapFree_ofOpt, hb]

theorem LftVarConstraint.mapFree_sanitizeW (g : Option Lifetime → Option Lifetime)
    (A : List Nat) (C : List LftVarConstraint) :
    LftVarConstraint.mapFree g (LftVarConstraint.sanitizeW δ A C) =
      LftVarConstraint.sanitizeW (g δ) A (LftVarConstraint.mapFree g C) := by
  simp only [LftVarConstraint.mapFree, LftVarConstraint.sanitizeW, List.map_map,
    Function.comp_def, LftVar.mapFree_sanitizeW]

/-- Mapping the free lifetimes commutes with sanitizing, the filler being mapped too. -/
theorem Value.mapOpt_sanitizeW (g : Option Lifetime → Option Lifetime) (τ : Value) :
    ∀ A, (τ.sanitizeW δ A).mapOptLifetimes g = (τ.mapOptLifetimes g).sanitizeW (g δ) A := by
  have hlist : ∀ (τs : List Value) (A : List Nat),
      (∀ τ ∈ τs, (τ.sanitizeW δ A).mapOptLifetimes g = (τ.mapOptLifetimes g).sanitizeW (g δ) A) →
      (τs.map (Value.sanitizeW δ A)).map (Value.mapOptLifetimes g) =
        (τs.map (Value.mapOptLifetimes g)).map (Value.sanitizeW (g δ) A) := by
    intro τs A ih
    simp only [List.map_map]
    exact List.map_congr_left (fun τ hτ => ih τ hτ)
  induction τ using Value.induct with
  | lit => intro A; simp only [Value.sanitizeW, Value.mapOptLifetimes]
  | var => intro A; simp only [Value.sanitizeW, Value.mapOptLifetimes]
  | symbolic => intro A; simp only [Value.sanitizeW, Value.mapOptLifetimes]
  | tuple vs ih =>
      intro A
      simp only [Value.sanitizeW, Value.mapOptLifetimes, hlist vs A (fun v hv => ih v hv A)]
  | mutBorrow α p q ihp ihq =>
      intro A
      simp only [Value.sanitizeW, Value.mapOptLifetimes, ihp A, ihq A, LftVar.mapFree_sanitizeW]
  | shrBorrow α v ih =>
      intro A
      simp only [Value.sanitizeW, Value.mapOptLifetimes, ih A, LftVar.mapFree_sanitizeW]
  | mutLoan α v ih =>
      intro A
      simp only [Value.sanitizeW, Value.mapOptLifetimes, ih A, LftVar.mapFree_sanitizeW]
  | shrLoan α v ih =>
      intro A
      simp only [Value.sanitizeW, Value.mapOptLifetimes, ih A, LftVar.mapFree_sanitizeW]
  | resBorrow α p β f ihp ihf =>
      intro A
      simp only [Value.sanitizeW, Value.mapOptLifetimes, ihp A, ihf A, LftVar.mapFree_sanitizeW]
  | resLoan α p q β f ihp ihq ihf =>
      intro A
      simp only [Value.sanitizeW, Value.mapOptLifetimes, ihp A, ihq A, ihf A,
        LftVar.mapFree_sanitizeW]
  | box v ih => intro A; simp only [Value.sanitizeW, Value.mapOptLifetimes, ih A]
  | adt T αs vs ih =>
      intro A
      simp only [Value.sanitizeW, Value.mapOptLifetimes, hlist vs A (fun v hv => ih v hv A),
        List.map_map, Function.comp_def, LftVar.mapFree_sanitizeW]
  | cons T n ts vs iht ihv =>
      intro A
      simp only [Value.sanitizeW, Value.mapOptLifetimes, hlist ts A (fun v hv => iht v hv A),
        hlist vs A (fun v hv => ihv v hv A)]
  | bot v ih => intro A; simp only [Value.sanitizeW, Value.mapOptLifetimes, ih A]
  | fnPtr n C τs τ ihs ih =>
      intro A
      simp only [Value.sanitizeW, Value.mapOptLifetimes,
        hlist τs (n :: A) (fun v hv => ihs v hv (n :: A)), ih (n :: A),
        LftVarConstraint.mapFree_sanitizeW]
  | ifThenElse s a b iha ihb =>
      intro A; simp only [Value.sanitizeW, Value.mapOptLifetimes, iha A, ihb A]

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
theorem Value.allLifetimes_sanitizeW_subset (τ : Value) :
    ∀ A, (τ.sanitizeW δ A).allLifetimes ⊆
      τ.allLifetimes ∪ LftVar.freeLifetimes (LftVar.ofOpt δ) := by
  have hlist : ∀ (τs : List Value) (A : List Nat),
      (∀ τ ∈ τs, (τ.sanitizeW δ A).allLifetimes ⊆
        τ.allLifetimes ∪ LftVar.freeLifetimes (LftVar.ofOpt δ)) →
      (τs.map (Value.sanitizeW δ A)).foldl (fun acc τ => acc ∪ τ.allLifetimes) ∅ ⊆
        τs.foldl (fun acc τ => acc ∪ τ.allLifetimes) ∅ ∪ LftVar.freeLifetimes (LftVar.ofOpt δ) := by
    intro τs A ih
    rw [List.foldl_map]
    exact foldl_union_subsetW _ _ τs _ ih
  have hα := LftVar.freeLifetimes_sanitizeW_subset (δ := δ)
  induction τ using Value.induct with
  | lit => intro A; simp [Value.sanitizeW, Value.allLifetimes]
  | var => intro A; simp [Value.sanitizeW, Value.allLifetimes]
  | symbolic => intro A; simp [Value.sanitizeW, Value.allLifetimes]
  | tuple vs ih =>
      intro A
      simpa only [Value.sanitizeW, Value.allLifetimes] using hlist vs A (fun v hv => ih v hv A)
  | mutBorrow α p q ihp ihq =>
      intro A x hx
      simp only [Value.sanitizeW, Value.allLifetimes, Finset.mem_union] at hx ⊢
      rcases hx with (hx | hx) | hx
      · rcases Finset.mem_union.mp (hα A α hx) with h | h <;> tauto
      · rcases Finset.mem_union.mp (ihp A hx) with h | h <;> tauto
      · rcases Finset.mem_union.mp (ihq A hx) with h | h <;> tauto
  | shrBorrow α v ih | mutLoan α v ih | shrLoan α v ih =>
      intro A x hx
      simp only [Value.sanitizeW, Value.allLifetimes, Finset.mem_union] at hx ⊢
      rcases hx with hx | hx
      · rcases Finset.mem_union.mp (hα A α hx) with h | h <;> tauto
      · rcases Finset.mem_union.mp (ih A hx) with h | h <;> tauto
  | resBorrow α p β f ihp ihf =>
      intro A x hx
      simp only [Value.sanitizeW, Value.allLifetimes, Finset.mem_union] at hx ⊢
      rcases hx with ((hx | hx) | hx) | hx
      · rcases Finset.mem_union.mp (hα A α hx) with h | h <;> tauto
      · rcases Finset.mem_union.mp (ihp A hx) with h | h <;> tauto
      · rcases Finset.mem_union.mp (hα A β hx) with h | h <;> tauto
      · rcases Finset.mem_union.mp (ihf A hx) with h | h <;> tauto
  | resLoan α p q β f ihp ihq ihf =>
      intro A x hx
      simp only [Value.sanitizeW, Value.allLifetimes, Finset.mem_union] at hx ⊢
      rcases hx with (((hx | hx) | hx) | hx) | hx
      · rcases Finset.mem_union.mp (hα A α hx) with h | h <;> tauto
      · rcases Finset.mem_union.mp (ihp A hx) with h | h <;> tauto
      · rcases Finset.mem_union.mp (ihq A hx) with h | h <;> tauto
      · rcases Finset.mem_union.mp (hα A β hx) with h | h <;> tauto
      · rcases Finset.mem_union.mp (ihf A hx) with h | h <;> tauto
  | box v ih | bot v ih =>
      intro A; simpa only [Value.sanitizeW, Value.allLifetimes] using ih A
  | adt T αs vs ih =>
      intro A x hx
      simp only [Value.sanitizeW, Value.allLifetimes, Finset.mem_union] at hx ⊢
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
      simp only [Value.sanitizeW, Value.allLifetimes, Finset.mem_union] at hx ⊢
      rcases hx with hx | hx
      · rcases Finset.mem_union.mp (hlist ts A (fun v hv => iht v hv A) hx) with h | h <;> tauto
      · rcases Finset.mem_union.mp (hlist vs A (fun v hv => ihv v hv A) hx) with h | h <;> tauto
  | fnPtr n C τs τ ihs ih =>
      intro A x hx
      simp only [Value.sanitizeW, Value.allLifetimes, Finset.mem_union] at hx ⊢
      rcases hx with (hx | hx) | hx
      · rcases Finset.mem_union.mp (LftVarConstraint.lifetimes_sanitizeW_subset (n :: A) C hx)
          with h | h <;> tauto
      · rcases Finset.mem_union.mp (hlist τs (n :: A) (fun v hv => ihs v hv (n :: A)) hx)
          with h | h <;> tauto
      · rcases Finset.mem_union.mp (ih (n :: A) hx) with h | h <;> tauto
  | ifThenElse s a b iha ihb =>
      intro A x hx
      simp only [Value.sanitizeW, Value.allLifetimes, Finset.mem_union] at hx ⊢
      rcases hx with hx | hx
      · rcases Finset.mem_union.mp (iha A hx) with h | h <;> tauto
      · rcases Finset.mem_union.mp (ihb A hx) with h | h <;> tauto

/-- **`callable` is preserved by sanitizing**: the dangling bound lifetimes of a
    `callable` type only occur in the constraints of its function pointers, which
    `callable` ignores. -/
theorem Value.Callable.sanitizeW_lt {D : DeclCtx} {Δ : TyVarCtx} :
    ∀ (N : Nat) (τ : Value), τ.nodes < N → τ.Callable D Δ →
      (τ.sanitizeW δ []).Callable D Δ := by
  intro N
  induction N with
  | zero => exact fun τ hτ => absurd hτ (Nat.not_lt_zero _)
  | succ N IH =>
    intro τ hN h
    have hcs := h
    cases h with
    | lit he =>
      subst he
      simp only [Value.sanitizeW]
      exact .lit rfl
    | var he hv =>
      subst he
      simp only [Value.sanitizeW]
      exact .var rfl hv
    | @tuple _ τs he hs =>
      subst he
      simp only [Value.nodes] at hN
      simp only [Value.sanitizeW]
      refine .tuple rfl (fun i hi => ?_)
      have hi' : i < τs.length := by simpa using hi
      have := Values.nodes_getElem_le τs i hi'
      simp only [List.getElem_map]
      exact IH τs[i] (by omega) (hs i hi')
    | @mutBorrow _ α τ_p τ_c he hp hc =>
      subst he
      simp only [Value.nodes] at hN
      have hα : LftVar.sanitizeW δ [] (α : Option LftVar) = (α : Option LftVar) := by
        rcases α with _ | a
        · rfl
        · rfl
      simp only [Value.sanitizeW, hα]
      exact .mutBorrow rfl (IH τ_p (by omega) hp) (IH τ_c (by omega) hc)
    | @shrBorrow _ α τ₀ he hτ =>
      subst he
      simp only [Value.nodes] at hN
      have hα : LftVar.sanitizeW δ [] (α : Option LftVar) = (α : Option LftVar) := by
        rcases α with _ | a
        · rfl
        · rfl
      simp only [Value.sanitizeW, hα]
      exact .shrBorrow rfl (IH τ₀ (by omega) hτ)
    | @box _ τ₀ he hτ =>
      subst he
      simp only [Value.nodes] at hN
      simp only [Value.sanitizeW]
      exact .box rfl (IH τ₀ (by omega) hτ)
    | @adt _ T T_d αs τs he hd hc hτs =>
      subst he
      simp only [Value.nodes] at hN
      have hαs : (αs.map LftVar.ofOpt).map (LftVar.sanitizeW δ []) = αs.map LftVar.ofOpt := by
        rw [List.map_map]
        refine List.map_congr_left (fun a _ => ?_)
        rcases a with _ | a
        · rfl
        · rfl
      simp only [Value.sanitizeW, hαs]
      refine .adt rfl hd hc (fun j hj => ?_)
      have hj' : j < τs.length := by simpa using hj
      have := Values.nodes_getElem_le τs j hj'
      simp only [List.getElem_map]
      exact IH τs[j] (by omega) (hτs j hj')
    | @cons _ T n τs υs he hυ =>
      subst he
      simp only [Value.nodes] at hN
      simp only [Value.sanitizeW]
      refine .cons rfl (fun k hk => ?_)
      have hk' : k < υs.length := by simpa using hk
      have := Values.nodes_getElem_le υs k hk'
      simp only [List.getElem_map]
      exact IH υs[k] (by omega) (hυ k hk')
    | @fnPtr _ n C τs τ₀ βs he _ _ _ =>
      subst he
      simp only [Value.nodes] at hN
      simp only [Value.sanitizeW]
      refine Value.Callable.fnPtr_of_open (fun γs hγ => ⟨fun k hk => ?_, ?_⟩)
      · have hk' : k < τs.length := by simpa using hk
        have hγ' : (γs.map some).length = n := by simpa using hγ
        have := Values.nodes_getElem_le τs k hk'
        simp only [List.getElem_map]
        rw [← Value.sanitizeW_openBody hγ']
        refine IH _ ?_ ((hcs.fnPtr_open hγ).1 k hk')
        rw [Value.openBody, Value.nodes_openLft]
        omega
      · have hγ' : (γs.map some).length = n := by simpa using hγ
        rw [← Value.sanitizeW_openBody hγ']
        refine IH _ ?_ ((hcs.fnPtr_open hγ).2)
        rw [Value.openBody, Value.nodes_openLft]
        omega

/-- `callable` is preserved by sanitizing. -/
theorem Value.Callable.sanitizeW {D : DeclCtx} {Δ : TyVarCtx} {τ : Value}
    (h : τ.Callable D Δ) : (τ.sanitizeW δ []).Callable D Δ :=
  Value.Callable.sanitizeW_lt _ τ (Nat.lt_succ_self _) h

/-- The `Subtype-FnPtr` case of `subtypeBlock_sanitizeW`: the premises of the source rule,
    sanitized with the filler `replace_dead(Γ, γ, δ)`, are the premises of the rule for the
    `δ`-sanitized pointers (up to re-choosing `γ` and `β⃗`). -/
theorem Subtype.fnPtr_sanitizeW {D : DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx} {Α : LftSet}
    {τ_fn τ'_fn : Value} {γ η : Lifetime} {n n' : Nat} {C C' : List LftVarConstraint}
    {τs τs' : List Value} {τ τ' : Value} {βs ιs : List Lifetime}
    (hcs : τ_fn.Callable D Δ) (hcs' : τ'_fn.Callable D Δ) (hwf' : τ'_fn.WellFormed D Δ)
    (hγ : γ ∉ Γ.lifetimes ∪ τ_fn.allLifetimes ∪ τ'_fn.allLifetimes)
    (hv₀ : Value.replaceDead Γ γ τ_fn = .fnPtr n C τs τ)
    (hv₁ : Value.replaceDead Γ γ τ'_fn = .fnPtr n' C' τs' τ')
    (hlen : τs.length = τs'.length)
    (hfr : Fresh n' βs ((Γ.freshBelow γ).lifetimes ∪ τ_fn.allLifetimes ∪ τ'_fn.allLifetimes))
    (hcl' : LftVarConstraint.Closed (LftVarConstraint.openBody (βs.map some) C'))
    (hη : η ∉ ((Γ.freshBelow γ).extend βs (LftVarConstraint.openFree (βs.map some) C')).lifetimes ∪
      τ_fn.allLifetimes ∪ τ'_fn.allLifetimes)
    (hιlen : ιs.length = n) (hιlive : ∀ ι ∈ ιs, LftLive (((Γ.freshBelow γ).extend βs (LftVarConstraint.openFree (βs.map some) C')).freshBelow η) ι)
    (hcl : LftVarConstraint.Closed (LftVarConstraint.openBody (ιs.map some) C))
    (hsat : (((Γ.freshBelow γ).extend βs (LftVarConstraint.openFree (βs.map some) C')).freshBelow η).SatisfiesList
      (LftVarConstraint.openFree (ιs.map some) C))
    (ihargs : ∀ k (hk : k < τs.length) (ε : Option Lifetime),
      Subtype D Δ (((Γ.freshBelow γ).extend βs (LftVarConstraint.openFree (βs.map some) C')).freshBelow η) ∅
        (((τs'[k]'(hlen ▸ hk)).openBody (βs.map some)).sanitizeW ε [])
        ((τs[k].openBody (ιs.map some)).sanitizeW ε []))
    (ihret : ∀ ε : Option Lifetime,
      Subtype D Δ (((Γ.freshBelow γ).extend βs (LftVarConstraint.openFree (βs.map some) C')).freshBelow η) ∅
        ((τ.openBody (ιs.map some)).sanitizeW ε []) ((τ'.openBody (βs.map some)).sanitizeW ε []))
    (δ : Option Lifetime) :
    Subtype D Δ Γ Α (τ_fn.sanitizeW δ []) (τ'_fn.sanitizeW δ []) := by
  have hβn : (βs.map some).length = n' := by simpa using hfr.1
  have hιn : (ιs.map some).length = n := by simpa using hιlen
  -- `η` avoids `Γ' = Γ.freshBelow γ` (the premise context kills nothing)
  have hηΓ : η ∉ (Γ.freshBelow γ).lifetimes := by
    have hv₁r : τ'_fn.mapOptLifetimes (Γ.substDead γ) = .fnPtr n' C' τs' τ' := hv₁
    obtain ⟨C₁, τs₁, τ₁, hτ'⟩ := Value.eq_fnPtr_of_mapOptLifetimes hv₁r
    rw [hτ'] at hv₁r
    simp only [Value.mapOptLifetimes, Value.fnPtr.injEq] at hv₁r
    obtain ⟨-, hC', -, -⟩ := hv₁r
    subst hC'
    exact (fnPrem_δ_fresh hcl' (fun hm => hη (Finset.mem_union_left _
      (Finset.mem_union_left _ hm)))).1
  obtain ⟨x₀, hx₀⟩ := Lifetime.exists_fresh (Γ.lifetimes ∪ insert γ βs.toFinset ∪ {η})
  have hx₀Γ : x₀ ∉ Γ.live := fun h =>
    hx₀ (Finset.mem_union_left _ (Finset.mem_union_left _ (LftCtx.live_sub_lifetimes Γ x₀ h)))
  -- the filler `δ₀` has the image of `δ` under every `substDead`, and avoids `γ` and `β⃗`
  let δ₀ : Option Lifetime := if LftDead Γ δ then some x₀ else δ
  have hδ₀ : ∀ γ₁, Γ.substDead γ₁ δ₀ = Γ.substDead γ₁ δ := by
    intro γ₁
    by_cases hd : LftDead Γ δ
    · simp only [δ₀, if_pos hd, LftCtx.substDead, if_pos (LftDead.mem hx₀Γ)]
    · simp only [δ₀, if_neg hd]
  have hδ₀av : ∀ y ∈ LftVar.freeLifetimes (LftVar.ofOpt δ₀), y ≠ γ ∧ y ∉ βs ∧ y ≠ η := by
    intro y hy
    by_cases hd : LftDead Γ δ
    · simp only [δ₀, if_pos hd, LftVar.freeLifetimes_ofOpt, Option.toList_some,
        List.toFinset_cons, List.toFinset_nil, insert_empty_eq, Finset.mem_singleton] at hy
      subst hy
      refine ⟨fun h => hx₀ (Finset.mem_union_left _ (Finset.mem_union_right _ (h ▸ Finset.mem_insert_self _ _))), fun h =>
        hx₀ (Finset.mem_union_left _ (Finset.mem_union_right _ (Finset.mem_insert_of_mem (List.mem_toFinset.mpr h)))),
        fun h => hx₀ (Finset.mem_union_right _ (Finset.mem_singleton.mpr h))⟩
    · simp only [δ₀, if_neg hd] at hy
      rcases δ with _ | z
      · exact absurd LftDead.empty hd
      · simp only [LftVar.freeLifetimes_ofOpt, Option.toList_some, List.toFinset_cons,
          List.toFinset_nil, insert_empty_eq, Finset.mem_singleton] at hy
        subst hy
        have hz : y ∈ Γ.live := by
          by_contra hn
          exact hd (LftDead.mem hn)
        refine ⟨fun h => hγ (by
          subst h
          simp only [Finset.mem_union]
          exact Or.inl (Or.inl (LftCtx.live_sub_lifetimes Γ _ hz))), fun h => ?_,
          fun h => hηΓ (h ▸ LftCtx.live_sub_lifetimes _ _ (Finset.mem_insert_of_mem hz))⟩
        exact hfr.not_mem h (by
          simp only [Finset.mem_union]
          exact Or.inl (Or.inl (LftCtx.live_sub_lifetimes (Γ.freshBelow γ) y
            (Finset.mem_insert_of_mem hz))))
  have hv₀' : τ_fn.mapOptLifetimes (Γ.substDead γ) = .fnPtr n C τs τ := hv₀
  have hv₁' : τ'_fn.mapOptLifetimes (Γ.substDead γ) = .fnPtr n' C' τs' τ' := hv₁
  have hf₀ : (τ_fn.sanitizeW δ₀ []).mapOptLifetimes (Γ.substDead γ) = .fnPtr n
      (LftVarConstraint.sanitizeW (Γ.substDead γ δ) [n] C) (τs.map (Value.sanitizeW (Γ.substDead γ δ) [n]))
      (τ.sanitizeW (Γ.substDead γ δ) [n]) := by
    rw [Value.mapOpt_sanitizeW, hδ₀, hv₀']
    simp only [Value.sanitizeW]
  have hf₁ : (τ'_fn.sanitizeW δ₀ []).mapOptLifetimes (Γ.substDead γ) = .fnPtr n'
      (LftVarConstraint.sanitizeW (Γ.substDead γ δ) [n'] C')
      (τs'.map (Value.sanitizeW (Γ.substDead γ δ) [n'])) (τ'.sanitizeW (Γ.substDead γ δ) [n']) := by
    rw [Value.mapOpt_sanitizeW, hδ₀, hv₁']
    simp only [Value.sanitizeW]
  have hprem : FnPremAt (SubR D Δ) (Γ.freshBelow γ) n βs η
      (LftVarConstraint.sanitizeW (Γ.substDead γ δ) [n] C)
      (τs.map (Value.sanitizeW (Γ.substDead γ δ) [n])) (τ.sanitizeW (Γ.substDead γ δ) [n])
      (LftVarConstraint.sanitizeW (Γ.substDead γ δ) [n'] C')
      (τs'.map (Value.sanitizeW (Γ.substDead γ δ) [n'])) (τ'.sanitizeW (Γ.substDead γ δ) [n']) := by
    refine ⟨by simpa using hlen, ?_, ιs, hιlen, ?_, ?_, ?_, fun k hk => ?_, ?_⟩
    · rw [LftVarConstraint.openBody_sanitizeW_of_closed hβn hcl']; exact hcl'
    · rw [LftVarConstraint.openFree_sanitizeW_of_closed hβn hcl']; exact hιlive
    · rw [LftVarConstraint.openBody_sanitizeW_of_closed hιn hcl]; exact hcl
    · rw [LftVarConstraint.openFree_sanitizeW_of_closed hβn hcl',
        LftVarConstraint.openFree_sanitizeW_of_closed hιn hcl]
      exact hsat
    · have hk' : k < τs.length := by simpa using hk
      simp only [SubR, List.getElem_map]
      rw [LftVarConstraint.openFree_sanitizeW_of_closed hβn hcl',
        ← Value.sanitizeW_openBody hβn, ← Value.sanitizeW_openBody hιn]
      exact ihargs k hk' (Γ.substDead γ δ)
    · simp only [SubR]
      rw [LftVarConstraint.openFree_sanitizeW_of_closed hβn hcl',
        ← Value.sanitizeW_openBody hβn, ← Value.sanitizeW_openBody hιn]
      exact ihret (Γ.substDead γ δ)
  have havoid : ∀ (v : Value) {y : Lifetime}, y ∈ (v.sanitizeW δ₀ []).allLifetimes →
      y ∈ v.allLifetimes ∨ (y ≠ γ ∧ y ∉ βs ∧ y ≠ η) := by
    intro v y hy
    rcases Finset.mem_union.mp (Value.allLifetimes_sanitizeW_subset v [] hy) with h | h
    · exact Or.inl h
    · exact Or.inr (hδ₀av y h)
  have hγ₀ : γ ∉ Γ.lifetimes ∪ (τ_fn.sanitizeW δ₀ []).allLifetimes ∪
      (τ'_fn.sanitizeW δ₀ []).allLifetimes := by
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
  have hβ₀ : Fresh n' βs ((Γ.freshBelow γ).lifetimes ∪ (τ_fn.sanitizeW δ₀ []).allLifetimes ∪
      (τ'_fn.sanitizeW δ₀ []).allLifetimes) := by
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
      (LftVarConstraint.sanitizeW (Γ.substDead γ δ) [n'] C'))).lifetimes ∪
      (τ_fn.sanitizeW δ₀ []).allLifetimes ∪ (τ'_fn.sanitizeW δ₀ []).allLifetimes := by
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
  have hrel := FnRel.of_at (SubR.ops D Δ) hγ₀ hf₀ hf₁ hβ₀ hη₀ hprem
  obtain ⟨γ', hγ'⟩ := Lifetime.exists_fresh (Γ.lifetimes ∪ (τ_fn.sanitizeW δ₀ []).allLifetimes ∪
    (τ'_fn.sanitizeW δ₀ []).allLifetimes ∪
    ((τ_fn.sanitizeW δ []).allLifetimes ∪ (τ'_fn.sanitizeW δ []).allLifetimes))
  obtain ⟨n₂, n₂', C₂, C₂', τs₂, τs₂', τ₂, τ₂', h₂, h₂', hall⟩ :=
    hrel γ' (fun h => hγ' (Finset.mem_union_left _ h))
  have hsame : ∀ v : Value, (v.sanitizeW δ []).mapOptLifetimes (Γ.substDead γ') =
      (v.sanitizeW δ₀ []).mapOptLifetimes (Γ.substDead γ') := fun v => by
    rw [Value.mapOpt_sanitizeW, Value.mapOpt_sanitizeW, hδ₀]
  obtain ⟨βs', hβs'⟩ := Fresh.exists ((Γ.freshBelow γ').lifetimes ∪
    (τ_fn.sanitizeW δ₀ []).allLifetimes ∪ (τ'_fn.sanitizeW δ₀ []).allLifetimes ∪
    ((τ_fn.sanitizeW δ []).allLifetimes ∪ (τ'_fn.sanitizeW δ []).allLifetimes)) n₂'
  obtain ⟨η', hη'⟩ := Lifetime.exists_fresh (((Γ.freshBelow γ').extend βs'
    (LftVarConstraint.openFree (βs'.map some) C₂')).lifetimes ∪
    (τ_fn.sanitizeW δ₀ []).allLifetimes ∪ (τ'_fn.sanitizeW δ₀ []).allLifetimes ∪
    ((τ_fn.sanitizeW δ []).allLifetimes ∪ (τ'_fn.sanitizeW δ []).allLifetimes))
  obtain ⟨hlen₂, hcl₂', ιs₂, hιlen₂, hlive₂, hcl₂, hsat₂, hargs₂, hret₂⟩ :=
    hall βs' (hβs'.mono (fun x hx => Finset.mem_union_left _ hx)) η'
      (fun h => hη' (Finset.mem_union_left _ h))
  have hγ'f : γ' ∉ Γ.lifetimes ∪ (τ_fn.sanitizeW δ []).allLifetimes ∪
      (τ'_fn.sanitizeW δ []).allLifetimes := fun h => hγ' (by
    rcases Finset.mem_union.mp h with h | h
    · rcases Finset.mem_union.mp h with h | h
      · exact Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_left _ h))
      · exact Finset.mem_union_right _ (Finset.mem_union_left _ h)
    · exact Finset.mem_union_right _ (Finset.mem_union_right _ h))
  have hβf : Fresh n₂' βs' ((Γ.freshBelow γ').lifetimes ∪ (τ_fn.sanitizeW δ []).allLifetimes ∪
      (τ'_fn.sanitizeW δ []).allLifetimes) := hβs'.mono (fun x hx => by
    rcases Finset.mem_union.mp hx with hx | hx
    · rcases Finset.mem_union.mp hx with hx | hx
      · exact Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_left _ hx))
      · exact Finset.mem_union_right _ (Finset.mem_union_left _ hx)
    · exact Finset.mem_union_right _ (Finset.mem_union_right _ hx))
  have hηf : η' ∉ ((Γ.freshBelow γ').extend βs'
      (LftVarConstraint.openFree (βs'.map some) C₂')).lifetimes ∪
      (τ_fn.sanitizeW δ []).allLifetimes ∪ (τ'_fn.sanitizeW δ []).allLifetimes := fun h => hη' (by
    rcases Finset.mem_union.mp h with h | h
    · rcases Finset.mem_union.mp h with h | h
      · exact Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_left _ h))
      · exact Finset.mem_union_right _ (Finset.mem_union_left _ h)
    · exact Finset.mem_union_right _ (Finset.mem_union_right _ h))
  have hr₀ : Value.replaceDead Γ γ' (τ_fn.sanitizeW δ []) = .fnPtr n₂ C₂ τs₂ τ₂ :=
    (hsame τ_fn).trans h₂
  have hr₁ : Value.replaceDead Γ γ' (τ'_fn.sanitizeW δ []) = .fnPtr n₂' C₂' τs₂' τ₂' :=
    (hsame τ'_fn).trans h₂'
  exact Subtype.fnPtr hcs.sanitizeW hcs'.sanitizeW hwf'.sanitizeW hγ'f rfl hr₀ hr₁ hlen₂ hβf hcl₂' rfl
    hηf rfl hιlen₂ hlive₂ hcl₂ hsat₂ hargs₂ hret₂

/-- The `SharedSubtype-FnPtr` case of `subtypeBlock_sanitizeW`: the premises of the source rule,
    sanitized with the filler `replace_dead(Γ, γ, δ)`, are the premises of the rule for the
    `δ`-sanitized pointers (up to re-choosing `γ` and `β⃗`). -/
theorem SharedSubtype.fnPtr_sanitizeW {D : DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx}
    {τ_fn τ'_fn : Value} {γ η : Lifetime} {n n' : Nat} {C C' : List LftVarConstraint}
    {τs τs' : List Value} {τ τ' : Value} {βs ιs : List Lifetime}
    (hcs : τ_fn.Callable D Δ) (hcs' : τ'_fn.Callable D Δ) (hwf' : τ'_fn.WellFormed D Δ)
    (hγ : γ ∉ Γ.lifetimes ∪ τ_fn.allLifetimes ∪ τ'_fn.allLifetimes)
    (hv₀ : Value.replaceDead Γ γ τ_fn = .fnPtr n C τs τ)
    (hv₁ : Value.replaceDead Γ γ τ'_fn = .fnPtr n' C' τs' τ')
    (hlen : τs.length = τs'.length)
    (hfr : Fresh n' βs ((Γ.freshBelow γ).lifetimes ∪ τ_fn.allLifetimes ∪ τ'_fn.allLifetimes))
    (hcl' : LftVarConstraint.Closed (LftVarConstraint.openBody (βs.map some) C'))
    (hη : η ∉ ((Γ.freshBelow γ).extend βs (LftVarConstraint.openFree (βs.map some) C')).lifetimes ∪
      τ_fn.allLifetimes ∪ τ'_fn.allLifetimes)
    (hιlen : ιs.length = n) (hιlive : ∀ ι ∈ ιs, LftLive (((Γ.freshBelow γ).extend βs (LftVarConstraint.openFree (βs.map some) C')).freshBelow η) ι)
    (hcl : LftVarConstraint.Closed (LftVarConstraint.openBody (ιs.map some) C))
    (hsat : (((Γ.freshBelow γ).extend βs (LftVarConstraint.openFree (βs.map some) C')).freshBelow η).SatisfiesList
      (LftVarConstraint.openFree (ιs.map some) C))
    (ihargs : ∀ k (hk : k < τs.length) (ε : Option Lifetime),
      SharedSubtype D Δ (((Γ.freshBelow γ).extend βs (LftVarConstraint.openFree (βs.map some) C')).freshBelow η)
        (((τs'[k]'(hlen ▸ hk)).openBody (βs.map some)).sanitizeW ε [])
        ((τs[k].openBody (ιs.map some)).sanitizeW ε []))
    (ihret : ∀ ε : Option Lifetime,
      SharedSubtype D Δ (((Γ.freshBelow γ).extend βs (LftVarConstraint.openFree (βs.map some) C')).freshBelow η)
        ((τ.openBody (ιs.map some)).sanitizeW ε []) ((τ'.openBody (βs.map some)).sanitizeW ε []))
    (δ : Option Lifetime) :
    SharedSubtype D Δ Γ (τ_fn.sanitizeW δ []) (τ'_fn.sanitizeW δ []) := by
  have hβn : (βs.map some).length = n' := by simpa using hfr.1
  have hιn : (ιs.map some).length = n := by simpa using hιlen
  -- `η` avoids `Γ' = Γ.freshBelow γ` (the premise context kills nothing)
  have hηΓ : η ∉ (Γ.freshBelow γ).lifetimes := by
    have hv₁r : τ'_fn.mapOptLifetimes (Γ.substDead γ) = .fnPtr n' C' τs' τ' := hv₁
    obtain ⟨C₁, τs₁, τ₁, hτ'⟩ := Value.eq_fnPtr_of_mapOptLifetimes hv₁r
    rw [hτ'] at hv₁r
    simp only [Value.mapOptLifetimes, Value.fnPtr.injEq] at hv₁r
    obtain ⟨-, hC', -, -⟩ := hv₁r
    subst hC'
    exact (fnPrem_δ_fresh hcl' (fun hm => hη (Finset.mem_union_left _
      (Finset.mem_union_left _ hm)))).1
  obtain ⟨x₀, hx₀⟩ := Lifetime.exists_fresh (Γ.lifetimes ∪ insert γ βs.toFinset ∪ {η})
  have hx₀Γ : x₀ ∉ Γ.live := fun h =>
    hx₀ (Finset.mem_union_left _ (Finset.mem_union_left _ (LftCtx.live_sub_lifetimes Γ x₀ h)))
  -- the filler `δ₀` has the image of `δ` under every `substDead`, and avoids `γ` and `β⃗`
  let δ₀ : Option Lifetime := if LftDead Γ δ then some x₀ else δ
  have hδ₀ : ∀ γ₁, Γ.substDead γ₁ δ₀ = Γ.substDead γ₁ δ := by
    intro γ₁
    by_cases hd : LftDead Γ δ
    · simp only [δ₀, if_pos hd, LftCtx.substDead, if_pos (LftDead.mem hx₀Γ)]
    · simp only [δ₀, if_neg hd]
  have hδ₀av : ∀ y ∈ LftVar.freeLifetimes (LftVar.ofOpt δ₀), y ≠ γ ∧ y ∉ βs ∧ y ≠ η := by
    intro y hy
    by_cases hd : LftDead Γ δ
    · simp only [δ₀, if_pos hd, LftVar.freeLifetimes_ofOpt, Option.toList_some,
        List.toFinset_cons, List.toFinset_nil, insert_empty_eq, Finset.mem_singleton] at hy
      subst hy
      refine ⟨fun h => hx₀ (Finset.mem_union_left _ (Finset.mem_union_right _ (h ▸ Finset.mem_insert_self _ _))), fun h =>
        hx₀ (Finset.mem_union_left _ (Finset.mem_union_right _ (Finset.mem_insert_of_mem (List.mem_toFinset.mpr h)))),
        fun h => hx₀ (Finset.mem_union_right _ (Finset.mem_singleton.mpr h))⟩
    · simp only [δ₀, if_neg hd] at hy
      rcases δ with _ | z
      · exact absurd LftDead.empty hd
      · simp only [LftVar.freeLifetimes_ofOpt, Option.toList_some, List.toFinset_cons,
          List.toFinset_nil, insert_empty_eq, Finset.mem_singleton] at hy
        subst hy
        have hz : y ∈ Γ.live := by
          by_contra hn
          exact hd (LftDead.mem hn)
        refine ⟨fun h => hγ (by
          subst h
          simp only [Finset.mem_union]
          exact Or.inl (Or.inl (LftCtx.live_sub_lifetimes Γ _ hz))), fun h => ?_,
          fun h => hηΓ (h ▸ LftCtx.live_sub_lifetimes _ _ (Finset.mem_insert_of_mem hz))⟩
        exact hfr.not_mem h (by
          simp only [Finset.mem_union]
          exact Or.inl (Or.inl (LftCtx.live_sub_lifetimes (Γ.freshBelow γ) y
            (Finset.mem_insert_of_mem hz))))
  have hv₀' : τ_fn.mapOptLifetimes (Γ.substDead γ) = .fnPtr n C τs τ := hv₀
  have hv₁' : τ'_fn.mapOptLifetimes (Γ.substDead γ) = .fnPtr n' C' τs' τ' := hv₁
  have hf₀ : (τ_fn.sanitizeW δ₀ []).mapOptLifetimes (Γ.substDead γ) = .fnPtr n
      (LftVarConstraint.sanitizeW (Γ.substDead γ δ) [n] C) (τs.map (Value.sanitizeW (Γ.substDead γ δ) [n]))
      (τ.sanitizeW (Γ.substDead γ δ) [n]) := by
    rw [Value.mapOpt_sanitizeW, hδ₀, hv₀']
    simp only [Value.sanitizeW]
  have hf₁ : (τ'_fn.sanitizeW δ₀ []).mapOptLifetimes (Γ.substDead γ) = .fnPtr n'
      (LftVarConstraint.sanitizeW (Γ.substDead γ δ) [n'] C')
      (τs'.map (Value.sanitizeW (Γ.substDead γ δ) [n'])) (τ'.sanitizeW (Γ.substDead γ δ) [n']) := by
    rw [Value.mapOpt_sanitizeW, hδ₀, hv₁']
    simp only [Value.sanitizeW]
  have hprem : FnPremAt (SharedR D Δ) (Γ.freshBelow γ) n βs η
      (LftVarConstraint.sanitizeW (Γ.substDead γ δ) [n] C)
      (τs.map (Value.sanitizeW (Γ.substDead γ δ) [n])) (τ.sanitizeW (Γ.substDead γ δ) [n])
      (LftVarConstraint.sanitizeW (Γ.substDead γ δ) [n'] C')
      (τs'.map (Value.sanitizeW (Γ.substDead γ δ) [n'])) (τ'.sanitizeW (Γ.substDead γ δ) [n']) := by
    refine ⟨by simpa using hlen, ?_, ιs, hιlen, ?_, ?_, ?_, fun k hk => ?_, ?_⟩
    · rw [LftVarConstraint.openBody_sanitizeW_of_closed hβn hcl']; exact hcl'
    · rw [LftVarConstraint.openFree_sanitizeW_of_closed hβn hcl']; exact hιlive
    · rw [LftVarConstraint.openBody_sanitizeW_of_closed hιn hcl]; exact hcl
    · rw [LftVarConstraint.openFree_sanitizeW_of_closed hβn hcl',
        LftVarConstraint.openFree_sanitizeW_of_closed hιn hcl]
      exact hsat
    · have hk' : k < τs.length := by simpa using hk
      simp only [SharedR, List.getElem_map]
      rw [LftVarConstraint.openFree_sanitizeW_of_closed hβn hcl',
        ← Value.sanitizeW_openBody hβn, ← Value.sanitizeW_openBody hιn]
      exact ihargs k hk' (Γ.substDead γ δ)
    · simp only [SharedR]
      rw [LftVarConstraint.openFree_sanitizeW_of_closed hβn hcl',
        ← Value.sanitizeW_openBody hβn, ← Value.sanitizeW_openBody hιn]
      exact ihret (Γ.substDead γ δ)
  have havoid : ∀ (v : Value) {y : Lifetime}, y ∈ (v.sanitizeW δ₀ []).allLifetimes →
      y ∈ v.allLifetimes ∨ (y ≠ γ ∧ y ∉ βs ∧ y ≠ η) := by
    intro v y hy
    rcases Finset.mem_union.mp (Value.allLifetimes_sanitizeW_subset v [] hy) with h | h
    · exact Or.inl h
    · exact Or.inr (hδ₀av y h)
  have hγ₀ : γ ∉ Γ.lifetimes ∪ (τ_fn.sanitizeW δ₀ []).allLifetimes ∪
      (τ'_fn.sanitizeW δ₀ []).allLifetimes := by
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
  have hβ₀ : Fresh n' βs ((Γ.freshBelow γ).lifetimes ∪ (τ_fn.sanitizeW δ₀ []).allLifetimes ∪
      (τ'_fn.sanitizeW δ₀ []).allLifetimes) := by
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
      (LftVarConstraint.sanitizeW (Γ.substDead γ δ) [n'] C'))).lifetimes ∪
      (τ_fn.sanitizeW δ₀ []).allLifetimes ∪ (τ'_fn.sanitizeW δ₀ []).allLifetimes := by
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
  have hrel := FnRel.of_at (SharedR.ops D Δ) hγ₀ hf₀ hf₁ hβ₀ hη₀ hprem
  obtain ⟨γ', hγ'⟩ := Lifetime.exists_fresh (Γ.lifetimes ∪ (τ_fn.sanitizeW δ₀ []).allLifetimes ∪
    (τ'_fn.sanitizeW δ₀ []).allLifetimes ∪
    ((τ_fn.sanitizeW δ []).allLifetimes ∪ (τ'_fn.sanitizeW δ []).allLifetimes))
  obtain ⟨n₂, n₂', C₂, C₂', τs₂, τs₂', τ₂, τ₂', h₂, h₂', hall⟩ :=
    hrel γ' (fun h => hγ' (Finset.mem_union_left _ h))
  have hsame : ∀ v : Value, (v.sanitizeW δ []).mapOptLifetimes (Γ.substDead γ') =
      (v.sanitizeW δ₀ []).mapOptLifetimes (Γ.substDead γ') := fun v => by
    rw [Value.mapOpt_sanitizeW, Value.mapOpt_sanitizeW, hδ₀]
  obtain ⟨βs', hβs'⟩ := Fresh.exists ((Γ.freshBelow γ').lifetimes ∪
    (τ_fn.sanitizeW δ₀ []).allLifetimes ∪ (τ'_fn.sanitizeW δ₀ []).allLifetimes ∪
    ((τ_fn.sanitizeW δ []).allLifetimes ∪ (τ'_fn.sanitizeW δ []).allLifetimes)) n₂'
  obtain ⟨η', hη'⟩ := Lifetime.exists_fresh (((Γ.freshBelow γ').extend βs'
    (LftVarConstraint.openFree (βs'.map some) C₂')).lifetimes ∪
    (τ_fn.sanitizeW δ₀ []).allLifetimes ∪ (τ'_fn.sanitizeW δ₀ []).allLifetimes ∪
    ((τ_fn.sanitizeW δ []).allLifetimes ∪ (τ'_fn.sanitizeW δ []).allLifetimes))
  obtain ⟨hlen₂, hcl₂', ιs₂, hιlen₂, hlive₂, hcl₂, hsat₂, hargs₂, hret₂⟩ :=
    hall βs' (hβs'.mono (fun x hx => Finset.mem_union_left _ hx)) η'
      (fun h => hη' (Finset.mem_union_left _ h))
  have hγ'f : γ' ∉ Γ.lifetimes ∪ (τ_fn.sanitizeW δ []).allLifetimes ∪
      (τ'_fn.sanitizeW δ []).allLifetimes := fun h => hγ' (by
    rcases Finset.mem_union.mp h with h | h
    · rcases Finset.mem_union.mp h with h | h
      · exact Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_left _ h))
      · exact Finset.mem_union_right _ (Finset.mem_union_left _ h)
    · exact Finset.mem_union_right _ (Finset.mem_union_right _ h))
  have hβf : Fresh n₂' βs' ((Γ.freshBelow γ').lifetimes ∪ (τ_fn.sanitizeW δ []).allLifetimes ∪
      (τ'_fn.sanitizeW δ []).allLifetimes) := hβs'.mono (fun x hx => by
    rcases Finset.mem_union.mp hx with hx | hx
    · rcases Finset.mem_union.mp hx with hx | hx
      · exact Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_left _ hx))
      · exact Finset.mem_union_right _ (Finset.mem_union_left _ hx)
    · exact Finset.mem_union_right _ (Finset.mem_union_right _ hx))
  have hηf : η' ∉ ((Γ.freshBelow γ').extend βs'
      (LftVarConstraint.openFree (βs'.map some) C₂')).lifetimes ∪
      (τ_fn.sanitizeW δ []).allLifetimes ∪ (τ'_fn.sanitizeW δ []).allLifetimes := fun h => hη' (by
    rcases Finset.mem_union.mp h with h | h
    · rcases Finset.mem_union.mp h with h | h
      · exact Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_left _ h))
      · exact Finset.mem_union_right _ (Finset.mem_union_left _ h)
    · exact Finset.mem_union_right _ (Finset.mem_union_right _ h))
  have hr₀ : Value.replaceDead Γ γ' (τ_fn.sanitizeW δ []) = .fnPtr n₂ C₂ τs₂ τ₂ :=
    (hsame τ_fn).trans h₂
  have hr₁ : Value.replaceDead Γ γ' (τ'_fn.sanitizeW δ []) = .fnPtr n₂' C₂' τs₂' τ₂' :=
    (hsame τ'_fn).trans h₂'
  exact SharedSubtype.fnPtr hcs.sanitizeW hcs'.sanitizeW hwf'.sanitizeW hγ'f rfl hr₀ hr₁ hlen₂ hβf hcl₂' rfl
    hηf rfl hιlen₂ hlive₂ hcl₂ hsat₂ hargs₂ hret₂

/-- Compatibility survives sanitizing both sides. -/
theorem Compat.sanitizeW {D : DeclCtx} (hD : D.WellFormed) {τ τ' : Value}
    (h : Compat D τ τ') :
    Compat D (τ.sanitizeW δ []) (τ'.sanitizeW δ []) :=
  Compat.sanitizeW_nil hD h

/-- **Sanitizing preserves subtyping** between well-formed values.

    Every dangling bound lifetime becomes `∅`; the opened contexts of
    function-pointer rules only kill more lifetimes, and lifetime comparisons
    on a dangling bound lifetime only ever relate it to itself or to dead
    lifetimes. -/
theorem subtypeBlock_sanitizeW {D : DeclCtx} {Δ : TyVarCtx} (hD : D.WellFormed) :
    (∀ {Γ : LftCtx} {v₀ v₁ : Value} (h : SharedSubtype D Δ Γ v₀ v₁),
      (fun Γ v₀ v₁ _ =>
        ∀ {δ : Option Lifetime}, SharedSubtype D Δ Γ (v₀.sanitizeW δ []) (v₁.sanitizeW δ [])) Γ v₀ v₁ h) ∧
    (∀ {Γ : LftCtx} {Α : LftSet} {v₀ v₁ : Value} (h : Subtype D Δ Γ Α v₀ v₁),
      (fun Γ Α v₀ v₁ _ =>
        ∀ {δ : Option Lifetime}, Subtype D Δ Γ Α (v₀.sanitizeW δ []) (v₁.sanitizeW δ []))
        Γ Α v₀ v₁ h) ∧
    (∀ {Γ : LftCtx} {Α : LftSet} {inside : Bool} {v : Value}
      (h : Forgettable D Δ Γ Α inside v),
      (fun Γ Α inside v _ =>
        ∀ {δ : Option Lifetime}, Forgettable D Δ Γ Α inside (v.sanitizeW δ []))
        Γ Α inside v h) := by
  refine ⟨@SharedSubtype.rec D Δ
      (fun Γ v₀ v₁ _ =>
        ∀ {δ : Option Lifetime}, SharedSubtype D Δ Γ (v₀.sanitizeW δ []) (v₁.sanitizeW δ []))
      (fun Γ p τ τ' _ =>
        ∀ {δ : Option Lifetime}, SharedSubtypeV D Δ Γ p (τ.sanitizeW δ []) (τ'.sanitizeW δ []))
      (fun Γ Α v₀ v₁ _ =>
        ∀ {δ : Option Lifetime}, Subtype D Δ Γ Α (v₀.sanitizeW δ []) (v₁.sanitizeW δ []))
      (fun Γ p τ τ' _ =>
        ∀ {δ : Option Lifetime}, SubtypeV D Δ Γ p (τ.sanitizeW δ []) (τ'.sanitizeW δ []))
      (fun Γ Α inside v _ =>
        ∀ {δ : Option Lifetime}, Forgettable D Δ Γ Α inside (v.sanitizeW δ []))
      ?sRefl ?sTransRule ?sLiteralValue ?sMutBorrow ?sShrBorrow ?sMutLoan ?sShrLoan
      ?sResBorrow ?sResBorrowActivate ?sResBorrowRight ?sResLoan ?sResLoanActivate
      ?sResLoanDeadRight ?sBox ?sTuple ?sBot ?sMutLoanDeadLeft ?sShrLoanLeft
      ?sMutLoanRight ?sShrLoanRight ?sAdt ?sCons ?sConsAdt ?sAdtStruct ?sFnPtr
      ?sSymbolicElim ?sSymbolicSubtype ?sIfThenElse ?sCovariant ?sContravariant
      ?sInvariant ?refl ?transRule ?literalValue ?mutBorrow ?shrBorrow ?mutLoan
      ?shrLoan ?resBorrow ?resBorrowActivate ?resBorrowRight ?resLoan ?resLoanActivate
      ?resLoanDeadRight ?shrLoanSubsumed ?box ?tuple ?bot ?mutLoanDeadLeft
      ?shrLoanDeadLeft ?mutLoanRight ?mutLoanSame ?shrLoanRight ?adt ?cons ?consAdt
      ?adtStruct ?fnPtr ?symbolicElim ?symbolicSubtype ?ifThenElse ?covariant
      ?contravariant ?invariant ?fVar ?fBox ?fTuple ?fLit ?fMutBorrow ?fShrBorrow
      ?fMutLoan ?fShrLoan ?fResBorrow ?fResLoan ?fAdt ?fCons ?fStruct ?fBot ?fFnPtr
      ?fSymbolic ?fIfThenElse,
    @Subtype.rec D Δ
      (fun Γ v₀ v₁ _ =>
        ∀ {δ : Option Lifetime}, SharedSubtype D Δ Γ (v₀.sanitizeW δ []) (v₁.sanitizeW δ []))
      (fun Γ p τ τ' _ =>
        ∀ {δ : Option Lifetime}, SharedSubtypeV D Δ Γ p (τ.sanitizeW δ []) (τ'.sanitizeW δ []))
      (fun Γ Α v₀ v₁ _ =>
        ∀ {δ : Option Lifetime}, Subtype D Δ Γ Α (v₀.sanitizeW δ []) (v₁.sanitizeW δ []))
      (fun Γ p τ τ' _ =>
        ∀ {δ : Option Lifetime}, SubtypeV D Δ Γ p (τ.sanitizeW δ []) (τ'.sanitizeW δ []))
      (fun Γ Α inside v _ =>
        ∀ {δ : Option Lifetime}, Forgettable D Δ Γ Α inside (v.sanitizeW δ []))
      ?sRefl ?sTransRule ?sLiteralValue ?sMutBorrow ?sShrBorrow ?sMutLoan ?sShrLoan
      ?sResBorrow ?sResBorrowActivate ?sResBorrowRight ?sResLoan ?sResLoanActivate
      ?sResLoanDeadRight ?sBox ?sTuple ?sBot ?sMutLoanDeadLeft ?sShrLoanLeft
      ?sMutLoanRight ?sShrLoanRight ?sAdt ?sCons ?sConsAdt ?sAdtStruct ?sFnPtr
      ?sSymbolicElim ?sSymbolicSubtype ?sIfThenElse ?sCovariant ?sContravariant
      ?sInvariant ?refl ?transRule ?literalValue ?mutBorrow ?shrBorrow ?mutLoan
      ?shrLoan ?resBorrow ?resBorrowActivate ?resBorrowRight ?resLoan ?resLoanActivate
      ?resLoanDeadRight ?shrLoanSubsumed ?box ?tuple ?bot ?mutLoanDeadLeft
      ?shrLoanDeadLeft ?mutLoanRight ?mutLoanSame ?shrLoanRight ?adt ?cons ?consAdt
      ?adtStruct ?fnPtr ?symbolicElim ?symbolicSubtype ?ifThenElse ?covariant
      ?contravariant ?invariant ?fVar ?fBox ?fTuple ?fLit ?fMutBorrow ?fShrBorrow
      ?fMutLoan ?fShrLoan ?fResBorrow ?fResLoan ?fAdt ?fCons ?fStruct ?fBot ?fFnPtr
      ?fSymbolic ?fIfThenElse,
    @Forgettable.rec D Δ
      (fun Γ v₀ v₁ _ =>
        ∀ {δ : Option Lifetime}, SharedSubtype D Δ Γ (v₀.sanitizeW δ []) (v₁.sanitizeW δ []))
      (fun Γ p τ τ' _ =>
        ∀ {δ : Option Lifetime}, SharedSubtypeV D Δ Γ p (τ.sanitizeW δ []) (τ'.sanitizeW δ []))
      (fun Γ Α v₀ v₁ _ =>
        ∀ {δ : Option Lifetime}, Subtype D Δ Γ Α (v₀.sanitizeW δ []) (v₁.sanitizeW δ []))
      (fun Γ p τ τ' _ =>
        ∀ {δ : Option Lifetime}, SubtypeV D Δ Γ p (τ.sanitizeW δ []) (τ'.sanitizeW δ []))
      (fun Γ Α inside v _ =>
        ∀ {δ : Option Lifetime}, Forgettable D Δ Γ Α inside (v.sanitizeW δ []))
      ?sRefl ?sTransRule ?sLiteralValue ?sMutBorrow ?sShrBorrow ?sMutLoan ?sShrLoan
      ?sResBorrow ?sResBorrowActivate ?sResBorrowRight ?sResLoan ?sResLoanActivate
      ?sResLoanDeadRight ?sBox ?sTuple ?sBot ?sMutLoanDeadLeft ?sShrLoanLeft
      ?sMutLoanRight ?sShrLoanRight ?sAdt ?sCons ?sConsAdt ?sAdtStruct ?sFnPtr
      ?sSymbolicElim ?sSymbolicSubtype ?sIfThenElse ?sCovariant ?sContravariant
      ?sInvariant ?refl ?transRule ?literalValue ?mutBorrow ?shrBorrow ?mutLoan
      ?shrLoan ?resBorrow ?resBorrowActivate ?resBorrowRight ?resLoan ?resLoanActivate
      ?resLoanDeadRight ?shrLoanSubsumed ?box ?tuple ?bot ?mutLoanDeadLeft
      ?shrLoanDeadLeft ?mutLoanRight ?mutLoanSame ?shrLoanRight ?adt ?cons ?consAdt
      ?adtStruct ?fnPtr ?symbolicElim ?symbolicSubtype ?ifThenElse ?covariant
      ?contravariant ?invariant ?fVar ?fBox ?fTuple ?fLit ?fMutBorrow ?fShrBorrow
      ?fMutLoan ?fShrLoan ?fResBorrow ?fResLoan ?fAdt ?fCons ?fStruct ?fBot ?fFnPtr
      ?fSymbolic ?fIfThenElse⟩
  case literalValue =>
      intros; rename_i he₀ he₁ δ
      subst he₀; subst he₁
      simp only [Value.sanitizeW, Literal.Val.toType]
      exact .literalValue rfl rfl
  case symbolicElim =>
      intros; subst_vars
      simp only [Value.sanitizeW]
      exact .symbolicElim rfl rfl
  case symbolicSubtype =>
      intros; rename_i he₀ he₁ hs ih δ
      subst he₀; subst he₁
      simp only [Value.sanitizeW]
      exact .symbolicSubtype rfl rfl
        (by simpa only [Value.sanitizeW, LftVar.sanitizeW_bind_free, LftVar.map_sanitizeW_ofOpt] using
          ih (δ := δ))
  case ifThenElse =>
      intros; rename_i he₀ he₁ hs₀ hs₁ ih₀ ih₁ δ
      subst he₀; subst he₁
      simp only [Value.sanitizeW]
      exact .ifThenElse rfl rfl (ih₀) (ih₁)
  case fSymbolic =>
      intros; subst_vars
      simp only [Value.sanitizeW]
      exact .symbolic rfl
  case fIfThenElse =>
      intros; rename_i he hs₀ hs₁ ih₀ ih₁ δ
      subst he
      simp only [Value.sanitizeW]
      exact .ifThenElse rfl (ih₀) (ih₁)
  case resLoan =>
      intros; rename_i he₀ he₁ hα hβ _ hwp _ _ ihp ihc ihf δ
      subst he₀; subst he₁
      simp only [Value.sanitizeW, LftVar.sanitizeW_bind_free]
      have hp := ihp (δ := δ)
      exact .resLoan rfl rfl hα hβ hp hwp.sanitizeW
        ((ihc)) (ihf)
  case resBorrow =>
      intros; rename_i he₀ he₁ hα hβ _ _ hwf ihp ihf δ
      subst he₀; subst he₁
      simp only [Value.sanitizeW, LftVar.sanitizeW_bind_free]
      have hf := ihf (δ := δ)
      exact .resBorrow rfl rfl hα hβ
        ((ihp)) hf hwf.sanitizeW
  case resLoanActivate =>
      intros; rename_i he₀ he₁ hd hcf _ ih δ
      subst he₀; subst he₁
      simp only [Value.sanitizeW, LftVar.sanitizeW_bind_free]
      apply Subtype.resLoanActivate rfl rfl hd (Compat.sanitizeW hD hcf)
      simpa only [Value.sanitizeW, LftVar.sanitizeW_bind_free, LftVar.map_sanitizeW_ofOpt] using
        ih
  case resBorrowActivate =>
      intros; rename_i he₀ he₁ hd δ
      subst he₀; subst he₁
      simp only [Value.sanitizeW, LftVar.sanitizeW_bind_free]
      exact .resBorrowActivate rfl rfl hd
  case resLoanDeadRight =>
      intros; rename_i he₀ he₁ hd hpc hcf hwp hwc δ
      subst he₀; subst he₁
      simp only [Value.sanitizeW, LftVar.sanitizeW_bind_free]
      exact .resLoanDeadRight rfl rfl hd
        (Compat.sanitizeW hD hpc) (Compat.sanitizeW hD hcf) hwp.sanitizeW hwc.sanitizeW
  case resBorrowRight =>
      intros; rename_i he₀ he₁ δ
      subst he₀; subst he₁
      simp only [Value.sanitizeW, LftVar.sanitizeW_bind_free]
      exact .resBorrowRight rfl rfl
  case fResLoan =>
      intros; rename_i hv _ _ ihc ihf δ
      subst hv
      simp only [Value.sanitizeW, LftVar.sanitizeW_bind_free]
      apply Forgettable.resLoan rfl
      · simpa only [Value.sanitizeW, LftVar.sanitizeW_bind_free, LftVar.map_sanitizeW_ofOpt] using
          ihc
      · simpa only [Value.sanitizeW, LftVar.sanitizeW_bind_free, LftVar.map_sanitizeW_ofOpt] using
          ihf
  case fResBorrow =>
      intros; rename_i hv _ ih δ
      subst hv
      simp only [Value.sanitizeW, LftVar.sanitizeW_bind_free]
      apply Forgettable.resBorrow rfl
      simpa only [Value.sanitizeW, LftVar.sanitizeW_bind_free, LftVar.map_sanitizeW_ofOpt] using
        ih
  case refl =>
      intros; rename_i he₀ δ
      exact .refl (by rw [he₀])
  case transRule =>
      intros; rename_i hs₀ _ ih₀ ih₁ δ
      exact .transRule (ih₀) (ih₁)
  case mutBorrow =>
      intros; rename_i hv₀ hv₁ hge _ hwp _ ihp ihc δ
      subst hv₀; subst hv₁
      simp only [Value.sanitizeW, LftVar.sanitizeW_bind_free]
      have hsp := ihp (δ := δ)
      exact .mutBorrow rfl rfl hge hsp hwp.sanitizeW
        ((ihc))
  case shrBorrow =>
      intros; rename_i hv₀ hv₁ hge _ ihs δ
      subst hv₀; subst hv₁
      simp only [Value.sanitizeW, LftVar.sanitizeW_bind_free]
      exact .shrBorrow rfl rfl hge (ihs)
  case mutLoan =>
      intros; rename_i hv₀ hv₁ hle _ ih δ
      subst hv₀; subst hv₁
      simp only [Value.sanitizeW, LftVar.sanitizeW_bind_free]
      exact .mutLoan rfl rfl hle (ih)
  case shrLoan =>
      intros; rename_i hv₀ hv₁ hle _ ih δ
      subst hv₀; subst hv₁
      simp only [Value.sanitizeW, LftVar.sanitizeW_bind_free]
      have hin := ih (δ := δ)
      exact .shrLoan rfl rfl hle hin
  case shrLoanSubsumed =>
      intros; rename_i hv₀ hv₁ hmem hle _ ih δ
      subst hv₀; subst hv₁
      simp only [Value.sanitizeW, LftVar.sanitizeW_bind_free]
      exact .shrLoanSubsumed rfl rfl hmem
        hle (ih)
  case box =>
      intros; rename_i hv₀ hv₁ _ ih δ
      subst hv₀; subst hv₁
      simp only [Value.sanitizeW]
      exact .box rfl rfl (ih)
  case tuple =>
      intros; rename_i hv₀ hv₁ hlen _ ih δ
      subst hv₀; subst hv₁
      simp only [Value.sanitizeW]
      refine .tuple rfl rfl (by simpa using hlen) (fun i hi => ?_)
      simp only [List.length_map] at hi
      simp only [List.getElem_map]
      exact ih i hi
  case bot =>
      intros; rename_i hv₀ hv₁ _ hcp hwb ihf δ
      subst hv₀; subst hv₁
      simp only [Value.sanitizeW]
      exact .bot rfl rfl (ihf) (Compat.sanitizeW hD hcp) hwb.sanitizeW
  case mutLoanDeadLeft =>
      intros; rename_i hv₀ hv₁ hdead _ ih δ
      subst hv₀; subst hv₁
      simp only [Value.sanitizeW, LftVar.sanitizeW_bind_free]
      exact .mutLoanDeadLeft rfl rfl hdead (ih)
  case shrLoanDeadLeft =>
      intros; rename_i hv₀ hv₁ hdead _ ih δ
      subst hv₀; subst hv₁
      simp only [Value.sanitizeW, LftVar.sanitizeW_bind_free]
      exact .shrLoanDeadLeft rfl rfl hdead (ih)
  case mutLoanRight =>
      intros; rename_i hv₀ hv₁ _ _ ihsub ihf δ
      subst hv₀; subst hv₁
      simp only [Value.sanitizeW, LftVar.sanitizeW_bind_free]
      refine .mutLoanRight rfl rfl ?_ (ihf)
      exact ihsub
  case mutLoanSame =>
      intros; rename_i hv₀ hv₁ _ ih δ
      subst hv₀; subst hv₁
      simp only [Value.sanitizeW, LftVar.sanitizeW_bind_free]
      exact .mutLoanSame rfl rfl (ih)
  case shrLoanRight =>
      intros; rename_i hv₀ hv₁ _ ih δ
      subst hv₀; subst hv₁
      simp only [Value.sanitizeW, LftVar.sanitizeW_bind_free]
      have hin := ih (δ := δ)
      exact .shrLoanRight rfl rfl hin
  case adt =>
      intros; rename_i hv₀ hv₁ hd hlenα hcomp hlenτ _ hcontra hcall ih δ
      subst hv₀; subst hv₁
      simp only [Value.sanitizeW, LftVar.map_sanitizeW_ofOpt]
      refine .adt rfl rfl hd (by simpa using hlenα) (fun i hi => ?_)
        (by simpa using hlenτ) (fun j hj => ?_)
        (fun j hj => by
          simpa only [List.getElem_map] using (hcontra j (by simpa using hj)).sanitizeW)
        (fun j hj hcj => ?_)
      · exact hcomp i hi
      · simp only [List.length_map] at hj
        simp only [List.getElem_map]
        exact ih j hj
      · simp only [List.length_map] at hj
        simp only [List.getElem_map]
        exact ⟨(hcall j hj hcj).1.sanitizeW, (hcall j hj hcj).2.sanitizeW⟩
  case cons =>
      intros; rename_i hv₀ hv₁ hlenτ hcompat hwf hlenυ _ ih δ
      subst hv₀; subst hv₁
      simp only [Value.sanitizeW]
      refine .cons rfl rfl (by simpa using hlenτ) ?_ (fun j hj => by
          simpa only [List.getElem_map] using (hwf j (by simpa using hj)).sanitizeW)
        (by simpa using hlenυ) (fun k hk => ?_)
      · intro j hj
        simp only [List.length_map] at hj
        simp only [List.getElem_map]
        exact Compat.sanitizeW hD (hcompat j hj)
      · simp only [List.length_map] at hk
        simp only [List.getElem_map]
        exact ih k hk
  case consAdt =>
      intros; rename_i τf hv₀ hv₁ hd hlenα hlenτ hcompat hcs hwf' hn hτf hlenυ _ ih δ
      subst hv₀; subst hv₁
      simp only [Value.sanitizeW, LftVar.map_sanitizeW_ofOpt]
      refine .consAdt rfl rfl hd (by simpa using hlenα) (by simpa using hlenτ)
        ?_ (fun j hj hcj => by
          simp only [List.length_map] at hj
          simp only [List.getElem_map]
          exact (hcs j hj hcj).sanitizeW)
        (fun j hj => by
          simp only [List.length_map] at hj
          simp only [List.getElem_map]
          rw [Value.sanitizeW_of_LC _ _ ((hwf' j hj).closed _)]
          exact hwf' j hj) hn rfl ?_ ?_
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
      intros; rename_i τf hv₀ hv₁ hd hlenα hone hlenτ hcompat hcall hwfs hwfs' hτf hlenυ _ ih δ
      subst hv₀; subst hv₁
      simp only [Value.sanitizeW, LftVar.map_sanitizeW_ofOpt]
      refine .adtStruct rfl rfl hd (by simpa using hlenα) hone
        (by simpa using hlenτ) ?_
        (fun j hj hcj => by
          simpa only [List.getElem_map] using (hcall j (by simpa using hj) hcj).sanitizeW)
        (fun j hj => by
          simpa only [List.getElem_map] using (hwfs j (by simpa using hj)).sanitizeW)
        (fun j hj => by
          simpa only [List.getElem_map] using (hwfs' j (by simpa using hj)).sanitizeW) rfl ?_ ?_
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
  case fVar =>
      intros; rename_i hv htv δ
      subst hv
      simp only [Value.sanitizeW]
      exact .var rfl htv
  case fBox =>
      intros; rename_i hv _ ih δ
      subst hv
      simp only [Value.sanitizeW]
      exact .box rfl (ih)
  case fTuple =>
      intros; rename_i hv _ ih δ
      subst hv
      simp only [Value.sanitizeW]
      refine .tuple rfl (fun i hi => ?_)
      simp only [List.length_map] at hi
      simp only [List.getElem_map]
      exact ih i hi
  case fLit =>
      intros; rename_i hv δ
      subst hv
      simp only [Value.sanitizeW]
      exact .lit rfl
  case fMutBorrow =>
      intros; rename_i hv _ _ ihsub ihf δ
      subst hv
      simp only [Value.sanitizeW, LftVar.sanitizeW_bind_free]
      have hsub := ihsub (δ := δ)
      have hfc := ihf (δ := δ)
      refine .mutBorrow rfl ?_ hfc
      exact hsub
  case fShrBorrow =>
      intros; rename_i hv δ
      subst hv
      simp only [Value.sanitizeW, LftVar.sanitizeW_bind_free]
      exact .shrBorrow rfl
  case fMutLoan =>
      intros; rename_i hv _ hcond ih δ
      subst hv
      simp only [Value.sanitizeW, LftVar.sanitizeW_bind_free]
      exact .mutLoan rfl (ih) hcond
  case fShrLoan =>
      intros; rename_i hv _ hcond ih δ
      subst hv
      simp only [Value.sanitizeW, LftVar.sanitizeW_bind_free]
      exact .shrLoan rfl (ih) hcond
  case fAdt =>
      intros; rename_i hv hd hlenα hlenτ hlftE _ ih δ
      subst hv
      simp only [Value.sanitizeW, LftVar.map_sanitizeW_ofOpt]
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
      simp only [Value.sanitizeW]
      refine .cons rfl hd (by simpa only [List.length_map] using hlenτ) hn
        (by simpa only [List.length_map] using hlenυ) (fun k hk => ?_)
      simp only [List.length_map] at hk
      simp only [List.getElem_map]
      exact ih k hk
  case fStruct =>
      intros; rename_i τf hv hd hlenα hlenτ hone hτf _ ih δ
      subst hv; subst hτf
      simp only [Value.sanitizeW, LftVar.map_sanitizeW_ofOpt]
      refine .struct rfl hd (by simpa only [List.length_map] using hlenα)
        (by simpa only [List.length_map] using hlenτ) hone
        (TypeDecl.sanitizeW_fieldTypes hD hd _ _ _).symm
        (fun k hk => ?_)
      simp only [List.length_map] at hk
      simp only [List.getElem_map]
      exact ih k hk
  case fBot =>
      intros; rename_i hv δ
      subst hv
      simp only [Value.sanitizeW]
      exact .bot rfl
  case fnPtr =>
      intros
      rename_i hcs hcs' hwf' hγ hΓ' hv₀ hv₁ hlen hfr hcl' hΓ'' hη hΓ₃ hιlen hιlive hcl hsat _ _ ihargs
        ihret δ
      subst hΓ' hΓ'' hΓ₃
      exact Subtype.fnPtr_sanitizeW hcs hcs' hwf' hγ hv₀ hv₁ hlen hfr hcl' hη hιlen hιlive hcl hsat
        (fun k hk ε => ihargs k hk (δ := ε)) (fun ε => ihret (δ := ε)) δ
  case fFnPtr =>
      intros; rename_i hv δ
      subst hv
      simp only [Value.sanitizeW]
      exact .fnPtr rfl
  case sLiteralValue =>
      intros; rename_i he₀ he₁ δ
      subst he₀; subst he₁
      simp only [Value.sanitizeW, Literal.Val.toType]
      exact .literalValue rfl rfl
  case sSymbolicElim =>
      intros; subst_vars
      simp only [Value.sanitizeW]
      exact .symbolicElim rfl rfl
  case sSymbolicSubtype =>
      intros; rename_i he₀ he₁ hs ih δ
      subst he₀; subst he₁
      simp only [Value.sanitizeW]
      exact .symbolicSubtype rfl rfl
        (by simpa only [Value.sanitizeW, LftVar.sanitizeW_bind_free, LftVar.map_sanitizeW_ofOpt] using
          ih (δ := δ))
  case sIfThenElse =>
      intros; rename_i he₀ he₁ hs₀ hs₁ ih₀ ih₁ δ
      subst he₀; subst he₁
      simp only [Value.sanitizeW]
      exact .ifThenElse rfl rfl (ih₀) (ih₁)
  case sResLoan =>
      intros; rename_i he₀ he₁ hα hβ hp hwp _ _ ihc ihf δ
      subst he₀; subst he₁
      simp only [Value.sanitizeW, LftVar.sanitizeW_bind_free]
      exact .resLoan rfl rfl hα hβ (Compat.sanitizeW hD hp) hwp.sanitizeW
        (ihc) (ihf)
  case sResBorrow =>
      intros; rename_i he₀ he₁ hα hβ _ _ hwf ihp ihf δ
      subst he₀; subst he₁
      simp only [Value.sanitizeW, LftVar.sanitizeW_bind_free]
      exact .resBorrow rfl rfl hα hβ (ihp) (ihf) hwf.sanitizeW
  case sResLoanActivate =>
      intros; rename_i he₀ he₁ hd hpc hcf δ
      subst he₀; subst he₁
      simp only [Value.sanitizeW, LftVar.sanitizeW_bind_free]
      exact .resLoanActivate rfl rfl hd
        (Compat.sanitizeW hD hpc) (Compat.sanitizeW hD hcf)
  case sResBorrowActivate =>
      intros; rename_i he₀ he₁ hd δ
      subst he₀; subst he₁
      simp only [Value.sanitizeW, LftVar.sanitizeW_bind_free]
      exact .resBorrowActivate rfl rfl hd
  case sResLoanDeadRight =>
      intros; rename_i he₀ he₁ hd hpc hcf hwp hwc δ
      subst he₀; subst he₁
      simp only [Value.sanitizeW, LftVar.sanitizeW_bind_free]
      exact .resLoanDeadRight rfl rfl hd
        (Compat.sanitizeW hD hpc) (Compat.sanitizeW hD hcf) hwp.sanitizeW hwc.sanitizeW
  case sResBorrowRight =>
      intros; rename_i he₀ he₁ δ
      subst he₀; subst he₁
      simp only [Value.sanitizeW, LftVar.sanitizeW_bind_free]
      exact .resBorrowRight rfl rfl
  case sRefl =>
      intros; rename_i heq δ
      exact .refl (by rw [heq])
  case sTransRule =>
      intros; rename_i hs₀ _ ih₀ ih₁ δ
      exact .transRule (ih₀) (ih₁)
  case sMutBorrow =>
      intros; rename_i hv₀ hv₁ hge _ hwp _ ihp ih δ
      subst hv₀; subst hv₁
      simp only [Value.sanitizeW, LftVar.sanitizeW_bind_free]
      exact .mutBorrow rfl rfl hge (ihp) hwp.sanitizeW (ih)
  case sShrBorrow =>
      intros; rename_i hv₀ hv₁ hge _ ih δ
      subst hv₀; subst hv₁
      simp only [Value.sanitizeW, LftVar.sanitizeW_bind_free]
      exact .shrBorrow rfl rfl hge (ih)
  case sMutLoan =>
      intros; rename_i hv₀ hv₁ hle _ ih δ
      subst hv₀; subst hv₁
      simp only [Value.sanitizeW, LftVar.sanitizeW_bind_free]
      exact .mutLoan rfl rfl hle (ih)
  case sShrLoan =>
      intros; rename_i hv₀ hv₁ _ ih δ
      subst hv₀; subst hv₁
      simp only [Value.sanitizeW, LftVar.sanitizeW_bind_free]
      exact .shrLoan rfl rfl (ih)
  case sBox =>
      intros; rename_i hv₀ hv₁ _ ih δ
      subst hv₀; subst hv₁
      simp only [Value.sanitizeW]
      exact .box rfl rfl (ih)
  case sTuple =>
      intros; rename_i hv₀ hv₁ hlen _ ih δ
      subst hv₀; subst hv₁
      simp only [Value.sanitizeW]
      refine .tuple rfl rfl (by simpa using hlen) (fun i hi => ?_)
      simp only [List.length_map] at hi
      simp only [List.getElem_map]
      exact ih i hi
  case sBot =>
      intros; rename_i hv₀ hv₁ hcp hwb δ
      subst hv₀; subst hv₁
      simp only [Value.sanitizeW]
      exact .bot rfl rfl (Compat.sanitizeW hD hcp) hwb.sanitizeW
  case sMutLoanDeadLeft =>
      intros; rename_i hv₀ hv₁ hdead _ ih δ
      subst hv₀; subst hv₁
      simp only [Value.sanitizeW, LftVar.sanitizeW_bind_free]
      exact .mutLoanDeadLeft rfl rfl hdead (ih)
  case sShrLoanLeft =>
      intros; rename_i hv₀ hv₁ _ ih δ
      subst hv₀; subst hv₁
      simp only [Value.sanitizeW, LftVar.sanitizeW_bind_free]
      exact .shrLoanLeft rfl rfl (ih)
  case sMutLoanRight =>
      intros; rename_i hv₀ hv₁ _ ih δ
      subst hv₀; subst hv₁
      simp only [Value.sanitizeW, LftVar.sanitizeW_bind_free]
      refine .mutLoanRight rfl rfl ?_
      exact ih
  case sShrLoanRight =>
      intros; rename_i hv₀ hv₁ _ ih δ
      subst hv₀; subst hv₁
      simp only [Value.sanitizeW, LftVar.sanitizeW_bind_free]
      exact .shrLoanRight rfl rfl (ih)
  case sAdt =>
      intros; rename_i hv₀ hv₁ hd hlenα hcomp hlenτ _ hcontra hcall ih δ
      subst hv₀; subst hv₁
      simp only [Value.sanitizeW, LftVar.map_sanitizeW_ofOpt]
      refine .adt rfl rfl hd (by simpa using hlenα) (fun i hi => ?_)
        (by simpa using hlenτ) (fun j hj => ?_)
        (fun j hj => by
          simpa only [List.getElem_map] using (hcontra j (by simpa using hj)).sanitizeW)
        (fun j hj hcj => ?_)
      · exact hcomp i hi
      · simp only [List.length_map] at hj
        simp only [List.getElem_map]
        exact ih j hj
      · simp only [List.length_map] at hj
        simp only [List.getElem_map]
        exact ⟨(hcall j hj hcj).1.sanitizeW, (hcall j hj hcj).2.sanitizeW⟩
  case sCons =>
      intros; rename_i hv₀ hv₁ hlenτ hcompat hwf hlenυ _ ih δ
      subst hv₀; subst hv₁
      simp only [Value.sanitizeW]
      refine .cons rfl rfl (by simpa using hlenτ) ?_ (fun j hj => by
          simpa only [List.getElem_map] using (hwf j (by simpa using hj)).sanitizeW)
        (by simpa using hlenυ) (fun k hk => ?_)
      · intro j hj
        simp only [List.length_map] at hj
        simp only [List.getElem_map]
        exact Compat.sanitizeW hD (hcompat j hj)
      · simp only [List.length_map] at hk
        simp only [List.getElem_map]
        exact ih k hk
  case sConsAdt =>
      intros; rename_i τf hv₀ hv₁ hd hlenα hlenτ hcompat hcs hwf' hn hτf hlenυ _ ih δ
      subst hv₀; subst hv₁
      simp only [Value.sanitizeW, LftVar.map_sanitizeW_ofOpt]
      refine .consAdt rfl rfl hd (by simpa using hlenα) (by simpa using hlenτ)
        ?_ (fun j hj hcj => by
          simp only [List.length_map] at hj
          simp only [List.getElem_map]
          exact (hcs j hj hcj).sanitizeW)
        (fun j hj => by
          simp only [List.length_map] at hj
          simp only [List.getElem_map]
          rw [Value.sanitizeW_of_LC _ _ ((hwf' j hj).closed _)]
          exact hwf' j hj) hn rfl ?_ ?_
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
  case sAdtStruct =>
      intros; rename_i τf hv₀ hv₁ hd hlenα hone hlenτ hcompat hcall hwfs hwfs' hτf hlenυ _ ih δ
      subst hv₀; subst hv₁
      simp only [Value.sanitizeW, LftVar.map_sanitizeW_ofOpt]
      refine .adtStruct rfl rfl hd (by simpa using hlenα) hone
        (by simpa using hlenτ) ?_
        (fun j hj hcj => by
          simpa only [List.getElem_map] using (hcall j (by simpa using hj) hcj).sanitizeW)
        (fun j hj => by
          simpa only [List.getElem_map] using (hwfs j (by simpa using hj)).sanitizeW)
        (fun j hj => by
          simpa only [List.getElem_map] using (hwfs' j (by simpa using hj)).sanitizeW) rfl ?_ ?_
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
  case sCovariant =>
      intros; rename_i _ ih δ
      exact .covariant (ih)
  case sContravariant =>
      intros; rename_i _ ih δ
      exact .contravariant (ih)
  case sInvariant =>
      intros; rename_i _ _ ih₀ ih₁ δ
      exact .invariant (ih₀) (ih₁)
  case sFnPtr =>
      intros
      rename_i hcs hcs' hwf' hγ hΓ' hv₀ hv₁ hlen hfr hcl' hΓ'' hη hΓ₃ hιlen hιlive hcl hsat _ _ ihargs
        ihret δ
      subst hΓ' hΓ'' hΓ₃
      exact SharedSubtype.fnPtr_sanitizeW hcs hcs' hwf' hγ hv₀ hv₁ hlen hfr hcl' hη hιlen hιlive hcl hsat
        (fun k hk ε => ihargs k hk (δ := ε)) (fun ε => ihret (δ := ε)) δ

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

theorem Value.sanitizeW_none_eq (τ : Value) :
    ∀ A, τ.sanitizeW none A = τ.sanitize A := by
  have hC : ∀ (A : List Nat) (C : List LftVarConstraint),
      LftVarConstraint.sanitizeW none A C = LftVarConstraint.sanitize A C := by
    intro A C
    simp only [LftVarConstraint.sanitizeW, LftVarConstraint.sanitize, LftVar.sanitizeW_none_eq]
  have hlist : ∀ (τs : List Value) (A : List Nat),
      (∀ τ ∈ τs, τ.sanitizeW none A = τ.sanitize A) →
      τs.map (Value.sanitizeW none A) = τs.map (Value.sanitize A) :=
    fun τs A ih => List.map_congr_left (fun τ hτ => ih τ hτ)
  induction τ using Value.induct with
  | lit => intro A; simp only [Value.sanitizeW, Value.sanitize]
  | var => intro A; simp only [Value.sanitizeW, Value.sanitize]
  | symbolic => intro A; simp only [Value.sanitizeW, Value.sanitize]
  | tuple vs ih =>
      intro A
      simp only [Value.sanitizeW, Value.sanitize, hlist vs A (fun v hv => ih v hv A)]
  | mutBorrow α p q ihp ihq =>
      intro A
      simp only [Value.sanitizeW, Value.sanitize, ihp A, ihq A, LftVar.sanitizeW_none_eq]
  | shrBorrow α v ih | mutLoan α v ih | shrLoan α v ih =>
      intro A
      simp only [Value.sanitizeW, Value.sanitize, ih A, LftVar.sanitizeW_none_eq]
  | resBorrow α p β f ihp ihf =>
      intro A
      simp only [Value.sanitizeW, Value.sanitize, ihp A, ihf A, LftVar.sanitizeW_none_eq]
  | resLoan α p q β f ihp ihq ihf =>
      intro A
      simp only [Value.sanitizeW, Value.sanitize, ihp A, ihq A, ihf A, LftVar.sanitizeW_none_eq]
  | box v ih | bot v ih =>
      intro A
      simp only [Value.sanitizeW, Value.sanitize, ih A]
  | adt T αs vs ih =>
      intro A
      have hα : αs.map (LftVar.sanitizeW none A) = αs.map (LftVar.sanitize A) :=
        List.map_congr_left (fun α _ => LftVar.sanitizeW_none_eq A α)
      simp only [Value.sanitizeW, Value.sanitize, hlist vs A (fun v hv => ih v hv A), hα]
  | cons T n ts vs iht ihv =>
      intro A
      simp only [Value.sanitizeW, Value.sanitize, hlist ts A (fun v hv => iht v hv A),
        hlist vs A (fun v hv => ihv v hv A)]
  | fnPtr n C τs τ ihs ih =>
      intro A
      simp only [Value.sanitizeW, Value.sanitize,
        hlist τs (n :: A) (fun v hv => ihs v hv (n :: A)), ih (n :: A), hC]
  | ifThenElse s a b iha ihb =>
      intro A
      simp only [Value.sanitizeW, Value.sanitize, iha A, ihb A]

/-- **Sanitizing preserves subtyping** between well-formed values.

    Every dangling bound lifetime becomes `∅`: the instance `δ = ∅` of
    `subtypeBlock_sanitizeW`. -/
theorem subtypeBlock_sanitize {D : DeclCtx} {Δ : TyVarCtx} (hD : D.WellFormed) :
    (∀ {Γ : LftCtx} {v₀ v₁ : Value} (h : SharedSubtype D Δ Γ v₀ v₁),
      (fun Γ v₀ v₁ _ =>
        SharedSubtype D Δ Γ (v₀.sanitize []) (v₁.sanitize [])) Γ v₀ v₁ h) ∧
    (∀ {Γ : LftCtx} {Α : LftSet} {v₀ v₁ : Value} (h : Subtype D Δ Γ Α v₀ v₁),
      (fun Γ Α v₀ v₁ _ =>
        Subtype D Δ Γ Α (v₀.sanitize []) (v₁.sanitize []))
        Γ Α v₀ v₁ h) ∧
    (∀ {Γ : LftCtx} {Α : LftSet} {inside : Bool} {v : Value}
      (h : Forgettable D Δ Γ Α inside v),
      (fun Γ Α inside v _ =>
        Forgettable D Δ Γ Α inside (v.sanitize []))
        Γ Α inside v h) := by
  obtain ⟨h₁, h₂, h₃⟩ := subtypeBlock_sanitizeW (D := D) (Δ := Δ) hD
  refine ⟨fun h => ?_, fun h => ?_, fun h => ?_⟩
  · simpa only [Value.sanitizeW_none_eq] using h₁ h (δ := none)
  · simpa only [Value.sanitizeW_none_eq] using h₂ h (δ := none)
  · simpa only [Value.sanitizeW_none_eq] using h₃ h (δ := none)

end BorrowCheck.BC

end
