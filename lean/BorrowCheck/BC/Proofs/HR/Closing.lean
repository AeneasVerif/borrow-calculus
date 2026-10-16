/-
  BorrowCheck.BC.Proofs.HR.Closing — closing the intermediate types of
  subtyping derivations.

  `Value.sanitize A τ` replaces by `∅` every bound lifetime of `τ` that does not
  refer to an enclosing binder, the arities of the binders enclosing `τ` being
  `A` (innermost first), in every position: layout annotations and
  function-pointer constraints included. Its image is locally closed.

  At top level (`A = []`) it is a homomorphism of the subtyping judgements
  (`subtypeBlock_sanitize`): a dangling bound lifetime is only related to itself
  and to dead lifetimes, `∅` is dead, and an extended context only kills more
  lifetimes when the constraints of a function pointer mention `∅` instead of a
  dangling bound lifetime. A type locally closed outside its layout annotations
  is layout-equivalent to its image. Hence the intermediate type of a
  `Subtype-Trans` (or `SharedSubtype-Trans`) between such types may be chosen
  locally closed (`Subtype.closing`, `SharedSubtype.closing`). Proof-only.
-/
module

public import BorrowCheck.BC.Proofs.LayoutEquivalentSubtyping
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
def Value.sanitize (A : List Nat) : Value → Value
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
        · simp [LftVar.ClosedIn, *]
        · trivial

theorem LftVar.sanitize_of_LC {A : List Nat} {α : Option LftVar} (h : LftVar.ClosedIn A α) :
    LftVar.sanitize A α = α := by
  rcases α with _ | ⟨α⟩ | ⟨d, i⟩
  · rfl
  · rfl
  · simp only [LftVar.ClosedIn] at h
    simp only [LftVar.sanitize]
    cases hd : A[d]? with
    | none => simp [hd] at h
    | some m =>
        simp only [hd] at h
        simp [h]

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

theorem LftDead.sanitize_nil {Γ : LftCtx} {α : Option LftVar} (h : LftDead Γ α) :
    LftDead Γ (LftVar.sanitize [] α) := by
  cases h with
  | mem hn => exact .mem hn
  | empty => exact .empty

theorem LftLe.sanitize_nil {Γ : LftCtx} {α β : Option LftVar} (h : LftLe Γ α β) :
    LftLe Γ (LftVar.sanitize [] α) (LftVar.sanitize [] β) := by
  rcases β with _ | ⟨β⟩ | b
  · rcases α with _ | ⟨α⟩ | a
    · exact h
    · exact h
    · cases h.bound_left rfl
  · rcases α with _ | ⟨α⟩ | a
    · exact h
    · exact h
    · cases h.bound_left rfl
  · rcases h.bound_right rfl with heq | hdead
    · subst heq
      exact .refl rfl
    · rcases α with _ | ⟨α⟩ | a
      · exact .deadLe hdead
      · exact .deadLe hdead
      · cases hdead

theorem LftComp.sanitize_nil {Γ : LftCtx} {var : Variance} {α β : Option LftVar}
    (h : LftComp Γ var α β) :
    LftComp Γ var (LftVar.sanitize [] α) (LftVar.sanitize [] β) := by
  cases var with
  | covariant => exact LftLe.sanitize_nil h
  | contravariant => exact LftLe.sanitize_nil h
  | invariant => exact ⟨LftLe.sanitize_nil h.1, LftLe.sanitize_nil h.2⟩

theorem LftCtx.kill_sanitize_nil (Γ : LftCtx) (α : Option LftVar) :
    Γ.kill (LftVar.sanitize [] α) = Γ.kill α := by
  rcases α with _ | ⟨α⟩ | b
  · rfl
  · rfl
  · rw [LftVar.sanitize_nil_bound]
    rfl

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
    LftVar.sanitize B (α.bind (LftVar.openLft B.length βs)) =
      (LftVar.sanitize (B ++ [n]) α).bind (LftVar.openLft B.length βs) := by
  rcases α with _ | ⟨α⟩ | ⟨d, i⟩
  · rfl
  · rfl
  · rcases Nat.lt_trichotomy d B.length with hlt | heq | hgt
    · have h₁ : (B ++ [n])[d]? = B[d]? := List.getElem?_append_left hlt
      simp only [Option.bind_some, LftVar.openLft, if_neg (Nat.ne_of_lt hlt), LftVar.sanitize,
        h₁]
      cases B[d]? with
      | none => rfl
      | some k =>
          simp only
          split
          · simp [LftVar.openLft, Nat.ne_of_lt hlt]
          · rfl
    · subst heq
      have h₁ : (B ++ [n])[B.length]? = some n := by simp
      simp only [Option.bind_some, LftVar.openLft, LftVar.sanitize, h₁]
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
      simp [LftVar.openLft, Nat.ne_of_gt hgt, LftVar.sanitize, h₁, h₂]

/-! ### Values -/

theorem LftVarConstraint.sanitize_eq_map (A : List Nat) (C : List LftVarConstraint) :
    LftVarConstraint.sanitize A C =
      C.map (fun c => ⟨LftVar.sanitize A c.shorter, LftVar.sanitize A c.longer⟩) := rfl

@[simp] theorem Value.shape_sanitize (τ : Value) : ∀ A, (τ.sanitize A).shape = τ.shape := by
  induction τ using Value.induct with
  | lit | var | symbolic => intro A; simp only [Value.sanitize]
  | tuple τs ih =>
      intro A
      simp only [Value.sanitize, Value.shape, List.map_map, Function.comp_def]
      exact congrArg Shape.tuple (List.map_congr_left (fun τ hτ => ih τ hτ A))
  | mutBorrow α p c ihp ihc => intro A; simp only [Value.sanitize, Value.shape, ihp, ihc]
  | shrBorrow α τ ih => intro A; simp only [Value.sanitize, Value.shape, ih]
  | mutLoan α τ ih => intro A; simp only [Value.sanitize, Value.shape, ih]
  | shrLoan α τ ih => intro A; simp only [Value.sanitize, Value.shape, ih]
  | resLoan α p c β f _ ihc _ => intro A; simp only [Value.sanitize, Value.shape, ihc]
  | resBorrow α p β f ihp ihf => intro A; simp only [Value.sanitize, Value.shape, ihp, ihf]
  | box τ ih => intro A; simp only [Value.sanitize, Value.shape, ih]
  | adt T αs τs ih =>
      intro A
      simp only [Value.sanitize, Value.shape, List.map_map, Function.comp_def]
      exact congrArg (Shape.adt T) (List.map_congr_left (fun τ hτ => ih τ hτ A))
  | cons T n τs υs ih _ =>
      intro A
      simp only [Value.sanitize, Value.shape, List.map_map, Function.comp_def]
      exact congrArg (Shape.adt T) (List.map_congr_left (fun τ hτ => ih τ hτ A))
  | bot τ ih => intro A; simp only [Value.sanitize, Value.shape, ih]
  | fnPtr n C τs τ ihs ih =>
      intro A
      simp only [Value.sanitize, Value.shape, List.map_map, Function.comp_def, ih]
      exact congrArg (Shape.fnPtr · τ.shape)
        (List.map_congr_left (fun τ hτ => ihs τ hτ (n :: A)))
  | ifThenElse s τ₀ τ₁ ih₀ _ => intro A; simp only [Value.sanitize, Value.shape, ih₀]

/-- Sanitizing closes a value under the enclosing binders. -/
theorem Value.closedIn_sanitize (τ : Value) : ∀ A, (τ.sanitize A).ClosedIn A := by
  induction τ using Value.induct with
  | lit | var | symbolic => intro A; simp only [Value.sanitize, Value.ClosedIn]
  | tuple τs ih =>
      intro A
      simp only [Value.sanitize, Value.ClosedIn, Values.LC_iff, List.forall_mem_map]
      exact fun τ hτ => ih τ hτ A
  | mutBorrow α p c ihp ihc =>
      intro A
      simp only [Value.sanitize, Value.ClosedIn]
      exact ⟨LftVar.closedIn_sanitize A α, ihp A, ihc A⟩
  | shrBorrow α τ ih => intro A; simp only [Value.sanitize, Value.ClosedIn]; exact ⟨LftVar.closedIn_sanitize A α, ih A⟩
  | mutLoan α τ ih => intro A; simp only [Value.sanitize, Value.ClosedIn]; exact ⟨LftVar.closedIn_sanitize A α, ih A⟩
  | shrLoan α τ ih => intro A; simp only [Value.sanitize, Value.ClosedIn]; exact ⟨LftVar.closedIn_sanitize A α, ih A⟩
  | resLoan α p c β f ihp ihc ihf =>
      intro A
      simp only [Value.sanitize, Value.ClosedIn]
      exact ⟨LftVar.closedIn_sanitize A α, ihp A, ihc A, LftVar.closedIn_sanitize A β, ihf A⟩
  | resBorrow α p β f ihp ihf =>
      intro A
      simp only [Value.sanitize, Value.ClosedIn]
      exact ⟨LftVar.closedIn_sanitize A α, ihp A, LftVar.closedIn_sanitize A β, ihf A⟩
  | box τ ih => intro A; simp only [Value.sanitize, Value.ClosedIn]; exact ih A
  | adt T αs τs ih =>
      intro A
      simp only [Value.sanitize, Value.ClosedIn, Values.LC_iff, List.forall_mem_map]
      exact ⟨fun α _ => LftVar.closedIn_sanitize A α, fun τ hτ => ih τ hτ A⟩
  | cons T n τs υs ihτ ihυ =>
      intro A
      simp only [Value.sanitize, Value.ClosedIn, Values.LC_iff, List.forall_mem_map]
      exact ⟨fun τ hτ => ihτ τ hτ A, fun υ hυ => ihυ υ hυ A⟩
  | bot τ ih => intro A; simp only [Value.sanitize, Value.ClosedIn]; exact ih A
  | fnPtr n C τs τ ihs ih =>
      intro A
      simp only [Value.sanitize, Value.ClosedIn, Values.LC_iff, List.forall_mem_map,
        LftVarConstraint.sanitize_eq_map]
      exact ⟨fun c _ => ⟨LftVar.closedIn_sanitize _ _, LftVar.closedIn_sanitize _ _⟩,
        fun τ hτ => ihs τ hτ (n :: A), ih (n :: A)⟩
  | ifThenElse s τ₀ τ₁ ih₀ ih₁ => intro A; simp only [Value.sanitize, Value.ClosedIn]; exact ⟨ih₀ A, ih₁ A⟩

/-- **False for `A ≠ []`** (sanitizing keeps the bound lifetimes referring to an
    enclosing binder): the port of `lc(A, sanitize(A, τ))` dropped the binder
    arities. Use `Value.closedIn_sanitize`, which states it under `A` (and is this
    statement at `A = []`). Kept only for its use outside the partition
    (`LLBCA/Proofs/Sim/Move/Moveable.lean`, at `A = []`). -/
theorem Value.LC_sanitize (τ : Value) : ∀ A, (τ.sanitize A).Closed := by
  -- TODO(port): false as stated for `A ≠ []`; see the docstring.
  sorry

theorem Value.sanitize_of_LC (τ : Value) : ∀ A, τ.ClosedIn A → τ.sanitize A = τ := by
  have hlist : ∀ (τs : List Value) (A : List Nat),
      (∀ τ ∈ τs, ∀ A, τ.ClosedIn A → τ.sanitize A = τ) → Values.ClosedIn A τs →
        τs.map (Value.sanitize A) = τs := by
    intro τs A ih h
    rw [Values.LC_iff] at h
    exact (List.map_congr_left (g := id) (fun τ hτ => ih τ hτ A (h τ hτ))).trans (List.map_id _)
  induction τ using Value.induct with
  | lit | var | symbolic => intro A _; simp only [Value.sanitize]
  | tuple τs ih =>
      intro A h
      simp only [Value.sanitize, hlist τs A ih h]
  | mutBorrow α p c ihp ihc =>
      intro A h
      simp only [Value.sanitize, LftVar.sanitize_of_LC h.1, ihp A h.2.1, ihc A h.2.2]
  | shrBorrow α τ ih =>
      intro A h
      simp only [Value.sanitize, LftVar.sanitize_of_LC h.1, ih A h.2]
  | mutLoan α τ ih =>
      intro A h
      simp only [Value.sanitize, LftVar.sanitize_of_LC h.1, ih A h.2]
  | shrLoan α τ ih =>
      intro A h
      simp only [Value.sanitize, LftVar.sanitize_of_LC h.1, ih A h.2]
  | resLoan α p c β f ihp ihc ihf =>
      intro A h
      simp only [Value.sanitize, LftVar.sanitize_of_LC h.1, ihp A h.2.1, ihc A h.2.2.1,
        LftVar.sanitize_of_LC h.2.2.2.1, ihf A h.2.2.2.2]
  | resBorrow α p β f ihp ihf =>
      intro A h
      simp only [Value.sanitize, LftVar.sanitize_of_LC h.1, ihp A h.2.1,
        LftVar.sanitize_of_LC h.2.2.1, ihf A h.2.2.2]
  | box τ ih => intro A h; simp only [Value.sanitize, ih A h]
  | adt T αs τs ih =>
      intro A h
      have hαs : αs.map (LftVar.sanitize A) = αs :=
        (List.map_congr_left (g := id) (fun α hα => LftVar.sanitize_of_LC (h.1 α hα))).trans
          (List.map_id _)
      simp only [Value.sanitize, hαs, hlist τs A ih h.2]
  | cons T n τs υs ihτ ihυ =>
      intro A h
      simp only [Value.sanitize, hlist τs A ihτ h.1, hlist υs A ihυ h.2]
  | bot τ ih => intro A h; simp only [Value.sanitize, ih A h]
  | fnPtr n C τs τ ihs ih =>
      intro A h
      have hC : LftVarConstraint.sanitize (n :: A) C = C := by
        rw [LftVarConstraint.sanitize_eq_map]
        refine (List.map_congr_left (g := id) (fun c hc => ?_)).trans (List.map_id _)
        rw [LftVar.sanitize_of_LC (h.1 c hc).1, LftVar.sanitize_of_LC (h.1 c hc).2]
        rfl
      simp only [Value.sanitize, hC, hlist τs (n :: A) ihs h.2.1, ih (n :: A) h.2.2]
  | ifThenElse s τ₀ τ₁ ih₀ ih₁ =>
      intro A h
      simp only [Value.sanitize, ih₀ A h.1, ih₁ A h.2]

/-- Sanitizing then shifting, or shifting then sanitizing under one more
    binder. -/
theorem Value.sanitize_shiftLft (A : List Nat) (m : Nat) (τ : Value) :
    ∀ B : List Nat, (τ.shiftLft B.length).sanitize (B ++ m :: A) =
      (τ.sanitize (B ++ A)).shiftLft B.length := by
  have hlist : ∀ (τs : List Value) (B : List Nat),
      (∀ τ ∈ τs, ∀ B : List Nat, (τ.shiftLft B.length).sanitize (B ++ m :: A) =
        (τ.sanitize (B ++ A)).shiftLft B.length) →
      (τs.map (Value.shiftLft B.length)).map (Value.sanitize (B ++ m :: A)) =
        (τs.map (Value.sanitize (B ++ A))).map (Value.shiftLft B.length) := by
    intro τs B ih
    simp only [List.map_map]
    exact List.map_congr_left (fun τ hτ => ih τ hτ B)
  have hα := LftVar.sanitize_shift
  induction τ using Value.induct with
  | lit | var | symbolic => intro B; simp only [Value.shiftLft, Value.sanitize]
  | tuple τs ih => intro B; simp only [Value.shiftLft, Value.sanitize, hlist τs B ih]
  | mutBorrow α p c ihp ihc =>
      intro B; simp only [Value.shiftLft, Value.sanitize, hα, ihp B, ihc B]
  | shrBorrow α τ ih => intro B; simp only [Value.shiftLft, Value.sanitize, hα, ih B]
  | mutLoan α τ ih => intro B; simp only [Value.shiftLft, Value.sanitize, hα, ih B]
  | shrLoan α τ ih => intro B; simp only [Value.shiftLft, Value.sanitize, hα, ih B]
  | resLoan α p c β f ihp ihc ihf =>
      intro B; simp only [Value.shiftLft, Value.sanitize, hα, ihp B, ihc B, ihf B]
  | resBorrow α p β f ihp ihf =>
      intro B; simp only [Value.shiftLft, Value.sanitize, hα, ihp B, ihf B]
  | box τ ih => intro B; simp only [Value.shiftLft, Value.sanitize, ih B]
  | adt T αs τs ih =>
      intro B
      simp only [Value.shiftLft, Value.sanitize, hlist τs B ih, List.map_map,
        Function.comp_def, hα]
  | cons T n τs υs ihτ ihυ =>
      intro B; simp only [Value.shiftLft, Value.sanitize, hlist τs B ihτ, hlist υs B ihυ]
  | bot τ ih => intro B; simp only [Value.shiftLft, Value.sanitize, ih B]
  | fnPtr n C τs τ ihs ih =>
      intro B
      have h₁ := hlist τs (n :: B) ihs
      have h₂ := ih (n :: B)
      simp only [List.length_cons, List.cons_append] at h₁ h₂
      simp only [Value.shiftLft, Value.sanitize, h₁, h₂, LftVarConstraint.sanitize_eq_map,
        LftVarConstraint.shift, List.map_map, Function.comp_def]
      congr 2
      funext c
      have e₁ := hα (n :: B) A m c.shorter
      have e₂ := hα (n :: B) A m c.longer
      simp only [List.length_cons, List.cons_append] at e₁ e₂
      rw [e₁, e₂]
  | ifThenElse s τ₀ τ₁ ih₀ ih₁ =>
      intro B; simp only [Value.shiftLft, Value.sanitize, ih₀ B, ih₁ B]

/-- Sanitizing an opened value, or opening a sanitized one. -/
theorem Value.sanitize_openLft {n : Nat} {βs : List (Option Lifetime)}
    (hβ : βs.length = n) (τ : Value) :
    ∀ B : List Nat, (τ.openLft B.length βs).sanitize B =
      (τ.sanitize (B ++ [n])).openLft B.length βs := by
  have hlist : ∀ (τs : List Value) (B : List Nat),
      (∀ τ ∈ τs, ∀ B : List Nat, (τ.openLft B.length βs).sanitize B =
        (τ.sanitize (B ++ [n])).openLft B.length βs) →
      (τs.map (Value.openLft B.length βs)).map (Value.sanitize B) =
        (τs.map (Value.sanitize (B ++ [n]))).map (Value.openLft B.length βs) := by
    intro τs B ih
    simp only [List.map_map]
    exact List.map_congr_left (fun τ hτ => ih τ hτ B)
  have hα := fun B => LftVar.sanitize_open B hβ
  induction τ using Value.induct with
  | lit | var | symbolic => intro B; simp only [Value.openLft, Value.sanitize]
  | tuple τs ih => intro B; simp only [Value.openLft, Value.sanitize, hlist τs B ih]
  | mutBorrow α p c ihp ihc =>
      intro B; simp only [Value.openLft, Value.sanitize, hα, ihp B, ihc B]
  | shrBorrow α τ ih => intro B; simp only [Value.openLft, Value.sanitize, hα, ih B]
  | mutLoan α τ ih => intro B; simp only [Value.openLft, Value.sanitize, hα, ih B]
  | shrLoan α τ ih => intro B; simp only [Value.openLft, Value.sanitize, hα, ih B]
  | resLoan α p c β f ihp ihc ihf =>
      intro B; simp only [Value.openLft, Value.sanitize, hα, ihp B, ihc B, ihf B]
  | resBorrow α p β f ihp ihf =>
      intro B; simp only [Value.openLft, Value.sanitize, hα, ihp B, ihf B]
  | box τ ih => intro B; simp only [Value.openLft, Value.sanitize, ih B]
  | adt T αs τs ih =>
      intro B
      simp only [Value.openLft, Value.sanitize, hlist τs B ih, List.map_map,
        Function.comp_def, hα]
  | cons T k τs υs ihτ ihυ =>
      intro B; simp only [Value.openLft, Value.sanitize, hlist τs B ihτ, hlist υs B ihυ]
  | bot τ ih => intro B; simp only [Value.openLft, Value.sanitize, ih B]
  | fnPtr k C τs τ ihs ih =>
      intro B
      have h₁ := hlist τs (k :: B) ihs
      have h₂ := ih (k :: B)
      simp only [List.length_cons, List.cons_append] at h₁ h₂
      simp only [Value.openLft, Value.sanitize, h₁, h₂, LftVarConstraint.sanitize_eq_map,
        LftVarConstraint.openLft, List.map_map, Function.comp_def]
      congr 2
      funext c
      have e₁ := hα (k :: B) c.shorter
      have e₂ := hα (k :: B) c.longer
      simp only [List.length_cons, List.cons_append] at e₁ e₂
      rw [e₁, e₂]
  | ifThenElse s τ₀ τ₁ ih₀ ih₁ =>
      intro B; simp only [Value.openLft, Value.sanitize, ih₀ B, ih₁ B]

theorem Value.sanitize_openBody {n : Nat} {βs : List (Option Lifetime)}
    (hβ : βs.length = n) (τ : Value) :
    (τ.openBody βs).sanitize [] = (τ.sanitize [n]).openBody βs :=
  Value.sanitize_openLft hβ τ []

theorem LftVarConstraint.sanitize_openBody {n : Nat} {βs : List (Option Lifetime)}
    (hβ : βs.length = n) (C : List LftVarConstraint) :
    LftVarConstraint.sanitize [] (LftVarConstraint.openBody βs C) =
      LftVarConstraint.openBody βs (LftVarConstraint.sanitize [n] C) := by
  simp only [LftVarConstraint.sanitize_eq_map, LftVarConstraint.openBody,
    LftVarConstraint.openLft, List.map_map, Function.comp_def]
  refine List.map_congr_left (fun c _ => ?_)
  have e := LftVar.sanitize_open [] hβ
  simp only [List.length_nil, List.nil_append] at e
  rw [e, e]

/-! ### Instantiation -/

private theorem TypeDecl.tyArg_map_sanitize {T_d : TypeDecl} {τs : List Value}
    {e : Value → Value} {a : String} :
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
theorem Value.closedIn_of_closed {τ : Value} (h : τ.Closed) : ∀ A : List Nat, τ.ClosedIn A := by
  intro A
  induction A using List.reverseRecOn with
  | nil => exact h
  | append_singleton B m ih =>
      have hlc := Value.LC_shiftLft τ B B.length m ih
      rwa [Value.shiftLft_of_LC τ B B.length ih (Nat.le_refl _),
        List.insertIdx_length_self] at hlc

/-- `Value.sanitize_substDecl` for a type closed under the binders `A`. -/
private theorem Value.sanitize_substDecl_gen (T_d : TypeDecl) (f : Value) :
    ∀ (A : List Nat) (αs : List (Option LftVar)) (τs : List Value), f.ClosedIn A →
      (f.substDecl T_d αs τs).sanitize A =
        f.substDecl T_d (αs.map (LftVar.sanitize A)) (τs.map (Value.sanitize A)) := by
  have hlist : ∀ (fs : List Value) (A : List Nat) (αs : List (Option LftVar))
      (τs : List Value),
      (∀ f ∈ fs, ∀ (A : List Nat) (αs : List (Option LftVar)) (τs : List Value), f.ClosedIn A →
        (f.substDecl T_d αs τs).sanitize A =
          f.substDecl T_d (αs.map (LftVar.sanitize A)) (τs.map (Value.sanitize A))) →
      Values.ClosedIn A fs →
      (fs.map (Value.substDecl T_d αs τs)).map (Value.sanitize A) =
        fs.map (Value.substDecl T_d (αs.map (LftVar.sanitize A)) (τs.map (Value.sanitize A))) := by
    intro fs A αs τs ih h
    rw [Values.LC_iff] at h
    simp only [List.map_map]
    exact List.map_congr_left (fun f hf => ih f hf A αs τs (h f hf))
  have hl := fun {A αs α} (h : LftVar.ClosedIn A α) =>
    LftVar.sanitize_substLftVar (T_d := T_d) (αs := αs) h
  induction f using Value.induct with
  | lit | symbolic => intro A αs τs _; simp only [Value.substDecl, Value.sanitize]
  | var a =>
      intro A αs τs _
      simp only [Value.substDecl, TypeDecl.tyArg_map_sanitize]
      cases T_d.tyArg τs a with
      | none => simp only [Option.getD_none, Option.map_none, Value.sanitize]
      | some τ => simp only [Option.getD_some, Option.map_some]
  | tuple fs ih =>
      intro A αs τs h
      simp only [Value.substDecl, Value.sanitize, hlist fs A αs τs ih h]
  | mutBorrow α p c ihp ihc =>
      intro A αs τs h
      simp only [Value.substDecl, Value.sanitize, hl h.1, ihp A αs τs h.2.1,
        ihc A αs τs h.2.2]
  | shrBorrow α τ ih =>
      intro A αs τs h
      simp only [Value.substDecl, Value.sanitize, hl h.1, ih A αs τs h.2]
  | mutLoan α τ ih =>
      intro A αs τs h
      simp only [Value.substDecl, Value.sanitize, hl h.1, ih A αs τs h.2]
  | shrLoan α τ ih =>
      intro A αs τs h
      simp only [Value.substDecl, Value.sanitize, hl h.1, ih A αs τs h.2]
  | resLoan α p c β f ihp ihc ihf =>
      intro A αs τs h
      simp only [Value.substDecl, Value.sanitize, hl h.1, ihp A αs τs h.2.1,
        ihc A αs τs h.2.2.1, hl h.2.2.2.1, ihf A αs τs h.2.2.2.2]
  | resBorrow α p β f ihp ihf =>
      intro A αs τs h
      simp only [Value.substDecl, Value.sanitize, hl h.1, ihp A αs τs h.2.1, hl h.2.2.1,
        ihf A αs τs h.2.2.2]
  | box τ ih =>
      intro A αs τs h
      simp only [Value.substDecl, Value.sanitize, ih A αs τs h]
  | adt U βs fs ih =>
      intro A αs τs h
      simp only [Value.substDecl, Value.sanitize, hlist fs A αs τs ih h.2, List.map_map,
        Function.comp_def]
      congr 1
      exact List.map_congr_left (fun β hβ => hl (h.1 β hβ))
  | cons U k fs gs ihf ihg =>
      intro A αs τs h
      simp only [Value.substDecl, Value.sanitize, hlist fs A αs τs ihf h.1,
        hlist gs A αs τs ihg h.2]
  | bot τ ih =>
      intro A αs τs h
      simp only [Value.substDecl, Value.sanitize, ih A αs τs h]
  | fnPtr n C fs τ ihs ih =>
      intro A αs τs h
      have hαs : (αs.map (·.map (LftVar.shift 0))).map (LftVar.sanitize (n :: A)) =
          (αs.map (LftVar.sanitize A)).map (·.map (LftVar.shift 0)) := by
        simp only [List.map_map]
        refine List.map_congr_left (fun α _ => ?_)
        exact LftVar.sanitize_shift [] A n α
      have hτs : (τs.map (Value.shiftLft 0)).map (Value.sanitize (n :: A)) =
          (τs.map (Value.sanitize A)).map (Value.shiftLft 0) := by
        simp only [List.map_map]
        refine List.map_congr_left (fun τ _ => ?_)
        exact Value.sanitize_shiftLft A n τ []
      simp only [Value.substDecl, Value.sanitize, hlist fs (n :: A) _ _ ihs h.2.1,
        ih (n :: A) _ _ h.2.2, hαs, hτs, LftVarConstraint.sanitize_eq_map,
        TypeDecl.substConstraints, List.map_map, Function.comp_def]
      congr 1
      refine List.map_congr_left (fun c hc => ?_)
      rw [hl (h.1 c hc).1, hl (h.1 c hc).2, hαs, List.map_map]
      rfl
  | ifThenElse s τ₀ τ₁ ih₀ ih₁ =>
      intro A αs τs h
      simp only [Value.substDecl, Value.sanitize, ih₀ A αs τs h.1, ih₁ A αs τs h.2]

/-- Instantiating a locally closed declared type commutes with sanitizing. -/
theorem Value.sanitize_substDecl (T_d : TypeDecl) (f : Value) :
    ∀ (A : List Nat) (αs : List (Option LftVar)) (τs : List Value), f.Closed →
      (f.substDecl T_d αs τs).sanitize A =
        f.substDecl T_d (αs.map (LftVar.sanitize A)) (τs.map (Value.sanitize A)) :=
  fun A αs τs h => Value.sanitize_substDecl_gen T_d f A αs τs (Value.closedIn_of_closed h A)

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
theorem TypeDecl.sanitize_fieldTypes {D : DeclCtx} (hD : D.WellFormed) {T : String}
    {T_d : TypeDecl} (hd : D.HasTypeDecl T T_d) (n : Nat) (αs : List (Option LftVar))
    (τs : List Value) :
    (T_d.fieldTypes n αs τs).map (Value.sanitize []) =
      T_d.fieldTypes n (αs.map (LftVar.sanitize [])) (τs.map (Value.sanitize [])) := by
  simp only [TypeDecl.fieldTypes, List.map_map]
  exact List.map_congr_left (fun f hf =>
    Value.sanitize_substDecl T_d f [] αs τs (TypeDecl.ctor_fields_LC' hD hd n hf))

/-! ### Well-formedness and compatibility -/

theorem Value.WellFormedL.sanitize_iff {D : DeclCtx} (hD : D.WellFormed) {Δ : TyVarCtx} :
    ∀ (τ : Value) (A : List Nat), (τ.sanitize A).WellFormedL D Δ ↔ τ.WellFormedL D Δ := by
  have hmap : ∀ (vs : List Value) A, (vs.map (Value.sanitize A)).map Value.shape =
      vs.map Value.shape := by
    intro vs A
    simp only [List.map_map, Function.comp_def, Value.shape_sanitize]
  /- Compatibility of two components, in both directions. -/
  have hc : ∀ {a b : Value} {A : List Nat},
      ((a.sanitize A).WellFormedL D Δ ↔ a.WellFormedL D Δ) →
      ((b.sanitize A).WellFormedL D Δ ↔ b.WellFormedL D Δ) →
      a.WellFormedL D Δ → b.WellFormedL D Δ →
      (Compat D (a.sanitize A) (b.sanitize A) ↔ Compat D a b) := by
    intro a b A iha ihb ha hb
    rw [Compat.iff_shape (iha.mpr ha) (ihb.mpr hb), Compat.iff_shape ha hb,
      Value.shape_sanitize, Value.shape_sanitize]
  refine Value.induct ?cLit ?cVar ?cTuple ?cMutBorrow ?cShrBorrow ?cMutLoan
    ?cShrLoan ?cResLoan ?cResBorrow ?cBox ?cAdt ?cCons ?cBot ?cFnPtr ?cSymbolic ?cIfThenElse
  case cLit | cVar | cSymbolic => intros; simp only [Value.sanitize]
  case cTuple =>
      intro vs ih A
      simp only [Value.sanitize, Value.WellFormedL.tuple_iff, List.forall_mem_map]
      exact forall₂_congr (fun v hv => ih v hv A)
  case cMutBorrow =>
      intro _ τ_p τ_c ihp ihc A
      simp only [Value.sanitize, Value.WellFormedL.mutBorrow_iff, ihp A, ihc A]
      constructor
      · rintro ⟨h, hp, hc'⟩
        exact ⟨(hc (ihp A) (ihc A) hp hc').mp h, hp, hc'⟩
      · rintro ⟨h, hp, hc'⟩
        exact ⟨(hc (ihp A) (ihc A) hp hc').mpr h, hp, hc'⟩
  case cShrBorrow =>
      intro _ τ ih A
      simp only [Value.sanitize, Value.WellFormedL.shrBorrow_iff, ih A]
  case cMutLoan =>
      intro _ τ ih A
      simp only [Value.sanitize, Value.WellFormedL.mutLoan_iff, ih A]
  case cShrLoan =>
      intro _ τ ih A
      simp only [Value.sanitize, Value.WellFormedL.shrLoan_iff, ih A]
  case cBox =>
      intro τ ih A
      simp only [Value.sanitize, Value.WellFormedL.box_iff, ih A]
  case cBot =>
      intro τ ih A
      simp only [Value.sanitize, Value.WellFormedL.bot_iff, ih A]
  case cResLoan =>
      intro _ τ_p τ_c _ τ_f ihp ihc ihf A
      simp only [Value.sanitize, Value.WellFormedL.resLoan_iff, ihp A, ihc A, ihf A]
      constructor
      · rintro ⟨hpc, hpf, hp, hc', hf⟩
        exact ⟨(hc (ihp A) (ihc A) hp hc').mp hpc, (hc (ihp A) (ihf A) hp hf).mp hpf,
          hp, hc', hf⟩
      · rintro ⟨hpc, hpf, hp, hc', hf⟩
        exact ⟨(hc (ihp A) (ihc A) hp hc').mpr hpc, (hc (ihp A) (ihf A) hp hf).mpr hpf,
          hp, hc', hf⟩
  case cResBorrow =>
      intro _ τ_p _ τ_f ihp ihf A
      simp only [Value.sanitize, Value.WellFormedL.resBorrow_iff, ihp A, ihf A]
      constructor
      · rintro ⟨hpf, hp, hf⟩
        exact ⟨(hc (ihp A) (ihf A) hp hf).mp hpf, hp, hf⟩
      · rintro ⟨hpf, hp, hf⟩
        exact ⟨(hc (ihp A) (ihf A) hp hf).mpr hpf, hp, hf⟩
  case cIfThenElse =>
      intro s τ₀ τ₁ ih₀ ih₁ A
      simp only [Value.sanitize, Value.WellFormedL.ifThenElse_iff, ih₀ A, ih₁ A]
      constructor
      · rintro ⟨h, h₀, h₁⟩
        exact ⟨(hc (ih₀ A) (ih₁ A) h₀ h₁).mp h, h₀, h₁⟩
      · rintro ⟨h, h₀, h₁⟩
        exact ⟨(hc (ih₀ A) (ih₁ A) h₀ h₁).mpr h, h₀, h₁⟩
  case cFnPtr =>
    -- TODO(fnptr): function-pointer case not yet ported to the open-binders rules.
    sorry
  case cAdt =>
      intro T as vs ih A
      simp only [Value.sanitize, Value.WellFormedL.adt_iff, List.forall_mem_map,
        List.length_map]
      exact and_congr_right' (forall₂_congr (fun v hv => ih v hv A))
  case cCons =>
      intro T n vs υs ihτ ihυ A
      simp only [Value.sanitize, Value.WellFormedL.cons_iff, List.forall_mem_map]
      have hτ : (∀ v ∈ vs, (v.sanitize A).WellFormedL D Δ) ↔
          ∀ v ∈ vs, v.WellFormedL D Δ :=
        forall₂_congr (fun v hv => ihτ v hv A)
      have hυ : (∀ v ∈ υs, (v.sanitize A).WellFormedL D Δ) ↔
          ∀ v ∈ υs, v.WellFormedL D Δ :=
        forall₂_congr (fun v hv => ihυ v hv A)
      constructor
      · rintro ⟨hτw, ⟨T_d, hd, hlen, hn, hf⟩, hυw⟩
        have hlen' : T_d.typeVars.length = vs.length := by simpa using hlen
        refine ⟨hτ.mp hτw, ⟨T_d, hd, hlen', hn,
          consFields_of_shape hD hd (hmap vs A) (hmap υs A) hlen' (hτ.mp hτw) (hυ.mp hυw) hf⟩,
          hυ.mp hυw⟩
      · rintro ⟨hτw, ⟨T_d, hd, hlen, hn, hf⟩, hυw⟩
        have hτw' : ∀ v ∈ vs.map (Value.sanitize A), v.WellFormedL D Δ := by
          simpa only [List.forall_mem_map] using hτ.mpr hτw
        have hυw' : ∀ v ∈ υs.map (Value.sanitize A), v.WellFormedL D Δ := by
          simpa only [List.forall_mem_map] using hυ.mpr hυw
        refine ⟨hτ.mpr hτw, ⟨T_d, hd, by simpa using hlen, hn,
          consFields_of_shape hD hd (hmap vs A).symm (hmap υs A).symm (by simpa using hlen)
            hτw' hυw' hf⟩, hυ.mpr hυw⟩

theorem Value.compat_sanitize {D : DeclCtx} (hD : D.WellFormed) {Δ : TyVarCtx} {τ : Value}
    (h : τ.WellFormedL D Δ) (A : List Nat) : Compat D τ (τ.sanitize A) :=
  Compat.ofShapeRec h ((Value.WellFormedL.sanitize_iff hD τ A).mpr h)
    (Value.shape_sanitize τ A).symm

/-- A value locally closed outside its layout annotations only has its layout
    annotations changed by sanitizing. -/
theorem Value.layoutEquivalent_sanitize {D : DeclCtx} (hD : D.WellFormed) {Δ : TyVarCtx} :
    ∀ (τ : Value) (A : List Nat), τ.LCv A → τ.WellFormedL D Δ →
      Value.LayoutEquivalent D τ (τ.sanitize A) := by
  have hlist : ∀ (τs : List Value) (A : List Nat),
      (∀ τ ∈ τs, ∀ (A : List Nat), τ.LCv A → τ.WellFormedL D Δ →
        Value.LayoutEquivalent D τ (τ.sanitize A)) →
      Values.LCv A τs → (∀ τ ∈ τs, τ.WellFormedL D Δ) →
      ∀ i (hi : i < τs.length) (hi' : i < (τs.map (Value.sanitize A)).length),
        Value.LayoutEquivalent D τs[i] (τs.map (Value.sanitize A))[i] := by
    intro τs A ih hlc hw i hi _
    rw [Values.LCv_iff] at hlc
    simp only [List.getElem_map]
    exact ih _ (List.getElem_mem hi) A (hlc _ (List.getElem_mem hi)) (hw _ (List.getElem_mem hi))
  intro τ
  induction τ using Value.induct with
  | lit | var | symbolic =>
      intro A _ _
      exact .refl (by simp only [Value.sanitize])
  | tuple τs ih =>
      intro A hlc hw
      simp only [Value.WellFormedL.tuple_iff] at hw
      exact .tuple rfl (by simp only [Value.sanitize]) (by simp)
        (fun i hi => hlist τs A ih hlc hw i hi (by simpa using hi))
  | mutBorrow α p c ihp ihc =>
      intro A hlc hw
      simp only [Value.WellFormedL.mutBorrow_iff] at hw
      simp only [Value.LCv] at hlc
      simp only [Value.sanitize, LftVar.sanitize_of_LC hlc.1]
      exact .mutBorrow rfl rfl (ihp A hlc.2.1 hw.2.1) (ihc A hlc.2.2 hw.2.2)
  | shrBorrow α τ ih =>
      intro A hlc hw
      simp only [Value.WellFormedL.shrBorrow_iff] at hw
      simp only [Value.LCv] at hlc
      simp only [Value.sanitize, LftVar.sanitize_of_LC hlc.1]
      exact .shrBorrow rfl rfl (ih A hlc.2 hw)
  | mutLoan α τ ih =>
      intro A hlc hw
      simp only [Value.WellFormedL.mutLoan_iff] at hw
      simp only [Value.LCv] at hlc
      simp only [Value.sanitize, LftVar.sanitize_of_LC hlc.1]
      exact .mutLoan rfl rfl (ih A hlc.2 hw)
  | shrLoan α τ ih =>
      intro A hlc hw
      simp only [Value.WellFormedL.shrLoan_iff] at hw
      simp only [Value.LCv] at hlc
      simp only [Value.sanitize, LftVar.sanitize_of_LC hlc.1]
      exact .shrLoan rfl rfl (ih A hlc.2 hw)
  | resBorrow α p β f ihp ihf =>
      intro A hlc hw
      simp only [Value.WellFormedL.resBorrow_iff] at hw
      simp only [Value.LCv] at hlc
      simp only [Value.sanitize, LftVar.sanitize_of_LC hlc.1, LftVar.sanitize_of_LC hlc.2.2.1]
      exact .resBorrow rfl rfl (ihp A hlc.2.1 hw.2.1) (ihf A hlc.2.2.2 hw.2.2)
  | resLoan α p c β f ihp ihc ihf =>
      intro A hlc hw
      simp only [Value.WellFormedL.resLoan_iff] at hw
      simp only [Value.LCv] at hlc
      simp only [Value.sanitize, LftVar.sanitize_of_LC hlc.1, LftVar.sanitize_of_LC hlc.2.2.2.1]
      exact .resLoan rfl rfl (ihp A hlc.2.1 hw.2.2.1) (ihc A hlc.2.2.1 hw.2.2.2.1)
        (ihf A hlc.2.2.2.2 hw.2.2.2.2)
  | box τ ih =>
      intro A hlc hw
      simp only [Value.WellFormedL.box_iff] at hw
      simp only [Value.LCv] at hlc
      exact .box rfl (by simp only [Value.sanitize]) (ih A hlc hw)
  | adt T αs τs ih =>
      intro A hlc hw
      rw [Value.WellFormedL.adt_iff] at hw
      obtain ⟨⟨T_d, hd, _, _⟩, hws⟩ := hw
      simp only [Value.LCv] at hlc
      have hαs : αs.map (LftVar.sanitize A) = αs :=
        (List.map_congr_left (g := id) (fun α hα => LftVar.sanitize_of_LC (hlc.1 α hα))).trans
          (List.map_id _)
      simp only [Value.sanitize, hαs]
      exact .adt rfl rfl hd (by simp)
        (fun i hi => hlist τs A ih hlc.2 hws i hi (by simpa using hi))
  | cons T n τs υs _ ihυ =>
      intro A hlc hw
      rw [Value.WellFormedL.cons_iff] at hw
      simp only [Value.LCv] at hlc
      simp only [Value.sanitize]
      refine .cons rfl rfl (by simp) (fun i hi => ?_) (by simp)
        (fun i hi => hlist υs A ihυ hlc hw.2.2 i hi (by simpa using hi))
      simp only [List.getElem_map]
      exact Value.compat_sanitize hD (hw.1 _ (List.getElem_mem hi)) A
  | bot τ _ =>
      intro A _ hw
      simp only [Value.WellFormedL.bot_iff] at hw
      exact .bot rfl (by simp only [Value.sanitize]) (Value.compat_sanitize hD hw A)
  | fnPtr n C τs τ ihs ih =>
    -- TODO(fnptr): function-pointer case not yet ported to the open-binders rules.
    sorry
  | ifThenElse s τ₀ τ₁ ih₀ ih₁ =>
      intro A hlc hw
      simp only [Value.WellFormedL.ifThenElse_iff] at hw
      simp only [Value.LCv] at hlc
      exact .ifThenElse rfl (by simp only [Value.sanitize]) (ih₀ A hlc.1 hw.2.1)
        (ih₁ A hlc.2 hw.2.2)

/-! ### Contexts -/

open Classical in
/-- Killing more lifetimes is a weakening. -/
theorem Ctx.Le.killSet_subset (Γ : LftCtx) {K₁ K₂ : Finset Lifetime} (hK : K₁ ⊆ K₂) :
    Ctx.Le (Γ.killSet K₁) (Γ.killSet K₂) := by
  refine ⟨fun c hc => (LftLe.assum (Finset.mem_filter.mp hc).1).killSet_mono K₂,
    fun x hx => ?_⟩
  by_cases hl : x ∈ Γ.live
  · have hk : ∃ α ∈ K₁, LftLe Γ (some (.free x)) (some (.free α)) := by
      by_contra hn
      exact hx (Finset.mem_filter.mpr ⟨hl, hn⟩)
    obtain ⟨α, hα, hle⟩ := hk
    exact (LftDead.killSet_mem Γ (hK hα)).leDead (hle.killSet_mono K₂)
  · exact (LftDead.mem hl).killSet_mono K₂

/-- Sanitizing the constraints keeps their free–free pairs. -/
theorem LftCtx.extendPre_sanitize (Γ : LftCtx) (βs : List Lifetime)
    (C : List LftVarConstraint) :
    Γ.extendPre βs (LftVarConstraint.sanitize [] C) = Γ.extendPre βs C := by
  unfold LftCtx.extendPre
  dsimp only
  congr 1
  congr 3
  rw [LftVarConstraint.sanitize_eq_map, List.filterMap_map]
  refine List.filterMap_congr (fun c _ => ?_)
  rcases c with ⟨_ | ⟨a⟩ | ⟨d, i⟩, b⟩
  · simp
  · rcases b with _ | ⟨b⟩ | ⟨e, j⟩
    · simp
    · simp
    · simp [LftVar.sanitize]
  · simp [LftVar.sanitize]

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
theorem Value.allLifetimes_sanitize (τ : Value) :
    ∀ A, (τ.sanitize A).allLifetimes = τ.allLifetimes := by
  have hlist : ∀ (τs : List Value) (A : List Nat),
      (∀ τ ∈ τs, (τ.sanitize A).allLifetimes = τ.allLifetimes) →
      (τs.map (Value.sanitize A)).foldl (fun acc τ => acc ∪ τ.allLifetimes) ∅ =
        τs.foldl (fun acc τ => acc ∪ τ.allLifetimes) ∅ := by
    intro τs A ih
    rw [List.foldl_map]
    exact List.foldl_ext _ _ _ (fun acc τ hτ => by rw [ih τ hτ])
  induction τ using Value.induct with
  | lit => intro A; simp only [Value.sanitize]
  | var => intro A; simp only [Value.sanitize]
  | symbolic => intro A; simp only [Value.sanitize]
  | tuple vs ih =>
      intro A; simp only [Value.sanitize, Value.allLifetimes, hlist vs A (fun v hv => ih v hv A)]
  | mutBorrow α p q ihp ihq =>
      intro A
      simp only [Value.sanitize, Value.allLifetimes, ihp A, ihq A, LftVar.freeLifetimes_sanitize]
  | shrBorrow α v ih =>
      intro A; simp only [Value.sanitize, Value.allLifetimes, ih A, LftVar.freeLifetimes_sanitize]
  | mutLoan α v ih =>
      intro A; simp only [Value.sanitize, Value.allLifetimes, ih A, LftVar.freeLifetimes_sanitize]
  | shrLoan α v ih =>
      intro A; simp only [Value.sanitize, Value.allLifetimes, ih A, LftVar.freeLifetimes_sanitize]
  | resBorrow α p β f ihp ihf =>
      intro A
      simp only [Value.sanitize, Value.allLifetimes, ihp A, ihf A, LftVar.freeLifetimes_sanitize]
  | resLoan α p q β f ihp ihq ihf =>
      intro A
      simp only [Value.sanitize, Value.allLifetimes, ihp A, ihq A, ihf A,
        LftVar.freeLifetimes_sanitize]
  | box v ih => intro A; simp only [Value.sanitize, Value.allLifetimes, ih A]
  | adt T αs vs ih =>
      intro A
      simp only [Value.sanitize, Value.allLifetimes, hlist vs A (fun v hv => ih v hv A),
        List.flatMap_map, LftVar.toFree?_sanitize]
  | cons T n ts vs iht ihv =>
      intro A
      simp only [Value.sanitize, Value.allLifetimes, hlist ts A (fun v hv => iht v hv A),
        hlist vs A (fun v hv => ihv v hv A)]
  | bot v ih => intro A; simp only [Value.sanitize, Value.allLifetimes, ih A]
  | fnPtr n C τs τ ihs ih =>
      intro A
      simp only [Value.sanitize, Value.allLifetimes,
        hlist τs (n :: A) (fun v hv => ihs v hv (n :: A)), ih (n :: A),
        LftVarConstraint.lifetimes_sanitize]
  | ifThenElse s a b iha ihb =>
      intro A; simp only [Value.sanitize, Value.allLifetimes, iha A, ihb A]

/-- Opening a function pointer whose constraints mention `∅` instead of a
    dangling bound lifetime only kills more lifetimes. -/
theorem Ctx.Le.extend_sanitize (Γ : LftCtx) (βs : List Lifetime)
    (C : List LftVarConstraint) :
    Ctx.Le (Γ.extend βs C) (Γ.extend βs (LftVarConstraint.sanitize [] C)) := by
  rw [LftCtx.extend_eq_killSet, LftCtx.extend_eq_killSet]
  have hK : Γ.extendKilled βs C ⊆ Γ.extendKilled βs (LftVarConstraint.sanitize [] C) := by
    intro x hx
    rw [LftCtx.mem_extendKilled] at hx ⊢
    rw [LftCtx.extendPre_sanitize]
    obtain ⟨hl, c, hc, hs, hd⟩ := hx
    refine ⟨hl, ⟨LftVar.sanitize [] c.shorter, LftVar.sanitize [] c.longer⟩, ?_, ?_,
      hd.sanitize_nil⟩
    · rw [LftVarConstraint.sanitize_eq_map]
      exact List.mem_map_of_mem hc
    · simp only [hs, LftVar.sanitize_free]
  rw [LftCtx.extendPre_sanitize]
  exact Ctx.Le.killSet_subset _ hK

/-! ### Sanitizing preserves subtyping -/

/-- Compatibility survives sanitizing both sides. -/
theorem Compat.sanitize {D : DeclCtx} (hD : D.WellFormed) {Δ : TyVarCtx} {τ τ' : Value}
    (h : Compat D τ τ') (hw : τ.WellFormedL D Δ) :
    Compat D (τ.sanitize []) (τ'.sanitize []) :=
  (Value.compat_sanitize hD hw []).symm.trans
    (h.trans (Value.compat_sanitize hD ((Compat.wellFormedL_iff hD h).mp hw) []))

/-- `filterLe` commutes with sanitizing, up to dead lifetimes. -/
theorem LftSet.filterLe_sanitize {Γ : LftCtx} {μ : Option LftVar} {Α : LftSet} :
    ∀ β ∈ (LftSet.filterLe Γ μ Α).image (LftVar.sanitize []),
      β ∈ LftSet.filterLe Γ (LftVar.sanitize [] μ) (Α.image (LftVar.sanitize [])) ∨
        LftDead Γ β :=
  LftSet.filterLe_image (fun h => h.sanitize_nil)
    (fun γ b => LftVar.sanitize_nil_ne_bound (some (.free γ)) b)


set_option linter.unusedSimpArgs false in
/-- **Sanitizing preserves subtyping** between well-formed values.

    Every dangling bound lifetime becomes `∅`; the opened contexts of
    function-pointer rules only kill more lifetimes, and lifetime comparisons
    on a dangling bound lifetime only ever relate it to itself or to dead
    lifetimes. -/
theorem subtypeBlock_sanitize {D : DeclCtx} {Δ : TyVarCtx} (hD : D.WellFormed) :
    (∀ {Γ : LftCtx} {v₀ v₁ : Value} (h : SharedSubtype D Δ Γ v₀ v₁),
      (fun Γ v₀ v₁ _ => v₀.WellFormedL D Δ → v₁.WellFormedL D Δ →
        SharedSubtype D Δ Γ (v₀.sanitize []) (v₁.sanitize [])) Γ v₀ v₁ h) ∧
    (∀ {Γ : LftCtx} {Α : LftSet} {v₀ v₁ : Value} (h : Subtype D Δ Γ Α v₀ v₁),
      (fun Γ Α v₀ v₁ _ => v₀.WellFormedL D Δ → v₁.WellFormedL D Δ →
        Subtype D Δ Γ (Α.image (LftVar.sanitize [])) (v₀.sanitize []) (v₁.sanitize []))
        Γ Α v₀ v₁ h) ∧
    (∀ {Γ : LftCtx} {Α : LftSet} {inside : Bool} {v : Value}
      (h : Forgettable D Δ Γ Α inside v),
      (fun Γ Α inside v _ => v.WellFormedL D Δ →
        Forgettable D Δ Γ (Α.image (LftVar.sanitize [])) inside (v.sanitize []))
        Γ Α inside v h) := by
  refine ⟨@SharedSubtype.rec D Δ
      (fun Γ v₀ v₁ _ => v₀.WellFormedL D Δ → v₁.WellFormedL D Δ →
        SharedSubtype D Δ Γ (v₀.sanitize []) (v₁.sanitize []))
      (fun Γ p τ τ' _ => τ.WellFormedL D Δ → τ'.WellFormedL D Δ →
        SharedSubtypeV D Δ Γ p (τ.sanitize []) (τ'.sanitize []))
      (fun Γ Α v₀ v₁ _ => v₀.WellFormedL D Δ → v₁.WellFormedL D Δ →
        Subtype D Δ Γ (Α.image (LftVar.sanitize [])) (v₀.sanitize []) (v₁.sanitize []))
      (fun Γ p τ τ' _ => τ.WellFormedL D Δ → τ'.WellFormedL D Δ →
        SubtypeV D Δ Γ p (τ.sanitize []) (τ'.sanitize []))
      (fun Γ Α inside v _ => v.WellFormedL D Δ →
        Forgettable D Δ Γ (Α.image (LftVar.sanitize [])) inside (v.sanitize []))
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
      (fun Γ v₀ v₁ _ => v₀.WellFormedL D Δ → v₁.WellFormedL D Δ →
        SharedSubtype D Δ Γ (v₀.sanitize []) (v₁.sanitize []))
      (fun Γ p τ τ' _ => τ.WellFormedL D Δ → τ'.WellFormedL D Δ →
        SharedSubtypeV D Δ Γ p (τ.sanitize []) (τ'.sanitize []))
      (fun Γ Α v₀ v₁ _ => v₀.WellFormedL D Δ → v₁.WellFormedL D Δ →
        Subtype D Δ Γ (Α.image (LftVar.sanitize [])) (v₀.sanitize []) (v₁.sanitize []))
      (fun Γ p τ τ' _ => τ.WellFormedL D Δ → τ'.WellFormedL D Δ →
        SubtypeV D Δ Γ p (τ.sanitize []) (τ'.sanitize []))
      (fun Γ Α inside v _ => v.WellFormedL D Δ →
        Forgettable D Δ Γ (Α.image (LftVar.sanitize [])) inside (v.sanitize []))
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
      (fun Γ v₀ v₁ _ => v₀.WellFormedL D Δ → v₁.WellFormedL D Δ →
        SharedSubtype D Δ Γ (v₀.sanitize []) (v₁.sanitize []))
      (fun Γ p τ τ' _ => τ.WellFormedL D Δ → τ'.WellFormedL D Δ →
        SharedSubtypeV D Δ Γ p (τ.sanitize []) (τ'.sanitize []))
      (fun Γ Α v₀ v₁ _ => v₀.WellFormedL D Δ → v₁.WellFormedL D Δ →
        Subtype D Δ Γ (Α.image (LftVar.sanitize [])) (v₀.sanitize []) (v₁.sanitize []))
      (fun Γ p τ τ' _ => τ.WellFormedL D Δ → τ'.WellFormedL D Δ →
        SubtypeV D Δ Γ p (τ.sanitize []) (τ'.sanitize []))
      (fun Γ Α inside v _ => v.WellFormedL D Δ →
        Forgettable D Δ Γ (Α.image (LftVar.sanitize [])) inside (v.sanitize []))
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
      intros; rename_i he₀ he₁ h₀ h₁
      subst he₀; subst he₁
      simp only [Value.sanitize, Literal.Val.toType]
      exact .literalValue rfl rfl
  case symbolicElim =>
      intros; subst_vars
      simp only [Value.sanitize]
      exact .symbolicElim rfl rfl
  case symbolicSubtype =>
      intros; rename_i he₀ he₁ hs ih h₀ h₁
      subst he₀; subst he₁
      simp only [Value.sanitize]
      exact .symbolicSubtype rfl rfl
        (by simpa only [Value.sanitize] using
          ih (by simp only [Value.WellFormedL]) (by simp only [Value.WellFormedL]))
  case ifThenElse =>
      intros; rename_i he₀ he₁ hs₀ hs₁ ih₀ ih₁ h₀ h₁
      subst he₀; subst he₁
      simp only [Value.WellFormedL] at h₀ h₁
      simp only [Value.sanitize]
      exact .ifThenElse rfl rfl (ih₀ h₀.2.1 h₁.2.1) (ih₁ h₀.2.2 h₁.2.2)
  case fSymbolic =>
      intros; subst_vars
      simp only [Value.sanitize]
      exact .symbolic rfl
  case fIfThenElse =>
      intros; rename_i he hs₀ hs₁ ih₀ ih₁ h₀
      subst he
      simp only [Value.WellFormedL] at h₀
      simp only [Value.sanitize]
      exact .ifThenElse rfl (ih₀ h₀.2.1) (ih₁ h₀.2.2)
  case resLoan =>
      intros; rename_i he₀ he₁ hα hβ _ _ _ ihp ihc ihf h₀ h₁
      subst he₀; subst he₁
      simp only [Value.WellFormedL] at h₀ h₁
      obtain ⟨-, -, hp₀, hc₀, hf₀⟩ := h₀
      obtain ⟨-, -, hp₁, hc₁, hf₁⟩ := h₁
      simp only [Value.sanitize]
      have hp := ihp hp₁ hp₀
      rw [Finset.image_empty] at hp
      exact .resLoan rfl rfl hα.sanitize_nil hβ.sanitize_nil hp
        ((ihc hc₀ hc₁).change_alpha LftSet.filterLe_sanitize) (ihf hf₀ hf₁)
  case resBorrow =>
      intros; rename_i he₀ he₁ hα hβ _ _ ihp ihf h₀ h₁
      subst he₀; subst he₁
      simp only [Value.WellFormedL] at h₀ h₁
      obtain ⟨-, hp₀, hf₀⟩ := h₀
      obtain ⟨-, hp₁, hf₁⟩ := h₁
      simp only [Value.sanitize]
      have hf := ihf hf₁ hf₀
      rw [Finset.image_empty] at hf
      exact .resBorrow rfl rfl hα.sanitize_nil hβ.sanitize_nil
        ((ihp hp₀ hp₁).change_alpha LftSet.filterLe_sanitize) hf
  case resLoanActivate =>
      intros; rename_i he₀ he₁ hd hcf _ ih h₀ h₁
      subst he₀; subst he₁
      simp only [Value.WellFormedL] at h₀
      obtain ⟨hpc, -, hp₀, hc₀, -⟩ := h₀
      simp only [Value.sanitize]
      apply Subtype.resLoanActivate rfl rfl hd.sanitize_nil (Compat.sanitize hD hcf hc₀)
      simpa only [Value.sanitize, Finset.image_empty] using
        ih (by simp only [Value.WellFormedL]; exact ⟨hpc, hp₀, hc₀⟩)
  case resBorrowActivate =>
      intros; rename_i he₀ he₁ hd h₀ h₁
      subst he₀; subst he₁
      simp only [Value.sanitize]
      exact .resBorrowActivate rfl rfl hd.sanitize_nil
  case resLoanDeadRight =>
      intros; rename_i he₀ he₁ hd hpc hcf h₀ h₁
      subst he₀; subst he₁
      simp only [Value.WellFormedL] at h₁
      obtain ⟨-, -, hp₁, hc₁, -⟩ := h₁
      simp only [Value.sanitize]
      exact .resLoanDeadRight rfl rfl hd.sanitize_nil
        (Compat.sanitize hD hpc hp₁) (Compat.sanitize hD hcf hc₁)
  case resBorrowRight =>
      intros; rename_i he₀ he₁ _ _
      subst he₀; subst he₁
      simp only [Value.sanitize]
      exact .resBorrowRight rfl rfl
  case fResLoan =>
      intros; rename_i hv _ _ ihc ihf h₀
      subst hv
      simp only [Value.WellFormedL] at h₀
      obtain ⟨hpc, -, hp₀, hc₀, hf₀⟩ := h₀
      simp only [Value.sanitize]
      apply Forgettable.resLoan rfl
      · simpa only [Value.sanitize] using ihc (by simp only [Value.WellFormedL]; exact ⟨hpc, hp₀, hc₀⟩)
      · simpa only [Value.sanitize] using
          ihf (by simp only [Value.WellFormedL]; exact hf₀)
  case fResBorrow =>
      intros; rename_i hv _ ih h₀
      subst hv
      simp only [Value.WellFormedL] at h₀
      obtain ⟨hpf, hp₀, hf₀⟩ := h₀
      simp only [Value.sanitize]
      apply Forgettable.resBorrow rfl
      simpa only [Value.sanitize] using ih (by simp only [Value.WellFormedL]; exact ⟨hpf.symm, hf₀, hp₀⟩)
  case refl =>
      intros; rename_i he₀ _ _
      exact .refl (by rw [he₀])
  case transRule =>
      intros; rename_i hs₀ _ ih₀ ih₁ h₀ h₂
      have hm := (hs₀.wellFormedL_iff hD).mp h₀
      exact .transRule (ih₀ h₀ hm) (ih₁ hm h₂)
  case mutBorrow =>
      intros; rename_i hv₀ hv₁ hge _ _ ihp ihc h₀ h₁
      subst hv₀; subst hv₁
      simp only [Value.WellFormedL] at h₀ h₁
      simp only [Value.sanitize]
      have hsp := ihp h₁.2.1 h₀.2.1
      rw [Finset.image_empty] at hsp
      exact .mutBorrow rfl rfl hge.sanitize_nil hsp
        ((ihc h₀.2.2 h₁.2.2).change_alpha LftSet.filterLe_sanitize)
  case shrBorrow =>
      intros; rename_i hv₀ hv₁ hge _ ihs h₀ h₁
      subst hv₀; subst hv₁
      simp only [Value.WellFormedL] at h₀ h₁
      simp only [Value.sanitize]
      exact .shrBorrow rfl rfl hge.sanitize_nil (ihs h₀ h₁)
  case mutLoan =>
      intros; rename_i hv₀ hv₁ hle _ ih h₀ h₁
      subst hv₀; subst hv₁
      simp only [Value.WellFormedL] at h₀ h₁
      simp only [Value.sanitize]
      exact .mutLoan rfl rfl hle.sanitize_nil (ih h₀ h₁)
  case shrLoan =>
      intros; rename_i hv₀ hv₁ hle _ ih h₀ h₁
      subst hv₀; subst hv₁
      simp only [Value.WellFormedL] at h₀ h₁
      simp only [Value.sanitize]
      have hin := ih h₀ h₁
      rw [Finset.image_insert] at hin
      exact .shrLoan rfl rfl hle.sanitize_nil hin
  case shrLoanSubsumed =>
      intros; rename_i hv₀ hv₁ hmem hle _ ih h₀ h₁
      subst hv₀; subst hv₁
      simp only [Value.WellFormedL] at h₀
      simp only [Value.sanitize]
      exact .shrLoanSubsumed rfl rfl (Finset.mem_image_of_mem _ hmem)
        hle.sanitize_nil (ih h₀ h₁)
  case box =>
      intros; rename_i hv₀ hv₁ _ ih h₀ h₁
      subst hv₀; subst hv₁
      simp only [Value.WellFormedL] at h₀ h₁
      simp only [Value.sanitize]
      exact .box rfl rfl (ih h₀ h₁)
  case tuple =>
      intros; rename_i hv₀ hv₁ hlen _ ih h₀ h₁
      subst hv₀; subst hv₁
      simp only [Value.WellFormedL] at h₀ h₁
      simp only [Value.sanitize]
      refine .tuple rfl rfl (by simpa using hlen) (fun i hi => ?_)
      simp only [List.length_map] at hi
      simp only [List.getElem_map]
      exact ih i hi (h₀ _ (List.getElem_mem hi)) (h₁ _ (List.getElem_mem (hlen ▸ hi)))
  case bot =>
      intros; rename_i hv₀ hv₁ _ hcp ihf h₀ h₁
      subst hv₀; subst hv₁
      simp only [Value.WellFormedL] at h₁
      simp only [Value.sanitize]
      exact .bot rfl rfl (ihf h₀) (Compat.sanitize hD hcp h₁)
  case mutLoanDeadLeft =>
      intros; rename_i hv₀ hv₁ hdead _ ih h₀ h₁
      subst hv₀; subst hv₁
      simp only [Value.WellFormedL] at h₀
      simp only [Value.sanitize]
      exact .mutLoanDeadLeft rfl rfl hdead.sanitize_nil (ih h₀ h₁)
  case shrLoanDeadLeft =>
      intros; rename_i hv₀ hv₁ hdead _ ih h₀ h₁
      subst hv₀; subst hv₁
      simp only [Value.WellFormedL] at h₀
      simp only [Value.sanitize]
      exact .shrLoanDeadLeft rfl rfl hdead.sanitize_nil (ih h₀ h₁)
  case mutLoanRight =>
      intros; rename_i hv₀ hv₁ _ _ ihsub ihf h₀ h₁
      subst hv₀; subst hv₁
      simp only [Value.WellFormedL] at h₁
      simp only [Value.sanitize]
      refine .mutLoanRight rfl rfl ?_ (ihf h₀)
      rw [LftCtx.kill_sanitize_nil]
      exact ihsub h₀ h₁
  case mutLoanSame =>
      intros; rename_i hv₀ hv₁ _ ih h₀ h₁
      subst hv₀; subst hv₁
      simp only [Value.WellFormedL] at h₁
      simp only [Value.sanitize]
      exact .mutLoanSame rfl rfl (ih h₀ h₁)
  case shrLoanRight =>
      intros; rename_i hv₀ hv₁ _ ih h₀ h₁
      subst hv₀; subst hv₁
      simp only [Value.WellFormedL] at h₁
      simp only [Value.sanitize]
      have hin := ih h₀ h₁
      rw [Finset.image_insert] at hin
      exact .shrLoanRight rfl rfl hin
  case adt =>
      intros; rename_i hv₀ hv₁ hd hlenα hcomp hlenτ _ ih h₀ h₁
      subst hv₀; subst hv₁
      simp only [Value.WellFormedL] at h₀ h₁
      obtain ⟨_, h₀⟩ := h₀
      obtain ⟨_, h₁⟩ := h₁
      simp only [Value.sanitize]
      refine .adt rfl rfl hd (by simpa using hlenα) (fun i hi => ?_)
        (by simpa using hlenτ) (fun j hj => ?_)
      · simp only [List.length_map] at hi
        simp only [List.getElem_map]
        exact (hcomp i hi).sanitize_nil
      · simp only [List.length_map] at hj
        simp only [List.getElem_map]
        exact ih j hj (h₀ _ (List.getElem_mem hj)) (h₁ _ (List.getElem_mem (hlenτ ▸ hj)))
  case cons =>
      intros; rename_i hv₀ hv₁ hlenτ hcompat hlenυ _ ih h₀ h₁
      subst hv₀; subst hv₁
      simp only [Value.WellFormedL] at h₀ h₁
      obtain ⟨hτ₀, -, hυ₀⟩ := h₀
      obtain ⟨-, -, hυ₁⟩ := h₁
      simp only [Value.sanitize]
      refine .cons rfl rfl (by simpa using hlenτ) ?_
        (by simpa using hlenυ) (fun k hk => ?_)
      · intro j hj
        simp only [List.length_map] at hj
        simp only [List.getElem_map]
        exact Compat.sanitize hD (hcompat j hj) (hτ₀ _ (List.getElem_mem hj))
      · simp only [List.length_map] at hk
        simp only [List.getElem_map]
        exact ih k hk (hυ₀ _ (List.getElem_mem hk)) (hυ₁ _ (List.getElem_mem (hlenυ ▸ hk)))
  case consAdt =>
      intros; rename_i τf hv₀ hv₁ hd hlenα hlenτ hcompat hn hτf hlenυ _ ih h₀ h₁
      subst hv₀; subst hv₁
      have harity : ∀ τ ∈ τf, τ.WellFormedL D Δ := by
        rw [← hτf]
        intro τ hτ
        obtain ⟨k, hk, rfl⟩ := List.getElem_of_mem hτ
        exact TypeDecl.fieldTypes_wellFormedL hD hd h₁ k hk
      simp only [Value.WellFormedL] at h₀
      obtain ⟨hτ₀, -, hυ₀⟩ := h₀
      simp only [Value.sanitize]
      refine .consAdt rfl rfl hd (by simpa using hlenα) (by simpa using hlenτ)
        ?_ hn rfl ?_ ?_
      · intro j hj
        simp only [List.length_map] at hj
        simp only [List.getElem_map]
        exact Compat.sanitize hD (hcompat j hj) (hτ₀ _ (List.getElem_mem hj))
      · rw [← TypeDecl.sanitize_fieldTypes hD hd, hτf]
        simpa using hlenυ
      · intro k hk
        simp only [List.length_map] at hk
        simp only [← TypeDecl.sanitize_fieldTypes hD hd, hτf, List.getElem_map]
        exact ih k hk (hυ₀ _ (List.getElem_mem hk)) (harity _ (List.getElem_mem _))
  case adtStruct =>
      intros; rename_i τf hv₀ hv₁ hd hlenα hone hlenτ hcompat hτf hlenυ _ ih h₀ h₁
      subst hv₀; subst hv₁
      have harity : ∀ τ ∈ τf, τ.WellFormedL D Δ := by
        rw [← hτf]
        intro τ hτ
        obtain ⟨k, hk, rfl⟩ := List.getElem_of_mem hτ
        exact TypeDecl.fieldTypes_wellFormedL hD hd h₀ k hk
      simp only [Value.WellFormedL] at h₀ h₁
      obtain ⟨-, hτ₀⟩ := h₀
      obtain ⟨-, -, hυ₁⟩ := h₁
      simp only [Value.sanitize]
      refine .adtStruct rfl rfl hd (by simpa using hlenα) hone
        (by simpa using hlenτ) ?_ rfl ?_ ?_
      · intro j hj
        simp only [List.length_map] at hj
        simp only [List.getElem_map]
        exact Compat.sanitize hD (hcompat j hj) (hτ₀ _ (List.getElem_mem hj))
      · rw [← TypeDecl.sanitize_fieldTypes hD hd, hτf]
        simpa using hlenυ
      · intro k hk
        simp only [← TypeDecl.sanitize_fieldTypes hD hd, hτf,
          List.length_map] at hk
        simp only [← TypeDecl.sanitize_fieldTypes hD hd, hτf, List.getElem_map]
        exact ih k hk (harity _ (List.getElem_mem _)) (hυ₁ _ (List.getElem_mem (hlenυ ▸ hk)))
  case covariant =>
      intros; rename_i _ ih h₀ h₁
      have hs := ih h₀ h₁
      rw [Finset.image_empty] at hs
      exact .covariant hs
  case contravariant =>
      intros; rename_i _ ih h₀ h₁
      have hs := ih h₁ h₀
      rw [Finset.image_empty] at hs
      exact .contravariant hs
  case invariant =>
      intros; rename_i _ _ ih₀ ih₁ h₀ h₁
      have hs₀ := ih₀ h₀ h₁
      have hs₁ := ih₁ h₁ h₀
      rw [Finset.image_empty] at hs₀ hs₁
      exact .invariant hs₀ hs₁
  case fVar =>
      intros; rename_i hv htv h₀
      subst hv
      simp only [Value.sanitize]
      exact .var rfl htv
  case fBox =>
      intros; rename_i hv _ ih h₀
      subst hv
      simp only [Value.WellFormedL] at h₀
      simp only [Value.sanitize]
      exact .box rfl (ih h₀)
  case fTuple =>
      intros; rename_i hv _ ih h₀
      subst hv
      simp only [Value.WellFormedL] at h₀
      simp only [Value.sanitize]
      refine .tuple rfl (fun i hi => ?_)
      simp only [List.length_map] at hi
      simp only [List.getElem_map]
      exact ih i hi (h₀ _ (List.getElem_mem hi))
  case fLit =>
      intros; rename_i hv h₀
      subst hv
      simp only [Value.sanitize]
      exact .lit rfl
  case fMutBorrow =>
      intros; rename_i hv _ _ ihsub ihf h₀
      subst hv
      simp only [Value.WellFormedL] at h₀
      obtain ⟨-, hp₀, hc₀⟩ := h₀
      simp only [Value.sanitize]
      have hsub := ihsub hc₀ hp₀
      have hfc := ihf hc₀
      rw [Finset.image_empty] at hsub hfc
      refine .mutBorrow rfl ?_ hfc
      rw [LftCtx.kill_sanitize_nil]
      exact hsub
  case fShrBorrow =>
      intros; rename_i hv h₀
      subst hv
      simp only [Value.sanitize]
      exact .shrBorrow rfl
  case fMutLoan =>
      intros; rename_i hv _ hcond ih h₀
      subst hv
      simp only [Value.WellFormedL] at h₀
      simp only [Value.sanitize]
      exact .mutLoan rfl (ih h₀) (hcond.imp id (fun hd => hd.sanitize_nil))
  case fShrLoan =>
      intros; rename_i hv _ hcond ih h₀
      subst hv
      simp only [Value.WellFormedL] at h₀
      simp only [Value.sanitize]
      exact .shrLoan rfl (ih h₀) (hcond.imp id (fun hc => hc.imp
        (fun hd => hd.sanitize_nil)
        (fun ⟨γ, hγ, hle⟩ => ⟨_, Finset.mem_image_of_mem _ hγ, hle.sanitize_nil⟩)))
  case fAdt =>
      intros; rename_i hv hd hlenα hlenτ hlftE _ ih h₀
      subst hv
      simp only [Value.WellFormedL] at h₀
      obtain ⟨_, h₀⟩ := h₀
      simp only [Value.sanitize]
      refine .adt rfl hd (by simpa only [List.length_map] using hlenα)
        (by simpa only [List.length_map] using hlenτ) ?_
        (fun j hj hcj => ?_)
      · obtain ⟨T_dβ, hdβ, βs', hlenβ, hcompβ, hconsβ⟩ := hlftE
        refine ⟨T_dβ, hdβ, βs'.map (LftVar.sanitize []),
          by simpa only [List.length_map], fun i hi => ?_, fun c hc => ?_⟩
        · simp only [List.length_map] at hi
          simpa only [List.getElem_map] using (hcompβ i hi).sanitize_nil
        · have hle := (hconsβ c hc).sanitize_nil
          simpa only [TypeDecl.lftArg_map (f := LftVar.sanitize []) rfl] using hle
      · simp only [List.length_map] at hj
        simp only [List.getElem_map]
        have hfj := ih j hj hcj (h₀ _ (List.getElem_mem hj))
        rw [Finset.image_empty] at hfj
        exact hfj
  case fCons =>
      intros; rename_i hv hd hlenτ hn hlenυ _ ih h₀
      subst hv
      simp only [Value.WellFormedL] at h₀
      obtain ⟨-, -, h₀⟩ := h₀
      simp only [Value.sanitize]
      refine .cons rfl hd (by simpa only [List.length_map] using hlenτ) hn
        (by simpa only [List.length_map] using hlenυ) (fun k hk => ?_)
      simp only [List.length_map] at hk
      simp only [List.getElem_map]
      exact ih k hk (h₀ _ (List.getElem_mem hk))
  case fStruct =>
      intros; rename_i τf hv hd hlenα hlenτ hone hτf _ ih h₀
      subst hv; subst hτf
      have harity := TypeDecl.fieldTypes_wellFormedL (n := 0) hD hd h₀
      simp only [Value.sanitize]
      refine .struct rfl hd (by simpa only [List.length_map] using hlenα)
        (by simpa only [List.length_map] using hlenτ) hone
        (TypeDecl.sanitize_fieldTypes hD hd _ _ _).symm
        (fun k hk => ?_)
      simp only [List.length_map] at hk
      simp only [List.getElem_map]
      exact ih k hk (harity k hk)
  case fBot =>
      intros; rename_i hv h₀
      subst hv
      simp only [Value.sanitize]
      exact .bot rfl
  case fnPtr =>
      intro Γ Γ' Α w₀ w₁ n C C' τs τs' τ τ' βs hv₀ hv₁ hlen hfr hΓ' hsat hargs hret
        ihargs ihret h₀ h₁
      subst hv₀; subst hv₁; subst hΓ'
      have hβ : (βs.map some).length = n := by simpa only [List.length_map] using hfr.1
      obtain ⟨-, hτs₀, hτ₀⟩ := (Value.WellFormedL.fnPtr_iff_at hD βs hfr.1).mp h₀
      obtain ⟨-, hτs₁, hτ₁⟩ := (Value.WellFormedL.fnPtr_iff_at hD βs hfr.1).mp h₁
      have hsan : ∀ (C : List LftVarConstraint) (τs : List Value) (τ : Value),
          Value.fnPtr n (LftVarConstraint.sanitize [n] C) (τs.map (Value.sanitize [n]))
            (τ.sanitize [n]) = (Value.fnPtr n C τs τ).sanitize [] := fun _ _ _ => by
        simp only [Value.sanitize]
      simp only [Value.sanitize]
      refine .fnPtr (βs := βs) rfl rfl (by simpa only [List.length_map] using hlen) ?_ rfl ?_ ?_ ?_
      · rw [hsan, hsan, Value.allLifetimes_sanitize, Value.allLifetimes_sanitize]
        exact hfr
      · rw [← LftVarConstraint.sanitize_openBody hβ, ← LftVarConstraint.sanitize_openBody hβ]
        intro c hc
        rw [LftVarConstraint.sanitize_eq_map] at hc
        obtain ⟨c₀, hc₀, rfl⟩ := List.mem_map.mp hc
        exact ((Ctx.Le.extend_sanitize Γ βs _).lftLe (hsat c₀ hc₀)).sanitize_nil
      · intro k hk
        have hk' : k < τs.length := by simpa only [List.length_map] using hk
        have hk'' : k < τs'.length := hlen ▸ hk'
        simp only [List.getElem_map]
        rw [← LftVarConstraint.sanitize_openBody hβ, ← Value.sanitize_openBody hβ,
          ← Value.sanitize_openBody hβ]
        have hs := ihargs k hk' (hτs₁ _ (List.getElem_mem hk'')) (hτs₀ _ (List.getElem_mem hk'))
        rw [Finset.image_empty] at hs
        exact Subtype.mono (Ctx.Le.extend_sanitize Γ βs _) hs
      · rw [← LftVarConstraint.sanitize_openBody hβ, ← Value.sanitize_openBody hβ,
          ← Value.sanitize_openBody hβ]
        have hs := ihret hτ₀ hτ₁
        rw [Finset.image_empty] at hs
        exact Subtype.mono (Ctx.Le.extend_sanitize Γ βs _) hs
  case fFnPtr =>
      intros; rename_i hv h₀
      subst hv
      simp only [Value.sanitize]
      exact .fnPtr rfl
  case sLiteralValue =>
      intros; rename_i he₀ he₁ h₀ h₁
      subst he₀; subst he₁
      simp only [Value.sanitize, Literal.Val.toType]
      exact .literalValue rfl rfl
  case sSymbolicElim =>
      intros; subst_vars
      simp only [Value.sanitize]
      exact .symbolicElim rfl rfl
  case sSymbolicSubtype =>
      intros; rename_i he₀ he₁ hs ih h₀ h₁
      subst he₀; subst he₁
      simp only [Value.sanitize]
      exact .symbolicSubtype rfl rfl
        (by simpa only [Value.sanitize] using
          ih (by simp only [Value.WellFormedL]) (by simp only [Value.WellFormedL]))
  case sIfThenElse =>
      intros; rename_i he₀ he₁ hs₀ hs₁ ih₀ ih₁ h₀ h₁
      subst he₀; subst he₁
      simp only [Value.WellFormedL] at h₀ h₁
      simp only [Value.sanitize]
      exact .ifThenElse rfl rfl (ih₀ h₀.2.1 h₁.2.1) (ih₁ h₀.2.2 h₁.2.2)
  case sResLoan =>
      intros; rename_i he₀ he₁ hα hβ hp _ _ ihc ihf h₀ h₁
      subst he₀; subst he₁
      simp only [Value.WellFormedL] at h₀ h₁
      obtain ⟨-, -, hp₀, hc₀, hf₀⟩ := h₀
      obtain ⟨-, -, -, hc₁, hf₁⟩ := h₁
      simp only [Value.sanitize]
      exact .resLoan rfl rfl hα.sanitize_nil hβ.sanitize_nil (Compat.sanitize hD hp hp₀)
        (ihc hc₀ hc₁) (ihf hf₀ hf₁)
  case sResBorrow =>
      intros; rename_i he₀ he₁ hα hβ _ _ ihp ihf h₀ h₁
      subst he₀; subst he₁
      simp only [Value.WellFormedL] at h₀ h₁
      obtain ⟨-, hp₀, hf₀⟩ := h₀
      obtain ⟨-, hp₁, hf₁⟩ := h₁
      simp only [Value.sanitize]
      exact .resBorrow rfl rfl hα.sanitize_nil hβ.sanitize_nil (ihp hp₀ hp₁) (ihf hf₁ hf₀)
  case sResLoanActivate =>
      intros; rename_i he₀ he₁ hd hpc hcf h₀ h₁
      subst he₀; subst he₁
      simp only [Value.WellFormedL] at h₀
      obtain ⟨-, -, hp₀, hc₀, -⟩ := h₀
      simp only [Value.sanitize]
      exact .resLoanActivate rfl rfl hd.sanitize_nil
        (Compat.sanitize hD hpc hp₀) (Compat.sanitize hD hcf hc₀)
  case sResBorrowActivate =>
      intros; rename_i he₀ he₁ hd h₀ h₁
      subst he₀; subst he₁
      simp only [Value.sanitize]
      exact .resBorrowActivate rfl rfl hd.sanitize_nil
  case sResLoanDeadRight =>
      intros; rename_i he₀ he₁ hd hpc hcf h₀ h₁
      subst he₀; subst he₁
      simp only [Value.WellFormedL] at h₁
      obtain ⟨-, -, hp₁, hc₁, -⟩ := h₁
      simp only [Value.sanitize]
      exact .resLoanDeadRight rfl rfl hd.sanitize_nil
        (Compat.sanitize hD hpc hp₁) (Compat.sanitize hD hcf hc₁)
  case sResBorrowRight =>
      intros; rename_i he₀ he₁ _ _
      subst he₀; subst he₁
      simp only [Value.sanitize]
      exact .resBorrowRight rfl rfl
  case sRefl =>
      intros; rename_i heq _ _
      exact .refl (by rw [heq])
  case sTransRule =>
      intros; rename_i hs₀ _ ih₀ ih₁ h₀ h₂
      have hm := (hs₀.wellFormedL_iff hD).mp h₀
      exact .transRule (ih₀ h₀ hm) (ih₁ hm h₂)
  case sMutBorrow =>
      intros; rename_i hv₀ hv₁ hge _ _ ihp ih h₀ h₁
      subst hv₀; subst hv₁
      simp only [Value.WellFormedL] at h₀ h₁
      simp only [Value.sanitize]
      exact .mutBorrow rfl rfl hge.sanitize_nil (ihp h₁.2.1 h₀.2.1) (ih h₀.2.2 h₁.2.2)
  case sShrBorrow =>
      intros; rename_i hv₀ hv₁ hge _ ih h₀ h₁
      subst hv₀; subst hv₁
      simp only [Value.WellFormedL] at h₀ h₁
      simp only [Value.sanitize]
      exact .shrBorrow rfl rfl hge.sanitize_nil (ih h₀ h₁)
  case sMutLoan =>
      intros; rename_i hv₀ hv₁ hle _ ih h₀ h₁
      subst hv₀; subst hv₁
      simp only [Value.WellFormedL] at h₀ h₁
      simp only [Value.sanitize]
      exact .mutLoan rfl rfl hle.sanitize_nil (ih h₀ h₁)
  case sShrLoan =>
      intros; rename_i hv₀ hv₁ _ ih h₀ h₁
      subst hv₀; subst hv₁
      simp only [Value.WellFormedL] at h₀ h₁
      simp only [Value.sanitize]
      exact .shrLoan rfl rfl (ih h₀ h₁)
  case sBox =>
      intros; rename_i hv₀ hv₁ _ ih h₀ h₁
      subst hv₀; subst hv₁
      simp only [Value.WellFormedL] at h₀ h₁
      simp only [Value.sanitize]
      exact .box rfl rfl (ih h₀ h₁)
  case sTuple =>
      intros; rename_i hv₀ hv₁ hlen _ ih h₀ h₁
      subst hv₀; subst hv₁
      simp only [Value.WellFormedL] at h₀ h₁
      simp only [Value.sanitize]
      refine .tuple rfl rfl (by simpa using hlen) (fun i hi => ?_)
      simp only [List.length_map] at hi
      simp only [List.getElem_map]
      exact ih i hi (h₀ _ (List.getElem_mem hi)) (h₁ _ (List.getElem_mem (hlen ▸ hi)))
  case sBot =>
      intros; rename_i hv₀ hv₁ hcp h₀ h₁
      subst hv₀; subst hv₁
      simp only [Value.sanitize]
      exact .bot rfl rfl (Compat.sanitize hD hcp h₀)
  case sMutLoanDeadLeft =>
      intros; rename_i hv₀ hv₁ hdead _ ih h₀ h₁
      subst hv₀; subst hv₁
      simp only [Value.WellFormedL] at h₀
      simp only [Value.sanitize]
      exact .mutLoanDeadLeft rfl rfl hdead.sanitize_nil (ih h₀ h₁)
  case sShrLoanLeft =>
      intros; rename_i hv₀ hv₁ _ ih h₀ h₁
      subst hv₀; subst hv₁
      simp only [Value.WellFormedL] at h₀
      simp only [Value.sanitize]
      exact .shrLoanLeft rfl rfl (ih h₀ h₁)
  case sMutLoanRight =>
      intros; rename_i hv₀ hv₁ _ ih h₀ h₁
      subst hv₀; subst hv₁
      simp only [Value.WellFormedL] at h₁
      simp only [Value.sanitize]
      refine .mutLoanRight rfl rfl ?_
      rw [LftCtx.kill_sanitize_nil]
      exact ih h₀ h₁
  case sShrLoanRight =>
      intros; rename_i hv₀ hv₁ _ ih h₀ h₁
      subst hv₀; subst hv₁
      simp only [Value.WellFormedL] at h₁
      simp only [Value.sanitize]
      exact .shrLoanRight rfl rfl (ih h₀ h₁)
  case sAdt =>
      intros; rename_i hv₀ hv₁ hd hlenα hcomp hlenτ _ ih h₀ h₁
      subst hv₀; subst hv₁
      simp only [Value.WellFormedL] at h₀ h₁
      obtain ⟨_, h₀⟩ := h₀
      obtain ⟨_, h₁⟩ := h₁
      simp only [Value.sanitize]
      refine .adt rfl rfl hd (by simpa using hlenα) (fun i hi => ?_)
        (by simpa using hlenτ) (fun j hj => ?_)
      · simp only [List.length_map] at hi
        simp only [List.getElem_map]
        exact (hcomp i hi).sanitize_nil
      · simp only [List.length_map] at hj
        simp only [List.getElem_map]
        exact ih j hj (h₀ _ (List.getElem_mem hj)) (h₁ _ (List.getElem_mem (hlenτ ▸ hj)))
  case sCons =>
      intros; rename_i hv₀ hv₁ hlenτ hcompat hlenυ _ ih h₀ h₁
      subst hv₀; subst hv₁
      simp only [Value.WellFormedL] at h₀ h₁
      obtain ⟨hτ₀, -, hυ₀⟩ := h₀
      obtain ⟨-, -, hυ₁⟩ := h₁
      simp only [Value.sanitize]
      refine .cons rfl rfl (by simpa using hlenτ) ?_
        (by simpa using hlenυ) (fun k hk => ?_)
      · intro j hj
        simp only [List.length_map] at hj
        simp only [List.getElem_map]
        exact Compat.sanitize hD (hcompat j hj) (hτ₀ _ (List.getElem_mem hj))
      · simp only [List.length_map] at hk
        simp only [List.getElem_map]
        exact ih k hk (hυ₀ _ (List.getElem_mem hk)) (hυ₁ _ (List.getElem_mem (hlenυ ▸ hk)))
  case sConsAdt =>
      intros; rename_i τf hv₀ hv₁ hd hlenα hlenτ hcompat hn hτf hlenυ _ ih h₀ h₁
      subst hv₀; subst hv₁
      have harity : ∀ τ ∈ τf, τ.WellFormedL D Δ := by
        rw [← hτf]
        intro τ hτ
        obtain ⟨k, hk, rfl⟩ := List.getElem_of_mem hτ
        exact TypeDecl.fieldTypes_wellFormedL hD hd h₁ k hk
      simp only [Value.WellFormedL] at h₀
      obtain ⟨hτ₀, -, hυ₀⟩ := h₀
      simp only [Value.sanitize]
      refine .consAdt rfl rfl hd (by simpa using hlenα) (by simpa using hlenτ)
        ?_ hn rfl ?_ ?_
      · intro j hj
        simp only [List.length_map] at hj
        simp only [List.getElem_map]
        exact Compat.sanitize hD (hcompat j hj) (hτ₀ _ (List.getElem_mem hj))
      · rw [← TypeDecl.sanitize_fieldTypes hD hd, hτf]
        simpa using hlenυ
      · intro k hk
        simp only [List.length_map] at hk
        simp only [← TypeDecl.sanitize_fieldTypes hD hd, hτf, List.getElem_map]
        exact ih k hk (hυ₀ _ (List.getElem_mem hk)) (harity _ (List.getElem_mem _))
  case sAdtStruct =>
      intros; rename_i τf hv₀ hv₁ hd hlenα hone hlenτ hcompat hτf hlenυ _ ih h₀ h₁
      subst hv₀; subst hv₁
      have harity : ∀ τ ∈ τf, τ.WellFormedL D Δ := by
        rw [← hτf]
        intro τ hτ
        obtain ⟨k, hk, rfl⟩ := List.getElem_of_mem hτ
        exact TypeDecl.fieldTypes_wellFormedL hD hd h₀ k hk
      simp only [Value.WellFormedL] at h₀ h₁
      obtain ⟨-, hτ₀⟩ := h₀
      obtain ⟨-, -, hυ₁⟩ := h₁
      simp only [Value.sanitize]
      refine .adtStruct rfl rfl hd (by simpa using hlenα) hone
        (by simpa using hlenτ) ?_ rfl ?_ ?_
      · intro j hj
        simp only [List.length_map] at hj
        simp only [List.getElem_map]
        exact Compat.sanitize hD (hcompat j hj) (hτ₀ _ (List.getElem_mem hj))
      · rw [← TypeDecl.sanitize_fieldTypes hD hd, hτf]
        simpa using hlenυ
      · intro k hk
        simp only [← TypeDecl.sanitize_fieldTypes hD hd, hτf,
          List.length_map] at hk
        simp only [← TypeDecl.sanitize_fieldTypes hD hd, hτf, List.getElem_map]
        exact ih k hk (harity _ (List.getElem_mem _)) (hυ₁ _ (List.getElem_mem (hlenυ ▸ hk)))
  case sCovariant =>
      intros; rename_i _ ih h₀ h₁
      exact .covariant (ih h₀ h₁)
  case sContravariant =>
      intros; rename_i _ ih h₀ h₁
      exact .contravariant (ih h₁ h₀)
  case sInvariant =>
      intros; rename_i _ _ ih₀ ih₁ h₀ h₁
      exact .invariant (ih₀ h₀ h₁) (ih₁ h₁ h₀)
  case sFnPtr =>
      intro Γ Γ' w₀ w₁ n C C' τs τs' τ τ' βs hv₀ hv₁ hlen hfr hΓ' hsat hargs hret
        ihargs ihret h₀ h₁
      subst hv₀; subst hv₁; subst hΓ'
      have hβ : (βs.map some).length = n := by simpa only [List.length_map] using hfr.1
      obtain ⟨-, hτs₀, hτ₀⟩ := (Value.WellFormedL.fnPtr_iff_at hD βs hfr.1).mp h₀
      obtain ⟨-, hτs₁, hτ₁⟩ := (Value.WellFormedL.fnPtr_iff_at hD βs hfr.1).mp h₁
      have hsan : ∀ (C : List LftVarConstraint) (τs : List Value) (τ : Value),
          Value.fnPtr n (LftVarConstraint.sanitize [n] C) (τs.map (Value.sanitize [n]))
            (τ.sanitize [n]) = (Value.fnPtr n C τs τ).sanitize [] := fun _ _ _ => by
        simp only [Value.sanitize]
      simp only [Value.sanitize]
      refine .fnPtr (βs := βs) rfl rfl (by simpa only [List.length_map] using hlen) ?_ rfl ?_ ?_ ?_
      · rw [hsan, hsan, Value.allLifetimes_sanitize, Value.allLifetimes_sanitize]
        exact hfr
      · rw [← LftVarConstraint.sanitize_openBody hβ, ← LftVarConstraint.sanitize_openBody hβ]
        intro c hc
        rw [LftVarConstraint.sanitize_eq_map] at hc
        obtain ⟨c₀, hc₀, rfl⟩ := List.mem_map.mp hc
        exact ((Ctx.Le.extend_sanitize Γ βs _).lftLe (hsat c₀ hc₀)).sanitize_nil
      · intro k hk
        have hk' : k < τs.length := by simpa only [List.length_map] using hk
        have hk'' : k < τs'.length := hlen ▸ hk'
        simp only [List.getElem_map]
        rw [← LftVarConstraint.sanitize_openBody hβ, ← Value.sanitize_openBody hβ,
          ← Value.sanitize_openBody hβ]
        have hs := ihargs k hk' (hτs₁ _ (List.getElem_mem hk'')) (hτs₀ _ (List.getElem_mem hk'))
        exact SharedSubtype.mono (Ctx.Le.extend_sanitize Γ βs _) hs
      · rw [← LftVarConstraint.sanitize_openBody hβ, ← Value.sanitize_openBody hβ,
          ← Value.sanitize_openBody hβ]
        have hs := ihret hτ₀ hτ₁
        exact SharedSubtype.mono (Ctx.Le.extend_sanitize Γ βs _) hs

/-- Sanitizing leaves the loan index alive up to dead lifetimes. -/
theorem LftSet.image_sanitize_sub (Γ : LftCtx) (Α : LftSet) :
    ∀ β ∈ Α.image (LftVar.sanitize []), β ∈ Α ∨ LftDead Γ β := by
  intro β hβ
  obtain ⟨α, hα, rfl⟩ := Finset.mem_image.mp hβ
  rcases α with _ | ⟨α⟩ | b
  · exact Or.inl hα
  · exact Or.inl hα
  · rw [LftVar.sanitize_nil_bound]
    exact Or.inr .empty

/-- **Closing lemma (b).** A subtyping chain between two values closed
    outside their layout annotations can be routed through a closed middle
    value: the sanitized middle value. -/
theorem Subtype.closing {D : DeclCtx} (hD : D.WellFormed) {Δ : TyVarCtx} {Γ : LftCtx}
    {Α : LftSet} {τ₀ τ₁ τ₂ : Value}
    (h₀₁ : Subtype D Δ Γ Α τ₀ τ₁) (h₁₂ : Subtype D Δ Γ Α τ₁ τ₂)
    (hw₀ : τ₀.WellFormedL D Δ) (hc₀ : τ₀.LCv []) (hc₂ : τ₂.LCv []) :
    ∃ τ₁', τ₁'.ClosedIn [] ∧ Subtype D Δ Γ Α τ₀ τ₁' ∧ Subtype D Δ Γ Α τ₁' τ₂ := by
  have hw₁ := (h₀₁.wellFormedL_iff hD).mp hw₀
  have hw₂ := (h₁₂.wellFormedL_iff hD).mp hw₁
  have hs₀ := ((subtypeBlock_sanitize hD).2.1 h₀₁ hw₀ hw₁).change_alpha
    (LftSet.image_sanitize_sub Γ Α)
  have hs₁ := ((subtypeBlock_sanitize hD).2.1 h₁₂ hw₁ hw₂).change_alpha
    (LftSet.image_sanitize_sub Γ Α)
  have he₀ := (Value.layoutEquivalent_sanitize hD τ₀ [] hc₀ hw₀).subtypeRecV hD Δ Γ Α hc₀ hw₀
    ((Value.WellFormedL.sanitize_iff hD τ₀ []).mpr hw₀)
  have he₂ := (Value.layoutEquivalent_sanitize hD τ₂ [] hc₂ hw₂).subtypeRecV hD Δ Γ Α hc₂ hw₂
    ((Value.WellFormedL.sanitize_iff hD τ₂ []).mpr hw₂)
  exact ⟨τ₁.sanitize [], Value.closedIn_sanitize τ₁ [], .transRule he₀.1 hs₀, .transRule hs₁ he₂.2⟩

end BorrowCheck.BC

end
