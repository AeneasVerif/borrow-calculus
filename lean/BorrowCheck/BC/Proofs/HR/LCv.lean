/-
  BorrowCheck.BC.Proofs.HR.LCv — local closedness outside the layout
  annotations.

  `Value.LCv A τ` is `Value.LC A τ` without the bottom contents and the
  constructor layout arguments, which no lifetime judgement inspects. It is what
  `Γ ⊢ valid(τ)` guarantees about bound lifetimes
  (`Value.AllValidLifetimes.toLCv`), and what the structural reflexivity of
  layout-equivalent types needs (`Value.LayoutEquivalent.subtypeRec`).
-/
module

public import BorrowCheck.BC.Proofs.HR.Ctx
public import BorrowCheck.BC.Proofs.Binders

@[expose] public section

namespace BorrowCheck.BC

mutual
/-- `lc(A, τ)` outside the layout annotations: bottom contents and constructor
    layout arguments are not inspected. Proof-only. -/
def Value.LCv (A : List Nat) : Value → Prop
  | .lit _ => True
  | .var _ => True
  | .tuple τs => Values.LCv A τs
  | .mutBorrow α τ_p τ_c => LftVar.LC A α ∧ Value.LCv A τ_p ∧ Value.LCv A τ_c
  | .shrBorrow α τ => LftVar.LC A α ∧ Value.LCv A τ
  | .mutLoan α τ => LftVar.LC A α ∧ Value.LCv A τ
  | .shrLoan α τ => LftVar.LC A α ∧ Value.LCv A τ
  | .resBorrow α τ_p β τ_f =>
      LftVar.LC A α ∧ Value.LCv A τ_p ∧ LftVar.LC A β ∧ Value.LCv A τ_f
  | .resLoan α τ_p τ_c β τ_f =>
      LftVar.LC A α ∧ Value.LCv A τ_p ∧ Value.LCv A τ_c ∧
        LftVar.LC A β ∧ Value.LCv A τ_f
  | .box τ => Value.LCv A τ
  | .adt _ αs τs => (∀ α ∈ αs, LftVar.LC A α) ∧ Values.LCv A τs
  | .cons _ _ _ υs => Values.LCv A υs
  | .bot _ => True
  | .fnPtr n C τs τ =>
      (∀ c ∈ C, LftVar.LC (n :: A) c.shorter ∧ LftVar.LC (n :: A) c.longer) ∧
        Values.LCv (n :: A) τs ∧ Value.LCv (n :: A) τ
  | .symbolic _ _ => True
  | .ifThenElse _ τ₀ τ₁ => Value.LCv A τ₀ ∧ Value.LCv A τ₁

/-- `Value.LCv`, pointwise. Proof-only. -/
def Values.LCv (A : List Nat) : List Value → Prop
  | [] => True
  | τ :: τs => Value.LCv A τ ∧ Values.LCv A τs
end

theorem Values.LCv_iff {A : List Nat} {τs : List Value} :
    Values.LCv A τs ↔ ∀ τ ∈ τs, Value.LCv A τ := by
  induction τs with
  | nil => simp [Values.LCv]
  | cons τ τs ih => simp [Values.LCv, ih]

/-- Local closedness implies local closedness outside the layout annotations. -/
theorem Value.LC.toLCv' (τ : Value) : ∀ (A : List Nat), τ.LC A → τ.LCv A := by
  apply Value.rec
    (motive_1 := fun τ => ∀ (A : List Nat), τ.LC A → τ.LCv A)
    (motive_2 := fun τs => ∀ (A : List Nat), Values.LC A τs → Values.LCv A τs)
    (t := τ)
  case lit | var | symbolic | bot => intros; simp only [Value.LCv]
  case tuple =>
    intro τs ih A h
    simp only [Value.LC, Value.LCv] at h ⊢
    exact ih A h
  case mutBorrow =>
    intro α p q ihp ihq A h
    simp only [Value.LC, Value.LCv] at h ⊢
    exact ⟨h.1, ihp A h.2.1, ihq A h.2.2⟩
  case shrBorrow | mutLoan | shrLoan =>
    intros
    rename_i ih A h
    simp only [Value.LC, Value.LCv] at h ⊢
    exact ⟨h.1, ih A h.2⟩
  case box =>
    intro τ ih A h
    simp only [Value.LC, Value.LCv] at h ⊢
    exact ih A h
  case resBorrow =>
    intro α p β f ihp ihf A h
    simp only [Value.LC, Value.LCv] at h ⊢
    exact ⟨h.1, ihp A h.2.1, h.2.2.1, ihf A h.2.2.2⟩
  case resLoan =>
    intro α p q β f ihp ihq ihf A h
    simp only [Value.LC, Value.LCv] at h ⊢
    exact ⟨h.1, ihp A h.2.1, ihq A h.2.2.1, h.2.2.2.1, ihf A h.2.2.2.2⟩
  case adt =>
    intro T αs τs ih A h
    simp only [Value.LC, Value.LCv] at h ⊢
    exact ⟨h.1, ih A h.2⟩
  case cons =>
    intro T m τs υs _ ihυ A h
    simp only [Value.LC, Value.LCv] at h ⊢
    exact ihυ A h.2
  case fnPtr =>
    intro m C τs τ ihs ih A h
    simp only [Value.LC, Value.LCv] at h ⊢
    exact ⟨h.1, ihs (m :: A) h.2.1, ih (m :: A) h.2.2⟩
  case ifThenElse =>
    intro s τ₀ τ₁ ih₀ ih₁ A h
    simp only [Value.LC, Value.LCv] at h ⊢
    exact ⟨ih₀ A h.1, ih₁ A h.2⟩
  case nil => intros; trivial
  case cons =>
    intro τ τs ih ihs A h
    exact ⟨ih A h.1, ihs A h.2⟩

/-- `Value.LC_openLft` outside the layout annotations. -/
theorem Value.LCv_openLft {n : Nat} {βs : List (Option Lifetime)}
    (hβ : βs.length = n) (τ : Value) :
    ∀ (A : List Nat), τ.LCv (A ++ [n]) → (τ.openLft A.length βs).LCv A := by
  apply Value.rec
    (motive_1 := fun τ => ∀ (A : List Nat), τ.LCv (A ++ [n]) →
      (τ.openLft A.length βs).LCv A)
    (motive_2 := fun τs => ∀ (A : List Nat), Values.LCv (A ++ [n]) τs →
      Values.LCv A (τs.map (Value.openLft A.length βs)))
    (t := τ)
  case lit | var | symbolic | bot => intros; simp only [Value.openLft, Value.LCv]
  case tuple =>
    intro τs ih A h
    simp only [Value.openLft, Value.LCv] at h ⊢
    exact ih A h
  case mutBorrow =>
    intro α p q ihp ihq A h
    simp only [Value.openLft, Value.LCv] at h ⊢
    exact ⟨LftVar.LC_openLft hβ h.1, ihp A h.2.1, ihq A h.2.2⟩
  case shrBorrow | mutLoan | shrLoan =>
    intros
    rename_i ih A h
    simp only [Value.openLft, Value.LCv] at h ⊢
    exact ⟨LftVar.LC_openLft hβ h.1, ih A h.2⟩
  case box =>
    intro τ ih A h
    simp only [Value.openLft, Value.LCv] at h ⊢
    exact ih A h
  case resBorrow =>
    intro α p β f ihp ihf A h
    simp only [Value.openLft, Value.LCv] at h ⊢
    exact ⟨LftVar.LC_openLft hβ h.1, ihp A h.2.1, LftVar.LC_openLft hβ h.2.2.1,
      ihf A h.2.2.2⟩
  case resLoan =>
    intro α p q β f ihp ihq ihf A h
    simp only [Value.openLft, Value.LCv] at h ⊢
    exact ⟨LftVar.LC_openLft hβ h.1, ihp A h.2.1, ihq A h.2.2.1,
      LftVar.LC_openLft hβ h.2.2.2.1, ihf A h.2.2.2.2⟩
  case adt =>
    intro T αs τs ih A h
    simp only [Value.openLft, Value.LCv] at h ⊢
    refine ⟨fun a ha => ?_, ih A h.2⟩
    obtain ⟨a₀, ha₀, rfl⟩ := List.mem_map.mp ha
    exact LftVar.LC_openLft hβ (h.1 a₀ ha₀)
  case cons =>
    intro T m τs υs _ ihυ A h
    simp only [Value.openLft, Value.LCv] at h ⊢
    exact ihυ A h
  case fnPtr =>
    intro m C τs τ ihs ih A h
    simp only [Value.openLft, Value.LCv] at h ⊢
    refine ⟨fun c hc => ?_, ihs (m :: A) h.2.1, ih (m :: A) h.2.2⟩
    simp only [LftVarConstraint.openLft, List.mem_map] at hc
    obtain ⟨c₀, hc₀, rfl⟩ := hc
    exact ⟨LftVar.LC_openLft (A := m :: A) hβ (h.1 c₀ hc₀).1,
      LftVar.LC_openLft (A := m :: A) hβ (h.1 c₀ hc₀).2⟩
  case ifThenElse =>
    intro s τ₀ τ₁ ih₀ ih₁ A h
    simp only [Value.openLft, Value.LCv] at h ⊢
    exact ⟨ih₀ A h.1, ih₁ A h.2⟩
  case nil => intros; trivial
  case cons =>
    intro τ τs ih ihs A h
    exact ⟨ih A h.1, ihs A h.2⟩

/-- Opening the body of a function pointer closes it outside the layout
    annotations. -/
theorem Value.LCv_openBody {n : Nat} {βs : List (Option Lifetime)}
    (hβ : βs.length = n) {τ : Value} (h : τ.LCv [n]) : (τ.openBody βs).LCv [] :=
  Value.LCv_openLft hβ τ [] h

/-- A valid or bound lifetime refers to an enclosing binder. -/
theorem LftValidOrBound.toLC {Γ : LftCtx} {A : List Nat} :
    ∀ {α : Option LftVar}, LftValidOrBound Γ α A → LftVar.LC A α
  | none, _ => trivial
  | some (.free _), _ => trivial
  | some (.bound _), h => h

/-- `Γ ⊢ valid(τ)` makes `τ` locally closed outside the layout annotations. -/
theorem Value.AllValidLifetimes.toLCv' {Γ : LftCtx} (τ : Value) :
    ∀ (A : List Nat), τ.AllValidLifetimes Γ A → τ.LCv A := by
  apply Value.rec
    (motive_1 := fun τ => ∀ (A : List Nat), τ.AllValidLifetimes Γ A → τ.LCv A)
    (motive_2 := fun τs => ∀ (A : List Nat), Values.AllValidLifetimes Γ τs A →
      Values.LCv A τs)
    (t := τ)
  case lit | var | symbolic | bot => intros; simp only [Value.LCv]
  case tuple =>
    intro τs ih A h
    simp only [Value.AllValidLifetimes, Value.LCv] at h ⊢
    exact ih A h
  case mutBorrow =>
    intro α p q ihp ihq A h
    simp only [Value.AllValidLifetimes, Value.LCv] at h ⊢
    exact ⟨h.1.toLC, ihp A h.2.1, ihq A h.2.2⟩
  case shrBorrow | mutLoan | shrLoan =>
    intros
    rename_i ih A h
    simp only [Value.AllValidLifetimes, Value.LCv] at h ⊢
    exact ⟨h.1.toLC, ih A h.2⟩
  case box =>
    intro τ ih A h
    simp only [Value.AllValidLifetimes, Value.LCv] at h ⊢
    exact ih A h
  case resBorrow =>
    intro α p β f ihp ihf A h
    simp only [Value.AllValidLifetimes, Value.LCv] at h ⊢
    exact ⟨h.1.toLC, ihp A h.2.2.1, h.2.1.toLC, ihf A h.2.2.2⟩
  case resLoan =>
    intro α p q β f ihp ihq ihf A h
    simp only [Value.AllValidLifetimes, Value.LCv] at h ⊢
    exact ⟨h.1.toLC, ihp A h.2.2.1, ihq A h.2.2.2.1, h.2.1.toLC, ihf A h.2.2.2.2⟩
  case adt =>
    intro T αs τs ih A h
    simp only [Value.AllValidLifetimes, Value.LCv] at h ⊢
    exact ⟨fun a ha => (h.1 a ha).toLC, ih A h.2⟩
  case cons =>
    intro T m τs υs _ ihυ A h
    simp only [Value.AllValidLifetimes, Value.LCv] at h ⊢
    exact ihυ A h
  case fnPtr =>
    intro m C τs τ ihs ih A h
    simp only [Value.AllValidLifetimes, Value.LCv] at h ⊢
    exact ⟨h.2.1, ihs (m :: A) h.2.2.1, ih (m :: A) h.2.2.2⟩
  case ifThenElse =>
    intro s τ₀ τ₁ ih₀ ih₁ A h
    simp only [Value.AllValidLifetimes, Value.LCv] at h ⊢
    exact ⟨ih₀ A h.1, ih₁ A h.2⟩
  case nil => intros; trivial
  case cons =>
    intro τ τs ih ihs A h
    simp only [Values.AllValidLifetimes] at h
    exact ⟨ih A h.1, ihs A h.2⟩

theorem Value.LC.toLCv {τ : Value} {A : List Nat} (h : τ.LC A) : τ.LCv A :=
  Value.LC.toLCv' τ A h

theorem Value.AllValidLifetimes.toLCv {Γ : LftCtx} {τ : Value} {A : List Nat}
    (h : τ.AllValidLifetimes Γ A) : τ.LCv A :=
  Value.AllValidLifetimes.toLCv' τ A h

/-- The lifetime arguments of an ADT closed outside its layout annotations are
    locally closed. -/
theorem Value.LCv.adt_lft {A : List Nat} {T : String} {αs : List (Option LftVar)}
    {τs : List Value} (h : (Value.adt T αs τs).LCv A) : ∀ α ∈ αs, LftVar.LC A α := by
  simp only [Value.LCv] at h
  exact h.1

end BorrowCheck.BC

end
