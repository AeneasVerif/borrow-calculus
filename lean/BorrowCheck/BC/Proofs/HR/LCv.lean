/-
  BorrowCheck.BC.Proofs.HR.LCv — local closedness outside the layout
  annotations.

  `Value.LCv A τ` is `Value.Closed τ` without the bottom contents and the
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
  | .mutBorrow α τ_p τ_c => LftVar.ClosedIn A α ∧ Value.LCv A τ_p ∧ Value.LCv A τ_c
  | .shrBorrow α τ => LftVar.ClosedIn A α ∧ Value.LCv A τ
  | .mutLoan α τ => LftVar.ClosedIn A α ∧ Value.LCv A τ
  | .shrLoan α τ => LftVar.ClosedIn A α ∧ Value.LCv A τ
  | .resBorrow α τ_p β τ_f =>
      LftVar.ClosedIn A α ∧ Value.LCv A τ_p ∧ LftVar.ClosedIn A β ∧ Value.LCv A τ_f
  | .resLoan α τ_p τ_c β τ_f =>
      LftVar.ClosedIn A α ∧ Value.LCv A τ_p ∧ Value.LCv A τ_c ∧
        LftVar.ClosedIn A β ∧ Value.LCv A τ_f
  | .box τ => Value.LCv A τ
  | .adt _ αs τs => (∀ α ∈ αs, LftVar.ClosedIn A α) ∧ Values.LCv A τs
  | .cons _ _ _ υs => Values.LCv A υs
  | .bot _ => True
  | .fnPtr n C τs τ =>
      (∀ c ∈ C, LftVar.ClosedIn (n :: A) c.shorter ∧ LftVar.ClosedIn (n :: A) c.longer) ∧
        Values.LCv (n :: A) τs ∧ Value.LCv (n :: A) τ
  | .symbolic _ _ => True
  | .ifThenElse _ τ₀ τ₁ => Value.LCv A τ₀ ∧ Value.LCv A τ₁

/-- `Value.LCv`, pointwise. Proof-only. -/
def Values.LCv (A : List Nat) : List Value → Prop
  | [] => True
  | τ :: τs => Value.LCv A τ ∧ Values.LCv A τs
end

theorem Values.LCv_iff {τs : List Value} :
    Values.LCv A τs ↔ ∀ τ ∈ τs, Value.LCv A τ := by
  induction τs with
  | nil => simp [Values.LCv]
  | cons τ τs ih => simp [Values.LCv, ih]

/-- Local closedness implies local closedness outside the layout annotations. -/
theorem Value.ClosedIn.toLCvIn (τ : Value) : ∀ (A : List Nat), τ.ClosedIn A → τ.LCv A := by
  apply Value.rec
    (motive_1 := fun τ => ∀ (A : List Nat), τ.ClosedIn A → τ.LCv A)
    (motive_2 := fun τs => ∀ (A : List Nat), Values.ClosedIn A τs → Values.LCv A τs)
    (t := τ)
  case lit | var | symbolic | bot => intros; simp only [Value.LCv]
  case tuple =>
    intro τs ih A h
    simp only [Value.ClosedIn, Value.LCv] at h ⊢
    exact ih A h
  case mutBorrow =>
    intro α p q ihp ihq A h
    simp only [Value.ClosedIn, Value.LCv] at h ⊢
    exact ⟨h.1, ihp A h.2.1, ihq A h.2.2⟩
  case shrBorrow | mutLoan | shrLoan =>
    intros
    rename_i ih A h
    simp only [Value.ClosedIn, Value.LCv] at h ⊢
    exact ⟨h.1, ih A h.2⟩
  case box =>
    intro τ ih A h
    simp only [Value.ClosedIn, Value.LCv] at h ⊢
    exact ih A h
  case resBorrow =>
    intro α p β f ihp ihf A h
    simp only [Value.ClosedIn, Value.LCv] at h ⊢
    exact ⟨h.1, ihp A h.2.1, h.2.2.1, ihf A h.2.2.2⟩
  case resLoan =>
    intro α p q β f ihp ihq ihf A h
    simp only [Value.ClosedIn, Value.LCv] at h ⊢
    exact ⟨h.1, ihp A h.2.1, ihq A h.2.2.1, h.2.2.2.1, ihf A h.2.2.2.2⟩
  case adt =>
    intro T αs τs ih A h
    simp only [Value.ClosedIn, Value.LCv] at h ⊢
    exact ⟨h.1, ih A h.2⟩
  case cons =>
    intro T m τs υs _ ihυ A h
    simp only [Value.ClosedIn, Value.LCv] at h ⊢
    exact ihυ A h.2
  case fnPtr =>
    intro m C τs τ ihs ih A h
    simp only [Value.ClosedIn, Value.LCv] at h ⊢
    exact ⟨h.1, ihs (m :: A) h.2.1, ih (m :: A) h.2.2⟩
  case ifThenElse =>
    intro s τ₀ τ₁ ih₀ ih₁ A h
    simp only [Value.ClosedIn, Value.LCv] at h ⊢
    exact ⟨ih₀ A h.1, ih₁ A h.2⟩
  case nil => intros; trivial
  case cons =>
    intro τ τs ih ihs A h
    exact ⟨ih A h.1, ihs A h.2⟩

private theorem LftVar.closedIn_append' {α : Option LftVar} {A : List Nat}
    (B : List Nat) (h : LftVar.ClosedIn A α) : LftVar.ClosedIn (A ++ B) α := by
  rcases α with _ | (a | ⟨d, i⟩)
  · trivial
  · trivial
  · simp only [LftVar.ClosedIn] at h ⊢
    cases hd : A[d]? with
    | none => rw [hd] at h; exact h.elim
    | some m =>
        rw [hd] at h
        rw [List.getElem?_append_left (List.getElem?_eq_some_iff.mp hd).1, hd]
        exact h

/-- Local closedness outside the layout annotations is stable under adding outer
    binders. -/
theorem Value.LCv.append (B : List Nat) (τ : Value) :
    ∀ (A : List Nat), τ.LCv A → τ.LCv (A ++ B) := by
  apply Value.rec
    (motive_1 := fun τ => ∀ (A : List Nat), τ.LCv A → τ.LCv (A ++ B))
    (motive_2 := fun τs => ∀ (A : List Nat), Values.LCv A τs → Values.LCv (A ++ B) τs)
    (t := τ)
  case lit | var | symbolic | bot => intros; simp only [Value.LCv]
  case tuple =>
    intro τs ih A h
    simp only [Value.LCv] at h ⊢
    exact ih A h
  case mutBorrow =>
    intro α p q ihp ihq A h
    simp only [Value.LCv] at h ⊢
    exact ⟨LftVar.closedIn_append' B h.1, ihp A h.2.1, ihq A h.2.2⟩
  case shrBorrow | mutLoan | shrLoan =>
    intros
    rename_i ih A h
    simp only [Value.LCv] at h ⊢
    exact ⟨LftVar.closedIn_append' B h.1, ih A h.2⟩
  case box =>
    intro τ ih A h
    simp only [Value.LCv] at h ⊢
    exact ih A h
  case resBorrow =>
    intro α p β f ihp ihf A h
    simp only [Value.LCv] at h ⊢
    exact ⟨LftVar.closedIn_append' B h.1, ihp A h.2.1, LftVar.closedIn_append' B h.2.2.1,
      ihf A h.2.2.2⟩
  case resLoan =>
    intro α p q β f ihp ihq ihf A h
    simp only [Value.LCv] at h ⊢
    exact ⟨LftVar.closedIn_append' B h.1, ihp A h.2.1, ihq A h.2.2.1,
      LftVar.closedIn_append' B h.2.2.2.1, ihf A h.2.2.2.2⟩
  case adt =>
    intro T αs τs ih A h
    simp only [Value.LCv] at h ⊢
    exact ⟨fun a ha => LftVar.closedIn_append' B (h.1 a ha), ih A h.2⟩
  case cons =>
    intro T m τs υs _ ihυ A h
    simp only [Value.LCv] at h ⊢
    exact ihυ A h
  case fnPtr =>
    intro m C τs τ ihs ih A h
    simp only [Value.LCv] at h ⊢
    exact ⟨fun c hc => ⟨LftVar.closedIn_append' (A := m :: A) B (h.1 c hc).1,
      LftVar.closedIn_append' (A := m :: A) B (h.1 c hc).2⟩, ihs (m :: A) h.2.1, ih (m :: A) h.2.2⟩
  case ifThenElse =>
    intro s τ₀ τ₁ ih₀ ih₁ A h
    simp only [Value.LCv] at h ⊢
    exact ⟨ih₀ A h.1, ih₁ A h.2⟩
  case nil => intros; trivial
  case cons =>
    intro τ τs ih ihs A h
    exact ⟨ih A h.1, ihs A h.2⟩

/-- Local closedness implies local closedness outside the layout annotations. -/
theorem Value.ClosedIn.toLCv' (τ : Value) : ∀ (A : List Nat), τ.Closed → τ.LCv A := fun A h =>
  Value.LCv.append A τ [] (Value.ClosedIn.toLCvIn τ [] h)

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

/-- The converse of `Value.LCv_openLft`. -/
theorem Value.LCv_of_openLft {n : Nat} {βs : List (Option Lifetime)}
    (hβ : βs.length = n) (τ : Value) :
    ∀ (A : List Nat), (τ.openLft A.length βs).LCv A → τ.LCv (A ++ [n]) := by
  apply Value.rec
    (motive_1 := fun τ => ∀ (A : List Nat), (τ.openLft A.length βs).LCv A →
      τ.LCv (A ++ [n]))
    (motive_2 := fun τs => ∀ (A : List Nat),
      Values.LCv A (τs.map (Value.openLft A.length βs)) → Values.LCv (A ++ [n]) τs)
    (t := τ)
  case lit | var | symbolic | bot => intros; simp only [Value.LCv]
  case tuple =>
    intro τs ih A h
    simp only [Value.openLft, Value.LCv] at h ⊢
    exact ih A h
  case mutBorrow =>
    intro α p q ihp ihq A h
    simp only [Value.openLft, Value.LCv] at h ⊢
    exact ⟨LftVar.closedIn_of_openLft hβ h.1, ihp A h.2.1, ihq A h.2.2⟩
  case shrBorrow | mutLoan | shrLoan =>
    intros
    rename_i ih A h
    simp only [Value.openLft, Value.LCv] at h ⊢
    exact ⟨LftVar.closedIn_of_openLft hβ h.1, ih A h.2⟩
  case box =>
    intro τ ih A h
    simp only [Value.openLft, Value.LCv] at h ⊢
    exact ih A h
  case resBorrow =>
    intro α p β f ihp ihf A h
    simp only [Value.openLft, Value.LCv] at h ⊢
    exact ⟨LftVar.closedIn_of_openLft hβ h.1, ihp A h.2.1,
      LftVar.closedIn_of_openLft hβ h.2.2.1, ihf A h.2.2.2⟩
  case resLoan =>
    intro α p q β f ihp ihq ihf A h
    simp only [Value.openLft, Value.LCv] at h ⊢
    exact ⟨LftVar.closedIn_of_openLft hβ h.1, ihp A h.2.1, ihq A h.2.2.1,
      LftVar.closedIn_of_openLft hβ h.2.2.2.1, ihf A h.2.2.2.2⟩
  case adt =>
    intro T αs τs ih A h
    simp only [Value.openLft, Value.LCv] at h ⊢
    exact ⟨fun a ha => LftVar.closedIn_of_openLft hβ (h.1 _ (List.mem_map_of_mem ha)),
      ih A h.2⟩
  case cons =>
    intro T m τs υs _ ihυ A h
    simp only [Value.openLft, Value.LCv] at h ⊢
    exact ihυ A h
  case fnPtr =>
    intro m C τs τ ihs ih A h
    simp only [Value.openLft, Value.LCv, LftVarConstraint.openLft, List.forall_mem_map] at h ⊢
    exact ⟨fun c hc => ⟨LftVar.closedIn_of_openLft (A := m :: A) hβ (h.1 c hc).1,
      LftVar.closedIn_of_openLft (A := m :: A) hβ (h.1 c hc).2⟩,
      ihs (m :: A) h.2.1, ih (m :: A) h.2.2⟩
  case ifThenElse =>
    intro s τ₀ τ₁ ih₀ ih₁ A h
    simp only [Value.openLft, Value.LCv] at h ⊢
    exact ⟨ih₀ A h.1, ih₁ A h.2⟩
  case nil => intros; trivial
  case cons =>
    intro τ τs ih ihs A h
    exact ⟨ih A h.1, ihs A h.2⟩

theorem Values.allValid_iff {Γ : LftCtx} {τs : List Value} :
    Values.AllValidLifetimes Γ τs ↔ ∀ τ ∈ τs, τ.AllValidLifetimes Γ := by
  induction τs with
  | nil => simp [Values.AllValidLifetimes]
  | cons τ τs ih => simp [Values.AllValidLifetimes, ih]

theorem Values.allLive_iff {Γ : LftCtx} {τs : List Value} :
    Values.AllLiveLifetimes Γ τs ↔ ∀ τ ∈ τs, τ.AllLiveLifetimes Γ := by
  induction τs with
  | nil => simp [Values.AllLiveLifetimes]
  | cons τ τs ih => simp [Values.AllLiveLifetimes, ih]

/-- `Γ ⊢ valid(τ)` makes `τ` closed outside the layout annotations. -/
theorem Value.AllValidLifetimes.toLCv {Γ : LftCtx} :
    (τ : Value) → τ.AllValidLifetimes Γ → τ.LCv []
  | .lit _, _ => by simp only [Value.LCv]
  | .var _, _ => by simp only [Value.LCv]
  | .symbolic _ _, _ => by simp only [Value.LCv]
  | .bot _, _ => by simp only [Value.LCv]
  | .tuple τs, h => by
      rw [Value.AllValidLifetimes, Values.allValid_iff] at h
      simp only [Value.LCv, Values.LCv_iff]
      exact fun τ hτ => Value.AllValidLifetimes.toLCv τ (h τ hτ)
  | .mutBorrow α τ_p τ_c, h => by
      rw [Value.AllValidLifetimes] at h
      exact ⟨LftLiveOpt.closedIn h.1, Value.AllValidLifetimes.toLCv τ_p h.2.1,
        Value.AllValidLifetimes.toLCv τ_c h.2.2⟩
  | .shrBorrow α τ, h => by
      rw [Value.AllValidLifetimes] at h
      exact ⟨LftLiveOpt.closedIn h.1, Value.AllValidLifetimes.toLCv τ h.2⟩
  | .mutLoan α τ, h => by
      rw [Value.AllValidLifetimes] at h
      exact ⟨LftLiveOpt.closedIn h.1, Value.AllValidLifetimes.toLCv τ h.2⟩
  | .shrLoan α τ, h => by
      rw [Value.AllValidLifetimes] at h
      exact ⟨LftLiveOpt.closedIn h.1, Value.AllValidLifetimes.toLCv τ h.2⟩
  | .resBorrow α τ_p β τ_f, h => by
      rw [Value.AllValidLifetimes] at h
      exact ⟨LftLiveOpt.closedIn h.1, Value.AllValidLifetimes.toLCv τ_p h.2.2.1,
        LftLiveOpt.closedIn h.2.1, Value.AllValidLifetimes.toLCv τ_f h.2.2.2⟩
  | .resLoan α τ_p τ_c β τ_f, h => by
      rw [Value.AllValidLifetimes] at h
      exact ⟨LftLiveOpt.closedIn h.1, Value.AllValidLifetimes.toLCv τ_p h.2.2.1,
        Value.AllValidLifetimes.toLCv τ_c h.2.2.2.1, LftLiveOpt.closedIn h.2.1,
        Value.AllValidLifetimes.toLCv τ_f h.2.2.2.2⟩
  | .box τ, h => by
      rw [Value.AllValidLifetimes] at h
      exact Value.AllValidLifetimes.toLCv τ h
  | .adt T αs τs, h => by
      rw [Value.AllValidLifetimes, Values.allValid_iff] at h
      simp only [Value.LCv, Values.LCv_iff]
      exact ⟨fun α hα => LftLiveOpt.closedIn (h.1 α hα),
        fun τ hτ => Value.AllValidLifetimes.toLCv τ (h.2 τ hτ)⟩
  | .cons T m τs υs, h => by
      rw [Value.AllValidLifetimes, Values.allValid_iff] at h
      simp only [Value.LCv, Values.LCv_iff]
      exact fun υ hυ => Value.AllValidLifetimes.toLCv υ (h υ hυ)
  | .ifThenElse _ τ₀ τ₁, h => by
      rw [Value.AllValidLifetimes] at h
      exact ⟨Value.AllValidLifetimes.toLCv τ₀ h.1, Value.AllValidLifetimes.toLCv τ₁ h.2⟩
  | .fnPtr n C τs τ, h => by
      rw [Value.AllValidLifetimes] at h
      obtain ⟨βs, ⟨hlen, -, -⟩, hC, hτs, hτ⟩ := h
      rw [Values.allValid_iff] at hτs
      have hlen' : (βs.map some).length = n := by simp [hlen]
      simp only [LftVarConstraint.AllValid, LftVarConstraint.openBody,
        LftVarConstraint.openLft, List.forall_mem_map] at hC
      refine ⟨fun c hc => ⟨LftVar.closedIn_of_openLft hlen'
          (LftLiveOpt.closedIn (hC c hc).1),
        LftVar.closedIn_of_openLft hlen' (LftLiveOpt.closedIn (hC c hc).2)⟩,
        ?_, Value.LCv_of_openLft hlen' τ []
          (Value.AllValidLifetimes.toLCv (τ.openBody (βs.map some)) hτ)⟩
      rw [Values.LCv_iff]
      intro τ' hτ'
      exact Value.LCv_of_openLft hlen' τ' []
        (Value.AllValidLifetimes.toLCv (τ'.openBody (βs.map some))
          (hτs _ (List.mem_map_of_mem hτ')))
  termination_by τ => τ.size
  decreasing_by value_size_decreasing

theorem Value.ClosedIn.toLCv {τ : Value} (h : τ.Closed) : τ.LCv A :=
  Value.ClosedIn.toLCv' τ A h

/-- The lifetime arguments of an ADT closed outside its layout annotations are
    locally closed. -/
theorem Value.LCv.adt_lft {T : String} {αs : List (Option LftVar)}
    {τs : List Value} (h : (Value.adt T αs τs).LCv A) : ∀ α ∈ αs, LftVar.ClosedIn A α := by
  simp only [Value.LCv] at h
  exact h.1

end BorrowCheck.BC

end
