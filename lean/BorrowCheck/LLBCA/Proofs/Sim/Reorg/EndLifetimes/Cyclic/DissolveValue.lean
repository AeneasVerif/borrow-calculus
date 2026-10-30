module

public import BorrowCheck.LLBCA.Proofs.Sim.Reorg.EndLifetimes.Preservation.Preserve

@[expose] public section

/-!
# `Value.dissolveAt` — the rewriting performed by `ReorgEnd-CyclicMutableBorrow`

`Value.dissolveAt ℓ₀ v_f` is the *total* rewriting the cycle-dissolution step
performs on values: the cyclic mutable loan named `ℓ₀` becomes the restored
value `v_f` (wrapped in a fake mutable loan when the loan was visible), the
cyclic mutable borrow named `ℓ₀` becomes the dead mutable borrow the rule
writes, and everywhere else the rewriting is the structural identity.

Unlike `Value.SharedTransform`, which relates two *arbitrary* values, this is a
function; that is what lets the dissolve's shared layer invert it at every
constructor `PlaceEval` acts on.

**Application order.**  Always apply `Value.dissolveAt ℓ₀ v_f v` explicitly.
Dot notation `v.dissolveAt ℓ₀ v_f` inserts `v` at `v_f`, the first explicit
`Value`-typed argument, and structural recursion then fails.
-/

namespace BorrowCheck.LLBCA

open BorrowCheck.BC (LftCtx)

variable {D : BC.DeclCtx} {Δ : TyVarCtx}

/-! ## 1 — the rewriting function -/

mutual
/-- The value rewriting of `ReorgEnd-CyclicMutableBorrow`, at the loan
    identifier `ℓ₀`, with `v_f` the restored value written back at the loan. -/
noncomputable def Value.dissolveAt (ℓ₀ : LoanId) (v_f : Value) : Value → Value
  | .lit q l => .lit q l
  | .fnPtr f τs τ_fn τ_fn_0 => .fnPtr f τs τ_fn τ_fn_0
  | .resLoan res ℓ a₀ α p c vis b₀ β f ts =>
      .resLoan res ℓ a₀ α p (Value.dissolveAt ℓ₀ v_f c) vis b₀ β f ts
  | .resBorrow res_b ℓ a₀ α p ts b₀ β f₀ f => .resBorrow res_b ℓ a₀ α p ts b₀ β f₀ f
  | .activatedResLoan α p c β f v ηs =>
      .activatedResLoan α p c β f (Value.dissolveAt ℓ₀ v_f v) ηs
  | .activatedResBorrow α p β f v =>
      .activatedResBorrow α p β f (Value.dissolveAt ℓ₀ v_f v)
  | .ghost v ηs => .ghost (Value.dissolveAt ℓ₀ v_f v) ηs
  | .cyclicResLoan vis ℓ Α_c b₀ β f ts c =>
      .cyclicResLoan vis ℓ Α_c b₀ β f ts (Value.dissolveAt ℓ₀ v_f c)
  | .cyclicResBorrow ℓ Α_c b₀ β f₀ f p ts => .cyclicResBorrow ℓ Α_c b₀ β f₀ f p ts
  | .var s v => .var s (Value.dissolveAt ℓ₀ v_f v)
  | .tuple vs => .tuple (Values.dissolveAt ℓ₀ v_f vs)
  | .mutLoan vis ℓ α₀ α τ_f τs => .mutLoan vis ℓ α₀ α τ_f τs
  | .mutBorrow ℓ α₀ α τ_p_0 τ_p v =>
      .mutBorrow ℓ α₀ α τ_p_0 τ_p (Value.dissolveAt ℓ₀ v_f v)
  | .deadMutBorrow α τ_p_0 τ_p τ_c_0 τ_c ηs => .deadMutBorrow α τ_p_0 τ_p τ_c_0 τ_c ηs
  | .cyclicMutLoan vis ℓ Α_c α τ_f τs =>
      if ℓ = ℓ₀ then (if vis then .fakeMutLoan α v_f else v_f)
      else .cyclicMutLoan vis ℓ Α_c α τ_f τs
  | .cyclicMutBorrow ℓ Α_c β τ_p_0 τ_p τ_c_0 τ_c v =>
      if ℓ = ℓ₀ then .deadMutBorrow none τ_p_0 τ_p τ_c_0 τ_c v.hiddenOf.toList
      else .cyclicMutBorrow ℓ Α_c β τ_p_0 τ_p τ_c_0 τ_c (Value.dissolveAt ℓ₀ v_f v)
  | .virtualMutLoan α₀ α v τ_f τs =>
      .virtualMutLoan α₀ α (Value.dissolveAt ℓ₀ v_f v) τ_f τs
  | .fakeMutLoan α v => .fakeMutLoan α (Value.dissolveAt ℓ₀ v_f v)
  | .shrLoan vis ℓ α v =>
      .shrLoan vis ℓ α (Value.dissolveAt ℓ₀ v_f v)
  | .shrBorrow ℓ α₀ τ₀ α τ => .shrBorrow ℓ α₀ τ₀ α τ
  | .deadShrBorrow α τ₀ τ => .deadShrBorrow α τ₀ τ
  | .box v => .box (Value.dissolveAt ℓ₀ v_f v)
  | .adt T n? cons αs τs vs ηs =>
      .adt T n? cons αs τs (Values.dissolveAt ℓ₀ v_f vs) ηs
  | .bot none τ => .bot none τ
  | .bot (some v) τ => .bot (some (Value.dissolveAt ℓ₀ v_f v)) τ
  | .ifThenElse s b v τ_i_0 τ => .ifThenElse s b (Value.dissolveAt ℓ₀ v_f v) τ_i_0 τ

/-- `Value.dissolveAt`, applied pointwise to the fields of a tuple or ADT. -/
noncomputable def Values.dissolveAt (ℓ₀ : LoanId) (v_f : Value) :
    List Value → List Value
  | [] => []
  | v :: vs => Value.dissolveAt ℓ₀ v_f v :: Values.dissolveAt ℓ₀ v_f vs
end

mutual
/-- Dissolving a cyclic pair keeps the hidden lifetimes: the cyclic mutable loan carries none,
    and the cyclic mutable borrow becomes a dead mutable borrow retaining `hidden(v_c)`. -/
theorem Value.HiddenGrows.dissolveAt (ℓ₀ : LoanId) (v_f : Value) :
    ∀ v : Value, Value.HiddenGrows v (Value.dissolveAt ℓ₀ v_f v)
  | .lit .. => .of_eq (by simp only [Value.dissolveAt]) (by simp only [Value.dissolveAt])
  | .fnPtr .. => .of_eq (by simp only [Value.dissolveAt]) (by simp only [Value.dissolveAt])
  | .resBorrow .. => .of_eq (by simp only [Value.dissolveAt]) (by simp only [Value.dissolveAt])
  | .cyclicResBorrow .. => .of_eq (by simp only [Value.dissolveAt]) (by simp only [Value.dissolveAt])
  | .mutLoan .. => .of_eq (by simp only [Value.dissolveAt]) (by simp only [Value.dissolveAt])
  | .deadMutBorrow .. => .of_eq (by simp only [Value.dissolveAt]) (by simp only [Value.dissolveAt])
  | .shrBorrow .. => .of_eq (by simp only [Value.dissolveAt]) (by simp only [Value.dissolveAt])
  | .deadShrBorrow .. => .of_eq (by simp only [Value.dissolveAt]) (by simp only [Value.dissolveAt])
  | .bot none _ => .of_eq (by simp only [Value.dissolveAt]) (by simp only [Value.dissolveAt])
  | .resLoan _ _ _ _ _ c _ _ _ _ _ =>
      .wrap (by simp only [Value.hiddenAdt]) (by simp only [Value.dissolveAt, Value.hiddenAdt]) (by simp only [Value.retained])
        (by simp only [Value.dissolveAt, Value.retained]) (Value.HiddenGrows.dissolveAt ℓ₀ v_f c)
  | .activatedResLoan _ _ _ _ _ v ηs =>
      Value.HiddenGrows.iff.mpr
        ⟨by
          simp only [Value.dissolveAt, Value.retained]
          exact add_le_add (Value.HiddenGrows.iff.mp
            (Value.HiddenGrows.dissolveAt ℓ₀ v_f v)).1 le_rfl,
        fun x hx => by
          simp only [Value.dissolveAt, Value.hiddenAdt, Value.retained,
            Multiset.count_add] at hx ⊢
          rcases (Value.HiddenGrows.iff.mp (Value.HiddenGrows.dissolveAt ℓ₀ v_f v)).2 x hx
            with h | h
          · exact Or.inl h
          · exact Or.inr (Nat.add_lt_add_right h _)⟩
  | .ghost v ηs =>
      Value.HiddenGrows.iff.mpr
        ⟨by
          simp only [Value.dissolveAt, Value.retained]
          exact add_le_add (Value.HiddenGrows.iff.mp
            (Value.HiddenGrows.dissolveAt ℓ₀ v_f v)).1 le_rfl,
        fun x hx => by
          simp only [Value.dissolveAt, Value.hiddenAdt, Value.retained,
            Multiset.count_add] at hx ⊢
          rcases (Value.HiddenGrows.iff.mp (Value.HiddenGrows.dissolveAt ℓ₀ v_f v)).2 x hx
            with h | h
          · exact Or.inl h
          · exact Or.inr (Nat.add_lt_add_right h _)⟩
  | .activatedResBorrow _ _ _ _ v =>
      .wrap (by simp only [Value.hiddenAdt]) (by simp only [Value.dissolveAt, Value.hiddenAdt]) (by simp only [Value.retained])
        (by simp only [Value.dissolveAt, Value.retained]) (Value.HiddenGrows.dissolveAt ℓ₀ v_f v)
  | .cyclicResLoan _ _ _ _ _ _ _ c =>
      .wrap (by simp only [Value.hiddenAdt]) (by simp only [Value.dissolveAt, Value.hiddenAdt]) (by simp only [Value.retained])
        (by simp only [Value.dissolveAt, Value.retained]) (Value.HiddenGrows.dissolveAt ℓ₀ v_f c)
  | .var _ v => .wrap (by simp only [Value.hiddenAdt]) (by simp only [Value.dissolveAt, Value.hiddenAdt]) (by simp only [Value.retained])
        (by simp only [Value.dissolveAt, Value.retained]) (Value.HiddenGrows.dissolveAt ℓ₀ v_f v)
  | .mutBorrow _ _ _ _ _ v => .wrap (by simp only [Value.hiddenAdt]) (by simp only [Value.dissolveAt, Value.hiddenAdt]) (by simp only [Value.retained])
        (by simp only [Value.dissolveAt, Value.retained]) (Value.HiddenGrows.dissolveAt ℓ₀ v_f v)
  | .virtualMutLoan _ _ v _ _ =>
      .wrap (by simp only [Value.hiddenAdt]) (by simp only [Value.dissolveAt, Value.hiddenAdt]) (by simp only [Value.retained])
        (by simp only [Value.dissolveAt, Value.retained]) (Value.HiddenGrows.dissolveAt ℓ₀ v_f v)
  | .fakeMutLoan _ v => .wrap (by simp only [Value.hiddenAdt]) (by simp only [Value.dissolveAt, Value.hiddenAdt]) (by simp only [Value.retained])
        (by simp only [Value.dissolveAt, Value.retained]) (Value.HiddenGrows.dissolveAt ℓ₀ v_f v)
  | .shrLoan _ _ _ v => .wrap (by simp only [Value.hiddenAdt]) (by simp only [Value.dissolveAt, Value.hiddenAdt]) (by simp only [Value.retained])
        (by simp only [Value.dissolveAt, Value.retained]) (Value.HiddenGrows.dissolveAt ℓ₀ v_f v)
  | .box v => .wrap (by simp only [Value.hiddenAdt]) (by simp only [Value.dissolveAt, Value.hiddenAdt]) (by simp only [Value.retained])
        (by simp only [Value.dissolveAt, Value.retained]) (Value.HiddenGrows.dissolveAt ℓ₀ v_f v)
  | .bot (some v) _ => .wrap (by simp only [Value.hiddenAdt]) (by simp only [Value.dissolveAt, Value.hiddenAdt]) (by simp only [Value.retained])
        (by simp only [Value.dissolveAt, Value.retained]) (Value.HiddenGrows.dissolveAt ℓ₀ v_f v)
  | .ifThenElse _ _ v _ _ => .wrap (by simp only [Value.hiddenAdt]) (by simp only [Value.dissolveAt, Value.hiddenAdt]) (by simp only [Value.retained])
        (by simp only [Value.dissolveAt, Value.retained]) (Value.HiddenGrows.dissolveAt ℓ₀ v_f v)
  | .cyclicMutLoan _ ℓ _ _ _ _ => by
      by_cases hℓ : ℓ = ℓ₀
      · simp only [Value.dissolveAt, hℓ, ↓reduceIte]
        exact .of_noHidden (by simp only [Value.hiddenAdt]) (by simp only [Value.retained])
      · simp only [Value.dissolveAt, hℓ, ↓reduceIte]
        exact .of_eq rfl rfl
  | .cyclicMutBorrow ℓ _ _ _ _ _ _ v => by
      by_cases hℓ : ℓ = ℓ₀
      · simp only [Value.dissolveAt, hℓ, ↓reduceIte]
        exact .of_retained (by simp only [Value.hiddenAdt])
          (by simp only [Value.hiddenOf, Value.hiddenAdt, Value.retained,
            Multiset.coe_toList, le_refl])
      · simp only [Value.dissolveAt, hℓ, ↓reduceIte]
        exact .wrap (by simp only [Value.hiddenAdt]) (by simp only [Value.hiddenAdt])
          (by simp only [Value.retained]) (by simp only [Value.retained])
          (Value.HiddenGrows.dissolveAt ℓ₀ v_f v)
  | .tuple vs => by
      obtain ⟨hr, ha⟩ := Values.HiddenGrows.dissolveAt ℓ₀ v_f vs
      refine Value.HiddenGrows.iff.mpr ⟨?_, fun x hx => ?_⟩
      · simp only [Value.dissolveAt, Value.retained, Values.foldl_retained_eq, zero_add]
        exact hr
      · simp only [Value.dissolveAt, Value.hiddenAdt, Value.retained,
          Values.mem_foldl_hiddenAdt_iff, Values.foldl_retained_eq, Finset.notMem_empty,
          false_or, zero_add] at hx ⊢
        exact ha x hx
  | .adt _ _ _ _ _ vs ηs => by
      obtain ⟨hr, ha⟩ := Values.HiddenGrows.dissolveAt ℓ₀ v_f vs
      refine Value.HiddenGrows.iff.mpr ⟨?_, fun x hx => ?_⟩
      · simp only [Value.dissolveAt, Value.retained, Values.foldl_retained_eq, zero_add]
        exact hr
      · simp only [Value.dissolveAt, Value.hiddenAdt, Value.retained, Finset.mem_union,
          Values.mem_foldl_hiddenAdt_iff, Values.foldl_retained_eq, Finset.notMem_empty,
          false_or, zero_add] at hx ⊢
        rcases hx with hx | hx
        · rcases ha x hx with h | h
          · exact Or.inl (Or.inl h)
          · exact Or.inr h
        · exact Or.inl (Or.inr hx)

/-- `Value.HiddenGrows.dissolveAt` over the fields of a tuple or ADT. -/
theorem Values.HiddenGrows.dissolveAt (ℓ₀ : LoanId) (v_f : Value) :
    ∀ vs : List Value,
      (vs.map Value.retained).sum ≤ ((Values.dissolveAt ℓ₀ v_f vs).map Value.retained).sum ∧
      ∀ x, (∃ w ∈ vs, x ∈ w.hiddenAdt) →
        (∃ w ∈ Values.dissolveAt ℓ₀ v_f vs, x ∈ w.hiddenAdt) ∨
          (vs.map Value.retained).sum.count x <
            ((Values.dissolveAt ℓ₀ v_f vs).map Value.retained).sum.count x
  | [] => ⟨le_refl _, fun _ ⟨_, hw, _⟩ => absurd hw (List.not_mem_nil)⟩
  | v :: vs => by
      obtain ⟨hr, ha⟩ := Values.HiddenGrows.dissolveAt ℓ₀ v_f vs
      obtain ⟨hrv, hav⟩ := Value.HiddenGrows.iff.mp (Value.HiddenGrows.dissolveAt ℓ₀ v_f v)
      simp only [Values.dissolveAt, List.map_cons, List.sum_cons, List.mem_cons,
        exists_eq_or_imp]
      refine ⟨add_le_add hrv hr, fun x hx => ?_⟩
      have hcv := Multiset.count_le_of_le x hrv
      have hcs := Multiset.count_le_of_le x hr
      simp only [Multiset.count_add]
      rcases hx with hx | hx
      · rcases hav x hx with h | h
        · exact Or.inl (Or.inl h)
        · exact Or.inr (by omega)
      · rcases ha x hx with h | h
        · exact Or.inl (Or.inr h)
        · exact Or.inr (by omega)
end

mutual
/-- `Value.dissolveAt` preserves validity, given a valid restored value. -/
theorem Value.AllValidLifetimes.dissolveAt {Γ : LftCtx} {ℓ₀ : LoanId} {v_f : Value}
    (hf : v_f.AllValidLifetimes Γ) :
    ∀ {v : Value}, v.AllValidLifetimes Γ → (Value.dissolveAt ℓ₀ v_f v).AllValidLifetimes Γ
  | .lit .., h => h
  | .fnPtr .., h => h
  | .resLoan .., h =>
      ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.1, Value.AllValidLifetimes.dissolveAt hf h.2.2.2.2.1,
        h.2.2.2.2.2⟩
  | .resBorrow .., h => h
  | .activatedResLoan .., h =>
      ⟨h.1, h.2.1, Value.AllValidLifetimes.dissolveAt hf h.2.2.1, h.2.2.2⟩
  | .activatedResBorrow .., h =>
      ⟨h.1, h.2.1, Value.AllValidLifetimes.dissolveAt hf h.2.2.1, h.2.2.2⟩
  | .ghost inner _, h => Value.AllValidLifetimes.dissolveAt hf (v := inner) h
  | .cyclicResLoan .., h =>
      ⟨h.1, h.2.1, h.2.2.1, Value.AllValidLifetimes.dissolveAt hf h.2.2.2.1, h.2.2.2.2⟩
  | .cyclicResBorrow .., h => h
  | .var _ inner, h => Value.AllValidLifetimes.dissolveAt hf (v := inner) h
  | .tuple _, h => Values.AllValidLifetimes.dissolveAt hf h
  | .mutLoan .., h => h
  | .mutBorrow .., h =>
      ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.1, Value.AllValidLifetimes.dissolveAt hf h.2.2.2.2⟩
  | .deadMutBorrow .., h => h
  | .cyclicMutLoan vis ℓ _ _ _ _, h => by
      unfold Value.dissolveAt
      by_cases hℓ : ℓ = ℓ₀
      · rw [if_pos hℓ]
        cases vis with
        | false => exact hf
        | true => exact ⟨h.1, hf⟩
      · rw [if_neg hℓ]
        exact h
  | .cyclicMutBorrow ℓ _ _ _ _ _ _ _, h => by
      unfold Value.dissolveAt
      by_cases hℓ : ℓ = ℓ₀
      · rw [if_pos hℓ]
        exact ⟨trivial, h.2.2.1, h.2.2.2.1, h.2.2.2.2.1, h.2.2.2.2.2.1⟩
      · rw [if_neg hℓ]
        exact ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.1, h.2.2.2.2.1, h.2.2.2.2.2.1,
          Value.AllValidLifetimes.dissolveAt hf h.2.2.2.2.2.2⟩
  | .virtualMutLoan .., h =>
      ⟨h.1, h.2.1, Value.AllValidLifetimes.dissolveAt hf h.2.2.1, h.2.2.2⟩
  | .fakeMutLoan .., h => ⟨h.1, Value.AllValidLifetimes.dissolveAt hf h.2⟩
  | .shrLoan .., h => ⟨h.1, Value.AllValidLifetimes.dissolveAt hf h.2⟩
  | .shrBorrow .., h => h
  | .deadShrBorrow .., h => h
  | .box inner, h => Value.AllValidLifetimes.dissolveAt hf (v := inner) h
  | .adt _ _ _ none _ _ _, h => ⟨Values.AllValidLifetimes.dissolveAt hf h.1, h.2⟩
  | .adt _ _ _ (some _) _ _ _, h =>
      ⟨h.1, h.2.1, Values.AllValidLifetimes.dissolveAt hf h.2.2.1, h.2.2.2⟩
  | .bot none _, h => h
  | .bot (some inner) _, h => Value.AllValidLifetimes.dissolveAt hf (v := inner) h
  | .ifThenElse .., h => ⟨Value.AllValidLifetimes.dissolveAt hf h.1, h.2⟩

/-- `Values.dissolveAt` preserves validity. -/
theorem Values.AllValidLifetimes.dissolveAt {Γ : LftCtx} {ℓ₀ : LoanId} {v_f : Value}
    (hf : v_f.AllValidLifetimes Γ) :
    ∀ {vs : List Value}, Values.AllValidLifetimes Γ vs →
      Values.AllValidLifetimes Γ (Values.dissolveAt ℓ₀ v_f vs)
  | [], h => h
  | _ :: _, h => ⟨Value.AllValidLifetimes.dissolveAt hf h.1, Values.AllValidLifetimes.dissolveAt hf h.2⟩
end

theorem Values.dissolveAt_eq_map (ℓ₀ : LoanId) (v_f : Value)
    (vs : List Value) :
    Values.dissolveAt ℓ₀ v_f vs =
      vs.map (Value.dissolveAt ℓ₀ v_f) := by
  induction vs with
  | nil => rfl
  | cons head tail ih =>
      simp only [Values.dissolveAt, List.map_cons, ih]

/-- The dissolve loses no recorded hidden constraint: it replaces a cyclic mutable loan and a
    cyclic mutable borrow, which record nothing, and keeps every other node. -/
theorem Value.ShcRev.dissolveAt {Γ : LftCtx} (ℓ₀ : LoanId) (v_f : Value) :
    ∀ v : Value, Value.ShcRev Γ v (Value.dissolveAt ℓ₀ v_f v) := by
  have key : ∀ n, ∀ v : Value, sizeOf v < n → Value.ShcRev Γ v (Value.dissolveAt ℓ₀ v_f v) := by
    intro n
    induction n with
    | zero => intro v hv; omega
    | succ n ih =>
        intro v hv
        have ihc : ∀ {w : Value} {e : PathElem}, v.childAt e = some w →
            Value.ShcRev Γ w (Value.dissolveAt ℓ₀ v_f w) :=
          fun hw => ih _ (by have := Value.sizeOf_childAt hw; omega)
        cases v with
        | lit | fnPtr | resBorrow | mutLoan | deadMutBorrow | shrBorrow | deadShrBorrow
        | cyclicResBorrow =>
            simp only [Value.dissolveAt]
            exact Value.ShcRev.refl _
        | bot ow τ =>
            cases ow with
            | none =>
                simp only [Value.dissolveAt]
                exact Value.ShcRev.refl _
            | some w =>
                simp only [Value.dissolveAt]
                exact (ihc (e := .bot) rfl).transparent
                  (fun _ _ => Value.sharedHiddenConstraints_botSome _)
                  (fun _ _ => Value.sharedHiddenConstraints_botSome _)
        | resLoan res ℓ a₀ α p c vis b₀ β f ts =>
            simp only [Value.dissolveAt]
            exact (ihc (e := .loan) rfl).resLoan res ℓ a₀ α p vis b₀ β f ts res ℓ α p vis b₀ β f ts
        | activatedResLoan α p c β f w ηs =>
            simp only [Value.dissolveAt]
            exact (ihc (e := .loan) rfl).transparent
              (fun _ _ => Value.sharedHiddenConstraints_activatedResLoan _ _ _ _ _ _)
              (fun _ _ => Value.sharedHiddenConstraints_activatedResLoan _ _ _ _ _ _)
        | activatedResBorrow α p β f w =>
            simp only [Value.dissolveAt]
            exact (ihc (e := .loan) rfl).transparent
              (fun _ _ => Value.sharedHiddenConstraints_activatedResBorrow _ _ _ _)
              (fun _ _ => Value.sharedHiddenConstraints_activatedResBorrow _ _ _ _)
        | ghost w ηs =>
            simp only [Value.dissolveAt]
            exact (ihc (e := .loan) rfl).transparent
              (fun _ _ => Value.sharedHiddenConstraints_ghost _)
              (fun _ _ => Value.sharedHiddenConstraints_ghost _)
        | cyclicResLoan vis ℓ Α_c b₀ β f ts c =>
            exact Value.ShcRev.of_empty
              (fun _ _ => Value.sharedHiddenConstraints_cyclicResLoan _ _ _ _ _ _ _)
        | var a w =>
            exact Value.ShcRev.of_empty (fun _ _ => Value.sharedHiddenConstraints_var _)
        | cyclicMutLoan vis ℓ Α_c α τ_f τs =>
            exact Value.ShcRev.of_empty
              (fun _ _ => Value.sharedHiddenConstraints_cyclicMutLoan _ _ _ _ _ _)
        | cyclicMutBorrow ℓ Α_c β τ_p_0 τ_p τ_c_0 τ_c w =>
            exact Value.ShcRev.of_empty
              (fun _ _ => Value.sharedHiddenConstraints_cyclicMutBorrow _ _ _ _ _ _ _)
        | mutBorrow ℓ α₀ α τ_p_0 τ_p w =>
            simp only [Value.dissolveAt]
            exact (ihc (e := .deref) rfl).mutBorrow ℓ α₀ α τ_p_0 τ_p α τ_p_0 τ_p
        | virtualMutLoan α₀ α w τ_f τs =>
            simp only [Value.dissolveAt]
            exact (ihc (e := .loan) rfl).transparent
              (fun _ _ => Value.sharedHiddenConstraints_virtualMutLoan _ _ _ _)
              (fun _ _ => Value.sharedHiddenConstraints_virtualMutLoan _ _ _ _)
        | fakeMutLoan α w =>
            simp only [Value.dissolveAt]
            exact (ihc (e := .loan) rfl).transparent
              (fun _ _ => Value.sharedHiddenConstraints_fakeMutLoan _)
              (fun _ _ => Value.sharedHiddenConstraints_fakeMutLoan _)
        | shrLoan vis ℓ α w =>
            simp only [Value.dissolveAt]
            exact (ihc (e := .loan) rfl).transparent
              (fun _ _ => Value.sharedHiddenConstraints_shrLoan _ _ _)
              (fun _ _ => Value.sharedHiddenConstraints_shrLoan _ _ _)
        | box w =>
            simp only [Value.dissolveAt]
            exact (ihc (e := .deref) rfl).box
        | ifThenElse sy b w τ_i_0 τ =>
            simp only [Value.dissolveAt]
            exact (ihc (e := .ifThenElse) rfl).transparent
              (fun _ _ => Value.sharedHiddenConstraints_ifThenElse _ _ _ _)
              (fun _ _ => Value.sharedHiddenConstraints_ifThenElse _ _ _ _)
        | tuple vs =>
            simp only [Value.dissolveAt, Values.dissolveAt_eq_map]
            exact Value.ShcRev.tuples (by simp) (fun i hi => by
              simpa using ihc (e := .field i) (by simp [Value.childAt, hi]))
        | adt T n cons αs τs vs ηs =>
            simp only [Value.dissolveAt, Values.dissolveAt_eq_map]
            exact Value.ShcRev.adts (by simp) (fun i hi => by
              simpa using ihc (e := .field i) (by simp [Value.childAt, hi]))
  intro v
  exact key (sizeOf v + 1) v (Nat.lt_succ_self _)

/-! ## 2 — the rewriting is the identity outside the dissolved pair -/

/-- Outside the dissolved pair the rewriting is the identity.

    Both premises are `Read`-shaped, and both are needed: `Value.loans` charges
    shared borrows too, so `ℓ₀ ∉ v.loans` is *not* what
    `Env.WellFormed.loanUnique` and `.borrowUnique` supply at the call site.
    Instantiated at the retained value `v_c` of the dissolved borrow, this is
    what lets the replay hand the *unchanged* `v_c` to the subtype transport. -/
theorem Value.dissolveAt_id {ℓ₀ : LoanId} {v_f v : Value}
    (hloan : ∀ {Q : PathElems} {Α_c : BC.LftSet} {vis : Bool} {α : Option Lifetime}
      {τ_f : BC.Value} {τs : List BC.Value},
      ¬ Read v Q (.cyclicMutLoan vis ℓ₀ Α_c α τ_f τs))
    (hborrow : ∀ {Q : PathElems} {Α_c : BC.LftSet} {β : Option Lifetime}
      {τ_p_0 τ_p τ_c_0 τ_c : BC.Value} {w : Value},
      ¬ Read v Q (.cyclicMutBorrow ℓ₀ Α_c β τ_p_0 τ_p τ_c_0 τ_c w)) :
    Value.dissolveAt ℓ₀ v_f v = v := by
  have key : ∀ n, ∀ {v : Value}, sizeOf v < n →
      (∀ {Q : PathElems} {Α_c : BC.LftSet} {vis : Bool} {α : Option Lifetime}
        {τ_f : BC.Value} {τs : List BC.Value},
        ¬ Read v Q (.cyclicMutLoan vis ℓ₀ Α_c α τ_f τs)) →
      (∀ {Q : PathElems} {Α_c : BC.LftSet} {β : Option Lifetime}
        {τ_p_0 τ_p τ_c_0 τ_c : BC.Value} {w : Value},
        ¬ Read v Q (.cyclicMutBorrow ℓ₀ Α_c β τ_p_0 τ_p τ_c_0 τ_c w)) →
      Value.dissolveAt ℓ₀ v_f v = v := by
    intro n
    induction n with
    | zero =>
        intro v hsize
        omega
    | succ n ih =>
        intro v hsize hloan hborrow
        have listKey : ∀ vs : List Value,
            sizeOf (Value.tuple vs) < n + 1 →
            (∀ i (hi : i < vs.length),
              (∀ {Q : PathElems} {Α_c : BC.LftSet} {vis : Bool} {α : Option Lifetime}
                {τ_f : BC.Value} {τs : List BC.Value},
                ¬ Read vs[i] Q (.cyclicMutLoan vis ℓ₀ Α_c α τ_f τs)) ∧
              (∀ {Q : PathElems} {Α_c : BC.LftSet} {β : Option Lifetime}
                {τ_p_0 τ_p τ_c_0 τ_c : BC.Value} {w : Value},
                ¬ Read vs[i] Q (.cyclicMutBorrow ℓ₀ Α_c β τ_p_0 τ_p τ_c_0 τ_c w))) →
            Values.dissolveAt ℓ₀ v_f vs = vs := by
          intro vs
          induction vs with
          | nil => intro _ _; rfl
          | cons v vs ihTail =>
              intro hsizeList hcomponents
              have hhead := hcomponents 0 (by simp)
              simp only [Values.dissolveAt, List.cons.injEq]
              refine ⟨ih (by simp at hsizeList; omega)
                  hhead.1 hhead.2, ?_⟩
              refine ihTail (by simp at hsizeList ⊢; omega)
                (fun i hi => ?_)
              have htail := hcomponents (i + 1) (by simpa using hi)
              rw [List.getElem_cons_succ] at htail
              exact htail
        cases v with
        | resBorrow | cyclicResBorrow => rfl
        | resLoan res ℓ a₀ α p c vis b₀ β f ts =>
            have hc := ih (v := c) (by simp at hsize; omega)
              (fun hr => hloan (.resLoan rfl rfl hr)) (fun hr => hborrow (.resLoan rfl rfl hr))
            simp only [Value.dissolveAt, hc]
        | activatedResLoan α p t β f c =>
            have hc := ih (v := c) (by simp at hsize; omega)
              (fun hr => hloan (.activatedResLoan rfl rfl hr)) (fun hr => hborrow (.activatedResLoan rfl rfl hr))
            simp only [Value.dissolveAt, hc]
        | activatedResBorrow α p β f c =>
            have hc := ih (v := c) (by simp at hsize; omega)
              (fun hr => hloan (.activatedResBorrow rfl rfl hr)) (fun hr => hborrow (.activatedResBorrow rfl rfl hr))
            simp only [Value.dissolveAt, hc]
        | ghost c ηs =>
            have hc := ih (v := c) (by simp at hsize; omega)
              (fun hr => hloan (.ghost rfl rfl hr)) (fun hr => hborrow (.ghost rfl rfl hr))
            simp only [Value.dissolveAt, hc]
        | cyclicResLoan vis ℓ Α_c b₀ β f ts c =>
            have hc := ih (v := c) (by simp at hsize; omega)
              (fun hr => hloan (.cyclicResLoan rfl rfl hr)) (fun hr => hborrow (.cyclicResLoan rfl rfl hr))
            simp only [Value.dissolveAt, hc]
        | lit q lv => rfl
        | fnPtr f τs τ_fn τ_fn_0 => rfl
        | ifThenElse s b inner τ_i_0 τ =>
            have hc := ih (v := inner) (by simp at hsize; omega)
              (fun hr => hloan (.ifThenElse rfl rfl hr))
              (fun hr => hborrow (.ifThenElse rfl rfl hr))
            simp only [Value.dissolveAt, hc]
        | var name inner =>
            simp only [Value.dissolveAt, Value.var.injEq, true_and]
            exact ih (by simp at hsize ⊢; omega)
              (fun hread => hloan (.var rfl rfl hread))
              (fun hread => hborrow (.var rfl rfl hread))
        | tuple vs =>
            simp only [Value.dissolveAt, Value.tuple.injEq]
            exact listKey vs (by simp at hsize ⊢; omega)
              (fun i hi =>
                ⟨fun hread =>
                    hloan (.fieldTuple rfl
                      (List.getElem?_eq_getElem hi) rfl hread),
                  fun hread =>
                    hborrow (.fieldTuple rfl
                      (List.getElem?_eq_getElem hi) rfl hread)⟩)
        | mutLoan => rfl
        | mutBorrow ℓ α₀ α τ_p_0 τ_p inner =>
            simp only [Value.dissolveAt, Value.mutBorrow.injEq,
              true_and]
            exact ih (by simp at hsize ⊢; omega)
              (fun hread => hloan (.derefMutBorrow rfl rfl hread))
              (fun hread => hborrow (.derefMutBorrow rfl rfl hread))
        | deadMutBorrow α τ_p_0 τ_p τ_c_0 τ_c => rfl
        | cyclicMutLoan vis ℓ Α_c α τ_f τs =>
            have hne : ℓ ≠ ℓ₀ := by
              intro heq
              subst heq
              exact hloan (Q := []) (.base rfl rfl)
            simp only [Value.dissolveAt, hne, ↓reduceIte]
        | cyclicMutBorrow ℓ Α_c β τ_p_0 τ_p τ_c_0 τ_c inner =>
            have hne : ℓ ≠ ℓ₀ := by
              intro heq
              subst heq
              exact hborrow (Q := []) (.base rfl rfl)
            simp only [Value.dissolveAt, hne, ↓reduceIte,
              Value.cyclicMutBorrow.injEq, true_and]
            exact ih (by simp at hsize ⊢; omega)
              (fun hread => hloan (.cyclicMutBorrow rfl rfl hread))
              (fun hread => hborrow (.cyclicMutBorrow rfl rfl hread))
        | virtualMutLoan α₀ α inner τ_f τs =>
            simp only [Value.dissolveAt, Value.virtualMutLoan.injEq,
              true_and, and_true]
            exact ih (by simp at hsize ⊢; omega)
              (fun hread => hloan (.virtualMutLoan rfl rfl hread))
              (fun hread => hborrow (.virtualMutLoan rfl rfl hread))
        | fakeMutLoan α inner =>
            simp only [Value.dissolveAt, Value.fakeMutLoan.injEq,
              true_and]
            exact ih (by simp at hsize ⊢; omega)
              (fun hread => hloan (.fakeMutLoan rfl rfl hread))
              (fun hread => hborrow (.fakeMutLoan rfl rfl hread))
        | shrLoan vis ℓ α inner =>
            simp only [Value.dissolveAt, Value.shrLoan.injEq,
              true_and]
            exact ih (by simp at hsize ⊢; omega)
              (fun hread => hloan (.shrLoan rfl rfl hread))
              (fun hread => hborrow (.shrLoan rfl rfl hread))
        | shrBorrow => rfl
        | deadShrBorrow α τ₀ τ => rfl
        | box inner =>
            simp only [Value.dissolveAt, Value.box.injEq]
            exact ih (by simp at hsize ⊢; omega)
              (fun hread => hloan (.derefBox rfl rfl hread))
              (fun hread => hborrow (.derefBox rfl rfl hread))
        | adt T n? cons αs τs vs ηs =>
            simp only [Value.dissolveAt, Value.adt.injEq, true_and, and_true]
            exact listKey vs (by simp at hsize ⊢; omega)
              (fun i hi =>
                ⟨fun hread =>
                    hloan (.fieldAdt rfl
                      (List.getElem?_eq_getElem hi) rfl hread),
                  fun hread =>
                    hborrow (.fieldAdt rfl
                      (List.getElem?_eq_getElem hi) rfl hread)⟩)
        | bot inner τ =>
            cases inner with
            | none => rfl
            | some inner =>
                simp only [Value.dissolveAt, Value.bot.injEq,
                  Option.some.injEq, and_true]
                exact ih (by simp at hsize ⊢; omega)
                  (fun hread => hloan (.bot rfl rfl hread))
                  (fun hread => hborrow (.bot rfl rfl hread))
  exact key (sizeOf v + 1) (Nat.lt_succ_self _) hloan hborrow

/-! ## 3 — the dissolve data

What `ReorgEnd-CyclicMutableBorrow` knows about the value it writes back at the
dissolved loan. Every field is supplied by `RestoredSequence`
(`Restore.lean`), except `restoredFrozen`, which is the `hnewFrozen` premise the
existing write-preservation machinery (`EnvWrite.endWrite_preserves`) demands
of every reorganization write. -/

/-- The data of one dissolution, as seen by a single value.

    `Α_l` is the enclosing *visible* shared-loan set of the dissolved loan's own
    position — `Env.alphaAt Γ π_l` at the call site. The restored value and the
    subtyped sequence live at that index and nowhere lower: the sequence comes
    from the loan's `Value.WellFormed`, whose `subtypeSequence` conjunct is
    stated at the loan's ambient index, and `Α` occurs only positively, so it
    cannot be lowered to `∅`. `retainedWf` is at the retained value's own
    stored set — the
    retained value sits behind a borrow indirection. -/
structure Value.DissolveData (D : BC.DeclCtx) (Δ : TyVarCtx) (Γ : LftCtx)
    (Λ : Finset LoanId) (ℓ₀ : LoanId) (τ_f : BC.Value)
    (τs : List BC.Value) (v_c v_f : Value)
    (Α_l : BC.LftSet := ∅)
    (allowDead : Bool := false) : Prop where
  /-- The retained value of the dissolved cyclic mutable borrow. -/
  retainedWf : ∃ Α_r : BC.LftSet, v_c.WellFormed D Δ Γ Α_r allowDead
  /-- The value written back at the dissolved cyclic mutable loan. -/
  restoredWf : v_f.WellFormed D Δ Γ Α_l allowDead
  /-- `ReorgEnd-CyclicMutableBorrow`'s fifth premise. -/
  sequence : subtypedValSequence D Δ (.ext Γ) Α_l Λ v_c (τ_f :: τs) v_f
  /-- The restored value realizes the loan's latest future view, so the BC image
      at the loan does not move at all. -/
  restoredToBC : v_f.toBC = latestFuture τ_f τs
  /-- The `hnewFrozen` obligation of the write at the loan. Unlike the
      give-back's, it is *not* vacuous: an ordinary mutable loan carries a fixed
      lifetime `α₀` that is dead in the target and therefore never frozen, whereas a
      cyclic mutable loan has no fixed lifetime and a *visible* one may have a
      live, frozen current lifetime. -/
  restoredFrozen : ∀ {vis : Bool} {Α_c : BC.LftSet} {α : Option Lifetime},
    (Value.cyclicMutLoan vis ℓ₀ Α_c α τ_f τs).FrozenValue Γ →
    (if vis then Value.fakeMutLoan α v_f else v_f).FrozenValue Γ

/-- The dissolve data at a *weaker* mode. Only `retainedWf` and `restoredWf`
    mention `allowDead`, and both are `Value.WellFormed`, which is monotone in
    it. The guard `allowDead = true → mode = true` is exactly what the descent
    of `Value.dissolveAt_bundle` needs: the mode only ever moves from
    `allowDead` to the permissive `true`, when the descent enters the retained
    value of a dead or cyclic borrow. -/
theorem Value.DissolveData.mono_mode {D : BC.DeclCtx} {Δ : TyVarCtx}
    {Γ : LftCtx} {Λ : Finset LoanId} {Α_l : BC.LftSet}
    {allowDead mode : Bool} {ℓ₀ : LoanId} {τ_f : BC.Value}
    {τs : List BC.Value} {v_c v_f : Value}
    (h : Value.DissolveData D Δ Γ Λ ℓ₀ τ_f τs v_c v_f Α_l allowDead)
    (hm : allowDead = true → mode = true) (hD : D.WellFormed := by assumption) :
    Value.DissolveData D Δ Γ Λ ℓ₀ τ_f τs v_c v_f Α_l mode := by
  cases mode with
  | true =>
      obtain ⟨Α_r, hretained⟩ := h.retainedWf
      exact { retainedWf := ⟨Α_r, hretained.to_allowDead⟩
              restoredWf := h.restoredWf.to_allowDead
              sequence := h.sequence
              restoredToBC := h.restoredToBC
              restoredFrozen := h.restoredFrozen }
  | false =>
      cases hAD : allowDead with
      | false =>
          subst hAD
          exact h
      | true => exact absurd (hm hAD) (by simp)

/-- Every cyclic mutable loan named `ℓ₀` reachable in `v` is the dissolved one.
    At the call site this is `Env.WellFormed.loanUnique`. -/
def Value.DissolveUnique (ℓ₀ : LoanId) (τ_f : BC.Value)
    (τs : List BC.Value) (v : Value) : Prop :=
  ∀ {Q : PathElems} {Α_c : BC.LftSet} {vis : Bool} {α : Option Lifetime}
    {τ'_f : BC.Value} {τ's : List BC.Value},
    Read v Q (.cyclicMutLoan vis ℓ₀ Α_c α τ'_f τ's) →
    τ'_f = τ_f ∧ τ's = τs

/-- What the descent of `Value.dissolveAt_bundle` needs to know about the
    occurrences of the dissolved loan inside `v`: they carry the dissolved
    loan's stored future sequence — that is `Value.DissolveUnique` — **and** the
    index the descent reaches at each of them keeps every live lifetime of `Α_l`,
    the index at which `Value.DissolveData.restoredWf` and `-.sequence` hold.

    `Value.alphaAt Γ Α v Q` is exactly the index `Value.WellFormed` threads down to
    the occurrence — resetting behind a borrow indirection, growing at a visible
    shared loan — so the clause is `Value.WellFormed.change_alpha_core`'s kept
    premise stated at the right place. The predicate descends for free, because
    `Read` and `Value.alphaAt` are defined by the same recursion: the child's
    instance *is* the parent's instance at the extended path. At the call site
    it holds by reflexivity: `Env.WellFormed.cmlUnique` makes the occurrence the
    dissolved loan itself, whose index is `Α_l` by `Env.alphaAt_append`. -/
def Value.DissolveOcc (Γ : LftCtx) (ℓ₀ : LoanId) (τ_f : BC.Value)
    (τs : List BC.Value) (Α_l Α : BC.LftSet) (v : Value) : Prop :=
  ∀ {Q : PathElems} {Α_c : BC.LftSet} {vis : Bool} {α : Option Lifetime}
    {τ'_f : BC.Value} {τ's : List BC.Value},
    Read v Q (.cyclicMutLoan vis ℓ₀ Α_c α τ'_f τ's) →
    τ'_f = τ_f ∧ τ's = τs ∧
      ∀ β ∈ Α_l, BC.LftDead Γ β ∨ β ∈ Value.alphaAt Γ Α v Q

theorem Value.DissolveOcc.toUnique {Γ : LftCtx} {ℓ₀ : LoanId} {τ_f : BC.Value}
    {τs : List BC.Value} {Α_l Α : BC.LftSet} {v : Value}
    (h : Value.DissolveOcc Γ ℓ₀ τ_f τs Α_l Α v) :
    Value.DissolveUnique ℓ₀ τ_f τs v :=
  fun hread => ⟨(h hread).1, (h hread).2.1⟩

/-- Descent into a tuple component. Unlike every other path element, a field
    selection makes `Value.alphaAt` go through `vs[i]?`, which does not reduce
    until the lookup is rewritten. -/
theorem Value.DissolveOcc.fieldTuple {Γ : LftCtx} {ℓ₀ : LoanId} {τ_f : BC.Value}
    {τs : List BC.Value} {Α_l Α : BC.LftSet} {vs : List Value} {i : Nat}
    (h : Value.DissolveOcc Γ ℓ₀ τ_f τs Α_l Α (.tuple vs)) (hi : i < vs.length) :
    Value.DissolveOcc Γ ℓ₀ τ_f τs Α_l Α vs[i] := by
  intro Q A vis α τ'_f τ's hread
  have hstep := h (.fieldTuple rfl (List.getElem?_eq_getElem hi) rfl hread)
  simpa only [Value.alphaAt, List.getElem?_eq_getElem hi] using hstep

/-- Descent into an ADT field. -/
theorem Value.DissolveOcc.fieldAdt {Γ : LftCtx} {ℓ₀ : LoanId} {τ_f : BC.Value}
    {τs : List BC.Value} {Α_l Α : BC.LftSet} {T : String} {n? : Nat}
    {cons : Bool} {αs : Option (List (Option Lifetime))} {σs : List BC.Value}
    {vs : List Value} {ηs : List Lifetime} {i : Nat}
    (h : Value.DissolveOcc Γ ℓ₀ τ_f τs Α_l Α (.adt T n? cons αs σs vs ηs))
    (hi : i < vs.length) :
    Value.DissolveOcc Γ ℓ₀ τ_f τs Α_l Α vs[i] := by
  intro Q A vis α τ'_f τ's hread
  have hstep := h (.fieldAdt rfl (List.getElem?_eq_getElem hi) rfl hread)
  simpa only [Value.alphaAt, List.getElem?_eq_getElem hi] using hstep

/-- The dissolved loan does not occur in `v` at all, so `Value.dissolveAt` is
    the identity on it. -/
def Value.DissolveAbsent (ℓ₀ : LoanId) (v : Value) : Prop :=
  ∀ {Q : PathElems} {Α_c : BC.LftSet} {vis : Bool} {α : Option Lifetime}
    {τ'_f : BC.Value} {τ's : List BC.Value},
    ¬ Read v Q (.cyclicMutLoan vis ℓ₀ Α_c α τ'_f τ's)

/-- A frozen value contains no cyclic mutable loan: `Value.Frozen` descends into
    every child a read can select, and is `False` at a cyclic mutable loan. -/
theorem Value.Frozen.dissolveAbsent {Γ : BC.LftCtx} {ℓ₀ : LoanId} {v : Value}
    (hfrozen : v.Frozen Γ) : Value.DissolveAbsent ℓ₀ v :=
  fun hread => (Value.Frozen.read hfrozen hread : Value.Frozen _ _)

/-- The index side condition of the *forgettable* half, the exact analogue of
    `ForgetSide` (`Preserve.lean`, D-FSIDE): forgettability carries its own index `Α`,
    which the well-formedness index `Α_w` of the same position does not track.

    The two disjuncts are the two ways the restored value's forgettability can be obtained
    at the forgettability index. Either every lifetime of `Α_w` is dead, kept in `Α`, or
    below a lifetime of `Α` outside `S`, the target budget (`AlphaRetargetHidden`): at the
    occurrence, `Value.DissolveOcc` keeps `Α_l` in `Α_w`, so the restored value's
    well-formedness witnesses retarget into `Α` (`transportForgettableBackward_budget_w`;
    the index is not inert at `inside = true`, D-α). Or the loan is *absent*, which makes
    the obligation vacuous. The forgettable descent preserves it: `Forgettable-SharedLoan`
    inserts the same lifetime on both sides, `Forgettable-MutableBorrow` /
    `-ReservedLoan` filter both sides below the same initial lifetime (D-FILT), and every
    other recursive value premise keeps both indices. -/
def Value.DissolveSide (Γ : BC.LftCtx) (ℓ₀ : LoanId) (S : Finset Lifetime) (Α_w Α : BC.LftSet)
    (v : Value) : Prop :=
  AlphaRetargetHidden Γ S Α_w Α ∨ Value.DissolveAbsent ℓ₀ v

/-- Tied indices: the well-formedness index is the forgettability index. -/
theorem Value.DissolveSide.tied {Γ : BC.LftCtx} {ℓ₀ : LoanId} {S : Finset Lifetime}
    {Α : BC.LftSet} {v : Value} :
    Value.DissolveSide Γ ℓ₀ S Α Α v :=
  Or.inl (.of_kept fun _ hβ => Or.inr hβ)

/-- Shrinking the set the retargeting witnesses avoid. -/
theorem Value.DissolveSide.mono_budget {Γ : BC.LftCtx} {ℓ₀ : LoanId} {S S' : Finset Lifetime}
    {Α_w Α : BC.LftSet} {v : Value} (h : Value.DissolveSide Γ ℓ₀ S Α_w Α v) (hS : S' ⊆ S) :
    Value.DissolveSide Γ ℓ₀ S' Α_w Α v := by
  rcases h with h | h
  case inl =>
    refine Or.inl fun β hβ => ?_
    rcases h β hβ with hd | hm | ⟨γ, hγ, hnot, hle⟩
    · exact Or.inl hd
    · exact Or.inr (Or.inl hm)
    · exact Or.inr (Or.inr ⟨γ, hγ, fun a ha hmem => hnot a ha (hS hmem), hle⟩)
  case inr => exact Or.inr h

theorem Value.DissolveSide.of_absent {Γ : BC.LftCtx} {ℓ₀ : LoanId} {S : Finset Lifetime}
    {Α_w Α : BC.LftSet} {v : Value}
    (h : Value.DissolveAbsent ℓ₀ v) :
    Value.DissolveSide Γ ℓ₀ S Α_w Α v :=
  Or.inr h

/-- Absence transports along the read that reaches the child. -/
private theorem Value.DissolveAbsent.step {ℓ₀ : LoanId} {v w : Value}
    (h : Value.DissolveAbsent ℓ₀ v)
    (hstep : ∀ (Q : PathElems) (r : Value), Read w Q r → ∃ Q', Read v Q' r) :
    Value.DissolveAbsent ℓ₀ w := by
  intro Q A vis α τ'_f τ's hread
  obtain ⟨Q', hread'⟩ := hstep Q _ hread
  exact h hread'

/-- A kept prefix composes with a retargeting. -/
theorem AlphaRetargetHidden.of_kept_left {Γ : BC.LftCtx} {S : Finset Lifetime}
    {Α₁ Α₂ Α₃ : BC.LftSet} (h : AlphaRetargetHidden Γ S Α₂ Α₃)
    (hkept : ∀ β ∈ Α₁, BC.LftDead Γ β ∨ β ∈ Α₂) :
    AlphaRetargetHidden Γ S Α₁ Α₃ := by
  intro β hβ
  rcases hkept β hβ with hdead | hmem
  case inl => exact Or.inl hdead
  case inr => exact h β hmem

/-- Descent through a wrapper that keeps both indices. -/
theorem Value.DissolveSide.step {Γ : BC.LftCtx} {ℓ₀ : LoanId} {S : Finset Lifetime}
    {Α_w Α : BC.LftSet} {v w : Value}
    (h : Value.DissolveSide Γ ℓ₀ S Α_w Α v)
    (hstep : ∀ (Q : PathElems) (r : Value), Read w Q r → ∃ Q', Read v Q' r) :
    Value.DissolveSide Γ ℓ₀ S Α_w Α w := by
  rcases h with h | h
  case inl => exact Or.inl h
  case inr => exact Or.inr (h.step hstep)

/-- Descent through a shared loan, which grows both indices by the loan's lifetime when it
    is visible (`Value.WellFormed`, `Forgettable-SharedLoan`). -/
theorem Value.DissolveSide.shrLoan {Γ : BC.LftCtx} {ℓ₀ : LoanId} {S : Finset Lifetime}
    {Α_w Α : BC.LftSet} {v w : Value} {vis : Bool} {α : Option Lifetime}
    (h : Value.DissolveSide Γ ℓ₀ S Α_w Α v)
    (hstep : ∀ (Q : PathElems) (r : Value), Read w Q r → ∃ Q', Read v Q' r) :
    Value.DissolveSide Γ ℓ₀ S (if vis = true then insert α Α_w else Α_w)
      (if vis = true then insert α Α else Α) w := by
  rcases h with h | h
  case inl =>
    cases vis
    case false => exact Or.inl h
    case true => exact Or.inl (h.insert α)
  case inr => exact Or.inr (h.step hstep)

/-- Descent behind a borrow indirection, which filters both indices below the same
    lifetime (`Value.WellFormed`, `Forgettable-MutableBorrow` / `-ReservedLoan`, D-FILT). -/
theorem Value.DissolveSide.filterLe {Γ : BC.LftCtx} {ℓ₀ : LoanId} {S : Finset Lifetime}
    {Α_w Α : BC.LftSet} {v w : Value} (μ : Option Lifetime)
    (h : Value.DissolveSide Γ ℓ₀ S Α_w Α v)
    (hstep : ∀ (Q : PathElems) (r : Value), Read w Q r → ∃ Q', Read v Q' r) :
    Value.DissolveSide Γ ℓ₀ S (BC.LftSet.filterLe Γ μ Α_w) (BC.LftSet.filterLe Γ μ Α) w := by
  rcases h with h | h
  case inl => exact Or.inl (h.filterLe μ)
  case inr => exact Or.inr (h.step hstep)

/-- Descent behind a borrow indirection when the forgettability context `Ξ` is above the
    well-formedness context `Γ`: the well-formedness index is filtered in `Γ`, the
    forgettability index in `Ξ`. -/
theorem Value.DissolveSide.filterLe_ctx {Γ Ξ : BC.LftCtx} (hΞ : BC.Ctx.Le Γ Ξ) {ℓ₀ : LoanId}
    {S : Finset Lifetime} {Α_w Α : BC.LftSet} {v w : Value} (μ : Option Lifetime)
    (h : Value.DissolveSide Ξ ℓ₀ S Α_w Α v)
    (hstep : ∀ (Q : PathElems) (r : Value), Read w Q r → ∃ Q', Read v Q' r) :
    Value.DissolveSide Ξ ℓ₀ S (BC.LftSet.filterLe Γ μ Α_w) (BC.LftSet.filterLe Ξ μ Α) w := by
  rcases h with h | h
  case inl =>
    exact Or.inl ((h.filterLe μ).of_kept_left fun β hβ =>
      (BC.LftSet.filterLe_ctxLe hΞ β hβ).symm)
  case inr => exact Or.inr (h.step hstep)

/-- Moving the forgettability context up. -/
theorem Value.DissolveSide.ctxLe {Ξ Ξ' : BC.LftCtx} (hΞ : BC.Ctx.Le Ξ Ξ') {ℓ₀ : LoanId}
    {S : Finset Lifetime} {Α_w Α : BC.LftSet} {v : Value}
    (h : Value.DissolveSide Ξ ℓ₀ S Α_w Α v) : Value.DissolveSide Ξ' ℓ₀ S Α_w Α v := by
  rcases h with h | h
  case inl => exact Or.inl (h.ctxLe hΞ)
  case inr => exact Or.inr h

/-! ## 4 — the rewriting preserves frozenness

A cyclic mutable *borrow* is never frozen in a well-formed value: its retained
lifetime is dead, and a frozen lifetime is live. So only the loan half has
anything to prove, and that is exactly `Value.DissolveData.restoredFrozen`. -/

private theorem Value.Frozen.dissolveAt {Γ : LftCtx} {Λ : Finset LoanId} {Α_l : BC.LftSet} {allowDead : Bool}
    {ℓ₀ : LoanId} {τ_f : BC.Value} {τs : List BC.Value} {v_c v_f : Value}
    (hdata : Value.DissolveData D Δ Γ Λ ℓ₀ τ_f τs v_c v_f Α_l allowDead) :
    ∀ {v : Value} {Α : BC.LftSet}, v.WellFormed D Δ Γ Α allowDead →
      Value.DissolveUnique ℓ₀ τ_f τs v →
      v.Frozen Γ.hiddenAsFrozen →
      (Value.dissolveAt ℓ₀ v_f v).Frozen Γ.hiddenAsFrozen := by
  have key : ∀ n, ∀ {v : Value} {Α : BC.LftSet} {mode : Bool}, sizeOf v < n →
      v.WellFormed D Δ Γ Α mode →
      Value.DissolveUnique ℓ₀ τ_f τs v →
      v.Frozen Γ.hiddenAsFrozen →
      (Value.dissolveAt ℓ₀ v_f v).Frozen Γ.hiddenAsFrozen := by
    intro n
    induction n with
    | zero =>
        intro v Α mode hsize
        omega
    | succ n ih =>
        intro v Α mode hsize hwf hunique hfrozen
        have listKey : ∀ vs : List Value,
            sizeOf (Value.tuple vs) < n + 1 →
            (∀ i (hi : i < vs.length),
              vs[i].WellFormed D Δ Γ Α mode ∧
                Value.DissolveUnique ℓ₀ τ_f τs vs[i]) →
            Values.Frozen Γ.hiddenAsFrozen vs →
            Values.Frozen Γ.hiddenAsFrozen (Values.dissolveAt ℓ₀ v_f vs) := by
          intro vs
          induction vs with
          | nil => intro _ _ _; trivial
          | cons head tail ihTail =>
              intro hsizeList hcomponents hfrozenList
              have hhead := hcomponents 0 (by simp)
              refine ⟨ih (by simp at hsizeList; omega)
                  hhead.1 hhead.2 hfrozenList.1, ?_⟩
              refine ihTail (by simp at hsizeList ⊢; omega)
                (fun i hi => ?_) hfrozenList.2
              have htail := hcomponents (i + 1) (by simpa using hi)
              rw [List.getElem_cons_succ] at htail
              exact htail
        cases v with
        | resBorrow | cyclicResBorrow => exact hfrozen
        | resLoan res ℓ a₀ α p c vis b₀ β f ts =>
            exact ⟨hfrozen.1, hfrozen.2.1, hfrozen.2.2.1, hfrozen.2.2.2.1,
              ih (by simp at hsize; omega) hwf.2.2.2.1
                (fun hr => hunique (.resLoan rfl rfl hr)) hfrozen.2.2.2.2.1, hfrozen.2.2.2.2.2⟩
        | activatedResLoan α p t β f c =>
            exact ⟨hfrozen.1, hfrozen.2.1, ih (by simp at hsize; omega) hwf.2.2.1
              (fun hr => hunique (.activatedResLoan rfl rfl hr)) hfrozen.2.2.1, hfrozen.2.2.2⟩
        | activatedResBorrow α p β f c =>
            exact ⟨hfrozen.1, hfrozen.2.1, ih (by simp at hsize; omega) hwf.2.1
              (fun hr => hunique (.activatedResBorrow rfl rfl hr)) hfrozen.2.2.1, hfrozen.2.2.2⟩
        | ghost c ηs =>
            exact ih (v := c) (by simp at hsize; omega) hwf
              (fun hr => hunique (.ghost rfl rfl hr)) hfrozen
        | cyclicResLoan vis ℓ Α_c b₀ β f ts c =>
            exact ⟨hfrozen.1, hfrozen.2.1, ih (by simp at hsize; omega) hwf.2.2.2.1
              (fun hr => hunique (.cyclicResLoan rfl rfl hr)) hfrozen.2.2.1, hfrozen.2.2.2⟩
        | lit q lv => exact hfrozen
        | fnPtr f τs τ_fn τ_fn_0 => exact hfrozen
        | ifThenElse s b inner τ_i_0 τ =>
            exact ⟨ih (by simp at hsize; omega) hwf.1
              (fun hr => hunique (.ifThenElse rfl rfl hr)) hfrozen.1, hfrozen.2⟩
        | var name inner =>
            obtain ⟨_, _, hinnerWf, _⟩ := hwf
            simp only [Value.dissolveAt, Value.Frozen] at hfrozen ⊢
            exact ih
              (by simp only [Value.var.sizeOf_spec] at hsize; omega)
              hinnerWf
              (fun hread => hunique (.var rfl rfl hread)) hfrozen
        | tuple vs =>
            exact listKey vs (by simp at hsize ⊢; omega)
              (fun i hi =>
                ⟨Values.WellFormed.get hwf i hi,
                  fun hread =>
                    hunique (.fieldTuple rfl
                      (List.getElem?_eq_getElem hi) rfl hread)⟩)
              hfrozen
        | mutLoan => exact hfrozen
        | mutBorrow ℓ α₀ α τ_p_0 τ_p inner =>
            exact ⟨hfrozen.1, hfrozen.2.1, hfrozen.2.2.1, hfrozen.2.2.2.1,
              ih (by simp at hsize ⊢; omega) hwf.2.2.2.1
                (fun hread =>
                  hunique (.derefMutBorrow rfl rfl hread))
                hfrozen.2.2.2.2⟩
        | deadMutBorrow α τ_p_0 τ_p τ_c_0 τ_c => exact hfrozen
        | cyclicMutLoan vis ℓ Α_c α τ'_f τ's =>
            by_cases hℓ : ℓ = ℓ₀
            · subst hℓ
              obtain ⟨rfl, rfl⟩ := hunique (Q := []) (.base rfl rfl)
              simpa only [Value.dissolveAt, ↓reduceIte, Value.FrozenValue] using
                hdata.restoredFrozen hfrozen
            · simpa only [Value.dissolveAt, hℓ, ↓reduceIte] using
                hfrozen
        | cyclicMutBorrow ℓ Α_c β τ_p_0 τ_p τ_c_0 τ_c inner =>
            /- A cyclic mutable borrow retains a *dead* lifetime, and a frozen
               lifetime is live, so this case is vacuous. -/
            exfalso
            cases β with
            | none => exact hfrozen.1
            | some b =>
                exact hwf.2.1.not_live (Γ.hiddenAsFrozen.frozenLive hfrozen.1)
        | virtualMutLoan α₀ α inner τ'_f τ's =>
            have hinnerWf : inner.WellFormed D Δ Γ Α mode := by
              simp only [Value.WellFormed] at hwf
              exact hwf.1
            exact ⟨hfrozen.1, hfrozen.2.1,
              ih (by simp at hsize ⊢; omega) hinnerWf
                (fun hread =>
                  hunique (.virtualMutLoan rfl rfl hread))
                hfrozen.2.2.1,
              hfrozen.2.2.2.1, hfrozen.2.2.2.2⟩
        | fakeMutLoan α inner =>
            exact ⟨hfrozen.1,
              ih (by simp at hsize ⊢; omega) hwf
                (fun hread => hunique (.fakeMutLoan rfl rfl hread))
                hfrozen.2⟩
        | shrLoan vis ℓ α inner =>
            exact ⟨hfrozen.1,
              ih (by simp at hsize ⊢; omega) hwf.2
                (fun hread => hunique (.shrLoan rfl rfl hread))
                hfrozen.2⟩
        | shrBorrow => exact hfrozen
        | deadShrBorrow α τ₀ τ => exact hfrozen
        | box inner =>
            simp only [Value.dissolveAt, Value.Frozen] at hfrozen ⊢
            exact ih
              (by simp only [Value.box.sizeOf_spec] at hsize; omega)
              hwf
              (fun hread => hunique (.derefBox rfl rfl hread))
              hfrozen
        | adt T n? cons αs τ's vs =>
            exact ⟨listKey vs (by simp at hsize ⊢; omega)
                (fun i hi =>
                  ⟨Values.WellFormed.get hwf.2.1 i hi,
                    fun hread =>
                      hunique (.fieldAdt rfl
                        (List.getElem?_eq_getElem hi) rfl hread)⟩)
                hfrozen.1, hfrozen.2⟩
        | bot inner τ =>
            cases inner with
            | none => exact hfrozen
            | some inner =>
                simp only [Value.dissolveAt, Value.Frozen] at hfrozen ⊢
                exact ih
                  (by
                    simp only [Value.bot.sizeOf_spec,
                      Option.some.sizeOf_spec] at hsize
                    omega)
                  hwf.2.2.1
                  (fun hread => hunique (.bot rfl rfl hread))
                  hfrozen
  intro v Α hwf hunique hfrozen
  exact key (sizeOf v + 1) (Nat.lt_succ_self _) hwf hunique hfrozen

/-! ## 5 — the structural bundle

The `placeDeref`-free part of `Value.SharedTransform`, for `Value.dissolveAt`.

It cannot be a `Value.SharedTransform`: at the dissolved cyclic mutable loan
the `placeDeref` field quantifies over *all* environments and asks for a place
evaluation of the rewritten value wherever the loan had one, and there is
none once the partner borrow is gone: `PlaceProj-CyclicMutableLoan` is the only
rule that enters a cyclic mutable loan, and it needs the partner borrow. So
none of the
`Value.SharedTransform.{var,box,tuple,adt,…}` combinators applies here and the
bundle is proved from scratch. -/

/-- Well-formedness, the backward BC subtyping, the BC shape and the shared
    views, all preserved by `Value.dissolveAt`. -/
structure Value.DissolveResult (D : BC.DeclCtx) (Δ : TyVarCtx) (Γ : LftCtx)
    (Α : BC.LftSet) (ℓ₀ : LoanId) (v_f : Value) (source : Value)
    (allowDead : Bool := false) : Prop where
  wellFormed : (Value.dissolveAt ℓ₀ v_f source).WellFormed D Δ Γ Α allowDead
  subtypeBack : BC.Subtype D Δ.toBC Γ Α
    (Value.dissolveAt ℓ₀ v_f source).toBC source.toBC
  shape : (Value.dissolveAt ℓ₀ v_f source).toBC.shape = source.toBC.shape
  sharedView : ∀ {U : List (Option Lifetime)} {Γ' : LftCtx} {m : BC.ExtSubtypeMode} {τ : BC.Value}, m.IsShared →
    BC.Ctx.Le Γ Γ' →
    Value.SatBelowModeB Γ' U m (Value.dissolveAt ℓ₀ v_f source) →
    SharedSubtypeVTB D Δ U Γ' m source τ →
    SharedSubtypeVTB D Δ U Γ' m (Value.dissolveAt ℓ₀ v_f source) τ

private theorem Values.wellFormed_of_get {Γ : LftCtx} {Α : BC.LftSet} {allowDead : Bool}
    {vs : List Value}
    (h : ∀ i (hi : i < vs.length), Value.WellFormed D Δ Γ Α vs[i] allowDead) :
    Values.WellFormed D Δ Γ Α vs allowDead := by
  induction vs with
  | nil => trivial
  | cons head tail ih =>
      refine ⟨h 0 (by simp), ih (fun i hi => ?_)⟩
      have hsucc := h (i + 1) (by simpa using hi)
      rw [List.getElem_cons_succ] at hsucc
      exact hsucc

/-- A rewriting whose BC image is a subtype of the original's preserves
    `CompatType`, because compatibility is exactly equality of BC shapes. -/
private theorem CompatType.ofSubtypeBack (hD : D.WellFormed) {Γ : LftCtx} {allowDead : Bool}
    {Α Α' : BC.LftSet} {source target : Value} {σ : BC.Value}
    (hsourceWf : source.WellFormed D Δ Γ Α allowDead)
    (htargetWf : target.WellFormed D Δ Γ Α' allowDead)
    (hback : BC.Subtype D Δ.toBC Γ Α' target.toBC source.toBC)
    (hcompat : CompatType D source σ) :
    CompatType D target σ := by
  have hwfσ : BC.Value.WellFormedL D Δ.toBC σ :=
    hcompat.wellFormedL_target hD hsourceWf
  have hsourceShape : source.toBC.shape = σ.shape :=
    hcompat.toShape
  have hshape : target.toBC.shape = source.toBC.shape :=
    (hback.toCompatRec hD htargetWf.toBC htargetWf.toBC_closed).toShape
  exact BC.Compat.ofShapeRec htargetWf.toBC hwfσ (htargetWf.weak hD).toBC_closed
    ((BC.Compat.closed_iff hD hcompat).mp (hsourceWf.weak hD).toBC_closed)
    (hshape.trans hsourceShape)

/-- **The BC image moves down at every index.** Dissolving changes the BC
    image only at the dissolved cyclic mutable borrow, whose lifetime becomes
    `none` (`β` is dead, so `none ≤ β`); at the dissolved loan the restored
    value realizes the latest future view verbatim. Neither change depends on
    the subtyping index, so the relation holds at every `Α` — in particular at
    the filtered and empty indices the BC rules require below a borrow. -/
private theorem Value.dissolveAt_toBC_subtype_any {Γ : LftCtx}
    {ℓ₀ : LoanId} {τ_f : BC.Value} {τs : List BC.Value} {v_f : Value}
    (hto : v_f.toBC = latestFuture τ_f τs) :
    ∀ (n : Nat) {v : Value} {Α_w : BC.LftSet} {mode : Bool},
      sizeOf v = n → v.WellFormed D Δ Γ Α_w mode →
      Value.DissolveUnique ℓ₀ τ_f τs v → ∀ (Α : BC.LftSet),
      BC.Subtype D Δ.toBC Γ Α (Value.dissolveAt ℓ₀ v_f v).toBC v.toBC := by
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
  intro v Α_w mode hsize hwf hunique Α
  cases v with
  | lit q l => exact .refl rfl
  | resLoan res ℓ a₀ α p c vis b₀ β f ss =>
      cases res with
      | false =>
          cases vis with
          | false => exact .refl (by simp only [Value.dissolveAt, Value.toBC])
          | true => exact .refl (by simp only [Value.dissolveAt, Value.toBC])
      | true =>
          have hc := ih (sizeOf c) (by simp at hsize; omega) rfl hwf.2.2.2.1
            (fun hr => hunique (.resLoan rfl rfl hr))
          simp only [Value.dissolveAt, Value.toBC]
          exact .resLoan rfl rfl (.refl rfl) (.refl rfl) (.refl rfl)
            (hc _) (.refl rfl)
  | resBorrow | cyclicResBorrow => exact .refl rfl
  | activatedResLoan | activatedResBorrow | var | virtualMutLoan | fnPtr =>
      exact .refl (by simp only [Value.dissolveAt, Value.toBC])
  | ghost c ηs =>
      have hc := ih (sizeOf c) (by simp at hsize; omega) rfl hwf
        (fun hr => hunique (.ghost rfl rfl hr))
      simpa only [Value.dissolveAt, Value.toBC] using hc Α
  | cyclicResLoan vis =>
      cases vis with
      | false | true => exact .refl (by simp only [Value.dissolveAt, Value.toBC])
  | deadMutBorrow | deadShrBorrow => exact .refl rfl
  | bot inner τ =>
      cases inner with
      | none => exact .refl rfl
      | some inner => exact .refl (by simp only [Value.dissolveAt, Value.toBC])
  | mutLoan | shrBorrow => exact .refl rfl
  | tuple vs =>
      simp only [Value.dissolveAt, Values.dissolveAt_eq_map, Value.toBC]
      exact .tuple rfl rfl (by simp) (fun i hi => by
        have hiSource : i < vs.length := by simpa using hi
        have hlt := Value.getElem_size_lt vs i hiSource
        simpa only [List.getElem_map] using
          ih (sizeOf vs[i]) (by omega) rfl (Values.WellFormed.get hwf i hiSource)
            (fun hr => hunique (.fieldTuple rfl (List.getElem?_eq_getElem hiSource) rfl hr)) Α)
  | mutBorrow ℓ α₀ α τ_p_0 τ_p inner =>
      have hi := ih (sizeOf inner) (by simp at hsize ⊢; omega) rfl hwf.2.2.2.1
        (fun hr => hunique (.derefMutBorrow rfl rfl hr))
      simp only [Value.dissolveAt, Value.toBC]
      exact .mutBorrow rfl rfl (.refl rfl) (.refl rfl) (hi _)
  | cyclicMutLoan vis ℓ Α_c α τ'_f τ's =>
      by_cases hℓ : ℓ = ℓ₀
      · obtain ⟨rfl, rfl⟩ := hunique (Q := []) (.base rfl (by rw [hℓ]))
        cases vis with
        | true =>
            simp only [Value.dissolveAt, hℓ, ↓reduceIte, Value.toBC]
            rw [hto]
            exact .refl rfl
        | false =>
            simp only [Value.dissolveAt, hℓ, ↓reduceIte, Value.toBC, Bool.false_eq_true]
            rw [hto]
            exact .refl rfl
      · simp only [Value.dissolveAt, hℓ, ↓reduceIte]
        exact .refl rfl
  | cyclicMutBorrow ℓ Α_c β τ_p_0 τ_p τ_c_0 τ_c inner =>
      by_cases hℓ : ℓ = ℓ₀
      · simp only [Value.dissolveAt, hℓ, ↓reduceIte, Value.toBC]
        exact .mutBorrow rfl rfl (.deadLe hwf.2.1) (.refl rfl) (.refl rfl)
      · simp only [Value.dissolveAt, hℓ, ↓reduceIte, Value.toBC]
        exact .refl rfl
  | fakeMutLoan α inner =>
      have hi := ih (sizeOf inner) (by simp at hsize ⊢; omega) rfl hwf
        (fun hr => hunique (.fakeMutLoan rfl rfl hr))
      simpa only [Value.dissolveAt, Value.toBC] using
        BC.SubtypeM.mutLoan rfl rfl (.refl rfl) (hi Α)
  | shrLoan vis ℓ α inner =>
      have hi := ih (sizeOf inner) (by simp at hsize ⊢; omega) rfl hwf.2
        (fun hr => hunique (.shrLoan rfl rfl hr))
      cases vis with
      | false => simpa only [Value.dissolveAt, Value.toBC] using hi Α
      | true =>
          simpa only [Value.dissolveAt, Value.toBC] using
            BC.SubtypeM.shrLoan rfl rfl (.refl rfl) (hi _)
  | box inner =>
      have hi := ih (sizeOf inner) (by simp only [Value.box.sizeOf_spec] at hsize; omega)
        rfl hwf (fun hr => hunique (.derefBox rfl rfl hr))
      simpa only [Value.dissolveAt, Value.toBC] using BC.SubtypeM.box rfl rfl (hi Α)
  | adt T n? cons αs τ's vs =>
      cases cons with
      | false =>
          cases αs with
          | none => exact .refl (by simp [Value.dissolveAt, Value.toBC])
          | some lfts => exact .refl (by simp [Value.dissolveAt, Value.toBC])
      | true =>
          simp only [Value.dissolveAt, Values.dissolveAt_eq_map, Value.toBC]
          exact .cons rfl rfl rfl (fun _ _ => .refl rfl)
            (by simp)
            (fun k hk => by
              have hkSource : k < vs.length := by simpa using hk
              have hlt := Values.getElem_sizeOf_lt vs k hkSource
              simp only [Value.adt.sizeOf_spec] at hsize
              simpa only [List.getElem_map] using
                ih (sizeOf vs[k]) (by omega) rfl
                  (Values.WellFormed.get hwf.2.1 k hkSource)
                  (fun hr => hunique (.fieldAdt rfl (List.getElem?_eq_getElem hkSource) rfl hr)) Α)
  | ifThenElse s b inner τ_i_0 τ =>
      have hi := ih (sizeOf inner) (by simp at hsize; omega) rfl hwf.1
        (fun hr => hunique (.ifThenElse rfl rfl hr))
      cases b with
      | false =>
          simpa only [Value.dissolveAt, Value.toBC, Bool.false_eq_true, if_false] using
            BC.SubtypeM.ifThenElse (s := s) rfl rfl (.refl rfl) (hi Α)
      | true =>
          simpa only [Value.dissolveAt, Value.toBC, if_true] using
            BC.SubtypeM.ifThenElse (s := s) rfl rfl (hi Α) (.refl rfl)

/-- The contexts the extended image step of the dissolve is rebuilt in: binding nothing, above
    the well-formedness context `Γ` (any consumed set). -/
def DissolveCtx (Γ : BC.LftCtx) (Γ' : BC.ExtLftCtx) : Prop :=
  Γ'.exists = ∅ ∧ BC.Ctx.Le Γ Γ'.ctx

namespace DissolveCtx

variable {Γ : BC.LftCtx} {Γ' : BC.ExtLftCtx}

theorem sealCtx (h : DissolveCtx Γ Γ') : DissolveCtx Γ Γ'.seal := ⟨rfl, h.2⟩

theorem restrictCtx (h : DissolveCtx Γ Γ') (α : Option Lifetime) :
    DissolveCtx Γ (Γ'.restrict α) :=
  ⟨by simp [BC.ExtLftCtx.restrict, h.1], h.2⟩

theorem killCtx (h : DissolveCtx Γ Γ') (β : Option Lifetime) : DissolveCtx Γ (Γ'.kill β) :=
  ⟨by simp [BC.ExtLftCtx.kill, h.1], h.2.trans (BC.Ctx.Le.kill_self _ β)⟩

theorem withConsumedCtx (h : DissolveCtx Γ Γ') (C : Finset Lifetime) :
    DissolveCtx Γ (Γ'.withConsumed C) := ⟨h.1, h.2⟩

theorem extendCCtx (h : DissolveCtx Γ Γ') (c : List BC.LftOptConstraint) :
    DissolveCtx Γ (Γ'.extendC c) :=
  ⟨by simp [BC.ExtLftCtx.extendC, BC.ExtLftCtx.extend, h.1],
    h.2.trans (BC.ExtLftCtx.ctxLe_extendC Γ' c)⟩

end DissolveCtx

/-- **The extended image step of the dissolve**, in every context binding nothing above the
    well-formedness context (`DissolveCtx`, any consumed set): the extended counterpart of
    `Value.dissolveAt_toBC_subtype_any`, rebuilt by the congruence rules of extended subtyping
    (as `Write.extSubtype_back_in`), the image of the dissolved value avoiding the forbidden
    lifetimes when the original one does. -/
theorem Value.extSubtype_dissolveAt {Γ : LftCtx}
    {ℓ₀ : LoanId} {τ_f : BC.Value} {τs : List BC.Value} {v_f : Value}
    (hto : v_f.toBC = latestFuture τ_f τs) :
    ∀ (n : Nat) {v : Value} {Α_w : BC.LftSet} {mode : Bool},
      sizeOf v = n → v.WellFormed D Δ Γ Α_w mode →
      Value.DissolveUnique ℓ₀ τ_f τs v →
      ∀ {Γ' : BC.ExtLftCtx} {Α : BC.LftSet}, DissolveCtx Γ Γ' → Γ'.NoForbidden v.toBC →
      BC.ExtSubtype D Δ.toBC Γ' Α .regular (Value.dissolveAt ℓ₀ v_f v).toBC v.toBC ∧
        Γ'.NoForbidden (Value.dissolveAt ℓ₀ v_f v).toBC := by
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
  intro v Α_w mode hsize hwf hunique Γ' Α hΓ hnf
  cases v with
  | lit q l => exact extStep_of_eq rfl hnf
  | resLoan res ℓ a₀ α p c vis b₀ β f ss =>
      cases res with
      | false =>
          cases vis with
          | false => exact extStep_of_eq (by simp only [Value.dissolveAt, Value.toBC]) hnf
          | true => exact extStep_of_eq (by simp only [Value.dissolveAt, Value.toBC]) hnf
      | true =>
          simp only [Value.dissolveAt, Value.toBC] at hnf ⊢
          have hα : Γ'.NotForbidden α := notForbidden_of_noForbidden (fun a ha => by
            subst ha
            simp [BC.Value.lifetimes, BC.LftVar.freeLifetimes, BC.LftVar.toFree?]) hnf
          have hβ : Γ'.NotForbidden β := notForbidden_of_noForbidden (fun a ha => by
            subst ha
            simp [BC.Value.lifetimes, BC.LftVar.freeLifetimes, BC.LftVar.toFree?]) hnf
          have hp : Γ'.NoForbidden p := noForbidden_of_lifetimes_subset (fun γ hγ => by
            simp only [BC.Value.lifetimes, Finset.mem_union]
            exact Or.inl (Or.inl (Or.inl (Or.inr hγ)))) hnf
          have hc : Γ'.NoForbidden c.toBC := noForbidden_of_lifetimes_subset (fun γ hγ => by
            simp only [BC.Value.lifetimes, Finset.mem_union]
            exact Or.inl (Or.inl (Or.inr hγ))) hnf
          have hf : Γ'.NoForbidden (latestFuture f ss) := noForbidden_of_lifetimes_subset
            (fun γ hγ => by
              simp only [BC.Value.lifetimes, Finset.mem_union]
              exact Or.inr hγ) hnf
          obtain ⟨hs, hnfo⟩ := ih (sizeOf c) (by simp at hsize; omega) rfl hwf.2.2.2.1
            (fun hr => hunique (.resLoan rfl rfl hr)) (Α := BC.LftSet.filterLe Γ'.ctx α Α) hΓ hc
          exact ⟨.resLoan rfl rfl (BC.LftLe.refl rfl) (BC.LftLe.refl rfl) ⟨hα, hα, hβ, hβ⟩
            (.refl rfl rfl (BC.ExtLftCtx.noForbidden_seal hp)) hs
            (.refl rfl rfl (BC.ExtLftCtx.noForbidden_seal hf)),
            noForbidden_resLoan hα hβ hp hnfo hf⟩
  | resBorrow => exact extStep_of_eq rfl hnf
  | cyclicResBorrow => exact extStep_of_eq rfl hnf
  | activatedResLoan => exact extStep_of_eq (by simp only [Value.dissolveAt, Value.toBC]) hnf
  | activatedResBorrow => exact extStep_of_eq (by simp only [Value.dissolveAt, Value.toBC]) hnf
  | var => exact extStep_of_eq (by simp only [Value.dissolveAt, Value.toBC]) hnf
  | virtualMutLoan => exact extStep_of_eq (by simp only [Value.dissolveAt, Value.toBC]) hnf
  | fnPtr => exact extStep_of_eq (by simp only [Value.dissolveAt, Value.toBC]) hnf
  | ghost c ηs =>
      simp only [Value.dissolveAt, Value.toBC] at hnf ⊢
      exact ih (sizeOf c) (by simp at hsize; omega) rfl hwf
        (fun hr => hunique (.ghost rfl rfl hr)) hΓ hnf
  | cyclicResLoan vis =>
      cases vis with
      | false => exact extStep_of_eq (by simp only [Value.dissolveAt, Value.toBC]) hnf
      | true => exact extStep_of_eq (by simp only [Value.dissolveAt, Value.toBC]) hnf
  | deadMutBorrow => exact extStep_of_eq rfl hnf
  | deadShrBorrow => exact extStep_of_eq rfl hnf
  | bot inner τ =>
      cases inner with
      | none => exact extStep_of_eq rfl hnf
      | some inner => exact extStep_of_eq (by simp only [Value.dissolveAt, Value.toBC]) hnf
  | mutLoan => exact extStep_of_eq rfl hnf
  | shrBorrow => exact extStep_of_eq rfl hnf
  | tuple vs =>
      simp only [Value.dissolveAt, Values.dissolveAt_eq_map, Value.toBC] at hnf ⊢
      have hnfs : ∀ τ ∈ vs.map Value.toBC, Γ'.NoForbidden τ := fun τ hτ =>
        noForbidden_of_mem_list hτ (by
          simpa only [BC.Value.lifetimes] using BC.ExtLftCtx.noForbidden_iff.mp hnf)
      have hres : ∀ i (hi : i < vs.length),
          BC.ExtSubtype D Δ.toBC Γ' Α .regular (Value.dissolveAt ℓ₀ v_f vs[i]).toBC vs[i].toBC ∧
            Γ'.NoForbidden (Value.dissolveAt ℓ₀ v_f vs[i]).toBC := fun i hi =>
        ih (sizeOf vs[i]) (by have := Value.getElem_size_lt vs i hi; omega) rfl
          (Values.WellFormed.get hwf i hi)
          (fun hr => hunique (.fieldTuple rfl (List.getElem?_eq_getElem hi) rfl hr)) hΓ
          (hnfs _ (List.mem_map.mpr ⟨vs[i], List.getElem_mem hi, rfl⟩))
      refine ⟨.tuple rfl rfl (by simp) (BC.ExtLftCtx.split_replicate hΓ.1 _)
        List.length_replicate (fun j hj => ?_), noForbidden_tuple fun τ hτ => ?_⟩
      · rw [List.getElem_replicate]
        have hj' : j < vs.length := by simpa using hj
        simpa only [List.getElem_map] using (hres j hj').1
      · obtain ⟨w, hw, rfl⟩ := List.mem_map.mp hτ
        obtain ⟨u, hu, rfl⟩ := List.mem_map.mp hw
        obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hu
        exact (hres i hi).2
  | mutBorrow ℓ α₀ α τ_p_0 τ_p inner =>
      simp only [Value.dissolveAt, Value.toBC] at hnf ⊢
      have hα : Γ'.NotForbidden α := notForbidden_of_noForbidden (fun a ha => by
        subst ha
        simp [BC.Value.lifetimes, BC.LftVar.freeLifetimes, BC.LftVar.toFree?]) hnf
      have hp : Γ'.NoForbidden τ_p := noForbidden_of_lifetimes_subset (fun γ hγ => by
        simp only [BC.Value.lifetimes, Finset.mem_union]
        exact Or.inl (Or.inr hγ)) hnf
      have hc : Γ'.NoForbidden inner.toBC := noForbidden_of_lifetimes_subset (fun γ hγ => by
        simp only [BC.Value.lifetimes, Finset.mem_union]
        exact Or.inr hγ) hnf
      obtain ⟨hs, hnfo⟩ := ih (sizeOf inner) (by simp at hsize ⊢; omega) rfl hwf.2.2.2.1
        (fun hr => hunique (.derefMutBorrow rfl rfl hr)) (Α := BC.LftSet.filterLe Γ'.ctx α Α)
        hΓ hc
      exact ⟨.mutBorrow rfl rfl (BC.LftLe.refl rfl) ⟨hα, hα⟩
        (.refl rfl rfl (BC.ExtLftCtx.noForbidden_seal hp)) hs, noForbidden_mutBorrow hα hp hnfo⟩
  | cyclicMutLoan vis ℓ Α_c α τ'_f τ's =>
      by_cases hℓ : ℓ = ℓ₀
      · obtain ⟨rfl, rfl⟩ := hunique (Q := []) (.base rfl (by rw [hℓ]))
        cases vis with
        | true =>
            refine extStep_of_eq ?_ hnf
            simp only [Value.dissolveAt, hℓ, ↓reduceIte, Value.toBC]
            rw [hto]
        | false =>
            refine extStep_of_eq ?_ hnf
            simp only [Value.dissolveAt, hℓ, ↓reduceIte, Value.toBC, Bool.false_eq_true]
            rw [hto]
      · refine extStep_of_eq ?_ hnf
        simp only [Value.dissolveAt, hℓ, ↓reduceIte]
  | cyclicMutBorrow ℓ Α_c β τ_p_0 τ_p τ_c_0 τ_c inner =>
      by_cases hℓ : ℓ = ℓ₀
      · simp only [Value.dissolveAt, hℓ, ↓reduceIte, Value.toBC] at hnf ⊢
        have hβ : Γ'.NotForbidden β := notForbidden_of_noForbidden (fun a ha => by
          subst ha
          simp [BC.Value.lifetimes, BC.LftVar.freeLifetimes, BC.LftVar.toFree?]) hnf
        have hp : Γ'.NoForbidden τ_p := noForbidden_of_lifetimes_subset (fun γ hγ => by
          simp only [BC.Value.lifetimes, Finset.mem_union]
          exact Or.inl (Or.inr hγ)) hnf
        have hc : Γ'.NoForbidden τ_c := noForbidden_of_lifetimes_subset (fun γ hγ => by
          simp only [BC.Value.lifetimes, Finset.mem_union]
          exact Or.inr hγ) hnf
        have hn : Γ'.NotForbidden none := fun _ h => by cases h
        exact ⟨.mutBorrow rfl rfl (.deadLe (hΓ.2.lftDead hwf.2.1)) ⟨hn, hβ⟩
          (.refl rfl rfl (BC.ExtLftCtx.noForbidden_seal hp)) (.refl rfl rfl hc),
          noForbidden_mutBorrow hn hp hc⟩
      · refine extStep_of_eq ?_ hnf
        simp only [Value.dissolveAt, hℓ, ↓reduceIte, Value.toBC]
  | fakeMutLoan α inner =>
      simp only [Value.dissolveAt, Value.toBC] at hnf ⊢
      have hα : Γ'.NotForbidden α := notForbidden_of_noForbidden (fun a ha => by
        subst ha
        simp [BC.Value.lifetimes, BC.LftVar.freeLifetimes, BC.LftVar.toFree?]) hnf
      have hc : Γ'.NoForbidden inner.toBC := noForbidden_of_lifetimes_subset (fun γ hγ => by
        simp only [BC.Value.lifetimes, Finset.mem_union]
        exact Or.inr hγ) hnf
      obtain ⟨hs, hnfo⟩ := ih (sizeOf inner) (by simp at hsize ⊢; omega) rfl hwf
        (fun hr => hunique (.fakeMutLoan rfl rfl hr)) (Γ' := Γ'.seal) (Α := Α) hΓ.sealCtx
        (BC.ExtLftCtx.noForbidden_seal hc)
      have hnfo' : Γ'.NoForbidden (Value.dissolveAt ℓ₀ v_f inner).toBC :=
        BC.ExtLftCtx.noForbidden_mono (BC.ExtLftCtx.forbidden_seal Γ').ge hnfo
      refine ⟨.mutLoan rfl rfl (BC.LftLe.refl rfl) ⟨hα, hα⟩ hs, ?_⟩
      rw [BC.ExtLftCtx.noForbidden_iff] at hnfo' ⊢
      intro γ hγ
      simp only [BC.Value.lifetimes, Finset.mem_union] at hγ
      rcases hγ with hγ | hγ
      · exact hα.not_mem hγ
      · exact hnfo' γ hγ
  | shrLoan vis ℓ α inner =>
      cases vis with
      | false =>
          simp only [Value.dissolveAt, Value.toBC] at hnf ⊢
          exact ih (sizeOf inner) (by simp at hsize ⊢; omega) rfl hwf.2
            (fun hr => hunique (.shrLoan rfl rfl hr)) hΓ hnf
      | true =>
          simp only [Value.dissolveAt, Value.toBC] at hnf ⊢
          have hα : Γ'.NotForbidden α := notForbidden_of_noForbidden (fun a ha => by
            subst ha
            simp [BC.Value.lifetimes, BC.LftVar.freeLifetimes, BC.LftVar.toFree?]) hnf
          have hc : Γ'.NoForbidden inner.toBC := noForbidden_of_lifetimes_subset (fun γ hγ => by
            simp only [BC.Value.lifetimes, Finset.mem_union]
            exact Or.inr hγ) hnf
          obtain ⟨hs, hnfo⟩ := ih (sizeOf inner) (by simp at hsize ⊢; omega) rfl hwf.2
            (fun hr => hunique (.shrLoan rfl rfl hr)) (Γ' := Γ'.restrict α) (Α := insert α Α)
            (hΓ.restrictCtx α)
            (BC.ExtLftCtx.noForbidden_mono (BC.ExtLftCtx.forbidden_restrict Γ' α).le hc)
          have hnfo' : Γ'.NoForbidden (Value.dissolveAt ℓ₀ v_f inner).toBC :=
            BC.ExtLftCtx.noForbidden_mono (BC.ExtLftCtx.forbidden_restrict Γ' α).ge hnfo
          refine ⟨.shrLoan rfl rfl (BC.LftLe.refl rfl) ⟨hα, hα⟩ hs, ?_⟩
          rw [BC.ExtLftCtx.noForbidden_iff] at hnfo' ⊢
          intro γ hγ
          simp only [BC.Value.lifetimes, Finset.mem_union] at hγ
          rcases hγ with hγ | hγ
          · exact hα.not_mem hγ
          · exact hnfo' γ hγ
  | box inner =>
      simp only [Value.dissolveAt, Value.toBC] at hnf ⊢
      have hc : Γ'.NoForbidden inner.toBC := by
        simpa only [BC.ExtLftCtx.NoForbidden, BC.Value.lifetimes] using hnf
      obtain ⟨hs, hnfo⟩ := ih (sizeOf inner) (by simp only [Value.box.sizeOf_spec] at hsize; omega)
        rfl hwf (fun hr => hunique (.derefBox rfl rfl hr)) (Α := Α) hΓ hc
      exact ⟨.box rfl rfl hs, by
        simpa only [BC.ExtLftCtx.NoForbidden, BC.Value.lifetimes] using hnfo⟩
  | adt T n? cons αs τ's vs ηs =>
      cases cons with
      | false =>
          cases αs with
          | none => exact extStep_of_eq (by simp [Value.dissolveAt, Value.toBC]) hnf
          | some lfts => exact extStep_of_eq (by simp [Value.dissolveAt, Value.toBC]) hnf
      | true =>
          simp only [Value.dissolveAt, Values.dissolveAt_eq_map, Value.toBC] at hnf ⊢
          have hnfs : ∀ τ ∈ vs.map Value.toBC, Γ'.NoForbidden τ := fun τ hτ =>
            noForbidden_of_mem_list hτ (by
              have h := BC.ExtLftCtx.noForbidden_iff.mp hnf
              simpa only [BC.Value.lifetimes] using h)
          have hres : ∀ i (hi : i < vs.length),
              BC.ExtSubtype D Δ.toBC Γ' Α .regular (Value.dissolveAt ℓ₀ v_f vs[i]).toBC
                vs[i].toBC ∧ Γ'.NoForbidden (Value.dissolveAt ℓ₀ v_f vs[i]).toBC := fun i hi =>
            ih (sizeOf vs[i]) (by
                have := Values.getElem_sizeOf_lt vs i hi
                simp only [Value.adt.sizeOf_spec] at hsize
                omega) rfl
              (Values.WellFormed.get hwf.2.1 i hi)
              (fun hr => hunique (.fieldAdt rfl (List.getElem?_eq_getElem hi) rfl hr)) hΓ
              (hnfs _ (List.mem_map.mpr ⟨vs[i], List.getElem_mem hi, rfl⟩))
          refine ⟨.cons rfl rfl rfl (fun j _ => BC.Compat.refl rfl) (by simp)
            (BC.ExtLftCtx.split_replicate hΓ.1 _) List.length_replicate (fun j hj => ?_),
            noForbidden_cons fun τ hτ => ?_⟩
          · rw [List.getElem_replicate]
            have hj' : j < vs.length := by simpa using hj
            simpa only [List.getElem_map] using (hres j hj').1
          · obtain ⟨w, hw, rfl⟩ := List.mem_map.mp hτ
            obtain ⟨u, hu, rfl⟩ := List.mem_map.mp hw
            obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hu
            exact (hres i hi).2
  | ifThenElse s b inner τ_i_0 τ =>
      cases b with
      | true =>
          simp only [Value.dissolveAt, Value.toBC, if_true] at hnf ⊢
          have hc : Γ'.NoForbidden inner.toBC := noForbidden_of_lifetimes_subset (fun γ hγ => by
            simp only [BC.Value.lifetimes, Finset.mem_union]
            exact Or.inl hγ) hnf
          have hτ : Γ'.NoForbidden τ := noForbidden_of_lifetimes_subset (fun γ hγ => by
            simp only [BC.Value.lifetimes, Finset.mem_union]
            exact Or.inr hγ) hnf
          obtain ⟨hs, hnfo⟩ := ih (sizeOf inner) (by simp at hsize; omega) rfl hwf.1
            (fun hr => hunique (.ifThenElse rfl rfl hr)) (Α := Α) hΓ hc
          exact ⟨.ifThenElse rfl rfl hs (.refl rfl rfl hτ), noForbidden_ifThenElse hnfo hτ⟩
      | false =>
          simp only [Value.dissolveAt, Value.toBC, Bool.false_eq_true, if_false] at hnf ⊢
          have hc : Γ'.NoForbidden inner.toBC := noForbidden_of_lifetimes_subset (fun γ hγ => by
            simp only [BC.Value.lifetimes, Finset.mem_union]
            exact Or.inr hγ) hnf
          have hτ : Γ'.NoForbidden τ := noForbidden_of_lifetimes_subset (fun γ hγ => by
            simp only [BC.Value.lifetimes, Finset.mem_union]
            exact Or.inl hγ) hnf
          obtain ⟨hs, hnfo⟩ := ih (sizeOf inner) (by simp at hsize; omega) rfl hwf.1
            (fun hr => hunique (.ifThenElse rfl rfl hr)) (Α := Α) hΓ hc
          exact ⟨.ifThenElse rfl rfl (.refl rfl rfl hτ) hs, noForbidden_ifThenElse hτ hnfo⟩

/-- Inversion of `BC.ExtForgettable-MutableLoan` in `ext(Γ)`: the two facts the
    dissolved cyclic mutable loan hands to the restored value. -/
private theorem BC.ExtForgettable.mutLoan_inv_ext {D : BC.DeclCtx} {Δ : BC.TyVarCtx}
    {Γ : BC.LftCtx} {μ : Option Lifetime} {Α : BC.LftSet} {inside : Bool}
    {β : Option Lifetime} {τ : BC.Value}
    (h : BC.ExtForgettable D Δ (.ext Γ) μ Α inside (.mutLoan β τ)) :
    BC.ExtForgettable D Δ (.ext Γ) μ Α inside τ ∧ (inside = true ∨ BC.LftDead Γ β) := by
  cases h with
  | mutLoan htarget _ hinner hallow =>
      injection htarget with hβ hτ
      rw [BC.LftVar.monadLift_inj] at hβ
      subst hβ
      subst hτ
      rw [BC.ExtLftCtx.seal_ext] at hinner
      exact ⟨hinner, hallow⟩
  | var htarget | box htarget | tuple htarget | lit htarget | fnPtr htarget
  | mutBorrow htarget | shrBorrow htarget | shrLoan htarget | adt htarget | cons htarget
  | consExists htarget | struct htarget | bot htarget | symbolic htarget | ifThenElse htarget
  | resLoan htarget | resBorrow htarget => simp at htarget

set_option hygiene false in
/-- The budget shift `hsh` of a single-child wrapper across `Value.dissolveAt`, restricted to
    the child. -/
local macro "dshift_unwrap" : tactic => `(tactic|
  exact hsh.unwrap (by simp only [Value.hiddenAdt])
    (by simp only [Value.dissolveAt, Value.hiddenAdt]) (by simp only [Value.retained])
    (by simp only [Value.dissolveAt, Value.retained]))

/-- The pointwise shifted budget split of a tuple all of whose components `vs` are rewritten
    into `ws`: `Ys'_i = Ys_i ⊎ (hidden(ws_i) − hidden(vs_i))`. -/
def LftMultiset.shiftSplit :
    List (Multiset Lifetime) → List Value → List Value → List (Multiset Lifetime)
  | Y :: Ys, v :: vs, w :: ws =>
      (Y + (w.hiddenOf - v.hiddenOf)) :: LftMultiset.shiftSplit Ys vs ws
  | _, _, _ => []

theorem LftMultiset.shiftSplit_length {Ys : List (Multiset Lifetime)} {vs ws : List Value}
    (h₁ : Ys.length = vs.length) (h₂ : ws.length = vs.length) :
    (LftMultiset.shiftSplit Ys vs ws).length = vs.length := by
  induction vs generalizing Ys ws with
  | nil =>
      cases Ys with
      | nil => simp [LftMultiset.shiftSplit]
      | cons => simp at h₁
  | cons v vs ih =>
      cases Ys with
      | nil => simp at h₁
      | cons Y Ys =>
          cases ws with
          | nil => simp at h₂
          | cons w ws =>
              simp only [List.length_cons, Nat.add_right_cancel_iff] at h₁ h₂
              simp only [LftMultiset.shiftSplit, List.length_cons, ih h₁ h₂]

theorem LftMultiset.shiftSplit_getElem {Ys : List (Multiset Lifetime)} {vs ws : List Value}
    {i : Nat} (hY : i < Ys.length) (hv : i < vs.length) (hw : i < ws.length)
    (hs : i < (LftMultiset.shiftSplit Ys vs ws).length) :
    (LftMultiset.shiftSplit Ys vs ws)[i] = Ys[i] + (ws[i].hiddenOf - vs[i].hiddenOf) := by
  induction vs generalizing Ys ws i with
  | nil => simp at hv
  | cons v vs ih =>
      cases Ys with
      | nil => simp at hY
      | cons Y Ys =>
          cases ws with
          | nil => simp at hw
          | cons w ws =>
              cases i with
              | zero => rfl
              | succ i =>
                  simp only [LftMultiset.shiftSplit, List.getElem_cons_succ]
                  exact ih (by simpa using hY) (by simpa using hv) (by simpa using hw)
                    (by simpa [LftMultiset.shiftSplit] using hs)

theorem LftMultiset.shiftSplit_sum {Ys : List (Multiset Lifetime)} {vs ws : List Value}
    (h₁ : Ys.length = vs.length) (h₂ : ws.length = vs.length)
    (hg : ∀ i (hv : i < vs.length) (hw : i < ws.length), vs[i].hiddenOf ≤ ws[i].hiddenOf) :
    lftBudgetSum (LftMultiset.shiftSplit Ys vs ws) + (vs.map Value.hiddenOf).sum =
      lftBudgetSum Ys + (ws.map Value.hiddenOf).sum := by
  induction vs generalizing Ys ws with
  | nil =>
      cases Ys with
      | nil =>
          cases ws with
          | nil => rfl
          | cons => simp at h₂
      | cons => simp at h₁
  | cons v vs ih =>
      cases Ys with
      | nil => simp at h₁
      | cons Y Ys =>
          cases ws with
          | nil => simp at h₂
          | cons w ws =>
              simp only [List.length_cons, Nat.add_right_cancel_iff] at h₁ h₂
              have h₀ : v.hiddenOf ≤ w.hiddenOf := hg 0 (by simp) (by simp)
              have ih' := ih h₁ h₂ (fun i hv hw => by
                have h := hg (i + 1) (by simpa using hv) (by simpa using hw)
                simpa only [List.getElem_cons_succ] using h)
              simp only [lftBudgetSum, LftMultiset.shiftSplit, List.map_cons,
                List.sum_cons] at ih' h₀ ⊢
              refine Multiset.ext.mpr fun γ => ?_
              have hc := congrArg (Multiset.count γ) ih'
              have hc₀ := Multiset.count_le_of_le γ h₀
              simp only [Multiset.count_add, Multiset.count_sub] at hc ⊢
              omega

/-- The pointwise shifted budget split of a tuple whose components are dissolved: the sum of the
    shifted budgets plus the sources' hidden lifetimes is the sum of the budgets plus the
    targets' hidden lifetimes. -/
private theorem dissolve_shiftZip_sum (ℓ₀ : LoanId) (v_f : Value) :
    ∀ (Ys : List (Multiset Lifetime)) (vs : List Value), Ys.length = vs.length →
      (∀ v ∈ vs, v.hiddenOf ≤ (Value.dissolveAt ℓ₀ v_f v).hiddenOf) →
      (List.zipWith (fun Y v => Y + ((Value.dissolveAt ℓ₀ v_f v).hiddenOf - v.hiddenOf))
          Ys vs).sum + (vs.map Value.hiddenOf).sum =
        Ys.sum + (vs.map fun v => (Value.dissolveAt ℓ₀ v_f v).hiddenOf).sum
  | [], [], _, _ => by simp
  | Y :: Ys, v :: vs, hlen, hg => by
      have ih := dissolve_shiftZip_sum ℓ₀ v_f Ys vs (by simpa using hlen)
        (fun w hw => hg w (List.mem_cons_of_mem _ hw))
      have hv := hg v List.mem_cons_self
      simp only [List.zipWith_cons_cons, List.sum_cons, List.map_cons]
      ext γ
      have h1 := congrArg (Multiset.count γ) ih
      have h2 := Multiset.count_le_of_le γ hv
      simp only [Multiset.count_add, Multiset.count_sub] at h1 ⊢
      omega
  | [], _ :: _, hlen, _ => by simp at hlen
  | _ :: _, [], hlen, _ => by simp at hlen

/-- Shrinking the excluded set of a retargeting keeps it. -/
theorem AlphaRetargetHidden.mono_set {Γ : BC.LftCtx} {S S' : Finset Lifetime}
    {Α Α' : BC.LftSet} (h : AlphaRetargetHidden Γ S Α Α') (hS : S' ⊆ S) :
    AlphaRetargetHidden Γ S' Α Α' := by
  intro β hβ
  rcases h β hβ with hdead | hmem | ⟨γ, hγ, hout, hle⟩
  case inl => exact Or.inl hdead
  case inr.inl => exact Or.inr (Or.inl hmem)
  case inr.inr => exact Or.inr (Or.inr ⟨γ, hγ, fun a ha has => hout a ha (hS has), hle⟩)

theorem Value.DissolveSide.mono_set {Γ : BC.LftCtx} {ℓ₀ : LoanId} {S S' : Finset Lifetime}
    {Α_w Α : BC.LftSet} {v : Value} (h : Value.DissolveSide Γ ℓ₀ S Α_w Α v) (hS : S' ⊆ S) :
    Value.DissolveSide Γ ℓ₀ S' Α_w Α v := by
  rcases h with h | h
  case inl => exact Or.inl (h.mono_set hS)
  case inr => exact Or.inr h

/-- **The structural forgettability transport, one step.** Forgettability is a
    judgement on the value alone, and `Value.WellFormed`'s `.var` clause states
    its forgettability obligation at the *fixed* index `∅` while the ambient
    well-formedness sits at `Α`. A `toBC` round trip therefore cannot rebuild
    that clause after the rewriting — `BC.Subtype.forgettable_left` ties the two
    indices — so the transport is done structurally, by induction on the
    forgettability derivation itself. The induction hypotheses are the
    forgettability half of `Value.dissolveAt_bundle`, at the ambient mode and at the
    permissive mode `true` (for the retained value of a cyclic mutable borrow).

    The budget moves by the shift `LftMultiset.ShiftLe Y Y' hidden(v) hidden(v')`
    (`v' = dissolveAt ℓ₀ v_f v`), as for `Value.EndWritePreserves`: the dissolve writes `v_f`,
    which may hide lifetimes, over a cyclic mutable loan, which hides none. A
    Forgettable-Tuple split is shifted pointwise (`dissolve_shiftZip_sum`), which needs the
    hidden lists of `v'` pairwise distinct (`hidden(v')` is then the sum over the
    components).

    The forgettability judgement is `ForgettableU` (the binding budget `U` is unchanged) in any
    context `Γx` binding nothing above the well-formedness context `Γ` (`DissolveCtx`; it may
    consume lifetimes, as the contexts of HasType-Bot do): Forgettable-Adt checks the fields in
    `Γx ∪ {μ ≤ η⃗}`. The chain steps prepended at mutable borrows and reserved loans are the
    extended image steps `Value.extSubtype_dissolveAt` in `kill(Γx, β)`, and
    `Value.DissolveSide` retargets in `Γx.ctx` with witnesses outside a fixed set `S` covering
    the target budget and the hidden lifetimes of the rewritten value, so that the field
    budgets `hidden(dissolveAt ℓ₀ v_f vs[k])` of a folded ADT value stay inside `S`. -/
private theorem Value.forgettable_dissolveAt_step {Γ : LftCtx} {Α_l : BC.LftSet} {allowDead : Bool}
    {Λ : Finset LoanId}
    {ℓ₀ : LoanId} {τ_f : BC.Value} {τs : List BC.Value} {v_c v_f : Value}
    (hD : D.WellFormed)
    (hdata : Value.DissolveData D Δ Γ Λ ℓ₀ τ_f τs v_c v_f Α_l allowDead)
    {Γv : LftCtx} (hvf : v_f.AllValidLifetimes Γv)
    {n : Nat}
    (ihf : ∀ m, m < n →
      ∀ {w : Value} {Γx : BC.ExtLftCtx} {S : Finset Lifetime} {Α_w Α' : BC.LftSet}
        {Y Y' U : Multiset Lifetime} {inside : Bool} {μ' : Option Lifetime},
      w.WellFormed D Δ Γ Α_w allowDead →
      Value.DissolveOcc Γ ℓ₀ τ_f τs Α_l Α_w w →
      Value.DissolveSide Γx.ctx ℓ₀ S Α_w Α' w →
      sizeOf w = m →
      LftMultiset.ShiftLe Y Y' w.hiddenOf (Value.dissolveAt ℓ₀ v_f w).hiddenOf →
      (Value.dissolveAt ℓ₀ v_f w).HiddenDistinct →
      ForgettableU D Δ Γx μ' Α' Y U inside w → w.AllValidLifetimes Γv →
      DissolveCtx Γ Γx → Y'.toFinset ⊆ S → (Value.dissolveAt ℓ₀ v_f w).hiddenOf.toFinset ⊆ S →
      ForgettableU D Δ Γx μ' Α' Y' U inside (Value.dissolveAt ℓ₀ v_f w))
    (ihfT : ∀ m, m < n →
      ∀ {w : Value} {Γx : BC.ExtLftCtx} {S : Finset Lifetime} {Α_w Α' : BC.LftSet}
        {Y Y' U : Multiset Lifetime} {inside : Bool} {μ' : Option Lifetime},
      w.WellFormed D Δ Γ Α_w true →
      Value.DissolveOcc Γ ℓ₀ τ_f τs Α_l Α_w w →
      Value.DissolveSide Γx.ctx ℓ₀ S Α_w Α' w →
      sizeOf w = m →
      LftMultiset.ShiftLe Y Y' w.hiddenOf (Value.dissolveAt ℓ₀ v_f w).hiddenOf →
      (Value.dissolveAt ℓ₀ v_f w).HiddenDistinct →
      ForgettableU D Δ Γx μ' Α' Y U inside w → w.AllValidLifetimes Γv →
      DissolveCtx Γ Γx → Y'.toFinset ⊆ S → (Value.dissolveAt ℓ₀ v_f w).hiddenOf.toFinset ⊆ S →
      ForgettableU D Δ Γx μ' Α' Y' U inside (Value.dissolveAt ℓ₀ v_f w))
    {v : Value} (hsize : sizeOf v = n) {Γx : BC.ExtLftCtx} {S : Finset Lifetime}
    {Α_w Α : BC.LftSet} {Y Y' U : Multiset Lifetime} {inside : Bool} {μ : Option Lifetime}
    (hwf : v.WellFormed D Δ Γ Α_w allowDead)
    (hunique : Value.DissolveOcc Γ ℓ₀ τ_f τs Α_l Α_w v)
    (hside : Value.DissolveSide Γx.ctx ℓ₀ S Α_w Α v)
    (hsh : LftMultiset.ShiftLe Y Y' v.hiddenOf (Value.dissolveAt ℓ₀ v_f v).hiddenOf)
    (hdist : (Value.dissolveAt ℓ₀ v_f v).HiddenDistinct)
    (hf : ForgettableU D Δ Γx μ Α Y U inside v) (hval : v.AllValidLifetimes Γv)
    (hΓx : DissolveCtx Γ Γx) (hYS : Y'.toFinset ⊆ S)
    (hcovS : (Value.dissolveAt ℓ₀ v_f v).hiddenOf.toFinset ⊆ S) :
    ForgettableU D Δ Γx μ Α Y' U inside (Value.dissolveAt ℓ₀ v_f v) := by
  have hΞ : BC.Ctx.Le Γ Γx.ctx := hΓx.2
  have hcovR : ∀ {P : PathElems} {c : Value}, Read (Value.dissolveAt ℓ₀ v_f v) P c →
      c.hiddenOf.toFinset ⊆ S := fun hr =>
    (Multiset.toFinset_subset.mpr (Multiset.subset_of_le hr.hiddenOf_le)).trans hcovS
  cases hf with
  | @ifThenElse _ _ Α _ _ inside source inner s b τ_i_0 τ hv hc ht =>
      subst hv
      have hshc : LftMultiset.ShiftLe Y Y' inner.hiddenOf
          (Value.dissolveAt ℓ₀ v_f inner).hiddenOf := by dshift_unwrap
      exact .ifThenElse rfl
        (ihf (sizeOf inner) (by simp at hsize; omega) hwf.1
          (fun hr => hunique (.ifThenElse rfl rfl hr))
          (hside.step (fun _ _ hr => ⟨_, .ifThenElse rfl rfl hr⟩)) rfl hshc
          (hdist.read (.ifThenElse rfl rfl (.base rfl rfl))) hc hval.1 hΓx hYS (hcovR (.ifThenElse rfl rfl (.base rfl rfl)))) ht
  | @resLoan _ _ Α _ _ inside source current res vis ℓ a₀ b₀ α β p f ss Y₁ hv hY₁ hcs hty hnfc hc
      hfuture =>
      subst hv
      have hocc : Value.DissolveOcc Γ ℓ₀ τ_f τs Α_l
          (BC.LftSet.filterLe Γ (some a₀) Α_w) current :=
        fun hr => hunique (.resLoan rfl rfl hr)
      have hshc : LftMultiset.ShiftLe Y Y' current.hiddenOf
          (Value.dissolveAt ℓ₀ v_f current).hiddenOf := by dshift_unwrap
      obtain ⟨hst, hnfc'⟩ := Value.extSubtype_dissolveAt hdata.restoredToBC _ rfl hwf.2.2.2.1
        hocc.toUnique (Α := ∅) (hΓx.killCtx _) hnfc
      exact .resLoan rfl hY₁ hcs (Chain.cons hst hty) hnfc'
        (ihf (sizeOf current) (by simp at hsize; omega) hwf.2.2.2.1 hocc
          (hside.filterLe_ctx hΞ (some a₀) (fun _ _ hr => ⟨_, .resLoan rfl rfl hr⟩)) rfl hshc
          (hdist.read (.resLoan rfl rfl (.base rfl rfl))) hc hval.2.2.2.2.1 hΓx hYS (hcovR (.resLoan rfl rfl (.base rfl rfl))))
        hfuture
  | resBorrow hv hfT hfF =>
      subst hv
      exact .resBorrow rfl hfT hfF
  | cyclicResBorrow hv hf => subst hv; exact .cyclicResBorrow rfl hf
  | cyclicResLoan hv hf => subst hv; exact .cyclicResLoan rfl hf
  | @ghost _ _ Α _ _ inside source current ηs hv hc =>
      subst hv
      have hshc : LftMultiset.ShiftLe Y Y' current.hiddenOf
          (Value.dissolveAt ℓ₀ v_f current).hiddenOf :=
        hsh.unwrapR (R := ηs) (by simp only [Value.hiddenAdt])
          (by simp only [Value.dissolveAt, Value.hiddenAdt]) (by simp only [Value.retained])
          (by simp only [Value.dissolveAt, Value.retained])
      exact .ghost rfl
        (ihf (sizeOf current) (by simp at hsize; omega) hwf
          (fun hr => hunique (.ghost rfl rfl hr))
          (hside.step (fun _ _ hr => ⟨_, .ghost rfl rfl hr⟩)) rfl hshc
          (hdist.read (.ghost rfl rfl (.base rfl rfl))) hc hval hΓx hYS (hcovR (.ghost rfl rfl (.base rfl rfl))))
  | @activatedResLoan _ _ Α _ _ inside source current α β p c f ηs hv hnf hloan hc =>
      subst hv
      have hshc : LftMultiset.ShiftLe Y Y' current.hiddenOf
          (Value.dissolveAt ℓ₀ v_f current).hiddenOf :=
        hsh.unwrapR (R := ηs) (by simp only [Value.hiddenAdt])
          (by simp only [Value.dissolveAt, Value.hiddenAdt]) (by simp only [Value.retained])
          (by simp only [Value.dissolveAt, Value.retained])
      exact .activatedResLoan rfl hnf hloan
        (ihf (sizeOf current) (by simp at hsize; omega) hwf.2.2.1
          (fun hr => hunique (.activatedResLoan rfl rfl hr))
          (hside.step (fun _ _ hr => ⟨_, .activatedResLoan rfl rfl hr⟩)) rfl
          hshc
          (hdist.read (.activatedResLoan rfl rfl (.base rfl rfl))) hc hval.2.2.1 hΓx hYS (hcovR (.activatedResLoan rfl rfl (.base rfl rfl))))
  | @activatedResBorrow _ _ Α _ _ inside source current α β p f hv ht hc =>
      subst hv
      have hshc : LftMultiset.ShiftLe Y Y' current.hiddenOf
          (Value.dissolveAt ℓ₀ v_f current).hiddenOf := by dshift_unwrap
      exact .activatedResBorrow rfl ht
        (ihf (sizeOf current) (by simp at hsize; omega) hwf.2.1
          (fun hr => hunique (.activatedResBorrow rfl rfl hr))
          (hside.step (fun _ _ hr => ⟨_, .activatedResBorrow rfl rfl hr⟩)) rfl
          hshc
          (hdist.read (.activatedResBorrow rfl rfl (.base rfl rfl))) hc hval.2.2.1 hΓx hYS (hcovR (.activatedResBorrow rfl rfl (.base rfl rfl))))
  | @var _ _ _ _ _ _ _ inner name hv hconstraint =>
      subst hv
      simp only [Value.dissolveAt]
      exact .var rfl hconstraint
  | lit hv =>
      subst hv
      simp only [Value.dissolveAt]
      exact .lit rfl
  | fnPtr hv =>
      subst hv
      simp only [Value.dissolveAt]
      exact .fnPtr rfl
  | @tuple _ _ _ _ _ _ _ vs Ys Us hv hlenY hsum hfund hlenU hsumU hUs hcomponents =>
      subst hv
      have hdist' : (Value.tuple (vs.map (Value.dissolveAt ℓ₀ v_f))).HiddenDistinct := by
        simpa only [Value.dissolveAt, Values.dissolveAt_eq_map] using hdist
      have hg : ∀ w ∈ vs, w.hiddenOf ≤ (Value.dissolveAt ℓ₀ v_f w).hiddenOf :=
        fun w _ => (Value.HiddenGrows.dissolveAt ℓ₀ v_f w).le
      have hlenZ : (List.zipWith (fun Y v => Y + ((Value.dissolveAt ℓ₀ v_f v).hiddenOf -
          v.hiddenOf)) Ys vs).length = (vs.map (Value.dissolveAt ℓ₀ v_f)).length := by
        simp [hlenY]
      have hZ : ∀ i (hiY : i < Ys.length) (hiv : i < vs.length)
          (hiZ : i < (List.zipWith (fun Y v => Y + ((Value.dissolveAt ℓ₀ v_f v).hiddenOf -
            v.hiddenOf)) Ys vs).length),
          (List.zipWith (fun Y v => Y + ((Value.dissolveAt ℓ₀ v_f v).hiddenOf - v.hiddenOf))
            Ys vs)[i] = Ys[i] + ((Value.dissolveAt ℓ₀ v_f vs[i]).hiddenOf - vs[i].hiddenOf) :=
        fun i _ _ _ => List.getElem_zipWith ..
      have hsumZ : lftBudgetSum (List.zipWith (fun Y v => Y + ((Value.dissolveAt ℓ₀ v_f v).hiddenOf -
          v.hiddenOf)) Ys vs) ≤ Y' := by
        have hsumEq := dissolve_shiftZip_sum ℓ₀ v_f Ys vs hlenY hg
        have hle := Value.hiddenOf_tuple_le vs
        have htw := hdist'.hiddenOf_tuple
        rw [List.map_map] at htw
        refine Multiset.le_iff_count.mpr fun γ => ?_
        have h1 := congrArg (Multiset.count γ) hsumEq
        have h2 := Multiset.count_le_of_le γ hle
        have h3 := congrArg (Multiset.count γ) htw
        have h4 := Multiset.count_le_of_le γ hsum
        have h5 := hsh γ
        simp only [Multiset.count_add, lftBudgetSum] at h1 h4 ⊢
        simp only [Value.dissolveAt, Values.dissolveAt_eq_map, Function.comp_def] at h5 h3
        omega
      simp only [Value.dissolveAt, Values.dissolveAt_eq_map]
      refine .tuple (Us := Us) rfl hlenZ hsumZ ?_ (by simp [hlenU]) hsumU ?_ ?_
      · intro i hi hi'
        have hiv : i < vs.length := by simpa using hi
        have hiY : i < Ys.length := by omega
        rw [hZ i hiY hiv hi', List.getElem_map]
        have hf := hfund i hiv hiY
        have hgi := hg vs[i] (List.getElem_mem hiv)
        refine Multiset.le_iff_count.mpr fun γ => ?_
        have h1 := Multiset.count_le_of_le γ hf
        have h2 := Multiset.count_le_of_le γ hgi
        simp only [Multiset.count_add, Multiset.count_sub]
        omega
      · intro i hi hi'
        have hiY : i < Ys.length := by omega
        have hiv : i < vs.length := by omega
        rw [hZ i hiY hiv hi']
        exact (hUs i hi hiY).trans (Multiset.le_add_right _ _)
      · intro i hi hi' hiU
        have hiv : i < vs.length := by simpa using hi
        have hiY : i < Ys.length := by omega
        rw [hZ i hiY hiv hi', List.getElem_map]
        have hgi := hg vs[i] (List.getElem_mem hiv)
        have hshi : LftMultiset.ShiftLe Ys[i]
            (Ys[i] + ((Value.dissolveAt ℓ₀ v_f vs[i]).hiddenOf - vs[i].hiddenOf))
            vs[i].hiddenOf (Value.dissolveAt ℓ₀ v_f vs[i]).hiddenOf := fun γ => by
          have h2 := Multiset.count_le_of_le γ hgi
          simp only [Multiset.count_add, Multiset.count_sub]
          omega
        have hdi : (Value.dissolveAt ℓ₀ v_f vs[i]).HiddenDistinct := by
          have h := hdist'.read (.fieldTuple rfl
            (List.getElem?_eq_getElem (by simpa using hiv)) rfl (.base rfl rfl))
          simpa only [List.getElem_map] using h
        have hlt : sizeOf vs[i] < n := by
          have := List.sizeOf_lt_of_mem (List.getElem_mem hiv)
          simp only [Value.tuple.sizeOf_spec] at hsize
          omega
        exact ihf (sizeOf vs[i]) hlt (Values.WellFormed.get hwf i hiv)
          (hunique.fieldTuple hiv)
          (hside.step (fun _ _ hr => ⟨_, .fieldTuple rfl (List.getElem?_eq_getElem hiv) rfl hr⟩))
          rfl hshi hdi (hcomponents i hiv hiY hiU)
          (Values.AllValidLifetimes.get hval i hiv) hΓx
          ((Multiset.toFinset_subset.mpr (Multiset.subset_of_le
              ((hZ i hiY hiv hi' ▸ lftBudgetSum_ge hi').trans hsumZ))).trans hYS)
          (by
            have h := hcovR (P := [.field i]) (c := (vs.map (Value.dissolveAt ℓ₀ v_f))[i]'hi)
              (by
                simp only [Value.dissolveAt, Values.dissolveAt_eq_map]
                exact .fieldTuple rfl (List.getElem?_eq_getElem hi) rfl (.base rfl rfl))
            simpa only [List.getElem_map] using h)
  | @mutBorrow _ _ _ _ _ _ _ inner ℓ β₀ β τ_p_0 τ_p Y₁ hv hY₁ hcs hsub hnfc hinner =>
      subst hv
      have hunique_inner : Value.DissolveOcc Γ ℓ₀ τ_f τs Α_l
          (BC.LftSet.filterLe Γ (some β₀) Α_w) inner :=
        fun hread => hunique (.derefMutBorrow rfl rfl hread)
      have hshc : LftMultiset.ShiftLe Y Y' inner.hiddenOf
          (Value.dissolveAt ℓ₀ v_f inner).hiddenOf := by dshift_unwrap
      have hdistc : (Value.dissolveAt ℓ₀ v_f inner).HiddenDistinct :=
        hdist.read (.derefMutBorrow rfl rfl (.base rfl rfl))
      simp only [Value.dissolveAt]
      obtain ⟨hst, hnfc'⟩ := Value.extSubtype_dissolveAt hdata.restoredToBC _ rfl hwf.2.2.2.1
        hunique_inner.toUnique (Α := ∅) (hΓx.killCtx _) hnfc
      refine .mutBorrow rfl hY₁ hcs ?_ hnfc' ?_
      · exact Chain.cons hst hsub
      · exact ihf (sizeOf inner)
          (by
            simp only [Value.mutBorrow.sizeOf_spec] at hsize
            omega)
          hwf.2.2.2.1 hunique_inner
          (hside.filterLe_ctx hΞ (some β₀) (fun _ _ hr => ⟨_, .derefMutBorrow rfl rfl hr⟩))
          rfl hshc hdistc hinner hval.2.2.2.2 hΓx hYS (hcovR (.derefMutBorrow rfl rfl (.base rfl rfl)))
  | deadMutBorrow hv hnf =>
      subst hv
      exact .deadMutBorrow rfl hnf
  | mutLoan hv hbc =>
      subst hv
      simp only [Value.dissolveAt]
      exact .mutLoan rfl hbc
  | @cyclicMutLoan _ _ _ _ _ _ _ vis ℓ Α_c β τ'_f τ's hv hbc =>
      subst hv
      by_cases hℓ : ℓ = ℓ₀
      · obtain ⟨rfl, rfl, hkept⟩ :=
          hunique (Q := []) (.base rfl (by rw [hℓ]))
        have hret : AlphaRetargetHidden Γx.ctx S Α_l Α := by
          rcases hside with hside | habs
          case inl =>
            exact hside.of_kept_left fun β hβ => (hkept β hβ).imp hΞ.lftDead id
          case inr => exact absurd (.base rfl (by rw [hℓ])) habs
        -- TODO(exadt-w3): the restored value `v_f` (well formed at `Α_l`, `hdata.restoredWf`;
        -- `hret` retargets `Α_l` into `Α`) is forgettable at `(μ, Α, Y', inside)`, wrapped in a
        -- fake mutable loan of `β` when `vis`. The leaf premise `hbc` is `chain_forget` of
        -- `mutLoan β latest(τ'_f, τ⃗')` with `v_f.toBC = latest(τ'_f, τ⃗')`: needs the inversion
        -- of `chain_forget` at a mutable-loan head (BC forgettability of the future type after
        -- the chain, and the guard `inside = true ∨ β dead` of Forgettable-FakeMutableLoan),
        -- then `transportForgettableBackward_budget_w` with `hret` (and `hidden(v_f) ≤ Y'`),
        -- in the forgettability context `Γx` above the well-formedness context `Γ`.
        sorry
      · simp only [Value.dissolveAt, hℓ, ↓reduceIte]
        exact .cyclicMutLoan rfl hbc
  | @cyclicMutBorrow _ _ _ _ _ _ _ inner ℓ Α_c β τ_p_0 τ_p τ_c_0 τ_c Y₁ hv hY₁ hcs hsub hin =>
      subst hv
      by_cases hℓ : ℓ = ℓ₀
      · simp only [Value.dissolveAt, hℓ, ↓reduceIte]
        exact .deadMutBorrow rfl (fun _ h => nomatch h)
      · have hdistc : (Value.dissolveAt ℓ₀ v_f inner).HiddenDistinct := by
          simp only [Value.dissolveAt, hℓ, ↓reduceIte] at hdist
          exact hdist.read (.cyclicMutBorrow rfl rfl (.base rfl rfl))
        simp only [Value.dissolveAt, hℓ, ↓reduceIte]
        have hocc : Value.DissolveOcc Γ ℓ₀ τ_f τs Α_l Α_c inner :=
          fun hread => hunique (.cyclicMutBorrow rfl rfl hread)
        have hshc : LftMultiset.ShiftLe Y Y' inner.hiddenOf
            (Value.dissolveAt ℓ₀ v_f inner).hiddenOf :=
          hsh.unwrap (by simp only [Value.hiddenAdt])
            (by simp only [Value.dissolveAt, hℓ, ↓reduceIte, Value.hiddenAdt])
            (by simp only [Value.retained])
            (by simp only [Value.dissolveAt, hℓ, ↓reduceIte, Value.retained])
        have hcovc : (Value.dissolveAt ℓ₀ v_f inner).hiddenOf.toFinset ⊆ S := by
          have h := hcovS
          simp only [Value.dissolveAt, hℓ, ↓reduceIte] at h
          exact (Multiset.toFinset_subset.mpr (Multiset.subset_of_le
            (Read.hiddenOf_le (v := .cyclicMutBorrow ℓ Α_c β τ_p_0 τ_p τ_c_0 τ_c
              (Value.dissolveAt ℓ₀ v_f inner)) (.cyclicMutBorrow rfl rfl (.base rfl rfl))))).trans h
        have hg := (Value.HiddenGrows.dissolveAt ℓ₀ v_f inner).le
        exact .cyclicMutBorrow rfl hY₁ hcs hsub
          ((ihfT (sizeOf inner) (by simp at hsize ⊢; omega) hwf.2.2.2.1 hocc .tied rfl
            (LftMultiset.ShiftLe.add_own (hshc.mono hg)) hdistc hin hval.2.2.2.2.2.2 hΓx
            (by rw [Multiset.toFinset_add]; exact Finset.union_subset hcovc hYS) hcovc).mono_budget
            le_rfl (add_le_add hg le_rfl))
  | @virtualMutLoan _ _ _ _ _ _ _ inner β₀ β τ'_f τ's hv hbc hinner =>
      subst hv
      have hshc : LftMultiset.ShiftLe Y Y' inner.hiddenOf
          (Value.dissolveAt ℓ₀ v_f inner).hiddenOf := by dshift_unwrap
      have hdistc : (Value.dissolveAt ℓ₀ v_f inner).HiddenDistinct :=
        hdist.read (.virtualMutLoan rfl rfl (.base rfl rfl))
      simp only [Value.dissolveAt]
      refine .virtualMutLoan rfl hbc ?_
      have hinnerWf : inner.WellFormed D Δ Γ Α_w allowDead := by
        simp only [Value.WellFormed] at hwf
        exact hwf.1
      exact ihf (sizeOf inner)
        (by
          simp only [Value.virtualMutLoan.sizeOf_spec] at hsize
          omega)
        hinnerWf
        (fun hread => hunique (.virtualMutLoan rfl rfl hread))
        (hside.step (fun _ _ hread => ⟨_, .virtualMutLoan rfl rfl hread⟩))
        rfl hshc hdistc hinner hval.2.2.1 hΓx hYS (hcovR (.virtualMutLoan rfl rfl (.base rfl rfl)))
  | @fakeMutLoan _ _ _ _ _ _ _ inner β hv hallow hinner =>
      subst hv
      have hshc : LftMultiset.ShiftLe Y Y' inner.hiddenOf
          (Value.dissolveAt ℓ₀ v_f inner).hiddenOf := by dshift_unwrap
      have hdistc : (Value.dissolveAt ℓ₀ v_f inner).HiddenDistinct :=
        hdist.read (.fakeMutLoan rfl rfl (.base rfl rfl))
      simp only [Value.dissolveAt]
      refine .fakeMutLoan rfl hallow ?_
      exact ihf (sizeOf inner)
        (by
          simp only [Value.fakeMutLoan.sizeOf_spec] at hsize
          omega)
        hwf
        (fun hread => hunique (.fakeMutLoan rfl rfl hread))
        (hside.step (fun _ _ hread => ⟨_, .fakeMutLoan rfl rfl hread⟩))
        rfl hshc hdistc hinner hval.2 hΓx hYS (hcovR (.fakeMutLoan rfl rfl (.base rfl rfl)))
  | @shrLoan _ _ _ _ _ _ _ inner vis ℓ β hv hallow hinner =>
      subst hv
      have hshc : LftMultiset.ShiftLe Y Y' inner.hiddenOf
          (Value.dissolveAt ℓ₀ v_f inner).hiddenOf := by dshift_unwrap
      have hdistc : (Value.dissolveAt ℓ₀ v_f inner).HiddenDistinct :=
        hdist.read (.shrLoan rfl rfl (.base rfl rfl))
      simp only [Value.dissolveAt]
      refine .shrLoan rfl hallow ?_
      exact ihf (sizeOf inner)
        (by
          simp only [Value.shrLoan.sizeOf_spec] at hsize
          omega)
        hwf.2
        (fun hread => hunique (.shrLoan rfl rfl hread))
        (hside.shrLoan (fun _ _ hread => ⟨_, .shrLoan rfl rfl hread⟩))
        rfl hshc hdistc hinner hval.2 hΓx hYS (hcovR (.shrLoan rfl rfl (.base rfl rfl)))
  | shrBorrow hv =>
      subst hv
      simp only [Value.dissolveAt]
      exact .shrBorrow rfl
  | deadShrBorrow hv =>
      subst hv
      exact .deadShrBorrow rfl
  | @box _ _ _ _ _ _ _ inner hv hinner =>
      subst hv
      have hshc : LftMultiset.ShiftLe Y Y' inner.hiddenOf
          (Value.dissolveAt ℓ₀ v_f inner).hiddenOf := by dshift_unwrap
      have hdistc : (Value.dissolveAt ℓ₀ v_f inner).HiddenDistinct :=
        hdist.read (.derefBox rfl rfl (.base rfl rfl))
      simp only [Value.dissolveAt]
      refine .box rfl ?_
      exact ihf (sizeOf inner)
        (by
          simp only [Value.box.sizeOf_spec] at hsize
          omega)
        hwf
        (fun hread => hunique (.derefBox rfl rfl hread))
        (hside.step (fun _ _ hread => ⟨_, .derefBox rfl rfl hread⟩))
        rfl hshc hdistc hinner hval hΓx hYS (hcovR (.derefBox rfl rfl (.base rfl rfl)))
  | @adt _ _ _ _ _ _ _ T T_d nc cons αs σs vs ηs γs Γ' Ys Us hv hd hlenα hlenτ hm
      hlenvs hclause hnil hγ hγcs hΓ' hlenY hlenU hsum hroot hUs hfields =>
      subst hv hΓ'
      have hdist' : (Value.adt T nc cons αs σs (vs.map (Value.dissolveAt ℓ₀ v_f)) ηs).HiddenDistinct := by
        simpa only [Value.dissolveAt, Values.dissolveAt_eq_map] using hdist
      have hg : ∀ w ∈ vs, w.hiddenOf ≤ (Value.dissolveAt ℓ₀ v_f w).hiddenOf :=
        fun w _ => (Value.HiddenGrows.dissolveAt ℓ₀ v_f w).le
      have hvsVal : Values.AllValidLifetimes Γv vs := by
        cases αs with
        | none => exact hval.1
        | some _ => exact hval.2.2.1
      have hcovk : ∀ k (hk : k < vs.length),
          (Value.dissolveAt ℓ₀ v_f vs[k]).hiddenOf.toFinset ⊆ S := fun k hk => by
        have h := hcovR (P := [.field k])
          (c := (vs.map (Value.dissolveAt ℓ₀ v_f))[k]'(by simpa using hk)) (by
            simp only [Value.dissolveAt, Values.dissolveAt_eq_map]
            exact .fieldAdt rfl (List.getElem?_eq_getElem (by simpa using hk)) rfl (.base rfl rfl))
        simpa only [List.getElem_map] using h
      -- the transport of a field, at any budget `Y'_k` inside `S`
      have hfield : ∀ k (hk : k < vs.length) (hkY : k < Ys.length) (hkU : k < Us.length)
          (Yk : Multiset Lifetime),
          LftMultiset.ShiftLe Ys[k] Yk vs[k].hiddenOf (Value.dissolveAt ℓ₀ v_f vs[k]).hiddenOf →
          Yk.toFinset ⊆ S →
          ForgettableU D Δ ((Γx.extendC (BC.LftOptConstraint.leEach μ ηs ∪
            BC.LftOptConstraint.leEach μ γs)).withConsumed
            (if cons = true then (Γx.extendC (BC.LftOptConstraint.leEach μ ηs ∪
              BC.LftOptConstraint.leEach μ γs)).consumed else ∅)) μ Α Yk Us[k] inside (Value.dissolveAt ℓ₀ v_f vs[k]) := by
        intro k hk hkY hkU Yk hshk hsubk
        have hlt : sizeOf vs[k] < n := by
          have := List.sizeOf_lt_of_mem (List.getElem_mem hk)
          simp only [Value.adt.sizeOf_spec] at hsize
          omega
        have hdk : (Value.dissolveAt ℓ₀ v_f vs[k]).HiddenDistinct := by
          have h := hdist'.read (.fieldAdt rfl
            (List.getElem?_eq_getElem (by simpa using hk)) rfl (.base rfl rfl))
          simpa only [List.getElem_map] using h
        exact ihf (sizeOf vs[k]) hlt (Values.WellFormed.get hwf.2.1 k hk)
          (hunique.fieldAdt hk)
          ((hside.step (fun _ _ hr => ⟨_, .fieldAdt rfl (List.getElem?_eq_getElem hk) rfl hr⟩)
            ).ctxLe (BC.ExtLftCtx.ctxLe_extendC Γx _))
          rfl hshk hdk (hfields k hk hkY hkU) (Values.AllValidLifetimes.get hvsVal k hk)
          ((hΓx.extendCCtx _).withConsumedCtx _) hsubk (hcovk k hk)
      simp only [Value.dissolveAt, Values.dissolveAt_eq_map]
      cases cons with
      | false =>
        refine .adt (Ys := vs.map fun w => (Value.dissolveAt ℓ₀ v_f w).hiddenOf) (Us := Us)
          rfl hd hlenα hlenτ hm (by simpa using hlenvs) hclause hnil hγ hγcs rfl (by simp) (by simp [hlenU])
          (fun hc => absurd hc (by simp)) (fun _ k hk hk' => by simp) (fun k hk hk' => ?_)
          (fun k hk hk' hk'' => ?_)
        · have hkv : k < vs.length := by omega
          have hkY : k < Ys.length := by omega
          simp only [List.getElem_map]
          have hroot' := hroot rfl k hkv hkY
          exact (hUs k hk hkY).trans (hroot' ▸ hg vs[k] (List.getElem_mem hkv))
        · have hkv : k < vs.length := by simpa using hk
          have hkY : k < Ys.length := by omega
          have hroot' := hroot rfl k hkv hkY
          simp only [List.getElem_map]
          exact hfield k hkv hkY hk'' _ (by rw [hroot']; exact LftMultiset.ShiftLe.root _ _)
            (hcovk k hkv)
      | true =>
        obtain ⟨hsumY, hsumU, hfund⟩ := hsum rfl
        have hlenZ : (List.zipWith (fun Y v => Y + ((Value.dissolveAt ℓ₀ v_f v).hiddenOf -
            v.hiddenOf)) Ys vs).length = (vs.map (Value.dissolveAt ℓ₀ v_f)).length := by
          simp [hlenY]
        have hZ : ∀ i (hiY : i < Ys.length) (hiv : i < vs.length)
            (hiZ : i < (List.zipWith (fun Y v => Y + ((Value.dissolveAt ℓ₀ v_f v).hiddenOf -
              v.hiddenOf)) Ys vs).length),
            (List.zipWith (fun Y v => Y + ((Value.dissolveAt ℓ₀ v_f v).hiddenOf - v.hiddenOf))
              Ys vs)[i] = Ys[i] + ((Value.dissolveAt ℓ₀ v_f vs[i]).hiddenOf - vs[i].hiddenOf) :=
          fun i _ _ _ => List.getElem_zipWith ..
        have hsumZ : lftBudgetSum (List.zipWith (fun Y v => Y +
            ((Value.dissolveAt ℓ₀ v_f v).hiddenOf - v.hiddenOf)) Ys vs) ≤ Y' := by
          have hsumEq := dissolve_shiftZip_sum ℓ₀ v_f Ys vs hlenY hg
          have hle := Value.hiddenOf_adt_le T nc true αs σs vs ηs
          have htw := hdist'.hiddenOf_adt
          rw [List.map_map] at htw
          refine Multiset.le_iff_count.mpr fun γ => ?_
          have h1 := congrArg (Multiset.count γ) hsumEq
          have h2 := Multiset.count_le_of_le γ hle
          have h3 := congrArg (Multiset.count γ) htw
          have h4 := Multiset.count_le_of_le γ hsumY
          have h5 := hsh γ
          simp only [Multiset.count_add, lftBudgetSum] at h1 h2 h3 h4 ⊢
          simp only [Value.dissolveAt, Values.dissolveAt_eq_map, Function.comp_def] at h5 h3
          omega
        refine .adt (Us := Us) (Ys := List.zipWith (fun Y v => Y +
            ((Value.dissolveAt ℓ₀ v_f v).hiddenOf - v.hiddenOf)) Ys vs)
          rfl hd hlenα hlenτ hm (by simpa using hlenvs) hclause hnil hγ hγcs rfl hlenZ (by simp [hlenU])
          (fun _ => ⟨hsumZ, hsumU, fun k hk hk' => ?_⟩) (fun hc => absurd hc (by simp))
          (fun k hk hk' => ?_) (fun k hk hk' hk'' => ?_)
        · have hkv : k < vs.length := by simpa using hk
          have hkY : k < Ys.length := by omega
          rw [hZ k hkY hkv hk', List.getElem_map]
          have hf := hfund k hkv hkY
          have hgk := hg vs[k] (List.getElem_mem hkv)
          refine Multiset.le_iff_count.mpr fun γ => ?_
          have h1 := Multiset.count_le_of_le γ hf
          have h2 := Multiset.count_le_of_le γ hgk
          simp only [Multiset.count_add, Multiset.count_sub]
          omega
        · have hkY : k < Ys.length := by omega
          have hkv : k < vs.length := by omega
          rw [hZ k hkY hkv hk']
          exact (hUs k hk hkY).trans (Multiset.le_add_right _ _)
        · have hkv : k < vs.length := by simpa using hk
          have hkY : k < Ys.length := by omega
          rw [hZ k hkY hkv hk', List.getElem_map]
          have hgk := hg vs[k] (List.getElem_mem hkv)
          refine hfield k hkv hkY hk'' _ (fun γ => ?_) ?_
          · have h2 := Multiset.count_le_of_le γ hgk
            simp only [Multiset.count_add, Multiset.count_sub]
            omega
          · exact (Multiset.toFinset_subset.mpr (Multiset.subset_of_le
              ((hZ k hkY hkv hk' ▸ lftBudgetSum_ge hk').trans hsumZ))).trans hYS
  | @bot _ _ _ _ _ _ _ inner τ hv =>
      subst hv
      cases inner with
      | none => exact .bot rfl
      | some inner => exact .bot rfl

/-- The hidden lifetimes the dissolve adds to a value (`Value.HiddenGrows.dissolveAt`). -/
noncomputable def Value.dissolveGrowth (ℓ₀ : LoanId) (v_f v : Value) : Multiset Lifetime :=
  (Value.dissolveAt ℓ₀ v_f v).hiddenOf - v.hiddenOf

theorem Value.hiddenOf_dissolveAt_eq (ℓ₀ : LoanId) (v_f v : Value) :
    (Value.dissolveAt ℓ₀ v_f v).hiddenOf = v.hiddenOf + Value.dissolveGrowth ℓ₀ v_f v :=
  (add_tsub_cancel_of_le (Value.HiddenGrows.dissolveAt ℓ₀ v_f v).le).symm

/-- The dissolve only grows the hidden lifetimes held by the root. -/
theorem Value.own_le_dissolveAt (ℓ₀ : LoanId) (v_f v : Value) :
    (v.own : Multiset Lifetime) ≤ ((Value.dissolveAt ℓ₀ v_f v).own : Multiset Lifetime) := by
  cases v with
  | adt T n cons αs τs vs ηs =>
      cases cons with
      | true => simp [Value.dissolveAt, Value.own]
      | false =>
        simp only [Value.own, Multiset.coe_nil]
        exact Multiset.zero_le _
  | deadMutBorrow => simp [Value.dissolveAt, Value.own]
  | activatedResLoan => simp [Value.dissolveAt, Value.own]
  | ghost => simp [Value.dissolveAt, Value.own]
  | cyclicMutBorrow ℓ Α_c β τ_p_0 τ_p τ_c_0 τ_c inner =>
      by_cases hℓ : ℓ = ℓ₀
      · simp [Value.dissolveAt, hℓ, Value.own]
      · simp only [Value.dissolveAt, hℓ, ↓reduceIte, Value.own, Multiset.coe_toList]
        exact (Value.HiddenGrows.dissolveAt ℓ₀ v_f inner).le
  | lit | var | tuple | mutLoan | mutBorrow | cyclicMutLoan | virtualMutLoan | fakeMutLoan
  | shrLoan | shrBorrow | deadShrBorrow | resBorrow | activatedResBorrow | cyclicResBorrow
  | resLoan | cyclicResLoan | box | bot | fnPtr | ifThenElse =>
      simp only [Value.own, Multiset.coe_nil]
      exact Multiset.zero_le _

/-- Dissolving keeps the list held by a dead mutable borrow or an activated reserved loan. -/
private theorem Value.Bindable.dissolveAt (ℓ₀ : LoanId) (v_f : Value) {v : Value}
    {ηs : List Lifetime} (h : v.Bindable ηs) : (Value.dissolveAt ℓ₀ v_f v).Bindable ηs := by
  cases h with
  | deadMutBorrow hv =>
    subst hv
    exact .deadMutBorrow (by simp only [Value.dissolveAt]; rfl)
  | activatedResLoan hv =>
    subst hv
    exact .activatedResLoan (by simp only [Value.dissolveAt]; rfl)

/-- **Positional typing across the dissolve** (`HasTypeY.write_back_grow` for the whole-value
    rewriting `Value.dissolveAt`): a positional typing of a well-formed value in a context
    binding nothing above the well-formedness context is one of the dissolved value, the
    funding budget grown by the hidden lifetimes the dissolve adds
    (`Value.dissolveGrowth`), the binding budget unchanged. The structural rules descend
    (the budgets of tuple components and constructor fields shifted pointwise, the consumed
    sets unchanged); a node typed by HasType-Exact is re-typed by HasType-Tail over
    HasType-Exact with the extended image step `Value.extSubtype_dissolveAt`; a node typed by
    HasType-Bot keeps its chain (the step prepended) and its compatibility, and its
    forgettability is transported by `hbotF`. -/
theorem HasTypeY.dissolveAt {Γ : LftCtx} (hD : D.WellFormed)
    {ℓ₀ : LoanId} {τ_f : BC.Value} {τs : List BC.Value} {v_f : Value}
    (hto : v_f.toBC = latestFuture τ_f τs)
    {mode : Bool}
    {Γx : BC.ExtLftCtx} {Α : BC.LftSet} {Y U : Multiset Lifetime} {c : Value} {τ : BC.Value}
    (h : HasTypeY D Δ Γx Α Y U c τ) : U ≤ Y →
    (∃ Α_w, c.WellFormed D Δ Γ Α_w mode) → Value.DissolveUnique ℓ₀ τ_f τs c →
    DissolveCtx Γ Γx → (Value.dissolveAt ℓ₀ v_f c).HiddenDistinct →
    (∀ {P : PathElems} {u : Value} {Α_w : BC.LftSet} {m : Bool} {Γx' : BC.ExtLftCtx}
        {Α' : BC.LftSet} {Y' U' : Multiset Lifetime}, (mode = true → m = true) →
        Read c P u → u.WellFormed D Δ Γ Α_w m →
      DissolveCtx Γ Γx' → (Value.dissolveAt ℓ₀ v_f u).HiddenDistinct →
      ForgettableU D Δ Γx' none Α' Y' U' false u →
      ForgettableU D Δ Γx' none Α' (Y' + Value.dissolveGrowth ℓ₀ v_f u) U' false
        (Value.dissolveAt ℓ₀ v_f u)) →
    HasTypeY D Δ Γx Α (Y + Value.dissolveGrowth ℓ₀ v_f c) U (Value.dissolveAt ℓ₀ v_f c) τ := by
  induction h generalizing mode with
  | @exact Γn Αn Yn Un u _ htgt hY hnf =>
    intro _ hwf hu hΓx _ _
    subst htgt
    obtain ⟨Α_w, hwfc⟩ := hwf
    obtain ⟨hst, hnf'⟩ := Value.extSubtype_dissolveAt hto _ rfl hwfc hu (Α := Αn) hΓx hnf
    have hY' : (Value.dissolveAt ℓ₀ v_f u).hiddenOf -
        ((Value.dissolveAt ℓ₀ v_f u).own : Multiset Lifetime) ≤
        Yn + Value.dissolveGrowth ℓ₀ v_f u := by
      have he := Value.hiddenOf_dissolveAt_eq ℓ₀ v_f u
      have ho := Value.own_le_dissolveAt ℓ₀ v_f u
      refine Multiset.le_iff_count.mpr fun γ => ?_
      have h1 := congrArg (Multiset.count γ) he
      have h2 := Multiset.count_le_of_le γ ho
      have h3 := Multiset.count_le_of_le γ hY
      simp only [Multiset.count_add, Multiset.count_sub] at h1 h3 ⊢
      omega
    exact .tail (Y₂ := 0) (U₁ := 0) (.exact rfl hY' hnf') (Chain.of_ext hst) (by simp)
      (by rw [add_zero]; exact Multiset.zero_le _) (Multiset.zero_le _) (by simp) (by simp) hnf
  | tail _ hch hY hU hU₁ hbind hcons hnf ih =>
    intro hUY hwf hu hΓx hdist hbotF
    refine .tail (ih hU₁ hwf hu hΓx hdist hbotF) hch ?_ hU (hU₁.trans (Multiset.le_add_right _ _))
      (fun hne => ?_) hcons hnf
    · rw [add_right_comm]
      exact add_le_add hY le_rfl
    · obtain ⟨ηs, hb, hle⟩ := hbind hne
      exact ⟨ηs, hb.dissolveAt ℓ₀ v_f, hle⟩
  | @tuple Γn Αn Yn Un _ _ vs τs Ys Us hsrc htgt hlen hlenY hsum hfund hlenU hsumU hUs hcomp ih =>
    intro hUY hwf hu hΓx hdist hbotF
    subst hsrc
    obtain ⟨Α_w, hwfc⟩ := hwf
    have hdist' : (Value.tuple (vs.map (Value.dissolveAt ℓ₀ v_f))).HiddenDistinct := by
      simpa only [Value.dissolveAt, Values.dissolveAt_eq_map] using hdist
    have hg : ∀ w ∈ vs, w.hiddenOf ≤ (Value.dissolveAt ℓ₀ v_f w).hiddenOf :=
      fun w _ => (Value.HiddenGrows.dissolveAt ℓ₀ v_f w).le
    have hlenZ : (List.zipWith (fun Y v => Y + ((Value.dissolveAt ℓ₀ v_f v).hiddenOf -
        v.hiddenOf)) Ys vs).length = (vs.map (Value.dissolveAt ℓ₀ v_f)).length := by
      simp [hlenY]
    have hZ : ∀ i (hiY : i < Ys.length) (hiv : i < vs.length)
        (hiZ : i < (List.zipWith (fun Y v => Y + ((Value.dissolveAt ℓ₀ v_f v).hiddenOf -
          v.hiddenOf)) Ys vs).length),
        (List.zipWith (fun Y v => Y + ((Value.dissolveAt ℓ₀ v_f v).hiddenOf - v.hiddenOf))
          Ys vs)[i] = Ys[i] + ((Value.dissolveAt ℓ₀ v_f vs[i]).hiddenOf - vs[i].hiddenOf) :=
      fun i _ _ _ => List.getElem_zipWith ..
    have hsumZ : lftBudgetSum (List.zipWith (fun Y v => Y +
        ((Value.dissolveAt ℓ₀ v_f v).hiddenOf - v.hiddenOf)) Ys vs) ≤
        Yn + Value.dissolveGrowth ℓ₀ v_f (.tuple vs) := by
      have hsumEq := dissolve_shiftZip_sum ℓ₀ v_f Ys vs hlenY hg
      have hle := Value.hiddenOf_tuple_le vs
      have htw := hdist'.hiddenOf_tuple
      rw [List.map_map] at htw
      refine Multiset.le_iff_count.mpr fun γ => ?_
      have h1 := congrArg (Multiset.count γ) hsumEq
      have h2 := Multiset.count_le_of_le γ hle
      have h3 := congrArg (Multiset.count γ) htw
      have h4 := Multiset.count_le_of_le γ hsum
      simp only [Multiset.count_add, lftBudgetSum] at h1 h4 ⊢
      simp only [Value.dissolveGrowth, Multiset.count_sub, Value.dissolveAt,
        Values.dissolveAt_eq_map, Function.comp_def] at h3 ⊢
      omega
    simp only [Value.dissolveAt, Values.dissolveAt_eq_map]
    refine .tuple (Us := Us) rfl htgt (by simpa using hlen) hlenZ hsumZ ?_ (by simp [hlenU])
      hsumU ?_ ?_
    · intro i hi hi'
      have hiv : i < vs.length := by simpa using hi
      have hiY : i < Ys.length := by omega
      rw [hZ i hiY hiv hi', List.getElem_map]
      have hf := hfund i hiv hiY
      have hgi := hg vs[i] (List.getElem_mem hiv)
      refine Multiset.le_iff_count.mpr fun γ => ?_
      have h1 := Multiset.count_le_of_le γ hf
      have h2 := Multiset.count_le_of_le γ hgi
      simp only [Multiset.count_add, Multiset.count_sub]
      omega
    · intro i hi hi'
      have hiY : i < Ys.length := by omega
      have hiv : i < vs.length := by omega
      rw [hZ i hiY hiv hi']
      exact (hUs i hi hiY).trans (Multiset.le_add_right _ _)
    · intro i hi hi' hi'' hiU
      have hiv : i < vs.length := by simpa using hi
      have hiY : i < Ys.length := by omega
      rw [hZ i hiY hiv hi'', List.getElem_map]
      have hdi : (Value.dissolveAt ℓ₀ v_f vs[i]).HiddenDistinct := by
        have h := hdist'.read (.fieldTuple rfl
          (List.getElem?_eq_getElem (by simpa using hiv)) rfl (.base rfl rfl))
        simpa only [List.getElem_map] using h
      exact ih i hiv (by simpa using hi') hiY hiU (hUs i hiU hiY) ⟨Α_w, Values.WellFormed.get hwfc i hiv⟩
        (fun hr => hu (.fieldTuple rfl (List.getElem?_eq_getElem hiv) rfl hr))
        (hΓx.withConsumedCtx _) hdi
        (fun hm hr hw' hΓ' hd' hf => hbotF hm (.fieldTuple rfl (List.getElem?_eq_getElem hiv) rfl hr) hw' hΓ' hd' hf)
  | @cons Γn Αn Yn Un _ _ T n αs? σs υs ηs τs' Ys Us hsrc htgt hlen hlenY hsum hfund hlenU
      hsumU hUs hcomp ih =>
    intro hUY hwf hu hΓx hdist hbotF
    subst hsrc
    obtain ⟨Α_w, hwfc⟩ := hwf
    have hdist' : (Value.adt T n true αs? σs (υs.map (Value.dissolveAt ℓ₀ v_f)) ηs).HiddenDistinct := by
      simpa only [Value.dissolveAt, Values.dissolveAt_eq_map] using hdist
    have hg : ∀ w ∈ υs, w.hiddenOf ≤ (Value.dissolveAt ℓ₀ v_f w).hiddenOf :=
      fun w _ => (Value.HiddenGrows.dissolveAt ℓ₀ v_f w).le
    have hlenZ : (List.zipWith (fun Y v => Y + ((Value.dissolveAt ℓ₀ v_f v).hiddenOf -
        v.hiddenOf)) Ys υs).length = (υs.map (Value.dissolveAt ℓ₀ v_f)).length := by
      simp [hlenY]
    have hZ : ∀ i (hiY : i < Ys.length) (hiv : i < υs.length)
        (hiZ : i < (List.zipWith (fun Y v => Y + ((Value.dissolveAt ℓ₀ v_f v).hiddenOf -
          v.hiddenOf)) Ys υs).length),
        (List.zipWith (fun Y v => Y + ((Value.dissolveAt ℓ₀ v_f v).hiddenOf - v.hiddenOf))
          Ys υs)[i] = Ys[i] + ((Value.dissolveAt ℓ₀ v_f υs[i]).hiddenOf - υs[i].hiddenOf) :=
      fun i _ _ _ => List.getElem_zipWith ..
    have hsumZ : lftBudgetSum (List.zipWith (fun Y v => Y +
        ((Value.dissolveAt ℓ₀ v_f v).hiddenOf - v.hiddenOf)) Ys υs) ≤
        Yn + Value.dissolveGrowth ℓ₀ v_f (.adt T n true αs? σs υs ηs) := by
      have hsumEq := dissolve_shiftZip_sum ℓ₀ v_f Ys υs hlenY hg
      have hle := Value.hiddenOf_adt_le T n true αs? σs υs ηs
      have htw := hdist'.hiddenOf_adt
      rw [List.map_map] at htw
      refine Multiset.le_iff_count.mpr fun γ => ?_
      have h1 := congrArg (Multiset.count γ) hsumEq
      have h2 := Multiset.count_le_of_le γ hle
      have h3 := congrArg (Multiset.count γ) htw
      have h4 := Multiset.count_le_of_le γ hsum
      simp only [Multiset.count_add, lftBudgetSum] at h1 h2 h4 ⊢
      simp only [Value.dissolveGrowth, Multiset.count_sub, Value.dissolveAt,
        Values.dissolveAt_eq_map, Function.comp_def, Multiset.count_add] at h3 ⊢
      omega
    simp only [Value.dissolveAt, Values.dissolveAt_eq_map]
    refine .cons (Us := Us) rfl htgt (by simpa using hlen) hlenZ hsumZ ?_ (by simp [hlenU])
      hsumU ?_ ?_
    · intro i hi hi'
      have hiv : i < υs.length := by simpa using hi
      have hiY : i < Ys.length := by omega
      rw [hZ i hiY hiv hi', List.getElem_map]
      have hf := hfund i hiv hiY
      have hgi := hg υs[i] (List.getElem_mem hiv)
      refine Multiset.le_iff_count.mpr fun γ => ?_
      have h1 := Multiset.count_le_of_le γ hf
      have h2 := Multiset.count_le_of_le γ hgi
      simp only [Multiset.count_add, Multiset.count_sub]
      omega
    · intro i hi hi'
      have hiY : i < Ys.length := by omega
      have hiv : i < υs.length := by omega
      rw [hZ i hiY hiv hi']
      exact (hUs i hi hiY).trans (Multiset.le_add_right _ _)
    · intro i hi hi' hi'' hiU
      have hiv : i < υs.length := by simpa using hi
      have hiY : i < Ys.length := by omega
      rw [hZ i hiY hiv hi'', List.getElem_map]
      have hdi : (Value.dissolveAt ℓ₀ v_f υs[i]).HiddenDistinct := by
        have h := hdist'.read (.fieldAdt rfl
          (List.getElem?_eq_getElem (by simpa using hiv)) rfl (.base rfl rfl))
        simpa only [List.getElem_map] using h
      exact ih i hiv (by simpa using hi') hiY hiU (hUs i hiU hiY) ⟨Α_w, Values.WellFormed.get hwfc.2.1 i hiv⟩
        (fun hr => hu (.fieldAdt rfl (List.getElem?_eq_getElem hiv) rfl hr))
        (hΓx.withConsumedCtx _) hdi
        (fun hm hr hw' hΓ' hd' hf => hbotF hm (.fieldAdt rfl (List.getElem?_eq_getElem hiv) rfl hr) hw' hΓ' hd' hf)
  | @fold Γn Αn Yn Un _ _ T T_d n αs? αs' σs τs' υs ηs τf Ys Us hsrc htgt hd hn hlenα hlenτ
      hcompat hlenη hnodup hcs hnfα hnfτ hηd hσ hlen hlenY hsum hfund hlenU hsumU hUs hdisjU
      hcomp ih =>
    intro hUY hwf hu hΓx hdist hbotF
    subst hsrc
    obtain ⟨Α_w, hwfc⟩ := hwf
    have hdist' : (Value.adt T n true αs? σs (υs.map (Value.dissolveAt ℓ₀ v_f)) ηs).HiddenDistinct := by
      simpa only [Value.dissolveAt, Values.dissolveAt_eq_map] using hdist
    have hg : ∀ w ∈ υs, w.hiddenOf ≤ (Value.dissolveAt ℓ₀ v_f w).hiddenOf :=
      fun w _ => (Value.HiddenGrows.dissolveAt ℓ₀ v_f w).le
    have hlenZ : (List.zipWith (fun Y v => Y + ((Value.dissolveAt ℓ₀ v_f v).hiddenOf -
        v.hiddenOf)) Ys υs).length = (υs.map (Value.dissolveAt ℓ₀ v_f)).length := by
      simp [hlenY]
    have hZ : ∀ i (hiY : i < Ys.length) (hiv : i < υs.length)
        (hiZ : i < (List.zipWith (fun Y v => Y + ((Value.dissolveAt ℓ₀ v_f v).hiddenOf -
          v.hiddenOf)) Ys υs).length),
        (List.zipWith (fun Y v => Y + ((Value.dissolveAt ℓ₀ v_f v).hiddenOf - v.hiddenOf))
          Ys υs)[i] = Ys[i] + ((Value.dissolveAt ℓ₀ v_f υs[i]).hiddenOf - υs[i].hiddenOf) :=
      fun i _ _ _ => List.getElem_zipWith ..
    have hsumZ : (ηs : Multiset Lifetime) + lftBudgetSum (List.zipWith (fun Y v => Y +
        ((Value.dissolveAt ℓ₀ v_f v).hiddenOf - v.hiddenOf)) Ys υs) ≤
        Yn + Value.dissolveGrowth ℓ₀ v_f (.adt T n true αs? σs υs ηs) := by
      have hsumEq := dissolve_shiftZip_sum ℓ₀ v_f Ys υs hlenY hg
      have hle := Value.hiddenOf_adt_le T n true αs? σs υs ηs
      have htw := hdist'.hiddenOf_adt
      rw [List.map_map] at htw
      refine Multiset.le_iff_count.mpr fun γ => ?_
      have h1 := congrArg (Multiset.count γ) hsumEq
      have h2 := Multiset.count_le_of_le γ hle
      have h3 := congrArg (Multiset.count γ) htw
      have h4 := Multiset.count_le_of_le γ hsum
      simp only [Multiset.count_add, lftBudgetSum] at h1 h2 h4 ⊢
      simp only [Value.dissolveGrowth, Multiset.count_sub, Value.dissolveAt,
        Values.dissolveAt_eq_map, Function.comp_def, Multiset.count_add] at h3 ⊢
      omega
    simp only [Value.dissolveAt, Values.dissolveAt_eq_map]
    refine .fold (Us := Us) rfl htgt hd hn hlenα hlenτ hcompat hlenη hnodup hcs hnfα hnfτ hηd hσ
      (by simpa using hlen) hlenZ hsumZ ?_ (by simp [hlenU]) hsumU ?_ hdisjU ?_
    · intro i hi hi'
      have hiv : i < υs.length := by simpa using hi
      have hiY : i < Ys.length := by omega
      rw [hZ i hiY hiv hi', List.getElem_map]
      have hf := hfund i hiv hiY
      have hgi := hg υs[i] (List.getElem_mem hiv)
      refine Multiset.le_iff_count.mpr fun γ => ?_
      have h1 := Multiset.count_le_of_le γ hf
      have h2 := Multiset.count_le_of_le γ hgi
      simp only [Multiset.count_add, Multiset.count_sub]
      omega
    · intro i hi hi'
      have hiY : i < Ys.length := by omega
      have hiv : i < υs.length := by omega
      rw [hZ i hiY hiv hi']
      exact (hUs i hi hiY).trans (Multiset.le_add_right _ _)
    · intro i hi hi' hi'' hiU
      have hiv : i < υs.length := by simpa using hi
      have hiY : i < Ys.length := by omega
      rw [hZ i hiY hiv hi'', List.getElem_map]
      have hdi : (Value.dissolveAt ℓ₀ v_f υs[i]).HiddenDistinct := by
        have h := hdist'.read (.fieldAdt rfl
          (List.getElem?_eq_getElem (by simpa using hiv)) rfl (.base rfl rfl))
        simpa only [List.getElem_map] using h
      exact ih i hiv (by simpa using hi') hiY hiU (hUs i hiU hiY) ⟨Α_w, Values.WellFormed.get hwfc.2.1 i hiv⟩
        (fun hr => hu (.fieldAdt rfl (List.getElem?_eq_getElem hiv) rfl hr))
        (hΓx.withConsumedCtx _) hdi
        (fun hm hr hw' hΓ' hd' hf => hbotF hm (.fieldAdt rfl (List.getElem?_eq_getElem hiv) rfl hr) hw' hΓ' hd' hf)
  | @cyclicMutBorrow Γn Αn Yn Un Y₂ _ _ ℓ Α_c α β τ_p_0 τ_p τ_c_0 τ_c τ'_p τ'_c v_c hsrc htgt hge
      hnfαβ hp hnfp hnfp' hY₂ hY₂U hcs hY₂d hch hnfc hnfc' hcont ih =>
    intro hUY hwf hu hΓx hdist hbotF
    subst hsrc htgt
    obtain ⟨Α_w, hwfc⟩ := hwf
    by_cases hℓ : ℓ = ℓ₀
    case pos =>
      -- the dissolved borrow becomes a dead mutable borrow holding `hidden(v_c)`: HasType-Tail
      -- over HasType-Exact, along the image step and the chain of the borrow's typing
      have hCMB : HasTypeY D Δ Γn Αn Yn Un
          (.cyclicMutBorrow ℓ Α_c α τ_p_0 τ_p τ_c_0 τ_c v_c) (.mutBorrow β τ'_p τ'_c) :=
        .cyclicMutBorrow rfl rfl hge hnfαβ hp hnfp hnfp' hY₂ hY₂U hcs hY₂d hch hnfc hnfc' hcont
      obtain ⟨W, hWU, hWH, hc, hvo, hτ⟩ := hCMB.toChain_hidden hΓx.1
      obtain ⟨hst, hnf'⟩ := Value.extSubtype_dissolveAt hto _ rfl hwfc hu (Α := Αn) hΓx hvo
      have hgrow := (Value.HiddenGrows.dissolveAt ℓ₀ v_f
        (.cyclicMutBorrow ℓ Α_c α τ_p_0 τ_p τ_c_0 τ_c v_c)).le
      have hnew : Value.dissolveAt ℓ₀ v_f (.cyclicMutBorrow ℓ Α_c α τ_p_0 τ_p τ_c_0 τ_c v_c) =
          .deadMutBorrow none τ_p_0 τ_p τ_c_0 τ_c v_c.hiddenOf.toList := by
        simp only [Value.dissolveAt, hℓ, ↓reduceIte]
      have hown0 : (Value.dissolveAt ℓ₀ v_f
          (.cyclicMutBorrow ℓ Α_c α τ_p_0 τ_p τ_c_0 τ_c v_c)).hiddenOf -
          ((Value.dissolveAt ℓ₀ v_f
            (.cyclicMutBorrow ℓ Α_c α τ_p_0 τ_p τ_c_0 τ_c v_c)).own : Multiset Lifetime) = 0 := by
        rw [hnew]
        simp only [Value.hiddenOf, Value.hiddenAdt, Value.retained, Value.own, Finset.empty_val,
          zero_add]
        ext x
        simp only [Multiset.count_sub, Nat.sub_self, Multiset.count_zero]
      have hWU' : W ≤ Un := hWU.trans (Multiset.filter_le _ _)
      have hWη : W ≤ (v_c.hiddenOf.toList : Multiset Lifetime) := by
        refine (hWH.trans hgrow).trans (le_of_eq ?_)
        rw [hnew]
        simp only [Value.hiddenOf, Value.hiddenAdt, Value.retained, Finset.empty_val, zero_add]
      refine .tail (Y₁ := 0) (U₁ := 0) (Y₂ := W) (.exact rfl (by rw [hown0]) hnf')
        (Chain.cons hst hc) ?_ ?_ le_rfl
        (fun _ => ⟨v_c.hiddenOf.toList, by rw [hnew]; exact .deadMutBorrow rfl,
          by rw [zero_add]; exact hWη⟩) ?_ hτ
      case refine_1 =>
        rw [zero_add]
        exact (hWU'.trans hUY).trans (Multiset.le_add_right _ _)
      case refine_2 =>
        rw [zero_add]
        exact hWU'
      case refine_3 =>
        exact Finset.subset_empty.mp (fun γ hγ => absurd (Finset.mem_inter.mp hγ).2
          (Multiset.mem_filter.mp (Multiset.mem_of_le hWU
            (Multiset.mem_toFinset.mp (Finset.mem_inter.mp hγ).1))).2)
    case neg =>
      -- the content is dissolved in place; its typing at the root budget `hidden(v_c)` is
      -- carried by the induction hypothesis at the permissive mode of its well-formedness
      have hdistc : (Value.dissolveAt ℓ₀ v_f v_c).HiddenDistinct := by
        simp only [Value.dissolveAt, hℓ, ↓reduceIte] at hdist
        exact hdist.read (.cyclicMutBorrow rfl rfl (.base rfl rfl))
      have hcont' := ih (mode := true) le_rfl ⟨Α_c, hwfc.2.2.2.1⟩
        (fun hr => hu (.cyclicMutBorrow rfl rfl hr)) ⟨rfl, hΓx.2⟩ hdistc
        (fun hm hr hw' hΓ' hd' hf => hbotF (fun _ => hm rfl) (.cyclicMutBorrow rfl rfl hr) hw'
          hΓ' hd' hf)
      rw [← Value.hiddenOf_dissolveAt_eq] at hcont'
      have hcont'' := hcont'.mono_budget le_rfl (Value.HiddenGrows.dissolveAt ℓ₀ v_f v_c).le
      simp only [Value.dissolveAt, hℓ, ↓reduceIte]
      exact .cyclicMutBorrow rfl rfl hge hnfαβ hp hnfp hnfp'
        (hY₂.trans (Value.HiddenGrows.dissolveAt ℓ₀ v_f v_c).le) hY₂U hcs hY₂d hch hnfc hnfc'
        hcont''
  | @mutBorrow _ _ _ _ _ _ _ _ ℓ α₀ α _ τ_p_0 τ_p _ _ v_c hsrc htgt hge hnf hp hnfp hnfp' hYc hUc
      hUcY hdisj hcont ih =>
    intro hUY hwf hu hΓx hdist hbotF
    subst hsrc
    obtain ⟨Α_w, hwfc⟩ := hwf
    have hgEq : Value.dissolveGrowth ℓ₀ v_f (.mutBorrow ℓ α₀ α τ_p_0 τ_p v_c) =
        Value.dissolveGrowth ℓ₀ v_f v_c := by
      simp only [Value.dissolveGrowth, Value.dissolveAt, Value.hiddenOf, Value.hiddenAdt,
        Value.retained]
    rw [hgEq]
    simp only [Value.dissolveAt]
    exact .mutBorrow rfl htgt hge hnf hp hnfp hnfp' (add_le_add hYc le_rfl) hUc
      (hUcY.trans (Multiset.le_add_right _ _)) hdisj
      (ih hUcY ⟨_, hwfc.2.2.2.1⟩ (fun hr => hu (.derefMutBorrow rfl rfl hr)) hΓx
        (hdist.read (.derefMutBorrow rfl rfl (.base rfl rfl)))
        (fun hm hr hw' hΓ' hd' hf => hbotF hm (.derefMutBorrow rfl rfl hr) hw' hΓ' hd' hf))
  | @resLoan _ _ _ _ _ _ _ _ ℓ α₀ β₀ α _ β _ vis τ_p _ _ τ_f' _ τ_s v_c hsrc htgt hge hlft hnf hp
      hf hnfp hnfp' hnff hnff' hYc hUc hUcY hdisj hcont ih =>
    intro hUY hwf hu hΓx hdist hbotF
    subst hsrc
    obtain ⟨Α_w, hwfc⟩ := hwf
    have hgEq : Value.dissolveGrowth ℓ₀ v_f (.resLoan true ℓ α₀ α τ_p v_c vis β₀ β τ_f' τ_s) =
        Value.dissolveGrowth ℓ₀ v_f v_c := by
      simp only [Value.dissolveGrowth, Value.dissolveAt, Value.hiddenOf, Value.hiddenAdt,
        Value.retained]
    rw [hgEq]
    simp only [Value.dissolveAt]
    exact .resLoan rfl htgt hge hlft hnf hp hf hnfp hnfp' hnff hnff' (add_le_add hYc le_rfl) hUc
      (hUcY.trans (Multiset.le_add_right _ _)) hdisj
      (ih hUcY ⟨_, hwfc.2.2.2.1⟩ (fun hr => hu (.resLoan rfl rfl hr)) hΓx
        (hdist.read (.resLoan rfl rfl (.base rfl rfl)))
        (fun hm hr hw' hΓ' hd' hf => hbotF hm (.resLoan rfl rfl hr) hw' hΓ' hd' hf))
  | @shrLoanHidden _ _ _ _ _ v_c _ ℓ α hsrc hcont ih =>
    intro hUY hwf hu hΓx hdist hbotF
    subst hsrc
    obtain ⟨Α_w, hwfc⟩ := hwf
    have hgEq : Value.dissolveGrowth ℓ₀ v_f (.shrLoan false ℓ α v_c) =
        Value.dissolveGrowth ℓ₀ v_f v_c := by
      simp only [Value.dissolveGrowth, Value.dissolveAt, Value.hiddenOf, Value.hiddenAdt,
        Value.retained]
    rw [hgEq]
    simp only [Value.dissolveAt]
    exact .shrLoanHidden rfl
      (ih hUY ⟨_, hwfc.2⟩ (fun hr => hu (.shrLoan rfl rfl hr)) hΓx
        (hdist.read (.shrLoan rfl rfl (.base rfl rfl)))
        (fun hm hr hw' hΓ' hd' hf => hbotF hm (.shrLoan rfl rfl hr) hw' hΓ' hd' hf))
  | @ghost _ _ _ _ _ v_c _ ηs hsrc hcont ih =>
    intro hUY hwf hu hΓx hdist hbotF
    subst hsrc
    obtain ⟨Α_w, hwfc⟩ := hwf
    have hgEq : Value.dissolveGrowth ℓ₀ v_f (.ghost v_c ηs) =
        Value.dissolveGrowth ℓ₀ v_f v_c := by
      simp only [Value.dissolveGrowth, Value.dissolveAt, Value.hiddenOf, Value.hiddenAdt,
        Value.retained]
      rw [← add_assoc, ← add_assoc]
      exact add_tsub_add_eq_tsub_right _ _ _
    rw [hgEq]
    simp only [Value.dissolveAt]
    exact .ghost rfl
      (ih hUY ⟨_, hwfc⟩ (fun hr => hu (.ghost rfl rfl hr)) hΓx
        (hdist.read (.ghost rfl rfl (.base rfl rfl)))
        (fun hm hr hw' hΓ' hd' hf => hbotF hm (.ghost rfl rfl hr) hw' hΓ' hd' hf))
  | @box _ _ _ _ _ v_c _ _ hsrc htgt hcont ih =>
    intro hUY hwf hu hΓx hdist hbotF
    subst hsrc
    obtain ⟨Α_w, hwfc⟩ := hwf
    have hgEq : Value.dissolveGrowth ℓ₀ v_f (.box v_c) = Value.dissolveGrowth ℓ₀ v_f v_c := by
      simp only [Value.dissolveGrowth, Value.dissolveAt, Value.hiddenOf, Value.hiddenAdt,
        Value.retained]
    rw [hgEq]
    simp only [Value.dissolveAt]
    exact .box rfl htgt
      (ih hUY ⟨_, hwfc⟩ (fun hr => hu (.derefBox rfl rfl hr)) hΓx
        (hdist.read (.derefBox rfl rfl (.base rfl rfl)))
        (fun hm hr hw' hΓ' hd' hf => hbotF hm (.derefBox rfl rfl hr) hw' hΓ' hd' hf))
  | @bot Γn Αn Yn Un Y₁ u _ τ_b τ' X htgt hY hYh hc hch hxf hcompat hf hct hnf =>
    intro hUY hwf hu hΓx hdist hbotF
    subst htgt
    obtain ⟨Α_w, hwfc⟩ := hwf
    obtain ⟨hst, hnf'⟩ := Value.extSubtype_dissolveAt hto _ rfl hwfc hu (Α := Αn) hΓx hnf
    have hw := hwfc.weak hD
    have hle : u.hiddenOf ≤ (Value.dissolveAt ℓ₀ v_f u).hiddenOf :=
      (Value.HiddenGrows.dissolveAt ℓ₀ v_f u).le
    have hfU : ForgettableU D Δ (.ext Γn.ctx) none Αn u.hiddenOf u.hiddenOf false u := hf
    have hf' := (hbotF (Γx' := .ext Γn.ctx) id (.base rfl rfl) hwfc ⟨rfl, hΓx.2⟩ hdist hfU).mono_budget
      le_rfl hle
    rw [← Value.hiddenOf_dissolveAt_eq] at hf'
    exact .bot rfl hY (hYh.trans hle) hc (Chain.cons hst hch) hxf hcompat hf'
      ((hst.toCompatRec_target hD hw.toBC hw.toBC_closed).trans hct) hnf'
  | @ifThenElseTrue _ _ _ _ _ _ _ v_c _ τ_i_0 τ₁ _ s hsrc htgt hYv hUv hUvY hdisj hnf hcont ih =>
    intro hUY hwf hu hΓx hdist hbotF
    subst hsrc
    obtain ⟨Α_w, hwfc⟩ := hwf
    have hgEq : Value.dissolveGrowth ℓ₀ v_f (.ifThenElse s true v_c τ_i_0 τ₁) =
        Value.dissolveGrowth ℓ₀ v_f v_c := by
      simp only [Value.dissolveGrowth, Value.dissolveAt, Value.hiddenOf, Value.hiddenAdt,
        Value.retained]
    rw [hgEq]
    simp only [Value.dissolveAt]
    exact .ifThenElseTrue rfl htgt (add_le_add hYv le_rfl) hUv
      (hUvY.trans (Multiset.le_add_right _ _)) hdisj hnf
      (ih hUvY ⟨_, hwfc.1⟩ (fun hr => hu (.ifThenElse rfl rfl hr)) hΓx
        (hdist.read (.ifThenElse rfl rfl (.base rfl rfl)))
        (fun hm hr hw' hΓ' hd' hf => hbotF hm (.ifThenElse rfl rfl hr) hw' hΓ' hd' hf))
  | @ifThenElseFalse _ _ _ _ _ _ _ v_c _ τ_i_0 τ₁ _ s hsrc htgt hYv hUv hUvY hdisj hnf hcont ih =>
    intro hUY hwf hu hΓx hdist hbotF
    subst hsrc
    obtain ⟨Α_w, hwfc⟩ := hwf
    have hgEq : Value.dissolveGrowth ℓ₀ v_f (.ifThenElse s false v_c τ_i_0 τ₁) =
        Value.dissolveGrowth ℓ₀ v_f v_c := by
      simp only [Value.dissolveGrowth, Value.dissolveAt, Value.hiddenOf, Value.hiddenAdt,
        Value.retained]
    rw [hgEq]
    simp only [Value.dissolveAt]
    exact .ifThenElseFalse rfl htgt (add_le_add hYv le_rfl) hUv
      (hUvY.trans (Multiset.le_add_right _ _)) hdisj hnf
      (ih hUvY ⟨_, hwfc.1⟩ (fun hr => hu (.ifThenElse rfl rfl hr)) hΓx
        (hdist.read (.ifThenElse rfl rfl (.base rfl rfl)))
        (fun hm hr hw' hΓ' hd' hf => hbotF hm (.ifThenElse rfl rfl hr) hw' hΓ' hd' hf))

/-- `HasTypeY.dissolveAt` for `has_type`, in a context above the well-formedness context. -/
theorem HasType.dissolveAt {Γ : LftCtx} (hD : D.WellFormed)
    {ℓ₀ : LoanId} {τ_f : BC.Value} {τs : List BC.Value} {v_f : Value}
    (hto : v_f.toBC = latestFuture τ_f τs) {mode : Bool} {Γ₀ : BC.LftCtx}
    (hle : BC.Ctx.Le Γ Γ₀) {Α : BC.LftSet} {c : Value} {τ : BC.Value}
    (h : HasType D Δ Γ₀ Α c τ) (hwf : ∃ Α_w, c.WellFormed D Δ Γ Α_w mode)
    (hu : Value.DissolveUnique ℓ₀ τ_f τs c) (hdist : (Value.dissolveAt ℓ₀ v_f c).HiddenDistinct)
    (hbotF : ∀ {P : PathElems} {u : Value} {Α_w : BC.LftSet} {m : Bool} {Γx' : BC.ExtLftCtx}
        {Α' : BC.LftSet} {Y' U' : Multiset Lifetime}, (mode = true → m = true) → Read c P u →
      u.WellFormed D Δ Γ Α_w m → DissolveCtx Γ Γx' →
      (Value.dissolveAt ℓ₀ v_f u).HiddenDistinct →
      ForgettableU D Δ Γx' none Α' Y' U' false u →
      ForgettableU D Δ Γx' none Α' (Y' + Value.dissolveGrowth ℓ₀ v_f u) U' false
        (Value.dissolveAt ℓ₀ v_f u)) :
    HasType D Δ Γ₀ Α (Value.dissolveAt ℓ₀ v_f c) τ := by
  unfold HasType at h ⊢
  have h' := HasTypeY.dissolveAt hD hto h le_rfl hwf hu ⟨rfl, hle⟩ hdist hbotF
  rw [← Value.hiddenOf_dissolveAt_eq] at h'
  exact h'.mono_budget le_rfl (Value.HiddenGrows.dissolveAt ℓ₀ v_f c).le

private theorem Read.sizeOf_le' {v c : Value} {P : PathElems} (h : Read v P c) :
    sizeOf c ≤ sizeOf v := by
  induction P generalizing v with
  | nil =>
      have hc := h.det (.base rfl rfl)
      subst hc
      exact le_refl _
  | cons e P ih =>
      obtain ⟨w, hw, hr⟩ := Read.cons_iff.mp h
      exact (ih hr).trans (Value.sizeOf_childAt hw).le

/-- **W4, the mutable half of the bundle.**  `Value.dissolveAt` preserves
    well-formedness and moves the BC image *down*. -/
private theorem Value.dissolveAt_bundle {Γ : LftCtx} {Λ : Finset LoanId} {Α_l : BC.LftSet} {allowDead : Bool}
    {ℓ₀ : LoanId} {τ_f : BC.Value} {τs : List BC.Value} {v_c v_f : Value}
    (hD : D.WellFormed)
    (hdata : Value.DissolveData D Δ Γ Λ ℓ₀ τ_f τs v_c v_f Α_l allowDead)
    {Γv : LftCtx} (hvf : v_f.AllValidLifetimes Γv) :
    ∀ {v : Value},
      (∀ {Α : BC.LftSet} {mode : Bool}, (allowDead = true → mode = true) →
        v.WellFormed D Δ Γ Α mode →
        Value.DissolveOcc Γ ℓ₀ τ_f τs Α_l Α v →
        (Value.dissolveAt ℓ₀ v_f v).HiddenDistinct → v.AllValidLifetimes Γv →
        (Value.dissolveAt ℓ₀ v_f v).WellFormed D Δ Γ Α mode ∧
          BC.Subtype D Δ.toBC Γ Α
            (Value.dissolveAt ℓ₀ v_f v).toBC v.toBC) ∧
      (∀ {Γx : BC.ExtLftCtx} {S : Finset Lifetime} {Α_w Α' : BC.LftSet}
          {Y Y' U : Multiset Lifetime} {inside : Bool} {μ' : Option Lifetime} {mode : Bool},
        (allowDead = true → mode = true) →
        v.WellFormed D Δ Γ Α_w mode →
        Value.DissolveOcc Γ ℓ₀ τ_f τs Α_l Α_w v →
        Value.DissolveSide Γx.ctx ℓ₀ S Α_w Α' v →
        LftMultiset.ShiftLe Y Y' v.hiddenOf (Value.dissolveAt ℓ₀ v_f v).hiddenOf →
        (Value.dissolveAt ℓ₀ v_f v).HiddenDistinct →
        ForgettableU D Δ Γx μ' Α' Y U inside v → v.AllValidLifetimes Γv →
        DissolveCtx Γ Γx → Y'.toFinset ⊆ S →
        (Value.dissolveAt ℓ₀ v_f v).hiddenOf.toFinset ⊆ S →
        ForgettableU D Δ Γx μ' Α' Y' U inside (Value.dissolveAt ℓ₀ v_f v)) := by
  intro v
  induction hsize : sizeOf v using Nat.strong_induction_on
      generalizing v with
  | h n ih =>
    have ihwGen : ∀ m, m < n → ∀ {w : Value} {Α₀ : BC.LftSet} {mode : Bool},
        (allowDead = true → mode = true) →
        w.WellFormed D Δ Γ Α₀ mode →
        Value.DissolveOcc Γ ℓ₀ τ_f τs Α_l Α₀ w →
        sizeOf w = m → (Value.dissolveAt ℓ₀ v_f w).HiddenDistinct → w.AllValidLifetimes Γv →
        (Value.dissolveAt ℓ₀ v_f w).WellFormed D Δ Γ Α₀ mode ∧
          BC.Subtype D Δ.toBC Γ Α₀
            (Value.dissolveAt ℓ₀ v_f w).toBC w.toBC := by
      intro m hm w Α₀ mode hmode hwf' huniq' hsz hdist' hval'
      exact (ih m hm hsz).1 hmode hwf' huniq' hdist' hval'
    have ihfGen : ∀ m, m < n →
        ∀ {w : Value} {Ξ' : BC.LftCtx} {Α_w Α' : BC.LftSet} {Y Y' : Multiset Lifetime} {inside : Bool}
          {μ' : Option Lifetime} {mode : Bool},
        (allowDead = true → mode = true) →
        w.WellFormed D Δ Γ Α_w mode →
        Value.DissolveOcc Γ ℓ₀ τ_f τs Α_l Α_w w →
        Value.DissolveSide Ξ' ℓ₀ Y'.toFinset Α_w Α' w →
        sizeOf w = m →
        LftMultiset.ShiftLe Y Y' w.hiddenOf (Value.dissolveAt ℓ₀ v_f w).hiddenOf →
        (Value.dissolveAt ℓ₀ v_f w).HiddenDistinct →
        Forgettable D Δ (.ext Ξ') μ' Α' Y inside w → w.AllValidLifetimes Γv →
        BC.Ctx.Le Γ Ξ' → (Value.dissolveAt ℓ₀ v_f w).hiddenOf ≤ Y' →
        Forgettable D Δ (.ext Ξ') μ' Α' Y' inside (Value.dissolveAt ℓ₀ v_f w) := by
      intro m hm w Ξ' Α_w Α' Y Y' inside μ' mode hmode hwf' huniq' hside' hsz hsh' hdist' hf hval' hΞ' hcov'
      exact ((ih m hm hsz).2 (Γx := .ext Ξ') hmode hwf' huniq' hside' hsh' hdist' hf hval'
        ⟨rfl, hΞ'⟩ subset_rfl (Multiset.toFinset_subset.mpr (Multiset.subset_of_le hcov'))).mono_budget
        le_rfl (hsh'.mono (Value.HiddenGrows.dissolveAt ℓ₀ v_f w).le)
    /- The permissive-mode specialisations, used where the descent enters the
       retained value of a dead or cyclic borrow: `Value.WellFormed` checks
       those at `true` unconditionally. -/
    have ihwT : ∀ m, m < n → ∀ {w : Value} {Α₀ : BC.LftSet},
        w.WellFormed D Δ Γ Α₀ true →
        Value.DissolveOcc Γ ℓ₀ τ_f τs Α_l Α₀ w →
        sizeOf w = m → (Value.dissolveAt ℓ₀ v_f w).HiddenDistinct → w.AllValidLifetimes Γv →
        (Value.dissolveAt ℓ₀ v_f w).WellFormed D Δ Γ Α₀ true ∧
          BC.Subtype D Δ.toBC Γ Α₀
            (Value.dissolveAt ℓ₀ v_f w).toBC w.toBC := by
      intro m hm w Α₀ hwf' huniq' hsz hdist' hval'
      exact ihwGen m hm (fun _ => rfl) hwf' huniq' hsz hdist' hval'
    /- The forgettability of a node typed by HasType-Bot inside a smaller value, carried
       across the dissolve (the hypothesis of `HasType.dissolveAt`). -/
    have hbotOf : ∀ {c : Value} {m : Bool}, (allowDead = true → m = true) → sizeOf c < n →
        c.AllValidLifetimes Γv →
        ∀ {P : PathElems} {u : Value} {Α_w : BC.LftSet} {m' : Bool} {Γx' : BC.ExtLftCtx}
          {Α' : BC.LftSet} {Y' U' : Multiset Lifetime}, (m = true → m' = true) → Read c P u →
        u.WellFormed D Δ Γ Α_w m' → DissolveCtx Γ Γx' →
        (Value.dissolveAt ℓ₀ v_f u).HiddenDistinct →
        ForgettableU D Δ Γx' none Α' Y' U' false u →
        ForgettableU D Δ Γx' none Α' (Y' + Value.dissolveGrowth ℓ₀ v_f u) U' false
          (Value.dissolveAt ℓ₀ v_f u) := by
      intro c m hm₀ hsz hvalc P u Α_w m' Γx' Α' Y' U' hmm hr hwu hΓ' hdu hf
      have hm : allowDead = true → m' = true := fun h => hmm (hm₀ h)
      have hlt : sizeOf u < n := lt_of_le_of_lt (Read.sizeOf_le' hr) hsz
      have hsh : LftMultiset.ShiftLe Y' (Y' + Value.dissolveGrowth ℓ₀ v_f u) u.hiddenOf
          (Value.dissolveAt ℓ₀ v_f u).hiddenOf := fun γ => by
        have he := congrArg (Multiset.count γ) (Value.hiddenOf_dissolveAt_eq ℓ₀ v_f u)
        simp only [Multiset.count_add] at he ⊢
        omega
      by_cases habs : Value.DissolveAbsent ℓ₀ u
      · exact (ih (sizeOf u) hlt rfl).2 (Γx := Γx')
          (S := (Y' + Value.dissolveGrowth ℓ₀ v_f u).toFinset ∪
            (Value.dissolveAt ℓ₀ v_f u).hiddenOf.toFinset) hm hwu
          (fun hr' => absurd hr' habs) (.of_absent habs) hsh hdu hf (hvalc.read hr) hΓ'
          Finset.subset_union_left Finset.subset_union_right
      · -- TODO(exadt-w3): HasType-Bot at a node `u` holding the dissolved cyclic mutable loan
        -- (`u` typed at `⊥` inside a loan's content, the dissolved loan below it): the
        -- forgettability transport `forgettable_dissolveAt_step` needs `DissolveOcc` /
        -- `DissolveSide` at `u`, i.e. the well-formedness index at the occurrence keeps `Α_l`
        -- and retargets into the forgettability index of the occurrence. The positional typing
        -- filters its index below the *current* lifetime of a mutable borrow
        -- (HasType-MutableBorrow / -ReservedLoan: `filter(Γ, α^?, Α)`) while well-formedness,
        -- Forgettable-MutableBorrow and Subtype-MutableBorrow filter below the *initial* one
        -- `α₀`, so the retargeting from the well-formedness index of `u` into the HasType-Bot
        -- index is not available from `u`'s position alone. Route (i) (the side condition only
        -- for lifetimes below the current lifetime) fails: the leaf
        -- (`transportForgettableBackward_budget_w`, FALSE without retargeting, D-α) needs every
        -- live witness of `Α_l`, and `Α_l` may hold a live `γ ≤ α₀` with `γ ≰ α` (below an
        -- enclosing visible shared loan). Route (ii) (re-typing `u'` by HasType-Tail over
        -- HasType-Exact with a last ExtSubtype-Bot step) fails on budgets: HasType-Bot binds
        -- `Y₁ ⊎ X ⊆ U` and funds hidden lifetimes through forgettability, HasType-Exact + -Tail
        -- need `(hidden(u') − own(u')) ⊎ Y₁ ⊎ X ⊆ Y ⊎ growth` (false at a root folded ADT
        -- typed by Bot with `Y = U = Y₁ ⊎ X = hidden(u)`, `own = []`). The rule change typing
        -- the content of HasType-MutableBorrow / -ReservedLoan at `filter(Γ, α₀, Α)` was
        -- REJECTED (owner decision, session 26): it makes `HasTypeY.toChain` false (BC
        -- ExtSubtype-MutableBorrow checks the content at the current lifetime). Left together
        -- with the CML-leaf TODO of `forgettable_dissolveAt_step` (both: the restored value's
        -- forgettability at an index lacking witnesses of `Α_l`).
        sorry
    refine ⟨?_, ?_⟩
    · intro Α mode hmode hwf hunique hdist hval
      have ihw : ∀ m, m < n → ∀ {w : Value} {Α₀ : BC.LftSet},
          w.WellFormed D Δ Γ Α₀ mode →
          Value.DissolveOcc Γ ℓ₀ τ_f τs Α_l Α₀ w →
          sizeOf w = m → (Value.dissolveAt ℓ₀ v_f w).HiddenDistinct → w.AllValidLifetimes Γv →
          (Value.dissolveAt ℓ₀ v_f w).WellFormed D Δ Γ Α₀ mode ∧
            BC.Subtype D Δ.toBC Γ Α₀
              (Value.dissolveAt ℓ₀ v_f w).toBC w.toBC := by
        intro m hm w Α₀ hwf' huniq' hsz hdist' hval'
        exact ihwGen m hm hmode hwf' huniq' hsz hdist' hval'
      have ihf : ∀ m, m < n →
          ∀ {w : Value} {Ξ' : BC.LftCtx} {Α_w Α' : BC.LftSet} {Y Y' : Multiset Lifetime} {inside : Bool}
            {μ' : Option Lifetime},
          w.WellFormed D Δ Γ Α_w mode →
          Value.DissolveOcc Γ ℓ₀ τ_f τs Α_l Α_w w →
          Value.DissolveSide Ξ' ℓ₀ Y'.toFinset Α_w Α' w →
          sizeOf w = m →
          LftMultiset.ShiftLe Y Y' w.hiddenOf (Value.dissolveAt ℓ₀ v_f w).hiddenOf →
          (Value.dissolveAt ℓ₀ v_f w).HiddenDistinct →
          Forgettable D Δ (.ext Ξ') μ' Α' Y inside w → w.AllValidLifetimes Γv →
          BC.Ctx.Le Γ Ξ' → (Value.dissolveAt ℓ₀ v_f w).hiddenOf ≤ Y' →
          Forgettable D Δ (.ext Ξ') μ' Α' Y' inside (Value.dissolveAt ℓ₀ v_f w) := by
        intro m hm w Ξ' Α_w Α' Y Y' inside μ' hwf' huniq' hside' hsz hsh' hdist' hf hval' hΞ' hcov'
        exact ihfGen m hm hmode hwf' huniq' hside' hsz hsh' hdist' hf hval' hΞ' hcov'
      cases v with
      | resBorrow | cyclicResBorrow => exact ⟨hwf, .refl rfl⟩
      | resLoan res ℓ a₀ α p c vis b₀ β f ss =>
          have hocc : Value.DissolveOcc Γ ℓ₀ τ_f τs Α_l
              (BC.LftSet.filterLe Γ (some a₀) Α) c :=
            fun hr => hunique (.resLoan rfl rfl hr)
          have hdc : (Value.dissolveAt ℓ₀ v_f c).HiddenDistinct :=
            hdist.read (.resLoan rfl rfl (.base rfl rfl))
          have hc := ihw (sizeOf c) (by simp at hsize; omega) hwf.2.2.2.1 hocc rfl hdc
            hval.2.2.2.2.1
          have hcompat := (hc.2.toCompatRec hD hc.1.toBC hc.1.toBC_closed).trans hwf.2.2.2.2.1
          refine ⟨⟨hwf.1, hwf.2.1, hwf.2.2.1, hc.1, hcompat,
            hwf.2.2.2.2.2.1, hwf.2.2.2.2.2.2.1, ?_, hwf.2.2.2.2.2.2.2.2⟩, ?_⟩
          · intro hvis
            obtain ⟨hd, ht, hf⟩ := hwf.2.2.2.2.2.2.2.1 hvis
            have hc0 : BC.Subtype D Δ.toBC Γ ∅
                (Value.dissolveAt ℓ₀ v_f c).toBC c.toBC :=
              Value.dissolveAt_toBC_subtype_any hdata.restoredToBC _ rfl hwf.2.2.2.1
                hocc.toUnique ∅
            have hsideR : Value.DissolveSide Γ ℓ₀ (Value.dissolveAt ℓ₀ v_f c).hiddenOf.toFinset
                (BC.LftSet.filterLe Γ (some a₀) Α) (BC.LftSet.filterLe Γ (some a₀) Α) c := .tied
            exact ⟨hd, HasType.dissolveAt hD hdata.restoredToBC (BC.Ctx.Le.refl _) ht
              ⟨_, hwf.2.2.2.1⟩ hocc.toUnique hdc
              (hbotOf hmode (by simp at hsize; omega) hval.2.2.2.2.1),
              ihf (sizeOf c) (by simp at hsize; omega) hwf.2.2.2.1 hocc hsideR rfl
                (LftMultiset.ShiftLe.root _ _) hdc hf hval.2.2.2.2.1 (BC.Ctx.Le.refl _) le_rfl⟩
          · cases res with
            | false =>
                cases vis with
                | false => exact .refl (by simp only [Value.dissolveAt, Value.toBC])
                | true => exact .refl (by simp only [Value.dissolveAt, Value.toBC])
            | true =>
                exact Value.dissolveAt_toBC_subtype_any hdata.restoredToBC _ rfl hwf
                  hunique.toUnique Α
      | activatedResLoan α p c β f inner =>
          have hi := ihw (sizeOf inner) (by simp at hsize; omega) hwf.2.2.1
            (fun hr => hunique (.activatedResLoan rfl rfl hr)) rfl
            (hdist.read (.activatedResLoan rfl rfl (.base rfl rfl))) hval.2.2.1
          exact ⟨⟨hwf.1, hwf.2.1, hi.1, HasType.dissolveAt hD hdata.restoredToBC
              (BC.Ctx.Le.refl _) hwf.2.2.2 ⟨_, hwf.2.2.1⟩
              (fun hr => ⟨(hunique (.activatedResLoan rfl rfl hr)).1, (hunique (.activatedResLoan rfl rfl hr)).2.1⟩)
              (hdist.read (.activatedResLoan rfl rfl (.base rfl rfl)))
              (hbotOf hmode (by simp at hsize; omega) hval.2.2.1)⟩,
            .refl (by simp only [Value.dissolveAt, Value.toBC])⟩
      | ghost c ηs =>
          have hc := ihw (sizeOf c) (by simp at hsize; omega) (w := c) hwf
            (fun hr => hunique (.ghost rfl rfl hr)) rfl
            (hdist.read (.ghost rfl rfl (.base rfl rfl))) hval
          simp only [Value.dissolveAt]
          exact ⟨hc.1, by simpa only [Value.toBC] using hc.2⟩
      | activatedResBorrow α p β f inner =>
          have hi := ihw (sizeOf inner) (by simp at hsize; omega) hwf.2.1
            (fun hr => hunique (.activatedResBorrow rfl rfl hr)) rfl
            (hdist.read (.activatedResBorrow rfl rfl (.base rfl rfl))) hval.2.2.1
          exact ⟨⟨hwf.1, hi.1, HasType.dissolveAt hD hdata.restoredToBC
              (BC.Ctx.Le.refl _) hwf.2.2 ⟨_, hwf.2.1⟩
              (fun hr => ⟨(hunique (.activatedResBorrow rfl rfl hr)).1, (hunique (.activatedResBorrow rfl rfl hr)).2.1⟩)
              (hdist.read (.activatedResBorrow rfl rfl (.base rfl rfl)))
              (hbotOf hmode (by simp at hsize; omega) hval.2.2.1)⟩,
            .refl (by simp only [Value.dissolveAt, Value.toBC])⟩
      | cyclicResLoan vis ℓ Α_c b₀ β f ss current =>
          have hocc : Value.DissolveOcc Γ ℓ₀ τ_f τs Α_l Α_c current :=
            fun hr => hunique (.cyclicResLoan rfl rfl hr)
          have hdc : (Value.dissolveAt ℓ₀ v_f current).HiddenDistinct :=
            hdist.read (.cyclicResLoan rfl rfl (.base rfl rfl))
          have hi := ihwT (sizeOf current) (by simp at hsize; omega) hwf.2.2.2.1 hocc rfl hdc
            hval.2.2.2.1
          have hsideC : Value.DissolveSide Γ ℓ₀
              (Value.dissolveAt ℓ₀ v_f current).hiddenOf.toFinset Α_c Α_c current := .tied
          have hforget := ihfGen (sizeOf current) (by simp at hsize; omega)
            (fun _ => rfl) hwf.2.2.2.1 hocc hsideC rfl
            (LftMultiset.ShiftLe.root _ _) hdc hwf.2.2.2.2.1 hval.2.2.2.1 (BC.Ctx.Le.refl _) le_rfl
          refine ⟨⟨hwf.1, hwf.2.1, hwf.2.2.1, hi.1, hforget, hwf.2.2.2.2.2⟩, ?_⟩
          cases vis with
          | false | true => exact .refl (by simp only [Value.dissolveAt, Value.toBC])
      | lit q lv => exact ⟨hwf, .refl rfl⟩
      | fnPtr f τs τ_fn τ_fn_0 => exact ⟨hwf, .refl rfl⟩
      | ifThenElse s b inner τ_i_0 τ =>
          have hinner := ihw (sizeOf inner) (by simp at hsize; omega) hwf.1
            (fun hr => hunique (.ifThenElse rfl rfl hr)) rfl
            (hdist.read (.ifThenElse rfl rfl (.base rfl rfl))) hval.1
          have hcompat := (hinner.2.toCompatRec hD hinner.1.toBC hinner.1.toBC_closed).trans hwf.2.2.1
          refine ⟨⟨hinner.1, hwf.2.1, hcompat, hwf.2.2.2⟩, ?_⟩
          cases b with
          | false =>
              simpa only [Value.dissolveAt, Value.toBC, Bool.false_eq_true, if_false] using
                BC.SubtypeM.ifThenElse (s := s) rfl rfl (.refl rfl) hinner.2
          | true =>
              simpa only [Value.dissolveAt, Value.toBC, if_true] using
                BC.SubtypeM.ifThenElse (s := s) rfl rfl hinner.2 (.refl rfl)
      | var name inner =>
          obtain ⟨τ, hlookup, hinnerWf, htype, hfrozen, hwfτ⟩ := hwf
          have huniqueInner : Value.DissolveOcc Γ ℓ₀ τ_f τs Α_l Α inner :=
            fun hread => hunique (.var rfl rfl hread)
          have hdc : (Value.dissolveAt ℓ₀ v_f inner).HiddenDistinct :=
            hdist.read (.var rfl rfl (.base rfl rfl))
          have hinner := ihwT (sizeOf inner)
            (by simp only [Value.var.sizeOf_spec] at hsize; omega)
            hinnerWf huniqueInner rfl hdc hval
          refine ⟨⟨τ, hlookup, hinner.1,
              HasType.dissolveAt hD hdata.restoredToBC (BC.Ctx.Le.refl _) htype
                ⟨_, hinnerWf⟩ huniqueInner.toUnique hdc
                (hbotOf (c := inner) (fun _ => rfl)
                  (by simp only [Value.var.sizeOf_spec] at hsize; omega) hval),
              Value.Frozen.dissolveAt (hdata.mono_mode (fun _ => rfl))
                hinnerWf huniqueInner.toUnique hfrozen,
              hwfτ.1, ?_⟩,
            .refl (by simp only [Value.dissolveAt, Value.toBC])⟩
          intro hconstraint
          exact ihfGen (sizeOf inner)
            (by simp only [Value.var.sizeOf_spec] at hsize; omega)
            (fun _ => rfl) hinnerWf huniqueInner
            (Value.DissolveSide.of_absent
              (Value.Frozen.dissolveAbsent hfrozen))
            rfl (LftMultiset.ShiftLe.root _ _) hdc (hwfτ.2 hconstraint) hval (BC.Ctx.Le.refl _) le_rfl
      | tuple vs =>
          have hresults : ∀ i (hi : i < vs.length),
              (Value.dissolveAt ℓ₀ v_f vs[i]).WellFormed D Δ Γ Α mode ∧
                BC.Subtype D Δ.toBC Γ Α
                  (Value.dissolveAt ℓ₀ v_f vs[i]).toBC vs[i].toBC := by
            intro i hi
            exact ihw (sizeOf vs[i]) (by
                have hlt := Value.getElem_size_lt vs i hi
                omega)
              (Values.WellFormed.get hwf i hi)
              (hunique.fieldTuple hi)
              rfl (by
                have hdistT : (Value.tuple (vs.map (Value.dissolveAt ℓ₀ v_f))).HiddenDistinct := by
                  simpa only [Value.dissolveAt, Values.dissolveAt_eq_map] using hdist
                have hr := hdistT.read
                  (.fieldTuple rfl (List.getElem?_eq_getElem (by simpa using hi)) rfl
                    (.base rfl rfl))
                simpa only [List.getElem_map] using hr)
              (Values.AllValidLifetimes.get hval i hi)
          have htargetWf :
              Values.WellFormed D Δ Γ Α
                (vs.map (Value.dissolveAt ℓ₀ v_f)) mode :=
            Values.wellFormed_of_get (fun i hi => by
              have hiSource : i < vs.length := by simpa using hi
              simpa only [List.getElem_map] using
                (hresults i hiSource).1)
          refine ⟨by
              simpa only [Value.dissolveAt, Values.dissolveAt_eq_map,
                Value.WellFormed] using htargetWf, ?_⟩
          simp only [Value.dissolveAt, Values.dissolveAt_eq_map, Value.toBC]
          exact .tuple rfl rfl (by simp) (fun i hi => by
            have hiSource : i < vs.length := by simpa using hi
            simpa only [List.getElem_map] using
              (hresults i hiSource).2)
      | mutLoan vis ℓ α₀ α τ'_f τ's => exact ⟨hwf, .refl rfl⟩
      | mutBorrow ℓ α₀ α τ_p_0 τ_p inner =>
          have hinner := ihw (sizeOf inner) (by simp at hsize ⊢; omega)
            hwf.2.2.2.1
            (fun hread => hunique (.derefMutBorrow rfl rfl hread)) rfl
            (hdist.read (.derefMutBorrow rfl rfl (.base rfl rfl))) hval.2.2.2.2
          refine ⟨⟨hwf.1,
              CompatType.ofSubtypeBack hD hwf.2.2.2.1 hinner.1 hinner.2
                hwf.2.1,
              hwf.2.2.1, hinner.1, hwf.2.2.2.2⟩, ?_⟩
          exact Value.dissolveAt_toBC_subtype_any hdata.restoredToBC _ rfl hwf
            hunique.toUnique Α
      | deadMutBorrow α τ_p_0 τ_p τ_c_0 τ_c => exact ⟨hwf, .refl rfl⟩
      | cyclicMutLoan vis ℓ Α_c α τ'_f τ's =>
          by_cases hℓ : ℓ = ℓ₀
          · obtain ⟨hτ_f, hτs, hle⟩ :=
              hunique (Q := []) (.base rfl (by rw [hℓ]))
            have hrestoredWf : v_f.WellFormed D Δ Γ Α mode :=
              (hdata.mono_mode hmode).restoredWf.change_alpha_core (.of_kept hle)
            have hto : v_f.toBC = latestFuture τ'_f τ's := by
              rw [hτ_f, hτs]
              exact hdata.restoredToBC
            have heq :
                Value.dissolveAt ℓ₀ v_f
                    (.cyclicMutLoan vis ℓ Α_c α τ'_f τ's) =
                  if vis then Value.fakeMutLoan α v_f else v_f := by
              simp only [Value.dissolveAt, hℓ, ↓reduceIte]
            rw [heq]
            cases vis with
            | true =>
                refine ⟨hrestoredWf, ?_⟩
                show BC.Subtype D Δ.toBC Γ Α
                  (Value.fakeMutLoan α v_f).toBC _
                simp only [Value.toBC]
                rw [hto]
                exact .refl rfl
            | false =>
                refine ⟨hrestoredWf, ?_⟩
                show BC.Subtype D Δ.toBC Γ Α v_f.toBC _
                simp only [Value.toBC]
                rw [hto]
                exact .refl rfl
          · have heq :
                Value.dissolveAt ℓ₀ v_f
                    (.cyclicMutLoan vis ℓ Α_c α τ'_f τ's) =
                  .cyclicMutLoan vis ℓ Α_c α τ'_f τ's := by
              simp only [Value.dissolveAt, hℓ, ↓reduceIte]
            rw [heq]
            exact ⟨hwf, .refl rfl⟩
      | cyclicMutBorrow ℓ Α_c β τ_p_0 τ_p τ_c_0 τ_c inner =>
          by_cases hℓ : ℓ = ℓ₀
          · have heq :
                Value.dissolveAt ℓ₀ v_f
                    (.cyclicMutBorrow ℓ Α_c β τ_p_0 τ_p τ_c_0 τ_c inner) =
                  .deadMutBorrow none τ_p_0 τ_p τ_c_0 τ_c inner.hiddenOf.toList := by
              simp only [Value.dissolveAt, hℓ, ↓reduceIte]
            rw [heq]
            refine ⟨⟨hwf.1, BC.LftDead.empty,
                hwf.2.2.2.2.1, hwf.2.2.2.2.2⟩, ?_⟩
            simp only [Value.toBC]
            exact .mutBorrow rfl rfl (.deadLe hwf.2.1) (.refl rfl) (.refl rfl)
          · have hocc : Value.DissolveOcc Γ ℓ₀ τ_f τs Α_l Α_c inner :=
              fun hread => hunique (.cyclicMutBorrow rfl rfl hread)
            have hdc : (Value.dissolveAt ℓ₀ v_f inner).HiddenDistinct := by
              simp only [Value.dissolveAt, hℓ, ↓reduceIte] at hdist
              exact hdist.read (.cyclicMutBorrow rfl rfl (.base rfl rfl))
            have hinner := ihwT (sizeOf inner) (by simp at hsize ⊢; omega)
              hwf.2.2.2.1 hocc rfl hdc hval.2.2.2.2.2.2
            have hsub₀ := Value.dissolveAt_toBC_subtype_any hdata.restoredToBC _ rfl
              hwf.2.2.2.1 hocc.toUnique ∅
            have heq :
                Value.dissolveAt ℓ₀ v_f
                    (.cyclicMutBorrow ℓ Α_c β τ_p_0 τ_p τ_c_0 τ_c inner) =
                  .cyclicMutBorrow ℓ Α_c β τ_p_0 τ_p τ_c_0 τ_c
                    (Value.dissolveAt ℓ₀ v_f inner) := by
              simp only [Value.dissolveAt, hℓ, ↓reduceIte]
            rw [heq]
            exact ⟨⟨hwf.1, hwf.2.1,
                HasType.dissolveAt hD hdata.restoredToBC (BC.Ctx.Le.refl _) hwf.2.2.1
                  ⟨_, hwf.2.2.2.1⟩ hocc.toUnique hdc
                  (hbotOf (fun _ => rfl) (by simp at hsize ⊢; omega) hval.2.2.2.2.2.2),
                hinner.1, hwf.2.2.2.2.1, hwf.2.2.2.2.2⟩,
              .refl (by simp only [Value.toBC])⟩
      | virtualMutLoan α₀ α inner τ'_f τ's =>
          have hinnerWf : inner.WellFormed D Δ Γ Α mode := by
            simp only [Value.WellFormed] at hwf
            exact hwf.1
          have hdc : (Value.dissolveAt ℓ₀ v_f inner).HiddenDistinct :=
            hdist.read (.virtualMutLoan rfl rfl (.base rfl rfl))
          have hinner := ihw (sizeOf inner) (by simp at hsize ⊢; omega)
            hinnerWf
            (fun hread => hunique (.virtualMutLoan rfl rfl hread)) rfl hdc hval.2.2.1
          have htyped' :
              HasType D Δ (Γ.kill (some α₀)) Α
                (Value.dissolveAt ℓ₀ v_f inner) τ'_f :=
            HasType.dissolveAt hD hdata.restoredToBC
              (LftCtx.kill_toLftCtx Γ _ ▸ BC.Ctx.Le.kill_self Γ _) hwf.2.2.1 ⟨_, hinnerWf⟩
              (fun hread => ⟨(hunique (.virtualMutLoan rfl rfl hread)).1,
                (hunique (.virtualMutLoan rfl rfl hread)).2.1⟩) hdc
              (hbotOf hmode (by simp at hsize ⊢; omega) hval.2.2.1)
          have hsideV : Value.DissolveSide Γ ℓ₀
              (Value.dissolveAt ℓ₀ v_f inner).hiddenOf.toFinset Α Α inner := .tied
          have hforget :
              Forgettable₀ D Δ (.ext Γ) Α true (Value.dissolveAt ℓ₀ v_f inner) :=
            ihf (sizeOf inner) (by simp at hsize ⊢; omega)
              hinnerWf
              (fun hread => hunique (.virtualMutLoan rfl rfl hread))
              hsideV
              rfl (LftMultiset.ShiftLe.root _ _) hdc hwf.2.2.2.2.1 hval.2.2.1 (BC.Ctx.Le.refl _)
              le_rfl
          exact ⟨⟨hinner.1, hwf.2.1, htyped', hwf.2.2.2.1, hforget,
              hwf.2.2.2.2.2.1, hwf.2.2.2.2.2.2⟩,
            .refl (by simp only [Value.dissolveAt, Value.toBC])⟩
      | fakeMutLoan α inner =>
          have hinner := ihw (sizeOf inner) (by simp at hsize ⊢; omega)
            (w := inner) hwf
            (fun hread => hunique (.fakeMutLoan rfl rfl hread)) rfl
            (hdist.read (.fakeMutLoan rfl rfl (.base rfl rfl))) hval.2
          refine ⟨hinner.1, ?_⟩
          simpa only [Value.dissolveAt, Value.toBC] using
            BC.SubtypeM.mutLoan rfl rfl (.refl rfl) hinner.2
      | shrLoan vis ℓ α inner =>
          cases vis with
          | false =>
              have hinner := ihw (sizeOf inner)
                (by simp at hsize ⊢; omega)
                (w := inner) (Α₀ := Α) (by simpa using hwf.2)
                (fun hread => hunique (.shrLoan rfl rfl hread)) rfl
                (hdist.read (.shrLoan rfl rfl (.base rfl rfl))) hval.2
              refine ⟨⟨hwf.1, by simpa using hinner.1⟩, ?_⟩
              simpa only [Value.dissolveAt, Value.toBC] using hinner.2
          | true =>
              have hinner := ihw (sizeOf inner)
                (by simp at hsize ⊢; omega)
                (w := inner) (Α₀ := insert α Α) (by simpa using hwf.2)
                (fun hread => hunique (.shrLoan rfl rfl hread)) rfl
                (hdist.read (.shrLoan rfl rfl (.base rfl rfl))) hval.2
              refine ⟨⟨hwf.1, by simpa using hinner.1⟩, ?_⟩
              simp only [Value.dissolveAt, Value.toBC]
              exact BC.SubtypeM.shrLoan rfl rfl (.refl rfl) hinner.2
      | shrBorrow ℓ α₀ τ₀ α τ => exact ⟨hwf, .refl rfl⟩
      | deadShrBorrow α τ₀ τ => exact ⟨hwf, .refl rfl⟩
      | box inner =>
          have hinner := ihw (sizeOf inner)
            (by simp only [Value.box.sizeOf_spec] at hsize; omega)
            (w := inner) hwf
            (fun hread => hunique (.derefBox rfl rfl hread)) rfl
            (hdist.read (.derefBox rfl rfl (.base rfl rfl))) hval
          refine ⟨hinner.1, ?_⟩
          simpa only [Value.dissolveAt, Value.toBC] using
            BC.SubtypeM.box rfl rfl hinner.2
      | bot inner τ =>
          cases inner with
          | none => exact ⟨hwf, .refl rfl⟩
          | some inner =>
              have hinner := ihw (sizeOf inner)
                (by
                  simp only [Value.bot.sizeOf_spec,
                    Option.some.sizeOf_spec] at hsize
                  omega)
                hwf.2.2.1
                (fun hread => hunique (.bot rfl rfl hread)) rfl
                (hdist.read (.bot rfl rfl (.base rfl rfl))) hval
              have hforget :
                  Forgettable₀ D Δ (.ext Γ) Α false
                    (Value.dissolveAt ℓ₀ v_f inner) := by
                exact ihf (sizeOf inner)
                  (by
                    simp only [Value.bot.sizeOf_spec,
                      Option.some.sizeOf_spec] at hsize
                    omega)
                  hwf.2.2.1 (fun hread => hunique (.bot rfl rfl hread)) .tied rfl
                  (LftMultiset.ShiftLe.root _ _)
                  (hdist.read (.bot rfl rfl (.base rfl rfl))) hwf.1 hval (BC.Ctx.Le.refl _) le_rfl
              exact ⟨⟨hforget,
                  CompatType.ofSubtypeBack hD hwf.2.2.1 hinner.1
                    hinner.2 hwf.2.1,
                  hinner.1, hwf.2.2.2⟩,
                .refl (by simp only [Value.dissolveAt, Value.toBC])⟩
      | adt T n? cons αs τ's vs ηs =>
          have hvsAdt : Values.AllValidLifetimes Γv vs := by
            cases αs with
            | none => exact hval.1
            | some _ => exact hval.2.2.1
          have hresults : ∀ i (hi : i < vs.length),
              (Value.dissolveAt ℓ₀ v_f vs[i]).WellFormed D Δ Γ Α mode ∧
                BC.Subtype D Δ.toBC Γ Α
                  (Value.dissolveAt ℓ₀ v_f vs[i]).toBC vs[i].toBC := by
            intro i hi
            exact ihw (sizeOf vs[i]) (by
                have hlt := Values.getElem_sizeOf_lt vs i hi
                simp at hsize
                omega)
              (Values.WellFormed.get hwf.2.1 i hi)
              (hunique.fieldAdt hi)
              rfl (by
                have hdistA : (Value.adt T n? cons αs τ's (vs.map (Value.dissolveAt ℓ₀ v_f))
                    ηs).HiddenDistinct := by
                  simpa only [Value.dissolveAt, Values.dissolveAt_eq_map] using hdist
                have hr := hdistA.read
                  (.fieldAdt rfl (List.getElem?_eq_getElem (by simpa using hi)) rfl
                    (.base rfl rfl))
                simpa only [List.getElem_map] using hr)
              (Values.AllValidLifetimes.get hvsAdt i hi)
          have hfieldsWf :
              Values.WellFormed D Δ Γ Α
                (vs.map (Value.dissolveAt ℓ₀ v_f)) mode :=
            Values.wellFormed_of_get (fun i hi => by
              have hiSource : i < vs.length := by simpa using hi
              simpa only [List.getElem_map] using
                (hresults i hiSource).1)
          have htargetWf :
              (Value.adt T n? cons αs τ's
                (vs.map (Value.dissolveAt ℓ₀ v_f)) ηs).WellFormed D Δ Γ Α mode := by
            obtain ⟨⟨T_d, hd, hshape, hlenα, hlenτ, hnnlt, hηs, hctor⟩,
              hvsWf, hwfa⟩ := hwf
            simp only [Value.WellFormed]
            refine ⟨⟨T_d, hd, hshape, hlenα, hlenτ, hnnlt, hηs, ?_⟩,
              hfieldsWf, hwfa⟩
            intro τf hτf
            obtain ⟨hlenvs, hcompat, htyped⟩ := hctor τf hτf
            refine ⟨by simpa using hlenvs, fun k hk hk' => ?_,
              fun hconsFalse => ⟨(htyped hconsFalse).1, (htyped hconsFalse).2.1,
                fun k hk hk' => ?_⟩⟩
            · have hkSource : k < vs.length := by simpa using hk
              have hset :
                  (vs.map (Value.dissolveAt ℓ₀ v_f))[k]'hk =
                    Value.dissolveAt ℓ₀ v_f vs[k] := by
                simp only [List.getElem_map]
              rw [hset]
              exact CompatType.ofSubtypeBack hD
                (Values.WellFormed.get hvsWf k hkSource)
                (hresults k hkSource).1 (hresults k hkSource).2
                (hcompat k hkSource hk')
            · have hkSource : k < vs.length := by simpa using hk
              have hsub_v :=
                (htyped hconsFalse).2.2 k hkSource hk'
              have hset :
                  (vs.map (Value.dissolveAt ℓ₀ v_f))[k]'hk =
                    Value.dissolveAt ℓ₀ v_f vs[k] := by
                simp only [List.getElem_map]
              rw [hset]
              exact HasType.dissolveAt hD hdata.restoredToBC (BC.Ctx.Le.refl _) hsub_v
                ⟨_, Values.WellFormed.get hvsWf k hkSource⟩
                (fun hr => ⟨(hunique (.fieldAdt rfl (List.getElem?_eq_getElem hkSource) rfl hr)).1,
                  (hunique (.fieldAdt rfl (List.getElem?_eq_getElem hkSource) rfl hr)).2.1⟩)
                (by
                  have hdistA : (Value.adt T n? cons αs τ's (vs.map (Value.dissolveAt ℓ₀ v_f))
                      ηs).HiddenDistinct := by
                    simpa only [Value.dissolveAt, Values.dissolveAt_eq_map] using hdist
                  have hr := hdistA.read
                    (.fieldAdt rfl (List.getElem?_eq_getElem (by simpa using hkSource)) rfl
                      (.base rfl rfl))
                  simpa only [List.getElem_map] using hr)
                (hbotOf hmode (by
                    have := Values.getElem_sizeOf_lt vs k hkSource
                    simp at hsize
                    omega) (Values.AllValidLifetimes.get hvsAdt k hkSource))
          refine ⟨by
              simpa only [Value.dissolveAt, Values.dissolveAt_eq_map]
                using htargetWf, ?_⟩
          /- Folded conversion ignores fields; constructor conversion transports them. -/
          cases cons with
          | false =>
              cases αs with
              | none => exact .refl (by simp [Value.dissolveAt, Value.toBC])
              | some lfts => exact .refl (by simp [Value.dissolveAt, Value.toBC])
          | true =>
              simp only [Value.dissolveAt, Values.dissolveAt_eq_map,
                Value.toBC]
              exact .cons rfl rfl rfl (fun _ _ => .refl rfl)
                (by simp)
                (fun k hk => by
                  have hkSource : k < vs.length := by simpa using hk
                  simpa only [List.getElem_map] using
                    (hresults k hkSource).2)
    · intro Γx S Α_w Α' Y Y' U inside μ mode hmode hwf hunique hside hsh hdist hf hval hΓx hYS
        hcovS
      exact Value.forgettable_dissolveAt_step hD (hdata.mono_mode hmode) hvf
        (fun m hm w Γx' S' Α_w' Α'' Y₀ Y₀' U₀ inside' μ' hwf' huniq' hside' hsz hsh' hdist' hf'
            hval' hΓx' hYS' hcovS' =>
          (ih m hm hsz).2 hmode hwf' huniq' hside' hsh' hdist' hf' hval' hΓx' hYS' hcovS')
        (fun m hm w Γx' S' Α_w' Α'' Y₀ Y₀' U₀ inside' μ' hwf' huniq' hside' hsz hsh' hdist' hf'
            hval' hΓx' hYS' hcovS' =>
          (ih m hm hsz).2 (fun _ => rfl) hwf' huniq' hside' hsh' hdist' hf' hval' hΓx' hYS'
            hcovS')
        hsize hwf hunique hside hsh hdist hf hval hΓx hYS hcovS

/-- `Value.dissolveAt_wellFormed`, the mutable half of the bundle. -/
private theorem Value.dissolveAt_wellFormed {Γ : LftCtx} {Λ : Finset LoanId} {Α_l : BC.LftSet} {allowDead : Bool}
    {ℓ₀ : LoanId} {τ_f : BC.Value} {τs : List BC.Value} {v_c v_f : Value}
    (hD : D.WellFormed)
    (hdata : Value.DissolveData D Δ Γ Λ ℓ₀ τ_f τs v_c v_f Α_l allowDead)
    {v : Value} {Α : BC.LftSet} {mode : Bool}
    (hmode : allowDead = true → mode = true)
    (hwf : v.WellFormed D Δ Γ Α mode)
    (hunique : Value.DissolveOcc Γ ℓ₀ τ_f τs Α_l Α v)
    (hdist : (Value.dissolveAt ℓ₀ v_f v).HiddenDistinct)
    {Γv : LftCtx} (hvf : v_f.AllValidLifetimes Γv) (hval : v.AllValidLifetimes Γv) :
    (Value.dissolveAt ℓ₀ v_f v).WellFormed D Δ Γ Α mode ∧
      BC.Subtype D Δ.toBC Γ Α
        (Value.dissolveAt ℓ₀ v_f v).toBC v.toBC :=
  (Value.dissolveAt_bundle hD hdata hvf).1 hmode hwf hunique hdist hval

/-! ## 6 — the shared views survive the rewriting

One induction on the `SharedSubtypeVT` derivation. The give-back needs one
70-line lemma per value constructor (`TransformGiveBackSharedWrite.lean`)
because `Value.SharedTransform` relates two *arbitrary* values; here the target
is a *function* of the source, so a single induction reaches every constructor.

The only case with real content is the dissolved cyclic mutable loan, and it is
the transposition of `Value.returnMutLoan_sharedView`
(`TransformGiveBackShared.lean`): the shared view was taken at some stored
future view `τ_view`, and `SharedSubtypeVT.chain_from_stored_view` climbs the
subtyped chain of `ReorgEnd-CyclicMutableBorrow`'s fifth premise from there to
the restored value. -/

private theorem Value.dissolveAt_sharedView {Γ : LftCtx} {Λ : Finset LoanId} {Α_l : BC.LftSet} {allowDead : Bool}
    {ℓ₀ : LoanId} {τ_f : BC.Value} {τs : List BC.Value} {v_c v_f : Value}
    (hD : D.WellFormed)
    (hdata : Value.DissolveData D Δ Γ Λ ℓ₀ τ_f τs v_c v_f Α_l allowDead) :
    ∀ {U : List (Option Lifetime)} {Γ' : LftCtx} {m : BC.ExtSubtypeMode} {v : Value}
      {τ : BC.Value},
      SharedSubtypeVTB D Δ U Γ' m v τ →
      m.IsShared →
      BC.Ctx.Le Γ Γ' →
      (∃ Α : BC.LftSet, v.WellFormed D Δ Γ Α true ∧
        Value.DissolveOcc Γ ℓ₀ τ_f τs Α_l Α v) →
      Value.SatBelowModeB Γ' U m (Value.dissolveAt ℓ₀ v_f v) →
      SharedSubtypeVTB D Δ U Γ' m (Value.dissolveAt ℓ₀ v_f v) τ := by
  intro U Γ' m v τ hview
  induction hview with
  | resLoanDeadRight ht hd hp hf hi ih =>
      intro hm hΓ hsource hsat
      exact .resLoanDeadRight ht hd hp hf (ih hm hΓ hsource hsat)
  | resBorrowRight ht hi ih =>
      intro hm hΓ hsource hsat
      exact .resBorrowRight ht (ih hm hΓ hsource hsat)
  | resLoan hv ha hb hp hc hmem hs ih =>
      rintro hm hΓ ⟨Α, hw, hocc⟩ hsat
      subst hv
      exact .resLoan rfl ha hb hp
        (ih hm.strict_isShared hΓ ⟨_, hw.2.2.2.1, fun hr => hocc (.resLoan rfl rfl hr)⟩
          Value.SatBelowModeB.modeStrict)
        hmem hs
  | resLoanExists hv hmρ hμ hμU ha hb hp hc hmem hs ih =>
      rintro hm hΓ ⟨Α, hw, hocc⟩ hsat
      subst hv
      exact .resLoanExists rfl hmρ hμ hμU ha hb hp
        (ih ((BC.ExtSubtypeMode.isShared_sharedExists _).cross_isShared _ _) hΓ
          ⟨_, hw.2.2.2.1, fun hr => hocc (.resLoan rfl rfl hr)⟩
          (hsat.crossResLoan hmρ hμU ha))
        hmem hs
  | resBorrow hv ha hb hmem hf hs =>
      intro _ _ _ _
      subst hv
      exact .resBorrow rfl ha hb hmem hf hs
  | resBorrowExists hv hmρ ha hb hmem hc hs =>
      intro _ _ _ _
      subst hv
      exact .resBorrowExists rfl hmρ ha hb hmem hc hs
  | cyclicResLoan hv hb hmem hs =>
      intro _ _ _ _
      subst hv
      exact .cyclicResLoan rfl hb hmem hs
  | cyclicResLoanExists hv hmρ hb hmem hs =>
      intro _ _ _ _
      subst hv
      exact .cyclicResLoanExists rfl hmρ hb hmem hs
  | cyclicResBorrow hv ht hb hmem hf hc =>
      intro _ _ _ _
      subst hv
      exact .cyclicResBorrow rfl ht hb hmem hf hc
  | cyclicResBorrowExists hv ht hmρ hb hmem hc hs =>
      intro _ _ _ _
      subst hv
      exact .cyclicResBorrowExists rfl ht hmρ hb hmem hc hs
  | activatedResLoan hv ht hd hp hc hl ih =>
      rintro hm hΓ ⟨Α, hw, hocc⟩ hsat
      subst hv
      exact .activatedResLoan rfl ht hd hp hc
        (ih hm hΓ ⟨Α, hw.2.2.1, fun hr => hocc (.activatedResLoan rfl rfl hr)⟩
          (by simp only [Value.dissolveAt] at hsat; exact hsat.child (fun _ => Value.sharedHiddenConstraints_activatedResLoan _ _ _ _ _ _)))
  | activatedResBorrow hv ht hl ih =>
      rintro hm hΓ ⟨Α, hw, hocc⟩ hsat
      subst hv
      exact .activatedResBorrow rfl ht
        (ih hm hΓ ⟨Α, hw.2.1, fun hr => hocc (.activatedResBorrow rfl rfl hr)⟩
          (by simp only [Value.dissolveAt] at hsat; exact hsat.child (fun _ => Value.sharedHiddenConstraints_activatedResBorrow _ _ _ _)))
  | activatedResLoanSkip hv hi ih =>
      rintro hm hΓ ⟨Α, hw, hocc⟩ hsat
      subst hv
      exact .activatedResLoanSkip rfl
        (ih hm hΓ ⟨Α, hw.2.2.1, fun hr => hocc (.activatedResLoan rfl rfl hr)⟩
          (by simp only [Value.dissolveAt] at hsat; exact hsat.child (fun _ => Value.sharedHiddenConstraints_activatedResLoan _ _ _ _ _ _)))
  | activatedResBorrowSkip hv hi ih =>
      rintro hm hΓ ⟨Α, hw, hocc⟩ hsat
      subst hv
      exact .activatedResBorrowSkip rfl
        (ih hm hΓ ⟨Α, hw.2.1, fun hr => hocc (.activatedResBorrow rfl rfl hr)⟩
          (by simp only [Value.dissolveAt] at hsat; exact hsat.child (fun _ => Value.sharedHiddenConstraints_activatedResBorrow _ _ _ _)))
  | lit hv hτ hsub =>
      intro _ _ _ _
      subst hv
      exact .lit rfl hτ hsub
  | fnPtr hv hτ hs =>
      intro _ _ _ _
      subst hv
      exact .fnPtr rfl hτ hs
  | var hv hτ hcontains =>
      intro _ _ _ _
      subst hv
      exact .var rfl hτ hcontains
  | tuple hv hτ hlen hcomponents ih =>
      rename_i vs _
      rintro hm hΓΓ' ⟨Α_v, hwf, hunique⟩ hsat
      subst hv
      refine .tuple rfl hτ
        (by simpa [Values.dissolveAt_eq_map] using hlen)
        (fun i hi => ?_)
      have hiSource : i < vs.length := by
        simpa [Values.dissolveAt_eq_map] using hi
      have hstep := ih i hiSource hm hΓΓ'
        ⟨_, Values.WellFormed.get hwf i hiSource,
          hunique.fieldTuple hiSource⟩
        (by
          simp only [Value.dissolveAt, Values.dissolveAt_eq_map] at hsat
          exact hsat.sub (fun _ => Value.sharedHiddenConstraints_tuple_mem_subset
            (List.mem_map_of_mem (List.getElem_mem hiSource))))
      simpa only [Values.dissolveAt_eq_map, List.getElem_map] using hstep
  | mutBorrow hv hτ hle hp hinner ih =>
      rintro hm hΓΓ' ⟨Α_v, hwf, hunique⟩ hsat
      subst hv
      exact .mutBorrow rfl hτ hle hp
        (ih hm.strict_isShared hΓΓ' ⟨_, hwf.2.2.2.1,
            fun hread => hunique (.derefMutBorrow rfl rfl hread)⟩ Value.SatBelowModeB.modeStrict)
  | mutBorrowExists hv hτ hmρ hγ hβ hcompat hinner hsub ih =>
      rintro hm hΓΓ' ⟨Α_v, hwf, hunique⟩ hsat
      subst hv
      exact .mutBorrowExists rfl hτ hmρ hγ hβ hcompat
        (ih (hm.cross_isShared _ _) hΓΓ' ⟨_, hwf.2.2.2.1,
            fun hread => hunique (.derefMutBorrow rfl rfl hread)⟩
          (by simp only [Value.dissolveAt] at hsat; exact hsat.crossMutBorrow hmρ hγ)) hsub
  | cyclicMutBorrow hv hτ hle hp hc =>
      rintro _ hΓΓ' ⟨Α_v, hwf, hunique⟩ _
      subst hv
      simp only [Value.dissolveAt]
      split
      · exact .deadMutBorrow rfl hτ
          (.deadLe (BC.LftDead.leDead (hΓΓ'.lftDead hwf.2.1) hle))
          hp hc
      · exact .cyclicMutBorrow rfl hτ hle hp hc
  | cyclicMutBorrowExists hv hτ hmρ hle hcompat hc =>
      rintro _ hΓΓ' ⟨Α_v, hwf, hunique⟩ _
      subst hv
      simp only [Value.dissolveAt]
      split
      · -- TODO(exadt-w3): SharedSubtype-CyclicMutableBorrow-Exists to
        -- SharedSubtype-DeadMutableBorrow-Exists after the dissolution: the pinned view
        -- `&mut β τ_p,0 τ_c,0 ≤ &mut β' τ'_p τ'_c` (in `⟨Γ, X, ∅⟩`, mode `m`) must be
        -- restated at the dead borrow's lifetime `∅` (`β` is dead); needs ExtSubtype
        -- transitivity in a context with bindable lifetimes.
        sorry
      · exact .cyclicMutBorrowExists rfl hτ hmρ hle hcompat hc
  | deadMutBorrow hv hτ hle hp hc =>
      intro _ _ _ _
      subst hv
      exact .deadMutBorrow rfl hτ hle hp hc
  | deadMutBorrowExists hv hτ hmρ hle hcompat hc =>
      intro _ _ _ _
      subst hv
      exact .deadMutBorrowExists rfl hτ hmρ hle hcompat hc
  | shrBorrow hv hτ hle hshared =>
      intro _ _ _ _
      subst hv
      exact .shrBorrow rfl hτ hle hshared
  | deadShrBorrow hv hτ hle hshared =>
      intro _ _ _ _
      subst hv
      exact .deadShrBorrow rfl hτ hle hshared
  | mutLoan hv hle hmem hshared =>
      intro _ _ _ _
      subst hv
      exact .mutLoan rfl hle hmem hshared
  | mutLoanExists hv hmρ hle hmem hshared =>
      intro _ _ _ _
      subst hv
      exact .mutLoanExists rfl hmρ hle hmem hshared
  | virtualMutLoan hv hle hmem hshared =>
      intro _ _ _ _
      subst hv
      exact .virtualMutLoan rfl hle hmem hshared
  | virtualMutLoanExists hv hmρ hle hmem hshared =>
      intro _ _ _ _
      subst hv
      exact .virtualMutLoanExists rfl hmρ hle hmem hshared
  | cyclicMutLoan hv hmem hshared =>
      rintro hm hΓΓ' ⟨Α_v, hwf, hunique⟩ hsat
      subst hv
      simp only [Value.dissolveAt] at hsat ⊢
      split
      · rename_i hℓ
        rw [if_pos hℓ] at hsat
        have hsatF := Value.SatBelowModeB.of_iteFake hsat
        obtain ⟨hτ_f, hτs, _⟩ :=
          hunique (Q := []) (.base rfl (by rw [hℓ]))
        rw [hτ_f, hτs] at hmem
        obtain ⟨vl, hlen, hfirst, hlast, hsubs, htos⟩ :=
          subtypedValSequence.exists_chain hdata.sequence
        obtain ⟨Α_r, hretained⟩ := hdata.retainedWf
        have hret : ∀ β ∈ Α_l, BC.LftDead Γ β ∨ β ∈ Α_r ∪ Α_l :=
          fun _ hβ => Or.inr (Finset.mem_union_right _ hβ)
        have hsatChain := Value.SatBelowModeB.chain_rev hlen hlast hsubs hsatF
        have hrev := hdata.sequence.subtypeSteps.shcRev
        have hsharedInner :=
          SharedSubtypeVTB.chain_from_stored_view_retarget_hid hD
            hlen hfirst hlast hsubs htos
            (fun i hi hwfi hviewi =>
              hviewi.subtype_of_le_retarget hD hm hΓΓ' (BC.Ctx.Le.refl Γ)
                (BC.Ctx.Le.refl Γ) hΓΓ' hret hwfi (hsatChain i (Nat.le_of_lt hi))
                (hsubs i hi))
            (BC.Ctx.Le.refl Γ) (BC.Ctx.Le.refl Γ) hret
            (hretained.mono_alpha Finset.subset_union_left) hmem
            (fun hwfw htoView hsub =>
              SharedSubtypeVTB.anchor_mutLoanRight hD hm hwfw
                ((hrev.satBelowMode hΓΓ' hsatF.1).sub (fun _ => hsub _)) htoView
                (by
                  rw [LftCtx.kill_toLftCtx]
                  exact BC.Ctx.Le.trans hΓΓ' (BC.Ctx.Le.kill_self _ _))
                -- TODO(exadt-w3): SharedSubtype-CyclicMutableLoan now relates the view through
                -- the pinned relation `pn` (reference 30384077). Missing:
                -- `SharedSubtypeVT.trans` along a `Pin` (its steps bind lifetimes and may use
                -- longer shared-exists modes).
                ((sorry : ∀ {Γ' : BC.LftCtx} {m' : BC.ExtSubtypeMode} {a b : BC.Value},
                  Pin D Δ (.ext Γ') ∅ m' a b → BC.ExtSubtype D Δ.toBC (.ext Γ') ∅ m' a b)
                  hshared))
        split
        · exact .fakeMutLoanSkip rfl hsharedInner
        · exact hsharedInner
      · exact .cyclicMutLoan rfl hmem hshared
  | fakeMutLoan hv hτ hle hinner ih =>
      rintro hm hΓΓ' ⟨Α_v, hwf, hunique⟩ hsat
      subst hv
      exact .fakeMutLoan rfl hτ hle
        (ih hm.strict_isShared hΓΓ' ⟨_, hwf,
            fun hread => hunique (.fakeMutLoan rfl rfl hread)⟩ Value.SatBelowModeB.modeStrict)
  | fakeMutLoanExists hv hτ hmρ hle hinner ih =>
      rintro hm hΓΓ' ⟨Α_v, hwf, hunique⟩ hsat
      subst hv
      exact .fakeMutLoanExists rfl hτ hmρ hle
        (ih BC.ExtSubtypeMode.isShared_sharedStrict hΓΓ' ⟨_, hwf,
            fun hread => hunique (.fakeMutLoan rfl rfl hread)⟩ Value.SatBelowModeB.sharedStrict)
  | virtualMutLoanSkip hv hinner ih =>
      rintro hm hΓΓ' ⟨Α_v, hwf, hunique⟩ hsat
      subst hv
      refine .virtualMutLoanSkip rfl
        (ih hm hΓΓ' ?_ (by simp only [Value.dissolveAt] at hsat; exact hsat.child (fun _ => Value.sharedHiddenConstraints_virtualMutLoan _ _ _ _)))
      simp only [Value.WellFormed] at hwf
      exact ⟨_, hwf.1, fun hread => hunique (.virtualMutLoan rfl rfl hread)⟩
  | fakeMutLoanSkip hv hinner ih =>
      rintro hm hΓΓ' ⟨Α_v, hwf, hunique⟩ hsat
      subst hv
      exact .fakeMutLoanSkip rfl
        (ih hm hΓΓ' ⟨_, hwf,
            fun hread => hunique (.fakeMutLoan rfl rfl hread)⟩
          (by simp only [Value.dissolveAt] at hsat; exact hsat.child (fun _ => Value.sharedHiddenConstraints_fakeMutLoan _)))
  | ghost hv hinner ih =>
      rintro hm hΓΓ' ⟨Α_v, hwf, hunique⟩ hsat
      subst hv
      exact .ghost rfl
        (ih hm hΓΓ' ⟨_, hwf,
            fun hread => hunique (.ghost rfl rfl hread)⟩
          (by simp only [Value.dissolveAt] at hsat; exact hsat.child (fun _ => Value.sharedHiddenConstraints_ghost _)))
  | shrLoan hv hτ hinner ih =>
      rintro hm hΓΓ' ⟨Α_v, hwf, hunique⟩ hsat
      subst hv
      exact .shrLoan rfl hτ
        (ih hm hΓΓ' ⟨_, hwf.2,
            fun hread => hunique (.shrLoan rfl rfl hread)⟩
          (by simp only [Value.dissolveAt] at hsat; exact hsat.child (fun _ => Value.sharedHiddenConstraints_shrLoan _ _ _)))
  | shrLoanLeft hv hinner ih =>
      rintro hm hΓΓ' ⟨Α_v, hwf, hunique⟩ hsat
      subst hv
      exact .shrLoanLeft rfl
        (ih hm hΓΓ' ⟨_, hwf.2,
            fun hread => hunique (.shrLoan rfl rfl hread)⟩
          (by simp only [Value.dissolveAt] at hsat; exact hsat.child (fun _ => Value.sharedHiddenConstraints_shrLoan _ _ _)))
  | box hv hτ hinner ih =>
      rintro hm hΓΓ' ⟨Α_v, hwf, hunique⟩ hsat
      subst hv
      exact .box rfl hτ
        (ih hm hΓΓ' ⟨_, hwf,
            fun hread => hunique (.derefBox rfl rfl hread)⟩
          (by simp only [Value.dissolveAt] at hsat; exact hsat.child (fun _ => Value.sharedHiddenConstraints_box)))
  | botBot hv hτ hc =>
      rename_i v_inner _ _
      intro _ _ _ _
      subst hv
      cases v_inner with
      | none => exact .botBot rfl hτ hc
      | some w => exact .botBot rfl hτ hc
  | botEnter hv hinner ih =>
      rintro hm hΓΓ' ⟨Α_v, hwf, hunique⟩ hsat
      subst hv
      exact .botEnter rfl
        (ih hm hΓΓ' ⟨_, hwf.2.2.1,
            fun hread => hunique (.bot rfl rfl hread)⟩
          (by simp only [Value.dissolveAt] at hsat; exact hsat.child (fun _ => Value.sharedHiddenConstraints_botSome _)))
  | adt hv hτ hd hα hlenτ hcompat hn hηs hηρ hfields hlen hcomponents ih =>
      rintro hm hΓΓ' ⟨Α_v, hwf, hunique⟩ hsat
      subst hv
      refine .adt rfl hτ hd hα hlenτ hcompat hn hηs
        hηρ hfields
        (by simpa [Values.dissolveAt_eq_map] using hlen)
        (fun k hk hk' => ?_)
      have hkSource := hk
      simp only [Values.dissolveAt_eq_map, List.length_map] at hkSource
      have hstep := ih k hkSource hk' hm hΓΓ'
        ⟨_, Values.WellFormed.get hwf.2.1 k hkSource,
          hunique.fieldAdt hkSource⟩
        (by
          simp only [Value.dissolveAt, Values.dissolveAt_eq_map] at hsat
          exact hsat.sub (fun _ => Value.sharedHiddenConstraints_adt_mem_subset
            (List.mem_map_of_mem (List.getElem_mem hkSource))))
      simpa only [Values.dissolveAt_eq_map, List.getElem_map] using hstep
  | adtView hv hτ hmρ hd hα hlenτ hcompat hn hfields hlen hcomponents ih =>
      rintro hm hΓΓ' ⟨Α_v, hwf, hunique⟩ hsat
      subst hv
      refine .adtView rfl hτ hmρ hd hα hlenτ hcompat hn hfields
        (by simpa [Values.dissolveAt_eq_map] using hlen)
        (fun k hk hk' => ?_)
      have hkSource := hk
      simp only [Values.dissolveAt_eq_map, List.length_map] at hkSource
      have hstep := ih k hkSource hk' hm hΓΓ'
        ⟨_, Values.WellFormed.get hwf.2.1 k hkSource,
          hunique.fieldAdt hkSource⟩
        (by
          simp only [Value.dissolveAt, Values.dissolveAt_eq_map] at hsat
          exact hsat.sub (fun _ => Value.sharedHiddenConstraints_adt_mem_subset
            (List.mem_map_of_mem (List.getElem_mem hkSource))))
      simpa only [Values.dissolveAt_eq_map, List.getElem_map] using hstep
  | cons hv hτ hlenτ hcompat hlen hcomponents ih =>
      rintro hm hΓΓ' ⟨Α_v, hwf, hunique⟩ hsat
      subst hv
      refine .cons rfl hτ hlenτ hcompat
        (by simpa [Values.dissolveAt_eq_map] using hlen)
        (fun k hk => ?_)
      have hkSource := hk
      simp only [Values.dissolveAt_eq_map, List.length_map] at hkSource
      have hstep := ih k hkSource hm hΓΓ'
        ⟨_, Values.WellFormed.get hwf.2.1 k hkSource,
          hunique.fieldAdt hkSource⟩
        (by
          simp only [Value.dissolveAt, Values.dissolveAt_eq_map] at hsat
          exact hsat.sub (fun _ => Value.sharedHiddenConstraints_adt_mem_subset
            (List.mem_map_of_mem (List.getElem_mem hkSource))))
      simpa only [Values.dissolveAt_eq_map, List.getElem_map] using hstep
  | bot hτ hcompat =>
      rintro _ hΓΓ' ⟨Α_v, hwf, hunique⟩ _
      have hsub := Value.dissolveAt_toBC_subtype_any hdata.restoredToBC _ rfl hwf
        hunique.toUnique ∅
      have hwr := (hsub.wellFormedL_iff hD).mpr hwf.toBC
      exact .bot hτ ((hsub.toCompatRec hD hwr).trans hcompat)
  | mutLoanRight hτ hinner ih =>
      rintro hm hΓΓ' ⟨Α_v, hwf, hunique⟩ hsat
      exact .mutLoanRight hτ
        (ih BC.ExtSubtypeMode.isShared_sharedStrict
          (by rw [LftCtx.kill_toLftCtx]; exact hΓΓ'.trans (BC.Ctx.Le.kill_self _ _))
          ⟨_, hwf, hunique⟩ Value.SatBelowModeB.sharedStrict)
  | shrLoanRight hτ hinner ih =>
      rintro hm hΓΓ' ⟨Α_v, hwf, hunique⟩ hsat
      exact .shrLoanRight hτ (ih hm hΓΓ' ⟨_, hwf, hunique⟩ hsat)
  | mutLoanRightExists hτ hmρ hinner hsub ih =>
      rintro hm hΓΓ' ⟨Α_v, hwf, hunique⟩ hsat
      exact .mutLoanRightExists hτ hmρ (ih hm hΓΓ' ⟨_, hwf, hunique⟩ hsat) hsub
  | resBorrowRightExists hτ hmρ hinner hsub ih =>
      rintro hm hΓΓ' ⟨Α_v, hwf, hunique⟩ hsat
      exact .resBorrowRightExists hτ hmρ (ih hm hΓΓ' ⟨_, hwf, hunique⟩ hsat) hsub
  | lower hmρ hle hU hinner ih =>
      rintro hm hΓΓ' ⟨Α_v, hwf, hunique⟩ hsat
      exact .lower hmρ hle hU (ih (BC.ExtSubtypeMode.isShared_sharedExists _) hΓΓ'
        ⟨_, hwf, hunique⟩ (hsat.lower hmρ hU))
  | symbolicElim hv ht hs ih =>
      intro _ _ _ _
      subst hv
      exact .symbolicElim rfl ht hs
  | symbolicSubtype hv ht hs ih =>
      intro _ _ _ _
      subst hv
      exact .symbolicSubtype rfl ht hs
  | ifThenElseTrue hv ht hs hi ih =>
      rintro hm hΓ ⟨Α, hw, hocc⟩ hsat
      subst hv
      exact .ifThenElseTrue rfl ht
        (ih hm hΓ ⟨Α, hw.1, fun hr => hocc (.ifThenElse rfl rfl hr)⟩
          (by simp only [Value.dissolveAt] at hsat; exact hsat.child (fun _ => Value.sharedHiddenConstraints_ifThenElse _ _ _ _))) hi
  | ifThenElseFalse hv ht hi hs ih =>
      rintro hm hΓ ⟨Α, hw, hocc⟩ hsat
      subst hv
      exact .ifThenElseFalse rfl ht hi
        (ih hm hΓ ⟨Α, hw.1, fun hr => hocc (.ifThenElse rfl rfl hr)⟩
          (by simp only [Value.dissolveAt] at hsat; exact hsat.child (fun _ => Value.sharedHiddenConstraints_ifThenElse _ _ _ _)))

/-! ## 7 — the bundle -/

/-- The hidden constraints justified below the mode inside the result of a dissolve give
    those of its source, in every weakening of the context. -/
theorem Value.DissolveResult.satBelow_rev {Γ : LftCtx} {Α : BC.LftSet} {ℓ₀ : LoanId}
    {v_f source : Value} {mode : Bool}
    (h : Value.DissolveResult D Δ Γ Α ℓ₀ v_f source mode) {Γ' : LftCtx} {H : Finset Lifetime}
    {m : BC.ExtSubtypeMode} (hle : BC.Ctx.Le Γ Γ')
    (hs : Value.SatBelow Γ' H m (Value.dissolveAt ℓ₀ v_f source)) :
    Value.SatBelow Γ' H m source :=
  (Value.ShcRev.dissolveAt ℓ₀ v_f source).satBelow hle hs

/-- **W4** — the structural bundle of `Value.dissolveAt`, the analogue of
    `Value.endHardShrBorrows_result` (`EndShrBorrowsInvariant.lean`) for the
    cycle dissolution.

    The hypotheses on the rewritten value are what the environment supplies at the call
    site: `Env.WellFormed.bindingsWf` for `hwf`, `Env.WellFormed.loanUnique` (plus
    `EnvRead.det`) for `hunique`, and the pairwise distinctness of the hidden lists of the
    dissolved environment (`hidden_wf`) for `hdist`. -/
theorem Value.dissolveAt_result {Γ : LftCtx} {Λ : Finset LoanId} {Α_l : BC.LftSet} {allowDead : Bool}
    {ℓ₀ : LoanId} {τ_f : BC.Value} {τs : List BC.Value} {v_c v_f : Value}
    (hD : D.WellFormed)
    (hdata : Value.DissolveData D Δ Γ Λ ℓ₀ τ_f τs v_c v_f Α_l allowDead)
    {v : Value} {Α : BC.LftSet} {mode : Bool}
    (hmode : allowDead = true → mode = true)
    (hwf : v.WellFormed D Δ Γ Α mode)
    (hunique : Value.DissolveOcc Γ ℓ₀ τ_f τs Α_l Α v)
    (hdist : (Value.dissolveAt ℓ₀ v_f v).HiddenDistinct)
    {Γv : LftCtx} (hvf : v_f.AllValidLifetimes Γv) (hval : v.AllValidLifetimes Γv) :
    Value.DissolveResult D Δ Γ Α ℓ₀ v_f v mode :=
  let hback := Value.dissolveAt_wellFormed hD hdata hmode hwf hunique hdist hvf hval
  { wellFormed := hback.1
    subtypeBack := hback.2
    shape := (hback.2.toCompatRec hD hback.1.toBC hback.1.toBC_closed).toShape
    sharedView := fun hm hΓΓ' hsat hview =>
      Value.dissolveAt_sharedView hD hdata hview hm hΓΓ'
        ⟨Α, hwf.to_allowDead, hunique⟩ hsat }

end BorrowCheck.LLBCA

end
