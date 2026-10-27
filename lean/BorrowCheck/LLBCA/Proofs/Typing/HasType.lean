module

public import BorrowCheck.LLBCA.Subtyping
public import BorrowCheck.BC.Proofs.ExtSubtyping
public import BorrowCheck.BC.Proofs.ExtEquivCtx
public import BorrowCheck.BC.Proofs.ExtCopy
public import Mathlib.Algebra.BigOperators.Fin

/-!
# Basic properties of extended subtyping chains and `has_type`

Extended subtyping chains `chain(𝒟, Δ, Γ, Y, Α, m, τ_a, τ_b)` and `has_type(𝒟, Δ, Γ, Α, v, τ)`,
which holds when `toBC(v) = τ₀ ≤ τ₁ ≤ … ≤ τₙ = τ` is a chain of
extended subtyping steps `⟨Γ, X_i, ∅⟩, Α, regular ⊢^∃ τ_(i−1) ≤ τ_i` with pairwise disjoint
`X_i ⊆ hidden(v)` (`doc/Proofs/llbca.typ`, § Basic): introduction from one step, extension by
a step in `ext(Γ)`, induction along the chain, and transport of the steps.
-/

@[expose] public section

namespace BorrowCheck.LLBCA

variable {D : BC.DeclCtx}

/-! ### Extended subtyping chains -/

/-- The step context of a chain over `ext(Γ₀)` binding `X`. -/
theorem Chain.ext_ctx (Γ₀ : BC.LftCtx) (X : Finset Lifetime) :
    (BC.ExtLftCtx.ext Γ₀).withExists ((BC.ExtLftCtx.ext Γ₀).exists ∪ X) = ⟨Γ₀, X, ∅⟩ := by
  simp [BC.ExtLftCtx.ext, BC.ExtLftCtx.withExists]

/-- The step context of a chain binding nothing. -/
theorem Chain.empty_ctx (Γ : BC.ExtLftCtx) : Γ.withExists (Γ.exists ∪ ∅) = Γ := by
  simp [BC.ExtLftCtx.withExists]

theorem LftMultiset.subset_def {Y Y' : LftMultiset} :
    Y ⊆ Y' ↔ ∀ γ, Y.count γ ≤ Y'.count γ := Iff.rfl

@[refl] theorem LftMultiset.subset_refl (Y : LftMultiset) : Y ⊆ Y := fun _ => le_rfl

theorem LftMultiset.subset_trans {Y Y' Y'' : LftMultiset} (h : Y ⊆ Y') (h' : Y' ⊆ Y'') :
    Y ⊆ Y'' := fun γ => (h γ).trans (h' γ)

/-- Root budgets `Y_i = hidden(v_i)` fund the parts of a Forgettable-Tuple / -Adt split. -/
theorem Value.hiddenOf_funded_map (vs : List Value) (i : Nat) (hi : i < vs.length)
    (hi' : i < (vs.map fun w => (w.hiddenOf : LftMultiset)).length) :
    (vs[i].hiddenOf : LftMultiset) ⊆ (vs.map fun w => (w.hiddenOf : LftMultiset))[i] := by
  simp only [List.getElem_map]
  exact LftMultiset.subset_refl _

/-- Replacing one part of a funded split by a funded part keeps the split funded. -/
theorem Value.funded_set {vs : List Value} {Ys : List LftMultiset} {i : Nat} {x : Value}
    {y : LftMultiset}
    (h : ∀ j (hj : j < vs.length) (hj' : j < Ys.length), (vs[j].hiddenOf : LftMultiset) ⊆ Ys[j])
    (hx : (x.hiddenOf : LftMultiset) ⊆ y) :
    ∀ j (hj : j < (vs.set i x).length) (hj' : j < (Ys.set i y).length),
      ((vs.set i x)[j].hiddenOf : LftMultiset) ⊆ (Ys.set i y)[j] := by
  intro j hj hj'
  rw [List.getElem_set, List.getElem_set]
  by_cases hij : i = j
  · rw [if_pos hij, if_pos hij]
    exact hx
  · rw [if_neg hij, if_neg hij]
    exact h j (by simpa only [List.length_set] using hj) (by simpa only [List.length_set] using hj')

@[simp] theorem LftMultiset.count_sum (Ys : List LftMultiset) (γ : Lifetime) :
    (LftMultiset.sum Ys).count γ = (Ys.map (fun Y => Y.count γ)).sum := rfl

/-- Each part of a multiset sum is included in the sum. -/
theorem LftMultiset.getElem_subset_sum (Ys : List LftMultiset) (i : Nat) (hi : i < Ys.length) :
    Ys[i] ⊆ LftMultiset.sum Ys := by
  intro γ
  induction Ys generalizing i with
  | nil => simp at hi
  | cons Y Ys ih =>
    cases i with
    | zero => simp
    | succ i =>
      have := ih i (by simpa using hi)
      simp only [LftMultiset.count_sum, List.map_cons, List.sum_cons, List.getElem_cons_succ]
        at this ⊢
      omega

/-- The empty budgets of `n` parts sum into any budget. -/
theorem LftMultiset.sum_replicate_zero_subset (n : Nat) (Y : LftMultiset) :
    LftMultiset.sum (List.replicate n ((0 : Multiset Lifetime) : LftMultiset)) ⊆ Y := by
  intro γ
  simp [LftMultiset.ofMultiset]

/-- The pointwise sum of two lists of multisets of the same length. -/
theorem LftMultiset.sum_mono {Ys Ys' : List LftMultiset} (hlen : Ys.length = Ys'.length)
    (h : ∀ i (hi : i < Ys.length) (hi' : i < Ys'.length), Ys[i] ⊆ Ys'[i]) :
    LftMultiset.sum Ys ⊆ LftMultiset.sum Ys' := by
  induction Ys generalizing Ys' with
  | nil =>
    intro γ
    simp
  | cons Y Ys ih =>
    cases Ys' with
    | nil => simp at hlen
    | cons Y' Ys' =>
      intro γ
      simp only [LftMultiset.count_sum, List.map_cons, List.sum_cons]
      have h0 := h 0 (by simp) (by simp) γ
      have hrest := ih (by simpa using hlen) (fun i hi hi' => h (i + 1) (by simpa using hi)
        (by simpa using hi')) γ
      simp only [LftMultiset.count_sum] at hrest
      simp only [List.getElem_cons_zero] at h0
      omega

/-- `X ⊆ Y` for a set `X` and a multiset `Y`: every lifetime of `X` occurs in `Y`. -/
def LftMultiset.Bounds (Y : LftMultiset) (X : Finset Lifetime) : Prop :=
  ∀ γ ∈ X, 0 < Y.count γ

/-- `⊎_i X_i ⊆ Y`: the steps binding `γ` are at most as many as the occurrences of `γ` in
    `Y`. -/
def LftMultiset.Covers (Y : LftMultiset) {n : Nat} (Xs : Fin n → Finset Lifetime) : Prop :=
  ∀ γ, (Finset.univ.filter (fun i => γ ∈ Xs i)).card ≤ Y.count γ

theorem LftMultiset.Covers.bounds {Y : LftMultiset} {n : Nat} {Xs : Fin n → Finset Lifetime}
    (h : Y.Covers Xs) (i : Fin n) : Y.Bounds (Xs i) := by
  intro γ hγ
  have hpos : 0 < (Finset.univ.filter (fun j => γ ∈ Xs j)).card :=
    Finset.card_pos.mpr ⟨i, by simp [hγ]⟩
  exact lt_of_lt_of_le hpos (h γ)

theorem LftMultiset.Covers.mono {Y Y' : LftMultiset} {n : Nat} {Xs : Fin n → Finset Lifetime}
    (h : Y.Covers Xs) (hY : ∀ γ, Y.count γ ≤ Y'.count γ) : Y'.Covers Xs :=
  fun γ => (h γ).trans (hY γ)

theorem LftMultiset.Covers.snoc_empty {Y : LftMultiset} {n : Nat} {Xs : Fin n → Finset Lifetime}
    (h : Y.Covers Xs) : Y.Covers (Fin.snoc Xs ∅ : Fin (n + 1) → Finset Lifetime) := by
  intro γ
  rw [Finset.card_filter, Fin.sum_univ_castSucc]
  simp only [Fin.snoc_castSucc, Fin.snoc_last, Finset.notMem_empty, if_false, add_zero]
  rw [← Finset.card_filter]
  exact h γ

theorem LftMultiset.Covers.cons_empty {Y : LftMultiset} {n : Nat} {Xs : Fin n → Finset Lifetime}
    (h : Y.Covers Xs) : Y.Covers (Fin.cons ∅ Xs : Fin (n + 1) → Finset Lifetime) := by
  intro γ
  rw [Finset.card_filter, Fin.sum_univ_succ]
  simp only [Fin.cons_succ, Fin.cons_zero, Finset.notMem_empty, if_false, zero_add]
  rw [← Finset.card_filter]
  exact h γ

/-- The empty chain. -/
theorem Chain.refl {Δ : TyVarCtx} {Γ : BC.ExtLftCtx} {Y : LftMultiset} {Α : BC.LftSet}
    {m : BC.ExtSubtypeMode} (a : BC.Value) : Chain D Δ Γ Y Α m a a :=
  ⟨0, fun _ => a, Fin.elim0, rfl, rfl, fun γ => by simp, fun i => i.elim0⟩

/-- A chain of one step binding `X ⊆ Y`. -/
theorem Chain.of_step {Δ : TyVarCtx} {Γ : BC.ExtLftCtx} {Y : LftMultiset}
    {Α : BC.LftSet} {m : BC.ExtSubtypeMode} {a b : BC.Value} {X : Finset Lifetime}
    (hX : Y.Bounds X) (h : BC.ExtSubtype D Δ.toBC (Γ.withExists (Γ.exists ∪ X)) Α m a b) :
    Chain D Δ Γ Y Α m a b := by
  refine ⟨1, fun i => if (i : Nat) = 0 then a else b, fun _ => X, rfl, rfl, ?_, ?_⟩
  · intro γ
    by_cases hγ : γ ∈ X
    · have hc : (Finset.univ.filter (fun _ : Fin 1 => γ ∈ X)).card = 1 := by simp [hγ]
      rw [hc]
      exact hX γ hγ
    · have hc : (Finset.univ.filter (fun _ : Fin 1 => γ ∈ X)).card = 0 := by simp [hγ]
      rw [hc]
      exact Nat.zero_le _
  · intro i
    have hi : i = 0 := Subsingleton.elim i 0
    subst hi
    exact h

/-- A chain of one step binding nothing. -/
theorem Chain.of_ext {Δ : TyVarCtx} {Γ : BC.ExtLftCtx} {Y : LftMultiset}
    {Α : BC.LftSet} {m : BC.ExtSubtypeMode} {a b : BC.Value}
    (h : BC.ExtSubtype D Δ.toBC Γ Α m a b) : Chain D Δ Γ Y Α m a b :=
  .of_step (fun _ hγ => absurd hγ (Finset.notMem_empty _)) ((Chain.empty_ctx Γ).symm ▸ h)

/-- **Appending a step binding nothing** to a chain. -/
theorem Chain.snoc {Δ : TyVarCtx} {Γ : BC.ExtLftCtx} {Y : LftMultiset}
    {Α : BC.LftSet} {m : BC.ExtSubtypeMode} {a b c : BC.Value}
    (h : Chain D Δ Γ Y Α m a b) (h' : BC.ExtSubtype D Δ.toBC Γ Α m b c) :
    Chain D Δ Γ Y Α m a c := by
  obtain ⟨n, τs, Xs, h0, hn, hX, hsteps⟩ := h
  refine ⟨n + 1, Fin.snoc τs c, Fin.snoc Xs ∅, ?_, ?_, LftMultiset.Covers.snoc_empty hX, ?_⟩
  · rw [← h0]
    exact Fin.snoc_castSucc (α := fun _ => BC.Value) c τs 0
  · exact Fin.snoc_last (α := fun _ => BC.Value) c τs
  · intro i
    induction i using Fin.lastCases with
    | last =>
      simp only [Fin.snoc_last, Fin.succ_last, Fin.snoc_castSucc]
      rw [hn, Chain.empty_ctx]
      exact h'
    | cast i =>
      have e : i.castSucc.succ = i.succ.castSucc := rfl
      have h1 := Fin.snoc_castSucc (α := fun _ => BC.Value) c τs i.succ
      have h2 := Fin.snoc_castSucc (α := fun _ => BC.Value) c τs i.castSucc
      have h3 := Fin.snoc_castSucc (α := fun _ => Finset Lifetime) ∅ Xs i
      rw [e, h1, h2, h3]
      exact hsteps i

/-- **Prepending a step binding nothing** to a chain. -/
theorem Chain.cons {Δ : TyVarCtx} {Γ : BC.ExtLftCtx} {Y : LftMultiset}
    {Α : BC.LftSet} {m : BC.ExtSubtypeMode} {a b c : BC.Value}
    (h' : BC.ExtSubtype D Δ.toBC Γ Α m a b) (h : Chain D Δ Γ Y Α m b c) :
    Chain D Δ Γ Y Α m a c := by
  obtain ⟨n, τs, Xs, h0, hn, hX, hsteps⟩ := h
  refine ⟨n + 1, Fin.cons a τs, Fin.cons ∅ Xs, rfl, ?_, LftMultiset.Covers.cons_empty hX, ?_⟩
  · rw [← hn, ← Fin.succ_last]
    exact Fin.cons_succ (α := fun _ => BC.Value) a τs (Fin.last n)
  · intro i
    induction i using Fin.cases with
    | zero =>
      have e : (0 : Fin (n + 1)).castSucc = 0 := rfl
      rw [e, Fin.cons_zero, Fin.cons_zero, Fin.cons_succ, h0, Chain.empty_ctx]
      exact h'
    | succ i =>
      have e : i.succ.castSucc = i.castSucc.succ := rfl
      have h1 := Fin.cons_succ (α := fun _ => BC.Value) a τs i.castSucc
      have h2 := Fin.cons_succ (α := fun _ => BC.Value) a τs i.succ
      have h3 := Fin.cons_succ (α := fun _ => Finset Lifetime) ∅ Xs i
      rw [e, h1, h2, h3]
      exact hsteps i

/-- Enlarging the bindable budget of a chain. -/
theorem Chain.mono_budget {Δ : TyVarCtx} {Γ : BC.ExtLftCtx} {Y Y' : LftMultiset}
    {Α : BC.LftSet} {m : BC.ExtSubtypeMode} {a b : BC.Value}
    (h : Chain D Δ Γ Y Α m a b) (hY : ∀ γ, Y.count γ ≤ Y'.count γ) :
    Chain D Δ Γ Y' Α m a b := by
  obtain ⟨n, τs, Xs, h0, hn, hX, hsteps⟩ := h
  exact ⟨n, τs, Xs, h0, hn, LftMultiset.Covers.mono hX hY, hsteps⟩

/-- **Induction along a chain**: a property that every step preserves. -/
theorem Chain.induction {Δ : TyVarCtx} {Γ : BC.ExtLftCtx} {Y : LftMultiset}
    {Α : BC.LftSet} {m : BC.ExtSubtypeMode} {a b : BC.Value} (P : BC.Value → Prop)
    (h : Chain D Δ Γ Y Α m a b) (h0 : P a)
    (hs : ∀ X, Y.Bounds X → ∀ a b,
      BC.ExtSubtype D Δ.toBC (Γ.withExists (Γ.exists ∪ X)) Α m a b → P a → P b) :
    P b := by
  obtain ⟨n, τs, Xs, hτ0, hn, hX, hsteps⟩ := h
  have hall : ∀ i : Fin (n + 1), P (τs i) := by
    intro i
    induction i using Fin.induction with
    | zero => rw [hτ0]; exact h0
    | succ i ih =>
      exact hs (Xs i) (LftMultiset.Covers.bounds hX i) _ _ (hsteps i) ih
  rw [← hn]
  exact hall _

/-- **Backward induction along a chain**: a property that every step reflects. -/
theorem Chain.induction_back {Δ : TyVarCtx} {Γ : BC.ExtLftCtx} {Y : LftMultiset}
    {Α : BC.LftSet} {m : BC.ExtSubtypeMode} {a b : BC.Value} (P : BC.Value → Prop)
    (h : Chain D Δ Γ Y Α m a b) (hb : P b)
    (hs : ∀ X, Y.Bounds X → ∀ a b,
      BC.ExtSubtype D Δ.toBC (Γ.withExists (Γ.exists ∪ X)) Α m a b → P b → P a) :
    P a := by
  obtain ⟨n, τs, Xs, hτ0, hn, hX, hsteps⟩ := h
  have hall : ∀ i : Fin (n + 1), P (τs i) := by
    intro i
    induction i using Fin.reverseInduction with
    | last => rw [hn]; exact hb
    | cast i ih =>
      exact hs (Xs i) (LftMultiset.Covers.bounds hX i) _ _ (hsteps i) ih
  rw [← hτ0]
  exact hall 0

/-- **Transport of a chain** along an invariant `I` of its types: the steps are mapped by
    a transformation `F` of the types, keeping the bound sets, into a larger budget. -/
theorem Chain.mapInv {D' : BC.DeclCtx} {Δ Δ' : TyVarCtx} {Γ Γ' : BC.ExtLftCtx}
    {Y Y' : LftMultiset} {Α Α' : BC.LftSet} {m m' : BC.ExtSubtypeMode} {a b : BC.Value}
    (I : BC.Value → Prop) (F : BC.Value → BC.Value)
    (h : Chain D Δ Γ Y Α m a b) (hI : I a)
    (hY : ∀ γ, Y.count γ ≤ Y'.count γ)
    (hstep : ∀ X, Y.Bounds X → ∀ a b, I a →
      BC.ExtSubtype D Δ.toBC (Γ.withExists (Γ.exists ∪ X)) Α m a b →
      I b ∧ BC.ExtSubtype D' Δ'.toBC (Γ'.withExists (Γ'.exists ∪ X)) Α' m' (F a) (F b)) :
    Chain D' Δ' Γ' Y' Α' m' (F a) (F b) := by
  obtain ⟨n, τs, Xs, hτ0, hn, hX, hsteps⟩ := h
  have hall : ∀ i : Fin (n + 1), I (τs i) := by
    intro i
    induction i using Fin.induction with
    | zero => rw [hτ0]; exact hI
    | succ i ih => exact (hstep (Xs i) (LftMultiset.Covers.bounds hX i) _ _ ih (hsteps i)).1
  refine ⟨n, fun i => F (τs i), Xs, ?_, ?_, LftMultiset.Covers.mono hX hY,
    fun i => (hstep _ (LftMultiset.Covers.bounds hX i) _ _ (hall _) (hsteps i)).2⟩
  · simp only [hτ0]
  · simp only [hn]

/-- **Transport of a chain**: the steps are mapped by a transformation `F` of the types. -/
theorem Chain.mapGen {D' : BC.DeclCtx} {Δ Δ' : TyVarCtx} {Γ Γ' : BC.ExtLftCtx}
    {Y Y' : LftMultiset} {Α Α' : BC.LftSet} {m m' : BC.ExtSubtypeMode} {a b : BC.Value}
    (F : BC.Value → BC.Value)
    (h : Chain D Δ Γ Y Α m a b)
    (hY : ∀ γ, Y.count γ ≤ Y'.count γ)
    (hstep : ∀ X, Y.Bounds X → ∀ a b,
      BC.ExtSubtype D Δ.toBC (Γ.withExists (Γ.exists ∪ X)) Α m a b →
      BC.ExtSubtype D' Δ'.toBC (Γ'.withExists (Γ'.exists ∪ X)) Α' m' (F a) (F b)) :
    Chain D' Δ' Γ' Y' Α' m' (F a) (F b) :=
  h.mapInv (fun _ => True) F trivial hY
    (fun X hX a b _ hab => ⟨trivial, hstep X hX a b hab⟩)

/-- Transport of a chain step by step, keeping the types and the bound sets. -/
theorem Chain.map {D' : BC.DeclCtx} {Δ Δ' : TyVarCtx} {Γ Γ' : BC.ExtLftCtx}
    {Y Y' : LftMultiset} {Α Α' : BC.LftSet} {m m' : BC.ExtSubtypeMode} {a b : BC.Value}
    (h : Chain D Δ Γ Y Α m a b) (hY : ∀ γ, Y.count γ ≤ Y'.count γ)
    (hstep : ∀ X, Y.Bounds X → ∀ a b,
      BC.ExtSubtype D Δ.toBC (Γ.withExists (Γ.exists ∪ X)) Α m a b →
      BC.ExtSubtype D' Δ'.toBC (Γ'.withExists (Γ'.exists ∪ X)) Α' m' a b) :
    Chain D' Δ' Γ' Y' Α' m' a b :=
  h.mapGen id hY hstep

/-- Transport of a chain to an equivalent context. -/
theorem Chain.equiv {Δ : TyVarCtx} {Γ Γ' : BC.ExtLftCtx} {Y : LftMultiset}
    {Α : BC.LftSet} {m : BC.ExtSubtypeMode} {a b : BC.Value}
    (h : Chain D Δ Γ Y Α m a b) (hE : Γ.Equiv Γ') : Chain D Δ Γ' Y Α m a b :=
  h.map (fun _ => le_rfl) (fun X _ _ _ hab =>
    BC.ExtSubtype.equiv_all.1 hab _ (by rw [hE.2.2.1]; exact hE.withExists _))

/-- Transport of a chain over `ext(Γ₀)` to a mutually weakening context and a larger
    budget. -/
theorem Chain.ext_equiv {Δ : TyVarCtx} {Γ₀ Γ₀' : BC.LftCtx} {Y Y' : LftMultiset}
    {Α : BC.LftSet} {m : BC.ExtSubtypeMode} {a b : BC.Value}
    (hle : BC.Ctx.Le Γ₀ Γ₀') (hge : BC.Ctx.Le Γ₀' Γ₀) (hY : ∀ γ, Y.count γ ≤ Y'.count γ)
    (h : Chain D Δ (.ext Γ₀) Y Α m a b) : Chain D Δ (.ext Γ₀') Y' Α m a b :=
  (h.mono_budget hY).equiv ⟨hle, hge, rfl, subset_rfl⟩

/-- `Chain.induction` over `ext(Γ₀)`, with the step contexts `⟨Γ₀, X, ∅⟩`. -/
theorem Chain.induction_ext {Δ : TyVarCtx} {Γ₀ : BC.LftCtx} {Y : LftMultiset}
    {Α : BC.LftSet} {m : BC.ExtSubtypeMode} {a b : BC.Value} (P : BC.Value → Prop)
    (h : Chain D Δ (.ext Γ₀) Y Α m a b) (h0 : P a)
    (hs : ∀ X, Y.Bounds X → ∀ a b, BC.ExtSubtype D Δ.toBC ⟨Γ₀, X, ∅⟩ Α m a b → P a → P b) :
    P b :=
  h.induction P h0 (fun X hX a b hab => hs X hX a b (Chain.ext_ctx Γ₀ X ▸ hab))

/-- `Chain.induction_back` over `ext(Γ₀)`, with the step contexts `⟨Γ₀, X, ∅⟩`. -/
theorem Chain.induction_back_ext {Δ : TyVarCtx} {Γ₀ : BC.LftCtx} {Y : LftMultiset}
    {Α : BC.LftSet} {m : BC.ExtSubtypeMode} {a b : BC.Value} (P : BC.Value → Prop)
    (h : Chain D Δ (.ext Γ₀) Y Α m a b) (hb : P b)
    (hs : ∀ X, Y.Bounds X → ∀ a b, BC.ExtSubtype D Δ.toBC ⟨Γ₀, X, ∅⟩ Α m a b → P b → P a) :
    P a :=
  h.induction_back P hb (fun X hX a b hab => hs X hX a b (Chain.ext_ctx Γ₀ X ▸ hab))

/-- `Chain.of_step` over `ext(Γ₀)`. -/
theorem Chain.of_step_ext {Δ : TyVarCtx} {Γ₀ : BC.LftCtx} {Y : LftMultiset}
    {Α : BC.LftSet} {m : BC.ExtSubtypeMode} {a b : BC.Value} {X : Finset Lifetime}
    (hX : Y.Bounds X) (h : BC.ExtSubtype D Δ.toBC ⟨Γ₀, X, ∅⟩ Α m a b) :
    Chain D Δ (.ext Γ₀) Y Α m a b :=
  .of_step hX ((Chain.ext_ctx Γ₀ X).symm ▸ h)

/-- `Chain.mapGen` between chains over `ext(·)`, with the step contexts `⟨Γ₀, X, ∅⟩`. -/
theorem Chain.mapGen_ext {D' : BC.DeclCtx} {Δ Δ' : TyVarCtx} {Γ₀ Γ₀' : BC.LftCtx}
    {Y Y' : LftMultiset} {Α Α' : BC.LftSet} {m m' : BC.ExtSubtypeMode} {a b : BC.Value}
    (F : BC.Value → BC.Value)
    (h : Chain D Δ (.ext Γ₀) Y Α m a b)
    (hY : ∀ γ, Y.count γ ≤ Y'.count γ)
    (hstep : ∀ X, Y.Bounds X → ∀ a b, BC.ExtSubtype D Δ.toBC ⟨Γ₀, X, ∅⟩ Α m a b →
      BC.ExtSubtype D' Δ'.toBC ⟨Γ₀', X, ∅⟩ Α' m' (F a) (F b)) :
    Chain D' Δ' (.ext Γ₀') Y' Α' m' (F a) (F b) :=
  h.mapGen F hY (fun X hX a b hab =>
    (Chain.ext_ctx Γ₀' X).symm ▸ hstep X hX a b (Chain.ext_ctx Γ₀ X ▸ hab))

/-- `Chain.map` between chains over `ext(·)`, with the step contexts `⟨Γ₀, X, ∅⟩`. -/
theorem Chain.map_ext {D' : BC.DeclCtx} {Δ Δ' : TyVarCtx} {Γ₀ Γ₀' : BC.LftCtx}
    {Y Y' : LftMultiset} {Α Α' : BC.LftSet} {m m' : BC.ExtSubtypeMode} {a b : BC.Value}
    (h : Chain D Δ (.ext Γ₀) Y Α m a b) (hY : ∀ γ, Y.count γ ≤ Y'.count γ)
    (hstep : ∀ X, Y.Bounds X → ∀ a b, BC.ExtSubtype D Δ.toBC ⟨Γ₀, X, ∅⟩ Α m a b →
      BC.ExtSubtype D' Δ'.toBC ⟨Γ₀', X, ∅⟩ Α' m' a b) :
    Chain D' Δ' (.ext Γ₀') Y' Α' m' a b :=
  h.mapGen_ext id hY hstep

/-- A chain relates types of the same shape. -/
theorem Chain.toShape {Δ : TyVarCtx} {Γ : BC.ExtLftCtx} {Y : LftMultiset}
    {Α : BC.LftSet} {m : BC.ExtSubtypeMode} {a b : BC.Value}
    (h : Chain D Δ Γ Y Α m a b) : a.shape = b.shape :=
  h.induction (fun c => a.shape = c.shape) rfl
    (fun _ _ _ _ hab hsa => hsa.trans hab.toShape)

/-- A chain preserves structural well-formedness (closed world). -/
theorem Chain.wellFormedL_iff (hD : D.WellFormed) {Δ : TyVarCtx} {Γ : BC.ExtLftCtx}
    {Y : LftMultiset} {Α : BC.LftSet} {m : BC.ExtSubtypeMode} {a b : BC.Value}
    (h : Chain D Δ Γ Y Α m a b) (hc : a.Closed := by lcv_close) :
    a.WellFormedL D Δ.toBC ↔ b.WellFormedL D Δ.toBC := by
  have hP := h.induction (fun c => c.Closed ∧ (a.WellFormedL D Δ.toBC ↔ c.WellFormedL D Δ.toBC))
    ⟨hc, Iff.rfl⟩ (fun _ _ _ _ hab ⟨hca, hia⟩ =>
      ⟨(hab.closed_iff hD).mp hca, hia.trans (hab.wellFormedL_iff hD hca)⟩)
  exact hP.2

/-- **A chain relates compatible types** (closed world). -/
theorem Chain.toCompatRec (hD : D.WellFormed) {Δ : TyVarCtx} {Γ : BC.ExtLftCtx}
    {Y : LftMultiset} {Α : BC.LftSet} {m : BC.ExtSubtypeMode} {a b : BC.Value}
    (h : Chain D Δ Γ Y Α m a b) (hw : a.WellFormedL D Δ.toBC)
    (hc : a.Closed := by lcv_close) : BC.Compat D a b := by
  have hP := h.induction (fun c => c.WellFormedL D Δ.toBC ∧ c.Closed ∧ a.shape = c.shape)
    ⟨hw, hc, rfl⟩ (fun _ _ _ _ hab ⟨hwa, hca, hsa⟩ =>
      ⟨(hab.wellFormedL_iff hD hca).mp hwa, (hab.closed_iff hD).mp hca,
        hsa.trans hab.toShape⟩)
  exact BC.Compat.ofShapeRec hw hP.1 hc hP.2.1 hP.2.2

/-- A chain from a well-formed type relates compatible types. -/
theorem Chain.wf_compat {Δ : TyVarCtx} {Γ : BC.ExtLftCtx} {Y : LftMultiset}
    {Α : BC.LftSet} {m : BC.ExtSubtypeMode} {a b : BC.Value}
    (h : Chain D Δ Γ Y Α m a b) (hD : D.WellFormed) (hw : a.WellFormed D Δ.toBC) :
    BC.Compat D a b :=
  h.toCompatRec hD hw.toL hw.closed

/-- The target of a chain from a well-formed type is well formed. -/
theorem Chain.wf_fwd {Δ : TyVarCtx} {Γ : BC.ExtLftCtx} {Y : LftMultiset}
    {Α : BC.LftSet} {m : BC.ExtSubtypeMode} {a b : BC.Value}
    (h : Chain D Δ Γ Y Α m a b) (hD : D.WellFormed) (hw : a.WellFormed D Δ.toBC) :
    b.WellFormed D Δ.toBC :=
  h.induction (fun c => c.WellFormed D Δ.toBC) hw (fun _ _ _ _ hab hwa => hab.wf_fwd hD hwa)

/-! ### Pinned views (`pin`, the reflexive-transitive closure of extended steps) -/

/-- The empty pinned relation. -/
theorem Pin.refl {Δ : TyVarCtx} {Γ : BC.ExtLftCtx} {Α : BC.LftSet}
    {m : BC.ExtSubtypeMode} (a : BC.Value) : Pin D Δ Γ Α m a a :=
  Relation.ReflTransGen.refl

/-- **Concatenation** of pinned relations. -/
theorem Pin.trans {Δ : TyVarCtx} {Γ : BC.ExtLftCtx} {Α : BC.LftSet}
    {m : BC.ExtSubtypeMode} {a b c : BC.Value}
    (h₁ : Pin D Δ Γ Α m a b) (h₂ : Pin D Δ Γ Α m b c) : Pin D Δ Γ Α m a c :=
  Relation.ReflTransGen.trans h₁ h₂

/-- A pinned relation of one step binding `X`. -/
theorem Pin.of_step {Δ : TyVarCtx} {Γ : BC.ExtLftCtx} {Α : BC.LftSet}
    {m : BC.ExtSubtypeMode} {a b : BC.Value} {X : Finset Lifetime}
    (h : BC.ExtSubtype D Δ.toBC (Γ.withExists (Γ.exists ∪ X)) Α m a b) :
    Pin D Δ Γ Α m a b :=
  Relation.ReflTransGen.single ⟨X, h⟩

/-- A pinned relation of one step binding nothing. -/
theorem Pin.of_ext {Δ : TyVarCtx} {Γ : BC.ExtLftCtx} {Α : BC.LftSet}
    {m : BC.ExtSubtypeMode} {a b : BC.Value}
    (h : BC.ExtSubtype D Δ.toBC Γ Α m a b) : Pin D Δ Γ Α m a b :=
  .of_step (X := ∅) ((Chain.empty_ctx Γ).symm ▸ h)

/-- Appending a step binding nothing to a pinned relation. -/
theorem Pin.snoc {Δ : TyVarCtx} {Γ : BC.ExtLftCtx} {Α : BC.LftSet}
    {m : BC.ExtSubtypeMode} {a b c : BC.Value}
    (h : Pin D Δ Γ Α m a b) (h' : BC.ExtSubtype D Δ.toBC Γ Α m b c) : Pin D Δ Γ Α m a c :=
  h.trans (.of_ext h')

/-- Prepending a step binding nothing to a pinned relation. -/
theorem Pin.cons {Δ : TyVarCtx} {Γ : BC.ExtLftCtx} {Α : BC.LftSet}
    {m : BC.ExtSubtypeMode} {a b c : BC.Value}
    (h' : BC.ExtSubtype D Δ.toBC Γ Α m a b) (h : Pin D Δ Γ Α m b c) : Pin D Δ Γ Α m a c :=
  (Pin.of_ext h').trans h

/-- **A chain is a pinned relation** (forgetting its budget). -/
theorem Chain.toPin {Δ : TyVarCtx} {Γ : BC.ExtLftCtx} {Y : LftMultiset}
    {Α : BC.LftSet} {m : BC.ExtSubtypeMode} {a b : BC.Value}
    (h : Chain D Δ Γ Y Α m a b) : Pin D Δ Γ Α m a b := by
  obtain ⟨n, τs, Xs, h0, hn, -, hsteps⟩ := h
  have hall : ∀ i : Fin (n + 1), Pin D Δ Γ Α m a (τs i) := by
    intro i
    induction i using Fin.induction with
    | zero => rw [h0]; exact .refl a
    | succ i ih => exact Relation.ReflTransGen.tail ih ⟨Xs i, hsteps i⟩
  rw [← hn]
  exact hall _

/-- **Induction along a pinned relation**: a property that every step preserves. -/
theorem Pin.induction {Δ : TyVarCtx} {Γ : BC.ExtLftCtx} {Α : BC.LftSet}
    {m : BC.ExtSubtypeMode} {a b : BC.Value} (P : BC.Value → Prop)
    (h : Pin D Δ Γ Α m a b) (h0 : P a)
    (hs : ∀ X a b,
      BC.ExtSubtype D Δ.toBC (Γ.withExists (Γ.exists ∪ X)) Α m a b → P a → P b) :
    P b := by
  induction h with
  | refl => exact h0
  | tail _ hstep ih =>
    obtain ⟨X, hX⟩ := hstep
    exact hs X _ _ hX ih

/-- **Backward induction along a pinned relation**: a property that every step
    reflects. -/
theorem Pin.induction_back {Δ : TyVarCtx} {Γ : BC.ExtLftCtx} {Α : BC.LftSet}
    {m : BC.ExtSubtypeMode} {a b : BC.Value} (P : BC.Value → Prop)
    (h : Pin D Δ Γ Α m a b) (hb : P b)
    (hs : ∀ X a b,
      BC.ExtSubtype D Δ.toBC (Γ.withExists (Γ.exists ∪ X)) Α m a b → P b → P a) :
    P a := by
  induction h using Relation.ReflTransGen.head_induction_on with
  | refl => exact hb
  | head hstep _ ih =>
    obtain ⟨X, hX⟩ := hstep
    exact hs X _ _ hX ih

/-- **Transport of a pinned relation** along an invariant `I` of its types: the steps are
    mapped by a transformation `F` of the types, keeping the bound sets. -/
theorem Pin.mapInv {D' : BC.DeclCtx} {Δ Δ' : TyVarCtx} {Γ Γ' : BC.ExtLftCtx}
    {Α Α' : BC.LftSet} {m m' : BC.ExtSubtypeMode} {a b : BC.Value}
    (I : BC.Value → Prop) (F : BC.Value → BC.Value)
    (h : Pin D Δ Γ Α m a b) (hI : I a)
    (hstep : ∀ X a b, I a →
      BC.ExtSubtype D Δ.toBC (Γ.withExists (Γ.exists ∪ X)) Α m a b →
      I b ∧ BC.ExtSubtype D' Δ'.toBC (Γ'.withExists (Γ'.exists ∪ X)) Α' m' (F a) (F b)) :
    Pin D' Δ' Γ' Α' m' (F a) (F b) := by
  have hP : I b ∧ Pin D' Δ' Γ' Α' m' (F a) (F b) := by
    induction h with
    | refl => exact ⟨hI, .refl _⟩
    | tail _ hs ih =>
      obtain ⟨X, hX⟩ := hs
      obtain ⟨hIc, hc⟩ := hstep X _ _ ih.1 hX
      exact ⟨hIc, ih.2.tail ⟨X, hc⟩⟩
  exact hP.2

/-- **Transport of a pinned relation**: the steps are mapped by a transformation `F`. -/
theorem Pin.mapGen {D' : BC.DeclCtx} {Δ Δ' : TyVarCtx} {Γ Γ' : BC.ExtLftCtx}
    {Α Α' : BC.LftSet} {m m' : BC.ExtSubtypeMode} {a b : BC.Value}
    (F : BC.Value → BC.Value) (h : Pin D Δ Γ Α m a b)
    (hstep : ∀ X a b,
      BC.ExtSubtype D Δ.toBC (Γ.withExists (Γ.exists ∪ X)) Α m a b →
      BC.ExtSubtype D' Δ'.toBC (Γ'.withExists (Γ'.exists ∪ X)) Α' m' (F a) (F b)) :
    Pin D' Δ' Γ' Α' m' (F a) (F b) :=
  h.mapInv (fun _ => True) F trivial (fun X a b _ hab => ⟨trivial, hstep X a b hab⟩)

/-- Transport of a pinned relation step by step, keeping the types and the bound sets. -/
theorem Pin.map {D' : BC.DeclCtx} {Δ Δ' : TyVarCtx} {Γ Γ' : BC.ExtLftCtx}
    {Α Α' : BC.LftSet} {m m' : BC.ExtSubtypeMode} {a b : BC.Value}
    (h : Pin D Δ Γ Α m a b)
    (hstep : ∀ X a b,
      BC.ExtSubtype D Δ.toBC (Γ.withExists (Γ.exists ∪ X)) Α m a b →
      BC.ExtSubtype D' Δ'.toBC (Γ'.withExists (Γ'.exists ∪ X)) Α' m' a b) :
    Pin D' Δ' Γ' Α' m' a b :=
  h.mapGen id hstep

/-- Transport of a pinned relation to an equivalent context. -/
theorem Pin.equiv {Δ : TyVarCtx} {Γ Γ' : BC.ExtLftCtx} {Α : BC.LftSet}
    {m : BC.ExtSubtypeMode} {a b : BC.Value}
    (h : Pin D Δ Γ Α m a b) (hE : Γ.Equiv Γ') : Pin D Δ Γ' Α m a b :=
  h.map (fun X _ _ hab =>
    BC.ExtSubtype.equiv_all.1 hab _ (by rw [hE.2.2.1]; exact hE.withExists _))

/-- Transport of a pinned relation over `ext(Γ₀)` to a mutually weakening context. -/
theorem Pin.ext_equiv {Δ : TyVarCtx} {Γ₀ Γ₀' : BC.LftCtx}
    {Α : BC.LftSet} {m : BC.ExtSubtypeMode} {a b : BC.Value}
    (hle : BC.Ctx.Le Γ₀ Γ₀') (hge : BC.Ctx.Le Γ₀' Γ₀)
    (h : Pin D Δ (.ext Γ₀) Α m a b) : Pin D Δ (.ext Γ₀') Α m a b :=
  h.equiv ⟨hle, hge, rfl, subset_rfl⟩

/-- `Pin.induction` over `ext(Γ₀)`, with the step contexts `⟨Γ₀, X, ∅⟩`. -/
theorem Pin.induction_ext {Δ : TyVarCtx} {Γ₀ : BC.LftCtx}
    {Α : BC.LftSet} {m : BC.ExtSubtypeMode} {a b : BC.Value} (P : BC.Value → Prop)
    (h : Pin D Δ (.ext Γ₀) Α m a b) (h0 : P a)
    (hs : ∀ X a b, BC.ExtSubtype D Δ.toBC ⟨Γ₀, X, ∅⟩ Α m a b → P a → P b) :
    P b :=
  h.induction P h0 (fun X a b hab => hs X a b (Chain.ext_ctx Γ₀ X ▸ hab))

/-- `Pin.induction_back` over `ext(Γ₀)`, with the step contexts `⟨Γ₀, X, ∅⟩`. -/
theorem Pin.induction_back_ext {Δ : TyVarCtx} {Γ₀ : BC.LftCtx}
    {Α : BC.LftSet} {m : BC.ExtSubtypeMode} {a b : BC.Value} (P : BC.Value → Prop)
    (h : Pin D Δ (.ext Γ₀) Α m a b) (hb : P b)
    (hs : ∀ X a b, BC.ExtSubtype D Δ.toBC ⟨Γ₀, X, ∅⟩ Α m a b → P b → P a) :
    P a :=
  h.induction_back P hb (fun X a b hab => hs X a b (Chain.ext_ctx Γ₀ X ▸ hab))

/-- `Pin.of_step` over `ext(Γ₀)`. -/
theorem Pin.of_step_ext {Δ : TyVarCtx} {Γ₀ : BC.LftCtx}
    {Α : BC.LftSet} {m : BC.ExtSubtypeMode} {a b : BC.Value} {X : Finset Lifetime}
    (h : BC.ExtSubtype D Δ.toBC ⟨Γ₀, X, ∅⟩ Α m a b) :
    Pin D Δ (.ext Γ₀) Α m a b :=
  .of_step ((Chain.ext_ctx Γ₀ X).symm ▸ h)

/-- `Pin.mapGen` between pinned relations over `ext(·)`, with the step contexts
    `⟨Γ₀, X, ∅⟩`. -/
theorem Pin.mapGen_ext {D' : BC.DeclCtx} {Δ Δ' : TyVarCtx} {Γ₀ Γ₀' : BC.LftCtx}
    {Α Α' : BC.LftSet} {m m' : BC.ExtSubtypeMode} {a b : BC.Value}
    (F : BC.Value → BC.Value)
    (h : Pin D Δ (.ext Γ₀) Α m a b)
    (hstep : ∀ X a b, BC.ExtSubtype D Δ.toBC ⟨Γ₀, X, ∅⟩ Α m a b →
      BC.ExtSubtype D' Δ'.toBC ⟨Γ₀', X, ∅⟩ Α' m' (F a) (F b)) :
    Pin D' Δ' (.ext Γ₀') Α' m' (F a) (F b) :=
  h.mapGen F (fun X a b hab =>
    (Chain.ext_ctx Γ₀' X).symm ▸ hstep X a b (Chain.ext_ctx Γ₀ X ▸ hab))

/-- `Pin.map` between pinned relations over `ext(·)`, with the step contexts
    `⟨Γ₀, X, ∅⟩`. -/
theorem Pin.map_ext {D' : BC.DeclCtx} {Δ Δ' : TyVarCtx} {Γ₀ Γ₀' : BC.LftCtx}
    {Α Α' : BC.LftSet} {m m' : BC.ExtSubtypeMode} {a b : BC.Value}
    (h : Pin D Δ (.ext Γ₀) Α m a b)
    (hstep : ∀ X a b, BC.ExtSubtype D Δ.toBC ⟨Γ₀, X, ∅⟩ Α m a b →
      BC.ExtSubtype D' Δ'.toBC ⟨Γ₀', X, ∅⟩ Α' m' a b) :
    Pin D' Δ' (.ext Γ₀') Α' m' a b :=
  h.mapGen_ext id hstep

/-- A pinned relation relates types of the same shape. -/
theorem Pin.toShape {Δ : TyVarCtx} {Γ : BC.ExtLftCtx} {Α : BC.LftSet}
    {m : BC.ExtSubtypeMode} {a b : BC.Value}
    (h : Pin D Δ Γ Α m a b) : a.shape = b.shape :=
  h.induction (fun c => a.shape = c.shape) rfl
    (fun _ _ _ hab hsa => hsa.trans hab.toShape)

/-- A pinned relation preserves structural well-formedness (closed world). -/
theorem Pin.wellFormedL_iff (hD : D.WellFormed) {Δ : TyVarCtx} {Γ : BC.ExtLftCtx}
    {Α : BC.LftSet} {m : BC.ExtSubtypeMode} {a b : BC.Value}
    (h : Pin D Δ Γ Α m a b) (hc : a.Closed := by lcv_close) :
    a.WellFormedL D Δ.toBC ↔ b.WellFormedL D Δ.toBC := by
  have hP := h.induction (fun c => c.Closed ∧ (a.WellFormedL D Δ.toBC ↔ c.WellFormedL D Δ.toBC))
    ⟨hc, Iff.rfl⟩ (fun _ _ _ hab ⟨hca, hia⟩ =>
      ⟨(hab.closed_iff hD).mp hca, hia.trans (hab.wellFormedL_iff hD hca)⟩)
  exact hP.2

/-- **A pinned relation relates compatible types** (closed world). -/
theorem Pin.toCompatRec (hD : D.WellFormed) {Δ : TyVarCtx} {Γ : BC.ExtLftCtx}
    {Α : BC.LftSet} {m : BC.ExtSubtypeMode} {a b : BC.Value}
    (h : Pin D Δ Γ Α m a b) (hw : a.WellFormedL D Δ.toBC)
    (hc : a.Closed := by lcv_close) : BC.Compat D a b := by
  have hP := h.induction (fun c => c.WellFormedL D Δ.toBC ∧ c.Closed ∧ a.shape = c.shape)
    ⟨hw, hc, rfl⟩ (fun _ _ _ hab ⟨hwa, hca, hsa⟩ =>
      ⟨(hab.wellFormedL_iff hD hca).mp hwa, (hab.closed_iff hD).mp hca,
        hsa.trans hab.toShape⟩)
  exact BC.Compat.ofShapeRec hw hP.1 hc hP.2.1 hP.2.2

/-- A pinned relation from a well-formed type relates compatible types. -/
theorem Pin.wf_compat {Δ : TyVarCtx} {Γ : BC.ExtLftCtx} {Α : BC.LftSet}
    {m : BC.ExtSubtypeMode} {a b : BC.Value}
    (h : Pin D Δ Γ Α m a b) (hD : D.WellFormed) (hw : a.WellFormed D Δ.toBC) :
    BC.Compat D a b :=
  h.toCompatRec hD hw.toL hw.closed

/-- The target of a pinned relation from a well-formed type is well formed. -/
theorem Pin.wf_fwd {Δ : TyVarCtx} {Γ : BC.ExtLftCtx} {Α : BC.LftSet}
    {m : BC.ExtSubtypeMode} {a b : BC.Value}
    (h : Pin D Δ Γ Α m a b) (hD : D.WellFormed) (hw : a.WellFormed D Δ.toBC) :
    b.WellFormed D Δ.toBC :=
  h.induction (fun c => c.WellFormed D Δ.toBC) hw (fun _ _ _ hab hwa => hab.wf_fwd hD hwa)

/-! ### Typing (`has_type`, a chain binding hidden lifetimes of the value) -/

/-- The multiplicities of a finite multiset. -/
@[simp] theorem LftMultiset.count_ofMultiset (m : Multiset Lifetime) (γ : Lifetime) :
    (LftMultiset.ofMultiset m).count γ = m.count γ := rfl

/-- A set included in a finite multiset is bounded by it. -/
theorem LftMultiset.bounds_ofMultiset {m : Multiset Lifetime} {X : Finset Lifetime}
    (hX : ∀ γ ∈ X, γ ∈ m) : (LftMultiset.ofMultiset m).Bounds X :=
  fun γ hγ => Multiset.count_pos.mpr (hX γ hγ)

/-- The lifetimes bounded by a finite multiset occur in it. -/
theorem LftMultiset.Bounds.mem_ofMultiset {m : Multiset Lifetime} {X : Finset Lifetime}
    (hX : (LftMultiset.ofMultiset m).Bounds X) {γ : Lifetime} (hγ : γ ∈ X) : γ ∈ m :=
  Multiset.count_pos.mp (hX γ hγ)

/-- A larger finite multiset is a larger budget. -/
theorem LftMultiset.count_le_of_le {m m' : Multiset Lifetime} (h : m ≤ m') (γ : Lifetime) :
    (LftMultiset.ofMultiset m).count γ ≤ (LftMultiset.ofMultiset m').count γ :=
  Multiset.count_le_of_le γ h

/-- The ADT hidden lifetimes of a value are hidden in it. -/
theorem Value.mem_hiddenOf_of_mem_hiddenAdt {v : Value} {γ : Lifetime}
    (h : γ ∈ v.hiddenAdt) : γ ∈ v.hiddenOf :=
  Multiset.mem_add.mpr (Or.inl h)

/-- `hidden(v)` grows with its two components. -/
theorem Value.hiddenOf_le {v v' : Value} (hadt : v.hiddenAdt ⊆ v'.hiddenAdt)
    (hret : v.retained ≤ v'.retained) : v.hiddenOf ≤ v'.hiddenOf :=
  add_le_add (Finset.val_le_iff.mpr hadt) hret

/-- Typing of a value at its own BC image (the empty chain). -/
theorem HasType.refl {Δ : TyVarCtx} {Γ : BC.LftCtx} {Α : BC.LftSet} (v : Value) :
    HasType D Δ Γ Α v v.toBC :=
  Chain.refl _

/-- Typing from one extended subtyping step binding hidden lifetimes `X` of the value. -/
theorem HasType.of_step {Δ : TyVarCtx} {Γ : BC.LftCtx} {Α : BC.LftSet} {v : Value}
    {τ : BC.Value} {X : Finset Lifetime} (hX : X ⊆ v.hiddenAdt)
    (h : BC.ExtSubtype D Δ.toBC ⟨Γ, X, ∅⟩ Α .regular v.toBC τ) :
    HasType D Δ Γ Α v τ :=
  Chain.of_step_ext (LftMultiset.bounds_ofMultiset fun _ hγ =>
    Value.mem_hiddenOf_of_mem_hiddenAdt (hX hγ)) h

/-- Typing from an extended subtyping derivation in `ext(Γ)` (no lifetime bound). -/
theorem HasType.of_ext {Δ : TyVarCtx} {Γ : BC.LftCtx} {Α : BC.LftSet} {v : Value}
    {τ : BC.Value} (h : BC.ExtSubtype D Δ.toBC (.ext Γ) Α .regular v.toBC τ) :
    HasType D Δ Γ Α v τ :=
  .of_step (Finset.empty_subset _) h

/-- Typing from a plain BC subtyping derivation (`plain ⇒ extended`, `X = ∅`). -/
theorem HasType.of_subtype {Δ : TyVarCtx} {Γ : BC.LftCtx} {Α : BC.LftSet} {v : Value}
    {τ : BC.Value} (h : BC.Subtype D Δ.toBC Γ Α v.toBC τ) :
    HasType D Δ Γ Α v τ :=
  .of_ext h.toExt

/-- **Typing along an extended step of the type**: a typing followed by a step in
    `ext(Γ)` (a step of the chain binding nothing). -/
theorem HasType.trans_ext {Δ : TyVarCtx} {Γ : BC.LftCtx} {Α : BC.LftSet} {v : Value}
    {τ τ' : BC.Value} (h : HasType D Δ Γ Α v τ)
    (h' : BC.ExtSubtype D Δ.toBC (.ext Γ) Α .regular τ τ') :
    HasType D Δ Γ Α v τ' :=
  Chain.snoc h h'

/-- **Typing below a step of the image**: a value whose BC image is below the image of a
    typed value in `ext(Γ)` (a step of the chain binding nothing), and which keeps its hidden
    lifetimes, is typed at the same type. -/
theorem HasType.cons_ext {Δ : TyVarCtx} {Γ : BC.LftCtx} {Α : BC.LftSet} {v v' : Value}
    {τ : BC.Value} (h' : BC.ExtSubtype D Δ.toBC (.ext Γ) Α .regular v'.toBC v.toBC)
    (hhid : v.hiddenOf ≤ v'.hiddenOf) (h : HasType D Δ Γ Α v τ) :
    HasType D Δ Γ Α v' τ :=
  Chain.cons h' (Chain.mono_budget h (LftMultiset.count_le_of_le hhid))

/-- `HasType.trans_ext` along a plain BC subtyping step. -/
theorem HasType.trans_subtype {Δ : TyVarCtx} {Γ : BC.LftCtx} {Α : BC.LftSet} {v : Value}
    {τ τ' : BC.Value} (h : HasType D Δ Γ Α v τ)
    (h' : BC.Subtype D Δ.toBC Γ Α τ τ') :
    HasType D Δ Γ Α v τ' :=
  h.trans_ext h'.toExt

/-- A typing in `kill(Γ₀, α^?)` is a chain over `kill(ext(Γ₀), α^?)` (the premise form of
    Subtype-VirtualMutableLoan and Forgettable-MutableBorrow). -/
theorem HasType.kill_chain {Δ : TyVarCtx} {Γ₀ : BC.LftCtx} {α : Option Lifetime}
    {Α : BC.LftSet} {v : Value} {τ : BC.Value} (h : HasType D Δ (Γ₀.kill α) Α v τ) :
    Chain D Δ ((BC.ExtLftCtx.ext Γ₀).kill α) v.hiddenOf Α .regular v.toBC τ := by
  rw [BC.ExtLftCtx.kill_ext]
  exact h

/-- Prepending a plain BC subtyping step of `Γ₀` to a chain over `kill(ext(Γ₀), α^?)` (plain
    subtyping is preserved by killing a lifetime). -/
theorem Chain.cons_kill_subtype {Δ : TyVarCtx} {Γ₀ : BC.LftCtx} {α : Option Lifetime}
    {Y : LftMultiset} {Α : BC.LftSet} {a b c : BC.Value}
    (hsub : BC.Subtype D Δ.toBC Γ₀ Α a b)
    (h : Chain D Δ ((BC.ExtLftCtx.ext Γ₀).kill α) Y Α .regular b c) :
    Chain D Δ ((BC.ExtLftCtx.ext Γ₀).kill α) Y Α .regular a c :=
  Chain.cons (by rw [BC.ExtLftCtx.kill_ext]; exact (hsub.kill_mono α).toExt) h

/-- Converse of `HasType.kill_chain`. -/
theorem HasType.of_kill_chain {Δ : TyVarCtx} {Γ₀ : BC.LftCtx} {α : Option Lifetime}
    {Α : BC.LftSet} {v : Value} {τ : BC.Value}
    (h : Chain D Δ ((BC.ExtLftCtx.ext Γ₀).kill α) v.hiddenOf Α .regular v.toBC τ) :
    HasType D Δ (Γ₀.kill α) Α v τ := by
  rw [BC.ExtLftCtx.kill_ext] at h
  exact h

/-- **Induction along a typing chain**: a property of the BC image of the value that
    every step (binding some hidden lifetimes of the value) preserves holds of the type. -/
theorem HasType.induction {Δ : TyVarCtx} {Γ : BC.LftCtx} {Α : BC.LftSet} {v : Value}
    {τ : BC.Value} (P : BC.Value → Prop) (h : HasType D Δ Γ Α v τ) (h0 : P v.toBC)
    (hs : ∀ X, (LftMultiset.ofMultiset v.hiddenOf).Bounds X → ∀ a b,
      BC.ExtSubtype D Δ.toBC ⟨Γ, X, ∅⟩ Α .regular a b → P a → P b) :
    P τ :=
  Chain.induction_ext P h h0 hs

/-- **Backward induction along a typing chain**: a property of the type that every
    step reflects holds of the BC image of the value. -/
theorem HasType.induction_back {Δ : TyVarCtx} {Γ : BC.LftCtx} {Α : BC.LftSet} {v : Value}
    {τ : BC.Value} (P : BC.Value → Prop) (h : HasType D Δ Γ Α v τ) (hτ : P τ)
    (hs : ∀ X, (LftMultiset.ofMultiset v.hiddenOf).Bounds X → ∀ a b,
      BC.ExtSubtype D Δ.toBC ⟨Γ, X, ∅⟩ Α .regular a b → P b → P a) :
    P v.toBC :=
  Chain.induction_back_ext P h hτ hs

/-- **Transport of a typing chain** along an invariant `I` of the types of the chain: the
    steps are mapped by a transformation `F` of the types, keeping the bound sets, to a value
    hiding at least as much. -/
theorem HasType.mapInv {D' : BC.DeclCtx} {Δ Δ' : TyVarCtx} {Γ Γ' : BC.LftCtx}
    {Α Α' : BC.LftSet} {v v' : Value} {τ : BC.Value}
    (I : BC.Value → Prop) (F : BC.Value → BC.Value)
    (h : HasType D Δ Γ Α v τ) (hI : I v.toBC) (hbc : v'.toBC = F v.toBC)
    (hhid : v.hiddenOf ≤ v'.hiddenOf)
    (hstep : ∀ X, (LftMultiset.ofMultiset v.hiddenOf).Bounds X → ∀ a b, I a →
      BC.ExtSubtype D Δ.toBC ⟨Γ, X, ∅⟩ Α .regular a b →
      I b ∧ BC.ExtSubtype D' Δ'.toBC ⟨Γ', X, ∅⟩ Α' .regular (F a) (F b)) :
    HasType D' Δ' Γ' Α' v' (F τ) := by
  have h' := Chain.mapInv (Γ' := .ext Γ') (Y' := v'.hiddenOf) (Α' := Α') (m' := .regular)
    (D' := D') (Δ' := Δ') I F h hI (LftMultiset.count_le_of_le hhid)
    (fun X hX a b hIa hab => by
      obtain ⟨hIb, hst⟩ := hstep X hX a b hIa (Chain.ext_ctx Γ X ▸ hab)
      exact ⟨hIb, (Chain.ext_ctx Γ' X).symm ▸ hst⟩)
  unfold HasType
  rw [hbc]
  exact h'

/-- **Transport of a typing chain**: the steps are mapped by a transformation `F` of the
    types, keeping the bound sets, to a value hiding at least as much. -/
theorem HasType.mapGen {D' : BC.DeclCtx} {Δ Δ' : TyVarCtx} {Γ Γ' : BC.LftCtx}
    {Α Α' : BC.LftSet} {v v' : Value} {τ : BC.Value}
    (F : BC.Value → BC.Value)
    (h : HasType D Δ Γ Α v τ) (hbc : v'.toBC = F v.toBC)
    (hhid : v.hiddenOf ≤ v'.hiddenOf)
    (hstep : ∀ X, (LftMultiset.ofMultiset v.hiddenOf).Bounds X → ∀ a b,
      BC.ExtSubtype D Δ.toBC ⟨Γ, X, ∅⟩ Α .regular a b →
      BC.ExtSubtype D' Δ'.toBC ⟨Γ', X, ∅⟩ Α' .regular (F a) (F b)) :
    HasType D' Δ' Γ' Α' v' (F τ) :=
  h.mapInv (fun _ => True) F trivial hbc hhid
    (fun X hX a b _ hab => ⟨trivial, hstep X hX a b hab⟩)

/-- Transport of a typing chain step by step, keeping the types and the bound sets. -/
theorem HasType.map {D' : BC.DeclCtx} {Δ Δ' : TyVarCtx} {Γ Γ' : BC.LftCtx}
    {Α Α' : BC.LftSet} {v v' : Value} {τ : BC.Value}
    (h : HasType D Δ Γ Α v τ) (hbc : v'.toBC = v.toBC) (hhid : v.hiddenOf ≤ v'.hiddenOf)
    (hstep : ∀ X, (LftMultiset.ofMultiset v.hiddenOf).Bounds X → ∀ a b,
      BC.ExtSubtype D Δ.toBC ⟨Γ, X, ∅⟩ Α .regular a b →
      BC.ExtSubtype D' Δ'.toBC ⟨Γ', X, ∅⟩ Α' .regular a b) :
    HasType D' Δ' Γ' Α' v' τ :=
  h.mapGen id hbc hhid hstep

/-- **Typing relates compatible types** (closed world). -/
theorem HasType.toCompatRec (hD : D.WellFormed) {Δ : TyVarCtx} {Γ : BC.LftCtx}
    {Α : BC.LftSet} {v : Value} {τ : BC.Value} (h : HasType D Δ Γ Α v τ)
    (hw : v.toBC.WellFormedL D Δ.toBC) (hc : v.toBC.Closed := by lcv_close) :
    BC.Compat D v.toBC τ := by
  have hP := h.induction (fun a => a.WellFormedL D Δ.toBC ∧ a.Closed ∧ v.toBC.shape = a.shape)
    ⟨hw, hc, rfl⟩ (fun _ _ _ _ hab ⟨hwa, hca, hsa⟩ =>
      ⟨(hab.wellFormedL_iff hD hca).mp hwa, (hab.closed_iff hD).mp hca,
        hsa.trans hab.toShape⟩)
  exact BC.Compat.ofShapeRec hw hP.1 hc hP.2.1 hP.2.2

/-- A pinned view relates types of the same shape. -/
theorem pinned_toShape {Δ : TyVarCtx} {Γ : BC.ExtLftCtx}
    {Α : BC.LftSet} {m : BC.ExtSubtypeMode} {a b : BC.Value}
    (h : Pin D Δ Γ Α m a b) : a.shape = b.shape :=
  h.toShape

/-- **Typing relates types of the same shape.** -/
theorem HasType.toShape {Δ : TyVarCtx} {Γ : BC.LftCtx} {Α : BC.LftSet} {v : Value}
    {τ : BC.Value} (h : HasType D Δ Γ Α v τ) : v.toBC.shape = τ.shape :=
  h.induction (fun a => v.toBC.shape = a.shape) rfl
    (fun _ _ _ _ hab hsa => hsa.trans hab.toShape)

/-- Typing relates compatible types (well-formed image). -/
theorem HasType.wf_compat {Δ : TyVarCtx} {Γ : BC.LftCtx} {Α : BC.LftSet} {v : Value}
    {τ : BC.Value} (h : HasType D Δ Γ Α v τ) (hD : D.WellFormed)
    (hw : v.toBC.WellFormed D Δ.toBC) : BC.Compat D v.toBC τ :=
  h.toCompatRec hD hw.toL hw.closed

/-- The type of a value with a well-formed image is well formed. -/
theorem HasType.wf_fwd {Δ : TyVarCtx} {Γ : BC.LftCtx} {Α : BC.LftSet} {v : Value}
    {τ : BC.Value} (h : HasType D Δ Γ Α v τ) (hD : D.WellFormed)
    (hw : v.toBC.WellFormed D Δ.toBC) : τ.WellFormed D Δ.toBC :=
  h.induction (fun a => a.WellFormed D Δ.toBC) hw (fun _ _ _ _ hab hwa => hab.wf_fwd hD hwa)

/-- A pinned view relates compatible types (closed world). -/
theorem pinned_toCompatRec (hD : D.WellFormed) {Δ : TyVarCtx} {Γ : BC.ExtLftCtx}
    {Α : BC.LftSet} {m : BC.ExtSubtypeMode} {a b : BC.Value}
    (h : Pin D Δ Γ Α m a b) (hw : a.WellFormedL D Δ.toBC)
    (hc : a.Closed := by lcv_close) : BC.Compat D a b :=
  h.toCompatRec hD hw hc

/-- A pinned view preserves structural well-formedness (closed world). -/
theorem pinned_wellFormedL_iff (hD : D.WellFormed) {Δ : TyVarCtx} {Γ : BC.ExtLftCtx}
    {Α : BC.LftSet} {m : BC.ExtSubtypeMode} {a b : BC.Value}
    (h : Pin D Δ Γ Α m a b) (hc : a.Closed := by lcv_close) :
    a.WellFormedL D Δ.toBC ↔ b.WellFormedL D Δ.toBC :=
  h.wellFormedL_iff hD hc

/-- Enlarging the enclosing shared-loan set of a typing. -/
theorem HasType.mono_alpha {Δ : TyVarCtx} {Γ : BC.LftCtx} {Α Α' : BC.LftSet} {v : Value}
    {τ : BC.Value} (h : HasType D Δ Γ Α v τ) (hsub : Α ⊆ Α') : HasType D Δ Γ Α' v τ :=
  h.map rfl le_rfl (fun _ _ _ _ hab =>
    BC.ExtSubtype.retarget_alpha hab (fun _ hβ => Or.inr (Or.inl (hsub hβ))))

/-- The reflexive pinned view (with no bound lifetime). -/
theorem pinned_refl {Δ : TyVarCtx} {Γ : BC.ExtLftCtx}
    {Α : BC.LftSet} {m : BC.ExtSubtypeMode} (τ : BC.Value) :
    Pin D Δ Γ Α m τ τ :=
  Pin.refl τ

/-- **Relaxed copyability is preserved by going down a typing.** -/
theorem HasType.copyableD {Δ : TyVarCtx} {Δ' : BC.TyVarCtx} {Γ : BC.LftCtx} {Α : BC.LftSet}
    {v : Value} {τ : BC.Value} (h : HasType D Δ Γ Α v τ) :
    (∀ α : Option Lifetime, BC.LftDead Γ α → Γ.kill α = Γ) →
    τ.CopyableD Γ Δ' → v.toBC.CopyableD Γ Δ' := by
  intro hkill hτ
  exact h.induction_back (fun a => a.CopyableD Γ Δ') hτ
    (fun _ _ _ _ hab hb => hab.copyableD (fun _ => nofun) hkill hb)

/-- The target of a pinned view of a well-formed type is well formed. -/
theorem pinned_wf_fwd {Δ : TyVarCtx} {Γ : BC.ExtLftCtx}
    {Α : BC.LftSet} {m : BC.ExtSubtypeMode} {a b : BC.Value}
    (h : Pin D Δ Γ Α m a b) (hD : D.WellFormed)
    (hw : a.WellFormed D Δ.toBC) : b.WellFormed D Δ.toBC :=
  h.wf_fwd hD hw

/-- Typing depends only on the BC image and the hidden lifetimes of the value. -/
theorem HasType.hwrap_congr {Δ : TyVarCtx} {Γ : BC.LftCtx}
    {Α : BC.LftSet} {v v' : Value} {τ : BC.Value} (heq : v'.toBC = v.toBC)
    (hhid : v'.hiddenOf = v.hiddenOf)
    (h : HasType D Δ Γ Α v τ) : HasType D Δ Γ Α v' τ :=
  h.map heq hhid.ge (fun _ _ _ _ hab => hab)

end BorrowCheck.LLBCA

end
