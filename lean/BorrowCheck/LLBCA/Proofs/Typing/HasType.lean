module

public import BorrowCheck.LLBCA.Subtyping
public import BorrowCheck.BC.Proofs.ExtSubtyping
public import BorrowCheck.BC.Proofs.ExtEquivCtx
public import BorrowCheck.BC.Proofs.ExtCopy
public import BorrowCheck.BC.Proofs.ExtLftCtx
public import BorrowCheck.BC.Proofs.ExtMonoGen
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

/-- The mode condition of a pinned step: `m` itself or, when `m = shared-exists(ρ^?)`, a
    longer view `shared-exists(μ^?)` with `Γ ⊢ ρ^? ≤ μ^?` (the condition inlined in `Pin`). -/
def Pin.StepMode (Γ : BC.ExtLftCtx) (m m' : BC.ExtSubtypeMode) : Prop :=
  m' = m ∨ ∃ ρ μ, m = .sharedExists ρ ∧ m' = .sharedExists μ ∧ BC.LftLe Γ.ctx ρ μ

theorem Pin.StepMode.self {Γ : BC.ExtLftCtx} {m : BC.ExtSubtypeMode} : Pin.StepMode Γ m m :=
  Or.inl rfl

/-- The step mode condition only depends on the orderings of the context. -/
theorem Pin.StepMode.mono {Γ Γ' : BC.ExtLftCtx} {m m' : BC.ExtSubtypeMode}
    (hle : ∀ a b, BC.LftLe Γ.ctx a b → BC.LftLe Γ'.ctx a b) (h : Pin.StepMode Γ m m') :
    Pin.StepMode Γ' m m' := by
  rcases h with h | ⟨ρ, μ, hm, hm', hρμ⟩
  · exact Or.inl h
  · exact Or.inr ⟨ρ, μ, hm, hm', hle _ _ hρμ⟩

/-- Outside `shared-exists`, a pinned step is in the mode of the relation. -/
theorem Pin.StepMode.eq_of_ne {Γ : BC.ExtLftCtx} {m m' : BC.ExtSubtypeMode}
    (hne : ∀ ρ, m ≠ .sharedExists ρ) (h : Pin.StepMode Γ m m') : m' = m := by
  rcases h with h | ⟨ρ, _, hm, _, _⟩
  · exact h
  · exact absurd hm (hne ρ)

/-- A pinned step in `shared-strict` is in `shared-strict`. -/
theorem Pin.StepMode.eq_sharedStrict {Γ : BC.ExtLftCtx} {m' : BC.ExtSubtypeMode}
    (h : Pin.StepMode Γ .sharedStrict m') : m' = .sharedStrict :=
  h.eq_of_ne (fun _ h => by cases h)

/-- A pinned step of a relation in `m.strict` is in `m.strict`. -/
theorem Pin.StepMode.eq_strict {Γ : BC.ExtLftCtx} {m m' : BC.ExtSubtypeMode}
    (h : Pin.StepMode Γ m.strict m') : m' = m.strict :=
  h.eq_of_ne (fun ρ h => by cases m <;> simp [BC.ExtSubtypeMode.strict] at h)

/-- The alias constraints `{f_i ≤ κ_i, κ_i ≤ f_i | i}` of a pinned relation (as in `Pin`). -/
def Pin.aliasCs (fs κs : List Lifetime) : List BC.LftOptConstraint :=
  (fs.zip κs).flatMap fun p => [⟨some p.1, some p.2⟩, ⟨some p.2, some p.1⟩]

/-- The lifetime context `(Γ₀ ∪ {f⃗}) ∪ {f_i ≤ κ_i, κ_i ≤ f_i | i}` of the steps of a pinned
    relation with the aliases `fs` of `κs`. -/
noncomputable def Pin.aliasLft (Γ₀ : BC.LftCtx) (fs κs : List Lifetime) : BC.LftCtx :=
  (Γ₀.extend fs []).extend [] (Pin.aliasCs fs κs)

/-- The context `Γ' = (Γ ∪ {f⃗}) ∪ {f_i ≤ κ_i, κ_i ≤ f_i | i}` of the steps of a pinned
    relation with the aliases `fs` of `κs` (as in `Pin`). -/
noncomputable def Pin.aliasCtx (Γ : BC.ExtLftCtx) (fs κs : List Lifetime) : BC.ExtLftCtx :=
  (Γ.extend fs []).extendC (Pin.aliasCs fs κs)

/-- A step over `Γ` binding some `X`, taken in the alias context `Γ'`, in a mode satisfying
    `M`. -/
def Pin.StepM (D : BC.DeclCtx) (Δ : TyVarCtx) (Γ Γ' : BC.ExtLftCtx) (Α : BC.LftSet)
    (M : BC.ExtSubtypeMode → Prop) (τ τ' : BC.Value) : Prop :=
  ∃ (X : Finset Lifetime) (m' : BC.ExtSubtypeMode), M m' ∧
    BC.ExtSubtype D Δ.toBC (Γ'.withExists (Γ.exists ∪ X)) Α m' τ τ'

/-- A step of a pinned relation over `Γ`, taken in the alias context `Γ'`. -/
def Pin.Step (D : BC.DeclCtx) (Δ : TyVarCtx) (Γ Γ' : BC.ExtLftCtx) (Α : BC.LftSet)
    (m : BC.ExtSubtypeMode) (τ τ' : BC.Value) : Prop :=
  Pin.StepM D Δ Γ Γ' Α (Pin.StepMode Γ m) τ τ'

/-- The conditions on the aliases `fs` of `κs` of a pinned relation over `Γ`, apart from the
    endpoints: as many aliases as aliased lifetimes, pairwise distinct aliases not in `Γ`,
    aliased lifetimes live. -/
def Pin.AliasesCtx (Γ : BC.ExtLftCtx) (fs κs : List Lifetime) : Prop :=
  fs.length = κs.length ∧ fs.Nodup ∧ (∀ f ∈ fs, f ∉ Γ.lifetimes) ∧ ∀ κ ∈ κs, κ ∈ Γ.ctx.live

/-- The conditions on the aliases `fs` of `κs` of a pinned relation from `a` to `b` over
    `Γ` (as in `Pin`). -/
def Pin.Aliases (Γ : BC.ExtLftCtx) (fs κs : List Lifetime) (a b : BC.Value) : Prop :=
  fs.length = κs.length ∧ fs.Nodup ∧
    (∀ f ∈ fs, f ∉ Γ.lifetimes ∪ a.allLifetimes ∪ b.allLifetimes) ∧ ∀ κ ∈ κs, κ ∈ Γ.ctx.live

/-- The chains of steps in modes satisfying `M`, in the context of some aliases chosen once
    for the whole chain (as in `Pin`). -/
def Pin.AliasRel (D : BC.DeclCtx) (Δ : TyVarCtx) (Γ : BC.ExtLftCtx) (Α : BC.LftSet)
    (M : BC.ExtSubtypeMode → Prop) (a b : BC.Value) : Prop :=
  ∃ fs κs, Pin.Aliases Γ fs κs a b ∧
    Relation.ReflTransGen (Pin.StepM D Δ Γ (Pin.aliasCtx Γ fs κs) Α M) a b

/-- `Pin` with its alias context and steps named. -/
theorem Pin.iff {Δ : TyVarCtx} {Γ : BC.ExtLftCtx} {Α : BC.LftSet} {m : BC.ExtSubtypeMode}
    {a b : BC.Value} :
    Pin D Δ Γ Α m a b ↔ ∃ fs κs, Pin.Aliases Γ fs κs a b ∧
      Relation.ReflTransGen (Pin.Step D Δ Γ (Pin.aliasCtx Γ fs κs) Α m) a b :=
  ⟨fun ⟨fs, κs, h₁, h₀, h₂, h₃, h₄⟩ => ⟨fs, κs, ⟨h₁, h₀, h₂, h₃⟩, h₄⟩,
    fun ⟨fs, κs, ⟨h₁, h₀, h₂, h₃⟩, h₄⟩ => ⟨fs, κs, h₁, h₀, h₂, h₃, h₄⟩⟩

/-- Introduction of a pinned relation from aliases and a chain of steps. -/
theorem Pin.intro {Δ : TyVarCtx} {Γ : BC.ExtLftCtx} {Α : BC.LftSet} {m : BC.ExtSubtypeMode}
    {a b : BC.Value} {fs κs : List Lifetime} (hA : Pin.Aliases Γ fs κs a b)
    (h : Relation.ReflTransGen (Pin.Step D Δ Γ (Pin.aliasCtx Γ fs κs) Α m) a b) :
    Pin D Δ Γ Α m a b :=
  Pin.iff.2 ⟨fs, κs, hA, h⟩

theorem Pin.Aliases.toCtx {Γ : BC.ExtLftCtx} {fs κs : List Lifetime} {a b : BC.Value}
    (h : Pin.Aliases Γ fs κs a b) : Pin.AliasesCtx Γ fs κs :=
  ⟨h.1, h.2.1, fun f hf hm => h.2.2.1 f hf (Finset.mem_union_left _ (Finset.mem_union_left _ hm)),
    h.2.2.2⟩

theorem Pin.Aliases.nil (Γ : BC.ExtLftCtx) (a b : BC.Value) : Pin.Aliases Γ [] [] a b :=
  ⟨rfl, List.nodup_nil, fun _ h => absurd h List.not_mem_nil,
    fun _ h => absurd h List.not_mem_nil⟩

theorem Pin.aliasCtx_ctx (Γ : BC.ExtLftCtx) (fs κs : List Lifetime) :
    (Pin.aliasCtx Γ fs κs).ctx = Pin.aliasLft Γ.ctx fs κs := rfl

theorem Pin.aliasCtx_consumed (Γ : BC.ExtLftCtx) (fs κs : List Lifetime) :
    (Pin.aliasCtx Γ fs κs).consumed = Γ.consumed := rfl

/-- The step context of a pinned relation over `ext(Γ₀)`. -/
theorem Pin.ext_ctx (Γ₀ : BC.LftCtx) (fs κs : List Lifetime) (X : Finset Lifetime) :
    (Pin.aliasCtx (.ext Γ₀) fs κs).withExists ((BC.ExtLftCtx.ext Γ₀).exists ∪ X) =
      ⟨Pin.aliasLft Γ₀ fs κs, X, ∅⟩ := by
  simp [BC.ExtLftCtx.ext, BC.ExtLftCtx.withExists, Pin.aliasCtx_ctx, Pin.aliasCtx_consumed]

/-- Extending a context with nothing leaves it unchanged. -/
theorem Pin.extend_nil_nil (Γ₀ : BC.LftCtx) : Γ₀.extend [] [] = Γ₀ := by
  ext x
  · simp [BC.LftCtx.extend, BC.LftCtx.killSet]
  · simp [BC.LftCtx.extend, BC.LftCtx.killSet]
  · simp [BC.LftCtx.extend, BC.LftCtx.killSet]

theorem Pin.aliasLft_nil (Γ₀ : BC.LftCtx) : Pin.aliasLft Γ₀ [] [] = Γ₀ := by
  simp only [Pin.aliasLft, Pin.aliasCs, List.zip_nil_left, List.flatMap_nil, Pin.extend_nil_nil]

/-- The step context of a pinned relation with no alias. -/
theorem Pin.aliasCtx_nil (Γ : BC.ExtLftCtx) (X : Finset Lifetime) :
    (Pin.aliasCtx Γ [] []).withExists X = Γ.withExists X := by
  have h := Pin.aliasLft_nil Γ.ctx
  rw [← Pin.aliasCtx_ctx] at h
  simp only [BC.ExtLftCtx.withExists, h, Pin.aliasCtx_consumed]

/-- A step over `Γ` is a pinned step with no alias. -/
theorem Pin.Step.of_nil {Δ : TyVarCtx} {Γ : BC.ExtLftCtx} {Α : BC.LftSet}
    {m m' : BC.ExtSubtypeMode} {a b : BC.Value} {X : Finset Lifetime}
    (hm : Pin.StepMode Γ m m')
    (h : BC.ExtSubtype D Δ.toBC (Γ.withExists (Γ.exists ∪ X)) Α m' a b) :
    Pin.Step D Δ Γ (Pin.aliasCtx Γ [] []) Α m a b :=
  ⟨X, m', hm, by rw [Pin.aliasCtx_nil]; exact h⟩

/-- An alias chain whose steps change mode, each step keeping its context. -/
theorem Pin.AliasRel.mapMode {Δ : TyVarCtx} {Γ : BC.ExtLftCtx} {Α : BC.LftSet}
    {M M' : BC.ExtSubtypeMode → Prop} {a b : BC.Value} (h : Pin.AliasRel D Δ Γ Α M a b)
    (hM : ∀ (Γ' : BC.ExtLftCtx) m' a b, M m' → BC.ExtSubtype D Δ.toBC Γ' Α m' a b →
      ∃ m'', M' m'' ∧ BC.ExtSubtype D Δ.toBC Γ' Α m'' a b) :
    Pin.AliasRel D Δ Γ Α M' a b := by
  obtain ⟨fs, κs, hA, hc⟩ := h
  refine ⟨fs, κs, hA, ?_⟩
  clear hA
  induction hc with
  | refl => exact .refl
  | tail _ hs ih =>
    obtain ⟨X, m', hm, hX⟩ := hs
    obtain ⟨m'', hm'', hX'⟩ := hM _ m' _ _ hm hX
    exact ih.tail ⟨X, m'', hm'', hX'⟩

/-- An alias chain of one step with no alias. -/
theorem Pin.AliasRel.single {Δ : TyVarCtx} {Γ : BC.ExtLftCtx} {Α : BC.LftSet}
    {M : BC.ExtSubtypeMode → Prop} {m : BC.ExtSubtypeMode} {a b : BC.Value}
    {X : Finset Lifetime} (hm : M m)
    (h : BC.ExtSubtype D Δ.toBC (Γ.withExists (Γ.exists ∪ X)) Α m a b) :
    Pin.AliasRel D Δ Γ Α M a b :=
  ⟨[], [], Pin.Aliases.nil Γ a b,
    Relation.ReflTransGen.single ⟨X, m, hm, by rw [Pin.aliasCtx_nil]; exact h⟩⟩

/-- The empty alias chain. -/
theorem Pin.AliasRel.refl {Δ : TyVarCtx} {Γ : BC.ExtLftCtx} {Α : BC.LftSet}
    {M : BC.ExtSubtypeMode → Prop} (a : BC.Value) : Pin.AliasRel D Δ Γ Α M a a :=
  ⟨[], [], Pin.Aliases.nil Γ a a, .refl⟩

/-- The empty pinned relation. -/
theorem Pin.refl {Δ : TyVarCtx} {Γ : BC.ExtLftCtx} {Α : BC.LftSet}
    {m : BC.ExtSubtypeMode} (a : BC.Value) : Pin D Δ Γ Α m a a :=
  Pin.intro (Pin.Aliases.nil Γ a a) Relation.ReflTransGen.refl

/-- A pinned relation of one step binding `X`, in a step mode `m'`. -/
theorem Pin.of_stepMode {Δ : TyVarCtx} {Γ : BC.ExtLftCtx} {Α : BC.LftSet}
    {m m' : BC.ExtSubtypeMode} {a b : BC.Value} {X : Finset Lifetime}
    (hm : Pin.StepMode Γ m m')
    (h : BC.ExtSubtype D Δ.toBC (Γ.withExists (Γ.exists ∪ X)) Α m' a b) :
    Pin D Δ Γ Α m a b :=
  Pin.intro (Pin.Aliases.nil Γ a b) (Relation.ReflTransGen.single (Pin.Step.of_nil hm h))

/-- A pinned relation of one step binding `X`. -/
theorem Pin.of_step {Δ : TyVarCtx} {Γ : BC.ExtLftCtx} {Α : BC.LftSet}
    {m : BC.ExtSubtypeMode} {a b : BC.Value} {X : Finset Lifetime}
    (h : BC.ExtSubtype D Δ.toBC (Γ.withExists (Γ.exists ∪ X)) Α m a b) :
    Pin D Δ Γ Α m a b :=
  .of_stepMode .self h

/-- A pinned relation of one step binding nothing. -/
theorem Pin.of_ext {Δ : TyVarCtx} {Γ : BC.ExtLftCtx} {Α : BC.LftSet}
    {m : BC.ExtSubtypeMode} {a b : BC.Value}
    (h : BC.ExtSubtype D Δ.toBC Γ Α m a b) : Pin D Δ Γ Α m a b :=
  .of_step (X := ∅) ((Chain.empty_ctx Γ).symm ▸ h)

/-- **A chain is a pinned relation** (forgetting its budget). -/
theorem Chain.toPin {Δ : TyVarCtx} {Γ : BC.ExtLftCtx} {Y : LftMultiset}
    {Α : BC.LftSet} {m : BC.ExtSubtypeMode} {a b : BC.Value}
    (h : Chain D Δ Γ Y Α m a b) : Pin D Δ Γ Α m a b := by
  obtain ⟨n, τs, Xs, h0, hn, -, hsteps⟩ := h
  have hall : ∀ i : Fin (n + 1),
      Relation.ReflTransGen (Pin.Step D Δ Γ (Pin.aliasCtx Γ [] []) Α m) a (τs i) := by
    intro i
    induction i using Fin.induction with
    | zero => rw [h0]
    | succ i ih => exact Relation.ReflTransGen.tail ih (Pin.Step.of_nil .self (hsteps i))
  rw [← hn]
  exact Pin.intro (Pin.Aliases.nil Γ a _) (hall _)

/-- **Induction along a pinned relation**: a property that every step (in the context of
    some aliases) preserves. -/
theorem Pin.induction {Δ : TyVarCtx} {Γ : BC.ExtLftCtx} {Α : BC.LftSet}
    {m : BC.ExtSubtypeMode} {a b : BC.Value} (P : BC.Value → Prop)
    (h : Pin D Δ Γ Α m a b) (h0 : P a)
    (hs : ∀ fs κs X m' a b, Pin.AliasesCtx Γ fs κs → Pin.StepMode Γ m m' →
      BC.ExtSubtype D Δ.toBC ((Pin.aliasCtx Γ fs κs).withExists (Γ.exists ∪ X)) Α m' a b →
      P a → P b) :
    P b := by
  obtain ⟨fs, κs, hA, hc⟩ := Pin.iff.1 h
  have hΓ := hA.toCtx
  clear hA h
  induction hc with
  | refl => exact h0
  | tail _ hstep ih =>
    obtain ⟨X, m', hm, hX⟩ := hstep
    exact hs fs κs X m' _ _ hΓ hm hX ih

/-- **Backward induction along a pinned relation**: a property that every step (in the
    context of some aliases) reflects. -/
theorem Pin.induction_back {Δ : TyVarCtx} {Γ : BC.ExtLftCtx} {Α : BC.LftSet}
    {m : BC.ExtSubtypeMode} {a b : BC.Value} (P : BC.Value → Prop)
    (h : Pin D Δ Γ Α m a b) (hb : P b)
    (hs : ∀ fs κs X m' a b, Pin.AliasesCtx Γ fs κs → Pin.StepMode Γ m m' →
      BC.ExtSubtype D Δ.toBC ((Pin.aliasCtx Γ fs κs).withExists (Γ.exists ∪ X)) Α m' a b →
      P b → P a) :
    P a := by
  obtain ⟨fs, κs, hA, hc⟩ := Pin.iff.1 h
  have hΓ := hA.toCtx
  clear hA h
  induction hc using Relation.ReflTransGen.head_induction_on with
  | refl => exact hb
  | head hstep _ ih =>
    obtain ⟨X, m', hm, hX⟩ := hstep
    exact hs fs κs X m' _ _ hΓ hm hX ih

/-- **Transport of a pinned relation** along an invariant `I` of its types: the steps are
    mapped by a transformation `F` of the types, keeping the aliases and the bound sets. -/
theorem Pin.mapInv {D' : BC.DeclCtx} {Δ Δ' : TyVarCtx} {Γ Γ' : BC.ExtLftCtx}
    {Α Α' : BC.LftSet} {m m' : BC.ExtSubtypeMode} {a b : BC.Value}
    (I : BC.Value → Prop) (F : BC.Value → BC.Value)
    (h : Pin D Δ Γ Α m a b) (hI : I a)
    (hA : ∀ fs κs, Pin.Aliases Γ fs κs a b → Pin.Aliases Γ' fs κs (F a) (F b))
    (hstep : ∀ fs κs X m₁ a b, Pin.AliasesCtx Γ fs κs → Pin.AliasesCtx Γ' fs κs → I a →
      Pin.StepMode Γ m m₁ →
      BC.ExtSubtype D Δ.toBC ((Pin.aliasCtx Γ fs κs).withExists (Γ.exists ∪ X)) Α m₁ a b →
      I b ∧ ∃ m₂, Pin.StepMode Γ' m' m₂ ∧
        BC.ExtSubtype D' Δ'.toBC ((Pin.aliasCtx Γ' fs κs).withExists (Γ'.exists ∪ X)) Α' m₂
          (F a) (F b)) :
    Pin D' Δ' Γ' Α' m' (F a) (F b) := by
  obtain ⟨fs, κs, hAl, hc⟩ := Pin.iff.1 h
  have hA' := hA fs κs hAl
  have hΓ := hAl.toCtx
  have hΓ' := hA'.toCtx
  refine Pin.intro hA' ?_
  clear hA hAl hA' h
  have hP : I b ∧ Relation.ReflTransGen (Pin.Step D' Δ' Γ' (Pin.aliasCtx Γ' fs κs) Α' m')
      (F a) (F b) := by
    induction hc with
    | refl => exact ⟨hI, .refl⟩
    | tail _ hs ih =>
      obtain ⟨X, m₁, hm, hX⟩ := hs
      obtain ⟨hIc, m₂, hm₂, hc⟩ := hstep fs κs X m₁ _ _ hΓ hΓ' ih.1 hm hX
      exact ⟨hIc, ih.2.tail ⟨X, m₂, hm₂, hc⟩⟩
  exact hP.2

/-- **Transport of a pinned relation**: the steps are mapped by a transformation `F`. -/
theorem Pin.mapGen {D' : BC.DeclCtx} {Δ Δ' : TyVarCtx} {Γ Γ' : BC.ExtLftCtx}
    {Α Α' : BC.LftSet} {m m' : BC.ExtSubtypeMode} {a b : BC.Value}
    (F : BC.Value → BC.Value) (h : Pin D Δ Γ Α m a b)
    (hA : ∀ fs κs, Pin.Aliases Γ fs κs a b → Pin.Aliases Γ' fs κs (F a) (F b))
    (hstep : ∀ fs κs X m₁ a b, Pin.AliasesCtx Γ fs κs → Pin.AliasesCtx Γ' fs κs →
      Pin.StepMode Γ m m₁ →
      BC.ExtSubtype D Δ.toBC ((Pin.aliasCtx Γ fs κs).withExists (Γ.exists ∪ X)) Α m₁ a b →
      ∃ m₂, Pin.StepMode Γ' m' m₂ ∧
        BC.ExtSubtype D' Δ'.toBC ((Pin.aliasCtx Γ' fs κs).withExists (Γ'.exists ∪ X)) Α' m₂
          (F a) (F b)) :
    Pin D' Δ' Γ' Α' m' (F a) (F b) :=
  h.mapInv (fun _ => True) F trivial hA
    (fun fs κs X m₁ a b hΓ hΓ' _ hm hab => ⟨trivial, hstep fs κs X m₁ a b hΓ hΓ' hm hab⟩)

/-- Transport of a pinned relation step by step in the same modes, to a context with at
    least the orderings of `Γ`. -/
theorem Pin.mapSame {D' : BC.DeclCtx} {Δ Δ' : TyVarCtx} {Γ Γ' : BC.ExtLftCtx}
    {Α Α' : BC.LftSet} {m : BC.ExtSubtypeMode} {a b : BC.Value}
    (F : BC.Value → BC.Value) (h : Pin D Δ Γ Α m a b)
    (hle : ∀ x y, BC.LftLe Γ.ctx x y → BC.LftLe Γ'.ctx x y)
    (hA : ∀ fs κs, Pin.Aliases Γ fs κs a b → Pin.Aliases Γ' fs κs (F a) (F b))
    (hstep : ∀ fs κs X m₁ a b, Pin.AliasesCtx Γ fs κs → Pin.AliasesCtx Γ' fs κs →
      Pin.StepMode Γ m m₁ →
      BC.ExtSubtype D Δ.toBC ((Pin.aliasCtx Γ fs κs).withExists (Γ.exists ∪ X)) Α m₁ a b →
      BC.ExtSubtype D' Δ'.toBC ((Pin.aliasCtx Γ' fs κs).withExists (Γ'.exists ∪ X)) Α' m₁
        (F a) (F b)) :
    Pin D' Δ' Γ' Α' m (F a) (F b) :=
  h.mapGen F hA (fun fs κs X m₁ a b hΓ hΓ' hm hab =>
    ⟨m₁, hm.mono hle, hstep fs κs X m₁ a b hΓ hΓ' hm hab⟩)

/-- Transport of a pinned relation step by step, keeping the types and the bound sets. -/
theorem Pin.map {D' : BC.DeclCtx} {Δ Δ' : TyVarCtx} {Γ Γ' : BC.ExtLftCtx}
    {Α Α' : BC.LftSet} {m : BC.ExtSubtypeMode} {a b : BC.Value}
    (h : Pin D Δ Γ Α m a b)
    (hle : ∀ x y, BC.LftLe Γ.ctx x y → BC.LftLe Γ'.ctx x y)
    (hA : ∀ fs κs, Pin.Aliases Γ fs κs a b → Pin.Aliases Γ' fs κs a b)
    (hstep : ∀ fs κs X m₁ a b, Pin.AliasesCtx Γ fs κs → Pin.AliasesCtx Γ' fs κs →
      Pin.StepMode Γ m m₁ →
      BC.ExtSubtype D Δ.toBC ((Pin.aliasCtx Γ fs κs).withExists (Γ.exists ∪ X)) Α m₁ a b →
      BC.ExtSubtype D' Δ'.toBC ((Pin.aliasCtx Γ' fs κs).withExists (Γ'.exists ∪ X)) Α' m₁
        a b) :
    Pin D' Δ' Γ' Α' m a b :=
  h.mapSame id hle hA hstep

/-- The live lifetimes of mutually weakening contexts coincide. -/
theorem Pin.live_eq_of_le {Γ₀ Γ₀' : BC.LftCtx} (hle : BC.Ctx.Le Γ₀ Γ₀')
    (hge : BC.Ctx.Le Γ₀' Γ₀) : Γ₀.live = Γ₀'.live := by
  ext x
  exact ⟨fun hx => hge.live_of hx, fun hx => hle.live_of hx⟩

/-- A lifetime of a context is live in it. -/
theorem Pin.lifetimes_live (Γ₀ : BC.LftCtx) {x : Lifetime} (hx : x ∈ Γ₀.lifetimes) :
    x ∈ Γ₀.live := by
  simp only [BC.LftCtx.lifetimes, BC.LftConstraint.lifetimes, Finset.mem_union,
    Finset.mem_image] at hx
  rcases hx with (hx | hx) | (⟨c, hc, rfl⟩ | ⟨c, hc, rfl⟩)
  · exact hx
  · exact Γ₀.frozenLive hx
  · exact (Γ₀.liveValid c hc).1
  · exact (Γ₀.liveValid c hc).2

/-- The aliases of a context remain aliases in an equivalent one. -/
theorem Pin.Aliases.equiv {Γ Γ' : BC.ExtLftCtx} (hE : Γ.Equiv Γ') {fs κs : List Lifetime}
    {a b : BC.Value} (h : Pin.Aliases Γ fs κs a b) : Pin.Aliases Γ' fs κs a b := by
  have hlive := Pin.live_eq_of_le hE.1 hE.2.1
  refine ⟨h.1, h.2.1, fun f hf hm => h.2.2.1 f hf ?_, fun κ hκ => hlive ▸ h.2.2.2 κ hκ⟩
  simp only [BC.ExtLftCtx.lifetimes, Finset.mem_union] at hm ⊢
  rcases hm with ((hm | hm) | hm) | hm
  · exact Or.inl (Or.inl (Or.inl (Finset.mem_union_left _ (Finset.mem_union_left _
      (hlive ▸ Pin.lifetimes_live _ hm)))))
  · exact Or.inl (Or.inl (Or.inr (hE.2.2.2 hm)))
  · exact Or.inl (Or.inr hm)
  · exact Or.inr hm

/-- Transport of a pinned relation to an equivalent context. -/
theorem Pin.equiv {Δ : TyVarCtx} {Γ Γ' : BC.ExtLftCtx} {Α : BC.LftSet}
    {m : BC.ExtSubtypeMode} {a b : BC.Value}
    (h : Pin D Δ Γ Α m a b) (hE : Γ.Equiv Γ') : Pin D Δ Γ' Α m a b :=
  h.map (fun _ _ hab => hE.lftLe hab) (fun _ _ hA => hA.equiv hE)
    (fun fs κs X _ _ _ hΓ _ _ hab => by
      refine BC.ExtSubtype.equiv_all.1 hab _ ?_
      rw [hE.2.2.1]
      refine BC.ExtLftCtx.Equiv.withExists ?_ _
      refine BC.ExtLftCtx.Equiv.extendC (BC.ExtLftCtx.Equiv.extend hE ?_ []) _
      intro f hf hl
      exact hΓ.2.2.1 f hf (by
        simp only [BC.ExtLftCtx.lifetimes, BC.LftCtx.lifetimes, Finset.mem_union]
        exact Or.inl (Or.inl (Or.inl hl))))

/-- Transport of a pinned relation over `ext(Γ₀)` to a mutually weakening context. -/
theorem Pin.ext_equiv {Δ : TyVarCtx} {Γ₀ Γ₀' : BC.LftCtx}
    {Α : BC.LftSet} {m : BC.ExtSubtypeMode} {a b : BC.Value}
    (hle : BC.Ctx.Le Γ₀ Γ₀') (hge : BC.Ctx.Le Γ₀' Γ₀)
    (h : Pin D Δ (.ext Γ₀) Α m a b) : Pin D Δ (.ext Γ₀') Α m a b :=
  h.equiv ⟨hle, hge, rfl, subset_rfl⟩

/-- `Pin.induction` over `ext(Γ₀)`, with the step contexts `⟨Γ₀', X, ∅⟩` of the aliases. -/
theorem Pin.induction_ext {Δ : TyVarCtx} {Γ₀ : BC.LftCtx}
    {Α : BC.LftSet} {m : BC.ExtSubtypeMode} {a b : BC.Value} (P : BC.Value → Prop)
    (h : Pin D Δ (.ext Γ₀) Α m a b) (h0 : P a)
    (hs : ∀ fs κs X m' a b, Pin.AliasesCtx (.ext Γ₀) fs κs → Pin.StepMode (.ext Γ₀) m m' →
      BC.ExtSubtype D Δ.toBC ⟨Pin.aliasLft Γ₀ fs κs, X, ∅⟩ Α m' a b → P a → P b) :
    P b :=
  h.induction P h0 (fun fs κs X m' a b hΓ hm hab =>
    hs fs κs X m' a b hΓ hm (Pin.ext_ctx Γ₀ fs κs X ▸ hab))

/-- `Pin.induction_back` over `ext(Γ₀)`, with the step contexts `⟨Γ₀', X, ∅⟩` of the
    aliases. -/
theorem Pin.induction_back_ext {Δ : TyVarCtx} {Γ₀ : BC.LftCtx}
    {Α : BC.LftSet} {m : BC.ExtSubtypeMode} {a b : BC.Value} (P : BC.Value → Prop)
    (h : Pin D Δ (.ext Γ₀) Α m a b) (hb : P b)
    (hs : ∀ fs κs X m' a b, Pin.AliasesCtx (.ext Γ₀) fs κs → Pin.StepMode (.ext Γ₀) m m' →
      BC.ExtSubtype D Δ.toBC ⟨Pin.aliasLft Γ₀ fs κs, X, ∅⟩ Α m' a b → P b → P a) :
    P a :=
  h.induction_back P hb (fun fs κs X m' a b hΓ hm hab =>
    hs fs κs X m' a b hΓ hm (Pin.ext_ctx Γ₀ fs κs X ▸ hab))

/-- `Pin.of_step` over `ext(Γ₀)`. -/
theorem Pin.of_step_ext {Δ : TyVarCtx} {Γ₀ : BC.LftCtx}
    {Α : BC.LftSet} {m : BC.ExtSubtypeMode} {a b : BC.Value} {X : Finset Lifetime}
    (h : BC.ExtSubtype D Δ.toBC ⟨Γ₀, X, ∅⟩ Α m a b) :
    Pin D Δ (.ext Γ₀) Α m a b :=
  .of_step ((Chain.ext_ctx Γ₀ X).symm ▸ h)

/-- `Pin.of_stepMode` over `ext(Γ₀)`. -/
theorem Pin.of_stepMode_ext {Δ : TyVarCtx} {Γ₀ : BC.LftCtx}
    {Α : BC.LftSet} {m m' : BC.ExtSubtypeMode} {a b : BC.Value} {X : Finset Lifetime}
    (hm : Pin.StepMode (.ext Γ₀) m m')
    (h : BC.ExtSubtype D Δ.toBC ⟨Γ₀, X, ∅⟩ Α m' a b) :
    Pin D Δ (.ext Γ₀) Α m a b :=
  .of_stepMode hm ((Chain.ext_ctx Γ₀ X).symm ▸ h)

/-- `Pin.mapGen` between pinned relations over `ext(·)`, with the step contexts
    `⟨Γ₀', X, ∅⟩` of the aliases. -/
theorem Pin.mapGen_ext {D' : BC.DeclCtx} {Δ Δ' : TyVarCtx} {Γ₀ Γ₀' : BC.LftCtx}
    {Α Α' : BC.LftSet} {m m' : BC.ExtSubtypeMode} {a b : BC.Value}
    (F : BC.Value → BC.Value)
    (h : Pin D Δ (.ext Γ₀) Α m a b)
    (hA : ∀ fs κs, Pin.Aliases (.ext Γ₀) fs κs a b → Pin.Aliases (.ext Γ₀') fs κs (F a) (F b))
    (hstep : ∀ fs κs X m₁ a b, Pin.AliasesCtx (.ext Γ₀) fs κs →
      Pin.AliasesCtx (.ext Γ₀') fs κs → Pin.StepMode (.ext Γ₀) m m₁ →
      BC.ExtSubtype D Δ.toBC ⟨Pin.aliasLft Γ₀ fs κs, X, ∅⟩ Α m₁ a b →
      ∃ m₂, Pin.StepMode (.ext Γ₀') m' m₂ ∧
        BC.ExtSubtype D' Δ'.toBC ⟨Pin.aliasLft Γ₀' fs κs, X, ∅⟩ Α' m₂ (F a) (F b)) :
    Pin D' Δ' (.ext Γ₀') Α' m' (F a) (F b) :=
  h.mapGen F hA (fun fs κs X m₁ a b hΓ hΓ' hm hab => by
    obtain ⟨m₂, hm₂, h₂⟩ := hstep fs κs X m₁ a b hΓ hΓ' hm (Pin.ext_ctx Γ₀ fs κs X ▸ hab)
    exact ⟨m₂, hm₂, (Pin.ext_ctx Γ₀' fs κs X).symm ▸ h₂⟩)

/-- `Pin.mapSame` between pinned relations over `ext(·)`, with the step contexts
    `⟨Γ₀', X, ∅⟩` of the aliases. -/
theorem Pin.mapSame_ext {D' : BC.DeclCtx} {Δ Δ' : TyVarCtx} {Γ₀ Γ₀' : BC.LftCtx}
    {Α Α' : BC.LftSet} {m : BC.ExtSubtypeMode} {a b : BC.Value}
    (F : BC.Value → BC.Value)
    (h : Pin D Δ (.ext Γ₀) Α m a b)
    (hle : ∀ x y, BC.LftLe Γ₀ x y → BC.LftLe Γ₀' x y)
    (hA : ∀ fs κs, Pin.Aliases (.ext Γ₀) fs κs a b → Pin.Aliases (.ext Γ₀') fs κs (F a) (F b))
    (hstep : ∀ fs κs X m₁ a b, Pin.AliasesCtx (.ext Γ₀) fs κs →
      Pin.AliasesCtx (.ext Γ₀') fs κs → Pin.StepMode (.ext Γ₀) m m₁ →
      BC.ExtSubtype D Δ.toBC ⟨Pin.aliasLft Γ₀ fs κs, X, ∅⟩ Α m₁ a b →
      BC.ExtSubtype D' Δ'.toBC ⟨Pin.aliasLft Γ₀' fs κs, X, ∅⟩ Α' m₁ (F a) (F b)) :
    Pin D' Δ' (.ext Γ₀') Α' m (F a) (F b) :=
  h.mapGen_ext F hA (fun fs κs X m₁ a b hΓ hΓ' hm hab =>
    ⟨m₁, hm.mono hle, hstep fs κs X m₁ a b hΓ hΓ' hm hab⟩)

/-- `Pin.map` between pinned relations over `ext(·)`, with the step contexts
    `⟨Γ₀', X, ∅⟩` of the aliases. -/
theorem Pin.map_ext {D' : BC.DeclCtx} {Δ Δ' : TyVarCtx} {Γ₀ Γ₀' : BC.LftCtx}
    {Α Α' : BC.LftSet} {m : BC.ExtSubtypeMode} {a b : BC.Value}
    (h : Pin D Δ (.ext Γ₀) Α m a b)
    (hle : ∀ x y, BC.LftLe Γ₀ x y → BC.LftLe Γ₀' x y)
    (hA : ∀ fs κs, Pin.Aliases (.ext Γ₀) fs κs a b → Pin.Aliases (.ext Γ₀') fs κs a b)
    (hstep : ∀ fs κs X m₁ a b, Pin.AliasesCtx (.ext Γ₀) fs κs →
      Pin.AliasesCtx (.ext Γ₀') fs κs → Pin.StepMode (.ext Γ₀) m m₁ →
      BC.ExtSubtype D Δ.toBC ⟨Pin.aliasLft Γ₀ fs κs, X, ∅⟩ Α m₁ a b →
      BC.ExtSubtype D' Δ'.toBC ⟨Pin.aliasLft Γ₀' fs κs, X, ∅⟩ Α' m₁ a b) :
    Pin D' Δ' (.ext Γ₀') Α' m a b :=
  h.mapSame_ext id hle hA hstep

/-- A pinned relation in `shared-strict` is a pinned relation in every shared mode. -/
theorem Pin.strict_to_shared {Δ : TyVarCtx} {Γ : BC.ExtLftCtx} {Α : BC.LftSet}
    {m : BC.ExtSubtypeMode} {a b : BC.Value} (hm : m.IsShared)
    (h : Pin D Δ Γ Α .sharedStrict a b) : Pin D Δ Γ Α m a b :=
  h.mapGen id (fun _ _ hA => hA) fun _ _ _ _ _ _ _ _ hm₁ hab => ⟨m, .self, by
    obtain rfl := hm₁.eq_sharedStrict
    exact BC.ExtSubtype.strict_to_shared hm hab⟩

/-- A pinned relation in `shared-exists(ρ)` is one in `shared-exists(ρ')` for `ρ' ≤ ρ`: its
    steps are in modes `shared-exists(μ)` with `ρ ≤ μ`. -/
theorem Pin.lowerExists {Δ : TyVarCtx} {Γ : BC.ExtLftCtx} {Α : BC.LftSet}
    {ρ ρ' : Option Lifetime} {a b : BC.Value} (hle : BC.LftLe Γ.ctx ρ' ρ)
    (h : Pin D Δ Γ Α (.sharedExists ρ) a b) : Pin D Δ Γ Α (.sharedExists ρ') a b :=
  Pin.mapGen id h (fun _ _ hA => hA) fun _ _ _ m₁ _ _ _ _ hm hab => ⟨m₁, by
    rcases hm with rfl | ⟨ρ₁, μ, hm, rfl, hρμ⟩
    · exact Or.inr ⟨ρ', ρ, rfl, rfl, hle⟩
    · cases hm
      exact Or.inr ⟨ρ', μ, rfl, rfl, hle.trans hρμ⟩, hab⟩

/-- A pinned relation relates types of the same shape. -/
theorem Pin.toShape {Δ : TyVarCtx} {Γ : BC.ExtLftCtx} {Α : BC.LftSet}
    {m : BC.ExtSubtypeMode} {a b : BC.Value}
    (h : Pin D Δ Γ Α m a b) : a.shape = b.shape :=
  h.induction (fun c => a.shape = c.shape) rfl
    (fun _ _ _ _ _ _ _ _ hab hsa => hsa.trans hab.toShape)

/-- A pinned relation preserves structural well-formedness (closed world). -/
theorem Pin.wellFormedL_iff (hD : D.WellFormed) {Δ : TyVarCtx} {Γ : BC.ExtLftCtx}
    {Α : BC.LftSet} {m : BC.ExtSubtypeMode} {a b : BC.Value}
    (h : Pin D Δ Γ Α m a b) (hc : a.Closed := by lcv_close) :
    a.WellFormedL D Δ.toBC ↔ b.WellFormedL D Δ.toBC := by
  have hP := h.induction (fun c => c.Closed ∧ (a.WellFormedL D Δ.toBC ↔ c.WellFormedL D Δ.toBC))
    ⟨hc, Iff.rfl⟩ (fun _ _ _ _ _ _ _ _ hab ⟨hca, hia⟩ =>
      ⟨(hab.closed_iff hD).mp hca, hia.trans (hab.wellFormedL_iff hD hca)⟩)
  exact hP.2

/-- **A pinned relation relates compatible types** (closed world). -/
theorem Pin.toCompatRec (hD : D.WellFormed) {Δ : TyVarCtx} {Γ : BC.ExtLftCtx}
    {Α : BC.LftSet} {m : BC.ExtSubtypeMode} {a b : BC.Value}
    (h : Pin D Δ Γ Α m a b) (hw : a.WellFormedL D Δ.toBC)
    (hc : a.Closed := by lcv_close) : BC.Compat D a b := by
  have hP := h.induction (fun c => c.WellFormedL D Δ.toBC ∧ c.Closed ∧ a.shape = c.shape)
    ⟨hw, hc, rfl⟩ (fun _ _ _ _ _ _ _ _ hab ⟨hwa, hca, hsa⟩ =>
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
  h.induction (fun c => c.WellFormed D Δ.toBC) hw
    (fun _ _ _ _ _ _ _ _ hab hwa => hab.wf_fwd hD hwa)

/-- The source of a pinned relation to a well-formed type is well formed. -/
theorem Pin.wf_bwd {Δ : TyVarCtx} {Γ : BC.ExtLftCtx} {Α : BC.LftSet}
    {m : BC.ExtSubtypeMode} {a b : BC.Value}
    (h : Pin D Δ Γ Α m a b) (hD : D.WellFormed) (hw : b.WellFormed D Δ.toBC) :
    a.WellFormed D Δ.toBC :=
  h.induction_back (fun c => c.WellFormed D Δ.toBC) hw
    (fun _ _ _ _ _ _ _ _ hab hwb => hab.wf_bwd hD hwb)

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

/-! ### From a positional typing to a chain (`HasTypeY.toChain`) -/

theorem _root_.BorrowCheck.BC.ExtLftCtx.noForbidden_iff {Γ : BC.ExtLftCtx} {τ : BC.Value} :
    Γ.NoForbidden τ ↔ ∀ γ ∈ τ.lifetimes, γ ∉ Γ.forbidden := by
  unfold BC.ExtLftCtx.NoForbidden
  constructor
  · intro h γ hγ hf
    have hmem : γ ∈ τ.lifetimes ∩ Γ.forbidden := Finset.mem_inter.mpr ⟨hγ, hf⟩
    rw [h] at hmem
    exact Finset.notMem_empty _ hmem
  · intro h
    exact Finset.eq_empty_of_forall_notMem fun γ hγ =>
      h γ (Finset.mem_inter.mp hγ).1 (Finset.mem_inter.mp hγ).2

/-- A lifetime of an optional lifetime that is not forbidden is not forbidden. -/
theorem _root_.BorrowCheck.BC.ExtLftCtx.NotForbidden.not_mem {Γ : BC.ExtLftCtx}
    {α : Option Lifetime} (h : Γ.NotForbidden α) {γ : Lifetime}
    (hγ : γ ∈ BC.LftVar.freeLifetimes (do let a ← α; pure (BC.LftVar.free a))) :
    γ ∉ Γ.forbidden := by
  cases α with
  | none => exact absurd hγ (by simp)
  | some a =>
    have hγa : γ = a := by simpa using hγ
    subst hγa
    exact h γ rfl

theorem LftMultiset.card_filter_castSucc {n : Nat} (Xs : Fin (n + 1) → Finset Lifetime)
    (γ : Lifetime) :
    (Finset.univ.filter (fun i => γ ∈ Xs i)).card =
      (Finset.univ.filter (fun i : Fin n => γ ∈ Xs i.castSucc)).card +
        (if γ ∈ Xs (Fin.last n) then 1 else 0) := by
  rw [Finset.card_filter, Fin.sum_univ_castSucc, ← Finset.card_filter]

/-- **Appending a step binding `X`** to a chain, in a budget counting it once more. -/
theorem Chain.snoc_bind {Δ : TyVarCtx} {Γ : BC.ExtLftCtx} {Y Y' : LftMultiset}
    {Α : BC.LftSet} {m : BC.ExtSubtypeMode} {a b c : BC.Value} {X : Finset Lifetime}
    (h : Chain D Δ Γ Y Α m a b)
    (h' : BC.ExtSubtype D Δ.toBC (Γ.withExists (Γ.exists ∪ X)) Α m b c)
    (hY : ∀ γ, Y.count γ + (if γ ∈ X then 1 else 0) ≤ Y'.count γ) :
    Chain D Δ Γ Y' Α m a c := by
  obtain ⟨n, τs, Xs, h0, hn, hX, hsteps⟩ := h
  refine ⟨n + 1, Fin.snoc τs c, Fin.snoc Xs X, ?_, ?_, ?_, ?_⟩
  · rw [← h0]
    exact Fin.snoc_castSucc (α := fun _ => BC.Value) c τs 0
  · exact Fin.snoc_last (α := fun _ => BC.Value) c τs
  · intro γ
    rw [LftMultiset.card_filter_castSucc]
    simp only [Fin.snoc_castSucc, Fin.snoc_last]
    exact (Nat.add_le_add_right (hX γ) _).trans (hY γ)
  · intro i
    induction i using Fin.lastCases with
    | last =>
      simp only [Fin.snoc_last, Fin.succ_last, Fin.snoc_castSucc]
      rw [hn]
      exact h'
    | cast i =>
      have e : i.castSucc.succ = i.succ.castSucc := rfl
      have h1 := Fin.snoc_castSucc (α := fun _ => BC.Value) c τs i.succ
      have h2 := Fin.snoc_castSucc (α := fun _ => BC.Value) c τs i.castSucc
      have h3 := Fin.snoc_castSucc (α := fun _ => Finset Lifetime) X Xs i
      rw [e, h1, h2, h3]
      exact hsteps i

private theorem Chain.append_aux {Δ : TyVarCtx} {Γ : BC.ExtLftCtx} {Y₁ : LftMultiset}
    {Α : BC.LftSet} {m : BC.ExtSubtypeMode} {a b : BC.Value}
    (h₁ : Chain D Δ Γ Y₁ Α m a b) :
    ∀ (n : Nat) (τs : Fin (n + 1) → BC.Value) (Xs : Fin n → Finset Lifetime) (Y : LftMultiset),
      τs 0 = b →
      (∀ γ, Y₁.count γ + (Finset.univ.filter (fun i => γ ∈ Xs i)).card ≤ Y.count γ) →
      (∀ i, BC.ExtSubtype D Δ.toBC (Γ.withExists (Γ.exists ∪ Xs i)) Α m
        (τs i.castSucc) (τs i.succ)) →
      Chain D Δ Γ Y Α m a (τs (Fin.last n)) := by
  intro n
  induction n with
  | zero =>
    intro τs Xs Y h0 hY _
    have e : τs (Fin.last 0) = τs 0 := rfl
    rw [e, h0]
    exact h₁.mono_budget (fun γ => (Nat.le_add_right _ _).trans (hY γ))
  | succ n ih =>
    intro τs Xs Y h0 hY hsteps
    have hpre := ih (fun i => τs i.castSucc) (fun i => Xs i.castSucc)
      ⟨fun γ => Y₁.count γ + (Finset.univ.filter (fun i : Fin n => γ ∈ Xs i.castSucc)).card⟩
      h0 (fun _ => le_rfl) (fun i => hsteps i.castSucc)
    refine hpre.snoc_bind (hsteps (Fin.last n)) (fun γ => ?_)
    have h := hY γ
    rw [LftMultiset.card_filter_castSucc] at h
    show Y₁.count γ + _ + _ ≤ _
    omega

/-- **Concatenation of chains**, in a budget covering both. -/
theorem Chain.append {Δ : TyVarCtx} {Γ : BC.ExtLftCtx} {Y₁ Y₂ Y : LftMultiset}
    {Α : BC.LftSet} {m : BC.ExtSubtypeMode} {a b c : BC.Value}
    (h₁ : Chain D Δ Γ Y₁ Α m a b) (h₂ : Chain D Δ Γ Y₂ Α m b c)
    (hY : ∀ γ, Y₁.count γ + Y₂.count γ ≤ Y.count γ) :
    Chain D Δ Γ Y Α m a c := by
  obtain ⟨n, τs, Xs, h0, hn, hX, hsteps⟩ := h₂
  rw [← hn]
  exact Chain.append_aux h₁ n τs Xs Y h0
    (fun γ => (Nat.add_le_add_left (hX γ) _).trans (hY γ)) hsteps

/-- The list whose first `k` elements are those of `finals` and the others those of
    `images`. -/
def mixedList (images finals : List BC.Value) (hlen : finals.length = images.length) (k : Nat) :
    List BC.Value :=
  List.ofFn (n := images.length) fun j =>
    if j.val < k then finals[j.val]'(lt_of_lt_of_eq j.isLt hlen.symm) else images[j]

/-- **Running the chains of the components one after the other**: if, for each component
    `k`, the chain of `k` lifts to the whole value while every other component sits at its
    initial or its final type, then the whole value goes from its initial types to its final
    types, in the sum of the component budgets. -/
theorem Chain.lift_seq {Δ : TyVarCtx} {Γ : BC.ExtLftCtx} {Α : BC.LftSet}
    {m : BC.ExtSubtypeMode} (F : List BC.Value → BC.Value)
    (images finals : List BC.Value) (Ys : List (Multiset Lifetime))
    (hlenF : finals.length = images.length) (hlenY : Ys.length = images.length)
    (hcomp : ∀ k (hk : k < images.length) (ts : List BC.Value) (hts : ts.length = images.length),
      (∀ j (hj : j < images.length), j ≠ k →
        ts[j]'(hts ▸ hj) = images[j] ∨ ts[j]'(hts ▸ hj) = finals[j]'(hlenF ▸ hj)) →
      Chain D Δ Γ (Ys[k]'(hlenY ▸ hk) : LftMultiset) Α m (F (ts.set k images[k]))
        (F (ts.set k (finals[k]'(hlenF ▸ hk))))) :
    Chain D Δ Γ ((lftBudgetSum Ys : Multiset Lifetime) : LftMultiset) Α m
      (F images) (F finals) := by
  have hlenM : ∀ k, (mixedList images finals hlenF k).length = images.length := fun k => by
    simp [mixedList]
  have hgetM : ∀ k j (hj : j < images.length),
      (mixedList images finals hlenF k)[j]'((hlenM k).symm ▸ hj) =
        if j < k then finals[j]'(hlenF ▸ hj) else images[j] := by
    intro k j hj
    simp [mixedList]
  have key : ∀ k, k ≤ images.length →
      Chain D Δ Γ (((Ys.take k).sum : Multiset Lifetime) : LftMultiset) Α m
        (F images) (F (mixedList images finals hlenF k)) := by
    intro k
    induction k with
    | zero =>
      intro _
      have he : mixedList images finals hlenF 0 = images := by
        apply List.ext_getElem (hlenM 0)
        intro j h₁ h₂
        rw [hgetM 0 j h₂]
        simp
      rw [he]
      exact Chain.refl _
    | succ k ih =>
      intro hk
      have hk' : k < images.length := hk
      have hstep := hcomp k hk' (mixedList images finals hlenF k) (hlenM k) (fun j hj hjk => by
        rw [hgetM k j hj]
        by_cases hjk' : j < k
        · rw [if_pos hjk']
          exact Or.inr rfl
        · rw [if_neg hjk']
          exact Or.inl rfl)
      have hset₁ : (mixedList images finals hlenF k).set k images[k] =
          mixedList images finals hlenF k := by
        apply List.ext_getElem (by simp)
        intro j h₁ h₂
        rw [List.getElem_set]
        by_cases hjk : k = j
        · subst hjk
          rw [if_pos rfl, hgetM k k hk']
          simp
        · rw [if_neg hjk]
      have hset₂ : (mixedList images finals hlenF k).set k (finals[k]'(hlenF ▸ hk')) =
          mixedList images finals hlenF (k + 1) := by
        apply List.ext_getElem (by simp [hlenM])
        intro j h₁ h₂
        rw [List.getElem_set, hgetM (k + 1) j (by simpa [hlenM] using h₂)]
        by_cases hjk : k = j
        · subst hjk
          rw [if_pos rfl, if_pos (Nat.lt_succ_self k)]
        · rw [if_neg hjk, hgetM k j (by simpa [hlenM] using h₂)]
          by_cases hjk' : j < k
          · rw [if_pos hjk', if_pos (Nat.lt_succ_of_lt hjk')]
          · rw [if_neg hjk', if_neg (by omega)]
      rw [hset₁, hset₂] at hstep
      refine Chain.append (ih (Nat.le_of_lt hk)) hstep (fun γ => ?_)
      rw [List.sum_take_succ Ys k (hlenY ▸ hk')]
      simp [Multiset.count_add]
  have hfin := key images.length le_rfl
  have he : mixedList images finals hlenF images.length = finals := by
    apply List.ext_getElem ((hlenM _).trans hlenF.symm)
    intro j h₁ h₂
    rw [hgetM _ j (hlenF ▸ h₂), if_pos (hlenF ▸ h₂)]
  rw [he, List.take_of_length_le (by omega)] at hfin
  exact hfin

/-- The split of `⟨Γ.ctx, X, Γ.consumed⟩` among `n` components giving `X` to the component
    `k` only (its siblings see `X` as consumed). -/
def oneSplit (Γ : BC.ExtLftCtx) (X : Finset Lifetime) (n k : Nat) : List BC.ExtLftCtx :=
  List.ofFn (n := n) fun j =>
    if j.val = k then ⟨Γ.ctx, X, Γ.consumed⟩ else ⟨Γ.ctx, ∅, Γ.consumed ∪ X⟩

theorem oneSplit_getElem (Γ : BC.ExtLftCtx) (X : Finset Lifetime) (n k j : Nat)
    (hj : j < (oneSplit Γ X n k).length) :
    (oneSplit Γ X n k)[j] =
      if j = k then ⟨Γ.ctx, X, Γ.consumed⟩ else ⟨Γ.ctx, ∅, Γ.consumed ∪ X⟩ := by
  simp only [oneSplit, List.getElem_ofFn]

theorem oneSplit_getElem_fin (Γ : BC.ExtLftCtx) (X : Finset Lifetime) (n k : Nat)
    (j : Fin (oneSplit Γ X n k).length) :
    (oneSplit Γ X n k)[j] =
      if j.val = k then ⟨Γ.ctx, X, Γ.consumed⟩ else ⟨Γ.ctx, ∅, Γ.consumed ∪ X⟩ :=
  oneSplit_getElem Γ X n k j.val j.isLt

theorem oneSplit_split {Γ : BC.ExtLftCtx} (hΓ : Γ.exists = ∅) (X : Finset Lifetime)
    (n k : Nat) : (Γ.withExists (Γ.exists ∪ X)).Split (oneSplit Γ X n k) := by
  have hctx : (Γ.withExists (Γ.exists ∪ X)).ctx = Γ.ctx := rfl
  have hex : (Γ.withExists (Γ.exists ∪ X)).exists = X := by
    simp [BC.ExtLftCtx.withExists, hΓ]
  have hcs : (Γ.withExists (Γ.exists ∪ X)).consumed = Γ.consumed := rfl
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro j
    rw [oneSplit_getElem_fin, hctx]
    by_cases hj : j.val = k
    · rw [if_pos hj]
    · rw [if_neg hj]
  · intro γ hγ
    rw [hex]
    obtain ⟨j, -, hγj⟩ := Finset.mem_biUnion.mp hγ
    rw [oneSplit_getElem_fin] at hγj
    by_cases hj : j.val = k
    · rw [if_pos hj] at hγj
      exact hγj
    · rw [if_neg hj] at hγj
      exact absurd hγj (Finset.notMem_empty γ)
  · intro i j hij
    rw [oneSplit_getElem_fin, oneSplit_getElem_fin]
    by_cases hi : i.val = k
    · have hj : j.val ≠ k := fun hj => hij (Fin.ext (hi.trans hj.symm))
      rw [if_pos hi, if_neg hj]
      exact Finset.inter_empty X
    · rw [if_neg hi]
      exact Finset.empty_inter _
  · intro j
    rw [oneSplit_getElem_fin, hex, hcs]
    by_cases hj : j.val = k
    · rw [if_pos hj]
      simp
    · rw [if_neg hj]
      simp

theorem oneSplit_component {Δ : BC.TyVarCtx} {Γ : BC.ExtLftCtx} {Α : BC.LftSet}
    {m : BC.ExtSubtypeMode} {X : Finset Lifetime} {ts : List BC.Value} {k : Nat}
    {a b : BC.Value} (hk : k < ts.length)
    (hstep : BC.ExtSubtype D Δ ⟨Γ.ctx, X, Γ.consumed⟩ Α m a b)
    (hsib : ∀ j (hj : j < ts.length), j ≠ k → ∀ γ ∈ ts[j].lifetimes,
      γ ∉ Γ.consumed ∧ γ ∉ X) :
    ∀ i (hi : i < (ts.set k a).length),
      BC.ExtSubtype D Δ ((oneSplit Γ X ts.length k)[i]'(by simpa [oneSplit] using hi)) Α m
        (ts.set k a)[i] ((ts.set k b)[i]'(by simpa using hi)) := by
  intro i hi
  have hi' : i < ts.length := by simpa using hi
  rw [oneSplit_getElem]
  by_cases hik : i = k
  · subst hik
    rw [if_pos rfl]
    simpa using hstep
  · rw [if_neg hik]
    rw [List.getElem_set_ne (fun h => hik h.symm), List.getElem_set_ne (fun h => hik h.symm)]
    refine .refl rfl rfl ?_
    rw [BC.ExtLftCtx.noForbidden_iff]
    intro γ hγ hf
    obtain ⟨hc, hx⟩ := hsib i hi' hik γ hγ
    simp only [BC.ExtLftCtx.forbidden, Finset.empty_union, Finset.mem_union] at hf
    rcases hf with hf | hf
    · exact hc hf
    · exact hx hf

/-- One component of a tuple moves along an extended subtyping step binding `X` while its
    siblings stay put (ExtSubtype-Tuple with the split giving `X` to the moving component). -/
theorem ExtSubtype.tuple_one {Δ : BC.TyVarCtx} {Γ : BC.ExtLftCtx} {Α : BC.LftSet}
    {m : BC.ExtSubtypeMode} {X : Finset Lifetime} {ts : List BC.Value} {k : Nat}
    {a b : BC.Value} (hΓ : Γ.exists = ∅) (hk : k < ts.length)
    (hstep : BC.ExtSubtype D Δ ⟨Γ.ctx, X, Γ.consumed⟩ Α m a b)
    (hsib : ∀ j (hj : j < ts.length), j ≠ k → ∀ γ ∈ ts[j].lifetimes,
      γ ∉ Γ.consumed ∧ γ ∉ X) :
    BC.ExtSubtype D Δ (Γ.withExists (Γ.exists ∪ X)) Α m
      (.tuple (ts.set k a)) (.tuple (ts.set k b)) :=
  BC.ExtSubtype.tuple (Γs := oneSplit Γ X ts.length k) rfl rfl (by simp)
    (oneSplit_split hΓ X ts.length k) (by simp [oneSplit])
    (oneSplit_component hk hstep hsib)

/-- One field of a constructor application moves along an extended subtyping step binding
    `X` while the other fields stay put (ExtSubtype-Cons). -/
theorem ExtSubtype.cons_one {Δ : BC.TyVarCtx} {Γ : BC.ExtLftCtx} {Α : BC.LftSet}
    {m : BC.ExtSubtypeMode} {X : Finset Lifetime} {T : String} {n : Nat} {τs : List BC.Value}
    {ts : List BC.Value} {k : Nat}
    {a b : BC.Value} (hΓ : Γ.exists = ∅) (hk : k < ts.length)
    (hstep : BC.ExtSubtype D Δ ⟨Γ.ctx, X, Γ.consumed⟩ Α m a b)
    (hsib : ∀ j (hj : j < ts.length), j ≠ k → ∀ γ ∈ ts[j].lifetimes,
      γ ∉ Γ.consumed ∧ γ ∉ X) :
    BC.ExtSubtype D Δ (Γ.withExists (Γ.exists ∪ X)) Α m
      (.cons T n τs (ts.set k a)) (.cons T n τs (ts.set k b)) :=
  BC.ExtSubtype.cons rfl rfl rfl (fun _ _ => .refl rfl) (by simp)
    (oneSplit_split hΓ X ts.length k) (by simp [oneSplit])
    (oneSplit_component hk hstep hsib)

/-- The step context of a chain over a context with the ctx of `Γ` and no bindable
    lifetime. -/
theorem Chain.step_ctx {Γ Γk : BC.ExtLftCtx} (hctx : Γk.ctx = Γ.ctx) (hex : Γk.exists = ∅)
    (X : Finset Lifetime) : Γk.withExists (Γk.exists ∪ X) = ⟨Γ.ctx, X, Γk.consumed⟩ := by
  simp [BC.ExtLftCtx.withExists, hctx, hex]

/-- **Lifting the chain of one tuple component** (its siblings avoid the consumed lifetimes
    and the budget of the component). -/
theorem Chain.tuple_one {Δ : TyVarCtx} {Γ Γk : BC.ExtLftCtx} {Α : BC.LftSet}
    {m : BC.ExtSubtypeMode} {ts : List BC.Value} {k : Nat} {Yk : Multiset Lifetime}
    {a b : BC.Value} (hΓ : Γ.exists = ∅) (hk : k < ts.length)
    (hctx : Γk.ctx = Γ.ctx) (hex : Γk.exists = ∅) (hcons : Γ.consumed ⊆ Γk.consumed)
    (h : Chain D Δ Γk Yk Α m a b)
    (hsib : ∀ j (hj : j < ts.length), j ≠ k → ∀ γ ∈ ts[j].lifetimes,
      γ ∉ Γ.consumed ∧ γ ∉ Yk) :
    Chain D Δ Γ Yk Α m (.tuple (ts.set k a)) (.tuple (ts.set k b)) :=
  h.mapGen (fun τ => .tuple (ts.set k τ)) (fun _ => le_rfl) (fun X hX _ _ hab =>
    ExtSubtype.tuple_one hΓ hk
      (BC.ExtSubtype.drop_consumed hcons (Chain.step_ctx hctx hex X ▸ hab))
      (fun j hj hjk γ hγ => ⟨(hsib j hj hjk γ hγ).1, fun hγX =>
        (hsib j hj hjk γ hγ).2 (LftMultiset.Bounds.mem_ofMultiset hX hγX)⟩))

/-- **Lifting the chain of one field of a constructor application.** -/
theorem Chain.cons_one {Δ : TyVarCtx} {Γ Γk : BC.ExtLftCtx} {Α : BC.LftSet}
    {m : BC.ExtSubtypeMode} {T : String} {n : Nat} {τs : List BC.Value} {ts : List BC.Value}
    {k : Nat} {Yk : Multiset Lifetime}
    {a b : BC.Value} (hΓ : Γ.exists = ∅) (hk : k < ts.length)
    (hctx : Γk.ctx = Γ.ctx) (hex : Γk.exists = ∅) (hcons : Γ.consumed ⊆ Γk.consumed)
    (h : Chain D Δ Γk Yk Α m a b)
    (hsib : ∀ j (hj : j < ts.length), j ≠ k → ∀ γ ∈ ts[j].lifetimes,
      γ ∉ Γ.consumed ∧ γ ∉ Yk) :
    Chain D Δ Γ Yk Α m (.cons T n τs (ts.set k a)) (.cons T n τs (ts.set k b)) :=
  h.mapGen (fun τ => .cons T n τs (ts.set k τ)) (fun _ => le_rfl) (fun X hX _ _ hab =>
    ExtSubtype.cons_one hΓ hk
      (BC.ExtSubtype.drop_consumed hcons (Chain.step_ctx hctx hex X ▸ hab))
      (fun j hj hjk γ hγ => ⟨(hsib j hj hjk γ hγ).1, fun hγX =>
        (hsib j hj hjk γ hγ).2 (LftMultiset.Bounds.mem_ofMultiset hX hγX)⟩))

/-- A part of a list of multisets is below the sum of the others. -/
theorem lftBudgetSumExcept_ge {Ys : List (Multiset Lifetime)} {j k : Nat} (hjk : j ≠ k)
    (hk : k < Ys.length) : Ys[k] ≤ lftBudgetSumExcept Ys j := by
  have hmem : Ys[k] ∈ Ys.eraseIdx j := by
    rw [List.mem_eraseIdx_iff_getElem]
    exact ⟨k, hk, fun h => hjk h.symm, rfl⟩
  unfold lftBudgetSumExcept
  generalize Ys.eraseIdx j = l at hmem ⊢
  induction l with
  | nil => simp at hmem
  | cons a l ih =>
    rcases List.mem_cons.mp hmem with h | h
    · rw [h, List.sum_cons]
      exact Multiset.le_add_right _ _
    · rw [List.sum_cons]
      exact (ih h).trans (Multiset.le_add_left _ _)

/-- A part of a list of multisets is below their sum. -/
theorem lftBudgetSum_ge {Ys : List (Multiset Lifetime)} {i : Nat} (hi : i < Ys.length) :
    Ys[i] ≤ lftBudgetSum Ys := by
  unfold lftBudgetSum
  have hmem : Ys[i] ∈ Ys := List.getElem_mem hi
  generalize Ys[i] = m at hmem ⊢
  clear hi
  induction Ys with
  | nil => simp at hmem
  | cons a l ih =>
    rcases List.mem_cons.mp hmem with h | h
    · rw [h, List.sum_cons]
      exact Multiset.le_add_right _ _
    · rw [List.sum_cons]
      exact (ih h).trans (Multiset.le_add_left _ _)

/-- Pointwise smaller parts have a smaller sum. -/
theorem lftBudgetSum_le_of_le {Us Ys : List (Multiset Lifetime)} (hlen : Us.length = Ys.length)
    (h : ∀ i (hi : i < Us.length) (hi' : i < Ys.length), Us[i] ≤ Ys[i]) :
    lftBudgetSum Us ≤ lftBudgetSum Ys := by
  unfold lftBudgetSum
  induction Us generalizing Ys with
  | nil =>
    cases Ys with
    | nil => simp
    | cons y ys => simp at hlen
  | cons u us ih =>
    cases Ys with
    | nil => simp at hlen
    | cons y ys =>
      simp only [List.sum_cons]
      exact add_le_add (h 0 (by simp) (by simp))
        (ih (by simpa using hlen) (fun i hi hi' => h (i + 1) (by simpa using hi)
          (by simpa using hi')))

/-- The sum of the parts other than `i` is below the sum of all parts. -/
theorem lftBudgetSumExcept_le_sum (Ys : List (Multiset Lifetime)) (i : Nat) :
    lftBudgetSumExcept Ys i ≤ lftBudgetSum Ys := by
  unfold lftBudgetSumExcept lftBudgetSum
  induction Ys generalizing i with
  | nil => simp
  | cons a l ih =>
    cases i with
    | zero =>
      simp only [List.eraseIdx_cons_zero, List.sum_cons]
      exact Multiset.le_add_left _ _
    | succ i =>
      simp only [List.eraseIdx_cons_succ, List.sum_cons]
      exact add_le_add_right (ih i) a

/-- The forbidden lifetimes of `Γ` are forbidden in `Γ[consumed := Γ.consumed ∪ S]`. -/
theorem withConsumed_forbidden_sub (Γ : BC.ExtLftCtx) (S : Finset Lifetime) {γ : Lifetime}
    (h : γ ∉ (Γ.withConsumed (Γ.consumed ∪ S)).forbidden) : γ ∉ Γ.forbidden ∧ γ ∉ S := by
  simp only [BC.ExtLftCtx.forbidden, BC.ExtLftCtx.withConsumed, Finset.mem_union,
    not_or] at h ⊢
  exact ⟨⟨h.1, h.2.1⟩, h.2.2⟩

/-- **The split case of `HasTypeY.toChain`** (HasType-Tuple, HasType-Cons): the chains of the
    components, each in the context consuming the budgets of its siblings, run one after the
    other; the images and the types of the components avoid the forbidden lifetimes. -/
theorem Chain.of_split {Δ : TyVarCtx} {Γ : BC.ExtLftCtx} {Α : BC.LftSet}
    {Y : Multiset Lifetime} (F : List BC.Value → BC.Value)
    (hF : ∀ (ts : List BC.Value) (k : Nat) (Γk : BC.ExtLftCtx) (Yk : Multiset Lifetime)
      (a b : BC.Value), k < ts.length → Γk.ctx = Γ.ctx → Γk.exists = ∅ →
      Γ.consumed ⊆ Γk.consumed → Chain D Δ Γk Yk Α .regular a b →
      (∀ j (hj : j < ts.length), j ≠ k → ∀ γ ∈ ts[j].lifetimes, γ ∉ Γ.consumed ∧ γ ∉ Yk) →
      Chain D Δ Γ Yk Α .regular (F (ts.set k a)) (F (ts.set k b)))
    (hΓ : Γ.exists = ∅) (images finals : List BC.Value) (Ys : List (Multiset Lifetime))
    (hlenF : finals.length = images.length) (hlenY : Ys.length = images.length)
    (hY : lftBudgetSum Ys ≤ Y)
    (hIH : ∀ i (hi : i < images.length),
      Chain D Δ (Γ.withConsumed (Γ.consumed ∪ (lftBudgetSumExcept Ys i).toFinset))
          (Ys[i]'(hlenY ▸ hi)) Α .regular images[i] (finals[i]'(hlenF ▸ hi)) ∧
        (Γ.withConsumed (Γ.consumed ∪ (lftBudgetSumExcept Ys i).toFinset)).NoForbidden
          images[i] ∧
        (Γ.withConsumed (Γ.consumed ∪ (lftBudgetSumExcept Ys i).toFinset)).NoForbidden
          (finals[i]'(hlenF ▸ hi))) :
    Chain D Δ Γ Y Α .regular (F images) (F finals) ∧
      (∀ τ ∈ images, Γ.NoForbidden τ) ∧ (∀ τ ∈ finals, Γ.NoForbidden τ) := by
  have havoid : ∀ i (hi : i < images.length) {τ : BC.Value},
      (Γ.withConsumed (Γ.consumed ∪ (lftBudgetSumExcept Ys i).toFinset)).NoForbidden τ →
        Γ.NoForbidden τ := by
    intro i hi τ hτ
    rw [BC.ExtLftCtx.noForbidden_iff] at hτ ⊢
    exact fun γ hγ => (withConsumed_forbidden_sub Γ _ (hτ γ hγ)).1
  have hsibling : ∀ j (hj : j < images.length) k (hk : k < images.length), j ≠ k →
      ∀ {τ : BC.Value},
        (Γ.withConsumed (Γ.consumed ∪ (lftBudgetSumExcept Ys j).toFinset)).NoForbidden τ →
        ∀ γ ∈ τ.lifetimes, γ ∉ Γ.consumed ∧ γ ∉ Ys[k]'(hlenY ▸ hk) := by
    intro j hj k hk hjk τ hτ γ hγ
    rw [BC.ExtLftCtx.noForbidden_iff] at hτ
    obtain ⟨hnf, hnS⟩ := withConsumed_forbidden_sub Γ _ (hτ γ hγ)
    refine ⟨fun hc => hnf (Finset.mem_union_right _ hc), fun hk' => hnS ?_⟩
    exact Multiset.mem_toFinset.mpr
      (Multiset.mem_of_le (lftBudgetSumExcept_ge hjk (hlenY ▸ hk)) hk')
  refine ⟨?_, ?_, ?_⟩
  · refine (Chain.lift_seq F images finals Ys hlenF hlenY (fun k hk ts hts hts' => ?_)).mono_budget
      (fun γ => Multiset.count_le_of_le γ hY)
    refine hF ts k (Γ.withConsumed (Γ.consumed ∪ (lftBudgetSumExcept Ys k).toFinset)) _ _ _
      (by omega) rfl hΓ Finset.subset_union_left (hIH k hk).1
      (fun j hj hjk γ hγ => ?_)
    have hj' : j < images.length := by omega
    rcases hts' j hj' hjk with he | he
    · rw [he] at hγ
      exact hsibling j hj' k hk hjk (hIH j hj').2.1 γ hγ
    · rw [he] at hγ
      exact hsibling j hj' k hk hjk (hIH j hj').2.2 γ hγ
  · intro τ hτ
    obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hτ
    exact havoid i hi (hIH i hi).2.1
  · intro τ hτ
    obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hτ
    exact havoid i (hlenF ▸ hi) (hIH i (hlenF ▸ hi)).2.2

/-- A tuple whose components avoid the forbidden lifetimes avoids them. -/
theorem noForbidden_tuple {Γ : BC.ExtLftCtx} {τs : List BC.Value}
    (h : ∀ τ ∈ τs, Γ.NoForbidden τ) : Γ.NoForbidden (.tuple τs) := by
  rw [BC.ExtLftCtx.noForbidden_iff]
  intro γ hγ
  simp only [BC.Value.lifetimes, BC.Values.mem_foldl_lifetimes_iff, Finset.notMem_empty,
    false_or] at hγ
  obtain ⟨τ, hτ, hγτ⟩ := hγ
  exact (BC.ExtLftCtx.noForbidden_iff.mp (h τ hτ)) γ hγτ

/-- A constructor application whose fields avoid the forbidden lifetimes avoids them (the
    layout annotations do not count). -/
theorem noForbidden_cons {Γ : BC.ExtLftCtx} {T : String} {n : Nat} {τs υs : List BC.Value}
    (h : ∀ υ ∈ υs, Γ.NoForbidden υ) : Γ.NoForbidden (.cons T n τs υs) := by
  rw [BC.ExtLftCtx.noForbidden_iff]
  intro γ hγ
  simp only [BC.Value.lifetimes, BC.Values.mem_foldl_lifetimes_iff, Finset.notMem_empty,
    false_or] at hγ
  obtain ⟨υ, hυ, hγυ⟩ := hγ
  exact (BC.ExtLftCtx.noForbidden_iff.mp (h υ hυ)) γ hγυ

/-- A lifetime of a set bound by a budget avoiding `S` is not in `S`. -/
theorem notMem_of_bounds {Y : Multiset Lifetime} {S : Finset Lifetime}
    (hdisj : Y.toFinset ∩ S = ∅) {X : Finset Lifetime} (hX : (LftMultiset.ofMultiset Y).Bounds X)
    {γ : Lifetime} (hγX : γ ∈ X) : γ ∉ S := fun hγS => by
  have hmem : γ ∈ Y.toFinset ∩ S :=
    Finset.mem_inter.mpr ⟨Multiset.mem_toFinset.mpr (hX.mem_ofMultiset hγX), hγS⟩
  rw [hdisj] at hmem
  exact Finset.notMem_empty _ hmem

/-- A type avoiding the forbidden lifetimes of `Γ` and the lifetimes `X` avoids those of a
    step context binding `X`, and of its seal. -/
theorem noForbidden_step {Γ : BC.ExtLftCtx} {X : Finset Lifetime} {τ : BC.Value}
    (hτ : Γ.NoForbidden τ) (hX : ∀ γ ∈ τ.lifetimes, γ ∉ X) :
    (Γ.withExists (Γ.exists ∪ X)).NoForbidden τ ∧
      (Γ.withExists (Γ.exists ∪ X)).seal.NoForbidden τ := by
  rw [BC.ExtLftCtx.noForbidden_iff] at hτ
  have h : ∀ γ ∈ τ.lifetimes, γ ∉ (Γ.withExists (Γ.exists ∪ X)).forbidden := by
    intro γ hγ hf
    simp only [BC.ExtLftCtx.forbidden, BC.ExtLftCtx.withExists, Finset.mem_union] at hf
    rcases hf with (hf | hf) | hf
    · exact hτ γ hγ (Finset.mem_union_left _ hf)
    · exact hX γ hγ hf
    · exact hτ γ hγ (Finset.mem_union_right _ hf)
  refine ⟨BC.ExtLftCtx.noForbidden_iff.mpr h, BC.ExtLftCtx.noForbidden_iff.mpr ?_⟩
  intro γ hγ hf
  simp only [BC.ExtLftCtx.forbidden, BC.ExtLftCtx.seal, Finset.empty_union] at hf
  exact h γ hγ hf

/-- An optional lifetime not forbidden in `Γ` and outside `X` is not forbidden in a step
    context binding `X`. -/
theorem notForbidden_step {Γ : BC.ExtLftCtx} {X : Finset Lifetime} {α : Option Lifetime}
    (hα : Γ.NotForbidden α) (hX : ∀ a, α = some a → a ∉ X) :
    (Γ.withExists (Γ.exists ∪ X)).NotForbidden α := by
  intro a ha hf
  simp only [BC.ExtLftCtx.forbidden, BC.ExtLftCtx.withExists, Finset.mem_union] at hf
  have hαa := hα a ha
  simp only [BC.ExtLftCtx.forbidden, Finset.mem_union, not_or] at hαa
  rcases hf with (hf | hf) | hf
  · exact hαa.1 hf
  · exact hX a ha hf
  · exact hαa.2 hf

theorem noForbidden_mutBorrow {Γ : BC.ExtLftCtx} {α : Option Lifetime} {τ_p τ_c : BC.Value}
    (hα : Γ.NotForbidden α) (hp : Γ.NoForbidden τ_p) (hc : Γ.NoForbidden τ_c) :
    Γ.NoForbidden (.mutBorrow α τ_p τ_c) := by
  rw [BC.ExtLftCtx.noForbidden_iff] at hp hc ⊢
  intro γ hγ
  simp only [BC.Value.lifetimes, Finset.mem_union] at hγ
  rcases hγ with (hγ | hγ) | hγ
  · exact hα.not_mem hγ
  · exact hp γ hγ
  · exact hc γ hγ

theorem noForbidden_resLoan {Γ : BC.ExtLftCtx} {α β : Option Lifetime}
    {τ_p τ_c τ_f : BC.Value} (hα : Γ.NotForbidden α) (hβ : Γ.NotForbidden β)
    (hp : Γ.NoForbidden τ_p) (hc : Γ.NoForbidden τ_c) (hf : Γ.NoForbidden τ_f) :
    Γ.NoForbidden (.resLoan α τ_p τ_c β τ_f) := by
  rw [BC.ExtLftCtx.noForbidden_iff] at hp hc hf ⊢
  intro γ hγ
  simp only [BC.Value.lifetimes, Finset.mem_union] at hγ
  rcases hγ with (((hγ | hγ) | hγ) | hγ) | hγ
  · exact hα.not_mem hγ
  · exact hp γ hγ
  · exact hc γ hγ
  · exact hβ.not_mem hγ
  · exact hf γ hγ

theorem noForbidden_ifThenElse {Γ : BC.ExtLftCtx} {s : SymbolId} {τ₀ τ₁ : BC.Value}
    (h₀ : Γ.NoForbidden τ₀) (h₁ : Γ.NoForbidden τ₁) : Γ.NoForbidden (.ifThenElse s τ₀ τ₁) := by
  rw [BC.ExtLftCtx.noForbidden_iff] at h₀ h₁ ⊢
  intro γ hγ
  simp only [BC.Value.lifetimes, Finset.mem_union] at hγ
  rcases hγ with hγ | hγ
  · exact h₀ γ hγ
  · exact h₁ γ hγ

/-- In a context binding nothing and consuming nothing, nothing is forbidden. -/
theorem noForbidden_of_empty {Γ : BC.ExtLftCtx} (hΓ : Γ.exists = ∅) (hC : Γ.consumed = ∅)
    (τ : BC.Value) : Γ.NoForbidden τ := by
  simp [BC.ExtLftCtx.NoForbidden, BC.ExtLftCtx.forbidden, hΓ, hC]

/-- A lifetime of the hidden list of a constructor application is one of its hidden
    lifetimes. -/
theorem Value.mem_hiddenOf_adt_own {T : String} {n : Nat} {cons : Bool}
    {αs? : Option (List (Option Lifetime))} {τs : List BC.Value} {vs : List Value}
    {ηs : List Lifetime} {γ : Lifetime} (hγ : γ ∈ ηs) :
    γ ∈ (Value.adt T n cons αs? τs vs ηs).hiddenOf := by
  refine Multiset.mem_add.mpr (Or.inl (Finset.mem_val.mpr ?_))
  simp only [Value.hiddenAdt, Finset.mem_union, List.mem_toFinset]
  exact Or.inr hγ

/-- A chain in a context holds with fewer consumed lifetimes (`BC.ExtSubtype.equiv_all`). -/
theorem Chain.drop_consumed {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ Γ' : BC.ExtLftCtx}
    {Y : LftMultiset} {Α : BC.LftSet} {m : BC.ExtSubtypeMode} {a b : BC.Value}
    (h : Chain D Δ Γ Y Α m a b) (hctx : Γ'.ctx = Γ.ctx) (hex : Γ'.exists = Γ.exists)
    (hcs : Γ'.consumed ⊆ Γ.consumed) : Chain D Δ Γ' Y Α m a b :=
  h.map (fun _ => le_rfl) (fun X _ _ _ hab => BC.ExtSubtype.equiv_all.1 hab _
    ⟨by simp only [BC.ExtLftCtx.withExists, hctx]; exact BC.Ctx.Le.refl _,
      by simp only [BC.ExtLftCtx.withExists, hctx]; exact BC.Ctx.Le.refl _,
      by simp only [BC.ExtLftCtx.withExists, hex],
      by simp only [BC.ExtLftCtx.withExists]; exact hcs⟩)

/-- `NoForbidden` in a context consuming more lifetimes gives it in one consuming fewer. -/
theorem noForbidden_withConsumed_of_sub {Γ : BC.ExtLftCtx} {S S' : Finset Lifetime}
    (hS : S ⊆ S') {τ : BC.Value} (h : (Γ.withConsumed S').NoForbidden τ) :
    (Γ.withConsumed S).NoForbidden τ := by
  rw [BC.ExtLftCtx.noForbidden_iff] at h ⊢
  intro γ hγ hf
  apply h γ hγ
  simp only [BC.ExtLftCtx.forbidden, BC.ExtLftCtx.withConsumed, Finset.mem_union] at hf ⊢
  rcases hf with hf | hf
  · exact Or.inl hf
  · exact Or.inr (hS hf)

theorem mem_tyLftsUnion {γ : Lifetime} :
    ∀ {τs : List BC.Value}, γ ∈ tyLftsUnion τs ↔ ∃ τ ∈ τs, γ ∈ τ.lifetimes
  | [] => by simp [tyLftsUnion]
  | τ :: τs => by
    have ih := mem_tyLftsUnion (γ := γ) (τs := τs)
    simp only [tyLftsUnion, List.foldr_cons, Finset.mem_union, List.mem_cons,
      exists_eq_or_imp] at ih ⊢
    rw [ih]

theorem mem_optLftSet {γ : Lifetime} {αs : List (Option Lifetime)} :
    γ ∈ optLftSet αs ↔ some γ ∈ αs := by
  simp [optLftSet]

/-- `TypeDecl.fieldTypes` has one type per declared field. -/
theorem fieldTypes_length {T_d : BC.TypeDecl} {n : Nat} {αs : List (Option Lifetime)}
    {τs : List BC.Value} {γs : List (Option Lifetime)} :
    (T_d.fieldTypes n αs τs γs).length = (T_d.ctor n).fields.length := by
  simp [BC.TypeDecl.fieldTypes]

/-- **The Cons-Adt step of HasType-Fold**: in a context binding nothing, the constructor
    application of the declared field types folds into the target, binding the folded list
    `η⃗` (ExtSubtype-Cons-Adt, every field by reflexivity). The target avoids `η⃗`
    (HasType-Fold's binder-avoidance premise), hence is not forbidden once `η⃗` is bound. -/
theorem ExtSubtype.fold_step {Δ : TyVarCtx} {Γ : BC.ExtLftCtx} {Α : BC.LftSet}
    {T : String} {T_d : BC.TypeDecl} {n : Nat} {αs' : List (Option Lifetime)}
    {τs τs' τf : List BC.Value} {ηs : List Lifetime}
    (hΓ : Γ.exists = ∅) (hd : D.HasTypeDecl T T_d) (hn : n < T_d.constructors.length)
    (hlenα : αs'.length = T_d.lifetimes.length) (hlenτ : τs.length = τs'.length)
    (hcompat : ∀ j (hj : j < τs.length), BC.Compat D τs[j] τs'[j])
    (hlenη : ηs.length = (T_d.ctorExists n).length) (hnodup : ηs.Nodup)
    (hnfα : ∀ i (hi : i < αs'.length), Γ.NotForbidden αs'[i])
    (hnfτ : ∀ j (hj : j < τs'.length), Γ.NoForbidden τs'[j])
    (hηd : ηs.toFinset ∩ (optLftSet αs' ∪ tyLftsUnion τs') = ∅)
    (hσ : T_d.fieldTypes n αs' τs' (ηs.map some) = τf)
    (hnff : ∀ τ ∈ τf, Γ.NoForbidden τ) :
    BC.ExtSubtype D Δ.toBC (Γ.withExists (Γ.exists ∪ ηs.toFinset)) Α .regular
      (.cons T n τs τf) (.adt T (αs'.map BC.LftVar.ofOpt) τs') := by
  have hnotη : ∀ γ, γ ∈ optLftSet αs' ∪ tyLftsUnion τs' → γ ∉ ηs.toFinset := by
    intro γ hγ hγη
    have hm : γ ∈ ηs.toFinset ∩ (optLftSet αs' ∪ tyLftsUnion τs') :=
      Finset.mem_inter.mpr ⟨hγη, hγ⟩
    rw [hηd] at hm
    exact Finset.notMem_empty _ hm
  have hΓ₂ : ((Γ.withExists (Γ.exists ∪ ηs.toFinset)).withExists
      ((Γ.withExists (Γ.exists ∪ ηs.toFinset)).exists \ ηs.toFinset)).exists = ∅ := by
    simp [BC.ExtLftCtx.withExists, hΓ]
  have hF₂ : ((Γ.withExists (Γ.exists ∪ ηs.toFinset)).withExists
      ((Γ.withExists (Γ.exists ∪ ηs.toFinset)).exists \ ηs.toFinset)).forbidden ⊆
        Γ.forbidden := by
    simp [BC.ExtLftCtx.forbidden, BC.ExtLftCtx.withExists, hΓ]
  have hlenf : τf.length = (T_d.ctor n).fields.length := by
    rw [← hσ]
    exact fieldTypes_length
  refine .consAdt (γs := ηs) (τf := τf) rfl rfl hd hlenα hlenτ hcompat hn hlenη
    (by simp [BC.ExtLftCtx.withExists]) hnodup (fun i hi => ?_) (fun j hj => ?_) hσ hlenf
    (BC.ExtLftCtx.split_replicate hΓ₂ τf.length) List.length_replicate (fun k hk hk' => ?_)
  · exact notForbidden_step (hnfα i hi) (fun a ha haη => hnotη a
      (Finset.mem_union_left _ (mem_optLftSet.mpr (ha ▸ List.getElem_mem hi))) haη)
  · exact (noForbidden_step (hnfτ j hj) (fun γ hγ hγη => hnotη γ
      (Finset.mem_union_right _ (mem_tyLftsUnion.mpr ⟨_, List.getElem_mem hj, hγ⟩)) hγη)).1
  · simp only [List.getElem_replicate]
    exact .refl rfl rfl (BC.ExtLftCtx.noForbidden_mono hF₂ (hnff _ (List.getElem_mem hk)))

/-- **The chain of HasType-CyclicMutableBorrow**: the chain `τ_c → τ'_c` (budget `Y₂`, which
    avoids `α^?`, `β^?`, `τ_p`, `τ'_p`) runs under `&α^? mut (τ_p | ·)`, then one step lowers
    `α^?` to `β^?` and `τ_p` to `τ'_p` (ExtSubtype-MutableBorrow). -/
theorem Chain.cyclicMutBorrow_lift {Δ : TyVarCtx} {Γ : BC.ExtLftCtx} {Α : BC.LftSet}
    {Y₂ : Multiset Lifetime} {α β : Option Lifetime} {τ_p τ'_p τ_c τ'_c : BC.Value}
    (hge : BC.LftGe Γ.ctx α β) (hnf : Γ.NotForbidden α ∧ Γ.NotForbidden β)
    (hp : BC.ExtSubtype D Δ.toBC Γ.seal ∅ .regular τ'_p τ_p)
    (hnfp : Γ.NoForbidden τ_p) (hnfp' : Γ.NoForbidden τ'_p)
    (hdisj : Y₂.toFinset ∩ (optLftSet [α, β] ∪ τ_p.lifetimes ∪ τ'_p.lifetimes) = ∅)
    (hch : Chain D Δ Γ Y₂ ∅ .regular τ_c τ'_c) (hnfc : Γ.NoForbidden τ'_c) :
    Chain D Δ Γ Y₂ Α .regular (.mutBorrow α τ_p τ_c) (.mutBorrow α τ_p τ'_c) ∧
      BC.ExtSubtype D Δ.toBC Γ Α .regular (.mutBorrow α τ_p τ'_c) (.mutBorrow β τ'_p τ'_c) ∧
      Γ.NoForbidden (.mutBorrow β τ'_p τ'_c) := by
  have hXα : ∀ X, (LftMultiset.ofMultiset Y₂).Bounds X →
      (Γ.withExists (Γ.exists ∪ X)).NotForbidden α :=
    fun X hX => notForbidden_step hnf.1 (fun a ha haX => notMem_of_bounds hdisj hX haX
      (by simp [optLftSet, ha]))
  refine ⟨?_, .mutBorrow rfl rfl hge hnf hp (.refl rfl rfl hnfc),
    noForbidden_mutBorrow hnf.2 hnfp' hnfc⟩
  exact hch.mapGen (fun c => .mutBorrow α τ_p c) (fun _ => le_rfl) (fun X hX _ _ hab =>
    .mutBorrow rfl rfl (BC.LftLe.refl rfl) ⟨hXα X hX, hXα X hX⟩
      (.refl rfl rfl (noForbidden_step hnfp (fun γ hγ hγX =>
        notMem_of_bounds hdisj hX hγX (by simp [hγ]))).2)
      (hab.retarget_alpha (fun _ hβ => absurd hβ (Finset.notMem_empty _))))

/-- The budget of a fold: the fields' budgets plus one per folded lifetime. -/
theorem fold_budget {ηs : List Lifetime} {V U : Multiset Lifetime} (hnodup : ηs.Nodup)
    (h : (ηs : Multiset Lifetime) + V ≤ U) (γ : Lifetime) :
    (LftMultiset.ofMultiset V).count γ + (if γ ∈ ηs.toFinset then 1 else 0) ≤
      (LftMultiset.ofMultiset U).count γ := by
  have hle := Multiset.count_le_of_le γ h
  rw [Multiset.count_add, Multiset.coe_count, hnodup.count] at hle
  simp only [LftMultiset.count_ofMultiset, List.mem_toFinset]
  by_cases hγ : γ ∈ ηs
  · simp only [hγ, if_true] at hle ⊢
    omega
  · simp only [hγ, if_false] at hle ⊢
    omega

/-- `HasTypeY.toChain`, together with the fact that the image of the value and its type avoid
    the forbidden lifetimes (so that a sibling, which sees the budget of the value as consumed,
    may stay put while the value moves). -/
private theorem HasTypeY.toChain_aux {Δ : TyVarCtx} {Γ : BC.ExtLftCtx} {Α : BC.LftSet}
    {Y U : Multiset Lifetime} {v : Value} {τ : BC.Value}
    (h : HasTypeY D Δ Γ Α Y U v τ) :
    Γ.exists = ∅ →
      Chain D Δ Γ U Α .regular v.toBC τ ∧ Γ.NoForbidden v.toBC ∧ Γ.NoForbidden τ := by
  induction h with
  | exact htgt _ hnf =>
    intro _
    subst htgt
    exact ⟨Chain.refl _, hnf, hnf⟩
  | @tail Γ _ _ _ _ _ _ _ _ _ _ hch _ hU _ _ _ hnf ih =>
    intro hΓ
    obtain ⟨hc, hv, _⟩ := ih hΓ
    refine ⟨hc.append hch (fun γ => ?_), hv, hnf⟩
    simp only [LftMultiset.count_ofMultiset]
    rw [← Multiset.count_add]
    exact Multiset.count_le_of_le γ hU
  | @tuple Γ Α Y U _ _ vs τs Ys Us hsrc htgt hlen hlenY _ _ hlenU hsumU _ _ ih =>
    intro hΓ
    subst hsrc htgt
    have hres := Chain.of_split (D := D) (Δ := Δ) (Γ := Γ) (Α := Α) (Y := U) BC.Value.tuple
      (fun _ _ _ _ _ _ hk hctx hex hcons hch hsib =>
        Chain.tuple_one hΓ hk hctx hex hcons hch hsib)
      hΓ (vs.map Value.toBC) τs Us (by simp [hlen]) (by simp [hlenU]) hsumU
      (fun i hi => by
        have hi' : i < vs.length := by simpa using hi
        simpa only [List.getElem_map] using ih i hi' (by omega) (by omega) (by omega) hΓ)
    refine ⟨?_, ?_, noForbidden_tuple hres.2.2⟩
    · simpa only [Value.toBC] using hres.1
    · simpa only [Value.toBC] using noForbidden_tuple hres.2.1
  | @cons Γ Α Y U _ _ T n _ τs υs ηs τs' Ys Us hsrc htgt hlen hlenY _ _ hlenU hsumU _ _ ih =>
    intro hΓ
    subst hsrc htgt
    have hres := Chain.of_split (D := D) (Δ := Δ) (Γ := Γ) (Α := Α) (Y := U)
      (BC.Value.cons T n τs)
      (fun _ _ _ _ _ _ hk hctx hex hcons hch hsib =>
        Chain.cons_one hΓ hk hctx hex hcons hch hsib)
      hΓ (υs.map Value.toBC) τs' Us (by simp [hlen]) (by simp [hlenU]) hsumU
      (fun i hi => by
        have hi' : i < υs.length := by simpa using hi
        have hsub : Γ.consumed ∪ (lftBudgetSumExcept Us i).toFinset ⊆
            Γ.consumed ∪ ηs.toFinset ∪ (lftBudgetSumExcept Us i).toFinset :=
          Finset.union_subset_union_left Finset.subset_union_left
        obtain ⟨hc, hv, hτ⟩ := ih i hi' (by omega) (by omega) (by omega) hΓ
        refine ⟨?_, ?_, ?_⟩
        · simpa only [List.getElem_map] using
            hc.drop_consumed (Γ' := Γ.withConsumed (Γ.consumed ∪ (lftBudgetSumExcept Us i).toFinset))
              rfl rfl hsub
        · simpa only [List.getElem_map] using noForbidden_withConsumed_of_sub hsub hv
        · exact noForbidden_withConsumed_of_sub hsub hτ)
    refine ⟨?_, ?_, noForbidden_cons hres.2.2⟩
    · simpa only [Value.toBC] using hres.1
    · simpa only [Value.toBC] using noForbidden_cons (T := T) (n := n) (τs := τs) hres.2.1
  | @fold Γ Α Y U _ _ T T_d n αs? αs' τs τs' υs ηs τf Ys Us hsrc htgt hd hn hlenα hlenτ hcompat
      hlenη hnodup _ hnfα hnfτ hηd hσ hlenυ hlenY _ _ hlenU hsumU _ _ _ ih =>
    intro hΓ
    subst hsrc htgt
    have hlenf : τf.length = υs.length := by
      rw [← hσ, hlenυ]
      exact fieldTypes_length
    have hres := Chain.of_split (D := D) (Δ := Δ) (Γ := Γ) (Α := Α) (Y := lftBudgetSum Us)
      (BC.Value.cons T n τs)
      (fun _ _ _ _ _ _ hk hctx hex hcons hch hsib =>
        Chain.cons_one hΓ hk hctx hex hcons hch hsib)
      hΓ (υs.map Value.toBC) τf Us (by simp [hlenf]) (by simp [hlenU]) le_rfl
      (fun i hi => by
        have hi' : i < υs.length := by simpa using hi
        simpa only [List.getElem_map] using ih i hi' (by omega) (by omega) (by omega) hΓ)
    have hstep := ExtSubtype.fold_step (D := D) (Δ := Δ) (Α := Α) hΓ hd hn hlenα hlenτ hcompat
      hlenη hnodup hnfα hnfτ hηd hσ hres.2.2
    refine ⟨?_, ?_, BC.ExtLftCtx.noForbidden_adt hnfα hnfτ⟩
    · simpa only [Value.toBC] using hres.1.snoc_bind hstep (fun γ => fold_budget hnodup hsumU γ)
    · simpa only [Value.toBC] using noForbidden_cons (T := T) (n := n) (τs := τs) hres.2.1
  | @cyclicMutBorrow Γ Α Y U Y₂ _ _ ℓ Α_c α β τ_p_0 τ_p τ_c_0 τ_c τ'_p τ'_c v_c hsrc htgt hge hnf
      hp hnfp hnfp' _ hY₂U _ hdisj hch hnfc_c hnfc _ _ =>
    intro _
    subst hsrc htgt
    obtain ⟨hc, hlast, hτ⟩ := Chain.cyclicMutBorrow_lift (D := D) (Α := Α) hge hnf hp hnfp hnfp'
      hdisj hch hnfc
    refine ⟨?_, ?_, hτ⟩
    · simpa only [Value.toBC] using
        (hc.snoc hlast).mono_budget (LftMultiset.count_le_of_le hY₂U)
    · simpa only [Value.toBC] using noForbidden_mutBorrow hnf.1 hnfp hnfc_c
  | @mutBorrow Γ Α Y U Y_c U_c _ _ _ _ α β _ τ_p τ'_p τ'_c v_c hsrc htgt hge hnf hp hnfp hnfp'
      _ hUc _ hdisj _ ih =>
    intro hΓ
    subst hsrc htgt
    obtain ⟨hc, hvc, hτc⟩ := ih hΓ
    have hO2 : Γ.NoForbidden τ_p ∧ Γ.NoForbidden τ'_p := ⟨hnfp, hnfp'⟩
    have hXα : ∀ X, (LftMultiset.ofMultiset U_c).Bounds X →
        (Γ.withExists (Γ.exists ∪ X)).NotForbidden α :=
      fun X hX => notForbidden_step hnf.1 (fun a ha haX => notMem_of_bounds hdisj hX haX
        (by simp [optLftSet, ha]))
    have hcont : Chain D Δ Γ U_c Α .regular (.mutBorrow α τ_p v_c.toBC)
        (.mutBorrow α τ_p τ'_c) :=
      hc.mapGen (fun c => .mutBorrow α τ_p c) (fun _ => le_rfl) (fun X hX _ _ hab =>
        .mutBorrow rfl rfl (BC.LftLe.refl rfl) ⟨hXα X hX, hXα X hX⟩
          (.refl rfl rfl (noForbidden_step hO2.1 (fun γ hγ hγX =>
            notMem_of_bounds hdisj hX hγX (by simp [hγ]))).2) hab)
    have hlast : BC.ExtSubtype D Δ.toBC Γ Α .regular (.mutBorrow α τ_p τ'_c)
        (.mutBorrow β τ'_p τ'_c) :=
      .mutBorrow rfl rfl hge hnf hp (.refl rfl rfl hτc)
    refine ⟨?_, ?_, noForbidden_mutBorrow hnf.2 hO2.2 hτc⟩
    · simpa only [Value.toBC] using
        (hcont.snoc hlast).mono_budget (LftMultiset.count_le_of_le hUc)
    · simpa only [Value.toBC] using noForbidden_mutBorrow hnf.1 hO2.1 hvc
  | @resLoan Γ Α Y U Y_c U_c _ _ _ _ _ α α' β β' _ τ_p τ'_p τ'_c τ_f τ'_f τ_s v_c hsrc htgt
      hge hle hnf hp hf hnfp hnfp' hnff hnff' _ hUc _ hdisj _ ih =>
    intro hΓ
    subst hsrc htgt
    obtain ⟨hc, hvc, hτc⟩ := ih hΓ
    have hO2 : Γ.NoForbidden τ_p ∧ Γ.NoForbidden τ'_p ∧
        Γ.NoForbidden (latestFuture τ_f τ_s) ∧ Γ.NoForbidden τ'_f := ⟨hnfp, hnfp', hnff, hnff'⟩
    have hXo : ∀ X, (LftMultiset.ofMultiset U_c).Bounds X → ∀ {o : Option Lifetime},
        Γ.NotForbidden o → o ∈ [α, α', β, β'] → (Γ.withExists (Γ.exists ∪ X)).NotForbidden o :=
      fun X hX o ho hmem => notForbidden_step ho (fun a ha haX => notMem_of_bounds hdisj hX haX
        (by
          subst ha
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hmem
          simp only [optLftSet, Finset.mem_union, List.mem_toFinset, List.mem_filterMap,
            List.mem_cons, List.not_mem_nil, or_false, id_eq]
          exact Or.inl (Or.inl (Or.inl (Or.inl ⟨some a, hmem, rfl⟩)))))
    have hcont : Chain D Δ Γ U_c Α .regular (.resLoan α τ_p v_c.toBC β (latestFuture τ_f τ_s))
        (.resLoan α τ_p τ'_c β (latestFuture τ_f τ_s)) :=
      hc.mapGen (fun c => .resLoan α τ_p c β (latestFuture τ_f τ_s)) (fun _ => le_rfl)
        (fun X hX _ _ hab =>
          .resLoan rfl rfl (BC.LftLe.refl rfl) (BC.LftLe.refl rfl)
            ⟨hXo X hX hnf.1 (by simp), hXo X hX hnf.1 (by simp), hXo X hX hnf.2.2.1 (by simp),
              hXo X hX hnf.2.2.1 (by simp)⟩
            (.refl rfl rfl (noForbidden_step hO2.1 (fun γ hγ hγX =>
              notMem_of_bounds hdisj hX hγX (by simp [hγ]))).2) hab
            (.refl rfl rfl (noForbidden_step hO2.2.2.1 (fun γ hγ hγX =>
              notMem_of_bounds hdisj hX hγX (by simp [hγ]))).2))
    have hlast : BC.ExtSubtype D Δ.toBC Γ Α .regular
        (.resLoan α τ_p τ'_c β (latestFuture τ_f τ_s)) (.resLoan α' τ'_p τ'_c β' τ'_f) :=
      .resLoan rfl rfl hge hle hnf hp (.refl rfl rfl hτc) hf
    refine ⟨?_, ?_, noForbidden_resLoan hnf.2.1 hnf.2.2.2 hO2.2.1 hτc hO2.2.2.2⟩
    · simpa only [Value.toBC] using
        (hcont.snoc hlast).mono_budget (LftMultiset.count_le_of_le hUc)
    · simpa only [Value.toBC] using noForbidden_resLoan hnf.1 hnf.2.2.1 hO2.1 hvc hO2.2.2.1
  | shrLoanHidden hsrc _ ih =>
    intro hΓ
    subst hsrc
    simpa only [Value.toBC] using ih hΓ
  | ghost hsrc _ ih =>
    intro hΓ
    subst hsrc
    simpa only [Value.toBC] using ih hΓ
  | box hsrc htgt _ ih =>
    intro hΓ
    subst hsrc htgt
    obtain ⟨hc, hv, hτ⟩ := ih hΓ
    refine ⟨?_, ?_, ?_⟩
    · simpa only [Value.toBC] using
        hc.mapGen BC.Value.box (fun _ => le_rfl) (fun _ _ _ _ hab => .box rfl rfl hab)
    · simpa only [BC.ExtLftCtx.NoForbidden, Value.toBC, BC.Value.lifetimes] using hv
    · simpa only [BC.ExtLftCtx.NoForbidden, BC.Value.lifetimes] using hτ
  | @bot Γ Α Y U Y₁ v _ τ_b τ' X htgt hY _ _ hch hxf hcompat _ _ hnf =>
    intro _
    subst htgt
    refine ⟨hch.snoc_bind (X := X)
      (.bot rfl rfl hxf (BC.Compat.symm hcompat) (fun h => by cases h)) (fun γ => ?_), hnf, ?_⟩
    · have hle := Multiset.count_le_of_le γ hY
      rw [Multiset.count_add, Multiset.count_eq_of_nodup X.nodup] at hle
      simpa only [LftMultiset.count_ofMultiset, Finset.mem_val] using hle
    · simp [BC.ExtLftCtx.NoForbidden, BC.Value.lifetimes]
  | @ifThenElseTrue Γ Α Y U Y_v U_v _ v _ _ τ τ' s hsrc htgt _ hUv _ hdisj hnf _ ih =>
    intro hΓ
    subst hsrc htgt
    obtain ⟨hc, hv, hτ'⟩ := ih hΓ
    have hcont : Chain D Δ Γ U_v Α .regular (.ifThenElse s v.toBC τ) (.ifThenElse s τ' τ) :=
      hc.mapGen (fun c => .ifThenElse s c τ) (fun _ => le_rfl) (fun X hX _ _ hab =>
        .ifThenElse rfl rfl hab (.refl rfl rfl (noForbidden_step hnf (fun γ hγ hγX =>
          notMem_of_bounds hdisj hX hγX hγ)).1))
    refine ⟨?_, ?_, noForbidden_ifThenElse hτ' hnf⟩
    · simpa only [Value.toBC, if_true] using
        hcont.mono_budget (LftMultiset.count_le_of_le hUv)
    · simpa only [Value.toBC, if_true] using noForbidden_ifThenElse (s := s) hv hnf
  | @ifThenElseFalse Γ Α Y U Y_v U_v _ v _ _ τ τ' s hsrc htgt _ hUv _ hdisj hnf _ ih =>
    intro hΓ
    subst hsrc htgt
    obtain ⟨hc, hv, hτ'⟩ := ih hΓ
    have hcont : Chain D Δ Γ U_v Α .regular (.ifThenElse s τ v.toBC) (.ifThenElse s τ τ') :=
      hc.mapGen (fun c => .ifThenElse s τ c) (fun _ => le_rfl) (fun X hX _ _ hab =>
        .ifThenElse rfl rfl (.refl rfl rfl (noForbidden_step hnf (fun γ hγ hγX =>
          notMem_of_bounds hdisj hX hγX hγ)).1) hab)
    refine ⟨?_, ?_, noForbidden_ifThenElse hnf hτ'⟩
    · simpa only [Value.toBC, Bool.false_eq_true, if_false] using
        hcont.mono_budget (LftMultiset.count_le_of_le hUv)
    · simpa only [Value.toBC, Bool.false_eq_true, if_false] using
        noForbidden_ifThenElse (s := s) hnf hv

/-- **A positional typing is a chain** (`doc/Proofs/llbca.typ`, § Basic: the positional typing
    `𝒟, Δ, Γ, Α, Y, U ⊢ v ≤ τ` lifts to `chain(𝒟, Δ, Γ, U, Α, regular, toBC(v), τ)` when
    `Γ.exists = ∅`): the per-component chains of HasType-Tuple / -Cons are run one component
    after the other (a component binding `X` sees its siblings at their images or at their
    types, which avoid `X` since `X` is consumed for them), the chain of the content of
    HasType-MutableBorrow / -ReservedLoan is lifted with the outer node unchanged, and
    HasType-Bot is one ExtSubtype-Bot step. -/
theorem HasTypeY.toChain {Δ : TyVarCtx} {Γ : BC.ExtLftCtx} {Α : BC.LftSet}
    {Y U : Multiset Lifetime} {v : Value} {τ : BC.Value}
    (h : HasTypeY D Δ Γ Α Y U v τ) (hΓ : Γ.exists = ∅) :
    Chain D Δ Γ U Α .regular v.toBC τ :=
  (HasTypeY.toChain_aux h hΓ).1

/-- `has_type(𝒟, Δ, Γ, Α, v, τ)` gives a chain over `ext(Γ)` with budget `hidden(v)`
    (`HasTypeY.toChain`). -/
theorem HasType.toChain {Δ : TyVarCtx} {Γ : BC.LftCtx} {Α : BC.LftSet} {v : Value}
    {τ : BC.Value} (h : HasType D Δ Γ Α v τ) :
    Chain D Δ (.ext Γ) v.hiddenOf Α .regular v.toBC τ :=
  HasTypeY.toChain h rfl

/-- HasType-Tail along one extended subtyping step binding nothing. -/
theorem HasTypeY.tail_ext {Δ : TyVarCtx} {Γ : BC.ExtLftCtx} {Α : BC.LftSet}
    {Y U : Multiset Lifetime} {v : Value} {τ τ' : BC.Value} (h : HasTypeY D Δ Γ Α Y U v τ)
    (hUY : U ≤ Y) (h' : BC.ExtSubtype D Δ.toBC Γ Α .regular τ τ') (hnf : Γ.NoForbidden τ') :
    HasTypeY D Δ Γ Α Y U v τ' :=
  .tail (Y₂ := 0) h (Chain.of_ext h') (by simp) (by simp) hUY (by simp) (by simp) hnf

/-- Typing of a value at its own BC image (HasType-Exact in `ext(Γ)`). -/
theorem HasType.refl {Δ : TyVarCtx} {Γ : BC.LftCtx} {Α : BC.LftSet} (v : Value) :
    HasType D Δ Γ Α v v.toBC :=
  .exact rfl (Multiset.sub_le_self _ _) (BC.ExtLftCtx.noForbidden_ext _ _)

/-- HasType-Exact in `ext(Γ)`, at any type equal to the image. -/
theorem HasType.of_exact {Δ : TyVarCtx} {Γ : BC.LftCtx} {Α : BC.LftSet} {v : Value}
    {τ : BC.Value} (hτ : τ = v.toBC) : HasType D Δ Γ Α v τ :=
  hτ ▸ HasType.refl v

/-- Typing from an extended subtyping derivation in `ext(Γ)` (no lifetime bound). -/
theorem HasType.of_ext {Δ : TyVarCtx} {Γ : BC.LftCtx} {Α : BC.LftSet} {v : Value}
    {τ : BC.Value} (h : BC.ExtSubtype D Δ.toBC (.ext Γ) Α .regular v.toBC τ) :
    HasType D Δ Γ Α v τ :=
  (HasType.refl v).tail_ext le_rfl h (BC.ExtLftCtx.noForbidden_ext _ _)

/-- Typing from a plain BC subtyping derivation (`plain ⇒ extended`, `X = ∅`). -/
theorem HasType.of_subtype {Δ : TyVarCtx} {Γ : BC.LftCtx} {Α : BC.LftSet} {v : Value}
    {τ : BC.Value} (h : BC.Subtype D Δ.toBC Γ Α v.toBC τ) :
    HasType D Δ Γ Α v τ :=
  .of_ext h.toExt

/-- **Typing along an extended step of the type**: a typing followed by a step in
    `ext(Γ)` (HasType-Tail binding nothing). -/
theorem HasType.trans_ext {Δ : TyVarCtx} {Γ : BC.LftCtx} {Α : BC.LftSet} {v : Value}
    {τ τ' : BC.Value} (h : HasType D Δ Γ Α v τ)
    (h' : BC.ExtSubtype D Δ.toBC (.ext Γ) Α .regular τ τ') :
    HasType D Δ Γ Α v τ' :=
  HasTypeY.tail_ext h le_rfl h' (BC.ExtLftCtx.noForbidden_ext _ _)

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
  exact h.toChain

/-- A typing in `kill(Γ₀, α^?)` is a typing in the context of `kill(ext(Γ₀), α^?)`. -/
theorem HasType.kill_ctx {Δ : TyVarCtx} {Γ₀ : BC.LftCtx} {α : Option Lifetime}
    {Α : BC.LftSet} {v : Value} {τ : BC.Value} (h : HasType D Δ (Γ₀.kill α) Α v τ) :
    HasType D Δ ((BC.ExtLftCtx.ext Γ₀).kill α).ctx Α v τ := by
  rw [BC.ExtLftCtx.kill_ext]
  exact h

/-- The converse of `HasType.kill_ctx`. -/
theorem HasType.of_kill_ctx {Δ : TyVarCtx} {Γ₀ : BC.LftCtx} {α : Option Lifetime}
    {Α : BC.LftSet} {v : Value} {τ : BC.Value}
    (h : HasType D Δ ((BC.ExtLftCtx.ext Γ₀).kill α).ctx Α v τ) :
    HasType D Δ (Γ₀.kill α) Α v τ := by
  rw [BC.ExtLftCtx.kill_ext] at h
  exact h

/-- Prepending a plain BC subtyping step of `Γ₀` to a chain over `kill(ext(Γ₀), α^?)` (plain
    subtyping is preserved by killing a lifetime). -/
theorem Chain.cons_kill_subtype {Δ : TyVarCtx} {Γ₀ : BC.LftCtx} {α : Option Lifetime}
    {Y : LftMultiset} {Α : BC.LftSet} {a b c : BC.Value}
    (hsub : BC.Subtype D Δ.toBC Γ₀ Α a b)
    (h : Chain D Δ ((BC.ExtLftCtx.ext Γ₀).kill α) Y Α .regular b c) :
    Chain D Δ ((BC.ExtLftCtx.ext Γ₀).kill α) Y Α .regular a c :=
  Chain.cons (by rw [BC.ExtLftCtx.kill_ext]; exact (hsub.kill_mono α).toExt) h

/-- **Induction along a typing chain**: a property of the BC image of the value that
    every step (binding some hidden lifetimes of the value) preserves holds of the type. -/
theorem HasType.induction {Δ : TyVarCtx} {Γ : BC.LftCtx} {Α : BC.LftSet} {v : Value}
    {τ : BC.Value} (P : BC.Value → Prop) (h : HasType D Δ Γ Α v τ) (h0 : P v.toBC)
    (hs : ∀ X, (LftMultiset.ofMultiset v.hiddenOf).Bounds X → ∀ a b,
      BC.ExtSubtype D Δ.toBC ⟨Γ, X, ∅⟩ Α .regular a b → P a → P b) :
    P τ :=
  Chain.induction_ext P h.toChain h0 hs

/-- **Backward induction along a typing chain**: a property of the type that every
    step reflects holds of the BC image of the value. -/
theorem HasType.induction_back {Δ : TyVarCtx} {Γ : BC.LftCtx} {Α : BC.LftSet} {v : Value}
    {τ : BC.Value} (P : BC.Value → Prop) (h : HasType D Δ Γ Α v τ) (hτ : P τ)
    (hs : ∀ X, (LftMultiset.ofMultiset v.hiddenOf).Bounds X → ∀ a b,
      BC.ExtSubtype D Δ.toBC ⟨Γ, X, ∅⟩ Α .regular a b → P b → P a) :
    P v.toBC :=
  Chain.induction_back_ext P h.toChain hτ hs

/-- **Typing relates compatible types** (closed world). -/
theorem HasType.toCompatRec (hD : D.WellFormed) {Δ : TyVarCtx} {Γ : BC.LftCtx}
    {Α : BC.LftSet} {v : Value} {τ : BC.Value} (h : HasType D Δ Γ Α v τ)
    (hw : v.toBC.WellFormedL D Δ.toBC) (hc : v.toBC.Closed := by lcv_close) :
    BC.Compat D v.toBC τ :=
  h.toChain.toCompatRec hD hw hc

/-- A pinned view relates types of the same shape. -/
theorem pinned_toShape {Δ : TyVarCtx} {Γ : BC.ExtLftCtx}
    {Α : BC.LftSet} {m : BC.ExtSubtypeMode} {a b : BC.Value}
    (h : Pin D Δ Γ Α m a b) : a.shape = b.shape :=
  h.toShape

/-- **Typing relates types of the same shape.** -/
theorem HasType.toShape {Δ : TyVarCtx} {Γ : BC.LftCtx} {Α : BC.LftSet} {v : Value}
    {τ : BC.Value} (h : HasType D Δ Γ Α v τ) : v.toBC.shape = τ.shape :=
  h.toChain.toShape

/-- Typing relates compatible types (well-formed image). -/
theorem HasType.wf_compat {Δ : TyVarCtx} {Γ : BC.LftCtx} {Α : BC.LftSet} {v : Value}
    {τ : BC.Value} (h : HasType D Δ Γ Α v τ) (hD : D.WellFormed)
    (hw : v.toBC.WellFormed D Δ.toBC) : BC.Compat D v.toBC τ :=
  h.toCompatRec hD hw.toL hw.closed

/-- The type of a value with a well-formed image is well formed. -/
theorem HasType.wf_fwd {Δ : TyVarCtx} {Γ : BC.LftCtx} {Α : BC.LftSet} {v : Value}
    {τ : BC.Value} (h : HasType D Δ Γ Α v τ) (hD : D.WellFormed)
    (hw : v.toBC.WellFormed D Δ.toBC) : τ.WellFormed D Δ.toBC :=
  h.toChain.wf_fwd hD hw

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

/-! ### The rules at `U = Y`

The structural rules of the positional typing and of forgettability with the binding budget of
every node equal to its budget (`U = Y`, `U_i = Y_i`): every derivation of the one-budget forms
is one of these. -/

/-- HasType-Tail at `U = Y`. -/
theorem HasTypeY.tailY {Δ : TyVarCtx} {Γ : BC.ExtLftCtx} {Α : BC.LftSet}
    {Y Y₁ Y₂ : Multiset Lifetime} {v : Value} {τ τ' : BC.Value}
    (h : HasTypeY D Δ Γ Α Y₁ Y₁ v τ) (hch : Chain D Δ Γ Y₂ Α .regular τ τ')
    (hY : Y₁ + Y₂ ≤ Y)
    (hbind : Y₂ ≠ ∅ → ∃ ηs, Value.Bindable v ηs ∧ Y₁ + Y₂ ≤ (ηs : Multiset Lifetime))
    (hcons : Y₂.toFinset ∩ Γ.consumed = ∅) (hnf : Γ.NoForbidden τ') :
    HasTypeY D Δ Γ Α Y Y v τ' :=
  .tail h hch hY hY le_rfl hbind hcons hnf

/-- HasType-Tuple at `U = Y`. -/
theorem HasTypeY.tupleY {Δ : TyVarCtx} {Γ : BC.ExtLftCtx} {Α : BC.LftSet}
    {Y : Multiset Lifetime} {source : Value} {target : BC.Value} {vs : List Value}
    {τs : List BC.Value} {Ys : List (Multiset Lifetime)}
    (hsrc : source = .tuple vs) (htgt : target = .tuple τs) (hlen : τs.length = vs.length)
    (hlenY : Ys.length = vs.length) (hsum : lftBudgetSum Ys ≤ Y)
    (hfund : ∀ i (hi : i < vs.length) (hi' : i < Ys.length), vs[i].hiddenOf ≤ Ys[i])
    (hall : ∀ i (hi : i < vs.length) (hi' : i < τs.length) (hi'' : i < Ys.length),
      HasTypeY D Δ (Γ.withConsumed (Γ.consumed ∪ (lftBudgetSumExcept Ys i).toFinset)) Α
        Ys[i] Ys[i] vs[i] τs[i]) :
    HasTypeY D Δ Γ Α Y Y source target :=
  .tuple hsrc htgt hlen hlenY hsum hfund hlenY hsum (fun _ _ _ => le_rfl)
    (fun i hi hi' hi'' _ => hall i hi hi' hi'')

/-- HasType-Cons at `U = Y`. -/
theorem HasTypeY.consY {Δ : TyVarCtx} {Γ : BC.ExtLftCtx} {Α : BC.LftSet}
    {Y : Multiset Lifetime} {source : Value} {target : BC.Value} {T : String} {n : Nat}
    {αs? : Option (List (Option Lifetime))} {τs : List BC.Value} {υs : List Value}
    {ηs : List Lifetime} {τs' : List BC.Value} {Ys : List (Multiset Lifetime)}
    (hsrc : source = .adt T n true αs? τs υs ηs) (htgt : target = .cons T n τs τs')
    (hlen : τs'.length = υs.length) (hlenY : Ys.length = υs.length)
    (hsum : lftBudgetSum Ys ≤ Y)
    (hfund : ∀ k (hk : k < υs.length) (hk' : k < Ys.length), υs[k].hiddenOf ≤ Ys[k])
    (hall : ∀ k (hk : k < υs.length) (hk' : k < τs'.length) (hk'' : k < Ys.length),
      HasTypeY D Δ
        (Γ.withConsumed (Γ.consumed ∪ ηs.toFinset ∪ (lftBudgetSumExcept Ys k).toFinset)) Α
        Ys[k] Ys[k] υs[k] τs'[k]) :
    HasTypeY D Δ Γ Α Y Y source target :=
  .cons hsrc htgt hlen hlenY hsum hfund hlenY hsum (fun _ _ _ => le_rfl)
    (fun k hk hk' hk'' _ => hall k hk hk' hk'')

/-- Forgettable-Tuple at `U = Y`. -/
theorem Forgettable.tupleY {Δ : TyVarCtx} {Γ : BC.ExtLftCtx} {μ : Option Lifetime}
    {Α : BC.LftSet} {Y : Multiset Lifetime} {inside : Bool} {v : Value} {vs : List Value}
    {Ys : List (Multiset Lifetime)} (hv : v = .tuple vs) (hlenY : Ys.length = vs.length)
    (hsum : lftBudgetSum Ys ≤ Y)
    (hfund : ∀ i (hi : i < vs.length) (hi' : i < Ys.length), vs[i].hiddenOf ≤ Ys[i])
    (hall : ∀ i (hi : i < vs.length) (hi' : i < Ys.length),
      Forgettable D Δ Γ μ Α Ys[i] inside vs[i]) :
    Forgettable D Δ Γ μ Α Y inside v :=
  .tuple hv hlenY hsum hfund hlenY hsum (fun _ _ _ => le_rfl) (fun i hi hi' _ => hall i hi hi')

/-- Forgettable-Adt binding nothing (`γ⃗ = []`). -/
theorem ForgettableU.adtNil {Δ : TyVarCtx} {Γ : BC.ExtLftCtx} {μ : Option Lifetime}
    {Α : BC.LftSet} {Y U : Multiset Lifetime} {inside : Bool} {v : Value} {T : String}
    {T_d : BC.TypeDecl} {n : Nat} {cons : Bool} {αs? : Option (List (Option Lifetime))}
    {τs : List BC.Value} {vs : List Value} {ηs : List Lifetime} {Γ' : BC.ExtLftCtx}
    {Ys Us : List (Multiset Lifetime)}
    (hv : v = .adt T n cons αs? τs vs ηs) (hd : D.HasTypeDecl T T_d)
    (hshape : cons = true ↔ αs? = none) (hlenτ : T_d.typeVars.length = τs.length)
    (hn : n < T_d.constructors.length) (hlenvs : vs.length = (T_d.ctor n).fields.length)
    (hfold : cons = false →
      ∃ αs, αs? = some αs ∧ T_d.lifetimes.length = αs.length ∧
        chainForget D Δ Γ μ Α U inside (.adt T (αs.map BC.LftVar.ofOpt) τs))
    (hΓ' : Γ' = Γ.extendC (BC.LftOptConstraint.leEach μ ηs))
    (hlenY : Ys.length = vs.length) (hlenU : Us.length = vs.length)
    (hconsY : cons = true → lftBudgetSum Ys ≤ Y ∧ lftBudgetSum Us ≤ U ∧
      ∀ k (hk : k < vs.length) (hk' : k < Ys.length), vs[k].hiddenOf ≤ Ys[k])
    (hnconsY : cons = false → ∀ k (hk : k < vs.length) (hk' : k < Ys.length),
      Ys[k] = vs[k].hiddenOf)
    (hUY : ∀ k (hk : k < Us.length) (hk' : k < Ys.length), Us[k] ≤ Ys[k])
    (hall : ∀ k (hk : k < vs.length) (hk' : k < Ys.length) (hk'' : k < Us.length),
      ForgettableU D Δ (Γ'.withConsumed (if cons then Γ'.consumed else ∅)) μ Α
        Ys[k] Us[k] inside vs[k]) :
    ForgettableU D Δ Γ μ Α Y U inside v :=
  .adt (γs := []) hv hd hshape hlenτ hn hlenvs hfold (fun _ => rfl) (fun h => absurd rfl h)
    (by simp) (hΓ'.trans (Γ.extendC_leEach_union_nil μ ηs).symm) hlenY hlenU
    (fun hc => ⟨(hconsY hc).1, by simpa using (hconsY hc).2.1, (hconsY hc).2.2⟩) hnconsY hUY
    hall

/-- Forgettable-Adt at `U = Y`. -/
theorem Forgettable.adtY {Δ : TyVarCtx} {Γ : BC.ExtLftCtx} {μ : Option Lifetime}
    {Α : BC.LftSet} {Y : Multiset Lifetime} {inside : Bool} {v : Value} {T : String}
    {T_d : BC.TypeDecl} {n : Nat} {cons : Bool} {αs? : Option (List (Option Lifetime))}
    {τs : List BC.Value} {vs : List Value} {ηs : List Lifetime} {Γ' : BC.ExtLftCtx}
    {Ys : List (Multiset Lifetime)}
    (hv : v = .adt T n cons αs? τs vs ηs) (hd : D.HasTypeDecl T T_d)
    (hshape : cons = true ↔ αs? = none) (hlenτ : T_d.typeVars.length = τs.length)
    (hn : n < T_d.constructors.length) (hlenvs : vs.length = (T_d.ctor n).fields.length)
    (hfold : cons = false →
      ∃ αs, αs? = some αs ∧ T_d.lifetimes.length = αs.length ∧
        chainForget D Δ Γ μ Α Y inside (.adt T (αs.map BC.LftVar.ofOpt) τs))
    (hΓ' : Γ' = Γ.extendC (BC.LftOptConstraint.leEach μ ηs))
    (hlenY : Ys.length = vs.length)
    (hconsY : cons = true → lftBudgetSum Ys ≤ Y ∧
      ∀ k (hk : k < vs.length) (hk' : k < Ys.length), vs[k].hiddenOf ≤ Ys[k])
    (hnconsY : cons = false → ∀ k (hk : k < vs.length) (hk' : k < Ys.length),
      Ys[k] = vs[k].hiddenOf)
    (hall : ∀ k (hk : k < vs.length) (hk' : k < Ys.length),
      Forgettable D Δ (Γ'.withConsumed (if cons then Γ'.consumed else ∅)) μ Α
        Ys[k] inside vs[k]) :
    Forgettable D Δ Γ μ Α Y inside v :=
  .adtNil hv hd hshape hlenτ hn hlenvs hfold hΓ' hlenY hlenY
    (fun hc => ⟨(hconsY hc).1, (hconsY hc).1, (hconsY hc).2⟩) hnconsY (fun _ _ _ => le_rfl)
    (fun k hk hk' _ => hall k hk hk')

end BorrowCheck.LLBCA

end
