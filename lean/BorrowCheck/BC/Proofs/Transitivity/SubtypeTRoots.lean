/-
  BorrowCheck.BC.Proofs.Transitivity.SubtypeTRoots — `comp₁` as a set of roots.

  Five candidates for `comp₁` have been refuted (§§48–54 of
  `reports/report-main-subtype-trans-height-bound.md`).  Each charged the state
  *element by element* and each failed somewhere: charging a substitution block
  at its own polarity rises when the block is descended into an ADT argument
  (proved in Lean, `BC.Proofs.SubtypeTWitness.npromoAt_rises`); charging at the
  occurrence-polarity join rises at the `fmutBorrow` sandwich; charging per
  premise family rises when the family's last block is handed out; and keeping
  the family charged while anything descends from it merely *ties* at block
  birth, which is the one transition where `comp₁` has to drop.

  The one measure that survives every driver and every targeted transition is the
  **size of the union** of the ADT-unfolding nodes the state can still reach.
  Its usual objection is that a union of node *sets* is not something a Lean
  measure can compute.  It does not have to: it is enough to carry an upper bound
  in a form that can only shrink.

  ## The encoding

  Nothing the construction does creates an ADT-unfolding node — every derivation
  of every recursive call is a sub-derivation of one the caller already held
  (`BC.Proofs.SubtypeTMeasure`, the `npromo` section).  So the state can carry a
  list of **roots**: derivations such that everything it holds is a
  sub-derivation of one of them.  `comp₁` is then `Σ` of their `npromo`, and the
  only two operations on the list are

  * **drop** a root — always sound, and lowers `comp₁`;
  * **split** a root into its premises — sound because a premise of a root is
    still a root for everything below it, and it lowers `comp₁` by exactly one
    when the root is an ADT-unfolding node.

  Splitting is what pays for block birth: `Subtype-Adt-Struct` and
  `Subtype-Cons-Adt` are the only rules that contribute to `npromo`, so splitting
  one strictly drops the count (`SubtypeT.npromo_adtStruct_lt`,
  `npromo_consAdt_lt`), while `Subtype-Adt` — whose premises are exactly a
  block's premise family — is neutral (`npromo_adt_args`).

  This is §30.1's roots-and-tags, and §53.4 of the report is independent evidence
  that its accounting is the true one: a dedicated counterexample search found
  that the composite's derivation height is always a function of the *inputs*,
  never of the middle value, because **each unfolding is paid for by a `cons` or
  `adt` layer of the opposite side**.

  This module defines the charge and its two operations.  The invariant tying the
  chain's elements to the roots belongs with the construction, not here: the
  charge is total and monotone whatever the list contains.
-/
import BorrowCheck.BC.Proofs.Transitivity.SubtypeTMeasure

namespace BorrowCheck.BC

/-! ## Roots -/

/-- **A root**: a derivation the state's content descends from.  Both judgements
    can hold ADT-unfolding nodes — a `ForgettableT` carries subtyping derivations
    at its mutable borrows — so both can be roots. -/
inductive Root (D : DeclCtx) (Δ : TyVarCtx) : Type where
  /-- A subtyping derivation, at **any** lifetime context.

      `Γ` is existential because the premises are not all stated at the ambient
      context: `Subtype-MutableLoan-Right` states its subtyping premise at
      `Γ.kill α`, and `Forgettable-MutableBorrow` states its at `Γ.kill β`.  The
      charge does not read the context — weakening rebuilds a derivation
      constructor for constructor (`SubtypeT.npromo_mono`) — so nothing is lost
      by forgetting it. -/
  | sub {Γ : LftCtx} {a b : Value} : SubtypeT D Δ Γ a b → Root D Δ
  /-- A forgettability derivation, likewise. -/
  | forget {Γ : LftCtx} {ins : Bool} {v : Value} :
      ForgettableT D Δ Γ ins v → Root D Δ

/-- The ADT-unfolding nodes a root holds. -/
def Root.npromo {D : DeclCtx} {Δ : TyVarCtx} : Root D Δ → Nat
  | .sub h => h.npromo
  | .forget h => h.npromo

/-- **`comp₁`.**  The nodes the state can still reach, bounded by its roots. -/
def Roots.npromo {D : DeclCtx} {Δ : TyVarCtx} : List (Root D Δ) → Nat
  | [] => 0
  | r :: rs => r.npromo + Roots.npromo rs

@[simp] theorem Roots.npromo_nil {D : DeclCtx} {Δ : TyVarCtx} :
    Roots.npromo ([] : List (Root D Δ)) = 0 := rfl

@[simp] theorem Roots.npromo_cons {D : DeclCtx} {Δ : TyVarCtx}
    (r : Root D Δ) (rs : List (Root D Δ)) :
    Roots.npromo (r :: rs) = r.npromo + Roots.npromo rs := rfl

theorem Roots.npromo_append {D : DeclCtx} {Δ : TyVarCtx} :
    ∀ (rs ss : List (Root D Δ)),
      Roots.npromo (rs ++ ss) = Roots.npromo rs + Roots.npromo ss
  | [], _ => by simp
  | r :: rs, ss => by
      simp only [List.cons_append, Roots.npromo_cons, Roots.npromo_append rs ss]
      omega

/-! ## The two operations

Everything the construction may do to the root list is one of these, and both are
stated as inequalities on `comp₁` so that a step only has to name which one it
performed. -/

/-- **Dropping a root never raises `comp₁`.**  The construction is free to drop
    one whenever nothing it holds descends from it — and is never obliged to. -/
theorem Roots.npromo_drop {D : DeclCtx} {Δ : TyVarCtx}
    (pre : List (Root D Δ)) (r : Root D Δ) (post : List (Root D Δ)) :
    Roots.npromo (pre ++ post) ≤ Roots.npromo (pre ++ r :: post) := by
  simp only [Roots.npromo_append, Roots.npromo_cons]
  omega

/-- **Splitting a root**, when the replacement holds no more than it did. -/
theorem Roots.npromo_split_le {D : DeclCtx} {Δ : TyVarCtx}
    (pre : List (Root D Δ)) (r : Root D Δ)
    (new post : List (Root D Δ)) (h : Roots.npromo new ≤ r.npromo) :
    Roots.npromo (pre ++ new ++ post) ≤ Roots.npromo (pre ++ r :: post) := by
  simp only [Roots.npromo_append, Roots.npromo_cons]
  omega

/-- **…and when it holds strictly less**, which is what an ADT-unfolding node
    buys. -/
theorem Roots.npromo_split_lt {D : DeclCtx} {Δ : TyVarCtx}
    (pre : List (Root D Δ)) (r : Root D Δ)
    (new post : List (Root D Δ)) (h : Roots.npromo new < r.npromo) :
    Roots.npromo (pre ++ new ++ post) < Roots.npromo (pre ++ r :: post) := by
  simp only [Roots.npromo_append, Roots.npromo_cons]
  omega

/-! ## Splitting an indexed family of premises

`Subtype-Tuple`, `-Adt`, `-Cons`, `-Cons-Adt` and `-Adt-Struct` state their
premises as indexed functions, and `npromo` sums them with `sumUpTo`.  These
turn such a family into a root list with the sum unchanged, so the arithmetic
lemmas above apply directly. -/

/-- The roots of an indexed family of premises.  Mirrors `sumUpTo` exactly, so
    the two agree definitionally case by case. -/
def Roots.ofFam {D : DeclCtx} {Δ : TyVarCtx} :
    (n : Nat) → ((i : Nat) → i < n → Root D Δ) → List (Root D Δ)
  | 0, _ => []
  | n + 1, f =>
      f n (Nat.lt_succ_self n) ::
        Roots.ofFam n fun i hi => f i (Nat.lt_succ_of_lt hi)

/-- **Every member of an indexed premise family is a member of its root list.**
    What lets a descent that returns the `i`-th premise discharge its roots
    obligation with `Roots.Covers.child`. -/
theorem Roots.mem_ofFam {D : DeclCtx} {Δ : TyVarCtx} :
    ∀ (n : Nat) (f : (i : Nat) → i < n → Root D Δ) (i : Nat) (hi : i < n),
      f i hi ∈ Roots.ofFam n f
  | 0, _, _, hi => absurd hi (by omega)
  | n + 1, f, i, hi => by
      rcases Nat.lt_or_ge i n with h | h
      · exact List.mem_cons_of_mem _
          (Roots.mem_ofFam n (fun j hj => f j (Nat.lt_succ_of_lt hj)) i h)
      · have hin : i = n := by omega
        subst hin
        exact List.mem_cons_self ..

theorem Roots.npromo_ofFam {D : DeclCtx} {Δ : TyVarCtx} :
    ∀ (n : Nat) (f : (i : Nat) → i < n → Root D Δ),
      Roots.npromo (Roots.ofFam n f) = sumUpTo n fun i hi => (f i hi).npromo
  | 0, _ => rfl
  | n + 1, f => by
      simp only [Roots.ofFam, Roots.npromo_cons, sumUpTo,
        Roots.npromo_ofFam n fun i hi => f i (Nat.lt_succ_of_lt hi)]

/-! ## What block birth costs

The transition the whole measure exists for.  A `Subtype-Adt-Struct` root is
split into the `adt ≤ adt` header it carries and its field premises; the node
itself is consumed, so `comp₁` strictly drops — by exactly one. -/

/-- **`Subtype-Adt-Struct` pays for a block.**  Restated on roots: splitting the
    node into its header and its fields drops `comp₁`.  `SubtypeT.npromo` is
    defined so that the two sides differ by exactly the node itself. -/
theorem Roots.split_adtStruct {D : DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx}
    {v₀ v₁ : Value} {T : String} {αs αs' : List (Option Lifetime)}
    {τs τs' υs τf : List Value} {s : Nat} {h₀ h₁ hone hft hlenυ}
    {hadt : SubtypeT D Δ Γ (.adt T αs τs) (.adt T αs' τs')}
    {hf : ∀ k (hk : k < τf.length), SubtypeT D Δ Γ τf[k] υs[k]} :
    Roots.npromo (Root.sub hadt ::
        Roots.ofFam τf.length fun k hk => Root.sub (hf k hk)) <
      (Root.sub (SubtypeT.adtStruct (D := D) (Δ := Δ) (Γ := Γ) (v₀ := v₀)
        (v₁ := v₁) (T := T) (αs := αs) (αs' := αs') (τs := τs) (τs' := τs')
        (υs := υs) (τf := τf) s h₀ h₁ hone hadt hft hlenυ hf)).npromo := by
  rw [Roots.npromo_cons, Roots.npromo_ofFam]
  have hlt := SubtypeT.npromo_adtStruct_lt (D := D) (Δ := Δ) (Γ := Γ) (v₀ := v₀)
    (v₁ := v₁) (T := T) (αs := αs) (αs' := αs') (τs := τs) (τs' := τs')
    (υs := υs) (τf := τf) (s := s) (h₀ := h₀) (h₁ := h₁) (hone := hone) (hft := hft)
    (hlenυ := hlenυ) (hadt := hadt) (hf := hf)
  simp only [Root.npromo] at hlt ⊢
  omega

/-- **`Subtype-Cons-Adt` pays for one on the other side**, likewise. -/
theorem Roots.split_consAdt {D : DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx}
    {v₀ v₁ : Value} {T : String} {n : Nat} {αs αs' : List (Option Lifetime)}
    {τs τs' υs τf : List Value} {s : Nat} {h₀ h₁ hn hft hlenυ}
    {hadt : SubtypeT D Δ Γ (.adt T αs τs) (.adt T αs' τs')}
    {hf : ∀ k (hk : k < υs.length), SubtypeT D Δ Γ υs[k] τf[k]} :
    Roots.npromo (Root.sub hadt ::
        Roots.ofFam υs.length fun k hk => Root.sub (hf k hk)) <
      (Root.sub (SubtypeT.consAdt (D := D) (Δ := Δ) (Γ := Γ) (v₀ := v₀)
        (v₁ := v₁) (T := T) (n := n) (αs := αs) (αs' := αs') (τs := τs)
        (τs' := τs') (υs := υs) (τf := τf) s h₀ h₁ hadt hn hft hlenυ hf)).npromo := by
  rw [Roots.npromo_cons, Roots.npromo_ofFam]
  have hlt := SubtypeT.npromo_consAdt_lt (D := D) (Δ := Δ) (Γ := Γ) (v₀ := v₀)
    (v₁ := v₁) (T := T) (n := n) (αs := αs) (αs' := αs') (τs := τs) (τs' := τs')
    (υs := υs) (τf := τf) (s := s) (h₀ := h₀) (h₁ := h₁) (hn := hn) (hft := hft)
    (hlenυ := hlenυ) (hadt := hadt) (hf := hf)
  simp only [Root.npromo] at hlt ⊢
  omega

/-! ## Splitting an arbitrary root

The construction descends *every* rule, so rather than one lemma per rule there
is one `children` function and one inequality.  `Root.children` names the
premises of a root as roots, `Roots.npromo_children_le` says the split never
raises `comp₁`, and `Roots.npromo_children_lt` says it strictly lowers it exactly
at the two ADT-unfolding rules, which is `Root.isUnfold`.

Only the leaves return `[]`.  **Every rule with premises is split, including
`Forgettable-Adt`**, whose premises are selected by a dependent match on the
forget clause and are therefore mirrored with `Roots.ofFamL` under the same
match that `ForgettableT.npromo` uses.

Returning the singleton `[r]` there — which an earlier draft did, on the grounds
that the dependent match made splitting awkward — is **not** sound for the
invariant, even though it is sound for the charge.  `forgetBack`'s `fadt` case
descends into exactly those premises, and they are `ForgettableT` derivations
carrying `SubtypeT` derivations at their mutable borrows
(`Forgettable-MutableBorrow`), which may hold `Subtype-Adt-Struct` /
`Subtype-Cons-Adt` nodes.  So `npromo > 0` is possible for them and
`Roots.Covers`'s node-free disjunct cannot absorb them; without the split they
are descendants of nothing and the invariant is unprovable.  The Python model
never exhibited this — all 302 of its `Forgettable-Adt` descents happen to have
premises of `npromo = 0` — so it is real but unexercised. -/

/-- The roots of a variance-indexed premise: one derivation, or two at
    `invariant`. -/
def Root.ofV {D : DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx} {p : Variance}
    {a b : Value} : SubtypeVT D Δ Γ p a b → List (Root D Δ)
  | .covariant h => [.sub h]
  | .contravariant h => [.sub h]
  | .invariant h h' => [.sub h, .sub h']

@[simp] theorem Roots.npromo_ofV {D : DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx}
    {p : Variance} {a b : Value} (h : SubtypeVT D Δ Γ p a b) :
    Roots.npromo (Root.ofV h) = h.npromo := by
  cases h <;> simp [Root.ofV, Roots.npromo, Root.npromo, SubtypeVT.npromo]

/-- `Roots.ofFam`, when each index contributes a *list* of roots. -/
def Roots.ofFamL {D : DeclCtx} {Δ : TyVarCtx} :
    (n : Nat) → ((i : Nat) → i < n → List (Root D Δ)) → List (Root D Δ)
  | 0, _ => []
  | n + 1, f =>
      f n (Nat.lt_succ_self n) ++
        Roots.ofFamL n fun i hi => f i (Nat.lt_succ_of_lt hi)

theorem Roots.npromo_ofFamL {D : DeclCtx} {Δ : TyVarCtx} :
    ∀ (n : Nat) (f : (i : Nat) → i < n → List (Root D Δ)),
      Roots.npromo (Roots.ofFamL n f)
        = sumUpTo n fun i hi => Roots.npromo (f i hi)
  | 0, _ => rfl
  | n + 1, f => by
      simp only [Roots.ofFamL, Roots.npromo_append, sumUpTo,
        Roots.npromo_ofFamL n fun i hi => f i (Nat.lt_succ_of_lt hi)]

/-- Each index's contribution is a sublist of the family's root list. -/
theorem Roots.subset_ofFamL {D : DeclCtx} {Δ : TyVarCtx} :
    ∀ (n : Nat) (f : (i : Nat) → i < n → List (Root D Δ)) (i : Nat) (hi : i < n),
      f i hi ⊆ Roots.ofFamL n f
  | 0, _, _, hi, _, _ => absurd hi (by omega)
  | n + 1, f, i, hi, x, hx => by
      rcases Nat.lt_or_ge i n with h | h
      · simp only [Roots.ofFamL, List.mem_append]
        exact Or.inr (Roots.subset_ofFamL n
          (fun j hj => f j (Nat.lt_succ_of_lt hj)) i h hx)
      · have hin : i = n := by omega
        subst hin
        simp only [Roots.ofFamL, List.mem_append]
        exact Or.inl hx

/-- **The two rules that hold an ADT-unfolding node.**  Splitting one of these is
    what buys a substitution block. -/
def Root.isUnfold {D : DeclCtx} {Δ : TyVarCtx} : Root D Δ → Bool
  | .sub (.consAdt _ _ _ _ _ _ _ _) => true
  | .sub (.adtStruct _ _ _ _ _ _ _ _) => true
  | _ => false

/-- **The premises of a root, as roots.** -/
def Root.children {D : DeclCtx} {Δ : TyVarCtx} : Root D Δ → List (Root D Δ)
  | .sub (.refl _) => []
  | .sub (.shrBorrow _ _ _ _) => []
  | .sub (.mutBorrow _ _ _ hp hc) => [.sub hp, .sub hc]
  | .sub (.mutLoan _ _ _ h) => [.sub h]
  | .sub (.shrLoan _ _ _ h) => [.sub h]
  | .sub (.box _ _ h) => [.sub h]
  | .sub (.tuple (τs := τs) _ _ _ hs) =>
      Roots.ofFam τs.length fun i hi => .sub (hs i hi)
  | .sub (.bot _ _ hf _) => [.forget hf]
  | .sub (.mutBorrowDeadRight _ _ hf _ _) => [.forget hf]
  | .sub (.shrBorrowDeadRight _ _ hf _) => [.forget hf]
  | .sub (.mutLoanDeadLeft _ _ _ h) => [.sub h]
  | .sub (.shrLoanDeadLeft _ _ _ h) => [.sub h]
  | .sub (.mutLoanRight _ _ h hf) => [.sub h, .forget hf]
  | .sub (.mutLoanSame _ _ h) => [.sub h]
  | .sub (.shrLoanRight _ _ h) => [.sub h]
  | .sub (.adt (τs := τs) _ _ _ _ _ hτ) =>
      Roots.ofFamL τs.length fun j hj => Root.ofV (hτ j hj)
  | .sub (.cons (υs := υs) _ _ hadt _ hf) =>
      .sub hadt :: Roots.ofFam υs.length fun k hk => .sub (hf k hk)
  | .sub (.consAdt (υs := υs) _ _ _ hadt _ _ _ hf) =>
      .sub hadt :: Roots.ofFam υs.length fun k hk => .sub (hf k hk)
  | .sub (.adtStruct (τf := τf) _ _ _ _ hadt _ _ hf) =>
      .sub hadt :: Roots.ofFam τf.length fun k hk => .sub (hf k hk)
  | .forget (.var _ _ _) => []
  | .forget (.lit _) => []
  | .forget (.shrBorrow _) => []
  | .forget (.bot _) => []
  | .forget (.box _ hf) => [.forget hf]
  | .forget (.tuple (τs := τs) _ hs) =>
      Roots.ofFam τs.length fun i hi => .forget (hs i hi)
  | .forget (.mutBorrow _ hsub hf) => [.sub hsub, .forget hf]
  | .forget (.mutBorrowEndable _ hsub) => [.sub hsub]
  | .forget (.mutLoan _ hf _) => [.forget hf]
  | .forget (.shrLoan _ hf _) => [.forget hf]
  | .forget (.cons (υs := υs) _ _ _ _ _ hs) =>
      Roots.ofFam υs.length fun k hk => .forget (hs k hk)
  | .forget (.struct (τf := τf) _ _ _ _ _ hs) =>
      Roots.ofFam τf.length fun k hk => .forget (hs k hk)
  | .forget (.adt (τs := τs) (C := C) _ _ _ _ _ _ hs) =>
      Roots.ofFamL τs.length fun j hj =>
        match hc : C.vars[j]? with
        | some (some inside_j) => [.forget (hs j hj inside_j hc)]
        | _ => []

/-- **Splitting a root never raises `comp₁`.**

    Every rule is accounted for exactly, so this is a chain of `rfl`s under the
    two `sumUpTo` bridges — `Forgettable-Adt` included, where the two sides run
    the *same* dependent match on the forget clause and the two `split`s are
    reconciled by injecting the two equations on `C.vars[j]?`. -/
theorem Roots.npromo_children_le {D : DeclCtx} {Δ : TyVarCtx}
    (r : Root D Δ) : Roots.npromo r.children ≤ r.npromo := by
  match r with
  | .sub h =>
      cases h with
      | refl _ => simp [Root.children, Root.npromo, SubtypeT.npromo]
      | shrBorrow _ _ _ _ => simp [Root.children, Root.npromo, SubtypeT.npromo]
      | mutBorrow _ _ _ hp hc =>
          simp [Root.children, Root.npromo, SubtypeT.npromo, Roots.npromo]
      | mutLoan _ _ _ h => simp [Root.children, Root.npromo, SubtypeT.npromo,
          Roots.npromo]
      | shrLoan _ _ _ h => simp [Root.children, Root.npromo, SubtypeT.npromo,
          Roots.npromo]
      | box _ _ h => simp [Root.children, Root.npromo, SubtypeT.npromo,
          Roots.npromo]
      | tuple _ _ _ hs =>
          simp only [Root.children, Root.npromo, SubtypeT.npromo,
            Roots.npromo_ofFam]
          exact Nat.le_of_eq (sumUpTo_congr fun i hi => rfl)
      | bot _ _ hf _ => simp [Root.children, Root.npromo, SubtypeT.npromo,
          Roots.npromo]
      | mutBorrowDeadRight _ _ hf _ _ =>
          simp [Root.children, Root.npromo, SubtypeT.npromo, Roots.npromo]
      | shrBorrowDeadRight _ _ hf _ =>
          simp [Root.children, Root.npromo, SubtypeT.npromo, Roots.npromo]
      | mutLoanDeadLeft _ _ _ h =>
          simp [Root.children, Root.npromo, SubtypeT.npromo, Roots.npromo]
      | shrLoanDeadLeft _ _ _ h =>
          simp [Root.children, Root.npromo, SubtypeT.npromo, Roots.npromo]
      | mutLoanRight _ _ h hf =>
          simp [Root.children, Root.npromo, SubtypeT.npromo, Roots.npromo]
      | mutLoanSame _ _ h =>
          simp [Root.children, Root.npromo, SubtypeT.npromo, Roots.npromo]
      | shrLoanRight _ _ h =>
          simp [Root.children, Root.npromo, SubtypeT.npromo, Roots.npromo]
      | adt _ _ _ _ _ hτ =>
          simp only [Root.children, Root.npromo, SubtypeT.npromo,
            Roots.npromo_ofFamL]
          exact Nat.le_of_eq (sumUpTo_congr fun j hj => Roots.npromo_ofV _)
      | cons _ _ hadt _ hf =>
          simp only [Root.children, Root.npromo, SubtypeT.npromo,
            Roots.npromo_cons, Roots.npromo_ofFam]
          omega
      | consAdt _ _ _ hadt _ _ _ hf =>
          simp only [Root.children, Root.npromo, SubtypeT.npromo,
            Roots.npromo_cons, Roots.npromo_ofFam]
          omega
      | adtStruct _ _ _ _ hadt _ _ hf =>
          simp only [Root.children, Root.npromo, SubtypeT.npromo,
            Roots.npromo_cons, Roots.npromo_ofFam]
          omega
  | .forget h =>
      cases h with
      | var _ _ _ => simp [Root.children, Root.npromo, ForgettableT.npromo]
      | lit _ => simp [Root.children, Root.npromo, ForgettableT.npromo]
      | shrBorrow _ => simp [Root.children, Root.npromo, ForgettableT.npromo]
      | bot _ => simp [Root.children, Root.npromo, ForgettableT.npromo]
      | box _ hf => simp [Root.children, Root.npromo, ForgettableT.npromo,
          Roots.npromo]
      | tuple _ hs =>
          simp only [Root.children, Root.npromo, ForgettableT.npromo,
            Roots.npromo_ofFam]
          exact Nat.le_of_eq (sumUpTo_congr fun i hi => rfl)
      | mutBorrow _ hsub hf =>
          simp [Root.children, Root.npromo, ForgettableT.npromo, Roots.npromo]
      | mutBorrowEndable _ hsub =>
          simp [Root.children, Root.npromo, ForgettableT.npromo, Roots.npromo]
      | mutLoan _ hf _ => simp [Root.children, Root.npromo, ForgettableT.npromo,
          Roots.npromo]
      | shrLoan _ hf _ => simp [Root.children, Root.npromo, ForgettableT.npromo,
          Roots.npromo]
      | @adt _ _ _ _ C _ τs _ _ _ _ _ _ hs =>
          simp only [Root.children, Root.npromo, ForgettableT.npromo,
            Roots.npromo_ofFamL]
          refine Nat.le_of_eq (sumUpTo_congr fun j hj => ?_)
          split
          · split
            · rename_i b heq b' heq'
              have hb : b = b' := by
                have h2 : some (some b) = some (some b') := heq.symm.trans heq'
                injection h2 with h3
                injection h3
              subst hb
              simp only [Roots.npromo_cons, Roots.npromo_nil, Root.npromo,
                Nat.add_zero]
            · simp_all
          · split
            · simp_all
            · simp only [Roots.npromo_nil]
      | cons _ _ _ _ _ hs =>
          simp only [Root.children, Root.npromo, ForgettableT.npromo,
            Roots.npromo_ofFam]
          exact Nat.le_of_eq (sumUpTo_congr fun k hk => rfl)
      | struct _ _ _ _ _ hs =>
          simp only [Root.children, Root.npromo, ForgettableT.npromo,
            Roots.npromo_ofFam]
          exact Nat.le_of_eq (sumUpTo_congr fun k hk => rfl)

/-- **…and strictly lowers it at an ADT-unfolding node.**  This is the whole
    payment mechanism, in one line: the two rules that can turn a comparison of
    ADT *values* into a comparison of declared *field types* are the two that
    contribute to `npromo`, so consuming one buys the substitution block that
    `comp₂` and `comp₃` then pay for.

    §53.4 of `reports/report-main-subtype-trans-height-bound.md` is independent
    evidence that this is the real accounting: a counterexample search over
    42.4 M triples found the composite's height to be a function of the inputs
    and never of the middle, precisely because each unfolding is paid for by a
    `cons` or `adt` layer of the opposite side. -/
theorem Roots.npromo_children_lt {D : DeclCtx} {Δ : TyVarCtx}
    (r : Root D Δ) (hu : r.isUnfold = true) :
    Roots.npromo r.children < r.npromo := by
  match r with
  | .sub h =>
      cases h with
      | consAdt _ _ _ hadt _ _ _ hf =>
          simp only [Root.children, Root.npromo, SubtypeT.npromo,
            Roots.npromo_cons, Roots.npromo_ofFam]
          omega
      | adtStruct _ _ _ _ hadt _ _ hf =>
          simp only [Root.children, Root.npromo, SubtypeT.npromo,
            Roots.npromo_cons, Roots.npromo_ofFam]
          omega
      | _ => exact absurd hu (by simp [Root.isUnfold])
  | .forget _ => exact absurd hu (by simp [Root.isUnfold])

/-! ## The invariant

The charge is a function of the root list alone, so it is total and monotone
whatever that list contains.  What makes it a *bound* on the nodes the state can
still reach is an invariant the construction carries:

> every derivation the chain holds is a descendant of some root.

`Root.Desc` is the descendant relation, generated by `Root.children`; `Roots.Covers`
lifts it to a list.  Both are `Prop`, so they cost the construction nothing at
run time and never appear in the measure. -/

/-- **`s` is a descendant of `r`**: reachable by repeatedly taking premises, or
    by weakening the lifetime context first. -/
inductive Root.Desc {D : DeclCtx} {Δ : TyVarCtx} : Root D Δ → Root D Δ → Prop where
  /-- Every root is its own descendant. -/
  | refl (r : Root D Δ) : Root.Desc r r
  /-- A descendant of a premise is a descendant. -/
  | step {r c s : Root D Δ} (hc : c ∈ r.children) (h : Root.Desc c s) :
      Root.Desc r s
  /-- **Weakening the lifetime context is a descent.**

      Without this the invariant is not closed under the steps that need it:
      `Subtype-MutableLoan-Right` states its premise at `Γ.kill α` and
      `Forgettable-MutableBorrow` states its at `Γ.kill β`, so peeling either
      moves the *rest of the chain* with `GenChain.mono`, replacing every
      derivation it holds by its weakening.  A weakening is not a premise of
      anything, so `step` cannot reach it, and it is not node-free either, so
      `Roots.Covers`'s first disjunct cannot absorb it.

      It costs nothing: weakening rebuilds a derivation constructor for
      constructor and `SubtypeT.npromo_mono` says the charge is *equal*, so
      `Root.npromo_desc_le` still holds. -/
  | monoSub {Γ Γ' : LftCtx} {a b : Value} {h : SubtypeT D Δ Γ a b}
      (hΓ : Ctx.Le Γ Γ') {s : Root D Δ}
      (hd : Root.Desc (Root.sub (h.mono hΓ)) s) : Root.Desc (Root.sub h) s
  /-- The same, for a forgettability root. -/
  | monoForget {Γ Γ' : LftCtx} {ins : Bool} {v : Value}
      {hf : ForgettableT D Δ Γ ins v} (hΓ : Ctx.Le Γ Γ') {s : Root D Δ}
      (hd : Root.Desc (Root.forget (hf.mono hΓ)) s) :
      Root.Desc (Root.forget hf) s

theorem Root.Desc.trans {D : DeclCtx} {Δ : TyVarCtx} {r s t : Root D Δ}
    (h : Root.Desc r s) (h' : Root.Desc s t) : Root.Desc r t := by
  induction h with
  | refl _ => exact h'
  | step hc _ ih => exact .step hc (ih h')
  | monoSub hΓ _ ih => exact .monoSub hΓ (ih h')
  | monoForget hΓ _ ih => exact .monoForget hΓ (ih h')

/-- A root's own count is bounded by the list's. -/
theorem Roots.npromo_le_of_mem {D : DeclCtx} {Δ : TyVarCtx} {r : Root D Δ} :
    ∀ {rs : List (Root D Δ)}, r ∈ rs → r.npromo ≤ Roots.npromo rs
  | _ :: rs, h => by
      rcases List.mem_cons.mp h with h | h
      · subst h; simp only [Roots.npromo_cons]; omega
      · have := Roots.npromo_le_of_mem (rs := rs) h
        simp only [Roots.npromo_cons]; omega

/-- A premise holds no more ADT-unfolding nodes than the rule it came from. -/
theorem Root.npromo_child_le {D : DeclCtx} {Δ : TyVarCtx} {r c : Root D Δ}
    (hc : c ∈ r.children) : c.npromo ≤ r.npromo :=
  Nat.le_trans (Roots.npromo_le_of_mem hc) (Roots.npromo_children_le r)

theorem Root.npromo_desc_le {D : DeclCtx} {Δ : TyVarCtx} {r s : Root D Δ}
    (h : Root.Desc r s) : s.npromo ≤ r.npromo := by
  induction h with
  | refl _ => exact Nat.le_refl _
  | step hc _ ih => exact Nat.le_trans ih (Root.npromo_child_le hc)
  | @monoSub _ _ _ _ h hΓ _ _ ih =>
      have he : (h.mono hΓ).npromo = h.npromo := SubtypeT.npromo_mono h hΓ
      simp only [Root.npromo] at ih ⊢
      omega
  | @monoForget _ _ _ _ hf hΓ _ _ ih =>
      have he : (hf.mono hΓ).npromo = hf.npromo := ForgettableT.npromo_mono hf hΓ
      simp only [Root.npromo] at ih ⊢
      omega

/-- **The list covers `s`.**

    Either `s` holds no ADT-unfolding node at all, or some root has it as a
    descendant.  The first disjunct is not slack: several descents **build a
    fresh derivation** rather than returning a sub-derivation — `SubtypeT.descBox`
    answers `Subtype-Refl` with a *new* `Subtype-Refl` at the smaller type, and
    `SubtypeVT.descAdt` answers it with `SubtypeVT.refl_self`.  Those are not
    descendants of anything, and requiring them to be would make the invariant
    false.  They are harmless because what `comp₁` bounds is the set of
    ADT-unfolding nodes reachable, and a node-free derivation contributes
    nothing to it. -/
def Roots.Covers {D : DeclCtx} {Δ : TyVarCtx} (rs : List (Root D Δ))
    (s : Root D Δ) : Prop :=
  s.npromo = 0 ∨ ∃ r ∈ rs, Root.Desc r s

theorem Roots.Covers.of_mem {D : DeclCtx} {Δ : TyVarCtx} {rs : List (Root D Δ)}
    {r s : Root D Δ} (hr : r ∈ rs) (h : Root.Desc r s) : Roots.Covers rs s :=
  Or.inr ⟨r, hr, h⟩

/-- A derivation with no ADT-unfolding node is covered by anything. -/
theorem Roots.Covers.of_npromo_zero {D : DeclCtx} {Δ : TyVarCtx}
    {rs : List (Root D Δ)} {s : Root D Δ} (h : s.npromo = 0) :
    Roots.Covers rs s := Or.inl h

theorem Roots.Covers.refl {D : DeclCtx} {Δ : TyVarCtx} {rs : List (Root D Δ)}
    {r : Root D Δ} (hr : r ∈ rs) : Roots.Covers rs r :=
  Or.inr ⟨r, hr, .refl r⟩

/-- **Descending keeps a root covered.**  This is why an ordinary descent costs
    nothing: the chain's new content is made of premises of its old content, so
    the *same* root list still covers it and `comp₁` does not move.  The
    ADT-argument descent that refutes the polarity charge
    (`BC.Proofs.SubtypeTWitness.npromoAt_rises`) is an instance. -/
theorem Roots.Covers.child {D : DeclCtx} {Δ : TyVarCtx} {rs : List (Root D Δ)}
    {s c : Root D Δ} (h : Roots.Covers rs s) (hc : c ∈ s.children) :
    Roots.Covers rs c := by
  rcases h with h | ⟨r, hr, hd⟩
  · exact Or.inl (Nat.le_zero.mp (h ▸ Root.npromo_child_le hc))
  · exact Or.inr ⟨r, hr, hd.trans (.step hc (.refl c))⟩

/-- **A node-free variance-indexed premise is covered by anything.**  The shape
    every *freshly built* derivation takes: `Subtype-Refl` at a literal, and the
    premise-free `Subtype-Bot` a `⊥`-headed declared type produces. -/
theorem Roots.covers_ofV_of_npromo_zero {D : DeclCtx} {Δ : TyVarCtx}
    {Γ : LftCtx} {p : Variance} {a b : Value} {h : SubtypeVT D Δ Γ p a b}
    (hz : h.npromo = 0) (rs : List (Root D Δ)) :
    ∀ s ∈ Root.ofV h, Roots.Covers rs s := by
  intro s hs
  refine Roots.Covers.of_npromo_zero (Nat.le_zero.mp ?_)
  have h₁ := Roots.npromo_le_of_mem hs
  rw [Roots.npromo_ofV, hz] at h₁
  exact h₁

/-- Covering survives adding roots. -/
theorem Roots.Covers.mono {D : DeclCtx} {Δ : TyVarCtx} {rs rs' : List (Root D Δ)}
    {s : Root D Δ} (h : Roots.Covers rs s) (hsub : rs ⊆ rs') :
    Roots.Covers rs' s := by
  rcases h with h | ⟨r, hr, hd⟩
  · exact Or.inl h
  · exact Or.inr ⟨r, hsub hr, hd⟩

/-- **Splitting keeps everything below the split covered.**  After a root is
    replaced by its premises, a descendant of one of those premises is still
    covered — which is what block birth needs: the new block's premise family
    descends from the `adt ≤ adt` header, and the header is a child of the
    `Subtype-Adt-Struct` root that was split. -/
theorem Roots.Covers.split {D : DeclCtx} {Δ : TyVarCtx}
    (pre post : List (Root D Δ)) {r c s : Root D Δ}
    (hc : c ∈ r.children) (h : Root.Desc c s) :
    Roots.Covers (pre ++ r.children ++ post) s :=
  Or.inr ⟨c, by simp only [List.mem_append]; exact Or.inl (Or.inr hc), h⟩

/-- …and everything the split did not touch stays covered. -/
theorem Roots.Covers.split_other {D : DeclCtx} {Δ : TyVarCtx}
    {pre post : List (Root D Δ)} {r s : Root D Δ}
    (h : Roots.Covers (pre ++ post) s) :
    Roots.Covers (pre ++ r.children ++ post) s := by
  refine h.mono ?_
  intro x hx
  simp only [List.mem_append] at hx ⊢
  rcases hx with hx | hx
  · exact Or.inl (Or.inl hx)
  · exact Or.inr hx

/-! ## What a chain holds

The invariant is stated against `Gen.roots`: the derivations an element actually
carries.  A `declSub` element carries **none** — its justification lives in
`Prop`, which is exactly why creating one mid-construction is free (§26). -/

/-- The derivations an element holds, as roots. -/
noncomputable def Gen.roots {D : DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx}
    {p : Variance} {a b : Value} : Gen D Δ Γ p a b → List (Root D Δ)
  | .base h => Root.ofV h
  | .subst T_d _ _ _ _ _ _ _ _ _ _ _ ps =>
      Roots.ofFamL T_d.typeVars.length fun i hi => Root.ofV (ps i hi)
  | .declSub _ _ _ _ _ _ _ _ _ _ _ _ _ => []
  | .flip g => g.roots
  | .both g g' => g.roots ++ g'.roots

/-- The derivations a chain holds. -/
noncomputable def GenChain.roots {D : DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx}
    {p : Variance} {a b : Value} : GenChain D Δ Γ p a b → List (Root D Δ)
  | .single g => g.roots
  | .cons g c => g.roots ++ c.roots

/-- **The invariant.**  Every derivation the chain holds is covered. -/
def GenChain.Rooted {D : DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx} {p : Variance}
    {a b : Value} (c : GenChain D Δ Γ p a b) (rs : List (Root D Δ)) : Prop :=
  ∀ s ∈ c.roots, Roots.Covers rs s

theorem GenChain.Rooted.cons {D : DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx}
    {p : Variance} {a b c : Value} {g : Gen D Δ Γ p a b}
    {t : GenChain D Δ Γ p b c} {rs : List (Root D Δ)}
    (hg : ∀ s ∈ g.roots, Roots.Covers rs s) (ht : t.Rooted rs) :
    (GenChain.cons g t).Rooted rs := by
  intro s hs
  simp only [GenChain.roots, List.mem_append] at hs
  rcases hs with hs | hs
  · exact hg s hs
  · exact ht s hs

/-- **Covering composes.**  If `s` is covered by `rs'` and every root of `rs'`
    is covered by `rs`, then `s` is covered by `rs`.

    Both disjuncts of `Roots.Covers` are needed: the node-free one is closed
    under descent (`Root.npromo_desc_le`) and the descendant one under
    composition (`Root.Desc.trans`). -/
theorem Roots.Covers.bind {D : DeclCtx} {Δ : TyVarCtx} {rs rs' : List (Root D Δ)}
    {s : Root D Δ} (h : Roots.Covers rs' s)
    (hcov : ∀ r ∈ rs', Roots.Covers rs r) : Roots.Covers rs s := by
  rcases h with h | ⟨r, hr, hd⟩
  · exact Or.inl h
  · rcases hcov r hr with h' | ⟨q, hq, hqd⟩
    · exact Or.inl (Nat.le_zero.mp (h' ▸ Root.npromo_desc_le hd))
    · exact Or.inr ⟨q, hq, hqd.trans hd⟩

/-! ## Splitting *at a descent*

§18.2 of `reports/report-trans-proof-agent.md` posed the split as an independent
operation and found no sound formulation: replacing a root `r` by `r.children`
loses the covering of `r` itself, and another element of the chain may hold it.

In the construction the split never happens on its own — it happens **at the same
time as a descent**.  After a descent everything the new state holds is a *child*
of something the old state held, hence a **strict** descendant of `r`; nothing
the new state holds can *be* `r`.  That is the whole difference, and it is what
makes `Roots.Covers.split_child` below true.

The `mono` constructors of `Root.Desc` are the only real work.  `SubtypeT.mono`
and `ForgettableT.mono` rebuild constructor for constructor, so the children of a
weakened node are the weakenings of its children — but **not always at the same
`Ctx.Le`**: `Subtype-MutableLoan-Right` weakens its subtyping premise at
`hΓ.kill _`, and so does `Forgettable-MutableBorrow`.  `Root.Desc.monoSub` takes
the weakening as a parameter, so both go through, but the two cases have to be
read off `mono` rather than assumed. -/

/-- Membership in an indexed family's root list, inverted. -/
theorem Roots.mem_ofFam_inv {D : DeclCtx} {Δ : TyVarCtx} :
    ∀ (n : Nat) (f : (i : Nat) → i < n → Root D Δ) {x : Root D Δ},
      x ∈ Roots.ofFam n f → ∃ i, ∃ hi : i < n, x = f i hi
  | 0, _, _, hx => absurd hx (by simp [Roots.ofFam])
  | n + 1, f, x, hx => by
      simp only [Roots.ofFam, List.mem_cons] at hx
      rcases hx with hx | hx
      · exact ⟨n, Nat.lt_succ_self n, hx⟩
      · obtain ⟨i, hi, he⟩ :=
          Roots.mem_ofFam_inv n (fun j hj => f j (Nat.lt_succ_of_lt hj)) hx
        exact ⟨i, Nat.lt_succ_of_lt hi, he⟩

/-- The same for a family contributing a *list* of roots per index. -/
theorem Roots.mem_ofFamL_inv {D : DeclCtx} {Δ : TyVarCtx} :
    ∀ (n : Nat) (f : (i : Nat) → i < n → List (Root D Δ)) {x : Root D Δ},
      x ∈ Roots.ofFamL n f → ∃ i, ∃ hi : i < n, x ∈ f i hi
  | 0, _, _, hx => absurd hx (by simp [Roots.ofFamL])
  | n + 1, f, x, hx => by
      simp only [Roots.ofFamL, List.mem_append] at hx
      rcases hx with hx | hx
      · exact ⟨n, Nat.lt_succ_self n, hx⟩
      · obtain ⟨i, hi, he⟩ :=
          Roots.mem_ofFamL_inv n (fun j hj => f j (Nat.lt_succ_of_lt hj)) hx
        exact ⟨i, Nat.lt_succ_of_lt hi, he⟩

/-- A weakened subtyping derivation is covered by anything covering the original:
    weakening *is* a descent (§3.2). -/
theorem Roots.covers_mono_sub {D : DeclCtx} {Δ : TyVarCtx} {Γ Γ' : LftCtx}
    {rs : List (Root D Δ)} {a b : Value} {h : SubtypeT D Δ Γ a b}
    (hΓ : Ctx.Le Γ Γ') (hm : Root.sub h ∈ rs) :
    Roots.Covers rs (Root.sub (h.mono hΓ)) :=
  Roots.Covers.of_mem hm (Root.Desc.monoSub hΓ (.refl _))

/-- …and the forgettability analogue. -/
theorem Roots.covers_mono_forget {D : DeclCtx} {Δ : TyVarCtx} {Γ Γ' : LftCtx}
    {rs : List (Root D Δ)} {ins : Bool} {v : Value}
    {hf : ForgettableT D Δ Γ ins v} (hΓ : Ctx.Le Γ Γ')
    (hm : Root.forget hf ∈ rs) :
    Roots.Covers rs (Root.forget (hf.mono hΓ)) :=
  Roots.Covers.of_mem hm (Root.Desc.monoForget hΓ (.refl _))

/-- Weakening a variance-indexed premise keeps it covered. -/
theorem Roots.covers_ofV_mono {D : DeclCtx} {Δ : TyVarCtx} {Γ Γ' : LftCtx}
    {p : Variance} {a b : Value} (h : SubtypeVT D Δ Γ p a b) (hΓ : Ctx.Le Γ Γ') :
    ∀ x ∈ Root.ofV (h.mono hΓ), Roots.Covers (Root.ofV h) x := by
  cases h with
  | covariant h₀ =>
      intro x hx
      simp only [SubtypeVT.mono, Root.ofV, List.mem_cons, List.not_mem_nil,
        or_false] at hx
      subst hx
      exact Roots.covers_mono_sub hΓ (by simp [Root.ofV])
  | contravariant h₀ =>
      intro x hx
      simp only [SubtypeVT.mono, Root.ofV, List.mem_cons, List.not_mem_nil,
        or_false] at hx
      subst hx
      exact Roots.covers_mono_sub hΓ (by simp [Root.ofV])
  | invariant h₀ h₁ =>
      intro x hx
      simp only [SubtypeVT.mono, Root.ofV, List.mem_cons, List.not_mem_nil,
        or_false] at hx
      rcases hx with hx | hx
      · subst hx
        exact Roots.covers_mono_sub hΓ (by simp [Root.ofV])
      · subst hx
        exact Roots.covers_mono_sub hΓ (by simp [Root.ofV])

/-- **The children of a weakened node are covered by the node's children.**
    `SubtypeT.mono` rebuilds constructor for constructor, so each child of the
    weakening is the weakening of the corresponding child. -/
theorem Root.children_mono_sub {D : DeclCtx} {Δ : TyVarCtx} {Γ Γ' : LftCtx}
    {a b : Value} (h : SubtypeT D Δ Γ a b) (hΓ : Ctx.Le Γ Γ') :
    ∀ x ∈ (Root.sub (h.mono hΓ)).children,
      Roots.Covers (Root.sub h).children x := by
  cases h with
  | refl _ => intro x hx; simp [SubtypeT.mono, Root.children] at hx
  | shrBorrow _ _ _ _ => intro x hx; simp [SubtypeT.mono, Root.children] at hx
  | mutBorrow _ _ _ hp hc =>
      intro x hx
      simp only [SubtypeT.mono, Root.children, List.mem_cons, List.not_mem_nil,
        or_false] at hx
      rcases hx with hx | hx
      · subst hx
        exact Roots.covers_mono_sub hΓ (by simp [Root.children])
      · subst hx
        exact Roots.covers_mono_sub hΓ (by simp [Root.children])
  | mutLoan _ _ _ h₂ =>
      intro x hx
      simp only [SubtypeT.mono, Root.children, List.mem_cons, List.not_mem_nil,
        or_false] at hx
      subst hx
      exact Roots.covers_mono_sub hΓ (by simp [Root.children])
  | shrLoan _ _ _ h₂ =>
      intro x hx
      simp only [SubtypeT.mono, Root.children, List.mem_cons, List.not_mem_nil,
        or_false] at hx
      subst hx
      exact Roots.covers_mono_sub hΓ (by simp [Root.children])
  | box _ _ h₂ =>
      intro x hx
      simp only [SubtypeT.mono, Root.children, List.mem_cons, List.not_mem_nil,
        or_false] at hx
      subst hx
      exact Roots.covers_mono_sub hΓ (by simp [Root.children])
  | mutLoanDeadLeft _ _ _ h₂ =>
      intro x hx
      simp only [SubtypeT.mono, Root.children, List.mem_cons, List.not_mem_nil,
        or_false] at hx
      subst hx
      exact Roots.covers_mono_sub hΓ (by simp [Root.children])
  | shrLoanDeadLeft _ _ _ h₂ =>
      intro x hx
      simp only [SubtypeT.mono, Root.children, List.mem_cons, List.not_mem_nil,
        or_false] at hx
      subst hx
      exact Roots.covers_mono_sub hΓ (by simp [Root.children])
  | mutLoanSame _ _ h₂ =>
      intro x hx
      simp only [SubtypeT.mono, Root.children, List.mem_cons, List.not_mem_nil,
        or_false] at hx
      subst hx
      exact Roots.covers_mono_sub hΓ (by simp [Root.children])
  | shrLoanRight _ _ h₂ =>
      intro x hx
      simp only [SubtypeT.mono, Root.children, List.mem_cons, List.not_mem_nil,
        or_false] at hx
      subst hx
      exact Roots.covers_mono_sub hΓ (by simp [Root.children])
  | bot _ _ hf _ =>
      intro x hx
      simp only [SubtypeT.mono, Root.children, List.mem_cons, List.not_mem_nil,
        or_false] at hx
      subst hx
      exact Roots.covers_mono_forget hΓ (by simp [Root.children])
  | mutBorrowDeadRight _ _ hf _ _ =>
      intro x hx
      simp only [SubtypeT.mono, Root.children, List.mem_cons, List.not_mem_nil,
        or_false] at hx
      subst hx
      exact Roots.covers_mono_forget hΓ (by simp [Root.children])
  | shrBorrowDeadRight _ _ hf _ =>
      intro x hx
      simp only [SubtypeT.mono, Root.children, List.mem_cons, List.not_mem_nil,
        or_false] at hx
      subst hx
      exact Roots.covers_mono_forget hΓ (by simp [Root.children])
  | mutLoanRight _ _ h₂ hf =>
      intro x hx
      simp only [SubtypeT.mono, Root.children, List.mem_cons, List.not_mem_nil,
        or_false] at hx
      rcases hx with hx | hx
      · subst hx
        exact Roots.covers_mono_sub (hΓ.kill _) (by simp [Root.children])
      · subst hx
        exact Roots.covers_mono_forget hΓ (by simp [Root.children])
  | tuple _ _ _ hs =>
      intro x hx
      simp only [SubtypeT.mono, Root.children] at hx
      obtain ⟨i, hi, he⟩ := Roots.mem_ofFam_inv _ _ hx
      subst he
      refine Roots.covers_mono_sub hΓ ?_
      simp only [Root.children]
      exact Roots.mem_ofFam _ _ i hi
  | adt _ _ _ _ _ hτ =>
      intro x hx
      simp only [SubtypeT.mono, Root.children] at hx
      obtain ⟨j, hj, hxj⟩ := Roots.mem_ofFamL_inv _ _ hx
      refine (Roots.covers_ofV_mono (hτ j hj) hΓ x hxj).mono ?_
      intro y hy
      simp only [Root.children]
      exact Roots.subset_ofFamL _ _ j hj hy
  | cons _ _ hadt _ hf =>
      intro x hx
      simp only [SubtypeT.mono, Root.children, List.mem_cons] at hx
      rcases hx with hx | hx
      · subst hx
        exact Roots.covers_mono_sub hΓ (by simp [Root.children])
      · obtain ⟨k, hk, he⟩ := Roots.mem_ofFam_inv _ _ hx
        subst he
        refine Roots.covers_mono_sub hΓ ?_
        simp only [Root.children, List.mem_cons]
        exact Or.inr (Roots.mem_ofFam _ _ k hk)
  | consAdt _ _ _ hadt _ _ _ hf =>
      intro x hx
      simp only [SubtypeT.mono, Root.children, List.mem_cons] at hx
      rcases hx with hx | hx
      · subst hx
        exact Roots.covers_mono_sub hΓ (by simp [Root.children])
      · obtain ⟨k, hk, he⟩ := Roots.mem_ofFam_inv _ _ hx
        subst he
        refine Roots.covers_mono_sub hΓ ?_
        simp only [Root.children, List.mem_cons]
        exact Or.inr (Roots.mem_ofFam _ _ k hk)
  | adtStruct _ _ _ _ hadt _ _ hf =>
      intro x hx
      simp only [SubtypeT.mono, Root.children, List.mem_cons] at hx
      rcases hx with hx | hx
      · subst hx
        exact Roots.covers_mono_sub hΓ (by simp [Root.children])
      · obtain ⟨k, hk, he⟩ := Roots.mem_ofFam_inv _ _ hx
        subst he
        refine Roots.covers_mono_sub hΓ ?_
        simp only [Root.children, List.mem_cons]
        exact Or.inr (Roots.mem_ofFam _ _ k hk)

/-- The forgettability half of `Root.children_mono_sub`. -/
theorem Root.children_mono_forget {D : DeclCtx} {Δ : TyVarCtx} {Γ Γ' : LftCtx}
    {ins : Bool} {v : Value} (hf : ForgettableT D Δ Γ ins v)
    (hΓ : Ctx.Le Γ Γ') :
    ∀ x ∈ (Root.forget (hf.mono hΓ)).children,
      Roots.Covers (Root.forget hf).children x := by
  cases hf with
  | var _ _ _ => intro x hx; simp [ForgettableT.mono, Root.children] at hx
  | lit _ => intro x hx; simp [ForgettableT.mono, Root.children] at hx
  | shrBorrow _ => intro x hx; simp [ForgettableT.mono, Root.children] at hx
  | bot _ => intro x hx; simp [ForgettableT.mono, Root.children] at hx
  | box _ hf₂ =>
      intro x hx
      simp only [ForgettableT.mono, Root.children, List.mem_cons,
        List.not_mem_nil, or_false] at hx
      subst hx
      exact Roots.covers_mono_forget hΓ (by simp [Root.children])
  | mutLoan _ hf₂ _ =>
      intro x hx
      simp only [ForgettableT.mono, Root.children, List.mem_cons,
        List.not_mem_nil, or_false] at hx
      subst hx
      exact Roots.covers_mono_forget hΓ (by simp [Root.children])
  | shrLoan _ hf₂ _ =>
      intro x hx
      simp only [ForgettableT.mono, Root.children, List.mem_cons,
        List.not_mem_nil, or_false] at hx
      subst hx
      exact Roots.covers_mono_forget hΓ (by simp [Root.children])
  | mutBorrowEndable _ hsub =>
      intro x hx
      simp only [ForgettableT.mono, Root.children, List.mem_cons,
        List.not_mem_nil, or_false] at hx
      subst hx
      exact Roots.covers_mono_sub hΓ (by simp [Root.children])
  | mutBorrow _ hsub hf₂ =>
      intro x hx
      simp only [ForgettableT.mono, Root.children, List.mem_cons,
        List.not_mem_nil, or_false] at hx
      rcases hx with hx | hx
      · subst hx
        exact Roots.covers_mono_sub (hΓ.kill _) (by simp [Root.children])
      · subst hx
        exact Roots.covers_mono_forget hΓ (by simp [Root.children])
  | tuple _ hs =>
      intro x hx
      simp only [ForgettableT.mono, Root.children] at hx
      obtain ⟨i, hi, he⟩ := Roots.mem_ofFam_inv _ _ hx
      subst he
      refine Roots.covers_mono_forget hΓ ?_
      simp only [Root.children]
      exact Roots.mem_ofFam _ _ i hi
  | cons _ _ _ _ _ hs =>
      intro x hx
      simp only [ForgettableT.mono, Root.children] at hx
      obtain ⟨k, hk, he⟩ := Roots.mem_ofFam_inv _ _ hx
      subst he
      refine Roots.covers_mono_forget hΓ ?_
      simp only [Root.children]
      exact Roots.mem_ofFam _ _ k hk
  | struct _ _ _ _ _ hs =>
      intro x hx
      simp only [ForgettableT.mono, Root.children] at hx
      obtain ⟨k, hk, he⟩ := Roots.mem_ofFam_inv _ _ hx
      subst he
      refine Roots.covers_mono_forget hΓ ?_
      simp only [Root.children]
      exact Roots.mem_ofFam _ _ k hk
  | adt _ _ _ _ _ _ hs =>
      intro x hx
      simp only [ForgettableT.mono, Root.children] at hx
      obtain ⟨j, hj, hxj⟩ := Roots.mem_ofFamL_inv _ _ hx
      refine Roots.Covers.mono ?_ (Roots.subset_ofFamL _ _ j hj)
      split
      · rename_i b' heq'
        split at hxj
        · rename_i b heq
          have hb : b' = b := by
            have h2 : some (some b') = some (some b) := heq'.symm.trans heq
            injection h2 with h3
            injection h3
          subst hb
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hxj
          subst hxj
          exact Roots.covers_mono_forget hΓ (by simp)
        · simp at hxj
      · split at hxj
        · simp_all
        · simp at hxj

/-- **Splitting a root at a descent.**  If `s` is covered by `pre ++ r :: post`
    and `c` is a *child* of `s`, then `c` is covered by `pre ++ r.children ++
    post` — the split list.

    This is what `Roots.Covers.split` / `.split_other` were missing: the split is
    sound *because* it is performed at a descent, so everything the new state
    holds is a strict descendant of `r` and nothing it holds can be `r`. -/
theorem Roots.Covers.split_child {D : DeclCtx} {Δ : TyVarCtx}
    (pre post : List (Root D Δ)) {r : Root D Δ} :
    ∀ {s : Root D Δ}, Root.Desc r s → ∀ {c : Root D Δ}, c ∈ s.children →
      Roots.Covers (pre ++ r.children ++ post) c := by
  intro s hd
  induction hd with
  | refl q =>
      intro c hc
      refine Roots.Covers.refl ?_
      simp only [List.mem_append]
      exact Or.inl (Or.inr hc)
  | @step q q' t hq _ _ =>
      intro c hc
      refine Roots.Covers.of_mem ?_ ((by assumption : Root.Desc q' t).trans
        (.step hc (.refl c)))
      simp only [List.mem_append]
      exact Or.inl (Or.inr hq)
  | @monoSub _ _ _ _ h₀ hΓ _ _ ih =>
      intro c hc
      refine (ih hc).bind ?_
      intro y hy
      simp only [List.mem_append] at hy
      rcases hy with hy | hy
      · rcases hy with hy | hy
        · exact Roots.Covers.refl (by simp only [List.mem_append]; exact Or.inl (Or.inl hy))
        · refine (Root.children_mono_sub h₀ hΓ y hy).mono ?_
          intro z hz
          simp only [List.mem_append]
          exact Or.inl (Or.inr hz)
      · exact Roots.Covers.refl (by simp only [List.mem_append]; exact Or.inr hy)
  | @monoForget _ _ _ _ hf hΓ _ _ ih =>
      intro c hc
      refine (ih hc).bind ?_
      intro y hy
      simp only [List.mem_append] at hy
      rcases hy with hy | hy
      · rcases hy with hy | hy
        · exact Roots.Covers.refl (by simp only [List.mem_append]; exact Or.inl (Or.inl hy))
        · refine (Root.children_mono_forget hf hΓ y hy).mono ?_
          intro z hz
          simp only [List.mem_append]
          exact Or.inl (Or.inr hz)
      · exact Roots.Covers.refl (by simp only [List.mem_append]; exact Or.inr hy)

/-! ## Splitting *every* root at once

`Roots.Covers.split_child` splits one root, named by a decomposition
`pre ++ r :: post`.  The construction never knows *which* root covers a given
derivation — `Roots.Covers` is an existential — so the operation it can actually
perform is the **simultaneous** one: replace every root by its premises.

`Roots.splitAll` is that operation, and it is sound at a descent for exactly the
reason `split_child` is: whichever root `r` covered the old derivation, the
decomposition of the list at `r` turns `splitAll` into
`splitAll pre ++ r.children ++ splitAll post`, which is `split_child`'s list. -/

/-- **Replace every root by its premises.** -/
def Roots.splitAll {D : DeclCtx} {Δ : TyVarCtx} (rs : List (Root D Δ)) :
    List (Root D Δ) := rs.flatMap Root.children

@[simp] theorem Roots.splitAll_nil {D : DeclCtx} {Δ : TyVarCtx} :
    Roots.splitAll ([] : List (Root D Δ)) = [] := rfl

@[simp] theorem Roots.splitAll_cons {D : DeclCtx} {Δ : TyVarCtx}
    (r : Root D Δ) (rs : List (Root D Δ)) :
    Roots.splitAll (r :: rs) = r.children ++ Roots.splitAll rs := rfl

theorem Roots.splitAll_append {D : DeclCtx} {Δ : TyVarCtx}
    (rs ss : List (Root D Δ)) :
    Roots.splitAll (rs ++ ss) = Roots.splitAll rs ++ Roots.splitAll ss := by
  simp only [Roots.splitAll, List.flatMap_append]

/-- **Splitting every root never raises `comp₁`** — `Roots.npromo_children_le`,
    summed. -/
theorem Roots.npromo_splitAll_le {D : DeclCtx} {Δ : TyVarCtx} :
    ∀ rs : List (Root D Δ), Roots.npromo (Roots.splitAll rs) ≤ Roots.npromo rs
  | [] => Nat.le_refl _
  | r :: rs => by
      have h₁ := Roots.npromo_children_le r
      have h₂ := Roots.npromo_splitAll_le rs
      simp only [Roots.splitAll_cons, Roots.npromo_append, Roots.npromo_cons]
      omega

/-- **…and it lowers it strictly as soon as one root is an ADT-unfolding node.**
    This is the transition the whole measure exists for, in the only form the
    construction can actually perform it. -/
theorem Roots.npromo_splitAll_lt {D : DeclCtx} {Δ : TyVarCtx} :
    ∀ {rs : List (Root D Δ)}, (∃ r ∈ rs, r.isUnfold = true) →
      Roots.npromo (Roots.splitAll rs) < Roots.npromo rs
  | [], h => by rcases h with ⟨_, hr, _⟩; exact absurd hr (by simp)
  | r :: rs, h => by
      have hle := Roots.npromo_splitAll_le rs
      have hcle := Roots.npromo_children_le r
      rcases h with ⟨q, hq, hu⟩
      simp only [Roots.splitAll_cons, Roots.npromo_append, Roots.npromo_cons]
      rcases List.mem_cons.mp hq with hq' | hq'
      · subst hq'
        have := Roots.npromo_children_lt q hu
        omega
      · have := Roots.npromo_splitAll_lt (rs := rs) ⟨q, hq', hu⟩
        omega

/-- **The simultaneous split is sound at a descent.**

    `Roots.Covers.split_child` needs the covering root named; this is the form
    the construction can use, where it is not.  Everything the new state holds is
    a *child* of something the old state held, so the split list still covers it
    — the same argument as `split_child`, applied at whichever root the
    existential produced. -/
theorem Roots.Covers.split_all {D : DeclCtx} {Δ : TyVarCtx}
    {rs : List (Root D Δ)} {s c : Root D Δ} (h : Roots.Covers rs s)
    (hc : c ∈ s.children) : Roots.Covers (Roots.splitAll rs) c := by
  rcases h with h | ⟨r, hr, hd⟩
  · exact Or.inl (Nat.le_zero.mp (h ▸ Root.npromo_child_le hc))
  · obtain ⟨pre, post, hsplit⟩ := List.append_of_mem hr
    subst hsplit
    have := Roots.Covers.split_child (Roots.splitAll pre) (Roots.splitAll post)
      hd hc
    simpa only [Roots.splitAll_append, Roots.splitAll_cons,
      List.append_assoc] using this

/-- Covering composes along the chain, which is what a normalisation *loop*
    needs: each iteration is covered by the previous state. -/
theorem GenChain.covers_trans {D : DeclCtx} {Δ : TyVarCtx} {Γ Γ' Γ'' : LftCtx}
    {p p' p'' : Variance} {a b a' b' a'' b'' : Value}
    {c'' : GenChain D Δ Γ'' p'' a'' b''} {c' : GenChain D Δ Γ' p' a' b'}
    {c : GenChain D Δ Γ p a b}
    (h : ∀ s ∈ c''.roots, Roots.Covers c'.roots s)
    (h' : ∀ s ∈ c'.roots, Roots.Covers c.roots s) :
    ∀ s ∈ c''.roots, Roots.Covers c.roots s :=
  fun s hs => (h s hs).bind h'

/-- **Covering is componentwise on a `cons`.**  The shape every chain-level
    descent and normalisation step reduces to. -/
theorem GenChain.covers_cons {D : DeclCtx} {Δ : TyVarCtx} {Γ Γ' : LftCtx}
    {p p' : Variance} {a m b a' m' b' : Value} {g : Gen D Δ Γ p a m}
    {c : GenChain D Δ Γ p m b} {g' : Gen D Δ Γ' p' a' m'}
    {c' : GenChain D Δ Γ' p' m' b'}
    (hg : ∀ s ∈ g'.roots, Roots.Covers g.roots s)
    (hc : ∀ s ∈ c'.roots, Roots.Covers c.roots s) :
    ∀ s ∈ (GenChain.cons g' c').roots,
      Roots.Covers (GenChain.cons g c).roots s := by
  intro s hs
  simp only [GenChain.roots, List.mem_append] at hs
  rcases hs with hs | hs
  · refine (hg s hs).mono ?_
    intro x hx
    simp only [GenChain.roots, List.mem_append]
    exact Or.inl hx
  · refine (hc s hs).mono ?_
    intro x hx
    simp only [GenChain.roots, List.mem_append]
    exact Or.inr hx

/-- Everything a chain holds is covered by its own roots. -/
theorem GenChain.covers_self {D : DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx}
    {p : Variance} {a b : Value} (c : GenChain D Δ Γ p a b) :
    ∀ s ∈ c.roots, Roots.Covers c.roots s :=
  fun _ hs => Roots.Covers.refl hs

/-- Everything an element holds is covered by its own roots. -/
theorem Gen.covers_self {D : DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx}
    {p : Variance} {a b : Value} (g : Gen D Δ Γ p a b) :
    ∀ s ∈ g.roots, Roots.Covers g.roots s :=
  fun _ hs => Roots.Covers.refl hs

/-- **Dropping an element keeps everything covered**: the survivors' roots are a
    sublist.  This is what `GenChain.dropReflCons` needs. -/
theorem GenChain.covers_of_subset {D : DeclCtx} {Δ : TyVarCtx} {Γ Γ' : LftCtx}
    {p p' : Variance} {a b a' b' : Value} {c' : GenChain D Δ Γ' p' a' b'}
    {c : GenChain D Δ Γ p a b} (h : c'.roots ⊆ c.roots) :
    ∀ s ∈ c'.roots, Roots.Covers c.roots s :=
  fun _ hs => Roots.Covers.refl (h hs)

/-- The invariant survives adding roots, so a split never invalidates it for the
    part of the chain that did not move. -/
theorem GenChain.Rooted.mono {D : DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx}
    {p : Variance} {a b : Value} {c : GenChain D Δ Γ p a b}
    {rs rs' : List (Root D Δ)} (h : c.Rooted rs) (hsub : rs ⊆ rs') :
    c.Rooted rs' :=
  fun s hs => (h s hs).mono hsub

/-! ## The state, and why `BC.Proofs.Transitivity.Step` does not have to change

`comp₁` is no longer a function of the chain — it reads the root list.  That
looks like it invalidates every `Descends` postcondition in
`BC.Proofs.Transitivity.Step` (3 964 lines of them), but it does not, and the reason
is the point of the encoding:

> **an ordinary descent does not touch the root list at all** (`Roots.Covers.child`),

so `comp₁` is not merely non-increasing across a descent, it is *the same
number*.  The old postconditions carry `comp₁ ≤ comp₁` as their first clause;
under the new reading that clause is `Nat.le_refl`, and the `comp₂`/`comp₃`
clauses — which is all the descents ever really proved — are unchanged.
`Descends.reroot` is that observation, and it is the whole migration. -/

/-- **A chain together with the roots that cover it.** -/
structure RootedChain (D : DeclCtx) (Δ : TyVarCtx) (Γ : LftCtx) (p : Variance)
    (a b : Value) : Type where
  /-- The chain proper. -/
  chain : GenChain D Δ Γ p a b
  /-- Roots for everything it holds. -/
  roots : List (Root D Δ)
  /-- …and the proof that they do cover it. -/
  rooted : chain.Rooted roots

/-- **Any chain is its own state.**  Taking the chain's own derivations as roots
    always satisfies the invariant; for the *initial* state that list is exactly
    the two input derivations (`RootedChain.measure_ofPair`), which is what makes
    `comp₁` start where §55 says it does. -/
noncomputable def RootedChain.ofChain {D : DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx}
    {p : Variance} {a b : Value} (c : GenChain D Δ Γ p a b) :
    RootedChain D Δ Γ p a b where
  chain := c
  roots := c.roots
  rooted := c.covers_self

/-- **The measure.**  `comp₁` from the roots, `comp₂` and `comp₃` unchanged. -/
noncomputable def RootedChain.measure {D : DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx}
    {p : Variance} {a b : Value} (s : RootedChain D Δ Γ p a b) :
    Nat × Nat × Nat :=
  (Roots.npromo s.roots, s.chain.decl, s.chain.mass)

/-- **Re-reading a descent against the roots.**  Every `Descends` already proved
    in `BC.Proofs.Transitivity.Step` transfers verbatim, because a descent leaves the
    root list alone and the other two components are literally the same. -/
theorem Descends.reroot {n₀ n₁ d d' m m' : Nat}
    (h : Descends (n₁, d', m') (n₀, d, m)) (k : Nat) :
    Descends (k, d', m') (k, d, m) := by
  simp only [Descends] at h ⊢
  omega

/-- The same for `MLe`, which is what normalisation produces (§47). -/
theorem MLe.reroot {n₀ n₁ d d' m m' : Nat}
    (h : MLe (n₁, d', m') (n₀, d, m)) (k : Nat) : MLe (k, d', m') (k, d, m) := by
  simp only [MLe] at h ⊢
  omega

/-- **Block birth.**  The only step that moves `comp₁`, and it moves it *down*:
    the root list loses an ADT-unfolding node.  `MLt.of_lt₁` then orders the call
    whatever `comp₂` and `comp₃` do — which is exactly the licence block birth
    needs, since it inflates both. -/
theorem RootedChain.measure_lt_of_roots_lt {D : DeclCtx} {Δ : TyVarCtx}
    {Γ : LftCtx} {p : Variance} {a b a' b' : Value}
    {s : RootedChain D Δ Γ p a b} {s' : RootedChain D Δ Γ p a' b'}
    (h : Roots.npromo s'.roots < Roots.npromo s.roots) :
    MLt s'.measure s.measure :=
  MLt.of_lt₁ h

/-! ## The state of `forgetBack`

`forgetBack` transports a `ForgettableT` at a chain's right end backwards along
the chain, so its state is the *pair*, and the roots have to cover both.
`Root.forget` exists for exactly this: a forgettability derivation can hold
ADT-unfolding nodes, through the subtyping derivations at its mutable borrows
(`Forgettable-MutableBorrow`), so it is as much a root as a subtyping derivation
is.

`comp₁` reads the roots, as for `RootedChain`; `comp₂` is the chain's alone (a
`ForgettableT` carries no declared type); `comp₃` is the sum, as the pre-§75
`ForgetState.measure` had it.  ⚠ Both are historical: the `F` phase is ordered by
the four-tuple `(ForgetState.comp₁ c hf, hf.size, c.decl, c.mass)`
(`ForgetRec`, `ForgetBack.lean`), and §78's grading means the two phases are not
ordered by one shared relation and need no `mutual` block. -/

/-- **The state of `forgetBack`.** -/
structure RootedForget (D : DeclCtx) (Δ : TyVarCtx) (Γ : LftCtx) (ins : Bool)
    (a b : Value) : Type where
  /-- The chain proper. -/
  chain : GenChain D Δ Γ .covariant a b
  /-- The forgettability derivation at its right end. -/
  hf : ForgettableT D Δ Γ ins b
  /-- Roots for everything the pair holds. -/
  roots : List (Root D Δ)
  /-- …covering the chain… -/
  rootedChain : chain.Rooted roots
  /-- …and the forgettability derivation. -/
  rootedForget : Roots.Covers roots (Root.forget hf)

/-- **The measure**, in the same shape as `RootedChain.measure`. -/
noncomputable def RootedForget.measure {D : DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx}
    {ins : Bool} {a b : Value} (s : RootedForget D Δ Γ ins a b) :
    Nat × Nat × Nat :=
  (Roots.npromo s.roots, s.chain.decl, s.chain.mass + s.hf.size)

/-- Any chain and any forgettability derivation form a state, by taking
    everything they hold as roots. -/
noncomputable def RootedForget.ofChain {D : DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx}
    {ins : Bool} {a b : Value} (c : GenChain D Δ Γ .covariant a b)
    (hf : ForgettableT D Δ Γ ins b) : RootedForget D Δ Γ ins a b where
  chain := c
  hf := hf
  roots := c.roots ++ [Root.forget hf]
  rootedChain := fun _ hs => Roots.Covers.refl (List.mem_append_left _ hs)
  rootedForget := Roots.Covers.refl (by simp)

/-- **Taking a descent on the forgettability state.**  Both halves move, the
    roots do not. -/
noncomputable def RootedForget.descend {D : DeclCtx} {Δ : TyVarCtx}
    {Γ Γ' : LftCtx} {ins ins' : Bool} {a b a' b' : Value}
    (s : RootedForget D Δ Γ ins a b) (c' : GenChain D Δ Γ' .covariant a' b')
    (hf' : ForgettableT D Δ Γ' ins' b') (hc : c'.Rooted s.roots)
    (hff : Roots.Covers s.roots (Root.forget hf')) :
    RootedForget D Δ Γ' ins' a' b' where
  chain := c'
  hf := hf'
  roots := s.roots
  rootedChain := hc
  rootedForget := hff

/-- **`compose` calling `forgetBack`** — `Subtype-Bot`'s premise.  The chain state
    is reused unchanged; only the forgettability derivation has to be covered. -/
noncomputable def RootedChain.toForget {D : DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx}
    {ins : Bool} {a b : Value} (s : RootedChain D Δ Γ .covariant a b)
    (hf : ForgettableT D Δ Γ ins b)
    (h : Roots.Covers s.roots (Root.forget hf)) : RootedForget D Δ Γ ins a b :=
  ⟨s.chain, hf, s.roots, s.rooted, h⟩

/-- **`forgetBack` calling `compose`** — the `fmutBorrow` sandwich, which builds a
    chain and composes it. -/
noncomputable def RootedForget.toChain {D : DeclCtx} {Δ : TyVarCtx}
    {Γ Γ' : LftCtx} {ins : Bool} {p' : Variance} {a b a' b' : Value}
    (s : RootedForget D Δ Γ ins a b) (c' : GenChain D Δ Γ' p' a' b')
    (hc : c'.Rooted s.roots) : RootedChain D Δ Γ' p' a' b' :=
  ⟨c', s.roots, hc⟩

/-! ## The initial state

`Subtype.trans` is handed two derivations.  They are the roots: everything the
construction ever holds is a sub-derivation of one of them, which is the informal
statement `BC.Proofs.SubtypeTMeasure` makes about `npromo` and the formal content
of `GenChain.Rooted`. -/

/-- **The two input derivations are roots for the chain they form.** -/
theorem GenChain.rooted_pair {D : DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx}
    {a b c : Value} (h₀ : SubtypeT D Δ Γ a b) (h₁ : SubtypeT D Δ Γ b c) :
    (GenChain.cons (Gen.base (.covariant h₀))
        (GenChain.single (Gen.base (.covariant h₁)))).Rooted
      [Root.sub h₀, Root.sub h₁] := by
  intro s hs
  simp only [GenChain.roots, Gen.roots, Root.ofV,
    List.nil_append, List.cons_append, List.mem_cons, List.not_mem_nil,
    or_false] at hs
  rcases hs with hs | hs <;> subst hs
  · exact Roots.Covers.refl (by simp)
  · exact Roots.Covers.refl (by simp)

/-- The initial state of the construction. -/
noncomputable def RootedChain.ofPair {D : DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx}
    {a b c : Value} (h₀ : SubtypeT D Δ Γ a b) (h₁ : SubtypeT D Δ Γ b c) :
    RootedChain D Δ Γ .covariant a c where
  chain := .cons (.base (.covariant h₀)) (.single (.base (.covariant h₁)))
  roots := [Root.sub h₀, Root.sub h₁]
  rooted := GenChain.rooted_pair h₀ h₁

/-- **`comp₁` starts at exactly the two inputs' node count** — no more, and in
    particular nothing the construction does can add to it. -/
theorem RootedChain.measure_ofPair {D : DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx}
    {a b c : Value} (h₀ : SubtypeT D Δ Γ a b) (h₁ : SubtypeT D Δ Γ b c) :
    (RootedChain.ofPair h₀ h₁).measure.1 = h₀.npromo + h₁.npromo := by
  simp only [RootedChain.ofPair, RootedChain.measure, Roots.npromo,
    Root.npromo]
  omega

end BorrowCheck.BC
