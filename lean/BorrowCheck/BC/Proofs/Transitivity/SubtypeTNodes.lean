/-
  BorrowCheck.BC.Proofs.Transitivity.SubtypeTNodes — context-free identity for
  the ADT-unfolding nodes of a derivation.

  The termination measure of `Subtype.trans` wants its first component to be the
  *number of distinct ADT-unfolding nodes* the state can still reach: a **set**,
  not a sum.  A sum cannot work — the `Subtype-MutableBorrow` sandwich puts one
  derivation into two chain positions, so the accounting must tolerate
  duplication, while the ADT field descent consumes a node exactly, so the
  accounting must be exact.  A union does both.

  The obstruction to writing that union in Lean is *node identity*.  A node is a
  `.consAdt` or `.adtStruct` sub-derivation, and derivations are indexed by the
  lifetime context `Γ`; the construction weakens contexts all the time, via
  `SubtypeT.mono`.  Comparing derivations directly would therefore make `h` and
  `h.mono hΓ` two different nodes, which is wrong — a weakened copy of a node is
  the *same* node — and repairing that needs an injectivity lemma for `mono`.

  This module makes identity context-free instead.  `DerivSkel` is a plain,
  non-indexed inductive recording only the rule tag, the endpoint values and the
  children; `SubtypeT.skel` sends a derivation to its skeleton, forgetting `Γ`
  and every `Prop` premise.  Then `(h.mono hΓ).skel = h.skel` holds by a
  structural induction with one clause per constructor, and the node *set* is
  invariant under weakening.

  Contents:
  * `DerivSkel` and its `DecidableEq` (`Classical.decEq`, hence `noncomputable`);
  * `listUpTo`, the `List`-valued analogue of `sumUpTo`;
  * `SubtypeT.skel` / `SubtypeVT.skel` / `ForgettableT.skel`;
  * `SubtypeT.nodes` and friends, and `nodes_length`: they collect exactly the
    nodes `SubtypeT.npromo` counts;
  * `SubtypeT.nodes_mono` and friends: **the gate lemma**;
  * `DerivSkel.card` and the monotone / strictly-monotone cardinality lemmas.
-/
import BorrowCheck.BC.Proofs.Transitivity.SubtypeTMeasure
/- `List.card_toFinset`, `Finset.card_le_card` and `Finset.card_lt_card` are what
   turn a `List.dedup` length into a set cardinality; they are not reachable
   through the imports above. -/
import Mathlib.Data.Finset.Card

namespace BorrowCheck.BC

/-! ## Derivation skeletons

A skeleton is what is left of a derivation once the contexts and the `Prop`
premises are erased: the rule that was applied, the judgement's value indices,
and the skeletons of the sub-derivations.  It is deliberately **not** indexed —
that is what makes `h` and `h.mono hΓ` have the same skeleton. -/

/-- The rule tags of `SubtypeT`, one per constructor. -/
inductive SubTag where
  | refl | mutBorrow | shrBorrow | mutLoan | shrLoan | box | tuple | bot
  | mutBorrowDeadRight | shrBorrowDeadRight | mutLoanDeadLeft | shrLoanDeadLeft
  | mutLoanRight | mutLoanSame | shrLoanRight | adt | cons | consAdt | adtStruct
  deriving DecidableEq, Inhabited

/-- The rule tags of `SubtypeVT`, one per constructor. -/
inductive SubVTag where
  | covariant | contravariant | invariant
  deriving DecidableEq, Inhabited

/-- The rule tags of `ForgettableT`, one per constructor. -/
inductive ForgTag where
  | var | box | tuple | lit | mutBorrow | mutBorrowEndable | shrBorrow
  | mutLoan | shrLoan | adt | cons | struct | bot
  deriving DecidableEq, Inhabited

/-- The two rules that unfold an ADT declaration, and are therefore what
    `SubtypeT.npromo` counts. -/
def SubTag.isUnfold : SubTag → Bool
  | .consAdt => true
  | .adtStruct => true
  | _ => false

/-- The skeleton of a derivation: its rule tag, the value indices of the
    judgement it proves, and the skeletons of its sub-derivations, left to
    right.

    Nothing here mentions a lifetime context or a proof, so weakening a
    derivation does not change its skeleton (`SubtypeT.skel_mono`). -/
inductive DerivSkel where
  /-- A `SubtypeT` node: tag, **birth stamp**, left value, right value, children.
      The stamp is `0` at every rule but the two ADT-unfolding ones, where it is
      the `Nat` the derivation carries. -/
  | sub : SubTag → Nat → Value → Value → List DerivSkel → DerivSkel
  /-- A `SubtypeVT` node: tag, variance, left value, right value, children. -/
  | subV : SubVTag → Variance → Value → Value → List DerivSkel → DerivSkel
  /-- A `ForgettableT` node: tag, the `inside` flag, the value, children. -/
  | forg : ForgTag → Bool → Value → List DerivSkel → DerivSkel
  /-- The placeholder for an absent premise.  `Forgettable-Adt` has a premise
      family that exists only at the indices where the declaration's forget
      clause has an entry; the other positions get this. -/
  | missing : DerivSkel
  deriving Inhabited

/-- `Value` derives only `Inhabited`, and it is a core definition this module
    does not own, so equality of skeletons is decided classically.  Nothing
    downstream needs to run: the whole construction exists to prove a `Prop`. -/
noncomputable instance : DecidableEq DerivSkel := Classical.decEq _

/-! ## Families

`SubtypeT`'s indexed premises are functions `∀ i, i < n → …`, and `npromo`
folds them with `sumUpTo`.  `listUpTo` is the `List`-valued analogue: the same
iteration, collecting instead of adding.  The order is the one `sumUpTo` uses —
index `n`, then `n-1`, … — which is deterministic and is all the construction
needs. -/

/-- `listUpTo n f`: the list of `f i` over `i < n`, from `n - 1` down to `0`. -/
def listUpTo {α : Type} : (n : Nat) → ((i : Nat) → i < n → α) → List α
  | 0, _ => []
  | n + 1, f =>
      f n (Nat.lt_succ_self n) :: listUpTo n fun i hi => f i (Nat.lt_succ_of_lt hi)

theorem listUpTo_congr {α : Type} : ∀ {n : Nat} {f g : (i : Nat) → i < n → α},
    (∀ i (hi : i < n), f i hi = g i hi) → listUpTo n f = listUpTo n g := by
  intro n
  induction n with
  | zero => intro _ _ _; rfl
  | succ n ih =>
      intro f g h
      simp only [listUpTo, h n (Nat.lt_succ_self n),
        ih (f := fun i hi => f i (Nat.lt_succ_of_lt hi))
           (g := fun i hi => g i (Nat.lt_succ_of_lt hi))
          fun i hi => h i (Nat.lt_succ_of_lt hi)]

/-- The lengths of the concatenation of a family of lists add up to the
    `sumUpTo` of their lengths.  This is what turns `nodes_length` into
    `npromo`'s own recursion. -/
theorem length_flatten_listUpTo {α : Type} :
    ∀ {n : Nat} (f : (i : Nat) → i < n → List α),
      (listUpTo n f).flatten.length = sumUpTo n fun i hi => (f i hi).length := by
  intro n
  induction n with
  | zero => intro _; rfl
  | succ n ih =>
      intro f
      simp only [listUpTo, sumUpTo, List.flatten_cons, List.length_append,
        ih fun i hi => f i (Nat.lt_succ_of_lt hi)]

theorem map_listUpTo {α β : Type} (g : α → β) :
    ∀ {n : Nat} (f : (i : Nat) → i < n → α),
      (listUpTo n f).map g = listUpTo n fun i hi => g (f i hi) := by
  intro n
  induction n with
  | zero => intro _; rfl
  | succ n ih =>
      intro f
      simp only [listUpTo, List.map_cons, ih fun i hi => f i (Nat.lt_succ_of_lt hi)]

/-- **A single component's list occurs contiguously and in order inside the
    family's flattening.**  The `listUpTo` counterpart of `sublist_flatMapUpTo`,
    which is the shape every *premise family* of a skeleton takes: `skel` lists a
    family as `listUpTo`, and `DerivSkel.nodes` maps and flattens it. -/
theorem sublist_flatten_listUpTo {α : Type} :
    ∀ {n : Nat} (f : (i : Nat) → i < n → List α) (i : Nat) (hi : i < n),
      (f i hi).Sublist (listUpTo n f).flatten := by
  intro n
  induction n with
  | zero => intro _ i hi; exact absurd hi (by omega)
  | succ n ih =>
      intro f i hi
      simp only [listUpTo, List.flatten_cons]
      rcases Nat.lt_succ_iff_lt_or_eq.mp hi with hlt | heq
      · exact List.Sublist.trans (ih (fun j hj => f j (Nat.lt_succ_of_lt hj)) i hlt)
          (List.sublist_append_right _ _)
      · subst heq
        exact List.sublist_append_left _ _

/-! ## The skeleton of a derivation

One arm per constructor, in the order the constructors are declared.  The
children are listed left to right; premises that are not derivations of the
three judgements — equalities, `LftGe`, `LftLe`, `LftDead`, `Compat`,
`SharedSubtype`, `AdtLftForgettable`, `TyVarForget` — contribute nothing, since
they are proofs and cannot be part of a context-free node identity. -/

mutual

/-- The skeleton of a `SubtypeT` derivation. -/
def SubtypeT.skel {D : DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx} {a b : Value} :
    SubtypeT D Δ Γ a b → DerivSkel
  | .refl _ => .sub .refl 0 a b []
  | .mutBorrow _ _ _ hp hc => .sub .mutBorrow 0 a b [hp.skel, hc.skel]
  | .shrBorrow _ _ _ _ => .sub .shrBorrow 0 a b []
  | .mutLoan _ _ _ h => .sub .mutLoan 0 a b [h.skel]
  | .shrLoan _ _ _ h => .sub .shrLoan 0 a b [h.skel]
  | .box _ _ h => .sub .box 0 a b [h.skel]
  | .tuple (τs := τs) _ _ _ hs =>
      .sub .tuple 0 a b (listUpTo τs.length fun i hi => (hs i hi).skel)
  | .bot _ _ hf _ => .sub .bot 0 a b [hf.skel]
  | .mutBorrowDeadRight _ _ hf _ _ => .sub .mutBorrowDeadRight 0 a b [hf.skel]
  | .shrBorrowDeadRight _ _ hf _ => .sub .shrBorrowDeadRight 0 a b [hf.skel]
  | .mutLoanDeadLeft _ _ _ h => .sub .mutLoanDeadLeft 0 a b [h.skel]
  | .shrLoanDeadLeft _ _ _ h => .sub .shrLoanDeadLeft 0 a b [h.skel]
  | .mutLoanRight _ _ h hf => .sub .mutLoanRight 0 a b [h.skel, hf.skel]
  | .mutLoanSame _ _ h => .sub .mutLoanSame 0 a b [h.skel]
  | .shrLoanRight _ _ h => .sub .shrLoanRight 0 a b [h.skel]
  | .adt (τs := τs) _ _ _ _ _ hτ =>
      .sub .adt 0 a b (listUpTo τs.length fun j hj => (hτ j hj).skel)
  | .cons (υs := υs) _ _ hadt _ hf =>
      .sub .cons 0 a b (hadt.skel :: listUpTo υs.length fun k hk => (hf k hk).skel)
  | .consAdt (υs := υs) s _ _ hadt _ _ _ hf =>
      .sub .consAdt s a b (hadt.skel :: listUpTo υs.length fun k hk => (hf k hk).skel)
  | .adtStruct (τf := τf) s _ _ _ hadt _ _ hf =>
      .sub .adtStruct s a b (hadt.skel :: listUpTo τf.length fun k hk => (hf k hk).skel)

/-- The skeleton of a `SubtypeVT` derivation. -/
def SubtypeVT.skel {D : DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx} {p : Variance}
    {a b : Value} : SubtypeVT D Δ Γ p a b → DerivSkel
  | .covariant h => .subV .covariant p a b [h.skel]
  | .contravariant h => .subV .contravariant p a b [h.skel]
  | .invariant h h' => .subV .invariant p a b [h.skel, h'.skel]

/-- The skeleton of a `ForgettableT` derivation. -/
def ForgettableT.skel {D : DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx} {inside : Bool}
    {v : Value} : ForgettableT D Δ Γ inside v → DerivSkel
  | .var _ _ _ => .forg .var inside v []
  | .box _ hf => .forg .box inside v [hf.skel]
  | .tuple (τs := τs) _ hs =>
      .forg .tuple inside v (listUpTo τs.length fun i hi => (hs i hi).skel)
  | .lit _ => .forg .lit inside v []
  | .mutBorrow _ hsub hf => .forg .mutBorrow inside v [hsub.skel, hf.skel]
  | .mutBorrowEndable _ hsub => .forg .mutBorrowEndable inside v [hsub.skel]
  | .shrBorrow _ => .forg .shrBorrow inside v []
  | .mutLoan _ hf _ => .forg .mutLoan inside v [hf.skel]
  | .shrLoan _ hf _ => .forg .shrLoan inside v [hf.skel]
  | .adt (τs := τs) (C := C) _ _ _ _ _ _ hs =>
      .forg .adt inside v
        (listUpTo τs.length fun j hj =>
          match hc : C.vars[j]? with
          | some (some inside_j) => (hs j hj inside_j hc).skel
          | _ => .missing)
  | .cons (υs := υs) _ _ _ _ _ hs =>
      .forg .cons inside v (listUpTo υs.length fun k hk => (hs k hk).skel)
  | .struct (τf := τf) _ _ _ _ _ hs =>
      .forg .struct inside v (listUpTo τf.length fun k hk => (hs k hk).skel)
  | .bot _ => .forg .bot inside v []

end

/-! ## The unfolding nodes

`DerivSkel.nodes s` lists the sub-skeletons of `s` that are ADT-unfolding nodes
— tagged `consAdt` or `adtStruct` — with multiplicity and in a deterministic
order: a node contributes itself first, then its children's nodes, left to
right.  `SubtypeT.nodes` is then `nodes ∘ skel`, which makes the gate lemma
`nodes_mono` a corollary of `skel_mono` rather than a second 35-case
induction. -/

/-- The ADT-unfolding sub-skeletons of a skeleton, with multiplicity. -/
def DerivSkel.nodes : DerivSkel → List DerivSkel
  | .sub t s a b cs =>
      (if t.isUnfold then [DerivSkel.sub t s a b cs] else []) ++
        (cs.map DerivSkel.nodes).flatten
  | .subV _ _ _ _ cs => (cs.map DerivSkel.nodes).flatten
  | .forg _ _ _ cs => (cs.map DerivSkel.nodes).flatten
  | .missing => []

/-- The ADT-unfolding nodes syntactically inside a `SubtypeT` derivation. -/
def SubtypeT.nodes {D : DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx} {a b : Value}
    (h : SubtypeT D Δ Γ a b) : List DerivSkel := h.skel.nodes

/-- The ADT-unfolding nodes syntactically inside a `SubtypeVT` derivation. -/
def SubtypeVT.nodes {D : DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx} {p : Variance}
    {a b : Value} (h : SubtypeVT D Δ Γ p a b) : List DerivSkel := h.skel.nodes

/-- The ADT-unfolding nodes syntactically inside a `ForgettableT` derivation. -/
def ForgettableT.nodes {D : DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx} {inside : Bool}
    {v : Value} (h : ForgettableT D Δ Γ inside v) : List DerivSkel := h.skel.nodes

/-! ## Agreement with `npromo`

`nodes` collects exactly the nodes `npromo` counts.  Everything is phrased on
`skel` — `SubtypeT.nodes` is `DerivSkel.nodes ∘ SubtypeT.skel` by definition, so
the induction hypotheses match syntactically. -/

/-- One-step equation for `DerivSkel.nodes` at a rule that is not an
    ADT unfolding. -/
theorem DerivSkel.nodes_ordinary (t : SubTag) (ht : t.isUnfold = false)
    (s : Nat) (a b : Value) (cs : List DerivSkel) :
    (DerivSkel.sub t s a b cs).nodes = (cs.map DerivSkel.nodes).flatten := by
  simp only [DerivSkel.nodes, ht, Bool.false_eq_true, if_false, List.nil_append]

/-- One-step equation for `DerivSkel.nodes` at an ADT-unfolding rule: the node
    contributes itself first, then its children's nodes. -/
theorem DerivSkel.nodes_unfold (t : SubTag) (ht : t.isUnfold = true)
    (s : Nat) (a b : Value) (cs : List DerivSkel) :
    (DerivSkel.sub t s a b cs).nodes =
      DerivSkel.sub t s a b cs :: (cs.map DerivSkel.nodes).flatten := by
  simp only [DerivSkel.nodes, ht, if_true, List.cons_append, List.nil_append]

/-- The nodes of an indexed premise family, counted. -/
theorem length_flatten_map_nodes_listUpTo :
    ∀ {n : Nat} (f : (i : Nat) → i < n → DerivSkel),
      ((listUpTo n f).map DerivSkel.nodes).flatten.length =
        sumUpTo n fun i hi => (f i hi).nodes.length := by
  intro n f
  rw [map_listUpTo]
  exact length_flatten_listUpTo _

/-! ## `SubtypeT` / `SubtypeVT` node equalities

These leaf equalities are stated here — upstream of `Step/*` — so that the
normalisation helpers (`Gen.handOutVar`/`litRefl`/`botTrivial`) can carry a
`nodes` bound as a field, discharged where the derivation is still syntactically
`of_le`/`refl_self`/`botV`. -/

/-- `Subtype-Refl` holds no ADT-unfolding node. -/
theorem SubtypeT.nodes_refl {D : DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx}
    {v₀ τ : Value} (h : v₀ = τ) :
    (SubtypeT.refl (D := D) (Δ := Δ) (Γ := Γ) h).nodes = [] := by
  simp only [SubtypeT.nodes, SubtypeT.skel, DerivSkel.nodes_ordinary .refl rfl,
    List.map_nil, List.flatten_nil]

/-- The three `SubtypeVT` constructors hold exactly their premises' nodes. -/
theorem SubtypeVT.nodes_covariant {D : DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx}
    {τ τ' : Value} (h : SubtypeT D Δ Γ τ τ') :
    (SubtypeVT.covariant h).nodes = h.nodes := by
  simp only [SubtypeVT.nodes, SubtypeVT.skel, SubtypeT.nodes, DerivSkel.nodes,
    List.map_cons, List.map_nil, List.flatten_cons, List.flatten_nil,
    List.append_nil]

theorem SubtypeVT.nodes_contravariant {D : DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx}
    {τ τ' : Value} (h : SubtypeT D Δ Γ τ' τ) :
    (SubtypeVT.contravariant h).nodes = h.nodes := by
  simp only [SubtypeVT.nodes, SubtypeVT.skel, SubtypeT.nodes, DerivSkel.nodes,
    List.map_cons, List.map_nil, List.flatten_cons, List.flatten_nil,
    List.append_nil]

theorem SubtypeVT.nodes_invariant {D : DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx}
    {τ τ' : Value} (h : SubtypeT D Δ Γ τ τ') (h' : SubtypeT D Δ Γ τ' τ) :
    (SubtypeVT.invariant h h').nodes = h.nodes ++ h'.nodes := by
  simp only [SubtypeVT.nodes, SubtypeVT.skel, SubtypeT.nodes, DerivSkel.nodes,
    List.map_cons, List.map_nil, List.flatten_cons, List.flatten_nil,
    List.append_nil]

/-- `SubtypeVT.refl_self` holds no ADT-unfolding node. -/
theorem SubtypeVT.nodes_refl_self {D : DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx}
    {v : Variance} {τ : Value} :
    (SubtypeVT.refl_self : SubtypeVT D Δ Γ v τ τ).nodes = [] := by
  cases v with
  | covariant =>
      show (SubtypeVT.covariant (SubtypeT.refl rfl)).nodes = []
      rw [SubtypeVT.nodes_covariant, SubtypeT.nodes_refl]
  | contravariant =>
      show (SubtypeVT.contravariant (SubtypeT.refl rfl)).nodes = []
      rw [SubtypeVT.nodes_contravariant, SubtypeT.nodes_refl]
  | invariant =>
      show (SubtypeVT.invariant (SubtypeT.refl rfl) (SubtypeT.refl rfl)).nodes = []
      simp only [SubtypeVT.nodes_invariant, SubtypeT.nodes_refl, List.append_nil]

/-- Choosing one polarity of a comparison drops nodes — as a `Sublist`, so the
    surviving occurrences keep their order and multiplicity. -/
theorem SubtypeVT.of_le_nodes_subset {D : DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx}
    {p q : Variance} {τ τ' : Value} (hpq : p ≤ q) (h : SubtypeVT D Δ Γ q τ τ') :
    (SubtypeVT.of_le hpq h).nodes.Sublist h.nodes := by
  match q, h with
  | .invariant, .invariant h₀ h₁ =>
      rw [SubtypeVT.nodes_invariant]
      show (SubtypeVT.of_both h₀ h₁).nodes.Sublist _
      cases p with
      | covariant =>
          show (SubtypeVT.covariant h₀).nodes.Sublist _
          rw [SubtypeVT.nodes_covariant]
          exact List.sublist_append_left _ _
      | contravariant =>
          show (SubtypeVT.contravariant h₁).nodes.Sublist _
          rw [SubtypeVT.nodes_contravariant]
          exact List.sublist_append_right _ _
      | invariant =>
          show (SubtypeVT.invariant h₀ h₁).nodes.Sublist _
          rw [SubtypeVT.nodes_invariant]
  | .covariant, h =>
      have hp : p = .covariant := hpq
      subst hp
      exact List.Sublist.refl _
  | .contravariant, h =>
      have hp : p = .contravariant := hpq
      subst hp
      exact List.Sublist.refl _

/-- A `ForgettableT` derivation of `⊥` holds no ADT-unfolding node. -/
theorem ForgettableT.nodes_bot_self {D : DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx}
    {inside : Bool} {v τ_b : Value} (h : v = .bot τ_b) :
    (ForgettableT.bot h : ForgettableT D Δ Γ inside v).nodes = [] := by
  simp only [ForgettableT.nodes, ForgettableT.skel, DerivSkel.nodes,
    List.map_nil, List.flatten_nil]

/-- `Subtype-Bot` holds exactly the nodes of its forgettability premise. -/
theorem SubtypeT.nodes_bot {D : DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx}
    {v₀ v₁ τ τ_b : Value} (h₀ : v₀ = τ) (h₁ : v₁ = .bot τ_b)
    (hf : ForgettableT D Δ Γ false τ) (hc : Compat D τ_b τ) :
    (SubtypeT.bot h₀ h₁ hf hc).nodes = hf.nodes := by
  simp only [SubtypeT.nodes, SubtypeT.skel, ForgettableT.nodes,
    DerivSkel.nodes_ordinary .bot rfl,
    List.map_cons, List.map_nil, List.flatten_cons, List.flatten_nil,
    List.append_nil]

/-- `SubtypeVT.botV` holds no ADT-unfolding node — both endpoints are `⊥`, which
    is forgettable outright and premise-free. -/
theorem SubtypeVT.nodes_botV {D : DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx}
    {p : Variance} {a b : Value} (hc : Compat D a b) :
    (SubtypeVT.botV (Δ := Δ) (Γ := Γ) (p := p) hc).nodes = [] := by
  simp only [SubtypeVT.botV]
  cases p with
  | covariant =>
      show (SubtypeVT.covariant (SubtypeT.bot rfl rfl (.bot rfl) _)).nodes = []
      rw [SubtypeVT.nodes_covariant, SubtypeT.nodes_bot,
        ForgettableT.nodes_bot_self rfl]
  | contravariant =>
      show (SubtypeVT.contravariant (SubtypeT.bot rfl rfl (.bot rfl) _)).nodes = []
      rw [SubtypeVT.nodes_contravariant, SubtypeT.nodes_bot,
        ForgettableT.nodes_bot_self rfl]
  | invariant =>
      show (SubtypeVT.invariant (SubtypeT.bot rfl rfl (.bot rfl) _)
        (SubtypeT.bot rfl rfl (.bot rfl) _)).nodes = []
      rw [SubtypeVT.nodes_invariant, SubtypeT.nodes_bot, SubtypeT.nodes_bot,
        ForgettableT.nodes_bot_self rfl, ForgettableT.nodes_bot_self rfl,
        List.nil_append]

mutual

/-- The skeletons `SubtypeT.nodes` collects are exactly the nodes
    `SubtypeT.npromo` counts. -/
theorem SubtypeT.length_nodes_skel {D : DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx}
    {a b : Value} : ∀ h : SubtypeT D Δ Γ a b, h.skel.nodes.length = h.npromo
  | .refl _ => by
      simp only [SubtypeT.skel, SubtypeT.npromo,
        DerivSkel.nodes_ordinary .refl rfl, List.map_nil, List.flatten_nil,
        List.length_nil]
  | .mutBorrow _ _ _ hp hc => by
      simp only [SubtypeT.skel, SubtypeT.npromo,
        DerivSkel.nodes_ordinary .mutBorrow rfl, List.map_cons, List.map_nil,
        List.flatten_cons, List.flatten_nil, List.append_nil, List.length_append,
        hp.length_nodes_skel, hc.length_nodes_skel]
  | .shrBorrow _ _ _ _ => by
      simp only [SubtypeT.skel, SubtypeT.npromo,
        DerivSkel.nodes_ordinary .shrBorrow rfl, List.map_nil, List.flatten_nil,
        List.length_nil]
  | .mutLoan _ _ _ h => by
      simp only [SubtypeT.skel, SubtypeT.npromo,
        DerivSkel.nodes_ordinary .mutLoan rfl, List.map_cons, List.map_nil,
        List.flatten_cons, List.flatten_nil, List.append_nil,
        h.length_nodes_skel]
  | .shrLoan _ _ _ h => by
      simp only [SubtypeT.skel, SubtypeT.npromo,
        DerivSkel.nodes_ordinary .shrLoan rfl, List.map_cons, List.map_nil,
        List.flatten_cons, List.flatten_nil, List.append_nil,
        h.length_nodes_skel]
  | .box _ _ h => by
      simp only [SubtypeT.skel, SubtypeT.npromo,
        DerivSkel.nodes_ordinary .box rfl, List.map_cons, List.map_nil,
        List.flatten_cons, List.flatten_nil, List.append_nil,
        h.length_nodes_skel]
  | .tuple _ _ _ hs => by
      simp only [SubtypeT.skel, SubtypeT.npromo,
        DerivSkel.nodes_ordinary .tuple rfl, length_flatten_map_nodes_listUpTo]
      exact sumUpTo_congr fun i hi => (hs i hi).length_nodes_skel
  | .bot _ _ hf _ => by
      simp only [SubtypeT.skel, SubtypeT.npromo,
        DerivSkel.nodes_ordinary .bot rfl, List.map_cons, List.map_nil,
        List.flatten_cons, List.flatten_nil, List.append_nil,
        hf.length_nodes_skel]
  | .mutBorrowDeadRight _ _ hf _ _ => by
      simp only [SubtypeT.skel, SubtypeT.npromo,
        DerivSkel.nodes_ordinary .mutBorrowDeadRight rfl, List.map_cons,
        List.map_nil, List.flatten_cons, List.flatten_nil, List.append_nil,
        hf.length_nodes_skel]
  | .shrBorrowDeadRight _ _ hf _ => by
      simp only [SubtypeT.skel, SubtypeT.npromo,
        DerivSkel.nodes_ordinary .shrBorrowDeadRight rfl, List.map_cons,
        List.map_nil, List.flatten_cons, List.flatten_nil, List.append_nil,
        hf.length_nodes_skel]
  | .mutLoanDeadLeft _ _ _ h => by
      simp only [SubtypeT.skel, SubtypeT.npromo,
        DerivSkel.nodes_ordinary .mutLoanDeadLeft rfl, List.map_cons,
        List.map_nil, List.flatten_cons, List.flatten_nil, List.append_nil,
        h.length_nodes_skel]
  | .shrLoanDeadLeft _ _ _ h => by
      simp only [SubtypeT.skel, SubtypeT.npromo,
        DerivSkel.nodes_ordinary .shrLoanDeadLeft rfl, List.map_cons,
        List.map_nil, List.flatten_cons, List.flatten_nil, List.append_nil,
        h.length_nodes_skel]
  | .mutLoanRight _ _ h hf => by
      simp only [SubtypeT.skel, SubtypeT.npromo,
        DerivSkel.nodes_ordinary .mutLoanRight rfl, List.map_cons, List.map_nil,
        List.flatten_cons, List.flatten_nil, List.append_nil, List.length_append,
        h.length_nodes_skel, hf.length_nodes_skel]
  | .mutLoanSame _ _ h => by
      simp only [SubtypeT.skel, SubtypeT.npromo,
        DerivSkel.nodes_ordinary .mutLoanSame rfl, List.map_cons, List.map_nil,
        List.flatten_cons, List.flatten_nil, List.append_nil,
        h.length_nodes_skel]
  | .shrLoanRight _ _ h => by
      simp only [SubtypeT.skel, SubtypeT.npromo,
        DerivSkel.nodes_ordinary .shrLoanRight rfl, List.map_cons, List.map_nil,
        List.flatten_cons, List.flatten_nil, List.append_nil,
        h.length_nodes_skel]
  | .adt _ _ _ _ _ hτ => by
      simp only [SubtypeT.skel, SubtypeT.npromo,
        DerivSkel.nodes_ordinary .adt rfl, length_flatten_map_nodes_listUpTo]
      exact sumUpTo_congr fun j hj => (hτ j hj).length_nodes_skel
  | .cons _ _ hadt _ hf => by
      simp only [SubtypeT.skel, SubtypeT.npromo,
        DerivSkel.nodes_ordinary .cons rfl, List.map_cons, List.flatten_cons,
        List.length_append, length_flatten_map_nodes_listUpTo,
        hadt.length_nodes_skel,
        sumUpTo_congr fun k hk => (hf k hk).length_nodes_skel]
  | .consAdt _ _ _ hadt _ _ _ hf => by
      simp only [SubtypeT.skel, SubtypeT.npromo,
        DerivSkel.nodes_unfold .consAdt rfl, List.map_cons, List.flatten_cons,
        List.length_cons, List.length_append, length_flatten_map_nodes_listUpTo,
        hadt.length_nodes_skel,
        sumUpTo_congr fun k hk => (hf k hk).length_nodes_skel]
      omega
  | .adtStruct _ _ _ _ hadt _ _ hf => by
      simp only [SubtypeT.skel, SubtypeT.npromo,
        DerivSkel.nodes_unfold .adtStruct rfl, List.map_cons, List.flatten_cons,
        List.length_cons, List.length_append, length_flatten_map_nodes_listUpTo,
        hadt.length_nodes_skel,
        sumUpTo_congr fun k hk => (hf k hk).length_nodes_skel]
      omega

/-- The skeletons `SubtypeVT.nodes` collects are exactly the nodes
    `SubtypeVT.npromo` counts. -/
theorem SubtypeVT.length_nodes_skel {D : DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx}
    {p : Variance} {a b : Value} :
    ∀ h : SubtypeVT D Δ Γ p a b, h.skel.nodes.length = h.npromo
  | .covariant h => by
      simp only [SubtypeVT.skel, SubtypeVT.npromo, DerivSkel.nodes,
        List.map_cons, List.map_nil, List.flatten_cons, List.flatten_nil,
        List.append_nil, h.length_nodes_skel]
  | .contravariant h => by
      simp only [SubtypeVT.skel, SubtypeVT.npromo, DerivSkel.nodes,
        List.map_cons, List.map_nil, List.flatten_cons, List.flatten_nil,
        List.append_nil, h.length_nodes_skel]
  | .invariant h h' => by
      simp only [SubtypeVT.skel, SubtypeVT.npromo, DerivSkel.nodes,
        List.map_cons, List.map_nil, List.flatten_cons, List.flatten_nil,
        List.append_nil, List.length_append, h.length_nodes_skel,
        h'.length_nodes_skel]

/-- The skeletons `ForgettableT.nodes` collects are exactly the nodes
    `ForgettableT.npromo` counts. -/
theorem ForgettableT.length_nodes_skel {D : DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx}
    {inside : Bool} {v : Value} :
    ∀ h : ForgettableT D Δ Γ inside v, h.skel.nodes.length = h.npromo
  | .var _ _ _ => by
      simp only [ForgettableT.skel, ForgettableT.npromo, DerivSkel.nodes,
        List.map_nil, List.flatten_nil, List.length_nil]
  | .box _ hf => by
      simp only [ForgettableT.skel, ForgettableT.npromo, DerivSkel.nodes,
        List.map_cons, List.map_nil, List.flatten_cons, List.flatten_nil,
        List.append_nil, hf.length_nodes_skel]
  | .tuple _ hs => by
      simp only [ForgettableT.skel, ForgettableT.npromo, DerivSkel.nodes,
        length_flatten_map_nodes_listUpTo]
      exact sumUpTo_congr fun i hi => (hs i hi).length_nodes_skel
  | .lit _ => by
      simp only [ForgettableT.skel, ForgettableT.npromo, DerivSkel.nodes,
        List.map_nil, List.flatten_nil, List.length_nil]
  | .mutBorrow _ hsub hf => by
      simp only [ForgettableT.skel, ForgettableT.npromo, DerivSkel.nodes,
        List.map_cons, List.map_nil, List.flatten_cons, List.flatten_nil,
        List.append_nil, List.length_append, hsub.length_nodes_skel,
        hf.length_nodes_skel]
  | .mutBorrowEndable _ hsub => by
      simp only [ForgettableT.skel, ForgettableT.npromo, DerivSkel.nodes,
        List.map_cons, List.map_nil, List.flatten_cons, List.flatten_nil,
        List.append_nil, hsub.length_nodes_skel]
  | .shrBorrow _ => by
      simp only [ForgettableT.skel, ForgettableT.npromo, DerivSkel.nodes,
        List.map_nil, List.flatten_nil, List.length_nil]
  | .mutLoan _ hf _ => by
      simp only [ForgettableT.skel, ForgettableT.npromo, DerivSkel.nodes,
        List.map_cons, List.map_nil, List.flatten_cons, List.flatten_nil,
        List.append_nil, hf.length_nodes_skel]
  | .shrLoan _ hf _ => by
      simp only [ForgettableT.skel, ForgettableT.npromo, DerivSkel.nodes,
        List.map_cons, List.map_nil, List.flatten_cons, List.flatten_nil,
        List.append_nil, hf.length_nodes_skel]
  | .adt _ _ _ _ _ _ hs => by
      simp only [ForgettableT.skel, ForgettableT.npromo, DerivSkel.nodes,
        length_flatten_map_nodes_listUpTo]
      refine sumUpTo_congr fun j hj => ?_
      /- Two *different* matchers here — one from `skel`, one from `npromo` —
         so a single `split` leaves the other one standing. -/
      split
      case _ ins_j hc =>
        split
        case _ ins_j' hc' =>
          have hins : ins_j = ins_j' := by
            rw [hc] at hc'
            simpa using hc'
          subst hins
          exact (hs j hj ins_j hc).length_nodes_skel
        case _ hno => exact absurd hc (hno ins_j)
      case _ hno =>
        split
        case _ ins_j' hc' => exact absurd hc' (hno ins_j')
        case _ => simp only [DerivSkel.nodes, List.length_nil]
  | .cons _ _ _ _ _ hs => by
      simp only [ForgettableT.skel, ForgettableT.npromo, DerivSkel.nodes,
        length_flatten_map_nodes_listUpTo]
      exact sumUpTo_congr fun k hk => (hs k hk).length_nodes_skel
  | .struct _ _ _ _ _ hs => by
      simp only [ForgettableT.skel, ForgettableT.npromo, DerivSkel.nodes,
        length_flatten_map_nodes_listUpTo]
      exact sumUpTo_congr fun k hk => (hs k hk).length_nodes_skel
  | .bot _ => by
      simp only [ForgettableT.skel, ForgettableT.npromo, DerivSkel.nodes,
        List.map_nil, List.flatten_nil, List.length_nil]

end

/-- `SubtypeT.nodes` collects exactly the ADT-unfolding nodes that
    `SubtypeT.npromo` counts. -/
theorem SubtypeT.nodes_length {D : DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx}
    {a b : Value} (h : SubtypeT D Δ Γ a b) : h.nodes.length = h.npromo :=
  h.length_nodes_skel

/-- `SubtypeVT.nodes` collects exactly the ADT-unfolding nodes that
    `SubtypeVT.npromo` counts. -/
theorem SubtypeVT.nodes_length {D : DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx}
    {p : Variance} {a b : Value} (h : SubtypeVT D Δ Γ p a b) :
    h.nodes.length = h.npromo :=
  h.length_nodes_skel

/-- `ForgettableT.nodes` collects exactly the ADT-unfolding nodes that
    `ForgettableT.npromo` counts. -/
theorem ForgettableT.nodes_length {D : DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx}
    {inside : Bool} {v : Value} (h : ForgettableT D Δ Γ inside v) :
    h.nodes.length = h.npromo :=
  h.length_nodes_skel

/-! ## The gate lemma: skeletons are invariant under context weakening

`mono` rebuilds a derivation constructor for constructor, changing only the
lifetime context and the context-level side proofs.  A skeleton records neither,
so it does not move.  This is what makes the node *set* — and hence a
cardinality-valued `comp₁` — invariant under `GenChain.mono`.

⚠ `mono` is **not uniform**: `SubtypeT.mono`'s `.mutLoanRight` weakens its
subtyping premise at `hΓ.kill _`, and `ForgettableT.mono`'s `.mutBorrow` does the
same.  The statements below quantify over `Γ'` *and* `hΓ` after the implicit
binders, exactly as `height_mono` does, so the induction hypothesis is available
at the killed context too. -/

mutual

/-- Context weakening preserves the skeleton of a `SubtypeT` derivation. -/
theorem SubtypeT.skel_mono {D : DeclCtx} {Δ : TyVarCtx} {Γ Γ' : LftCtx}
    {a b : Value} :
    ∀ (h : SubtypeT D Δ Γ a b) (hΓ : Ctx.Le Γ Γ'), (h.mono hΓ).skel = h.skel
  | .refl _, _ => rfl
  | .mutBorrow _ _ _ hp hc, hΓ => by
      simp only [SubtypeT.mono, SubtypeT.skel, hp.skel_mono hΓ, hc.skel_mono hΓ]
  | .shrBorrow _ _ _ _, _ => rfl
  | .mutLoan _ _ _ h, hΓ => by
      simp only [SubtypeT.mono, SubtypeT.skel, h.skel_mono hΓ]
  | .shrLoan _ _ _ h, hΓ => by
      simp only [SubtypeT.mono, SubtypeT.skel, h.skel_mono hΓ]
  | .box _ _ h, hΓ => by
      simp only [SubtypeT.mono, SubtypeT.skel, h.skel_mono hΓ]
  | .tuple _ _ _ hs, hΓ => by
      simp only [SubtypeT.mono, SubtypeT.skel,
        listUpTo_congr fun i hi => (hs i hi).skel_mono hΓ]
  | .bot _ _ hf _, hΓ => by
      simp only [SubtypeT.mono, SubtypeT.skel, hf.skel_mono hΓ]
  | .mutBorrowDeadRight _ _ hf _ _, hΓ => by
      simp only [SubtypeT.mono, SubtypeT.skel, hf.skel_mono hΓ]
  | .shrBorrowDeadRight _ _ hf _, hΓ => by
      simp only [SubtypeT.mono, SubtypeT.skel, hf.skel_mono hΓ]
  | .mutLoanDeadLeft _ _ _ h, hΓ => by
      simp only [SubtypeT.mono, SubtypeT.skel, h.skel_mono hΓ]
  | .shrLoanDeadLeft _ _ _ h, hΓ => by
      simp only [SubtypeT.mono, SubtypeT.skel, h.skel_mono hΓ]
  | .mutLoanRight _ _ h hf, hΓ => by
      simp only [SubtypeT.mono, SubtypeT.skel, h.skel_mono (hΓ.kill _),
        hf.skel_mono hΓ]
  | .mutLoanSame _ _ h, hΓ => by
      simp only [SubtypeT.mono, SubtypeT.skel, h.skel_mono hΓ]
  | .shrLoanRight _ _ h, hΓ => by
      simp only [SubtypeT.mono, SubtypeT.skel, h.skel_mono hΓ]
  | .adt _ _ _ _ _ hτ, hΓ => by
      simp only [SubtypeT.mono, SubtypeT.skel,
        listUpTo_congr fun j hj => (hτ j hj).skel_mono hΓ]
  | .cons _ _ hadt _ hf, hΓ => by
      simp only [SubtypeT.mono, SubtypeT.skel, hadt.skel_mono hΓ,
        listUpTo_congr fun k hk => (hf k hk).skel_mono hΓ]
  | .consAdt _ _ _ hadt _ _ _ hf, hΓ => by
      simp only [SubtypeT.mono, SubtypeT.skel, hadt.skel_mono hΓ,
        listUpTo_congr fun k hk => (hf k hk).skel_mono hΓ]
  | .adtStruct _ _ _ _ hadt _ _ hf, hΓ => by
      simp only [SubtypeT.mono, SubtypeT.skel, hadt.skel_mono hΓ,
        listUpTo_congr fun k hk => (hf k hk).skel_mono hΓ]

/-- Context weakening preserves the skeleton of a `SubtypeVT` derivation. -/
theorem SubtypeVT.skel_mono {D : DeclCtx} {Δ : TyVarCtx} {Γ Γ' : LftCtx}
    {p : Variance} {a b : Value} :
    ∀ (h : SubtypeVT D Δ Γ p a b) (hΓ : Ctx.Le Γ Γ'), (h.mono hΓ).skel = h.skel
  | .covariant h, hΓ => by
      simp only [SubtypeVT.mono, SubtypeVT.skel, h.skel_mono hΓ]
  | .contravariant h, hΓ => by
      simp only [SubtypeVT.mono, SubtypeVT.skel, h.skel_mono hΓ]
  | .invariant h h', hΓ => by
      simp only [SubtypeVT.mono, SubtypeVT.skel, h.skel_mono hΓ, h'.skel_mono hΓ]

/-- Context weakening preserves the skeleton of a `ForgettableT` derivation. -/
theorem ForgettableT.skel_mono {D : DeclCtx} {Δ : TyVarCtx} {Γ Γ' : LftCtx}
    {inside : Bool} {v : Value} :
    ∀ (h : ForgettableT D Δ Γ inside v) (hΓ : Ctx.Le Γ Γ'),
      (h.mono hΓ).skel = h.skel
  | .var _ _ _, _ => rfl
  | .box _ hf, hΓ => by
      simp only [ForgettableT.mono, ForgettableT.skel, hf.skel_mono hΓ]
  | .tuple _ hs, hΓ => by
      simp only [ForgettableT.mono, ForgettableT.skel,
        listUpTo_congr fun i hi => (hs i hi).skel_mono hΓ]
  | .lit _, _ => rfl
  | .mutBorrow _ hsub hf, hΓ => by
      simp only [ForgettableT.mono, ForgettableT.skel,
        hsub.skel_mono (hΓ.kill _), hf.skel_mono hΓ]
  | .mutBorrowEndable _ hsub, hΓ => by
      simp only [ForgettableT.mono, ForgettableT.skel, hsub.skel_mono hΓ]
  | .shrBorrow _, _ => rfl
  | .mutLoan _ hf _, hΓ => by
      simp only [ForgettableT.mono, ForgettableT.skel, hf.skel_mono hΓ]
  | .shrLoan _ hf _, hΓ => by
      simp only [ForgettableT.mono, ForgettableT.skel, hf.skel_mono hΓ]
  | .adt _ _ _ _ _ _ hs, hΓ => by
      simp only [ForgettableT.mono, ForgettableT.skel]
      refine congrArg _ (listUpTo_congr fun j hj => ?_)
      split
      case _ ins_j hc => exact (hs j hj ins_j hc).skel_mono hΓ
      case _ => rfl
  | .cons _ _ _ _ _ hs, hΓ => by
      simp only [ForgettableT.mono, ForgettableT.skel,
        listUpTo_congr fun k hk => (hs k hk).skel_mono hΓ]
  | .struct _ _ _ _ _ hs, hΓ => by
      simp only [ForgettableT.mono, ForgettableT.skel,
        listUpTo_congr fun k hk => (hs k hk).skel_mono hΓ]
  | .bot _, _ => rfl

end

/-- **The gate lemma.**  Weakening the context does not change the ADT-unfolding
    nodes of a `SubtypeT` derivation. -/
theorem SubtypeT.nodes_mono {D : DeclCtx} {Δ : TyVarCtx} {Γ Γ' : LftCtx}
    {a b : Value} (h : SubtypeT D Δ Γ a b) (hΓ : Ctx.Le Γ Γ') :
    (h.mono hΓ).nodes = h.nodes :=
  congrArg DerivSkel.nodes (h.skel_mono hΓ)

/-- Weakening the context does not change the ADT-unfolding nodes of a
    `SubtypeVT` derivation. -/
theorem SubtypeVT.nodes_mono {D : DeclCtx} {Δ : TyVarCtx} {Γ Γ' : LftCtx}
    {p : Variance} {a b : Value} (h : SubtypeVT D Δ Γ p a b)
    (hΓ : Ctx.Le Γ Γ') : (h.mono hΓ).nodes = h.nodes :=
  congrArg DerivSkel.nodes (h.skel_mono hΓ)

/-- Weakening the context does not change the ADT-unfolding nodes of a
    `ForgettableT` derivation. -/
theorem ForgettableT.nodes_mono {D : DeclCtx} {Δ : TyVarCtx} {Γ Γ' : LftCtx}
    {inside : Bool} {v : Value} (h : ForgettableT D Δ Γ inside v)
    (hΓ : Ctx.Le Γ Γ') : (h.mono hΓ).nodes = h.nodes :=
  congrArg DerivSkel.nodes (h.skel_mono hΓ)

/-! ## The set-valued charge

`comp₁` is meant to be the *cardinality* of the set of unfolding nodes a state
can still reach, so that the `Subtype-MutableBorrow` sandwich — which puts one
derivation into two chain positions — pays nothing, while consuming a node pays
exactly one.  `DerivSkel.card` is that cardinality, and the two lemmas below are
the two facts the construction needs: every ordinary descent is free, and a
consumed node is strictly paid for. -/

/-- The number of *distinct* unfolding nodes in a list.  `noncomputable`
    because `DecidableEq DerivSkel` is `Classical.decEq`; nothing here is meant
    to run. -/
noncomputable def DerivSkel.card (l : List DerivSkel) : Nat := l.dedup.length

/-- **Monotonicity.**  Growing the list cannot shrink the node set.  This is
    what makes every ordinary descent free. -/
theorem DerivSkel.dedup_length_le_of_subset {l l' : List DerivSkel} (h : l ⊆ l') :
    l.dedup.length ≤ l'.dedup.length := by
  rw [← List.card_toFinset, ← List.card_toFinset]
  refine Finset.card_le_card fun y hy => ?_
  exact List.mem_toFinset.mpr (h (List.mem_toFinset.mp hy))

/-- **Strict monotonicity.**  A node present on the right and absent on the left
    costs one.  This is what pays for a consumed ADT-unfolding node. -/
theorem DerivSkel.dedup_length_lt_of_subset {l l' : List DerivSkel}
    (h : l ⊆ l') {x : DerivSkel} (hx : x ∈ l') (hnx : x ∉ l) :
    l.dedup.length < l'.dedup.length := by
  rw [← List.card_toFinset, ← List.card_toFinset]
  have hsub : l.toFinset ⊆ l'.toFinset := fun y hy =>
    List.mem_toFinset.mpr (h (List.mem_toFinset.mp hy))
  refine Finset.card_lt_card ((Finset.ssubset_iff_of_subset hsub).mpr ⟨x, ?_, ?_⟩)
  · exact List.mem_toFinset.mpr hx
  · exact fun hmem => hnx (List.mem_toFinset.mp hmem)

/-- `DerivSkel.card` is monotone in the list. -/
theorem DerivSkel.card_le_card_of_subset {l l' : List DerivSkel} (h : l ⊆ l') :
    DerivSkel.card l ≤ DerivSkel.card l' :=
  DerivSkel.dedup_length_le_of_subset h

/-- `DerivSkel.card` drops strictly when a node is missing on the left. -/
theorem DerivSkel.card_lt_card_of_subset {l l' : List DerivSkel} (h : l ⊆ l')
    {x : DerivSkel} (hx : x ∈ l') (hnx : x ∉ l) :
    DerivSkel.card l < DerivSkel.card l' :=
  DerivSkel.dedup_length_lt_of_subset h hx hnx

/-! ## §72's extremal witness — RETIRED

The field case's strict drop used to be argued **extremally**: because a
recursive ADT can leave a structural *twin* of the consumed node in a sibling
element, the consumed node itself was not a legitimate witness (§68.2 of
`reports/report-main-subtype-trans-height-bound.md`), so the witness was chosen
as a node of maximal `sizeOf`, dominating everything the child could reach
(`DerivSkel.sizeOf_le_of_mem_nodes`, `DerivSkel.sizeOf_lt_of_mem_children_nodes`,
`DerivSkel.card_lt_of_forall_sizeOf_lt`, and `GenChain.asAdtField?_comp₁_lt` in
`GenNodes.lean`).

Those four declarations are **gone**, and with them §95.2's argument: under the
birth stamp a twin is a *different node*, because it is a different occurrence
and occurrences carry distinct stamps (INV-F).  The consumed node is therefore a
legitimate witness again, and the drop is `GenChain.comp₁_lt_of_fresh` /
`GenChain.field_descent` below — one `Subperm` hypothesis, no `sizeOf`, no
well-founded recursion over `DerivSkel`. -/


/-! ## The family iterator and the nodes a state holds

`Gen.roots` folds a `subst` element's premise family with `Roots.ofFamL`, which
concatenates from index `n - 1` down to `0`.  `flatMapUpTo` is the same fold at
`List DerivSkel`, and `Gen.nodes` / `GenChain.nodes` mirror `Gen.roots` /
`GenChain.roots` clause for clause.  These live here — upstream of `Step/*` — so
the normalisation chain functions can carry a `nodes ⊆` bound as a field, exactly
as they carry the `Roots.Covers` bound. -/

/-- `flatMapUpTo n f`: the concatenation of `f i` over `i < n`, from `n - 1` down
    to `0` — the order `Roots.ofFamL` and `sumUpTo` use. -/
def flatMapUpTo {α : Type} : (n : Nat) → ((i : Nat) → i < n → List α) → List α
  | 0, _ => []
  | n + 1, f =>
      f n (Nat.lt_succ_self n) ++
        flatMapUpTo n fun i hi => f i (Nat.lt_succ_of_lt hi)

theorem flatMapUpTo_congr {α : Type} :
    ∀ {n : Nat} {f g : (i : Nat) → i < n → List α},
      (∀ i (hi : i < n), f i hi = g i hi) → flatMapUpTo n f = flatMapUpTo n g := by
  intro n
  induction n with
  | zero => intro _ _ _; rfl
  | succ n ih =>
      intro f g h
      simp only [flatMapUpTo, h n (Nat.lt_succ_self n),
        ih (f := fun i hi => f i (Nat.lt_succ_of_lt hi))
           (g := fun i hi => g i (Nat.lt_succ_of_lt hi))
          fun i hi => h i (Nat.lt_succ_of_lt hi)]

theorem length_flatMapUpTo {α : Type} :
    ∀ {n : Nat} (f : (i : Nat) → i < n → List α),
      (flatMapUpTo n f).length = sumUpTo n fun i hi => (f i hi).length := by
  intro n
  induction n with
  | zero => intro _; rfl
  | succ n ih =>
      intro f
      simp only [flatMapUpTo, sumUpTo, List.length_append,
        ih fun i hi => f i (Nat.lt_succ_of_lt hi)]

/-- Membership in a family concatenation. -/
theorem mem_flatMapUpTo {α : Type} :
    ∀ {n : Nat} {f : (i : Nat) → i < n → List α} {x : α},
      x ∈ flatMapUpTo n f → ∃ i, ∃ hi : i < n, x ∈ f i hi := by
  intro n
  induction n with
  | zero => intro _ _ hx; exact absurd hx (by simp [flatMapUpTo])
  | succ n ih =>
      intro f x hx
      simp only [flatMapUpTo, List.mem_append] at hx
      rcases hx with hx | hx
      · exact ⟨n, Nat.lt_succ_self n, hx⟩
      · obtain ⟨i, hi, hmem⟩ := ih (f := fun i hi => f i (Nat.lt_succ_of_lt hi)) hx
        exact ⟨i, Nat.lt_succ_of_lt hi, hmem⟩

/-- A single component's nodes are among the family's. -/
theorem subset_flatMapUpTo {α : Type} :
    ∀ {n : Nat} (f : (i : Nat) → i < n → List α) (i : Nat) (hi : i < n),
      f i hi ⊆ flatMapUpTo n f := by
  intro n
  induction n with
  | zero => intro _ i hi; exact absurd hi (by omega)
  | succ n ih =>
      intro f i hi
      simp only [flatMapUpTo]
      rcases Nat.lt_succ_iff_lt_or_eq.mp hi with hlt | heq
      · refine List.Subset.trans (ih (fun j hj => f j (Nat.lt_succ_of_lt hj)) i hlt) ?_
        exact List.subset_append_right _ _
      · subst heq
        exact List.subset_append_left _ _

/-- **A single component's list occurs *contiguously and in order* inside the
    family's.**  The `Sublist` strengthening of `subset_flatMapUpTo`: the family
    fold only ever concatenates, never reorders or duplicates, so no occurrence
    is lost and none is created.  This is the form the stamped-node design needs,
    because `Nodup` transports along `Sublist` but not along `⊆`. -/
theorem sublist_flatMapUpTo {α : Type} :
    ∀ {n : Nat} (f : (i : Nat) → i < n → List α) (i : Nat) (hi : i < n),
      (f i hi).Sublist (flatMapUpTo n f) := by
  intro n
  induction n with
  | zero => intro _ i hi; exact absurd hi (by omega)
  | succ n ih =>
      intro f i hi
      simp only [flatMapUpTo]
      rcases Nat.lt_succ_iff_lt_or_eq.mp hi with hlt | heq
      · exact List.Sublist.trans (ih (fun j hj => f j (Nat.lt_succ_of_lt hj)) i hlt)
          (List.sublist_append_right _ _)
      · subst heq
        exact List.sublist_append_left _ _

/-- Appending respects `⊆` componentwise. -/
theorem append_subset_append {α : Type} {l₁ l₂ r₁ r₂ : List α}
    (h₁ : l₁ ⊆ r₁) (h₂ : l₂ ⊆ r₂) : l₁ ++ l₂ ⊆ r₁ ++ r₂ := by
  intro x hx
  rcases List.mem_append.mp hx with hx | hx
  · exact List.mem_append_left _ (h₁ hx)
  · exact List.mem_append_right _ (h₂ hx)

/-- Appending respects `Sublist` componentwise — the `Sublist` strengthening of
    `append_subset_append`, and a local name for `List.Sublist.append` so the
    node-subset family reads uniformly. -/
theorem append_sublist_append {α : Type} {l₁ l₂ r₁ r₂ : List α}
    (h₁ : l₁.Sublist r₁) (h₂ : l₂.Sublist r₂) : (l₁ ++ l₂).Sublist (r₁ ++ r₂) :=
  h₁.append h₂

/-- Appending respects `Subperm` componentwise.  `Subperm` is the relation the
    ADT type-argument descent is forced onto, because `SubtypeVT.reverseVariance`
    *swaps* the two halves of an invariant comparison rather than dropping one
    (see `SubtypeVT.reverseVariance_nodes_perm`); it is `Sublist` up to a
    permutation and, like `Sublist`, it transports `List.Nodup` downward. -/
theorem append_subperm_append {α : Type} {l₁ l₂ r₁ r₂ : List α}
    (h₁ : l₁.Subperm r₁) (h₂ : l₂.Subperm r₂) : (l₁ ++ l₂).Subperm (r₁ ++ r₂) :=
  h₁.append h₂

/-- The ADT-unfolding nodes a chain element holds. -/
noncomputable def Gen.nodes {D : DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx}
    {p : Variance} {a b : Value} : Gen D Δ Γ p a b → List DerivSkel
  | .base h => h.nodes
  | .subst T_d _ _ _ _ _ _ _ _ _ _ _ ps =>
      flatMapUpTo T_d.typeVars.length fun i hi => (ps i hi).nodes
  | .declSub _ _ _ _ _ _ _ _ _ _ _ _ _ => []
  | .flip g => g.nodes
  | .both g g' => g.nodes ++ g'.nodes

/-- The ADT-unfolding nodes a symbolic forgettability element holds.  As with
    `FGen.npromo`, the clause premises exist only at the indices the forget
    clause selects. -/
noncomputable def FGen.nodes {D : DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx}
    {ins : Bool} {v : Value} : FGen D Δ Γ ins v → List DerivSkel
  | .base h => h.nodes
  | .subst T_d _ _ _ _ C _ _ _ _ qs _ =>
      flatMapUpTo T_d.typeVars.length fun i hi =>
        match hc : C.vars[i]? with
        | some (some b) => (qs i hi b hc).nodes
        | _ => []

/-- The ADT-unfolding nodes a chain holds. -/
noncomputable def GenChain.nodes {D : DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx}
    {p : Variance} {a b : Value} : GenChain D Δ Γ p a b → List DerivSkel
  | .single g => g.nodes
  | .cons g c => g.nodes ++ c.nodes

/-- **The `comp₁` charge.**  The number of *distinct* ADT-unfolding nodes the
    chain holds — a set, not a sum, and a function of the state alone.  Lives
    here (upstream of the construction) so the fuel contract in `SubtypeTTrans`
    can state its bound on it directly. -/
noncomputable def GenChain.comp₁ {D : DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx}
    {p : Variance} {a b : Value} (c : GenChain D Δ Γ p a b) : Nat :=
  DerivSkel.card c.nodes

/-! ### The forgettability state

`forgetBack` transports a `ForgettableT` of a chain's right end backwards along
the chain, so its state is the **pair** of a chain and a derivation, and both
halves hold ADT-unfolding nodes: the chain through its elements, the derivation
through the subtyping premises at its mutable borrows.  `ForgetState.nodes` is
the two together, and `ForgetState.comp₁` is the size of the *set* they make.

Until this migration the `F` measure's first component was
`c.npromoAt + hf.npromo` — a **sum**, which `SubtypeTWitness.npromoAt_rises` proves
in Lean can rise across an ADT-argument descent, and which is exactly why the
`GC` side moved to `DerivSkel.card` in the first place.  A set does not rise: a
descent's nodes are a `Sublist` (or, where variance reversal swaps the halves of
an invariant comparison, a `Subperm`) of the parent's. -/

/-- **The nodes a forgettability state holds**: the chain's and the carried
    derivation's together. -/
noncomputable def ForgetState.nodes {D : DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx}
    {ins : Bool} {a b : Value} (c : GenChain D Δ Γ .covariant a b)
    (hf : ForgettableT D Δ Γ ins b) : List DerivSkel :=
  c.nodes ++ hf.nodes

/-- **The `F` state's `comp₁` charge**, the exact analogue of `GenChain.comp₁`:
    the number of *distinct* ADT-unfolding nodes the state can still reach. -/
noncomputable def ForgetState.comp₁ {D : DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx}
    {ins : Bool} {a b : Value} (c : GenChain D Δ Γ .covariant a b)
    (hf : ForgettableT D Δ Γ ins b) : Nat :=
  DerivSkel.card (ForgetState.nodes c hf)

/-- **The pre-§75 measure of a forgettability state** — the node set the state
    can still reach, then the declared types its symbolic elements carry (a
    `ForgettableT` carries none), then the chain's mass plus the derivation's
    size.  It is the `F` case of `measure_pol` in `reports/genchain_model.py`.

    ⚠ **Dead, and no longer the `F` key.**  §75 gave `ForgettableT.size` a
    component of its own *ahead of* `GenChain.decl`, so `forgetBack` is ordered
    by the four-tuple `(ForgetState.comp₁ c hf, hf.size, c.decl, c.mass)`
    (`ForgetRec`, `ForgetBack.lean`; pinned by `forgetRec_key_eq`, `rfl`).
    Nothing reads this definition — the only reference in the tree is this
    declaration itself.  Kept as the historical record of what the `F` phase used
    to be scored on; do **not** transcribe an `F` key from here.

    ⚠ Its type agrees with `GenChain.measure`'s, but the two phases are *not*
    ordered by one shared measure: §78's grading gives them disjoint slots and
    needs no `mutual` block at all. -/
noncomputable def ForgetState.measure {D : DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx}
    {ins : Bool} {a b : Value} (c : GenChain D Δ Γ .covariant a b)
    (hf : ForgettableT D Δ Γ ins b) : Nat × Nat × Nat :=
  (ForgetState.comp₁ c hf, c.decl, c.mass + hf.size)

/-- **`comp₁` is monotone in the state's node list.**  Both halves of the state
    descend independently, so the two facts arrive separately and are combined
    here; `Subperm` rather than `Sublist` because the ADT type-argument descent
    cannot give more (§104.1 of
    `reports/report-main-subtype-trans-height-bound.md`). -/
theorem ForgetState.comp₁_le {D : DeclCtx} {Δ : TyVarCtx} {Γ Γ' : LftCtx}
    {ins ins' : Bool} {a b a' b' : Value} {c : GenChain D Δ Γ .covariant a b}
    {hf : ForgettableT D Δ Γ ins b} {c' : GenChain D Δ Γ' .covariant a' b'}
    {hf' : ForgettableT D Δ Γ' ins' b'} (hc : c'.nodes.Subperm c.nodes)
    (hd : hf'.nodes.Subperm hf.nodes) :
    ForgetState.comp₁ c' hf' ≤ ForgetState.comp₁ c hf :=
  DerivSkel.card_le_card_of_subset (hc.append hd).subset

/-! ## The birth stamps, and the range equation

`SubtypeT.stampAt` (`SubtypeTMeasure.lean`) writes consecutive birth stamps onto
the ADT-unfolding nodes, in the order `DerivSkel.nodes` collects them.  This
section proves that it does: **a derivation stamped from `n` occupies exactly the
consecutive block `[n, n + npromo)`**.  That single equation is what makes the
entry's freshness *arithmetic* (two blocks starting where the previous one
stopped are disjoint) rather than arranged — see
`Scratch/StampedFreshness.lean` §3, whose `stamps_stampAt` this is the real-tree
analogue of. -/

/-! ### A local counter theory

`List.range'` would do, but its library lemma names move; these four facts are
short and remove the dependency. -/

/-- `rng n k = [n, n+1, …, n+k-1]`. -/
def rng : Nat → Nat → List Nat
  | _, 0 => []
  | n, k + 1 => n :: rng (n + 1) k

theorem mem_rng {n k s : Nat} (h : s ∈ rng n k) : n ≤ s ∧ s < n + k := by
  induction k generalizing n with
  | zero => simp only [rng, List.not_mem_nil] at h
  | succ k ih =>
      rw [rng, List.mem_cons] at h
      rcases h with rfl | h
      · omega
      · have := ih h; omega

theorem nodup_rng (n k : Nat) : (rng n k).Nodup := by
  induction k generalizing n with
  | zero => simp only [rng, List.nodup_nil]
  | succ k ih =>
      rw [rng]
      refine List.nodup_cons.mpr ⟨?_, ih (n + 1)⟩
      intro hm
      have := mem_rng hm
      omega

/-- **Consecutive blocks concatenate.**  The equation the family clauses use:
    a premise family stamped from `n` hands out `[n, n + a)` to the first
    premise and `[n + a, n + a + b)` to the rest. -/
theorem rng_add (n a b : Nat) : rng n (a + b) = rng n a ++ rng (n + a) b := by
  induction a generalizing n with
  | zero => simp only [rng, Nat.zero_add, List.nil_append, Nat.add_zero]
  | succ a ih =>
      rw [show a + 1 + b = (a + b) + 1 from by omega, rng, ih (n + 1),
        show n + 1 + a = n + (a + 1) from by omega]
      rfl

/-- The shape of an ADT-unfolding clause: the node takes `n`, its ADT premise
    the next `a`, and its field family the `b` after that. -/
theorem rng_one_add (n a b : Nat) :
    rng n (1 + a + b) = n :: (rng (n + 1) a ++ rng (n + 1 + a) b) := by
  rw [show 1 + a + b = (a + b) + 1 from by omega, rng, rng_add (n + 1) a b]

/-! ### The stamp of a node -/

/-- **The birth stamp a skeleton carries.**  Only `DerivSkel.sub` has one, and
    only the two ADT-unfolding tags carry a non-`0` value (`SubtypeT.skel`); the
    other shapes are never elements of a `nodes` list. -/
def DerivSkel.stamp : DerivSkel → Nat
  | .sub _ s _ _ _ => s
  | .subV _ _ _ _ _ => 0
  | .forg _ _ _ _ => 0
  | .missing => 0

/-- The birth stamps of a list of nodes, with multiplicity and in order. -/
def DerivSkel.stamps (l : List DerivSkel) : List Nat := l.map DerivSkel.stamp

@[simp] theorem DerivSkel.stamps_nil : DerivSkel.stamps [] = [] := rfl

@[simp] theorem DerivSkel.stamps_cons (x : DerivSkel) (l : List DerivSkel) :
    DerivSkel.stamps (x :: l) = x.stamp :: DerivSkel.stamps l := rfl

@[simp] theorem DerivSkel.stamps_append (l₁ l₂ : List DerivSkel) :
    DerivSkel.stamps (l₁ ++ l₂) = DerivSkel.stamps l₁ ++ DerivSkel.stamps l₂ :=
  List.map_append ..

/-- **The family clause of the range equation.**  A premise family whose `i`-th
    member is stamped from `n + sumAbove N npromo i` — the offset `stampAt`
    uses — hands out exactly `[n, n + sumUpTo N npromo)`, because `listUpTo`
    visits `N - 1` first and `sumAbove` counts precisely the members it has
    already served. -/
theorem stamps_flatten_listUpTo : ∀ {N : Nat} (f : (i : Nat) → i < N → Nat)
    (g : (i : Nat) → i < N → DerivSkel) (n : Nat),
    (∀ i (hi : i < N),
      DerivSkel.stamps (g i hi).nodes = rng (n + sumAbove N f i) (f i hi)) →
    DerivSkel.stamps ((listUpTo N g).map DerivSkel.nodes).flatten
      = rng n (sumUpTo N f) := by
  intro N
  induction N with
  | zero => intro _ _ _ _; rfl
  | succ N ih =>
      intro f g n h
      have hhead : DerivSkel.stamps (g N (Nat.lt_succ_self N)).nodes
          = rng n (f N (Nat.lt_succ_self N)) := by
        rw [h N (Nat.lt_succ_self N),
          show sumAbove (N + 1) f N = 0 from by
            simp only [sumAbove, Nat.lt_irrefl, if_false],
          Nat.add_zero]
      have htail : DerivSkel.stamps
          ((listUpTo N (fun i hi => g i (Nat.lt_succ_of_lt hi))).map
            DerivSkel.nodes).flatten
          = rng (n + f N (Nat.lt_succ_self N))
              (sumUpTo N fun i hi => f i (Nat.lt_succ_of_lt hi)) := by
        refine ih (fun i hi => f i (Nat.lt_succ_of_lt hi))
          (fun i hi => g i (Nat.lt_succ_of_lt hi)) _ fun i hi => ?_
        rw [h i (Nat.lt_succ_of_lt hi),
          show sumAbove (N + 1) f i
              = f N (Nat.lt_succ_self N)
                + sumAbove N (fun j hj => f j (Nat.lt_succ_of_lt hj)) i from by
            simp only [sumAbove, hi, if_true],
          Nat.add_assoc]
      simp only [listUpTo, List.map_cons, List.flatten_cons,
        DerivSkel.stamps_append, hhead, htail, sumUpTo]
      exact (rng_add n _ _).symm

/-! ### The range equation

One clause per constructor, in the order the constructors are declared — the
same shape as `length_nodes_skel` above, which counts what this one lists. -/

mutual

/-- **A `SubtypeT` derivation stamped from `n` occupies the block
    `[n, n + npromo)`.** -/
theorem SubtypeT.stamps_skel_stampAt {D : DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx}
    {a b : Value} : ∀ (h : SubtypeT D Δ Γ a b) (n : Nat),
    DerivSkel.stamps (h.stampAt n).skel.nodes = rng n h.npromo
  | .refl _, _ => by
      simp only [SubtypeT.stampAt, SubtypeT.skel, SubtypeT.npromo,
        DerivSkel.nodes_ordinary .refl rfl, List.map_nil, List.flatten_nil,
        DerivSkel.stamps, rng]
  | .mutBorrow _ _ _ hp hc, n => by
      simp only [SubtypeT.stampAt, SubtypeT.skel, SubtypeT.npromo,
        DerivSkel.nodes_ordinary .mutBorrow rfl, List.map_cons, List.map_nil,
        List.flatten_cons, List.flatten_nil, List.append_nil,
        DerivSkel.stamps_append, hp.stamps_skel_stampAt n,
        hc.stamps_skel_stampAt (n + hp.npromo)]
      exact (rng_add n hp.npromo hc.npromo).symm
  | .shrBorrow _ _ _ _, _ => by
      simp only [SubtypeT.stampAt, SubtypeT.skel, SubtypeT.npromo,
        DerivSkel.nodes_ordinary .shrBorrow rfl, List.map_nil, List.flatten_nil,
        DerivSkel.stamps, rng]
  | .mutLoan _ _ _ h, n => by
      simp only [SubtypeT.stampAt, SubtypeT.skel, SubtypeT.npromo,
        DerivSkel.nodes_ordinary .mutLoan rfl, List.map_cons, List.map_nil,
        List.flatten_cons, List.flatten_nil, List.append_nil,
        h.stamps_skel_stampAt n]
  | .shrLoan _ _ _ h, n => by
      simp only [SubtypeT.stampAt, SubtypeT.skel, SubtypeT.npromo,
        DerivSkel.nodes_ordinary .shrLoan rfl, List.map_cons, List.map_nil,
        List.flatten_cons, List.flatten_nil, List.append_nil,
        h.stamps_skel_stampAt n]
  | .box _ _ h, n => by
      simp only [SubtypeT.stampAt, SubtypeT.skel, SubtypeT.npromo,
        DerivSkel.nodes_ordinary .box rfl, List.map_cons, List.map_nil,
        List.flatten_cons, List.flatten_nil, List.append_nil,
        h.stamps_skel_stampAt n]
  | .tuple _ _ _ hs, n => by
      simp only [SubtypeT.stampAt, SubtypeT.skel, SubtypeT.npromo,
        DerivSkel.nodes_ordinary .tuple rfl]
      exact stamps_flatten_listUpTo _ _ _ fun i hi => (hs i hi).stamps_skel_stampAt _
  | .bot _ _ hf _, n => by
      simp only [SubtypeT.stampAt, SubtypeT.skel, SubtypeT.npromo,
        DerivSkel.nodes_ordinary .bot rfl, List.map_cons, List.map_nil,
        List.flatten_cons, List.flatten_nil, List.append_nil,
        hf.stamps_skel_stampAt n]
  | .mutBorrowDeadRight _ _ hf _ _, n => by
      simp only [SubtypeT.stampAt, SubtypeT.skel, SubtypeT.npromo,
        DerivSkel.nodes_ordinary .mutBorrowDeadRight rfl, List.map_cons,
        List.map_nil, List.flatten_cons, List.flatten_nil, List.append_nil,
        hf.stamps_skel_stampAt n]
  | .shrBorrowDeadRight _ _ hf _, n => by
      simp only [SubtypeT.stampAt, SubtypeT.skel, SubtypeT.npromo,
        DerivSkel.nodes_ordinary .shrBorrowDeadRight rfl, List.map_cons,
        List.map_nil, List.flatten_cons, List.flatten_nil, List.append_nil,
        hf.stamps_skel_stampAt n]
  | .mutLoanDeadLeft _ _ _ h, n => by
      simp only [SubtypeT.stampAt, SubtypeT.skel, SubtypeT.npromo,
        DerivSkel.nodes_ordinary .mutLoanDeadLeft rfl, List.map_cons,
        List.map_nil, List.flatten_cons, List.flatten_nil, List.append_nil,
        h.stamps_skel_stampAt n]
  | .shrLoanDeadLeft _ _ _ h, n => by
      simp only [SubtypeT.stampAt, SubtypeT.skel, SubtypeT.npromo,
        DerivSkel.nodes_ordinary .shrLoanDeadLeft rfl, List.map_cons,
        List.map_nil, List.flatten_cons, List.flatten_nil, List.append_nil,
        h.stamps_skel_stampAt n]
  | .mutLoanRight _ _ h hf, n => by
      simp only [SubtypeT.stampAt, SubtypeT.skel, SubtypeT.npromo,
        DerivSkel.nodes_ordinary .mutLoanRight rfl, List.map_cons, List.map_nil,
        List.flatten_cons, List.flatten_nil, List.append_nil,
        DerivSkel.stamps_append, h.stamps_skel_stampAt n,
        hf.stamps_skel_stampAt (n + h.npromo)]
      exact (rng_add n h.npromo hf.npromo).symm
  | .mutLoanSame _ _ h, n => by
      simp only [SubtypeT.stampAt, SubtypeT.skel, SubtypeT.npromo,
        DerivSkel.nodes_ordinary .mutLoanSame rfl, List.map_cons, List.map_nil,
        List.flatten_cons, List.flatten_nil, List.append_nil,
        h.stamps_skel_stampAt n]
  | .shrLoanRight _ _ h, n => by
      simp only [SubtypeT.stampAt, SubtypeT.skel, SubtypeT.npromo,
        DerivSkel.nodes_ordinary .shrLoanRight rfl, List.map_cons, List.map_nil,
        List.flatten_cons, List.flatten_nil, List.append_nil,
        h.stamps_skel_stampAt n]
  | .adt _ _ _ _ _ hτ, n => by
      simp only [SubtypeT.stampAt, SubtypeT.skel, SubtypeT.npromo,
        DerivSkel.nodes_ordinary .adt rfl]
      exact stamps_flatten_listUpTo _ _ _ fun j hj => (hτ j hj).stamps_skel_stampAt _
  | .cons _ _ hadt _ hf, n => by
      simp only [SubtypeT.stampAt, SubtypeT.skel, SubtypeT.npromo,
        DerivSkel.nodes_ordinary .cons rfl, List.map_cons, List.flatten_cons,
        DerivSkel.stamps_append, hadt.stamps_skel_stampAt n,
        rng_add n hadt.npromo]
      refine congrArg (fun l => rng n hadt.npromo ++ l) ?_
      exact stamps_flatten_listUpTo _ _ _ fun k hk => (hf k hk).stamps_skel_stampAt _
  | .consAdt _ _ _ hadt _ _ _ hf, n => by
      simp only [SubtypeT.stampAt, SubtypeT.skel, SubtypeT.npromo,
        DerivSkel.nodes_unfold .consAdt rfl, List.map_cons, List.flatten_cons,
        DerivSkel.stamps_cons, DerivSkel.stamps_append, DerivSkel.stamp,
        hadt.stamps_skel_stampAt (n + 1), rng_one_add]
      refine congrArg (fun l => n :: (rng (n + 1) hadt.npromo ++ l)) ?_
      exact stamps_flatten_listUpTo _ _ _ fun k hk => (hf k hk).stamps_skel_stampAt _
  | .adtStruct _ _ _ _ hadt _ _ hf, n => by
      simp only [SubtypeT.stampAt, SubtypeT.skel, SubtypeT.npromo,
        DerivSkel.nodes_unfold .adtStruct rfl, List.map_cons, List.flatten_cons,
        DerivSkel.stamps_cons, DerivSkel.stamps_append, DerivSkel.stamp,
        hadt.stamps_skel_stampAt (n + 1), rng_one_add]
      refine congrArg (fun l => n :: (rng (n + 1) hadt.npromo ++ l)) ?_
      exact stamps_flatten_listUpTo _ _ _ fun k hk => (hf k hk).stamps_skel_stampAt _

/-- **A `SubtypeVT` derivation stamped from `n` occupies the block
    `[n, n + npromo)`.** -/
theorem SubtypeVT.stamps_skel_stampAt {D : DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx}
    {p : Variance} {a b : Value} :
    ∀ (h : SubtypeVT D Δ Γ p a b) (n : Nat),
    DerivSkel.stamps (h.stampAt n).skel.nodes = rng n h.npromo
  | .covariant h, n => by
      simp only [SubtypeVT.stampAt, SubtypeVT.skel, SubtypeVT.npromo,
        DerivSkel.nodes, List.map_cons, List.map_nil, List.flatten_cons,
        List.flatten_nil, List.append_nil, h.stamps_skel_stampAt n]
  | .contravariant h, n => by
      simp only [SubtypeVT.stampAt, SubtypeVT.skel, SubtypeVT.npromo,
        DerivSkel.nodes, List.map_cons, List.map_nil, List.flatten_cons,
        List.flatten_nil, List.append_nil, h.stamps_skel_stampAt n]
  | .invariant h h', n => by
      simp only [SubtypeVT.stampAt, SubtypeVT.skel, SubtypeVT.npromo,
        DerivSkel.nodes, List.map_cons, List.map_nil, List.flatten_cons,
        List.flatten_nil, List.append_nil, DerivSkel.stamps_append,
        h.stamps_skel_stampAt n, h'.stamps_skel_stampAt (n + h.npromo)]
      exact (rng_add n h.npromo h'.npromo).symm

/-- **A `ForgettableT` derivation stamped from `n` occupies the block
    `[n, n + npromo)`.** -/
theorem ForgettableT.stamps_skel_stampAt {D : DeclCtx} {Δ : TyVarCtx}
    {Γ : LftCtx} {inside : Bool} {v : Value} :
    ∀ (h : ForgettableT D Δ Γ inside v) (n : Nat),
    DerivSkel.stamps (h.stampAt n).skel.nodes = rng n h.npromo
  | .var _ _ _, _ => by
      simp only [ForgettableT.stampAt, ForgettableT.skel, ForgettableT.npromo,
        DerivSkel.nodes, List.map_nil, List.flatten_nil, DerivSkel.stamps, rng]
  | .box _ hf, n => by
      simp only [ForgettableT.stampAt, ForgettableT.skel, ForgettableT.npromo,
        DerivSkel.nodes, List.map_cons, List.map_nil, List.flatten_cons,
        List.flatten_nil, List.append_nil, hf.stamps_skel_stampAt n]
  | .tuple _ hs, n => by
      simp only [ForgettableT.stampAt, ForgettableT.skel, ForgettableT.npromo,
        DerivSkel.nodes]
      exact stamps_flatten_listUpTo _ _ _ fun i hi => (hs i hi).stamps_skel_stampAt _
  | .lit _, _ => by
      simp only [ForgettableT.stampAt, ForgettableT.skel, ForgettableT.npromo,
        DerivSkel.nodes, List.map_nil, List.flatten_nil, DerivSkel.stamps, rng]
  | .mutBorrow _ hsub hf, n => by
      simp only [ForgettableT.stampAt, ForgettableT.skel, ForgettableT.npromo,
        DerivSkel.nodes, List.map_cons, List.map_nil, List.flatten_cons,
        List.flatten_nil, List.append_nil, DerivSkel.stamps_append,
        hsub.stamps_skel_stampAt n, hf.stamps_skel_stampAt (n + hsub.npromo)]
      exact (rng_add n hsub.npromo hf.npromo).symm
  | .mutBorrowEndable _ hsub, n => by
      simp only [ForgettableT.stampAt, ForgettableT.skel, ForgettableT.npromo,
        DerivSkel.nodes, List.map_cons, List.map_nil, List.flatten_cons,
        List.flatten_nil, List.append_nil, hsub.stamps_skel_stampAt n]
  | .shrBorrow _, _ => by
      simp only [ForgettableT.stampAt, ForgettableT.skel, ForgettableT.npromo,
        DerivSkel.nodes, List.map_nil, List.flatten_nil, DerivSkel.stamps, rng]
  | .mutLoan _ hf _, n => by
      simp only [ForgettableT.stampAt, ForgettableT.skel, ForgettableT.npromo,
        DerivSkel.nodes, List.map_cons, List.map_nil, List.flatten_cons,
        List.flatten_nil, List.append_nil, hf.stamps_skel_stampAt n]
  | .shrLoan _ hf _, n => by
      simp only [ForgettableT.stampAt, ForgettableT.skel, ForgettableT.npromo,
        DerivSkel.nodes, List.map_cons, List.map_nil, List.flatten_cons,
        List.flatten_nil, List.append_nil, hf.stamps_skel_stampAt n]
  | .adt _ _ _ _ _ _ hs, n => by
      simp only [ForgettableT.stampAt, ForgettableT.skel, ForgettableT.npromo,
        DerivSkel.nodes]
      refine stamps_flatten_listUpTo _ _ _ fun j hj => ?_
      /- Two *different* matchers here — one from `skel`, one from `npromo` —
         so a single `split` leaves the other one standing. -/
      split
      case _ ins_j hc =>
        split
        case _ ins_j' hc' =>
          have hins : ins_j = ins_j' := by
            rw [hc] at hc'
            simpa using hc'
          subst hins
          exact (hs j hj ins_j hc).stamps_skel_stampAt _
        case _ hno => exact absurd hc (hno ins_j)
      case _ hno =>
        split
        case _ ins_j' hc' => exact absurd hc' (hno ins_j')
        case _ =>
          simp only [DerivSkel.nodes, DerivSkel.stamps, List.map_nil, rng]
  | .cons _ _ _ _ _ hs, n => by
      simp only [ForgettableT.stampAt, ForgettableT.skel, ForgettableT.npromo,
        DerivSkel.nodes]
      exact stamps_flatten_listUpTo _ _ _ fun k hk => (hs k hk).stamps_skel_stampAt _
  | .struct _ _ _ _ _ hs, n => by
      simp only [ForgettableT.stampAt, ForgettableT.skel, ForgettableT.npromo,
        DerivSkel.nodes]
      exact stamps_flatten_listUpTo _ _ _ fun k hk => (hs k hk).stamps_skel_stampAt _
  | .bot _, _ => by
      simp only [ForgettableT.stampAt, ForgettableT.skel, ForgettableT.npromo,
        DerivSkel.nodes, List.map_nil, List.flatten_nil, DerivSkel.stamps, rng]

end

/-- **The range equation for `SubtypeT`.**  `SubtypeT.nodes` is
    `DerivSkel.nodes ∘ skel`, so this is the previous theorem read on `nodes`. -/
theorem SubtypeT.stamps_stampAt {D : DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx}
    {a b : Value} (h : SubtypeT D Δ Γ a b) (n : Nat) :
    DerivSkel.stamps (h.stampAt n).nodes = rng n h.npromo :=
  h.stamps_skel_stampAt n

/-- **The range equation for `SubtypeVT`.** -/
theorem SubtypeVT.stamps_stampAt {D : DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx}
    {p : Variance} {a b : Value} (h : SubtypeVT D Δ Γ p a b) (n : Nat) :
    DerivSkel.stamps (h.stampAt n).nodes = rng n h.npromo :=
  h.stamps_skel_stampAt n

/-- **The range equation for `ForgettableT`.** -/
theorem ForgettableT.stamps_stampAt {D : DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx}
    {inside : Bool} {v : Value} (h : ForgettableT D Δ Γ inside v) (n : Nat) :
    DerivSkel.stamps (h.stampAt n).nodes = rng n h.npromo :=
  h.stamps_skel_stampAt n

/-! ## INV-F — freshness

> **`Fresh c := (stamps c.nodes).Nodup`** — no birth stamp repeats among the
> node *occurrences* a chain holds.

This is the labelling-level analogue of `GenChain.Reachable`: established at the
entry (by the range equation above — two consecutive blocks, the second starting
where the first stopped, are disjoint *arithmetically*) and preserved by every
descent.  `Scratch/StampedFreshness.lean` §2 is the machine-checked prototype.

⚠ The transport relation is **`List.Subperm`, not `List.Sublist`** (§47.8,
§104.2): the ADT type-argument descent and the mutable-borrow promise side are
`Subperm`-only, because `SubtypeVT.reverseVariance` *swaps* the two halves of an
invariant comparison.  `Subperm` transports `Nodup`, is reflexive and transitive,
is closed under `++`, and is implied by both `Sublist` and `Perm`, so every clean
case is subsumed and the field path — which is `Sublist` throughout — needs no
amendment. -/

/-- Mapping respects `Subperm` — no injectivity needed in this direction. -/
theorem subperm_map {α β : Type} (f : α → β) {l₁ l₂ : List α}
    (h : l₁.Subperm l₂) : (l₁.map f).Subperm (l₂.map f) := by
  obtain ⟨l, hl, hs⟩ := h
  exact ⟨l.map f, hl.map f, hs.map f⟩

/-- **`Subperm` transports `Nodup` downward** — the reason INV-F can be stated
    over `Subperm` at all. -/
theorem nodup_of_subperm {α : Type} {l₁ l₂ : List α} (h : l₁.Subperm l₂)
    (hn : l₂.Nodup) : l₁.Nodup := by
  obtain ⟨l, hl, hs⟩ := h
  exact hl.nodup_iff.mp (hn.sublist hs)

/-- The birth stamps a chain holds, with multiplicity and in `nodes` order. -/
noncomputable def GenChain.stamps {D : DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx}
    {p : Variance} {a b : Value} (c : GenChain D Δ Γ p a b) : List Nat :=
  DerivSkel.stamps c.nodes

/-- **INV-F.**  *No stamp occurs twice among the chain's node occurrences.* -/
def GenChain.Fresh {D : DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx} {p : Variance}
    {a b : Value} (c : GenChain D Δ Γ p a b) : Prop := c.stamps.Nodup

/-- **The general preservation principle.**  Any descent that only *copies* and
    *erases* node occurrences — never invents one and never duplicates one —
    presents its child's nodes as a `Subperm` of the parent's, and every such
    descent preserves INV-F. -/
theorem GenChain.Fresh.of_subperm {D : DeclCtx} {Δ : TyVarCtx} {Γ Γ' : LftCtx}
    {p p' : Variance} {a b a' b' : Value} {c : GenChain D Δ Γ p a b}
    {c' : GenChain D Δ Γ' p' a' b'} (h : c'.nodes.Subperm c.nodes)
    (hf : c.Fresh) : c'.Fresh :=
  nodup_of_subperm (subperm_map DerivSkel.stamp h) hf

/-- The `Sublist` form, for the descents that have one. -/
theorem GenChain.Fresh.of_sublist {D : DeclCtx} {Δ : TyVarCtx} {Γ Γ' : LftCtx}
    {p p' : Variance} {a b a' b' : Value} {c : GenChain D Δ Γ p a b}
    {c' : GenChain D Δ Γ' p' a' b'} (h : c'.nodes.Sublist c.nodes)
    (hf : c.Fresh) : c'.Fresh :=
  GenChain.Fresh.of_subperm h.subperm hf

/-- The `⊆`-free form for a descent that moves no occurrence at all — chain
    normalisation's *merging* of two elements into one. -/
theorem GenChain.Fresh.of_nodes_eq {D : DeclCtx} {Δ : TyVarCtx} {Γ Γ' : LftCtx}
    {p p' : Variance} {a b a' b' : Value} {c : GenChain D Δ Γ p a b}
    {c' : GenChain D Δ Γ' p' a' b'} (h : c'.nodes = c.nodes) (hf : c.Fresh) :
    c'.Fresh :=
  GenChain.Fresh.of_sublist (h ▸ List.Sublist.refl _) hf

/-- **Freshness holds at the compose entry — and it is PROVED, not arranged.**
    The two derivations occupy `[0, |h₀|)` and `[|h₀|, |h₀| + |h₁|)`; the blocks
    are disjoint because the second counter starts where the first stopped, and
    each block is internally `Nodup`.  This is the chain
    `Subtype.trans_of_compose` builds (`SubtypeTTrans.lean`), and the chain
    `Reachable.entry` concludes on. -/
theorem GenChain.entry_fresh {D : DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx}
    {a b c : Value} (h₀ : SubtypeT D Δ Γ a b) (h₁ : SubtypeT D Δ Γ b c) :
    (GenChain.cons (Gen.base (.covariant (h₀.stampAt 0)))
      (.single (Gen.base (.covariant (h₁.stampAt h₀.npromo))))).Fresh := by
  have hn : (GenChain.cons (Gen.base (SubtypeVT.covariant (h₀.stampAt 0)))
      (.single (Gen.base (SubtypeVT.covariant
        (h₁.stampAt h₀.npromo))))).stamps
      = rng 0 (h₀.npromo + h₁.npromo) := by
    simp only [GenChain.stamps, GenChain.nodes, Gen.nodes,
      SubtypeVT.nodes_covariant, DerivSkel.stamps_append,
      h₀.stamps_stampAt 0, h₁.stamps_stampAt h₀.npromo]
    rw [rng_add 0 h₀.npromo h₁.npromo, Nat.zero_add]
  rw [GenChain.Fresh, hn]
  exact nodup_rng _ _

/-! ### The stamped strict drop

`DerivSkel.card_lt_card_of_subset` needs a node of the parent that is absent from
the child.  Under INV-F that is available from a **single `Subperm` fact**: if
the parent's occurrences split as `l₁ ++ x :: l₂` and the child's are a `Subperm`
of `l₁ ++ l₂` — i.e. the descent *consumes* the occurrence `x` — then `x`'s stamp
is absent from the child by `Nodup`, hence so is `x`, and the deduplicated count
drops strictly.  This is `StampedFreshness.field_descentN`, on the real
`DerivSkel`. -/

/-- **The consumed occurrence is absent from the child.**  Under INV-F the
    parent's stamp list is `stamps l₁ ++ x.stamp :: stamps l₂` and is `Nodup`, so
    `x.stamp` occurs in neither part — and the child is built entirely out of
    those two parts. -/
theorem DerivSkel.not_mem_of_fresh_of_subperm {l₁ l₂ l' : List DerivSkel}
    {x : DerivSkel} (hnd : (DerivSkel.stamps (l₁ ++ x :: l₂)).Nodup)
    (hsub : l'.Subperm (l₁ ++ l₂)) : x ∉ l' := by
  rw [show DerivSkel.stamps (l₁ ++ x :: l₂)
      = DerivSkel.stamps l₁ ++ (x.stamp :: DerivSkel.stamps l₂) from by
    simp only [DerivSkel.stamps_append, DerivSkel.stamps_cons]] at hnd
  have hx : x.stamp ∉ DerivSkel.stamps l₁ ++ DerivSkel.stamps l₂ :=
    (List.nodup_cons.mp (List.nodup_middle.mp hnd)).1
  intro hmem
  refine hx ?_
  rcases List.mem_append.mp (hsub.subset hmem) with h | h
  · exact List.mem_append_left _ (List.mem_map.mpr ⟨x, h, rfl⟩)
  · exact List.mem_append_right _ (List.mem_map.mpr ⟨x, h, rfl⟩)

/-- **The stamped strict drop, on lists.**  A descent that consumes the
    occurrence `x` out of a fresh parent strictly lowers `DerivSkel.card`. -/
theorem DerivSkel.card_lt_of_fresh {l₁ l₂ l' : List DerivSkel} {x : DerivSkel}
    (hnd : (DerivSkel.stamps (l₁ ++ x :: l₂)).Nodup)
    (hsub : l'.Subperm (l₁ ++ l₂)) :
    DerivSkel.card l' < DerivSkel.card (l₁ ++ x :: l₂) := by
  refine DerivSkel.card_lt_card_of_subset ?_
    (List.mem_append_right _ (List.mem_cons_self ..))
    (DerivSkel.not_mem_of_fresh_of_subperm hnd hsub)
  intro y hy
  rcases List.mem_append.mp (hsub.subset hy) with h | h
  · exact List.mem_append_left _ h
  · exact List.mem_append_right _ (List.mem_cons_of_mem _ h)

/-- **The stamped strict drop, on chains.**  The form the ADT field case needs:
    a fresh parent whose occurrences split around the ADT-unfolding node the
    descent consumes, and a child whose occurrences are a `Subperm` of what is
    left.  No extremal witness, no `sizeOf` argument, no "the consumed node might
    have a twin" caveat — the stamps separate the twins. -/
theorem GenChain.comp₁_lt_of_fresh {D : DeclCtx} {Δ : TyVarCtx} {Γ Γ' : LftCtx}
    {p p' : Variance} {a b a' b' : Value} {c : GenChain D Δ Γ p a b}
    {c' : GenChain D Δ Γ' p' a' b'} {l₁ l₂ : List DerivSkel} {x : DerivSkel}
    (hf : c.Fresh) (hsplit : c.nodes = l₁ ++ x :: l₂)
    (hsub : c'.nodes.Subperm (l₁ ++ l₂)) : c'.comp₁ < c.comp₁ := by
  rw [GenChain.Fresh, GenChain.stamps, hsplit] at hf
  rw [GenChain.comp₁, GenChain.comp₁, hsplit]
  exact DerivSkel.card_lt_of_fresh hf hsub

/-- **The field descent, packaged.**  A descent that consumes one occurrence out
    of a fresh chain hands its child *both* obligations `composeFuel`'s field case
    has to discharge: INV-F again, and the **strict** `comp₁` drop — from the one
    `Subperm` fact that the child's occurrences are among the parent's minus the
    consumed one.  This is `StampedFreshness.field_descentN` on the real
    `GenChain`; the box, tuple, ADT-argument, ADT-header and normalisation
    descents get the first half for free from `Fresh.of_subperm`, because they
    consume nothing and therefore claim no drop. -/
theorem GenChain.field_descent {D : DeclCtx} {Δ : TyVarCtx} {Γ Γ' : LftCtx}
    {p p' : Variance} {a b a' b' : Value} {c : GenChain D Δ Γ p a b}
    {c' : GenChain D Δ Γ' p' a' b'} {l₁ l₂ : List DerivSkel} {x : DerivSkel}
    (hf : c.Fresh) (hsplit : c.nodes = l₁ ++ x :: l₂)
    (hsub : c'.nodes.Subperm (l₁ ++ l₂)) :
    c'.Fresh ∧ c'.comp₁ < c.comp₁ := by
  refine ⟨GenChain.Fresh.of_subperm ?_ hf, GenChain.comp₁_lt_of_fresh hf hsplit hsub⟩
  rw [hsplit]
  exact hsub.trans
    (((List.Sublist.refl l₁).append (l₂.sublist_cons_self x)).subperm)

/-! ### ⚠ The reassembly builders write *distinct* stamps

§51.7 recorded a latent hazard: `SubtypeVT.consAdtV` / `.adtStructV` are the only
terms in the tree that emit **two** ADT-unfolding nodes from one call (the
`invariant` branch, whose `nodes` is the concatenation of the two halves).  Given
one `Nat` they would stamp both nodes alike and INV-F would be unprovable for any
chain holding the result — a silent violation exactly at the site the whole
stamped design exists to serve.  Both builders now take **two** stamps, and the
two theorems below are the machine-checked statement that the two stamps land in
the two distinct node heads: the stamp list of the result is `s :: … ++ s' :: …`,
so `s ≠ s'` suffices for the two heads not to collide. -/

/-- **`SubtypeVT.consAdtV` at `invariant` writes `s` into its `Subtype-Cons-Adt`
    node and `s'` into its `Subtype-Adt-Struct` node.**  The two occurrences are
    the heads of the two halves of `SubtypeVT.nodes (.invariant _ _)`. -/
theorem SubtypeVT.stamps_consAdtV_invariant {D : DeclCtx} {Δ : TyVarCtx}
    {Γ : LftCtx} {T : String} {n : Nat} {αs αs' : List (Option Lifetime)}
    {τs τs' υs τf : List Value} (s s' : Nat)
    (hadt : SubtypeVT D Δ Γ .invariant (.adt T αs τs) (.adt T αs' τs'))
    (hstruct : (D.lookup T).constructors.length = 1)
    (hn : n < (D.lookup T).constructors.length)
    (hfld : (D.lookup T).fieldTypes n αs' τs' = τf)
    (hlen : υs.length = τf.length)
    (h : ∀ k (hk : k < υs.length), SubtypeVT D Δ Γ .invariant υs[k] τf[k]) :
    ∃ l₁ l₂, DerivSkel.stamps
        (SubtypeVT.consAdtV s s' hadt hstruct hn hfld hlen h).nodes
      = (s :: l₁) ++ (s' :: l₂) := by
  have hn0 : n = 0 := by omega
  subst hn0
  simp only [SubtypeVT.consAdtV, SubtypeVT.nodes_invariant, SubtypeT.nodes,
    SubtypeT.skel, DerivSkel.nodes_unfold .consAdt rfl,
    DerivSkel.nodes_unfold .adtStruct rfl, DerivSkel.stamps_append,
    DerivSkel.stamps_cons, DerivSkel.stamp]
  exact ⟨_, _, rfl⟩

/-- **`SubtypeVT.adtStructV` at `invariant`**, the mirror: `s` into its
    `Subtype-Adt-Struct` node, `s'` into its `Subtype-Cons-Adt` node. -/
theorem SubtypeVT.stamps_adtStructV_invariant {D : DeclCtx} {Δ : TyVarCtx}
    {Γ : LftCtx} {T : String} {n : Nat} {αs αs' : List (Option Lifetime)}
    {τs τs' υs τf : List Value} (s s' : Nat)
    (hadt : SubtypeVT D Δ Γ .invariant (.adt T αs τs) (.adt T αs' τs'))
    (hstruct : (D.lookup T).constructors.length = 1)
    (hn : n < (D.lookup T).constructors.length)
    (hfld : (D.lookup T).fieldTypes n αs τs = τf)
    (hlen : τf.length = υs.length)
    (h : ∀ k (hk : k < τf.length), SubtypeVT D Δ Γ .invariant τf[k] υs[k]) :
    ∃ l₁ l₂, DerivSkel.stamps
        (SubtypeVT.adtStructV s s' hadt hstruct hn hfld hlen h).nodes
      = (s :: l₁) ++ (s' :: l₂) := by
  have hn0 : n = 0 := by omega
  subst hn0
  simp only [SubtypeVT.adtStructV, SubtypeVT.nodes_invariant, SubtypeT.nodes,
    SubtypeT.skel, DerivSkel.nodes_unfold .consAdt rfl,
    DerivSkel.nodes_unfold .adtStruct rfl, DerivSkel.stamps_append,
    DerivSkel.stamps_cons, DerivSkel.stamp]
  exact ⟨_, _, rfl⟩

end BorrowCheck.BC
