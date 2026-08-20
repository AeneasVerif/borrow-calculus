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
  /-- A `SubtypeT` node: tag, left value, right value, children. -/
  | sub : SubTag → Value → Value → List DerivSkel → DerivSkel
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
  | .refl _ => .sub .refl a b []
  | .mutBorrow _ _ _ hp hc => .sub .mutBorrow a b [hp.skel, hc.skel]
  | .shrBorrow _ _ _ _ => .sub .shrBorrow a b []
  | .mutLoan _ _ _ h => .sub .mutLoan a b [h.skel]
  | .shrLoan _ _ _ h => .sub .shrLoan a b [h.skel]
  | .box _ _ h => .sub .box a b [h.skel]
  | .tuple (τs := τs) _ _ _ hs =>
      .sub .tuple a b (listUpTo τs.length fun i hi => (hs i hi).skel)
  | .bot _ _ hf _ => .sub .bot a b [hf.skel]
  | .mutBorrowDeadRight _ _ hf _ _ => .sub .mutBorrowDeadRight a b [hf.skel]
  | .shrBorrowDeadRight _ _ hf _ => .sub .shrBorrowDeadRight a b [hf.skel]
  | .mutLoanDeadLeft _ _ _ h => .sub .mutLoanDeadLeft a b [h.skel]
  | .shrLoanDeadLeft _ _ _ h => .sub .shrLoanDeadLeft a b [h.skel]
  | .mutLoanRight _ _ h hf => .sub .mutLoanRight a b [h.skel, hf.skel]
  | .mutLoanSame _ _ h => .sub .mutLoanSame a b [h.skel]
  | .shrLoanRight _ _ h => .sub .shrLoanRight a b [h.skel]
  | .adt (τs := τs) _ _ _ _ _ hτ =>
      .sub .adt a b (listUpTo τs.length fun j hj => (hτ j hj).skel)
  | .cons (υs := υs) _ _ hadt _ hf =>
      .sub .cons a b (hadt.skel :: listUpTo υs.length fun k hk => (hf k hk).skel)
  | .consAdt (υs := υs) _ _ hadt _ _ _ hf =>
      .sub .consAdt a b (hadt.skel :: listUpTo υs.length fun k hk => (hf k hk).skel)
  | .adtStruct (τf := τf) _ _ _ hadt _ _ hf =>
      .sub .adtStruct a b (hadt.skel :: listUpTo τf.length fun k hk => (hf k hk).skel)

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
  | .sub t a b cs =>
      (if t.isUnfold then [DerivSkel.sub t a b cs] else []) ++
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
    (a b : Value) (cs : List DerivSkel) :
    (DerivSkel.sub t a b cs).nodes = (cs.map DerivSkel.nodes).flatten := by
  simp only [DerivSkel.nodes, ht, Bool.false_eq_true, if_false, List.nil_append]

/-- One-step equation for `DerivSkel.nodes` at an ADT-unfolding rule: the node
    contributes itself first, then its children's nodes. -/
theorem DerivSkel.nodes_unfold (t : SubTag) (ht : t.isUnfold = true)
    (a b : Value) (cs : List DerivSkel) :
    (DerivSkel.sub t a b cs).nodes =
      DerivSkel.sub t a b cs :: (cs.map DerivSkel.nodes).flatten := by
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

/-- Choosing one polarity of a comparison drops nodes. -/
theorem SubtypeVT.of_le_nodes_subset {D : DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx}
    {p q : Variance} {τ τ' : Value} (hpq : p ≤ q) (h : SubtypeVT D Δ Γ q τ τ') :
    (SubtypeVT.of_le hpq h).nodes ⊆ h.nodes := by
  match q, h with
  | .invariant, .invariant h₀ h₁ =>
      rw [SubtypeVT.nodes_invariant]
      show (SubtypeVT.of_both h₀ h₁).nodes ⊆ _
      cases p with
      | covariant =>
          show (SubtypeVT.covariant h₀).nodes ⊆ _
          rw [SubtypeVT.nodes_covariant]
          exact List.subset_append_left _ _
      | contravariant =>
          show (SubtypeVT.contravariant h₁).nodes ⊆ _
          rw [SubtypeVT.nodes_contravariant]
          exact List.subset_append_right _ _
      | invariant =>
          show (SubtypeVT.invariant h₀ h₁).nodes ⊆ _
          rw [SubtypeVT.nodes_invariant]
          exact List.Subset.refl _
  | .covariant, h =>
      have hp : p = .covariant := hpq
      subst hp
      exact List.Subset.refl _
  | .contravariant, h =>
      have hp : p = .contravariant := hpq
      subst hp
      exact List.Subset.refl _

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
  | .consAdt _ _ hadt _ _ _ hf => by
      simp only [SubtypeT.skel, SubtypeT.npromo,
        DerivSkel.nodes_unfold .consAdt rfl, List.map_cons, List.flatten_cons,
        List.length_cons, List.length_append, length_flatten_map_nodes_listUpTo,
        hadt.length_nodes_skel,
        sumUpTo_congr fun k hk => (hf k hk).length_nodes_skel]
      omega
  | .adtStruct _ _ _ hadt _ _ hf => by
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
  | .consAdt _ _ hadt _ _ _ hf, hΓ => by
      simp only [SubtypeT.mono, SubtypeT.skel, hadt.skel_mono hΓ,
        listUpTo_congr fun k hk => (hf k hk).skel_mono hΓ]
  | .adtStruct _ _ _ hadt _ _ hf, hΓ => by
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

/-! ## Size and the extremal witness

The field case's strict drop (§16 of `reports/report-nodes-gate-agent.md`) needs
a witness **(H2)**: a node in the parent's node set that is absent from the
child's.  §68.2 of `reports/report-main-subtype-trans-height-bound.md` forbids
hardwiring it to *the* consumed node — twins mean that node may survive — so the
witness is chosen **extremally**: a node of maximal `sizeOf` cannot appear among
strictly smaller ones.  The two facts below make that precise: every node a
skeleton reaches is no larger than the skeleton, and a node strictly larger than
every element of a list is absent from it. -/

/-- **Every ADT-unfolding node a skeleton reaches is no larger than it.**  The
    nodes of `s` are its unfolding sub-skeletons, so each is a subterm of `s` and
    hence `sizeOf`-bounded by it.  Proved by well-founded recursion on `sizeOf s`
    because `DerivSkel` is a nested inductive. -/
theorem DerivSkel.sizeOf_le_of_mem_nodes :
    ∀ (s : DerivSkel) {y : DerivSkel}, y ∈ s.nodes → sizeOf y ≤ sizeOf s
  | .sub t a b cs, y, hy => by
      simp only [DerivSkel.nodes, List.mem_append] at hy
      rcases hy with hy | hy
      · split at hy
        · rw [List.mem_singleton] at hy; subst hy; exact le_refl _
        · exact absurd hy (List.not_mem_nil)
      · rw [List.mem_flatten] at hy
        obtain ⟨l, hl, hyl⟩ := hy
        rw [List.mem_map] at hl
        obtain ⟨c, hc, rfl⟩ := hl
        have hle := DerivSkel.sizeOf_le_of_mem_nodes c hyl
        have hlt : sizeOf c < sizeOf (DerivSkel.sub t a b cs) := by
          have := List.sizeOf_lt_of_mem hc
          simp only [DerivSkel.sub.sizeOf_spec]; omega
        omega
  | .subV t v a b cs, y, hy => by
      simp only [DerivSkel.nodes, List.mem_flatten] at hy
      obtain ⟨l, hl, hyl⟩ := hy
      rw [List.mem_map] at hl
      obtain ⟨c, hc, rfl⟩ := hl
      have hle := DerivSkel.sizeOf_le_of_mem_nodes c hyl
      have hlt : sizeOf c < sizeOf (DerivSkel.subV t v a b cs) := by
        have := List.sizeOf_lt_of_mem hc
        simp only [DerivSkel.subV.sizeOf_spec]; omega
      omega
  | .forg t ins v cs, y, hy => by
      simp only [DerivSkel.nodes, List.mem_flatten] at hy
      obtain ⟨l, hl, hyl⟩ := hy
      rw [List.mem_map] at hl
      obtain ⟨c, hc, rfl⟩ := hl
      have hle := DerivSkel.sizeOf_le_of_mem_nodes c hyl
      have hlt : sizeOf c < sizeOf (DerivSkel.forg t ins v cs) := by
        have := List.sizeOf_lt_of_mem hc
        simp only [DerivSkel.forg.sizeOf_spec]; omega
      omega
  | .missing, y, hy => by
      simp only [DerivSkel.nodes] at hy
      exact absurd hy (List.not_mem_nil)
termination_by s => sizeOf s
decreasing_by
  · have := List.sizeOf_lt_of_mem hc; simp_wf; omega
  · have := List.sizeOf_lt_of_mem hc; simp_wf; omega
  · have := List.sizeOf_lt_of_mem hc; simp_wf; omega

/-- **A node strictly dominates the nodes of its children.**  Every node a child
    `c ∈ cs` reaches is a subterm of `c`, itself a strict subterm of
    `sub t a b cs`.  For an ADT-unfolding node `u = sub t a b cs`,
    `DerivSkel.nodes_unfold` lists `u` first and then exactly these child nodes,
    so `u` is strictly larger than every *other* node it reaches — which is what
    makes the consumed header an extremal witness (H2) for the field case. -/
theorem DerivSkel.sizeOf_lt_of_mem_children_nodes {t : SubTag} {a b : Value}
    {cs : List DerivSkel} {c y : DerivSkel} (hc : c ∈ cs) (hy : y ∈ c.nodes) :
    sizeOf y < sizeOf (DerivSkel.sub t a b cs) := by
  have h1 := DerivSkel.sizeOf_le_of_mem_nodes c hy
  have h2 := List.sizeOf_lt_of_mem hc
  simp only [DerivSkel.sub.sizeOf_spec]; omega

/-- **The extremal strict drop.**  A node `x ∈ l'` strictly larger than every
    element of `l ⊆ l'` is absent from `l`, so the deduplicated count drops.
    This is the instrument the field case uses: the consumed ADT-unfolding node
    (or, when it has a twin, the maximal consumed node) dominates the surviving
    children, which are all strict subterms of it. -/
theorem DerivSkel.card_lt_of_forall_sizeOf_lt {l l' : List DerivSkel}
    (h : l ⊆ l') {x : DerivSkel} (hx : x ∈ l')
    (hlt : ∀ y ∈ l, sizeOf y < sizeOf x) :
    DerivSkel.card l < DerivSkel.card l' :=
  DerivSkel.card_lt_card_of_subset h hx (fun hmem => absurd (hlt x hmem) (lt_irrefl _))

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

/-- Appending respects `⊆` componentwise. -/
theorem append_subset_append {α : Type} {l₁ l₂ r₁ r₂ : List α}
    (h₁ : l₁ ⊆ r₁) (h₂ : l₂ ⊆ r₂) : l₁ ++ l₂ ⊆ r₁ ++ r₂ := by
  intro x hx
  rcases List.mem_append.mp hx with hx | hx
  · exact List.mem_append_left _ (h₁ hx)
  · exact List.mem_append_right _ (h₂ hx)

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

end BorrowCheck.BC
