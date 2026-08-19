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

end BorrowCheck.BC
