/-
  BorrowCheck.BC.Proofs.Transitivity.GenNodes — the state's own node set.

  `SubtypeTNodes.lean` gave ADT-unfolding nodes a **context-free identity**
  (`DerivSkel`), so that a set of them is stable under `mono`.  This module puts
  that identity to work one level up: it reads the node set off the *state*
  itself — the chain's elements and whatever else the state carries — with no
  carried root list and no covering invariant.

  That is the design change.  `comp₁` used to be `Roots.npromo rs`, a **sum**
  over a list of root derivations carried alongside the chain, related to the
  chain by `Roots.Covers` / `GenChain.Rooted`.  §32 and §64.2 of the reports
  showed no such list can work: the `Subtype-MutableBorrow` sandwich duplicates a
  derivation into two chain positions, so the accounting must tolerate
  duplication, while the ADT field descent consumes a node exactly, so it must be
  exact; and a `.subst` element passes its roots through a descent *unchanged*,
  so the two lists are equal and no split of the list is sound.

  Reading the nodes off the state dissolves both.  Duplication collapses because
  the charge is a cardinality; and a descent that leaves a `.subst` element's
  premises alone gives *equal* node lists, which is the trivial case of `⊆` and
  exactly the right answer for a descent that consumes nothing.

  Contents:
  * `flatMapUpTo`, the `List`-valued family iterator matching `Roots.ofFamL`;
  * `Gen.nodes`, `FGen.nodes`, `GenChain.nodes`, mirroring `Gen.roots` and
    `GenChain.roots` clause for clause;
  * the bridge lemmas `Roots.npromo g.roots = g.nodes.length` and its chain
    companion — the check that the mirror is faithful and not merely plausible;
  * `Gen.nodes_mono`, `FGen.nodes_mono`, `GenChain.nodes_mono`;
  * `GenChain.comp₁` and `GenChain.comp₁_mono`.

  ⚠ Nothing here changes `SubtypeTMeasure.lean`'s `comp₁`, `Roots.Covers`,
  `GenChain.Rooted` or `composeFuel`.  The new charge is built **alongside** the
  old one.
-/
import BorrowCheck.BC.Proofs.Transitivity.SubtypeTNodes
import BorrowCheck.BC.Proofs.Transitivity.SubtypeTRoots
import BorrowCheck.BC.Proofs.Transitivity.Step.Shapes
import BorrowCheck.BC.Proofs.Transitivity.Step.Adt

namespace BorrowCheck.BC

/-! ## The family iterator

`Gen.roots` folds a `subst` element's premise family with `Roots.ofFamL`, which
concatenates from index `n - 1` down to `0`.  `flatMapUpTo` is the same fold at
`List DerivSkel`, in the same order, so the bridge lemma below is a clause-wise
comparison and not a permutation argument. -/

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

/-! ## The nodes a state holds

Clause for clause the mirror of `Gen.roots` / `GenChain.roots`
(`SubtypeTRoots.lean`):

* `base` contributes its derivation's nodes;
* `subst` contributes the nodes of **every** premise of its family, both halves,
  reading no polarity — as `Gen.roots` does through `Roots.ofFamL … Root.ofV`;
* `declSub` contributes nothing: its justification lives in `Prop`, so it holds
  no derivation at all, which is why `Gen.roots` is `[]` there;
* `flip` is a reading of its argument, and `both` holds two elements. -/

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

/-! ## The bridge

These are the checks that `nodes` mirrors `roots` faithfully rather than
approximately: the number of nodes collected is exactly the number `npromo`
counts over the roots the same element holds. -/

/-- A chain element's nodes are exactly what its `npromo` counts. -/
theorem Gen.nodes_length {D : DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx}
    {p : Variance} {a b : Value} :
    ∀ g : Gen D Δ Γ p a b, g.nodes.length = g.npromo
  | .base h => h.nodes_length
  | .subst _ _ _ _ _ _ _ _ _ _ _ _ ps => by
      simp only [Gen.nodes, Gen.npromo, length_flatMapUpTo]
      exact sumUpTo_congr fun i hi => (ps i hi).nodes_length
  | .declSub _ _ _ _ _ _ _ _ _ _ _ _ _ => rfl
  | .flip g => g.nodes_length
  | .both g g' => by
      simp only [Gen.nodes, Gen.npromo, List.length_append, g.nodes_length,
        g'.nodes_length]

/-- **The bridge lemma for elements.**  The nodes read off the element are
    exactly the nodes `Roots.npromo` counts over the roots it holds. -/
theorem Gen.npromo_roots {D : DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx}
    {p : Variance} {a b : Value} :
    ∀ g : Gen D Δ Γ p a b, Roots.npromo g.roots = g.nodes.length
  | .base h => by
      simp only [Gen.roots, Gen.nodes, Roots.npromo_ofV, h.nodes_length]
  | .subst _ _ _ _ _ _ _ _ _ _ _ _ ps => by
      simp only [Gen.roots, Gen.nodes, Roots.npromo_ofFamL, length_flatMapUpTo]
      exact sumUpTo_congr fun i hi => by
        simp only [Roots.npromo_ofV, (ps i hi).nodes_length]
  | .declSub _ _ _ _ _ _ _ _ _ _ _ _ _ => rfl
  | .flip g => g.npromo_roots
  | .both g g' => by
      simp only [Gen.roots, Gen.nodes, Roots.npromo_append, List.length_append,
        g.npromo_roots, g'.npromo_roots]

/-- A symbolic forgettability element's nodes are exactly what its `npromo`
    counts. -/
theorem FGen.nodes_length {D : DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx}
    {ins : Bool} {v : Value} :
    ∀ f : FGen D Δ Γ ins v, f.nodes.length = f.npromo
  | .base h => h.nodes_length
  | .subst _ _ _ _ _ _ _ _ _ _ qs _ => by
      simp only [FGen.nodes, FGen.npromo, length_flatMapUpTo]
      refine sumUpTo_congr fun i hi => ?_
      split
      case _ ins_i hc =>
        split
        case _ ins_i' hc' =>
          have hins : ins_i = ins_i' := by
            rw [hc] at hc'
            simpa using hc'
          subst hins
          exact (qs i hi ins_i hc).nodes_length
        case _ hno => exact absurd hc (hno ins_i)
      case _ hno =>
        split
        case _ ins_i' hc' => exact absurd hc' (hno ins_i')
        case _ => simp only [List.length_nil]

/-- **The bridge lemma for chains.** -/
theorem GenChain.npromo_roots {D : DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx}
    {p : Variance} {a b : Value} :
    ∀ c : GenChain D Δ Γ p a b, Roots.npromo c.roots = c.nodes.length
  | .single g => g.npromo_roots
  | .cons g c => by
      simp only [GenChain.roots, GenChain.nodes, Roots.npromo_append,
        List.length_append, g.npromo_roots, c.npromo_roots]

/-! ## Weakening does not move the node set

Directly from `SubtypeVT.nodes_mono` / `ForgettableT.nodes_mono`: `Gen.mono`,
`FGen.mono` and `GenChain.mono` rebuild an element constructor for constructor,
replacing each held derivation by its weakening, and a weakening has the same
skeleton. -/

/-- Context weakening does not change the nodes a chain element holds. -/
theorem Gen.nodes_mono {D : DeclCtx} {Δ : TyVarCtx} {Γ Γ' : LftCtx}
    {p : Variance} {a b : Value} :
    ∀ (g : Gen D Δ Γ p a b) (hΓ : Ctx.Le Γ Γ'), (g.mono hΓ).nodes = g.nodes
  | .base h, hΓ => by
      simp only [Gen.mono, Gen.nodes, h.nodes_mono hΓ]
  | .subst _ _ _ _ _ _ _ _ _ _ _ _ ps, hΓ => by
      simp only [Gen.mono, Gen.nodes]
      exact flatMapUpTo_congr fun i hi => (ps i hi).nodes_mono hΓ
  | .declSub _ _ _ _ _ _ _ _ _ _ _ _ _, _ => rfl
  | .flip g, hΓ => by
      simp only [Gen.mono, Gen.nodes, g.nodes_mono hΓ]
  | .both g g', hΓ => by
      simp only [Gen.mono, Gen.nodes, g.nodes_mono hΓ, g'.nodes_mono hΓ]

/-- Context weakening does not change the nodes a symbolic forgettability
    element holds. -/
theorem FGen.nodes_mono {D : DeclCtx} {Δ : TyVarCtx} {Γ Γ' : LftCtx}
    {ins : Bool} {v : Value} :
    ∀ (f : FGen D Δ Γ ins v) (hΓ : Ctx.Le Γ Γ'), (f.mono hΓ).nodes = f.nodes
  | .base h, hΓ => by
      simp only [FGen.mono, FGen.nodes, h.nodes_mono hΓ]
  | .subst _ _ _ _ _ _ _ _ _ _ qs _, hΓ => by
      simp only [FGen.mono, FGen.nodes]
      refine flatMapUpTo_congr fun i hi => ?_
      split
      case _ ins_i hc => exact (qs i hi ins_i hc).nodes_mono hΓ
      case _ => rfl

/-- **Weakening is free.**  Context weakening does not change the nodes a chain
    holds, so the new `comp₁` is invariant under `GenChain.mono`. -/
theorem GenChain.nodes_mono {D : DeclCtx} {Δ : TyVarCtx} {Γ Γ' : LftCtx}
    {p : Variance} {a b : Value} :
    ∀ (c : GenChain D Δ Γ p a b) (hΓ : Ctx.Le Γ Γ'), (c.mono hΓ).nodes = c.nodes
  | .single g, hΓ => by
      simp only [GenChain.mono, GenChain.nodes, g.nodes_mono hΓ]
  | .cons g c, hΓ => by
      simp only [GenChain.mono, GenChain.nodes, g.nodes_mono hΓ, c.nodes_mono hΓ]

/-! ## The charge -/

/-- **The new `comp₁`.**  The number of *distinct* ADT-unfolding nodes the chain
    holds — a set, not a sum, and a function of the state alone. -/
noncomputable def GenChain.comp₁ {D : DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx}
    {p : Variance} {a b : Value} (c : GenChain D Δ Γ p a b) : Nat :=
  DerivSkel.card c.nodes

/-- Weakening the context does not change the charge. -/
theorem GenChain.comp₁_mono {D : DeclCtx} {Δ : TyVarCtx} {Γ Γ' : LftCtx}
    {p : Variance} {a b : Value} (c : GenChain D Δ Γ p a b) (hΓ : Ctx.Le Γ Γ') :
    (c.mono hΓ).comp₁ = c.comp₁ :=
  congrArg DerivSkel.card (c.nodes_mono hΓ)

/-! ## The descents never raise the charge

§32.2's fatal obstruction was that a `.subst` element passes its roots through a
descent **unchanged**, so a split of a carried list was unsound.  Under a
set-valued charge read off the state that equality is not an obstruction: it is
the trivial case of `⊆`, and equal node sets give an equal `comp₁`, which is
exactly right for a descent that consumes nothing.

The three descents below are the ones §32.2 named.  Each gives
`result.nodes ⊆ input.nodes`, hence `comp₁` never rises across it, by
`DerivSkel.card_le_card_of_subset`. -/

/-- Casting a chain element's endpoints does not touch what it holds. -/
theorem Gen.cast_nodes {D : DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx} {p : Variance}
    {x x' y y' : Value} (hx : x = x') (hy : y = y') (g : Gen D Δ Γ p x y) :
    (Gen.cast hx hy g).1.nodes = g.nodes := by
  subst hx; subst hy; rfl

/-- The same for `Gen.castRoots`. -/
theorem Gen.castRoots_nodes {D : DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx}
    {p : Variance} {x x' y y' : Value} (hx : x = x') (hy : y = y')
    (g : Gen D Δ Γ p x y) : (Gen.castRoots hx hy g).1.nodes = g.nodes := by
  subst hx; subst hy; rfl

/-! ### `Gen.substArg`

The easiest of the three, and the one §32.2 said was fatal: descending into a
type argument of a substitution block returns a block over the *same* premise
family, so the nodes are **equal**. -/

/-- Descending into a type argument of a substitution block keeps the premise
    family, hence the node list, exactly. -/
theorem Gen.substArg_nodes {D : DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx}
    {p : Variance} {T_d : TypeDecl} {U : String} {βs : List (Option Lifetime)}
    {σs : List Value} {αs αs' : List (Option Lifetime)} {τs τs' : List Value}
    (hv : WfVariance D false p T_d (.adt U βs σs))
    (hwf : (Value.adt U βs σs).WellFormed D T_d.boundTyVarCtx)
    (hα : ∀ l (hl : l < T_d.lifetimes.length),
      LftComp Γ (T_d.lifetimes[l]).variance
        (T_d.lftArg αs (T_d.lifetimes[l]).name)
        (T_d.lftArg αs' (T_d.lifetimes[l]).name))
    (hτsh : ∀ j (hj : j < T_d.typeVars.length),
      SharedSubtypeV D Δ Γ (T_d.typeVars[j]).variance
        ((T_d.tyArg τs (T_d.typeVars[j]).name).getD (.var (T_d.typeVars[j]).name))
        ((T_d.tyArg τs' (T_d.typeVars[j]).name).getD (.var (T_d.typeVars[j]).name)))
    (hok : SubstWfOk D T_d Δ τs τs')
    (ps : ∀ i, i < T_d.typeVars.length →
      SubtypeVT D Δ Γ (T_d.tyVarVariance i)
        ((T_d.tyArg τs (T_d.tyVarName i)).getD (.var (T_d.tyVarName i)))
        ((T_d.tyArg τs' (T_d.tyVarName i)).getD (.var (T_d.tyVarName i))))
    (j : Nat) (hj : j < (σs.map (Value.substDecl T_d αs τs)).length)
    (hj' : j < (σs.map (Value.substDecl T_d αs' τs')).length) :
    (Gen.substArg hv hwf hα hτsh hok ps j hj hj').1.nodes =
      flatMapUpTo T_d.typeVars.length fun i hi => (ps i hi).nodes := by
  simp only [Gen.substArg, Gen.castRoots_nodes, Gen.nodes]

/-- **`Gen.substArg` never raises the charge.**  The argument element's nodes are
    those of the block it came from — the equality §32.2 read as fatal, and which
    a set-valued charge reads as "this descent consumes nothing". -/
theorem Gen.substArg_nodes_subset {D : DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx}
    {p : Variance} {T_d : TypeDecl} {U : String} {βs : List (Option Lifetime)}
    {σs : List Value} {αs αs' : List (Option Lifetime)} {τs τs' : List Value}
    (hv : WfVariance D false p T_d (.adt U βs σs))
    (hwf : (Value.adt U βs σs).WellFormed D T_d.boundTyVarCtx)
    (har : (Value.adt U βs σs).ArityOk D)
    (hα : ∀ l (hl : l < T_d.lifetimes.length),
      LftComp Γ (T_d.lifetimes[l]).variance
        (T_d.lftArg αs (T_d.lifetimes[l]).name)
        (T_d.lftArg αs' (T_d.lifetimes[l]).name))
    (hτsh : ∀ j (hj : j < T_d.typeVars.length),
      SharedSubtypeV D Δ Γ (T_d.typeVars[j]).variance
        ((T_d.tyArg τs (T_d.typeVars[j]).name).getD (.var (T_d.typeVars[j]).name))
        ((T_d.tyArg τs' (T_d.typeVars[j]).name).getD (.var (T_d.typeVars[j]).name)))
    (hok : SubstWfOk D T_d Δ τs τs')
    (ps : ∀ i, i < T_d.typeVars.length →
      SubtypeVT D Δ Γ (T_d.tyVarVariance i)
        ((T_d.tyArg τs (T_d.tyVarName i)).getD (.var (T_d.tyVarName i)))
        ((T_d.tyArg τs' (T_d.tyVarName i)).getD (.var (T_d.tyVarName i))))
    (j : Nat) (hj : j < (σs.map (Value.substDecl T_d αs τs)).length)
    (hj' : j < (σs.map (Value.substDecl T_d αs' τs')).length) :
    (Gen.substArg hv hwf hα hτsh hok ps j hj hj').1.nodes ⊆
      (Gen.subst T_d (.adt U βs σs) αs αs' τs τs' hv hwf har hα hτsh hok ps).nodes := by
  rw [Gen.substArg_nodes]
  simp only [Gen.nodes]
  exact List.Subset.refl _

/-- Appending respects `⊆` componentwise. -/
theorem append_subset_append {α : Type} {l₁ l₂ r₁ r₂ : List α}
    (h₁ : l₁ ⊆ r₁) (h₂ : l₂ ⊆ r₂) : l₁ ++ l₂ ⊆ r₁ ++ r₂ := by
  intro x hx
  rcases List.mem_append.mp hx with hx | hx
  · exact List.mem_append_left _ (h₁ hx)
  · exact List.mem_append_right _ (h₂ hx)

/-! ### `Gen.asBox?` -/

/-- `Subtype-Refl` holds no ADT-unfolding node. -/
theorem SubtypeT.nodes_refl {D : DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx}
    {v₀ τ : Value} (h : v₀ = τ) :
    (SubtypeT.refl (D := D) (Δ := Δ) (Γ := Γ) h).nodes = [] := by
  simp only [SubtypeT.nodes, SubtypeT.skel, DerivSkel.nodes_ordinary .refl rfl,
    List.map_nil, List.flatten_nil]

/-- `Subtype-Box` holds exactly its premise's nodes. -/
theorem SubtypeT.nodes_box {D : DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx}
    {v₀ v₁ τ τ' : Value} (h₀ : v₀ = .box τ) (h₁ : v₁ = .box τ')
    (h : SubtypeT D Δ Γ τ τ') : (SubtypeT.box h₀ h₁ h).nodes = h.nodes := by
  simp only [SubtypeT.nodes, SubtypeT.skel, DerivSkel.nodes_ordinary .box rfl,
    List.map_cons, List.map_nil, List.flatten_cons, List.flatten_nil,
    List.append_nil]

/-- Descending a box keeps only nodes that were already there: `Subtype-Box`
    returns its own premise, and `Subtype-Refl` builds a fresh `Subtype-Refl`,
    which holds none. -/
theorem SubtypeT.descBox_nodes_subset {D : DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx}
    {τ τ' : Value} (h : SubtypeT D Δ Γ (.box τ) (.box τ')) :
    h.descBox.1.nodes ⊆ h.nodes := by
  cases h with
  | refl heq =>
      injection heq with hτ
      subst hτ
      have hd : (SubtypeT.descBox (SubtypeT.refl heq)).1
          = SubtypeT.refl (D := D) (Δ := Δ) (Γ := Γ) (v₀ := τ) (τ := τ) rfl := rfl
      rw [hd]
      simp only [SubtypeT.nodes_refl]
      exact List.Subset.refl _
  | box hv hv' h' =>
      injection hv with hτ
      injection hv' with hτ'
      subst hτ
      subst hτ'
      have hd : (SubtypeT.descBox (SubtypeT.box hv hv' h')).1 = h' := rfl
      rw [hd, SubtypeT.nodes_box]
      exact List.Subset.refl _
  | _ => exfalso; simp_all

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

/-- The `SubtypeVT` companion of `SubtypeT.descBox_nodes_subset`. -/
theorem SubtypeVT.descBox_nodes_subset {D : DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx}
    {p : Variance} {τ τ' : Value} (h : SubtypeVT D Δ Γ p (.box τ) (.box τ')) :
    h.descBox.1.nodes ⊆ h.nodes := by
  cases h with
  | covariant h₀ =>
      have hd : (SubtypeVT.descBox (SubtypeVT.covariant h₀)).1
          = SubtypeVT.covariant h₀.descBox.1 := rfl
      rw [hd, SubtypeVT.nodes_covariant, SubtypeVT.nodes_covariant]
      exact h₀.descBox_nodes_subset
  | contravariant h₀ =>
      have hd : (SubtypeVT.descBox (SubtypeVT.contravariant h₀)).1
          = SubtypeVT.contravariant h₀.descBox.1 := rfl
      rw [hd, SubtypeVT.nodes_contravariant, SubtypeVT.nodes_contravariant]
      exact h₀.descBox_nodes_subset
  | invariant h₀ h₁ =>
      have hd : (SubtypeVT.descBox (SubtypeVT.invariant h₀ h₁)).1
          = SubtypeVT.invariant h₀.descBox.1 h₁.descBox.1 := rfl
      rw [hd, SubtypeVT.nodes_invariant, SubtypeVT.nodes_invariant]
      exact append_subset_append h₀.descBox_nodes_subset h₁.descBox_nodes_subset

/-- Descending a real chain element into a box keeps only nodes it already
    held. -/
theorem Gen.baseBox_nodes_subset {D : DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx}
    {p : Variance} {a b τ τ' : Value} (h : SubtypeVT D Δ Γ p a b)
    (ha : a = .box τ) (hb : b = .box τ') (hnr : h.isReflB = false) :
    (Gen.baseBox h ha hb hnr).1.nodes ⊆ (Gen.base h).nodes := by
  subst ha
  subst hb
  have hd : (Gen.baseBox h rfl rfl hnr).1 = Gen.base h.descBox.1 := rfl
  rw [hd]
  simp only [Gen.nodes]
  exact h.descBox_nodes_subset

/-- **`Gen.asBox?` never raises the charge.** -/
theorem Gen.asBox?_nodes_subset {D : DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx}
    {p : Variance} {a b : Value} (g : Gen D Δ Γ p a b) (hnr : g.isRefl? = none) :
    ∀ w ∈ g.asBox? hnr, w.2.2.2.2.1.nodes ⊆ g.nodes := by
  intro w hw
  cases g with
  | base h =>
      simp only [Gen.asBox?] at hw
      split at hw
      case _ =>
          rw [Option.mem_def] at hw
          exact absurd hw (by simp)
      case _ v hv =>
          rw [Option.mem_def] at hw
          injection hw with hw'
          subst hw'
          exact Gen.baseBox_nodes_subset h v.2.2.1.down v.2.2.2.down
            (Gen.isReflB_of_isRefl?_none hnr)
  | subst T_d σ αs αs' τs τs' hv hwf har hα hτsh hok ps =>
      cases σ with
      | box σ₀ =>
          rw [Option.mem_def] at hw
          simp only [Gen.asBox?] at hw
          injection hw with hw'
          subst hw'
          simp only [Gen.nodes]
          exact List.Subset.refl _
      | _ => simp [Gen.asBox?] at hw
  | declSub T_d σ_c σ_p Γ_d αs τs hD hsub hok har_c har_p hwc hwp =>
      cases σ_c with
      | box c₀ =>
          cases σ_p with
          | box p₀ =>
              rw [Option.mem_def] at hw
              simp only [Gen.asBox?] at hw
              injection hw with hw'
              subst hw'
              simp only [Gen.nodes]
              exact List.Subset.refl _
          | _ => simp [Gen.asBox?] at hw
      | _ => simp [Gen.asBox?] at hw
  | flip g₀ => simp [Gen.asBox?] at hw
  | both g₀ g₁ => simp [Gen.asBox?] at hw

/-- Moving a chain's left endpoint along an equation does not touch what it
    holds. -/
theorem GenChain.castStart_nodes {D : DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx}
    {p : Variance} {x y b : Value} (h : x = y) (c : GenChain D Δ Γ p y b) :
    (GenChain.castStart h c).1.nodes = c.nodes := by
  subst h
  rfl

/-- **The box descent never raises the charge**, at the chain level. -/
theorem GenChain.asBox?_nodes_subset {D : DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx}
    {p : Variance} :
    ∀ {a b : Value} (c : GenChain D Δ Γ p a b) (hnr : c.NoRefl) w,
      w ∈ c.asBox? hnr → w.2.2.2.2.1.nodes ⊆ c.nodes
  | _, _, .single g, hnr, w, hw => by
      simp only [GenChain.asBox?] at hw
      split at hw
      case _ =>
          rw [Option.mem_def] at hw
          exact absurd hw (by simp)
      case _ v hv =>
          rw [Option.mem_def] at hw
          injection hw with hw'
          subst hw'
          simp only [GenChain.nodes]
          exact Gen.asBox?_nodes_subset g hnr v (by rw [Option.mem_def]; exact hv)
  | _, _, .cons g c, hnr, w, hw => by
      simp only [GenChain.asBox?] at hw
      split at hw
      case _ u v hu hv =>
          rw [Option.mem_def] at hw
          injection hw with hw'
          subst hw'
          simp only [GenChain.nodes, GenChain.castStart_nodes]
          exact append_subset_append
            (Gen.asBox?_nodes_subset g hnr.1 u (by rw [Option.mem_def]; exact hu))
            (GenChain.asBox?_nodes_subset c hnr.2 v
              (by rw [Option.mem_def]; exact hv))
      case _ =>
          rw [Option.mem_def] at hw
          exact absurd hw (by simp)

/-! ### `Gen.asTuple?` -/

/-- Every entry of a family iteration is in the list it builds. -/
theorem mem_listUpTo {α : Type} :
    ∀ {n : Nat} (f : (i : Nat) → i < n → α) (i : Nat) (hi : i < n),
      f i hi ∈ listUpTo n f := by
  intro n
  induction n with
  | zero => intro _ _ hi; omega
  | succ n ih =>
      intro f i hi
      rcases Nat.lt_succ_iff_lt_or_eq.mp hi with h | h
      · exact List.mem_cons_of_mem _
          (ih (fun i hi => f i (Nat.lt_succ_of_lt hi)) i h)
      · subst h
        exact List.mem_cons_self

/-- A single component's nodes are among the family's. -/
theorem subset_flatten_map_nodes_listUpTo {n : Nat}
    (f : (i : Nat) → i < n → DerivSkel) (i : Nat) (hi : i < n) :
    (f i hi).nodes ⊆ ((listUpTo n f).map DerivSkel.nodes).flatten := by
  intro x hx
  refine List.mem_flatten.mpr ⟨(f i hi).nodes, ?_, hx⟩
  exact List.mem_map.mpr ⟨f i hi, mem_listUpTo f i hi, rfl⟩

/-- A component of `Subtype-Tuple` holds only nodes the tuple node holds. -/
theorem SubtypeT.nodes_tuple_subset {D : DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx}
    {v₀ v₁ : Value} {τs τs' : List Value} (h₀ : v₀ = .tuple τs)
    (h₁ : v₁ = .tuple τs') (hlen : τs.length = τs'.length)
    (hs : ∀ i (hi : i < τs.length), SubtypeT D Δ Γ τs[i] τs'[i])
    (i : Nat) (hi : i < τs.length) :
    (hs i hi).nodes ⊆ (SubtypeT.tuple h₀ h₁ hlen hs).nodes := by
  simp only [SubtypeT.nodes, SubtypeT.skel,
    DerivSkel.nodes_ordinary .tuple rfl]
  exact subset_flatten_map_nodes_listUpTo (fun j hj => (hs j hj).skel) i hi

/-- Descending a tuple keeps only nodes that were already there. -/
theorem SubtypeT.descTuple_nodes_subset {D : DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx}
    {σs σs' : List Value} (h : SubtypeT D Δ Γ (.tuple σs) (.tuple σs'))
    (i : Nat) (hi : i < σs.length) (hi' : i < σs'.length) :
    (h.descTuple.2.1 i hi hi').nodes ⊆ h.nodes := by
  cases h with
  | refl heq =>
      injection heq with hσ
      subst hσ
      have hd : (SubtypeT.descTuple (SubtypeT.refl heq)).2.1 i hi hi'
          = SubtypeT.refl (D := D) (Δ := Δ) (Γ := Γ) (v₀ := σs[i]) (τ := σs[i])
              rfl := rfl
      rw [hd, SubtypeT.nodes_refl]
      exact List.nil_subset _
  | tuple hv hv' hlen hs =>
      injection hv with hσ
      injection hv' with hσ'
      subst hσ
      subst hσ'
      have hd : (SubtypeT.descTuple (SubtypeT.tuple hv hv' hlen hs)).2.1 i hi hi'
          = hs i hi := rfl
      rw [hd]
      exact SubtypeT.nodes_tuple_subset hv hv' hlen hs i hi
  | _ => exfalso; simp_all

/-- The `SubtypeVT` companion. -/
theorem SubtypeVT.descTuple_nodes_subset {D : DeclCtx} {Δ : TyVarCtx}
    {Γ : LftCtx} {p : Variance} {σs σs' : List Value}
    (h : SubtypeVT D Δ Γ p (.tuple σs) (.tuple σs'))
    (i : Nat) (hi : i < σs.length) (hi' : i < σs'.length) :
    (h.descTuple.2.1 i hi hi').nodes ⊆ h.nodes := by
  cases h with
  | covariant h₀ =>
      have hd : (SubtypeVT.descTuple (SubtypeVT.covariant h₀)).2.1 i hi hi'
          = SubtypeVT.covariant (h₀.descTuple.2.1 i hi hi') := rfl
      rw [hd, SubtypeVT.nodes_covariant, SubtypeVT.nodes_covariant]
      exact h₀.descTuple_nodes_subset i hi hi'
  | contravariant h₀ =>
      have hd : (SubtypeVT.descTuple (SubtypeVT.contravariant h₀)).2.1 i hi hi'
          = SubtypeVT.contravariant (h₀.descTuple.2.1 i hi' hi) := rfl
      rw [hd, SubtypeVT.nodes_contravariant, SubtypeVT.nodes_contravariant]
      exact h₀.descTuple_nodes_subset i hi' hi
  | invariant h₀ h₁ =>
      have hd : (SubtypeVT.descTuple (SubtypeVT.invariant h₀ h₁)).2.1 i hi hi'
          = SubtypeVT.invariant (h₀.descTuple.2.1 i hi hi')
              (h₁.descTuple.2.1 i hi' hi) := rfl
      rw [hd, SubtypeVT.nodes_invariant, SubtypeVT.nodes_invariant]
      exact append_subset_append (h₀.descTuple_nodes_subset i hi hi')
        (h₁.descTuple_nodes_subset i hi' hi)

/-- Descending a real chain element into a tuple keeps only nodes it already
    held. -/
theorem Gen.baseTuple_nodes_subset {D : DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx}
    {p : Variance} {a b : Value} {σs σs' : List Value}
    (h : SubtypeVT D Δ Γ p a b) (ha : a = .tuple σs) (hb : b = .tuple σs')
    (hnr : h.isReflB = false) (i : Nat) (hi : i < σs.length)
    (hi' : i < σs'.length) :
    ((Gen.baseTuple h ha hb hnr).2.1 i hi hi').nodes ⊆ (Gen.base h).nodes := by
  subst ha
  subst hb
  have hd : ((Gen.baseTuple h rfl rfl hnr).2.1 i hi hi')
      = Gen.base (h.descTuple.2.1 i hi hi') := rfl
  rw [hd]
  simp only [Gen.nodes]
  exact h.descTuple_nodes_subset i hi hi'

/-- **`Gen.asTuple?` never raises the charge.** -/
theorem Gen.asTuple?_nodes_subset {D : DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx}
    {p : Variance} {a b : Value} (g : Gen D Δ Γ p a b) (hnr : g.isRefl? = none) :
    ∀ w ∈ g.asTuple? hnr, ∀ i (hi : i < w.1.length) (hi' : i < w.2.1.length),
      (w.2.2.2.2.2.1 i hi hi').nodes ⊆ g.nodes := by
  intro w hw i hi hi'
  cases g with
  | base h =>
      simp only [Gen.asTuple?] at hw
      split at hw
      case _ =>
          rw [Option.mem_def] at hw
          exact absurd hw (by simp)
      case _ v hv =>
          rw [Option.mem_def] at hw
          injection hw with hw'
          subst hw'
          exact Gen.baseTuple_nodes_subset h v.2.2.1.down v.2.2.2.down
            (Gen.isReflB_of_isRefl?_none hnr) i hi hi'
  | subst T_d σ αs αs' τs τs' hv hwf har hα hτsh hok ps =>
      cases σ with
      | tuple σs₀ =>
          rw [Option.mem_def] at hw
          simp only [Gen.asTuple?] at hw
          injection hw with hw'
          subst hw'
          rw [Gen.cast_nodes]
          simp only [Gen.nodes]
          exact List.Subset.refl _
      | _ => simp [Gen.asTuple?] at hw
  | declSub T_d σ_c σ_p Γ_d αs τs hD hsub hok har_c har_p hwc hwp =>
      cases σ_c with
      | tuple cs =>
          cases σ_p with
          | tuple qs =>
              rw [Option.mem_def] at hw
              simp only [Gen.asTuple?] at hw
              injection hw with hw'
              subst hw'
              rw [Gen.cast_nodes]
              simp only [Gen.nodes]
              exact List.Subset.refl _
          | _ => simp [Gen.asTuple?] at hw
      | _ => simp [Gen.asTuple?] at hw
  | flip g₀ => simp [Gen.asTuple?] at hw
  | both g₀ g₁ => simp [Gen.asTuple?] at hw

/-- Consing a tuple descent: the component chain of `cons g c` is the component
    element of `g` followed by the component chain of `c`. -/
theorem GenChain.consTupleAux_nodes {D : DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx}
    {p : Variance} {a m b : Value} (g : Gen D Δ Γ p a m) (c : GenChain D Δ Γ p m b)
    {σs σm σm' σs' : List Value} (hmm : σm = σm')
    (hlen₁ : σs.length = σm.length) (hlen₂ : σm'.length = σs'.length)
    (gs : ∀ i (hi : i < σs.length) (hi' : i < σm.length), Gen D Δ Γ p σs[i] σm[i])
    (hgs : ∀ i (hi : i < σs.length) (hi' : i < σm.length),
      Descends (gs i hi hi').measure g.measure ∧
        ∀ s ∈ (gs i hi hi').roots, Roots.Covers g.roots s)
    (cs : ∀ i (hi : i < σm'.length) (hi' : i < σs'.length),
      GenChain D Δ Γ p σm'[i] σs'[i])
    (hcs : ∀ i (hi : i < σm'.length) (hi' : i < σs'.length),
      Descends (cs i hi hi').measure c.measure ∧
        ∀ s ∈ (cs i hi hi').roots, Roots.Covers c.roots s)
    (i : Nat) (hi : i < σs.length) (hi' : i < σs'.length)
    (hm : i < σm.length) (hm' : i < σm'.length) :
    ((GenChain.consTupleAux g c hmm hlen₁ hlen₂ gs hgs cs hcs).1 i hi hi').nodes =
      (gs i hi hm).nodes ++ (cs i hm' hi').nodes := by
  subst hmm
  have hd : (GenChain.consTupleAux g c rfl hlen₁ hlen₂ gs hgs cs hcs).1 i hi hi'
      = GenChain.cons (gs i hi hm) (cs i hm' hi') := rfl
  rw [hd]
  simp only [GenChain.nodes]

/-- **The tuple descent never raises the charge**, at the chain level. -/
theorem GenChain.asTuple?_nodes_subset {D : DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx}
    {p : Variance} :
    ∀ {a b : Value} (c : GenChain D Δ Γ p a b) (hnr : c.NoRefl) w,
      w ∈ c.asTuple? hnr → ∀ i (hi : i < w.1.length) (hi' : i < w.2.1.length),
        (w.2.2.2.2.2.1 i hi hi').nodes ⊆ c.nodes
  | _, _, .single g, hnr, w, hw, i, hi, hi' => by
      simp only [GenChain.asTuple?] at hw
      split at hw
      case _ =>
          rw [Option.mem_def] at hw
          exact absurd hw (by simp)
      case _ v hv =>
          rw [Option.mem_def] at hw
          injection hw with hw'
          subst hw'
          simp only [GenChain.nodes]
          exact Gen.asTuple?_nodes_subset g hnr v
            (by rw [Option.mem_def]; exact hv) i hi hi'
  | _, _, .cons g c, hnr, w, hw, i, hi, hi' => by
      simp only [GenChain.asTuple?] at hw
      split at hw
      case _ u v hu hv =>
          rw [Option.mem_def] at hw
          injection hw with hw'
          subst hw'
          dsimp only at hi hi'
          have hm : i < u.2.1.length := by
            have := u.2.2.2.2.1
            omega
          have hm' : i < v.1.length := by
            have := v.2.2.2.2.1
            omega
          rw [GenChain.consTupleAux_nodes (hm := hm) (hm' := hm')]
          simp only [GenChain.nodes]
          exact append_subset_append
            (Gen.asTuple?_nodes_subset g hnr.1 u
              (by rw [Option.mem_def]; exact hu) i hi hm)
            (GenChain.asTuple?_nodes_subset c hnr.2 v
              (by rw [Option.mem_def]; exact hv) i hm' hi')
      case _ =>
          rw [Option.mem_def] at hw
          exact absurd hw (by simp)

/-! ### `comp₁` never rises across a descent

The point of the three subset facts: with a set-valued charge, an ordinary
descent is free. -/

/-- The box descent does not raise `comp₁`. -/
theorem GenChain.asBox?_comp₁_le {D : DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx}
    {p : Variance} {a b : Value} (c : GenChain D Δ Γ p a b) (hnr : c.NoRefl) :
    ∀ w ∈ c.asBox? hnr, w.2.2.2.2.1.comp₁ ≤ c.comp₁ := by
  intro w hw
  exact DerivSkel.card_le_card_of_subset
    (GenChain.asBox?_nodes_subset c hnr w hw)

/-- The tuple descent does not raise `comp₁`, componentwise. -/
theorem GenChain.asTuple?_comp₁_le {D : DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx}
    {p : Variance} {a b : Value} (c : GenChain D Δ Γ p a b) (hnr : c.NoRefl) :
    ∀ w ∈ c.asTuple? hnr, ∀ i (hi : i < w.1.length) (hi' : i < w.2.1.length),
      (w.2.2.2.2.2.1 i hi hi').comp₁ ≤ c.comp₁ := by
  intro w hw i hi hi'
  exact DerivSkel.card_le_card_of_subset
    (GenChain.asTuple?_nodes_subset c hnr w hw i hi hi')

end BorrowCheck.BC
