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
import BorrowCheck.BC.Proofs.Transitivity.GenNodesBase
import BorrowCheck.BC.Proofs.Transitivity.Step.Shapes
import BorrowCheck.BC.Proofs.Transitivity.Step.Adt
import BorrowCheck.BC.Proofs.Transitivity.Step.Loans
import BorrowCheck.BC.Proofs.Transitivity.Step.Fields

namespace BorrowCheck.BC

/-! ## The family iterator

`Gen.roots` folds a `subst` element's premise family with `Roots.ofFamL`, which
concatenates from index `n - 1` down to `0`.  `flatMapUpTo` is the same fold at
`List DerivSkel`, in the same order, so the bridge lemma below is a clause-wise
comparison and not a permutation argument. -/

/-! ## The nodes a state holds

Clause for clause the mirror of `Gen.roots` / `GenChain.roots`
(`SubtypeTRoots.lean`):

* `base` contributes its derivation's nodes;
* `subst` contributes the nodes of **every** premise of its family, both halves,
  reading no polarity — as `Gen.roots` does through `Roots.ofFamL … Root.ofV`;
* `declSub` contributes nothing: its justification lives in `Prop`, so it holds
  no derivation at all, which is why `Gen.roots` is `[]` there;
* `flip` is a reading of its argument, and `both` holds two elements. -/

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
`result.nodes.Sublist input.nodes`, hence `comp₁` never rises across it, by
`DerivSkel.card_le_card_of_subset`. -/

/-! ### `Gen.substArg`

The easiest of the three, and the one §32.2 said was fatal: descending into a
type argument of a substitution block returns a block over the *same* premise
family, so the nodes are **equal**. -/

/-! ### `Gen.asBox?` -/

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
    h.descBox.1.nodes.Sublist h.nodes := by
  cases h with
  | refl heq =>
      injection heq with hτ
      subst hτ
      have hd : (SubtypeT.descBox (SubtypeT.refl heq)).1
          = SubtypeT.refl (D := D) (Δ := Δ) (Γ := Γ) (v₀ := τ) (τ := τ) rfl := rfl
      rw [hd]
      simp only [SubtypeT.nodes_refl]
      exact List.Sublist.refl _
  | box hv hv' h' =>
      injection hv with hτ
      injection hv' with hτ'
      subst hτ
      subst hτ'
      have hd : (SubtypeT.descBox (SubtypeT.box hv hv' h')).1 = h' := rfl
      rw [hd, SubtypeT.nodes_box]
  | _ => exfalso; simp_all

theorem SubtypeVT.descBox_nodes_subset {D : DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx}
    {p : Variance} {τ τ' : Value} (h : SubtypeVT D Δ Γ p (.box τ) (.box τ')) :
    h.descBox.1.nodes.Sublist h.nodes := by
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
      exact append_sublist_append h₀.descBox_nodes_subset h₁.descBox_nodes_subset

/-- Descending a real chain element into a box keeps only nodes it already
    held. -/
theorem Gen.baseBox_nodes_subset {D : DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx}
    {p : Variance} {a b τ τ' : Value} (h : SubtypeVT D Δ Γ p a b)
    (ha : a = .box τ) (hb : b = .box τ') (hnr : h.isReflB = false) :
    (Gen.baseBox h ha hb hnr).1.nodes.Sublist (Gen.base h).nodes := by
  subst ha
  subst hb
  have hd : (Gen.baseBox h rfl rfl hnr).1 = Gen.base h.descBox.1 := rfl
  rw [hd]
  simp only [Gen.nodes]
  exact h.descBox_nodes_subset

/-- **`Gen.asBox?` never raises the charge.** -/
theorem Gen.asBox?_nodes_subset {D : DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx}
    {p : Variance} {a b : Value} (g : Gen D Δ Γ p a b) (hnr : g.isRefl? = none) :
    ∀ w ∈ g.asBox? hnr, w.2.2.2.2.1.nodes.Sublist g.nodes := by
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
          exact List.Sublist.refl _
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
              exact List.Sublist.refl _
          | _ => simp [Gen.asBox?] at hw
      | _ => simp [Gen.asBox?] at hw
  | flip g₀ => simp [Gen.asBox?] at hw
  | both g₀ g₁ => simp [Gen.asBox?] at hw

/-- **`Gen.asBoxF?` never raises the charge either.**  On every element but a
    `flip` it *is* `Gen.asBox?`; on a `flip` the descended element is the `flip`
    of the one underneath, and `Gen.nodes` is transparent to `flip`, so the
    clause is literally the one underneath (§70, `Step/Shapes.lean`). -/
theorem Gen.asBoxF?_nodes_subset {D : DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx}
    {p : Variance} {a b : Value} (g : Gen D Δ Γ p a b) (hnr : g.isRefl? = none) :
    ∀ w ∈ g.asBoxF? hnr, w.2.2.2.2.1.nodes.Sublist g.nodes := by
  intro w hw
  cases g with
  | base h => exact Gen.asBox?_nodes_subset _ hnr w hw
  | subst _ _ _ _ _ _ _ _ _ _ _ _ _ => exact Gen.asBox?_nodes_subset _ hnr w hw
  | declSub _ _ _ _ _ _ _ _ _ _ _ _ _ =>
      exact Gen.asBox?_nodes_subset _ hnr w hw
  | both _ _ => exact Gen.asBox?_nodes_subset _ hnr w hw
  | flip g₀ =>
      rw [Option.mem_def] at hw
      simp only [Gen.asBoxF?] at hw
      cases hv : g₀.asBox? (Gen.isRefl?_of_flip_eq_none hnr) with
      | none => rw [hv] at hw; exact absurd hw (by simp)
      | some v =>
          rw [hv] at hw
          injection hw with hw'
          subst hw'
          simp only [Gen.nodes]
          exact Gen.asBox?_nodes_subset g₀ _ v (by rw [Option.mem_def]; exact hv)

/-- The non-strict box descent of a real element holds no more than the element
    (§71). -/
theorem Gen.baseBoxLe_nodes_subset {D : DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx}
    {p : Variance} {a b τ τ' : Value} (h : SubtypeVT D Δ Γ p a b)
    (ha : a = .box τ) (hb : b = .box τ') :
    (Gen.baseBoxLe h ha hb).1.nodes.Sublist (Gen.base h).nodes := by
  subst ha
  subst hb
  have hd : (Gen.baseBoxLe h rfl rfl).1 = Gen.base h.descBox.1 := rfl
  rw [hd]
  simp only [Gen.nodes]
  exact h.descBox_nodes_subset

/-- **`Gen.asBoxLe?` never raises the charge** — the same three arms as
    `Gen.asBox?` (§71). -/
theorem Gen.asBoxLe?_nodes_subset {D : DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx}
    {p : Variance} {a b : Value} (g : Gen D Δ Γ p a b) :
    ∀ w ∈ g.asBoxLe?, w.2.2.2.2.1.nodes.Sublist g.nodes := by
  intro w hw
  cases g with
  | base h =>
      simp only [Gen.asBoxLe?] at hw
      split at hw
      case _ =>
          rw [Option.mem_def] at hw
          exact absurd hw (by simp)
      case _ v hv =>
          rw [Option.mem_def] at hw
          injection hw with hw'
          subst hw'
          exact Gen.baseBoxLe_nodes_subset h v.2.2.1.down v.2.2.2.down
  | subst T_d σ αs αs' τs τs' hv hwf har hα hτsh hok ps =>
      cases σ with
      | box σ₀ =>
          rw [Option.mem_def] at hw
          simp only [Gen.asBoxLe?] at hw
          injection hw with hw'
          subst hw'
          simp only [Gen.nodes]
          exact List.Sublist.refl _
      | _ => simp [Gen.asBoxLe?] at hw
  | declSub T_d σ_c σ_p Γ_d αs τs hD hsub hok har_c har_p hwc hwp =>
      cases σ_c with
      | box c₀ =>
          cases σ_p with
          | box p₀ =>
              rw [Option.mem_def] at hw
              simp only [Gen.asBoxLe?] at hw
              injection hw with hw'
              subst hw'
              simp only [Gen.nodes]
              exact List.Sublist.refl _
          | _ => simp [Gen.asBoxLe?] at hw
      | _ => simp [Gen.asBoxLe?] at hw
  | flip g₀ => simp [Gen.asBoxLe?] at hw
  | both g₀ g₁ => simp [Gen.asBoxLe?] at hw

/-- **`Gen.asBoxLeF?` never raises the charge** (§71). -/
theorem Gen.asBoxLeF?_nodes_subset {D : DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx}
    {p : Variance} {a b : Value} (g : Gen D Δ Γ p a b) :
    ∀ w ∈ g.asBoxLeF?, w.2.2.2.2.1.nodes.Sublist g.nodes := by
  intro w hw
  cases g with
  | base h => exact Gen.asBoxLe?_nodes_subset _ w hw
  | subst _ _ _ _ _ _ _ _ _ _ _ _ _ => exact Gen.asBoxLe?_nodes_subset _ w hw
  | declSub _ _ _ _ _ _ _ _ _ _ _ _ _ => exact Gen.asBoxLe?_nodes_subset _ w hw
  | both _ _ => exact Gen.asBoxLe?_nodes_subset _ w hw
  | flip g₀ =>
      rw [Option.mem_def] at hw
      simp only [Gen.asBoxLeF?] at hw
      cases hv : g₀.asBoxLe? with
      | none => rw [hv] at hw; exact absurd hw (by simp)
      | some v =>
          rw [hv] at hw
          injection hw with hw'
          subst hw'
          simp only [Gen.nodes]
          exact Gen.asBoxLe?_nodes_subset g₀ v (by rw [Option.mem_def]; exact hv)

/-- **`Gen.asBoxB?` never raises the charge either** (§71).  On a `both` the
    descended element is the `both` of the two descended halves, and `Gen.nodes`
    of a `both` is the append of the two, so the clause is the append of the two
    underneath. -/
theorem Gen.asBoxB?_nodes_subset {D : DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx}
    {p : Variance} {a b : Value} (g : Gen D Δ Γ p a b) (hnr : g.isRefl? = none) :
    ∀ w ∈ g.asBoxB? hnr, w.2.2.2.2.1.nodes.Sublist g.nodes := by
  intro w hw
  cases g with
  | base h => exact Gen.asBoxF?_nodes_subset _ hnr w hw
  | subst _ _ _ _ _ _ _ _ _ _ _ _ _ => exact Gen.asBoxF?_nodes_subset _ hnr w hw
  | declSub _ _ _ _ _ _ _ _ _ _ _ _ _ =>
      exact Gen.asBoxF?_nodes_subset _ hnr w hw
  | flip _ => exact Gen.asBoxF?_nodes_subset _ hnr w hw
  | both g₀ g₁ =>
      rw [Option.mem_def] at hw
      simp only [Gen.asBoxB?] at hw
      cases hu : g₀.asBoxF? (Gen.isRefl?_of_both_eq_none hnr) with
      | none => rw [hu] at hw; exact absurd hw (by simp)
      | some u =>
          cases hv : g₁.asBoxLeF? with
          | none => rw [hu, hv] at hw; exact absurd hw (by simp)
          | some v =>
              rw [hu, hv] at hw
              injection hw with hw'
              subst hw'
              simp only [Gen.nodes,
                (Gen.castEnds (x' := u.2.1) (y' := u.1) _ _ v.2.2.2.2.1).2.2.2.1]
              exact append_sublist_append
                (Gen.asBoxF?_nodes_subset g₀ _ u (by rw [Option.mem_def]; exact hu))
                (Gen.asBoxLeF?_nodes_subset g₁ v (by rw [Option.mem_def]; exact hv))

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
      w ∈ c.asBox? hnr → w.2.2.2.2.1.nodes.Sublist c.nodes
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
          exact Gen.asBoxB?_nodes_subset g hnr v (by rw [Option.mem_def]; exact hv)
  | _, _, .cons g c, hnr, w, hw => by
      simp only [GenChain.asBox?] at hw
      split at hw
      case _ u v hu hv =>
          rw [Option.mem_def] at hw
          injection hw with hw'
          subst hw'
          simp only [GenChain.nodes, GenChain.castStart_nodes]
          exact append_sublist_append
            (Gen.asBoxB?_nodes_subset g hnr.1 u (by rw [Option.mem_def]; exact hu))
            (GenChain.asBox?_nodes_subset c hnr.2 v
              (by rw [Option.mem_def]; exact hv))
      case _ =>
          rw [Option.mem_def] at hw
          exact absurd hw (by simp)

/-! ### `Gen.asTuple?` -/

theorem SubtypeT.nodes_tuple_subset {D : DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx}
    {v₀ v₁ : Value} {τs τs' : List Value} (h₀ : v₀ = .tuple τs)
    (h₁ : v₁ = .tuple τs') (hlen : τs.length = τs'.length)
    (hs : ∀ i (hi : i < τs.length), SubtypeT D Δ Γ τs[i] τs'[i])
    (i : Nat) (hi : i < τs.length) :
    (hs i hi).nodes.Sublist (SubtypeT.tuple h₀ h₁ hlen hs).nodes := by
  simp only [SubtypeT.nodes, SubtypeT.skel,
    DerivSkel.nodes_ordinary .tuple rfl]
  exact sublist_flatten_map_nodes_listUpTo (fun j hj => (hs j hj).skel) i hi

/-- Descending a tuple keeps only nodes that were already there. -/
theorem SubtypeT.descTuple_nodes_subset {D : DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx}
    {σs σs' : List Value} (h : SubtypeT D Δ Γ (.tuple σs) (.tuple σs'))
    (i : Nat) (hi : i < σs.length) (hi' : i < σs'.length) :
    (h.descTuple.2.1 i hi hi').nodes.Sublist h.nodes := by
  cases h with
  | refl heq =>
      injection heq with hσ
      subst hσ
      have hd : (SubtypeT.descTuple (SubtypeT.refl heq)).2.1 i hi hi'
          = SubtypeT.refl (D := D) (Δ := Δ) (Γ := Γ) (v₀ := σs[i]) (τ := σs[i])
              rfl := rfl
      rw [hd, SubtypeT.nodes_refl]
      exact List.nil_sublist _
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
    (h.descTuple.2.1 i hi hi').nodes.Sublist h.nodes := by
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
      exact append_sublist_append (h₀.descTuple_nodes_subset i hi hi')
        (h₁.descTuple_nodes_subset i hi' hi)

/-- Descending a real chain element into a tuple keeps only nodes it already
    held. -/
theorem Gen.baseTuple_nodes_subset {D : DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx}
    {p : Variance} {a b : Value} {σs σs' : List Value}
    (h : SubtypeVT D Δ Γ p a b) (ha : a = .tuple σs) (hb : b = .tuple σs')
    (hnr : h.isReflB = false) (i : Nat) (hi : i < σs.length)
    (hi' : i < σs'.length) :
    ((Gen.baseTuple h ha hb hnr).2.1 i hi hi').nodes.Sublist (Gen.base h).nodes := by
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
      (w.2.2.2.2.2.1 i hi hi').nodes.Sublist g.nodes := by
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
          exact List.Sublist.refl _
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
              exact List.Sublist.refl _
          | _ => simp [Gen.asTuple?] at hw
      | _ => simp [Gen.asTuple?] at hw
  | flip g₀ => simp [Gen.asTuple?] at hw
  | both g₀ g₁ => simp [Gen.asTuple?] at hw

/-- **`Gen.asTupleF?` never raises the charge either** (§70). -/
theorem Gen.asTupleF?_nodes_subset {D : DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx}
    {p : Variance} {a b : Value} (g : Gen D Δ Γ p a b) (hnr : g.isRefl? = none) :
    ∀ w ∈ g.asTupleF? hnr, ∀ i (hi : i < w.1.length) (hi' : i < w.2.1.length),
      (w.2.2.2.2.2.1 i hi hi').nodes.Sublist g.nodes := by
  intro w hw i hi hi'
  cases g with
  | base h => exact Gen.asTuple?_nodes_subset _ hnr w hw i hi hi'
  | subst _ _ _ _ _ _ _ _ _ _ _ _ _ =>
      exact Gen.asTuple?_nodes_subset _ hnr w hw i hi hi'
  | declSub _ _ _ _ _ _ _ _ _ _ _ _ _ =>
      exact Gen.asTuple?_nodes_subset _ hnr w hw i hi hi'
  | both _ _ => exact Gen.asTuple?_nodes_subset _ hnr w hw i hi hi'
  | flip g₀ =>
      rw [Option.mem_def] at hw
      simp only [Gen.asTupleF?] at hw
      cases hv : g₀.asTuple? (Gen.isRefl?_of_flip_eq_none hnr) with
      | none => rw [hv] at hw; exact absurd hw (by simp)
      | some v =>
          rw [hv] at hw
          injection hw with hw'
          subst hw'
          simp only [Gen.nodes]
          exact Gen.asTuple?_nodes_subset g₀ _ v
            (by rw [Option.mem_def]; exact hv) i hi' hi

/-- The non-strict tuple descent of a real element holds no more than the
    element (§71). -/
theorem Gen.baseTupleLe_nodes_subset {D : DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx}
    {p : Variance} {a b : Value} {σs σs' : List Value}
    (h : SubtypeVT D Δ Γ p a b) (ha : a = .tuple σs) (hb : b = .tuple σs')
    (i : Nat) (hi : i < σs.length) (hi' : i < σs'.length) :
    ((Gen.baseTupleLe h ha hb).2.1 i hi hi').nodes.Sublist (Gen.base h).nodes := by
  subst ha
  subst hb
  have hd : ((Gen.baseTupleLe h rfl rfl).2.1 i hi hi')
      = Gen.base (h.descTuple.2.1 i hi hi') := rfl
  rw [hd]
  simp only [Gen.nodes]
  exact h.descTuple_nodes_subset i hi hi'

/-- **`Gen.asTupleLe?` never raises the charge** (§71). -/
theorem Gen.asTupleLe?_nodes_subset {D : DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx}
    {p : Variance} {a b : Value} (g : Gen D Δ Γ p a b) :
    ∀ w ∈ g.asTupleLe?, ∀ i (hi : i < w.1.length) (hi' : i < w.2.1.length),
      (w.2.2.2.2.2.1 i hi hi').nodes.Sublist g.nodes := by
  intro w hw i hi hi'
  cases g with
  | base h =>
      simp only [Gen.asTupleLe?] at hw
      split at hw
      case _ =>
          rw [Option.mem_def] at hw
          exact absurd hw (by simp)
      case _ v hv =>
          rw [Option.mem_def] at hw
          injection hw with hw'
          subst hw'
          exact Gen.baseTupleLe_nodes_subset h v.2.2.1.down v.2.2.2.down i hi hi'
  | subst T_d σ αs αs' τs τs' hv hwf har hα hτsh hok ps =>
      cases σ with
      | tuple σs₀ =>
          rw [Option.mem_def] at hw
          simp only [Gen.asTupleLe?] at hw
          injection hw with hw'
          subst hw'
          rw [Gen.cast_nodes]
          simp only [Gen.nodes]
          exact List.Sublist.refl _
      | _ => simp [Gen.asTupleLe?] at hw
  | declSub T_d σ_c σ_p Γ_d αs τs hD hsub hok har_c har_p hwc hwp =>
      cases σ_c with
      | tuple cs =>
          cases σ_p with
          | tuple qs =>
              rw [Option.mem_def] at hw
              simp only [Gen.asTupleLe?] at hw
              injection hw with hw'
              subst hw'
              rw [Gen.cast_nodes]
              simp only [Gen.nodes]
              exact List.Sublist.refl _
          | _ => simp [Gen.asTupleLe?] at hw
      | _ => simp [Gen.asTupleLe?] at hw
  | flip g₀ => simp [Gen.asTupleLe?] at hw
  | both g₀ g₁ => simp [Gen.asTupleLe?] at hw

/-- **`Gen.asTupleLeF?` never raises the charge** (§71). -/
theorem Gen.asTupleLeF?_nodes_subset {D : DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx}
    {p : Variance} {a b : Value} (g : Gen D Δ Γ p a b) :
    ∀ w ∈ g.asTupleLeF?, ∀ i (hi : i < w.1.length) (hi' : i < w.2.1.length),
      (w.2.2.2.2.2.1 i hi hi').nodes.Sublist g.nodes := by
  intro w hw i hi hi'
  cases g with
  | base h => exact Gen.asTupleLe?_nodes_subset _ w hw i hi hi'
  | subst _ _ _ _ _ _ _ _ _ _ _ _ _ =>
      exact Gen.asTupleLe?_nodes_subset _ w hw i hi hi'
  | declSub _ _ _ _ _ _ _ _ _ _ _ _ _ =>
      exact Gen.asTupleLe?_nodes_subset _ w hw i hi hi'
  | both _ _ => exact Gen.asTupleLe?_nodes_subset _ w hw i hi hi'
  | flip g₀ =>
      rw [Option.mem_def] at hw
      simp only [Gen.asTupleLeF?] at hw
      cases hv : g₀.asTupleLe? with
      | none => rw [hv] at hw; exact absurd hw (by simp)
      | some v =>
          rw [hv] at hw
          injection hw with hw'
          subst hw'
          simp only [Gen.nodes]
          exact Gen.asTupleLe?_nodes_subset g₀ v
            (by rw [Option.mem_def]; exact hv) i hi' hi

/-- **`Gen.asTupleB?` never raises the charge either** (§71). -/
theorem Gen.asTupleB?_nodes_subset {D : DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx}
    {p : Variance} {a b : Value} (g : Gen D Δ Γ p a b) (hnr : g.isRefl? = none) :
    ∀ w ∈ g.asTupleB? hnr, ∀ i (hi : i < w.1.length) (hi' : i < w.2.1.length),
      (w.2.2.2.2.2.1 i hi hi').nodes.Sublist g.nodes := by
  intro w hw i hi hi'
  cases g with
  | base h => exact Gen.asTupleF?_nodes_subset _ hnr w hw i hi hi'
  | subst _ _ _ _ _ _ _ _ _ _ _ _ _ =>
      exact Gen.asTupleF?_nodes_subset _ hnr w hw i hi hi'
  | declSub _ _ _ _ _ _ _ _ _ _ _ _ _ =>
      exact Gen.asTupleF?_nodes_subset _ hnr w hw i hi hi'
  | flip _ => exact Gen.asTupleF?_nodes_subset _ hnr w hw i hi hi'
  | both g₀ g₁ =>
      rw [Option.mem_def] at hw
      simp only [Gen.asTupleB?] at hw
      cases hu : g₀.asTupleF? (Gen.isRefl?_of_both_eq_none hnr) with
      | none => rw [hu] at hw; exact absurd hw (by simp)
      | some u =>
          cases hv : g₁.asTupleLeF? with
          | none => rw [hu, hv] at hw; exact absurd hw (by simp)
          | some v =>
              rw [hu, hv] at hw
              injection hw with hw'
              subst hw'
              have hx : i < v.1.length := by
                rw [(by
                  have h := (v.2.2.1.down).symm.trans u.2.2.2.1.down
                  rw [Value.tuple.injEq] at h
                  exact h : v.1 = u.2.1)]
                exact hi'
              have hy : i < v.2.1.length := by
                rw [(by
                  have h := (v.2.2.2.1.down).symm.trans u.2.2.1.down
                  rw [Value.tuple.injEq] at h
                  exact h : v.2.1 = u.1)]
                exact hi
              simp only [Gen.nodes,
                (Gen.castFam (xs := v.1) (ys := v.2.1) _ _ v.2.2.2.2.2.1).2
                  i hi' hi hx hy |>.2.2]
              exact List.Sublist.append
                (Gen.asTupleF?_nodes_subset g₀ _ u
                  (by rw [Option.mem_def]; exact hu) i hi hi')
                (Gen.asTupleLeF?_nodes_subset g₁ v
                  (by rw [Option.mem_def]; exact hv) i hx hy)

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
        (w.2.2.2.2.2.1 i hi hi').nodes.Sublist c.nodes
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
          exact Gen.asTupleB?_nodes_subset g hnr v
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
          exact append_sublist_append
            (Gen.asTupleB?_nodes_subset g hnr.1 u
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
    (GenChain.asBox?_nodes_subset c hnr w hw).subset

/-- The tuple descent does not raise `comp₁`, componentwise. -/
theorem GenChain.asTuple?_comp₁_le {D : DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx}
    {p : Variance} {a b : Value} (c : GenChain D Δ Γ p a b) (hnr : c.NoRefl) :
    ∀ w ∈ c.asTuple? hnr, ∀ i (hi : i < w.1.length) (hi' : i < w.2.1.length),
      (w.2.2.2.2.2.1 i hi hi').comp₁ ≤ c.comp₁ := by
  intro w hw i hi hi'
  exact DerivSkel.card_le_card_of_subset
    (GenChain.asTuple?_nodes_subset c hnr w hw i hi hi').subset

/-- The ADT type-argument descent does not raise `comp₁`, componentwise.  With
    `GenChain.asAdtArg?_nodes_subset` a projection of the carried `hnodes`, this
    is the payoff: the ADT header's whole type-argument descent is `comp₁`-safe.
    -/
theorem GenChain.asAdtArg?_comp₁_le {D : DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx}
    {p : Variance} {a b : Value} (c : GenChain D Δ Γ p a b) :
    ∀ w ∈ c.asAdtArg?, ∀ j hj hj',
      (w.2.2.2.2.2.2.2.args j hj hj').comp₁ ≤ c.comp₁ := by
  intro w hw j hj hj'
  exact DerivSkel.card_le_card_of_subset
    (GenChain.asAdtArg?_nodes_subset c w hw j hj hj').subset

/-- The ADT field descent does not raise `comp₁`, componentwise.  With
    `GenChain.asAdtField?_nodes_subset` a projection of the carried `hnodes`, the
    field descent is `comp₁`-safe; the *strict* drop (the chain consuming the
    unfold node) is a separate, later statement. -/
theorem GenChain.asAdtField?_comp₁_le {D : DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx}
    {p : Variance} {a b : Value} (hD : D.WellFormed) (ctor : Nat)
    (c : GenChain D Δ Γ p a b) :
    ∀ w ∈ c.asAdtField? hD ctor, ∀ k hk hk',
      (w.fs k hk hk').comp₁ ≤ c.comp₁ := by
  intro w hw k hk hk'
  exact DerivSkel.card_le_card_of_subset
    (GenChain.asAdtField?_nodes_subset hD ctor c w hw k hk hk').subset

/-- **The field descent's strict `comp₁` drop — the stamped form.**  This is the
    one place `comp₁` pays: entering the field block consumes the header's
    ADT-unfolding node, so the field chain's charge is strictly below the parent
    chain's.

    §72's *extremal* witness is **retired** (`SubtypeTNodes.lean`, §50 of
    `reports/report-nodes-gate-agent.md`).  Its motivation — §68.2's observation
    that a recursive ADT can leave a structural *twin* of the consumed node in a
    sibling element, so the consumed node itself might survive — is void under
    the birth stamp: a twin is a different *occurrence*, occurrences carry
    distinct stamps, and INV-F says the stamps do not repeat.  So the witness is
    the consumed node again, and the whole drop is one `Subperm` fact:
    `GenChain.comp₁_lt_of_fresh`.

    What this leaves for the field case (phase 4) is exactly the *split*: the
    parent's occurrences as `l₁ ++ x :: l₂` with `x` the consumed unfolding node,
    and the child's as a `Subperm` of `l₁ ++ l₂`.  Like the extremal hypothesis
    before it, that cannot be discharged inside `AdtFieldsChain` — it is false at
    the block branches, which consume nothing (`Step/Fields.lean:1380–1387`) —
    and must come from the dispatch fact at the field-case call site. -/
theorem GenChain.asAdtField?_comp₁_lt_of_fresh {D : DeclCtx} {Δ : TyVarCtx}
    {Γ : LftCtx} {p : Variance} {a b : Value} {c : GenChain D Δ Γ p a b}
    {ctor : Nat} {n : Nat} {rs : List (Root D Δ)} {ns : List DerivSkel}
    (w : AdtFieldsChain D Δ Γ p a b ctor n rs ns) (k) (hk) (hk')
    (hf : c.Fresh) {l₁ l₂ : List DerivSkel} {x : DerivSkel}
    (hsplit : c.nodes = l₁ ++ x :: l₂)
    (hsub : (w.fs k hk hk').nodes.Subperm (l₁ ++ l₂)) :
    (w.fs k hk hk').comp₁ < c.comp₁ :=
  GenChain.comp₁_lt_of_fresh hf hsplit hsub

/-! ## Loans, borrows and `⊥`: the right-end views

`Step/Loans.lean` collects, for each of the transparent right ends (mutable and
shared loans, mutable and shared borrows, and `⊥`), a **total** case analysis of
the ways a derivation can end there.  Each view's derivation-bearing cases expose
a sub-derivation of the original, so — the derivation being an *ordinary* rule
(no loan/borrow/`⊥` rule is an ADT unfolding) — its nodes are a subset of the
original's.

The one case to watch is the mutable-borrow sandwich (`MutBorrowRightView.struct`
and `Subtype-MutableBorrow`): a single derivation carries *two* sub-derivations,
the promise side and the current side.  Under a carried root list this doubled
the charge; under a set-valued charge the two node lists simply concatenate to
the parent's, so both are subsets and `comp₁` cannot rise.  The equations below
make that concrete: `nodes_mutBorrow` is `hp.nodes ++ hc.nodes`, exactly. -/

/-- A `SubtypeT`'s own `card`-charge — `comp₁` for a single derivation, so the
    loan/borrow corollaries read like the chain ones. -/
noncomputable def SubtypeT.comp₁ {D : DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx}
    {a b : Value} (h : SubtypeT D Δ Γ a b) : Nat := DerivSkel.card h.nodes

/-- A `ForgettableT`'s own `card`-charge. -/
noncomputable def ForgettableT.comp₁ {D : DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx}
    {ins : Bool} {v : Value} (h : ForgettableT D Δ Γ ins v) : Nat :=
  DerivSkel.card h.nodes

/-! ### `SubtypeT` node equations at the loan / borrow / `⊥` rules

Each is an *ordinary* rule, so its nodes are exactly the concatenation of its
premises' nodes — no node of its own. -/

theorem SubtypeT.nodes_mutBorrow {D : DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx}
    {v₀ v₁ : Value} {α β : Option Lifetime} {τ_p τ'_p τ_c τ'_c : Value}
    (h₀ : v₀ = .mutBorrow α τ_p τ_c) (h₁ : v₁ = .mutBorrow β τ'_p τ'_c)
    (hge : LftGe Γ α β) (hp : SubtypeT D Δ Γ τ'_p τ_p)
    (hc : SubtypeT D Δ Γ τ_c τ'_c) :
    (SubtypeT.mutBorrow h₀ h₁ hge hp hc).nodes = hp.nodes ++ hc.nodes := by
  simp only [SubtypeT.nodes, SubtypeT.skel,
    DerivSkel.nodes_ordinary .mutBorrow rfl, List.map_cons, List.map_nil,
    List.flatten_cons, List.flatten_nil, List.append_nil]

theorem SubtypeT.nodes_shrBorrow {D : DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx}
    {v₀ v₁ : Value} {α β : Option Lifetime} {τ τ' : Value}
    (h₀ : v₀ = .shrBorrow α τ) (h₁ : v₁ = .shrBorrow β τ') (hge : LftGe Γ α β)
    (hss : SharedSubtype D Δ Γ τ τ') :
    (SubtypeT.shrBorrow h₀ h₁ hge hss).nodes = [] := by
  simp only [SubtypeT.nodes, SubtypeT.skel,
    DerivSkel.nodes_ordinary .shrBorrow rfl, List.map_nil, List.flatten_nil]

theorem SubtypeT.nodes_mutLoan {D : DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx}
    {v₀ v₁ : Value} {α β : Option Lifetime} {τ τ' : Value}
    (h₀ : v₀ = .mutLoan α τ) (h₁ : v₁ = .mutLoan β τ') (hle : LftLe Γ α β)
    (h : SubtypeT D Δ Γ τ τ') :
    (SubtypeT.mutLoan h₀ h₁ hle h).nodes = h.nodes := by
  simp only [SubtypeT.nodes, SubtypeT.skel, DerivSkel.nodes_ordinary .mutLoan rfl,
    List.map_cons, List.map_nil, List.flatten_cons, List.flatten_nil,
    List.append_nil]

theorem SubtypeT.nodes_shrLoan {D : DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx}
    {v₀ v₁ : Value} {α β : Option Lifetime} {τ τ' : Value}
    (h₀ : v₀ = .shrLoan α τ) (h₁ : v₁ = .shrLoan β τ') (hle : LftLe Γ α β)
    (h : SubtypeT D Δ Γ τ τ') :
    (SubtypeT.shrLoan h₀ h₁ hle h).nodes = h.nodes := by
  simp only [SubtypeT.nodes, SubtypeT.skel, DerivSkel.nodes_ordinary .shrLoan rfl,
    List.map_cons, List.map_nil, List.flatten_cons, List.flatten_nil,
    List.append_nil]

theorem SubtypeT.nodes_mutBorrowDeadRight {D : DeclCtx} {Δ : TyVarCtx}
    {Γ : LftCtx} {v₀ v₁ : Value} {α : Option Lifetime} {τ_p τ_c : Value}
    (h₁ : v₁ = .mutBorrow α τ_p τ_c) (hdead : LftDead Γ α)
    (hf : ForgettableT D Δ Γ false v₀) (hpc : Compat D τ_p τ_c)
    (hc : Compat D v₀ (.mutBorrow α τ_p τ_c)) :
    (SubtypeT.mutBorrowDeadRight h₁ hdead hf hpc hc).nodes = hf.nodes := by
  simp only [SubtypeT.nodes, SubtypeT.skel,
    ForgettableT.nodes, DerivSkel.nodes_ordinary .mutBorrowDeadRight rfl, List.map_cons,
    List.map_nil, List.flatten_cons, List.flatten_nil, List.append_nil]

theorem SubtypeT.nodes_shrBorrowDeadRight {D : DeclCtx} {Δ : TyVarCtx}
    {Γ : LftCtx} {v₀ v₁ : Value} {α : Option Lifetime} {τ : Value}
    (h₁ : v₁ = .shrBorrow α τ) (hdead : LftDead Γ α)
    (hf : ForgettableT D Δ Γ false v₀) (hc : Compat D v₀ (.shrBorrow α τ)) :
    (SubtypeT.shrBorrowDeadRight h₁ hdead hf hc).nodes = hf.nodes := by
  simp only [SubtypeT.nodes, SubtypeT.skel,
    ForgettableT.nodes, DerivSkel.nodes_ordinary .shrBorrowDeadRight rfl, List.map_cons,
    List.map_nil, List.flatten_cons, List.flatten_nil, List.append_nil]

theorem SubtypeT.nodes_mutLoanDeadLeft {D : DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx}
    {v₀ v₁ : Value} {α : Option Lifetime} {τ τ' : Value} (h₀ : v₀ = .mutLoan α τ)
    (h₁ : v₁ = τ') (hdead : LftDead Γ α) (h : SubtypeT D Δ Γ τ τ') :
    (SubtypeT.mutLoanDeadLeft h₀ h₁ hdead h).nodes = h.nodes := by
  simp only [SubtypeT.nodes, SubtypeT.skel,
    DerivSkel.nodes_ordinary .mutLoanDeadLeft rfl, List.map_cons, List.map_nil,
    List.flatten_cons, List.flatten_nil, List.append_nil]

theorem SubtypeT.nodes_shrLoanDeadLeft {D : DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx}
    {v₀ v₁ : Value} {α : Option Lifetime} {τ τ' : Value} (h₀ : v₀ = .shrLoan α τ)
    (h₁ : v₁ = τ') (hdead : LftDead Γ α) (h : SubtypeT D Δ Γ τ τ') :
    (SubtypeT.shrLoanDeadLeft h₀ h₁ hdead h).nodes = h.nodes := by
  simp only [SubtypeT.nodes, SubtypeT.skel,
    DerivSkel.nodes_ordinary .shrLoanDeadLeft rfl, List.map_cons, List.map_nil,
    List.flatten_cons, List.flatten_nil, List.append_nil]

theorem SubtypeT.nodes_mutLoanRight {D : DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx}
    {v₀ v₁ : Value} {α : Option Lifetime} {τ τ' : Value} (h₀ : v₀ = τ)
    (h₁ : v₁ = .mutLoan α τ') (h : SubtypeT D Δ (Γ.kill α) τ τ')
    (hf : ForgettableT D Δ Γ true τ) :
    (SubtypeT.mutLoanRight h₀ h₁ h hf).nodes = h.nodes ++ hf.nodes := by
  simp only [SubtypeT.nodes, SubtypeT.skel,
    ForgettableT.nodes, DerivSkel.nodes_ordinary .mutLoanRight rfl, List.map_cons, List.map_nil,
    List.flatten_cons, List.flatten_nil, List.append_nil]

theorem SubtypeT.nodes_mutLoanSame {D : DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx}
    {v₀ v₁ : Value} {α : Option Lifetime} {τ τ' : Value} (h₀ : v₀ = τ)
    (h₁ : v₁ = .mutLoan α τ') (h : SubtypeT D Δ Γ τ τ') :
    (SubtypeT.mutLoanSame h₀ h₁ h).nodes = h.nodes := by
  simp only [SubtypeT.nodes, SubtypeT.skel,
    DerivSkel.nodes_ordinary .mutLoanSame rfl, List.map_cons, List.map_nil,
    List.flatten_cons, List.flatten_nil, List.append_nil]

theorem SubtypeT.nodes_shrLoanRight {D : DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx}
    {v₀ v₁ : Value} {α : Option Lifetime} {τ τ' : Value} (h₀ : v₀ = τ)
    (h₁ : v₁ = .shrLoan α τ') (h : SubtypeT D Δ Γ τ τ') :
    (SubtypeT.shrLoanRight h₀ h₁ h).nodes = h.nodes := by
  simp only [SubtypeT.nodes, SubtypeT.skel,
    DerivSkel.nodes_ordinary .shrLoanRight rfl, List.map_cons, List.map_nil,
    List.flatten_cons, List.flatten_nil, List.append_nil]

/-! ### The mutable-loan right-end view

`mutLoanRightView` is total, and every derivation-bearing case exposes a
sub-derivation whose nodes are among `h`'s.  `premNodes` reads those exposed
nodes off the view; the subset lemma is the payoff. -/

/-- The exposed sub-derivations' nodes of a mutable-loan right-end view. -/
noncomputable def SubtypeT.MutLoanRightView.premNodes {D : DeclCtx}
    {Δ : TyVarCtx} {Γ : LftCtx} {a : Value} {α : Option Lifetime} {τ' : Value}
    {n s : Nat} : SubtypeT.MutLoanRightView D Δ Γ a α τ' n s → List DerivSkel
  | .refl _ => []
  | .struct _ _ _ _ h₀ _ _ => h₀.nodes
  | .intro h₀ hf _ _ => h₀.nodes ++ hf.nodes
  | .same h₀ _ _ => h₀.nodes
  | .deadLeft _ _ _ _ h₀ _ _ => h₀.nodes
  | .shrDeadLeft _ _ _ _ h₀ _ _ => h₀.nodes

/-- **The mutable-loan view never raises the charge.**  Every derivation the view
    exposes is a sub-derivation of `h`. -/
theorem SubtypeT.mutLoanRightView_nodes_subset {D : DeclCtx} {Δ : TyVarCtx}
    {Γ : LftCtx} {a : Value} {α : Option Lifetime} {τ' : Value}
    (h : SubtypeT D Δ Γ a (.mutLoan α τ')) :
    h.mutLoanRightView.premNodes.Sublist h.nodes := by
  cases h with
  | refl heq => exact List.nil_sublist _
  | mutLoan hv hv' hle h₀ =>
      injection hv' with hα hτ; subst hα; subst hτ
      show h₀.nodes.Sublist _
      rw [SubtypeT.nodes_mutLoan]
  | mutLoanRight hv hv' h₀ hf =>
      injection hv' with hα hτ; subst hα; subst hτ; subst hv
      show (h₀.nodes ++ hf.nodes).Sublist _
      rw [SubtypeT.nodes_mutLoanRight]
  | mutLoanSame hv hv' h₀ =>
      injection hv' with hα hτ; subst hα; subst hτ; subst hv
      show h₀.nodes.Sublist _
      rw [SubtypeT.nodes_mutLoanSame]
  | mutLoanDeadLeft hv hv' hdead h₀ =>
      subst hv'
      show h₀.nodes.Sublist _
      rw [SubtypeT.nodes_mutLoanDeadLeft]
  | shrLoanDeadLeft hv hv' hdead h₀ =>
      subst hv'
      show h₀.nodes.Sublist _
      rw [SubtypeT.nodes_shrLoanDeadLeft]
  | _ => exfalso; simp_all

/-- The mutable-loan view does not raise the charge. -/
theorem SubtypeT.mutLoanRightView_comp₁_le {D : DeclCtx} {Δ : TyVarCtx}
    {Γ : LftCtx} {a : Value} {α : Option Lifetime} {τ' : Value}
    (h : SubtypeT D Δ Γ a (.mutLoan α τ')) :
    DerivSkel.card h.mutLoanRightView.premNodes ≤ h.comp₁ :=
  DerivSkel.card_le_card_of_subset h.mutLoanRightView_nodes_subset.subset

/-! ### The `⊥` right-end view -/

/-- The exposed sub-derivations' nodes of a `⊥` right-end view. -/
noncomputable def SubtypeT.BotRightView.premNodes {D : DeclCtx} {Δ : TyVarCtx}
    {Γ : LftCtx} {a τ_b : Value} {n s : Nat} :
    SubtypeT.BotRightView D Δ Γ a τ_b n s → List DerivSkel
  | .refl _ => []
  | .bot hf _ _ _ => hf.nodes
  | .deadLeft _ _ _ _ h _ _ => h.nodes
  | .shrDeadLeft _ _ _ _ h _ _ => h.nodes

/-- **The `⊥` view never raises the charge.** -/
theorem SubtypeT.botRightView_nodes_subset {D : DeclCtx} {Δ : TyVarCtx}
    {Γ : LftCtx} {a τ_b : Value} (h : SubtypeT D Δ Γ a (.bot τ_b)) :
    h.botRightView.premNodes.Sublist h.nodes := by
  cases h with
  | refl heq => exact List.nil_sublist _
  | bot hv hv' hf hc =>
      injection hv' with hb; subst hb; subst hv
      show hf.nodes.Sublist _
      rw [SubtypeT.nodes_bot]
  | mutLoanDeadLeft hv hv' hdead h₀ =>
      subst hv'
      show h₀.nodes.Sublist _
      rw [SubtypeT.nodes_mutLoanDeadLeft]
  | shrLoanDeadLeft hv hv' hdead h₀ =>
      subst hv'
      show h₀.nodes.Sublist _
      rw [SubtypeT.nodes_shrLoanDeadLeft]
  | _ => exfalso; simp_all

/-- The `⊥` view does not raise the charge. -/
theorem SubtypeT.botRightView_comp₁_le {D : DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx}
    {a τ_b : Value} (h : SubtypeT D Δ Γ a (.bot τ_b)) :
    DerivSkel.card h.botRightView.premNodes ≤ h.comp₁ :=
  DerivSkel.card_le_card_of_subset h.botRightView_nodes_subset.subset

/-! ### The shared-loan right-end view -/

/-- The exposed sub-derivations' nodes of a shared-loan right-end view. -/
noncomputable def SubtypeT.ShrLoanRightView.premNodes {D : DeclCtx}
    {Δ : TyVarCtx} {Γ : LftCtx} {a : Value} {α : Option Lifetime} {τ' : Value}
    {n s : Nat} : SubtypeT.ShrLoanRightView D Δ Γ a α τ' n s → List DerivSkel
  | .refl _ => []
  | .struct _ _ _ _ h _ _ => h.nodes
  | .intro h _ _ => h.nodes
  | .deadLeft _ _ _ _ h _ _ => h.nodes
  | .shrDeadLeft _ _ _ _ h _ _ => h.nodes

/-- **The shared-loan view never raises the charge.** -/
theorem SubtypeT.shrLoanRightView_nodes_subset {D : DeclCtx} {Δ : TyVarCtx}
    {Γ : LftCtx} {a : Value} {α : Option Lifetime} {τ' : Value}
    (h : SubtypeT D Δ Γ a (.shrLoan α τ')) :
    h.shrLoanRightView.premNodes.Sublist h.nodes := by
  cases h with
  | refl heq => exact List.nil_sublist _
  | shrLoan hv hv' hle h₀ =>
      injection hv' with hα hτ; subst hα; subst hτ
      show h₀.nodes.Sublist _
      rw [SubtypeT.nodes_shrLoan]
  | shrLoanRight hv hv' h₀ =>
      injection hv' with hα hτ; subst hα; subst hτ; subst hv
      show h₀.nodes.Sublist _
      rw [SubtypeT.nodes_shrLoanRight]
  | mutLoanDeadLeft hv hv' hdead h₀ =>
      subst hv'
      show h₀.nodes.Sublist _
      rw [SubtypeT.nodes_mutLoanDeadLeft]
  | shrLoanDeadLeft hv hv' hdead h₀ =>
      subst hv'
      show h₀.nodes.Sublist _
      rw [SubtypeT.nodes_shrLoanDeadLeft]
  | _ => exfalso; simp_all

/-- The shared-loan view does not raise the charge. -/
theorem SubtypeT.shrLoanRightView_comp₁_le {D : DeclCtx} {Δ : TyVarCtx}
    {Γ : LftCtx} {a : Value} {α : Option Lifetime} {τ' : Value}
    (h : SubtypeT D Δ Γ a (.shrLoan α τ')) :
    DerivSkel.card h.shrLoanRightView.premNodes ≤ h.comp₁ :=
  DerivSkel.card_le_card_of_subset h.shrLoanRightView_nodes_subset.subset

/-! ### The mutable-borrow right-end view — the sandwich

`MutBorrowRightView.struct` exposes **two** sub-derivations, the promise side and
the current side.  `Subtype-MutableBorrow`'s nodes are exactly their
concatenation (`nodes_mutBorrow`), so the exposed pair's nodes are the parent's
nodes verbatim — the sandwich is a subset (an *equality*, in fact), harmless to a
set-valued charge. -/

/-- The exposed sub-derivations' nodes of a mutable-borrow right-end view.  The
    `struct` case carries the sandwich: both sides. -/
noncomputable def SubtypeT.MutBorrowRightView.premNodes {D : DeclCtx}
    {Δ : TyVarCtx} {Γ : LftCtx} {a : Value} {β : Option Lifetime}
    {τ'_p τ'_c : Value} {n s : Nat} :
    SubtypeT.MutBorrowRightView D Δ Γ a β τ'_p τ'_c n s → List DerivSkel
  | .refl _ => []
  | .struct _ _ _ _ _ hp hc _ _ => hp.nodes ++ hc.nodes
  | .deadRight _ hf _ _ _ _ => hf.nodes
  | .deadLeft _ _ _ _ h _ _ => h.nodes
  | .shrDeadLeft _ _ _ _ h _ _ => h.nodes

/-- **The mutable-borrow view never raises the charge — including the sandwich.**
    The `struct` case's two derivations concatenate to exactly `h`'s nodes. -/
theorem SubtypeT.mutBorrowRightView_nodes_subset {D : DeclCtx} {Δ : TyVarCtx}
    {Γ : LftCtx} {a : Value} {β : Option Lifetime} {τ'_p τ'_c : Value}
    (h : SubtypeT D Δ Γ a (.mutBorrow β τ'_p τ'_c)) :
    h.mutBorrowRightView.premNodes.Sublist h.nodes := by
  cases h with
  | refl heq => exact List.nil_sublist _
  | mutBorrow hv hv' hge hp hc =>
      injection hv' with hβ hp' hc'; subst hβ; subst hp'; subst hc'
      show (hp.nodes ++ hc.nodes).Sublist _
      rw [SubtypeT.nodes_mutBorrow]
  | mutBorrowDeadRight hv' hdead hf hpc hc =>
      injection hv' with hβ hp' hc'; subst hβ; subst hp'; subst hc'
      show hf.nodes.Sublist _
      rw [SubtypeT.nodes_mutBorrowDeadRight]
  | mutLoanDeadLeft hv hv' hdead h₀ =>
      subst hv'
      show h₀.nodes.Sublist _
      rw [SubtypeT.nodes_mutLoanDeadLeft]
  | shrLoanDeadLeft hv hv' hdead h₀ =>
      subst hv'
      show h₀.nodes.Sublist _
      rw [SubtypeT.nodes_shrLoanDeadLeft]
  | _ => exfalso; simp_all

/-- The mutable-borrow view does not raise the charge. -/
theorem SubtypeT.mutBorrowRightView_comp₁_le {D : DeclCtx} {Δ : TyVarCtx}
    {Γ : LftCtx} {a : Value} {β : Option Lifetime} {τ'_p τ'_c : Value}
    (h : SubtypeT D Δ Γ a (.mutBorrow β τ'_p τ'_c)) :
    DerivSkel.card h.mutBorrowRightView.premNodes ≤ h.comp₁ :=
  DerivSkel.card_le_card_of_subset h.mutBorrowRightView_nodes_subset.subset

/-! ### The shared-borrow right-end view

The `struct` case's premise is a `SharedSubtype` — a different judgement, not
counted — so it holds no node; the other derivation-bearing cases are as
usual. -/

/-- The exposed sub-derivations' nodes of a shared-borrow right-end view. -/
noncomputable def SubtypeT.ShrBorrowRightView.premNodes {D : DeclCtx}
    {Δ : TyVarCtx} {Γ : LftCtx} {a : Value} {β : Option Lifetime} {τ' : Value}
    {n s : Nat} : SubtypeT.ShrBorrowRightView D Δ Γ a β τ' n s → List DerivSkel
  | .refl _ => []
  | .struct _ _ _ _ _ => []
  | .deadRight _ hf _ _ _ => hf.nodes
  | .deadLeft _ _ _ _ h _ _ => h.nodes
  | .shrDeadLeft _ _ _ _ h _ _ => h.nodes

/-- **The shared-borrow view never raises the charge.** -/
theorem SubtypeT.shrBorrowRightView_nodes_subset {D : DeclCtx} {Δ : TyVarCtx}
    {Γ : LftCtx} {a : Value} {β : Option Lifetime} {τ' : Value}
    (h : SubtypeT D Δ Γ a (.shrBorrow β τ')) :
    h.shrBorrowRightView.premNodes.Sublist h.nodes := by
  cases h with
  | refl heq => exact List.nil_sublist _
  | shrBorrow hv hv' hge hss =>
      injection hv' with hβ hτ; subst hβ; subst hτ
      exact List.nil_sublist _
  | shrBorrowDeadRight hv' hdead hf hc =>
      injection hv' with hβ hτ; subst hβ; subst hτ
      show hf.nodes.Sublist _
      rw [SubtypeT.nodes_shrBorrowDeadRight]
  | mutLoanDeadLeft hv hv' hdead h₀ =>
      subst hv'
      show h₀.nodes.Sublist _
      rw [SubtypeT.nodes_mutLoanDeadLeft]
  | shrLoanDeadLeft hv hv' hdead h₀ =>
      subst hv'
      show h₀.nodes.Sublist _
      rw [SubtypeT.nodes_shrLoanDeadLeft]
  | _ => exfalso; simp_all

/-- The shared-borrow view does not raise the charge. -/
theorem SubtypeT.shrBorrowRightView_comp₁_le {D : DeclCtx} {Δ : TyVarCtx}
    {Γ : LftCtx} {a : Value} {β : Option Lifetime} {τ' : Value}
    (h : SubtypeT D Δ Γ a (.shrBorrow β τ')) :
    DerivSkel.card h.shrBorrowRightView.premNodes ≤ h.comp₁ :=
  DerivSkel.card_le_card_of_subset h.shrBorrowRightView_nodes_subset.subset

/-! ### The left peels

`mutLoanLeftPeel` / `shrLoanLeftPeel` peel a dead loan layer off the left; the
single sub-derivation they expose is the rule's own premise, whose nodes are
`h`'s. -/

/-- **The mutable-loan left-peel never raises the charge.** -/
theorem SubtypeT.mutLoanLeftPeel_nodes_subset {D : DeclCtx} {Δ : TyVarCtx}
    {Γ : LftCtx} {β : Option Lifetime} {τ v₁ : Value} (hv : v₁.peelable = true)
    (h : SubtypeT D Δ Γ (.mutLoan β τ) v₁) :
    (h.mutLoanLeftPeel hv).2.1.nodes.Sublist h.nodes := by
  cases h with
  | refl heq => exact absurd hv (by rw [← heq]; simp [Value.peelable])
  | mutLoanDeadLeft hv₀ hv₁ hdead h₀ =>
      injection hv₀ with hβ hτ; subst hβ; subst hτ; subst hv₁
      show h₀.nodes.Sublist _
      rw [SubtypeT.nodes_mutLoanDeadLeft]
  | _ => exfalso; simp_all [Value.peelable]

/-- The mutable-loan left-peel does not raise the charge. -/
theorem SubtypeT.mutLoanLeftPeel_comp₁_le {D : DeclCtx} {Δ : TyVarCtx}
    {Γ : LftCtx} {β : Option Lifetime} {τ v₁ : Value} (hv : v₁.peelable = true)
    (h : SubtypeT D Δ Γ (.mutLoan β τ) v₁) :
    (h.mutLoanLeftPeel hv).2.1.comp₁ ≤ h.comp₁ :=
  DerivSkel.card_le_card_of_subset (SubtypeT.mutLoanLeftPeel_nodes_subset hv h).subset

/-- **The shared-loan left-peel never raises the charge.** -/
theorem SubtypeT.shrLoanLeftPeel_nodes_subset {D : DeclCtx} {Δ : TyVarCtx}
    {Γ : LftCtx} {β : Option Lifetime} {τ v₁ : Value} (hv : v₁.peelable = true)
    (h : SubtypeT D Δ Γ (.shrLoan β τ) v₁) :
    (h.shrLoanLeftPeel hv).2.1.nodes.Sublist h.nodes := by
  cases h with
  | refl heq => exact absurd hv (by rw [← heq]; simp [Value.peelable])
  | shrLoanDeadLeft hv₀ hv₁ hdead h₀ =>
      injection hv₀ with hβ hτ; subst hβ; subst hτ; subst hv₁
      show h₀.nodes.Sublist _
      rw [SubtypeT.nodes_shrLoanDeadLeft]
  | _ => exfalso; simp_all [Value.peelable]

/-- The shared-loan left-peel does not raise the charge. -/
theorem SubtypeT.shrLoanLeftPeel_comp₁_le {D : DeclCtx} {Δ : TyVarCtx}
    {Γ : LftCtx} {β : Option Lifetime} {τ v₁ : Value} (hv : v₁.peelable = true)
    (h : SubtypeT D Δ Γ (.shrLoan β τ) v₁) :
    (h.shrLoanLeftPeel hv).2.1.comp₁ ≤ h.comp₁ :=
  DerivSkel.card_le_card_of_subset (SubtypeT.shrLoanLeftPeel_nodes_subset hv h).subset

/-! ## The ADT type-argument descent (category A, foundations)

`Subtype-Adt` compares two folded ADTs argument by argument.  Its tag `.adt` is
**not** an ADT unfolding (`SubTag.isUnfold .adt = false`), so descending into a
type argument is *tuple-like*: the argument derivation's nodes are among the
node's, never more.  The variance wrapper (`SubtypeVT.descAdt`) glues the
`SubtypeT` descent through `reverseVariance` and `bothToInvariant`, each of which
only reshuffles or drops nodes — never adds one. -/

/-! ## The ADT type-argument descent, `Gen` level (category A)

The plumbing that lifts `SubtypeVT.descAdt_nodes_subset` to `Gen.asAdtArg?`.
`.adt` is not an unfold tag, so every step here is a subset (mostly an equality):
casts move nothing, `Gen.toInvariant` only reshuffles the two halves, and the
`subst` sub-case rebuilds a block over the same premise family (equal nodes, as
`Gen.substArg`), while `declSub` holds no node at all. -/

/-! ## Category D: the forgettability (`FGen`) descents

Each `FGen` descent produces a `.subst` block over the **same** clause premise
family `qs`, so its nodes are *equal* to the family expression `FGen.nodes`
collects — the forgettability analogue of `Gen.substArg`.  There is no `F`/`FG`
compose-state to state a `⊆` against yet, so these are stated as equalities. -/

/-- **The box forgettability descent keeps the premise family, hence its nodes.** -/
theorem FGen.descBox_nodes {D : DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx}
    {ins : Bool} {T_d : TypeDecl} {σ₀ : Value} {Γ_d : LftCtx}
    {αs : List (Option Lifetime)} {τs : List Value} {C : ForgetClause}
    (hD : D.WellFormed) (hC : T_d.forget = some C)
    (hf : Forgettable D T_d.tyVarCtx Γ_d ins (.box σ₀))
    (hlft : LftSubstOk T_d αs Γ_d Γ)
    (qs : ∀ i (hi : i < T_d.typeVars.length) (ins_i : Bool),
      C.vars[i]? = some (some ins_i) →
      ForgettableT D Δ Γ ins_i
        ((T_d.tyArg τs (T_d.typeVars[i]).name).getD
          (.var (T_d.typeVars[i]).name)))
    (har : (Value.box σ₀).ArityOk D) :
    (FGen.descBox hD hC hf hlft qs har).1.nodes =
      flatMapUpTo T_d.typeVars.length fun i hi =>
        match hc : C.vars[i]? with
        | some (some b) => (qs i hi b hc).nodes
        | _ => [] := by
  simp only [FGen.descBox, FGen.nodes]
  rfl

/-- **The tuple forgettability descent keeps the premise family.** -/
theorem FGen.descTuple_nodes {D : DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx}
    {ins : Bool} {T_d : TypeDecl} {σs : List Value} {Γ_d : LftCtx}
    {αs : List (Option Lifetime)} {τs : List Value} {C : ForgetClause}
    (hD : D.WellFormed) (hC : T_d.forget = some C)
    (hf : Forgettable D T_d.tyVarCtx Γ_d ins (.tuple σs))
    (hlft : LftSubstOk T_d αs Γ_d Γ)
    (qs : ∀ i (hi : i < T_d.typeVars.length) (ins_i : Bool),
      C.vars[i]? = some (some ins_i) →
      ForgettableT D Δ Γ ins_i
        ((T_d.tyArg τs (T_d.typeVars[i]).name).getD
          (.var (T_d.typeVars[i]).name)))
    (har : (Value.tuple σs).ArityOk D) (i : Nat) (hi : i < σs.length) :
    (FGen.descTuple hD hC hf hlft qs har i hi).1.nodes =
      flatMapUpTo T_d.typeVars.length fun i hi =>
        match hc : C.vars[i]? with
        | some (some b) => (qs i hi b hc).nodes
        | _ => [] := by
  simp only [FGen.descTuple, FGen.nodes]
  rfl

/-- **The mutable-loan forgettability descent keeps the premise family.** -/
theorem FGen.descMutLoan_nodes {D : DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx}
    {ins : Bool} {T_d : TypeDecl} {α : Option Lifetime} {σ₀ : Value}
    {Γ_d : LftCtx} {αs : List (Option Lifetime)} {τs : List Value}
    {C : ForgetClause}
    (hD : D.WellFormed) (hC : T_d.forget = some C)
    (hf : Forgettable D T_d.tyVarCtx Γ_d ins (.mutLoan α σ₀))
    (hlft : LftSubstOk T_d αs Γ_d Γ)
    (qs : ∀ i (hi : i < T_d.typeVars.length) (ins_i : Bool),
      C.vars[i]? = some (some ins_i) →
      ForgettableT D Δ Γ ins_i
        ((T_d.tyArg τs (T_d.typeVars[i]).name).getD
          (.var (T_d.typeVars[i]).name)))
    (har : (Value.mutLoan α σ₀).ArityOk D) :
    (FGen.descMutLoan hD hC hf hlft qs har).1.1.nodes =
      flatMapUpTo T_d.typeVars.length fun i hi =>
        match hc : C.vars[i]? with
        | some (some b) => (qs i hi b hc).nodes
        | _ => [] := by
  simp only [FGen.descMutLoan, FGen.nodes]
  rfl

/-- **The shared-loan forgettability descent keeps the premise family.** -/
theorem FGen.descShrLoan_nodes {D : DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx}
    {ins : Bool} {T_d : TypeDecl} {α : Option Lifetime} {σ₀ : Value}
    {Γ_d : LftCtx} {αs : List (Option Lifetime)} {τs : List Value}
    {C : ForgetClause}
    (hD : D.WellFormed) (hC : T_d.forget = some C)
    (hf : Forgettable D T_d.tyVarCtx Γ_d ins (.shrLoan α σ₀))
    (hlft : LftSubstOk T_d αs Γ_d Γ)
    (qs : ∀ i (hi : i < T_d.typeVars.length) (ins_i : Bool),
      C.vars[i]? = some (some ins_i) →
      ForgettableT D Δ Γ ins_i
        ((T_d.tyArg τs (T_d.typeVars[i]).name).getD
          (.var (T_d.typeVars[i]).name)))
    (har : (Value.shrLoan α σ₀).ArityOk D) :
    (FGen.descShrLoan hD hC hf hlft qs har).1.1.nodes =
      flatMapUpTo T_d.typeVars.length fun i hi =>
        match hc : C.vars[i]? with
        | some (some b) => (qs i hi b hc).nodes
        | _ => [] := by
  simp only [FGen.descShrLoan, FGen.nodes]
  rfl

/-- **The constructor-field forgettability descent keeps the premise family.** -/
theorem FGen.descCons_nodes {D : DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx}
    {ins : Bool} {T_d : TypeDecl} {U : String} {nn : Nat}
    {βs : List (Option Lifetime)} {σs υs : List Value} {Γ_d : LftCtx}
    {αs : List (Option Lifetime)} {τs : List Value} {C : ForgetClause}
    (hD : D.WellFormed) (hC : T_d.forget = some C)
    (hf : Forgettable D T_d.tyVarCtx Γ_d ins (.cons U nn βs σs υs))
    (hlft : LftSubstOk T_d αs Γ_d Γ)
    (qs : ∀ i (hi : i < T_d.typeVars.length) (ins_i : Bool),
      C.vars[i]? = some (some ins_i) →
      ForgettableT D Δ Γ ins_i
        ((T_d.tyArg τs (T_d.typeVars[i]).name).getD
          (.var (T_d.typeVars[i]).name)))
    (har : (Value.cons U nn βs σs υs).ArityOk D) (k : Nat) (hk : k < υs.length) :
    (FGen.descCons hD hC hf hlft qs har k hk).1.nodes =
      flatMapUpTo T_d.typeVars.length fun i hi =>
        match hc : C.vars[i]? with
        | some (some b) => (qs i hi b hc).nodes
        | _ => [] := by
  simp only [FGen.descCons, FGen.nodes]
  rfl

/-! ## Category A: the ADT header chain

`Gen.asAdtHeader?` hands over the `adt ≤ adt` derivation each element carries: a
`Subtype-Adt` node hands over itself, and `Subtype-Cons` / `Subtype-Cons-Adt` /
`Subtype-Adt-Struct` hand over their first premise `hadt`.  In every case the
handed-over derivation's nodes are a subset of the element's — at the two unfold
rules a *strict* subset, since the consumed node is dropped. -/

theorem SubtypeT.castBoth_nodes {D : DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx}
    {x x' y y' : Value} (hx : x = x') (hy : y = y')
    (h : SubtypeT D Δ Γ x y) : (SubtypeT.castBoth hx hy h).1.nodes = h.nodes := by
  subst hx; subst hy; rfl

theorem SubtypeT.adtHeader?_nodes_subset {D : DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx} :
    ∀ {a b : Value} (h : SubtypeT D Δ Γ a b) w,
      w ∈ h.adtHeader? → w.hdr.nodes.Sublist h.nodes
  | _, _, .adt hv hv' hlenα hα hlenτ hτ, w, hw => by
      simp only [SubtypeT.adtHeader?] at hw
      rw [Option.mem_def] at hw
      injection hw with hw'
      subst hw'
      show (SubtypeT.castBoth hv hv'
        (SubtypeT.adt hv hv' hlenα hα hlenτ hτ)).1.nodes.Sublist _
      rw [SubtypeT.castBoth_nodes]
  | _, _, .cons hv hv' hadt hlenυ hf, w, hw => by
      simp only [SubtypeT.adtHeader?] at hw
      rw [Option.mem_def] at hw
      injection hw with hw'
      subst hw'
      show hadt.nodes.Sublist _
      simp only [SubtypeT.nodes, SubtypeT.skel]
      exact head_subset_sub_nodes _ _ _ _ _ _
  | _, _, .consAdt st hv hv' hadt hn hft hlenυ hf, w, hw => by
      simp only [SubtypeT.adtHeader?] at hw
      rw [Option.mem_def] at hw
      injection hw with hw'
      subst hw'
      show hadt.nodes.Sublist _
      simp only [SubtypeT.nodes, SubtypeT.skel]
      exact head_subset_sub_nodes _ _ _ _ _ _
  | _, _, .adtStruct st hv hv' hone hadt hft hlenυ hf, w, hw => by
      simp only [SubtypeT.adtHeader?] at hw
      rw [Option.mem_def] at hw
      injection hw with hw'
      subst hw'
      show hadt.nodes.Sublist _
      simp only [SubtypeT.nodes, SubtypeT.skel]
      exact head_subset_sub_nodes _ _ _ _ _ _
  | _, _, .refl _, w, hw => by simp [SubtypeT.adtHeader?] at hw
  | _, _, .mutBorrow _ _ _ _ _, w, hw => by simp [SubtypeT.adtHeader?] at hw
  | _, _, .shrBorrow _ _ _ _, w, hw => by simp [SubtypeT.adtHeader?] at hw
  | _, _, .mutLoan _ _ _ _, w, hw => by simp [SubtypeT.adtHeader?] at hw
  | _, _, .shrLoan _ _ _ _, w, hw => by simp [SubtypeT.adtHeader?] at hw
  | _, _, .box _ _ _, w, hw => by simp [SubtypeT.adtHeader?] at hw
  | _, _, .tuple _ _ _ _, w, hw => by simp [SubtypeT.adtHeader?] at hw
  | _, _, .bot _ _ _ _, w, hw => by simp [SubtypeT.adtHeader?] at hw
  | _, _, .mutBorrowDeadRight _ _ _ _ _, w, hw => by simp [SubtypeT.adtHeader?] at hw
  | _, _, .shrBorrowDeadRight _ _ _ _, w, hw => by simp [SubtypeT.adtHeader?] at hw
  | _, _, .mutLoanDeadLeft _ _ _ _, w, hw => by simp [SubtypeT.adtHeader?] at hw
  | _, _, .shrLoanDeadLeft _ _ _ _, w, hw => by simp [SubtypeT.adtHeader?] at hw
  | _, _, .mutLoanRight _ _ _ _, w, hw => by simp [SubtypeT.adtHeader?] at hw
  | _, _, .mutLoanSame _ _ _, w, hw => by simp [SubtypeT.adtHeader?] at hw
  | _, _, .shrLoanRight _ _ _, w, hw => by simp [SubtypeT.adtHeader?] at hw

/-- Casting an `adt ≤ adt` derivation along argument equations keeps its
    nodes. -/
theorem SubtypeT.castAdt_nodes {D : DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx}
    {T T₂ : String} {αs αs₂ βs βs₂ : List (Option Lifetime)}
    {τs τs₂ σs σs₂ : List Value}
    (hT : T = T₂) (hα : αs = αs₂) (hτ : τs = τs₂) (hβ : βs = βs₂) (hσ : σs = σs₂)
    (h : SubtypeT D Δ Γ (.adt T αs τs) (.adt T βs σs)) :
    (SubtypeT.castAdt hT hα hτ hβ hσ h).1.nodes = h.nodes := by
  subst hT; subst hα; subst hτ; subst hβ; subst hσ; rfl

/-- **The `adt ≤ adt` header a `SubtypeVT` element carries never raises the
    charge**, threading through variance. -/
theorem SubtypeVT.adtHeader?_nodes_subset {D : DeclCtx} {Δ : TyVarCtx}
    {Γ : LftCtx} :
    ∀ {p : Variance} {a b : Value} (h : SubtypeVT D Δ Γ p a b) w,
      w ∈ h.adtHeader? → w.hdr.nodes.Sublist h.nodes
  | _, _, _, .covariant h₀, w, hw => by
      simp only [SubtypeVT.adtHeader?] at hw
      split at hw
      case _ => rw [Option.mem_def] at hw; exact absurd hw (by simp)
      case _ v hv =>
          rw [Option.mem_def] at hw
          injection hw with hw'
          subst hw'
          show (SubtypeVT.covariant v.hdr).nodes.Sublist _
          rw [SubtypeVT.nodes_covariant, SubtypeVT.nodes_covariant]
          exact SubtypeT.adtHeader?_nodes_subset h₀ v
            (by rw [Option.mem_def]; exact hv)
  | _, _, _, .contravariant h₀, w, hw => by
      simp only [SubtypeVT.adtHeader?] at hw
      split at hw
      case _ => rw [Option.mem_def] at hw; exact absurd hw (by simp)
      case _ v hv =>
          rw [Option.mem_def] at hw
          injection hw with hw'
          subst hw'
          show (SubtypeVT.contravariant v.hdr).nodes.Sublist _
          rw [SubtypeVT.nodes_contravariant, SubtypeVT.nodes_contravariant]
          exact SubtypeT.adtHeader?_nodes_subset h₀ v
            (by rw [Option.mem_def]; exact hv)
  | _, _, _, .invariant h₀ h₁, w, hw => by
      simp only [SubtypeVT.adtHeader?] at hw
      split at hw
      case _ wv vv hwv hvv =>
          rw [Option.mem_def] at hw
          injection hw with hw'
          subst hw'
          rw [SubtypeVT.nodes_invariant, SubtypeVT.nodes_invariant,
            SubtypeT.castAdt_nodes]
          exact append_sublist_append
            (SubtypeT.adtHeader?_nodes_subset h₀ wv
              (by rw [Option.mem_def]; exact hwv))
            (SubtypeT.adtHeader?_nodes_subset h₁ vv
              (by rw [Option.mem_def]; exact hvv))
      case _ => rw [Option.mem_def] at hw; exact absurd hw (by simp)

/-- **The ADT header descent never raises the charge**, at the element level. -/
theorem Gen.asAdtHeader?_nodes_subset {D : DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx} :
    ∀ {p : Variance} {a b : Value} (g : Gen D Δ Γ p a b) w,
      w ∈ g.asAdtHeader? → w.hdr.nodes.Sublist g.nodes
  | _, _, _, .base h, w, hw => by
      simp only [Gen.asAdtHeader?] at hw
      split at hw
      case _ => rw [Option.mem_def] at hw; exact absurd hw (by simp)
      case _ v hv =>
          rw [Option.mem_def] at hw
          injection hw with hw'
          subst hw'
          show (Gen.base v.hdr).nodes.Sublist _
          simp only [Gen.nodes]
          exact SubtypeVT.adtHeader?_nodes_subset h v
            (by rw [Option.mem_def]; exact hv)
  | _, _, _, .subst T_d σ αs αs' τs τs' hv hwf har hα hτsh hok ps, w, hw => by
      simp only [Gen.asAdtHeader?] at hw
      split at hw
      case _ => rw [Option.mem_def] at hw; exact absurd hw (by simp)
      case _ wσ hwσ =>
          rw [Option.mem_def] at hw
          injection hw with hw'
          subst hw'
          rw [Gen.castParts_nodes]
          simp only [Gen.nodes]
          exact List.Sublist.refl _
  | _, _, _, .declSub T_d σ_c σ_p Γ_d αs τs hD hsub hok har_c har_p hwc hwp, w,
      hw => by
      simp only [Gen.asAdtHeader?] at hw
      split at hw
      case _ wc wp hwc' hwp' =>
          split at hw
          case isTrue hU =>
              rw [Option.mem_def] at hw
              injection hw with hw'
              subst hw'
              rw [Gen.castParts_nodes]
              simp only [Gen.nodes]
              exact List.nil_sublist _
          case isFalse =>
              rw [Option.mem_def] at hw
              exact absurd hw (by simp)
      case _ => rw [Option.mem_def] at hw; exact absurd hw (by simp)
  | _, _, _, .flip g₀, w, hw => by
      simp only [Gen.asAdtHeader?] at hw
      split at hw
      case _ => rw [Option.mem_def] at hw; exact absurd hw (by simp)
      case _ v hv =>
          rw [Option.mem_def] at hw
          injection hw with hw'
          subst hw'
          show (Gen.flip v.hdr).nodes.Sublist _
          simp only [Gen.nodes]
          exact Gen.asAdtHeader?_nodes_subset g₀ v
            (by rw [Option.mem_def]; exact hv)
  | _, _, _, .both g g', w, hw => by
      simp only [Gen.asAdtHeader?] at hw
      split at hw
      case _ wv vv hwv hvv =>
          rw [Option.mem_def] at hw
          injection hw with hw'
          subst hw'
          show (Gen.both wv.hdr _).nodes.Sublist _
          simp only [Gen.nodes]
          rw [Gen.castParts_nodes]
          exact append_sublist_append
            (Gen.asAdtHeader?_nodes_subset g wv
              (by rw [Option.mem_def]; exact hwv))
            (Gen.asAdtHeader?_nodes_subset g' vv
              (by rw [Option.mem_def]; exact hvv))
      case _ => rw [Option.mem_def] at hw; exact absurd hw (by simp)

theorem GenChain.asAdtHeader?_nodes_subset {D : DeclCtx} {Δ : TyVarCtx}
    {Γ : LftCtx} {p : Variance} :
    ∀ {a b : Value} (c : GenChain D Δ Γ p a b) w,
      w ∈ c.asAdtHeader? → w.hdr.nodes.Sublist c.nodes
  | _, _, .single g, w, hw => by
      simp only [GenChain.asAdtHeader?] at hw
      split at hw
      case _ => rw [Option.mem_def] at hw; exact absurd hw (by simp)
      case _ v hv =>
          rw [Option.mem_def] at hw
          injection hw with hw'
          subst hw'
          show (GenChain.single v.hdr).nodes.Sublist _
          simp only [GenChain.nodes]
          exact Gen.asAdtHeader?_nodes_subset g v
            (by rw [Option.mem_def]; exact hv)
  | _, _, .cons g c, w, hw => by
      simp only [GenChain.asAdtHeader?] at hw
      split at hw
      case _ wv vv hwv hvv =>
          rw [Option.mem_def] at hw
          injection hw with hw'
          subst hw'
          show (GenChain.cons wv.hdr _).nodes.Sublist _
          simp only [GenChain.nodes]
          rw [GenChain.castEnds_nodes]
          exact append_sublist_append
            (Gen.asAdtHeader?_nodes_subset g wv
              (by rw [Option.mem_def]; exact hwv))
            (GenChain.asAdtHeader?_nodes_subset c vv
              (by rw [Option.mem_def]; exact hvv))
      case _ => rw [Option.mem_def] at hw; exact absurd hw (by simp)

/-- The ADT header descent does not raise `comp₁`, at the chain level. -/
theorem GenChain.asAdtHeader?_comp₁_le {D : DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx}
    {p : Variance} {a b : Value} (c : GenChain D Δ Γ p a b) :
    ∀ w ∈ c.asAdtHeader?, w.hdr.comp₁ ≤ c.comp₁ := by
  intro w hw
  exact DerivSkel.card_le_card_of_subset
    (GenChain.asAdtHeader?_nodes_subset c w hw).subset

/-! ## Normalisation does not raise `comp₁`

`GenChain.normaliseFull` hands out `subst` blocks over type variables, literals
and `⊥` (each replacing a block by a sub-derivation, or by a node-free real
derivation) and drops reflexivity elements.  None of these can add an
ADT-unfolding node, so the node set only shrinks.  The bound itself is *carried*
as a field of `normaliseFull`'s `.inr` result (`c'.nodes.Sublist c.nodes`, discharged
inside `Step/Normalise.lean` where each leaf is still syntactically
`of_le`/`refl_self`/`botV`); this corollary turns that node subset into the
`comp₁` bound the rewired construction composes a descent against. -/

/-- **Normalisation does not raise `comp₁`.**  Any chain whose nodes are a subset
    of another's has no larger charge — the bridge `composeFuel` uses to order a
    descent against the state it was *given* rather than the normalised one. -/
theorem GenChain.comp₁_le_of_nodes_subset {D : DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx}
    {p : Variance} {a b : Value} {c c' : GenChain D Δ Γ p a b}
    (h : c'.nodes.Sublist c.nodes) : c'.comp₁ ≤ c.comp₁ :=
  DerivSkel.card_le_card_of_subset h.subset

/-- The `Subperm` form.  Since §69 the fourth normalisation pass
    (`GenChain.pushFlips`) reports its node clause as a `Subperm` — pushing a
    `flip` into an invariant `base` element *reorders* the two halves — and
    `comp₁` only ever reads the node list through `⊆`. -/
theorem GenChain.comp₁_le_of_nodes_subperm {D : DeclCtx} {Δ : TyVarCtx}
    {Γ : LftCtx} {p : Variance} {a b : Value} {c c' : GenChain D Δ Γ p a b}
    (h : c'.nodes.Subperm c.nodes) : c'.comp₁ ≤ c.comp₁ :=
  DerivSkel.card_le_card_of_subset h.subset

/-- `nodes` depends only on the derivation's skeleton, so it is transported by a
    heterogeneous equality between derivations at (definitionally) equal endpoints. -/
theorem SubtypeVT.nodes_of_heq {D : DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx}
    {p : Variance} {a b a' b' : Value}
    (h : SubtypeVT D Δ Γ p a b) (h' : SubtypeVT D Δ Γ p a' b')
    (ea : a = a') (eb : b = b') (hh : HEq h h') : h.nodes = h'.nodes := by
  subst ea; subst eb; cases hh; rfl

end BorrowCheck.BC
