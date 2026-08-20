/-
  BorrowCheck.BC.Proofs.Transitivity.GenNodesBase — node infrastructure that
  must be visible *inside* the construction modules.

  `GenNodes.lean` reads the ADT-unfolding node set off the state, but it sits at
  the very bottom of the dependency graph (it imports every `Step/*` module).
  The `comp₁`-as-a-function-of-the-state design carries the node-subset fact
  *inside* `AdtArgsG` / `AdtFieldsG` (in `Step/Adt.lean` / `Step/Fields.lean`),
  so the pieces of that fact — `Gen.nodes` and the `SubtypeVT.descAdt` node
  chain — must be available *upstream* of those structures.

  This module holds exactly the node machinery that depends on nothing past
  `Step/Forget.lean`:

  * `flatMapUpTo`, the `List`-valued family iterator matching `Roots.ofFamL`;
  * `Gen.nodes`, `FGen.nodes`, `GenChain.nodes`, mirroring `Gen.roots` and
    `GenChain.roots` clause for clause;
  * the `SubtypeT` / `SubtypeVT` node equalities and the ADT type-argument
    descent subset facts (`SubtypeT.descAdt_nodes_subset`), everything except
    `SubtypeVT.descAdt_nodes_subset` itself, which needs `SubtypeVT.descAdt`
    from `Step/Adt.lean` and is proved there.

  `GenNodes.lean` imports this module and reuses everything here; nothing is
  duplicated.
-/
import BorrowCheck.BC.Proofs.Transitivity.SubtypeTNodes
import BorrowCheck.BC.Proofs.Transitivity.Step.Forget

namespace BorrowCheck.BC

/-! ## List helpers -/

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

/-- A member skeleton's nodes are among the flattened node lists of the list. -/
theorem subset_flatten_map_nodes_of_mem {c : DerivSkel} {cs : List DerivSkel}
    (hc : c ∈ cs) : c.nodes ⊆ (cs.map DerivSkel.nodes).flatten := by
  intro x hx
  exact List.mem_flatten.mpr ⟨c.nodes, List.mem_map.mpr ⟨c, hc, rfl⟩, hx⟩

/-- Two families whose members hold the same nodes give the same flattened node
    list — the congruence `ForgettableT.nodes_mono_inside` needs for its family
    constructors, where the two skeletons differ only in the `inside` flag that
    `DerivSkel.nodes` ignores. -/
theorem flatten_map_nodes_listUpTo_congr {n : Nat}
    {f g : (i : Nat) → i < n → DerivSkel}
    (h : ∀ i (hi : i < n), (f i hi).nodes = (g i hi).nodes) :
    ((listUpTo n f).map DerivSkel.nodes).flatten
      = ((listUpTo n g).map DerivSkel.nodes).flatten := by
  induction n with
  | zero => rfl
  | succ n ih =>
      simp only [listUpTo, List.map_cons, List.flatten_cons,
        h n (Nat.lt_succ_self n),
        ih (f := fun i hi => f i (Nat.lt_succ_of_lt hi))
           (g := fun i hi => g i (Nat.lt_succ_of_lt hi))
          fun i hi => h i (Nat.lt_succ_of_lt hi)]

/-- A child's nodes are among an unfolding node's (which lists itself first). -/
theorem head_subset_sub_nodes (t : SubTag) (a b : Value) (c : DerivSkel)
    (cs : List DerivSkel) :
    c.nodes ⊆ (DerivSkel.sub t a b (c :: cs)).nodes := by
  rw [DerivSkel.nodes]
  intro x hx
  refine List.mem_append_right _ ?_
  simp only [List.map_cons, List.flatten_cons]
  exact List.mem_append_left _ hx

/-! ## The `SubtypeT` / `SubtypeVT` ADT type-argument descent

`Subtype-Adt` compares two folded ADTs argument by argument.  Its tag `.adt` is
**not** an ADT unfolding (`SubTag.isUnfold .adt = false`), so descending into a
type argument is *tuple-like*. -/

/-- A component of `Subtype-Adt` holds only nodes the adt node holds. -/
theorem SubtypeT.nodes_adt_subset {D : DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx}
    {v₀ v₁ : Value} {T : String} {αs αs' : List (Option Lifetime)}
    {τs τs' : List Value} (h₀ : v₀ = .adt T αs τs) (h₁ : v₁ = .adt T αs' τs')
    (hlenα : αs.length = αs'.length)
    (hα : ∀ i (hi : i < αs.length),
      LftComp Γ ((D.lookup T).lftVariance i) αs[i] αs'[i])
    (hlenτ : τs.length = τs'.length)
    (hτ : ∀ j (hj : j < τs.length),
      SubtypeVT D Δ Γ ((D.lookup T).tyVarVariance j) τs[j] τs'[j])
    (j : Nat) (hj : j < τs.length) :
    (hτ j hj).nodes ⊆ (SubtypeT.adt h₀ h₁ hlenα hα hlenτ hτ).nodes := by
  simp only [SubtypeT.nodes, SubtypeT.skel, DerivSkel.nodes_ordinary .adt rfl]
  exact subset_flatten_map_nodes_listUpTo (fun k hk => (hτ k hk).skel) j hj

/-- Reversing a comparison's variance only reshuffles its nodes. -/
theorem SubtypeVT.reverseVariance_nodes_subset {D : DeclCtx} {Δ : TyVarCtx}
    {Γ : LftCtx} {v : Variance} {x y : Value} (h : SubtypeVT D Δ Γ v x y) :
    h.reverseVariance.nodes ⊆ h.nodes := by
  cases h with
  | covariant h₀ =>
      show (SubtypeVT.contravariant h₀).nodes ⊆ _
      rw [SubtypeVT.nodes_contravariant, SubtypeVT.nodes_covariant]
      exact List.Subset.refl _
  | contravariant h₀ =>
      show (SubtypeVT.covariant h₀).nodes ⊆ _
      rw [SubtypeVT.nodes_covariant, SubtypeVT.nodes_contravariant]
      exact List.Subset.refl _
  | invariant h₀ h₁ =>
      show (SubtypeVT.invariant h₁ h₀).nodes ⊆ _
      rw [SubtypeVT.nodes_invariant, SubtypeVT.nodes_invariant]
      intro x hx
      rcases List.mem_append.mp hx with hx | hx
      · exact List.mem_append_right _ hx
      · exact List.mem_append_left _ hx

/-- Merging two halves into an invariant comparison adds no node. -/
theorem SubtypeVT.bothToInvariant_nodes_subset {D : DeclCtx} {Δ : TyVarCtx}
    {Γ : LftCtx} {v : Variance} {x y : Value} (h : SubtypeVT D Δ Γ v x y)
    (h' : SubtypeVT D Δ Γ v y x) :
    (SubtypeVT.bothToInvariant h h').nodes ⊆ h.nodes ++ h'.nodes := by
  cases v with
  | covariant =>
      cases h with | covariant a =>
        cases h' with | covariant b =>
          show (SubtypeVT.invariant a b).nodes ⊆ _
          rw [SubtypeVT.nodes_invariant, SubtypeVT.nodes_covariant,
            SubtypeVT.nodes_covariant]
          exact List.Subset.refl _
  | contravariant =>
      cases h with | contravariant a =>
        cases h' with | contravariant b =>
          show (SubtypeVT.invariant b a).nodes ⊆ _
          rw [SubtypeVT.nodes_invariant, SubtypeVT.nodes_contravariant,
            SubtypeVT.nodes_contravariant]
          intro x hx
          rcases List.mem_append.mp hx with hx | hx
          · exact List.mem_append_right _ hx
          · exact List.mem_append_left _ hx
  | invariant =>
      cases h with | invariant a b =>
        show (SubtypeVT.invariant a b).nodes ⊆ _
        rw [SubtypeVT.nodes_invariant]
        exact List.subset_append_left _ _

/-- **The `SubtypeT` ADT descent never raises the charge.** -/
theorem SubtypeT.descAdt_nodes_subset {D : DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx}
    {T : String} {αs αs' : List (Option Lifetime)} {τs τs' : List Value}
    (h : SubtypeT D Δ Γ (.adt T αs τs) (.adt T αs' τs'))
    (j : Nat) (hj : j < τs.length) (hj' : j < τs'.length) :
    (h.descAdt.2.2.2.1 j hj hj').nodes ⊆ h.nodes := by
  cases h with
  | refl heq =>
      injection heq with _ hα hτ; subst hα; subst hτ
      show (SubtypeVT.refl_self).nodes ⊆ _
      rw [SubtypeVT.nodes_refl_self]
      exact List.nil_subset _
  | adt hv hv' hlenα hα hlenτ hτ =>
      injection hv with hT₀ hα₀ hτ₀
      injection hv' with hT₁ hα₁ hτ₁
      subst hT₀; subst hα₀; subst hτ₀; subst hα₁; subst hτ₁; cases hT₁
      show (hτ j hj).nodes ⊆ _
      exact SubtypeT.nodes_adt_subset rfl rfl hlenα hα hlenτ hτ j hj
  | _ => exfalso; simp_all

/-- Casting a chain element's parts does not touch what it holds. -/
theorem Gen.castParts_nodes {D : DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx}
    {p : Variance} {x x' y y' : Value} (hx : x = x') (hy : y = y')
    (g : Gen D Δ Γ p x y) : (Gen.castParts hx hy g).1.nodes = g.nodes := by
  subst hx; subst hy; rfl

end BorrowCheck.BC
