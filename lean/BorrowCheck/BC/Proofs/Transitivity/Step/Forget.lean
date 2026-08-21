/-
  BorrowCheck.BC.Proofs.Transitivity.Step.Forget — descending a forgettability
  derivation.

  The mirror of `Step.Shapes` for `ForgettableT`.  `forgetBack` transports
  forgettability backwards along a chain, so it needs one descent per rule of
  the forgettability judgement.
-/
import BorrowCheck.BC.Proofs.Transitivity.Step.Shapes

namespace BorrowCheck.BC

/-! ## Towards the ADT descent

`Subtype.adt_inv` (`BC/Proofs/Variance.lean:883`) states its conclusion with
nested `∃ _ : _, _`, which cannot be taken apart from a `Type`-valued definition:
extracting the length equalities would need `Exists.choose`.  The conjunction
form below is the one the descent can use. -/

/-- **Inverting `Subtype-Adt`, in conjunction form.**  The same content as
    `Subtype.adt_inv`, stated so that `.1` / `.2` reach the components. -/
theorem Subtype.adt_inv_and {D : DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx}
    {T : String} {αs αs' : List (Option Lifetime)} {τs τs' : List Value}
    (h : Subtype D Δ Γ (.adt T αs τs) (.adt T αs' τs')) :
    αs.length = αs'.length ∧ τs.length = τs'.length ∧
      (∀ i (hi : i < αs.length) (hi' : i < αs'.length),
        LftComp Γ ((D.lookup T).lftVariance i) αs[i] αs'[i]) ∧
      (∀ j (hj : j < τs.length) (hj' : j < τs'.length),
        SubtypeV D Δ Γ ((D.lookup T).tyVarVariance j) τs[j] τs'[j]) := by
  obtain ⟨hlenα, hlenτ, hlft, hargs⟩ := h.adt_inv
  exact ⟨hlenα, hlenτ, hlft, hargs⟩

/-- The variance-indexed companion of `Subtype.adt_inv_and`. -/
theorem SubtypeV.adt_inv_and {D : DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx}
    {p : Variance} {T : String} {αs αs' : List (Option Lifetime)}
    {τs τs' : List Value}
    (h : SubtypeV D Δ Γ p (.adt T αs τs) (.adt T αs' τs')) :
    αs.length = αs'.length ∧ τs.length = τs'.length := by
  cases h with
  | covariant h => exact ⟨h.adt_inv_and.1, h.adt_inv_and.2.1⟩
  | contravariant h => exact ⟨h.adt_inv_and.1.symm, h.adt_inv_and.2.1.symm⟩
  | invariant h _ => exact ⟨h.adt_inv_and.1, h.adt_inv_and.2.1⟩

/-! ## Descending a forgettability derivation

`forgetBack` — transporting `ForgettableT D Δ Γ ins b` backwards along a
`GenChain … a b` — reuses *everything* above: its normalisation steps are
`GenChain.handOut` and `GenChain.dropReflCons`, and its structural cases descend
the chain with `GenChain.asBox?` / `asTuple?` while descending the forgettability
derivation alongside.  Only the second half is new, and it is simpler: there is
no `Forgettable-Refl`, so every descent strictly shrinks and no `isReflB`
hypothesis is needed. -/

/-- **Descending forgettability of a box.**  `Forgettable-Box` is the only rule
    that concludes forgettability of a box.

    The `nodes` clause is what the migrated `F` measure reads: `ForgetState`'s
    first component is the *card* of the state's node set, so every descent has
    to report that the derivation half's occurrences survive as a `Sublist`. -/
def ForgettableT.descBox {D : DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx} {ins : Bool}
    {τ : Value} (h : ForgettableT D Δ Γ ins (.box τ)) :
    { h' : ForgettableT D Δ Γ ins τ //
      h'.npromo ≤ h.npromo ∧ h'.size < h.size ∧ h'.nodes.Sublist h.nodes } := by
  cases h with
  | box hv h' =>
      injection hv with hτ
      subst hτ
      refine ⟨h', Nat.le_refl _, by simp only [ForgettableT.size]; omega, ?_⟩
      simp only [ForgettableT.nodes, ForgettableT.skel, DerivSkel.nodes,
        List.map_cons, List.map_nil, List.flatten_cons, List.flatten_nil,
        List.append_nil]
      exact List.Sublist.refl _
  | _ => exfalso; simp_all

/-- **Descending forgettability of a tuple.** -/
def ForgettableT.descTuple {D : DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx} {ins : Bool}
    {σs : List Value} (h : ForgettableT D Δ Γ ins (.tuple σs)) :
    { hs : ∀ i (hi : i < σs.length), ForgettableT D Δ Γ ins σs[i] //
      ∀ i (hi : i < σs.length),
        (hs i hi).npromo ≤ h.npromo ∧ (hs i hi).size < h.size ∧
          (hs i hi).nodes.Sublist h.nodes } := by
  cases h with
  | tuple hv hs =>
      injection hv with hσ
      subst hσ
      refine ⟨fun i hi => hs i hi, fun i hi => ⟨?_, ?_, ?_⟩⟩
      · simp only [ForgettableT.npromo]
        exact le_sumUpTo (fun j hj => (hs j hj).npromo) i hi
      · have := le_sumUpTo (fun j hj => (hs j hj).size) i hi
        simp only [ForgettableT.size]
        omega
      · simp only [ForgettableT.nodes, ForgettableT.skel, DerivSkel.nodes,
          map_listUpTo]
        exact sublist_flatten_listUpTo (fun j hj => (hs j hj).skel.nodes) i hi
  | _ => exfalso; simp_all

/-- **Descending forgettability of a mutable loan.** -/
def ForgettableT.descMutLoan {D : DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx}
    {ins : Bool} {β : Option Lifetime} {τ : Value}
    (h : ForgettableT D Δ Γ ins (.mutLoan β τ)) :
    { h' : ForgettableT D Δ Γ ins τ //
      h'.npromo ≤ h.npromo ∧ h'.size < h.size ∧ h'.nodes.Sublist h.nodes } ×'
    PLift (ins = true ∨ LftDead Γ β) := by
  cases h with
  | mutLoan hv h' hor =>
      injection hv with hβ hτ
      subst hβ; subst hτ
      refine ⟨⟨h', Nat.le_refl _, by simp only [ForgettableT.size]; omega, ?_⟩,
        ⟨hor⟩⟩
      simp only [ForgettableT.nodes, ForgettableT.skel, DerivSkel.nodes,
        List.map_cons, List.map_nil, List.flatten_cons, List.flatten_nil,
        List.append_nil]
      exact List.Sublist.refl _
  | _ => exfalso; simp_all

/-- **Descending forgettability of a shared loan.** -/
def ForgettableT.descShrLoan {D : DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx}
    {ins : Bool} {β : Option Lifetime} {τ : Value}
    (h : ForgettableT D Δ Γ ins (.shrLoan β τ)) :
    { h' : ForgettableT D Δ Γ ins τ //
      h'.npromo ≤ h.npromo ∧ h'.size < h.size ∧ h'.nodes.Sublist h.nodes } ×'
    PLift (ins = true ∨ LftDead Γ β) := by
  cases h with
  | shrLoan hv h' hor =>
      injection hv with hβ hτ
      subst hβ; subst hτ
      refine ⟨⟨h', Nat.le_refl _, by simp only [ForgettableT.size]; omega, ?_⟩,
        ⟨hor⟩⟩
      simp only [ForgettableT.nodes, ForgettableT.skel, DerivSkel.nodes,
        List.map_cons, List.map_nil, List.flatten_cons, List.flatten_nil,
        List.append_nil]
      exact List.Sublist.refl _
  | _ => exfalso; simp_all

/-- **Descending forgettability of a constructor value.** -/
def ForgettableT.descCons {D : DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx} {ins : Bool}
    {T : String} {n : Nat} {αs : List (Option Lifetime)} {τs υs : List Value}
    (h : ForgettableT D Δ Γ ins (.cons T n αs τs υs)) :
    { hs : ∀ k (hk : k < υs.length), ForgettableT D Δ Γ ins υs[k] //
      ∀ k (hk : k < υs.length),
        (hs k hk).npromo ≤ h.npromo ∧ (hs k hk).size < h.size ∧
          (hs k hk).nodes.Sublist h.nodes } := by
  cases h with
  | cons hv _ _ _ _ hs =>
      injection hv with hT hn hα hτ hυ
      subst hT; subst hn; subst hα; subst hτ; subst hυ
      refine ⟨fun k hk => hs k hk, fun k hk => ⟨?_, ?_, ?_⟩⟩
      · simp only [ForgettableT.npromo]
        exact le_sumUpTo (fun j hj => (hs j hj).npromo) k hk
      · have := le_sumUpTo (fun j hj => (hs j hj).size) k hk
        simp only [ForgettableT.size]
        omega
      · simp only [ForgettableT.nodes, ForgettableT.skel, DerivSkel.nodes,
          map_listUpTo]
        exact sublist_flatten_listUpTo (fun j hj => (hs j hj).skel.nodes) k hk
  | _ => exfalso; simp_all

/-- **Descending forgettability of a mutable borrow.**  Two rules conclude it:
    `Forgettable-MutableBorrow`, which also asks the current type to be
    forgettable *inside*, and `Forgettable-MutableBorrow-Endable`, which asks
    only for the subtyping and at the unkilled context.

    ⚠ §78 adds the **`nodes` clause** to each component, exactly as `descBox`
    and `descMutLoan` carry one: `forgetMutBorrow` (`ForgetBack.lean`) descends
    the current half with `ForgettableT.descMutBorrow`'s second component and so
    has to report that the derivation half's ADT-unfolding occurrences survive
    as a `Sublist`, which is what the migrated `F` measure's first component
    reads.  Both clauses are immediate: a `Forgettable-MutableBorrow` skeleton's
    children are `[hsub.skel, hf.skel]`, so one half is a prefix of the nodes and
    the other a suffix. -/
def ForgettableT.descMutBorrow {D : DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx}
    {ins : Bool} {β : Option Lifetime} {τ_p τ_c : Value}
    (h : ForgettableT D Δ Γ ins (.mutBorrow β τ_p τ_c)) :
    ({ hsub : SubtypeT D Δ (Γ.kill β) τ_c τ_p //
        hsub.npromo ≤ h.npromo ∧ hsub.size < h.size ∧
          hsub.nodes.Sublist h.nodes } ×'
      { hf : ForgettableT D Δ Γ true τ_c //
        hf.npromo ≤ h.npromo ∧ hf.size < h.size ∧
          hf.nodes.Sublist h.nodes }) ⊕'
    { hsub : SubtypeT D Δ Γ τ_c τ_p //
        hsub.npromo ≤ h.npromo ∧ hsub.size < h.size ∧
          hsub.nodes.Sublist h.nodes } := by
  cases h with
  | mutBorrow hv hsub hf =>
      injection hv with hβ hp hc
      subst hβ; subst hp; subst hc
      refine .inl ⟨⟨hsub, ?_, ?_, ?_⟩, ⟨hf, ?_, ?_, ?_⟩⟩
      · simp only [ForgettableT.npromo]; omega
      · simp only [ForgettableT.size]; omega
      · simp only [ForgettableT.nodes, ForgettableT.skel, SubtypeT.nodes,
          DerivSkel.nodes, List.map_cons, List.map_nil, List.flatten_cons,
          List.flatten_nil, List.append_nil]
        exact List.sublist_append_left _ _
      · simp only [ForgettableT.npromo]; omega
      · simp only [ForgettableT.size]; omega
      · simp only [ForgettableT.nodes, ForgettableT.skel,
          DerivSkel.nodes, List.map_cons, List.map_nil, List.flatten_cons,
          List.flatten_nil, List.append_nil]
        exact List.sublist_append_right _ _
  | mutBorrowEndable hv hsub =>
      injection hv with hβ hp hc
      subst hβ; subst hp; subst hc
      refine .inr ⟨hsub, Nat.le_refl _, by simp only [ForgettableT.size]; omega,
        ?_⟩
      simp only [ForgettableT.nodes, ForgettableT.skel,
        DerivSkel.nodes, List.map_cons, List.map_nil, List.flatten_cons,
        List.flatten_nil, List.append_nil]
      exact List.Sublist.refl _
  | _ => exfalso; simp_all

/-- A comparison in both directions is an invariant comparison — needed when an
    `invariant` chain element is descended into an ADT's type arguments: each
    direction contributes one half. -/
def SubtypeVT.bothToInvariant {D : DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx}
    {v : Variance} {x y : Value} (h : SubtypeVT D Δ Γ v x y)
    (h' : SubtypeVT D Δ Γ v y x) : SubtypeVT D Δ Γ .invariant x y := by
  cases v with
  | covariant => exact .invariant h.out_cov h'.out_cov
  | contravariant => exact .invariant h'.out_contra h.out_contra
  | invariant => exact .invariant h.out_inv.1 h.out_inv.2

/-- A reflexivity comparison carries no ADT-unfolding node. -/
theorem SubtypeVT.npromo_refl_self {D : DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx}
    {v : Variance} {τ : Value} :
    (SubtypeVT.refl_self : SubtypeVT D Δ Γ v τ τ).npromo = 0 := by
  cases v with
  | covariant => rfl
  | contravariant => rfl
  | invariant => rfl

/-- A reflexivity comparison has size at most three — two at `covariant` and
    `contravariant`, three at `invariant`. -/
theorem SubtypeVT.size_refl_self_le {D : DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx}
    {v : Variance} {τ : Value} :
    (SubtypeVT.refl_self : SubtypeVT D Δ Γ v τ τ).size ≤ 3 := by
  cases v with
  | covariant => simp [SubtypeVT.refl_self, SubtypeVT.of_both, SubtypeVT.size,
      SubtypeT.size]
  | contravariant => simp [SubtypeVT.refl_self, SubtypeVT.of_both, SubtypeVT.size,
      SubtypeT.size]
  | invariant => simp [SubtypeVT.refl_self, SubtypeVT.of_both, SubtypeVT.size,
      SubtypeT.size]

theorem SubtypeVT.npromo_bothToInvariant {D : DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx}
    {v : Variance} {x y : Value} (h : SubtypeVT D Δ Γ v x y)
    (h' : SubtypeVT D Δ Γ v y x) :
    (SubtypeVT.bothToInvariant h h').npromo ≤ h.npromo + h'.npromo := by
  cases v with
  | covariant =>
      cases h with | covariant _ =>
        cases h' with | covariant _ =>
          simp only [SubtypeVT.bothToInvariant, SubtypeVT.out_cov,
            SubtypeVT.npromo]
          omega
  | contravariant =>
      cases h with | contravariant _ =>
        cases h' with | contravariant _ =>
          simp only [SubtypeVT.bothToInvariant, SubtypeVT.out_contra,
            SubtypeVT.npromo]
          omega
  | invariant =>
      cases h with | invariant _ _ =>
        simp only [SubtypeVT.bothToInvariant, SubtypeVT.out_inv, SubtypeVT.npromo]
        omega

/-- **The two halves cost one node less than their sum.**  At `covariant` and
    `contravariant` the rebuilt node reuses both derivations and drops one
    wrapper; at `invariant` it reuses only the first, and the second is at least
    one. -/
theorem SubtypeVT.size_bothToInvariant {D : DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx}
    {v : Variance} {x y : Value} (h : SubtypeVT D Δ Γ v x y)
    (h' : SubtypeVT D Δ Γ v y x) :
    (SubtypeVT.bothToInvariant h h').size + 1 ≤ h.size + h'.size := by
  cases v with
  | covariant =>
      cases h with | covariant _ =>
        cases h' with | covariant _ =>
          simp only [SubtypeVT.bothToInvariant, SubtypeVT.out_cov, SubtypeVT.size]
          omega
  | contravariant =>
      cases h with | contravariant _ =>
        cases h' with | contravariant _ =>
          simp only [SubtypeVT.bothToInvariant, SubtypeVT.out_contra,
            SubtypeVT.size]
          omega
  | invariant =>
      cases h with | invariant _ _ =>
        have := h'.size_pos
        simp only [SubtypeVT.bothToInvariant, SubtypeVT.out_inv, SubtypeVT.size]
        omega

/-- **Descending the header of an ADT comparison.**  Only `Subtype-Refl` and
    `Subtype-Adt` relate two *folded* ADTs; the two unfolding rules have a
    constructor value on one side.

    The measure facts are conditional on the node not being `Subtype-Refl`,
    and — unlike the box and tuple descents — there is no unconditional bound:
    `SubtypeVT.refl_self` has size `2` while `Subtype-Refl` has size `1`, so a
    reflexivity node's type arguments are *larger* than the node.  That costs
    nothing, because `GenChain.dropReflCons` removes those elements first. -/
def SubtypeT.descAdt {D : DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx} {T : String}
    {αs αs' : List (Option Lifetime)} {τs τs' : List Value}
    (h : SubtypeT D Δ Γ (.adt T αs τs) (.adt T αs' τs')) :
    (_ : αs.length = αs'.length) ×' (_ : τs.length = τs'.length) ×'
    (_ : ∀ i (hi : i < αs.length) (hi' : i < αs'.length),
      LftComp Γ ((D.lookup T).lftVariance i) αs[i] αs'[i]) ×'
    { hs : ∀ j (hj : j < τs.length) (hj' : j < τs'.length),
        SubtypeVT D Δ Γ ((D.lookup T).tyVarVariance j) τs[j] τs'[j] //
      ∀ j (hj : j < τs.length) (hj' : j < τs'.length),
        (hs j hj hj').npromo ≤ h.npromo ∧ (hs j hj hj').size ≤ h.size + 2 ∧
          (h.isReflB = false → (hs j hj hj').size < h.size) } := by
  cases h with
  | refl heq =>
      injection heq with _ hα hτ
      subst hα; subst hτ
      refine ⟨rfl, rfl, fun _ _ _ => LftComp.refl_self,
        fun _ _ _ => SubtypeVT.refl_self, fun j hj _ => ⟨?_, ?_, ?_⟩⟩
      · rw [SubtypeVT.npromo_refl_self]
        exact Nat.zero_le _
      · have := SubtypeVT.size_refl_self_le (D := D) (Δ := Δ) (Γ := Γ)
          (v := (D.lookup T).tyVarVariance j) (τ := τs[j])
        simp only [SubtypeT.size]
        omega
      · intro hnr; simp [SubtypeT.isReflB] at hnr
  | adt hv hv' hlenα hα hlenτ hτ =>
      injection hv with hT₀ hα₀ hτ₀
      injection hv' with hT₁ hα₁ hτ₁
      subst hT₀; subst hα₀; subst hτ₀; subst hα₁; subst hτ₁
      cases hT₁
      refine ⟨hlenα, hlenτ, fun i hi _ => hα i hi, fun j hj _ => hτ j hj,
        fun j hj _ => ⟨?_, ?_, fun _ => ?_⟩⟩
      · simp only [SubtypeT.npromo]
        exact le_sumUpTo (fun k hk => (hτ k hk).npromo) j hj
      · have := le_sumUpTo (fun k hk => (hτ k hk).size) j hj
        simp only [SubtypeT.size]
        omega
      · have := le_sumUpTo (fun k hk => (hτ k hk).size) j hj
        simp only [SubtypeT.size]
        omega
  | _ => exfalso; simp_all

end BorrowCheck.BC
