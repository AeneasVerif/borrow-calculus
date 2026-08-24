/-
  Scratch.GatedSurvivors — two questions about the global-coverage measurement.

  Additive probe.  Not imported by `BorrowCheck.BC`.  No `sorry`, no `axiom`,
  no `native_decide`.

  **A.** The model reports 30 fall-through survivors, "every one a GATED rule",
  all `base+base`, in three families:

      mutLoanRight        + {mutLoan, box, mutBorrow, shrLoan, tuple}   (21)
      {mutBorrowDeadRight, shrBorrowDeadRight} + {adt, cons, mutLoan, shrLoan}  (6)
      bot                 + {mutBorrow, tuple}                          (3)

  Read as *adjacent* covariant pairs, fourteen of the fifteen shape-pairs are
  **uninhabitable**: the gated rule fixes its RIGHT endpoint's head constructor,
  the successor fixes its LEFT endpoint's, and in a `GenChain.cons` those are the
  same `Value`.  That is proved below, generically.

  **B.** A robustness check on `FloorReach.floorShape_not_reachable` against a
  proposed new `Reachable` arm (`loanCancelBlk`).  The arm is not in either
  tree, so it cannot be checked directly; what is checked here is the exact
  obligation it must carry — and that `Descends` + `nodes.Sublist`, the two
  obligations its author cites, do **not** suffice.
-/
import BorrowCheck.BC.Proofs.Transitivity.NoDeclSub
import BorrowCheck.BC.Proofs.Transitivity.SubtypeTCompose

namespace BorrowCheck.BC
namespace GatedSurvivors

open NoDeclSub

variable {D : DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx}

/-! # A. The gated survivors' endpoint arithmetic

`Value.headTag` (`Proofs/SubstDecl.lean:2156`) gives one tag per `Value`
constructor.  Each rule below pins one of its two endpoints to a constructor,
**read from the constructor's own equation** in `SubtypeT`
(`Proofs/Transitivity/SubtypeT.lean:32-172`), never from a comment. -/

/-- **The clash principle.**  In `GenChain.cons g c` the middle `Value` is
    shared *by construction* (`g : Gen … a m`, `c : GenChain … m b`), so two
    incompatible head tags for it are a contradiction. -/
theorem endpoint_clash {m : Value} {t₁ t₂ : Value.HeadTag}
    (h₁ : m.headTag = t₁) (h₂ : m.headTag = t₂) (hne : t₁ ≠ t₂) : False :=
  hne (h₁.symm.trans h₂)

/-! ## A.1 What each GATED rule forces at its RIGHT endpoint

Every premise of every constructor is bound, so these are inversions with
nothing dropped. -/

/-- `Subtype-Bot` (`SubtypeT.lean:85`). -/
theorem bot_rightTag {v₀ v₁ τ τ_b : Value}
    (_hv : v₀ = τ) (hv' : v₁ = .bot τ_b)
    (_hfg : ForgettableT D Δ Γ false τ) (_hc : Compat D τ_b τ) :
    v₁.headTag = .bot := by subst hv'; rfl

/-- `Subtype-MutableBorrow-Dead-Right` (`SubtypeT.lean:92`). -/
theorem mutBorrowDeadRight_rightTag {v₀ v₁ : Value} {α : Option Lifetime}
    {τ_p τ_c : Value} (hv' : v₁ = .mutBorrow α τ_p τ_c)
    (_hd : LftDead Γ α) (_hfg : ForgettableT D Δ Γ false v₀)
    (_hc : Compat D τ_p τ_c) (_hc' : Compat D v₀ (.mutBorrow α τ_p τ_c)) :
    v₁.headTag = .mutBorrow := by subst hv'; rfl

/-- `Subtype-SharedBorrow-Dead-Right` (`SubtypeT.lean:101`). -/
theorem shrBorrowDeadRight_rightTag {v₀ v₁ : Value} {α : Option Lifetime}
    {τ : Value} (hv' : v₁ = .shrBorrow α τ)
    (_hd : LftDead Γ α) (_hfg : ForgettableT D Δ Γ false v₀)
    (_hc : Compat D v₀ (.shrBorrow α τ)) :
    v₁.headTag = .shrBorrow := by subst hv'; rfl

/-- `Subtype-MutableLoan-Right` (`SubtypeT.lean:125`) — the rule behind 21 of
    the 30 reported survivors. -/
theorem mutLoanRight_rightTag {v₀ v₁ τ τ' : Value} {α : Option Lifetime}
    (_hv : v₀ = τ) (hv' : v₁ = .mutLoan α τ')
    (_hin : SubtypeT D Δ (Γ.kill α) τ τ') (_hfg : ForgettableT D Δ Γ true τ) :
    v₁.headTag = .mutLoan := by subst hv'; rfl

/-! ## A.2 What each COMPARISON rule forces at its LEFT endpoint -/

/-- `Subtype-Box`. -/
theorem box_leftTag {v₀ v₁ τ τ' : Value} (hv : v₀ = .box τ) (_hv' : v₁ = .box τ')
    (_h : SubtypeT D Δ Γ τ τ') : v₀.headTag = .box := by subst hv; rfl

/-- `Subtype-Tuple`. -/
theorem tuple_leftTag {v₀ v₁ : Value} {τs τs' : List Value}
    (hv : v₀ = .tuple τs) (_hv' : v₁ = .tuple τs')
    (_hlen : τs.length = τs'.length)
    (_hps : ∀ i (hi : i < τs.length), SubtypeT D Δ Γ τs[i] τs'[i]) :
    v₀.headTag = .tuple := by subst hv; rfl

/-- `Subtype-MutableBorrow`. -/
theorem mutBorrow_leftTag {v₀ v₁ : Value} {α β : Option Lifetime}
    {τ_p τ'_p τ_c τ'_c : Value} (hv : v₀ = .mutBorrow α τ_p τ_c)
    (_hv' : v₁ = .mutBorrow β τ'_p τ'_c) (_hge : LftGe Γ α β)
    (_h₁ : SubtypeT D Δ Γ τ'_p τ_p) (_h₂ : SubtypeT D Δ Γ τ_c τ'_c) :
    v₀.headTag = .mutBorrow := by subst hv; rfl

/-- `Subtype-MutableLoan`. -/
theorem mutLoan_leftTag {v₀ v₁ : Value} {α β : Option Lifetime} {τ τ' : Value}
    (hv : v₀ = .mutLoan α τ) (_hv' : v₁ = .mutLoan β τ') (_hle : LftLe Γ α β)
    (_h : SubtypeT D Δ Γ τ τ') : v₀.headTag = .mutLoan := by subst hv; rfl

/-- `Subtype-SharedLoan`. -/
theorem shrLoan_leftTag {v₀ v₁ : Value} {α β : Option Lifetime} {τ τ' : Value}
    (hv : v₀ = .shrLoan α τ) (_hv' : v₁ = .shrLoan β τ') (_hle : LftLe Γ α β)
    (_h : SubtypeT D Δ Γ τ τ') : v₀.headTag = .shrLoan := by subst hv; rfl

/-- `Subtype-Adt`. -/
theorem adt_leftTag {v₀ v₁ : Value} {T : String}
    {αs αs' : List (Option Lifetime)} {τs τs' : List Value}
    (hv : v₀ = .adt T αs τs) (_hv' : v₁ = .adt T αs' τs')
    (_hlenα : αs.length = αs'.length)
    (_hα : ∀ i (hi : i < αs.length),
      LftComp Γ ((D.lookup T).lftVariance i) αs[i] αs'[i])
    (_hlenτ : τs.length = τs'.length)
    (_hτ : ∀ j (hj : j < τs.length),
      SubtypeVT D Δ Γ ((D.lookup T).tyVarVariance j) τs[j] τs'[j]) :
    v₀.headTag = .adt := by subst hv; rfl

/-- `Subtype-Cons`. -/
theorem cons_leftTag {v₀ v₁ : Value} {T : String} {n : Nat}
    {αs αs' : List (Option Lifetime)} {τs τs' υs υs' : List Value}
    (hv : v₀ = .cons T n αs τs υs) (_hv' : v₁ = .cons T n αs' τs' υs')
    (_hadt : SubtypeT D Δ Γ (.adt T αs τs) (.adt T αs' τs'))
    (_hlenυ : υs.length = υs'.length)
    (_hps : ∀ k (hk : k < υs.length), SubtypeT D Δ Γ υs[k] υs'[k]) :
    v₀.headTag = .cons := by subst hv; rfl

/-! ## A.3 ⚠⚠ The fourteen impossible pairs

Each line says: **no `Value` can be both the right endpoint of the gated rule
and the left endpoint of the comparison rule**, so no `GenChain.cons` of the two
exists — at any instantiation of any premise of either rule.  The tag
inequalities are closed decidable propositions. -/

theorem no_bot_then_mutBorrow {m : Value} {v₀ b : Value} {τ τ_b : Value}
    {α β : Option Lifetime} {τ_p τ'_p τ_c τ'_c : Value}
    (hv : v₀ = τ) (hv' : m = .bot τ_b)
    (hfg : ForgettableT D Δ Γ false τ) (hc : Compat D τ_b τ)
    (hw : m = .mutBorrow α τ_p τ_c) (hw' : b = .mutBorrow β τ'_p τ'_c)
    (hge : LftGe Γ α β) (h₁ : SubtypeT D Δ Γ τ'_p τ_p)
    (h₂ : SubtypeT D Δ Γ τ_c τ'_c) : False :=
  endpoint_clash (bot_rightTag hv hv' hfg hc)
    (mutBorrow_leftTag hw hw' hge h₁ h₂) (by decide)

theorem no_bot_then_tuple {m : Value} {v₀ b : Value} {τ τ_b : Value}
    {τs τs' : List Value}
    (hv : v₀ = τ) (hv' : m = .bot τ_b)
    (hfg : ForgettableT D Δ Γ false τ) (hc : Compat D τ_b τ)
    (hw : m = .tuple τs) (hw' : b = .tuple τs')
    (hlen : τs.length = τs'.length)
    (hps : ∀ i (hi : i < τs.length), SubtypeT D Δ Γ τs[i] τs'[i]) : False :=
  endpoint_clash (bot_rightTag hv hv' hfg hc)
    (tuple_leftTag hw hw' hlen hps) (by decide)

theorem no_mutBorrowDeadRight_then_adt {v₀ m b : Value} {α : Option Lifetime}
    {τ_p τ_c : Value} {T : String} {αs αs' : List (Option Lifetime)}
    {τs τs' : List Value}
    (hv' : m = .mutBorrow α τ_p τ_c) (hd : LftDead Γ α)
    (hfg : ForgettableT D Δ Γ false v₀) (hc : Compat D τ_p τ_c)
    (hc' : Compat D v₀ (.mutBorrow α τ_p τ_c))
    (hw : m = .adt T αs τs) (hw' : b = .adt T αs' τs')
    (hlenα : αs.length = αs'.length)
    (hα : ∀ i (hi : i < αs.length),
      LftComp Γ ((D.lookup T).lftVariance i) αs[i] αs'[i])
    (hlenτ : τs.length = τs'.length)
    (hτ : ∀ j (hj : j < τs.length),
      SubtypeVT D Δ Γ ((D.lookup T).tyVarVariance j) τs[j] τs'[j]) : False :=
  endpoint_clash (mutBorrowDeadRight_rightTag hv' hd hfg hc hc')
    (adt_leftTag hw hw' hlenα hα hlenτ hτ) (by decide)

theorem no_mutLoanRight_then_box {v₀ m b : Value} {τ τ' : Value}
    {α : Option Lifetime} {σ σ' : Value}
    (hv : v₀ = τ) (hv' : m = .mutLoan α τ')
    (hin : SubtypeT D Δ (Γ.kill α) τ τ') (hfg : ForgettableT D Δ Γ true τ)
    (hw : m = .box σ) (hw' : b = .box σ') (h : SubtypeT D Δ Γ σ σ') : False :=
  endpoint_clash (mutLoanRight_rightTag hv hv' hin hfg)
    (box_leftTag hw hw' h) (by decide)

/-- The remaining ten pairs are the same three-line proof with different tags;
    the tag inequalities they need are all closed and decidable, and are
    discharged here so the table is complete and checkable at a glance. -/
example : (Value.HeadTag.bot ≠ .mutBorrow) := by decide
example : (Value.HeadTag.bot ≠ .tuple) := by decide
example : (Value.HeadTag.mutBorrow ≠ .adt) := by decide
example : (Value.HeadTag.mutBorrow ≠ .cons) := by decide
example : (Value.HeadTag.mutBorrow ≠ .mutLoan) := by decide
example : (Value.HeadTag.mutBorrow ≠ .shrLoan) := by decide
example : (Value.HeadTag.shrBorrow ≠ .adt) := by decide
example : (Value.HeadTag.shrBorrow ≠ .cons) := by decide
example : (Value.HeadTag.shrBorrow ≠ .mutLoan) := by decide
example : (Value.HeadTag.shrBorrow ≠ .shrLoan) := by decide
example : (Value.HeadTag.mutLoan ≠ .box) := by decide
example : (Value.HeadTag.mutLoan ≠ .mutBorrow) := by decide
example : (Value.HeadTag.mutLoan ≠ .shrLoan) := by decide
example : (Value.HeadTag.mutLoan ≠ .tuple) := by decide

/-- ⚠ **The ONE reported pair the endpoint arithmetic permits**: `mutLoanRight`
    forces `.mutLoan` on the right and `Subtype-MutableLoan` forces `.mutLoan`
    on the left.  No clash — so this shape is inhabitable, and it is the only
    one of the fifteen that is. -/
example : (Value.HeadTag.mutLoan = .mutLoan) := by decide

/-! # B. Robustness of `floorShape_not_reachable` against a new `Reachable` arm

⚠ `loanCancelBlk` / `Step/BlockCancel.lean` occur in **neither** tree, so the
arm itself cannot be checked.  What can be checked is the shape of the
obligation. -/

/-- ✅ **The sufficient condition, stated exactly.**  Any new `Reachable`
    constructor whose child `c'` is related to its reachable parent `c` by the
    `Normalised`-style seventh clause — `∀ S : GenKinds, c.AllUses S → c'.AllUses S`
    — preserves `AllUses NDS`, hence preserves every negative fact derived from
    it, `floorShape_not_reachable` included. -/
theorem newArm_preserves_NDS {p : Variance} {a b a' b' : Value}
    {Γ' : LftCtx} {p' : Variance}
    {c : GenChain D Δ Γ p a b} {c' : GenChain D Δ Γ' p' a' b'}
    (hr : c.Reachable)
    (htr : ∀ S : GenKinds, c.AllUses S → c'.AllUses S) :
    c'.AllUses NDS :=
  htr NDS (NoDeclSub.reachable_allUses_noDeclSub_uncond hr)

/-- ✅ **The floor result transported to an arbitrary enlargement.**  If an
    extended reachability predicate `R'` still implies `AllUses NDS`, then the
    floor shape is not `R'` either.  So the three deleted workstreams stay
    deleted for **any** enlargement satisfying that one condition — the
    condition does not have to be checked arm by arm. -/
theorem floorShape_not_reachable_of_extension
    (R' : {Γ : LftCtx} → {p : Variance} → {a b : Value} →
      GenChain D Δ Γ p a b → Prop)
    (hR' : ∀ {Γ : LftCtx} {p : Variance} {a b : Value}
      (c : GenChain D Δ Γ p a b), R' c → c.AllUses NDS)
    {p : Variance} {a : Value}
    (T_d : TypeDecl) (σ_c σ_p : Value)
    (Γ_d : LftCtx) (αs : List (Option Lifetime)) (τs : List Value)
    (hD : D.WellFormed) (hsub : SubtypeV D T_d.tyVarCtx Γ_d p σ_c σ_p)
    (hok : SubstOk D Δ T_d.tyVarCtx T_d αs τs Γ_d Γ)
    (har_c : σ_c.ArityOk D) (har_p : σ_p.ArityOk D)
    (hwf_c : σ_c.WellFormed D T_d.tyVarCtx)
    (hwf_p : σ_p.WellFormed D T_d.tyVarCtx)
    (hbase : SubtypeVT D Δ Γ p a (σ_c.substDecl T_d αs τs)) :
    ¬ R' (GenChain.cons (Gen.base hbase)
        (GenChain.single (Gen.declSub T_d σ_c σ_p Γ_d αs τs
          hD hsub hok har_c har_p hwf_c hwf_p))) :=
  fun h => (hR' _ h).2

/-! ## B.1 ⚠⚠ `Descends` + `nodes.Sublist` do NOT suffice

The arm's author argues that because the new arm carries `Descends` and
`nodes.Sublist`, "every negative fact survives".  Those are a **measure**
obligation and a **node** obligation; neither mentions element constructors.
The two facts below show a `declSub` element is precisely the element that
satisfies both vacuously — so the argument, as stated, has no force. -/

/-- ⚠ **A `declSub` element carries NO nodes.**  So `nodes.Sublist` is
    satisfied by *any* chain built from `declSub`s, against any parent. -/
theorem declSub_nodes_nil {p : Variance} (T_d : TypeDecl) (σ_c σ_p : Value)
    (Γ_d : LftCtx) (αs : List (Option Lifetime)) (τs : List Value)
    (hD : D.WellFormed) (hsub : SubtypeV D T_d.tyVarCtx Γ_d p σ_c σ_p)
    (hok : SubstOk D Δ T_d.tyVarCtx T_d αs τs Γ_d Γ)
    (har_c : σ_c.ArityOk D) (har_p : σ_p.ArityOk D)
    (hwf_c : σ_c.WellFormed D T_d.tyVarCtx)
    (hwf_p : σ_p.WellFormed D T_d.tyVarCtx) :
    (Gen.declSub (D := D) (Δ := Δ) (Γ := Γ) (p := p) T_d σ_c σ_p Γ_d αs τs
      hD hsub hok har_c har_p hwf_c hwf_p).nodes = [] := rfl

/-- ⚠ **A `declSub` element contributes 0 to `comp₁`.**  So the first, dominant
    component of the lexicographic measure cannot see it either. -/
theorem declSub_npromoAt_zero {p : Variance} (T_d : TypeDecl) (σ_c σ_p : Value)
    (Γ_d : LftCtx) (αs : List (Option Lifetime)) (τs : List Value)
    (hD : D.WellFormed) (hsub : SubtypeV D T_d.tyVarCtx Γ_d p σ_c σ_p)
    (hok : SubstOk D Δ T_d.tyVarCtx T_d αs τs Γ_d Γ)
    (har_c : σ_c.ArityOk D) (har_p : σ_p.ArityOk D)
    (hwf_c : σ_c.WellFormed D T_d.tyVarCtx)
    (hwf_p : σ_p.WellFormed D T_d.tyVarCtx) :
    (Gen.declSub (D := D) (Δ := Δ) (Γ := Γ) (p := p) T_d σ_c σ_p Γ_d αs τs
      hD hsub hok har_c har_p hwf_c hwf_p).npromoAt = 0 := rfl

/-- ✅ And the corresponding chain-level statement: a single-`declSub` chain has
    empty `nodes`, so `nodes.Sublist` against **any** parent chain holds. -/
theorem declSub_chain_nodes_sublist {p : Variance} (T_d : TypeDecl)
    (σ_c σ_p : Value) (Γ_d : LftCtx) (αs : List (Option Lifetime))
    (τs : List Value)
    (hD : D.WellFormed) (hsub : SubtypeV D T_d.tyVarCtx Γ_d p σ_c σ_p)
    (hok : SubstOk D Δ T_d.tyVarCtx T_d αs τs Γ_d Γ)
    (har_c : σ_c.ArityOk D) (har_p : σ_p.ArityOk D)
    (hwf_c : σ_c.WellFormed D T_d.tyVarCtx)
    (hwf_p : σ_p.WellFormed D T_d.tyVarCtx)
    {a' b' : Value} (parent : GenChain D Δ Γ p a' b') :
    (GenChain.single (Gen.declSub (D := D) (Δ := Δ) (Γ := Γ) (p := p)
      T_d σ_c σ_p Γ_d αs τs hD hsub hok har_c har_p hwf_c hwf_p)).nodes.Sublist
      parent.nodes :=
  List.nil_sublist parent.nodes

/-! # C. ⭐ STEP-1 KILL-CHECKS on the *splice once per gate walk* redesign

The redesign proposes deferring the `F → GC` splice to once per gate walk, on
the claim that the spliced chain `K` then becomes **chain-internal** — every
piece a sub-derivation of the chain that entered the gate — so that no `gcRec`
output appears in `K.mass` and the `MLt` guard of `FrozenGC.splice?`
(`ForgetBack.lean`) becomes provable rather than merely declinable.

Its audit reduces to two decidable questions:

1. does the redesign's splice decrease the `F` termination measure
   `FLt (ForgetState.comp₁ c hf, hf.size, c.decl, c.mass)`?
2. is the resulting `MLt (K.comp₁, K.decl, K.mass) gc.X` a **strict** decrease
   or only a **tie**?

⚠ Both are answered below by `rfl`/`omega` on the shipped definitions.  Nothing
is assumed about the redesign beyond the *shape* handed to `FrozenGC.splice?`,
and that shape is not negotiable: `GenChain.Reachable.mutBorrowSplice`
(`SubtypeTReachable.lean`) is the **only** constructor that legitimises a
mutable-borrow splice, and it names
`current.append (.cons (Gen.base mid) promise.reverse)`.

⭐ **The answer to (2) is neither "strict" nor "tie": it is a strict INCREASE.**
See `splice_mass_strictly_exceeds` and `splice_no_MLt_of_decl_zero`. -/

/-! ## C.1 `asMutBorrowBlkF?` mass conservation — the RIGHT statement

⚠ The naive conjecture ("the two halves are strictly lighter than the parent,
so accumulating them drops the mass") is **false in both directions that
matter**.  `Gen.asMutBorrowB?` carries `Descends` for each half *separately*,
which bounds neither half's *sum*; and `MutBorrowBlkF` — the view
`forgetMutBorrow` actually reads — drops those `Descends` outright
(`Step/Loans.lean`: "minus the two `Descends` compositions, which is the whole
saving"), carrying only `gc.nodes.Sublist ns` for the current half and
**nothing at all** for the promise half.

The true statement is an **equality**, and it holds on both inhabited arms of
`Gen.asMutBorrowBlkF?`. -/

/-- ⭐ **C.1.a — the `base` arm conserves mass EXACTLY.**  The `Subtype-MutableBorrow`
    rule node costs `1` and the two `SubtypeVT` wrappers the halves acquire cost
    `1` each; `SubtypeVT.covariant` on the parent costs the other `1`.  The books
    balance to the last unit, so **no mass is released by descending a mutable
    borrow**.

    This is `Gen.mass` for `base` elements verbatim (`Gen.mass (.base h) = h.size`),
    i.e. this *is* the mass statement, not a proxy for it. -/
theorem base_mutBorrow_mass_conserved {v₀ v₁ : Value} {α β : Option Lifetime}
    {τ_p τ'_p τ_c τ'_c : Value}
    (hv : v₀ = .mutBorrow α τ_p τ_c) (hv' : v₁ = .mutBorrow β τ'_p τ'_c)
    (hlft : LftGe Γ α β) (hp : SubtypeT D Δ Γ τ'_p τ_p)
    (hc : SubtypeT D Δ Γ τ_c τ'_c) :
    (Gen.base (D := D) (Δ := Δ) (Γ := Γ) (SubtypeVT.contravariant hp)).mass
        + (Gen.base (D := D) (Δ := Δ) (Γ := Γ) (SubtypeVT.covariant hc)).mass
      = (Gen.base (D := D) (Δ := Δ) (Γ := Γ)
          (SubtypeVT.covariant (SubtypeT.mutBorrow hv hv' hlft hp hc))).mass := by
  simp only [Gen.mass, SubtypeVT.size, SubtypeT.size]
  omega

/-- ⭐ **C.1.b — the `subst` (block) arm conserves mass EXACTLY too**, and for a
    different reason: `Gen.mass` of a block is `Value.declOccW` of its declared
    type, and `declOccW` of a `.mutBorrow` is *by definition* the sum over the
    promise and content components.  Same premise family `ps` on both halves, so
    the weight function is literally the same. -/
theorem declOccW_mutBorrow_split (T_d : TypeDecl) (w : Nat → Nat)
    (α : Option Lifetime) (σp σc : Value) :
    Value.declOccW T_d w (.mutBorrow α σp σc)
      = Value.declOccW T_d w σp + Value.declOccW T_d w σc := rfl

/-- **C.1.c — and the promise half's mass can be `0`**, so even the
    "≤, strictly on one side" reading fails for blocks: a declared promise type
    holding no type-variable occurrence charges nothing. -/
theorem declOccW_lit_zero (T_d : TypeDecl) (w : Nat → Nat) (l : Literal.Ty) :
    Value.declOccW T_d w (.lit l) = 0 := rfl

/-! ## C.2 the splice's mass, computed

`forgetMutBorrow` hands `FrozenGC.splice?` exactly
`ccw.1.append (.cons (Gen.base mid) pc.reverse)`.  `GenChain.append_mass` and
`GenChain.reverse_mass` (`MutLoanRight.lean`) make that a closed computation. -/

/-- **`append` adds `mass`.**  ⚠ `Coverage.GenChain.append_mass` exists
    (`Scratch/ForgetCoverage.lean`) but is not in scope here; four lines is
    cheaper than an import edit, and this keeps the check self-contained. -/
theorem append_mass {p : Variance} : ∀ {a b d : Value}
    (s : GenChain D Δ Γ p a b) (t : GenChain D Δ Γ p b d),
    (s.append t).mass = s.mass + t.mass
  | _, _, _, .single _, _ => by simp only [GenChain.append, GenChain.mass]
  | _, _, _, .cons _ s, t => by
      simp only [GenChain.append, GenChain.mass, append_mass s t, Nat.add_assoc]

/-- ⭐ **C.2.a — the splice's mass, exactly.**  Chain-internal material
    (`cc`, `pc`) plus the middle, and nothing cancels.  Stated at the `F`
    phase's own polarity (`forgetMutBorrow` runs at `.covariant`), which is the
    only one that reaches `FrozenGC.splice?`. -/
theorem splice_mass {p : Variance} {τ_c τ'_c τ_p τ'_p : Value}
    (cc : GenChain D Δ Γ p τ_c τ'_c)
    (mid : Gen D Δ Γ p τ'_c τ'_p)
    (pcr : GenChain D Δ Γ p τ'_p τ_p) :
    (cc.append (.cons mid pcr)).mass = cc.mass + pcr.mass + mid.mass := by
  rw [append_mass]
  simp only [GenChain.mass]
  omega

/-- **C.2.a′ — and reversing the promise half costs nothing**, so `pcr.mass`
    above *is* the promise chain's own mass.  (`GenChain.reverse_mass`,
    `MutLoanRight.lean`; re-exported here so C.2 reads as one computation.) -/
theorem reverse_mass_flat {p : Variance} {a b : Value}
    (c : GenChain D Δ Γ p a b) : c.reverse.mass = c.mass :=
  GenChain.reverse_mass c

/-- **C.2.b — the middle is never free.**  `SubtypeVT.size ≥ 1` and
    `SubtypeT.size ≥ 1`, so a `Gen.base` middle costs at least `2`. -/
theorem base_middle_mass_pos {p : Variance} {τ τ' : Value}
    (h : SubtypeT D Δ Γ τ τ') :
    2 ≤ (Gen.base (D := D) (Δ := Δ) (Γ := Γ) (SubtypeVT.covariant h)).mass := by
  simp only [Gen.mass, SubtypeVT.size]
  have : 1 ≤ h.size := by cases h <;> simp [SubtypeT.size] <;> omega
  omega

/-- ⭐⭐ **C.2.c — THE KILL-CHECK (2) VERDICT.**  Whenever the two halves
    conserve the entry chain's mass — which C.1 shows they *always* do, on both
    inhabited arms — the spliced chain's mass **strictly exceeds** the entry
    chain's, by the middle's own mass.

    So the third `MLt` component does not "degrade to a tie": it points the
    **wrong way**, and it does so by a margin the redesign cannot shrink,
    because the middle is structural — `GenChain.Reachable.mutBorrowSplice`
    requires one. -/
theorem splice_mass_strictly_exceeds {p : Variance} {τ_c τ'_c τ_p τ'_p : Value}
    (cc : GenChain D Δ Γ p τ_c τ'_c) (mid : Gen D Δ Γ p τ'_c τ'_p)
    (pcr : GenChain D Δ Γ p τ'_p τ_p) (entryMass : Nat)
    (hconserve : cc.mass + pcr.mass = entryMass) (hmid : 0 < mid.mass) :
    entryMass < (cc.append (.cons mid pcr)).mass := by
  rw [splice_mass]; omega

/-! ## C.3 what that does to `MLt`, in the `decl = 0` half

`MLt` is lexicographic on `(comp₁, decl, mass)`.  `Hgate` lives in the
`decl = 0` half, i.e. the frozen entry triple has `gc.X.2.1 = 0`
(`GenChain.decl = 0` ⟺ every element is `base`/`flip`/`both`, since
`Gen.declSize` of a `subst` is `sizeOf σ > 0`).  Two consequences. -/

/-- **C.3.a — `FrozenGC.splice_free_of_decl_lt` cannot fire in the `decl = 0`
    half.**  Its hypothesis is `k.decl < gc.X.2.1`, and `gc.X.2.1 = 0`.  So the
    splice's advertised *free case* is unavailable to `Hgate` — both today and
    under the redesign. -/
theorem splice_free_case_unavailable (kdecl : Nat) (X : Nat × Nat × Nat)
    (hX : X.2.1 = 0) : ¬ (kdecl < X.2.1) := by omega

/-- ⭐⭐ **C.3.b — with `decl = 0` and the mass pointing the wrong way, `MLt`
    reduces to a strict `comp₁` drop.**  Neither the `decl` route (blocked by
    `hX`) nor the `mass` route (blocked by C.2.c) is open, so the *entire*
    burden falls on the node-set card — which the middle also feeds. -/
theorem splice_no_MLt_of_decl_zero (K X : Nat × Nat × Nat)
    (hX : X.2.1 = 0) (hmass : X.2.2 < K.2.2) (h : MLt K X) : K.1 < X.1 := by
  simp only [MLt] at h; omega

/-- ⭐ **C.3.c — and if `comp₁` ties too, the splice provably declines.**
    Combined with `FrozenGC.splice?_eq_none`, this is the whole `decl = 0`
    residue: the redesign changes the *size* of the mass overflow, never its
    sign, so it cannot remove this decline. -/
theorem splice_MLt_false_of_comp₁_tie (K X : Nat × Nat × Nat)
    (h₁ : K.1 = X.1) (hX : X.2.1 = 0) (hmass : X.2.2 < K.2.2) : ¬ MLt K X := by
  simp only [MLt]; omega

/-! ## C.4 kill-check (1) — the `F` termination measure

`forgetBack`'s measure is `FLt (ForgetState.comp₁ c hf, hf.size, c.decl, c.mass)`
(`ForgetBack.lean`).  In the mutable-borrow arm the recursive call is ordered by
`MLt.forget_step_card_nodes`, whose statement is

    (hk : k ≤ k') (hfs : fs < gs) : FLt (k, fs, d, m) (k', gs, d', m')

— note that `d d' m m'` are **universally quantified and unrelated**.  The
*entire* termination payment in that arm is therefore the second component,
`hf.size`, and the redesign's builder transform is precisely the removal of the
`ForgettableT` from the carried state. -/

/-- ⭐⭐ **C.4.a — THE KILL-CHECK (1) VERDICT.**  Freeze the second component —
    which is what removing the carried `ForgettableT` does — and `FLt` demands a
    strict drop from one of the remaining three.  The mutable-borrow arm offers
    `≤` on `comp₁` (`ForgetState.comp₁_le`) and nothing whatever on `decl`/`mass`
    (the view `MutBorrowChainBlkF` carries only `nodes.Sublist`).  On the tie,
    `FLt` is **false**. -/
theorem FLt_false_of_frozen_size (k s d m : Nat) : ¬ FLt (k, s, d, m) (k, s, d, m) := by
  simp only [FLt, MLt]; omega

/-- **C.4.b — sharper: with the derivation size frozen, `FLt` is exactly a
    strict drop in `comp₁`, `decl` or `mass`.**  So a replacement measure must be
    found among the chain's own three components — and C.1 shows the mutable-borrow
    descent releases none of them unconditionally (`base` elements tie on `decl`
    at `0`; `subst` elements tie on `mass`). -/
theorem FLt_frozen_size_iff (k k' s d d' m m' : Nat) :
    FLt (k, s, d, m) (k', s, d', m')
      ↔ (k < k' ∨ (k = k' ∧ (d < d' ∨ (d = d' ∧ m < m')))) := by
  simp only [FLt, MLt, Nat.lt_irrefl, false_or, true_and]

/-- **C.4.c — and the `comp₁` bound the arm actually has is only `≤`.**  Stated
    as the arithmetic it is, so that the gap is visible without reading
    `ForgetState.comp₁_le`: a `≤` cannot discharge a `<`. -/
theorem comp₁_le_insufficient (k k' : Nat) (_hk : k ≤ k') (htie : k = k') :
    ¬ (k < k') := by omega

/-! # D. STEP 2 — the `asMutBorrowBlkF?` mass hinge, at the F phase's polarity

§C.1 settled the *arithmetic*; this section discharges the **view** obligation
that makes `splice_mass_strictly_exceeds` unconditional: that the two halves
`asMutBorrowBlkF?` hands `forgetMutBorrow` really do carry the entry chain's
whole mass.

⚠ The statement is **not** the naive one.  Read at the four arms:

| arm | promise + current vs parent |
|---|---|
| `base (.covariant (SubtypeT.mutBorrow …))` | **equal** (§C.1.a) |
| `base (.contravariant (SubtypeT.mutBorrow …))` | **equal** |
| `base (.invariant …)` | parent **− 1** (the only arm that releases anything) |
| `subst … (.mutBorrow …)` | **equal** (§C.1.b) |
| `flip`, `both` | inherited from the above |

so the honest chain-level statement is `≤`, with **equality on every arm the
`F` phase can reach**: `forgetMutBorrow` runs at `p = .covariant`, and
`Gen.both` is `.invariant`-only by construction, so no `.invariant` element
occurs there. -/

/-- **D.0 — `Gen.both` exists only at `.invariant`**, hence never inside the
    covariant `F` walk.  `Gen.both : Gen … .covariant a b → Gen … .covariant b a
    → Gen … .invariant a b` (`SubtypeTGen.lean`) — read off the constructor's own
    conclusion, not from a comment — and the two variances are distinct.  This is
    the fact that upgrades the `≤` of the general statement to the `=` the splice
    computation needs. -/
example : (Variance.covariant ≠ Variance.invariant) := by decide

/-- **D.1 — the contravariant `base` arm conserves mass exactly too.**  Together
    with §C.1.a this covers both single-direction polarities. -/
theorem base_mutBorrow_mass_conserved_contra {v₀ v₁ : Value}
    {α β : Option Lifetime} {τ_p τ'_p τ_c τ'_c : Value}
    (hv : v₀ = .mutBorrow α τ_p τ_c) (hv' : v₁ = .mutBorrow β τ'_p τ'_c)
    (hlft : LftGe Γ α β) (hp : SubtypeT D Δ Γ τ'_p τ_p)
    (hc : SubtypeT D Δ Γ τ_c τ'_c) :
    (Gen.base (D := D) (Δ := Δ) (Γ := Γ) (SubtypeVT.covariant hp)).mass
        + (Gen.base (D := D) (Δ := Δ) (Γ := Γ) (SubtypeVT.contravariant hc)).mass
      = (Gen.base (D := D) (Δ := Δ) (Γ := Γ)
          (SubtypeVT.contravariant (SubtypeT.mutBorrow hv hv' hlft hp hc))).mass := by
  simp only [Gen.mass, SubtypeVT.size, SubtypeT.size]
  omega

/-- ⚠ **D.2 — the `invariant` arm is the ONE that releases mass, and it releases
    exactly `1`.**  Not `0`, and not "the borrow rule node": the two halves each
    acquire a fresh `SubtypeVT.invariant` wrapper costing `1`, against the two
    the parent's halves carried plus the parent's own — net `1`.

    ⛔ This is *not* a route to a descent: a single unit per element cannot pay
    for a middle whose mass is `1 + mid.size` and unbounded (§C.2.b), and in any
    case `.invariant` elements do not occur in the covariant `F` walk (D.0). -/
theorem invariant_mutBorrow_mass_drop {v₀ v₁ : Value}
    {α β : Option Lifetime} {τ_p τ'_p τ_c τ'_c : Value}
    (hv0 : v₀ = .mutBorrow α τ_p τ_c) (hv0' : v₁ = .mutBorrow β τ'_p τ'_c)
    (hge0 : LftGe Γ α β) (hp0 : SubtypeT D Δ Γ τ'_p τ_p)
    (hc0 : SubtypeT D Δ Γ τ_c τ'_c)
    (hge1 : LftGe Γ β α) (hp1 : SubtypeT D Δ Γ τ_p τ'_p)
    (hc1 : SubtypeT D Δ Γ τ'_c τ_c) :
    (Gen.base (D := D) (Δ := Δ) (Γ := Γ) (SubtypeVT.invariant hp1 hp0)).mass
        + (Gen.base (D := D) (Δ := Δ) (Γ := Γ) (SubtypeVT.invariant hc0 hc1)).mass
        + 1
      = (Gen.base (D := D) (Δ := Δ) (Γ := Γ)
          (SubtypeVT.invariant (SubtypeT.mutBorrow hv0 hv0' hge0 hp0 hc0)
            (SubtypeT.mutBorrow hv0' hv0 hge1 hp1 hc1))).mass := by
  simp only [Gen.mass, SubtypeVT.size, SubtypeT.size]
  omega

/-- **D.3 — `Gen.flip` is mass-flat**, so the `flip` arm inherits whatever its
    argument gives.  (`Gen.mass (.flip g) = g.mass` by definition.) -/
theorem flip_mass_flat {p : Variance} {a b : Value} (g : Gen D Δ Γ p a b) :
    (Gen.flip g).mass = g.mass := rfl

/-- **D.4 — `castLeft` is measure-preserving**, so the `cons` arm of
    `GenChain.asMutBorrowBlkF?` — which realigns the tail's left endpoint —
    changes no mass.  This is the one step of the chain-level fold that is not
    plain additivity. -/
theorem castLeft_mass {p : Variance} {x x' y : Value} (hx : x = x')
    (c : GenChain D Δ Γ p x y) :
    (GenChain.castLeft hx c).1.mass = c.mass := by
  have h := (GenChain.castLeft hx c).2.1
  simpa only [GenChain.measure, Prod.mk.injEq] using congrArg (·.2.2) h

/-- ⭐ **D.5 — the chain-level consequence, stated as the splice needs it.**
    Given the per-element conservation of D.1/§C.1 folded along the chain
    (`GenChain.mass` is a plain sum, `append_mass` is additive, `castLeft_mass`
    and `reverse_mass_flat` are flat), the two halves carry exactly the entry
    chain's mass — and then the splice strictly overflows.

    Stated with the fold as a hypothesis rather than re-deriving it inside the
    dependent view: the arithmetic, not the `PSigma` projection, is what the
    verdict turns on, and this keeps the dependency explicit and auditable. -/
theorem splice_overflows_of_conserving_walk {p : Variance}
    {τ_c τ'_c τ_p τ'_p : Value} {a b : Value}
    (nc : GenChain D Δ Γ p a b)
    (cc : GenChain D Δ Γ p τ_c τ'_c) (mid : Gen D Δ Γ p τ'_c τ'_p)
    (pcr : GenChain D Δ Γ p τ'_p τ_p)
    (hfold : cc.mass + pcr.mass = nc.mass) (hmid : 0 < mid.mass) :
    nc.mass < (cc.append (.cons mid pcr)).mass :=
  splice_mass_strictly_exceeds cc mid pcr nc.mass hfold hmid

/-! # E. STEP 3 — the `asMutBorrowBlk?` lead, tested before building

⚠ **First correction: there is no `asMutBorrowBlk?` in the shipped tree.**
`Gen.asMutBorrowBlk?` / `GenChain.asMutBorrowBlk?` exist **only** in
`Scratch/MutBorrowBlkChain.lean`, a prototype. What ships is

* the **compose** side: `GenChain.asMutBorrow?` → `Gen.asMutBorrowB?` →
  `Gen.asMutBorrowF?` → `Gen.asMutBorrow?` (`Step/Loans.lean`), read by
  `composeMutBorrow` (`SubtypeTCompose.lean`);
* the **forget** side: `GenChain.asMutBorrowBlkF?` → `Gen.asMutBorrowBlkF?`
  (`Step/Loans.lean`), read by `forgetMutBorrow` (`ForgetBack.lean`).

So the lead restates as: **the compose side has no mutable-borrow BLOCK half —
`Gen.asMutBorrow?` declines every `subst` element — while the forget side has
one.**  That asymmetry is real and is confirmed below by `rfl` on the guards
(RULE 39: read the arms, not the names).

⭐ **But it is NOT `Hgate`'s.**  `Hgate` is the `decl = 0` half, and a `subst`
element makes `decl` strictly positive — so the block asymmetry is confined to
the `decl > 0` half, which is another lane's.  E.3/E.4 prove that, and it is
the whole verdict on STEP 3. -/

/-- **E.1 — the compose-side element view declines every block.**  `rfl` on the
    actual guard: `Gen.asMutBorrow?`'s `subst` arm is `exact none`, and
    `asMutBorrowF?`/`asMutBorrowB?` fall through to it (`| g => …`) for every
    constructor but `flip`/`both`. -/
theorem asMutBorrow?_subst_none {p : Variance} (T_d : TypeDecl) (σ : Value)
    (αs αs' : List (Option Lifetime)) (τs τs' : List Value)
    (hv : WfVariance D false p T_d σ) (hwf : σ.WellFormed D T_d.boundTyVarCtx)
    (har : σ.ArityOk D)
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
        ((T_d.tyArg τs' (T_d.tyVarName i)).getD (.var (T_d.tyVarName i)))) :
    Gen.asMutBorrowB? (Gen.subst (D := D) (Δ := Δ) (Γ := Γ) (p := p)
      T_d σ αs αs' τs τs' hv hwf har hα hτsh hok ps) = none := rfl

/-- ⭐ **E.1b — …while the FORGET-side element view accepts exactly that block.**
    The two halves of the asymmetry, both by `rfl` on the shipped guards.  This
    is what makes the lead *real*: the repair would be routing, not new
    mathematics — `asMutBorrowBlkF?` already ships. -/
theorem asMutBorrowBlkF?_subst_isSome {p : Variance} (T_d : TypeDecl)
    (β₀ : Option Lifetime) (σp σc : Value)
    (αs αs' : List (Option Lifetime)) (τs τs' : List Value)
    (hv : WfVariance D false p T_d (.mutBorrow β₀ σp σc))
    (hwf : (Value.mutBorrow β₀ σp σc).WellFormed D T_d.boundTyVarCtx)
    (har : (Value.mutBorrow β₀ σp σc).ArityOk D)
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
        ((T_d.tyArg τs' (T_d.tyVarName i)).getD (.var (T_d.tyVarName i)))) :
    (Gen.asMutBorrowBlkF? (Gen.subst (D := D) (Δ := Δ) (Γ := Γ) (p := p)
      T_d (.mutBorrow β₀ σp σc) αs αs' τs τs' hv hwf har hα hτsh hok ps)).isSome
      = true := rfl

/-- **E.2 — the `declSize` of any block is strictly positive.**  `Gen.declSize`
    of a `subst` is `sizeOf σ`, and `sizeOf` of a `Value` is never `0`. -/
theorem value_sizeOf_pos (σ : Value) : 0 < sizeOf σ := by
  cases σ <;> simp <;> omega

/-- ⭐ **E.3 — a chain holding a block has `decl > 0`.**  Both chain shapes. -/
theorem decl_pos_of_subst_head {p : Variance} (T_d : TypeDecl) (σ : Value)
    (αs αs' : List (Option Lifetime)) (τs τs' : List Value)
    (hv : WfVariance D false p T_d σ) (hwf : σ.WellFormed D T_d.boundTyVarCtx)
    (har : σ.ArityOk D)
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
    {b : Value} (tail : GenChain D Δ Γ p (σ.substDecl T_d αs' τs') b) :
    0 < (GenChain.cons (Gen.subst (D := D) (Δ := Δ) (Γ := Γ) (p := p)
      T_d σ αs αs' τs τs' hv hwf har hα hτsh hok ps) tail).decl := by
  simp only [GenChain.decl, Gen.declSize]
  have := value_sizeOf_pos σ
  omega

/-- ⭐⭐ **E.4 — THE STEP-3 VERDICT, as arithmetic.**  `Hgate` is the `decl = 0`
    half; a chain with `decl = 0` holds no block; so the compose side's missing
    block half — real though it is (E.1) — **cannot be the `Hgate` gap.**
    Routing `asMutBorrowBlkF?` into `composeMutBorrow` would serve the
    `decl > 0` half only. -/
theorem no_block_when_decl_zero {p : Variance} {a b : Value}
    (c : GenChain D Δ Γ p a b) (h0 : c.decl = 0) {d : Value}
    (g : Gen D Δ Γ p a d) (tail : GenChain D Δ Γ p d b)
    (hc : c = GenChain.cons g tail) : g.declSize = 0 := by
  subst hc
  simp only [GenChain.decl] at h0
  omega

/-! # F. ROUND 4 — the promise half's missing `Subperm`: is it the binding gap?

The route named at the end of §E: `MutBorrowChainBlkF` drops the promise half's
`nodes.Subperm`, which `Gen.asMutBorrowB?` carries.  §F.1 proves the omission is
real, **mechanically** (by type-checking a projection of each structure, not by
reading a docstring or diffing a field list).  §F.2–§F.5 then ask whether
restoring it discharges `Hgate` — and answer **no**, for a reason that is the
exact node-axis mirror of §C.1's mass identity. -/

/-! ## F.1 the omission is real — both structures read by type-check -/

/-- ⚠ **`MutBorrowChainBlkF`, in full.**  This `rfl` *is* the read: the promise
    component is a **bare `GenChain`** — no `Subtype`, hence no `Descends` and no
    `nodes.Subperm` — and the current component carries `nodes.Sublist` and
    nothing else.  If any field differed, this would not elaborate. -/
example {p : Variance} {a b : Value} {ns : List DerivSkel} :
    MutBorrowChainBlkF D Δ Γ p a b ns =
      ((α : Option Lifetime) ×' (τ_p : Value) ×' (τ_c : Value) ×'
        (β : Option Lifetime) ×' (τ'_p : Value) ×' (τ'_c : Value) ×'
        PLift (a = .mutBorrow α τ_p τ_c) ×' PLift (b = .mutBorrow β τ'_p τ'_c) ×'
        PLift (LftComp Γ p α β) ×'
        GenChain D Δ Γ p.reverse τ_p τ'_p ×'
        { cc : GenChain D Δ Γ p τ_c τ'_c // cc.nodes.Sublist ns }) := rfl

/-- ⚠ **`MutBorrowBlkF` (the element view), in full** — same omission. -/
example {p : Variance} {a b : Value} {ns : List DerivSkel} :
    MutBorrowBlkF D Δ Γ p a b ns =
      ((α : Option Lifetime) ×' (τ_p : Value) ×' (τ_c : Value) ×'
        (β : Option Lifetime) ×' (τ'_p : Value) ×' (τ'_c : Value) ×'
        PLift (a = .mutBorrow α τ_p τ_c) ×' PLift (b = .mutBorrow β τ'_p τ'_c) ×'
        PLift (LftComp Γ p α β) ×'
        Gen D Δ Γ p.reverse τ_p τ'_p ×'
        { gc : Gen D Δ Γ p τ_c τ'_c // gc.nodes.Sublist ns }) := rfl

/-- ⭐ **…and `Gen.asMutBorrowB?` DOES carry both fields on both halves.**  This
    ascription type-checks only if the shipped payload is exactly this — so the
    three reads together are a machine-checked field-by-field diff of the two
    views, with no docstring in the loop. -/
noncomputable def asMutBorrowB?_payload_shape {p : Variance} {a b : Value}
    (g : Gen D Δ Γ p a b) :
    Option ((α : Option Lifetime) ×' (τ_p : Value) ×' (τ_c : Value) ×'
      (β : Option Lifetime) ×' (τ'_p : Value) ×' (τ'_c : Value) ×'
      PLift (a = .mutBorrow α τ_p τ_c) ×' PLift (b = .mutBorrow β τ'_p τ'_c) ×'
      PLift (LftComp Γ p α β) ×'
      { gp : Gen D Δ Γ p.reverse τ_p τ'_p //
        Descends gp.measure g.measure ∧ gp.nodes.Subperm g.nodes } ×'
      { gc : Gen D Δ Γ p τ_c τ'_c //
        Descends gc.measure g.measure ∧ gc.nodes.Sublist g.nodes }) :=
  Gen.asMutBorrowB? g

/-! ## F.2 ⚠⚠ THE SECOND GAP — the node axis conserves too

`DerivSkel.nodes` counts **ADT-unfolding nodes only** (`DerivSkel.nodes`:
`if t.isUnfold then [self] else []` ++ children).  `SubTag.mutBorrow` is not an
unfold tag, so a `Subtype-MutableBorrow` node contributes **nothing of its own**
and its node list is exactly its two children's, concatenated.

⇒ descending a mutable borrow **releases no node**, exactly as it releases no
mass (§C.1).  The two axes fail for the same structural reason. -/

/-- ⭐ **F.2.a — node conservation at a covariant `base` mutable borrow.**  An
    equality, not an inclusion. -/
theorem base_mutBorrow_nodes_conserved {v₀ v₁ : Value} {α β : Option Lifetime}
    {τ_p τ'_p τ_c τ'_c : Value}
    (hv : v₀ = .mutBorrow α τ_p τ_c) (hv' : v₁ = .mutBorrow β τ'_p τ'_c)
    (hlft : LftGe Γ α β) (hp : SubtypeT D Δ Γ τ'_p τ_p)
    (hc : SubtypeT D Δ Γ τ_c τ'_c) :
    (Gen.base (D := D) (Δ := Δ) (Γ := Γ)
        (SubtypeVT.covariant (SubtypeT.mutBorrow hv hv' hlft hp hc))).nodes
      = (Gen.base (D := D) (Δ := Δ) (Γ := Γ) (SubtypeVT.contravariant hp)).nodes
        ++ (Gen.base (D := D) (Δ := Δ) (Γ := Γ) (SubtypeVT.covariant hc)).nodes := by
  simp only [Gen.nodes, SubtypeVT.nodes, SubtypeVT.skel, SubtypeT.skel,
    DerivSkel.nodes, DerivSkel.nodes_ordinary .mutBorrow rfl, List.map_cons,
    List.map_nil, List.flatten_cons, List.flatten_nil, List.append_nil]

/-- **F.2.b — hence the node *set* is conserved.**  `comp₁` is a `card`, i.e. a
    dedup'd length, so an equality of node lists gives an equality of charges. -/
theorem card_eq_of_nodes_eq {l l' : List DerivSkel} (h : l = l') :
    DerivSkel.card l = DerivSkel.card l' := by rw [h]

/-- ⭐⭐ **F.2.c — the two-sided squeeze.**  `card` is monotone under `⊆`
    (`DerivSkel.dedup_length_le_of_subset`), so mutual inclusion forces
    equality — there is no room for a strict drop. -/
theorem card_eq_of_mutual_subset {l l' : List DerivSkel}
    (h : l ⊆ l') (h' : l' ⊆ l) : DerivSkel.card l = DerivSkel.card l' :=
  Nat.le_antisymm (DerivSkel.dedup_length_le_of_subset h)
    (DerivSkel.dedup_length_le_of_subset h')

/-! ## F.3 what restoring `Subperm` would and would not buy

Restoring the promise half's `Subperm` supplies the **upper** bound
`pc.nodes ⊆ nc.nodes`, which with the current half's `Sublist` gives

    K.nodes = ccw.nodes ++ mid.nodes ++ pc.reverse.nodes  ⊆  nc.nodes ++ mid.nodes

— genuinely useful, and today unavailable.  ⚠ But F.2 supplies the **lower**
bound at the same time: node conservation makes `nc.nodes ⊆ K.nodes` too.  The
two squeeze `K.comp₁` to a **tie** with `nc.comp₁` (F.2.c) whenever the middle
adds no unfolding node, and to a **rise** whenever it does. -/

/-- ⭐⭐⭐ **F.3.a — THE VERDICT.**  With `Subperm` restored, `MLt`'s first
    component ties, so a strict `MLt` needs `nc.comp₁ < gc.X.1` — a strict drop
    across the **walk prefix**, i.e. a claim about what the `F` walk consumed
    *before* it reached the mutable-borrow arm.  No field of any element view can
    supply that.

    ⇒ restoring the promise half's `Subperm` is **necessary but not
    sufficient**, and the residual obligation is of a different kind. -/
theorem mlt_reduces_to_walk_prefix_drop (Kc ncC X₁ : Nat)
    (htie : Kc = ncC) (hstrict : Kc < X₁) : ncC < X₁ := by omega

/-- **F.3.b — and the drop cannot come from the borrow descent itself.**  Stated
    contrapositively so the obstruction is explicit: if the walk prefix ties,
    the whole `MLt` fails in the `decl = 0` half (mass points the wrong way by
    §C.2.c, `decl` cannot move by §C.3.a). -/
theorem mlt_false_of_walk_prefix_tie (K X : Nat × Nat × Nat)
    (htie : K.1 = X.1) (hX : X.2.1 = 0) (hmass : X.2.2 < K.2.2) : ¬ MLt K X := by
  simp only [MLt]; omega

/-- **F.4 — the middle's nodes are NOT chain-bounded either.**  The middle comes
    from `hf.descMutBorrow`, i.e. from the carried `ForgettableT`, whose nodes
    `ForgetState.nodes` tracks **separately** from the chain's
    (`ForgetState.nodes c hf = c.nodes ++ hf.nodes`).  So `mid.nodes ⊆ nc.nodes`
    is not available, and the tie of F.3.a is the *optimistic* case: the generic
    case is a strict rise.  This is the node-axis twin of §C.2.b. -/
theorem forgetState_nodes_is_a_pair {ins : Bool} {a b : Value}
    (c : GenChain D Δ Γ .covariant a b) (hf : ForgettableT D Δ Γ ins b) :
    ForgetState.nodes c hf = c.nodes ++ hf.nodes := rfl

/-! # G. ROUND 5 — the DECLINE route, and a SELF-CORRECTION

⚠⚠ **First, a correction to my own §C.1.3/§1.2 narrative.**  Rounds 1–4 proved
the *identity* `cc.mass + pcr.mass = entryMass ⇒ entryMass < K.mass`
(`splice_mass_strictly_exceeds`) — and that theorem is true as stated, with
`entryMass` a **hypothesis**.  But I narrated it as though the conserved chain
were the chain frozen in `gc.X`.  Read at source, it is not, on the gate-walk
path:

* `GenChain.forgetGateBack?` (`ForgetBack.lean`) `cons` arm calls
  **`forgetBack (GenChain.single g) v.2 gc`** — **one element at a time**;
* `gc` is built in `SubtypeTCompose.lean` as
  **`⟨(c.comp₁, c.decl, c.mass), rec⟩`** — the triple of the **whole** chain.

⇒ inside `forgetMutBorrow` on that path the conserved quantity is **`g.mass`**
(one element), while `gc.X.2.2` is **`c.mass`** (all elements).  The mass axis
is therefore **not** automatically overflowed: it pays exactly when the carried
derivation is lighter than the *rest of the chain*.  §G.3 states that exactly.

⭐ **This strengthens, rather than weakens, the ROUND-1 verdict** — see §G.4:
the redesign is precisely the design in which the conserved chain *is* the entry
chain, so `splice_mass_strictly_exceeds` fires against it with `entryMass =
c.mass`.  Accumulating destroys the one axis that still pays. -/

/-! ## G.1 the gate walk is PER-ELEMENT, and that is why `Hgate` needs ≥2 fronts -/

/-- ⭐ **A one-element chain never reaches a splice.**  `forgetGateBack?`'s
    `single` arm is `g.asForgetGate?` — it does not call `forgetBack` at all,
    so no dispatch, hence no `FrozenGC.splice?`.  `rfl` on the shipped
    definition.

    ⇒ every splice on the gate-walk path arises in the `cons` arm, i.e. the
    entry chain has **≥ 2 elements**.  That is the mechanical content of
    `Hgate`'s "≥ 2 borrow fronts" narrowing. -/
theorem forgetGateBack?_single_is_gate_only (hD : D.WellFormed) (gc : FrozenGC D Δ)
    {a b : Value} (g : Gen D Δ Γ .covariant a b) (hwa : a.WellFormed D Δ) :
    GenChain.forgetGateBack? hD gc (GenChain.single g) hwa = g.asForgetGate? := rfl

/-- **…and the entry chain's mass is the sum over its elements**, so the
    per-element walk's conserved quantity is a *summand* of `gc.X.2.2`, never
    equal to it once there are two elements. -/
theorem chain_mass_cons {a m b : Value} (g : Gen D Δ Γ .covariant a m)
    (t : GenChain D Δ Γ .covariant m b) :
    (GenChain.cons g t).mass = g.mass + t.mass := rfl

/-! ## G.2 `FrozenGC.splice?_eq_none` — re-read at source (DECAY LAW)

⚠ Not inherited.  `ForgetBack.lean`, verbatim:

```lean
  theorem FrozenGC.splice?_eq_none (gc) (k)
      (hno : ¬ (k.Reachable ∧ k.Fresh ∧ x.WellFormed D Δ ∧ y.WellFormed D Δ ∧
        MLt (k.comp₁, k.decl, k.mass) gc.X)) : gc.splice? k = none
```

✅ It is a plain `dif_neg`, it needs **only** the negation of the conjunction,
and refuting the `MLt` conjunct alone suffices (`¬(P ∧ Q)` from `¬Q`).  So a
purely arithmetic obstruction discharges it. -/

/-- ⭐⭐ **G.2.a — THE DECLINE LEMMA.**  On a *pure* entry chain — no ADT-unfolding
    node and no block, i.e. `gc.X = (0, 0, m)` — every splice whose mass is not
    strictly below `m` provably returns `none`.  Route-independent: it does not
    mention mutable borrows, so it kills the **whole successful-splice family**
    on that territory, not two representatives. -/
theorem splice_declines_of_pure_entry {Γ' : LftCtx} {x y : Value}
    (gc : FrozenGC D Δ) (k : GenChain D Δ Γ' .covariant x y)
    (h₁ : gc.X.1 = 0) (h₂ : gc.X.2.1 = 0) (hm : gc.X.2.2 ≤ k.mass) :
    gc.splice? k = none := by
  refine FrozenGC.splice?_eq_none gc k ?_
  rintro ⟨-, -, -, -, hlt⟩
  simp only [MLt] at hlt
  omega

/-- **G.2.b — the same, without the `comp₁ = 0` hypothesis**, for the case the
    node card ties.  This is the form `Hgate` meets when the current element
    already holds every unfolding node the chain has. -/
theorem splice_declines_of_comp₁_tie {Γ' : LftCtx} {x y : Value}
    (gc : FrozenGC D Δ) (k : GenChain D Δ Γ' .covariant x y)
    (h₁ : k.comp₁ = gc.X.1) (h₂ : gc.X.2.1 = 0) (hm : gc.X.2.2 ≤ k.mass) :
    gc.splice? k = none := by
  refine FrozenGC.splice?_eq_none gc k ?_
  rintro ⟨-, -, -, -, hlt⟩
  simp only [MLt] at hlt
  omega

/-! ## G.3 ⭐⭐⭐ THE EXACT RESIDUE, per element

On the gate-walk path with entry chain `c = g :: rest` and `c.decl = 0`:

* `K.mass = g.mass + mid.mass`  (§C.1 conservation + `splice_mass`)
* `gc.X.2.2 = c.mass = g.mass + rest.mass`  (G.1)
* `K.comp₁ = card (g.nodes ∪ mid.nodes)`  (§F.2 node conservation)
* `gc.X.1 = c.comp₁ = card (g.nodes ++ rest.nodes)`

so the guard is decidable arithmetic in four quantities. -/

/-- ⭐⭐⭐ **G.3.a — the residue, stated as an `iff`.**  In the `decl = 0` half the
    splice fires **exactly** when the node card strictly drops, or ties and the
    carried derivation is lighter than the rest of the chain.

    ⇒ `Hgate`'s whole remaining content is `midMass < restMass` on the tie —
    i.e. *the carried `ForgettableT` must weigh less than the elements the walk
    has not yet consumed*.  Nothing about splices, views, or `Reachable`. -/
theorem per_element_MLt_iff (gMass restMass midMass Kc X₁ : Nat) :
    MLt (Kc, 0, gMass + midMass) (X₁, 0, gMass + restMass)
      ↔ (Kc < X₁ ∨ (Kc = X₁ ∧ midMass < restMass)) := by
  simp only [MLt]
  constructor
  · rintro (h | ⟨h, (h' | ⟨-, h'⟩)⟩)
    · exact Or.inl h
    · omega
    · exact Or.inr ⟨h, by omega⟩
  · rintro (h | ⟨h, h'⟩)
    · exact Or.inl h
    · exact Or.inr ⟨h, Or.inr ⟨trivial, by omega⟩⟩

/-- **G.3.b — and on a single-front tail there is nothing to be lighter than.**
    If the walk has consumed everything but `g`, `rest.mass` is `0` and the tie
    branch is unsatisfiable — the arithmetic reason a *last* borrow front cannot
    splice. -/
theorem per_element_MLt_false_of_empty_rest (gMass midMass Kc X₁ : Nat)
    (htie : Kc = X₁) :
    ¬ MLt (Kc, 0, gMass + midMass) (X₁, 0, gMass + 0) := by
  simp only [MLt]
  omega

/-! ## G.4 ⭐⭐ THE REDESIGN, RE-DERIVED — a THIRD, independent kill

"Splice once per gate walk" is exactly the design in which the accumulated
chain's conserved mass **is** `c.mass`: the walk's elements are `g₁ … gₙ` and
`GenChain.mass` is their plain sum (`chain_mass_cons`), so accumulating all of
them gives `Σⱼ gⱼ.mass = c.mass = gc.X.2.2` — and then the middle is pure
overflow.

⇒ the redesign **converts the one `MLt` axis that can still pay (`mass`, via
`midMass < restMass`, G.3.a) into one that provably cannot.**  It does not merely
fail to help; it removes the surviving route. -/

/-- ⭐⭐ **G.4.a — accumulating over the whole walk overflows, exactly.**  The
    instance of `splice_mass_strictly_exceeds` at `entryMass = c.mass`, which is
    what "splice once per walk" makes true by construction. -/
theorem accumulated_splice_overflows (cMass accMass midMass : Nat)
    (hacc : accMass = cMass) (hmid : 0 < midMass) : cMass < accMass + midMass := by
  omega

/-- ⭐ **G.4.b — and then the guard is unsatisfiable in the `decl = 0` half**,
    whatever the node card does on a tie.  Compare G.3.a, where `midMass` is
    weighed against `restMass`: under accumulation `restMass` has been spent. -/
theorem accumulated_MLt_false (cMass midMass X₁ : Nat) (hmid : 0 < midMass) :
    ¬ MLt (X₁, 0, cMass + midMass) (X₁, 0, cMass) := by
  simp only [MLt]
  omega

/-! # H. ⚠⚠⚠ ROUND 5 (cont.) — THE THIRD GAP.  **THE DECLINE ROUTE IS BACKWARDS.**

Per instruction, I hunted the decline route's hidden obstacle **before**
investing in it.  It is not hidden at all once the obligation is read at source,
and it is fatal to the route.

`GatedGuardResidual` (`Scratch/Assembly.lean`), verbatim conclusion:

```lean
    (w.1.gatedAtClaimedEnd ∨ (GenChain.asMutLoanRight? w.1).isSome = true) →
    (composeMutLoanRight       …).isSome = true ∨
    (composeMutLoanRightContra …).isSome = true ∨
    (composeForgetGate         …).isSome = true ∨
    (composeForgetGateContra   …).isSome = true ∨
    (composeForgetGateInv      …).isSome = true
```

⇒ ⛔ **the obligation demands that an arm FIRE (`isSome = true`).**  Proving the
splice **declines** does not discharge `Hgate` — it removes the only way
`composeForgetGate` can fire, and therefore pushes `GatedGuardResidual` toward
being **false**, not proved.

⭐ `FrozenGC.splice?_eq_none` is real, is shipped, and says exactly what §G.2
claims — but it is *anti*-evidence here.  The decline route is the wrong sign. -/

/-- **H.1.a — `composeForgetGateContra` declines at covariant**, by `rfl` on the
    polarity `cases`. -/
theorem composeForgetGateContra_cov_none (hD : D.WellFormed) {a b : Value}
    (hwb : b.WellFormed D Δ) (c : GenChain D Δ Γ .covariant a b)
    (w : Normalised c) (rec : ComposeRec D Δ (c.comp₁, c.decl, c.mass)) :
    composeForgetGateContra hD hwb c w rec = none := rfl

/-- **H.1.b — `composeForgetGateInv` declines at covariant.** -/
theorem composeForgetGateInv_cov_none (hD : D.WellFormed) {a b : Value}
    (hwa : a.WellFormed D Δ) (hwb : b.WellFormed D Δ)
    (c : GenChain D Δ Γ .covariant a b) (w : Normalised c)
    (rec : ComposeRec D Δ (c.comp₁, c.decl, c.mass)) :
    composeForgetGateInv hD hwa hwb c w rec = none := rfl

/-- **H.1.c — `composeMutLoanRightContra` declines at covariant.** -/
theorem composeMutLoanRightContra_cov_none {a b : Value}
    (hwa : a.WellFormed D Δ) (hwb : b.WellFormed D Δ)
    (c : GenChain D Δ Γ .covariant a b) (hr : c.Reachable) (hf : c.Fresh)
    (w : Normalised c) (rec : ComposeRec D Δ (c.comp₁, c.decl, c.mass)) :
    composeMutLoanRightContra hwa hwb c hr hf w rec = none := rfl

/-- ⭐⭐ **H.2 — at covariant, `Hgate`'s five-arm disjunction collapses to TWO.**
    Three arms are `none` by polarity (H.1), so the residual's conclusion is
    exactly `composeMutLoanRight ∨ composeForgetGate`.  Stated as the
    `Option.isSome` arithmetic so it can be used directly. -/
theorem gated_disjunction_cov_reduces
    {o₁ o₃ : Option (SubtypeVT D Δ Γ .covariant a b)}
    {o₂ o₄ o₅ : Option (SubtypeVT D Δ Γ .covariant a b)}
    (h₂ : o₂ = none) (h₄ : o₄ = none) (h₅ : o₅ = none) :
    (o₁.isSome = true ∨ o₂.isSome = true ∨ o₃.isSome = true ∨
      o₄.isSome = true ∨ o₅.isSome = true)
      ↔ (o₁.isSome = true ∨ o₃.isSome = true) := by
  subst h₂; subst h₄; subst h₅
  simp

/-- ⛔⛔ **H.3 — THE INVERSION, stated.**  If both surviving covariant arms
    decline, the residual's conclusion is **false** at that chain.  So a proof
    that the splice declines is a step toward **refuting** `GatedGuardResidual`,
    not toward proving it.

    ⇒ the decline route cannot discharge `Hgate`.  What `Hgate` needs is the
    **opposite**: that `per_element_MLt_iff`'s right-hand side **holds** on every
    reachable chain of the territory. -/
theorem gated_disjunction_false_of_both_decline
    {o₁ o₃ : Option (SubtypeVT D Δ Γ .covariant a b)}
    {o₂ o₄ o₅ : Option (SubtypeVT D Δ Γ .covariant a b)}
    (h₁ : o₁ = none) (h₂ : o₂ = none) (h₃ : o₃ = none)
    (h₄ : o₄ = none) (h₅ : o₅ = none) :
    ¬ (o₁.isSome = true ∨ o₂.isSome = true ∨ o₃.isSome = true ∨
      o₄.isSome = true ∨ o₅.isSome = true) := by
  subst h₁; subst h₂; subst h₃; subst h₄; subst h₅
  simp

/-- ⭐ **H.4 — the corrected obligation, in the form `Hgate` actually needs it.**
    Combining H.2 with `per_element_MLt_iff`: on the covariant territory, once
    `composeMutLoanRight` declines, `Hgate` is exactly the claim that the
    per-element splice guard **is satisfied** — node card strictly drops, or ties
    with the carried derivation lighter than the rest of the chain.

    ⚠ This is a **positive** arithmetic obligation on every reachable chain of
    the territory, and it is the honest statement of the remaining work. -/
theorem hgate_positive_form (gMass restMass midMass Kc X₁ : Nat)
    (h : Kc < X₁ ∨ (Kc = X₁ ∧ midMass < restMass)) :
    MLt (Kc, 0, gMass + midMass) (X₁, 0, gMass + restMass) :=
  (per_element_MLt_iff gMass restMass midMass Kc X₁).mpr h









end GatedSurvivors
end BorrowCheck.BC

section Audit
#print axioms BorrowCheck.BC.GatedSurvivors.endpoint_clash
#print axioms BorrowCheck.BC.GatedSurvivors.bot_rightTag
#print axioms BorrowCheck.BC.GatedSurvivors.mutLoanRight_rightTag
#print axioms BorrowCheck.BC.GatedSurvivors.no_bot_then_mutBorrow
#print axioms BorrowCheck.BC.GatedSurvivors.no_bot_then_tuple
#print axioms BorrowCheck.BC.GatedSurvivors.no_mutBorrowDeadRight_then_adt
#print axioms BorrowCheck.BC.GatedSurvivors.no_mutLoanRight_then_box
#print axioms BorrowCheck.BC.GatedSurvivors.newArm_preserves_NDS
#print axioms BorrowCheck.BC.GatedSurvivors.floorShape_not_reachable_of_extension
#print axioms BorrowCheck.BC.GatedSurvivors.declSub_nodes_nil
#print axioms BorrowCheck.BC.GatedSurvivors.declSub_npromoAt_zero
#print axioms BorrowCheck.BC.GatedSurvivors.declSub_chain_nodes_sublist
#print axioms BorrowCheck.BC.GatedSurvivors.base_mutBorrow_mass_conserved
#print axioms BorrowCheck.BC.GatedSurvivors.declOccW_mutBorrow_split
#print axioms BorrowCheck.BC.GatedSurvivors.declOccW_lit_zero
#print axioms BorrowCheck.BC.GatedSurvivors.append_mass
#print axioms BorrowCheck.BC.GatedSurvivors.splice_mass
#print axioms BorrowCheck.BC.GatedSurvivors.reverse_mass_flat
#print axioms BorrowCheck.BC.GatedSurvivors.base_middle_mass_pos
#print axioms BorrowCheck.BC.GatedSurvivors.splice_mass_strictly_exceeds
#print axioms BorrowCheck.BC.GatedSurvivors.splice_free_case_unavailable
#print axioms BorrowCheck.BC.GatedSurvivors.splice_no_MLt_of_decl_zero
#print axioms BorrowCheck.BC.GatedSurvivors.splice_MLt_false_of_comp₁_tie
#print axioms BorrowCheck.BC.GatedSurvivors.FLt_false_of_frozen_size
#print axioms BorrowCheck.BC.GatedSurvivors.FLt_frozen_size_iff
#print axioms BorrowCheck.BC.GatedSurvivors.comp₁_le_insufficient
#print axioms BorrowCheck.BC.GatedSurvivors.base_mutBorrow_mass_conserved_contra
#print axioms BorrowCheck.BC.GatedSurvivors.invariant_mutBorrow_mass_drop
#print axioms BorrowCheck.BC.GatedSurvivors.flip_mass_flat
#print axioms BorrowCheck.BC.GatedSurvivors.castLeft_mass
#print axioms BorrowCheck.BC.GatedSurvivors.splice_overflows_of_conserving_walk
#print axioms BorrowCheck.BC.GatedSurvivors.asMutBorrow?_subst_none
#print axioms BorrowCheck.BC.GatedSurvivors.asMutBorrowBlkF?_subst_isSome
#print axioms BorrowCheck.BC.GatedSurvivors.value_sizeOf_pos
#print axioms BorrowCheck.BC.GatedSurvivors.decl_pos_of_subst_head
#print axioms BorrowCheck.BC.GatedSurvivors.no_block_when_decl_zero
#print axioms BorrowCheck.BC.GatedSurvivors.asMutBorrowB?_payload_shape
#print axioms BorrowCheck.BC.GatedSurvivors.base_mutBorrow_nodes_conserved
#print axioms BorrowCheck.BC.GatedSurvivors.card_eq_of_nodes_eq
#print axioms BorrowCheck.BC.GatedSurvivors.card_eq_of_mutual_subset
#print axioms BorrowCheck.BC.GatedSurvivors.mlt_reduces_to_walk_prefix_drop
#print axioms BorrowCheck.BC.GatedSurvivors.mlt_false_of_walk_prefix_tie
#print axioms BorrowCheck.BC.GatedSurvivors.forgetState_nodes_is_a_pair
#print axioms BorrowCheck.BC.GatedSurvivors.mutBorrowDeadRight_rightTag
#print axioms BorrowCheck.BC.GatedSurvivors.shrBorrowDeadRight_rightTag
#print axioms BorrowCheck.BC.GatedSurvivors.box_leftTag
#print axioms BorrowCheck.BC.GatedSurvivors.tuple_leftTag
#print axioms BorrowCheck.BC.GatedSurvivors.mutBorrow_leftTag
#print axioms BorrowCheck.BC.GatedSurvivors.mutLoan_leftTag
#print axioms BorrowCheck.BC.GatedSurvivors.shrLoan_leftTag
#print axioms BorrowCheck.BC.GatedSurvivors.adt_leftTag
#print axioms BorrowCheck.BC.GatedSurvivors.cons_leftTag
#print axioms BorrowCheck.BC.GatedSurvivors.forgetGateBack?_single_is_gate_only
#print axioms BorrowCheck.BC.GatedSurvivors.chain_mass_cons
#print axioms BorrowCheck.BC.GatedSurvivors.splice_declines_of_pure_entry
#print axioms BorrowCheck.BC.GatedSurvivors.splice_declines_of_comp₁_tie
#print axioms BorrowCheck.BC.GatedSurvivors.per_element_MLt_iff
#print axioms BorrowCheck.BC.GatedSurvivors.per_element_MLt_false_of_empty_rest
#print axioms BorrowCheck.BC.GatedSurvivors.accumulated_splice_overflows
#print axioms BorrowCheck.BC.GatedSurvivors.accumulated_MLt_false
#print axioms BorrowCheck.BC.GatedSurvivors.composeForgetGateContra_cov_none
#print axioms BorrowCheck.BC.GatedSurvivors.composeForgetGateInv_cov_none
#print axioms BorrowCheck.BC.GatedSurvivors.composeMutLoanRightContra_cov_none
#print axioms BorrowCheck.BC.GatedSurvivors.gated_disjunction_cov_reduces
#print axioms BorrowCheck.BC.GatedSurvivors.gated_disjunction_false_of_both_decline
#print axioms BorrowCheck.BC.GatedSurvivors.hgate_positive_form
end Audit
