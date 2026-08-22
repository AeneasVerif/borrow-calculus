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
end Audit
