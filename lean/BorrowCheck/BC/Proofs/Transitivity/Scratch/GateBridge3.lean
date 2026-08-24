/-
  Scratch.GateBridge3 — laneGate.  **Closing the last `FGen` dependency.**

  ⭐ **Registered in `Scratch.lean` by `laneGateFin`** once §D's measurement
  confirmed the result.  `Scratch/GateBridge2.lean` was registered at 14:40 and
  is FROZEN; this module is its successor.

  ⚠ No `sorry`, no `axiom`, no `native_decide`.

  # What this module does

  `GateBridge2` §N refutes `Hgate` at a front element that declines at
  **`forgetAdt`'s variance guard** — a repair disjoint from `FGen`/`FG`.  ⛔ But
  its `forgetUnfoldFront` step went through `ForgettableT.unfoldFields?`, so the
  witness was **not** independent of the `FGen` repair *as proved*, and I said so
  (§56) rather than claiming otherwise.

  ⛔⛔ **AND THE RECIPE I LEFT FOR CLOSING IT WAS WRONG.**  I proposed proving
  `GenChain.asUnfoldFront? (GenChain.single genV) = none` "by refuting
  `AdtUnfoldFieldsG`'s payload".  ⭐ **That cannot work**: on this element
  `a = b = .adt "V" [] [.lit .i32]` and constructor `0` has **no fields**, so
  `left = right = []`, `hlen : 0 = 0`, and `fs`/`hnodes` are vacuous — the payload
  is **INHABITED**.  A view whose value is `none` may still have an inhabited
  payload type; ⭐ **"refute the payload" only works when the payload carries a
  false claim, and here it carries none.**

  ⭐⭐ **The route that does work, and it is better**: do not try to stop
  `forgetUnfoldFront` before `unfoldFields?`.  Let it through, and kill it at
  **`ForgettableT.ofUnfoldFields?`**, whose `Forgettable-Struct` branch demands
  `(D.lookup T).constructors.length = 1` — which `V`'s **two** constructors
  refute.

  ⇒ ⭐⭐⭐ **`forgetUnfoldFront` declines EVEN IF `unfoldFields?` is repaired to
  serve the `Forgettable-Adt` target.**  That is exactly the `FGen`/`FG` repair
  named at `ForgetBack.lean:818`, and this witness survives it.
-/
import BorrowCheck.BC.Proofs.Transitivity.Scratch.GateBridge2

namespace BorrowCheck.BC
namespace GateBridge3

open GateBridge2
open GateBridge2.LaneGate

variable {Δ : TyVarCtx} {Γ : LftCtx}

/-! # A. `ofUnfoldFields?` — the source builder, refuted at both guards -/

/-- ⭐⭐⭐ **A.1 — `ForgettableT.ofUnfoldFields?` declines on a folded `.adt`
    whose declaration has more than one constructor.**

    Its first guard asks the source to be a `.cons` (false here — the source is an
    `.adt`); its second asks, among other things, for
    `(D.lookup T).constructors.length = 1`, because that is what
    `Forgettable-Struct` needs.  ⛔ Both are classical `dite`s and **both
    propositions are refuted**; neither term is reduced. -/
theorem ofUnfoldFields?_none_of_not_single_ctor {D : DeclCtx} {Δ' : TyVarCtx}
    {Γ' : LftCtx} {ins : Bool} {a : Value} {T : String}
    {αs : List (Option Lifetime)} {τs : List Value} {ctor : Nat}
    {left : List Value}
    (ha : a.HasAdtFields D T αs τs ctor left)
    (hs : ∀ k (hk : k < left.length), ForgettableT D Δ' Γ' ins left[k])
    (hnc : a ≠ .cons T ctor αs τs left)
    (hone : (D.lookup T).constructors.length ≠ 1) :
    ForgettableT.ofUnfoldFields? ha hs = none := by
  unfold ForgettableT.ofUnfoldFields?
  rw [dif_neg hnc, dif_neg (fun h => hone h.2.2.2.2)]

/-! # B. ⭐⭐⭐ THE `FGen`-INDEPENDENT UNFOLD DECLINE -/

/-- ⭐⭐⭐ **B.1 — `forgetUnfoldFront` declines on the witness element WITHOUT
    any assumption about `ForgettableT.unfoldFields?`.**

    Both branches of `unfoldFields?` are taken:
    * `none` — done;
    * ⭐ `some u` — the arm then reaches its own classical `dite`; whichever way
      that goes, the `then` branch calls `ofUnfoldFields?`, which A.1 refuses.

    ⇒ ⭐⭐ **a repair to `unfoldFields?` (the `FGen`/`FG` work named at
    `ForgetBack.lean:818`) cannot make this arm fire**, because the decline has
    moved to the *source builder*, which is guarded by the declaration's
    constructor count. -/
theorem forgetUnfoldFront_genV_none_indep {ins : Bool}
    (c : GenChain DV Δ Γ .covariant aV aV) (hf : ForgettableT DV Δ Γ ins aV)
    (hle : MLe (GenChain.single (genV (Δ := Δ) (Γ := Γ))).measure c.measure)
    (hnd : (GenChain.single (genV (Δ := Δ) (Γ := Γ))).nodes.Sublist c.nodes)
    (rc : ForgetRec DV Δ (ForgetState.comp₁ c hf, hf.size, c.decl, c.mass)) :
    forgetUnfoldFront c (GenChain.single genV) hf hle hnd rc = none := by
  simp only [forgetUnfoldFront]
  split
  · rfl
  · rename_i v _
    have hT : v.T = "V" := by
      rcases v.ha with ⟨hv, _⟩ | ⟨υs, hv, _⟩
      · simp only [aV, Value.adt.injEq] at hv; exact hv.1.symm
      · exact absurd hv (by simp [aV])
    split
    · rfl
    · rename_i u _
      split
      · exact ofUnfoldFields?_none_of_not_single_ctor v.ha _ (by simp [aV])
          (by rw [hT, DV_lookup]; simp [tdV])
      · rfl

/-! # C. ⭐⭐⭐ THE `FGen`-INDEPENDENT REFUTATION

⭐ Everything below re-derives `GateBridge2` §N's chain **with B.1 in place of
the `unfoldFields?`-based unfold decline**.  The other two arm declines
(`forgetAdt_genV_none`, the variance guard; `forgetStructFront_genV_none`, the
two-constructor guard) are reused from the frozen module — ⭐ **neither of them
mentions `unfoldFields?` either.** -/

theorem dispatch_genV_none_indep {ins : Bool} (gc : FrozenGC DV Δ)
    (c : GenChain DV Δ Γ .covariant aV aV) (hf : ForgettableT DV Δ Γ ins aV)
    (hnr : (GenChain.single (genV (Δ := Δ) (Γ := Γ))).NoRefl)
    (hle : MLe (GenChain.single (genV (Δ := Δ) (Γ := Γ))).measure c.measure)
    (hnd : (GenChain.single (genV (Δ := Δ) (Γ := Γ))).nodes.Sublist c.nodes)
    (rc : ForgetRec DV Δ (ForgetState.comp₁ c hf, hf.size, c.decl, c.mass)) :
    forgetDispatch c (GenChain.single genV) hnr hf hle hnd gc rc = none := by
  have h_forgetFront : forgetFront (D := DV) (Δ := Δ) (Γ := Γ) (ins := ins)
      (a := aV) (b := aV) (GenChain.single genV) = none := by rfl
  have h_forgetBox : forgetBox c (GenChain.single genV) hnr hf hle hnd rc = none := by rfl
  have h_forgetTuple : forgetTuple c (GenChain.single genV) hnr hf hle hnd rc = none := by rfl
  have h_forgetMutLoan : forgetMutLoan c (GenChain.single genV) hf hle hnd rc = none := by rfl
  have h_forgetShrLoan : forgetShrLoan c (GenChain.single genV) hf hle hnd rc = none := by rfl
  have h_forgetMutLoanSame : forgetMutLoanSame c (GenChain.single genV) hf hle hnd rc = none := by rfl
  have h_forgetShrLoanRight : forgetShrLoanRight c (GenChain.single genV) hf hle hnd rc = none := by rfl
  have h_forgetMutBorrow : forgetMutBorrow c (GenChain.single genV) hf hle hnd gc rc = none := by rfl
  have h_forgetMutLoanDeadLeft : forgetMutLoanDeadLeft c (GenChain.single genV) hf hle hnd rc = none := by rfl
  have h_forgetShrLoanDeadLeft : forgetShrLoanDeadLeft c (GenChain.single genV) hf hle hnd rc = none := by rfl
  have h_forgetMutLoanRightFront : forgetMutLoanRightFront c (GenChain.single genV) hf hle hnd rc = none := by rfl
  simp only [forgetDispatch, h_forgetFront, h_forgetBox, h_forgetTuple,
    h_forgetMutLoan, h_forgetShrLoan, h_forgetMutLoanSame, h_forgetShrLoanRight,
    h_forgetMutBorrow, h_forgetMutLoanDeadLeft, h_forgetShrLoanDeadLeft,
    h_forgetMutLoanRightFront, forgetAdt_genV_none c hf hle hnd rc,
    forgetStructFront_genV_none c hf hle hnd rc,
    forgetUnfoldFront_genV_none_indep c hf hle hnd rc]

/-- ⭐⭐⭐ **C.2 — the front element cannot be crossed**, every carrier, every
    budget, and now **without any lemma about `ForgettableT.unfoldFields?`**. -/
theorem forgetBack_genV_none_indep {ins : Bool} (gc : FrozenGC DV Δ)
    (hf : ForgettableT DV Δ Γ ins aV) :
    forgetBack (GenChain.single (genV (Δ := Δ) (Γ := Γ))) hf gc = none := by
  rw [forgetBack, forgetBackFuel,
    show forgetShape? (D := DV) (Δ := Δ) (Γ := Γ) (ins := ins) aV = none from rfl]
  simp only []
  rw [normaliseFull_genV]
  simp only []
  split
  · rename_i hab hg
    rw [isRefl?_genV_none] at hg
    exact absurd hg (by simp)
  · exact dispatch_genV_none_indep gc _ hf _ _ _ _

theorem chainV_forgetGateBack_none_indep (hD : DV.WellFormed) (gc : FrozenGC DV Δ)
    (hwa : aV.WellFormed DV Δ) :
    GenChain.forgetGateBack? hD gc (chainV (Δ := Δ) (Γ := Γ)) hwa = none := by
  simp only [chainV, GenChain.forgetGateBack?]
  split
  · rfl
  · rename_i v _
    rw [forgetBack_genV_none_indep gc v.2]

theorem chainV_forgetGateBackWalk_none_indep (hD : DV.WellFormed)
    (gc : FrozenGC DV Δ) (hwa : aV.WellFormed DV Δ) :
    GenChain.forgetGateBackWalk? hD gc (chainV (Δ := Δ) (Γ := Γ)) hwa = none := by
  simp only [chainV, GenChain.forgetGateBackWalk?]
  split
  · rfl
  · rename_i v _
    rw [genV, forgetStepOr?_collapses_on_base gc _ v.2, ← genV,
      forgetBack_genV_none_indep gc v.2]

theorem chainV_composeForgetGate_none_indep (hD : DV.WellFormed)
    (hwa : aV.WellFormed DV Δ)
    (rec : ComposeRec DV Δ ((chainV (Δ := Δ) (Γ := Γ)).comp₁,
      (chainV (Δ := Δ) (Γ := Γ)).decl, (chainV (Δ := Δ) (Γ := Γ)).mass)) :
    composeForgetGate hD hwa (chainV (Δ := Δ) (Γ := Γ)) wV rec = none := by
  rw [composeForgetGate_cov_eq hD hwa _ wV rec, wV_val,
    GenChain.forgetGateBackOr?, chainV_forgetGateBack_none_indep hD _ hwa,
    chainV_forgetGateBackWalk_none_indep hD _ hwa]

/-- ⭐⭐⭐⭐ **THE CAPSTONE — `Hgate` IS FALSE, INDEPENDENTLY OF `FGen`/`FG`.**

    Identical to `GateBridge2.LaneGate.hgate_false_variance` except that the
    `forgetUnfoldFront` step is B.1, which never appeals to
    `ForgettableT.unfoldFields?`.

    ⇒ ⭐⭐ **the three surviving guards are now:**
    | guard | repaired by |
    |---|---|
    | `forgetAdt`'s `tyVarVariance j = .covariant` | weakening `forgetAdt`'s variance condition |
    | `AdtStructFieldsG.hone : constructors.length = 1` | — (it is `Forgettable-Struct`'s own arity) |
    | `ofUnfoldFields?`'s `constructors.length = 1` | — (same) |

    ⛔ **None of them is `FGen`/`FG`**, whose subject is `unfoldFields?`'s
    *target* side.  ⭐ **`Hgate`'s refutation now survives that repair.** -/
theorem hgate_false_fgen_independent
    (H : Assembly.GatedGuardResidual DV Δ Γ .covariant DV_wellFormed)
    (rec : ComposeRec DV Δ ((chainV (Δ := Δ) (Γ := Γ)).comp₁,
      (chainV (Δ := Δ) (Γ := Γ)).decl, (chainV (Δ := Δ) (Γ := Γ)).mass)) :
    False :=
  GateBridge2.hgate_false_of_two_declines_forall_rec DV_wellFormed H
    aV_wellFormed bV_wellFormed (chainV (Δ := Δ) (Γ := Γ))
    chainV_reachable chainV_fresh wV
    (by rw [wV_val]; exact chainV_lastIsGated)
    (fun r => chainV_composeMutLoanRight_none aV_wellFormed bV_wellFormed _ _ r)
    (fun r => chainV_composeForgetGate_none_indep DV_wellFormed aV_wellFormed r) rec

/-! # D. ⭐⭐ THE INDEPENDENCE, **MEASURED** — and the instrument that measures it
       had to be repaired first (laneGateFin)

⛔⛔ **The closure probe inherited from `GateBridge2` §34 was BLIND TO EVERY PROOF
TERM.**  It walked `ConstantInfo.value?`, which on **Lean v4.32.0-rc1 returns
`none` for every `theorem`** — verified against `Nat.add_comm` and against a
theorem declared in the probe file itself, both reporting `hasValue=false`.  It
therefore closed over **types and `def` bodies only**.  ⇒ ⛔ every "reached=…"
figure in `GateBridge2` §49 and §56 is a *type* closure, not a proof closure, and
`GateBridge2` §56's retraction rested on an instrument that could not see the
proof it was judging.  ⭐ **The repair is one line — destructure `.thmInfo`:**

```lean
def valueOf (ci : ConstantInfo) : Option Expr :=
  match ci with
  | .thmInfo v => some v.value        -- ⭐ `ci.value?` DROPS THIS on v4.32.0-rc1
  | .defnInfo v => some v.value
  | .opaqueInfo v => some v.value
  | _ => none
```

⭐ With proof terms restored the closure of the capstone grows **2958 → 7804**
constants; the old probe was blind to **62 %** of it.

⭐⭐ **The right question is not "does `unfoldFields?` appear".**  It must:
`forgetUnfoldFront` is *defined* by calling it, so the constant is in the closure
of any theorem about that arm, `FGen`-dependent or not.  ⭐ **The question is
whether any THEOREM ABOUT `unfoldFields?`'s VALUE is cited.**  B.1 `split`s on
both branches and assumes nothing.  Measured, over the full proof closure, with
`hgate_false_variance` as the positive control:

| root | closure | theorems whose *statement* mentions `unfoldFields?` |
|---|---|---|
| ⭐ `GateBridge3.hgate_false_fgen_independent` | 7804 | ⭐⭐ **0** |
| CONTROL `GateBridge2.…hgate_false_variance` | 7804 | **1** (`unfoldFields?_none_of_not_single_ctor`) |

⭐ The two closures differ in exactly **14 constants each way** — the swapped
route and its matcher splitters, nothing else — and `sorryAx` is absent from
both.

⇒ ⭐⭐⭐⭐ **`Hgate` IS FALSE UNCONDITIONALLY WITH RESPECT TO THE `FGen`/`FG`
REPAIR.**  The single declared decline dependency that stood behind every earlier
`Hgate` refutation in this tree is **discharged**. -/

section Audit
#print axioms BorrowCheck.BC.GateBridge3.ofUnfoldFields?_none_of_not_single_ctor
#print axioms BorrowCheck.BC.GateBridge3.forgetUnfoldFront_genV_none_indep
#print axioms BorrowCheck.BC.GateBridge3.dispatch_genV_none_indep
#print axioms BorrowCheck.BC.GateBridge3.forgetBack_genV_none_indep
#print axioms BorrowCheck.BC.GateBridge3.chainV_forgetGateBack_none_indep
#print axioms BorrowCheck.BC.GateBridge3.chainV_forgetGateBackWalk_none_indep
#print axioms BorrowCheck.BC.GateBridge3.chainV_composeForgetGate_none_indep
#print axioms BorrowCheck.BC.GateBridge3.hgate_false_fgen_independent
end Audit

end GateBridge3
end BorrowCheck.BC
