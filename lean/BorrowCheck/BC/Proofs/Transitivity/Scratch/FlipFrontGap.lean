/-
  BorrowCheck.BC.Proofs.Transitivity.Scratch.FlipFrontGap —
  **a scratch measurement, not part of the construction.**

  ⚠⚠ **Does landing the flip-depth deliverable change what the FRONT-READ views
  can see?**  Asked of me by the convergence brief; answered here, at source,
  machine-checked rather than argued.

  **Answer: NO.**  The landing touched four *body/segment* views and no
  front-read view, and not `Gen.pushFlip?`.

  ⚠⚠ **SCOPE CORRECTION (this file's first version over-reached).**  The
  "all-flipped, zero-`base`" signature below comes from the **F1 `cgate` probe**
  — the `forgetBlockField` route — and I originally carried it across to the
  `asForgetGateFirst?` / `asMutLoanRightFirst?` route as though it described
  that shape too.  **It does not.**  The residue those two views bear on is the
  13 covariant `mutLoanRight + mutLoan` rows gated at the HEAD, and I have since
  **measured** that residue to be **flip-free** (`genchain reach 1500 6`:
  `residue with a flip anywhere = 0` out of 192, against 9 153 flip-carrying
  reachable states — non-vacuous).

  **So §1's flip-blindness, while true and machine-checked, is NOT the binding
  obstruction for those two views.**  The binding obstruction is that the chain
  *walks* are hard-typed `.contravariant` (`FrontWalk.lean:181, 201`) with no
  covariant analogue, and that `GenChain.asMutLoanRightFirst?`'s residual lands
  at `p.reverse` inside `Γ.kill α` — a contravariant residual in a killed
  context.  **That is a context obligation, i.e. real mathematics, not a wire.**

  §1–§3 remain as machine-checked facts about the views; they are *upper-bound*
  obstructions that would bite if a flipped head ever reached these views.
  See `reports/report-flip-land.md` §11 and §13.

  No `sorry`, no `axiom`, no `native_decide`.
-/
import BorrowCheck.BC.Proofs.Transitivity

namespace BorrowCheck.BC
namespace FlipFrontGap

variable {D : DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx}

/-! ## §1 — the two "already exist, just not wired" first-views fire ONLY on a `base`

Both are written as a five-way `cases g` in which **four** arms are `none`:
`subst`, `declSub`, `flip` and `both` (`ForgetBack.lean:1729`,
`MutLoanRight.lean:616`).  So "not wired" is not the only thing standing between
them and the wall — they cannot read it even when offered it. -/

/-- ✅ **`Gen.asForgetGateFirst?` declines a `flip` outright**, at depth one.
    ⚠ The flip-depth landing did **not** change this: it touched
    `asMutLoanF?`, `asShrLoanF?`, `asShrBorrowF?` and `asMutBorrowBlkF?` — all
    *body*/*segment* views — and no front-read view at all. -/
theorem asForgetGateFirst?_flip {p : Variance} {a b : Value}
    (g : Gen D Δ Γ p a b) : (Gen.flip g).asForgetGateFirst? = none := rfl

/-- ✅ …and so does `Gen.asMutLoanRightFirst?`. -/
theorem asMutLoanRightFirst?_flip {p : Variance} {a b : Value}
    (g : Gen D Δ Γ p a b) : (Gen.flip g).asMutLoanRightFirst? = none := rfl

/-- ✅✅ **The sharp statement: `asForgetGateFirst?` claims only a `Gen.base`.**
    Blind to `flip` *and* to both block constructors.  This is the one that
    matters: the **F1 wall** is all-flipped with **zero** `base` elements
    (`genchain cgate 600 4 4`: `ALL elements flipped: 65`,
    `all-base (Gen.base): 0`), so this view would claim none of *that*.
    ⚠ It does **not** follow that the head-gated covariant residue is flipped —
    measured flip-free; see the header's scope correction. -/
theorem asForgetGateFirst?_only_base {p : Variance} {a b : Value}
    (g : Gen D Δ Γ p a b) (h : g.asForgetGateFirst?.isSome = true) :
    ∃ hh : SubtypeVT D Δ Γ p a b, g = Gen.base hh := by
  cases g with
  | base hh => exact ⟨hh, rfl⟩
  | subst _ _ _ _ _ _ _ _ _ _ _ _ _ =>
      exact absurd h (by simp [Gen.asForgetGateFirst?])
  | declSub _ _ _ _ _ _ _ _ _ _ _ _ _ =>
      exact absurd h (by simp [Gen.asForgetGateFirst?])
  | flip _ => exact absurd h (by simp [Gen.asForgetGateFirst?])
  | both _ _ => exact absurd h (by simp [Gen.asForgetGateFirst?])

/-- ✅✅ …and the same for `asMutLoanRightFirst?`. -/
theorem asMutLoanRightFirst?_only_base {p : Variance} {a b : Value}
    (g : Gen D Δ Γ p a b) (h : g.asMutLoanRightFirst?.isSome = true) :
    ∃ hh : SubtypeVT D Δ Γ p a b, g = Gen.base hh := by
  cases g with
  | base hh => exact ⟨hh, rfl⟩
  | subst _ _ _ _ _ _ _ _ _ _ _ _ _ =>
      exact absurd h (by simp [Gen.asMutLoanRightFirst?])
  | declSub _ _ _ _ _ _ _ _ _ _ _ _ _ =>
      exact absurd h (by simp [Gen.asMutLoanRightFirst?])
  | flip _ => exact absurd h (by simp [Gen.asMutLoanRightFirst?])
  | both _ _ => exact absurd h (by simp [Gen.asMutLoanRightFirst?])

/-! ## §2 — normalisation cannot rescue them: `pushFlip?` does not clear a flip
       over a block

`Gen.pushFlip?` has exactly two firing arms — `.flip (.base h)` and
`.both (.base _) (.base _)` (`PushFlip.lean:104-125`).  A `flip` over a `subst`
or a `declSub` matches neither, so the wrapper **survives every normalisation
pass** and is still there when the front-read view looks.

⚠ This is the same fact the flip-depth deliverable's README cites as its own
motivation — and it is what makes §1 load-bearing rather than academic. -/

/-- ✅ **A `flip` over a `subst` block is not a `pushFlip?` redex.** -/
theorem pushFlip?_flip_subst {p : Variance} (T_d : TypeDecl) (σ : Value)
    (αs αs' : List (Option Lifetime)) (τs τs' : List Value)
    (hv : WfVariance D false p T_d σ)
    (hwf : σ.WellFormed D T_d.boundTyVarCtx) (har : σ.ArityOk D)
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
    (Gen.flip
      (Gen.subst T_d σ αs αs' τs τs' hv hwf har hα hτsh hok ps)).pushFlip?
      = none := rfl

/-! ## §3 — the contrast that makes the brief's OTHER route work

`Gen.asAdtField?` — the view `forgetBlockField` reads through — **is**
flip-transparent.  That is not read off by eye: it is in the Lean→Rust generated
fact table as `("Gen.asAdtField?", "Rec1")`, i.e. its `flip` clause recurses
(`reports/genchain-rs/src/lean_facts.rs`; regenerate with `make lean-rust`).

So the brief's mechanism paragraph is **right about `forgetBlockField`** and the
all-flipped wall is no obstacle *on that route*.  The asymmetry §1 records is
specific to the two first-views. -/

/-- ✅ A `frontStep` is a `Gen.base`, which is why the *contravariant* front walk
    never met this problem: it materialises before it reads.  ⚠ The covariant
    wall has no such step in front of it — that is the actual asymmetry. -/
theorem frontStep_is_base {p : Variance} {a b : Value} (g : Gen D Δ Γ p a b) :
    Gen.frontStep g = Gen.base g.denote.reverseVariance := rfl

end FlipFrontGap
end BorrowCheck.BC
