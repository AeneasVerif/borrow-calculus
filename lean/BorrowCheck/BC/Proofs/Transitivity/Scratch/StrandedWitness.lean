/-
  Scratch.StrandedWitness — towards a built witness for `NoStrandedIntro` /
  `NoStrandedElim` failing on `[introduction, block]`.

  ⚠ Status: **PARTIAL, and the partiality is precisely located.**  Of the three
  facts a witness needs, the two *view* facts are proved by `rfl` below; the
  `PairMoves` fact resists, for a reason recorded at the end.

  `GenChain.NoStrandedIntro (cons g (single h))` unfolds to

      (Gen.IsIntro g → Gen.IsIntro h ∨ Gen.PairMoves g h) ∧ True

  so it FAILS exactly when `g` is an introduction, `h` is not, and the pair does
  not move.  ⚠ `Gen.IsIntro` / `Gen.PairMoves` are written **unfolded** here so
  this module need not import `Scratch/GlobalCoverage.lean`; both are plain
  `def … : Prop`, so real arguments are accepted definitionally.

  Provenance: **[MC]** machine-checked, **[SRC]** read from source.
-/
import BorrowCheck.BC.Proofs.Transitivity.Scratch.BlockAdjacency
import BorrowCheck.BC.Proofs.Transitivity.NoDeclSub

namespace BorrowCheck.BC
namespace StrandedWitness

variable {D : DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx} {p : Variance}

section Block
variable (T_d : TypeDecl) (σ : Value) (αs αs' : List (Option Lifetime))
  (τs τs' : List Value) (hv : WfVariance D false p T_d σ)
  (hwf : σ.WellFormed D T_d.boundTyVarCtx) (har : σ.ArityOk D)
  (hα : ∀ l (hl : l < T_d.lifetimes.length),
    LftComp Γ (T_d.lifetimes[l]).variance (T_d.lftArg αs (T_d.lifetimes[l]).name)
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

/-- ⚠⚠ **A block is invisible to the mutable-loan introduction view.** **[MC]** -/
theorem block_asMutLoanSameLast_eq_none :
    (Gen.subst (D := D) (Δ := Δ) (Γ := Γ) (p := p)
      T_d σ αs αs' τs τs' hv hwf har hα hτsh hok ps).asMutLoanSameLast?
      = none := rfl

/-- ⚠⚠ **…and to the shared-loan introduction view.** **[MC]** -/
theorem block_asShrLoanRightLast_eq_none :
    (Gen.subst (D := D) (Δ := Δ) (Γ := Γ) (p := p)
      T_d σ αs αs' τs τs' hv hwf har hα hτsh hok ps).asShrLoanRightLast?
      = none := rfl

/-- ⚠⚠ **Therefore a block is NOT an introduction** — `Gen.IsIntro`, unfolded,
    is refuted outright.  This is the second of the three facts a stranding
    witness needs, and it holds for **every** block. **[MC]** -/
theorem block_not_isIntro :
    ¬ ((Gen.subst (D := D) (Δ := Δ) (Γ := Γ) (p := p)
          T_d σ αs αs' τs τs' hv hwf har hα hτsh hok ps).asMutLoanSameLast?.isSome
            = true ∨
        (Gen.subst (D := D) (Δ := Δ) (Γ := Γ) (p := p)
          T_d σ αs αs' τs τs' hv hwf har hα hτsh hok ps).asShrLoanRightLast?.isSome
            = true) := by
  rintro (h | h)
  · rw [block_asMutLoanSameLast_eq_none] at h; exact absurd h (by simp)
  · rw [block_asShrLoanRightLast_eq_none] at h; exact absurd h (by simp)

end Block

/-! ## ⚠ What is still missing, and exactly why

A witness needs three facts.  Two are above and hold for **every** block:

1. `Gen.IsIntro g` — a hypothesis, satisfied by any `mutLoanSame` /
   `shrLoanRight` base element;
2. ⚠ **`¬ Gen.IsIntro h` for `h` a block — `block_not_isIntro`, [MC], done;**
3. ⛔ **`¬ Gen.PairMoves g h` — NOT proved.**

**Why (3) resists.**  `Gen.pairStep?` and `Gen.pairContract?` do **not** reduce
to `none` on `(Gen.base x, Gen.subst …)`: `rfl` fails even after `cases` on the
variance wrapper of `x`.  ⚠ And `cases g` is unavailable — it reports

```
Dependent elimination failed: Failed to solve equation
  Value.substDecl T_d αs τs σ = Value.substDecl T_d✝ αs'✝ τs'✝ σ✝
```

⚠⚠ **because `Gen.subst`'s endpoints are *both* `σ.substDecl T_d …`**
(`SubtypeTGen.lean:155`).  So placing a block to the right of an introduction
**forces the introduction's right endpoint to be a `substDecl` value**, and that
index is what defeats dependent elimination.

⚠ **That constraint is itself a finding**: `[introduction, block]` is not a free
combination — the introduction must *end* at a substituted declared type.  Any
witness construction has to satisfy that, and any *repair* to the pair-step layer
has to be stated over it.
-/

/-! ## ⚠⚠ ITEM 1 SETTLED — the constraint IS satisfiable, two independent ways

The question was whether `σ.substDecl T_d αs τs` can *be* a `.mutLoan`, i.e.
whether an introduction can end where a block begins.

⛔ **It can.  `[introduction, block]` is NOT uninhabitable on this ground, and
`NoStrandedIntro` does NOT come for free.**

**[SRC]** `Value.substDecl` (`BC/Declarations.lean:206-228`) is structural
recursion on the *declared type* `σ`, and it is **head-preserving on every
constructor except `.var`**:

```
| .mutLoan α τ => .mutLoan (α.bind (T_d.lftArg αs)) (τ.substDecl T_d αs τs)
| .shrLoan α τ => .shrLoan (α.bind (T_d.lftArg αs)) (τ.substDecl T_d αs τs)
| .var a       => (T_d.tyArg τs a).getD (.var a)
```

So there are **two** routes to a loan-headed `substDecl`:

1. take `σ := .mutLoan α τ` — the head survives substitution verbatim;
2. take `σ := .var a` — a type variable substitutes to **anything at all**,
   including a loan, so even a declaration with no loan syntax in it can present
   one after instantiation.

⚠⚠⚠ **This is the categorical answer: *inhabitable*, not *uninhabitable*.  Step 2
therefore has a real target, and `NoStrandedIntro` must be earned rather than
inherited.**

⚠ Note also that route 2 defeats any argument of the form *"declaration `T_d`
contains no loans, therefore no block can meet an introduction"* — the loan can
arrive through `τs`. -/

section Satisfiable

variable (T_d : TypeDecl) (αs : List (Option Lifetime)) (τs : List Value)

/-- **`substDecl` preserves a mutable-loan head.** **[MC]** -/
theorem substDecl_mutLoan (α : Option Lifetime) (τ : Value) :
    Value.substDecl T_d αs τs (Value.mutLoan α τ)
      = .mutLoan (α.bind (T_d.lftArg αs)) (Value.substDecl T_d αs τs τ) := by
  simp [Value.substDecl]

/-- **…and a shared-loan head**, which is the other introduction family. **[MC]** -/
theorem substDecl_shrLoan (α : Option Lifetime) (τ : Value) :
    Value.substDecl T_d αs τs (Value.shrLoan α τ)
      = .shrLoan (α.bind (T_d.lftArg αs)) (Value.substDecl T_d αs τs τ) := by
  simp [Value.substDecl]

/-- **Route 2: a type variable substitutes to whatever `τs` supplies.** **[MC]** -/
theorem substDecl_var (a : String) :
    Value.substDecl T_d αs τs (Value.var a) = (T_d.tyArg τs a).getD (.var a) := by
  simp [Value.substDecl]

/-- ⚠⚠ **The block's left endpoint CAN be a mutable loan** — so an introduction
    ending in a `mutLoan` can be followed by a block. **[MC]** -/
theorem exists_substDecl_mutLoan (α : Option Lifetime) (τ : Value) :
    ∃ σ : Value, Value.substDecl T_d αs τs σ
      = .mutLoan (α.bind (T_d.lftArg αs)) (Value.substDecl T_d αs τs τ) :=
  ⟨.mutLoan α τ, substDecl_mutLoan T_d αs τs α τ⟩

/-- ⚠⚠ **…and a shared loan**, covering the `shrLoanRight` introduction. **[MC]** -/
theorem exists_substDecl_shrLoan (α : Option Lifetime) (τ : Value) :
    ∃ σ : Value, Value.substDecl T_d αs τs σ
      = .shrLoan (α.bind (T_d.lftArg αs)) (Value.substDecl T_d αs τs τ) :=
  ⟨.shrLoan α τ, substDecl_shrLoan T_d αs τs α τ⟩

end Satisfiable


end StrandedWitness
end BorrowCheck.BC

/-! ## Axiom audit — every declaration in this module -/

section AxiomAudit
open BorrowCheck.BC.StrandedWitness
#print axioms block_asMutLoanSameLast_eq_none
#print axioms block_asShrLoanRightLast_eq_none
#print axioms block_not_isIntro
#print axioms substDecl_mutLoan
#print axioms substDecl_shrLoan
#print axioms substDecl_var
#print axioms exists_substDecl_mutLoan
#print axioms exists_substDecl_shrLoan
end AxiomAudit
