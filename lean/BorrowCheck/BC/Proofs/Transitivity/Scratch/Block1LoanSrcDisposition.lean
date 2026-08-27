import BorrowCheck.BC.Proofs.Transitivity.Scratch.Block1HloanW6Refute
import BorrowCheck.BC.Proofs.Transitivity.Scratch.ForgetCoverage
import BorrowCheck.BC.Proofs.Transitivity.Scratch.Block1LoanCancelClosure

/-! # ⭐⭐ The element disposition at a loan source — and a PRODUCER for the W6 dichotomy

`GateFreeLoanDichotomyW6` (`Block1HloanW6.lean:177`) had **no producer**.  This
module supplies one, modulo a single named residue.

## §1 — the would-be W7 witness, and why it cannot exist

The natural attack on W6, after `Block1LoanCancelClosure` closed the family **by
head**, is to change the **tail**: find a block that sits between two mutable
loans but is *not* read as a structural loan step.  There is exactly one such
shape — a `Gen.subst` whose **declared** type is a bare type variable `X`
instantiated at a loan (`Gen.asMutLoanBlk?` reads the *declared* type and its
`| var _ => none` arm declines it).  §1 **builds that element** and then shows
`Gen.handOut?` fires on it: the shape is **normalised away**, so it never reaches
the dichotomy.

⇒ ⭐ `asMutLoanBlk?`'s declared-type read is **not** an instance of the
"head-read where a run-read is needed" defect that produced W4, W6 and row B.
On a `Normal` chain it is complete.

## §2 — the element disposition

With that settled the element analysis closes: at a `mutLoan` (resp. `shrLoan`)
source, a covariant `base`-or-`subst` element that is normal, not a reflexivity
and not a forget gate is **structural**, an **elimination**, or one of the
**three loan introductions** — and the three `SubtypeT` rules that would escape
(`bot`, `mutBorrowDeadRight`, `shrBorrowDeadRight`) are *exactly* the three
`SubtypeVT.asForgetGate?` reads.

## §3/§4 — the induction and the producer

The chain induction turns that into a ten-way disposition, and the producer
derives `GateFreeLoanDichotomyW6` from it.  The one residue is
`ReachableIsBaseOrSubst`. -/

namespace BorrowCheck.BC
namespace Block1HloanClose

/-- A one-type-variable declaration, no lifetimes. -/
def ReachVarDecl : TypeDecl where
  lifetimes := []
  typeVars := [⟨"X", .covariant⟩]
  constructors := []
  move := none
  forget := none
  «end» := []
  lifetimeConstraints := ∅

/-- The declared type is a **bare type variable**. -/
def ReachσVar' : Value := .var "X"

theorem ReachσVar'_subst :
    ReachσVar'.substDecl ReachVarDecl [] [ReachLoan] = ReachLoan := by
  simp [ReachσVar', ReachVarDecl, Value.substDecl, TypeDecl.tyArg]

theorem ReachσVar'_wfv :
    WfVariance ReachD false .covariant ReachVarDecl ReachσVar' :=
  WfVariance.var (i := 0) (by simp [ReachVarDecl]) rfl rfl
    (by simp [ReachVarDecl, LE.le, Variance.Le])

theorem ReachLoan_wf : ReachLoan.WellFormed ReachD ReachΔ := by
  simp [ReachLoan, ReachAtom, ReachLeaf]

theorem ReachVar_substWfOk :
    SubstWfOk ReachD ReachVarDecl ReachΔ [ReachLoan] [ReachLoan] :=
  ⟨ReachD_wf, rfl, rfl,
    by intro v hv; simp only [List.mem_singleton] at hv; subst hv; exact ReachLoan_wf,
    by intro v hv; simp only [List.mem_singleton] at hv; subst hv; exact ReachLoan_wf,
    rfl⟩

/-- ⭐ **The block over a bare type variable.**  It is a `Gen.subst` — hence a
block — but its **declared** type is `.var "X"`, not a `.mutLoan`, so
`Gen.asMutLoanBlk?` (and therefore `Gen.asMutLoanB?`) declines it even though
both of its endpoints *are* mutable loans. -/
noncomputable def ReachVarBlockRaw :
    Gen ReachD ReachΔ ReachΓ .covariant
      (ReachσVar'.substDecl ReachVarDecl [] [ReachLoan])
      (ReachσVar'.substDecl ReachVarDecl [] [ReachLoan]) :=
  Gen.subst (D := ReachD) (Δ := ReachΔ) (Γ := ReachΓ) (p := .covariant)
    ReachVarDecl ReachσVar' [] [] [ReachLoan] [ReachLoan]
    ReachσVar'_wfv
    (by simp [ReachσVar', ReachVarDecl, TypeDecl.boundTyVarCtx,
      TypeDecl.boundTypeVars])
    (by simp [ReachσVar', Value.ArityOk])
    (by intro l hl; simp [ReachVarDecl] at hl)
    (by
      intro j hj
      have hj0 : j = 0 := by
        simp only [ReachVarDecl, List.length_cons, List.length_nil] at hj
        omega
      subst hj0
      simpa [ReachVarDecl, TypeDecl.tyArg] using
        (SharedSubtypeV.refl_self (D := ReachD) (Δ := ReachΔ) (Γ := ReachΓ)
          (p := .covariant) (τ := ReachLoan)))
    ReachVar_substWfOk
    (by
      intro i hi
      have hi0 : i = 0 := by
        simp only [ReachVarDecl, List.length_cons, List.length_nil] at hi
        omega
      subst hi0
      simpa [ReachVarDecl, TypeDecl.tyArg, TypeDecl.tyVarName,
        TypeDecl.tyVarVariance] using
        (SubtypeVT.covariant
          (SubtypeT.refl (D := ReachD) (Δ := ReachΔ) (Γ := ReachΓ)
            (v₀ := ReachLoan) (τ := ReachLoan) rfl)))

noncomputable def ReachTyVarBlock :
    Gen ReachD ReachΔ ReachΓ .covariant ReachLoan ReachLoan :=
  (Gen.castParts ReachσVar'_subst ReachσVar'_subst ReachVarBlockRaw).1


section CastHelpers
variable {D : DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx} {p : Variance}
  {x x' y y' : Value}

theorem asMutLoanB_eq_none_of_castParts (hx : x = x') (hy : y = y')
    (g : Gen D Δ Γ p x y) (h : g.asMutLoanB? = none) :
    (Gen.castParts hx hy g).1.asMutLoanB? = none := by
  subst hx; subst hy; exact h

theorem asMutLoanDeadLeftFirst_eq_none_of_castParts (hx : x = x') (hy : y = y')
    (g : Gen D Δ Γ p x y) (h : g.asMutLoanDeadLeftFirst? = none) :
    (Gen.castParts hx hy g).1.asMutLoanDeadLeftFirst? = none := by
  subst hx; subst hy; exact h

theorem asShrLoanDeadLeftFirst_eq_none_of_castParts (hx : x = x') (hy : y = y')
    (g : Gen D Δ Γ p x y) (h : g.asShrLoanDeadLeftFirst? = none) :
    (Gen.castParts hx hy g).1.asShrLoanDeadLeftFirst? = none := by
  subst hx; subst hy; exact h

theorem isFlip_castParts (hx : x = x') (hy : y = y') (g : Gen D Δ Γ p x y) :
    Gen.IsFlip (Gen.castParts hx hy g).1 = Gen.IsFlip g := by
  subst hx; subst hy; rfl

theorem handOut_isSome_castParts (hx : x = x') (hy : y = y')
    (g : Gen D Δ Γ p x y) :
    (Gen.castParts hx hy g).1.handOut?.isSome = g.handOut?.isSome := by
  subst hx; subst hy; rfl

end CastHelpers

/-- ⭐ The var-block **is a block** and reads as **no structural mutable loan**,
even though both of its endpoints are mutable loans. -/
theorem ReachTyVarBlock_isBlock : Gen.IsBlock ReachTyVarBlock := by
  unfold ReachTyVarBlock; rw [isBlock_castParts]; exact trivial

theorem ReachTyVarBlock_asMutLoanB : ReachTyVarBlock.asMutLoanB? = none := by
  apply asMutLoanB_eq_none_of_castParts; rfl

theorem ReachTyVarBlock_asMutLoanDeadLeftFirst :
    ReachTyVarBlock.asMutLoanDeadLeftFirst? = none := by
  apply asMutLoanDeadLeftFirst_eq_none_of_castParts; rfl

/-- ⛔⛔ **…and it is NOT `Normal`.**  `Gen.handOut?` fires on exactly a `subst`
whose declared type is `.var`, `.lit` or `.bot` (`Step/Normalise.lean:207`), so
the one block shape that would defeat the run reader is normalised away before
the dichotomy ever sees it. -/
theorem ReachTyVarBlock_handOut_isSome :
    ReachTyVarBlock.handOut?.isSome = true := by
  unfold ReachTyVarBlock
  rw [handOut_isSome_castParts]
  rfl


/-! ## §2 — ⭐⭐ THE ELEMENT DISPOSITION AT A `mutLoan` SOURCE -/

/-- ⭐⭐ **The five-way disposition of a covariant chain element whose SOURCE is a
mutable loan.**

On a `Normal`, `NoRefl`, gate-free chain, an element out of a `&mut^α τ` is
necessarily one of

* a **structural** mutable-loan step (`asMutLoanB?` — comparisons *and* `subst`
  blocks over a `.mutLoan` declared type),
* the **dead-loan elimination** (`asMutLoanDeadLeftFirst?`),
* one of the **three loan introductions** (`asMutLoanSameLast?`,
  `asMutLoanRightLast?`, `asShrLoanRightLast?`).

⭐ The three `SubtypeT` rules that could otherwise escape — `bot`,
`mutBorrowDeadRight`, `shrBorrowDeadRight` — are **exactly** the three rules
`SubtypeVT.asForgetGate?` reads (`ForgetBack.lean:217`), so `¬ AnyGate` removes
them and nothing else.

⭐ And the one `subst` shape that would defeat the structural read — a block whose
*declared* type is a bare type variable — is **exactly** what `Gen.handOut?`
normalises away (`Step/Normalise.lean:207`), so `Normal` removes it and nothing
else.  ⇒ `Gen.asMutLoanBlk?`'s read of the **declared** type is not a
"head-read where a run-read is needed": on a normal chain it is complete. -/
theorem _root_.BorrowCheck.BC.Gen.mutLoanSrc_disposition {D : DeclCtx}
    {Δ : TyVarCtx} {Γ : LftCtx} {p : Variance} {a b : Value}
    (g : Gen D Δ Γ p a b) (hp : p = .covariant)
    {α : Option Lifetime} {τ : Value} (ha : a = .mutLoan α τ)
    (hbs : g.IsBaseOrSubst)
    (hho : g.handOut? = none) (hrefl : g.isRefl? = none)
    (hgate : g.asForgetGate? = none) :
    g.asMutLoanB?.isSome = true ∨ g.asMutLoanDeadLeftFirst?.isSome = true ∨
      g.asMutLoanSameLast?.isSome = true ∨
      g.asMutLoanRightLast?.isSome = true ∨
      g.asShrLoanRightLast?.isSome = true := by
  cases g with
  | base h =>
      subst hp
      subst ha
      cases h with
      | covariant h₀ =>
          cases h₀ with
          | refl he => exact absurd hrefl (by simp [Gen.isRefl?])
          | mutBorrow hv _ _ _ _ => exact absurd hv (by simp)
          | shrBorrow hv _ _ _ => exact absurd hv (by simp)
          | mutLoan hv hv' hle hc =>
              exact Or.inl (by
                simp [Gen.asMutLoanB?, Gen.asMutLoanF?, Gen.asMutLoanBlk?,
                  Gen.asMutLoan?, SubtypeVT.descMutLoan?])
          | shrLoan hv _ _ _ => exact absurd hv (by simp)
          | box hv _ _ => exact absurd hv (by simp)
          | tuple hv _ _ _ => exact absurd hv (by simp)
          | bot hv _ _ _ =>
              subst hv
              exact absurd hgate (by
                simp [Gen.asForgetGate?, SubtypeVT.asForgetGate?])
          | mutBorrowDeadRight _ _ _ _ _ =>
              exact absurd hgate (by simp [Gen.asForgetGate?,
                SubtypeVT.asForgetGate?])
          | shrBorrowDeadRight _ _ _ _ =>
              exact absurd hgate (by simp [Gen.asForgetGate?,
                SubtypeVT.asForgetGate?])
          | mutLoanDeadLeft hv hv' hd hc =>
              subst hv'
              injection hv with hα hτ
              subst hα
              subst hτ
              exact Or.inr (Or.inl (by
                simp [Gen.asMutLoanDeadLeftFirst?,
                  SubtypeVT.descMutLoanDeadLeft?]))
          | shrLoanDeadLeft hv _ _ _ => exact absurd hv (by simp)
          | mutLoanRight hv hv' hc hf =>
              subst hv
              subst hv'
              exact Or.inr (Or.inr (Or.inr (Or.inl (by
                simp [Gen.asMutLoanRightLast?, SubtypeVT.descMutLoanRight?]))))
          | mutLoanSame hv hv' hc =>
              subst hv
              subst hv'
              exact Or.inr (Or.inr (Or.inl (by
                simp [Gen.asMutLoanSameLast?, SubtypeVT.descMutLoanSame?])))
          | shrLoanRight hv hv' hc =>
              subst hv
              subst hv'
              exact Or.inr (Or.inr (Or.inr (Or.inr (by
                simp [Gen.asShrLoanRightLast?, SubtypeVT.descShrLoanRight?]))))
          | adt hv _ _ _ _ _ => exact absurd hv (by simp)
          | cons hv _ _ _ _ => exact absurd hv (by simp)
          | consAdt _ hv _ _ _ _ _ _ => exact absurd hv (by simp)
          | adtStruct _ hv _ _ _ _ _ _ => exact absurd hv (by simp)
  | subst T_d σ αs αs' τs τs' hv hwf har hα hτsh hok ps =>
      subst hp
      cases σ with
      | var x =>
          have hsome :
              (Gen.subst (D := D) (Δ := Δ) (Γ := Γ) (p := .covariant)
                T_d (Value.var x) αs αs' τs τs' hv hwf har hα hτsh hok
                ps).handOut?.isSome = true := rfl
          rw [hho] at hsome
          exact Bool.noConfusion hsome
      | mutLoan α₀ σ₀ =>
          exact Or.inl (by
            simp [Gen.asMutLoanB?, Gen.asMutLoanF?, Gen.asMutLoanBlk?])
      | lit _ => exact absurd ha (by simp [Value.substDecl])
      | tuple _ => exact absurd ha (by simp [Value.substDecl])
      | mutBorrow _ _ _ => exact absurd ha (by simp [Value.substDecl])
      | shrBorrow _ _ => exact absurd ha (by simp [Value.substDecl])
      | shrLoan _ _ => exact absurd ha (by simp [Value.substDecl])
      | box _ => exact absurd ha (by simp [Value.substDecl])
      | adt _ _ _ => exact absurd ha (by simp [Value.substDecl])
      | cons _ _ _ _ _ => exact absurd ha (by simp [Value.substDecl])
      | bot _ => exact absurd ha (by simp [Value.substDecl])
  | declSub _ _ _ _ _ _ _ _ _ _ _ _ _ => exact absurd hbs id
  | flip _ => exact absurd hbs id
  | both _ _ => exact absurd hbs id


/-- The **shared** mirror of `Gen.mutLoanSrc_disposition`. -/
theorem _root_.BorrowCheck.BC.Gen.shrLoanSrc_disposition {D : DeclCtx}
    {Δ : TyVarCtx} {Γ : LftCtx} {p : Variance} {a b : Value}
    (g : Gen D Δ Γ p a b) (hp : p = .covariant)
    {α : Option Lifetime} {τ : Value} (ha : a = .shrLoan α τ)
    (hbs : g.IsBaseOrSubst)
    (hho : g.handOut? = none) (hrefl : g.isRefl? = none)
    (hgate : g.asForgetGate? = none) :
    g.asShrLoanB?.isSome = true ∨ g.asShrLoanDeadLeftFirst?.isSome = true ∨
      g.asMutLoanSameLast?.isSome = true ∨
      g.asMutLoanRightLast?.isSome = true ∨
      g.asShrLoanRightLast?.isSome = true := by
  cases g with
  | base h =>
      subst hp
      subst ha
      cases h with
      | covariant h₀ =>
          cases h₀ with
          | refl he => exact absurd hrefl (by simp [Gen.isRefl?])
          | mutBorrow hv _ _ _ _ => exact absurd hv (by simp)
          | shrBorrow hv _ _ _ => exact absurd hv (by simp)
          | mutLoan hv _ _ _ => exact absurd hv (by simp)
          | shrLoan hv hv' hc =>
              exact Or.inl (by
                simp [Gen.asShrLoanB?, Gen.asShrLoanF?, Gen.asShrLoanBlk?,
                  Gen.asShrLoan?, SubtypeVT.descShrLoan?])
          | box hv _ _ => exact absurd hv (by simp)
          | tuple hv _ _ _ => exact absurd hv (by simp)
          | bot hv _ _ _ =>
              subst hv
              exact absurd hgate (by
                simp [Gen.asForgetGate?, SubtypeVT.asForgetGate?])
          | mutBorrowDeadRight _ _ _ _ _ =>
              exact absurd hgate (by simp [Gen.asForgetGate?,
                SubtypeVT.asForgetGate?])
          | shrBorrowDeadRight _ _ _ _ =>
              exact absurd hgate (by simp [Gen.asForgetGate?,
                SubtypeVT.asForgetGate?])
          | mutLoanDeadLeft hv _ _ _ => exact absurd hv (by simp)
          | shrLoanDeadLeft hv hv' hd hc =>
              subst hv'
              injection hv with hα hτ
              subst hα
              subst hτ
              exact Or.inr (Or.inl (by
                simp [Gen.asShrLoanDeadLeftFirst?,
                  SubtypeVT.descShrLoanDeadLeft?]))
          | mutLoanRight hv hv' hc hf =>
              subst hv
              subst hv'
              exact Or.inr (Or.inr (Or.inr (Or.inl (by
                simp [Gen.asMutLoanRightLast?, SubtypeVT.descMutLoanRight?]))))
          | mutLoanSame hv hv' hc =>
              subst hv
              subst hv'
              exact Or.inr (Or.inr (Or.inl (by
                simp [Gen.asMutLoanSameLast?, SubtypeVT.descMutLoanSame?])))
          | shrLoanRight hv hv' hc =>
              subst hv
              subst hv'
              exact Or.inr (Or.inr (Or.inr (Or.inr (by
                simp [Gen.asShrLoanRightLast?, SubtypeVT.descShrLoanRight?]))))
          | adt hv _ _ _ _ _ => exact absurd hv (by simp)
          | cons hv _ _ _ _ => exact absurd hv (by simp)
          | consAdt _ hv _ _ _ _ _ _ => exact absurd hv (by simp)
          | adtStruct _ hv _ _ _ _ _ _ => exact absurd hv (by simp)
  | subst T_d σ αs αs' τs τs' hv hwf har hα hτsh hok ps =>
      subst hp
      cases σ with
      | var x =>
          have hsome :
              (Gen.subst (D := D) (Δ := Δ) (Γ := Γ) (p := .covariant)
                T_d (Value.var x) αs αs' τs τs' hv hwf har hα hτsh hok
                ps).handOut?.isSome = true := rfl
          rw [hho] at hsome
          exact Bool.noConfusion hsome
      | shrLoan α₀ σ₀ =>
          exact Or.inl (by
            simp [Gen.asShrLoanB?, Gen.asShrLoanF?, Gen.asShrLoanBlk?])
      | lit _ => exact absurd ha (by simp [Value.substDecl])
      | tuple _ => exact absurd ha (by simp [Value.substDecl])
      | mutBorrow _ _ _ => exact absurd ha (by simp [Value.substDecl])
      | shrBorrow _ _ => exact absurd ha (by simp [Value.substDecl])
      | mutLoan _ _ => exact absurd ha (by simp [Value.substDecl])
      | box _ => exact absurd ha (by simp [Value.substDecl])
      | adt _ _ _ => exact absurd ha (by simp [Value.substDecl])
      | cons _ _ _ _ _ => exact absurd ha (by simp [Value.substDecl])
      | bot _ => exact absurd ha (by simp [Value.substDecl])
  | declSub _ _ _ _ _ _ _ _ _ _ _ _ _ => exact absurd hbs id
  | flip _ => exact absurd hbs id
  | both _ _ => exact absurd hbs id


/-! ## §3 — ⭐⭐ THE CHAIN INDUCTION -/

section Chain
variable {D : DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx}

/-- ⭐ **The ten-way disposition of a covariant chain whose SOURCE is a loan.**
Every disjunct but the two structural ones is already a `W6Escape` disjunct or a
terminal outcome of the dichotomy. -/
def _root_.BorrowCheck.BC.GenChain.LoanTailDisp {a b : Value}
    (c : GenChain D Δ Γ .covariant a b) : Prop :=
  c.asMutLoan?.isSome = true ∨ c.asShrLoan?.isSome = true ∨
    c.asMutLoanRight?.isSome = true ∨
    c.asMutLoanRunDeadLeft?.isSome = true ∨
    c.asShrLoanRunDeadLeft?.isSome = true ∨
    c.HasContractiblePair ∨ c.LastElemIsIntroP ∨
    Nonempty c.MutLoanSameInteriorData ∨
    Nonempty c.ShrLoanRightInteriorData ∨
    Nonempty c.LoanCancelInteriorData

/-- The source of a chain is a loan of one of the two families. -/
def LoanSrc (a : Value) : Prop :=
  (∃ α τ, a = Value.mutLoan α τ) ∨ (∃ α τ, a = Value.shrLoan α τ)

/-! ### small reader lemmas -/

theorem single_asMutLoan?_isSome {p : Variance} {a b : Value}
    (g : Gen D Δ Γ p a b) (h : g.asMutLoanB?.isSome = true) :
    (GenChain.single g).asMutLoan?.isSome = true := by
  cases hg : g.asMutLoanB? with
  | none => rw [hg] at h; exact absurd h (by simp)
  | some w => simp only [GenChain.asMutLoan?, hg, Option.isSome_some]

theorem single_asShrLoan?_isSome {p : Variance} {a b : Value}
    (g : Gen D Δ Γ p a b) (h : g.asShrLoanB?.isSome = true) :
    (GenChain.single g).asShrLoan?.isSome = true := by
  cases hg : g.asShrLoanB? with
  | none => rw [hg] at h; exact absurd h (by simp)
  | some w => simp only [GenChain.asShrLoan?, hg, Option.isSome_some]

theorem cons_asMutLoan?_isSome {p : Variance} {a m b : Value}
    (g : Gen D Δ Γ p a m) (t : GenChain D Δ Γ p m b)
    (hg : g.asMutLoanB?.isSome = true) (ht : t.asMutLoan?.isSome = true) :
    (GenChain.cons g t).asMutLoan?.isSome = true := by
  cases hw : g.asMutLoanB? with
  | none => rw [hw] at hg; exact absurd hg (by simp)
  | some w =>
      cases hv : t.asMutLoan? with
      | none => rw [hv] at ht; exact absurd ht (by simp)
      | some v => simp only [GenChain.asMutLoan?, hw, hv, Option.isSome_some]

theorem cons_asShrLoan?_isSome {p : Variance} {a m b : Value}
    (g : Gen D Δ Γ p a m) (t : GenChain D Δ Γ p m b)
    (hg : g.asShrLoanB?.isSome = true) (ht : t.asShrLoan?.isSome = true) :
    (GenChain.cons g t).asShrLoan?.isSome = true := by
  cases hw : g.asShrLoanB? with
  | none => rw [hw] at hg; exact absurd hg (by simp)
  | some w =>
      cases hv : t.asShrLoan? with
      | none => rw [hv] at ht; exact absurd ht (by simp)
      | some v => simp only [GenChain.asShrLoan?, hw, hv, Option.isSome_some]

theorem single_runDeadLeft_of_elim {p : Variance} {a b : Value}
    (g : Gen D Δ Γ p a b) (h : g.asMutLoanDeadLeftFirst?.isSome = true) :
    (GenChain.single g).asMutLoanRunDeadLeft?.isSome = true := by
  cases hg : g.asMutLoanDeadLeftFirst? with
  | none => rw [hg] at h; exact absurd h (by simp)
  | some w =>
      simp only [GenChain.asMutLoanRunDeadLeft?, hg, Option.isSome_some]

theorem cons_runDeadLeft_of_elim {p : Variance} {a m b : Value}
    (g : Gen D Δ Γ p a m) (t : GenChain D Δ Γ p m b)
    (h : g.asMutLoanDeadLeftFirst?.isSome = true) :
    (GenChain.cons g t).asMutLoanRunDeadLeft?.isSome = true := by
  cases hg : g.asMutLoanDeadLeftFirst? with
  | none => rw [hg] at h; exact absurd h (by simp)
  | some w =>
      simp only [GenChain.asMutLoanRunDeadLeft?, hg, Option.isSome_some]

theorem single_shrRunDeadLeft_of_elim {p : Variance} {a b : Value}
    (g : Gen D Δ Γ p a b) (h : g.asShrLoanDeadLeftFirst?.isSome = true) :
    (GenChain.single g).asShrLoanRunDeadLeft?.isSome = true := by
  cases hg : g.asShrLoanDeadLeftFirst? with
  | none => rw [hg] at h; exact absurd h (by simp)
  | some w =>
      simp only [GenChain.asShrLoanRunDeadLeft?, hg, Option.isSome_some]

theorem cons_shrRunDeadLeft_of_elim {p : Variance} {a m b : Value}
    (g : Gen D Δ Γ p a m) (t : GenChain D Δ Γ p m b)
    (h : g.asShrLoanDeadLeftFirst?.isSome = true) :
    (GenChain.cons g t).asShrLoanRunDeadLeft?.isSome = true := by
  cases hg : g.asShrLoanDeadLeftFirst? with
  | none => rw [hg] at h; exact absurd h (by simp)
  | some w =>
      simp only [GenChain.asShrLoanRunDeadLeft?, hg, Option.isSome_some]

/-- A contractible pair in the tail is a contractible pair in the whole chain. -/
theorem hasContractiblePair_cons {p : Variance} {a m b : Value}
    (g : Gen D Δ Γ p a m) (t : GenChain D Δ Γ p m b)
    (h : t.HasContractiblePair) : (GenChain.cons g t).HasContractiblePair := by
  cases t with
  | single _ => exact absurd h (by simp [GenChain.HasContractiblePair])
  | cons h₁ t₁ => exact Or.inr (Or.inr h)

/-- The midpoint after a structural mutable-loan step is a mutable loan. -/
theorem mid_mutLoan_of_asMutLoanB {p : Variance} {a m : Value}
    (g : Gen D Δ Γ p a m) (h : g.asMutLoanB?.isSome = true) :
    ∃ α τ, m = Value.mutLoan α τ :=
  ⟨_, _, (g.asMutLoanB?.get h).2.2.2.2.2.1.down⟩

theorem mid_shrLoan_of_asShrLoanB {p : Variance} {a m : Value}
    (g : Gen D Δ Γ p a m) (h : g.asShrLoanB?.isSome = true) :
    ∃ α τ, m = Value.shrLoan α τ :=
  ⟨_, _, (g.asShrLoanB?.get h).2.2.2.2.2.1.down⟩

theorem mid_mutLoan_of_asMutLoanSameLast {p : Variance} {a m : Value}
    (g : Gen D Δ Γ p a m) (h : g.asMutLoanSameLast?.isSome = true) :
    ∃ α τ, m = Value.mutLoan α τ :=
  ⟨_, _, (g.asMutLoanSameLast?.get h).2.2.2.1.down⟩

theorem mid_mutLoan_of_asMutLoanRightLast {p : Variance} {a m : Value}
    (g : Gen D Δ Γ p a m) (h : g.asMutLoanRightLast?.isSome = true) :
    ∃ α τ, m = Value.mutLoan α τ :=
  ⟨_, _, (g.asMutLoanRightLast?.get h).2.2.2.1.down⟩

theorem mid_shrLoan_of_asShrLoanRightLast {p : Variance} {a m : Value}
    (g : Gen D Δ Γ p a m) (h : g.asShrLoanRightLast?.isSome = true) :
    ∃ α τ, m = Value.shrLoan α τ :=
  ⟨_, _, (g.asShrLoanRightLast?.get h).2.2.2.1.down⟩


/-! ### the ten injections -/

section Inj
variable {a b : Value} {c : GenChain D Δ Γ .covariant a b}

theorem ltd_mutLoan (h : c.asMutLoan?.isSome = true) : c.LoanTailDisp := Or.inl h
theorem ltd_shrLoan (h : c.asShrLoan?.isSome = true) : c.LoanTailDisp :=
  Or.inr (Or.inl h)
theorem ltd_mutRight (h : c.asMutLoanRight?.isSome = true) : c.LoanTailDisp :=
  Or.inr (Or.inr (Or.inl h))
theorem ltd_mutRun (h : c.asMutLoanRunDeadLeft?.isSome = true) : c.LoanTailDisp :=
  Or.inr (Or.inr (Or.inr (Or.inl h)))
theorem ltd_shrRun (h : c.asShrLoanRunDeadLeft?.isSome = true) : c.LoanTailDisp :=
  Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h))))
theorem ltd_pair (h : c.HasContractiblePair) : c.LoanTailDisp :=
  Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h)))))
theorem ltd_last (h : c.LastElemIsIntroP) : c.LoanTailDisp :=
  Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h))))))
theorem ltd_mutData (h : Nonempty c.MutLoanSameInteriorData) : c.LoanTailDisp :=
  Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h)))))))
theorem ltd_shrData (h : Nonempty c.ShrLoanRightInteriorData) : c.LoanTailDisp :=
  Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h))))))))
theorem ltd_cancel (h : Nonempty c.LoanCancelInteriorData) : c.LoanTailDisp :=
  Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr h))))))))

end Inj

theorem src_of_asMutLoan? {a b : Value} (c : GenChain D Δ Γ .covariant a b)
    (h : c.asMutLoan?.isSome = true) : ∃ α τ, a = Value.mutLoan α τ :=
  ⟨_, _, (c.asMutLoan?.get h).2.2.2.2.1.down⟩

theorem src_of_asShrLoan? {a b : Value} (c : GenChain D Δ Γ .covariant a b)
    (h : c.asShrLoan?.isSome = true) : ∃ α τ, a = Value.shrLoan α τ :=
  ⟨_, _, (c.asShrLoan?.get h).2.2.2.2.1.down⟩

/-- ⭐ **Row 3 of `GenChain.asMutLoanRight?`, positively.**  At `covariant`
`Gen.mutLoanRightShift?` never declines, so a gated introduction followed by a
structural mutable-loan run IS read by the chain view. -/
theorem cons_asMutLoanRight?_isSome_of_head {a m b : Value}
    (g : Gen D Δ Γ .covariant a m) (t : GenChain D Δ Γ .covariant m b)
    (hg : g.asMutLoanRightLast?.isSome = true)
    (ht : t.asMutLoan?.isSome = true) :
    (GenChain.cons g t).asMutLoanRight?.isSome = true := by
  cases hr : t.asMutLoanRight? with
  | some w => simp only [GenChain.asMutLoanRight?, hr, Option.isSome_some]
  | none =>
      cases hwg : g.asMutLoanRightLast? with
      | none => rw [hwg] at hg; exact absurd hg (by simp)
      | some wg =>
          cases hwt : t.asMutLoan? with
          | none => rw [hwt] at ht; exact absurd ht (by simp)
          | some wt =>
              simp only [GenChain.asMutLoanRight?, hr, hwg, hwt]
              rfl

/-- ⭐ The gate-free premise, elementwise. -/
theorem gate_none_of_not_anyGate_head {p : Variance} {a m b : Value}
    {g : Gen D Δ Γ p a m} {t : GenChain D Δ Γ p m b}
    (h : ¬ (GenChain.cons g t).AnyGate) : g.asForgetGate? = none := by
  cases hh : g.asForgetGate? with
  | none => rfl
  | some w => exact absurd (Or.inl (by rw [hh]; rfl)) h

theorem gate_none_of_not_anyGate_single {p : Variance} {a b : Value}
    {g : Gen D Δ Γ p a b} (h : ¬ (GenChain.single g).AnyGate) :
    g.asForgetGate? = none := by
  cases hh : g.asForgetGate? with
  | none => rfl
  | some w => exact absurd (show (GenChain.single g).AnyGate by
      simp only [GenChain.AnyGate, hh, Option.isSome_some]) h


/-- ⭐ **The six disjuncts that lift through a `cons` unconditionally.**  The four
that do not are exactly the two structural reads and the two run reads: those
need to know what the head element is. -/
theorem ltd_lift_common {a m b : Value} (g : Gen D Δ Γ .covariant a m)
    (t : GenChain D Δ Γ .covariant m b) (h : t.LoanTailDisp)
    (hmut : t.asMutLoan?.isSome = true → (GenChain.cons g t).LoanTailDisp)
    (hshr : t.asShrLoan?.isSome = true → (GenChain.cons g t).LoanTailDisp)
    (hmrun : t.asMutLoanRunDeadLeft?.isSome = true →
      (GenChain.cons g t).LoanTailDisp)
    (hsrun : t.asShrLoanRunDeadLeft?.isSome = true →
      (GenChain.cons g t).LoanTailDisp) :
    (GenChain.cons g t).LoanTailDisp := by
  rcases h with h | h | h | h | h | h | h | h | h | h
  case inl => exact hmut h
  case inr.inl => exact hshr h
  case inr.inr.inl =>
    exact ltd_mutRight (GenChain.asMutLoanRight?_isSome_cons g t h)
  case inr.inr.inr.inl => exact hmrun h
  case inr.inr.inr.inr.inl => exact hsrun h
  case inr.inr.inr.inr.inr.inl =>
    exact ltd_pair (hasContractiblePair_cons g t h)
  case inr.inr.inr.inr.inr.inr.inl => exact ltd_last h
  case inr.inr.inr.inr.inr.inr.inr.inl =>
    rcases h with ⟨d⟩
    exact ltd_mutData ⟨{ split := Block1HloanW5.mutSplit_cons g d.split
                         right_read := d.right_read }⟩
  case inr.inr.inr.inr.inr.inr.inr.inr.inl =>
    rcases h with ⟨d⟩
    exact ltd_shrData ⟨{ split := Block1HloanW5.shrSplit_cons g d.split
                         right_read := d.right_read }⟩
  case inr.inr.inr.inr.inr.inr.inr.inr.inr =>
    rcases h with ⟨d⟩
    cases d with
    | mutable d =>
        exact ltd_cancel ⟨.mutable
          { split := Block1HloanW5.mutSplit_cons g d.split
            right_read := d.right_read }⟩
    | shared d =>
        exact ltd_cancel ⟨.shared
          { split := Block1HloanW5.shrSplit_cons g d.split
            right_read := d.right_read }⟩
    | mutRight d =>
        exact ltd_cancel ⟨.mutRight
          { split := Block1HloanW6.mutRightSplit_cons g d.split
            right_read := d.right_read
            dead := d.dead }⟩

/-- ⭐⭐ **THE CHAIN INDUCTION.**  A covariant chain whose SOURCE is a loan, on a
`Normal`, `NoRefl`, gate-free, `declSub`/`flip`/`both`-free fragment, always
lands in one of the ten dispositions.

The proof is `Gen.mutLoanSrc_disposition` / `Gen.shrLoanSrc_disposition` at the
head plus the induction hypothesis at the tail: a **structural** head keeps the
tail's read, an **elimination** head fires the run read outright, and an
**introduction** head turns every tail read into an interior split with the
one-element prefix. -/
theorem GenChain.loanTailDisp :
    {a b : Value} → (c : GenChain D Δ Γ .covariant a b) → LoanSrc a →
    c.AllUses GenKinds.baseOrSubst → c.Normal → c.NoRefl → ¬ c.AnyGate →
    c.LoanTailDisp
  | _, _, .single g, hsrc, hu, hn, hnr, hga => by
      have hbs := Coverage.Gen.isBaseOrSubst_of_uses g hu
      have hgate := gate_none_of_not_anyGate_single hga
      rcases hsrc with ⟨α, τ, rfl⟩ | ⟨α, τ, rfl⟩
      case inl =>
        rcases Gen.mutLoanSrc_disposition g rfl rfl hbs hn hnr hgate with
          h | h | h | h | h
        case inl => exact ltd_mutLoan (single_asMutLoan?_isSome g h)
        case inr.inl => exact ltd_mutRun (single_runDeadLeft_of_elim g h)
        case inr.inr.inl => exact ltd_last (Or.inl (Or.inl h))
        case inr.inr.inr.inl => exact ltd_last (Or.inr h)
        case inr.inr.inr.inr => exact ltd_last (Or.inl (Or.inr h))
      case inr =>
        rcases Gen.shrLoanSrc_disposition g rfl rfl hbs hn hnr hgate with
          h | h | h | h | h
        case inl => exact ltd_shrLoan (single_asShrLoan?_isSome g h)
        case inr.inl => exact ltd_shrRun (single_shrRunDeadLeft_of_elim g h)
        case inr.inr.inl => exact ltd_last (Or.inl (Or.inl h))
        case inr.inr.inr.inl => exact ltd_last (Or.inr h)
        case inr.inr.inr.inr => exact ltd_last (Or.inl (Or.inr h))
  | _, _, @GenChain.cons _ _ _ _ _ m _ g t, hsrc, hu, hn, hnr, hga => by
      have hbs := Coverage.Gen.isBaseOrSubst_of_uses g hu.1
      have hgate := gate_none_of_not_anyGate_head hga
      have hgat : ¬ t.AnyGate := fun h => hga (Or.inr h)
      -- the three ways a head can serve, given the tail's disposition
      have serveIntroM : ∀ (hL : Block1LoanCancelClosure.GenChain.LoanIntroEndReads (GenChain.single g)),
          (∃ β σ, m = Value.mutLoan β σ) → (GenChain.cons g t).LoanTailDisp := by
        intro hL hm
        have ih := GenChain.loanTailDisp t (Or.inl hm) hu.2 hn.2 hnr.2 hgat
        refine ltd_lift_common g t ih ?_ ?_ ?_ ?_
        · intro h1
          rcases hL with hms | hsr | hmr
          case inl =>
            exact ltd_mutData ⟨{
              split :=
                { mid := m
                  left := GenChain.single g
                  right := t
                  whole := rfl
                  left_read := hms }
              right_read := h1 }⟩
          case inr.inl =>
            exact absurd hm (fun hmm => Block1LoanCancelClosure.not_mutLoan_and_shrLoan
              hmm (Block1LoanCancelClosure.mid_shrLoan_of_asShrLoanRight?
                (GenChain.single g) hsr))
          case inr.inr =>
            exact ltd_mutRight (cons_asMutLoanRight?_isSome_of_head g t
              ((Block1LoanCancelClosure.single_asMutLoanRight?_isSome_iff g).mp hmr)
              h1)
        · intro h1
          exact absurd hm (fun hmm =>
            Block1LoanCancelClosure.not_mutLoan_and_shrLoan hmm
              (src_of_asShrLoan? t h1))
        · intro h1
          exact ltd_cancel (Block1LoanCancelClosure.nonempty_loanCancelInteriorData_of_reads
            (GenChain.single g) t hL (Or.inl h1))
        · intro h1
          exact absurd hm (fun hmm =>
            Block1LoanCancelClosure.not_mutLoan_and_shrLoan hmm
              (Block1LoanCancelClosure.mid_shrLoan_of_asShrLoanRunDeadLeft? t h1))
      have serveIntroS : ∀ (hL : Block1LoanCancelClosure.GenChain.LoanIntroEndReads (GenChain.single g)),
          (∃ β σ, m = Value.shrLoan β σ) → (GenChain.cons g t).LoanTailDisp := by
        intro hL hm
        have ih := GenChain.loanTailDisp t (Or.inr hm) hu.2 hn.2 hnr.2 hgat
        refine ltd_lift_common g t ih ?_ ?_ ?_ ?_
        · intro h1
          exact absurd (src_of_asMutLoan? t h1) (fun hmm =>
            Block1LoanCancelClosure.not_mutLoan_and_shrLoan hmm hm)
        · intro h1
          rcases hL with hms | hsr | hmr
          case inl =>
            exact absurd (Block1LoanCancelClosure.mid_mutLoan_of_asMutLoanSame?
              (GenChain.single g) hms) (fun hmm =>
                Block1LoanCancelClosure.not_mutLoan_and_shrLoan hmm hm)
          case inr.inl =>
            exact ltd_shrData ⟨{
              split :=
                { mid := m
                  left := GenChain.single g
                  right := t
                  whole := rfl
                  left_read := hsr }
              right_read := h1 }⟩
          case inr.inr =>
            exact absurd (Block1LoanCancelClosure.mid_mutLoan_of_asMutLoanRight?
              (GenChain.single g) hmr) (fun hmm =>
                Block1LoanCancelClosure.not_mutLoan_and_shrLoan hmm hm)
        · intro h1
          exact absurd (Block1LoanCancelClosure.mid_mutLoan_of_asMutLoanRunDeadLeft? t h1)
            (fun hmm => Block1LoanCancelClosure.not_mutLoan_and_shrLoan hmm hm)
        · intro h1
          exact ltd_cancel (Block1LoanCancelClosure.nonempty_loanCancelInteriorData_of_reads
            (GenChain.single g) t hL (Or.inr h1))
      rcases hsrc with ⟨α, τ, rfl⟩ | ⟨α, τ, rfl⟩
      case inl =>
        rcases Gen.mutLoanSrc_disposition g rfl rfl hbs hn.1 hnr.1 hgate with
          h | h | h | h | h
        case inl =>
          have hm := mid_mutLoan_of_asMutLoanB g h
          have ih := GenChain.loanTailDisp t (Or.inl hm) hu.2 hn.2 hnr.2 hgat
          refine ltd_lift_common g t ih ?_ ?_ ?_ ?_
          · intro h1; exact ltd_mutLoan (cons_asMutLoan?_isSome g t h h1)
          · intro h1
            exact absurd hm (fun hmm =>
              Block1LoanCancelClosure.not_mutLoan_and_shrLoan hmm
                (src_of_asShrLoan? t h1))
          · intro h1
            exact ltd_mutRun (GenChain.asMutLoanRunDeadLeft?_isSome_cons g t h h1)
          · intro h1
            exact absurd hm (fun hmm =>
              Block1LoanCancelClosure.not_mutLoan_and_shrLoan hmm
                (Block1LoanCancelClosure.mid_shrLoan_of_asShrLoanRunDeadLeft? t h1))
        case inr.inl => exact ltd_mutRun (cons_runDeadLeft_of_elim g t h)
        case inr.inr.inl =>
          exact serveIntroM
            ((Block1LoanCancelClosure.loanIntroEndReads_single_iff g).mpr
              (Or.inl (Or.inl h)))
            (mid_mutLoan_of_asMutLoanSameLast g h)
        case inr.inr.inr.inl =>
          exact serveIntroM
            ((Block1LoanCancelClosure.loanIntroEndReads_single_iff g).mpr (Or.inr h))
            (mid_mutLoan_of_asMutLoanRightLast g h)
        case inr.inr.inr.inr =>
          exact serveIntroS
            ((Block1LoanCancelClosure.loanIntroEndReads_single_iff g).mpr
              (Or.inl (Or.inr h)))
            (mid_shrLoan_of_asShrLoanRightLast g h)
      case inr =>
        rcases Gen.shrLoanSrc_disposition g rfl rfl hbs hn.1 hnr.1 hgate with
          h | h | h | h | h
        case inl =>
          have hm := mid_shrLoan_of_asShrLoanB g h
          have ih := GenChain.loanTailDisp t (Or.inr hm) hu.2 hn.2 hnr.2 hgat
          refine ltd_lift_common g t ih ?_ ?_ ?_ ?_
          · intro h1
            exact absurd (src_of_asMutLoan? t h1) (fun hmm =>
              Block1LoanCancelClosure.not_mutLoan_and_shrLoan hmm hm)
          · intro h1; exact ltd_shrLoan (cons_asShrLoan?_isSome g t h h1)
          · intro h1
            exact absurd
              (Block1LoanCancelClosure.mid_mutLoan_of_asMutLoanRunDeadLeft? t h1)
              (fun hmm => Block1LoanCancelClosure.not_mutLoan_and_shrLoan hmm hm)
          · intro h1
            exact ltd_shrRun (GenChain.asShrLoanRunDeadLeft?_isSome_cons g t h h1)
        case inr.inl => exact ltd_shrRun (cons_shrRunDeadLeft_of_elim g t h)
        case inr.inr.inl =>
          exact serveIntroM
            ((Block1LoanCancelClosure.loanIntroEndReads_single_iff g).mpr
              (Or.inl (Or.inl h)))
            (mid_mutLoan_of_asMutLoanSameLast g h)
        case inr.inr.inr.inl =>
          exact serveIntroM
            ((Block1LoanCancelClosure.loanIntroEndReads_single_iff g).mpr (Or.inr h))
            (mid_mutLoan_of_asMutLoanRightLast g h)
        case inr.inr.inr.inr =>
          exact serveIntroS
            ((Block1LoanCancelClosure.loanIntroEndReads_single_iff g).mpr
              (Or.inl (Or.inr h)))
            (mid_shrLoan_of_asShrLoanRightLast g h)

end Chain


/-! ## §4 — ⭐⭐ THE PRODUCER

`GateFreeLoanDichotomyW6` on the `base`-or-`subst` fragment, with **one** named
residue left over. -/

section Producer
variable {D : DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx}

/-- The dichotomy's conclusion. -/
abbrev W6Conc {a b : Value} (c : GenChain D Δ Γ .covariant a b) : Prop :=
  c.HasContractiblePair ∨ c.LastElemIsIntroP ∨ Block1HloanW6.W6Escape c

/-- ⭐ **The seven head-independent disjuncts.**  Only the two structural reads
need to know which of the three introductions the head is. -/
theorem w6Conc_of_tailDisp {a m b : Value} (g : Gen D Δ Γ .covariant a m)
    (t : GenChain D Δ Γ .covariant m b)
    (hhead : (GenChain.cons g t).HeadIsLoanIntroP) (ih : t.LoanTailDisp)
    (hmut : t.asMutLoan?.isSome = true → W6Conc (GenChain.cons g t))
    (hshr : t.asShrLoan?.isSome = true → W6Conc (GenChain.cons g t)) :
    W6Conc (GenChain.cons g t) := by
  rcases ih with h | h | h | h | h | h | h | h | h | h
  case inl => exact hmut h
  case inr.inl => exact hshr h
  case inr.inr.inl =>
    exact Or.inr (Or.inr (Or.inr (Or.inl
      (GenChain.asMutLoanRight?_isSome_cons g t h))))
  case inr.inr.inr.inl =>
    exact Or.inr (Or.inr
      (Block1LoanCancelClosure.w6Escape_of_headIntro_of_runTail g t hhead
        (Or.inl h)))
  case inr.inr.inr.inr.inl =>
    exact Or.inr (Or.inr
      (Block1LoanCancelClosure.w6Escape_of_headIntro_of_runTail g t hhead
        (Or.inr h)))
  case inr.inr.inr.inr.inr.inl =>
    exact Or.inl (hasContractiblePair_cons g t h)
  case inr.inr.inr.inr.inr.inr.inl => exact Or.inr (Or.inl h)
  case inr.inr.inr.inr.inr.inr.inr.inl =>
    rcases h with ⟨d⟩
    exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl
      ⟨{ split := Block1HloanW5.mutSplit_cons g d.split
         right_read := d.right_read }⟩))))
  case inr.inr.inr.inr.inr.inr.inr.inr.inl =>
    rcases h with ⟨d⟩
    exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl
      ⟨{ split := Block1HloanW5.shrSplit_cons g d.split
         right_read := d.right_read }⟩)))))
  case inr.inr.inr.inr.inr.inr.inr.inr.inr =>
    rcases h with ⟨d⟩
    cases d with
    | mutable d =>
        exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr
          ⟨.mutable { split := Block1HloanW5.mutSplit_cons g d.split
                      right_read := d.right_read }⟩)))))
    | shared d =>
        exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr
          ⟨.shared { split := Block1HloanW5.shrSplit_cons g d.split
                     right_read := d.right_read }⟩)))))
    | mutRight d =>
        exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr
          ⟨.mutRight { split := Block1HloanW6.mutRightSplit_cons g d.split
                       right_read := d.right_read
                       dead := d.dead }⟩)))))

/-- ⭐⭐⭐ **THE DICHOTOMY, ON THE `base`-OR-`subst` FRAGMENT.**  This is
`GateFreeLoanDichotomyW6` with `c.Reachable` replaced by the strictly weaker
`c.AllUses GenKinds.baseOrSubst`. -/
theorem gateFreeLoanDichotomyW6_of_fragment :
    ∀ {a b : Value} (c : GenChain D Δ Γ .covariant a b),
      c.AllUses GenKinds.baseOrSubst → c.Normal → ¬ c.AnyGate → c.NoRefl →
      c.HeadIsLoanIntroP → W6Conc c := by
  intro a b c hu hn hg hnr hhead
  cases c with
  | single g => exact Or.inr (Or.inl hhead)
  | cons g t =>
      have hgat : ¬ t.AnyGate := fun h => hg (Or.inr h)
      rcases Block1LoanCancelClosure.loanIntroEndReads_of_headIsLoanIntroP g t
        hhead with hms | hsr | hmr
      case inl =>
        have hm := Block1LoanCancelClosure.mid_mutLoan_of_asMutLoanSame?
          (GenChain.single g) hms
        refine w6Conc_of_tailDisp g t hhead
          (GenChain.loanTailDisp t (Or.inl hm) hu.2 hn.2 hnr.2 hgat) ?_ ?_
        · intro h1
          exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl
            ⟨{ split := { mid := _, left := GenChain.single g, right := t,
                          whole := rfl, left_read := hms }
               right_read := h1 }⟩))))
        · intro h1
          exact absurd hm (fun hmm =>
            Block1LoanCancelClosure.not_mutLoan_and_shrLoan hmm
              (src_of_asShrLoan? t h1))
      case inr.inl =>
        have hm := Block1LoanCancelClosure.mid_shrLoan_of_asShrLoanRight?
          (GenChain.single g) hsr
        refine w6Conc_of_tailDisp g t hhead
          (GenChain.loanTailDisp t (Or.inr hm) hu.2 hn.2 hnr.2 hgat) ?_ ?_
        · intro h1
          exact absurd (src_of_asMutLoan? t h1) (fun hmm =>
            Block1LoanCancelClosure.not_mutLoan_and_shrLoan hmm hm)
        · intro h1
          exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl
            ⟨{ split := { mid := _, left := GenChain.single g, right := t,
                          whole := rfl, left_read := hsr }
               right_read := h1 }⟩)))))
      case inr.inr =>
        have hm := Block1LoanCancelClosure.mid_mutLoan_of_asMutLoanRight?
          (GenChain.single g) hmr
        refine w6Conc_of_tailDisp g t hhead
          (GenChain.loanTailDisp t (Or.inl hm) hu.2 hn.2 hnr.2 hgat) ?_ ?_
        · intro h1
          exact Or.inr (Or.inr (Or.inr (Or.inl
            (cons_asMutLoanRight?_isSome_of_head g t
              ((Block1LoanCancelClosure.single_asMutLoanRight?_isSome_iff g).mp
                hmr) h1))))
        · intro h1
          exact absurd hm (fun hmm =>
            Block1LoanCancelClosure.not_mutLoan_and_shrLoan hmm
              (src_of_asShrLoan? t h1))

/-- ⛔ **THE ONE REMAINING RESIDUE**: a reachable, normal, reflexivity-free
covariant chain holds no `Gen.declSub`, no `Gen.flip` and no `Gen.both`.

⭐ The `declSub` third is already a theorem
(`Coverage.reachable_allUses_noDeclSub_uncond`); what is *not* proved is the
`flip`/`both` two-thirds. -/
def ReachableIsBaseOrSubst : Prop :=
  ∀ {D : DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx} {a b : Value}
    (c : GenChain D Δ Γ .covariant a b),
    c.Reachable → c.Normal → c.NoRefl → c.AllUses GenKinds.baseOrSubst

/-- ⭐⭐⭐ **`GateFreeLoanDichotomyW6` HAS A PRODUCER** — modulo
`ReachableIsBaseOrSubst` and nothing else. -/
theorem gateFreeLoanDichotomyW6_of_residue (H : ReachableIsBaseOrSubst) :
    Block1HloanW6.GateFreeLoanDichotomyW6 := by
  intro D Δ Γ a b c hr hn hg hnr hhead
  exact gateFreeLoanDichotomyW6_of_fragment c (H c hr hn hnr) hn hg hnr hhead

end Producer


/-! ## §5 — ⭐ SHRINKING THE RESIDUE TO **flip/both** ALONE

`declSub`-freeness of a reachable chain is already a theorem
(`NoDeclSub.reachable_allUses_noDeclSub_uncond`, unconditional and axiom-clean),
so `ReachableIsBaseOrSubst` reduces to the `flip`/`both` two-thirds. -/

/-- Everything but `flip` and `both`. -/
def GenKinds.noFlipBoth : GenKinds := ⟨True, True, False, False⟩

/-- Element-level: satisfying `noDeclSub` and `noFlipBoth` is satisfying
`baseOrSubst`. -/
theorem uses_baseOrSubst_of_both {D : DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx}
    {p : Variance} {a b : Value} (g : Gen D Δ Γ p a b)
    (h₁ : g.Uses GenKinds.noDeclSub) (h₂ : g.Uses GenKinds.noFlipBoth) :
    g.Uses GenKinds.baseOrSubst := by
  cases g with
  | base _ => trivial
  | subst _ _ _ _ _ _ _ _ _ _ _ _ _ => trivial
  | declSub _ _ _ _ _ _ _ _ _ _ _ _ _ => exact absurd h₁ id
  | flip _ => exact absurd h₂.1 id
  | both _ _ => exact absurd h₂.1 id

/-- …and chainwise. -/
theorem allUses_baseOrSubst_of_both {D : DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx}
    {p : Variance} : {a b : Value} → (c : GenChain D Δ Γ p a b) →
    c.AllUses GenKinds.noDeclSub → c.AllUses GenKinds.noFlipBoth →
    c.AllUses GenKinds.baseOrSubst
  | _, _, .single g, h₁, h₂ => uses_baseOrSubst_of_both g h₁ h₂
  | _, _, .cons g t, h₁, h₂ =>
      ⟨uses_baseOrSubst_of_both g h₁.1 h₂.1,
        allUses_baseOrSubst_of_both t h₁.2 h₂.2⟩

/-- ⛔ **The residue, at its smallest**: a reachable, normal, reflexivity-free
covariant chain holds no `Gen.flip` and no `Gen.both`. -/
def ReachableIsFlipBothFree : Prop :=
  ∀ {D : DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx} {a b : Value}
    (c : GenChain D Δ Γ .covariant a b),
    c.Reachable → c.Normal → c.NoRefl → c.AllUses GenKinds.noFlipBoth

/-- ⭐ The `declSub` third of `ReachableIsBaseOrSubst` is discharged outright. -/
theorem reachableIsBaseOrSubst_of_flipBothFree (H : ReachableIsFlipBothFree) :
    ReachableIsBaseOrSubst := by
  intro D Δ Γ a b c hr hn hnr
  exact allUses_baseOrSubst_of_both c
    (NoDeclSub.reachable_allUses_noDeclSub_uncond hr) (H c hr hn hnr)

/-- ⭐⭐⭐ **`GateFreeLoanDichotomyW6` from the smallest residue.** -/
theorem gateFreeLoanDichotomyW6_of_flipBothFree (H : ReachableIsFlipBothFree) :
    Block1HloanW6.GateFreeLoanDichotomyW6 :=
  gateFreeLoanDichotomyW6_of_residue (reachableIsBaseOrSubst_of_flipBothFree H)


/-! ## §6 — ⭐⭐ THE POLARITY ROUTE, SPLIT THREE WAYS

Addendum 10 §5 left "a covariant `Gen.flip` over a contravariant loan
introduction/elimination" as the only surviving W7 lead.  Asking Lean rather than
the docstrings splits it, and **two of the three parts close**.

* ⭐ a flipped **`base`** looks **impossible** on a `NoRefl` + `FlipFree` chain:
  `Gen.pushFlip?` declines `.flip (.base h)` *only* when the reversed base is a
  reflexivity (`PushFlip.lean:107`), and `Gen.isRefl?` on a `flip` is `isRefl?`
  underneath (`Step/Normalise.lean:499`); the two conditions coincide
  (`isRefl_base_reverseVariance_iff`, proved below), so `FlipFree` and `NoRefl`
  conflict.  ⭐ **FULLY MACHINE-CHECKED** (`not_flip_base_of_noRefl_flipFree`).
  ⇒ **no flipped loan introduction, no flipped loan elimination.**
* ✅ a flipped **block** is **already read**: `Gen.asMutLoanF?`
  (`Step/Loans.lean:677`) peels one `flip` and applies `asMutLoanBlk?` beneath,
  so `flip (subst @ .mutLoan)` fires `asMutLoanB?` and is *structural*.
  ⇒ **the flip-aware run-reading view the supervisor asked about EXISTS and
  fires**; no new arm is needed, and this is NOT a fourth head-read/run-read
  instance.
* ⛔ what is left is **two** shapes only: `Gen.both`, and a **double** flip over a
  block (`asMutLoanF?` peels exactly one).

⚠ `FlipFree` is not a premise of `GateFreeLoanDichotomyW6` — but it *is* carried
by `Normalised`, hence by `s.w.1` at every consuming site. -/

section Polarity
variable {D : DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx} {p : Variance}

/-- The two reflexivity tests either side of `SubtypeVT.reverseVariance` agree:
`reverseVariance` swaps `covariant`/`contravariant` and transposes the two halves
of `invariant`, and `Gen.isRefl?` accepts a `refl` in **any** of those slots. -/
theorem isRefl_base_reverseVariance_iff {a b : Value}
    (h : SubtypeVT D Δ Γ p a b) :
    (Gen.base (D := D) (Δ := Δ) (Γ := Γ) h.reverseVariance).isRefl?.isSome =
      (Gen.base (D := D) (Δ := Δ) (Γ := Γ) h).isRefl?.isSome := by
  cases h with
  | covariant h₀ =>
      cases h₀ with
      | refl he => rfl
      | _ => rfl
  | contravariant h₀ =>
      cases h₀ with
      | refl he => rfl
      | _ => rfl
  | invariant h₀ h₁ =>
      cases h₀ with
      | refl he => cases h₁ with | refl he' => rfl | _ => rfl
      | _ => cases h₁ with | refl he' => rfl | _ => rfl

/-- ⭐ **The `NoRefl` half of the flipped-base argument, machine-checked.**
`Gen.isRefl?` on a `flip` is `isRefl?` underneath (`Step/Normalise.lean:499`), so
a `NoRefl` chain forces the reversed base to be non-reflexive too. -/
theorem base_reverseVariance_not_isRefl_of_flip_noRefl {a b : Value}
    (h : SubtypeVT D Δ Γ p a b)
    (hnr : (Gen.flip (Gen.base h)).isRefl? = none) :
    (Gen.base (D := D) (Δ := Δ) (Γ := Γ) h.reverseVariance).isRefl? = none := by
  have hinner : (Gen.base (D := D) (Δ := Δ) (Γ := Γ) h).isRefl? = none :=
    Gen.isRefl?_of_flip_eq_none hnr
  have hEq := isRefl_base_reverseVariance_iff (D := D) (Δ := Δ) (Γ := Γ) h
  rw [hinner] at hEq
  cases hg :
      (Gen.base (D := D) (Δ := Δ) (Γ := Γ) h.reverseVariance).isRefl? with
  | none => rfl
  | some v => rw [hg] at hEq; exact absurd hEq (by simp)

/-- ⭐ **`Gen.pushFlip?` DOES fire on a flipped base whose reverse is not a
reflexivity.**  This is the reading of `PushFlip.lean:107–109`, now
machine-checked.

⚠ **`Gen.pushFlip?` admits no equation lemmas** — its `| .flip (.base h)` and
`| .flip g₀` patterns overlap, so `unfold`, `simp only [Gen.pushFlip?]`,
`rw [Gen.pushFlip?.eq_def]` and a bare `split` all fail with *"failed to solve
overlap assumption"*.  ⭐ The route that works is
`delta Gen.pushFlip? Gen.pushFlip?._f` — which exposes the matcher — then
`simp only []` to iota-normalise, then `split`.  ⭐ And it works **here**, in a
`Scratch` module: contrary to the natural guess, the helper does **not** have to
live next to the definition. -/
theorem pushFlip?_flip_base_isSome {a b : Value} (h : SubtypeVT D Δ Γ p a b)
    (hrev : (Gen.base (D := D) (Δ := Δ) (Γ := Γ) h.reverseVariance).isRefl?
      = none) :
    (Gen.flip (Gen.base h)).pushFlip?.isSome = true := by
  delta Gen.pushFlip? Gen.pushFlip?._f
  simp only []
  split
  case _ v hv => rw [hrev] at hv; exact absurd hv (by simp)
  case _ hv => rfl

/-- ⭐⭐⭐ **THERE IS NO FLIPPED `base` ON A `NoRefl`, `FlipFree` CHAIN.**

`NoRefl` forces the reversed base to be non-reflexive
(`base_reverseVariance_not_isRefl_of_flip_noRefl`), and then `Gen.pushFlip?`
**fires** (above) — contradicting `FlipFree`.

⇒ ⛔ **the polarity route is CLOSED for `base` elements**: on a normalised chain
there is no flipped loan introduction and no flipped loan elimination, at any
polarity and from any source.  Fully machine-checked. -/
theorem not_flip_base_of_noRefl_flipFree {a b : Value}
    (h : SubtypeVT D Δ Γ p a b)
    (hnr : (Gen.flip (Gen.base h)).isRefl? = none)
    (hff : (Gen.flip (Gen.base h)).pushFlip? = none) : False := by
  have hs := pushFlip?_flip_base_isSome h
    (base_reverseVariance_not_isRefl_of_flip_noRefl h hnr)
  rw [hff] at hs
  exact Bool.noConfusion hs

/-- ⭐⭐ **What survives under a `flip` on a normalised chain: never a `base`.**

Immediate from `not_flip_base_of_noRefl_flipFree`, and it is the form the
consumers want, because `Gen.IsFlip` is a head predicate that hides the inner
element's `p.reverse` index. -/
theorem flip_inner_not_base {a b : Value} (g : Gen D Δ Γ p a b)
    (hnr : (Gen.flip g).isRefl? = none) (hff : (Gen.flip g).pushFlip? = none) :
    ¬ Gen.IsBase g := by
  cases g with
  | base h => exact fun _ => not_flip_base_of_noRefl_flipFree h hnr hff
  | subst _ _ _ _ _ _ _ _ _ _ _ _ _ => exact id
  | declSub _ _ _ _ _ _ _ _ _ _ _ _ _ => exact id
  | flip _ => exact id
  | both _ _ => exact id

/-! ### ⭐ Consequence for `EndElimResidual` — a narrowing, not a discharge

`GenChain.endElimFires` (`GlobalCoverage.lean:820`) fires only when the chain's
**second-to-last** element satisfies `Gen.IsFlip` and the last is an elimination.
By `flip_inner_not_base`, on a `NoRefl` + `FlipFree` chain that flip is **never
over a `base`**; and `Gen.Uses … GenKinds.noDeclSub` (free on reachable chains)
kills the `declSub` inner, while `Gen.handOut?` recurses through a `flip`
(`Step/Normalise.lean:244`) so `Normal` kills a flipped `subst` over
`.var`/`.lit`/`.bot`.

⇒ ⭐ **`EndElimResidual` at covariant only has to serve a flipped `subst` (over a
non-`var`/`lit`/`bot` declared type), a flipped `Gen.both`, or a double flip,
sitting immediately left of the elimination** — not "any flipped element".
⛔ It is **not** vacuous, so this is a narrowing of the obligation rather than a
discharge, and I record it as such. -/

/-- ⭐ **The `endElimFires` adjacency, pinned.**  On a `NoRefl` + `FlipFree`
chain, the `flip` that `GenChain.endElimFires` demands at the second-to-last
position is **never over a `base`**.

Together with the shipped `ReachStrandedTransport.isElim_isBase` (the last
element, being an elimination, **is** a `base`) this pins the firing shape to

```text
[ … , flip (non-base) , base-elimination ]
```

⇒ `Assembly`'s `EndElimResidual` at covariant only has to serve that adjacency.
`ReachStrandedTransport.not_isElim_flip` additionally rules out the last element
itself being a `flip`. -/
theorem endElimFires_flip_not_over_base {a b c : Value}
    (g : Gen D Δ Γ p a b) (t : GenChain D Δ Γ p.reverse a c)
    (hnr : (GenChain.cons (Gen.flip g) t).NoRefl)
    (hff : (GenChain.cons (Gen.flip g) t).FlipFree) : ¬ Gen.IsBase g :=
  flip_inner_not_base g hnr.1 hff.1

/-! ### ⚠ …and the reachability question, stated rather than answered

Whether that adjacency is **reachable** on a normalised covariant chain is
**undetermined**, and here is exactly what I checked rather than a bare
"not attempted".

⭐ The only source of `Gen.flip` in `GenChain.Reachable` is
`SubtypeTReachable.lean:312–334` (`mutBorrowSplice`, `mutBorrowSpliceEnd`), whose
conclusions have the form
`… .append (cons (base h) (v.…reverse.mono hk))`, and `GenChain.reverse` wraps
every element in `Gen.flip`.  ⭐ On those chains the reversed half occupies the
**tail**, so the chain's **last** element is a `flip` — and
`ReachStrandedTransport.not_isElim_flip` says a `flip` is never an elimination.
⇒ **`endElimFires` cannot fire on a splice chain itself.**

⛔ That is *not* a vacuity result: reachability is closed under ~35 further
descents, any of which could extract a sub-chain ending in a base elimination
while retaining a flipped block to its left.  Settling it positively needs such a
descent exhibited; settling it negatively needs an induction over every
`GenChain.Reachable` constructor, i.e. the same scale as
`NoDeclSub.reachable_allUses_noDeclSub_uncond`.  Neither is done. -/

end Polarity

end Block1HloanClose
end BorrowCheck.BC

section Audit
#print axioms BorrowCheck.BC.Block1HloanClose.ReachTyVarBlock_asMutLoanB
#print axioms BorrowCheck.BC.Block1HloanClose.ReachTyVarBlock_handOut_isSome
#print axioms BorrowCheck.BC.Gen.mutLoanSrc_disposition
#print axioms BorrowCheck.BC.Gen.shrLoanSrc_disposition
#print axioms BorrowCheck.BC.Block1HloanClose.GenChain.loanTailDisp
#print axioms BorrowCheck.BC.Block1HloanClose.gateFreeLoanDichotomyW6_of_fragment
#print axioms BorrowCheck.BC.Block1HloanClose.gateFreeLoanDichotomyW6_of_residue
#print axioms BorrowCheck.BC.Block1HloanClose.reachableIsBaseOrSubst_of_flipBothFree
#print axioms BorrowCheck.BC.Block1HloanClose.gateFreeLoanDichotomyW6_of_flipBothFree
#print axioms BorrowCheck.BC.Block1HloanClose.isRefl_base_reverseVariance_iff
#print axioms BorrowCheck.BC.Block1HloanClose.base_reverseVariance_not_isRefl_of_flip_noRefl
#print axioms BorrowCheck.BC.Block1HloanClose.pushFlip?_flip_base_isSome
#print axioms BorrowCheck.BC.Block1HloanClose.not_flip_base_of_noRefl_flipFree
#print axioms BorrowCheck.BC.Block1HloanClose.flip_inner_not_base
#print axioms BorrowCheck.BC.Block1HloanClose.endElimFires_flip_not_over_base
end Audit
