/-
  Scratch.HoleGated — HOLE 11 and HOLE 16 of `Scratch/GlobalCoverage.lean`.

  Additive.  No `sorry`, no `axiom`, no `native_decide`.
  ⛔ `GlobalCoverage.lean` is NOT edited by this file.

  ## ⚠⚠ Headline: the stated obstruction of HOLE 11 is already discharged in
  ## shipped Lean, for the `Subtype-MutableLoan-Right` family.

  HOLE 11's docstring says of §63.10.3(3):

  > *"(3) is a **context** obligation, not a view one: the rule states its
  > premise at `Γ.kill α` and only `LftDead Γ α` brings it back
  > (`Ctx.Le.kill_dead`), which a comparison does not supply — the only two
  > routes are `forgetBack` carrying the gate across the element, or a `Ctx.Le`
  > strengthening that does not exist."*

  ⚠ A **comparison** does not supply `LftDead Γ α`.  An **elimination** does:
  `Subtype-MutableLoan-Dead-Left` carries `LftDead Γ α` as its third premise
  (`SubtypeT.lean:108-115`).  And `SubtypeT.pairRewrite?` **already has that
  row**, and it discharges the context obligation with exactly the named
  lemma — `hin.mono (Ctx.Le.kill_dead hd)` (`Step/Loans.lean:2705-2723`).

  So for a `mutLoanRight` gate at the head there are two live tail-head rules
  (the gate pins the shared value to `.mutLoan α τ'`, so the next element's left
  endpoint must be a `.mutLoan` or unconstrained), and **both are claimed**:

  | tail head | claimed via | here |
  |---|---|---|
  | `Subtype-MutableLoan` (comparison) | `asMutLoanRight?` §64 row 3 | `Scratch/Row3.lean` |
  | `Subtype-MutableLoan-Dead-Left` (elimination) | `asLoanCancel?` → `pairRewrite?` | §2 below |
-/
import BorrowCheck.BC.Proofs.Transitivity.Scratch.GlobalCoverage
import BorrowCheck.BC.Proofs.Transitivity.Scratch.Row3

namespace BorrowCheck.BC
namespace HoleGated

open GlobalCoverage

variable {D : DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx}

/-! # §1 — the elimination supplies the context, and the row already exists -/

/-- ✅ **`SubtypeT.pairRewrite?` fires on `(MutableLoan-Right, MutableLoan-Dead-Left)`.**
    Universally quantified over every premise of both rules.

    ⚠ This is the row whose body is
    `exact some ⟨_, hin.mono (Ctx.Le.kill_dead hd), hin', …⟩` — the
    `Γ.kill α → Γ` move HOLE 11 says "does not exist", performed by the very
    lemma HOLE 11 names. -/
theorem pairRewrite?_isSome_gate_elim
    {a b τ τ' : Value} {α : Option Lifetime}
    (hv : a = τ)
    (hin : SubtypeT D Δ (Γ.kill α) τ τ')
    (hf : ForgettableT D Δ Γ true τ)
    (hd : LftDead Γ α)
    (hin' : SubtypeT D Δ Γ τ' b) :
    (SubtypeT.pairRewrite?
      (SubtypeT.mutLoanRight (D := D) (Δ := Δ) (Γ := Γ) hv rfl hin hf)
      (SubtypeT.mutLoanDeadLeft (D := D) (Δ := Δ) (Γ := Γ)
        (α := α) (τ := τ') (τ' := b) rfl rfl hd hin')).isSome = true := by
  subst hv; rfl

/-- ✅ …and it survives the lift to `SubtypeVT` at `covariant`. -/
theorem subtypeVT_pairRewrite?_isSome_gate_elim
    {a b τ τ' : Value} {α : Option Lifetime}
    (hv : a = τ)
    (hin : SubtypeT D Δ (Γ.kill α) τ τ')
    (hf : ForgettableT D Δ Γ true τ)
    (hd : LftDead Γ α)
    (hin' : SubtypeT D Δ Γ τ' b) :
    (SubtypeVT.pairRewrite?
      (SubtypeVT.covariant
        (SubtypeT.mutLoanRight (D := D) (Δ := Δ) (Γ := Γ) hv rfl hin hf))
      (SubtypeVT.covariant
        (SubtypeT.mutLoanDeadLeft (D := D) (Δ := Δ) (Γ := Γ)
          (α := α) (τ := τ') (τ' := b) rfl rfl hd hin'))).isSome = true := by
  subst hv; rfl

/-- ✅ …and to `Gen.pairRewriteStep?` on two `base` elements. -/
theorem pairRewriteStep?_isSome_gate_elim
    {a b τ τ' : Value} {α : Option Lifetime}
    (hv : a = τ)
    (hin : SubtypeT D Δ (Γ.kill α) τ τ')
    (hf : ForgettableT D Δ Γ true τ)
    (hd : LftDead Γ α)
    (hin' : SubtypeT D Δ Γ τ' b) :
    (Gen.pairRewriteStep?
      (Gen.base (Γ := Γ) (p := .covariant) (SubtypeVT.covariant
        (SubtypeT.mutLoanRight hv rfl hin hf)))
      (Gen.base (Γ := Γ) (p := .covariant) (SubtypeVT.covariant
        (SubtypeT.mutLoanDeadLeft (α := α) (τ := τ') (τ' := b)
          rfl rfl hd hin')))).isSome = true := by
  subst hv; rfl

/-- ✅ **The pair admits a local step.**  `Gen.pairStep?` tries `cancel?` first
    and falls through to `pairRewriteStep?`, so it fires either way. -/
theorem pairMoves_gate_elim
    {a b τ τ' : Value} {α : Option Lifetime}
    (hv : a = τ)
    (hin : SubtypeT D Δ (Γ.kill α) τ τ')
    (hf : ForgettableT D Δ Γ true τ)
    (hd : LftDead Γ α)
    (hin' : SubtypeT D Δ Γ τ' b) :
    Gen.PairMoves
      (Gen.base (Γ := Γ) (p := .covariant) (SubtypeVT.covariant
        (SubtypeT.mutLoanRight hv rfl hin hf)))
      (Gen.base (Γ := Γ) (p := .covariant) (SubtypeVT.covariant
        (SubtypeT.mutLoanDeadLeft (α := α) (τ := τ') (τ' := b)
          rfl rfl hd hin'))) := by
  refine Or.inl ?_
  simp only [Gen.pairStep?]
  split
  · rfl
  · exact pairRewriteStep?_isSome_gate_elim hv hin hf hd hin'

/-! # §1.5 — ⚠ POSITION-INDEPENDENT introduction into `ViewFires`

`GenChain.ViewFires` has changed shape twice today (the `HOLE 3` fix added a
fifteenth disjunct, the syntactic marker `headIsGated ∨ lastIsGated`), and the
`HOLE 3` reconciliation is still open.  A proof that counts `Or.inr`s is
therefore fragile **by construction**.

Every introduction below goes through `tauto` after `unfold`, so it depends on
the *presence* of a disjunct and not on its position.  Reordering `ViewFires`,
or adding a sixteenth disjunct, cannot break them. -/

/-- Introduce into `ViewFires` from `asLoanCancel?`, position-independently.
    ⚠ Since D-block: disjunct 14 is `asLoanCancelBlk?` (widened), so the narrow
    hypothesis is bridged up first (`asLoanCancelBlk?_isSome_of_asLoanCancel?`). -/
theorem viewFires_of_loanCancel {a b : Value} {c : GenChain D Δ Γ p a b}
    (hnr : c.NoRefl) (hD : D.WellFormed) (ctor : Nat)
    (h : c.asLoanCancel?.isSome = true) : c.ViewFires hnr hD ctor := by
  have h' : c.asLoanCancelBlk?.isSome = true :=
    GenChain.asLoanCancelBlk?_isSome_of_asLoanCancel? c h
  unfold GenChain.ViewFires; tauto

/-- Introduce into `ViewFires` from the block-aware `asLoanCancelBlk?` (disjunct
    14 since the D-block repoint), position-independently. -/
theorem viewFires_of_loanCancelBlk {a b : Value} {c : GenChain D Δ Γ p a b}
    (hnr : c.NoRefl) (hD : D.WellFormed) (ctor : Nat)
    (h : c.asLoanCancelBlk?.isSome = true) : c.ViewFires hnr hD ctor := by
  unfold GenChain.ViewFires; tauto

/-- Introduce into `ViewFires` from `asMutLoanRight?`, position-independently. -/
theorem viewFires_of_mutLoanRight {a b : Value} {c : GenChain D Δ Γ p a b}
    (hnr : c.NoRefl) (hD : D.WellFormed) (ctor : Nat)
    (h : c.asMutLoanRight?.isSome = true) : c.ViewFires hnr hD ctor := by
  unfold GenChain.ViewFires; tauto

/-- Introduce into `ViewFires` from the D4 marker, position-independently. -/
theorem viewFires_of_gatedAtClaimedEnd {a b : Value} {c : GenChain D Δ Γ p a b}
    (hnr : c.NoRefl) (hD : D.WellFormed) (ctor : Nat)
    (h : c.gatedAtClaimedEnd) : c.ViewFires hnr hD ctor := by
  unfold GenChain.ViewFires; tauto

/-! # §1.6 — ⚠⚠ HOLE 11 AFTER D4: what `gated_cons` can and cannot deliver

**[D]** `GenChain.gatedAtClaimedEnd` (`GlobalCoverage.lean:450-453`) is

```lean
  match p with
  | .contravariant => c.headIsGated
  | _              => c.lastIsGated
```

and `gated_cons`'s hypothesis is `Gen.IsGated g` on the **head** of `cons g t`.

* at **`contravariant`** the marker *is* `headIsGated`, which is that hypothesis
  definitionally — **one line, below**;
* at **`covariant` / `invariant`** the marker is `lastIsGated t`, about which a
  gated *head* says **nothing**.

> ⚠⚠ **So `gated_cons` as currently stated is not provable at covariant or
> invariant, and should not be — the polarity-blind version is exactly what made
> `HOLE 16` false.** What §2–§3 supply instead are the **real views** for the
> covariant cases, via disjuncts 13 and 14, which need no marker at all. -/

/-- ✅ **HOLE 11 at `contravariant`** — the marker reads the head there, so a
    gated head discharges it directly. -/
theorem gated_cons_contra {a m b : Value} (g : Gen D Δ Γ .contravariant a m)
    (t : GenChain D Δ Γ .contravariant m b)
    (hD : D.WellFormed) (ctor : Nat) (hnr : (GenChain.cons g t).NoRefl)
    (hg : Gen.IsGated g) :
    (GenChain.cons g t).ViewFires hnr hD ctor :=
  -- ⚠ D22: contravariant marker is `headIsGated ∨ scan`; a head gate is `Or.inl`.
  viewFires_of_gatedAtClaimedEnd hnr hD ctor (Or.inl hg)

/-- ✅ **The covariant / invariant counterpart, from the END the arm claims.**
    This is the form the restated `HOLE 11` should take at those polarities: the
    hypothesis is `lastIsGated`, not `IsGated` of the head. -/
theorem gated_cons_lastGated_cov {a m b : Value} (g : Gen D Δ Γ .covariant a m)
    (t : GenChain D Δ Γ .covariant m b)
    (hD : D.WellFormed) (ctor : Nat) (hnr : (GenChain.cons g t).NoRefl)
    (hg : (GenChain.cons g t).lastIsGated) :
    (GenChain.cons g t).ViewFires hnr hD ctor :=
  viewFires_of_gatedAtClaimedEnd hnr hD ctor hg

/-- ⛔⛔ **D21 RESTRICTION — this theorem WAS UNSOUND AS PREVIOUSLY STATED.**

    It used to take only `(cons g t).lastIsGated` and conclude `ViewFires`.  That
    typechecked solely because `gatedAtClaimedEnd`'s invariant arm was
    `lastIsGated`; the consuming arm `composeForgetGateInv`
    (`SubtypeTCompose.lean:1728`) has always needed **both** ends
    (`forgetGateBack?` on `w.1.covHalf` *and* on `w.1.reverse.covHalf`, whose
    tail is the original head).  So the old statement was the DORMANT BUG
    written down as a theorem — dormant only because invariant `IsGated` is
    currently unsatisfiable.

    ✅ **Restricted form: BOTH ends required**, matching the arm positionally. -/
theorem gated_cons_lastGated_inv {a m b : Value} (g : Gen D Δ Γ .invariant a m)
    (t : GenChain D Δ Γ .invariant m b)
    (hD : D.WellFormed) (ctor : Nat) (hnr : (GenChain.cons g t).NoRefl)
    (hhead : (GenChain.cons g t).headIsGated)
    (hg : (GenChain.cons g t).lastIsGated) :
    (GenChain.cons g t).ViewFires hnr hD ctor :=
  viewFires_of_gatedAtClaimedEnd hnr hD ctor ⟨hhead, hg⟩

/-! # §2 — ⚠⚠ HOLE 11, the `gate + elimination` slice, CLOSED

`GlobalCoverage.loanCancel_of_headMoves` is already proved there, so the local
step lifts straight to `asLoanCancel?` and hence to `ViewFires`. -/

/-- ✅✅ **HOLE 11 holds whenever a `Subtype-MutableLoan-Right` gate at the head
    is followed by a `Subtype-MutableLoan-Dead-Left` elimination**, with an
    arbitrary remaining tail. -/
theorem gated_cons_gate_elim
    {a b c : Value} {τ τ' : Value} {α : Option Lifetime}
    (hv : a = τ)
    (hin : SubtypeT D Δ (Γ.kill α) τ τ')
    (hf : ForgettableT D Δ Γ true τ)
    (hd : LftDead Γ α)
    (hin' : SubtypeT D Δ Γ τ' b)
    (t : GenChain D Δ Γ .covariant b c)
    (hD : D.WellFormed) (ctor : Nat)
    (hnr : (GenChain.cons
      (Gen.base (Γ := Γ) (p := .covariant) (SubtypeVT.covariant
        (SubtypeT.mutLoanRight hv rfl hin hf)))
      (GenChain.cons
        (Gen.base (Γ := Γ) (p := .covariant) (SubtypeVT.covariant
          (SubtypeT.mutLoanDeadLeft (α := α) (τ := τ') (τ' := b)
            rfl rfl hd hin'))) t)).NoRefl) :
    (GenChain.cons
      (Gen.base (Γ := Γ) (p := .covariant) (SubtypeVT.covariant
        (SubtypeT.mutLoanRight hv rfl hin hf)))
      (GenChain.cons
        (Gen.base (Γ := Γ) (p := .covariant) (SubtypeVT.covariant
          (SubtypeT.mutLoanDeadLeft (α := α) (τ := τ') (τ' := b)
            rfl rfl hd hin'))) t)).ViewFires hnr hD ctor := by
  -- ⭐ laneShr: `loanCancel_of_headMoves` now concludes the WIDE view.
  exact viewFires_of_loanCancelBlk hnr hD ctor
    (GlobalCoverage.loanCancel_of_headMoves _ _
      (Gen.PairMovesBlk_of_PairMoves (pairMoves_gate_elim hv hin hf hd hin')))

/-- The same at the two-element chain, where the elimination is last. -/
theorem gated_cons_gate_elim_two
    {a b τ τ' : Value} {α : Option Lifetime}
    (hv : a = τ)
    (hin : SubtypeT D Δ (Γ.kill α) τ τ')
    (hf : ForgettableT D Δ Γ true τ)
    (hd : LftDead Γ α)
    (hin' : SubtypeT D Δ Γ τ' b)
    (hD : D.WellFormed) (ctor : Nat)
    (hnr : (GenChain.cons
      (Gen.base (Γ := Γ) (p := .covariant) (SubtypeVT.covariant
        (SubtypeT.mutLoanRight hv rfl hin hf)))
      (GenChain.single
        (Gen.base (Γ := Γ) (p := .covariant) (SubtypeVT.covariant
          (SubtypeT.mutLoanDeadLeft (α := α) (τ := τ') (τ' := b)
            rfl rfl hd hin'))))).NoRefl) :
    (GenChain.cons
      (Gen.base (Γ := Γ) (p := .covariant) (SubtypeVT.covariant
        (SubtypeT.mutLoanRight hv rfl hin hf)))
      (GenChain.single
        (Gen.base (Γ := Γ) (p := .covariant) (SubtypeVT.covariant
          (SubtypeT.mutLoanDeadLeft (α := α) (τ := τ') (τ' := b)
            rfl rfl hd hin'))))).ViewFires hnr hD ctor := by
  -- ⭐ laneShr: `loanCancel_of_headMoves` now concludes the WIDE view.
  exact viewFires_of_loanCancelBlk hnr hD ctor
    (GlobalCoverage.loanCancel_of_headMoves _ _
      (Gen.PairMovesBlk_of_PairMoves (pairMoves_gate_elim hv hin hf hd hin')))

/-! # §3 — HOLE 11, the `gate + comparison` slice, from `Row3.lean`

`Row3.asMutLoanRight?_isSome_gateHead_mutLoanTail` gives the
`c.asMutLoanRight?.isSome` disjunct of `ViewFires` directly. -/

/-- ✅✅ **HOLE 11 holds on `[gate, Subtype-MutableLoan]`** — the shape the
    measurement reports as 13 covariant survivors. -/
theorem gated_cons_gate_cmp
    {a b τ τ' τ'' : Value} {α β : Option Lifetime}
    (hv : a = τ)
    (hsub : SubtypeT D Δ (Γ.kill α) τ τ')
    (hfrg : ForgettableT D Δ Γ true τ)
    (hw' : b = .mutLoan β τ'')
    (hle : LftLe Γ α β)
    (hin : SubtypeT D Δ Γ τ' τ'')
    (hD : D.WellFormed) (ctor : Nat)
    (hnr : (GenChain.cons
      (Gen.base (Γ := Γ) (p := .covariant)
        (.covariant (.mutLoanRight hv rfl hsub hfrg)))
      (GenChain.single (Gen.base (Γ := Γ) (p := .covariant)
        (.covariant (.mutLoan rfl hw' hle hin))))).NoRefl) :
    (GenChain.cons
      (Gen.base (Γ := Γ) (p := .covariant)
        (.covariant (.mutLoanRight hv rfl hsub hfrg)))
      (GenChain.single (Gen.base (Γ := Γ) (p := .covariant)
        (.covariant (.mutLoan rfl hw' hle hin))))).ViewFires hnr hD ctor := by
  exact viewFires_of_mutLoanRight hnr hD ctor
    (Row3.asMutLoanRight?_isSome_gateHead_mutLoanTail hv hsub hfrg hw' hle hin)


/-! # §4 — ⚠ HOLE 16: what I found, and one obstruction worth recording

**[D]** `composeMutLoanRight` (`SubtypeTCompose.lean:1577-1584`) is, at
`covariant`,

    match GenChain.mutLoanRightForgetOr? ⟨(c.comp₁, c.decl, c.mass), rec⟩ w.1 with
    | none => none
    | some hfa =>
      match hmlr : GenChain.asMutLoanRight? w.1 with
      | none => none
      | some v => by … obtain ⟨α, τ', build, hb, c', hdesc, hnodes⟩ := v; exact some (…)

so the guard fires **iff** both views fire.  `Scratch/Row3.lean` proves both
views fire on `[base_cov(mutLoanRight), base_cov(mutLoan)]`.

⚠ **But the guard-level `isSome` lemma cannot be closed by the house pattern.**
`FrontWalk.lean:221-233` closes the sibling arm with
`simp only [composeForgetGate, hv]; rfl`.  The same recipe fails here, and the
reason is structural, not incidental:

* `composeForgetGate` has **one** match, so rewriting its scrutinee reduces the
  whole arm;
* `composeMutLoanRight` has **two**, and the inner one binds its own equation
  (`match hmlr : … with`).  A named-equation `match` does not reduce under
  `simp only [h]`, and `split` leaves a goal whose body is the definition's own
  `obtain`, which blocks `rfl` however the payload is destructured (tried: flat
  7-field, nested, and explicit `cases` chains).

⚠ **Actionable for the skeleton's owner:** either drop the `hmlr :` binder from
`composeMutLoanRight`'s inner match — it is used only to name the equation for
the `Reachable` obligation, which `Option.mem_def.mpr` could take from an
`obtain` instead — or state HOLE 16 at **view** level rather than guard level.
Every other guard in the cascade is single-match and does not have this problem.
The obligation itself is not harder; only its *statement* is.

⚠ **And the transport half of HOLE 16 is further along than its docstring says:**
`GenChain.mutLoanRightForgetWalk?_isSome` (`FrontWalk.lean:237-259`) already
proves the covariant walk fires from `GenChain.HoldsMutLoanRight`, discharging
the `forgetStepOr?` step from a `Coverage.ForgetBackTotalOn` hypothesis.  So
HOLE 16's first disjunct is "reduce to `ForgetBackTotalOn`", **not** "no route".
-/

end HoleGated
end BorrowCheck.BC

section Audit
#print axioms BorrowCheck.BC.HoleGated.viewFires_of_loanCancel
#print axioms BorrowCheck.BC.HoleGated.viewFires_of_mutLoanRight
#print axioms BorrowCheck.BC.HoleGated.viewFires_of_gatedAtClaimedEnd
#print axioms BorrowCheck.BC.HoleGated.gated_cons_contra
#print axioms BorrowCheck.BC.HoleGated.gated_cons_lastGated_cov
#print axioms BorrowCheck.BC.HoleGated.gated_cons_lastGated_inv
#print axioms BorrowCheck.BC.HoleGated.pairRewrite?_isSome_gate_elim
#print axioms BorrowCheck.BC.HoleGated.subtypeVT_pairRewrite?_isSome_gate_elim
#print axioms BorrowCheck.BC.HoleGated.pairRewriteStep?_isSome_gate_elim
#print axioms BorrowCheck.BC.HoleGated.pairMoves_gate_elim
#print axioms BorrowCheck.BC.HoleGated.gated_cons_gate_elim
#print axioms BorrowCheck.BC.HoleGated.gated_cons_gate_elim_two
#print axioms BorrowCheck.BC.HoleGated.gated_cons_gate_cmp
end Audit
