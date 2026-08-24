import BorrowCheck.BC.Proofs.Transitivity.Scratch.HoleSegment

/-!
  BorrowCheck.BC.Proofs.Transitivity.Scratch.WallLoanCancel —
  **does `composeLoanCancel` decline §36.2's wall?**

  ## ⚠⚠⚠ ANSWER: **NO — IT CLAIMS IT.** The wall is not `composeLoanCancel`
  residue.

  The wall's adjacent pair is `(Subtype-MutableLoan-Right,
  Subtype-MutableLoan-Dead-Left)` — read off `Scratch/WallReach.lean`'s
  `wallShape_reachable`, whose chain is

  ```
  cons (base (covariant (mutLoanRight …))) (single (base (covariant (mutLoanDeadLeft …))))
  ```

  ⚠ **`SubtypeT.pairRewrite?` has an arm for exactly that pair**
  (`Step/Loans.lean:2705`), and the arm returns `some` **unconditionally** once
  the shapes line up.

  ## ⚠⚠ Why it fires — the reason is the interesting part

  The rewrite is

  ```lean
  exact some ⟨_, hin.mono (Ctx.Le.kill_dead hd), hin', …⟩
  ```

  `Subtype-MutableLoan-Right` states its premise at **`Γ.kill α`**; that is the
  §63.10.3(3) *context obligation* which "a comparison does not supply".  But
  `Subtype-MutableLoan-Dead-Left` carries **`hd : LftDead Γ α`**, and
  `Ctx.Le.kill_dead hd` is precisely the transport that brings the premise back
  to `Γ`.

  > ⚠⚠ **The elimination supplies the very fact the introduction's killed
  > context needs.**  So this pair is not gated at all — it is a local rewrite,
  > and the segment scan sees it.

  ## Consequence

  `Gen.pairStep?` tries `cancel?` then `pairRewriteStep?`, so it is `some`
  either way; `GenChain.asLoanCancelBlk?` fires on the first moving adjacent
  pair; `composeLoanCancel` matches that view.  **So the wall is claimed.**

  ⚠ This does **not** claim anything about the other seventeen guards, nor about
  HOLE 16.  It says only that `composeLoanCancel` is **not** one of the two
  residues: it declines nothing here.
-/

namespace BorrowCheck.BC
namespace WallLoanCancel

variable {D : DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx}

/-! ## §1 — the wall pair, as `Gen`s -/

/-- The wall's head: `Subtype-MutableLoan-Right`, introducing `.mutLoan α τ'`. -/
noncomputable def wallHead {α : Option Lifetime} {τ τ' : Value}
    (hin : SubtypeT D Δ (Γ.kill α) τ τ') (hf : ForgettableT D Δ Γ true τ) :
    Gen D Δ Γ .covariant τ (.mutLoan α τ') :=
  Gen.base (.covariant (SubtypeT.mutLoanRight rfl rfl hin hf))

/-- The wall's tail: `Subtype-MutableLoan-Dead-Left`, peeling it again. -/
noncomputable def wallTail {α : Option Lifetime} {τ' υ : Value}
    (hd : LftDead Γ α) (hsub : SubtypeT D Δ Γ τ' υ) :
    Gen D Δ Γ .covariant (.mutLoan α τ') υ :=
  Gen.base (.covariant (SubtypeT.mutLoanDeadLeft rfl rfl hd hsub))

/-! ## §2 — ⚠⚠ THE VERDICT -/

/-- ⚠⚠ **`Gen.pairStep?` CLAIMS the wall pair.**  Universally in all premises,
    at the wall's own polarity. -/
theorem wallPair_pairStep_isSome {α : Option Lifetime} {τ τ' υ : Value}
    (hin : SubtypeT D Δ (Γ.kill α) τ τ') (hf : ForgettableT D Δ Γ true τ)
    (hd : LftDead Γ α) (hsub : SubtypeT D Δ Γ τ' υ) :
    ((wallHead hin hf).pairStep? (wallTail hd hsub)).isSome = true := by
  simp only [wallHead, wallTail, Gen.pairStep?]
  split <;> rfl

/-- ⚠⚠ **The pair moves**, in the skeleton's own vocabulary. -/
theorem wallPair_moves {α : Option Lifetime} {τ τ' υ : Value}
    (hin : SubtypeT D Δ (Γ.kill α) τ τ') (hf : ForgettableT D Δ Γ true τ)
    (hd : LftDead Γ α) (hsub : SubtypeT D Δ Γ τ' υ) :
    Gen.PairMoves (wallHead hin hf) (wallTail hd hsub) :=
  Or.inl (wallPair_pairStep_isSome hin hf hd hsub)

/-- ⚠⚠⚠ **THE ANSWER: the wall chain is in `asLoanCancelBlk?`** — the view
    `composeLoanCancel` guards on.  **`composeLoanCancel` does NOT decline the
    wall.** -/
theorem wall_asLoanCancelBlk_isSome {α : Option Lifetime} {τ τ' υ : Value}
    (hin : SubtypeT D Δ (Γ.kill α) τ τ') (hf : ForgettableT D Δ Γ true τ)
    (hd : LftDead Γ α) (hsub : SubtypeT D Δ Γ τ' υ) :
    (GenChain.cons (wallHead hin hf)
      (GenChain.single (wallTail hd hsub))).asLoanCancelBlk?.isSome = true :=
  HoleSegment.loanCancelBlk_of_headMoves _ _
    (Gen.PairMovesBlk_of_PairMoves (wallPair_moves hin hf hd hsub))

/-- ⚠⚠⚠ **THE WALL ITSELF, at its exact endpoints.**  Instantiated to
    `cons → adt` — literally the endpoints of `Scratch/WallReach.lean`'s
    `wallShape_reachable` — so nothing rests on §2's generalisation being a
    faithful rendering of the wall.

    **`composeLoanCancel`'s view fires on the §36.2 wall.** -/
theorem wall_consAdt_asLoanCancelBlk_isSome
    {T : String} {n : Nat} {αs αs' : List (Option Lifetime)}
    {τs τs' υs : List Value} {α : Option Lifetime} {τ' : Value}
    (hin : SubtypeT D Δ (Γ.kill α) (Value.cons T n αs τs υs) τ')
    (hf : ForgettableT D Δ Γ true (Value.cons T n αs τs υs))
    (hd : LftDead Γ α)
    (hsub : SubtypeT D Δ Γ τ' (Value.adt T αs' τs')) :
    (GenChain.cons (wallHead hin hf)
      (GenChain.single (wallTail hd hsub))).asLoanCancelBlk?.isSome = true :=
  wall_asLoanCancelBlk_isSome hin hf hd hsub

/-! ## §3 — ⚠ CONTROLS: the method must be able to say **declines**

§2 says "claims".  A method that can only say "claims" is as worthless as one
that can only say "declines", so the discriminating power is checked in the
opposite direction from last time.
-/

/-- ⚠ **NEGATIVE CONTROL** — swap the tail for a rule `pairRewrite?` has **no**
    arm against (`Subtype-MutableLoan-Right` followed by another
    `Subtype-MutableLoan-Right`).  The same reduction now yields **`none`**.

    ✅ So `simp only … rfl` is not a universal solvent in the "claims"
    direction either, and §2's `isSome` is a genuine hit. -/
theorem control_negative_noArm_declines {α β : Option Lifetime}
    {τ τ' σ : Value}
    (hin : SubtypeT D Δ (Γ.kill α) τ τ') (hf : ForgettableT D Δ Γ true τ)
    (hin2 : SubtypeT D Δ (Γ.kill β) (Value.mutLoan α τ') σ)
    (hf2 : ForgettableT D Δ Γ true (Value.mutLoan α τ')) :
    ((wallHead hin hf).pairContract?
      (Gen.base (D := D) (Δ := Δ) (Γ := Γ) (p := .covariant)
        (.covariant (SubtypeT.mutLoanRight (v₀ := .mutLoan α τ') rfl rfl hin2
          hf2)))) = none := by
  simp only [wallHead, Gen.pairContract?]
  split
  · rfl
  · rfl

/-- ⚠ **POSITIVE CONTROL, retained from `ContraPairContract`** — the contraction
    can still say `claims`, so neither direction of the instrument is stuck. -/
theorem control_positive_still_claims
    {α β : Option Lifetime} {τ τ' : Value} {v₀ : Value}
    (hD : D.WellFormed) (hwa : v₀.WellFormed D Δ)
    (hd : LftDead Γ α) (hfg : ForgettableT D Δ Γ false v₀)
    (hc : Compat D v₀ (.shrBorrow α τ))
    (hle : LftGe Γ α β) (hss : SharedSubtype D Δ Γ τ τ') :
    ((Gen.base (D := D) (Δ := Δ) (Γ := Γ) (p := .covariant)
        (.covariant (SubtypeT.shrBorrowDeadRight (v₀ := v₀) (α := α) (τ := τ)
          rfl hd hfg hc))).pairContract?
      (Gen.base (.covariant (SubtypeT.shrBorrow (α := α) (τ := τ) (β := β)
        (τ' := τ') rfl rfl hle hss)))).isSome = true :=
  ContraPairContract.control_positive_shrBorrow_claims hD hwa hd hfg hc hle hss

end WallLoanCancel
end BorrowCheck.BC
