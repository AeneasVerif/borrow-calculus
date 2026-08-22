import BorrowCheck.BC.Proofs.Transitivity.Scratch.WallLoanCancel

/-!
  BorrowCheck.BC.Proofs.Transitivity.Scratch.GatePairs —
  **which gate rules already have a local partner the segment scan sees?**

  ## The question

  HOLE 16 assumes the three `composeForgetGate*` arms are gated on *transport*.
  §14 showed one pair the prose called gated is really a local rewrite
  (`mutLoanRight` + `mutLoanDeadLeft`, because the elimination supplies the
  `LftDead` the introduction's `Γ.kill α` needs).  **So: is that true of the
  other gates too?**

  ## The gate rules, enumerated from source

  `SubtypeVT.asForgetGate?` (`ForgetBack.lean:217`) admits exactly three, all
  covariant — `Subtype-Bot`, `-MutableBorrow-Dead-Right`,
  `-SharedBorrow-Dead-Right` — and `Gen.IsGated` adds `asMutLoanRightLast?`,
  i.e. `Subtype-MutableLoan-Right`.  **Four gate rules.**

  ## ⚠⚠ ANSWER: THREE OF THE FOUR ALREADY HAVE A PARTNER

  | gate rule | claimed by | partner on the right |
  |---|---|---|
  | `Subtype-MutableLoan-Right` | `Gen.pairStep?` (via `pairRewrite?`) | `mutLoanDeadLeft` ✅ |
  | `Subtype-SharedBorrow-Dead-Right` | `Gen.pairContract?` | `shrBorrow` ✅ |
  | `Subtype-MutableBorrow-Dead-Right` | `Gen.pairContract?` | `mutBorrow` ✅ |
  | ⚠ **`Subtype-Bot`** | — | **none — no pair view has a `bot` arm** |

  Read off the arm structure: `SubtypeT.pairContract?` is keyed on the **left**
  head and has exactly two arms (`shrBorrowDeadRight`, `mutBorrowDeadRight`);
  `SubtypeT.pairRewrite?` has five (`mutLoanSame`, `mutLoan`, `mutLoanRight`,
  `shrLoanRight`, `shrLoan`); `Gen.cancel?` needs `asMutLoanSameLast?` or
  `asShrLoanRightLast?` on the left.  **`bot` appears in none of them.**

  > ⚠⚠ **So "the gate arms are gated on transport" is not uniformly true.**
  > When a gate is followed by its partner the segment scan claims the chain and
  > **no transport obligation arises at all** — exactly as the wall dissolved.
  > HOLE 16's genuine residue is the gate **not** followed by its partner, plus
  > `Subtype-Bot`, which has no partner at any distance.

  ⚠ **Scope.**  This is an audit of the *pair views*, which I own.  It does not
  restate HOLE 16, and does not touch `GlobalCoverage.lean`.  It says nothing
  about whether the non-partnered cases are reachable.
-/

namespace BorrowCheck.BC
namespace GatePairs

variable {D : DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx}

/-! ## §1 — the three gates that DO have a local partner -/

/-- ✅ **Gate 1 — `Subtype-MutableLoan-Right` + `Subtype-MutableLoan-Dead-Left`**
    moves.  This is §14's wall pair; re-exported here so the table is in one
    place. -/
theorem gate_mutLoanRight_has_partner {α : Option Lifetime} {τ τ' υ : Value}
    (hin : SubtypeT D Δ (Γ.kill α) τ τ') (hf : ForgettableT D Δ Γ true τ)
    (hd : LftDead Γ α) (hsub : SubtypeT D Δ Γ τ' υ) :
    ((WallLoanCancel.wallHead hin hf).pairStep?
      (WallLoanCancel.wallTail hd hsub)).isSome = true :=
  WallLoanCancel.wallPair_pairStep_isSome hin hf hd hsub

/-- ✅ **Gate 2 — `Subtype-SharedBorrow-Dead-Right` + `Subtype-SharedBorrow`**
    contracts. -/
theorem gate_shrBorrowDeadRight_has_partner
    {v₀ : Value} {α β : Option Lifetime} {τ τ' : Value}
    (hD : D.WellFormed) (hwa : v₀.WellFormed D Δ)
    (hd : LftDead Γ α) (hf : ForgettableT D Δ Γ false v₀)
    (hc : Compat D v₀ (.shrBorrow α τ))
    (hle : LftGe Γ α β) (hss : SharedSubtype D Δ Γ τ τ') :
    ((Gen.base (D := D) (Δ := Δ) (Γ := Γ) (p := .covariant)
        (.covariant (SubtypeT.shrBorrowDeadRight (v₀ := v₀) (α := α) (τ := τ)
          rfl hd hf hc))).pairContract?
      (Gen.base (.covariant (SubtypeT.shrBorrow (α := α) (τ := τ) (β := β)
        (τ' := τ') rfl rfl hle hss)))).isSome = true :=
  ContraPairContract.control_positive_shrBorrow_claims hD hwa hd hf hc hle hss

/-- ✅ **Gate 3 — `Subtype-MutableBorrow-Dead-Right` + `Subtype-MutableBorrow`**
    contracts.  ⚠ The mirror of gate 2, and **new** — it was not previously
    exhibited. -/
theorem gate_mutBorrowDeadRight_has_partner
    {v₀ : Value} {α β : Option Lifetime} {τ_p τ_c τ'_p τ'_c : Value}
    (hD : D.WellFormed) (hwa : v₀.WellFormed D Δ)
    (hd : LftDead Γ α) (hf : ForgettableT D Δ Γ false v₀)
    (hpc : Compat D τ_p τ_c) (hc : Compat D v₀ (.mutBorrow α τ_p τ_c))
    (hle : LftGe Γ α β) (hp : SubtypeT D Δ Γ τ'_p τ_p)
    (hcc : SubtypeT D Δ Γ τ_c τ'_c) :
    ((Gen.base (D := D) (Δ := Δ) (Γ := Γ) (p := .covariant)
        (.covariant (SubtypeT.mutBorrowDeadRight (v₀ := v₀) (α := α)
          (τ_p := τ_p) (τ_c := τ_c) rfl hd hf hpc hc))).pairContract?
      (Gen.base (.covariant (SubtypeT.mutBorrow (α := α) (τ_p := τ_p)
        (τ_c := τ_c) (β := β) (τ'_p := τ'_p) (τ'_c := τ'_c) rfl rfl hle hp
        hcc)))).isSome = true := by
  simp only [Gen.pairContract?]
  split
  · rfl
  · next hw => exact absurd (And.intro hD hwa) hw

/-! ## §2 — ⚠ the exception: `Subtype-Bot` has no partner in any pair view -/

/-- ⚠⚠ **`Subtype-Bot` is claimed by no contraction, against ANY right
    element** — `base`, block, `flip` or `both`.  `SubtypeT.pairContract?` has
    no `bot` arm, so the refusal is structural, exactly as for the loan pair of
    §11. -/
theorem gate_bot_has_no_contract_partner {τ τ_b b : Value}
    (hf : ForgettableT D Δ Γ false τ) (hc : Compat D τ_b τ)
    (hh : SubtypeT D Δ Γ (.bot τ_b) b) :
    (Gen.base (D := D) (Δ := Δ) (Γ := Γ) (p := .covariant)
      (.covariant (SubtypeT.bot (v₀ := τ) (τ := τ) (τ_b := τ_b) rfl rfl hf
        hc))).pairContract? (Gen.base (.covariant hh)) = none := by
  -- ⚠ no `cases hh` is needed, and none is possible without hitting dependent
  -- elimination: `SubtypeT.pairContract?` keys on the LEFT head, and `bot`
  -- falls to its `| _ => exact none` arm before the right element is examined.
  simp only [Gen.pairContract?]
  split
  · rfl
  · rfl

/-! ## §3 — ⚠ CONTROLS, in both directions

§1 says **claims**, §2 says **declines**, so each needs the opposite-direction
control.  §1's is §2 itself (the same reduction yields `none` on `bot`); §2's is
§1 (the same reduction yields `isSome` on the three partnered gates).  ⚠ **The
two sections are each other's control**, which is why they are in one module.
-/

/-- ⚠ **Explicit two-sidedness**: on a *single* view — `Gen.pairContract?` — the
    same `simp only … split` reduction yields `isSome` for gate 2 and `none` for
    `bot`.  So neither verdict is an artefact of an irreducible term. -/
theorem control_two_sided
    {v₀ : Value} {α β : Option Lifetime} {τ τ' : Value} {τ_b σ b : Value}
    (hD : D.WellFormed) (hwa : v₀.WellFormed D Δ)
    (hd : LftDead Γ α) (hf : ForgettableT D Δ Γ false v₀)
    (hc : Compat D v₀ (.shrBorrow α τ))
    (hle : LftGe Γ α β) (hss : SharedSubtype D Δ Γ τ τ')
    (hfb : ForgettableT D Δ Γ false σ) (hcb : Compat D τ_b σ)
    (hbot : SubtypeT D Δ Γ (.bot τ_b) b) :
    (((Gen.base (D := D) (Δ := Δ) (Γ := Γ) (p := .covariant)
        (.covariant (SubtypeT.shrBorrowDeadRight (v₀ := v₀) (α := α) (τ := τ)
          rfl hd hf hc))).pairContract?
      (Gen.base (.covariant (SubtypeT.shrBorrow (α := α) (τ := τ) (β := β)
        (τ' := τ') rfl rfl hle hss)))).isSome = true)
    ∧ ((Gen.base (D := D) (Δ := Δ) (Γ := Γ) (p := .covariant)
        (.covariant (SubtypeT.bot (v₀ := σ) (τ := σ) (τ_b := τ_b) rfl rfl hfb
          hcb))).pairContract? (Gen.base (.covariant hbot)) = none) :=
  ⟨gate_shrBorrowDeadRight_has_partner hD hwa hd hf hc hle hss,
   gate_bot_has_no_contract_partner hfb hcb hbot⟩

end GatePairs
end BorrowCheck.BC
