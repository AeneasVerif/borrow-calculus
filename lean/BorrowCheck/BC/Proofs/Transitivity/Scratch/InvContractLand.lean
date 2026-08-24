import BorrowCheck.BC.Proofs.Transitivity.Scratch.InvContractServe

/-!
  BorrowCheck.BC.Proofs.Transitivity.Scratch.InvContractLand —
  ⭐ `laneInv`'s **landing kit**.  Successor to the now-frozen
  `Scratch/InvContractServe.lean`.

  ENTRY 28 classified 27 reduction-proved negatives against L2's firing domain
  and found **0 deaths**, with **two** left as *"proof repair, statement true"*
  candidates:

  * `ArmMatrix.cMismatch_asLoanCancelBlk`
  * `EleventhViewsDecline.d14_asLoanCancelBlk`

  ⭐⭐ This module **resolves both to category (i) — untouched — by machine
  check rather than by argument**, so L2's blast-radius profile becomes exact:
  **0 deaths, 0 repairs, 0 channel-2 casualties.**

  ⛔ Nothing here edits `Step/Loans.lean` or `Step/BlockCancel.lean`.
  No `sorry`, no `axiom`, no `native_decide`.
-/

namespace BorrowCheck.BC
namespace InvContractLand

open InvContractRow InvContractServe

variable {D : DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx}

/-! ## §1 — candidate 1: `ArmMatrix.cMismatch`

`ArmMatrix.gMismatch = Gen.base (.invariant (.mutLoan …) (.mutLoanSame …))`
(`ArmMatrix.lean:93`), so `cMismatch` is an **invariant `base` × `base`** pair
with `.mutLoan` endpoints.

* **L2** — `Gen.contractShrBlk?` requires `0 < h.declSize`; `h` is a `Gen.base`,
  whose `declSize` is `0`. ⛔ **Fails at the first guard; the polarity match is
  never reached.**
* **L1** — the widened `SubtypeVT.pairContract?` fires only when **both**
  directions contract. §1.1 shows the forward direction does not, **under the
  WIDEST row set I have built**. -/

/-- ⭐ **The forward half of `cMismatch`'s pair does not contract**, even under
    the wide `(supplies-Forgettable, gate)` family: a `mutLoan` congruence
    supplies no `ForgettableT` at the pair's left endpoint, and a `mutLoan`
    congruence is not a forget gate. -/
theorem mismatch_fwd_no_contract {a m b : Value} {α β γ : Option Lifetime}
    {τ τ' τ'' : Value} (hD : D.WellFormed) (hwa : a.WellFormed D Δ)
    (hv : a = .mutLoan α τ) (hv' : m = .mutLoan β τ')
    (hle : LftLe Γ α β) (hin : SubtypeT D Δ Γ τ τ')
    (hw : m = .mutLoan β τ') (hw' : b = .mutLoan γ τ'')
    (hle' : LftLe Γ β γ) (hin' : SubtypeT D Δ Γ τ' τ'') :
    pairContractG? hD hwa (SubtypeT.mutLoan hv hv' hle hin)
      (SubtypeT.mutLoan hw hw' hle' hin') = none :=
  rfl

/-- ⇒ ⭐⭐ **the invariant lift declines on `cMismatch`'s pair**, so
    `ArmMatrix.cMismatch_asLoanCancelBlk` is **category (i)** for L1 as well as
    for L2: not a death, and not even a proof repair. -/
theorem mismatch_inv_declines {a m b : Value} {α β γ : Option Lifetime}
    {τ τ' τ'' : Value} (hD : D.WellFormed) (hwa : a.WellFormed D Δ)
    (hv : a = .mutLoan α τ) (hv' : m = .mutLoan β τ')
    (hle : LftLe Γ α β) (hin : SubtypeT D Δ Γ τ τ')
    (hw' : b = .mutLoan γ τ'') (hle' : LftLe Γ β γ)
    (hin' : SubtypeT D Δ Γ τ' τ'')
    (g₁ : SubtypeT D Δ Γ m a) (h₁ : SubtypeT D Δ Γ b m) :
    pairContractInvG hD hwa (SubtypeT.mutLoan hv hv' hle hin) g₁
      (SubtypeT.mutLoan hv' hw' hle' hin') h₁ = none :=
  pairContractInvG_eq_none_of_fwd_none hD hwa _ g₁ _ h₁
    (mismatch_fwd_no_contract hD hwa hv hv' hle hin hv' hw' hle' hin')

/-! ## §2 — candidate 2: `EleventhViewsDecline`

Its `pairContractBlk?_none` is proved through
`Gen.asShrBorrowF?_eq_none_of_src_ne` — **the block's source is not a shared
borrow**. ⇒ `Gen.contractShrBlk?`'s `Option.bind h.asShrBorrowF?` is `none`
**before** `cases g`, so L2's invariant arm is unreachable. ⭐ That is the
`bind`-precedes-`cases` argument of ENTRY 28, and it needs no new theorem: the
existing `Gen.contractShrBlk?_eq_none_of_noShrBorrow` **is** the proof, and it is
one my change provably does not touch (ENTRY 29 §2).

⭐ For L1, its pair is a `mutLoan` congruence against a `mutLoanRight`
introduction; §1.1 already covers the left element, and `mutLoanRight` is not a
forget gate, so no new row applies in either orientation. -/

/-- ⭐ **A `mutLoanRight` introduction on the right is not a gate**, so the wide
    family declines whatever the left element is — the second candidate's shape,
    generalised. -/
theorem mutLoanRight_right_no_contract {a m b : Value} {α : Option Lifetime}
    {τ' : Value} (hD : D.WellFormed) (hwa : a.WellFormed D Δ)
    (hg : SubtypeT D Δ Γ a m) (hv : m = m) (hv' : b = .mutLoan α τ')
    (hin : SubtypeT D Δ (Γ.kill α) m τ') (hf : ForgettableT D Δ Γ true m) :
    gateReplayRow? hD hwa hg (SubtypeT.mutLoanRight hv hv' hin hf) = none := by
  unfold gateReplayRow?
  cases leftForget? hg <;> rfl

#print axioms mismatch_fwd_no_contract
#print axioms mismatch_inv_declines
#print axioms mutLoanRight_right_no_contract

end InvContractLand
end BorrowCheck.BC
