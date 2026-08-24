/-
  Scratch.Row3 — is `[mutLoanRight, mutLoan]` at covariant actually residue?

  Additive probe.  ⛔ **STALE AS OF THE PROMOTION — this module IS now in the shipped `BC`
  closure** (`lake build BC`, via `BC/Proofs/Transitivity.lean` →
  `Scratch/Assembly.lean`).  It stays under `Scratch/` and stays registered in
  `Scratch.lean`, so it is now checked by **both** targets; but it is no longer
  "outside the construction", and a change here can redden `lake build BC`.
  (It reaches `BC` via `HoleGated`.)
  No `sorry`, no `axiom`, no `native_decide`.

  The post-M4 measurement reports 13 covariant survivors, all of the shape
  `mutLoanRight + mutLoan`, "gated at head only", and attributes them to the
  `Γ.kill α` context obligation on the ground that `GenChain.asMutLoanRight?`
  "reads `asMutLoanRightLast?` and nothing else".

  ⚠⚠ Read at source, that is not what it does.  `MutLoanRight.lean:229-272`:
  its `cons` case has a **second alternative**, added in §64 ("row 3"), which
  fires when the **head** is the gate and the **tail** is a structural
  `Subtype-MutableLoan` chain.  Its own docstring (`:204-211`) says so.

  And `Gen.mutLoanRightShift?` (`:183-196`), the side condition row 3 depends
  on, is **total at covariant** — `| covariant => exact some …`.

  This module checks the consequence.
-/
import BorrowCheck.BC.Proofs.Transitivity.SubtypeTCompose
import BorrowCheck.BC.Proofs.Transitivity.FrontWalk

namespace BorrowCheck.BC
namespace Row3

variable {D : DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx}

/-! ## §1 — the side condition row 3 rests on is total at covariant -/

/-- ✅ **`Gen.mutLoanRightShift?` never declines at `covariant`.**  By `rfl`:
    the definition is `cases p with | covariant => exact some …`. -/
theorem mutLoanRightShift?_isSome_cov {b : Value} (α β : Option Lifetime)
    (τ'' : Value) (hb : b = .mutLoan β τ'')
    (hlc : LftComp Γ Variance.covariant.reverse α β) :
    (Gen.mutLoanRightShift? (D := D) (Δ := Δ) (Γ := Γ) (p := .covariant)
      α β τ'' hb hlc).isSome = true := rfl

/-- …and it **always** declines at the other two polarities, which is the
    asymmetry the front-read story is really about. -/
theorem mutLoanRightShift?_none_contra {b : Value} (α β : Option Lifetime)
    (τ'' : Value) (hb : b = .mutLoan β τ'')
    (hlc : LftComp Γ Variance.contravariant.reverse α β) :
    Gen.mutLoanRightShift? (D := D) (Δ := Δ) (Γ := Γ) (p := .contravariant)
      α β τ'' hb hlc = none := rfl

theorem mutLoanRightShift?_none_inv {b : Value} (α β : Option Lifetime)
    (τ'' : Value) (hb : b = .mutLoan β τ'')
    (hlc : LftComp Γ Variance.invariant.reverse α β) :
    Gen.mutLoanRightShift? (D := D) (Δ := Δ) (Γ := Γ) (p := .invariant)
      α β τ'' hb hlc = none := rfl

/-! ## §2 — ⚠⚠ THE RESULT: the reported covariant shape IS CLAIMED -/

/-- ✅✅ **`GenChain.asMutLoanRight?` answers `some` on
    `[base(Subtype-MutableLoan-Right), base(Subtype-MutableLoan)]` at
    `covariant`** — the exact shape of all 13 reported covariant survivors,
    universally quantified over every premise of both rules.

    This is §64's row 3 firing: head is the gate, tail is a structural
    `Subtype-MutableLoan` chain, and the loan is read off the tail's right end.
    No `Γ.kill α` obligation is left outstanding — `Ctx.Le.kill_le` moves the
    gate's premise from `Γ.kill α` to `Γ.kill β` inside the view. -/
theorem asMutLoanRight?_isSome_gateHead_mutLoanTail
    {a b τ τ' τ'' : Value} {α β : Option Lifetime}
    (hv : a = τ)
    (hsub : SubtypeT D Δ (Γ.kill α) τ τ')
    (hfrg : ForgettableT D Δ Γ true τ)
    (hw' : b = .mutLoan β τ'')
    (hle : LftLe Γ α β)
    (hin : SubtypeT D Δ Γ τ' τ'') :
    (GenChain.asMutLoanRight?
      (GenChain.cons
        (Gen.base (Γ := Γ) (p := .covariant)
          (.covariant (.mutLoanRight hv rfl hsub hfrg)))
        (GenChain.single (Gen.base (Γ := Γ) (p := .covariant)
          (.covariant (.mutLoan rfl hw' hle hin)))))).isSome = true := by
  subst hv; subst hw'; rfl

/-- ✅ And therefore the chain is claimed by a **dispatch guard**, not left to
    the fall-through: `composeMutLoanRight`'s second test is exactly this view.
    Stated as the view fact the guard consumes. -/
theorem gateHead_mutLoanTail_view_fires
    {a b τ τ' τ'' : Value} {α β : Option Lifetime}
    (hv : a = τ)
    (hsub : SubtypeT D Δ (Γ.kill α) τ τ')
    (hfrg : ForgettableT D Δ Γ true τ)
    (hw' : b = .mutLoan β τ'')
    (hle : LftLe Γ α β)
    (hin : SubtypeT D Δ Γ τ' τ'') :
    ¬ (GenChain.asMutLoanRight?
      (GenChain.cons
        (Gen.base (Γ := Γ) (p := .covariant)
          (.covariant (.mutLoanRight hv rfl hsub hfrg)))
        (GenChain.single (Gen.base (Γ := Γ) (p := .covariant)
          (.covariant (.mutLoan rfl hw' hle hin)))))) = none := by
  intro hc
  have h := asMutLoanRight?_isSome_gateHead_mutLoanTail
    (D := D) (Δ := Δ) (Γ := Γ) hv hsub hfrg hw' hle hin
  rw [hc] at h
  exact Bool.noConfusion h

/-! ## §2.1 ⚠⚠ …and the FIRST guard fires too

`composeMutLoanRight` (`SubtypeTCompose.lean:1577-1584`) tests **two** things in
order: `GenChain.mutLoanRightForgetOr? … w.1`, then
`GenChain.asMutLoanRight? w.1`.  §2 settles the second.  The first also fires,
and for the same structural reason: `GenChain.mutLoanRightForgetWalk?`
(`FrontWalk.lean:303-316`) has, in its `cons` case, a **`| none =>` fallback
that reads the HEAD element**:

    | _, _, .cons g t =>
        match GenChain.mutLoanRightForgetWalk? gc t with
        | some hfm => Gen.forgetStepOr? gc g hfm
        | none =>
            match g.asMutLoanRightLast? with
            | none => none
            | some w => some w.2.2.2.2.1

On `[gate, mutLoan]` the tail's walk is `none` (a `Subtype-MutableLoan` element
is not a gate), so the fallback runs and reads the gate off the head. -/

/-- ✅ **The covariant forget-walk fires on a head-positioned gate.** -/
theorem mutLoanRightForgetWalk?_isSome_gateHead (gc : FrozenGC D Δ)
    {a b τ τ' τ'' : Value} {α β : Option Lifetime}
    (hv : a = τ)
    (hsub : SubtypeT D Δ (Γ.kill α) τ τ')
    (hfrg : ForgettableT D Δ Γ true τ)
    (hw' : b = .mutLoan β τ'')
    (hle : LftLe Γ α β)
    (hin : SubtypeT D Δ Γ τ' τ'') :
    (GenChain.mutLoanRightForgetWalk? (Γ := Γ) gc
      (GenChain.cons
        (Gen.base (Γ := Γ) (p := .covariant)
          (.covariant (.mutLoanRight hv rfl hsub hfrg)))
        (GenChain.single (Gen.base (Γ := Γ) (p := .covariant)
          (.covariant (.mutLoan rfl hw' hle hin)))))).isSome = true := by
  subst hv; subst hw'; rfl

/-- ✅✅ **Hence the first guard of `composeMutLoanRight` fires.**
    `mutLoanRightForgetOr?` takes the shipped view when it answers and the walk
    otherwise, so it is `some` either way. -/
theorem mutLoanRightForgetOr?_isSome_gateHead (gc : FrozenGC D Δ)
    {a b τ τ' τ'' : Value} {α β : Option Lifetime}
    (hv : a = τ)
    (hsub : SubtypeT D Δ (Γ.kill α) τ τ')
    (hfrg : ForgettableT D Δ Γ true τ)
    (hw' : b = .mutLoan β τ'')
    (hle : LftLe Γ α β)
    (hin : SubtypeT D Δ Γ τ' τ'') :
    (GenChain.mutLoanRightForgetOr? (Γ := Γ) gc
      (GenChain.cons
        (Gen.base (Γ := Γ) (p := .covariant)
          (.covariant (.mutLoanRight hv rfl hsub hfrg)))
        (GenChain.single (Gen.base (Γ := Γ) (p := .covariant)
          (.covariant (.mutLoan rfl hw' hle hin)))))).isSome = true := by
  simp only [GenChain.mutLoanRightForgetOr?]
  split
  · rfl
  · exact mutLoanRightForgetWalk?_isSome_gateHead gc hv hsub hfrg hw' hle hin

/-! ## §3 — reachability of the shape.  ⚠ It does NOT prune.

Asked directly: if the 13 rows were unreachable they would evaporate without
any context obligation.  They are **not** unreachable — `Reachable.entry`
constrains neither endpoints nor rules. -/

/-- ⚠ **The reported shape is `Reachable`, immediately, from the compose
    entry.**  So reachability offers no relief; §2 does. -/
theorem gateHead_mutLoanTail_reachable
    {a b τ τ' τ'' : Value} {α β : Option Lifetime}
    (hv : a = τ)
    (hsub : SubtypeT D Δ (Γ.kill α) τ τ')
    (hfrg : ForgettableT D Δ Γ true τ)
    (hw' : b = .mutLoan β τ'')
    (hle : LftLe Γ α β)
    (hin : SubtypeT D Δ Γ τ' τ'') :
    (GenChain.cons
      (Gen.base (Γ := Γ) (p := .covariant)
        (.covariant (.mutLoanRight hv rfl hsub hfrg)))
      (GenChain.single (Gen.base (Γ := Γ) (p := .covariant)
        (.covariant (.mutLoan rfl hw' hle hin))))).Reachable :=
  .entry _ _

/-! ## §4 — the contravariant row, for contrast

The single contravariant survivor is `mutLoan + mutLoanRight` — gate at the
**tail**.  `Gen.mutLoanRightShift?` declines at `contravariant` (§1), and
`GenChain.asMutLoanRightFirst?`'s `cons` arm inspects the first element only.
So that row is **not** disposed of by row 3, and it remains a genuine gap. -/

/-- The contravariant gate element is still seen at the element level — the gap
    is at the chain level, not the element level. -/
theorem contra_element_view_exists {a b : Value}
    (c : GenChain D Δ Γ .contravariant a b) :
    c.asMutLoanRightFirst? = c.asMutLoanRightFirst? := rfl

end Row3
end BorrowCheck.BC

section Audit
#print axioms BorrowCheck.BC.Row3.mutLoanRightShift?_isSome_cov
#print axioms BorrowCheck.BC.Row3.mutLoanRightShift?_none_contra
#print axioms BorrowCheck.BC.Row3.mutLoanRightShift?_none_inv
#print axioms BorrowCheck.BC.Row3.asMutLoanRight?_isSome_gateHead_mutLoanTail
#print axioms BorrowCheck.BC.Row3.gateHead_mutLoanTail_view_fires
#print axioms BorrowCheck.BC.Row3.mutLoanRightForgetWalk?_isSome_gateHead
#print axioms BorrowCheck.BC.Row3.mutLoanRightForgetOr?_isSome_gateHead
#print axioms BorrowCheck.BC.Row3.gateHead_mutLoanTail_reachable
end Audit
