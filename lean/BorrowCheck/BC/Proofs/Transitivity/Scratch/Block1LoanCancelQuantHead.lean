import BorrowCheck.BC.Proofs.Transitivity.Scratch.Block1LoanCancelClosure

/-! # ⭐ The closure theorem at `Nonempty`, in the cover slot's shape

laneDemand's `QuantE.Subtype.transOfQuantHeadClosure` (`-w3`) settled that the
reconciled cover's abstract state-arm slot accepts a **head-quantified** family
predicate, and that its provider obligation may be discharged from a
`Nonempty`-valued closure theorem via `QuantE.runOfNonempty`.  ⛔ It explicitly
does **not** want an `Option`-valued `compose…` plus a `…_isSome`: that would
reinstate "prove it returned `some`" one level down.

This module states this lane's closure result in exactly that form:

```lean
AdmittedState.LoanCancelHeadQuant s                       -- the E₁ slot value
nonempty_subtypeVT_of_loanCancelHeadQuant :               -- the runOfNonempty input
  ∀ s, LoanCancelHeadQuant s → Nonempty (SubtypeVT D Δ s.Γ s.p s.a s.b)
```

The head is existentially bound and constrained **only** by the class
`Gen.IsIntro g ∨ g.asMutLoanRightLast?.isSome = true`, so this is not a
disjunction over a finite list of constructors; and by
`Block1LoanCancelClosure.loanIntroEndReads_single_iff` that class is *exactly*
the three chain end-readers the three `LoanCancelInteriorData` arms consume.

⚠⚠ **ONE DISCREPANCY THE MERGE OWNER MUST SEE.**  laneDemand's
`QuantE.AdmittedState.HeadQuantFamily` binds `s.c = GenChain.cons g rest` — the
state's **original** chain.  Every block-1 arm, including
`composeInteriorLoanCancel`, dispatches on `s.w.1`, the **normalised** chain, and
`s.w.1` is `normaliseFullFlip`'s output, so it may differ from `s.c` in length,
element order and element content.  A family predicate written on `s.c` is
therefore **not** servable by any of these arms without a transport nobody has
built.  The predicate below is written on `s.w.1` for that reason.  ⇒ laneDemand
should re-point `HeadQuantFamily` at `s.w.1`; the change is one field and does
not affect the three facts that module proves, since none of them inspects the
chain.
-/

namespace BorrowCheck.BC
namespace Block1LoanCancelQuantHead

variable {D : DeclCtx} {Δ : TyVarCtx}

/-! ## §1 — the slot value -/

/-- ⭐ **The head-quantified loan-cancellation family, as a state predicate.**

`Head` is the loan-introduction class — quantified, not enumerated — and `Body`
is "an elimination-closed loan run".  Both the head element and the intermediate
endpoint are existentially bound, so no finite disjunction over constructors is
involved.

⚠ Read on `s.w.1`, the **normalised** chain; see the module docstring. -/
def AdmittedState.LoanCancelHeadQuant (s : AdmittedState D Δ) : Prop :=
  ∃ (hp : s.p = .covariant) (m : Value)
    (g : Gen D Δ s.Γ .covariant s.a m)
    (rest : GenChain D Δ s.Γ .covariant m s.b),
    (Gen.IsIntro g ∨ g.asMutLoanRightLast?.isSome = true) ∧
    Block1LoanCancelClosure.GenChain.LoanRunDeadLeft rest ∧
    (hp ▸ s.w.1) = GenChain.cons g rest

/-! ## §2 — the certificate, at `Nonempty` -/

/-- The family carries the cancellation certificate — the closure theorem,
transported onto the state. -/
theorem nonempty_loanCancelInteriorData_of_headQuant (s : AdmittedState D Δ)
    (hp : s.p = .covariant) (h : AdmittedState.LoanCancelHeadQuant s) :
    Nonempty ((hp ▸ s.w.1).LoanCancelInteriorData) := by
  obtain ⟨hp', m, g, rest, hhead, hrun, heq⟩ := h
  have hpp : hp = hp' := rfl
  subst hpp
  rw [heq]
  exact Block1LoanCancelClosure.nonempty_loanCancelInteriorData_of_reads
    (GenChain.single g) rest
    (Block1LoanCancelClosure.loanIntroEndReads_of_headIsLoanIntroP g rest hhead)
    hrun

/-- ⭐⭐ **The closure theorem in the slot's shape.**  This is *exactly*
`QuantE.runOfNonempty`'s input type at `E := LoanCancelHeadQuant`, so

```lean
QuantE.Subtype.transOfQuantHeadClosure … (Hclosure := nonempty_subtypeVT_of_loanCancelHeadQuant) …
```

typechecks once the slot's family is read on `s.w.1` (module docstring).

⛔ No `Option`, no `_isSome`, no derivation, no measure, no fuel and no key
escapes into the statement: the arm's `Option` is opened *here*, once, by its own
`composeInteriorLoanCancel_isSome`, and never appears in the interface. -/
theorem nonempty_subtypeVT_of_loanCancelHeadQuant (s : AdmittedState D Δ)
    (h : AdmittedState.LoanCancelHeadQuant s) :
    Nonempty (SubtypeVT D Δ s.Γ s.p s.a s.b) := by
  obtain ⟨hp, m, g, rest, hhead, hrun, heq⟩ := h
  rcases s with ⟨Γ, p, a, b, hD, hwa, hwb, c, hr, hf, w, hw, rec⟩
  dsimp at hp
  subst p
  have hd : Nonempty (w.1.LoanCancelInteriorData) := by
    rw [show w.1 = GenChain.cons g rest from heq]
    exact Block1LoanCancelClosure.nonempty_loanCancelInteriorData_of_reads
      (GenChain.single g) rest
      (Block1LoanCancelClosure.loanIntroEndReads_of_headIsLoanIntroP g rest
        hhead)
      hrun
  exact ⟨(Block1InteriorLoanCancelArm.composeInteriorLoanCancel hwa hwb c hr hf
    w rec (Classical.choice hd)).get
    (Block1InteriorLoanCancelArm.composeInteriorLoanCancel_isSome hwa hwb c hr
      hf w rec (Classical.choice hd))⟩

/-! ## §3 — the two known refuting families are members

⭐ Both W4's and W6's witnesses satisfy the *same* family predicate, differing
only in the head element supplied — which is the whole point of quantifying it. -/

/-- The family is inhabited by any chain of the refuters' shape, at any head in
the class.  Stated on the chain rather than the state so that it needs no
`AdmittedState` (whose `hw` is a computed normalisation). -/
theorem headQuant_shape_of_head_of_run {Γ : LftCtx} {a m b : Value}
    (g : Gen D Δ Γ .covariant a m) (rest : GenChain D Δ Γ .covariant m b)
    (hhead : Gen.IsIntro g ∨ g.asMutLoanRightLast?.isSome = true)
    (hrun : Block1LoanCancelClosure.GenChain.LoanRunDeadLeft rest) :
    Nonempty ((GenChain.cons g rest).LoanCancelInteriorData) :=
  Block1LoanCancelClosure.nonempty_loanCancelInteriorData_of_reads
    (GenChain.single g) rest
    (Block1LoanCancelClosure.loanIntroEndReads_of_headIsLoanIntroP g rest hhead)
    hrun

end Block1LoanCancelQuantHead
end BorrowCheck.BC

section Audit
#print axioms BorrowCheck.BC.Block1LoanCancelQuantHead.AdmittedState.LoanCancelHeadQuant
#print axioms BorrowCheck.BC.Block1LoanCancelQuantHead.nonempty_loanCancelInteriorData_of_headQuant
#print axioms BorrowCheck.BC.Block1LoanCancelQuantHead.nonempty_subtypeVT_of_loanCancelHeadQuant
#print axioms BorrowCheck.BC.Block1LoanCancelQuantHead.headQuant_shape_of_head_of_run
end Audit
