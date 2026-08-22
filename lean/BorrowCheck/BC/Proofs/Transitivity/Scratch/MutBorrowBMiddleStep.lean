import BorrowCheck.BC.Proofs.Transitivity.Scratch.MutBorrowBlkChain

/-!
# ⚠⚠ No-regression for the repointed `flip` arm

**The requested "middle step" already exists and is SHIPPED**:
`Gen.asMutBorrowB?_isSome_of_asMutBorrow?` (`Step/Loans.lean:1412`), with exactly
the statement asked for, used in three `Scratch` modules.  It did not time out.

⚠⚠ **But its `flip` and `both` arms are VACUOUS**, and its own comment says so:

> *"the hypothesis is **vacuous** here: `Gen.asMutBorrow?` has no `flip` arm."*

So the composite `asMutBorrow? ⟹ asMutBorrowBlk?` carries **no content on a
`flip` element**.  It is still the right tool — but applied to the **peeled
child** `g₀`, not to the flip itself.  §2 states the obligation the repointed
arm actually has, and §3 shows it is not vacuous.
-/

namespace BorrowCheck.BC

/-! ## §1 — the composite, on an arbitrary element -/

/-- ✅ *Statement*: whatever the narrow mutable-borrow view accepts, the block
    view accepts.  Middle step shipped, last step mine. -/
theorem Gen.asMutBorrowBlk?_isSome_of_asMutBorrow? {D : DeclCtx} {Δ : TyVarCtx}
    {Γ : LftCtx} {p : Variance} {a b : Value} (g : Gen D Δ Γ p a b)
    (h : g.asMutBorrow?.isSome = true) : g.asMutBorrowBlk?.isSome = true :=
  Gen.asMutBorrowBlk?_isSome_of_B g (Gen.asMutBorrowB?_isSome_of_asMutBorrow? g h)

/-! ## §2 — ⚠⚠ what the repointed `flip` arm actually owes

My `Gen.asMutBorrowBlk?` delegates its `flip` arm to `(Gen.flip g₀).asMutBorrowB?`.
`asMutBorrowB?` falls through to `Gen.asMutBorrowF?`, whose `flip` arm reads
`g₀.asMutBorrow?`.  So the delegation accepts a flip **exactly** when the peeled
child is read by the *narrow* view. -/

/-- ⚠⚠ **The bridge.**  *Statement*: the delegation accepts `Gen.flip g₀` if and
    only if the narrow view accepts the peeled child `g₀`.  This is what pins the
    obligation: it is about `g₀`, not about the flip. -/
theorem Gen.asMutBorrowB?_flip_isSome {D : DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx}
    {p : Variance} {a b : Value} (g₀ : Gen D Δ Γ p a b) :
    (Gen.flip g₀).asMutBorrowB?.isSome = g₀.asMutBorrow?.isSome := by
  cases hg : g₀.asMutBorrow? <;>
    simp only [Gen.asMutBorrowB?, Gen.asMutBorrowF?, hg] <;> rfl

/-- ⚠⚠⚠ **THE NO-REGRESSION THEOREM for the repointed `flip` arm.**

    *Statement*: if the **delegation** accepts `Gen.flip g₀` — i.e. if
    `(Gen.flip g₀).asMutBorrowB?` is `some` — then the **peeled child** is
    accepted by the block view, `g₀.asMutBorrowBlk?.isSome = true`.

    That is precisely the hypothesis a recursion on `g₀` needs in order to
    accept everything the delegation accepted. -/
theorem Gen.asMutBorrowBlk?_of_flip_delegation {D : DeclCtx} {Δ : TyVarCtx}
    {Γ : LftCtx} {p : Variance} {a b : Value} (g₀ : Gen D Δ Γ p a b)
    (h : (Gen.flip g₀).asMutBorrowB?.isSome = true) :
    g₀.asMutBorrowBlk?.isSome = true :=
  Gen.asMutBorrowBlk?_isSome_of_asMutBorrow? g₀
    ((Gen.asMutBorrowB?_flip_isSome g₀) ▸ h)

/-! ## §3 — ⚠ the controls: is any of this vacuous? -/

/-- ⚠ **Vacuity control, negative half.**  *Statement*: on a `flip` element the
    shipped middle step's hypothesis is UNSATISFIABLE — `Gen.asMutBorrow?` has no
    `flip` arm.  So the composite of §1 says nothing about a flip *directly*. -/
theorem Gen.asMutBorrow?_flip_eq_none {D : DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx}
    {p : Variance} {a b : Value} (g₀ : Gen D Δ Γ p a b) :
    (Gen.flip g₀).asMutBorrow? = none := rfl

/-- ✅ **Vacuity control, positive half.**  *Statement*: the obligation of §2 IS
    satisfiable — on a `base` peeled child the delegation's acceptance is exactly
    `descMutBorrow?`'s, which is inhabited whenever the derivation descends a
    mutable borrow.  So `asMutBorrowBlk?_of_flip_delegation` has content. -/
theorem Gen.asMutBorrowB?_flip_base_isSome {D : DeclCtx} {Δ : TyVarCtx}
    {Γ : LftCtx} {p : Variance} {a b : Value} (h₀ : SubtypeVT D Δ Γ p a b) :
    (Gen.flip (Gen.base h₀)).asMutBorrowB?.isSome = h₀.descMutBorrow?.isSome := by
  rw [Gen.asMutBorrowB?_flip_isSome]
  cases hd : h₀.descMutBorrow? <;> simp [Gen.asMutBorrow?, hd]

end BorrowCheck.BC

section AxiomAudit
open BorrowCheck.BC in
#print axioms BorrowCheck.BC.Gen.asMutBorrowBlk?_isSome_of_asMutBorrow?
#print axioms BorrowCheck.BC.Gen.asMutBorrowB?_flip_isSome
#print axioms BorrowCheck.BC.Gen.asMutBorrowBlk?_of_flip_delegation
#print axioms BorrowCheck.BC.Gen.asMutBorrow?_flip_eq_none
#print axioms BorrowCheck.BC.Gen.asMutBorrowB?_flip_base_isSome
end AxiomAudit
