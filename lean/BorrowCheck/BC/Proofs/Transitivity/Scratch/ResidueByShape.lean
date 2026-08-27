import BorrowCheck.BC.Proofs.Transitivity.Scratch.RefutationBlocked

/-! # ⭐⭐⭐ THE RESIDUE, SHAPE BY SHAPE — a **CLOSED** enumeration

`MissingArmMutLoanRight.MutLoanRightSourceForgettable` concludes
`ForgettableT D Δ Γ true a` for an **arbitrary** source value `a`.  Addendum 38
retracted an over-generalisation: only `a = .cons …` had been examined.  This
module closes the enumeration.

## ⛔ FIRST CORRECTION — the enumeration's own arity

The count relayed as *"nine shapes"* (and written by this lane as *"eight
unexamined + `cons`"*) is **wrong**.  `Value` has **ELEVEN** constructors —
`lit · var · tuple · mutBorrow · shrBorrow · mutLoan · shrLoan · box · adt ·
cons · bot` (`Value.HeadTag`, `Proofs/SubstDecl.lean`, enumerated not counted).
⚠ *An enumeration whose arity is wrong is not closed, whatever it contains.*

## ⚠ THE CHEAP NARROWING, ASKED FIRST — and it ⛔ **DOES NOT** collapse the table

⛔⛔ **Both narrowing claims a first draft of this module made were RETRACTED in
review. Neither holds.**

* **Does the view firing constrain `a`?**  ⛔ **The draft said "no". FALSE.**
  `GenChain.asMutLoanRight?`'s payload carries the content chain
  `{ c' : GenChain D Δ (Γ.kill α) p a τ' // … }`, which is **indexed by `a`**;
  and a covariant chain induces endpoint compatibility (`ForgetBack.lean`), so
  the source is constrained *semantically* even with no equation `a = …` in the
  payload.  ✅ **Supportable**: the view supplies **no direct source-shape
  equation** — ⛔ not that `a` is unconstrained.
* **Does the walk declining cut rows?**  ⛔ **The draft said it cuts three via
  `forgetShape?`. NOT ESTABLISHED.**  The residue assumes
  `GenChain.mutLoanRightForgetOr? … w.1 = none`, ⛔ not `forgetBack … = none`;
  the mutable-loan-right walkers recurse **tail-first** and can decline before
  `forgetBack` is ever entered at the chain's source, so `forgetShape?` need
  never be evaluated there.  A genuine cut needs
  `view.isSome = true → walk = none → forgetShape? a = none`; ⛔ **no such
  theorem exists here.**

⇒ ⭐ **The table below rests on NO narrowing at all** — every row is decided by
its own rule.  ⚠ Rows 1–3 close because their conclusion is **inhabited
outright**, ⛔ *not* because the hypotheses exclude them: *vacuous* and *proved*
discharge the same obligation and mean opposite things for the arm.

## ⭐⭐ THE RESULT — a closed eleven-row table

| # | shape of `a` | verdict | reduces to |
|---|---|---|---|
| 1 | `.bot _` | ✅ **CLOSED** | — (`Forgettable-Bot`, no premise) |
| 2 | `.lit _` | ✅ **CLOSED** | — (`Forgettable-Literal`) |
| 3 | `.shrBorrow _ _` | ✅ **CLOSED** | — (`Forgettable-SharedBorrow`) |
| 4 | `.box τ` | ⭐ **ONE-STEP SUBTERM** | the residue at `τ` |
| 5 | `.tuple τs` | ⭐ **ONE-STEP SUBTERM** | the residue at each `τs[i]` |
| 6 | `.mutLoan β τ` | ⭐ **ONE-STEP SUBTERM** | the residue at `τ` — ⭐ `(inside = true ∨ LftDead Γ β)` is **FREE**, the residue fixing `inside := true` |
| 7 | `.shrLoan β τ` | ⭐ **ONE-STEP SUBTERM** | likewise, side condition **FREE** |
| 8 | `.cons T n αs τs υs` | ⭐ **ONE-STEP SUBTERM** | the residue at each field `υs[k]` (`MissingArmMutLoanRight` §7, one parameter after `RefutationBlocked` §1) |
| 9 | `.adt T αs τs` | ⚠⚠ **MIXED** | ⛔ *not* an external leaf: **both** routes need `ForgettableT` families **as well as** premises about `D` **and `Γ`**.  ⛔⛔ And `-Struct`'s field types are **NOT** guaranteed smaller than the source |
| 10 | `.var name` | ⚠ **EXTERNAL — `Δ`** | `TyVarForget Δ name inside'`, a fact about the type-variable context alone |
| 11 | `.mutBorrow β τ_p τ_c` | ⛔⛔ **SUBTYPING** | a `SubtypeT` premise |

3 closed · 5 one-step · 1 mixed · 1 external · 1 subtyping = **11**. ✅ Closed.

## ⭐⭐ THE ONE HEADLINE THIS MODULE ACTUALLY SUPPORTS

> **Among `ForgettableT`'s constructors, ONLY the two mutable-borrow ones —
> `Forgettable-MutableBorrow` and `-MutableBorrow-Endable` — carry a direct
> `SubtypeT` premise.**

⭐ That is exactly the pair `Proofs/Transitivity.lean` names as the reason
`Forgettable.of_subtype` must be proved *after* `Subtype.trans`: *"they carry a
subtyping premise between the borrow's current and promise types, which has to be
composed with the two sides of `Subtype-MutableBorrow` — so this statement
depends on transitivity."*  ⇒ it is why `MutLoanRightSourceForgettable` keeps
`rec` as a parameter.

⛔⛔ **RETRACTED, kept visible**: the draft concluded *"the circularity is
localised to one of eleven shapes; ten admit a non-circular route."*  ⛔ **Does
not follow.**  Rows 4–9 are **containers** — their recursion can reach a mutable
borrow from any of them — so a `SubtypeT` obligation is **not** confined to a
top-level `.mutBorrow`.  ⭐ The boxed statement is about **immediate
constructors**, ⛔ not about routes.

⭐⭐ **A finding that survives the retraction, and it prices the fix**: row 9b's
`Forgettable-Struct` field types are **not** guaranteed smaller than the folded
ADT they come from (recorded in `Proofs/StrongEnd/Transport.lean`).  ⇒ any future
termination argument for a `forgetBack` clause meets a **real obstacle at that
row**, independent of the circularity question.

## ⚠ WHAT THIS IS AND IS NOT

✅ Each row below is a **machine-checked reduction**: the constructor application
that discharges that shape *given its own premises*.
⛔ **This does NOT prove the residue.**  Rows 4–9 reduce to the residue at
sub-values — ⛔ with **no** termination argument supplied, and ⛔ with **no**
theorem threading the residue's chain/view/walk hypotheses down to them — and
rows 9–11 reduce to premises **nobody has been shown to supply**.
⚠ Every claim above is backed by a declaration below or explicitly marked
**RETRACTED**.  ⛔ The narrowing section now asserts nothing.
-/

namespace BorrowCheck.BC
namespace ResidueByShape

variable {D : DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx}

/-! ## §1 — ROWS 1–3: ✅ **CLOSED**, hypotheses unused

⭐ Stronger than vacuity: the conclusion is inhabited outright, so these rows
close whether or not the residue's antecedents are satisfiable at them. -/

/-- Row 1 — `Subtype`'s bottom value. -/
def residue_bot (τ : Value) : ForgettableT D Δ Γ true (.bot τ) :=
  .bot rfl

/-- Row 2 — a literal. -/
def residue_lit (l : Literal.Ty) : ForgettableT D Δ Γ true (.lit l) :=
  .lit rfl

/-- Row 3 — a shared borrow. -/
def residue_shrBorrow (β : Option Lifetime) (τ : Value) :
    ForgettableT D Δ Γ true (.shrBorrow β τ) :=
  .shrBorrow rfl

/-! ## §2 — ROWS 4–8: ⭐ **STRUCTURAL** — the residue at strictly smaller values

⚠ *Reduces to*, ⛔ not *is discharged by*: each takes the smaller instance as a
parameter.  A termination argument is **not** supplied here. -/

/-- Row 4 — a box. -/
def residue_box {τ : Value} (h : ForgettableT D Δ Γ true τ) :
    ForgettableT D Δ Γ true (.box τ) :=
  .box rfl h

/-- Row 5 — a tuple. -/
def residue_tuple {τs : List Value}
    (h : ∀ i (hi : i < τs.length), ForgettableT D Δ Γ true τs[i]) :
    ForgettableT D Δ Γ true (.tuple τs) :=
  .tuple rfl h

/-- Row 6 — a mutable loan.  ⭐ `Forgettable-MutableLoan`'s side condition
    `(inside = true ∨ LftDead Γ β)` is **free here**, because the residue fixes
    `inside := true`.  ⇒ ⛔ **no `LftDead` obligation on this row**, for any `β`. -/
def residue_mutLoan {β : Option Lifetime} {τ : Value}
    (h : ForgettableT D Δ Γ true τ) :
    ForgettableT D Δ Γ true (.mutLoan β τ) :=
  .mutLoan rfl h (Or.inl rfl)

/-- Row 7 — a shared loan.  Same freedom. -/
def residue_shrLoan {β : Option Lifetime} {τ : Value}
    (h : ForgettableT D Δ Γ true τ) :
    ForgettableT D Δ Γ true (.shrLoan β τ) :=
  .shrLoan rfl h (Or.inl rfl)

/-- Row 8 — a constructor value.  ⚠ Unlike rows 4–7 this also carries **arity**
    premises about the declaration; they come from the value's own
    `Value.WellFormed`.  The per-field family is `MissingArmMutLoanRight` §7,
    whose target half `RefutationBlocked` §1 discharges. -/
def residue_cons {T : String} {n : Nat} {αs : List (Option Lifetime)}
    {τs υs : List Value}
    (hlenα : (D.lookup T).lifetimes.length = αs.length)
    (hlenτ : (D.lookup T).typeVars.length = τs.length)
    (hn : n < (D.lookup T).constructors.length)
    (hlenυ : υs.length = ((D.lookup T).ctor n).fields.length)
    (h : ∀ k (hk : k < υs.length), ForgettableT D Δ Γ true υs[k]) :
    ForgettableT D Δ Γ true (.cons T n αs τs υs) :=
  .cons rfl hlenα hlenτ hn hlenυ h

/-! ## §3 — ROWS 9–10

⚠⚠ **Row 9 is MIXED, not external** (corrected in review): both routes need
`ForgettableT` families *as well as* premises about `D` **and `Γ`**.  ⛔⛔ And
`-Struct`'s field types are **not** guaranteed smaller than the ADT they come
from, so it is not a structural recursion in disguise either.
⚠ Row 10 **is** an external leaf: it reduces to a fact about `Δ` alone.
⛔ **Nothing in the cascade's row has been shown to supply any of these.** -/

/-- Row 9a — a folded ADT, via `Forgettable-Adt`: the declaration's forget
    clause, its lifetime condition **at `Γ`**, and a `ForgettableT` family on the
    clause-selected type arguments.

    ⭐ `Forgettable-Adt`'s flag implication `C.inside = true → inside = true` is
    **FREE here**, exactly as the loan side conditions are, because the residue
    fixes `inside := true`.  It is discharged internally by `fun _ => rfl` and
    ⛔ **not** exposed as a caller obligation — a degenerate premise left in a
    signature reads as an obligation and is not one. -/
def residue_adt {T : String} {C : ForgetClause} {αs : List (Option Lifetime)}
    {τs : List Value}
    (hlenα : (D.lookup T).lifetimes.length = αs.length)
    (hlenτ : (D.lookup T).typeVars.length = τs.length)
    (hC : (D.lookup T).forget = some C)
    (hlft : AdtLftForgettable D Γ T αs)
    (hvars : ∀ j (hj : j < τs.length) (inside_j : Bool),
      C.vars[j]? = some (some inside_j) → ForgettableT D Δ Γ inside_j τs[j]) :
    ForgettableT D Δ Γ true (.adt T αs τs) :=
  .adt rfl hlenα hlenτ hC (fun _ => rfl) hlft hvars

/-- Row 9b — the same shape via `Forgettable-Struct`: a **single-constructor**
    declaration, with the field types taken at the value's own arguments.
    ⚠ Two genuinely different routes; a decision procedure must try both. -/
def residue_adtStruct {T : String} {αs : List (Option Lifetime)}
    {τs τf : List Value}
    (hlenα : (D.lookup T).lifetimes.length = αs.length)
    (hlenτ : (D.lookup T).typeVars.length = τs.length)
    (hone : (D.lookup T).constructors.length = 1)
    (hτf : (D.lookup T).fieldTypes 0 αs τs = τf)
    (h : ∀ k (hk : k < τf.length), ForgettableT D Δ Γ true τf[k]) :
    ForgettableT D Δ Γ true (.adt T αs τs) :=
  .struct rfl hlenα hlenτ hone hτf h

/-- Row 10 — a type variable.  Reduces to `TyVarForget Δ name inside'`, a fact
    about the **type-variable context** — ⛔ not about the chain, the declaration
    or the value. -/
def residue_var {name : String} {inside' : Bool}
    (htv : TyVarForget Δ name inside') :
    ForgettableT D Δ Γ true (.var name) :=
  .var rfl htv (fun _ => rfl)

/-! ## §4 — ROW 11: ⛔⛔ **THE SUBTYPING ROW**

⚠ *"The only one"* is a statement about **immediate constructors**, ⛔ not about
routes: rows 4–9 are containers whose recursion can reach a mutable borrow.  See
the retraction in the header.

Both readings of a mutable borrow carry a **`SubtypeT`** premise.  That is why
`Forgettable.of_subtype` must be proved after `Subtype.trans`
(`Proofs/Transitivity.lean`, quoted in the header), and it is why
`MutLoanRightSourceForgettable` keeps `rec` as a parameter: this row is where
the budget has to be spent. -/

/-- Row 11a — `Forgettable-MutableBorrow`: subtyping at the **killed** context,
    plus the current type's forgettability. -/
def residue_mutBorrow {β : Option Lifetime} {τ_p τ_c : Value}
    (hsub : SubtypeT D Δ (Γ.kill β) τ_c τ_p)
    (hfc : ForgettableT D Δ Γ true τ_c) :
    ForgettableT D Δ Γ true (.mutBorrow β τ_p τ_c) :=
  .mutBorrow rfl hsub hfc

/-- Row 11b — `Forgettable-MutableBorrow-Endable`: subtyping at the **full**
    context, and then **no** forgettability premise at all.
    ⚠ The same `Γ`-versus-`Γ.kill β` split as `MissingArmMutLoanRight` §8's
    two rules — ⛔ and, as there, the two are not comparable. -/
def residue_mutBorrowEndable {β : Option Lifetime} {τ_p τ_c : Value}
    (hsub : SubtypeT D Δ Γ τ_c τ_p) :
    ForgettableT D Δ Γ true (.mutBorrow β τ_p τ_c) :=
  .mutBorrowEndable rfl hsub

end ResidueByShape
end BorrowCheck.BC

section Audit
#print axioms BorrowCheck.BC.ResidueByShape.residue_bot
#print axioms BorrowCheck.BC.ResidueByShape.residue_lit
#print axioms BorrowCheck.BC.ResidueByShape.residue_shrBorrow
#print axioms BorrowCheck.BC.ResidueByShape.residue_box
#print axioms BorrowCheck.BC.ResidueByShape.residue_tuple
#print axioms BorrowCheck.BC.ResidueByShape.residue_mutLoan
#print axioms BorrowCheck.BC.ResidueByShape.residue_shrLoan
#print axioms BorrowCheck.BC.ResidueByShape.residue_cons
#print axioms BorrowCheck.BC.ResidueByShape.residue_adt
#print axioms BorrowCheck.BC.ResidueByShape.residue_adtStruct
#print axioms BorrowCheck.BC.ResidueByShape.residue_var
#print axioms BorrowCheck.BC.ResidueByShape.residue_mutBorrow
#print axioms BorrowCheck.BC.ResidueByShape.residue_mutBorrowEndable
end Audit
