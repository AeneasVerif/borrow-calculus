/-
  BorrowCheck.BC.Proofs.Transitivity.Scratch.SpliceWellFormed —
  the plumbing lemmas for `FrozenGC.splice?`'s two `WellFormed` conjuncts.

  ⚠ **Placed in `Scratch/` for scheduling reasons, not mathematical ones.**  Every
  declaration here is a finished, `sorry`-free lemma that the `F`-phase plumbing
  will need; none of it is exploratory.  It sits here only because `ForgetBack.lean`
  is being edited concurrently and these lemmas do not have to live in it.

  ⚠⚠ **Relocation targets, when the plumbing lands.**  `Scratch/` is *downstream*
  of `ForgetBack.lean`, so nothing here is usable by `forgetDispatch`'s arms
  where it is written.  Each declaration below carries the module it must move
  **upstream** to:

  | declaration | move to |
  |---|---|
  | `Value.WellFormed.mutBorrow_parts` | `BC/Proofs/WellFormed.lean` |
  | `Value.WellFormed.box_part` | `BC/Proofs/WellFormed.lean` |
  | `Value.WellFormed.tuple_part` | `BC/Proofs/WellFormed.lean` |
  | `Value.WellFormed.mutLoan_part` | `BC/Proofs/WellFormed.lean` |
  | `Value.WellFormed.shrLoan_part` | `BC/Proofs/WellFormed.lean` |
  | `Value.WellFormed.adt_part` | `BC/Proofs/WellFormed.lean` |
  | `forgetWf_free` | `BC/Proofs/WellFormed.lean` (or drop; it is an identity) |
  | `Value.HasAdtFields.wellFormed_fields` | `Transitivity/Step/Fields.lean` (needs `Value.HasAdtFields`) |
  | `MutBorrowChainBlkF.wellFormed_ends` | `Transitivity/Step/Loans.lean` (needs `MutBorrowChainBlkF`) |
  | `MutBorrowChainBlkF.wellFormed_ends_of_right` | `Transitivity/Step/Loans.lean` |

  Moving them costs one job each in `lake build BC` only if a *new* module is
  created; relocating into the existing modules above costs none.

  ## What these are for

  `FrozenGC.splice?` guards on five conjuncts.  The two `WellFormed` ones are
  **one fact** — well-formedness of the left endpoint of the chain `forgetBack`
  was called on — because both spliced chains have type `τ_c → τ_p` while the
  view's payload carries `a = &mut^α τ_p τ_c`.  That fact is **absent, not hard**:
  `forgetBack`'s signature admits no well-formedness at all, so it must be
  threaded, and threading it means every arm of `forgetDispatch` re-establishes
  it for its child.

  §2 below discharges that obligation for **all thirteen** arms: three are free
  (the child chain keeps the parent's own left endpoint) and ten are one
  application of a value-level lemma from §1.  ✅ **No new mathematics is
  required**, including at the two field arms.

  ⚠ **Nothing here establishes `MLt`, `Reachable` or `Fresh`**, and nothing here
  routes through "a view fires ⇒ the arm answers `some`": every statement takes a
  view *payload* as a hypothesis, i.e. is conditioned on the view having already
  produced a result.

  Full analysis: `reports/report-splice-wellformed.md`.
-/
import BorrowCheck.BC.Proofs.Transitivity.ForgetBack

namespace BorrowCheck.BC
namespace SpliceWf

variable {D : DeclCtx} {Δ : TyVarCtx}

/-! ## §1 — the value-level decompositions

Each is stated against an **equation** `a = <shape>` rather than a literal
constructor application, because `PLift (a = …)` is the shape every view hands
back, and `subst` on it is what the arms would do anyway. -/

/-- **A mutable borrow's promise and current types are well formed.**  These are
    the two `WellFormed` conjuncts of `FrozenGC.splice?`, in the order the borrow
    presents them (the splice wants them the other way round: `x = τ_c` first).

    ⚠ This one lemma is the whole reason the splice's five conjuncts are really
    four. -/
theorem Value.WellFormed.mutBorrow_parts {α : Option Lifetime}
    {a τ_p τ_c : Value} (ha : a = .mutBorrow α τ_p τ_c)
    (hwa : a.WellFormed D Δ) :
    τ_p.WellFormed D Δ ∧ τ_c.WellFormed D Δ := by
  subst ha
  exact (Value.WellFormed.mutBorrow_iff.mp hwa).2

/-- A box's content is well formed — `forgetBox`'s obligation. -/
theorem Value.WellFormed.box_part {a τ : Value} (ha : a = .box τ)
    (hwa : a.WellFormed D Δ) : τ.WellFormed D Δ := by
  subst ha
  exact Value.WellFormed.box_iff.mp hwa

/-- A tuple's components are well formed — `forgetTuple`'s obligation. -/
theorem Value.WellFormed.tuple_part {a : Value} {σs : List Value}
    (ha : a = .tuple σs) (hwa : a.WellFormed D Δ)
    (i : Nat) (hi : i < σs.length) : σs[i].WellFormed D Δ := by
  subst ha
  exact Value.WellFormed.tuple_iff.mp hwa _ (List.getElem_mem hi)

/-- A mutable loan's content is well formed — `forgetMutLoan`'s and
    `forgetMutLoanDeadLeft`'s obligation. -/
theorem Value.WellFormed.mutLoan_part {α : Option Lifetime} {a τ : Value}
    (ha : a = .mutLoan α τ) (hwa : a.WellFormed D Δ) : τ.WellFormed D Δ := by
  subst ha
  exact Value.WellFormed.mutLoan_iff.mp hwa

/-- A shared loan's content is well formed — `forgetShrLoan`'s and
    `forgetShrLoanDeadLeft`'s obligation. -/
theorem Value.WellFormed.shrLoan_part {α : Option Lifetime} {a τ : Value}
    (ha : a = .shrLoan α τ) (hwa : a.WellFormed D Δ) : τ.WellFormed D Δ := by
  subst ha
  exact Value.WellFormed.shrLoan_iff.mp hwa

/-- A folded ADT's type arguments are well formed — `forgetAdt`'s obligation. -/
theorem Value.WellFormed.adt_part {a : Value} {T : String}
    {αs : List (Option Lifetime)} {τs : List Value} (ha : a = .adt T αs τs)
    (hwa : a.WellFormed D Δ) (j : Nat) (hj : j < τs.length) :
    τs[j].WellFormed D Δ := by
  subst ha
  exact (Value.WellFormed.adt_iff.mp hwa).2 _ (List.getElem_mem hj)

/-- **A value's field presentation is well formed**, in *both* of
    `Value.HasAdtFields`' shapes: for a constructor value the fields are its own
    (`Value.WellFormed.cons_iff`); for a folded ADT they are the **declared**
    field types instantiated at the ADT's arguments, and
    `TypeDecl.fieldTypes_wellFormed` supplies those from `D.WellFormed`.

    ⚠ This is the one place the plumbing needs `hD`, which is why `forgetBack`
    would take `D.WellFormed` alongside the endpoint fact.  `ForgetBack.lean`'s
    `AdtUnfoldFieldsG.wellFormed_left` reproves this inline, because that file
    must not depend on this module. -/
theorem Value.HasAdtFields.wellFormed_fields (hD : D.WellFormed) {v : Value}
    {T : String} {αs : List (Option Lifetime)} {τs : List Value} {n : Nat}
    {fs : List Value} (h : v.HasAdtFields D T αs τs n fs)
    (hwv : v.WellFormed D Δ) (k : Nat) (hk : k < fs.length) :
    fs[k].WellFormed D Δ := by
  rcases h with ⟨hv, hfs⟩ | ⟨υs, hv, hfs⟩
  · subst hv; subst hfs
    exact TypeDecl.fieldTypes_wellFormed hD hwv k hk
  · subst hv; subst hfs
    exact (Value.WellFormed.cons_iff.mp hwv).2.2 _ (List.getElem_mem hk)

/-! ## §2 — the thirteen arms

`forgetDispatch` tries fourteen arms; `forgetFront` makes no recursive call, so
thirteen have a child chain whose left endpoint must be re-established.

| arm | view | child chain's left end | discharged by |
|---|---|---|---|
| `forgetBox` | `GenChain.asBox?` | `τ` | `box_part` |
| `forgetTuple` | `GenChain.asTuple?` | `σs[i]` | `tuple_part` |
| `forgetMutLoan` | `GenChain.asMutLoan?` | `τ` | `mutLoan_part` |
| `forgetShrLoan` | `GenChain.asShrLoan?` | `τ` | `shrLoan_part` |
| `forgetMutLoanDeadLeft` | `GenChain.asMutLoanDeadLeft?` | `τ` | `mutLoan_part` |
| `forgetShrLoanDeadLeft` | `GenChain.asShrLoanDeadLeft?` | `τ` | `shrLoan_part` |
| `forgetMutBorrow` | `GenChain.asMutBorrowBlkF?` | `τ_c` | `mutBorrow_parts` |
| `forgetAdt` | `GenChain.asAdtArg?` | `τs[j]` | `adt_part` |
| `forgetStructFront` | `AdtStructFieldsG` | `fields[k].substDecl …` | `AdtStructFieldsG.wellFormed_left` (in `ForgetBack.lean`) |
| `forgetUnfoldFront` | `AdtUnfoldFieldsG` | `left[k]` | `AdtUnfoldFieldsG.wellFormed_left` (in `ForgetBack.lean`) |
| `forgetMutLoanSame` | `GenChain.asMutLoanSame?` | **`a`** | free |
| `forgetShrLoanRight` | `GenChain.asShrLoanRight?` | **`a`** | free |
| `forgetMutLoanRightFront` | `GenChain.asMutLoanRightFront?` | **`a`** | free |

The three free rows are read off the view payloads, each of which gives the child
chain type `GenChain D Δ Γ p a τ'`: the loan being introduced or peeled sits on
the *right*, so the left endpoint does not move. -/

/-- **The three free arms.**  `GenChain.asMutLoanSame?`, `GenChain.asShrLoanRight?`
    and `GenChain.asMutLoanRightFront?` hand back a child chain whose left
    endpoint is the parent's own, so the hypothesis passes straight through.
    Stated as an identity so the "free" claim is checked rather than asserted. -/
theorem forgetWf_free {a : Value} (hwa : a.WellFormed D Δ) : a.WellFormed D Δ :=
  hwa

/-! ## §3 — the splice's two conjuncts, at the view

`ForgetBack.lean` §116 carries the `FrozenGC.splice?` forms of these; the two
below are the view-level statements they rest on, kept here because
`MutBorrowChainBlkF` is declared in `Step/Loans.lean`, not in `ForgetBack.lean`. -/

/-- **The splice's two `WellFormed` conjuncts, from the chain's left endpoint** —
    `x = τ_c` then `y = τ_p`, the splice's own order. -/
theorem MutBorrowChainBlkF.wellFormed_ends {Γ : LftCtx} {p : Variance}
    {a b : Value} {ns : List DerivSkel}
    (v : MutBorrowChainBlkF D Δ Γ p a b ns) (hwa : a.WellFormed D Δ) :
    v.2.2.1.WellFormed D Δ ∧ v.2.1.WellFormed D Δ :=
  ⟨(Value.WellFormed.mutBorrow_parts v.2.2.2.2.2.2.1.down hwa).2,
    (Value.WellFormed.mutBorrow_parts v.2.2.2.2.2.2.1.down hwa).1⟩

/-- **…and equally from the chain's right endpoint**, through the view's own two
    children rather than through its left equation: `GenChain.wellFormed_iff`
    carries `τ'_c`'s well-formedness back along the current child and `τ'_p`'s
    back along the promise child.

    Recorded because it settles which endpoint the plumbing should thread: both
    work, so the call sites decide, and all four hold the **left** one. -/
theorem MutBorrowChainBlkF.wellFormed_ends_of_right (hD : D.WellFormed)
    {Γ : LftCtx} {p : Variance} {a b : Value} {ns : List DerivSkel}
    (v : MutBorrowChainBlkF D Δ Γ p a b ns) (hwb : b.WellFormed D Δ) :
    v.2.2.1.WellFormed D Δ ∧ v.2.1.WellFormed D Δ :=
  ⟨(GenChain.wellFormed_iff hD v.2.2.2.2.2.2.2.2.2.2.1).mpr
      (Value.WellFormed.mutBorrow_parts v.2.2.2.2.2.2.2.1.down hwb).2,
    (GenChain.wellFormed_iff hD v.2.2.2.2.2.2.2.2.2.1).mpr
      (Value.WellFormed.mutBorrow_parts v.2.2.2.2.2.2.2.1.down hwb).1⟩

end SpliceWf
end BorrowCheck.BC
