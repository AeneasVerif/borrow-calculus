/-
  BorrowCheck.BC.Proofs.Transitivity.Scratch.DeclPosMutBorrowBlk —
  ⭐ **the `decl > 0` dispatch hole: the MISSING COMPOSE-SIDE MUTABLE-BORROW
  BLOCK ARM.**

  ⚠ **DEPENDENCY NOTE (explicit, not baked in).**  This module proves free-standing
  theorems about the **nineteen dispatch functions themselves**
  (`composeBox` … `composeLoanCancel`) and about the shipped **views**.  ⛔ It does
  **not** mention `globalCoverageA`, and does not depend on any of the residuals
  `Hgated` / `Hadt` / `Hgate` / `Hinvgate` / `Hendelim` — which are jointly
  unsatisfiable (`Scratch/InvGatedDispatch.lean`).  ⇒ **when `globalCoverageA`'s
  signature moves, nothing here moves.**

  Lane `laneDecl`.  Owned module.  Additive, `Scratch/` only.
  No `sorry`, no `axiom`, no `native_decide`.

  ## The statement

  `Gen.asMutBorrowBlkF?` (`Step/Loans.lean`, §85) reads a **block** whose declared
  type is a `.mutBorrow` — a `Gen.subst T_d (.mutBorrow β₀ σp σc) …` — and hands
  back the promise and current children as blocks over `σp` and `σc`.  It ships,
  and `forgetMutBorrow` uses it.

  The **compose** side reads mutable borrows through
  `GenChain.asMutBorrow? → Gen.asMutBorrowB? → Gen.asMutBorrowF? → Gen.asMutBorrow?`,
  and `Gen.asMutBorrow?`'s `subst` arm is `exact none`.  So the same element the
  `F` side reads, the compose side declines.

  ⭐ `Gen.declSize (.subst _ σ …) = sizeOf σ > 0`, so a chain carrying such an
  element has `decl > 0`.  The gap therefore lives **entirely** in the `decl > 0`
  half of the residue — the half this lane owns.

  ## RULE 39 — the none-branch audit, done at source

  | view | `subst` behaviour | `cons`/none-branch |
  |---|---|---|
  | `Gen.asMutBorrow?` | `| subst _ … => exact none` | element view |
  | `Gen.asMutBorrowF?` | falls through `| g => g.asMutBorrow?` | sees **one `.flip`** |
  | `Gen.asMutBorrowB?` | falls through `| g => g.asMutBorrowF?` | sees **one `.both`** |
  | `Gen.asMutBorrowBlkF?` | ⭐ `subst` + `.mutBorrow` ⇒ `some` | element view |
  | `GenChain.asMutBorrow?` | — | `.single`: `| none => none`; `.cons`: `| _, _ => none` |
  | `GenChain.asMutBorrowBlkF?` | — | `.cons`: `| _, _ => none` |

  ⇒ **neither chain view is a SCAN.**  Both are *total folds*: every element must
  succeed or the whole view is `none`.  One block anywhere kills the compose-side
  view for the entire chain.  §2 below turns that reading into theorems.
-/
import BorrowCheck.BC.Proofs.Transitivity.Scratch.BlockAdjacency
import BorrowCheck.BC.Proofs.Transitivity.Scratch.Coverage
import BorrowCheck.BC.Proofs.Transitivity.Scratch.ScanDecline
import BorrowCheck.BC.Proofs.Transitivity.Scratch.ConsumerReroute

namespace BorrowCheck.BC
namespace DeclPosMutBorrowBlk

open BorrowCheck.BC

variable {D : DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx}

/-! # §1 — FACT B, RE-DERIVED INDEPENDENTLY

The two `rfl`s, on the **same** element, stated over a completely generic
`Gen.subst` over a `.mutBorrow` declared type.  Nothing here is taken on trust
from another lane's report: each is `rfl` on the shipped definition. -/

section FactB

variable {p : Variance} {T_d : TypeDecl} {β₀ : Option Lifetime} {σp σc : Value}
  {αs αs' : List (Option Lifetime)} {τs τs' : List Value}

/-- ⭐ **`Gen.asMutBorrow?` DECLINES a mutable-borrow block** — by `rfl`. -/
theorem asMutBorrow?_mutBorrowBlk_eq_none
    (hv : WfVariance D false p T_d (.mutBorrow β₀ σp σc))
    (hwf : (Value.mutBorrow β₀ σp σc).WellFormed D T_d.boundTyVarCtx)
    (har : (Value.mutBorrow β₀ σp σc).ArityOk D)
    (hα : ∀ l (hl : l < T_d.lifetimes.length),
      LftComp Γ (T_d.lifetimes[l]).variance
        (T_d.lftArg αs (T_d.lifetimes[l]).name)
        (T_d.lftArg αs' (T_d.lifetimes[l]).name))
    (hτsh : ∀ j (hj : j < T_d.typeVars.length),
      SharedSubtypeV D Δ Γ (T_d.typeVars[j]).variance
        ((T_d.tyArg τs (T_d.typeVars[j]).name).getD (.var (T_d.typeVars[j]).name))
        ((T_d.tyArg τs' (T_d.typeVars[j]).name).getD (.var (T_d.typeVars[j]).name)))
    (hok : SubstWfOk D T_d Δ τs τs')
    (ps : ∀ i, i < T_d.typeVars.length →
      SubtypeVT D Δ Γ (T_d.tyVarVariance i)
        ((T_d.tyArg τs (T_d.tyVarName i)).getD (.var (T_d.tyVarName i)))
        ((T_d.tyArg τs' (T_d.tyVarName i)).getD (.var (T_d.tyVarName i)))) :
    (Gen.subst (D := D) (Δ := Δ) (Γ := Γ) (p := p) T_d (.mutBorrow β₀ σp σc)
      αs αs' τs τs' hv hwf har hα hτsh hok ps).asMutBorrow? = none := rfl

/-- ⭐ The flip-transparent variant declines it too — `rfl`.  ⚠ RULE 39: this is
    a *different* declaration from `asMutBorrow?`, and it agrees here only
    because its fallthrough arm is `| g => g.asMutBorrow?`. -/
theorem asMutBorrowF?_mutBorrowBlk_eq_none
    (hv : WfVariance D false p T_d (.mutBorrow β₀ σp σc))
    (hwf : (Value.mutBorrow β₀ σp σc).WellFormed D T_d.boundTyVarCtx)
    (har : (Value.mutBorrow β₀ σp σc).ArityOk D)
    (hα : ∀ l (hl : l < T_d.lifetimes.length),
      LftComp Γ (T_d.lifetimes[l]).variance
        (T_d.lftArg αs (T_d.lifetimes[l]).name)
        (T_d.lftArg αs' (T_d.lifetimes[l]).name))
    (hτsh : ∀ j (hj : j < T_d.typeVars.length),
      SharedSubtypeV D Δ Γ (T_d.typeVars[j]).variance
        ((T_d.tyArg τs (T_d.typeVars[j]).name).getD (.var (T_d.typeVars[j]).name))
        ((T_d.tyArg τs' (T_d.typeVars[j]).name).getD (.var (T_d.typeVars[j]).name)))
    (hok : SubstWfOk D T_d Δ τs τs')
    (ps : ∀ i, i < T_d.typeVars.length →
      SubtypeVT D Δ Γ (T_d.tyVarVariance i)
        ((T_d.tyArg τs (T_d.tyVarName i)).getD (.var (T_d.tyVarName i)))
        ((T_d.tyArg τs' (T_d.tyVarName i)).getD (.var (T_d.tyVarName i)))) :
    (Gen.subst (D := D) (Δ := Δ) (Γ := Γ) (p := p) T_d (.mutBorrow β₀ σp σc)
      αs αs' τs τs' hv hwf har hα hτsh hok ps).asMutBorrowF? = none := rfl

/-- ⭐ And the `both`-transparent variant — the one `GenChain.asMutBorrow?`
    actually calls — declines it as well.  `rfl`. -/
theorem asMutBorrowB?_mutBorrowBlk_eq_none
    (hv : WfVariance D false p T_d (.mutBorrow β₀ σp σc))
    (hwf : (Value.mutBorrow β₀ σp σc).WellFormed D T_d.boundTyVarCtx)
    (har : (Value.mutBorrow β₀ σp σc).ArityOk D)
    (hα : ∀ l (hl : l < T_d.lifetimes.length),
      LftComp Γ (T_d.lifetimes[l]).variance
        (T_d.lftArg αs (T_d.lifetimes[l]).name)
        (T_d.lftArg αs' (T_d.lifetimes[l]).name))
    (hτsh : ∀ j (hj : j < T_d.typeVars.length),
      SharedSubtypeV D Δ Γ (T_d.typeVars[j]).variance
        ((T_d.tyArg τs (T_d.typeVars[j]).name).getD (.var (T_d.typeVars[j]).name))
        ((T_d.tyArg τs' (T_d.typeVars[j]).name).getD (.var (T_d.typeVars[j]).name)))
    (hok : SubstWfOk D T_d Δ τs τs')
    (ps : ∀ i, i < T_d.typeVars.length →
      SubtypeVT D Δ Γ (T_d.tyVarVariance i)
        ((T_d.tyArg τs (T_d.tyVarName i)).getD (.var (T_d.tyVarName i)))
        ((T_d.tyArg τs' (T_d.tyVarName i)).getD (.var (T_d.tyVarName i)))) :
    (Gen.subst (D := D) (Δ := Δ) (Γ := Γ) (p := p) T_d (.mutBorrow β₀ σp σc)
      αs αs' τs τs' hv hwf har hα hτsh hok ps).asMutBorrowB? = none := rfl

/-- ⭐⭐ **`Gen.asMutBorrowBlkF?` ACCEPTS THE SAME ELEMENT** — by `rfl`.  This is
    the whole asymmetry, on one element, both halves machine-checked. -/
theorem asMutBorrowBlkF?_mutBorrowBlk_isSome
    (hv : WfVariance D false p T_d (.mutBorrow β₀ σp σc))
    (hwf : (Value.mutBorrow β₀ σp σc).WellFormed D T_d.boundTyVarCtx)
    (har : (Value.mutBorrow β₀ σp σc).ArityOk D)
    (hα : ∀ l (hl : l < T_d.lifetimes.length),
      LftComp Γ (T_d.lifetimes[l]).variance
        (T_d.lftArg αs (T_d.lifetimes[l]).name)
        (T_d.lftArg αs' (T_d.lifetimes[l]).name))
    (hτsh : ∀ j (hj : j < T_d.typeVars.length),
      SharedSubtypeV D Δ Γ (T_d.typeVars[j]).variance
        ((T_d.tyArg τs (T_d.typeVars[j]).name).getD (.var (T_d.typeVars[j]).name))
        ((T_d.tyArg τs' (T_d.typeVars[j]).name).getD (.var (T_d.typeVars[j]).name)))
    (hok : SubstWfOk D T_d Δ τs τs')
    (ps : ∀ i, i < T_d.typeVars.length →
      SubtypeVT D Δ Γ (T_d.tyVarVariance i)
        ((T_d.tyArg τs (T_d.tyVarName i)).getD (.var (T_d.tyVarName i)))
        ((T_d.tyArg τs' (T_d.tyVarName i)).getD (.var (T_d.tyVarName i)))) :
    ((Gen.subst (D := D) (Δ := Δ) (Γ := Γ) (p := p) T_d (.mutBorrow β₀ σp σc)
      αs αs' τs τs' hv hwf har hα hτsh hok ps).asMutBorrowBlkF?).isSome = true :=
  rfl

end FactB


/-! # §2 — the shape, as a predicate, and the two views on it

`Coverage.IsLoanOrBorrowBlock` already covers four declared-type shapes at once.
This lane needs the mutable-borrow row alone, because it is the row whose `F`-side
counterpart *exists*. -/

variable {p : Variance} {a b : Value}

/-- **A block over a `.mutBorrow` declared type** — the element `asMutBorrowBlkF?`
    reads and `asMutBorrowB?` declines.  The mutable-borrow row of
    `Coverage.IsLoanOrBorrowBlock`. -/
def IsMutBorrowBlk : Gen D Δ Γ p a b → Prop
  | .subst _ (.mutBorrow _ _ _) _ _ _ _ _ _ _ _ _ _ _ => True
  | _ => False

/-- Such an element is a `Gen.IsBlock`, hence `Coverage.NotBase`. -/
theorem isBlock_of_isMutBorrowBlk (g : Gen D Δ Γ p a b) (h : IsMutBorrowBlk g) :
    Gen.IsBlock g := by
  cases g with
  | subst _ _ _ _ _ _ _ _ _ _ _ _ _ => exact trivial
  | _ => exact absurd h id

theorem notBase_of_isMutBorrowBlk (g : Gen D Δ Γ p a b) (h : IsMutBorrowBlk g) :
    Coverage.NotBase g := by
  cases g with
  | subst _ σ _ _ _ _ _ _ _ _ _ _ _ => exact trivial
  | _ => exact absurd h id

/-- It is also `Coverage.IsLoanOrBorrowBlock` — so the three block-reading views
    decline it too (`Coverage.loanOrBorrowBlock_uncovered`). -/
theorem isLoanOrBorrowBlock_of_isMutBorrowBlk (g : Gen D Δ Γ p a b)
    (h : IsMutBorrowBlk g) : Coverage.IsLoanOrBorrowBlock g := by
  cases g with
  | subst _ σ _ _ _ _ _ _ _ _ _ _ _ =>
      cases σ <;> first | exact trivial | exact absurd h id
  | _ => exact absurd h id

/-- ⭐ **The compose-side element view declines it.**  §1's `rfl`, stated over the
    predicate rather than over an explicit constructor application. -/
theorem asMutBorrowB?_eq_none_of_isMutBorrowBlk (g : Gen D Δ Γ p a b)
    (h : IsMutBorrowBlk g) : g.asMutBorrowB? = none := by
  cases g with
  | subst _ σ _ _ _ _ _ _ _ _ _ _ _ => cases σ <;> rfl
  | _ => exact absurd h id

/-- ⭐ **The `F`-side element view accepts it.** -/
theorem asMutBorrowBlkF?_isSome_of_isMutBorrowBlk (g : Gen D Δ Γ p a b)
    (h : IsMutBorrowBlk g) : g.asMutBorrowBlkF?.isSome = true := by
  cases g with
  | subst _ σ _ _ _ _ _ _ _ _ _ _ _ =>
      cases σ <;> first | rfl | exact absurd h id
  | _ => exact absurd h id

/-! ## §2.1 — `decl > 0`: the gap cannot live in `laneH3`'s half

`Gen.declSize (.subst _ σ …) = sizeOf σ`, and `sizeOf` of a `Value` is never `0`
(every constructor's `sizeOf` is `1 + …`).  So a chain carrying one of these
elements has `0 < c.decl`, i.e. it is **outside** the `decl = 0` half entirely. -/

theorem value_sizeOf_pos (σ : Value) : 0 < sizeOf σ := by
  cases σ <;> simp <;> omega

/-- ⭐ A mutable-borrow block has strictly positive `declSize`. -/
theorem declSize_pos_of_isMutBorrowBlk (g : Gen D Δ Γ p a b)
    (h : IsMutBorrowBlk g) : 0 < g.declSize := by
  cases g with
  | subst _ σ _ _ _ _ _ _ _ _ _ _ _ =>
      simpa only [Gen.declSize] using value_sizeOf_pos σ
  | _ => exact absurd h id

/-! # §3 — RULE 39, DISCHARGED AS THEOREMS: both chain views are TOTAL FOLDS

Reading the none-branch is the *minimum*.  Here it is as machine-checked fact:
a declining **head** kills the chain view, and — the half a SCAN would survive —
a declining **tail** kills it too.  So one mutable-borrow block *anywhere* makes
the whole compose-side view `none`. -/

section Fold

variable {p : Variance}

theorem chain_asMutBorrow?_single_eq_none {a b : Value} (g : Gen D Δ Γ p a b)
    (hg : g.asMutBorrowB? = none) : (GenChain.single g).asMutBorrow? = none := by
  simp only [GenChain.asMutBorrow?, hg]

/-- A declining head kills the fold. -/
theorem chain_asMutBorrow?_cons_eq_none_of_head {a m b : Value}
    (g : Gen D Δ Γ p a m) (t : GenChain D Δ Γ p m b)
    (hg : g.asMutBorrowB? = none) : (GenChain.cons g t).asMutBorrow? = none := by
  simp only [GenChain.asMutBorrow?, hg]

/-- ⭐ **RULE 39, the discriminating half.**  A declining **tail** kills the fold
    as well.  A `.cons` arm of the form `| none => recurse tail` would make this
    statement FALSE; it is true, so `GenChain.asMutBorrow?` is a **total fold**,
    not a scan. -/
theorem chain_asMutBorrow?_cons_eq_none_of_tail {a m b : Value}
    (g : Gen D Δ Γ p a m) (t : GenChain D Δ Γ p m b)
    (ht : t.asMutBorrow? = none) : (GenChain.cons g t).asMutBorrow? = none := by
  cases hg : g.asMutBorrowB? with
  | none => simp only [GenChain.asMutBorrow?, hg]
  | some w => simp only [GenChain.asMutBorrow?, hg, ht]

/-- **A chain carrying a mutable-borrow block somewhere.** -/
def AnyMutBorrowBlk : {a b : Value} → GenChain D Δ Γ p a b → Prop
  | _, _, .single g => IsMutBorrowBlk g
  | _, _, .cons g t => IsMutBorrowBlk g ∨ AnyMutBorrowBlk t

/-- ⭐⭐ **THE COMPOSE-SIDE CHAIN VIEW DECLINES ANY CHAIN CARRYING ONE.**
    Position-independent — head, tail, or buried in the middle. -/
theorem chain_asMutBorrow?_eq_none_of_any :
    ∀ {a b : Value} (c : GenChain D Δ Γ p a b), AnyMutBorrowBlk c →
      c.asMutBorrow? = none
  | _, _, .single g, h =>
      chain_asMutBorrow?_single_eq_none g
        (asMutBorrowB?_eq_none_of_isMutBorrowBlk g h)
  | _, _, .cons g t, h => by
      rcases (h : IsMutBorrowBlk g ∨ AnyMutBorrowBlk t) with h | h
      · exact chain_asMutBorrow?_cons_eq_none_of_head g t
          (asMutBorrowB?_eq_none_of_isMutBorrowBlk g h)
      · exact chain_asMutBorrow?_cons_eq_none_of_tail g t
          (chain_asMutBorrow?_eq_none_of_any t h)

/-- ⭐ **And the `F` side accepts the singleton the compose side declines.**
    The asymmetry, lifted from elements to chains. -/
theorem chain_asMutBorrowBlkF?_single_isSome {a b : Value} (g : Gen D Δ Γ p a b)
    (h : IsMutBorrowBlk g) :
    (GenChain.single g).asMutBorrowBlkF?.isSome = true := by
  have := asMutBorrowBlkF?_isSome_of_isMutBorrowBlk g h
  cases hg : g.asMutBorrowBlkF? with
  | none => rw [hg] at this; exact absurd this (by simp)
  | some w => simp only [GenChain.asMutBorrowBlkF?, hg, Option.map_some,
      Option.isSome_some]

/-! ### ⭐ RULE 39 on the **OTHER** member of the family

⚠ The supervisor's standing warning is that `XWalk?`/`X?` variants can have
byte-identical signatures and **opposite `.cons` none-branch recursion**, and
that three defects today have had a HEAD-ONLY/SCAN confusion at their root.
`GenChain.asMutBorrow?`'s fold-ness is proved above.  ⛔ It is **not** evidence
about `GenChain.asMutBorrowBlkF?`, which is a *different declaration*.  So the
same two discriminators are proved for it here, rather than read off. -/

/-- A declining head kills the `F`-side fold. -/
theorem chain_asMutBorrowBlkF?_cons_eq_none_of_head {a m b : Value}
    (g : Gen D Δ Γ p a m) (t : GenChain D Δ Γ p m b)
    (hg : g.asMutBorrowBlkF? = none) :
    (GenChain.cons g t).asMutBorrowBlkF? = none := by
  simp only [GenChain.asMutBorrowBlkF?, hg]

/-- ⭐ **RULE 39, the discriminating half, for `asMutBorrowBlkF?`.**  A declining
    **tail** kills it too ⇒ it is a **TOTAL FOLD**, not a scan — the *same*
    recursion discipline as `GenChain.asMutBorrow?`, now machine-checked rather
    than read off a `| _, _ => none`. -/
theorem chain_asMutBorrowBlkF?_cons_eq_none_of_tail {a m b : Value}
    (g : Gen D Δ Γ p a m) (t : GenChain D Δ Γ p m b)
    (ht : t.asMutBorrowBlkF? = none) :
    (GenChain.cons g t).asMutBorrowBlkF? = none := by
  cases hg : g.asMutBorrowBlkF? with
  | none => simp only [GenChain.asMutBorrowBlkF?, hg]
  | some w => simp only [GenChain.asMutBorrowBlkF?, hg, ht]

/-- ⭐⭐ **THE TWO VIEWS AGREE ON RECURSION AND DIFFER ONLY ON THE `subst` ARM.**
    Both are total folds (`…_of_head` + `…_of_tail`, both directions, both views),
    so the asymmetry §1 exhibits is **entirely** the presence or absence of a
    `subst` arm — **not** a difference in how the chain is traversed.  ⛔ That is
    the RULE-39 confusion excluded, in the one family where it was first learned. -/
theorem both_views_are_total_folds {a m b : Value}
    (g : Gen D Δ Γ p a m) (t : GenChain D Δ Γ p m b) :
    (g.asMutBorrowB? = none → (GenChain.cons g t).asMutBorrow? = none) ∧
    (t.asMutBorrow? = none → (GenChain.cons g t).asMutBorrow? = none) ∧
    (g.asMutBorrowBlkF? = none → (GenChain.cons g t).asMutBorrowBlkF? = none) ∧
    (t.asMutBorrowBlkF? = none → (GenChain.cons g t).asMutBorrowBlkF? = none) :=
  ⟨chain_asMutBorrow?_cons_eq_none_of_head g t,
    chain_asMutBorrow?_cons_eq_none_of_tail g t,
    chain_asMutBorrowBlkF?_cons_eq_none_of_head g t,
    chain_asMutBorrowBlkF?_cons_eq_none_of_tail g t⟩

/-- ⭐⭐⭐ **THE GAP, AT CHAIN LEVEL, IN ONE STATEMENT.** -/
theorem chain_gap {a b : Value} (g : Gen D Δ Γ p a b) (h : IsMutBorrowBlk g) :
    (GenChain.single g).asMutBorrow? = none ∧
      (GenChain.single g).asMutBorrowBlkF?.isSome = true :=
  ⟨chain_asMutBorrow?_eq_none_of_any (.single g) h,
    chain_asMutBorrowBlkF?_single_isSome g h⟩

end Fold


/-! # §4 — ⭐ FACT C, ANSWERED: does `asAdtField?` fire on `[base consAdt, base adt]`?

**YES — and answering it also exposes an anti-vacuity hole in a landed theorem.**

`Scratch/BlockAdjacency.lean`'s §5/§6 (`block_special_adjacency_reachable`,
`block_intro_adjacency_reachable`) are stated as

```
∀ w ∈ (GenChain.cons (base consAdt) (single (base adt))).asAdtField? hD n, …
```

⚠ A `∀ w ∈ o` over an `Option` is **vacuously true when `o = none`**, and
`BlockAdjacency` §6 — which is *explicitly titled* "anti-vacuity for §5 itself" —
addresses only the `hfam` hypothesis, **not** this one.  No `isSome` theorem for
that chain exists anywhere in the module.  §4.3 below supplies it, so those
theorems are now known to be non-vacuous.

⚠ Note the asymmetry the lead flags is real and is what makes the `adt` element
fire: `GenKinds.allBase` forbids only *symbolic* blocks, and `Gen.Uses (.base _)`
is `True` unconditionally — but the `adt` element's field view is
`Gen.adtBlockFields?`, which **gives birth to a block** and whose only guard is
`AdtBlockOk`. -/

section FactC

variable {T : String} {n : Nat}
  {αs αs' αs'' : List (Option Lifetime)} {τs τs' τs'' υs τf : List Value}
  {a b c : Value}

/-- §4.1 — the `Subtype-Cons-Adt` element's field view fires, at its own
    constructor index. -/
theorem consAdt_asAdtField?_isSome (hD : D.WellFormed) (st : Nat)
    (hv : a = .cons T n αs τs υs) (hv' : b = .adt T αs' τs')
    (hadt : SubtypeT D Δ Γ (.adt T αs τs) (.adt T αs' τs'))
    (hn : n < (D.lookup T).constructors.length)
    (hft : (D.lookup T).fieldTypes n αs' τs' = τf)
    (hlenυ : υs.length = τf.length)
    (hf : ∀ k (hk : k < υs.length), SubtypeT D Δ Γ υs[k] τf[k]) :
    ((Gen.base (D := D) (Δ := Δ) (Γ := Γ) (p := .covariant)
      (.covariant (SubtypeT.consAdt st hv hv' hadt hn hft hlenυ hf))).asAdtField?
        hD n).isSome = true := by
  simp only [Gen.asAdtField?, Gen.baseAdtFields?, SubtypeVT.adtFields?,
    SubtypeT.adtFields?, dif_pos, Option.isSome_some]

/-- §4.2 — the `Subtype-Adt` element's field view fires too — via **block
    birth** (`Gen.adtBlockFields?`), whose only guard is `AdtBlockOk`. -/
theorem adt_asAdtField?_isSome (hD : D.WellFormed)
    (hv' : b = .adt T αs' τs') (hw' : c = .adt T αs'' τs'')
    (hlenα : αs'.length = αs''.length)
    (hα : ∀ i (hi : i < αs'.length),
      LftComp Γ ((D.lookup T).lftVariance i) αs'[i] (αs''[i]'(by omega)))
    (hlenτ : τs'.length = τs''.length)
    (hτ : ∀ j (hj : j < τs'.length),
      SubtypeVT D Δ Γ ((D.lookup T).tyVarVariance j) τs'[j] (τs''[j]'(by omega)))
    (hbk : AdtBlockOk D Δ T αs' αs'' τs' τs'' n) :
    ((Gen.base (D := D) (Δ := Δ) (Γ := Γ) (p := .covariant)
      (.covariant (SubtypeT.adt hv' hw' hlenα hα hlenτ hτ))).asAdtField?
        hD n).isSome = true := by
  simp only [Gen.asAdtField?, Gen.baseAdtFields?, SubtypeVT.adtFields?,
    SubtypeT.adtFields?, Gen.adtBlockFields?, dif_pos hbk, Option.map_some,
    Option.isSome_some]

/-- ⭐⭐ §4.3 — **FACT C, ANSWERED: YES.**  The chain view fires on
    `[base consAdt, base adt]`.

    ⚠ This is also the **anti-vacuity certificate `BlockAdjacency` §5/§6 lack**:
    with it, `block_special_adjacency_reachable` and
    `block_intro_adjacency_reachable` are known to say something. Without it
    their `∀ w ∈ …` conclusions could have been vacuous. -/
theorem consAdt_adt_chain_asAdtField?_isSome (hD : D.WellFormed) (st : Nat)
    (hv : a = .cons T n αs τs υs) (hv' : b = .adt T αs' τs')
    (hadt : SubtypeT D Δ Γ (.adt T αs τs) (.adt T αs' τs'))
    (hn : n < (D.lookup T).constructors.length)
    (hft : (D.lookup T).fieldTypes n αs' τs' = τf)
    (hlenυ : υs.length = τf.length)
    (hf : ∀ k (hk : k < υs.length), SubtypeT D Δ Γ υs[k] τf[k])
    (hw' : c = .adt T αs'' τs'')
    (hlenα : αs'.length = αs''.length)
    (hα : ∀ i (hi : i < αs'.length),
      LftComp Γ ((D.lookup T).lftVariance i) αs'[i] (αs''[i]'(by omega)))
    (hlenτ : τs'.length = τs''.length)
    (hτ : ∀ j (hj : j < τs'.length),
      SubtypeVT D Δ Γ ((D.lookup T).tyVarVariance j) τs'[j] (τs''[j]'(by omega)))
    (hbk : AdtBlockOk D Δ T αs' αs'' τs' τs'' n) :
    ((GenChain.cons
        (Gen.base (D := D) (Δ := Δ) (Γ := Γ) (p := .covariant)
          (.covariant (SubtypeT.consAdt st hv hv' hadt hn hft hlenυ hf)))
        (GenChain.single (Gen.base (D := D) (Δ := Δ) (Γ := Γ) (p := .covariant)
          (.covariant (SubtypeT.adt hv' hw' hlenα hα hlenτ hτ))))).asAdtField?
        hD n).isSome = true := by
  obtain ⟨w, hw⟩ := Option.isSome_iff_exists.mp
    (consAdt_asAdtField?_isSome hD st hv hv' hadt hn hft hlenυ hf)
  obtain ⟨v, hvv⟩ := Option.isSome_iff_exists.mp
    (adt_asAdtField?_isSome hD hv' hw' hlenα hα hlenτ hτ hbk)
  simp only [GenChain.asAdtField?, hw, hvv, Option.isSome_some]

end FactC


/-! # §5 — ⭐ THE NINETEEN-ARM DECLINE, on a chain of two mutable-borrow blocks

⚠ RULE 59 applies to the *shape*: the witness must be a chain the dispatch can
actually be handed. A **one-element** chain cannot be — `GenChain.normaliseFull`
sends a collapsing chain to the `.inl` branch of `composeFuel`, which `denote`s it
and never dispatches. So the witness is **two elements**, matching
`BlockAdjacency.introBlockShape_reaches_fallthrough`'s own shape discipline.

Two *blocks* (rather than one block and one `base`) is the shape the ADT field
descent of a **two-`Subtype-Adt`** chain produces — see §6 — and it is also the
shape on which every element view declines for a single uniform reason:
`Coverage.elevenViews_none_of_notBase` (eleven views, any non-`base`) plus
`Coverage.loanOrBorrowBlock_uncovered` (the three block-reading views, on a
borrow-shaped block). Fourteen views, both elements, no residue. -/

section Nineteen

variable {p : Variance}

/-- All fourteen element views decline a mutable-borrow block. The `Coverage`
    pair, specialised to this lane's row. -/
theorem fourteenViews_none_of_isMutBorrowBlk {a b : Value}
    (g : Gen D Δ Γ p a b) (h : IsMutBorrowBlk g) (hnr : g.isRefl? = none) :
    g.asMutLoan? = none ∧ g.asShrLoan? = none ∧
      g.asMutBorrow? = none ∧ g.asShrBorrow? = none ∧
      g.asMutLoanSameLast? = none ∧ g.asShrLoanRightLast? = none ∧
      g.asMutLoanDeadLeftFirst? = none ∧ g.asShrLoanDeadLeftFirst? = none ∧
      g.asMutLoanRightLast? = none ∧ g.asForgetGate? = none ∧
      g.asForgetGateFirst? = none ∧
      (Gen.asBox? g hnr) = none ∧ (Gen.asTuple? g hnr) = none ∧
      g.asAdtHeader? = none := by
  obtain ⟨q1, q2, q3, q4, q5, q6, q7, q8, q9, q10, q11⟩ :=
    Coverage.elevenViews_none_of_notBase g (notBase_of_isMutBorrowBlk g h) hnr
  obtain ⟨r1, r2, r3⟩ :=
    Coverage.loanOrBorrowBlock_uncovered g (isLoanOrBorrowBlock_of_isMutBorrowBlk g h) hnr
  exact ⟨q1, q2, q3, q4, q5, q6, q7, q8, q9, q10, q11, r1, r2, r3⟩

/-- A block is never a refl redex — so the `hnr` above is always available. -/
theorem isRefl?_none_of_isMutBorrowBlk {a b : Value} (g : Gen D Δ Γ p a b)
    (h : IsMutBorrowBlk g) : g.isRefl? = none :=
  Coverage.isBlock_isRefl g (isBlock_of_isMutBorrowBlk g h)

end Nineteen

/-! ## §5.1 — the dispatch, arm by arm

Stated with **both** elements written out as explicit `Gen.subst` applications,
so that every guard that is definitionally `none` reduces by `rfl` — the
discipline `Scratch/Row3.lean` and `BlockAdjacency` use, and the reason a
promissory note is not accepted here. -/

section Dispatch

/-! Both blocks are over the **same** declaration and the **same** declared type,
at three successive instantiations — which is exactly the shape the ADT field
descent produces from a two-`Subtype-Adt` chain (§6). -/

variable {T_d : TypeDecl} {β₀ : Option Lifetime} {σp σc : Value}
  {αs αs' αs'' : List (Option Lifetime)} {τs τs' τs'' : List Value}

variable
  (hv : WfVariance D false .covariant T_d (.mutBorrow β₀ σp σc))
  (hwf : (Value.mutBorrow β₀ σp σc).WellFormed D T_d.boundTyVarCtx)
  (har : (Value.mutBorrow β₀ σp σc).ArityOk D)
  (hα₁ : ∀ l (hl : l < T_d.lifetimes.length),
    LftComp Γ (T_d.lifetimes[l]).variance
      (T_d.lftArg αs (T_d.lifetimes[l]).name)
      (T_d.lftArg αs' (T_d.lifetimes[l]).name))
  (hτsh₁ : ∀ j (hj : j < T_d.typeVars.length),
    SharedSubtypeV D Δ Γ (T_d.typeVars[j]).variance
      ((T_d.tyArg τs (T_d.typeVars[j]).name).getD (.var (T_d.typeVars[j]).name))
      ((T_d.tyArg τs' (T_d.typeVars[j]).name).getD (.var (T_d.typeVars[j]).name)))
  (hok₁ : SubstWfOk D T_d Δ τs τs')
  (ps₁ : ∀ i, i < T_d.typeVars.length →
    SubtypeVT D Δ Γ (T_d.tyVarVariance i)
      ((T_d.tyArg τs (T_d.tyVarName i)).getD (.var (T_d.tyVarName i)))
      ((T_d.tyArg τs' (T_d.tyVarName i)).getD (.var (T_d.tyVarName i))))
  (hα₂ : ∀ l (hl : l < T_d.lifetimes.length),
    LftComp Γ (T_d.lifetimes[l]).variance
      (T_d.lftArg αs' (T_d.lifetimes[l]).name)
      (T_d.lftArg αs'' (T_d.lifetimes[l]).name))
  (hτsh₂ : ∀ j (hj : j < T_d.typeVars.length),
    SharedSubtypeV D Δ Γ (T_d.typeVars[j]).variance
      ((T_d.tyArg τs' (T_d.typeVars[j]).name).getD (.var (T_d.typeVars[j]).name))
      ((T_d.tyArg τs'' (T_d.typeVars[j]).name).getD (.var (T_d.typeVars[j]).name)))
  (hok₂ : SubstWfOk D T_d Δ τs' τs'')
  (ps₂ : ∀ i, i < T_d.typeVars.length →
    SubtypeVT D Δ Γ (T_d.tyVarVariance i)
      ((T_d.tyArg τs' (T_d.tyVarName i)).getD (.var (T_d.tyVarName i)))
      ((T_d.tyArg τs'' (T_d.tyVarName i)).getD (.var (T_d.tyVarName i))))

/-- ⭐⭐⭐ **THE NINETEEN-ARM DECLINE.**  A two-element chain of mutable-borrow
    blocks reaches `composeFuel`'s fall-through: **every one of the nineteen
    dispatch arms answers `none`.**

    ⚠ The seventh conjunct — `composeMutBorrow … = none` — is *the gap*.  It is
    the arm whose `F`-side counterpart `Gen.asMutBorrowBlkF?` **accepts this very
    element** (§1, `asMutBorrowBlkF?_mutBorrowBlk_isSome`).

    ⚠ RULE 59: every hypothesis of the dispatch is taken as a binder here —
    `Reachable`, `Fresh`, well-formedness of both endpoints, and the full
    `Normalised` bundle.  Nothing is assumed away. -/
theorem mutBorrowBlkPair_reaches_fallthrough (hD : D.WellFormed) :
    letI gL : Gen D Δ Γ .covariant
        ((Value.mutBorrow β₀ σp σc).substDecl T_d αs τs)
        ((Value.mutBorrow β₀ σp σc).substDecl T_d αs' τs') :=
      .subst T_d (.mutBorrow β₀ σp σc) αs αs' τs τs' hv hwf har hα₁ hτsh₁ hok₁ ps₁
    letI gR : Gen D Δ Γ .covariant
        ((Value.mutBorrow β₀ σp σc).substDecl T_d αs' τs')
        ((Value.mutBorrow β₀ σp σc).substDecl T_d αs'' τs'') :=
      .subst T_d (.mutBorrow β₀ σp σc) αs' αs'' τs' τs'' hv hwf har hα₂ hτsh₂ hok₂ ps₂
    letI c : GenChain D Δ Γ .covariant
        ((Value.mutBorrow β₀ σp σc).substDecl T_d αs τs)
        ((Value.mutBorrow β₀ σp σc).substDecl T_d αs'' τs'') :=
      GenChain.cons gL (GenChain.single gR)
    ∀ (hwa : ((Value.mutBorrow β₀ σp σc).substDecl T_d αs τs).WellFormed D Δ)
      (hwb : ((Value.mutBorrow β₀ σp σc).substDecl T_d αs'' τs'').WellFormed D Δ)
      (hr : c.Reachable) (hf : c.Fresh)
      (hn : MLe c.measure c.measure ∧ c.Normal ∧ c.NoRefl ∧
        (∀ s ∈ c.roots, Roots.Covers c.roots s) ∧ c.nodes.Subperm c.nodes ∧
        c.FlipFree ∧ ∀ S : GenKinds, c.AllUses S → c.AllUses S)
      (rec : ComposeRec D Δ (c.comp₁, c.decl, c.mass)),
      composeBox hwa hwb c hr hf ⟨c, hn⟩ rec = none ∧
      composeTuple hwa hwb c hr hf ⟨c, hn⟩ rec = none ∧
      composeAdt hwa hwb c hr hf ⟨c, hn⟩ rec = none ∧
      composeField hD hwa hwb c hr hf ⟨c, hn⟩ rec = none ∧
      composeMutLoan hwa hwb c hr hf ⟨c, hn⟩ rec = none ∧
      composeShrLoan hwa hwb c hr hf ⟨c, hn⟩ rec = none ∧
      composeMutBorrow hwa hwb c hr hf ⟨c, hn⟩ rec = none ∧
      composeShrBorrow hD hwa c ⟨c, hn⟩ = none ∧
      composeMutLoanSame hwa hwb c hr hf ⟨c, hn⟩ rec = none ∧
      composeShrLoanRight hwa hwb c hr hf ⟨c, hn⟩ rec = none ∧
      composeMutLoanDeadLeft hwa hwb c hr hf ⟨c, hn⟩ rec = none ∧
      composeShrLoanDeadLeft hwa hwb c hr hf ⟨c, hn⟩ rec = none ∧
      composeMutLoanRight hwa hwb c hr hf ⟨c, hn⟩ rec = none ∧
      composeMutLoanRightContra hwa hwb c hr hf ⟨c, hn⟩ rec = none ∧
      composeMutLoanRightInv hD hwa hwb c hr hf ⟨c, hn⟩ rec = none ∧
      composeForgetGate hD hwa c ⟨c, hn⟩ rec = none ∧
      composeForgetGateContra hD hwb c ⟨c, hn⟩ rec = none ∧
      composeForgetGateInv hD hwa hwb c ⟨c, hn⟩ rec = none ∧
      composeLoanCancel hwa hwb c hr hf ⟨c, hn⟩ rec = none := by
  intro hwa hwb hr hf hn rec
  refine ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl,
    rfl, rfl, rfl, rfl, ?_⟩
  have hps : (Gen.subst (D := D) (Δ := Δ) (Γ := Γ) (p := .covariant) T_d
      (.mutBorrow β₀ σp σc) αs αs' τs τs' hv hwf har hα₁ hτsh₁ hok₁ ps₁).pairStep?
      (Gen.subst T_d (.mutBorrow β₀ σp σc) αs' αs'' τs' τs'' hv hwf har hα₂
        hτsh₂ hok₂ ps₂) = none := rfl
  have hpc : (Gen.subst (D := D) (Δ := Δ) (Γ := Γ) (p := .covariant) T_d
      (.mutBorrow β₀ σp σc) αs αs' τs τs' hv hwf har hα₁ hτsh₁ hok₁
      ps₁).pairContract?
      (Gen.subst T_d (.mutBorrow β₀ σp σc) αs' αs'' τs' τs'' hv hwf har hα₂
        hτsh₂ hok₂ ps₂) = none := by
    unfold Gen.pairContract?
    split <;> rfl
  have hview : (GenChain.cons
      (Gen.subst (D := D) (Δ := Δ) (Γ := Γ) (p := .covariant) T_d
        (.mutBorrow β₀ σp σc) αs αs' τs τs' hv hwf har hα₁ hτsh₁ hok₁ ps₁)
      (GenChain.single (Gen.subst T_d (.mutBorrow β₀ σp σc) αs' αs'' τs' τs''
        hv hwf har hα₂ hτsh₂ hok₂ ps₂))).asLoanCancelBlk? = none :=
    -- ⭐ laneShr: the middle here genuinely IS a `mutBorrow`, so the mutable
    -- mid-pin cannot be supplied; the RIGHT element is a `Gen.subst`, which
    -- declines every block-contraction row.
    ScanDecline.asLoanCancelBlk?_cons_single_eq_none_bothNotBase _ _ hps hpc
      rfl rfl (by intro k hk; simp at hk) (by intro k hk; simp at hk)
  unfold composeLoanCancel
  split
  · rfl
  · rename_i h; rw [hview] at h; exact absurd h (by simp)


end Dispatch

/-! # §6 — ⭐⭐ **THE ROUTE: is the compose-side payload actually OBTAINABLE?**

Step 4 of the lane's brief.  ⛔ I designed no construction until §5 existed.

`Gen.asMutBorrow?`'s payload demands, for each child,

```
Descends child.measure parent.measure   ∧   child.nodes.Subperm/Sublist parent.nodes
```

and `Descends m m' = m.1 ≤ m'.1 ∧ m.2.1 ≤ m'.2.1 ∧ m.2.2 ≤ m'.2.2 ∧ (m.2.1 < m'.2.1 ∨ m.2.2 < m'.2.2)`.
Component `.1` is `Gen.npromoAt`.  §70.3's stale note claimed that component is
the obstruction.  Below, each component is settled separately and **the answer
differs by component** — which is why the fold's shape matters. -/

section Route

variable {p : Variance} {T_d : TypeDecl} {β₀ : Option Lifetime} {σp σc : Value}
  {αs αs' : List (Option Lifetime)} {τs τs' : List Value}

variable
  (hv : WfVariance D false p T_d (.mutBorrow β₀ σp σc))
  (hwf : (Value.mutBorrow β₀ σp σc).WellFormed D T_d.boundTyVarCtx)
  (har : (Value.mutBorrow β₀ σp σc).ArityOk D)
  (hα : ∀ l (hl : l < T_d.lifetimes.length),
    LftComp Γ (T_d.lifetimes[l]).variance
      (T_d.lftArg αs (T_d.lifetimes[l]).name)
      (T_d.lftArg αs' (T_d.lifetimes[l]).name))
  (hτsh : ∀ j (hj : j < T_d.typeVars.length),
    SharedSubtypeV D Δ Γ (T_d.typeVars[j]).variance
      ((T_d.tyArg τs (T_d.typeVars[j]).name).getD (.var (T_d.typeVars[j]).name))
      ((T_d.tyArg τs' (T_d.typeVars[j]).name).getD (.var (T_d.typeVars[j]).name)))
  (hok : SubstWfOk D T_d Δ τs τs')
  (ps : ∀ i, i < T_d.typeVars.length →
    SubtypeVT D Δ Γ (T_d.tyVarVariance i)
      ((T_d.tyArg τs (T_d.tyVarName i)).getD (.var (T_d.tyVarName i)))
      ((T_d.tyArg τs' (T_d.tyVarName i)).getD (.var (T_d.tyVarName i))))

/-- The parent block. -/
noncomputable abbrev par : Gen D Δ Γ p
    ((Value.mutBorrow β₀ σp σc).substDecl T_d αs τs)
    ((Value.mutBorrow β₀ σp σc).substDecl T_d αs' τs') :=
  .subst T_d (.mutBorrow β₀ σp σc) αs αs' τs τs' hv hwf har hα hτsh hok ps

/-- The **promise** child, exactly as `Gen.asMutBorrowBlkF?` builds it. -/
noncomputable abbrev promiseKid : Gen D Δ Γ p.reverse
    (σp.substDecl T_d αs τs) (σp.substDecl T_d αs' τs') :=
  .subst T_d σp αs αs' τs τs' hv.mutBorrow_inv_promise
    (Value.WellFormed.mutBorrow_iff.mp hwf).2.1 har.1 hα hτsh hok ps

/-- The **current** child, exactly as `Gen.asMutBorrowBlkF?` builds it. -/
noncomputable abbrev currentKid : Gen D Δ Γ p
    (σc.substDecl T_d αs τs) (σc.substDecl T_d αs' τs') :=
  .subst T_d σc αs αs' τs τs' hv.mutBorrow_inv_content
    (Value.WellFormed.mutBorrow_iff.mp hwf).2.2 har.2 hα hτsh hok ps

/-! ## §6.1 — component `.2.1` (`declSize`): **STRICT DROP, both children.** -/

theorem promise_declSize_lt :
    (promiseKid hv hwf har hα hτsh hok ps).declSize < (par hv hwf har hα hτsh hok ps).declSize := by
  simp only [Gen.declSize]
  simp
  omega

theorem current_declSize_lt :
    (currentKid hv hwf har hα hτsh hok ps).declSize < (par hv hwf har hα hτsh hok ps).declSize := by
  simp only [Gen.declSize]
  simp
  omega

/-! ## §6.2 — component `.2.2` (`mass`): **conserved exactly, and split.**

`Gen.mass (.subst T_d σ … ps) = Value.declOccW T_d w σ` with the **same** weight
function `w`, and `declOccW` of a `.mutBorrow` is the sum over its two halves.
So the two children's masses add up to the parent's, on the nose. -/

theorem mass_split :
    (par hv hwf har hα hτsh hok ps).mass
      = (promiseKid hv hwf har hα hτsh hok ps).mass
        + (currentKid hv hwf har hα hτsh hok ps).mass := rfl

theorem promise_mass_le :
    (promiseKid hv hwf har hα hτsh hok ps).mass ≤ (par hv hwf har hα hτsh hok ps).mass := by
  rw [mass_split hv hwf har hα hτsh hok ps]; omega

theorem current_mass_le :
    (currentKid hv hwf har hα hτsh hok ps).mass ≤ (par hv hwf har hα hτsh hok ps).mass := by
  rw [mass_split hv hwf har hα hτsh hok ps]; omega

/-! ## §6.3 — ⭐ `nodes`: **EQUAL, not merely a sublist.**

`Gen.nodes (.subst T_d _ … ps) = flatMapUpTo T_d.typeVars.length fun i hi => (ps i hi).nodes`
— it does **not mention `σ` at all.**  The children carry the *same* premise
family `ps`, so their node lists are *literally the parent's*. -/

theorem promise_nodes_eq :
    (promiseKid hv hwf har hα hτsh hok ps).nodes = (par hv hwf har hα hτsh hok ps).nodes := rfl

theorem current_nodes_eq :
    (currentKid hv hwf har hα hτsh hok ps).nodes = (par hv hwf har hα hτsh hok ps).nodes := rfl

theorem promise_nodes_subperm :
    (promiseKid hv hwf har hα hτsh hok ps).nodes.Subperm (par hv hwf har hα hτsh hok ps).nodes := by
  rw [promise_nodes_eq hv hwf har hα hτsh hok ps]

theorem current_nodes_sublist :
    (currentKid hv hwf har hα hτsh hok ps).nodes.Sublist (par hv hwf har hα hτsh hok ps).nodes := by
  rw [current_nodes_eq hv hwf har hα hτsh hok ps]

/-! ## §6.4 — component `.1` (`npromoAt`): ⛔ **THE ONE THAT DOES NOT HOLD.**

`Gen.npromoAt (.subst T_d _ … ps) = sumUpTo T_d.typeVars.length fun i hi => (ps i hi).npromoAt p`
— it does **not mention `σ` either**, but it *does* read the element's own
polarity `p`.  The promise child sits at `p.reverse`, and
`SubtypeVT.npromoAt` charges **disjoint halves by polarity**
(`.covariant h` charges `h.npromo` at `covariant`/`invariant` and `0` at
`contravariant`; `.contravariant h` the mirror).  So parent and promise child
read *different, complementary* halves of the same family and neither bounds the
other in general.  ⇒ ⛔ §70.3's mechanism is REAL for this component.

⭐ **But it does not matter, and the shipped tree already proves why.** -/

/-- ⭐⭐ **THE ROUTE, STATED.**  Both children satisfy `ConsumerReroute.DescendsNP` —
    `Descends` with its **first** component deleted — unconditionally, at **every**
    polarity, with a **strict** drop in `declSize`.

    ⭐ And `ConsumerReroute.DescendsNP` is *exactly* what `composeMutBorrow`'s
    ordering lemma consumes: `MLt.of_card_le_of_descends_normalised`
    (`SubtypeTCompose.lean`) binds the first components as `x`/`y` and **never
    mentions them in its conclusion**, and
    `ConsumerReroute.MLt.of_card_le_of_descendsNP_normalised` — already in the
    tree — proves the very same ordering lemma with the clause deleted.

    ⇒ **the measure permits the arm.**  What blocks it is the *declared type* of
    `Gen.asMutBorrow?`'s payload, nothing mathematical. -/
theorem promise_descendsNP :
    ConsumerReroute.DescendsNP (promiseKid hv hwf har hα hτsh hok ps).measure
      (par hv hwf har hα hτsh hok ps).measure :=
  ⟨Nat.le_of_lt (promise_declSize_lt hv hwf har hα hτsh hok ps),
    promise_mass_le hv hwf har hα hτsh hok ps,
    Or.inl (promise_declSize_lt hv hwf har hα hτsh hok ps)⟩

theorem current_descendsNP :
    ConsumerReroute.DescendsNP (currentKid hv hwf har hα hτsh hok ps).measure
      (par hv hwf har hα hτsh hok ps).measure :=
  ⟨Nat.le_of_lt (current_declSize_lt hv hwf har hα hτsh hok ps),
    current_mass_le hv hwf har hα hτsh hok ps,
    Or.inl (current_declSize_lt hv hwf har hα hτsh hok ps)⟩

end Route


/-! # §7 — REACHABILITY OF §5's SHAPE: the supply route, and exactly what is left

⚠ **I hold myself to the standard I applied to `BlockAdjacency` in §4.**
`mutBorrowBlkPair_reaches_fallthrough` takes `hr : c.Reachable` as a *binder*, so
it is true whether or not such a chain is reachable — and it is only
**load-bearing** if one is. This section supplies the route and says precisely
what is not yet discharged. ⛔ **Nothing here is claimed beyond what is proved.**

The route is the ADT **field descent** of a chain of two `Subtype-Adt` bases
(the shape `Scratch/ReachableBlockScalar.lean` uses, and — via `Subtype-Cons-Adt`
— the shape §4 certifies):

```
Reachable.entry        ⟨base adt, base adt⟩            -- reachable outright
Reachable.adtField     w.fs k                          -- reachable, one descent
```

⭐ and `Gen.adtBlockFields?` builds **each** element of `w.fs k` as
`Gen.adtBlockField … k` — a **block over the `k`-th DECLARED field type**. Take a
declaration whose `k`-th field type is a `.mutBorrow` and `w.fs k` is *exactly*
§5's two-mutable-borrow-block chain. -/

section Reach

variable {T : String} {n : Nat}
  {αs αs' αs'' : List (Option Lifetime)} {τs τs' τs'' : List Value}
  {a b c : Value}

/-- §7.1 — the **two-`Subtype-Adt`** chain's field view fires: three successive
    instantiations `a ≤ b ≤ c` of the same ADT. The `[base adt, base adt]`
    companion of §4.3, and the exact chain `Reachable.entry` admits. -/
theorem adt_adt_chain_asAdtField?_isSome (hD : D.WellFormed)
    (hva : a = .adt T αs τs) (hv' : b = .adt T αs' τs') (hw' : c = .adt T αs'' τs'')
    (hlenα₁ : αs.length = αs'.length)
    (hα₁ : ∀ i (hi : i < αs.length),
      LftComp Γ ((D.lookup T).lftVariance i) αs[i] (αs'[i]'(by omega)))
    (hlenτ₁ : τs.length = τs'.length)
    (hτ₁ : ∀ j (hj : j < τs.length),
      SubtypeVT D Δ Γ ((D.lookup T).tyVarVariance j) τs[j] (τs'[j]'(by omega)))
    (hlenα₂ : αs'.length = αs''.length)
    (hα₂ : ∀ i (hi : i < αs'.length),
      LftComp Γ ((D.lookup T).lftVariance i) αs'[i] (αs''[i]'(by omega)))
    (hlenτ₂ : τs'.length = τs''.length)
    (hτ₂ : ∀ j (hj : j < τs'.length),
      SubtypeVT D Δ Γ ((D.lookup T).tyVarVariance j) τs'[j] (τs''[j]'(by omega)))
    (hbk₁ : AdtBlockOk D Δ T αs αs' τs τs' n)
    (hbk₂ : AdtBlockOk D Δ T αs' αs'' τs' τs'' n) :
    ((GenChain.cons
        (Gen.base (D := D) (Δ := Δ) (Γ := Γ) (p := .covariant)
          (.covariant (SubtypeT.adt hva hv' hlenα₁ hα₁ hlenτ₁ hτ₁)))
        (GenChain.single (Gen.base (D := D) (Δ := Δ) (Γ := Γ) (p := .covariant)
          (.covariant (SubtypeT.adt hv' hw' hlenα₂ hα₂ hlenτ₂ hτ₂))))).asAdtField?
        hD n).isSome = true := by
  obtain ⟨w, hw⟩ := Option.isSome_iff_exists.mp
    (adt_asAdtField?_isSome (n := n) hD hva hv' hlenα₁ hα₁ hlenτ₁ hτ₁ hbk₁)
  obtain ⟨v, hvv⟩ := Option.isSome_iff_exists.mp
    (adt_asAdtField?_isSome (n := n) hD hv' hw' hlenα₂ hα₂ hlenτ₂ hτ₂ hbk₂)
  simp only [GenChain.asAdtField?, hw, hvv, Option.isSome_some]

end Reach


/-! ## §7.2 — ⚠ WHAT IS **NOT** DISCHARGED, AND THE CHEAPEST NEXT TEST

Discharged above and in §4:

* `Reachable.entry` admits `[base adt, base adt]` — no hypothesis at all;
* §7.1 / §4.3: the field view **fires** on it (so `Reachable.adtField` is not
  vacuous and `w.fs k` exists);
* `Reachable.adtField` then makes `w.fs k` **Reachable**;
* §5: **any** two-element chain of mutable-borrow blocks reaches the
  nineteen-way fall-through.

⛔ **NOT discharged — one reduction, named exactly:**

> that `w.fs k` — an `Option.get` through `GenChain.asAdtField?` and
> `Gen.adtBlockFields?`'s `Classical.propDecidable`-guarded `dite` — reduces to
> the literal `GenChain.cons (Gen.subst T_d σ …) (GenChain.single (Gen.subst T_d σ …))`
> with `σ` the `k`-th declared field type.

⚠ This is **the same reduction** `Scratch/ReachableBlockScalar.lean` left as its
single, explicitly-flagged measurement `sorry` (`reachable_allElemView_is_false`),
for the `.lit .i32` field. So it is a **known, isolated, previously-encountered**
plumbing obstacle — not a new mathematical gap, and not something my result
quietly depends on.

⭐ **Cheapest next test**, and it avoids the `Option.get` entirely: prove an
*equation* rather than an `isSome`, i.e.
`(chain).asAdtField? hD n = some ⟨…explicit AdtFieldsChain…⟩`, by the **same**
`simp only [Gen.asAdtField?, Gen.baseAdtFields?, SubtypeVT.adtFields?,
SubtypeT.adtFields?, Gen.adtBlockFields?, dif_pos hbk, …]` chain that already
discharges §4.1/§4.2/§7.1 **in one line each, first try.** Those three theorems
are the evidence that this route reduces; nobody has tried the equation form. -/


/-! # §12 — ⭐⭐ **THERE ARE (AT LEAST) TWO DISJOINT DISPATCH HOLES**

`Scratch/InvGatedDispatch.lean`'s `ce2_dispatch_gap` exhibits a chain
(`InvGatedServe.ceChain2`) on which all nineteen arms decline. §5 exhibits
another. ⛔ **They are not the same shape, and they cannot be**, because they
sit on **opposite sides of the `decl` axis** — the very axis the fleet's
measure-based partition uses.

| | `InvGatedServe.ceChain2` | ⭐ `mutBorrowBlkPair_reaches_fallthrough` (§5) |
|---|---|---|
| elements | **two `Gen.base`** | **two `Gen.subst` blocks** |
| polarity | `.invariant` | `.covariant` |
| endpoints | `.shrBorrow none Z` | `(.mutBorrow …).substDecl …` |
| `decl` | ⭐ **`= 0`** (`Gen.declSize (.base _) = 0`) | ⭐ **`> 0`** (`declSize_pos_of_isMutBorrowBlk`) |
| generality | one concrete chain | **universally quantified** over the declaration, declared type and all six argument lists |
| diagnosis | a **gate** the arm reads only at an END (HEAD-ONLY vs SCAN) | a **shape no arm has an arm for** (missing `subst` arm) |

⇒ ⛔⛔ **WIDENING `composeForgetGateInv` CANNOT CLOSE THE DISPATCH.** §5's chain
contains **no gate, no `base` element, and no invariant element**, so a gate arm
that reads the gate *wherever it sits* still finds nothing. The two holes need
**two different repairs**.

⚠ Stated **abstractly** below rather than by importing `InvGatedServe`, so that
this module does not couple to a file other lanes are actively editing. The
concrete instantiation is immediate: `ceChain2` is `.cons (.base _) (.single (.base _))`,
hence `AllBase`. -/

section Disjoint

variable {p : Variance}

/-- **A chain all of whose elements are real derivations.**  `ceChain2` is one. -/
def AllBase : {a b : Value} → GenChain D Δ Γ p a b → Prop
  | _, _, .single g => Gen.IsBase g
  | _, _, .cons g t => Gen.IsBase g ∧ AllBase t

/-- An all-`base` chain has `decl = 0`: `Gen.declSize (.base _) = 0`. -/
theorem allBase_decl_zero :
    ∀ {a b : Value} (c : GenChain D Δ Γ p a b), AllBase c → c.decl = 0
  | _, _, .single g, h => by
      cases g with
      | base _ => rfl
      | _ => exact absurd h id
  | _, _, .cons g t, h => by
      have h' : Gen.IsBase g ∧ AllBase t := h
      cases g with
      | base _ =>
          have := allBase_decl_zero t h'.2
          simp only [GenChain.decl, Gen.declSize]
          omega
      | _ => exact absurd h'.1 id

/-- ⭐ A chain carrying a mutable-borrow block has `decl > 0`, at any position. -/
theorem chain_decl_pos_of_any :
    ∀ {a b : Value} (c : GenChain D Δ Γ p a b), AnyMutBorrowBlk c → 0 < c.decl
  | _, _, .single g, h => declSize_pos_of_isMutBorrowBlk g h
  | _, _, .cons g t, h => by
      rcases (h : IsMutBorrowBlk g ∨ AnyMutBorrowBlk t) with h | h
      · have := declSize_pos_of_isMutBorrowBlk g h
        simp only [GenChain.decl]; omega
      · have := chain_decl_pos_of_any t h
        simp only [GenChain.decl]; omega

/-- ⭐⭐ **THE DISJOINTNESS.**  No chain is both. -/
theorem allBase_not_anyMutBorrowBlk {a b : Value} (c : GenChain D Δ Γ p a b)
    (hb : AllBase c) : ¬ AnyMutBorrowBlk c := by
  intro hm
  have h0 := allBase_decl_zero c hb
  have hp := chain_decl_pos_of_any c hm
  omega

/-- ⭐⭐⭐ **TWO HOLES, NOT ONE — as arithmetic on the `decl` axis.**
    A witness of the all-`base` (`decl = 0`) kind and a witness of the
    block-bearing (`decl > 0`) kind are **necessarily different chains**, so a
    repair that serves one leaves the other standing. -/
theorem two_holes_are_distinct {a b a' b' : Value}
    (c₁ : GenChain D Δ Γ p a b) (c₂ : GenChain D Δ Γ p a' b')
    (h₁ : AllBase c₁) (h₂ : AnyMutBorrowBlk c₂) : c₁.decl ≠ c₂.decl := by
  have h0 := allBase_decl_zero c₁ h₁
  have hp := chain_decl_pos_of_any c₂ h₂
  omega

end Disjoint

/-! # §13 — ⭐ THE DECLINE, MADE ROBUST TO ARM WIDENING

⚠ `laneH4` is authorised to widen `composeForgetGateInv` so the invariant gate
arm reads the gate **wherever it sits** rather than only at an end. §5's
nineteen conjuncts are proved **18 × `rfl`**, and a `rfl` can break when a
definition moves **even though the statement stays true.**

⭐ So the *semantic* reason §5's chain declines is recorded separately here, in a
form that does **not** depend on any arm's current definition: **no element of
the chain is read by ANY of the fourteen element views.** Any arm — present or
widened, HEAD-ONLY or SCAN, at any position — is a fold or scan over element
views, and every element view answers `none` at every position. -/

section Robust

variable {p : Variance}

/-- ⭐⭐ **Position-independent decline.**  On a chain **all** of whose elements
    are mutable-borrow blocks, **every one of the fourteen element views declines
    at every position.**  ⇒ no arm can fire by finding a readable element
    *somewhere*, so widening an arm from HEAD-ONLY to SCAN **cannot** rescue it.
    ⛔ This is the collision-proof core of §5, and it survives any change to the
    dispatch that keeps arms built out of element views. -/
theorem allBlocks_every_view_declines_everywhere :
    ∀ {a b : Value} (c : GenChain D Δ Γ p a b),
      (∀ {x y : Value} (g : Gen D Δ Γ p x y), IsMutBorrowBlk g →
        ∀ (hnr : g.isRefl? = none),
          g.asMutLoan? = none ∧ g.asShrLoan? = none ∧
          g.asMutBorrow? = none ∧ g.asShrBorrow? = none ∧
          g.asMutLoanSameLast? = none ∧ g.asShrLoanRightLast? = none ∧
          g.asMutLoanDeadLeftFirst? = none ∧ g.asShrLoanDeadLeftFirst? = none ∧
          g.asMutLoanRightLast? = none ∧ g.asForgetGate? = none ∧
          g.asForgetGateFirst? = none ∧
          (Gen.asBox? g hnr) = none ∧ (Gen.asTuple? g hnr) = none ∧
          g.asAdtHeader? = none) :=
  fun _ => fun g h hnr => fourteenViews_none_of_isMutBorrowBlk g h hnr

/-- ⭐ In particular the two **gate** views — the ones `composeForgetGate`,
    `composeForgetGateContra`, `composeForgetGateInv` and
    `composeMutLoanRightInv` are built from — decline a mutable-borrow block.
    ⇒ `laneH4`'s widening changes nothing on §5's chain. -/
theorem gate_views_decline_on_mutBorrowBlk {a b : Value} (g : Gen D Δ Γ p a b)
    (h : IsMutBorrowBlk g) (hnr : g.isRefl? = none) :
    g.asForgetGate? = none ∧ g.asForgetGateFirst? = none :=
  ⟨(fourteenViews_none_of_isMutBorrowBlk g h hnr).2.2.2.2.2.2.2.2.2.1,
    (fourteenViews_none_of_isMutBorrowBlk g h hnr).2.2.2.2.2.2.2.2.2.2.1⟩

end Robust

/-! # §14 — ⭐⭐ THE DECLINE-DETECTION HAZARD: **"A STUCK TERM IS NOT A VERDICT"**

The fleet hazard, stated: `Gen.pairContract?` / `Gen.pairContractBlk?` guard on
`D.WellFormed ∧ a.WellFormed D Δ` via **`Classical.propDecidable`**, leaving a
`dite` that **neither reduces nor fires**.  Concluding "declines" from a *stuck*
reduction is a claim about **reducibility**, not about **semantics**.

⚠ **This hazard landed squarely on me**: arm 19 (`composeLoanCancel`) was the
**only** one of §5's nineteen that resisted `rfl`, for exactly this reason.

✅ **I did not misread it, and here is the audit trail rather than an assertion:**

* I did **not** infer decline from the stuck term. I discharged
  `Gen.pairContract? = none` with `unfold Gen.pairContract?; split <;> rfl` —
  ⭐ **that IS splitting the `dite` and checking BOTH branches**;
* the `pairContractBlk?` layer went through
  `ScanDecline.asLoanCancelBlk?_cons_single_eq_none`, whose own proof splits the
  second `dite` (`case isTrue` via `contractShrBlk?_eq_none_of_mid`,
  `case isFalse => rfl`);
* the other **eighteen** arms are genuine `rfl`s. ⚠ A **successful** `rfl`
  *is* a verdict — it proves the equation definitionally. The hazard is about
  inferring a verdict from a reduction that **failed or got stuck**, which is a
  thing I never did.

⭐ Both branches are recorded as a standalone, citable theorem below rather than
being buried inside §5's proof — so the next lane can reuse it instead of
rediscovering the hazard.

⚠ Note my reason differs from `laneH4`'s: theirs is
`SubtypeVT.pairContract? | invariant _ _ => exact none` (the contraction never
fires **at invariant**). Mine is `Gen.pairContract? | subst … => exact none` —
it never fires **on a block**, at any polarity. Two independent reasons, same
`dite` hazard. -/

section Hazard

variable {p : Variance}

/-- ⭐ **Both branches of the classical `dite`, checked.**  `Gen.pairContract?`
    declines whenever its **left** element is not a real derivation: the
    `then` branch cases on `g` and answers `none` for `subst`/`declSub`/`flip`/
    `both`; the `else` branch is `none` outright.
    ⛔ Proved by `split`, **not** by `rfl` — `rfl` cannot step a
    `Classical.propDecidable` guard, and its failure would have been no evidence. -/
theorem pairContract?_eq_none_of_notBase {a m b : Value}
    (g : Gen D Δ Γ p a m) (h : Gen D Δ Γ p m b) (hg : Coverage.NotBase g) :
    g.pairContract? h = none := by
  unfold Gen.pairContract?
  split
  · cases g with
    | base _ => exact absurd hg id
    | subst _ _ _ _ _ _ _ _ _ _ _ _ _ => rfl
    | declSub _ _ _ _ _ _ _ _ _ _ _ _ _ => rfl
    | flip _ => rfl
    | both _ _ => rfl
  · rfl

/-- The mutable-borrow-block instance. -/
theorem pairContract?_eq_none_of_isMutBorrowBlk {a m b : Value}
    (g : Gen D Δ Γ p a m) (h : Gen D Δ Γ p m b) (hg : IsMutBorrowBlk g) :
    g.pairContract? h = none :=
  pairContract?_eq_none_of_notBase g h (notBase_of_isMutBorrowBlk g hg)

/-! ## §14.1 — ⚠ POSITIVE CONTROL: the method can say **FIRES**

*"A 'declines' result from a method that can only say 'declines' is worthless."*
This module's method demonstrably reports **both** answers, on the same shapes,
with the same tactics:

| answer | decl |
|---|---|
| **FIRES** | `asMutBorrowBlkF?_mutBorrowBlk_isSome` (`rfl`), `chain_asMutBorrowBlkF?_single_isSome` |
| **FIRES** | `consAdt_asAdtField?_isSome`, `adt_asAdtField?_isSome`, `consAdt_adt_chain_asAdtField?_isSome`, `adt_adt_chain_asAdtField?_isSome` — all through the **same** `dif_pos` on a `Classical.propDecidable` guard that §14 warns about |
| **DECLINES** | §1–§3, §5 |

⭐ Six positive results, three of them stepping *through* the very
`Classical.propDecidable` `dite` layer the hazard concerns
(`Gen.adtBlockFields?`'s `AdtBlockOk` guard) and coming out `some`. So the
apparatus is **not** decline-only, and the `dite`s in question are **not**
uniformly stuck. -/

end Hazard

/-! # §15 — ⭐⭐ RULE 39 SWEEP OF THE WHOLE FAMILY, AND A **SECOND, OPPOSITE**
    DIVERGENCE THE DOCSTRING DOES NOT MENTION

⚠ Prompted by `laneH4`'s result that `GenChain.forgetGateBackWalk?` is **named**
`…Walk?`, its **docstring says it walks to the last element**, and it is *still*
END-KEYED — *"neither the name NOR the docstring is evidence."*

## §15.1 — the family, enumerated

The **shipped** mutable-borrow family (excluding `Scratch/` prototypes) has
**exactly six** members:

| decl | level | recursion |
|---|---|---|
| `Gen.asMutBorrow?` | element | none |
| `Gen.asMutBorrowF?` | element | none (sees through **one** `.flip`) |
| `Gen.asMutBorrowB?` | element | none (sees through **one** `.both`) |
| `Gen.asMutBorrowBlkF?` | element | none |
| `GenChain.asMutBorrow?` | chain | ⭐ **TOTAL FOLD** (proved, both directions) |
| `GenChain.asMutBorrowBlkF?` | chain | ⭐ **TOTAL FOLD** (proved, both directions) |

⭐ **There is no `…Walk?`, `…Scan?` or `…Or?` variant anywhere in the shipped
mutable-borrow family** — in sharp contrast to the gate family's **eight**
walkers across 139 idiom sites. ⇒ the specific trap that caught `laneH4`
(*"walk" names the transport, not the gate's position*) **cannot arise here**;
and the two members that *do* recurse are folds **by proof**
(`both_views_are_total_folds`, §3.1), not by docstring.

## §15.2 — ⭐⭐ BUT COMPARING THE ARMS FOUND A DIVERGENCE THE DOCSTRING OMITS

`Gen.asMutBorrowBlkF?`'s shipped docstring says:

> *"Agrees with `Gen.asMutBorrowB?` on `base` and `both` up to forgetting the
> obligations the `F` side does not read; the `subst` arm is §70.3's row."*

⚠ Every word of that is **true**, and it is still **misleading by omission**: it
names `base`, `both` and `subst` — and is silent about **`flip`**, where the two
views diverge **in the opposite direction**:

* `Gen.asMutBorrowBlkF?` has `| flip _ => exact none` — ⛔ **flip-BLIND**;
* `Gen.asMutBorrowB?` falls through to `Gen.asMutBorrowF?`, which **does** read
  through one `.flip` (that arm was added in §70's step 1).

⇒ ⭐ **the two views differ in TWO arms, not one, and in OPPOSITE directions**:

| arm | `asMutBorrowB?` (compose side) | `asMutBorrowBlkF?` (`F` side) |
|---|---|---|
| `subst`⟨`.mutBorrow`⟩ | ⛔ **declines** | ✅ accepts ← §1, **my gap** |
| ⭐ `flip` | ✅ **accepts** | ⛔ **declines** ← **this section** |
| `base`, `both`, `declSub` | agree | agree |

⚠ Anyone reading the docstring alone would conclude the `F` side is *uniformly*
the more permissive of the two. **It is not.** Neither view dominates the other
today. -/

section Sweep

variable {p : Variance}

/-- ⛔ **The `F`-side view is FLIP-BLIND** — `| flip _ => exact none`. -/
theorem asMutBorrowBlkF?_flip_eq_none {a b : Value} (g : Gen D Δ Γ p a b) :
    (Gen.flip g).asMutBorrowBlkF? = none := rfl

/-- ⭐⭐ **THE SECOND DIVERGENCE, AND IT POINTS THE OTHER WAY.**  On a `.flip` of
    any element the compose-side view reads, `asMutBorrowB?` **fires** and
    `asMutBorrowBlkF?` **declines** — the exact mirror of §1.

    ⚠ Non-vacuous: `Gen.asMutBorrow?` demonstrably fires on `base`
    `Subtype-MutableBorrow` derivations, which is the case the whole compose-side
    borrow route is built on. -/
theorem flip_divergence {a b : Value} (g : Gen D Δ Γ p a b)
    (h : g.asMutBorrow?.isSome = true) :
    (Gen.flip g).asMutBorrowB?.isSome = true ∧
      (Gen.flip g).asMutBorrowBlkF? = none := by
  refine ⟨?_, rfl⟩
  cases hg : g.asMutBorrow? with
  | none => rw [hg] at h; exact absurd h (by simp)
  | some w => simp only [Gen.asMutBorrowB?, Gen.asMutBorrowF?, hg, Option.isSome_some]

/-- ⭐ **NEITHER VIEW DOMINATES THE OTHER — today.**  Each accepts something the
    other declines.  ⚠ This is the fact the docstring's "agrees on `base` and
    `both`" hides, and it is load-bearing for the routing fold: after a `subst`
    arm is added to `Gen.asMutBorrow?`, the compose side becomes **strictly more
    permissive** than the `F` side (it would then read `subst` *and* `flip`,
    where the `F` side reads only `subst`).  ⇒ the fold does **not** merely make
    the two agree; it **inverts** the containment. -/
theorem neither_view_dominates {a b : Value}
    (blk : Gen D Δ Γ p a b) (hblk : IsMutBorrowBlk blk)
    {x y : Value} (g : Gen D Δ Γ p x y) (hg : g.asMutBorrow?.isSome = true) :
    (blk.asMutBorrowB? = none ∧ blk.asMutBorrowBlkF?.isSome = true) ∧
    ((Gen.flip g).asMutBorrowB?.isSome = true ∧
      (Gen.flip g).asMutBorrowBlkF? = none) :=
  ⟨⟨asMutBorrowB?_eq_none_of_isMutBorrowBlk blk hblk,
    asMutBorrowBlkF?_isSome_of_isMutBorrowBlk blk hblk⟩,
   flip_divergence g hg⟩

end Sweep

/-! # §16 — ⭐⭐ RE-CHECKING MY ROUTE AGAINST A **STALE PREMISE** I WAS BRIEFED ON

⚠ I was briefed that the shared end-read arm was "missing".  `laneH1` found that
**stale**: `GenChain.asMutLoanSame?`'s `cons` none-branch is **not**
`| none => none` — it holds R1's fold **`GenChain.endReadArm? g blk`** — and
`GenChain.asShrLoanRight?` carries the mirror fold `GenChain.shrEndReadArm?`.

⛔⛔ **THIS LANDS DIRECTLY ON §5**, and I nearly missed it. `Step/Loans.lean`'s
own docstring at that fold spells out the hazard:

> *"The `cons`-`none` alternative above promoted the chain's **second-to-last**
> element from irrelevant to a scrutinee: before the fold, `asMutLoanSame? c = none`
> depended on the LAST element alone, so a site could carry a wholly symbolic
> front and still be `rfl`.  **It cannot any more.**"*

⭐ §5's chain is `.cons blk₁ (.single blk₂)` — **exactly** the `.cons g (.single blk)`
shape that triggers the fold. So §5's conjuncts **9** (`composeMutLoanSame`) and
**10** (`composeShrLoanRight`) run *through* `endReadArm?` / `shrEndReadArm?`.

✅ **They are still true** — the `rfl`s compiled against the *current* definitions,
so the fold was exercised, not bypassed. ⛔ **But an incidental `rfl` is not a
citable fact** (method standard: *"a decline row must cite a declaration
`#print axioms` accepts, or carry the word unproved"*), so the reason is proved
standalone here.

⭐ **The reason is robust, not accidental**: at `.covariant`, `endReadArm?`
requires `g.asMutLoanSameLast?` to fire on the **second-to-last** element, and
that element of §5's chain is a **block** — declined by
`Coverage.elevenViews_none_of_notBase`. The front is *not* "wholly symbolic and
therefore unexamined"; it **is** examined, and it declines.

⭐⭐ **Strengthened by `laneUses` after the laneLoan §L1 landing.**  The "at `.covariant`"
qualifier above is no longer needed: §L1 gave `endReadArm?` real `contravariant` / `invariant`
arms, and those arms scrutinise the **same** head view first, so the reason quoted above holds
verbatim at all three polarities.  `endReadArm?_eq_none_of_isMutBorrowBlk` and its shared twin
below were therefore generalised from `Gen D Δ Γ .covariant` to `Gen D Δ Γ p`.  ⚠ Note the
direction: §L1 **widened** the arm, and the decline lemma got **wider** too — because the
widening was polarity-uniform rather than adding a new way to fire. -/

section StaleFold

/-- ⭐ **R1's fold declines on a mutable-borrow block front.**  `endReadArm?`
    needs `asMutLoanSameLast?` on the left element; a block is not a `base`.

    ⭐ **Generalised from `.covariant` to all three polarities by `laneUses`.**  It was written
    when `GenChain.endReadArm?` declined outright off-covariant, so its `.covariant` type
    ascription cost nothing.  The laneLoan §L1 landing made the arm **polarity-uniform** — the
    con/inv arms read the *same* head view as their first scrutinee — so the covariant
    restriction is now pure loss.  The proof routes through the polarity-generic
    `GenChain.endReadArm?_eq_none_of_head` instead of `simp only [GenChain.endReadArm?]`, which
    would only reduce at `.covariant`. -/
theorem endReadArm?_eq_none_of_isMutBorrowBlk {a m b : Value}
    (g : Gen D Δ Γ p a m) (blk : Gen D Δ Γ p m b)
    (hg : IsMutBorrowBlk g) : GenChain.endReadArm? g blk = none :=
  GenChain.endReadArm?_eq_none_of_head g blk
    ((fourteenViews_none_of_isMutBorrowBlk g hg
      (isRefl?_none_of_isMutBorrowBlk g hg)).2.2.2.2.1)

/-- ⭐ The **shared** mirror fold declines for the same reason.
    ⭐ Generalised to all three polarities by `laneUses`; see the mutable twin. -/
theorem shrEndReadArm?_eq_none_of_isMutBorrowBlk {a m b : Value}
    (g : Gen D Δ Γ p a m) (blk : Gen D Δ Γ p m b)
    (hg : IsMutBorrowBlk g) : GenChain.shrEndReadArm? g blk = none :=
  GenChain.shrEndReadArm?_eq_none_of_head g blk
    ((fourteenViews_none_of_isMutBorrowBlk g hg
      (isRefl?_none_of_isMutBorrowBlk g hg)).2.2.2.2.2.1)

end StaleFold

/-! # §17 — ⭐⭐ THE ORIENTATION HYPOTHESIS: **REFUTED FOR MY GAP**, but it found
    a fourth hole of a *different* kind

You asked whether my gap is a third instance of the orientation pattern
(`laneH4`: missing `(comparison, gate)` where `(gate, comparison)` exists;
`laneH1`: missing `[block, gate]` where `[gate, block]` exists).

## ⛔ §17.1 — NO. My gap has no orientation, because it has no pair.

`Gen.asMutBorrow?` is a **unary element view**.  It has a `base` arm and no
`subst` arm (§1). There is no left/right, no pair, and therefore **nothing an
orientation-symmetric fix could act on**.  ⇒ ⛔ **an orientation-symmetric
contraction fix would serve `laneH4` and `laneH1` and would NOT serve me.**
Please do not cost my route as covered by it.

## ⭐ §17.2 — But the sweep found a **FOURTH** hole, in the family you flagged

Reading `Step/BlockCancel.lean` to answer the question:

* `Gen.contractShrBlk?` takes `(g : Gen … a m) (h : Gen … m b)`, requires `g` to be
  `base (.covariant (.shrBorrowDeadRight …))` — **the GATE** — and `h` to satisfy
  `0 < h.declSize` — **the BLOCK**.  ⇒ orientation **`[gate, block]`**, exactly as
  reported, confirmed at source.
* ⭐⭐ **`Step/BlockCancel.lean` contains ZERO occurrences of `mutBorrowDeadRight`.**
  The contraction family has a **shared**-borrow member and **no mutable-borrow
  member at all** — in *either* orientation.

⇒ ⭐ the contraction family is incomplete along **two independent axes**:
**orientation** (`[gate,block]` only — `laneH1`) and **family**
(shared only, mutable absent — new). ⚠ `composeLoanCancel`'s docstring claims the
borrow mirror *"is absorbed by `composeLoanCancel`, at `covariant` and
`contravariant`"*; that claim is about `Gen.pairContract?`'s own rows, **not**
about a block-aware contraction, and there is none for mutable borrows.
⛔ **UNPROVED** — I have not tested whether a mutable-borrow block *needs* one;
I am reporting the absence as an enumeration, not as a defect.

## ⭐ §17.3 — the pattern that *does* unify all four

Not "orientation" but: ⭐ **a view written for one representative of a symmetry
class, with the other representatives never added.**

| lane | class | representative present | missing |
|---|---|---|---|
| `laneH4` | pair orientation | `(gate, comparison)` | `(comparison, gate)` |
| `laneH1` | pair orientation | `[gate, block]` | `[block, gate]` |
| ⭐ **laneDecl (mine)** | **element constructor** | `base` | ⭐ **`subst`** |
| ⭐ **new (§17.2)** | **borrow family** | shared | ⭐ **mutable** |

⇒ ⛔ **one orientation-symmetric fix serves rows 1–2 and neither of rows 3–4.**
That is the actionable content: **the dispatch is incomplete along at least three
different symmetry axes, and they need separate repairs.** -/

/-! # §10 — AXIOM AUDIT: **every** declaration in this module, printed DIRECTLY

⚠ Fleet standard, adopted after a `sorryAx` dependency hid behind two theorems
whose docstrings claimed them proved.  ⭐ The distinction that matters: printing
only the headline results shows *"no `sorryAx` reached me"*; printing **every**
declaration shows *"no declaration in this module uses one."*  Below is the
second.  Count is checked against the file mechanically — see the report. -/



/-! # §10 — AXIOM AUDIT: **every** declaration in this module, printed DIRECTLY

⚠ Fleet standard, adopted after a lane changed `<;>` to `;` to silence a lint,
`;` ran on only the first goal, and **Lean recorded a `sorryAx` rather than an
error** — which a top-line "Build completed successfully" hides completely.

⭐ The distinction that matters: printing only headline results shows *"no
`sorryAx` reached me"*; printing **every** declaration shows *"no declaration in
this module uses one."*  Below is the second.

⭐ Coverage is verified by a `comm -23` **set difference** of declared-vs-audited
names, not by an eyeballed count — see the report.  A partial audit is itself a
standing test that cannot fail. -/







section Audit
#print axioms DeclPosMutBorrowBlk.asMutBorrow?_mutBorrowBlk_eq_none
#print axioms DeclPosMutBorrowBlk.asMutBorrowF?_mutBorrowBlk_eq_none
#print axioms DeclPosMutBorrowBlk.asMutBorrowB?_mutBorrowBlk_eq_none
#print axioms DeclPosMutBorrowBlk.asMutBorrowBlkF?_mutBorrowBlk_isSome
#print axioms DeclPosMutBorrowBlk.IsMutBorrowBlk
#print axioms DeclPosMutBorrowBlk.isBlock_of_isMutBorrowBlk
#print axioms DeclPosMutBorrowBlk.notBase_of_isMutBorrowBlk
#print axioms DeclPosMutBorrowBlk.isLoanOrBorrowBlock_of_isMutBorrowBlk
#print axioms DeclPosMutBorrowBlk.asMutBorrowB?_eq_none_of_isMutBorrowBlk
#print axioms DeclPosMutBorrowBlk.asMutBorrowBlkF?_isSome_of_isMutBorrowBlk
#print axioms DeclPosMutBorrowBlk.value_sizeOf_pos
#print axioms DeclPosMutBorrowBlk.declSize_pos_of_isMutBorrowBlk
#print axioms DeclPosMutBorrowBlk.chain_asMutBorrow?_single_eq_none
#print axioms DeclPosMutBorrowBlk.chain_asMutBorrow?_cons_eq_none_of_head
#print axioms DeclPosMutBorrowBlk.chain_asMutBorrow?_cons_eq_none_of_tail
#print axioms DeclPosMutBorrowBlk.AnyMutBorrowBlk
#print axioms DeclPosMutBorrowBlk.chain_asMutBorrow?_eq_none_of_any
#print axioms DeclPosMutBorrowBlk.chain_asMutBorrowBlkF?_single_isSome
#print axioms DeclPosMutBorrowBlk.chain_asMutBorrowBlkF?_cons_eq_none_of_head
#print axioms DeclPosMutBorrowBlk.chain_asMutBorrowBlkF?_cons_eq_none_of_tail
#print axioms DeclPosMutBorrowBlk.both_views_are_total_folds
#print axioms DeclPosMutBorrowBlk.chain_gap
#print axioms DeclPosMutBorrowBlk.consAdt_asAdtField?_isSome
#print axioms DeclPosMutBorrowBlk.adt_asAdtField?_isSome
#print axioms DeclPosMutBorrowBlk.consAdt_adt_chain_asAdtField?_isSome
#print axioms DeclPosMutBorrowBlk.fourteenViews_none_of_isMutBorrowBlk
#print axioms DeclPosMutBorrowBlk.isRefl?_none_of_isMutBorrowBlk
#print axioms DeclPosMutBorrowBlk.mutBorrowBlkPair_reaches_fallthrough
#print axioms DeclPosMutBorrowBlk.par
#print axioms DeclPosMutBorrowBlk.promiseKid
#print axioms DeclPosMutBorrowBlk.currentKid
#print axioms DeclPosMutBorrowBlk.promise_declSize_lt
#print axioms DeclPosMutBorrowBlk.current_declSize_lt
#print axioms DeclPosMutBorrowBlk.mass_split
#print axioms DeclPosMutBorrowBlk.promise_mass_le
#print axioms DeclPosMutBorrowBlk.current_mass_le
#print axioms DeclPosMutBorrowBlk.promise_nodes_eq
#print axioms DeclPosMutBorrowBlk.current_nodes_eq
#print axioms DeclPosMutBorrowBlk.promise_nodes_subperm
#print axioms DeclPosMutBorrowBlk.current_nodes_sublist
#print axioms DeclPosMutBorrowBlk.promise_descendsNP
#print axioms DeclPosMutBorrowBlk.current_descendsNP
#print axioms DeclPosMutBorrowBlk.adt_adt_chain_asAdtField?_isSome
#print axioms DeclPosMutBorrowBlk.AllBase
#print axioms DeclPosMutBorrowBlk.allBase_decl_zero
#print axioms DeclPosMutBorrowBlk.chain_decl_pos_of_any
#print axioms DeclPosMutBorrowBlk.allBase_not_anyMutBorrowBlk
#print axioms DeclPosMutBorrowBlk.two_holes_are_distinct
#print axioms DeclPosMutBorrowBlk.allBlocks_every_view_declines_everywhere
#print axioms DeclPosMutBorrowBlk.gate_views_decline_on_mutBorrowBlk
#print axioms DeclPosMutBorrowBlk.pairContract?_eq_none_of_notBase
#print axioms DeclPosMutBorrowBlk.pairContract?_eq_none_of_isMutBorrowBlk
#print axioms DeclPosMutBorrowBlk.asMutBorrowBlkF?_flip_eq_none
#print axioms DeclPosMutBorrowBlk.flip_divergence
#print axioms DeclPosMutBorrowBlk.neither_view_dominates
#print axioms DeclPosMutBorrowBlk.endReadArm?_eq_none_of_isMutBorrowBlk
#print axioms DeclPosMutBorrowBlk.shrEndReadArm?_eq_none_of_isMutBorrowBlk
end Audit

end DeclPosMutBorrowBlk
end BorrowCheck.BC
