/-
  BorrowCheck.BC.Proofs.Transitivity.Scratch.ChainCombination —
  **was a scratch experiment; now load-bearing.**

  ⛔ **STALE AS OF THE PROMOTION — this module IS now in the shipped `BC`
  closure** (`lake build BC`, via `BC/Proofs/Transitivity.lean` →
  `Scratch/Assembly.lean`).  It stays under `Scratch/` and stays registered in
  `Scratch.lean`, so it is now checked by **both** targets; but it is no longer
  "outside the construction", and a change here can redden `lake build BC`.

  §73 of `reports/report-nodes-gate-agent.md`.

  This module formalises the piece §68.7 derived **by hand** and flagged as such,
  and which §68–§72 all left untouched: the **chain-level combination**.

  §68.7's last bullet is the load-bearing one, and it is the only one that needs
  the endpoint inversion table:

  > What is left is an all-`C` chain, and the table's `pred ∩ C` column is a
  > *singleton family* at every shape … So **an all-`C` chain is uniform in
  > family**, and the family's all-element view is exactly the guard for it.

  That is what is proved here, in three layers:

  * **§1** — `Fam`, the seven structural-comparison families, and `fam?` on
    `SubtypeT` / `SubtypeVT` / `Gen`.  The four ADT rules are **one** family,
    because `SubtypeT.adtHeader?` reads all four (§68.1).
  * **§2** — `fam_agree`: two *adjacent* comparisons are in the same family.
    This is the endpoint inversion table of §6 of `Coverage.lean`, applied at
    the value between them.  Eight shape lemmas feed it.
  * **§3** — `allComparison_uniform`: an all-comparison chain is uniformly one
    family; and `allFam_covered`: a uniform chain's family view fires.  Together
    (`allComparison_covered`) they are §68.7's conclusion for the all-`C`
    fragment.

  Nothing here is imported by `BorrowCheck.BC`.  It contains **no `sorry`** and
  **no `axiom`**.

  §4–§7 (§73.8) add §68.6's two adjacency facts, §68.7's two walks and the
  assembly `covBase_covered_or_gate`.

  §8–§11 (§74) settle the last structural unknown §73.8(c) recorded:

  * **§8** — `asMutLoanRight?_isSome_gateCons`, the **position-general
    `(G′, C)` lemma**, which §73.8(c) said "does not exist and may not be
    true"; the three gate-successor table readings; `succ_of_gate`; and the
    position-general `(G, C)` contraction.
  * **§9** — the **last-gate analysis**, `covBase_coveredOrLastGate`.
  * **§10** — ⚠ the **refutation** of §73.8(c)'s conjectured statement.
  * **§11** — from "a view fires" to "`composeFuel` does not fall through".
-/
import BorrowCheck.BC.Proofs.Transitivity.Scratch.Coverage

namespace BorrowCheck.BC
namespace Coverage

variable {D : DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx}

/-! ## §1 — the seven structural-comparison families -/

/-- **The structural comparison families.**  `C` of §68.6's table, quotiented by
    "which chain-level view claims it".  The four ADT rules are one family: they
    are all read by `Gen.asAdtHeader?` (§68.1), and §68.6's table shows they are
    closed under adjacency (`consAdt : cons → adt`, `adtStruct : adt → cons`). -/
inductive Fam : Type
  | box | tuple | mutLoan | shrLoan | mutBorrow | shrBorrow | adt
  deriving DecidableEq, Repr

/-- **The family of a rule**, `none` on the nine non-comparisons: `refl`, the two
    introductions `I`, the two eliminations `E`, the three gates `G` and the
    fourth gate `G′` (`mutLoanRight`). -/
def _root_.BorrowCheck.BC.SubtypeT.fam? {D : DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx} {a b : Value} : SubtypeT D Δ Γ a b → Option Fam
  | .box _ _ _ => some .box
  | .tuple _ _ _ _ => some .tuple
  | .mutLoan _ _ _ _ => some .mutLoan
  | .shrLoan _ _ _ _ => some .shrLoan
  | .mutBorrow _ _ _ _ _ => some .mutBorrow
  | .shrBorrow _ _ _ _ => some .shrBorrow
  | .adt _ _ _ _ _ _ => some .adt
  | .cons _ _ _ _ _ => some .adt
  | .consAdt _ _ _ _ _ _ _ _ => some .adt
  | .adtStruct _ _ _ _ _ _ _ _ => some .adt
  | _ => none

/-- …at `covariant` only: §68.7's fragment is the *covariant* one. -/
def _root_.BorrowCheck.BC.SubtypeVT.fam? {D : DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx} {p : Variance} {a b : Value} :
    SubtypeVT D Δ Γ p a b → Option Fam
  | .covariant h => h.fam?
  | _ => none

/-- …as a chain element. -/
def _root_.BorrowCheck.BC.Gen.fam? {D : DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx} {p : Variance} {a b : Value} : Gen D Δ Γ p a b → Option Fam
  | .base h => h.fam?
  | _ => none

/-- **A chain all of whose elements are comparisons of the family `F`.** -/
def _root_.BorrowCheck.BC.GenChain.AllFam {D : DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx} {p : Variance} (F : Fam) :
    {a b : Value} → GenChain D Δ Γ p a b → Prop
  | _, _, .single g => g.fam? = some F
  | _, _, .cons g c => g.fam? = some F ∧ GenChain.AllFam F c

/-- **§68.7's all-`C` chain**: every element is *some* structural comparison. -/
def _root_.BorrowCheck.BC.GenChain.AllComparison {D : DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx} {p : Variance} :
    {a b : Value} → GenChain D Δ Γ p a b → Prop
  | _, _, .single g => g.fam?.isSome = true
  | _, _, .cons g c => g.fam?.isSome = true ∧ GenChain.AllComparison c

/-! ## §2 — adjacency: two adjacent comparisons are in the same family

Eight readings of §6's `LeftShape_*` table, one per shape a comparison's right
endpoint can have.  Each is a nineteen-arm `cases`; every arm is `rfl` or
`absurd hl id`, because `LeftShape_s` is `False` on exactly the rules that cannot
stand there and `fam?` is `none` on exactly the non-comparisons. -/

section Adjacency
variable {a b : Value}

theorem fam_of_leftShape_box (h₀ : SubtypeT D Δ Γ a b)
    (hl : SubtypeT.LeftShape_box h₀) :
    h₀.fam? = none ∨ h₀.fam? = some Fam.box := by
  cases h₀ with
  | refl _ => exact Or.inl rfl
  | box _ _ _ => exact Or.inr rfl
  | tuple _ _ _ _ => exact absurd hl id
  | mutLoan _ _ _ _ => exact absurd hl id
  | shrLoan _ _ _ _ => exact absurd hl id
  | mutBorrow _ _ _ _ _ => exact absurd hl id
  | shrBorrow _ _ _ _ => exact absurd hl id
  | bot _ _ _ _ => exact Or.inl rfl
  | mutBorrowDeadRight _ _ _ _ _ => exact Or.inl rfl
  | shrBorrowDeadRight _ _ _ _ => exact Or.inl rfl
  | mutLoanDeadLeft _ _ _ _ => exact absurd hl id
  | shrLoanDeadLeft _ _ _ _ => exact absurd hl id
  | mutLoanRight _ _ _ _ => exact Or.inl rfl
  | mutLoanSame _ _ _ => exact Or.inl rfl
  | shrLoanRight _ _ _ => exact Or.inl rfl
  | adt _ _ _ _ _ _ => exact absurd hl id
  | cons _ _ _ _ _ => exact absurd hl id
  | consAdt _ _ _ _ _ _ _ _ => exact absurd hl id
  | adtStruct _ _ _ _ _ _ _ _ => exact absurd hl id

theorem fam_of_leftShape_tuple (h₀ : SubtypeT D Δ Γ a b)
    (hl : SubtypeT.LeftShape_tuple h₀) :
    h₀.fam? = none ∨ h₀.fam? = some Fam.tuple := by
  cases h₀ with
  | refl _ => exact Or.inl rfl
  | box _ _ _ => exact absurd hl id
  | tuple _ _ _ _ => exact Or.inr rfl
  | mutLoan _ _ _ _ => exact absurd hl id
  | shrLoan _ _ _ _ => exact absurd hl id
  | mutBorrow _ _ _ _ _ => exact absurd hl id
  | shrBorrow _ _ _ _ => exact absurd hl id
  | bot _ _ _ _ => exact Or.inl rfl
  | mutBorrowDeadRight _ _ _ _ _ => exact Or.inl rfl
  | shrBorrowDeadRight _ _ _ _ => exact Or.inl rfl
  | mutLoanDeadLeft _ _ _ _ => exact absurd hl id
  | shrLoanDeadLeft _ _ _ _ => exact absurd hl id
  | mutLoanRight _ _ _ _ => exact Or.inl rfl
  | mutLoanSame _ _ _ => exact Or.inl rfl
  | shrLoanRight _ _ _ => exact Or.inl rfl
  | adt _ _ _ _ _ _ => exact absurd hl id
  | cons _ _ _ _ _ => exact absurd hl id
  | consAdt _ _ _ _ _ _ _ _ => exact absurd hl id
  | adtStruct _ _ _ _ _ _ _ _ => exact absurd hl id

theorem fam_of_leftShape_mutLoan (h₀ : SubtypeT D Δ Γ a b)
    (hl : SubtypeT.LeftShape_mutLoan h₀) :
    h₀.fam? = none ∨ h₀.fam? = some Fam.mutLoan := by
  cases h₀ with
  | refl _ => exact Or.inl rfl
  | box _ _ _ => exact absurd hl id
  | tuple _ _ _ _ => exact absurd hl id
  | mutLoan _ _ _ _ => exact Or.inr rfl
  | shrLoan _ _ _ _ => exact absurd hl id
  | mutBorrow _ _ _ _ _ => exact absurd hl id
  | shrBorrow _ _ _ _ => exact absurd hl id
  | bot _ _ _ _ => exact Or.inl rfl
  | mutBorrowDeadRight _ _ _ _ _ => exact Or.inl rfl
  | shrBorrowDeadRight _ _ _ _ => exact Or.inl rfl
  | mutLoanDeadLeft _ _ _ _ => exact Or.inl rfl
  | shrLoanDeadLeft _ _ _ _ => exact absurd hl id
  | mutLoanRight _ _ _ _ => exact Or.inl rfl
  | mutLoanSame _ _ _ => exact Or.inl rfl
  | shrLoanRight _ _ _ => exact Or.inl rfl
  | adt _ _ _ _ _ _ => exact absurd hl id
  | cons _ _ _ _ _ => exact absurd hl id
  | consAdt _ _ _ _ _ _ _ _ => exact absurd hl id
  | adtStruct _ _ _ _ _ _ _ _ => exact absurd hl id

theorem fam_of_leftShape_shrLoan (h₀ : SubtypeT D Δ Γ a b)
    (hl : SubtypeT.LeftShape_shrLoan h₀) :
    h₀.fam? = none ∨ h₀.fam? = some Fam.shrLoan := by
  cases h₀ with
  | refl _ => exact Or.inl rfl
  | box _ _ _ => exact absurd hl id
  | tuple _ _ _ _ => exact absurd hl id
  | mutLoan _ _ _ _ => exact absurd hl id
  | shrLoan _ _ _ _ => exact Or.inr rfl
  | mutBorrow _ _ _ _ _ => exact absurd hl id
  | shrBorrow _ _ _ _ => exact absurd hl id
  | bot _ _ _ _ => exact Or.inl rfl
  | mutBorrowDeadRight _ _ _ _ _ => exact Or.inl rfl
  | shrBorrowDeadRight _ _ _ _ => exact Or.inl rfl
  | mutLoanDeadLeft _ _ _ _ => exact absurd hl id
  | shrLoanDeadLeft _ _ _ _ => exact Or.inl rfl
  | mutLoanRight _ _ _ _ => exact Or.inl rfl
  | mutLoanSame _ _ _ => exact Or.inl rfl
  | shrLoanRight _ _ _ => exact Or.inl rfl
  | adt _ _ _ _ _ _ => exact absurd hl id
  | cons _ _ _ _ _ => exact absurd hl id
  | consAdt _ _ _ _ _ _ _ _ => exact absurd hl id
  | adtStruct _ _ _ _ _ _ _ _ => exact absurd hl id

theorem fam_of_leftShape_mutBorrow (h₀ : SubtypeT D Δ Γ a b)
    (hl : SubtypeT.LeftShape_mutBorrow h₀) :
    h₀.fam? = none ∨ h₀.fam? = some Fam.mutBorrow := by
  cases h₀ with
  | refl _ => exact Or.inl rfl
  | box _ _ _ => exact absurd hl id
  | tuple _ _ _ _ => exact absurd hl id
  | mutLoan _ _ _ _ => exact absurd hl id
  | shrLoan _ _ _ _ => exact absurd hl id
  | mutBorrow _ _ _ _ _ => exact Or.inr rfl
  | shrBorrow _ _ _ _ => exact absurd hl id
  | bot _ _ _ _ => exact Or.inl rfl
  | mutBorrowDeadRight _ _ _ _ _ => exact Or.inl rfl
  | shrBorrowDeadRight _ _ _ _ => exact Or.inl rfl
  | mutLoanDeadLeft _ _ _ _ => exact absurd hl id
  | shrLoanDeadLeft _ _ _ _ => exact absurd hl id
  | mutLoanRight _ _ _ _ => exact Or.inl rfl
  | mutLoanSame _ _ _ => exact Or.inl rfl
  | shrLoanRight _ _ _ => exact Or.inl rfl
  | adt _ _ _ _ _ _ => exact absurd hl id
  | cons _ _ _ _ _ => exact absurd hl id
  | consAdt _ _ _ _ _ _ _ _ => exact absurd hl id
  | adtStruct _ _ _ _ _ _ _ _ => exact absurd hl id

theorem fam_of_leftShape_shrBorrow (h₀ : SubtypeT D Δ Γ a b)
    (hl : SubtypeT.LeftShape_shrBorrow h₀) :
    h₀.fam? = none ∨ h₀.fam? = some Fam.shrBorrow := by
  cases h₀ with
  | refl _ => exact Or.inl rfl
  | box _ _ _ => exact absurd hl id
  | tuple _ _ _ _ => exact absurd hl id
  | mutLoan _ _ _ _ => exact absurd hl id
  | shrLoan _ _ _ _ => exact absurd hl id
  | mutBorrow _ _ _ _ _ => exact absurd hl id
  | shrBorrow _ _ _ _ => exact Or.inr rfl
  | bot _ _ _ _ => exact Or.inl rfl
  | mutBorrowDeadRight _ _ _ _ _ => exact Or.inl rfl
  | shrBorrowDeadRight _ _ _ _ => exact Or.inl rfl
  | mutLoanDeadLeft _ _ _ _ => exact absurd hl id
  | shrLoanDeadLeft _ _ _ _ => exact absurd hl id
  | mutLoanRight _ _ _ _ => exact Or.inl rfl
  | mutLoanSame _ _ _ => exact Or.inl rfl
  | shrLoanRight _ _ _ => exact Or.inl rfl
  | adt _ _ _ _ _ _ => exact absurd hl id
  | cons _ _ _ _ _ => exact absurd hl id
  | consAdt _ _ _ _ _ _ _ _ => exact absurd hl id
  | adtStruct _ _ _ _ _ _ _ _ => exact absurd hl id

/-- ⚠ The ADT shape is the one where the family is **not** a singleton rule:
    `adt` and `adtStruct` both stand at a left endpoint of shape `adt`.  They are
    the *same* `Fam`, which is exactly why the four ADT rules had to be merged. -/
theorem fam_of_leftShape_adt (h₀ : SubtypeT D Δ Γ a b)
    (hl : SubtypeT.LeftShape_adt h₀) :
    h₀.fam? = none ∨ h₀.fam? = some Fam.adt := by
  cases h₀ with
  | refl _ => exact Or.inl rfl
  | box _ _ _ => exact absurd hl id
  | tuple _ _ _ _ => exact absurd hl id
  | mutLoan _ _ _ _ => exact absurd hl id
  | shrLoan _ _ _ _ => exact absurd hl id
  | mutBorrow _ _ _ _ _ => exact absurd hl id
  | shrBorrow _ _ _ _ => exact absurd hl id
  | bot _ _ _ _ => exact Or.inl rfl
  | mutBorrowDeadRight _ _ _ _ _ => exact Or.inl rfl
  | shrBorrowDeadRight _ _ _ _ => exact Or.inl rfl
  | mutLoanDeadLeft _ _ _ _ => exact absurd hl id
  | shrLoanDeadLeft _ _ _ _ => exact absurd hl id
  | mutLoanRight _ _ _ _ => exact Or.inl rfl
  | mutLoanSame _ _ _ => exact Or.inl rfl
  | shrLoanRight _ _ _ => exact Or.inl rfl
  | adt _ _ _ _ _ _ => exact Or.inr rfl
  | cons _ _ _ _ _ => exact absurd hl id
  | consAdt _ _ _ _ _ _ _ _ => exact absurd hl id
  | adtStruct _ _ _ _ _ _ _ _ => exact Or.inr rfl

/-- …and the `cons` shape, the other half of the ADT family. -/
theorem fam_of_leftShape_cons (h₀ : SubtypeT D Δ Γ a b)
    (hl : SubtypeT.LeftShape_cons h₀) :
    h₀.fam? = none ∨ h₀.fam? = some Fam.adt := by
  cases h₀ with
  | refl _ => exact Or.inl rfl
  | box _ _ _ => exact absurd hl id
  | tuple _ _ _ _ => exact absurd hl id
  | mutLoan _ _ _ _ => exact absurd hl id
  | shrLoan _ _ _ _ => exact absurd hl id
  | mutBorrow _ _ _ _ _ => exact absurd hl id
  | shrBorrow _ _ _ _ => exact absurd hl id
  | bot _ _ _ _ => exact Or.inl rfl
  | mutBorrowDeadRight _ _ _ _ _ => exact Or.inl rfl
  | shrBorrowDeadRight _ _ _ _ => exact Or.inl rfl
  | mutLoanDeadLeft _ _ _ _ => exact absurd hl id
  | shrLoanDeadLeft _ _ _ _ => exact absurd hl id
  | mutLoanRight _ _ _ _ => exact Or.inl rfl
  | mutLoanSame _ _ _ => exact Or.inl rfl
  | shrLoanRight _ _ _ => exact Or.inl rfl
  | adt _ _ _ _ _ _ => exact absurd hl id
  | cons _ _ _ _ _ => exact Or.inr rfl
  | consAdt _ _ _ _ _ _ _ _ => exact Or.inr rfl
  | adtStruct _ _ _ _ _ _ _ _ => exact absurd hl id

end Adjacency

/-! ### The adjacency theorem itself -/

/-- ✅ **§68.7's uniformity step, machine-checked.**  Two *adjacent* structural
    comparisons — `g₀ : a → m` and `h₀ : m → b` — are in the **same family**.

    This is the endpoint inversion table read at the value between them: `g₀`'s
    rule fixes the shape of `m`, `SubtypeT.LeftShape_<shape>_of` restricts `h₀`'s
    rule to the nine that may stand there, and of those exactly one family is a
    comparison. -/
theorem fam_agree {a m b : Value} (g₀ : SubtypeT D Δ Γ a m)
    (h₀ : SubtypeT D Δ Γ m b) {F F' : Fam} (hg : g₀.fam? = some F)
    (hh : h₀.fam? = some F') : F = F' := by
  have step : ∀ (Fx : Fam), (some Fx : Option Fam) = some F →
      (h₀.fam? = none ∨ h₀.fam? = some Fx) → F = F' := by
    intro Fx he hd
    injection he with he'
    rcases hd with hn | hs
    · rw [hn] at hh; exact absurd hh (by simp)
    · rw [hs] at hh
      injection hh with hh'
      exact he'.symm.trans hh'
  cases g₀ with
  | refl _ => exact absurd hg (by simp [SubtypeT.fam?])
  | box _ hv' _ =>
      exact step Fam.box hg (fam_of_leftShape_box h₀
        (SubtypeT.LeftShape_box_of _ h₀ hv'))
  | tuple _ hv' _ _ =>
      exact step Fam.tuple hg (fam_of_leftShape_tuple h₀
        (SubtypeT.LeftShape_tuple_of _ h₀ hv'))
  | mutLoan _ hv' _ _ =>
      exact step Fam.mutLoan hg (fam_of_leftShape_mutLoan h₀
        (SubtypeT.LeftShape_mutLoan_of _ _ h₀ hv'))
  | shrLoan _ hv' _ _ =>
      exact step Fam.shrLoan hg (fam_of_leftShape_shrLoan h₀
        (SubtypeT.LeftShape_shrLoan_of _ _ h₀ hv'))
  | mutBorrow _ hv' _ _ _ =>
      exact step Fam.mutBorrow hg (fam_of_leftShape_mutBorrow h₀
        (SubtypeT.LeftShape_mutBorrow_of _ _ _ h₀ hv'))
  | shrBorrow _ hv' _ _ =>
      exact step Fam.shrBorrow hg (fam_of_leftShape_shrBorrow h₀
        (SubtypeT.LeftShape_shrBorrow_of _ _ h₀ hv'))
  | bot _ _ _ _ => exact absurd hg (by simp [SubtypeT.fam?])
  | mutBorrowDeadRight _ _ _ _ _ => exact absurd hg (by simp [SubtypeT.fam?])
  | shrBorrowDeadRight _ _ _ _ => exact absurd hg (by simp [SubtypeT.fam?])
  | mutLoanDeadLeft _ _ _ _ => exact absurd hg (by simp [SubtypeT.fam?])
  | shrLoanDeadLeft _ _ _ _ => exact absurd hg (by simp [SubtypeT.fam?])
  | mutLoanRight _ _ _ _ => exact absurd hg (by simp [SubtypeT.fam?])
  | mutLoanSame _ _ _ => exact absurd hg (by simp [SubtypeT.fam?])
  | shrLoanRight _ _ _ => exact absurd hg (by simp [SubtypeT.fam?])
  | adt _ hv' _ _ _ _ =>
      exact step Fam.adt hg (fam_of_leftShape_adt h₀
        (SubtypeT.LeftShape_adt_of _ _ _ h₀ hv'))
  | cons _ hv' _ _ _ =>
      exact step Fam.adt hg (fam_of_leftShape_cons h₀
        (SubtypeT.LeftShape_cons_of _ _ _ _ _ h₀ hv'))
  | consAdt _ _ hv' _ _ _ _ _ =>
      exact step Fam.adt hg (fam_of_leftShape_adt h₀
        (SubtypeT.LeftShape_adt_of _ _ _ h₀ hv'))
  | adtStruct _ _ hv' _ _ _ _ _ =>
      exact step Fam.adt hg (fam_of_leftShape_cons h₀
        (SubtypeT.LeftShape_cons_of _ _ _ _ _ h₀ hv'))

/-! ## §3 — uniformity, and the family view

§68.7's last bullet, in three steps: the element view of a comparison fires
(`elem_famView`), a uniform chain's view fires (`chain_famView`), and an
all-comparison chain **is** uniform (`allComparison_uniform`). -/

/-- The element-level view that claims family `F`. -/
def Gen.FamView {p : Variance} {a b : Value} (g : Gen D Δ Γ p a b)
    (hnr : g.isRefl? = none) : Fam → Prop
  | .box => (g.asBox? hnr).isSome = true
  | .tuple => (g.asTuple? hnr).isSome = true
  | .mutLoan => g.asMutLoan?.isSome = true
  | .shrLoan => g.asShrLoan?.isSome = true
  | .mutBorrow => g.asMutBorrow?.isSome = true
  | .shrBorrow => g.asShrBorrow?.isSome = true
  | .adt => g.asAdtHeader?.isSome = true

/-- The *blocked* element view — what the chain views are actually built from. -/
def Gen.FamViewB {p : Variance} {a b : Value} (g : Gen D Δ Γ p a b)
    (hnr : g.isRefl? = none) : Fam → Prop
  | .box => (g.asBoxB? hnr).isSome = true
  | .tuple => (g.asTupleB? hnr).isSome = true
  | .mutLoan => g.asMutLoanB?.isSome = true
  | .shrLoan => g.asShrLoanB?.isSome = true
  | .mutBorrow => g.asMutBorrowB?.isSome = true
  | .shrBorrow => g.asShrBorrowB?.isSome = true
  | .adt => g.asAdtHeader?.isSome = true

/-- The chain-level view that claims family `F` — the `composeFuel` guard. -/
def GenChain.FamViewC {p : Variance} {a b : Value} (c : GenChain D Δ Γ p a b)
    (hnr : c.NoRefl) : Fam → Prop
  | .box => (c.asBox? hnr).isSome = true
  | .tuple => (c.asTuple? hnr).isSome = true
  | .mutLoan => c.asMutLoan?.isSome = true
  | .shrLoan => c.asShrLoan?.isSome = true
  | .mutBorrow => c.asMutBorrow?.isSome = true
  | .shrBorrow => c.asShrBorrow?.isSome = true
  | .adt => c.asAdtHeader?.isSome = true

/-- ✅ **A comparison element is read by its family's view.**  Nineteen arms;
    the nine non-comparisons are killed by `fam?` being `none`, and the ten
    comparisons are each a single `rfl` — which is §68.2's table, restated so
    that the family is an *output* rather than a disjunct. -/
theorem elem_famView {p : Variance} {a b : Value} (g : Gen D Δ Γ p a b)
    (hnr : g.isRefl? = none) {F : Fam} (hf : g.fam? = some F) :
    Gen.FamView g hnr F := by
  cases g with
  | subst _ _ _ _ _ _ _ _ _ _ _ _ _ => exact absurd hf (by simp [Gen.fam?])
  | declSub _ _ _ _ _ _ _ _ _ _ _ _ _ => exact absurd hf (by simp [Gen.fam?])
  | flip _ => exact absurd hf (by simp [Gen.fam?])
  | both _ _ => exact absurd hf (by simp [Gen.fam?])
  | base h =>
      cases h with
      | contravariant _ =>
          exact absurd hf (by simp [Gen.fam?, SubtypeVT.fam?])
      | invariant _ _ =>
          exact absurd hf (by simp [Gen.fam?, SubtypeVT.fam?])
      | covariant h0 =>
          cases h0 with
          | refl _ =>
              exact absurd hf (by simp [Gen.fam?, SubtypeVT.fam?, SubtypeT.fam?])
          | box _ _ _ => injection hf with e; subst e; exact rfl
          | tuple _ _ _ _ => injection hf with e; subst e; exact rfl
          | mutLoan _ _ _ _ => injection hf with e; subst e; exact rfl
          | shrLoan _ _ _ _ => injection hf with e; subst e; exact rfl
          | mutBorrow _ _ _ _ _ => injection hf with e; subst e; exact rfl
          | shrBorrow _ _ _ _ => injection hf with e; subst e; exact rfl
          | adt _ _ _ _ _ _ => injection hf with e; subst e; exact rfl
          | cons _ _ _ _ _ => injection hf with e; subst e; exact rfl
          | consAdt _ _ _ _ _ _ _ _ => injection hf with e; subst e; exact rfl
          | adtStruct _ _ _ _ _ _ _ _ => injection hf with e; subst e; exact rfl
          | mutLoanSame _ _ _ =>
              exact absurd hf (by simp [Gen.fam?, SubtypeVT.fam?, SubtypeT.fam?])
          | shrLoanRight _ _ _ =>
              exact absurd hf (by simp [Gen.fam?, SubtypeVT.fam?, SubtypeT.fam?])
          | mutLoanDeadLeft _ _ _ _ =>
              exact absurd hf (by simp [Gen.fam?, SubtypeVT.fam?, SubtypeT.fam?])
          | shrLoanDeadLeft _ _ _ _ =>
              exact absurd hf (by simp [Gen.fam?, SubtypeVT.fam?, SubtypeT.fam?])
          | mutLoanRight _ _ _ _ =>
              exact absurd hf (by simp [Gen.fam?, SubtypeVT.fam?, SubtypeT.fam?])
          | bot _ _ _ _ =>
              exact absurd hf (by simp [Gen.fam?, SubtypeVT.fam?, SubtypeT.fam?])
          | mutBorrowDeadRight _ _ _ _ _ =>
              exact absurd hf (by simp [Gen.fam?, SubtypeVT.fam?, SubtypeT.fam?])
          | shrBorrowDeadRight _ _ _ _ =>
              exact absurd hf (by simp [Gen.fam?, SubtypeVT.fam?, SubtypeT.fam?])

/-- Every family view factors through its blocked form (§70's `Blk`/`F`/`B`
    tower).  Seven one-liners. -/
theorem elem_famViewB {p : Variance} {a b : Value} (g : Gen D Δ Γ p a b)
    (hnr : g.isRefl? = none) (F : Fam) (h : Gen.FamView g hnr F) :
    Gen.FamViewB g hnr F := by
  cases F with
  | box =>
      have h' : (g.asBox? hnr).isSome = true := h
      show (g.asBoxB? hnr).isSome = true
      exact Gen.asBoxB?_isSome_of_asBoxF? g hnr
        (Gen.asBoxF?_isSome_of_asBox? g hnr h')
  | tuple =>
      have h' : (g.asTuple? hnr).isSome = true := h
      show (g.asTupleB? hnr).isSome = true
      exact Gen.asTupleB?_isSome_of_asTupleF? g hnr
        (Gen.asTupleF?_isSome_of_asTuple? g hnr h')
  | mutLoan =>
      have h' : g.asMutLoan?.isSome = true := h
      show g.asMutLoanB?.isSome = true
      exact Gen.asMutLoanB?_isSome_of_F g (Gen.asMutLoanF?_isSome_of_blk g
        (Gen.asMutLoanBlk?_isSome_of_asMutLoan? g h'))
  | shrLoan =>
      have h' : g.asShrLoan?.isSome = true := h
      show g.asShrLoanB?.isSome = true
      exact Gen.asShrLoanB?_isSome_of_F g (Gen.asShrLoanF?_isSome_of_blk g
        (Gen.asShrLoanBlk?_isSome_of_asShrLoan? g h'))
  | mutBorrow =>
      have h' : g.asMutBorrow?.isSome = true := h
      show g.asMutBorrowB?.isSome = true
      exact Gen.asMutBorrowB?_isSome_of_asMutBorrow? g h'
  | shrBorrow =>
      have h' : g.asShrBorrow?.isSome = true := h
      show g.asShrBorrowB?.isSome = true
      exact Gen.asShrBorrowB?_isSome_of_F g (Gen.asShrBorrowF?_isSome_of_blk g
        (Gen.asShrBorrowBlk?_isSome_of_asShrBorrow? g h'))
  | adt => exact h

/-! ### The fourteen `single` / `cons` lifts

Every chain view has the same body: `match <element view> , <tail view> with |
some, some => … | _, _ => none`.  So each lift is three lines.  ⚠ **They are
`rfl` only because the bodies project rather than destructure** — §73 had to
repair `GenChain.asMutBorrow?` and `GenChain.asShrBorrow?` first (§68.5's
un-swept remainder, found again). -/

theorem cbox_single {p : Variance} {a b : Value} (g : Gen D Δ Γ p a b)
    (hnr : (GenChain.single g).NoRefl) (hg : (g.asBoxB? hnr).isSome = true) :
    ((GenChain.single g).asBox? hnr).isSome = true := by
  simp only [GenChain.asBox?]
  cases hc : g.asBoxB? hnr with
  | none => rw [hc] at hg; exact absurd hg (by simp)
  | some w => rfl

theorem cbox_cons {p : Variance} {a m b : Value} (g : Gen D Δ Γ p a m)
    (t : GenChain D Δ Γ p m b) (hnr : (GenChain.cons g t).NoRefl)
    (hg : (g.asBoxB? hnr.1).isSome = true)
    (ht : (t.asBox? hnr.2).isSome = true) :
    ((GenChain.cons g t).asBox? hnr).isSome = true := by
  simp only [GenChain.asBox?]
  cases hc : g.asBoxB? hnr.1 with
  | none => rw [hc] at hg; exact absurd hg (by simp)
  | some w =>
      cases hv : t.asBox? hnr.2 with
      | none => rw [hv] at ht; exact absurd ht (by simp)
      | some v => rfl

theorem ctuple_single {p : Variance} {a b : Value} (g : Gen D Δ Γ p a b)
    (hnr : (GenChain.single g).NoRefl) (hg : (g.asTupleB? hnr).isSome = true) :
    ((GenChain.single g).asTuple? hnr).isSome = true := by
  simp only [GenChain.asTuple?]
  cases hc : g.asTupleB? hnr with
  | none => rw [hc] at hg; exact absurd hg (by simp)
  | some w => rfl

theorem ctuple_cons {p : Variance} {a m b : Value} (g : Gen D Δ Γ p a m)
    (t : GenChain D Δ Γ p m b) (hnr : (GenChain.cons g t).NoRefl)
    (hg : (g.asTupleB? hnr.1).isSome = true)
    (ht : (t.asTuple? hnr.2).isSome = true) :
    ((GenChain.cons g t).asTuple? hnr).isSome = true := by
  simp only [GenChain.asTuple?]
  cases hc : g.asTupleB? hnr.1 with
  | none => rw [hc] at hg; exact absurd hg (by simp)
  | some w =>
      cases hv : t.asTuple? hnr.2 with
      | none => rw [hv] at ht; exact absurd ht (by simp)
      | some v => rfl

theorem cmutLoan_single {p : Variance} {a b : Value} (g : Gen D Δ Γ p a b)
    (hg : g.asMutLoanB?.isSome = true) :
    (GenChain.asMutLoan? (GenChain.single g)).isSome = true := by
  simp only [GenChain.asMutLoan?]
  cases hc : g.asMutLoanB? with
  | none => rw [hc] at hg; exact absurd hg (by simp)
  | some w => rfl

theorem cmutLoan_cons {p : Variance} {a m b : Value} (g : Gen D Δ Γ p a m)
    (t : GenChain D Δ Γ p m b) (hg : g.asMutLoanB?.isSome = true)
    (ht : t.asMutLoan?.isSome = true) :
    (GenChain.asMutLoan? (GenChain.cons g t)).isSome = true := by
  simp only [GenChain.asMutLoan?]
  cases hc : g.asMutLoanB? with
  | none => rw [hc] at hg; exact absurd hg (by simp)
  | some w =>
      cases hv : t.asMutLoan? with
      | none => rw [hv] at ht; exact absurd ht (by simp)
      | some v => rfl

theorem cshrLoan_single {p : Variance} {a b : Value} (g : Gen D Δ Γ p a b)
    (hg : g.asShrLoanB?.isSome = true) :
    (GenChain.asShrLoan? (GenChain.single g)).isSome = true := by
  simp only [GenChain.asShrLoan?]
  cases hc : g.asShrLoanB? with
  | none => rw [hc] at hg; exact absurd hg (by simp)
  | some w => rfl

theorem cshrLoan_cons {p : Variance} {a m b : Value} (g : Gen D Δ Γ p a m)
    (t : GenChain D Δ Γ p m b) (hg : g.asShrLoanB?.isSome = true)
    (ht : t.asShrLoan?.isSome = true) :
    (GenChain.asShrLoan? (GenChain.cons g t)).isSome = true := by
  simp only [GenChain.asShrLoan?]
  cases hc : g.asShrLoanB? with
  | none => rw [hc] at hg; exact absurd hg (by simp)
  | some w =>
      cases hv : t.asShrLoan? with
      | none => rw [hv] at ht; exact absurd ht (by simp)
      | some v => rfl

set_option maxHeartbeats 1000000 in
theorem cmutBorrow_single {p : Variance} {a b : Value} (g : Gen D Δ Γ p a b)
    (hg : g.asMutBorrowB?.isSome = true) :
    (GenChain.asMutBorrow? (GenChain.single g)).isSome = true := by
  simp only [GenChain.asMutBorrow?]
  cases hc : g.asMutBorrowB? with
  | none => rw [hc] at hg; exact absurd hg (by simp)
  | some w => rfl

set_option maxHeartbeats 8000000 in
theorem cmutBorrow_cons {p : Variance} {a m b : Value} (g : Gen D Δ Γ p a m)
    (t : GenChain D Δ Γ p m b) (hg : g.asMutBorrowB?.isSome = true)
    (ht : t.asMutBorrow?.isSome = true) :
    (GenChain.asMutBorrow? (GenChain.cons g t)).isSome = true := by
  simp only [GenChain.asMutBorrow?]
  cases hc : g.asMutBorrowB? with
  | none => rw [hc] at hg; exact absurd hg (by simp)
  | some w =>
      cases hv : t.asMutBorrow? with
      | none => rw [hv] at ht; exact absurd ht (by simp)
      | some v => rfl

theorem cshrBorrow_single {p : Variance} {a b : Value} (g : Gen D Δ Γ p a b)
    (hg : g.asShrBorrowB?.isSome = true) :
    (GenChain.asShrBorrow? (GenChain.single g)).isSome = true := by
  simp only [GenChain.asShrBorrow?]
  cases hc : g.asShrBorrowB? with
  | none => rw [hc] at hg; exact absurd hg (by simp)
  | some w => rfl

theorem cshrBorrow_cons {p : Variance} {a m b : Value} (g : Gen D Δ Γ p a m)
    (t : GenChain D Δ Γ p m b) (hg : g.asShrBorrowB?.isSome = true)
    (ht : t.asShrBorrow?.isSome = true) :
    (GenChain.asShrBorrow? (GenChain.cons g t)).isSome = true := by
  simp only [GenChain.asShrBorrow?]
  cases hc : g.asShrBorrowB? with
  | none => rw [hc] at hg; exact absurd hg (by simp)
  | some w =>
      cases hv : t.asShrBorrow? with
      | none => rw [hv] at ht; exact absurd ht (by simp)
      | some v => rfl

theorem cadt_single {p : Variance} {a b : Value} (g : Gen D Δ Γ p a b)
    (hg : g.asAdtHeader?.isSome = true) :
    (GenChain.asAdtHeader? (GenChain.single g)).isSome = true := by
  simp only [GenChain.asAdtHeader?]
  cases hc : g.asAdtHeader? with
  | none => rw [hc] at hg; exact absurd hg (by simp)
  | some w => rfl

theorem cadt_cons {p : Variance} {a m b : Value} (g : Gen D Δ Γ p a m)
    (t : GenChain D Δ Γ p m b) (hg : g.asAdtHeader?.isSome = true)
    (ht : (GenChain.asAdtHeader? t).isSome = true) :
    (GenChain.asAdtHeader? (GenChain.cons g t)).isSome = true := by
  simp only [GenChain.asAdtHeader?]
  cases hc : g.asAdtHeader? with
  | none => rw [hc] at hg; exact absurd hg (by simp)
  | some w =>
      cases hv : GenChain.asAdtHeader? t with
      | none => rw [hv] at ht; exact absurd ht (by simp)
      | some v => rfl

theorem chain_famView_single {p : Variance} {a b : Value} (g : Gen D Δ Γ p a b)
    (hnr : (GenChain.single g).NoRefl) (F : Fam)
    (h : Gen.FamViewB g hnr F) :
    GenChain.FamViewC (GenChain.single g) hnr F := by
  cases F with
  | box =>
      have h' : (g.asBoxB? hnr).isSome = true := h
      show ((GenChain.single g).asBox? hnr).isSome = true
      exact cbox_single g hnr h'
  | tuple =>
      have h' : (g.asTupleB? hnr).isSome = true := h
      show ((GenChain.single g).asTuple? hnr).isSome = true
      exact ctuple_single g hnr h'
  | mutLoan =>
      have h' : g.asMutLoanB?.isSome = true := h
      show (GenChain.asMutLoan? (GenChain.single g)).isSome = true
      exact cmutLoan_single g h'
  | shrLoan =>
      have h' : g.asShrLoanB?.isSome = true := h
      show (GenChain.asShrLoan? (GenChain.single g)).isSome = true
      exact cshrLoan_single g h'
  | mutBorrow =>
      have h' : g.asMutBorrowB?.isSome = true := h
      show (GenChain.asMutBorrow? (GenChain.single g)).isSome = true
      exact cmutBorrow_single g h'
  | shrBorrow =>
      have h' : g.asShrBorrowB?.isSome = true := h
      show (GenChain.asShrBorrow? (GenChain.single g)).isSome = true
      exact cshrBorrow_single g h'
  | adt =>
      have h' : g.asAdtHeader?.isSome = true := h
      show (GenChain.asAdtHeader? (GenChain.single g)).isSome = true
      exact cadt_single g h'

theorem chain_famView_cons {p : Variance} {a m b : Value} (g : Gen D Δ Γ p a m)
    (t : GenChain D Δ Γ p m b) (hnr : (GenChain.cons g t).NoRefl) (F : Fam)
    (h : Gen.FamViewB g hnr.1 F) (ht : GenChain.FamViewC t hnr.2 F) :
    GenChain.FamViewC (GenChain.cons g t) hnr F := by
  cases F with
  | box =>
      have h' : (g.asBoxB? hnr.1).isSome = true := h
      have ht' : (t.asBox? hnr.2).isSome = true := ht
      show ((GenChain.cons g t).asBox? hnr).isSome = true
      exact cbox_cons g t hnr h' ht'
  | tuple =>
      have h' : (g.asTupleB? hnr.1).isSome = true := h
      have ht' : (t.asTuple? hnr.2).isSome = true := ht
      show ((GenChain.cons g t).asTuple? hnr).isSome = true
      exact ctuple_cons g t hnr h' ht'
  | mutLoan =>
      have h' : g.asMutLoanB?.isSome = true := h
      have ht' : t.asMutLoan?.isSome = true := ht
      show (GenChain.asMutLoan? (GenChain.cons g t)).isSome = true
      exact cmutLoan_cons g t h' ht'
  | shrLoan =>
      have h' : g.asShrLoanB?.isSome = true := h
      have ht' : t.asShrLoan?.isSome = true := ht
      show (GenChain.asShrLoan? (GenChain.cons g t)).isSome = true
      exact cshrLoan_cons g t h' ht'
  | mutBorrow =>
      have h' : g.asMutBorrowB?.isSome = true := h
      have ht' : t.asMutBorrow?.isSome = true := ht
      show (GenChain.asMutBorrow? (GenChain.cons g t)).isSome = true
      exact cmutBorrow_cons g t h' ht'
  | shrBorrow =>
      have h' : g.asShrBorrowB?.isSome = true := h
      have ht' : t.asShrBorrow?.isSome = true := ht
      show (GenChain.asShrBorrow? (GenChain.cons g t)).isSome = true
      exact cshrBorrow_cons g t h' ht'
  | adt =>
      have h' : g.asAdtHeader?.isSome = true := h
      have ht' : (GenChain.asAdtHeader? t).isSome = true := ht
      show (GenChain.asAdtHeader? (GenChain.cons g t)).isSome = true
      exact cadt_cons g t h' ht'

/-- ✅ **A chain uniformly of family `F` is claimed by `F`'s chain view.** -/
theorem chain_famView {p : Variance} : {a b : Value} →
    (c : GenChain D Δ Γ p a b) → (hnr : c.NoRefl) → (F : Fam) →
    GenChain.AllFam F c → GenChain.FamViewC c hnr F
  | _, _, .single g, hnr, F, hall =>
      chain_famView_single g hnr F
        (elem_famViewB g hnr F (elem_famView g hnr hall))
  | _, _, .cons g t, hnr, F, hall =>
      chain_famView_cons g t hnr F
        (elem_famViewB g hnr.1 F (elem_famView g hnr.1 hall.1))
        (chain_famView t hnr.2 F hall.2)

/-! ### Uniformity -/

/-- The `Gen`-level reading of `fam_agree`. -/
theorem gen_fam_agree {p : Variance} {a m b : Value} (g : Gen D Δ Γ p a m)
    (h : Gen D Δ Γ p m b) {F F' : Fam} (hg : g.fam? = some F)
    (hh : h.fam? = some F') : F = F' := by
  cases h with
  | subst _ _ _ _ _ _ _ _ _ _ _ _ _ => exact absurd hh (by simp [Gen.fam?])
  | declSub _ _ _ _ _ _ _ _ _ _ _ _ _ => exact absurd hh (by simp [Gen.fam?])
  | flip _ => exact absurd hh (by simp [Gen.fam?])
  | both _ _ => exact absurd hh (by simp [Gen.fam?])
  | base hh0 =>
      cases g with
      | subst _ _ _ _ _ _ _ _ _ _ _ _ _ => exact absurd hg (by simp [Gen.fam?])
      | declSub _ _ _ _ _ _ _ _ _ _ _ _ _ =>
          exact absurd hg (by simp [Gen.fam?])
      | flip _ => exact absurd hg (by simp [Gen.fam?])
      | both _ _ => exact absurd hg (by simp [Gen.fam?])
      | base hg0 =>
          cases hg0 with
          | contravariant _ =>
              exact absurd hg (by simp [Gen.fam?, SubtypeVT.fam?])
          | invariant _ _ =>
              exact absurd hg (by simp [Gen.fam?, SubtypeVT.fam?])
          | covariant g0 =>
              cases hh0 with
              | covariant h0 => exact fam_agree g0 h0 hg hh

/-- …and against a whole chain: the head of a uniform chain agrees with the
    element in front of it. -/
theorem gen_chain_fam_agree {p : Variance} {a m : Value} (g : Gen D Δ Γ p a m) :
    {b : Value} → (c : GenChain D Δ Γ p m b) → {F F' : Fam} →
    g.fam? = some F → GenChain.AllFam F' c → F = F'
  | _, .single h, _, _, hg, hc => gen_fam_agree g h hg hc
  | _, .cons h _, _, _, hg, hc => gen_fam_agree g h hg hc.1

/-- ✅ **§68.7's uniformity claim: an all-comparison chain is uniform in
    family.**  This is the statement §68.7 derived by hand from the table and
    §68.10 explicitly did not claim as formalised. -/
theorem allComparison_uniform {p : Variance} : {a b : Value} →
    (c : GenChain D Δ Γ p a b) → GenChain.AllComparison c →
    ∃ F : Fam, GenChain.AllFam F c
  | _, _, .single g, hall => by
      cases hf : g.fam? with
      | none =>
          have h1 : g.fam?.isSome = true := hall
          rw [hf] at h1; exact absurd h1 (by simp)
      | some F => exact ⟨F, hf⟩
  | _, _, .cons g t, hall => by
      obtain ⟨F', ht⟩ := allComparison_uniform t hall.2
      cases hf : g.fam? with
      | none =>
          have h1 : g.fam?.isSome = true := hall.1
          rw [hf] at h1; exact absurd h1 (by simp)
      | some F =>
          have he : F = F' := gen_chain_fam_agree g t hf ht
          subst he
          exact ⟨F, hf, ht⟩

/-- ✅ **§68.7's last bullet, machine-checked.**

    On a `NoRefl` chain every element of which is a **covariant `base` at one of
    the ten structural comparison rules**, one of the seven all-element chain
    views fires — so `composeFuel`'s fallback is unreachable on the all-`C`
    fragment.

    ⚠ What this does *not* say: whether the guard those views feed
    (`composeBox`, `composeTuple`, `composeAdt`, …) then returns `some`.  For
    six of the seven it does; `composeAdt`'s folded-endpoint `dite` and
    `composeField`'s `hsp` are §68.7's residue (ii) and are untouched here. -/
theorem allComparison_covered {p : Variance} {a b : Value}
    (c : GenChain D Δ Γ p a b) (hnr : c.NoRefl)
    (hall : GenChain.AllComparison c) :
    (c.asBox? hnr).isSome = true ∨ (c.asTuple? hnr).isSome = true ∨
      c.asMutLoan?.isSome = true ∨ c.asShrLoan?.isSome = true ∨
      c.asMutBorrow?.isSome = true ∨ c.asShrBorrow?.isSome = true ∨
      c.asAdtHeader?.isSome = true := by
  obtain ⟨F, hF⟩ := allComparison_uniform c hall
  have h := chain_famView c hnr F hF
  cases F with
  | box => exact Or.inl h
  | tuple => exact Or.inr (Or.inl h)
  | mutLoan => exact Or.inr (Or.inr (Or.inl h))
  | shrLoan => exact Or.inr (Or.inr (Or.inr (Or.inl h)))
  | mutBorrow => exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h))))
  | shrBorrow => exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h)))))
  | adt => exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr h)))))

/-! ## §4 — §68.6's **two load-bearing facts**, machine-checked

§68.6 ends:

> Two facts fall straight out of the table and are the load-bearing ones:
> 1. An `E` element's left endpoint is always a loan, so at any position but the
>    first it is preceded by a member of `{C-loan} ∪ I ∪ G′ ∪ E` and *nothing
>    else*.
> 2. An `I` element's right endpoint is always a loan, so at any position but
>    the last it is followed by a member of `{C-loan} ∪ E ∪ I ∪ G ∪ G′` and
>    nothing else.

Both were derived by hand.  They are the engine of §68.7's two *walks*, so they
are proved here.  They need the five-class refinement of `Fam`. -/

/-- **The five classes of §68.6's table.**  `cmp` is `C` (with its family),
    `intro` is `I` = {`mutLoanSame`, `shrLoanRight`}, `elim` is `E` =
    {`mutLoanDeadLeft`, `shrLoanDeadLeft`}, `gate` is `G` = {`bot`,
    `mutBorrowDeadRight`, `shrBorrowDeadRight`} and `gateR` is `G′` =
    {`mutLoanRight`}. -/
inductive Cls : Type
  | cmp (F : Fam) | intro | elim | gate | gateR
  deriving DecidableEq, Repr

/-- **The class of a rule.**  Total on the nineteen except `Subtype-Refl`, which
    every `NoRefl` chain excludes. -/
def _root_.BorrowCheck.BC.SubtypeT.cls? {D : DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx}
    {a b : Value} : SubtypeT D Δ Γ a b → Option Cls
  | .box _ _ _ => some (.cmp .box)
  | .tuple _ _ _ _ => some (.cmp .tuple)
  | .mutLoan _ _ _ _ => some (.cmp .mutLoan)
  | .shrLoan _ _ _ _ => some (.cmp .shrLoan)
  | .mutBorrow _ _ _ _ _ => some (.cmp .mutBorrow)
  | .shrBorrow _ _ _ _ => some (.cmp .shrBorrow)
  | .adt _ _ _ _ _ _ => some (.cmp .adt)
  | .cons _ _ _ _ _ => some (.cmp .adt)
  | .consAdt _ _ _ _ _ _ _ _ => some (.cmp .adt)
  | .adtStruct _ _ _ _ _ _ _ _ => some (.cmp .adt)
  | .mutLoanSame _ _ _ => some .intro
  | .shrLoanRight _ _ _ => some .intro
  | .mutLoanDeadLeft _ _ _ _ => some .elim
  | .shrLoanDeadLeft _ _ _ _ => some .elim
  | .bot _ _ _ _ => some .gate
  | .mutBorrowDeadRight _ _ _ _ _ => some .gate
  | .shrBorrowDeadRight _ _ _ _ => some .gate
  | .mutLoanRight _ _ _ _ => some .gateR
  | .refl _ => none

/-- …at `covariant`. -/
def _root_.BorrowCheck.BC.SubtypeVT.cls? {D : DeclCtx} {Δ : TyVarCtx}
    {Γ : LftCtx} {p : Variance} {a b : Value} :
    SubtypeVT D Δ Γ p a b → Option Cls
  | .covariant h => h.cls?
  | _ => none

/-- …as a chain element. -/
def _root_.BorrowCheck.BC.Gen.cls? {D : DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx}
    {p : Variance} {a b : Value} : Gen D Δ Γ p a b → Option Cls
  | .base h => h.cls?
  | _ => none

/-- A `Gen` that is a `base` at `covariant` — §68.7's fragment. -/
def _root_.BorrowCheck.BC.SubtypeVT.IsCov {D : DeclCtx} {Δ : TyVarCtx}
    {Γ : LftCtx} {p : Variance} {a b : Value} :
    SubtypeVT D Δ Γ p a b → Prop
  | .covariant _ => True
  | _ => False

/-- …as a chain element. -/
def _root_.BorrowCheck.BC.Gen.IsCovBase {D : DeclCtx} {Δ : TyVarCtx}
    {Γ : LftCtx} {p : Variance} {a b : Value} : Gen D Δ Γ p a b → Prop
  | .base h => h.IsCov
  | _ => False

/-- ✅ **The element classification is exhaustive.**  Every covariant `base`
    element of a `NoRefl` chain has a class — the `ViewFires15` statement of §7,
    in the form the adjacency argument needs.  Nineteen arms; the only one that
    is not `rfl` is `refl`, killed by `hnr`. -/
theorem elem_cls?_isSome {p : Variance} {a b : Value} (g : Gen D Δ Γ p a b)
    (hnr : g.isRefl? = none) (hcb : g.IsCovBase) : g.cls?.isSome = true := by
  cases g with
  | subst _ _ _ _ _ _ _ _ _ _ _ _ _ => exact absurd hcb id
  | declSub _ _ _ _ _ _ _ _ _ _ _ _ _ => exact absurd hcb id
  | flip _ => exact absurd hcb id
  | both _ _ => exact absurd hcb id
  | base h =>
      cases h with
      | contravariant _ => exact absurd hcb id
      | invariant _ _ => exact absurd hcb id
      | covariant h0 =>
          cases h0 with
          | refl _ => exact absurd hnr (by simp [Gen.isRefl?])
          | box _ _ _ => rfl
          | tuple _ _ _ _ => rfl
          | mutLoan _ _ _ _ => rfl
          | shrLoan _ _ _ _ => rfl
          | mutBorrow _ _ _ _ _ => rfl
          | shrBorrow _ _ _ _ => rfl
          | adt _ _ _ _ _ _ => rfl
          | cons _ _ _ _ _ => rfl
          | consAdt _ _ _ _ _ _ _ _ => rfl
          | adtStruct _ _ _ _ _ _ _ _ => rfl
          | mutLoanSame _ _ _ => rfl
          | shrLoanRight _ _ _ => rfl
          | mutLoanDeadLeft _ _ _ _ => rfl
          | shrLoanDeadLeft _ _ _ _ => rfl
          | bot _ _ _ _ => rfl
          | mutBorrowDeadRight _ _ _ _ _ => rfl
          | shrBorrowDeadRight _ _ _ _ => rfl
          | mutLoanRight _ _ _ _ => rfl

/-! ### The four class readings of the table -/

/-- `pred(mutLoan)` in class form: `{C-mutLoan} ∪ I ∪ G′ ∪ E`, and nothing
    else. -/
theorem cls_of_rightShape_mutLoan {a b : Value} (g₀ : SubtypeT D Δ Γ a b)
    (hl : SubtypeT.RightShape_mutLoan g₀) :
    g₀.cls? = none ∨ g₀.cls? = some (Cls.cmp Fam.mutLoan) ∨
      g₀.cls? = some Cls.intro ∨ g₀.cls? = some Cls.elim ∨
      g₀.cls? = some Cls.gateR := by
  cases g₀ with
  | refl _ => exact Or.inl rfl
  | box _ _ _ => exact absurd hl id
  | tuple _ _ _ _ => exact absurd hl id
  | mutLoan _ _ _ _ => exact Or.inr (Or.inl rfl)
  | shrLoan _ _ _ _ => exact absurd hl id
  | mutBorrow _ _ _ _ _ => exact absurd hl id
  | shrBorrow _ _ _ _ => exact absurd hl id
  | bot _ _ _ _ => exact absurd hl id
  | mutBorrowDeadRight _ _ _ _ _ => exact absurd hl id
  | shrBorrowDeadRight _ _ _ _ => exact absurd hl id
  | mutLoanDeadLeft _ _ _ _ => exact Or.inr (Or.inr (Or.inr (Or.inl rfl)))
  | shrLoanDeadLeft _ _ _ _ => exact Or.inr (Or.inr (Or.inr (Or.inl rfl)))
  | mutLoanRight _ _ _ _ => exact Or.inr (Or.inr (Or.inr (Or.inr rfl)))
  | mutLoanSame _ _ _ => exact Or.inr (Or.inr (Or.inl rfl))
  | shrLoanRight _ _ _ => exact absurd hl id
  | adt _ _ _ _ _ _ => exact absurd hl id
  | cons _ _ _ _ _ => exact absurd hl id
  | consAdt _ _ _ _ _ _ _ _ => exact absurd hl id
  | adtStruct _ _ _ _ _ _ _ _ => exact absurd hl id

/-- `pred(shrLoan)` in class form: `{C-shrLoan} ∪ I ∪ E` — ⚠ **no `G′`**, which
    is why §64.3's `asMutLoanRight?` alternative has no shared mirror. -/
theorem cls_of_rightShape_shrLoan {a b : Value} (g₀ : SubtypeT D Δ Γ a b)
    (hl : SubtypeT.RightShape_shrLoan g₀) :
    g₀.cls? = none ∨ g₀.cls? = some (Cls.cmp Fam.shrLoan) ∨
      g₀.cls? = some Cls.intro ∨ g₀.cls? = some Cls.elim := by
  cases g₀ with
  | refl _ => exact Or.inl rfl
  | box _ _ _ => exact absurd hl id
  | tuple _ _ _ _ => exact absurd hl id
  | mutLoan _ _ _ _ => exact absurd hl id
  | shrLoan _ _ _ _ => exact Or.inr (Or.inl rfl)
  | mutBorrow _ _ _ _ _ => exact absurd hl id
  | shrBorrow _ _ _ _ => exact absurd hl id
  | bot _ _ _ _ => exact absurd hl id
  | mutBorrowDeadRight _ _ _ _ _ => exact absurd hl id
  | shrBorrowDeadRight _ _ _ _ => exact absurd hl id
  | mutLoanDeadLeft _ _ _ _ => exact Or.inr (Or.inr (Or.inr rfl))
  | shrLoanDeadLeft _ _ _ _ => exact Or.inr (Or.inr (Or.inr rfl))
  | mutLoanRight _ _ _ _ => exact absurd hl id
  | mutLoanSame _ _ _ => exact absurd hl id
  | shrLoanRight _ _ _ => exact Or.inr (Or.inr (Or.inl rfl))
  | adt _ _ _ _ _ _ => exact absurd hl id
  | cons _ _ _ _ _ => exact absurd hl id
  | consAdt _ _ _ _ _ _ _ _ => exact absurd hl id
  | adtStruct _ _ _ _ _ _ _ _ => exact absurd hl id

/-- `succ(mutLoan)` in class form: `{C-mutLoan} ∪ E ∪ I ∪ G ∪ G′`. -/
theorem cls_of_leftShape_mutLoan {a b : Value} (h₀ : SubtypeT D Δ Γ a b)
    (hl : SubtypeT.LeftShape_mutLoan h₀) :
    h₀.cls? = none ∨ h₀.cls? = some (Cls.cmp Fam.mutLoan) ∨
      h₀.cls? = some Cls.elim ∨ h₀.cls? = some Cls.intro ∨
      h₀.cls? = some Cls.gate ∨ h₀.cls? = some Cls.gateR := by
  cases h₀ with
  | refl _ => exact Or.inl rfl
  | box _ _ _ => exact absurd hl id
  | tuple _ _ _ _ => exact absurd hl id
  | mutLoan _ _ _ _ => exact Or.inr (Or.inl rfl)
  | shrLoan _ _ _ _ => exact absurd hl id
  | mutBorrow _ _ _ _ _ => exact absurd hl id
  | shrBorrow _ _ _ _ => exact absurd hl id
  | bot _ _ _ _ => exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))
  | mutBorrowDeadRight _ _ _ _ _ =>
      exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))
  | shrBorrowDeadRight _ _ _ _ =>
      exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))
  | mutLoanDeadLeft _ _ _ _ => exact Or.inr (Or.inr (Or.inl rfl))
  | shrLoanDeadLeft _ _ _ _ => exact absurd hl id
  | mutLoanRight _ _ _ _ => exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr rfl))))
  | mutLoanSame _ _ _ => exact Or.inr (Or.inr (Or.inr (Or.inl rfl)))
  | shrLoanRight _ _ _ => exact Or.inr (Or.inr (Or.inr (Or.inl rfl)))
  | adt _ _ _ _ _ _ => exact absurd hl id
  | cons _ _ _ _ _ => exact absurd hl id
  | consAdt _ _ _ _ _ _ _ _ => exact absurd hl id
  | adtStruct _ _ _ _ _ _ _ _ => exact absurd hl id

/-- `succ(shrLoan)` in class form: `{C-shrLoan} ∪ E ∪ I ∪ G ∪ G′`. -/
theorem cls_of_leftShape_shrLoan {a b : Value} (h₀ : SubtypeT D Δ Γ a b)
    (hl : SubtypeT.LeftShape_shrLoan h₀) :
    h₀.cls? = none ∨ h₀.cls? = some (Cls.cmp Fam.shrLoan) ∨
      h₀.cls? = some Cls.elim ∨ h₀.cls? = some Cls.intro ∨
      h₀.cls? = some Cls.gate ∨ h₀.cls? = some Cls.gateR := by
  cases h₀ with
  | refl _ => exact Or.inl rfl
  | box _ _ _ => exact absurd hl id
  | tuple _ _ _ _ => exact absurd hl id
  | mutLoan _ _ _ _ => exact absurd hl id
  | shrLoan _ _ _ _ => exact Or.inr (Or.inl rfl)
  | mutBorrow _ _ _ _ _ => exact absurd hl id
  | shrBorrow _ _ _ _ => exact absurd hl id
  | bot _ _ _ _ => exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))
  | mutBorrowDeadRight _ _ _ _ _ =>
      exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))
  | shrBorrowDeadRight _ _ _ _ =>
      exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))
  | mutLoanDeadLeft _ _ _ _ => exact absurd hl id
  | shrLoanDeadLeft _ _ _ _ => exact Or.inr (Or.inr (Or.inl rfl))
  | mutLoanRight _ _ _ _ => exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr rfl))))
  | mutLoanSame _ _ _ => exact Or.inr (Or.inr (Or.inr (Or.inl rfl)))
  | shrLoanRight _ _ _ => exact Or.inr (Or.inr (Or.inr (Or.inl rfl)))
  | adt _ _ _ _ _ _ => exact absurd hl id
  | cons _ _ _ _ _ => exact absurd hl id
  | consAdt _ _ _ _ _ _ _ _ => exact absurd hl id
  | adtStruct _ _ _ _ _ _ _ _ => exact absurd hl id

/-! ### The two facts -/

/-- ✅ **§68.6 fact 1, machine-checked.**  An `E` element is preceded by a
    member of `{C-mutLoan, C-shrLoan} ∪ I ∪ E ∪ G′`, and by nothing else —
    the `none` disjunct is `Subtype-Refl`, which `NoRefl` removes.

    ⚠ In particular the predecessor is **never** a `G`, never a `C` of any other
    family, and never an ADT rule.  That is what makes §68.7's leftward walk
    terminate: every one of the four live options except `E` itself is a pair
    redex. -/
theorem pred_of_elim {a m b : Value} (g₀ : SubtypeT D Δ Γ a m)
    (h₀ : SubtypeT D Δ Γ m b) (hh : h₀.cls? = some Cls.elim) :
    g₀.cls? = none ∨ g₀.cls? = some (Cls.cmp Fam.mutLoan) ∨
      g₀.cls? = some (Cls.cmp Fam.shrLoan) ∨ g₀.cls? = some Cls.intro ∨
      g₀.cls? = some Cls.elim ∨ g₀.cls? = some Cls.gateR := by
  cases h₀ with
  | mutLoanDeadLeft hv _ _ _ =>
      rcases cls_of_rightShape_mutLoan g₀
        (SubtypeT.RightShape_mutLoan_of _ _ g₀ hv) with h | h | h | h | h
      · exact Or.inl h
      · exact Or.inr (Or.inl h)
      · exact Or.inr (Or.inr (Or.inr (Or.inl h)))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr h))))
  | shrLoanDeadLeft hv _ _ _ =>
      rcases cls_of_rightShape_shrLoan g₀
        (SubtypeT.RightShape_shrLoan_of _ _ g₀ hv) with h | h | h | h
      · exact Or.inl h
      · exact Or.inr (Or.inr (Or.inl h))
      · exact Or.inr (Or.inr (Or.inr (Or.inl h)))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h))))
  | refl _ => exact absurd hh (by simp [SubtypeT.cls?])
  | box _ _ _ => exact absurd hh (by simp [SubtypeT.cls?])
  | tuple _ _ _ _ => exact absurd hh (by simp [SubtypeT.cls?])
  | mutLoan _ _ _ _ => exact absurd hh (by simp [SubtypeT.cls?])
  | shrLoan _ _ _ _ => exact absurd hh (by simp [SubtypeT.cls?])
  | mutBorrow _ _ _ _ _ => exact absurd hh (by simp [SubtypeT.cls?])
  | shrBorrow _ _ _ _ => exact absurd hh (by simp [SubtypeT.cls?])
  | bot _ _ _ _ => exact absurd hh (by simp [SubtypeT.cls?])
  | mutBorrowDeadRight _ _ _ _ _ => exact absurd hh (by simp [SubtypeT.cls?])
  | shrBorrowDeadRight _ _ _ _ => exact absurd hh (by simp [SubtypeT.cls?])
  | mutLoanRight _ _ _ _ => exact absurd hh (by simp [SubtypeT.cls?])
  | mutLoanSame _ _ _ => exact absurd hh (by simp [SubtypeT.cls?])
  | shrLoanRight _ _ _ => exact absurd hh (by simp [SubtypeT.cls?])
  | adt _ _ _ _ _ _ => exact absurd hh (by simp [SubtypeT.cls?])
  | cons _ _ _ _ _ => exact absurd hh (by simp [SubtypeT.cls?])
  | consAdt _ _ _ _ _ _ _ _ => exact absurd hh (by simp [SubtypeT.cls?])
  | adtStruct _ _ _ _ _ _ _ _ => exact absurd hh (by simp [SubtypeT.cls?])

/-- ✅ **§68.6 fact 2, machine-checked.**  An `I` element is followed by a
    member of `{C-mutLoan, C-shrLoan} ∪ E ∪ I ∪ G ∪ G′`, and by nothing else.

    ⚠ In particular the successor is **never** a `C` of a non-loan family.  That
    is why §68.7 may say "after the first `I` the chain is in the loan world",
    and it is what makes the rightward walk terminate. -/
theorem succ_of_intro {a m b : Value} (g₀ : SubtypeT D Δ Γ a m)
    (h₀ : SubtypeT D Δ Γ m b) (hg : g₀.cls? = some Cls.intro) :
    h₀.cls? = none ∨ h₀.cls? = some (Cls.cmp Fam.mutLoan) ∨
      h₀.cls? = some (Cls.cmp Fam.shrLoan) ∨ h₀.cls? = some Cls.elim ∨
      h₀.cls? = some Cls.intro ∨ h₀.cls? = some Cls.gate ∨
      h₀.cls? = some Cls.gateR := by
  cases g₀ with
  | mutLoanSame _ hv' _ =>
      rcases cls_of_leftShape_mutLoan h₀
        (SubtypeT.LeftShape_mutLoan_of _ _ h₀ hv') with h | h | h | h | h | h
      · exact Or.inl h
      · exact Or.inr (Or.inl h)
      · exact Or.inr (Or.inr (Or.inr (Or.inl h)))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h)))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr h)))))
  | shrLoanRight _ hv' _ =>
      rcases cls_of_leftShape_shrLoan h₀
        (SubtypeT.LeftShape_shrLoan_of _ _ h₀ hv') with h | h | h | h | h | h
      · exact Or.inl h
      · exact Or.inr (Or.inr (Or.inl h))
      · exact Or.inr (Or.inr (Or.inr (Or.inl h)))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h)))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr h)))))
  | refl _ => exact absurd hg (by simp [SubtypeT.cls?])
  | box _ _ _ => exact absurd hg (by simp [SubtypeT.cls?])
  | tuple _ _ _ _ => exact absurd hg (by simp [SubtypeT.cls?])
  | mutLoan _ _ _ _ => exact absurd hg (by simp [SubtypeT.cls?])
  | shrLoan _ _ _ _ => exact absurd hg (by simp [SubtypeT.cls?])
  | mutBorrow _ _ _ _ _ => exact absurd hg (by simp [SubtypeT.cls?])
  | shrBorrow _ _ _ _ => exact absurd hg (by simp [SubtypeT.cls?])
  | bot _ _ _ _ => exact absurd hg (by simp [SubtypeT.cls?])
  | mutBorrowDeadRight _ _ _ _ _ => exact absurd hg (by simp [SubtypeT.cls?])
  | shrBorrowDeadRight _ _ _ _ => exact absurd hg (by simp [SubtypeT.cls?])
  | mutLoanDeadLeft _ _ _ _ => exact absurd hg (by simp [SubtypeT.cls?])
  | shrLoanDeadLeft _ _ _ _ => exact absurd hg (by simp [SubtypeT.cls?])
  | mutLoanRight _ _ _ _ => exact absurd hg (by simp [SubtypeT.cls?])
  | adt _ _ _ _ _ _ => exact absurd hg (by simp [SubtypeT.cls?])
  | cons _ _ _ _ _ => exact absurd hg (by simp [SubtypeT.cls?])
  | consAdt _ _ _ _ _ _ _ _ => exact absurd hg (by simp [SubtypeT.cls?])
  | adtStruct _ _ _ _ _ _ _ _ => exact absurd hg (by simp [SubtypeT.cls?])

/-! ## §5 — §68.7's **leftward walk**, formalised

> If any element is in `E` — walk left.  By fact 1 the predecessor is `C`-loan
> (→ row 3), `I` (→ row 1), `E` (walk on), or `G′`, and `G′`-then-its-own-
> elimination is §62.2 row 4, already in the segment scan.  Walking left through
> `E`s ends at the first element, where `GenChain.asMutLoanDeadLeft?` /
> `asShrLoanDeadLeft?` fire **unconditionally**.

The reduction that makes this cheap: reading `SubtypeT.pairRewrite?`'s body
(`Step/Loans.lean:2482`) shows it claims **exactly seven** pairs — rows 1–4 of
the mutable family and rows 1–3 of the shared one — and **row 4 is
`(mutLoanRight, mutLoanDeadLeft)`, i.e. `(G′, E)`**.  So *every* live
predecessor of an `E` that §68.6 fact 1 permits is a segment-scan redex, except
`E` itself.  No walk-specific machinery is needed at all: the induction is the
same shape as `GenChain.mutLoanFragment_covered`. -/

section ElimWalk
variable {p : Variance}

/-- ⚠ **§62.2 row 4 at the `Gen` level.**  `SubtypeT.pairRewrite?` has claimed
    `(mutLoanRight, mutLoanDeadLeft)` since §62, but no `Gen.pairStep?_isSome_…`
    lemma named it; rows 1–3 and the shared rows 1–3 all have one.  This is the
    missing seventh, proved by the identical five tactics. -/
theorem pairStep?_isSome_row4 {a m b : Value} {α α₂ : Option Lifetime}
    {τ τ' τ₂ τ₃ : Value} (hv : a = τ) (hv' : m = .mutLoan α τ')
    (hin : SubtypeT D Δ (Γ.kill α) τ τ') (hf : ForgettableT D Δ Γ true τ)
    (hw : m = .mutLoan α₂ τ₂) (hw' : b = τ₃) (hd : LftDead Γ α₂)
    (hin' : SubtypeT D Δ Γ τ₂ τ₃) :
    ((Gen.base (Γ := Γ) (p := .covariant)
        (.covariant (SubtypeT.mutLoanRight hv hv' hin hf))).pairStep?
      (Gen.base (.covariant
        (SubtypeT.mutLoanDeadLeft hw hw' hd hin')))).isSome = true := by
  subst hv; subst hw'; subst hv'
  injection hw with h1 h2
  subst h1; subst h2
  have hrfl : hw = rfl := rfl
  subst hrfl
  rfl

/-- ✅ **§68.6 fact 1, turned into a dispatch statement.**  An element in front
    of an `E` either forms a segment-scan redex with it, or is itself an `E`.

    Two nineteen-arm `cases`; thirteen and fourteen of the arms respectively are
    killed by the endpoint equation, and the live ones are rows 1/3/4 and shared
    rows 1/3. -/
theorem pred_of_elim_pairStepT {a m b : Value} (g₀ : SubtypeT D Δ Γ a m)
    (h₀ : SubtypeT D Δ Γ m b)
    (hgnr : (Gen.base (Γ := Γ) (p := .covariant) (.covariant g₀)).isRefl? = none)
    (hh : h₀.cls? = some Cls.elim) :
    ((Gen.base (Γ := Γ) (p := .covariant) (.covariant g₀)).pairStep?
        (Gen.base (.covariant h₀))).isSome = true ∨
      g₀.cls? = some Cls.elim := by
  cases h₀ with
  | mutLoanDeadLeft hw hw' hd hin' =>
      cases g₀ with
      | refl _ => exact absurd hgnr (by simp [Gen.isRefl?])
      | mutLoan hv hv' hle hin =>
          exact Or.inl (Gen.pairStep?_isSome_row3 hv hv' hle hin hw hw' hd hin')
      | mutLoanSame hv hv' hin =>
          exact Or.inl (Gen.pairStep?_isSome_row1 hv hv' hin hw hw' hd hin')
      | mutLoanRight hv hv' hin hf =>
          exact Or.inl (pairStep?_isSome_row4 hv hv' hin hf hw hw' hd hin')
      | mutLoanDeadLeft _ _ _ _ => exact Or.inr rfl
      | shrLoanDeadLeft _ _ _ _ => exact Or.inr rfl
      | mutBorrow _ hq _ _ _ => exact absurd (hw.symm.trans hq) (by simp)
      | shrBorrow _ hq _ _ => exact absurd (hw.symm.trans hq) (by simp)
      | shrLoan _ hq _ _ => exact absurd (hw.symm.trans hq) (by simp)
      | box _ hq _ => exact absurd (hw.symm.trans hq) (by simp)
      | tuple _ hq _ _ => exact absurd (hw.symm.trans hq) (by simp)
      | bot _ hq _ _ => exact absurd (hw.symm.trans hq) (by simp)
      | mutBorrowDeadRight hq _ _ _ _ =>
          exact absurd (hw.symm.trans hq) (by simp)
      | shrBorrowDeadRight hq _ _ _ => exact absurd (hw.symm.trans hq) (by simp)
      | shrLoanRight _ hq _ => exact absurd (hw.symm.trans hq) (by simp)
      | adt _ hq _ _ _ _ => exact absurd (hw.symm.trans hq) (by simp)
      | cons _ hq _ _ _ => exact absurd (hw.symm.trans hq) (by simp)
      | consAdt _ _ hq _ _ _ _ _ => exact absurd (hw.symm.trans hq) (by simp)
      | adtStruct _ _ hq _ _ _ _ _ => exact absurd (hw.symm.trans hq) (by simp)
  | shrLoanDeadLeft hw hw' hd hin' =>
      cases g₀ with
      | refl _ => exact absurd hgnr (by simp [Gen.isRefl?])
      | shrLoan hv hv' hle hin =>
          exact Or.inl
            (Gen.pairStep?_isSome_shrRow3 hv hv' hle hin hw hw' hd hin')
      | shrLoanRight hv hv' hin =>
          exact Or.inl (Gen.pairStep?_isSome_shrRow1 hv hv' hin hw hw' hd hin')
      | mutLoanDeadLeft _ _ _ _ => exact Or.inr rfl
      | shrLoanDeadLeft _ _ _ _ => exact Or.inr rfl
      | mutBorrow _ hq _ _ _ => exact absurd (hw.symm.trans hq) (by simp)
      | shrBorrow _ hq _ _ => exact absurd (hw.symm.trans hq) (by simp)
      | mutLoan _ hq _ _ => exact absurd (hw.symm.trans hq) (by simp)
      | box _ hq _ => exact absurd (hw.symm.trans hq) (by simp)
      | tuple _ hq _ _ => exact absurd (hw.symm.trans hq) (by simp)
      | bot _ hq _ _ => exact absurd (hw.symm.trans hq) (by simp)
      | mutBorrowDeadRight hq _ _ _ _ =>
          exact absurd (hw.symm.trans hq) (by simp)
      | shrBorrowDeadRight hq _ _ _ => exact absurd (hw.symm.trans hq) (by simp)
      | mutLoanRight _ hq _ _ => exact absurd (hw.symm.trans hq) (by simp)
      | mutLoanSame _ hq _ => exact absurd (hw.symm.trans hq) (by simp)
      | adt _ hq _ _ _ _ => exact absurd (hw.symm.trans hq) (by simp)
      | cons _ hq _ _ _ => exact absurd (hw.symm.trans hq) (by simp)
      | consAdt _ _ hq _ _ _ _ _ => exact absurd (hw.symm.trans hq) (by simp)
      | adtStruct _ _ hq _ _ _ _ _ => exact absurd (hw.symm.trans hq) (by simp)
  | refl _ => exact absurd hh (by simp [SubtypeT.cls?])
  | box _ _ _ => exact absurd hh (by simp [SubtypeT.cls?])
  | tuple _ _ _ _ => exact absurd hh (by simp [SubtypeT.cls?])
  | mutLoan _ _ _ _ => exact absurd hh (by simp [SubtypeT.cls?])
  | shrLoan _ _ _ _ => exact absurd hh (by simp [SubtypeT.cls?])
  | mutBorrow _ _ _ _ _ => exact absurd hh (by simp [SubtypeT.cls?])
  | shrBorrow _ _ _ _ => exact absurd hh (by simp [SubtypeT.cls?])
  | bot _ _ _ _ => exact absurd hh (by simp [SubtypeT.cls?])
  | mutBorrowDeadRight _ _ _ _ _ => exact absurd hh (by simp [SubtypeT.cls?])
  | shrBorrowDeadRight _ _ _ _ => exact absurd hh (by simp [SubtypeT.cls?])
  | mutLoanRight _ _ _ _ => exact absurd hh (by simp [SubtypeT.cls?])
  | mutLoanSame _ _ _ => exact absurd hh (by simp [SubtypeT.cls?])
  | shrLoanRight _ _ _ => exact absurd hh (by simp [SubtypeT.cls?])
  | adt _ _ _ _ _ _ => exact absurd hh (by simp [SubtypeT.cls?])
  | cons _ _ _ _ _ => exact absurd hh (by simp [SubtypeT.cls?])
  | consAdt _ _ _ _ _ _ _ _ => exact absurd hh (by simp [SubtypeT.cls?])
  | adtStruct _ _ _ _ _ _ _ _ => exact absurd hh (by simp [SubtypeT.cls?])

/-- …at the `Gen` level. -/
theorem pred_of_elim_pairStep {a m b : Value} (g : Gen D Δ Γ p a m)
    (h : Gen D Δ Γ p m b) (hgnr : g.isRefl? = none) (hgb : g.IsCovBase)
    (hhb : h.IsCovBase) (hh : h.cls? = some Cls.elim) :
    (g.pairStep? h).isSome = true ∨ g.cls? = some Cls.elim := by
  cases h with
  | subst _ _ _ _ _ _ _ _ _ _ _ _ _ => exact absurd hhb id
  | declSub _ _ _ _ _ _ _ _ _ _ _ _ _ => exact absurd hhb id
  | flip _ => exact absurd hhb id
  | both _ _ => exact absurd hhb id
  | base hh0 =>
      cases g with
      | subst _ _ _ _ _ _ _ _ _ _ _ _ _ => exact absurd hgb id
      | declSub _ _ _ _ _ _ _ _ _ _ _ _ _ => exact absurd hgb id
      | flip _ => exact absurd hgb id
      | both _ _ => exact absurd hgb id
      | base hg0 =>
          cases hg0 with
          | contravariant _ => exact absurd hgb id
          | invariant _ _ => exact absurd hgb id
          | covariant g0 =>
              cases hh0 with
              | covariant h0 => exact pred_of_elim_pairStepT g0 h0 hgnr hh

/-- An `E` element is read by the first-element elimination views. -/
theorem cls_elim_firstIsElim {a b : Value} (g : Gen D Δ Γ p a b)
    (hgb : g.IsCovBase) (h : g.cls? = some Cls.elim) :
    g.asMutLoanDeadLeftFirst?.isSome = true ∨
      g.asShrLoanDeadLeftFirst?.isSome = true := by
  cases g with
  | subst _ _ _ _ _ _ _ _ _ _ _ _ _ => exact absurd hgb id
  | declSub _ _ _ _ _ _ _ _ _ _ _ _ _ => exact absurd hgb id
  | flip _ => exact absurd hgb id
  | both _ _ => exact absurd hgb id
  | base hg0 =>
      cases hg0 with
      | contravariant _ => exact absurd hgb id
      | invariant _ _ => exact absurd hgb id
      | covariant g0 =>
          cases g0 with
          | mutLoanDeadLeft hv hv' hd hin =>
              exact Or.inl
                (Gen.asMutLoanDeadLeftFirst?_isSome_mutLoanDeadLeft hv hv' hd hin)
          | shrLoanDeadLeft hv hv' hd hin =>
              exact Or.inr
                (Gen.asShrLoanDeadLeftFirst?_isSome_shrLoanDeadLeft hv hv' hd hin)
          | refl _ => exact absurd h (by simp [Gen.cls?, SubtypeVT.cls?, SubtypeT.cls?])
          | box _ _ _ => exact absurd h (by simp [Gen.cls?, SubtypeVT.cls?, SubtypeT.cls?])
          | tuple _ _ _ _ => exact absurd h (by simp [Gen.cls?, SubtypeVT.cls?, SubtypeT.cls?])
          | mutLoan _ _ _ _ => exact absurd h (by simp [Gen.cls?, SubtypeVT.cls?, SubtypeT.cls?])
          | shrLoan _ _ _ _ => exact absurd h (by simp [Gen.cls?, SubtypeVT.cls?, SubtypeT.cls?])
          | mutBorrow _ _ _ _ _ => exact absurd h (by simp [Gen.cls?, SubtypeVT.cls?, SubtypeT.cls?])
          | shrBorrow _ _ _ _ => exact absurd h (by simp [Gen.cls?, SubtypeVT.cls?, SubtypeT.cls?])
          | bot _ _ _ _ => exact absurd h (by simp [Gen.cls?, SubtypeVT.cls?, SubtypeT.cls?])
          | mutBorrowDeadRight _ _ _ _ _ => exact absurd h (by simp [Gen.cls?, SubtypeVT.cls?, SubtypeT.cls?])
          | shrBorrowDeadRight _ _ _ _ => exact absurd h (by simp [Gen.cls?, SubtypeVT.cls?, SubtypeT.cls?])
          | mutLoanRight _ _ _ _ => exact absurd h (by simp [Gen.cls?, SubtypeVT.cls?, SubtypeT.cls?])
          | mutLoanSame _ _ _ => exact absurd h (by simp [Gen.cls?, SubtypeVT.cls?, SubtypeT.cls?])
          | shrLoanRight _ _ _ => exact absurd h (by simp [Gen.cls?, SubtypeVT.cls?, SubtypeT.cls?])
          | adt _ _ _ _ _ _ => exact absurd h (by simp [Gen.cls?, SubtypeVT.cls?, SubtypeT.cls?])
          | cons _ _ _ _ _ => exact absurd h (by simp [Gen.cls?, SubtypeVT.cls?, SubtypeT.cls?])
          | consAdt _ _ _ _ _ _ _ _ => exact absurd h (by simp [Gen.cls?, SubtypeVT.cls?, SubtypeT.cls?])
          | adtStruct _ _ _ _ _ _ _ _ => exact absurd h (by simp [Gen.cls?, SubtypeVT.cls?, SubtypeT.cls?])

/-- Every element is a covariant `base` — §68.7's fragment. -/
def _root_.BorrowCheck.BC.GenChain.AllCovBase {D : DeclCtx} {Δ : TyVarCtx}
    {Γ : LftCtx} {p : Variance} :
    {a b : Value} → GenChain D Δ Γ p a b → Prop
  | _, _, .single g => g.IsCovBase
  | _, _, .cons g c => g.IsCovBase ∧ GenChain.AllCovBase c

/-- Some element is an elimination. -/
def _root_.BorrowCheck.BC.GenChain.SomeElim {D : DeclCtx} {Δ : TyVarCtx}
    {Γ : LftCtx} {p : Variance} :
    {a b : Value} → GenChain D Δ Γ p a b → Prop
  | _, _, .single g => g.cls? = some Cls.elim
  | _, _, .cons g c => g.cls? = some Cls.elim ∨ GenChain.SomeElim c

/-- The chain's **head** is an elimination. -/
def _root_.BorrowCheck.BC.GenChain.HeadIsElim {D : DeclCtx} {Δ : TyVarCtx}
    {Γ : LftCtx} {p : Variance} :
    {a b : Value} → GenChain D Δ Γ p a b → Prop
  | _, _, .single g => g.cls? = some Cls.elim
  | _, _, .cons g _ => g.cls? = some Cls.elim

/-- ✅ **§68.7's leftward walk.**  On an all-covariant-`base`, `NoRefl` chain
    holding an elimination anywhere, either the **first** element is that
    elimination, or the segment scan fires.

    ⚠ There is no walk in the proof.  The induction is one `cons` step: if the
    head is not an `E`, the tail holds one, and the induction hypothesis says
    the tail's *head* is an `E` or the scan already fires — and in the first
    case the head/tail-head pair is a redex by `pred_of_elim_pairStep`.  §68.7's
    "walk left through `E`s" is the `Or.inr rfl` arm of that lemma. -/
theorem elim_walk : {a b : Value} → (c : GenChain D Δ Γ p a b) → c.NoRefl →
    GenChain.AllCovBase c → GenChain.SomeElim c →
    GenChain.HeadIsElim c ∨ c.asLoanCancel?.isSome = true
  | _, _, .single g, _, _, hse => Or.inl hse
  | _, _, .cons g t, hnr, hcb, hse => by
      by_cases hg : g.cls? = some Cls.elim
      · exact Or.inl hg
      · have hset : GenChain.SomeElim t := by
          rcases hse with h | h
          · exact absurd h hg
          · exact h
        have ih := elim_walk t hnr.2 hcb.2 hset
        cases t with
        | single h =>
            rcases ih with ih | ih
            · rcases pred_of_elim_pairStep g h hnr.1 hcb.1 hcb.2 ih with hr | hr
              · exact Or.inr
                  (GenChain.asLoanCancel?_isSome_of_pairStep_single g h hr)
              · exact absurd hr hg
            · exact Or.inr (GenChain.asLoanCancel?_isSome_cons g _ ih)
        | cons h t' =>
            rcases ih with ih | ih
            · rcases pred_of_elim_pairStep g h hnr.1 hcb.1 hcb.2.1 ih with hr | hr
              · exact Or.inr
                  (GenChain.asLoanCancel?_isSome_of_pairStep_cons g h t' hr)
              · exact absurd hr hg
            · exact Or.inr (GenChain.asLoanCancel?_isSome_cons g _ ih)

/-- ✅ …and therefore **covered**: `composeMutLoanDeadLeft`,
    `composeShrLoanDeadLeft` or `composeLoanCancel` claims every such chain. -/
theorem elim_covered {a b : Value} (c : GenChain D Δ Γ p a b) (hnr : c.NoRefl)
    (hcb : GenChain.AllCovBase c) (hse : GenChain.SomeElim c) :
    c.asMutLoanDeadLeft?.isSome = true ∨ c.asShrLoanDeadLeft?.isSome = true ∨
      c.asLoanCancel?.isSome = true := by
  rcases elim_walk c hnr hcb hse with hh | hs
  · have hfe : FirstIsElim c := by
      cases c with
      | single g => exact cls_elim_firstIsElim g hcb hh
      | cons g t => exact cls_elim_firstIsElim g hcb.1 hh
    rcases chain_covered_of_firstIsElim c hfe with h | h
    · exact Or.inl h
    · exact Or.inr (Or.inl h)
  · exact Or.inr (Or.inr hs)

end ElimWalk

/-! ## §6 — §68.7's **rightward walk**, formalised

> If any element is in `I` — walk right.  By fact 2 the successor is `C`-loan
> (→ row 2), `E` (→ row 1), `I` (walk on), or `G`/`G′`.  Walking right through
> `I`s ends either at the last element, where `GenChain.asMutLoanSame?` /
> `asShrLoanRight?` fire **unconditionally**, or at a `G`/`G′`.

⚠ Note what §68.7 does *and does not* claim here: the walk ends at the last
element **or at a gate** — it does not claim the gate is *last*.  The statement
below says exactly that, and no more; carrying the gate to the end of the chain
needs the *gate* successor rows, and those need `D.WellFormed` and endpoint
well-formedness for the `(G, C)` contraction (§73.8). -/

section IntroWalk
variable {p : Variance}

/-- ✅ **§68.6 fact 2, turned into a dispatch statement.**  An element behind an
    `I` either forms a segment-scan redex with it, or is itself an `I`, a `G` or
    a `G′`.  Two nineteen-arm `cases`. -/
theorem succ_of_intro_pairStepT {a m b : Value} (g₀ : SubtypeT D Δ Γ a m)
    (h₀ : SubtypeT D Δ Γ m b)
    (hhnr : (Gen.base (Γ := Γ) (p := .covariant) (.covariant h₀)).isRefl? = none)
    (hg : g₀.cls? = some Cls.intro) :
    ((Gen.base (Γ := Γ) (p := .covariant) (.covariant g₀)).pairStep?
        (Gen.base (.covariant h₀))).isSome = true ∨
      h₀.cls? = some Cls.intro ∨ h₀.cls? = some Cls.gate ∨
      h₀.cls? = some Cls.gateR := by
  cases g₀ with
  | mutLoanSame hv hv' hin =>
      cases h₀ with
      | refl _ => exact absurd hhnr (by simp [Gen.isRefl?])
      | mutLoan hw hw' hle hin' =>
          exact Or.inl (Gen.pairStep?_isSome_row2 hv hv' hin hw hw' hle hin')
      | mutLoanDeadLeft hw hw' hd hin' =>
          exact Or.inl (Gen.pairStep?_isSome_row1 hv hv' hin hw hw' hd hin')
      | mutLoanSame _ _ _ => exact Or.inr (Or.inl rfl)
      | shrLoanRight _ _ _ => exact Or.inr (Or.inl rfl)
      | bot _ _ _ _ => exact Or.inr (Or.inr (Or.inl rfl))
      | mutBorrowDeadRight _ _ _ _ _ => exact Or.inr (Or.inr (Or.inl rfl))
      | shrBorrowDeadRight _ _ _ _ => exact Or.inr (Or.inr (Or.inl rfl))
      | mutLoanRight _ _ _ _ => exact Or.inr (Or.inr (Or.inr rfl))
      | box hq _ _ => exact absurd (hv'.symm.trans hq) (by simp)
      | tuple hq _ _ _ => exact absurd (hv'.symm.trans hq) (by simp)
      | mutBorrow hq _ _ _ _ => exact absurd (hv'.symm.trans hq) (by simp)
      | shrBorrow hq _ _ _ => exact absurd (hv'.symm.trans hq) (by simp)
      | shrLoan hq _ _ _ => exact absurd (hv'.symm.trans hq) (by simp)
      | shrLoanDeadLeft hq _ _ _ => exact absurd (hv'.symm.trans hq) (by simp)
      | adt hq _ _ _ _ _ => exact absurd (hv'.symm.trans hq) (by simp)
      | cons hq _ _ _ _ => exact absurd (hv'.symm.trans hq) (by simp)
      | consAdt _ hq _ _ _ _ _ _ => exact absurd (hv'.symm.trans hq) (by simp)
      | adtStruct _ hq _ _ _ _ _ _ => exact absurd (hv'.symm.trans hq) (by simp)
  | shrLoanRight hv hv' hin =>
      cases h₀ with
      | refl _ => exact absurd hhnr (by simp [Gen.isRefl?])
      | shrLoan hw hw' hle hin' =>
          exact Or.inl (Gen.pairStep?_isSome_shrRow2 hv hv' hin hw hw' hle hin')
      | shrLoanDeadLeft hw hw' hd hin' =>
          exact Or.inl (Gen.pairStep?_isSome_shrRow1 hv hv' hin hw hw' hd hin')
      | mutLoanSame _ _ _ => exact Or.inr (Or.inl rfl)
      | shrLoanRight _ _ _ => exact Or.inr (Or.inl rfl)
      | bot _ _ _ _ => exact Or.inr (Or.inr (Or.inl rfl))
      | mutBorrowDeadRight _ _ _ _ _ => exact Or.inr (Or.inr (Or.inl rfl))
      | shrBorrowDeadRight _ _ _ _ => exact Or.inr (Or.inr (Or.inl rfl))
      | mutLoanRight _ _ _ _ => exact Or.inr (Or.inr (Or.inr rfl))
      | box hq _ _ => exact absurd (hv'.symm.trans hq) (by simp)
      | tuple hq _ _ _ => exact absurd (hv'.symm.trans hq) (by simp)
      | mutBorrow hq _ _ _ _ => exact absurd (hv'.symm.trans hq) (by simp)
      | shrBorrow hq _ _ _ => exact absurd (hv'.symm.trans hq) (by simp)
      | mutLoan hq _ _ _ => exact absurd (hv'.symm.trans hq) (by simp)
      | mutLoanDeadLeft hq _ _ _ => exact absurd (hv'.symm.trans hq) (by simp)
      | adt hq _ _ _ _ _ => exact absurd (hv'.symm.trans hq) (by simp)
      | cons hq _ _ _ _ => exact absurd (hv'.symm.trans hq) (by simp)
      | consAdt _ hq _ _ _ _ _ _ => exact absurd (hv'.symm.trans hq) (by simp)
      | adtStruct _ hq _ _ _ _ _ _ => exact absurd (hv'.symm.trans hq) (by simp)
  | refl _ => exact absurd hg (by simp [SubtypeT.cls?])
  | box _ _ _ => exact absurd hg (by simp [SubtypeT.cls?])
  | tuple _ _ _ _ => exact absurd hg (by simp [SubtypeT.cls?])
  | mutLoan _ _ _ _ => exact absurd hg (by simp [SubtypeT.cls?])
  | shrLoan _ _ _ _ => exact absurd hg (by simp [SubtypeT.cls?])
  | mutBorrow _ _ _ _ _ => exact absurd hg (by simp [SubtypeT.cls?])
  | shrBorrow _ _ _ _ => exact absurd hg (by simp [SubtypeT.cls?])
  | bot _ _ _ _ => exact absurd hg (by simp [SubtypeT.cls?])
  | mutBorrowDeadRight _ _ _ _ _ => exact absurd hg (by simp [SubtypeT.cls?])
  | shrBorrowDeadRight _ _ _ _ => exact absurd hg (by simp [SubtypeT.cls?])
  | mutLoanDeadLeft _ _ _ _ => exact absurd hg (by simp [SubtypeT.cls?])
  | shrLoanDeadLeft _ _ _ _ => exact absurd hg (by simp [SubtypeT.cls?])
  | mutLoanRight _ _ _ _ => exact absurd hg (by simp [SubtypeT.cls?])
  | adt _ _ _ _ _ _ => exact absurd hg (by simp [SubtypeT.cls?])
  | cons _ _ _ _ _ => exact absurd hg (by simp [SubtypeT.cls?])
  | consAdt _ _ _ _ _ _ _ _ => exact absurd hg (by simp [SubtypeT.cls?])
  | adtStruct _ _ _ _ _ _ _ _ => exact absurd hg (by simp [SubtypeT.cls?])

/-- …at the `Gen` level. -/
theorem succ_of_intro_pairStep {a m b : Value} (g : Gen D Δ Γ p a m)
    (h : Gen D Δ Γ p m b) (hhnr : h.isRefl? = none) (hgb : g.IsCovBase)
    (hhb : h.IsCovBase) (hg : g.cls? = some Cls.intro) :
    (g.pairStep? h).isSome = true ∨ h.cls? = some Cls.intro ∨
      h.cls? = some Cls.gate ∨ h.cls? = some Cls.gateR := by
  cases h with
  | subst _ _ _ _ _ _ _ _ _ _ _ _ _ => exact absurd hhb id
  | declSub _ _ _ _ _ _ _ _ _ _ _ _ _ => exact absurd hhb id
  | flip _ => exact absurd hhb id
  | both _ _ => exact absurd hhb id
  | base hh0 =>
      cases g with
      | subst _ _ _ _ _ _ _ _ _ _ _ _ _ => exact absurd hgb id
      | declSub _ _ _ _ _ _ _ _ _ _ _ _ _ => exact absurd hgb id
      | flip _ => exact absurd hgb id
      | both _ _ => exact absurd hgb id
      | base hg0 =>
          cases hg0 with
          | contravariant _ => exact absurd hgb id
          | invariant _ _ => exact absurd hgb id
          | covariant g0 =>
              cases hh0 with
              | covariant h0 => exact succ_of_intro_pairStepT g0 h0 hhnr hg

/-- An `I` element is read by the last-element introduction views. -/
theorem cls_intro_lastIsIntro {a b : Value} (g : Gen D Δ Γ p a b)
    (hgb : g.IsCovBase) (h : g.cls? = some Cls.intro) :
    g.asMutLoanSameLast?.isSome = true ∨
      g.asShrLoanRightLast?.isSome = true := by
  cases g with
  | subst _ _ _ _ _ _ _ _ _ _ _ _ _ => exact absurd hgb id
  | declSub _ _ _ _ _ _ _ _ _ _ _ _ _ => exact absurd hgb id
  | flip _ => exact absurd hgb id
  | both _ _ => exact absurd hgb id
  | base hg0 =>
      cases hg0 with
      | contravariant _ => exact absurd hgb id
      | invariant _ _ => exact absurd hgb id
      | covariant g0 =>
          cases g0 with
          | mutLoanSame hv hv' hin =>
              exact Or.inl (Gen.asMutLoanSameLast?_isSome_mutLoanSame hv hv' hin)
          | shrLoanRight hv hv' hin =>
              exact Or.inr (Gen.asShrLoanRightLast?_isSome_shrLoanRight hv hv' hin)
          | refl _ => exact absurd h (by simp [Gen.cls?, SubtypeVT.cls?, SubtypeT.cls?])
          | box _ _ _ => exact absurd h (by simp [Gen.cls?, SubtypeVT.cls?, SubtypeT.cls?])
          | tuple _ _ _ _ => exact absurd h (by simp [Gen.cls?, SubtypeVT.cls?, SubtypeT.cls?])
          | mutLoan _ _ _ _ => exact absurd h (by simp [Gen.cls?, SubtypeVT.cls?, SubtypeT.cls?])
          | shrLoan _ _ _ _ => exact absurd h (by simp [Gen.cls?, SubtypeVT.cls?, SubtypeT.cls?])
          | mutBorrow _ _ _ _ _ => exact absurd h (by simp [Gen.cls?, SubtypeVT.cls?, SubtypeT.cls?])
          | shrBorrow _ _ _ _ => exact absurd h (by simp [Gen.cls?, SubtypeVT.cls?, SubtypeT.cls?])
          | bot _ _ _ _ => exact absurd h (by simp [Gen.cls?, SubtypeVT.cls?, SubtypeT.cls?])
          | mutBorrowDeadRight _ _ _ _ _ => exact absurd h (by simp [Gen.cls?, SubtypeVT.cls?, SubtypeT.cls?])
          | shrBorrowDeadRight _ _ _ _ => exact absurd h (by simp [Gen.cls?, SubtypeVT.cls?, SubtypeT.cls?])
          | mutLoanDeadLeft _ _ _ _ => exact absurd h (by simp [Gen.cls?, SubtypeVT.cls?, SubtypeT.cls?])
          | shrLoanDeadLeft _ _ _ _ => exact absurd h (by simp [Gen.cls?, SubtypeVT.cls?, SubtypeT.cls?])
          | mutLoanRight _ _ _ _ => exact absurd h (by simp [Gen.cls?, SubtypeVT.cls?, SubtypeT.cls?])
          | adt _ _ _ _ _ _ => exact absurd h (by simp [Gen.cls?, SubtypeVT.cls?, SubtypeT.cls?])
          | cons _ _ _ _ _ => exact absurd h (by simp [Gen.cls?, SubtypeVT.cls?, SubtypeT.cls?])
          | consAdt _ _ _ _ _ _ _ _ => exact absurd h (by simp [Gen.cls?, SubtypeVT.cls?, SubtypeT.cls?])
          | adtStruct _ _ _ _ _ _ _ _ => exact absurd h (by simp [Gen.cls?, SubtypeVT.cls?, SubtypeT.cls?])

/-- Some element is an introduction. -/
def _root_.BorrowCheck.BC.GenChain.SomeIntro {D : DeclCtx} {Δ : TyVarCtx}
    {Γ : LftCtx} {p : Variance} :
    {a b : Value} → GenChain D Δ Γ p a b → Prop
  | _, _, .single g => g.cls? = some Cls.intro
  | _, _, .cons g c => g.cls? = some Cls.intro ∨ GenChain.SomeIntro c

/-- Some element is a gate (`G` or `G′`) — §68.7's residue (i). -/
def _root_.BorrowCheck.BC.GenChain.SomeGate {D : DeclCtx} {Δ : TyVarCtx}
    {Γ : LftCtx} {p : Variance} :
    {a b : Value} → GenChain D Δ Γ p a b → Prop
  | _, _, .single g => g.cls? = some Cls.gate ∨ g.cls? = some Cls.gateR
  | _, _, .cons g c =>
      g.cls? = some Cls.gate ∨ g.cls? = some Cls.gateR ∨ GenChain.SomeGate c

/-- The chain's **last** element is an introduction. -/
def _root_.BorrowCheck.BC.GenChain.LastIsIntroC {D : DeclCtx} {Δ : TyVarCtx}
    {Γ : LftCtx} {p : Variance} :
    {a b : Value} → GenChain D Δ Γ p a b → Prop
  | _, _, .single g => g.cls? = some Cls.intro
  | _, _, .cons _ c => GenChain.LastIsIntroC c

/-- ✅ **§68.7's rightward walk.**  On an all-covariant-`base`, `NoRefl` chain
    holding an introduction anywhere: either the **last** element is an
    introduction, or the segment scan fires, or the chain holds a **gate**. -/
theorem intro_walk : {a b : Value} → (c : GenChain D Δ Γ p a b) → c.NoRefl →
    GenChain.AllCovBase c → GenChain.SomeIntro c →
    GenChain.LastIsIntroC c ∨ c.asLoanCancel?.isSome = true ∨
      GenChain.SomeGate c
  | _, _, .single g, _, _, hsi => Or.inl hsi
  | _, _, .cons g t, hnr, hcb, hsi => by
      by_cases hst : GenChain.SomeIntro t
      · rcases intro_walk t hnr.2 hcb.2 hst with ih | ih | ih
        · exact Or.inl ih
        · exact Or.inr (Or.inl (GenChain.asLoanCancel?_isSome_cons g t ih))
        · exact Or.inr (Or.inr (Or.inr (Or.inr ih)))
      · have hg : g.cls? = some Cls.intro := by
          rcases hsi with h | h
          · exact h
          · exact absurd h hst
        cases t with
        | single h =>
            have hhi : ¬ (h.cls? = some Cls.intro) := hst
            rcases succ_of_intro_pairStep g h hnr.2 hcb.1 hcb.2 hg with
              hr | hr | hr | hr
            · exact Or.inr (Or.inl
                (GenChain.asLoanCancel?_isSome_of_pairStep_single g h hr))
            · exact absurd hr hhi
            · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl hr))))
            · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr hr))))
        | cons h t' =>
            have hhi : ¬ (h.cls? = some Cls.intro) := fun hc => hst (Or.inl hc)
            rcases succ_of_intro_pairStep g h hnr.2.1 hcb.1 hcb.2.1 hg with
              hr | hr | hr | hr
            · exact Or.inr (Or.inl
                (GenChain.asLoanCancel?_isSome_of_pairStep_cons g h t' hr))
            · exact absurd hr hhi
            · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl hr))))
            · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl hr)))))

/-- `LastIsIntroC` implies §5's `LastIsIntro`, hence coverage. -/
theorem lastIsIntroC_lastIsIntro : {a b : Value} →
    (c : GenChain D Δ Γ p a b) → GenChain.AllCovBase c →
    GenChain.LastIsIntroC c → LastIsIntro c
  | _, _, .single g, hcb, h => cls_intro_lastIsIntro g hcb h
  | _, _, .cons _ t, hcb, h => lastIsIntroC_lastIsIntro t hcb.2 h

/-- ✅ …and therefore **covered, or a gate is present**. -/
theorem intro_covered {a b : Value} (c : GenChain D Δ Γ p a b) (hnr : c.NoRefl)
    (hcb : GenChain.AllCovBase c) (hsi : GenChain.SomeIntro c) :
    c.asMutLoanSame?.isSome = true ∨ c.asShrLoanRight?.isSome = true ∨
      c.asLoanCancel?.isSome = true ∨ GenChain.SomeGate c := by
  rcases intro_walk c hnr hcb hsi with hh | hs | hgt
  · rcases chain_covered_of_lastIsIntro c
      (lastIsIntroC_lastIsIntro c hcb hh) with h | h
    · exact Or.inl h
    · exact Or.inr (Or.inl h)
  · exact Or.inr (Or.inr (Or.inl hs))
  · exact Or.inr (Or.inr (Or.inr hgt))

end IntroWalk

/-! ## §7 — **§68.7, assembled**

§68.7's five bullets, combined into one statement.  Its conclusion was:

> On covariant `base` chains the residue is precisely (i) the last element being
> a gate (`G` or `G′`) with `forgetBack` unable to cross some earlier element —
> *row 4* — and (ii) `composeAdt`/`composeField`'s own side conditions.
> Nothing else.

What is proved below is that, **and only that, with (i) weakened to "the chain
holds a gate *anywhere*"**.  ⚠ The strengthening from "somewhere" to "last" is
*not* proved here and is not free: it needs the `G`/`G′` successor rows, and the
`(G, C)` contraction they hand to needs `D.WellFormed` and endpoint
well-formedness (`Gen.pairContract?` is a `dite` on exactly those two).  See
§73.8. -/

section Assembled
variable {p : Variance}

/-- The twelve chain views `composeFuel` consults on a covariant `base` chain —
    its guards, minus the three forget-back-gated ones (`composeMutLoanRight`,
    `composeForgetGate`, `composeForgetGateContra`/`Inv`), which are row 4. -/
def _root_.BorrowCheck.BC.GenChain.CoveredC {D : DeclCtx} {Δ : TyVarCtx}
    {Γ : LftCtx} {p : Variance} {a b : Value} (c : GenChain D Δ Γ p a b)
    (hnr : c.NoRefl) : Prop :=
  (c.asBox? hnr).isSome = true ∨ (c.asTuple? hnr).isSome = true ∨
  c.asMutLoan?.isSome = true ∨ c.asShrLoan?.isSome = true ∨
  c.asMutBorrow?.isSome = true ∨ c.asShrBorrow?.isSome = true ∨
  c.asAdtHeader?.isSome = true ∨
  c.asMutLoanSame?.isSome = true ∨ c.asShrLoanRight?.isSome = true ∨
  c.asMutLoanDeadLeft?.isSome = true ∨ c.asShrLoanDeadLeft?.isSome = true ∨
  c.asLoanCancel?.isSome = true

/-- A covariant `base` element of a `NoRefl` chain that is not an `I`, an `E`,
    a `G` or a `G′` **is a structural comparison**.  Nineteen arms — the
    partition of §68.6's table into `C ∪ I ∪ E ∪ G ∪ G′`, machine-checked. -/
theorem fam_isSome_of_not_special {a b : Value} (g : Gen D Δ Γ p a b)
    (hnr : g.isRefl? = none) (hcb : g.IsCovBase)
    (he : ¬ (g.cls? = some Cls.elim)) (hi : ¬ (g.cls? = some Cls.intro))
    (hga : ¬ (g.cls? = some Cls.gate)) (hgr : ¬ (g.cls? = some Cls.gateR)) :
    g.fam?.isSome = true := by
  cases g with
  | subst _ _ _ _ _ _ _ _ _ _ _ _ _ => exact absurd hcb id
  | declSub _ _ _ _ _ _ _ _ _ _ _ _ _ => exact absurd hcb id
  | flip _ => exact absurd hcb id
  | both _ _ => exact absurd hcb id
  | base hg0 =>
      cases hg0 with
      | contravariant _ => exact absurd hcb id
      | invariant _ _ => exact absurd hcb id
      | covariant g0 =>
          cases g0 with
          | refl _ => exact absurd hnr (by simp [Gen.isRefl?])
          | box _ _ _ => rfl
          | tuple _ _ _ _ => rfl
          | mutLoan _ _ _ _ => rfl
          | shrLoan _ _ _ _ => rfl
          | mutBorrow _ _ _ _ _ => rfl
          | shrBorrow _ _ _ _ => rfl
          | adt _ _ _ _ _ _ => rfl
          | cons _ _ _ _ _ => rfl
          | consAdt _ _ _ _ _ _ _ _ => rfl
          | adtStruct _ _ _ _ _ _ _ _ => rfl
          | mutLoanSame _ _ _ => exact absurd rfl hi
          | shrLoanRight _ _ _ => exact absurd rfl hi
          | mutLoanDeadLeft _ _ _ _ => exact absurd rfl he
          | shrLoanDeadLeft _ _ _ _ => exact absurd rfl he
          | bot _ _ _ _ => exact absurd rfl hga
          | mutBorrowDeadRight _ _ _ _ _ => exact absurd rfl hga
          | shrBorrowDeadRight _ _ _ _ => exact absurd rfl hga
          | mutLoanRight _ _ _ _ => exact absurd rfl hgr

/-- …lifted to a chain: **no `I`, no `E`, no gate ⇒ all-`C`**. -/
theorem allComparison_of_not_special : {a b : Value} →
    (c : GenChain D Δ Γ p a b) → c.NoRefl → GenChain.AllCovBase c →
    ¬ GenChain.SomeElim c → ¬ GenChain.SomeIntro c → ¬ GenChain.SomeGate c →
    GenChain.AllComparison c
  | _, _, .single g, hnr, hcb, he, hi, hg =>
      fam_isSome_of_not_special g hnr hcb he hi
        (fun h => hg (Or.inl h)) (fun h => hg (Or.inr h))
  | _, _, .cons g t, hnr, hcb, he, hi, hg =>
      ⟨fam_isSome_of_not_special g hnr.1 hcb.1 (fun h => he (Or.inl h))
          (fun h => hi (Or.inl h)) (fun h => hg (Or.inl h))
          (fun h => hg (Or.inr (Or.inl h))),
        allComparison_of_not_special t hnr.2 hcb.2 (fun h => he (Or.inr h))
          (fun h => hi (Or.inr h)) (fun h => hg (Or.inr (Or.inr h)))⟩

/-- ✅ **§68.7, assembled and machine-checked.**

    On a `NoRefl` chain every element of which is a covariant `base`, either one
    of the twelve non-gated chain views fires — so `composeFuel`'s fallback is
    unreachable — or the chain **holds a gate**.

    Read against §68.7's own conclusion: the residue is the gate row (row 4) and
    nothing else.  ⚠ Residue (ii), `composeAdt`'s folded-endpoint `dite` and
    `composeField`'s `hsp`, sits *behind* `c.asAdtHeader?` firing and is
    untouched by this theorem. -/
theorem covBase_covered_or_gate {a b : Value} (c : GenChain D Δ Γ p a b)
    (hnr : c.NoRefl) (hcb : GenChain.AllCovBase c) :
    GenChain.CoveredC c hnr ∨ GenChain.SomeGate c := by
  by_cases hga : GenChain.SomeGate c
  · exact Or.inr hga
  by_cases he : GenChain.SomeElim c
  · rcases elim_covered c hnr hcb he with h | h | h
    · exact Or.inl (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr
        (Or.inr (Or.inr (Or.inl h))))))))))
    · exact Or.inl (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr
        (Or.inr (Or.inr (Or.inr (Or.inl h)))))))))))
    · exact Or.inl (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr
        (Or.inr (Or.inr (Or.inr (Or.inr h)))))))))))
  by_cases hi : GenChain.SomeIntro c
  · rcases intro_covered c hnr hcb hi with h | h | h | h
    · exact Or.inl (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr
        (Or.inl h))))))))
    · exact Or.inl (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr
        (Or.inr (Or.inl h)))))))))
    · exact Or.inl (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr
        (Or.inr (Or.inr (Or.inr (Or.inr h)))))))))))
    · exact Or.inr h
  · rcases allComparison_covered c hnr
      (allComparison_of_not_special c hnr hcb he hi hga) with
      h | h | h | h | h | h | h
    · exact Or.inl (Or.inl h)
    · exact Or.inl (Or.inr (Or.inl h))
    · exact Or.inl (Or.inr (Or.inr (Or.inl h)))
    · exact Or.inl (Or.inr (Or.inr (Or.inr (Or.inl h))))
    · exact Or.inl (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h)))))
    · exact Or.inl (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h))))))
    · exact Or.inl (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr
        (Or.inl h)))))))

end Assembled

/-! ## §8 — the position-general `(G′, C)` lemma

§73.8(c) item (3) recorded, as the one *unknown* in the strengthening of
`covBase_covered_or_gate` from "a gate is present" to "the last element is a
gate":

> ⚠ **The `(G′, C)` reading is stated only for a two-element chain with the gate
> first.**  `GenChain.asMutLoanRight?_isSome_gateThenCompare`
> (`ForgetBack.lean:1150`) is `rfl` on `.cons (gate) (.single (mutLoan …))` —
> literally that shape.  There is **no position-general form**, and
> `GenChain.asMutLoanRight?` reads the chain's *last* element, so an interior
> `(G′, C)` is not obviously claimed by it at all.

⚠ **That reading of the definition is wrong, and the lemma is TRUE.**  Reading
`GenChain.asMutLoanRight?`'s body (`MutLoanRight.lean:216`) rather than its two
existing lemmas:

```
| .cons g t =>
    match t.asMutLoanRight? with
    | some w => …                                   -- (i) prepend anything
    | none =>
        match g.asMutLoanRightLast?, t.asMutLoan? with
        | some wg, some wt => …                     -- (ii) §64.3's alternative
        | _, _ => none
```

Alternative (ii) does **not** ask the gate to be the chain's first element — it
asks it to be the first element *of the sub-chain the recursion has reached*.
And alternative (i) re-prepends an arbitrary front unconditionally, which is
already recorded as `GenChain.asMutLoanRight?_isSome_cons`.  So the view fires
on **any** chain of the form `pre ++ [G′] ++ C-mutLoan*`, at any position of the
gate.  What is genuinely required is not that the gate be first, but that
**everything after it be a structural `Subtype-MutableLoan` comparison** — which
is exactly the hypothesis the last-gate analysis of §9 supplies.

`…_isSome_gateThenCompare` is therefore the two-element instance of §8.1, not
the general statement. -/

section GateGeneral
variable {p : Variance}

/-- ✅ **§73.8(c) item (3), settled positively — the position-general `(G′, C)`
    lemma.**  A gate immediately followed by a structural mutable-loan
    comparison **chain** of any length is seen by `GenChain.asMutLoanRight?`.

    ⚠ Not `rfl`: `Gen.asMutLoanRightLast?` goes through `descMutLoanRight?`,
    which `subst`s its endpoint equation, so the two answers have to be `cases`d
    open before the outer `match` reduces. -/
theorem GenChain.asMutLoanRight?_isSome_gateCons {a m b : Value}
    (g : Gen D Δ Γ .covariant a m) (t : GenChain D Δ Γ .covariant m b)
    (hg : g.asMutLoanRightLast?.isSome = true)
    (ht : t.asMutLoan?.isSome = true) :
    (GenChain.asMutLoanRight? (GenChain.cons g t)).isSome = true := by
  simp only [GenChain.asMutLoanRight?]
  cases hc : t.asMutLoanRight? with
  | some w => rfl
  | none =>
      cases hwg : g.asMutLoanRightLast? with
      | none => rw [hwg] at hg; exact absurd hg (by simp)
      | some wg =>
          cases hwt : t.asMutLoan? with
          | none => rw [hwt] at ht; exact absurd ht (by simp)
          | some wt => rfl

/-! ### §8.2 — the three gate-successor rows, in class form

§73.8(c) item (1): "three more table readings — `LeftShape_bot`,
`LeftShape_mutBorrow`, `LeftShape_shrBorrow` in class form.  These are free."
They are; here they are.  The fourth row a gate needs — `succ(mutLoan)`, for
`G′` — is already `cls_of_leftShape_mutLoan` in §4. -/

/-- `succ(bot)` in class form: `I ∪ G ∪ G′` — ⚠ **no comparison at all**.
    `Subtype-Bot` concludes at `⊥τ`, and no structural congruence admits a `⊥`
    left endpoint, so a `bot` gate is *never* followed by a `C`. -/
theorem cls_of_leftShape_bot {a b : Value} (h₀ : SubtypeT D Δ Γ a b)
    (hl : SubtypeT.LeftShape_bot h₀) :
    h₀.cls? = none ∨ h₀.cls? = some Cls.intro ∨
      h₀.cls? = some Cls.gate ∨ h₀.cls? = some Cls.gateR := by
  cases h₀ with
  | refl _ => exact Or.inl rfl
  | box _ _ _ => exact absurd hl id
  | tuple _ _ _ _ => exact absurd hl id
  | mutLoan _ _ _ _ => exact absurd hl id
  | shrLoan _ _ _ _ => exact absurd hl id
  | mutBorrow _ _ _ _ _ => exact absurd hl id
  | shrBorrow _ _ _ _ => exact absurd hl id
  | bot _ _ _ _ => exact Or.inr (Or.inr (Or.inl rfl))
  | mutBorrowDeadRight _ _ _ _ _ => exact Or.inr (Or.inr (Or.inl rfl))
  | shrBorrowDeadRight _ _ _ _ => exact Or.inr (Or.inr (Or.inl rfl))
  | mutLoanDeadLeft _ _ _ _ => exact absurd hl id
  | shrLoanDeadLeft _ _ _ _ => exact absurd hl id
  | mutLoanRight _ _ _ _ => exact Or.inr (Or.inr (Or.inr rfl))
  | mutLoanSame _ _ _ => exact Or.inr (Or.inl rfl)
  | shrLoanRight _ _ _ => exact Or.inr (Or.inl rfl)
  | adt _ _ _ _ _ _ => exact absurd hl id
  | cons _ _ _ _ _ => exact absurd hl id
  | consAdt _ _ _ _ _ _ _ _ => exact absurd hl id
  | adtStruct _ _ _ _ _ _ _ _ => exact absurd hl id

/-- `succ(mutBorrow)` in class form: `{C-mutBorrow} ∪ I ∪ G ∪ G′`.
    ⚠ In particular **never an `E`** — the eliminations read a *loan* left
    endpoint. -/
theorem cls_of_leftShape_mutBorrow {a b : Value} (h₀ : SubtypeT D Δ Γ a b)
    (hl : SubtypeT.LeftShape_mutBorrow h₀) :
    h₀.cls? = none ∨ h₀.cls? = some (Cls.cmp Fam.mutBorrow) ∨
      h₀.cls? = some Cls.intro ∨ h₀.cls? = some Cls.gate ∨
      h₀.cls? = some Cls.gateR := by
  cases h₀ with
  | refl _ => exact Or.inl rfl
  | box _ _ _ => exact absurd hl id
  | tuple _ _ _ _ => exact absurd hl id
  | mutLoan _ _ _ _ => exact absurd hl id
  | shrLoan _ _ _ _ => exact absurd hl id
  | mutBorrow _ _ _ _ _ => exact Or.inr (Or.inl rfl)
  | shrBorrow _ _ _ _ => exact absurd hl id
  | bot _ _ _ _ => exact Or.inr (Or.inr (Or.inr (Or.inl rfl)))
  | mutBorrowDeadRight _ _ _ _ _ =>
      exact Or.inr (Or.inr (Or.inr (Or.inl rfl)))
  | shrBorrowDeadRight _ _ _ _ => exact Or.inr (Or.inr (Or.inr (Or.inl rfl)))
  | mutLoanDeadLeft _ _ _ _ => exact absurd hl id
  | shrLoanDeadLeft _ _ _ _ => exact absurd hl id
  | mutLoanRight _ _ _ _ => exact Or.inr (Or.inr (Or.inr (Or.inr rfl)))
  | mutLoanSame _ _ _ => exact Or.inr (Or.inr (Or.inl rfl))
  | shrLoanRight _ _ _ => exact Or.inr (Or.inr (Or.inl rfl))
  | adt _ _ _ _ _ _ => exact absurd hl id
  | cons _ _ _ _ _ => exact absurd hl id
  | consAdt _ _ _ _ _ _ _ _ => exact absurd hl id
  | adtStruct _ _ _ _ _ _ _ _ => exact absurd hl id

/-- `succ(shrBorrow)` in class form: `{C-shrBorrow} ∪ I ∪ G ∪ G′`. -/
theorem cls_of_leftShape_shrBorrow {a b : Value} (h₀ : SubtypeT D Δ Γ a b)
    (hl : SubtypeT.LeftShape_shrBorrow h₀) :
    h₀.cls? = none ∨ h₀.cls? = some (Cls.cmp Fam.shrBorrow) ∨
      h₀.cls? = some Cls.intro ∨ h₀.cls? = some Cls.gate ∨
      h₀.cls? = some Cls.gateR := by
  cases h₀ with
  | refl _ => exact Or.inl rfl
  | box _ _ _ => exact absurd hl id
  | tuple _ _ _ _ => exact absurd hl id
  | mutLoan _ _ _ _ => exact absurd hl id
  | shrLoan _ _ _ _ => exact absurd hl id
  | mutBorrow _ _ _ _ _ => exact absurd hl id
  | shrBorrow _ _ _ _ => exact Or.inr (Or.inl rfl)
  | bot _ _ _ _ => exact Or.inr (Or.inr (Or.inr (Or.inl rfl)))
  | mutBorrowDeadRight _ _ _ _ _ =>
      exact Or.inr (Or.inr (Or.inr (Or.inl rfl)))
  | shrBorrowDeadRight _ _ _ _ => exact Or.inr (Or.inr (Or.inr (Or.inl rfl)))
  | mutLoanDeadLeft _ _ _ _ => exact absurd hl id
  | shrLoanDeadLeft _ _ _ _ => exact absurd hl id
  | mutLoanRight _ _ _ _ => exact Or.inr (Or.inr (Or.inr (Or.inr rfl)))
  | mutLoanSame _ _ _ => exact Or.inr (Or.inr (Or.inl rfl))
  | shrLoanRight _ _ _ => exact Or.inr (Or.inr (Or.inl rfl))
  | adt _ _ _ _ _ _ => exact absurd hl id
  | cons _ _ _ _ _ => exact absurd hl id
  | consAdt _ _ _ _ _ _ _ _ => exact absurd hl id
  | adtStruct _ _ _ _ _ _ _ _ => exact absurd hl id

/-! ### §8.3 — §68.6's **third** fact: what may follow a gate

The mirror of `pred_of_elim` / `succ_of_intro`, for the gates.  §68.6's table
never stated it; §68.7 used it implicitly in bullets 3 and 4. -/

/-- ✅ **The gate successor row.**  A `G` or `G′` is followed by a member of
    `I ∪ G ∪ G′ ∪ E ∪ {C-mutLoan, C-mutBorrow, C-shrBorrow}`, and the
    comparison options are **tied to the gate**: only a `G′` may be followed by
    a `C`-mutLoan, only a `G` by a borrow congruence.

    ⚠ The `bot` gate contributes **no** comparison successor at all
    (`cls_of_leftShape_bot`), which is what makes the last-gate analysis of §9
    terminate without a third contraction. -/
theorem succ_of_gate {a m b : Value} (g₀ : SubtypeT D Δ Γ a m)
    (h₀ : SubtypeT D Δ Γ m b)
    (hg : g₀.cls? = some Cls.gate ∨ g₀.cls? = some Cls.gateR) :
    h₀.cls? = none ∨ h₀.cls? = some Cls.intro ∨
      h₀.cls? = some Cls.gate ∨ h₀.cls? = some Cls.gateR ∨
      h₀.cls? = some Cls.elim ∨
      (g₀.cls? = some Cls.gateR ∧ h₀.cls? = some (Cls.cmp Fam.mutLoan)) ∨
      (g₀.cls? = some Cls.gate ∧
        (h₀.cls? = some (Cls.cmp Fam.mutBorrow) ∨
          h₀.cls? = some (Cls.cmp Fam.shrBorrow))) := by
  cases g₀ with
  | bot _ hv' _ _ =>
      rcases cls_of_leftShape_bot h₀
        (SubtypeT.LeftShape_bot_of _ h₀ hv') with h | h | h | h
      · exact Or.inl h
      · exact Or.inr (Or.inl h)
      · exact Or.inr (Or.inr (Or.inl h))
      · exact Or.inr (Or.inr (Or.inr (Or.inl h)))
  | mutBorrowDeadRight hv' _ _ _ _ =>
      rcases cls_of_leftShape_mutBorrow h₀
        (SubtypeT.LeftShape_mutBorrow_of _ _ _ h₀ hv') with h | h | h | h | h
      · exact Or.inl h
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr
          ⟨rfl, Or.inl h⟩)))))
      · exact Or.inr (Or.inl h)
      · exact Or.inr (Or.inr (Or.inl h))
      · exact Or.inr (Or.inr (Or.inr (Or.inl h)))
  | shrBorrowDeadRight hv' _ _ _ =>
      rcases cls_of_leftShape_shrBorrow h₀
        (SubtypeT.LeftShape_shrBorrow_of _ _ h₀ hv') with h | h | h | h | h
      · exact Or.inl h
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr
          ⟨rfl, Or.inr h⟩)))))
      · exact Or.inr (Or.inl h)
      · exact Or.inr (Or.inr (Or.inl h))
      · exact Or.inr (Or.inr (Or.inr (Or.inl h)))
  | mutLoanRight _ hv' _ _ =>
      rcases cls_of_leftShape_mutLoan h₀
        (SubtypeT.LeftShape_mutLoan_of _ _ h₀ hv') with h | h | h | h | h | h
      · exact Or.inl h
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, h⟩)))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h))))
      · exact Or.inr (Or.inl h)
      · exact Or.inr (Or.inr (Or.inl h))
      · exact Or.inr (Or.inr (Or.inr (Or.inl h)))
  | refl _ => exact absurd hg (by simp [SubtypeT.cls?])
  | box _ _ _ => exact absurd hg (by simp [SubtypeT.cls?])
  | tuple _ _ _ _ => exact absurd hg (by simp [SubtypeT.cls?])
  | mutLoan _ _ _ _ => exact absurd hg (by simp [SubtypeT.cls?])
  | shrLoan _ _ _ _ => exact absurd hg (by simp [SubtypeT.cls?])
  | mutBorrow _ _ _ _ _ => exact absurd hg (by simp [SubtypeT.cls?])
  | shrBorrow _ _ _ _ => exact absurd hg (by simp [SubtypeT.cls?])
  | mutLoanDeadLeft _ _ _ _ => exact absurd hg (by simp [SubtypeT.cls?])
  | shrLoanDeadLeft _ _ _ _ => exact absurd hg (by simp [SubtypeT.cls?])
  | mutLoanSame _ _ _ => exact absurd hg (by simp [SubtypeT.cls?])
  | shrLoanRight _ _ _ => exact absurd hg (by simp [SubtypeT.cls?])
  | adt _ _ _ _ _ _ => exact absurd hg (by simp [SubtypeT.cls?])
  | cons _ _ _ _ _ => exact absurd hg (by simp [SubtypeT.cls?])
  | consAdt _ _ _ _ _ _ _ _ => exact absurd hg (by simp [SubtypeT.cls?])
  | adtStruct _ _ _ _ _ _ _ _ => exact absurd hg (by simp [SubtypeT.cls?])

/-! ### §8.4 — the `(G, C)` contraction, position-generally

§73.8(c) item (2).  `Gen.pairContract?` is a `dite` on exactly
`D.WellFormed ∧ a.WellFormed D Δ` (`Step/Loans.lean:3172`), where `a` is the
*pair's* left endpoint — for an interior pair, not the chain's.  §73.8(c) called
propagating it "a second induction the statement does not currently carry" and
stopped there.  ⚠ It is not an induction: `GenChain.wellFormed_mid`
(`SubtypeTGen.lean:502`) already exists and is exactly the propagation step, so
carrying `hwa` down the chain recursion of §9 costs one rewrite per `cons`. -/

/-- **A `G` followed by a borrow congruence contracts** — from the *classes*,
    not from a fixed pair of constructors.  The `bot` gate is impossible here:
    its right endpoint is `⊥τ` and no congruence reads one. -/
theorem SubtypeT.pairContract?_isSome_of_gate_cmp {a m b : Value}
    (hD : D.WellFormed) (hwa : a.WellFormed D Δ)
    (g₀ : SubtypeT D Δ Γ a m) (h₀ : SubtypeT D Δ Γ m b)
    (hg : g₀.cls? = some Cls.gate)
    (hh : h₀.cls? = some (Cls.cmp Fam.mutBorrow) ∨
      h₀.cls? = some (Cls.cmp Fam.shrBorrow)) :
    (SubtypeT.pairContract? hD hwa g₀ h₀).isSome = true := by
  cases g₀ with
  | bot _ hv' _ _ =>
      rcases cls_of_leftShape_bot h₀
        (SubtypeT.LeftShape_bot_of _ h₀ hv') with h | h | h | h
      · rcases hh with hc | hc
        · exact absurd (h.symm.trans hc) (by simp)
        · exact absurd (h.symm.trans hc) (by simp)
      · rcases hh with hc | hc
        · exact absurd (h.symm.trans hc) (by simp)
        · exact absurd (h.symm.trans hc) (by simp)
      · rcases hh with hc | hc
        · exact absurd (h.symm.trans hc) (by simp)
        · exact absurd (h.symm.trans hc) (by simp)
      · rcases hh with hc | hc
        · exact absurd (h.symm.trans hc) (by simp)
        · exact absurd (h.symm.trans hc) (by simp)
  | mutBorrowDeadRight hv' hd hf hpc hc =>
      subst hv'
      cases h₀ with
      | mutBorrow hw hw' hle hp hcc =>
          injection hw with hα hτp hτc
          subst hα; subst hτp; subst hτc; subst hw'
          exact SubtypeT.pairContract?_isSome_mutBorrowMirror hD hwa hd hf hpc
            hc hle hp hcc
      | shrBorrow hw _ _ _ => exact absurd hw (by simp)
      | refl _ => exact absurd hh (by simp [SubtypeT.cls?])
      | box _ _ _ => exact absurd hh (by simp [SubtypeT.cls?])
      | tuple _ _ _ _ => exact absurd hh (by simp [SubtypeT.cls?])
      | mutLoan _ _ _ _ => exact absurd hh (by simp [SubtypeT.cls?])
      | shrLoan _ _ _ _ => exact absurd hh (by simp [SubtypeT.cls?])
      | bot _ _ _ _ => exact absurd hh (by simp [SubtypeT.cls?])
      | mutBorrowDeadRight _ _ _ _ _ =>
          exact absurd hh (by simp [SubtypeT.cls?])
      | shrBorrowDeadRight _ _ _ _ => exact absurd hh (by simp [SubtypeT.cls?])
      | mutLoanDeadLeft _ _ _ _ => exact absurd hh (by simp [SubtypeT.cls?])
      | shrLoanDeadLeft _ _ _ _ => exact absurd hh (by simp [SubtypeT.cls?])
      | mutLoanRight _ _ _ _ => exact absurd hh (by simp [SubtypeT.cls?])
      | mutLoanSame _ _ _ => exact absurd hh (by simp [SubtypeT.cls?])
      | shrLoanRight _ _ _ => exact absurd hh (by simp [SubtypeT.cls?])
      | adt _ _ _ _ _ _ => exact absurd hh (by simp [SubtypeT.cls?])
      | cons _ _ _ _ _ => exact absurd hh (by simp [SubtypeT.cls?])
      | consAdt _ _ _ _ _ _ _ _ => exact absurd hh (by simp [SubtypeT.cls?])
      | adtStruct _ _ _ _ _ _ _ _ => exact absurd hh (by simp [SubtypeT.cls?])
  | shrBorrowDeadRight hv' hd hf hc =>
      subst hv'
      cases h₀ with
      | shrBorrow hw hw' hle hss =>
          injection hw with hα hτ
          subst hα; subst hτ; subst hw'
          exact SubtypeT.pairContract?_isSome_shrBorrowMirror hD hwa hd hf hc
            hle hss
      | mutBorrow hw _ _ _ _ => exact absurd hw (by simp)
      | refl _ => exact absurd hh (by simp [SubtypeT.cls?])
      | box _ _ _ => exact absurd hh (by simp [SubtypeT.cls?])
      | tuple _ _ _ _ => exact absurd hh (by simp [SubtypeT.cls?])
      | mutLoan _ _ _ _ => exact absurd hh (by simp [SubtypeT.cls?])
      | shrLoan _ _ _ _ => exact absurd hh (by simp [SubtypeT.cls?])
      | bot _ _ _ _ => exact absurd hh (by simp [SubtypeT.cls?])
      | mutBorrowDeadRight _ _ _ _ _ =>
          exact absurd hh (by simp [SubtypeT.cls?])
      | shrBorrowDeadRight _ _ _ _ => exact absurd hh (by simp [SubtypeT.cls?])
      | mutLoanDeadLeft _ _ _ _ => exact absurd hh (by simp [SubtypeT.cls?])
      | shrLoanDeadLeft _ _ _ _ => exact absurd hh (by simp [SubtypeT.cls?])
      | mutLoanRight _ _ _ _ => exact absurd hh (by simp [SubtypeT.cls?])
      | mutLoanSame _ _ _ => exact absurd hh (by simp [SubtypeT.cls?])
      | shrLoanRight _ _ _ => exact absurd hh (by simp [SubtypeT.cls?])
      | adt _ _ _ _ _ _ => exact absurd hh (by simp [SubtypeT.cls?])
      | cons _ _ _ _ _ => exact absurd hh (by simp [SubtypeT.cls?])
      | consAdt _ _ _ _ _ _ _ _ => exact absurd hh (by simp [SubtypeT.cls?])
      | adtStruct _ _ _ _ _ _ _ _ => exact absurd hh (by simp [SubtypeT.cls?])
  | refl _ => exact absurd hg (by simp [SubtypeT.cls?])
  | box _ _ _ => exact absurd hg (by simp [SubtypeT.cls?])
  | tuple _ _ _ _ => exact absurd hg (by simp [SubtypeT.cls?])
  | mutLoan _ _ _ _ => exact absurd hg (by simp [SubtypeT.cls?])
  | shrLoan _ _ _ _ => exact absurd hg (by simp [SubtypeT.cls?])
  | mutBorrow _ _ _ _ _ => exact absurd hg (by simp [SubtypeT.cls?])
  | shrBorrow _ _ _ _ => exact absurd hg (by simp [SubtypeT.cls?])
  | mutLoanDeadLeft _ _ _ _ => exact absurd hg (by simp [SubtypeT.cls?])
  | shrLoanDeadLeft _ _ _ _ => exact absurd hg (by simp [SubtypeT.cls?])
  | mutLoanRight _ _ _ _ => exact absurd hg (by simp [SubtypeT.cls?])
  | mutLoanSame _ _ _ => exact absurd hg (by simp [SubtypeT.cls?])
  | shrLoanRight _ _ _ => exact absurd hg (by simp [SubtypeT.cls?])
  | adt _ _ _ _ _ _ => exact absurd hg (by simp [SubtypeT.cls?])
  | cons _ _ _ _ _ => exact absurd hg (by simp [SubtypeT.cls?])
  | consAdt _ _ _ _ _ _ _ _ => exact absurd hg (by simp [SubtypeT.cls?])
  | adtStruct _ _ _ _ _ _ _ _ => exact absurd hg (by simp [SubtypeT.cls?])

end GateGeneral

/-! ## §9 — **the last-gate analysis**: `SomeGate` strengthened to `LastIsGate`

§73.8(c) posed the remaining chain-level gap as

> **`SomeGate c → LastIsGate c ∨ CoveredC c`** — needing (1) three free table
> readings, (2) well-formedness propagation to interior pairs, and (3) a
> position-general `(G′, C)` lemma that **does not exist and may not be true**.

(1) is §8.2, (2) is `GenChain.wellFormed_mid` used below, (3) is §8.1 and it is
**true**.  ⚠ But the statement above is *not* what comes out, and the difference
is not cosmetic: the `(G′, C)` route does not land in `CoveredC`.  It lands in
`GenChain.asMutLoanRight?` — `composeMutLoanRight`'s **first** guard — whose
second guard (`GenChain.mutLoanRightForget?`) is row 4.  So the honest
conclusion carries a fourth alternative, and §9.4 records it.

The engine is that all four of the outcomes below **lift over `cons`**, which is
what makes the induction one step: `asMutLoanSame?` / `asShrLoanRight?` /
`asLoanCancel?` / `asMutLoanRight?` all have unconditional `_isSome_cons`
lemmas, and `LastIsGate` is `cons`-invariant by definition. -/

section LastGate

/-! ### §9.1 — the two `Gen`-level lifts, and `fam?` from `cls?` -/

/-- `cls? = C-F` reads back as `fam? = F`.  Nineteen arms; the two functions are
    defined in parallel, so each comparison arm is one `injection`. -/
theorem cls_cmp_famT {a b : Value} (g₀ : SubtypeT D Δ Γ a b) {F : Fam}
    (h : g₀.cls? = some (Cls.cmp F)) : g₀.fam? = some F := by
  cases g₀ with
  | box _ _ _ => injection h with h1; injection h1 with h2; subst h2; rfl
  | tuple _ _ _ _ => injection h with h1; injection h1 with h2; subst h2; rfl
  | mutLoan _ _ _ _ => injection h with h1; injection h1 with h2; subst h2; rfl
  | shrLoan _ _ _ _ => injection h with h1; injection h1 with h2; subst h2; rfl
  | mutBorrow _ _ _ _ _ =>
      injection h with h1; injection h1 with h2; subst h2; rfl
  | shrBorrow _ _ _ _ =>
      injection h with h1; injection h1 with h2; subst h2; rfl
  | adt _ _ _ _ _ _ =>
      injection h with h1; injection h1 with h2; subst h2; rfl
  | cons _ _ _ _ _ => injection h with h1; injection h1 with h2; subst h2; rfl
  | consAdt _ _ _ _ _ _ _ _ =>
      injection h with h1; injection h1 with h2; subst h2; rfl
  | adtStruct _ _ _ _ _ _ _ _ =>
      injection h with h1; injection h1 with h2; subst h2; rfl
  | refl _ => exact absurd h (by simp [SubtypeT.cls?])
  | mutLoanSame _ _ _ => exact absurd h (by simp [SubtypeT.cls?])
  | shrLoanRight _ _ _ => exact absurd h (by simp [SubtypeT.cls?])
  | mutLoanDeadLeft _ _ _ _ => exact absurd h (by simp [SubtypeT.cls?])
  | shrLoanDeadLeft _ _ _ _ => exact absurd h (by simp [SubtypeT.cls?])
  | bot _ _ _ _ => exact absurd h (by simp [SubtypeT.cls?])
  | mutBorrowDeadRight _ _ _ _ _ => exact absurd h (by simp [SubtypeT.cls?])
  | shrBorrowDeadRight _ _ _ _ => exact absurd h (by simp [SubtypeT.cls?])
  | mutLoanRight _ _ _ _ => exact absurd h (by simp [SubtypeT.cls?])

/-- …as a chain element. -/
theorem Gen.cls_cmp_fam {p : Variance} {a b : Value} (g : Gen D Δ Γ p a b)
    {F : Fam} (h : g.cls? = some (Cls.cmp F)) : g.fam? = some F := by
  cases g with
  | subst _ _ _ _ _ _ _ _ _ _ _ _ _ => exact absurd h (by simp [Gen.cls?])
  | declSub _ _ _ _ _ _ _ _ _ _ _ _ _ => exact absurd h (by simp [Gen.cls?])
  | flip _ => exact absurd h (by simp [Gen.cls?])
  | both _ _ => exact absurd h (by simp [Gen.cls?])
  | base h0 =>
      cases h0 with
      | contravariant _ =>
          exact absurd h (by simp [Gen.cls?, SubtypeVT.cls?])
      | invariant _ _ => exact absurd h (by simp [Gen.cls?, SubtypeVT.cls?])
      | covariant g0 => exact cls_cmp_famT g0 h

/-- §8.3 at the `Gen` level. -/
theorem succ_of_gate_gen {p : Variance} {a m b : Value} (g : Gen D Δ Γ p a m)
    (h : Gen D Δ Γ p m b) (hgb : g.IsCovBase) (hhb : h.IsCovBase)
    (hg : g.cls? = some Cls.gate ∨ g.cls? = some Cls.gateR) :
    h.cls? = none ∨ h.cls? = some Cls.intro ∨
      h.cls? = some Cls.gate ∨ h.cls? = some Cls.gateR ∨
      h.cls? = some Cls.elim ∨
      (g.cls? = some Cls.gateR ∧ h.cls? = some (Cls.cmp Fam.mutLoan)) ∨
      (g.cls? = some Cls.gate ∧
        (h.cls? = some (Cls.cmp Fam.mutBorrow) ∨
          h.cls? = some (Cls.cmp Fam.shrBorrow))) := by
  cases h with
  | subst _ _ _ _ _ _ _ _ _ _ _ _ _ => exact absurd hhb id
  | declSub _ _ _ _ _ _ _ _ _ _ _ _ _ => exact absurd hhb id
  | flip _ => exact absurd hhb id
  | both _ _ => exact absurd hhb id
  | base hh0 =>
      cases g with
      | subst _ _ _ _ _ _ _ _ _ _ _ _ _ => exact absurd hgb id
      | declSub _ _ _ _ _ _ _ _ _ _ _ _ _ => exact absurd hgb id
      | flip _ => exact absurd hgb id
      | both _ _ => exact absurd hgb id
      | base hg0 =>
          cases hg0 with
          | contravariant _ => exact absurd hgb id
          | invariant _ _ => exact absurd hgb id
          | covariant g0 =>
              cases hh0 with
              | covariant h0 => exact succ_of_gate g0 h0 hg

/-- §8.4 at the `Gen` level: the classical guard of `Gen.pairContract?` is
    discharged by `hD` and the **pair's own** left endpoint. -/
theorem Gen.pairContract?_isSome_of_gate_cmp {p : Variance} {a m b : Value}
    (hD : D.WellFormed) (hwa : a.WellFormed D Δ) (g : Gen D Δ Γ p a m)
    (h : Gen D Δ Γ p m b) (hgb : g.IsCovBase) (hhb : h.IsCovBase)
    (hg : g.cls? = some Cls.gate)
    (hh : h.cls? = some (Cls.cmp Fam.mutBorrow) ∨
      h.cls? = some (Cls.cmp Fam.shrBorrow)) :
    (g.pairContract? h).isSome = true := by
  cases h with
  | subst _ _ _ _ _ _ _ _ _ _ _ _ _ => exact absurd hhb id
  | declSub _ _ _ _ _ _ _ _ _ _ _ _ _ => exact absurd hhb id
  | flip _ => exact absurd hhb id
  | both _ _ => exact absurd hhb id
  | base hh0 =>
      cases g with
      | subst _ _ _ _ _ _ _ _ _ _ _ _ _ => exact absurd hgb id
      | declSub _ _ _ _ _ _ _ _ _ _ _ _ _ => exact absurd hgb id
      | flip _ => exact absurd hgb id
      | both _ _ => exact absurd hgb id
      | base hg0 =>
          cases hg0 with
          | contravariant _ => exact absurd hgb id
          | invariant _ _ => exact absurd hgb id
          | covariant g0 =>
              cases hh0 with
              | covariant h0 =>
                  exact Gen.pairContract?_isSome_base hD hwa _ _
                    (SubtypeVT.pairContract?_isSome_covariant hD hwa g0 h0
                      (SubtypeT.pairContract?_isSome_of_gate_cmp hD hwa g0 h0
                        hg hh))

/-- An `Subtype-MutableLoan-Right` element is read by the gated introduction
    view — the `cls?` form of `Gen.asMutLoanRightLast?_isSome_mutLoanRight`. -/
theorem gate_asMutLoanRightLast {p : Variance} {a b : Value}
    (g : Gen D Δ Γ p a b) (hgb : g.IsCovBase) (h : g.cls? = some Cls.gateR) :
    g.asMutLoanRightLast?.isSome = true := by
  cases g with
  | subst _ _ _ _ _ _ _ _ _ _ _ _ _ => exact absurd hgb id
  | declSub _ _ _ _ _ _ _ _ _ _ _ _ _ => exact absurd hgb id
  | flip _ => exact absurd hgb id
  | both _ _ => exact absurd hgb id
  | base h0 =>
      cases h0 with
      | contravariant _ => exact absurd hgb id
      | invariant _ _ => exact absurd hgb id
      | covariant g0 =>
          cases g0 with
          | mutLoanRight hv hv' hsub hfrg =>
              exact Gen.asMutLoanRightLast?_isSome_mutLoanRight hv hv' hsub hfrg
          | refl _ =>
              exact absurd h (by simp [Gen.cls?, SubtypeVT.cls?, SubtypeT.cls?])
          | box _ _ _ =>
              exact absurd h (by simp [Gen.cls?, SubtypeVT.cls?, SubtypeT.cls?])
          | tuple _ _ _ _ =>
              exact absurd h (by simp [Gen.cls?, SubtypeVT.cls?, SubtypeT.cls?])
          | mutLoan _ _ _ _ =>
              exact absurd h (by simp [Gen.cls?, SubtypeVT.cls?, SubtypeT.cls?])
          | shrLoan _ _ _ _ =>
              exact absurd h (by simp [Gen.cls?, SubtypeVT.cls?, SubtypeT.cls?])
          | mutBorrow _ _ _ _ _ =>
              exact absurd h (by simp [Gen.cls?, SubtypeVT.cls?, SubtypeT.cls?])
          | shrBorrow _ _ _ _ =>
              exact absurd h (by simp [Gen.cls?, SubtypeVT.cls?, SubtypeT.cls?])
          | bot _ _ _ _ =>
              exact absurd h (by simp [Gen.cls?, SubtypeVT.cls?, SubtypeT.cls?])
          | mutBorrowDeadRight _ _ _ _ _ =>
              exact absurd h (by simp [Gen.cls?, SubtypeVT.cls?, SubtypeT.cls?])
          | shrBorrowDeadRight _ _ _ _ =>
              exact absurd h (by simp [Gen.cls?, SubtypeVT.cls?, SubtypeT.cls?])
          | mutLoanDeadLeft _ _ _ _ =>
              exact absurd h (by simp [Gen.cls?, SubtypeVT.cls?, SubtypeT.cls?])
          | shrLoanDeadLeft _ _ _ _ =>
              exact absurd h (by simp [Gen.cls?, SubtypeVT.cls?, SubtypeT.cls?])
          | mutLoanSame _ _ _ =>
              exact absurd h (by simp [Gen.cls?, SubtypeVT.cls?, SubtypeT.cls?])
          | shrLoanRight _ _ _ =>
              exact absurd h (by simp [Gen.cls?, SubtypeVT.cls?, SubtypeT.cls?])
          | adt _ _ _ _ _ _ =>
              exact absurd h (by simp [Gen.cls?, SubtypeVT.cls?, SubtypeT.cls?])
          | cons _ _ _ _ _ =>
              exact absurd h (by simp [Gen.cls?, SubtypeVT.cls?, SubtypeT.cls?])
          | consAdt _ _ _ _ _ _ _ _ =>
              exact absurd h (by simp [Gen.cls?, SubtypeVT.cls?, SubtypeT.cls?])
          | adtStruct _ _ _ _ _ _ _ _ =>
              exact absurd h (by simp [Gen.cls?, SubtypeVT.cls?, SubtypeT.cls?])

/-! ### §9.2 — the two chain predicates -/

/-- The chain's **last** element is a gate — §68.7's residue (i), as stated. -/
def _root_.BorrowCheck.BC.GenChain.LastIsGate {D : DeclCtx} {Δ : TyVarCtx}
    {Γ : LftCtx} {p : Variance} :
    {a b : Value} → GenChain D Δ Γ p a b → Prop
  | _, _, .single g => g.cls? = some Cls.gate ∨ g.cls? = some Cls.gateR
  | _, _, .cons _ c => GenChain.LastIsGate c

/-- **The four `cons`-stable outcomes.**  Each of the first three is one of the
    twelve `CoveredC` views; the fourth is `composeMutLoanRight`'s chain guard,
    which is *not* in `CoveredC` because its forgettability half is row 4. -/
def _root_.BorrowCheck.BC.GenChain.GateOut {D : DeclCtx} {Δ : TyVarCtx}
    {Γ : LftCtx} {p : Variance} {a b : Value} (c : GenChain D Δ Γ p a b) :
    Prop :=
  c.asMutLoanSame?.isSome = true ∨ c.asShrLoanRight?.isSome = true ∨
    c.asLoanCancel?.isSome = true ∨ c.asMutLoanRight?.isSome = true ∨
    GenChain.LastIsGate c

/-- ✅ **All four outcomes lift over `cons`.**  This is why §68.7's "walk right
    to the last gate" is not a walk either. -/
theorem gateOut_cons {p : Variance} {a m b : Value} (g : Gen D Δ Γ p a m)
    (t : GenChain D Δ Γ p m b) (h : GenChain.GateOut t) :
    GenChain.GateOut (GenChain.cons g t) := by
  rcases h with h | h | h | h | h
  · exact Or.inl (GenChain.asMutLoanSame?_isSome_cons g t h)
  · exact Or.inr (Or.inl (GenChain.asShrLoanRight?_isSome_cons g t h))
  · exact Or.inr (Or.inr (Or.inl (GenChain.asLoanCancel?_isSome_cons g t h)))
  · exact Or.inr (Or.inr (Or.inr (Or.inl
      (GenChain.asMutLoanRight?_isSome_cons g t h))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr h)))

/-! ### §9.3 — the analysis -/

/-- ✅ **The last-gate analysis, at `covariant`.**  On a `NoRefl` chain of
    covariant `base` elements holding a gate anywhere, either one of the three
    `CoveredC` views `asMutLoanSame?` / `asShrLoanRight?` / `asLoanCancel?`
    fires, or `composeMutLoanRight`'s chain guard fires, or the chain's **last**
    element is a gate.

    The induction is one `cons` step and splits five ways on the element after
    the gate, by §8.3:

    * it is an `E` — then `elim_walk` on the whole chain fires the segment scan,
      because the head of that chain is the gate, not the `E`;
    * it is an `I` — then `intro_walk` on the *suffix* ends at the last element
      (no gate is left to escape to), so the introduction views fire;
    * it is a gate — the induction hypothesis;
    * the gate is a `G′` and it is a `C`-mutLoan — then the suffix is *all*
      `C`-mutLoan by uniformity, and §8.1 fires `asMutLoanRight?`;
    * the gate is a `G` and it is a borrow congruence — then §8.4 contracts the
      pair, and the segment scan fires.

    ⚠ `Subtype-Bot` never reaches the last two: `cls_of_leftShape_bot` has no
    comparison member. -/
theorem gate_gateOut (hD : D.WellFormed) : {a b : Value} →
    (c : GenChain D Δ Γ .covariant a b) → a.WellFormed D Δ → c.NoRefl →
    GenChain.AllCovBase c → GenChain.SomeGate c → GenChain.GateOut c
  | _, _, .single g, _, _, _, hsg => Or.inr (Or.inr (Or.inr (Or.inr hsg)))
  | _, _, .cons g t, hwa, hnr, hcb, hsg => by
      by_cases hsgt : GenChain.SomeGate t
      · exact gateOut_cons g t
          (gate_gateOut hD t (GenChain.wellFormed_mid hD g t hwa) hnr.2 hcb.2
            hsgt)
      have hg : g.cls? = some Cls.gate ∨ g.cls? = some Cls.gateR := by
        rcases hsg with h | h | h
        · exact Or.inl h
        · exact Or.inr h
        · exact absurd h hsgt
      have hnotelim : ¬ (g.cls? = some Cls.elim) := by
        rcases hg with h | h
        · exact fun he => absurd (h.symm.trans he) (by simp)
        · exact fun he => absurd (h.symm.trans he) (by simp)
      by_cases hse : GenChain.SomeElim t
      · rcases elim_walk (GenChain.cons g t) hnr hcb (Or.inr hse) with hh | hh
        · exact absurd hh hnotelim
        · exact Or.inr (Or.inr (Or.inl hh))
      by_cases hsi : GenChain.SomeIntro t
      · rcases intro_walk t hnr.2 hcb.2 hsi with hh | hh | hh
        · rcases chain_covered_of_lastIsIntro (GenChain.cons g t)
            (lastIsIntroC_lastIsIntro (GenChain.cons g t) hcb hh) with h | h
          · exact Or.inl h
          · exact Or.inr (Or.inl h)
        · exact Or.inr (Or.inr (Or.inl
            (GenChain.asLoanCancel?_isSome_cons g t hh)))
        · exact absurd hh hsgt
      · have hall : GenChain.AllComparison t :=
          allComparison_of_not_special t hnr.2 hcb.2 hse hsi hsgt
        obtain ⟨F, hF⟩ := allComparison_uniform t hall
        cases t with
        | single h =>
            rcases succ_of_gate_gen g h hcb.1 hcb.2 hg with
              hc | hc | hc | hc | hc | hc | hc
            · have hs := elem_cls?_isSome h hnr.2 hcb.2
              rw [hc] at hs
              exact absurd hs (by simp)
            · exact absurd hc hsi
            · exact absurd (Or.inl hc) hsgt
            · exact absurd (Or.inr hc) hsgt
            · exact absurd hc hse
            · have hfm : F = Fam.mutLoan :=
                Option.some.inj (hF.symm.trans (Gen.cls_cmp_fam h hc.2))
              subst hfm
              exact Or.inr (Or.inr (Or.inr (Or.inl
                (GenChain.asMutLoanRight?_isSome_gateCons g (GenChain.single h)
                  (gate_asMutLoanRightLast g hcb.1 hc.1)
                  (chain_famView (GenChain.single h) hnr.2 Fam.mutLoan hF)))))
            · exact Or.inr (Or.inr (Or.inl
                (GenChain.asLoanCancel?_isSome_of_pairContract_single g h
                  (Gen.pairContract?_isSome_of_gate_cmp hD hwa g h hcb.1 hcb.2
                    hc.1 hc.2))))
        | cons h t' =>
            rcases succ_of_gate_gen g h hcb.1 hcb.2.1 hg with
              hc | hc | hc | hc | hc | hc | hc
            · have hs := elem_cls?_isSome h hnr.2.1 hcb.2.1
              rw [hc] at hs
              exact absurd hs (by simp)
            · exact absurd (Or.inl hc) hsi
            · exact absurd (Or.inl hc) hsgt
            · exact absurd (Or.inr (Or.inl hc)) hsgt
            · exact absurd (Or.inl hc) hse
            · have hfm : F = Fam.mutLoan :=
                Option.some.inj (hF.1.symm.trans (Gen.cls_cmp_fam h hc.2))
              subst hfm
              exact Or.inr (Or.inr (Or.inr (Or.inl
                (GenChain.asMutLoanRight?_isSome_gateCons g
                  (GenChain.cons h t')
                  (gate_asMutLoanRightLast g hcb.1 hc.1)
                  (chain_famView (GenChain.cons h t') hnr.2 Fam.mutLoan hF)))))
            · exact Or.inr (Or.inr (Or.inl
                (GenChain.asLoanCancel?_isSome_of_pairContract_cons g h t'
                  (Gen.pairContract?_isSome_of_gate_cmp hD hwa g h hcb.1
                    hcb.2.1 hc.1 hc.2))))

/-! ### §9.4 — assembled: **§68.7's residue, as it actually is** -/

/-- A covariant `base` element forces the chain's variance. -/
theorem elem_covariant {p : Variance} {a b : Value} (g : Gen D Δ Γ p a b)
    (hcb : g.IsCovBase) : p = .covariant := by
  cases g with
  | subst _ _ _ _ _ _ _ _ _ _ _ _ _ => exact absurd hcb id
  | declSub _ _ _ _ _ _ _ _ _ _ _ _ _ => exact absurd hcb id
  | flip _ => exact absurd hcb id
  | both _ _ => exact absurd hcb id
  | base h =>
      cases h with
      | covariant _ => rfl
      | contravariant _ => exact absurd hcb id
      | invariant _ _ => exact absurd hcb id

/-- …and so does a chain of them. -/
theorem allCovBase_covariant {p : Variance} : {a b : Value} →
    (c : GenChain D Δ Γ p a b) → GenChain.AllCovBase c → p = .covariant
  | _, _, .single g, hcb => elem_covariant g hcb
  | _, _, .cons g _, hcb => elem_covariant g hcb.1

/-- ✅✅ **§68.7's conclusion, with the residue at the position it claimed.**

    On a `NoRefl` chain of covariant `base` elements with a well-formed left
    endpoint, **one of exactly three things holds**:

    * one of the twelve non-forget-back-gated views fires (`CoveredC`), so
      `composeFuel`'s fallback is unreachable through that guard;
    * `GenChain.asMutLoanRight?` fires — `composeMutLoanRight`'s chain guard;
    * the chain's **last** element is a gate.

    ⚠ This is *stronger* than `covBase_covered_or_gate` ("a gate is present")
    and *weaker* than §73.8(c)'s conjecture `SomeGate → LastIsGate ∨ CoveredC`.
    The middle alternative is real and cannot be dropped: a `G′` in the middle
    of a chain, followed only by `Subtype-MutableLoan` comparisons, is claimed
    by `asMutLoanRight?` (§8.1) and by **none** of the twelve.  §73.8(c)'s
    formulation omitted it because it read `…_isSome_gateThenCompare` as the
    general `(G′, C)` statement rather than as its two-element instance.

    ⚠ What it still does *not* say — and what row 4 is: whether the guard the
    second and third alternatives feed then returns `some`.  Both
    `composeMutLoanRight` and `composeForgetGate` need `forgetBack` to carry a
    `ForgettableT` premise across the elements in front of the gate, and that is
    the open question. -/
theorem covBase_coveredOrLastGate_cov (hD : D.WellFormed) {a b : Value}
    (c : GenChain D Δ Γ .covariant a b) (hwa : a.WellFormed D Δ)
    (hnr : c.NoRefl) (hcb : GenChain.AllCovBase c) :
    GenChain.CoveredC c hnr ∨ c.asMutLoanRight?.isSome = true ∨
      GenChain.LastIsGate c := by
  rcases covBase_covered_or_gate c hnr hcb with h | h
  · exact Or.inl h
  · rcases gate_gateOut hD c hwa hnr hcb h with h | h | h | h | h
    · exact Or.inl (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr
        (Or.inl h))))))))
    · exact Or.inl (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr
        (Or.inr (Or.inl h)))))))))
    · exact Or.inl (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr
        (Or.inr (Or.inr (Or.inr (Or.inr h)))))))))))
    · exact Or.inr (Or.inl h)
    · exact Or.inr (Or.inr h)

/-- …at any variance: `AllCovBase` forces it to be `covariant` anyway. -/
theorem covBase_coveredOrLastGate (hD : D.WellFormed) {p : Variance}
    {a b : Value} (c : GenChain D Δ Γ p a b) (hwa : a.WellFormed D Δ)
    (hnr : c.NoRefl) (hcb : GenChain.AllCovBase c) :
    GenChain.CoveredC c hnr ∨ c.asMutLoanRight?.isSome = true ∨
      GenChain.LastIsGate c := by
  have hp := allCovBase_covariant c hcb
  subst hp
  exact covBase_coveredOrLastGate_cov hD c hwa hnr hcb

end LastGate

/-! ## §10 — ⚠ **the third alternative is NOT removable**

§73.8(c) conjectured the missing statement as

> **`SomeGate c → LastIsGate c ∨ CoveredC c`**

⚠ **That statement is false**, and the witness is the very chain §64.3 was built
for.  On the two-element chain `G′` then `C`-mutLoan — `a ≤ &mut^α τ' ≤ &mut^β
τ''` by `Subtype-MutableLoan-Right` then `Subtype-MutableLoan` — a gate *is*
present, the last element is **not** a gate (it is a comparison), and **all
twelve `CoveredC` views decline**.  What claims it is `asMutLoanRight?`, which
is `composeMutLoanRight`'s guard and is deliberately *outside* `CoveredC`
because its second guard is row 4.

So the correct chain-level residue is the **three**-way one of §9.4, and the
`(G′, C)` row is not a special case of either the covered fragment or the
last-element-gate fragment: it is its own alternative.  This is the same
discipline as `Scratch/LoanGap.lean`'s `the_gap` and
`Scratch/FieldCounterexample.lean`'s `MLt_fails` — the negative is exhibited,
not asserted. -/

section GateCmpWitness

/-- ⚠ `Gen.pairContract?` declines a `(G′, C)` pair **whatever** the classical
    guard decides: `SubtypeT.pairContract?` reads only the two borrow mirrors,
    and `Subtype-MutableLoan-Right` is neither. -/
theorem gateThenCompare_pairContract_none {a τ' τ'' : Value}
    {α β : Option Lifetime} (hsub : SubtypeT D Δ (Γ.kill α) a τ')
    (hfrg : ForgettableT D Δ Γ true a) (hle : LftLe Γ α β)
    (hin : SubtypeT D Δ Γ τ' τ'') :
    Gen.pairContract?
      (Gen.base (Γ := Γ) (p := .covariant) (.covariant
        (SubtypeT.mutLoanRight (v₀ := a) (v₁ := .mutLoan α τ') rfl rfl hsub
          hfrg)))
      (Gen.base (Γ := Γ) (p := .covariant) (.covariant
        (SubtypeT.mutLoan (v₀ := .mutLoan α τ') (v₁ := .mutLoan β τ'') rfl rfl
          hle hin))) = none := by
  simp only [Gen.pairContract?]
  split
  · rfl
  · rfl

/-- ⚠ **§73.8(c)'s conjectured statement, refuted.**  A chain with a gate whose
    last element is *not* a gate and on which **every one of the twelve
    `CoveredC` views answers `none`** — while `GenChain.asMutLoanRight?`, which
    is not one of them, answers `some`.

    Every conjunct but the last two is `rfl`: the chain is two `base` elements
    whose derivations are given by constructor, so each view reduces (§61.3's
    discipline).  `asLoanCancel?` needs the pair facts because
    `Gen.pairContract?` is a classical `dite`. -/
theorem gateThenCompare_refutes_lastGate {a τ' τ'' : Value}
    {α β : Option Lifetime} (hsub : SubtypeT D Δ (Γ.kill α) a τ')
    (hfrg : ForgettableT D Δ Γ true a) (hle : LftLe Γ α β)
    (hin : SubtypeT D Δ Γ τ' τ'') :
    letI g : Gen D Δ Γ .covariant a (.mutLoan α τ') :=
      Gen.base (.covariant
        (SubtypeT.mutLoanRight (v₀ := a) (v₁ := .mutLoan α τ') rfl rfl hsub
          hfrg))
    letI h : Gen D Δ Γ .covariant (.mutLoan α τ') (.mutLoan β τ'') :=
      Gen.base (.covariant
        (SubtypeT.mutLoan (v₀ := .mutLoan α τ') (v₁ := .mutLoan β τ'') rfl rfl
          hle hin))
    letI c : GenChain D Δ Γ .covariant a (.mutLoan β τ'') :=
      GenChain.cons g (GenChain.single h)
    letI hnr : c.NoRefl := ⟨rfl, rfl⟩
    GenChain.SomeGate c ∧ ¬ GenChain.LastIsGate c ∧
      c.asBox? hnr = none ∧ c.asTuple? hnr = none ∧
      c.asMutLoan? = none ∧ c.asShrLoan? = none ∧
      c.asMutBorrow? = none ∧ c.asShrBorrow? = none ∧
      c.asAdtHeader? = none ∧
      c.asMutLoanSame? = none ∧ c.asShrLoanRight? = none ∧
      c.asMutLoanDeadLeft? = none ∧ c.asShrLoanDeadLeft? = none ∧
      c.asLoanCancel? = none ∧
      c.asMutLoanRight?.isSome = true := by
  refine ⟨Or.inr (Or.inl rfl), ?_, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl,
    rfl, rfl, ?_, GenChain.asMutLoanRight?_isSome_gateThenCompare hsub hfrg hle
      hin⟩
  · intro hx
    rcases hx with hx | hx
    · exact absurd hx (by simp [Gen.cls?, SubtypeVT.cls?, SubtypeT.cls?])
    · exact absurd hx (by simp [Gen.cls?, SubtypeVT.cls?, SubtypeT.cls?])
  · show GenChain.asLoanCancel? _ = none
    have hps := (GenChain.gateThenCompare_was_uncovered hsub hfrg hle
      hin).2.2.2
    simp only [GenChain.asLoanCancel?, hps,
      gateThenCompare_pairContract_none hsub hfrg hle hin]

end GateCmpWitness

/-! ## §11 — from "a view fires" to "`composeFuel` does not fall through"

Every coverage theorem in this development, and every one in `Coverage.lean`,
stops at *a view answers `some`*.  `composeFuel`'s fallback is reached only when
every **`composeX`** answers `none`, and that is a strictly stronger condition:
a `composeX` may consult more than one view, or impose a `dite`.

Reading the twelve dispatch cases that `CoveredC` feeds (`SubtypeTCompose.lean`)
settles which is which, and the answer is sharp:

| guard | extra condition beyond the view | |
|---|---|---|
| `asBox?`, `asTuple?` | none | ✅ |
| `asMutLoan?`, `asShrLoan?` | none | ✅ |
| `asMutBorrow?`, `asShrBorrow?` | none | ✅ |
| `asMutLoanSame?`, `asShrLoanRight?` | none | ✅ |
| `asMutLoanDeadLeft?`, `asShrLoanDeadLeft?` | none | ✅ |
| `asLoanCancel?` | none | ✅ |
| `asAdtHeader?` | `composeHeader`, then `composeAdt`'s folded-endpoint `dite` | ⚠ residue (ii) |
| `asMutLoanRight?` | `GenChain.mutLoanRightForget?`, asked **first** | ⚠ row 4 |
| gate at the last element | `GenChain.forgetGateBack?` | ⚠ row 4 |

So **eleven of the twelve are unconditional**.  ⚠ Only **six** of the eleven are
proved below, and the reason the other five are not is §63's `And.rec`
obstruction — its **fifth to ninth** occurrences, and the first ones *inside*
`SubtypeTCompose.lean` itself:

> `composeMutBorrow`, `composeMutLoanSame`, `composeShrLoanRight`,
> `composeMutLoanDeadLeft` and `composeShrLoanDeadLeft` each `obtain` the
> **view's payload** in their `some` branch, and the payload's last component is
> a `Subtype` whose property is a **conjunction**.  Splitting it leaves an
> `And.rec` whose major premise is the match equation's transport, and that term
> is stuck: `(composeX …).isSome` does not reduce to `true` even when the view
> is known to answer `some` and the payload has been split in the same way here.

`composeMutLoan` and `composeShrLoan` do the identical job by **projection**
(`v.2.2.2.2.1`, …) and reduce in one `rfl`.  So the remedy is §63's, verbatim —
rewrite those five bodies to project rather than destructure, a change of
definition body only, with the type untouched.  ⚠ Not done here: it edits a
tracked file on the critical path, and nothing in this module needs it.

`composeShrBorrow` *does* `obtain`, but its payload has **no** `Subtype`
component, so splitting it is pure `PSigma.rec` on a `Type` and reduces; it is
proved below, with the payload split here as well. -/

section ComposeFires
variable {p : Variance} {a b : Value}

theorem composeBox_isSome (hwa : a.WellFormed D Δ) (hwb : b.WellFormed D Δ)
    (c : GenChain D Δ Γ p a b) (hr : c.Reachable) (hf : c.Fresh)
    (w : Normalised c) (rec : ComposeRec D Δ (c.comp₁, c.decl, c.mass))
    (h : (GenChain.asBox? w.1 w.2.2.2.1).isSome = true) :
    (composeBox hwa hwb c hr hf w rec).isSome = true := by
  simp only [composeBox]
  split
  next heq => rw [heq] at h; exact absurd h (by simp)
  next v heq => rfl

theorem composeTuple_isSome (hwa : a.WellFormed D Δ) (hwb : b.WellFormed D Δ)
    (c : GenChain D Δ Γ p a b) (hr : c.Reachable) (hf : c.Fresh)
    (w : Normalised c) (rec : ComposeRec D Δ (c.comp₁, c.decl, c.mass))
    (h : (GenChain.asTuple? w.1 w.2.2.2.1).isSome = true) :
    (composeTuple hwa hwb c hr hf w rec).isSome = true := by
  simp only [composeTuple]
  split
  next heq => rw [heq] at h; exact absurd h (by simp)
  next v heq => rfl

theorem composeMutLoan_isSome (hwa : a.WellFormed D Δ) (hwb : b.WellFormed D Δ)
    (c : GenChain D Δ Γ p a b) (hr : c.Reachable) (hf : c.Fresh)
    (w : Normalised c) (rec : ComposeRec D Δ (c.comp₁, c.decl, c.mass))
    (h : (GenChain.asMutLoan? w.1).isSome = true) :
    (composeMutLoan hwa hwb c hr hf w rec).isSome = true := by
  simp only [composeMutLoan]
  split
  next heq => rw [heq] at h; exact absurd h (by simp)
  next v heq => rfl

theorem composeShrLoan_isSome (hwa : a.WellFormed D Δ) (hwb : b.WellFormed D Δ)
    (c : GenChain D Δ Γ p a b) (hr : c.Reachable) (hf : c.Fresh)
    (w : Normalised c) (rec : ComposeRec D Δ (c.comp₁, c.decl, c.mass))
    (h : (GenChain.asShrLoan? w.1).isSome = true) :
    (composeShrLoan hwa hwb c hr hf w rec).isSome = true := by
  simp only [composeShrLoan]
  split
  next heq => rw [heq] at h; exact absurd h (by simp)
  next v heq => rfl

theorem composeShrBorrow_isSome (hD : D.WellFormed) (hwa : a.WellFormed D Δ)
    (c : GenChain D Δ Γ p a b) (w : Normalised c)
    (h : (GenChain.asShrBorrow? w.1).isSome = true) :
    (composeShrBorrow hD hwa c w).isSome = true := by
  simp only [composeShrBorrow]
  split
  next heq => rw [heq] at h; exact absurd h (by simp)
  next v heq =>
      obtain ⟨α, τa, β, τb, ha, hb, hlft, fss⟩ := v
      rfl

theorem composeLoanCancel_isSome (hwa : a.WellFormed D Δ)
    (hwb : b.WellFormed D Δ) (c : GenChain D Δ Γ p a b) (hr : c.Reachable)
    (hf : c.Fresh) (w : Normalised c)
    (rec : ComposeRec D Δ (c.comp₁, c.decl, c.mass))
    (h : (GenChain.asLoanCancel? w.1).isSome = true) :
    (composeLoanCancel hwa hwb c hr hf w rec).isSome = true := by
  -- `composeLoanCancel` now scans with `asLoanCancelBlk?`, which is **never
  -- weaker** — so the hypothesis transfers and the statement is unchanged.
  have h' := GenChain.asLoanCancelBlk?_isSome_of_asLoanCancel? w.1 h
  simp only [composeLoanCancel]
  split
  next heq => rw [heq] at h'; exact absurd h' (by simp)
  next v heq => rfl

/-! ### §76.1 — the five that `And.rec` blocked, now unblocked

§11 above recorded `composeMutBorrow`, `composeMutLoanSame`,
`composeShrLoanRight`, `composeMutLoanDeadLeft` and `composeShrLoanDeadLeft` as
blocked: each `obtain`ed the view's payload in its `some` branch, and the
payload's last component is a `Subtype` whose property is a **conjunction**, so
splitting it left a stuck `And.rec`.

The remedy §11 recorded — *project, do not destructure* — has now been applied to
those five bodies in `SubtypeTCompose.lean` (types and signatures untouched, so
no call site moved).  With that, all five are the same three lines as every other
lift here, and the dispatch link is **eleven of eleven**. -/

theorem composeMutBorrow_isSome (hwa : a.WellFormed D Δ) (hwb : b.WellFormed D Δ)
    (c : GenChain D Δ Γ p a b) (hr : c.Reachable) (hf : c.Fresh)
    (w : Normalised c) (rec : ComposeRec D Δ (c.comp₁, c.decl, c.mass))
    (h : (GenChain.asMutBorrow? w.1).isSome = true) :
    (composeMutBorrow hwa hwb c hr hf w rec).isSome = true := by
  simp only [composeMutBorrow]
  split
  next heq => rw [heq] at h; exact absurd h (by simp)
  next v heq => rfl

theorem composeMutLoanSame_isSome (hwa : a.WellFormed D Δ)
    (hwb : b.WellFormed D Δ) (c : GenChain D Δ Γ p a b) (hr : c.Reachable)
    (hf : c.Fresh) (w : Normalised c)
    (rec : ComposeRec D Δ (c.comp₁, c.decl, c.mass))
    (h : (GenChain.asMutLoanSame? w.1).isSome = true) :
    (composeMutLoanSame hwa hwb c hr hf w rec).isSome = true := by
  simp only [composeMutLoanSame]
  split
  next heq => rw [heq] at h; exact absurd h (by simp)
  next v heq => rfl

theorem composeShrLoanRight_isSome (hwa : a.WellFormed D Δ)
    (hwb : b.WellFormed D Δ) (c : GenChain D Δ Γ p a b) (hr : c.Reachable)
    (hf : c.Fresh) (w : Normalised c)
    (rec : ComposeRec D Δ (c.comp₁, c.decl, c.mass))
    (h : (GenChain.asShrLoanRight? w.1).isSome = true) :
    (composeShrLoanRight hwa hwb c hr hf w rec).isSome = true := by
  simp only [composeShrLoanRight]
  split
  next heq => rw [heq] at h; exact absurd h (by simp)
  next v heq => rfl

theorem composeMutLoanDeadLeft_isSome (hwa : a.WellFormed D Δ)
    (hwb : b.WellFormed D Δ) (c : GenChain D Δ Γ p a b) (hr : c.Reachable)
    (hf : c.Fresh) (w : Normalised c)
    (rec : ComposeRec D Δ (c.comp₁, c.decl, c.mass))
    (h : (GenChain.asMutLoanDeadLeft? w.1).isSome = true) :
    (composeMutLoanDeadLeft hwa hwb c hr hf w rec).isSome = true := by
  simp only [composeMutLoanDeadLeft]
  split
  next heq => rw [heq] at h; exact absurd h (by simp)
  next v heq => rfl

theorem composeShrLoanDeadLeft_isSome (hwa : a.WellFormed D Δ)
    (hwb : b.WellFormed D Δ) (c : GenChain D Δ Γ p a b) (hr : c.Reachable)
    (hf : c.Fresh) (w : Normalised c)
    (rec : ComposeRec D Δ (c.comp₁, c.decl, c.mass))
    (h : (GenChain.asShrLoanDeadLeft? w.1).isSome = true) :
    (composeShrLoanDeadLeft hwa hwb c hr hf w rec).isSome = true := by
  simp only [composeShrLoanDeadLeft]
  split
  next heq => rw [heq] at h; exact absurd h (by simp)
  next v heq => rfl

end ComposeFires

end Coverage
end BorrowCheck.BC



