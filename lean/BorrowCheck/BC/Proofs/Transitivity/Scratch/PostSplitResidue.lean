/-
  BorrowCheck.BC.Proofs.Transitivity.Scratch.PostSplitResidue —
  **a scratch measurement, not part of the construction.**

  Two things.

  **§1 — is the `NoDeclSub` promotion load-bearing, or merely upstream?**
  Exhibits the fact in the exact form `composeFuel`'s dispatch would consume it.

  **§2 — the covariant residue *of the post-split function*, on the one fragment
  where the development has a coverage theorem.**  `GenChain.mutLoanFragment_covered`
  (`Step/Loans.lean:3947`) covers chains of covariant `base` elements at
  `Subtype-MutableLoan` / `-MutableLoan-Same` / `-MutableLoan-Dead-Left`.
  ⚠ Its fragment predicate `Gen.IsMutLoanRule` is **`False` at `invariant`**
  (`SubtypeVT.IsMutLoanRule` has only a `.covariant` clause) — so the *invariant*
  mutable-loan fragment is **not** covered by it today.

  **Under the split it is** — both halves land in the covariant fragment, and the
  existing theorem fires.  No new arm, no new descent, no rule change.

  Nothing here is imported by `BorrowCheck.BC`.  **No `sorry`**, **no `axiom`**,
  **no `native_decide`**.
-/
import BorrowCheck.BC.Proofs.Transitivity

namespace BorrowCheck.BC
namespace PostSplitResidue

variable {D : DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx}

/-! ## §1 — the promotion, in the form the dispatch would use

`composeFuel` holds `hr : c.Reachable` and runs every arm on `w.1`, the
normalised chain.  `Normalised`'s seventh clause transports every constructor-set
invariant to `w.1`.  So the two compose. -/

/-- ✅ **From `composeFuel`'s own hypotheses**: the *normalised* chain every arm
    actually sees holds no `Gen.declSub`.  This is the applicable form. -/
theorem normalised_no_declSub {p : Variance} {a b : Value}
    {c : GenChain D Δ Γ p a b} (hr : c.Reachable) (w : Normalised c) :
    w.1.AllUses NoDeclSub.NDS :=
  w.2.2.2.2.2.2.2 NoDeclSub.NDS (NoDeclSub.reachable_allUses_noDeclSub_uncond hr)

/-- …and hence the head of the normalised chain is never a `declSub`. -/
theorem normalised_head_no_declSub {p : Variance} {a m b : Value}
    {c : GenChain D Δ Γ p a b} (hr : c.Reachable) (w : Normalised c)
    (g : Gen D Δ Γ p a m) (t : GenChain D Δ Γ p m b)
    (hw : w.1 = GenChain.cons g t) : g.Uses NoDeclSub.NDS := by
  have h := normalised_no_declSub hr w
  rw [hw] at h
  exact h.1

/-! ## §2 — the invariant mutable-loan fragment becomes covered

`Gen.IsMutLoanRule` is `False` on a `base` at `invariant`, because
`SubtypeVT.IsMutLoanRule` has a `.covariant` clause and nothing else.  The
invariant analogue asks for **both** halves to be mutable-loan rules. -/

/-- The invariant analogue of `Gen.IsMutLoanRule`, stated **through the split**:
    both covariant halves are mutable-loan rules.  Phrasing it this way makes it
    flip-insensitive by construction, which is what the reversal needs. -/
def Gen.BothHalvesMutLoan {a b : Value} (g : Gen D Δ Γ .invariant a b) : Prop :=
  (InvSplit.Gen.halvesS g rfl).1.IsMutLoanRule ∧
    (InvSplit.Gen.halvesS g rfl).2.IsMutLoanRule

def GenChain.AllBothHalvesMutLoan :
    {a b : Value} → GenChain D Δ Γ .invariant a b → Prop
  | _, _, .single g => Gen.BothHalvesMutLoan g
  | _, _, .cons g c => Gen.BothHalvesMutLoan g ∧ GenChain.AllBothHalvesMutLoan c

/-- ✅ **A `base` at an invariant mutable-loan pair is in the fragment.**  Its two
    halves are covariant `base`s at those very rules. -/
theorem bothHalvesMutLoan_base {a b : Value}
    (h₀ : SubtypeT D Δ Γ a b) (h₁ : SubtypeT D Δ Γ b a)
    (hr₀ : h₀.IsMutLoanRule) (hr₁ : h₁.IsMutLoanRule) :
    Gen.BothHalvesMutLoan (Gen.base (SubtypeVT.invariant h₀ h₁)) := ⟨hr₀, hr₁⟩

/-- ✅ **Flip-insensitive**: `halvesS` swaps the halves under `flip`. -/
theorem bothHalvesMutLoan_flip {a b : Value} (g : Gen D Δ Γ .invariant a b)
    (h : Gen.BothHalvesMutLoan g) :
    Gen.BothHalvesMutLoan (g.flip : Gen D Δ Γ .invariant b a) := ⟨h.2, h.1⟩

theorem covHalfS_allMutLoanRule :
    {a b : Value} → (c : GenChain D Δ Γ .invariant a b) →
      GenChain.AllBothHalvesMutLoan c →
      (InvSplit.GenChain.covHalfS c).AllMutLoanRule
  | _, _, .single _, h => h.1
  | _, _, .cons _ t, h => ⟨h.1.1, covHalfS_allMutLoanRule t h.2⟩

theorem reverseAux_allBothHalves {d : Value} :
    {m b : Value} → (t : GenChain D Δ Γ .invariant m b) →
    (acc : GenChain D Δ Γ Variance.invariant.reverse m d) →
    GenChain.AllBothHalvesMutLoan t → GenChain.AllBothHalvesMutLoan acc →
    GenChain.AllBothHalvesMutLoan (GenChain.reverseAux t acc)
  | _, _, .single g, _, ht, ha => ⟨bothHalvesMutLoan_flip g ht, ha⟩
  | _, _, .cons g t, acc, ht, ha =>
      reverseAux_allBothHalves t (.cons g.flip acc) ht.2
        ⟨bothHalvesMutLoan_flip g ht.1, ha⟩

theorem reverse_allBothHalves :
    {a b : Value} → (c : GenChain D Δ Γ .invariant a b) →
      GenChain.AllBothHalvesMutLoan c →
      GenChain.AllBothHalvesMutLoan c.reverse
  | _, _, .single g, h => bothHalvesMutLoan_flip g h
  | _, _, .cons g t, h =>
      reverseAux_allBothHalves t (.single g.flip) h.2
        (bothHalvesMutLoan_flip g h.1)

theorem conHalfS_allMutLoanRule {a b : Value}
    (c : GenChain D Δ Γ .invariant a b) (h : GenChain.AllBothHalvesMutLoan c) :
    (InvSplit.GenChain.conHalfS c).AllMutLoanRule :=
  covHalfS_allMutLoanRule c.reverse (reverse_allBothHalves c h)

/-- ✅✅ **THE MEASUREMENT.**  On the invariant mutable-loan fragment — which
    `GenChain.mutLoanFragment_covered` does **not** cover, its predicate being
    `False` at `invariant` — the split's two halves are **both covered by that
    existing theorem**.  So the post-split residue on this fragment is **empty**,
    with no new arm and no rule change. -/
theorem invMutLoanFragment_covered_after_split {a b : Value}
    (c : GenChain D Δ Γ .invariant a b) (h : GenChain.AllBothHalvesMutLoan c) :
    ((InvSplit.GenChain.covHalfS c).asMutLoan?.isSome = true ∨
        (InvSplit.GenChain.covHalfS c).asMutLoanSame?.isSome = true ∨
        (InvSplit.GenChain.covHalfS c).asMutLoanDeadLeft?.isSome = true ∨
        (InvSplit.GenChain.covHalfS c).asLoanCancel?.isSome = true) ∧
      ((InvSplit.GenChain.conHalfS c).asMutLoan?.isSome = true ∨
        (InvSplit.GenChain.conHalfS c).asMutLoanSame?.isSome = true ∨
        (InvSplit.GenChain.conHalfS c).asMutLoanDeadLeft?.isSome = true ∨
        (InvSplit.GenChain.conHalfS c).asLoanCancel?.isSome = true) :=
  ⟨GenChain.mutLoanFragment_covered _ (covHalfS_allMutLoanRule c h),
    GenChain.mutLoanFragment_covered _ (conHalfS_allMutLoanRule c h)⟩

/-- ⚠ **…and the fragment really is uncovered before the split**: the covariant
    predicate is `False` on an invariant `base`, so
    `GenChain.mutLoanFragment_covered` cannot be applied to `c` itself. -/
theorem inv_base_not_covariant_fragment {a b : Value}
    (h : SubtypeVT D Δ Γ .invariant a b) :
    ¬ (Gen.base h).IsMutLoanRule := by
  cases h
  exact id


/-! ## §3 — the **shared**-loan fragment: the same pattern holds

`SubtypeVT.IsShrLoanRule` (`Step/Loans.lean:4101`) has the same shape — a
`.covariant` clause and `_ => False` — so `GenChain.shrLoanFragment_covered`
(`:4548`) is *also* inapplicable at `invariant`, and the split fixes it the same
way. -/

def Gen.BothHalvesShrLoan {a b : Value} (g : Gen D Δ Γ .invariant a b) : Prop :=
  (InvSplit.Gen.halvesS g rfl).1.IsShrLoanRule ∧
    (InvSplit.Gen.halvesS g rfl).2.IsShrLoanRule

def GenChain.AllBothHalvesShrLoan :
    {a b : Value} → GenChain D Δ Γ .invariant a b → Prop
  | _, _, .single g => Gen.BothHalvesShrLoan g
  | _, _, .cons g c => Gen.BothHalvesShrLoan g ∧ GenChain.AllBothHalvesShrLoan c

theorem bothHalvesShrLoan_flip {a b : Value} (g : Gen D Δ Γ .invariant a b)
    (h : Gen.BothHalvesShrLoan g) :
    Gen.BothHalvesShrLoan (g.flip : Gen D Δ Γ .invariant b a) := ⟨h.2, h.1⟩

theorem covHalfS_allShrLoanRule :
    {a b : Value} → (c : GenChain D Δ Γ .invariant a b) →
      GenChain.AllBothHalvesShrLoan c →
      (InvSplit.GenChain.covHalfS c).AllShrLoanRule
  | _, _, .single _, h => h.1
  | _, _, .cons _ t, h => ⟨h.1.1, covHalfS_allShrLoanRule t h.2⟩

theorem reverseAux_allBothHalvesShr {d : Value} :
    {m b : Value} → (t : GenChain D Δ Γ .invariant m b) →
    (acc : GenChain D Δ Γ Variance.invariant.reverse m d) →
    GenChain.AllBothHalvesShrLoan t → GenChain.AllBothHalvesShrLoan acc →
    GenChain.AllBothHalvesShrLoan (GenChain.reverseAux t acc)
  | _, _, .single g, _, ht, ha => ⟨bothHalvesShrLoan_flip g ht, ha⟩
  | _, _, .cons g t, acc, ht, ha =>
      reverseAux_allBothHalvesShr t (.cons g.flip acc) ht.2
        ⟨bothHalvesShrLoan_flip g ht.1, ha⟩

theorem reverse_allBothHalvesShr :
    {a b : Value} → (c : GenChain D Δ Γ .invariant a b) →
      GenChain.AllBothHalvesShrLoan c →
      GenChain.AllBothHalvesShrLoan c.reverse
  | _, _, .single g, h => bothHalvesShrLoan_flip g h
  | _, _, .cons g t, h =>
      reverseAux_allBothHalvesShr t (.single g.flip) h.2
        (bothHalvesShrLoan_flip g h.1)

/-- ✅✅ **The shared-loan analogue.**  Same conclusion, same mechanism. -/
theorem invShrLoanFragment_covered_after_split {a b : Value}
    (c : GenChain D Δ Γ .invariant a b) (h : GenChain.AllBothHalvesShrLoan c) :
    ((InvSplit.GenChain.covHalfS c).asShrLoan?.isSome = true ∨
        (InvSplit.GenChain.covHalfS c).asShrLoanRight?.isSome = true ∨
        (InvSplit.GenChain.covHalfS c).asShrLoanDeadLeft?.isSome = true ∨
        (InvSplit.GenChain.covHalfS c).asLoanCancel?.isSome = true) ∧
      ((InvSplit.GenChain.conHalfS c).asShrLoan?.isSome = true ∨
        (InvSplit.GenChain.conHalfS c).asShrLoanRight?.isSome = true ∨
        (InvSplit.GenChain.conHalfS c).asShrLoanDeadLeft?.isSome = true ∨
        (InvSplit.GenChain.conHalfS c).asLoanCancel?.isSome = true) :=
  ⟨GenChain.shrLoanFragment_covered _ (covHalfS_allShrLoanRule c h),
    GenChain.shrLoanFragment_covered _
      (covHalfS_allShrLoanRule c.reverse (reverse_allBothHalvesShr c h))⟩

theorem inv_base_not_covariant_shr_fragment {a b : Value}
    (h : SubtypeVT D Δ Γ .invariant a b) : ¬ (Gen.base h).IsShrLoanRule := by
  cases h
  exact id

/-! ## §4 — ⚠⚠ WHERE IT FAILS: the two families do not mix

The two fragments are **disjoint** — `IsMutLoanRule` and `IsShrLoanRule` are
`True` on disjoint sets of `SubtypeT` constructors. -/

theorem mutLoanSame_not_shrLoanRule {α : Option Lifetime} {τ τ' : Value}
    (hin : SubtypeT D Δ Γ τ τ') :
    ¬ (SubtypeT.mutLoanSame (D := D) (Δ := Δ) (Γ := Γ) (α := α) rfl rfl
      hin).IsShrLoanRule := id

theorem shrLoanRight_not_mutLoanRule {α : Option Lifetime} {τ τ' : Value}
    (hin : SubtypeT D Δ Γ τ τ') :
    ¬ (SubtypeT.shrLoanRight (D := D) (Δ := Δ) (Γ := Γ) (α := α) rfl rfl
      hin).IsMutLoanRule := id

/-- ⚠⚠ **THE LIMIT.**  An invariant chain each of whose elements is *uniform*
    (both halves in one family) may still split into a covariant chain that is
    **MIXED** — one element from the mutable family, one from the shared — and a
    mixed chain lies in **neither** fragment, so **neither coverage theorem
    applies**.

    Uniformity is a property of an *element*'s two halves; the split regroups
    halves **across** the chain, and nothing makes the regrouping uniform.

    ⚠ This is a genuine limit of the fragment argument — **not** of the split:
    a mixed *covariant* chain is an ordinary input that the current dispatch
    already faces. What the split does is **produce mixed chains from uniform
    invariant ones**, so the fragment argument cannot be lifted wholesale. -/
theorem mixed_family_outside_both_fragments {a m b : Value}
    (g₁ : Gen D Δ Γ .invariant a m) (g₂ : Gen D Δ Γ .invariant m b)
    (h₁s : ¬ (InvSplit.Gen.halvesS g₁ rfl).1.IsShrLoanRule)
    (h₂m : ¬ (InvSplit.Gen.halvesS g₂ rfl).1.IsMutLoanRule) :
    ¬ (InvSplit.GenChain.covHalfS
        (GenChain.cons g₁ (GenChain.single g₂))).AllMutLoanRule ∧
      ¬ (InvSplit.GenChain.covHalfS
        (GenChain.cons g₁ (GenChain.single g₂))).AllShrLoanRule :=
  ⟨fun h => h₂m h.2, fun h => h₁s h.1⟩

/-! ## §5 — ⚠ does the split deepen mutable-borrow crossing?

The reported new failure mode needs **two or more** crossings inside one chain.
The split **duplicates chains, it does not nest them**: `covHalfS` is elementwise
and `conHalfS` is `covHalfS` of a reversal, so **chain length — and hence the
number of borrow elements a single dispatch must cross — is preserved exactly.** -/

def chainLen {p : Variance} :
    {a b : Value} → GenChain D Δ Γ p a b → Nat
  | _, _, .single _ => 1
  | _, _, .cons _ t => 1 + chainLen t

theorem covHalfS_len :
    {a b : Value} → (c : GenChain D Δ Γ .invariant a b) →
      chainLen (InvSplit.GenChain.covHalfS c) = chainLen c
  | _, _, .single _ => rfl
  | _, _, .cons _ t => by
      simp only [InvSplit.GenChain.covHalfS, chainLen, covHalfS_len t]

theorem reverseAux_len {p : Variance} {d : Value} :
    {m b : Value} → (t : GenChain D Δ Γ p m b) →
    (acc : GenChain D Δ Γ p.reverse m d) →
    chainLen (GenChain.reverseAux t acc) = chainLen t + chainLen acc
  | _, _, .single _, acc => by simp only [GenChain.reverseAux, chainLen]
  | _, _, .cons g t, acc => by
      rw [GenChain.reverseAux, reverseAux_len t (.cons g.flip acc)]
      simp only [chainLen]; omega

theorem reverse_len {p : Variance} :
    {a b : Value} → (c : GenChain D Δ Γ p a b) → chainLen c.reverse = chainLen c
  | _, _, .single _ => rfl
  | _, _, .cons g t => by
      rw [GenChain.reverse, reverseAux_len t (.single g.flip)]
      simp only [chainLen]; omega

/-- ✅ **Both halves have exactly the parent's length.**  So a chain needing one
    crossing splits into two chains each needing one — never one needing two.
    The split multiplies the *number* of dispatches, never the *depth* of any. -/
theorem conHalfS_len {a b : Value} (c : GenChain D Δ Γ .invariant a b) :
    chainLen (InvSplit.GenChain.conHalfS c) = chainLen c :=
  (covHalfS_len c.reverse).trans (reverse_len c)

section Audit
#print axioms BorrowCheck.BC.PostSplitResidue.normalised_no_declSub
#print axioms BorrowCheck.BC.PostSplitResidue.normalised_head_no_declSub
#print axioms BorrowCheck.BC.PostSplitResidue.invMutLoanFragment_covered_after_split
#print axioms BorrowCheck.BC.PostSplitResidue.inv_base_not_covariant_fragment
#print axioms BorrowCheck.BC.PostSplitResidue.invShrLoanFragment_covered_after_split
#print axioms BorrowCheck.BC.PostSplitResidue.mixed_family_outside_both_fragments
#print axioms BorrowCheck.BC.PostSplitResidue.covHalfS_len
#print axioms BorrowCheck.BC.PostSplitResidue.conHalfS_len
end Audit

end PostSplitResidue
end BorrowCheck.BC
