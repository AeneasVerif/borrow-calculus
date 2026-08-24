import BorrowCheck.BC.Proofs.Transitivity.Scratch.GatedEndpoints
import BorrowCheck.BC.Proofs.Transitivity.Scratch.GateResidualContra
import BorrowCheck.BC.Proofs.Transitivity.Scratch.ForgetTotalProve

/-!
  Scratch.GatedReduce — **laneH1 (`Hgated`): `GateResidual` at `contravariant`
  reduced to a SINGLE residue.**

  Additive, `Scratch/` only.  No `sorry`, no `axiom`, no `native_decide`.
  ⛔ No shipped file edited.

  ## The decomposition

  `Assembly.GateResidual` is only ever asked at `p = .contravariant`
  (`HoleGateInv.inv_not_headIsGated` kills `invariant`; `covariant` is not
  requested).  There its hypothesis is

      t.gatedAtClaimedEnd  =  t.headIsGated ∨ (GenChain.asMutLoanRightFirstScan? t).isSome

  and `t.headIsGated` is `Gen.IsGated h` for `t`'s head `h`, a **four**-way
  disjunction.  Contravariance and the endpoint intersection between them kill
  three of the five resulting cases outright:

  | case | verdict |
  |---|---|
  | scan fires on `t` | ✅ `GateResidualContra.gateResidual_mutLoanRight` (already in the tree) |
  | head gate is `asMutLoanRightLast?` | ✅ **vacuous** — covariant-only (`mutLoanRightLast_none_of_ne_covariant`) |
  | head gate is `asForgetGate?` | ✅ **vacuous** — covariant-only (`ForgetTotalProve.asForgetGate?_none_of_ne_covariant`) |
  | head gate is `asMutLoanRightFirst?` | ✅ collapses into the scan case (`scan_isSome_of_head_mutLoanRightFirst`) |
  | head gate is `asForgetGateFirst?` | ⏳ **THE ONE RESIDUE** — and by `GatedEndpoints.cmp_gateFirst_intersection` its `Bot` row is **vacuous**, leaving the two dead-borrow rows |

  ⚠ **RULE 39 discharged explicitly.**  `GenChain.asMutLoanRightFirstScan?`'s
  `.cons` none-branch is neither `| none => none` (HEAD-ONLY) nor a plain
  `recurse tail` (SCAN): it is
  `match g.asMutLoanB?, asMutLoanRightFirstScan? t with | some, some => … | _, _ => none`
  — a **guarded** scan that crosses the head only through a mutable-loan
  comparison.  Read at `MutLoanRight.lean`, `GenChain.asMutLoanRightFirstScan?`.
  That is exactly why the endpoint intersection is what makes the crossing go
  through, and it is already packaged as `GateResidualContra.scanFires_cons`.
-/

namespace BorrowCheck.BC
namespace GatedReduce

variable {D : DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx}

/-! ## §1 — the two covariant-only gate views -/

/-- ⭐ **`Gen.asMutLoanRightLast?` is `none` at every polarity but `covariant`.**
    The mirror of `ForgetTotalProve.asForgetGate?_none_of_ne_covariant`, and the
    reason `Gen.IsGated` loses a *second* disjunct off covariant.

    ⚠ Stated polymorphically in `p` with `p ≠ .covariant` as a hypothesis, not at
    `p := .contravariant`: `cases` on a `Gen` at a fixed variance dies on the
    `flip` constructor (*"Dependent elimination failed:
    `Variance.contravariant = p.reverse`"*).  Same trap the sibling documents. -/
theorem mutLoanRightLast_none_of_ne_covariant {p : Variance} {a b : Value}
    (g : Gen D Δ Γ p a b) (hp : p ≠ .covariant) : g.asMutLoanRightLast? = none := by
  cases g with
  | base h =>
      cases h with
      | covariant _ => exact absurd rfl hp
      | contravariant _ => rfl
      | invariant _ _ => rfl
  | subst _ _ _ _ _ _ _ _ _ _ _ _ _ => rfl
  | declSub _ _ _ _ _ _ _ _ _ _ _ _ _ => rfl
  | flip _ => rfl
  | both _ _ => rfl

/-! ## §2 — a `mutLoanRight` head gate already puts the chain in the scan case -/

/-- ⭐ **The head-only view implies the scan.**  Both arms of
    `GenChain.asMutLoanRightFirstScan?` match `g.asMutLoanRightFirst?` first and
    return `some` when it does, so a chain whose *head* is a `mutLoanRight` gate
    is found by the scan without recursion. -/
theorem scan_isSome_of_headFirst {p : Variance} {a b : Value} :
    ∀ (c : GenChain D Δ Γ p a b),
      (match c with
        | .single h => h.asMutLoanRightFirst?.isSome = true
        | .cons h _ => h.asMutLoanRightFirst?.isSome = true) →
      (GenChain.asMutLoanRightFirstScan? c).isSome = true
  | .single h, hh => by
      obtain ⟨w, hw⟩ := Option.isSome_iff_exists.mp hh
      simp only [GenChain.asMutLoanRightFirstScan?, hw, Option.isSome_some]
  | .cons h t, hh => by
      obtain ⟨w, hw⟩ := Option.isSome_iff_exists.mp hh
      simp only [GenChain.asMutLoanRightFirstScan?, hw, Option.isSome_some]

/-! ## §3 — splitting the head gate at `contravariant` -/

/-- `t`'s head is a **forget** gate (the `asForgetGateFirst?` disjunct of
    `Gen.IsGated`). -/
def headIsForgetGateFirst {p : Variance} :
    {a b : Value} → GenChain D Δ Γ p a b → Prop
  | _, _, .single h => h.asForgetGateFirst?.isSome = true
  | _, _, .cons h _ => h.asForgetGateFirst?.isSome = true

/-- `t`'s head is a **`mutLoanRight`** gate. -/
def headIsMutLoanRightFirst {p : Variance} :
    {a b : Value} → GenChain D Δ Γ p a b → Prop
  | _, _, .single h => h.asMutLoanRightFirst?.isSome = true
  | _, _, .cons h _ => h.asMutLoanRightFirst?.isSome = true

/-- ⭐ **At `contravariant`, `headIsGated` is only TWO-way.**  Two of
    `Gen.IsGated`'s four disjuncts are covariant-only. -/
theorem headIsGated_contra {p : Variance} (hp : p ≠ .covariant) :
    {a b : Value} → (c : GenChain D Δ Γ p a b) → c.headIsGated →
    headIsForgetGateFirst c ∨ headIsMutLoanRightFirst c
  | _, _, .single h, hg => by
      rcases hg with hg | hg | hg | hg
      · rw [mutLoanRightLast_none_of_ne_covariant h hp] at hg; exact absurd hg (by simp)
      · rw [ForgetTotalProve.asForgetGate?_none_of_ne_covariant h hp] at hg
        exact absurd hg (by simp)
      · exact Or.inl hg
      · exact Or.inr hg
  | _, _, .cons h _, hg => by
      rcases hg with hg | hg | hg | hg
      · rw [mutLoanRightLast_none_of_ne_covariant h hp] at hg; exact absurd hg (by simp)
      · rw [ForgetTotalProve.asForgetGate?_none_of_ne_covariant h hp] at hg
        exact absurd hg (by simp)
      · exact Or.inl hg
      · exact Or.inr hg

theorem scan_isSome_of_headIsMutLoanRightFirst {p : Variance} :
    {a b : Value} → (c : GenChain D Δ Γ p a b) → headIsMutLoanRightFirst c →
    (GenChain.asMutLoanRightFirstScan? c).isSome = true
  | _, _, .single h, hh => by
      obtain ⟨w, hw⟩ := Option.isSome_iff_exists.mp hh
      simp only [GenChain.asMutLoanRightFirstScan?, hw, Option.isSome_some]
  | _, _, .cons h t, hh => by
      obtain ⟨w, hw⟩ := Option.isSome_iff_exists.mp hh
      simp only [GenChain.asMutLoanRightFirstScan?, hw, Option.isSome_some]

/-- The converse direction of §3, needed to make the residue **decisive** rather
    than merely sufficient: a forget-gated head IS a gated head. -/
theorem headIsGated_of_headIsForgetGateFirst {p : Variance} :
    {a b : Value} → (c : GenChain D Δ Γ p a b) → headIsForgetGateFirst c →
    c.headIsGated
  | _, _, .single _, h => Or.inr (Or.inr (Or.inl h))
  | _, _, .cons _ _, h => Or.inr (Or.inr (Or.inl h))

/-- …and at `contravariant` that is already the claimed-end marker. -/
theorem gatedAtClaimedEnd_of_headIsForgetGateFirst {a b : Value}
    (c : GenChain D Δ Γ .contravariant a b) (h : headIsForgetGateFirst c) :
    c.gatedAtClaimedEnd :=
  Or.inl (headIsGated_of_headIsForgetGateFirst c h)

/-! ## §4 — ⏳ THE ONE RESIDUE, and the reduction to it -/

/-- ⏳ **ROWS 2 AND 3 OF THE ENDPOINT-INTERSECTION TABLE — all that is left of
    `Hgated`.**

    The `Bot` row is **already gone**: `GatedEndpoints.cmp_gateFirst_intersection`
    turns "the head is a comparison and `t`'s head is a forget gate" into "the
    head is a **borrow** comparison", and `.bot` is unreachable from the
    comparison side.  So this residue is stated with the borrow disjunction
    *already in hand* — a caller never has to re-derive it.

    ⚠ `hwa` is here because `Gen.pairContract?`'s classical `dite` guard is
    `D.WellFormed ∧ a.WellFormed D Δ` (`Step/Loans.lean`, `Gen.pairContract?`),
    and `a` is the chain's left endpoint.  It is in scope at both `Hgated` call
    sites in `Assembly.lean`. -/
def BorrowRowResidual (D : DeclCtx) (Δ : TyVarCtx) (Γ : LftCtx)
    (hD : D.WellFormed) (ctor : Nat) : Prop :=
  ∀ {a m b : Value} (g : Gen D Δ Γ .contravariant a m)
    (t : GenChain D Δ Γ .contravariant m b)
    (hnr : (GenChain.cons g t).NoRefl),
    a.WellFormed D Δ → g.pushFlip? = none →
    (g.asMutBorrowB?.isSome = true ∨ g.asShrBorrowB?.isSome = true) →
    headIsForgetGateFirst t →
    (GenChain.cons g t).ViewFires hnr hD ctor

/-- ⭐⭐⭐ **`GateResidual` AT `contravariant`, REDUCED TO `BorrowRowResidual`.**

    Everything else in the five-case split is discharged:
    * scan on the tail ⇒ `GateResidualContra.gateResidual_mutLoanRight`;
    * `asMutLoanRightLast?` / `asForgetGate?` head gates ⇒ covariant-only;
    * `asMutLoanRightFirst?` head gate ⇒ folds into the scan case;
    * `asForgetGateFirst?` head gate ⇒ `Bot` row vacuous, borrow rows handed to
      the residue **with the borrow disjunction already proved**.

    ⚠ The three added hypotheses `hwa`, `hff` and `hc` are RULE-57-sound: all
    three are already in scope where `Assembly.viewFiresA` / `viewFiresAQ` apply
    `Hgated` (`hwa` is a parameter of the `cons` match, `hff` is `hff'.1` from
    `FlipFree`, `hc` comes out of the quadri/quintichotomy).
    ⚠ `hff` is needed because `Gen.pairContract?` fires only on a pair of
    `Gen.base` elements while `Gen.asMutBorrowB?` also reads `Gen.flip`;
    `FlipFree` is what removes the flipped congruence — see
    `GatedBorrowRow.base_of_mutBorrowCmp`. -/
theorem gateResidual_contra_of_borrowRow (hD : D.WellFormed) (ctor : Nat)
    (HB : BorrowRowResidual D Δ Γ hD ctor)
    {a m b : Value} (g : Gen D Δ Γ .contravariant a m)
    (t : GenChain D Δ Γ .contravariant m b)
    (hnr : (GenChain.cons g t).NoRefl) (hwa : a.WellFormed D Δ)
    (hff : g.pushFlip? = none)
    (hc : Gen.IsCmp g hnr.1) (hgt : t.gatedAtClaimedEnd) :
    (GenChain.cons g t).ViewFires hnr hD ctor := by
  have hscan : ∀ (hs : (GenChain.asMutLoanRightFirstScan? t).isSome = true),
      (GenChain.cons g t).ViewFires hnr hD ctor := by
    intro hs
    obtain ⟨wt, hwt⟩ := Option.isSome_iff_exists.mp hs
    exact GateResidualContra.gateResidual_mutLoanRight hD ctor g t hnr hc wt hwt
  rcases hgt with hhead | hs
  · rcases headIsGated_contra (by simp) t hhead with hfg | hml
    · -- ⭐ the forget-gate row: `Bot` is vacuous, the two borrow rows survive
      refine HB g t hnr hwa hff ?_ hfg
      revert hfg
      cases t with
      | single h => exact fun hfg => GatedEndpoints.cmp_gateFirst_intersection g hnr.1 hc h hfg
      | cons h t' => exact fun hfg => GatedEndpoints.cmp_gateFirst_intersection g hnr.1 hc h hfg
    · exact hscan (scan_isSome_of_headIsMutLoanRightFirst t hml)
  · exact hscan hs

end GatedReduce
end BorrowCheck.BC

section Audit
-- ⭐ EXHAUSTIVE: one `#print axioms` per theorem in this module.
-- ⚠ A partial audit is a standing test that cannot fail.
#print axioms BorrowCheck.BC.GatedReduce.mutLoanRightLast_none_of_ne_covariant
#print axioms BorrowCheck.BC.GatedReduce.scan_isSome_of_headFirst
#print axioms BorrowCheck.BC.GatedReduce.headIsGated_contra
#print axioms BorrowCheck.BC.GatedReduce.scan_isSome_of_headIsMutLoanRightFirst
#print axioms BorrowCheck.BC.GatedReduce.headIsGated_of_headIsForgetGateFirst
#print axioms BorrowCheck.BC.GatedReduce.gatedAtClaimedEnd_of_headIsForgetGateFirst
#print axioms BorrowCheck.BC.GatedReduce.gateResidual_contra_of_borrowRow
end Audit
