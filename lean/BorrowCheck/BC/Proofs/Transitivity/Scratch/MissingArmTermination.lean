import BorrowCheck.BC.Proofs.Transitivity.Scratch.MissingArmMutLoanRight

/-! # ⭐⭐⭐ THE MISSING ARM'S **TERMINATION** OBLIGATION, DISCHARGED IN `Scratch/`

Addendum 35 §2 carried a hedge: *"the `decreasing_by` cost is expected to be one
additional bullet `exact fuelLt hlt h₁ h₂ h₃` — but this is not machine-checked,
because checking it would require editing the shipped file."*

⛔ That hedge can sink the plan: if the arm cannot satisfy `composeFuel`'s
termination measure it cannot land, however true the residue is — and we would
find out **after** a user-approved widening.

⭐ It can be discharged **without touching `SubtypeTCompose.lean`**, because the
obligation factors into two pieces that are both statable here:

* **(T1) the arm's side** — the arm must hand `rec` an `MLt` on the shortened
  chain.  ⭐ Already machine-checked: `composeMutLoanRightOfSource` elaborates,
  and `ComposeRec`'s own signature *demands* `MLt (c'.comp₁, c'.decl, c'.mass) m`
  as its last explicit argument.  §1 below re-exhibits that witness standalone,
  built from **exactly** the material the module claims: the view's own
  `Descends`/`Sublist` payload and `w`'s normalisation bounds.
* **(T2) `composeFuel`'s side** — from that `MLt` plus the caller's three fuel
  bounds, the lexicographic drop of the fuel triple.  ⭐ That is `fuelLt`, which
  is **already shipped and proved**, and it is stated over bare `Nat`s: it knows
  nothing about which arm produced the `MLt`.  §2 below instantiates it at the
  arm's own measure triple.

⇒ ⭐⭐ **The termination obligation is a property of the CALL SITE's closure, not
of the arm.**  Every recursing arm in `composeFuel` passes the *same* closure and
is discharged by the *same* bullet; an inserted arm that also passes it inherits
the same discharge.

⚠ **What is still not machine-checked, stated plainly**: that Lean's equation
compiler emits *exactly one* additional goal, in the expected position, when the
arm is inserted.  ⛔ That cannot be checked without editing the protected file.
✅ What **is** now checked is the mathematical content of that goal — T1 and T2 —
which is what could have sunk the plan.  A bullet count cannot.

⚠ **A second limit, from review**: `MLt` is a `Prop`, so no theorem here can pin
*which* witness the arm passes (proof irrelevance).  ⭐ Immaterial for
termination — `fuelLt` reads only the proposition — but it means §3 is weaker
than its first wording claimed.  See §3.
-/

namespace BorrowCheck.BC
namespace MissingArmTermination

/-! ## §1 — (T1) THE ARM'S `MLt`, EXHIBITED STANDALONE

⚠ Stated over the view's payload components rather than over the arm, so that the
claim *"assembled from the view's `Descends`/`Sublist` payload and `w`'s
normalisation bounds"* is checked rather than asserted: those four things are the
**only** inputs. -/

/-- ⭐ **The measure witness the arm hands `rec`.**  Inputs, exhaustively:
    the view's `Descends`, the view's `Sublist`, and `w`'s two normalisation
    bounds (`w.2.1 : MLe` and `w.2.2.2.2.2.1 : Subperm`).  ⛔ Nothing else. -/
theorem armMLt {D : DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx} {p : Variance}
    {a b : Value} {c : GenChain D Δ Γ p a b} (w : Normalised c)
    {Γ' : LftCtx} {a' b' : Value} (c' : GenChain D Δ Γ' p a' b')
    (hdesc : Descends c'.measure (w.1).measure)
    (hnodes : c'.nodes.Sublist (w.1).nodes) :
    MLt (c'.comp₁, c'.decl, c'.mass) (c.comp₁, c.decl, c.mass) :=
  MLt.of_card_le_of_descends_normalised
    (Nat.le_trans (m := (w.1).comp₁)
      (DerivSkel.card_le_card_of_subset hnodes.subset)
      (GenChain.comp₁_le_of_nodes_subperm w.2.2.2.2.2.1))
    hdesc w.2.1

/-! ## §2 — (T2) `composeFuel`'s SIDE: the lexicographic drop

`fuelLt` is shipped, proved, and stated over bare `Nat`s — it is blind to which
arm produced the `MLt`.  Instantiating it at the arm's own triple is therefore
the whole of the cascade-side obligation. -/

/-- ⭐⭐ **THE `decreasing_by` GOAL FOR THE MISSING ARM, DISCHARGED.**  Exactly the
    shape every recursing arm's bullet has — `exact fuelLt hlt h₁ h₂ h₃` — with
    `hlt` supplied by §1 rather than assumed. -/
theorem missingArm_decreasing {D : DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx}
    {p : Variance} {a b : Value} {c : GenChain D Δ Γ p a b} (w : Normalised c)
    {Γ' : LftCtx} {a' b' : Value} (c' : GenChain D Δ Γ' p a' b')
    (hdesc : Descends c'.measure (w.1).measure)
    (hnodes : c'.nodes.Sublist (w.1).nodes)
    {n₁ n₂ n₃ : Nat} (h₁ : c.comp₁ ≤ n₁) (h₂ : c.decl ≤ n₂) (h₃ : c.mass ≤ n₃) :
    Prod.Lex (· < ·) (Prod.Lex (· < ·) (· < ·))
      (c'.comp₁, c'.decl, c'.mass) (n₁, n₂, n₃) :=
  fuelLt (armMLt w c' hdesc hnodes) h₁ h₂ h₃

/-! ## §3 — THE ARM'S CALL DEMANDS EXACTLY §1's PROPOSITION

⛔⛔ **RETRACTED CLAIM, kept visible.**  This section used to say it *pins the
witness* — that the arm hands `rec` the term `armMLt` produces.  ⛔ It cannot:
`MLt` is a **`Prop`**, so proof irrelevance makes any two witnesses of it
definitionally interchangeable, and the `rfl` below would hold for an unrelated
proof of the same proposition.  ⚠ Caught in review; the wording was stronger than
the Lean.

⭐ **And for termination that is harmless — indeed it is the point.**  `fuelLt`
consumes the `MLt` **proposition** and nothing else (`SubtypeTCompose.lean`, over
bare `Nat`s), so *which* witness the arm passes cannot affect the
`decreasing_by` goal.  What has to be checked is that the arm's call site demands
**exactly the proposition** `armMLt` inhabits — and that is what elaboration of
§3 does check, since substituting `armMLt` for the arm's own argument
type-checks.

⇒ ✅ **T1 is established at the strength termination needs**; ⛔ the stronger
"same witness" statement is withdrawn. -/

/-- `composeMutLoanRightOfSource`'s body with the measure argument supplied by
    `armMLt`.  It elaborates, so `armMLt` inhabits **exactly the proposition the
    arm's `rec` call demands**.  ⛔ It does *not* show the shipped term passes
    this witness — see the retraction above. -/
noncomputable def composeMutLoanRightOfSourceViaArmMLt {D : DeclCtx}
    {Δ : TyVarCtx} {Γ : LftCtx} {p : Variance} {a b : Value}
    (hwa : a.WellFormed D Δ) (hwb : b.WellFormed D Δ)
    (c : GenChain D Δ Γ p a b) (hr : c.Reachable) (hf : c.Fresh)
    (w : Normalised c) (rec : ComposeRec D Δ (c.comp₁, c.decl, c.mass))
    (hfa : ForgettableT D Δ Γ true a) :
    Option (SubtypeVT D Δ Γ p a b) := by
  cases p with
  | covariant =>
      exact match hmlr : GenChain.asMutLoanRight? w.1 with
        | none => none
        | some v => by
            have hrc' : (v.2.2.2.2.1).Reachable :=
              GenChain.Reachable.mutLoanRight w.1 (.normalise c hr w) v
                (Option.mem_def.mpr hmlr)
            obtain ⟨α, τ', build, hb, c', hdesc, hnodes⟩ := v
            exact some (build
              (rec c' hrc'
                (GenChain.Fresh.of_sublist hnodes (Normalised.fresh w hf)) hwa
                (Value.WellFormed.mutLoan_iff.mp (hb.down ▸ hwb))
                (armMLt w (c' : GenChain D Δ (Γ.kill α) _ a τ') hdesc hnodes))
              hfa)
  | contravariant => exact none
  | invariant => exact none

/-- The two arms are definitionally equal.  ⚠ By proof irrelevance this is
    **weaker than it looks** — it says the bodies agree, ⛔ not that the shipped
    body chose this witness. -/
theorem composeMutLoanRightOfSourceViaArmMLt_eq {D : DeclCtx} {Δ : TyVarCtx}
    {Γ : LftCtx} {p : Variance} {a b : Value}
    (hwa : a.WellFormed D Δ) (hwb : b.WellFormed D Δ)
    (c : GenChain D Δ Γ p a b) (hr : c.Reachable) (hf : c.Fresh)
    (w : Normalised c) (rec : ComposeRec D Δ (c.comp₁, c.decl, c.mass))
    (hfa : ForgettableT D Δ Γ true a) :
    composeMutLoanRightOfSourceViaArmMLt hwa hwb c hr hf w rec hfa
      = MissingArmMutLoanRight.composeMutLoanRightOfSource
          hwa hwb c hr hf w rec hfa := rfl

end MissingArmTermination
end BorrowCheck.BC

section Audit
#print axioms BorrowCheck.BC.MissingArmTermination.armMLt
#print axioms BorrowCheck.BC.MissingArmTermination.missingArm_decreasing
#print axioms
  BorrowCheck.BC.MissingArmTermination.composeMutLoanRightOfSourceViaArmMLt_eq
end Audit
