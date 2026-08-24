import BorrowCheck.BC.Proofs.Transitivity.Scratch.GlobalCoverageHoles
import BorrowCheck.BC.Proofs.Transitivity.Scratch.FallThrough
import BorrowCheck.BC.Proofs.Transitivity.Scratch.DeclineSpec

/-!
# `laneBlock4` (v5) — the ADT arm of `h4R`, folded case (consumes the now-closed HOLE 15)

⭐ **UNREGISTERED, add-only, sorry-free.**

With HOLE 15 (`GlobalCoverage.composeAdt_isSome_of_view`) closed, the **folded** ADT case of
`h4R`'s ADT arm is now dischargeable outright: a state whose normalised chain fires *both*
the header view **and** the argument view (folded endpoints) is `Covered`.  This isolates the
ADT arm's residual to exactly the **`¬ asAdtArg?` (unfolded / `cons`) case**, which is
`composeField`'s domain (`Hunf` / the §78 wall).

⚠ The foldedness bridge `asAdtHeader? ⇒ asAdtArg?` is **REFUTED** at the view level:
`Gen.asAdtHeader?` reads `HasAdtArgs` (`= .adt` **or** `= .cons …`, `Step/Adt.lean:27`),
while `Gen.asAdtArg?` demands `PLift (a = .adt …)` (folded).  A `cons`-valued endpoint fires
the header and declines the argument view.  So `harg` below is a genuine extra hypothesis,
and the residual it leaves is served (if at all) by `composeField`, not `composeAdt`.
-/

namespace BorrowCheck.BC

variable {D : DeclCtx} {Δ : TyVarCtx}

/-- ⭐⭐ **`h4R`'s ADT arm, folded case — SERVED.**  A state whose normalised chain fires the
    header view (`hh`) and the argument view (`harg`, i.e. both endpoints folded ADTs) is
    `Covered`, by routing the now-closed `composeAdt_isSome_of_view` into disjuncts 3
    (`composeAdt`) / 4 (`composeField`) of `Covered`.  Sorry-free; depends on HOLE 15. -/
theorem covered_of_asAdtHeader_of_asAdtArg (s : AdmittedState D Δ)
    (hh : (GenChain.asAdtHeader? s.w.1).isSome = true)
    (harg : (GenChain.asAdtArg? s.w.1).isSome = true) : s.Covered := by
  rcases GlobalCoverage.composeAdt_isSome_of_view s.hD s.hwa s.hwb s.c s.hr s.hf s.w
      s.recur hh harg with hA | hF
  · exact Or.inr (Or.inr (Or.inl hA))
  · exact Or.inr (Or.inr (Or.inr (Or.inl hF)))

/-! ## Axiom audit (BY FILE PATH: this file only)

Control = `DeclineSpec.declineInhabitedWeak_of_declineInhabited` (wraps, carries `sorryAx`).
`covered_of_asAdtHeader_of_asAdtArg` is expected `[propext, Classical.choice, Quot.sound]`
— it consumes the now-sorry-free HOLE 15, so it inherits **no** `sorryAx`. -/

#print axioms BorrowCheck.BC.DeclineSpec.declineInhabitedWeak_of_declineInhabited
#print axioms covered_of_asAdtHeader_of_asAdtArg

end BorrowCheck.BC
