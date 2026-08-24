import BorrowCheck.BC.Proofs.Transitivity.Scratch.Assembly
import BorrowCheck.BC.Proofs.Transitivity.Scratch.GatedReduce
import BorrowCheck.BC.Proofs.Transitivity.Scratch.GatedBorrowRow

/-!
  Scratch.GatedWire — **laneH1: the reduction, wired to `Assembly.GateResidual`.**

  Additive, `Scratch/` only.  No `sorry`, no `axiom`, no `native_decide`.
  ⛔ The only shipped-tree edit this lane made is the `GateResidual` abbrev in
  `Scratch/Assembly.lean` (two hypotheses added, RULE-57-sound — see its
  docstring) plus the two matching argument lists at its call sites.

  ## What this file establishes

  > **`Hgated` is now exactly `GatedReduce.BorrowRowResidual`** — the two
  > dead-borrow rows of the endpoint-intersection table — and nothing else.

  Whoever inhabits `BorrowRowResidual` inhabits `Hgated`, and `globalCoverageA`
  goes 5 obligations → 4.
-/

namespace BorrowCheck.BC
namespace GatedWire

variable {D : DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx} {p : Variance}

/-- ⭐⭐⭐ **`BorrowRowResidual` INHABITS `Assembly.GateResidual`, at every
    polarity.**  Everything `Hgated` used to ask for other than the two
    dead-borrow rows is discharged. -/
theorem gateResidual_of_borrowRow (hD : D.WellFormed) (ctor : Nat)
    (HB : GatedReduce.BorrowRowResidual D Δ Γ hD ctor) :
    Assembly.GateResidual D Δ Γ p hD ctor := by
  intro a m b g t hnr hwa hff hc hp hgt
  subst hp
  exact GatedReduce.gateResidual_contra_of_borrowRow hD ctor HB g t hnr hwa hff hc hgt

/-- ⭐⭐⭐ **THE CONVERSE — `Hgated` IMPLIES the residue.**  Together with
    `GatedBorrowRow.borrowRow_of_shrBlockRow` this makes the reduction an
    **equivalence**, and that is what makes the remaining vacuity question
    *decisive*:

    > `Assembly.GateResidual … .contravariant`  ↔  `GatedBorrowRow.ShrBlockRowResidual`

    ⚠ Why it matters, stated so nobody over-reads a future refutation: without
    this direction, a counterexample to `ShrBlockRowResidual` would only show
    *my chosen sufficient condition* fails, leaving `Hgated` open.  With it, a
    counterexample refutes **`Hgated` itself** — and a vacuity proof closes it.

    The two hypotheses `GateResidual` asks for and `ShrBlockRowResidual` does not
    are both *supplied* by the residue's own: `g.asShrBorrowB?.isSome` is
    `Gen.IsCmp`\'s seventh disjunct, and `headIsForgetGateFirst t` is
    `t.gatedAtClaimedEnd` at contravariant
    (`GatedReduce.gatedAtClaimedEnd_of_headIsForgetGateFirst`). -/
theorem shrBlockRow_of_gateResidual (hD : D.WellFormed) (ctor : Nat)
    (HG : Assembly.GateResidual D Δ Γ .contravariant hD ctor) :
    GatedBorrowRow.ShrBlockRowResidual D Δ Γ hD ctor := by
  intro a m b g t hnr hwa hff hgb _ hfg
  exact HG g t hnr hwa hff
    (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr hgb))))))
    rfl (GatedReduce.gatedAtClaimedEnd_of_headIsForgetGateFirst t hfg)

/-- ⭐ **The equivalence, in one statement.** -/
theorem gateResidual_iff_shrBlockRow (hD : D.WellFormed) (ctor : Nat) :
    Assembly.GateResidual D Δ Γ .contravariant hD ctor ↔
      GatedBorrowRow.ShrBlockRowResidual D Δ Γ hD ctor :=
  ⟨shrBlockRow_of_gateResidual hD ctor,
   fun HS => gateResidual_of_borrowRow hD ctor
     (GatedBorrowRow.borrowRow_of_shrBlockRow hD ctor HS)⟩

end GatedWire
end BorrowCheck.BC

section Audit
-- ⭐ EXHAUSTIVE: one `#print axioms` per theorem in this module.
-- ⚠ A partial audit is a standing test that cannot fail.
#print axioms BorrowCheck.BC.GatedWire.gateResidual_of_borrowRow
#print axioms BorrowCheck.BC.GatedWire.shrBlockRow_of_gateResidual
#print axioms BorrowCheck.BC.GatedWire.gateResidual_iff_shrBlockRow
end Audit
