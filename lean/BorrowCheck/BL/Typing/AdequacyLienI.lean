module

public import BorrowCheck.BL.Sem.LienLoc
public import BorrowCheck.BL.Sem.Mem
public import BorrowCheck.BL.Sem.CodeLoc
public import BorrowCheck.BL.Logic.ModelLdThm

@[expose] public noncomputable section

set_option linter.unusedSectionVars false

/-! L7: the lodger's classes `Liens` / `LienLaws` at the real located codes. `claims_fits` holds at the exact `fits`
    (`FitsX`, the lender clause (X)) and FAILS at today's: `LienLaws` is instantiated under `ExactFits`, which is
    false today (`not_exactFits`); every other law is unconditional. At `XCode` (the same codes, `fits := FitsX`)
    every law holds and THEOREM N follows with no hypothesis. -/

namespace BorrowCheck.BL.Islands2.Lodger

open RawI (LCode EndL)

variable {Loc K B : Type} [LocGeom Loc] [Leaf K B] [LeafLe World K] [DecidableEq Loc] [DecidableEq K]
  [DecidableEq B]

instance liensLoc : Liens World (LCode Loc K B) where
  same := ResCore.same
  claimsS := ResCore.claimsS
  unfS := ResCore.unfS
  unfSC w L D c R := R.2 = c.2 ∧ ResCore.ResC w L D c R.1 ∧ ResCore.ResS L D c R.1
  reqE := ResCore.req

theorem endCode_loc (e : EndL Loc K B) : endCode e = ResCore.endCodeL e := by
  rcases e with ⟨s, m, c, p⟩ | ⟨s, c⟩ | ⟨s, p⟩ | s <;> rfl

/-- The exact lender clause, as a hypothesis on today's `fits`. -/
class ExactFits (Loc K B : Type) [LocGeom Loc] [Leaf K B] [LeafLe World K] [DecidableEq Loc] [DecidableEq K]
    [DecidableEq B] : Prop where
  exact : ∀ (c : LCode Loc K B) (f : Finset (EndL Loc K B)), Codes.fits (W := World) c f → ResCore.FitsX c f

instance exactFitsK : ExactFits Loc K B := ⟨fun _ _ h => h⟩

theorem claims_fits_loc {c : LCode Loc K B} {f : Finset (EndL Loc K B)} {t : Slot} {P : LCode Loc K B}
    (hf : ResCore.FitsX c f) (hc : Liens.claimsS (W := World) c t P) :
    End.claim t P ∈ f ∨ ∃ e ∈ f, ∃ ce, endCode e = some ce ∧ Liens.claimsS (W := World) ce t P := by
  rcases ResCore.claims_fitsX hf hc with h | ⟨e, he, ce, hce, hp⟩
  · exact .inl h
  · exact .inr ⟨e, he, ce, (endCode_loc e).trans hce, hp⟩

instance lienLawsLoc [ExactFits Loc K B] : LienLaws World (LCode Loc K B) where
  same_refl _ _ _ := ResCore.same_refl
  same_symm := ResCore.same_symm
  same_trans hf := ResCore.same_trans hf
  same_mono hL hD h := ResCore.same_mono hL hD h
  claims_fits hf hc := claims_fits_loc (ExactFits.exact _ _ hf) hc
  resC h hS hu := ⟨hu.1, (ResCore.resC_of_claims h hS hu).2, hu.2⟩

end BorrowCheck.BL.Islands2.Lodger
