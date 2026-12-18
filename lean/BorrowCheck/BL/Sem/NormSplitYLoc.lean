module

public import BorrowCheck.BL.Sem.TypedI
public import BorrowCheck.BL.Sem.NLeCongLoc

@[expose] public noncomputable section

/-! L4, located: the registry's split of a place in `NLe` form (`NormSplitY`), from NLe-CONG and the certified pull;
    no `Laws.unf_eq`. -/

set_option linter.unusedSectionVars false

namespace BorrowCheck.BL.RawI

open Iris Iris.BI Timed IslandsI
open Islands2 (Codes Laws)
open ResCore (ResLaws)

variable {GF : BundledGFunctors} {Loc Val K B : Type} [LocGeom Loc] [Mem GF Loc Val B] [Leaf K B] [LeafLe World K]
  [DecidableEq Loc] [DecidableEq K] [DecidableEq B] [IslandsTok GF (LCode Loc K B)] [IslandsIdxTok0 GF (LCode Loc K B)]
  [IslandsExTok GF] [LeafI GF K]
  [IslandsG GF (LCode Loc K B) interpI] [IslandsO GF (LCode Loc K B) interpI]
  [ResLaws (Codes.unf (W := World) (C := LCode Loc K B))]

local notation "T" => tProp GF (LCode Loc K B)

attribute [local instance] IslandsG.fin_persistent

instance leU_affine {c p : LCode Loc K B} : Affine (leU (GF := GF) c p) := by unfold leU; infer_instance

theorem leU_locLay {c₀ : LCode Loc K B} {P : Share CAtom K B} {ℓ : Loc} :
    leU c₀ (P, ℓ) ⊢@{T} ⌜c₀.2 = ℓ ∧ c₀.1.layout = P.layout⌝ ∧ leU c₀ (P, ℓ) := by
  unfold leU
  iintro ⟨%R, %Zs, %Ds, %hR, HZ, #HF⟩
  ihave %h1 := leF_loc (GF := GF) (r := R) (q := (P, ℓ)) $$ HF
  ihave %h2 := leF_layout (GF := GF) (r := R) (q := (P, ℓ)) $$ HF
  isplit
  · ipureintro
    exact ⟨(ResLaws.loc hR).symm.trans h1, (ResLaws.layout hR).trans h2⟩
  · iexists R, Zs, Ds
    isplit; ipureintro; exact hR
    iframe HZ HF

/-- At a dead lender, in `ExhY` form: its key at the exact content, the content delivered at any footprint. -/
theorem key_exhY {s : Slot} {R : Share CAtom K B} {ℓ : Loc} {pk : LCode Loc K B} {X : T} :
    IslandsI.Key s KMode.show (R, ℓ) pk ∗ (rawI R ℓ -∗ X) ⊢@{T} ExhY interpI s (R, ℓ) X := by
  unfold ExhY
  iintro ⟨HK, HW⟩
  iright; iexists pk; iframe HK
  iintro %f HA
  ihave ⟨-, HA⟩ := (show Dl0X interpI s (R, ℓ) (R, ℓ) f ⊢@{T} iprop(leU (R, ℓ) (R, ℓ) ∗ atFp f (interpI (R, ℓ)))
    from .rfl) $$ HA
  ihave HA := atFp_only (GF := GF) (Loc := Loc) (K := K) (B := B) $$ HA
  ihave HA := onlyE_elim (GF := GF) (Loc := Loc) (K := K) (B := B) $$ HA
  iexists 0
  iapply (opens_intro (GF := GF) (C := LCode Loc K B) (Dl := Dl0X interpI) (n := 0) (P := X))
  iapply HW; iexact HA

end BorrowCheck.BL.RawI
