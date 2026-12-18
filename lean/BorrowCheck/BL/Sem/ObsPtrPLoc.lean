module

public import BorrowCheck.BL.Sem.ValueI

@[expose] public noncomputable section

/-! L4, located: a pointer cell observed in the state. -/

set_option linter.unusedSectionVars false
set_option linter.concreteInstances false

namespace BorrowCheck.BL.RawI

open Iris Iris.BI Timed IslandsI
open BorrowCheck.BC FromBC

variable {GF : BundledGFunctors} {Loc Val : Type} [Adts] [LocGeom Loc] [Mem GF Loc Val Shape] [DecidableEq Loc]
  [IslandsTok GF (LCode Loc BCK Shape)] [IslandsIdxTok0 GF (LCode Loc BCK Shape)]

local notation "TP" => tProp GF (LCode Loc BCK Shape)

/-- A pointer cell observed in the state: the pointer read, its target's reads fit the layout. -/
theorem obs_ptrP {S : Mem.St GF} {ℓ ℓ' : Loc} {b : Shape} {L : Layout Shape} :
    liftI (Mem.state S) ∗ liftI (Mem.ptr ℓ b ℓ' L) ⊢@{TP}
      ⌜∃ w, Mem.reads S ℓ w ∧ Mem.IsPtr (GF := GF) w b ℓ' L ∧
        ∀ v', Mem.reads S ℓ' v' → Mem.Fits (GF := GF) (Loc := Loc) v' L⌝ := by
  refine liftI_sep.2.trans ((liftI_mono ?_).trans ((lift_mono Graded.embed_pure).trans lift_pure.1))
  unfold Mem.ptr
  refine sep_exists_left.1.trans (exists_elim fun w => ?_)
  have h1 : (iprop(Mem.state S ∗ (Mem.pt ℓ w ∗ ⌜Mem.IsPtr (GF := GF) w b ℓ' L⌝ ∗ Mem.laid ℓ' L)) : IProp GF) ⊢
      ⌜Mem.reads S ℓ w⌝ := (sep_mono_right sep_elim_left).trans Mem.pt_reads
  have h2 : (iprop(Mem.state S ∗ (Mem.pt ℓ w ∗ ⌜Mem.IsPtr (GF := GF) w b ℓ' L⌝ ∗ Mem.laid ℓ' L)) : IProp GF) ⊢
      ⌜∀ v', Mem.reads S ℓ' v' → Mem.Fits (GF := GF) (Loc := Loc) v' L⌝ :=
    (sep_mono_right (sep_elim_right.trans sep_elim_right)).trans Mem.laid_fits
  have h3 : (iprop(Mem.state S ∗ (Mem.pt ℓ w ∗ ⌜Mem.IsPtr (GF := GF) w b ℓ' L⌝ ∗ Mem.laid ℓ' L)) : IProp GF) ⊢
      ⌜Mem.IsPtr (GF := GF) w b ℓ' L⌝ := sep_elim_right.trans (sep_elim_right.trans sep_elim_left)
  refine (and_intro h1 (and_intro h3 h2)).trans ?_
  refine (and_mono .rfl pure_and.1).trans (pure_and.1.trans (pure_mono fun ⟨a, b', c⟩ => ⟨w, a, b', c⟩))

end BorrowCheck.BL.RawI
