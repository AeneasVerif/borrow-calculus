module

public import BorrowCheck.BL.Logic.ModelLdTLN
public import BorrowCheck.BL.Logic.ModelLdTLO
public import BorrowCheck.BL.Logic.ModelLdOwnNormU
public import BorrowCheck.BL.Logic.IslandsIdx

@[expose] public noncomputable section

/-! L3: the normalisation as an unfolding (`normU` / `normSU` of `IslandsIdxW`) over the lodger's registry: the loop
    `norm_lawLRU` along `SameU`, a dead show lender read by its key alone. -/

set_option linter.unusedSectionVars false
set_option linter.deprecated false

namespace BorrowCheck.BL.IslandsI

open Iris Iris.BI Iris.Std Timed
open Islands (IWorld Newly)
open Islands2 (Codes Laws Pin RegG IReq UpdG UpdG_mono LvlM FinM regXSeat)
open Islands2.Lodger (RegLG Liens LienLaws GOL)
open Islands2.Seat (SeatCodes)
open Islands2.Seat.SeatCodes (seat)

section Exact

variable {GF : BundledGFunctors} {C : Type} [DecidableEq C] [Codes World C] [IdxCodes C] [Laws World C]
  [IslandsTok GF C] {interp : C → tProp GF C} {X₀ : Type} [SeatCodes C X₀] [IslandsG GF C interp]
  [IslandsFin GF C interp]

/-- MERGE: the log of a `SameU` is functional, so it gives `same` at the log itself. -/
theorem sameU_exact {c c' : C} {Y : tProp GF C} :
    SameU c c' ∗ Y ⊢ upd (interp := interp) iprop(∃ (Zs : List (Slot × C × Finset (Islands2.End C))) (Ds : List Atom),
      ⌜IdxCodes.same (finOf Zs) (· ∈ Ds) c c'⌝ ∧ (evLog Zs Ds ∗ Y)) := by
  unfold SameU evLog
  iintro ⟨⟨%Zs, %Ds, %h, HF, HD⟩, HY⟩
  imod (evFin_funL (interp := interp) (Zs := Zs)) $$ HF with ⟨%hF, HF⟩
  imodintro
  iexists Zs, Ds
  isplit
  · ipureintro; exact h _ _ (fun _ _ h => h) hF (fun _ h => h)
  · iframe

theorem normU_of_sameU {P : tProp GF C} {G : World → C → Prop} {c : C} {Y : C → tProp GF C}
    (h : P ⊢ upd (interp := interp) iprop(∃ c', SameU c c' ∗ now (G · c') ∗ Y c')) :
    P ⊢ upd (interp := interp) iprop(∃ (c' : C) (Zs : List (Slot × C × Finset (Islands2.End C))) (Ds : List Atom),
      ⌜IdxCodes.same (finOf Zs) (· ∈ Ds) c c'⌝ ∧ (evLog Zs Ds ∗ now (G · c') ∗ Y c')) :=
  h.trans <| (IslandsG.upd_mono (exists_elim fun c' => sameU_exact.trans (IslandsG.upd_mono
    (exists_intro (Ψ := fun c' => iprop(∃ (Zs : List (Slot × C × Finset (Islands2.End C))) (Ds : List Atom),
      ⌜IdxCodes.same (finOf Zs) (· ∈ Ds) c c'⌝ ∧ (evLog Zs Ds ∗ now (G · c') ∗ Y c'))) c')))).trans
    IslandsG.upd_trans

end Exact

variable {GF : BundledGFunctors} {C : Type} [DecidableEq C] [Codes World C] [RegG GF World C] [RegLG GF C]
  [Liens World C] [Laws World C] [LienLaws World C] [Islands2.RegXExtra GF World C]
  {X : Type} [SeatCodes C X] [DecidableEq X] [∀ x c, Decidable (SeatCodes.cellAt (C := C) x c)]

attribute [local instance] idxCodesLR

section Same

theorem sameU_refl {c : C} : (emp : tProp GF C) ⊢ SameU c c := by
  unfold SameU
  iintro -
  iexists [], []
  isplit
  · ipureintro; exact fun L D _ _ _ => LienLaws.same_refl L D c
  · iapply (evLog_nil (GF := GF) (C := C)); iempintro

theorem sameU_trans {a b c : C} : SameU a b ∗ SameU b c ⊢@{tProp GF C} SameU a c := by
  unfold SameU
  iintro ⟨⟨%Z₁, %D₁, %h₁, H₁⟩, ⟨%Z₂, %D₂, %h₂, H₂⟩⟩
  iexists Z₁ ++ Z₂, D₁ ++ D₂
  isplit
  · ipureintro
    intro L D hL hF hD
    exact LienLaws.same_trans hF
      (h₁ L D (fun t c ⟨f, hf⟩ => hL t c ⟨f, List.mem_append_left _ hf⟩) hF
        (fun a h => hD a (List.mem_append_left _ h)))
      (h₂ L D (fun t c ⟨f, hf⟩ => hL t c ⟨f, List.mem_append_right _ hf⟩) hF
        (fun a h => hD a (List.mem_append_right _ h)))
  · iapply (evLog_app (GF := GF) (C := C)); iframe

theorem sameU_fp0 {c c' : C} : Fp0 (SameU (GF := GF) c c') :=
  fp0_exists fun _ => fp0_exists fun _ => fp0_of and_elim_r (fp0_sep (fp0_bigSepL (fun _ => fp0_liftI) _)
    (fp0_bigSepL (fun _ => fp0_now) _))

/-- `SameU` at the world `w`, read without ends; `sameAtLR w c' c`: `c'` is the newer code. -/
def sameAtLR (w : World) (c' c : C) : IProp GF := (SameU c c' : tProp GF C) w ∅

theorem sameAtLR_trans {w : World} {a b c : C} : sameAtLR (GF := GF) w a b ∗ sameAtLR w b c ⊢ sameAtLR w a c :=
  (sep_comm.1.trans (Graded.sep_intro_at (P := (SameU c b : tProp GF C) w) (Q := (SameU b a : tProp GF C) w)
    (f₁ := ∅) (f₂ := ∅) (Finset.empty_union ∅).symm (Finset.disjoint_empty_left _))).trans
    (at₂ (sameU_trans (GF := GF) (C := C)) w ∅)

theorem sameU_embedAtLR {w : World} {c' c : C} : (SameU c c' : tProp GF C) w ⊢ Graded.embed (sameAtLR w c' c) :=
  fp0_embed sameU_fp0

theorem sameAtLR_refl {w : World} {c : C} : (emp : LP GF C) ⊢ Graded.embed (sameAtLR (GF := GF) w c c) :=
  (Pw.entails_iff.mp (sameU_refl (GF := GF) (C := C) (c := c)) w).trans sameU_embedAtLR

end Same

variable {interp : C → tProp GF C}

end BorrowCheck.BL.IslandsI
