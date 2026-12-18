module

public import BorrowCheck.BL.Logic.ModelLdTLNLU

@[expose] public noncomputable section

/-! L3: `normSL` of `IslandsIdxL` over the lodger's registry. One round at level `l`: `normSUA`, the head split; at a
    live lender its island is checked out (I-12), its content normalised by the round at the lender's level, checked
    back in (I-13) and plugged. The registry is read with its levels in a fixed finite `M` (`UMM M`); the lender's
    level is in `M` and above `l`, so the rounds are counted by `(M.filter (l < ·)).card`; every registry has some
    `M` (`updLR_ofM`). -/

set_option linter.unusedSectionVars false
set_option linter.deprecated false

namespace BorrowCheck.BL.IslandsI

open Iris Iris.BI Iris.Std Timed
open Islands2 (Codes Laws Pin RegG IReq UpdG UpdG_mono LvlM FinM regXSeat regXSeatM)
open Islands2.Lodger (RegLG Liens LienLaws)
open Islands2.Seat (SeatCodes)
open Islands2.Seat.SeatCodes (seat celled)

variable {GF : BundledGFunctors} {C : Type} [DecidableEq C] [Codes World C] [RegG GF World C] [RegLG GF C]
  [Liens World C] [Laws World C] [LienLaws World C] [Islands2.RegXExtra GF World C]
  {X : Type} [SeatCodes C X] [DecidableEq X] [∀ x c, Decidable (SeatCodes.cellAt (C := C) x c)]

attribute [local instance] idxCodesLR

variable {interp : C → tProp GF C}

theorem finR_persistentLR {t : Slot} {c : C} {f : Finset (Islands2.End C)} :
    Persistent (IslandsTok.FinR (GF := GF) t c f) :=
  inferInstanceAs (Persistent (FinM (GF := GF) (W := World) t c f))

attribute [local instance] finR_persistentLR

theorem lvlR_persistentLR {t : Slot} {l : ℚ} {p : C} : Persistent (IslandsTok.LvlR (GF := GF) t l p) :=
  inferInstanceAs (Persistent (LvlM (GF := GF) (W := World) t l p))

attribute [local instance] lvlR_persistentLR

theorem evLog_persistentLR {Zs : List (Slot × C × Finset (Islands2.End C))} {Ds : List Atom} :
    Persistent (evLog (GF := GF) Zs Ds) := by
  unfold evLog evFin; infer_instance

attribute [local instance] evLog_persistentLR

section Merge

variable (M : Finset ℚ)

theorem fin_agree_listM {t : Slot} {c : C} {f : Finset (Islands2.End C)} :
    ∀ {Zs : List (Slot × C × Finset (Islands2.End C))},
    liftI (IslandsTok.FinR (GF := GF) t c f) ∗ evFin Zs ⊢
      updOf (UMM interp M) iprop(⌜∀ z ∈ Zs, z.1 = t → z.2.1 = c⌝ ∧ evFin Zs)
  | [] => (sep_elim_right.trans (and_intro (pure_intro (by simp)) .rfl)).trans updM_intro
  | z :: Zs => by
    have : Persistent (IslandsTok.FinR (GF := GF) t c f) := finR_persistentLR
    have : Persistent (IslandsTok.FinR (GF := GF) z.1 z.2.1 z.2.2) := finR_persistentLR
    refine (sep_mono_right evFin_cons.1).trans ?_
    iintro ⟨#HF, #Hz, HZs⟩
    imod (fin_agree_listM (t := t) (c := c) (f := f) (Zs := Zs)) $$ [HZs] with ⟨%hZs, HZs⟩
    · isplitl []; iexact HF; iexact HZs
    by_cases ht : z.1 = t
    · obtain ⟨t', c', f'⟩ := z
      obtain rfl : t' = t := ht
      imod (umM_fin_agree M (interp := interp) (t := t') (c := c) (c' := c') (f := f) (f' := f')) $$ [] with Hag
      · isplitl []; iexact HF; iexact Hz
      ihave %hag := (liftI_pure_out (GF := GF) (C := C)) $$ Hag
      imodintro
      isplit
      · ipureintro
        intro z hz hzt
        rcases List.mem_cons.1 hz with rfl | hz
        · exact hag.1
        · exact hZs z hz hzt
      · iapply (evFin_cons (GF := GF) (C := C)).2; isplitl []; iexact Hz; iexact HZs
    · imodintro
      isplit
      · ipureintro
        intro z' hz hzt
        rcases List.mem_cons.1 hz with rfl | hz
        · exact absurd hzt ht
        · exact hZs z' hz hzt
      · iapply (evFin_cons (GF := GF) (C := C)).2; isplitl []; iexact Hz; iexact HZs

/-- MERGE: the certificates held form a functional log. -/
theorem evFin_funLM : ∀ {Zs : List (Slot × C × Finset (Islands2.End C))},
    evFin (GF := GF) Zs ⊢ updOf (UMM interp M) iprop(⌜FunL (finOf Zs)⌝ ∧ evFin Zs)
  | [] => (and_intro (pure_intro fun _ _ _ ⟨_, h⟩ => by simp at h) .rfl).trans updM_intro
  | z :: Zs => by
    have : Persistent (IslandsTok.FinR (GF := GF) z.1 z.2.1 z.2.2) := finR_persistentLR
    refine evFin_cons.1.trans ?_
    iintro ⟨#Hz, HZs⟩
    imod (evFin_funLM (Zs := Zs)) $$ HZs with ⟨%hF, HZs⟩
    imod (fin_agree_listM M (interp := interp) (t := z.1) (c := z.2.1) (f := z.2.2) (Zs := Zs)) $$ [HZs]
      with ⟨%hz, HZs⟩
    · isplitl []; iexact Hz; iexact HZs
    imodintro
    isplit
    · ipureintro
      have hz' : ∀ c₁, finOf Zs z.1 c₁ → c₁ = z.2.1 := fun c₁ ⟨f₁, h⟩ => hz _ h rfl
      intro t c₁ c₂ ⟨f₁, h₁⟩ ⟨f₂, h₂⟩
      rcases List.mem_cons.1 h₁ with e₁ | g₁ <;> rcases List.mem_cons.1 h₂ with e₂ | g₂
      · rw [← e₁] at e₂; exact (Prod.ext_iff.1 (Prod.ext_iff.1 e₂).2).1.symm
      · subst e₁; exact (hz' c₂ ⟨f₂, g₂⟩).symm
      · subst e₂; exact hz' c₁ ⟨f₁, g₁⟩
      · exact hF t c₁ c₂ ⟨f₁, g₁⟩ ⟨f₂, g₂⟩
    · iapply (evFin_cons (GF := GF) (C := C)).2; isplitl []; iexact Hz; iexact HZs

theorem sameU_exactM {c c' : C} {Y : tProp GF C} :
    SameU c c' ∗ Y ⊢ updOf (UMM interp M) iprop(∃ (Zs : List (Slot × C × Finset (Islands2.End C))) (Ds : List Atom),
      ⌜IdxCodes.same (finOf Zs) (· ∈ Ds) c c'⌝ ∧ (evLog Zs Ds ∗ Y)) := by
  unfold SameU evLog
  iintro ⟨⟨%Zs, %Ds, %h, HF, HD⟩, HY⟩
  imod (evFin_funLM M (interp := interp) (Zs := Zs)) $$ HF with ⟨%hF, HF⟩
  imodintro
  iexists Zs, Ds
  isplit
  · ipureintro; exact h _ _ (fun _ _ h => h) hF (fun _ h => h)
  · iframe

end Merge

theorem sameU_of_same {c c' : C} {Zs : List (Slot × C × Finset (Islands2.End C))} {Ds : List Atom}
    (h : IdxCodes.same (finOf Zs) (· ∈ Ds) c c') : evLog (GF := GF) Zs Ds ⊢ SameU c c' := by
  unfold SameU
  iintro HE
  iexists Zs, Ds
  iframe HE
  ipureintro
  exact ⟨fun L D hL _ hD => LienLaws.same_mono hL hD h, trivial⟩

variable [SeatReads GF C X interp] (R : IReq (ii interp)) (hU : HeadReq interp)

end BorrowCheck.BL.IslandsI
