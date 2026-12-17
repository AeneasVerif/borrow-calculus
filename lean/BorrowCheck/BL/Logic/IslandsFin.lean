module

public import BorrowCheck.BL.Logic.IslandsFz

@[expose] public noncomputable section

/-! L2: the registry's final certificates (a class beside `IslandsFz`; the token `FinR` is a field of `IslandsTok`).
    `FinR t c f` is persistent: "the island `t` held exactly the content `c` with the ends `f` when certified, and holds
    it until it is gone". Issued at a show key, at a lock certificate of a dead island, at a show key in a locked content and at an ended claim; no law opens an island
    from it; `doneX` / `pullX` give the content back at the certified footprint. -/

set_option linter.unusedSectionVars false

namespace BorrowCheck.BL.IslandsI

open Iris Iris.BI Timed
open Islands2 (Codes)

variable {GF : BundledGFunctors} {C : Type} [DecidableEq C]

class IslandsFin (GF : BundledGFunctors) (C : Type) [DecidableEq C] [Codes World C] [IslandsTok GF C]
    (interp : outParam (C → tProp GF C)) {X₀ : outParam Type} [Islands2.Seat.SeatCodes C X₀]
    [IslandsG GF C interp] where
  /-- Two final certificates of one island agree. -/
  fin_agree {t : Slot} {c c' : C} {f f' : Finset (Islands2.End C)} :
    liftI (IslandsTok.FinR (GF := GF) t c f) ∗ liftI (IslandsTok.FinR t c' f') ⊢
      updOf (IslandsG.U (interp := interp)) (liftI iprop(⌜c' = c ∧ f' = f⌝))

theorem liftI_pure_out {φ : Prop} : liftI (iprop(⌜φ⌝) : IProp GF) ⊢@{tProp GF C} ⌜φ⌝ :=
  (lift_mono Graded.embed_pure).trans lift_pure.1

section Merge

variable [Codes World C] [Islands2.Laws World C] [IslandsTok GF C] {interp : C → tProp GF C} {X₀ : Type}
  [Islands2.Seat.SeatCodes C X₀] [IslandsG GF C interp] [IslandsFin GF C interp]

theorem evFin_cons {z : Slot × C × Finset (Islands2.End C)} {Zs : List (Slot × C × Finset (Islands2.End C))} :
    evFin (GF := GF) (z :: Zs) ⊣⊢@{tProp GF C} liftI (IslandsTok.FinR (GF := GF) z.1 z.2.1 z.2.2) ∗ evFin Zs :=
  BigSepL.bigSepL_cons (Φ := fun _ (z : Slot × C × Finset (Islands2.End C)) =>
    (liftI (IslandsTok.FinR (GF := GF) z.1 z.2.1 z.2.2) : tProp GF C))

theorem fin_agree_list {t : Slot} {c : C} {f : Finset (Islands2.End C)} :
    ∀ {Zs : List (Slot × C × Finset (Islands2.End C))},
    liftI (IslandsTok.FinR (GF := GF) t c f) ∗ evFin Zs ⊢
      upd (interp := interp) iprop(⌜∀ z ∈ Zs, z.1 = t → z.2.1 = c⌝ ∧ evFin Zs)
  | [] => (sep_elim_right.trans (and_intro (pure_intro (by simp)) .rfl)).trans IslandsG.upd_intro
  | z :: Zs => by
    have : Persistent (IslandsTok.FinR (GF := GF) t c f) := IslandsG.fin_persistent (interp := interp) t c f
    have : Persistent (IslandsTok.FinR (GF := GF) z.1 z.2.1 z.2.2) :=
      IslandsG.fin_persistent (interp := interp) _ _ _
    refine (sep_mono_right evFin_cons.1).trans ?_
    iintro ⟨#HF, #Hz, HZs⟩
    imod (fin_agree_list (t := t) (c := c) (f := f) (Zs := Zs)) $$ [HZs] with ⟨%hZs, HZs⟩
    · isplitl []; iexact HF; iexact HZs
    by_cases ht : z.1 = t
    · obtain ⟨t', c', f'⟩ := z
      obtain rfl : t' = t := ht
      imod (IslandsFin.fin_agree (interp := interp) (t := t') (c := c) (c' := c') (f := f) (f' := f')) $$ [] with Hag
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
theorem evFin_funL : ∀ {Zs : List (Slot × C × Finset (Islands2.End C))},
    evFin (GF := GF) Zs ⊢ upd (interp := interp) iprop(⌜FunL (finOf Zs)⌝ ∧ evFin Zs)
  | [] => (and_intro (pure_intro fun _ _ _ ⟨_, h⟩ => by simp at h) .rfl).trans IslandsG.upd_intro
  | z :: Zs => by
    have : Persistent (IslandsTok.FinR (GF := GF) z.1 z.2.1 z.2.2) :=
      IslandsG.fin_persistent (interp := interp) _ _ _
    refine evFin_cons.1.trans ?_
    iintro ⟨#Hz, HZs⟩
    imod (evFin_funL (Zs := Zs)) $$ HZs with ⟨%hF, HZs⟩
    imod (fin_agree_list (interp := interp) (t := z.1) (c := z.2.1) (f := z.2.2) (Zs := Zs)) $$ [HZs]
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

/-- NLe-SAT: an unfolding below `c` stays below `p` (MERGE under the update). -/
theorem nle_sat {c' c p : C} : NLe c' c ∗ SatF c p ⊢ upd (interp := interp) (SatF c' p) := by
  unfold NLe SatF
  refine sep_exists_right.1.trans (exists_elim fun Z₁ => sep_exists_right.1.trans (exists_elim fun D₁ => ?_))
  refine sep_exists_left.1.trans (exists_elim fun R => sep_exists_left.1.trans (exists_elim fun Z₂ =>
    sep_exists_left.1.trans (exists_elim fun D₂ => ?_)))
  unfold evLog
  iintro ⟨⟨⟨HZ₁, HD₁⟩, HU⟩, %hR, ⟨HZ₂, HD₂⟩, HLe⟩
  ihave HZ := (evFin_app (GF := GF) (C := C) (Zs₁ := Z₁) (Zs₂ := Z₂)).2 $$ [HZ₁ HZ₂]
  · isplitl [HZ₁]; iexact HZ₁; iexact HZ₂
  ihave HD := (BigSepL.bigSepL_append (Φ := fun _ (m : Atom) => (dead m : tProp GF C)) (l₁ := D₁) (l₂ := D₂)).2
    $$ [HD₁ HD₂]
  · isplitl [HD₁]; iexact HD₁; iexact HD₂
  imod (evFin_funL (interp := interp) (Zs := Z₁ ++ Z₂)) $$ HZ with ⟨%hF, HZ⟩
  have htag : fact (fun w => UnfLe (finOf Z₁) (· ∈ D₁) w c' c) ⊢@{tProp GF C}
      ∃ w, ⌜UnfLe (finOf Z₁) (· ∈ D₁) w c' c⌝ ∧ now (· = w) := fact_elim.trans now_tag_log
  ihave ⟨%w, %hU, #Hw⟩ := htag $$ HU
  ihave %hD := (log_deaths_at (GF := GF) (C := C) (w := w) (D₁ ++ D₂)) $$ [Hw HD]
  · isplitl []; iexact Hw; iexact HD
  obtain ⟨R', hR', hle⟩ := hU (finOf (Z₁ ++ Z₂)) (· ∈ D₁ ++ D₂)
    (fun _ _ ⟨f, hf⟩ => ⟨f, List.mem_append_left _ hf⟩) hF (fun _ h => List.mem_append_left _ h)
    (fun a ha => hD a ha) R
    (Islands2.Laws.unf_mono (fun _ _ ⟨f, hf⟩ => ⟨f, List.mem_append_right _ hf⟩)
      (fun _ h => List.mem_append_right _ h) hR)
  have hF' : now (· = w) ⊢@{tProp GF C} fact fun v => ∀ v', v ≤ v' → Codes.le v' R' R :=
    (now_mono (ν := (· = w)) (μ := fun v => ∀ v', v ≤ v' → Codes.le v' R' R) fun _ e => e ▸ hle).trans
      (fact_of_stable fun _ _ hv h v' hv' => h v' (le_trans hv hv'))
  ihave HF := hF' $$ Hw
  ihave HL := (fact_sep_factL (GF := GF) (C := C)) $$ [HF HLe]
  · isplitl [HF]; iexact HF; unfold leF; iexact HLe
  imodintro
  iexists R', Z₁ ++ Z₂, D₁ ++ D₂
  isplit
  · ipureintro; exact hR'
  · isplitl [HZ HD]
    · isplitl [HZ]; iexact HZ; iexact HD
    · have hm : fact (fun v => (∀ v', v ≤ v' → Codes.le v' R' R) ∧ Codes.le v R p) ⊢@{tProp GF C} leF R' p :=
        fact_mono fun v h => Islands2.Laws.le_trans (h.1 v le_rfl) h.2
      iapply hm
      iexact HL

end Merge

end BorrowCheck.BL.IslandsI
