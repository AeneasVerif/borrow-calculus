module

public import BorrowCheck.BL.Spec.HerLaws

@[expose] public section

/-! Coinduction up to the order at `LeHf`: an owner's candidate `R` closed under the owner's step up to
    `UptoO LeHf R`, and a frozen candidate `F` (in the reader's order) closed under the frozen step up to
    `UptoO (LeF LeHf) F`, are inside `LeHf` and `LeF LeHf`. The dues may use that the owner's closure unfolds. -/

namespace BorrowCheck.BL

universe u x w

variable {W : Type u} {A : Type} {K : Type x} {B : Type w} [Worlds W A] [Leaf K B] [LeafLe W K]

open Worlds (dead)

section UptoHf
variable {R F : Rel W A K B}

theorem uptoF_leR (hFr : ∀ w x y, F w x y → w ⊩ x ≤ʳ y) {w : W} {x y : Share A K B}
    (h : UptoO (LeF LeHf) F w x y) : w ⊩ x ≤ʳ y := by
  have one : ∀ {x y : Share A K B}, ((∃ w₀, w₀ ≤ w ∧ F w₀ x y) ∨ LeF LeHf w x y) → w ⊩ x ≤ʳ y := by
    rintro x y (⟨w₀, hw, g⟩ | g)
    · exact leR_mono (hFr _ _ _ g) hw
    · exact leF_leR g
  induction h with
  | single g => exact one g
  | tail _ g ih => exact leR_trans ih (one g)

/-- **Coinduction up to `LeHf`**, heads first, then the dues knowing that the owner's closure unfolds. -/
theorem leHf_coind_upto (hFr : ∀ w x y, F w x y → w ⊩ x ≤ʳ y)
    (hH : ∀ w x y, R w x y → ∀ v, w ≤ v → (x.hd (dead v)).Match (UptoO LeHf R) v (y.hd (dead v)) ∧
      (x.hdR (dead v)).MatchR LeR v (y.hdR (dead v)))
    (hHf : Unfolds (UptoO LeHf R) → ∀ w x y, R w x y → ∀ v, w ≤ v →
      (x.hdR (dead v)).MatchRf (UptoO LeHf R) (UptoO (LeF LeHf) F) v (y.hdR (dead v)))
    (hP : Unfolds (UptoO LeHf R) → ∀ w x y, R w x y → PayCl (UptoO LeHf R) w x y)
    (hF : Unfolds (UptoO LeHf R) → ∀ w x y, F w x y → StepF (UptoO LeHf R) (UptoO (LeF LeHf) F) w x y) :
    (∀ w x y, UptoO LeHf R w x y → w ⊩ x ≤ₕ y) ∧ (∀ w x y, UptoO (LeF LeHf) F w x y → LeF LeHf w x y) := by
  have hYR : ∀ v (x y : Share A K B), UptoO (LeF LeHf) F v x y → v ⊩ x ≤ʳ y := fun _ _ _ g => uptoF_leR hFr g
  have iX : LeHf ≤ UptoO LeHf R := fun _ _ _ g => .single (.inr g)
  have iY : LeF LeHf ≤ UptoO (LeF LeHf) F := fun _ _ _ g => .single (.inr g)
  have hU : Unfolds (UptoO LeHf R) := by
    have lnk : ∀ {w v : W} {x y : Share A K B}, w ≤ v → ((∃ w₀, w₀ ≤ w ∧ R w₀ x y) ∨ LeHf w x y) →
        (x.hd (dead v)).Match (UptoO LeHf R) v (y.hd (dead v)) ∧
          (x.hdR (dead v)).MatchR LeR v (y.hdR (dead v)) := by
      rintro w v x y hv (⟨w₀, hw, g⟩ | g)
      · exact hH w₀ x y g v (hw.trans hv)
      · exact ⟨Head.match_mono (fun _ _ _ g => iX _ _ _ g) ((leHf_iff.1 g).1 v hv).1, leR_iff.1 (leHf_leR g) v hv⟩
    intro w v x y hv c
    induction c with
    | single g => exact .single (lnk hv g)
    | tail _ g ih => exact .tail ih (lnk hv g)
  have hPR := hP hU
  have TrX : ∀ u (x y z : Share A K B), UptoO LeHf R u x y → UptoO LeHf R u y z → UptoO LeHf R u x z :=
    fun _ _ _ _ => Relation.TransGen.trans
  have TrY : ∀ u (x y z : Share A K B), UptoO (LeF LeHf) F u x y → UptoO (LeF LeHf) F u y z →
      UptoO (LeF LeHf) F u x z := fun _ _ _ _ => Relation.TransGen.trans
  have compR : ∀ {w : W} {x y z : Share A K B} (v : W), w ≤ v →
      (x.hdR (dead v)).MatchRf (UptoO LeHf R) (UptoO (LeF LeHf) F) v (y.hdR (dead v)) →
      (y.hdR (dead v)).MatchRf (UptoO LeHf R) (UptoO (LeF LeHf) F) v (z.hdR (dead v)) →
      (x.hdR (dead v)).MatchRf (UptoO LeHf R) (UptoO (LeF LeHf) F) v (z.hdR (dead v)) :=
    fun v _ m1 m2 => Head.matchRf_trans (TrY v) (fun u _ => TrX u)
      (fun _ _ g => layout_eq_of_leR (hYR _ _ _ g)) (fun _ _ g => hollow_of_leR (hYR _ _ _ g)) m1 m2
  refine leHf_coind₂ (X := UptoO LeHf R) (Y := UptoO (LeF LeHf) F) (fun w x z c => ?_) (fun w x z c => ?_)
  · have lnk : ∀ {x y : Share A K B}, ((∃ w₀, w₀ ≤ w ∧ R w₀ x y) ∨ LeHf w x y) →
        StepHY (UptoO LeHf R) (UptoO (LeF LeHf) F) w x y := by
      rintro x y (⟨w₀, hw, g⟩ | g)
      · exact ⟨fun v hv => ⟨(hH w₀ x y g v (hw.trans hv)).1, hHf hU w₀ x y g v (hw.trans hv)⟩,
          (hPR w₀ x y g).future hw⟩
      · exact StepHY.mono iX iY _ _ _ (leHf_iff.1 g)
    have comp : ∀ {x y z : Share A K B}, StepHY (UptoO LeHf R) (UptoO (LeF LeHf) F) w x y →
        StepHY (UptoO LeHf R) (UptoO (LeF LeHf) F) w y z → StepHY (UptoO LeHf R) (UptoO (LeF LeHf) F) w x z := by
      intro x y z s1 s2
      refine ⟨fun v hv => ⟨?_, compR v hv (s1.1 v hv).2 (s2.1 v hv).2⟩, fun v hv π k C P hm => ?_⟩
      · exact Head.match_trans_of (TrX v) (fun _ _ g => hU.layout_eq g) (fun _ _ g => hU.silent le_rfl g)
          (fun _ _ g => hU.complete le_rfl g) (s1.1 v hv).1 (s2.1 v hv).1
      rcases s1.2 v hv π k C P hm with hCP | ⟨C', P', hm', hCC, hPP⟩
      · exact .inl hCP
      rcases s2.2 v hv π k C' P' hm' with h' | ⟨C'', P'', hm'', h1, h2⟩
      · exact .inl ((hCC.trans h').trans hPP)
      · exact .inr ⟨C'', P'', hm'', hCC.trans h1, h2.trans hPP⟩
    induction c with
    | single g => exact lnk g
    | tail _ g ih => exact comp ih (lnk g)
  · have lnk : ∀ {x y : Share A K B}, ((∃ w₀, w₀ ≤ w ∧ F w₀ x y) ∨ LeF LeHf w x y) →
        StepF (UptoO LeHf R) (UptoO (LeF LeHf) F) w x y := by
      rintro x y (⟨w₀, hw, g⟩ | g)
      · exact (hF hU w₀ x y g).future hw
      · exact StepF.mono iX iY _ _ _ (leF_iff.1 g)
    induction c with
    | single g => exact lnk g
    | tail _ g ih => exact fun v hv => compR v hv (ih v hv) (lnk g v hv)

end UptoHf

end BorrowCheck.BL
