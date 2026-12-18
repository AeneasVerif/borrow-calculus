module

public import BorrowCheck.BL.Sem.NoBusyLoc
public import BorrowCheck.BL.Logic.IslandsQuietBy

@[expose] public noncomputable section

/-! L4, located: a way back that holds, besides parts with no busy end, holes seated at `ℓ` of level at most `l`
    (`HoleQ l ℓ W`): quiet for every `φ` that holds at `ℓ` and for every focus level from `l` on. -/

set_option linter.unusedSectionVars false

namespace BorrowCheck.BL.RawI

open Iris Iris.BI Timed IslandsI

variable {GF : BundledGFunctors} {Loc Val K B : Type} [LocGeom Loc] [Mem GF Loc Val B] [Leaf K B] [LeafLe World K]
  [DecidableEq Loc] [DecidableEq K] [DecidableEq B] [IslandsTok GF (LCode Loc K B)] [IslandsIdxTok0 GF (LCode Loc K B)] [IslandsExTok GF] [LeafI GF K]
  [IslandsG GF (LCode Loc K B) interpI] [IslandsO GF (LCode Loc K B) interpI]

local notation "T" => tProp GF (LCode Loc K B)

theorem noBusy_forall {α : Sort _} (a₀ : α) {Φ : α → T} (h : ∀ a, NoBusy (Φ a)) : NoBusy iprop(∀ a, Φ a) :=
  (and_intro ((forall_elim a₀).trans (h a₀)) .rfl).trans only_and_elim

def HoleQ (l : ℚ) (ℓ : Loc) (W : T) : T :=
  iprop(∀ (φ : Loc → Prop) (g : Option ℚ), ⌜φ ℓ ∨ ∃ l₀, g = some l₀ ∧ l ≤ l₀⌝ → quietBy φ g W)

theorem holeQ_elim {l : ℚ} {ℓ : Loc} {φ : Loc → Prop} {g : Option ℚ} {W : T}
    (h : φ ℓ ∨ ∃ l₀, g = some l₀ ∧ l ≤ l₀) : HoleQ l ℓ W ⊢ quietBy φ g W := by
  unfold HoleQ
  iintro H
  iapply H
  ipureintro; exact h

theorem holeQ_mono {l : ℚ} {ℓ : Loc} {W W' : T} (h : W ⊢ W') : HoleQ l ℓ W ⊢ HoleQ l ℓ W' := by
  unfold HoleQ
  iintro H %φ %g %hq
  iapply (quietBy_mono (φ := φ) (g := g) h)
  iapply H
  ipureintro; exact hq

theorem holeQ_sep_only {l : ℚ} {ℓ : Loc} {W R : T} :
    HoleQ l ℓ W ∗ only (fun _ e => ∀ t, e ≠ Islands2.End.busy t) R ⊢ HoleQ l ℓ iprop(W ∗ R) := by
  unfold HoleQ
  iintro ⟨H, HR⟩ %φ %g %hq
  ihave HR := quietBy_of_only (φ := φ) (g := g) (P := R) $$ HR
  ihave H := H $$ %φ %g %hq
  iapply (quietBy_sep (φ := φ) (g := g) (A := W) (B := R))
  iframe

/-- A hole with its level, beside a part with no busy end. -/
theorem holeQ_hole (hLP : ∀ (s : Slot) (l : ℚ) (p : LCode Loc K B), Persistent (IslandsTok.LvlR (GF := GF) s l p))
    {s : Slot} {π : HPort (LCode Loc K B)} {l : ℚ} {p : LCode Loc K B} {R : T} :
    Hole s π ∗ liftI (IslandsTok.LvlR s l p) ∗ only (fun _ e => ∀ t, e ≠ Islands2.End.busy t) R ⊢
      HoleQ l p.2 iprop(Hole s π ∗ liftI (IslandsTok.LvlR s l p) ∗ R) := by
  have := hLP s l p
  unfold HoleQ
  iintro ⟨HH, #HL, HR⟩ %φ %g %hq
  ihave HR := quietBy_of_only (φ := φ) (g := g) (P := R) $$ HR
  iapply (quietBy_hole (φ := φ) (g := g) (s := s) (π := π) (l := l) (p := p) (P := R) hq)
  iframe HH HR
  iexact HL

/-- The hole of an opened borrow, beside a part with no busy end. -/
theorem holeQ_holeB {a : CAtom} {C P : Share CAtom K B} {L : Layout B} {ℓ : Loc} {l : ℚ} {R W : T}
    (hR : NoBusy R) (h : HoleB a C P L ℓ l ∗ R ⊢ W) : HoleB a C P L ℓ l ∗ R ⊢ HoleQ l ℓ W := by
  refine .trans ?_ (holeQ_mono h)
  unfold HoleB
  iintro ⟨⟨HLd, HH, HL⟩, HR⟩
  ihave HQ := holeQ_hole (fun s l p => IslandsG.lvl_persistent (interp := interpI) s l p) (s := a) (π := .key .edit (C, ℓ) (P, ℓ)) (l := l) (p := (P, ℓ))
    (R := iprop(liftI (Mem.laid ℓ L) ∗ R)) $$ [HH HL HLd HR]
  · iframe HH HL
    iapply (show iprop(liftI (Mem.laid ℓ L) ∗ R) ⊢ _ from noBusy_sep noBusy_liftI hR)
    iframe
  iapply (holeQ_mono (l := l) (ℓ := ℓ) (W := iprop(Hole a (.key .edit (C, ℓ) (P, ℓ)) ∗
    liftI (IslandsTok.LvlR a l (P, ℓ)) ∗ liftI (Mem.laid ℓ L) ∗ R)))
  · iintro ⟨HH, HL, HLd, HR⟩
    iframe HR
    iframe
  iexact HQ

/-- A way back made, in the intuitionistic context, from a hole and a part with no busy end. -/
theorem holeQ_intro {a : CAtom} {C P : Share CAtom K B} {L : Layout B} {ℓ : Loc} {l : ℚ} {R W : T} (hR : NoBusy R) :
    HoleB a C P L ℓ l ∗ R ∗ □ (HoleB a C P L ℓ l ∗ R -∗ W) ⊢ HoleQ l ℓ W :=
  holeQ_holeB (R := iprop(R ∗ □ (HoleB a C P L ℓ l ∗ R -∗ W))) (noBusy_sep hR noBusy_affine) (by
    iintro ⟨HH, HR, #HW⟩
    iapply HW
    iframe)

/-- A quiet way back extended by a part with no busy end, in the intuitionistic context. -/
theorem holeQ_wrap {l : ℚ} {ℓ : Loc} {R W W' : T} (hR : NoBusy R) :
    HoleQ l ℓ W ∗ R ∗ □ (W ∗ R -∗ W') ⊢ HoleQ l ℓ W' := by
  refine .trans ?_ (holeQ_mono (W := iprop(W ∗ R ∗ □ (W ∗ R -∗ W'))) (by
    iintro ⟨HW, HR, #HK⟩
    iapply HK
    iframe))
  iintro ⟨HQ, HR⟩
  iapply (holeQ_sep_only (l := l) (ℓ := ℓ) (W := W) (R := iprop(R ∗ □ (W ∗ R -∗ W'))))
  iframe HQ
  iapply (show iprop(R ∗ □ (W ∗ R -∗ W')) ⊢ _ from noBusy_sep hR noBusy_affine)
  iframe

end BorrowCheck.BL.RawI
