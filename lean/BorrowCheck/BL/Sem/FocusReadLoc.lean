module

public import BorrowCheck.BL.Sem.NoBusyLoc
public import BorrowCheck.BL.Logic.IslandsQuietBy

@[expose] public noncomputable section

/-! L4, located: the read at a place focus. A content seated at `ℓ` at the level `l`, beside a way back quiet at
    `g ≤ l` away from `φ`, and a frame with no busy end, has its seat read in the memory, unless `φ ℓ`. -/

set_option linter.unusedSectionVars false

namespace BorrowCheck.BL.RawI

open Iris Iris.BI Timed IslandsI

variable {GF : BundledGFunctors} {Loc Val K B : Type} [LocGeom Loc] [Mem GF Loc Val B] [Leaf K B] [LeafLe World K]
  [DecidableEq Loc] [DecidableEq K] [DecidableEq B] [IslandsTok GF (LCode Loc K B)] [IslandsIdxTok0 GF (LCode Loc K B)] [IslandsExTok GF] [LeafI GF K]
  [IslandsG GF (LCode Loc K B) interpI] [IslandsO GF (LCode Loc K B) interpI]

local notation "T" => tProp GF (LCode Loc K B)

theorem noBusy_holdsE {e : Islands2.End (LCode Loc K B)} {P : T} (h : NoBusy P) : NoBusy (holdsE e P) :=
  fun w f => by
    show iprop(⌜e ∈ f⌝ ∧ P w f) ⊢ Graded.only _ (holdsE e P w) f
    rw [Graded.only_at]
    refine pure_elim_left fun he => (h w f).trans ?_
    show Graded.only _ (P w) f ⊢ _
    rw [Graded.only_at]
    exact and_mono .rfl (and_intro (pure_intro he) .rfl)

theorem noBusy_seatedC {l : ℚ} {x : Loc} {c : LCode Loc K B} {P : T} (h : NoBusy P) : NoBusy (SeatedC l x c P) := by
  unfold SeatedC
  exact noBusy_or (noBusy_pure_and fun _ => h) (noBusy_exists fun _ => noBusy_exists fun _ => noBusy_exists fun _ =>
    noBusy_pure_and fun _ => noBusy_sep (noBusy_holdsE h) noBusy_liftI)

theorem noBusy_seatR {l : ℚ} {σ : Share CAtom K B} {ℓ : Loc} : NoBusy (SeatR (GF := GF) l σ ℓ) :=
  noBusy_seatedC (rawI_noBusy σ ℓ)

/-- The quiet condition at the seat of a focus: raise the seating above the focus level. -/
theorem focus_quietAbove {φ : Loc → Prop} {g : Option ℚ} {l : ℚ} {σ : Share CAtom K B} {ℓ : Loc} {W R : T}
    (hx : ¬ φ ℓ) (hg : ∀ l₀, g = some l₀ → l₀ ≤ l) (hR : NoBusy R) :
    SeatR l σ ℓ ∗ quietBy φ g W ∗ R ⊢@{T} ∃ l₁, ⌜l < l₁⌝ ∧ quietAbove l₁ ℓ iprop(SeatR l₁ σ ℓ ∗ W ∗ R) := by
  iintro ⟨HS, HW, HR⟩
  ihave ⟨%l₁, %hl, HS⟩ := seatedC_raise (GF := GF) (C := LCode Loc K B) (P := rawI σ ℓ) (l := l) (x := ℓ)
    (c := (σ, ℓ)) $$ HS
  iexists l₁
  isplit
  · ipureintro; exact hl
  iapply (quietBy_quietAbove (φ := φ) (g := g) (P := iprop(SeatR l₁ σ ℓ ∗ W ∗ R)) hx fun l₀ e => (hg l₀ e).trans_lt hl)
  ihave HS := (noBusy_seatR (GF := GF) (l := l₁) (σ := σ) (ℓ := ℓ)).trans (quietBy_of_only (φ := φ) (g := g)) $$ HS
  ihave HR := hR.trans (quietBy_of_only (φ := φ) (g := g)) $$ HR
  iapply (quietBy_sep (φ := φ) (g := g) (A := SeatR l₁ σ ℓ) (B := iprop(W ∗ R)))
  isplitl [HS]
  · iexact HS
  iapply (quietBy_sep (φ := φ) (g := g) (A := W) (B := R))
  iframe

variable [IslandsSeatLive GF (LCode Loc K B) interpI]

/-- The read at a place focus. -/
theorem focus_read {w : World} {S : Mem.St GF} {φ : Loc → Prop} {g : Option ℚ} {l : ℚ} {σ : Share CAtom K B}
    {ℓ : Loc} {W R : T} (hx : ¬ φ ℓ) (hg : ∀ l₀, g = some l₀ → l₀ ≤ l) (hR : NoBusy R) :
    ClI w iprop(SeatR l σ ℓ ∗ quietBy φ g W ∗ R) ∗ Mem.state S ⊢
      |==> (⌜∃ v, Mem.reads S ℓ v⌝ ∗ ClI w iprop(SeatR l σ ℓ ∗ W ∗ R) ∗ Mem.state S) := by
  iintro ⟨Hc, HS⟩
  ihave Hc := IslandsG.cl_mono (interp := interpI) (focus_quietAbove (W := W) hx hg hR) $$ Hc
  ihave ⟨%l₁, Hc⟩ := IslandsI.cl_exists (interp := interpI) $$ Hc
  ihave ⟨%hl, Hc⟩ := cl_pure_outI $$ Hc
  imod (own_live σ (l := l₁) (R := iprop(W ∗ R))) $$ [Hc HS] with ⟨%hr, Hc, HS⟩
  · iframe
  imodintro
  iframe HS
  isplit
  · ipureintro; exact hr
  iapply (IslandsG.cl_mono (interp := interpI) (quietAbove_elim.trans
    (sep_mono_left (seatedC_lower (GF := GF) (C := LCode Loc K B) hl.le))))
  iexact Hc

end BorrowCheck.BL.RawI
