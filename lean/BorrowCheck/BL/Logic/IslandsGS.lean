module

public import BorrowCheck.BL.Logic.Islands
public import Mathlib.Algebra.Order.Ring.Unbundled.Rat

@[expose] public noncomputable section

/-! L2: the address fact of the registry with seats (core2-decided §61 A, §62): `quietAbove` and `IslandsSeatLive`
    (`seat_live`). -/

set_option linter.unusedSectionVars false

namespace BorrowCheck.BL.IslandsI

open Iris Iris.BI Timed
open Islands (IWorld Newly)
open Islands2 (Codes Laws Ready ReadyNew)
open Islands2.Seat (SeatCodes)

variable {GF : BundledGFunctors} {C X : Type} [DecidableEq C] [Codes World C]

/-- No end held is the hole (an opened island, or one being read) of an island seated at `x` of level `l` or above:
    every busy end held carries its island's level and promise, at another seat or below `l`. -/
def quietAbove [IslandsTok GF C] [SeatCodes C X] (l : ℚ) (x : X) (P : tProp GF C) : tProp GF C :=
  fun w f => iprop(P w f ∗ <pers> ∀ (t : Slot), ⌜Islands2.End.busy t ∈ f⌝ → ∃ (l' : ℚ) (p' : C),
    ⌜SeatCodes.seat p' ≠ x ∨ l' < l⌝ ∧ IslandsTok.LvlR t l' p')

section Quiet
variable [IslandsTok GF C] [SeatCodes C X]

/-- The persistent half of `quietAbove` at the footprint `f`. -/
def QuietF (l : ℚ) (x : X) (f : Finset (Islands2.End C)) : IProp GF :=
  iprop(<pers> ∀ (t : Slot), ⌜Islands2.End.busy t ∈ f⌝ → ∃ (l' : ℚ) (p' : C),
    ⌜SeatCodes.seat p' ≠ x ∨ l' < l⌝ ∧ IslandsTok.LvlR t l' p')

theorem quietAbove_at {l : ℚ} {x : X} {P : tProp GF C} {w : World} {f : Finset (Islands2.End C)} :
    quietAbove l x P w f = iprop(P w f ∗ QuietF (GF := GF) l x f) := rfl

instance quietF_persistent {l : ℚ} {x : X} {f : Finset (Islands2.End C)} : Persistent (QuietF (GF := GF) l x f) := by
  unfold QuietF; infer_instance

theorem quietF_mono {l l' : ℚ} {x : X} {f f' : Finset (Islands2.End C)} (hf : f' ⊆ f) (hl : l ≤ l') :
    QuietF (GF := GF) (C := C) l x f ⊢ QuietF l' x f' := by
  unfold QuietF
  iintro #H
  imodintro
  iintro %t %hb
  ihave ⟨%l₀, %p₀, %h, Hl⟩ := H $$ %t %(hf hb)
  iexists l₀, p₀
  isplit
  · ipureintro; rcases h with h | h
    · exact .inl h
    · exact .inr (h.trans_le hl)
  · iexact Hl

theorem quietF_union {l : ℚ} {x : X} {f f₁ f₂ : Finset (Islands2.End C)} (hf : f = f₁ ∪ f₂)
    (h₁ : ∀ e ∈ f₁, ∀ t, e ≠ Islands2.End.busy t) : QuietF (GF := GF) (C := C) l x f₂ ⊢ QuietF l x f := by
  unfold QuietF
  iintro #H
  imodintro
  iintro %t %hb
  have hb2 : Islands2.End.busy t ∈ f₂ := by
    rw [hf, Finset.mem_union] at hb
    exact hb.resolve_left fun h => h₁ _ h t rfl
  iapply H $$ %t %hb2

/-- A part holding no busy end can be set aside from the quiet condition, which then holds of the rest; any level
    above serves the whole. -/
theorem quiet_carry_out {l l' : ℚ} {x : X} {A P : tProp GF C} (hl : l ≤ l') :
    quietAbove l x iprop(A ∗ P) ⊢ quietAbove l' x iprop(A ∗ quietAbove l x P) := fun w f => by
  rw [quietAbove_at, quietAbove_at]
  have key : ∀ f₁ f₂, f = f₁ ∪ f₂ → Disjoint f₁ f₂ →
      (A w f₁ ∗ P w f₂) ∗ QuietF (GF := GF) l x f ⊢ (iprop(A ∗ quietAbove l x P) : tProp GF C) w f :=
    fun f₁ f₂ hf hd => by
      iintro ⟨⟨HA, HP⟩, #HQ⟩
      iapply (Graded.sep_intro_at (P := A w) (Q := quietAbove l x P w) hf hd)
      iframe HA
      rw [quietAbove_at]
      iframe HP
      iapply (quietF_mono (GF := GF) (C := C) (x := x) (hf ▸ Finset.subset_union_right) le_rfl); iexact HQ
  iintro ⟨HAP, #HQ⟩
  isplitl [HAP]
  · iapply (Graded.sep_frame_elim (P := A w) (Q := P w) (A := QuietF (GF := GF) l x f) key)
    isplitl [HAP]; iexact HAP; iexact HQ
  · iapply (quietF_mono (GF := GF) (C := C) (x := x) (subset_refl f) hl); iexact HQ

theorem quiet_carry_in {l l' : ℚ} {x : X} {A P : tProp GF C}
    (hA : A ⊢ only (fun _ e => ∀ t, e ≠ Islands2.End.busy t) A) :
    quietAbove l' x iprop(A ∗ quietAbove l x P) ⊢ quietAbove l x iprop(A ∗ P) := fun w f => by
  rw [quietAbove_at, quietAbove_at]
  have key : ∀ f₁ f₂, f = f₁ ∪ f₂ → Disjoint f₁ f₂ →
      (A w f₁ ∗ quietAbove l x P w f₂) ∗ QuietF (GF := GF) l' x f ⊢
        iprop((iprop(A ∗ P) : tProp GF C) w f ∗ QuietF (GF := GF) l x f) :=
    fun f₁ f₂ hf hd => by
      rw [quietAbove_at]
      iintro ⟨⟨HA, HP, #HQ⟩, -⟩
      ihave ⟨%h₁, HA⟩ := ((hA w f₁).trans (.rfl : _ ⊢ iprop(⌜∀ e ∈ f₁, ∀ t, e ≠ Islands2.End.busy t⌝ ∧ A w f₁))) $$ HA
      isplitl [HA HP]
      · iapply (Graded.sep_intro_at (P := A w) (Q := P w) hf hd); iframe
      · iapply (quietF_union (GF := GF) (C := C) (l := l) (x := x) hf h₁); iexact HQ
  exact Graded.sep_frame_elim (P := A w) (Q := (quietAbove l x P) w) key

theorem quietAbove_mono {l : ℚ} {x : X} {P Q : tProp GF C} (h : P ⊢ Q) : quietAbove l x P ⊢ quietAbove l x Q :=
  fun w f => sep_mono_left (h w f)

theorem quietAbove_exists {l : ℚ} {x : X} {α : Sort _} {Φ : α → tProp GF C} :
    quietAbove l x iprop(∃ a, Φ a) ⊢ ∃ a, quietAbove l x (Φ a) := fun w f => by
  rw [quietAbove_at]
  refine (sep_mono_left (exists_at₂ (Φ := Φ) (w := w) (f := f)).1).trans (sep_exists_right.1.trans ?_)
  exact exists_elim fun a => (exists_intro (Ψ := fun a => quietAbove l x (Φ a) w f) a).trans
    (exists_at₂ (Φ := fun a => quietAbove l x (Φ a)) (w := w) (f := f)).2

end Quiet

/-- The address fact: an end held of an island not ended, with no busy end at its seat of level `l` or above in the
    frame, has its seat read in the memory. -/
class IslandsSeatLive (GF : BundledGFunctors) (C : Type) [DecidableEq C] [Codes World C] [IslandsTok GF C]
    (interp : outParam (C → tProp GF C)) {X : outParam Type} [SeatCodes C X] [IslandsG GF C interp]
    [SeatReads GF C X interp] : Prop where
  seat_live_claim {w : World} {s : Slot} {p p' : C} {l : ℚ} {P : tProp GF C}
      {S : SeatReads.MemS (GF := GF) (C := C) (interp := interp)} :
    IslandsG.Cl (interp := interp) w (quietAbove l (SeatCodes.seat p) iprop(Claim s p ∗ P)) ∗
      SeatReads.stateR (interp := interp) S ∗ IslandsTok.LvlR s l p' ⊢
      |==> (⌜SeatReads.readsAt (interp := interp) S (SeatCodes.seat p)⌝ ∗
        IslandsG.Cl (interp := interp) w (quietAbove l (SeatCodes.seat p) iprop(Claim s p ∗ P)) ∗
        SeatReads.stateR (interp := interp) S)
  seat_live_show {w : World} {s : Slot} {c p p' : C} {l : ℚ} {P : tProp GF C}
      {S : SeatReads.MemS (GF := GF) (C := C) (interp := interp)} :
    IslandsG.Cl (interp := interp) w (quietAbove l (SeatCodes.seat c) iprop(Key s .show c p ∗ P)) ∗
      SeatReads.stateR (interp := interp) S ∗ IslandsTok.LvlR s l p' ⊢
      |==> (⌜SeatReads.readsAt (interp := interp) S (SeatCodes.seat c)⌝ ∗
        IslandsG.Cl (interp := interp) w (quietAbove l (SeatCodes.seat c) iprop(Key s .show c p ∗ P)) ∗
        SeatReads.stateR (interp := interp) S)

end BorrowCheck.BL.IslandsI
