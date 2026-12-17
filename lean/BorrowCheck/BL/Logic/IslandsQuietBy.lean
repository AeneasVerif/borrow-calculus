module

public import BorrowCheck.BL.Logic.IslandsGS

@[expose] public noncomputable section

/-! L2: `quietBy φ g P` — every busy end held by `P` is of an island seated where `φ` holds, or of level at most the
    focus level `g`. The quiet condition a place focus carries for the holes it opened. -/

set_option linter.unusedSectionVars false

namespace BorrowCheck.BL.IslandsI

open Iris Iris.BI Timed
open Islands2 (Codes)
open Islands2.Seat (SeatCodes)

variable {GF : BundledGFunctors} {C X : Type} [DecidableEq C] [Codes World C] [IslandsTok GF C] [SeatCodes C X]

/-- `P` holds no busy end. -/
abbrev noBusyOnly (P : tProp GF C) : tProp GF C := only (fun _ e => ∀ t, e ≠ Islands2.End.busy t) P

/-- A busy end's island is seated where `φ` holds, or its level is at most `g`. -/
def QuietOk (φ : X → Prop) (g : Option ℚ) (l' : ℚ) (p' : C) : Prop :=
  φ (SeatCodes.seat p') ∨ ∃ l₀, g = some l₀ ∧ l' ≤ l₀

/-- The persistent half of `quietBy` at the footprint `f`. -/
def QuietByF (φ : X → Prop) (g : Option ℚ) (f : Finset (Islands2.End C)) : IProp GF :=
  iprop(<pers> ∀ (t : Slot), ⌜Islands2.End.busy t ∈ f⌝ → ∃ (l' : ℚ) (p' : C),
    ⌜QuietOk φ g l' p'⌝ ∧ IslandsTok.LvlR t l' p')

def quietBy (φ : X → Prop) (g : Option ℚ) (P : tProp GF C) : tProp GF C :=
  fun w f => iprop(P w f ∗ QuietByF (GF := GF) φ g f)

theorem quietBy_at {φ : X → Prop} {g : Option ℚ} {P : tProp GF C} {w : World} {f : Finset (Islands2.End C)} :
    quietBy φ g P w f = iprop(P w f ∗ QuietByF (GF := GF) φ g f) := rfl

instance quietByF_persistent {φ : X → Prop} {g : Option ℚ} {f : Finset (Islands2.End C)} :
    Persistent (QuietByF (GF := GF) (C := C) φ g f) := by
  unfold QuietByF; infer_instance

theorem quietByF_mono {φ φ' : X → Prop} {g g' : Option ℚ} {f f' : Finset (Islands2.End C)} (hf : f' ⊆ f)
    (h : ∀ (l' : ℚ) (p' : C), QuietOk φ g l' p' → QuietOk φ' g' l' p') :
    QuietByF (GF := GF) (C := C) φ g f ⊢ QuietByF φ' g' f' := by
  unfold QuietByF
  iintro #H
  imodintro
  iintro %t %hb
  ihave ⟨%l₀, %p₀, %hq, Hl⟩ := H $$ %t %(hf hb)
  iexists l₀, p₀
  isplit
  · ipureintro; exact h _ _ hq
  · iexact Hl

theorem quietByF_union {φ : X → Prop} {g : Option ℚ} {f₁ f₂ : Finset (Islands2.End C)} :
    QuietByF (GF := GF) (C := C) φ g f₁ ∗ QuietByF φ g f₂ ⊢ QuietByF φ g (f₁ ∪ f₂) := by
  unfold QuietByF
  iintro ⟨#H₁, #H₂⟩
  imodintro
  iintro %t %hb
  rcases Finset.mem_union.1 hb with hb | hb
  · iapply H₁ $$ %t %hb
  · iapply H₂ $$ %t %hb

theorem quietBy_mono {φ : X → Prop} {g : Option ℚ} {P Q : tProp GF C} (h : P ⊢ Q) :
    quietBy φ g P ⊢ quietBy φ g Q :=
  fun w f => sep_mono_left (h w f)

theorem quietBy_weaken {φ φ' : X → Prop} {g g' : Option ℚ} {P : tProp GF C}
    (h : ∀ (l' : ℚ) (p' : C), QuietOk φ g l' p' → QuietOk φ' g' l' p') : quietBy φ g P ⊢ quietBy φ' g' P :=
  fun _ _ => sep_mono_right (quietByF_mono (subset_refl _) h)

theorem quietBy_elim {φ : X → Prop} {g : Option ℚ} {P : tProp GF C} : quietBy φ g P ⊢ P :=
  fun _ _ => sep_elim_left

theorem quietBy_sep {φ : X → Prop} {g : Option ℚ} {A B : tProp GF C} :
    quietBy φ g A ∗ quietBy φ g B ⊢ quietBy φ g iprop(A ∗ B) := fun w f => by
  refine Graded.sep_elim_at fun f₁ f₂ hf hd => ?_
  rw [quietBy_at, quietBy_at, quietBy_at]
  iintro ⟨⟨HA, #H₁⟩, HB, #H₂⟩
  isplitl [HA HB]
  · iapply (Graded.sep_intro_at (P := A w) (Q := B w) hf hd); iframe
  · rw [hf]; iapply quietByF_union; isplitl []; iexact H₁; iexact H₂

/-- A part holding no busy end is quiet for any `φ` and `g`. -/
theorem quietBy_of_only {φ : X → Prop} {g : Option ℚ} {P : tProp GF C} :
    only (fun _ e => ∀ t, e ≠ Islands2.End.busy t) P ⊢ quietBy φ g P := fun w f => by
  show iprop(⌜∀ e ∈ f, ∀ t, e ≠ Islands2.End.busy t⌝ ∧ P w f) ⊢ _
  iintro ⟨%hq, HP⟩
  rw [quietBy_at]
  iframe HP
  unfold QuietByF
  imodintro
  iintro %t %hb
  exact absurd rfl (hq _ hb t)

/-- Away from `φ`, a focus quiet at `g` is quiet above every level beyond `g`. -/
theorem quietBy_quietAbove {φ : X → Prop} {g : Option ℚ} {x : X} {l₁ : ℚ} {P : tProp GF C} (hx : ¬ φ x)
    (hg : ∀ l₀, g = some l₀ → l₀ < l₁) : quietBy φ g P ⊢ quietAbove l₁ x P := fun w f => by
  rw [quietBy_at, quietAbove_at]
  refine sep_mono_right ?_
  unfold QuietByF QuietF
  iintro #H
  imodintro
  iintro %t %hb
  ihave ⟨%l₀, %p₀, %hq, Hl⟩ := H $$ %t %hb
  iexists l₀, p₀
  isplit
  · ipureintro
    rcases hq with h | ⟨l₂, e, hl⟩
    · exact .inl fun e => hx (e ▸ h)
    · exact .inr (hl.trans_lt (hg l₂ e))
  · iexact Hl

/-- A part with no end at all can be moved in or out of the quiet part. -/
theorem quietBy_liftI {φ : X → Prop} {g : Option ℚ} {A : IProp GF} {P : tProp GF C} :
    quietBy φ g iprop(liftI A ∗ P) ⊣⊢ liftI A ∗ quietBy φ g P := by
  constructor
  · intro w f
    rw [quietBy_at]
    refine Graded.sep_frame_elim fun f₁ f₂ hf hd => ?_
    show (iprop(⌜f₁ = ∅⌝ ∧ A) ∗ P w f₂) ∗ QuietByF (GF := GF) φ g f ⊢ _
    refine sep_assoc.1.trans (Graded.pure_and_sep_elim fun h₁ => ?_)
    subst h₁
    rw [Finset.empty_union] at hf
    subst hf
    exact (sep_mono_left (and_intro (pure_intro rfl) .rfl)).trans
      (Graded.sep_intro_at (P := (liftI A : tProp GF C) w) (Q := quietBy φ g P w) (Finset.empty_union _).symm
        (Finset.disjoint_empty_left _))
  · refine (sep_mono_left (only_liftI (φ := fun _ e => ∀ t, e ≠ Islands2.End.busy t))).trans ?_
    exact (sep_mono_left quietBy_of_only).trans quietBy_sep

section Hole

variable [hLP : ∀ (s : Slot) (l : ℚ) (p : C), Persistent (IslandsTok.LvlR (GF := GF) (C := C) s l p)]

/-- A hole whose island is seated where `φ` holds, or of level at most `g`, keeps a focus quiet. -/
theorem quietBy_hole {φ : X → Prop} {g : Option ℚ} {s : Slot} {π : HPort C} {l : ℚ} {p : C} {P : tProp GF C}
    (h : QuietOk φ g l p) :
    Hole s π ∗ liftI (IslandsTok.LvlR s l p) ∗ quietBy φ g P ⊢
      quietBy φ g iprop(Hole s π ∗ liftI (IslandsTok.LvlR s l p) ∗ P) := by
  have hH : iprop(Hole s π ∗ liftI (IslandsTok.LvlR s l p)) ⊢ quietBy φ g (Hole s π) := fun w f => by
    refine Graded.sep_elim_at fun f₁ f₂ hf _ => ?_
    show iprop((⌜f₁ = {Islands2.End.busy s}⌝ ∧ IslandsTok.HoleR (GF := GF) s π) ∗
      (⌜f₂ = ∅⌝ ∧ IslandsTok.LvlR (GF := GF) s l p)) ⊢ _
    refine Graded.pure_and_sep_elim₂ fun h₁ h₂ => ?_
    subst h₁ h₂
    rw [Finset.union_empty] at hf
    subst hf
    have hQ : IslandsTok.LvlR (GF := GF) s l p ⊢ QuietByF (GF := GF) (C := C) φ g {Islands2.End.busy s} := by
      unfold QuietByF
      iintro #Hl
      imodintro
      iintro %t %hb
      rw [Finset.mem_singleton] at hb
      cases hb
      iexists l, p
      isplit
      · ipureintro; exact h
      · iexact Hl
    rw [quietBy_at]
    exact sep_mono (and_intro (pure_intro rfl) .rfl) hQ
  iintro ⟨HH, #HL, HP⟩
  ihave HQ := hH $$ [HH]
  · iframe HH; iexact HL
  ihave HP := (quietBy_liftI (φ := φ) (g := g) (A := IslandsTok.LvlR s l p) (P := P)).2 $$ [HP]
  · iframe HP; iexact HL
  iapply (quietBy_sep (φ := φ) (g := g) (A := Hole s π) (B := iprop(liftI (IslandsTok.LvlR s l p) ∗ P)))
  isplitl [HQ]
  · iexact HQ
  · iexact HP

end Hole

end BorrowCheck.BL.IslandsI
