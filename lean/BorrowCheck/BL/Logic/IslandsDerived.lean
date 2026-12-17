module

public import BorrowCheck.BL.Logic.Islands
public import Mathlib.Tactic.Linarith

@[expose] public noncomputable section

/-! Consequences of the interface `IslandsG`: readiness of the tokens, the update as a monad, the
    opening modality, inert keys, and the sealed-state rules used by the typing layer. -/

set_option linter.unusedSectionVars false

namespace BorrowCheck.BL.IslandsI

open Iris Iris.BI Timed
open Islands (IWorld Newly)
open Islands2 (Codes Laws Ready ReadyNew)
open Islands2.Codes (le ler settles settlesOn)

variable {GF : BundledGFunctors} {C : Type} [DecidableEq C] [Codes World C]

variable [IslandsTok GF C] {A : Finset Atom} {s : Slot} {m : KMode} {c p q : C} {π : HPort C}

/-! ## Inert keys -/

/-! ## Seats -/

section Seats

variable {X₀ : Type} [Islands2.Seat.SeatCodes C X₀] {P Q R : tProp GF C} {e : Islands2.End C}
  {l l₁ : ℚ} {x : X₀} {c : C}

theorem tokT_holdsE {R0 : IProp GF} : tokT e R0 ⊢ holdsE e (tokT e R0 : tProp GF C) := fun _ f =>
  and_intro (pure_elim_left fun hf => pure_intro (by rw [hf]; exact Finset.mem_singleton_self e)) .rfl

theorem holdsE_mono (h : P ⊢ Q) : holdsE e P ⊢ holdsE e Q := fun w f => and_mono_right (h w f)

theorem holdsE_frame : R ∗ holdsE e P ⊢ holdsE e iprop(R ∗ P) := fun w f =>
  Graded.sep_elim_at fun f₁ f₂ hf hd => sep_comm.1.trans <| Graded.pure_and_sep_elim fun he =>
    and_intro (pure_intro (by rw [hf]; exact Finset.mem_union_right _ he))
      (sep_comm.1.trans (Graded.sep_intro_at (P := R w) (Q := P w) hf hd))

/-- A content that holds no end holds no evidence. -/
theorem holdsE_affine [Affine P] : holdsE e P ⊢ (iprop(False) : tProp GF C) := fun w f =>
  pure_elim_left fun he => ((only_affine (φ := fun _ _ => False) (P := P)) w f).trans
    (pure_elim_left fun h => (h e he).elim)

theorem seatedC_mono (h : P ⊢ Q) : SeatedC l x c P ⊢ SeatedC l x c Q :=
  or_mono (and_mono_right h) (exists_mono fun _ => exists_mono fun _ => exists_mono fun _ =>
    and_mono_right (sep_mono_left (holdsE_mono h)))

/-- A seated content is seated at a level strictly above. -/
theorem seatedC_raise : SeatedC l x c P ⊢ ∃ l₁, ⌜l < l₁⌝ ∧ SeatedC l₁ x c P := by
  unfold SeatedC
  iintro (⟨%hc, HP⟩ | ⟨%e, %l', %p', %⟨hh, hev, hl⟩, HE, HL⟩)
  · iexists l + 1
    isplit
    · ipureintro; linarith
    · ileft; isplit
      · ipureintro; exact hc
      · iexact HP
  · iexists (l + l') / 2
    isplit
    · ipureintro; linarith
    · iright; iexists e, l', p'
      isplit
      · ipureintro; exact ⟨hh, hev, by linarith⟩
      · isplitl [HE]; iexact HE; iexact HL

theorem seatedC_lower (h : l₁ ≤ l) : SeatedC l x c P ⊢ SeatedC l₁ x c P := by
  unfold SeatedC
  iintro (⟨%hc, HP⟩ | ⟨%e, %l', %p', %⟨hh, hev, hl⟩, HE, HL⟩)
  · ileft; isplit
    · ipureintro; exact hc
    · iexact HP
  · iright; iexists e, l', p'
    isplit
    · ipureintro; exact ⟨hh, hev, by linarith⟩
    · isplitl [HE]; iexact HE; iexact HL

end Seats

/-! ## Today's order from the order after unfolding -/

/-! ## The update -/

variable {interp : C → tProp GF C} {X₀ : Type} [Islands2.Seat.SeatCodes C X₀] [IslandsG GF C interp] {P Q X Y : tProp GF C}

instance lvlR_persistent {s : Slot} {l : ℚ} {p : C} :
    Persistent (liftI (IslandsTok.LvlR (GF := GF) s l p) : tProp GF C) := by
  have := IslandsG.lvl_persistent (interp := interp) (GF := GF) s l p
  exact liftI_persistent

theorem upd_frame_l : P ∗ upd Q ⊢ upd iprop(P ∗ Q) :=
  sep_symm.trans (IslandsG.upd_frame_r.trans (IslandsG.upd_mono sep_symm))

theorem upd_bind (h : P ⊢ upd Q) : upd P ⊢ upd Q := (IslandsG.upd_mono h).trans IslandsG.upd_trans

theorem upd_sep : upd P ∗ upd Q ⊢ upd iprop(P ∗ Q) :=
  IslandsG.upd_frame_r.trans (upd_bind upd_frame_l)

open Iris.ProofMode in
instance fromModal_upd io (P : tProp GF C) :
    FromModal io modality_id True (upd P) (upd P) P where
  from_modal := by simp [modality_id]; exact IslandsG.upd_intro

open Iris.ProofMode in
instance elimModal_upd p io (P Q : tProp GF C) :
    ElimModal True p io false (upd P) P (upd Q) (upd Q) where
  elim_modal _ := (sep_mono_left intuitionisticallyIf_elim).trans <| IslandsG.upd_frame_r.trans <|
    (IslandsG.upd_mono wand_elim_right).trans IslandsG.upd_trans

theorem holdsE_elim {e : Islands2.End C} : holdsE e P ⊢ P := fun _ _ => and_elim_r

/-- A seated content is the content. -/
theorem seatedC_elim {l : ℚ} {x : X₀} {c : C} : SeatedC l x c P ⊢ P :=
  or_elim and_elim_r (exists_elim fun _ => exists_elim fun _ => exists_elim fun _ =>
    and_elim_r.trans (sep_elim_left.trans holdsE_elim))

/-! ## Opening at a death -/

/-! ## The sealed state -/

variable {w : World}

theorem cl_now {ν : World → Prop} (h : ν w) : Cl w P ⊢ Cl w iprop(now ν ∗ P) :=
  IslandsG.get.trans (IslandsG.cl_mono (sep_mono_left (now_mono fun _ hv => hv ▸ h)))

end BorrowCheck.BL.IslandsI
