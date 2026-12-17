module

public import BorrowCheck.BL.Spec.Her
public import BorrowCheck.BL.Spec.ForgSteps

@[expose] public section

/-! Settlement, `none`, `empty`, the lender law and the base-order instance of `LeHf`. -/

namespace BorrowCheck.BL

universe u x w

variable {W : Type u} {A : Type} {K : Type x} {B : Type w} [Worlds W A] [Leaf K B] [LeafLe W K]

open Worlds (dead dead_mono)

section Dues
variable {d : A → Bool} {L : Layout B} {a : A} {T : Share A K B} {x : List PStep × DKind × (Share A K B × Share A K B)}

omit [LeafLe W K] in
@[simp] theorem Share.duesP_none : x ∈ (Share.none L : Share A K B).duesP d ↔ False := by
  refine ⟨fun h => ?_, False.elim⟩
  change Share.DueP d _ x at h
  cases h

omit [LeafLe W K] in
@[simp] theorem Share.duesP_empty : x ∈ (Share.empty L : Share A K B).duesP d ↔ False := by
  refine ⟨fun h => ?_, False.elim⟩
  change Share.DueP d _ x at h
  cases h

omit [LeafLe W K] in
@[simp] theorem Share.duesP_show : x ∈ (Share.life .show a T).duesP d ↔ x ∈ T.duesP d := by
  constructor
  · intro h
    change Share.DueP d _ x at h
    cases h with
    | cont h => exact h
  · intro h
    exact Share.DueP.cont h

end Dues

def Share.SettlesH (v : W) (σ : Share A K B) : Prop :=
  ∀ π k C P, (π, k, (C, P)) ∈ σ.duesP (dead v) → LeHf v C P

def Share.FundedH (w : W) (σ : Share A K B) : Prop := ∀ v, w ≤ v → σ.SettlesH v

def Share.DroppableH (w : W) (σ : Share A K B) : Prop := LeHf w σ (.empty σ.layout)

section Settle
variable {X : Rel W A K B} {w v : W} {σ τ T : Share A K B} {L : Layout B} {a : A}

theorem settle_antitoneH (h : w ⊩ σ ≤ₕ τ) (hv : w ≤ v) (hτ : τ.SettlesH v) : σ.SettlesH v :=
  fun π k C P hm => ((leHf_iff.1 h).2 v hv π k C P hm).elim id
    fun ⟨_, _, hm', h1, h2⟩ => leHf_trans (leHf_trans h1 (hτ _ _ _ _ hm')) h2

theorem PayCl.of_fundedH (h : σ.FundedH w) : PayCl LeHf w σ τ :=
  fun v hv π k C P hm => .inl (h v hv π k C P hm)

theorem leHf_none_iff : w ⊩ σ ≤ₕ .none L ↔ σ.layout = L ∧ σ.FundedH w := by
  refine ⟨fun h => ⟨layout_eq_of_leHf h, fun v hv => settle_antitoneH h hv (by simp [Share.SettlesH])⟩,
    fun ⟨hl, hf⟩ => ?_⟩
  subst hl
  exact leHf_iff.2 ⟨fun v _ => ⟨Head.match_none.2 (Share.layout_hd _ σ),
    .inl ⟨by simp [Share.hdR, Head.hollow], Share.layout_hdR _ σ⟩⟩, PayCl.of_fundedH hf⟩

theorem leHf_empty_iff :
    w ⊩ σ ≤ₕ .empty L ↔ σ.layout = L ∧ ∀ v, w ≤ v → σ.complete (dead v) ∧ σ.SettlesH v := by
  refine ⟨fun h => ⟨layout_eq_of_leHf h, fun v hv => ⟨complete_of_leHf (leHf_mono h hv) Share.complete_empty,
    settle_antitoneH h hv (by simp [Share.SettlesH])⟩⟩, fun ⟨hl, hc⟩ => ?_⟩
  subst hl
  exact leHf_iff.2 ⟨fun v hv => ⟨Head.match_empty.2 ⟨by rw [Share.complete_hd]; exact (hc v hv).1,
    Share.layout_hd _ σ⟩, .inl ⟨by simp [Share.hdR, Head.hollow], Share.layout_hdR _ σ⟩⟩,
    fun v hv π k C P hm => .inl ((hc v hv).2 π k C P hm)⟩

theorem Share.droppableH_iff : σ.DroppableH w ↔ ∀ v, w ≤ v → σ.complete (dead v) ∧ σ.SettlesH v := by
  rw [Share.DroppableH, leHf_empty_iff]; simp

theorem Share.DroppableH.fundedH (h : σ.DroppableH w) : σ.FundedH w :=
  fun _ hv => (Share.droppableH_iff.1 h _ hv).2

/-! ### The lender law -/

theorem stepF_show_right {Y : Rel W A K B} : StepF X Y w σ (.life .show a T) ↔ StepF X Y w σ T := by
  simp only [StepF, StepFQ, Share.hdR_show]

theorem leF_show_right : LeF X w σ (.life .show a T) ↔ LeF X w σ T := by
  rw [leF_iff, leF_iff, stepF_show_right]

omit [LeafLe W K] in
theorem payCl_show_right : PayCl X w σ (.life .show a T) ↔ PayCl X w σ T := by
  simp only [PayCl, Share.duesP_show]

theorem leHf_show_iff :
    w ⊩ σ ≤ₕ .life .show a T ↔
      LeF LeHf w σ T ∧ PayCl LeHf w σ T ∧ ∀ v, w ≤ v → dead v a → v ⊩ σ ≤ₕ T := by
  constructor
  · intro h
    refine ⟨leF_show_right.1 (leHf_leF h), payCl_show_right.1 (leHf_iff.1 h).2, fun v hv ha => ?_⟩
    have s := leHf_iff.1 (leHf_mono h hv)
    refine leHf_iff.2 ⟨fun u hu => ?_, payCl_show_right.1 s.2⟩
    have := s.1 u hu
    rwa [Share.hd_dead (dead_mono hu ha), Share.hdR_show] at this
  · rintro ⟨hF, hP, hd⟩
    have hR := leF_leR hF
    refine leHf_iff.2 ⟨fun v hv => ?_, payCl_show_right.2 hP⟩
    cases ha : dead v a
    · refine ⟨?_, by rw [Share.hdR_show]; exact leF_iff.1 hF v hv⟩
      rw [Share.hd_alive ha]
      exact Head.match_show.2 (.inr ⟨(σ.layout_hd _).trans (layout_eq_of_leR hR), fun hs =>
        hollow_of_leR (leR_mono hR hv) (Share.hollow_of_silent (by rwa [Share.hd_silent] at hs))⟩)
    · have := (leHf_iff.1 (hd v hv ha)).1 v le_rfl
      rwa [Share.hd_dead ha, Share.hdR_show]

end Settle

instance : BaseOrd (LeHf (W := W) (A := A) (K := K) (B := B)) :=
  ⟨leHf_refl, fun _ _ _ => layout_eq_of_leHf,
    fun _ _ _ => silent_of_leHf, fun _ _ _ => complete_of_leHf, fun _ _ _ => leHf_leR⟩

end BorrowCheck.BL
