module

public import BorrowCheck.BL.Spec.UptoHeads
public import BorrowCheck.BL.Spec.FromBCShared

@[expose] public section

set_option linter.unusedSectionVars false

/-! Steps up to a candidate that compose. A head match into `Upto X` does not compose before `Upto X` is known to
    unfold (a match into `empty` asks completeness of the left side). Carrying with each related pair its summary
    (`Summ`: layout, silence, completeness reflected) makes the heads compose (`HeadS.trans`), so a judgement closed
    under transitivity (`Subtype-Trans`) has its heads before the unfolding. -/

namespace BorrowCheck.BL

universe u v w x

variable {W : Type u} {A : Type} {K : Type x} {B : Type w} [Worlds W A] [Leaf K B] [LeafLe W K]

open Worlds (dead dead_mono)

/-- What a related pair keeps at `v`: its layout, silence forward, completeness backward. -/
def Summ (v : W) (x y : Share A K B) : Prop :=
  x.layout = y.layout ∧ (x.silent (dead v) → y.silent (dead v)) ∧ (y.complete (dead v) → x.complete (dead v))

def UptoO (O R : Rel W A K B) : Rel W A K B :=
  fun w => Relation.TransGen fun x y => (∃ w₀, w₀ ≤ w ∧ R w₀ x y) ∨ O w x y

class BaseOrd (O : Rel W A K B) : Prop where
  refl : ∀ w x, O w x x
  layout : ∀ w x y, O w x y → x.layout = y.layout
  silent : ∀ v x y, O v x y → x.silent (dead v) → y.silent (dead v)
  complete : ∀ v x y, O v x y → y.complete (dead v) → x.complete (dead v)
  leR : ∀ w x y, O w x y → w ⊩ x ≤ʳ y

instance : BaseOrd (Le (W := W) (A := A) (K := K) (B := B)) :=
  ⟨le_refl, fun _ _ _ => layout_eq_of_le,
    fun _ _ _ => silent_of_le, fun _ _ _ => complete_of_le, fun _ _ _ => leR_of_le⟩

/-- `UptoO O X` with the summary of each pair. -/
def UpSO (O X : Rel W A K B) : Rel W A K B := fun v x y => UptoO O X v x y ∧ Summ v x y

abbrev UpS (X : Rel W A K B) : Rel W A K B := UpSO Le X

/-- The head clauses of `Step`, the owner's heads matched in `UpSO O X`. -/
def HeadSO (O X : Rel W A K B) : Rel W A K B := fun w x y => ∀ v, w ≤ v →
  (x.hd (dead v)).Match (UpSO O X) v (y.hd (dead v)) ∧ (x.hdR (dead v)).MatchR LeR v (y.hdR (dead v))

abbrev HeadS (X : Rel W A K B) : Rel W A K B := HeadSO Le X

variable {O X : Rel W A K B} {w v : W} {x y z : Share A K B}

theorem Summ.trans (h₁ : Summ v x y) (h₂ : Summ v y z) : Summ v x z :=
  ⟨h₁.1.trans h₂.1, fun s => h₂.2.1 (h₁.2.1 s), fun c => h₁.2.2 (h₂.2.2 c)⟩

theorem UpSO.trans (h₁ : UpSO O X v x y) (h₂ : UpSO O X v y z) : UpSO O X v x z :=
  ⟨Relation.TransGen.trans h₁.1 h₂.1, h₁.2.trans h₂.2⟩

theorem BaseOrd.summ [hO : BaseOrd O] (h : O v x y) : Summ v x y :=
  ⟨hO.layout _ _ _ h, hO.silent _ _ _ h, hO.complete _ _ _ h⟩

theorem upS_of_O [BaseOrd O] (h : O v x y) : UpSO O X v x y := ⟨.single (.inr h), BaseOrd.summ h⟩

theorem upS_of_le (h : v ⊩ x ≤ y) : UpS X v x y := upS_of_O h

namespace HeadSO

theorem toHeadStep (h : HeadSO O X w x y) : HeadStep (UptoO O X) w x y := fun v hv =>
  ⟨Head.match_mono (fun _ _ _ g => g.1) (h v hv).1, (h v hv).2⟩

theorem mono (h : HeadSO O X w x y) (hv : w ≤ v) : HeadSO O X v x y := fun u hu => h u (hv.trans hu)

theorem leR (h : HeadSO O X w x y) : w ⊩ x ≤ʳ y := leR_iff.2 fun v hv => (h v hv).2

theorem summ (h : HeadSO O X w x y) (hv : w ≤ v) : Summ v x y := by
  obtain ⟨m, -⟩ := h v hv
  refine ⟨layout_eq_of_leR (leR_mono h.leR hv), fun s => ?_, fun c => ?_⟩
  · rw [← Share.hd_silent] at s ⊢
    exact Head.silent_of_match m s
  · rw [← Share.complete_hd] at c ⊢
    exact Head.complete_of_match_of (fun _ _ g => g.2.2.2) m c

theorem trans (h₁ : HeadSO O X w x y) (h₂ : HeadSO O X w y z) : HeadSO O X w x z := fun v hv =>
  ⟨Head.match_trans_of (fun _ _ _ a b => a.trans b) (fun _ _ g => g.2.1) (fun _ _ g => g.2.2.1)
      (fun _ _ g => g.2.2.2) (h₁ v hv).1 (h₂ v hv).1,
    Head.matchR_trans_le (h₁ v hv).2 (h₂ v hv).2⟩

end HeadSO

namespace HeadS

theorem toHeadStep (h : HeadS X w x y) : HeadStep (Upto X) w x y := HeadSO.toHeadStep h
theorem mono (h : HeadS X w x y) (hv : w ≤ v) : HeadS X v x y := HeadSO.mono h hv
theorem leR (h : HeadS X w x y) : w ⊩ x ≤ʳ y := HeadSO.leR h
theorem summ (h : HeadS X w x y) (hv : w ≤ v) : Summ v x y := HeadSO.summ h hv
theorem trans (h₁ : HeadS X w x y) (h₂ : HeadS X w y z) : HeadS X w x z := HeadSO.trans h₁ h₂

end HeadS

theorem headS_of_O [hO : BaseOrd O]
    (hH : ∀ w x y, O w x y → ∀ v, w ≤ v → (x.hd (dead v)).Match O v (y.hd (dead v))) (h : O w x y) :
    HeadSO O X w x y := fun _ hv =>
  ⟨Head.match_mono (fun _ _ _ g => upS_of_O g) (hH _ _ _ h _ hv), leR_iff.1 (hO.leR _ _ _ h) _ hv⟩

theorem upS_refl [hO : BaseOrd O] : UpSO O X v x x := ⟨.single (.inr (hO.refl _ _)), ⟨rfl, id, id⟩⟩

theorem headS_refl [BaseOrd O] : HeadSO O X w x x := fun v hv =>
  ⟨Head.match_refl fun _ _ => upS_refl, leR_iff.1 (leR_refl _ _) v hv⟩

theorem headS_of_le (h : w ⊩ x ≤ y) : HeadS X w x y := fun _ hv =>
  ⟨Head.match_mono (fun _ _ _ g => upS_of_le g) (le_match h hv), le_matchR h hv⟩

variable {σ σ' τ C C' P P' : Share A K B} {σs τs : List (Share A K B)} {a a' : A} {t : B}

/-! The head clauses of the congruences, for premises known by their heads. -/

/-- A pair in `UptoO O X` from `w` on whose heads compose. -/
def HeadSInO (O X : Rel W A K B) (w : W) (σ τ : Share A K B) : Prop :=
  (∀ v, w ≤ v → UptoO O X v σ τ) ∧ HeadSO O X w σ τ

abbrev HeadSIn (X : Rel W A K B) (w : W) (σ τ : Share A K B) : Prop := HeadSInO Le X w σ τ

namespace HeadSInO

theorem ups (h : HeadSInO O X w σ τ) (hv : w ≤ v) : UpSO O X v σ τ := ⟨h.1 v hv, h.2.summ hv⟩

theorem leR (h : HeadSInO O X w σ τ) : w ⊩ σ ≤ʳ τ := h.2.leR

theorem silent (h : HeadSInO O X w σ τ) (hv : w ≤ v) (hs : σ.silent (dead v)) : τ.silent (dead v) :=
  (h.2.summ hv).2.1 hs

theorem hollow (h : HeadSInO O X w σ τ) (hv : w ≤ v) (hs : σ.hollow (dead v)) : τ.hollow (dead v) :=
  hollow_of_leR (leR_mono h.leR hv) hs

theorem of_le (h : w ⊩ σ ≤ τ) : HeadSIn X w σ τ := ⟨fun _ hv => .single (.inr (le_mono h hv)), headS_of_le h⟩

theorem refl [hO : BaseOrd O] : HeadSInO O X w σ σ := ⟨fun _ _ => .single (.inr (hO.refl _ _)), headS_refl⟩

end HeadSInO

theorem headS_ptr (h : HeadSInO O X w σ τ)
    (hp : τ.pinOf = Option.none ∨ σ.pinOf = τ.pinOf := by first | exact .inl rfl | exact .inr rfl | simp) :
    HeadSO O X w (.ptr t σ) (.ptr t τ) := fun v hv =>
  ⟨by rw [Share.hd_ptr, Share.hd_ptr]; exact (Head.match_ptr' rfl).2 (.inl ⟨_, rfl, hp, .inl (h.ups hv)⟩),
    .inr ⟨rfl, hp, .inl (leR_mono h.leR hv)⟩⟩

theorem headS_tuple (h : List.Forall₂ (HeadSInO O X w) σs τs) : HeadSO O X w (.tuple σs) (.tuple τs) := fun v hv =>
  ⟨by
      rw [Share.hd_tuple, Share.hd_tuple]
      exact (Head.match_tuple' rfl).2 ⟨_, rfl, forall₂_imp_mem h fun _ _ _ _ g => g.ups hv⟩,
    .inr (forall₂_imp_mem h fun _ _ _ _ g => leR_mono g.leR hv)⟩

theorem headS_variant {alts alts' : List (Nat × List (Share A K B))}
    (h : ∀ a ∈ alts, ∃ a' ∈ alts', a.1 = a'.1 ∧ List.Forall₂ (HeadSInO O X w) a.2 a'.2) :
    HeadSO O X w (.variant t alts) (.variant t alts') := fun v hv =>
  ⟨by
      cases alts with
      | nil => rw [Share.hd_variant_nil, Head.absurd_match, Share.layout_hd]; rfl
      | cons x xs =>
      obtain ⟨a', ha', -⟩ := h x List.mem_cons_self
      rw [Share.hd_variant_cons, Share.hd_variant (List.ne_nil_of_mem ha'), Head.match_variant' rfl]
      exact ⟨_, rfl, fun a ha => by
        obtain ⟨a', ha', e, hf⟩ := h a ha
        exact ⟨a', ha', e, forall₂_imp_mem hf fun _ _ _ _ g => g.ups hv⟩⟩, by
      cases alts with
      | nil => exact .inr (Head.matchS_absurd_left.2 (by rw [Share.layout_hdR]; rfl))
      | cons x xs =>
      obtain ⟨a', ha', -⟩ := h x List.mem_cons_self
      obtain ⟨y, ys, rfl⟩ := List.exists_cons_of_ne_nil (List.ne_nil_of_mem ha')
      refine .inr ⟨rfl, fun a ha => ?_⟩
      obtain ⟨a', ha', e, hf⟩ := h a ha
      exact ⟨a', ha', e, forall₂_imp_mem hf fun _ _ _ _ g => leR_mono g.leR hv⟩⟩

theorem headS_edit (hC : HeadSInO O X w C C') (hP : HeadSInO O X w P' P) (hσ : HeadSInO O X w σ σ')
    (hl : σ.layout = σ'.layout) (ha : ∀ v, w ≤ v → dead v a → dead v a') :
    HeadSO O X w (.life (.edit C P) a σ) (.life (.edit C' P') a' σ') := by
  refine fun v hv => ⟨?_, ?_⟩
  · cases hda : dead v a
    · rw [Share.hd_alive hda]
      by_cases hs : σ.silent (dead v) = true
      · have hs' : σ'.silent (dead v) = true := hσ.silent hv hs
        cases hda' : dead v a'
        · rw [Share.hd_alive hda']
          simp only [Access.head, hs, hs', ↓reduceIte]
          exact (Head.match_edit' rfl).2 ⟨_, _, _, _, by rw [hl], hC.ups hv, hP.ups hv, hσ.ups hv,
            fun u hu => ha u (_root_.le_trans hv hu)⟩
        · rw [Share.hd_dead hda']
          have hh := σ'.layout_hd (dead v)
          have hn := Share.hd_silent (dead v) σ'
          simp only [Access.head, hs, ↓reduceIte]
          cases e : σ'.hd (dead v) <;> rw [e] at hh hn <;> simp only [Head.silent] at hn <;>
            simp only [hs', Bool.false_eq_true] at hn
          · exact Head.match_none.2 (by simp only [Head.layout, hl] at hh ⊢; exact hh.symm)
          · rw [Head.match_show' rfl]
            exact ⟨by simp only [Head.layout, hl] at hh ⊢; exact hh.symm, fun _ => hn⟩
      · simp only [Access.head, hs, Bool.false_eq_true, ↓reduceIte]
        exact Head.absurd_match.2 (by rw [Share.layout_hd, hl]; rfl)
    · rw [Share.hd_dead hda, Share.hd_dead (ha v hv hda)]
      exact (hσ.2 v hv).1
  · rw [Share.hdR_life (by simp), Share.hdR_life (by simp)]
    cases hda : dead v a
    · simp only [hda, Bool.false_eq_true, ↓reduceIte, Access.headR]
      by_cases hh : σ.hollow (dead v) = true
      · have hh' : σ'.hollow (dead v) = true := hσ.hollow hv hh
        simp only [hh, ↓reduceIte]
        cases hda' : dead v a'
        · simp only [Bool.false_eq_true, ↓reduceIte, Access.headR, hh']
          exact .inr ⟨hl, leR_mono hC.leR hv, (layout_eq_of_leR hP.leR).symm, leR_mono hσ.leR hv,
            fun u hu => ha u (_root_.le_trans hv hu)⟩
        · simp only [↓reduceIte]
          exact .inl ⟨by rw [Share.hollow_hdR]; exact hh', by rw [Share.layout_hdR, ← hl]; rfl⟩
      · simp only [hh, Bool.false_eq_true, ↓reduceIte]
        refine .inr (Head.matchS_absurd_left.2 ?_)
        cases dead v a' <;> simp only [Bool.false_eq_true, ↓reduceIte, Access.headR] <;> (try split_ifs) <;>
          (try rw [Share.layout_hdR]) <;> simp [Head.layout, hl]
    · simp only [hda, ha v hv hda, ↓reduceIte]; exact (hσ.2 v hv).2

theorem headS_edit_dead (ha : dead w a) (hσ : HeadSO O X w σ τ) : HeadSO O X w (.life (.edit C P) a σ) τ :=
  fun v hv => ⟨by rw [Share.hd_dead (dead_mono hv ha)]; exact (hσ v hv).1,
    by rw [Share.hdR_life (by simp)]; simp only [dead_mono hv ha, ↓reduceIte]; exact (hσ v hv).2⟩

theorem headS_loan (hσ : HeadSInO O X w σ σ') (ha : ∀ v, w ≤ v → dead v a' → dead v a) :
    HeadSO O X w (.life .none a σ) (.life .none a' σ') := by
  refine fun v hv => ⟨?_, leR_iff.1 (leR_loan hσ.leR ha) v hv⟩
  cases hd' : dead v a'
  · rw [Share.hd_alive hd']
    exact Head.match_none.2 (by rw [Share.layout_hd]; simpa using layout_eq_of_leR hσ.leR)
  · rw [Share.hd_dead (ha v hv hd'), Share.hd_dead hd']
    exact (hσ.2 v hv).1

theorem headS_loan_dead_left (ha : dead w a) (hσ : HeadSO O X w σ τ) : HeadSO O X w (.life .none a σ) τ :=
  fun v hv => ⟨by rw [Share.hd_dead (dead_mono hv ha)]; exact (hσ v hv).1,
    leR_iff.1 (leR_trans (life_dead_leR ha) hσ.leR) v hv⟩

theorem headS_loan_right (hσ : HeadSO O X w σ τ) : HeadSO O X w σ (.life .none a τ) := by
  refine fun v hv => ⟨?_, leR_iff.1 (leR_loan_right (fun u hu _ => leR_mono hσ.leR hu)
    (layout_eq_of_leR hσ.leR)) v hv⟩
  cases hd : dead v a
  · rw [Share.hd_alive hd]
    exact Head.match_none.2 (by rw [Share.layout_hd]; simpa using layout_eq_of_leR hσ.leR)
  · rw [Share.hd_dead hd]
    exact (hσ v hv).1

theorem headS_show_right (hR : w ⊩ σ ≤ʳ τ) (hd : ∀ v, w ≤ v → dead v a → HeadSO O X v σ τ) :
    HeadSO O X w σ (.life .show a τ) := by
  refine fun v hv => ⟨?_, by rw [Share.hdR_show]; exact leR_iff.1 hR v hv⟩
  cases ha : dead v a
  · rw [Share.hd_alive ha]
    exact Head.match_show.2 (.inr ⟨(σ.layout_hd _).trans (layout_eq_of_leR hR), fun hs =>
      hollow_of_leR (leR_mono hR hv) (Share.hollow_of_silent (by rwa [Share.hd_silent] at hs))⟩)
  · rw [Share.hd_dead ha]; exact (hd v hv ha v le_rfl).1

theorem headS_show (hR : w ⊩ σ ≤ʳ τ) (hd : ∀ v, w ≤ v → dead v a' → HeadSO O X v σ τ)
    (hab : ∀ v, w ≤ v → dead v a' → dead v a) : HeadSO O X w (.life .show a σ) (.life .show a' τ) := by
  refine fun v hv => ⟨?_, by rw [Share.hdR_show, Share.hdR_show]; exact leR_iff.1 hR v hv⟩
  cases hb : dead v a'
  · rw [Share.hd_alive hb]
    cases ha : dead v a
    · rw [Share.hd_alive ha]
      exact Head.match_show.2 (.inr ⟨layout_eq_of_leR hR, fun hs => hollow_of_leR (leR_mono hR hv) hs⟩)
    · rw [Share.hd_dead ha]
      exact Head.match_show.2 (.inr ⟨(σ.layout_hd _).trans (layout_eq_of_leR hR), fun hs =>
        hollow_of_leR (leR_mono hR hv) (Share.hollow_of_silent (by rwa [Share.hd_silent] at hs))⟩)
  · rw [Share.hd_dead hb, Share.hd_dead (hab v hv hb)]; exact (hd v hv hb v le_rfl).1

theorem headS_show_dead_left (ha : dead w a) (hσ : HeadSO O X w σ τ) : HeadSO O X w (.life .show a σ) τ :=
  fun v hv => ⟨by rw [Share.hd_dead (dead_mono hv ha)]; exact (hσ v hv).1,
    by rw [Share.hdR_show]; exact (hσ v hv).2⟩

theorem headS_empty_of (hc : ∀ u, v ≤ u → σ.complete (dead u)) : HeadSO O X v σ (.empty σ.layout) :=
  fun u hu => ⟨by
      rw [Share.hd_empty, Head.match_empty]
      exact ⟨(Share.complete_hd _ _).2 (hc u hu), by rw [Share.layout_hd]⟩,
    leR_iff.1 (leR_empty rfl) u hu⟩

theorem headS_ptr_of_dead {π : Access A K B} {L : Layout B} (hk : Leaf.isRef (K := K) t = true) (ha : dead w a)
    (hc : ∀ u, w ≤ u → σ.complete (dead u))
    (hl : σ.layout = .ptr t L) : HeadSO O X w σ (.ptr t (.life π a (.none L))) := by
  refine fun v hv => ?_
  have hs : (Share.life π a (.none L) : Share A K B).silent (dead v) := by
    cases π <;> simp [Share.silent, dead_mono hv ha]
  refine ⟨?_, .inl ⟨?_, ?_⟩⟩
  · rw [Share.hd_ptr, Head.match_ptr]
    exact .inr (.inl ⟨hk, rfl, by rw [Share.complete_hd]; exact hc v hv, hs, by rw [Share.layout_hd, hl]; rfl⟩)
  · simp only [Share.hdR, Head.hollow, Share.pinOf, Option.isNone_none, hk, Bool.true_and]
    exact Share.hollow_of_silent hs
  · rw [Share.layout_hdR, hl]; rfl

end BorrowCheck.BL
