module

public import BorrowCheck.BL.Spec.HerUpto
public import BorrowCheck.BL.Spec.HerBuild

@[expose] public section

set_option linter.unusedSectionVars false

/-! The frozen step `StepF X Y` by constructor, and the frozen closure `Fc X F` of the leaves `F` under the nodes a
    frozen pair needs below a pointer or a borrow: `loan`, and `edit` with its link (promise and content in `X`). -/

namespace BorrowCheck.BL

universe u x w

variable {W : Type u} {A : Type} {K : Type x} {B : Type w} [Worlds W A] [Leaf K B] [LeafLe W K]

open Worlds (dead dead_mono)

section Builders
variable {Q X Y : Rel W A K B} {w v : W} {σ σ' τ ρ C C' P P' : Share A K B} {σs τs : List (Share A K B)} {a a' : A}
  {t : B}

theorem matchRf_hollowH {x y : Share A K B} (hl : x.layout = y.layout) (hy : y.hollow (dead v)) :
    (x.hdR (dead v)).MatchRfQ Q X Y v (y.hdR (dead v)) :=
  .inl ⟨by rw [Share.hollow_hdR]; exact hy, by rw [Share.layout_hdR, Share.layout_hdR]; exact hl⟩

theorem stepF_of_leF (hQ : PayCl LeHf ≤ Q) (hX : LeHf ≤ X) (hY : LeF LeHf ≤ Y) (h : LeF LeHf w σ τ) :
    StepFQ Q X Y w σ τ :=
  StepFQ.mono hQ hX hY _ _ _ (leF_iff.1 h)

theorem stepF_refl (hX : ∀ u x, X u x x) (hY : ∀ u x, Y u x x) (hQ : ∀ u x, Q u x x) : StepFQ Q X Y w σ σ :=
  fun v _ => Head.matchRfQ_refl (σ.hdR_ne_show _) (fun x _ => hY v x) (fun u x _ => hX u x) (hQ v)

theorem stepF_trans (TrX : ∀ u x y z, X u x y → X u y z → X u x z) (TrY : ∀ u x y z, Y u x y → Y u y z → Y u x z)
    (TrQ : ∀ u x y z, Q u x y → Q u y z → Q u x z)
    (hYR : ∀ u x y, Y u x y → u ⊩ x ≤ʳ y) (h₁ : StepFQ Q X Y w σ τ) (h₂ : StepFQ Q X Y w τ ρ) : StepFQ Q X Y w σ ρ :=
  fun v hv => Head.matchRfQ_trans (TrY v) (fun u _ => TrX u) (TrQ v) (fun _ _ g => layout_eq_of_leR (hYR _ _ _ g))
    (fun _ _ g => hollow_of_leR (hYR _ _ _ g)) (h₁ v hv) (h₂ v hv)

theorem stepF_ptr (h : ∀ v, w ≤ v → Y v σ τ)
    (hp : τ.pinOf = Option.none ∨ σ.pinOf = τ.pinOf := by first | exact .inl rfl | exact .inr rfl | simp) :
    StepFQ Q X Y w (.ptr t σ) (.ptr t τ) := fun v hv => .inr ⟨rfl, hp, .inl (h v hv)⟩

theorem stepF_tuple (h : List.Forall₂ (fun σ τ => ∀ v, w ≤ v → Y v σ τ) σs τs) :
    StepFQ Q X Y w (.tuple σs) (.tuple τs) := fun v hv => .inr (h.imp fun _ _ g => g v hv)

theorem stepF_variant {alts alts' : List (Nat × List (Share A K B))}
    (h : ∀ a ∈ alts, ∃ a' ∈ alts', a.1 = a'.1 ∧ List.Forall₂ (fun σ τ => ∀ v, w ≤ v → Y v σ τ) a.2 a'.2) :
    StepFQ Q X Y w (.variant t alts) (.variant t alts') := by
  intro v hv
  rcases alts with _ | ⟨x, xs⟩
  · exact .inr (Head.matchSf_absurd_left.2 (by rw [Share.layout_hdR]; rfl))
  · obtain ⟨a', ha', -⟩ := h x List.mem_cons_self
    rw [Share.hdR_variant (List.cons_ne_nil _ _), Share.hdR_variant (List.ne_nil_of_mem ha')]
    exact .inr ⟨rfl, fun a ha => (h a ha).imp fun _ g => ⟨g.1, g.2.1, g.2.2.imp fun _ _ f => f v hv⟩⟩

theorem stepF_hollow (hl : σ.layout = τ.layout) (hy : ∀ v, w ≤ v → τ.hollow (dead v)) : StepFQ Q X Y w σ τ :=
  fun v hv => matchRf_hollowH hl (hy v hv)

theorem stepF_life_dead_left {acc : Access A K B} (ha : dead w a) (h : StepFQ Q X Y w σ τ) :
    StepFQ Q X Y w (.life acc a σ) τ := fun v hv => by rw [Share.hdR_dead (dead_mono hv ha)]; exact h v hv

theorem stepF_showL (h : StepFQ Q X Y w σ τ) : StepFQ Q X Y w (.life .show a σ) τ :=
  fun v hv => by rw [Share.hdR_show]; exact h v hv

theorem stepF_showR (h : StepFQ Q X Y w σ τ) : StepFQ Q X Y w σ (.life .show a τ) :=
  fun v hv => by rw [Share.hdR_show]; exact h v hv

theorem stepF_loan_right (hl : σ.layout = τ.layout) (h : ∀ v, w ≤ v → dead v a → StepFQ Q X Y v σ τ) :
    StepFQ Q X Y w σ (.life .none a τ) := by
  intro v hv
  by_cases hd : dead v a = true
  · rw [Share.hdR_dead hd]; exact h v hv hd v le_rfl
  · exact matchRf_hollowH (by simpa using hl) (by simp [Share.hollow, hd])

theorem stepF_loan (hab : ∀ v, w ≤ v → dead v a' → dead v a) (hl : σ.layout = σ'.layout)
    (h : StepFQ Q X Y w σ σ') : StepFQ Q X Y w (.life .none a σ) (.life .none a' σ') := by
  intro v hv
  by_cases hd' : dead v a' = true
  · rw [Share.hdR_dead (hab v hv hd'), Share.hdR_dead hd']; exact h v hv
  · exact matchRf_hollowH (by simpa using hl) (by simp [Share.hollow, hd'])

/-- A borrow cell facing a borrow cell: the content and the continuation frozen, the promise and, where the key
    has ended, the content in the owner's relation. -/
theorem stepF_edit (ha : ∀ v, w ≤ v → dead v a → dead v a') (hC : ∀ v, w ≤ v → Y v C C')
    (hPl : P.layout = P'.layout) (hP : ∀ v, w ≤ v → X v P' P) (hL : ∀ v, w ≤ v → dead v a → X v C C')
    (hσY : ∀ v, w ≤ v → Y v σ σ') (hσ : StepFQ Q X Y w σ σ') (hσR : w ⊩ σ ≤ʳ σ')
    (hσP : ∀ v, w ≤ v → Q v σ σ') :
    StepFQ Q X Y w (.life (.edit C P) a σ) (.life (.edit C' P') a' σ') := by
  have hl := layout_eq_of_leR hσR
  intro v hv
  by_cases hd : dead v a = true
  · rw [Share.hdR_dead hd, Share.hdR_dead (ha v hv hd)]; exact hσ v hv
  rw [Share.hdR_life (by simp), ite_eq_right hd]
  by_cases hs : σ.hollow (dead v) = true
  · have hs' := hollow_of_leR (leR_mono hσR hv) hs
    by_cases hd' : dead v a' = true
    · rw [Share.hdR_dead hd']
      simp only [Access.headR, hs, ↓reduceIte]
      exact .inl ⟨by rw [Share.hollow_hdR]; exact hs', by rw [Share.layout_hdR]; exact hl⟩
    · rw [Share.hdR_life (by simp), ite_eq_right hd']
      simp only [Access.headR, hs, hs', ↓reduceIte]
      exact .inr ⟨hl, hC v hv, hPl, hσY v hv, fun u hu h => ha u (hv.trans hu) h, hP v hv,
        fun u hu h => hL u (hv.trans hu) h, hσP v hv⟩
  · simp only [Access.headR, hs, Bool.false_eq_true, ↓reduceIte]
    exact .inr (Head.matchSf_absurd_left.2 (by rw [Share.layout_hdR]; simpa using hl.symm))

end Builders

/-- The frozen closure of the leaves `F`: loans, and borrow cells with their link in `X`. -/
inductive Fc (X F : Rel W A K B) (w : W) : Share A K B → Share A K B → Prop
  | base {x y : Share A K B} : F w x y → Fc X F w x y
  | eq {x : Share A K B} : Fc X F w x x
  | loan {a a' : A} {σ σ' : Share A K B} : (∀ v, w ≤ v → dead v a' → dead v a) → Fc X F w σ σ' →
      Fc X F w (.life .none a σ) (.life .none a' σ')
  | edit {a a' : A} {C C' P P' σ σ' : Share A K B} : (∀ v, w ≤ v → dead v a → dead v a') → Fc X F w C C' →
      P.layout = P'.layout → (∀ v, w ≤ v → X v P' P) → (∀ v, w ≤ v → dead v a → X v C C') → Fc X F w σ σ' →
      (∀ v, w ≤ v → PayCl X v σ σ') → Fc X F w (.life (.edit C P) a σ) (.life (.edit C' P') a' σ')

namespace Fc
variable {X F : Rel W A K B} {w v : W} {x y : Share A K B}

theorem leR (hF : ∀ w x y, F w x y → w ⊩ x ≤ʳ y) (h : Fc X F w x y) : w ⊩ x ≤ʳ y := by
  induction h with
  | base g => exact hF _ _ _ g
  | eq => exact leR_refl _ _
  | loan ha _ ih => exact leR_loan ih ha
  | edit ha _ hP _ _ _ _ ihC ihσ => exact leR_edit ihC hP ihσ ha

theorem future (hF : ∀ w v x y, w ≤ v → F w x y → F v x y) (hv : w ≤ v) (h : Fc X F w x y) : Fc X F v x y := by
  induction h with
  | base g => exact .base (hF _ _ _ _ hv g)
  | eq => exact .eq
  | loan ha _ ih => exact .loan (fun u hu => ha u (hv.trans hu)) ih
  | edit ha _ hP hPX hL _ hY ihC ihσ =>
    exact .edit (fun u hu => ha u (hv.trans hu)) ihC hP (fun u hu => hPX u (hv.trans hu))
      (fun u hu => hL u (hv.trans hu)) ihσ (fun u hu => hY u (hv.trans hu))

/-- **The frozen step of the closure**, from the steps of its leaves. -/
theorem stepF {X' Y : Rel W A K B} (hX : ∀ u x y, X u x y → X' u x y) (hY : ∀ u x y, Fc X F u x y → Y u x y)
    (hFR : ∀ w x y, F w x y → w ⊩ x ≤ʳ y) (hFm : ∀ w v x y, w ≤ v → F w x y → F v x y)
    (hb : ∀ w x y, F w x y → StepF X' Y w x y) (hXr : ∀ u x, X' u x x) (hYr : ∀ u x, Y u x x)
    (h : Fc X F w x y) : StepF X' Y w x y := by
  induction h with
  | base g => exact hb _ _ _ g
  | eq => exact stepF_refl hXr hYr fun u x v hv π k C P hm => .inr ⟨C, P, hm, hXr v C, hXr v P⟩
  | loan ha hσ ih => exact stepF_loan ha (layout_eq_of_leR (hσ.leR hFR)) ih
  | edit ha hC hP hPX hL hσ hσP _ ihσ =>
    exact stepF_edit ha (fun v hv => hY _ _ _ (hC.future hFm hv)) hP (fun v hv => hX _ _ _ (hPX v hv))
      (fun v hv hd => hX _ _ _ (hL v hv hd)) (fun v hv => hY _ _ _ (hσ.future hFm hv)) ihσ (hσ.leR hFR)
      (fun v hv => PayCl.mono (fun _ _ _ g => hX _ _ _ g) (hσP v hv))

end Fc

end BorrowCheck.BL
