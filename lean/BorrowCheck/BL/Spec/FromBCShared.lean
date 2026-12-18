module

public import BorrowCheck.BL.Spec.FromBC
public import BorrowCheck.BC.Proofs.Subtyping
public import BorrowCheck.BC.Proofs.SubtypeToShared

@[expose] public section

set_option linter.unusedSectionVars false
set_option linter.concreteInstances false

/-! The read-only order `≤ʳ` on pointers, tuples, constructors, lives, loans and borrows. -/

namespace BorrowCheck.BL

open Worlds (dead)

section ReadOrder

variable {W K B : Type*} {A : Type} [Worlds W A] [Leaf K B] [LeafLe W K] {w : W}
  {σ τ σ' τ' C C' P P' : Share A K B} {σs τs : List (Share A K B)} {a b : A} {t : B} {L : Layout B}

theorem leR_ptr (h : w ⊩ σ ≤ʳ τ) (hp : τ.pinOf = Option.none ∨ σ.pinOf = τ.pinOf) :
    w ⊩ .ptr t σ ≤ʳ .ptr t τ :=
  leR_iff.2 fun _ hv => .inr ⟨rfl, hp, .inl (leR_mono h hv)⟩

theorem leR_tuple (h : List.Forall₂ (fun σ τ => w ⊩ σ ≤ʳ τ) σs τs) : w ⊩ .tuple σs ≤ʳ .tuple τs :=
  leR_iff.2 fun _ hv => .inr (by
    simp only [Share.hdR, Head.MatchS]
    exact forall₂_imp_mem h fun _ _ _ _ g => leR_mono g hv)

theorem leR_con {n : Nat} (h : List.Forall₂ (fun σ τ => w ⊩ σ ≤ʳ τ) σs τs) :
    w ⊩ .con t n σs ≤ʳ .con t n τs :=
  leR_iff.2 fun _ hv => .inr (by
    simp only [Share.hdR, Head.MatchS, List.mem_singleton, forall_eq, exists_eq_left, true_and]
    exact forall₂_imp_mem h fun _ _ _ _ g => leR_mono g hv)

theorem variant_leR_variant {alts alts' : List (Nat × List (Share A K B))}
    (h : ∀ a ∈ alts, ∃ a' ∈ alts', a.1 = a'.1 ∧ List.Forall₂ (fun σ τ => w ⊩ σ ≤ʳ τ) a.2 a'.2) :
    w ⊩ .variant t alts ≤ʳ .variant t alts' := by
  refine leR_iff.2 fun v hv => .inr ?_
  cases alts with
  | nil => simp only [Share.hdR, Head.MatchS]; rw [Share.layout_hdR]; rfl
  | cons x xs =>
    cases alts' with
    | nil =>
      obtain ⟨a', ha', -⟩ := h x List.mem_cons_self
      simp at ha'
    | cons y ys =>
      simp only [Share.hdR, Head.MatchS, true_and]
      intro a ha
      obtain ⟨a', ha', heq, hf⟩ := h a ha
      exact ⟨a', ha', heq, forall₂_imp_mem hf fun _ _ _ _ g => leR_mono g hv⟩

theorem leR_empty (hl : σ.layout = L) : w ⊩ σ ≤ʳ .empty L :=
  leR_iff.2 fun v _ => .inl ⟨by simp [Share.hdR, Head.hollow], by rw [Share.layout_hdR, hl]; rfl⟩

/-- A life whose atom is dead reads as what it holds. -/
theorem life_dead_leR {π : Access A K B} (ha : dead w a) : w ⊩ .life π a σ ≤ʳ σ := by
  refine leR_iff.2 fun v hv => ?_
  have e : (Share.life π a σ).hdR (dead v) = σ.hdR (dead v) := by
    by_cases hπ : π = .show
    · subst hπ; exact Share.hdR_show
    · rw [Share.hdR_life hπ]; simp [Worlds.dead_mono hv ha]
  rw [e]; exact leR_iff.1 (leR_refl w σ) v hv

/-- A loan reads as nothing while it lives, as its content once its atom is dead. -/
theorem leR_loan_right (h : ∀ v, w ≤ v → dead v a → v ⊩ σ ≤ʳ τ) (hl : σ.layout = τ.layout) :
    w ⊩ σ ≤ʳ .life .none a τ := by
  refine leR_iff.2 fun v hv => ?_
  cases ha : dead v a
  · rw [Share.hdR_life (by simp)]
    simp only [ha, Bool.false_eq_true, ite_false, Access.head]
    exact .inl ⟨by simp [Head.hollow], by rw [Share.layout_hdR, hl]; rfl⟩
  · rw [Share.hdR_life (by simp)]
    simp only [ha, ite_true]
    exact leR_iff.1 (h v hv ha) v le_rfl

theorem leR_loan (h : w ⊩ σ ≤ʳ τ) (hab : ∀ v, w ≤ v → dead v b → dead v a) :
    w ⊩ .life .none a σ ≤ʳ .life .none b τ :=
  leR_loan_right (fun v hv hb => leR_trans (life_dead_leR (hab v hv hb)) (leR_mono h hv))
    (by simpa using layout_eq_of_leR h)

/-- A borrow's place, read: its content read-only, its promise by layout. -/
theorem leR_edit (hC : w ⊩ C ≤ʳ C') (hP : P.layout = P'.layout) (hσ : w ⊩ σ ≤ʳ σ')
    (hab : ∀ v, w ≤ v → dead v a → dead v b) :
    w ⊩ .life (.edit C P) a σ ≤ʳ .life (.edit C' P') b σ' := by
  refine leR_iff.2 fun v hv => ?_
  have hl := layout_eq_of_leR hσ
  cases ha : dead v a
  · rw [Share.hdR_life (by simp)]
    simp only [ha, Bool.false_eq_true, ite_false, Access.headR]
    split_ifs with hs
    · have hs' := hollow_of_leR (leR_mono hσ hv) hs
      cases hb : dead v b
      · rw [Share.hdR_life (by simp)]
        simp only [hb, Bool.false_eq_true, ite_false, Access.headR, hs', ite_true]
        exact .inr ⟨by simp [hl], leR_mono hC hv, hP, leR_mono hσ hv,
          fun u hu hu' => hab u (_root_.le_trans hv hu) hu'⟩
      · rw [Share.hdR_life (by simp)]
        simp only [hb, ite_true]
        exact .inl ⟨by rw [Share.hollow_hdR]; exact hs', by rw [Share.layout_hdR, ← hl]; rfl⟩
    · exact .inr (Head.matchS_absurd_left.2 (by rw [Share.layout_hdR]; simp [hl]))
  · have hb := hab v hv ha
    rw [Share.hdR_life (by simp), Share.hdR_life (by simp)]
    simp only [ha, hb, ite_true]
    exact leR_iff.1 hσ v hv

theorem leR_edit_none (hC : w ⊩ C ≤ʳ C') (hP : P.layout = P'.layout) (hab : ∀ v, w ≤ v → dead v a → dead v b) :
    w ⊩ .life (.edit C P) a (.none L) ≤ʳ .life (.edit C' P') b (.none L) :=
  leR_edit hC hP (leR_refl _ _) hab

/-- Below a pointer to a dead life: any share of its layout. -/
theorem leR_ptr_dead {π : Access A K B} (hk : Leaf.isRef (K := K) t = true) (ha : dead w a)
    (hl : σ.layout = .ptr t L) : w ⊩ σ ≤ʳ .ptr t (.life π a (.none L)) := by
  refine leR_iff.2 fun v hv => .inl ⟨?_, by rw [Share.layout_hdR, hl]; rfl⟩
  have := Worlds.dead_mono hv ha
  cases π <;> simp [Share.hdR, Head.hollow, Share.hollow, Share.pinOf, hk, this]

end ReadOrder

end BorrowCheck.BL
