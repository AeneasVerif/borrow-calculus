module

public import BorrowCheck.BL.Spec.LdOrder

@[expose] public section

/-! CARVE at the owner's order `LeHf` (`lodger-r12.md` §6.5): a lender inserted along a decorated path on both
    sides keeps the owner's order, the frozen relation and the paying clause. -/

namespace BorrowCheck.BL

variable {W : Type*} {A : Type} {K B : Type*} [Worlds W A] [Leaf K B] [LeafLe W K]

open Worlds (dead dead_mono)

section Carve
variable {b : A} {w : W} {σ τ σ' τ' : Share A K B}

theorem List.map_set_eq {α β : Type*} (f : α → β) {l : List α} {i : Nat} {x x' : α} (h : l[i]? = some x)
    (e : f x' = f x) : (l.set i x').map f = l.map f := by
  apply List.ext_getElem?; intro j
  simp only [List.getElem?_map, List.getElem?_set]
  split
  · subst_vars; have := (List.getElem?_eq_some_iff.1 h).1; simp_all
  · rfl

/-- A head the owner may leave for a live lender: `none` or a lender. -/
def Head.Vacant : Head A K B → Prop
  | .none _ | .show _ _ => True
  | _ => False

theorem Head.show_match_iff {le : Rel W A K B} {v : W} {σ : Share A K B} {L : Layout B} {h : Head A K B} :
    (Head.show σ L).Match le v h ↔ h.Vacant ∧ L = h.layout ∧ (σ.hollow (dead v) → h.silent (dead v)) := by
  cases h <;> simp [Head.Match, Head.Vacant, Head.complete, Head.Gap, Head.layout, Head.silent, Head.isAbsurd]

theorem forall₂_set₂ {α β : Type*} {R : α → β → Prop} :
    ∀ {l : List α} {l' : List β} {i : Nat} {x : α} {y : β} {x' : α} {y' : β},
      List.Forall₂ R l l' → l[i]? = some x → l'[i]? = some y → (R x y → R x' y') →
      List.Forall₂ R (l.set i x') (l'.set i y')
  | _, _, _, _, _, _, _, .nil, h, _, _ => by simp at h
  | _ :: _, _ :: _, 0, _, _, _, _, .cons r t, h, h', f => by
    simp only [List.getElem?_cons_zero, Option.some.injEq] at h h'; subst h h'
    exact .cons (f r) t
  | _ :: _, _ :: _, i + 1, _, _, _, _, .cons r t, h, h', f => by
    simp only [List.getElem?_cons_succ] at h h'
    exact .cons r (forall₂_set₂ t h h' f)

theorem forall₂_get₂ {α β : Type*} {R : α → β → Prop} {l : List α} {l' : List β} {i : Nat} {x : α} {y : β}
    (h : List.Forall₂ R l l') (hx : l[i]? = some x) (hy : l'[i]? = some y) : R x y := by
  obtain ⟨y', hy', r⟩ := forall₂_getElem? h hx
  rw [hy] at hy'; cases hy'; exact r

omit [LeafLe W K] in
theorem Share.OwnDue.congr {d : A → Bool} {C P κ κ' : Share A K B} {t : A} {x}
    (hn : κ.isNone = κ'.isNone) (h : Share.OwnDue d C P t κ x) : Share.OwnDue d C P t κ' x := by
  cases h with
  | here h => exact .here h
  | top h h' => exact .top h (hn ▸ h')
  | content h => exact .content h

theorem OwnPaid.trans_right {v : W} {C P κ κ' τ τ' : Share A K B} {t : A} (hn : κ.isNone = κ'.isNone)
    (h : OwnPaid LeHf v C P t κ τ) (hτ : PayCl LeHf v τ τ') : OwnPaid LeHf v C P t κ' τ' := by
  intro x hx π k C₀ P₀ hm
  rcases h x hx π k C₀ P₀ (hm.congr hn.symm) with h | ⟨C₁, P₁, hm₁, h1, h2⟩
  · exact .inl h
  rcases hτ x hx π k C₁ P₁ hm₁ with g | ⟨C₂, P₂, hm₂, g1, g2⟩
  · exact .inl (leHf_trans (leHf_trans h1 g) h2)
  · exact .inr ⟨C₂, P₂, hm₂, leHf_trans h1 g1, leHf_trans g2 h2⟩

theorem Head.match_edit_congr {le : Rel W A K B} {v : W} {C C' P κ : Share A K B} {a : A} {L : Layout B}
    {h' : Head A K B} (hne : ∀ C P a κ L, h' ≠ .edit C P a κ L) (m : (Head.edit C P a κ L).Match le v h') :
    (Head.edit C' P a κ L).Match le v h' := by
  cases h' with
  | edit => exact (hne _ _ _ _ _ rfl).elim
  | _ => exact m

theorem Head.matchRf_edit_congr {X Y : Rel W A K B} {v : W} {C C' P κ : Share A K B} {a : A} {L : Layout B}
    {h' : Head A K B} (hne : ∀ C P a κ L, h' ≠ .edit C P a κ L) (m : (Head.edit C P a κ L).MatchRf X Y v h') :
    (Head.edit C' P a κ L).MatchRf X Y v h' := by
  rcases m with l | r
  · exact .inl l
  · exfalso
    cases h' with
    | edit => exact hne _ _ _ _ _ rfl
    | _ => simp [Head.MatchSfQ, Head.isAbsurd] at r

end Carve

end BorrowCheck.BL
