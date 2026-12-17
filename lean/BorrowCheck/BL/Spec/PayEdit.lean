module

public import BorrowCheck.BL.Spec.PayCongr
public import BorrowCheck.BL.Spec.Congr

@[expose] public section

namespace BorrowCheck.BL

variable {W : Type*} {A : Type} {K B : Type*} [Worlds W A] [Leaf K B] [LeafLe W K]

open Worlds (dead)

namespace PayCl

variable {X : Rel W A K B}

omit [LeafLe W K] in
theorem cont_right {w : W} {acc : Access A K B} {a : A} {σ τ : Share A K B} (h : PayCl X w σ τ) :
    PayCl X w σ (.life acc a τ) :=
  h.congr [] (fun _ _ _ _ hm => ⟨_, rfl, hm⟩) (fun _ _ _ _ hm => .cont hm)

theorem edit {w : W} {C C' P P' σ σ' : Share A K B} {a a' : A} (hX : ∀ v x, X v x x)
    (hXle : ∀ v x y, X v x y → v ⊩ x ≤ y) (hC : PayCl X w C C')
    (hCo : ∀ v, w ≤ v → dead v a → X v C C') (hPo : ∀ v, w ≤ v → dead v a → X v P' P)
    (hσ : PayCl X w σ σ') (hab : ∀ v, w ≤ v → dead v a → dead v a') (hn : σ'.isNone = true → σ.isNone = true) :
    PayCl X w (.life (.edit C P) a σ) (.life (.edit C' P') a' σ') := by
  intro v hv π k D Q hm
  cases hm with
  | cont hm =>
    rcases hσ v hv π k D Q hm with h | ⟨D', Q', hm', h1, h2⟩
    · exact .inl h
    · exact .inr ⟨D', Q', .cont hm', h1, h2⟩
  | here hd => exact .inr ⟨C', P', .here (hab v hv hd), hCo v hv hd, hPo v hv hd⟩
  | hereTop hd hn' =>
    have hτ : σ'.isNone = false := by
      cases e : σ'.isNone
      · rfl
      · simp [hn e] at hn'
    refine .inr ⟨C', _, .hereTop (hab v hv hd) hτ, hCo v hv hd, ?_⟩
    rw [← layout_eq_of_le (hXle _ _ _ (hCo v hv hd))]; exact hX v _
  | content hm =>
    rcases hC v hv _ k D Q hm with h | ⟨D', Q', hm', h1, h2⟩
    · exact .inl h
    · exact .inr ⟨D', Q', .content hm', h1, h2⟩

end PayCl

end BorrowCheck.BL
