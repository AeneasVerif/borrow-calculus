module

public import BorrowCheck.BL.Spec.InvertLe

@[expose] public section

set_option linter.unusedSectionVars false

/-! Inversion below a pointer whose pointee is solid at SOME future: a head-normal share below it is a pointer
    (or void). Solidity at the end: a share whose spine is dead is silent iff it is silent with every atom dead. -/

namespace BorrowCheck.BL

universe u x w

variable {W : Type u} {A : Type} {K : Type x} {B : Type w} [Worlds W A] [Leaf K B] [LeafLe W K]

open Worlds (dead dead_mono)

variable {w v : W} {σ τ : Share A K B} {b : B}

/-- The atoms on the spine of a share: those of the lives and pins on top. -/
def Share.spine : Share A K B → List A
  | .life _ a σ => a :: σ.spine
  | .pin _ σ => σ.spine
  | _ => []

theorem Share.silent_spine {d : A → Bool} :
    ∀ σ : Share A K B, (∀ a ∈ σ.spine, d a = true) → σ.silent d = σ.silent (fun _ => true)
  | .life π a σ, h => by
    have ha := h a List.mem_cons_self
    have ih := Share.silent_spine σ fun x hx => h x (List.mem_cons_of_mem _ hx)
    cases π <;> simp [Share.silent, ha, ih]
  | .pin _ σ, h => by simp only [Share.silent]; exact Share.silent_spine σ h
  | .val _, _ | .empty _, _ | .tuple _, _ | .variant _ _, _ | .ptr _ _, _ | .none _, _ | .nom _ _ _ _, _ | .fn _ _ _, _ | .ex _ _, _ => rfl

theorem exists_dead_all [Kill W A] (w : W) : ∀ l : List A, ∃ v, w ≤ v ∧ ∀ a ∈ l, dead v a = true
  | [] => ⟨w, le_rfl, by simp⟩
  | a :: l => by
    obtain ⟨v, hv, hd⟩ := exists_dead_all w l
    refine ⟨Kill.kill v a, hv.trans Kill.le_kill, fun x hx => ?_⟩
    rcases List.mem_cons.1 hx with rfl | hx
    · exact Kill.dead_kill
    · exact dead_mono Kill.le_kill (hd x hx)

/-- A head-normal share below a live owner: a live owner (content below, promise above, atom dying no later,
    continuation below), or made as nobody (the only case when the continuation is not silent now). -/
theorem whnf_le_owner {w : W} {σ C P σ₀ : Share A K B} {a : A} (h : w ⊩ σ ≤ .life (.edit C P) a σ₀)
    (ha : dead w a = false) (hw : σ.Whnf (dead w)) :
    σ.Void ∨ ∃ C' P' a' σ₁, σ = .life (.edit C' P') a' σ₁ ∧ dead w a' = false ∧ w ⊩ C' ≤ C ∧
      w ⊩ P ≤ P' ∧ w ⊩ σ₁ ≤ σ₀ ∧ ∀ u, w ≤ u → dead u a' → dead u a := by
  have hab' : ∀ σ', σ.Unwraps (dead w) σ' → σ'.hd (dead w) = .absurd σ₀.layout → σ.Void := fun σ' hu hab => by
    obtain ⟨rfl, hs⟩ := hw.unwraps hu (by rw [hab]; rfl)
    exact Share.void_of_absurd hs hw.2 hab
  by_cases hs : σ₀.silent (dead w) = true
  · obtain ⟨σ', hu, hc | hab⟩ := le_edit_inv h ha hs
    · obtain ⟨C', P', a', σ₁, rfl, ha', h₁, h₂, h₃, h₄⟩ := hc
      obtain ⟨e, -⟩ := hw.unwraps hu (by
        rw [Share.hd_alive ha']; simp only [Access.head]; split <;> rfl)
      subst e
      exact .inr ⟨C', P', a', σ₁, rfl, ha', h₁, h₂, h₃, h₄⟩
    · exact .inl (hab' σ' hu hab)
  · obtain ⟨σ', hu, -⟩ := σ.unwraps_surface (d := dead w)
    have m := (le_iff.1 h w le_rfl).1
    rw [hu.hd_eq, Share.hd_alive ha] at m
    simp only [Access.head, hs, Bool.false_eq_true, ↓reduceIte, Head.match_absurd] at m
    exact .inl (hab' σ' hu m)

end BorrowCheck.BL
