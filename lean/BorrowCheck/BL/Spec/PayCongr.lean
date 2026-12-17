module

public import BorrowCheck.BL.Spec.Pay

@[expose] public section

namespace BorrowCheck.BL

variable {W : Type*} {A : Type} {K B : Type*} [Worlds W A] [Leaf K B]

open Worlds (dead)

namespace PayCl

variable {X : Rel W A K B}

theorem congr {w : W} {σ σ' τ τ' : Share A K B} (s : List PStep)
    (hσ : ∀ d π k o, (π, k, o) ∈ σ'.duesP d → ∃ π₀, π = s ++ π₀ ∧ (π₀, k, o) ∈ σ.duesP d)
    (hτ : ∀ d π k o, (π, k, o) ∈ τ.duesP d → (s ++ π, k, o) ∈ τ'.duesP d)
    (h : PayCl X w σ τ) : PayCl X w σ' τ' := by
  intro v hv π k C P hm
  obtain ⟨π₀, rfl, hm₀⟩ := hσ _ _ _ _ hm
  rcases h v hv π₀ k C P hm₀ with h | ⟨C', P', hm', h1, h2⟩
  · exact .inl h
  · exact .inr ⟨C', P', hτ _ _ _ _ hm', h1, h2⟩

theorem tuple {w : W} {σs τs : List (Share A K B)} (h : List.Forall₂ (PayCl X w) σs τs) :
    PayCl X w (.tuple σs) (.tuple τs) := by
  intro v hv π k C P hm
  cases hm with
  | tuple hi hm =>
    obtain ⟨τ, hτ, gl⟩ := forall₂_getElem? h hi
    rcases gl v hv _ k C P hm with h | ⟨C', P', hm', h1, h2⟩
    · exact .inl h
    · exact .inr ⟨C', P', .tuple hτ hm', h1, h2⟩

theorem ptr {w : W} {t t' : B} {σ τ : Share A K B} (h : PayCl X w σ τ) : PayCl X w (.ptr t σ) (.ptr t' τ) :=
  h.congr [.ptr] (fun _ _ _ _ hm => by cases hm with | ptr hm => exact ⟨_, rfl, hm⟩)
    (fun _ _ _ _ hm => .ptr hm)

theorem loan_left {w : W} {a : A} {σ τ : Share A K B} (h : PayCl X w σ τ) : PayCl X w (.life .none a σ) τ :=
  h.congr [] (fun _ _ _ _ hm => by cases hm with | cont hm => exact ⟨_, rfl, hm⟩) (fun _ _ _ _ hm => hm)

theorem loan_right {w : W} {a : A} {σ τ : Share A K B} (h : PayCl X w σ τ) : PayCl X w σ (.life .none a τ) :=
  h.congr [] (fun _ _ _ _ hm => ⟨_, rfl, hm⟩) (fun _ _ _ _ hm => .cont hm)

theorem show_left {w : W} {a : A} {σ τ : Share A K B} (h : PayCl X w σ τ) : PayCl X w (.life .show a σ) τ :=
  h.congr [] (fun _ _ _ _ hm => by cases hm with | cont hm => exact ⟨_, rfl, hm⟩) (fun _ _ _ _ hm => hm)

end PayCl

end BorrowCheck.BL
