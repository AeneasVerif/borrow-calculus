module

public import BorrowCheck.BL.Spec.DueK

@[expose] public section

/-! `Cut σ ρ`: `ρ` is `σ` with lenders' nodes `life none m P` replaced by codes of the promise's layout. -/

namespace BorrowCheck.BL

universe u x w

variable {W : Type u} {A : Type} {K : Type x} {B : Type w} [Worlds W A] [Leaf K B] [LeafLe W K]

theorem forall₂_mem_left {α β : Type*} {R : α → β → Prop} :
    ∀ {l₁ : List α} {l₂ : List β} {a : α}, List.Forall₂ R l₁ l₂ → a ∈ l₁ → ∃ b ∈ l₂, R a b
  | _ :: _, _ :: _, _, .cons h t, hm => by
    rcases List.mem_cons.1 hm with rfl | hm
    · exact ⟨_, List.mem_cons_self .., h⟩
    · obtain ⟨b, hb, hr⟩ := forall₂_mem_left t hm
      exact ⟨b, List.mem_cons_of_mem _ hb, hr⟩

inductive Share.Cut : Share A K B → Share A K B → Prop
  | refl {σ} : Cut σ σ
  | tuple {σs ρs : List (Share A K B)} : List.Forall₂ Cut σs ρs → Cut (.tuple σs) (.tuple ρs)
  | con {b : B} {n : Nat} {σs ρs : List (Share A K B)} :
      List.Forall₂ Cut σs ρs → Cut (.variant b [(n, σs)]) (.variant b [(n, ρs)])
  | ptr {b : B} {σ ρ} : Cut σ ρ → Cut (.ptr b σ) (.ptr b ρ)
  | pin {x : Nat} {σ ρ} : Cut σ ρ → Cut (.pin x σ) (.pin x ρ)
  | cont {C P : Share A K B} {a : A} {σ ρ} : Cut σ ρ → (ρ.isNone = true → σ.isNone = true) →
      Cut (.life (.edit C P) a σ) (.life (.edit C P) a ρ)
  | «show» {a : A} {σ ρ} : Cut σ ρ → Cut (.life .show a σ) (.life .show a ρ)
  | ex {as : List A} {σ ρ} : Cut σ ρ → Cut (.ex as σ) (.ex as ρ)
  | loan {m : A} {P ρ : Share A K B} : ρ.layout = P.layout → Cut (.life .none m P) ρ

omit [Worlds W A] [LeafLe W K] in
theorem Share.Cut.duesK {d : A → Bool} {σ ρ : Share A K B} {o : Share A K B × Share A K B}
    (hc : Share.Cut σ ρ) (ho : σ.DueK d o) : ρ.DueK d o := by
  induction ho generalizing ρ with
  | tuple hm _ ih =>
    cases hc with
    | refl => exact .tuple hm (ih .refl)
    | tuple hs =>
      obtain ⟨ρ', hρ', hc'⟩ := forall₂_mem_left hs hm
      exact .tuple hρ' (ih hc')
  | variant ha hm _ ih =>
    cases hc with
    | refl => exact .variant ha hm (ih .refl)
    | con hs =>
      simp only [List.mem_singleton] at ha; subst ha
      obtain ⟨ρ', hρ', hc'⟩ := forall₂_mem_left hs hm
      exact .variant (List.mem_singleton_self _) hρ' (ih hc')
  | ptr _ ih =>
    cases hc with
    | refl => exact .ptr (ih .refl)
    | ptr hc => exact .ptr (ih hc)
  | pin _ ih =>
    cases hc with
    | refl => exact .pin (ih .refl)
    | pin hc => exact .pin (ih hc)
  | cont hπ _ ih =>
    cases hc with
    | refl => exact .cont hπ (ih .refl)
    | cont hc _ => exact .cont hπ (ih hc)
    | «show» hc => exact .cont hπ (ih hc)
    | loan => exact (hπ rfl).elim
  | here ha =>
    cases hc with
    | refl => exact .here ha
    | cont _ => exact .here ha
  | hereTop ha hn =>
    cases hc with
    | refl => exact .hereTop ha hn
    | @cont _ _ _ _ ρ _ hρ =>
      refine .hereTop ha ?_
      cases e : ρ.isNone
      · rfl
      · rw [hρ e] at hn; cases hn
  | content h _ =>
    cases hc with
    | refl => exact .content h
    | cont _ => exact .content h
  | ex _ ih =>
    cases hc with
    | refl => exact .ex (ih .refl)
    | ex hc => exact .ex (ih hc)

end BorrowCheck.BL
