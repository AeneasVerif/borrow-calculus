module

public import BorrowCheck.BL.Spec.LdOrder
public import BorrowCheck.BL.Spec.HerLaws
public import BorrowCheck.BL.Spec.HerInvert
public import BorrowCheck.BL.Spec.InvertLeEv

@[expose] public section

set_option linter.unusedSectionVars false

/-! `ld7` (S1, Route S): "eventually below at the owner's order". Each node the walk crosses is undone by killing
    its atom at some future and inverting the order there. -/

namespace BorrowCheck.BL

variable {W : Type*} {A : Type} {K B : Type*} [Worlds W A] [Leaf K B] [LeafLe W K] [Kill W A]

open Worlds (dead dead_mono)

def ixUp : List Nat → List Nat
  | [] => []
  | n :: l => (n + 1) :: l

def EvLe (w : W) (σ τ : Share A K B) : Prop := ∃ v, w ≤ v ∧ v ⊩ σ ≤ₕ τ

def SolidLe (w : W) (σ τ : Share A K B) : Prop := τ.silent (fun _ => true) = false → EvLe w σ τ

variable {w : W} {σ σ₀ τ T X C P κ : Share A K B} {a s t e : A}

theorem evLe_of_leHf (h : w ⊩ σ ≤ₕ τ) : EvLe w σ τ := ⟨w, le_rfl, h⟩

theorem solidLe_of_leHf (h : w ⊩ σ ≤ₕ τ) : SolidLe w σ τ := fun _ => evLe_of_leHf h

theorem solid_of_le' (hl : w ⊩ σ ≤ τ) (hτ : τ.silent (fun _ => true) = false) :
    σ.silent (fun _ => true) = false := by
  obtain ⟨v, hv, hd⟩ := exists_dead_all w (σ.spine ++ τ.spine)
  have h1 := Share.silent_spine σ fun a ha => hd a (List.mem_append_left _ ha)
  have h2 := Share.silent_spine τ fun a ha => hd a (List.mem_append_right _ ha)
  cases hs : σ.silent (fun _ => true)
  · rfl
  · have := silent_of_le (le_mono hl hv) (by rw [h1, hs])
    rw [h2, hτ] at this
    cases this

theorem EvLe.solid (h : EvLe w σ τ) (hτ : τ.silent (fun _ => true) = false) : σ.silent (fun _ => true) = false :=
  let ⟨_, _, h⟩ := h; solid_of_le' (leHf_le h) hτ

theorem EvLe.left (h₀ : w ⊩ σ₀ ≤ₕ σ) (h : EvLe w σ τ) : EvLe w σ₀ τ :=
  let ⟨v, hv, h⟩ := h; ⟨v, hv, leHf_trans (leHf_mono h₀ hv) h⟩

theorem EvLe.showR (h : EvLe w σ (.life .show a T)) : EvLe w σ T := by
  obtain ⟨v, hv, h⟩ := h
  exact ⟨Kill.kill v a, hv.trans Kill.le_kill, (leHf_show_dead Kill.dead_kill).1 (leHf_mono h Kill.le_kill)⟩

theorem EvLe.showL (h : EvLe w (.life .show s X) τ) : EvLe w X τ := by
  obtain ⟨v, hv, h⟩ := h
  exact ⟨Kill.kill v s, hv.trans Kill.le_kill, (show_leHf_dead Kill.dead_kill).1 (leHf_mono h Kill.le_kill)⟩

theorem EvLe.loanR (ht : dead w t) (h : EvLe w σ (.life .none t T)) : EvLe w σ T := by
  obtain ⟨v, hv, h⟩ := h
  exact ⟨v, hv, (leHf_loan_dead (dead_mono hv ht)).1 h⟩

theorem EvLe.wrap (he : dead w e) (h : EvLe w (.life (.edit C P) e κ) τ) : EvLe w κ τ := by
  obtain ⟨v, hv, h⟩ := h
  exact ⟨v, hv, ((edit_leHf_dead_iff (dead_mono hv he)).1 h).1⟩

theorem EvLe.pin {x : Nat} (h : EvLe w (.pin x σ) τ) : EvLe w σ τ :=
  EvLe.left leHf_pin h

theorem EvLe.fld {σs τs : List (Share A K B)} {i : Nat} (h : EvLe w (.tuple σs) (.tuple τs))
    (hi : σs[i]? = some σ) (hj : τs[i]? = some τ) : EvLe w σ τ := by
  obtain ⟨v, hv, h⟩ := h
  obtain ⟨_, h1, h2⟩ := forall₂_getElem? (leHf_tuple_iff.1 h) hi
  rw [hj] at h1; cases h1
  exact ⟨v, hv, h2⟩

theorem EvLe.cfld {b : B} {n : Nat} {σs τs : List (Share A K B)} {i : Nat}
    (h : EvLe w (Share.con b n σs) (Share.con b n τs)) (hi : σs[i]? = some σ) (hj : τs[i]? = some τ) :
    EvLe w σ τ := by
  obtain ⟨v, hv, h⟩ := h
  obtain ⟨-, τs', hm, hf⟩ := con_leHf_variant_iff.1 h
  simp only [List.mem_singleton, Prod.mk.injEq, true_and] at hm
  subst hm
  obtain ⟨_, h1, h2⟩ := forall₂_getElem? hf hi
  rw [hj] at h1; cases h1
  exact ⟨v, hv, h2⟩

theorem EvLe.ptr {b : B} (h : EvLe w (.ptr b σ) (.ptr b τ)) (hτ : τ.silent (fun _ => true) = false) :
    EvLe w σ τ := by
  obtain ⟨v, hv, h⟩ := h
  obtain ⟨u, hu, hd⟩ := exists_dead_all v τ.spine
  obtain ⟨-, -, h | ⟨-, hs, -⟩⟩ := leHf_ptr_inv (leHf_mono h hu)
  · exact ⟨u, hv.trans hu, h⟩
  · rw [Share.silent_spine τ hd, hτ] at hs; cases hs

theorem evLe_of_leF_edit {Cτ Pτ κτ : Share A K B} {a' : A} (ha : dead w a = false) (ha' : dead w a' = false)
    (hκ : κ.hollow (dead w) = true) (hκτ : κτ.hollow (dead w) = true)
    (hF : LeF LeHf w (.life (.edit C P) a κ) (.life (.edit Cτ Pτ) a' κτ)) : EvLe w C Cτ := by
  have m := leF_iff.1 hF w le_rfl
  simp only [Share.hdR, ha, ha', Bool.false_eq_true, ite_false, Access.headR, hκ, hκτ, ite_true, Head.MatchRfQ,
    Head.hollow, false_and, false_or, Head.MatchSfQ] at m
  exact ⟨Kill.kill w a, Kill.le_kill, m.2.2.2.2.2.2.1 _ Kill.le_kill Kill.dead_kill⟩

theorem SolidLe.left (h₀ : w ⊩ σ₀ ≤ₕ σ) (h : SolidLe w σ τ) : SolidLe w σ₀ τ := fun hτ => (h hτ).left h₀

theorem SolidLe.showR (h : SolidLe w σ (.life .show a T)) : SolidLe w σ T :=
  fun hτ => (h (by simpa [Share.silent] using hτ)).showR

theorem SolidLe.showL (h : SolidLe w (.life .show s X) τ) : SolidLe w X τ := fun hτ => (h hτ).showL

theorem SolidLe.loanR (ht : dead w t) (h : SolidLe w σ (.life .none t T)) : SolidLe w σ T :=
  fun hτ => (h (by simpa [Share.silent] using hτ)).loanR ht

theorem SolidLe.wrap (he : dead w e) (h : SolidLe w (.life (.edit C P) e κ) τ) : SolidLe w κ τ :=
  fun hτ => (h hτ).wrap he

theorem SolidLe.pin {x : Nat} (h : SolidLe w (.pin x σ) τ) : SolidLe w σ τ := fun hτ => (h hτ).pin

end BorrowCheck.BL
