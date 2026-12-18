module

public import BorrowCheck.BL.Spec.StepNom

@[expose] public section

set_option linter.unusedSectionVars false
set_option linter.concreteInstances false

/-! A gap of the left share of a `Cg` pair is one of the right share (`Cg.gap`), and `Cg` along an inclusion of
    leaves whose silence and hollowness are kept (`Cg.imp`). -/

namespace BorrowCheck.BL.Sound

open BorrowCheck.BC BorrowCheck.BL.FromBC Share
open Worlds (dead)

variable {A W : Type} [Worlds W A] [Adts]

section Gap
variable {D : DeclCtx} [AdtsDecls D] (hD : D.WellFormed) {bs : Rel W A BCLeaf Shape}
  (hsil : SilB bs) (hhol : HolB bs)
  (hbG : ∀ w x y, bs w x y → ∀ u, w ≤ u → x.Gap (dead u) → y.Gap (dead u))
include hD hsil hhol hbG

theorem not_complete_of_silent {u : W} {σ : Sh A} (h : σ.silent (dead u)) : σ.Gap (dead u) := by
  by_contra hc
  have := Share.silent_eq_false_of_complete (d := dead u) hc
  simp [this] at h

/-- **A gap of the left share of a `Cg` pair is a gap of the right share.** -/
theorem Cg.gap {w u : W} (hu : w ≤ u) {x : Sh A} (g : x.Gap (dead u)) :
    ∀ {y : Sh A}, Cg D bs w x y → y.Gap (dead u) := by
  induction g with
  | none =>
    intro y h
    cases h with
    | base b => exact hbG _ _ _ b u hu .none
    | eq => exact .none
  | @live π a σ hπ hd =>
    intro y h
    cases h with
    | base b => exact hbG _ _ _ b u hu (.live hπ hd)
    | eq => exact .live hπ hd
    | @loan _ a' _ σ' ha _ =>
      cases hd' : dead u a'
      · exact .live (fun _ _ e => by cases e) hd'
      · rw [ha u hu hd'] at hd; cases hd
    | @«show» _ a' _ σ' ha _ =>
      cases hd' : dead u a'
      · exact .live (fun _ _ e => by cases e) hd'
      · rw [ha u hu hd'] at hd; cases hd
    | edit => exact absurd rfl (hπ _ _)
    | reserve => exact absurd rfl (hπ _ _)
    | @read _ a' _ T' L ha _ =>
      cases hd' : dead u a'
      · exact .live (fun _ _ e => by cases e) hd'
      · exact .dead hd' .none
  | @liveEdit C P a σ hd hs =>
    intro y h
    cases h with
    | base b => exact hbG _ _ _ b u hu (.liveEdit hd hs)
    | eq => exact .liveEdit hd hs
    | @edit _ a' _ C' _ P' L ha _ _ =>
      cases hd' : dead u a'
      · exact .liveEdit hd' (by simp [Share.silent])
      · exact .dead hd' .none
    | @reserve _ a' _ C' _ P' _ σ' ha _ _ _ hs' =>
      have hs'' := hs' hsil hhol u hu hs
      cases hd' : dead u a'
      · exact .liveEdit hd' hs''
      · exact .dead hd' (not_complete_of_silent hD hsil hhol hbG hs'')
  | @dead π a σ hd g ih =>
    intro y h
    cases h with
    | base b => exact hbG _ _ _ b u hu (.dead hd g)
    | eq => exact .dead hd g
    | @loan _ a' _ σ' ha hc =>
      cases hd' : dead u a'
      · exact .live (fun _ _ e => by cases e) hd'
      · exact .dead hd' (ih hc)
    | @«show» _ a' _ σ' ha hc =>
      cases hd' : dead u a'
      · exact .live (fun _ _ e => by cases e) hd'
      · exact .dead hd' (ih hc)
    | @edit _ a' _ C' _ P' L ha _ _ => exact .dead (ha u hu hd) .none
    | @reserve _ a' _ C' _ P' _ σ' ha _ _ hσ _ => exact .dead (ha u hu hd) (ih hσ)
    | @read _ a' _ T' L ha _ => exact .dead (ha u hu hd) .none
  | pin g ih =>
    intro y h
    cases h with
    | base b => exact hbG _ _ _ b u hu (.pin g)
    | eq => exact .pin g
  | @tuple σs σ hm g ih =>
    intro y h
    cases h with
    | base b => exact hbG _ _ _ b u hu (.tuple hm g)
    | eq => exact .tuple hm g
    | tuple hlen hc =>
      obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hm
      exact .tuple (List.getElem_mem _) (ih (hc i hi (hlen ▸ hi)))
  | @variant b alts a σ ha hσ g ih =>
    intro y h
    cases h with
    | base bb => exact hbG _ _ _ bb u hu (.variant ha hσ g)
    | eq => exact .variant ha hσ g
    | con hlen hc =>
      rw [List.mem_singleton] at ha
      subst ha
      obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hσ
      exact .variant (List.mem_singleton_self _) (List.getElem_mem _) (ih (hc i hi (hlen ▸ hi)))
  | ex he g _ =>
    intro y h
    cases h with
    | base b => exact hbG _ _ _ b u hu (.ex he g)
    | eq => exact .ex he g
  | @nom b kc as σs alt γs σ ha hσ g ih =>
    intro y h
    cases h with
    | base bb => exact hbG _ _ _ bb u hu (.nom ha hσ g)
    | eq => exact .nom ha hσ g
    | nil h₁ _ => rw [h₁] at ha; cases ha
    | nomV hU hc hc' hlα hlσ hα hf hb hp hp' hFf hFb =>
      rw [unfoldEx_adt hU] at ha
      obtain ⟨alt', ha', -, hm, hfa⟩ :=
        forall₂_exists_of_mem (fieldsVEx hD hU hc hc' hlα hlσ hα hf hb hp hp' hFf hFb) ha
      obtain ⟨σ', hσ', hc⟩ := forall₂_exists_of_mem (hfa γs) hσ
      exact .nom (by rw [unfoldEx_adt hU]; exact ha') (γs := hm ▸ γs) hσ' (ih hc)
    | nomT hU hsil' hhol' hc hc' hlα hlσ hα hf hb hp hp' hFf hFb =>
      rw [unfoldEx_adt hU] at ha
      obtain ⟨alt', ha', -, hm, hfa⟩ :=
        forall₂_exists_of_mem (fieldsTEx hD hsil' hhol' hU hc hc' hlα hlσ hα hf hb hp hp' hFf hFb) ha
      obtain ⟨σ', hσ', hc⟩ := forall₂_exists_of_mem (hfa γs) hσ
      exact .nom (by rw [unfoldEx_adt hU]; exact ha') (γs := hm ▸ γs) hσ' (ih hc)

end Gap

section Adt
variable {D : DeclCtx}

theorem Cg.imp {bs bs' : Rel W A BCLeaf Shape} (hsil : SilB bs') (hhol : HolB bs') {w : W}
    (hb : ∀ x y, bs w x y → bs' w x y) {x y : Sh A} (h : Cg D bs w x y) : Cg D bs' w x y := by
  induction h with
  | base h => exact .base (hb _ _ h)
  | eq => exact .eq
  | tuple hlen _ ih => exact .tuple hlen ih
  | con hlen _ ih => exact .con hlen ih
  | ptr _ hp ih => exact .ptr ih hp
  | loan ha _ ih => exact .loan ha ih
  | «show» ha _ ih => exact .show ha ih
  | edit ha _ _ ihC ihP => exact .edit ha ihC ihP
  | reserve ha _ _ _ _ hn ihC ihP ihσ => exact .reserve ha ihC ihP ihσ (fun _ _ => Cg.silent hsil hhol ihσ) hn
  | read ha _ ih => exact .read ha ih
  | nil h₁ h₂ => exact .nil h₁ h₂
  | nomV hU hc hc' hlα hlσ hα _ _ hp hp' _ _ ihf ihb ihFf ihFb =>
    exact .nomV hU hc hc' hlα hlσ hα ihf ihb hp hp' ihFf ihFb
  | nomT hU _ _ hc hc' hlα hlσ hα _ _ hp hp' _ _ ihf ihb ihFf ihFb =>
    exact .nomT hU hsil hhol hc hc' hlα hlσ hα ihf ihb hp hp' ihFf ihFb

end Adt

end BorrowCheck.BL.Sound
