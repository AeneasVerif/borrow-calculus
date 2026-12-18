module

public import BorrowCheck.BL.Spec.NomVariance
public import BorrowCheck.BL.Spec.PayEdit
public import BorrowCheck.BL.Spec.PaySpine
public import BorrowCheck.BL.Spec.Congr
public import BorrowCheck.BL.Spec.InvertLe

@[expose] public section

set_option linter.unusedSectionVars false
set_option linter.concreteInstances false

namespace BorrowCheck.BL.Sound

open BorrowCheck.BC BorrowCheck.BL.FromBC Share
open Worlds (dead)

variable {A W : Type} [Worlds W A] [Adts]

section Pays
variable {D : DeclCtx} [AdtsDecls D] (hD : D.WellFormed) {bs : Rel W A BCLeaf Shape}
  (hmono : ∀ w v x y, w ≤ v → bs w x y → bs v x y)
  (hlay : ∀ w x y, bs w x y → x.layout = y.layout)
  (hbP : ∀ w x y, bs w x y → PayCl bs w x y)
include hD hmono hlay hbP

/-- The paying step of `Cg` over leaves that pay in themselves. -/
theorem Cg.paysB {w : W} {x y : Sh A} (h : Cg D bs w x y) {v : W} (hv : w ≤ v) {π : List PStep} {k : DKind}
    {C P : Sh A} (ho : x.DueP (dead v) (π, k, (C, P))) :
    Cg D bs v C P ∨ ∃ C' P', y.DueP (dead v) (π, k, (C', P')) ∧ Cg D bs v C C' ∧ Cg D bs v P' P := by
  have fut : ∀ {x y : Sh A}, Cg D bs w x y → Cg D bs v x y := fun h => h.future (fun x y => hmono _ _ x y hv) hv
  have lay : ∀ {x y : Sh A}, Cg D bs w x y → x.layout = y.layout := fun h => h.layout_eq (hlay w)
  have hB : ∀ {x y : Sh A} {π k C P}, bs w x y → x.DueP (dead v) (π, k, (C, P)) →
      Cg D bs v C P ∨ ∃ C' P', y.DueP (dead v) (π, k, (C', P')) ∧ Cg D bs v C C' ∧ Cg D bs v P' P :=
    fun g ho => (hbP _ _ _ g v hv _ _ _ _ ho).imp .base fun ⟨C', P', hm, h1, h2⟩ => ⟨C', P', hm, .base h1, .base h2⟩
  have hE : ∀ {x : Sh A} {π k C P}, x.DueP (dead v) (π, k, (C, P)) →
      Cg D bs v C P ∨ ∃ C' P', x.DueP (dead v) (π, k, (C', P')) ∧ Cg D bs v C C' ∧ Cg D bs v P' P :=
    fun ho => .inr ⟨_, _, ho, .eq, .eq⟩
  have lift : ∀ {y y' : Sh A} {s : List PStep} {π k C P},
      (∀ {π' k' C' P'}, y.DueP (dead v) (π', k', (C', P')) → y'.DueP (dead v) (s ++ π', k', (C', P'))) →
      (Cg D bs v C P ∨ ∃ C' P', y.DueP (dead v) (π, k, (C', P')) ∧ Cg D bs v C C' ∧ Cg D bs v P' P) →
      Cg D bs v C P ∨ ∃ C' P', y'.DueP (dead v) (s ++ π, k, (C', P')) ∧ Cg D bs v C C' ∧ Cg D bs v P' P :=
    fun f r => r.imp id fun ⟨C', P', hm, h1, h2⟩ => ⟨C', P', f hm, h1, h2⟩
  generalize e : (π, k, (C, P)) = o at ho
  induction ho generalizing y π k C P with
  | tuple hi hd ih =>
    cases e
    cases h with
    | base g => exact hB g (.tuple hi hd)
    | eq => exact hE (.tuple hi hd)
    | tuple hlen hc =>
      obtain ⟨hlt, rfl⟩ := List.getElem?_eq_some_iff.1 hi
      exact lift (s := [_]) (fun hm => .tuple (List.getElem?_eq_getElem (hlen ▸ hlt)) hm)
        (ih (hc _ hlt (hlen ▸ hlt)) rfl)
  | variant ha hj hd ih =>
    cases e
    cases h with
    | base g => exact hB g (.variant ha hj hd)
    | eq => exact hE (.variant ha hj hd)
    | con hlen hc =>
      rw [List.mem_singleton] at ha
      cases ha
      obtain ⟨hlt, rfl⟩ := List.getElem?_eq_some_iff.1 hj
      exact lift (s := [_]) (fun hm => .variant (List.mem_singleton_self _) (List.getElem?_eq_getElem (hlen ▸ hlt)) hm)
        (ih (hc _ hlt (hlen ▸ hlt)) rfl)
  | ptr hd ih =>
    cases e
    cases h with
    | base g => exact hB g (.ptr hd)
    | eq => exact hE (.ptr hd)
    | ptr hc _ => exact lift (s := [.ptr]) (fun hm => .ptr hm) (ih hc rfl)
  | pin hd ih =>
    subst e
    cases h with
    | base g => exact hB g (.pin hd)
    | eq => exact hE (.pin hd)
  | cont hd ih =>
    subst e
    cases h with
    | base g => exact hB g (.cont hd)
    | eq => exact hE (.cont hd)
    | loan _ hc => exact lift (s := []) (fun hm => .cont hm) (ih hc rfl)
    | «show» _ hc => exact lift (s := []) (fun hm => .cont hm) (ih hc rfl)
    | edit => cases hd
    | reserve _ _ _ hσ _ => exact lift (s := []) (fun hm => .cont hm) (ih hσ rfl)
    | read => cases hd
  | here hda =>
    cases e
    cases h with
    | base g => exact hB g (.here hda)
    | eq => exact hE (.here hda)
    | edit ha hC hP => exact .inr ⟨_, _, .here (ha v hv hda), fut hC, fut hP⟩
    | reserve ha hC hP _ _ => exact .inr ⟨_, _, .here (ha v hv hda), fut hC, fut hP⟩
  | hereTop hda hnσ =>
    cases e
    cases h with
    | base g => exact hB g (.hereTop hda hnσ)
    | eq => exact hE (.hereTop hda hnσ)
    | edit => simp at hnσ
    | @reserve _ _ _ _ _ _ _ σ' ha hC _ _ _ hn =>
      have hn' : σ'.isNone = false := by
        cases e : σ'.isNone
        · rfl
        · rw [hn e] at hnσ; cases hnσ
      refine .inr ⟨_, _, .hereTop (ha v hv hda) hn', fut hC, ?_⟩
      rw [lay hC]; exact .eq
  | content hd ih =>
    cases e
    cases h with
    | base g => exact hB g (.content hd)
    | eq => exact hE (.content hd)
    | edit _ hC _ => exact lift (s := [.content]) (fun hm => .content hm) (ih hC rfl)
    | reserve _ hC _ _ _ => exact lift (s := [.content]) (fun hm => .content hm) (ih hC rfl)
  | ex hd _ =>
    cases e
    cases h with
    | base g => exact hB g (.ex hd)
    | eq => exact hE (.ex hd)
  | nom0 ha h0 hj hd ih =>
    cases e
    cases h with
    | base g => exact hB g (.nom0 ha h0 hj hd)
    | eq => exact hE (.nom0 ha h0 hj hd)
    | nil h₁ _ => rw [h₁] at ha; cases ha
    | nomV hU hc hc' hlα hlσ hα hf hb hp hp' hFf hFb =>
      rw [unfoldEx_adt hU] at ha
      obtain ⟨kk, hk⟩ := List.mem_iff_getElem?.1 ha
      obtain ⟨alt', hk', etag, hm, hfa⟩ :=
        forall₂_getElem? (fieldsVEx hD hU hc hc' hlα hlσ hα hf hb hp hp' hFf hFb) hk
      have h0' : alt'.exCount = 0 := hm.symm.trans h0
      have hfa0 := hfa (fun i => (h0 ▸ i).elim0)
      rw [NomAlt.inst_zero h0, NomAlt.inst_zero h0'] at hfa0
      obtain ⟨σ', hσ', hc⟩ := forall₂_getElem? hfa0 hj
      exact lift (s := [_]) (fun hm' => by
        rw [etag]
        exact .nom0 (by rw [unfoldEx_adt hU]; exact List.mem_of_getElem? hk') h0' hσ' hm') (ih hc rfl)
    | nomT hU hsil hhol hc hc' hlα hlσ hα hf hb hp hp' hFf hFb =>
      rw [unfoldEx_adt hU] at ha
      obtain ⟨kk, hk⟩ := List.mem_iff_getElem?.1 ha
      obtain ⟨alt', hk', etag, hm, hfa⟩ :=
        forall₂_getElem? (fieldsTEx hD hsil hhol hU hc hc' hlα hlσ hα hf hb hp hp' hFf hFb) hk
      have h0' : alt'.exCount = 0 := hm.symm.trans h0
      have hfa0 := hfa (fun i => (h0 ▸ i).elim0)
      rw [NomAlt.inst_zero h0, NomAlt.inst_zero h0'] at hfa0
      obtain ⟨σ', hσ', hc⟩ := forall₂_getElem? hfa0 hj
      exact lift (s := [_]) (fun hm' => by
        rw [etag]
        exact .nom0 (by rw [unfoldEx_adt hU]; exact List.mem_of_getElem? hk') h0' hσ' hm') (ih hc rfl)
  | @nomEx _ _ _ _ alt γs _ _ _ _ _ ha hpos hj hd ih =>
    cases e
    cases h with
    | base g => exact hB g (.nomEx ha hpos hj hd)
    | eq => exact hE (.nomEx ha hpos hj hd)
    | nil h₁ _ => rw [h₁] at ha; cases ha
    | nomV hU hc hc' hlα hlσ hα hf hb hp hp' hFf hFb =>
      rw [unfoldEx_adt hU] at ha
      obtain ⟨kk, hk⟩ := List.mem_iff_getElem?.1 ha
      obtain ⟨alt', hk', etag, hm, hfa⟩ :=
        forall₂_getElem? (fieldsVEx hD hU hc hc' hlα hlσ hα hf hb hp hp' hFf hFb) hk
      have hpos' : 0 < alt'.exCount := hm ▸ hpos
      obtain ⟨σ', hσ', hc⟩ := forall₂_getElem? (hfa γs) hj
      have hof : List.ofFn (hm ▸ γs) = List.ofFn γs := List.ofFn_cast hm γs
      exact lift (s := [.ex ((List.ofFn γs).all fun a => !dead v a), .alt alt.tag _]) (fun hm' => by
        rw [etag, ← hof]
        exact .nomEx (by rw [unfoldEx_adt hU]; exact List.mem_of_getElem? hk') hpos' (γs := hm ▸ γs) hσ' hm') (ih hc rfl)
    | nomT hU hsil hhol hc hc' hlα hlσ hα hf hb hp hp' hFf hFb =>
      rw [unfoldEx_adt hU] at ha
      obtain ⟨kk, hk⟩ := List.mem_iff_getElem?.1 ha
      obtain ⟨alt', hk', etag, hm, hfa⟩ :=
        forall₂_getElem? (fieldsTEx hD hsil hhol hU hc hc' hlα hlσ hα hf hb hp hp' hFf hFb) hk
      have hpos' : 0 < alt'.exCount := hm ▸ hpos
      obtain ⟨σ', hσ', hc⟩ := forall₂_getElem? (hfa γs) hj
      have hof : List.ofFn (hm ▸ γs) = List.ofFn γs := List.ofFn_cast hm γs
      exact lift (s := [.ex ((List.ofFn γs).all fun a => !dead v a), .alt alt.tag _]) (fun hm' => by
        rw [etag, ← hof]
        exact .nomEx (by rw [unfoldEx_adt hU]; exact List.mem_of_getElem? hk') hpos' (γs := hm ▸ γs) hσ' hm') (ih hc rfl)

end Pays

end BorrowCheck.BL.Sound
