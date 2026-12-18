module

public import BorrowCheck.BL.Spec.NomVariance
public import BorrowCheck.BL.Spec.UptoHeads

@[expose] public section

set_option linter.unusedSectionVars false
set_option linter.concreteInstances false

/-! The variance of declared types up to a candidate: `Cg D bs`, the pairs related position by position with `bs`
    at the leaves, steps into `Upto X` for any candidate `X` containing it, as soon as the leaf pairs do — heads
    from the heads of the leaves, dues from their dues. Nothing of the order `Le` is asked of the leaves. -/

namespace BorrowCheck.BL.Sound

open BorrowCheck.BC BorrowCheck.BL.FromBC Share
open Worlds (dead)

variable {A W : Type} [Worlds W A] [Adts]

section Leaves
variable {X : Rel W A BCLeaf Shape}

theorem silB_of_heads {bs : Rel W A BCLeaf Shape} (hb : ∀ w x y, bs w x y → HeadStep X w x y) : SilB bs := by
  intro w x y h u hu hs
  rw [← Share.hd_silent] at hs ⊢
  exact Head.silent_of_match (hb w x y h u hu).1 hs

theorem leR_of_heads {bs : Rel W A BCLeaf Shape} (hb : ∀ w x y, bs w x y → HeadStep X w x y) {w : W}
    {x y : Sh A} (h : bs w x y) : w ⊩ x ≤ʳ y :=
  leR_iff.2 fun v hv => (hb w x y h v hv).2

theorem holB_of_heads {bs : Rel W A BCLeaf Shape} (hb : ∀ w x y, bs w x y → HeadStep X w x y) : HolB bs :=
  fun _ _ _ h _ hu hx => hollow_of_leR (leR_mono (leR_of_heads hb h) hu) hx

end Leaves

section StepsY
variable {D : DeclCtx} [AdtsDecls D] (hD : D.WellFormed) {Y bs : Rel W A BCLeaf Shape}
  (hY : ∀ w x y, Cg D bs w x y → Y w x y) (hrefl : ∀ w x, Y w x x)
  (hmono : ∀ w v x y, w ≤ v → bs w x y → bs v x y)
  (hlay : ∀ w x y, bs w x y → x.layout = y.layout)
  (hbH : ∀ w x y, bs w x y → HeadStep Y w x y)
include hD hY hrefl hmono hlay hbH

theorem Cg.upY {w v : W} {x y : Sh A} (hv : w ≤ v) (h : Cg D bs w x y) : Y v x y :=
  hY v x y (h.future (fun x y => hmono _ _ x y hv) hv)

theorem Cg.matchY {w : W} {x y : Sh A} (h : Cg D bs w x y) :
    ∀ v, w ≤ v → (x.hd (dead v)).Match Y v (y.hd (dead v)) := by
  have hL : ∀ {x y : Sh A}, Cg D bs w x y → x.layout = y.layout := fun h => h.layout_eq (hlay w)
  have hsil := silB_of_heads hbH
  have hhol := holB_of_heads hbH
  induction h with
  | base h => exact fun v hv => (hbH _ _ _ h v hv).1
  | eq => exact fun v hv => Head.match_refl fun _ _ => hrefl _ _
  | tuple hlen hc _ =>
    intro v hv
    exact (Head.match_tuple' rfl).2 ⟨_, rfl, forall₂_of_getElem hlen fun i h₁ h₂ =>
      (hc i h₁ h₂).upY hD hY hrefl hmono hlay hbH hv⟩
  | con hlen hc _ =>
    exact fun v hv => alts_match (.cons ⟨rfl, forall₂_of_getElem hlen fun i h₁ h₂ =>
      (hc i h₁ h₂).upY hD hY hrefl hmono hlay hbH hv⟩ .nil)
  | ptr hc hpin _ =>
    exact fun v hv => (Head.match_ptr' rfl).2 (.inl ⟨_, rfl, .inl hpin, .inl (hc.upY hD hY hrefl hmono hlay hbH hv)⟩)
  | @loan a a' σ σ' ha hc ih =>
    intro v hv
    cases hd' : dead v a'
    · rw [Share.hd_alive hd']
      exact Head.match_none.2 (by rw [Share.layout_hd]; simpa using hL hc)
    · rw [Share.hd_dead (ha v hv hd'), Share.hd_dead hd']
      exact ih v hv
  | @«show» a a' σ σ' ha hc ih =>
    intro v hv
    cases hd' : dead v a'
    · rw [Share.hd_alive hd']
      refine Head.match_show.2 (.inr ⟨by rw [Share.layout_hd]; simpa using hL hc, fun hs => ?_⟩)
      rw [Share.hd_silent] at hs
      refine hc.hollow hhol v hv ?_
      simp only [Share.silent] at hs
      by_cases hd : dead v a = true
      · rw [ite_eq_left hd] at hs; exact Share.hollow_of_silent hs
      · rwa [ite_eq_right hd] at hs
    · rw [Share.hd_dead (ha v hv hd'), Share.hd_dead hd']
      exact ih v hv
  | @edit a a' C C' P P' L₀ ha hC hP =>
    intro v hv
    cases hd : dead v a
    · rw [Share.hd_alive hd]
      cases hd' : dead v a'
      · rw [Share.hd_alive hd']
        simp only [Access.head, Share.silent, ↓reduceIte]
        exact (Head.match_edit' rfl).2 ⟨C, P, a, _, rfl, hC.upY hD hY hrefl hmono hlay hbH hv,
          hP.upY hD hY hrefl hmono hlay hbH hv, hrefl _ _, fun u hu h => ha u (hv.trans hu) h⟩
      · rw [Share.hd_dead hd']
        exact Head.match_none.2 (by simp [Access.head, Share.silent, Head.layout])
    · rw [Share.hd_dead hd, Share.hd_dead (ha v hv hd)]
      exact Head.match_none.2 rfl
  | @reserve a a' C C' P P' σ σ' ha hC hP hσ hsilσ _ _ _ ihσ =>
    intro v hv
    cases hd : dead v a
    · rw [Share.hd_alive hd]
      by_cases hs : σ.silent (dead v) = true
      · have hs' := hsilσ hsil hhol v hv hs
        cases hd' : dead v a'
        · rw [Share.hd_alive hd']
          simp only [Access.head]
          rw [ite_eq_left hs, ite_eq_left hs']
          exact (Head.match_edit' rfl).2 ⟨C, P, a, σ, by rw [hL hσ], hC.upY hD hY hrefl hmono hlay hbH hv,
            hP.upY hD hY hrefl hmono hlay hbH hv, hσ.upY hD hY hrefl hmono hlay hbH hv,
            fun u hu h => ha u (hv.trans hu) h⟩
        · rw [Share.hd_dead hd']
          have hh := σ'.layout_hd (dead v)
          have hn := Share.hd_silent (dead v) σ'
          simp only [Access.head, hs, ↓reduceIte]
          cases e : σ'.hd (dead v) <;> rw [e] at hh hn <;> simp only [Head.silent] at hn <;>
            simp only [hs', Bool.false_eq_true] at hn
          · exact Head.match_none.2 (by simp only [Head.layout, hL hσ] at hh ⊢; exact hh.symm)
          · rw [Head.match_show' rfl]
            exact ⟨by simp only [Head.layout, hL hσ] at hh ⊢; exact hh.symm, fun _ => hn⟩
      · simp only [Access.head, hs, Bool.false_eq_true, ↓reduceIte]
        exact Head.absurd_match.2 (by rw [Share.layout_hd, hL hσ]; rfl)
    · rw [Share.hd_dead hd, Share.hd_dead (ha v hv hd)]
      exact ihσ v hv
  | @read a a' T T' L₀ ha hT =>
    intro v hv
    cases hd : dead v a
    · rw [Share.hd_alive hd]
      cases hd' : dead v a'
      · rw [Share.hd_alive hd']
        exact (Head.match_read' rfl).2 ⟨T, rfl, leR_mono (Cg.leR hD (fun _ _ _ g => leR_of_heads hbH g) hmono hT) hv⟩
      · rw [Share.hd_dead hd']
        exact Head.match_none.2 rfl
    · rw [Share.hd_dead hd, Share.hd_dead (ha v hv hd)]
      exact Head.match_none.2 rfl
  | nil h₁ h₂ =>
    intro v hv
    simp only [Share.hd, h₁, h₂, Head.ofNomAlts]
    exact Head.absurd_match.2 rfl
  | nomV hU hc hc' hlα hlσ hα hf hb hp hp' hFf hFb =>
    intro v hv
    simp only [Share.hd, unfoldEx_adt hU]
    exact nomAlts_match ((fieldsVEx hD hU hc hc' hlα hlσ hα hf hb hp hp' hFf hFb).imp fun _ _ h =>
      ⟨h.1, h.2.imp fun hm f γs => (f γs).imp fun _ _ g => g.upY hD hY hrefl hmono hlay hbH hv⟩)
  | nomT hU hsil' hhol' hc hc' hlα hlσ hα hf hb hp hp' hFf hFb =>
    intro v hv
    simp only [Share.hd, unfoldEx_adt hU]
    exact nomAlts_match ((fieldsTEx hD hsil' hhol' hU hc hc' hlα hlσ hα hf hb hp hp' hFf hFb).imp fun _ _ h =>
      ⟨h.1, h.2.imp fun hm f γs => (f γs).imp fun _ _ g => g.upY hD hY hrefl hmono hlay hbH hv⟩)

end StepsY

section Steps
variable {D : DeclCtx} [AdtsDecls D] (hD : D.WellFormed) {X bs : Rel W A BCLeaf Shape}
  (hX : ∀ w x y, Cg D bs w x y → X w x y) (hmono : ∀ w v x y, w ≤ v → bs w x y → bs v x y)
  (hlay : ∀ w x y, bs w x y → x.layout = y.layout)
  (hbH : ∀ w x y, bs w x y → HeadStep (Upto X) w x y)
include hD hX hmono hlay hbH

theorem Cg.upX {w v : W} {x y : Sh A} (hv : w ≤ v) (h : Cg D bs w x y) : Upto X v x y :=
  .single (.inl ⟨v, le_rfl, hX v x y (h.future (fun x y => hmono _ _ x y hv) hv)⟩)

/-- The owner's head step of `Cg` up to `X`. -/
theorem Cg.matchX {w : W} {x y : Sh A} (h : Cg D bs w x y) :
    ∀ v, w ≤ v → (x.hd (dead v)).Match (Upto X) v (y.hd (dead v)) :=
  h.matchY hD (fun w x y g => .single (.inl ⟨w, le_rfl, hX w x y g⟩)) (fun _ _ => .single (.inr (le_refl _ _)))
    hmono hlay hbH

/-- The head step of `Cg` up to `X`: owner's heads by `Cg.matchX`, reader's heads by the reader's order of `Cg`. -/
theorem Cg.headStepX {w : W} {x y : Sh A} (h : Cg D bs w x y) : HeadStep (Upto X) w x y :=
  fun v hv => ⟨h.matchX hD hX hmono hlay hbH v hv,
    leR_iff.1 (Cg.leR hD (fun _ _ _ g => leR_of_heads hbH g) hmono h) v hv⟩

/-- The dues of `Cg` up to `X`: each due of the left share is a chain through the dues of the right one, the
    leaves by their own dues. -/
theorem Cg.duesX (hbD : ∀ w x y, bs w x y → DuesStep (Upto X) w x y) {w : W} {x y : Sh A} (h : Cg D bs w x y)
    {v : W} (hv : w ≤ v) {p : Guard × (Sh A × Sh A)} (ho : x.DueG (dead v) p) :
    Chain (Upto X v) (y.duesUnder (dead v) p.1) p.2.1 p.2.2 := by
  have hB : ∀ {x y : Sh A} {p : Guard × (Sh A × Sh A)}, bs w x y → x.DueG (dead v) p →
      Chain (Upto X v) (y.duesUnder (dead v) p.1) p.2.1 p.2.2 := fun g ho => hbD _ _ _ g v hv _ ho
  have hE : ∀ {x : Sh A} {p : Guard × (Sh A × Sh A)}, x.DueG (dead v) p →
      Chain (Upto X v) (x.duesUnder (dead v) p.1) p.2.1 p.2.2 :=
    fun ho => Chain.of_mem (fun _ => .single (.inr (le_refl _ _))) (Share.duesUnder_self ho)
  induction ho generalizing y with
  | tuple hi hd ih =>
    cases h with
    | base g => exact hB g (.tuple hi hd)
    | eq => exact hE (.tuple hi hd)
    | tuple hlen hc =>
      obtain ⟨hlt, rfl⟩ := List.getElem?_eq_some_iff.1 hi
      exact (ih (hc _ hlt (hlen ▸ hlt))).mono fun _ h =>
        Share.duesUnder_tuple (List.getElem?_eq_getElem (hlen ▸ hlt)) h
  | variant ha hj hd ih =>
    cases h with
    | base g => exact hB g (.variant ha hj hd)
    | eq => exact hE (.variant ha hj hd)
    | con hlen hc =>
      rw [List.mem_singleton] at ha
      cases ha
      obtain ⟨hlt, rfl⟩ := List.getElem?_eq_some_iff.1 hj
      exact (ih (hc _ hlt (hlen ▸ hlt))).mono fun _ h =>
        Share.duesUnder_variant (List.mem_singleton_self _) (List.getElem?_eq_getElem (hlen ▸ hlt)) h
  | ptr hd ih =>
    cases h with
    | base g => exact hB g (.ptr hd)
    | eq => exact hE (.ptr hd)
    | ptr hc _ => exact (ih hc).mono fun _ h => by rwa [Share.duesUnder_ptr]
  | pin hd ih =>
    cases h with
    | base g => exact hB g (.pin hd)
    | eq => exact hE (.pin hd)
  | cont hd ih =>
    cases h with
    | base g => exact hB g (.cont hd)
    | eq => exact hE (.cont hd)
    | loan _ hc => exact (ih hc).mono fun _ h => Share.duesUnder_cont h
    | «show» _ hc => exact (ih hc).mono fun _ h => Share.duesUnder_cont h
    | edit => cases hd
    | reserve _ _ _ hσ _ => exact (ih hσ).mono fun _ h => Share.duesUnder_cont h
    | read => cases hd
  | here hda =>
    cases h with
    | base g => exact hB g (.here hda)
    | eq => exact hE (.here hda)
    | edit ha hC hP =>
      exact .step (hC.upX hD hX hmono hlay hbH hv) (Share.duesUnder_here (ha v hv hda)) (.base (hP.upX hD hX hmono hlay hbH hv))
    | reserve ha hC hP _ _ =>
      exact .step (hC.upX hD hX hmono hlay hbH hv) (Share.duesUnder_here (ha v hv hda)) (.base (hP.upX hD hX hmono hlay hbH hv))
  | hereTop hda hnσ =>
    cases h with
    | base g => exact hB g (.hereTop hda hnσ)
    | eq => exact hE (.hereTop hda hnσ)
    | edit => simp at hnσ
    | @reserve _ _ _ _ _ _ _ σ' ha hC _ _ _ hn =>
      have hn' : σ'.isNone = false := by
        cases e : σ'.isNone
        · rfl
        · rw [hn e] at hnσ; cases hnσ
      refine .step (hC.upX hD hX hmono hlay hbH hv) (Share.duesUnder_hereTop (ha v hv hda) hn') (.base ?_)
      rw [hC.layout_eq (hlay w)]; exact .single (.inr (le_refl _ _))
  | content hd ih =>
    cases h with
    | base g => exact hB g (.content hd)
    | eq => exact hE (.content hd)
    | edit _ hC _ => exact (ih hC).mono fun _ h => Share.duesUnder_content h
    | reserve _ hC _ _ _ => exact (ih hC).mono fun _ h => Share.duesUnder_content h
  | ex hd _ =>
    cases h with
    | base g => exact hB g (.ex hd)
    | eq => exact hE (.ex hd)
  | @nom _ _ _ _ alt γs _ _ _ _ ha hj hd ih =>
    cases h with
    | base g => exact hB g (.nom ha hj hd)
    | eq => exact hE (.nom ha hj hd)
    | nil h₁ _ => rw [h₁] at ha; cases ha
    | nomV hU hc hc' hlα hlσ hα hf hb hp hp' hFf hFb =>
      rw [unfoldEx_adt hU] at ha
      obtain ⟨k, hk⟩ := List.mem_iff_getElem?.1 ha
      obtain ⟨alt', hk', etag, hm, hfa⟩ :=
        forall₂_getElem? (fieldsVEx hD hU hc hc' hlα hlσ hα hf hb hp hp' hFf hFb) hk
      obtain ⟨σ', hσ', hc⟩ := forall₂_getElem? (hfa γs) hj
      exact (ih hc).mono fun _ h => by
        rw [etag]
        exact Share.duesUnder_nom (by rw [unfoldEx_adt hU]; exact List.mem_of_getElem? hk') hσ' h
    | nomT hU hsil hhol hc hc' hlα hlσ hα hf hb hp hp' hFf hFb =>
      rw [unfoldEx_adt hU] at ha
      obtain ⟨k, hk⟩ := List.mem_iff_getElem?.1 ha
      obtain ⟨alt', hk', etag, hm, hfa⟩ :=
        forall₂_getElem? (fieldsTEx hD hsil hhol hU hc hc' hlα hlσ hα hf hb hp hp' hFf hFb) hk
      obtain ⟨σ', hσ', hc⟩ := forall₂_getElem? (hfa γs) hj
      exact (ih hc).mono fun _ h => by
        rw [etag]
        exact Share.duesUnder_nom (by rw [unfoldEx_adt hU]; exact List.mem_of_getElem? hk') hσ' h

end Steps

end BorrowCheck.BL.Sound
