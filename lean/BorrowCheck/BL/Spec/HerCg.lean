module

public import BorrowCheck.BL.Spec.StepNom
public import BorrowCheck.BL.Spec.PayCg
public import BorrowCheck.BL.Spec.HerLaws

@[expose] public section

set_option linter.unusedSectionVars false
set_option linter.concreteInstances false

/-! The declared types at the owner's order `LeHf` (`hereditary-order-on-paper.md` §4.3, `frozen-mode-attack.md` F4):
    `Cg D LeHf` and `Cg D LeHf ∪ LeF LeHf` are a post-fixed pair of the owner's and the frozen step. -/

namespace BorrowCheck.BL.Sound

open BorrowCheck.BC BorrowCheck.BL.FromBC Share
open Worlds (dead)

variable {A W : Type} [Worlds W A] [Adts]

section Heads
variable {Q X Y : Rel W A BCLeaf Shape} {v : W}

theorem matchRf_hollow {x y : Sh A} (hl : x.layout = y.layout) (hy : y.hollow (dead v)) :
    (x.hdR (dead v)).MatchRfQ Q X Y v (y.hdR (dead v)) :=
  .inl ⟨by rw [Share.hollow_hdR]; exact hy, by rw [Share.layout_hdR, Share.layout_hdR]; exact hl⟩

theorem matchRf_absurd {h : Head A BCLeaf Shape} {L : Layout Shape} (hl : h.layout = L) :
    (Head.absurd L).MatchRfQ Q X Y v h := .inr (Head.matchSf_absurd_left.2 hl)

theorem alts_matchRf {b : Shape} {alts alts' : List (Nat × List (Sh A))}
    (h : List.Forall₂ (fun a a' => a.1 = a'.1 ∧ List.Forall₂ (Y v) a.2 a'.2) alts alts') :
    ((Share.variant b alts).hdR (dead v)).MatchRfQ Q X Y v ((Share.variant b alts').hdR (dead v)) := by
  rcases alts with _ | ⟨x, xs⟩ <;> rcases alts' with _ | ⟨y, ys⟩
  · exact matchRf_absurd rfl
  · cases h
  · cases h
  · exact .inr ⟨rfl, fun a ha => forall₂_exists_of_mem h ha⟩

private theorem allZero_eq_of_forall₂' {nalts nalts' : List (NomAlt A BCLeaf Shape)}
    (h : List.Forall₂ (fun alt alt' => alt.tag = alt'.tag ∧ ∃ hm : alt.exCount = alt'.exCount,
      ∀ γs : Fin alt.exCount → A, List.Forall₂ (Y v) (alt.inst γs) (alt'.inst (hm ▸ γs))) nalts nalts') :
    NomAlt.allZero nalts = NomAlt.allZero nalts' := by
  induction h with
  | nil => rfl
  | cons hr _ ih =>
    obtain ⟨_, hm, _⟩ := hr
    simp only [NomAlt.allZero, List.all_cons, hm]
    exact congrArg _ ih

theorem nomAlts_matchRf {b : Shape} {nalts nalts' : List (NomAlt A BCLeaf Shape)}
    (h : List.Forall₂ (fun alt alt' => alt.tag = alt'.tag ∧ ∃ hm : alt.exCount = alt'.exCount,
      ∀ γs : Fin alt.exCount → A, List.Forall₂ (Y v) (alt.inst γs) (alt'.inst (hm ▸ γs))) nalts nalts') :
    (Head.ofNomAlts b nalts).MatchRfQ Q X Y v (Head.ofNomAlts b nalts') := by
  have hz := allZero_eq_of_forall₂' h
  rcases nalts with _ | ⟨x, xs⟩ <;> rcases nalts' with _ | ⟨y, ys⟩
  · exact matchRf_absurd rfl
  · cases h
  · cases h
  · simp only [Head.ofNomAlts, hz]
    split_ifs with h0
    · refine .inr ⟨rfl, fun a ha => ?_⟩
      obtain ⟨alt, halt, ha0, rfl⟩ := NomAlt.mem_toPlain_iff.1 ha
      obtain ⟨alt', halt', etag, hm, hf⟩ := forall₂_exists_of_mem h halt
      have ha0' : alt'.exCount = 0 := hm.symm.trans ha0
      have hinst := hf (fun i => (ha0 ▸ i).elim0)
      rw [NomAlt.inst_zero ha0'] at hinst
      exact ⟨(alt'.tag, alt'.inst0 ha0'), NomAlt.mem_toPlain_iff.2 ⟨alt', halt', ha0', rfl⟩, etag, hinst⟩
    · exact .inr ⟨rfl, fun alt halt => forall₂_exists_of_mem h halt⟩

end Heads

theorem silB_leHf : SilB (W := W) (A := A) LeHf :=
  fun _ _ _ g _ hu hs => silent_of_leHf (leHf_mono g hu) hs

theorem holB_leHf : HolB (W := W) (A := A) LeHf :=
  fun _ _ _ g _ hu hs => hollow_of_leHf (leHf_mono g hu) hs

section Steps
variable {D : DeclCtx} [AdtsDecls D] (hD : D.WellFormed)
include hD

/-- The frozen step of `Cg D LeHf`: at every later world the reader's heads match in the frozen clauses, owner's
    components in `Cg D LeHf`, frozen components in `Cg D LeHf` or in `LeF LeHf`. -/
theorem Cg.stepF {w : W} {x y : Sh A} (h : Cg D LeHf w x y) :
    ∀ v, w ≤ v → (x.hdR (dead v)).MatchRf (Cg D LeHf) (fun u x y => Cg D LeHf u x y ∨ LeF LeHf u x y) v
      (y.hdR (dead v)) := by
  have F : ∀ {v : W} {x y : Sh A}, w ≤ v → Cg D LeHf w x y → Cg D LeHf v x y :=
    fun hv h => h.future (fun _ _ g => leHf_mono g hv) hv
  have L : ∀ {x y : Sh A}, Cg D LeHf w x y → x.layout = y.layout :=
    fun h => h.layout_eq fun _ _ g => layout_eq_of_leHf g
  induction h with
  | base h =>
    exact fun v hv => Head.matchRf_mono (fun _ _ _ g => .base g) (fun _ _ _ g => .inr g)
      ((leHf_iff.1 h).1 v hv).2
  | eq => exact fun v _ => Head.matchRf_refl (Share.hdR_ne_show _ _) (fun _ _ => .inl .eq) (fun _ _ _ => .eq)
  | tuple hlen hc _ => exact fun v hv => .inr (forall₂_of_getElem hlen fun i h₁ h₂ => .inl (F hv (hc i h₁ h₂)))
  | con hlen hc _ =>
    exact fun v hv => alts_matchRf (.cons ⟨rfl, forall₂_of_getElem hlen fun i h₁ h₂ => .inl (F hv (hc i h₁ h₂))⟩ .nil)
  | ptr hc hpin _ => exact fun v hv => .inr ⟨rfl, .inl hpin, .inl (.inl (F hv hc))⟩
  | @loan a a' σ σ' ha hc ih =>
    intro v hv
    by_cases hd' : dead v a' = true
    · have hd := ha v hv hd'
      rw [Share.hdR_life (by simp), Share.hdR_life (by simp), ite_eq_left hd, ite_eq_left hd']
      exact ih v hv
    · exact matchRf_hollow (by simpa using L hc) (by simp [Share.hollow, hd'])
  | «show» ha hc ih => intro v hv; rw [Share.hdR_show, Share.hdR_show]; exact ih v hv
  | @edit a a' C C' P P' L₀ ha hC hP =>
    intro v hv
    by_cases hd : dead v a = true
    · exact matchRf_hollow rfl (by simp [Share.hollow, ha v hv hd])
    · by_cases hd' : dead v a' = true
      · exact matchRf_hollow rfl (by simp [Share.hollow, hd'])
      · rw [Share.hdR_life (by simp), Share.hdR_life (by simp), ite_eq_right hd, ite_eq_right hd']
        simp only [Access.headR, Share.hollow, ↓reduceIte]
        exact .inr ⟨rfl, .inl (F hv hC), (L hP).symm, .inl .eq, fun u hu h => ha u (hv.trans hu) h,
          F hv hP, fun u hu _ => F (hv.trans hu) hC, fun u hu π k C P hm => by simp at hm⟩
  | @reserve a a' C C' P P' σ σ' ha hC hP hσ hsil _ _ _ ihσ =>
    intro v hv
    by_cases hd : dead v a = true
    · rw [Share.hdR_life (by simp), Share.hdR_life (by simp), ite_eq_left hd, ite_eq_left (ha v hv hd)]
      exact ihσ v hv
    · by_cases hs : σ.hollow (dead v) = true
      · have hs' := hσ.hollow holB_leHf v hv hs
        by_cases hd' : dead v a' = true
        · exact matchRf_hollow (by simpa using L hσ) (by simp [Share.hollow, hd', hs'])
        rw [Share.hdR_life (by simp), Share.hdR_life (by simp), ite_eq_right hd, ite_eq_right hd']
        simp only [Access.headR, ite_eq_left hs, ite_eq_left hs']
        exact .inr ⟨L hσ, .inl (F hv hC), (L hP).symm, .inl (F hv hσ), fun u hu h => ha u (hv.trans hu) h,
          F hv hP, fun u hu _ => F (hv.trans hu) hC, fun u hu π k C P hm =>
            Cg.paysB (bs := LeHf) hD (fun _ _ _ _ hv g => leHf_mono g hv) (fun _ _ _ g => layout_eq_of_leHf g)
              (fun _ _ _ g => (leHf_iff.1 g).2) hσ (hv.trans hu) hm⟩
      · have e : (Share.life (.edit C P) a σ).hdR (dead v) = .absurd σ.layout := by
          rw [Share.hdR_life (by simp), ite_eq_right hd]; simp [hs]
        rw [e]
        exact matchRf_absurd (by rw [Share.layout_hdR]; simpa using (L hσ).symm)
  | @read a a' T T' L₀ ha hT =>
    intro v hv
    by_cases hd : dead v a = true
    · exact matchRf_hollow rfl (by simp [Share.hollow, ha v hv hd])
    · by_cases hd' : dead v a' = true
      · exact matchRf_hollow rfl (by simp [Share.hollow, hd'])
      · rw [Share.hdR_life (by simp), Share.hdR_life (by simp), ite_eq_right hd, ite_eq_right hd']
        exact .inr ⟨rfl, leR_mono (Cg.leR hD (fun _ _ _ g => leHf_leR g) (fun _ _ _ _ hv g => leHf_mono g hv) hT) hv⟩
  | nil h₁ h₂ =>
    intro v hv
    simp only [Share.hdR, h₁, h₂, Head.ofNomAlts]
    exact matchRf_absurd rfl
  | nomV hU hc hc' hlα hlσ hα hf hb hp hp' hFf hFb =>
    intro v hv
    simp only [Share.hdR, unfoldEx_adt hU]
    exact nomAlts_matchRf ((fieldsVEx hD hU hc hc' hlα hlσ hα hf hb hp hp' hFf hFb).imp fun _ _ h =>
      ⟨h.1, h.2.imp fun hm f γs => (f γs).imp fun _ _ g => .inl (F hv g)⟩)
  | nomT hU hsil hhol hc hc' hlα hlσ hα hf hb hp hp' hFf hFb =>
    intro v hv
    simp only [Share.hdR, unfoldEx_adt hU]
    exact nomAlts_matchRf ((fieldsTEx hD hsil hhol hU hc hc' hlα hlσ hα hf hb hp hp' hFf hFb).imp fun _ _ h =>
      ⟨h.1, h.2.imp fun hm f γs => (f γs).imp fun _ _ g => .inl (F hv g)⟩)

/-- The owner's step of `Cg D LeHf`, its frozen conjunct into `Cg D LeHf ∪ LeF LeHf`. -/
theorem cg_leHf_post {w : W} {x y : Sh A} (h : Cg D LeHf w x y) :
    StepHY (Cg D LeHf) (fun u x y => Cg D LeHf u x y ∨ LeF LeHf u x y) w x y := by
  have hmono : ∀ (w v : W) (x y : Sh A), w ≤ v → LeHf w x y → LeHf v x y := fun _ _ _ _ hv g => leHf_mono g hv
  have hlay : ∀ (w : W) (x y : Sh A), LeHf w x y → x.layout = y.layout := fun _ _ _ g => layout_eq_of_leHf g
  have hbH : ∀ (w : W) (x y : Sh A), LeHf w x y → HeadStep (Cg D LeHf) w x y := fun _ _ _ g v hv =>
    ⟨Head.match_mono (fun _ _ _ g => .base g) ((leHf_iff.1 g).1 v hv).1, leR_iff.1 (leHf_leR g) v hv⟩
  exact ⟨fun v hv => ⟨h.matchY hD (fun _ _ _ g => g) (fun _ _ => .eq) hmono hlay hbH v hv, h.stepF hD v hv⟩,
    fun v hv π k C P hm => h.paysB hD hmono hlay (fun _ _ _ g => (leHf_iff.1 g).2) hv hm⟩

/-- **The owner's order of `Cg`** at `LeHf`: by the simultaneous coinduction. -/
theorem cg_leHf {w : W} {x y : Sh A} (h : Cg D LeHf w x y) : w ⊩ x ≤ₕ y :=
  (leHf_coind₂ (X := Cg D LeHf) (Y := fun u x y => Cg D LeHf u x y ∨ LeF LeHf u x y)
    (fun _ _ _ g => cg_leHf_post hD g)
    (fun _ _ _ g => g.elim (fun g => g.stepF hD)
      (fun g v hv => Head.matchRf_mono (fun _ _ _ g => .base g) (fun _ _ _ g => .inr g) (leF_iff.1 g v hv)))).1
    w x y h

end Steps

section Nominal
variable {D : DeclCtx} [AdtsDecls D] (hD : D.WellFormed)
include hD

variable {U : String} {U_d : TypeDecl} {ss : List Shape} {a₀ : A} {as as' : List A} {σs σs' : List (Sh A)} {w : W}

/-- The `LeHf` twin of `nom_le_nom_equiv`. -/
theorem nom_leHf_nom_equiv {kc kc' : BCLeaf} (hU : D.HasTypeDecl U U_d) (hc : declCodeLen kc.argSks ≤ as.length)
    (hc' : declCodeLen kc'.argSks ≤ as'.length) (hlα : (declLfts kc.argSks as).length = (declLfts kc'.argSks as').length)
    (hlσ : σs.length = σs'.length)
    (hα : ∀ i (h₁ : i < (declLfts kc.argSks as).length) (h₂ : i < (declLfts kc'.argSks as').length) u, w ≤ u →
      (dead u (declLfts kc.argSks as)[i] ↔ dead u (declLfts kc'.argSks as')[i]))
    (hf : ∀ j (h₁ : j < σs.length) (h₂ : j < σs'.length), w ⊩ σs[j] ≤ₕ σs'[j])
    (hb : ∀ j (h₁ : j < σs.length) (h₂ : j < σs'.length), w ⊩ σs'[j] ≤ₕ σs[j])
    (hp : ∀ σ ∈ σs, σ.pinOf = Option.none) (hp' : ∀ σ ∈ σs', σ.pinOf = Option.none)
    (hFf : ∀ (q : Variance) (F : Ty), WfDeclTy D q U_d F → (∃ n C τs τ, F = .fnPtr n C τs τ) →
      w ⊩ (shareR (declLft U_d a₀ (declLfts kc.argSks as)) (declShp U_d ss) (declCk U_d kc.argSks) (declCa U_d kc.argSks as) (declTy U_d ss σs) (fun _ _ => default) F) ≤ₕ (shareR (declLft U_d a₀ (declLfts kc'.argSks as')) (declShp U_d ss) (declCk U_d kc'.argSks) (declCa U_d kc'.argSks as') (declTy U_d ss σs') (fun _ _ => default) F))
    (hFb : ∀ (q : Variance) (F : Ty), WfDeclTy D q U_d F → (∃ n C τs τ, F = .fnPtr n C τs τ) →
      w ⊩ (shareR (declLft U_d a₀ (declLfts kc'.argSks as')) (declShp U_d ss) (declCk U_d kc'.argSks) (declCa U_d kc'.argSks as') (declTy U_d ss σs') (fun _ _ => default) F) ≤ₕ (shareR (declLft U_d a₀ (declLfts kc.argSks as)) (declShp U_d ss) (declCk U_d kc.argSks) (declCa U_d kc.argSks as) (declTy U_d ss σs) (fun _ _ => default) F)) :
    w ⊩ .nom (.adt U ss) kc (a₀ :: as) σs ≤ₕ .nom (.adt U ss) kc' (a₀ :: as') σs' :=
  cg_leHf hD (.nomT hU silB_leHf holB_leHf hc hc' hlα hlσ (fun i h₁ h₂ _ => hα i h₁ h₂)
    (fun j h₁ h₂ => .base (hf j h₁ h₂)) (fun j h₁ h₂ => .base (hb j h₁ h₂)) hp hp'
    (fun q F hF hfn => .base (hFf q F hF hfn)) (fun q F hF hfn => .base (hFb q F hF hfn)))

end Nominal

end BorrowCheck.BL.Sound
