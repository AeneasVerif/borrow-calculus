module

public import BorrowCheck.BL.Spec.HerBuild
public import BorrowCheck.BL.Spec.InvertLe

@[expose] public section

/-! The inversions of `LeHf` at each head (`hereditary-order-on-paper.md` §2.5, `frozen-mode-on-paper.md` §2.5)
and the way back (§2.6). -/

namespace BorrowCheck.BL

variable {W : Type*} {A : Type} {K B : Type*} [Worlds W A] [Leaf K B] [LeafLe W K]

open Worlds (dead dead_mono)

omit [LeafLe W K] in
theorem PayCl.variant {X : Rel W A K B} {w : W} {t t' : B} {alts alts' : List (Nat × List (Share A K B))}
    (h : ∀ a ∈ alts, ∃ a' ∈ alts', a.1 = a'.1 ∧ List.Forall₂ (PayCl X w) a.2 a'.2) :
    PayCl X w (.variant t alts) (.variant t' alts') := by
  intro v hv π k C P hm
  cases hm with
  | variant ha hj hm =>
    obtain ⟨⟨n', τs⟩, ha', e, hf⟩ := h _ ha
    simp only at e; subst e
    obtain ⟨τ, hτ, gl⟩ := forall₂_getElem? hf hj
    rcases gl v hv _ k C P hm with h | ⟨C', P', hm', h1, h2⟩
    · exact .inl h
    · exact .inr ⟨C', P', .variant ha' hτ hm', h1, h2⟩

section Invert
variable {w : W} {σ σ' τ T C C' P P' : Share A K B} {σs τs : List (Share A K B)} {a a' b b' : A} {t t' : B}
  {L L' : Layout B} {X : Rel W A K B}

theorem leHf_variant {alts alts' : List (Nat × List (Share A K B))}
    (h : ∀ a ∈ alts, ∃ a' ∈ alts', a.1 = a'.1 ∧ List.Forall₂ (LeHf w) a.2 a'.2) :
    w ⊩ .variant t alts ≤ₕ .variant t alts' := by
  refine leHf_iff.2 ⟨fun v hv => ?_, PayCl.variant fun a ha => (h a ha).imp fun _ g =>
    ⟨g.1, g.2.1, g.2.2.imp fun _ _ g => (leHf_iff.1 g).2⟩⟩
  cases alts with
  | nil =>
    exact ⟨by rw [Share.hd_variant_nil, Head.absurd_match, Share.layout_hd]; rfl,
      .inr (Head.matchSf_absurd_left.2 (by rw [Share.layout_hdR]; rfl))⟩
  | cons x xs =>
    obtain ⟨a', ha', -⟩ := h x List.mem_cons_self
    have hne := List.ne_nil_of_mem ha'
    rw [Share.hd_variant_cons, Share.hd_variant hne, Share.hdR_variant (List.cons_ne_nil _ _),
      Share.hdR_variant hne]
    exact ⟨(Head.match_variant' rfl).2 ⟨_, rfl, fun a ha => (h a ha).imp fun _ g =>
        ⟨g.1, g.2.1, g.2.2.imp fun _ _ g => leHf_mono g hv⟩⟩,
      .inr ⟨rfl, fun a ha => (h a ha).imp fun _ g => ⟨g.1, g.2.1, g.2.2.imp fun _ _ g => leHf_leF (leHf_mono g hv)⟩⟩⟩

theorem leHf_tuple_iff : w ⊩ .tuple σs ≤ₕ .tuple τs ↔ List.Forall₂ (LeHf w) σs τs :=
  ⟨leHf_tuple_tuple, leHf_tuple⟩

theorem leHf_variant_iff {alts alts' : List (Nat × List (Share A K B))} :
    w ⊩ .variant t alts ≤ₕ .variant t' alts' ↔
      t = t' ∧ ∀ a ∈ alts, ∃ a' ∈ alts', a.1 = a'.1 ∧ List.Forall₂ (LeHf w) a.2 a'.2 := by
  refine ⟨fun h => ?_, fun ⟨e, h⟩ => e ▸ leHf_variant h⟩
  have m := ((leHf_iff.1 h).1 w le_rfl).1
  cases alts with
  | nil =>
    rw [Share.hd_variant_nil, Head.absurd_match, Share.layout_hd] at m
    simp only [Share.layout_variant, Layout.base.injEq] at m
    exact ⟨m.symm, by simp⟩
  | cons x xs =>
    rw [Share.hd_variant_cons] at m
    cases alts' with
    | nil => rw [Share.hd_variant_nil, Head.match_absurd] at m; cases m
    | cons y ys =>
      rw [Share.hd_variant_cons] at m
      obtain ⟨_, e, h⟩ := (Head.match_variant' rfl).1 m
      cases e; exact ⟨rfl, h⟩

/-- A constructor against a variant: SOME alternative of its tag on the right, with no condition on the tags. -/
theorem con_leHf_variant_iff {n : Nat} {alts : List (Nat × List (Share A K B))} :
    w ⊩ .con t n σs ≤ₕ .variant t' alts ↔ t = t' ∧ ∃ τs, (n, τs) ∈ alts ∧ List.Forall₂ (LeHf w) σs τs := by
  rw [leHf_variant_iff]
  simp only [List.mem_singleton, forall_eq]
  exact and_congr_right fun _ => ⟨fun ⟨a', ha', e, h⟩ => ⟨a'.2, by rw [show n = a'.1 from e]; exact ha', h⟩,
    fun ⟨τs, hτ, h⟩ => ⟨_, hτ, rfl, h⟩⟩

theorem leHf_ptr_inv (h : w ⊩ .ptr t σ ≤ₕ .ptr t' τ) :
    t = t' ∧ (τ.pinOf = Option.none ∨ σ.pinOf = τ.pinOf) ∧
      (w ⊩ σ ≤ₕ τ ∨ (Leaf.isRef (K := K) t' = true ∧ τ.silent (dead w) ∧ σ.layout = τ.layout)) :=
  ((leHf_iff.1 h).1 w le_rfl).1

/-- An owner against an owner, both alive, the witness's continuation silent: content, promise and continuation
    in the relation. -/
theorem leHf_edit_inv (ha : dead w a = false) (hσ : σ.silent (dead w) = true) (ha' : dead w a' = false)
    (h : w ⊩ .life (.edit C P) a σ ≤ₕ .life (.edit C' P') a' σ') :
    w ⊩ C ≤ₕ C' ∧ w ⊩ P' ≤ₕ P ∧ w ⊩ σ ≤ₕ σ' ∧ ∀ u, w ≤ u → dead u a → dead u a' := by
  have m := ((leHf_iff.1 h).1 w le_rfl).1
  rw [Share.hd_alive ha, Share.hd_alive ha'] at m
  by_cases hs' : σ'.silent (dead w) = true
  · simp only [Access.head, hσ, hs', ↓reduceIte] at m
    obtain ⟨-, h1, h2, h3, h4⟩ := m
    exact ⟨h1, h2, h3, h4⟩
  · simp only [Access.head, hσ, hs', ↓reduceIte, Bool.false_eq_true, Head.match_absurd] at m
    cases m

theorem leHf_key_inv (ha : dead w a = false) (ha' : dead w a' = false)
    (h : w ⊩ .life (.edit C P) a (.none L) ≤ₕ .life (.edit C' P') a' (.none L')) :
    w ⊩ C ≤ₕ C' ∧ w ⊩ P' ≤ₕ P ∧ w ⊩ (.none L : Share A K B) ≤ₕ .none L' ∧ ∀ u, w ≤ u → dead u a → dead u a' :=
  leHf_edit_inv ha rfl ha' h

/-- The twin of `whnf_le_edit`: the fourth component is now in the relation. -/
theorem whnf_leHf_edit (h : w ⊩ σ ≤ₕ .life (.edit C P) a (.none L)) (ha : dead w a = false)
    (hw : σ.Whnf (dead w)) :
    σ.Void ∨ ∃ C' P' a' σ₁, σ = .life (.edit C' P') a' σ₁ ∧ σ₁.layout = L ∧ dead w a' = false ∧
      w ⊩ C' ≤ₕ C ∧ w ⊩ P ≤ₕ P' ∧ (∀ u, w ≤ u → dead u a' → dead u a) ∧ w ⊩ σ₁ ≤ₕ .none L := by
  obtain ⟨σ', hu, hsf⟩ := σ.unwraps_surface (d := dead w)
  have m := ((leHf_iff.1 h).1 w le_rfl).1
  rw [hu.hd_eq, Share.hd_alive ha] at m
  simp only [Access.head, Share.silent, ↓reduceIte] at m
  rcases Head.match_edit.1 m with ⟨C', P', a', σ₁, e, h₁, h₂, h₃, h₄⟩ | ⟨L₀, e, rfl⟩
  · obtain ⟨rfl, ha', -⟩ := Share.surface_edit hsf e
    obtain ⟨e, -⟩ := hw.unwraps hu (by
      rw [Share.hd_alive ha']; simp only [Access.head]; split <;> rfl)
    subst e
    exact .inr ⟨C', P', a', σ₁, rfl, layout_eq_of_leHf h₃, ha', h₁, h₂, h₄, h₃⟩
  · obtain ⟨rfl, hs⟩ := hw.unwraps hu (by rw [e]; rfl)
    exact .inl (Share.void_of_absurd hs hw.2 e)

/-! ### The link: two facing keys in the frozen relation -/

theorem leF_edit_link (ha' : dead w a' = false)
    (h : LeF X w (.life (.edit C P) a (.none L)) (.life (.edit C' P') a' (.none L'))) :
    dead w a = false ∧ LeF X w C C' ∧ X w P' P ∧ (∀ u, w ≤ u → dead u a → X u C C') ∧
      ∀ u, w ≤ u → dead u a → dead u a' := by
  have m := leF_iff.1 h w le_rfl
  rw [Share.hdR_life (by simp), Share.hdR_life (by simp)] at m
  simp only [ha', Bool.false_eq_true, ↓reduceIte, Access.headR, Share.hollow] at m
  cases ha : dead w a
  · simp only [ha, Bool.false_eq_true, ↓reduceIte] at m
    rcases m with ⟨hh, -⟩ | ⟨-, hC, -, -, hd, hP, hk, -⟩
    · simp [Head.hollow] at hh
    · exact ⟨rfl, hC, hP, hk, hd⟩
  · simp only [ha, ↓reduceIte] at m
    rcases m with ⟨hh, -⟩ | m
    · simp [Head.hollow] at hh
    · simp [Share.hdR, Head.MatchSf, Head.MatchSfQ] at m

end Invert

/-! ### The way back -/

end BorrowCheck.BL
