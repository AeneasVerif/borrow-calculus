module

public import BorrowCheck.BL.Spec.Her
public import BorrowCheck.BL.Spec.Congr
public import BorrowCheck.BL.Spec.ShareDeath

@[expose] public section

set_option linter.concreteInstances false

/-! The owner's order `LeHf` and its frozen companion `LeF LeHf` under a renaming of atoms (L9). -/

namespace BorrowCheck.BL

universe u x w

section Rename

variable {W : Type u} {A : Type} {K : Type x} {B : Type w} [Worlds W A] [Leaf K B] [LeafLe W K]
  {A₀ : Type}

open Worlds (dead)

omit [LeafLe W K] in
private theorem Share.dueP_map_transfer {v : W} {x : Share A K B} {y} (h : x.DueP (dead v) y) :
    ∀ {A₁ : Type} (f₁ f₂ : A₁ → A) (σ : Share A₁ K B),
      (∀ u, v ≤ u → ∀ a, dead u (f₁ a) = dead u (f₂ a)) → x = σ.map f₁ →
      ∃ (B₁ : Type) (h₁ h₂ : B₁ → A) (C₀ P₀ : Share B₁ K B),
        (∀ u, v ≤ u → ∀ a, dead u (h₁ a) = dead u (h₂ a)) ∧
        y.2.2 = (C₀.map h₁, P₀.map h₁) ∧
        (σ.map f₂).DueP (dead v) (y.1, y.2.1, (C₀.map h₂, P₀.map h₂)) := by
  induction h with
  | tuple hi _ ih =>
    intro A₁ f₁ f₂ σ hf e
    cases σ with
    | tuple σs =>
      simp only [Share.map, Share.tuple.injEq, Share.maps_eq] at e
      subst e
      rw [List.getElem?_map, Option.map_eq_some_iff] at hi
      obtain ⟨τ, hτ, rfl⟩ := hi
      obtain ⟨B₁, h₁, h₂, C₀, P₀, hh, eo, hd⟩ := ih f₁ f₂ τ hf rfl
      refine ⟨B₁, h₁, h₂, C₀, P₀, hh, eo, ?_⟩
      simp only [Share.map_tuple]
      exact .tuple (by rw [List.getElem?_map, hτ]; rfl) hd
    | _ => simp [Share.map] at e
  | variant ha hj _ ih =>
    intro A₁ f₁ f₂ σ hf e
    cases σ with
    | variant b alts =>
      simp only [Share.map, Share.variant.injEq, Share.mapAlts_eq] at e
      obtain ⟨rfl, rfl⟩ := e
      obtain ⟨⟨n', τs⟩, ha', e⟩ := List.mem_map.1 ha
      simp only [Prod.mk.injEq] at e; obtain ⟨rfl, rfl⟩ := e
      rw [List.getElem?_map, Option.map_eq_some_iff] at hj
      obtain ⟨τ, hτ, rfl⟩ := hj
      obtain ⟨B₁, h₁, h₂, C₀, P₀, hh, eo, hd⟩ := ih f₁ f₂ τ hf rfl
      refine ⟨B₁, h₁, h₂, C₀, P₀, hh, eo, ?_⟩
      simp only [Share.map_variant]
      exact .variant (List.mem_map_of_mem (f := fun a => (a.1, a.2.map (Share.map f₂))) ha')
        (by rw [List.getElem?_map, hτ]; rfl) hd
    | _ => simp [Share.map] at e
  | ptr _ ih =>
    intro A₁ f₁ f₂ σ hf e
    cases σ with
    | ptr b τ =>
      simp only [Share.map, Share.ptr.injEq] at e
      obtain ⟨rfl, rfl⟩ := e
      obtain ⟨B₁, h₁, h₂, C₀, P₀, hh, eo, hd⟩ := ih f₁ f₂ τ hf rfl
      exact ⟨B₁, h₁, h₂, C₀, P₀, hh, eo, .ptr hd⟩
    | _ => simp [Share.map] at e
  | pin _ ih =>
    intro A₁ f₁ f₂ σ hf e
    cases σ with
    | pin y τ =>
      simp only [Share.map, Share.pin.injEq] at e
      obtain ⟨rfl, rfl⟩ := e
      obtain ⟨B₁, h₁, h₂, C₀, P₀, hh, eo, hd⟩ := ih f₁ f₂ τ hf rfl
      exact ⟨B₁, h₁, h₂, C₀, P₀, hh, eo, .pin hd⟩
    | _ => simp [Share.map] at e
  | cont _ ih =>
    intro A₁ f₁ f₂ σ hf e
    cases σ with
    | life π a τ =>
      simp only [Share.map, Share.life.injEq] at e
      obtain ⟨rfl, rfl, rfl⟩ := e
      obtain ⟨B₁, h₁, h₂, C₀, P₀, hh, eo, hd⟩ := ih f₁ f₂ τ hf rfl
      exact ⟨B₁, h₁, h₂, C₀, P₀, hh, eo, .cont hd⟩
    | _ => simp [Share.map] at e
  | here hd =>
    intro A₁ f₁ f₂ σ hf e
    cases σ with
    | life π a τ =>
      cases π with
      | edit C P =>
        simp only [Share.map, Access.map, Share.life.injEq, Access.edit.injEq] at e
        obtain ⟨⟨rfl, rfl⟩, rfl, rfl⟩ := e
        exact ⟨A₁, f₁, f₂, C, P, hf, rfl, .here (by rw [← hf v le_rfl a]; exact hd)⟩
      | _ => simp [Share.map, Access.map] at e
    | _ => simp [Share.map] at e
  | hereTop hd hn =>
    intro A₁ f₁ f₂ σ hf e
    cases σ with
    | life π a τ =>
      cases π with
      | edit C P =>
        simp only [Share.map, Access.map, Share.life.injEq, Access.edit.injEq] at e
        obtain ⟨⟨rfl, rfl⟩, rfl, rfl⟩ := e
        have hn' : (τ.map f₂).isNone = false := by
          rw [Share.isNone_map]; rw [Share.isNone_map] at hn; exact hn
        have hlay : (C.map f₂).layout = C.layout := Share.layout_map C
        refine ⟨A₁, f₁, f₂, C, .none C.layout, hf, by simp [Share.layout_map], ?_⟩
        simpa [Share.map_none, hlay] using
          Share.DueP.hereTop (C := C.map f₂) (P := P.map f₂) (d := dead v) (a := f₂ a) (σ := τ.map f₂)
            (by rw [← hf v le_rfl a]; exact hd) hn'
      | _ => simp [Share.map, Access.map] at e
    | _ => simp [Share.map] at e
  | content _ ih =>
    intro A₁ f₁ f₂ σ hf e
    cases σ with
    | life π a τ =>
      cases π with
      | edit C P =>
        simp only [Share.map, Access.map, Share.life.injEq, Access.edit.injEq] at e
        obtain ⟨⟨rfl, rfl⟩, rfl, rfl⟩ := e
        obtain ⟨B₁, h₁, h₂, C₀, P₀, hh, eo, hd⟩ := ih f₁ f₂ C hf rfl
        exact ⟨B₁, h₁, h₂, C₀, P₀, hh, eo, .content hd⟩
      | _ => simp [Share.map, Access.map] at e
    | _ => simp [Share.map] at e
  | ex _ ih =>
    intro A₁ f₁ f₂ σ hf e
    cases σ with
    | ex as₀ τ =>
      simp only [Share.map, Share.ex.injEq] at e
      obtain ⟨rfl, rfl⟩ := e
      obtain ⟨B₁, h₁, h₂, C₀, P₀, hh, eo, hd⟩ := ih f₁ f₂ τ hf rfl
      have hall : (as₀.map f₁).all (fun a => !dead v a) = (as₀.map f₂).all (fun a => !dead v a) :=
        (AtomsEq.map hf as₀).all_dead_eq le_rfl
      refine ⟨B₁, h₁, h₂, C₀, P₀, hh, eo, ?_⟩
      simp only [Share.map_ex, hall]
      exact .ex hd
    | _ => simp [Share.map] at e
  | @nom0 b' kc' as' ts' alt' j' τ' π' k' o' ha h0 hj _ ih =>
    intro A₁ f₁ f₂ σ hf e
    cases σ with
    | nom b kc as ts =>
      simp only [Share.map, Share.nom.injEq, Share.maps_eq] at e
      obtain ⟨rfl, rfl, rfl, rfl⟩ := e
      rw [Leaf.unfoldEx_map] at ha
      obtain ⟨alt, halt, rfl⟩ := List.mem_map.1 ha
      rw [NomAlt.inst0_map, List.getElem?_map, Option.map_eq_some_iff] at hj
      obtain ⟨φ, hφ, rfl⟩ := hj
      obtain ⟨B₁, h₁, h₂, C₀, P₀, hh, eo, hd⟩ := ih f₁ f₂ φ hf rfl
      refine ⟨B₁, h₁, h₂, C₀, P₀, hh, eo, ?_⟩
      simp only [Share.map_nom]
      refine .nom0 (alt := alt.map f₂) ?_ h0 ?_ hd
      · rw [Leaf.unfoldEx_map]; exact List.mem_map_of_mem halt
      · rw [NomAlt.inst0_map, List.getElem?_map, hφ]; rfl
    | _ => simp [Share.map] at e
  | @nomEx b' kc' as' ts' alt' γs j' τ' π' k' o' ha hpos hj _ ih =>
    intro A₁ f₁ f₂ σ hf e
    cases σ with
    | nom b kc as ts =>
      simp only [Share.map, Share.nom.injEq, Share.maps_eq] at e
      obtain ⟨rfl, rfl, rfl, rfl⟩ := e
      rw [Leaf.unfoldEx_map] at ha
      obtain ⟨alt, halt, rfl⟩ := List.mem_map.1 ha
      rw [NomAlt.inst_map, List.getElem?_map, Option.map_eq_some_iff] at hj
      obtain ⟨φ, hφ, rfl⟩ := hj
      have hf' : ∀ u, v ≤ u → ∀ x : Fin alt.exCount ⊕ A₁, dead u (Sum.elim γs f₁ x) = dead u (Sum.elim γs f₂ x) := by
        intro u hu x; cases x with | inl _ => rfl | inr a => exact hf u hu a
      obtain ⟨B₁, h₁, h₂, C₀, P₀, hh, eo, hd⟩ := ih (Sum.elim γs f₁) (Sum.elim γs f₂) φ hf' rfl
      refine ⟨B₁, h₁, h₂, C₀, P₀, hh, eo, ?_⟩
      simp only [Share.map_nom]
      refine .nomEx (alt := alt.map f₂) (γs := γs) ?_ hpos ?_ hd
      · rw [Leaf.unfoldEx_map]; exact List.mem_map_of_mem halt
      · rw [NomAlt.inst_map, List.getElem?_map, hφ]; rfl
    | _ => simp [Share.map] at e

omit [LeafLe W K] in
theorem PayCl.map_imp {A₁ A₂ : Type} {X₁ X₂ : Rel W A K B} {w : W}
    {f₁ f₂ : A₁ → A} {g₁ g₂ : A₂ → A}
    (hf : ∀ v, w ≤ v → ∀ a, dead v (f₁ a) = dead v (f₂ a))
    (hg : ∀ v, w ≤ v → ∀ a, dead v (g₁ a) = dead v (g₂ a))
    (H : ∀ v, w ≤ v → ∀ {B₁ B₂ : Type} (p₁ p₂ : B₁ → A) (q₁ q₂ : B₂ → A),
      (∀ u, v ≤ u → ∀ a, dead u (p₁ a) = dead u (p₂ a)) →
      (∀ u, v ≤ u → ∀ a, dead u (q₁ a) = dead u (q₂ a)) →
      ∀ (C : Share B₁ K B) (P : Share B₂ K B),
        X₁ v (C.map p₁) (P.map q₁) → X₂ v (C.map p₂) (P.map q₂))
    {σ : Share A₁ K B} {τ : Share A₂ K B} (h : PayCl X₁ w (σ.map f₁) (τ.map g₁)) :
    PayCl X₂ w (σ.map f₂) (τ.map g₂) := by
  intro v hv π k C P hm
  have hf_fut : ∀ u, v ≤ u → ∀ a, dead u (f₂ a) = dead u (f₁ a) :=
    fun u hu a => (hf u (_root_.le_trans hv hu) a).symm
  have hg_fut : ∀ u, v ≤ u → ∀ a, dead u (g₁ a) = dead u (g₂ a) :=
    fun u hu a => hg u (_root_.le_trans hv hu) a
  obtain ⟨B₁, h₂, h₁, C₀, P₀, hh, eo, hm₁⟩ := Share.dueP_map_transfer hm f₂ f₁ σ hf_fut rfl
  simp only [Prod.mk.injEq] at eo; obtain ⟨rfl, rfl⟩ := eo
  have hh' : ∀ u, v ≤ u → ∀ a, dead u (h₁ a) = dead u (h₂ a) := fun u hu a => (hh u hu a).symm
  rcases h v hv π k _ _ hm₁ with r | ⟨C', P', hm', h1, h2⟩
  · exact .inl (H v hv h₁ h₂ h₁ h₂ hh' hh' C₀ P₀ r)
  · obtain ⟨B₂, k₁, k₂, C₁, P₁, hk, eo', hm₂⟩ := Share.dueP_map_transfer hm' g₁ g₂ τ hg_fut rfl
    simp only [Prod.mk.injEq] at eo'; obtain ⟨rfl, rfl⟩ := eo'
    exact .inr ⟨C₁.map k₂, P₁.map k₂, hm₂,
      H v hv h₁ h₂ k₁ k₂ hh' hk C₀ C₁ h1,
      H v hv k₁ k₂ h₁ h₂ hk hh' P₁ P₀ h2⟩

theorem Head.matchSfQ_map_imp {A₁ A₂ : Type} {Q₁ Q₂ X₁ X₂ Y₁ Y₂ : Rel W A K B} {v : W}
    {f₁ f₂ : A₁ → A} {g₁ g₂ : A₂ → A}
    (hf' : ∀ u, v ≤ u → ∀ a, dead u (f₁ a) = dead u (f₂ a))
    (hg' : ∀ u, v ≤ u → ∀ a, dead u (g₁ a) = dead u (g₂ a))
    (HY : ∀ {B₁ B₂ : Type} (p₁ p₂ : B₁ → A) (q₁ q₂ : B₂ → A),
      (∀ u, v ≤ u → ∀ a, dead u (p₁ a) = dead u (p₂ a)) →
      (∀ u, v ≤ u → ∀ a, dead u (q₁ a) = dead u (q₂ a)) →
      ∀ (C : Share B₁ K B) (P : Share B₂ K B),
        Y₁ v (C.map p₁) (P.map q₁) → Y₂ v (C.map p₂) (P.map q₂))
    (HX : ∀ u, v ≤ u → ∀ {B₁ B₂ : Type} (p₁ p₂ : B₁ → A) (q₁ q₂ : B₂ → A),
      (∀ u', u ≤ u' → ∀ a, dead u' (p₁ a) = dead u' (p₂ a)) →
      (∀ u', u ≤ u' → ∀ a, dead u' (q₁ a) = dead u' (q₂ a)) →
      ∀ (C : Share B₁ K B) (P : Share B₂ K B),
        X₁ u (C.map p₁) (P.map q₁) → X₂ u (C.map p₂) (P.map q₂))
    (HQ : ∀ (C : Share A₁ K B) (P : Share A₂ K B), Q₁ v (C.map f₁) (P.map g₁) → Q₂ v (C.map f₂) (P.map g₂))
    (h : Head A₁ K B) (k : Head A₂ K B) :
    (h.map f₁).MatchSfQ Q₁ X₁ Y₁ v (k.map g₁) → (h.map f₂).MatchSfQ Q₂ X₂ Y₂ v (k.map g₂) := by
  intro m
  have eg : dead v ∘ g₁ = dead v ∘ g₂ := funext (hg' v le_rfl)
  have hElim : ∀ {B : Type} {m : Nat} (γs : Fin m → A) {p₁ p₂ : B → A},
      (∀ u, v ≤ u → ∀ a, dead u (p₁ a) = dead u (p₂ a)) →
      ∀ u, v ≤ u → ∀ x : Fin m ⊕ B, dead u (Sum.elim γs p₁ x) = dead u (Sum.elim γs p₂ x) := by
    intro B m γs p₁ p₂ hp u hu x; cases x with | inl _ => rfl | inr a => exact hp u hu a
  cases h <;> cases k <;> simp only [Head.map, Head.MatchSfQ, Share.layout_map, Share.pinOf_map,
    Share.hollow_map, eg, Head.isAbsurd, List.forall₂_map_left_iff, List.forall₂_map_right_iff,
    List.mem_map, forall_exists_index, and_imp, forall_apply_eq_imp_iff₂,
    exists_exists_and_eq_and] at m ⊢
  case fn.fn => exact ⟨m.1, FnNode.le_map' hf' hg' m.2⟩
  case read.read => exact ⟨m.1, leR_map_imp' hf' hg' m.2⟩
  case tuple.tuple => exact m.imp fun a b => HY f₁ f₂ g₁ g₂ hf' hg' a b
  case ptr.ptr => exact ⟨m.1, m.2.1, m.2.2.imp_left (HY f₁ f₂ g₁ g₂ hf' hg' _ _)⟩
  case edit.edit =>
    exact ⟨m.1, HY f₁ f₂ g₁ g₂ hf' hg' _ _ m.2.1, m.2.2.1, HY f₁ f₂ g₁ g₂ hf' hg' _ _ m.2.2.2.1,
      fun u hu hd => by rw [← hg' u hu]; exact m.2.2.2.2.1 u hu (by rw [hf' u hu]; exact hd),
      HX v le_rfl g₁ g₂ f₁ f₂ hg' hf' _ _ m.2.2.2.2.2.1,
      fun u hu hd => HX u hu f₁ f₂ g₁ g₂ (fun u' hu' => hf' u' (_root_.le_trans hu hu'))
        (fun u' hu' => hg' u' (_root_.le_trans hu hu')) _ _
        (m.2.2.2.2.2.2.1 u hu (by rw [hf' u hu]; exact hd)),
      HQ _ _ m.2.2.2.2.2.2.2⟩
  case variant.variant =>
    exact ⟨m.1, fun a ha => (m.2 a ha).imp fun _ h => ⟨h.1, h.2.1, h.2.2.imp fun a b => HY f₁ f₂ g₁ g₂ hf' hg' a b⟩⟩
  case ex.ex =>
    rename_i as _ _ as' _ _
    exact ⟨m.1, (AtomsEq.map hf' as).symm.trans (m.2.1.trans (AtomsEq.map hg' as')),
      fun a ha => (m.2.2 a ha).imp fun _ h => ⟨h.1, h.2.1, h.2.2.imp fun a b => HY f₁ f₂ g₁ g₂ hf' hg' a b⟩⟩
  case ex.nom =>
    rename_i as _ _ _ _
    refine ⟨m.1, fun a ha => ?_⟩
    obtain ⟨alt, halt, e, hlen, hpos, γs, has, hf⟩ := m.2 a ha
    refine ⟨alt, halt, e, by simpa using hlen, hpos, γs, (AtomsEq.map hf' as).symm.trans has, ?_⟩
    rw [NomAlt.inst_map] at hf ⊢
    rw [List.forall₂_map_right_iff] at hf ⊢
    exact hf.imp fun x y => HY f₁ f₂ (Sum.elim γs g₁) (Sum.elim γs g₂) hf' (hElim γs hg') x y
  case variant.nom =>
    refine ⟨m.1, fun a ha => ?_⟩
    obtain ⟨alt, halt, e, h0, hf⟩ := m.2 a ha
    refine ⟨alt, halt, e, h0, ?_⟩
    rw [NomAlt.inst0_map] at hf ⊢
    rw [List.forall₂_map_right_iff] at hf ⊢
    exact hf.imp fun x y => HY f₁ f₂ g₁ g₂ hf' hg' x y
  case nom.nom =>
    refine ⟨m.1, fun alt halt => ?_⟩
    obtain ⟨alt', halt', e, hm, hf⟩ := m.2 alt halt
    refine ⟨alt', halt', e, hm, fun γs => ?_⟩
    have h1 := hf γs
    rw [NomAlt.inst_map, NomAlt.inst_map, List.forall₂_map_left_iff, List.forall₂_map_right_iff] at h1 ⊢
    exact h1.imp fun x y => HY (Sum.elim γs f₁) (Sum.elim γs f₂) (Sum.elim (hm ▸ γs) g₁) (Sum.elim (hm ▸ γs) g₂)
      (hElim γs hf') (hElim (hm ▸ γs) hg') x y
  all_goals first | exact m | (simp [Head.layout, Function.comp_def] at m ⊢; exact m) | simp [Head.layout, Function.comp_def] at m

theorem Head.matchRfQ_map_imp {A₁ A₂ : Type} {Q₁ Q₂ X₁ X₂ Y₁ Y₂ : Rel W A K B} {v : W}
    {f₁ f₂ : A₁ → A} {g₁ g₂ : A₂ → A}
    (hf' : ∀ u, v ≤ u → ∀ a, dead u (f₁ a) = dead u (f₂ a))
    (hg' : ∀ u, v ≤ u → ∀ a, dead u (g₁ a) = dead u (g₂ a))
    (HY : ∀ {B₁ B₂ : Type} (p₁ p₂ : B₁ → A) (q₁ q₂ : B₂ → A),
      (∀ u, v ≤ u → ∀ a, dead u (p₁ a) = dead u (p₂ a)) →
      (∀ u, v ≤ u → ∀ a, dead u (q₁ a) = dead u (q₂ a)) →
      ∀ (C : Share B₁ K B) (P : Share B₂ K B),
        Y₁ v (C.map p₁) (P.map q₁) → Y₂ v (C.map p₂) (P.map q₂))
    (HX : ∀ u, v ≤ u → ∀ {B₁ B₂ : Type} (p₁ p₂ : B₁ → A) (q₁ q₂ : B₂ → A),
      (∀ u', u ≤ u' → ∀ a, dead u' (p₁ a) = dead u' (p₂ a)) →
      (∀ u', u ≤ u' → ∀ a, dead u' (q₁ a) = dead u' (q₂ a)) →
      ∀ (C : Share B₁ K B) (P : Share B₂ K B),
        X₁ u (C.map p₁) (P.map q₁) → X₂ u (C.map p₂) (P.map q₂))
    (HQ : ∀ (C : Share A₁ K B) (P : Share A₂ K B), Q₁ v (C.map f₁) (P.map g₁) → Q₂ v (C.map f₂) (P.map g₂))
    (h : Head A₁ K B) (k : Head A₂ K B) :
    (h.map f₁).MatchRfQ Q₁ X₁ Y₁ v (k.map g₁) → (h.map f₂).MatchRfQ Q₂ X₂ Y₂ v (k.map g₂) := by
  have eg : dead v ∘ g₁ = dead v ∘ g₂ := funext (hg' v le_rfl)
  unfold Head.MatchRfQ
  rw [Head.hollow_map, Head.hollow_map, eg, Head.layout_map, Head.layout_map, Head.layout_map, Head.layout_map]
  exact Or.imp_right (Head.matchSfQ_map_imp hf' hg' HY HX HQ h k)

private def HerMapRel (Z : Rel W A K B) : Rel W A K B := fun w x y =>
  ∃ (A₁ A₂ : Type) (f₁ f₂ : A₁ → A) (g₁ g₂ : A₂ → A) (σ : Share A₁ K B) (τ : Share A₂ K B),
    (∀ v, w ≤ v → ∀ a, dead v (f₁ a) = dead v (f₂ a)) ∧ (∀ v, w ≤ v → ∀ a, dead v (g₁ a) = dead v (g₂ a)) ∧
    Z w (σ.map f₁) (τ.map g₁) ∧ x = σ.map f₂ ∧ y = τ.map g₂

private theorem herMap_matchRf {A₁ A₂ : Type} {w v : W} (hv : w ≤ v) {f₁ f₂ : A₁ → A} {g₁ g₂ : A₂ → A}
    (hf : ∀ v, w ≤ v → ∀ a, dead v (f₁ a) = dead v (f₂ a))
    (hg : ∀ v, w ≤ v → ∀ a, dead v (g₁ a) = dead v (g₂ a)) {σ : Share A₁ K B} {τ : Share A₂ K B}
    (m : ((σ.map f₁).hdR (dead v)).MatchRf (LeHf (W := W)) (LeF LeHf) v ((τ.map g₁).hdR (dead v))) :
    ((σ.map f₂).hdR (dead v)).MatchRf (HerMapRel (LeHf (W := W))) (HerMapRel (LeF LeHf)) v
      ((τ.map g₂).hdR (dead v)) := by
  have fut : ∀ {C : Type} {x₁ x₂ : C → A}, (∀ u, w ≤ u → ∀ a, dead u (x₁ a) = dead u (x₂ a)) →
      ∀ u, v ≤ u → ∀ a, dead u (x₁ a) = dead u (x₂ a) := fun h u hu => h u (_root_.le_trans hv hu)
  rw [Share.hdR_map, Share.hdR_map] at m ⊢
  rw [show dead v ∘ f₂ = dead v ∘ f₁ from funext fun a => (hf v hv a).symm,
    show dead v ∘ g₂ = dead v ∘ g₁ from funext fun a => (hg v hv a).symm]
  exact Head.matchRfQ_map_imp (fut hf) (fut hg)
    (fun {_ _} p₁ p₂ q₁ q₂ hp hq C P r => ⟨_, _, p₁, p₂, q₁, q₂, C, P, hp, hq, r, rfl, rfl⟩)
    (fun _ _ {_ _} p₁ p₂ q₁ q₂ hp hq C P r => ⟨_, _, p₁, p₂, q₁, q₂, C, P, hp, hq, r, rfl, rfl⟩)
    (fun _ _ r => PayCl.map_imp (fut hf) (fut hg)
      (fun _ _ {_ _} p₁ p₂ q₁ q₂ hp hq C P r => ⟨_, _, p₁, p₂, q₁, q₂, C, P, hp, hq, r, rfl, rfl⟩) r) _ _ m

private theorem herMap_le :
    (HerMapRel (LeHf (W := W) (K := K) (B := B)) ≤ LeHf) ∧
      (HerMapRel (LeF (LeHf (W := W) (K := K) (B := B))) ≤ LeF LeHf) := by
  refine leHf_coind₂ ?_ ?_
  · rintro w _ _ ⟨A₁, A₂, f₁, f₂, g₁, g₂, σ, τ, hf, hg, h, rfl, rfl⟩
    have g := leHf_iff.1 h
    refine ⟨fun v hv => ⟨?_, herMap_matchRf hv hf hg (g.1 v hv).2⟩, ?_⟩
    · have fut : ∀ {C : Type} {x₁ x₂ : C → A}, (∀ u, w ≤ u → ∀ a, dead u (x₁ a) = dead u (x₂ a)) →
          ∀ u, v ≤ u → ∀ a, dead u (x₁ a) = dead u (x₂ a) := fun h u hu => h u (_root_.le_trans hv hu)
      have m := (g.1 v hv).1
      rw [Share.hd_map, Share.hd_map] at m ⊢
      rw [show dead v ∘ f₂ = dead v ∘ f₁ from funext fun a => (hf v hv a).symm,
        show dead v ∘ g₂ = dead v ∘ g₁ from funext fun a => (hg v hv a).symm]
      exact Head.match_map_imp (fut hf) (fut hg)
        (fun {_ _} p₁ p₂ q₁ q₂ hp hq C P r => ⟨_, _, p₁, p₂, q₁, q₂, C, P, hp, hq, r, rfl, rfl⟩) _ _ m
    · exact PayCl.map_imp hf hg
        (fun _ _ {_ _} p₁ p₂ q₁ q₂ hp hq C P r => ⟨_, _, p₁, p₂, q₁, q₂, C, P, hp, hq, r, rfl, rfl⟩) g.2
  · rintro w _ _ ⟨A₁, A₂, f₁, f₂, g₁, g₂, σ, τ, hf, hg, h, rfl, rfl⟩ v hv
    exact herMap_matchRf hv hf hg (leF_iff.1 h v hv)

theorem leHf_map_imp {w : W} {f₁ f₂ g₁ g₂ : A₀ → A}
    (hf : ∀ v, w ≤ v → ∀ a, dead v (f₁ a) = dead v (f₂ a))
    (hg : ∀ v, w ≤ v → ∀ a, dead v (g₁ a) = dead v (g₂ a)) {σ τ : Share A₀ K B}
    (h : w ⊩ σ.map f₁ ≤ₕ τ.map g₁) : w ⊩ σ.map f₂ ≤ₕ τ.map g₂ :=
  herMap_le.1 w _ _ ⟨A₀, A₀, f₁, f₂, g₁, g₂, σ, τ, hf, hg, h, rfl, rfl⟩

/-- L9: two namings whose atoms die together name the same shares, in the owner's order. -/
theorem map_leHf_map {w : W} {f g : A₀ → A} {σ : Share A₀ K B}
    (h : ∀ v, w ≤ v → ∀ a, dead v (f a) = dead v (g a)) : w ⊩ σ.map f ≤ₕ σ.map g :=
  leHf_map_imp (fun _ _ _ => rfl) h (leHf_refl w (σ.map f))

end Rename

section Consumers

open BorrowCheck.BC

variable [Adts] {W : Type*} {A : Type} [Worlds W A] [LeafLe W BCLeaf]

theorem shareIn_leHf_deathEq {w : W} {ι ι' : Interp A} (hargs : ι'.args = ι.args) (hsym : ι'.sym = ι.sym)
    (h : ∀ v, w ≤ v → ∀ a, Worlds.dead v (ι'.lft a) = Worlds.dead v (ι.lft a)) (τ : Ty) :
    w ⊩ shareIn ι' τ ≤ₕ shareIn ι τ := by
  have hf : ι'.free = ι.free := by
    rcases ι with ⟨l, ar, s⟩; rcases ι' with ⟨l', ar', s'⟩
    simp only at hargs hsym; subst hargs hsym; rfl
  rw [shareIn_eq_free ι', shareIn_eq_free ι, hf]
  refine map_leHf_map fun v hv y => ?_
  rcases y with a | x
  · exact h v hv a
  · rfl

theorem shareIn_rename_deathEqH {w : W} {ι : Interp A} {ρ : Option Lifetime → A} {c : Lifetime → Lifetime}
    (h : ∀ v, w ≤ v → ∀ a : Option Lifetime, Worlds.dead v (ρ (a.map c)) = Worlds.dead v (ι.lft a)) (τ : Ty) :
    (w ⊩ shareIn { ι with lft := ρ } (τ.substLifetimes c) ≤ₕ shareIn ι τ) ∧
      (w ⊩ shareIn ι τ ≤ₕ shareIn { ι with lft := ρ } (τ.substLifetimes c)) := by
  rw [shareIn_substLifetimes_all]
  exact ⟨shareIn_leHf_deathEq (ι' := ({ ι with lft := ρ } : Interp A).relabel c) (ι := ι) rfl rfl h τ,
    shareIn_leHf_deathEq (ι' := ι) (ι := ({ ι with lft := ρ } : Interp A).relabel c) rfl rfl
      (fun v hv a => (h v hv a).symm) τ⟩

end Consumers

end BorrowCheck.BL
