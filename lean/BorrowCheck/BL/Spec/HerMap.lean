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

omit [Worlds W A] [LeafLe W K] in
private theorem Share.dueP_map_inv {f : A₀ → A} {d : A → Bool} {x : Share A K B} {y}
    (h : x.DueP d y) : ∀ σ : Share A₀ K B, x = σ.map f →
      ∃ y', σ.DueP (d ∘ f) y' ∧ (y'.1, y'.2.1, Prod.map (Share.map f) (Share.map f) y'.2.2) = y := by
  induction h with
  | tuple hi _ ih =>
    intro σ e
    cases σ <;> simp at e
    subst e
    rw [List.getElem?_map, Option.map_eq_some_iff] at hi
    obtain ⟨τ, hτ, rfl⟩ := hi
    obtain ⟨⟨π', k', o'⟩, h', e'⟩ := ih τ rfl
    simp only [Prod.mk.injEq] at e'; obtain ⟨rfl, rfl, rfl⟩ := e'
    exact ⟨_, .tuple hτ h', rfl⟩
  | variant ha hj _ ih =>
    intro σ e
    cases σ <;> simp at e
    obtain ⟨rfl, rfl⟩ := e
    obtain ⟨⟨n', τs⟩, ha', e⟩ := List.mem_map.1 ha
    simp only [Prod.mk.injEq] at e; obtain ⟨rfl, rfl⟩ := e
    rw [List.getElem?_map, Option.map_eq_some_iff] at hj
    obtain ⟨τ, hτ, rfl⟩ := hj
    obtain ⟨⟨π', k', o'⟩, h', e'⟩ := ih τ rfl
    simp only [Prod.mk.injEq] at e'; obtain ⟨rfl, rfl, rfl⟩ := e'
    exact ⟨_, .variant ha' hτ h', rfl⟩
  | ptr _ ih =>
    intro σ e
    cases σ <;> simp at e
    obtain ⟨rfl, rfl⟩ := e
    obtain ⟨⟨π', k', o'⟩, h', e'⟩ := ih _ rfl
    simp only [Prod.mk.injEq] at e'; obtain ⟨rfl, rfl, rfl⟩ := e'
    exact ⟨_, .ptr h', rfl⟩
  | pin _ ih =>
    intro σ e
    cases σ <;> simp at e
    obtain ⟨rfl, rfl⟩ := e
    obtain ⟨y', h', e'⟩ := ih _ rfl
    exact ⟨y', .pin h', e'⟩
  | cont _ ih =>
    intro σ e
    cases σ <;> simp at e
    obtain ⟨rfl, rfl, rfl⟩ := e
    obtain ⟨y', h', e'⟩ := ih _ rfl
    exact ⟨y', .cont h', e'⟩
  | here hd =>
    intro σ e
    cases σ with
    | life π a τ =>
      cases π <;> simp at e
      obtain ⟨⟨rfl, rfl⟩, rfl, rfl⟩ := e
      exact ⟨_, .here (by simpa using hd), rfl⟩
    | _ => simp at e
  | hereTop hd hn =>
    intro σ e
    cases σ with
    | life π a τ =>
      cases π <;> simp at e
      obtain ⟨⟨rfl, rfl⟩, rfl, rfl⟩ := e
      refine ⟨_, .hereTop (by simpa using hd) (by rw [← Share.isNone_map (f := f)]; exact hn), ?_⟩
      simp [Share.layout_map]
    | _ => simp at e
  | content _ ih =>
    intro σ e
    cases σ with
    | life π a τ =>
      cases π <;> simp at e
      obtain ⟨⟨rfl, rfl⟩, rfl, rfl⟩ := e
      obtain ⟨⟨π', k', o'⟩, h', e'⟩ := ih _ rfl
      simp only [Prod.mk.injEq] at e'; obtain ⟨rfl, rfl, rfl⟩ := e'
      exact ⟨_, .content h', rfl⟩
    | _ => simp at e
  | nom ha hj _ ih =>
    intro σ e
    cases σ <;> simp at e
    obtain ⟨rfl, rfl, rfl, rfl⟩ := e
    rw [Leaf.unfold_map] at ha
    obtain ⟨⟨n', τs⟩, ha', e⟩ := List.mem_map.1 ha
    simp only [Prod.mk.injEq] at e; obtain ⟨rfl, rfl⟩ := e
    rw [List.getElem?_map, Option.map_eq_some_iff] at hj
    obtain ⟨τ, hτ, rfl⟩ := hj
    obtain ⟨⟨π', k', o'⟩, h', e'⟩ := ih τ rfl
    simp only [Prod.mk.injEq] at e'; obtain ⟨rfl, rfl, rfl⟩ := e'
    exact ⟨_, .nom ha' hτ h', rfl⟩

omit [Worlds W A] [LeafLe W K] in
theorem Share.duesP_map (f : A₀ → A) (d : A → Bool) (σ : Share A₀ K B) :
    (σ.map f).duesP d =
      (fun y => (y.1, y.2.1, Prod.map (Share.map f) (Share.map f) y.2.2)) '' σ.duesP (d ∘ f) := by
  ext y
  refine ⟨fun h => Share.dueP_map_inv h σ rfl, ?_⟩
  rintro ⟨y, h, rfl⟩
  induction h with
  | tuple hi _ ih => simp only [Share.map_tuple]; exact .tuple (by rw [List.getElem?_map, hi]; rfl) ih
  | variant ha hj _ ih =>
    simp only [Share.map_variant]
    exact .variant (List.mem_map_of_mem (f := fun a => (a.1, a.2.map (Share.map f))) ha)
      (by rw [List.getElem?_map, hj]; rfl) ih
  | ptr _ ih => exact .ptr ih
  | pin _ ih => exact .pin ih
  | cont _ ih => exact .cont ih
  | here hd => exact .here hd
  | @hereTop C P a τ hd hn =>
    have := Share.DueP.hereTop (C := C.map f) (P := P.map f) (d := d) (a := f a)
      (σ := τ.map f) hd (by rw [Share.isNone_map]; exact hn)
    rw [Share.layout_map] at this
    exact this
  | content _ ih => exact .content ih
  | @nom b kc as ts n σs j τ π k o ha hj _ ih =>
    simp only [Share.map, Share.maps_eq]
    refine .nom (n := n) (σs := σs.map (Share.map f)) ?_ (by rw [List.getElem?_map, hj]; rfl) ih
    rw [Leaf.unfold_map]; exact List.mem_map_of_mem (f := fun a => (a.1, a.2.map (Share.map f))) ha

omit [Worlds W A] [LeafLe W K] in
theorem Share.mem_duesP_map {f : A₀ → A} {d : A → Bool} {σ : Share A₀ K B} {π : List PStep} {k : DKind}
    {C P : Share A₀ K B} (h : (π, k, (C, P)) ∈ σ.duesP (d ∘ f)) :
    (π, k, (C.map f, P.map f)) ∈ (σ.map f).duesP d := by
  rw [Share.duesP_map]; exact ⟨_, h, rfl⟩

omit [Worlds W A] [LeafLe W K] in
theorem Share.mem_duesP_map_inv {f : A₀ → A} {d : A → Bool} {σ : Share A₀ K B} {π : List PStep} {k : DKind}
    {C P : Share A K B} (h : (π, k, (C, P)) ∈ (σ.map f).duesP d) :
    ∃ C₀ P₀, (π, k, (C₀, P₀)) ∈ σ.duesP (d ∘ f) ∧ C = C₀.map f ∧ P = P₀.map f := by
  rw [Share.duesP_map] at h
  obtain ⟨⟨π', k', C₀, P₀⟩, h, e⟩ := h
  simp only [Prod.map, Prod.mk.injEq] at e
  obtain ⟨rfl, rfl, rfl, rfl⟩ := e
  exact ⟨C₀, P₀, h, rfl, rfl⟩

omit [LeafLe W K] in
theorem PayCl.map_imp {X₁ X₂ : Rel W A K B} {w : W} {f₁ f₂ g₁ g₂ : A₀ → A}
    (hf : ∀ v, w ≤ v → ∀ a, dead v (f₁ a) = dead v (f₂ a))
    (hg : ∀ v, w ≤ v → ∀ a, dead v (g₁ a) = dead v (g₂ a))
    (Hff : ∀ v, w ≤ v → ∀ C P : Share A₀ K B, X₁ v (C.map f₁) (P.map f₁) → X₂ v (C.map f₂) (P.map f₂))
    (Hfg : ∀ v, w ≤ v → ∀ C P : Share A₀ K B, X₁ v (C.map f₁) (P.map g₁) → X₂ v (C.map f₂) (P.map g₂))
    (Hgf : ∀ v, w ≤ v → ∀ C P : Share A₀ K B, X₁ v (C.map g₁) (P.map f₁) → X₂ v (C.map g₂) (P.map f₂))
    {σ τ : Share A₀ K B} (h : PayCl X₁ w (σ.map f₁) (τ.map g₁)) : PayCl X₂ w (σ.map f₂) (τ.map g₂) := by
  intro v hv π k C P hm
  have ef : dead v ∘ f₂ = dead v ∘ f₁ := funext fun a => (hf v hv a).symm
  have eg : dead v ∘ g₂ = dead v ∘ g₁ := funext fun a => (hg v hv a).symm
  obtain ⟨C₀, P₀, hm₀, rfl, rfl⟩ := Share.mem_duesP_map_inv hm
  rw [ef] at hm₀
  rcases h v hv π k _ _ (Share.mem_duesP_map hm₀) with r | ⟨C', P', hm', h1, h2⟩
  · exact .inl (Hff v hv _ _ r)
  · obtain ⟨C₁, P₁, hm₁, rfl, rfl⟩ := Share.mem_duesP_map_inv hm'
    rw [← eg] at hm₁
    exact .inr ⟨_, _, Share.mem_duesP_map hm₁, Hfg v hv _ _ h1, Hgf v hv _ _ h2⟩

theorem Head.matchSfQ_map_imp {Q₁ Q₂ X₁ X₂ Y₁ Y₂ : Rel W A K B} {v : W} {f₁ f₂ g₁ g₂ : A₀ → A}
    (hf' : ∀ u, v ≤ u → ∀ a, dead u (f₁ a) = dead u (f₂ a))
    (hg' : ∀ u, v ≤ u → ∀ a, dead u (g₁ a) = dead u (g₂ a))
    (HY : ∀ C P : Share A₀ K B, Y₁ v (C.map f₁) (P.map g₁) → Y₂ v (C.map f₂) (P.map g₂))
    (HX : ∀ u, v ≤ u → ∀ C P : Share A₀ K B, X₁ u (C.map f₁) (P.map g₁) → X₂ u (C.map f₂) (P.map g₂))
    (HX' : ∀ C P : Share A₀ K B, X₁ v (C.map g₁) (P.map f₁) → X₂ v (C.map g₂) (P.map f₂))
    (HQ : ∀ C P : Share A₀ K B, Q₁ v (C.map f₁) (P.map g₁) → Q₂ v (C.map f₂) (P.map g₂))
    (h k : Head A₀ K B) :
    (h.map f₁).MatchSfQ Q₁ X₁ Y₁ v (k.map g₁) → (h.map f₂).MatchSfQ Q₂ X₂ Y₂ v (k.map g₂) := by
  intro m
  have eg : dead v ∘ g₁ = dead v ∘ g₂ := funext (hg' v le_rfl)
  cases h <;> cases k <;> simp only [Head.map, Head.MatchSfQ, Share.layout_map, Share.pinOf_map,
    Share.hollow_map, eg, Head.layout_map, Head.isAbsurd, List.forall₂_map_left_iff, List.forall₂_map_right_iff, List.mem_map, forall_exists_index, and_imp, forall_apply_eq_imp_iff₂,
    exists_exists_and_eq_and] at m ⊢
  all_goals first
    | exact m
    | exact ⟨m.1, FnNode.le_map hf' hg' m.2⟩
    | exact ⟨m.1, leR_map_imp hf' hg' m.2⟩
    | exact m.imp fun a b => HY a b
    | exact ⟨m.1, m.2.1, m.2.2.imp_left (HY _ _)⟩
    | exact ⟨m.1, HY _ _ m.2.1, m.2.2.1, HY _ _ m.2.2.2.1,
        fun u hu hd => by rw [← hg' u hu]; exact m.2.2.2.2.1 u hu (by rw [hf' u hu]; exact hd),
        HX' _ _ m.2.2.2.2.2.1,
        fun u hu hd => HX u hu _ _ (m.2.2.2.2.2.2.1 u hu (by rw [hf' u hu]; exact hd)),
        HQ _ _ m.2.2.2.2.2.2.2⟩
    | exact ⟨m.1, fun a ha => (m.2 a ha).imp fun _ h => ⟨h.1, h.2.1, h.2.2.imp fun a b => HY a b⟩⟩
    | simpa [Head.layout, Function.comp_def] using m

theorem Head.matchRfQ_map_imp {Q₁ Q₂ X₁ X₂ Y₁ Y₂ : Rel W A K B} {v : W} {f₁ f₂ g₁ g₂ : A₀ → A}
    (hf' : ∀ u, v ≤ u → ∀ a, dead u (f₁ a) = dead u (f₂ a))
    (hg' : ∀ u, v ≤ u → ∀ a, dead u (g₁ a) = dead u (g₂ a))
    (HY : ∀ C P : Share A₀ K B, Y₁ v (C.map f₁) (P.map g₁) → Y₂ v (C.map f₂) (P.map g₂))
    (HX : ∀ u, v ≤ u → ∀ C P : Share A₀ K B, X₁ u (C.map f₁) (P.map g₁) → X₂ u (C.map f₂) (P.map g₂))
    (HX' : ∀ C P : Share A₀ K B, X₁ v (C.map g₁) (P.map f₁) → X₂ v (C.map g₂) (P.map f₂))
    (HQ : ∀ C P : Share A₀ K B, Q₁ v (C.map f₁) (P.map g₁) → Q₂ v (C.map f₂) (P.map g₂))
    (h k : Head A₀ K B) :
    (h.map f₁).MatchRfQ Q₁ X₁ Y₁ v (k.map g₁) → (h.map f₂).MatchRfQ Q₂ X₂ Y₂ v (k.map g₂) := by
  have eg : dead v ∘ g₁ = dead v ∘ g₂ := funext (hg' v le_rfl)
  unfold Head.MatchRfQ
  rw [Head.hollow_map, Head.hollow_map, eg, Head.layout_map, Head.layout_map, Head.layout_map, Head.layout_map]
  exact Or.imp_right (Head.matchSfQ_map_imp hf' hg' HY HX HX' HQ h k)

variable (A₀) in
private def HerMapRel (Z : Rel W A K B) : Rel W A K B := fun w x y =>
  ∃ (f₁ f₂ g₁ g₂ : A₀ → A) (σ τ : Share A₀ K B),
    (∀ v, w ≤ v → ∀ a, dead v (f₁ a) = dead v (f₂ a)) ∧ (∀ v, w ≤ v → ∀ a, dead v (g₁ a) = dead v (g₂ a)) ∧
    Z w (σ.map f₁) (τ.map g₁) ∧ x = σ.map f₂ ∧ y = τ.map g₂

omit [Leaf K B] [LeafLe W K] in
private theorem herMapRel_of {Z : Rel W A K B} {w v : W} (hv : w ≤ v) {x₁ x₂ y₁ y₂ : A₀ → A}
    (hx : ∀ u, w ≤ u → ∀ a, dead u (x₁ a) = dead u (x₂ a)) (hy : ∀ u, w ≤ u → ∀ a, dead u (y₁ a) = dead u (y₂ a))
    {C P : Share A₀ K B} (r : Z v (C.map x₁) (P.map y₁)) : HerMapRel A₀ Z v (C.map x₂) (P.map y₂) :=
  ⟨_, _, _, _, C, P, fun u hu => hx u (_root_.le_trans hv hu), fun u hu => hy u (_root_.le_trans hv hu), r,
    rfl, rfl⟩

private theorem herMap_matchRf {w v : W} (hv : w ≤ v) {f₁ f₂ g₁ g₂ : A₀ → A}
    (hf : ∀ v, w ≤ v → ∀ a, dead v (f₁ a) = dead v (f₂ a))
    (hg : ∀ v, w ≤ v → ∀ a, dead v (g₁ a) = dead v (g₂ a)) {σ τ : Share A₀ K B}
    (m : ((σ.map f₁).hdR (dead v)).MatchRf (LeHf (W := W)) (LeF LeHf) v ((τ.map g₁).hdR (dead v))) :
    ((σ.map f₂).hdR (dead v)).MatchRf (HerMapRel A₀ (LeHf (W := W))) (HerMapRel A₀ (LeF LeHf)) v
      ((τ.map g₂).hdR (dead v)) := by
  have fut : ∀ {x₁ x₂ : A₀ → A}, (∀ u, w ≤ u → ∀ a, dead u (x₁ a) = dead u (x₂ a)) →
      ∀ u, v ≤ u → ∀ a, dead u (x₁ a) = dead u (x₂ a) := fun h u hu => h u (_root_.le_trans hv hu)
  rw [Share.hdR_map, Share.hdR_map] at m ⊢
  rw [show dead v ∘ f₂ = dead v ∘ f₁ from funext fun a => (hf v hv a).symm,
    show dead v ∘ g₂ = dead v ∘ g₁ from funext fun a => (hg v hv a).symm]
  exact Head.matchRfQ_map_imp (fut hf) (fut hg) (fun _ _ r => herMapRel_of hv hf hg r)
    (fun u hu _ _ r => herMapRel_of (_root_.le_trans hv hu) hf hg r) (fun _ _ r => herMapRel_of hv hg hf r)
    (fun _ _ r => PayCl.map_imp (fut hf) (fut hg)
      (fun u hu _ _ r => herMapRel_of (_root_.le_trans hv hu) hf hf r)
      (fun u hu _ _ r => herMapRel_of (_root_.le_trans hv hu) hf hg r)
      (fun u hu _ _ r => herMapRel_of (_root_.le_trans hv hu) hg hf r) r) _ _ m

private theorem herMap_le :
    (HerMapRel A₀ (LeHf (W := W) (K := K) (B := B)) ≤ LeHf) ∧
      (HerMapRel A₀ (LeF (LeHf (W := W) (K := K) (B := B))) ≤ LeF LeHf) := by
  refine leHf_coind₂ ?_ ?_
  · rintro w _ _ ⟨f₁, f₂, g₁, g₂, σ, τ, hf, hg, h, rfl, rfl⟩
    have g := leHf_iff.1 h
    refine ⟨fun v hv => ⟨?_, herMap_matchRf hv hf hg (g.1 v hv).2⟩, ?_⟩
    · have fut : ∀ {x₁ x₂ : A₀ → A}, (∀ u, w ≤ u → ∀ a, dead u (x₁ a) = dead u (x₂ a)) →
          ∀ u, v ≤ u → ∀ a, dead u (x₁ a) = dead u (x₂ a) := fun h u hu => h u (_root_.le_trans hv hu)
      have m := (g.1 v hv).1
      rw [Share.hd_map, Share.hd_map] at m ⊢
      rw [show dead v ∘ f₂ = dead v ∘ f₁ from funext fun a => (hf v hv a).symm,
        show dead v ∘ g₂ = dead v ∘ g₁ from funext fun a => (hg v hv a).symm]
      exact Head.match_map_imp (fut hf) (fut hg) (fun _ _ r => herMapRel_of hv hf hg r)
        (fun _ _ r => herMapRel_of hv hg hf r) _ _ m
    · exact PayCl.map_imp hf hg (fun _ hv _ _ r => herMapRel_of hv hf hf r)
        (fun _ hv _ _ r => herMapRel_of hv hf hg r) (fun _ hv _ _ r => herMapRel_of hv hg hf r) g.2
  · rintro w _ _ ⟨f₁, f₂, g₁, g₂, σ, τ, hf, hg, h, rfl, rfl⟩ v hv
    exact herMap_matchRf hv hf hg (leF_iff.1 h v hv)

theorem leHf_map_imp {w : W} {f₁ f₂ g₁ g₂ : A₀ → A}
    (hf : ∀ v, w ≤ v → ∀ a, dead v (f₁ a) = dead v (f₂ a))
    (hg : ∀ v, w ≤ v → ∀ a, dead v (g₁ a) = dead v (g₂ a)) {σ τ : Share A₀ K B}
    (h : w ⊩ σ.map f₁ ≤ₕ τ.map g₁) : w ⊩ σ.map f₂ ≤ₕ τ.map g₂ :=
  herMap_le.1 w _ _ ⟨f₁, f₂, g₁, g₂, σ, τ, hf, hg, h, rfl, rfl⟩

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
