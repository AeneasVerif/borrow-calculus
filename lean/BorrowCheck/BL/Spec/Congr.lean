module

public import BorrowCheck.BL.Spec.Props

@[expose] public section

namespace BorrowCheck.BL

universe u v w x

variable {W : Type u} {A : Type} {K : Type x} {B : Type w} [Worlds W A] [Leaf K B] [LeafLe W K]

open Worlds (dead dead_mono)

variable {w : W} {σ σ₁ σ₂ τ τ₁ τ₂ C C' P P' : Share A K B} {σs τs : List (Share A K B)} {a b : A}
  {L L' : Layout B}

section Rules
variable {w v : W} {σ σ' τ T F C C' P P' : Share A K B} {σs τs : List (Share A K B)} {a a' b b' : A}
  {t : B} {L : Layout B}

theorem le_ptr (h : w ⊩ σ ≤ τ)
    (hp : τ.pinOf = Option.none ∨ σ.pinOf = τ.pinOf := by first | exact .inl rfl | exact .inr rfl | simp) :
    w ⊩ .ptr t σ ≤ .ptr t τ :=
  le_iff.2 fun v hv => ⟨by
      rw [Share.hd_ptr, Share.hd_ptr]; exact (Head.match_ptr' rfl).2 (.inl ⟨_, rfl, hp, .inl (le_mono h hv)⟩),
    .inr ⟨rfl, hp, .inl (leR_mono (leR_of_le h) hv)⟩, fun o ho => by simp only [Share.duesG_ptr, Share.duesUnder_ptr] at ho ⊢; exact le_duesG h hv ho⟩

theorem val_le_val_iff {k k' : K} : w ⊩ .val k ≤ .val k' ↔ LeafLe.le w k k' := by
  refine ⟨fun h => ?_, fun h => le_iff.2 fun _ hv =>
    ⟨by rw [Share.hd_val, Share.hd_val]; exact (Head.match_val' rfl).2 ⟨_, rfl, LeafLe.mono hv h⟩,
      .inr (LeafLe.mono hv h), by simp⟩⟩
  obtain ⟨_, e, hk⟩ := (Head.match_val' rfl).1 (le_match h le_rfl)
  cases e; exact hk

/-- Below a borrow whose content is due: what is below its continuation. -/
theorem le_edit_dead (ha : dead w a) (h : w ⊩ τ ≤ σ) : w ⊩ τ ≤ .life (.edit C P) a σ :=
  le_iff.2 fun v hv => ⟨by rw [Share.hd_dead (dead_mono hv ha)]; exact le_match h hv,
    by rw [Share.hdR_life (by simp)]; simp only [dead_mono hv ha, ↓reduceIte]; exact le_matchR h hv,
    fun o ho => (le_duesG h hv ho).mono fun _ h' => Share.duesUnder_cont h'⟩

end Rules

section Shared
variable {T T' : Share A K B} {t : B} {x : Nat}

/-- A reader may be shortened: `a'` dies no later than `a`. -/
theorem le_reader (h : w ⊩ T ≤ʳ T') (hab : ∀ v, w ≤ v → dead v a → dead v b) :
    w ⊩ .ptr t (.life (.read T) a (.none L)) ≤ .ptr t (.life (.read T') b (.none L)) := by
  refine le_ptr (le_iff.2 fun v hv => ⟨?_, ?_, fun o ho => by simp at ho⟩)
  rotate_left
  · rw [Share.hdR_life (by simp), Share.hdR_life (by simp)]
    cases hb : dead v b
    · have ha : dead v a = false := by
        cases ha : dead v a
        · rfl
        · simpa [hb] using hab v hv ha
      simp only [ha, Bool.false_eq_true, ↓reduceIte, Access.headR, Access.head]
      exact .inr ⟨rfl, leR_mono h hv⟩
    · simp only [↓reduceIte]
      exact .inl ⟨by simp [Share.hdR, Head.hollow], by split_ifs <;> simp [Share.hdR, Head.layout]⟩
  cases hb : dead v b
  · have ha : dead v a = false := by
      cases ha : dead v a
      · rfl
      · simpa [hb] using hab v hv ha
    rw [Share.hd_alive ha, Share.hd_alive hb]
    exact (Head.match_read' rfl).2 ⟨T, rfl, leR_mono h hv⟩
  · rw [Share.hd_dead hb, show (Share.none L : Share A K B).hd (dead v) = .none L by simp [Share.hd],
      Head.match_none, Share.layout_hd]; rfl

section Nom
variable {b : B} {ats : List A} {σs : List (Share A K B)}

/-- A declared type and its unfolding are equivalent. -/
theorem nom_le_unfold : w ⊩ .nom b kc ats σs ≤ .variant b (Leaf.unfold b kc ats σs) :=
  le_iff.2 fun v hv => by
    rw [Share.hd_nom, Share.hdR_nom]
    exact ⟨(le_iff.1 (le_refl w _) v hv).1, (le_iff.1 (le_refl w _) v hv).2.1, fun ⟨_, _⟩ ho => Chain.of_mem (le_refl v)
      (by simp only [Share.mem_duesG_nom] at ho; exact Share.duesUnder_self (by simpa using ho))⟩

theorem unfold_le_nom : w ⊩ .variant b (Leaf.unfold b kc ats σs) ≤ .nom b kc ats σs :=
  le_iff.2 fun v hv => by
    rw [Share.hd_nom, Share.hdR_nom]
    exact ⟨(le_iff.1 (le_refl w _) v hv).1, (le_iff.1 (le_refl w _) v hv).2.1, fun ⟨_, _⟩ ho => Chain.of_mem (le_refl v)
      (by simp only [Share.mem_duesG_variant] at ho; exact Share.duesUnder_self (by simpa using ho))⟩

theorem nom_leR_unfold : w ⊩ .nom b kc ats σs ≤ʳ .variant b (Leaf.unfold b kc ats σs) :=
  leR_of_le nom_le_unfold

end Nom

/-- A reader does not see a lender. -/
theorem show_leR : w ⊩ .life .show a σ ≤ʳ σ :=
  leR_iff.2 fun v hv => by rw [Share.hdR_show]; exact leR_iff.1 (leR_refl w σ) v hv

theorem leR_show : w ⊩ σ ≤ʳ .life .show a σ :=
  leR_iff.2 fun v hv => by rw [Share.hdR_show]; exact leR_iff.1 (leR_refl w σ) v hv

theorem le_pin : w ⊩ σ ≤ .pin x σ :=
  le_iff.2 fun v hv => by simpa using le_iff.1 (le_refl w σ) v hv

theorem unpin_le : ∀ σ : Share A K B, w ⊩ σ.unpin ≤ σ
  | .pin _ σ => le_trans (unpin_le σ) le_pin
  | .val _ | .empty _ | .tuple _ | .variant _ _ | .ptr _ _ | .none _ | .life _ _ _ | .nom _ _ _ _ | .fn _ _ _ => le_refl _ _

end Shared

section Rename

variable {A₀ : Type} {f g : A₀ → A} {σ τ : Share A₀ K B}

omit [Worlds W A] [LeafLe W K] in
theorem Head.silent_map (d : A → Bool) (h : Head A₀ K B) : (h.map f).silent d = h.silent (d ∘ f) := by
  cases h <;> simp [Head.map, Head.silent, Share.hollow_map]

theorem Head.matchS_map_imp {le₁ le₂ : Rel W A K B} {v : W} {f₁ f₂ g₁ g₂ : A₀ → A}
    (hf' : ∀ u, v ≤ u → ∀ a, dead u (f₁ a) = dead u (f₂ a))
    (hg' : ∀ u, v ≤ u → ∀ a, dead u (g₁ a) = dead u (g₂ a))
    (Hfg : ∀ C P : Share A₀ K B, le₁ v (C.map f₁) (P.map g₁) → le₂ v (C.map f₂) (P.map g₂))
    (h k : Head A₀ K B) :
    (h.map f₁).MatchS le₁ v (k.map g₁) → (h.map f₂).MatchS le₂ v (k.map g₂) := by
  intro m
  have eg : dead v ∘ g₁ = dead v ∘ g₂ := funext (hg' v le_rfl)
  cases h <;> cases k <;> simp only [Head.map, Head.MatchS, Share.layout_map, Share.pinOf_map, Share.hollow_map,
    eg, Head.layout_map, Head.isAbsurd, List.forall₂_map_left_iff, List.forall₂_map_right_iff,
    List.forall_mem_map, List.mem_map, forall_exists_index, and_imp, forall_apply_eq_imp_iff₂, exists_exists_and_eq_and] at m ⊢
  all_goals first
    | exact m
    | exact ⟨m.1, FnNode.le_map hf' hg' m.2⟩
    | exact m.imp fun a b => Hfg a b
    | exact ⟨m.1, m.2.1, m.2.2.imp_left (Hfg _ _)⟩
    | exact ⟨m.1, Hfg _ _ m.2.1, m.2.2.1, Hfg _ _ m.2.2.2.1,
        fun u hu hd => by rw [← hg' u hu]; exact m.2.2.2.2 u hu (by rw [hf' u hu]; exact hd)⟩
    | exact ⟨m.1, Hfg _ _ m.2⟩
    | exact ⟨m.1, fun a ha => (m.2 a ha).imp fun _ h => ⟨h.1, h.2.1, h.2.2.imp fun a b => Hfg a b⟩⟩
    | simpa [Head.layout, Function.comp_def] using m

theorem Head.matchR_map_imp {le₁ le₂ : Rel W A K B} {v : W} {f₁ f₂ g₁ g₂ : A₀ → A}
    (hf' : ∀ u, v ≤ u → ∀ a, dead u (f₁ a) = dead u (f₂ a))
    (hg' : ∀ u, v ≤ u → ∀ a, dead u (g₁ a) = dead u (g₂ a))
    (Hfg : ∀ C P : Share A₀ K B, le₁ v (C.map f₁) (P.map g₁) → le₂ v (C.map f₂) (P.map g₂))
    (h k : Head A₀ K B) :
    (h.map f₁).MatchR le₁ v (k.map g₁) → (h.map f₂).MatchR le₂ v (k.map g₂) := by
  have eg : dead v ∘ g₁ = dead v ∘ g₂ := funext (hg' v le_rfl)
  unfold Head.MatchR
  rw [Head.hollow_map, Head.hollow_map, eg, Head.layout_map, Head.layout_map, Head.layout_map, Head.layout_map]
  exact Or.imp_right (Head.matchS_map_imp hf' hg' Hfg h k)

theorem leR_map_imp {w : W} {f₁ f₂ g₁ g₂ : A₀ → A}
    (hf : ∀ v, w ≤ v → ∀ a, dead v (f₁ a) = dead v (f₂ a))
    (hg : ∀ v, w ≤ v → ∀ a, dead v (g₁ a) = dead v (g₂ a)) {σ τ : Share A₀ K B}
    (h : w ⊩ σ.map f₁ ≤ʳ τ.map g₁) : w ⊩ σ.map f₂ ≤ʳ τ.map g₂ := by
  refine LeR.coind (fun w x y => ∃ (f₁ f₂ g₁ g₂ : A₀ → A) (σ τ : Share A₀ K B),
    (∀ v, w ≤ v → ∀ a, dead v (f₁ a) = dead v (f₂ a)) ∧ (∀ v, w ≤ v → ∀ a, dead v (g₁ a) = dead v (g₂ a)) ∧
    w ⊩ σ.map f₁ ≤ʳ τ.map g₁ ∧ x = σ.map f₂ ∧ y = τ.map g₂) ?_ ⟨f₁, f₂, g₁, g₂, σ, τ, hf, hg, h, rfl, rfl⟩
  rintro w _ _ ⟨f₁, f₂, g₁, g₂, σ, τ, hf, hg, h, rfl, rfl⟩ v hv
  have fut : ∀ {x₁ x₂ : A₀ → A}, (∀ u, w ≤ u → ∀ a, dead u (x₁ a) = dead u (x₂ a)) →
      ∀ u, v ≤ u → ∀ a, dead u (x₁ a) = dead u (x₂ a) := fun h u hu => h u (_root_.le_trans hv hu)
  have m := leR_iff.1 h v hv
  rw [Share.hdR_map, Share.hdR_map] at m ⊢
  rw [show dead v ∘ f₂ = dead v ∘ f₁ from funext fun a => (hf v hv a).symm,
    show dead v ∘ g₂ = dead v ∘ g₁ from funext fun a => (hg v hv a).symm]
  exact Head.matchR_map_imp (fut hf) (fut hg)
    (fun C P r => ⟨f₁, f₂, g₁, g₂, C, P, fut hf, fut hg, r, rfl, rfl⟩) _ _ m

theorem Head.match_map_imp {le₁ le₂ : Rel W A K B} {v : W} {f₁ f₂ g₁ g₂ : A₀ → A}
    (hf' : ∀ u, v ≤ u → ∀ a, dead u (f₁ a) = dead u (f₂ a))
    (hg' : ∀ u, v ≤ u → ∀ a, dead u (g₁ a) = dead u (g₂ a))
    (Hfg : ∀ C P : Share A₀ K B, le₁ v (C.map f₁) (P.map g₁) → le₂ v (C.map f₂) (P.map g₂))
    (Hgf : ∀ C P : Share A₀ K B, le₁ v (C.map g₁) (P.map f₁) → le₂ v (C.map g₂) (P.map f₂))
    (h k : Head A₀ K B) :
    (h.map f₁).Match le₁ v (k.map g₁) → (h.map f₂).Match le₂ v (k.map g₂) := by
  intro m
  by_cases hab : h.isAbsurd
  · obtain ⟨L, rfl⟩ := Head.isAbsurd_iff.1 hab
    change (Head.absurd L).Match le₁ v (k.map g₁) at m
    change (Head.absurd L).Match le₂ v (k.map g₂)
    rw [Head.absurd_match, Head.layout_map] at m ⊢; exact m
  replace hab := Bool.eq_false_iff.2 hab
  have hab₁ : (h.map f₁).isAbsurd = false := by cases h <;> simp_all [Head.map, Head.isAbsurd]
  have hab₂ : (h.map f₂).isAbsurd = false := by cases h <;> simp_all [Head.map, Head.isAbsurd]
  have ef : dead v ∘ f₁ = dead v ∘ f₂ := funext (hf' v le_rfl)
  have eg : dead v ∘ g₁ = dead v ∘ g₂ := funext (hg' v le_rfl)
  have hc : (h.map f₁).complete (dead v) = (h.map f₂).complete (dead v) := by
    rw [Head.complete_map, Head.complete_map, ef]
  have hn : ∀ τ : Share A₀ K B, (τ.map g₁).silent (dead v) = (τ.map g₂).silent (dead v) :=
    fun τ => by rw [Share.silent_map, Share.silent_map, eg]
  cases k with
  | «show» T L =>
    change (h.map f₁).Match le₁ v (.show (T.map g₁) L) at m
    change (h.map f₂).Match le₂ v (.show (T.map g₂) L)
    simp only [Head.match_show' hab₁, Head.match_show' hab₂, Head.layout_map, Head.silent_map,
      Share.hollow_map, ef, eg] at m ⊢
    exact m
  | read T L =>
    change (h.map f₁).Match le₁ v (.read (T.map g₁) L) at m
    change (h.map f₂).Match le₂ v (.read (T.map g₂) L)
    rw [Head.match_read' hab₁] at m; rw [Head.match_read' hab₂]
    cases h with
    | read T₀ L₀ =>
      simp only [Head.map, Head.read.injEq] at m ⊢
      obtain ⟨_, ⟨rfl, rfl⟩, r⟩ := m
      exact ⟨_, ⟨rfl, rfl⟩, leR_map_imp hf' hg' r⟩
    | _ => simp_all [Head.map, Head.isAbsurd]
  | val k' => cases h <;> simp_all [Head.map, Head.isAbsurd]
  | fn n' as' b' =>
    change (h.map f₁).Match le₁ v (.fn n' (as'.map g₁) b') at m
    change (h.map f₂).Match le₂ v (.fn n' (as'.map g₂) b')
    rw [Head.match_fn' hab₁] at m; rw [Head.match_fn' hab₂]
    cases h with
    | fn n as b =>
      simp only [Head.map, Head.fn.injEq] at m ⊢
      obtain ⟨_, _, ⟨rfl, rfl, rfl⟩, r⟩ := m
      exact ⟨_, _, ⟨rfl, rfl, rfl⟩, FnNode.le_map hf' hg' r⟩
    | _ => (try simp [Head.isAbsurd] at hab) <;> simp [Head.map] at m
  | absurd L => cases h <;> simp_all [Head.map, Head.isAbsurd]
  | empty L =>
    change (h.map f₁).Match le₁ v (.empty L) at m
    change (h.map f₂).Match le₂ v (.empty L)
    simp only [Head.match_empty, hc, Head.layout_map] at m ⊢; exact m
  | none L =>
    change (h.map f₁).Match le₁ v (.none L) at m
    change (h.map f₂).Match le₂ v (.none L)
    simp only [Head.match_none, Head.layout_map] at m ⊢; exact m
  | tuple τs =>
    change (h.map f₁).Match le₁ v (.tuple (τs.map (Share.map g₁))) at m
    change (h.map f₂).Match le₂ v (.tuple (τs.map (Share.map g₂)))
    rw [Head.match_tuple' hab₁] at m; rw [Head.match_tuple' hab₂]
    cases h <;> (try simp [Head.isAbsurd] at hab) <;> simp only [Head.map, reduceCtorEq, false_and,
      exists_false, Head.tuple.injEq, exists_eq_left', List.forall₂_map_left_iff,
      List.forall₂_map_right_iff] at m ⊢
    exact m.imp fun a b => Hfg a b
  | variant b alts' =>
    change (h.map f₁).Match le₁ v (.variant b (alts'.map fun a => (a.1, a.2.map (Share.map g₁)))) at m
    change (h.map f₂).Match le₂ v (.variant b (alts'.map fun a => (a.1, a.2.map (Share.map g₂))))
    rw [Head.match_variant' hab₁] at m; rw [Head.match_variant' hab₂]
    cases h with
    | variant b₀ alts =>
      simp only [Head.map, Head.variant.injEq] at m ⊢
      obtain ⟨_, ⟨rfl, rfl⟩, m⟩ := m
      refine ⟨_, ⟨rfl, rfl⟩, fun a ha => ?_⟩
      obtain ⟨a₀, ha₀, rfl⟩ := List.mem_map.1 ha
      obtain ⟨a', ha', e, hf⟩ := m _ (List.mem_map_of_mem ha₀)
      obtain ⟨a₀', ha₀', rfl⟩ := List.mem_map.1 ha'
      refine ⟨_, List.mem_map_of_mem ha₀', e, ?_⟩
      rw [List.forall₂_map_left_iff, List.forall₂_map_right_iff] at hf ⊢
      exact hf.imp fun a b => Hfg a b
    | _ => (try simp [Head.isAbsurd] at hab) <;> simp [Head.map] at m
  | ptr b τ =>
    change (h.map f₁).Match le₁ v (.ptr b (τ.map g₁)) at m
    change (h.map f₂).Match le₂ v (.ptr b (τ.map g₂))
    simp only [Head.match_ptr' hab₁, Head.match_ptr' hab₂, hc, hn τ, Head.layout_map, Share.layout_map,
      Share.pinOf_map] at m ⊢
    refine m.imp_left ?_
    cases h with
    | ptr b₀ σ₀ =>
      simp only [Head.map, Head.ptr.injEq] at m ⊢
      rintro ⟨_, ⟨rfl, rfl⟩, p, r⟩
      refine ⟨_, ⟨rfl, rfl⟩, by simpa [Share.pinOf_map] using p, r.imp (Hfg _ _) ?_⟩
      rintro ⟨hn', hl⟩
      exact ⟨hn', by simpa [Share.layout_map] using hl⟩
    | _ => simp [Head.map]
  | edit C' P' a' σ' L' =>
    change (h.map f₁).Match le₁ v (.edit (C'.map g₁) (P'.map g₁) (g₁ a') (σ'.map g₁) L') at m
    change (h.map f₂).Match le₂ v (.edit (C'.map g₂) (P'.map g₂) (g₂ a') (σ'.map g₂) L')
    rw [Head.match_edit' hab₁] at m; rw [Head.match_edit' hab₂]
    cases h with
    | edit C P a σ L =>
      simp only [Head.map, Head.edit.injEq] at m ⊢
      obtain ⟨_, _, _, _, ⟨rfl, rfl, rfl, rfl, rfl⟩, h1, h2, h3, h4⟩ := m
      exact ⟨_, _, _, _, ⟨rfl, rfl, rfl, rfl, rfl⟩, Hfg C C' h1, Hgf P' P h2, Hfg σ σ' h3,
        fun u hu hd => by rw [← hg' u hu]; exact h4 u hu (by rw [hf' u hu]; exact hd)⟩
    | _ => simp_all [Head.map, Head.isAbsurd]

omit [Worlds W A] [LeafLe W K] [Leaf K B] in
@[simp] theorem Share.isNone_map {f : A₀ → A} (σ : Share A₀ K B) : (σ.map f).isNone = σ.isNone := by
  cases σ <;> rfl

variable {w : W} {f g : A₀ → A} {σ τ : Share A₀ K B}

end Rename

end BorrowCheck.BL
