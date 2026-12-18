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

/-- A declared type with no existential constructors and its plain unfolding are equivalent. -/
theorem nom_le_unfold (hz : NomAlt.allZero (Leaf.unfoldEx b kc ats σs) = true) :
    w ⊩ .nom b kc ats σs ≤ .variant b (Leaf.unfold b kc ats σs) :=
  le_iff.2 fun v hv => by
    rw [Share.hd_nom hz, Share.hdR_nom hz]
    refine ⟨(le_iff.1 (le_refl w _) v hv).1, (le_iff.1 (le_refl w _) v hv).2.1, fun ⟨g, o⟩ ho => Chain.of_mem (le_refl v) ?_⟩
    simp only [Share.mem_duesG_nom] at ho
    obtain ⟨alt, γs, j, σ, g', halt, hj, hσ, rfl⟩ := ho
    have h0 : alt.exCount = 0 := NomAlt.allZero_iff.1 hz alt halt
    rw [NomAlt.inst_zero h0] at hj
    exact Share.duesUnder_self (Share.mem_duesG_variant.2
      ⟨alt.tag, alt.inst0 h0, j, σ, g', NomAlt.mem_toPlain_iff.2 ⟨alt, halt, h0, rfl⟩, hj, hσ, rfl⟩)

theorem unfold_le_nom (hz : NomAlt.allZero (Leaf.unfoldEx b kc ats σs) = true) :
    w ⊩ .variant b (Leaf.unfold b kc ats σs) ≤ .nom b kc ats σs :=
  le_iff.2 fun v hv => by
    rw [Share.hd_nom hz, Share.hdR_nom hz]
    refine ⟨(le_iff.1 (le_refl w _) v hv).1, (le_iff.1 (le_refl w _) v hv).2.1, fun ⟨g, o⟩ ho => Chain.of_mem (le_refl v) ?_⟩
    simp only [Share.mem_duesG_variant] at ho
    obtain ⟨n, τs, j, σ, g', ha, hj, hσ, rfl⟩ := ho
    obtain ⟨alt, halt, h0, e⟩ := NomAlt.mem_toPlain_iff.1 ha
    cases e
    rw [NomAlt.inst0] at hj
    exact Share.duesUnder_self (Share.mem_duesG_nom.2 ⟨alt, fun i => (h0 ▸ i).elim0, j, σ, g', halt, hj, hσ, rfl⟩)

theorem nom_leR_unfold (hz : NomAlt.allZero (Leaf.unfoldEx b kc ats σs) = true) :
    w ⊩ .nom b kc ats σs ≤ʳ .variant b (Leaf.unfold b kc ats σs) :=
  leR_of_le (nom_le_unfold hz)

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
  | .val _ | .empty _ | .tuple _ | .variant _ _ | .ptr _ _ | .none _ | .life _ _ _ | .nom _ _ _ _ | .fn _ _ _ | .ex _ _ => le_refl _ _

end Shared

section Rename

variable {A₀ : Type} {f g : A₀ → A} {σ τ : Share A₀ K B}

omit [Worlds W A] [LeafLe W K] in
theorem Head.silent_map (d : A → Bool) (h : Head A₀ K B) : (h.map f).silent d = h.silent (d ∘ f) := by
  cases h <;> simp [Head.map, Head.silent, Share.hollow_map]

theorem FnNode.le_map' {A₁ A₂ : Type} {v : W} {f₁ f₂ : A₁ → A} {g₁ g₂ : A₂ → A}
    (hf : ∀ u, v ≤ u → ∀ a, dead u (f₁ a) = dead u (f₂ a))
    (hg : ∀ u, v ≤ u → ∀ a, dead u (g₁ a) = dead u (g₂ a))
    {n n' : FnNode K} {as : List A₁} {as' : List A₂} (m : FnNode.Le v n (as.map f₁) n' (as'.map g₁)) :
    FnNode.Le v n (as.map f₂) n' (as'.map g₂) := by
  have ef := AtomsEq.map hf as
  have eg := AtomsEq.map hg as'
  cases n <;> cases n' <;> simp only [FnNode.Le] at m ⊢
  · exact ⟨m.1, ef.symm.trans (m.2.trans eg)⟩
  · exact FnServe.serves_atoms ef eg m
  · exact fun k₀ as₀ s => FnServe.serves_atoms (AtomsEq.refl v _) eg
      (m k₀ as₀ (FnServe.serves_atoms (AtomsEq.refl v _) ef.symm s))

theorem Head.matchS_map_imp {A₁ A₂ : Type} {le₁ le₂ : Rel W A K B} {v : W}
    {f₁ f₂ : A₁ → A} {g₁ g₂ : A₂ → A}
    (hf' : ∀ u, v ≤ u → ∀ a, dead u (f₁ a) = dead u (f₂ a))
    (hg' : ∀ u, v ≤ u → ∀ a, dead u (g₁ a) = dead u (g₂ a))
    (Hfg : ∀ {B₁ B₂ : Type} (p₁ p₂ : B₁ → A) (q₁ q₂ : B₂ → A),
      (∀ u, v ≤ u → ∀ a, dead u (p₁ a) = dead u (p₂ a)) →
      (∀ u, v ≤ u → ∀ a, dead u (q₁ a) = dead u (q₂ a)) →
      ∀ (C : Share B₁ K B) (P : Share B₂ K B),
        le₁ v (C.map p₁) (P.map q₁) → le₂ v (C.map p₂) (P.map q₂))
    (h : Head A₁ K B) (k : Head A₂ K B) :
    (h.map f₁).MatchS le₁ v (k.map g₁) → (h.map f₂).MatchS le₂ v (k.map g₂) := by
  intro m
  have eg : dead v ∘ g₁ = dead v ∘ g₂ := funext (hg' v le_rfl)
  have hElim : ∀ {B : Type} {m : Nat} (γs : Fin m → A) {p₁ p₂ : B → A},
      (∀ u, v ≤ u → ∀ a, dead u (p₁ a) = dead u (p₂ a)) →
      ∀ u, v ≤ u → ∀ x : Fin m ⊕ B, dead u (Sum.elim γs p₁ x) = dead u (Sum.elim γs p₂ x) := by
    intro B m γs p₁ p₂ hp u hu x; cases x with | inl _ => rfl | inr a => exact hp u hu a
  cases h <;> cases k <;> simp only [Head.map, Head.MatchS, Share.layout_map, Share.pinOf_map, Share.hollow_map,
    eg, Head.isAbsurd, List.forall₂_map_left_iff, List.forall₂_map_right_iff,
    List.mem_map, forall_exists_index, and_imp, forall_apply_eq_imp_iff₂, exists_exists_and_eq_and] at m ⊢
  case fn.fn => exact ⟨m.1, FnNode.le_map' hf' hg' m.2⟩
  case tuple.tuple => exact m.imp fun a b => Hfg f₁ f₂ g₁ g₂ hf' hg' a b
  case ptr.ptr => exact ⟨m.1, m.2.1, m.2.2.imp_left (Hfg f₁ f₂ g₁ g₂ hf' hg' _ _)⟩
  case edit.edit =>
    exact ⟨m.1, Hfg f₁ f₂ g₁ g₂ hf' hg' _ _ m.2.1, m.2.2.1, Hfg f₁ f₂ g₁ g₂ hf' hg' _ _ m.2.2.2.1,
      fun u hu hd => by rw [← hg' u hu]; exact m.2.2.2.2 u hu (by rw [hf' u hu]; exact hd)⟩
  case read.read => exact ⟨m.1, Hfg f₁ f₂ g₁ g₂ hf' hg' _ _ m.2⟩
  case variant.variant =>
    exact ⟨m.1, fun a ha => (m.2 a ha).imp fun _ h => ⟨h.1, h.2.1, h.2.2.imp fun a b => Hfg f₁ f₂ g₁ g₂ hf' hg' a b⟩⟩
  case ex.ex =>
    rename_i as _ _ as' _ _
    exact ⟨m.1, (AtomsEq.map hf' as).symm.trans (m.2.1.trans (AtomsEq.map hg' as')),
      fun a ha => (m.2.2 a ha).imp fun _ h => ⟨h.1, h.2.1, h.2.2.imp fun a b => Hfg f₁ f₂ g₁ g₂ hf' hg' a b⟩⟩
  case ex.nom =>
    rename_i as _ _ _ _
    refine ⟨m.1, fun a ha => ?_⟩
    obtain ⟨alt, halt, e, hlen, hpos, γs, has, hf⟩ := m.2 a ha
    refine ⟨alt, halt, e, by simpa using hlen, hpos, γs, (AtomsEq.map hf' as).symm.trans has, ?_⟩
    rw [NomAlt.inst_map] at hf ⊢
    rw [List.forall₂_map_right_iff] at hf ⊢
    exact hf.imp fun x y => Hfg f₁ f₂ (Sum.elim γs g₁) (Sum.elim γs g₂) hf' (hElim γs hg') x y
  case variant.nom =>
    refine ⟨m.1, fun a ha => ?_⟩
    obtain ⟨alt, halt, e, h0, hf⟩ := m.2 a ha
    refine ⟨alt, halt, e, h0, ?_⟩
    rw [NomAlt.inst0_map] at hf ⊢
    rw [List.forall₂_map_right_iff] at hf ⊢
    exact hf.imp fun x y => Hfg f₁ f₂ g₁ g₂ hf' hg' x y
  case nom.nom =>
    refine ⟨m.1, fun alt halt => ?_⟩
    obtain ⟨alt', halt', e, hm, hf⟩ := m.2 alt halt
    refine ⟨alt', halt', e, hm, fun γs => ?_⟩
    have h1 := hf γs
    rw [NomAlt.inst_map, NomAlt.inst_map, List.forall₂_map_left_iff, List.forall₂_map_right_iff] at h1 ⊢
    exact h1.imp fun x y => Hfg (Sum.elim γs f₁) (Sum.elim γs f₂) (Sum.elim (hm ▸ γs) g₁) (Sum.elim (hm ▸ γs) g₂)
      (hElim γs hf') (hElim (hm ▸ γs) hg') x y
  all_goals first | exact m | (simp [Head.layout, Function.comp_def] at m ⊢; exact m) | simp [Head.layout, Function.comp_def] at m

theorem Head.matchR_map_imp {A₁ A₂ : Type} {le₁ le₂ : Rel W A K B} {v : W}
    {f₁ f₂ : A₁ → A} {g₁ g₂ : A₂ → A}
    (hf' : ∀ u, v ≤ u → ∀ a, dead u (f₁ a) = dead u (f₂ a))
    (hg' : ∀ u, v ≤ u → ∀ a, dead u (g₁ a) = dead u (g₂ a))
    (Hfg : ∀ {B₁ B₂ : Type} (p₁ p₂ : B₁ → A) (q₁ q₂ : B₂ → A),
      (∀ u, v ≤ u → ∀ a, dead u (p₁ a) = dead u (p₂ a)) →
      (∀ u, v ≤ u → ∀ a, dead u (q₁ a) = dead u (q₂ a)) →
      ∀ (C : Share B₁ K B) (P : Share B₂ K B),
        le₁ v (C.map p₁) (P.map q₁) → le₂ v (C.map p₂) (P.map q₂))
    (h : Head A₁ K B) (k : Head A₂ K B) :
    (h.map f₁).MatchR le₁ v (k.map g₁) → (h.map f₂).MatchR le₂ v (k.map g₂) := by
  have eg : dead v ∘ g₁ = dead v ∘ g₂ := funext (hg' v le_rfl)
  unfold Head.MatchR
  rw [Head.hollow_map, Head.hollow_map, eg, Head.layout_map, Head.layout_map, Head.layout_map, Head.layout_map]
  exact Or.imp_right (Head.matchS_map_imp hf' hg' Hfg h k)

theorem leR_map_imp' {A₁ A₂ : Type} {w : W} {f₁ f₂ : A₁ → A} {g₁ g₂ : A₂ → A}
    (hf : ∀ v, w ≤ v → ∀ a, dead v (f₁ a) = dead v (f₂ a))
    (hg : ∀ v, w ≤ v → ∀ a, dead v (g₁ a) = dead v (g₂ a)) {σ : Share A₁ K B} {τ : Share A₂ K B}
    (h : w ⊩ σ.map f₁ ≤ʳ τ.map g₁) : w ⊩ σ.map f₂ ≤ʳ τ.map g₂ := by
  refine LeR.coind (fun w x y => ∃ (B₁ B₂ : Type) (f₁ f₂ : B₁ → A) (g₁ g₂ : B₂ → A) (σ : Share B₁ K B) (τ : Share B₂ K B),
    (∀ v, w ≤ v → ∀ a, dead v (f₁ a) = dead v (f₂ a)) ∧ (∀ v, w ≤ v → ∀ a, dead v (g₁ a) = dead v (g₂ a)) ∧
    w ⊩ σ.map f₁ ≤ʳ τ.map g₁ ∧ x = σ.map f₂ ∧ y = τ.map g₂) ?_ ⟨A₁, A₂, f₁, f₂, g₁, g₂, σ, τ, hf, hg, h, rfl, rfl⟩
  rintro w _ _ ⟨B₁, B₂, f₁, f₂, g₁, g₂, σ, τ, hf, hg, h, rfl, rfl⟩ v hv
  have fut : ∀ {C : Type} {x₁ x₂ : C → A}, (∀ u, w ≤ u → ∀ a, dead u (x₁ a) = dead u (x₂ a)) →
      ∀ u, v ≤ u → ∀ a, dead u (x₁ a) = dead u (x₂ a) := fun h u hu => h u (_root_.le_trans hv hu)
  have m := leR_iff.1 h v hv
  rw [Share.hdR_map, Share.hdR_map] at m ⊢
  rw [show dead v ∘ f₂ = dead v ∘ f₁ from funext fun a => (hf v hv a).symm,
    show dead v ∘ g₂ = dead v ∘ g₁ from funext fun a => (hg v hv a).symm]
  exact Head.matchR_map_imp (fut hf) (fut hg)
    (fun p₁ p₂ q₁ q₂ hp hq C P r => ⟨_, _, p₁, p₂, q₁, q₂, C, P, hp, hq, r, rfl, rfl⟩) _ _ m

theorem leR_map_imp {w : W} {f₁ f₂ g₁ g₂ : A₀ → A}
    (hf : ∀ v, w ≤ v → ∀ a, dead v (f₁ a) = dead v (f₂ a))
    (hg : ∀ v, w ≤ v → ∀ a, dead v (g₁ a) = dead v (g₂ a)) {σ τ : Share A₀ K B}
    (h : w ⊩ σ.map f₁ ≤ʳ τ.map g₁) : w ⊩ σ.map f₂ ≤ʳ τ.map g₂ :=
  leR_map_imp' hf hg h

theorem Head.match_map_imp {A₁ A₂ : Type} {le₁ le₂ : Rel W A K B} {v : W}
    {f₁ f₂ : A₁ → A} {g₁ g₂ : A₂ → A}
    (hf' : ∀ u, v ≤ u → ∀ a, dead u (f₁ a) = dead u (f₂ a))
    (hg' : ∀ u, v ≤ u → ∀ a, dead u (g₁ a) = dead u (g₂ a))
    (Hfg : ∀ {B₁ B₂ : Type} (p₁ p₂ : B₁ → A) (q₁ q₂ : B₂ → A),
      (∀ u, v ≤ u → ∀ a, dead u (p₁ a) = dead u (p₂ a)) →
      (∀ u, v ≤ u → ∀ a, dead u (q₁ a) = dead u (q₂ a)) →
      ∀ (C : Share B₁ K B) (P : Share B₂ K B),
        le₁ v (C.map p₁) (P.map q₁) → le₂ v (C.map p₂) (P.map q₂))
    (h : Head A₁ K B) (k : Head A₂ K B) :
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
  have hc : (h.map f₁).complete (dead v) = (h.map f₂).complete (dead v) :=
    propext (Head.complete_map_eq ef h)
  have hn : ∀ τ : Share A₂ K B, (τ.map g₁).silent (dead v) = (τ.map g₂).silent (dead v) :=
    fun τ => by rw [Share.silent_map, Share.silent_map, eg]
  have hElim : ∀ {B : Type} {m : Nat} (γs : Fin m → A) {p₁ p₂ : B → A},
      (∀ u, v ≤ u → ∀ a, dead u (p₁ a) = dead u (p₂ a)) →
      ∀ u, v ≤ u → ∀ x : Fin m ⊕ B, dead u (Sum.elim γs p₁ x) = dead u (Sum.elim γs p₂ x) := by
    intro B m γs p₁ p₂ hp u hu x; cases x with | inl _ => rfl | inr a => exact hp u hu a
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
      exact ⟨_, ⟨rfl, rfl⟩, leR_map_imp' hf' hg' r⟩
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
      exact ⟨_, _, ⟨rfl, rfl, rfl⟩, FnNode.le_map' hf' hg' r⟩
    | _ => obtain ⟨_, _, e, -⟩ := m; simp [Head.map] at e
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
    exact m.imp fun a b => Hfg f₁ f₂ g₁ g₂ hf' hg' a b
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
      exact hf.imp fun a b => Hfg f₁ f₂ g₁ g₂ hf' hg' a b
    | _ => obtain ⟨_, e, -⟩ := m; simp [Head.map] at e
  | ex as' b alts' =>
    change (h.map f₁).Match le₁ v (.ex (as'.map g₁) b (alts'.map fun a => (a.1, a.2.map (Share.map g₁)))) at m
    change (h.map f₂).Match le₂ v (.ex (as'.map g₂) b (alts'.map fun a => (a.1, a.2.map (Share.map g₂))))
    rw [Head.match_ex' hab₁] at m; rw [Head.match_ex' hab₂]
    cases h with
    | ex as b₀ alts =>
      simp only [Head.map, Head.ex.injEq] at m ⊢
      obtain ⟨_, _, ⟨rfl, rfl, rfl⟩, has, m⟩ := m
      refine ⟨_, _, ⟨rfl, rfl, rfl⟩, (AtomsEq.map hf' as).symm.trans (has.trans (AtomsEq.map hg' as')), fun a ha => ?_⟩
      obtain ⟨a₀, ha₀, rfl⟩ := List.mem_map.1 ha
      obtain ⟨a', ha', e, hf⟩ := m _ (List.mem_map_of_mem ha₀)
      obtain ⟨a₀', ha₀', rfl⟩ := List.mem_map.1 ha'
      refine ⟨_, List.mem_map_of_mem ha₀', e, ?_⟩
      rw [List.forall₂_map_left_iff, List.forall₂_map_right_iff] at hf ⊢
      exact hf.imp fun a b => Hfg f₁ f₂ g₁ g₂ hf' hg' a b
    | _ => obtain ⟨_, _, e, -⟩ := m; simp [Head.map] at e
  | nom b nalts' =>
    change (h.map f₁).Match le₁ v (.nom b (nalts'.map (NomAlt.map g₁))) at m
    change (h.map f₂).Match le₂ v (.nom b (nalts'.map (NomAlt.map g₂)))
    rw [Head.match_nom' hab₁] at m; rw [Head.match_nom' hab₂]
    cases h with
    | ex as b₀ alts =>
      simp only [Head.map, Head.ex.injEq, reduceCtorEq, false_and, exists_false, or_false] at m ⊢
      obtain ⟨_, _, ⟨rfl, rfl, rfl⟩, m⟩ := m
      refine ⟨_, _, ⟨rfl, rfl, rfl⟩, fun a ha => ?_⟩
      obtain ⟨a₀, ha₀, rfl⟩ := List.mem_map.1 ha
      obtain ⟨alt', halt', e, hlen, hpos, γs, has, hf⟩ := m _ (List.mem_map_of_mem ha₀)
      obtain ⟨alt₀, halt₀, rfl⟩ := List.mem_map.1 halt'
      refine ⟨alt₀.map g₂, List.mem_map_of_mem halt₀, e, by simpa using hlen, hpos, γs,
        (AtomsEq.map hf' as).symm.trans has, ?_⟩
      rw [NomAlt.inst_map] at hf ⊢
      rw [List.forall₂_map_left_iff, List.forall₂_map_right_iff] at hf ⊢
      exact hf.imp fun x y => Hfg f₁ f₂ (Sum.elim γs g₁) (Sum.elim γs g₂) hf' (hElim γs hg') x y
    | variant b₀ alts =>
      simp only [Head.map, Head.variant.injEq, reduceCtorEq, false_and, exists_false, false_or, or_false] at m ⊢
      obtain ⟨_, ⟨rfl, rfl⟩, m⟩ := m
      refine ⟨_, ⟨rfl, rfl⟩, fun a ha => ?_⟩
      obtain ⟨a₀, ha₀, rfl⟩ := List.mem_map.1 ha
      obtain ⟨alt', halt', e, h0, hf⟩ := m _ (List.mem_map_of_mem ha₀)
      obtain ⟨alt₀, halt₀, rfl⟩ := List.mem_map.1 halt'
      refine ⟨alt₀.map g₂, List.mem_map_of_mem halt₀, e, h0, ?_⟩
      rw [NomAlt.inst0_map] at hf ⊢
      rw [List.forall₂_map_left_iff, List.forall₂_map_right_iff] at hf ⊢
      exact hf.imp fun x y => Hfg f₁ f₂ g₁ g₂ hf' hg' x y
    | nom b₀ nalts =>
      simp only [Head.map, Head.nom.injEq, reduceCtorEq, false_and, exists_false, false_or] at m ⊢
      obtain ⟨_, ⟨rfl, rfl⟩, m⟩ := m
      refine ⟨_, ⟨rfl, rfl⟩, fun alt halt => ?_⟩
      obtain ⟨alt₀, halt₀, rfl⟩ := List.mem_map.1 halt
      obtain ⟨alt', halt', e, hm, hf⟩ := m _ (List.mem_map_of_mem halt₀)
      obtain ⟨alt₀', halt₀', rfl⟩ := List.mem_map.1 halt'
      refine ⟨alt₀'.map g₂, List.mem_map_of_mem halt₀', e, hm, fun γs => ?_⟩
      have h1 := hf γs
      rw [NomAlt.inst_map, NomAlt.inst_map, List.forall₂_map_left_iff, List.forall₂_map_right_iff] at h1 ⊢
      exact h1.imp fun x y => Hfg (Sum.elim γs f₁) (Sum.elim γs f₂) (Sum.elim (hm ▸ γs) g₁) (Sum.elim (hm ▸ γs) g₂)
        (hElim γs hf') (hElim (hm ▸ γs) hg') x y
    | _ =>
      rcases m with ⟨_, _, e, -⟩ | ⟨_, e, -⟩ | ⟨_, e, -⟩ <;> simp [Head.map] at e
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
      refine ⟨_, ⟨rfl, rfl⟩, by simpa [Share.pinOf_map] using p, r.imp (Hfg f₁ f₂ g₁ g₂ hf' hg' _ _) ?_⟩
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
      exact ⟨_, _, _, _, ⟨rfl, rfl, rfl, rfl, rfl⟩, Hfg f₁ f₂ g₁ g₂ hf' hg' C C' h1,
        Hfg g₁ g₂ f₁ f₂ hg' hf' P' P h2, Hfg f₁ f₂ g₁ g₂ hf' hg' σ σ' h3,
        fun u hu hd => by rw [← hg' u hu]; exact h4 u hu (by rw [hf' u hu]; exact hd)⟩
    | _ => simp_all [Head.map, Head.isAbsurd]

omit [Worlds W A] [LeafLe W K] [Leaf K B] in
@[simp] theorem Share.isNone_map {f : A₀ → A} (σ : Share A₀ K B) : (σ.map f).isNone = σ.isNone := by
  cases σ <;> rfl

variable {w : W} {f g : A₀ → A} {σ τ : Share A₀ K B}

end Rename

end BorrowCheck.BL
