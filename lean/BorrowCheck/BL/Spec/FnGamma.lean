module

public import BorrowCheck.BL.Spec.FnCode
public import BorrowCheck.BC.Proofs.FreshBelowExtend
public import BorrowCheck.BC.Proofs.LftMorph
public import BorrowCheck.BC.Proofs.SubtypingCollapse
public import BorrowCheck.BC.Proofs.SubtypingRename
public import BorrowCheck.BC.Proofs.LifetimeMaps
public import BorrowCheck.BC.Proofs.SubstDeclSyntax
public import BorrowCheck.BC.Proofs.Rename
public import BorrowCheck.BC.Proofs.OpenMap
public import BorrowCheck.BC.Proofs.OpenClose
public import BorrowCheck.BC.Proofs.FnPtrInst
public import BorrowCheck.BC.Proofs.HR.LayoutMapAgree
public import BorrowCheck.BC.Proofs.LayoutEquivalentSubtyping
public import BorrowCheck.BC.Proofs.AnnotationEquivalence
public import BorrowCheck.BC.Proofs.SigRename

@[expose] public section

set_option linter.unusedSectionVars false

/-! The γ-clause of a type argument behind a function pointer: its renaming and its weakening, dead lifetimes sent
    to the fresh `γ`. -/

namespace BorrowCheck.BL.FromBC

open BorrowCheck.BC

/-- **Weakening the γ-clause at fixed names.** -/
theorem gclause_le {D : DeclCtx} {Δ : TyVarCtx} {Γ Γ' : LftCtx} (hle : Ctx.Le Γ Γ') {βs : List Lifetime}
    {γ : Lifetime} (hβ : ∀ β ∈ βs, β ∉ Γ.live) (hγ : γ ∉ Γ.live) (hγ' : γ ∉ Γ'.live) (hγβ : γ ∉ βs)
    (E : List LftOptConstraint) {τ : Ty}
    (h : Forgettable D Δ ((Γ.extend βs E).freshBelow γ) ∅ false (Ty.replaceDead (Γ.extend βs E) γ τ)) :
    Forgettable D Δ ((Γ'.extend βs E).freshBelow γ) ∅ false (Ty.replaceDead (Γ'.extend βs E) γ τ) := by
  have h0 := LftMorph.of_ctxLe (hle.extend hβ E)
  have hF : LftMorph.FreshFor (fun a => a) γ := ⟨rfl, fun _ ha => ha⟩
  have hΞ : γ ∉ (Γ.extend βs E).live := LftCtx.not_mem_extend_live hγ hγβ
  have hΞ' : γ ∉ (Γ'.extend βs E).live := LftCtx.not_mem_extend_live hγ' hγβ
  have h1 := h0.freshBelow hF hΞ hΞ'
  have hN := LftMorph.eq_map_toFun (c := LftMorph.nestMap (fun a => a) (Γ.extend βs E) (Γ'.extend βs E) γ)
    (LftMorph.nestMap_dead (.emptyDead rfl)) (LftMorph.nestMap_some_ne_none (fun _ => Option.some_ne_none _))
  rw [hN] at h1
  have h2 := Forgettable.collapse h h1
  rw [Finset.image_empty, Ty.substLifetimes_eq_mapOpt, Ty.replaceDead, Ty.mapOptLifetimes_comp, ← hN] at h2
  rw [Ty.replaceDead]
  convert h2 using 2
  funext a
  exact (h0.nestMap_substDead hF hΞ a).symm

/-- **Renaming the names of the γ-clause** away from any finite set. -/
theorem gclause_rename {D : DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx} {n : Nat} {C : List LftVarConstraint} {τ : Ty}
    {βs : List Lifetime} {γ : Lifetime}
    (hγ : γ ∉ Γ.lifetimes ∪ (τ.fullLifetimes ∪ LftVarConstraint.lifetimes C))
    (hfr : Fresh n βs (Γ.lifetimes ∪ {γ} ∪ (τ.fullLifetimes ∪ LftVarConstraint.lifetimes C)))
    (h : Forgettable D Δ ((Γ.extend βs (LftVarConstraint.openFree (βs.map some) C)).freshBelow γ) ∅ false
      (Ty.replaceDead (Γ.extend βs (LftVarConstraint.openFree (βs.map some) C)) γ τ))
    (Z : Finset Lifetime) :
    ∃ βs' γ', γ' ∉ Γ.lifetimes ∪ (τ.fullLifetimes ∪ LftVarConstraint.lifetimes C) ∪ Z ∧
      Fresh n βs' (Γ.lifetimes ∪ {γ'} ∪ (τ.fullLifetimes ∪ LftVarConstraint.lifetimes C) ∪ Z) ∧
      Forgettable D Δ ((Γ.extend βs' (LftVarConstraint.openFree (βs'.map some) C)).freshBelow γ') ∅ false
        (Ty.replaceDead (Γ.extend βs' (LftVarConstraint.openFree (βs'.map some) C)) γ' τ) := by
  set X := τ.fullLifetimes ∪ LftVarConstraint.lifetimes C
  obtain ⟨hlen, hnd, hdj⟩ := hfr
  have hβX : ∀ β ∈ βs, β ∉ Γ.lifetimes ∪ {γ} ∪ X := fun β hβ hm => by
    have : β ∈ βs.toFinset ∩ (Γ.lifetimes ∪ {γ} ∪ X) := Finset.mem_inter.2 ⟨List.mem_toFinset.2 hβ, hm⟩
    rw [hdj] at this; exact Finset.notMem_empty _ this
  have hγβ : γ ∉ βs := fun hm => hβX γ hm (by simp)
  have hL : Fresh (n + 1) (βs ++ [γ]) (Γ.lifetimes ∪ X) := by
    refine ⟨by simp [hlen], List.nodup_append.2 ⟨hnd, by simp, fun a ha b hb e => by
      simp only [List.mem_singleton] at hb; subst hb; subst e; exact hγβ ha⟩, ?_⟩
    ext x
    simp only [Finset.mem_inter, List.mem_toFinset, List.mem_append, List.mem_singleton, Finset.notMem_empty,
      iff_false, not_and]
    rintro (hx | rfl) hm
    · exact hβX x hx (by simp only [Finset.mem_union] at hm ⊢; tauto)
    · exact hγ hm
  obtain ⟨L', ρ, hfr', hmap, hfix, -, -⟩ := Fresh.exists_swap (Y := Γ.lifetimes ∪ X ∪ Z) hL
  have hfixΓ : ∀ x ∈ Γ.lifetimes, ρ x = x := fun x hx => hfix x (Finset.mem_union_left _ hx)
  have hfixX : ∀ x ∈ X, ρ x = x := fun x hx => hfix x (Finset.mem_union_right _ hx)
  have hτ : τ.substLifetimes ρ = τ := Ty.substLifetimes_eq_self fun x hx => hfixX x (Finset.mem_union_left _ hx)
  have hC : LftVarConstraint.substLifetimes ρ C = C :=
    LftVarConstraint.substLifetimes_eq_self fun x hx => hfixX x (Finset.mem_union_right _ hx)
  have hΓ : LftCtx.substLifetimes ρ Γ = Γ := LftCtx.substLifetimes_eq_self ρ hfixΓ
  obtain ⟨hlen', hnd', hdj'⟩ := hfr'
  rw [← hmap, List.map_append, List.map_singleton] at hnd' hdj'
  have hmem : ∀ x ∈ βs.map ρ ++ [ρ γ], x ∉ Γ.lifetimes ∪ X ∪ Z := fun x hx hm => by
    have : x ∈ (βs.map ρ ++ [ρ γ]).toFinset ∩ (Γ.lifetimes ∪ X ∪ Z) :=
      Finset.mem_inter.2 ⟨List.mem_toFinset.2 hx, hm⟩
    rw [hdj'] at this; exact Finset.notMem_empty _ this
  have hγ'β : ρ γ ∉ βs.map ρ := fun hm => (List.nodup_append.1 hnd').2.2 _ hm _ (by simp) rfl
  refine ⟨βs.map ρ, ρ γ, fun hm => hmem (ρ γ) (by simp) (by simpa only [Finset.mem_union] using hm),
    ⟨by simp [hlen], (List.nodup_append.1 hnd').1, ?_⟩, ?_⟩
  · ext x
    simp only [Finset.mem_inter, List.mem_toFinset, Finset.notMem_empty, iff_false, not_and]
    intro hx hm
    simp only [Finset.mem_union, Finset.mem_singleton] at hm
    rcases hm with ((hm | rfl) | hm) | hm
    · exact hmem x (List.mem_append_left _ hx) (by simp [hm])
    · exact hγ'β hx
    · exact hmem x (List.mem_append_left _ hx) (by simp [hm])
    · exact hmem x (List.mem_append_left _ hx) (by simp [hm])
  · have hρ := Forgettable.substLifetimesR ρ h
    have e : (Ty.replaceDead (Γ.extend βs (LftVarConstraint.openFree (βs.map some) C)) γ τ).substLifetimes ρ =
        Ty.replaceDead (LftCtx.substLifetimes ρ (Γ.extend βs (LftVarConstraint.openFree (βs.map some) C))) (ρ γ)
          τ := by
      have := Ty.mapOpt_substDead_rename ρ (Γ.extend βs (LftVarConstraint.openFree (βs.map some) C)) (ρ γ) τ
      rw [Equiv.symm_apply_apply, hτ] at this
      exact this.symm
    rw [e, LftCtx.substLifetimes_freshBelow_comm, LftCtx.extend_substLifetimesR,
      LftVarConstraint.substLifetimes_openFree, hC, hΓ, Finset.image_empty] at hρ
    simpa only [List.map_map, Function.comp_def, Option.map_some] using hρ

/-- **The γ-clause survives weakening**, the lifetimes dead in the weaker context read as `γ`. -/
theorem GClause.mono {D : DeclCtx} {Δ : TyVarCtx} {Γ Γ' : LftCtx} {n : Nat} {C : List LftVarConstraint} {τ : Ty}
    (hle : Ctx.Le Γ Γ') (h : GClause D Δ Γ n C τ) : GClause D Δ Γ' n C τ := by
  obtain ⟨βs₀, γ₀, hγ₀, hfr₀, h₀⟩ := h
  obtain ⟨βs, γ, hγ, hfr, h₁⟩ := gclause_rename hγ₀ hfr₀ h₀ Γ'.lifetimes
  set X := τ.fullLifetimes ∪ LftVarConstraint.lifetimes C
  have hlive : ∀ {Ξ : LftCtx} {x : Lifetime}, x ∉ Ξ.lifetimes → x ∉ Ξ.live := fun hx hl =>
    hx (Finset.mem_union_left _ hl)
  have hβ : ∀ β ∈ βs, β ∉ Γ.lifetimes ∪ {γ} ∪ X ∪ Γ'.lifetimes := fun β hβ hm => by
    have : β ∈ βs.toFinset ∩ (Γ.lifetimes ∪ {γ} ∪ X ∪ Γ'.lifetimes) := Finset.mem_inter.2 ⟨List.mem_toFinset.2 hβ, hm⟩
    rw [hfr.2.2] at this; exact Finset.notMem_empty _ this
  have hγΓ : γ ∉ Γ.lifetimes := fun hm => hγ (Finset.mem_union_left _ (Finset.mem_union_left _ hm))
  have hγX : γ ∉ X := fun hm => hγ (Finset.mem_union_left _ (Finset.mem_union_right _ hm))
  have hγΓ' : γ ∉ Γ'.lifetimes := fun hm => hγ (Finset.mem_union_right _ hm)
  refine ⟨βs, γ, fun hm => (Finset.mem_union.1 hm).elim hγΓ' hγX, hfr.mono fun x hx => ?_, ?_⟩
  · rcases Finset.mem_union.1 hx with hx | hx
    · rcases Finset.mem_union.1 hx with hx | hx
      · exact Finset.mem_union_right _ hx
      · exact Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_right _ hx))
    · exact Finset.mem_union_left _ (Finset.mem_union_right _ hx)
  · exact gclause_le hle (fun β hb hl => hβ β hb (Finset.mem_union_left _ (Finset.mem_union_left _
      (Finset.mem_union_left _ (Finset.mem_union_left _ hl)))))
      (hlive hγΓ) (hlive hγΓ') (fun hm => hβ γ hm (Finset.mem_union_left _ (Finset.mem_union_left _
        (Finset.mem_union_right _ (Finset.mem_singleton_self _))))) _ h₁

/-- **The γ-clause along a collapse**, at fixed names fresh for it. -/
theorem gclause_morph {D : DeclCtx} {Δ : TyVarCtx} {Γ Γ' : LftCtx} {σ : Lifetime → Lifetime}
    (hm : LftMorph (Option.map σ) Γ Γ') (hl : ∀ x ∈ Γ.live, σ x ∈ Γ'.live) {βs : List Lifetime} {γ : Lifetime}
    (hβ : ∀ β ∈ βs, LftMorph.FreshFor (Option.map σ) β) (hγF : LftMorph.FreshFor (Option.map σ) γ)
    (hγ : γ ∉ Γ.live) (hγ' : γ ∉ Γ'.live) (hγβ : γ ∉ βs) (E : List LftOptConstraint) {τ : Ty}
    (h : Forgettable D Δ ((Γ.extend βs E).freshBelow γ) ∅ false (Ty.replaceDead (Γ.extend βs E) γ τ)) :
    Forgettable D Δ ((Γ'.extend βs (E.map (LftMorph.optMap (Option.map σ)))).freshBelow γ) ∅ false
      (Ty.replaceDead (Γ'.extend βs (E.map (LftMorph.optMap (Option.map σ)))) γ (τ.substLifetimes σ)) := by
  have h0 := hm.extend hβ (fun x hx y hy => by
    simp only [Option.map_some, Option.some.injEq] at hy; subst hy; exact hl x hx) E
  have hΞ : γ ∉ (Γ.extend βs E).live := LftCtx.not_mem_extend_live hγ hγβ
  have hΞ' : γ ∉ (Γ'.extend βs (E.map (LftMorph.optMap (Option.map σ)))).live :=
    LftCtx.not_mem_extend_live hγ' hγβ
  have h1 := h0.freshBelow hγF hΞ hΞ'
  have hN := LftMorph.eq_map_toFun (c := LftMorph.nestMap (Option.map σ) (Γ.extend βs E)
      (Γ'.extend βs (E.map (LftMorph.optMap (Option.map σ)))) γ)
    (LftMorph.nestMap_dead (.emptyDead rfl)) (LftMorph.nestMap_some_ne_none (LftMorph.map_some_ne_none σ))
  rw [hN] at h1
  have h2 := Forgettable.collapse h h1
  rw [Finset.image_empty, Ty.substLifetimes_eq_mapOpt, Ty.replaceDead, Ty.mapOptLifetimes_comp, ← hN] at h2
  rw [Ty.replaceDead, Ty.substLifetimes_eq_mapOpt, Ty.mapOptLifetimes_comp]
  convert h2 using 2
  funext a
  exact (h0.nestMap_substDead hγF hΞ a).symm

/-- **The γ-clause along a collapse** that keeps the live lifetimes live. -/
theorem GClause.morph {D : DeclCtx} {Δ : TyVarCtx} {Γ Γ' : LftCtx} {σ : Lifetime → Lifetime} {n : Nat}
    {C : List LftVarConstraint} {τ : Ty} (hm : LftMorph (Option.map σ) Γ Γ') (hl : ∀ x ∈ Γ.live, σ x ∈ Γ'.live)
    (h : GClause D Δ Γ n C τ) :
    GClause D Δ Γ' n (LftVarConstraint.substLifetimes σ C) (τ.substLifetimes σ) := by
  obtain ⟨S, hS⟩ := hm.cofin
  obtain ⟨βs₀, γ₀, hγ₀, hfr₀, h₀⟩ := h
  obtain ⟨βs, γ, hγ, hfr, h₁⟩ := gclause_rename hγ₀ hfr₀ h₀ (S ∪ Γ'.lifetimes)
  set X := τ.fullLifetimes ∪ LftVarConstraint.lifetimes C
  have hβ : ∀ β ∈ βs, β ∉ Γ.lifetimes ∪ {γ} ∪ X ∪ (S ∪ Γ'.lifetimes) := fun β hβ hm' => by
    have : β ∈ βs.toFinset ∩ (Γ.lifetimes ∪ {γ} ∪ X ∪ (S ∪ Γ'.lifetimes)) :=
      Finset.mem_inter.2 ⟨List.mem_toFinset.2 hβ, hm'⟩
    rw [hfr.2.2] at this; exact Finset.notMem_empty _ this
  simp only [Finset.mem_union, not_or] at hγ
  have hβ' : ∀ β ∈ βs, β ∉ Γ.lifetimes ∧ β ≠ γ ∧ β ∉ X ∧ β ∉ S ∧ β ∉ Γ'.lifetimes := fun β hb => by
    have := hβ β hb; simp only [Finset.mem_union, Finset.mem_singleton, not_or] at this; tauto
  have hlive : ∀ {Ξ : LftCtx} {x : Lifetime}, x ∉ Ξ.lifetimes → x ∉ Ξ.live := fun hx hl =>
    hx (Finset.mem_union_left _ hl)
  have himg : ∀ {x : Lifetime} {Y : Finset Lifetime}, x ∉ S → x ∉ Y → x ∉ Y.image σ := fun hxS hxY hm' => by
    obtain ⟨y, hy, e⟩ := Finset.mem_image.1 hm'
    have := (hS _ hxS).2 (some y) (by simp [e])
    cases this; exact hxY hy
  have hX' : ∀ {x : Lifetime}, x ∉ S → x ∉ X →
      x ∉ (τ.substLifetimes σ).fullLifetimes ∪ LftVarConstraint.lifetimes (LftVarConstraint.substLifetimes σ C) :=
    fun hxS hxX => by
      rw [Ty.fullLifetimes_substLifetimes, LftVarConstraint.lifetimes_substLifetimes, ← Finset.image_union]
      exact himg hxS hxX
  have hβfix : (βs.map some).map (Option.map σ) = βs.map some := by
    rw [List.map_map]; conv_rhs => rw [← List.map_id (βs.map some), List.map_map]
    exact List.map_congr_left fun β hb => (hS β (hβ' β hb).2.2.2.1).1
  refine ⟨βs, γ, ?_, ⟨hfr.1, hfr.2.1, ?_⟩, ?_⟩
  · simp only [Finset.mem_union, not_or]
    have := hX' hγ.2.1 hγ.1.2
    simp only [Finset.mem_union, not_or] at this
    exact ⟨hγ.2.2, this⟩
  · ext x
    simp only [Finset.mem_inter, List.mem_toFinset, Finset.notMem_empty, iff_false, not_and]
    intro hx hm'
    obtain ⟨h1, h2, h3, h4, h5⟩ := hβ' x hx
    simp only [Finset.mem_union, Finset.mem_singleton] at hm'
    rcases hm' with (hm' | hm') | hm'
    · exact h5 hm'
    · exact h2 hm'
    · exact hX' h4 h3 (by simpa only [Finset.mem_union] using hm')
  · have h2 := gclause_morph hm hl (βs := βs) (γ := γ) (fun β hb => hS β (hβ' β hb).2.2.2.1) (hS γ hγ.2.1)
      (hlive hγ.1.1) (hlive hγ.2.2) (fun hm' => (hβ' γ hm').2.1 rfl) _ h₁
    rwa [← LftMorph.openFree_mapFree rfl hβfix, ← LftVarConstraint.substLifetimes_eq_mapFree] at h2

theorem _root_.BorrowCheck.BC.Ty.Moveable.mapOpt_slots {D : DeclCtx} {Δ : TyVarCtx}
    (g : Option Lifetime → Option Lifetime) :
    ∀ τ : Ty, none ∉ τ.slots → τ.Moveable D Δ → (τ.mapOptLifetimes g).Moveable D Δ := by
  intro τ
  induction τ using Ty.induct with
  | lit => intro _ _; simp only [Ty.mapOptLifetimes, Ty.isMoveable_lit]
  | var => intro _ h; simpa only [Ty.mapOptLifetimes, Ty.isMoveable_var] using h
  | tuple τs ih =>
      intro hn h
      simp only [Ty.mapOptLifetimes, Ty.isMoveable_tuple, List.forall_mem_map] at h ⊢
      exact fun τ hτ => ih τ hτ (fun k => hn (by simp only [Ty.slots, Tys.slots_eq, List.mem_flatMap]; exact ⟨τ, hτ, k⟩))
        (h τ hτ)
  | mutBorrow α =>
      intro _ h
      simp only [Ty.mapOptLifetimes, Ty.isMoveable_mutBorrow] at h ⊢
      exact LftVar.LC_mapFree g h
  | shrBorrow α =>
      intro _ h
      simp only [Ty.mapOptLifetimes, Ty.isMoveable_shrBorrow] at h ⊢
      exact LftVar.LC_mapFree g h
  | mutLoan α τ ih =>
      intro hn h
      simp only [Ty.isMoveable_mutLoan] at h
      exact absurd (by rw [h.1]; simp [Ty.slots, LftVar.slot, LftVar.toFree?]) hn
  | shrLoan α τ ih =>
      intro hn h
      simp only [Ty.isMoveable_shrLoan] at h
      exact absurd (by rw [h.1]; simp [Ty.slots, LftVar.slot, LftVar.toFree?]) hn
  | resLoan α p c β f ihp ihc ihf =>
      intro hn h
      simp only [Ty.isMoveable_resLoan] at h
      exact absurd (by rw [h.1]; simp [Ty.slots, LftVar.slot, LftVar.toFree?]) hn
  | resBorrow α p β f =>
      intro _ h
      simp only [Ty.mapOptLifetimes, Ty.isMoveable_resBorrow] at h ⊢
      exact ⟨LftVar.LC_mapFree g h.1, LftVar.LC_mapFree g h.2⟩
  | box => intro _ _; simp only [Ty.mapOptLifetimes, Ty.isMoveable_box]
  | adt T αs τs ih =>
      intro hn h
      simp only [Ty.mapOptLifetimes, Ty.isMoveable_adt, List.forall_mem_map, List.length_map,
        List.getElem_map] at h ⊢
      obtain ⟨hαs, T_d, C, hd, hC, hlen, hs⟩ := h
      exact ⟨fun α hα => LftVar.LC_mapFree g (hαs α hα), T_d, C, hd, hC, hlen,
        fun j hj hcj => ih _ (List.getElem_mem hj) (fun k => hn (by
          simp only [Ty.slots, Tys.slots_eq, List.mem_append, List.mem_flatMap]
          exact .inr ⟨_, List.getElem_mem hj, k⟩)) (hs j hj hcj)⟩
  | cons T n τs υs _ ihυ =>
      intro hn h
      simp only [Ty.mapOptLifetimes, Ty.isMoveable_cons, List.forall_mem_map] at h ⊢
      exact fun υ hυ => ihυ υ hυ (fun k => hn (by simp only [Ty.slots, Tys.slots_eq, List.mem_flatMap]; exact ⟨υ, hυ, k⟩))
        (h υ hυ)
  | bot => intro _ _; simp only [Ty.mapOptLifetimes, Ty.isMoveable_bot]
  | fnPtr => intro _ _; simp only [Ty.mapOptLifetimes, Ty.isMoveable_fnPtr]
  | symbolic => intro _ _; simp only [Ty.mapOptLifetimes, Ty.isMoveable_symbolic]
  | ifThenElse s τ₀ τ₁ ih₀ ih₁ =>
      intro hn h
      simp only [Ty.mapOptLifetimes, Ty.isMoveable_ifThenElse] at h ⊢
      exact ⟨ih₀ (fun k => hn (by simp [Ty.slots, k])) h.1, ih₁ (fun k => hn (by simp [Ty.slots, k])) h.2⟩
  | variants T τs V _ ihV =>
      intro hn h
      rw [Ty.isMoveable_variants] at h
      rw [Ty.mapOptLifetimes_variants, Ty.isMoveable_variants, Variants.forall_mem_map_optMap]
      intro υs hυs υ hυ
      refine ihV υs hυs υ hυ (fun k => hn ?_) (h υs hυs υ hυ)
      simp only [Ty.slots, Variants.slots_eq, List.mem_flatMap]
      exact ⟨some υs, hυs, υ, hυ, k⟩

theorem none_not_mem_slots_mapOpt {g : Option Lifetime → Option Lifetime} (hg : ∀ x, g (some x) ≠ none)
    {τ : Ty} (hn : none ∉ τ.slots) : none ∉ (τ.mapOptLifetimes g).slots := by
  rw [Ty.slots_mapOptLifetimes]
  intro hm
  obtain ⟨a, ha, e⟩ := List.mem_map.1 hm
  rcases a with _ | x
  · exact hn ha
  · exact hg x e

/-- **BC's premises on the type arguments along a collapse** that keeps the live lifetimes live: the arguments and
    the signature collapsed alike. -/
theorem SigArgs.morph {D : DeclCtx} {Δ : TyVarCtx} {Γ Γ' : LftCtx} {σ : Lifetime → Lifetime} {g : String}
    {τs : List Ty} {σ₀ : Ty} (hm : LftMorph (Option.map σ) Γ Γ') (hl : ∀ x ∈ Γ.live, σ x ∈ Γ'.live)
    (h : SigArgs D Δ Γ g τs σ₀) (hσ₀ : ∃ n C ts t, σ₀ = .fnPtr n C ts t) :
    SigArgs D Δ Γ' g (τs.map (Ty.substLifetimes σ)) (σ₀.substLifetimes σ) := fun f_d hf j hj => by
  obtain ⟨n, C, ts, t, rfl⟩ := hσ₀
  have hj' : j < τs.length := by simpa using hj
  obtain ⟨h₁, h₂, h₃, h₄, h₅⟩ := h f_d hf j hj'
  simp only [List.getElem_map]
  refine ⟨h₁.substLifetimes σ, by rw [Ty.substLifetimes_eq_mapOpt, Ty.symbolicIds_mapOptLifetimes]; exact h₂,
    fun hmv => ?_, fun hc => ?_, fun hfo n' C' ts' t' e => ?_⟩
  · rw [Ty.substLifetimes_eq_mapOpt]
    exact ⟨Ty.Moveable.mapOpt rfl _ (h₃ hmv).1,
      none_not_mem_slots_mapOpt (LftMorph.map_some_ne_none σ) (h₃ hmv).2⟩
  · rw [Ty.substLifetimes_eq_mapOpt]; exact Copyable.mapOpt (h₄ hc) fun x _ => ⟨σ x, rfl⟩
  · rw [Ty.substLifetimes_fnPtr] at e
    cases e
    exact GClause.morph hm hl (h₅ hfo n C ts t rfl)

/-- **Forgettability ignores the lifetimes of the layout annotations** of a closed type: two lifetime maps that agree
    outside them. -/
theorem forgettable_mapOpt_agree {D : DeclCtx} (hD : D.WellFormed) {Δ : TyVarCtx} {Ξ Ξ₀ : LftCtx} {Α : LftSet}
    {inside : Bool} {τ : Ty} {k₁ k₂ : Option Lifetime → Option Lifetime} (hw : τ.WellFormed D Δ)
    (hk : ∀ x ∈ τ.lifetimes, k₁ (some x) = k₂ (some x)) (h0 : k₁ none = k₂ none ∨ τ.LiveLifetimes Ξ₀)
    (h : Forgettable D Δ Ξ Α inside (τ.mapOptLifetimes k₁)) :
    Forgettable D Δ Ξ Α inside (τ.mapOptLifetimes k₂) := by
  obtain ⟨hc, hl⟩ := Ty.WellFormed.iff_closed_L.1 hw
  have he := Ty.layoutEquivalent_mapOptLifetimes_agree hD τ k₁ k₂ Ξ₀ hl hc hk h0
  exact .subtype (he.subtypeRecCS hD .regular Δ Ξ Α ((Ty.closedIn_mapOptLifetimes_iff _ τ).2 hc)
    ((Ty.closedIn_mapOptLifetimes_iff _ τ).2 hc) ((Ty.WellFormedL.mapOptLifetimes_iff hD τ _ hc).2 hl)
    ((Ty.WellFormedL.mapOptLifetimes_iff hD τ _ hc).2 hl)).2 h

/-- **Forgettability survives reading the dead lifetimes as a fresh `γ` below the live ones**, at a closed type
    whose lifetimes outside its layout annotations are live. -/
theorem forgettable_replaceDead {D : DeclCtx} (hD : D.WellFormed) {Δ : TyVarCtx} {Ξ : LftCtx} {γ : Lifetime}
    {inside : Bool} {τ : Ty} (hγ : γ ∉ Ξ.live) (hγτ : γ ∉ τ.lifetimes) (hw : τ.WellFormed D Δ)
    (hlive : τ.LiveLifetimes Ξ) (h : Forgettable D Δ Ξ ∅ inside τ) :
    Forgettable D Δ (Ξ.freshBelow γ) ∅ inside (Ty.replaceDead Ξ γ τ) := by
  have h1 := Forgettable.freshBelow hD hγ hγτ hw.toL hw.closed h
  rw [← Ty.mapOptLifetimes_id τ] at h1
  refine forgettable_mapOpt_agree hD hw (fun x hx => ?_) (.inr hlive) h1
  have hxl : x ∈ Ξ.live := by
    have h2 : τ.allLifetimes (fun α => match α with | some (.free a) => a ∈ Ξ.live | _ => True) :=
      Ty.allLifetimes_mono (fun α hα => by
        rcases α with _ | (a | b)
        · trivial
        · exact hα
        · trivial) τ hlive
    exact (Ty.allLifetimes_iff_lifetimes (P := fun α => match α with | some (.free a) => a ∈ Ξ.live | _ => True)
      trivial (fun _ => trivial) τ).1 h2 x hx
  have hd : ¬ LftDead Ξ (some x) := fun hd => LftDead.not_live hd hxl
  simp [LftCtx.replaceDead, hd]

/-- **The γ-clause from names fresh outside the layout annotations**: the binders and `γ` renamed away from the
    layout annotations of a closed `τ`. -/
theorem gclause_of_lifetimes {D : DeclCtx} (hD : D.WellFormed) {Δ : TyVarCtx} {Γ : LftCtx} {n : Nat}
    {C : List LftVarConstraint} {τ : Ty} {βs : List Lifetime} {γ : Lifetime} (hw : τ.WellFormed D Δ)
    (hγ : γ ∉ Γ.lifetimes ∪ (τ.lifetimes ∪ LftVarConstraint.lifetimes C))
    (hfr : Fresh n βs (Γ.lifetimes ∪ {γ} ∪ (τ.lifetimes ∪ LftVarConstraint.lifetimes C)))
    (h : Forgettable D Δ ((Γ.extend βs (LftVarConstraint.openFree (βs.map some) C)).freshBelow γ) ∅ false
      (Ty.replaceDead (Γ.extend βs (LftVarConstraint.openFree (βs.map some) C)) γ τ)) :
    GClause D Δ Γ n C τ := by
  set X₀ := τ.lifetimes ∪ LftVarConstraint.lifetimes C
  set X := τ.fullLifetimes ∪ LftVarConstraint.lifetimes C
  obtain ⟨hlen, hnd, hdj⟩ := hfr
  have hβX : ∀ β ∈ βs, β ∉ Γ.lifetimes ∪ {γ} ∪ X₀ := fun β hβ hm => by
    have : β ∈ βs.toFinset ∩ (Γ.lifetimes ∪ {γ} ∪ X₀) := Finset.mem_inter.2 ⟨List.mem_toFinset.2 hβ, hm⟩
    rw [hdj] at this; exact Finset.notMem_empty _ this
  have hγβ : γ ∉ βs := fun hm => hβX γ hm (by simp)
  have hL : Fresh (n + 1) (βs ++ [γ]) (Γ.lifetimes ∪ X₀) := by
    refine ⟨by simp [hlen], List.nodup_append.2 ⟨hnd, by simp, fun a ha b hb e => by
      simp only [List.mem_singleton] at hb; subst hb; subst e; exact hγβ ha⟩, ?_⟩
    ext x
    simp only [Finset.mem_inter, List.mem_toFinset, List.mem_append, List.mem_singleton, Finset.notMem_empty,
      iff_false, not_and]
    rintro (hx | rfl) hm
    · exact hβX x hx (by simp only [Finset.mem_union] at hm ⊢; tauto)
    · exact hγ hm
  obtain ⟨L', ρ, hfr', hmap, hfix, -, -⟩ := Fresh.exists_swap (Y := Γ.lifetimes ∪ X) hL
  have hfixΓ : ∀ x ∈ Γ.lifetimes, ρ x = x := fun x hx => hfix x (Finset.mem_union_left _ hx)
  have hfixX : ∀ x ∈ X₀, ρ x = x := fun x hx => hfix x (Finset.mem_union_right _ hx)
  have hC : LftVarConstraint.substLifetimes ρ C = C :=
    LftVarConstraint.substLifetimes_eq_self fun x hx => hfixX x (Finset.mem_union_right _ hx)
  have hΓ : LftCtx.substLifetimes ρ Γ = Γ := LftCtx.substLifetimes_eq_self ρ hfixΓ
  obtain ⟨hlen', hnd', hdj'⟩ := hfr'
  rw [← hmap, List.map_append, List.map_singleton] at hnd' hdj'
  have hmem : ∀ x ∈ βs.map ρ ++ [ρ γ], x ∉ Γ.lifetimes ∪ X := fun x hx hm => by
    have : x ∈ (βs.map ρ ++ [ρ γ]).toFinset ∩ (Γ.lifetimes ∪ X) :=
      Finset.mem_inter.2 ⟨List.mem_toFinset.2 hx, hm⟩
    rw [hdj'] at this; exact Finset.notMem_empty _ this
  have hγ'β : ρ γ ∉ βs.map ρ := fun hm => (List.nodup_append.1 hnd').2.2 _ hm _ (by simp) rfl
  refine ⟨βs.map ρ, ρ γ, fun hm => hmem (ρ γ) (by simp) hm,
    ⟨by simp [hlen], (List.nodup_append.1 hnd').1, ?_⟩, ?_⟩
  · ext x
    simp only [Finset.mem_inter, List.mem_toFinset, Finset.notMem_empty, iff_false, not_and]
    intro hx hm
    simp only [Finset.mem_union, Finset.mem_singleton] at hm
    rcases hm with (hm | rfl) | hm
    · exact hmem x (List.mem_append_left _ hx) (by simp [hm])
    · exact hγ'β hx
    · exact hmem x (List.mem_append_left _ hx) (by simp only [X, Finset.mem_union]; exact .inr hm)
  · have hρ := Forgettable.substLifetimesR ρ h
    have e : (Ty.replaceDead (Γ.extend βs (LftVarConstraint.openFree (βs.map some) C)) γ τ).substLifetimes ρ =
        Ty.replaceDead (LftCtx.substLifetimes ρ (Γ.extend βs (LftVarConstraint.openFree (βs.map some) C))) (ρ γ)
          (τ.substLifetimes ρ) := by
      have := Ty.mapOpt_substDead_rename ρ (Γ.extend βs (LftVarConstraint.openFree (βs.map some) C)) (ρ γ) τ
      rw [Equiv.symm_apply_apply] at this
      exact this.symm
    rw [e, LftCtx.substLifetimes_freshBelow_comm, LftCtx.extend_substLifetimesR,
      LftVarConstraint.substLifetimes_openFree, hC, hΓ, Finset.image_empty] at hρ
    rw [Ty.replaceDead, Ty.substLifetimes_eq_mapOpt, Ty.mapOptLifetimes_comp] at hρ
    simp only [List.map_map, Function.comp_def] at hρ ⊢
    rw [Ty.replaceDead]
    refine forgettable_mapOpt_agree hD hw (Ξ₀ := Γ) (fun x hx => ?_) (.inl (by simp)) hρ
    simp [hfixX x (Finset.mem_union_left _ hx)]

/-- **The γ-clause from BC's forget premise of `Rv-FnPtr`**, at a closed type argument live in `Γ`. -/
theorem gclause_of_fnPtr {D : DeclCtx} (hD : D.WellFormed) {Γ : LftCtx} {f : String} {f_d : FunDecl}
    (hf : D.HasFunDecl f f_d) (hlc : ∀ c ∈ f_d.lifetimeConstraints, c.longer ∈ f_d.lifetimes)
    {n : Nat} {αs : List LftVar} {τs : List Ty} {βs : List Lifetime} {C : List LftVarConstraint}
    {C_o : List LftOptConstraint} {τs' : List Ty} {τ' : Ty}
    (hα : αs.length = f_d.lifetimes.length)
    (hfr : Fresh n βs (Γ.lifetimes ∪ LftVar.lifetimesOf αs ∪ Tys.lifetimes τs))
    (hsig : D.fnSig f βs (LftVar.openFreeList (βs.map some) αs) τs = .fnPtr n C τs' τ')
    (hlv : ∀ i (hi : i < αs.length), LftLiveOpt (Γ.addLives βs) (LftVar.openFree (βs.map some) αs[i]))
    (hCo : LftVarConstraint.open (βs.map some) 0 C = C_o.map LftOptConstraint.toVar)
    {τ : Ty} (hτ : τ ∈ τs) (hlive : τ.LiveLifetimes Γ) (hw : τ.WellFormed D .empty)
    (h : Forgettable D .empty (Γ.extend βs C_o) ∅ false τ) : GClause D .empty Γ n C τ := by
  classical
  set κs := LftVar.openFreeList (βs.map some) αs with hκs
  set I := f_d.instConstraints (f_d.substParams κs τs) with hI
  have hC : C = LftOptConstraint.close βs I := by
    rw [hf.fnSig_eq] at hsig
    simp only [FunDecl.sig, Ty.fnPtr.injEq] at hsig
    exact hsig.2.1.symm
  have hoI : LftVarConstraint.open (βs.map some) 0 C = I.map LftOptConstraint.toVar := by
    rw [hC, LftOptConstraint.close]
    exact LftVarConstraint.openLft_closeLft (A := []) βs (LftVarConstraint.closed_map_toVar I)
  have hinj : ∀ {E E' : List LftOptConstraint}, E.map LftOptConstraint.toVar = E'.map LftOptConstraint.toVar →
      E = E' := fun e => List.map_injective_iff.2 (fun a b hab => by
        cases a; cases b
        simp only [LftOptConstraint.toVar, LftVarConstraint.mk.injEq, LftVar.ofOpt_inj] at hab
        rw [hab.1, hab.2]) e
  have hCoI : C_o = I := hinj (hCo.symm.trans hoI)
  have hcl : LftVarConstraint.Closed (LftVarConstraint.open (βs.map some) 0 C) := by
    rw [hCo]; exact LftVarConstraint.closed_map_toVar C_o
  have hOF : LftVarConstraint.openFree (βs.map some) C = C_o :=
    hinj ((LftVarConstraint.map_toVar_openFree hcl).trans hCo)
  have hκl : κs.length = f_d.lifetimes.length := by simp [hκs, LftVar.openFreeList, hα]
  have hlong : ∀ c ∈ C_o, ∃ y, c.longer = some y ∧ (y ∈ Γ.live ∨ y ∈ βs) := fun c hc => by
    rw [hCoI, hI, FunDecl.instConstraints, List.mem_map] at hc
    obtain ⟨c₀, hc₀, rfl⟩ := hc
    obtain ⟨i, hi⟩ : ∃ i, f_d.lifetimes.findIdx? (fun β => decide (β = c₀.longer)) = some i :=
      Option.isSome_iff_exists.1 (by rw [List.findIdx?_isSome]; exact List.any_eq_true.2 ⟨_, hlc c₀ hc₀, by simp⟩)
    have hil : i < αs.length := hα ▸ (List.findIdx?_eq_some_iff_getElem.1 hi).1
    have hl := hlv i hil
    have e : (f_d.substParams κs τs).lftVars c₀.longer = LftVar.openFree (βs.map some) αs[i] := by
      simp only [FunDecl.substParams, Subst.ofParams, hi, hκs, LftVar.openFreeList, List.getElem?_map,
        List.getElem?_eq_getElem hil, Option.map_some, Option.getD_some]
    rw [e]
    revert hl
    rcases LftVar.openFree (βs.map some) αs[i] with _ | y
    · intro hl; exact absurd hl id
    · intro hl
      refine ⟨y, rfl, ?_⟩
      have : y ∈ (Γ.addLives βs).live := hl
      rw [LftCtx.addLives_live, Finset.mem_union, List.mem_toFinset] at this
      exact this
  have hkeep : ∀ x ∈ Γ.live, x ∈ (Γ.extend βs C_o).live := fun x hx =>
    LftCtx.mem_extend_live_of_longer hlong (.inl hx)
  have hlive' : τ.LiveLifetimes (Γ.extend βs C_o) := Ty.allLifetimes_mono (fun α hα => by
    rcases α with _ | (a | b)
    · exact hα
    · exact hkeep a hα
    · trivial) τ hlive
  obtain ⟨γ, hγ⟩ := Lifetime.exists_fresh (Γ.lifetimes ∪ (τ.lifetimes ∪ LftVarConstraint.lifetimes C) ∪
    (Γ.extend βs C_o).live ∪ βs.toFinset)
  simp only [Finset.mem_union, List.mem_toFinset, not_or] at hγ
  refine gclause_of_lifetimes hD hw (γ := γ) (by simp only [Finset.mem_union, not_or]; exact ⟨hγ.1.1.1, hγ.1.1.2⟩)
    ⟨hfr.1, hfr.2.1, ?_⟩ ?_
  · ext x
    simp only [Finset.mem_inter, List.mem_toFinset, Finset.notMem_empty, iff_false, not_and]
    intro hx hm
    simp only [Finset.mem_union, Finset.mem_singleton] at hm
    rcases hm with (hm | rfl) | hm | hm
    · exact hfr.not_mem hx (Finset.mem_union_left _ (Finset.mem_union_left _ hm))
    · exact hγ.2 hx
    · exact hfr.not_mem hx (Finset.mem_union_right _ (Tys.mem_foldl_union_iff.2 (.inr ⟨τ, hτ, hm⟩)))
    · rw [hC, LftOptConstraint.close] at hm
      exact LftVarConstraint.not_mem_lifetimes_closeLft hx _ hm
  · rw [hOF]
    exact forgettable_replaceDead hD hγ.1.2 hγ.1.1.2.1 hw hlive' h

/-- **A signature of `Rv-FnPtr` with binders fresh for the layout annotations**: BC's binders are fresh for the
    lifetimes of the arguments only; renamed away from all of them, the signature is layout equivalent to BC's, below
    it in the `fnptr` mode, with the same binder count and constraints. -/
theorem isSig_of_fnPtr {D : DeclCtx} (hD : D.WellFormed) {Γ : LftCtx} {f : String} {f_d : FunDecl}
    (hf : D.HasFunDecl f f_d) {n : Nat} {αs : List LftVar} {τs : List Ty} {βs : List Lifetime}
    {C : List LftVarConstraint} {τs' : List Ty} {τ' : Ty} (hα : αs.length = f_d.lifetimes.length)
    (hτl : τs.length = f_d.typeVars.length)
    (hfr : Fresh n βs (Γ.lifetimes ∪ LftVar.lifetimesOf αs ∪ Tys.lifetimes τs))
    (hsig : f_d.sig βs (LftVar.openFreeList (βs.map some) αs) τs = .fnPtr n C τs' τ')
    (hwe : ∀ τ ∈ τs, τ.WellFormed D .empty) :
    ∃ σ, IsSig D f τs σ ∧ SubtypeM D .empty Γ ∅ .fnptr σ (.fnPtr n C τs' τ') ∧ ∃ ts t, σ = .fnPtr n C ts t := by
  set κs := LftVar.openFreeList (βs.map some) αs with hκs
  obtain ⟨βs', ρ, hfr', hmap, -, -, hfixρ⟩ :=
    Fresh.exists_swap (Y := Tys.fullLifetimes τs ∪ (κs.filterMap id).toFinset) hfr
  have hκ : ∀ x ∈ βs', some x ∉ κs := fun x hx hk =>
    hfr'.not_mem hx (Finset.mem_union_right _ (List.mem_toFinset.2 (List.mem_filterMap.2 ⟨some x, hk, rfl⟩)))
  have hτ' : ∀ x ∈ βs', ∀ v ∈ τs, x ∉ v.fullLifetimes := fun x hx v hv hxv =>
    hfr'.not_mem hx (Finset.mem_union_left _ (by
      unfold Tys.fullLifetimes; exact Tys.mem_foldl_union_iff.2 (.inr ⟨v, hv, hxv⟩)))
  have hτ : ∀ x ∈ βs, ∀ v ∈ τs, x ∉ v.lifetimes := fun x hx v hv hxv =>
    hfr.not_mem hx (Finset.mem_union_right _ (Tys.mem_foldl_union_iff.2 (.inr ⟨v, hv, hxv⟩)))
  have hLE := FunDecl.sig_layoutEquivalent_rename hD hf (Δ := .empty) ρ hmap hfixρ hκ hτ' hτ hτl
    fun τ hτm => (hwe τ hτm).toLayout
  have hσw : (f_d.sig βs' (κs.map (Option.map ρ)) τs).WellFormed D .empty := FunDecl.sig_wellFormed hD hf _ _ hτl hwe
  have hτw : (f_d.sig βs κs τs).WellFormed D .empty := FunDecl.sig_wellFormed hD hf _ _ hτl hwe
  have e1 := f_d.sig_eq_rename_args ρ hmap hfixρ hκ hτ'
  rw [hsig, FunDecl.sig_eq] at e1
  simp only [Ty.fnPtr.injEq] at e1
  refine ⟨f_d.sig βs' (κs.map (Option.map ρ)) τs, ⟨f_d, βs', _, hf, hτl, hfr'.2.1, hτ', by simp [hκs,
    LftVar.openFreeList, hα], rfl⟩, ?_, _, _, by rw [FunDecl.sig_eq, e1.1, e1.2.1]⟩
  rw [← hsig]
  exact (hLE.subtypeRecCS hD .fnptr .empty Γ ∅ hτw.closed hσw.closed hτw.toL hσw.toL).2

end BorrowCheck.BL.FromBC
