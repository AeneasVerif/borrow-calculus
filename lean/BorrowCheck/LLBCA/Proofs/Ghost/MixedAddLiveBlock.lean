/-
  BorrowCheck.LLBCA.Proofs.Ghost.MixedAddLiveBlock — `Reorg-FreshLifetime` for the mixed
  judgements at every polarity (spec § 6 PS-8, fresh-pm): the inductions.

  The skeleton cases are those of the `∘` version (`Ghost/MixedLeExcept.lean`), which follow
  `Ctx.LeExcept Z`; the invariant `AddLiveInv` (`Ghost/MixedAddLivePol.lean`) also moves the
  protection context, for the function-pointer rules.
-/
module

public import BorrowCheck.LLBCA.Proofs.Ghost.MixedAddLivePol

@[expose] public section

namespace BorrowCheck.LLBCA

open BorrowCheck.BC (LftDead LftGe LftLe LftComp LftRenaming LftAvoids)

theorem finset_image_fix {ρ : BC.Lifetime → BC.Lifetime} {s : Finset BC.Lifetime}
    (h : ∀ x ∈ s, ρ x = x) : s.image ρ = s := by
  rw [Finset.image_congr (g := id) h, Finset.image_id]

theorem Polarity.AddLiveRel.of_posOrPm {Z : Finset BC.Lifetime} {Γ_b : LftCtx}
    {ε ε' : Polarity} (hεm : ε ∈ ({.pos Γ_b, .pm Γ_b} : Set Polarity))
    (h : Polarity.AddLiveRel Z ε ε') :
    ∃ Γ_b' : LftCtx, ε' ∈ ({.pos Γ_b', .pm Γ_b'} : Set Polarity) ∧
      AddCtx Z Γ_b.toLftCtx Γ_b'.toLftCtx ∧ (∀ z ∈ Z, z ∉ Γ_b.toLftCtx.live) ∧
      AnchorT Γ_b Γ_b' := by
  rcases hεm with rfl | rfl
  · obtain ⟨Γ_b', rfl, hb, hZb, hanc⟩ := h
    exact ⟨Γ_b', Or.inl rfl, hb, hZb, hanc⟩
  · obtain ⟨Γ_b', rfl, hb, hZb, hanc⟩ := h
    exact ⟨Γ_b', Or.inr rfl, hb, hZb, hanc⟩

/-- The opened constraints avoid `Z` when the clauses and the binders do. -/
theorem openFree_avoids {Z X : Finset BC.Lifetime} {βs : List BC.Lifetime}
    {C : List BC.LftVarConstraint} (hC : ∀ x ∈ BC.LftVarConstraint.lifetimes C, x ∈ X)
    (hZX : ∀ z ∈ Z, z ∉ X) (hZβ : ∀ z ∈ Z, z ∉ βs) :
    ∀ c ∈ BC.LftVarConstraint.openFree (βs.map some) C,
      LftAvoids Z c.shorter ∧ LftAvoids Z c.longer := by
  intro c hc
  refine ⟨fun z hz he => ?_, fun z hz he => ?_⟩
  · rcases BC.LftVarConstraint.mem_openFree hc (.inl he) with hm | hm
    · exact hZX z hz (hC z hm)
    · exact hZβ z hz hm
  · rcases BC.LftVarConstraint.mem_openFree hc (.inr he) with hm | hm
    · exact hZX z hz (hC z hm)
    · exact hZβ z hz hm

/-- An opened body avoids `Z` when the body and the binders do. -/
theorem openBody_avoids {Z X : Finset BC.Lifetime} {βs : List BC.Lifetime} {τ : BC.Value}
    (hτ : ∀ x ∈ τ.allLifetimes, x ∈ X) (hZX : ∀ z ∈ Z, z ∉ X) (hZβ : ∀ z ∈ Z, z ∉ βs) :
    ∀ z ∈ Z, z ∉ (τ.openBody (βs.map some)).allLifetimes := by
  intro z hz hm
  rcases BC.Value.mem_allLifetimes_openBody hm with hm | hm
  · exact hZX z hz (hτ z hm)
  · exact hZβ z hz hm

set_option maxHeartbeats 400000 in
/-- `⊢_G^ε ≤&` under `Reorg-FreshLifetime` at every polarity (fresh-pm): the induction. -/
private theorem sharedAddLiveBlock {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx}
    {G : Finset BC.Lifetime} {ε : Polarity} {τ₀ τ₁ : BC.Value}
    (h : SharedSubtypeMixed D Δ Γ G ε τ₀ τ₁)
    (Γ' : LftCtx) (G' Z : Finset BC.Lifetime) (ε' : Polarity) (hX : AddLiveInv Z Γ Γ' G G' ε ε')
    (hΓ : BC.Ctx.LeExcept Z Γ.toLftCtx Γ'.toLftCtx)
    (hK : BC.Ctx.LeExcept Z (Γ.toLftCtx.killSet G) (Γ'.toLftCtx.killSet G'))
    (hZ : ∀ z ∈ Z, z ∉ Γ.toLftCtx.live) (hz₀ : ∀ z ∈ Z, z ∉ τ₀.allLifetimes)
    (hz₁ : ∀ z ∈ Z, z ∉ τ₁.allLifetimes) :
    SharedSubtypeMixed D Δ Γ' G' ε' τ₀ τ₁ := by
  refine @SharedSubtypeMixed.rec D Δ
    (motive_1 := fun Γ G ε τ₀ τ₁ _ => ∀ (Γ' : LftCtx) (G' Z : Finset BC.Lifetime) (ε' : Polarity),
      AddLiveInv Z Γ Γ' G G' ε ε' →
      BC.Ctx.LeExcept Z Γ.toLftCtx Γ'.toLftCtx →
      BC.Ctx.LeExcept Z (Γ.toLftCtx.killSet G) (Γ'.toLftCtx.killSet G') →
      (∀ z ∈ Z, z ∉ Γ.toLftCtx.live) → (∀ z ∈ Z, z ∉ τ₀.allLifetimes) →
      (∀ z ∈ Z, z ∉ τ₁.allLifetimes) → SharedSubtypeMixed D Δ Γ' G' ε' τ₀ τ₁)
    (motive_2 := fun Γ G ε p τ₀ τ₁ _ => ∀ (Γ' : LftCtx) (G' Z : Finset BC.Lifetime) (ε' : Polarity),
      AddLiveInv Z Γ Γ' G G' ε ε' →
      BC.Ctx.LeExcept Z Γ.toLftCtx Γ'.toLftCtx →
      BC.Ctx.LeExcept Z (Γ.toLftCtx.killSet G) (Γ'.toLftCtx.killSet G') →
      (∀ z ∈ Z, z ∉ Γ.toLftCtx.live) → (∀ z ∈ Z, z ∉ τ₀.allLifetimes) →
      (∀ z ∈ Z, z ∉ τ₁.allLifetimes) → SharedSubtypeMixedV D Δ Γ' G' ε' p τ₀ τ₁)
    ?refl ?transRule ?literalValue ?mutBorrow ?shrBorrow ?mutLoan ?shrLoan ?resBorrow
    ?resBorrowActivate ?resBorrowRight ?resLoan ?resLoanActivate ?resLoanDeadRight ?box ?bot
    ?mutLoanDeadLeft ?shrLoanLeft ?mutLoanRight ?shrLoanRight ?tuple ?adt ?cons ?consAdt
    ?adtStruct ?fnPtr ?fnPtrPos ?fnPtrLink ?fnPtrNegKill ?fnPtrNegLocal ?symbolicElim ?symbolicSubtype ?ifThenElse ?covariant ?contravariant
    ?invariant _ _ _ _ _ h Γ' G' Z ε' hX hΓ hK hZ hz₀ hz₁
  case refl => intros; rename_i heq _ _ _ _ _ _ _ _ _ _; exact .refl heq
  case transRule =>
    intros; rename_i Γ G ε τ₀ τ₁ τ₂ _ _ ih₀ ih₁ Γ' G' Z ε' hX hΓ hK hZ hz₀ hz₂
    have hGG : G' = G := hX.2.1
    subst hGG
    obtain ⟨ρ, ε'', hfix', -, hY, hout, hXρ, hren, hZρ⟩ :=
      hX.swap_away (τ₀.allLifetimes ∪ τ₂.allLifetimes ∪ G') τ₁.allLifetimes hZ
        (fun z hz hm => by
          rcases Finset.mem_union.mp hm with hm | hm
          · exact (Finset.mem_union.mp hm).elim (hz₀ z hz) (hz₂ z hz)
          · exact hX.2.2.1 z hz hm)
    have hz₀ρ : ∀ z ∈ Z.image ρ, z ∉ τ₀.allLifetimes := fun z hz hm => hout z hz (by simp [hm])
    have hz₂ρ : ∀ z ∈ Z.image ρ, z ∉ τ₂.allLifetimes := fun z hz hm => hout z hz (by simp [hm])
    have hmid := SharedSubtypeMixed.transRule
      (ih₀ _ _ _ _ hXρ hXρ.1.leExcept (hXρ.killSet hZρ).leExcept hZρ hz₀ρ hY)
      (ih₁ _ _ _ _ hXρ hXρ.1.leExcept (hXρ.killSet hZρ).leExcept hZρ hY hz₂ρ)
    have hback := hmid.substLifetimes_pol ρ.symm (Γ' := Γ')
      (BC.LftCtx.substLifetimes_symm ρ Γ'.toLftCtx).symm hren
    rwa [BC.Value.substLifetimes_eq_self (fun x hx => hfix' x (by simp [hx])),
      BC.Value.substLifetimes_eq_self (fun x hx => hfix' x (by simp [hx])),
      finset_image_fix (fun x hx => hfix' x (by simp [hx]))] at hback
  case literalValue => intros; exact .literalValue (by assumption) (by assumption)
  case mutBorrow =>
    intros; rename_i he0 he1 hle _ _ ihp ihc Γ' G' Z ε' hX hΓ hK hZ hz₀ hz₁
    subst he0 he1
    exact .mutBorrow rfl rfl (hΓ.lftLe hle (by avoid_lft hz₁))
      (ihp Γ' G' Z ε' hX hΓ hK hZ (by avoid_sub hz₁) (by avoid_sub hz₀))
      (ihc Γ' G' Z ε' hX hΓ hK hZ (by avoid_sub hz₀) (by avoid_sub hz₁))
  case shrBorrow =>
    intros; rename_i he0 he1 hle _ ih Γ' G' Z ε' hX hΓ hK hZ hz₀ hz₁
    subst he0 he1
    exact .shrBorrow rfl rfl (hΓ.lftLe hle (by avoid_lft hz₁))
      (ih Γ' G' Z ε' hX hΓ hK hZ (by avoid_sub hz₀) (by avoid_sub hz₁))
  case mutLoan =>
    intros; rename_i he0 he1 hle _ ih Γ' G' Z ε' hX hΓ hK hZ hz₀ hz₁
    subst he0 he1
    exact .mutLoan rfl rfl (hΓ.lftLe hle (by avoid_lft hz₀))
      (ih Γ' G' Z ε' hX hΓ hK hZ (by avoid_sub hz₀) (by avoid_sub hz₁))
  case shrLoan =>
    intros; rename_i he0 he1 _ ih Γ' G' Z ε' hX hΓ hK hZ hz₀ hz₁
    subst he0 he1
    exact .shrLoan rfl rfl (ih Γ' G' Z ε' hX hΓ hK hZ (by avoid_sub hz₀) (by avoid_sub hz₁))
  case resBorrow =>
    intros; rename_i he0 he1 hα hβ _ _ ihp ihf Γ' G' Z ε' hX hΓ hK hZ hz₀ hz₁
    subst he0 he1
    exact .resBorrow rfl rfl (hΓ.lftLe hα (by avoid_lft hz₀)) (hΓ.lftLe hβ (by avoid_lft hz₁))
      (ihp Γ' G' Z ε' hX hΓ hK hZ (by avoid_sub hz₀) (by avoid_sub hz₁))
      (ihf Γ' G' Z ε' hX hΓ hK hZ (by avoid_sub hz₁) (by avoid_sub hz₀))
  case resBorrowActivate =>
    intros; rename_i he0 he1 hd Γ' G' Z ε' hX hΓ hK hZ hz₀ hz₁
    subst he0 he1
    exact .resBorrowActivate rfl rfl (hΓ.lftDead hd (by avoid_lft hz₀))
  case resBorrowRight =>
    intros; rename_i he0 he1 _ _ _ _ _ _ _ _ _ _; exact .resBorrowRight he0 he1
  case resLoan =>
    intros; rename_i he0 he1 hα hβ hp _ _ ihc ihf Γ' G' Z ε' hX hΓ hK hZ hz₀ hz₁
    subst he0 he1
    exact .resLoan rfl rfl (hΓ.lftLe hα (by avoid_lft hz₁)) (hΓ.lftLe hβ (by avoid_lft hz₀)) hp
      (ihc Γ' G' Z ε' hX hΓ hK hZ (by avoid_sub hz₀) (by avoid_sub hz₁))
      (ihf Γ' G' Z ε' hX hΓ hK hZ (by avoid_sub hz₀) (by avoid_sub hz₁))
  case resLoanActivate =>
    intros; rename_i he0 he1 hd hpc hcf Γ' G' Z ε' hX hΓ hK hZ hz₀ hz₁
    subst he0 he1
    exact .resLoanActivate rfl rfl (hΓ.lftDead hd (by avoid_lft hz₀)) hpc hcf
  case resLoanDeadRight =>
    intros; rename_i he0 he1 hd hpc hcf Γ' G' Z ε' hX hΓ hK hZ hz₀ hz₁
    subst he0 he1
    exact .resLoanDeadRight rfl rfl (hΓ.lftDead hd (by avoid_lft hz₁)) hpc hcf
  case box =>
    intros; rename_i he0 he1 _ ih Γ' G' Z ε' hX hΓ hK hZ hz₀ hz₁
    subst he0 he1
    exact .box rfl rfl (ih Γ' G' Z ε' hX hΓ hK hZ (by avoid_sub hz₀) (by avoid_sub hz₁))
  case bot => intros; rename_i he0 he1 hc _ _ _ _ _ _ _ _ _ _; exact .bot he0 he1 hc
  case mutLoanDeadLeft =>
    intros; rename_i he0 he1 hd _ ih Γ' G' Z ε' hX hΓ hK hZ hz₀ hz₁
    subst he0 he1
    exact .mutLoanDeadLeft rfl rfl (hΓ.lftDead hd (by avoid_lft hz₀))
      (ih Γ' G' Z ε' hX hΓ hK hZ (by avoid_sub hz₀) hz₁)
  case shrLoanLeft =>
    intros; rename_i he0 he1 _ ih Γ' G' Z ε' hX hΓ hK hZ hz₀ hz₁
    subst he0 he1
    exact .shrLoanLeft rfl rfl (ih Γ' G' Z ε' hX hΓ hK hZ (by avoid_sub hz₀) hz₁)
  case mutLoanRight =>
    intros; rename_i α _ _ he0 he1 _ ih Γ' G' Z ε' hX hΓ hK hZ hz₀ hz₁
    subst he0 he1
    exact .mutLoanRight rfl rfl
      (ih (Γ'.kill α) G' Z ε' (hX.kill hZ α (by avoid_lft hz₁)) (hΓ.kill α) (leExcept_killSet_kill hK hZ α)
        (BC.LftCtx.avoids_kill hZ α) hz₀ (by avoid_sub hz₁))
  case shrLoanRight =>
    intros; rename_i he0 he1 _ ih Γ' G' Z ε' hX hΓ hK hZ hz₀ hz₁
    subst he0 he1
    exact .shrLoanRight rfl rfl (ih Γ' G' Z ε' hX hΓ hK hZ hz₀ (by avoid_sub hz₁))
  case tuple =>
    intros; rename_i he0 he1 hlen _ ih Γ' G' Z ε' hX hΓ hK hZ hz₀ hz₁
    subst he0 he1
    exact .tuple rfl rfl hlen (fun i hi =>
      ih i hi Γ' G' Z ε' hX hΓ hK hZ (by avoid_get hz₀) (by avoid_get hz₁))
  case adt =>
    intros; rename_i he0 he1 hd hlenα hlenτ hlft _ hbc ihs Γ' G' Z ε' hX hΓ hK hZ hz₀ hz₁
    subst he0 he1
    exact .adt rfl rfl hd hlenα hlenτ
      (fun i hi => (hlft i hi).leExcept hΓ (avoid_lfts hz₀ _ (List.getElem_mem _))
        (avoid_lfts hz₁ _ (List.getElem_mem _)))
      (fun j hj => ihs j hj Γ' G' Z ε' hX hΓ hK hZ (by avoid_get hz₀) (by avoid_get hz₁))
      (fun j hj hne hg => (hbc j hj (fun h => hne (by subst h; exact hX.2.2.2)) hg).mapP
        (P := fun x => ∀ z ∈ Z, z ∉ x.allLifetimes) (by avoid_get hz₀) (by avoid_get hz₁)
        (fun hx hy h => (BC.subtypeBlock_leExcept (D := D) (Δ := Δ.toBC)).1 h _ _ hΓ hZ hx hy))
  case cons =>
    intros; rename_i he0 he1 hlenτ hargs hlenυ _ ihυ Γ' G' Z ε' hX hΓ hK hZ hz₀ hz₁
    subst he0 he1
    exact .cons rfl rfl hlenτ hargs hlenυ
      (fun k hk => ihυ k hk Γ' G' Z ε' hX hΓ hK hZ (by avoid_get hz₀) (by avoid_get hz₁))
  case consAdt =>
    intros; rename_i he0 he1 hd hlenα hlenτ hargs hn hfields hlenυ _ ihυ Γ' G' Z ε' hX hΓ hK hZ hz₀ hz₁
    subst he0 he1 hfields
    exact .consAdt rfl rfl hd hlenα hlenτ hargs hn rfl hlenυ
      (fun k hk => ihυ k hk Γ' G' Z ε' hX hΓ hK hZ (by avoid_get hz₀)
        (avoid_fieldTypes (avoid_lfts hz₁) (fun τ hτ z hz hm => hz₁ z hz (by
          simp only [BC.Value.allLifetimes, Finset.mem_union]
          exact Or.inr (BC.Values.mem_foldl_allLifetimes hτ hm))) _ (List.getElem_mem _)))
  case adtStruct =>
    intros
    rename_i he0 he1 hd hlenα hone hlenτ hargs hfields hlenυ _ ihυ Γ' G' Z ε' hX hΓ hK hZ hz₀ hz₁
    subst he0 he1 hfields
    exact .adtStruct rfl rfl hd hlenα hone hlenτ hargs rfl hlenυ
      (fun k hk => ihυ k hk Γ' G' Z ε' hX hΓ hK hZ
        (avoid_fieldTypes (avoid_lfts hz₀) (fun τ hτ z hz hm => hz₀ z hz (by
          simp only [BC.Value.allLifetimes, Finset.mem_union]
          exact Or.inr (BC.Values.mem_foldl_allLifetimes hτ hm))) _ (List.getElem_mem _))
        (by avoid_get hz₁))
  case fnPtr =>
    intros; rename_i hεc he0 he1 hfn Γ' G' Z ε' hX hΓ hK hZ hz₀ hz₁
    subst hεc
    have hε' : ε' = .circ := hX.2.2.2
    subst hε'
    exact .fnPtr rfl he0 he1 ((BC.subtypeBlock_leExcept (D := D) (Δ := Δ.toBC)).1 hfn _ _ hK
      (BC.LftCtx.killSet_fresh hZ) hz₀ hz₁)
  case fnPtrPos =>
    intros; rename_i Γ Γo Γ_b G ε τ_fn τ'_fn n C C' τs τs' τ τ' βs hεm he0 he1 hlen hfr hC' hΓo hC
      hsat _ _ ihargs ihret Γ' G' Z ε' hX hΓ hK hZ hz₀ hz₁
    subst he0 he1 hΓo
    have hGG : G' = G := hX.2.1
    subst hGG
    have hcomp := BC.Value.allLifetimes_fnPtr_components (n := n) (C := C) (τs := τs) (τ := τ)
    have hcomp' := BC.Value.allLifetimes_fnPtr_components (n := n) (C := C') (τs := τs') (τ := τ')
    obtain ⟨ρ, ε'', hfix', -, hY, hout, hXρ, hren, hZρ⟩ :=
      hX.swap_away ((BC.Value.fnPtr n C τs τ).allLifetimes ∪
        (BC.Value.fnPtr n C' τs' τ').allLifetimes ∪ G') βs.toFinset hZ
        (fun z hz hm => by
          rcases Finset.mem_union.mp hm with hm | hm
          · exact (Finset.mem_union.mp hm).elim (hz₀ z hz) (hz₁ z hz)
          · exact hX.2.2.1 z hz hm)
    have hβρ : ∀ z ∈ Z.image ρ, z ∉ βs := fun z hz hm => hY z hz (List.mem_toFinset.mpr hm)
    have h₀ : ∀ x ∈ (BC.Value.fnPtr n C τs τ).allLifetimes, x ∈ (BC.Value.fnPtr n C τs τ).allLifetimes ∪
        (BC.Value.fnPtr n C' τs' τ').allLifetimes ∪ G' := fun x hx => by simp [hx]
    have h₁ : ∀ x ∈ (BC.Value.fnPtr n C' τs' τ').allLifetimes, x ∈ (BC.Value.fnPtr n C τs τ).allLifetimes ∪
        (BC.Value.fnPtr n C' τs' τ').allLifetimes ∪ G' := fun x hx => by simp [hx]
    obtain ⟨Γb'', hεm'', hb'', hZb'', hanc''⟩ := Polarity.AddLiveRel.of_posOrPm hεm hXρ.2.2.2
    obtain ⟨hfr', hext, hZo, hsat'⟩ := fnPos_addLive (Γ' := LftCtx.substLifetimes ρ Γ') hXρ.1 hZρ
      hb'' hfr hβρ (openFree_avoids (fun x hx => h₁ x (hcomp'.1 x hx)) hout hβρ)
      (fun c hc => (openFree_avoids (fun x hx => h₀ x (hcomp.1 x hx)) hout hβρ c hc).1) hsat
    have hneg : AddLiveInv (Z.image ρ)
        (Γ.liftExtend βs (BC.LftVarConstraint.openFree (βs.map some) C'))
        ((LftCtx.substLifetimes ρ Γ').liftExtend βs (BC.LftVarConstraint.openFree (βs.map some) C'))
        G' G' (.neg Γ_b) (.neg Γb'') := ⟨hext, rfl, hXρ.2.2.1, Γb'', rfl, hb'', hZb'', hanc''⟩
    have hposI : AddLiveInv (Z.image ρ)
        (Γ.liftExtend βs (BC.LftVarConstraint.openFree (βs.map some) C'))
        ((LftCtx.substLifetimes ρ Γ').liftExtend βs (BC.LftVarConstraint.openFree (βs.map some) C'))
        G' G' (.pos Γ_b) (.pos Γb'') := ⟨hext, rfl, hXρ.2.2.1, Γb'', rfl, hb'', hZb'', hanc''⟩
    have hmid : SharedSubtypeMixed D Δ (LftCtx.substLifetimes ρ Γ') G' ε'' (BC.Value.fnPtr n C τs τ)
        (BC.Value.fnPtr n C' τs' τ') :=
      .fnPtrPos hεm'' rfl rfl hlen hfr' hC' rfl hC hsat'
        (fun k hk => ihargs k hk _ G' (Z.image ρ) (.neg Γb'') hneg hext.leExcept
          (hneg.killSet hZo).leExcept hZo
          (openBody_avoids (fun x hx => h₁ x (hcomp'.2.1 _ (List.getElem_mem (hlen ▸ hk)) x hx))
            hout hβρ)
          (openBody_avoids (fun x hx => h₀ x (hcomp.2.1 _ (List.getElem_mem hk) x hx)) hout hβρ))
        (ihret _ G' (Z.image ρ) (.pos Γb'') hposI hext.leExcept (hposI.killSet hZo).leExcept hZo
          (openBody_avoids (fun x hx => h₀ x (hcomp.2.2 x hx)) hout hβρ)
          (openBody_avoids (fun x hx => h₁ x (hcomp'.2.2 x hx)) hout hβρ))
    have hback := hmid.substLifetimes_pol ρ.symm (Γ' := Γ')
      (BC.LftCtx.substLifetimes_symm ρ Γ'.toLftCtx).symm hren
    rwa [BC.Value.substLifetimes_eq_self (fun x hx => hfix' x (h₀ x hx)),
      BC.Value.substLifetimes_eq_self (fun x hx => hfix' x (h₁ x hx)),
      finset_image_fix (fun x hx => hfix' x (by simp [hx]))] at hback
  case fnPtrLink =>
    intros; rename_i he0 he1 _ ih Γ' G' Z ε' hX hΓ hK hZ hz₀ hz₁
    obtain ⟨hA, hG, hZG, Γb', rfl, hb, hZb, hanc⟩ := hX
    exact .fnPtrLink he0 he1
      (ih Γ' G' Z (.neg Γb') ⟨hA, hG, hZG, Γb', rfl, hb, hZb, hanc⟩ hΓ hK hZ hz₀ hz₁)
  case fnPtrNegKill =>
    intros; rename_i he0 he1 hG₀ hfn hpure hprot Γ' G' Z ε' hX hΓ hK hZ hz₀ hz₁
    obtain ⟨hA, hG, hZG, Γb', rfl, hb, hZb, hanc⟩ := hX
    subst hG
    exact .fnPtrNegKill he0 he1 hG₀ ((BC.subtypeBlock_leExcept (D := D) (Δ := Δ.toBC)).1 hfn _ _
      hΓ.killSet (BC.LftCtx.killSet_fresh hZ) hz₀ hz₁) hpure
      (hprot.addLive hA hZ hb hZb hanc (fun z hz hm => hZG z hz (hG₀ hm)) hz₁)
  case fnPtrNegLocal =>
    intros; rename_i he0 he1 hfn Γ' G' Z ε' hX hΓ hK hZ hz₀ hz₁
    obtain ⟨-, -, -, Γb', rfl, -, -⟩ := hX
    exact .fnPtrNegLocal he0 he1
      ((BC.subtypeBlock_leExcept (D := D) (Δ := Δ.toBC)).1 hfn _ _ hΓ hZ hz₀ hz₁)
  case symbolicElim => intros; exact .symbolicElim (by assumption) (by assumption)
  case symbolicSubtype =>
    intros; rename_i he₀ he₁ _ ih Γ' G' Z ε' hX hΓ hK hZ _ _
    exact .symbolicSubtype he₀ he₁
      (ih Γ' G' Z ε' hX hΓ hK hZ (by simp [BC.Value.allLifetimes]) (by simp [BC.Value.allLifetimes]))
  case ifThenElse =>
    intros; rename_i he₀ he₁ _ _ ih₀ ih₁ Γ' G' Z ε' hX hΓ hK hZ hz₀ hz₁
    subst he₀ he₁
    exact .ifThenElse rfl rfl (ih₀ Γ' G' Z ε' hX hΓ hK hZ (by avoid_sub hz₀) (by avoid_sub hz₁))
      (ih₁ Γ' G' Z ε' hX hΓ hK hZ (by avoid_sub hz₀) (by avoid_sub hz₁))
  case covariant =>
    intros; rename_i _ ih Γ' G' Z ε' hX hΓ hK hZ hz₀ hz₁
    exact .covariant (ih Γ' G' Z ε' hX hΓ hK hZ hz₀ hz₁)
  case contravariant =>
    intros; rename_i _ ih Γ' G' Z ε' hX hΓ hK hZ hz₀ hz₁
    exact .contravariant (ih Γ' G' Z ε' hX hΓ hK hZ hz₁ hz₀)
  case invariant =>
    intros; rename_i _ _ ih ih' Γ' G' Z ε' hX hΓ hK hZ hz₀ hz₁
    exact .invariant (ih Γ' G' Z ε' hX hΓ hK hZ hz₀ hz₁) (ih' Γ' G' Z ε' hX hΓ hK hZ hz₁ hz₀)

set_option maxHeartbeats 1600000 in
/-- Proven together: mixed subtyping and mixed forgettability under `Reorg-FreshLifetime`
    `Z`. -/
private theorem addLiveBlock {D : BC.DeclCtx} {Δ : TyVarCtx} :
    (∀ {Γ : LftCtx} {G : Finset BC.Lifetime} {ε : Polarity} {Α : BC.LftSet} {τ₀ τ₁ : BC.Value},
      SubtypeMixed D Δ Γ G ε Α τ₀ τ₁ → ∀ (Γ' : LftCtx) (G' Z : Finset BC.Lifetime) (ε' : Polarity),
      AddLiveInv Z Γ Γ' G G' ε ε' →
      BC.Ctx.LeExcept Z Γ.toLftCtx Γ'.toLftCtx →
      BC.Ctx.LeExcept Z (Γ.toLftCtx.killSet G) (Γ'.toLftCtx.killSet G') →
      (∀ z ∈ Z, z ∉ Γ.toLftCtx.live) → (∀ z ∈ Z, z ∉ τ₀.allLifetimes) →
      (∀ z ∈ Z, z ∉ τ₁.allLifetimes) → (∀ z ∈ Z, z ∉ Α.lifetimes) →
      SubtypeMixed D Δ Γ' G' ε' Α τ₀ τ₁) ∧
    (∀ {Γ : LftCtx} {G : Finset BC.Lifetime} {ε : Polarity} {Α : BC.LftSet} {inside : Bool} {τ : BC.Value},
      ForgettableMixed D Δ Γ G ε Α inside τ → ∀ (Γ' : LftCtx) (G' Z : Finset BC.Lifetime) (ε' : Polarity),
      AddLiveInv Z Γ Γ' G G' ε ε' →
      BC.Ctx.LeExcept Z Γ.toLftCtx Γ'.toLftCtx →
      BC.Ctx.LeExcept Z (Γ.toLftCtx.killSet G) (Γ'.toLftCtx.killSet G') →
      (∀ z ∈ Z, z ∉ Γ.toLftCtx.live) → (∀ z ∈ Z, z ∉ τ.allLifetimes) →
      (∀ z ∈ Z, z ∉ Α.lifetimes) →
      ForgettableMixed D Δ Γ' G' ε' Α inside τ) := by
  refine ⟨@SubtypeMixed.rec D Δ
    (motive_1 := fun Γ G ε Α τ₀ τ₁ _ => ∀ (Γ' : LftCtx) (G' Z : Finset BC.Lifetime) (ε' : Polarity),
      AddLiveInv Z Γ Γ' G G' ε ε' →
      BC.Ctx.LeExcept Z Γ.toLftCtx Γ'.toLftCtx →
      BC.Ctx.LeExcept Z (Γ.toLftCtx.killSet G) (Γ'.toLftCtx.killSet G') →
      (∀ z ∈ Z, z ∉ Γ.toLftCtx.live) → (∀ z ∈ Z, z ∉ τ₀.allLifetimes) →
      (∀ z ∈ Z, z ∉ τ₁.allLifetimes) → (∀ z ∈ Z, z ∉ Α.lifetimes) →
      SubtypeMixed D Δ Γ' G' ε' Α τ₀ τ₁)
    (motive_2 := fun Γ G ε p τ₀ τ₁ _ => ∀ (Γ' : LftCtx) (G' Z : Finset BC.Lifetime) (ε' : Polarity),
      AddLiveInv Z Γ Γ' G G' ε ε' →
      BC.Ctx.LeExcept Z Γ.toLftCtx Γ'.toLftCtx →
      BC.Ctx.LeExcept Z (Γ.toLftCtx.killSet G) (Γ'.toLftCtx.killSet G') →
      (∀ z ∈ Z, z ∉ Γ.toLftCtx.live) → (∀ z ∈ Z, z ∉ τ₀.allLifetimes) →
      (∀ z ∈ Z, z ∉ τ₁.allLifetimes) → SubtypeMixedV D Δ Γ' G' ε' p τ₀ τ₁)
    (motive_3 := fun Γ G ε Α inside τ _ => ∀ (Γ' : LftCtx) (G' Z : Finset BC.Lifetime) (ε' : Polarity),
      AddLiveInv Z Γ Γ' G G' ε ε' →
      BC.Ctx.LeExcept Z Γ.toLftCtx Γ'.toLftCtx →
      BC.Ctx.LeExcept Z (Γ.toLftCtx.killSet G) (Γ'.toLftCtx.killSet G') →
      (∀ z ∈ Z, z ∉ Γ.toLftCtx.live) → (∀ z ∈ Z, z ∉ τ.allLifetimes) →
      (∀ z ∈ Z, z ∉ Α.lifetimes) →
      ForgettableMixed D Δ Γ' G' ε' Α inside τ)
    ?refl ?transRule ?literalValue ?mutBorrow ?shrBorrow ?mutLoan ?resBorrow ?resBorrowActivate
    ?resBorrowRight ?resLoan ?resLoanActivate ?resLoanDeadRight ?shrLoan ?shrLoanSubsumed ?box
    ?bot ?mutLoanDeadLeft ?shrLoanDeadLeft ?mutLoanRight ?mutLoanSame ?shrLoanRight ?tuple ?adt
    ?cons ?consAdt ?adtStruct ?fnPtr ?fnPtrPos ?fnPtrLink ?fnPtrNegKill ?fnPtrNegLocal ?symbolicElim ?symbolicSubtype ?ifThenElse ?covariant
    ?contravariant ?invariant ?fVar ?fBox ?fLit ?fShrBorrow ?fBot ?fFnPtr ?fTuple ?fMutLoan
    ?fShrLoan ?fMutBorrow ?fResBorrow ?fResLoan ?fAdt ?fCons ?fStruct ?fSymbolic ?fIfThenElse,
    @ForgettableMixed.rec D Δ
    (motive_1 := fun Γ G ε Α τ₀ τ₁ _ => ∀ (Γ' : LftCtx) (G' Z : Finset BC.Lifetime) (ε' : Polarity),
      AddLiveInv Z Γ Γ' G G' ε ε' →
      BC.Ctx.LeExcept Z Γ.toLftCtx Γ'.toLftCtx →
      BC.Ctx.LeExcept Z (Γ.toLftCtx.killSet G) (Γ'.toLftCtx.killSet G') →
      (∀ z ∈ Z, z ∉ Γ.toLftCtx.live) → (∀ z ∈ Z, z ∉ τ₀.allLifetimes) →
      (∀ z ∈ Z, z ∉ τ₁.allLifetimes) → (∀ z ∈ Z, z ∉ Α.lifetimes) →
      SubtypeMixed D Δ Γ' G' ε' Α τ₀ τ₁)
    (motive_2 := fun Γ G ε p τ₀ τ₁ _ => ∀ (Γ' : LftCtx) (G' Z : Finset BC.Lifetime) (ε' : Polarity),
      AddLiveInv Z Γ Γ' G G' ε ε' →
      BC.Ctx.LeExcept Z Γ.toLftCtx Γ'.toLftCtx →
      BC.Ctx.LeExcept Z (Γ.toLftCtx.killSet G) (Γ'.toLftCtx.killSet G') →
      (∀ z ∈ Z, z ∉ Γ.toLftCtx.live) → (∀ z ∈ Z, z ∉ τ₀.allLifetimes) →
      (∀ z ∈ Z, z ∉ τ₁.allLifetimes) → SubtypeMixedV D Δ Γ' G' ε' p τ₀ τ₁)
    (motive_3 := fun Γ G ε Α inside τ _ => ∀ (Γ' : LftCtx) (G' Z : Finset BC.Lifetime) (ε' : Polarity),
      AddLiveInv Z Γ Γ' G G' ε ε' →
      BC.Ctx.LeExcept Z Γ.toLftCtx Γ'.toLftCtx →
      BC.Ctx.LeExcept Z (Γ.toLftCtx.killSet G) (Γ'.toLftCtx.killSet G') →
      (∀ z ∈ Z, z ∉ Γ.toLftCtx.live) → (∀ z ∈ Z, z ∉ τ.allLifetimes) →
      (∀ z ∈ Z, z ∉ Α.lifetimes) →
      ForgettableMixed D Δ Γ' G' ε' Α inside τ)
    ?refl ?transRule ?literalValue ?mutBorrow ?shrBorrow ?mutLoan ?resBorrow ?resBorrowActivate
    ?resBorrowRight ?resLoan ?resLoanActivate ?resLoanDeadRight ?shrLoan ?shrLoanSubsumed ?box
    ?bot ?mutLoanDeadLeft ?shrLoanDeadLeft ?mutLoanRight ?mutLoanSame ?shrLoanRight ?tuple ?adt
    ?cons ?consAdt ?adtStruct ?fnPtr ?fnPtrPos ?fnPtrLink ?fnPtrNegKill ?fnPtrNegLocal ?symbolicElim ?symbolicSubtype ?ifThenElse ?covariant
    ?contravariant ?invariant ?fVar ?fBox ?fLit ?fShrBorrow ?fBot ?fFnPtr ?fTuple ?fMutLoan
    ?fShrLoan ?fMutBorrow ?fResBorrow ?fResLoan ?fAdt ?fCons ?fStruct ?fSymbolic ?fIfThenElse⟩
  case refl => intros; rename_i heq _ _ _ _ _ _ _ _ _ _ _; exact .refl heq
  case transRule =>
    intros; rename_i Γ G ε Α τ₀ τ₁ τ₂ _ _ ih₀ ih₁ Γ' G' Z ε' hX hΓ hK hZ hz₀ hz₂ hzA
    have hGG : G' = G := hX.2.1
    subst hGG
    obtain ⟨ρ, ε'', hfix', -, hY, hout, hXρ, hren, hZρ⟩ :=
      hX.swap_away (τ₀.allLifetimes ∪ τ₂.allLifetimes ∪ G' ∪ Α.lifetimes) τ₁.allLifetimes hZ
        (fun z hz hm => by
          rcases Finset.mem_union.mp hm with hm | hm
          · rcases Finset.mem_union.mp hm with hm | hm
            · exact (Finset.mem_union.mp hm).elim (hz₀ z hz) (hz₂ z hz)
            · exact hX.2.2.1 z hz hm
          · exact hzA z hz hm)
    have hz₀ρ : ∀ z ∈ Z.image ρ, z ∉ τ₀.allLifetimes := fun z hz hm => hout z hz (by simp [hm])
    have hz₂ρ : ∀ z ∈ Z.image ρ, z ∉ τ₂.allLifetimes := fun z hz hm => hout z hz (by simp [hm])
    have hzAρ : ∀ z ∈ Z.image ρ, z ∉ Α.lifetimes := fun z hz hm => hout z hz (by simp [hm])
    have hmid := SubtypeMixed.transRule
      (ih₀ _ _ _ _ hXρ hXρ.1.leExcept (hXρ.killSet hZρ).leExcept hZρ hz₀ρ hY hzAρ)
      (ih₁ _ _ _ _ hXρ hXρ.1.leExcept (hXρ.killSet hZρ).leExcept hZρ hY hz₂ρ hzAρ)
    have hback := hmid.substLifetimes_pol ρ.symm (Γ' := Γ')
      (BC.LftCtx.substLifetimes_symm ρ Γ'.toLftCtx).symm hren
    rwa [BC.Value.substLifetimes_eq_self (fun x hx => hfix' x (by simp [hx])),
      BC.Value.substLifetimes_eq_self (fun x hx => hfix' x (by simp [hx])),
      finset_image_fix (fun x hx => hfix' x (by simp [hx])),
      BC.LftSet.image_eq_self (fun x hx => hfix' x (by simp [hx]))] at hback
  case literalValue => intros; exact .literalValue (by assumption) (by assumption)
  case mutBorrow =>
    intros; rename_i he0 he1 hle _ _ ihp ihc Γ' G' Z ε' hX hΓ hK hZ hz₀ hz₁ hzA
    subst he0 he1
    exact .mutBorrow rfl rfl (hΓ.lftLe hle (by avoid_lft hz₁))
      (ihp Γ' G' Z ε' hX hΓ hK hZ (by avoid_sub hz₁) (by avoid_sub hz₀) BC.LftSet.lifetimes_empty)
      ((ihc Γ' G' Z ε' hX hΓ hK hZ (by avoid_sub hz₀) (by avoid_sub hz₁)
        (BC.LftSet.lifetimes_filterLe hZ _ _)).change_alpha_pol
        (BC.LftSet.filterLe_leExcept hΓ hZ))
  case shrBorrow =>
    intros; rename_i he0 he1 hle hs Γ' G' Z ε' hX hΓ hK hZ hz₀ hz₁ hzA
    subst he0 he1
    exact .shrBorrow rfl rfl (hΓ.lftLe hle (by avoid_lft hz₁))
      (sharedAddLiveBlock hs Γ' G' Z ε' hX hΓ hK hZ (by avoid_sub hz₀) (by avoid_sub hz₁))
  case mutLoan =>
    intros; rename_i he0 he1 hle _ ih Γ' G' Z ε' hX hΓ hK hZ hz₀ hz₁ hzA
    subst he0 he1
    exact .mutLoan rfl rfl (hΓ.lftLe hle (by avoid_lft hz₀))
      (ih Γ' G' Z ε' hX hΓ hK hZ (by avoid_sub hz₀) (by avoid_sub hz₁) hzA)
  case resBorrow =>
    intros; rename_i he0 he1 hα hβ _ _ ihp ihf Γ' G' Z ε' hX hΓ hK hZ hz₀ hz₁ hzA
    subst he0 he1
    exact .resBorrow rfl rfl (hΓ.lftLe hα (by avoid_lft hz₀)) (hΓ.lftLe hβ (by avoid_lft hz₁))
      ((ihp Γ' G' Z ε' hX hΓ hK hZ (by avoid_sub hz₀) (by avoid_sub hz₁)
        (BC.LftSet.lifetimes_filterLe hZ _ _)).change_alpha_pol
        (BC.LftSet.filterLe_leExcept hΓ hZ))
      (ihf Γ' G' Z ε' hX hΓ hK hZ (by avoid_sub hz₁) (by avoid_sub hz₀) BC.LftSet.lifetimes_empty)
  case resBorrowActivate =>
    intros; rename_i he0 he1 hd Γ' G' Z ε' hX hΓ hK hZ hz₀ hz₁ hzA
    subst he0 he1
    exact .resBorrowActivate rfl rfl (hΓ.lftDead hd (by avoid_lft hz₀))
  case resBorrowRight =>
    intros; rename_i he0 he1 _ _ _ _ _ _ _ _ _ _ _; exact .resBorrowRight he0 he1
  case resLoan =>
    intros; rename_i he0 he1 hα hβ _ _ _ ihp ihc ihf Γ' G' Z ε' hX hΓ hK hZ hz₀ hz₁ hzA
    subst he0 he1
    exact .resLoan rfl rfl (hΓ.lftLe hα (by avoid_lft hz₁)) (hΓ.lftLe hβ (by avoid_lft hz₀))
      (ihp Γ' G' Z ε' hX hΓ hK hZ (by avoid_sub hz₁) (by avoid_sub hz₀) BC.LftSet.lifetimes_empty)
      ((ihc Γ' G' Z ε' hX hΓ hK hZ (by avoid_sub hz₀) (by avoid_sub hz₁)
        (BC.LftSet.lifetimes_filterLe hZ _ _)).change_alpha_pol
        (BC.LftSet.filterLe_leExcept hΓ hZ))
      (ihf Γ' G' Z ε' hX hΓ hK hZ (by avoid_sub hz₀) (by avoid_sub hz₁) hzA)
  case resLoanActivate =>
    intros; rename_i he0 he1 hd hcf _ hfg Γ' G' Z ε' hX hΓ hK hZ hz₀ hz₁ hzA
    subst he0 he1
    exact .resLoanActivate rfl rfl (hΓ.lftDead hd (by avoid_lft hz₀)) hcf
      (hfg Γ' G' Z ε' hX hΓ hK hZ (fun z hz hm => hz₀ z hz (by
        simp only [BC.Value.allLifetimes, Finset.mem_union] at hm ⊢; tauto))
        BC.LftSet.lifetimes_empty)
  case resLoanDeadRight =>
    intros; rename_i he0 he1 hd hpc hcf Γ' G' Z ε' hX hΓ hK hZ hz₀ hz₁ hzA
    subst he0 he1
    exact .resLoanDeadRight rfl rfl (hΓ.lftDead hd (by avoid_lft hz₁)) hpc hcf
  case shrLoan =>
    intros; rename_i he0 he1 hle _ ih Γ' G' Z ε' hX hΓ hK hZ hz₀ hz₁ hzA
    subst he0 he1
    exact .shrLoan rfl rfl (hΓ.lftLe hle (by avoid_lft hz₀))
      (ih Γ' G' Z ε' hX hΓ hK hZ (by avoid_sub hz₀) (by avoid_sub hz₁)
        (BC.LftSet.lifetimes_insert hzA (by avoid_lft hz₁)))
  case shrLoanSubsumed =>
    intros; rename_i he0 he1 hmem hle _ ih Γ' G' Z ε' hX hΓ hK hZ hz₀ hz₁ hzA
    subst he0 he1
    exact .shrLoanSubsumed rfl rfl hmem (hΓ.lftLe hle (by avoid_lft hz₀))
      (ih Γ' G' Z ε' hX hΓ hK hZ (by avoid_sub hz₀) hz₁ hzA)
  case box =>
    intros; rename_i he0 he1 _ ih Γ' G' Z ε' hX hΓ hK hZ hz₀ hz₁ hzA
    subst he0 he1
    exact .box rfl rfl (ih Γ' G' Z ε' hX hΓ hK hZ (by avoid_sub hz₀) (by avoid_sub hz₁) hzA)
  case bot =>
    intros; rename_i he0 he1 _ hcompat hfg Γ' G' Z ε' hX hΓ hK hZ hz₀ hz₁ hzA
    subst he0 he1
    exact .bot rfl rfl (hfg Γ' G' Z ε' hX hΓ hK hZ hz₀ hzA) hcompat
  case mutLoanDeadLeft =>
    intros; rename_i he0 he1 hdead _ ih Γ' G' Z ε' hX hΓ hK hZ hz₀ hz₁ hzA
    subst he0 he1
    exact .mutLoanDeadLeft rfl rfl (hΓ.lftDead hdead (by avoid_lft hz₀))
      (ih Γ' G' Z ε' hX hΓ hK hZ (by avoid_sub hz₀) hz₁ hzA)
  case shrLoanDeadLeft =>
    intros; rename_i he0 he1 hdead _ ih Γ' G' Z ε' hX hΓ hK hZ hz₀ hz₁ hzA
    subst he0 he1
    exact .shrLoanDeadLeft rfl rfl (hΓ.lftDead hdead (by avoid_lft hz₀))
      (ih Γ' G' Z ε' hX hΓ hK hZ (by avoid_sub hz₀) hz₁ hzA)
  case mutLoanRight =>
    intros; rename_i α _ _ he0 he1 _ _ ih hfg Γ' G' Z ε' hX hΓ hK hZ hz₀ hz₁ hzA
    subst he0 he1
    exact .mutLoanRight rfl rfl
      (ih (Γ'.kill α) G' Z ε' (hX.kill hZ α (by avoid_lft hz₁)) (hΓ.kill α) (leExcept_killSet_kill hK hZ α)
        (BC.LftCtx.avoids_kill hZ α) hz₀ (by avoid_sub hz₁) hzA)
      (hfg Γ' G' Z ε' hX hΓ hK hZ hz₀ hzA)
  case mutLoanSame =>
    intros; rename_i he0 he1 _ ih Γ' G' Z ε' hX hΓ hK hZ hz₀ hz₁ hzA
    subst he0 he1
    exact .mutLoanSame rfl rfl (ih Γ' G' Z ε' hX hΓ hK hZ hz₀ (by avoid_sub hz₁) hzA)
  case shrLoanRight =>
    intros; rename_i he0 he1 _ ih Γ' G' Z ε' hX hΓ hK hZ hz₀ hz₁ hzA
    subst he0 he1
    exact .shrLoanRight rfl rfl (ih Γ' G' Z ε' hX hΓ hK hZ hz₀ (by avoid_sub hz₁)
      (BC.LftSet.lifetimes_insert hzA (by avoid_lft hz₁)))
  case tuple =>
    intros; rename_i he0 he1 hlen _ ih Γ' G' Z ε' hX hΓ hK hZ hz₀ hz₁ hzA
    subst he0 he1
    exact .tuple rfl rfl hlen (fun i hi =>
      ih i hi Γ' G' Z ε' hX hΓ hK hZ (by avoid_get hz₀) (by avoid_get hz₁) hzA)
  case adt =>
    intros; rename_i he0 he1 hd hlenα hlenτ hlft _ hbc ihs Γ' G' Z ε' hX hΓ hK hZ hz₀ hz₁ hzA
    subst he0 he1
    exact .adt rfl rfl hd hlenα hlenτ
      (fun i hi => (hlft i hi).leExcept hΓ (avoid_lfts hz₀ _ (List.getElem_mem _))
        (avoid_lfts hz₁ _ (List.getElem_mem _)))
      (fun j hj => ihs j hj Γ' G' Z ε' hX hΓ hK hZ (by avoid_get hz₀) (by avoid_get hz₁))
      (fun j hj hne hg => (hbc j hj (fun h => hne (by subst h; exact hX.2.2.2)) hg).mapP
        (P := fun x => ∀ z ∈ Z, z ∉ x.allLifetimes) (by avoid_get hz₀) (by avoid_get hz₁)
        (fun hx hy h => (BC.subtypeBlock_leExcept (D := D) (Δ := Δ.toBC)).2.1 h _ _ hΓ hZ hx hy
          BC.LftSet.lifetimes_empty))
  case cons =>
    intros; rename_i he0 he1 hlenτ hargs hlenυ _ ihυ Γ' G' Z ε' hX hΓ hK hZ hz₀ hz₁ hzA
    subst he0 he1
    exact .cons rfl rfl hlenτ hargs hlenυ
      (fun k hk => ihυ k hk Γ' G' Z ε' hX hΓ hK hZ (by avoid_get hz₀) (by avoid_get hz₁) hzA)
  case consAdt =>
    intros
    rename_i he0 he1 hd hlenα hlenτ hargs hn hfields hlenυ _ ihυ Γ' G' Z ε' hX hΓ hK hZ hz₀ hz₁ hzA
    subst he0 he1 hfields
    exact .consAdt rfl rfl hd hlenα hlenτ hargs hn rfl hlenυ
      (fun k hk => ihυ k hk Γ' G' Z ε' hX hΓ hK hZ (by avoid_get hz₀)
        (avoid_fieldTypes (avoid_lfts hz₁) (fun τ hτ z hz hm => hz₁ z hz (by
          simp only [BC.Value.allLifetimes, Finset.mem_union]
          exact Or.inr (BC.Values.mem_foldl_allLifetimes hτ hm))) _ (List.getElem_mem _))
        hzA)
  case adtStruct =>
    intros
    rename_i he0 he1 hd hlenα hone hlenτ hargs hfields hlenυ _ ihυ Γ' G' Z ε' hX hΓ hK hZ hz₀ hz₁
      hzA
    subst he0 he1 hfields
    exact .adtStruct rfl rfl hd hlenα hone hlenτ hargs rfl hlenυ
      (fun k hk => ihυ k hk Γ' G' Z ε' hX hΓ hK hZ
        (avoid_fieldTypes (avoid_lfts hz₀) (fun τ hτ z hz hm => hz₀ z hz (by
          simp only [BC.Value.allLifetimes, Finset.mem_union]
          exact Or.inr (BC.Values.mem_foldl_allLifetimes hτ hm))) _ (List.getElem_mem _))
        (by avoid_get hz₁) hzA)
  case fnPtr =>
    intros; rename_i hεc he0 he1 hfn Γ' G' Z ε' hX hΓ hK hZ hz₀ hz₁ hzA
    subst hεc
    have hε' : ε' = .circ := hX.2.2.2
    subst hε'
    exact .fnPtr rfl he0 he1 ((BC.subtypeBlock_leExcept (D := D) (Δ := Δ.toBC)).2.1 hfn _ _ hK
      (BC.LftCtx.killSet_fresh hZ) hz₀ hz₁ hzA)
  case fnPtrPos =>
    intros; rename_i Γ Γo Γ_b G ε Α τ_fn τ'_fn n C C' τs τs' τ τ' βs hεm he0 he1 hlen hfr hC' hΓo hC
      hsat _ _ ihargs ihret Γ' G' Z ε' hX hΓ hK hZ hz₀ hz₁ hzA
    subst he0 he1 hΓo
    have hGG : G' = G := hX.2.1
    subst hGG
    have hcomp := BC.Value.allLifetimes_fnPtr_components (n := n) (C := C) (τs := τs) (τ := τ)
    have hcomp' := BC.Value.allLifetimes_fnPtr_components (n := n) (C := C') (τs := τs') (τ := τ')
    obtain ⟨ρ, ε'', hfix', -, hY, hout, hXρ, hren, hZρ⟩ :=
      hX.swap_away ((BC.Value.fnPtr n C τs τ).allLifetimes ∪
        (BC.Value.fnPtr n C' τs' τ').allLifetimes ∪ G' ∪ Α.lifetimes) βs.toFinset hZ
        (fun z hz hm => by
          rcases Finset.mem_union.mp hm with hm | hm
          · rcases Finset.mem_union.mp hm with hm | hm
            · exact (Finset.mem_union.mp hm).elim (hz₀ z hz) (hz₁ z hz)
            · exact hX.2.2.1 z hz hm
          · exact hzA z hz hm)
    have hβρ : ∀ z ∈ Z.image ρ, z ∉ βs := fun z hz hm => hY z hz (List.mem_toFinset.mpr hm)
    have h₀ : ∀ x ∈ (BC.Value.fnPtr n C τs τ).allLifetimes, x ∈ (BC.Value.fnPtr n C τs τ).allLifetimes ∪
        (BC.Value.fnPtr n C' τs' τ').allLifetimes ∪ G' ∪ Α.lifetimes := fun x hx => by simp [hx]
    have h₁ : ∀ x ∈ (BC.Value.fnPtr n C' τs' τ').allLifetimes, x ∈ (BC.Value.fnPtr n C τs τ).allLifetimes ∪
        (BC.Value.fnPtr n C' τs' τ').allLifetimes ∪ G' ∪ Α.lifetimes := fun x hx => by simp [hx]
    obtain ⟨Γb'', hεm'', hb'', hZb'', hanc''⟩ := Polarity.AddLiveRel.of_posOrPm hεm hXρ.2.2.2
    obtain ⟨hfr', hext, hZo, hsat'⟩ := fnPos_addLive (Γ' := LftCtx.substLifetimes ρ Γ') hXρ.1 hZρ
      hb'' hfr hβρ (openFree_avoids (fun x hx => h₁ x (hcomp'.1 x hx)) hout hβρ)
      (fun c hc => (openFree_avoids (fun x hx => h₀ x (hcomp.1 x hx)) hout hβρ c hc).1) hsat
    have hneg : AddLiveInv (Z.image ρ)
        (Γ.liftExtend βs (BC.LftVarConstraint.openFree (βs.map some) C'))
        ((LftCtx.substLifetimes ρ Γ').liftExtend βs (BC.LftVarConstraint.openFree (βs.map some) C'))
        G' G' (.neg Γ_b) (.neg Γb'') := ⟨hext, rfl, hXρ.2.2.1, Γb'', rfl, hb'', hZb'', hanc''⟩
    have hposI : AddLiveInv (Z.image ρ)
        (Γ.liftExtend βs (BC.LftVarConstraint.openFree (βs.map some) C'))
        ((LftCtx.substLifetimes ρ Γ').liftExtend βs (BC.LftVarConstraint.openFree (βs.map some) C'))
        G' G' (.pos Γ_b) (.pos Γb'') := ⟨hext, rfl, hXρ.2.2.1, Γb'', rfl, hb'', hZb'', hanc''⟩
    have hmid : SubtypeMixed D Δ (LftCtx.substLifetimes ρ Γ') G' ε'' Α (BC.Value.fnPtr n C τs τ)
        (BC.Value.fnPtr n C' τs' τ') :=
      .fnPtrPos hεm'' rfl rfl hlen hfr' hC' rfl hC hsat'
        (fun k hk => ihargs k hk _ G' (Z.image ρ) (.neg Γb'') hneg hext.leExcept
          (hneg.killSet hZo).leExcept hZo
          (openBody_avoids (fun x hx => h₁ x (hcomp'.2.1 _ (List.getElem_mem (hlen ▸ hk)) x hx))
            hout hβρ)
          (openBody_avoids (fun x hx => h₀ x (hcomp.2.1 _ (List.getElem_mem hk) x hx)) hout hβρ)
            BC.LftSet.lifetimes_empty)
        (ihret _ G' (Z.image ρ) (.pos Γb'') hposI hext.leExcept (hposI.killSet hZo).leExcept hZo
          (openBody_avoids (fun x hx => h₀ x (hcomp.2.2 x hx)) hout hβρ)
          (openBody_avoids (fun x hx => h₁ x (hcomp'.2.2 x hx)) hout hβρ)
            BC.LftSet.lifetimes_empty)
    have hback := hmid.substLifetimes_pol ρ.symm (Γ' := Γ')
      (BC.LftCtx.substLifetimes_symm ρ Γ'.toLftCtx).symm hren
    rwa [BC.Value.substLifetimes_eq_self (fun x hx => hfix' x (h₀ x hx)),
      BC.Value.substLifetimes_eq_self (fun x hx => hfix' x (h₁ x hx)),
      finset_image_fix (fun x hx => hfix' x (by simp [hx])),
      BC.LftSet.image_eq_self (fun x hx => hfix' x (by simp [hx]))] at hback
  case fnPtrLink =>
    intros; rename_i he0 he1 _ ih Γ' G' Z ε' hX hΓ hK hZ hz₀ hz₁ hzA
    obtain ⟨hA, hG, hZG, Γb', rfl, hb, hZb, hanc⟩ := hX
    exact .fnPtrLink he0 he1
      (ih Γ' G' Z (.neg Γb') ⟨hA, hG, hZG, Γb', rfl, hb, hZb, hanc⟩ hΓ hK hZ hz₀ hz₁ hzA)
  case fnPtrNegKill =>
    intros; rename_i he0 he1 hG₀ hfn hpure hprot Γ' G' Z ε' hX hΓ hK hZ hz₀ hz₁ hzA
    obtain ⟨hA, hG, hZG, Γb', rfl, hb, hZb, hanc⟩ := hX
    subst hG
    exact .fnPtrNegKill he0 he1 hG₀ ((BC.subtypeBlock_leExcept (D := D) (Δ := Δ.toBC)).2.1 hfn _ _
      hΓ.killSet (BC.LftCtx.killSet_fresh hZ) hz₀ hz₁ hzA) hpure
      (hprot.addLive hA hZ hb hZb hanc (fun z hz hm => hZG z hz (hG₀ hm)) hz₁)
  case fnPtrNegLocal =>
    intros; rename_i he0 he1 hfn Γ' G' Z ε' hX hΓ hK hZ hz₀ hz₁ hzA
    obtain ⟨-, -, -, Γb', rfl, -, -⟩ := hX
    exact .fnPtrNegLocal he0 he1
      ((BC.subtypeBlock_leExcept (D := D) (Δ := Δ.toBC)).2.1 hfn _ _ hΓ hZ hz₀ hz₁ hzA)
  case symbolicElim => intros; exact .symbolicElim (by assumption) (by assumption)
  case symbolicSubtype =>
    intros; rename_i he₀ he₁ _ ih Γ' G' Z ε' hX hΓ hK hZ _ _ hzA
    exact .symbolicSubtype he₀ he₁
      (ih Γ' G' Z ε' hX hΓ hK hZ (by simp [BC.Value.allLifetimes]) (by simp [BC.Value.allLifetimes])
        hzA)
  case ifThenElse =>
    intros; rename_i he₀ he₁ _ _ ih₀ ih₁ Γ' G' Z ε' hX hΓ hK hZ hz₀ hz₁ hzA
    subst he₀ he₁
    exact .ifThenElse rfl rfl (ih₀ Γ' G' Z ε' hX hΓ hK hZ (by avoid_sub hz₀) (by avoid_sub hz₁) hzA)
      (ih₁ Γ' G' Z ε' hX hΓ hK hZ (by avoid_sub hz₀) (by avoid_sub hz₁) hzA)
  case covariant =>
    intros; rename_i _ ih Γ' G' Z ε' hX hΓ hK hZ hz₀ hz₁
    exact .covariant (ih Γ' G' Z ε' hX hΓ hK hZ hz₀ hz₁ BC.LftSet.lifetimes_empty)
  case contravariant =>
    intros; rename_i _ ih Γ' G' Z ε' hX hΓ hK hZ hz₀ hz₁
    exact .contravariant (ih Γ' G' Z ε' hX hΓ hK hZ hz₁ hz₀ BC.LftSet.lifetimes_empty)
  case invariant =>
    intros; rename_i _ _ ih ih' Γ' G' Z ε' hX hΓ hK hZ hz₀ hz₁
    exact .invariant (ih Γ' G' Z ε' hX hΓ hK hZ hz₀ hz₁ BC.LftSet.lifetimes_empty)
      (ih' Γ' G' Z ε' hX hΓ hK hZ hz₁ hz₀ BC.LftSet.lifetimes_empty)
  case fVar => intros; rename_i hv hc _ _ _ _ _ _ _ _ _ _; exact .var hv hc
  case fBox =>
    intros; rename_i hv _ ih Γ' G' Z ε' hX hΓ hK hZ hzv hzA
    subst hv
    exact .box rfl (ih Γ' G' Z ε' hX hΓ hK hZ (by avoid_sub hzv) hzA)
  case fLit => intros; rename_i hv _ _ _ _ _ _ _ _ _ _; exact .lit hv
  case fShrBorrow => intros; rename_i hv _ _ _ _ _ _ _ _ _ _; exact .shrBorrow hv
  case fBot => intros; rename_i hv _ _ _ _ _ _ _ _ _ _; exact .bot hv
  case fFnPtr => intros; rename_i hv _ _ _ _ _ _ _ _ _ _; exact .fnPtr hv
  case fTuple =>
    intros; rename_i hv _ ih Γ' G' Z ε' hX hΓ hK hZ hzv hzA
    subst hv
    exact .tuple rfl (fun i hi => ih i hi Γ' G' Z ε' hX hΓ hK hZ (by avoid_get hzv) hzA)
  case fMutLoan =>
    intros; rename_i hv _ hallow ih Γ' G' Z ε' hX hΓ hK hZ hzv hzA
    subst hv
    exact .mutLoan rfl (ih Γ' G' Z ε' hX hΓ hK hZ (by avoid_sub hzv) hzA)
      (hallow.imp_right fun hd => hΓ.lftDead hd (by avoid_lft hzv))
  case fShrLoan =>
    intros; rename_i hv _ hallow ih Γ' G' Z ε' hX hΓ hK hZ hzv hzA
    subst hv
    refine .shrLoan rfl (ih Γ' G' Z ε' hX hΓ hK hZ (by avoid_sub hzv) hzA) (hallow.imp_right ?_)
    rintro (hdead | ⟨γ, hγ, hle⟩)
    · exact Or.inl (hΓ.lftDead hdead (by avoid_lft hzv))
    · exact Or.inr ⟨γ, hγ, hΓ.lftLe hle (by avoid_lft hzv)⟩
  case fMutBorrow =>
    intros; rename_i β _ _ hv _ _ ihs ihc Γ' G' Z ε' hX hΓ hK hZ hzv hzA
    subst hv
    exact .mutBorrow rfl
      (ihs (Γ'.kill β) G' Z ε' (hX.kill hZ β (by avoid_lft hzv)) (hΓ.kill β) (leExcept_killSet_kill hK hZ β)
        (BC.LftCtx.avoids_kill hZ β) (by avoid_sub hzv) (by avoid_sub hzv)
        BC.LftSet.lifetimes_empty)
      (ihc Γ' G' Z ε' hX hΓ hK hZ (by avoid_sub hzv) BC.LftSet.lifetimes_empty)
  case fResBorrow =>
    intros; rename_i hv _ ih Γ' G' Z ε' hX hΓ hK hZ hzv hzA
    subst hv
    exact .resBorrow rfl (ih Γ' G' Z ε' hX hΓ hK hZ (fun z hz hm => hzv z hz (by
      simp only [BC.Value.allLifetimes, Finset.mem_union] at hm ⊢; tauto)) hzA)
  case fResLoan =>
    intros; rename_i hv _ _ ihc ihf Γ' G' Z ε' hX hΓ hK hZ hzv hzA
    subst hv
    exact .resLoan rfl
      (ihc Γ' G' Z ε' hX hΓ hK hZ (fun z hz hm => hzv z hz (by
        simp only [BC.Value.allLifetimes, Finset.mem_union] at hm ⊢; tauto)) hzA)
      (ihf Γ' G' Z ε' hX hΓ hK hZ (fun z hz hm => hzv z hz (by
        simp only [BC.Value.allLifetimes, Finset.mem_union] at hm ⊢; tauto)) hzA)
  case fAdt =>
    intros; rename_i hv hd hlenα hlenτ hlft _ hbc ih Γ' G' Z ε' hX hΓ hK hZ hzv hzA
    subst hv
    exact .adt rfl hd hlenα hlenτ (hlft.leExcept hΓ hZ (avoid_lfts hzv))
      (fun j hj hvar => ih j hj hvar Γ' G' Z ε' hX hΓ hK hZ (by avoid_get hzv)
        BC.LftSet.lifetimes_empty)
      (fun j hj hne hf hg => (BC.subtypeBlock_leExcept (D := D) (Δ := Δ.toBC)).2.2
        (hbc j hj (fun h => hne (by subst h; exact hX.2.2.2)) hf hg) _ _ hΓ hZ
        (by avoid_get hzv) BC.LftSet.lifetimes_empty)
  case fCons =>
    intros; rename_i hv hd hlenτ hn hlenυ _ ih Γ' G' Z ε' hX hΓ hK hZ hzv hzA
    subst hv
    exact .cons rfl hd hlenτ hn hlenυ
      (fun k hk => ih k hk Γ' G' Z ε' hX hΓ hK hZ (by avoid_get hzv) hzA)
  case fStruct =>
    intros; rename_i hv hd hlenα hlenτ hone hτf _ ih Γ' G' Z ε' hX hΓ hK hZ hzv hzA
    subst hv hτf
    exact .struct rfl hd hlenα hlenτ hone rfl (fun k hk => ih k hk Γ' G' Z ε' hX hΓ hK hZ
      (avoid_fieldTypes (avoid_lfts hzv) (fun τ hτ z hz hm => hzv z hz (by
          simp only [BC.Value.allLifetimes, Finset.mem_union]
          exact Or.inr (BC.Values.mem_foldl_allLifetimes hτ hm))) _ (List.getElem_mem _)) hzA)
  case fSymbolic => intros; rename_i hv _ _ _ _ _ _ _ _ _ _; exact .symbolic hv
  case fIfThenElse =>
    intros; rename_i hv _ _ ih₀ ih₁ Γ' G' Z ε' hX hΓ hK hZ hzv hzA
    subst hv
    exact .ifThenElse rfl (ih₀ Γ' G' Z ε' hX hΓ hK hZ (by avoid_sub hzv) hzA)
      (ih₁ Γ' G' Z ε' hX hΓ hK hZ (by avoid_sub hzv) hzA)

/-- `Γ ∪ {α}` adds `{α}` live. -/
theorem AddCtx.addLive (Γ : BC.LftCtx) (α : BC.Lifetime) : AddCtx {α} Γ (Γ.addLive α) := by
  refine ⟨?_, rfl, rfl⟩
  show insert α Γ.live = Γ.live ∪ {α}
  rw [Finset.insert_eq, Finset.union_comm]

/-- **`Reorg-FreshLifetime` for `⊢_G^ε ≤&` at every polarity** (spec § 6 PS-8, fresh-pm): the
    reading and protection contexts get the fresh lifetimes `Z` (`AddLiveInv`), which occur
    neither in the compared types nor in `G`. -/
theorem SharedSubtypeMixed.addLive_pol {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ Γ' : LftCtx}
    {G Z : Finset BC.Lifetime} {ε ε' : Polarity} {τ₀ τ₁ : BC.Value}
    (h : SharedSubtypeMixed D Δ Γ G ε τ₀ τ₁) (hX : AddLiveInv Z Γ Γ' G G ε ε')
    (hZ : ∀ z ∈ Z, z ∉ Γ.toLftCtx.live) (hz₀ : ∀ z ∈ Z, z ∉ τ₀.allLifetimes)
    (hz₁ : ∀ z ∈ Z, z ∉ τ₁.allLifetimes) :
    SharedSubtypeMixed D Δ Γ' G ε' τ₀ τ₁ :=
  sharedAddLiveBlock h Γ' G Z ε' hX hX.1.leExcept (hX.killSet hZ).leExcept hZ hz₀ hz₁

/-- **`Reorg-FreshLifetime` for `⊢_G^ε ≤` at every polarity** (spec § 6 PS-8, fresh-pm), with an
    enclosing shared-loan set avoiding the fresh lifetimes. -/
theorem SubtypeMixed.addLive_pol {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ Γ' : LftCtx}
    {G Z : Finset BC.Lifetime} {ε ε' : Polarity} {Α : BC.LftSet} {τ₀ τ₁ : BC.Value}
    (h : SubtypeMixed D Δ Γ G ε Α τ₀ τ₁) (hX : AddLiveInv Z Γ Γ' G G ε ε')
    (hZ : ∀ z ∈ Z, z ∉ Γ.toLftCtx.live) (hz₀ : ∀ z ∈ Z, z ∉ τ₀.allLifetimes)
    (hz₁ : ∀ z ∈ Z, z ∉ τ₁.allLifetimes) (hzA : ∀ z ∈ Z, z ∉ Α.lifetimes) :
    SubtypeMixed D Δ Γ' G ε' Α τ₀ τ₁ :=
  addLiveBlock.1 h Γ' G Z ε' hX hX.1.leExcept (hX.killSet hZ).leExcept hZ hz₀ hz₁ hzA

/-- **`Reorg-FreshLifetime` for `⊢_G^{ε,inside} ≤ ⊥` at every polarity** (as
    `SubtypeMixed.addLive_pol`). -/
theorem ForgettableMixed.addLive_pol {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ Γ' : LftCtx}
    {G Z : Finset BC.Lifetime} {ε ε' : Polarity} {Α : BC.LftSet} {inside : Bool} {τ : BC.Value}
    (h : ForgettableMixed D Δ Γ G ε Α inside τ) (hX : AddLiveInv Z Γ Γ' G G ε ε')
    (hZ : ∀ z ∈ Z, z ∉ Γ.toLftCtx.live) (hz : ∀ z ∈ Z, z ∉ τ.allLifetimes)
    (hzA : ∀ z ∈ Z, z ∉ Α.lifetimes) :
    ForgettableMixed D Δ Γ' G ε' Α inside τ :=
  addLiveBlock.2 h Γ' G Z ε' hX hX.1.leExcept (hX.killSet hZ).leExcept hZ hz hzA

end BorrowCheck.LLBCA

end
