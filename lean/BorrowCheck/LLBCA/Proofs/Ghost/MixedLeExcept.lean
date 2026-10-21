/-
  BorrowCheck.LLBCA.Proofs.Ghost.MixedLeExcept — the mixed judgements `⊢_G` under a weakening
  except on a set `Z` of fresh lifetimes (`Reorg-FreshLifetime`, `Γ ∪ {α}`, `freshBelow`, the
  opening of a binder).

  The mixed analogue of BC's `subtypeBlock_leExcept` (`BC/Proofs/WeakenExcept.lean`): the
  skeleton follows `Ctx.LeExcept Z Γ Γ'`, the function-pointer leaves follow
  `Ctx.LeExcept Z kill(Γ, G) kill(Γ', G')` (L6.5, `Ctx.LeExcept.killSet`), between types
  avoiding `Z`. As in BC, the intermediate type of `Trans` may mention `Z`: `Z` is first
  renamed away from it (`exists_swap_away`, `SharedSubtypeMixed.substLifetimes`).
-/
module

public import BorrowCheck.LLBCA.Proofs.Ghost.MixedRename
public import BorrowCheck.Tactics.PolarityCirc
public import BorrowCheck.BC.Proofs.WeakenExcept
public import BorrowCheck.BC.Proofs.Ghost.GhostCtx

@[expose] public section

namespace BorrowCheck.BC

/-- A weakening except on `Z` may start from any context below its source whose live
    lifetimes avoid `Z`. -/
theorem Ctx.LeExcept.of_le_left {Z : Finset Lifetime} {A B C : LftCtx} (hAB : Ctx.Le A B)
    (h : Ctx.LeExcept Z B C) (hZ : ∀ z ∈ Z, z ∉ A.live) : Ctx.LeExcept Z A C := by
  refine ⟨fun c hc => h.lftLe (hAB.1 c hc) ?_, fun x hx hl => h.lftDead (hAB.2 x hl) ?_⟩
  · intro z hz he
    have hmem : c.shorter ∈ A.lifetimes := by
      simp only [LftCtx.lifetimes, Finset.mem_union]
      exact Or.inr (Finset.mem_union_left _ (Finset.mem_image_of_mem _ hc))
    exact hZ z hz (Option.some.inj he ▸ A.lifetimes_sub_live _ hmem)
  · intro z hz he
    exact hx (Option.some.inj he ▸ hz)

end BorrowCheck.BC

namespace BorrowCheck.LLBCA

open BorrowCheck.BC (LftDead LftGe LftLe LftComp LftRenaming LftAvoids)

theorem avoid_lfts {Z : Finset BC.Lifetime} {T : String}
    {αs : List (Option BC.Lifetime)} {τs : List BC.Value}
    (h : ∀ z ∈ Z, z ∉ (BC.Value.adt T (αs.map BC.LftVar.ofOpt) τs).allLifetimes) :
    ∀ α ∈ αs, LftAvoids Z α := by
  intro α hα z hz he
  apply h z hz
  subst he
  simp only [BC.Value.allLifetimes, Finset.mem_union, List.mem_toFinset, List.mem_flatMap,
    List.mem_map]
  exact Or.inl ⟨_, ⟨some z, hα, rfl⟩, by simp [BC.LftVar.ofOpt, BC.LftVar.toFree?]⟩

theorem avoid_fieldTypes {Z : Finset BC.Lifetime} {T_d : BC.TypeDecl} {n : Nat}
    {αs : List (Option BC.Lifetime)} {τs : List BC.Value} (hα : ∀ α ∈ αs, LftAvoids Z α)
    (hτ : ∀ τ ∈ τs, ∀ z ∈ Z, z ∉ τ.allLifetimes) :
    ∀ τ ∈ T_d.fieldTypes n αs τs, ∀ z ∈ Z, z ∉ τ.allLifetimes := by
  intro τ hτm z hz
  obtain ⟨τ₀, -, rfl⟩ := List.mem_map.mp hτm
  refine BC.Value.not_mem_allLifetimes_substDecl τ₀ (fun α hαm hm => ?_)
    (fun v hv => hτ v hv z hz)
  obtain ⟨α₀, hα₀, rfl⟩ := List.mem_map.mp hαm
  rcases α₀ with _ | a
  · simp [BC.LftVar.ofOpt, BC.LftVar.freeLifetimes, BC.LftVar.toFree?] at hm
  · simp [BC.LftVar.ofOpt, BC.LftVar.freeLifetimes, BC.LftVar.toFree?] at hm
    exact hα _ hα₀ z hz (by rw [hm])

/-- The leaf hypothesis survives killing `α^?` on both sides. -/
theorem leExcept_killSet_kill {Z : Finset BC.Lifetime} {Γ Γ' : LftCtx}
    {G G' : Finset BC.Lifetime}
    (hK : BC.Ctx.LeExcept Z (Γ.toLftCtx.killSet G) (Γ'.toLftCtx.killSet G'))
    (hZ : ∀ z ∈ Z, z ∉ Γ.toLftCtx.live) (α : Option BC.Lifetime) :
    BC.Ctx.LeExcept Z ((Γ.kill α).toLftCtx.killSet G) ((Γ'.kill α).toLftCtx.killSet G') :=
  BC.Ctx.LeExcept.of_le_left (BC.Ctx.Le.kill_killSet Γ.toLftCtx α G)
    ((hK.kill α).trans_le (BC.Ctx.Le.killSet_kill Γ'.toLftCtx α G'))
    (BC.LftCtx.killSet_fresh (BC.LftCtx.avoids_kill hZ α))

/-- The `Trans` renaming: a permutation `ρ` fixing `Γ` and the outer types sends `Z` away
    from the middle type, and transports both hypotheses to `ρ(Γ')`, `ρ(G')`. -/
private theorem trans_rename {Z : Finset BC.Lifetime} {Γ Γ' : LftCtx}
    {G G' : Finset BC.Lifetime} {τ₀ τ₁ τ₂ : BC.Value} (Y : Finset BC.Lifetime)
    (hΓ : BC.Ctx.LeExcept Z Γ.toLftCtx Γ'.toLftCtx)
    (hK : BC.Ctx.LeExcept Z (Γ.toLftCtx.killSet G) (Γ'.toLftCtx.killSet G'))
    (hZ : ∀ z ∈ Z, z ∉ Γ.toLftCtx.live) (hz₀ : ∀ z ∈ Z, z ∉ τ₀.allLifetimes)
    (hz₂ : ∀ z ∈ Z, z ∉ τ₂.allLifetimes) (hzY : ∀ z ∈ Z, z ∉ Y) :
    ∃ ρ : Equiv.Perm BC.Lifetime,
      (∀ x ∈ τ₀.allLifetimes, ρ.symm x = x) ∧ (∀ x ∈ τ₂.allLifetimes, ρ.symm x = x) ∧
      (∀ x ∈ Y, ρ.symm x = x) ∧ (∀ z ∈ Z.image ρ, z ∉ Y) ∧
      BC.Ctx.LeExcept (Z.image ρ) Γ.toLftCtx (LftCtx.substLifetimes ρ Γ').toLftCtx ∧
      BC.Ctx.LeExcept (Z.image ρ) (Γ.toLftCtx.killSet G)
        ((LftCtx.substLifetimes ρ Γ').toLftCtx.killSet (G'.image ρ)) ∧
      (∀ z ∈ Z.image ρ, z ∉ Γ.toLftCtx.live) ∧
      (∀ z ∈ Z.image ρ, z ∉ τ₀.allLifetimes) ∧ (∀ z ∈ Z.image ρ, z ∉ τ₁.allLifetimes) ∧
      (∀ z ∈ Z.image ρ, z ∉ τ₂.allLifetimes) := by
  set X := Γ.toLftCtx.lifetimes ∪ τ₀.allLifetimes ∪ τ₂.allLifetimes ∪ Y with hX
  have hZX : ∀ z ∈ Z, z ∉ X := fun z hz hm => by
    simp only [hX, Finset.mem_union] at hm
    rcases hm with ((hm | hm) | hm) | hm
    · exact hZ z hz (BC.LftCtx.lifetimes_sub_live _ z hm)
    · exact hz₀ z hz hm
    · exact hz₂ z hz hm
    · exact hzY z hz hm
  obtain ⟨ρ, hfix, hZ'⟩ := BC.exists_swap_away Z X τ₁.allLifetimes hZX
  have hfix' : ∀ x ∈ X, ρ.symm x = x := fun x hx => by
    conv_lhs => rw [← hfix x hx]
    simp
  have hΓfix : BC.LftCtx.substLifetimes ρ Γ.toLftCtx = Γ.toLftCtx :=
    BC.LftCtx.substLifetimes_eq_self ρ fun x hx => hfix x (by simp [hX, hx])
  have hout : ∀ z ∈ Z.image ρ, z ∉ X := fun z hz => by
    obtain ⟨y, hy, rfl⟩ := Finset.mem_image.mp hz
    exact (hZ' y hy).2
  have hlive : ∀ z ∈ Z.image ρ, z ∉ Γ.toLftCtx.live := fun z hz hl =>
    hout z hz (by simp [hX, BC.LftCtx.live_sub_lifetimes _ z hl])
  refine ⟨ρ, fun x hx => hfix' x (by simp [hX, hx]), fun x hx => hfix' x (by simp [hX, hx]),
    fun x hx => hfix' x (by simp [hX, hx]), fun z hz hm => hout z hz (by simp [hX, hm]),
    ?_, ?_, hlive, fun z hz hm => hout z hz (by simp [hX, hm]), fun z hz => ?_,
    fun z hz hm => hout z hz (by simp [hX, hm])⟩
  · have := hΓ.substLifetimes ρ
    rwa [hΓfix] at this
  · have h₁ := hK.substLifetimes ρ
    rw [BC.LftCtx.killSet_substLifetimes, BC.LftCtx.killSet_substLifetimes, hΓfix] at h₁
    have hG : G ∩ Γ.toLftCtx.live = G.image ρ ∩ Γ.toLftCtx.live := by
      ext x
      simp only [Finset.mem_inter, Finset.mem_image]
      constructor
      · rintro ⟨hg, hl⟩
        exact ⟨⟨x, hg, hfix x (by simp [hX, BC.LftCtx.live_sub_lifetimes _ x hl])⟩, hl⟩
      · rintro ⟨⟨g, hg, rfl⟩, hl⟩
        have hgx : ρ.symm (ρ g) = ρ g :=
          hfix' _ (by simp [hX, BC.LftCtx.live_sub_lifetimes _ _ hl])
        rw [Equiv.symm_apply_apply] at hgx
        exact ⟨hgx ▸ hg, hl⟩
    have hle : BC.Ctx.Le (Γ.toLftCtx.killSet G) (Γ.toLftCtx.killSet (G.image ρ)) := by
      have h₂ := BC.Ctx.Le.killSet_inter_live Γ.toLftCtx G
      rw [hG] at h₂
      exact h₂.trans (BC.Ctx.Le.killSet_of_inter_live _ _)
    exact BC.Ctx.LeExcept.of_le_left hle h₁
      (BC.LftCtx.killSet_fresh hlive)
  · obtain ⟨y, hy, rfl⟩ := Finset.mem_image.mp hz
    exact (hZ' y hy).1

set_option maxHeartbeats 400000 in
/-- **`⊢_G ≤&` under a weakening except on `Z`** between types avoiding `Z`. -/
theorem SharedSubtypeMixed.leExcept {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx}
    {G : Finset BC.Lifetime} {τ₀ τ₁ : BC.Value} (h : SharedSubtypeMixed D Δ Γ G .circ τ₀ τ₁)
    {Γ' : LftCtx} {G' Z : Finset BC.Lifetime}
    (hΓ : BC.Ctx.LeExcept Z Γ.toLftCtx Γ'.toLftCtx)
    (hK : BC.Ctx.LeExcept Z (Γ.toLftCtx.killSet G) (Γ'.toLftCtx.killSet G'))
    (hZ : ∀ z ∈ Z, z ∉ Γ.toLftCtx.live) (hz₀ : ∀ z ∈ Z, z ∉ τ₀.allLifetimes)
    (hz₁ : ∀ z ∈ Z, z ∉ τ₁.allLifetimes) :
    SharedSubtypeMixed D Δ Γ' G' .circ τ₀ τ₁ := by
  refine @SharedSubtypeMixed.rec D Δ
    (motive_1 := fun Γ G ε τ₀ τ₁ _ => ε = .circ → ∀ (Γ' : LftCtx) (G' Z : Finset BC.Lifetime),
      BC.Ctx.LeExcept Z Γ.toLftCtx Γ'.toLftCtx →
      BC.Ctx.LeExcept Z (Γ.toLftCtx.killSet G) (Γ'.toLftCtx.killSet G') →
      (∀ z ∈ Z, z ∉ Γ.toLftCtx.live) → (∀ z ∈ Z, z ∉ τ₀.allLifetimes) →
      (∀ z ∈ Z, z ∉ τ₁.allLifetimes) → SharedSubtypeMixed D Δ Γ' G' .circ τ₀ τ₁)
    (motive_2 := fun Γ G ε p τ₀ τ₁ _ => ε = .circ → ∀ (Γ' : LftCtx) (G' Z : Finset BC.Lifetime),
      BC.Ctx.LeExcept Z Γ.toLftCtx Γ'.toLftCtx →
      BC.Ctx.LeExcept Z (Γ.toLftCtx.killSet G) (Γ'.toLftCtx.killSet G') →
      (∀ z ∈ Z, z ∉ Γ.toLftCtx.live) → (∀ z ∈ Z, z ∉ τ₀.allLifetimes) →
      (∀ z ∈ Z, z ∉ τ₁.allLifetimes) → SharedSubtypeMixedV D Δ Γ' G' .circ p τ₀ τ₁)
    ?refl ?transRule ?literalValue ?mutBorrow ?shrBorrow ?mutLoan ?shrLoan ?resBorrow
    ?resBorrowActivate ?resBorrowRight ?resLoan ?resLoanActivate ?resLoanDeadRight ?box ?bot
    ?mutLoanDeadLeft ?shrLoanLeft ?mutLoanRight ?shrLoanRight ?tuple ?adt ?cons ?consAdt
    ?adtStruct ?fnPtr ?fnPtrPos ?fnPtrLink ?fnPtrNegKill ?fnPtrNegLocal ?symbolicElim ?symbolicSubtype ?ifThenElse ?covariant ?contravariant
    ?invariant _ _ _ _ _ h rfl Γ' G' Z hΓ hK hZ hz₀ hz₁
  case refl => pn_circ_intros; rename_i heq _ _ _ _ _ _ _ _; exact .refl heq
  case transRule =>
    pn_circ_intros; rename_i Γ G τ₀ τ₁ τ₂ _ _ ih₀ ih₁ Γ' G' Z hΓ hK hZ hz₀ hz₂
    obtain ⟨ρ, hfix₀, hfix₂, -, -, hΓρ, hKρ, hZρ, hz₀ρ, hz₁ρ, hz₂ρ⟩ :=
      trans_rename (τ₁ := τ₁) ∅ hΓ hK hZ hz₀ hz₂ (fun _ _ => Finset.notMem_empty _)
    have hmid := SharedSubtypeMixed.transRule
      (ih₀ _ _ _ hΓρ hKρ hZρ hz₀ρ hz₁ρ) (ih₁ _ _ _ hΓρ hKρ hZρ hz₁ρ hz₂ρ)
    have hback := hmid.substLifetimes ρ.symm (Γ' := Γ')
      (BC.LftCtx.substLifetimes_symm ρ Γ'.toLftCtx).symm
    have hG' : (G'.image ρ).image ρ.symm = G' := by
      simp [Finset.image_image]
    rwa [BC.Value.substLifetimes_eq_self hfix₀, BC.Value.substLifetimes_eq_self hfix₂,
      hG'] at hback
  case literalValue => pn_circ_intros; exact .literalValue (by assumption) (by assumption)
  case mutBorrow =>
    pn_circ_intros; rename_i he0 he1 hle _ _ ihp ihc Γ' G' Z hΓ hK hZ hz₀ hz₁
    subst he0 he1
    exact .mutBorrow rfl rfl (hΓ.lftLe hle (by avoid_lft hz₁))
      (ihp Γ' G' Z hΓ hK hZ (by avoid_sub hz₁) (by avoid_sub hz₀))
      (ihc Γ' G' Z hΓ hK hZ (by avoid_sub hz₀) (by avoid_sub hz₁))
  case shrBorrow =>
    pn_circ_intros; rename_i he0 he1 hle _ ih Γ' G' Z hΓ hK hZ hz₀ hz₁
    subst he0 he1
    exact .shrBorrow rfl rfl (hΓ.lftLe hle (by avoid_lft hz₁))
      (ih Γ' G' Z hΓ hK hZ (by avoid_sub hz₀) (by avoid_sub hz₁))
  case mutLoan =>
    pn_circ_intros; rename_i he0 he1 hle _ ih Γ' G' Z hΓ hK hZ hz₀ hz₁
    subst he0 he1
    exact .mutLoan rfl rfl (hΓ.lftLe hle (by avoid_lft hz₀))
      (ih Γ' G' Z hΓ hK hZ (by avoid_sub hz₀) (by avoid_sub hz₁))
  case shrLoan =>
    pn_circ_intros; rename_i he0 he1 _ ih Γ' G' Z hΓ hK hZ hz₀ hz₁
    subst he0 he1
    exact .shrLoan rfl rfl (ih Γ' G' Z hΓ hK hZ (by avoid_sub hz₀) (by avoid_sub hz₁))
  case resBorrow =>
    pn_circ_intros; rename_i he0 he1 hα hβ _ _ ihp ihf Γ' G' Z hΓ hK hZ hz₀ hz₁
    subst he0 he1
    exact .resBorrow rfl rfl (hΓ.lftLe hα (by avoid_lft hz₀)) (hΓ.lftLe hβ (by avoid_lft hz₁))
      (ihp Γ' G' Z hΓ hK hZ (by avoid_sub hz₀) (by avoid_sub hz₁))
      (ihf Γ' G' Z hΓ hK hZ (by avoid_sub hz₁) (by avoid_sub hz₀))
  case resBorrowActivate =>
    pn_circ_intros; rename_i he0 he1 hd Γ' G' Z hΓ hK hZ hz₀ hz₁
    subst he0 he1
    exact .resBorrowActivate rfl rfl (hΓ.lftDead hd (by avoid_lft hz₀))
  case resBorrowRight =>
    pn_circ_intros; rename_i he0 he1 _ _ _ _ _ _ _ _; exact .resBorrowRight he0 he1
  case resLoan =>
    pn_circ_intros; rename_i he0 he1 hα hβ hp _ _ ihc ihf Γ' G' Z hΓ hK hZ hz₀ hz₁
    subst he0 he1
    exact .resLoan rfl rfl (hΓ.lftLe hα (by avoid_lft hz₁)) (hΓ.lftLe hβ (by avoid_lft hz₀)) hp
      (ihc Γ' G' Z hΓ hK hZ (by avoid_sub hz₀) (by avoid_sub hz₁))
      (ihf Γ' G' Z hΓ hK hZ (by avoid_sub hz₀) (by avoid_sub hz₁))
  case resLoanActivate =>
    pn_circ_intros; rename_i he0 he1 hd hpc hcf Γ' G' Z hΓ hK hZ hz₀ hz₁
    subst he0 he1
    exact .resLoanActivate rfl rfl (hΓ.lftDead hd (by avoid_lft hz₀)) hpc hcf
  case resLoanDeadRight =>
    pn_circ_intros; rename_i he0 he1 hd hpc hcf Γ' G' Z hΓ hK hZ hz₀ hz₁
    subst he0 he1
    exact .resLoanDeadRight rfl rfl (hΓ.lftDead hd (by avoid_lft hz₁)) hpc hcf
  case box =>
    pn_circ_intros; rename_i he0 he1 _ ih Γ' G' Z hΓ hK hZ hz₀ hz₁
    subst he0 he1
    exact .box rfl rfl (ih Γ' G' Z hΓ hK hZ (by avoid_sub hz₀) (by avoid_sub hz₁))
  case bot => pn_circ_intros; rename_i he0 he1 hc _ _ _ _ _ _ _ _; exact .bot he0 he1 hc
  case mutLoanDeadLeft =>
    pn_circ_intros; rename_i he0 he1 hd _ ih Γ' G' Z hΓ hK hZ hz₀ hz₁
    subst he0 he1
    exact .mutLoanDeadLeft rfl rfl (hΓ.lftDead hd (by avoid_lft hz₀))
      (ih Γ' G' Z hΓ hK hZ (by avoid_sub hz₀) hz₁)
  case shrLoanLeft =>
    pn_circ_intros; rename_i he0 he1 _ ih Γ' G' Z hΓ hK hZ hz₀ hz₁
    subst he0 he1
    exact .shrLoanLeft rfl rfl (ih Γ' G' Z hΓ hK hZ (by avoid_sub hz₀) hz₁)
  case mutLoanRight =>
    pn_circ_intros; rename_i α _ _ he0 he1 _ ih Γ' G' Z hΓ hK hZ hz₀ hz₁
    subst he0 he1
    exact .mutLoanRight rfl rfl
      (ih (Γ'.kill α) G' Z (hΓ.kill α) (leExcept_killSet_kill hK hZ α)
        (BC.LftCtx.avoids_kill hZ α) hz₀ (by avoid_sub hz₁))
  case shrLoanRight =>
    pn_circ_intros; rename_i he0 he1 _ ih Γ' G' Z hΓ hK hZ hz₀ hz₁
    subst he0 he1
    exact .shrLoanRight rfl rfl (ih Γ' G' Z hΓ hK hZ hz₀ (by avoid_sub hz₁))
  case tuple =>
    pn_circ_intros; rename_i he0 he1 hlen _ ih Γ' G' Z hΓ hK hZ hz₀ hz₁
    subst he0 he1
    exact .tuple rfl rfl hlen (fun i hi =>
      ih i hi Γ' G' Z hΓ hK hZ (by avoid_get hz₀) (by avoid_get hz₁))
  case adt =>
    pn_circ_intros; rename_i he0 he1 hd hlenα hlenτ hlft _ _ ihs Γ' G' Z hΓ hK hZ hz₀ hz₁
    subst he0 he1
    exact .adt rfl rfl hd hlenα hlenτ
      (fun i hi => (hlft i hi).leExcept hΓ (avoid_lfts hz₀ _ (List.getElem_mem _))
        (avoid_lfts hz₁ _ (List.getElem_mem _)))
      (fun j hj => ihs j hj Γ' G' Z hΓ hK hZ (by avoid_get hz₀) (by avoid_get hz₁))
      (fun _ _ hne => absurd rfl hne)
  case cons =>
    pn_circ_intros; rename_i he0 he1 hlenτ hargs hlenυ _ ihυ Γ' G' Z hΓ hK hZ hz₀ hz₁
    subst he0 he1
    exact .cons rfl rfl hlenτ hargs hlenυ
      (fun k hk => ihυ k hk Γ' G' Z hΓ hK hZ (by avoid_get hz₀) (by avoid_get hz₁))
  case consAdt =>
    pn_circ_intros; rename_i he0 he1 hd hlenα hlenτ hargs hn hfields hlenυ _ ihυ Γ' G' Z hΓ hK hZ hz₀ hz₁
    subst he0 he1 hfields
    exact .consAdt rfl rfl hd hlenα hlenτ hargs hn rfl hlenυ
      (fun k hk => ihυ k hk Γ' G' Z hΓ hK hZ (by avoid_get hz₀)
        (avoid_fieldTypes (avoid_lfts hz₁) (fun τ hτ z hz hm => hz₁ z hz (by
          simp only [BC.Value.allLifetimes, Finset.mem_union]
          exact Or.inr (BC.Values.mem_foldl_allLifetimes hτ hm))) _ (List.getElem_mem _)))
  case adtStruct =>
    pn_circ_intros
    rename_i he0 he1 hd hlenα hone hlenτ hargs hfields hlenυ _ ihυ Γ' G' Z hΓ hK hZ hz₀ hz₁
    subst he0 he1 hfields
    exact .adtStruct rfl rfl hd hlenα hone hlenτ hargs rfl hlenυ
      (fun k hk => ihυ k hk Γ' G' Z hΓ hK hZ
        (avoid_fieldTypes (avoid_lfts hz₀) (fun τ hτ z hz hm => hz₀ z hz (by
          simp only [BC.Value.allLifetimes, Finset.mem_union]
          exact Or.inr (BC.Values.mem_foldl_allLifetimes hτ hm))) _ (List.getElem_mem _))
        (by avoid_get hz₁))
  case fnPtr =>
    pn_circ_intros; rename_i he0 he1 hfn Γ' G' Z hΓ hK hZ hz₀ hz₁
    exact .fnPtr rfl he0 he1 ((BC.subtypeBlock_leExcept (D := D) (Δ := Δ.toBC)).1 hfn _ _ hK
      (BC.LftCtx.killSet_fresh hZ) hz₀ hz₁)
  case fnPtrPos => pn_circ_absurd
  case fnPtrLink => pn_circ_absurd
  case fnPtrNegKill => pn_circ_absurd
  case fnPtrNegLocal => pn_circ_absurd
  case symbolicElim => pn_circ_intros; exact .symbolicElim (by assumption) (by assumption)
  case symbolicSubtype =>
    pn_circ_intros; rename_i he₀ he₁ _ ih Γ' G' Z hΓ hK hZ _ _
    exact .symbolicSubtype he₀ he₁
      (ih Γ' G' Z hΓ hK hZ (by simp [BC.Value.allLifetimes]) (by simp [BC.Value.allLifetimes]))
  case ifThenElse =>
    pn_circ_intros; rename_i he₀ he₁ _ _ ih₀ ih₁ Γ' G' Z hΓ hK hZ hz₀ hz₁
    subst he₀ he₁
    exact .ifThenElse rfl rfl (ih₀ Γ' G' Z hΓ hK hZ (by avoid_sub hz₀) (by avoid_sub hz₁))
      (ih₁ Γ' G' Z hΓ hK hZ (by avoid_sub hz₀) (by avoid_sub hz₁))
  case covariant =>
    pn_circ_intros; rename_i _ ih Γ' G' Z hΓ hK hZ hz₀ hz₁
    exact .covariant (ih Γ' G' Z hΓ hK hZ hz₀ hz₁)
  case contravariant =>
    pn_circ_intros; rename_i _ ih Γ' G' Z hΓ hK hZ hz₀ hz₁
    exact .contravariant (ih Γ' G' Z hΓ hK hZ hz₁ hz₀)
  case invariant =>
    pn_circ_intros; rename_i _ _ ih ih' Γ' G' Z hΓ hK hZ hz₀ hz₁
    exact .invariant (ih Γ' G' Z hΓ hK hZ hz₀ hz₁) (ih' Γ' G' Z hΓ hK hZ hz₁ hz₀)

set_option maxHeartbeats 1600000 in
/-- Proven together: mixed subtyping and mixed forgettability under a weakening except on
    `Z`. -/
private theorem leExceptBlock {D : BC.DeclCtx} {Δ : TyVarCtx} :
    (∀ {Γ : LftCtx} {G : Finset BC.Lifetime} {ε : Polarity} {Α : BC.LftSet} {τ₀ τ₁ : BC.Value},
      SubtypeMixed D Δ Γ G ε Α τ₀ τ₁ → ε = .circ → ∀ (Γ' : LftCtx) (G' Z : Finset BC.Lifetime),
      BC.Ctx.LeExcept Z Γ.toLftCtx Γ'.toLftCtx →
      BC.Ctx.LeExcept Z (Γ.toLftCtx.killSet G) (Γ'.toLftCtx.killSet G') →
      (∀ z ∈ Z, z ∉ Γ.toLftCtx.live) → (∀ z ∈ Z, z ∉ τ₀.allLifetimes) →
      (∀ z ∈ Z, z ∉ τ₁.allLifetimes) → (∀ z ∈ Z, z ∉ Α.lifetimes) →
      SubtypeMixed D Δ Γ' G' .circ Α τ₀ τ₁) ∧
    (∀ {Γ : LftCtx} {G : Finset BC.Lifetime} {ε : Polarity} {Α : BC.LftSet} {inside : Bool} {τ : BC.Value},
      ForgettableMixed D Δ Γ G ε Α inside τ → ε = .circ → ∀ (Γ' : LftCtx) (G' Z : Finset BC.Lifetime),
      BC.Ctx.LeExcept Z Γ.toLftCtx Γ'.toLftCtx →
      BC.Ctx.LeExcept Z (Γ.toLftCtx.killSet G) (Γ'.toLftCtx.killSet G') →
      (∀ z ∈ Z, z ∉ Γ.toLftCtx.live) → (∀ z ∈ Z, z ∉ τ.allLifetimes) →
      (∀ z ∈ Z, z ∉ Α.lifetimes) →
      ForgettableMixed D Δ Γ' G' .circ Α inside τ) := by
  refine ⟨@SubtypeMixed.rec D Δ
    (motive_1 := fun Γ G ε Α τ₀ τ₁ _ => ε = .circ → ∀ (Γ' : LftCtx) (G' Z : Finset BC.Lifetime),
      BC.Ctx.LeExcept Z Γ.toLftCtx Γ'.toLftCtx →
      BC.Ctx.LeExcept Z (Γ.toLftCtx.killSet G) (Γ'.toLftCtx.killSet G') →
      (∀ z ∈ Z, z ∉ Γ.toLftCtx.live) → (∀ z ∈ Z, z ∉ τ₀.allLifetimes) →
      (∀ z ∈ Z, z ∉ τ₁.allLifetimes) → (∀ z ∈ Z, z ∉ Α.lifetimes) →
      SubtypeMixed D Δ Γ' G' .circ Α τ₀ τ₁)
    (motive_2 := fun Γ G ε p τ₀ τ₁ _ => ε = .circ → ∀ (Γ' : LftCtx) (G' Z : Finset BC.Lifetime),
      BC.Ctx.LeExcept Z Γ.toLftCtx Γ'.toLftCtx →
      BC.Ctx.LeExcept Z (Γ.toLftCtx.killSet G) (Γ'.toLftCtx.killSet G') →
      (∀ z ∈ Z, z ∉ Γ.toLftCtx.live) → (∀ z ∈ Z, z ∉ τ₀.allLifetimes) →
      (∀ z ∈ Z, z ∉ τ₁.allLifetimes) → SubtypeMixedV D Δ Γ' G' .circ p τ₀ τ₁)
    (motive_3 := fun Γ G ε Α inside τ _ => ε = .circ → ∀ (Γ' : LftCtx) (G' Z : Finset BC.Lifetime),
      BC.Ctx.LeExcept Z Γ.toLftCtx Γ'.toLftCtx →
      BC.Ctx.LeExcept Z (Γ.toLftCtx.killSet G) (Γ'.toLftCtx.killSet G') →
      (∀ z ∈ Z, z ∉ Γ.toLftCtx.live) → (∀ z ∈ Z, z ∉ τ.allLifetimes) →
      (∀ z ∈ Z, z ∉ Α.lifetimes) →
      ForgettableMixed D Δ Γ' G' .circ Α inside τ)
    ?refl ?transRule ?literalValue ?mutBorrow ?shrBorrow ?mutLoan ?resBorrow ?resBorrowActivate
    ?resBorrowRight ?resLoan ?resLoanActivate ?resLoanDeadRight ?shrLoan ?shrLoanSubsumed ?box
    ?bot ?mutLoanDeadLeft ?shrLoanDeadLeft ?mutLoanRight ?mutLoanSame ?shrLoanRight ?tuple ?adt
    ?cons ?consAdt ?adtStruct ?fnPtr ?fnPtrPos ?fnPtrLink ?fnPtrNegKill ?fnPtrNegLocal ?symbolicElim ?symbolicSubtype ?ifThenElse ?covariant
    ?contravariant ?invariant ?fVar ?fBox ?fLit ?fShrBorrow ?fBot ?fFnPtr ?fTuple ?fMutLoan
    ?fShrLoan ?fMutBorrow ?fResBorrow ?fResLoan ?fAdt ?fCons ?fStruct ?fSymbolic ?fIfThenElse,
    @ForgettableMixed.rec D Δ
    (motive_1 := fun Γ G ε Α τ₀ τ₁ _ => ε = .circ → ∀ (Γ' : LftCtx) (G' Z : Finset BC.Lifetime),
      BC.Ctx.LeExcept Z Γ.toLftCtx Γ'.toLftCtx →
      BC.Ctx.LeExcept Z (Γ.toLftCtx.killSet G) (Γ'.toLftCtx.killSet G') →
      (∀ z ∈ Z, z ∉ Γ.toLftCtx.live) → (∀ z ∈ Z, z ∉ τ₀.allLifetimes) →
      (∀ z ∈ Z, z ∉ τ₁.allLifetimes) → (∀ z ∈ Z, z ∉ Α.lifetimes) →
      SubtypeMixed D Δ Γ' G' .circ Α τ₀ τ₁)
    (motive_2 := fun Γ G ε p τ₀ τ₁ _ => ε = .circ → ∀ (Γ' : LftCtx) (G' Z : Finset BC.Lifetime),
      BC.Ctx.LeExcept Z Γ.toLftCtx Γ'.toLftCtx →
      BC.Ctx.LeExcept Z (Γ.toLftCtx.killSet G) (Γ'.toLftCtx.killSet G') →
      (∀ z ∈ Z, z ∉ Γ.toLftCtx.live) → (∀ z ∈ Z, z ∉ τ₀.allLifetimes) →
      (∀ z ∈ Z, z ∉ τ₁.allLifetimes) → SubtypeMixedV D Δ Γ' G' .circ p τ₀ τ₁)
    (motive_3 := fun Γ G ε Α inside τ _ => ε = .circ → ∀ (Γ' : LftCtx) (G' Z : Finset BC.Lifetime),
      BC.Ctx.LeExcept Z Γ.toLftCtx Γ'.toLftCtx →
      BC.Ctx.LeExcept Z (Γ.toLftCtx.killSet G) (Γ'.toLftCtx.killSet G') →
      (∀ z ∈ Z, z ∉ Γ.toLftCtx.live) → (∀ z ∈ Z, z ∉ τ.allLifetimes) →
      (∀ z ∈ Z, z ∉ Α.lifetimes) →
      ForgettableMixed D Δ Γ' G' .circ Α inside τ)
    ?refl ?transRule ?literalValue ?mutBorrow ?shrBorrow ?mutLoan ?resBorrow ?resBorrowActivate
    ?resBorrowRight ?resLoan ?resLoanActivate ?resLoanDeadRight ?shrLoan ?shrLoanSubsumed ?box
    ?bot ?mutLoanDeadLeft ?shrLoanDeadLeft ?mutLoanRight ?mutLoanSame ?shrLoanRight ?tuple ?adt
    ?cons ?consAdt ?adtStruct ?fnPtr ?fnPtrPos ?fnPtrLink ?fnPtrNegKill ?fnPtrNegLocal ?symbolicElim ?symbolicSubtype ?ifThenElse ?covariant
    ?contravariant ?invariant ?fVar ?fBox ?fLit ?fShrBorrow ?fBot ?fFnPtr ?fTuple ?fMutLoan
    ?fShrLoan ?fMutBorrow ?fResBorrow ?fResLoan ?fAdt ?fCons ?fStruct ?fSymbolic ?fIfThenElse⟩
  case refl => pn_circ_intros; rename_i heq _ _ _ _ _ _ _ _ _; exact .refl heq
  case transRule =>
    pn_circ_intros; rename_i Γ G Α τ₀ τ₁ τ₂ _ _ ih₀ ih₁ Γ' G' Z hΓ hK hZ hz₀ hz₂ hzA
    obtain ⟨ρ, hfix₀, hfix₂, hfixA, hAρ, hΓρ, hKρ, hZρ, hz₀ρ, hz₁ρ, hz₂ρ⟩ :=
      trans_rename (τ₁ := τ₁) Α.lifetimes hΓ hK hZ hz₀ hz₂ hzA
    have hmid := SubtypeMixed.transRule
      (ih₀ _ _ _ hΓρ hKρ hZρ hz₀ρ hz₁ρ hAρ) (ih₁ _ _ _ hΓρ hKρ hZρ hz₁ρ hz₂ρ hAρ)
    have hback := hmid.substLifetimes ρ.symm (Γ' := Γ')
      (BC.LftCtx.substLifetimes_symm ρ Γ'.toLftCtx).symm
    have hG' : (G'.image ρ).image ρ.symm = G' := by
      simp [Finset.image_image]
    rwa [BC.Value.substLifetimes_eq_self hfix₀, BC.Value.substLifetimes_eq_self hfix₂,
      hG', BC.LftSet.image_eq_self hfixA] at hback
  case literalValue => pn_circ_intros; exact .literalValue (by assumption) (by assumption)
  case mutBorrow =>
    pn_circ_intros; rename_i he0 he1 hle _ _ ihp ihc Γ' G' Z hΓ hK hZ hz₀ hz₁ hzA
    subst he0 he1
    exact .mutBorrow rfl rfl (hΓ.lftLe hle (by avoid_lft hz₁))
      (ihp Γ' G' Z hΓ hK hZ (by avoid_sub hz₁) (by avoid_sub hz₀) BC.LftSet.lifetimes_empty)
      ((ihc Γ' G' Z hΓ hK hZ (by avoid_sub hz₀) (by avoid_sub hz₁)
        (BC.LftSet.lifetimes_filterLe hZ _ _)).change_alpha
        (BC.LftSet.filterLe_leExcept hΓ hZ))
  case shrBorrow =>
    pn_circ_intros; rename_i he0 he1 hle hs Γ' G' Z hΓ hK hZ hz₀ hz₁ hzA
    subst he0 he1
    exact .shrBorrow rfl rfl (hΓ.lftLe hle (by avoid_lft hz₁))
      (hs.leExcept hΓ hK hZ (by avoid_sub hz₀) (by avoid_sub hz₁))
  case mutLoan =>
    pn_circ_intros; rename_i he0 he1 hle _ ih Γ' G' Z hΓ hK hZ hz₀ hz₁ hzA
    subst he0 he1
    exact .mutLoan rfl rfl (hΓ.lftLe hle (by avoid_lft hz₀))
      (ih Γ' G' Z hΓ hK hZ (by avoid_sub hz₀) (by avoid_sub hz₁) hzA)
  case resBorrow =>
    pn_circ_intros; rename_i he0 he1 hα hβ _ _ ihp ihf Γ' G' Z hΓ hK hZ hz₀ hz₁ hzA
    subst he0 he1
    exact .resBorrow rfl rfl (hΓ.lftLe hα (by avoid_lft hz₀)) (hΓ.lftLe hβ (by avoid_lft hz₁))
      ((ihp Γ' G' Z hΓ hK hZ (by avoid_sub hz₀) (by avoid_sub hz₁)
        (BC.LftSet.lifetimes_filterLe hZ _ _)).change_alpha
        (BC.LftSet.filterLe_leExcept hΓ hZ))
      (ihf Γ' G' Z hΓ hK hZ (by avoid_sub hz₁) (by avoid_sub hz₀) BC.LftSet.lifetimes_empty)
  case resBorrowActivate =>
    pn_circ_intros; rename_i he0 he1 hd Γ' G' Z hΓ hK hZ hz₀ hz₁ hzA
    subst he0 he1
    exact .resBorrowActivate rfl rfl (hΓ.lftDead hd (by avoid_lft hz₀))
  case resBorrowRight =>
    pn_circ_intros; rename_i he0 he1 _ _ _ _ _ _ _ _ _; exact .resBorrowRight he0 he1
  case resLoan =>
    pn_circ_intros; rename_i he0 he1 hα hβ _ _ _ ihp ihc ihf Γ' G' Z hΓ hK hZ hz₀ hz₁ hzA
    subst he0 he1
    exact .resLoan rfl rfl (hΓ.lftLe hα (by avoid_lft hz₁)) (hΓ.lftLe hβ (by avoid_lft hz₀))
      (ihp Γ' G' Z hΓ hK hZ (by avoid_sub hz₁) (by avoid_sub hz₀) BC.LftSet.lifetimes_empty)
      ((ihc Γ' G' Z hΓ hK hZ (by avoid_sub hz₀) (by avoid_sub hz₁)
        (BC.LftSet.lifetimes_filterLe hZ _ _)).change_alpha
        (BC.LftSet.filterLe_leExcept hΓ hZ))
      (ihf Γ' G' Z hΓ hK hZ (by avoid_sub hz₀) (by avoid_sub hz₁) hzA)
  case resLoanActivate =>
    pn_circ_intros; rename_i he0 he1 hd hcf _ hfg Γ' G' Z hΓ hK hZ hz₀ hz₁ hzA
    subst he0 he1
    exact .resLoanActivate rfl rfl (hΓ.lftDead hd (by avoid_lft hz₀)) hcf
      (hfg Γ' G' Z hΓ hK hZ (fun z hz hm => hz₀ z hz (by
        simp only [BC.Value.allLifetimes, Finset.mem_union] at hm ⊢; tauto))
        BC.LftSet.lifetimes_empty)
  case resLoanDeadRight =>
    pn_circ_intros; rename_i he0 he1 hd hpc hcf Γ' G' Z hΓ hK hZ hz₀ hz₁ hzA
    subst he0 he1
    exact .resLoanDeadRight rfl rfl (hΓ.lftDead hd (by avoid_lft hz₁)) hpc hcf
  case shrLoan =>
    pn_circ_intros; rename_i he0 he1 hle _ ih Γ' G' Z hΓ hK hZ hz₀ hz₁ hzA
    subst he0 he1
    exact .shrLoan rfl rfl (hΓ.lftLe hle (by avoid_lft hz₀))
      (ih Γ' G' Z hΓ hK hZ (by avoid_sub hz₀) (by avoid_sub hz₁)
        (BC.LftSet.lifetimes_insert hzA (by avoid_lft hz₁)))
  case shrLoanSubsumed =>
    pn_circ_intros; rename_i he0 he1 hmem hle _ ih Γ' G' Z hΓ hK hZ hz₀ hz₁ hzA
    subst he0 he1
    exact .shrLoanSubsumed rfl rfl hmem (hΓ.lftLe hle (by avoid_lft hz₀))
      (ih Γ' G' Z hΓ hK hZ (by avoid_sub hz₀) hz₁ hzA)
  case box =>
    pn_circ_intros; rename_i he0 he1 _ ih Γ' G' Z hΓ hK hZ hz₀ hz₁ hzA
    subst he0 he1
    exact .box rfl rfl (ih Γ' G' Z hΓ hK hZ (by avoid_sub hz₀) (by avoid_sub hz₁) hzA)
  case bot =>
    pn_circ_intros; rename_i he0 he1 _ hcompat hfg Γ' G' Z hΓ hK hZ hz₀ hz₁ hzA
    subst he0 he1
    exact .bot rfl rfl (hfg Γ' G' Z hΓ hK hZ hz₀ hzA) hcompat
  case mutLoanDeadLeft =>
    pn_circ_intros; rename_i he0 he1 hdead _ ih Γ' G' Z hΓ hK hZ hz₀ hz₁ hzA
    subst he0 he1
    exact .mutLoanDeadLeft rfl rfl (hΓ.lftDead hdead (by avoid_lft hz₀))
      (ih Γ' G' Z hΓ hK hZ (by avoid_sub hz₀) hz₁ hzA)
  case shrLoanDeadLeft =>
    pn_circ_intros; rename_i he0 he1 hdead _ ih Γ' G' Z hΓ hK hZ hz₀ hz₁ hzA
    subst he0 he1
    exact .shrLoanDeadLeft rfl rfl (hΓ.lftDead hdead (by avoid_lft hz₀))
      (ih Γ' G' Z hΓ hK hZ (by avoid_sub hz₀) hz₁ hzA)
  case mutLoanRight =>
    pn_circ_intros; rename_i α _ _ he0 he1 _ _ ih hfg Γ' G' Z hΓ hK hZ hz₀ hz₁ hzA
    subst he0 he1
    exact .mutLoanRight rfl rfl
      (ih (Γ'.kill α) G' Z (hΓ.kill α) (leExcept_killSet_kill hK hZ α)
        (BC.LftCtx.avoids_kill hZ α) hz₀ (by avoid_sub hz₁) hzA)
      (hfg Γ' G' Z hΓ hK hZ hz₀ hzA)
  case mutLoanSame =>
    pn_circ_intros; rename_i he0 he1 _ ih Γ' G' Z hΓ hK hZ hz₀ hz₁ hzA
    subst he0 he1
    exact .mutLoanSame rfl rfl (ih Γ' G' Z hΓ hK hZ hz₀ (by avoid_sub hz₁) hzA)
  case shrLoanRight =>
    pn_circ_intros; rename_i he0 he1 _ ih Γ' G' Z hΓ hK hZ hz₀ hz₁ hzA
    subst he0 he1
    exact .shrLoanRight rfl rfl (ih Γ' G' Z hΓ hK hZ hz₀ (by avoid_sub hz₁)
      (BC.LftSet.lifetimes_insert hzA (by avoid_lft hz₁)))
  case tuple =>
    pn_circ_intros; rename_i he0 he1 hlen _ ih Γ' G' Z hΓ hK hZ hz₀ hz₁ hzA
    subst he0 he1
    exact .tuple rfl rfl hlen (fun i hi =>
      ih i hi Γ' G' Z hΓ hK hZ (by avoid_get hz₀) (by avoid_get hz₁) hzA)
  case adt =>
    pn_circ_intros; rename_i he0 he1 hd hlenα hlenτ hlft _ _ ihs Γ' G' Z hΓ hK hZ hz₀ hz₁ hzA
    subst he0 he1
    exact .adt rfl rfl hd hlenα hlenτ
      (fun i hi => (hlft i hi).leExcept hΓ (avoid_lfts hz₀ _ (List.getElem_mem _))
        (avoid_lfts hz₁ _ (List.getElem_mem _)))
      (fun j hj => ihs j hj Γ' G' Z hΓ hK hZ (by avoid_get hz₀) (by avoid_get hz₁)) (fun _ _ h => absurd rfl h)
  case cons =>
    pn_circ_intros; rename_i he0 he1 hlenτ hargs hlenυ _ ihυ Γ' G' Z hΓ hK hZ hz₀ hz₁ hzA
    subst he0 he1
    exact .cons rfl rfl hlenτ hargs hlenυ
      (fun k hk => ihυ k hk Γ' G' Z hΓ hK hZ (by avoid_get hz₀) (by avoid_get hz₁) hzA)
  case consAdt =>
    pn_circ_intros
    rename_i he0 he1 hd hlenα hlenτ hargs hn hfields hlenυ _ ihυ Γ' G' Z hΓ hK hZ hz₀ hz₁ hzA
    subst he0 he1 hfields
    exact .consAdt rfl rfl hd hlenα hlenτ hargs hn rfl hlenυ
      (fun k hk => ihυ k hk Γ' G' Z hΓ hK hZ (by avoid_get hz₀)
        (avoid_fieldTypes (avoid_lfts hz₁) (fun τ hτ z hz hm => hz₁ z hz (by
          simp only [BC.Value.allLifetimes, Finset.mem_union]
          exact Or.inr (BC.Values.mem_foldl_allLifetimes hτ hm))) _ (List.getElem_mem _))
        hzA)
  case adtStruct =>
    pn_circ_intros
    rename_i he0 he1 hd hlenα hone hlenτ hargs hfields hlenυ _ ihυ Γ' G' Z hΓ hK hZ hz₀ hz₁
      hzA
    subst he0 he1 hfields
    exact .adtStruct rfl rfl hd hlenα hone hlenτ hargs rfl hlenυ
      (fun k hk => ihυ k hk Γ' G' Z hΓ hK hZ
        (avoid_fieldTypes (avoid_lfts hz₀) (fun τ hτ z hz hm => hz₀ z hz (by
          simp only [BC.Value.allLifetimes, Finset.mem_union]
          exact Or.inr (BC.Values.mem_foldl_allLifetimes hτ hm))) _ (List.getElem_mem _))
        (by avoid_get hz₁) hzA)
  case fnPtr =>
    pn_circ_intros; rename_i he0 he1 hfn Γ' G' Z hΓ hK hZ hz₀ hz₁ hzA
    exact .fnPtr rfl he0 he1 ((BC.subtypeBlock_leExcept (D := D) (Δ := Δ.toBC)).2.1 hfn _ _ hK
      (BC.LftCtx.killSet_fresh hZ) hz₀ hz₁ hzA)
  case fnPtrPos => pn_circ_absurd
  case fnPtrLink => pn_circ_absurd
  case fnPtrNegKill => pn_circ_absurd
  case fnPtrNegLocal => pn_circ_absurd
  case symbolicElim => pn_circ_intros; exact .symbolicElim (by assumption) (by assumption)
  case symbolicSubtype =>
    pn_circ_intros; rename_i he₀ he₁ _ ih Γ' G' Z hΓ hK hZ _ _ hzA
    exact .symbolicSubtype he₀ he₁
      (ih Γ' G' Z hΓ hK hZ (by simp [BC.Value.allLifetimes]) (by simp [BC.Value.allLifetimes])
        hzA)
  case ifThenElse =>
    pn_circ_intros; rename_i he₀ he₁ _ _ ih₀ ih₁ Γ' G' Z hΓ hK hZ hz₀ hz₁ hzA
    subst he₀ he₁
    exact .ifThenElse rfl rfl (ih₀ Γ' G' Z hΓ hK hZ (by avoid_sub hz₀) (by avoid_sub hz₁) hzA)
      (ih₁ Γ' G' Z hΓ hK hZ (by avoid_sub hz₀) (by avoid_sub hz₁) hzA)
  case covariant =>
    pn_circ_intros; rename_i _ ih Γ' G' Z hΓ hK hZ hz₀ hz₁
    exact .covariant (ih Γ' G' Z hΓ hK hZ hz₀ hz₁ BC.LftSet.lifetimes_empty)
  case contravariant =>
    pn_circ_intros; rename_i _ ih Γ' G' Z hΓ hK hZ hz₀ hz₁
    exact .contravariant (ih Γ' G' Z hΓ hK hZ hz₁ hz₀ BC.LftSet.lifetimes_empty)
  case invariant =>
    pn_circ_intros; rename_i _ _ ih ih' Γ' G' Z hΓ hK hZ hz₀ hz₁
    exact .invariant (ih Γ' G' Z hΓ hK hZ hz₀ hz₁ BC.LftSet.lifetimes_empty)
      (ih' Γ' G' Z hΓ hK hZ hz₁ hz₀ BC.LftSet.lifetimes_empty)
  case fVar => pn_circ_intros; rename_i hv hc _ _ _ _ _ _ _ _; exact .var hv hc
  case fBox =>
    pn_circ_intros; rename_i hv _ ih Γ' G' Z hΓ hK hZ hzv hzA
    subst hv
    exact .box rfl (ih Γ' G' Z hΓ hK hZ (by avoid_sub hzv) hzA)
  case fLit => pn_circ_intros; rename_i hv _ _ _ _ _ _ _ _; exact .lit hv
  case fShrBorrow => pn_circ_intros; rename_i hv _ _ _ _ _ _ _ _; exact .shrBorrow hv
  case fBot => pn_circ_intros; rename_i hv _ _ _ _ _ _ _ _; exact .bot hv
  case fFnPtr => pn_circ_intros; rename_i hv _ _ _ _ _ _ _ _; exact .fnPtr hv
  case fTuple =>
    pn_circ_intros; rename_i hv _ ih Γ' G' Z hΓ hK hZ hzv hzA
    subst hv
    exact .tuple rfl (fun i hi => ih i hi Γ' G' Z hΓ hK hZ (by avoid_get hzv) hzA)
  case fMutLoan =>
    pn_circ_intros; rename_i hv _ hallow ih Γ' G' Z hΓ hK hZ hzv hzA
    subst hv
    exact .mutLoan rfl (ih Γ' G' Z hΓ hK hZ (by avoid_sub hzv) hzA)
      (hallow.imp_right fun hd => hΓ.lftDead hd (by avoid_lft hzv))
  case fShrLoan =>
    pn_circ_intros; rename_i hv _ hallow ih Γ' G' Z hΓ hK hZ hzv hzA
    subst hv
    refine .shrLoan rfl (ih Γ' G' Z hΓ hK hZ (by avoid_sub hzv) hzA) (hallow.imp_right ?_)
    rintro (hdead | ⟨γ, hγ, hle⟩)
    · exact Or.inl (hΓ.lftDead hdead (by avoid_lft hzv))
    · exact Or.inr ⟨γ, hγ, hΓ.lftLe hle (by avoid_lft hzv)⟩
  case fMutBorrow =>
    pn_circ_intros; rename_i β _ _ hv _ _ ihs ihc Γ' G' Z hΓ hK hZ hzv hzA
    subst hv
    exact .mutBorrow rfl
      (ihs (Γ'.kill β) G' Z (hΓ.kill β) (leExcept_killSet_kill hK hZ β)
        (BC.LftCtx.avoids_kill hZ β) (by avoid_sub hzv) (by avoid_sub hzv)
        BC.LftSet.lifetimes_empty)
      (ihc Γ' G' Z hΓ hK hZ (by avoid_sub hzv) BC.LftSet.lifetimes_empty)
  case fResBorrow =>
    pn_circ_intros; rename_i hv _ ih Γ' G' Z hΓ hK hZ hzv hzA
    subst hv
    exact .resBorrow rfl (ih Γ' G' Z hΓ hK hZ (fun z hz hm => hzv z hz (by
      simp only [BC.Value.allLifetimes, Finset.mem_union] at hm ⊢; tauto)) hzA)
  case fResLoan =>
    pn_circ_intros; rename_i hv _ _ ihc ihf Γ' G' Z hΓ hK hZ hzv hzA
    subst hv
    exact .resLoan rfl
      (ihc Γ' G' Z hΓ hK hZ (fun z hz hm => hzv z hz (by
        simp only [BC.Value.allLifetimes, Finset.mem_union] at hm ⊢; tauto)) hzA)
      (ihf Γ' G' Z hΓ hK hZ (fun z hz hm => hzv z hz (by
        simp only [BC.Value.allLifetimes, Finset.mem_union] at hm ⊢; tauto)) hzA)
  case fAdt =>
    pn_circ_intros; rename_i hv hd hlenα hlenτ hlft _ _ ih Γ' G' Z hΓ hK hZ hzv hzA
    subst hv
    exact .adt rfl hd hlenα hlenτ (hlft.leExcept hΓ hZ (avoid_lfts hzv))
      (fun j hj hvar => ih j hj hvar Γ' G' Z hΓ hK hZ (by avoid_get hzv)
        BC.LftSet.lifetimes_empty) (fun _ _ h => absurd rfl h)
  case fCons =>
    pn_circ_intros; rename_i hv hd hlenτ hn hlenυ _ ih Γ' G' Z hΓ hK hZ hzv hzA
    subst hv
    exact .cons rfl hd hlenτ hn hlenυ
      (fun k hk => ih k hk Γ' G' Z hΓ hK hZ (by avoid_get hzv) hzA)
  case fStruct =>
    pn_circ_intros; rename_i hv hd hlenα hlenτ hone hτf _ ih Γ' G' Z hΓ hK hZ hzv hzA
    subst hv hτf
    exact .struct rfl hd hlenα hlenτ hone rfl (fun k hk => ih k hk Γ' G' Z hΓ hK hZ
      (avoid_fieldTypes (avoid_lfts hzv) (fun τ hτ z hz hm => hzv z hz (by
          simp only [BC.Value.allLifetimes, Finset.mem_union]
          exact Or.inr (BC.Values.mem_foldl_allLifetimes hτ hm))) _ (List.getElem_mem _)) hzA)
  case fSymbolic => pn_circ_intros; rename_i hv _ _ _ _ _ _ _ _; exact .symbolic hv
  case fIfThenElse =>
    pn_circ_intros; rename_i hv _ _ ih₀ ih₁ Γ' G' Z hΓ hK hZ hzv hzA
    subst hv
    exact .ifThenElse rfl (ih₀ Γ' G' Z hΓ hK hZ (by avoid_sub hzv) hzA)
      (ih₁ Γ' G' Z hΓ hK hZ (by avoid_sub hzv) hzA)

/-- **`⊢_G ≤` under a weakening except on `Z`** between types avoiding `Z`, with an
    enclosing shared-loan set avoiding `Z`. -/
theorem SubtypeMixed.leExcept {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx}
    {G : Finset BC.Lifetime} {Α : BC.LftSet} {τ₀ τ₁ : BC.Value}
    (h : SubtypeMixed D Δ Γ G .circ Α τ₀ τ₁)
    {Γ' : LftCtx} {G' Z : Finset BC.Lifetime}
    (hΓ : BC.Ctx.LeExcept Z Γ.toLftCtx Γ'.toLftCtx)
    (hK : BC.Ctx.LeExcept Z (Γ.toLftCtx.killSet G) (Γ'.toLftCtx.killSet G'))
    (hZ : ∀ z ∈ Z, z ∉ Γ.toLftCtx.live) (hz₀ : ∀ z ∈ Z, z ∉ τ₀.allLifetimes)
    (hz₁ : ∀ z ∈ Z, z ∉ τ₁.allLifetimes) (hzA : ∀ z ∈ Z, z ∉ Α.lifetimes) :
    SubtypeMixed D Δ Γ' G' .circ Α τ₀ τ₁ :=
  leExceptBlock.1 h rfl Γ' G' Z hΓ hK hZ hz₀ hz₁ hzA

/-- **`⊢_G^inside ≤ ⊥` under a weakening except on `Z`** of a type avoiding `Z`, with an
    enclosing shared-loan set avoiding `Z`. -/
theorem ForgettableMixed.leExcept {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx}
    {G : Finset BC.Lifetime} {Α : BC.LftSet} {inside : Bool} {τ : BC.Value}
    (h : ForgettableMixed D Δ Γ G .circ Α inside τ)
    {Γ' : LftCtx} {G' Z : Finset BC.Lifetime}
    (hΓ : BC.Ctx.LeExcept Z Γ.toLftCtx Γ'.toLftCtx)
    (hK : BC.Ctx.LeExcept Z (Γ.toLftCtx.killSet G) (Γ'.toLftCtx.killSet G'))
    (hZ : ∀ z ∈ Z, z ∉ Γ.toLftCtx.live) (hz : ∀ z ∈ Z, z ∉ τ.allLifetimes)
    (hzA : ∀ z ∈ Z, z ∉ Α.lifetimes) :
    ForgettableMixed D Δ Γ' G' .circ Α inside τ :=
  leExceptBlock.2 h rfl Γ' G' Z hΓ hK hZ hz hzA

/-- `⊢_G ≤&` at a fixed ghost set under a weakening except on `Z` of the machine context
    (L6.5: the leaves follow by `Ctx.LeExcept.killSet`). -/
theorem SharedSubtypeMixed.leExcept_flat {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ Γ' : LftCtx}
    {G Z : Finset BC.Lifetime} {τ₀ τ₁ : BC.Value} (h : SharedSubtypeMixed D Δ Γ G .circ τ₀ τ₁)
    (hΓ : BC.Ctx.LeExcept Z Γ.toLftCtx Γ'.toLftCtx) (hZ : ∀ z ∈ Z, z ∉ Γ.toLftCtx.live)
    (hz₀ : ∀ z ∈ Z, z ∉ τ₀.allLifetimes) (hz₁ : ∀ z ∈ Z, z ∉ τ₁.allLifetimes) :
    SharedSubtypeMixed D Δ Γ' G .circ τ₀ τ₁ :=
  h.leExcept hΓ hΓ.killSet hZ hz₀ hz₁

/-- `⊢_G ≤` at a fixed ghost set under a weakening except on `Z` of the machine context. -/
theorem SubtypeMixed.leExcept_flat {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ Γ' : LftCtx}
    {G Z : Finset BC.Lifetime} {Α : BC.LftSet} {τ₀ τ₁ : BC.Value}
    (h : SubtypeMixed D Δ Γ G .circ Α τ₀ τ₁)
    (hΓ : BC.Ctx.LeExcept Z Γ.toLftCtx Γ'.toLftCtx) (hZ : ∀ z ∈ Z, z ∉ Γ.toLftCtx.live)
    (hz₀ : ∀ z ∈ Z, z ∉ τ₀.allLifetimes) (hz₁ : ∀ z ∈ Z, z ∉ τ₁.allLifetimes)
    (hzA : ∀ z ∈ Z, z ∉ Α.lifetimes) :
    SubtypeMixed D Δ Γ' G .circ Α τ₀ τ₁ :=
  h.leExcept hΓ hΓ.killSet hZ hz₀ hz₁ hzA


/-- `⊢_G^inside ≤ ⊥` at a fixed ghost set under a weakening except on `Z` of the machine
    context. -/
theorem ForgettableMixed.leExcept_flat {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ Γ' : LftCtx}
    {G Z : Finset BC.Lifetime} {Α : BC.LftSet} {inside : Bool} {τ : BC.Value}
    (h : ForgettableMixed D Δ Γ G .circ Α inside τ)
    (hΓ : BC.Ctx.LeExcept Z Γ.toLftCtx Γ'.toLftCtx) (hZ : ∀ z ∈ Z, z ∉ Γ.toLftCtx.live)
    (hz : ∀ z ∈ Z, z ∉ τ.allLifetimes) (hzA : ∀ z ∈ Z, z ∉ Α.lifetimes) :
    ForgettableMixed D Δ Γ' G .circ Α inside τ :=
  h.leExcept hΓ hΓ.killSet hZ hz hzA

end BorrowCheck.LLBCA

end
