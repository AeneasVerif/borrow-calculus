/-
  BorrowCheck.LLBCA.Proofs.Ghost.MixedRename — renaming the lifetimes of a mixed derivation
  `⊢_G` along a permutation.

  The mixed analogue of BC's `subtypeBlock_substLifetimes` (`BC/Proofs/SubtypingRename.lean`):
  the lifetime skeleton is renamed in `σ(Γ)`, the ghost set to `σ(G)`, and a
  function-pointer leaf, a BC derivation in `kill(Γ, G)`, is renamed by BC's transport, since
  `σ(kill(Γ, G)) = kill(σ(Γ), σ(G))` (`LftCtx.killSet_substLifetimes`). Forgettability
  premises are BC's, renamed by BC's transport. The target context is any LLBCα context whose
  underlying BC context is `σ(Γ)` (the judgement reads its ghosts only through `G`).
-/
module

public import BorrowCheck.LLBCA.Proofs.Ghost.MixedMeta
public import BorrowCheck.BC.Proofs.SubtypingRename

@[expose] public section

namespace BorrowCheck.LLBCA

open BorrowCheck.BC (LftDead LftGe LftLe LftComp LftRenaming)

/-- The leaf context of a renamed derivation. -/
theorem killSet_substLifetimes_of_eq (σ : BC.Lifetime → BC.Lifetime) [LftRenaming σ]
    {Γ Γ' : LftCtx} (hΓ' : Γ'.toLftCtx = BC.LftCtx.substLifetimes σ Γ.toLftCtx)
    (G : Finset BC.Lifetime) :
    BC.LftCtx.substLifetimes σ (Γ.toLftCtx.killSet G) = Γ'.toLftCtx.killSet (G.image σ) := by
  rw [hΓ']
  exact BC.LftCtx.killSet_substLifetimes (ρ := LftRenaming.perm σ) Γ.toLftCtx G

/-- **Renaming `⊢_G ≤&`** along a permutation. -/
theorem SharedSubtypeMixed.substLifetimes {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx}
    {G : Finset BC.Lifetime} {τ τ' : BC.Value} (h : SharedSubtypeMixed D Δ Γ G τ τ')
    (σ : BC.Lifetime → BC.Lifetime) [LftRenaming σ] {Γ' : LftCtx}
    (hΓ' : Γ'.toLftCtx = BC.LftCtx.substLifetimes σ Γ.toLftCtx) :
    SharedSubtypeMixed D Δ Γ' (G.image σ) (τ.substLifetimes σ) (τ'.substLifetimes σ) := by
  refine @SharedSubtypeMixed.rec D Δ
    (motive_1 := fun Γ G τ τ' _ => ∀ (σ : BC.Lifetime → BC.Lifetime) [LftRenaming σ]
      (Γ' : LftCtx), Γ'.toLftCtx = BC.LftCtx.substLifetimes σ Γ.toLftCtx →
      SharedSubtypeMixed D Δ Γ' (G.image σ) (τ.substLifetimes σ) (τ'.substLifetimes σ))
    (motive_2 := fun Γ G p τ τ' _ => ∀ (σ : BC.Lifetime → BC.Lifetime) [LftRenaming σ]
      (Γ' : LftCtx), Γ'.toLftCtx = BC.LftCtx.substLifetimes σ Γ.toLftCtx →
      SharedSubtypeMixedV D Δ Γ' (G.image σ) p (τ.substLifetimes σ) (τ'.substLifetimes σ))
    ?refl ?transRule ?literalValue ?mutBorrow ?shrBorrow ?mutLoan ?shrLoan ?resBorrow
    ?resBorrowActivate ?resBorrowRight ?resLoan ?resLoanActivate ?resLoanDeadRight ?box ?bot
    ?mutLoanDeadLeft ?shrLoanLeft ?mutLoanRight ?shrLoanRight ?tuple ?adt ?cons ?consAdt
    ?adtStruct ?fnPtr ?symbolicElim ?symbolicSubtype ?ifThenElse ?covariant ?contravariant
    ?invariant _ _ _ _ h σ inferInstance Γ' hΓ'
  case refl => intros; rename_i heq _ _ _ _; subst heq; exact .refl rfl
  case transRule =>
    intros; rename_i ih₀ ih₁ σ _ Γ' hΓ'
    exact .transRule (ih₀ σ Γ' hΓ') (ih₁ σ Γ' hΓ')
  case literalValue =>
    intros; rename_i hs ht σ _ Γ' hΓ'
    subst hs; subst ht
    simpa [BC.Value.substLifetimes, BC.Literal.Val.toType] using
      (SharedSubtypeMixed.literalValue (D := D) (Δ := Δ) (Γ := Γ') (G := _) rfl rfl)
  case mutBorrow =>
    intros; rename_i he0 he1 hle _ _ ihp ihc σ _ Γ' hΓ'
    subst he0 he1
    simp only [BC.Value.substLifetimes, BC.LftVar.map_rename_bind]
    exact .mutBorrow rfl rfl (hΓ' ▸ LftLe.substLifetimesR σ hle) (ihp σ Γ' hΓ') (ihc σ Γ' hΓ')
  case shrBorrow =>
    intros; rename_i he0 he1 hle _ ih σ _ Γ' hΓ'
    subst he0 he1
    simp only [BC.Value.substLifetimes, BC.LftVar.map_rename_bind]
    exact .shrBorrow rfl rfl (hΓ' ▸ LftLe.substLifetimesR σ hle) (ih σ Γ' hΓ')
  case mutLoan =>
    intros; rename_i he0 he1 hle _ ih σ _ Γ' hΓ'
    subst he0 he1
    simp only [BC.Value.substLifetimes, BC.LftVar.map_rename_bind]
    exact .mutLoan rfl rfl (hΓ' ▸ LftLe.substLifetimesR σ hle) (ih σ Γ' hΓ')
  case shrLoan =>
    intros; rename_i he0 he1 _ ih σ _ Γ' hΓ'
    subst he0 he1
    simp only [BC.Value.substLifetimes, BC.LftVar.map_rename_bind]
    exact .shrLoan rfl rfl (ih σ Γ' hΓ')
  case resBorrow =>
    intros; rename_i he0 he1 hα hβ _ _ ihp ihf σ _ Γ' hΓ'
    subst he0 he1
    simp only [BC.Value.substLifetimes, BC.LftVar.map_rename_bind]
    exact .resBorrow rfl rfl (hΓ' ▸ LftLe.substLifetimesR σ hα)
      (hΓ' ▸ LftLe.substLifetimesR σ hβ) (ihp σ Γ' hΓ') (ihf σ Γ' hΓ')
  case resBorrowActivate =>
    intros; rename_i he0 he1 hd σ _ Γ' hΓ'
    subst he0 he1
    simp only [BC.Value.substLifetimes, BC.LftVar.map_rename_bind]
    exact .resBorrowActivate rfl rfl (hΓ' ▸ LftDead.substLifetimesR σ hd)
  case resBorrowRight =>
    intros; rename_i he0 he1 σ _ Γ' hΓ'
    subst he0 he1
    simp only [BC.Value.substLifetimes, BC.LftVar.map_rename_bind]
    exact .resBorrowRight rfl rfl
  case resLoan =>
    intros; rename_i he0 he1 hα hβ hp _ _ ihc ihf σ _ Γ' hΓ'
    subst he0 he1
    simp only [BC.Value.substLifetimes, BC.LftVar.map_rename_bind]
    exact .resLoan rfl rfl (hΓ' ▸ LftLe.substLifetimesR σ hα)
      (hΓ' ▸ LftLe.substLifetimesR σ hβ) (BC.Compat.substLifetimes σ hp)
      (ihc σ Γ' hΓ') (ihf σ Γ' hΓ')
  case resLoanActivate =>
    intros; rename_i he0 he1 hd hpc hcf σ _ Γ' hΓ'
    subst he0 he1
    simp only [BC.Value.substLifetimes, BC.LftVar.map_rename_bind]
    exact .resLoanActivate rfl rfl (hΓ' ▸ LftDead.substLifetimesR σ hd)
      (BC.Compat.substLifetimes σ hpc) (BC.Compat.substLifetimes σ hcf)
  case resLoanDeadRight =>
    intros; rename_i he0 he1 hd hpc hcf σ _ Γ' hΓ'
    subst he0 he1
    simp only [BC.Value.substLifetimes, BC.LftVar.map_rename_bind]
    exact .resLoanDeadRight rfl rfl (hΓ' ▸ LftDead.substLifetimesR σ hd)
      (BC.Compat.substLifetimes σ hpc) (BC.Compat.substLifetimes σ hcf)
  case box =>
    intros; rename_i he0 he1 _ ih σ _ Γ' hΓ'
    subst he0 he1
    simp only [BC.Value.substLifetimes]
    exact .box rfl rfl (ih σ Γ' hΓ')
  case bot =>
    intros; rename_i he0 he1 hc σ _ Γ' hΓ'
    subst he0 he1
    simp only [BC.Value.substLifetimes]
    exact .bot rfl rfl (BC.Compat.substLifetimes σ hc)
  case mutLoanDeadLeft =>
    intros; rename_i he0 he1 hd _ ih σ _ Γ' hΓ'
    subst he0 he1
    simp only [BC.Value.substLifetimes, BC.LftVar.map_rename_bind]
    exact .mutLoanDeadLeft rfl rfl (hΓ' ▸ LftDead.substLifetimesR σ hd) (ih σ Γ' hΓ')
  case shrLoanLeft =>
    intros; rename_i he0 he1 _ ih σ _ Γ' hΓ'
    subst he0 he1
    simp only [BC.Value.substLifetimes, BC.LftVar.map_rename_bind]
    exact .shrLoanLeft rfl rfl (ih σ Γ' hΓ')
  case mutLoanRight =>
    intros; rename_i Γ G _ _ α _ _ he0 he1 _ ih σ _ Γ' hΓ'
    subst he0 he1
    simp only [BC.Value.substLifetimes, BC.LftVar.map_rename_bind]
    refine .mutLoanRight rfl rfl (ih σ (Γ'.kill (α.map σ)) ?_)
    change (Γ'.toLftCtx).kill (α.map σ) = BC.LftCtx.substLifetimes σ (Γ.toLftCtx.kill α)
    rw [hΓ', BC.LftCtx.kill_substLifetimesR σ]
  case shrLoanRight =>
    intros; rename_i he0 he1 _ ih σ _ Γ' hΓ'
    subst he0 he1
    simp only [BC.Value.substLifetimes, BC.LftVar.map_rename_bind]
    exact .shrLoanRight rfl rfl (ih σ Γ' hΓ')
  case tuple =>
    intros; rename_i he0 he1 hlen _ ih σ _ Γ' hΓ'
    subst he0 he1
    simp only [BC.Value.substLifetimes]
    exact .tuple rfl rfl (by simpa) (fun i hi => by
      have hcomponent := ih i (by simpa using hi) σ Γ' hΓ'
      simpa only [List.getElem_map] using hcomponent)
  case adt =>
    intros; rename_i he0 he1 hd hlenα hlenτ hlfts _ ih σ _ Γ' hΓ'
    subst he0 he1
    simp only [BC.Value.substLifetimes, BC.LftVar.map_map_ofOpt_rename]
    refine .adt rfl rfl hd (by simpa) (by simpa) (fun i hi => ?_) (fun j hj => ?_)
    · have hlft := hlfts i (by simpa using hi)
      simpa only [List.getElem_map, hΓ'] using LftComp.substLifetimesR σ hlft
    · have harg := ih j (by simpa using hj) σ Γ' hΓ'
      simpa only [List.getElem_map] using harg
  case cons =>
    intros; rename_i he0 he1 hlenτ hargs hlenυ _ ihυ σ _ Γ' hΓ'
    subst he0 he1
    simp only [BC.Value.substLifetimes]
    refine .cons rfl rfl (by simpa using hlenτ) (fun j hj => ?_)
      (by simpa) (fun k hk => ?_)
    · simpa only [List.getElem_map] using
        BC.Compat.substLifetimes σ (hargs j (by simpa using hj))
    · have hfield := ihυ k (by simpa using hk) σ Γ' hΓ'
      simpa only [List.getElem_map] using hfield
  case consAdt =>
    intros; rename_i he0 he1 hd hα hlenτ hargs hn hfields hlenυ _ ihυ σ _ Γ' hΓ'
    subst he0 he1
    simp only [BC.Value.substLifetimes, BC.LftVar.map_map_ofOpt_rename]
    refine .consAdt rfl rfl hd (by simpa using hα) (by simpa using hlenτ) ?_ hn
      (BC.TypeDecl.fieldTypes_substLifetimes (σ := σ) hfields)
      (by simpa) (fun k hk => ?_)
    · intro j hj
      simpa only [List.getElem_map] using
        BC.Compat.substLifetimes σ (hargs j (by simpa using hj))
    · have hfield := ihυ k (by simpa using hk) σ Γ' hΓ'
      simpa only [List.getElem_map] using hfield
  case adtStruct =>
    intros; rename_i he0 he1 hd hα hone hlenτ hargs hfields hlenυ _ ihυ σ _ Γ' hΓ'
    subst he0 he1
    simp only [BC.Value.substLifetimes, BC.LftVar.map_map_ofOpt_rename]
    refine .adtStruct rfl rfl hd (by simpa using hα) hone (by simpa using hlenτ) ?_
      (BC.TypeDecl.fieldTypes_substLifetimes (σ := σ) hfields)
      (by simpa) (fun k hk => ?_)
    · intro j hj
      simpa only [List.getElem_map] using
        BC.Compat.substLifetimes σ (hargs j (by simpa using hj))
    · have hfield := ihυ k (by simpa using hk) σ Γ' hΓ'
      simpa only [List.getElem_map] using hfield
  case fnPtr =>
    intros; rename_i Γ G _ _ _ _ _ _ _ _ _ he0 he1 hfn σ _ Γ' hΓ'
    subst he0 he1
    have hK := (BC.subtypeBlock_substLifetimes (D := D) (Δ := Δ.toBC)).1 hfn (σ := σ)
    rw [killSet_substLifetimes_of_eq σ hΓ' G] at hK
    simp only [BC.Value.substLifetimes] at hK ⊢
    exact .fnPtr rfl rfl hK
  case symbolicElim =>
    intros; rename_i hs ht σ _ Γ' hΓ'
    subst hs ht
    simp only [BC.Value.substLifetimes]
    exact .symbolicElim rfl rfl
  case symbolicSubtype =>
    intros; rename_i hs ht _ ih σ _ Γ' hΓ'
    subst hs ht
    have ih := ih σ Γ' hΓ'
    simp only [BC.Value.substLifetimes] at ih ⊢
    exact .symbolicSubtype rfl rfl ih
  case ifThenElse =>
    intros; rename_i hs ht _ _ ih₀ ih₁ σ _ Γ' hΓ'
    subst hs ht
    simp only [BC.Value.substLifetimes]
    exact .ifThenElse rfl rfl (ih₀ σ Γ' hΓ') (ih₁ σ Γ' hΓ')
  case covariant => intros; rename_i _ ih σ _ Γ' hΓ'; exact .covariant (ih σ Γ' hΓ')
  case contravariant => intros; rename_i _ ih σ _ Γ' hΓ'; exact .contravariant (ih σ Γ' hΓ')
  case invariant =>
    intros; rename_i _ _ ih ih' σ _ Γ' hΓ'
    exact .invariant (ih σ Γ' hΓ') (ih' σ Γ' hΓ')

/-- Proven together: renaming mixed subtyping and mixed forgettability along a permutation. -/
private theorem renameBlock {D : BC.DeclCtx} {Δ : TyVarCtx} :
    (∀ {Γ : LftCtx} {G : Finset BC.Lifetime} {Α : BC.LftSet} {τ τ' : BC.Value},
      SubtypeMixed D Δ Γ G Α τ τ' →
      ∀ (σ : BC.Lifetime → BC.Lifetime) [LftRenaming σ] (Γ' : LftCtx),
        Γ'.toLftCtx = BC.LftCtx.substLifetimes σ Γ.toLftCtx →
        SubtypeMixed D Δ Γ' (G.image σ) (Α.image (Option.map σ)) (τ.substLifetimes σ)
          (τ'.substLifetimes σ)) ∧
    (∀ {Γ : LftCtx} {G : Finset BC.Lifetime} {Α : BC.LftSet} {inside : Bool} {τ : BC.Value},
      ForgettableMixed D Δ Γ G Α inside τ →
      ∀ (σ : BC.Lifetime → BC.Lifetime) [LftRenaming σ] (Γ' : LftCtx),
        Γ'.toLftCtx = BC.LftCtx.substLifetimes σ Γ.toLftCtx →
        ForgettableMixed D Δ Γ' (G.image σ) (Α.image (Option.map σ)) inside
          (τ.substLifetimes σ)) := by
  have hfilter : ∀ {Γ : LftCtx} (σ : BC.Lifetime → BC.Lifetime) [LftRenaming σ]
      {Γ' : LftCtx}, Γ'.toLftCtx = BC.LftCtx.substLifetimes σ Γ.toLftCtx →
      ∀ (μ : Option BC.Lifetime) (Α : BC.LftSet),
      ∀ β ∈ (BC.LftSet.filterLe Γ.toLftCtx μ Α).image (Option.map σ),
        β ∈ BC.LftSet.filterLe Γ'.toLftCtx (μ.map σ) (Α.image (Option.map σ)) ∨
        LftDead Γ'.toLftCtx β := by
    intro Γ σ _ Γ' hΓ' μ Α
    rw [hΓ']
    exact BC.LftSet.filterLe_image_subst σ
  refine ⟨@SubtypeMixed.rec D Δ
    (motive_1 := fun Γ G Α τ τ' _ => ∀ (σ : BC.Lifetime → BC.Lifetime) [LftRenaming σ]
      (Γ' : LftCtx), Γ'.toLftCtx = BC.LftCtx.substLifetimes σ Γ.toLftCtx →
      SubtypeMixed D Δ Γ' (G.image σ) (Α.image (Option.map σ)) (τ.substLifetimes σ)
        (τ'.substLifetimes σ))
    (motive_2 := fun Γ G p τ τ' _ => ∀ (σ : BC.Lifetime → BC.Lifetime) [LftRenaming σ]
      (Γ' : LftCtx), Γ'.toLftCtx = BC.LftCtx.substLifetimes σ Γ.toLftCtx →
      SubtypeMixedV D Δ Γ' (G.image σ) p (τ.substLifetimes σ) (τ'.substLifetimes σ))
    (motive_3 := fun Γ G Α inside τ _ => ∀ (σ : BC.Lifetime → BC.Lifetime) [LftRenaming σ]
      (Γ' : LftCtx), Γ'.toLftCtx = BC.LftCtx.substLifetimes σ Γ.toLftCtx →
      ForgettableMixed D Δ Γ' (G.image σ) (Α.image (Option.map σ)) inside
        (τ.substLifetimes σ))
    ?refl ?transRule ?literalValue ?mutBorrow ?shrBorrow ?mutLoan ?resBorrow ?resBorrowActivate
    ?resBorrowRight ?resLoan ?resLoanActivate ?resLoanDeadRight ?shrLoan ?shrLoanSubsumed ?box
    ?bot ?mutLoanDeadLeft ?shrLoanDeadLeft ?mutLoanRight ?mutLoanSame ?shrLoanRight ?tuple ?adt
    ?cons ?consAdt ?adtStruct ?fnPtr ?symbolicElim ?symbolicSubtype ?ifThenElse ?covariant
    ?contravariant ?invariant ?fVar ?fBox ?fLit ?fShrBorrow ?fBot ?fFnPtr ?fTuple ?fMutLoan
    ?fShrLoan ?fMutBorrow ?fResBorrow ?fResLoan ?fAdt ?fCons ?fStruct ?fSymbolic ?fIfThenElse,
    @ForgettableMixed.rec D Δ
    (motive_1 := fun Γ G Α τ τ' _ => ∀ (σ : BC.Lifetime → BC.Lifetime) [LftRenaming σ]
      (Γ' : LftCtx), Γ'.toLftCtx = BC.LftCtx.substLifetimes σ Γ.toLftCtx →
      SubtypeMixed D Δ Γ' (G.image σ) (Α.image (Option.map σ)) (τ.substLifetimes σ)
        (τ'.substLifetimes σ))
    (motive_2 := fun Γ G p τ τ' _ => ∀ (σ : BC.Lifetime → BC.Lifetime) [LftRenaming σ]
      (Γ' : LftCtx), Γ'.toLftCtx = BC.LftCtx.substLifetimes σ Γ.toLftCtx →
      SubtypeMixedV D Δ Γ' (G.image σ) p (τ.substLifetimes σ) (τ'.substLifetimes σ))
    (motive_3 := fun Γ G Α inside τ _ => ∀ (σ : BC.Lifetime → BC.Lifetime) [LftRenaming σ]
      (Γ' : LftCtx), Γ'.toLftCtx = BC.LftCtx.substLifetimes σ Γ.toLftCtx →
      ForgettableMixed D Δ Γ' (G.image σ) (Α.image (Option.map σ)) inside
        (τ.substLifetimes σ))
    ?refl ?transRule ?literalValue ?mutBorrow ?shrBorrow ?mutLoan ?resBorrow ?resBorrowActivate
    ?resBorrowRight ?resLoan ?resLoanActivate ?resLoanDeadRight ?shrLoan ?shrLoanSubsumed ?box
    ?bot ?mutLoanDeadLeft ?shrLoanDeadLeft ?mutLoanRight ?mutLoanSame ?shrLoanRight ?tuple ?adt
    ?cons ?consAdt ?adtStruct ?fnPtr ?symbolicElim ?symbolicSubtype ?ifThenElse ?covariant
    ?contravariant ?invariant ?fVar ?fBox ?fLit ?fShrBorrow ?fBot ?fFnPtr ?fTuple ?fMutLoan
    ?fShrLoan ?fMutBorrow ?fResBorrow ?fResLoan ?fAdt ?fCons ?fStruct ?fSymbolic ?fIfThenElse⟩
  case refl => intros; rename_i heq _ _ _ _; subst heq; exact .refl rfl
  case transRule =>
    intros; rename_i ih₀ ih₁ σ _ Γ' hΓ'
    exact .transRule (ih₀ σ Γ' hΓ') (ih₁ σ Γ' hΓ')
  case literalValue =>
    intros; rename_i hs ht σ _ Γ' hΓ'
    subst hs; subst ht
    simpa [BC.Value.substLifetimes, BC.Literal.Val.toType] using
      (SubtypeMixed.literalValue (D := D) (Δ := Δ) (Γ := Γ') (G := _) (Α := _) rfl rfl)
  case mutBorrow =>
    intros; rename_i Γ _ _ _ _ α _ _ _ _ _ he0 he1 hle _ _ ihp ihc σ _ Γ' hΓ'
    subst he0 he1
    have ihp := ihp σ Γ' hΓ'
    simp only [Finset.image_empty] at ihp
    simp only [BC.Value.substLifetimes, BC.LftVar.map_rename_bind]
    exact .mutBorrow rfl rfl (hΓ' ▸ LftLe.substLifetimesR σ hle) ihp
      ((ihc σ Γ' hΓ').change_alpha (hfilter σ hΓ' α _))
  case shrBorrow =>
    intros; rename_i he0 he1 hle hs σ _ Γ' hΓ'
    subst he0 he1
    simp only [BC.Value.substLifetimes, BC.LftVar.map_rename_bind]
    exact .shrBorrow rfl rfl (hΓ' ▸ LftLe.substLifetimesR σ hle) (hs.substLifetimes σ hΓ')
  case mutLoan =>
    intros; rename_i he0 he1 hle _ ih σ _ Γ' hΓ'
    subst he0 he1
    simp only [BC.Value.substLifetimes, BC.LftVar.map_rename_bind]
    exact .mutLoan rfl rfl (hΓ' ▸ LftLe.substLifetimesR σ hle) (ih σ Γ' hΓ')
  case resBorrow =>
    intros; rename_i Γ _ _ _ _ _ _ β _ _ _ _ _ he0 he1 hα hβ _ _ ihp ihf σ _ Γ' hΓ'
    subst he0 he1
    have ihf := ihf σ Γ' hΓ'
    simp only [Finset.image_empty] at ihf
    simp only [BC.Value.substLifetimes, BC.LftVar.map_rename_bind]
    exact .resBorrow rfl rfl (hΓ' ▸ LftLe.substLifetimesR σ hα)
      (hΓ' ▸ LftLe.substLifetimesR σ hβ)
      ((ihp σ Γ' hΓ').change_alpha (hfilter σ hΓ' β _)) ihf
  case resBorrowActivate =>
    intros; rename_i he0 he1 hd σ _ Γ' hΓ'
    subst he0 he1
    simp only [BC.Value.substLifetimes, BC.LftVar.map_rename_bind]
    exact .resBorrowActivate rfl rfl (hΓ' ▸ LftDead.substLifetimesR σ hd)
  case resBorrowRight =>
    intros; rename_i he0 he1 σ _ Γ' hΓ'
    subst he0 he1
    simp only [BC.Value.substLifetimes, BC.LftVar.map_rename_bind]
    exact .resBorrowRight rfl rfl
  case resLoan =>
    intros; rename_i Γ _ _ _ _ α _ _ _ _ _ _ _ _ _ he0 he1 hα hβ _ _ _ ihp ihc ihf σ _ Γ' hΓ'
    subst he0 he1
    have ihp := ihp σ Γ' hΓ'
    simp only [Finset.image_empty] at ihp
    simp only [BC.Value.substLifetimes, BC.LftVar.map_rename_bind]
    exact .resLoan rfl rfl (hΓ' ▸ LftLe.substLifetimesR σ hα)
      (hΓ' ▸ LftLe.substLifetimesR σ hβ) ihp
      ((ihc σ Γ' hΓ').change_alpha (hfilter σ hΓ' α _)) (ihf σ Γ' hΓ')
  case resLoanActivate =>
    intros; rename_i he0 he1 hd hcf _ hfg σ _ Γ' hΓ'
    subst he0 he1
    have hfg := hfg σ Γ' hΓ'
    simp only [BC.Value.substLifetimes, BC.LftVar.map_rename_bind, Finset.image_empty] at hfg ⊢
    exact .resLoanActivate rfl rfl (hΓ' ▸ LftDead.substLifetimesR σ hd)
      (BC.Compat.substLifetimes σ hcf) hfg
  case resLoanDeadRight =>
    intros; rename_i he0 he1 hd hpc hcf σ _ Γ' hΓ'
    subst he0 he1
    simp only [BC.Value.substLifetimes, BC.LftVar.map_rename_bind]
    exact .resLoanDeadRight rfl rfl (hΓ' ▸ LftDead.substLifetimesR σ hd)
      (BC.Compat.substLifetimes σ hpc) (BC.Compat.substLifetimes σ hcf)
  case shrLoan =>
    intros; rename_i he0 he1 hle _ ih σ _ Γ' hΓ'
    subst he0 he1
    have ih := ih σ Γ' hΓ'
    simp only [Finset.image_insert] at ih
    simp only [BC.Value.substLifetimes, BC.LftVar.map_rename_bind]
    exact .shrLoan rfl rfl (hΓ' ▸ LftLe.substLifetimesR σ hle) ih
  case shrLoanSubsumed =>
    intros; rename_i he0 he1 hmem hle _ ih σ _ Γ' hΓ'
    subst he0 he1
    simp only [BC.Value.substLifetimes, BC.LftVar.map_rename_bind]
    exact .shrLoanSubsumed rfl rfl (Finset.mem_image_of_mem (Option.map σ) hmem)
      (hΓ' ▸ LftLe.substLifetimesR σ hle) (ih σ Γ' hΓ')
  case box =>
    intros; rename_i he0 he1 _ ih σ _ Γ' hΓ'
    subst he0 he1
    simp only [BC.Value.substLifetimes]
    exact .box rfl rfl (ih σ Γ' hΓ')
  case bot =>
    intros; rename_i he0 he1 _ hc hfg σ _ Γ' hΓ'
    subst he0 he1
    simp only [BC.Value.substLifetimes]
    exact .bot rfl rfl (hfg σ Γ' hΓ') (BC.Compat.substLifetimes σ hc)
  case mutLoanDeadLeft =>
    intros; rename_i he0 he1 hd _ ih σ _ Γ' hΓ'
    subst he0 he1
    simp only [BC.Value.substLifetimes, BC.LftVar.map_rename_bind]
    exact .mutLoanDeadLeft rfl rfl (hΓ' ▸ LftDead.substLifetimesR σ hd) (ih σ Γ' hΓ')
  case shrLoanDeadLeft =>
    intros; rename_i he0 he1 hd _ ih σ _ Γ' hΓ'
    subst he0 he1
    simp only [BC.Value.substLifetimes, BC.LftVar.map_rename_bind]
    exact .shrLoanDeadLeft rfl rfl (hΓ' ▸ LftDead.substLifetimesR σ hd) (ih σ Γ' hΓ')
  case mutLoanRight =>
    intros; rename_i Γ _ _ _ _ α _ _ he0 he1 _ _ ih hfg σ _ Γ' hΓ'
    subst he0 he1
    simp only [BC.Value.substLifetimes, BC.LftVar.map_rename_bind]
    refine .mutLoanRight rfl rfl (ih σ (Γ'.kill (α.map σ)) ?_) (hfg σ Γ' hΓ')
    change (Γ'.toLftCtx).kill (α.map σ) = BC.LftCtx.substLifetimes σ (Γ.toLftCtx.kill α)
    rw [hΓ', BC.LftCtx.kill_substLifetimesR σ]
  case mutLoanSame =>
    intros; rename_i he0 he1 _ ih σ _ Γ' hΓ'
    subst he0 he1
    simp only [BC.Value.substLifetimes, BC.LftVar.map_rename_bind]
    exact .mutLoanSame rfl rfl (ih σ Γ' hΓ')
  case shrLoanRight =>
    intros; rename_i he0 he1 _ ih σ _ Γ' hΓ'
    subst he0 he1
    have ih := ih σ Γ' hΓ'
    simp only [Finset.image_insert] at ih
    simp only [BC.Value.substLifetimes, BC.LftVar.map_rename_bind]
    exact .shrLoanRight rfl rfl ih
  case tuple =>
    intros; rename_i he0 he1 hlen _ ih σ _ Γ' hΓ'
    subst he0 he1
    simp only [BC.Value.substLifetimes]
    exact .tuple rfl rfl (by simpa) (fun i hi => by
      have hcomponent := ih i (by simpa using hi) σ Γ' hΓ'
      simpa only [List.getElem_map] using hcomponent)
  case adt =>
    intros; rename_i he0 he1 hd hlenα hlenτ hlfts _ ih σ _ Γ' hΓ'
    subst he0 he1
    simp only [BC.Value.substLifetimes, BC.LftVar.map_map_ofOpt_rename]
    refine .adt rfl rfl hd (by simpa) (by simpa) (fun i hi => ?_) (fun j hj => ?_)
    · have hlft := hlfts i (by simpa using hi)
      simpa only [List.getElem_map, hΓ'] using LftComp.substLifetimesR σ hlft
    · have harg := ih j (by simpa using hj) σ Γ' hΓ'
      simpa only [List.getElem_map] using harg
  case cons =>
    intros; rename_i he0 he1 hlenτ hargs hlenυ _ ihυ σ _ Γ' hΓ'
    subst he0 he1
    simp only [BC.Value.substLifetimes]
    refine .cons rfl rfl (by simpa using hlenτ) (fun j hj => ?_)
      (by simpa) (fun k hk => ?_)
    · simpa only [List.getElem_map] using
        BC.Compat.substLifetimes σ (hargs j (by simpa using hj))
    · have hfield := ihυ k (by simpa using hk) σ Γ' hΓ'
      simpa only [List.getElem_map] using hfield
  case consAdt =>
    intros; rename_i he0 he1 hd hα hlenτ hargs hn hfields hlenυ _ ihυ σ _ Γ' hΓ'
    subst he0 he1
    simp only [BC.Value.substLifetimes, BC.LftVar.map_map_ofOpt_rename]
    refine .consAdt rfl rfl hd (by simpa using hα) (by simpa using hlenτ) ?_ hn
      (BC.TypeDecl.fieldTypes_substLifetimes (σ := σ) hfields)
      (by simpa) (fun k hk => ?_)
    · intro j hj
      simpa only [List.getElem_map] using
        BC.Compat.substLifetimes σ (hargs j (by simpa using hj))
    · have hfield := ihυ k (by simpa using hk) σ Γ' hΓ'
      simpa only [List.getElem_map] using hfield
  case adtStruct =>
    intros; rename_i he0 he1 hd hα hone hlenτ hargs hfields hlenυ _ ihυ σ _ Γ' hΓ'
    subst he0 he1
    simp only [BC.Value.substLifetimes, BC.LftVar.map_map_ofOpt_rename]
    refine .adtStruct rfl rfl hd (by simpa using hα) hone (by simpa using hlenτ) ?_
      (BC.TypeDecl.fieldTypes_substLifetimes (σ := σ) hfields)
      (by simpa) (fun k hk => ?_)
    · intro j hj
      simpa only [List.getElem_map] using
        BC.Compat.substLifetimes σ (hargs j (by simpa using hj))
    · have hfield := ihυ k (by simpa using hk) σ Γ' hΓ'
      simpa only [List.getElem_map] using hfield
  case fnPtr =>
    intros; rename_i Γ G _ _ _ _ _ _ _ _ _ _ he0 he1 hfn σ _ Γ' hΓ'
    subst he0 he1
    have hK := (BC.subtypeBlock_substLifetimes (D := D) (Δ := Δ.toBC)).2.1 hfn (σ := σ)
    rw [killSet_substLifetimes_of_eq σ hΓ' G] at hK
    simp only [BC.Value.substLifetimes] at hK ⊢
    exact .fnPtr rfl rfl hK
  case symbolicElim =>
    intros; rename_i hs ht σ _ Γ' hΓ'
    subst hs ht
    simp only [BC.Value.substLifetimes]
    exact .symbolicElim rfl rfl
  case symbolicSubtype =>
    intros; rename_i hs ht _ ih σ _ Γ' hΓ'
    subst hs ht
    have ih := ih σ Γ' hΓ'
    simp only [BC.Value.substLifetimes] at ih ⊢
    exact .symbolicSubtype rfl rfl ih
  case ifThenElse =>
    intros; rename_i hs ht _ _ ih₀ ih₁ σ _ Γ' hΓ'
    subst hs ht
    simp only [BC.Value.substLifetimes]
    exact .ifThenElse rfl rfl (ih₀ σ Γ' hΓ') (ih₁ σ Γ' hΓ')
  case covariant =>
    intros; rename_i _ ih σ _ Γ' hΓ'
    have ih := ih σ Γ' hΓ'
    simp only [Finset.image_empty] at ih
    exact .covariant ih
  case contravariant =>
    intros; rename_i _ ih σ _ Γ' hΓ'
    have ih := ih σ Γ' hΓ'
    simp only [Finset.image_empty] at ih
    exact .contravariant ih
  case invariant =>
    intros; rename_i _ _ ih ih' σ _ Γ' hΓ'
    have ih := ih σ Γ' hΓ'
    have ih' := ih' σ Γ' hΓ'
    simp only [Finset.image_empty] at ih ih'
    exact .invariant ih ih'
  case fVar =>
    intros; rename_i hτ hc σ _ Γ' hΓ'
    subst hτ
    simp only [BC.Value.substLifetimes]
    exact .var rfl hc
  case fBox =>
    intros; rename_i hτ _ ih σ _ Γ' hΓ'
    subst hτ
    simp only [BC.Value.substLifetimes]
    exact .box rfl (ih σ Γ' hΓ')
  case fLit =>
    intros; rename_i hτ σ _ Γ' hΓ'
    subst hτ
    simp only [BC.Value.substLifetimes]
    exact .lit rfl
  case fShrBorrow =>
    intros; rename_i hτ σ _ Γ' hΓ'
    subst hτ
    simp only [BC.Value.substLifetimes, BC.LftVar.map_rename_bind]
    exact .shrBorrow rfl
  case fBot =>
    intros; rename_i hτ σ _ Γ' hΓ'
    subst hτ
    simp only [BC.Value.substLifetimes]
    exact .bot rfl
  case fFnPtr =>
    intros; rename_i hτ σ _ Γ' hΓ'
    subst hτ
    rw [BC.Value.substLifetimes_fnPtr]
    exact .fnPtr rfl
  case fTuple =>
    intros; rename_i hτ _ ih σ _ Γ' hΓ'
    subst hτ
    simp only [BC.Value.substLifetimes]
    exact .tuple rfl (fun i hi => by
      have hcomponent := ih i (by simpa using hi) σ Γ' hΓ'
      simpa only [List.getElem_map] using hcomponent)
  case fMutLoan =>
    intros; rename_i hτ _ hallow ih σ _ Γ' hΓ'
    subst hτ
    simp only [BC.Value.substLifetimes, BC.LftVar.map_rename_bind]
    exact .mutLoan rfl (ih σ Γ' hΓ')
      (hallow.imp_right fun hd => hΓ' ▸ LftDead.substLifetimesR σ hd)
  case fShrLoan =>
    intros; rename_i hτ _ hallow ih σ _ Γ' hΓ'
    subst hτ
    simp only [BC.Value.substLifetimes, BC.LftVar.map_rename_bind]
    refine .shrLoan rfl (ih σ Γ' hΓ') ?_
    rcases hallow with hin | hdead | ⟨γ, hγ, hle⟩
    · exact Or.inl hin
    · exact Or.inr (Or.inl (hΓ' ▸ LftDead.substLifetimesR σ hdead))
    · exact Or.inr (Or.inr ⟨γ.map σ, Finset.mem_image_of_mem (Option.map σ) hγ,
        hΓ' ▸ LftLe.substLifetimesR σ hle⟩)
  case fMutBorrow =>
    intros; rename_i Γ _ _ _ _ β _ _ hτ _ _ ihsub ihinner σ _ Γ' hΓ'
    subst hτ
    have ihsub := ihsub σ (Γ'.kill (β.map σ)) (by
      change (Γ'.toLftCtx).kill (β.map σ) = BC.LftCtx.substLifetimes σ (Γ.toLftCtx.kill β)
      rw [hΓ', BC.LftCtx.kill_substLifetimesR σ])
    have ihinner := ihinner σ Γ' hΓ'
    simp only [Finset.image_empty] at ihsub ihinner
    simp only [BC.Value.substLifetimes, BC.LftVar.map_rename_bind]
    exact .mutBorrow rfl ihsub ihinner
  case fResBorrow =>
    intros; rename_i hτ _ ih σ _ Γ' hΓ'
    subst hτ
    have ih := ih σ Γ' hΓ'
    simp only [BC.Value.substLifetimes, BC.LftVar.map_rename_bind] at ih ⊢
    exact .resBorrow rfl ih
  case fResLoan =>
    intros; rename_i hτ _ _ ihc ihf σ _ Γ' hΓ'
    subst hτ
    have ihc := ihc σ Γ' hΓ'
    have ihf := ihf σ Γ' hΓ'
    simp only [BC.Value.substLifetimes, BC.LftVar.map_rename_bind] at ihc ihf ⊢
    exact .resLoan rfl ihc ihf
  case fAdt =>
    intros; rename_i hτ hd hlenα hlenτ hlft _ ih σ _ Γ' hΓ'
    subst hτ
    simp only [BC.Value.substLifetimes, BC.LftVar.map_map_ofOpt_rename]
    refine .adt rfl hd (by simpa only [List.length_map] using hlenα)
      (by simpa only [List.length_map] using hlenτ)
      (hΓ' ▸ BC.AdtLftForgettable.substLifetimes σ hlft) (fun j hj hC => ?_)
    have harg := ih j (by simpa using hj) hC σ Γ' hΓ'
    simp only [Finset.image_empty] at harg
    simpa only [List.getElem_map] using harg
  case fCons =>
    intros; rename_i hτ hd hlenτ hn hlenυ _ ih σ _ Γ' hΓ'
    subst hτ
    simp only [BC.Value.substLifetimes]
    refine .cons rfl hd (by simpa only [List.length_map] using hlenτ) hn
      (by simpa only [List.length_map] using hlenυ) (fun k hk => ?_)
    have hfield := ih k (by simpa using hk) σ Γ' hΓ'
    simpa only [List.getElem_map] using hfield
  case fStruct =>
    intros; rename_i hτ hd hlenα hlenτ hone hτf _ ih σ _ Γ' hΓ'
    subst hτ
    simp only [BC.Value.substLifetimes, BC.LftVar.map_map_ofOpt_rename]
    refine .struct rfl hd (by simpa only [List.length_map] using hlenα)
      (by simpa only [List.length_map] using hlenτ) hone
      (BC.TypeDecl.fieldTypes_substLifetimes (σ := σ) hτf) (fun k hk => ?_)
    have hfield := ih k (by simpa using hk) σ Γ' hΓ'
    simpa only [List.getElem_map] using hfield
  case fSymbolic =>
    intros; rename_i hτ σ _ Γ' hΓ'
    subst hτ
    simp only [BC.Value.substLifetimes]
    exact .symbolic rfl
  case fIfThenElse =>
    intros; rename_i hτ _ _ ih₀ ih₁ σ _ Γ' hΓ'
    subst hτ
    simp only [BC.Value.substLifetimes]
    exact .ifThenElse rfl (ih₀ σ Γ' hΓ') (ih₁ σ Γ' hΓ')

/-- **Renaming `⊢_G ≤`** along a permutation (the enclosing shared-loan set is renamed
    too). -/
theorem SubtypeMixed.substLifetimes {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx}
    {G : Finset BC.Lifetime} {Α : BC.LftSet} {τ τ' : BC.Value}
    (h : SubtypeMixed D Δ Γ G Α τ τ')
    (σ : BC.Lifetime → BC.Lifetime) [LftRenaming σ] {Γ' : LftCtx}
    (hΓ' : Γ'.toLftCtx = BC.LftCtx.substLifetimes σ Γ.toLftCtx) :
    SubtypeMixed D Δ Γ' (G.image σ) (Α.image (Option.map σ)) (τ.substLifetimes σ)
      (τ'.substLifetimes σ) :=
  renameBlock.1 h σ Γ' hΓ'

/-- **Renaming `⊢_G^inside ≤ ⊥`** along a permutation. -/
theorem ForgettableMixed.substLifetimes {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx}
    {G : Finset BC.Lifetime} {Α : BC.LftSet} {inside : Bool} {τ : BC.Value}
    (h : ForgettableMixed D Δ Γ G Α inside τ)
    (σ : BC.Lifetime → BC.Lifetime) [LftRenaming σ] {Γ' : LftCtx}
    (hΓ' : Γ'.toLftCtx = BC.LftCtx.substLifetimes σ Γ.toLftCtx) :
    ForgettableMixed D Δ Γ' (G.image σ) (Α.image (Option.map σ)) inside
      (τ.substLifetimes σ) :=
  renameBlock.2 h σ Γ' hΓ'

end BorrowCheck.LLBCA

end
