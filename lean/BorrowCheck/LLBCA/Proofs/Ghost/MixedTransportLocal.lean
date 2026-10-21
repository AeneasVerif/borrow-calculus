/-
  BorrowCheck.LLBCA.Proofs.Ghost.MixedTransportLocal — transport of the mixed judgements at every
  polarity to a target without ghosts, reading the `-FnPtr-Neg-Kill` leaves locally (B18, WP5-end).

  `SubtypeMixed.transport_pol` (`MixedTransportPol.lean`) keeps the `-FnPtr-Neg-Kill` leaves,
  whose protection must then move along `ProtT` (the frozen anchors of `Γ_b` stay frozen in
  `Γ′_b`). When the target has no ghost (`G′ = ∅`, `kill(Γ′, ∅) = Γ′`), a `-Neg-Kill` leaf, BC in
  `kill(Γ, G)`, is a BC comparison in `Γ′` by the weakening `kill(Γ, G) ≤ kill(Γ′, ∅)`, i.e. a
  `-FnPtr-Neg-Local` leaf, which needs no protection (RC-11b argument (iii): ending the ghost of
  a non-nested pointer call). `Polarity.TransRelL` therefore only keeps the protection contexts'
  lifetimes inside the source ones (the binders of `-FnPtr-Pos` stay fresh); the proofs are those
  of `MixedTransportPol.lean`, except at `-Neg-Kill`.
-/
module

public import BorrowCheck.LLBCA.Proofs.Ghost.MixedTransportPol

@[expose] public section

namespace BorrowCheck.LLBCA

open BorrowCheck.BC (LftDead LftLe LftLive LftComp)

open Classical

theorem killSet_empty_bc (Γ : BC.LftCtx) : Γ.killSet ∅ = Γ := by
  apply BC.LftCtx.ext
  · simp [BC.LftCtx.killSet]
  · simp [BC.LftCtx.killSet]
  · simp [BC.LftCtx.killSet]

/-- The transport of a polarity to a target without ghosts (proof-only): `∘` is kept, and the
    protection context `Γ_b` of `+Γ_b`, `±Γ_b` and `−Γ_b` moves to any `Γ′_b` whose lifetimes are
    lifetimes of `Γ_b` (the binders of `-FnPtr-Pos` stay fresh), provided `G′ = ∅`. -/
def Polarity.TransRelL (G' : Finset BC.Lifetime) : Polarity → Polarity → Prop
  | .circ, ε' => ε' = .circ
  | .pos Γ_b, ε' => ∃ Γ_b' : LftCtx, ε' = .pos Γ_b' ∧
      Γ_b'.toLftCtx.lifetimes ⊆ Γ_b.toLftCtx.lifetimes ∧ G' = ∅
  | .pm Γ_b, ε' => ∃ Γ_b' : LftCtx, ε' = .pm Γ_b' ∧
      Γ_b'.toLftCtx.lifetimes ⊆ Γ_b.toLftCtx.lifetimes ∧ G' = ∅
  | .neg Γ_b, ε' => ∃ Γ_b' : LftCtx, ε' = .neg Γ_b' ∧
      Γ_b'.toLftCtx.lifetimes ⊆ Γ_b.toLftCtx.lifetimes ∧ G' = ∅

theorem Polarity.TransRelL.of_posOrPm {G' : Finset BC.Lifetime} {Γ_b : LftCtx}
    {ε ε' : Polarity} (hεm : ε ∈ ({.pos Γ_b, .pm Γ_b} : Set Polarity))
    (h : Polarity.TransRelL G' ε ε') :
    ∃ Γ_b' : LftCtx, ε' ∈ ({.pos Γ_b', .pm Γ_b'} : Set Polarity) ∧
      Γ_b'.toLftCtx.lifetimes ⊆ Γ_b.toLftCtx.lifetimes ∧ G' = ∅ := by
  rcases hεm with hε | hε
  · subst hε
    obtain ⟨Γ_b', rfl, hp, hG⟩ := h
    exact ⟨Γ_b', Or.inl rfl, hp, hG⟩
  · have hε' : ε = .pm Γ_b := hε
    subst hε'
    obtain ⟨Γ_b', rfl, hp, hG⟩ := h
    exact ⟨Γ_b', Or.inr rfl, hp, hG⟩

/-- **Transport of `⊢_G^ε ≤&` to `G′ = ∅`, `-Neg-Kill` leaves read locally** (`transport_pol`, shared part). -/
private theorem sharedTransportPolL {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx}
    {G : Finset BC.Lifetime} {ε : Polarity} {τ τ' : BC.Value}
    (h : SharedSubtypeMixed D Δ Γ G ε τ τ') (Γ' : LftCtx) (G' : Finset BC.Lifetime) (ε' : Polarity)
    (hΓ : BC.Ctx.Le Γ.toLftCtx Γ'.toLftCtx)
    (hK : BC.Ctx.Le (Γ.toLftCtx.killSet G) (Γ'.toLftCtx.killSet G'))
    (hε : Polarity.TransRelL G' ε ε') :
    SharedSubtypeMixed D Δ Γ' G' ε' τ τ' := by
  refine @SharedSubtypeMixed.rec D Δ
    (motive_1 := fun Γ G ε τ τ' _ => ∀ (Γ' : LftCtx) (G' : Finset BC.Lifetime) (ε' : Polarity),
      BC.Ctx.Le Γ.toLftCtx Γ'.toLftCtx →
      BC.Ctx.Le (Γ.toLftCtx.killSet G) (Γ'.toLftCtx.killSet G') →
      Polarity.TransRelL G' ε ε' →
      SharedSubtypeMixed D Δ Γ' G' ε' τ τ')
    (motive_2 := fun Γ G ε p τ τ' _ => ∀ (Γ' : LftCtx) (G' : Finset BC.Lifetime) (ε' : Polarity),
      BC.Ctx.Le Γ.toLftCtx Γ'.toLftCtx →
      BC.Ctx.Le (Γ.toLftCtx.killSet G) (Γ'.toLftCtx.killSet G') →
      Polarity.TransRelL G' ε ε' →
      SharedSubtypeMixedV D Δ Γ' G' ε' p τ τ')
    ?refl ?transRule ?literalValue ?mutBorrow ?shrBorrow ?mutLoan ?shrLoan ?resBorrow
    ?resBorrowActivate ?resBorrowRight ?resLoan ?resLoanActivate ?resLoanDeadRight ?box ?bot
    ?mutLoanDeadLeft ?shrLoanLeft ?mutLoanRight ?shrLoanRight ?tuple ?adt ?cons ?consAdt
    ?adtStruct ?fnPtr ?fnPtrPos ?fnPtrLink ?fnPtrNegKill ?fnPtrNegLocal ?symbolicElim ?symbolicSubtype ?ifThenElse ?covariant ?contravariant
    ?invariant _ _ _ _ _ h Γ' G' ε' hΓ hK hε
  case refl => intros; rename_i heq _ _ _ _ _ _; exact .refl heq
  case transRule =>
    intros; rename_i ih₀ ih₁ Γ' G' ε' hΓ hK hε
    exact .transRule (ih₀ Γ' G' ε' hΓ hK hε) (ih₁ Γ' G' ε' hΓ hK hε)
  case literalValue => intros; exact .literalValue (by assumption) (by assumption)
  case mutBorrow =>
    intros; rename_i he0 he1 hle _ _ ihp ihc Γ' G' ε' hΓ hK hε
    exact .mutBorrow he0 he1 (hΓ.lftLe hle) (ihp Γ' G' ε' hΓ hK hε) (ihc Γ' G' ε' hΓ hK hε)
  case shrBorrow =>
    intros; rename_i he0 he1 hle _ ih Γ' G' ε' hΓ hK hε
    exact .shrBorrow he0 he1 (hΓ.lftLe hle) (ih Γ' G' ε' hΓ hK hε)
  case mutLoan =>
    intros; rename_i he0 he1 hle _ ih Γ' G' ε' hΓ hK hε
    exact .mutLoan he0 he1 (hΓ.lftLe hle) (ih Γ' G' ε' hΓ hK hε)
  case shrLoan =>
    intros; rename_i he0 he1 _ ih Γ' G' ε' hΓ hK hε; exact .shrLoan he0 he1 (ih Γ' G' ε' hΓ hK hε)
  case resBorrow =>
    intros; rename_i he0 he1 hα hβ _ _ ihp ihf Γ' G' ε' hΓ hK hε
    exact .resBorrow he0 he1 (hΓ.lftLe hα) (hΓ.lftLe hβ) (ihp Γ' G' ε' hΓ hK hε) (ihf Γ' G' ε' hΓ hK hε)
  case resBorrowActivate =>
    intros; rename_i he0 he1 hd Γ' G' ε' hΓ hK hε
    exact .resBorrowActivate he0 he1 (hΓ.lftDead hd)
  case resBorrowRight => intros; rename_i he0 he1 _ _ _ _ _ _; exact .resBorrowRight he0 he1
  case resLoan =>
    intros; rename_i he0 he1 hα hβ hp _ _ ihc ihf Γ' G' ε' hΓ hK hε
    exact .resLoan he0 he1 (hΓ.lftLe hα) (hΓ.lftLe hβ) hp (ihc Γ' G' ε' hΓ hK hε)
      (ihf Γ' G' ε' hΓ hK hε)
  case resLoanActivate =>
    intros; rename_i he0 he1 hd hpc hcf Γ' G' ε' hΓ hK hε
    exact .resLoanActivate he0 he1 (hΓ.lftDead hd) hpc hcf
  case resLoanDeadRight =>
    intros; rename_i he0 he1 hd hpc hcf Γ' G' ε' hΓ hK hε
    exact .resLoanDeadRight he0 he1 (hΓ.lftDead hd) hpc hcf
  case box =>
    intros; rename_i he0 he1 _ ih Γ' G' ε' hΓ hK hε; exact .box he0 he1 (ih Γ' G' ε' hΓ hK hε)
  case bot => intros; rename_i he0 he1 hc _ _ _ _ _ _; exact .bot he0 he1 hc
  case mutLoanDeadLeft =>
    intros; rename_i he0 he1 hd _ ih Γ' G' ε' hΓ hK hε
    exact .mutLoanDeadLeft he0 he1 (hΓ.lftDead hd) (ih Γ' G' ε' hΓ hK hε)
  case shrLoanLeft =>
    intros; rename_i he0 he1 _ ih Γ' G' ε' hΓ hK hε; exact .shrLoanLeft he0 he1 (ih Γ' G' ε' hΓ hK hε)
  case mutLoanRight =>
    intros; rename_i α _ _ he0 he1 _ ih Γ' G' ε' hΓ hK hε
    exact .mutLoanRight he0 he1 (ih (Γ'.kill α) G' ε' (hΓ.kill α) (hK.killSet_kill_both α) hε)
  case shrLoanRight =>
    intros; rename_i he0 he1 _ ih Γ' G' ε' hΓ hK hε; exact .shrLoanRight he0 he1 (ih Γ' G' ε' hΓ hK hε)
  case tuple =>
    intros; rename_i he0 he1 hlen _ ih Γ' G' ε' hΓ hK hε
    exact .tuple he0 he1 hlen (fun i hi => ih i hi Γ' G' ε' hΓ hK hε)
  case adt =>
    intros; rename_i he0 he1 hd hlenα hlenτ hlft _ hbc ih Γ' G' ε' hΓ hK hε
    exact .adt he0 he1 hd hlenα hlenτ (fun i hi => LftComp.mono hΓ (hlft i hi))
      (fun j hj => ih j hj Γ' G' ε' hΓ hK hε)
      (fun j hj hne hg => (hbc j hj (fun h => hne (by subst h; exact hε)) hg).mono hΓ)
  case cons =>
    intros; rename_i he0 he1 hlenτ hargs hlenυ _ ih Γ' G' ε' hΓ hK hε
    exact .cons he0 he1 hlenτ hargs hlenυ (fun k hk => ih k hk Γ' G' ε' hΓ hK hε)
  case consAdt =>
    intros; rename_i he0 he1 hd hlenα hlenτ hargs hn hfields hlenυ _ ih Γ' G' ε' hΓ hK hε
    exact .consAdt he0 he1 hd hlenα hlenτ hargs hn hfields hlenυ
      (fun k hk => ih k hk Γ' G' ε' hΓ hK hε)
  case adtStruct =>
    intros; rename_i he0 he1 hd hlenα hone hlenτ hargs hfields hlenυ _ ih Γ' G' ε' hΓ hK hε
    exact .adtStruct he0 he1 hd hlenα hone hlenτ hargs hfields hlenυ
      (fun k hk => ih k hk Γ' G' ε' hΓ hK hε)
  case fnPtr =>
    intros; rename_i hεc he0 he1 hfn Γ' G' ε' hΓ hK hε
    subst hεc
    have hε' : ε' = .circ := hε
    subst hε'
    exact .fnPtr rfl he0 he1 (BC.SharedSubtype.mono hK hfn)
  case fnPtrPos =>
    intros; rename_i hεm he0 he1 hlen hfr hC' hΓo hC hsat _ _ ihargs ihret Γ' G' ε' hΓ hK hε
    subst hΓo
    obtain ⟨Γb', hεm', hp, hG⟩ := Polarity.TransRelL.of_posOrPm hεm hε
    obtain ⟨hfr', -, -, -, hext, hKext, hsat'⟩ := fnPos_transport hΓ hK (hG ▸ Finset.empty_subset _) hfr.dropBase hsat
    have hfr'' := hfr'.addBase (fun β hβ hm => hfr.not_mem_base β hβ (hp hm))
    refine .fnPtrPos hεm' he0 he1 hlen hfr'' hC' rfl hC hsat' ?_ ?_
    · exact fun k hk => ihargs k hk _ G' (.neg Γb') hext hKext ⟨Γb', rfl, hp, hG⟩
    · exact ihret _ G' (.pos Γb') hext hKext ⟨Γb', rfl, hp, hG⟩
  case fnPtrLink =>
    intros; rename_i he0 he1 _ ih Γ' G' ε' hΓ hK hε
    obtain ⟨Γb', rfl, hp, hG⟩ := hε
    exact .fnPtrLink he0 he1 (ih Γ' G' (.neg Γb') hΓ hK ⟨Γb', rfl, hp, hG⟩)
  case fnPtrNegKill =>
    intros; rename_i he0 he1 hfn _ _ Γ' G' ε' hΓ hK hε
    obtain ⟨Γb', hε', -, hG⟩ := hε
    subst hε'
    subst hG
    rw [killSet_empty_bc] at hK
    exact .fnPtrNegLocal he0 he1 (BC.SharedSubtype.mono hK hfn)
  case fnPtrNegLocal =>
    intros; rename_i he0 he1 hfn Γ' G' ε' hΓ hK hε
    obtain ⟨Γb', hε', -, -⟩ := hε
    subst hε'
    exact .fnPtrNegLocal he0 he1 (BC.SharedSubtype.mono hΓ hfn)
  case symbolicElim => intros; exact .symbolicElim (by assumption) (by assumption)
  case symbolicSubtype =>
    intros; rename_i he0 he1 _ ih Γ' G' ε' hΓ hK hε
    exact .symbolicSubtype he0 he1 (ih Γ' G' ε' hΓ hK hε)
  case ifThenElse =>
    intros; rename_i he0 he1 _ _ ih₀ ih₁ Γ' G' ε' hΓ hK hε
    exact .ifThenElse he0 he1 (ih₀ Γ' G' ε' hΓ hK hε) (ih₁ Γ' G' ε' hΓ hK hε)
  case covariant => intros; rename_i _ ih Γ' G' ε' hΓ hK hε; exact .covariant (ih Γ' G' ε' hΓ hK hε)
  case contravariant =>
    intros; rename_i _ ih Γ' G' ε' hΓ hK hε; exact .contravariant (ih Γ' G' ε' hΓ hK hε)
  case invariant =>
    intros; rename_i _ _ ih ih' Γ' G' ε' hΓ hK hε
    exact .invariant (ih Γ' G' ε' hΓ hK hε) (ih' Γ' G' ε' hΓ hK hε)


private theorem transportPolBlockL {D : BC.DeclCtx} {Δ : TyVarCtx} :
    (∀ {Γ : LftCtx} {G : Finset BC.Lifetime} {ε : Polarity} {Α : BC.LftSet} {τ τ' : BC.Value},
      SubtypeMixed D Δ Γ G ε Α τ τ' →
      ∀ (Γ' : LftCtx) (G' : Finset BC.Lifetime) (Α' : BC.LftSet) (ε' : Polarity),
        BC.Ctx.Le Γ.toLftCtx Γ'.toLftCtx →
        BC.Ctx.Le (Γ.toLftCtx.killSet G) (Γ'.toLftCtx.killSet G') →
        AlphaRetargetIn Γ'.toLftCtx Α Α' →
        Polarity.TransRelL G' ε ε' →
        SubtypeMixed D Δ Γ' G' ε' Α' τ τ') ∧
    (∀ {Γ : LftCtx} {G : Finset BC.Lifetime} {ε : Polarity} {Α : BC.LftSet} {inside : Bool} {τ : BC.Value},
      ForgettableMixed D Δ Γ G ε Α inside τ →
      ∀ (Γ' : LftCtx) (G' : Finset BC.Lifetime) (Α' : BC.LftSet) (ε' : Polarity),
        BC.Ctx.Le Γ.toLftCtx Γ'.toLftCtx →
        BC.Ctx.Le (Γ.toLftCtx.killSet G) (Γ'.toLftCtx.killSet G') →
        AlphaRetargetIn Γ'.toLftCtx Α Α' →
        Polarity.TransRelL G' ε ε' →
        ForgettableMixed D Δ Γ' G' ε' Α' inside τ) := by
  refine ⟨@SubtypeMixed.rec D Δ
    (motive_1 := fun Γ G ε Α τ τ' _ => ∀ (Γ' : LftCtx) (G' : Finset BC.Lifetime) (Α' : BC.LftSet) (ε' : Polarity),
      BC.Ctx.Le Γ.toLftCtx Γ'.toLftCtx →
      BC.Ctx.Le (Γ.toLftCtx.killSet G) (Γ'.toLftCtx.killSet G') →
      AlphaRetargetIn Γ'.toLftCtx Α Α' →
      Polarity.TransRelL G' ε ε' →
      SubtypeMixed D Δ Γ' G' ε' Α' τ τ')
    (motive_2 := fun Γ G ε p τ τ' _ => ∀ (Γ' : LftCtx) (G' : Finset BC.Lifetime) (ε' : Polarity),
      BC.Ctx.Le Γ.toLftCtx Γ'.toLftCtx →
      BC.Ctx.Le (Γ.toLftCtx.killSet G) (Γ'.toLftCtx.killSet G') →
      Polarity.TransRelL G' ε ε' →
      SubtypeMixedV D Δ Γ' G' ε' p τ τ')
    (motive_3 := fun Γ G ε Α inside τ _ =>
      ∀ (Γ' : LftCtx) (G' : Finset BC.Lifetime) (Α' : BC.LftSet) (ε' : Polarity),
      BC.Ctx.Le Γ.toLftCtx Γ'.toLftCtx →
      BC.Ctx.Le (Γ.toLftCtx.killSet G) (Γ'.toLftCtx.killSet G') →
      AlphaRetargetIn Γ'.toLftCtx Α Α' →
      Polarity.TransRelL G' ε ε' →
      ForgettableMixed D Δ Γ' G' ε' Α' inside τ)
    ?refl ?transRule ?literalValue ?mutBorrow ?shrBorrow ?mutLoan ?resBorrow
    ?resBorrowActivate ?resBorrowRight ?resLoan ?resLoanActivate ?resLoanDeadRight ?shrLoan
    ?shrLoanSubsumed ?box ?bot ?mutLoanDeadLeft ?shrLoanDeadLeft ?mutLoanRight ?mutLoanSame
    ?shrLoanRight ?tuple ?adt ?cons ?consAdt ?adtStruct ?fnPtr ?fnPtrPos ?fnPtrLink ?fnPtrNegKill ?fnPtrNegLocal ?symbolicElim ?symbolicSubtype
    ?ifThenElse ?covariant ?contravariant ?invariant
    ?fVar ?fBox ?fLit ?fShrBorrow ?fBot ?fFnPtr ?fTuple ?fMutLoan ?fShrLoan ?fMutBorrow
    ?fResBorrow ?fResLoan ?fAdt ?fCons ?fStruct ?fSymbolic ?fIfThenElse,
    @ForgettableMixed.rec D Δ
    (motive_1 := fun Γ G ε Α τ τ' _ => ∀ (Γ' : LftCtx) (G' : Finset BC.Lifetime) (Α' : BC.LftSet) (ε' : Polarity),
      BC.Ctx.Le Γ.toLftCtx Γ'.toLftCtx →
      BC.Ctx.Le (Γ.toLftCtx.killSet G) (Γ'.toLftCtx.killSet G') →
      AlphaRetargetIn Γ'.toLftCtx Α Α' →
      Polarity.TransRelL G' ε ε' →
      SubtypeMixed D Δ Γ' G' ε' Α' τ τ')
    (motive_2 := fun Γ G ε p τ τ' _ => ∀ (Γ' : LftCtx) (G' : Finset BC.Lifetime) (ε' : Polarity),
      BC.Ctx.Le Γ.toLftCtx Γ'.toLftCtx →
      BC.Ctx.Le (Γ.toLftCtx.killSet G) (Γ'.toLftCtx.killSet G') →
      Polarity.TransRelL G' ε ε' →
      SubtypeMixedV D Δ Γ' G' ε' p τ τ')
    (motive_3 := fun Γ G ε Α inside τ _ =>
      ∀ (Γ' : LftCtx) (G' : Finset BC.Lifetime) (Α' : BC.LftSet) (ε' : Polarity),
      BC.Ctx.Le Γ.toLftCtx Γ'.toLftCtx →
      BC.Ctx.Le (Γ.toLftCtx.killSet G) (Γ'.toLftCtx.killSet G') →
      AlphaRetargetIn Γ'.toLftCtx Α Α' →
      Polarity.TransRelL G' ε ε' →
      ForgettableMixed D Δ Γ' G' ε' Α' inside τ)
    ?refl ?transRule ?literalValue ?mutBorrow ?shrBorrow ?mutLoan ?resBorrow
    ?resBorrowActivate ?resBorrowRight ?resLoan ?resLoanActivate ?resLoanDeadRight ?shrLoan
    ?shrLoanSubsumed ?box ?bot ?mutLoanDeadLeft ?shrLoanDeadLeft ?mutLoanRight ?mutLoanSame
    ?shrLoanRight ?tuple ?adt ?cons ?consAdt ?adtStruct ?fnPtr ?fnPtrPos ?fnPtrLink ?fnPtrNegKill ?fnPtrNegLocal ?symbolicElim ?symbolicSubtype
    ?ifThenElse ?covariant ?contravariant ?invariant
    ?fVar ?fBox ?fLit ?fShrBorrow ?fBot ?fFnPtr ?fTuple ?fMutLoan ?fShrLoan ?fMutBorrow
    ?fResBorrow ?fResLoan ?fAdt ?fCons ?fStruct ?fSymbolic ?fIfThenElse⟩
  case refl => intros; rename_i heq _ _ _ _ _ _ _ _; exact .refl heq
  case transRule =>
    intros; rename_i ih₀ ih₁ Γ' G' Α' ε' hΓ hK hΑ hε
    exact .transRule (ih₀ Γ' G' Α' ε' hΓ hK hΑ hε) (ih₁ Γ' G' Α' ε' hΓ hK hΑ hε)
  case literalValue => intros; exact .literalValue (by assumption) (by assumption)
  case mutBorrow =>
    intros; rename_i α _ _ _ _ _ he0 he1 hle _ _ ihp ihc Γ' G' Α' ε' hΓ hK hΑ hε
    exact .mutBorrow he0 he1 (hΓ.lftLe hle) (ihp Γ' G' ∅ ε' hΓ hK (AlphaRetargetIn.empty _ _) hε)
      (ihc Γ' G' _ ε' hΓ hK (hΑ.filterLe hΓ α) hε)
  case shrBorrow =>
    intros; rename_i he0 he1 hle hs Γ' G' Α' ε' hΓ hK hΑ hε
    exact .shrBorrow he0 he1 (hΓ.lftLe hle) (sharedTransportPolL hs Γ' G' ε' hΓ hK hε)
  case mutLoan =>
    intros; rename_i he0 he1 hle _ ih Γ' G' Α' ε' hΓ hK hΑ hε
    exact .mutLoan he0 he1 (hΓ.lftLe hle) (ih Γ' G' Α' ε' hΓ hK hΑ hε)
  case resBorrow =>
    intros; rename_i β _ _ _ _ _ he0 he1 hα hβ _ _ ihp ihf Γ' G' Α' ε' hΓ hK hΑ hε
    exact .resBorrow he0 he1 (hΓ.lftLe hα) (hΓ.lftLe hβ)
      (ihp Γ' G' _ ε' hΓ hK (hΑ.filterLe hΓ β) hε)
      (ihf Γ' G' ∅ ε' hΓ hK (AlphaRetargetIn.empty _ _) hε)
  case resBorrowActivate =>
    intros; rename_i he0 he1 hd Γ' G' Α' ε' hΓ hK hΑ hε
    exact .resBorrowActivate he0 he1 (hΓ.lftDead hd)
  case resBorrowRight =>
    intros; rename_i he0 he1 _ _ _ _ _ _ _ _; exact .resBorrowRight he0 he1
  case resLoan =>
    intros; rename_i α _ _ _ _ _ _ _ _ _ he0 he1 hα hβ _ _ _ ihp ihc ihf Γ' G' Α' ε' hΓ hK hΑ hε
    exact .resLoan he0 he1 (hΓ.lftLe hα) (hΓ.lftLe hβ)
      (ihp Γ' G' ∅ ε' hΓ hK (AlphaRetargetIn.empty _ _) hε)
      (ihc Γ' G' _ ε' hΓ hK (hΑ.filterLe hΓ α) hε) (ihf Γ' G' Α' ε' hΓ hK hΑ hε)
  case resLoanActivate =>
    intros; rename_i he0 he1 hd hcf _ ihf Γ' G' Α' ε' hΓ hK hΑ hε
    exact .resLoanActivate he0 he1 (hΓ.lftDead hd) hcf
      (ihf Γ' G' ∅ ε' hΓ hK (AlphaRetargetIn.empty _ _) hε)
  case resLoanDeadRight =>
    intros; rename_i he0 he1 hd hpc hcf Γ' G' Α' ε' hΓ hK hΑ hε
    exact .resLoanDeadRight he0 he1 (hΓ.lftDead hd) hpc hcf
  case shrLoan =>
    intros; rename_i β _ _ he0 he1 hle _ ih Γ' G' Α' ε' hΓ hK hΑ hε
    exact .shrLoan he0 he1 (hΓ.lftLe hle) (ih Γ' G' _ ε' hΓ hK (hΑ.insert β) hε)
  case shrLoanSubsumed =>
    intros; rename_i he0 he1 hmem hle _ ih Γ' G' Α' ε' hΓ hK hΑ hε
    rcases hΑ _ hmem with hd | ⟨γ, hγ, hβγ⟩
    · exact .shrLoanDeadLeft he0 he1 (hd.leDead (hΓ.lftLe hle)) (ih Γ' G' Α' ε' hΓ hK hΑ hε)
    · exact .shrLoanSubsumed he0 he1 hγ (.trans (hΓ.lftLe hle) hβγ) (ih Γ' G' Α' ε' hΓ hK hΑ hε)
  case box =>
    intros; rename_i he0 he1 _ ih Γ' G' Α' ε' hΓ hK hΑ hε
    exact .box he0 he1 (ih Γ' G' Α' ε' hΓ hK hΑ hε)
  case bot =>
    intros; rename_i he0 he1 _ hc ihf Γ' G' Α' ε' hΓ hK hΑ hε
    exact .bot he0 he1 (ihf Γ' G' Α' ε' hΓ hK hΑ hε) hc
  case mutLoanDeadLeft =>
    intros; rename_i he0 he1 hd _ ih Γ' G' Α' ε' hΓ hK hΑ hε
    exact .mutLoanDeadLeft he0 he1 (hΓ.lftDead hd) (ih Γ' G' Α' ε' hΓ hK hΑ hε)
  case shrLoanDeadLeft =>
    intros; rename_i he0 he1 hd _ ih Γ' G' Α' ε' hΓ hK hΑ hε
    exact .shrLoanDeadLeft he0 he1 (hΓ.lftDead hd) (ih Γ' G' Α' ε' hΓ hK hΑ hε)
  case mutLoanRight =>
    intros; rename_i α _ _ he0 he1 _ _ ih ihf Γ' G' Α' ε' hΓ hK hΑ hε
    exact .mutLoanRight he0 he1
      (ih (Γ'.kill α) G' Α' ε' (hΓ.kill α) (hK.killSet_kill_both α)
        (hΑ.mono (BC.Ctx.Le.kill_self _ α)) hε)
      (ihf Γ' G' Α' ε' hΓ hK hΑ hε)
  case mutLoanSame =>
    intros; rename_i he0 he1 _ ih Γ' G' Α' ε' hΓ hK hΑ hε
    exact .mutLoanSame he0 he1 (ih Γ' G' Α' ε' hΓ hK hΑ hε)
  case shrLoanRight =>
    intros; rename_i α _ _ he0 he1 _ ih Γ' G' Α' ε' hΓ hK hΑ hε
    exact .shrLoanRight he0 he1 (ih Γ' G' _ ε' hΓ hK (hΑ.insert α) hε)
  case tuple =>
    intros; rename_i he0 he1 hlen _ ih Γ' G' Α' ε' hΓ hK hΑ hε
    exact .tuple he0 he1 hlen (fun i hi => ih i hi Γ' G' Α' ε' hΓ hK hΑ hε)
  case adt =>
    intros; rename_i he0 he1 hd hlenα hlenτ hlft _ hbc ih Γ' G' Α' ε' hΓ hK hΑ hε
    exact .adt he0 he1 hd hlenα hlenτ (fun i hi => LftComp.mono hΓ (hlft i hi))
      (fun j hj => ih j hj Γ' G' ε' hΓ hK hε)
      (fun j hj hne hg => (hbc j hj (fun h => hne (by subst h; exact hε)) hg).mono hΓ)
  case cons =>
    intros; rename_i he0 he1 hlenτ hargs hlenυ _ ih Γ' G' Α' ε' hΓ hK hΑ hε
    exact .cons he0 he1 hlenτ hargs hlenυ (fun k hk => ih k hk Γ' G' Α' ε' hΓ hK hΑ hε)
  case consAdt =>
    intros; rename_i he0 he1 hd hlenα hlenτ hargs hn hfields hlenυ _ ih Γ' G' Α' ε' hΓ hK hΑ hε
    exact .consAdt he0 he1 hd hlenα hlenτ hargs hn hfields hlenυ
      (fun k hk => ih k hk Γ' G' Α' ε' hΓ hK hΑ hε)
  case adtStruct =>
    intros; rename_i he0 he1 hd hlenα hone hlenτ hargs hfields hlenυ _ ih Γ' G' Α' ε' hΓ hK hΑ hε
    exact .adtStruct he0 he1 hd hlenα hone hlenτ hargs hfields hlenυ
      (fun k hk => ih k hk Γ' G' Α' ε' hΓ hK hΑ hε)
  case fnPtr =>
    intros; rename_i hεc he0 he1 hfn Γ' G' Α' ε' hΓ hK hΑ hε
    subst hεc
    have hε' : ε' = .circ := hε
    subst hε'
    exact .fnPtr rfl he0 he1 ((BC.Subtype.mono hK hfn).retarget_alpha
      (hΑ.mono (BC.Ctx.Le.flat Γ'.toLftCtx G')))
  case fnPtrPos =>
    intros; rename_i hεm he0 he1 hlen hfr hC' hΓo hC hsat _ _ ihargs ihret Γ' G' Α' ε' hΓ hK hΑ hε
    subst hΓo
    obtain ⟨Γb', hεm', hp, hG⟩ := Polarity.TransRelL.of_posOrPm hεm hε
    obtain ⟨hfr', -, -, -, hext, hKext, hsat'⟩ := fnPos_transport hΓ hK (hG ▸ Finset.empty_subset _) hfr.dropBase hsat
    have hfr'' := hfr'.addBase (fun β hβ hm => hfr.not_mem_base β hβ (hp hm))
    refine .fnPtrPos hεm' he0 he1 hlen hfr'' hC' rfl hC hsat' ?_ ?_
    · exact fun k hk =>
        ihargs k hk _ G' ∅ (.neg Γb') hext hKext (AlphaRetargetIn.empty _ _) ⟨Γb', rfl, hp, hG⟩
    · exact ihret _ G' ∅ (.pos Γb') hext hKext (AlphaRetargetIn.empty _ _) ⟨Γb', rfl, hp, hG⟩
  case fnPtrLink =>
    intros; rename_i he0 he1 _ ih Γ' G' Α' ε' hΓ hK hΑ hε
    obtain ⟨Γb', rfl, hp, hG⟩ := hε
    exact .fnPtrLink he0 he1 (ih Γ' G' Α' (.neg Γb') hΓ hK hΑ ⟨Γb', rfl, hp, hG⟩)
  case fnPtrNegKill =>
    intros; rename_i he0 he1 hfn _ _ Γ' G' Α' ε' hΓ hK hΑ hε
    obtain ⟨Γb', hε', -, hG⟩ := hε
    subst hε'
    subst hG
    rw [killSet_empty_bc] at hK
    exact .fnPtrNegLocal he0 he1 ((BC.Subtype.mono hK hfn).retarget_alpha hΑ)
  case fnPtrNegLocal =>
    intros; rename_i he0 he1 hfn Γ' G' Α' ε' hΓ hK hΑ hε
    obtain ⟨Γb', hε', -, -⟩ := hε
    subst hε'
    exact .fnPtrNegLocal he0 he1 ((BC.Subtype.mono hΓ hfn).retarget_alpha hΑ)
  case symbolicElim => intros; exact .symbolicElim (by assumption) (by assumption)
  case symbolicSubtype =>
    intros; rename_i he0 he1 _ ih Γ' G' Α' ε' hΓ hK hΑ hε
    exact .symbolicSubtype he0 he1 (ih Γ' G' Α' ε' hΓ hK hΑ hε)
  case ifThenElse =>
    intros; rename_i he0 he1 _ _ ih₀ ih₁ Γ' G' Α' ε' hΓ hK hΑ hε
    exact .ifThenElse he0 he1 (ih₀ Γ' G' Α' ε' hΓ hK hΑ hε) (ih₁ Γ' G' Α' ε' hΓ hK hΑ hε)
  case covariant =>
    intros; rename_i _ ih Γ' G' ε' hΓ hK hε
    exact .covariant (ih Γ' G' ∅ ε' hΓ hK (AlphaRetargetIn.empty _ _) hε)
  case contravariant =>
    intros; rename_i _ ih Γ' G' ε' hΓ hK hε
    exact .contravariant (ih Γ' G' ∅ ε' hΓ hK (AlphaRetargetIn.empty _ _) hε)
  case invariant =>
    intros; rename_i _ _ ih ih' Γ' G' ε' hΓ hK hε
    exact .invariant (ih Γ' G' ∅ ε' hΓ hK (AlphaRetargetIn.empty _ _) hε)
      (ih' Γ' G' ∅ ε' hΓ hK (AlphaRetargetIn.empty _ _) hε)
  case fVar => intros; rename_i hv hc _ _ _ _ _ _ _ _; exact .var hv hc
  case fBox =>
    intros; rename_i hv _ ih Γ' G' Α' ε' hΓ hK hΑ hε
    exact .box hv (ih Γ' G' Α' ε' hΓ hK hΑ hε)
  case fLit => intros; rename_i hv _ _ _ _ _ _ _ _; exact .lit hv
  case fShrBorrow => intros; rename_i hv _ _ _ _ _ _ _ _; exact .shrBorrow hv
  case fBot => intros; rename_i hv _ _ _ _ _ _ _ _; exact .bot hv
  case fFnPtr => intros; rename_i hv _ _ _ _ _ _ _ _; exact .fnPtr hv
  case fTuple =>
    intros; rename_i hv _ ih Γ' G' Α' ε' hΓ hK hΑ hε
    exact .tuple hv (fun i hi => ih i hi Γ' G' Α' ε' hΓ hK hΑ hε)
  case fMutLoan =>
    intros; rename_i hv _ hallow ih Γ' G' Α' ε' hΓ hK hΑ hε
    exact .mutLoan hv (ih Γ' G' Α' ε' hΓ hK hΑ hε) (hallow.imp_right hΓ.lftDead)
  case fShrLoan =>
    intros; rename_i hv _ hallow ih Γ' G' Α' ε' hΓ hK hΑ hε
    refine .shrLoan hv (ih Γ' G' Α' ε' hΓ hK hΑ hε) ?_
    rcases hallow with hins | hdead | ⟨γ, hγ, hle⟩
    · exact Or.inl hins
    · exact Or.inr (Or.inl (hΓ.lftDead hdead))
    · rcases hΑ γ hγ with hd | ⟨δ, hδ, hle'⟩
      · exact Or.inr (Or.inl (hd.leDead (hΓ.lftLe hle)))
      · exact Or.inr (Or.inr ⟨δ, hδ, .trans (hΓ.lftLe hle) hle'⟩)
  case fMutBorrow =>
    intros; rename_i β _ _ hv _ _ ihs ihc Γ' G' Α' ε' hΓ hK hΑ hε
    exact .mutBorrow hv
      (ihs (Γ'.kill β) G' ∅ ε' (hΓ.kill β) (hK.killSet_kill_both β) (AlphaRetargetIn.empty _ _)
        hε)
      (ihc Γ' G' ∅ ε' hΓ hK (AlphaRetargetIn.empty _ _) hε)
  case fResBorrow =>
    intros; rename_i hv _ ih Γ' G' Α' ε' hΓ hK hΑ hε
    exact .resBorrow hv (ih Γ' G' Α' ε' hΓ hK hΑ hε)
  case fResLoan =>
    intros; rename_i hv _ _ ihc ihf Γ' G' Α' ε' hΓ hK hΑ hε
    exact .resLoan hv (ihc Γ' G' Α' ε' hΓ hK hΑ hε) (ihf Γ' G' Α' ε' hΓ hK hΑ hε)
  case fAdt =>
    intros; rename_i hv hd hlenα hlenτ hlft _ hbc ih Γ' G' Α' ε' hΓ hK hΑ hε
    exact .adt hv hd hlenα hlenτ (hlft.mono hΓ)
      (fun j hj hf => ih j hj hf Γ' G' ∅ ε' hΓ hK (AlphaRetargetIn.empty _ _) hε)
      (fun j hj hne hf hg => (hbc j hj (fun h => hne (by subst h; exact hε)) hf hg).mono hΓ)
  case fCons =>
    intros; rename_i hv hd hlenτ hn hlenυ _ ih Γ' G' Α' ε' hΓ hK hΑ hε
    exact .cons hv hd hlenτ hn hlenυ (fun k hk => ih k hk Γ' G' Α' ε' hΓ hK hΑ hε)
  case fStruct =>
    intros; rename_i hv hd hlenα hlenτ hone hτf _ ih Γ' G' Α' ε' hΓ hK hΑ hε
    exact .struct hv hd hlenα hlenτ hone hτf (fun k hk => ih k hk Γ' G' Α' ε' hΓ hK hΑ hε)
  case fSymbolic => intros; rename_i hv _ _ _ _ _ _ _ _; exact .symbolic hv
  case fIfThenElse =>
    intros; rename_i hv _ _ ih₀ ih₁ Γ' G' Α' ε' hΓ hK hΑ hε
    exact .ifThenElse hv (ih₀ Γ' G' Α' ε' hΓ hK hΑ hε) (ih₁ Γ' G' Α' ε' hΓ hK hΑ hε)


/-- **Transport of `⊢_G^ε ≤&` at every polarity.** -/
theorem SharedSubtypeMixed.transport_polL {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ Γ' : LftCtx}
    {G G' : Finset BC.Lifetime} {ε ε' : Polarity} {τ τ' : BC.Value}
    (h : SharedSubtypeMixed D Δ Γ G ε τ τ') (hΓ : BC.Ctx.Le Γ.toLftCtx Γ'.toLftCtx)
    (hK : BC.Ctx.Le (Γ.toLftCtx.killSet G) (Γ'.toLftCtx.killSet G'))
    (hε : Polarity.TransRelL G' ε ε') :
    SharedSubtypeMixed D Δ Γ' G' ε' τ τ' :=
  sharedTransportPolL h Γ' G' ε' hΓ hK hε

/-- **Transport of `⊢_G^ε ≤` to `G′ = ∅`, `-Neg-Kill` leaves read locally**, with a retargeting of the enclosing
    shared-loan set. -/
theorem SubtypeMixed.transport_polL {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ Γ' : LftCtx}
    {G G' : Finset BC.Lifetime} {ε ε' : Polarity} {Α Α' : BC.LftSet} {τ τ' : BC.Value}
    (h : SubtypeMixed D Δ Γ G ε Α τ τ') (hΓ : BC.Ctx.Le Γ.toLftCtx Γ'.toLftCtx)
    (hK : BC.Ctx.Le (Γ.toLftCtx.killSet G) (Γ'.toLftCtx.killSet G'))
    (hΑ : AlphaRetargetIn Γ'.toLftCtx Α Α')
    (hε : Polarity.TransRelL G' ε ε') :
    SubtypeMixed D Δ Γ' G' ε' Α' τ τ' :=
  transportPolBlockL.1 h Γ' G' Α' ε' hΓ hK hΑ hε

/-- **Transport of `⊢_G^{ε,inside} ≤ ⊥` to `G′ = ∅`, `-Neg-Kill` leaves read locally.** -/
theorem ForgettableMixed.transport_polL {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ Γ' : LftCtx}
    {G G' : Finset BC.Lifetime} {ε ε' : Polarity} {Α Α' : BC.LftSet} {inside : Bool}
    {τ : BC.Value} (h : ForgettableMixed D Δ Γ G ε Α inside τ)
    (hΓ : BC.Ctx.Le Γ.toLftCtx Γ'.toLftCtx)
    (hK : BC.Ctx.Le (Γ.toLftCtx.killSet G) (Γ'.toLftCtx.killSet G'))
    (hΑ : AlphaRetargetIn Γ'.toLftCtx Α Α')
    (hε : Polarity.TransRelL G' ε ε') :
    ForgettableMixed D Δ Γ' G' ε' Α' inside τ :=
  transportPolBlockL.2 h Γ' G' Α' ε' hΓ hK hΑ hε

end BorrowCheck.LLBCA

end
