/-
  BorrowCheck.LLBCA.Proofs.Ghost.MixedTransportGrow — transport of the mixed judgements at every
  polarity when the set of ghosts may grow (B18, the pre-call ghost of a pointer call).

  `SubtypeMixed.transport_pol` (`MixedTransportPol.lean`) asks `G′ ⊆ G` at `+Γ_b`/`±Γ_b`, only to
  keep the binders opened by `-FnPtr-Pos` fresh for `G′`. These binders are also fresh for the
  lifetimes of the protection context `Γ_b`, so it is enough that the new ghosts are lifetimes
  of `Γ_b`: `Polarity.TransRelG` replaces `G′ ⊆ G` by `G′ ⊆ G ∪ lifetimes(Γ_b)`. The rest of the
  transport (`ProtT`, `AnchorT`, the weakenings of the reading context and of `kill(Γ, G)`) is
  unchanged; the proofs are those of `MixedTransportPol.lean`.
-/
module

public import BorrowCheck.LLBCA.Proofs.Ghost.MixedTransportPol

@[expose] public section

namespace BorrowCheck.LLBCA

open BorrowCheck.BC (LftDead LftLe LftLive LftComp)

open Classical

/-- The transport of a polarity when the ghosts may grow (proof-only): as `Polarity.TransRel`,
    with `G′ ⊆ G` at `+Γ_b`/`±Γ_b` weakened to `G′ ⊆ G ∪ lifetimes(Γ_b)`. -/
def Polarity.TransRelG (G G' : Finset BC.Lifetime) : Polarity → Polarity → Prop
  | .circ, ε' => ε' = .circ
  | .pos Γ_b, ε' => ∃ Γ_b' : LftCtx, ε' = .pos Γ_b' ∧ ProtT Γ_b Γ_b' G G' ∧
      G' ⊆ G ∪ Γ_b.toLftCtx.lifetimes ∧ AnchorT Γ_b Γ_b'
  | .pm Γ_b, ε' => ∃ Γ_b' : LftCtx, ε' = .pm Γ_b' ∧ ProtT Γ_b Γ_b' G G' ∧
      G' ⊆ G ∪ Γ_b.toLftCtx.lifetimes ∧ AnchorT Γ_b Γ_b'
  | .neg Γ_b, ε' => ∃ Γ_b' : LftCtx, ε' = .neg Γ_b' ∧ ProtT Γ_b Γ_b' G G' ∧
      AnchorT Γ_b Γ_b'

theorem Polarity.TransRelG.of_posOrPm {G G' : Finset BC.Lifetime} {Γ_b : LftCtx}
    {ε ε' : Polarity} (hεm : ε ∈ ({.pos Γ_b, .pm Γ_b} : Set Polarity))
    (h : Polarity.TransRelG G G' ε ε') :
    ∃ Γ_b' : LftCtx, ε' ∈ ({.pos Γ_b', .pm Γ_b'} : Set Polarity) ∧
      ProtT Γ_b Γ_b' G G' ∧ G' ⊆ G ∪ Γ_b.toLftCtx.lifetimes ∧ AnchorT Γ_b Γ_b' := by
  rcases hεm with hε | hε
  · subst hε
    obtain ⟨Γ_b', rfl, hp, hG, ha⟩ := h
    exact ⟨Γ_b', Or.inl rfl, hp, hG, ha⟩
  · have hε' : ε = .pm Γ_b := hε
    subst hε'
    obtain ⟨Γ_b', rfl, hp, hG, ha⟩ := h
    exact ⟨Γ_b', Or.inr rfl, hp, hG, ha⟩

/-- `fnPos_transport` with the binders fresh for the target ghosts `G′` instead of `G′ ⊆ G`. -/
theorem fnPos_transportG {Γ Γ' : LftCtx} {G G' X Y : Finset BC.Lifetime} {n : Nat}
    {βs : List BC.Lifetime} {Co Cs : List BC.LftOptConstraint}
    (hΓ : BC.Ctx.Le Γ.toLftCtx Γ'.toLftCtx)
    (hK : BC.Ctx.Le (Γ.toLftCtx.killSet G) (Γ'.toLftCtx.killSet G'))
    (hfr : BC.Fresh n βs (Γ.lifetimes ∪ G ∪ X ∪ Y)) (hβG' : ∀ β ∈ βs, β ∉ G')
    (hsat : (Γ.liftExtend βs Co).toLftCtx.SatisfiesList Cs) :
    BC.Fresh n βs (Γ'.lifetimes ∪ G' ∪ X ∪ Y) ∧
      BC.Ctx.Le (Γ.liftExtend βs Co).toLftCtx (Γ'.liftExtend βs Co).toLftCtx ∧
      BC.Ctx.Le ((Γ.liftExtend βs Co).toLftCtx.killSet G)
        ((Γ'.liftExtend βs Co).toLftCtx.killSet G') ∧
      (Γ'.liftExtend βs Co).toLftCtx.SatisfiesList Cs := by
  obtain ⟨hβΓ, hβG⟩ := BC.Fresh.not_live_not_mem hfr
  have hliveΓ : ∀ x, x ∈ Γ'.live → x ∈ Γ.live := fun x hx => by
    by_contra hn
    exact (hΓ.2 x hn).not_live hx
  have hlt : Γ'.toLftCtx.lifetimes ⊆ Γ.toLftCtx.lifetimes := fun x hx => by
    rw [BC.LftCtx.mem_lifetimes_iff_live] at hx ⊢
    exact hliveΓ x hx
  have hfr' : BC.Fresh n βs (Γ'.lifetimes ∪ G' ∪ X ∪ Y) := by
    refine BC.Fresh.of_forall hfr.1 hfr.2.1 (fun β hβ hm => ?_)
    have h0 := hfr.not_mem hβ
    simp only [Finset.mem_union, not_or] at hm h0
    rcases hm with ((hm | hm) | hm) | hm
    · exact h0.1.1.1 (hlt hm)
    · exact hβG' β hβ hm
    · exact h0.1.2 hm
    · exact h0.2 hm
  have hext := hΓ.extend hβΓ Co
  exact ⟨hfr', hext, killSet_extend_le Co hK hβΓ hβG, fun c hc => hext.lftLe (hsat c hc)⟩

/-- **Transport of `⊢_G^ε ≤&` at every polarity** (`transport_pol`, shared part). -/
private theorem sharedTransportPolG {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx}
    {G : Finset BC.Lifetime} {ε : Polarity} {τ τ' : BC.Value}
    (h : SharedSubtypeMixed D Δ Γ G ε τ τ') (Γ' : LftCtx) (G' : Finset BC.Lifetime) (ε' : Polarity)
    (hΓ : BC.Ctx.Le Γ.toLftCtx Γ'.toLftCtx)
    (hK : BC.Ctx.Le (Γ.toLftCtx.killSet G) (Γ'.toLftCtx.killSet G'))
    (hε : Polarity.TransRelG G G' ε ε') :
    SharedSubtypeMixed D Δ Γ' G' ε' τ τ' := by
  refine @SharedSubtypeMixed.rec D Δ
    (motive_1 := fun Γ G ε τ τ' _ => ∀ (Γ' : LftCtx) (G' : Finset BC.Lifetime) (ε' : Polarity),
      BC.Ctx.Le Γ.toLftCtx Γ'.toLftCtx →
      BC.Ctx.Le (Γ.toLftCtx.killSet G) (Γ'.toLftCtx.killSet G') →
      Polarity.TransRelG G G' ε ε' →
      SharedSubtypeMixed D Δ Γ' G' ε' τ τ')
    (motive_2 := fun Γ G ε p τ τ' _ => ∀ (Γ' : LftCtx) (G' : Finset BC.Lifetime) (ε' : Polarity),
      BC.Ctx.Le Γ.toLftCtx Γ'.toLftCtx →
      BC.Ctx.Le (Γ.toLftCtx.killSet G) (Γ'.toLftCtx.killSet G') →
      Polarity.TransRelG G G' ε ε' →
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
    obtain ⟨Γb', hεm', hp, hG, ha⟩ := Polarity.TransRelG.of_posOrPm hεm hε
    obtain ⟨hfr', hext, hKext, hsat'⟩ := fnPos_transportG hΓ hK hfr.dropBase
      (fun β hβ hm => (Finset.mem_union.mp (hG hm)).elim
        (fun hm => hfr.not_mem hβ (by simp only [Finset.mem_union]; tauto))
        (fun hm => hfr.not_mem_base β hβ hm)) hsat
    have hfr'' := hfr'.addBase (fun β hβ hm => hfr.not_mem_base β hβ (hp.lifetimes_sub hm))
    refine .fnPtrPos hεm' he0 he1 hlen hfr'' hC' rfl hC hsat' ?_ ?_
    · exact fun k hk => ihargs k hk _ G' (.neg Γb') hext hKext ⟨Γb', rfl, hp, ha⟩
    · exact ihret _ G' (.pos Γb') hext hKext ⟨Γb', rfl, hp, hG, ha⟩
  case fnPtrLink =>
    intros; rename_i he0 he1 _ ih Γ' G' ε' hΓ hK hε
    obtain ⟨Γb', rfl, hp, -, ha⟩ := hε
    exact .fnPtrLink he0 he1 (ih Γ' G' (.neg Γb') hΓ hK ⟨Γb', rfl, hp, ha⟩)
  case fnPtrNegKill =>
    intros; rename_i he0 he1 hfn hpure hprot Γ' G' ε' hΓ hK hε
    obtain ⟨Γb', hε', hp, ha⟩ := hε
    subst hε'
    exact .fnPtrNegKill he0 he1 (BC.SharedSubtype.mono hK hfn) hpure (hprot.transport hΓ hK hp ha)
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


private theorem transportPolBlockG {D : BC.DeclCtx} {Δ : TyVarCtx} :
    (∀ {Γ : LftCtx} {G : Finset BC.Lifetime} {ε : Polarity} {Α : BC.LftSet} {τ τ' : BC.Value},
      SubtypeMixed D Δ Γ G ε Α τ τ' →
      ∀ (Γ' : LftCtx) (G' : Finset BC.Lifetime) (Α' : BC.LftSet) (ε' : Polarity),
        BC.Ctx.Le Γ.toLftCtx Γ'.toLftCtx →
        BC.Ctx.Le (Γ.toLftCtx.killSet G) (Γ'.toLftCtx.killSet G') →
        AlphaRetargetIn Γ'.toLftCtx Α Α' →
        Polarity.TransRelG G G' ε ε' →
        SubtypeMixed D Δ Γ' G' ε' Α' τ τ') ∧
    (∀ {Γ : LftCtx} {G : Finset BC.Lifetime} {ε : Polarity} {Α : BC.LftSet} {inside : Bool} {τ : BC.Value},
      ForgettableMixed D Δ Γ G ε Α inside τ →
      ∀ (Γ' : LftCtx) (G' : Finset BC.Lifetime) (Α' : BC.LftSet) (ε' : Polarity),
        BC.Ctx.Le Γ.toLftCtx Γ'.toLftCtx →
        BC.Ctx.Le (Γ.toLftCtx.killSet G) (Γ'.toLftCtx.killSet G') →
        AlphaRetargetIn Γ'.toLftCtx Α Α' →
        Polarity.TransRelG G G' ε ε' →
        ForgettableMixed D Δ Γ' G' ε' Α' inside τ) := by
  refine ⟨@SubtypeMixed.rec D Δ
    (motive_1 := fun Γ G ε Α τ τ' _ => ∀ (Γ' : LftCtx) (G' : Finset BC.Lifetime) (Α' : BC.LftSet) (ε' : Polarity),
      BC.Ctx.Le Γ.toLftCtx Γ'.toLftCtx →
      BC.Ctx.Le (Γ.toLftCtx.killSet G) (Γ'.toLftCtx.killSet G') →
      AlphaRetargetIn Γ'.toLftCtx Α Α' →
      Polarity.TransRelG G G' ε ε' →
      SubtypeMixed D Δ Γ' G' ε' Α' τ τ')
    (motive_2 := fun Γ G ε p τ τ' _ => ∀ (Γ' : LftCtx) (G' : Finset BC.Lifetime) (ε' : Polarity),
      BC.Ctx.Le Γ.toLftCtx Γ'.toLftCtx →
      BC.Ctx.Le (Γ.toLftCtx.killSet G) (Γ'.toLftCtx.killSet G') →
      Polarity.TransRelG G G' ε ε' →
      SubtypeMixedV D Δ Γ' G' ε' p τ τ')
    (motive_3 := fun Γ G ε Α inside τ _ =>
      ∀ (Γ' : LftCtx) (G' : Finset BC.Lifetime) (Α' : BC.LftSet) (ε' : Polarity),
      BC.Ctx.Le Γ.toLftCtx Γ'.toLftCtx →
      BC.Ctx.Le (Γ.toLftCtx.killSet G) (Γ'.toLftCtx.killSet G') →
      AlphaRetargetIn Γ'.toLftCtx Α Α' →
      Polarity.TransRelG G G' ε ε' →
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
      Polarity.TransRelG G G' ε ε' →
      SubtypeMixed D Δ Γ' G' ε' Α' τ τ')
    (motive_2 := fun Γ G ε p τ τ' _ => ∀ (Γ' : LftCtx) (G' : Finset BC.Lifetime) (ε' : Polarity),
      BC.Ctx.Le Γ.toLftCtx Γ'.toLftCtx →
      BC.Ctx.Le (Γ.toLftCtx.killSet G) (Γ'.toLftCtx.killSet G') →
      Polarity.TransRelG G G' ε ε' →
      SubtypeMixedV D Δ Γ' G' ε' p τ τ')
    (motive_3 := fun Γ G ε Α inside τ _ =>
      ∀ (Γ' : LftCtx) (G' : Finset BC.Lifetime) (Α' : BC.LftSet) (ε' : Polarity),
      BC.Ctx.Le Γ.toLftCtx Γ'.toLftCtx →
      BC.Ctx.Le (Γ.toLftCtx.killSet G) (Γ'.toLftCtx.killSet G') →
      AlphaRetargetIn Γ'.toLftCtx Α Α' →
      Polarity.TransRelG G G' ε ε' →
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
    exact .shrBorrow he0 he1 (hΓ.lftLe hle) (sharedTransportPolG hs Γ' G' ε' hΓ hK hε)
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
    obtain ⟨Γb', hεm', hp, hG, ha⟩ := Polarity.TransRelG.of_posOrPm hεm hε
    obtain ⟨hfr', hext, hKext, hsat'⟩ := fnPos_transportG hΓ hK hfr.dropBase
      (fun β hβ hm => (Finset.mem_union.mp (hG hm)).elim
        (fun hm => hfr.not_mem hβ (by simp only [Finset.mem_union]; tauto))
        (fun hm => hfr.not_mem_base β hβ hm)) hsat
    have hfr'' := hfr'.addBase (fun β hβ hm => hfr.not_mem_base β hβ (hp.lifetimes_sub hm))
    refine .fnPtrPos hεm' he0 he1 hlen hfr'' hC' rfl hC hsat' ?_ ?_
    · exact fun k hk =>
        ihargs k hk _ G' ∅ (.neg Γb') hext hKext (AlphaRetargetIn.empty _ _) ⟨Γb', rfl, hp, ha⟩
    · exact ihret _ G' ∅ (.pos Γb') hext hKext (AlphaRetargetIn.empty _ _) ⟨Γb', rfl, hp, hG, ha⟩
  case fnPtrLink =>
    intros; rename_i he0 he1 _ ih Γ' G' Α' ε' hΓ hK hΑ hε
    obtain ⟨Γb', rfl, hp, -, ha⟩ := hε
    exact .fnPtrLink he0 he1 (ih Γ' G' Α' (.neg Γb') hΓ hK hΑ ⟨Γb', rfl, hp, ha⟩)
  case fnPtrNegKill =>
    intros; rename_i he0 he1 hfn hpure hprot Γ' G' Α' ε' hΓ hK hΑ hε
    obtain ⟨Γb', hε', hp, ha⟩ := hε
    subst hε'
    exact .fnPtrNegKill he0 he1 ((BC.Subtype.mono hK hfn).retarget_alpha
      (hΑ.mono (BC.Ctx.Le.flat Γ'.toLftCtx G'))) hpure (hprot.transport hΓ hK hp ha)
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
theorem SharedSubtypeMixed.transport_polG {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ Γ' : LftCtx}
    {G G' : Finset BC.Lifetime} {ε ε' : Polarity} {τ τ' : BC.Value}
    (h : SharedSubtypeMixed D Δ Γ G ε τ τ') (hΓ : BC.Ctx.Le Γ.toLftCtx Γ'.toLftCtx)
    (hK : BC.Ctx.Le (Γ.toLftCtx.killSet G) (Γ'.toLftCtx.killSet G'))
    (hε : Polarity.TransRelG G G' ε ε') :
    SharedSubtypeMixed D Δ Γ' G' ε' τ τ' :=
  sharedTransportPolG h Γ' G' ε' hΓ hK hε

/-- **Transport of `⊢_G^ε ≤` at every polarity**, with a retargeting of the enclosing
    shared-loan set. -/
theorem SubtypeMixed.transport_polG {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ Γ' : LftCtx}
    {G G' : Finset BC.Lifetime} {ε ε' : Polarity} {Α Α' : BC.LftSet} {τ τ' : BC.Value}
    (h : SubtypeMixed D Δ Γ G ε Α τ τ') (hΓ : BC.Ctx.Le Γ.toLftCtx Γ'.toLftCtx)
    (hK : BC.Ctx.Le (Γ.toLftCtx.killSet G) (Γ'.toLftCtx.killSet G'))
    (hΑ : AlphaRetargetIn Γ'.toLftCtx Α Α')
    (hε : Polarity.TransRelG G G' ε ε') :
    SubtypeMixed D Δ Γ' G' ε' Α' τ τ' :=
  transportPolBlockG.1 h Γ' G' Α' ε' hΓ hK hΑ hε

/-- **Transport of `⊢_G^{ε,inside} ≤ ⊥` at every polarity.** -/
theorem ForgettableMixed.transport_polG {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ Γ' : LftCtx}
    {G G' : Finset BC.Lifetime} {ε ε' : Polarity} {Α Α' : BC.LftSet} {inside : Bool}
    {τ : BC.Value} (h : ForgettableMixed D Δ Γ G ε Α inside τ)
    (hΓ : BC.Ctx.Le Γ.toLftCtx Γ'.toLftCtx)
    (hK : BC.Ctx.Le (Γ.toLftCtx.killSet G) (Γ'.toLftCtx.killSet G'))
    (hΑ : AlphaRetargetIn Γ'.toLftCtx Α Α')
    (hε : Polarity.TransRelG G G' ε ε') :
    ForgettableMixed D Δ Γ' G' ε' Α' inside τ :=
  transportPolBlockG.2 h Γ' G' Α' ε' hΓ hK hΑ hε

end BorrowCheck.LLBCA

end
