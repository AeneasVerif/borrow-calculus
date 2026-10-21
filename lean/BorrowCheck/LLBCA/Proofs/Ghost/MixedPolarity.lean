module

public import BorrowCheck.LLBCA.Proofs.Ghost.Protected
public import BorrowCheck.LLBCA.Proofs.Ghost.MixedMeta
public import BorrowCheck.LLBCA.Proofs.Ghost.MixedTransportPol
public import BorrowCheck.LLBCA.Proofs.Ghost.MixedAddLiveBlock
public import BorrowCheck.LLBCA.Proofs.Ghost.MixedFreshLft
public import BorrowCheck.BC.Proofs.FnPtrOpen
public import BorrowCheck.BC.Proofs.Ghost.DeadRename
public import BorrowCheck.BC.Proofs.Ghost.GhostCtx

@[expose] public section

/-!
# Mixed judgements at a polarity other than `∘` (design PN)

The facts of `reports/pn-spec.md` § 2.5 (P-kill) and the transport of the links read at `±`
(§ 4.2) used by the proof layer.
-/

namespace BorrowCheck.LLBCA

open BorrowCheck.BC (LftDead LftLe)

/-- Killing lifetimes does not add lifetimes to a context. -/
theorem _root_.BorrowCheck.BC.LftCtx.lifetimes_killSet_subset (Γ : BC.LftCtx)
    (G : Finset BC.Lifetime) : (Γ.killSet G).lifetimes ⊆ Γ.lifetimes := by
  intro x hx
  simp only [BC.LftCtx.lifetimes, BC.LftConstraint.lifetimes, BC.LftCtx.killSet,
    Finset.mem_union, Finset.mem_filter, Finset.mem_image] at hx ⊢
  rcases hx with (h | h) | (⟨c, hc, rfl⟩ | ⟨c, hc, rfl⟩)
  · exact Or.inl (Or.inl h.1)
  · exact Or.inl (Or.inr h.1)
  · exact Or.inr (Or.inl ⟨c, hc.1, rfl⟩)
  · exact Or.inr (Or.inr ⟨c, hc.1, rfl⟩)

/-- The freshness of `-FnPtr-Pos` gives BC's freshness in `kill(Γ, G)`. -/
theorem _root_.BorrowCheck.BC.Fresh.killSet {n : Nat} {βs : List BC.Lifetime}
    {Γ : BC.LftCtx} {G X Y : Finset BC.Lifetime} (h : BC.Fresh n βs (Γ.lifetimes ∪ G ∪ X ∪ Y)) :
    BC.Fresh n βs ((Γ.killSet G).lifetimes ∪ X ∪ Y) := by
  refine ⟨h.1, h.2.1, Finset.subset_empty.mp ?_⟩
  rw [← h.2.2]
  refine Finset.inter_subset_inter_left ?_
  intro x hx
  simp only [Finset.mem_union] at hx ⊢
  rcases hx with (hx | hx) | hx
  · exact Or.inl (Or.inl (Or.inl (BC.LftCtx.lifetimes_killSet_subset Γ G hx)))
  · exact Or.inl (Or.inr hx)
  · exact Or.inr hx

/-- **P-kill** for the mixed shared subtyping (spec § 2.5): a derivation at any polarity
    gives one at `∘`. -/
theorem SharedSubtypeMixed.pkill {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx}
    {G : Finset BC.Lifetime} {ε : Polarity} {τ τ' : BC.Value}
    (h : SharedSubtypeMixed D Δ Γ G ε τ τ') : SharedSubtypeMixed D Δ Γ G .circ τ τ' := by
  refine @SharedSubtypeMixed.rec D Δ
    (motive_1 := fun Γ G _ τ τ' _ => SharedSubtypeMixed D Δ Γ G .circ τ τ')
    (motive_2 := fun Γ G _ p τ τ' _ => SharedSubtypeMixedV D Δ Γ G .circ p τ τ')
    ?refl ?transRule ?literalValue ?mutBorrow ?shrBorrow ?mutLoan ?shrLoan ?resBorrow
    ?resBorrowActivate ?resBorrowRight ?resLoan ?resLoanActivate ?resLoanDeadRight ?box ?bot
    ?mutLoanDeadLeft ?shrLoanLeft ?mutLoanRight ?shrLoanRight ?tuple ?adt ?cons ?consAdt
    ?adtStruct ?fnPtr ?fnPtrPos ?fnPtrLink ?fnPtrNegKill ?fnPtrNegLocal ?symbolicElim
    ?symbolicSubtype ?ifThenElse ?covariant ?contravariant ?invariant _ _ _ _ _ h
  case refl => intros; rename_i heq; exact .refl heq
  case transRule => intros; rename_i ih₀ ih₁; exact .transRule ih₀ ih₁
  case literalValue => intros; rename_i he0 he1; exact .literalValue he0 he1
  case mutBorrow =>
    intros; rename_i he0 he1 hle _ _ ihp ihc; exact .mutBorrow he0 he1 hle ihp ihc
  case shrBorrow => intros; rename_i he0 he1 hle _ ih; exact .shrBorrow he0 he1 hle ih
  case mutLoan => intros; rename_i he0 he1 hle _ ih; exact .mutLoan he0 he1 hle ih
  case shrLoan => intros; rename_i he0 he1 _ ih; exact .shrLoan he0 he1 ih
  case resBorrow =>
    intros; rename_i he0 he1 hα hβ _ _ ihp ihf; exact .resBorrow he0 he1 hα hβ ihp ihf
  case resBorrowActivate =>
    intros; rename_i he0 he1 hd; exact .resBorrowActivate he0 he1 hd
  case resBorrowRight => intros; rename_i he0 he1; exact .resBorrowRight he0 he1
  case resLoan =>
    intros; rename_i he0 he1 hα hβ hp _ _ ihc ihf; exact .resLoan he0 he1 hα hβ hp ihc ihf
  case resLoanActivate =>
    intros; rename_i he0 he1 hd hpc hcf; exact .resLoanActivate he0 he1 hd hpc hcf
  case resLoanDeadRight =>
    intros; rename_i he0 he1 hd hpc hcf; exact .resLoanDeadRight he0 he1 hd hpc hcf
  case box => intros; rename_i he0 he1 _ ih; exact .box he0 he1 ih
  case bot => intros; rename_i he0 he1 hc; exact .bot he0 he1 hc
  case mutLoanDeadLeft =>
    intros; rename_i he0 he1 hd _ ih; exact .mutLoanDeadLeft he0 he1 hd ih
  case shrLoanLeft => intros; rename_i he0 he1 _ ih; exact .shrLoanLeft he0 he1 ih
  case mutLoanRight => intros; rename_i he0 he1 _ ih; exact .mutLoanRight he0 he1 ih
  case shrLoanRight => intros; rename_i he0 he1 _ ih; exact .shrLoanRight he0 he1 ih
  case tuple => intros; rename_i he0 he1 hlen _ ih; exact .tuple he0 he1 hlen ih
  case adt =>
    intros; rename_i he0 he1 hd hlenα hlenτ hlft _ _ ih
    exact .adt he0 he1 hd hlenα hlenτ hlft ih (fun _ _ hne => absurd rfl hne)
  case cons =>
    intros; rename_i he0 he1 hlenτ hargs hlenυ _ ih
    exact .cons he0 he1 hlenτ hargs hlenυ ih
  case consAdt =>
    intros; rename_i he0 he1 hd hlenα hlenτ hargs hn hfields hlenυ _ ih
    exact .consAdt he0 he1 hd hlenα hlenτ hargs hn hfields hlenυ ih
  case adtStruct =>
    intros; rename_i he0 he1 hd hlenα hone hlenτ hargs hfields hlenυ _ ih
    exact .adtStruct he0 he1 hd hlenα hone hlenτ hargs hfields hlenυ ih
  case fnPtr => intros; rename_i he0 he1 hfn; exact .fnPtr rfl he0 he1 hfn
  case fnPtrPos =>
    intro Γ Γ' _ G ε τ_fn τ'_fn n C C' τs τs' τ τ' βs _ he0 he1 hlen hfr hcl' hΓ' hcl hsat _ _
      ihk iho
    obtain ⟨hβlive, hβG⟩ := BC.Fresh.not_live_not_mem hfr.dropBase
    have hle : BC.Ctx.Le (Γ'.toLftCtx.killSet G) ((Γ.toLftCtx.killSet G).extend βs
        (BC.LftVarConstraint.openFree (βs.map some) C')) := by
      subst hΓ'; exact BC.Ctx.Le.killSet_extend_comm _ hβlive hβG
    have hext : BC.Ctx.Le Γ'.toLftCtx ((Γ.toLftCtx.killSet G).extend βs
        (BC.LftVarConstraint.openFree (βs.map some) C')) := by
      subst hΓ'; exact (BC.Ctx.Le.flat Γ.toLftCtx G).extend hβlive _
    refine .fnPtr rfl he0 he1 ?_
    subst he0 he1
    exact BC.SharedSubtype.fnPtr rfl rfl hlen (BC.Fresh.killSet hfr.dropBase) hcl' rfl hcl
      (fun c hc => hext.lftLe (hsat c hc))
      (fun k hk => BC.SharedSubtype.mono hle (ihk k hk).toKill)
      (BC.SharedSubtype.mono hle iho.toKill)
  case fnPtrLink => intros; rename_i ih; exact ih
  case fnPtrNegKill =>
    intros; rename_i he0 he1 hG₀ hfn _ _
    exact .fnPtr rfl he0 he1 (BC.SharedSubtype.mono (BC.Ctx.Le.killSet_subset _ hG₀) hfn)
  case fnPtrNegLocal =>
    intros; rename_i he0 he1 hfn
    exact .fnPtr rfl he0 he1 (BC.SharedSubtype.mono (BC.Ctx.Le.flat _ _) hfn)
  case symbolicElim => intros; rename_i he0 he1; exact .symbolicElim he0 he1
  case symbolicSubtype => intros; rename_i he0 he1 _ ih; exact .symbolicSubtype he0 he1 ih
  case ifThenElse =>
    intros; rename_i he0 he1 _ _ ih₀ ih₁; exact .ifThenElse he0 he1 ih₀ ih₁
  case covariant => intros; rename_i ih; exact .covariant ih
  case contravariant => intros; rename_i ih; exact .contravariant ih
  case invariant => intros; rename_i ih ih'; exact .invariant ih ih'

/-- **P-kill** (spec § 2.5): a mixed subtyping at any polarity gives the one at `∘` (and so
    does the mixed forgettability, in the same mutual induction). -/
theorem SubtypeMixed.pkill {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx}
    {G : Finset BC.Lifetime} {ε : Polarity} {Α : BC.LftSet} {τ τ' : BC.Value}
    (h : SubtypeMixed D Δ Γ G ε Α τ τ') : SubtypeMixed D Δ Γ G .circ Α τ τ' := by
  refine @SubtypeMixed.rec D Δ
    (motive_1 := fun Γ G _ Α τ τ' _ => SubtypeMixed D Δ Γ G .circ Α τ τ')
    (motive_2 := fun Γ G _ p τ τ' _ => SubtypeMixedV D Δ Γ G .circ p τ τ')
    (motive_3 := fun Γ G _ Α inside τ _ => ForgettableMixed D Δ Γ G .circ Α inside τ)
    ?refl ?transRule ?literalValue ?mutBorrow ?shrBorrow ?mutLoan ?resBorrow
    ?resBorrowActivate ?resBorrowRight ?resLoan ?resLoanActivate ?resLoanDeadRight ?shrLoan
    ?shrLoanSubsumed ?box ?bot ?mutLoanDeadLeft ?shrLoanDeadLeft ?mutLoanRight ?mutLoanSame
    ?shrLoanRight ?tuple ?adt ?cons ?consAdt ?adtStruct ?fnPtr ?fnPtrPos ?fnPtrLink
    ?fnPtrNegKill ?fnPtrNegLocal ?symbolicElim ?symbolicSubtype ?ifThenElse ?covariant
    ?contravariant ?invariant
    ?fVar ?fBox ?fLit ?fShrBorrow ?fBot ?fFnPtr ?fTuple ?fMutLoan ?fShrLoan ?fMutBorrow
    ?fResBorrow ?fResLoan ?fAdt ?fCons ?fStruct ?fSymbolic ?fIfThenElse
    _ _ _ _ _ _ h
  case refl => intros; rename_i heq; exact .refl heq
  case transRule => intros; rename_i ih₀ ih₁; exact .transRule ih₀ ih₁
  case literalValue => intros; rename_i he0 he1; exact .literalValue he0 he1
  case mutBorrow =>
    intros; rename_i he0 he1 hle _ _ ihp ihc; exact .mutBorrow he0 he1 hle ihp ihc
  case shrBorrow => intros; rename_i he0 he1 hle hs; exact .shrBorrow he0 he1 hle hs.pkill
  case mutLoan => intros; rename_i he0 he1 hle _ ih; exact .mutLoan he0 he1 hle ih
  case resBorrow =>
    intros; rename_i he0 he1 hα hβ _ _ ihp ihf; exact .resBorrow he0 he1 hα hβ ihp ihf
  case resBorrowActivate =>
    intros; rename_i he0 he1 hd; exact .resBorrowActivate he0 he1 hd
  case resBorrowRight => intros; rename_i he0 he1; exact .resBorrowRight he0 he1
  case resLoan =>
    intros; rename_i he0 he1 hα hβ _ _ _ ihp ihc ihf
    exact .resLoan he0 he1 hα hβ ihp ihc ihf
  case resLoanActivate =>
    intros; rename_i he0 he1 hd hcf _ ihf; exact .resLoanActivate he0 he1 hd hcf ihf
  case resLoanDeadRight =>
    intros; rename_i he0 he1 hd hpc hcf; exact .resLoanDeadRight he0 he1 hd hpc hcf
  case shrLoan => intros; rename_i he0 he1 hle _ ih; exact .shrLoan he0 he1 hle ih
  case shrLoanSubsumed =>
    intros; rename_i he0 he1 hβ hle _ ih; exact .shrLoanSubsumed he0 he1 hβ hle ih
  case box => intros; rename_i he0 he1 _ ih; exact .box he0 he1 ih
  case bot => intros; rename_i he0 he1 _ hc ihf; exact .bot he0 he1 ihf hc
  case mutLoanDeadLeft =>
    intros; rename_i he0 he1 hd _ ih; exact .mutLoanDeadLeft he0 he1 hd ih
  case shrLoanDeadLeft =>
    intros; rename_i he0 he1 hd _ ih; exact .shrLoanDeadLeft he0 he1 hd ih
  case mutLoanRight =>
    intros; rename_i he0 he1 _ _ ih ihf; exact .mutLoanRight he0 he1 ih ihf
  case mutLoanSame => intros; rename_i he0 he1 _ ih; exact .mutLoanSame he0 he1 ih
  case shrLoanRight => intros; rename_i he0 he1 _ ih; exact .shrLoanRight he0 he1 ih
  case tuple => intros; rename_i he0 he1 hlen _ ih; exact .tuple he0 he1 hlen ih
  case adt =>
    intros; rename_i he0 he1 hd hlenα hlenτ hlft _ _ ih
    exact .adt he0 he1 hd hlenα hlenτ hlft ih (fun _ _ h => absurd rfl h)
  case cons =>
    intros; rename_i he0 he1 hlenτ hargs hlenυ _ ih
    exact .cons he0 he1 hlenτ hargs hlenυ ih
  case consAdt =>
    intros; rename_i he0 he1 hd hlenα hlenτ hargs hn hfields hlenυ _ ih
    exact .consAdt he0 he1 hd hlenα hlenτ hargs hn hfields hlenυ ih
  case adtStruct =>
    intros; rename_i he0 he1 hd hlenα hone hlenτ hargs hfields hlenυ _ ih
    exact .adtStruct he0 he1 hd hlenα hone hlenτ hargs hfields hlenυ ih
  case fnPtr => intros; rename_i he0 he1 hfn; exact .fnPtr rfl he0 he1 hfn
  case fnPtrPos =>
    intro Γ Γ' _ G ε Α τ_fn τ'_fn n C C' τs τs' τ τ' βs _ he0 he1 hlen hfr hcl' hΓ' hcl hsat _ _
      ihk iho
    obtain ⟨hβlive, hβG⟩ := BC.Fresh.not_live_not_mem hfr.dropBase
    have hle : BC.Ctx.Le (Γ'.toLftCtx.killSet G) ((Γ.toLftCtx.killSet G).extend βs
        (BC.LftVarConstraint.openFree (βs.map some) C')) := by
      subst hΓ'; exact BC.Ctx.Le.killSet_extend_comm _ hβlive hβG
    have hext : BC.Ctx.Le Γ'.toLftCtx ((Γ.toLftCtx.killSet G).extend βs
        (BC.LftVarConstraint.openFree (βs.map some) C')) := by
      subst hΓ'; exact (BC.Ctx.Le.flat Γ.toLftCtx G).extend hβlive _
    refine .fnPtr rfl he0 he1 ?_
    subst he0 he1
    exact BC.Subtype.fnPtr rfl rfl hlen (BC.Fresh.killSet hfr.dropBase) hcl' rfl hcl
      (fun c hc => hext.lftLe (hsat c hc))
      (fun k hk => BC.Subtype.mono hle (ihk k hk).toKill)
      (BC.Subtype.mono hle iho.toKill)
  case fnPtrLink => intros; rename_i ih; exact ih
  case fnPtrNegKill =>
    intros; rename_i he0 he1 hG₀ hfn _ _
    exact .fnPtr rfl he0 he1 (BC.Subtype.mono (BC.Ctx.Le.killSet_subset _ hG₀) hfn)
  case fnPtrNegLocal =>
    intros; rename_i he0 he1 hfn
    exact .fnPtr rfl he0 he1 (BC.Subtype.mono (BC.Ctx.Le.flat _ _) hfn)
  case symbolicElim => intros; rename_i he0 he1; exact .symbolicElim he0 he1
  case symbolicSubtype => intros; rename_i he0 he1 _ ih; exact .symbolicSubtype he0 he1 ih
  case ifThenElse =>
    intros; rename_i he0 he1 _ _ ih₀ ih₁; exact .ifThenElse he0 he1 ih₀ ih₁
  case covariant => intros; rename_i ih; exact .covariant ih
  case contravariant => intros; rename_i ih; exact .contravariant ih
  case invariant => intros; rename_i ih ih'; exact .invariant ih ih'
  case fVar => intros; rename_i he hf; exact .var he hf
  case fBox => intros; rename_i he _ ih; exact .box he ih
  case fLit => intros; rename_i he; exact .lit he
  case fShrBorrow => intros; rename_i he; exact .shrBorrow he
  case fBot => intros; rename_i he; exact .bot he
  case fFnPtr => intros; rename_i he; exact .fnPtr he
  case fTuple => intros; rename_i he _ ih; exact .tuple he ih
  case fMutLoan => intros; rename_i he _ hd ih; exact .mutLoan he ih hd
  case fShrLoan => intros; rename_i he _ hd ih; exact .shrLoan he ih hd
  case fMutBorrow => intros; rename_i he _ _ ihs ihf; exact .mutBorrow he ihs ihf
  case fResBorrow => intros; rename_i he _ ih; exact .resBorrow he ih
  case fResLoan => intros; rename_i he _ _ ih₀ ih₁; exact .resLoan he ih₀ ih₁
  case fAdt =>
    intros; rename_i he hd hlenα hlenτ hlft _ _ ih
    exact .adt he hd hlenα hlenτ hlft ih (fun _ _ h => absurd rfl h)
  case fCons =>
    intros; rename_i he hd hlenτ hn hlenυ _ ih; exact .cons he hd hlenτ hn hlenυ ih
  case fStruct =>
    intros; rename_i he hd hlenα hlenτ hone hfields _ ih
    exact .struct he hd hlenα hlenτ hone hfields ih
  case fSymbolic => intros; rename_i he; exact .symbolic he
  case fIfThenElse => intros; rename_i he _ _ ih₀ ih₁; exact .ifThenElse he ih₀ ih₁

/-- **P-kill** for the mixed forgettability (the third motive of `SubtypeMixed.pkill`). -/
theorem ForgettableMixed.pkill {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx}
    {G : Finset BC.Lifetime} {ε : Polarity} {Α : BC.LftSet} {inside : Bool} {τ : BC.Value}
    (h : ForgettableMixed D Δ Γ G ε Α inside τ) : ForgettableMixed D Δ Γ G .circ Α inside τ := by
  refine @ForgettableMixed.rec D Δ
    (motive_1 := fun Γ G _ Α τ τ' _ => SubtypeMixed D Δ Γ G .circ Α τ τ')
    (motive_2 := fun Γ G _ p τ τ' _ => SubtypeMixedV D Δ Γ G .circ p τ τ')
    (motive_3 := fun Γ G _ Α inside τ _ => ForgettableMixed D Δ Γ G .circ Α inside τ)
    ?refl ?transRule ?literalValue ?mutBorrow ?shrBorrow ?mutLoan ?resBorrow
    ?resBorrowActivate ?resBorrowRight ?resLoan ?resLoanActivate ?resLoanDeadRight ?shrLoan
    ?shrLoanSubsumed ?box ?bot ?mutLoanDeadLeft ?shrLoanDeadLeft ?mutLoanRight ?mutLoanSame
    ?shrLoanRight ?tuple ?adt ?cons ?consAdt ?adtStruct ?fnPtr ?fnPtrPos ?fnPtrLink
    ?fnPtrNegKill ?fnPtrNegLocal ?symbolicElim ?symbolicSubtype ?ifThenElse ?covariant
    ?contravariant ?invariant
    ?fVar ?fBox ?fLit ?fShrBorrow ?fBot ?fFnPtr ?fTuple ?fMutLoan ?fShrLoan ?fMutBorrow
    ?fResBorrow ?fResLoan ?fAdt ?fCons ?fStruct ?fSymbolic ?fIfThenElse
    _ _ _ _ _ _ h
  case refl => intros; rename_i heq; exact .refl heq
  case transRule => intros; rename_i ih₀ ih₁; exact .transRule ih₀ ih₁
  case literalValue => intros; rename_i he0 he1; exact .literalValue he0 he1
  case mutBorrow =>
    intros; rename_i he0 he1 hle _ _ ihp ihc; exact .mutBorrow he0 he1 hle ihp ihc
  case shrBorrow => intros; rename_i he0 he1 hle hs; exact .shrBorrow he0 he1 hle hs.pkill
  case mutLoan => intros; rename_i he0 he1 hle _ ih; exact .mutLoan he0 he1 hle ih
  case resBorrow =>
    intros; rename_i he0 he1 hα hβ _ _ ihp ihf; exact .resBorrow he0 he1 hα hβ ihp ihf
  case resBorrowActivate =>
    intros; rename_i he0 he1 hd; exact .resBorrowActivate he0 he1 hd
  case resBorrowRight => intros; rename_i he0 he1; exact .resBorrowRight he0 he1
  case resLoan =>
    intros; rename_i he0 he1 hα hβ _ _ _ ihp ihc ihf
    exact .resLoan he0 he1 hα hβ ihp ihc ihf
  case resLoanActivate =>
    intros; rename_i he0 he1 hd hcf _ ihf; exact .resLoanActivate he0 he1 hd hcf ihf
  case resLoanDeadRight =>
    intros; rename_i he0 he1 hd hpc hcf; exact .resLoanDeadRight he0 he1 hd hpc hcf
  case shrLoan => intros; rename_i he0 he1 hle _ ih; exact .shrLoan he0 he1 hle ih
  case shrLoanSubsumed =>
    intros; rename_i he0 he1 hβ hle _ ih; exact .shrLoanSubsumed he0 he1 hβ hle ih
  case box => intros; rename_i he0 he1 _ ih; exact .box he0 he1 ih
  case bot => intros; rename_i he0 he1 _ hc ihf; exact .bot he0 he1 ihf hc
  case mutLoanDeadLeft =>
    intros; rename_i he0 he1 hd _ ih; exact .mutLoanDeadLeft he0 he1 hd ih
  case shrLoanDeadLeft =>
    intros; rename_i he0 he1 hd _ ih; exact .shrLoanDeadLeft he0 he1 hd ih
  case mutLoanRight =>
    intros; rename_i he0 he1 _ _ ih ihf; exact .mutLoanRight he0 he1 ih ihf
  case mutLoanSame => intros; rename_i he0 he1 _ ih; exact .mutLoanSame he0 he1 ih
  case shrLoanRight => intros; rename_i he0 he1 _ ih; exact .shrLoanRight he0 he1 ih
  case tuple => intros; rename_i he0 he1 hlen _ ih; exact .tuple he0 he1 hlen ih
  case adt =>
    intros; rename_i he0 he1 hd hlenα hlenτ hlft _ _ ih
    exact .adt he0 he1 hd hlenα hlenτ hlft ih (fun _ _ h => absurd rfl h)
  case cons =>
    intros; rename_i he0 he1 hlenτ hargs hlenυ _ ih
    exact .cons he0 he1 hlenτ hargs hlenυ ih
  case consAdt =>
    intros; rename_i he0 he1 hd hlenα hlenτ hargs hn hfields hlenυ _ ih
    exact .consAdt he0 he1 hd hlenα hlenτ hargs hn hfields hlenυ ih
  case adtStruct =>
    intros; rename_i he0 he1 hd hlenα hone hlenτ hargs hfields hlenυ _ ih
    exact .adtStruct he0 he1 hd hlenα hone hlenτ hargs hfields hlenυ ih
  case fnPtr => intros; rename_i he0 he1 hfn; exact .fnPtr rfl he0 he1 hfn
  case fnPtrPos =>
    intro Γ Γ' _ G ε Α τ_fn τ'_fn n C C' τs τs' τ τ' βs _ he0 he1 hlen hfr hcl' hΓ' hcl hsat _ _
      ihk iho
    obtain ⟨hβlive, hβG⟩ := BC.Fresh.not_live_not_mem hfr.dropBase
    have hle : BC.Ctx.Le (Γ'.toLftCtx.killSet G) ((Γ.toLftCtx.killSet G).extend βs
        (BC.LftVarConstraint.openFree (βs.map some) C')) := by
      subst hΓ'; exact BC.Ctx.Le.killSet_extend_comm _ hβlive hβG
    have hext : BC.Ctx.Le Γ'.toLftCtx ((Γ.toLftCtx.killSet G).extend βs
        (BC.LftVarConstraint.openFree (βs.map some) C')) := by
      subst hΓ'; exact (BC.Ctx.Le.flat Γ.toLftCtx G).extend hβlive _
    refine .fnPtr rfl he0 he1 ?_
    subst he0 he1
    exact BC.Subtype.fnPtr rfl rfl hlen (BC.Fresh.killSet hfr.dropBase) hcl' rfl hcl
      (fun c hc => hext.lftLe (hsat c hc))
      (fun k hk => BC.Subtype.mono hle (ihk k hk).toKill)
      (BC.Subtype.mono hle iho.toKill)
  case fnPtrLink => intros; rename_i ih; exact ih
  case fnPtrNegKill =>
    intros; rename_i he0 he1 hG₀ hfn _ _
    exact .fnPtr rfl he0 he1 (BC.Subtype.mono (BC.Ctx.Le.killSet_subset _ hG₀) hfn)
  case fnPtrNegLocal =>
    intros; rename_i he0 he1 hfn
    exact .fnPtr rfl he0 he1 (BC.Subtype.mono (BC.Ctx.Le.flat _ _) hfn)
  case symbolicElim => intros; rename_i he0 he1; exact .symbolicElim he0 he1
  case symbolicSubtype => intros; rename_i he0 he1 _ ih; exact .symbolicSubtype he0 he1 ih
  case ifThenElse =>
    intros; rename_i he0 he1 _ _ ih₀ ih₁; exact .ifThenElse he0 he1 ih₀ ih₁
  case covariant => intros; rename_i ih; exact .covariant ih
  case contravariant => intros; rename_i ih; exact .contravariant ih
  case invariant => intros; rename_i ih ih'; exact .invariant ih ih'
  case fVar => intros; rename_i he hf; exact .var he hf
  case fBox => intros; rename_i he _ ih; exact .box he ih
  case fLit => intros; rename_i he; exact .lit he
  case fShrBorrow => intros; rename_i he; exact .shrBorrow he
  case fBot => intros; rename_i he; exact .bot he
  case fFnPtr => intros; rename_i he; exact .fnPtr he
  case fTuple => intros; rename_i he _ ih; exact .tuple he ih
  case fMutLoan => intros; rename_i he _ hd ih; exact .mutLoan he ih hd
  case fShrLoan => intros; rename_i he _ hd ih; exact .shrLoan he ih hd
  case fMutBorrow => intros; rename_i he _ _ ihs ihf; exact .mutBorrow he ihs ihf
  case fResBorrow => intros; rename_i he _ ih; exact .resBorrow he ih
  case fResLoan => intros; rename_i he _ _ ih₀ ih₁; exact .resLoan he ih₀ ih₁
  case fAdt =>
    intros; rename_i he hd hlenα hlenτ hlft _ _ ih
    exact .adt he hd hlenα hlenτ hlft ih (fun _ _ h => absurd rfl h)
  case fCons =>
    intros; rename_i he hd hlenτ hn hlenυ _ ih; exact .cons he hd hlenτ hn hlenυ ih
  case fStruct =>
    intros; rename_i he hd hlenα hlenτ hone hfields _ ih
    exact .struct he hd hlenα hlenτ hone hfields ih
  case fSymbolic => intros; rename_i he; exact .symbolic he
  case fIfThenElse => intros; rename_i he _ _ ih₀ ih₁; exact .ifThenElse he ih₀ ih₁

/-- **Transport of a mixed subtyping at the polarity `±`** (the links of § 4.2): the lifetime
    skeleton follows a weakening of `Γ`, the leaves a weakening of `kill(Γ, G)`, and the
    enclosing shared-loan set is retargeted. The protection premises of the `-FnPtr-Neg-Kill`
    leaves move from `Γ` to `Γ′` (the protection context of a top-level link is its context,
    RC-4) under O1: `G′ ⊆ G`, every ordering in `Γ′` of a frozen lifetime of `Γ` below a lifetime
    of `G′` is derivable in `Γ`, and the frozen lifetimes of `Γ` that stay live in `Γ′` stay
    frozen (`SubtypeMixed.transport_pol`); and (RC-7/RC-8) the frozen lifetimes of `Γ`, hence the
    anchors of `safe`, stay live in `Γ′`. -/
theorem SubtypeMixed.transport_pm {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ Γ' : LftCtx}
    {G G' : Finset BC.Lifetime} {Α Α' : BC.LftSet} {τ τ' : BC.Value}
    (h : SubtypeMixed D Δ Γ G (.pm Γ) Α τ τ')
    (hΓ : BC.Ctx.Le Γ.toLftCtx Γ'.toLftCtx)
    (hΑ : AlphaRetargetIn Γ'.toLftCtx Α Α')
    (hG : G' ⊆ G)
    (hrev : ∀ x ∈ Γ.frozen, x ∈ Γ'.live → ∀ g ∈ G', LftLe Γ'.toLftCtx (some x) (some g) →
      LftLe Γ.toLftCtx (some x) (some g))
    (hfrz : ∀ r ∈ Γ.frozen, r ∈ Γ'.live → r ∈ Γ'.frozen)
    (hanc : ∀ r ∈ Γ.frozen, BC.LftLive Γ'.toLftCtx r)
    (hA : AnchorT Γ Γ' := by anchorT_tac)
    (hd : GhostsDropDead Γ'.toLftCtx G G' := by dropDead_tac) :
    SubtypeMixed D Δ Γ' G' (.pm Γ') Α' τ τ' :=
  have hO1 : TransSub Γ.toLftCtx Γ'.toLftCtx G G' := ⟨hG, hrev, hfrz, hanc⟩
  h.transport_pol hΓ (KillSub.of_le_dead hΓ hd) hΑ ⟨Γ', rfl, ProtT.of_sub hΓ hO1 hA, hG⟩

open Classical in
/-- A link read in `kill(Γ, α)` and protected in `Γ` (RC-8), `α` dead in `Γ`, is read in `Γ`:
    killing a dead lifetime kills nothing (protection context unchanged). -/
theorem SubtypeMixed.transport_pm_kill_dead {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx}
    {α : BC.Lifetime} {Α : BC.LftSet} {τ τ' : BC.Value} (hd : LftDead Γ.toLftCtx (some α))
    (h : SubtypeMixed D Δ (Γ.kill (some α)) (Γ.kill (some α)).ghosts (.pm Γ) Α τ τ') :
    SubtypeMixed D Δ Γ Γ.ghosts (.pm Γ) Α τ τ' := by
  have hlive : ∀ x, x ∈ Γ.live → x ∈ (Γ.toLftCtx.kill (some α)).live := by
    intro x hx
    refine BC.LftLive.killSet_iff.mpr ⟨hx, fun ⟨a, ha, hle⟩ => ?_⟩
    rw [Finset.mem_singleton] at ha
    subst ha
    obtain ⟨b, hb, hbl⟩ := BC.LftLe.live_right hle x rfl hx
    cases hb
    exact hd.not_live hbl
  have hG : Γ.ghosts ⊆ (Γ.kill (some α)).ghosts :=
    fun g hg => Finset.mem_inter.mpr ⟨hg, hlive g (Γ.ghostsLive hg)⟩
  have hO1 : TransSub Γ.toLftCtx Γ.toLftCtx (Γ.kill (some α)).ghosts Γ.ghosts :=
    ⟨hG, fun _ _ _ _ _ hle => hle, fun _ hr _ => hr, fun _ hr => Γ.toLftCtx.frozenLive hr⟩
  exact h.transport_pol (BC.Ctx.Le.kill_dead hd)
    (KillSub.of_le_sub (BC.Ctx.Le.kill_dead hd) (fun g hg => (Finset.mem_inter.mp hg).1))
    (AlphaRetargetIn.refl _ _)
    ⟨Γ, rfl, ProtT.of_sub (BC.Ctx.Le.refl _) hO1 (AnchorT.refl _), hG⟩

/-- `SubtypeMixed.transport_pm` with O1 packed as `TransSub` (callers: the weakening lemmas
    `Value.WellFormed.mono`, `Value.WellFormed.subtype_of_le_retarget`, which
    thread it from their own hypotheses). -/
theorem SubtypeMixed.transport_pm_le {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ Γ' : LftCtx}
    {G G' : Finset BC.Lifetime} {Α Α' : BC.LftSet} {τ τ' : BC.Value}
    (h : SubtypeMixed D Δ Γ G (.pm Γ) Α τ τ')
    (hΓ : BC.Ctx.Le Γ.toLftCtx Γ'.toLftCtx)
    (hΑ : AlphaRetargetIn Γ'.toLftCtx Α Α')
    (hO1 : TransSub Γ.toLftCtx Γ'.toLftCtx G G')
    (hA : AnchorT Γ Γ' := by anchorT_tac)
    (hd : GhostsDropDead Γ'.toLftCtx G G' := by dropDead_tac) :
    SubtypeMixed D Δ Γ' G' (.pm Γ') Α' τ τ' :=
  -- RC-7 anchor obligation, on protection contexts (RC-8): `TransSub`'s last conjunct.
  h.transport_pm hΓ hΑ hO1.1 hO1.2.1 hO1.2.2.1 hO1.2.2.2 hA hd

/-- Killing the same lifetime on both sides keeps the dropped ghosts dead. -/
theorem GhostsDropDead.kill {Γ Γ' : LftCtx}
    (hd : GhostsDropDead Γ'.toLftCtx Γ.ghosts Γ'.ghosts) (α : Option BC.Lifetime) :
    GhostsDropDead (Γ'.kill α).toLftCtx (Γ.kill α).ghosts (Γ'.kill α).ghosts := by
  intro g hg hn hl
  obtain ⟨hgΓ, -⟩ := Finset.mem_inter.mp hg
  by_cases hgΓ' : g ∈ Γ'.ghosts
  · exact hn (Finset.mem_inter.mpr ⟨hgΓ', hl⟩)
  · cases α with
    | none => exact hd g hgΓ hgΓ' hl
    | some a => exact hd g hgΓ hgΓ' (BC.LftLive.of_killSet hl)

/-- Killing a lifetime drops only ghosts it ends. -/
theorem GhostsDropDead.kill_self (Γ : LftCtx) (α : Option BC.Lifetime) :
    GhostsDropDead (Γ.kill α).toLftCtx Γ.ghosts (Γ.kill α).ghosts :=
  fun _ hg hn hl => hn (Finset.mem_inter.mpr ⟨hg, hl⟩)

/-- A killed context drops only ghosts it ends, from any subset of the ghosts. -/
theorem GhostsDropDead.kill_of_sub (Γ : LftCtx) (α : Option BC.Lifetime) {G : Finset BC.Lifetime}
    (hG : G ⊆ Γ.ghosts) : GhostsDropDead (Γ.kill α).toLftCtx G (Γ.kill α).ghosts :=
  fun _ hg hn hl => hn (Finset.mem_inter.mpr ⟨hG hg, hl⟩)

/-- A reading context `Γ'` with fewer ghosts than `Γ`, the dropped ones dead in `Γ'`
    (proof-only, RC-22). -/
def GhostsShrink (Γ Γ' : LftCtx) : Prop :=
  Γ'.ghosts ⊆ Γ.ghosts ∧ GhostsDropDead Γ'.toLftCtx Γ.ghosts Γ'.ghosts

theorem GhostsShrink.kill {Γ Γ' : LftCtx} (h : GhostsShrink Γ Γ') (α : Option BC.Lifetime) :
    GhostsShrink Γ (Γ'.kill α) := by
  refine ⟨fun g hg => h.1 (Finset.mem_inter.mp hg).1, fun g hg hn hl => ?_⟩
  by_cases hgΓ' : g ∈ Γ'.ghosts
  · exact hn (Finset.mem_inter.mpr ⟨hgΓ', hl⟩)
  · cases α with
    | none => exact h.2 g hg hgΓ' hl
    | some a => exact h.2 g hg hgΓ' (BC.LftLive.of_killSet hl)

/-- `SharedSubtypeMixed.transport_pol` at a variance. -/
theorem SharedSubtypeMixedV.transport_pol {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ Γ' : LftCtx}
    {G G' : Finset BC.Lifetime} {ε ε' : Polarity} {p : BC.Variance} {τ τ' : BC.Value}
    (h : SharedSubtypeMixedV D Δ Γ G ε p τ τ') (hΓ : BC.Ctx.Le Γ.toLftCtx Γ'.toLftCtx)
    (hK : KillSubPol ε Γ.toLftCtx Γ'.toLftCtx G G')
    (hε : Polarity.TransRel G G' ε ε') :
    SharedSubtypeMixedV D Δ Γ' G' ε' p τ τ' := by
  cases h with
  | covariant h => exact .covariant (h.transport_pol hΓ hK hε)
  | contravariant h => exact .contravariant (h.transport_pol hΓ hK hε)
  | invariant h h' => exact .invariant (h.transport_pol hΓ hK hε) (h'.transport_pol hΓ hK hε)

/-- The polarity `±Γ_b` read at fewer ghosts (`G' ⊆ G`), the protection context fixed. -/
theorem Polarity.TransRel.pm_sub {G G' : Finset BC.Lifetime} {Γ_b : LftCtx} (hG : G' ⊆ G) :
    Polarity.TransRel G G' (.pm Γ_b) (.pm Γ_b) :=
  ⟨Γ_b, rfl, ProtT.refl_sub, hG⟩

/-- Bookkeeping for the open RC-18 obligations: a `∘` comparison `_h` together with the same
    comparison at `ε`, given separately (`_h` only fixes the endpoints, so that the missing
    `ε`-comparison is stated at the point of use). -/
theorem SharedSubtypeMixed.atPol {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx}
    {G : Finset BC.Lifetime} {ε : Polarity} {τ τ' : BC.Value}
    (_h : SharedSubtypeMixed D Δ Γ G .circ τ τ') (h' : SharedSubtypeMixed D Δ Γ G ε τ τ') :
    SharedSubtypeMixed D Δ Γ G ε τ τ' := h'

/-- A BC shared subtyping in `Γ` is a mixed one at `±Γ_b` (RC-18 producers; P-mono). -/
theorem SharedSubtypeMixed.of_bc_pm {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ Γ_b : LftCtx}
    {G : Finset BC.Lifetime} {τ τ' : BC.Value}
    (h : BC.SharedSubtype D Δ.toBC Γ.toLftCtx τ τ') : SharedSubtypeMixed D Δ Γ G (.pm Γ_b) τ τ' :=
  SharedSubtypeMixed.of_bc_le_pol (fun _ h => nomatch h) h (BC.Ctx.Le.refl _)

/-- `SubtypeMixed.transport_pm_le` for the mixed shared subtyping (RC-18: the shared views of
    `wf_value` read at `±Γ`). -/
theorem SharedSubtypeMixed.transport_pm_le {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ Γ' : LftCtx}
    {G G' : Finset BC.Lifetime} {τ τ' : BC.Value}
    (h : SharedSubtypeMixed D Δ Γ G (.pm Γ) τ τ')
    (hΓ : BC.Ctx.Le Γ.toLftCtx Γ'.toLftCtx)
    (hO1 : TransSub Γ.toLftCtx Γ'.toLftCtx G G')
    (hA : AnchorT Γ Γ' := by anchorT_tac)
    (hd : GhostsDropDead Γ'.toLftCtx G G' := by dropDead_tac) :
    SharedSubtypeMixed D Δ Γ' G' (.pm Γ') τ τ' :=
  h.transport_pol hΓ (KillSub.of_le_dead hΓ hd) ⟨Γ', rfl, ProtT.of_sub hΓ hO1 hA, hO1.1⟩

/-- `SharedSubtypeMixed.kill_mono` at `±Γ_b` (the protection context and `G` kept). -/
theorem SharedSubtypeMixed.kill_mono_pm {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ Γ_b : LftCtx}
    {G : Finset BC.Lifetime} {τ τ' : BC.Value} (α : Option BC.Lifetime)
    (h : SharedSubtypeMixed D Δ Γ G (.pm Γ_b) τ τ') :
    SharedSubtypeMixed D Δ (Γ.kill α) G (.pm Γ_b) τ τ' :=
  h.transport_pol (BC.Ctx.Le.kill_self _ α) (KillSub.of_le_sub (BC.Ctx.Le.kill_self _ α) subset_rfl)
    (.pm_sub subset_rfl)

/-- `SubtypeMixed.of_empty_alpha` at `±Γ_b`. -/
theorem SubtypeMixed.of_empty_alpha_pm {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ Γ_b : LftCtx}
    {G : Finset BC.Lifetime} {Α : BC.LftSet} {τ τ' : BC.Value}
    (h : SubtypeMixed D Δ Γ G (.pm Γ_b) ∅ τ τ') : SubtypeMixed D Δ Γ G (.pm Γ_b) Α τ τ' :=
  h.transport_pol (BC.Ctx.Le.refl _) (KillSub.of_le_sub (BC.Ctx.Le.refl _) subset_rfl)
    (AlphaRetargetIn.empty _ _) (.pm_sub subset_rfl)

/-- RC-8: transport of a link read in `kill(Γ, α)` and protected in `Γ` (the payload of a virtual
    mutable loan) to `kill(Γ′, α)`, protected in `Γ′`. -/
theorem SubtypeMixed.transport_pm_kill {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ Γ' : LftCtx}
    {α : Option BC.Lifetime} {Α Α' : BC.LftSet} {τ τ' : BC.Value}
    (h : SubtypeMixed D Δ (Γ.kill α) (Γ.kill α).ghosts (.pm Γ) Α τ τ')
    (hΓ : BC.Ctx.Le Γ.toLftCtx Γ'.toLftCtx)
    (hΑ : AlphaRetargetIn (Γ'.kill α).toLftCtx Α Α')
    (hO1 : TransSub Γ.toLftCtx Γ'.toLftCtx Γ.ghosts Γ'.ghosts)
    (hA : AnchorT Γ Γ' := by anchorT_tac)
    (hd : GhostsDropDead Γ'.toLftCtx Γ.ghosts Γ'.ghosts := by dropDead_tac) :
    SubtypeMixed D Δ (Γ'.kill α) (Γ'.kill α).ghosts (.pm Γ') Α' τ τ' :=
  have hO1k := TransSub.killGhosts hΓ hO1 α
  h.transport_pol (hΓ.kill α) (KillSub.of_le_dead (hΓ.kill α) (hd.kill α)) hΑ
    ⟨Γ', rfl, ProtT.of_sub hΓ hO1k hA, hO1k.1⟩

/-- **`Reorg-FreshLifetime` for a `±` link** (spec § 6 PS-8), with a protection context `Γ_b`
    revived together with the reading context `Γ` (RC-8: the payload of a virtual mutable loan
    is read in `kill(Γ, α₀)`, protected in `Γ`): reviving a fresh lifetime that occurs neither in
    the compared types nor in `G`, `Α` keeps the link. -/
theorem SubtypeMixed.addLive_lft_pm_prot {D : BC.DeclCtx} (hD : D.WellFormed) {Δ : TyVarCtx}
    {Γ Γ' Γ_b Γ_b' : LftCtx} {G : Finset BC.Lifetime} {Α : BC.LftSet} {τ₀ τ₁ : BC.Value}
    {α : BC.Lifetime} (h : SubtypeMixed D Δ Γ G (.pm Γ_b) Α τ₀ τ₁)
    (hΓ' : Γ'.toLftCtx = Γ.toLftCtx.addLive α)
    (hΓ_b' : Γ_b'.toLftCtx = Γ_b.toLftCtx.addLive α)
    (hα : α ∉ Γ.toLftCtx.lifetimes) (hα_b : α ∉ Γ_b.toLftCtx.lifetimes) (hαG : α ∉ G)
    (hα₀ : α ∉ τ₀.lifetimes) (hα₁ : α ∉ τ₁.lifetimes) (hαA : α ∉ Α.lifetimes)
    (hw₀ : τ₀.WellFormedL D Δ.toBC) (hc₀ : τ₀.Closed)
    (hA : AnchorT Γ_b Γ_b' := by anchorT_tac) :
    SubtypeMixed D Δ Γ' G (.pm Γ_b') Α τ₀ τ₁ := by
  have hw₁ : τ₁.WellFormedL D Δ.toBC := (h.pkill.wellFormedL_iff hD hc₀).mp hw₀
  have hc₁ : τ₁.Closed := (h.pkill.closed_iff hD).mp hc₀
  -- `α` may name a binder of `τ₀`, `τ₁`: swap it with a lifetime `α′` fresh for everything
  -- (a layout-preserving renaming), add `α` live, and swap back by subtyping.
  obtain ⟨βs, hlen, -, hfr⟩ := BC.Lifetime.exists_fresh_list
    (Γ.toLftCtx.lifetimes ∪ Γ_b.toLftCtx.lifetimes ∪ τ₀.allLifetimes ∪ τ₁.allLifetimes ∪
      Α.lifetimes ∪ G ∪ {α}) 1
  obtain ⟨α', hβs⟩ : ∃ α', βs = [α'] := by
    match βs, hlen with
    | [a], _ => exact ⟨a, rfl⟩
  subst hβs
  have hα'all := hfr α' (List.mem_singleton_self _)
  simp only [Finset.mem_union, Finset.mem_singleton, not_or] at hα'all
  obtain ⟨⟨⟨⟨⟨⟨hα'Γ, hα'b⟩, hα'₀⟩, hα'₁⟩, hα'A⟩, hα'G⟩, -⟩ := hα'all
  let σ := Equiv.swap α α'
  have hσΓ : Γ.toLftCtx = BC.LftCtx.substLifetimes σ Γ.toLftCtx :=
    (BC.LftCtx.substLifetimes_eq_self (ρ := σ) fun x hx => swap_fix hα hα'Γ hx).symm
  have hσb : Γ_b.toLftCtx = BC.LftCtx.substLifetimes σ Γ_b.toLftCtx :=
    (BC.LftCtx.substLifetimes_eq_self (ρ := σ) fun x hx => swap_fix hα_b hα'b hx).symm
  have h₁ := h.substLifetimes_pol σ (Γ' := Γ) (ε' := .pm Γ_b) hσΓ ⟨Γ_b, rfl, hσb, anchors_rename_fix (fun x hx => swap_fix hα_b hα'b hx)
    (fun _ h => h)⟩
  rw [finset_image_fix (fun x hx => swap_fix hαG hα'G hx),
    BC.LftSet.image_eq_self (fun x hx => swap_fix hαA hα'A hx)] at h₁
  have hZ : ∀ z ∈ ({α} : Finset BC.Lifetime), z ∉ Γ.toLftCtx.live := fun z hz hl => hα (by
    rw [Finset.mem_singleton.mp hz] at hl
    exact BC.LftCtx.live_sub_lifetimes _ _ hl)
  have hZb : ∀ z ∈ ({α} : Finset BC.Lifetime), z ∉ Γ_b.toLftCtx.live := fun z hz hl => hα_b (by
    rw [Finset.mem_singleton.mp hz] at hl
    exact BC.LftCtx.live_sub_lifetimes _ _ hl)
  have hX : AddLiveInv {α} Γ Γ' G G (.pm Γ_b) (.pm Γ_b') :=
    ⟨hΓ' ▸ AddCtx.addLive Γ.toLftCtx α, rfl, fun z hz => Finset.mem_singleton.mp hz ▸ hαG,
      Γ_b', rfl, hΓ_b' ▸ AddCtx.addLive Γ_b.toLftCtx α, hZb, hA⟩
  have h₂ := h₁.addLive_pol hX hZ
    (fun z hz => Finset.mem_singleton.mp hz ▸ not_mem_allLifetimes_swap hα'₀)
    (fun z hz => Finset.mem_singleton.mp hz ▸ not_mem_allLifetimes_swap hα'₁)
    (fun z hz => Finset.mem_singleton.mp hz ▸ hαA)
  have he₀ := layout_swap hD hw₀ hc₀ hα₀ hα'₀
  have he₁ := layout_swap hD hw₁ hc₁ hα₁ hα'₁
  have hw₀' : (τ₀.substLifetimes σ).WellFormedL D Δ.toBC := by
    rw [BC.Value.substLifetimes_eq_mapOpt]
    exact (BC.Value.WellFormedL.mapOptLifetimes_iff hD τ₀ _ hc₀).mpr hw₀
  have hw₁' : (τ₁.substLifetimes σ).WellFormedL D Δ.toBC := by
    rw [BC.Value.substLifetimes_eq_mapOpt]
    exact (BC.Value.WellFormedL.mapOptLifetimes_iff hD τ₁ _ hc₁).mpr hw₁
  have hl₀ := (he₀.subtypeRecV hD Δ.toBC (Γ'.toLftCtx) Α hc₀ (by lcv_close) hw₀ hw₀').1
  have hl₁ := (he₁.subtypeRecV hD Δ.toBC (Γ'.toLftCtx) Α hc₁ (by lcv_close) hw₁ hw₁').2
  exact .transRule (SubtypeMixed.of_bc_le_pm hl₀ (BC.Ctx.Le.refl _))
    (.transRule h₂ (SubtypeMixed.of_bc_le_pm hl₁ (BC.Ctx.Le.refl _)))

/-- `SubtypeMixed.addLive_lft_pm_prot` for the mixed shared subtyping (RC-18: the shared views
    read at `±Γ_b`). -/
theorem SharedSubtypeMixed.addLive_lft_pm_prot {D : BC.DeclCtx} (hD : D.WellFormed)
    {Δ : TyVarCtx} {Γ Γ' Γ_b Γ_b' : LftCtx} {G : Finset BC.Lifetime} {τ₀ τ₁ : BC.Value}
    {α : BC.Lifetime} (h : SharedSubtypeMixed D Δ Γ G (.pm Γ_b) τ₀ τ₁)
    (hΓ' : Γ'.toLftCtx = Γ.toLftCtx.addLive α)
    (hΓ_b' : Γ_b'.toLftCtx = Γ_b.toLftCtx.addLive α)
    (hα : α ∉ Γ.toLftCtx.lifetimes) (hα_b : α ∉ Γ_b.toLftCtx.lifetimes) (hαG : α ∉ G)
    (hα₀ : α ∉ τ₀.lifetimes) (hα₁ : α ∉ τ₁.lifetimes)
    (hw₀ : τ₀.WellFormedL D Δ.toBC) (hc₀ : τ₀.Closed)
    (hA : AnchorT Γ_b Γ_b' := by anchorT_tac) :
    SharedSubtypeMixed D Δ Γ' G (.pm Γ_b') τ₀ τ₁ := by
  have hw₁ : τ₁.WellFormedL D Δ.toBC := (h.pkill.wellFormedL_iff hD hc₀).mp hw₀
  have hc₁ : τ₁.Closed := (h.pkill.closed_iff hD).mp hc₀
  obtain ⟨βs, hlen, -, hfr⟩ := BC.Lifetime.exists_fresh_list
    (Γ.toLftCtx.lifetimes ∪ Γ_b.toLftCtx.lifetimes ∪ τ₀.allLifetimes ∪ τ₁.allLifetimes ∪
      G ∪ {α}) 1
  obtain ⟨α', hβs⟩ : ∃ α', βs = [α'] := by
    match βs, hlen with
    | [a], _ => exact ⟨a, rfl⟩
  subst hβs
  have hα'all := hfr α' (List.mem_singleton_self _)
  simp only [Finset.mem_union, Finset.mem_singleton, not_or] at hα'all
  obtain ⟨⟨⟨⟨⟨hα'Γ, hα'b⟩, hα'₀⟩, hα'₁⟩, hα'G⟩, -⟩ := hα'all
  let σ := Equiv.swap α α'
  have hσΓ : Γ.toLftCtx = BC.LftCtx.substLifetimes σ Γ.toLftCtx :=
    (BC.LftCtx.substLifetimes_eq_self (ρ := σ) fun x hx => swap_fix hα hα'Γ hx).symm
  have hσb : Γ_b.toLftCtx = BC.LftCtx.substLifetimes σ Γ_b.toLftCtx :=
    (BC.LftCtx.substLifetimes_eq_self (ρ := σ) fun x hx => swap_fix hα_b hα'b hx).symm
  have h₁ := h.substLifetimes_pol σ (Γ' := Γ) (ε' := .pm Γ_b) hσΓ ⟨Γ_b, rfl, hσb,
    anchors_rename_fix (fun x hx => swap_fix hα_b hα'b hx) (fun _ h => h)⟩
  rw [finset_image_fix (fun x hx => swap_fix hαG hα'G hx)] at h₁
  have hZ : ∀ z ∈ ({α} : Finset BC.Lifetime), z ∉ Γ.toLftCtx.live := fun z hz hl => hα (by
    rw [Finset.mem_singleton.mp hz] at hl
    exact BC.LftCtx.live_sub_lifetimes _ _ hl)
  have hZb : ∀ z ∈ ({α} : Finset BC.Lifetime), z ∉ Γ_b.toLftCtx.live := fun z hz hl => hα_b (by
    rw [Finset.mem_singleton.mp hz] at hl
    exact BC.LftCtx.live_sub_lifetimes _ _ hl)
  have hX : AddLiveInv {α} Γ Γ' G G (.pm Γ_b) (.pm Γ_b') :=
    ⟨hΓ' ▸ AddCtx.addLive Γ.toLftCtx α, rfl, fun z hz => Finset.mem_singleton.mp hz ▸ hαG,
      Γ_b', rfl, hΓ_b' ▸ AddCtx.addLive Γ_b.toLftCtx α, hZb, hA⟩
  have h₂ := h₁.addLive_pol hX hZ
    (fun z hz => Finset.mem_singleton.mp hz ▸ not_mem_allLifetimes_swap hα'₀)
    (fun z hz => Finset.mem_singleton.mp hz ▸ not_mem_allLifetimes_swap hα'₁)
  have he₀ := layout_swap hD hw₀ hc₀ hα₀ hα'₀
  have he₁ := layout_swap hD hw₁ hc₁ hα₁ hα'₁
  have hw₀' : (τ₀.substLifetimes σ).WellFormedL D Δ.toBC := by
    rw [BC.Value.substLifetimes_eq_mapOpt]
    exact (BC.Value.WellFormedL.mapOptLifetimes_iff hD τ₀ _ hc₀).mpr hw₀
  have hw₁' : (τ₁.substLifetimes σ).WellFormedL D Δ.toBC := by
    rw [BC.Value.substLifetimes_eq_mapOpt]
    exact (BC.Value.WellFormedL.mapOptLifetimes_iff hD τ₁ _ hc₁).mpr hw₁
  have hl₀ := ((he₀.subtypeRecV hD Δ.toBC (Γ'.toLftCtx) ∅ hc₀ (by lcv_close) hw₀ hw₀').1).toSharedRec
    hD hw₀
  have hl₁ := ((he₁.subtypeRecV hD Δ.toBC (Γ'.toLftCtx) ∅ hc₁ (by lcv_close) hw₁ hw₁').2).toSharedRec
    hD hw₁'
  exact .transRule (SharedSubtypeMixed.of_bc_pm hl₀) (.transRule h₂ (SharedSubtypeMixed.of_bc_pm hl₁))

/-- `SubtypeMixed.addLive_lft_pm_prot` protected in the reading context (`±` version of
    `SubtypeMixed.addLive_lft`). -/
theorem SubtypeMixed.addLive_lft_pm {D : BC.DeclCtx} (hD : D.WellFormed) {Δ : TyVarCtx}
    {Γ Γ' : LftCtx} {G : Finset BC.Lifetime} {Α : BC.LftSet} {τ₀ τ₁ : BC.Value}
    {α : BC.Lifetime} (h : SubtypeMixed D Δ Γ G (.pm Γ) Α τ₀ τ₁)
    (hΓ' : Γ'.toLftCtx = Γ.toLftCtx.addLive α)
    (hα : α ∉ Γ.toLftCtx.lifetimes) (hαG : α ∉ G) (hα₀ : α ∉ τ₀.lifetimes)
    (hα₁ : α ∉ τ₁.lifetimes) (hαA : α ∉ Α.lifetimes)
    (hw₀ : τ₀.WellFormedL D Δ.toBC) (hc₀ : τ₀.Closed)
    (hA : AnchorT Γ Γ' := by anchorT_tac) :
    SubtypeMixed D Δ Γ' G (.pm Γ') Α τ₀ τ₁ :=
  h.addLive_lft_pm_prot hD hΓ' hΓ' hα hα hαG hα₀ hα₁ hαA hw₀ hc₀ hA

/-- Retargeting the enclosing shared-loan set of a mixed subtyping at `±`. -/
theorem SubtypeMixed.retarget_alpha_pm {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ Γ_b : LftCtx}
    {G : Finset BC.Lifetime} {Α Α' : BC.LftSet} {τ τ' : BC.Value}
    (h : SubtypeMixed D Δ Γ G (.pm Γ_b) Α τ τ')
    (hΑ : ∀ β ∈ Α, LftDead Γ.toLftCtx β ∨ ∃ γ ∈ Α', LftLe Γ.toLftCtx β γ) :
    SubtypeMixed D Δ Γ G (.pm Γ_b) Α' τ τ' :=
  h.retarget_alpha_pol hΑ

end BorrowCheck.LLBCA

end
