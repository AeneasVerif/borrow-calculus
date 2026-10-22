module

public import BorrowCheck.BC.Proofs.SubtypingRename
public import BorrowCheck.BC.Proofs.SubtypingCollapse

@[expose] public section

open scoped Classical

/-!
# Properties of BC subtyping: context weakening and `Α` relaxation

Continues `SubtypingBase`: monotonicity of the subtyping judgements in the
lifetime context (`SharedSubtype.mono`, `Subtype.mono`, `Forgettable.mono`),
relaxing the enclosing shared-loan set `Α`, and inverting derivations whose
target has a boxed shape (`Subtype.box_right_peel`). The function-pointer
cases of weakening choose lifetimes fresh for the weakened context
(`SharedSubtype.fnPtr_of_ctxLe`).
-/

namespace BorrowCheck.BC

/-- Proven together: the two judgements are mutually defined. -/
private theorem subtypeBlock_mono {D : DeclCtx} {Δ : TyVarCtx} :
    (∀ {Γ : LftCtx} {v₀ v₁ : Value} (h : SharedSubtype D Δ Γ v₀ v₁),
      (fun Γ v₀ v₁ _ => ∀ Γ', Ctx.Le Γ Γ' → SharedSubtype D Δ Γ' v₀ v₁) Γ v₀ v₁ h) ∧
    (∀ {Γ : LftCtx} {Α : LftSet} {v₀ v₁ : Value} (h : Subtype D Δ Γ Α v₀ v₁),
      (fun Γ Α v₀ v₁ _ => ∀ Γ', Ctx.Le Γ Γ' → Subtype D Δ Γ' Α v₀ v₁) Γ Α v₀ v₁ h) := by
  refine ⟨@SharedSubtype.rec D Δ
      (fun Γ v₀ v₁ _ => ∀ Γ', Ctx.Le Γ Γ' → SharedSubtype D Δ Γ' v₀ v₁)
      (fun Γ p τ τ' _ => ∀ Γ', Ctx.Le Γ Γ' → SharedSubtypeV D Δ Γ' p τ τ')
      (fun Γ Α v₀ v₁ _ => ∀ Γ', Ctx.Le Γ Γ' → Subtype D Δ Γ' Α v₀ v₁)
      (fun Γ p τ τ' _ => ∀ Γ', Ctx.Le Γ Γ' → SubtypeV D Δ Γ' p τ τ')
      (fun Γ Α inside v _ =>
      ∀ Γ', Ctx.Le Γ Γ' → Forgettable D Δ Γ' Α inside v)
      ?sRefl ?sTransRule ?sLiteralValue ?sMutBorrow ?sShrBorrow ?sMutLoan ?sShrLoan
      ?sResBorrow ?sResBorrowActivate ?sResBorrowRight ?sResLoan ?sResLoanActivate
      ?sResLoanDeadRight ?sBox ?sTuple ?sBot ?sMutLoanDeadLeft ?sShrLoanLeft
      ?sMutLoanRight ?sShrLoanRight ?sAdt ?sCons ?sConsAdt ?sAdtStruct ?sFnPtr
      ?sSymbolicElim ?sSymbolicSubtype ?sIfThenElse ?sCovariant ?sContravariant
      ?sInvariant ?refl ?transRule ?literalValue ?mutBorrow ?shrBorrow ?mutLoan
      ?shrLoan ?resBorrow ?resBorrowActivate ?resBorrowRight ?resLoan ?resLoanActivate
      ?resLoanDeadRight ?shrLoanSubsumed ?box ?tuple ?bot ?mutLoanDeadLeft
      ?shrLoanDeadLeft ?mutLoanRight ?mutLoanSame ?shrLoanRight ?adt ?cons ?consAdt
      ?adtStruct ?fnPtr ?symbolicElim ?symbolicSubtype ?ifThenElse ?covariant
      ?contravariant ?invariant ?fVar ?fBox ?fTuple ?fLit ?fMutBorrow ?fShrBorrow
      ?fMutLoan ?fShrLoan ?fResBorrow ?fResLoan ?fAdt ?fCons ?fStruct ?fBot ?fFnPtr
      ?fSymbolic ?fIfThenElse,
    @Subtype.rec D Δ
      (fun Γ v₀ v₁ _ => ∀ Γ', Ctx.Le Γ Γ' → SharedSubtype D Δ Γ' v₀ v₁)
      (fun Γ p τ τ' _ => ∀ Γ', Ctx.Le Γ Γ' → SharedSubtypeV D Δ Γ' p τ τ')
      (fun Γ Α v₀ v₁ _ => ∀ Γ', Ctx.Le Γ Γ' → Subtype D Δ Γ' Α v₀ v₁)
      (fun Γ p τ τ' _ => ∀ Γ', Ctx.Le Γ Γ' → SubtypeV D Δ Γ' p τ τ')
      (fun Γ Α inside v _ =>
      ∀ Γ', Ctx.Le Γ Γ' → Forgettable D Δ Γ' Α inside v)
      ?sRefl ?sTransRule ?sLiteralValue ?sMutBorrow ?sShrBorrow ?sMutLoan ?sShrLoan
      ?sResBorrow ?sResBorrowActivate ?sResBorrowRight ?sResLoan ?sResLoanActivate
      ?sResLoanDeadRight ?sBox ?sTuple ?sBot ?sMutLoanDeadLeft ?sShrLoanLeft
      ?sMutLoanRight ?sShrLoanRight ?sAdt ?sCons ?sConsAdt ?sAdtStruct ?sFnPtr
      ?sSymbolicElim ?sSymbolicSubtype ?sIfThenElse ?sCovariant ?sContravariant
      ?sInvariant ?refl ?transRule ?literalValue ?mutBorrow ?shrBorrow ?mutLoan
      ?shrLoan ?resBorrow ?resBorrowActivate ?resBorrowRight ?resLoan ?resLoanActivate
      ?resLoanDeadRight ?shrLoanSubsumed ?box ?tuple ?bot ?mutLoanDeadLeft
      ?shrLoanDeadLeft ?mutLoanRight ?mutLoanSame ?shrLoanRight ?adt ?cons ?consAdt
      ?adtStruct ?fnPtr ?symbolicElim ?symbolicSubtype ?ifThenElse ?covariant
      ?contravariant ?invariant ?fVar ?fBox ?fTuple ?fLit ?fMutBorrow ?fShrBorrow
      ?fMutLoan ?fShrLoan ?fResBorrow ?fResLoan ?fAdt ?fCons ?fStruct ?fBot ?fFnPtr
      ?fSymbolic ?fIfThenElse⟩
  case sLiteralValue => intros; exact .literalValue (by assumption) (by assumption)
  case sSymbolicElim => intros; exact .symbolicElim (by assumption) (by assumption)
  case sSymbolicSubtype =>
      intros; rename_i he₀ he₁ h ih Γ' hΓ
      exact .symbolicSubtype he₀ he₁ (ih Γ' hΓ)
  case sIfThenElse =>
      intros; rename_i he₀ he₁ h₀ h₁ ih₀ ih₁ Γ' hΓ
      exact .ifThenElse he₀ he₁ (ih₀ Γ' hΓ) (ih₁ Γ' hΓ)
  case sRefl => intros; rename_i heq _ hle; exact SharedSubtype.refl heq
  case sResLoan =>
      intros; rename_i he₀ he₁ hα hβ hp hwp _ _ ihc ihf _ hΓ
      exact .resLoan he₀ he₁ (hΓ.lftLe hα) (hΓ.lftLe hβ) hp hwp (ihc _ hΓ) (ihf _ hΓ)
  case sResBorrow =>
      intros; rename_i he₀ he₁ hα hβ _ _ hwf ihp ihf _ hΓ
      exact .resBorrow he₀ he₁ (hΓ.lftLe hα) (hΓ.lftLe hβ) (ihp _ hΓ) (ihf _ hΓ) hwf
  case sResLoanActivate =>
      intros; rename_i he₀ he₁ hd hpc hcf _ hΓ
      exact .resLoanActivate he₀ he₁ (hΓ.lftDead hd) hpc hcf
  case sResBorrowActivate =>
      intros; rename_i he₀ he₁ hd _ hΓ
      exact .resBorrowActivate he₀ he₁ (hΓ.lftDead hd)
  case sResLoanDeadRight =>
      intros; rename_i he₀ he₁ hd hpc hcf hwp hwc _ hΓ
      exact .resLoanDeadRight he₀ he₁ (hΓ.lftDead hd) hpc hcf hwp hwc
  case sResBorrowRight =>
      intros; rename_i he₀ he₁ _ _
      exact .resBorrowRight he₀ he₁
  case sTransRule =>
      intros; rename_i ih₀ ih₁ _ hΓ
      exact .transRule (ih₀ _ hΓ) (ih₁ _ hΓ)
  case sMutBorrow =>
      intros; rename_i he0 he1 hle _ hwf _ ihp ihc _ hΓ
      exact SharedSubtype.mutBorrow he0 he1 (hΓ.lftLe hle) (ihp _ hΓ) hwf (ihc _ hΓ)
  case sShrBorrow =>
      intros; rename_i he0 he1 hlt _ ih _ hΓ
      exact SharedSubtype.shrBorrow he0 he1 (hΓ.lftLe hlt) (ih _ hΓ)
  case sMutLoan =>
      intros; rename_i he0 he1 hlt _ ih _ hΓ
      exact SharedSubtype.mutLoan he0 he1 (hΓ.lftLe hlt) (ih _ hΓ)
  case sShrLoan =>
      intros; rename_i he0 he1 _ ih _ hΓ
      exact SharedSubtype.shrLoan he0 he1 (ih _ hΓ)
  case sBox =>
      intros; rename_i he0 he1 _ ih _ hΓ
      exact SharedSubtype.box he0 he1 (ih _ hΓ)
  case sTuple =>
      intros; rename_i he0 he1 hlen _ ih _ hΓ
      exact SharedSubtype.tuple he0 he1 hlen (fun i hi => ih i hi _ hΓ)
  case sBot =>
      intros; rename_i he0 he1 hcompat hwf _ _
      exact SharedSubtype.bot he0 he1 hcompat hwf
  case sMutLoanDeadLeft =>
      intros; rename_i he0 he1 hdead _ ih _ hΓ
      exact SharedSubtype.mutLoanDeadLeft he0 he1 (hΓ.lftDead hdead) (ih _ hΓ)
  case sShrLoanLeft =>
      intros; rename_i he0 he1 _ ih _ hΓ
      exact SharedSubtype.shrLoanLeft he0 he1 (ih _ hΓ)
  case sMutLoanRight =>
      intros; rename_i he0 he1 _ ih _ hΓ
      exact SharedSubtype.mutLoanRight he0 he1 (ih _ (hΓ.kill _))
  case sShrLoanRight =>
      intros; rename_i he0 he1 _ ih _ hΓ
      exact SharedSubtype.shrLoanRight he0 he1 (ih _ hΓ)
  case sAdt =>
      intros
      rename_i he0 he1 hd hlenα hlft hlenτ _ hcontra hcall ihs _ hΓ
      exact SharedSubtype.adt he0 he1 hd hlenα
        (fun i hi => LftComp.mono hΓ (hlft i hi))
        hlenτ (fun j hj => ihs j hj _ hΓ) hcontra hcall
  case sCons =>
      intros; rename_i he0 he1 hlenτ hargs hwf hlenυ _ ihυ _ hΓ
      exact SharedSubtype.cons he0 he1 hlenτ hargs hwf hlenυ (fun k hk => ihυ k hk _ hΓ)
  case sConsAdt =>
      intros; rename_i he0 he1 hd hlenα hlenτ hargs hcs hwf' hn hfields hlenυ _ ihυ _ hΓ
      exact SharedSubtype.consAdt he0 he1 hd hlenα hlenτ hargs
        (fun j hj hcj => (hcs j hj hcj)) hwf' hn hfields hlenυ
        (fun k hk => ihυ k hk _ hΓ)
  case sAdtStruct =>
      intros
      rename_i he0 he1 hd hlenα hone hlenτ hargs hcall hwf hwf' hfields hlenυ _ ihυ _ hΓ
      exact SharedSubtype.adtStruct he0 he1 hd hlenα hone hlenτ hargs hcall hwf hwf' hfields hlenυ
        (fun k hk => ihυ k hk _ hΓ)
  case sCovariant => intros; rename_i _ ih _ hΓ; exact .covariant (ih _ hΓ)
  case sContravariant => intros; rename_i _ ih _ hΓ; exact .contravariant (ih _ hΓ)
  case sInvariant =>
      intros; rename_i _ _ ih ih' _ hΓ
      exact .invariant (ih _ hΓ) (ih' _ hΓ)
  case sFnPtr =>
      intro Γ Γ_fb Γ' Γ₃ v₀ v₁ γ δ n n' C C' τs τs' τ τ' βs ιs hcs hcs' hwf' hγ hΓ_fb hv₀ hv₁ hlen
        hfr hC' hΓ' hδ hΓ₃ hιlen hιlive hC hsat _ _ ihargs ihret Γ'' hle
      subst hΓ_fb hΓ' hΓ₃
      exact SharedSubtype.fnPtr_of_ctxLe hle hcs hcs' hwf' hγ hv₀ hv₁ hlen hfr hC' hδ hιlen hιlive hC
        hsat ihargs ihret
  case literalValue => intros; exact .literalValue (by assumption) (by assumption)
  case symbolicElim => intros; exact .symbolicElim (by assumption) (by assumption)
  case symbolicSubtype =>
      intros; rename_i he₀ he₁ h ih Γ' hΓ
      exact .symbolicSubtype he₀ he₁ (ih Γ' hΓ)
  case ifThenElse =>
      intros; rename_i he₀ he₁ h₀ h₁ ih₀ ih₁ Γ' hΓ
      exact .ifThenElse he₀ he₁ (ih₀ Γ' hΓ) (ih₁ Γ' hΓ)
  case fSymbolic => intros; exact .symbolic (by assumption)
  case fIfThenElse =>
      intros; rename_i hv h₀ h₁ ih₀ ih₁ Γ' hΓ
      exact .ifThenElse hv (ih₀ Γ' hΓ) (ih₁ Γ' hΓ)
  case refl => intros; rename_i he₀ _ _; exact .refl he₀
  case resLoan =>
      intros; rename_i he₀ he₁ hα hβ _ hwp _ _ ihp ihc ihf _ hΓ
      exact .resLoan he₀ he₁ (hΓ.lftLe hα) (hΓ.lftLe hβ)
        (ihp _ hΓ) hwp ((ihc _ hΓ).change_alpha (LftSet.filterLe_ctxLe hΓ)) (ihf _ hΓ)
  case resBorrow =>
      intros; rename_i he₀ he₁ hα hβ _ _ hwf ihp ihf _ hΓ
      exact .resBorrow he₀ he₁ (hΓ.lftLe hα) (hΓ.lftLe hβ)
        ((ihp _ hΓ).change_alpha (LftSet.filterLe_ctxLe hΓ)) (ihf _ hΓ) hwf
  case resLoanActivate =>
      intros; rename_i he₀ he₁ hd hcf _ ih _ hΓ
      exact .resLoanActivate he₀ he₁ (hΓ.lftDead hd) hcf (ih _ hΓ)
  case resBorrowActivate =>
      intros; rename_i he₀ he₁ hd _ hΓ
      exact .resBorrowActivate he₀ he₁ (hΓ.lftDead hd)
  case resLoanDeadRight =>
      intros; rename_i he₀ he₁ hd hpc hcf hwp hwc _ hΓ
      exact .resLoanDeadRight he₀ he₁ (hΓ.lftDead hd) hpc hcf hwp hwc
  case resBorrowRight =>
      intros; rename_i he₀ he₁ _ _
      exact .resBorrowRight he₀ he₁
  case fResLoan =>
      intros; rename_i hv _ _ ihc ihf _ hΓ
      exact .resLoan hv (ihc _ hΓ) (ihf _ hΓ)
  case fResBorrow =>
      intros; rename_i hv _ ih _ hΓ
      exact .resBorrow hv (ih _ hΓ)
  case transRule =>
      intros; rename_i ih₀ ih₁ _ hΓ
      exact .transRule (ih₀ _ hΓ) (ih₁ _ hΓ)
  case mutBorrow =>
      intros; rename_i he0 he1 hle _ hwf _ ihp ihc _ hΓ
      exact .mutBorrow he0 he1 (hΓ.lftLe hle) (ihp _ hΓ) hwf
        ((ihc _ hΓ).change_alpha (LftSet.filterLe_ctxLe hΓ))
  case shrBorrow =>
      intros; rename_i he0 he1 hle _ ihs _ hΓ
      exact .shrBorrow he0 he1 (hΓ.lftLe hle) (ihs _ hΓ)
  case mutLoan =>
      intros; rename_i he0 he1 hle _ ih _ hΓ
      exact .mutLoan he0 he1 (hΓ.lftLe hle) (ih _ hΓ)
  case shrLoan =>
      intros; rename_i he0 he1 hle _ ih _ hΓ
      exact .shrLoan he0 he1 (hΓ.lftLe hle) (ih _ hΓ)
  case shrLoanSubsumed =>
      intros; rename_i he0 he1 hmem hle _ ih _ hΓ
      exact .shrLoanSubsumed he0 he1 hmem (hΓ.lftLe hle) (ih _ hΓ)
  case box =>
      intros; rename_i he0 he1 _ ih _ hΓ
      exact .box he0 he1 (ih _ hΓ)
  case tuple =>
      intros; rename_i he0 he1 hlen _ ih _ hΓ
      exact .tuple he0 he1 hlen (fun i hi => ih i hi _ hΓ)
  case bot =>
      intros; rename_i he0 he1 _ hcompat hwf ih _ hΓ
      exact .bot he0 he1 (ih _ hΓ) hcompat hwf
  case mutLoanDeadLeft =>
      intros; rename_i he0 he1 hdead _ ih _ hΓ
      exact .mutLoanDeadLeft he0 he1 (hΓ.lftDead hdead) (ih _ hΓ)
  case shrLoanDeadLeft =>
      intros; rename_i he0 he1 hdead _ ih _ hΓ
      exact .shrLoanDeadLeft he0 he1 (hΓ.lftDead hdead) (ih _ hΓ)
  case mutLoanRight =>
      intros; rename_i he0 he1 _ _ ih ihf _ hΓ
      exact .mutLoanRight he0 he1 (ih _ (hΓ.kill _)) (ihf _ hΓ)
  case mutLoanSame =>
      intros; rename_i he0 he1 _ ih _ hΓ
      exact .mutLoanSame he0 he1 (ih _ hΓ)
  case shrLoanRight =>
      intros; rename_i he0 he1 _ ih _ hΓ
      exact .shrLoanRight he0 he1 (ih _ hΓ)
  case adt =>
      intros
      rename_i he0 he1 hd hlenα hlft hlenτ _ hcontra hcall ih _ hΓ
      exact .adt he0 he1 hd hlenα
        (fun i hi => LftComp.mono hΓ (hlft i hi))
        hlenτ (fun j hj => ih j hj _ hΓ) hcontra hcall
  case cons =>
      intros; rename_i he0 he1 hlenτ hargs hwf hlenυ _ ihυ _ hΓ
      exact .cons he0 he1 hlenτ hargs hwf hlenυ (fun k hk => ihυ k hk _ hΓ)
  case consAdt =>
      intros; rename_i he0 he1 hd hlenα hlenτ hargs hcs hwf' hn hfields hlenυ _ ihυ _ hΓ
      exact .consAdt he0 he1 hd hlenα hlenτ hargs
        (fun j hj hcj => (hcs j hj hcj)) hwf' hn hfields hlenυ
        (fun k hk => ihυ k hk _ hΓ)
  case adtStruct =>
      intros
      rename_i he0 he1 hd hlenα hone hlenτ hargs hcall hwf hwf' hfields hlenυ _ ihυ _ hΓ
      exact .adtStruct he0 he1 hd hlenα hone hlenτ hargs hcall hwf hwf' hfields hlenυ
        (fun k hk => ihυ k hk _ hΓ)
  case covariant => intros; rename_i _ ih _ hΓ; exact .covariant (ih _ hΓ)
  case contravariant => intros; rename_i _ ih _ hΓ; exact .contravariant (ih _ hΓ)
  case invariant =>
      intros; rename_i _ _ ih ih' _ hΓ
      exact .invariant (ih _ hΓ) (ih' _ hΓ)
  case fVar => intros; rename_i hv hconstraint _ _; exact .var hv hconstraint
  case fBox => intros; rename_i hv _ ih _ hΓ; exact .box hv (ih _ hΓ)
  case fTuple =>
      intros; rename_i hv _ ih _ hΓ
      exact .tuple hv (fun i hi => ih i hi _ hΓ)
  case fLit => intros; rename_i hv _ _; exact .lit hv
  case fMutBorrow =>
      intros; rename_i hv _ _ ihs ihc _ hΓ
      exact .mutBorrow hv (ihs _ (hΓ.kill _)) (ihc _ hΓ)
  case fShrBorrow => intros; rename_i hv _ _; exact .shrBorrow hv
  case fMutLoan =>
      intros; rename_i hv _ hallow ih _ hΓ
      exact .mutLoan hv (ih _ hΓ) (hallow.imp_right hΓ.lftDead)
  case fShrLoan =>
      intros; rename_i hv _ hallow ih _ hΓ
      refine .shrLoan hv (ih _ hΓ) (hallow.imp_right ?_)
      rintro (hdead | ⟨γ, hγ, hle⟩)
      · exact Or.inl (hΓ.lftDead hdead)
      · exact Or.inr ⟨γ, hγ, hΓ.lftLe hle⟩
  case fAdt =>
      intros; rename_i hv hd hlenα hlenτ hlft _ ih _ hΓ
      exact .adt hv hd hlenα hlenτ (hlft.mono hΓ)
        (fun j hj hvar => ih j hj hvar _ hΓ)
  case fCons =>
      intros; rename_i hv hd hlenτ hn hlenυ _ ih _ hΓ
      exact .cons hv hd hlenτ hn hlenυ (fun k hk => ih k hk _ hΓ)
  case fStruct =>
      intros; rename_i hv hd hlenα hlenτ hone hτf _ ih _ hΓ
      exact .struct hv hd hlenα hlenτ hone hτf (fun k hk => ih k hk _ hΓ)
  case fBot => intros; rename_i hv _ _; exact .bot hv
  case fnPtr =>
      intro Γ Γ_fb Γ' Γ₃ Α v₀ v₁ γ δ n n' C C' τs τs' τ τ' βs ιs hcs hcs' hwf' hγ hΓ_fb hv₀ hv₁
        hlen hfr hC' hΓ' hδ hΓ₃ hιlen hιlive hC hsat _ _ ihargs ihret Γ'' hle
      subst hΓ_fb hΓ' hΓ₃
      exact Subtype.fnPtr_of_ctxLe hle hcs hcs' hwf' hγ hv₀ hv₁ hlen hfr hC' hδ hιlen hιlive hC
        hsat ihargs ihret
  case fFnPtr => intros; exact .fnPtr (by assumption)

/-- Shared subtyping is preserved by context weakening. -/
theorem SharedSubtype.mono {D : DeclCtx} {Δ : TyVarCtx} {Γ Γ' : LftCtx} {v₀ v₁ : Value}
    (hΓΓ' : Ctx.Le Γ Γ') (h : SharedSubtype D Δ Γ v₀ v₁) : SharedSubtype D Δ Γ' v₀ v₁ := by
  exact subtypeBlock_mono.1 h Γ' hΓΓ'

/-- Subtyping is preserved by context weakening. -/
theorem Subtype.mono {D : DeclCtx} {Δ : TyVarCtx} {Γ Γ' : LftCtx} {Α : LftSet} {v₀ v₁ : Value}
    (hΓΓ' : Ctx.Le Γ Γ') (h : Subtype D Δ Γ Α v₀ v₁) : Subtype D Δ Γ' Α v₀ v₁ := by
  exact subtypeBlock_mono.2 h Γ' hΓΓ'

theorem SharedSubtype.kill_mono {D : DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx}
    {v₀ v₁ : Value} (α : Option Lifetime)
    (h : SharedSubtype D Δ Γ v₀ v₁) :
    SharedSubtype D Δ (Γ.kill α) v₀ v₁ :=
  h.mono (Ctx.Le.kill_self Γ α)

private theorem SharedSubtype.killSet_mono {D : DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx}
    {v₀ v₁ : Value} (Alpha : Finset Lifetime)
    (h : SharedSubtype D Δ Γ v₀ v₁) :
    SharedSubtype D Δ (Γ.killSet Alpha) v₀ v₁ :=
  h.mono (Ctx.Le.killSet_self Γ Alpha)


/-- Forgettability is preserved by context weakening. -/
theorem Forgettable.mono {D : DeclCtx} {Δ : TyVarCtx} {Γ Γ' : LftCtx} {Α : LftSet}
    {inside : Bool} {v : Value}
    (hΓΓ' : Ctx.Le Γ Γ') (h : Forgettable D Δ Γ Α inside v) :
    Forgettable D Δ Γ' Α inside v := by
  refine Forgettable.recSub
    (motive_1 := fun _ _ _ _ _ => True)
    (motive_2 := fun _ _ _ _ _ => True)
    (motive_3 := fun Γ Α inside v _ =>
      ∀ Γ', Ctx.Le Γ Γ' → Forgettable D Δ Γ' Α inside v)
    ?refl ?transRule ?literalValue ?mutBorrow ?shrBorrow ?mutLoan ?shrLoan
    ?resBorrow ?resBorrowActivate ?resBorrowRight
    ?resLoan ?resLoanActivate ?resLoanDeadRight ?shrLoanSubsumed
    ?box ?tuple ?bot
    ?mutLoanDeadLeft ?shrLoanDeadLeft
    ?mutLoanRight ?mutLoanSame ?shrLoanRight ?adt ?cons ?consAdt ?adtStruct ?fnPtr
    ?symbolicElim ?symbolicSubtype ?ifThenElse
    ?covariant ?contravariant ?invariant
    ?fVar ?fBox ?fTuple ?fLit ?fMutBorrow ?fShrBorrow
    ?fMutLoan ?fShrLoan ?fResBorrow ?fResLoan ?fAdt ?fCons ?fStruct ?fBot ?fFnPtr
    ?fSymbolic ?fIfThenElse h Γ' hΓΓ'
  case literalValue => intros; trivial
  case symbolicElim => intros; trivial
  case symbolicSubtype => intros; trivial
  case ifThenElse => intros; trivial
  case fSymbolic => intros; exact .symbolic (by assumption)
  case fIfThenElse =>
      intros; rename_i hv h₀ h₁ ih₀ ih₁ Γ' hΓ
      exact .ifThenElse hv (ih₀ Γ' hΓ) (ih₁ Γ' hΓ)
  case refl => intros; trivial
  case resLoan => intros; trivial
  case resBorrow => intros; trivial
  case resLoanActivate => intros; trivial
  case resBorrowActivate => intros; trivial
  case resLoanDeadRight => intros; trivial
  case resBorrowRight => intros; trivial
  case fResLoan =>
      intros; rename_i hv _ _ ihc ihf _ hΓ
      exact .resLoan hv (ihc _ hΓ) (ihf _ hΓ)
  case fResBorrow =>
      intros; rename_i hv _ ih _ hΓ
      exact .resBorrow hv (ih _ hΓ)
  case transRule => intros; trivial
  case mutBorrow => intros; trivial
  case shrBorrow => intros; trivial
  case mutLoan => intros; trivial
  case shrLoan => intros; trivial
  case shrLoanSubsumed => intros; trivial
  case box => intros; trivial
  case tuple => intros; trivial
  case bot => intros; trivial
  case mutLoanDeadLeft => intros; trivial
  case shrLoanDeadLeft => intros; trivial
  case mutLoanRight => intros; trivial
  case mutLoanSame => intros; trivial
  case shrLoanRight => intros; trivial
  case adt => intros; trivial
  case cons => intros; trivial
  case consAdt => intros; trivial
  case adtStruct => intros; trivial
  case covariant => intros; trivial
  case contravariant => intros; trivial
  case invariant => intros; trivial
  case fVar => intros; rename_i hv hconstraint _ _; exact .var hv hconstraint
  case fBox => intros; rename_i hv _ ih _ hΓ; exact .box hv (ih _ hΓ)
  case fTuple =>
      intros; rename_i hv _ ih _ hΓ
      exact .tuple hv (fun i hi => ih i hi _ hΓ)
  case fLit => intros; rename_i hv _ _; exact .lit hv
  case fMutBorrow =>
      intros; rename_i hv hsub _ _ ihc _ hΓ
      exact .mutBorrow hv (hsub.mono (hΓ.kill _)) (ihc _ hΓ)
  case fShrBorrow => intros; rename_i hv _ _; exact .shrBorrow hv
  case fMutLoan =>
      intros; rename_i hv _ hallow ih _ hΓ
      exact .mutLoan hv (ih _ hΓ) (hallow.imp_right hΓ.lftDead)
  case fShrLoan =>
      intros; rename_i hv _ hallow ih _ hΓ
      refine .shrLoan hv (ih _ hΓ) (hallow.imp_right ?_)
      rintro (hdead | ⟨γ, hγ, hle⟩)
      · exact Or.inl (hΓ.lftDead hdead)
      · exact Or.inr ⟨γ, hγ, hΓ.lftLe hle⟩
  case fAdt =>
      intros; rename_i hv hd hlenα hlenτ hlft _ ih _ hΓ
      exact .adt hv hd hlenα hlenτ (hlft.mono hΓ)
        (fun j hj hvar => ih j hj hvar _ hΓ)
  case fCons =>
      intros; rename_i hv hd hlenτ hn hlenυ _ ih _ hΓ
      exact .cons hv hd hlenτ hn hlenυ (fun k hk => ih k hk _ hΓ)
  case fStruct =>
      intros; rename_i hv hd hlenα hlenτ hone hτf _ ih _ hΓ
      exact .struct hv hd hlenα hlenτ hone hτf (fun k hk => ih k hk _ hΓ)
  case fBot => intros; rename_i hv _ _; exact .bot hv
  case fFnPtr => intros; rename_i hv _ _; exact .fnPtr hv
  case fnPtr => intros; trivial

theorem Subtype.kill_mono {D : DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx} {Α : LftSet}
    {v₀ v₁ : Value} (α : Option Lifetime)
    (h : Subtype D Δ Γ Α v₀ v₁) :
    Subtype D Δ (Γ.kill α) Α v₀ v₁ :=
  h.mono (Ctx.Le.kill_self Γ α)

private theorem Subtype.killSet_mono {D : DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx} {Α : LftSet}
    {v₀ v₁ : Value} (Alpha : Finset Lifetime)
    (h : Subtype D Δ Γ Α v₀ v₁) :
    Subtype D Δ (Γ.killSet Alpha) Α v₀ v₁ :=
  h.mono (Ctx.Le.killSet_self Γ Alpha)

/-- **Weakening in `Α`.** Enlarging the set of enclosing target-side shared
    loans can only add derivations. -/
theorem Subtype.mono_alpha {D : DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx}
    {Α Α' : LftSet} {v₀ v₁ : Value}
    (h : Subtype D Δ Γ Α v₀ v₁) (hsub : Α ⊆ Α') :
    Subtype D Δ Γ Α' v₀ v₁ :=
  h.change_alpha (fun _ hβ => Or.inl (hsub hβ))

/-- A derivation with no enclosing shared loan is a derivation at any `Α`. -/
theorem Subtype.of_empty_alpha {D : DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx}
    {Α : LftSet} {v₀ v₁ : Value}
    (h : Subtype D Δ Γ ∅ v₀ v₁) :
    Subtype D Δ Γ Α v₀ v₁ :=
  h.mono_alpha (Finset.empty_subset Α)

/-- A derivation all of whose enclosing shared loans are dead collapses to a
    derivation at `∅`: `Subtype-SharedLoan-Subsumed` at a dead lifetime is
    already covered by `Subtype-SharedLoan-Dead-Left`. -/
theorem Subtype.to_empty_alpha {D : DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx}
    {Α : LftSet} {v₀ v₁ : Value}
    (h : Subtype D Δ Γ Α v₀ v₁) (hdead : ∀ β ∈ Α, LftDead Γ β) :
    Subtype D Δ Γ ∅ v₀ v₁ :=
  h.change_alpha (fun β hβ => Or.inr (hdead β hβ))

/-- **Relaxing the enclosing shared-loan set upwards.** Every lifetime of `Α`
    may be replaced by a longer one. `Α` is only ever tested *positively*, by
    `Subtype-SharedLoan-Subsumed`, whose premise `α? ≤ β?` composes with
    `β? ≤ β'?`; no rule tests it negatively.

    This is what lets the header transport rebuild `Subtype-SharedLoan` and
    `Subtype-SharedLoan-Right` once the *target*-side loan lifetime has moved
    from `σ(ℓ)` to `σ'(ℓ)`: the induction hypothesis sits at the old lifetime,
    the rebuilt rule needs the new one, and the header's own `LftComp` premise
    relates the two. -/
theorem Subtype.relax_alpha {D : DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx}
    {Α Α' : LftSet} {v₀ v₁ : Value}
    (h : Subtype D Δ Γ Α v₀ v₁)
    (hΑ : ∀ β ∈ Α, ∃ β' ∈ Α', LftLe Γ β β') :
    Subtype D Δ Γ Α' v₀ v₁ := by
  refine Subtype.recSub
    (motive_1 := fun Γ Α v₀ v₁ _ =>
      ∀ Α' : LftSet, (∀ β ∈ Α, ∃ β' ∈ Α', LftLe Γ β β') → Subtype D Δ Γ Α' v₀ v₁)
    (motive_2 := fun _ _ _ _ _ => True)
    (motive_3 := fun _ _ _ _ _ => True)
    ?refl ?transRule ?literalValue ?mutBorrow ?shrBorrow ?mutLoan ?shrLoan
    ?resBorrow ?resBorrowActivate ?resBorrowRight
    ?resLoan ?resLoanActivate ?resLoanDeadRight ?shrLoanSubsumed
    ?box ?tuple ?bot
    ?mutLoanDeadLeft ?shrLoanDeadLeft
    ?mutLoanRight ?mutLoanSame ?shrLoanRight ?adt ?cons ?consAdt ?adtStruct ?fnPtr
    ?symbolicElim ?symbolicSubtype ?ifThenElse
    ?covariant ?contravariant ?invariant
    ?fVar ?fBox ?fTuple ?fLit ?fMutBorrow ?fShrBorrow
    ?fMutLoan ?fShrLoan ?fResBorrow ?fResLoan ?fAdt ?fCons ?fStruct ?fBot ?fFnPtr
    ?fSymbolic ?fIfThenElse h Α' hΑ
  case literalValue => intros; exact .literalValue (by assumption) (by assumption)
  case symbolicElim => intros; exact .symbolicElim (by assumption) (by assumption)
  case symbolicSubtype =>
      intros; rename_i he₀ he₁ h ih Α'' hΑ''
      exact .symbolicSubtype he₀ he₁ (ih Α'' hΑ'')
  case ifThenElse =>
      intros; rename_i he₀ he₁ h₀ h₁ ih₀ ih₁ Α'' hΑ''
      exact .ifThenElse he₀ he₁ (ih₀ Α'' hΑ'') (ih₁ Α'' hΑ'')
  case fSymbolic => intros; trivial
  case fIfThenElse => intros; trivial
  case refl => intros; rename_i he₀ _ _; exact .refl he₀
  case resLoan =>
      intros; rename_i he₀ he₁ hα hβ hp hwf _ _ _ ihc ihf Α'' hΑ''
      exact .resLoan he₀ he₁ hα hβ hp hwf (ihc _ (LftSet.filterLe_relax hΑ''))
        (ihf Α'' hΑ'')
  case resBorrow =>
      intros; rename_i he₀ he₁ hα hβ _ hf hwf ihp _ Α'' hΑ''
      exact .resBorrow he₀ he₁ hα hβ (ihp _ (LftSet.filterLe_relax hΑ'')) hf hwf
  case resLoanActivate =>
      intros; rename_i he₀ he₁ hd hcf hf _ _ _
      exact .resLoanActivate he₀ he₁ hd hcf hf
  case resBorrowActivate =>
      intros; rename_i he₀ he₁ hd _ _
      exact .resBorrowActivate he₀ he₁ hd
  case resLoanDeadRight =>
      intros; rename_i he₀ he₁ hd hpc hcf hwp hwc _ _
      exact .resLoanDeadRight he₀ he₁ hd hpc hcf hwp hwc
  case resBorrowRight =>
      intros; rename_i he₀ he₁ _ _
      exact .resBorrowRight he₀ he₁
  case fResLoan => intros; trivial
  case fResBorrow => intros; trivial
  case transRule =>
      intros; rename_i ih₀ ih₁ Α'' hΑ''
      exact .transRule (ih₀ Α'' hΑ'') (ih₁ Α'' hΑ'')
  case mutBorrow =>
      intros; rename_i he₀ he₁ hge hp hwf _ _ ihc Α'' hΑ''
      exact .mutBorrow he₀ he₁ hge hp hwf (ihc _ (LftSet.filterLe_relax hΑ''))
  case shrBorrow =>
      intros; rename_i he₀ he₁ hge hss _ _
      exact .shrBorrow he₀ he₁ hge hss
  case mutLoan =>
      intros; rename_i he₀ he₁ hle _ ih Α'' hΑ''
      exact .mutLoan he₀ he₁ hle (ih Α'' hΑ'')
  case shrLoan =>
      intro _ _ _ _ _ β _ _ he₀ he₁ hle _ ih Α'' hΑ''
      refine .shrLoan he₀ he₁ hle (ih (insert β Α'') ?_)
      intro γ hγ
      rcases Finset.mem_insert.mp hγ with rfl | hγ
      · exact ⟨_, Finset.mem_insert_self _ _, LftLe.refl rfl⟩
      · obtain ⟨γ', hmem, hle'⟩ := hΑ'' γ hγ
        exact ⟨γ', Finset.mem_insert_of_mem hmem, hle'⟩
  case shrLoanSubsumed =>
      intro _ _ _ _ _ _ _ _ he₀ he₁ hmem hle _ ih Α'' hΑ''
      obtain ⟨β', hmem', hle'⟩ := hΑ'' _ hmem
      exact .shrLoanSubsumed he₀ he₁ hmem' (LftLe.trans hle hle') (ih Α'' hΑ'')
  case box =>
      intros; rename_i he₀ he₁ _ ih Α'' hΑ''
      exact .box he₀ he₁ (ih Α'' hΑ'')
  case tuple =>
      intros; rename_i he₀ he₁ hlen _ ih Α'' hΑ''
      exact .tuple he₀ he₁ hlen (fun i hi => ih i hi Α'' hΑ'')
  case bot =>
      intros; rename_i he₀ he₁ hforget hcompat hwf _ Α'' hΑ''
      exact .bot he₀ he₁
        (hforget.change_alpha (fun β hβ => Or.inr (Or.inr (hΑ'' β hβ)))) hcompat hwf
  case mutLoanDeadLeft =>
      intros; rename_i he₀ he₁ hdead _ ih Α'' hΑ''
      exact .mutLoanDeadLeft he₀ he₁ hdead (ih Α'' hΑ'')
  case shrLoanDeadLeft =>
      intros; rename_i he₀ he₁ hdead _ ih Α'' hΑ''
      exact .shrLoanDeadLeft he₀ he₁ hdead (ih Α'' hΑ'')
  case mutLoanRight =>
      intro _ _ _ _ α _ _ he₀ he₁ _ hforget ih _ Α'' hΑ''
      refine .mutLoanRight he₀ he₁ (ih Α'' ?_) hforget.change_alpha_inside
      intro γ hγ
      obtain ⟨γ', hmem, hle'⟩ := hΑ'' γ hγ
      exact ⟨γ', hmem, hle'.kill_mono α⟩
  case mutLoanSame =>
      intros; rename_i he₀ he₁ _ ih Α'' hΑ''
      exact .mutLoanSame he₀ he₁ (ih Α'' hΑ'')
  case shrLoanRight =>
      intro _ _ _ _ α _ _ he₀ he₁ _ ih Α'' hΑ''
      refine .shrLoanRight he₀ he₁ (ih (insert α Α'') ?_)
      intro γ hγ
      rcases Finset.mem_insert.mp hγ with rfl | hγ
      · exact ⟨_, Finset.mem_insert_self _ _, LftLe.refl rfl⟩
      · obtain ⟨γ', hmem, hle'⟩ := hΑ'' γ hγ
        exact ⟨γ', Finset.mem_insert_of_mem hmem, hle'⟩
  case adt =>
      intros; rename_i he₀ he₁ hd hlenα hlft hlenτ hargs hcontra hcall _ _ _
      exact .adt he₀ he₁ hd hlenα hlft hlenτ hargs hcontra hcall
  case cons =>
      intros; rename_i he₀ he₁ hlenτ hargs hwf hlenυ _ ihυ Α'' hΑ''
      exact .cons he₀ he₁ hlenτ hargs hwf hlenυ (fun k hk => ihυ k hk Α'' hΑ'')
  case consAdt =>
      intros; rename_i he₀ he₁ hd hlenα hlenτ hargs hcs hwf' hn hfields hlenυ _ ihυ Α'' hΑ''
      exact .consAdt he₀ he₁ hd hlenα hlenτ hargs hcs hwf' hn hfields hlenυ
        (fun k hk => ihυ k hk Α'' hΑ'')
  case adtStruct =>
      intros; rename_i he₀ he₁ hd hlenα hone hlenτ hargs hcall hwf hwf' hfields hlenυ _ ihυ Α'' hΑ''
      exact .adtStruct he₀ he₁ hd hlenα hone hlenτ hargs hcall hwf hwf' hfields hlenυ
        (fun k hk => ihυ k hk Α'' hΑ'')
  case covariant => intros; trivial
  case contravariant => intros; trivial
  case invariant => intros; trivial
  case fVar => intros; trivial
  case fBox => intros; trivial
  case fTuple => intros; trivial
  case fLit => intros; trivial
  case fMutBorrow => intros; trivial
  case fShrBorrow => intros; trivial
  case fMutLoan => intros; trivial
  case fShrLoan => intros; trivial
  case fAdt => intros; trivial
  case fCons => intros; trivial
  case fStruct => intros; trivial
  case fBot => intros; trivial
  case fnPtr =>
      intros
      rename_i hcs hcs' hwf' hγ hΓ_fb he₀ he₁ hlen hfr hC' hΓ' hδ hΓ₃ hιlen hιlive hC hsat hs h
        _ _ _ _
      exact .fnPtr hcs hcs' hwf' hγ hΓ_fb he₀ he₁ hlen hfr hC' hΓ' hδ hΓ₃ hιlen hιlive hC hsat hs h
  case fFnPtr => intros; trivial

/-- Moving the innermost element of the index up the lifetime order: exactly
    what `Subtype-SharedLoan` and `Subtype-SharedLoan-Right` need once the
    target-side loan lifetime has been transported. -/
theorem Subtype.relax_insert {D : DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx} {Α : LftSet}
    {β β' : Option Lifetime} {v₀ v₁ : Value}
    (h : Subtype D Δ Γ (insert β Α) v₀ v₁) (hle : LftLe Γ β β') :
    Subtype D Δ Γ (insert β' Α) v₀ v₁ :=
  h.relax_alpha (fun γ hγ => by
    rcases Finset.mem_insert.mp hγ with rfl | hγ
    · exact ⟨β', Finset.mem_insert_self _ _, hle⟩
    · exact ⟨γ, Finset.mem_insert_of_mem hγ, LftLe.refl rfl⟩)

/-- **Retargeting the enclosing shared-loan set of a BC subtyping derivation.**
    The union of `BC.Subtype.change_alpha` and `Subtype.relax_alpha`, in the
    shape of `BC.AlphaRetarget`: a lifetime of `Α` that some lifetime of `Α'`
    subsumes is first kept, then relaxed upwards, while a dead one is dropped
    outright. The split is the filter of `Α` on subsumption by `Α'`.

    This is the `Subtype` counterpart of `AlphaRetarget` in
    `BC/Proofs/TransFree.lean`, which is defined downstream of this module. -/
theorem Subtype.retarget_alpha {D : DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx}
    {Α Α' : LftSet} {τ₀ τ₁ : Value}
    (h : Subtype D Δ Γ Α τ₀ τ₁)
    (hΑ : ∀ β ∈ Α, LftDead Γ β ∨ ∃ γ ∈ Α', LftLe Γ β γ) :
    Subtype D Δ Γ Α' τ₀ τ₁ := by
  classical
  refine Subtype.relax_alpha
    (h.change_alpha (Α' := Α.filter (fun β => ∃ γ ∈ Α', LftLe Γ β γ)) ?_) ?_
  · intro β hβ
    rcases hΑ β hβ with hdead | hrelax
    · exact Or.inr hdead
    · exact Or.inl (Finset.mem_filter.mpr ⟨hβ, hrelax⟩)
  · intro β hβ
    exact (Finset.mem_filter.mp hβ).2

private theorem Forgettable.killSet_mono {D : DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx}
    {Α : LftSet} {inside : Bool} {v : Value}
    (Alpha : Finset Lifetime)
    (h : Forgettable D Δ Γ Α inside v) :
    Forgettable D Δ (Γ.killSet Alpha) Α inside v :=
  h.mono (Ctx.Le.killSet_self Γ Alpha)

/-- A value forgettable outside a mutable borrow or box remains forgettable
    inside one, where live loans are permitted.

    The recursion is on the *derivation* rather than on `sizeOf v`, because
    `Forgettable-Struct`'s premise is about `field_types`, which a recursive
    declaration can make strictly larger than the value it came from. -/
theorem Forgettable.inside_true {D : DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx}
    {Α : LftSet} {v : Value}
    (h : Forgettable D Δ Γ Α false v) :
    Forgettable D Δ Γ Α true v := by
  refine Forgettable.recSub (t := h)
    (motive_1 := fun _ _ _ _ _ => True)
    (motive_2 := fun _ _ _ _ _ => True)
    (motive_3 := fun Γ Α inside v _ =>
      inside = false → Forgettable D Δ Γ Α true v)
    ?refl ?transRule ?literalValue ?mutBorrow ?shrBorrow ?mutLoan ?shrLoan
    ?resBorrow ?resBorrowActivate ?resBorrowRight
    ?resLoan ?resLoanActivate ?resLoanDeadRight ?shrLoanSubsumed
    ?box ?tuple ?bot
    ?mutLoanDeadLeft ?shrLoanDeadLeft
    ?mutLoanRight ?mutLoanSame ?shrLoanRight ?adt ?cons ?consAdt ?adtStruct ?fnPtr
    ?symbolicElim ?symbolicSubtype ?ifThenElse
    ?covariant ?contravariant ?invariant
    ?fVar ?fBox ?fTuple ?fLit ?fMutBorrow ?fShrBorrow
    ?fMutLoan ?fShrLoan ?fResBorrow ?fResLoan ?fAdt ?fCons ?fStruct ?fBot ?fFnPtr
    ?fSymbolic ?fIfThenElse rfl
  case literalValue => intros; trivial
  case symbolicElim => intros; trivial
  case symbolicSubtype => intros; trivial
  case ifThenElse => intros; trivial
  case fSymbolic => intros; exact .symbolic (by assumption)
  case fIfThenElse =>
      intros; rename_i hv h₀ h₁ ih₀ ih₁ hins
      exact .ifThenElse hv (ih₀ hins) (ih₁ hins)
  case refl | transRule | mutBorrow | shrBorrow | mutLoan | shrLoan
    | resLoan | resBorrow | resLoanActivate | resBorrowActivate
    | resLoanDeadRight | resBorrowRight
    | shrLoanSubsumed | box
    | tuple | bot
    | mutLoanDeadLeft
    | shrLoanDeadLeft | mutLoanRight | mutLoanSame | shrLoanRight | adt | cons
    | consAdt | adtStruct | covariant | contravariant | invariant =>
      intros; trivial
  case fResLoan =>
      intros; rename_i hv _ _ ihf ihc hins
      exact .resLoan hv (ihf hins) (ihc hins)
  case fResBorrow =>
      intros; rename_i hv _ ih hins
      exact .resBorrow hv (ih hins)
  case fVar =>
      intros; rename_i hv hconstraint _
      exact .var hv hconstraint
  case fBox =>
      intros; rename_i hv hinner _ _
      exact .box hv hinner
  case fTuple =>
      intros; rename_i hv _ ih hins
      exact .tuple hv (fun i hi => ih i hi hins)
  case fLit => intros; rename_i hv _; exact .lit hv
  case fMutBorrow =>
      -- the premises are already at `inside = true`, so they are reused as they
      -- stand: `Forgettable-MutableBorrow` concludes at any level
      intros; rename_i hv hsub hinner _ _ _
      exact .mutBorrow hv hsub hinner
  case fShrBorrow => intros; rename_i hv _; exact .shrBorrow hv
  case fMutLoan =>
      intros; rename_i hv _ _ ih hins
      exact .mutLoan hv (ih hins) (Or.inl rfl)
  case fShrLoan =>
      intros; rename_i hv _ _ ih hins
      exact .shrLoan hv (ih hins) (Or.inl rfl)
  case fAdt =>
      -- The selected parameter premises are outside-only and reused unchanged.
      intros; rename_i hv hd hlenα hlenτ hlft hfields _ _
      exact .adt hv hd hlenα hlenτ hlft hfields
  case fCons =>
      intros; rename_i hv hd hlenτ hn hlenυ _ ih hins
      exact .cons hv hd hlenτ hn hlenυ (fun k hk => ih k hk hins)
  case fStruct =>
      intros; rename_i hv hd hlenα hlenτ hone hτf _ ih hins
      exact .struct hv hd hlenα hlenτ hone hτf (fun k hk => ih k hk hins)
  case fBot => intros; rename_i hv _; exact .bot hv
  case fFnPtr => intros; rename_i hv _; exact .fnPtr hv
  case fnPtr => intros; trivial

theorem Forgettable.change_indices {D : DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx}
    {Α : LftSet} {inside : Bool} {v : Value}
    (h : Forgettable D Δ Γ Α false v) :
    Forgettable D Δ Γ Α inside v := by
  cases inside with
  | false => exact h
  | true => exact h.inside_true

/-- Forgettability at a *smaller* ambient `inside` flag implies forgettability
at a larger one. Selected ADT argument constraints remain outside-only. -/
theorem Forgettable.mono_inside {D : DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx}
    {Α : LftSet} {inside inside' : Bool} {v : Value}
    (h : Forgettable D Δ Γ Α inside v)
    (hle : inside = true → inside' = true) :
    Forgettable D Δ Γ Α inside' v := by
  cases inside with
  | false => exact h.change_indices
  | true => rw [hle rfl]; exact h

theorem loanAllowed_of_dead {Γ : LftCtx}
    {β : Option Lifetime} (inside : Bool)
    (hdead : LftDead Γ β) :
    inside = true ∨ LftDead Γ β := by
  cases inside with
  | false => exact Or.inr hdead
  | true => exact Or.inl rfl

/-- Killing an already-dead lifetime is a weakening in the reverse direction: the killed
context is below the original (they have the same dead lifetimes). -/
theorem Ctx.Le.kill_dead {Γ : LftCtx} {β : Option Lifetime}
    (h : LftDead Γ β) :
    Ctx.Le (Γ.kill β) Γ := by
  rw [LftCtx.kill_eq_of_dead h]
  exact Ctx.Le.refl Γ

/-- Killing a longer optional lifetime is a weakening of killing a shorter one
    that outlives it. -/
theorem Ctx.Le.kill_le {Γ : LftCtx}
    {α β : Option Lifetime} (h : LftLe Γ β α) :
    Ctx.Le (Γ.kill β) (Γ.kill α) := by
  rcases β with _ | β
  · exact Ctx.Le.kill_self Γ α
  · rcases α with _ | α
    · exact Ctx.Le.kill_dead
        (LftDead.leDead LftDead.empty h)
    · refine ⟨fun c hc => (LftLe.assum (α := c.shorter)
          (Finset.mem_filter.mp hc).1).kill_mono (some α),
        fun x hlive => ?_⟩
      by_cases hx : LftLe Γ (some x) (some β)
      · exact LftDead.leDead (LftDead.killed Γ (some α))
          ((LftLe.trans hx h).kill_mono (some α))
      · have hdead : ¬ LftLive Γ x :=
          fun hlv => hlive (LftLive.kill_some_iff.mpr ⟨hlv, hx⟩)
        exact (LftDead.mem hdead).kill_mono (some α)

/-- Retarget the ghost type of a bottom on the right of shared subtyping. -/
private theorem SharedSubtype.retarget {D : DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx} {a c : Value}
    (hcompat : Compat D a c) (hwf : c.WellFormed D Δ) :
    SharedSubtype D Δ Γ a (.bot c) :=
  SharedSubtype.bot rfl rfl hcompat hwf

/-
  have key : ∀ n : Nat, ∀ {Γ : LftCtx} {a b c : Value},
      SharedSubtype D Δ Γ a (.bot b) → Compat D a c → sizeOf a < n →
      SharedSubtype D Δ Γ a (.bot c) := by
    intro n
    induction n with
    | zero => intro _ _ _ _ _ _ hlt; exact absurd hlt (Nat.not_lt_zero _)
    | succ n ih =>
      intro Γ a b c h hcompat hlt
      cases h with
      | refl heq =>
          subst heq
          exact SharedSubtype.botBot rfl rfl (Compat.bot_left hcompat)
      | litBot he0 _ _ => exact SharedSubtype.litBot he0 rfl hcompat
      | mutBorrowBot he0 _ _ => exact SharedSubtype.mutBorrowBot he0 rfl hcompat
      | shrBorrowBot he0 _ _ => exact SharedSubtype.shrBorrowBot he0 rfl hcompat
      | boxBot he0 _ _ hdrop => exact SharedSubtype.boxBot he0 rfl hcompat hdrop
      | pairBot he0 _ _ hdrop1 hdrop2 =>
          exact SharedSubtype.pairBot he0 rfl hcompat hdrop1 hdrop2
      | botBot he0 _ _ =>
          subst he0
          exact SharedSubtype.botBot rfl rfl (Compat.bot_left hcompat)
      | mutLoanDeadLeft he0 he1 hdead hs =>
          subst he0; subst he1
          have hinner : Compat D _ c := Compat_iff_shape.mpr (by
            have hshape := Compat_iff_shape.mp hcompat
            simp only [Value.shape] at hshape
            exact hshape)
          exact SharedSubtype.mutLoanDeadLeft rfl rfl hdead
            (ih hs hinner (by simp only [Value.mutLoan.sizeOf_spec] at hlt; omega))
      | shrLoanLeft he0 he1 hs =>
          subst he0; subst he1
          have hinner : Compat D _ c := Compat_iff_shape.mpr (by
            have hshape := Compat_iff_shape.mp hcompat
            simp only [Value.shape] at hshape
            exact hshape)
          exact SharedSubtype.shrLoanLeft rfl rfl
            (ih hs hinner (by simp only [Value.shrLoan.sizeOf_spec] at hlt; omega))
      | mutBorrow _ he1 => exact absurd he1 (by simp)
      | shrBorrow _ he1 => exact absurd he1 (by simp)
      | mutLoan _ he1 => exact absurd he1 (by simp)
      | shrLoan _ he1 => exact absurd he1 (by simp)
      | box _ he1 => exact absurd he1 (by simp)
      | pair _ he1 => exact absurd he1 (by simp)
      | mutLoanRight _ he1 => exact absurd he1 (by simp)
      | shrLoanRight _ he1 => exact absurd he1 (by simp)
  exact key (sizeOf a + 1) h hcompat (Nat.lt_succ_self _)

-/

/-- Shared subtyping preserves structural droppability. -/
private theorem SharedSubtype.forget_mono {D : DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx} {a : Value}
    (hwf : a.WellFormed D Δ) :
    SharedSubtype D Δ Γ a (.bot a) :=
  SharedSubtype.bot rfl rfl (Compat.refl rfl) hwf

/-
  induction h with
  | refl heq => subst heq; exact hb
  | mutBorrow he0 he1 _ _ _ =>
      subst he0; subst he1
      cases hb with
      | mutBorrowBot _ _ _ => exact SharedSubtype.mutBorrowBot rfl rfl Compat.refl
      | refl he => exact absurd he (by simp)
      | mutBorrow _ he1' _ _ => exact absurd he1' (by simp)
      | shrBorrow _ he1' _ _ => exact absurd he1' (by simp)
      | mutLoan he0' _ _ _ => exact absurd he0' (by simp)
      | shrLoan he0' _ _ _ => exact absurd he0' (by simp)
      | box he0' _ _ => exact absurd he0' (by simp)
      | pair he0' _ _ _ => exact absurd he0' (by simp)
      | boxBot he0' _ _ _ => exact absurd he0' (by simp)
      | pairBot he0' _ _ _ _ => exact absurd he0' (by simp)
      | litBot he0' _ _ => exact absurd he0' (by simp)
      | shrBorrowBot he0' _ _ => exact absurd he0' (by simp)
      | botBot he0' _ _ => exact absurd he0' (by simp)
      | mutLoanDeadLeft he0' _ _ _ => exact absurd he0' (by simp)
      | shrLoanLeft he0' _ _ => exact absurd he0' (by simp)
      | mutLoanRight _ he1' _ => exact absurd he1' (by simp)
      | shrLoanRight _ he1' _ _ => exact absurd he1' (by simp)
  | shrBorrow he0 he1 _ _ =>
      subst he0; subst he1
      cases hb with
      | shrBorrowBot _ _ _ => exact SharedSubtype.shrBorrowBot rfl rfl Compat.refl
      | refl he => exact absurd he (by simp)
      | mutBorrow he0' _ _ _ => exact absurd he0' (by simp)
      | shrBorrow _ he1' _ _ => exact absurd he1' (by simp)
      | mutLoan he0' _ _ _ => exact absurd he0' (by simp)
      | shrLoan he0' _ _ _ => exact absurd he0' (by simp)
      | box he0' _ _ => exact absurd he0' (by simp)
      | pair he0' _ _ _ => exact absurd he0' (by simp)
      | boxBot he0' _ _ _ => exact absurd he0' (by simp)
      | pairBot he0' _ _ _ _ => exact absurd he0' (by simp)
      | litBot he0' _ _ => exact absurd he0' (by simp)
      | mutBorrowBot he0' _ _ => exact absurd he0' (by simp)
      | botBot he0' _ _ => exact absurd he0' (by simp)
      | mutLoanDeadLeft he0' _ _ _ => exact absurd he0' (by simp)
      | shrLoanLeft he0' _ _ => exact absurd he0' (by simp)
      | mutLoanRight _ he1' _ => exact absurd he1' (by simp)
      | shrLoanRight _ he1' _ _ => exact absurd he1' (by simp)
  | @mutLoan Γ0 v0 v1 α β τ τ' he0 he1 hle hs0 ih =>
      subst he0; subst he1
      cases hb with
      | @mutLoanDeadLeft _ _ _ δ σ _ he0' he1' hdead hs =>
          injection he0' with hδ hσ
          subst δ; subst σ
          subst he1'
          have hself : SharedSubtype D Δ Γ0 τ' (.bot τ') :=
            SharedSubtype.retarget (a := τ') (c := τ') Compat.refl
          have htarget : SharedSubtype D Δ (Γ0.kill β) τ' (.bot τ') :=
            hself.mono (Ctx.Le.kill_self Γ0 β)
          have hinnerKill := ih htarget
          have hinner : SharedSubtype D Δ Γ0 τ (.bot τ) :=
            hinnerKill.mono (Ctx.Le.kill_dead hdead)
          exact SharedSubtype.mutLoanDeadLeft rfl rfl (LftDead.leDead hdead hle)
            (SharedSubtype.retarget
              (Compat.symm (Compat.mutLoan rfl Compat.refl)))
      | refl he => exact absurd he (by simp)
      | mutBorrow he0' _ _ _ => exact absurd he0' (by simp)
      | shrBorrow he0' _ _ _ => exact absurd he0' (by simp)
      | mutLoan _ he1' _ _ => exact absurd he1' (by simp)
      | shrLoan he0' _ _ _ => exact absurd he0' (by simp)
      | box he0' _ _ => exact absurd he0' (by simp)
      | pair he0' _ _ _ => exact absurd he0' (by simp)
      | boxBot he0' _ _ _ => exact absurd he0' (by simp)
      | pairBot he0' _ _ _ _ => exact absurd he0' (by simp)
      | litBot he0' _ _ => exact absurd he0' (by simp)
      | mutBorrowBot he0' _ _ => exact absurd he0' (by simp)
      | shrBorrowBot he0' _ _ => exact absurd he0' (by simp)
      | botBot he0' _ _ => exact absurd he0' (by simp)
      | shrLoanLeft he0' _ _ => exact absurd he0' (by simp)
      | mutLoanRight _ he1' _ => exact absurd he1' (by simp)
      | shrLoanRight _ he1' _ _ => exact absurd he1' (by simp)
  | shrLoan he0 he1 _ _ ih =>
      subst he0; subst he1
      cases hb with
      | shrLoanLeft he0' _ hs =>
          injection he0' with eα eτ; subst_vars
          have hinner := ih (SharedSubtype.retarget Compat.refl)
          exact SharedSubtype.shrLoanLeft rfl rfl
            (SharedSubtype.retarget
              (Compat.symm (Compat.shrLoan rfl Compat.refl)))
      | refl he => exact absurd he (by simp)
      | mutBorrow he0' _ _ _ => exact absurd he0' (by simp)
      | shrBorrow he0' _ _ _ => exact absurd he0' (by simp)
      | mutLoan he0' _ _ _ => exact absurd he0' (by simp)
      | shrLoan _ he1' _ _ => exact absurd he1' (by simp)
      | box he0' _ _ => exact absurd he0' (by simp)
      | pair he0' _ _ _ => exact absurd he0' (by simp)
      | boxBot he0' _ _ _ => exact absurd he0' (by simp)
      | pairBot he0' _ _ _ _ => exact absurd he0' (by simp)
      | litBot he0' _ _ => exact absurd he0' (by simp)
      | mutBorrowBot he0' _ _ => exact absurd he0' (by simp)
      | shrBorrowBot he0' _ _ => exact absurd he0' (by simp)
      | botBot he0' _ _ => exact absurd he0' (by simp)
      | mutLoanDeadLeft he0' _ _ _ => exact absurd he0' (by simp)
      | mutLoanRight _ he1' _ => exact absurd he1' (by simp)
      | shrLoanRight _ he1' _ _ => exact absurd he1' (by simp)
  | box he0 he1 _ ih =>
      subst he0; subst he1
      cases hb with
      | boxBot he0' _ _ hdrop =>
          injection he0' with eτ; subst_vars
          exact SharedSubtype.boxBot rfl rfl Compat.refl (ih hdrop)
      | refl he => exact absurd he (by simp)
      | mutBorrow he0' _ _ _ => exact absurd he0' (by simp)
      | shrBorrow he0' _ _ _ => exact absurd he0' (by simp)
      | mutLoan he0' _ _ _ => exact absurd he0' (by simp)
      | shrLoan he0' _ _ _ => exact absurd he0' (by simp)
      | box _ he1' _ => exact absurd he1' (by simp)
      | pair he0' _ _ _ => exact absurd he0' (by simp)
      | pairBot he0' _ _ _ _ => exact absurd he0' (by simp)
      | litBot he0' _ _ => exact absurd he0' (by simp)
      | mutBorrowBot he0' _ _ => exact absurd he0' (by simp)
      | shrBorrowBot he0' _ _ => exact absurd he0' (by simp)
      | botBot he0' _ _ => exact absurd he0' (by simp)
      | mutLoanDeadLeft he0' _ _ _ => exact absurd he0' (by simp)
      | shrLoanLeft he0' _ _ => exact absurd he0' (by simp)
      | mutLoanRight _ he1' _ => exact absurd he1' (by simp)
      | shrLoanRight _ he1' _ _ => exact absurd he1' (by simp)
  | pair he0 he1 _ _ ih1 ih2 =>
      subst he0; subst he1
      cases hb with
      | pairBot he0' _ _ hdrop1 hdrop2 =>
          injection he0' with e₁ e₂; subst_vars
          exact SharedSubtype.pairBot rfl rfl Compat.refl (ih1 hdrop1) (ih2 hdrop2)
      | refl he => exact absurd he (by simp)
      | mutBorrow he0' _ _ _ => exact absurd he0' (by simp)
      | shrBorrow he0' _ _ _ => exact absurd he0' (by simp)
      | mutLoan he0' _ _ _ => exact absurd he0' (by simp)
      | shrLoan he0' _ _ _ => exact absurd he0' (by simp)
      | box he0' _ _ => exact absurd he0' (by simp)
      | pair _ he1' _ _ => exact absurd he1' (by simp)
      | boxBot he0' _ _ _ => exact absurd he0' (by simp)
      | litBot he0' _ _ => exact absurd he0' (by simp)
      | mutBorrowBot he0' _ _ => exact absurd he0' (by simp)
      | shrBorrowBot he0' _ _ => exact absurd he0' (by simp)
      | botBot he0' _ _ => exact absurd he0' (by simp)
      | mutLoanDeadLeft he0' _ _ _ => exact absurd he0' (by simp)
      | shrLoanLeft he0' _ _ => exact absurd he0' (by simp)
      | mutLoanRight _ he1' _ => exact absurd he1' (by simp)
      | shrLoanRight _ he1' _ _ => exact absurd he1' (by simp)
  | boxBot he0 he1 _ hdrop =>
      subst he0; subst he1
      exact SharedSubtype.boxBot rfl rfl Compat.refl hdrop
  | pairBot he0 he1 _ hdrop1 hdrop2 =>
      subst he0; subst he1
      exact SharedSubtype.pairBot rfl rfl Compat.refl hdrop1 hdrop2
  | litBot he0 he1 _ =>
      subst he0; subst he1
      exact SharedSubtype.litBot rfl rfl Compat.refl
  | mutBorrowBot he0 he1 _ =>
      subst he0; subst he1
      exact SharedSubtype.mutBorrowBot rfl rfl Compat.refl
  | shrBorrowBot he0 he1 _ =>
      subst he0; subst he1
      exact SharedSubtype.shrBorrowBot rfl rfl Compat.refl
  | botBot he0 he1 _ =>
      subst he0; subst he1
      exact SharedSubtype.botBot rfl rfl (Compat.symm (Compat.bot rfl Compat.refl))
  | mutLoanDeadLeft he0 he1 hdead _ ih =>
      subst he0; subst he1
      have hinner := ih hb
      exact SharedSubtype.mutLoanDeadLeft rfl rfl hdead
        (SharedSubtype.retarget
          (Compat.symm (Compat.mutLoan rfl Compat.refl)))
  | shrLoanLeft he0 he1 _ ih =>
      subst he0; subst he1
      have hinner := ih hb
      exact SharedSubtype.shrLoanLeft rfl rfl
        (SharedSubtype.retarget
          (Compat.symm (Compat.shrLoan rfl Compat.refl)))
  | @mutLoanRight Γ0 v0 v1 α τ τ' he0 he1 hs0 ih =>
      subst he0; subst he1
      cases hb with
      | @mutLoanDeadLeft _ _ _ δ σ _ he0' he1' hdead hs =>
          injection he0' with hδ hσ
          subst δ; subst σ
          subst he1'
          have hself : SharedSubtype D Δ Γ0 τ' (.bot τ') :=
            SharedSubtype.retarget (a := τ') (c := τ') Compat.refl
          have htarget : SharedSubtype D Δ (Γ0.kill α) τ' (.bot τ') :=
            hself.mono (Ctx.Le.kill_self Γ0 α)
          exact (ih htarget).mono (Ctx.Le.kill_dead hdead)
      | refl he => exact absurd he (by simp)
      | mutBorrow he0' _ _ _ => exact absurd he0' (by simp)
      | shrBorrow he0' _ _ _ => exact absurd he0' (by simp)
      | mutLoan _ he1' _ _ => exact absurd he1' (by simp)
      | shrLoan he0' _ _ _ => exact absurd he0' (by simp)
      | box he0' _ _ => exact absurd he0' (by simp)
      | pair he0' _ _ _ => exact absurd he0' (by simp)
      | boxBot he0' _ _ _ => exact absurd he0' (by simp)
      | pairBot he0' _ _ _ _ => exact absurd he0' (by simp)
      | litBot he0' _ _ => exact absurd he0' (by simp)
      | mutBorrowBot he0' _ _ => exact absurd he0' (by simp)
      | shrBorrowBot he0' _ _ => exact absurd he0' (by simp)
      | botBot he0' _ _ => exact absurd he0' (by simp)
      | shrLoanLeft he0' _ _ => exact absurd he0' (by simp)
      | mutLoanRight _ he1' _ => exact absurd he1' (by simp)
      | shrLoanRight _ he1' _ _ => exact absurd he1' (by simp)
  | shrLoanRight he0 he1 _ _ ih =>
      subst he0; subst he1
      cases hb with
      | shrLoanLeft he0' _ hs =>
          injection he0' with eα eτ; subst_vars
          exact ih (SharedSubtype.retarget Compat.refl)
      | refl he => exact absurd he (by simp)
      | mutBorrow he0' _ _ _ => exact absurd he0' (by simp)
      | shrBorrow he0' _ _ _ => exact absurd he0' (by simp)
      | mutLoan he0' _ _ _ => exact absurd he0' (by simp)
      | shrLoan _ he1' _ _ => exact absurd he1' (by simp)
      | box he0' _ _ => exact absurd he0' (by simp)
      | pair he0' _ _ _ => exact absurd he0' (by simp)
      | boxBot he0' _ _ _ => exact absurd he0' (by simp)
      | pairBot he0' _ _ _ _ => exact absurd he0' (by simp)
      | litBot he0' _ _ => exact absurd he0' (by simp)
      | mutBorrowBot he0' _ _ => exact absurd he0' (by simp)
      | shrBorrowBot he0' _ _ => exact absurd he0' (by simp)
      | botBot he0' _ _ => exact absurd he0' (by simp)
      | mutLoanDeadLeft he0' _ _ _ => exact absurd he0' (by simp)
      | mutLoanRight _ he1' _ => exact absurd he1' (by simp)
      | shrLoanRight _ he1' _ _ => exact absurd he1' (by simp)

-/

/-
  have key : ∀ n : Nat, ∀ {Γ : LftCtx} {a b c : Value},
      Subtype D Δ Γ a (.bot b) → Compat D a c → sizeOf a ≤ sizeOf b → sizeOf a < n →
      Subtype D Δ Γ a (.bot c) := by
    intro n
    induction n with
    | zero => intro _ _ _ _ _ _ _ hlt; exact absurd hlt (Nat.not_lt_zero _)
    | succ n ih =>
      intro Γ a b c h hcompat hsz hlt
      cases h with
      | refl heq => rw [heq] at hsz; simp only [Value.bot.sizeOf_spec] at hsz; omega
      | litBot he0 _ _ => subst he0; exact Subtype.litBot rfl rfl hcompat
      | mutBorrowBot he0 _ _ hs1 hs2 =>
          subst he0; exact Subtype.mutBorrowBot rfl rfl hcompat hs1 hs2
      | shrBorrowBot he0 _ _ => subst he0; exact Subtype.shrBorrowBot rfl rfl hcompat
      | boxBot he0 he1 _ hdrop =>
          subst he0
          injection he1 with e; subst e
          exact Subtype.boxBot rfl rfl hcompat hdrop
      | pairBot he0 he1 _ hdrop1 hdrop2 =>
          subst he0
          injection he1 with e; subst e
          exact Subtype.pairBot rfl rfl hcompat hdrop1 hdrop2
      | botBot he0 _ _ => subst he0; exact Subtype.botBot rfl rfl (Compat.bot_left hcompat)
      | @mutLoanDeadLeft _ _ _ α τ _ he0 he1 hd hs =>
          subst he0; subst he1
          have hσc : Compat D τ c := Compat_iff_shape.mpr (by
            have hh := Compat_iff_shape.mp hcompat; simp only [Value.shape] at hh; exact hh)
          exact Subtype.mutLoanDeadLeft rfl rfl hd
            (ih hs hσc (by simp only [Value.mutLoan.sizeOf_spec] at hsz; omega)
              (by simp only [Value.mutLoan.sizeOf_spec] at hlt; omega))
      | @shrLoanDeadLeft _ _ _ α τ _ he0 he1 hd hs =>
          subst he0; subst he1
          have hσc : Compat D τ c := Compat_iff_shape.mpr (by
            have hh := Compat_iff_shape.mp hcompat; simp only [Value.shape] at hh; exact hh)
          exact Subtype.shrLoanDeadLeft rfl rfl hd
            (ih hs hσc (by simp only [Value.shrLoan.sizeOf_spec] at hsz; omega)
              (by simp only [Value.shrLoan.sizeOf_spec] at hlt; omega))
      | mutBorrow _ he1 => exact absurd he1 (by simp)
      | shrBorrow _ he1 => exact absurd he1 (by simp)
      | mutLoan _ he1 => exact absurd he1 (by simp)
      | shrLoan _ he1 => exact absurd he1 (by simp)
      | box _ he1 => exact absurd he1 (by simp)
      | pair _ he1 => exact absurd he1 (by simp)
      | mutLoanRight _ he1 => exact absurd he1 (by simp)
      | shrLoanRight _ he1 => exact absurd he1 (by simp)
  exact key (sizeOf a + 1) h hcompat hsz (Nat.lt_succ_self _)

-/

/-! ### Observing boxed shapes through dead loans and conditionals

`Subtype-Trans` lets a derivation run through arbitrary intermediate values, so a
target of a given shape does not pin down the shape of the source by a single
rule. What survives is: the source admits that shape under the proof-only
logical observer `DeadLoanPeel`. `Subtype.box_right_peel` is the
resulting inversion principle for a boxed target — the transitivity-stable
alternative to a bare `cases` on the derivation. It currently has no callers
outside this module. -/

/-- A proof-only logical shape observer that peels dead mutable/shared loans,
    follows a reserved loan's future when its future-loan lifetime is dead, and
    observes either conditional alternative. Reservation lifetimes are not
    constrained: subtyping may shorten them before activation.

    Conditional observation is not operational branch selection or, by itself,
    a subtyping derivation. It records a possible shape in either alternative,
    without asserting that execution takes that branch. -/
inductive DeadLoanPeel (Γ : LftCtx) : Value → Value → Prop where
  | refl : ∀ {v w : Value}, v = w → DeadLoanPeel Γ v w
  | mutLoan : ∀ {v u w : Value} {α : Option Lifetime},
      v = .mutLoan α u → LftDead Γ α → DeadLoanPeel Γ u w → DeadLoanPeel Γ v w
  | shrLoan : ∀ {v u w : Value} {α : Option Lifetime},
      v = .shrLoan α u → LftDead Γ α → DeadLoanPeel Γ u w → DeadLoanPeel Γ v w
  | resLoan : ∀ {v w τ_p τ_c τ_f : Value} {α β : Option Lifetime},
      v = .resLoan α τ_p τ_c β τ_f →
      LftDead Γ β → DeadLoanPeel Γ τ_f w → DeadLoanPeel Γ v w
  | ifThenElseLeft : ∀ {v w τ₀ τ₁ : Value} {s : SymbolId},
      v = .ifThenElse s τ₀ τ₁ → DeadLoanPeel Γ τ₀ w → DeadLoanPeel Γ v w
  | ifThenElseRight : ∀ {v w τ₀ τ₁ : Value} {s : SymbolId},
      v = .ifThenElse s τ₀ τ₁ → DeadLoanPeel Γ τ₁ w → DeadLoanPeel Γ v w

/-- A value that is neither a loan nor a conditional is observed only as itself. -/
private theorem DeadLoanPeel.eq_of_not_loan {Γ : LftCtx} {v w : Value}
    (h : DeadLoanPeel Γ v w)
    (hm : ∀ α u, v ≠ .mutLoan α u) (hs : ∀ α u, v ≠ .shrLoan α u)
    (hr : ∀ α τ_p τ_c β τ_f, v ≠ .resLoan α τ_p τ_c β τ_f)
    (hc : ∀ s τ₀ τ₁, v ≠ .ifThenElse s τ₀ τ₁) : v = w := by
  cases h with
  | refl he => exact he
  | mutLoan he _ _ => exact absurd he (hm _ _)
  | shrLoan he _ _ => exact absurd he (hs _ _)
  | resLoan he _ _ => exact absurd he (hr _ _ _ _ _)
  | ifThenElseLeft he _ => exact absurd he (hc _ _ _)
  | ifThenElseRight he _ => exact absurd he (hc _ _ _)

/-- **Inverting a subtyping step whose target peels to a box.**

The source admits a boxed observation too, and the two contents are related.
Conditional congruence follows the target observation's matching alternative. The statement
is generalized over a weakening `Ctx.Le Γ Γ'` so that `Subtype-MutableLoan-Right`,
whose premise lives at `Γ.kill α`, can re-enter at the ambient context.

The induction additionally carries the hypothesis that every lifetime of the
enclosing shared-loan set `Α` is dead: `Subtype-SharedLoan` and
`Subtype-SharedLoan-Right` only ever extend `Α` with the lifetime of a *target*
shared loan the peel has just stripped, and stripping it required it to be dead.
The hypothesis is what makes the `Subtype-SharedLoan-Subsumed` case go through,
and it is vacuous at the `Α = ∅` of the statement. -/
private theorem Subtype.box_right_peel {D : DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx}
    {v₀ v₁ : Value} (h : Subtype D Δ Γ ∅ v₀ v₁) :
    ∀ {Γ' : LftCtx}, Ctx.Le Γ Γ' → ∀ {τ : Value}, DeadLoanPeel Γ' v₁ (.box τ) →
      ∃ σ, DeadLoanPeel Γ' v₀ (.box σ) ∧ Subtype D Δ Γ' ∅ σ τ := by
  intro Γ' hΓΓ' τ hpeel₀
  have hempty : ∀ β ∈ (∅ : LftSet), LftDead Γ' β := by simp
  refine Subtype.recSub
    (motive_1 := fun Γ Α v₀ v₁ _ =>
      ∀ {Γ' : LftCtx}, Ctx.Le Γ Γ' → (∀ β ∈ Α, LftDead Γ' β) →
        ∀ {τ : Value}, DeadLoanPeel Γ' v₁ (.box τ) →
          ∃ σ, DeadLoanPeel Γ' v₀ (.box σ) ∧ Subtype D Δ Γ' ∅ σ τ)
    (motive_2 := fun _ _ _ _ _ => True)
    (motive_3 := fun _ _ _ _ _ => True)
    ?refl ?transRule ?literalValue ?mutBorrow ?shrBorrow ?mutLoan ?shrLoan
    ?resBorrow ?resBorrowActivate ?resBorrowRight
    ?resLoan ?resLoanActivate ?resLoanDeadRight ?shrLoanSubsumed
    ?box ?tuple ?bot
    ?mutLoanDeadLeft ?shrLoanDeadLeft
    ?mutLoanRight ?mutLoanSame ?shrLoanRight ?adt ?cons ?consAdt ?adtStruct ?fnPtr
    ?symbolicElim ?symbolicSubtype ?ifThenElse
    ?covariant ?contravariant ?invariant
    ?fVar ?fBox ?fTuple ?fLit ?fMutBorrow ?fShrBorrow
    ?fMutLoan ?fShrLoan ?fResBorrow ?fResLoan ?fAdt ?fCons ?fStruct ?fBot ?fFnPtr
    ?fSymbolic ?fIfThenElse h hΓΓ' hempty hpeel₀
  case literalValue =>
      intros
      rename_i he₀ he₁ Γ' hΓ hdeadΑ τ hpeel
      subst he₁
      have he := hpeel.eq_of_not_loan (by simp [Literal.Val.toType])
        (by simp [Literal.Val.toType]) (by simp [Literal.Val.toType])
        (by simp [Literal.Val.toType])
      simp [Literal.Val.toType] at he
  case symbolicElim =>
      intros
      rename_i he₀ he₁ Γ' hΓ hdeadΑ τ hpeel
      subst he₁
      exact absurd (hpeel.eq_of_not_loan (by simp) (by simp) (by simp) (by simp)) (by simp)
  case symbolicSubtype =>
      intros
      rename_i he₀ he₁ h ih Γ' hΓ hdeadΑ τ hpeel
      subst he₁
      exact absurd (hpeel.eq_of_not_loan (by simp) (by simp) (by simp) (by simp)) (by simp)
  case ifThenElse =>
      intros
      rename_i he₀ he₁ h₀ h₁ ih₀ ih₁ Γ' hΓ hdeadΑ τ hpeel
      subst he₀
      subst he₁
      cases hpeel with
      | refl he => simp at he
      | mutLoan he _ _ => simp at he
      | shrLoan he _ _ => simp at he
      | resLoan he _ _ => simp at he
      | ifThenElseLeft he hrest =>
          injection he
          subst_vars
          obtain ⟨σ, hp, hs⟩ := ih₀ hΓ hdeadΑ hrest
          exact ⟨σ, .ifThenElseLeft rfl hp, hs⟩
      | ifThenElseRight he hrest =>
          injection he
          subst_vars
          obtain ⟨σ, hp, hs⟩ := ih₁ hΓ hdeadΑ hrest
          exact ⟨σ, .ifThenElseRight rfl hp, hs⟩
  case fSymbolic => intros; trivial
  case fIfThenElse => intros; trivial
  case refl =>
      intro _ _ _ _ he₀ _ _ _ _ hpeel
      subst he₀
      exact ⟨_, hpeel, .refl rfl⟩
  case resLoan =>
      intros
      rename_i he₀ he₁ _ hβ _ _ _ _ _ _ ihf _ hΓ hdeadΑ _ hpeel
      subst he₀
      subst he₁
      cases hpeel with
      | refl he => simp at he
      | mutLoan he _ _ => simp at he
      | shrLoan he _ _ => simp at he
      | resLoan he hd hrest =>
          injection he with hα hp hc hβ hf
          rw [LftVar.monadLift_inj] at hα hβ
          subst_vars
          obtain ⟨σ, hp, hs⟩ := ihf hΓ hdeadΑ hrest
          exact ⟨σ, .resLoan rfl (LftDead.leDead hd (hΓ.lftLe hβ)) hp, hs⟩
      | ifThenElseLeft he _ => simp at he
      | ifThenElseRight he _ => simp at he
  case resBorrow =>
      intros
      rename_i he₁ _ _ _ _ _ _ _ _ _ _ _ hpeel
      subst he₁
      exact absurd (hpeel.eq_of_not_loan (by simp) (by simp) (by simp) (by simp)) (by simp)
  case resLoanActivate =>
      intros
      rename_i he₀ he₁ _ _ _ _ _ _ _ _ hpeel
      subst he₀
      subst he₁
      cases hpeel with
      | refl he => simp at he
      | shrLoan he _ _ => simp at he
      | resLoan he _ _ => simp at he
      | mutLoan he hd hrest =>
          injection he with hα hu
          rw [LftVar.monadLift_inj] at hα
          subst_vars
          exact ⟨_, .resLoan rfl hd hrest, .refl rfl⟩
      | ifThenElseLeft he _ => simp at he
      | ifThenElseRight he _ => simp at he
  case resBorrowActivate =>
      intros
      rename_i he₁ _ _ _ _ _ hpeel
      subst he₁
      exact absurd (hpeel.eq_of_not_loan (by simp) (by simp) (by simp) (by simp)) (by simp)
  case resLoanDeadRight =>
      intros
      rename_i he₀ he₁ _ _ _ _ _ _ _ _ _ hpeel
      subst he₀
      subst he₁
      cases hpeel with
      | refl he => simp at he
      | mutLoan he _ _ => simp at he
      | shrLoan he _ _ => simp at he
      | resLoan he hd hrest =>
          injection he with hα hp hc hβ hf
          rw [LftVar.monadLift_inj] at hα hβ
          subst_vars
          exact ⟨_, .mutLoan rfl hd hrest, .refl rfl⟩
      | ifThenElseLeft he _ => simp at he
      | ifThenElseRight he _ => simp at he
  case resBorrowRight =>
      intros
      rename_i he₁ _ _ _ _ hpeel
      subst he₁
      exact absurd (hpeel.eq_of_not_loan (by simp) (by simp) (by simp) (by simp)) (by simp)
  case transRule =>
      intro _ _ _ _ _ _ _ ih₀ ih₁ _ hΓ hdeadΑ _ hpeel
      obtain ⟨σ₁, hpeel₁, hs₁⟩ := ih₁ hΓ hdeadΑ hpeel
      obtain ⟨σ₀, hpeel₀, hs₀⟩ := ih₀ hΓ hdeadΑ hpeel₁
      exact ⟨σ₀, hpeel₀, .transRule hs₀ hs₁⟩
  case mutBorrow =>
      intro _ _ _ _ _ _ _ _ _ _ _ he₁ _ _ _ _ _ _ _ _ _ _ hpeel
      subst he₁
      exact absurd (hpeel.eq_of_not_loan (by simp) (by simp) (by simp) (by simp)) (by simp)
  case shrBorrow =>
      intro _ _ _ _ _ _ _ _ _ he₁ _ _ _ _ _ _ hpeel
      subst he₁
      exact absurd (hpeel.eq_of_not_loan (by simp) (by simp) (by simp) (by simp)) (by simp)
  case mutLoan =>
      intro _ _ _ _ _ _ _ _ he₀ he₁ hle _ ih _ hΓ hdeadΑ _ hpeel
      subst he₀; subst he₁
      cases hpeel with
      | refl he => simp at he
      | shrLoan he _ _ => simp at he
      | resLoan he _ _ => simp at he
      | mutLoan he hdead hrest =>
          injection he with hlft hu
          rw [LftVar.monadLift_inj] at hlft
          subst hlft; subst hu
          obtain ⟨σ, hpeel₀, hs⟩ := ih hΓ hdeadΑ hrest
          exact ⟨σ, .mutLoan rfl (LftDead.leDead hdead (hΓ.lftLe hle)) hpeel₀, hs⟩
      | ifThenElseLeft he _ => simp at he
      | ifThenElseRight he _ => simp at he
  case shrLoan =>
      intro _ Α _ _ _ β _ _ he₀ he₁ hle _ ih Γ'' hΓ hdeadΑ _ hpeel
      subst he₀; subst he₁
      cases hpeel with
      | refl he => simp at he
      | mutLoan he _ _ => simp at he
      | resLoan he _ _ => simp at he
      | shrLoan he hdead hrest =>
          injection he with hlft hu
          rw [LftVar.monadLift_inj] at hlft
          subst hlft; subst hu
          have hdeadβ : ∀ γ ∈ insert β Α, LftDead Γ'' γ := by
            intro γ hγ
            rcases Finset.mem_insert.mp hγ with rfl | hγ
            · exact hdead
            · exact hdeadΑ γ hγ
          obtain ⟨σ, hpeel₀, hs⟩ := ih hΓ hdeadβ hrest
          exact ⟨σ, .shrLoan rfl (LftDead.leDead hdead (hΓ.lftLe hle)) hpeel₀, hs⟩
      | ifThenElseLeft he _ => simp at he
      | ifThenElseRight he _ => simp at he
  case shrLoanSubsumed =>
      intro _ _ _ _ _ _ _ _ he₀ he₁ hmem hle _ ih _ hΓ hdeadΑ _ hpeel
      subst he₀; subst he₁
      obtain ⟨σ, hpeel₀, hs⟩ := ih hΓ hdeadΑ hpeel
      refine ⟨σ, .shrLoan rfl ?_ hpeel₀, hs⟩
      exact LftDead.leDead (hdeadΑ _ hmem) (hΓ.lftLe hle)
  case box =>
      intro _ _ _ _ _ _ he₀ he₁ hs _ _ hΓ hdeadΑ _ hpeel
      subst he₀; subst he₁
      have he := hpeel.eq_of_not_loan (by simp) (by simp) (by simp) (by simp)
      injection he with hτ
      subst hτ
      exact ⟨_, .refl rfl, (hs.mono hΓ).to_empty_alpha hdeadΑ⟩
  case tuple =>
      intro _ _ _ _ _ _ _ he₁ _ _ _ _ _ _ _ hpeel
      subst he₁
      exact absurd (hpeel.eq_of_not_loan (by simp) (by simp) (by simp) (by simp)) (by simp)
  case bot =>
      intro _ _ _ _ _ _ _ he₁ _ _ _ _ _ _ _ _ hpeel
      subst he₁
      exact absurd (hpeel.eq_of_not_loan (by simp) (by simp) (by simp) (by simp)) (by simp)
  case mutLoanDeadLeft =>
      intro _ _ _ _ _ _ _ he₀ he₁ hdead _ ih _ hΓ hdeadΑ _ hpeel
      subst he₀; subst he₁
      obtain ⟨σ, hpeel₀, hs⟩ := ih hΓ hdeadΑ hpeel
      exact ⟨σ, .mutLoan rfl (hΓ.lftDead hdead) hpeel₀, hs⟩
  case shrLoanDeadLeft =>
      intro _ _ _ _ _ _ _ he₀ he₁ hdead _ ih _ hΓ hdeadΑ _ hpeel
      subst he₀; subst he₁
      obtain ⟨σ, hpeel₀, hs⟩ := ih hΓ hdeadΑ hpeel
      exact ⟨σ, .shrLoan rfl (hΓ.lftDead hdead) hpeel₀, hs⟩
  case mutLoanRight =>
      intro _ _ _ _ _ _ _ he₀ he₁ _ _ ih _ _ hΓ hdeadΑ _ hpeel
      subst he₀; subst he₁
      cases hpeel with
      | refl he => simp at he
      | shrLoan he _ _ => simp at he
      | resLoan he _ _ => simp at he
      | mutLoan he hdead hrest =>
          injection he with hlft hu
          rw [LftVar.monadLift_inj] at hlft
          subst hlft; subst hu
          exact ih ((hΓ.kill _).trans (Ctx.Le.kill_dead hdead)) hdeadΑ hrest
      | ifThenElseLeft he _ => simp at he
      | ifThenElseRight he _ => simp at he
  case mutLoanSame =>
      intro _ _ _ _ _ _ _ he₀ he₁ _ ih _ hΓ hdeadΑ _ hpeel
      subst he₀; subst he₁
      cases hpeel with
      | refl he => simp at he
      | shrLoan he _ _ => simp at he
      | resLoan he _ _ => simp at he
      | mutLoan he _ hrest =>
          injection he with hlft hu
          rw [LftVar.monadLift_inj] at hlft
          subst hlft; subst hu
          exact ih hΓ hdeadΑ hrest
      | ifThenElseLeft he _ => simp at he
      | ifThenElseRight he _ => simp at he
  case shrLoanRight =>
      intro _ Α _ _ α _ _ he₀ he₁ _ ih Γ'' hΓ hdeadΑ _ hpeel
      subst he₀; subst he₁
      cases hpeel with
      | refl he => simp at he
      | mutLoan he _ _ => simp at he
      | resLoan he _ _ => simp at he
      | shrLoan he hdead hrest =>
          injection he with hlft hu
          rw [LftVar.monadLift_inj] at hlft
          subst hlft; subst hu
          have hdeadα : ∀ γ ∈ insert α Α, LftDead Γ'' γ := by
            intro γ hγ
            rcases Finset.mem_insert.mp hγ with rfl | hγ
            · exact hdead
            · exact hdeadΑ γ hγ
          exact ih hΓ hdeadα hrest
      | ifThenElseLeft he _ => simp at he
      | ifThenElseRight he _ => simp at he
  case adt =>
      intros
      rename_i _ he₁ _ _ _ _ _ _ _ _ _ _ _ _ hpeel
      subst he₁
      exact absurd (hpeel.eq_of_not_loan (by simp) (by simp) (by simp) (by simp)) (by simp)
  case cons =>
      intros
      rename_i _ he₁ _ _ _ _ _ _ _ _ _ _ hpeel
      subst he₁
      exact absurd (hpeel.eq_of_not_loan (by simp) (by simp) (by simp) (by simp)) (by simp)
  case consAdt =>
      intros
      rename_i _ he₁ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ hpeel
      subst he₁
      exact absurd (hpeel.eq_of_not_loan (by simp) (by simp) (by simp) (by simp)) (by simp)
  case adtStruct =>
      intros
      rename_i _ he₁ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ hpeel
      subst he₁
      exact absurd (hpeel.eq_of_not_loan (by simp) (by simp) (by simp) (by simp)) (by simp)
  case fnPtr =>
      intros
      rename_i he₁ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ hpeel
      obtain ⟨_, _, _, rfl⟩ := Value.eq_fnPtr_of_mapOptLifetimes he₁
      exact absurd (hpeel.eq_of_not_loan (by simp) (by simp) (by simp) (by simp)) (by simp)
  case covariant | contravariant | invariant => intros; trivial
  case fVar | fBox | fTuple | fLit | fMutBorrow
    | fShrBorrow | fMutLoan | fShrLoan | fResLoan | fResBorrow
    | fAdt | fCons | fStruct | fBot | fFnPtr =>
      intros; trivial

end BorrowCheck.BC

end
