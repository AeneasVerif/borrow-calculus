module

public import BorrowCheck.BC.Proofs.Subtyping
public import BorrowCheck.BC.Proofs.EvalRvalue

@[expose] public section

/-!
# Spike (B18, parametric callee): BC judgements under a type-variable extension

SPIKE FILE — not imported by the main build (parametric callee simulation
spike, step S1). If the parametric scheme is
adopted, this file moves to `BC/Proofs/`.

The BC subtyping block only inspects the type-variable context in
`Forgettable-Var` (`Δ ⊢ Forget a`), and well-formedness only in `a ∈ Δ.names`.
So every BC judgement used by the LLBCα invariant is monotone in the forget
constraints and in the names of `Δ`.
-/

namespace BorrowCheck.BC

/-- Proven together: the judgements are mutually defined. -/
private theorem subtypeBlock_tyVarMono {D : DeclCtx} {Δ Δ' : TyVarCtx}
    (hf : ∀ a, TyVarForget Δ a → TyVarForget Δ' a) :
    (∀ {Γ : LftCtx} {v₀ v₁ : Value} (h : SharedSubtype D Δ Γ v₀ v₁),
      (fun Γ v₀ v₁ _ => SharedSubtype D Δ' Γ v₀ v₁) Γ v₀ v₁ h) ∧
    (∀ {Γ : LftCtx} {Α : LftSet} {v₀ v₁ : Value} (h : Subtype D Δ Γ Α v₀ v₁),
      (fun Γ Α v₀ v₁ _ => Subtype D Δ' Γ Α v₀ v₁) Γ Α v₀ v₁ h) ∧
    (∀ {Γ : LftCtx} {Α : LftSet} {inside : Bool} {v : Value}
      (h : Forgettable D Δ Γ Α inside v),
      (fun Γ Α inside v _ => Forgettable D Δ' Γ Α inside v) Γ Α inside v h) := by
  refine ⟨@SharedSubtype.rec D Δ
      (fun Γ v₀ v₁ _ => SharedSubtype D Δ' Γ v₀ v₁)
      (fun Γ p τ τ' _ => SharedSubtypeV D Δ' Γ p τ τ')
      (fun Γ Α v₀ v₁ _ => Subtype D Δ' Γ Α v₀ v₁)
      (fun Γ p τ τ' _ => SubtypeV D Δ' Γ p τ τ')
      (fun Γ Α inside v _ => Forgettable D Δ' Γ Α inside v)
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
      (fun Γ v₀ v₁ _ => SharedSubtype D Δ' Γ v₀ v₁)
      (fun Γ p τ τ' _ => SharedSubtypeV D Δ' Γ p τ τ')
      (fun Γ Α v₀ v₁ _ => Subtype D Δ' Γ Α v₀ v₁)
      (fun Γ p τ τ' _ => SubtypeV D Δ' Γ p τ τ')
      (fun Γ Α inside v _ => Forgettable D Δ' Γ Α inside v)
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
    @Forgettable.rec D Δ
      (fun Γ v₀ v₁ _ => SharedSubtype D Δ' Γ v₀ v₁)
      (fun Γ p τ τ' _ => SharedSubtypeV D Δ' Γ p τ τ')
      (fun Γ Α v₀ v₁ _ => Subtype D Δ' Γ Α v₀ v₁)
      (fun Γ p τ τ' _ => SubtypeV D Δ' Γ p τ τ')
      (fun Γ Α inside v _ => Forgettable D Δ' Γ Α inside v)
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
      intros; rename_i he₀ he₁ _ ih
      exact .symbolicSubtype he₀ he₁ ih
  case sIfThenElse =>
      intros; rename_i he₀ he₁ _ _ ih₀ ih₁
      exact .ifThenElse he₀ he₁ ih₀ ih₁
  case sRefl => intros; rename_i heq; exact SharedSubtype.refl heq
  case sResLoan =>
      intros; rename_i he₀ he₁ hα hβ hp _ _ ihc ihf
      exact .resLoan he₀ he₁ hα hβ hp ihc ihf
  case sResBorrow =>
      intros; rename_i he₀ he₁ hα hβ _ _ ihp ihf
      exact .resBorrow he₀ he₁ hα hβ ihp ihf
  case sResLoanActivate =>
      intros; rename_i he₀ he₁ hd hpc hcf
      exact .resLoanActivate he₀ he₁ hd hpc hcf
  case sResBorrowActivate =>
      intros; rename_i he₀ he₁ hd
      exact .resBorrowActivate he₀ he₁ hd
  case sResLoanDeadRight =>
      intros; rename_i he₀ he₁ hd hpc hcf
      exact .resLoanDeadRight he₀ he₁ hd hpc hcf
  case sResBorrowRight =>
      intros; rename_i he₀ he₁
      exact .resBorrowRight he₀ he₁
  case sTransRule =>
      intros; rename_i ih₀ ih₁
      exact .transRule ih₀ ih₁
  case sMutBorrow =>
      intros; rename_i he0 he1 hle _ _ ihp ihc
      exact SharedSubtype.mutBorrow he0 he1 hle ihp ihc
  case sShrBorrow =>
      intros; rename_i he0 he1 hlt _ ih
      exact SharedSubtype.shrBorrow he0 he1 hlt ih
  case sMutLoan =>
      intros; rename_i he0 he1 hlt _ ih
      exact SharedSubtype.mutLoan he0 he1 hlt ih
  case sShrLoan =>
      intros; rename_i he0 he1 _ ih
      exact SharedSubtype.shrLoan he0 he1 ih
  case sBox =>
      intros; rename_i he0 he1 _ ih
      exact SharedSubtype.box he0 he1 ih
  case sTuple =>
      intros; rename_i he0 he1 hlen _ ih
      exact SharedSubtype.tuple he0 he1 hlen ih
  case sBot =>
      intros; rename_i he0 he1 hcompat
      exact SharedSubtype.bot he0 he1 hcompat
  case sMutLoanDeadLeft =>
      intros; rename_i he0 he1 hdead _ ih
      exact SharedSubtype.mutLoanDeadLeft he0 he1 hdead ih
  case sShrLoanLeft =>
      intros; rename_i he0 he1 _ ih
      exact SharedSubtype.shrLoanLeft he0 he1 ih
  case sMutLoanRight =>
      intros; rename_i he0 he1 _ ih
      exact SharedSubtype.mutLoanRight he0 he1 ih
  case sShrLoanRight =>
      intros; rename_i he0 he1 _ ih
      exact SharedSubtype.shrLoanRight he0 he1 ih
  case sAdt =>
      intros
      rename_i he0 he1 hd hlenα hlft hlenτ _ ihs
      exact SharedSubtype.adt he0 he1 hd hlenα hlft hlenτ ihs
  case sCons =>
      intros; rename_i he0 he1 hlenτ hargs hlenυ _ ihυ
      exact SharedSubtype.cons he0 he1 hlenτ hargs hlenυ ihυ
  case sConsAdt =>
      intros; rename_i he0 he1 hd hlenα hlenτ hargs hcs hwf' hn hfields hlenυ _ ihυ
      exact SharedSubtype.consAdt he0 he1 hd hlenα hlenτ hargs (fun j hj hcj => (hcs j hj hcj)) hwf' hn hfields hlenυ ihυ
  case sAdtStruct =>
      intros
      rename_i he0 he1 hd hlenα hone hlenτ hargs hfields hlenυ _ ihυ
      exact SharedSubtype.adtStruct he0 he1 hd hlenα hone hlenτ hargs hfields hlenυ ihυ
  case sCovariant => intros; rename_i _ ih; exact .covariant ih
  case sContravariant => intros; rename_i _ ih; exact .contravariant ih
  case sInvariant =>
      intros; rename_i _ _ ih ih'
      exact .invariant ih ih'
  case sFnPtr =>
      intro Γ _ _ _ _ _ _ _ _ _ he0 he1 hlen L hsat _ _ ihargs ihret
      exact SharedSubtype.fnPtr he0 he1 hlen L hsat ihargs ihret
  case literalValue => intros; exact .literalValue (by assumption) (by assumption)
  case symbolicElim => intros; exact .symbolicElim (by assumption) (by assumption)
  case symbolicSubtype =>
      intros; rename_i he₀ he₁ _ ih
      exact .symbolicSubtype he₀ he₁ ih
  case ifThenElse =>
      intros; rename_i he₀ he₁ _ _ ih₀ ih₁
      exact .ifThenElse he₀ he₁ ih₀ ih₁
  case fSymbolic => intros; exact .symbolic (by assumption)
  case fIfThenElse =>
      intros; rename_i hv _ _ ih₀ ih₁
      exact .ifThenElse hv ih₀ ih₁
  case refl => intros; rename_i he₀; exact .refl he₀
  case resLoan =>
      intros; rename_i he₀ he₁ hα hβ _ _ _ ihp ihc ihf
      exact .resLoan he₀ he₁ hα hβ ihp ihc ihf
  case resBorrow =>
      intros; rename_i he₀ he₁ hα hβ _ _ ihp ihf
      exact .resBorrow he₀ he₁ hα hβ ihp ihf
  case resLoanActivate =>
      intros; rename_i he₀ he₁ hd hcf _ ih
      exact .resLoanActivate he₀ he₁ hd hcf ih
  case resBorrowActivate =>
      intros; rename_i he₀ he₁ hd
      exact .resBorrowActivate he₀ he₁ hd
  case resLoanDeadRight =>
      intros; rename_i he₀ he₁ hd hpc hcf
      exact .resLoanDeadRight he₀ he₁ hd hpc hcf
  case resBorrowRight =>
      intros; rename_i he₀ he₁
      exact .resBorrowRight he₀ he₁
  case fResLoan =>
      intros; rename_i hv _ _ ihc ihf
      exact .resLoan hv ihc ihf
  case fResBorrow =>
      intros; rename_i hv _ ih
      exact .resBorrow hv ih
  case transRule =>
      intros; rename_i ih₀ ih₁
      exact .transRule ih₀ ih₁
  case mutBorrow =>
      intros; rename_i he0 he1 hle _ _ ihp ihc
      exact .mutBorrow he0 he1 hle ihp ihc
  case shrBorrow =>
      intros; rename_i he0 he1 hle _ ihs
      exact .shrBorrow he0 he1 hle ihs
  case mutLoan =>
      intros; rename_i he0 he1 hle _ ih
      exact .mutLoan he0 he1 hle ih
  case shrLoan =>
      intros; rename_i he0 he1 hle _ ih
      exact .shrLoan he0 he1 hle ih
  case shrLoanSubsumed =>
      intros; rename_i he0 he1 hmem hle _ ih
      exact .shrLoanSubsumed he0 he1 hmem hle ih
  case box =>
      intros; rename_i he0 he1 _ ih
      exact .box he0 he1 ih
  case tuple =>
      intros; rename_i he0 he1 hlen _ ih
      exact .tuple he0 he1 hlen ih
  case bot =>
      intros; rename_i he0 he1 _ hcompat ih
      exact .bot he0 he1 ih hcompat
  case mutLoanDeadLeft =>
      intros; rename_i he0 he1 hdead _ ih
      exact .mutLoanDeadLeft he0 he1 hdead ih
  case shrLoanDeadLeft =>
      intros; rename_i he0 he1 hdead _ ih
      exact .shrLoanDeadLeft he0 he1 hdead ih
  case mutLoanRight =>
      intros; rename_i he0 he1 _ _ ih ihf
      exact .mutLoanRight he0 he1 ih ihf
  case mutLoanSame =>
      intros; rename_i he0 he1 _ ih
      exact .mutLoanSame he0 he1 ih
  case shrLoanRight =>
      intros; rename_i he0 he1 _ ih
      exact .shrLoanRight he0 he1 ih
  case adt =>
      intros
      rename_i he0 he1 hd hlenα hlft hlenτ _ ih
      exact .adt he0 he1 hd hlenα hlft hlenτ ih
  case cons =>
      intros; rename_i he0 he1 hlenτ hargs hlenυ _ ihυ
      exact .cons he0 he1 hlenτ hargs hlenυ ihυ
  case consAdt =>
      intros; rename_i he0 he1 hd hlenα hlenτ hargs hcs hwf' hn hfields hlenυ _ ihυ
      exact .consAdt he0 he1 hd hlenα hlenτ hargs (fun j hj hcj => (hcs j hj hcj)) hwf' hn hfields hlenυ ihυ
  case adtStruct =>
      intros
      rename_i he0 he1 hd hlenα hone hlenτ hargs hfields hlenυ _ ihυ
      exact .adtStruct he0 he1 hd hlenα hone hlenτ hargs hfields hlenυ ihυ
  case covariant => intros; rename_i _ ih; exact .covariant ih
  case contravariant => intros; rename_i _ ih; exact .contravariant ih
  case invariant =>
      intros; rename_i _ _ ih ih'
      exact .invariant ih ih'
  case fVar => intros; rename_i hv hconstraint; exact .var hv (hf _ hconstraint)
  case fBox => intros; rename_i hv _ ih; exact .box hv ih
  case fTuple =>
      intros; rename_i hv _ ih
      exact .tuple hv ih
  case fLit => intros; rename_i hv; exact .lit hv
  case fMutBorrow =>
      intros; rename_i hv _ _ ihs ihc
      exact .mutBorrow hv ihs ihc
  case fShrBorrow => intros; rename_i hv; exact .shrBorrow hv
  case fMutLoan =>
      intros; rename_i hv _ hallow ih
      exact .mutLoan hv ih hallow
  case fShrLoan =>
      intros; rename_i hv _ hallow ih
      exact .shrLoan hv ih hallow
  case fAdt =>
      intros; rename_i hv hd hlenα hlenτ hlft _ ih
      exact .adt hv hd hlenα hlenτ hlft ih
  case fCons =>
      intros; rename_i hv hd hlenτ hn hlenυ _ ih
      exact .cons hv hd hlenτ hn hlenυ ih
  case fStruct =>
      intros; rename_i hv hd hlenα hlenτ hone hτf _ ih
      exact .struct hv hd hlenα hlenτ hone hτf ih
  case fBot => intros; rename_i hv; exact .bot hv
  case fnPtr =>
      intro Γ _ _ _ _ _ _ _ _ _ _ he0 he1 hlen L hsat _ _ ihargs ihret
      exact Subtype.fnPtr he0 he1 hlen L hsat ihargs ihret
  case fFnPtr => intros; exact .fnPtr (by assumption)

/-- Shared subtyping is monotone in the forget constraints of `Δ`. -/
theorem SharedSubtype.tyVarMono {D : DeclCtx} {Δ Δ' : TyVarCtx} {Γ : LftCtx}
    {v₀ v₁ : Value} (hf : ∀ a, TyVarForget Δ a → TyVarForget Δ' a)
    (h : SharedSubtype D Δ Γ v₀ v₁) : SharedSubtype D Δ' Γ v₀ v₁ :=
  (subtypeBlock_tyVarMono hf).1 h

/-- Subtyping is monotone in the forget constraints of `Δ`. -/
theorem Subtype.tyVarMono {D : DeclCtx} {Δ Δ' : TyVarCtx} {Γ : LftCtx} {Α : LftSet}
    {v₀ v₁ : Value} (hf : ∀ a, TyVarForget Δ a → TyVarForget Δ' a)
    (h : Subtype D Δ Γ Α v₀ v₁) : Subtype D Δ' Γ Α v₀ v₁ :=
  (subtypeBlock_tyVarMono hf).2.1 h

/-- Forgettability is monotone in the forget constraints of `Δ`. -/
theorem Forgettable.tyVarMono {D : DeclCtx} {Δ Δ' : TyVarCtx} {Γ : LftCtx} {Α : LftSet}
    {inside : Bool} {v : Value} (hf : ∀ a, TyVarForget Δ a → TyVarForget Δ' a)
    (h : Forgettable D Δ Γ Α inside v) : Forgettable D Δ' Γ Α inside v :=
  (subtypeBlock_tyVarMono hf).2.2 h

/-- Well-formedness is monotone in the names of `Δ`. -/
theorem Value.WellFormedL.tyVarMono {D : DeclCtx} {Δ Δ' : TyVarCtx}
    (hn : ∀ a, a ∈ Δ.names → a ∈ Δ'.names) :
    ∀ {τ : Value}, τ.WellFormedL D Δ → τ.WellFormedL D Δ' := by
  intro τ
  induction τ using Value.induct with
  | lit _ => intro _; rw [Value.WellFormedL.lit_iff]; trivial
  | var a =>
      intro h
      rw [Value.WellFormedL.var_iff] at h ⊢
      exact hn a h
  | tuple τs ih =>
      intro h
      rw [Value.WellFormedL.tuple_iff] at h ⊢
      exact fun w hw => ih w hw (h w hw)
  | mutBorrow _ τ_p τ_c ihp ihc =>
      intro h
      rw [Value.WellFormedL.mutBorrow_iff] at h ⊢
      exact ⟨h.1, ihp h.2.1, ihc h.2.2⟩
  | shrBorrow _ _ ih =>
      intro h
      rw [Value.WellFormedL.shrBorrow_iff] at h ⊢
      exact ih h
  | mutLoan _ _ ih =>
      intro h
      rw [Value.WellFormedL.mutLoan_iff] at h ⊢
      exact ih h
  | shrLoan _ _ ih =>
      intro h
      rw [Value.WellFormedL.shrLoan_iff] at h ⊢
      exact ih h
  | resLoan _ _ _ _ _ ihp ihc ihf =>
      intro h
      rw [Value.WellFormedL.resLoan_iff] at h ⊢
      exact ⟨h.1, h.2.1, ihp h.2.2.1, ihc h.2.2.2.1, ihf h.2.2.2.2⟩
  | resBorrow _ _ _ _ ihp ihf =>
      intro h
      rw [Value.WellFormedL.resBorrow_iff] at h ⊢
      exact ⟨h.1, ihp h.2.1, ihf h.2.2⟩
  | box _ ih =>
      intro h
      rw [Value.WellFormedL.box_iff] at h ⊢
      exact ih h
  | adt T αs τs ih =>
      intro h
      rw [Value.WellFormedL.adt_iff] at h ⊢
      exact ⟨h.1, fun w hw => ih w hw (h.2 w hw)⟩
  | cons T n τs υs ihτ ihυ =>
      intro h
      rw [Value.WellFormedL.cons_iff] at h ⊢
      exact ⟨fun w hw => ihτ w hw (h.1 w hw), h.2.1, fun w hw => ihυ w hw (h.2.2 w hw)⟩
  | bot _ ih =>
      intro h
      rw [Value.WellFormedL.bot_iff] at h ⊢
      exact ih h
  | fnPtr n C τs τ ihs ih =>
      intro h
      rw [Value.WellFormedL.fnPtr_iff] at h ⊢
      exact ⟨fun w hw => ihs w hw (h.1 w hw), ih h.2⟩
  | symbolic s l => intro _; rw [Value.WellFormedL.symbolic_iff]; trivial
  | ifThenElse s τ₀ τ₁ ih₀ ih₁ =>
      intro h
      rw [Value.WellFormedL.ifThenElse_iff] at h ⊢
      exact ⟨h.1, ih₀ h.2.1, ih₁ h.2.2⟩

/-- Closed well-formedness is monotone in the names of `Δ`. -/
theorem Value.WellFormed.tyVarMono {D : DeclCtx} {Δ Δ' : TyVarCtx}
    (hn : ∀ a, a ∈ Δ.names → a ∈ Δ'.names) {τ : Value}
    (h : τ.WellFormed D Δ) : τ.WellFormed D Δ' :=
  ⟨h.1, Value.WellFormedL.tyVarMono hn h.2⟩

/-- Callability is monotone in the callable constraints of `Δ`. -/
theorem Value.CallableAt.tyVarMono {D : DeclCtx} {Δ Δ' : TyVarCtx}
    {live : Option LftVar → List Nat → Prop}
    (hc : ∀ a, TyVarCallable Δ a → TyVarCallable Δ' a) :
    ∀ (τ : Value) {A : List Nat}, τ.CallableAt D Δ live A → τ.CallableAt D Δ' live A := by
  intro τ
  induction τ using Value.induct with
  | lit => intro _ _; simp only [Value.CallableAt]
  | var a =>
      intro _ h
      simp only [Value.CallableAt] at h ⊢
      exact hc a h
  | tuple τs ih =>
      intro _ h
      simp only [Value.CallableAt] at h ⊢
      exact fun τ hτ => ih τ hτ (h τ hτ)
  | mutBorrow α τ_p τ_c ihp ihc =>
      intro _ h
      simp only [Value.CallableAt] at h ⊢
      exact ⟨h.1, ihp h.2.1, ihc h.2.2⟩
  | shrBorrow α τ ih =>
      intro _ h
      simp only [Value.CallableAt] at h ⊢
      exact ⟨h.1, ih h.2⟩
  | box τ ih =>
      intro _ h
      simp only [Value.CallableAt] at h ⊢
      exact ih h
  | adt T αs τs ih =>
      intro _ h
      simp only [Value.CallableAt] at h ⊢
      obtain ⟨T_d, hT, hC, hα, hτ⟩ := h
      exact ⟨T_d, hT, hC, hα, fun τ hτ' => ih τ hτ' (hτ τ hτ')⟩
  | cons T n τs υs ihτ ihυ =>
      intro _ h
      simp only [Value.CallableAt] at h ⊢
      exact fun υ hυ => ihυ υ hυ (h υ hυ)
  | fnPtr n C τs τ ihs ih =>
      intro _ h
      simp only [Value.CallableAt] at h ⊢
      exact ⟨fun τ' hτ' => ihs τ' hτ' (h.1 τ' hτ'), ih h.2⟩
  | mutLoan =>
      intro _ h
      simp only [Value.CallableAt] at h
  | shrLoan =>
      intro _ h
      simp only [Value.CallableAt] at h
  | resLoan =>
      intro _ h
      simp only [Value.CallableAt] at h
  | resBorrow =>
      intro _ h
      simp only [Value.CallableAt] at h
  | bot =>
      intro _ h
      simp only [Value.CallableAt] at h
  | symbolic =>
      intro _ h
      simp only [Value.CallableAt] at h
  | ifThenElse =>
      intro _ h
      simp only [Value.CallableAt] at h

/-- Moveability is monotone in the move constraints of `Δ`. -/
theorem Value.isMoveable.tyVarMono {D : DeclCtx} {Δ Δ' : TyVarCtx}
    (hm : ∀ a, TyVarMove Δ a → TyVarMove Δ' a) :
    ∀ {τ : Value}, τ.isMoveable D Δ → τ.isMoveable D Δ' := by
  intro τ
  induction τ using Value.induct with
  | lit => intro _; trivial
  | var a =>
      intro h
      simp only [Value.isMoveable] at h ⊢
      exact hm a h
  | tuple τs ih =>
      intro h
      rw [Value.isMoveable_tuple] at h ⊢
      exact fun w hw => ih w hw (h w hw)
  | mutBorrow => intro _; trivial
  | shrBorrow => intro _; trivial
  | resBorrow => intro _; trivial
  | box => intro _; trivial
  | mutLoan α τ ih =>
      intro h
      simp only [Value.isMoveable] at h ⊢
      exact ⟨h.1, ih h.2⟩
  | shrLoan α τ ih =>
      intro h
      simp only [Value.isMoveable] at h ⊢
      exact ⟨h.1, ih h.2⟩
  | resLoan α τ_p τ_c β τ_f _ _ ihf =>
      intro h
      simp only [Value.isMoveable] at h ⊢
      exact ⟨h.1, h.2.1, ihf h.2.2⟩
  | adt T αs τs ih =>
      intro h
      simp only [Value.isMoveable] at h ⊢
      obtain ⟨T_d, C, hd, hC, hsel⟩ := h
      refine ⟨T_d, C, hd, hC, ?_⟩
      clear hd hC
      induction τs generalizing C with
      | nil => trivial
      | cons τ τs ihs =>
          cases C with
          | nil => trivial
          | cons b bs =>
              simp only [Values.isMoveableSel] at hsel ⊢
              exact ⟨fun hb => ih τ (List.mem_cons_self ..) (hsel.1 hb),
                ihs (fun w hw => ih w (List.mem_cons_of_mem _ hw)) bs hsel.2⟩
  | cons T n τs υs _ ihυ =>
      intro h
      simp only [Value.isMoveable] at h ⊢
      have key : ∀ (ws : List Value), (∀ w ∈ ws, w ∈ υs) →
          Values.isMoveable D Δ ws → Values.isMoveable D Δ' ws := by
        intro ws
        induction ws with
        | nil => intro _ _; trivial
        | cons w ws ihw =>
            intro hsub hws
            simp only [Values.isMoveable] at hws ⊢
            exact ⟨ihυ w (hsub w (List.mem_cons_self ..)) hws.1,
              ihw (fun x hx => hsub x (List.mem_cons_of_mem _ hx)) hws.2⟩
      exact key υs (fun _ hw => hw) h
  | bot => intro _; trivial
  | fnPtr => intro _; trivial
  | symbolic => intro _; trivial
  | ifThenElse s τ₀ τ₁ ih₀ ih₁ =>
      intro h
      simp only [Value.isMoveable] at h ⊢
      exact ⟨ih₀ h.1, ih₁ h.2⟩

end BorrowCheck.BC

end
