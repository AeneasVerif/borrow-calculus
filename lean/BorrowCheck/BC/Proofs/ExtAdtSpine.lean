module

public import BorrowCheck.BC.Proofs.ExtShrSpine
public import BorrowCheck.BC.Proofs.ExtScalarView

@[expose] public section

/-!
# Extended subtyping towards an ADT, constructor or scalar type below loans

The ADT and scalar counterparts of `BC.Proofs.ExtShrSpine`, without the chain of the cores.
- An extended subtyping derivation whose target is an ADT or constructor type below dead loans
  (`Value.AdtSpine`) has a source of the same kind, in every context and every mode whose lifetime
  (for `shared-exists(ρ^?)`) is not dead: the loans can only be removed by the `-Dead-Left` and
  shared-loan rules, the `-Exists` loan rules relate a loan of lifetime `β` with `Γ ⊢ ρ^? ≤ β`,
  which is not dead, and the steps between the cores (ExtSubtype-Adt, -Cons, -Cons-Adt,
  -Adt-Struct and the `-View` rules) keep the head kind.
- An extended subtyping derivation whose target is a literal or symbolic type below loans
  (`Value.ScalarCore`) has a source of the same kind, a symbolic core keeping its symbol, in every
  context and every mode (the deadness of the loans crossed is `ExtSubtype.copyableD_live`).

Proof-only.
-/

namespace BorrowCheck.BC

/-- An ADT or constructor type under loans whose mutable and reserved (future) loans are dead in
    `Γ`. Proof-only. -/
def Value.AdtSpine (Γ : LftCtx) : Value → Prop
  | .adt _ _ _ => True
  | .cons _ _ _ _ => True
  | .mutLoan α τ => LftDead Γ (LftVar.toFree? α) ∧ τ.AdtSpine Γ
  | .shrLoan _ τ => τ.AdtSpine Γ
  | .resLoan _ _ _ β τ_f => LftDead Γ (LftVar.toFree? β) ∧ τ_f.AdtSpine Γ
  | _ => False

/-- An ADT or constructor type under loans (through the future type of a reserved loan).
    Proof-only. -/
def Value.AdtCore : Value → Prop
  | .adt _ _ _ => True
  | .cons _ _ _ _ => True
  | .mutLoan _ τ => τ.AdtCore
  | .shrLoan _ τ => τ.AdtCore
  | .resLoan _ _ _ _ τ_f => τ_f.AdtCore
  | _ => False

/-- The constructor `c` of `T` is chosen by an ADT or constructor type under loans (through the
    future type of a reserved loan): a constructor type `T::c`, or the ADT `T` when it is a
    structure (`c = 0`). Proof-only. -/
def Value.AdtChoice (D : DeclCtx) (T : String) (c : Nat) : Value → Prop
  | .adt U _ _ => U = T ∧ c = 0 ∧ ∃ T_d, D.HasTypeDecl T T_d ∧ T_d.constructors.length = 1
  | .cons U n _ _ => U = T ∧ n = c
  | .mutLoan _ τ => τ.AdtChoice D T c
  | .shrLoan _ τ => τ.AdtChoice D T c
  | .resLoan _ _ _ _ τ_f => τ_f.AdtChoice D T c
  | _ => False

/-- A literal or symbolic type (`S = none`), or a symbolic type of symbol `s` (`S = some s`),
    under loans (through the future type of a reserved loan). Proof-only. -/
def Value.ScalarCore (S : Option SymbolId) : Value → Prop
  | .lit _ => S = none
  | .symbolic s _ => S = none ∨ S = some s
  | .mutLoan _ τ => τ.ScalarCore S
  | .shrLoan _ τ => τ.ScalarCore S
  | .resLoan _ _ _ _ τ_f => τ_f.ScalarCore S
  | _ => False

private theorem strict_live (m : ExtSubtypeMode) (Γ : LftCtx) :
    ∀ ρ, m.strict = .sharedExists ρ → ¬ LftDead Γ ρ :=
  fun ρ h => m.strict_ne_sharedExists ρ h

/-- **Extended subtyping towards an ADT spine comes from an ADT spine**, in every context, when
    the lifetime of a `shared-exists(ρ^?)` mode is not dead. -/
theorem ExtSubtype.adtSpine_back {D : DeclCtx} {Δ : TyVarCtx} {Γ : ExtLftCtx} {Α : LftSet}
    {m : ExtSubtypeMode} {τ τ' : Value} (h : ExtSubtype D Δ Γ Α m τ τ')
    (hρ : ∀ ρ, m = .sharedExists ρ → ¬ LftDead Γ.ctx ρ) (hs : τ'.AdtSpine Γ.ctx) :
    τ.AdtSpine Γ.ctx := by
  revert hρ hs
  apply ExtSubtype.recAll
    (motive_1 := fun Γ _ m τ τ' _ => (∀ ρ, m = .sharedExists ρ → ¬ LftDead Γ.ctx ρ) →
      τ'.AdtSpine Γ.ctx → τ.AdtSpine Γ.ctx)
    (motive_2 := fun _ _ _ _ _ _ => True)
    (motive_3 := fun _ _ _ _ _ _ => True) (t := h)
  case refl =>
    intro Γ Α m v₀ v₁ τ he₀ he₁ _ _ hs
    subst he₀ he₁
    exact hs
  case transRule =>
    intro Γ Α m v₀ v₁ v₂ _ _ ih₀ ih₁ hρ hs
    exact ih₀ hρ (ih₁ hρ hs)
  case mutLoan =>
    intro Γ Α m v₀ v₁ α β τ τ' he₀ he₁ hle _ _ ih _ hs
    subst he₀ he₁
    simp only [Value.AdtSpine, LftVar.toFree?_monadLift] at hs ⊢
    exact ⟨hs.1.leDead hle, ih (strict_live m _) hs.2⟩
  case resLoan =>
    intro Γ Α m v₀ v₁ α α' β β' τ_p τ'_p τ_c τ'_c τ_f τ'_f he₀ he₁ _ hle _ _ _ _ _ _ ihf _ hs
    subst he₀ he₁
    simp only [Value.AdtSpine, LftVar.toFree?_monadLift] at hs ⊢
    exact ⟨hs.1.leDead hle, ihf (strict_live m _) hs.2⟩
  case resLoanActivate =>
    intro Γ Α m v₀ v₁ α β β' τ_p τ_c τ_f τ'_f he₀ he₁ _ _ hle _ _ _ _ _ ih _ hs
    subst he₀ he₁
    simp only [Value.AdtSpine, LftVar.toFree?_monadLift] at hs ⊢
    exact ⟨hs.1.leDead hle, ih (strict_live m _) hs.2⟩
  case resLoanDeadRight =>
    intro Γ Α m v₀ v₁ α β τ_p τ_c τ_f he₀ he₁ _ _ _ _ _ _ _ _ hs
    subst he₀ he₁
    simp only [Value.AdtSpine, LftVar.toFree?_monadLift] at hs ⊢
    exact hs
  case shrLoan =>
    intro Γ Α m v₀ v₁ α β τ τ' he₀ he₁ _ _ _ ih hρ hs
    subst he₀ he₁
    simp only [Value.AdtSpine] at hs ⊢
    exact ih hρ hs
  case shrLoanSubsumed =>
    intro Γ Α m v₀ v₁ α β τ τ' he₀ he₁ _ _ _ _ _ ih hρ hs
    subst he₀ he₁
    simp only [Value.AdtSpine] at hs ⊢
    exact ih hρ hs
  case mutLoanDeadLeft =>
    intro Γ Α m v₀ v₁ α τ τ' he₀ he₁ _ hdead _ ih _ hs
    subst he₀ he₁
    simp only [Value.AdtSpine, LftVar.toFree?_monadLift] at hs ⊢
    exact ⟨hdead, ih (strict_live m _) hs⟩
  case shrLoanDeadLeft =>
    intro Γ Α m v₀ v₁ α τ τ' he₀ he₁ _ _ _ ih hρ hs
    subst he₀ he₁
    simp only [Value.AdtSpine] at hs ⊢
    exact ih hρ hs
  case sharedShrLoanLeft =>
    intro Γ Α m v₀ v₁ α τ τ' he₀ he₁ _ _ ih hρ hs
    subst he₀ he₁
    exact ih hρ hs
  case mutLoanRight =>
    intro Γ Α m v₀ v₁ α τ τ' he₀ he₁ _ _ _ _ ih _ _ hs
    subst he₀ he₁
    simp only [Value.AdtSpine, LftVar.toFree?_monadLift] at hs
    have e : (Γ.seal.kill α).ctx = Γ.ctx := LftCtx.kill_eq_of_dead hs.1
    rw [e] at ih
    exact ih (strict_live m _) hs.2
  case mutLoanSame =>
    intro Γ Α m v₀ v₁ α τ τ' he₀ he₁ _ _ ih _ hs
    subst he₀ he₁
    simp only [Value.AdtSpine, LftVar.toFree?_monadLift] at hs
    exact ih (strict_live m _) hs.2
  case shrLoanRight =>
    intro Γ Α m v₀ v₁ α τ τ' he₀ he₁ _ _ ih hρ hs
    subst he₀ he₁
    simp only [Value.AdtSpine] at hs
    exact ih hρ hs
  case sharedMutLoanRight =>
    intro Γ Α m v₀ v₁ α τ τ' he₀ he₁ _ _ _ ih _ hs
    subst he₀ he₁
    simp only [Value.AdtSpine, LftVar.toFree?_monadLift] at hs
    have e : (Γ.seal.kill α).ctx = Γ.ctx := LftCtx.kill_eq_of_dead hs.1
    rw [e] at ih
    exact ih (fun _ h => by cases h) hs.2
  case sharedResLoan =>
    intro Γ Α m v₀ v₁ α α' β β' τ_p τ'_p τ_c τ'_c τ_f τ'_f he₀ he₁ _ _ hle _ _ _ _ _ ihf _ hs
    subst he₀ he₁
    simp only [Value.AdtSpine, LftVar.toFree?_monadLift] at hs ⊢
    exact ⟨hs.1.leDead hle, ihf (fun _ h => by cases h) hs.2⟩
  case sharedResLoanActivate =>
    intro Γ Α m v₀ v₁ α β τ_p τ_c τ_f he₀ he₁ _ _ _ _ _ _ hs
    subst he₀ he₁
    simp only [Value.AdtSpine, LftVar.toFree?_monadLift] at hs ⊢
    exact hs
  case sharedMutLoanExists =>
    intro Γ Α m v₀ v₁ ρ α β τ τ' he₀ he₁ hm hle _ _ _ hρ hs
    subst he₀ he₁
    simp only [Value.AdtSpine, LftVar.toFree?_monadLift] at hs
    exact absurd (hs.1.leDead hle) (hρ ρ hm)
  case sharedResLoanExists =>
    intro Γ Α m v₀ v₁ ρ α α' β β' τ_p τ'_p τ_c τ'_c τ_f τ'_f he₀ he₁ hm _ hle _ _ _ _ _ _ hρ hs
    subst he₀ he₁
    simp only [Value.AdtSpine, LftVar.toFree?_monadLift] at hs
    exact absurd (hs.1.leDead hle) (hρ ρ hm)
  case adt | cons | consAdt | adtStruct | sharedAdtStructView | sharedConsAdtView =>
    intros
    subst_vars
    simp only [Value.AdtSpine]
  case literalValue | mutBorrow | shrBorrow | resBorrow | resBorrowActivate | resBorrowRight
  | box | bot | tuple | symbolicElim | symbolicSubtype | ifThenElse | sharedBot
  | mutBorrowExists | sharedResBorrowExists =>
    intros
    rename_i hs
    subst_vars
    simp [Value.AdtSpine, Literal.Val.toType] at hs
  case fnPtr =>
    intro Γ _ _ _ _ _ _ _ γ δ _ _ _ C' _ _ _ _ βs _ _ _ hγ hΓ' hv₀ hv₁ hlen hfr hC' hΓ'' hδ hΓ'''
      hιlen hιlive hC hsat hargs hret _ _ _ hs
    obtain ⟨_, _, _, rfl⟩ := Value.eq_fnPtr_of_mapOptLifetimes hv₁
    simp [Value.AdtSpine] at hs
  case covariant | contravariant | invariant =>
    intros
    trivial
  case fVar | fBox | fLit | fShrBorrow | fBot | fFnPtr | fTuple | fMutLoan | fShrLoan
  | fMutBorrow | fResBorrow | fResLoan | fAdt | fCons | fConsExists | fStruct | fSymbolic
  | fIfThenElse =>
    intros
    trivial

/-- **Extended subtyping towards a scalar core comes from a scalar core**, in every context
    and every mode: a symbolic core stays symbolic with the same symbol. -/
theorem ExtSubtype.scalarCore_back {D : DeclCtx} {Δ : TyVarCtx} {Γ : ExtLftCtx} {Α : LftSet}
    {m : ExtSubtypeMode} {τ τ' : Value} (h : ExtSubtype D Δ Γ Α m τ τ')
    {S : Option SymbolId} (hs : τ'.ScalarCore S) : τ.ScalarCore S := by
  induction h using ExtSubtype.recScalar
  case refl ha hb _ =>
    subst ha hb
    exact hs
  case transRule ihab ihbc =>
    exact ihab (ihbc hs)
  case literalValue ha hb =>
    subst ha hb
    exact hs
  case symbolicElim ha hb _ =>
    subst ha hb
    exact Or.inl hs
  case symbolicSubtype ha hb _ _ ih =>
    subst ha hb
    exact hs
  case mutLoan | sharedMutLoanExists | resLoan | sharedResLoan | sharedResLoanExists
  | resLoanActivate | sharedResLoanActivate | resLoanDeadRight | shrLoan | mutLoanDeadLeft
  | shrLoanDeadLeft | sharedShrLoanLeft | sharedMutLoanRight | mutLoanSame | mutLoanRight
  | shrLoanSubsumed | shrLoanRight =>
    subst_vars
    simp_all [Value.ScalarCore]
  case mutBorrow | shrBorrow | resBorrow | resBorrowActivate | resBorrowRight
  | box | tuple | bot | sharedBot | adt | cons | consAdt | adtStruct | ifThenElse
  | mutBorrowExists | sharedResBorrowExists | sharedAdtStructView | sharedConsAdtView =>
    subst_vars
    simp [Value.ScalarCore] at hs
  case fnPtr hτ' _ _ _ _ _ _ _ _ _ _ _ _ _ _ =>
    obtain ⟨_, _, _, rfl⟩ := Value.eq_fnPtr_of_mapOptLifetimes hτ'
    simp [Value.ScalarCore] at hs

/-- **Extended subtyping towards an ADT core comes from an ADT core**, in every context and
    every mode. -/
theorem ExtSubtype.adtCore_back {D : DeclCtx} {Δ : TyVarCtx} {Γ : ExtLftCtx} {Α : LftSet}
    {m : ExtSubtypeMode} {τ τ' : Value} (h : ExtSubtype D Δ Γ Α m τ τ')
    (hs : τ'.AdtCore) : τ.AdtCore := by
  induction h using ExtSubtype.recScalar
  case refl ha hb _ =>
    subst ha hb
    exact hs
  case transRule ihab ihbc =>
    exact ihab (ihbc hs)
  case adt | cons | consAdt | adtStruct | sharedAdtStructView | sharedConsAdtView =>
    subst_vars
    trivial
  case mutLoan | sharedMutLoanExists | resLoan | sharedResLoan | sharedResLoanExists
  | resLoanActivate | sharedResLoanActivate | resLoanDeadRight | shrLoan | mutLoanDeadLeft
  | shrLoanDeadLeft | sharedShrLoanLeft | sharedMutLoanRight | mutLoanSame | mutLoanRight
  | shrLoanSubsumed | shrLoanRight =>
    subst_vars
    simp_all [Value.AdtCore]
  case literalValue | symbolicElim | symbolicSubtype | mutBorrow | shrBorrow | resBorrow
  | resBorrowActivate | resBorrowRight | box | tuple | bot | sharedBot | ifThenElse
  | mutBorrowExists | sharedResBorrowExists =>
    subst_vars
    simp [Value.AdtCore, Literal.Val.toType] at hs
  case fnPtr hτ' _ _ _ _ _ _ _ _ _ _ _ _ _ _ =>
    obtain ⟨_, _, _, rfl⟩ := Value.eq_fnPtr_of_mapOptLifetimes hτ'
    simp [Value.AdtCore] at hs

private theorem adtChoice_fold {D : DeclCtx} {T U : String} {T_d : TypeDecl} {c n : Nat}
    (hT : D.HasTypeDecl U T_d) (hn : n < T_d.constructors.length)
    (h : U = T ∧ c = 0 ∧ ∃ T_d, D.HasTypeDecl T T_d ∧ T_d.constructors.length = 1) :
    U = T ∧ n = c := by
  obtain ⟨rfl, rfl, T_d', hT', hone⟩ := h
  cases hT.unique hT'
  exact ⟨rfl, by omega⟩

/-- **The constructor chosen by an extended subtyping target is chosen by its source**, in every
    context and every mode (folding a constructor into a structure, ExtSubtype-Cons-Adt and
    -Shared-Cons-Adt-View, happens at its only constructor). -/
theorem ExtSubtype.adtChoice_back {D : DeclCtx} {Δ : TyVarCtx} {Γ : ExtLftCtx} {Α : LftSet}
    {m : ExtSubtypeMode} {τ τ' : Value} (h : ExtSubtype D Δ Γ Α m τ τ') {T : String} {c : Nat}
    (hs : τ'.AdtChoice D T c) : τ.AdtChoice D T c := by
  revert hs
  apply ExtSubtype.recAll
    (motive_1 := fun _ _ _ τ τ' _ => τ'.AdtChoice D T c → τ.AdtChoice D T c)
    (motive_2 := fun _ _ _ _ _ _ => True)
    (motive_3 := fun _ _ _ _ _ _ => True) (t := h)
  case refl =>
    intro Γ Α m v₀ v₁ τ he₀ he₁ _ hs
    subst he₀ he₁
    exact hs
  case transRule =>
    intro Γ Α m v₀ v₁ v₂ _ _ ih₀ ih₁ hs
    exact ih₀ (ih₁ hs)
  case adt | cons =>
    intros
    rename_i hs
    subst_vars
    exact hs
  case consAdt =>
    intro Γ Α m v₀ v₁ U T_d n αs' τs τs' υs τf γs Γs he₀ he₁ hT _ _ _ hn _ _ _ _ _ _ _ _ _ _ _ hs
    subst he₀ he₁
    exact adtChoice_fold hT hn hs
  case sharedConsAdtView =>
    intro Γ Α m v₀ v₁ ρ U T_d n αs' τs τs' υs τf Γs he₀ he₁ _ hT hn _ _ _ _ _ _ _ _ _ _ _ _ hs
    subst he₀ he₁
    exact adtChoice_fold hT hn hs
  case adtStruct =>
    intro Γ Α m v₀ v₁ U T_d αs τs τs' υs τf γs Γs he₀ he₁ hT _ hone _ _ _ _ _ _ _ _ _ _ _ _ _ hs
    subst he₀ he₁
    obtain ⟨rfl, rfl⟩ := hs
    exact ⟨rfl, rfl, T_d, hT, hone⟩
  case sharedAdtStructView =>
    intro Γ Α m v₀ v₁ ρ U T_d αs τs τf he₀ he₁ _ hT hone _ _ _ _ _ _ hs
    subst he₀ he₁
    obtain ⟨rfl, rfl⟩ := hs
    exact ⟨rfl, rfl, T_d, hT, hone⟩
  case mutLoan | sharedMutLoanExists | resLoan | sharedResLoan | sharedResLoanExists
  | resLoanActivate | sharedResLoanActivate | resLoanDeadRight | shrLoan | mutLoanDeadLeft
  | shrLoanDeadLeft | sharedShrLoanLeft | sharedMutLoanRight | mutLoanSame | mutLoanRight
  | shrLoanSubsumed | shrLoanRight =>
    intros
    subst_vars
    simp_all only [Value.AdtChoice]
  case literalValue | symbolicElim | symbolicSubtype | mutBorrow | shrBorrow | resBorrow
  | resBorrowActivate | resBorrowRight | box | tuple | bot | sharedBot | ifThenElse
  | mutBorrowExists | sharedResBorrowExists =>
    intros
    rename_i hs
    subst_vars
    simp [Value.AdtChoice, Literal.Val.toType] at hs
  case fnPtr =>
    intro Γ _ _ _ _ _ _ _ γ δ _ _ _ C' _ _ _ _ βs _ _ _ hγ hΓ' hv₀ hv₁ hlen hfr hC' hΓ'' hδ hΓ'''
      hιlen hιlive hC hsat hargs hret _ _ hs
    obtain ⟨_, _, _, rfl⟩ := Value.eq_fnPtr_of_mapOptLifetimes hv₁
    simp [Value.AdtChoice] at hs
  case covariant | contravariant | invariant =>
    intros
    trivial
  case fVar | fBox | fLit | fShrBorrow | fBot | fFnPtr | fTuple | fMutLoan | fShrLoan
  | fMutBorrow | fResBorrow | fResLoan | fAdt | fCons | fConsExists | fStruct | fSymbolic
  | fIfThenElse =>
    intros
    trivial

/-- An ADT spine is an ADT core. -/
theorem Value.AdtSpine.adtCore {Γ : LftCtx} : ∀ {τ : Value}, τ.AdtSpine Γ → τ.AdtCore
  | .adt _ _ _, _ | .cons _ _ _ _, _ => trivial
  | .mutLoan _ τ, hs => Value.AdtSpine.adtCore (τ := τ) hs.2
  | .shrLoan _ τ, hs => Value.AdtSpine.adtCore (τ := τ) hs
  | .resLoan _ _ _ _ τ, hs => Value.AdtSpine.adtCore (τ := τ) hs.2
  | .lit _, hs | .var _, hs | .tuple _, hs | .box _, hs | .mutBorrow _ _ _, hs
  | .resBorrow _ _ _ _, hs | .bot _, hs | .fnPtr _ _ _ _, hs | .shrBorrow _ _, hs
  | .symbolic _ _, hs | .ifThenElse _ _ _, hs => hs.elim

end BorrowCheck.BC

end
