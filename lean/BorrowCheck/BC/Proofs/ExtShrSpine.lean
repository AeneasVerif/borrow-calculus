module

public import BorrowCheck.BC.Proofs.ExtFnPtrShared

@[expose] public section

/-!
# Extended subtyping between shared-borrow types is a chain of shared-borrow steps

An extended subtyping derivation in a context binding and consuming nothing whose target is a
shared-borrow type (below dead loans) may cross type-level loans, exactly as for function
pointers (`BC.Proofs.ExtFnPtrShared`). Along the *shared-borrow core* of the types
(`Value.shrCore`: the type below its loans, through the future type of a reserved loan), the
derivation is a chain of ExtSubtype-SharedBorrow steps `&α τ ≤ &β τ'` (`Γ ⊢ α ≥ β`, the
contents compared in `ext(Γ)` in `shared-exists(β)`), provided the lifetime of a
`shared-exists(ρ^?)` mode is not dead (the `-Exists` loan rules relate a loan of lifetime `β`
with `Γ ⊢ ρ^? ≤ β`, and the loans crossed on the way are dead). Proof-only.
-/

namespace BorrowCheck.BC

/-- The shared-borrow core of a type: the type below its mutable and shared loans, through the
    future type of a reserved loan. Proof-only. -/
def Value.shrCore : Value → Value
  | .mutLoan _ τ => τ.shrCore
  | .shrLoan _ τ => τ.shrCore
  | .resLoan _ _ _ _ τ_f => τ_f.shrCore
  | τ => τ

/-- A shared-borrow type under loans whose mutable and reserved loans are dead in `Γ`.
    Proof-only. -/
def Value.ShrSpine (Γ : LftCtx) : Value → Prop
  | .shrBorrow _ _ => True
  | .mutLoan α τ => LftDead Γ (LftVar.toFree? α) ∧ τ.ShrSpine Γ
  | .shrLoan _ τ => τ.ShrSpine Γ
  | .resLoan _ _ _ β τ_f => LftDead Γ (LftVar.toFree? β) ∧ τ_f.ShrSpine Γ
  | _ => False

/-- One ExtSubtype-SharedBorrow step between shared-borrow types, the contents compared in
    `ext(Γ)` in `shared-exists(β)`. Proof-only. -/
def ShrCoreStep (D : DeclCtx) (Δ : TyVarCtx) (Γ : LftCtx) (a b : Value) : Prop :=
  ∃ (α β : Option Lifetime) (τ τ' : Value), a = .shrBorrow α τ ∧ b = .shrBorrow β τ' ∧
    LftGe Γ α β ∧ ExtSubtype D Δ (.ext Γ) ∅ (.sharedExists β) τ τ'

/-- A chain of ExtSubtype-SharedBorrow steps. Proof-only. -/
def ShrCoreChain (D : DeclCtx) (Δ : TyVarCtx) (Γ : LftCtx) : Value → Value → Prop :=
  Relation.ReflTransGen (ShrCoreStep D Δ Γ)

private theorem strict_ne_fnptr {m : ExtSubtypeMode} (h : m ≠ .fnptr) : m.strict ≠ .fnptr := by
  cases m with
  | regular => intro h'; cases h'
  | fnptr => exact absurd rfl h
  | sharedStrict => intro h'; cases h'
  | sharedExists _ => intro h'; cases h'

/-- **Extended subtyping towards a shared-borrow spine is a chain of shared-borrow steps of the
    cores**, in a context binding and consuming nothing, outside `fnptr`, when the lifetime of a
    `shared-exists(ρ^?)` mode is not dead. -/
theorem ExtSubtype.shrCore_chain {D : DeclCtx} {Δ : TyVarCtx} {Γ : ExtLftCtx} {Α : LftSet}
    {m : ExtSubtypeMode} {τ τ' : Value} (h : ExtSubtype D Δ Γ Α m τ τ') (hP : Γ.Plain)
    (hρ : ∀ ρ, m = .sharedExists ρ → ¬ LftDead Γ.ctx ρ) (hfn : m ≠ .fnptr)
    (hs : τ'.ShrSpine Γ.ctx) :
    τ.ShrSpine Γ.ctx ∧ ShrCoreChain D Δ Γ.ctx τ.shrCore τ'.shrCore := by
  revert hP hρ hfn hs
  apply ExtSubtype.recAll
    (motive_1 := fun Γ _ m τ τ' _ => Γ.Plain → (∀ ρ, m = .sharedExists ρ → ¬ LftDead Γ.ctx ρ) →
      m ≠ .fnptr → τ'.ShrSpine Γ.ctx →
      τ.ShrSpine Γ.ctx ∧ ShrCoreChain D Δ Γ.ctx τ.shrCore τ'.shrCore)
    (motive_2 := fun _ _ _ _ _ _ => True)
    (motive_3 := fun _ _ _ _ _ _ => True) (t := h)
  case refl =>
    intro Γ Α m v₀ v₁ τ he₀ he₁ _ _ _ hfn hs
    subst he₀ he₁
    exact ⟨hs, .refl⟩
  case transRule =>
    intro Γ Α m v₀ v₁ v₂ _ _ ih₀ ih₁ hP hρ hfn hs
    obtain ⟨hs₁, h₁₂⟩ := ih₁ hP.sealed hρ hfn hs
    obtain ⟨hs₀, h₀₁⟩ := ih₀ hP.sealed hρ hfn hs₁
    exact ⟨hs₀, h₀₁.trans h₁₂⟩
  case mutLoan =>
    intro Γ Α m v₀ v₁ α β τ τ' he₀ he₁ hle _ _ ih hP _ hfn hs
    subst he₀ he₁
    simp only [Value.ShrSpine, Value.shrCore, LftVar.toFree?_monadLift] at hs ⊢
    obtain ⟨hsτ, hcore⟩ := ih hP.sealed (fun ρ h => m.strict_ne_sharedExists ρ h) (strict_ne_fnptr hfn) hs.2
    exact ⟨⟨hs.1.leDead hle, hsτ⟩, hcore⟩
  case resLoan =>
    intro Γ Α m v₀ v₁ α α' β β' τ_p τ'_p τ_c τ'_c τ_f τ'_f he₀ he₁ _ hle _ _ _ _ _ _ ihf hP _ hfn hs
    subst he₀ he₁
    simp only [Value.ShrSpine, Value.shrCore, LftVar.toFree?_monadLift] at hs ⊢
    obtain ⟨hsf, hcore⟩ := ihf hP.sealed (fun ρ h => m.strict_ne_sharedExists ρ h) (strict_ne_fnptr hfn) hs.2
    exact ⟨⟨hs.1.leDead hle, hsf⟩, hcore⟩
  case resLoanActivate =>
    intro Γ Α m v₀ v₁ α β β' τ_p τ_c τ_f τ'_f he₀ he₁ _ _ hle _ _ _ _ _ ih hP _ hfn hs
    subst he₀ he₁
    simp only [Value.ShrSpine, Value.shrCore, LftVar.toFree?_monadLift] at hs ⊢
    obtain ⟨hsf, hcore⟩ := ih hP.sealed (fun ρ h => m.strict_ne_sharedExists ρ h) (strict_ne_fnptr hfn) hs.2
    exact ⟨⟨hs.1.leDead hle, hsf⟩, hcore⟩
  case resLoanDeadRight =>
    intro Γ Α m v₀ v₁ α β τ_p τ_c τ_f he₀ he₁ _ _ _ _ _ _ _ _ _ hfn hs
    subst he₀ he₁
    simp only [Value.ShrSpine, Value.shrCore, LftVar.toFree?_monadLift] at hs ⊢
    exact ⟨hs, .refl⟩
  case shrLoan =>
    intro Γ Α m v₀ v₁ α β τ τ' he₀ he₁ _ _ _ ih hP hρ hfn hs
    subst he₀ he₁
    simp only [Value.ShrSpine, Value.shrCore] at hs ⊢
    exact ih (hP.restrict α) hρ hfn hs
  case shrLoanSubsumed =>
    intro Γ Α m v₀ v₁ α β τ τ' he₀ he₁ _ _ _ _ _ ih hP hρ hfn hs
    subst he₀ he₁
    simp only [Value.ShrSpine, Value.shrCore] at hs ⊢
    exact ih (hP.restrict α) hρ hfn hs
  case mutLoanDeadLeft =>
    intro Γ Α m v₀ v₁ α τ τ' he₀ he₁ _ hdead _ ih hP _ hfn hs
    subst he₀ he₁
    simp only [Value.ShrSpine, Value.shrCore, LftVar.toFree?_monadLift] at hs ⊢
    obtain ⟨hsτ, hcore⟩ := ih hP (fun ρ h => m.strict_ne_sharedExists ρ h) (strict_ne_fnptr hfn) hs
    exact ⟨⟨hdead, hsτ⟩, hcore⟩
  case shrLoanDeadLeft =>
    intro Γ Α m v₀ v₁ α τ τ' he₀ he₁ _ _ _ ih hP hρ hfn hs
    subst he₀ he₁
    simp only [Value.ShrSpine, Value.shrCore] at hs ⊢
    exact ih (hP.restrict α) hρ hfn hs
  case sharedShrLoanLeft =>
    intro Γ Α m v₀ v₁ α τ τ' he₀ he₁ _ _ ih hP hρ hfn hs
    subst he₀ he₁
    simp only [Value.ShrSpine, Value.shrCore] at hs ⊢
    exact ih (hP.restrict α) hρ hfn hs
  case mutLoanRight =>
    intro Γ Α m v₀ v₁ α τ τ' he₀ he₁ _ _ _ _ ih _ hP _ hfn hs
    subst he₀ he₁
    simp only [Value.ShrSpine, Value.shrCore, LftVar.toFree?_monadLift] at hs ⊢
    have e : (Γ.seal.kill α).ctx = Γ.ctx := LftCtx.kill_eq_of_dead hs.1
    rw [e] at ih
    exact ih (hP.sealKill α) (fun ρ h => m.strict_ne_sharedExists ρ h) (strict_ne_fnptr hfn) hs.2
  case mutLoanSame =>
    intro Γ Α m v₀ v₁ α τ τ' he₀ he₁ _ _ ih hP _ hfn hs
    subst he₀ he₁
    simp only [Value.ShrSpine, Value.shrCore, LftVar.toFree?_monadLift] at hs ⊢
    exact ih hP.sealed (fun ρ h => m.strict_ne_sharedExists ρ h) (strict_ne_fnptr hfn) hs.2
  case shrLoanRight =>
    intro Γ Α m v₀ v₁ α τ τ' he₀ he₁ _ _ ih hP hρ hfn hs
    subst he₀ he₁
    simp only [Value.ShrSpine, Value.shrCore] at hs ⊢
    exact ih (hP.restrict α) hρ hfn hs
  case sharedMutLoanRight =>
    intro Γ Α m v₀ v₁ α τ τ' he₀ he₁ _ _ _ ih hP _ hfn hs
    subst he₀ he₁
    simp only [Value.ShrSpine, Value.shrCore, LftVar.toFree?_monadLift] at hs ⊢
    have e : (Γ.seal.kill α).ctx = Γ.ctx := LftCtx.kill_eq_of_dead hs.1
    rw [e] at ih
    exact ih (hP.sealKill α) (fun _ h => by cases h) (fun h => by cases h) hs.2
  case sharedResLoan =>
    intro Γ Α m v₀ v₁ α α' β β' τ_p τ'_p τ_c τ'_c τ_f τ'_f he₀ he₁ _ _ hle _ _ _ _ _ ihf hP _ hfn hs
    subst he₀ he₁
    simp only [Value.ShrSpine, Value.shrCore, LftVar.toFree?_monadLift] at hs ⊢
    obtain ⟨hsf, hcore⟩ := ihf hP.sealed (fun _ h => by cases h) (fun h => by cases h) hs.2
    exact ⟨⟨hs.1.leDead hle, hsf⟩, hcore⟩
  case sharedResLoanActivate =>
    intro Γ Α m v₀ v₁ α β τ_p τ_c τ_f he₀ he₁ _ _ _ _ _ _ _ hfn hs
    subst he₀ he₁
    simp only [Value.ShrSpine, Value.shrCore, LftVar.toFree?_monadLift] at hs ⊢
    exact ⟨hs, .refl⟩
  case sharedMutLoanExists =>
    intro Γ Α m v₀ v₁ ρ α β τ τ' he₀ he₁ hm hle _ _ _ _ hρ hfn hs
    subst he₀ he₁
    simp only [Value.ShrSpine, LftVar.toFree?_monadLift] at hs
    exact absurd (hs.1.leDead hle) (hρ ρ hm)
  case sharedResLoanExists =>
    intro Γ Α m v₀ v₁ ρ α α' β β' τ_p τ'_p τ_c τ'_c τ_f τ'_f he₀ he₁ hm _ hle _ _ _ _ _ _ _ hρ hfn hs
    subst he₀ he₁
    simp only [Value.ShrSpine, LftVar.toFree?_monadLift] at hs
    exact absurd (hs.1.leDead hle) (hρ ρ hm)
  case shrBorrow =>
    intro Γ Α m v₀ v₁ α β τ τ' he₀ he₁ hge _ hc _ hP _ hfn _
    subst he₀ he₁
    have hc' : ExtSubtype D Δ (.ext Γ.ctx) ∅ (.sharedExists β) τ τ' := by
      have e : m.share β = .sharedExists β := by simp [ExtSubtypeMode.share, hfn]
      rw [e, hP.seal_eq, hP.eq_ext] at hc
      exact hc
    simp only [Value.ShrSpine, Value.shrCore]
    exact ⟨trivial, .single ⟨α, β, τ, τ', rfl, rfl, hge, hc'⟩⟩
  case literalValue | mutBorrow | resBorrow | resBorrowActivate | resBorrowRight
  | box | bot | tuple | adt | cons | consAdt | adtStruct | symbolicElim | symbolicSubtype
  | ifThenElse | sharedBot | mutBorrowExists | sharedResBorrowExists | sharedAdtStructView
  | sharedConsAdtView =>
    intros
    rename_i hs
    subst_vars
    simp [Value.ShrSpine, Literal.Val.toType] at hs
  case fnPtr =>
    intro Γ _ _ _ _ _ _ _ γ δ _ _ _ C' _ _ _ _ βs _ _ _ hγ hΓ' hv₀ hv₁ hlen hfr hC' hΓ'' hδ hΓ'''
      hιlen hιlive hC hsat hargs hret _ _ _ _ _ hs
    obtain ⟨_, _, _, rfl⟩ := Value.eq_fnPtr_of_mapOptLifetimes hv₁
    simp [Value.ShrSpine] at hs
  case covariant | contravariant | invariant =>
    intros
    trivial
  case fVar | fBox | fLit | fShrBorrow | fBot | fFnPtr | fTuple | fMutLoan | fShrLoan
  | fMutBorrow | fResBorrow | fResLoan | fAdt | fCons | fConsExists | fStruct | fSymbolic
  | fIfThenElse =>
    intros
    trivial

end BorrowCheck.BC

end
