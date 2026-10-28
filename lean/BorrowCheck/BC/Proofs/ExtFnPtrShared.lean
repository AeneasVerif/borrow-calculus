module

public import BorrowCheck.BC.Proofs.ExtModeChange
public import BorrowCheck.BC.Proofs.LifetimeMaps
public import BorrowCheck.BC.Proofs.SubstDead
public import BorrowCheck.BC.Proofs.Subtyping

@[expose] public section

/-!
# Extended shared subtyping between function-pointer types is plain shared subtyping

An extended subtyping derivation in a context binding and consuming nothing whose target is
a function-pointer type may cross type-level loans: (Shared-)MutableLoan-Right adds a mutable
loan (comparing the wrapped types in `kill(Γ, α)`), ReservedLoan-Dead-Right turns it into a
reserved loan, and MutableLoan-Dead-Left removes it again once its lifetime is dead. A
constructor-wise translation into plain shared subtyping fails on the premises off the path
from the source to the target (the promised type of a reserved loan, compared in extended
subtyping, may use the `-View` rules below shared borrows). We translate instead along the
*function-pointer core* of the types (`Value.fnCore`: the type below its loans, through the
future type of a reserved loan), assuming that every loan crossed on the way to the core is
dead (`Value.FnSpine`). This assumption holds of a function-pointer target and propagates
backwards along every rule: the lifetime of a mutable loan added in `kill(Γ, α)` is `α`
itself, so the killed context agrees with `Γ`; the `-Exists` rules relate a mutable loan of
lifetime `β` with `Γ ⊢ ρ^? ≤ β` and are excluded when `ρ^?` is not dead.
-/

namespace BorrowCheck.BC

/-- The function-pointer core of a type: the type below its mutable and shared loans,
    through the future type of a reserved loan. Proof-only. -/
def Value.fnCore : Value → Value
  | .mutLoan _ τ => τ.fnCore
  | .shrLoan _ τ => τ.fnCore
  | .resLoan _ _ _ _ τ_f => τ_f.fnCore
  | τ => τ

/-- A function-pointer type under loans whose mutable and reserved loans are dead in `Γ`.
    Proof-only. -/
def Value.FnSpine (Γ : LftCtx) : Value → Prop
  | .fnPtr _ _ _ _ => True
  | .mutLoan α τ => LftDead Γ (LftVar.toFree? α) ∧ τ.FnSpine Γ
  | .shrLoan _ τ => τ.FnSpine Γ
  | .resLoan _ _ _ β τ_f => LftDead Γ (LftVar.toFree? β) ∧ τ_f.FnSpine Γ
  | _ => False

/-- `Value.FnSpine` only reads the deadness of lifetimes. -/
theorem Value.FnSpine.mono_dead {Γ Γ' : LftCtx}
    (hdead : ∀ α : Option Lifetime, LftDead Γ α → LftDead Γ' α) :
    ∀ τ : Value, τ.FnSpine Γ → τ.FnSpine Γ'
  | .fnPtr _ _ _ _, _ => trivial
  | .mutLoan _ τ, h => ⟨hdead _ h.1, Value.FnSpine.mono_dead hdead τ h.2⟩
  | .shrLoan _ τ, h => Value.FnSpine.mono_dead hdead τ h
  | .resLoan _ _ _ _ τ_f, h => ⟨hdead _ h.1, Value.FnSpine.mono_dead hdead τ_f h.2⟩
  | .lit _, h => h.elim
  | .var _, h => h.elim
  | .tuple _, h => h.elim
  | .mutBorrow _ _ _, h => h.elim
  | .shrBorrow _ _, h => h.elim
  | .box _, h => h.elim
  | .resBorrow _ _ _ _, h => h.elim
  | .adt _ _ _, h => h.elim
  | .cons _ _ _ _, h => h.elim
  | .bot _, h => h.elim
  | .symbolic _ _, h => h.elim
  | .ifThenElse _ _ _, h => h.elim

/-- The strict mode is never a `shared-exists` mode. -/
theorem ExtSubtypeMode.strict_ne_sharedExists (m : ExtSubtypeMode) :
    ∀ ρ, m.strict = .sharedExists ρ → ∀ {P : Prop}, P := by
  intro ρ h
  cases m with
  | regular => cases h
  | fnptr => cases h
  | sharedStrict => cases h
  | sharedExists _ => cases h

/-- Killing a lifetime in a sealed context binding and consuming nothing binds and consumes
    nothing. -/
theorem ExtLftCtx.Plain.sealKill {Γ : ExtLftCtx} (h : Γ.Plain) (α : Option Lifetime) :
    (Γ.seal.kill α).Plain :=
  ⟨by simp [ExtLftCtx.kill, ExtLftCtx.seal], by
    simp [ExtLftCtx.kill, ExtLftCtx.seal, ExtLftCtx.forbidden, h.1, h.2]⟩

/-- **Extended subtyping towards a function-pointer spine is plain shared subtyping of the
    cores**, in a context binding and consuming nothing, when the lifetime of a
    `shared-exists(ρ^?)` mode is not dead. -/
theorem ExtSubtype.fnCore_toShared {D : DeclCtx} {Δ : TyVarCtx} {Γ : ExtLftCtx} {Α : LftSet}
    {m : ExtSubtypeMode} {τ τ' : Value} (h : ExtSubtype D Δ Γ Α m τ τ') (hP : Γ.Plain)
    (hρ : ∀ ρ, m = .sharedExists ρ → ¬ LftDead Γ.ctx ρ) (hs : τ'.FnSpine Γ.ctx) :
    τ.FnSpine Γ.ctx ∧ ∀ Α', SubtypeM D Δ Γ.ctx Α' .shared τ.fnCore τ'.fnCore := by
  revert hP hρ hs
  apply ExtSubtype.recAll
    (motive_1 := fun Γ _ m τ τ' _ => Γ.Plain → (∀ ρ, m = .sharedExists ρ → ¬ LftDead Γ.ctx ρ) →
      τ'.FnSpine Γ.ctx →
      τ.FnSpine Γ.ctx ∧ ∀ Α', SubtypeM D Δ Γ.ctx Α' .shared τ.fnCore τ'.fnCore)
    (motive_2 := fun _ _ _ _ _ _ => True)
    (motive_3 := fun _ _ _ _ _ _ => True) (t := h)
  case refl =>
    intro Γ Α m v₀ v₁ τ he₀ he₁ _ _ _ hs
    subst he₀ he₁
    exact ⟨hs, fun _ => .refl rfl⟩
  case transRule =>
    intro Γ Α m v₀ v₁ v₂ _ _ ih₀ ih₁ hP hρ hs
    obtain ⟨hs₁, h₁₂⟩ := ih₁ hP.sealed hρ hs
    obtain ⟨hs₀, h₀₁⟩ := ih₀ hP.sealed hρ hs₁
    exact ⟨hs₀, fun Α' => .transRule (h₀₁ Α') (h₁₂ Α')⟩
  case mutLoan =>
    intro Γ Α m v₀ v₁ α β τ τ' he₀ he₁ hle _ _ ih hP _ hs
    subst he₀ he₁
    simp only [Value.FnSpine, Value.fnCore, LftVar.toFree?_monadLift] at hs ⊢
    obtain ⟨hsτ, hcore⟩ := ih hP.sealed (fun ρ h => m.strict_ne_sharedExists ρ h) hs.2
    exact ⟨⟨hs.1.leDead hle, hsτ⟩, hcore⟩
  case resLoan =>
    intro Γ Α m v₀ v₁ α α' β β' τ_p τ'_p τ_c τ'_c τ_f τ'_f he₀ he₁ _ hle _ _ _ _ _ _ ihf hP _ hs
    subst he₀ he₁
    simp only [Value.FnSpine, Value.fnCore, LftVar.toFree?_monadLift] at hs ⊢
    obtain ⟨hsf, hcore⟩ := ihf hP.sealed (fun ρ h => m.strict_ne_sharedExists ρ h) hs.2
    exact ⟨⟨hs.1.leDead hle, hsf⟩, hcore⟩
  case resLoanActivate =>
    intro Γ Α m v₀ v₁ α β β' τ_p τ_c τ_f τ'_f he₀ he₁ _ _ hle _ _ _ _ _ ih hP _ hs
    subst he₀ he₁
    simp only [Value.FnSpine, Value.fnCore, LftVar.toFree?_monadLift] at hs ⊢
    obtain ⟨hsf, hcore⟩ := ih hP.sealed (fun ρ h => m.strict_ne_sharedExists ρ h) hs.2
    exact ⟨⟨hs.1.leDead hle, hsf⟩, hcore⟩
  case resLoanDeadRight =>
    intro Γ Α m v₀ v₁ α β τ_p τ_c τ_f he₀ he₁ _ _ _ _ _ _ _ _ _ hs
    subst he₀ he₁
    simp only [Value.FnSpine, Value.fnCore, LftVar.toFree?_monadLift] at hs ⊢
    exact ⟨hs, fun _ => .refl rfl⟩
  case shrLoan =>
    intro Γ Α m v₀ v₁ α β τ τ' he₀ he₁ _ _ _ ih hP hρ hs
    subst he₀ he₁
    simp only [Value.FnSpine, Value.fnCore] at hs ⊢
    exact ih (hP.restrict α) hρ hs
  case shrLoanSubsumed =>
    intro Γ Α m v₀ v₁ α β τ τ' he₀ he₁ _ _ _ _ _ ih hP hρ hs
    subst he₀ he₁
    simp only [Value.FnSpine, Value.fnCore] at hs ⊢
    exact ih (hP.restrict α) hρ hs
  case mutLoanDeadLeft =>
    intro Γ Α m v₀ v₁ α τ τ' he₀ he₁ _ hdead _ ih hP _ hs
    subst he₀ he₁
    simp only [Value.FnSpine, Value.fnCore, LftVar.toFree?_monadLift] at hs ⊢
    obtain ⟨hsτ, hcore⟩ := ih hP (fun ρ h => m.strict_ne_sharedExists ρ h) hs
    exact ⟨⟨hdead, hsτ⟩, hcore⟩
  case shrLoanDeadLeft =>
    intro Γ Α m v₀ v₁ α τ τ' he₀ he₁ _ _ _ ih hP hρ hs
    subst he₀ he₁
    simp only [Value.FnSpine, Value.fnCore] at hs ⊢
    exact ih (hP.restrict α) hρ hs
  case sharedShrLoanLeft =>
    intro Γ Α m v₀ v₁ α τ τ' he₀ he₁ _ _ ih hP hρ hs
    subst he₀ he₁
    simp only [Value.FnSpine, Value.fnCore] at hs ⊢
    exact ih (hP.restrict α) hρ hs
  case mutLoanRight =>
    intro Γ Α m v₀ v₁ α τ τ' he₀ he₁ _ _ _ _ ih _ hP _ hs
    subst he₀ he₁
    simp only [Value.FnSpine, Value.fnCore, LftVar.toFree?_monadLift] at hs ⊢
    have e : (Γ.seal.kill α).ctx = Γ.ctx := LftCtx.kill_eq_of_dead hs.1
    rw [e] at ih
    exact ih (hP.sealKill α) (fun ρ h => m.strict_ne_sharedExists ρ h) hs.2
  case mutLoanSame =>
    intro Γ Α m v₀ v₁ α τ τ' he₀ he₁ _ _ ih hP _ hs
    subst he₀ he₁
    simp only [Value.FnSpine, Value.fnCore, LftVar.toFree?_monadLift] at hs ⊢
    exact ih hP.sealed (fun ρ h => m.strict_ne_sharedExists ρ h) hs.2
  case shrLoanRight =>
    intro Γ Α m v₀ v₁ α τ τ' he₀ he₁ _ _ ih hP hρ hs
    subst he₀ he₁
    simp only [Value.FnSpine, Value.fnCore] at hs ⊢
    exact ih (hP.restrict α) hρ hs
  case sharedMutLoanRight =>
    intro Γ Α m v₀ v₁ α τ τ' he₀ he₁ _ _ _ ih hP _ hs
    subst he₀ he₁
    simp only [Value.FnSpine, Value.fnCore, LftVar.toFree?_monadLift] at hs ⊢
    have e : (Γ.seal.kill α).ctx = Γ.ctx := LftCtx.kill_eq_of_dead hs.1
    rw [e] at ih
    exact ih (hP.sealKill α) (fun _ h => by cases h) hs.2
  case sharedResLoan =>
    intro Γ Α m v₀ v₁ α α' β β' τ_p τ'_p τ_c τ'_c τ_f τ'_f he₀ he₁ _ _ hle _ _ _ _ _ ihf hP _ hs
    subst he₀ he₁
    simp only [Value.FnSpine, Value.fnCore, LftVar.toFree?_monadLift] at hs ⊢
    obtain ⟨hsf, hcore⟩ := ihf hP.sealed (fun _ h => by cases h) hs.2
    exact ⟨⟨hs.1.leDead hle, hsf⟩, hcore⟩
  case sharedResLoanActivate =>
    intro Γ Α m v₀ v₁ α β τ_p τ_c τ_f he₀ he₁ _ _ _ _ _ _ _ hs
    subst he₀ he₁
    simp only [Value.FnSpine, Value.fnCore, LftVar.toFree?_monadLift] at hs ⊢
    exact ⟨hs, fun _ => .refl rfl⟩
  case sharedMutLoanExists =>
    intro Γ Α m v₀ v₁ ρ α β τ τ' he₀ he₁ hm hle _ _ _ _ hρ hs
    subst he₀ he₁
    simp only [Value.FnSpine, LftVar.toFree?_monadLift] at hs
    exact absurd (hs.1.leDead hle) (hρ ρ hm)
  case sharedResLoanExists =>
    intro Γ Α m v₀ v₁ ρ α α' β β' τ_p τ'_p τ_c τ'_c τ_f τ'_f he₀ he₁ hm _ hle _ _ _ _ _ _ _ hρ hs
    subst he₀ he₁
    simp only [Value.FnSpine, LftVar.toFree?_monadLift] at hs
    exact absurd (hs.1.leDead hle) (hρ ρ hm)
  case fnPtr =>
    intro Γ _ _ _ _ _ _ _ γ δ _ _ _ C' _ _ _ _ βs _ _ _ hγ hΓ' hv₀ hv₁ hlen hfr hC' hΓ'' hδ hΓ'''
      hιlen hιlive hC hsat hargs hret _ _ hP _ _
    obtain ⟨_, _, _, rfl⟩ := Value.eq_fnPtr_of_mapOptLifetimes hv₀
    obtain ⟨_, _, _, rfl⟩ := Value.eq_fnPtr_of_mapOptLifetimes hv₁
    refine ⟨trivial, fun _ => ?_⟩
    simp only [Value.fnCore]
    rw [hP.eq_ext] at hΓ' hγ
    rw [ExtLftCtx.seal_ext, ExtLftCtx.freshBelow_ext] at hΓ'
    subst hΓ'
    rw [ExtLftCtx.extend_ext] at hΓ''
    subst hΓ''
    rw [ExtLftCtx.freshBelow_ext] at hΓ'''
    subst hΓ'''
    rw [ExtLftCtx.lifetimes_ext] at hγ hfr hδ
    exact .fnPtr hγ rfl hv₀ hv₁ hlen hfr hC' rfl hδ rfl hιlen hιlive hC hsat
      (fun k hk => (hargs k hk).fnptr_toPlain ⟨rfl, rfl⟩ rfl) (hret.fnptr_toPlain ⟨rfl, rfl⟩ rfl)
  case literalValue | mutBorrow | shrBorrow | resBorrow | resBorrowActivate | resBorrowRight
  | box | bot | tuple | adt | cons | consAdt | adtStruct | symbolicElim | symbolicSubtype
  | ifThenElse | sharedBot | mutBorrowExists | sharedResBorrowExists | sharedAdtStructView
  | sharedConsAdtView =>
    intros
    rename_i hs
    subst_vars
    simp [Value.FnSpine, Literal.Val.toType] at hs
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
