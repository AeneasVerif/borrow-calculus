/-
  BorrowCheck.BC.Proofs.ExtCopyCore — extended subtyping towards a relaxed-copyable type
  relates the copy cores of the two types.

  A type that is relaxed-copyable (`Value.CopyableD`) is a copyable core (literal, symbolic,
  variable, shared borrow, function pointer, tuple or conditional of such types) below dead
  mutable and reserved loans and shared loans. Extended subtyping towards such a type, in a
  plain context and in a mode whose `shared-exists` lifetime is not dead, relates the cores of
  the two types (`Value.shrCore`) head by head (`CopyRel`): chains of ExtSubtype-SharedBorrow
  steps at shared borrows, extended subtyping in `shared-strict` at scalar and function-pointer
  cores, equality at variables, and componentwise at tuples and conditionals. The relation
  does not depend on the mode, which lets a copy go through SharedSubtype-Exists-Subsume and
  SharedSubtype-Lower. Proof-only.
-/
module

public import BorrowCheck.BC.Proofs.ExtShrSpine
public import BorrowCheck.BC.Proofs.ExtCopy
public import BorrowCheck.BC.Proofs.ExtFnPtrShared
public import BorrowCheck.BC.Proofs.Shapes

@[expose] public section

namespace BorrowCheck.BC

/-- A scalar core: a literal or a symbolic type. Proof-only. -/
def Value.IsScalarCore : Value → Prop
  | .lit _ | .symbolic _ _ => True
  | _ => False

/-- The copy cores of two types are related head by head. Proof-only. -/
inductive CopyRel (D : DeclCtx) (Δ : TyVarCtx) (Γ : LftCtx) : Value → Value → Prop
  | shr {a b : Value} {α β : Option LftVar} {τ τ' : Value} :
      a.shrCore = .shrBorrow α τ → b.shrCore = .shrBorrow β τ' →
      ShrCoreChain D Δ Γ a.shrCore b.shrCore → CopyRel D Δ Γ a b
  | scalar {a b : Value} :
      a.shrCore.IsScalarCore → b.shrCore.IsScalarCore →
      ExtSubtype D Δ (.ext Γ) ∅ .sharedStrict a.shrCore b.shrCore → CopyRel D Δ Γ a b
  | var {a b : Value} {x : String} :
      a.shrCore = .var x → b.shrCore = .var x → CopyRel D Δ Γ a b
  | fnPtr {a b : Value} {n n' : Nat} {C C' : List LftVarConstraint} {τs τs' : List Value}
      {τ τ' : Value} :
      a.shrCore = .fnPtr n C τs τ → b.shrCore = .fnPtr n' C' τs' τ' →
      ExtSubtype D Δ (.ext Γ) ∅ .sharedStrict a.shrCore b.shrCore → CopyRel D Δ Γ a b
  | tuple {a b : Value} {σs τs : List Value} :
      a.shrCore = .tuple σs → b.shrCore = .tuple τs → σs.length = τs.length →
      (∀ i (hi : i < σs.length) (hi' : i < τs.length), CopyRel D Δ Γ σs[i] τs[i]) →
      CopyRel D Δ Γ a b
  | ite {a b : Value} {s : SymbolId} {a₀ a₁ b₀ b₁ : Value} :
      a.shrCore = .ifThenElse s a₀ a₁ → b.shrCore = .ifThenElse s b₀ b₁ →
      CopyRel D Δ Γ a₀ b₀ → CopyRel D Δ Γ a₁ b₁ → CopyRel D Δ Γ a b

/-- The result of a copy: a copyable core without loans, at every level. Proof-only. -/
inductive Value.CopyOut : Value → Prop
  | lit (t : Literal.Ty) : Value.CopyOut (.lit t)
  | var (x : String) : Value.CopyOut (.var x)
  | shrBorrow (α : Lifetime) (τ : Value) : Value.CopyOut (.shrBorrow (some α) τ)
  | symbolic (s : SymbolId) (t : Literal.Ty) : Value.CopyOut (.symbolic s t)
  | fnPtr (n : Nat) (C : List LftVarConstraint) (τs : List Value) (τ : Value) :
      Value.CopyOut (.fnPtr n C τs τ)
  | tuple (τs : List Value) :
      (∀ i (hi : i < τs.length), Value.CopyOut τs[i]) → Value.CopyOut (.tuple τs)
  | ite (s : SymbolId) (a b : Value) :
      Value.CopyOut a → Value.CopyOut b → Value.CopyOut (.ifThenElse s a b)

theorem Value.CopyOut.shrCore_eq {τ : Value} (h : τ.CopyOut) : τ.shrCore = τ := by
  cases h <;> rfl

namespace CopyRel

variable {D : DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx}

/-- The relation only reads the cores. -/
theorem congr {a b a' b' : Value} (h : CopyRel D Δ Γ a b) (ha : a'.shrCore = a.shrCore)
    (hb : b'.shrCore = b.shrCore) : CopyRel D Δ Γ a' b' := by
  cases h with
  | shr h₁ h₂ hc => exact .shr (ha.trans h₁) (hb.trans h₂) (ha ▸ hb ▸ hc)
  | scalar h₁ h₂ hc => exact .scalar (ha ▸ h₁) (hb ▸ h₂) (ha ▸ hb ▸ hc)
  | var h₁ h₂ => exact .var (ha.trans h₁) (hb.trans h₂)
  | fnPtr h₁ h₂ hc => exact .fnPtr (ha.trans h₁) (hb.trans h₂) (ha ▸ hb ▸ hc)
  | tuple h₁ h₂ hlen hc => exact .tuple (ha.trans h₁) (hb.trans h₂) hlen hc
  | ite h₁ h₂ h₀ h₁' => exact .ite (ha.trans h₁) (hb.trans h₂) h₀ h₁'

theorem trans {a b c : Value} (h₁ : CopyRel D Δ Γ a b) (h₂ : CopyRel D Δ Γ b c) :
    CopyRel D Δ Γ a c := by
  induction h₁ generalizing c with
  | shr ha hb hab =>
      cases h₂ with
      | shr _ hc hbc => exact .shr ha hc (hab.trans hbc)
      | scalar hb' _ _ => rw [hb] at hb'; exact hb'.elim
      | var hb' _ | fnPtr hb' _ _ | tuple hb' _ _ _ | ite hb' _ _ _ => rw [hb] at hb'; cases hb'
  | scalar ha hb hab =>
      cases h₂ with
      | scalar _ hc hbc => exact .scalar ha hc (hab.trans_ext hbc)
      | shr hb' _ _ | var hb' _ | fnPtr hb' _ _ | tuple hb' _ _ _ | ite hb' _ _ _ =>
          rw [hb'] at hb; exact hb.elim
  | var ha hb =>
      cases h₂ with
      | var hb' hc =>
          rw [hb] at hb'
          cases hb'
          exact .var ha hc
      | scalar hb' _ _ => rw [hb] at hb'; exact hb'.elim
      | shr hb' _ _ | fnPtr hb' _ _ | tuple hb' _ _ _ | ite hb' _ _ _ => rw [hb] at hb'; cases hb'
  | fnPtr ha hb hab =>
      cases h₂ with
      | fnPtr _ hc hbc => exact .fnPtr ha hc (hab.trans_ext hbc)
      | scalar hb' _ _ => rw [hb] at hb'; exact hb'.elim
      | shr hb' _ _ | var hb' _ | tuple hb' _ _ _ | ite hb' _ _ _ => rw [hb] at hb'; cases hb'
  | tuple ha hb hlen _ ih =>
      cases h₂ with
      | tuple hb' hc hlen' hc' =>
          rw [hb] at hb'
          cases hb'
          exact .tuple ha hc (hlen.trans hlen') fun i hi hi'' =>
            ih i hi (by omega) (hc' i (by omega) hi'')
      | scalar hb' _ _ => rw [hb] at hb'; exact hb'.elim
      | shr hb' _ _ | var hb' _ | fnPtr hb' _ _ | ite hb' _ _ _ => rw [hb] at hb'; cases hb'
  | ite ha hb _ _ ih₀ ih₁ =>
      cases h₂ with
      | ite hb' hc h₀ h₁ =>
          rw [hb] at hb'
          cases hb'
          exact .ite ha hc (ih₀ h₀) (ih₁ h₁)
      | scalar hb' _ _ => rw [hb] at hb'; exact hb'.elim
      | shr hb' _ _ | var hb' _ | fnPtr hb' _ _ | tuple hb' _ _ _ => rw [hb] at hb'; cases hb'

private theorem refl_aux {Δ' : TyVarCtx} :
    ∀ n (a : Value), sizeOf a < n → a.CopyableD Γ Δ' → CopyRel D Δ Γ a a := by
  intro n
  induction n with
  | zero => intro a h; omega
  | succ n ih =>
      intro a hn hc
      cases a with
      | lit t => exact .scalar trivial trivial (.refl_ext _)
      | symbolic s t => exact .scalar trivial trivial (.refl_ext _)
      | var x => exact .var rfl rfl
      | shrBorrow α τ => exact .shr rfl rfl .refl
      | fnPtr k C τs τ => exact .fnPtr rfl rfl (.refl_ext _)
      | tuple τs =>
          refine .tuple rfl rfl rfl fun i hi _ => ih _ ?_ (Values.CopyableD_get hc i hi)
          have := List.sizeOf_lt_of_mem (List.getElem_mem hi)
          simp only [Value.tuple.sizeOf_spec] at hn
          omega
      | ifThenElse s a₀ a₁ =>
          simp only [Value.CopyableD] at hc
          simp only [Value.ifThenElse.sizeOf_spec] at hn
          exact .ite rfl rfl (ih _ (by omega) hc.1) (ih _ (by omega) hc.2)
      | mutLoan α τ =>
          simp only [Value.CopyableD] at hc
          simp only [Value.mutLoan.sizeOf_spec] at hn
          exact (ih τ (by omega) hc.2).congr rfl rfl
      | shrLoan α τ =>
          simp only [Value.CopyableD] at hc
          simp only [Value.shrLoan.sizeOf_spec] at hn
          exact (ih τ (by omega) hc.2).congr rfl rfl
      | resLoan α τ_p τ_c β τ_f =>
          simp only [Value.CopyableD] at hc
          simp only [Value.resLoan.sizeOf_spec] at hn
          exact (ih τ_f (by omega) hc.2).congr rfl rfl
      | mutBorrow | box | resBorrow | adt | cons | bot =>
          simp only [Value.CopyableD] at hc

/-- Every relaxed-copyable type is related to itself. -/
theorem refl {Δ' : TyVarCtx} {a : Value} (hc : a.CopyableD Γ Δ') : CopyRel D Δ Γ a a :=
  refl_aux _ a (Nat.lt_succ_self _) hc

/-- The cores of a scalar source are scalar. -/
theorem scalar_inv {a b : Value} (h : CopyRel D Δ Γ a b) (ha : a.shrCore.IsScalarCore) :
    b.shrCore.IsScalarCore ∧ ExtSubtype D Δ (.ext Γ) ∅ .sharedStrict a.shrCore b.shrCore := by
  cases h with
  | scalar _ hb hc => exact ⟨hb, hc⟩
  | shr ha' _ _ | var ha' _ | fnPtr ha' _ _ | tuple ha' _ _ _ | ite ha' _ _ _ =>
      rw [ha'] at ha; exact ha.elim

end CopyRel

/-- The core of a well-formed type has its shape. -/
theorem Value.shape_shrCore {D : DeclCtx} {Δ : TyVarCtx} :
    ∀ {a : Value}, a.WellFormedL D Δ → a.shrCore.shape = a.shape ∧ a.shrCore.WellFormedL D Δ
  | .mutLoan _ τ, h => by
      simp only [Value.WellFormedL] at h
      simp only [Value.shrCore, Value.shape]
      exact Value.shape_shrCore (a := τ) h
  | .shrLoan _ τ, h => by
      simp only [Value.WellFormedL] at h
      simp only [Value.shrCore, Value.shape]
      exact Value.shape_shrCore (a := τ) h
  | .resLoan _ τ_p τ_c _ τ_f, h => by
      simp only [Value.WellFormedL] at h
      obtain ⟨h₁, h₂, _, _, hf⟩ := h
      simp only [Value.shrCore, Value.shape]
      obtain ⟨hs, hw⟩ := Value.shape_shrCore (a := τ_f) hf
      exact ⟨hs.trans (h₂.toShape.symm.trans h₁.toShape), hw⟩
  | .lit _, h | .var _, h | .tuple _, h | .mutBorrow _ _ _, h | .shrBorrow _ _, h | .box _, h
  | .resBorrow _ _ _ _, h | .adt _ _ _, h | .cons _ _ _ _, h | .bot _, h | .fnPtr _ _ _ _, h
  | .symbolic _ _, h | .ifThenElse _ _ _, h => ⟨rfl, h⟩

/-- The ends of a chain of shared-borrow steps have the same shape. -/
theorem ShrCoreChain.shape_eq {D : DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx} {a b : Value}
    (h : ShrCoreChain D Δ Γ a b) : a.shape = b.shape := by
  induction h with
  | refl => rfl
  | tail _ hs ih =>
      obtain ⟨α, β, τ, τ', ha, hb, _, hst⟩ := hs
      rw [ih, ha, hb]
      simp only [Value.shape]
      rw [hst.toShape]

/-- Related cores of well-formed types have the same shape. -/
theorem CopyRel.shape_eq {D : DeclCtx} {Δ Δ₁ : TyVarCtx} {Γ : LftCtx} {a b : Value}
    (h : CopyRel D Δ Γ a b) (ha : a.WellFormedL D Δ₁) (hb : b.WellFormedL D Δ₁) :
    a.shape = b.shape := by
  obtain ⟨hsa, hwa⟩ := Value.shape_shrCore ha
  obtain ⟨hsb, hwb⟩ := Value.shape_shrCore hb
  rw [← hsa, ← hsb]
  clear hsa hsb ha hb
  induction h with
  | shr _ _ hc => exact hc.shape_eq
  | scalar _ _ hc | fnPtr _ _ hc => exact hc.toShape
  | var ha' hb' => rw [ha', hb']
  | tuple ha' hb' hlen _ ih =>
      rw [ha'] at hwa ⊢
      rw [hb'] at hwb ⊢
      simp only [Value.WellFormedL] at hwa hwb
      simp only [Value.shape]
      congr 1
      refine List.ext_getElem (by simp [hlen]) fun i h₁ h₂ => ?_
      rw [List.getElem_map, List.getElem_map]
      rename_i σs τs _
      have hi : i < σs.length := by simpa using h₁
      have hi' : i < τs.length := by simpa using h₂
      have hwa' := hwa _ (List.getElem_mem hi)
      have hwb' := hwb _ (List.getElem_mem hi')
      have := ih i hi hi' (Value.shape_shrCore hwa').2 (Value.shape_shrCore hwb').2
      rw [← (Value.shape_shrCore hwa').1, ← (Value.shape_shrCore hwb').1]
      exact this
  | ite ha' hb' _ _ ih₀ _ =>
      rw [ha'] at hwa ⊢
      rw [hb'] at hwb ⊢
      simp only [Value.WellFormedL] at hwa hwb
      simp only [Value.shape]
      rw [← (Value.shape_shrCore hwa.2.1).1, ← (Value.shape_shrCore hwb.2.1).1]
      exact ih₀ (Value.shape_shrCore hwa.2.1).2 (Value.shape_shrCore hwb.2.1).2

/-- A copy relates the copied type to its result. -/
theorem Copy.copyRel {D : DeclCtx} {Δ Δ' : TyVarCtx} {Γ : LftCtx} {τ τ' : Value}
    (h : Copy Δ' τ τ') : CopyRel D Δ Γ τ τ' ∧ τ'.CopyOut := by
  induction h with
  | lit h₀ h₁ =>
      subst h₀ h₁
      exact ⟨.scalar trivial trivial (.refl_ext _), .lit _⟩
  | var h₀ h₁ _ =>
      subst h₀ h₁
      exact ⟨.var rfl rfl, .var _⟩
  | shrBorrow h₀ h₁ =>
      subst h₀ h₁
      exact ⟨.shr rfl rfl .refl, .shrBorrow _ _⟩
  | tuple h₀ h₁ hlen _ ih =>
      subst h₀ h₁
      exact ⟨.tuple rfl rfl hlen fun i hi _ => (ih i hi).1,
        .tuple _ fun i hi => (ih i (by omega)).2⟩
  | shrLoan h₀ _ ih =>
      subst h₀
      exact ⟨ih.1.congr rfl rfl, ih.2⟩
  | symbolic h₀ h₁ =>
      subst h₀ h₁
      exact ⟨.scalar trivial trivial (.refl_ext _), .symbolic _ _⟩
  | ifThenElse h₀ h₁ _ _ ih₀ ih₁ =>
      subst h₀ h₁
      exact ⟨.ite rfl rfl ih₀.1 ih₁.1, .ite _ _ _ ih₀.2 ih₁.2⟩
  | fnPtr h₀ h₁ =>
      subst h₀ h₁
      exact ⟨.fnPtr rfl rfl (.refl_ext _), .fnPtr _ _ _ _⟩

private theorem strict_ne_fnptr' {m : ExtSubtypeMode} (h : m ≠ .fnptr) : m.strict ≠ .fnptr := by
  cases m with
  | regular => intro h'; cases h'
  | fnptr => exact absurd rfl h
  | sharedStrict => intro h'; cases h'
  | sharedExists _ => intro h'; cases h'

private theorem strict_live' (m : ExtSubtypeMode) (Γ : LftCtx) :
    ∀ ρ, m.strict = .sharedExists ρ → ¬ LftDead Γ ρ := by
  intro ρ h
  cases m <;> cases h

private theorem deadOf {Γ : LftCtx} {α : Option Lifetime}
    (h : ∃ a, ((α : Option LftVar)) = LftVar.ofOpt a ∧ LftDead Γ a) : LftDead Γ α := by
  obtain ⟨b, hb, hd⟩ := h
  rw [LftVar.monadLift_eq_ofOpt, LftVar.ofOpt_inj] at hb
  subst hb
  exact hd

/-- **Extended subtyping towards a relaxed-copyable type relates the copy cores**, in a plain
    context, outside `fnptr`, in a mode whose `shared-exists` lifetime is not dead. -/
theorem ExtSubtype.copyRel_back {D : DeclCtx} {Δ Δ' : TyVarCtx} {Γ : ExtLftCtx} {Α : LftSet}
    {m : ExtSubtypeMode} {τ τ' : Value} (h : ExtSubtype D Δ Γ Α m τ τ') (hP : Γ.Plain)
    (hρ : ∀ ρ, m = .sharedExists ρ → ¬ LftDead Γ.ctx ρ) (hfn : m ≠ .fnptr)
    (hs : τ'.CopyableD Γ.ctx Δ') : CopyRel D Δ Γ.ctx τ τ' := by
  revert hP hρ hfn hs
  apply ExtSubtype.recAll
    (motive_1 := fun Γ _ m τ τ' _ => Γ.Plain → (∀ ρ, m = .sharedExists ρ → ¬ LftDead Γ.ctx ρ) →
      m ≠ .fnptr → τ'.CopyableD Γ.ctx Δ' → CopyRel D Δ Γ.ctx τ τ')
    (motive_2 := fun _ _ _ _ _ _ => True)
    (motive_3 := fun _ _ _ _ _ _ => True) (t := h)
  case refl =>
    intro Γ Α m v₀ v₁ τ he₀ he₁ _ _ _ _ hs
    subst he₀ he₁
    exact CopyRel.refl hs
  case transRule =>
    intro Γ Α m v₀ v₁ v₂ _ h₁₂ ih₀ ih₁ hP hρ hfn hs
    have hs₁ : v₁.CopyableD Γ.ctx Δ' :=
      h₁₂.copyableD_live hρ (fun _ hd => LftCtx.kill_eq_of_dead hd) hs
    exact (ih₀ hP.sealed hρ hfn hs₁).trans (ih₁ hP.sealed hρ hfn hs)
  case literalValue =>
    intro Γ Α m v₀ v₁ lit he₀ he₁ hP _ hfn _
    subst he₀ he₁
    refine .scalar trivial trivial ?_
    exact .literalValue rfl rfl
  case mutLoan =>
    intro Γ Α m v₀ v₁ α β τ τ' he₀ he₁ _ _ _ ih hP _ hfn hs
    subst he₀ he₁
    exact (ih hP.sealed (strict_live' m _) (strict_ne_fnptr' hfn) hs.2).congr rfl rfl
  case resLoan =>
    intro Γ Α m v₀ v₁ α α' β β' τ_p τ'_p τ_c τ'_c τ_f τ'_f he₀ he₁ _ _ _ _ _ _ _ _ ihf hP _ hfn hs
    subst he₀ he₁
    exact (ihf hP.sealed (strict_live' m _) (strict_ne_fnptr' hfn) hs.2).congr rfl rfl
  case resLoanActivate =>
    intro Γ Α m v₀ v₁ α β β' τ_p τ_c τ_f τ'_f he₀ he₁ _ _ _ _ _ _ _ _ ih hP _ hfn hs
    subst he₀ he₁
    exact (ih hP.sealed (strict_live' m _) (strict_ne_fnptr' hfn) hs.2).congr rfl rfl
  case resLoanDeadRight =>
    intro Γ Α m v₀ v₁ α β τ_p τ_c τ_f he₀ he₁ _ _ _ _ _ _ _ _ _ _ hs
    subst he₀ he₁
    exact (CopyRel.refl (Δ' := Δ') hs.2).congr rfl rfl
  case shrLoan =>
    intro Γ Α m v₀ v₁ α β τ τ' he₀ he₁ _ _ _ ih hP hρ hfn hs
    subst he₀ he₁
    exact (ih (hP.restrict α) hρ hfn hs.2).congr rfl rfl
  case shrLoanSubsumed =>
    intro Γ Α m v₀ v₁ α β τ τ' he₀ he₁ _ _ _ _ _ ih hP hρ hfn hs
    subst he₀ he₁
    exact (ih (hP.restrict α) hρ hfn hs).congr rfl rfl
  case mutLoanDeadLeft =>
    intro Γ Α m v₀ v₁ α τ τ' he₀ he₁ _ _ _ ih hP _ hfn hs
    subst he₀ he₁
    exact (ih hP (strict_live' m _) (strict_ne_fnptr' hfn) hs).congr rfl rfl
  case shrLoanDeadLeft =>
    intro Γ Α m v₀ v₁ α τ τ' he₀ he₁ _ _ _ ih hP hρ hfn hs
    subst he₀ he₁
    exact (ih (hP.restrict α) hρ hfn hs).congr rfl rfl
  case sharedShrLoanLeft =>
    intro Γ Α m v₀ v₁ α τ τ' he₀ he₁ _ _ ih hP hρ hfn hs
    subst he₀ he₁
    exact (ih (hP.restrict α) hρ hfn hs).congr rfl rfl
  case mutLoanRight =>
    intro Γ Α m v₀ v₁ α τ τ' he₀ he₁ _ _ _ _ ih _ hP _ hfn hs
    subst he₀ he₁
    have e : (Γ.seal.kill α).ctx = Γ.ctx := LftCtx.kill_eq_of_dead (deadOf hs.1)
    have := ih (hP.sealKill α) (strict_live' m _) (strict_ne_fnptr' hfn) (e ▸ hs.2)
    exact (e ▸ this).congr rfl rfl
  case mutLoanSame =>
    intro Γ Α m v₀ v₁ α τ τ' he₀ he₁ _ _ ih hP _ hfn hs
    subst he₀ he₁
    exact (ih hP.sealed (strict_live' m _) (strict_ne_fnptr' hfn) hs.2).congr rfl rfl
  case shrLoanRight =>
    intro Γ Α m v₀ v₁ α τ τ' he₀ he₁ _ _ ih hP hρ hfn hs
    subst he₀ he₁
    exact (ih (hP.restrict α) hρ hfn hs.2).congr rfl rfl
  case sharedMutLoanRight =>
    intro Γ Α m v₀ v₁ α τ τ' he₀ he₁ _ _ _ ih hP _ hfn hs
    subst he₀ he₁
    have e : (Γ.seal.kill α).ctx = Γ.ctx := LftCtx.kill_eq_of_dead (deadOf hs.1)
    have := ih (hP.sealKill α) (fun _ h => by cases h) (fun h => by cases h) (e ▸ hs.2)
    exact (e ▸ this).congr rfl rfl
  case sharedResLoan =>
    intro Γ Α m v₀ v₁ α α' β β' τ_p τ'_p τ_c τ'_c τ_f τ'_f he₀ he₁ _ _ _ _ _ _ _ _ ihf hP _ hfn hs
    subst he₀ he₁
    exact (ihf hP.sealed (fun _ h => by cases h) (fun h => by cases h) hs.2).congr rfl rfl
  case sharedResLoanActivate =>
    intro Γ Α m v₀ v₁ α β τ_p τ_c τ_f he₀ he₁ _ _ _ _ _ _ _ _ hs
    subst he₀ he₁
    exact (CopyRel.refl (Δ' := Δ') hs.2).congr rfl rfl
  case sharedMutLoanExists =>
    intro Γ Α m v₀ v₁ ρ α β τ τ' he₀ he₁ hm hle _ _ _ _ hρ _ hs
    subst he₀ he₁
    exact absurd ((deadOf hs.1).leDead hle) (hρ ρ hm)
  case sharedResLoanExists =>
    intro Γ Α m v₀ v₁ ρ α α' β β' τ_p τ'_p τ_c τ'_c τ_f τ'_f he₀ he₁ hm _ hle _ _ _ _ _ _ _ hρ _ hs
    subst he₀ he₁
    exact absurd ((deadOf hs.1).leDead hle) (hρ ρ hm)
  case shrBorrow =>
    intro Γ Α m v₀ v₁ α β τ τ' he₀ he₁ hge _ hc _ hP _ hfn _
    subst he₀ he₁
    have hc' : ExtSubtype D Δ (.ext Γ.ctx) ∅ (.sharedExists β) τ τ' := by
      have e : m.share β = .sharedExists β := by simp [ExtSubtypeMode.share, hfn]
      rw [e, hP.seal_eq, hP.eq_ext] at hc
      exact hc
    exact .shr rfl rfl (.single ⟨α, β, τ, τ', rfl, rfl, hge, hc'⟩)
  case tuple =>
    intro Γ Α m v₀ v₁ τs τs' Γs he₀ he₁ hlen hsplit hlenΓ _ ih hP hρ hfn hs
    subst he₀ he₁
    refine .tuple rfl rfl hlen fun i hi hi' => ?_
    have hk : i < Γs.length := by omega
    have hc := Values.CopyableD_get hs i hi'
    have e : Γs[i].ctx = Γ.ctx := hsplit.ctx_eq i hk
    have := ih i hi (hP.split hsplit i hk) (e ▸ hρ) hfn (e ▸ hc)
    exact e ▸ this
  case symbolicElim =>
    intro Γ Α m v₀ v₁ s τ_lit he₀ he₁ _ _ _ _ _
    subst he₀ he₁
    exact .scalar trivial trivial (.symbolicElim rfl rfl (fun h => by cases h))
  case symbolicSubtype =>
    intro Γ Α m v₀ v₁ s τ_lit τ'_lit he₀ he₁ _ _ ih hP hρ hfn _
    subst he₀ he₁
    have hst := ((ih hP hρ hfn trivial).scalar_inv trivial).2
    exact .scalar trivial trivial (.symbolicSubtype rfl rfl (fun h => by cases h) hst)
  case ifThenElse =>
    intro Γ Α m v₀ v₁ τ₀ τ₁ τ'₀ τ'₁ s he₀ he₁ _ _ ih₀ ih₁ hP hρ hfn hs
    subst he₀ he₁
    exact .ite rfl rfl (ih₀ hP hρ hfn hs.1) (ih₁ hP hρ hfn hs.2)
  case fnPtr =>
    intro Γ Γ' Γ'' Γ''' Α m τ_fn τ'_fn γ δ n n' C C' τs τs' τ τ' βs ιs hnf hnf' hγ hΓ' hv₀ hv₁
      hlen hfr hC' hΓ'' hδ hΓ''' hιlen hιlive hC hsat hargs hret _ _ hP hρ _ _
    have hfull : ExtSubtype D Δ Γ Α m τ_fn τ'_fn :=
      .fnPtr hnf hnf' hγ hΓ' hv₀ hv₁ hlen hfr hC' hΓ'' hδ hΓ''' hιlen hιlive hC hsat hargs hret
    obtain ⟨_, _, _, rfl⟩ := Value.eq_fnPtr_of_mapOptLifetimes hv₀
    obtain ⟨_, _, _, rfl⟩ := Value.eq_fnPtr_of_mapOptLifetimes hv₁
    have hsh := (hfull.fnCore_toShared hP hρ trivial).2 ∅
    exact .fnPtr rfl rfl (SubtypeM.toExt hsh)
  case mutBorrow | resBorrow | resBorrowActivate | resBorrowRight | box | bot | adt | cons
  | consAdt | adtStruct | sharedBot | mutBorrowExists | sharedResBorrowExists
  | sharedAdtStructView | sharedConsAdtView =>
    intros
    rename_i hs
    subst_vars
    simp [Value.CopyableD] at hs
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
