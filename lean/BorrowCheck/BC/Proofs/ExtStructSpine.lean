module

public import BorrowCheck.BC.Proofs.ExtAdtSpine

@[expose] public section

/-!
# Extended subtyping towards a tuple or box type below dead loans

The tuple and box counterparts of `BC.Proofs.ExtShrSpine`: in a plain context (`ext(Γ)`), in a
shared mode whose `shared-exists` lifetime is not dead, an extended subtyping derivation whose
target is a tuple (resp. box) type below dead loans has a source of the same kind, and the cores
(`Value.shrCore`) are related componentwise in the mode. Unlike the shared-borrow chain, the
component relations compose (`ExtSubtype.trans_ext`), so a single relation records the chain.
Proof-only.
-/

namespace BorrowCheck.BC

/-- The tuple cores `a = (σ⃗)` and `b = (σ⃗')` are related componentwise in `ext(Γ)` at
    `Α = ∅` in the mode `m`. Proof-only. -/
def TupleCoreRel (D : DeclCtx) (Δ : TyVarCtx) (Γ : LftCtx) (m : ExtSubtypeMode)
    (a b : Value) : Prop :=
  ∃ σs σs', a = .tuple σs ∧ b = .tuple σs' ∧ σs.length = σs'.length ∧
    ∀ i (hi : i < σs.length) (hi' : i < σs'.length),
      ExtSubtype D Δ (.ext Γ) ∅ m σs[i] σs'[i]

/-- The box cores `a = box σ` and `b = box σ'` have related contents in `ext(Γ)` at `Α = ∅` in
    the mode `m`. Proof-only. -/
def BoxCoreRel (D : DeclCtx) (Δ : TyVarCtx) (Γ : LftCtx) (m : ExtSubtypeMode)
    (a b : Value) : Prop :=
  ∃ σ σ', a = .box σ ∧ b = .box σ' ∧ ExtSubtype D Δ (.ext Γ) ∅ m σ σ'

namespace TupleCoreRel

variable {D : DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx} {m : ExtSubtypeMode}

theorem refl_core {a : Value} (h : ∃ σs, a = .tuple σs) : TupleCoreRel D Δ Γ m a a := by
  obtain ⟨σs, rfl⟩ := h
  exact ⟨σs, σs, rfl, rfl, rfl, fun i _ _ => ExtSubtype.refl_ext _⟩

theorem trans {a b c : Value} (h₁ : TupleCoreRel D Δ Γ m a b) (h₂ : TupleCoreRel D Δ Γ m b c) :
    TupleCoreRel D Δ Γ m a c := by
  obtain ⟨σs, σs', rfl, rfl, hl, hc⟩ := h₁
  obtain ⟨σs₁, σs'', he, rfl, hl', hc'⟩ := h₂
  cases he
  exact ⟨σs, σs'', rfl, rfl, hl.trans hl', fun i hi hi'' =>
    (hc i hi (by omega)).trans_ext (hc' i (by omega) hi'')⟩

theorem toShared (hm : m.IsShared) {a b : Value} (h : TupleCoreRel D Δ Γ .sharedStrict a b) :
    TupleCoreRel D Δ Γ m a b := by
  obtain ⟨σs, σs', ha, hb, hl, hc⟩ := h
  exact ⟨σs, σs', ha, hb, hl, fun i hi hi' => (hc i hi hi').strict_to_shared hm⟩

theorem ofStrict (hm : m.IsShared) {a b : Value} (h : TupleCoreRel D Δ Γ m.strict a b) :
    TupleCoreRel D Δ Γ m a b := by
  rw [hm.strict_eq] at h
  exact h.toShared hm

end TupleCoreRel

namespace BoxCoreRel

variable {D : DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx} {m : ExtSubtypeMode}

theorem refl_core {a : Value} (h : ∃ σ, a = .box σ) : BoxCoreRel D Δ Γ m a a := by
  obtain ⟨σ, rfl⟩ := h
  exact ⟨σ, σ, rfl, rfl, ExtSubtype.refl_ext _⟩

theorem trans {a b c : Value} (h₁ : BoxCoreRel D Δ Γ m a b) (h₂ : BoxCoreRel D Δ Γ m b c) :
    BoxCoreRel D Δ Γ m a c := by
  obtain ⟨σ, σ', rfl, rfl, hc⟩ := h₁
  obtain ⟨σ₁, σ'', he, rfl, hc'⟩ := h₂
  cases he
  exact ⟨σ, σ'', rfl, rfl, hc.trans_ext hc'⟩

theorem toShared (hm : m.IsShared) {a b : Value} (h : BoxCoreRel D Δ Γ .sharedStrict a b) :
    BoxCoreRel D Δ Γ m a b := by
  obtain ⟨σ, σ', ha, hb, hc⟩ := h
  exact ⟨σ, σ', ha, hb, hc.strict_to_shared hm⟩

theorem ofStrict (hm : m.IsShared) {a b : Value} (h : BoxCoreRel D Δ Γ m.strict a b) :
    BoxCoreRel D Δ Γ m a b := by
  rw [hm.strict_eq] at h
  exact h.toShared hm

end BoxCoreRel

private theorem strict_live (m : ExtSubtypeMode) (Γ : LftCtx) :
    ∀ ρ, m.strict = .sharedExists ρ → ¬ LftDead Γ ρ :=
  fun ρ h => m.strict_ne_sharedExists ρ h

private theorem strict_shared {m : ExtSubtypeMode} (hm : m.IsShared) : m.strict.IsShared := by
  rw [hm.strict_eq]
  exact ExtSubtypeMode.isShared_sharedStrict

/-- A tuple type under loans whose mutable and reserved (future) loans are dead in `Γ`.
    Proof-only. -/
def Value.TupleSpine (Γ : LftCtx) : Value → Prop
  | .tuple _ => True
  | .mutLoan α τ => LftDead Γ (LftVar.toFree? α) ∧ τ.TupleSpine Γ
  | .shrLoan _ τ => τ.TupleSpine Γ
  | .resLoan _ _ _ β τ_f => LftDead Γ (LftVar.toFree? β) ∧ τ_f.TupleSpine Γ
  | _ => False

/-- The cores of a tuple spine are tuple types. -/
theorem Value.TupleSpine.core {Γ : LftCtx} : ∀ {τ : Value}, τ.TupleSpine Γ → ∃ σs, τ.shrCore = .tuple σs
  | .tuple _, _ => ⟨_, rfl⟩
  | .mutLoan _ τ, hs => Value.TupleSpine.core (τ := τ) hs.2
  | .shrLoan _ τ, hs => Value.TupleSpine.core (τ := τ) hs
  | .resLoan _ _ _ _ τ, hs => Value.TupleSpine.core (τ := τ) hs.2
  | .lit _, hs
  | .var _, hs
  | .box _, hs
  | .mutBorrow _ _ _, hs
  | .resBorrow _ _ _ _, hs
  | .bot _, hs
  | .fnPtr _ _ _ _, hs
  | .adt _ _ _, hs
  | .cons _ _ _ _, hs
  | .shrBorrow _ _, hs
  | .symbolic _ _, hs
  | .ifThenElse _ _ _, hs => hs.elim

/-- **Extended subtyping towards a tuple spine** in a plain context, in a shared mode whose
    `shared-exists` lifetime is not dead: the source is a tuple spine, and the tuple cores are
    related componentwise in `ext(Γ)` at `Α = ∅` in the mode (the content steps found in
    `shared-strict` below dead loans are steps in the mode, `ExtSubtype.strict_to_shared`). -/
theorem ExtSubtype.tupleSpine_back {D : DeclCtx} {Δ : TyVarCtx} {Γ : ExtLftCtx} {Α : LftSet}
    {m : ExtSubtypeMode} {τ τ' : Value} (h : ExtSubtype D Δ Γ Α m τ τ') (hP : Γ.Plain)
    (hρ : ∀ ρ, m = .sharedExists ρ → ¬ LftDead Γ.ctx ρ) (hm : m.IsShared)
    (hs : τ'.TupleSpine Γ.ctx) :
    τ.TupleSpine Γ.ctx ∧ TupleCoreRel D Δ Γ.ctx m τ.shrCore τ'.shrCore := by
  revert hP hρ hm hs
  apply ExtSubtype.recAll
    (motive_1 := fun Γ _ m τ τ' _ => Γ.Plain → (∀ ρ, m = .sharedExists ρ → ¬ LftDead Γ.ctx ρ) →
      m.IsShared → τ'.TupleSpine Γ.ctx →
      τ.TupleSpine Γ.ctx ∧ TupleCoreRel D Δ Γ.ctx m τ.shrCore τ'.shrCore)
    (motive_2 := fun _ _ _ _ _ _ => True)
    (motive_3 := fun _ _ _ _ _ _ => True) (t := h)
  case refl =>
    intro Γ Α m v₀ v₁ τ he₀ he₁ _ _ _ _ hs
    subst he₀ he₁
    exact ⟨hs, TupleCoreRel.refl_core hs.core⟩
  case transRule =>
    intro Γ Α m v₀ v₁ v₂ _ _ ih₀ ih₁ hP hρ hm hs
    obtain ⟨hs₁, h₁₂⟩ := ih₁ hP.sealed hρ hm hs
    obtain ⟨hs₀, h₀₁⟩ := ih₀ hP.sealed hρ hm hs₁
    exact ⟨hs₀, h₀₁.trans h₁₂⟩
  case mutLoan =>
    intro Γ Α m v₀ v₁ α β τ τ' he₀ he₁ hle _ _ ih hP _ hm hs
    subst he₀ he₁
    simp only [Value.TupleSpine, Value.shrCore, LftVar.toFree?_monadLift] at hs ⊢
    obtain ⟨hsτ, hcore⟩ := ih hP.sealed (strict_live m _) (strict_shared hm) hs.2
    exact ⟨⟨hs.1.leDead hle, hsτ⟩, hcore.ofStrict hm⟩
  case resLoan =>
    intro Γ Α m v₀ v₁ α α' β β' τ_p τ'_p τ_c τ'_c τ_f τ'_f he₀ he₁ _ hle _ _ _ _ _ _ ihf hP _ hm hs
    subst he₀ he₁
    simp only [Value.TupleSpine, Value.shrCore, LftVar.toFree?_monadLift] at hs ⊢
    obtain ⟨hsf, hcore⟩ := ihf hP.sealed (strict_live m _) (strict_shared hm) hs.2
    exact ⟨⟨hs.1.leDead hle, hsf⟩, hcore.ofStrict hm⟩
  case resLoanActivate =>
    intro Γ Α m v₀ v₁ α β β' τ_p τ_c τ_f τ'_f he₀ he₁ _ _ hle _ _ _ _ _ ih hP _ hm hs
    subst he₀ he₁
    simp only [Value.TupleSpine, Value.shrCore, LftVar.toFree?_monadLift] at hs ⊢
    obtain ⟨hsf, hcore⟩ := ih hP.sealed (strict_live m _) (strict_shared hm) hs.2
    exact ⟨⟨hs.1.leDead hle, hsf⟩, hcore.ofStrict hm⟩
  case resLoanDeadRight =>
    intro Γ Α m v₀ v₁ α β τ_p τ_c τ_f he₀ he₁ _ _ _ _ _ _ _ _ _ _ hs
    subst he₀ he₁
    simp only [Value.TupleSpine, Value.shrCore, LftVar.toFree?_monadLift] at hs ⊢
    exact ⟨hs, TupleCoreRel.refl_core hs.2.core⟩
  case shrLoan =>
    intro Γ Α m v₀ v₁ α β τ τ' he₀ he₁ _ _ _ ih hP hρ hm hs
    subst he₀ he₁
    simp only [Value.TupleSpine, Value.shrCore] at hs ⊢
    exact ih (hP.restrict α) hρ hm hs
  case shrLoanSubsumed =>
    intro Γ Α m v₀ v₁ α β τ τ' he₀ he₁ _ _ _ _ _ ih hP hρ hm hs
    subst he₀ he₁
    simp only [Value.TupleSpine, Value.shrCore]
    exact ih (hP.restrict α) hρ hm hs
  case mutLoanDeadLeft =>
    intro Γ Α m v₀ v₁ α τ τ' he₀ he₁ _ hdead _ ih hP _ hm hs
    subst he₀ he₁
    simp only [Value.TupleSpine, Value.shrCore, LftVar.toFree?_monadLift]
    obtain ⟨hsτ, hcore⟩ := ih hP (strict_live m _) (strict_shared hm) hs
    exact ⟨⟨hdead, hsτ⟩, hcore.ofStrict hm⟩
  case shrLoanDeadLeft =>
    intro Γ Α m v₀ v₁ α τ τ' he₀ he₁ _ _ _ ih hP hρ hm hs
    subst he₀ he₁
    simp only [Value.TupleSpine, Value.shrCore]
    exact ih (hP.restrict α) hρ hm hs
  case sharedShrLoanLeft =>
    intro Γ Α m v₀ v₁ α τ τ' he₀ he₁ _ _ ih hP hρ hm hs
    subst he₀ he₁
    simp only [Value.TupleSpine, Value.shrCore]
    exact ih (hP.restrict α) hρ hm hs
  case mutLoanRight =>
    intro Γ Α m v₀ v₁ α τ τ' he₀ he₁ _ _ _ _ ih _ hP _ hm hs
    subst he₀ he₁
    simp only [Value.TupleSpine, Value.shrCore, LftVar.toFree?_monadLift] at hs ⊢
    have e : (Γ.seal.kill α).ctx = Γ.ctx := LftCtx.kill_eq_of_dead hs.1
    rw [e] at ih
    obtain ⟨hsτ, hcore⟩ := ih (hP.sealKill α) (strict_live m _) (strict_shared hm) hs.2
    exact ⟨hsτ, hcore.ofStrict hm⟩
  case mutLoanSame =>
    intro Γ Α m v₀ v₁ α τ τ' he₀ he₁ _ _ ih hP _ hm hs
    subst he₀ he₁
    simp only [Value.TupleSpine, Value.shrCore, LftVar.toFree?_monadLift] at hs ⊢
    obtain ⟨hsτ, hcore⟩ := ih hP.sealed (strict_live m _) (strict_shared hm) hs.2
    exact ⟨hsτ, hcore.ofStrict hm⟩
  case shrLoanRight =>
    intro Γ Α m v₀ v₁ α τ τ' he₀ he₁ _ _ ih hP hρ hm hs
    subst he₀ he₁
    simp only [Value.TupleSpine, Value.shrCore] at hs ⊢
    exact ih (hP.restrict α) hρ hm hs
  case sharedMutLoanRight =>
    intro Γ Α m v₀ v₁ α τ τ' he₀ he₁ _ _ _ ih hP _ hm hs
    subst he₀ he₁
    simp only [Value.TupleSpine, Value.shrCore, LftVar.toFree?_monadLift] at hs ⊢
    have e : (Γ.seal.kill α).ctx = Γ.ctx := LftCtx.kill_eq_of_dead hs.1
    rw [e] at ih
    obtain ⟨hsτ, hcore⟩ := ih (hP.sealKill α) (fun _ h => by cases h)
      ExtSubtypeMode.isShared_sharedStrict hs.2
    exact ⟨hsτ, hcore.toShared hm⟩
  case sharedResLoan =>
    intro Γ Α m v₀ v₁ α α' β β' τ_p τ'_p τ_c τ'_c τ_f τ'_f he₀ he₁ _ _ hle _ _ _ _ _ ihf hP _ hm hs
    subst he₀ he₁
    simp only [Value.TupleSpine, Value.shrCore, LftVar.toFree?_monadLift] at hs ⊢
    obtain ⟨hsf, hcore⟩ := ihf hP.sealed (fun _ h => by cases h)
      ExtSubtypeMode.isShared_sharedStrict hs.2
    exact ⟨⟨hs.1.leDead hle, hsf⟩, hcore.toShared hm⟩
  case sharedResLoanActivate =>
    intro Γ Α m v₀ v₁ α β τ_p τ_c τ_f he₀ he₁ _ _ _ _ _ _ _ _ hs
    subst he₀ he₁
    simp only [Value.TupleSpine, Value.shrCore, LftVar.toFree?_monadLift] at hs ⊢
    exact ⟨hs, TupleCoreRel.refl_core hs.2.core⟩
  case sharedMutLoanExists =>
    intro Γ Α m v₀ v₁ ρ α β τ τ' he₀ he₁ hm hle _ _ _ _ hρ _ hs
    subst he₀ he₁
    simp only [Value.TupleSpine, LftVar.toFree?_monadLift] at hs
    exact absurd (hs.1.leDead hle) (hρ ρ hm)
  case sharedResLoanExists =>
    intro Γ Α m v₀ v₁ ρ α α' β β' τ_p τ'_p τ_c τ'_c τ_f τ'_f he₀ he₁ hm _ hle _ _ _ _ _ _ _ hρ _ hs
    subst he₀ he₁
    simp only [Value.TupleSpine, LftVar.toFree?_monadLift] at hs
    exact absurd (hs.1.leDead hle) (hρ ρ hm)
  case tuple =>
    intro Γ Α m v₀ v₁ τs τs' Γs he₀ he₁ hlen hsplit hlenΓ hsub _ hP _ hm _
    subst he₀ he₁
    refine ⟨trivial, τs, τs', rfl, rfl, hlen, fun i hi _ => ?_⟩
    have hk : i < Γs.length := by omega
    have hΓk := hsub i hi
    rw [(hP.split hsplit i hk).eq_ext, hsplit.ctx_eq i hk] at hΓk
    exact hΓk.shared_change_alpha hm ∅
  case literalValue | mutBorrow | shrBorrow | resBorrow | resBorrowActivate | resBorrowRight | box
  | bot | adt | cons | consAdt | adtStruct | symbolicElim | symbolicSubtype | ifThenElse
  | sharedBot | mutBorrowExists | sharedResBorrowExists | sharedAdtStructView | sharedConsAdtView =>
    intros
    rename_i hs
    subst_vars
    simp [Value.TupleSpine, Literal.Val.toType] at hs
  case fnPtr =>
    intro Γ _ _ _ _ _ _ _ γ δ _ _ _ C' _ _ _ _ βs _ _ _ hγ hΓ' hv₀ hv₁ hlen hfr hC' hΓ'' hδ hΓ'''
      hιlen hιlive hC hsat hargs hret _ _ _ _ _ hs
    obtain ⟨_, _, _, rfl⟩ := Value.eq_fnPtr_of_mapOptLifetimes hv₁
    simp [Value.TupleSpine] at hs
  case covariant | contravariant | invariant =>
    intros
    trivial
  case fVar | fBox | fLit | fShrBorrow | fBot | fFnPtr | fTuple | fMutLoan | fShrLoan
  | fMutBorrow | fResBorrow | fResLoan | fAdt | fCons | fConsExists | fStruct | fSymbolic
  | fIfThenElse =>
    intros
    trivial

/-- A box type under loans whose mutable and reserved (future) loans are dead in `Γ`.
    Proof-only. -/
def Value.BoxSpine (Γ : LftCtx) : Value → Prop
  | .box _ => True
  | .mutLoan α τ => LftDead Γ (LftVar.toFree? α) ∧ τ.BoxSpine Γ
  | .shrLoan _ τ => τ.BoxSpine Γ
  | .resLoan _ _ _ β τ_f => LftDead Γ (LftVar.toFree? β) ∧ τ_f.BoxSpine Γ
  | _ => False

/-- The cores of a box spine are box types. -/
theorem Value.BoxSpine.core {Γ : LftCtx} : ∀ {τ : Value}, τ.BoxSpine Γ → ∃ σ, τ.shrCore = .box σ
  | .box _, _ => ⟨_, rfl⟩
  | .mutLoan _ τ, hs => Value.BoxSpine.core (τ := τ) hs.2
  | .shrLoan _ τ, hs => Value.BoxSpine.core (τ := τ) hs
  | .resLoan _ _ _ _ τ, hs => Value.BoxSpine.core (τ := τ) hs.2
  | .lit _, hs
  | .var _, hs
  | .tuple _, hs
  | .mutBorrow _ _ _, hs
  | .resBorrow _ _ _ _, hs
  | .bot _, hs
  | .fnPtr _ _ _ _, hs
  | .adt _ _ _, hs
  | .cons _ _ _ _, hs
  | .shrBorrow _ _, hs
  | .symbolic _ _, hs
  | .ifThenElse _ _ _, hs => hs.elim

/-- **Extended subtyping towards a box spine** in a plain context, in a shared mode whose
    `shared-exists` lifetime is not dead: the source is a box spine, and the box cores are
    related componentwise in `ext(Γ)` at `Α = ∅` in the mode (the content steps found in
    `shared-strict` below dead loans are steps in the mode, `ExtSubtype.strict_to_shared`). -/
theorem ExtSubtype.boxSpine_back {D : DeclCtx} {Δ : TyVarCtx} {Γ : ExtLftCtx} {Α : LftSet}
    {m : ExtSubtypeMode} {τ τ' : Value} (h : ExtSubtype D Δ Γ Α m τ τ') (hP : Γ.Plain)
    (hρ : ∀ ρ, m = .sharedExists ρ → ¬ LftDead Γ.ctx ρ) (hm : m.IsShared)
    (hs : τ'.BoxSpine Γ.ctx) :
    τ.BoxSpine Γ.ctx ∧ BoxCoreRel D Δ Γ.ctx m τ.shrCore τ'.shrCore := by
  revert hP hρ hm hs
  apply ExtSubtype.recAll
    (motive_1 := fun Γ _ m τ τ' _ => Γ.Plain → (∀ ρ, m = .sharedExists ρ → ¬ LftDead Γ.ctx ρ) →
      m.IsShared → τ'.BoxSpine Γ.ctx →
      τ.BoxSpine Γ.ctx ∧ BoxCoreRel D Δ Γ.ctx m τ.shrCore τ'.shrCore)
    (motive_2 := fun _ _ _ _ _ _ => True)
    (motive_3 := fun _ _ _ _ _ _ => True) (t := h)
  case refl =>
    intro Γ Α m v₀ v₁ τ he₀ he₁ _ _ _ _ hs
    subst he₀ he₁
    exact ⟨hs, BoxCoreRel.refl_core hs.core⟩
  case transRule =>
    intro Γ Α m v₀ v₁ v₂ _ _ ih₀ ih₁ hP hρ hm hs
    obtain ⟨hs₁, h₁₂⟩ := ih₁ hP.sealed hρ hm hs
    obtain ⟨hs₀, h₀₁⟩ := ih₀ hP.sealed hρ hm hs₁
    exact ⟨hs₀, h₀₁.trans h₁₂⟩
  case mutLoan =>
    intro Γ Α m v₀ v₁ α β τ τ' he₀ he₁ hle _ _ ih hP _ hm hs
    subst he₀ he₁
    simp only [Value.BoxSpine, Value.shrCore, LftVar.toFree?_monadLift] at hs ⊢
    obtain ⟨hsτ, hcore⟩ := ih hP.sealed (strict_live m _) (strict_shared hm) hs.2
    exact ⟨⟨hs.1.leDead hle, hsτ⟩, hcore.ofStrict hm⟩
  case resLoan =>
    intro Γ Α m v₀ v₁ α α' β β' τ_p τ'_p τ_c τ'_c τ_f τ'_f he₀ he₁ _ hle _ _ _ _ _ _ ihf hP _ hm hs
    subst he₀ he₁
    simp only [Value.BoxSpine, Value.shrCore, LftVar.toFree?_monadLift] at hs ⊢
    obtain ⟨hsf, hcore⟩ := ihf hP.sealed (strict_live m _) (strict_shared hm) hs.2
    exact ⟨⟨hs.1.leDead hle, hsf⟩, hcore.ofStrict hm⟩
  case resLoanActivate =>
    intro Γ Α m v₀ v₁ α β β' τ_p τ_c τ_f τ'_f he₀ he₁ _ _ hle _ _ _ _ _ ih hP _ hm hs
    subst he₀ he₁
    simp only [Value.BoxSpine, Value.shrCore, LftVar.toFree?_monadLift] at hs ⊢
    obtain ⟨hsf, hcore⟩ := ih hP.sealed (strict_live m _) (strict_shared hm) hs.2
    exact ⟨⟨hs.1.leDead hle, hsf⟩, hcore.ofStrict hm⟩
  case resLoanDeadRight =>
    intro Γ Α m v₀ v₁ α β τ_p τ_c τ_f he₀ he₁ _ _ _ _ _ _ _ _ _ _ hs
    subst he₀ he₁
    simp only [Value.BoxSpine, Value.shrCore, LftVar.toFree?_monadLift] at hs ⊢
    exact ⟨hs, BoxCoreRel.refl_core hs.2.core⟩
  case shrLoan =>
    intro Γ Α m v₀ v₁ α β τ τ' he₀ he₁ _ _ _ ih hP hρ hm hs
    subst he₀ he₁
    simp only [Value.BoxSpine, Value.shrCore] at hs ⊢
    exact ih (hP.restrict α) hρ hm hs
  case shrLoanSubsumed =>
    intro Γ Α m v₀ v₁ α β τ τ' he₀ he₁ _ _ _ _ _ ih hP hρ hm hs
    subst he₀ he₁
    simp only [Value.BoxSpine, Value.shrCore]
    exact ih (hP.restrict α) hρ hm hs
  case mutLoanDeadLeft =>
    intro Γ Α m v₀ v₁ α τ τ' he₀ he₁ _ hdead _ ih hP _ hm hs
    subst he₀ he₁
    simp only [Value.BoxSpine, Value.shrCore, LftVar.toFree?_monadLift]
    obtain ⟨hsτ, hcore⟩ := ih hP (strict_live m _) (strict_shared hm) hs
    exact ⟨⟨hdead, hsτ⟩, hcore.ofStrict hm⟩
  case shrLoanDeadLeft =>
    intro Γ Α m v₀ v₁ α τ τ' he₀ he₁ _ _ _ ih hP hρ hm hs
    subst he₀ he₁
    simp only [Value.BoxSpine, Value.shrCore]
    exact ih (hP.restrict α) hρ hm hs
  case sharedShrLoanLeft =>
    intro Γ Α m v₀ v₁ α τ τ' he₀ he₁ _ _ ih hP hρ hm hs
    subst he₀ he₁
    simp only [Value.BoxSpine, Value.shrCore]
    exact ih (hP.restrict α) hρ hm hs
  case mutLoanRight =>
    intro Γ Α m v₀ v₁ α τ τ' he₀ he₁ _ _ _ _ ih _ hP _ hm hs
    subst he₀ he₁
    simp only [Value.BoxSpine, Value.shrCore, LftVar.toFree?_monadLift] at hs ⊢
    have e : (Γ.seal.kill α).ctx = Γ.ctx := LftCtx.kill_eq_of_dead hs.1
    rw [e] at ih
    obtain ⟨hsτ, hcore⟩ := ih (hP.sealKill α) (strict_live m _) (strict_shared hm) hs.2
    exact ⟨hsτ, hcore.ofStrict hm⟩
  case mutLoanSame =>
    intro Γ Α m v₀ v₁ α τ τ' he₀ he₁ _ _ ih hP _ hm hs
    subst he₀ he₁
    simp only [Value.BoxSpine, Value.shrCore, LftVar.toFree?_monadLift] at hs ⊢
    obtain ⟨hsτ, hcore⟩ := ih hP.sealed (strict_live m _) (strict_shared hm) hs.2
    exact ⟨hsτ, hcore.ofStrict hm⟩
  case shrLoanRight =>
    intro Γ Α m v₀ v₁ α τ τ' he₀ he₁ _ _ ih hP hρ hm hs
    subst he₀ he₁
    simp only [Value.BoxSpine, Value.shrCore] at hs ⊢
    exact ih (hP.restrict α) hρ hm hs
  case sharedMutLoanRight =>
    intro Γ Α m v₀ v₁ α τ τ' he₀ he₁ _ _ _ ih hP _ hm hs
    subst he₀ he₁
    simp only [Value.BoxSpine, Value.shrCore, LftVar.toFree?_monadLift] at hs ⊢
    have e : (Γ.seal.kill α).ctx = Γ.ctx := LftCtx.kill_eq_of_dead hs.1
    rw [e] at ih
    obtain ⟨hsτ, hcore⟩ := ih (hP.sealKill α) (fun _ h => by cases h)
      ExtSubtypeMode.isShared_sharedStrict hs.2
    exact ⟨hsτ, hcore.toShared hm⟩
  case sharedResLoan =>
    intro Γ Α m v₀ v₁ α α' β β' τ_p τ'_p τ_c τ'_c τ_f τ'_f he₀ he₁ _ _ hle _ _ _ _ _ ihf hP _ hm hs
    subst he₀ he₁
    simp only [Value.BoxSpine, Value.shrCore, LftVar.toFree?_monadLift] at hs ⊢
    obtain ⟨hsf, hcore⟩ := ihf hP.sealed (fun _ h => by cases h)
      ExtSubtypeMode.isShared_sharedStrict hs.2
    exact ⟨⟨hs.1.leDead hle, hsf⟩, hcore.toShared hm⟩
  case sharedResLoanActivate =>
    intro Γ Α m v₀ v₁ α β τ_p τ_c τ_f he₀ he₁ _ _ _ _ _ _ _ _ hs
    subst he₀ he₁
    simp only [Value.BoxSpine, Value.shrCore, LftVar.toFree?_monadLift] at hs ⊢
    exact ⟨hs, BoxCoreRel.refl_core hs.2.core⟩
  case sharedMutLoanExists =>
    intro Γ Α m v₀ v₁ ρ α β τ τ' he₀ he₁ hm hle _ _ _ _ hρ _ hs
    subst he₀ he₁
    simp only [Value.BoxSpine, LftVar.toFree?_monadLift] at hs
    exact absurd (hs.1.leDead hle) (hρ ρ hm)
  case sharedResLoanExists =>
    intro Γ Α m v₀ v₁ ρ α α' β β' τ_p τ'_p τ_c τ'_c τ_f τ'_f he₀ he₁ hm _ hle _ _ _ _ _ _ _ hρ _ hs
    subst he₀ he₁
    simp only [Value.BoxSpine, LftVar.toFree?_monadLift] at hs
    exact absurd (hs.1.leDead hle) (hρ ρ hm)
  case box =>
    intro Γ Α m v₀ v₁ τ τ' he₀ he₁ hsub _ hP _ hm _
    subst he₀ he₁
    refine ⟨trivial, τ, τ', rfl, rfl, ?_⟩
    rw [hP.eq_ext] at hsub
    exact hsub.shared_change_alpha hm ∅
  case literalValue | mutBorrow | shrBorrow | resBorrow | resBorrowActivate | resBorrowRight | bot
  | tuple | adt | cons | consAdt | adtStruct | symbolicElim | symbolicSubtype | ifThenElse
  | sharedBot | mutBorrowExists | sharedResBorrowExists | sharedAdtStructView | sharedConsAdtView =>
    intros
    rename_i hs
    subst_vars
    simp [Value.BoxSpine, Literal.Val.toType] at hs
  case fnPtr =>
    intro Γ _ _ _ _ _ _ _ γ δ _ _ _ C' _ _ _ _ βs _ _ _ hγ hΓ' hv₀ hv₁ hlen hfr hC' hΓ'' hδ hΓ'''
      hιlen hιlive hC hsat hargs hret _ _ _ _ _ hs
    obtain ⟨_, _, _, rfl⟩ := Value.eq_fnPtr_of_mapOptLifetimes hv₁
    simp [Value.BoxSpine] at hs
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
