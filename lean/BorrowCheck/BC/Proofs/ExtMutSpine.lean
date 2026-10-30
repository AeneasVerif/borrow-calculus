module

public import BorrowCheck.BC.Proofs.ExtShrSpine

@[expose] public section

/-!
# Extended subtyping towards a mutable borrow in a shared mode is a chain of borrow steps

The mutable-borrow counterpart of `BC.Proofs.ExtShrSpine`. In a context binding and consuming
nothing (`ext(Γ)`), in a shared mode whose lifetime (for `shared-exists(ρ^?)`) is not dead, an
extended subtyping derivation whose target is a mutable borrow (below dead loans) may cross
type-level loans, ExtSubtype-Trans and reserved borrows. Along the cores of the types
(`Value.shrCore`: the type below its loans, through the future type of a reserved loan), it is a
chain of the five rules relating mutable and reserved borrows (`MutBorrowCoreStep`):
ExtSubtype-MutableBorrow, -MutableBorrow-Exists, -ReservedBorrow, -ReservedBorrow-Activate and
-ReservedBorrow-Right, every premise read in `ext(Γ)` at `Α = ∅` (in a shared mode the set `Α`
is irrelevant, `ExtSubtype.shared_change_alpha`).

The source is itself a mutable or reserved borrow below loans (`Value.MutBorrowSpine`): the
mutable loans and the future part of the reserved loans crossed are dead, and so is the
reservation lifetime of a reserved-borrow core. The loans can only be removed by the `-Dead-Left`
and shared-loan rules, and the `-Exists` loan rules relate a loan of lifetime `β` with
`Γ ⊢ ρ^? ≤ β`, which is not dead.

Proof-only.
-/

namespace BorrowCheck.BC

/-- A mutable borrow, or a reserved borrow of dead reservation lifetime, under loans whose
    mutable and reserved (future) loans are dead in `Γ`. Proof-only. -/
def Value.MutBorrowSpine (Γ : LftCtx) : Value → Prop
  | .mutBorrow _ _ _ => True
  | .resBorrow α _ _ _ => LftDead Γ (LftVar.toFree? α)
  | .mutLoan α τ => LftDead Γ (LftVar.toFree? α) ∧ τ.MutBorrowSpine Γ
  | .shrLoan _ τ => τ.MutBorrowSpine Γ
  | .resLoan _ _ _ β τ_f => LftDead Γ (LftVar.toFree? β) ∧ τ_f.MutBorrowSpine Γ
  | _ => False

/-- One step between mutable-borrow cores in the shared mode `m`, in `ext(Γ)` at `Α = ∅`: the
    rules of extended subtyping between mutable and reserved borrows. Proof-only. -/
inductive MutBorrowCoreStep (D : DeclCtx) (Δ : TyVarCtx) (Γ : LftCtx) (m : ExtSubtypeMode) :
    Value → Value → Prop where
  /-- ExtSubtype-MutableBorrow -/
  | mutBorrow {a b τ_p τ'_p τ_c τ'_c : Value} {α β : Option Lifetime} :
      a = .mutBorrow α τ_p τ_c →
      b = .mutBorrow β τ'_p τ'_c →
      LftGe Γ α β →
      ExtSubtype D Δ (.ext Γ) ∅ .sharedStrict τ'_p τ_p →
      ExtSubtype D Δ (.ext Γ) ∅ .sharedStrict τ_c τ'_c →
      MutBorrowCoreStep D Δ Γ m a b
  /-- ExtSubtype-MutableBorrow-Exists -/
  | mutBorrowExists {a b τ_p τ'_p τ_c τ'_c : Value} {ρ α β : Option Lifetime} :
      a = .mutBorrow α τ_p τ_c →
      b = .mutBorrow β τ'_p τ'_c →
      m = .sharedExists ρ →
      LftGe Γ α β →
      Compat D τ_p τ'_p →
      ExtSubtype D Δ (.ext Γ) ∅ (ExtSubtypeMode.cross Γ m β) τ_c τ'_c →
      MutBorrowCoreStep D Δ Γ m a b
  /-- ExtSubtype-ReservedBorrow -/
  | resBorrow {a b τ_p τ'_p τ_f τ'_f : Value} {α α' β β' : Option Lifetime} :
      a = .resBorrow α τ_p β τ_f →
      b = .resBorrow α' τ'_p β' τ'_f →
      LftLe Γ α α' →
      LftGe Γ β β' →
      ExtSubtype D Δ (.ext Γ) ∅ .sharedStrict τ_p τ'_p →
      ExtSubtype D Δ (.ext Γ) ∅ .sharedStrict τ'_f τ_f →
      MutBorrowCoreStep D Δ Γ m a b
  /-- ExtSubtype-ReservedBorrow-Activate -/
  | resBorrowActivate {a b τ_p τ_f : Value} {α β : Option Lifetime} :
      a = .resBorrow α τ_p β τ_f →
      b = .mutBorrow β τ_f τ_p →
      LftDead Γ α →
      MutBorrowCoreStep D Δ Γ m a b
  /-- ExtSubtype-ReservedBorrow-Right -/
  | resBorrowRight {a b τ_p τ_f : Value} {α β : Option Lifetime} :
      a = .mutBorrow β τ_f τ_p →
      b = .resBorrow α τ_p β τ_f →
      MutBorrowCoreStep D Δ Γ m a b

/-- A chain of steps between mutable-borrow cores. Proof-only. -/
def MutBorrowCoreChain (D : DeclCtx) (Δ : TyVarCtx) (Γ : LftCtx) (m : ExtSubtypeMode) :
    Value → Value → Prop :=
  Relation.ReflTransGen (MutBorrowCoreStep D Δ Γ m)

/-- A step in a mode is a step in any mode with the same `shared-exists` lifetime, if any. -/
theorem MutBorrowCoreStep.mono_mode {D : DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx}
    {m m' : ExtSubtypeMode} (hex : ∀ ρ, m = .sharedExists ρ → m' = .sharedExists ρ)
    {a b : Value} (h : MutBorrowCoreStep D Δ Γ m a b) : MutBorrowCoreStep D Δ Γ m' a b := by
  cases h with
  | mutBorrow ha hb hge hp hc => exact .mutBorrow ha hb hge hp hc
  | mutBorrowExists ha hb hm hge hpc hc =>
      have hm' := hex _ hm
      subst hm hm'
      exact .mutBorrowExists ha hb rfl hge hpc hc
  | resBorrow ha hb hle hge hp hf => exact .resBorrow ha hb hle hge hp hf
  | resBorrowActivate ha hb hdead => exact .resBorrowActivate ha hb hdead
  | resBorrowRight ha hb => exact .resBorrowRight ha hb

theorem MutBorrowCoreChain.mono_mode {D : DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx}
    {m m' : ExtSubtypeMode} (hex : ∀ ρ, m = .sharedExists ρ → m' = .sharedExists ρ)
    {a b : Value} (h : MutBorrowCoreChain D Δ Γ m a b) : MutBorrowCoreChain D Δ Γ m' a b := by
  induction h with
  | refl => exact .refl
  | tail _ hs ih => exact ih.tail (hs.mono_mode hex)

/-- A premise in a plain context and a shared mode, read in `ext(Γ)` at `∅`. -/
private theorem toExt {D : DeclCtx} {Δ : TyVarCtx} {Γ : ExtLftCtx} (hP : Γ.Plain) {Α : LftSet}
    {m : ExtSubtypeMode} {τ τ' : Value} (hm : m.IsShared) (h : ExtSubtype D Δ Γ Α m τ τ') :
    ExtSubtype D Δ (.ext Γ.ctx) ∅ m τ τ' := by
  have h' := h.shared_change_alpha hm ∅
  rw [hP.eq_ext] at h'
  exact h'

private theorem strict_ex (m : ExtSubtypeMode) :
    ∀ ρ, m.strict = .sharedExists ρ → m = .sharedExists ρ :=
  fun ρ h => m.strict_ne_sharedExists ρ h

private theorem sharedStrict_ex (m : ExtSubtypeMode) :
    ∀ ρ, ExtSubtypeMode.sharedStrict = .sharedExists ρ → m = .sharedExists ρ :=
  fun _ h => by cases h

/-- **Inversion of extended subtyping towards a mutable borrow in a shared mode**: in a plain
    context, in a shared mode whose `shared-exists` lifetime is not dead, a source of a
    mutable-borrow spine is a mutable-borrow spine, and the cores are related by a chain of
    mutable- or reserved-borrow steps. -/
theorem ExtSubtype.mutBorrowCore_chain {D : DeclCtx} {Δ : TyVarCtx} {Γ : ExtLftCtx}
    {Α : LftSet} {m : ExtSubtypeMode} {τ τ' : Value} (h : ExtSubtype D Δ Γ Α m τ τ')
    (hP : Γ.Plain) (hρ : ∀ ρ, m = .sharedExists ρ → ¬ LftDead Γ.ctx ρ) (hm : m.IsShared)
    (hs : τ'.MutBorrowSpine Γ.ctx) :
    τ.MutBorrowSpine Γ.ctx ∧ MutBorrowCoreChain D Δ Γ.ctx m τ.shrCore τ'.shrCore := by
  revert hP hρ hm hs
  apply ExtSubtype.recAll
    (motive_1 := fun Γ _ m τ τ' _ => Γ.Plain → (∀ ρ, m = .sharedExists ρ → ¬ LftDead Γ.ctx ρ) →
      m.IsShared → τ'.MutBorrowSpine Γ.ctx →
      τ.MutBorrowSpine Γ.ctx ∧ MutBorrowCoreChain D Δ Γ.ctx m τ.shrCore τ'.shrCore)
    (motive_2 := fun _ _ _ _ _ _ => True)
    (motive_3 := fun _ _ _ _ _ _ => True) (t := h)
  case refl =>
    intro Γ Α m v₀ v₁ τ he₀ he₁ _ _ _ _ hs
    subst he₀ he₁
    exact ⟨hs, .refl⟩
  case transRule =>
    intro Γ Α m v₀ v₁ v₂ _ _ ih₀ ih₁ hP hρ hm hs
    obtain ⟨hs₁, h₁₂⟩ := ih₁ hP.sealed hρ hm hs
    obtain ⟨hs₀, h₀₁⟩ := ih₀ hP.sealed hρ hm hs₁
    exact ⟨hs₀, h₀₁.trans h₁₂⟩
  case mutBorrow =>
    intro Γ Α m v₀ v₁ α β τ_p τ'_p τ_c τ'_c he₀ he₁ hge _ hp hc _ _ hP _ hm _
    subst he₀ he₁
    have hp' := toExt hP.sealed hm.strict_isShared hp
    have hc' := toExt hP hm.strict_isShared hc
    rw [hm.strict_eq] at hp' hc'
    simp only [Value.MutBorrowSpine, Value.shrCore]
    exact ⟨trivial, .single (.mutBorrow rfl rfl hge hp' hc')⟩
  case mutBorrowExists =>
    intro Γ Α m v₀ v₁ ρ α β τ_p τ'_p τ_c τ'_c he₀ he₁ hmρ hge _ hpc hc _ hP _ hm _
    subst he₀ he₁
    have hc' := toExt hP (hm.cross_isShared _ _) hc
    simp only [Value.MutBorrowSpine, Value.shrCore]
    exact ⟨trivial, .single (.mutBorrowExists rfl rfl hmρ hge hpc hc')⟩
  case resBorrow =>
    intro Γ Α m v₀ v₁ α α' β β' τ_p τ'_p τ_f τ'_f he₀ he₁ hle hge _ hp hf _ _ hP _ hm hs
    subst he₀ he₁
    have hp' := toExt hP.sealed hm.strict_isShared hp
    have hf' := toExt hP.sealed hm.strict_isShared hf
    rw [hm.strict_eq] at hp' hf'
    simp only [Value.MutBorrowSpine, Value.shrCore, LftVar.toFree?_monadLift] at hs ⊢
    exact ⟨hs.leDead hle, .single (.resBorrow rfl rfl hle hge hp' hf')⟩
  case resBorrowActivate =>
    intro Γ Α m v₀ v₁ α β τ_p τ_f he₀ he₁ _ hdead _ _ _ _ _
    subst he₀ he₁
    simp only [Value.MutBorrowSpine, Value.shrCore, LftVar.toFree?_monadLift]
    exact ⟨hdead, .single (.resBorrowActivate rfl rfl hdead)⟩
  case resBorrowRight =>
    intro Γ Α m v₀ v₁ α β τ_p τ_f he₀ he₁ _ _ _ _ _
    subst he₀ he₁
    simp only [Value.MutBorrowSpine, Value.shrCore]
    exact ⟨trivial, .single (.resBorrowRight rfl rfl)⟩
  case sharedResBorrowExists =>
    intro Γ Α m v₀ v₁ ρ α α' β β' τ_p τ'_p τ_f τ'_f he₀ he₁ hmρ hle _ _ _ _ _ hρ _ hs
    subst he₀ he₁
    simp only [Value.MutBorrowSpine, LftVar.toFree?_monadLift] at hs
    exact absurd (hs.leDead hle) (hρ ρ hmρ)
  case mutLoan =>
    intro Γ Α m v₀ v₁ α β τ τ' he₀ he₁ hle _ _ ih hP _ hm hs
    subst he₀ he₁
    simp only [Value.MutBorrowSpine, Value.shrCore, LftVar.toFree?_monadLift] at hs ⊢
    obtain ⟨hsτ, hcore⟩ := ih hP.sealed (fun ρ h => m.strict_ne_sharedExists ρ h)
      hm.strict_isShared hs.2
    exact ⟨⟨hs.1.leDead hle, hsτ⟩, hcore.mono_mode (strict_ex m)⟩
  case resLoan =>
    intro Γ Α m v₀ v₁ α α' β β' τ_p τ'_p τ_c τ'_c τ_f τ'_f he₀ he₁ _ hle _ _ _ _ _ _ ihf hP _ hm hs
    subst he₀ he₁
    simp only [Value.MutBorrowSpine, Value.shrCore, LftVar.toFree?_monadLift] at hs ⊢
    obtain ⟨hsf, hcore⟩ := ihf hP.sealed (fun ρ h => m.strict_ne_sharedExists ρ h)
      hm.strict_isShared hs.2
    exact ⟨⟨hs.1.leDead hle, hsf⟩, hcore.mono_mode (strict_ex m)⟩
  case resLoanActivate =>
    intro Γ Α m v₀ v₁ α β β' τ_p τ_c τ_f τ'_f he₀ he₁ _ _ hle _ _ _ _ _ ih hP _ hm hs
    subst he₀ he₁
    simp only [Value.MutBorrowSpine, Value.shrCore, LftVar.toFree?_monadLift] at hs ⊢
    obtain ⟨hsf, hcore⟩ := ih hP.sealed (fun ρ h => m.strict_ne_sharedExists ρ h)
      hm.strict_isShared hs.2
    exact ⟨⟨hs.1.leDead hle, hsf⟩, hcore.mono_mode (strict_ex m)⟩
  case resLoanDeadRight =>
    intro Γ Α m v₀ v₁ α β τ_p τ_c τ_f he₀ he₁ _ _ _ _ _ _ _ _ _ _ hs
    subst he₀ he₁
    simp only [Value.MutBorrowSpine, Value.shrCore, LftVar.toFree?_monadLift] at hs ⊢
    exact ⟨hs, .refl⟩
  case shrLoan =>
    intro Γ Α m v₀ v₁ α β τ τ' he₀ he₁ _ _ _ ih hP hρ hm hs
    subst he₀ he₁
    simp only [Value.MutBorrowSpine, Value.shrCore] at hs ⊢
    exact ih (hP.restrict α) hρ hm hs
  case shrLoanSubsumed =>
    intro Γ Α m v₀ v₁ α β τ τ' he₀ he₁ _ _ _ _ _ ih hP hρ hm hs
    subst he₀ he₁
    simp only [Value.MutBorrowSpine, Value.shrCore] at hs ⊢
    exact ih (hP.restrict α) hρ hm hs
  case mutLoanDeadLeft =>
    intro Γ Α m v₀ v₁ α τ τ' he₀ he₁ _ hdead _ ih hP _ hm hs
    subst he₀ he₁
    simp only [Value.MutBorrowSpine, Value.shrCore, LftVar.toFree?_monadLift] at hs ⊢
    obtain ⟨hsτ, hcore⟩ := ih hP (fun ρ h => m.strict_ne_sharedExists ρ h) hm.strict_isShared hs
    exact ⟨⟨hdead, hsτ⟩, hcore.mono_mode (strict_ex m)⟩
  case shrLoanDeadLeft =>
    intro Γ Α m v₀ v₁ α τ τ' he₀ he₁ _ _ _ ih hP hρ hm hs
    subst he₀ he₁
    simp only [Value.MutBorrowSpine, Value.shrCore] at hs ⊢
    exact ih (hP.restrict α) hρ hm hs
  case sharedShrLoanLeft =>
    intro Γ Α m v₀ v₁ α τ τ' he₀ he₁ _ _ ih hP hρ hm hs
    subst he₀ he₁
    simp only [Value.MutBorrowSpine, Value.shrCore] at hs ⊢
    exact ih (hP.restrict α) hρ hm hs
  case mutLoanRight =>
    intro Γ Α m v₀ v₁ α τ τ' he₀ he₁ _ _ _ _ ih _ hP _ hm hs
    subst he₀ he₁
    simp only [Value.MutBorrowSpine, Value.shrCore, LftVar.toFree?_monadLift] at hs ⊢
    have e : (Γ.seal.kill α).ctx = Γ.ctx := LftCtx.kill_eq_of_dead hs.1
    rw [e] at ih
    exact (ih (hP.sealKill α) (fun ρ h => m.strict_ne_sharedExists ρ h) hm.strict_isShared
      hs.2).imp id (fun hc => hc.mono_mode (strict_ex m))
  case mutLoanSame =>
    intro Γ Α m v₀ v₁ α τ τ' he₀ he₁ _ _ ih hP _ hm hs
    subst he₀ he₁
    simp only [Value.MutBorrowSpine, Value.shrCore, LftVar.toFree?_monadLift] at hs ⊢
    exact (ih hP.sealed (fun ρ h => m.strict_ne_sharedExists ρ h) hm.strict_isShared
      hs.2).imp id (fun hc => hc.mono_mode (strict_ex m))
  case shrLoanRight =>
    intro Γ Α m v₀ v₁ α τ τ' he₀ he₁ _ _ ih hP hρ hm hs
    subst he₀ he₁
    simp only [Value.MutBorrowSpine, Value.shrCore] at hs ⊢
    exact ih (hP.restrict α) hρ hm hs
  case sharedMutLoanRight =>
    intro Γ Α m v₀ v₁ α τ τ' he₀ he₁ _ _ _ ih hP _ _ hs
    subst he₀ he₁
    simp only [Value.MutBorrowSpine, Value.shrCore, LftVar.toFree?_monadLift] at hs ⊢
    have e : (Γ.seal.kill α).ctx = Γ.ctx := LftCtx.kill_eq_of_dead hs.1
    rw [e] at ih
    exact (ih (hP.sealKill α) (fun _ h => by cases h) ExtSubtypeMode.isShared_sharedStrict
      hs.2).imp id (fun hc => hc.mono_mode (sharedStrict_ex m))
  case sharedResLoan =>
    intro Γ Α m v₀ v₁ α α' β β' τ_p τ'_p τ_c τ'_c τ_f τ'_f he₀ he₁ _ _ hle _ _ _ _ _ ihf hP _ _ hs
    subst he₀ he₁
    simp only [Value.MutBorrowSpine, Value.shrCore, LftVar.toFree?_monadLift] at hs ⊢
    obtain ⟨hsf, hcore⟩ := ihf hP.sealed (fun _ h => by cases h)
      ExtSubtypeMode.isShared_sharedStrict hs.2
    exact ⟨⟨hs.1.leDead hle, hsf⟩, hcore.mono_mode (sharedStrict_ex m)⟩
  case sharedResLoanActivate =>
    intro Γ Α m v₀ v₁ α β τ_p τ_c τ_f he₀ he₁ _ _ _ _ _ _ _ _ hs
    subst he₀ he₁
    simp only [Value.MutBorrowSpine, Value.shrCore, LftVar.toFree?_monadLift] at hs ⊢
    exact ⟨hs, .refl⟩
  case sharedMutLoanExists =>
    intro Γ Α m v₀ v₁ ρ α β τ τ' he₀ he₁ hmρ hle _ _ _ _ hρ _ hs
    subst he₀ he₁
    simp only [Value.MutBorrowSpine, LftVar.toFree?_monadLift] at hs
    exact absurd (hs.1.leDead hle) (hρ ρ hmρ)
  case sharedResLoanExists =>
    intro Γ Α m v₀ v₁ ρ α α' β β' τ_p τ'_p τ_c τ'_c τ_f τ'_f he₀ he₁ hmρ _ hle _ _ _ _ _ _ _ hρ _ hs
    subst he₀ he₁
    simp only [Value.MutBorrowSpine, LftVar.toFree?_monadLift] at hs
    exact absurd (hs.1.leDead hle) (hρ ρ hmρ)
  case literalValue | shrBorrow | box | bot | tuple | adt | cons | consAdt | adtStruct
  | symbolicElim | symbolicSubtype | ifThenElse | sharedBot | sharedAdtStructView
  | sharedConsAdtView =>
    intros
    rename_i hs
    subst_vars
    simp [Value.MutBorrowSpine, Literal.Val.toType] at hs
  case fnPtr =>
    intro Γ _ _ _ _ _ _ _ γ δ _ _ _ C' _ _ _ _ βs _ _ _ hγ hΓ' hv₀ hv₁ hlen hfr hC' hΓ'' hδ hΓ'''
      hιlen hιlive hC hsat hargs hret _ _ _ _ _ hs
    obtain ⟨_, _, _, rfl⟩ := Value.eq_fnPtr_of_mapOptLifetimes hv₁
    simp [Value.MutBorrowSpine] at hs
  case covariant | contravariant | invariant =>
    intros
    trivial
  case fVar | fBox | fLit | fShrBorrow | fBot | fFnPtr | fTuple | fMutLoan | fShrLoan
  | fMutBorrow | fResBorrow | fResLoan | fAdt | fCons | fConsExists | fStruct | fSymbolic
  | fIfThenElse =>
    intros
    trivial

/-- **Head inversion at a mutable borrow** in `ext(Γ)`, in a shared mode whose `shared-exists`
    lifetime is not dead: a source of `&β^? mut (σ_p | σ_c)` is a mutable borrow, or a reserved
    borrow of dead reservation lifetime, below loans whose mutable and reserved (future) loans
    are dead, and its core reaches `&β^? mut (σ_p | σ_c)` by a chain of mutable- or reserved-borrow
    steps. -/
theorem ExtSubtype.mutBorrow_target_chain {D : DeclCtx} {Δ : TyVarCtx} {Γ₀ : LftCtx}
    {Α : LftSet} {m : ExtSubtypeMode} {τ σ_p σ_c : Value} {β : Option Lifetime}
    (h : ExtSubtype D Δ (.ext Γ₀) Α m τ (.mutBorrow β σ_p σ_c)) (hm : m.IsShared)
    (hρ : ∀ ρ, m = .sharedExists ρ → ¬ LftDead Γ₀ ρ) :
    τ.MutBorrowSpine Γ₀ ∧ MutBorrowCoreChain D Δ Γ₀ m τ.shrCore (.mutBorrow β σ_p σ_c) :=
  h.mutBorrowCore_chain ⟨rfl, rfl⟩ hρ hm trivial

/-- **Head inversion at a shared borrow** in `ext(Γ)`, in a shared mode whose `shared-exists`
    lifetime is not dead (`ExtSubtype.shrCore_chain` at a target without loans): a source of
    `&β^? σ` is a shared borrow below loans whose mutable and reserved (future) loans are dead,
    and its core reaches `&β^? σ` by a chain of ExtSubtype-SharedBorrow steps. -/
theorem ExtSubtype.shrBorrow_target_chain {D : DeclCtx} {Δ : TyVarCtx} {Γ₀ : LftCtx}
    {Α : LftSet} {m : ExtSubtypeMode} {τ σ : Value} {β : Option Lifetime}
    (h : ExtSubtype D Δ (.ext Γ₀) Α m τ (.shrBorrow β σ)) (hm : m.IsShared)
    (hρ : ∀ ρ, m = .sharedExists ρ → ¬ LftDead Γ₀ ρ) :
    τ.ShrSpine Γ₀ ∧ ShrCoreChain D Δ Γ₀ τ.shrCore (.shrBorrow β σ) :=
  h.shrCore_chain ⟨rfl, rfl⟩ hρ hm.ne_fnptr trivial

end BorrowCheck.BC

end
