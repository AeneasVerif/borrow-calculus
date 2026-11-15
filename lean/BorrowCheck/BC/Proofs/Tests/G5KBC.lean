module

public import BorrowCheck.BC.Proofs.ExtSubtypingErase
public import BorrowCheck.BC.Proofs.SubtypingBase
public import BorrowCheck.BC.EvalRvalue

@[expose] public section

/-! G5-K scratch (never imported, never committed). Seeded with F4 and O from P19BCO; candidate O of
`reports/p19-bc-options.md`. Under O, BC's Reorg-Subtype-Exists compares the current of a
dead borrow `&∅ mut (τ_p | τ_c)` in a sealed context. A sealed derivation erases to plain
subtyping (`ExtSubtype.erase`), and plain subtyping neither folds (F4, copied from
`borrow-check4-vre`, `ExtSubtypingCut.lean`) nor unfolds (`SubtypeM.headAdt`, new) a
constructor of a type all of whose constructors bind existential lifetimes. Hence the BC
ghost steps of G5 (fold) and R (unfold) are not derivable under O, while the permissive
judgement derives G5's fold (`g5_permissive`). -/

namespace BorrowCheck.BC


/-! ### Plain subtyping does not fold (F4)

`Value.stripLoans` removes the loan wrappers that plain subtyping may add or remove
(mutable, shared and reserved loans; a reserved loan is read at its future type). -/

/-- The value below the outermost loan wrappers. -/
def Value.stripLoans : Value → Value
  | .mutLoan _ τ => τ.stripLoans
  | .shrLoan _ τ => τ.stripLoans
  | .resLoan _ _ _ _ τ_f => τ_f.stripLoans
  | τ => τ

/-- Below its loan wrappers, `v` is a constructor application of `T`. -/
def Value.HeadCons (T : String) (v : Value) : Prop :=
  ∃ n τs υs, v.stripLoans = .cons T n τs υs

/-- Below its loan wrappers, `v` is `⊥`. -/
def Value.HeadBot (v : Value) : Prop :=
  ∃ τ, v.stripLoans = .bot τ

/-- Every constructor of `T` binds existential lifetimes. -/
def DeclCtx.AllCtorsExist (D : DeclCtx) (T : String) : Prop :=
  ∀ T_d, D.HasTypeDecl T T_d → ∀ n, n < T_d.constructors.length → T_d.ctorExists n ≠ []

/-- The motive of `SubtypeM.headCons`. -/
def HeadConsMotive (T : String) (v w : Value) : Prop :=
  (v.HeadCons T → w.HeadCons T ∨ w.HeadBot) ∧ (v.HeadBot → w.HeadBot)

theorem HeadConsMotive.trans {T : String} {u v w : Value} (h₀ : HeadConsMotive T u v)
    (h₁ : HeadConsMotive T v w) : HeadConsMotive T u w := by
  refine ⟨fun hu => ?_, fun hu => h₁.2 (h₀.2 hu)⟩
  rcases h₀.1 hu with hv | hv
  · exact h₁.1 hv
  · exact Or.inr (h₁.2 hv)

/-- A motive is inherited through the loan wrappers on both sides. -/
theorem HeadConsMotive.of_strip {T : String} {v w v' w' : Value}
    (hv : v.stripLoans = v'.stripLoans) (hw : w.stripLoans = w'.stripLoans)
    (h : HeadConsMotive T v' w') : HeadConsMotive T v w := by
  simp only [HeadConsMotive, Value.HeadCons, Value.HeadBot, hv, hw]
  exact h

/-- `HeadConsMotive.of_strip`, with the motive first. -/
theorem HeadConsMotive.of_strip' {T : String} {v w v' w' : Value} (h : HeadConsMotive T v' w')
    (hv : v.stripLoans = v'.stripLoans) (hw : w.stripLoans = w'.stripLoans) :
    HeadConsMotive T v w :=
  HeadConsMotive.of_strip hv hw h

/-- A left side that is neither a constructor application nor `⊥` below its loan
    wrappers satisfies the motive vacuously. -/
theorem HeadConsMotive.of_left {T : String} {v w : Value}
    (hc : ¬ v.HeadCons T) (hb : ¬ v.HeadBot) : HeadConsMotive T v w :=
  ⟨fun h => absurd h hc, fun h => absurd h hb⟩

theorem HeadConsMotive.refl (T : String) (v : Value) : HeadConsMotive T v v :=
  ⟨Or.inl, id⟩

theorem HeadConsMotive.toBot (T : String) (v : Value) (τ : Value) :
    HeadConsMotive T v (.bot τ) :=
  ⟨fun _ => Or.inr ⟨τ, rfl⟩, fun _ => ⟨τ, rfl⟩⟩

/-- Close a motive whose left side is neither a constructor application nor `⊥`. -/
local macro "head_vacuous" : tactic =>
  `(tactic| exact HeadConsMotive.of_left
    (by simp [Value.HeadCons, Value.stripLoans]) (by simp [Value.HeadBot, Value.stripLoans]))

/-- **F4.** Plain subtyping (in either mode) does not fold a constructor of a type all
    of whose constructors bind existential lifetimes: below loan wrappers, a constructor
    application of `T` is only related to constructor applications of `T` or to `⊥`,
    and `⊥` only to `⊥`. -/
theorem SubtypeM.headCons {D : DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx} {Α : LftSet}
    {m : SubtypeMode} {v w : Value} {T : String} (hT : D.AllCtorsExist T)
    (h : SubtypeM D Δ Γ Α m v w) : HeadConsMotive T v w := by
  refine SubtypeM.recAll
    (motive_1 := fun _ _ _ v₀ v₁ _ => HeadConsMotive T v₀ v₁)
    (motive_2 := fun _ _ _ _ _ _ => True)
    (motive_3 := fun _ _ _ _ _ => True)
    ?refl ?transRule ?literalValue ?mutBorrow ?shrBorrow ?mutLoan
    ?shrLoan ?resBorrow ?resBorrowActivate ?resBorrowRight ?resLoan ?resLoanActivate
    ?resLoanDeadRight ?shrLoanSubsumed ?box ?tuple ?bot ?mutLoanDeadLeft
    ?shrLoanDeadLeft ?mutLoanRight ?mutLoanSame ?shrLoanRight ?adt ?cons ?consAdt
    ?adtStruct ?fnPtr ?symbolicElim ?symbolicSubtype ?ifThenElse
    ?sharedShrLoanLeft ?sharedBot ?sharedMutLoanRight ?sharedResLoan ?sharedResLoanActivate
    ?covariant ?contravariant ?invariant ?fSubtype ?fVar ?fBox ?fTuple ?fLit ?fMutBorrow
    ?fShrBorrow ?fMutLoan ?fShrLoan ?fResBorrow ?fResLoan ?fAdt ?fCons ?fStruct ?fBot ?fFnPtr
    ?fSymbolic ?fIfThenElse h
  case refl =>
    intro _ _ _ v₀ τ he
    subst he
    exact .refl T v₀
  case transRule =>
    intro _ _ _ _ _ _ _ _ ih₀ ih₁
    exact ih₀.trans ih₁
  case literalValue => intros; subst_vars; head_vacuous
  case mutBorrow => intros; subst_vars; head_vacuous
  case shrBorrow => intros; subst_vars; head_vacuous
  case mutLoan =>
    intros; subst_vars
    exact HeadConsMotive.of_strip' ‹_› rfl rfl
  case shrLoan =>
    intros; subst_vars
    exact HeadConsMotive.of_strip' ‹_› rfl rfl
  case resBorrow => intros; subst_vars; head_vacuous
  case resBorrowActivate => intros; subst_vars; head_vacuous
  case resBorrowRight => intros; subst_vars; head_vacuous
  case resLoan =>
    intros; rename_i he₀ he₁ _ _ _ _ _ _ _ ihf
    subst_vars
    exact HeadConsMotive.of_strip' ihf rfl rfl
  case resLoanActivate =>
    intros; subst_vars
    exact HeadConsMotive.of_strip' (.refl T _) rfl rfl
  case resLoanDeadRight =>
    intros; subst_vars
    exact HeadConsMotive.of_strip' (.refl T _) rfl rfl
  case shrLoanSubsumed =>
    intros; subst_vars
    exact HeadConsMotive.of_strip' ‹_› rfl rfl
  case box => intros; subst_vars; head_vacuous
  case tuple => intros; subst_vars; head_vacuous
  case bot =>
    intros; subst_vars
    exact .toBot T _ _
  case mutLoanDeadLeft =>
    intros; subst_vars
    exact HeadConsMotive.of_strip' ‹_› rfl rfl
  case shrLoanDeadLeft =>
    intros; subst_vars
    exact HeadConsMotive.of_strip' ‹_› rfl rfl
  case mutLoanRight =>
    intros; subst_vars
    exact HeadConsMotive.of_strip' ‹_› rfl rfl
  case mutLoanSame =>
    intros; subst_vars
    exact HeadConsMotive.of_strip' ‹_› rfl rfl
  case shrLoanRight =>
    intros; subst_vars
    exact HeadConsMotive.of_strip' ‹_› rfl rfl
  case adt => intros; subst_vars; head_vacuous
  case cons =>
    intro _ _ _ _ _ T' n τs τs' υs υs' he₀ he₁ _ _ _ _ _
    subst he₀ he₁
    refine ⟨fun ⟨_, _, _, he⟩ => Or.inl ⟨n, τs', υs', ?_⟩, fun ⟨_, he⟩ => ?_⟩
    · simp only [Value.stripLoans, Value.cons.injEq] at he
      rw [he.1]
      rfl
    · simp [Value.stripLoans] at he
  case consAdt =>
    intro _ _ _ _ _ T' T_d n _ _ _ _ _ he₀ he₁ hT_d _ _ _ hn hex _ _ _ _
    subst he₀ he₁
    refine HeadConsMotive.of_left (fun ⟨_, _, _, he⟩ => ?_) (fun ⟨_, he⟩ => ?_)
    · simp only [Value.stripLoans, Value.cons.injEq] at he
      obtain ⟨rfl, -⟩ := he
      exact hT T_d hT_d n hn hex
    · simp [Value.stripLoans] at he
  case adtStruct => intros; subst_vars; head_vacuous
  case fnPtr =>
    intro _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ he₀
    intros
    obtain ⟨_, _, _, rfl⟩ := Value.eq_fnPtr_of_mapOptLifetimes he₀
    head_vacuous
  case symbolicElim => intros; subst_vars; head_vacuous
  case symbolicSubtype => intros; subst_vars; head_vacuous
  case ifThenElse => intros; subst_vars; head_vacuous
  case sharedShrLoanLeft =>
    intros; subst_vars
    exact HeadConsMotive.of_strip' ‹_› rfl rfl
  case sharedBot =>
    intros; subst_vars
    exact .toBot T _ _
  case sharedMutLoanRight =>
    intros; subst_vars
    exact HeadConsMotive.of_strip' ‹_› rfl rfl
  case sharedResLoan =>
    intros; rename_i ihf
    subst_vars
    exact HeadConsMotive.of_strip' ihf rfl rfl
  case sharedResLoanActivate =>
    intros; subst_vars
    exact HeadConsMotive.of_strip' (.refl T _) rfl rfl
  case covariant => intros; trivial
  case contravariant => intros; trivial
  case invariant => intros; trivial
  case fSubtype => intros; trivial
  case fVar => intros; trivial
  case fBox => intros; trivial
  case fTuple => intros; trivial
  case fLit => intros; trivial
  case fMutBorrow => intros; trivial
  case fShrBorrow => intros; trivial
  case fMutLoan => intros; trivial
  case fShrLoan => intros; trivial
  case fResLoan => intros; trivial
  case fResBorrow => intros; trivial
  case fAdt => intros; trivial
  case fCons => intros; trivial
  case fStruct => intros; trivial
  case fBot => intros; trivial
  case fFnPtr => intros; trivial
  case fSymbolic => intros; trivial
  case fIfThenElse => intros; trivial

/-- A constructor application of `T` is not a plain subtype of a value whose stripped
    form is a folded `T`. -/
theorem SubtypeM.not_cons_adt {D : DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx} {Α : LftSet}
    {m : SubtypeMode} {T : String} {n : Nat} {τs υs : List Value} {w : Value}
    {αs : List (Option LftVar)} {τs' : List Value} (hT : D.AllCtorsExist T)
    (hw : w.stripLoans = .adt T αs τs') (h : SubtypeM D Δ Γ Α m (.cons T n τs υs) w) :
    False := by
  rcases (h.headCons hT).1 ⟨n, τs, υs, rfl⟩ with ⟨_, _, _, he⟩ | ⟨_, he⟩
  · rw [hw] at he
    cases he
  · rw [hw] at he
    cases he


/-! ### Plain subtyping does not unfold (dual of F4) -/

/-- Below its loan wrappers, `v` is a folded application of `T`. -/
def Value.HeadAdt (T : String) (v : Value) : Prop :=
  ∃ αs τs, v.stripLoans = .adt T αs τs

/-- The motive of `SubtypeM.headAdt`. -/
def HeadAdtMotive (T : String) (v w : Value) : Prop :=
  (v.HeadAdt T → w.HeadAdt T ∨ w.HeadBot) ∧ (v.HeadBot → w.HeadBot)

theorem HeadAdtMotive.trans {T : String} {u v w : Value} (h₀ : HeadAdtMotive T u v)
    (h₁ : HeadAdtMotive T v w) : HeadAdtMotive T u w := by
  refine ⟨fun hu => ?_, fun hu => h₁.2 (h₀.2 hu)⟩
  rcases h₀.1 hu with hv | hv
  · exact h₁.1 hv
  · exact Or.inr (h₁.2 hv)

theorem HeadAdtMotive.of_strip' {T : String} {v w v' w' : Value} (h : HeadAdtMotive T v' w')
    (hv : v.stripLoans = v'.stripLoans) (hw : w.stripLoans = w'.stripLoans) :
    HeadAdtMotive T v w := by
  simp only [HeadAdtMotive, Value.HeadAdt, Value.HeadBot, hv, hw]
  exact h

theorem HeadAdtMotive.of_left {T : String} {v w : Value}
    (hc : ¬ v.HeadAdt T) (hb : ¬ v.HeadBot) : HeadAdtMotive T v w :=
  ⟨fun h => absurd h hc, fun h => absurd h hb⟩

theorem HeadAdtMotive.refl (T : String) (v : Value) : HeadAdtMotive T v v :=
  ⟨Or.inl, id⟩

theorem HeadAdtMotive.toBot (T : String) (v : Value) (τ : Value) :
    HeadAdtMotive T v (.bot τ) :=
  ⟨fun _ => Or.inr ⟨τ, rfl⟩, fun _ => ⟨τ, rfl⟩⟩

local macro "head_vacuous_adt" : tactic =>
  `(tactic| exact HeadAdtMotive.of_left
    (by simp [Value.HeadAdt, Value.stripLoans]) (by simp [Value.HeadBot, Value.stripLoans]))

/-- **Dual of F4.** Plain subtyping does not unfold a folded application of a type all of
    whose constructors bind existential lifetimes: below loan wrappers, it is only related
    to folded applications of `T` or to `⊥` (Subtype-Adt-Struct needs `exists = []`). -/
theorem SubtypeM.headAdt {D : DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx} {Α : LftSet}
    {m : SubtypeMode} {v w : Value} {T : String} (hT : D.AllCtorsExist T)
    (h : SubtypeM D Δ Γ Α m v w) : HeadAdtMotive T v w := by
  refine SubtypeM.recAll
    (motive_1 := fun _ _ _ v₀ v₁ _ => HeadAdtMotive T v₀ v₁)
    (motive_2 := fun _ _ _ _ _ _ => True)
    (motive_3 := fun _ _ _ _ _ => True)
    ?refl ?transRule ?literalValue ?mutBorrow ?shrBorrow ?mutLoan
    ?shrLoan ?resBorrow ?resBorrowActivate ?resBorrowRight ?resLoan ?resLoanActivate
    ?resLoanDeadRight ?shrLoanSubsumed ?box ?tuple ?bot ?mutLoanDeadLeft
    ?shrLoanDeadLeft ?mutLoanRight ?mutLoanSame ?shrLoanRight ?adt ?cons ?consAdt
    ?adtStruct ?fnPtr ?symbolicElim ?symbolicSubtype ?ifThenElse
    ?sharedShrLoanLeft ?sharedBot ?sharedMutLoanRight ?sharedResLoan ?sharedResLoanActivate
    ?covariant ?contravariant ?invariant ?fSubtype ?fVar ?fBox ?fTuple ?fLit ?fMutBorrow
    ?fShrBorrow ?fMutLoan ?fShrLoan ?fResBorrow ?fResLoan ?fAdt ?fCons ?fStruct ?fBot ?fFnPtr
    ?fSymbolic ?fIfThenElse h
  case refl =>
    intro _ _ _ v₀ τ he
    subst he
    exact .refl T v₀
  case transRule =>
    intro _ _ _ _ _ _ _ _ ih₀ ih₁
    exact ih₀.trans ih₁
  case literalValue => intros; subst_vars; head_vacuous_adt
  case mutBorrow => intros; subst_vars; head_vacuous_adt
  case shrBorrow => intros; subst_vars; head_vacuous_adt
  case mutLoan =>
    intros; subst_vars
    exact HeadAdtMotive.of_strip' ‹_› rfl rfl
  case shrLoan =>
    intros; subst_vars
    exact HeadAdtMotive.of_strip' ‹_› rfl rfl
  case resBorrow => intros; subst_vars; head_vacuous_adt
  case resBorrowActivate => intros; subst_vars; head_vacuous_adt
  case resBorrowRight => intros; subst_vars; head_vacuous_adt
  case resLoan =>
    intros; rename_i he₀ he₁ _ _ _ _ _ _ _ ihf
    subst_vars
    exact HeadAdtMotive.of_strip' ihf rfl rfl
  case resLoanActivate =>
    intros; subst_vars
    exact HeadAdtMotive.of_strip' (.refl T _) rfl rfl
  case resLoanDeadRight =>
    intros; subst_vars
    exact HeadAdtMotive.of_strip' (.refl T _) rfl rfl
  case shrLoanSubsumed =>
    intros; subst_vars
    exact HeadAdtMotive.of_strip' ‹_› rfl rfl
  case box => intros; subst_vars; head_vacuous_adt
  case tuple => intros; subst_vars; head_vacuous_adt
  case bot =>
    intros; subst_vars
    exact .toBot T _ _
  case mutLoanDeadLeft =>
    intros; subst_vars
    exact HeadAdtMotive.of_strip' ‹_› rfl rfl
  case shrLoanDeadLeft =>
    intros; subst_vars
    exact HeadAdtMotive.of_strip' ‹_› rfl rfl
  case mutLoanRight =>
    intros; subst_vars
    exact HeadAdtMotive.of_strip' ‹_› rfl rfl
  case mutLoanSame =>
    intros; subst_vars
    exact HeadAdtMotive.of_strip' ‹_› rfl rfl
  case shrLoanRight =>
    intros; subst_vars
    exact HeadAdtMotive.of_strip' ‹_› rfl rfl
  case adt =>
    intro _ _ _ _ _ T' _ αs αs' τs τs' he₀ he₁ _ _ _ _ _ _
    subst he₀ he₁
    refine ⟨fun ⟨_, _, he⟩ => ?_, fun ⟨_, he⟩ => ?_⟩
    · simp only [Value.stripLoans, Value.adt.injEq] at he
      obtain ⟨rfl, -⟩ := he
      exact Or.inl ⟨_, _, rfl⟩
    · simp [Value.stripLoans] at he

  case cons => intros; subst_vars; head_vacuous_adt

  case consAdt => intros; subst_vars; head_vacuous_adt

  case adtStruct =>
    intros; subst_vars
    refine HeadAdtMotive.of_left (fun ⟨_, _, he⟩ => ?_) (fun ⟨_, he⟩ => ?_)
    · simp only [Value.stripLoans, Value.adt.injEq] at he
      obtain ⟨rfl, -⟩ := he
      exact hT _ ‹D.HasTypeDecl _ _› 0 (by omega) ‹_ = []›
    · simp [Value.stripLoans] at he

  case fnPtr =>
    intro _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ he₀
    intros
    obtain ⟨_, _, _, rfl⟩ := Value.eq_fnPtr_of_mapOptLifetimes he₀
    head_vacuous_adt
  case symbolicElim => intros; subst_vars; head_vacuous_adt
  case symbolicSubtype => intros; subst_vars; head_vacuous_adt
  case ifThenElse => intros; subst_vars; head_vacuous_adt
  case sharedShrLoanLeft =>
    intros; subst_vars
    exact HeadAdtMotive.of_strip' ‹_› rfl rfl
  case sharedBot =>
    intros; subst_vars
    exact .toBot T _ _
  case sharedMutLoanRight =>
    intros; subst_vars
    exact HeadAdtMotive.of_strip' ‹_› rfl rfl
  case sharedResLoan =>
    intros; rename_i ihf
    subst_vars
    exact HeadAdtMotive.of_strip' ihf rfl rfl
  case sharedResLoanActivate =>
    intros; subst_vars
    exact HeadAdtMotive.of_strip' (.refl T _) rfl rfl
  case covariant => intros; trivial
  case contravariant => intros; trivial
  case invariant => intros; trivial
  case fSubtype => intros; trivial
  case fVar => intros; trivial
  case fBox => intros; trivial
  case fTuple => intros; trivial
  case fLit => intros; trivial
  case fMutBorrow => intros; trivial
  case fShrBorrow => intros; trivial
  case fMutLoan => intros; trivial
  case fShrLoan => intros; trivial
  case fResLoan => intros; trivial
  case fResBorrow => intros; trivial
  case fAdt => intros; trivial
  case fCons => intros; trivial
  case fStruct => intros; trivial
  case fBot => intros; trivial
  case fFnPtr => intros; trivial
  case fSymbolic => intros; trivial
  case fIfThenElse => intros; trivial


theorem SubtypeM.not_adt_cons {D : DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx} {Α : LftSet}
    {m : SubtypeMode} {T : String} {αs : List (Option LftVar)} {τs : List Value} {w : Value}
    {n : Nat} {τs' υs : List Value} (hT : D.AllCtorsExist T)
    (hw : w.stripLoans = .cons T n τs' υs) (h : SubtypeM D Δ Γ Α m (.adt T αs τs) w) :
    False := by
  rcases (h.headAdt hT).1 ⟨αs, τs, rfl⟩ with ⟨_, _, he⟩ | ⟨_, he⟩
  · rw [hw] at he
    cases he
  · rw [hw] at he
    cases he

/-! ### Candidate O: BC's ExtSubtype-MutableBorrow seals the currents of dead borrows

In Reorg-Subtype-Exists's context `Γ₁`, every lifetime of `Ω` is valid (`all_valid`), so a
dead borrow of `Ω` is exactly a borrow whose lifetime is `∅`. O seals the current premise
when either side's lifetime is `∅` (`oCur`). The premise is stated here with the permissive
judgement in the sealed context, which over-approximates O's flagged judgement (a sealed
context binds nothing in either), so the non-derivability results below are conservative. -/

/-- O's context for the current premise of ExtSubtype-MutableBorrow. -/
def oCur (Γ : ExtLftCtx) (α β : Option Lifetime) : ExtLftCtx :=
  if α = none ∨ β = none then Γ.seal else Γ

/-- O's ExtSubtype-MutableBorrow (BC-side): the permissive rule with `oCur`. -/
def OMutBorrow (D : DeclCtx) (Δ : TyVarCtx) (Γ : ExtLftCtx) (Α : LftSet) (m : SubtypeMode)
    (v₀ v₁ : Value) : Prop :=
  ∃ (α β : Option Lifetime) (τ_p τ'_p τ_c τ'_c : Value),
    v₀ = .mutBorrow α τ_p τ_c ∧ v₁ = .mutBorrow β τ'_p τ'_c ∧
    LftGe Γ.ctx α β ∧ (Γ.NotForbidden α ∧ Γ.NotForbidden β) ∧
    ExtSubtype D Δ Γ.seal ∅ m τ'_p τ_p ∧
    ExtSubtype D Δ (oCur Γ α β) (LftSet.filterLe Γ.ctx α Α) m τ_c τ'_c

theorem optFree_inj {a b : Option Lifetime}
    (h : (do let x ← a; pure (LftVar.free x)) = (do let x ← b; pure (LftVar.free x))) :
    a = b := by
  cases a with
  | none =>
    cases b with
    | none => rfl
    | some _ => simp at h
  | some x =>
    cases b with
    | none => simp at h
    | some y =>
      simp only [Option.bind_eq_bind, Option.bind_some, Option.pure_def, Option.some.injEq,
        LftVar.free.injEq] at h
      rw [h]

/-- Under O, the ghost of a dead borrow (either side `∅`) moves by plain subtyping only. -/
theorem OMutBorrow.dead_plain {D : DeclCtx} {Δ : TyVarCtx} {Γ : ExtLftCtx} {Α : LftSet}
    {m : SubtypeMode} {α β : Option Lifetime} {τ_p τ'_p τ_c τ'_c : Value}
    (hdead : α = none ∨ β = none)
    (h : OMutBorrow D Δ Γ Α m (.mutBorrow α τ_p τ_c) (.mutBorrow β τ'_p τ'_c)) :
    ∃ Α', SubtypeM D Δ Γ.ctx Α' m τ_c τ'_c := by
  obtain ⟨α', β', _, _, _, _, h₀, h₁, -, -, -, hc⟩ := h
  simp only [Value.mutBorrow.injEq] at h₀ h₁
  obtain ⟨hα, rfl, rfl⟩ := h₀
  obtain ⟨hβ, rfl, rfl⟩ := h₁
  obtain rfl := optFree_inj hα
  obtain rfl := optFree_inj hβ
  simp only [oCur, hdead, if_true] at hc
  exact ⟨_, hc.erase rfl rfl⟩

/-- **G5 is not a BC step under O**: the ghost of a dead borrow cannot be folded. -/
theorem OMutBorrow.not_fold {D : DeclCtx} {Δ : TyVarCtx} {Γ : ExtLftCtx} {Α : LftSet}
    {m : SubtypeMode} {α β : Option Lifetime} {τ_p τ'_p : Value} {T : String} {n : Nat}
    {τs υs τs' : List Value} {αs : List (Option LftVar)} (hT : D.AllCtorsExist T)
    (hdead : α = none ∨ β = none)
    (h : OMutBorrow D Δ Γ Α m (.mutBorrow α τ_p (.cons T n τs υs))
      (.mutBorrow β τ'_p (.adt T αs τs'))) : False := by
  obtain ⟨_, hs⟩ := h.dead_plain hdead
  exact SubtypeM.not_cons_adt hT rfl hs

/-- **R is not a BC step under O**: the ghost of a dead borrow cannot be unfolded. -/
theorem OMutBorrow.not_unfold {D : DeclCtx} {Δ : TyVarCtx} {Γ : ExtLftCtx} {Α : LftSet}
    {m : SubtypeMode} {α β : Option Lifetime} {τ_p τ'_p : Value} {T : String} {n : Nat}
    {τs υs τs' : List Value} {αs : List (Option LftVar)} (hT : D.AllCtorsExist T)
    (hdead : α = none ∨ β = none)
    (h : OMutBorrow D Δ Γ Α m (.mutBorrow α τ_p (.adt T αs τs'))
      (.mutBorrow β τ'_p (.cons T n τs υs))) : False := by
  obtain ⟨_, hs⟩ := h.dead_plain hdead
  exact SubtypeM.not_adt_cons hT rfl hs

/-- Under O, a live borrow (both sides named) keeps the permissive current premise: O
    restricts nothing there (`poll`'s loop refold, `reborrow`'s unfold). -/
theorem oCur_live (Γ : ExtLftCtx) (a b : Lifetime) : oCur Γ (some a) (some b) = Γ := by
  simp [oCur]

/-! ## G5-K, step 2: the kill-step of the enclosing `w` folds the current of `r` at depth 2

`struct S := ∃x. S { f : &x bool, next : Box<S> }`. The live inner borrow
`r : &r mut (S | S{&η bool, Box<mut_loan r S>})` holds its own loan in its current (the box `b`
it borrows from was moved into `next`). `w : &w mut (&r mut (S | S{…}) | …)` has the promise
`&r mut (S | S)` (its loaned place's type when `w` was created). The kill-step of
ExtForgettable-MutableBorrow for `w` runs in `K = ⟨kill(Γ, w).ctx, kill(Γ, w).hide, ∅, cons ∪ rv⟩`.
With `Γ ⊢ r ≤ w` (Reorg-AddConstraint), `r` is dead in `K`, so the self-loan field folds by
ExtSubtype-MutableLoan-Dead-Left, and `η ∈ K.hide`. -/

namespace G5K

def x : Lifetime := ⟨"x"⟩

def S_d : TypeDecl where
  name := "S"
  lifetimes := []
  typeVars := []
  constructors :=
    [{ name := none, «exists» := [x],
       fields := [{ name := none, type := .shrBorrow (some (.free x)) (.lit .bool) },
                  { name := none, type := .box (.adt "S" [] []) }] }]
  move := none
  copy := none
  forget := []
  call := []
  lifetimeConstraints := ∅

def D : DeclCtx := ⟨[S_d], []⟩

theorem hasTypeDecl_S : D.HasTypeDecl "S" S_d := by
  simp [DeclCtx.HasTypeDecl, D, S_d]

theorem allCtorsExist_S : D.AllCtorsExist "S" := by
  intro T_d hT_d n hn
  simp only [DeclCtx.HasTypeDecl, D, S_d, List.find?_cons, decide_true,
    Option.some.injEq] at hT_d
  subst hT_d
  simp only [List.length_cons, List.length_nil] at hn
  obtain rfl : n = 0 := by omega
  simp [TypeDecl.ctorExists, TypeDecl.ctor]

/-- `S` (folded, no arguments). -/
def Sty : Value := .adt "S" [] []

/-- `S{&η bool, Box<mut_loan r S>}`: `r`'s current, unfolded at `η`, holding `r`'s own loan. -/
def cur (η r : Lifetime) : Value :=
  .cons "S" 0 [] [.shrBorrow (some (.free η)) (.lit .bool),
    .box (.mutLoan (some (.free r)) Sty)]

theorem fieldTypes_S (γ : Lifetime) :
    S_d.fieldTypes 0 [] [] ([γ].map some) =
      [.shrBorrow (some (.free γ)) (.lit .bool), .box Sty] := by
  simp [TypeDecl.fieldTypes, TypeDecl.ctor, TypeDecl.ctorBinders, TypeDecl.ctorExists, S_d,
    Constructor.types, Value.substDecl, TypeDecl.substLftVar, TypeDecl.lftArg, Sty, x]

/-- The fold of `r`'s current at the hidden `η`, in any context where `r` is dead. -/
theorem fold {Δ : TyVarCtx} {Kc : LftCtx} {Y : Finset Lifetime} {Α : LftSet} {η r : Lifetime}
    (hηY : η ∉ Y) (hdead : LftDead Kc (some r)) :
    ExtSubtype D Δ ⟨Kc, {η}, ∅, Y⟩ Α .regular (cur η r) Sty := by
  refine .consAdt (T_d := S_d) (n := 0) (αs' := []) (τs := []) (τs' := [])
    (υs := [.shrBorrow (some (.free η)) (.lit .bool), .box (.mutLoan (some (.free r)) Sty)])
    (τf := [.shrBorrow (some (.free η)) (.lit .bool), .box Sty]) (γs := [η])
    (Γs := [⟨Kc, ∅, ∅, Y⟩, ⟨Kc, ∅, ∅, Y⟩]) rfl rfl hasTypeDecl_S rfl rfl
    (fun _ hj => by simp at hj) (by simp [S_d]) rfl (by simp) (by simp)
    (fun _ hi => by simp at hi) (fun _ hj => by simp at hj) (fieldTypes_S η) rfl ?_ rfl ?_
  · refine ⟨fun k => ?_, ?_, ?_, ?_, ?_⟩
    · match k with
      | ⟨0, _⟩ => rfl
      | ⟨1, _⟩ => rfl
    · refine Finset.biUnion_subset.mpr (fun k _ => ?_)
      match k with
      | ⟨0, _⟩ => simp
      | ⟨1, _⟩ => simp
    · refine Finset.biUnion_subset.mpr (fun k _ => ?_)
      match k with
      | ⟨0, _⟩ => simp
      | ⟨1, _⟩ => simp
    · intro k j _
      match k, j with
      | ⟨0, _⟩, ⟨0, _⟩ => simp [ExtLftCtx.exists]
      | ⟨0, _⟩, ⟨1, _⟩ => simp [ExtLftCtx.exists]
      | ⟨1, _⟩, ⟨0, _⟩ => simp [ExtLftCtx.exists]
      | ⟨1, _⟩, ⟨1, _⟩ => simp [ExtLftCtx.exists]
    · intro k
      match k with
      | ⟨0, _⟩ => simp [ExtLftCtx.withHide, ExtLftCtx.exists]
      | ⟨1, _⟩ => simp [ExtLftCtx.withHide, ExtLftCtx.exists]
  · intro k hk _
    match k, hk with
    | 0, _ =>
      exact .refl rfl rfl (by
        simp [ExtLftCtx.NoForbidden, ExtLftCtx.forbidden, ExtLftCtx.exists, Value.lifetimes]
        ext a
        simp only [Finset.mem_inter, Finset.mem_singleton, Finset.notMem_empty, iff_false,
          not_and]
        rintro rfl
        exact hηY)
    | 1, _ =>
      exact .box rfl rfl (.mutLoanDeadLeft rfl rfl (by decide) hdead
        (.refl rfl rfl (by simp [ExtLftCtx.NoForbidden, Sty, Value.lifetimes])))

/-- **G5-K step 2 (paper premise checked).** The kill-step of `w` compares its current
    `&r mut (S | S{&η bool, Box<mut_loan r S>})` with its promise `&r mut (S | S)`: today's
    ExtSubtype-MutableBorrow folds `r`'s current at depth 2. -/
theorem w_killStep {Δ : TyVarCtx} {Kc : LftCtx} {Y : Finset Lifetime} {η r : Lifetime}
    (hηY : η ∉ Y) (hrY : r ∉ Y) (hrη : r ≠ η) (hdead : LftDead Kc (some r)) :
    ExtSubtype D Δ ⟨Kc, {η}, ∅, Y⟩ ∅ .regular
      (.mutBorrow (some (.free r)) Sty (cur η r)) (.mutBorrow (some (.free r)) Sty Sty) :=
  .mutBorrow (α := some r) (β := some r) rfl rfl (.refl rfl)
    ⟨fun a ha => by
        cases ha
        simp [ExtLftCtx.forbidden, ExtLftCtx.exists, hrY, hrη],
     fun a ha => by
        cases ha
        simp [ExtLftCtx.forbidden, ExtLftCtx.exists, hrY, hrη]⟩
    (.refl rfl rfl (by simp [ExtLftCtx.NoForbidden, Sty, Value.lifetimes]))
    (fold hηY hdead)

/-- Under O (syntactic `∅` test), the current premise of the depth-2 borrow is unsealed, so
    the same step is a BC step under O. -/
theorem w_killStep_O {Δ : TyVarCtx} {Kc : LftCtx} {Y : Finset Lifetime} {η r : Lifetime}
    (hηY : η ∉ Y) (hrY : r ∉ Y) (hrη : r ≠ η) (hdead : LftDead Kc (some r)) :
    OMutBorrow D Δ ⟨Kc, {η}, ∅, Y⟩ ∅ .regular
      (.mutBorrow (some (.free r)) Sty (cur η r)) (.mutBorrow (some (.free r)) Sty Sty) :=
  ⟨some r, some r, Sty, Sty, cur η r, Sty, rfl, rfl, .refl rfl,
    ⟨fun a ha => by
        cases ha
        simp [ExtLftCtx.forbidden, ExtLftCtx.exists, hrY, hrη],
     fun a ha => by
        cases ha
        simp [ExtLftCtx.forbidden, ExtLftCtx.exists, hrY, hrη]⟩,
    .refl rfl rfl (by simp [ExtLftCtx.NoForbidden, Sty, Value.lifetimes]),
    by simpa [oCur] using fold (Α := LftSet.filterLe Kc (some r) ∅) hηY hdead⟩

/-- The *semantic* variant of O: also seal the current of a borrow whose lifetime is dead in the
    context of the premise (which, inside a kill-step, includes the borrows killed with `w`). -/
noncomputable def oCurSem (Γ : ExtLftCtx) (α β : Option Lifetime) : ExtLftCtx :=
  open Classical in
  if α = none ∨ β = none ∨ LftDead Γ.ctx α ∨ LftDead Γ.ctx β then Γ.seal else Γ

def OSemMutBorrow (D : DeclCtx) (Δ : TyVarCtx) (Γ : ExtLftCtx) (Α : LftSet) (m : SubtypeMode)
    (v₀ v₁ : Value) : Prop :=
  ∃ (α β : Option Lifetime) (τ_p τ'_p τ_c τ'_c : Value),
    v₀ = .mutBorrow α τ_p τ_c ∧ v₁ = .mutBorrow β τ'_p τ'_c ∧
    LftGe Γ.ctx α β ∧ (Γ.NotForbidden α ∧ Γ.NotForbidden β) ∧
    ExtSubtype D Δ Γ.seal ∅ m τ'_p τ_p ∧
    ExtSubtype D Δ (oCurSem Γ α β) (LftSet.filterLe Γ.ctx α Α) m τ_c τ'_c

/-- **Semantic O blocks G5-K step 2 when `r ≤ w`**: the fold of `r`'s current inside `w`'s
    kill-step is refused, because `r` is dead in the kill context. -/
theorem w_killStep_not_OSem {Δ : TyVarCtx} {K : ExtLftCtx} {Α : LftSet} {η r : Lifetime}
    (hdead : LftDead K.ctx (some r)) :
    ¬ OSemMutBorrow D Δ K Α .regular
      (.mutBorrow (some (.free r)) Sty (cur η r)) (.mutBorrow (some (.free r)) Sty Sty) := by
  rintro ⟨α, β, _, _, _, _, h₀, h₁, -, -, -, hc⟩
  simp only [Value.mutBorrow.injEq] at h₀ h₁
  obtain ⟨hα, rfl, rfl⟩ := h₀
  obtain ⟨hβ, rfl, rfl⟩ := h₁
  obtain rfl : α = some r := by
    cases α with
    | none => simp [LftVar.ofOpt] at hα
    | some a => simp [LftVar.ofOpt] at hα; rw [hα]
  have hseal : oCurSem K (some r) β = K.seal := by
    simp [oCurSem, hdead]
  rw [hseal] at hc
  exact SubtypeM.not_cons_adt allCtorsExist_S rfl (hc.erase rfl rfl)

/-! ## G5-K0: no enclosing borrow is needed

Forget `r` itself (Reorg-Subtype-Exists, `Α = {η}`, ExtSubtype-Bot): `r`'s own kill-step runs in
`⟨kill(Γ, r).ctx, {η}, ∅, ∅⟩`, where `r` is dead. It is the same fold, on `r`'s spine, so
neither O nor (T) refuses it. -/

theorem r_killStep {Δ : TyVarCtx} {Kc : LftCtx} {Y : Finset Lifetime} {η r : Lifetime}
    (hηY : η ∉ Y) (hdead : LftDead Kc (some r)) :
    ExtSubtype D Δ ⟨Kc, {η}, ∅, Y⟩ ∅ .regular (cur η r) Sty :=
  fold hηY hdead

/-- At the formation of the cyclic borrow (ReorgEnd-MutableBorrow-Cyclic), `cmbToCml` needs
    `has_type(v'_c, τ_f)`, i.e. plain `toBC(v'_c) ≤ τ_f`. Here `τ_f = S` (`r`'s promise, which
    cannot mention the hidden `η`, is `S`, and plain subtyping keeps folded headers). An
    unfolded content is never a plain subtype of `S`, whatever its fields (F4). -/
theorem cmbToCml_needs_fold {Δ : TyVarCtx} {Γ : LftCtx} {Α : LftSet} {υs : List Value} :
    ¬ Subtype D Δ Γ Α (.cons "S" 0 [] υs) Sty :=
  fun h => SubtypeM.not_cons_adt allCtorsExist_S rfl h

end G5K

end BorrowCheck.BC

/--
info: 'BorrowCheck.BC.G5K.w_killStep_O' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms BorrowCheck.BC.G5K.w_killStep_O

/--
info: 'BorrowCheck.BC.G5K.w_killStep_not_OSem' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms BorrowCheck.BC.G5K.w_killStep_not_OSem

/--
info: 'BorrowCheck.BC.G5K.cmbToCml_needs_fold' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms BorrowCheck.BC.G5K.cmbToCml_needs_fold

end
