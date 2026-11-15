module

public import BorrowCheck.BC.Proofs.ExtSubtypingErase
public import BorrowCheck.BC.Proofs.SubtypingBase
public import BorrowCheck.BC.EvalRvalue

@[expose] public section

/-! P19 scratch (never imported, never committed): candidate O of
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

/-! #### The permissive judgement does derive G5's ghost fold

`struct S := ∃'x. S { f : bool }`; `&∅ mut (S | S{bool}) ≤ &∅ mut (S | S)` at the hidden `γ`. -/

namespace P19BCO

def S_d : TypeDecl where
  name := "S"
  lifetimes := []
  typeVars := []
  constructors :=
    [{ name := none, «exists» := [⟨"x"⟩], fields := [{ name := none, type := .lit .bool }] }]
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

def κ : Value := .cons "S" 0 [] [.lit .bool]

def τ : Value := .adt "S" [] []

theorem fieldTypes_S (γ : Lifetime) :
    S_d.fieldTypes 0 [] [] ([γ].map some) = [.lit .bool] := by
  simp [TypeDecl.fieldTypes, TypeDecl.ctor, S_d, Constructor.types, Value.substDecl]

theorem fold (Δ : TyVarCtx) (Γ : LftCtx) (γ : Lifetime) :
    ExtSubtype D Δ ⟨Γ, {γ}, ∅, ∅⟩ ∅ .regular κ τ := by
  refine .consAdt (T_d := S_d) (n := 0) (αs' := []) (τs := []) (τs' := [])
    (υs := [.lit .bool]) (τf := [.lit .bool]) (γs := [γ])
    (Γs := [⟨Γ, ∅, ∅, ∅⟩]) rfl rfl hasTypeDecl_S rfl rfl (fun _ hj => by simp at hj)
    (by simp [S_d]) rfl (by simp) (by simp) (fun _ hi => by simp at hi)
    (fun _ hj => by simp at hj) (fieldTypes_S γ) rfl ?_ rfl ?_
  · refine ⟨fun k => ?_, ?_, ?_, ?_, ?_⟩
    · match k with
      | ⟨0, _⟩ => rfl
    · simp [ExtLftCtx.withHide]
    · simp [ExtLftCtx.withHide]
    · intro k j hkj
      match k, j with
      | ⟨0, _⟩, ⟨0, _⟩ => exact absurd rfl hkj
    · intro k
      simp [ExtLftCtx.withHide, ExtLftCtx.exists]
  · intro k hk _
    match k, hk with
    | 0, _ => exact .refl rfl rfl (by simp [ExtLftCtx.NoForbidden, ExtLftCtx.forbidden,
        ExtLftCtx.exists])

/-- G5 step 4 in today's (permissive) extended subtyping: the ghost of the dead borrow
    `&∅ mut (S | S{bool})` is folded to `S` at the hidden `γ`. -/
theorem g5_permissive (Δ : TyVarCtx) (Γ : LftCtx) (γ : Lifetime) :
    ExtSubtype D Δ ⟨Γ, {γ}, ∅, ∅⟩ ∅ .regular
      (.mutBorrow ((none : Option Lifetime) : Option LftVar) τ κ)
      (.mutBorrow ((none : Option Lifetime) : Option LftVar) τ τ) :=
  .mutBorrow (α := none) (β := none) rfl rfl (.refl rfl)
    ⟨(fun _ h => by cases h), (fun _ h => by cases h)⟩
    (.refl rfl rfl (by simp [ExtLftCtx.NoForbidden, τ, Value.lifetimes]))
    (by simpa [LftSet.filterLe] using fold Δ Γ γ)

/-- The same step is not a BC step under O. -/
theorem g5_not_O (Δ : TyVarCtx) (Γ : LftCtx) (γ : Lifetime) :
    ¬ OMutBorrow D Δ ⟨Γ, {γ}, ∅, ∅⟩ ∅ .regular
      (.mutBorrow ((none : Option Lifetime) : Option LftVar) τ κ)
      (.mutBorrow ((none : Option Lifetime) : Option LftVar) τ τ) :=
  fun h => OMutBorrow.not_fold (α := none) (β := none) allCtorsExist_S (Or.inl rfl) h

end P19BCO

/--
info: 'BorrowCheck.BC.P19BCO.g5_not_O' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms P19BCO.g5_not_O

/--
info: 'BorrowCheck.BC.OMutBorrow.not_unfold' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms OMutBorrow.not_unfold

/-! ### Eval-Match-Adt cannot reach the ghost of a dead borrow

Place evaluation (PlaceProj-Deref-MutableBorrow) dereferences only a borrow with a named
lifetime, so no place goes below `&∅ mut (τ_p | τ_c)`; Eval-Match-Adt (and every write) is
blind to ghosts. -/

theorem access_below_deadBorrow {Γ : LftCtx} {τ_p τ_c τ' : Value} {P : List Proj} {k : Capa}
    {Pi : PathElems}
    (h : Access Γ (.mutBorrow ((none : Option Lifetime) : Option LftVar) τ_p τ_c) P k τ' Pi) :
    P = [] := by
  cases h with
  | base hP _ _ => exact hP
  | derefBox hv _ _ _ => cases hv
  | derefMutBorrow hv _ _ _ _ => simp at hv
  | derefSharedBorrow hv _ _ _ _ => cases hv
  | enterMutableLoan hv _ _ _ _ => cases hv
  | enterSharedLoan hv _ _ _ _ => cases hv
  | enterReservedLoan hv _ _ _ _ _ => cases hv
  | fieldTuple hv _ _ _ _ => cases hv
  | fieldCons hv _ _ _ _ => cases hv

end BorrowCheck.BC

end
