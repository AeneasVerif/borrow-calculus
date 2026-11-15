module

public import BorrowCheck.BC.Proofs.ExtSubtypingErase
public import BorrowCheck.BC.Proofs.SubtypingBase
public import BorrowCheck.BC.EvalRvalue

@[expose] public section

/-! P19 refuter B scratch (never imported, never committed). Lines copied from
`BC/Proofs/Tests/P19BCO.lean` (F4, `SubtypeM.headCons`, the declaration `S`), then the new
attack: BC turns the ghost of an inner mutable borrow into a reserved borrow
(ExtSubtype-ReservedBorrow-Right), after folding its current (G5). -/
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

/-- BC ghost step 1 (G5 at an inner, live borrow `&a mut`): the current is folded at the
    hidden `γ`. -/
theorem g5_inner (Δ : TyVarCtx) (Γ : LftCtx) (γ : Lifetime) (a : Option Lifetime)
    (ha : ExtLftCtx.NotForbidden ⟨Γ, {γ}, ∅, ∅⟩ a) :
    ExtSubtype D Δ ⟨Γ, {γ}, ∅, ∅⟩ ∅ .regular
      (.mutBorrow (a : Option LftVar) τ κ)
      (.mutBorrow (a : Option LftVar) τ τ) :=
  .mutBorrow (α := a) (β := a) rfl rfl (.refl rfl) ⟨ha, ha⟩
    (.refl rfl rfl (by simp [ExtLftCtx.NoForbidden, τ, Value.lifetimes]))
    (by cases a <;> simpa [LftSet.filterLe] using fold Δ Γ γ)

end P19BCO

/-! ### The attack: an inner mutable-borrow ghost becomes a reserved borrow

`curOf v` is the "current-like" component below the loan wrappers: the current of a mutable
borrow, the promise of a reserved borrow. Plain subtyping keeps it a constructor application
of `T` (or `⊥`), because the only rules that move it between the two borrow shapes
(ReservedBorrow-Right / -Activate) copy it verbatim, and the rules that relate it inside one
shape are plain subtyping (F4 applies). -/

def curOf (v : Value) : Option Value :=
  match v.stripLoans with
  | .mutBorrow _ _ c => some c
  | .resBorrow _ p _ _ => some p
  | _ => none

def CurConsOrBot (P : Value → Prop) (v : Value) : Prop :=
  ∃ c, curOf v = some c ∧ (P c ∨ c.HeadBot)

def CurMotive (P : Value → Prop) (v w : Value) : Prop :=
  CurConsOrBot P v → CurConsOrBot P w ∨ w.HeadBot

theorem CurMotive.of_strip' {T : Value → Prop} {v w v' w' : Value} (h : CurMotive T v' w')
    (hv : v.stripLoans = v'.stripLoans) (hw : w.stripLoans = w'.stripLoans) :
    CurMotive T v w := by
  simpa only [CurMotive, CurConsOrBot, curOf, Value.HeadBot, hv, hw] using h

theorem CurMotive.vacuous {T : Value → Prop} {v w : Value} (hv : curOf v = none) :
    CurMotive T v w := fun ⟨_, hc, _⟩ => by rw [hv] at hc; cases hc

local macro "cur_vacuous" : tactic =>
  `(tactic| exact CurMotive.vacuous (by simp [curOf, Value.stripLoans]))

theorem headCons_or_bot {D : DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx} {Α : LftSet}
    {m : SubtypeMode} {T : String} {c c' : Value} (hT : D.AllCtorsExist T)
    (h : SubtypeM D Δ Γ Α m c c') (hc : c.HeadCons T ∨ c.HeadBot) :
    c'.HeadCons T ∨ c'.HeadBot := by
  rcases hc with hc | hc
  · exact (h.headCons hT).1 hc
  · exact Or.inr ((h.headCons hT).2 hc)

/-- Generic over the head predicate `T` kept by plain subtyping (constructor applications by
    F4, folded applications by its dual). -/
theorem SubtypeM.curGen {D : DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx} {Α : LftSet}
    {m : SubtypeMode} {v w : Value} {T : Value → Prop}
    (hP : ∀ {Γ : LftCtx} {Α : LftSet} {m : SubtypeMode} {c c' : Value},
      SubtypeM D Δ Γ Α m c c' → T c ∨ c.HeadBot → T c' ∨ c'.HeadBot)
    (hB : ∀ {Γ : LftCtx} {Α : LftSet} {m : SubtypeMode} {c c' : Value},
      SubtypeM D Δ Γ Α m c c' → c.HeadBot → c'.HeadBot)
    (h : SubtypeM D Δ Γ Α m v w) : CurMotive T v w := by
  refine SubtypeM.recAll
    (motive_1 := fun _ _ _ v₀ v₁ _ => CurMotive T v₀ v₁)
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
    exact Or.inl
  case transRule =>
    intro _ _ _ _ _ _ _ h₁ ih₀ ih₁ hu
    rcases ih₀ hu with hv | hv
    · exact ih₁ hv
    · exact Or.inr (hB h₁ hv)
  case literalValue => intros; subst_vars; cur_vacuous
  case mutBorrow =>
    intro _ _ _ _ _ _ _ _ _ _ _ he₀ he₁ _ _ hc _ _
    subst he₀ he₁
    rintro ⟨c, hcur, hhead⟩
    simp only [curOf, Value.stripLoans, Option.some.injEq] at hcur
    subst hcur
    exact Or.inl ⟨_, by simp [curOf, Value.stripLoans], hP hc hhead⟩
  case shrBorrow => intros; subst_vars; cur_vacuous
  case mutLoan =>
    intros; subst_vars
    exact CurMotive.of_strip' ‹_› rfl rfl
  case shrLoan =>
    intros; subst_vars
    exact CurMotive.of_strip' ‹_› rfl rfl
  case resBorrow =>
    intro _ _ _ _ _ _ _ _ _ _ _ _ _ he₀ he₁ _ _ hp _ _ _
    subst he₀ he₁
    rintro ⟨c, hcur, hhead⟩
    simp only [curOf, Value.stripLoans, Option.some.injEq] at hcur
    subst hcur
    exact Or.inl ⟨_, by simp [curOf, Value.stripLoans], hP hp hhead⟩
  case resBorrowActivate =>
    intros; subst_vars
    rintro ⟨c, hcur, hhead⟩
    simp only [curOf, Value.stripLoans, Option.some.injEq] at hcur
    subst hcur
    exact Or.inl ⟨_, by simp [curOf, Value.stripLoans], hhead⟩
  case resBorrowRight =>
    intros; subst_vars
    rintro ⟨c, hcur, hhead⟩
    simp only [curOf, Value.stripLoans, Option.some.injEq] at hcur
    subst hcur
    exact Or.inl ⟨_, by simp [curOf, Value.stripLoans], hhead⟩
  case resLoan =>
    intros; rename_i he₀ he₁ _ _ _ _ _ _ _ ihf
    subst_vars
    exact CurMotive.of_strip' ihf rfl rfl
  case resLoanActivate =>
    intros; subst_vars
    exact CurMotive.of_strip' (fun h => Or.inl h) rfl rfl
  case resLoanDeadRight =>
    intros; subst_vars
    exact CurMotive.of_strip' (fun h => Or.inl h) rfl rfl
  case shrLoanSubsumed =>
    intros; subst_vars
    exact CurMotive.of_strip' ‹_› rfl rfl
  case box => intros; subst_vars; cur_vacuous
  case tuple => intros; subst_vars; cur_vacuous
  case bot =>
    intros; subst_vars
    exact fun _ => Or.inr ⟨_, rfl⟩
  case mutLoanDeadLeft =>
    intros; subst_vars
    exact CurMotive.of_strip' ‹_› rfl rfl
  case shrLoanDeadLeft =>
    intros; subst_vars
    exact CurMotive.of_strip' ‹_› rfl rfl
  case mutLoanRight =>
    intros; subst_vars
    exact CurMotive.of_strip' ‹_› rfl rfl
  case mutLoanSame =>
    intros; subst_vars
    exact CurMotive.of_strip' ‹_› rfl rfl
  case shrLoanRight =>
    intros; subst_vars
    exact CurMotive.of_strip' ‹_› rfl rfl
  case adt => intros; subst_vars; cur_vacuous
  case cons => intros; subst_vars; cur_vacuous
  case consAdt => intros; subst_vars; cur_vacuous
  case adtStruct => intros; subst_vars; cur_vacuous
  case fnPtr =>
    intro _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ he₀
    intros
    obtain ⟨_, _, _, rfl⟩ := Value.eq_fnPtr_of_mapOptLifetimes he₀
    cur_vacuous
  case symbolicElim => intros; subst_vars; cur_vacuous
  case symbolicSubtype => intros; subst_vars; cur_vacuous
  case ifThenElse => intros; subst_vars; cur_vacuous
  case sharedShrLoanLeft =>
    intros; subst_vars
    exact CurMotive.of_strip' ‹_› rfl rfl
  case sharedBot =>
    intros; subst_vars
    exact fun _ => Or.inr ⟨_, rfl⟩
  case sharedMutLoanRight =>
    intros; subst_vars
    exact CurMotive.of_strip' ‹_› rfl rfl
  case sharedResLoan =>
    intros; rename_i ihf
    subst_vars
    exact CurMotive.of_strip' ihf rfl rfl
  case sharedResLoanActivate =>
    intros; subst_vars
    exact CurMotive.of_strip' (fun h => Or.inl h) rfl rfl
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

namespace P19BCO

/-- BC ghost step 2 (plain, ExtSubtype-ReservedBorrow-Right): BC turns the inner borrow's
    ghost into a reserved borrow whose promise is the folded current. -/
theorem resRight_step (Δ : TyVarCtx) (Γ : ExtLftCtx) (a b : Option Lifetime)
    (ha : Γ.NotForbidden a) (hb : Γ.NotForbidden b) :
    ExtSubtype D Δ Γ ∅ .regular
      (.mutBorrow (a : Option LftVar) τ τ)
      (.resBorrow (b : Option LftVar) τ (a : Option LftVar) τ) :=
  .resBorrowRight rfl rfl ⟨hb, ha⟩

/-- The content's BC view at that node, `&a mut (S | S{bool})` (the inner current is
    unfolded in the frozen content), is **not** a plain subtype of the new ghost, in any
    context (so in particular not in `Γ ⊕ ρ`): Fit-Plain cannot absorb the step. -/
theorem not_plain_fit (Δ : TyVarCtx) (Γ : LftCtx) (Α : LftSet) (m : SubtypeMode)
    (a b : Option LftVar) :
    ¬ SubtypeM D Δ Γ Α m (.mutBorrow a τ κ) (.resBorrow b τ a τ) := by
  intro h
  rcases h.curGen (T := Value.HeadCons "S") (fun hs hc => headCons_or_bot allCtorsExist_S hs hc)
      (fun hs hb => (hs.headCons allCtorsExist_S).2 hb) ⟨κ, by simp [curOf, Value.stripLoans],
      Or.inl ⟨0, [], [.lit .bool], by simp [κ, Value.stripLoans]⟩⟩ with
    ⟨c, hcur, hhead⟩ | ⟨_, hb⟩
  · simp only [curOf, Value.stripLoans, Option.some.injEq] at hcur
    subst hcur
    rcases hhead with ⟨_, _, _, he⟩ | ⟨_, he⟩
    · simp [τ, Value.stripLoans] at he
    · simp [τ, Value.stripLoans] at he
  · simp [Value.stripLoans] at hb

end P19BCO

/--
info: 'BorrowCheck.BC.P19BCO.not_plain_fit' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms P19BCO.not_plain_fit


namespace P19BCO

/-- The ARB attack (dual direction): the content's activated reserved borrow, Fit-Plain in
    P1, has BC view `&α res (S | β, τ_f)` with the folded promise `S`; after BC's
    ReservedBorrow-Activate and an unfold of the ghost current (Adt-Struct at a fresh `b`),
    the ghost is `&β mut (τ_f | S{bool})`. No plain derivation relates the two. -/
theorem not_plain_fit_arb (Δ : TyVarCtx) (Γ : LftCtx) (Α : LftSet) (m : SubtypeMode)
    (a b : Option LftVar) (f : Value) :
    ¬ SubtypeM D Δ Γ Α m (.resBorrow a τ b f) (.mutBorrow b f κ) := by
  intro h
  rcases h.curGen (T := Value.HeadAdt "S") (fun hs hc => by
        rcases hc with hc | hc
        · exact (hs.headAdt allCtorsExist_S).1 hc
        · exact Or.inr ((hs.headAdt allCtorsExist_S).2 hc))
      (fun hs hb => (hs.headAdt allCtorsExist_S).2 hb)
      ⟨τ, by simp [curOf, Value.stripLoans], Or.inl ⟨[], [], by simp [τ, Value.stripLoans]⟩⟩ with
    ⟨c, hcur, hhead⟩ | ⟨_, hb⟩
  · simp only [curOf, Value.stripLoans, Option.some.injEq] at hcur
    subst hcur
    rcases hhead with ⟨_, _, he⟩ | ⟨_, he⟩
    · simp [κ, Value.stripLoans] at he
    · simp [κ, Value.stripLoans] at he
  · simp [Value.stripLoans] at hb

end P19BCO

/--
info: 'BorrowCheck.BC.P19BCO.not_plain_fit_arb' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms P19BCO.not_plain_fit_arb


namespace P19BCO

/-- The CRB attack: a cyclic reserved borrow in a CMB content (Fit-Plain in P1) has BC view
    `&β mut (τ_f | latest(τ_p, τ_s))`, a stored *type* as current. BC's ghost may unfold that
    current (ExtSubtype-MutableBorrow, current unsealed; Adt-Struct at a fresh `b`). -/
theorem not_plain_fit_crb (Δ : TyVarCtx) (Γ : LftCtx) (Α : LftSet) (m : SubtypeMode)
    (b : Option LftVar) (f : Value) :
    ¬ SubtypeM D Δ Γ Α m (.mutBorrow b f τ) (.mutBorrow b f κ) := by
  intro h
  rcases h.curGen (T := Value.HeadAdt "S") (fun hs hc => by
        rcases hc with hc | hc
        · exact (hs.headAdt allCtorsExist_S).1 hc
        · exact Or.inr ((hs.headAdt allCtorsExist_S).2 hc))
      (fun hs hb => (hs.headAdt allCtorsExist_S).2 hb)
      ⟨τ, by simp [curOf, Value.stripLoans], Or.inl ⟨[], [], by simp [τ, Value.stripLoans]⟩⟩ with
    ⟨c, hcur, hhead⟩ | ⟨_, hb⟩
  · simp only [curOf, Value.stripLoans, Option.some.injEq] at hcur
    subst hcur
    rcases hhead with ⟨_, _, he⟩ | ⟨_, he⟩
    · simp [κ, Value.stripLoans] at he
    · simp [κ, Value.stripLoans] at he
  · simp [Value.stripLoans] at hb

end P19BCO

end BorrowCheck.BC

end
