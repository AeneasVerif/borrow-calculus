import BorrowCheck.BC.Proofs.ExtSubtypingErase
import BorrowCheck.BC.Proofs.SubtypingBase
import BorrowCheck.BC.Reorganization
import BorrowCheck.BC.Endable

/-! Scratch validation of #19 (never imported, never committed).
Part 1: head-shape motives of plain BC subtyping. `HeadCons`/`SubtypeM.headCons` are copied
verbatim from `borrow-check4-vre/lean/BorrowCheck/BC/Proofs/ExtSubtypingCut.lean`
(fact F4); `HeadAdt`/`SubtypeM.headAdt` are new (the folded side of F4). -/

namespace BorrowCheck.BC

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


/-! ### The folded side of F4 (new) -/

/-- Below its loan wrappers, `v` is a folded `T`. -/
def Value.HeadAdt (T : String) (v : Value) : Prop :=
  ∃ αs τs, v.stripLoans = .adt T αs τs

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

local macro "adt_vacuous" : tactic =>
  `(tactic| exact HeadAdtMotive.of_left
    (by simp [Value.HeadAdt, Value.stripLoans]) (by simp [Value.HeadBot, Value.stripLoans]))

/-- **F4, folded side.** Plain subtyping does not unfold a type all of whose constructors
    bind existential lifetimes: below loan wrappers, a folded `T` is only related to a
    folded `T` or to `⊥`. -/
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
  case literalValue => intros; subst_vars; adt_vacuous
  case mutBorrow => intros; subst_vars; adt_vacuous
  case shrBorrow => intros; subst_vars; adt_vacuous
  case mutLoan =>
    intros; subst_vars
    exact HeadAdtMotive.of_strip' ‹_› rfl rfl
  case shrLoan =>
    intros; subst_vars
    exact HeadAdtMotive.of_strip' ‹_› rfl rfl
  case resBorrow => intros; subst_vars; adt_vacuous
  case resBorrowActivate => intros; subst_vars; adt_vacuous
  case resBorrowRight => intros; subst_vars; adt_vacuous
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
  case box => intros; subst_vars; adt_vacuous
  case tuple => intros; subst_vars; adt_vacuous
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
    intros; subst_vars
    refine ⟨fun ⟨_, _, he⟩ => ?_, fun ⟨_, he⟩ => ?_⟩
    · simp only [Value.stripLoans, Value.adt.injEq] at he
      obtain ⟨rfl, -⟩ := he
      exact Or.inl ⟨_, _, rfl⟩
    · simp [Value.stripLoans] at he
  case cons => intros; subst_vars; adt_vacuous
  case consAdt => intros; subst_vars; adt_vacuous
  case adtStruct =>
    intros; subst_vars
    rename_i hT_d _ hn hex _ _ _ _ _
    refine HeadAdtMotive.of_left (fun ⟨_, _, he⟩ => ?_) (fun ⟨_, he⟩ => ?_)
    · simp only [Value.stripLoans, Value.adt.injEq] at he
      obtain ⟨rfl, -⟩ := he
      exact hT _ hT_d 0 (by omega) hex
    · simp [Value.stripLoans] at he
  case fnPtr =>
    intro _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ he₀
    intros
    obtain ⟨_, _, _, rfl⟩ := Value.eq_fnPtr_of_mapOptLifetimes he₀
    adt_vacuous
  case symbolicElim => intros; subst_vars; adt_vacuous
  case symbolicSubtype => intros; subst_vars; adt_vacuous
  case ifThenElse => intros; subst_vars; adt_vacuous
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

/-! ### F11 core: a promise slot that accepts both fold states is a bottom -/

/-- `⊥` (below loans) is only a plain subtype of `⊥` (below loans), in any context. -/
theorem SubtypeM.headBot_up {D : DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx} {Α : LftSet}
    {m : SubtypeMode} {v w : Value} {T : String} (hT : D.AllCtorsExist T)
    (h : SubtypeM D Δ Γ Α m v w) (hv : v.HeadBot) : w.HeadBot :=
  (h.headCons hT).2 hv

/-- **F11 core.** Let `C` be a common plain supertype (in any two contexts) of an
    unfolded `T.C_n{…}` and of a folded `T⟨…⟩`, where every constructor of `T` binds
    existential lifetimes. Then `C` is a bottom below its loan wrappers. -/
theorem commonSuper_headBot {D : DeclCtx} {Δ₁ Δ₂ : TyVarCtx} {Γ₁ Γ₂ : LftCtx}
    {Α₁ Α₂ : LftSet} {m₁ m₂ : SubtypeMode} {T : String} {n : Nat}
    {τs υs : List Value} {αs : List (Option LftVar)} {τs' : List Value} {C : Value}
    (hT : D.AllCtorsExist T)
    (hcons : SubtypeM D Δ₁ Γ₁ Α₁ m₁ (.cons T n τs υs) C)
    (hadt : SubtypeM D Δ₂ Γ₂ Α₂ m₂ (.adt T αs τs') C) : C.HeadBot := by
  rcases (hcons.headCons hT).1 ⟨n, τs, υs, rfl⟩ with ⟨_, _, _, hc⟩ | hb
  · rcases (hadt.headAdt hT).1 ⟨αs, τs', rfl⟩ with ⟨_, _, ha⟩ | hb
    · rw [hc] at ha; cases ha
    · exact hb
  · exact hb

/-- **F11.** With such a `C` as the current of the matching slot of the promise, the
    self-loan's slot is not endable once the inner lifetime is dead: endability of
    `&a mut (P | C)` at a dead `a` asks `C ≤ P`, and `P` lies (contravariantly, through
    the promise chain) below the inner borrow's own promise `τ'_p`, which is a folded or
    unfolded `T`, not a bottom. All subtypings are plain, in arbitrary contexts. -/
theorem f11 {D : DeclCtx} {Δ₁ Δ₂ Δ₃ Δ₄ : TyVarCtx} {Γ₁ Γ₂ Γ₃ Γ₄ : LftCtx}
    {Α₁ Α₂ Α₃ Α₄ : LftSet} {m₁ m₂ m₃ m₄ : SubtypeMode} {T : String} {n : Nat}
    {τs υs : List Value} {αs : List (Option LftVar)} {τs' : List Value} {C P τ'_p : Value}
    (hT : D.AllCtorsExist T)
    (hcons : SubtypeM D Δ₁ Γ₁ Α₁ m₁ (.cons T n τs υs) C)
    (hadt : SubtypeM D Δ₂ Γ₂ Α₂ m₂ (.adt T αs τs') C)
    (hgive : SubtypeM D Δ₃ Γ₃ Α₃ m₃ C P)
    (hprom : SubtypeM D Δ₄ Γ₄ Α₄ m₄ P τ'_p)
    (hτ : τ'_p.HeadCons T ∨ τ'_p.HeadAdt T) : False := by
  have hb := hprom.headBot_up hT (hgive.headBot_up hT (commonSuper_headBot hT hcons hadt))
  obtain ⟨_, hb⟩ := hb
  rcases hτ with ⟨_, _, _, h⟩ | ⟨_, _, h⟩ <;> rw [h] at hb <;> cases hb

/-! ## Concrete G5 / R2 objects -/

namespace P19Val

def u32 : Value := .lit (.int .u32)

/-- `struct S := ∃'x. S { f : &'x u32 }`. -/
def S_d : TypeDecl where
  name := "S"
  lifetimes := []
  typeVars := []
  constructors :=
    [{ name := none, «exists» := [⟨"x"⟩],
       fields := [{ name := none, type := .shrBorrow (some (.free ⟨"x"⟩)) u32 }] }]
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

/-- The folded `S`. -/
def Sf : Value := .adt "S" [] []
/-- The unfolded `S{&μ u32}`. -/
def Su (μ : Option Lifetime) : Value := .cons "S" 0 [] [.shrBorrow (LftVar.ofOpt μ) u32]

def a : Lifetime := ⟨"a"⟩   -- α', the inner borrow's lifetime
def g : Lifetime := ⟨"g"⟩   -- γ, revealed by BC, later hidden again

theorem fieldTypes_S (γ : Lifetime) :
    S_d.fieldTypes 0 [] [] ([γ].map some) = [.shrBorrow (some (.free γ)) u32] := by
  simp [TypeDecl.fieldTypes, TypeDecl.ctor, S_d, Constructor.types, Value.substDecl,
    TypeDecl.substLftVar, TypeDecl.lftArg, TypeDecl.ctorBinders, TypeDecl.ctorExists, u32]

/-- The promise slot of `l` for the inner borrow `r` needed by G5 (and R2): `&a mut (S | ⊥S)`. -/
def P1 : Value := .mutBorrow (some (.free a)) Sf (.bot Sf)

/-- `l`'s ghost before / after BC re-folds the inner current (only the `r` slot shown). -/
def ghostUnf : Value := .mutBorrow none P1 (.mutBorrow (some (.free a)) Sf (Su (some g)))
def ghostFold : Value := .mutBorrow none P1 (.mutBorrow (some (.free a)) Sf Sf)

/-! ### (E1) BC can re-fold the ghost current of a dead borrow `&∅ mut`

ExtSubtype-MutableBorrow at `α = β = ∅` (Lft-Refl, `∅` never forbidden), promise sealed and
reflexive, current unsealed: ExtSubtype-MutableBorrow on the inner borrow, then
ExtSubtype-Cons-Adt at the hidden `g`. -/
theorem refold (Δ : TyVarCtx) (Γ : LftCtx) :
    ExtSubtype D Δ ⟨Γ, {g}, ∅, ∅⟩ ∅ .regular ghostUnf ghostFold := by
  have hag : a ≠ g := by decide
  refine .mutBorrow (α := none) (β := none) rfl rfl (.refl rfl)
    ⟨(by intro x h; cases h), (by intro x h; cases h)⟩
    (.refl rfl rfl (by
      simp [ExtLftCtx.NoForbidden, ExtLftCtx.seal, ExtLftCtx.forbidden, ExtLftCtx.exists, P1, Sf,
        Value.lifetimes, LftVar.freeLifetimes, LftVar.toFree?]; decide)) ?_
  refine .mutBorrow (α := some a) (β := some a) rfl rfl (.refl rfl)
    ⟨(by intro x h; cases h; simp [ExtLftCtx.forbidden, ExtLftCtx.exists, hag]),
     (by intro x h; cases h; simp [ExtLftCtx.forbidden, ExtLftCtx.exists, hag])⟩
    (.refl rfl rfl (by simp [ExtLftCtx.NoForbidden, Sf, Value.lifetimes])) ?_
  refine .consAdt (T_d := S_d) (n := 0) (αs' := []) (τs := []) (τs' := [])
    (υs := [.shrBorrow (some (.free g)) u32]) (τf := [.shrBorrow (some (.free g)) u32])
    (γs := [g]) (Γs := [⟨Γ, ∅, ∅, ∅⟩]) rfl rfl hasTypeDecl_S rfl rfl
    (fun _ hj => by simp at hj) (by simp [S_d]) rfl (by simp) (by simp)
    (fun _ hi => by simp at hi) (fun _ hj => by simp at hj) (fieldTypes_S g) rfl ?_ rfl ?_
  · refine ⟨fun k => ?_, ?_, ?_, ?_, ?_⟩
    · match k with
      | ⟨0, _⟩ => rfl
    · simp [ExtLftCtx.withHide]
    · simp [ExtLftCtx.withHide]
    · intro k j hkj
      match k, j with
      | ⟨0, _⟩, ⟨0, _⟩ => exact absurd rfl hkj
    · intro k
      match k with
      | ⟨0, _⟩ => simp [ExtLftCtx.withHide, ExtLftCtx.exists]
  · intro k hk _
    match k, hk with
    | 0, _ => exact .refl rfl rfl (by simp [ExtLftCtx.NoForbidden, ExtLftCtx.forbidden,
        ExtLftCtx.exists])

/-- (E1') The converse BC ghost step of scenario R: unfold the ghost current of the dead
    borrow, revealing `g` (ExtSubtype-Adt-Struct at `g ∈ reveal`). -/
theorem reveal_unfold (Δ : TyVarCtx) (Γ : LftCtx) :
    ExtSubtype D Δ ⟨Γ, ∅, {g}, ∅⟩ ∅ .regular ghostFold ghostUnf := by
  have hag : a ≠ g := by decide
  refine .mutBorrow (α := none) (β := none) rfl rfl (.refl rfl)
    ⟨(by intro x h; cases h), (by intro x h; cases h)⟩
    (.refl rfl rfl (by
      simp [ExtLftCtx.NoForbidden, ExtLftCtx.seal, ExtLftCtx.forbidden, ExtLftCtx.exists, P1, Sf,
        Value.lifetimes, LftVar.freeLifetimes, LftVar.toFree?]; decide)) ?_
  refine .mutBorrow (α := some a) (β := some a) rfl rfl (.refl rfl)
    ⟨(by intro x h; cases h; simp [ExtLftCtx.forbidden, ExtLftCtx.exists, hag]),
     (by intro x h; cases h; simp [ExtLftCtx.forbidden, ExtLftCtx.exists, hag])⟩
    (.refl rfl rfl (by simp [ExtLftCtx.NoForbidden, Sf, Value.lifetimes])) ?_
  refine .adtStruct (T_d := S_d) (αs := []) (τs := []) (τs' := [])
    (υs := [.shrBorrow (some (.free g)) u32]) (τf := [.shrBorrow (some (.free g)) u32])
    (γs := [g]) (Γs := [⟨Γ, ∅, ∅, ∅⟩]) rfl rfl hasTypeDecl_S rfl rfl rfl
    (fun _ hj => by simp at hj) (by simp [S_d, TypeDecl.ctorExists, TypeDecl.ctor]) (by simp)
    (by simp) (fun _ hi => by simp at hi) (fun _ hj => by simp at hj) (fieldTypes_S g) rfl ?_ rfl ?_
  · refine ⟨fun k => ?_, ?_, ?_, ?_, ?_⟩
    · match k with
      | ⟨0, _⟩ => rfl
    · simp [ExtLftCtx.withReveal]
    · simp [ExtLftCtx.withReveal]
    · intro k j hkj
      match k, j with
      | ⟨0, _⟩, ⟨0, _⟩ => exact absurd rfl hkj
    · intro k
      match k with
      | ⟨0, _⟩ => simp [ExtLftCtx.withReveal, ExtLftCtx.exists]
  · intro k hk _
    match k, hk with
    | 0, _ => exact .refl rfl rfl (by simp [ExtLftCtx.NoForbidden, ExtLftCtx.forbidden,
        ExtLftCtx.exists])

/-! ### (E3) F11 at G5's promise: `P1` is not endable once `a` is dead -/

theorem P1_not_endable (Δ : TyVarCtx) (Γ : LftCtx) (hdead : LftDead Γ (some a)) :
    ¬ P1.Endable D Δ Γ := by
  intro h
  cases h with
  | @mutBorrow v α τ_p τ_c he hgive _ =>
      cases α with
      | none => simp [P1] at he
      | some x =>
          simp [P1] at he
          obtain ⟨rfl, rfl, rfl⟩ := he
          obtain ⟨_, hb⟩ := (hgive hdead).headBot_up allCtorsExist_S ⟨Sf, rfl⟩
          simp [Sf, Value.stripLoans] at hb
  | _ => simp_all [P1]

/-! ### (E4) G5-1's original promise slot `S{&∅ u32}` cannot take back the re-folded ghost -/

theorem not_fold_to_unfolded (Δ : TyVarCtx) (Γ : LftCtx) (Α : LftSet) :
    ¬ Subtype D Δ Γ Α Sf (Su none) := by
  intro h
  rcases (h.headAdt allCtorsExist_S).1 ⟨[], [], rfl⟩ with ⟨_, _, he⟩ | ⟨_, he⟩ <;>
    simp [Su, Value.stripLoans] at he

/-! ### (E2) The whole BC step Reorg-Subtype-Exists at a named binding holding the ghost

`Γ = {live = {a, g}}`; BC hides `Α = {g}`, reveals nothing. All premises, including
`all_valid` after hiding (`&∅ mut` has `LftLiveOpt ∅ = True`), hold. -/

def Γ0 : LftCtx where
  live := {a, g}
  frozen := ∅
  constraints := ∅
  frozenLive := by simp
  liveValid := by simp

theorem envStep (Δ : TyVarCtx) (Γc : LftCtx) :
    ExtEnvSubtype D Δ ⟨Γc, {g}, ∅, ∅⟩ ⟨[("l", ghostUnf)]⟩ ⟨[("l", ghostFold)]⟩ := by
  simp only [ExtEnvSubtype]
  refine ⟨trivial, ⟨Γc, {g}, ∅, ∅⟩, ⟨Γc, ∅, ∅, {g}⟩, ?_, refold Δ Γc, trivial⟩
  refine ⟨fun k => ?_, ?_, ?_, ?_, ?_⟩
  · match k with
    | ⟨0, _⟩ => rfl
    | ⟨1, _⟩ => rfl
  · intro x hx
    simp only [Finset.mem_biUnion, Finset.mem_univ, true_and] at hx
    obtain ⟨k, hk⟩ := hx
    match k with
    | ⟨0, _⟩ => exact hk
    | ⟨1, _⟩ => simp at hk
  · intro x hx
    simp only [Finset.mem_biUnion, Finset.mem_univ, true_and] at hx
    obtain ⟨k, hk⟩ := hx
    match k with
    | ⟨0, _⟩ => simp at hk
    | ⟨1, _⟩ => simp at hk
  · intro k j hkj
    match k, j with
    | ⟨0, _⟩, ⟨0, _⟩ => exact absurd rfl hkj
    | ⟨0, _⟩, ⟨1, _⟩ => simp [ExtLftCtx.exists]
    | ⟨1, _⟩, ⟨0, _⟩ => simp [ExtLftCtx.exists]
    | ⟨1, _⟩, ⟨1, _⟩ => exact absurd rfl hkj
  · intro k
    match k with
    | ⟨0, _⟩ => simp [ExtLftCtx.exists]
    | ⟨1, _⟩ => simp [ExtLftCtx.exists]

theorem refold_reorg (Δ : TyVarCtx) :
    ∃ Γ', DirectReorg D Δ Γ0 ⟨[("l", ghostUnf)]⟩ Γ' ⟨[("l", ghostFold)]⟩ ∧ g ∉ Γ'.live := by
  refine ⟨_, .subtypeExists (Α := {g}) (Β := ∅) (C := ∅)
    (by simp [Γ0]) (by simp [Γ0]) (by simp [Γ0]) (by simp) (by simp) rfl ?_ rfl ?_ rfl, ?_⟩
  · exact envStep Δ _
  · intro p hp
    simp only [List.mem_singleton] at hp
    subst hp
    refine .mutBorrow (α := none) rfl trivial ?_ ?_
    · exact .mutBorrow (α := some a) rfl (by simp [LftLive, Γ0, LftLiveOpt]; decide) (.adt (αs := []) rfl (by simp) (by simp))
        (.bot rfl)
    · exact .mutBorrow (α := some a) rfl (by simp [LftLive, Γ0, LftLiveOpt]; decide) (.adt (αs := []) rfl (by simp) (by simp))
        (.adt (αs := []) rfl (by simp) (by simp))
  · simp [Γ0]

/-! ### (E5) The promise slot `P1` is exactly what G5 needs, and it poisons the self-loan

Positive: BC's checks at the cycle formation (`S{&g u32} ≤ ⊥S`) and at the inner death
(`S ≤ ⊥S`) pass with the current `⊥S` (Subtype-Bot). Negative: once `a` is dead, any
value whose loan/box/tuple skeleton reaches `P1` — in particular the self-loan
`mut_loan ∅ τ_p` stored in `l`'s ghost, whose type is `l`'s promise — is not endable, and a
generic container `T⟨X⟩` folding it (`X := P1`, forget clause mandatory) is not either. -/

theorem compat_S_Su (μ : Option Lifetime) : Compat D Sf (Su μ) := by
  refine .symm (.consAdt (T_d := S_d) (n := 0) (αs' := []) (τs := []) (τs' := [])
    (τf := [.shrBorrow none u32]) rfl rfl hasTypeDecl_S rfl rfl (fun _ hj => by simp at hj)
    (by simp [S_d]) ?_ rfl ?_)
  · simp [TypeDecl.fieldTypes, TypeDecl.ctor, S_d, Constructor.types, Value.substDecl,
      TypeDecl.substLftVar, TypeDecl.lftArg, TypeDecl.ctorBinders, TypeDecl.ctorExists,
      TypeDecl.emptyExistsArgs, u32, LftVar.ofOpt]
  · intro k hk
    match k, hk with
    | 0, _ => exact .shrBorrow (α := μ) (β := none) (by cases μ <;> rfl) rfl (.refl rfl)

theorem forget_Su (Δ : TyVarCtx) (Γ : LftCtx) (μ : Option Lifetime) :
    Forgettable D Δ Γ ∅ false (Su μ) :=
  .cons (T_d := S_d) rfl hasTypeDecl_S rfl (by simp [S_d]) (by simp [S_d, TypeDecl.ctor])
    (fun k hk => by
      match k, hk with
      | 0, _ => exact .shrBorrow (β := μ) (by cases μ <;> rfl))

theorem forget_Sf (Δ : TyVarCtx) (Γ : LftCtx) : Forgettable D Δ Γ ∅ false Sf :=
  .adt (αs := []) rfl hasTypeDecl_S rfl rfl ⟨S_d, hasTypeDecl_S, by simp [S_d]⟩
    (fun _ hj => by simp at hj)

/-- Formation: the unfolded ghost current fits under `⊥S`. -/
theorem formation_ok (Δ : TyVarCtx) (Γ : LftCtx) : Subtype D Δ Γ ∅ (Su (some g)) (.bot Sf) :=
  .bot rfl rfl (forget_Su Δ Γ _) (compat_S_Su _) (by simp)

/-- Death of `a`: the re-folded ghost current fits under `⊥S`. -/
theorem death_ok (Δ : TyVarCtx) (Γ : LftCtx) : Subtype D Δ Γ ∅ Sf (.bot Sf) :=
  .bot rfl rfl (forget_Sf Δ Γ) (.refl rfl) (by simp)

/-- `l`'s promise with the `r` slot `P1` and a slot for the self-loan's box (`⊥` here; any
    choice works for the negative statement). -/
def τp : Value := .tuple [.bot (.box u32), P1]
/-- `l`'s ghost after the cycle formed: the box holding `l`'s own (dead) loan, and `r`. -/
def ghostFull : Value :=
  .mutBorrow none τp (.tuple [.box (.mutLoan none τp), .mutBorrow (some (.free a)) Sf Sf])

/-- BC's endability check of `l`'s ghost at the death of `a` fails (through the self-loan). -/
theorem ghostFull_not_endable (Δ : TyVarCtx) (Γ : LftCtx) (hdead : LftDead Γ (some a)) :
    ¬ ghostFull.Endable D Δ Γ := by
  intro h
  cases h with
  | mutBorrow he _ hcur =>
      simp only [ghostFull, Value.mutBorrow.injEq] at he
      obtain ⟨-, -, rfl⟩ := he
      cases hcur with
      | tuple he hall =>
          simp only [Value.tuple.injEq] at he
          subst he
          have h0 := hall 0 (by simp)
          simp only [List.getElem_cons_zero] at h0
          cases h0 with
          | box he hb =>
              simp only [Value.box.injEq] at he
              subst he
              cases hb with
              | mutLoan he hl =>
                  simp only [Value.mutLoan.injEq] at he
                  obtain ⟨-, rfl⟩ := he
                  cases hl with
                  | tuple he hall' =>
                      simp only [τp, Value.tuple.injEq] at he
                      subst he
                      exact P1_not_endable Δ Γ hdead (by simpa using hall' 1 (by simp))
                  | _ => simp_all [τp]
              | _ => simp_all
          | _ => simp_all
      | _ => simp_all
  | _ => simp_all [ghostFull]

/-- A generic recursive container `struct T⟨X⟩ { slot : Box⟨T⟨X⟩⟩, r : X }` whose
    (mandatory, `WfForgettable`) forget clause selects `X`: folding the self-loan's type
    into `T⟨P1⟩` keeps `P1` visible to endability. -/
def T_d : TypeDecl where
  name := "T"
  lifetimes := []
  typeVars := [⟨"X", .covariant⟩]
  constructors :=
    [{ name := none, «exists» := [],
       fields := [{ name := none, type := .box (.adt "T" [] [.var "X"]) },
                  { name := none, type := .var "X" }] }]
  move := none
  copy := none
  forget := [true]
  call := [false]
  lifetimeConstraints := ∅

def D2 : DeclCtx := ⟨[S_d, T_d], []⟩

theorem allCtorsExist_S2 : D2.AllCtorsExist "S" := by
  intro T_d' hT_d n hn
  simp only [DeclCtx.HasTypeDecl, D2, S_d, List.find?_cons, decide_true,
    Option.some.injEq] at hT_d
  subst hT_d
  simp only [List.length_cons, List.length_nil] at hn
  obtain rfl : n = 0 := by omega
  simp [TypeDecl.ctorExists, TypeDecl.ctor]

theorem P1_not_endable2 (Δ : TyVarCtx) (Γ : LftCtx) (hdead : LftDead Γ (some a)) :
    ¬ P1.Endable D2 Δ Γ := by
  intro h
  cases h with
  | @mutBorrow v α τ_p τ_c he hgive _ =>
      cases α with
      | none => simp [P1] at he
      | some x =>
          simp [P1] at he
          obtain ⟨rfl, rfl, rfl⟩ := he
          obtain ⟨_, hb⟩ := (hgive hdead).headBot_up allCtorsExist_S2 ⟨Sf, rfl⟩
          simp [Sf, Value.stripLoans] at hb
  | _ => simp_all [P1]

theorem T_P1_not_endable (Δ : TyVarCtx) (Γ : LftCtx) (hdead : LftDead Γ (some a)) :
    ¬ (Value.adt "T" [] [P1]).Endable D2 Δ Γ := by
  intro h
  cases h with
  | @adtPending v T T_d' αs τs he _ hpend _ =>
      simp only [Value.adt.injEq] at he
      obtain ⟨-, hα, -⟩ := he
      have : αs = [] := by simpa using hα.symm
      subst this
      obtain ⟨i, hi, -⟩ := hpend
      simp at hi
  | @adt v T T_d' αs τs he hd _ hsel =>
      simp only [Value.adt.injEq] at he
      obtain ⟨rfl, -, rfl⟩ := he
      have hT : T_d' = T_d := by
        have : T_d.name = "T" := rfl
        simp only [DeclCtx.HasTypeDecl, D2, S_d, List.find?_cons, this] at hd
        simpa using hd.symm
      subst hT
      exact P1_not_endable2 Δ Γ hdead (by simpa using hsel 0 (by simp) (by simp [T_d]))
  | _ => simp_all

end P19Val
end BorrowCheck.BC

open BorrowCheck.BC in
#print axioms SubtypeM.headAdt
open BorrowCheck.BC in
#print axioms f11
open BorrowCheck.BC.P19Val in
#print axioms refold_reorg
open BorrowCheck.BC.P19Val in
#print axioms ghostFull_not_endable
open BorrowCheck.BC.P19Val in
#print axioms T_P1_not_endable
open BorrowCheck.BC.P19Val in
#print axioms formation_ok
open BorrowCheck.BC.P19Val in
#print axioms not_fold_to_unfolded

open BorrowCheck.BC.P19Val in
#print axioms reveal_unfold
