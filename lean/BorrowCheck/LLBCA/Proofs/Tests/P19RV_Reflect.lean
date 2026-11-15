import BorrowCheck.BC.Proofs.ExtSubtypingErase
import BorrowCheck.BC.Proofs.SubtypingBase
import BorrowCheck.BC.Reorganization
import BorrowCheck.BC.Endable

/-! Scratch (P19 refuter of the validation; never imported, never committed).

Part A: a *poison* is closed under plain (regular-mode) supertypes and is never forgettable.
  A poison is, below loan wrappers, `&α mut (P | C)` (or `resBorrow α C β P`) with `C` a
  bottom and `P` not a bottom. This generalises F11: a slot of the self-loan that BC
  had to make `&a mut (P | ⊥)` can never be removed (forgotten, raised, converted into a
  reserved borrow and back, …) and blocks the death of `a`.

Part B: "extended subtyping reflects endable sources" is false in general.
  `R⟨'l, X⟩ := ∃'y. R { f0 : &'l u32, f1 : &'y u32, f2 : Box⟨X⟩ }`, `Q := &ν mut (u32 | ⊥u32)`.
  In a context where `λ` is dead and `ν` live:
  * `R⟨λ, Q⟩ ≤^∃ R{&λ u32, &β u32, Box Q}` (fresh reveal of `β`);
  * the unfolded type is endable;
  * no plain supertype of `R⟨λ, Q⟩` is endable, and `R⟨λ, Q⟩` is not forgettable. -/

namespace BorrowCheck.BC
namespace P19RV

def Value.stripLoans : Value → Value
  | .mutLoan _ τ => stripLoans τ
  | .shrLoan _ τ => stripLoans τ
  | .resLoan _ _ _ _ τ_f => stripLoans τ_f
  | τ => τ

def HeadBot (v : Value) : Prop := ∃ τ, Value.stripLoans v = .bot τ

def Poison (v : Value) : Prop :=
  (∃ α P C, Value.stripLoans v = .mutBorrow α P C ∧ HeadBot C ∧ ¬ HeadBot P) ∨
  (∃ α C β P, Value.stripLoans v = .resBorrow α C β P ∧ HeadBot C ∧ ¬ HeadBot P)

def u32 : Value := .lit (.int .u32)

/-- `R⟨'l, X⟩ := ∃'y. R { f0 : &'l u32, f1 : &'y u32, f2 : Box⟨X⟩ }`. -/
def R_d : TypeDecl where
  name := "R"
  lifetimes := [⟨⟨"l"⟩, .covariant⟩]
  typeVars := [⟨"X", .covariant⟩]
  constructors :=
    [{ name := none, «exists» := [⟨"y"⟩],
       fields := [{ name := none, type := .shrBorrow (some (.free ⟨"l"⟩)) u32 },
                  { name := none, type := .shrBorrow (some (.free ⟨"y"⟩)) u32 },
                  { name := none, type := .box (.var "X") }] }]
  move := none
  copy := none
  forget := [true]
  call := [false]
  lifetimeConstraints := ∅

def D : DeclCtx := ⟨[R_d], []⟩

theorem hasTypeDecl_R : D.HasTypeDecl "R" R_d := by
  simp [DeclCtx.HasTypeDecl, D, R_d]

theorem hasTypeDecl_R_inv {T_d : TypeDecl} (h : D.HasTypeDecl "R" T_d) : T_d = R_d := by
  simp [DeclCtx.HasTypeDecl, D, R_d] at h
  exact h.symm

/-- Below loans, a folded `R⟨l₁, Q'⟩` with `l₁` dead and `Q'` a poison. -/
def BadR (Γ : LftCtx) (v : Value) : Prop :=
  ∃ l₁ Q', Value.stripLoans v = .adt "R" [LftVar.ofOpt l₁] [Q'] ∧ LftDead Γ l₁ ∧ Poison Q'

theorem strip_ne_bot_of {v : Value} (h : ∀ τ, Value.stripLoans v ≠ .bot τ) : ¬ HeadBot v :=
  fun ⟨τ, hτ⟩ => h τ hτ

/-- The motive on subtyping. -/
def M1 (Γ : LftCtx) (m : SubtypeMode) (v₀ v₁ : Value) : Prop :=
  m = .regular →
    (HeadBot v₀ → HeadBot v₁) ∧ (Poison v₀ → Poison v₁) ∧ (BadR Γ v₀ → BadR Γ v₁)

theorem M1.of_strip {Γ : LftCtx} {m : SubtypeMode} {v₀ v₁ v₀' v₁' : Value}
    (h : M1 Γ m v₀' v₁') (h₀ : Value.stripLoans v₀ = Value.stripLoans v₀')
    (h₁ : Value.stripLoans v₁ = Value.stripLoans v₁') : M1 Γ m v₀ v₁ := by
  simp only [M1, HeadBot, Poison, BadR, h₀, h₁] at h ⊢
  exact h

theorem M1.vacuous {Γ : LftCtx} {m : SubtypeMode} {v₀ v₁ : Value}
    (hb : ¬ HeadBot v₀) (hp : ¬ Poison v₀) (hr : ¬ BadR Γ v₀) : M1 Γ m v₀ v₁ :=
  fun _ => ⟨fun h => absurd h hb, fun h => absurd h hp, fun h => absurd h hr⟩

local macro "m1_vacuous" : tactic =>
  `(tactic| exact M1.vacuous
    (by rintro ⟨_, h⟩; simp [Value.stripLoans] at h)
    (by rintro (⟨_, _, _, h, _⟩ | ⟨_, _, _, _, h, _⟩) <;> simp [Value.stripLoans] at h)
    (by rintro ⟨_, _, h, _⟩; simp [Value.stripLoans] at h))

/-- The motive on forgettability. -/
def M3 (Γ : LftCtx) (τ : Value) : Prop := ¬ Poison τ ∧ ¬ BadR Γ τ

local macro "m3_vacuous" : tactic =>
  `(tactic| exact ⟨
    (by rintro (⟨_, _, _, h, _⟩ | ⟨_, _, _, _, h, _⟩) <;> simp [Value.stripLoans] at h),
    (by rintro ⟨_, _, h, _⟩; simp [Value.stripLoans] at h)⟩)

/-- **Part A.** In regular mode, plain subtyping maps bottoms to bottoms, poisons to poisons
    and `BadR` to `BadR`. -/
theorem poison_closed {Δ : TyVarCtx} {Γ : LftCtx} {Α : LftSet} {m : SubtypeMode} {v w : Value}
    (h : SubtypeM D Δ Γ Α m v w) : M1 Γ m v w := by
  refine SubtypeM.recAll
    (motive_1 := fun Γ _ m v₀ v₁ _ => M1 Γ m v₀ v₁)
    (motive_2 := fun _ m var τ τ' _ => m = .regular → var = .covariant → Poison τ → Poison τ')
    (motive_3 := fun Γ _ _ τ _ => M3 Γ τ)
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
    exact fun _ => ⟨id, id, id⟩
  case transRule =>
    intro _ _ _ _ _ _ _ _ ih₀ ih₁ hm
    obtain ⟨a₀, b₀, c₀⟩ := ih₀ hm
    obtain ⟨a₁, b₁, c₁⟩ := ih₁ hm
    exact ⟨a₁ ∘ a₀, b₁ ∘ b₀, c₁ ∘ c₀⟩
  case literalValue => intros; subst_vars; m1_vacuous
  case mutBorrow =>
    intro _ _ _ _ _ α β τ_p τ'_p τ_c τ'_c he₀ he₁ _ _ _ ihp ihc
    subst he₀ he₁
    refine fun hm => ⟨fun ⟨_, h⟩ => by simp [Value.stripLoans] at h, ?_,
      fun ⟨_, _, h, _⟩ => by simp [Value.stripLoans] at h⟩
    rintro (⟨_, P, C, hs, hC, hP⟩ | ⟨_, _, _, _, hs, _⟩)
    · simp only [Value.stripLoans, Value.mutBorrow.injEq] at hs
      obtain ⟨rfl, rfl, rfl⟩ := hs
      exact Or.inl ⟨β, τ'_p, τ'_c, rfl, ((ihc hm).1 hC), fun h => hP ((ihp hm).1 h)⟩
    · simp [Value.stripLoans] at hs
  case shrBorrow => intros; subst_vars; m1_vacuous
  case mutLoan =>
    intros; subst_vars
    rename_i ih
    exact M1.of_strip ih rfl rfl
  case shrLoan =>
    intros; subst_vars
    rename_i ih
    exact M1.of_strip ih rfl rfl
  case resBorrow =>
    intro _ _ _ _ _ _ α' _ β' τ_p τ'_p τ_f τ'_f he₀ he₁ _ _ _ _ ihp ihf
    subst he₀ he₁
    refine fun hm => ⟨fun ⟨_, h⟩ => by simp [Value.stripLoans] at h, ?_,
      fun ⟨_, _, h, _⟩ => by simp [Value.stripLoans] at h⟩
    rintro (⟨_, _, _, hs, _⟩ | ⟨_, C, _, P, hs, hC, hP⟩)
    · simp [Value.stripLoans] at hs
    · simp only [Value.stripLoans, Value.resBorrow.injEq] at hs
      obtain ⟨rfl, rfl, rfl, rfl⟩ := hs
      exact Or.inr ⟨α', τ'_p, β', τ'_f, rfl, (ihp hm).1 hC, fun h => hP ((ihf hm).1 h)⟩
  case resBorrowActivate =>
    intro _ _ _ _ _ α β τ_p τ_f he₀ he₁ _ _
    subst he₀ he₁
    refine fun _ => ⟨fun ⟨_, h⟩ => by simp [Value.stripLoans] at h, ?_,
      fun ⟨_, _, h, _⟩ => by simp [Value.stripLoans] at h⟩
    rintro (⟨_, _, _, hs, _⟩ | ⟨_, C, _, P, hs, hC, hP⟩)
    · simp [Value.stripLoans] at hs
    · simp only [Value.stripLoans, Value.resBorrow.injEq] at hs
      obtain ⟨rfl, rfl, rfl, rfl⟩ := hs
      exact Or.inl ⟨β, τ_f, τ_p, rfl, hC, hP⟩
  case resBorrowRight =>
    intro _ _ _ _ _ α β τ_p τ_f he₀ he₁
    subst he₀ he₁
    refine fun _ => ⟨fun ⟨_, h⟩ => by simp [Value.stripLoans] at h, ?_,
      fun ⟨_, _, h, _⟩ => by simp [Value.stripLoans] at h⟩
    rintro (⟨_, P, C, hs, hC, hP⟩ | ⟨_, _, _, _, hs, _⟩)
    · simp only [Value.stripLoans, Value.mutBorrow.injEq] at hs
      obtain ⟨rfl, rfl, rfl⟩ := hs
      exact Or.inr ⟨α, τ_p, β, τ_f, rfl, hC, hP⟩
    · simp [Value.stripLoans] at hs
  case resLoan =>
    intros; subst_vars
    rename_i ihf
    exact M1.of_strip ihf rfl rfl
  case resLoanActivate =>
    intros; subst_vars
    exact M1.of_strip (v₀' := _) (v₁' := _) (fun _ => ⟨id, id, id⟩) rfl rfl
  case resLoanDeadRight =>
    intros; subst_vars
    exact M1.of_strip (v₀' := _) (v₁' := _) (fun _ => ⟨id, id, id⟩) rfl rfl
  case shrLoanSubsumed =>
    intros; subst_vars
    rename_i ih
    exact M1.of_strip ih rfl rfl
  case box => intros; subst_vars; m1_vacuous
  case tuple => intros; subst_vars; m1_vacuous
  case bot =>
    intro _ _ _ _ _ τ τ_b he₀ he₁ _ _ _ ihf
    subst he₀ he₁
    obtain ⟨hp, hr⟩ := ihf
    exact fun _ => ⟨fun _ => ⟨τ_b, rfl⟩, fun h => absurd h hp, fun h => absurd h hr⟩
  case mutLoanDeadLeft =>
    intros; subst_vars
    rename_i ih
    exact M1.of_strip ih rfl rfl
  case shrLoanDeadLeft =>
    intros; subst_vars
    rename_i ih
    exact M1.of_strip ih rfl rfl
  case mutLoanRight =>
    intro _ _ _ _ _ α τ τ' he₀ he₁ _ _ _ ih ihf hm
    subst he₀ he₁
    obtain ⟨a, b, _⟩ := ih hm
    obtain ⟨_, hr⟩ := ihf
    exact ⟨a, b, fun h => absurd h hr⟩
  case mutLoanSame =>
    intros; subst_vars
    rename_i ih
    exact M1.of_strip ih rfl rfl
  case shrLoanRight =>
    intros; subst_vars
    rename_i ih
    exact M1.of_strip ih rfl rfl
  case adt =>
    intro Γ _ m _ _ T T_d αs αs' τs τs' he₀ he₁ hT hlenα hcomp hlenτ _ ihs hm
    subst he₀ he₁
    refine ⟨fun ⟨_, h⟩ => by simp [Value.stripLoans] at h,
      fun h => ?_, fun ⟨l₁, Q', hs, hdead, hQ⟩ => ?_⟩
    · rcases h with ⟨_, _, _, h, _⟩ | ⟨_, _, _, _, h, _⟩ <;> simp [Value.stripLoans] at h
    · simp only [Value.stripLoans, Value.adt.injEq] at hs
      obtain ⟨rfl, hα, rfl⟩ := hs
      have hαs : αs = [l₁] := by
        cases αs with
        | nil => simp at hα
        | cons a t =>
            cases t with
            | nil =>
                simp only [List.map_cons, List.map_nil, List.cons.injEq, and_true] at hα
                cases a <;> cases l₁ <;> simp_all [LftVar.ofOpt]
            | cons _ _ => simp at hα
      subst hαs
      obtain rfl := hasTypeDecl_R_inv hT
      obtain ⟨l₂, rfl⟩ : ∃ x, αs' = [x] := by
        cases αs' with
        | nil => simp at hlenα
        | cons a t => cases t with
          | nil => exact ⟨a, rfl⟩
          | cons _ _ => simp at hlenα
      obtain ⟨Q'', rfl⟩ : ∃ x, τs' = [x] := by
        cases τs' with
        | nil => simp at hlenτ
        | cons a t => cases t with
          | nil => exact ⟨a, rfl⟩
          | cons _ _ => simp at hlenτ
      have hc := hcomp 0 (by simp)
      simp only [R_d, TypeDecl.lftVariance, List.getElem?_cons_zero, Option.map_some,
        Option.getD_some, LftComp, List.getElem_cons_zero] at hc
      refine ⟨l₂, Q'', rfl, LftDead.leDead hdead hc, ?_⟩
      have := ihs 0 (by simp)
      simp only [TypeDecl.adtMode, R_d, List.getElem?_cons_zero, TypeDecl.tyVarVariance,
        Option.map_some, Option.getD_some, List.getElem_cons_zero] at this
      exact this (by simp [hm]) trivial hQ
  case cons => intros; subst_vars; m1_vacuous
  case consAdt => intros; subst_vars; m1_vacuous
  case adtStruct =>
    intro _ _ _ _ _ T T_d αs _ _ _ _ he₀ he₁ hT _ _ hex
    intros
    subst he₀ he₁
    refine fun _ => ⟨fun ⟨_, h⟩ => by simp [Value.stripLoans] at h,
      fun h => ?_, fun ⟨_, _, hs, _⟩ => ?_⟩
    · rcases h with ⟨_, _, _, h, _⟩ | ⟨_, _, _, _, h, _⟩ <;> simp [Value.stripLoans] at h
    · simp only [Value.stripLoans, Value.adt.injEq] at hs
      obtain ⟨rfl, -, -⟩ := hs
      obtain rfl := hasTypeDecl_R_inv hT
      simp [R_d, TypeDecl.ctorExists, TypeDecl.ctor] at hex
  case fnPtr =>
    intro _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ he₀
    intros
    obtain ⟨_, _, _, rfl⟩ := Value.eq_fnPtr_of_mapOptLifetimes he₀
    m1_vacuous
  case symbolicElim => intros; subst_vars; m1_vacuous
  case symbolicSubtype => intros; subst_vars; m1_vacuous
  case ifThenElse => intros; subst_vars; m1_vacuous
  case sharedShrLoanLeft =>
    intro _ _ _ _ _ _ _ _ hsh
    intros
    exact fun hm => by rw [hsh] at hm; cases hm
  case sharedBot =>
    intro _ _ _ _ _ _ _ hsh
    intros
    exact fun hm => by rw [hsh] at hm; cases hm
  case sharedMutLoanRight =>
    intro _ _ _ _ _ _ _ _ hsh
    intros
    exact fun hm => by rw [hsh] at hm; cases hm
  case sharedResLoan =>
    intro _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ hsh
    intros
    exact fun hm => by rw [hsh] at hm; cases hm
  case sharedResLoanActivate =>
    intro _ _ _ _ _ _ _ _ _ _ hsh
    intros
    exact fun hm => by rw [hsh] at hm; cases hm
  case covariant =>
    intro _ _ _ _ _ ih hm _ hp
    exact (ih hm).2.1 hp
  case contravariant =>
    intro _ _ _ _ _ _ _ hv
    cases hv
  case invariant =>
    intro _ _ _ _ _ _ _ _ _ hv
    cases hv
  case fSubtype =>
    intro _ _ _ τ τ' _ _ ihs ihf
    obtain ⟨_, b, c⟩ := ihs rfl
    obtain ⟨hp, hr⟩ := ihf
    exact ⟨fun h => hp (b h), fun h => hr (c h)⟩
  case fVar => intros; subst_vars; m3_vacuous
  case fBox => intros; subst_vars; m3_vacuous
  case fTuple => intros; subst_vars; m3_vacuous
  case fLit => intros; subst_vars; m3_vacuous
  case fMutBorrow =>
    intro _ _ _ _ β τ_p τ_c he _ _ ihs _
    subst he
    refine ⟨?_, fun ⟨_, _, h, _⟩ => by simp [Value.stripLoans] at h⟩
    rintro (⟨_, P, C, hs, hC, hP⟩ | ⟨_, _, _, _, hs, _⟩)
    · simp only [Value.stripLoans, Value.mutBorrow.injEq] at hs
      obtain ⟨rfl, rfl, rfl⟩ := hs
      exact hP ((ihs rfl).1 hC)
    · simp [Value.stripLoans] at hs
  case fShrBorrow => intros; subst_vars; m3_vacuous
  case fMutLoan =>
    intro _ _ _ _ _ _ he _ _ ih
    subst he
    obtain ⟨hp, hr⟩ := ih
    exact ⟨fun h => hp (by simpa [Poison, Value.stripLoans] using h),
      fun h => hr (by simpa [BadR, Value.stripLoans] using h)⟩
  case fShrLoan =>
    intro _ _ _ _ _ _ he _ _ ih
    subst he
    obtain ⟨hp, hr⟩ := ih
    exact ⟨fun h => hp (by simpa [Poison, Value.stripLoans] using h),
      fun h => hr (by simpa [BadR, Value.stripLoans] using h)⟩
  case fResBorrow =>
    intro _ _ _ _ α β τ_p τ_f he _ ih
    subst he
    obtain ⟨hp, _⟩ := ih
    refine ⟨?_, fun ⟨_, _, h, _⟩ => by simp [Value.stripLoans] at h⟩
    rintro (⟨_, _, _, hs, _⟩ | ⟨_, C, _, P, hs, hC, hP⟩)
    · simp [Value.stripLoans] at hs
    · simp only [Value.stripLoans, Value.resBorrow.injEq] at hs
      obtain ⟨rfl, rfl, rfl, rfl⟩ := hs
      exact hp (Or.inl ⟨β, τ_f, τ_p, rfl, hC, hP⟩)
  case fResLoan =>
    intro _ _ _ _ _ _ _ _ _ he _ _ _ ih
    subst he
    obtain ⟨hp, hr⟩ := ih
    exact ⟨fun h => hp (by simpa [Poison, Value.stripLoans] using h),
      fun h => hr (by simpa [BadR, Value.stripLoans] using h)⟩
  case fAdt =>
    intro _ _ _ _ T T_d αs τs he hT _ _ _ _ ihs
    subst he
    refine ⟨fun h => ?_, fun ⟨l₁, Q', hs, _, hQ⟩ => ?_⟩
    · rcases h with ⟨_, _, _, h, _⟩ | ⟨_, _, _, _, h, _⟩ <;> simp [Value.stripLoans] at h
    · simp only [Value.stripLoans, Value.adt.injEq] at hs
      obtain ⟨rfl, -, rfl⟩ := hs
      obtain rfl := hasTypeDecl_R_inv hT
      exact (ihs 0 (by simp) (by simp [R_d])).1 (by simpa using hQ)
  case fCons => intros; subst_vars; m3_vacuous
  case fStruct =>
    intro _ _ _ _ T T_d αs _ _ he hT _ _ _ hex
    intros
    subst he
    refine ⟨fun h => ?_, fun ⟨_, _, hs, _⟩ => ?_⟩
    · rcases h with ⟨_, _, _, h, _⟩ | ⟨_, _, _, _, h, _⟩ <;> simp [Value.stripLoans] at h
    · simp only [Value.stripLoans, Value.adt.injEq] at hs
      obtain ⟨rfl, -, -⟩ := hs
      obtain rfl := hasTypeDecl_R_inv hT
      simp [R_d, TypeDecl.ctorExists, TypeDecl.ctor] at hex
  case fBot => intros; subst_vars; m3_vacuous
  case fFnPtr => intros; subst_vars; m3_vacuous
  case fSymbolic => intros; subst_vars; m3_vacuous
  case fIfThenElse => intros; subst_vars; m3_vacuous


/-- **Part A.** A forgettable type is neither a poison nor `BadR`. -/
theorem forgettable_clean {Δ : TyVarCtx} {Γ : LftCtx} {Α : LftSet} {inside : Bool} {τ : Value}
    (h : Forgettable D Δ Γ Α inside τ) : M3 Γ τ := by
  refine Forgettable.recAll
    (motive_1 := fun Γ _ m v₀ v₁ _ => M1 Γ m v₀ v₁)
    (motive_2 := fun _ m var τ τ' _ => m = .regular → var = .covariant → Poison τ → Poison τ')
    (motive_3 := fun Γ _ _ τ _ => M3 Γ τ)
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
    exact fun _ => ⟨id, id, id⟩
  case transRule =>
    intro _ _ _ _ _ _ _ _ ih₀ ih₁ hm
    obtain ⟨a₀, b₀, c₀⟩ := ih₀ hm
    obtain ⟨a₁, b₁, c₁⟩ := ih₁ hm
    exact ⟨a₁ ∘ a₀, b₁ ∘ b₀, c₁ ∘ c₀⟩
  case literalValue => intros; subst_vars; m1_vacuous
  case mutBorrow =>
    intro _ _ _ _ _ α β τ_p τ'_p τ_c τ'_c he₀ he₁ _ _ _ ihp ihc
    subst he₀ he₁
    refine fun hm => ⟨fun ⟨_, h⟩ => by simp [Value.stripLoans] at h, ?_,
      fun ⟨_, _, h, _⟩ => by simp [Value.stripLoans] at h⟩
    rintro (⟨_, P, C, hs, hC, hP⟩ | ⟨_, _, _, _, hs, _⟩)
    · simp only [Value.stripLoans, Value.mutBorrow.injEq] at hs
      obtain ⟨rfl, rfl, rfl⟩ := hs
      exact Or.inl ⟨β, τ'_p, τ'_c, rfl, ((ihc hm).1 hC), fun h => hP ((ihp hm).1 h)⟩
    · simp [Value.stripLoans] at hs
  case shrBorrow => intros; subst_vars; m1_vacuous
  case mutLoan =>
    intros; subst_vars
    rename_i ih
    exact M1.of_strip ih rfl rfl
  case shrLoan =>
    intros; subst_vars
    rename_i ih
    exact M1.of_strip ih rfl rfl
  case resBorrow =>
    intro _ _ _ _ _ _ α' _ β' τ_p τ'_p τ_f τ'_f he₀ he₁ _ _ _ _ ihp ihf
    subst he₀ he₁
    refine fun hm => ⟨fun ⟨_, h⟩ => by simp [Value.stripLoans] at h, ?_,
      fun ⟨_, _, h, _⟩ => by simp [Value.stripLoans] at h⟩
    rintro (⟨_, _, _, hs, _⟩ | ⟨_, C, _, P, hs, hC, hP⟩)
    · simp [Value.stripLoans] at hs
    · simp only [Value.stripLoans, Value.resBorrow.injEq] at hs
      obtain ⟨rfl, rfl, rfl, rfl⟩ := hs
      exact Or.inr ⟨α', τ'_p, β', τ'_f, rfl, (ihp hm).1 hC, fun h => hP ((ihf hm).1 h)⟩
  case resBorrowActivate =>
    intro _ _ _ _ _ α β τ_p τ_f he₀ he₁ _ _
    subst he₀ he₁
    refine fun _ => ⟨fun ⟨_, h⟩ => by simp [Value.stripLoans] at h, ?_,
      fun ⟨_, _, h, _⟩ => by simp [Value.stripLoans] at h⟩
    rintro (⟨_, _, _, hs, _⟩ | ⟨_, C, _, P, hs, hC, hP⟩)
    · simp [Value.stripLoans] at hs
    · simp only [Value.stripLoans, Value.resBorrow.injEq] at hs
      obtain ⟨rfl, rfl, rfl, rfl⟩ := hs
      exact Or.inl ⟨β, τ_f, τ_p, rfl, hC, hP⟩
  case resBorrowRight =>
    intro _ _ _ _ _ α β τ_p τ_f he₀ he₁
    subst he₀ he₁
    refine fun _ => ⟨fun ⟨_, h⟩ => by simp [Value.stripLoans] at h, ?_,
      fun ⟨_, _, h, _⟩ => by simp [Value.stripLoans] at h⟩
    rintro (⟨_, P, C, hs, hC, hP⟩ | ⟨_, _, _, _, hs, _⟩)
    · simp only [Value.stripLoans, Value.mutBorrow.injEq] at hs
      obtain ⟨rfl, rfl, rfl⟩ := hs
      exact Or.inr ⟨α, τ_p, β, τ_f, rfl, hC, hP⟩
    · simp [Value.stripLoans] at hs
  case resLoan =>
    intros; subst_vars
    rename_i ihf
    exact M1.of_strip ihf rfl rfl
  case resLoanActivate =>
    intros; subst_vars
    exact M1.of_strip (v₀' := _) (v₁' := _) (fun _ => ⟨id, id, id⟩) rfl rfl
  case resLoanDeadRight =>
    intros; subst_vars
    exact M1.of_strip (v₀' := _) (v₁' := _) (fun _ => ⟨id, id, id⟩) rfl rfl
  case shrLoanSubsumed =>
    intros; subst_vars
    rename_i ih
    exact M1.of_strip ih rfl rfl
  case box => intros; subst_vars; m1_vacuous
  case tuple => intros; subst_vars; m1_vacuous
  case bot =>
    intro _ _ _ _ _ τ τ_b he₀ he₁ _ _ _ ihf
    subst he₀ he₁
    obtain ⟨hp, hr⟩ := ihf
    exact fun _ => ⟨fun _ => ⟨τ_b, rfl⟩, fun h => absurd h hp, fun h => absurd h hr⟩
  case mutLoanDeadLeft =>
    intros; subst_vars
    rename_i ih
    exact M1.of_strip ih rfl rfl
  case shrLoanDeadLeft =>
    intros; subst_vars
    rename_i ih
    exact M1.of_strip ih rfl rfl
  case mutLoanRight =>
    intro _ _ _ _ _ α τ τ' he₀ he₁ _ _ _ ih ihf hm
    subst he₀ he₁
    obtain ⟨a, b, _⟩ := ih hm
    obtain ⟨_, hr⟩ := ihf
    exact ⟨a, b, fun h => absurd h hr⟩
  case mutLoanSame =>
    intros; subst_vars
    rename_i ih
    exact M1.of_strip ih rfl rfl
  case shrLoanRight =>
    intros; subst_vars
    rename_i ih
    exact M1.of_strip ih rfl rfl
  case adt =>
    intro Γ _ m _ _ T T_d αs αs' τs τs' he₀ he₁ hT hlenα hcomp hlenτ _ ihs hm
    subst he₀ he₁
    refine ⟨fun ⟨_, h⟩ => by simp [Value.stripLoans] at h,
      fun h => ?_, fun ⟨l₁, Q', hs, hdead, hQ⟩ => ?_⟩
    · rcases h with ⟨_, _, _, h, _⟩ | ⟨_, _, _, _, h, _⟩ <;> simp [Value.stripLoans] at h
    · simp only [Value.stripLoans, Value.adt.injEq] at hs
      obtain ⟨rfl, hα, rfl⟩ := hs
      have hαs : αs = [l₁] := by
        cases αs with
        | nil => simp at hα
        | cons a t =>
            cases t with
            | nil =>
                simp only [List.map_cons, List.map_nil, List.cons.injEq, and_true] at hα
                cases a <;> cases l₁ <;> simp_all [LftVar.ofOpt]
            | cons _ _ => simp at hα
      subst hαs
      obtain rfl := hasTypeDecl_R_inv hT
      obtain ⟨l₂, rfl⟩ : ∃ x, αs' = [x] := by
        cases αs' with
        | nil => simp at hlenα
        | cons a t => cases t with
          | nil => exact ⟨a, rfl⟩
          | cons _ _ => simp at hlenα
      obtain ⟨Q'', rfl⟩ : ∃ x, τs' = [x] := by
        cases τs' with
        | nil => simp at hlenτ
        | cons a t => cases t with
          | nil => exact ⟨a, rfl⟩
          | cons _ _ => simp at hlenτ
      have hc := hcomp 0 (by simp)
      simp only [R_d, TypeDecl.lftVariance, List.getElem?_cons_zero, Option.map_some,
        Option.getD_some, LftComp, List.getElem_cons_zero] at hc
      refine ⟨l₂, Q'', rfl, LftDead.leDead hdead hc, ?_⟩
      have := ihs 0 (by simp)
      simp only [TypeDecl.adtMode, R_d, List.getElem?_cons_zero, TypeDecl.tyVarVariance,
        Option.map_some, Option.getD_some, List.getElem_cons_zero] at this
      exact this (by simp [hm]) trivial hQ
  case cons => intros; subst_vars; m1_vacuous
  case consAdt => intros; subst_vars; m1_vacuous
  case adtStruct =>
    intro _ _ _ _ _ T T_d αs _ _ _ _ he₀ he₁ hT _ _ hex
    intros
    subst he₀ he₁
    refine fun _ => ⟨fun ⟨_, h⟩ => by simp [Value.stripLoans] at h,
      fun h => ?_, fun ⟨_, _, hs, _⟩ => ?_⟩
    · rcases h with ⟨_, _, _, h, _⟩ | ⟨_, _, _, _, h, _⟩ <;> simp [Value.stripLoans] at h
    · simp only [Value.stripLoans, Value.adt.injEq] at hs
      obtain ⟨rfl, -, -⟩ := hs
      obtain rfl := hasTypeDecl_R_inv hT
      simp [R_d, TypeDecl.ctorExists, TypeDecl.ctor] at hex
  case fnPtr =>
    intro _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ he₀
    intros
    obtain ⟨_, _, _, rfl⟩ := Value.eq_fnPtr_of_mapOptLifetimes he₀
    m1_vacuous
  case symbolicElim => intros; subst_vars; m1_vacuous
  case symbolicSubtype => intros; subst_vars; m1_vacuous
  case ifThenElse => intros; subst_vars; m1_vacuous
  case sharedShrLoanLeft =>
    intro _ _ _ _ _ _ _ _ hsh
    intros
    exact fun hm => by rw [hsh] at hm; cases hm
  case sharedBot =>
    intro _ _ _ _ _ _ _ hsh
    intros
    exact fun hm => by rw [hsh] at hm; cases hm
  case sharedMutLoanRight =>
    intro _ _ _ _ _ _ _ _ hsh
    intros
    exact fun hm => by rw [hsh] at hm; cases hm
  case sharedResLoan =>
    intro _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ hsh
    intros
    exact fun hm => by rw [hsh] at hm; cases hm
  case sharedResLoanActivate =>
    intro _ _ _ _ _ _ _ _ _ _ hsh
    intros
    exact fun hm => by rw [hsh] at hm; cases hm
  case covariant =>
    intro _ _ _ _ _ ih hm _ hp
    exact (ih hm).2.1 hp
  case contravariant =>
    intro _ _ _ _ _ _ _ hv
    cases hv
  case invariant =>
    intro _ _ _ _ _ _ _ _ _ hv
    cases hv
  case fSubtype =>
    intro _ _ _ τ τ' _ _ ihs ihf
    obtain ⟨_, b, c⟩ := ihs rfl
    obtain ⟨hp, hr⟩ := ihf
    exact ⟨fun h => hp (b h), fun h => hr (c h)⟩
  case fVar => intros; subst_vars; m3_vacuous
  case fBox => intros; subst_vars; m3_vacuous
  case fTuple => intros; subst_vars; m3_vacuous
  case fLit => intros; subst_vars; m3_vacuous
  case fMutBorrow =>
    intro _ _ _ _ β τ_p τ_c he _ _ ihs _
    subst he
    refine ⟨?_, fun ⟨_, _, h, _⟩ => by simp [Value.stripLoans] at h⟩
    rintro (⟨_, P, C, hs, hC, hP⟩ | ⟨_, _, _, _, hs, _⟩)
    · simp only [Value.stripLoans, Value.mutBorrow.injEq] at hs
      obtain ⟨rfl, rfl, rfl⟩ := hs
      exact hP ((ihs rfl).1 hC)
    · simp [Value.stripLoans] at hs
  case fShrBorrow => intros; subst_vars; m3_vacuous
  case fMutLoan =>
    intro _ _ _ _ _ _ he _ _ ih
    subst he
    obtain ⟨hp, hr⟩ := ih
    exact ⟨fun h => hp (by simpa [Poison, Value.stripLoans] using h),
      fun h => hr (by simpa [BadR, Value.stripLoans] using h)⟩
  case fShrLoan =>
    intro _ _ _ _ _ _ he _ _ ih
    subst he
    obtain ⟨hp, hr⟩ := ih
    exact ⟨fun h => hp (by simpa [Poison, Value.stripLoans] using h),
      fun h => hr (by simpa [BadR, Value.stripLoans] using h)⟩
  case fResBorrow =>
    intro _ _ _ _ α β τ_p τ_f he _ ih
    subst he
    obtain ⟨hp, _⟩ := ih
    refine ⟨?_, fun ⟨_, _, h, _⟩ => by simp [Value.stripLoans] at h⟩
    rintro (⟨_, _, _, hs, _⟩ | ⟨_, C, _, P, hs, hC, hP⟩)
    · simp [Value.stripLoans] at hs
    · simp only [Value.stripLoans, Value.resBorrow.injEq] at hs
      obtain ⟨rfl, rfl, rfl, rfl⟩ := hs
      exact hp (Or.inl ⟨β, τ_f, τ_p, rfl, hC, hP⟩)
  case fResLoan =>
    intro _ _ _ _ _ _ _ _ _ he _ _ _ ih
    subst he
    obtain ⟨hp, hr⟩ := ih
    exact ⟨fun h => hp (by simpa [Poison, Value.stripLoans] using h),
      fun h => hr (by simpa [BadR, Value.stripLoans] using h)⟩
  case fAdt =>
    intro _ _ _ _ T T_d αs τs he hT _ _ _ _ ihs
    subst he
    refine ⟨fun h => ?_, fun ⟨l₁, Q', hs, _, hQ⟩ => ?_⟩
    · rcases h with ⟨_, _, _, h, _⟩ | ⟨_, _, _, _, h, _⟩ <;> simp [Value.stripLoans] at h
    · simp only [Value.stripLoans, Value.adt.injEq] at hs
      obtain ⟨rfl, -, rfl⟩ := hs
      obtain rfl := hasTypeDecl_R_inv hT
      exact (ihs 0 (by simp) (by simp [R_d])).1 (by simpa using hQ)
  case fCons => intros; subst_vars; m3_vacuous
  case fStruct =>
    intro _ _ _ _ T T_d αs _ _ he hT _ _ _ hex
    intros
    subst he
    refine ⟨fun h => ?_, fun ⟨_, _, hs, _⟩ => ?_⟩
    · rcases h with ⟨_, _, _, h, _⟩ | ⟨_, _, _, _, h, _⟩ <;> simp [Value.stripLoans] at h
    · simp only [Value.stripLoans, Value.adt.injEq] at hs
      obtain ⟨rfl, -, -⟩ := hs
      obtain rfl := hasTypeDecl_R_inv hT
      simp [R_d, TypeDecl.ctorExists, TypeDecl.ctor] at hex
  case fBot => intros; subst_vars; m3_vacuous
  case fFnPtr => intros; subst_vars; m3_vacuous
  case fSymbolic => intros; subst_vars; m3_vacuous
  case fIfThenElse => intros; subst_vars; m3_vacuous



/-! ## Part B: extended subtyping does not reflect endable sources -/

def ν : Lifetime := ⟨"nu"⟩
def lam : Lifetime := ⟨"lam"⟩
def β : Lifetime := ⟨"beta"⟩

/-- `Q := &ν mut (u32 | ⊥u32)`: endable while `ν` is live, never forgettable. -/
def Q : Value := .mutBorrow (some (.free ν)) u32 (.bot u32)

/-- The folded `R⟨λ, Q⟩` (the base future type `τ_f`). -/
def RQ : Value := .adt "R" [LftVar.ofOpt (some lam)] [Q]

/-- The unfolded `R{&λ u32, &β u32, Box Q}` (BC's view after a fresh reveal of `β`). -/
def RU : Value :=
  .cons "R" 0 [Q] [.shrBorrow (some (.free lam)) u32, .shrBorrow (some (.free β)) u32, .box Q]

theorem poison_Q : Poison Q :=
  Or.inl ⟨_, _, _, rfl, ⟨u32, rfl⟩, by rintro ⟨_, h⟩; simp [u32, Value.stripLoans] at h⟩

theorem badR_RQ {Γ : LftCtx} (hdead : LftDead Γ (some lam)) : BadR Γ RQ :=
  ⟨some lam, Q, rfl, hdead, poison_Q⟩

/-- `R⟨λ, Q⟩` is not forgettable once `λ` is dead (in any `Α`, inside or not). -/
theorem RQ_not_forgettable {Δ : TyVarCtx} {Γ : LftCtx} {Α : LftSet} {inside : Bool}
    (hdead : LftDead Γ (some lam)) : ¬ Forgettable D Δ Γ Α inside RQ :=
  fun h => (forgettable_clean h).2 (badR_RQ hdead)

/-- A `BadR` type is never endable. -/
theorem endable_not_badR {Δ : TyVarCtx} {Γ : LftCtx} {v : Value}
    (h : v.Endable D Δ Γ) : ¬ BadR Γ v := by
  induction h with
  | lit he => subst he; rintro ⟨_, _, h, _⟩; simp [Value.stripLoans] at h
  | var he => subst he; rintro ⟨_, _, h, _⟩; simp [Value.stripLoans] at h
  | tuple he _ _ => subst he; rintro ⟨_, _, h, _⟩; simp [Value.stripLoans] at h
  | mutBorrow he _ _ _ => subst he; rintro ⟨_, _, h, _⟩; simp [Value.stripLoans] at h
  | shrBorrow he => subst he; rintro ⟨_, _, h, _⟩; simp [Value.stripLoans] at h
  | mutLoan he _ ih =>
      subst he
      exact fun hb => ih (by simpa [BadR, Value.stripLoans] using hb)
  | shrLoan he _ ih =>
      subst he
      exact fun hb => ih (by simpa [BadR, Value.stripLoans] using hb)
  | resBorrow he _ _ _ => subst he; rintro ⟨_, _, h, _⟩; simp [Value.stripLoans] at h
  | resLoan he _ _ _ _ ihf =>
      subst he
      exact fun hb => ihf (by simpa [BadR, Value.stripLoans] using hb)
  | box he _ _ => subst he; rintro ⟨_, _, h, _⟩; simp [Value.stripLoans] at h
  | bot he => subst he; rintro ⟨_, _, h, _⟩; simp [Value.stripLoans] at h
  | fnPtr he => subst he; rintro ⟨_, _, h, _⟩; simp [Value.stripLoans] at h
  | adtPending he _ _ hf =>
      subst he
      exact (forgettable_clean hf).2
  | @adt v T T_d αs τs he _ hnp _ _ =>
      subst he
      rintro ⟨l₁, _, hs, hdead, _⟩
      simp only [Value.stripLoans, Value.adt.injEq] at hs
      obtain ⟨rfl, hα, -⟩ := hs
      apply hnp
      have hαs : αs = [l₁] := by
        cases αs with
        | nil => simp at hα
        | cons a t =>
            cases t with
            | nil =>
                simp only [List.map_cons, List.map_nil, List.cons.injEq, and_true] at hα
                cases a <;> cases l₁ <;> simp_all [LftVar.ofOpt]
            | cons _ _ => simp at hα
      subst hαs
      exact ⟨0, by simp, by simpa using hdead⟩
  | cons he _ _ => subst he; rintro ⟨_, _, h, _⟩; simp [Value.stripLoans] at h
  | symbolic he => subst he; rintro ⟨_, _, h, _⟩; simp [Value.stripLoans] at h
  | ifThenElse he _ _ _ _ => subst he; rintro ⟨_, _, h, _⟩; simp [Value.stripLoans] at h

/-- **B1.** No plain supertype of `R⟨λ, Q⟩` (in any `Α`) is endable once `λ` is dead. With
    `RQ_not_forgettable`, the first two disjuncts of `BCValueEndableSource(R⟨λ, Q⟩)` fail. -/
theorem RQ_no_plain_source {Δ : TyVarCtx} {Γ : LftCtx} {Α : LftSet} {τ' : Value}
    (hdead : LftDead Γ (some lam)) (hsub : Subtype D Δ Γ Α RQ τ') : ¬ τ'.Endable D Δ Γ :=
  fun he => endable_not_badR he ((poison_closed hsub rfl).2.2 (badR_RQ hdead))

theorem fieldTypes_R :
    R_d.fieldTypes 0 [some lam] [Q] [some β] =
      [.shrBorrow (some (.free lam)) u32, .shrBorrow (some (.free β)) u32, .box Q] := by
  simp (config := {decide := true}) [TypeDecl.fieldTypes, TypeDecl.ctor, R_d, Constructor.types,
    Value.substDecl, TypeDecl.substLftVar, TypeDecl.lftArg, TypeDecl.ctorBinders,
    TypeDecl.ctorExists, u32, TypeDecl.tyArg, Q, List.findIdx?_cons]

theorem lam_ne_β : lam ≠ β := by simp [lam, β]

theorem Q_noForbidden (Γ : LftCtx) :
    ExtLftCtx.NoForbidden ⟨Γ, ∅, {β}, ∅⟩ Q := by
  simp [ExtLftCtx.NoForbidden, ExtLftCtx.forbidden, ExtLftCtx.exists, Q, Value.lifetimes,
    LftVar.freeLifetimes, LftVar.toFree?, u32, ν, β]

/-- **B2.** BC's extended step (fresh reveal of `β`, ExtSubtype-Adt-Struct) unfolds `R⟨λ, Q⟩`. -/
theorem RQ_ext_unfold (Δ : TyVarCtx) (Γ : LftCtx) :
    ExtSubtype D Δ ⟨Γ, ∅, {β}, ∅⟩ ∅ .regular RQ RU := by
  refine .adtStruct (T_d := R_d) (αs := [some lam]) (τs := [Q]) (τs' := [Q])
    (υs := [.shrBorrow (some (.free lam)) u32, .shrBorrow (some (.free β)) u32, .box Q])
    (τf := [.shrBorrow (some (.free lam)) u32, .shrBorrow (some (.free β)) u32, .box Q])
    (γs := [β]) (Γs := List.replicate 3 ⟨Γ, ∅, ∅, ∅⟩)
    rfl rfl hasTypeDecl_R rfl rfl rfl ?_
    (by simp [R_d, TypeDecl.ctorExists, TypeDecl.ctor]) (by simp) (by simp) ?_ ?_
    fieldTypes_R (by simp [R_d, TypeDecl.ctor]) ?_ rfl ?_
  · intro j hj
    match j, hj with
    | 0, _ => exact .refl rfl
  · intro i hi
    match i, hi with
    | 0, _ =>
      intro a ha
      simp only [List.getElem_cons_zero, Option.some.injEq] at ha
      subst ha
      simp [ExtLftCtx.forbidden, ExtLftCtx.exists, lam_ne_β]
  · intro j hj
    match j, hj with
    | 0, _ => exact Q_noForbidden Γ
  · refine ⟨fun k => ?_, ?_, ?_, fun k j _ => ?_, fun k => ?_⟩
    · simp only [Fin.getElem_fin, List.getElem_replicate]; rfl
    · intro x hx
      simp only [Fin.getElem_fin, List.getElem_replicate, Finset.mem_biUnion] at hx
      simp at hx
    · intro x hx
      simp only [Fin.getElem_fin, List.getElem_replicate, Finset.mem_biUnion] at hx
      simp at hx
    · simp only [Fin.getElem_fin, List.getElem_replicate]; simp [ExtLftCtx.exists]
    · simp only [Fin.getElem_fin, List.getElem_replicate]
      simp [ExtLftCtx.withReveal, ExtLftCtx.exists]
  · intro k hk _
    simp only [List.getElem_replicate]
    exact .refl rfl rfl (by simp [ExtLftCtx.NoForbidden, ExtLftCtx.forbidden, ExtLftCtx.exists])

theorem Q_endable {Δ : TyVarCtx} {Γ : LftCtx} (hν : ¬ LftDead Γ (some ν)) :
    Q.Endable D Δ Γ :=
  .mutBorrow (α := some ν) rfl (fun h => absurd h hν) (.bot rfl)

/-- **B3.** The unfolded type is endable whenever `ν` is live (here `λ` may be dead). -/
theorem RU_endable {Δ : TyVarCtx} {Γ : LftCtx} (hν : ¬ LftDead Γ (some ν)) :
    RU.Endable D Δ Γ := by
  refine .cons rfl (fun k hk => ?_)
  match k, hk with
  | 0, _ => exact .shrBorrow (α := some lam) rfl
  | 1, _ => exact .shrBorrow (α := some β) rfl
  | 2, _ => exact .box rfl (Q_endable hν)

/-- **B4.** Before `λ` dies, the folded `R⟨λ, Q⟩` is endable (so a promise containing it
    passes BC's checks at the formation of the cycle). -/
theorem RQ_endable_live {Δ : TyVarCtx} {Γ : LftCtx} (hl : ¬ LftDead Γ (some lam))
    (hν : ¬ LftDead Γ (some ν)) : RQ.Endable D Δ Γ := by
  refine .adt (αs := [some lam]) rfl hasTypeDecl_R ?_ (fun j hj _ => ?_)
  · rintro ⟨i, hi, hd⟩
    simp only [List.length_cons, List.length_nil] at hi
    obtain rfl : i = 0 := by omega
    exact hl (by simpa using hd)
  · match j, hj with
    | 0, _ => exact Q_endable hν

/-- A concrete killed context: `ν`, `β` live, `λ` dead. -/
def Γk : LftCtx where
  live := {ν, β}
  frozen := ∅
  constraints := ∅
  frozenLive := by simp
  liveValid := by simp

theorem Γk_lam_dead : LftDead Γk (some lam) := .mem (by simp [Γk, lam, ν, β])
theorem Γk_nu_live : ¬ LftDead Γk (some ν) := by
  intro h; cases h with
  | mem h => exact h (by simp [Γk])

/-- **Summary of Part B.** In `Γk`: `R⟨λ, Q⟩ ≤^∃ RU` (reveal), `RU` endable, yet no plain
    supertype of `R⟨λ, Q⟩` is endable and it is not forgettable. -/
theorem reflection_fails (Δ : TyVarCtx) :
    ExtSubtype D Δ ⟨Γk, ∅, {β}, ∅⟩ ∅ .regular RQ RU ∧ RU.Endable D Δ Γk ∧
    (∀ Α τ', Subtype D Δ Γk Α RQ τ' → ¬ τ'.Endable D Δ Γk) ∧
    (∀ Α inside, ¬ Forgettable D Δ Γk Α inside RQ) :=
  ⟨RQ_ext_unfold Δ Γk, RU_endable Γk_nu_live,
   fun _ _ h => RQ_no_plain_source Γk_lam_dead h,
   fun _ _ => RQ_not_forgettable Γk_lam_dead⟩

end P19RV
end BorrowCheck.BC

open BorrowCheck.BC.P19RV in
#print axioms reflection_fails
open BorrowCheck.BC.P19RV in
#print axioms forgettable_clean
