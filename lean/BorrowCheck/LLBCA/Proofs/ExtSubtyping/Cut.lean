/-
  BorrowCheck.LLBCA.Proofs.ExtSubtyping.Cut — the cut property for *unsealed* extended
  subtyping that design VR-E of #19 needs (`reports/report-vre.md`).

  ExtSubtype-Trans (`LLBCA.ExtSubtype.transRule`) composes only sealed derivations. VR-E's
  ghost link `L_g` is a single hide-only extended-subtyping derivation from the
  (alias-renamed) view of a cyclic content to the ghost, and GhostStep-CyclicMutableBorrow
  must re-establish it after every BC ghost step, which is an unsealed extended-subtyping
  derivation of the ghost. This file states the needed cut property (`LLBCA.ExtSubtype.HideCut`)
  and the BC fact used to refute it: plain subtyping never folds a constructor whose
  existential lifetimes are not empty, even through Subtype-Trans and loan wrappers
  (`SubtypeM.headCons`, fact F4 of `reports/report-proof-19.md`).
-/
module

public import BorrowCheck.LLBCA.Proofs.ExtSubtyping.Erase
public import BorrowCheck.BC.Proofs.SubtypingBase

@[expose] public section

namespace BorrowCheck.BC

variable {μ : LLBCA.ExtMode}

/-! ### The cut property -/

/-- The cut property of VR-E's ghost link: a hide-only, unsealed extended-subtyping
    derivation `ρ(κ) ≤^∃ τ` (hide set `H ⊆ hidden`, no reveal, no consumed lifetime),
    followed by a BC ghost step `τ ≤^∃ τ'` (hide set `A`, reveal set `B`) in a context
    `Γ₁` that extends `Γ`, yields a hide-only derivation from a renaming of `κ` to `τ'`,
    whose renaming moves only hidden lifetimes and whose hide set is hidden (or hidden by
    the step). This is the statement `Lg.compose` of
    `LLBCA/Proofs/Tests/Selfref19Prototype.lean`, quantified over its parameters. -/
def _root_.BorrowCheck.LLBCA.ExtSubtype.HideCut : Prop :=
  ∀ (D : DeclCtx) (Δ : TyVarCtx) (Γ Γ₁ : LftCtx) (hidden H A B : Finset Lifetime)
    (ρ : Lifetime → Lifetime) (κ τ τ' : Value),
    H ⊆ hidden → (∀ η, η ∉ hidden → ρ η = η) →
    LLBCA.ExtSubtype μ D Δ ⟨Γ, H, ∅, ∅⟩ ∅ .regular (κ.substLifetimes ρ) τ →
    LLBCA.ExtSubtype μ D Δ ⟨Γ₁, A, B, ∅⟩ ∅ .regular τ τ' →
    (∀ {a b : Option Lifetime}, LftLe Γ a b → LftLe Γ₁ a b) →
    Disjoint B (hidden ∪ Γ.lifetimes) →
    ∃ (ρ' : Lifetime → Lifetime) (H' : Finset Lifetime),
      H' ⊆ hidden ∪ A ∧ (∀ η, η ∉ hidden ∪ A → ρ' η = η) ∧
      LLBCA.ExtSubtype μ D Δ ⟨Γ₁, H', ∅, ∅⟩ ∅ .regular (κ.substLifetimes ρ') τ'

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

/-- **The obstruction to VR-E's cut.** In any extended context, a constructor
    application of a type all of whose constructors bind existential lifetimes is not an
    extended subtype of a mutable loan of the folded type: the loan wrapper seals the
    fold (ExtSubtype-MutableLoan-Right, -MutableLoan-Same and -Trans have sealed
    premises), and plain subtyping does not fold (`SubtypeM.headCons`). -/
theorem _root_.BorrowCheck.LLBCA.ExtSubtype.not_cons_mutLoan_adt
    {D : DeclCtx} {Δ : TyVarCtx} {Γ : ExtLftCtx}
    {Α : LftSet} {T : String} {n : Nat} {τs υs : List Value} {α : Option LftVar}
    {αs : List (Option LftVar)} {τs' : List Value} (hT : D.AllCtorsExist T)
    (h : LLBCA.ExtSubtype μ D Δ Γ Α .regular (.cons T n τs υs) (.mutLoan α (.adt T αs τs'))) :
    False := by
  match h with
  | .refl h₀ h₁ _ => cases h₀.trans h₁.symm
  | .literalValue h₀ _ => cases h₀
  | .transRule h₀ h₁ =>
    exact SubtypeM.not_cons_adt hT rfl (.transRule (h₀.erase rfl rfl) (h₁.erase rfl rfl))
  | .mutBorrow h₀ _ _ _ _ _ => cases h₀
  | .shrBorrow h₀ _ _ _ _ => cases h₀
  | .mutLoan h₀ _ _ _ _ => cases h₀
  | .resBorrow h₀ _ _ _ _ _ _ => cases h₀
  | .resBorrowActivate h₀ _ _ _ _ => cases h₀
  | .resBorrowRight h₀ _ _ => cases h₀
  | .resLoan h₀ _ _ _ _ _ _ _ => cases h₀
  | .resLoanActivate h₀ _ _ _ _ _ _ _ _ => cases h₀
  | .resLoanDeadRight h₀ _ _ _ _ _ _ _ _ => cases h₀
  | .shrLoan h₀ _ _ _ _ => cases h₀
  | .shrLoanSubsumed h₀ _ _ _ _ _ _ => cases h₀
  | .box h₀ _ _ => cases h₀
  | .bot _ h₁ _ _ _ => cases h₁
  | .mutLoanDeadLeft h₀ _ _ _ _ => cases h₀
  | .shrLoanDeadLeft h₀ _ _ _ _ => cases h₀
  | .mutLoanRight h₀ h₁ _ _ hs _ =>
    cases h₀
    cases h₁
    exact SubtypeM.not_cons_adt hT rfl
      (hs.erase (by simp [ExtLftCtx.kill, ExtLftCtx.seal]) (by simp [ExtLftCtx.kill, ExtLftCtx.seal]))
  | .mutLoanSame h₀ h₁ _ hs =>
    cases h₀
    cases h₁
    exact SubtypeM.not_cons_adt hT rfl (hs.erase rfl rfl)
  | .shrLoanRight _ h₁ _ _ => cases h₁
  | .tuple h₀ _ _ _ _ _ => cases h₀
  | .adt h₀ _ _ _ _ _ _ _ _ => cases h₀
  | .cons _ h₁ _ _ _ _ _ _ => cases h₁
  | .consAdt _ h₁ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ => cases h₁
  | .adtStruct h₀ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ => cases h₀
  | .fnPtr _ _ _ _ _ hv₁ _ _ _ _ _ _ _ _ _ _ _ _ =>
    obtain ⟨_, _, _, he⟩ := Value.eq_fnPtr_of_mapOptLifetimes hv₁
    cases he
  | .symbolicElim h₀ _ _ => cases h₀
  | .symbolicSubtype h₀ _ _ _ => cases h₀
  | .ifThenElse h₀ _ _ _ => cases h₀
  | .sharedShrLoanLeft hm _ _ _ => cases hm
  | .sharedBot hm _ _ _ => cases hm
  | .sharedMutLoanRight hm _ _ _ _ => cases hm
  | .sharedResLoan hm _ _ _ _ _ _ _ _ => cases hm
  | .sharedResLoanActivate hm _ _ _ _ _ _ => cases hm

/-! ### Subsumed shared loans die with their enclosing loan

A ghost drops a live shared loan `shr_loan β` only by SharedLoan-Subsumed, whose premise
`Γ ⊢ β ≤ γ` names an enclosing loan `γ ∈ Α`, or by SharedLoan-Dead-Left. Ending `γ` then also
ends `β`. -/

/-- Killing a set of lifetimes kills every lifetime that is shorter than one of them. -/
theorem LftCtx.killSet_dead_of_le {Γ : LftCtx} {A : Finset Lifetime} {β γ : Lifetime}
    (hle : LftLe Γ (some β) (some γ)) (hγ : γ ∈ A) : LftDead (Γ.killSet A) (some β) := by
  refine .mem fun hβ => ?_
  simp only [LftCtx.killSet, Finset.mem_filter] at hβ
  exact hβ.2 ⟨γ, hγ, hle⟩

/-- `kill(Γ, γ)` ends every lifetime `β` with `Γ ⊢ β ≤ γ`. -/
theorem LftCtx.kill_dead_of_le {Γ : LftCtx} {β γ : Lifetime}
    (hle : LftLe Γ (some β) (some γ)) : LftDead (Γ.kill (some γ)) (some β) :=
  LftCtx.killSet_dead_of_le hle (Finset.mem_singleton_self γ)

end BorrowCheck.BC

end
