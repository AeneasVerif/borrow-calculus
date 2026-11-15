module

public import BorrowCheck.BC.Proofs.ExtSubtypingCut

@[expose] public section

/-! Scratch (never imported, never committed): are R2 and G5 BC traces? See
`reports/report-vre.md`, Round 6. -/

namespace BorrowCheck.BC

/-- Below its loan wrappers, `v` is the folded type `T`. -/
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

/-- A motive is inherited through the loan wrappers on both sides. -/
theorem HeadAdtMotive.of_strip {T : String} {v w v' w' : Value}
    (hv : v.stripLoans = v'.stripLoans) (hw : w.stripLoans = w'.stripLoans)
    (h : HeadAdtMotive T v' w') : HeadAdtMotive T v w := by
  simp only [HeadAdtMotive, Value.HeadAdt, Value.HeadBot, hv, hw]
  exact h

/-- `HeadAdtMotive.of_strip`, with the motive first. -/
theorem HeadAdtMotive.of_strip' {T : String} {v w v' w' : Value} (h : HeadAdtMotive T v' w')
    (hv : v.stripLoans = v'.stripLoans) (hw : w.stripLoans = w'.stripLoans) :
    HeadAdtMotive T v w :=
  HeadAdtMotive.of_strip hv hw h

/-- A left side that is neither a constructor application nor `⊥` below its loan
    wrappers satisfies the motive vacuously. -/
theorem HeadAdtMotive.of_left {T : String} {v w : Value}
    (hc : ¬ v.HeadAdt T) (hb : ¬ v.HeadBot) : HeadAdtMotive T v w :=
  ⟨fun h => absurd h hc, fun h => absurd h hb⟩

theorem HeadAdtMotive.refl (T : String) (v : Value) : HeadAdtMotive T v v :=
  ⟨Or.inl, id⟩

theorem HeadAdtMotive.toBot (T : String) (v : Value) (τ : Value) :
    HeadAdtMotive T v (.bot τ) :=
  ⟨fun _ => Or.inr ⟨τ, rfl⟩, fun _ => ⟨τ, rfl⟩⟩

/-- Close a motive whose left side is neither a constructor application nor `⊥`. -/
local macro "adt_vacuous" : tactic =>
  `(tactic| exact HeadAdtMotive.of_left
    (by simp [Value.HeadAdt, Value.stripLoans]) (by simp [Value.HeadBot, Value.stripLoans]))

/-- **F4.** Plain subtyping (in either mode) does not fold a constructor of a type all
    of whose constructors bind existential lifetimes: below loan wrappers, a constructor
    application of `T` is only related to constructor applications of `T` or to `⊥`,
    and `⊥` only to `⊥`. -/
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
    intro _ _ _ _ _ T' _ _ αs' _ τs' he₀ he₁ _ _ _ _ _ _
    subst he₀ he₁
    refine ⟨fun ⟨_, _, he⟩ => Or.inl ⟨αs'.map LftVar.ofOpt, τs', ?_⟩, fun ⟨_, he⟩ => ?_⟩
    · simp only [Value.stripLoans, Value.adt.injEq] at he
      rw [he.1]
      rfl
    · simp [Value.stripLoans] at he
  case cons => intros; subst_vars; adt_vacuous
  case consAdt => intros; subst_vars; adt_vacuous
  case adtStruct =>
    intro _ _ _ _ _ T' T_d _ _ _ _ _ he₀ he₁ hT_d _ hone hex _ _ _ _ _ _
    subst he₀ he₁
    refine HeadAdtMotive.of_left (fun ⟨_, _, he⟩ => ?_) (fun ⟨_, he⟩ => ?_)
    · simp only [Value.stripLoans, Value.adt.injEq] at he
      obtain ⟨rfl, -⟩ := he
      exact hT T_d hT_d 0 (by omega) hex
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


/-! ### Chains of plain facts that R2 and G5 require (context-free) -/

section Chains

variable {D : DeclCtx} {Δ : TyVarCtx} {T : String}

theorem headCons_cons {n : Nat} {τs υs : List Value} :
    (Value.cons T n τs υs).HeadCons T := ⟨n, τs, υs, rfl⟩

theorem headAdt_adt {αs : List (Option LftVar)} {τs : List Value} :
    (Value.adt T αs τs).HeadAdt T := ⟨αs, τs, rfl⟩

theorem not_headBot_cons {n : Nat} {τs υs : List Value} : ¬ (Value.cons T n τs υs).HeadBot := by
  rintro ⟨_, he⟩
  simp [Value.stripLoans] at he

theorem not_headBot_adt {αs : List (Option LftVar)} {τs : List Value} :
    ¬ (Value.adt T αs τs).HeadBot := by
  rintro ⟨_, he⟩
  simp [Value.stripLoans] at he

/-- A common plain supertype (in any two contexts) of an unfolded and a folded `T` is `⊥`
    below its loan wrappers. -/
theorem commonSuper_headBot (hT : D.AllCtorsExist T) {Γ₁ Γ₂ : LftCtx} {Α₁ Α₂ : LftSet}
    {m₁ m₂ : SubtypeMode} {u f C : Value} (hu : u.HeadCons T) (hf : f.HeadAdt T)
    (h₁ : SubtypeM D Δ Γ₁ Α₁ m₁ u C) (h₂ : SubtypeM D Δ Γ₂ Α₂ m₂ f C) : C.HeadBot := by
  rcases (h₁.headCons hT).1 hu with ⟨n, τs, υs, hc⟩ | hb
  · rcases (h₂.headAdt hT).1 hf with ⟨αs, τs', ha⟩ | hb
    · rw [hc] at ha
      cases ha
    · exact hb
  · exact hb

/-- `⊥` below loans stays `⊥` below loans. -/
theorem headBot_mono (hT : D.AllCtorsExist T) {Γ : LftCtx} {Α : LftSet} {m : SubtypeMode}
    {C P : Value} (h : SubtypeM D Δ Γ Α m C P) (hC : C.HeadBot) : P.HeadBot :=
  (h.headCons hT).2 hC

/-- A value cannot be both a constructor application and a folded `T` below its loans. -/
theorem not_headCons_headAdt {C : Value} (hc : C.HeadCons T) (ha : C.HeadAdt T) : False := by
  obtain ⟨_, _, _, h₁⟩ := hc
  obtain ⟨_, _, h₂⟩ := ha
  rw [h₁] at h₂
  cases h₂

/-- **The R2/G5 obstruction.** The self-loan's slot for the inner borrow has a current `C_x`
    above the promise slot's current `C`, which is above both the inner current at the cycle's
    formation (`c₀`) and at the inner death (`c₁`, through the lowered `C'`). Its promise `P_x`
    is below the inner borrow's own promise `P_r`. If one of `c₀`, `c₁` is folded and the other
    unfolded, and `P_r` is not `⊥` below loans, then the self-loan slot cannot satisfy BC's
    endability (`C_x ≤ P_x`) at the inner death. Every fact is a plain BC subtyping in its own
    context. -/
theorem slot_obstruction (hT : D.AllCtorsExist T) {c₀ c₁ C C' C_x P_x P_r : Value}
    (hshape : (c₀.HeadCons T ∧ c₁.HeadAdt T) ∨ (c₀.HeadAdt T ∧ c₁.HeadCons T))
    (hP_r : ¬ P_r.HeadBot) {Γ₀ Γ₁ Γ₂ Γ₃ Γ₄ Γ₅ : LftCtx}
    (hform : Subtype D Δ Γ₀ ∅ c₀ C)
    (hdeath : Subtype D Δ Γ₁ ∅ c₁ C') (hlower : Subtype D Δ Γ₂ ∅ C' C)
    (hloan : Subtype D Δ Γ₃ ∅ C C_x)
    (hend : Subtype D Δ Γ₄ ∅ C_x P_x)
    (hprom : Subtype D Δ Γ₅ ∅ P_x P_r) : False := by
  have hbot : C.HeadBot := by
    rcases hshape with ⟨h₀, h₁⟩ | ⟨h₀, h₁⟩
    · rcases (hform.headCons hT).1 h₀ with hc | hb
      · rcases (hdeath.headAdt hT).1 h₁ with ha | hb'
        · rcases (hlower.headAdt hT).1 ha with ha' | hb''
          · exact (not_headCons_headAdt hc ha').elim
          · exact hb''
        · exact (hlower.headAdt hT).2 hb'
      · exact hb
    · rcases (hform.headAdt hT).1 h₀ with ha | hb
      · rcases (hdeath.headCons hT).1 h₁ with hc | hb'
        · rcases (hlower.headCons hT).1 hc with hc' | hb''
          · exact (not_headCons_headAdt hc' ha).elim
          · exact hb''
        · exact (hlower.headCons hT).2 hb'
      · exact hb
  exact hP_r (headBot_mono hT hprom (headBot_mono hT hend (headBot_mono hT hloan hbot)))

theorem optFree_inj {α α' : Option Lifetime}
    (h : (do let a ← α; pure (LftVar.free a) : Option LftVar) =
      (do let a ← α'; pure (LftVar.free a))) : α = α' := by
  cases α with
  | none =>
    cases α' with
    | none => rfl
    | some b => simp at h
  | some a =>
    cases α' with
    | none => simp at h
    | some b =>
      simp only [Option.bind_eq_bind, Option.bind_some, Option.pure_def, Option.some.injEq,
        LftVar.free.injEq] at h
      rw [h]

/-- Inversion of Endable-MutBorrow. -/
theorem endable_mutBorrow_inv {Γ : LftCtx} {α : Option Lifetime} {p c : Value}
    (h : Value.Endable D Δ Γ (.mutBorrow α p c)) :
    LftDead Γ α → Subtype D Δ Γ ∅ c p := by
  cases h
  case mutBorrow =>
    rename_i α' _ _ hsub _ he
    simp only [Value.mutBorrow.injEq] at he
    obtain ⟨hα, rfl, rfl⟩ := he
    rw [optFree_inj hα]
    exact hsub
  case lit => simp_all
  case var => simp_all
  case tuple => simp_all
  case shrBorrow => simp_all
  case mutLoan => simp_all
  case shrLoan => simp_all
  case resBorrow => simp_all
  case resLoan => simp_all
  case box => simp_all
  case bot => simp_all
  case fnPtr => simp_all
  case adtPending => simp_all
  case adt => simp_all
  case cons => simp_all
  case symbolic => simp_all
  case ifThenElse => simp_all

/-- The forgettability variant (the promise slot is `⊥` above the inner borrow, or BC forgets
    the inner borrow): its kill-step chains the inner current to the inner promise by plain
    steps, which is impossible when one is folded and the other unfolded. -/
theorem no_cross (hT : D.AllCtorsExist T) {c c' P' P : Value}
    (hshape : (c.HeadCons T ∧ P.HeadAdt T) ∨ (c.HeadAdt T ∧ P.HeadCons T))
    {Γ₀ Γ₁ Γ₂ : LftCtx} {Α₀ Α₁ Α₂ : LftSet}
    (h₀ : Subtype D Δ Γ₀ Α₀ c c') (h₁ : Subtype D Δ Γ₁ Α₁ c' P') (h₂ : Subtype D Δ Γ₂ Α₂ P' P) :
    False := by
  rcases hshape with ⟨hc, hP⟩ | ⟨ha, hP⟩
  · rcases ((h₀.headCons hT).trans ((h₁.headCons hT).trans (h₂.headCons hT))).1 hc with
      hc' | hb
    · exact not_headCons_headAdt hc' hP
    · obtain ⟨_, _, hP⟩ := hP
      obtain ⟨_, hb⟩ := hb
      rw [hP] at hb
      cases hb
  · rcases ((h₀.headAdt hT).trans ((h₁.headAdt hT).trans (h₂.headAdt hT))).1 ha with
      ha' | hb
    · exact not_headCons_headAdt hP ha'
    · obtain ⟨_, _, _, hP⟩ := hP
      obtain ⟨_, hb⟩ := hb
      rw [hP] at hb
      cases hb

/-- Concrete check of the last link: the self-loan's slot, whose current is `⊥` below loans,
    is not endable at the death of `a` when its promise is an (un)folded `T`. -/
theorem selfLoan_slot_not_endable (hT : D.AllCtorsExist T) {Γ : LftCtx} {a : Lifetime}
    (hdead : LftDead Γ (some a)) {C_x P_x : Value} (hC : C_x.HeadBot) (hP : ¬ P_x.HeadBot)
    (h : Value.Endable D Δ Γ (.mutBorrow (some a) P_x C_x)) : False :=
  hP (headBot_mono hT (endable_mutBorrow_inv h hdead) hC)

end Chains

end BorrowCheck.BC

end
