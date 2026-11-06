module

public import BorrowCheck.BC.Proofs.FnPtrOpen
public import BorrowCheck.BC.Proofs.Variance
public import BorrowCheck.BC.FunDeclWellFormed
public import BorrowCheck.BC.Substitution
public import BorrowCheck.BC.Subtyping

@[expose] public section

/-! Counterexamples to the R-stability of the `fnptr` subtyping mode, once the premise
`m = fnptr ⇒ ∃ τ''. τ = ⊥(τ'')` of Subtype-Bot is removed.

* `mut_loan ∅ u32 ≤_fnptr ⊥(u32)` holds in every context (`∅` is dead, so the loan is
  forgettable: Forgettable-MutableLoan);
* `mut_loan γ u32 ≤_fnptr ⊥(u32)` holds in no context where `γ` is live (it would make
  `mut_loan γ u32` forgettable outside an indirection, by Forgettable-Subtype);
* hence `SubtypeM.fnptr_replaceDead` (R-stability) is false: `replace_dead(Γ, γ, ·)` maps the
  first comparison to the second one, in `Γ.freshBelow γ` where `γ` is live;
* and `fn() → mut_loan ∅ u32 ≤ fn() → ⊥(τ_b)` holds in no context: Subtype-FnPtr compares
  the replaced return types. This is the field comparison that variance soundness
  (`WfVariance.substDeclM`, refuted below) and the trans-free normal form
  (`Subtype.toTransFree`) would derive from `S⟨mut_loan ∅ u32⟩ ≤ S⟨⊥(u32)⟩` (Subtype-Adt,
  `T : Call` compared in the `fnptr` mode) for `struct S⟨T : Call⟩ := (fn() → T)`.

Argued on paper, not checked here: `Subtype.toTransFree` is false too. In a well-formed `𝒟`
declaring `S`, `S⟨mut_loan ∅ u32⟩ ≤ S⟨⊥(u32)⟩ ≤ S.C₀⟨⊥(u32)⟩(fn() → ⊥(u32))` (Subtype-Adt,
then Subtype-Adt-Struct), with a well-formed source. The only trans-free rule from an ADT to a
constructor is the trans-free Subtype-Adt-Struct, whose field premise
`fn() → mut_loan ∅ u32 ≤ fn() → ⊥(u32)` is a core comparison of function pointers
(the trans-free Subtype-FnPtr), refuted by `not_fnPtr_deadLoan_bot`.

Also `fnPtr_var_bot`: for `T : Forget`, `fn() → T ≤ fn() → ⊥(T)`, whose instance at
`T := mut_loan ∅ u32` (forgettable) is refuted by `not_fnPtr_deadLoan_bot`: declaration
substitution is false as stated. -/

namespace BorrowCheck.BC

/-- `u32`. -/
abbrev tU32 : Value := .lit (.int .u32)

/-- `mut_loan ∅ u32 ≤_fnptr ⊥(u32)`, in every context. -/
theorem fnptrBot_deadLoan (D : DeclCtx) (Δ : TyVarCtx) (Γ : LftCtx) (Α : LftSet) :
    SubtypeM D Δ Γ Α .fnptr (.mutLoan none tU32) (.bot tU32) :=
  .bot (τ := .mutLoan none tU32) rfl rfl
    (.mutLoan (β := none) rfl (.lit rfl) (.inr .empty))
    (.symm (.mutLoan (α := none) rfl (.refl rfl)))

/-! A loan at the top of a value (under loans only) whose lifetime is live, or whose
loaned value has one. Subtyping outside the shared mode keeps it, and forgettability outside
an indirection excludes it (proved below without `Forgettable.mutLoan_dead`, which sits above
the open cases in the dependency graph). -/

/-- A live loan at the top of a value. -/
inductive TopLiveLoan (Γ : LftCtx) : Value → Prop where
  | mutLoanLive : ∀ {v τ : Value} {β : Option Lifetime},
      v = .mutLoan β τ → LftLiveNonempty Γ β → TopLiveLoan Γ v
  | mutLoanIn : ∀ {v τ : Value} {β : Option Lifetime},
      v = .mutLoan β τ → TopLiveLoan Γ τ → TopLiveLoan Γ v
  | shrLoanIn : ∀ {v τ : Value} {β : Option Lifetime},
      v = .shrLoan β τ → TopLiveLoan Γ τ → TopLiveLoan Γ v
  | resLoanLive : ∀ {v τ_p τ_c τ_f : Value} {α β : Option Lifetime},
      v = .resLoan α τ_p τ_c β τ_f → LftLiveNonempty Γ β → TopLiveLoan Γ v
  | resLoanIn : ∀ {v τ_p τ_c τ_f : Value} {α β : Option Lifetime},
      v = .resLoan α τ_p τ_c β τ_f → TopLiveLoan Γ τ_f → TopLiveLoan Γ v

/-- Whether the head of a value is a loan. -/
def Value.isLoanHead : Value → Bool
  | .mutLoan .. => true
  | .shrLoan .. => true
  | .resLoan .. => true
  | _ => false

theorem TopLiveLoan.head {Γ : LftCtx} {v : Value} (h : TopLiveLoan Γ v) :
    v.isLoanHead = true := by
  cases h with
  | mutLoanLive he _ => subst he; rfl
  | mutLoanIn he _ => subst he; rfl
  | shrLoanIn he _ => subst he; rfl
  | resLoanLive he _ => subst he; rfl
  | resLoanIn he _ => subst he; rfl

theorem TopLiveLoan.notHead {Γ : LftCtx} {v : Value} (h : TopLiveLoan Γ v)
    (hv : v.isLoanHead = false) : False := by
  rw [h.head] at hv
  cases hv

theorem TopLiveLoan.mutLoan_iff {Γ : LftCtx} {β : Option Lifetime} {τ : Value} :
    TopLiveLoan Γ (.mutLoan β τ) ↔ LftLiveNonempty Γ β ∨ TopLiveLoan Γ τ := by
  constructor
  · intro h
    cases h with
    | mutLoanLive he hl =>
        simp only [Value.mutLoan.injEq, LftVar.monadLift_eq_ofOpt, LftVar.ofOpt_inj] at he
        obtain ⟨rfl, rfl⟩ := he
        exact .inl hl
    | mutLoanIn he hi =>
        simp only [Value.mutLoan.injEq] at he
        obtain ⟨-, rfl⟩ := he
        exact .inr hi
    | shrLoanIn he _ => cases he
    | resLoanLive he _ => cases he
    | resLoanIn he _ => cases he
  · rintro (hl | hi)
    · exact .mutLoanLive rfl hl
    · exact .mutLoanIn rfl hi

theorem TopLiveLoan.shrLoan_iff {Γ : LftCtx} {β : Option Lifetime} {τ : Value} :
    TopLiveLoan Γ (.shrLoan β τ) ↔ TopLiveLoan Γ τ := by
  constructor
  · intro h
    cases h with
    | mutLoanLive he _ => cases he
    | mutLoanIn he _ => cases he
    | shrLoanIn he hi =>
        simp only [Value.shrLoan.injEq] at he
        obtain ⟨-, rfl⟩ := he
        exact hi
    | resLoanLive he _ => cases he
    | resLoanIn he _ => cases he
  · exact .shrLoanIn rfl

theorem TopLiveLoan.resLoan_iff {Γ : LftCtx} {α β : Option Lifetime} {τ_p τ_c τ_f : Value} :
    TopLiveLoan Γ (.resLoan α τ_p τ_c β τ_f) ↔ LftLiveNonempty Γ β ∨ TopLiveLoan Γ τ_f := by
  constructor
  · intro h
    cases h with
    | mutLoanLive he _ => cases he
    | mutLoanIn he _ => cases he
    | shrLoanIn he _ => cases he
    | resLoanLive he hl =>
        simp only [Value.resLoan.injEq, LftVar.monadLift_eq_ofOpt, LftVar.ofOpt_inj] at he
        obtain ⟨-, -, -, rfl, -⟩ := he
        exact .inl hl
    | resLoanIn he hi =>
        simp only [Value.resLoan.injEq] at he
        obtain ⟨-, -, -, -, rfl⟩ := he
        exact .inr hi
  · rintro (hl | hi)
    · exact .resLoanLive rfl hl
    · exact .resLoanIn rfl hi

/-- **Outside the shared mode, subtyping keeps a live top loan, and forgettability outside an
    indirection excludes one.** -/
theorem TopLiveLoan.subtype {D : DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx} {Α : LftSet}
    {m : SubtypeMode} {a b : Value} (h : SubtypeM D Δ Γ Α m a b) (hm : m ≠ .shared)
    (ha : TopLiveLoan Γ a) : TopLiveLoan Γ b := by
  refine SubtypeM.recAll
    (motive_1 := fun Γ _ m a b _ => m ≠ .shared → TopLiveLoan Γ a → TopLiveLoan Γ b)
    (motive_2 := fun _ _ _ _ _ _ => True)
    (motive_3 := fun Γ _ ins v _ => ins = false → ¬ TopLiveLoan Γ v)
    ?refl ?transRule ?literalValue ?mutBorrow ?shrBorrow ?mutLoan ?shrLoan
    ?resBorrow ?resBorrowActivate ?resBorrowRight
    ?resLoan ?resLoanActivate ?resLoanDeadRight ?shrLoanSubsumed
    ?box ?tuple ?bot
    ?mutLoanDeadLeft ?shrLoanDeadLeft
    ?mutLoanRightForget ?mutLoanRight ?shrLoanRight ?adt ?cons ?consAdt ?adtStruct ?fnPtr
    ?symbolicElim ?symbolicSubtype ?ifThenElse
    ?sharedShrLoanLeft ?sharedBot ?sharedMutLoanRight ?sharedResLoan ?sharedResLoanActivate
    ?covariant ?contravariant ?invariant
    ?fSubtype ?fVar ?fBox ?fTuple ?fLit ?fMutBorrow ?fShrBorrow
    ?fMutLoan ?fShrLoan ?fResBorrow ?fResLoan ?fAdt ?fCons ?fStruct ?fBot ?fFnPtr
    ?fSymbolic ?fIfThenElse h hm ha
  case refl =>
    intro Γ Α m v₀ τ he _ hT
    subst he
    exact hT
  case transRule =>
    intro Γ Α m v₀ v₁ v₂ _ _ ih₀ ih₁ hm hT
    exact ih₁ hm (ih₀ hm hT)
  case literalValue => intros; rename_i hT; subst_vars; exact (hT.notHead rfl).elim
  case mutBorrow => intros; rename_i hT; subst_vars; exact (hT.notHead rfl).elim
  case shrBorrow => intros; rename_i hT; subst_vars; exact (hT.notHead rfl).elim
  case mutLoan =>
    intro Γ Α m v₀ v₁ α β τ τ' he₀ he₁ hle _ ih hm hT
    subst he₀ he₁
    rcases TopLiveLoan.mutLoan_iff.mp hT with hl | hi
    · exact TopLiveLoan.mutLoan_iff.mpr (.inl (hl.of_le hle))
    · exact TopLiveLoan.mutLoan_iff.mpr (.inr (ih hm hi))
  case shrLoan =>
    intro Γ Α m v₀ v₁ α β τ τ' he₀ he₁ _ _ ih hm hT
    subst he₀ he₁
    exact TopLiveLoan.shrLoan_iff.mpr (ih hm (TopLiveLoan.shrLoan_iff.mp hT))
  case resBorrow => intros; rename_i hT; subst_vars; exact (hT.notHead rfl).elim
  case resBorrowActivate => intros; rename_i hT; subst_vars; exact (hT.notHead rfl).elim
  case resBorrowRight => intros; rename_i hT; subst_vars; exact (hT.notHead rfl).elim
  case resLoan =>
    intro Γ Α m v₀ v₁ α α' β β' τ_p τ'_p τ_c τ'_c τ_f τ'_f he₀ he₁ _ hβ _ _ _ _ _ ihf hm hT
    subst he₀ he₁
    rcases TopLiveLoan.resLoan_iff.mp hT with hl | hi
    · exact TopLiveLoan.resLoan_iff.mpr (.inl (hl.of_le hβ))
    · exact TopLiveLoan.resLoan_iff.mpr (.inr (ihf hm hi))
  case resLoanActivate =>
    intro Γ Α m v₀ v₁ α β τ_p τ_c τ_f he₀ he₁ _ _ _ _ _ _ hT
    subst he₀ he₁
    exact TopLiveLoan.mutLoan_iff.mpr (TopLiveLoan.resLoan_iff.mp hT)
  case resLoanDeadRight =>
    intro Γ Α m v₀ v₁ α β τ_p τ_c τ_f he₀ he₁ _ _ _ _ _ hT
    subst he₀ he₁
    exact TopLiveLoan.resLoan_iff.mpr (TopLiveLoan.mutLoan_iff.mp hT)
  case shrLoanSubsumed =>
    intro Γ Α m v₀ v₁ α β τ τ' he₀ he₁ _ _ _ _ ih hm hT
    subst he₀ he₁
    exact ih hm (TopLiveLoan.shrLoan_iff.mp hT)
  case box => intros; rename_i hT; subst_vars; exact (hT.notHead rfl).elim
  case tuple => intros; rename_i hT; subst_vars; exact (hT.notHead rfl).elim
  case bot =>
    intro Γ Α m v₀ v₁ τ τ_b he₀ _ _ _ ihf _ hT
    subst he₀
    exact (ihf rfl hT).elim
  case mutLoanDeadLeft =>
    intro Γ Α m v₀ v₁ α τ τ' he₀ he₁ _ hdead _ ih hm hT
    subst he₀ he₁
    rcases TopLiveLoan.mutLoan_iff.mp hT with hl | hi
    · exact (LftDead.iff_not_liveNonempty.mp hdead hl).elim
    · exact ih hm hi
  case shrLoanDeadLeft =>
    intro Γ Α m v₀ v₁ α τ τ' he₀ he₁ _ _ _ ih hm hT
    subst he₀ he₁
    exact ih hm (TopLiveLoan.shrLoan_iff.mp hT)
  case mutLoanRightForget =>
    intro Γ Α m v₀ v₁ α τ τ' he₀ he₁ _ _ _ ih _ hm hT
    subst he₀ he₁
    by_cases hl : LftLiveNonempty Γ α
    · exact TopLiveLoan.mutLoan_iff.mpr (.inl hl)
    · rw [LftCtx.kill_eq_of_dead (LftDead.of_not_liveNonempty hl)] at ih
      exact TopLiveLoan.mutLoan_iff.mpr (.inr (ih hm hT))
  case mutLoanRight =>
    intro Γ Α m v₀ v₁ α τ τ' he₀ he₁ _ ih hm hT
    subst he₀ he₁
    exact TopLiveLoan.mutLoan_iff.mpr (.inr (ih hm hT))
  case shrLoanRight =>
    intro Γ Α m v₀ v₁ α τ τ' he₀ he₁ _ ih hm hT
    subst he₀ he₁
    exact TopLiveLoan.shrLoan_iff.mpr (ih hm hT)
  case adt => intros; rename_i hT; subst_vars; exact (hT.notHead rfl).elim
  case cons => intros; rename_i hT; subst_vars; exact (hT.notHead rfl).elim
  case consAdt => intros; rename_i hT; subst_vars; exact (hT.notHead rfl).elim
  case adtStruct => intros; rename_i hT; subst_vars; exact (hT.notHead rfl).elim
  case fnPtr =>
    intro _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ hv₀
    intros
    rename_i hT
    obtain ⟨_, _, _, rfl⟩ := Value.eq_fnPtr_of_mapOptLifetimes hv₀
    exact (hT.notHead rfl).elim
  case symbolicElim => intros; rename_i hT; subst_vars; exact (hT.notHead rfl).elim
  case symbolicSubtype => intros; rename_i hT; subst_vars; exact (hT.notHead rfl).elim
  case ifThenElse => intros; rename_i hT; subst_vars; exact (hT.notHead rfl).elim
  case sharedShrLoanLeft =>
    intro _ _ m _ _ _ _ _ hsh _ _ _ _ hm _
    exact absurd hsh hm
  case sharedBot =>
    intro _ _ m _ _ _ _ hsh _ _ _ hm _
    exact absurd hsh hm
  case sharedMutLoanRight =>
    intro _ _ m _ _ _ _ _ hsh _ _ _ _ hm _
    exact absurd hsh hm
  case sharedResLoan =>
    intro _ _ m _ _ _ _ _ _ _ _ _ _ _ _ hsh _ _ _ _ _ _ _ _ _ hm _
    exact absurd hsh hm
  case sharedResLoanActivate =>
    intro _ _ m _ _ _ _ _ _ _ hsh _ _ _ _ _ hm _
    exact absurd hsh hm
  case covariant => intros; trivial
  case contravariant => intros; trivial
  case invariant => intros; trivial
  case fSubtype =>
    intro Γ Α inside τ τ' _ _ ihs ihf hins hT
    exact ihf hins (ihs (by decide) hT)
  case fVar => intros; intro hT; subst_vars; exact hT.notHead rfl
  case fBox => intros; intro hT; subst_vars; exact hT.notHead rfl
  case fTuple => intros; intro hT; subst_vars; exact hT.notHead rfl
  case fLit => intros; intro hT; subst_vars; exact hT.notHead rfl
  case fMutBorrow => intros; intro hT; subst_vars; exact hT.notHead rfl
  case fShrBorrow => intros; intro hT; subst_vars; exact hT.notHead rfl
  case fMutLoan =>
    intro Γ Α inside v β τ hv _ hallow ih hins hT
    subst hv hins
    rcases TopLiveLoan.mutLoan_iff.mp hT with hl | hi
    · rcases hallow with hf | hd
      · cases hf
      · exact LftDead.iff_not_liveNonempty.mp hd hl
    · exact ih rfl hi
  case fShrLoan =>
    intro Γ Α inside v β τ hv _ _ ih hins hT
    subst hv
    exact ih hins (TopLiveLoan.shrLoan_iff.mp hT)
  case fResBorrow => intros; intro hT; subst_vars; exact hT.notHead rfl
  case fResLoan =>
    intro Γ Α inside v α β τ_p τ_c τ_f hv _ _ _ ihl hins hT
    subst hv
    exact ihl hins (TopLiveLoan.mutLoan_iff.mpr (TopLiveLoan.resLoan_iff.mp hT))
  case fAdt => intros; intro hT; subst_vars; exact hT.notHead rfl
  case fCons => intros; intro hT; subst_vars; exact hT.notHead rfl
  case fStruct => intros; intro hT; subst_vars; exact hT.notHead rfl
  case fBot => intros; intro hT; subst_vars; exact hT.notHead rfl
  case fFnPtr => intros; intro hT; subst_vars; exact hT.notHead rfl
  case fSymbolic => intros; intro hT; subst_vars; exact hT.notHead rfl
  case fIfThenElse => intros; intro hT; subst_vars; exact hT.notHead rfl

/-- `mut_loan γ u32 ≤_fnptr ⊥(τ_b)` fails when `γ` is live. -/
theorem not_fnptrBot_liveLoan {D : DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx}
    {Α : LftSet} {γ : Lifetime} {τ_b : Value} (hγ : LftLive Γ γ) :
    ¬ SubtypeM D Δ Γ Α .fnptr (.mutLoan (some (.free γ)) tU32) (.bot τ_b) := by
  intro h
  exact ((TopLiveLoan.subtype h (by decide)
    (.mutLoanLive (β := some γ) rfl hγ)).notHead rfl).elim

private def emptyLfts : LftCtx :=
  { live := ∅
    frozen := ∅
    constraints := ∅
    frozenLive := by simp
    liveValid := by simp }

private theorem emptyDecls_wellFormed : DeclCtx.empty.WellFormed := by
  simp [DeclCtx.WellFormed, DeclCtx.empty]

/-- **`SubtypeM.fnptr_replaceDead` is false.** -/
theorem fnptr_replaceDead_false (Δ : TyVarCtx) :
    ¬ ∀ (D : DeclCtx) (Γ : LftCtx) (τ τ' : Value),
      D.WellFormed → SubtypeM D Δ Γ ∅ .fnptr τ τ' → ∀ γ, γ ∉ Γ.live →
      SubtypeM D Δ (Γ.freshBelow γ) ∅ .fnptr (τ.mapOptLifetimes (Γ.substDead γ))
        (τ'.mapOptLifetimes (Γ.substDead γ)) := by
  intro H
  have h := H DeclCtx.empty emptyLfts _ _ emptyDecls_wellFormed
    (fnptrBot_deadLoan _ Δ _ _) ⟨"γ"⟩ (by simp [emptyLfts])
  simp only [tU32, Value.mapOptLifetimes] at h
  have hn : LftVar.mapFree (emptyLfts.substDead ⟨"γ"⟩) none = some (.free ⟨"γ"⟩) := by
    simp [LftVar.mapFree, LftCtx.substDead_of_dead LftDead.empty]
  rw [hn] at h
  exact not_fnptrBot_liveLoan (Finset.mem_insert_self _ _) h

/-- **`fn() → mut_loan ∅ u32 ≤ fn() → ⊥(τ_b)` fails in every context**: Subtype-FnPtr
    compares the return types after `replace_dead`, which revives `∅` as a live `γ`. -/
theorem not_fnPtr_deadLoan_bot {D : DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx}
    {Α : LftSet} {τ_b : Value} :
    ¬ Subtype D Δ Γ Α (.fnPtr 0 [] [] (.mutLoan none tU32)) (.fnPtr 0 [] [] (.bot τ_b)) := by
  intro h
  rcases Subtype.fnPtr_open_at h with heq | hall
  · simp at heq
  · obtain ⟨γ, hγ⟩ := Lifetime.exists_fresh (Γ.lifetimes ∪
      (Value.fnPtr 0 [] [] (.mutLoan none tU32)).allLifetimes ∪
      (Value.fnPtr 0 [] [] (.bot τ_b)).allLifetimes)
    have hfr : Fresh 0 [] ((Γ.freshBelow γ).lifetimes ∪
        (Value.fnPtr 0 [] [] (.mutLoan none tU32)).allLifetimes ∪
        (Value.fnPtr 0 [] [] (.bot τ_b)).allLifetimes) := by
      simp [Fresh]
    obtain ⟨δ, hδ⟩ := Lifetime.exists_fresh
      (((Γ.freshBelow γ).extend [] (LftVarConstraint.openFree ([].map some)
        (LftVarConstraint.mapFree (Γ.substDead γ) []))).lifetimes ∪
        (Value.fnPtr 0 [] [] (.mutLoan none tU32)).allLifetimes ∪
        (Value.fnPtr 0 [] [] (.bot τ_b)).allLifetimes)
    obtain ⟨-, -, ιs, hιlen, -, -, -, -, hret⟩ := hall γ hγ [] hfr δ hδ
    obtain rfl := List.eq_nil_of_length_eq_zero hιlen
    have hn : LftVar.mapFree (Γ.substDead γ) none = some (.free γ) := by
      simp [LftVar.mapFree, LftCtx.substDead_of_dead LftDead.empty]
    simp only [tU32, Value.mapOptLifetimes, hn, List.map_nil, Value.openBody,
      Value.openLft_nil] at hret
    have hcl : LftVarConstraint.Closed (LftVarConstraint.openBody (([] : List Lifetime).map some)
        (LftVarConstraint.mapFree (Γ.substDead γ) [])) := by
      simp [LftVarConstraint.Closed, LftVarConstraint.openBody, LftVarConstraint.mapFree,
        LftVarConstraint.openLft, LftVarConstraint.ClosedIn]
    -- `γ` is live in the premise context `Γ''' = ((Γ.freshBelow γ) ∪ {}).freshBelow δ`
    have hlive := Finset.mem_insert_of_mem (b := δ) (LftCtx.mem_extend_replaced_live hcl
      (.inl (Finset.mem_insert_self γ Γ.live)))
    refine not_fnptrBot_liveLoan ?_ hret
    exact hlive

/-- For `T : Forget`, `fn() → T ≤ fn() → ⊥(T)` (Subtype-Bot in the `fnptr` mode, by
    Forgettable-Var). Instantiating `T := mut_loan ∅ u32`, which is forgettable (`∅` is dead),
    gives `fn() → mut_loan ∅ u32 ≤ fn() → ⊥(mut_loan ∅ u32)`, which fails
    (`not_fnPtr_deadLoan_bot`): declaration substitution (`Subtype.substDeclCS`,
    `SharedSubtype.substDecl`, `SubtypeM.substDeclFn`) is false as stated. -/
theorem fnPtr_var_bot {D : DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx} {Α : LftSet}
    (hT : TyVarForget Δ "T") :
    Subtype D Δ Γ Α (.fnPtr 0 [] [] (.var "T")) (.fnPtr 0 [] [] (.bot (.var "T"))) := by
  obtain ⟨γ, hγ⟩ := Lifetime.exists_fresh (Γ.lifetimes ∪
    (Value.fnPtr 0 [] [] (.var "T")).allLifetimes ∪
    (Value.fnPtr 0 [] [] (.bot (.var "T"))).allLifetimes)
  refine Subtype.fnPtr_same (βs := []) (n := 0) (C := []) (C' := []) (τs := []) (τs' := [])
    (τ := .var "T") (τ' := .bot (.var "T")) hγ rfl ?_ ?_ rfl (by simp [Fresh]) ?_ rfl ?_ ?_
    (fun k hk => by simp at hk) ?_
  · simp [Value.replaceDead, Value.mapOptLifetimes, LftVarConstraint.mapFree]
  · simp [Value.replaceDead, Value.mapOptLifetimes, LftVarConstraint.mapFree]
  · simp [LftVarConstraint.Closed, LftVarConstraint.openBody, LftVarConstraint.openLft,
      LftVarConstraint.ClosedIn]
  · simp [LftVarConstraint.Closed, LftVarConstraint.openBody, LftVarConstraint.openLft,
      LftVarConstraint.ClosedIn]
  · intro c hc
    simp [LftVarConstraint.openFree, LftVarConstraint.openBody, LftVarConstraint.openLft] at hc
  · simp only [List.map_nil, Value.openBody, Value.openLft_nil]
    exact .bot rfl rfl (.var rfl hT) (.refl rfl)

/-- `struct S⟨T : Call⟩ := (fn() → T)` (only its header matters here). -/
def callDecl : TypeDecl :=
  { TypeDecl.default with
    name := "S"
    typeVars := [⟨"T", .covariant⟩]
    call := ["T"] }

/-- **Variance soundness at a `Call` type variable (`WfVariance.substDeclM`) is false**:
    the declared field `fn() → T` is well-formed covariant, every type variable compared in
    the `fnptr` mode is `Call`, `mut_loan ∅ u32 ≤_fnptr ⊥(u32)` (`fnptrBot_deadLoan`), but
    `fn() → mut_loan ∅ u32 ≤ fn() → ⊥(u32)` fails (`not_fnPtr_deadLoan_bot`). -/
theorem wfVariance_substDeclM_false (Δ : TyVarCtx) (Γ : LftCtx) :
    WfVariance DeclCtx.empty .covariant callDecl (.fnPtr 0 [] [] (.var "T")) ∧
    Value.fnVars DeclCtx.empty (.fnPtr 0 [] [] (.var "T")) ⊆ callDecl.callVars ∧
    ¬ SubstDeclStmtM DeclCtx.empty Δ Γ callDecl .regular .covariant
      (.fnPtr 0 [] [] (.var "T")) := by
  refine ⟨?_, ?_, ?_⟩
  · refine .fnPtr (βs := []) rfl (by simp [Fresh]) (fun k hk => by simp at hk) ?_ ?_ ?_
    · exact .var (i := 0) (a := "T") (by simp [callDecl])
        (by simp [Value.openBody, Value.openLft_nil]) rfl Variance.le_refl
    · simp [LftVarConstraint.Closed, LftVarConstraint.openBody, LftVarConstraint.openLft,
        LftVarConstraint.ClosedIn]
    · intro c hc
      simp [LftVarConstraint.openFree, LftVarConstraint.openBody, LftVarConstraint.openLft] at hc
  · intro a ha
    have hm := Value.InFnVars.mem_tyvars ha
    simp [Value.tyvars] at hm
    subst hm
    exact ⟨0, by simp [callDecl], rfl, by decide⟩
  · intro H
    have h := H (αs := []) (αs' := []) (τs := [.mutLoan none tU32]) (τs' := [.bot tU32])
      ?shape ?lft ?var ?ok ?wf ?arity ?ne
    case shape => simp [Value.shape, tU32]
    case lft => intro l hl; simp [callDecl, TypeDecl.default] at hl
    case var =>
      intro j hj _
      have hj0 : j = 0 := by simpa [callDecl, TypeDecl.default] using hj
      subst hj0
      have hm : callDecl.adtMode 0 .regular = .fnptr := by decide
      rw [hm]
      exact .covariant (by
        simpa [callDecl, TypeDecl.default, TypeDecl.tyArg] using
          fnptrBot_deadLoan DeclCtx.empty Δ Γ ∅)
    case ok =>
      refine ⟨⟨emptyDecls_wellFormed, rfl, rfl, ?args, ?args', ?shape', ?cl, ?cl'⟩, ?wf₀, ?wf₁, ?nd⟩
      case args => simp [tU32]
      case args' => simp [tU32]
      case shape' => simp [Value.shape, tU32]
      case cl => simp [tU32, Value.Closed, Value.ClosedIn]
      case cl' => simp [tU32, Value.Closed, Value.ClosedIn]
      case wf₀ => simp [tU32]
      case wf₁ => simp [tU32]
      case nd => simp [callDecl]
    case wf =>
      refine .fnPtr (βs := []) rfl rfl ?_ (by simp) ?_
      · simp [LftVarConstraint.Closed, LftVarConstraint.openBody, LftVarConstraint.openLft,
          LftVarConstraint.ClosedIn]
      · exact .var (a := "T") (by simp [Value.openBody, Value.openLft_nil])
          (by simp [TypeDecl.tyVarCtx, callDecl, TypeDecl.boundTypeVars, TypeDecl.default])
    case arity => simp [Value.ArityOk, Values.ArityOk]
    case ne => simp [Value.noEmptyLifetime]
    cases h with
    | covariant h =>
      simp [Value.substDecl, callDecl, TypeDecl.tyArg, TypeDecl.default,
        TypeDecl.substConstraints, Value.shiftLft, tU32] at h
      exact not_fnPtr_deadLoan_bot h

end BorrowCheck.BC

end
