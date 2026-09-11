module

public import BorrowCheck.LLBCA.Proofs.Sim.Invariant
public import BorrowCheck.LLBCA.ViewUpdate
public import BorrowCheck.LLBCA.Refinement
public import BorrowCheck.LLBCA.Proofs.Sim.BorrowDep
public import BorrowCheck.LLBCA.Proofs.Sim.ViewUpdate
public import BorrowCheck.BC.Proofs.ToShared
public import Mathlib.Data.Set.Finite.Basic

@[expose] public section

namespace BorrowCheck.LLBCA.ViewUpdateCounterexample

private def Γ : BC.LftCtx :=
  ⟨{⟨"a"⟩}, ∅, ∅, by simp, by simp⟩

private def T_d : BC.TypeDecl :=
  { BC.TypeDecl.default with
    lifetimes := [⟨⟨"a"⟩, .covariant⟩]
    constructors := [⟨[]⟩] }

private def D : BC.DeclCtx := ⟨fun _ => some T_d, fun _ => none⟩

private def v : Value := .adt "T" (some 0) false [none] [] []

private def Ω : Env :=
  ⟨[.binding ⟨.named "loan", .tuple []⟩ (.shrLoan true ⟨0⟩ (some ⟨"a"⟩) v),
    .binding ⟨.named "borrow", .tuple []⟩
      (.shrBorrow ⟨0⟩ [] ⟨"a"⟩ (.adt "T" [some ⟨"a"⟩] [])
        (some ⟨"a"⟩) (.adt "T" [some ⟨"a"⟩] []))]⟩

private def viewEnv (τ : BC.Value) : Env :=
  ⟨[.binding ⟨.named "loan", .tuple []⟩ (.shrLoan true ⟨0⟩ (some ⟨"a"⟩) v),
    .binding ⟨.named "borrow", .tuple []⟩
      (.shrBorrow ⟨0⟩ [] ⟨"a"⟩ τ (some ⟨"a"⟩) τ)]⟩

private theorem decls_wf : D.WellFormed := by
  constructor
  · intro T Td hT
    have heq : T_d = Td := Option.some.inj hT
    subst Td
    simp [BC.TypeDecl.WellFormed, BC.TypeDecl.Consistent,
      BC.TypeDecl.WellFormedCtors, BC.TypeDecl.WfVarianceCond,
      BC.TypeDecl.WfMoveable, BC.TypeDecl.WfForgettable,
      BC.TypeDecl.WfLftConstraints, T_d, BC.TypeDecl.default]
  · intro f fd hf
    cases hf

private theorem context_finite :
    (Γ.live : Set Lifetime).Finite ∧ (Γ.frozen : Set Lifetime).Finite ∧
      (Γ.constraints : Set BC.LftConstraint).Finite :=
  ⟨Γ.live.finite_toSet, Γ.frozen.finite_toSet, Γ.constraints.finite_toSet⟩

private theorem context_order {α β : Option Lifetime} (h : BC.LftLe Γ α β) :
    α = some ⟨"a"⟩ → β = some ⟨"a"⟩ := by
  intro hα
  exact BC.LftLe.eq_of_no_outgoing (Γ := Γ)
    (by simp [BC.LftLive, Γ]) (by simp [Γ]) h hα

private theorem adt_wf (α : Option Lifetime) :
    BC.Value.WellFormed D TyVarCtx.empty.toBC (.adt "T" [α] []) := by
  simp [BC.Value.WellFormed, BC.DeclCtx.HasTypeDecl, D, T_d,
    BC.TypeDecl.default]

private theorem value_wf (Α : BC.LftSet) : v.WellFormed D TyVarCtx.empty Γ Α := by
  simp [v, Value.WellFormed, Values.WellFormed,
    BC.DeclCtx.HasTypeDecl, D, T_d, BC.TypeDecl.default,
    BC.TypeDecl.fieldTypes, BC.TypeDecl.ctor]
  exact adt_wf none

private theorem bindings_wf {τ : BC.Value}
    (hτ : BC.Value.WellFormed D TyVarCtx.empty.toBC τ) :
    ∀ b ∈ (viewEnv τ).bindings, b.2.WellFormed D TyVarCtx.empty Γ ∅ := by
  intro b hb
  simp only [viewEnv, Env.bindings, List.filterMap_cons, List.filterMap_nil,
    List.mem_cons, List.not_mem_nil, or_false] at hb
  rcases hb with rfl | rfl
  · exact ⟨by simp, value_wf _⟩
  · exact ⟨BC.LftLe.refl rfl, BC.SharedSubtype.refl rfl, hτ, hτ⟩

private theorem read_value {P : PathElems} {w : Value} (h : Read v P w) :
    P = [] ∧ w = v := by
  cases h with
  | base hP hw => exact ⟨hP, hw⟩
  | fieldAdt hv hi hP hrec =>
      cases hv
      simp at hi
  | var hv hP hrec
  | derefBox hv hP hrec
  | derefMutBorrow hv hP hrec
  | deadMutBorrow hv hP hrec
  | deadShrBorrow hv hP hrec
  | cyclicMutBorrow hv hP hrec
  | virtualMutLoan hv hP hrec
  | fakeMutLoan hv hP hrec
  | bot hv hP hrec
  | shrLoan hv hP hrec
  | fieldTuple hv hi hP hrec => cases hv

private theorem read_borrow {τ₀ τ : BC.Value} {P : PathElems} {w : Value}
    (h : Read
      (.shrBorrow ⟨0⟩ [] ⟨"a"⟩ τ₀ (some ⟨"a"⟩) τ) P w) :
    P = [] ∧ w = .shrBorrow ⟨0⟩ [] ⟨"a"⟩ τ₀ (some ⟨"a"⟩) τ := by
  cases h with
  | base hP hw => exact ⟨hP, hw⟩
  | var hv hP hrec
  | derefBox hv hP hrec
  | derefMutBorrow hv hP hrec
  | deadMutBorrow hv hP hrec
  | deadShrBorrow hv hP hrec
  | cyclicMutBorrow hv hP hrec
  | virtualMutLoan hv hP hrec
  | fakeMutLoan hv hP hrec
  | bot hv hP hrec
  | shrLoan hv hP hrec
  | fieldTuple hv hi hP hrec
  | fieldAdt hv hi hP hrec => cases hv

private theorem read_loan {P : PathElems} {w : Value}
    (h : Read (.shrLoan true ⟨0⟩ (some ⟨"a"⟩) v) P w) :
    (P = [] ∧ w = .shrLoan true ⟨0⟩ (some ⟨"a"⟩) v) ∨
      (P = [.loan] ∧ w = v) := by
  cases h with
  | base hP hw => exact Or.inl ⟨hP, hw⟩
  | shrLoan hv hP hrec =>
      cases hv
      obtain ⟨rfl, rfl⟩ := read_value hrec
      exact Or.inr ⟨hP, rfl⟩
  | var hv hP hrec
  | derefBox hv hP hrec
  | derefMutBorrow hv hP hrec
  | deadMutBorrow hv hP hrec
  | deadShrBorrow hv hP hrec
  | cyclicMutBorrow hv hP hrec
  | virtualMutLoan hv hP hrec
  | fakeMutLoan hv hP hrec
  | bot hv hP hrec
  | fieldTuple hv hi hP hrec
  | fieldAdt hv hi hP hrec => cases hv

private theorem envRead_cases {τ : BC.Value} {π : Path} {w : Value}
    (h : EnvRead (viewEnv τ) π w) :
    (π = ⟨0, []⟩ ∧ w = .shrLoan true ⟨0⟩ (some ⟨"a"⟩) v) ∨
    (π = ⟨0, [.loan]⟩ ∧ w = v) ∨
    (π = ⟨1, []⟩ ∧ w = .shrBorrow ⟨0⟩ [] ⟨"a"⟩ τ (some ⟨"a"⟩) τ) := by
  obtain ⟨i, P⟩ := π
  cases h with
  | base hlook hr =>
      cases i with
      | zero =>
          have heq : some (Value.shrLoan true ⟨0⟩ (some ⟨"a"⟩) v) = _ := hlook
          cases Option.some.inj heq
          rcases read_loan hr with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
          · exact Or.inl ⟨rfl, rfl⟩
          · exact Or.inr (Or.inl ⟨rfl, rfl⟩)
      | succ i =>
          cases i with
          | zero =>
              have heq :
                  some (Value.shrBorrow ⟨0⟩ [] ⟨"a"⟩ τ (some ⟨"a"⟩) τ) = _ := hlook
              cases Option.some.inj heq
              obtain ⟨rfl, rfl⟩ := read_borrow hr
              exact Or.inr (Or.inr ⟨rfl, rfl⟩)
          | succ i => simp [viewEnv, Env.lookup, Env.bindings] at hlook

private theorem view_invariant {τ : BC.Value}
    (hτwf : BC.Value.WellFormed D TyVarCtx.empty.toBC τ)
    (hτlive : BC.Value.AllValidLifetimes Γ τ)
    (hshared : SharedSubtypeVT D TyVarCtx.empty Γ v τ) :
    Env.SimInvariant D TyVarCtx.empty Γ [] (viewEnv τ) := by
  refine ⟨⟨?_, ?_, ?_⟩, ?_⟩
  · rw [Env.consAnonList_nil]
    refine
      { declsWf := decls_wf
        tyVarsWf := TyVarCtx.WellFormed.empty _ _
        bindingsWf := bindings_wf hτwf
        mlToMb := ?_
        mbToMl := ?_
        cmlToCmb := ?_
        cmbToCml := ?_
        loanUnique := ?_
        borrowUnique := ?_
        sbToSl := ?_
        allLive := ?_ }
    · intro π vis ℓ α₀ α τ_f τs hr
      rcases envRead_cases hr with ⟨-, heq⟩ | ⟨-, heq⟩ | ⟨-, heq⟩
      · cases heq
      · cases heq
      · cases heq
    · intro π ℓ α₀ α τ_p w hr
      rcases envRead_cases hr with ⟨-, heq⟩ | ⟨-, heq⟩ | ⟨-, heq⟩
      · cases heq
      · cases heq
      · cases heq
    · intro π vis ℓ α τ_f τs hr
      rcases envRead_cases hr with ⟨-, heq⟩ | ⟨-, heq⟩ | ⟨-, heq⟩
      · cases heq
      · cases heq
      · cases heq
    · intro π ℓ α τ_p τ_c w hr
      rcases envRead_cases hr with ⟨-, heq⟩ | ⟨-, heq⟩ | ⟨-, heq⟩
      · cases heq
      · cases heq
      · cases heq
    · intro π π' ℓ w w' hr hr' hid hid'
      rcases envRead_cases hr with ⟨rfl, rfl⟩ | ⟨-, rfl⟩ | ⟨-, rfl⟩
      · rcases envRead_cases hr' with ⟨rfl, rfl⟩ | ⟨-, rfl⟩ | ⟨-, rfl⟩
        · rfl
        · cases hid'
        · cases hid'
      · cases hid
      · cases hid
    · intro π π' ℓ w w' hr hr' hid hid'
      rcases envRead_cases hr with ⟨-, rfl⟩ | ⟨-, rfl⟩ | ⟨-, rfl⟩
      · cases hid
      · cases hid
      · cases hid
    · intro π ℓ P α₀ τ₀ α τ hr
      rcases envRead_cases hr with ⟨-, heq⟩ | ⟨-, heq⟩ | ⟨-, heq⟩
      · cases heq
      · cases heq
      · cases heq
        refine ⟨⟨0, []⟩, ⟨0, [.loan]⟩, true, some ⟨"a"⟩, v, v,
          EnvRead.base rfl (Read.base rfl rfl), BC.LftLe.refl rfl,
          PlaceEval.base rfl rfl, ?_⟩
        exact hshared
    · intro b hb
      simp only [viewEnv, Env.bindings, List.filterMap_cons, List.filterMap_nil,
        List.mem_cons, List.not_mem_nil, or_false] at hb
      rcases hb with rfl | rfl
      · simp [Value.AllValidLifetimes, Values.AllValidLifetimes,
          BC.LftLiveOpt, BC.LftLive, Γ, v]
      · exact ⟨by simp [BC.LftLive, Γ], hτlive,
          by simp [BC.LftLiveOpt, BC.LftLive, Γ], hτlive⟩
  · intro b w hb hbad
    simp [viewEnv, Env.bindings] at hb
    rcases hb with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · cases hbad
    · cases hbad
  · simp [Env.OuterFramesFrozen, viewEnv, Env.outFrames, Env.bindings]
  · rw [Env.consAnonList_nil]
    intro π vis ℓ α τ_f τs hr
    rcases envRead_cases hr with ⟨-, heq⟩ | ⟨-, heq⟩ | ⟨-, heq⟩
    · cases heq
    · cases heq
    · cases heq

private theorem view_acyclic (τ : BC.Value) : (viewEnv τ).BorrowDepAcyclic := by
  have noEdge : ∀ {ℓ ℓ' n}, DirectBorrowDep (viewEnv τ) ℓ ℓ' n → False := by
    intro ℓ ℓ' n hedge
    cases hedge with
    | borrow hr hid hinner htarget hn
    | loan hr hid hinner htarget hn =>
        rcases envRead_cases hr with ⟨-, rfl⟩ | ⟨-, rfl⟩ | ⟨-, rfl⟩
        · cases hid
        · cases hid
        · cases hid
  have noDep : ∀ {ℓ ℓ' n}, BorrowDep (viewEnv τ) ℓ ℓ' n → False := by
    intro ℓ ℓ' n hdep
    induction hdep with
    | single hedge => exact noEdge hedge
    | trans hn hfirst hsecond ihfirst ihsecond => exact ihfirst
  intro ℓ n hdep
  exact (noDep hdep).elim

private theorem invariant : Env.SimInvariant D TyVarCtx.empty Γ [] Ω := by
  refine view_invariant (adt_wf _) ?_ ?_
  · simp [BC.Value.AllValidLifetimes, BC.Values.AllValidLifetimes,
      BC.LftLiveOpt, BC.LftLive, Γ]
  · exact SharedSubtypeVT.adt rfl rfl rfl
      (BC.Compat.adt rfl rfl rfl (by simp) (by simp))
      rfl (by simp [T_d]) rfl rfl (by simp [T_d, BC.TypeDecl.fieldTypes,
        BC.TypeDecl.ctor])

private theorem acyclic : Ω.BorrowDepAcyclic :=
  view_acyclic (.adt "T" [some ⟨"a"⟩] [])

private theorem header_subtype {Α : BC.LftSet} {α₀ : Option Lifetime}
    {αs : List (Option Lifetime)} {τs : List BC.Value}
    (hdead : BC.LftDead Γ α₀)
    (h : BC.Subtype D TyVarCtx.empty.toBC Γ Α
      (.adt "T" [α₀] []) (.adt "T" αs τs)) :
    ∃ α, αs = [α] ∧ τs = [] ∧ BC.LftDead Γ α := by
  have hs := h.toShared decls_wf (adt_wf α₀)
  cases hs with
  | refl heq =>
      cases heq
      exact ⟨α₀, rfl, rfl, hdead⟩
  | adt hv hw hd hlenα hlft hlenτ hty =>
      cases hv
      cases hw
      have hd' : T_d = _ := Option.some.inj hd
      cases hd'
      have hnil : τs = [] := by simpa using hlenτ.symm
      subst τs
      cases αs with
      | nil => cases hlenα
      | cons α αs =>
          have hnil : αs = [] := by simpa using hlenα.symm
          subst αs
          have hle : BC.LftLe Γ α α₀ := hlft 0 (by simp)
          exact ⟨α, rfl, rfl, BC.LftDead.leDead hdead hle⟩
  | mutBorrow hv hw hge hc hs
  | shrBorrow hv hw hge hs
  | mutLoan hv hw hle hs
  | shrLoan hv hw hs
  | box hv hw hs
  | tuple hv hw hlen hs
  | mutLoanDeadLeft hv hw hdead hs
  | shrLoanLeft hv hw hs
  | cons hv hw hhead hlen hs
  | consAdt hv hw hd hhead hn hf hlen hs => cases hv
  | bot hv hw hc
  | mutBorrowDeadRight hw hdead hc
  | shrBorrowDeadRight hw hdead hc
  | mutLoanRight hv hw hs
  | shrLoanRight hv hw hs
  | adtStruct hv hw hd hn hhead hf hlen hs => cases hw

/- Track dead phantom parameters through arbitrary transitive subtyping and
   loan wrappers. Concrete mutable loans cannot be manufactured from this
   value. Virtual mutable loans retain live current lifetimes, so they cannot
   be eliminated to expose an unrelated stored future header. -/
private def SafeHeader : Value → Prop
  | .adt T _ _ αs τs _ =>
      T = "T" → ∃ α, αs = [α] ∧ τs = [] ∧ BC.LftDead Γ α
  | .shrLoan _ _ _ w => SafeHeader w
  | .fakeMutLoan _ w => SafeHeader w
  | .mutLoan .. => False
  | .cyclicMutLoan .. => False
  | .virtualMutLoan _ α .. => BC.LftLive Γ α
  | _ => True

private theorem subtype_safe {Α : BC.LftSet} {Λ : Finset LoanId} {w w' : Value}
    (h : Subtype D TyVarCtx.empty Γ Α Λ w w') :
    SafeHeader w → SafeHeader w' := by
  apply Subtype.rec (t := h)
    (motive_1 := fun _ _ w w' _ => SafeHeader w → SafeHeader w')
    (motive_2 := fun _ _ _ _ => True)
  case refl =>
    intros
    subst_vars
    assumption
  case transRule =>
    intro Α Λ w₀ w₁ w₂ h₀ h₁ ih₀ ih₁ hsafe
    exact ih₁ (ih₀ hsafe)
  case mutBorrow => intros; subst_vars; trivial
  case cyclicMutBorrow => intros; subst_vars; trivial
  case deadMutBorrow => intros; subst_vars; trivial
  case shrBorrow => intros; subst_vars; trivial
  case deadShrBorrow => intros; subst_vars; trivial
  case mutLoan => intros; subst_vars; assumption
  case cyclicMutLoan => intros; subst_vars; assumption
  case virtualMutLoan =>
    intros
    subst_vars
    exact (by assumption : BC.LftLe Γ (some _) (some _)).live
      (by assumption)
  case fakeMutLoan =>
    intros
    subst_vars
    apply (by assumption : SafeHeader _ → SafeHeader _)
    assumption
  case virtualMutLoanDeadLeft =>
    intros
    subst_vars
    have hdead := (by assumption : BC.LftDead Γ (some _))
    exact (hdead.not_live
      (by assumption)).elim
  case fakeMutLoanDeadLeft =>
    intros
    subst_vars
    apply (by assumption : SafeHeader _ → SafeHeader _)
    assumption
  case shrLoan =>
    intros
    subst_vars
    apply (by assumption : SafeHeader _ → SafeHeader _)
    assumption
  case shrLoanDeadLeft =>
    intros
    subst_vars
    apply (by assumption : SafeHeader _ → SafeHeader _)
    assumption
  case box => intros; subst_vars; trivial
  case tuple => intros; subst_vars; trivial
  case adt =>
    intro Α Λ w w' T n cons cons' αs αs' τs τs' vs vs'
      hv hw hhead hlen hfields ih htyped hidx hsafe
    subst w
    subst w'
    intro hT
    subst T
    obtain ⟨α, rfl, rfl, hdead⟩ := hsafe rfl
    exact header_subtype hdead hhead
  case bot => intros; subst_vars; trivial
  case botBotEmpty => intros; subst_vars; trivial
  case botBotValue => intros; subst_vars; trivial
  case mutBorrowDeadRight => intros; subst_vars; trivial
  case shrBorrowDeadRight => intros; subst_vars; trivial
  case virtualMutLoanRight =>
    intros
    subst_vars
    change BC.LftLive Γ _
    assumption
  case fakeMutLoanRight =>
    intros
    subst_vars
    apply (by assumption : SafeHeader _ → SafeHeader _)
    assumption
  case shrLoanRight =>
    intros
    subst_vars
    apply (by assumption : SafeHeader _ → SafeHeader _)
    assumption
  case lit => intros; trivial
  case var => intros; trivial
  case tuple => intros; trivial
  case mutBorrow => intros; trivial
  case deadMutBorrow => intros; trivial
  case mutLoan => intros; trivial
  case cyclicMutLoan => intros; trivial
  case cyclicMutBorrow => intros; trivial
  case virtualMutLoan => intros; trivial
  case fakeMutLoan => intros; trivial
  case shrLoan => intros; trivial
  case shrBorrow => intros; trivial
  case deadShrBorrow => intros; trivial
  case box => intros; trivial
  case bot => intros; trivial
  case adt => intros; trivial

private theorem no_conversion (w : Value) (hsafe : SafeHeader w) :
    w.toBC ≠ .cons "T" 0 [some ⟨"a"⟩] [] [] := by
  cases w with
  | shrLoan vis ℓ α w =>
      cases vis with
      | false => simpa only [Value.toBC] using no_conversion w hsafe
      | true => simp [Value.toBC]
  | mutLoan vis ℓ α₀ α τ_f τs => exact hsafe.elim
  | cyclicMutLoan vis ℓ α τ_f τs => exact hsafe.elim
  | adt T n cons αs τs vs =>
      cases n with
      | none => simp [Value.toBC]
      | some n =>
          cases cons with
          | false => simp [Value.toBC]
          | true =>
              intro heq
              simp only [Value.toBC] at heq
              injection heq with hT hn hα hτ hvs
              subst T
              obtain ⟨α, hα', -, hdead⟩ := hsafe rfl
              have heq : α = some ⟨"a"⟩ := List.cons.inj (hα'.symm.trans hα) |>.1
              subst α
              exact hdead.not_live (by simp [BC.LftLive, Γ])
  | lit l => simp [Value.toBC, BC.Literal.Val.toType]
  | var name w => simp [Value.toBC]
  | tuple vs => simp [Value.toBC]
  | mutBorrow ℓ α₀ α τ_p w => simp [Value.toBC]
  | deadMutBorrow α τ_p τ_c w => simp [Value.toBC]
  | cyclicMutBorrow ℓ α τ_p τ_c w => simp [Value.toBC]
  | virtualMutLoan α₀ α w τ_f τs => simp [Value.toBC]
  | fakeMutLoan α w => simp [Value.toBC]
  | shrBorrow ℓ P α₀ τ₀ α τ => simp [Value.toBC]
  | deadShrBorrow α τ w => simp [Value.toBC]
  | box w => simp [Value.toBC]
  | bot w τ => simp [Value.toBC]
termination_by w

/-- Legacy exact-conversion obstruction: ordinary widening cannot make the
    nullary value's dead phantom argument live. Independent shared views do
    not require this conversion. -/
private theorem no_widening {w : Value}
    (hsub : Subtype D TyVarCtx.empty Γ ∅ Ω.loanSet v w)
    (hto : ToBC w (.cons "T" 0 [some ⟨"a"⟩] [] [])) : False :=
  no_conversion w (subtype_safe hsub (fun _ => ⟨none, rfl, rfl, .empty⟩)) hto.toBC_eq

private def Ω_c : BC.Env :=
  Ω.toBC.update 1 (.shrBorrow (some ⟨"a"⟩) (.cons "T" 0 [some ⟨"a"⟩] [] []))

private theorem access :
    BC.EnvAccess Γ Ω.toBC ⟨"borrow", [.deref]⟩ .immut
      (.adt "T" [some ⟨"a"⟩] []) ⟨1, [.deref]⟩ :=
  .base rfl rfl (.derefSharedBorrow (by simp only [Value.toBC]; rfl) rfl rfl (Or.inl rfl)
    (.base rfl rfl rfl)) rfl

private theorem place :
    Place Γ Ω ⟨"borrow", [.deref]⟩ .immut v ⟨0, [.loan]⟩ :=
  .base rfl rfl (.derefShrBorrow rfl
    (EnvRead.base (π := ⟨0, []⟩) rfl (Read.base rfl rfl)) rfl
    (Or.inl rfl) (.base rfl rfl))

private theorem write :
    BC.EnvWrite Ω.toBC ⟨1, [.deref]⟩
      (.cons "T" 0 [some ⟨"a"⟩] [] []) Ω_c :=
  .base rfl (.derefShrBorrow (by simp only [Value.toBC]; rfl) rfl rfl
    (.base rfl rfl)) rfl

private theorem bc_write_nil {τ τ_n τ' : BC.Value} (h : BC.Write τ [] τ_n τ') :
    τ' = τ_n := by
  cases h with
  | base hP hτ => exact hτ
  | derefBox hv hP hout hinner
  | derefMutBorrow hv hP hout hinner
  | derefShrBorrow hv hP hout hinner
  | mutLoan hv hP hout hinner
  | shrLoan hv hP hout hinner
  | fieldTuple hv hi hP hout hinner
  | fieldCons hv hi hP hout hinner => cases hP

private theorem value_write_nil {w w_n w' : Value} (h : Write w [] w_n w') :
    w' = w_n := by
  cases h with
  | base hP hw => exact hw
  | var hv hP hout hinner
  | derefBox hv hP hout hinner
  | derefMutBorrow hv hP hout hinner
  | deadMutBorrow hv hP hout hinner
  | deadShrBorrow hv hP hout hinner
  | cyclicMutBorrow hv hP hout hinner
  | virtualMutLoan hv hP hout hinner
  | fakeMutLoan hv hP hout hinner
  | bot hv hP hout hinner
  | shrLoan hv hP hout hinner
  | fieldTuple hv hi hP hout hinner
  | fieldAdt hv hi hP hout hinner => cases hP

private theorem access_adt_nil {τ : BC.Value} {Pi : BC.PathElems}
    (h : BC.Access Γ (.adt "T" [some ⟨"a"⟩] []) [] .immut τ Pi) :
    Pi = [] := by
  cases h with
  | base hP hτ hPi => exact hPi
  | derefBox hv hP hPi hinner
  | derefMutBorrow hv hP hPi hk hinner
  | derefSharedBorrow hv hP hPi hk hinner
  | enterMutableLoan hv hd hP hPi hinner
  | enterSharedLoan hv hk hP hPi hinner
  | fieldTuple hv hi hP hPi hinner
  | fieldCons hv hi hP hPi hinner => cases hv

/-- The same finite phantom example admits a view-only update. The concrete
    value stays unchanged, both output invariants hold, and its exact
    conversion to the constructor view remains impossible. -/
private theorem separated_update :
    ∃ Ω_l : Env,
      Subtype D TyVarCtx.empty Γ ∅ Ω.loanSet v v ∧
      SharedSubtypeVT D TyVarCtx.empty Γ v (.cons "T" 0 [some ⟨"a"⟩] [] []) ∧
      UpdateViewPlace D TyVarCtx.empty Γ Ω ⟨"borrow", [.deref]⟩
        (.cons "T" 0 [some ⟨"a"⟩] [] []) Ω_l ∧
      Ω_l.toBC = Ω_c ∧
      (¬ ToBC v (.cons "T" 0 [some ⟨"a"⟩] [] [])) ∧
      Env.SimInvariant D TyVarCtx.empty Γ [] Ω_l ∧ Ω_l.BorrowDepAcyclic := by
  have hshared : SharedSubtypeVT D TyVarCtx.empty Γ v
      (.cons "T" 0 [some ⟨"a"⟩] [] []) :=
    .cons rfl rfl (BC.Compat.adt rfl rfl rfl (by simp) (by simp))
      rfl (by simp)
  refine ⟨viewEnv (.cons "T" 0 [some ⟨"a"⟩] [] []), .refl rfl, hshared,
    ?_, ?_, no_widening (.refl rfl), ?_, view_acyclic _⟩
  · refine .place (v' := .shrBorrow ⟨0⟩ [] ⟨"a"⟩
      (.cons "T" 0 [some ⟨"a"⟩] [] []) (some ⟨"a"⟩)
      (.cons "T" 0 [some ⟨"a"⟩] [] [])) rfl rfl
      (.derefShrBorrow rfl rfl (by simp) (.base rfl rfl rfl) (.base rfl rfl)
        ?_ (.refl rfl) rfl)
      (.base rfl (.base rfl rfl) (by simp [Ω, viewEnv, Env.update, Env.updateElems]))
    exact .consAdt rfl rfl rfl (.refl rfl) (by simp [T_d]) rfl rfl (by simp)
  · simp [Ω, viewEnv, Ω_c, Env.toBC, Env.curFrame,
      Env.bindings, bindingsToBC, BC.Env.update, Value.toBC]
  · refine view_invariant ?_ ?_ hshared
    · simp [BC.Value.WellFormed, BC.DeclCtx.HasTypeDecl, D, T_d,
        BC.TypeDecl.default, BC.TypeDecl.fieldTypes, BC.TypeDecl.ctor]
    · simp [BC.Value.AllValidLifetimes, BC.Values.AllValidLifetimes,
        BC.LftLiveOpt, BC.LftLive, Γ]

private def preparedEnv : Env :=
  ⟨[.binding ⟨.named "loan", .tuple []⟩ (.shrLoan true ⟨0⟩ (some ⟨"a"⟩) v),
    .binding ⟨.named "borrow", .tuple []⟩
      (.shrBorrow ⟨0⟩ [] ⟨"a"⟩ (.cons "T" 0 [some ⟨"a"⟩] [] [])
        (some ⟨"a"⟩) (.adt "T" [some ⟨"a"⟩] []))]⟩

private theorem checked_borrow {Ω_s : Env} {old : Value} {τ₀ τ : BC.Value}
    (hget : Ω_s.bindings[1]? = some (⟨.named "borrow", .tuple []⟩, old))
    (hbelow : 1 < Ω_s.curFrame.bindings.length)
    (hloan : EnvRead Ω_s ⟨0, []⟩ (.shrLoan true ⟨0⟩ (some ⟨"a"⟩) v))
    (hwf₀ : τ₀.WellFormed D TyVarCtx.empty.toBC)
    (hwf : τ.WellFormed D TyVarCtx.empty.toBC)
    (hlive₀ : τ₀.AllValidLifetimes Γ) (hlive : τ.AllValidLifetimes Γ)
    (hsub : BC.SharedSubtype D TyVarCtx.empty.toBC Γ τ₀ τ)
    (hshared : SharedSubtypeVT D TyVarCtx.empty Γ v τ₀) :
    CheckBinding D TyVarCtx.empty Γ Ω_s 1
      (.shrBorrow ⟨0⟩ [] ⟨"a"⟩ τ₀ (some ⟨"a"⟩) τ) := by
  refine ⟨⟨.named "borrow", .tuple []⟩, old, hget,
    ⟨.refl rfl, hsub, hwf₀, hwf⟩, ?_, ?_, ?_, ?_, ?_⟩
  · exact ⟨by simp [BC.LftLive, Γ], hlive₀,
      by simp [BC.LftLiveOpt, BC.LftLive, Γ], hlive⟩
  · intro Q ℓ α₀ α τ_p v_c hr
    obtain ⟨hp, heq⟩ := read_borrow hr
    cases heq
  · intro Q ℓ P α₀ σ₀ α σ hr
    obtain ⟨hp, heq⟩ := read_borrow hr
    cases heq
    exact ⟨⟨0, []⟩, ⟨0, [.loan]⟩, true, some ⟨"a"⟩, v, v,
      hloan, .refl rfl, .base rfl rfl, hshared⟩
  · intro h
    cases h
  · intro h
    exact (Nat.not_le_of_gt hbelow h).elim

private theorem checked_separated_update :
    Refine D TyVarCtx.empty Γ Ω (viewEnv (.cons "T" 0 [some ⟨"a"⟩] [] [])) ∧
      Env.SimInvariant D TyVarCtx.empty Γ []
        (viewEnv (.cons "T" 0 [some ⟨"a"⟩] [] [])) ∧
      (viewEnv (.cons "T" 0 [some ⟨"a"⟩] [] [])).BorrowDepAcyclic ∧
      (viewEnv (.cons "T" 0 [some ⟨"a"⟩] [] [])).toBC = Ω_c := by
  let τ_c := BC.Value.cons "T" 0 [some ⟨"a"⟩] [] []
  let τ_a := BC.Value.adt "T" [some ⟨"a"⟩] []
  have hwf_c : τ_c.WellFormed D TyVarCtx.empty.toBC := by
    simp [τ_c, BC.Value.WellFormed, BC.DeclCtx.HasTypeDecl, D, T_d,
      BC.TypeDecl.default, BC.TypeDecl.fieldTypes, BC.TypeDecl.ctor]
  have hwf_a : τ_a.WellFormed D TyVarCtx.empty.toBC := by
    simp [τ_a, BC.Value.WellFormed, BC.DeclCtx.HasTypeDecl, D, T_d, BC.TypeDecl.default]
  have hlive_c : τ_c.AllValidLifetimes Γ := by
    simp [τ_c, BC.Value.AllValidLifetimes, BC.Values.AllValidLifetimes,
      BC.LftLiveOpt, BC.LftLive, Γ]
  have hlive_a : τ_a.AllValidLifetimes Γ := by
    simp [τ_a, BC.Value.AllValidLifetimes, BC.Values.AllValidLifetimes,
      BC.LftLiveOpt, BC.LftLive, Γ]
  have hsub : BC.SharedSubtype D TyVarCtx.empty.toBC Γ τ_c τ_a :=
    .consAdt rfl rfl rfl (.refl rfl) (by simp [T_d]) rfl rfl (by simp)
  have hshared : SharedSubtypeVT D TyVarCtx.empty Γ v τ_c :=
    .cons rfl rfl (BC.Compat.adt rfl rfl rfl (by simp) (by simp)) rfl (by simp)
  have hc₁ : CheckBinding D TyVarCtx.empty Γ Ω 1
      (.shrBorrow ⟨0⟩ [] ⟨"a"⟩ τ_c (some ⟨"a"⟩) τ_a) :=
    checked_borrow rfl (by simp [Ω, Env.curFrame, Env.bindings])
      (.base rfl (.base rfl rfl)) hwf_c hwf_a hlive_c hlive_a hsub hshared
  have hc₂ : CheckBinding D TyVarCtx.empty Γ preparedEnv 1
      (.shrBorrow ⟨0⟩ [] ⟨"a"⟩ τ_c (some ⟨"a"⟩) τ_c) :=
    checked_borrow rfl (by simp [preparedEnv, Env.curFrame, Env.bindings])
      (.base rfl (.base rfl rfl)) hwf_c hwf_c hlive_c hlive_c (.refl rfl) hshared
  have hi : DirectRefine D TyVarCtx.empty Γ Ω preparedEnv :=
    .initial (i := 1) rfl (.base rfl rfl) hsub hsub (.base rfl rfl) hc₁
      (.base rfl (.base rfl rfl)
        (by simp [Ω, preparedEnv, τ_c, Env.update, Env.updateElems]))
  have hc : DirectRefine D TyVarCtx.empty Γ preparedEnv (viewEnv τ_c) :=
    .current (i := 1) (Pi := []) rfl rfl (by simp) (.refl rfl) hsub (.base rfl rfl) hc₂
      (.base rfl (.base rfl rfl)
        (by simp [preparedEnv, viewEnv, τ_c, Env.update, Env.updateElems]))
  refine ⟨.step hi (.step hc (.refl rfl)), view_invariant hwf_c hlive_c hshared,
    view_acyclic _, ?_⟩
  simp [Ω, viewEnv, Ω_c, Env.toBC, Env.curFrame,
    Env.bindings, bindingsToBC, BC.Env.update, Value.toBC]

private theorem general_separated_update :
    Refine D TyVarCtx.empty Γ Ω (viewEnv (.cons "T" 0 [some ⟨"a"⟩] [] [])) ∧
      Env.SimInvariant D TyVarCtx.empty Γ []
        (viewEnv (.cons "T" 0 [some ⟨"a"⟩] [] [])) ∧
      (viewEnv (.cons "T" 0 [some ⟨"a"⟩] [] [])).BorrowDepAcyclic ∧
      (viewEnv (.cons "T" 0 [some ⟨"a"⟩] [] [])).toBC = Ω_c := by
  have hp : PlaceEval Γ Ω ⟨1, []⟩
      (.shrBorrow ⟨0⟩ [] ⟨"a"⟩ (.adt "T" [some ⟨"a"⟩] [])
        (some ⟨"a"⟩) (.adt "T" [some ⟨"a"⟩] []))
      [.deref] .immut v ⟨0, [.loan]⟩ :=
    .derefShrBorrow rfl (.base (π := ⟨0, []⟩) rfl (.base rfl rfl)) rfl
      (Or.inl rfl) (.base rfl rfl)
  have hout := shared_root_constructor_refines invariant acyclic
    (i := 1) (x := "borrow") rfl rfl (by simp) (T_d := T_d) rfl (by simp [T_d]) hp
  have hresult :
      Refine D TyVarCtx.empty Γ Ω (viewEnv (.cons "T" 0 [some ⟨"a"⟩] [] [])) ∧
      Env.SimInvariant D TyVarCtx.empty Γ []
        (viewEnv (.cons "T" 0 [some ⟨"a"⟩] [] [])) ∧
      (viewEnv (.cons "T" 0 [some ⟨"a"⟩] [] [])).BorrowDepAcyclic := by
    simpa only [Ω, viewEnv, Env.update, Env.updateElems,
      BC.TypeDecl.fieldTypes, BC.TypeDecl.ctor, T_d, List.getElem?_cons_zero,
      Option.getD_some, List.map_nil] using hout
  refine ⟨hresult.1, hresult.2.1, hresult.2.2, ?_⟩
  simp [Ω, viewEnv, Ω_c, Env.toBC, Env.curFrame,
    Env.bindings, bindingsToBC, BC.Env.update, Value.toBC]

/-- Checked refinement succeeds for the finite phantom example while the
    historical ordinary exact-conversion requirement remains impossible. -/
theorem checked_separation_regression :
    ∃ (D : BC.DeclCtx) (Δ : TyVarCtx) (Γ : BC.LftCtx)
      (Ω Ω_l : Env) (Ω_c : BC.Env) (π : BC.Path) (v : Value) (τ_n : BC.Value),
      (Γ.live : Set Lifetime).Finite ∧ (Γ.frozen : Set Lifetime).Finite ∧
      (Γ.constraints : Set BC.LftConstraint).Finite ∧
      D.WellFormed ∧ Env.SimInvariant D Δ Γ [] Ω ∧ Ω.BorrowDepAcyclic ∧
      (¬ ∃ w, Subtype D Δ Γ ∅ Ω.loanSet v w ∧ ToBC w τ_n) ∧
      SharedSubtypeVT D Δ Γ v τ_n ∧ BC.EnvWrite Ω.toBC π τ_n Ω_c ∧
      Refine D Δ Γ Ω Ω_l ∧ Ω_l.toBC = Ω_c ∧
      Env.SimInvariant D Δ Γ [] Ω_l ∧ Ω_l.BorrowDepAcyclic := by
  refine ⟨D, TyVarCtx.empty, Γ, Ω, viewEnv (.cons "T" 0 [some ⟨"a"⟩] [] []),
    Ω_c, ⟨1, [.deref]⟩, v, .cons "T" 0 [some ⟨"a"⟩] [] [],
    context_finite.1, context_finite.2.1,
    context_finite.2.2, decls_wf, invariant, acyclic, ?_, ?_,
    write, general_separated_update.1, general_separated_update.2.2.2,
    general_separated_update.2.1,
    general_separated_update.2.2.1⟩
  · rintro ⟨w, hs, ht⟩
    exact no_widening hs ht
  · exact .cons rfl rfl (BC.Compat.adt rfl rfl rfl (by simp) (by simp)) rfl (by simp)

/-- A finite, fully well-formed instance where the legacy shared update succeeds
    and preserves the full output invariant and acyclicity, despite the legacy
    exact-conversion widening obstruction. -/
theorem separation_regression :
    ∃ (D : BC.DeclCtx) (Δ : TyVarCtx) (Γ : BC.LftCtx)
      (Ω : Env) (Ω_c : BC.Env) (p : BC.Place) (v : Value) (τ_n : BC.Value),
      (Γ.live : Set Lifetime).Finite ∧ (Γ.frozen : Set Lifetime).Finite ∧
      (Γ.constraints : Set BC.LftConstraint).Finite ∧
      D.WellFormed ∧ Env.SimInvariant D Δ Γ [] Ω ∧ Ω.BorrowDepAcyclic ∧
      (¬ ∃ w, Subtype D Δ Γ ∅ Ω.loanSet v w ∧ ToBC w τ_n) ∧
      ∃ Ω_l : Env,
        Subtype D Δ Γ ∅ Ω.loanSet v v ∧
        SharedSubtypeVT D Δ Γ v τ_n ∧
        UpdateViewPlace D Δ Γ Ω p τ_n Ω_l ∧ Ω_l.toBC = Ω_c ∧
        Env.SimInvariant D Δ Γ [] Ω_l ∧ Ω_l.BorrowDepAcyclic := by
  refine ⟨D, TyVarCtx.empty, Γ, Ω, Ω_c, ⟨"borrow", [.deref]⟩, v,
    .cons "T" 0 [some ⟨"a"⟩] [] [], context_finite.1, context_finite.2.1,
    context_finite.2.2, decls_wf, invariant, acyclic, ?_, ?_⟩
  · rintro ⟨w, hsub, hto⟩
    exact no_widening hsub hto
  · obtain ⟨Ω_l, hsub, hshared, hupd, heq, -, hinv, hacyc⟩ := separated_update
    exact ⟨Ω_l, hsub, hshared, hupd, heq, hinv, hacyc⟩

/-- Legacy exact-conversion widening is false under the full finite invariant.

    All three fields of its singleton lifetime context are finite.
    The witness uses a nullary ADT with one covariant phantom lifetime. Shared
    ADT views require compatible headers, so the live shared borrow can expose
    `T<some a>` while its loan contains `T<none>`. Requiring the widened value
    itself to convert to BC's constructor write forces `T.C₀<some a>`. Ordinary
    value subtyping cannot make that phantom lifetime live.

    This preserves the obstruction to the former `matchPlace_widening`
    scaffold. It does not refute the approved update or statement rules:
    `separated_update` exhibits their new value/view separation. No admitted
    simulation theorem is imported or used. -/
theorem counterexample :
    ∃ (D : BC.DeclCtx) (Δ : TyVarCtx) (Γ : BC.LftCtx)
      (Ω : Env) (Ω_c : BC.Env) (p : BC.Place) (τ_p : BC.Value) (π : BC.Path)
      (T : String) (T_d : BC.TypeDecl) (c : Nat) (cons : Bool)
      (αs αs₀ : List (Option Lifetime)) (τs τs₀ : List BC.Value)
      (vs : List Value) (π_v : Path),
      (Γ.live : Set Lifetime).Finite ∧ (Γ.frozen : Set Lifetime).Finite ∧
      (Γ.constraints : Set BC.LftConstraint).Finite ∧
      D.WellFormed ∧
      Env.SimInvariant D Δ Γ [] Ω ∧
      Ω.BorrowDepAcyclic ∧
      BC.EnvAccess Γ Ω.toBC p .immut τ_p π ∧
      BC.Subtype D Δ.toBC Γ ∅ τ_p (.adt T αs τs) ∧
      D.HasTypeDecl T T_d ∧
      Place Γ Ω p .immut (.adt T (some c) cons αs₀ τs₀ vs) π_v ∧
      BC.EnvWrite Ω.toBC π (.cons T c αs τs (T_d.fieldTypes c αs τs)) Ω_c ∧
      ¬ ∃ v' : Value,
        Subtype D Δ Γ ∅ Ω.loanSet (.adt T (some c) cons αs₀ τs₀ vs) v' ∧
        ToBC v' (.cons T c αs τs (T_d.fieldTypes c αs τs)) := by
  refine ⟨D, TyVarCtx.empty, Γ, Ω, Ω_c, ⟨"borrow", [.deref]⟩,
    .adt "T" [some ⟨"a"⟩] [], ⟨1, [.deref]⟩, "T", T_d, 0, false,
    [some ⟨"a"⟩], [none], [], [], [], ⟨0, [.loan]⟩,
    context_finite.1, context_finite.2.1, context_finite.2.2,
    decls_wf, invariant, acyclic, access, BC.Subtype.refl rfl,
    rfl, place, write, ?_⟩
  rintro ⟨w, hsub, hto⟩
  exact no_widening hsub hto

end BorrowCheck.LLBCA.ViewUpdateCounterexample
