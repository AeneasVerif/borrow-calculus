module

public import BorrowCheck.LLBCA.Proofs.Sim.Refinement
public import BorrowCheck.LLBCA.Proofs.Sim.CyclicFutureCandidate
public import BorrowCheck.LLBCA.Proofs.Sim.FixedSuffixRefinement
public import BorrowCheck.LLBCA.Proofs.Sim.LegacyRefinement
public import BorrowCheck.LLBCA.Proofs.Sim.InitialViewsPlace
public import BorrowCheck.LLBCA.Proofs.Sim.TypeInversion
public import BorrowCheck.LLBCA.Proofs.Sim.Contracts
public import BorrowCheck.LLBCA.Proofs.Sim.PlaceAgreement
public import Mathlib.Data.Set.Finite.Basic

@[expose] public section

namespace BorrowCheck.LLBCA.ViewUpdateCyclicFieldCounterexample

/- The runtime graph is finite. Its CML occurs inside its matching CMB, behind
   one box dereference, so the self dependency has positive distance. Evaluation
   can follow that cycle, but shared typing of the enclosing ADT must type the
   boxed CML itself. Legacy three-generator refinement cannot change its enclosing
   retained payload; checked cyclic refinement repairs that historical gap. -/
private def Γ : BC.LftCtx :=
  ⟨{⟨"a"⟩}, ∅, ∅, by simp, by simp⟩
private def T_d : BC.TypeDecl :=
  { BC.TypeDecl.default with constructors := [⟨[.box (.adt "T" [] [])]⟩, ⟨[]⟩] }
private def D : BC.DeclCtx :=
  ⟨fun T => if T = "T" then some T_d else none, fun _ => none⟩
private def δ : BC.Value := .adt "T" [] []
private def σ : BC.Value := .cons "T" 0 [] [] [.box δ]
private def τ_f : BC.Value := .shrLoan (some ⟨"a"⟩) δ
private def loan : Value := .cyclicMutLoan true ⟨0⟩ none τ_f []
private def node : Value := .adt "T" (some 0) false [] [] [.box loan]
private def payload : Value := .shrLoan true ⟨1⟩ (some ⟨"a"⟩) node
private def cycle : Value := .cyclicMutBorrow ⟨0⟩ none τ_f τ_f payload
private def borrow : Value := .shrBorrow ⟨1⟩ [] ⟨"a"⟩ σ (some ⟨"a"⟩) σ
private def Ω : Env :=
  ⟨[.binding ⟨.named "cycle", .tuple []⟩ cycle,
    .binding ⟨.named "borrow", .tuple []⟩ borrow]⟩
private def p : BC.Place := ⟨"borrow", [.deref, .field 0, .deref]⟩
private def σ' : BC.Value := .cons "T" 0 [] [] [.box σ]

private theorem has_decl : D.HasTypeDecl "T" T_d := by
  simp [BC.DeclCtx.HasTypeDecl, D]

private theorem decls_wf : D.WellFormed := by
  constructor
  · intro T Td hT
    have heq : T = "T" ∧ Td = T_d := by
      change (if T = "T" then some T_d else none) = some Td at hT
      split at hT
      · exact ⟨by assumption, (Option.some.inj hT).symm⟩
      · cases hT
    rcases heq with ⟨rfl, rfl⟩
    simp [BC.TypeDecl.WellFormed, BC.TypeDecl.Consistent,
      BC.TypeDecl.WellFormedCtors, BC.TypeDecl.WfVarianceCond,
      BC.TypeDecl.WfMoveable, BC.TypeDecl.WfForgettable,
      BC.TypeDecl.WfLftConstraints, T_d, BC.TypeDecl.default,
      BC.Value.allLifetimes, BC.Value.typeVars, BC.Value.noEmptyLifetime,
      BC.Value.WellFormed, BC.DeclCtx.HasTypeDecl, D,
      BC.WfEndable, BC.WfEndablesSel]
    exact .box rfl (.adt rfl has_decl (by simp [T_d, BC.TypeDecl.default])
      (by simp) (by simp [T_d, BC.TypeDecl.default]) (by simp))
  · intro f fd hf
    cases hf

private theorem context_order {α β : Option Lifetime} (h : BC.LftLe Γ α β) :
    α = some ⟨"a"⟩ → β = some ⟨"a"⟩ := by
  intro hα
  exact BC.LftLe.eq_of_no_outgoing (Γ := Γ)
    (by simp [BC.LftLive, Γ]) (by simp [Γ]) h hα

private theorem context_finite :
    (Γ.live : Set Lifetime).Finite ∧ (Γ.frozen : Set Lifetime).Finite ∧
      (Γ.constraints : Set BC.LftConstraint).Finite :=
  ⟨Γ.live.finite_toSet, Γ.frozen.finite_toSet, Γ.constraints.finite_toSet⟩

private theorem δ_wf (Δ : BC.TyVarCtx) : δ.WellFormed D Δ := by
  simp [δ, BC.Value.WellFormed, BC.DeclCtx.HasTypeDecl, D, T_d, BC.TypeDecl.default]

private theorem σ_wf (Δ : BC.TyVarCtx) : σ.WellFormed D Δ := by
  simp [σ, δ, BC.Value.WellFormed, BC.DeclCtx.HasTypeDecl,
    D, T_d, BC.TypeDecl.default, BC.TypeDecl.ctor, BC.TypeDecl.fieldTypes,
    BC.Value.substDecl]
  exact .refl rfl

private theorem future_wf (Δ : BC.TyVarCtx) : τ_f.WellFormed D Δ := by
  simpa only [τ_f, BC.Value.WellFormed] using δ_wf Δ

private theorem loan_wf (Α : BC.LftSet) (allow : Bool) :
    loan.WellFormed D TyVarCtx.empty Γ Α allow :=
  ⟨by simp, trivial, future_wf _, by simp⟩

private theorem loan_typed :
    HasType D TyVarCtx.empty Γ {some ⟨"a"⟩} loan δ := by
  refine ⟨.mutLoan none τ_f, .cyclicMutLoanVisible rfl rfl, ?_⟩
  exact .mutLoanDeadLeft rfl rfl .empty
    (.shrLoanSubsumed (α := some ⟨"a"⟩) rfl rfl
      (show some ⟨"a"⟩ ∈ ({some ⟨"a"⟩} : BC.LftSet) by simp) (.refl rfl) (.refl rfl))

private theorem node_wf : node.WellFormed D TyVarCtx.empty Γ {some ⟨"a"⟩} true := by
  refine ⟨⟨T_d, has_decl, rfl, rfl, 0, rfl, by decide, ?_⟩,
    ⟨loan_wf {some ⟨"a"⟩} true, trivial⟩, δ_wf _⟩
  intro τf hτf
  have hfields : τf = [.box δ] := by
    simpa [T_d, BC.TypeDecl.default, BC.TypeDecl.fieldTypes, BC.TypeDecl.ctor,
      BC.Value.substDecl, δ] using hτf.symm
  rw [hfields]
  refine ⟨rfl, ?_, ?_⟩
  · intro k hk hk'
    have hk0 : k = 0 := by simp at hk; omega
    subst k
    obtain ⟨τv, hto, hs⟩ := loan_typed
    exact ⟨.box τv, .box rfl hto rfl,
      (BC.Subtype.box rfl rfl hs).toCompat_target decls_wf
        (by simpa only [BC.Value.WellFormed] using δ_wf TyVarCtx.empty.toBC)⟩
  · intro hfalse k hk hk'
    have hk0 : k = 0 := by simp at hk; omega
    subst k
    obtain ⟨τv, hto, hs⟩ := loan_typed
    exact ⟨.box τv, .box rfl hto rfl, .box rfl rfl hs⟩

private theorem payload_typed : HasType D TyVarCtx.empty Γ ∅ payload τ_f :=
  ⟨τ_f, .shrLoanVisible rfl (.adt rfl rfl) rfl, .refl rfl⟩

private theorem cycle_wf : cycle.WellFormed D TyVarCtx.empty Γ ∅ false :=
  ⟨.refl rfl, .empty, payload_typed,
    ⟨by simp, node_wf⟩, future_wf _, future_wf _⟩

private theorem loan_shared : SharedSubtypeVT D TyVarCtx.empty Γ loan δ :=
  .cyclicMutLoan rfl (by simp [τ_f])
    (.mutLoanDeadLeft rfl rfl .empty
      (.shrLoanLeft (α := some ⟨"a"⟩) rfl rfl (.refl rfl)))

private theorem node_shared : SharedSubtypeVT D TyVarCtx.empty Γ node σ := by
  refine .cons rfl rfl (.refl rfl) rfl ?_
  intro k hk
  have hk0 : k = 0 := by simp at hk; omega
  subst k
  exact .box rfl rfl loan_shared

private theorem borrow_wf : borrow.WellFormed D TyVarCtx.empty Γ ∅ false :=
  ⟨.refl rfl, .refl rfl, σ_wf _, σ_wf _⟩

private theorem read_unary {source child out : Value} {e₀ : PathElem} {P : PathElems}
    (hc : ∀ e c, source.childAt e = some c → e = e₀ ∧ c = child)
    (hr : Read source P out) :
    (P = [] ∧ out = source) ∨ ∃ Q, P = e₀ :: Q ∧ Read child Q out := by
  cases P with
  | nil => exact .inl ⟨rfl, hr.det (.base rfl rfl)⟩
  | cons e P =>
      obtain ⟨c, hchild, hr⟩ := Read.cons_iff.mp hr
      obtain ⟨rfl, rfl⟩ := hc e c hchild
      exact .inr ⟨P, rfl, hr⟩

private theorem read_leaf {source out : Value} {P : PathElems}
    (hc : ∀ e, source.childAt e = none) (hr : Read source P out) :
    P = [] ∧ out = source := by
  cases P with
  | nil => exact ⟨rfl, hr.det (.base rfl rfl)⟩
  | cons e P =>
      obtain ⟨c, hchild, hr⟩ := Read.cons_iff.mp hr
      rw [hc] at hchild
      cases hchild

private theorem read_loan {P : PathElems} {w : Value} (h : Read loan P w) :
    P = [] ∧ w = loan := by
  apply read_leaf ?_ h
  intro e
  cases e with
  | var | deref | loan | cycle | bot | field => rfl

private theorem read_box {P : PathElems} {w : Value} (h : Read (.box loan) P w) :
    (P = [] ∧ w = .box loan) ∨ (P = [.deref] ∧ w = loan) := by
  have hc : ∀ e c, (Value.box loan).childAt e = some c → e = .deref ∧ c = loan := by
    intro e c hc
    cases e with
    | deref => exact ⟨rfl, (Option.some.inj hc).symm⟩
    | var | loan | cycle | bot | field => cases hc
  rcases read_unary hc h with h | ⟨Q, rfl, hr⟩
  · exact .inl h
  · obtain ⟨rfl, rfl⟩ := read_loan hr
    exact .inr ⟨rfl, rfl⟩

private theorem read_node {P : PathElems} {w : Value} (h : Read node P w) :
    (P = [] ∧ w = node) ∨
    (P = [.field 0] ∧ w = .box loan) ∨
    (P = [.field 0, .deref] ∧ w = loan) := by
  have hc : ∀ e c, node.childAt e = some c → e = .field 0 ∧ c = .box loan := by
    intro e c hc
    cases e with
    | field i =>
        cases i with
        | zero => exact ⟨rfl, (Option.some.inj hc).symm⟩
        | succ i => cases hc
    | var | deref | loan | cycle | bot => cases hc
  rcases read_unary hc h with h | ⟨Q, rfl, hr⟩
  · exact .inl h
  · rcases read_box hr with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact .inr (.inl ⟨rfl, rfl⟩)
    · exact .inr (.inr ⟨rfl, rfl⟩)

private theorem read_payload {P : PathElems} {w : Value} (h : Read payload P w) :
    (P = [] ∧ w = payload) ∨
    (P = [.loan] ∧ w = node) ∨
    (P = [.loan, .field 0] ∧ w = .box loan) ∨
    (P = [.loan, .field 0, .deref] ∧ w = loan) := by
  have hc : ∀ e c, payload.childAt e = some c → e = .loan ∧ c = node := by
    intro e c hc
    cases e with
    | loan => exact ⟨rfl, (Option.some.inj hc).symm⟩
    | var | deref | cycle | bot | field => cases hc
  rcases read_unary hc h with h | ⟨Q, rfl, hr⟩
  · exact .inl h
  · rcases read_node hr with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact .inr (.inl ⟨rfl, rfl⟩)
    · exact .inr (.inr (.inl ⟨rfl, rfl⟩))
    · exact .inr (.inr (.inr ⟨rfl, rfl⟩))

private theorem envRead_cases {π : Path} {w : Value} (h : EnvRead Ω π w) :
    (π = ⟨0, []⟩ ∧ w = cycle) ∨
    (π = ⟨0, [.cycle]⟩ ∧ w = payload) ∨
    (π = ⟨0, [.cycle, .loan]⟩ ∧ w = node) ∨
    (π = ⟨0, [.cycle, .loan, .field 0]⟩ ∧ w = .box loan) ∨
    (π = ⟨0, [.cycle, .loan, .field 0, .deref]⟩ ∧ w = loan) ∨
    (π = ⟨1, []⟩ ∧ w = borrow) := by
  obtain ⟨i, P⟩ := π
  cases h with
  | base hlook hr =>
      cases i with
      | zero =>
          have heq : some cycle = _ := hlook
          cases Option.some.inj heq
          have hc : ∀ e c, cycle.childAt e = some c → e = .cycle ∧ c = payload := by
            intro e c hc
            cases e with
            | cycle => exact ⟨rfl, (Option.some.inj hc).symm⟩
            | var | deref | loan | bot | field => cases hc
          rcases read_unary hc hr with h | ⟨Q, rfl, hinner⟩
          · obtain ⟨rfl, rfl⟩ := h
            exact .inl ⟨rfl, rfl⟩
          · rcases read_payload hinner with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ |
              ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
            · exact .inr (.inl ⟨rfl, rfl⟩)
            · exact .inr (.inr (.inl ⟨rfl, rfl⟩))
            · exact .inr (.inr (.inr (.inl ⟨rfl, rfl⟩)))
            · exact .inr (.inr (.inr (.inr (.inl ⟨rfl, rfl⟩))))
      | succ i =>
          cases i with
          | zero =>
              have heq : some borrow = _ := hlook
              cases Option.some.inj heq
              have hc : ∀ e, borrow.childAt e = none := by
                intro e
                cases e with
                | var | deref | loan | cycle | bot | field => rfl
              obtain ⟨rfl, rfl⟩ := read_leaf hc hr
              exact .inr (.inr (.inr (.inr (.inr ⟨rfl, rfl⟩))))
          | succ i => simp [Ω, Env.lookup, Env.bindings] at hlook

private theorem read_cycle : EnvRead Ω ⟨0, []⟩ cycle := .base rfl (.base rfl rfl)
private theorem read_payload_env : EnvRead Ω ⟨0, [.cycle]⟩ payload :=
  .base rfl (.cyclicMutBorrow rfl rfl (.base rfl rfl))
private theorem read_loan_env : EnvRead Ω ⟨0, [.cycle, .loan, .field 0, .deref]⟩ loan :=
  .base rfl (.cyclicMutBorrow rfl rfl
    (.shrLoan rfl rfl (.fieldAdt rfl rfl rfl (.derefBox rfl rfl (.base rfl rfl)))))

private theorem loan_origin {π : Path} {w : Value} {ℓ : LoanId}
    (h : EnvRead Ω π w) (hid : w.loanId = some ℓ) :
    (ℓ = ⟨1⟩ ∧ π = ⟨0, [.cycle]⟩ ∧ w = payload) ∨
    (ℓ = ⟨0⟩ ∧ π = ⟨0, [.cycle, .loan, .field 0, .deref]⟩ ∧ w = loan) := by
  rcases envRead_cases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ |
    ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · cases hid
  · cases hid; exact .inl ⟨rfl, rfl, rfl⟩
  · cases hid
  · cases hid
  · cases hid; exact .inr ⟨rfl, rfl, rfl⟩
  · cases hid

private theorem borrow_origin {π : Path} {w : Value} {ℓ : LoanId}
    (h : EnvRead Ω π w) (hid : w.mutBorrowId = some ℓ) :
    ℓ = ⟨0⟩ ∧ π = ⟨0, []⟩ ∧ w = cycle := by
  rcases envRead_cases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ |
    ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · cases hid; exact ⟨rfl, rfl, rfl⟩
  · cases hid
  · cases hid
  · cases hid
  · cases hid
  · cases hid

private theorem invariant : Env.SimInvariant D TyVarCtx.empty Γ [] Ω := by
  refine ⟨⟨?_, ?_, ?_⟩, ?_⟩
  · rw [Env.consAnonList_nil]
    refine
      { declsWf := decls_wf
        tyVarsWf := TyVarCtx.WellFormed.empty _ _
        bindingsWf := ?_
        mlToMb := ?_
        mbToMl := ?_
        cmlToCmb := ?_
        cmbToCml := ?_
        loanUnique := ?_
        borrowUnique := ?_
        sbToSl := ?_
        allLive := ?_ }
    · intro b hb
      simp [Ω, Env.bindings] at hb
      rcases hb with rfl | rfl
      · exact cycle_wf
      · exact borrow_wf
    · intro π vis ℓ α₀ α τ_f τs hr
      rcases loan_origin hr rfl with ⟨-, -, heq⟩ | ⟨-, -, heq⟩
      · cases heq
      · cases heq
    · intro π ℓ α₀ α τ_p w hr
      obtain ⟨-, -, heq⟩ := borrow_origin hr rfl
      cases heq
    · intro π vis ℓ α τ_f τs hr
      rcases loan_origin hr rfl with ⟨-, -, heq⟩ | ⟨-, -, heq⟩
      · cases heq
      · cases heq
        exact ⟨_, _, _, _, _, read_cycle, payload_typed⟩
    · intro π ℓ α τ_p τ_c w hr
      obtain ⟨-, -, heq⟩ := borrow_origin hr rfl
      cases heq
      exact ⟨_, _, _, _, _, read_loan_env, payload_typed⟩
    · intro π π' ℓ w w' hr hr' hid hid'
      rcases loan_origin hr hid with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩
      · rcases loan_origin hr' hid' with ⟨-, rfl, -⟩ | ⟨hbad, -, -⟩
        · rfl
        · cases hbad
      · rcases loan_origin hr' hid' with ⟨hbad, -, -⟩ | ⟨-, rfl, -⟩
        · cases hbad
        · rfl
    · intro π π' ℓ w w' hr hr' hid hid'
      obtain ⟨rfl, rfl, rfl⟩ := borrow_origin hr hid
      obtain ⟨-, rfl, -⟩ := borrow_origin hr' hid'
      rfl
    · intro π ℓ P α₀ τ₀ α τ hr
      rcases envRead_cases hr with ⟨-, heq⟩ | ⟨-, heq⟩ | ⟨-, heq⟩ |
        ⟨-, heq⟩ | ⟨-, heq⟩ | ⟨-, heq⟩
      · cases heq
      · cases heq
      · cases heq
      · cases heq
      · cases heq
      · cases heq
        exact ⟨⟨0, [.cycle]⟩, ⟨0, [.cycle, .loan]⟩, true, some ⟨"a"⟩,
          node, node, read_payload_env, .refl rfl, .base rfl rfl, node_shared⟩
    · intro b hb
      simp [Ω, Env.bindings] at hb
      rcases hb with rfl | rfl
      · simp [cycle, payload, node, loan, τ_f, δ, Value.AllValidLifetimes,
          Values.AllValidLifetimes, BC.Value.AllValidLifetimes,
          BC.Values.AllValidLifetimes, BC.LftLiveOpt, BC.LftLive, Γ]
      · simp [borrow, σ, δ, Value.AllValidLifetimes,
          BC.Value.AllValidLifetimes, BC.Values.AllValidLifetimes,
          BC.LftLiveOpt, BC.LftLive, Γ]
  · intro b w hb hbad
    simp [Ω, Env.bindings] at hb
    rcases hb with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · cases hbad
    · cases hbad
  · simp [Ω, Env.OuterFramesFrozen, Env.outFrames, Env.bindings]
  · rw [Env.consAnonList_nil]
    intro π vis ℓ α τ_f τs hr
    rcases loan_origin hr rfl with ⟨-, -, heq⟩ | ⟨-, rfl, heq⟩
    · cases heq
    · cases heq
      exact ⟨⟨0, []⟩, none, _, _, payload, read_cycle, rfl,
        ⟨[.loan, .field 0, .deref], rfl⟩⟩

private theorem acyclic : Ω.BorrowDepAcyclic := by
  have positive {i j : LoanId} {n : Nat} (h : DirectBorrowDep Ω i j n) : 0 < n := by
    cases h with
    | borrow hr hid hread hid' hn =>
        rw [hn]
        omega
    | loan hr hid hread hid' hn =>
        rcases envRead_cases hr with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ |
          ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
          | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · cases hid
          rcases read_payload hread with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ |
            ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
          · cases hid'
          · cases hid'
          · cases hid'
          · rw [hn]
            decide
        · cases hid
        · cases hid
        · cases hid
        · cases hid
        · cases hid
  have allPositive {i j : LoanId} {n : Nat} (h : BorrowDep Ω i j n) : 0 < n := by
    induction h with
    | single h => exact positive h
    | trans heq h₀ h₁ ih₀ ih₁ =>
        rw [heq]
        omega
  intro i n h
  exact allPositive h

private theorem selected : Place Γ Ω p .immut node ⟨0, [.cycle, .loan]⟩ :=
  .base (i := 1) rfl rfl
    (.derefShrBorrow rfl read_payload_env rfl (.inl rfl)
      (.fieldAdt rfl rfl rfl
        (.derefBox rfl rfl
          (.cyclicMutLoan rfl read_cycle
            (.enterSharedLoan rfl (by decide) (.base rfl rfl))))))

private theorem lookup_borrow :
    Ω.toBC.lookup 1 = some (.shrBorrow (some ⟨"a"⟩) σ) := by
  simp [Ω, Env.toBC, Env.curFrame, Env.bindings, bindingsToBC,
    BC.Env.lookup, borrow, Value.toBC]

private theorem access : BC.EnvAccess Γ Ω.toBC p .immut δ ⟨1, [.deref, .field 0, .deref]⟩ :=
  .base (i := 1) (τ := .shrBorrow (some ⟨"a"⟩) σ) (by decide) lookup_borrow
    (.derefSharedBorrow rfl rfl rfl (.inl rfl)
    (.fieldCons rfl rfl rfl rfl (.derefBox rfl rfl rfl (.base rfl rfl rfl)))) rfl

private theorem branch_write :
    BC.EnvWrite Ω.toBC ⟨1, [.deref, .field 0, .deref]⟩ σ
      (Ω.toBC.update 1 (.shrBorrow (some ⟨"a"⟩) σ')) :=
  .base (τ := .shrBorrow (some ⟨"a"⟩) σ) lookup_borrow (.derefShrBorrow rfl rfl rfl
    (.fieldCons rfl rfl rfl rfl (.derefBox rfl rfl rfl (.base rfl rfl)))) rfl

private def NoConstructor : BC.Value → Prop
  | .mutLoan _ τ | .shrLoan _ τ => NoConstructor τ
  | .cons .. => False
  | _ => True

private theorem decl_two {T : String} {Td : BC.TypeDecl}
    (h : D.HasTypeDecl T Td) : Td.constructors.length = 2 := by
  change (if T = "T" then some T_d else none) = some Td at h
  split at h
  · cases Option.some.inj h
    rfl
  · cases h

private theorem shared_no_constructor {Δ : BC.TyVarCtx} {Γ' : BC.LftCtx}
    {τ τ' : BC.Value} (h : BC.SharedSubtype D Δ Γ' τ τ') :
    NoConstructor τ → NoConstructor τ' := by
  induction h using BC.SharedSubtype.rec
    (motive_2 := fun _ _ _ _ _ => True) with
  | refl heq => simpa only [heq] using id
  | mutBorrow hv ht hα hc hs ih =>
      subst ht
      exact fun _ => trivial
  | shrBorrow hv ht hα hs ih =>
      subst ht
      exact fun _ => trivial
  | mutLoan hv ht hα hs ih =>
      subst hv
      subst ht
      exact ih
  | shrLoan hv ht hs ih =>
      subst hv
      subst ht
      exact ih
  | box hv ht hs ih =>
      subst ht
      exact fun _ => trivial
  | tuple hv ht hl hs ih =>
      subst ht
      exact fun _ => trivial
  | bot hv ht hc =>
      subst ht
      exact fun _ => trivial
  | mutBorrowDeadRight ht hd hc =>
      subst ht
      exact fun _ => trivial
  | shrBorrowDeadRight ht hd hc =>
      subst ht
      exact fun _ => trivial
  | mutLoanDeadLeft hv ht hd hs ih =>
      subst hv
      subst ht
      exact ih
  | shrLoanLeft hv ht hs ih =>
      subst hv
      subst ht
      exact ih
  | mutLoanRight hv ht hs ih =>
      subst hv
      subst ht
      exact ih
  | shrLoanRight hv ht hs ih =>
      subst hv
      subst ht
      exact ih
  | adt hv ht hd hlα hα hlτ hs ih =>
      subst ht
      exact fun _ => trivial
  | cons hv ht hh hl hs ihh ih =>
      subst hv
      exact False.elim
  | consAdt hv ht hd hh hn hf hl hs ihh ih =>
      subst ht
      exact fun _ => trivial
  | adtStruct hv ht hd hone hh hf hl hs ihh ih =>
      have htwo := decl_two hd
      omega
  | covariant hs ih => trivial
  | contravariant hs ih => trivial
  | invariant hs hs' ih ih' => trivial

private theorem loan_not_constructor
    (h : SharedSubtypeVT D TyVarCtx.empty Γ loan σ) : False := by
  cases h with
  | cyclicMutLoan hv hm hs =>
      cases hv
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
      subst hm
      exact shared_no_constructor hs trivial
  | lit | var | tuple | mutBorrow | cyclicMutBorrow | deadMutBorrow
      | deadMutBorrowSkip | shrBorrow | deadShrBorrow | deadShrBorrowSkip
      | mutLoan | virtualMutLoan | fakeMutLoan | virtualMutLoanSkip
      | fakeMutLoanSkip | shrLoan | box | botBot | botEnter | adt | cons
      | bot | shrLoanLeft | mutLoanRight | shrLoanRight
      | mutBorrowDeadRight | shrBorrowDeadRight =>
      simp_all only [loan, σ, reduceCtorEq]

private theorem box_not_constructor
    (h : SharedSubtypeVT D TyVarCtx.empty Γ (.box loan) (.box σ)) : False := by
  cases h with
  | box hv ht hs =>
      cases hv
      cases ht
      exact loan_not_constructor hs
  | lit | var | tuple | mutBorrow | cyclicMutBorrow | deadMutBorrow
      | deadMutBorrowSkip | shrBorrow | deadShrBorrow | deadShrBorrowSkip
      | mutLoan | virtualMutLoan | cyclicMutLoan | fakeMutLoan | virtualMutLoanSkip
      | fakeMutLoanSkip | shrLoan | botBot | botEnter | adt | cons
      | bot | shrLoanLeft | mutLoanRight | shrLoanRight
      | mutBorrowDeadRight | shrBorrowDeadRight =>
      simp_all only [reduceCtorEq]

private theorem node_not_target
    (h : SharedSubtypeVT D TyVarCtx.empty Γ node σ') : False := by
  cases h with
  | cons hv ht hc hl hs =>
      cases hv
      cases ht
      exact box_not_constructor (hs 0 (by decide))
  | lit | var | tuple | mutBorrow | cyclicMutBorrow | deadMutBorrow
      | deadMutBorrowSkip | shrBorrow | deadShrBorrow | deadShrBorrowSkip
      | mutLoan | virtualMutLoan | cyclicMutLoan | fakeMutLoan | virtualMutLoanSkip
      | fakeMutLoanSkip | shrLoan | box | botBot | botEnter | adt
      | bot | shrLoanLeft | mutLoanRight | shrLoanRight
      | mutBorrowDeadRight | shrBorrowDeadRight =>
      simp_all only [node, σ', reduceCtorEq]

private theorem payload_initial_fixed {w : Value}
    (h : InitialViews D TyVarCtx.empty Γ payload w) : w = payload := by
  obtain ⟨v, rfl, hv⟩ := h.invert
  obtain ⟨vs, rfl, hvs⟩ := hv.invert
  have hlist := hvs.forall₂
  cases hlist with
  | cons hbox hnil =>
      cases hnil
      obtain ⟨w, rfl, hw⟩ := hbox.invert
      have heq : w = loan := hw.invert
      subst w
      rfl

private def StableCycle (v : Value) : Prop :=
  ∃ P α τ_p τ_c, Read v P (.cyclicMutBorrow ⟨0⟩ α τ_p τ_c payload)

private structure StableBorrow (v : Value) : Prop where
  metadata : ∀ {Q : PathElems} {ℓ : LoanId} {P : Projs} {α₀ : Lifetime}
    {τ₀ : BC.Value} {α : Option Lifetime} {τ : BC.Value},
    Read v Q (.shrBorrow ℓ P α₀ τ₀ α τ) → ℓ = ⟨1⟩ ∧ P = [] ∧ α₀ = ⟨"a"⟩
  noLoans : ∀ {Q : PathElems} {w : Value},
    Read v Q w → w.toMutOrCyclicLoan = none

private def RootChange (Λ : Finset LoanId) (v w : Value) : Prop :=
  Subtype D TyVarCtx.empty Γ ∅ Λ v w ∨
  InitialViews D TyVarCtx.empty Γ v w ∨ CurrentViews D Γ v w

private theorem RootChange.cycle {Λ : Finset LoanId} {v w : Value}
    (h : RootChange Λ v w) (hs : StableCycle v) : StableCycle w := by
  obtain ⟨P, α, τ_p, τ_c, hr⟩ := hs
  rcases h with h | h | h
  · obtain ⟨Q, β, σ_p, σ_c, hr', htrace⟩ := h.cyclicLinks.borrowTarget hr
    exact ⟨Q, β, σ_p, σ_c, hr'⟩
  · obtain ⟨r, hr', hrel⟩ := h.read hr
    obtain ⟨s, rfl, hs⟩ := hrel.invert
    have heq := payload_initial_fixed hs
    subst s
    exact ⟨P, α, τ_p, τ_c, hr'⟩
  · obtain ⟨r, hr', hrel⟩ := h.read hr
    have heq : r = .cyclicMutBorrow ⟨0⟩ α τ_p τ_c payload := hrel.invert
    subst r
    exact ⟨P, α, τ_p, τ_c, hr'⟩

private theorem initial_shared_origin {v : Value} {ℓ : LoanId} {P : Projs}
    {α₀ : Lifetime} {τ₀ τ : BC.Value} {α : Option Lifetime}
    (h : InitialViews D TyVarCtx.empty Γ v (.shrBorrow ℓ P α₀ τ₀ α τ)) :
    ∃ η, v = .shrBorrow ℓ P α₀ η α τ := by
  cases v with
  | shrBorrow k Q β₀ η β σ =>
      obtain ⟨heq, hs⟩ := h
      cases heq
      exact ⟨η, rfl⟩
  | deadMutBorrow β τ_p τ_c inner | deadShrBorrow β σ inner | bot inner σ =>
      cases inner with
      | none => cases h
      | some c => cases h
  | lit | var | tuple | mutLoan | mutBorrow | cyclicMutLoan
      | cyclicMutBorrow | virtualMutLoan | fakeMutLoan | shrLoan
      | box | adt => cases h

private theorem RootChange.borrow {Λ : Finset LoanId} {v w : Value}
    (h : RootChange Λ v w) (hwf : v.WellFormed D TyVarCtx.empty Γ ∅ false)
    (hs : StableBorrow v) : StableBorrow w := by
  rcases h with h | h | h
  · constructor
    · intro Q ℓ P α₀ τ₀ α τ hr
      obtain ⟨Q₀, β, η, hr₀, hb, hα, hτ⟩ := h.sharedBorrowOrigin decls_wf hwf hr
      exact hs.metadata hr₀
    · intro Q r hr
      cases r with
      | mutLoan vis ℓ α₀ α τ_f τs =>
          obtain ⟨Q₀, vis₀, β, τs₀, hr₀, hrest⟩ := h.mutLoanOrigin decls_wf hwf hr
          have hfalse := hs.noLoans hr₀
          cases hfalse
      | cyclicMutLoan vis ℓ α τ_f τs =>
          obtain ⟨Q₀, vis₀, β, τs₀, hr₀, htrace⟩ := h.cyclicLinks.loanOrigin hr
          have hfalse := hs.noLoans hr₀
          cases hfalse
      | lit | var | tuple | mutBorrow | deadMutBorrow | cyclicMutBorrow
          | virtualMutLoan | fakeMutLoan | shrLoan | shrBorrow | deadShrBorrow
          | box | adt | bot => rfl
  · constructor
    · intro Q ℓ P α₀ τ₀ α τ hr
      obtain ⟨r, hr₀, hrel⟩ := h.read_back hr
      obtain ⟨η, rfl⟩ := initial_shared_origin hrel
      exact hs.metadata hr₀
    · intro Q r hr
      obtain ⟨r₀, hr₀, hrel⟩ := h.read_back hr
      exact hrel.loanRecognizer.trans (hs.noLoans hr₀)
  · constructor
    · intro Q ℓ P α₀ τ₀ α τ hr
      obtain ⟨r, hr₀, hrel⟩ := h.symm.read hr
      obtain ⟨η, rfl, hc⟩ := hrel.invert
      exact hs.metadata hr₀
    · intro Q r hr
      obtain ⟨r₀, hr₀, hrel⟩ := h.symm.read hr
      exact hrel.loanRecognizer.symm.trans (hs.noLoans hr₀)

private def StableEnv (Ω' : Env) : Prop :=
  ∃ v₀ v₁,
    Ω' = ⟨[.binding ⟨.named "cycle", .tuple []⟩ v₀,
      .binding ⟨.named "borrow", .tuple []⟩ v₁]⟩ ∧
    StableCycle v₀ ∧ StableBorrow v₁

private theorem stable_initial : StableEnv Ω := by
  refine ⟨cycle, borrow, rfl, ⟨[], none, τ_f, τ_f, .base rfl rfl⟩, ?_⟩
  have hc : ∀ e, borrow.childAt e = none := by
    intro e
    cases e with
    | var | deref | loan | cycle | bot | field => rfl
  constructor
  · intro Q ℓ P α₀ τ₀ α τ hr
    obtain ⟨rfl, heq⟩ := read_leaf hc hr
    cases heq
    exact ⟨rfl, rfl, rfl⟩
  · intro Q w hr
    obtain ⟨rfl, rfl⟩ := read_leaf hc hr
    rfl

private theorem stable_update {Ω₀ Ω₁ : Env} {i : Nat} {v w : Value}
    (hs : StableEnv Ω₀) (hwf : Env.WellFormed D TyVarCtx.empty Γ Ω₀)
    (hlook : Ω₀.lookup i = some v) (hout : Ω₁ = Ω₀.update i w)
    (h : RootChange Ω₀.loanSet v w) : StableEnv Ω₁ := by
  obtain ⟨b, hb⟩ := Env.mem_bindings_of_lookup hlook
  have hvwf := hwf.bindingsWf (b, _) hb
  subst Ω₁
  obtain ⟨v₀, v₁, rfl, h₀, h₁⟩ := hs
  cases i with
  | zero =>
      have heq : some v₀ = some v := hlook
      cases Option.some.inj heq
      exact ⟨w, v₁, rfl, h.cycle h₀, h₁⟩
  | succ i =>
      cases i with
      | zero =>
          have heq : some v₁ = some v := hlook
          cases Option.some.inj heq
          exact ⟨v₀, w, rfl, h₀, h.borrow hvwf h₁⟩
      | succ i => cases hlook

private theorem stable_step {Ω₀ Ω₁ : Env}
    (h : LegacyDirectRefine D TyVarCtx.empty Γ Ω₀ Ω₁)
    (hwf : Env.WellFormed D TyVarCtx.empty Γ Ω₀)
    (hs : StableEnv Ω₀) : StableEnv Ω₁ := by
  cases h with
  | physical hlook hsub hc hw =>
      exact stable_update hs hwf hlook (hw.root_eq hlook) (.inl hsub)
  | initial hlook hr hsub hcurrent hw hc hroot =>
      exact stable_update hs hwf hlook (hroot.root_eq hlook)
        (.inr (.inl (InitialViews.of_write hr hsub hw)))
  | current hlook hspine hnonempty hinitial hsub hw hc hroot =>
      obtain ⟨b, old, hget, hnew⟩ := hc
      have hwritten := hnew.1.read_at hw.readback
      have hcomp := hsub.toCompat decls_wf hwritten.2.2.2
      exact stable_update hs hwf hlook (hroot.root_eq hlook)
        (.inr (.inr (CurrentViews.of_write hspine hcomp hw)))

private theorem stable_refine {Ω₀ Ω₁ : Env}
    (h : LegacyRefine D TyVarCtx.empty Γ Ω₀ Ω₁)
    (hinv : Env.SimInvariant D TyVarCtx.empty Γ [] Ω₀)
    (hacyc : Ω₀.BorrowDepAcyclic) (hs : StableEnv Ω₀) : StableEnv Ω₁ := by
  induction h with
  | refl heq =>
      subst_vars
      exact hs
  | step hstep htail ih =>
      have hwf := hinv.core.wellFormedAndLive.toWellFormed
      rw [Env.consAnonList_nil] at hwf
      have hs' := stable_step hstep hwf hs
      obtain ⟨hinv', hacyc'⟩ := hstep.preserves hinv hacyc
      exact ih hinv' hacyc' hs'

private theorem target_root {v : Value}
    (hwf : v.WellFormed D TyVarCtx.empty Γ ∅ false)
    (hs : StableBorrow v) (hto : v.toBC = .shrBorrow (some ⟨"a"⟩) σ') :
    ∃ η, v = .shrBorrow ⟨1⟩ [] ⟨"a"⟩ η (some ⟨"a"⟩) σ' := by
  have hconv := ToBC.total hwf.consIndexed
  rw [hto] at hconv
  rcases toBC_shrBorrow_inv hconv with ⟨ℓ, P, α₀, τ₀, rfl⟩ |
    ⟨inner, rfl⟩ | ⟨ℓ, α₀, α, τ_f, τs, rfl, ht⟩ |
    ⟨ℓ, α, τ_f, τs, rfl, ht⟩ | ⟨ℓ, α, inner, rfl, ht⟩
  · obtain ⟨rfl, rfl, rfl⟩ := hs.metadata (.base rfl rfl)
    exact ⟨τ₀, rfl⟩
  · have hd : BC.LftDead Γ (some ⟨"a"⟩) := by
      cases inner with
      | none => exact hwf.1
      | some w => exact hwf.1
    exact (hd.not_live (by simp [BC.LftLive, Γ])).elim
  · have hfalse := hs.noLoans (.base rfl rfl)
    cases hfalse
  · have hfalse := hs.noLoans (.base rfl rfl)
    cases hfalse
  · rcases hwf.1 rfl with ⟨hfalse, hd⟩ | ⟨γ, hmem, hle, hlive⟩
    · cases hfalse
    · cases hmem

private theorem node_empty_eval {Ω' : Env} {π π' : Path} {k : Capa} {w : Value}
    (h : PlaceEval Γ Ω' π node [] k w π') : w = node := by
  cases h with
  | base hp hw => exact hw
  | derefBox | derefMutBorrow | derefMutBorrowDerefCapa
      | enterDeadMutBorrow | enterDeadShrBorrow | enterSharedLoan | enterVirtualMutLoan
      | enterFakeMutLoan | cyclicMutLoan | enterVirtualBottom | fieldTuple | fieldAdt =>
      simp_all [node]

private theorem no_refinement {Ω' : Env}
    (h : LegacyRefine D TyVarCtx.empty Γ Ω Ω')
    (hto : Ω'.toBC = Ω.toBC.update 1 (.shrBorrow (some ⟨"a"⟩) σ')) : False := by
  have hs := stable_refine h invariant acyclic stable_initial
  obtain ⟨hinv', hacyc'⟩ := h.preserves invariant acyclic
  have hwf := hinv'.core.wellFormedAndLive.toWellFormed
  rw [Env.consAnonList_nil] at hwf
  obtain ⟨v₀, v₁, rfl, hcycle, hborrow⟩ := hs
  have hv₁wf := hwf.bindingsWf (⟨.named "borrow", .tuple []⟩, v₁)
    (by simp [Env.bindings])
  have heq : v₁.toBC = .shrBorrow (some ⟨"a"⟩) σ' := by
    have heq := congrArg (fun env : BC.Env => env.lookup 1) hto
    simpa [Ω, Env.toBC, Env.curFrame, Env.bindings, bindingsToBC,
      BC.Env.lookup, BC.Env.update] using heq
  obtain ⟨η, rfl⟩ := target_root hv₁wf hborrow heq
  obtain ⟨P, β, τ_p, τ_c, hcycle⟩ := hcycle
  have hloan : EnvRead
      ⟨[.binding ⟨.named "cycle", .tuple []⟩ v₀,
        .binding ⟨.named "borrow", .tuple []⟩
          (.shrBorrow ⟨1⟩ [] ⟨"a"⟩ η (some ⟨"a"⟩) σ')]⟩
      ⟨0, P ++ [.cycle]⟩ payload :=
    .base rfl (hcycle.append (.cyclicMutBorrow rfl rfl (.base rfl rfl)))
  obtain ⟨π_l, π', vis, α, v_l, w, hlinked, hα, heval, htyped⟩ :=
    hwf.sbToSl (π_b := ⟨1, []⟩) (.base rfl (.base rfl rfl))
  have hpath := hwf.loanUnique hloan hlinked rfl rfl
  subst π_l
  have hvalue := hlinked.det hloan
  cases hvalue
  have hw := node_empty_eval heval
  subst w
  exact node_not_target (htyped.trans decls_wf node_wf hv₁wf.2.1)

/-- A finite, fully invariant cyclic-field match has a selected BC constructor
    write that no checked refinement can realize. This concerns arbitrary
    `LegacyRefine` chains, not only initial-view preparation. This historical
    obstruction does not quantify over the current cyclic generator. -/
theorem checked_refinement_counterexample :
    ∃ (D : BC.DeclCtx) (Γ : BC.LftCtx) (Ω : Env) (p : BC.Place)
      (π : BC.Path) (T_d : BC.TypeDecl) (vs : List Value) (π_v : Path) (Ω_c : BC.Env),
      D.WellFormed ∧
      Env.SimInvariant D TyVarCtx.empty Γ [] Ω ∧ Ω.BorrowDepAcyclic ∧
      ((Γ.live : Set Lifetime).Finite ∧ (Γ.frozen : Set Lifetime).Finite ∧
        (Γ.constraints : Set BC.LftConstraint).Finite) ∧
      D.HasTypeDecl "T" T_d ∧
      BC.EnvAccess Γ Ω.toBC p .immut (.adt "T" [] []) π ∧
      Place Γ Ω p .immut (.adt "T" (some 0) false [] [] vs) π_v ∧
      SharedSubtypeVT D TyVarCtx.empty Γ (.adt "T" (some 0) false [] [] vs)
        (.cons "T" 0 [] [] (T_d.fieldTypes 0 [] [])) ∧
      BC.EnvWrite Ω.toBC π (.cons "T" 0 [] [] (T_d.fieldTypes 0 [] [])) Ω_c ∧
      ¬ ∃ Ω_l, LegacyRefine D TyVarCtx.empty Γ Ω Ω_l ∧ Ω_l.toBC = Ω_c := by
  refine ⟨D, Γ, Ω, p, ⟨1, [.deref, .field 0, .deref]⟩, T_d, [.box loan],
    ⟨0, [.cycle, .loan]⟩, Ω.toBC.update 1 (.shrBorrow (some ⟨"a"⟩) σ'),
    decls_wf, invariant, acyclic, context_finite, has_decl, access, selected, ?_, ?_, ?_⟩
  · simpa [T_d, BC.TypeDecl.fieldTypes, BC.TypeDecl.ctor, BC.Value.substDecl,
      node, σ, δ] using node_shared
  · simpa [T_d, BC.TypeDecl.fieldTypes, BC.TypeDecl.ctor, BC.Value.substDecl,
      σ, δ] using branch_write
  · rintro ⟨Ω_l, hr, heq⟩
    exact no_refinement hr heq

private theorem access_end_unique {τ : BC.Value} {Pi : BC.PathElems}
    (h : BC.Access Γ δ [] .immut τ Pi) : τ = δ ∧ Pi = [] := by
  cases h with
  | base hp ht hPi => exact ⟨ht, hPi⟩
  | derefBox | derefMutBorrow | derefSharedBorrow | enterMutableLoan
      | enterSharedLoan | fieldTuple | fieldCons => simp_all [δ]

private theorem access_box_unique {τ : BC.Value} {Pi : BC.PathElems}
    (h : BC.Access Γ (.box δ) [.deref] .immut τ Pi) :
    τ = δ ∧ Pi = [.deref] := by
  cases h with
  | derefBox hv hp hPi hi =>
      cases hv
      cases hp
      obtain ⟨rfl, rfl⟩ := access_end_unique hi
      exact ⟨rfl, hPi⟩
  | base | derefMutBorrow | derefSharedBorrow | enterMutableLoan
      | enterSharedLoan | fieldTuple | fieldCons => simp_all

private theorem access_cons_unique {τ : BC.Value} {Pi : BC.PathElems}
    (h : BC.Access Γ σ [.field 0, .deref] .immut τ Pi) :
    τ = δ ∧ Pi = [.field 0, .deref] := by
  cases h with
  | fieldCons hv hget hp hPi hi =>
      cases hv
      cases hp
      cases hget
      obtain ⟨rfl, rfl⟩ := access_box_unique hi
      exact ⟨rfl, hPi⟩
  | base | derefBox | derefMutBorrow | derefSharedBorrow | enterMutableLoan
      | enterSharedLoan | fieldTuple => simp_all [σ]

private theorem access_borrow_unique {τ : BC.Value} {Pi : BC.PathElems}
    (h : BC.Access Γ (.shrBorrow (some ⟨"a"⟩) σ)
      [.deref, .field 0, .deref] .immut τ Pi) :
    τ = δ ∧ Pi = [.deref, .field 0, .deref] := by
  cases h with
  | derefSharedBorrow hv hp hPi hk hi =>
      cases hv
      cases hp
      obtain ⟨rfl, rfl⟩ := access_cons_unique hi
      exact ⟨rfl, hPi⟩
  | base | derefBox | derefMutBorrow | enterMutableLoan
      | enterSharedLoan | fieldTuple | fieldCons => simp_all

private theorem access_unique {τ : BC.Value} {π : BC.Path}
    (h : BC.EnvAccess Γ Ω.toBC p .immut τ π) :
    τ = δ ∧ π = ⟨1, [.deref, .field 0, .deref]⟩ := by
  cases h with
  | @base i root Pi hfind hlook ha hπ =>
      have hknown : Ω.toBC.findVarPos p.var = some 1 := by decide
      have hi : some 1 = some i := hknown.symm.trans hfind
      cases Option.some.inj hi
      have hr := Option.some.inj (hlook.symm.trans lookup_borrow)
      subst root
      obtain ⟨rfl, rfl⟩ := access_borrow_unique ha
      exact ⟨rfl, hπ⟩

private theorem write_box_unique {out : BC.Value}
    (h : BC.Write (.box δ) [.deref] σ out) : out = .box σ := by
  cases h with
  | derefBox hv hp ho hi =>
      cases hv
      cases hp
      cases hi with
      | base hp ho' => exact ho.trans (congrArg BC.Value.box ho')
      | derefBox | derefMutBorrow | derefShrBorrow | mutLoan | shrLoan
          | fieldTuple | fieldCons => simp_all
  | base | derefMutBorrow | derefShrBorrow | mutLoan | shrLoan
      | fieldTuple | fieldCons => simp_all

private theorem write_cons_unique {out : BC.Value}
    (h : BC.Write σ [.field 0, .deref] σ out) : out = σ' := by
  cases h with
  | fieldCons hv hget hp ho hi =>
      cases hv
      cases hp
      cases hget
      have heq := write_box_unique hi
      subst_vars
      rfl
  | base | derefBox | derefMutBorrow | derefShrBorrow | mutLoan | shrLoan
      | fieldTuple => simp_all [σ]

private theorem write_borrow_unique {out : BC.Value}
    (h : BC.Write (.shrBorrow (some ⟨"a"⟩) σ)
      [.deref, .field 0, .deref] σ out) :
    out = .shrBorrow (some ⟨"a"⟩) σ' := by
  cases h with
  | derefShrBorrow hv hp ho hi =>
      cases hv
      cases hp
      have heq := write_cons_unique hi
      subst_vars
      rfl
  | base | derefBox | derefMutBorrow | mutLoan | shrLoan
      | fieldTuple | fieldCons => simp_all

private theorem write_unique {Ω_c : BC.Env}
    (h : BC.EnvWrite Ω.toBC ⟨1, [.deref, .field 0, .deref]⟩ σ Ω_c) :
    Ω_c = Ω.toBC.update 1 (.shrBorrow (some ⟨"a"⟩) σ') := by
  cases h with
  | base hlook hw hΩ =>
      have hr := Option.some.inj (hlook.symm.trans lookup_borrow)
      subst_vars
      have heq := write_borrow_unique hw
      rw [heq]

private def branches : List (Nat × BC.Block) := [(0, []), (1, [])]
private def stmt : BC.Statement := .match p branches

private theorem no_statement {n : Nat} {out : Outcome}
    (h : LegacyMatchEval D TyVarCtx.empty Γ Ω n stmt out) : False := by
  cases h with
  | matchCons hs ha hbr hb =>
      cases hs
      have heq := (access_unique ha).1
      cases heq
  | matchAdt hs ha hp hd hbr ht hw hr he hb =>
      cases hs
      obtain ⟨hτ, hπ⟩ := access_unique ha
      cases hτ
      subst_vars
      have hwf := invariant.core.wellFormedAndLive.toWellFormed
      rw [Env.consAnonList_nil] at hwf
      obtain ⟨hv, hpath⟩ := selected.adt_agree hwf hp
      cases hv
      have hdecl := hd
      change some T_d = some _ at hdecl
      cases Option.some.inj hdecl
      have hfield : BC.Value.cons "T" 0 [] [] (T_d.fieldTypes 0 [] []) = σ := by
        simp [σ, δ, T_d, BC.TypeDecl.fieldTypes, BC.TypeDecl.ctor, BC.Value.substDecl]
      rw [hfield] at hw
      exact no_refinement hr (write_unique hw)

private def constructor_view (c : Nat) : BC.Value :=
  .cons "T" c [] [] (T_d.fieldTypes c [] [])

private def branch_env (c : Nat) : BC.Env :=
  Ω.toBC.update 1 (.shrBorrow (some ⟨"a"⟩)
    (.cons "T" 0 [] [] [.box (constructor_view c)]))

private def branch_outcomes : Set BC.Outcome :=
  {.state .unit Γ (branch_env 0), .state .unit Γ (branch_env 1)}

private theorem branch_entry {k : Nat} {br : Nat × BC.Block}
    (h : branches[k]? = some br) :
    (k = 0 ∧ br = (0, [])) ∨ (k = 1 ∧ br = (1, [])) := by
  cases k with
  | zero => exact .inl ⟨rfl, (Option.some.inj h).symm⟩
  | succ k =>
      cases k with
      | zero => exact .inr ⟨rfl, (Option.some.inj h).symm⟩
      | succ k => cases h

private theorem branch_env_write (c : Nat) :
    BC.EnvWrite Ω.toBC ⟨1, [.deref, .field 0, .deref]⟩
      (constructor_view c) (branch_env c) :=
  .base (τ := .shrBorrow (some ⟨"a"⟩) σ) lookup_borrow
    (.derefShrBorrow rfl rfl rfl (.fieldCons rfl rfl rfl rfl
      (.derefBox rfl rfl rfl (.base rfl rfl)))) rfl

private theorem bc_statement :
    BC.EvalStmt D TyVarCtx.empty.toBC Γ Ω.toBC stmt branch_outcomes := by
  refine .matchAdt (Ωs := branch_env)
    (outs := fun k => {.state .unit Γ (branch_env k)})
    rfl access has_decl ?_ ?_ ?_ ?_ ?_
  · intro br hb
    simp only [branches, List.mem_cons, List.not_mem_nil, or_false] at hb
    rcases hb with rfl | rfl
    · decide
    · decide
  · intro c hc
    have heq : c = 0 ∨ c = 1 := by
      change c < 2 at hc
      omega
    rcases heq with rfl | rfl
    · exact ⟨(0, []), by simp [branches], rfl⟩
    · exact ⟨(1, []), by simp [branches], rfl⟩
  · intro k br hb
    rcases branch_entry hb with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact branch_env_write 0
    · exact branch_env_write 1
  · intro k br hb
    rcases branch_entry hb with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact .empty rfl .refl rfl
    · exact .empty rfl .refl rfl
  · intro k br hb
    rcases branch_entry hb with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact Set.singleton_subset_iff.mpr (by simp [branch_outcomes])
    · exact Set.singleton_subset_iff.mpr (by simp [branch_outcomes])

private theorem functions_borrow_check :
    ∀ f f_d, D.HasFunDecl f f_d →
      ∀ hwf : f_d.WellFormed D, f_d.BorrowChecks D hwf := by
  intro f f_d h
  change none = some f_d at h
  cases h

/-- Historical statement obstruction at every fuel for the three-generator
    match boundary. BC evaluates both empty constructor branches, but
    LegacyMatchEval cannot start either one. All declaration/function and
    finite-context hypotheses hold. This does NOT refute current StmtSim. -/
theorem statement_counterexample :
    ∃ (D : BC.DeclCtx) (Γ : BC.LftCtx) (Ω : Env) (p : BC.Place)
      (T_d : BC.TypeDecl) (Out : Set BC.Outcome),
      D.WellFormed ∧
      (∀ f f_d, D.HasFunDecl f f_d →
        ∀ hwf : f_d.WellFormed D, f_d.BorrowChecks D hwf) ∧
      D.HasTypeDecl "T" T_d ∧ T_d.constructors.length = 2 ∧
      ((Γ.live : Set Lifetime).Finite ∧ (Γ.frozen : Set Lifetime).Finite ∧
        (Γ.constraints : Set BC.LftConstraint).Finite) ∧
      Env.SimInvariant D TyVarCtx.empty Γ [] Ω ∧ Ω.BorrowDepAcyclic ∧
      BC.EvalStmt D TyVarCtx.empty.toBC Γ Ω.toBC
        (.match p [(0, []), (1, [])]) Out ∧
      (∀ n out, ¬ LegacyMatchEval D TyVarCtx.empty Γ Ω n
        (.match p [(0, []), (1, [])]) out) ∧
      ∀ n, ¬ LegacyStmtSim D TyVarCtx.empty Γ n Ω (.match p [(0, []), (1, [])]) := by
  refine ⟨D, Γ, Ω, p, T_d, branch_outcomes, decls_wf, functions_borrow_check,
    has_decl, rfl, context_finite, invariant, acyclic, bc_statement, ?_, ?_⟩
  · intro n out h
    exact no_statement h
  · intro n h
    obtain ⟨out, heval, hsim⟩ := h invariant acyclic branch_outcomes bc_statement
    exact no_statement heval

private theorem read_value_cases {π : Path} {w : Value} (h : EnvRead Ω π w) :
    w = cycle ∨ w = payload ∨ w = node ∨ w = .box loan ∨ w = loan ∨ w = borrow := by
  rcases envRead_cases h with ⟨-, rfl⟩ | ⟨-, rfl⟩ | ⟨-, rfl⟩ |
    ⟨-, rfl⟩ | ⟨-, rfl⟩ | ⟨-, rfl⟩
  · exact .inl rfl
  · exact .inr (.inl rfl)
  · exact .inr (.inr (.inl rfl))
  · exact .inr (.inr (.inr (.inl rfl)))
  · exact .inr (.inr (.inr (.inr (.inl rfl))))
  · exact .inr (.inr (.inr (.inr (.inr rfl))))

private theorem cycle_not_disjoint {π_b π_l : Path} {vis : Bool} {ℓ : LoanId}
    {α β : Option Lifetime} {τ_p τ_c τ_f : BC.Value} {τs : List BC.Value} {v : Value}
    (hb : EnvRead Ω π_b (.cyclicMutBorrow ℓ β τ_p τ_c v))
    (hl : EnvRead Ω π_l (.cyclicMutLoan vis ℓ α τ_f τs)) :
    ¬ Path.Disjoint π_b π_l := by
  obtain ⟨rfl, rfl, heq⟩ := borrow_origin hb rfl
  cases heq
  rcases loan_origin hl rfl with ⟨hbad, -, -⟩ | ⟨-, rfl, heq⟩
  · cases hbad
  · intro hd
    exact hd.1 ⟨rfl, ⟨[.cycle, .loan, .field 0, .deref], rfl⟩⟩

private theorem write_cycle_self : EnvWrite Ω ⟨0, []⟩ cycle Ω :=
  .base rfl (.base rfl rfl) rfl

private theorem write_loan_self :
    EnvWrite Ω ⟨0, [.cycle, .loan, .field 0, .deref]⟩ loan Ω :=
  .base rfl (.cyclicMutBorrow rfl rfl rfl
    (.shrLoan rfl rfl rfl (.fieldAdt rfl rfl rfl rfl
      (.derefBox rfl rfl rfl (.base rfl rfl))))) rfl

private theorem end_step_stationary {Ω' : Env}
    (h : DirectReorgEnd D TyVarCtx.empty Γ Ω Ω') : Ω' = Ω := by
  cases h with
  | deadMutBorrow hr hw | deadShrBorrow hr hw =>
      have heq := read_value_cases hr
      simp [cycle, payload, node, loan, borrow] at heq
  | shrBorrowKeep hr hd hl hw | shrBorrowKill hr hd hw =>
      have heq := read_value_cases hr
      simp [cycle, payload, node, loan, borrow] at heq
      obtain ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩ := heq
      exact (hd.not_live (by simp [BC.LftLive, Γ])).elim
  | shrLoan hr hd hw =>
      rcases loan_origin hr rfl with ⟨-, -, heq⟩ | ⟨-, -, heq⟩
      · cases heq
        exact (hd.not_live (by simp [BC.LftLive, Γ])).elim
      · cases heq
  | mutBorrowKeep hr hd hl hw =>
      obtain ⟨-, -, heq⟩ := borrow_origin hr rfl
      cases heq
  | mutBorrowKill hr hl hdis hd hlft hto hw hb ho hs hw' =>
      obtain ⟨-, -, heq⟩ := borrow_origin hr rfl
      cases heq
  | mutBorrowCyclic hr hl hd hlft hw hto hw' =>
      obtain ⟨-, -, heq⟩ := borrow_origin hr rfl
      cases heq
  | cyclicMutBorrow hr hl hdis hw hb ho hs hw' =>
      exact (cycle_not_disjoint hr hl hdis).elim
  | cyclicMutBorrowKeep hr hw =>
      obtain ⟨-, rfl, heq⟩ := borrow_origin hr rfl
      cases heq
      exact hw.det write_cycle_self
  | cyclicMutLoan hr hd hw =>
      rcases loan_origin hr rfl with ⟨-, -, heq⟩ | ⟨-, rfl, heq⟩
      · cases heq
      · cases heq
        exact hw.det write_loan_self
  | virtualMutLoan hr hd hlft hb ho hs hw =>
      have heq := read_value_cases hr
      simp [cycle, payload, node, loan, borrow] at heq
  | fakeMutLoan hr hd hw =>
      have heq := read_value_cases hr
      simp [cycle, payload, node, loan, borrow] at heq

private theorem end_stationary {Ω' : Env}
    (h : ReorgEnd D TyVarCtx.empty Γ Ω Ω') : Ω' = Ω := by
  induction h with
  | refl => rfl
  | tail hprev hstep ih =>
      subst_vars
      exact end_step_stationary hstep

private theorem no_smaller_future {Α : BC.LftSet}
    (h : BC.Subtype D TyVarCtx.empty.toBC Γ Α τ_f
      (.shrLoan (some ⟨"a"⟩) σ)) : False :=
  shared_no_constructor (h.toShared decls_wf (future_wf _)) trivial

/-- At the original lifetime context, every individual-loan ending sequence
    on this fully invariant state is stationary. The cyclic pair is not
    disjoint, its empty lifetimes cannot be further reset, and appending the
    constructor future would violate ordinary subtyping's direction. -/
theorem cycle_ending_obstruction :
    ∃ (D : BC.DeclCtx) (Γ : BC.LftCtx) (Ω : Env)
      (π_b π_l : Path) (τ_f τ_constructor : BC.Value) (v_c : Value),
      D.WellFormed ∧ Env.SimInvariant D TyVarCtx.empty Γ [] Ω ∧
      Ω.BorrowDepAcyclic ∧
      ((Γ.live : Set Lifetime).Finite ∧ (Γ.frozen : Set Lifetime).Finite ∧
        (Γ.constraints : Set BC.LftConstraint).Finite) ∧
      EnvRead Ω π_b (.cyclicMutBorrow ⟨0⟩ none τ_f τ_f v_c) ∧
      EnvRead Ω π_l (.cyclicMutLoan true ⟨0⟩ none τ_f []) ∧
      ¬ Path.Disjoint π_b π_l ∧
      (∀ Ω', ReorgEnd D TyVarCtx.empty Γ Ω Ω' → Ω' = Ω) ∧
      ∀ Α, ¬ BC.Subtype D TyVarCtx.empty.toBC Γ Α τ_f τ_constructor := by
  refine ⟨D, Γ, Ω, ⟨0, []⟩, ⟨0, [.cycle, .loan, .field 0, .deref]⟩,
    τ_f, .shrLoan (some ⟨"a"⟩) σ, payload, decls_wf, invariant, acyclic,
    context_finite, read_cycle, read_loan_env,
    cycle_not_disjoint read_cycle read_loan_env, ?_, ?_⟩
  · intro Ω' h
    exact end_stationary h
  · intro Α h
    exact no_smaller_future h

private def prepared_future : BC.Value := .shrLoan (some ⟨"a"⟩) σ
private def post_loan (history : List BC.Value) : Value :=
  .cyclicMutLoan true ⟨0⟩ none prepared_future history
private def post_node (history : List BC.Value) : Value :=
  .adt "T" (some 0) true [] [] [.box (post_loan history)]
private def post_payload (history : List BC.Value) : Value :=
  .shrLoan true ⟨1⟩ (some ⟨"a"⟩) (post_node history)
private def post_cycle (history : List BC.Value) : Value :=
  .cyclicMutBorrow ⟨0⟩ none τ_f τ_f (post_payload history)
private def post_env (history : List BC.Value) : Env :=
  ⟨[.binding ⟨.named "cycle", .tuple []⟩ (post_cycle history),
    .binding ⟨.named "borrow", .tuple []⟩ borrow]⟩

private abbrev prepared_loan := post_loan [τ_f]
private abbrev prepared_node := post_node [τ_f]
private abbrev prepared_payload := post_payload [τ_f]
private abbrev prepared_cycle := post_cycle [τ_f]
private abbrev prepared_env := post_env [τ_f]

private theorem constructor_folds (Α : BC.LftSet) :
    BC.Subtype D TyVarCtx.empty.toBC Γ Α σ δ := by
  have hfields : T_d.fieldTypes 0 [] [] = [.box δ] := by
    simp [T_d, BC.TypeDecl.fieldTypes, BC.TypeDecl.ctor, BC.Value.substDecl, δ]
  exact .consAdt rfl rfl has_decl (.refl rfl) (by decide)
    hfields rfl (fun _ _ => .refl rfl)

private theorem future_prepend (Α : BC.LftSet) :
    BC.Subtype D TyVarCtx.empty.toBC Γ Α prepared_future τ_f :=
  .shrLoan rfl rfl (.refl rfl) (constructor_folds _)

private theorem prepared_future_wf (Δ : BC.TyVarCtx) :
    prepared_future.WellFormed D Δ := by
  simpa only [prepared_future, BC.Value.WellFormed] using σ_wf Δ

private theorem prepared_loan_wf (Α : BC.LftSet) (allow : Bool) :
    prepared_loan.WellFormed D TyVarCtx.empty Γ Α allow := by
  refine ⟨by simp, ⟨future_prepend Α, trivial⟩, prepared_future_wf _, ?_⟩
  intro τ hτ
  have heq : τ = τ_f := by simpa using hτ
  subst τ
  exact future_wf _

private theorem prepared_loan_conversion :
    ToBC prepared_loan (.mutLoan none τ_f) := .cyclicMutLoanVisible rfl rfl

private theorem prepared_loan_typed :
    HasType D TyVarCtx.empty Γ {some ⟨"a"⟩} prepared_loan δ := by
  obtain ⟨τ, ht, hs⟩ := loan_typed
  have hknown : loan.toBC = .mutLoan none τ_f := by
    simp [loan, Value.toBC, latestFuture]
  have heq := ht.toBC_eq.symm.trans hknown
  subst τ
  exact ⟨_, prepared_loan_conversion, hs⟩

private theorem post_node_wf {history : List BC.Value}
    (hwf : (post_loan history).WellFormed D TyVarCtx.empty Γ {some ⟨"a"⟩} true)
    (ht : HasType D TyVarCtx.empty Γ {some ⟨"a"⟩} (post_loan history) δ) :
    (post_node history).WellFormed D TyVarCtx.empty Γ {some ⟨"a"⟩} true := by
  refine ⟨⟨T_d, has_decl, rfl, rfl, 0, rfl, by decide, ?_⟩,
    ⟨hwf, trivial⟩, δ_wf _⟩
  intro τf hτf
  have hfields : τf = [.box δ] := by
    simpa [T_d, BC.TypeDecl.default, BC.TypeDecl.fieldTypes, BC.TypeDecl.ctor,
      BC.Value.substDecl, δ] using hτf.symm
  rw [hfields]
  refine ⟨rfl, ?_, ?_⟩
  · intro k hk hk'
    have hk0 : k = 0 := by simp at hk; omega
    subst k
    obtain ⟨τv, hto, hs⟩ := ht
    exact ⟨.box τv, .box rfl hto rfl,
      (BC.Subtype.box rfl rfl hs).toCompat_target decls_wf
        (by simpa only [BC.Value.WellFormed] using δ_wf TyVarCtx.empty.toBC)⟩
  · intro hfalse
    cases hfalse

private theorem prepared_node_wf :
    prepared_node.WellFormed D TyVarCtx.empty Γ {some ⟨"a"⟩} true :=
  post_node_wf (prepared_loan_wf _ _) prepared_loan_typed

private theorem post_node_typed {history : List BC.Value}
    (ht : HasType D TyVarCtx.empty Γ {some ⟨"a"⟩} (post_loan history) δ) :
    HasType D TyVarCtx.empty Γ {some ⟨"a"⟩} (post_node history) σ := by
  obtain ⟨τ, ht, hs⟩ := ht
  refine ⟨.cons "T" 0 [] [] [.box τ], .cons rfl rfl ?_ rfl,
    .cons rfl rfl (.refl rfl) rfl ?_⟩
  · intro k hk
    have hk0 : k = 0 := by simp at hk; omega
    subst k
    exact .box rfl ht rfl
  · intro k hk
    have hk0 : k = 0 := by simp at hk; omega
    subst k
    exact .box rfl rfl hs

private theorem prepared_node_typed :
    HasType D TyVarCtx.empty Γ {some ⟨"a"⟩} prepared_node σ :=
  post_node_typed prepared_loan_typed

private theorem prepared_payload_base :
    HasType D TyVarCtx.empty Γ ∅ prepared_payload prepared_future := by
  obtain ⟨τ, ht, hs⟩ := prepared_node_typed
  exact ⟨.shrLoan (some ⟨"a"⟩) τ, .shrLoanVisible rfl ht rfl,
    .shrLoan rfl rfl (.refl rfl) hs⟩

private theorem prepared_payload_current :
    HasType D TyVarCtx.empty Γ ∅ prepared_payload τ_f := by
  obtain ⟨τ, ht, hs⟩ := prepared_payload_base
  exact ⟨τ, ht, .transRule hs (future_prepend ∅)⟩

private theorem prepared_cycle_wf :
    prepared_cycle.WellFormed D TyVarCtx.empty Γ ∅ false :=
  ⟨.refl rfl, .empty, prepared_payload_current,
    ⟨by simp, prepared_node_wf⟩, future_wf _, future_wf _⟩

private theorem prepared_loan_shared :
    SharedSubtypeVT D TyVarCtx.empty Γ prepared_loan σ :=
  .cyclicMutLoan (τ_view := prepared_future) rfl (by simp)
    (.mutLoanDeadLeft rfl rfl .empty
      (.shrLoanLeft rfl rfl (.refl rfl)))

private theorem prepared_loan_shared_old :
    SharedSubtypeVT D TyVarCtx.empty Γ prepared_loan δ :=
  .cyclicMutLoan (τ_view := τ_f) rfl (by simp)
    (.mutLoanDeadLeft rfl rfl .empty
      (.shrLoanLeft (α := some ⟨"a"⟩) rfl rfl (.refl rfl)))

private theorem post_node_shared_field {history : List BC.Value} {η : BC.Value}
    (hs : SharedSubtypeVT D TyVarCtx.empty Γ (post_loan history) η) :
    SharedSubtypeVT D TyVarCtx.empty Γ (post_node history)
      (.cons "T" 0 [] [] [.box η]) := by
  refine .cons rfl rfl (.refl rfl) rfl ?_
  intro k hk
  have hk0 : k = 0 := by simp at hk; omega
  subst k
  exact .box rfl rfl hs

private theorem prepared_node_shared :
    SharedSubtypeVT D TyVarCtx.empty Γ prepared_node σ' :=
  post_node_shared_field prepared_loan_shared

private theorem prepared_node_shared_old :
    SharedSubtypeVT D TyVarCtx.empty Γ prepared_node σ :=
  post_node_shared_field prepared_loan_shared_old

private theorem annotation_alone_fails {vs : List Value} :
    ¬ HasType D TyVarCtx.empty Γ ∅
      (.shrLoan true ⟨1⟩ (some ⟨"a"⟩) (.adt "T" (some 0) false [] [] vs))
      prepared_future := by
  rintro ⟨τ, ht, hs⟩
  have hknown :
      (Value.shrLoan true ⟨1⟩ (some ⟨"a"⟩)
        (.adt "T" (some 0) false [] [] vs)).toBC = τ_f := by
    simp [Value.toBC, τ_f, δ]
  have heq := ht.toBC_eq.symm.trans hknown
  subst τ
  exact no_smaller_future hs

section PostHistory

variable {history : List BC.Value}

private theorem read_prepared_loan {P : PathElems} {w : Value}
    (h : Read (post_loan history) P w) : P = [] ∧ w = post_loan history := by
  apply read_leaf ?_ h
  intro e
  cases e with
  | var | deref | loan | cycle | bot | field => rfl

private theorem read_prepared_box {P : PathElems} {w : Value}
    (h : Read (.box (post_loan history)) P w) :
    (P = [] ∧ w = .box (post_loan history)) ∨
    (P = [.deref] ∧ w = post_loan history) := by
  have hc : ∀ e c, (Value.box (post_loan history)).childAt e = some c →
      e = .deref ∧ c = post_loan history := by
    intro e c hc
    cases e with
    | deref => exact ⟨rfl, (Option.some.inj hc).symm⟩
    | var | loan | cycle | bot | field => cases hc
  rcases read_unary hc h with h | ⟨Q, rfl, hr⟩
  · exact .inl h
  · obtain ⟨rfl, rfl⟩ := read_prepared_loan hr
    exact .inr ⟨rfl, rfl⟩

private theorem read_prepared_node {P : PathElems} {w : Value}
    (h : Read (post_node history) P w) :
    (P = [] ∧ w = post_node history) ∨
    (P = [.field 0] ∧ w = .box (post_loan history)) ∨
    (P = [.field 0, .deref] ∧ w = post_loan history) := by
  have hc : ∀ e c, (post_node history).childAt e = some c →
      e = .field 0 ∧ c = .box (post_loan history) := by
    intro e c hc
    cases e with
    | field i =>
        cases i with
        | zero => exact ⟨rfl, (Option.some.inj hc).symm⟩
        | succ i => cases hc
    | var | deref | loan | cycle | bot => cases hc
  rcases read_unary hc h with h | ⟨Q, rfl, hr⟩
  · exact .inl h
  · rcases read_prepared_box hr with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact .inr (.inl ⟨rfl, rfl⟩)
    · exact .inr (.inr ⟨rfl, rfl⟩)

private theorem read_prepared_payload {P : PathElems} {w : Value}
    (h : Read (post_payload history) P w) :
    (P = [] ∧ w = post_payload history) ∨
    (P = [.loan] ∧ w = post_node history) ∨
    (P = [.loan, .field 0] ∧ w = .box (post_loan history)) ∨
    (P = [.loan, .field 0, .deref] ∧ w = post_loan history) := by
  have hc : ∀ e c, (post_payload history).childAt e = some c →
      e = .loan ∧ c = post_node history := by
    intro e c hc
    cases e with
    | loan => exact ⟨rfl, (Option.some.inj hc).symm⟩
    | var | deref | cycle | bot | field => cases hc
  rcases read_unary hc h with h | ⟨Q, rfl, hr⟩
  · exact .inl h
  · rcases read_prepared_node hr with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact .inr (.inl ⟨rfl, rfl⟩)
    · exact .inr (.inr (.inl ⟨rfl, rfl⟩))
    · exact .inr (.inr (.inr ⟨rfl, rfl⟩))

private theorem prepared_envRead_cases {π : Path} {w : Value}
    (h : EnvRead (post_env history) π w) :
    (π = ⟨0, []⟩ ∧ w = post_cycle history) ∨
    (π = ⟨0, [.cycle]⟩ ∧ w = post_payload history) ∨
    (π = ⟨0, [.cycle, .loan]⟩ ∧ w = post_node history) ∨
    (π = ⟨0, [.cycle, .loan, .field 0]⟩ ∧ w = .box (post_loan history)) ∨
    (π = ⟨0, [.cycle, .loan, .field 0, .deref]⟩ ∧ w = post_loan history) ∨
    (π = ⟨1, []⟩ ∧ w = borrow) := by
  obtain ⟨i, P⟩ := π
  cases h with
  | base hlook hr =>
      cases i with
      | zero =>
          have heq : some (post_cycle history) = _ := hlook
          cases Option.some.inj heq
          have hc : ∀ e c, (post_cycle history).childAt e = some c →
              e = .cycle ∧ c = post_payload history := by
            intro e c hc
            cases e with
            | cycle => exact ⟨rfl, (Option.some.inj hc).symm⟩
            | var | deref | loan | bot | field => cases hc
          rcases read_unary hc hr with h | ⟨Q, rfl, hinner⟩
          · obtain ⟨rfl, rfl⟩ := h
            exact .inl ⟨rfl, rfl⟩
          · rcases read_prepared_payload hinner with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ |
              ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
            · exact .inr (.inl ⟨rfl, rfl⟩)
            · exact .inr (.inr (.inl ⟨rfl, rfl⟩))
            · exact .inr (.inr (.inr (.inl ⟨rfl, rfl⟩)))
            · exact .inr (.inr (.inr (.inr (.inl ⟨rfl, rfl⟩))))
      | succ i =>
          cases i with
          | zero =>
              have heq : some borrow = _ := hlook
              cases Option.some.inj heq
              have hc : ∀ e, borrow.childAt e = none := by
                intro e
                cases e with
                | var | deref | loan | cycle | bot | field => rfl
              obtain ⟨rfl, rfl⟩ := read_leaf hc hr
              exact .inr (.inr (.inr (.inr (.inr ⟨rfl, rfl⟩))))
          | succ i => simp [post_env, Env.lookup, Env.bindings] at hlook

private theorem prepared_read_cycle :
    EnvRead (post_env history) ⟨0, []⟩ (post_cycle history) := .base rfl (.base rfl rfl)
private theorem prepared_read_payload :
    EnvRead (post_env history) ⟨0, [.cycle]⟩ (post_payload history) :=
  .base rfl (.cyclicMutBorrow rfl rfl (.base rfl rfl))
private theorem prepared_read_loan :
    EnvRead (post_env history) ⟨0, [.cycle, .loan, .field 0, .deref]⟩
      (post_loan history) :=
  .base rfl (.cyclicMutBorrow rfl rfl
    (.shrLoan rfl rfl (.fieldAdt rfl rfl rfl (.derefBox rfl rfl (.base rfl rfl)))))

private theorem prepared_loan_origin {π : Path} {w : Value} {ℓ : LoanId}
    (h : EnvRead (post_env history) π w) (hid : w.loanId = some ℓ) :
    (ℓ = ⟨1⟩ ∧ π = ⟨0, [.cycle]⟩ ∧ w = post_payload history) ∨
    (ℓ = ⟨0⟩ ∧ π = ⟨0, [.cycle, .loan, .field 0, .deref]⟩ ∧
      w = post_loan history) := by
  rcases prepared_envRead_cases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ |
    ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · cases hid
  · cases hid; exact .inl ⟨rfl, rfl, rfl⟩
  · cases hid
  · cases hid
  · cases hid; exact .inr ⟨rfl, rfl, rfl⟩
  · cases hid

private theorem prepared_borrow_origin {π : Path} {w : Value} {ℓ : LoanId}
    (h : EnvRead (post_env history) π w) (hid : w.mutBorrowId = some ℓ) :
    ℓ = ⟨0⟩ ∧ π = ⟨0, []⟩ ∧ w = post_cycle history := by
  rcases prepared_envRead_cases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ |
    ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · cases hid; exact ⟨rfl, rfl, rfl⟩
  · cases hid
  · cases hid
  · cases hid
  · cases hid
  · cases hid

private theorem post_invariant
    (hwf : (post_cycle history).WellFormed D TyVarCtx.empty Γ ∅ false)
    (ht : HasType D TyVarCtx.empty Γ ∅ (post_payload history) prepared_future)
    (hs : SharedSubtypeVT D TyVarCtx.empty Γ (post_node history) σ)
    (hlive : (post_cycle history).AllValidLifetimes Γ) :
    Env.SimInvariant D TyVarCtx.empty Γ [] (post_env history) := by
  refine ⟨⟨?_, ?_, ?_⟩, ?_⟩
  · rw [Env.consAnonList_nil]
    refine
      { declsWf := decls_wf
        tyVarsWf := TyVarCtx.WellFormed.empty _ _
        bindingsWf := ?_
        mlToMb := ?_
        mbToMl := ?_
        cmlToCmb := ?_
        cmbToCml := ?_
        loanUnique := ?_
        borrowUnique := ?_
        sbToSl := ?_
        allLive := ?_ }
    · intro b hb
      simp [post_env, Env.bindings] at hb
      rcases hb with rfl | rfl
      · exact hwf
      · exact borrow_wf
    · intro π vis ℓ α₀ α τ_f τs hr
      rcases prepared_loan_origin hr rfl with ⟨-, -, heq⟩ | ⟨-, -, heq⟩
      · cases heq
      · cases heq
    · intro π ℓ α₀ α τ_p w hr
      obtain ⟨-, -, heq⟩ := prepared_borrow_origin hr rfl
      cases heq
    · intro π vis ℓ α τ_f τs hr
      rcases prepared_loan_origin hr rfl with ⟨-, -, heq⟩ | ⟨-, -, heq⟩
      · cases heq
      · cases heq
        exact ⟨_, _, _, _, _, prepared_read_cycle, ht⟩
    · intro π ℓ α τ_p τ_c w hr
      obtain ⟨-, -, heq⟩ := prepared_borrow_origin hr rfl
      cases heq
      exact ⟨_, _, _, _, _, prepared_read_loan, ht⟩
    · intro π π' ℓ w w' hr hr' hid hid'
      rcases prepared_loan_origin hr hid with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩
      · rcases prepared_loan_origin hr' hid' with ⟨-, rfl, -⟩ | ⟨hbad, -, -⟩
        · rfl
        · cases hbad
      · rcases prepared_loan_origin hr' hid' with ⟨hbad, -, -⟩ | ⟨-, rfl, -⟩
        · cases hbad
        · rfl
    · intro π π' ℓ w w' hr hr' hid hid'
      obtain ⟨rfl, rfl, rfl⟩ := prepared_borrow_origin hr hid
      obtain ⟨-, rfl, -⟩ := prepared_borrow_origin hr' hid'
      rfl
    · intro π ℓ P α₀ τ₀ α τ hr
      rcases prepared_envRead_cases hr with ⟨-, heq⟩ | ⟨-, heq⟩ | ⟨-, heq⟩ |
        ⟨-, heq⟩ | ⟨-, heq⟩ | ⟨-, heq⟩
      · cases heq
      · cases heq
      · cases heq
      · cases heq
      · cases heq
      · cases heq
        exact ⟨⟨0, [.cycle]⟩, ⟨0, [.cycle, .loan]⟩, true, some ⟨"a"⟩,
          post_node history, post_node history, prepared_read_payload, .refl rfl,
          .base rfl rfl, hs⟩
    · intro b hb
      simp [post_env, Env.bindings] at hb
      rcases hb with rfl | rfl
      · exact hlive
      · simp [borrow, σ, δ, Value.AllValidLifetimes,
          BC.Value.AllValidLifetimes, BC.Values.AllValidLifetimes,
          BC.LftLiveOpt, BC.LftLive, Γ]
  · intro b w hb hbad
    simp [post_env, Env.bindings] at hb
    rcases hb with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · cases hbad
    · cases hbad
  · simp [post_env, Env.OuterFramesFrozen, Env.outFrames, Env.bindings]
  · rw [Env.consAnonList_nil]
    intro π vis ℓ α τ_f τs hr
    rcases prepared_loan_origin hr rfl with ⟨-, -, heq⟩ | ⟨-, rfl, heq⟩
    · cases heq
    · cases heq
      exact ⟨⟨0, []⟩, none, _, _, post_payload history, prepared_read_cycle, rfl,
        ⟨[.loan, .field 0, .deref], rfl⟩⟩

private theorem prepared_acyclic : (post_env history).BorrowDepAcyclic := by
  have positive {i j : LoanId} {n : Nat}
      (h : DirectBorrowDep (post_env history) i j n) : 0 < n := by
    cases h with
    | borrow hr hid hread hid' hn =>
        rw [hn]
        omega
    | loan hr hid hread hid' hn =>
        rcases prepared_envRead_cases hr with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ |
          ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · cases hid
          rcases read_prepared_payload hread with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ |
            ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
          · cases hid'
          · cases hid'
          · cases hid'
          · rw [hn]
            decide
        · cases hid
        · cases hid
        · cases hid
        · cases hid
        · cases hid
  have allPositive {i j : LoanId} {n : Nat}
      (h : BorrowDep (post_env history) i j n) : 0 < n := by
    induction h with
    | single h => exact positive h
    | trans heq h₀ h₁ ih₀ ih₁ =>
        rw [heq]
        omega
  intro i n h
  exact allPositive h

private theorem prepared_BC_image : (post_env history).toBC = Ω.toBC := by
  simp [post_env, Ω, Env.toBC, Env.curFrame, Env.bindings, bindingsToBC,
    post_cycle, cycle, Value.toBC]

private theorem prepared_not_refine :
    ¬ LegacyRefine D TyVarCtx.empty Γ Ω (post_env history) := by
  intro h
  obtain ⟨v₀, v₁, heq, hcycle, hborrow⟩ :=
    stable_refine h invariant acyclic stable_initial
  have hroot : some (post_cycle history) = some v₀ :=
    congrArg (fun env => env.lookup 0) heq
  cases Option.some.inj hroot
  obtain ⟨P, α, τ_p, τ_c, hr⟩ := hcycle
  have hread : EnvRead (post_env history) ⟨0, P⟩
      (.cyclicMutBorrow ⟨0⟩ α τ_p τ_c payload) := .base rfl hr
  obtain ⟨-, -, hvalue⟩ := prepared_borrow_origin hread rfl
  simp [post_cycle, payload, post_payload, node, post_node] at hvalue

private theorem old_borrow_payload {π : Path} {v w : Value} {ℓ : LoanId}
    (hr : EnvRead Ω π v) (hid : v.toMutOrCyclicBorrow = some (ℓ, w)) :
    ℓ = ⟨0⟩ ∧ w = payload := by
  rcases read_value_cases hr with rfl | rfl | rfl | rfl | rfl | rfl
  · cases hid; exact ⟨rfl, rfl⟩
  · cases hid
  · cases hid
  · cases hid
  · cases hid
  · cases hid

private theorem new_borrow_payload {π : Path} {v w : Value} {ℓ : LoanId}
    (hr : EnvRead (post_env history) π v) (hid : v.toMutOrCyclicBorrow = some (ℓ, w)) :
    ℓ = ⟨0⟩ ∧ w = post_payload history := by
  rcases prepared_envRead_cases hr with ⟨-, rfl⟩ | ⟨-, rfl⟩ | ⟨-, rfl⟩ |
    ⟨-, rfl⟩ | ⟨-, rfl⟩ | ⟨-, rfl⟩
  · cases hid; exact ⟨rfl, rfl⟩
  · cases hid
  · cases hid
  · cases hid
  · cases hid
  · cases hid

private theorem old_direct_graph {i j : LoanId} {n : Nat} :
    DirectBorrowDep Ω i j n ↔ i = ⟨0⟩ ∧ j = ⟨0⟩ ∧ n = 1 := by
  constructor
  · intro h
    cases h with
    | borrow hr hid hread hid' hn =>
        obtain ⟨rfl, rfl⟩ := old_borrow_payload hr hid
        rcases read_payload hread with ⟨-, rfl⟩ | ⟨-, rfl⟩ | ⟨-, rfl⟩ | ⟨-, rfl⟩
        · cases hid'
        · cases hid'
        · cases hid'
        · cases hid'
    | loan hr hid hread hid' hn =>
        obtain ⟨rfl, rfl⟩ := old_borrow_payload hr hid
        rcases read_payload hread with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ |
          ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · cases hid'
        · cases hid'
        · cases hid'
        · cases hid'
          exact ⟨rfl, rfl, hn⟩
  · rintro ⟨rfl, rfl, rfl⟩
    exact .loan (P := [.loan, .field 0, .deref]) read_cycle rfl
      (.shrLoan rfl rfl (.fieldAdt rfl rfl rfl
        (.derefBox rfl rfl (.base rfl rfl)))) rfl rfl

private theorem new_direct_graph {i j : LoanId} {n : Nat} :
    DirectBorrowDep (post_env history) i j n ↔ i = ⟨0⟩ ∧ j = ⟨0⟩ ∧ n = 1 := by
  constructor
  · intro h
    cases h with
    | borrow hr hid hread hid' hn =>
        obtain ⟨rfl, rfl⟩ := new_borrow_payload hr hid
        rcases read_prepared_payload hread with ⟨-, rfl⟩ | ⟨-, rfl⟩ |
          ⟨-, rfl⟩ | ⟨-, rfl⟩
        · cases hid'
        · cases hid'
        · cases hid'
        · cases hid'
    | loan hr hid hread hid' hn =>
        obtain ⟨rfl, rfl⟩ := new_borrow_payload hr hid
        rcases read_prepared_payload hread with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ |
          ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · cases hid'
        · cases hid'
        · cases hid'
        · cases hid'
          exact ⟨rfl, rfl, hn⟩
  · rintro ⟨rfl, rfl, rfl⟩
    exact .loan (P := [.loan, .field 0, .deref]) prepared_read_cycle rfl
      (.shrLoan rfl rfl (.fieldAdt rfl rfl rfl
        (.derefBox rfl rfl (.base rfl rfl)))) rfl rfl

private theorem prepared_loan_ids : (post_env history).loanSet = Ω.loanSet := by
  simp [post_env, Ω, Env.loanSet, Env.loans, Env.bindings, Value.loans, Values.loans,
    post_cycle, post_payload, post_node, post_loan,
    cycle, payload, node, loan]

private theorem post_check_binding
    (hwf : (post_cycle history).WellFormed D TyVarCtx.empty Γ ∅ false)
    (hlive : (post_cycle history).AllValidLifetimes Γ) :
    CheckBinding D TyVarCtx.empty Γ Ω 0 (post_cycle history) := by
  refine ⟨⟨.named "cycle", .tuple []⟩, cycle, rfl, hwf, hlive, ?_, ?_,
    by simp, by simp [Ω, Env.curFrame, Env.bindings]⟩
  · intro Q ℓ α_b₀ α_b τ_p v_c hr
    have hread : EnvRead (post_env history) ⟨0, Q⟩
        (.mutBorrow ℓ α_b₀ α_b τ_p v_c) := .base rfl hr
    obtain ⟨-, -, heq⟩ := prepared_borrow_origin hread rfl
    cases heq
  · intro Q ℓ P α₀ τ₀ α τ hr
    have hread : EnvRead (post_env history) ⟨0, Q⟩
        (.shrBorrow ℓ P α₀ τ₀ α τ) := .base rfl hr
    rcases prepared_envRead_cases hread with ⟨-, heq⟩ | ⟨-, heq⟩ | ⟨-, heq⟩ |
      ⟨-, heq⟩ | ⟨-, heq⟩ | ⟨hbad, -⟩
    · cases heq
    · cases heq
    · cases heq
    · cases heq
    · cases heq
    · cases hbad

end PostHistory

private theorem prepared_live : prepared_cycle.AllValidLifetimes Γ := by
  simp [post_cycle, post_payload, post_node, post_loan,
    prepared_future, τ_f, σ, δ, Value.AllValidLifetimes,
    Values.AllValidLifetimes, BC.Value.AllValidLifetimes,
    BC.Values.AllValidLifetimes, BC.LftLiveOpt, BC.LftLive, Γ]

private theorem prepared_invariant :
    Env.SimInvariant D TyVarCtx.empty Γ [] prepared_env :=
  post_invariant prepared_cycle_wf prepared_payload_base prepared_node_shared_old prepared_live

private theorem prepared_check_binding :
    CheckBinding D TyVarCtx.empty Γ Ω 0 prepared_cycle :=
  post_check_binding prepared_cycle_wf prepared_live

/-- A stronger PREPENDED CML base, paired with exposing its retained constructor,
    gives a fully invariant, BC-invisible poststate for the cyclic-field example.
    The retained payload has both the new base and the unchanged CMB current type.
    The latest future, loan IDs, and every counted direct dependency are unchanged.
    Shared typing can select the new first future and support the deeper view.

    This is a concrete poststate witness, not a proposed rule or a general
    preservation theorem: LegacyRefine cannot reach it. The old folded payload
    cannot have the stronger base type, so annotation-only mutation is invalid. -/
theorem prepended_cyclic_view_witness :
    ∃ (D : BC.DeclCtx) (Γ : BC.LftCtx) (Ω Ω_p : Env),
      let τ_f := BC.Value.shrLoan (some ⟨"a"⟩) (.adt "T" [] [])
      let τ'_f := BC.Value.shrLoan (some ⟨"a"⟩)
        (.cons "T" 0 [] [] [.box (.adt "T" [] [])])
      let v_c := Value.shrLoan true ⟨1⟩ (some ⟨"a"⟩)
        (.adt "T" (some 0) false [] []
          [.box (.cyclicMutLoan true ⟨0⟩ none τ_f [])])
      let v'_n := Value.adt "T" (some 0) true [] []
        [.box (.cyclicMutLoan true ⟨0⟩ none τ'_f [τ_f])]
      let v'_c := Value.shrLoan true ⟨1⟩ (some ⟨"a"⟩) v'_n
      D.WellFormed ∧
      (∀ f f_d, D.HasFunDecl f f_d →
        ∀ hwf : f_d.WellFormed D, f_d.BorrowChecks D hwf) ∧
      ((Γ.live : Set Lifetime).Finite ∧ (Γ.frozen : Set Lifetime).Finite ∧
        (Γ.constraints : Set BC.LftConstraint).Finite) ∧
      Env.SimInvariant D TyVarCtx.empty Γ [] Ω ∧ Ω.BorrowDepAcyclic ∧
      Env.SimInvariant D TyVarCtx.empty Γ [] Ω_p ∧ Ω_p.BorrowDepAcyclic ∧
      Ω_p.toBC = Ω.toBC ∧ Ω_p.loanSet = Ω.loanSet ∧
      CheckBinding D TyVarCtx.empty Γ Ω 0
        (.cyclicMutBorrow ⟨0⟩ none τ_f τ_f v'_c) ∧
      EnvRead Ω ⟨0, []⟩ (.cyclicMutBorrow ⟨0⟩ none τ_f τ_f v_c) ∧
      EnvRead Ω_p ⟨0, []⟩ (.cyclicMutBorrow ⟨0⟩ none τ_f τ_f v'_c) ∧
      EnvRead Ω_p ⟨0, [.cycle, .loan, .field 0, .deref]⟩
        (.cyclicMutLoan true ⟨0⟩ none τ'_f [τ_f]) ∧
      EnvRead Ω_p ⟨1, []⟩
        (.shrBorrow ⟨1⟩ [] ⟨"a"⟩ (.cons "T" 0 [] [] [.box (.adt "T" [] [])])
          (some ⟨"a"⟩) (.cons "T" 0 [] [] [.box (.adt "T" [] [])])) ∧
      (∀ Α, subtypeSequence D TyVarCtx.empty Γ Α τ'_f [τ_f]) ∧
      latestFuture τ'_f [τ_f] = τ_f ∧
      ToBC (.cyclicMutLoan true ⟨0⟩ none τ'_f [τ_f]) (.mutLoan none τ_f) ∧
      HasType D TyVarCtx.empty Γ ∅ v'_c τ'_f ∧
      HasType D TyVarCtx.empty Γ ∅ v'_c τ_f ∧
      ¬ HasType D TyVarCtx.empty Γ ∅ v_c τ'_f ∧
      ¬ HasType D TyVarCtx.empty Γ ∅
        (.shrLoan true ⟨1⟩ (some ⟨"a"⟩)
          (.adt "T" (some 0) false [] []
            [.box (.cyclicMutLoan true ⟨0⟩ none τ'_f [τ_f])])) τ'_f ∧
      SharedSubtypeVT D TyVarCtx.empty Γ v'_n
        (.cons "T" 0 [] [] [.box (.cons "T" 0 [] [] [.box (.adt "T" [] [])])]) ∧
      (∀ i j n, DirectBorrowDep Ω i j n ↔ DirectBorrowDep Ω_p i j n) ∧
      DirectBorrowDep Ω_p ⟨0⟩ ⟨0⟩ 1 ∧
      ¬ LegacyRefine D TyVarCtx.empty Γ Ω Ω_p := by
  refine ⟨D, Γ, Ω, prepared_env, decls_wf, functions_borrow_check,
    context_finite, invariant, acyclic, prepared_invariant, prepared_acyclic,
    prepared_BC_image, prepared_loan_ids, prepared_check_binding,
    read_cycle, prepared_read_cycle,
    prepared_read_loan, .base rfl (.base rfl rfl), ?_, rfl,
    prepared_loan_conversion, prepared_payload_base, prepared_payload_current,
    annotation_alone_fails, annotation_alone_fails, prepared_node_shared,
    ?_, ?_, prepared_not_refine⟩
  · intro Α
    exact ⟨future_prepend Α, trivial⟩
  · intro i j n
    exact old_direct_graph.trans new_direct_graph.symm
  · exact new_direct_graph.mpr ⟨rfl, rfl, rfl⟩

/-- An ordinary lower bound on the new base is sufficient to retain the old
    suffix without storing the removed base as an extra future member. -/
theorem subtypeSequence_replace_base {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : BC.LftCtx}
    {Α : BC.LftSet} {τ_f τ'_f : BC.Value} {τs : List BC.Value}
    (hbase : BC.Subtype D Δ.toBC Γ Α τ'_f τ_f)
    (hseq : subtypeSequence D Δ Γ Α τ_f τs) :
    subtypeSequence D Δ Γ Α τ'_f τs := by
  cases τs with
  | nil => trivial
  | cons τ τs => exact ⟨.transRule hbase hseq.1, hseq.2⟩

/-- A shared lower bound recovers an observation of the removed base, while
    observations selecting the unchanged suffix remain available directly.
    This says nothing about ordinary validity of the replacement's future chain. -/
theorem cyclic_base_observation {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : BC.LftCtx}
    {vis : Bool} {ℓ : LoanId} {α β : Option Lifetime}
    {τ_f τ'_f τ_view τ : BC.Value} {τs : List BC.Value}
    (hD : D.WellFormed) (hw : τ'_f.WellFormed D Δ.toBC)
    (hbase : BC.SharedSubtype D Δ.toBC Γ τ'_f τ_f)
    (hmem : τ_view ∈ τ_f :: τs)
    (hview : BC.SharedSubtype D Δ.toBC Γ (.mutLoan β τ_view) τ) :
    SharedSubtypeVT D Δ Γ (.cyclicMutLoan vis ℓ α τ'_f τs) τ := by
  rcases List.mem_cons.mp hmem with rfl | hmem
  · refine .cyclicMutLoan (β := β) (τ_view := τ'_f) rfl (by simp) ?_
    have hwLoan : (BC.Value.mutLoan β τ'_f).WellFormed D Δ.toBC :=
      BC.Value.WellFormed.mutLoan_iff.mpr hw
    exact BC.SharedSubtype.trans hD hwLoan (.mutLoan rfl rfl (.refl rfl) hbase) hview
  · exact .cyclicMutLoan rfl (List.mem_cons_of_mem _ hmem) hview

/-- Replacing the base does not change the latest future of a nonempty suffix. -/
theorem latestFuture_replace_base_nonempty {τ_f τ'_f : BC.Value} {τs : List BC.Value}
    (hne : τs ≠ []) : latestFuture τ'_f τs = latestFuture τ_f τs := by
  cases τs with
  | nil => exact (hne rfl).elim
  | cons τ τs => rfl

private theorem replacement_loan_wf (Α : BC.LftSet) (allow : Bool) :
    (post_loan []).WellFormed D TyVarCtx.empty Γ Α allow :=
  ⟨by simp, trivial, prepared_future_wf _, by simp⟩

private theorem replacement_loan_conversion :
    ToBC (post_loan []) (.mutLoan none prepared_future) :=
  .cyclicMutLoanVisible rfl rfl

private theorem replacement_field_subtype :
    BC.Subtype D TyVarCtx.empty.toBC Γ {some ⟨"a"⟩}
      (.mutLoan none prepared_future) δ :=
  .mutLoanDeadLeft rfl rfl .empty
    (.shrLoanSubsumed (α := some ⟨"a"⟩) rfl rfl
      (by simp) (.refl rfl) (constructor_folds _))

private theorem replacement_loan_typed :
    HasType D TyVarCtx.empty Γ {some ⟨"a"⟩} (post_loan []) δ :=
  ⟨_, replacement_loan_conversion, replacement_field_subtype⟩

private theorem replacement_payload_base :
    HasType D TyVarCtx.empty Γ ∅ (post_payload []) prepared_future := by
  obtain ⟨τ, ht, hs⟩ := post_node_typed replacement_loan_typed
  exact ⟨.shrLoan (some ⟨"a"⟩) τ, .shrLoanVisible rfl ht rfl,
    .shrLoan rfl rfl (.refl rfl) hs⟩

private theorem replacement_payload_current :
    HasType D TyVarCtx.empty Γ ∅ (post_payload []) τ_f := by
  obtain ⟨τ, ht, hs⟩ := replacement_payload_base
  exact ⟨τ, ht, .transRule hs (future_prepend ∅)⟩

private theorem replacement_cycle_wf :
    (post_cycle []).WellFormed D TyVarCtx.empty Γ ∅ false :=
  ⟨.refl rfl, .empty, replacement_payload_current,
    ⟨by simp, post_node_wf (replacement_loan_wf _ _) replacement_loan_typed⟩,
    future_wf _, future_wf _⟩

private theorem replacement_loan_shared :
    SharedSubtypeVT D TyVarCtx.empty Γ (post_loan []) σ :=
  .cyclicMutLoan (τ_view := prepared_future) rfl (by simp)
    (.mutLoanDeadLeft rfl rfl .empty (.shrLoanLeft rfl rfl (.refl rfl)))

private theorem replacement_loan_shared_old :
    SharedSubtypeVT D TyVarCtx.empty Γ (post_loan []) δ := by
  apply cyclic_base_observation (τ_f := τ_f) (τ_view := τ_f) (β := none)
    decls_wf (prepared_future_wf _) ((future_prepend ∅).toShared decls_wf
      (prepared_future_wf _)) (by simp)
  exact .mutLoanDeadLeft rfl rfl .empty (.shrLoanLeft rfl rfl (.refl rfl))

private theorem replacement_live : (post_cycle []).AllValidLifetimes Γ := by
  simp [post_cycle, post_payload, post_node, post_loan,
    prepared_future, τ_f, σ, δ, Value.AllValidLifetimes,
    Values.AllValidLifetimes, BC.Value.AllValidLifetimes,
    BC.Values.AllValidLifetimes, BC.LftLiveOpt, BC.LftLive, Γ]

private theorem replacement_invariant :
    Env.SimInvariant D TyVarCtx.empty Γ [] (post_env []) :=
  post_invariant replacement_cycle_wf replacement_payload_base
    (post_node_shared_field replacement_loan_shared_old) replacement_live

private theorem replacement_local_BC_changes : (post_loan []).toBC ≠ loan.toBC := by
  simp [post_loan, loan, Value.toBC, latestFuture, prepared_future, τ_f, σ, δ]

/-- Minimal base replacement also works for the concrete cyclic-field example:
    the old empty suffix stays empty. The CML's own BC image changes, but the
    complete environment image does not. The altered physical field and retained
    payload satisfy their ordinary typing contracts, and the original shared
    observation is recovered through the stronger replacement base.

    This poststate passes CheckBinding and the full invariant, with exactly the
    old counted graph. It cannot be produced by the historical LegacyRefine
    fragment; an actual current cyclic refinement is constructed below. -/
theorem replacement_only_cyclic_view_witness :
    ∃ (D : BC.DeclCtx) (Γ : BC.LftCtx) (Ω Ω_p : Env),
      let τ_f := BC.Value.shrLoan (some ⟨"a"⟩) (.adt "T" [] [])
      let τ'_f := BC.Value.shrLoan (some ⟨"a"⟩)
        (.cons "T" 0 [] [] [.box (.adt "T" [] [])])
      let v_c := Value.shrLoan true ⟨1⟩ (some ⟨"a"⟩)
        (.adt "T" (some 0) false [] []
          [.box (.cyclicMutLoan true ⟨0⟩ none τ_f [])])
      let v'_n := Value.adt "T" (some 0) true [] []
        [.box (.cyclicMutLoan true ⟨0⟩ none τ'_f [])]
      let v'_c := Value.shrLoan true ⟨1⟩ (some ⟨"a"⟩) v'_n
      D.WellFormed ∧
      (∀ f f_d, D.HasFunDecl f f_d →
        ∀ hwf : f_d.WellFormed D, f_d.BorrowChecks D hwf) ∧
      ((Γ.live : Set Lifetime).Finite ∧ (Γ.frozen : Set Lifetime).Finite ∧
        (Γ.constraints : Set BC.LftConstraint).Finite) ∧
      Env.SimInvariant D TyVarCtx.empty Γ [] Ω ∧ Ω.BorrowDepAcyclic ∧
      Env.SimInvariant D TyVarCtx.empty Γ [] Ω_p ∧ Ω_p.BorrowDepAcyclic ∧
      Ω_p.toBC = Ω.toBC ∧ Ω_p.loanSet = Ω.loanSet ∧
      CheckBinding D TyVarCtx.empty Γ Ω 0
        (.cyclicMutBorrow ⟨0⟩ none τ_f τ_f v'_c) ∧
      EnvRead Ω ⟨0, []⟩ (.cyclicMutBorrow ⟨0⟩ none τ_f τ_f v_c) ∧
      EnvRead Ω_p ⟨0, []⟩ (.cyclicMutBorrow ⟨0⟩ none τ_f τ_f v'_c) ∧
      EnvRead Ω_p ⟨0, [.cycle, .loan, .field 0, .deref]⟩
        (.cyclicMutLoan true ⟨0⟩ none τ'_f []) ∧
      EnvRead Ω_p ⟨1, []⟩
        (.shrBorrow ⟨1⟩ [] ⟨"a"⟩ (.cons "T" 0 [] [] [.box (.adt "T" [] [])])
          (some ⟨"a"⟩) (.cons "T" 0 [] [] [.box (.adt "T" [] [])])) ∧
      (∀ Α, subtypeSequence D TyVarCtx.empty Γ Α τ'_f []) ∧
      latestFuture τ'_f [] = τ'_f ∧
      ToBC (.cyclicMutLoan true ⟨0⟩ none τ'_f []) (.mutLoan none τ'_f) ∧
      (Value.cyclicMutLoan true ⟨0⟩ none τ'_f []).toBC ≠
        (Value.cyclicMutLoan true ⟨0⟩ none τ_f []).toBC ∧
      HasType D TyVarCtx.empty Γ {some ⟨"a"⟩}
        (.box (.cyclicMutLoan true ⟨0⟩ none τ'_f [])) (.box (.adt "T" [] [])) ∧
      HasType D TyVarCtx.empty Γ ∅ v'_c τ'_f ∧
      HasType D TyVarCtx.empty Γ ∅ v'_c τ_f ∧
      SharedSubtypeVT D TyVarCtx.empty Γ v'_n
        (.cons "T" 0 [] [] [.box (.adt "T" [] [])]) ∧
      SharedSubtypeVT D TyVarCtx.empty Γ v'_n
        (.cons "T" 0 [] [] [.box (.cons "T" 0 [] [] [.box (.adt "T" [] [])])]) ∧
      (∀ i j n, DirectBorrowDep Ω i j n ↔ DirectBorrowDep Ω_p i j n) ∧
      DirectBorrowDep Ω_p ⟨0⟩ ⟨0⟩ 1 ∧
      ¬ LegacyRefine D TyVarCtx.empty Γ Ω Ω_p := by
  refine ⟨D, Γ, Ω, post_env [], decls_wf, functions_borrow_check,
    context_finite, invariant, acyclic, replacement_invariant, prepared_acyclic,
    prepared_BC_image, prepared_loan_ids,
    post_check_binding replacement_cycle_wf replacement_live,
    read_cycle, prepared_read_cycle, prepared_read_loan,
    .base rfl (.base rfl rfl), fun _ => trivial, rfl,
    replacement_loan_conversion, replacement_local_BC_changes, ?_,
    replacement_payload_base, replacement_payload_current,
    post_node_shared_field replacement_loan_shared_old,
    post_node_shared_field replacement_loan_shared, ?_, ?_, prepared_not_refine⟩
  · exact ⟨.box (.mutLoan none prepared_future),
      .box rfl replacement_loan_conversion rfl, .box rfl rfl replacement_field_subtype⟩
  · intro i j n
    exact old_direct_graph.trans new_direct_graph.symm
  · exact new_direct_graph.mpr ⟨rfl, rfl, rfl⟩

private theorem replacement_repr :
    CyclicRepr D TyVarCtx.empty Γ cycle (post_cycle []) := by
  refine ⟨rfl, rfl, rfl, rfl, ?_⟩
  refine ⟨rfl, rfl, rfl, ?_⟩
  refine ⟨rfl, rfl, rfl, rfl, Or.inr ⟨rfl, rfl⟩, ?_⟩
  refine ⟨?_, trivial⟩
  exact ⟨rfl, rfl, rfl,
    (future_prepend ∅).toShared decls_wf (prepared_future_wf _), .nil⟩

private theorem replacement_pairs : CyclicPairs D TyVarCtx.empty Γ (post_cycle []) := by
  intro Pi vis ℓ α τ τs hr
  have hl : EnvRead (post_env []) ⟨0, Pi⟩ (.cyclicMutLoan vis ℓ α τ τs) :=
    .base rfl hr
  rcases prepared_loan_origin hl rfl with ⟨-, -, heq⟩ | ⟨-, -, heq⟩
  · cases heq
  · cases heq
    exact ⟨[], none, τ_f, τ_f, post_payload [], .base rfl rfl, replacement_payload_base⟩

private theorem replacement_cyclic_step :
    DirectRefine D TyVarCtx.empty Γ Ω (post_env []) :=
  .cyclic (i := 0) (v := cycle) rfl replacement_repr
    (post_check_binding replacement_cycle_wf replacement_live)
    replacement_pairs (.base rfl (.base rfl rfl) rfl)

private def recovery_borrow (τ₀ τ : BC.Value) : Value :=
  .shrBorrow ⟨1⟩ [] ⟨"a"⟩ τ₀ (some ⟨"a"⟩) τ

private def recovery_env (τ₀ τ : BC.Value) : Env :=
  ⟨[.binding ⟨.named "cycle", .tuple []⟩ (post_cycle []),
    .binding ⟨.named "borrow", .tuple []⟩ (recovery_borrow τ₀ τ)]⟩

private theorem deep_subtype (Α : BC.LftSet) :
    BC.Subtype D TyVarCtx.empty.toBC Γ Α σ' σ := by
  refine .cons rfl rfl (.refl rfl) rfl ?_
  intro k hk
  have hk0 : k = 0 := by simp at hk; omega
  subst k
  exact .box rfl rfl (constructor_folds Α)

private theorem deep_wf : σ'.WellFormed D TyVarCtx.empty.toBC :=
  ((deep_subtype ∅).wellFormed_iff decls_wf).mpr (σ_wf _)

private theorem deep_shared : BC.SharedSubtype D TyVarCtx.empty.toBC Γ σ' σ :=
  (deep_subtype ∅).toShared decls_wf deep_wf

private theorem deep_live : σ'.AllValidLifetimes Γ := by
  simp [σ', σ, δ, BC.Value.AllValidLifetimes, BC.Values.AllValidLifetimes]

private theorem recovery_read_leaf {τ₀ τ : BC.Value} {P : PathElems} {w : Value}
    (h : Read (recovery_borrow τ₀ τ) P w) :
    P = [] ∧ w = recovery_borrow τ₀ τ := by
  apply read_leaf ?_ h
  intro e
  cases e with
  | var | deref | loan | cycle | bot | field => rfl

private theorem recovery_check {τ₀ τ_old τ : BC.Value}
    (hs : BC.SharedSubtype D TyVarCtx.empty.toBC Γ σ' τ)
    (hw : τ.WellFormed D TyVarCtx.empty.toBC) (hlive : τ.AllValidLifetimes Γ) :
    CheckBinding D TyVarCtx.empty Γ (recovery_env τ₀ τ_old) 1
      (recovery_borrow σ' τ) := by
  refine ⟨⟨.named "borrow", .tuple []⟩, recovery_borrow τ₀ τ_old, rfl,
    ⟨.refl rfl, hs, deep_wf, hw⟩, ?_, ?_, ?_, by simp,
    by simp [recovery_env, Env.curFrame, Env.bindings]⟩
  · exact ⟨by simp [BC.LftLive, Γ], deep_live, by simp [BC.LftLiveOpt, BC.LftLive, Γ],
      hlive⟩
  · intro Q ℓ α₀ α τ_p c hr
    obtain ⟨rfl, heq⟩ := recovery_read_leaf hr
    cases heq
  · intro Q ℓ P α₀ τ₀ α τ hr
    obtain ⟨rfl, heq⟩ := recovery_read_leaf hr
    cases heq
    exact ⟨⟨0, [.cycle]⟩, ⟨0, [.cycle, .loan]⟩, true, some ⟨"a"⟩,
      post_node [], post_node [],
      .base rfl (.cyclicMutBorrow rfl rfl (.base rfl rfl)),
      .refl rfl, .base rfl rfl, post_node_shared_field replacement_loan_shared⟩

private theorem recovery_initial_step :
    DirectRefine D TyVarCtx.empty Γ (post_env []) (recovery_env σ' σ) := by
  have hlive : σ.AllValidLifetimes Γ := by
    simp [σ, δ, BC.Value.AllValidLifetimes, BC.Values.AllValidLifetimes]
  exact .initial (i := 1) (Pi := []) rfl (.base rfl rfl)
    deep_shared deep_shared (.base rfl rfl)
    (recovery_check deep_shared (σ_wf _) hlive)
    (.base rfl (.base rfl rfl) rfl)

private theorem recovery_current_step :
    DirectRefine D TyVarCtx.empty Γ (recovery_env σ' σ) (recovery_env σ' σ') :=
  .current (i := 1) (Pi := []) rfl rfl (by decide) (.refl rfl) deep_shared
    (.base rfl rfl) (recovery_check (.refl rfl) deep_wf deep_live)
    (.base rfl (.base rfl rfl) rfl)

private theorem recovery_refine :
    Refine D TyVarCtx.empty Γ Ω (recovery_env σ' σ') :=
  .step replacement_cyclic_step
    (.step recovery_initial_step (.step recovery_current_step (.refl rfl)))

private theorem recovery_BC_image : (recovery_env σ' σ').toBC = branch_env 0 := by
  have hc : constructor_view 0 = σ := by
    simp [constructor_view, T_d, BC.TypeDecl.fieldTypes, BC.TypeDecl.ctor,
      BC.Value.substDecl, σ, δ]
  simp [recovery_env, recovery_borrow, post_cycle, branch_env, hc,
    Env.toBC, Env.curFrame, Env.bindings, bindingsToBC, Ω, cycle, borrow,
    Value.toBC, BC.Env.update, σ']

private theorem recovery_statement (n : Nat) :
    EvalStmt D TyVarCtx.empty Γ Ω n stmt (.state .unit Γ (recovery_env σ' σ')) := by
  have ht : SharedSubtypeVT D TyVarCtx.empty Γ node (constructor_view 0) := by
    simpa [constructor_view, T_d, BC.TypeDecl.fieldTypes, BC.TypeDecl.ctor,
      BC.Value.substDecl, σ, δ] using node_shared
  exact .matchAdt (l := 0) rfl access selected has_decl rfl ht
    (branch_env_write 0) recovery_refine recovery_BC_image (.empty rfl .refl rfl)

/-- The former cyclic-field obstruction now has an actual cyclic/initial/current
    refinement trace and a successful constructor-0 match at every fuel.
    The chosen BC write and original Place witness are retained exactly, and
    full output invariants come from universal four-generator preservation. -/
theorem replacement_only_match_recovery :
    ∃ (D : BC.DeclCtx) (Γ : BC.LftCtx) (Ω Ω₁ Ω₂ Ω₃ : Env)
      (v v' : Value) (p : BC.Place) (Out : Set BC.Outcome)
      (T_d : BC.TypeDecl) (π_BC : BC.Path) (π_v : Path) (vs : List Value),
      D.WellFormed ∧
      (∀ f f_d, D.HasFunDecl f f_d →
        ∀ hwf : f_d.WellFormed D, f_d.BorrowChecks D hwf) ∧
      D.HasTypeDecl "T" T_d ∧ T_d.constructors.length = 2 ∧
      ((Γ.live : Set Lifetime).Finite ∧ (Γ.frozen : Set Lifetime).Finite ∧
        (Γ.constraints : Set BC.LftConstraint).Finite) ∧
      Env.SimInvariant D TyVarCtx.empty Γ [] Ω ∧ Ω.BorrowDepAcyclic ∧
      BC.EnvAccess Γ Ω.toBC p .immut (.adt "T" [] []) π_BC ∧
      Place Γ Ω p .immut (.adt "T" (some 0) false [] [] vs) π_v ∧
      BC.EnvWrite Ω.toBC π_BC
        (.cons "T" 0 [] [] (T_d.fieldTypes 0 [] [])) Ω₃.toBC ∧
      Ω.lookup 0 = some v ∧ CyclicRepr D TyVarCtx.empty Γ v v' ∧
      CheckBinding D TyVarCtx.empty Γ Ω 0 v' ∧ CyclicPairs D TyVarCtx.empty Γ v' ∧
      EnvWrite Ω ⟨0, []⟩ v' Ω₁ ∧
      DirectRefine D TyVarCtx.empty Γ Ω Ω₁ ∧
      DirectRefine D TyVarCtx.empty Γ Ω₁ Ω₂ ∧
      DirectRefine D TyVarCtx.empty Γ Ω₂ Ω₃ ∧
      Ω₁.toBC = Ω.toBC ∧ Refine D TyVarCtx.empty Γ Ω Ω₃ ∧
      Env.SimInvariant D TyVarCtx.empty Γ [] Ω₁ ∧ Ω₁.BorrowDepAcyclic ∧
      Env.SimInvariant D TyVarCtx.empty Γ [] Ω₃ ∧ Ω₃.BorrowDepAcyclic ∧
      BC.EvalStmt D TyVarCtx.empty.toBC Γ Ω.toBC (.match p [(0, []), (1, [])]) Out ∧
      (∀ n, EvalStmt D TyVarCtx.empty Γ Ω n
        (.match p [(0, []), (1, [])]) (.state .unit Γ Ω₃)) ∧
      Outcome.Sim D TyVarCtx.empty Out (.state .unit Γ Ω₃) := by
  obtain ⟨hi₁, ha₁⟩ := replacement_cyclic_step.preserves invariant acyclic
  obtain ⟨hi₃, ha₃⟩ := recovery_refine.preserves invariant acyclic
  refine ⟨D, Γ, Ω, post_env [], recovery_env σ' σ, recovery_env σ' σ',
    cycle, post_cycle [], p, branch_outcomes, T_d,
    ⟨1, [.deref, .field 0, .deref]⟩, ⟨0, [.cycle, .loan]⟩, [.box loan],
    decls_wf, functions_borrow_check, has_decl, rfl,
    context_finite, invariant, acyclic, access, selected, ?_, rfl, replacement_repr,
    post_check_binding replacement_cycle_wf replacement_live, replacement_pairs,
    .base rfl (.base rfl rfl) rfl, replacement_cyclic_step,
    recovery_initial_step, recovery_current_step, prepared_BC_image,
    recovery_refine, hi₁, ha₁, hi₃, ha₃, bc_statement, recovery_statement, ?_⟩
  · rw [recovery_BC_image]
    exact branch_env_write 0
  · refine ⟨hi₃, ha₃, ?_⟩
    rw [recovery_BC_image]
    simp [branch_outcomes]

/- A nonempty fixed suffix is a separate recursive-preparation case. Unlike
   the earlier empty-suffix example, its local latest future cannot change. -/
private def suffix_env (τ₀ τ : BC.Value) : Env :=
  ⟨[.binding ⟨.named "cycle", .tuple []⟩ prepared_cycle,
    .binding ⟨.named "borrow", .tuple []⟩ (recovery_borrow τ₀ τ)]⟩
private def suffix_source : Env := suffix_env σ' σ'
private def suffix_place : BC.Place := ⟨"borrow", [.deref, .field 0, .deref, .field 0, .deref]⟩
private def suffix_target : BC.Value := .cons "T" 0 [] [] [.box σ']
private def suffix_loan (θ : BC.Value) : Value := .cyclicMutLoan true ⟨0⟩ none θ [τ_f]
private def suffix_node (θ : BC.Value) : Value :=
  .adt "T" (some 0) true [] [] [.box (suffix_loan θ)]
private def suffix_payload (θ : BC.Value) : Value :=
  .shrLoan true ⟨1⟩ (some ⟨"a"⟩) (suffix_node θ)
private def suffix_image : BC.Value := .cons "T" 0 [] [] [.box (.mutLoan none τ_f)]

private theorem suffix_check {τ₀ τ_old τ : BC.Value}
    (hs : BC.SharedSubtype D TyVarCtx.empty.toBC Γ σ' τ)
    (hw : τ.WellFormed D TyVarCtx.empty.toBC) (hl : τ.AllValidLifetimes Γ) :
    CheckBinding D TyVarCtx.empty Γ (suffix_env τ₀ τ_old) 1 (recovery_borrow σ' τ) := by
  refine ⟨⟨.named "borrow", .tuple []⟩, recovery_borrow τ₀ τ_old, rfl,
    ⟨.refl rfl, hs, deep_wf, hw⟩, ?_, ?_, ?_, by simp,
    by simp [suffix_env, Env.curFrame, Env.bindings]⟩
  · exact ⟨by simp [BC.LftLive, Γ], deep_live, by simp [BC.LftLiveOpt, BC.LftLive, Γ], hl⟩
  · intro Q ℓ α₀ α τ_p c hr
    obtain ⟨rfl, heq⟩ := recovery_read_leaf hr
    cases heq
  · intro Q ℓ P α₀ τ₀ α τ hr
    obtain ⟨rfl, heq⟩ := recovery_read_leaf hr
    cases heq
    exact ⟨⟨0, [.cycle]⟩, ⟨0, [.cycle, .loan]⟩, true, some ⟨"a"⟩,
      prepared_node, prepared_node,
      .base rfl (.cyclicMutBorrow rfl rfl (.base rfl rfl)),
      .refl rfl, .base rfl rfl, prepared_node_shared⟩

private theorem suffix_initial_step :
    DirectRefine D TyVarCtx.empty Γ prepared_env (suffix_env σ' σ) := by
  have hl : σ.AllValidLifetimes Γ := by
    simp [σ, δ, BC.Value.AllValidLifetimes, BC.Values.AllValidLifetimes]
  exact .initial (i := 1) (Pi := []) rfl (.base rfl rfl) deep_shared deep_shared
    (.base rfl rfl) (suffix_check deep_shared (σ_wf _) hl)
    (.base rfl (.base rfl rfl) rfl)

private theorem suffix_current_step :
    DirectRefine D TyVarCtx.empty Γ (suffix_env σ' σ) suffix_source :=
  .current (i := 1) (Pi := []) rfl rfl (by decide) (.refl rfl) deep_shared
    (.base rfl rfl) (suffix_check (.refl rfl) deep_wf deep_live)
    (.base rfl (.base rfl rfl) rfl)

private theorem suffix_invariant :
    Env.SimInvariant D TyVarCtx.empty Γ [] suffix_source ∧ suffix_source.BorrowDepAcyclic := by
  obtain ⟨hi, ha⟩ := suffix_initial_step.preserves prepared_invariant prepared_acyclic
  exact suffix_current_step.preserves hi ha

private theorem suffix_read_cycle : EnvRead suffix_source ⟨0, []⟩ prepared_cycle :=
  .base rfl (.base rfl rfl)

private theorem suffix_read_payload :
    EnvRead suffix_source ⟨0, [.cycle]⟩ prepared_payload :=
  .base rfl (.cyclicMutBorrow rfl rfl (.base rfl rfl))

private theorem suffix_selected :
    Place Γ suffix_source suffix_place .immut prepared_node ⟨0, [.cycle, .loan]⟩ :=
  .base (i := 1) rfl rfl
    (.derefShrBorrow rfl suffix_read_payload rfl (.inl rfl)
      (.fieldAdt rfl rfl rfl
        (.derefBox rfl rfl
          (.cyclicMutLoan rfl suffix_read_cycle
            (.enterSharedLoan rfl (by decide)
              (.fieldAdt rfl rfl rfl
                (.derefBox rfl rfl
                  (.cyclicMutLoan rfl suffix_read_cycle
                    (.enterSharedLoan rfl (by decide) (.base rfl rfl))))))))))

private theorem suffix_lookup :
    suffix_source.toBC.lookup 1 = some (.shrBorrow (some ⟨"a"⟩) σ') := by
  simp [suffix_source, suffix_env, recovery_borrow, Env.toBC, Env.curFrame,
    Env.bindings, bindingsToBC, BC.Env.lookup, Value.toBC]

private theorem suffix_access :
    BC.EnvAccess Γ suffix_source.toBC suffix_place .immut δ
      ⟨1, [.deref, .field 0, .deref, .field 0, .deref]⟩ :=
  .base (i := 1) (τ := .shrBorrow (some ⟨"a"⟩) σ') (by decide) suffix_lookup
    (.derefSharedBorrow rfl rfl rfl (.inl rfl)
      (.fieldCons rfl rfl rfl rfl
        (.derefBox rfl rfl rfl
          (.fieldCons rfl rfl rfl rfl (.derefBox rfl rfl rfl (.base rfl rfl rfl)))))) rfl

private theorem suffix_write :
    BC.EnvWrite suffix_source.toBC ⟨1, [.deref, .field 0, .deref, .field 0, .deref]⟩ σ
      (suffix_source.toBC.update 1 (.shrBorrow (some ⟨"a"⟩) suffix_target)) :=
  .base (τ := .shrBorrow (some ⟨"a"⟩) σ') suffix_lookup
    (.derefShrBorrow rfl rfl rfl
      (.fieldCons rfl rfl rfl rfl
        (.derefBox rfl rfl rfl
          (.fieldCons rfl rfl rfl rfl (.derefBox rfl rfl rfl (.base rfl rfl)))))) rfl

private theorem suffix_payload_image (θ : BC.Value) :
    (suffix_payload θ).toBC = .shrLoan (some ⟨"a"⟩) suffix_image := by
  simp [suffix_payload, suffix_node, suffix_loan, Value.toBC, latestFuture, suffix_image]

private theorem suffix_box_image_impossible
    (h : BC.SharedSubtype D TyVarCtx.empty.toBC Γ
      (.box (.mutLoan none τ_f)) (.box σ)) : False := by
  cases h with
  | box hv ht hs =>
      cases hv
      cases ht
      exact shared_no_constructor hs trivial
  | refl heq => cases heq
  | mutBorrow | shrBorrow | mutLoan | shrLoan | tuple | bot
    | mutBorrowDeadRight | shrBorrowDeadRight | mutLoanDeadLeft | shrLoanLeft
    | mutLoanRight | shrLoanRight | adt | cons | consAdt | adtStruct =>
      simp_all only [reduceCtorEq]

private theorem suffix_image_impossible
    (h : BC.SharedSubtype D TyVarCtx.empty.toBC Γ suffix_image σ') : False := by
  cases h with
  | cons hv ht hh hlen hs =>
      cases hv
      cases ht
      exact suffix_box_image_impossible (hs 0 (by simp))
  | refl heq => cases heq
  | mutBorrow | shrBorrow | mutLoan | shrLoan | tuple | box | bot
    | mutBorrowDeadRight | shrBorrowDeadRight | mutLoanDeadLeft | shrLoanLeft
    | mutLoanRight | shrLoanRight | adt | consAdt | adtStruct =>
      simp_all only [suffix_image, σ', reduceCtorEq]

private theorem suffix_sl_image_impossible
    (h : BC.SharedSubtype D TyVarCtx.empty.toBC Γ
      (.shrLoan (some ⟨"a"⟩) suffix_image) σ') : False := by
  cases h with
  | shrLoanLeft hv ht hs =>
      cases hv
      subst ht
      exact suffix_image_impossible hs
  | refl | mutBorrow | shrBorrow | mutLoan | shrLoan | tuple | box | bot
    | mutBorrowDeadRight | shrBorrowDeadRight | mutLoanDeadLeft
    | mutLoanRight | shrLoanRight | adt | cons | consAdt | adtStruct =>
      simp_all only [σ', reduceCtorEq]

private theorem suffix_wrapped_image_impossible {β : Option Lifetime}
    (h : BC.SharedSubtype D TyVarCtx.empty.toBC Γ
      (.mutLoan β (.shrLoan (some ⟨"a"⟩) suffix_image)) σ') : False := by
  cases h with
  | mutLoanDeadLeft hv ht hd hs =>
      cases hv
      subst ht
      exact suffix_sl_image_impossible hs
  | refl | mutBorrow | shrBorrow | mutLoan | shrLoan | tuple | box | bot
    | mutBorrowDeadRight | shrBorrowDeadRight | shrLoanLeft
    | mutLoanRight | shrLoanRight | adt | cons | consAdt | adtStruct =>
      simp_all only [σ', reduceCtorEq]

private theorem suffix_base_obstruction {θ : BC.Value}
    (hw : (suffix_payload θ).WellFormed D TyVarCtx.empty Γ ∅ true)
    (ht : HasType D TyVarCtx.empty Γ ∅ (suffix_payload θ) θ)
    (hs : SharedSubtypeVT D TyVarCtx.empty Γ (suffix_loan θ) σ') : False := by
  obtain ⟨τ, hto, ht⟩ := ht
  have heq := hto.toBC_eq
  subst τ
  have hb := ht.toShared decls_wf hw.toBC
  cases hs with
  | cyclicMutLoan hv hm hs =>
      cases hv
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
      rcases hm with rfl | rfl
      · have hbad := BC.SharedSubtype.trans decls_wf
          (BC.Value.WellFormed.mutLoan_iff.mpr hw.toBC)
          (BC.SharedSubtype.mutLoan rfl rfl (.refl rfl) hb) hs
        rw [suffix_payload_image] at hbad
        exact suffix_wrapped_image_impossible hbad
      · exact shared_no_constructor hs trivial
  | lit | var | tuple | mutBorrow | cyclicMutBorrow | deadMutBorrow
    | deadMutBorrowSkip | shrBorrow | deadShrBorrow | deadShrBorrowSkip
    | mutLoan | virtualMutLoan | fakeMutLoan | virtualMutLoanSkip
    | fakeMutLoanSkip | shrLoan | box | botBot | botEnter | adt | cons
    | bot | shrLoanLeft | mutLoanRight | shrLoanRight
    | mutBorrowDeadRight | shrBorrowDeadRight =>
      simp_all only [suffix_loan, σ', reduceCtorEq]

private theorem suffix_initial_fixed {θ : BC.Value} {w : Value}
    (h : InitialViews D TyVarCtx.empty Γ (suffix_payload θ) w) : w = suffix_payload θ := by
  obtain ⟨v, rfl, hv⟩ := h.invert
  obtain ⟨vs, rfl, hvs⟩ := hv.invert
  cases hvs.forall₂ with
  | cons hbox hnil =>
      cases hnil
      obtain ⟨child, rfl, hchild⟩ := hbox.invert
      rw [hchild.invert]
      rfl

private theorem suffix_cyclic_family {θ : BC.Value} {w : Value}
    (h : FixedSuffixCyclicRepr D TyVarCtx.empty Γ (suffix_payload θ) w) :
    ∃ θ', w = suffix_payload θ' := by
  obtain ⟨v, rfl, hv⟩ := h.views.invert
  obtain ⟨q, vs, rfl, hq, hvs⟩ := hv.invert
  have hq' : q = true := by
    cases hq with
    | inl heq => exact heq
    | inr hbad => cases hbad.1
  subst q
  cases hvs.forall₂ with
  | cons hbox hnil =>
      cases hnil
      obtain ⟨child, rfl, hchild⟩ := hbox.invert
      obtain ⟨θ', history, rfl, hbound, hhistory⟩ := hchild.invert
      have hsource : Read (suffix_payload θ) [.loan, .field 0, .deref] (suffix_loan θ) :=
        .shrLoan rfl rfl (.fieldAdt rfl rfl rfl (.derefBox rfl rfl (.base rfl rfl)))
      obtain ⟨base, hfixed⟩ := h.suffixes hsource
      have heq := hfixed.det
        (.shrLoan rfl rfl (.fieldAdt rfl rfl rfl (.derefBox rfl rfl (.base rfl rfl))))
      cases heq
      exact ⟨θ', rfl⟩

private def SuffixStableCycle (v : Value) : Prop :=
  ∃ P α τ_p τ_c θ, Read v P (.cyclicMutBorrow ⟨0⟩ α τ_p τ_c (suffix_payload θ))

private def SuffixRootChange (Λ : Finset LoanId) (v w : Value) : Prop :=
  RootChange Λ v w ∨ FixedSuffixCyclicRepr D TyVarCtx.empty Γ v w

private theorem SuffixRootChange.cycle {Λ : Finset LoanId} {v w : Value}
    (h : SuffixRootChange Λ v w) (hs : SuffixStableCycle v) : SuffixStableCycle w := by
  obtain ⟨P, α, τ_p, τ_c, θ, hr⟩ := hs
  rcases h with h | h
  · rcases h with h | h | h
    · obtain ⟨Q, β, σ_p, σ_c, hr', htrace⟩ := h.cyclicLinks.borrowTarget hr
      exact ⟨Q, β, σ_p, σ_c, θ, hr'⟩
    · obtain ⟨r, hr', hrel⟩ := h.read hr
      obtain ⟨s, rfl, hs⟩ := hrel.invert
      rw [suffix_initial_fixed hs] at hr'
      exact ⟨P, α, τ_p, τ_c, θ, hr'⟩
    · obtain ⟨r, hr', hrel⟩ := h.read hr
      have heq : r = .cyclicMutBorrow ⟨0⟩ α τ_p τ_c (suffix_payload θ) := hrel.invert
      subst r
      exact ⟨P, α, τ_p, τ_c, θ, hr'⟩
  · obtain ⟨r, hr', hrel⟩ := h.read hr
    obtain ⟨s, rfl, hs⟩ := hrel.views.invert
    have hsub := hrel.subread
      (.cyclicMutBorrow rfl rfl (.base rfl rfl))
      (.cyclicMutBorrow rfl rfl (.base rfl rfl)) hs
    obtain ⟨θ', rfl⟩ := suffix_cyclic_family hsub
    exact ⟨P, α, τ_p, τ_c, θ', hr'⟩

private theorem SuffixRootChange.borrow {Λ : Finset LoanId} {v w : Value}
    (h : SuffixRootChange Λ v w) (hwf : v.WellFormed D TyVarCtx.empty Γ ∅ false)
    (hs : StableBorrow v) : StableBorrow w := by
  rcases h with h | h
  · exact h.borrow hwf hs
  · constructor
    · intro Q ℓ P α₀ τ₀ α τ hr
      obtain ⟨r, hr₀, hrel⟩ := h.views.read_back hr
      obtain ⟨τ', rfl, hcurrent⟩ := hrel.invert_back
      exact hs.metadata hr₀
    · intro Q r hr
      obtain ⟨r₀, hr₀, hrel⟩ := h.views.read_back hr
      exact hrel.loanRecognizer.trans (hs.noLoans hr₀)

private def SuffixStableEnv (Ω' : Env) : Prop :=
  ∃ v₀ v₁, Ω' = ⟨[.binding ⟨.named "cycle", .tuple []⟩ v₀,
    .binding ⟨.named "borrow", .tuple []⟩ v₁]⟩ ∧
    SuffixStableCycle v₀ ∧ StableBorrow v₁

private theorem suffix_stable_initial : SuffixStableEnv suffix_source := by
  refine ⟨prepared_cycle, recovery_borrow σ' σ', rfl,
    ⟨[], none, τ_f, τ_f, prepared_future, .base rfl rfl⟩, ?_⟩
  constructor
  · intro Q ℓ P α₀ τ₀ α τ hr
    obtain ⟨rfl, heq⟩ := recovery_read_leaf hr
    cases heq
    exact ⟨rfl, rfl, rfl⟩
  · intro Q w hr
    obtain ⟨rfl, rfl⟩ := recovery_read_leaf hr
    rfl

private theorem suffix_stable_update {Ω₀ Ω₁ : Env} {i : Nat} {v w : Value}
    (hs : SuffixStableEnv Ω₀) (hwf : Env.WellFormed D TyVarCtx.empty Γ Ω₀)
    (hlook : Ω₀.lookup i = some v) (hout : Ω₁ = Ω₀.update i w)
    (h : SuffixRootChange Ω₀.loanSet v w) : SuffixStableEnv Ω₁ := by
  obtain ⟨b, hb⟩ := Env.mem_bindings_of_lookup hlook
  have hvwf := hwf.bindingsWf (b, _) hb
  subst Ω₁
  obtain ⟨v₀, v₁, rfl, h₀, h₁⟩ := hs
  cases i with
  | zero =>
      have heq : some v₀ = some v := hlook
      cases Option.some.inj heq
      exact ⟨w, v₁, rfl, h.cycle h₀, h₁⟩
  | succ i =>
      cases i with
      | zero =>
          have heq : some v₁ = some v := hlook
          cases Option.some.inj heq
          exact ⟨v₀, w, rfl, h₀, h.borrow hvwf h₁⟩
      | succ i => cases hlook

private theorem suffix_stable_step {Ω₀ Ω₁ : Env}
    (h : FixedSuffixDirectRefine D TyVarCtx.empty Γ Ω₀ Ω₁)
    (hwf : Env.WellFormed D TyVarCtx.empty Γ Ω₀)
    (hs : SuffixStableEnv Ω₀) : SuffixStableEnv Ω₁ := by
  cases h with
  | earlier h =>
      cases h with
      | physical hlook hsub hc hw =>
          exact suffix_stable_update hs hwf hlook (hw.root_eq hlook) (.inl (.inl hsub))
      | initial hlook hr hsub hcurrent hw hc hroot =>
          exact suffix_stable_update hs hwf hlook (hroot.root_eq hlook)
            (.inl (.inr (.inl (InitialViews.of_write hr hsub hw))))
      | current hlook hspine hnonempty hinitial hsub hw hc hroot =>
          obtain ⟨b, old, hget, hnew⟩ := hc
          have hwritten := hnew.1.read_at hw.readback
          have hcomp := hsub.toCompat decls_wf hwritten.2.2.2
          exact suffix_stable_update hs hwf hlook (hroot.root_eq hlook)
            (.inl (.inr (.inr (CurrentViews.of_write hspine hcomp hw))))
  | cyclic hlook hrepr hc hpairs hroot =>
      exact suffix_stable_update hs hwf hlook (hroot.root_eq hlook) (.inr hrepr)

private theorem suffix_stable_refine {Ω₀ Ω₁ : Env}
    (h : FixedSuffixRefine D TyVarCtx.empty Γ Ω₀ Ω₁)
    (hinv : Env.SimInvariant D TyVarCtx.empty Γ [] Ω₀)
    (hacyc : Ω₀.BorrowDepAcyclic) (hs : SuffixStableEnv Ω₀) : SuffixStableEnv Ω₁ := by
  induction h with
  | refl heq => subst_vars; exact hs
  | step hstep htail ih =>
      have hwf := hinv.core.wellFormedAndLive.toWellFormed
      rw [Env.consAnonList_nil] at hwf
      have hs' := suffix_stable_step hstep hwf hs
      obtain ⟨hinv', hacyc'⟩ := hstep.preserves hinv hacyc
      exact ih hinv' hacyc' hs'

private theorem suffix_target_root {v : Value}
    (hwf : v.WellFormed D TyVarCtx.empty Γ ∅ false)
    (hs : StableBorrow v) (hto : v.toBC = .shrBorrow (some ⟨"a"⟩) suffix_target) :
    ∃ η, v = .shrBorrow ⟨1⟩ [] ⟨"a"⟩ η (some ⟨"a"⟩) suffix_target := by
  have hconv := ToBC.total hwf.consIndexed
  rw [hto] at hconv
  rcases toBC_shrBorrow_inv hconv with ⟨ℓ, P, α₀, τ₀, rfl⟩ |
    ⟨inner, rfl⟩ | ⟨ℓ, α₀, α, τ_f, τs, rfl, ht⟩ |
    ⟨ℓ, α, τ_f, τs, rfl, ht⟩ | ⟨ℓ, α, inner, rfl, ht⟩
  · obtain ⟨rfl, rfl, rfl⟩ := hs.metadata (.base rfl rfl)
    exact ⟨τ₀, rfl⟩
  · have hd : BC.LftDead Γ (some ⟨"a"⟩) := by
      cases inner with
      | none => exact hwf.1
      | some w => exact hwf.1
    exact (hd.not_live (by simp [BC.LftLive, Γ])).elim
  · have hfalse := hs.noLoans (.base rfl rfl)
    cases hfalse
  · have hfalse := hs.noLoans (.base rfl rfl)
    cases hfalse
  · rcases hwf.1 rfl with ⟨hfalse, hd⟩ | ⟨γ, hmem, hle, hlive⟩
    · cases hfalse
    · cases hmem

private theorem suffix_node_empty {θ : BC.Value} {Ω' : Env} {π π' : Path}
    {k : Capa} {w : Value} (h : PlaceEval Γ Ω' π (suffix_node θ) [] k w π') :
    w = suffix_node θ := by
  cases h with
  | base hp hw => exact hw
  | derefBox | derefMutBorrow | derefMutBorrowDerefCapa
    | enterDeadMutBorrow | enterDeadShrBorrow | enterSharedLoan | enterVirtualMutLoan
    | enterFakeMutLoan | cyclicMutLoan | enterVirtualBottom | fieldTuple | fieldAdt =>
      simp_all [suffix_node]

private theorem suffix_box_view {θ : BC.Value}
    (h : SharedSubtypeVT D TyVarCtx.empty Γ (.box (suffix_loan θ)) (.box σ')) :
    SharedSubtypeVT D TyVarCtx.empty Γ (suffix_loan θ) σ' := by
  cases h with
  | box hv ht hs => cases hv; cases ht; exact hs
  | lit | var | tuple | mutBorrow | cyclicMutBorrow | deadMutBorrow
    | deadMutBorrowSkip | shrBorrow | deadShrBorrow | deadShrBorrowSkip
    | mutLoan | virtualMutLoan | cyclicMutLoan | fakeMutLoan | virtualMutLoanSkip
    | fakeMutLoanSkip | shrLoan | botBot | botEnter | adt | cons
    | bot | shrLoanLeft | mutLoanRight | shrLoanRight
    | mutBorrowDeadRight | shrBorrowDeadRight =>
      simp_all only [reduceCtorEq]

private theorem suffix_node_not_target {θ : BC.Value}
    (hw : (suffix_payload θ).WellFormed D TyVarCtx.empty Γ ∅ true)
    (ht : HasType D TyVarCtx.empty Γ ∅ (suffix_payload θ) θ)
    (hs : SharedSubtypeVT D TyVarCtx.empty Γ (suffix_node θ) suffix_target) : False := by
  cases hs with
  | cons hv hτ hc hlen hfields =>
      cases hv
      cases hτ
      exact suffix_base_obstruction hw ht (suffix_box_view (hfields 0 (by simp)))
  | lit | var | tuple | mutBorrow | cyclicMutBorrow | deadMutBorrow
    | deadMutBorrowSkip | shrBorrow | deadShrBorrow | deadShrBorrowSkip
    | mutLoan | virtualMutLoan | cyclicMutLoan | fakeMutLoan | virtualMutLoanSkip
    | fakeMutLoanSkip | shrLoan | box | botBot | botEnter | adt
    | bot | shrLoanLeft | mutLoanRight | shrLoanRight
    | mutBorrowDeadRight | shrBorrowDeadRight =>
      simp_all only [suffix_node, suffix_target, reduceCtorEq]

private theorem suffix_no_refinement {Ω' : Env}
    (h : FixedSuffixRefine D TyVarCtx.empty Γ suffix_source Ω')
    (hto : Ω'.toBC = suffix_source.toBC.update 1 (.shrBorrow (some ⟨"a"⟩) suffix_target)) :
    False := by
  have hs := suffix_stable_refine h suffix_invariant.1 suffix_invariant.2 suffix_stable_initial
  obtain ⟨hinv', hacyc'⟩ := h.preserves suffix_invariant.1 suffix_invariant.2
  have hwf := hinv'.core.wellFormedAndLive.toWellFormed
  rw [Env.consAnonList_nil] at hwf
  obtain ⟨v₀, v₁, henv, hcycle, hborrow⟩ := hs
  have hv₁wf := hwf.bindingsWf (⟨.named "borrow", .tuple []⟩, v₁)
    (by rw [henv]; simp [Env.bindings])
  have heq : v₁.toBC = .shrBorrow (some ⟨"a"⟩) suffix_target := by
    have heq := congrArg (fun env : BC.Env => env.lookup 1) hto
    simpa [henv, suffix_source, suffix_env, Env.toBC, Env.curFrame, Env.bindings,
      bindingsToBC, BC.Env.lookup, BC.Env.update] using heq
  obtain ⟨η, rfl⟩ := suffix_target_root hv₁wf hborrow heq
  obtain ⟨P, β, τ_p, τ_c, θ, hcycle⟩ := hcycle
  have hlook₀ : Ω'.lookup 0 = some v₀ := by rw [henv]; rfl
  have hlook₁ : Ω'.lookup 1 =
      some (.shrBorrow ⟨1⟩ [] ⟨"a"⟩ η (some ⟨"a"⟩) suffix_target) := by
    rw [henv]; rfl
  have hcmb : EnvRead Ω' ⟨0, P⟩
      (.cyclicMutBorrow ⟨0⟩ β τ_p τ_c (suffix_payload θ)) := .base hlook₀ hcycle
  have hlocal := Env.wellFormed_read_at hwf.bindingsWf hcmb
  have hpaywf : (suffix_payload θ).WellFormed D TyVarCtx.empty Γ ∅ true :=
    hlocal.2.2.2.1
  have hloan : EnvRead Ω' ⟨0, P ++ [.cycle]⟩ (suffix_payload θ) :=
    .base hlook₀ (hcycle.append (.cyclicMutBorrow rfl rfl (.base rfl rfl)))
  have hcml : EnvRead Ω' ⟨0, P ++ [.cycle, .loan, .field 0, .deref]⟩ (suffix_loan θ) :=
    .base hlook₀ (hcycle.append (.cyclicMutBorrow rfl rfl
      (.shrLoan rfl rfl (.fieldAdt rfl rfl rfl (.derefBox rfl rfl (.base rfl rfl))))))
  obtain ⟨π_b, β_b, σ_p, σ_c, retained, hpair, htypedBase⟩ := hwf.cmlToCmb hcml
  have hpath := hwf.borrowUnique hcmb hpair rfl rfl
  subst π_b
  have hretained := hpair.det hcmb
  cases hretained
  obtain ⟨π_l, π', vis, α, v_l, w, hlinked, hα, heval, htyped⟩ :=
    hwf.sbToSl (π_b := ⟨1, []⟩) (.base hlook₁ (.base rfl rfl))
  have hpath := hwf.loanUnique hloan hlinked rfl rfl
  subst π_l
  have hvalue := hlinked.det hloan
  cases hvalue
  have hw := suffix_node_empty heval
  subst w
  exact suffix_node_not_target hpaywf htypedBase
    (htyped.trans decls_wf hpaywf.2 hv₁wf.2.1)

/-- Historical fixed-suffix obstruction with supported-current lowering.
    The unchanged nonempty CML suffix fixes the retained boxed
    field's ordinary image. No choice of replacement base, initial/current
    views or finite checked refinement realizes the selected second traversal. -/
theorem fixed_suffix_checked_refinement_counterexample :
    ∃ (D : BC.DeclCtx) (Γ : BC.LftCtx) (Ω : Env) (Ω_c : BC.Env)
      (p : BC.Place) (T_d : BC.TypeDecl) (π : BC.Path) (π_v : Path) (vs : List Value),
      D.WellFormed ∧
      (∀ f f_d, D.HasFunDecl f f_d →
        ∀ hwf : f_d.WellFormed D, f_d.BorrowChecks D hwf) ∧
      D.HasTypeDecl "T" T_d ∧ T_d.constructors.length = 2 ∧
      ((Γ.live : Set Lifetime).Finite ∧ (Γ.frozen : Set Lifetime).Finite ∧
        (Γ.constraints : Set BC.LftConstraint).Finite) ∧
      Env.SimInvariant D TyVarCtx.empty Γ [] Ω ∧ Ω.BorrowDepAcyclic ∧
      DirectBorrowDep Ω ⟨0⟩ ⟨0⟩ 1 ∧
      BC.EnvAccess Γ Ω.toBC p .immut (.adt "T" [] []) π ∧
      Place Γ Ω p .immut (.adt "T" (some 0) true [] [] vs) π_v ∧
      BC.EnvWrite Ω.toBC π (.cons "T" 0 [] [] (T_d.fieldTypes 0 [] [])) Ω_c ∧
      ¬ (∃ Ω', FixedSuffixRefine D TyVarCtx.empty Γ Ω Ω' ∧ Ω'.toBC = Ω_c) := by
  refine ⟨D, Γ, suffix_source,
    suffix_source.toBC.update 1 (.shrBorrow (some ⟨"a"⟩) suffix_target), suffix_place,
    T_d, ⟨1, [.deref, .field 0, .deref, .field 0, .deref]⟩, ⟨0, [.cycle, .loan]⟩,
    [.box prepared_loan], decls_wf, functions_borrow_check, has_decl, rfl,
    context_finite, suffix_invariant.1, suffix_invariant.2, ?_,
    suffix_access, suffix_selected, ?_, ?_⟩
  · exact .loan suffix_read_cycle rfl
      (.shrLoan rfl rfl
        (.fieldAdt (f := 0) rfl rfl rfl (.derefBox rfl rfl (.base rfl rfl)))) rfl rfl
  · have hf : T_d.fieldTypes 0 [] [] = [.box δ] := by
      simp [T_d, BC.TypeDecl.fieldTypes, BC.TypeDecl.ctor, BC.Value.substDecl, δ]
    rw [hf]
    exact suffix_write
  · rintro ⟨Ω', href, heq⟩
    exact suffix_no_refinement href heq

private theorem suffix_access_box_unique {τ : BC.Value} {Pi : BC.PathElems}
    (h : BC.Access Γ (.box σ) [.deref, .field 0, .deref] .immut τ Pi) :
    τ = δ ∧ Pi = [.deref, .field 0, .deref] := by
  cases h with
  | derefBox hv hp hPi hi =>
      cases hv
      cases hp
      obtain ⟨rfl, rfl⟩ := access_cons_unique hi
      exact ⟨rfl, hPi⟩
  | base | derefMutBorrow | derefSharedBorrow | enterMutableLoan
      | enterSharedLoan | fieldTuple | fieldCons => simp_all

private theorem suffix_access_cons_unique {τ : BC.Value} {Pi : BC.PathElems}
    (h : BC.Access Γ σ' [.field 0, .deref, .field 0, .deref] .immut τ Pi) :
    τ = δ ∧ Pi = [.field 0, .deref, .field 0, .deref] := by
  cases h with
  | fieldCons hv hget hp hPi hi =>
      cases hv
      cases hp
      cases hget
      obtain ⟨rfl, rfl⟩ := suffix_access_box_unique hi
      exact ⟨rfl, hPi⟩
  | base | derefBox | derefMutBorrow | derefSharedBorrow | enterMutableLoan
      | enterSharedLoan | fieldTuple => simp_all [σ']

private theorem suffix_access_borrow_unique {τ : BC.Value} {Pi : BC.PathElems}
    (h : BC.Access Γ (.shrBorrow (some ⟨"a"⟩) σ')
      [.deref, .field 0, .deref, .field 0, .deref] .immut τ Pi) :
    τ = δ ∧ Pi = [.deref, .field 0, .deref, .field 0, .deref] := by
  cases h with
  | derefSharedBorrow hv hp hPi hk hi =>
      cases hv
      cases hp
      obtain ⟨rfl, rfl⟩ := suffix_access_cons_unique hi
      exact ⟨rfl, hPi⟩
  | base | derefBox | derefMutBorrow | enterMutableLoan
      | enterSharedLoan | fieldTuple | fieldCons => simp_all

private theorem suffix_access_unique {τ : BC.Value} {π : BC.Path}
    (h : BC.EnvAccess Γ suffix_source.toBC suffix_place .immut τ π) :
    τ = δ ∧ π = ⟨1, [.deref, .field 0, .deref, .field 0, .deref]⟩ := by
  cases h with
  | @base i root Pi hfind hlook ha hπ =>
      have hknown : suffix_source.toBC.findVarPos suffix_place.var = some 1 := by decide
      have hi : some 1 = some i := hknown.symm.trans hfind
      cases Option.some.inj hi
      have hr := Option.some.inj (hlook.symm.trans suffix_lookup)
      subst root
      obtain ⟨rfl, rfl⟩ := suffix_access_borrow_unique ha
      exact ⟨rfl, hπ⟩

private theorem suffix_write_box_unique {out : BC.Value}
    (h : BC.Write (.box σ) [.deref, .field 0, .deref] σ out) :
    out = .box σ' := by
  cases h with
  | derefBox hv hp ho hi =>
      cases hv
      cases hp
      have heq := write_cons_unique hi
      subst_vars
      rfl
  | base | derefMutBorrow | derefShrBorrow | mutLoan | shrLoan
      | fieldTuple | fieldCons => simp_all

private theorem suffix_write_cons_unique {out : BC.Value}
    (h : BC.Write σ' [.field 0, .deref, .field 0, .deref] σ out) :
    out = suffix_target := by
  cases h with
  | fieldCons hv hget hp ho hi =>
      cases hv
      cases hp
      cases hget
      have heq := suffix_write_box_unique hi
      subst_vars
      rfl
  | base | derefBox | derefMutBorrow | derefShrBorrow | mutLoan | shrLoan
      | fieldTuple => simp_all [σ']

private theorem suffix_write_borrow_unique {out : BC.Value}
    (h : BC.Write (.shrBorrow (some ⟨"a"⟩) σ')
      [.deref, .field 0, .deref, .field 0, .deref] σ out) :
    out = .shrBorrow (some ⟨"a"⟩) suffix_target := by
  cases h with
  | derefShrBorrow hv hp ho hi =>
      cases hv
      cases hp
      have heq := suffix_write_cons_unique hi
      subst_vars
      rfl
  | base | derefBox | derefMutBorrow | mutLoan | shrLoan
      | fieldTuple | fieldCons => simp_all

private theorem suffix_write_unique {Ω_c : BC.Env}
    (h : BC.EnvWrite suffix_source.toBC
      ⟨1, [.deref, .field 0, .deref, .field 0, .deref]⟩ σ Ω_c) :
    Ω_c = suffix_source.toBC.update 1 (.shrBorrow (some ⟨"a"⟩) suffix_target) := by
  cases h with
  | base hlook hw hΩ =>
      have hr := Option.some.inj (hlook.symm.trans suffix_lookup)
      subst_vars
      have heq := suffix_write_borrow_unique hw
      rw [heq]

private def suffix_stmt : BC.Statement := .match suffix_place branches

private theorem suffix_no_statement {n : Nat} {out : Outcome}
    (h : FixedSuffixMatchEval D TyVarCtx.empty Γ suffix_source n suffix_stmt out) : False := by
  cases h with
  | matchCons hs ha hbr hb =>
      cases hs
      have heq := (suffix_access_unique ha).1
      cases heq
  | matchAdt hs ha hp hd hbr ht hw hr he hb =>
      cases hs
      obtain ⟨hτ, hπ⟩ := suffix_access_unique ha
      cases hτ
      subst_vars
      have hwf := suffix_invariant.1.core.wellFormedAndLive.toWellFormed
      rw [Env.consAnonList_nil] at hwf
      obtain ⟨hv, hpath⟩ := suffix_selected.adt_agree hwf hp
      cases hv
      have hdecl := has_decl.unique hd
      subst hdecl
      have hfield : BC.Value.cons "T" 0 [] [] (T_d.fieldTypes 0 [] []) = σ := by
        simp [σ, δ, T_d, BC.TypeDecl.fieldTypes, BC.TypeDecl.ctor, BC.Value.substDecl]
      rw [hfield] at hw
      exact suffix_no_refinement hr (suffix_write_unique hw)

private def suffix_branch_env (c : Nat) : BC.Env :=
  suffix_source.toBC.update 1 (.shrBorrow (some ⟨"a"⟩)
    (.cons "T" 0 [] [] [.box (.cons "T" 0 [] [] [.box (constructor_view c)])]))

private def suffix_branch_outcomes : Set BC.Outcome :=
  {.state .unit Γ (suffix_branch_env 0), .state .unit Γ (suffix_branch_env 1)}

private theorem suffix_branch_env_write (c : Nat) :
    BC.EnvWrite suffix_source.toBC ⟨1, [.deref, .field 0, .deref, .field 0, .deref]⟩
      (constructor_view c) (suffix_branch_env c) :=
  .base (τ := .shrBorrow (some ⟨"a"⟩) σ') suffix_lookup
    (.derefShrBorrow rfl rfl rfl (.fieldCons rfl rfl rfl rfl
      (.derefBox rfl rfl rfl (.fieldCons rfl rfl rfl rfl
        (.derefBox rfl rfl rfl (.base rfl rfl)))))) rfl

private theorem suffix_bc_statement :
    BC.EvalStmt D TyVarCtx.empty.toBC Γ suffix_source.toBC suffix_stmt
      suffix_branch_outcomes := by
  refine .matchAdt (Ωs := suffix_branch_env)
    (outs := fun k => {.state .unit Γ (suffix_branch_env k)})
    rfl suffix_access has_decl ?_ ?_ ?_ ?_ ?_
  · intro br hb
    simp only [branches, List.mem_cons, List.not_mem_nil, or_false] at hb
    rcases hb with rfl | rfl
    · decide
    · decide
  · intro c hc
    have heq : c = 0 ∨ c = 1 := by
      change c < 2 at hc
      omega
    rcases heq with rfl | rfl
    · exact ⟨(0, []), by simp [branches], rfl⟩
    · exact ⟨(1, []), by simp [branches], rfl⟩
  · intro k br hb
    rcases branch_entry hb with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact suffix_branch_env_write 0
    · exact suffix_branch_env_write 1
  · intro k br hb
    rcases branch_entry hb with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact .empty rfl .refl rfl
    · exact .empty rfl .refl rfl
  · intro k br hb
    rcases branch_entry hb with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact Set.singleton_subset_iff.mpr (by simp [suffix_branch_outcomes])
    · exact Set.singleton_subset_iff.mpr (by simp [suffix_branch_outcomes])

/-- Historical fixed-suffix operational counterexample. BC evaluates both
    empty branches, but the fixed-suffix match boundary cannot start either.
    This does not refute the current whole-chain statement semantics. -/
theorem fixed_suffix_statement_counterexample :
    ∃ (D : BC.DeclCtx) (Γ : BC.LftCtx) (Ω : Env) (p : BC.Place)
      (T_d : BC.TypeDecl) (Out : Set BC.Outcome),
      D.WellFormed ∧
      (∀ f f_d, D.HasFunDecl f f_d →
        ∀ hwf : f_d.WellFormed D, f_d.BorrowChecks D hwf) ∧
      D.HasTypeDecl "T" T_d ∧ T_d.constructors.length = 2 ∧
      ((Γ.live : Set Lifetime).Finite ∧ (Γ.frozen : Set Lifetime).Finite ∧
        (Γ.constraints : Set BC.LftConstraint).Finite) ∧
      Env.SimInvariant D TyVarCtx.empty Γ [] Ω ∧ Ω.BorrowDepAcyclic ∧
      BC.EvalStmt D TyVarCtx.empty.toBC Γ Ω.toBC
        (.match p [(0, []), (1, [])]) Out ∧
      (∀ n out, ¬ FixedSuffixMatchEval D TyVarCtx.empty Γ Ω n
        (.match p [(0, []), (1, [])]) out) ∧
      ∀ n, ¬ FixedSuffixStmtSim D TyVarCtx.empty Γ n Ω (.match p [(0, []), (1, [])]) := by
  refine ⟨D, Γ, suffix_source, suffix_place, T_d, suffix_branch_outcomes,
    decls_wf, functions_borrow_check, has_decl, rfl, context_finite,
    suffix_invariant.1, suffix_invariant.2, suffix_bc_statement, ?_, ?_⟩
  · intro n out h
    exact suffix_no_statement h
  · intro n h
    obtain ⟨out, heval, hsim⟩ := h suffix_invariant.1 suffix_invariant.2
      suffix_branch_outcomes suffix_bc_statement
    exact suffix_no_statement heval

private def chain_type : Nat → BC.Value
  | 0 => δ
  | n + 1 => .cons "T" 0 [] [] [.box (chain_type n)]

private def chain_future (n : Nat) : BC.Value := .shrLoan (some ⟨"a"⟩) (chain_type n)
private def future_loan (θ : BC.Value) (history : List BC.Value) : Value :=
  .cyclicMutLoan true ⟨0⟩ none θ history
private def future_node (θ : BC.Value) (history : List BC.Value) : Value :=
  .adt "T" (some 0) true [] [] [.box (future_loan θ history)]
private def future_payload (θ : BC.Value) (history : List BC.Value) : Value :=
  .shrLoan true ⟨1⟩ (some ⟨"a"⟩) (future_node θ history)
private def future_cycle (θ : BC.Value) (history : List BC.Value) : Value :=
  .cyclicMutBorrow ⟨0⟩ none τ_f τ_f (future_payload θ history)
private def future_env (θ : BC.Value) (history : List BC.Value) (τ₀ τ : BC.Value) : Env :=
  ⟨[.binding ⟨.named "cycle", .tuple []⟩ (future_cycle θ history),
    .binding ⟨.named "borrow", .tuple []⟩ (recovery_borrow τ₀ τ)]⟩
private def chain_loan (n : Nat) : Value := future_loan (chain_future n) [chain_future n]
private def chain_node (n : Nat) : Value := future_node (chain_future n) [chain_future n]
private def chain_payload (n : Nat) : Value := future_payload (chain_future n) [chain_future n]
private def chain_cycle (n : Nat) : Value := future_cycle (chain_future n) [chain_future n]
private def chain_env (n : Nat) (τ₀ τ : BC.Value) : Env :=
  future_env (chain_future n) [chain_future n] τ₀ τ

private theorem chain_step (n : Nat) (Α : BC.LftSet) :
    BC.Subtype D TyVarCtx.empty.toBC Γ Α (chain_type (n + 1)) (chain_type n) := by
  induction n with
  | zero => exact constructor_folds Α
  | succ n ih =>
      refine .cons rfl rfl (.refl rfl) rfl ?_
      intro k hk
      have hk0 : k = 0 := by simp at hk; omega
      subst k
      exact .box rfl rfl ih

private theorem chain_down {m n : Nat} (h : m ≤ n) (Α : BC.LftSet) :
    BC.Subtype D TyVarCtx.empty.toBC Γ Α (chain_type n) (chain_type m) := by
  induction n generalizing m with
  | zero =>
      have hm : m = 0 := by omega
      subst m
      exact .refl rfl
  | succ n ih =>
      by_cases hm : m = n + 1
      · subst m
        exact .refl rfl
      · exact .transRule (chain_step n Α) (ih (by omega))

private theorem chain_type_wf (n : Nat) :
    (chain_type n).WellFormed D TyVarCtx.empty.toBC := by
  induction n with
  | zero => exact δ_wf _
  | succ n ih => exact ((chain_step n ∅).wellFormed_iff decls_wf).mpr ih

private theorem chain_type_live (n : Nat) : (chain_type n).AllValidLifetimes Γ := by
  induction n with
  | zero => simp [chain_type, δ, BC.Value.AllValidLifetimes, BC.Values.AllValidLifetimes]
  | succ n ih =>
      simpa [chain_type, BC.Value.AllValidLifetimes, BC.Values.AllValidLifetimes] using ih

private theorem chain_down_shared {m n : Nat} (h : m ≤ n) :
    BC.SharedSubtype D TyVarCtx.empty.toBC Γ (chain_type n) (chain_type m) :=
  (chain_down h ∅).toShared decls_wf (chain_type_wf n)

private theorem chain_future_wf (n : Nat) :
    (chain_future n).WellFormed D TyVarCtx.empty.toBC := by
  simpa only [chain_future, BC.Value.WellFormed] using chain_type_wf n

private theorem chain_future_down {m n : Nat} (h : m ≤ n) (Α : BC.LftSet) :
    BC.Subtype D TyVarCtx.empty.toBC Γ Α (chain_future n) (chain_future m) :=
  .shrLoan rfl rfl (.refl rfl) (chain_down h _)

private theorem chain_loan_wf (n : Nat) (Α : BC.LftSet) (allow : Bool) :
    (chain_loan n).WellFormed D TyVarCtx.empty Γ Α allow := by
  refine ⟨by simp, ⟨.refl rfl, trivial⟩, chain_future_wf n, ?_⟩
  intro τ hm
  have heq : τ = chain_future n := by simpa using hm
  subst τ
  exact chain_future_wf n

private theorem chain_loan_typed (n : Nat) :
    HasType D TyVarCtx.empty Γ {some ⟨"a"⟩} (chain_loan n) (chain_type n) :=
  ⟨.mutLoan none (chain_future n), .cyclicMutLoanVisible rfl rfl,
    .mutLoanDeadLeft rfl rfl .empty
      (.shrLoanSubsumed (α := some ⟨"a"⟩) rfl rfl (by simp) (.refl rfl) (.refl rfl))⟩

private theorem chain_field_typed (n : Nat) :
    HasType D TyVarCtx.empty Γ {some ⟨"a"⟩} (chain_loan n) δ := by
  obtain ⟨τ, ht, hs⟩ := chain_loan_typed n
  exact ⟨τ, ht, .transRule hs (chain_down (Nat.zero_le n) _)⟩

private theorem chain_node_typed (n : Nat) :
    HasType D TyVarCtx.empty Γ {some ⟨"a"⟩} (chain_node n) (chain_type (n + 1)) := by
  obtain ⟨τ, ht, hs⟩ := chain_loan_typed n
  refine ⟨.cons "T" 0 [] [] [.box τ], .cons rfl rfl ?_ rfl,
    .cons rfl rfl (.refl rfl) rfl ?_⟩
  · intro k hk
    have hk0 : k = 0 := by simp at hk; omega
    subst k
    exact .box rfl ht rfl
  · intro k hk
    have hk0 : k = 0 := by simp at hk; omega
    subst k
    exact .box rfl rfl hs

private theorem chain_payload_base (n : Nat) :
    HasType D TyVarCtx.empty Γ ∅ (chain_payload n) (chain_future n) := by
  obtain ⟨τ, ht, hs⟩ := chain_node_typed n
  exact ⟨.shrLoan (some ⟨"a"⟩) τ, .shrLoanVisible rfl ht rfl,
    .shrLoan rfl rfl (.refl rfl) (.transRule hs (chain_step n _))⟩

private theorem chain_payload_current (n : Nat) :
    HasType D TyVarCtx.empty Γ ∅ (chain_payload n) τ_f := by
  obtain ⟨τ, ht, hs⟩ := chain_payload_base n
  exact ⟨τ, ht, .transRule hs (chain_future_down (Nat.zero_le n) _)⟩

private theorem chain_node_wf (n : Nat) :
    (chain_node n).WellFormed D TyVarCtx.empty Γ {some ⟨"a"⟩} true := by
  refine ⟨⟨T_d, has_decl, rfl, rfl, 0, rfl, by decide, ?_⟩,
    ⟨chain_loan_wf n {some ⟨"a"⟩} true, trivial⟩, δ_wf _⟩
  intro τf hτf
  have hfields : τf = [.box δ] := by
    simpa [T_d, BC.TypeDecl.default, BC.TypeDecl.fieldTypes, BC.TypeDecl.ctor,
      BC.Value.substDecl, δ] using hτf.symm
  rw [hfields]
  refine ⟨rfl, ?_, ?_⟩
  · intro k hk hk'
    have hk0 : k = 0 := by simp at hk; omega
    subst k
    obtain ⟨τv, hto, hs⟩ := chain_field_typed n
    exact ⟨.box τv, .box rfl hto rfl,
      (BC.Subtype.box rfl rfl hs).toCompat_target decls_wf
        (by simpa only [BC.Value.WellFormed] using δ_wf TyVarCtx.empty.toBC)⟩
  · intro hfalse
    cases hfalse

private theorem chain_cycle_wf (n : Nat) :
    (chain_cycle n).WellFormed D TyVarCtx.empty Γ ∅ false :=
  ⟨.refl rfl, .empty, chain_payload_current n,
    ⟨by simp, chain_node_wf n⟩, future_wf _, future_wf _⟩

private theorem chain_cycle_live (n : Nat) : (chain_cycle n).AllValidLifetimes Γ := by
  simpa [chain_cycle, chain_payload, chain_node, chain_loan, chain_future,
    future_cycle, future_payload, future_node, future_loan,
    τ_f, δ, Value.AllValidLifetimes, Values.AllValidLifetimes,
    BC.Value.AllValidLifetimes, BC.Values.AllValidLifetimes,
    BC.LftLiveOpt, BC.LftLive, Γ] using chain_type_live n

private theorem chain_node_shared (n : Nat) :
    SharedSubtypeVT D TyVarCtx.empty Γ (chain_node n) (chain_type (n + 1)) := by
  refine .cons rfl rfl (.refl rfl) rfl ?_
  intro k hk
  have hk0 : k = 0 := by simp at hk; omega
  subst k
  exact .box rfl rfl (.cyclicMutLoan (τ_view := chain_future n) rfl (by simp)
    (.mutLoanDeadLeft rfl rfl .empty (.shrLoanLeft rfl rfl (.refl rfl))))

private theorem chain_node_shared_down {m n : Nat} (h : m ≤ n + 1) :
    SharedSubtypeVT D TyVarCtx.empty Γ (chain_node n) (chain_type m) :=
  (chain_node_shared n).trans decls_wf (chain_node_wf n) (chain_down_shared h)

private theorem future_read_loan {θ : BC.Value} {history : List BC.Value}
    {P : PathElems} {w : Value} (h : Read (future_loan θ history) P w) :
    P = [] ∧ w = future_loan θ history := by
  apply read_leaf ?_ h
  intro e
  cases e with
  | var | deref | loan | cycle | bot | field => rfl

private theorem future_read_box {θ : BC.Value} {history : List BC.Value}
    {P : PathElems} {w : Value} (h : Read (.box (future_loan θ history)) P w) :
    (P = [] ∧ w = .box (future_loan θ history)) ∨
    (P = [.deref] ∧ w = future_loan θ history) := by
  have hc : ∀ e c, (Value.box (future_loan θ history)).childAt e = some c →
      e = .deref ∧ c = future_loan θ history := by
    intro e c hc
    cases e with
    | deref => exact ⟨rfl, (Option.some.inj hc).symm⟩
    | var | loan | cycle | bot | field => cases hc
  rcases read_unary hc h with h | ⟨Q, rfl, hr⟩
  · exact .inl h
  · obtain ⟨rfl, rfl⟩ := future_read_loan hr
    exact .inr ⟨rfl, rfl⟩

private theorem future_read_node {θ : BC.Value} {history : List BC.Value}
    {P : PathElems} {w : Value} (h : Read (future_node θ history) P w) :
    (P = [] ∧ w = future_node θ history) ∨
    (P = [.field 0] ∧ w = .box (future_loan θ history)) ∨
    (P = [.field 0, .deref] ∧ w = future_loan θ history) := by
  have hc : ∀ e c, (future_node θ history).childAt e = some c →
      e = .field 0 ∧ c = .box (future_loan θ history) := by
    intro e c hc
    cases e with
    | field i =>
        cases i with
        | zero => exact ⟨rfl, (Option.some.inj hc).symm⟩
        | succ i => cases hc
    | var | deref | loan | cycle | bot => cases hc
  rcases read_unary hc h with h | ⟨Q, rfl, hr⟩
  · exact .inl h
  · rcases future_read_box hr with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact .inr (.inl ⟨rfl, rfl⟩)
    · exact .inr (.inr ⟨rfl, rfl⟩)

private theorem future_read_payload {θ : BC.Value} {history : List BC.Value}
    {P : PathElems} {w : Value} (h : Read (future_payload θ history) P w) :
    (P = [] ∧ w = future_payload θ history) ∨
    (P = [.loan] ∧ w = future_node θ history) ∨
    (P = [.loan, .field 0] ∧ w = .box (future_loan θ history)) ∨
    (P = [.loan, .field 0, .deref] ∧ w = future_loan θ history) := by
  have hc : ∀ e c, (future_payload θ history).childAt e = some c →
      e = .loan ∧ c = future_node θ history := by
    intro e c hc
    cases e with
    | loan => exact ⟨rfl, (Option.some.inj hc).symm⟩
    | var | deref | cycle | bot | field => cases hc
  rcases read_unary hc h with h | ⟨Q, rfl, hr⟩
  · exact .inl h
  · rcases future_read_node hr with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact .inr (.inl ⟨rfl, rfl⟩)
    · exact .inr (.inr (.inl ⟨rfl, rfl⟩))
    · exact .inr (.inr (.inr ⟨rfl, rfl⟩))

private theorem future_envRead_cases {θ τ₀ τ : BC.Value} {history : List BC.Value}
    {π : Path} {w : Value} (h : EnvRead (future_env θ history τ₀ τ) π w) :
    (π = ⟨0, []⟩ ∧ w = future_cycle θ history) ∨
    (π = ⟨0, [.cycle]⟩ ∧ w = future_payload θ history) ∨
    (π = ⟨0, [.cycle, .loan]⟩ ∧ w = future_node θ history) ∨
    (π = ⟨0, [.cycle, .loan, .field 0]⟩ ∧ w = .box (future_loan θ history)) ∨
    (π = ⟨0, [.cycle, .loan, .field 0, .deref]⟩ ∧ w = future_loan θ history) ∨
    (π = ⟨1, []⟩ ∧ w = recovery_borrow τ₀ τ) := by
  obtain ⟨i, P⟩ := π
  cases h with
  | base hlook hr =>
      cases i with
      | zero =>
          have heq : some (future_cycle θ history) = _ := hlook
          cases Option.some.inj heq
          have hc : ∀ e c, (future_cycle θ history).childAt e = some c →
              e = .cycle ∧ c = future_payload θ history := by
            intro e c hc
            cases e with
            | cycle => exact ⟨rfl, (Option.some.inj hc).symm⟩
            | var | deref | loan | bot | field => cases hc
          rcases read_unary hc hr with h | ⟨Q, rfl, hi⟩
          · obtain ⟨rfl, rfl⟩ := h
            exact .inl ⟨rfl, rfl⟩
          · rcases future_read_payload hi with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ |
              ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
            · exact .inr (.inl ⟨rfl, rfl⟩)
            · exact .inr (.inr (.inl ⟨rfl, rfl⟩))
            · exact .inr (.inr (.inr (.inl ⟨rfl, rfl⟩)))
            · exact .inr (.inr (.inr (.inr (.inl ⟨rfl, rfl⟩))))
      | succ i =>
          cases i with
          | zero =>
              have heq : some (recovery_borrow τ₀ τ) = _ := hlook
              cases Option.some.inj heq
              obtain ⟨rfl, rfl⟩ := recovery_read_leaf hr
              exact .inr (.inr (.inr (.inr (.inr ⟨rfl, rfl⟩))))
          | succ i => cases hlook

private theorem future_loan_origin {θ τ₀ τ : BC.Value} {history : List BC.Value}
    {π : Path} {w : Value} {ℓ : LoanId}
    (h : EnvRead (future_env θ history τ₀ τ) π w) (hid : w.loanId = some ℓ) :
    (ℓ = ⟨1⟩ ∧ π = ⟨0, [.cycle]⟩ ∧ w = future_payload θ history) ∨
    (ℓ = ⟨0⟩ ∧ π = ⟨0, [.cycle, .loan, .field 0, .deref]⟩ ∧
      w = future_loan θ history) := by
  rcases future_envRead_cases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ |
    ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · cases hid
  · cases hid; exact .inl ⟨rfl, rfl, rfl⟩
  · cases hid
  · cases hid
  · cases hid; exact .inr ⟨rfl, rfl, rfl⟩
  · cases hid

private theorem future_borrow_origin {θ τ₀ τ : BC.Value} {history : List BC.Value}
    {π : Path} {w : Value} {ℓ : LoanId}
    (h : EnvRead (future_env θ history τ₀ τ) π w) (hid : w.mutBorrowId = some ℓ) :
    ℓ = ⟨0⟩ ∧ π = ⟨0, []⟩ ∧ w = future_cycle θ history := by
  rcases future_envRead_cases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ |
    ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · cases hid; exact ⟨rfl, rfl, rfl⟩
  · cases hid
  · cases hid
  · cases hid
  · cases hid
  · cases hid

private theorem future_read_cycle {θ τ₀ τ : BC.Value} {history : List BC.Value} :
    EnvRead (future_env θ history τ₀ τ) ⟨0, []⟩ (future_cycle θ history) :=
  .base rfl (.base rfl rfl)

private theorem future_read_shared {θ τ₀ τ : BC.Value} {history : List BC.Value} :
    EnvRead (future_env θ history τ₀ τ) ⟨0, [.cycle]⟩ (future_payload θ history) :=
  .base rfl (.cyclicMutBorrow rfl rfl (.base rfl rfl))

private theorem future_read_cml {θ τ₀ τ : BC.Value} {history : List BC.Value} :
    EnvRead (future_env θ history τ₀ τ) ⟨0, [.cycle, .loan, .field 0, .deref]⟩
      (future_loan θ history) :=
  .base rfl (.cyclicMutBorrow rfl rfl
    (.shrLoan rfl rfl (.fieldAdt rfl rfl rfl (.derefBox rfl rfl (.base rfl rfl)))))

private theorem chain_invariant {n m : Nat} (hm : m ≤ n + 1) :
    Env.SimInvariant D TyVarCtx.empty Γ [] (chain_env n (chain_type m) (chain_type m)) := by
  refine ⟨⟨?_, ?_, ?_⟩, ?_⟩
  · rw [Env.consAnonList_nil]
    refine
      { declsWf := decls_wf
        tyVarsWf := TyVarCtx.WellFormed.empty _ _
        bindingsWf := ?_
        mlToMb := ?_
        mbToMl := ?_
        cmlToCmb := ?_
        cmbToCml := ?_
        loanUnique := ?_
        borrowUnique := ?_
        sbToSl := ?_
        allLive := ?_ }
    · intro b hb
      simp [chain_env, future_env, Env.bindings] at hb
      rcases hb with rfl | rfl
      · exact chain_cycle_wf n
      · exact ⟨.refl rfl, .refl rfl, chain_type_wf m, chain_type_wf m⟩
    · intro π vis ℓ α₀ α τ_f τs hr
      rcases future_loan_origin hr rfl with ⟨-, -, heq⟩ | ⟨-, -, heq⟩
      · cases heq
      · cases heq
    · intro π ℓ α₀ α τ_p w hr
      obtain ⟨-, -, heq⟩ := future_borrow_origin hr rfl
      cases heq
    · intro π vis ℓ α τ_f τs hr
      rcases future_loan_origin hr rfl with ⟨-, -, heq⟩ | ⟨-, -, heq⟩
      · cases heq
      · cases heq
        exact ⟨_, _, _, _, _, future_read_cycle, chain_payload_base n⟩
    · intro π ℓ α τ_p τ_c w hr
      obtain ⟨-, -, heq⟩ := future_borrow_origin hr rfl
      cases heq
      exact ⟨_, _, _, _, _, future_read_cml, chain_payload_base n⟩
    · intro π π' ℓ w w' hr hr' hid hid'
      rcases future_loan_origin hr hid with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩
      · rcases future_loan_origin hr' hid' with ⟨-, rfl, -⟩ | ⟨hbad, -, -⟩
        · rfl
        · cases hbad
      · rcases future_loan_origin hr' hid' with ⟨hbad, -, -⟩ | ⟨-, rfl, -⟩
        · cases hbad
        · rfl
    · intro π π' ℓ w w' hr hr' hid hid'
      obtain ⟨rfl, rfl, rfl⟩ := future_borrow_origin hr hid
      obtain ⟨-, rfl, -⟩ := future_borrow_origin hr' hid'
      rfl
    · intro π ℓ P α₀ τ₀ α τ hr
      rcases future_envRead_cases hr with ⟨-, heq⟩ | ⟨-, heq⟩ | ⟨-, heq⟩ |
        ⟨-, heq⟩ | ⟨-, heq⟩ | ⟨-, heq⟩
      · cases heq
      · cases heq
      · cases heq
      · cases heq
      · cases heq
      · cases heq
        exact ⟨⟨0, [.cycle]⟩, ⟨0, [.cycle, .loan]⟩, true, some ⟨"a"⟩,
          chain_node n, chain_node n, future_read_shared, .refl rfl,
          .base rfl rfl, chain_node_shared_down hm⟩
    · intro b hb
      simp [chain_env, future_env, Env.bindings] at hb
      rcases hb with rfl | rfl
      · exact chain_cycle_live n
      · exact ⟨by simp [BC.LftLive, Γ], chain_type_live m,
          by simp [BC.LftLiveOpt, BC.LftLive, Γ], chain_type_live m⟩
  · intro b w hb hbad
    simp [chain_env, future_env, Env.bindings] at hb
    rcases hb with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · cases hbad
    · cases hbad
  · simp [chain_env, future_env, Env.OuterFramesFrozen, Env.outFrames, Env.bindings]
  · rw [Env.consAnonList_nil]
    intro π vis ℓ α τ_f τs hr
    rcases future_loan_origin hr rfl with ⟨-, -, heq⟩ | ⟨-, rfl, heq⟩
    · cases heq
    · cases heq
      exact ⟨⟨0, []⟩, none, _, _, chain_payload n, future_read_cycle, rfl,
        ⟨[.loan, .field 0, .deref], rfl⟩⟩

private theorem future_borrow_payload {θ τ₀ τ : BC.Value} {history : List BC.Value}
    {π : Path} {v w : Value} {ℓ : LoanId}
    (hr : EnvRead (future_env θ history τ₀ τ) π v)
    (hid : v.toMutOrCyclicBorrow = some (ℓ, w)) :
    ℓ = ⟨0⟩ ∧ w = future_payload θ history := by
  rcases future_envRead_cases hr with ⟨-, rfl⟩ | ⟨-, rfl⟩ | ⟨-, rfl⟩ |
    ⟨-, rfl⟩ | ⟨-, rfl⟩ | ⟨-, rfl⟩
  · cases hid; exact ⟨rfl, rfl⟩
  · cases hid
  · cases hid
  · cases hid
  · cases hid
  · cases hid

private theorem future_direct_graph {θ τ₀ τ : BC.Value} {history : List BC.Value}
    {i j : LoanId} {d : Nat} :
    DirectBorrowDep (future_env θ history τ₀ τ) i j d ↔ i = ⟨0⟩ ∧ j = ⟨0⟩ ∧ d = 1 := by
  constructor
  · intro h
    cases h with
    | borrow hr hid hread hid' hd =>
        obtain ⟨rfl, rfl⟩ := future_borrow_payload hr hid
        rcases future_read_payload hread with ⟨-, rfl⟩ | ⟨-, rfl⟩ |
          ⟨-, rfl⟩ | ⟨-, rfl⟩
        · cases hid'
        · cases hid'
        · cases hid'
        · cases hid'
    | loan hr hid hread hid' hd =>
        obtain ⟨rfl, rfl⟩ := future_borrow_payload hr hid
        rcases future_read_payload hread with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ |
          ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · cases hid'
        · cases hid'
        · cases hid'
        · cases hid'
          exact ⟨rfl, rfl, hd⟩
  · rintro ⟨rfl, rfl, rfl⟩
    exact .loan (P := [.loan, .field 0, .deref]) future_read_cycle rfl
      (.shrLoan rfl rfl (.fieldAdt rfl rfl rfl
        (.derefBox rfl rfl (.base rfl rfl)))) rfl rfl

private theorem future_acyclic {θ τ₀ τ : BC.Value} {history : List BC.Value} :
    (future_env θ history τ₀ τ).BorrowDepAcyclic := by
  have hp {i j : LoanId} {d : Nat}
      (h : BorrowDep (future_env θ history τ₀ τ) i j d) : 0 < d := by
    induction h with
    | single h => rw [(future_direct_graph.mp h).2.2]; decide
    | trans heq h₀ h₁ ih₀ ih₁ => rw [heq]; omega
  intro i d h
  exact hp h

private theorem chain_check (n : Nat) (θ τ₀ τ : BC.Value) (history : List BC.Value) :
    CheckBinding D TyVarCtx.empty Γ (future_env θ history τ₀ τ) 0 (chain_cycle n) := by
  refine ⟨⟨.named "cycle", .tuple []⟩, future_cycle θ history, rfl,
    chain_cycle_wf n, chain_cycle_live n, ?_, ?_, by simp,
    by simp [future_env, Env.curFrame, Env.bindings]⟩
  · intro Q ℓ α₀ α τ_p c hr
    have hread : EnvRead (chain_env n δ δ) ⟨0, Q⟩ (.mutBorrow ℓ α₀ α τ_p c) :=
      .base rfl hr
    obtain ⟨-, -, heq⟩ := future_borrow_origin hread rfl
    cases heq
  · intro Q ℓ P α₀ τ₀ α τ hr
    have hread : EnvRead (chain_env n δ δ) ⟨0, Q⟩ (.shrBorrow ℓ P α₀ τ₀ α τ) :=
      .base rfl hr
    rcases future_envRead_cases hread with ⟨-, heq⟩ | ⟨-, heq⟩ | ⟨-, heq⟩ |
      ⟨-, heq⟩ | ⟨-, heq⟩ | ⟨hbad, -⟩
    · cases heq
    · cases heq
    · cases heq
    · cases heq
    · cases heq
    · cases hbad

private theorem chain_pairs (n : Nat) : CyclicPairs D TyVarCtx.empty Γ (chain_cycle n) := by
  intro Pi vis ℓ α τ τs hr
  have hread : EnvRead (chain_env n δ δ) ⟨0, Pi⟩ (.cyclicMutLoan vis ℓ α τ τs) :=
    .base rfl hr
  rcases future_loan_origin hread rfl with ⟨-, -, heq⟩ | ⟨-, -, heq⟩
  · cases heq
  · cases heq
    exact ⟨[], none, τ_f, τ_f, chain_payload n, .base rfl rfl, chain_payload_base n⟩

private theorem future_repr {θ θ' : BC.Value} {history history' : List BC.Value}
    (hb : BC.SharedSubtype D TyVarCtx.empty.toBC Γ θ' θ)
    (hs : List.Forall₂ (BC.SharedSubtype D TyVarCtx.empty.toBC Γ) history' history) :
    CyclicFutureCandidate D TyVarCtx.empty Γ
      (future_cycle θ history) (future_cycle θ' history') := by
  refine ⟨rfl, rfl, rfl, rfl, ?_⟩
  refine ⟨rfl, rfl, rfl, ?_⟩
  refine ⟨rfl, rfl, rfl, rfl, Or.inl rfl, ?_, trivial⟩
  exact ⟨rfl, rfl, rfl, hb, hs⟩

private theorem chain_candidate {n : Nat} {θ τ₀ τ : BC.Value} {history : List BC.Value}
    (hb : BC.SharedSubtype D TyVarCtx.empty.toBC Γ (chain_future n) θ)
    (hs : List.Forall₂ (BC.SharedSubtype D TyVarCtx.empty.toBC Γ)
      [chain_future n] history) :
    CheckedCyclicFutureCandidate D TyVarCtx.empty Γ
      (future_env θ history τ₀ τ) (chain_env n τ₀ τ) :=
  ⟨0, future_cycle θ history, chain_cycle n, rfl, future_repr hb hs,
    chain_check n θ τ₀ τ history, chain_pairs n,
    .base rfl (.base rfl rfl) rfl⟩

private theorem future_image {θ θ' τ₀ τ : BC.Value} {history history' : List BC.Value} :
    (future_env θ' history' τ₀ τ).toBC = (future_env θ history τ₀ τ).toBC := by
  simp [future_env, Env.toBC, Env.curFrame, Env.bindings, bindingsToBC,
    future_cycle, Value.toBC]

private theorem future_ids {θ θ' τ₀ τ σ₀ σ : BC.Value} {history history' : List BC.Value} :
    (future_env θ' history' σ₀ σ).loanSet = (future_env θ history τ₀ τ).loanSet := rfl

private theorem future_graph_transfer
    {θ θ' τ₀ τ σ₀ σ : BC.Value} {history history' : List BC.Value}
    {i j : LoanId} {d : Nat}
    (h : BorrowDep (future_env θ history τ₀ τ) i j d) :
    BorrowDep (future_env θ' history' σ₀ σ) i j d := by
  induction h with
  | single h => exact .single (future_direct_graph.mpr (future_direct_graph.mp h))
  | trans heq h₀ h₁ ih₀ ih₁ => exact .trans heq ih₀ ih₁

private theorem chain_borrow_check {n : Nat} {τ₀ τ_old τ : BC.Value}
    (hs : BC.SharedSubtype D TyVarCtx.empty.toBC Γ (chain_type (n + 1)) τ)
    (hw : τ.WellFormed D TyVarCtx.empty.toBC) (hl : τ.AllValidLifetimes Γ) :
    CheckBinding D TyVarCtx.empty Γ (chain_env n τ₀ τ_old) 1
      (recovery_borrow (chain_type (n + 1)) τ) := by
  refine ⟨⟨.named "borrow", .tuple []⟩, recovery_borrow τ₀ τ_old, rfl,
    ⟨.refl rfl, hs, chain_type_wf (n + 1), hw⟩, ?_, ?_, ?_, by simp,
    by simp [chain_env, future_env, Env.curFrame, Env.bindings]⟩
  · exact ⟨by simp [BC.LftLive, Γ], chain_type_live (n + 1),
      by simp [BC.LftLiveOpt, BC.LftLive, Γ], hl⟩
  · intro Q ℓ α₀ α τ_p c hr
    obtain ⟨rfl, heq⟩ := recovery_read_leaf hr
    cases heq
  · intro Q ℓ P α₀ τ₀ α τ hr
    obtain ⟨rfl, heq⟩ := recovery_read_leaf hr
    cases heq
    exact ⟨⟨0, [.cycle]⟩, ⟨0, [.cycle, .loan]⟩, true, some ⟨"a"⟩,
      chain_node n, chain_node n, future_read_shared,
      .refl rfl, .base rfl rfl, chain_node_shared n⟩

private theorem chain_initial_step (n : Nat) :
    DirectRefine D TyVarCtx.empty Γ
      (chain_env n (chain_type n) (chain_type n))
      (chain_env n (chain_type (n + 1)) (chain_type n)) :=
  .initial (i := 1) (Pi := []) rfl (.base rfl rfl)
    (chain_down_shared (Nat.le_succ n)) (chain_down_shared (Nat.le_succ n))
    (.base rfl rfl)
    (chain_borrow_check (chain_down_shared (Nat.le_succ n))
      (chain_type_wf n) (chain_type_live n))
    (.base rfl (.base rfl rfl) rfl)

private theorem chain_current_step (n : Nat) :
    DirectRefine D TyVarCtx.empty Γ
      (chain_env n (chain_type (n + 1)) (chain_type n))
      (chain_env n (chain_type (n + 1)) (chain_type (n + 1))) :=
  .current (i := 1) (Pi := []) rfl rfl (by decide) (.refl rfl)
    (chain_down_shared (Nat.le_succ n)) (.base rfl rfl)
    (chain_borrow_check (.refl rfl) (chain_type_wf (n + 1)) (chain_type_live (n + 1)))
    (.base rfl (.base rfl rfl) rfl)

private theorem chain_finish (n : Nat) :
    Refine D TyVarCtx.empty Γ (chain_env n (chain_type n) (chain_type n))
      (chain_env n (chain_type (n + 1)) (chain_type (n + 1))) :=
  .step (chain_initial_step n) (.step (chain_current_step n) (.refl rfl))

private def chain_projs : Nat → Projs
  | 0 => []
  | n + 1 => .field 0 :: .deref :: chain_projs n

private def chain_path : Nat → BC.PathElems
  | 0 => []
  | n + 1 => .field 0 :: .deref :: chain_path n

private def chain_place (n : Nat) : BC.Place := ⟨"borrow", .deref :: chain_projs n⟩

private theorem chain_projs_eq (n : Nat) :
    chain_projs n = (List.replicate n [BC.Proj.field 0, BC.Proj.deref]).flatten := by
  induction n with
  | zero => rfl
  | succ n ih => simp [chain_projs, List.replicate_succ, ih]

private theorem future_traverse {θ τ₀ τ : BC.Value} {history : List BC.Value} (n : Nat) :
    PlaceEval Γ (future_env θ history τ₀ τ)
      ⟨0, [.cycle, .loan]⟩ (future_node θ history) (chain_projs n) .immut
      (future_node θ history) ⟨0, [.cycle, .loan]⟩ := by
  induction n with
  | zero => exact .base rfl rfl
  | succ n ih =>
      exact .fieldAdt rfl rfl rfl (.derefBox rfl rfl
        (.cyclicMutLoan rfl future_read_cycle (.enterSharedLoan rfl (by decide) ih)))

private theorem future_selected {θ τ₀ τ : BC.Value} {history : List BC.Value} (n : Nat) :
    Place Γ (future_env θ history τ₀ τ) (chain_place n) .immut
      (future_node θ history) ⟨0, [.cycle, .loan]⟩ :=
  .base (i := 1) rfl rfl
    (.derefShrBorrow rfl future_read_shared rfl (.inl rfl) (future_traverse n))

private theorem chain_access_value (n : Nat) :
    BC.Access Γ (chain_type n) (chain_projs n) .immut δ (chain_path n) := by
  induction n with
  | zero => exact .base rfl rfl rfl
  | succ n ih =>
      exact .fieldCons rfl rfl rfl rfl (.derefBox rfl rfl rfl ih)

private theorem chain_write_value (n : Nat) :
    BC.Write (chain_type n) (chain_path n) σ (chain_type (n + 1)) := by
  induction n with
  | zero => exact .base rfl rfl
  | succ n ih =>
      exact .fieldCons rfl rfl rfl rfl (.derefBox rfl rfl rfl ih)

private theorem chain_lookup {n : Nat} {τ₀ τ : BC.Value} :
    (chain_env n τ₀ τ).toBC.lookup 1 = some (.shrBorrow (some ⟨"a"⟩) τ) := by
  simp [chain_env, future_env, recovery_borrow, Env.toBC, Env.curFrame,
    Env.bindings, bindingsToBC, BC.Env.lookup, Value.toBC]

private theorem chain_access_env (n : Nat) :
    BC.EnvAccess Γ (chain_env n (chain_type n) (chain_type n)).toBC
      (chain_place n) .immut δ ⟨1, .deref :: chain_path n⟩ := by
  exact .base (i := 1) (τ := .shrBorrow (some ⟨"a"⟩) (chain_type n)) rfl chain_lookup
    (.derefSharedBorrow rfl rfl rfl (.inl rfl) (chain_access_value n)) rfl

private theorem chain_update_image (n : Nat) :
    (chain_env n (chain_type (n + 1)) (chain_type (n + 1))).toBC =
      (chain_env n (chain_type n) (chain_type n)).toBC.update 1
        (.shrBorrow (some ⟨"a"⟩) (chain_type (n + 1))) := by
  simp [chain_env, future_env, recovery_borrow, Env.toBC, Env.curFrame,
    Env.bindings, bindingsToBC, BC.Env.update, Value.toBC]

private theorem chain_write_env (n : Nat) :
    BC.EnvWrite (chain_env n (chain_type n) (chain_type n)).toBC
      ⟨1, .deref :: chain_path n⟩ σ
      (chain_env n (chain_type (n + 1)) (chain_type (n + 1))).toBC :=
  .base chain_lookup (.derefShrBorrow rfl rfl rfl (chain_write_value n)) (chain_update_image n)

private theorem chain_statement (n fuel : Nat) :
    EvalStmt D TyVarCtx.empty Γ (chain_env n (chain_type n) (chain_type n)) fuel
      (.match (chain_place n) [(0, []), (1, [])])
      (.state .unit Γ (chain_env n (chain_type (n + 1)) (chain_type (n + 1)))) := by
  have hfield : BC.Value.cons "T" 0 [] [] (T_d.fieldTypes 0 [] []) = σ := by
    simp [σ, δ, T_d, BC.TypeDecl.fieldTypes, BC.TypeDecl.ctor, BC.Value.substDecl]
  have ht : SharedSubtypeVT D TyVarCtx.empty Γ (chain_node n)
      (.cons "T" 0 [] [] (T_d.fieldTypes 0 [] [])) := by
    rw [hfield]
    exact chain_node_shared_down (Nat.succ_le_succ (Nat.zero_le n))
  have hw := chain_write_env n
  rw [← hfield] at hw
  exact .matchAdt (l := 0) rfl (chain_access_env n) (future_selected n)
    has_decl rfl ht hw (chain_finish n) rfl (.empty rfl .refl rfl)

private theorem suffix_whole_candidate :
    CheckedCyclicFutureCandidate D TyVarCtx.empty Γ suffix_source
      (chain_env 2 σ' σ') := by
  apply chain_candidate
  · exact (chain_future_down (m := 1) (n := 2) (by decide) ∅).toShared
      decls_wf (chain_future_wf 2)
  · exact .cons
      ((chain_future_down (m := 0) (n := 2) (by decide) ∅).toShared decls_wf (chain_future_wf 2))
      .nil

private theorem suffix_whole_not_refine :
    ¬ FixedSuffixRefine D TyVarCtx.empty Γ suffix_source (chain_env 2 σ' σ') := by
  intro h
  obtain ⟨v₀, v₁, heq, hcycle, hborrow⟩ :=
    suffix_stable_refine h suffix_invariant.1 suffix_invariant.2 suffix_stable_initial
  have hroot : some (chain_cycle 2) = some v₀ :=
    congrArg (fun env => env.lookup 0) heq
  cases Option.some.inj hroot
  obtain ⟨P, α, τ_p, τ_c, θ, hr⟩ := hcycle
  have hread : EnvRead (chain_env 2 σ' σ') ⟨0, P⟩
      (.cyclicMutBorrow ⟨0⟩ α τ_p τ_c (suffix_payload θ)) := .base rfl hr
  obtain ⟨-, -, hvalue⟩ := future_borrow_origin hread rfl
  simp [future_cycle, future_payload, future_node, future_loan,
    suffix_payload, suffix_node, suffix_loan, chain_future, chain_type, τ_f, δ] at hvalue

private theorem suffix_whole_image : (chain_env 2 σ' σ').toBC = suffix_source.toBC :=
  future_image

private theorem suffix_whole_local_change : (chain_loan 2).toBC ≠ prepared_loan.toBC := by
  simp [chain_loan, future_loan, chain_future, chain_type, post_loan,
    Value.toBC, latestFuture, τ_f, δ]

private theorem suffix_whole_final_image :
    (chain_env 2 suffix_target suffix_target).toBC = suffix_branch_env 0 := by
  have heq := chain_update_image 2
  change (chain_env 2 suffix_target suffix_target).toBC =
    (chain_env 2 σ' σ').toBC.update 1 (.shrBorrow (some ⟨"a"⟩) suffix_target) at heq
  rw [suffix_whole_image] at heq
  simpa [suffix_branch_env, suffix_target, σ', σ, δ, constructor_view,
    T_d, BC.TypeDecl.fieldTypes, BC.TypeDecl.ctor, BC.Value.substDecl] using heq

/-- Actual checked cyclic preparation of the former fixed-suffix witness. -/
private theorem suffix_whole_refine :
    Refine D TyVarCtx.empty Γ suffix_source (chain_env 2 suffix_target suffix_target) :=
  .step suffix_whole_candidate.toDirectRefine (chain_finish 2)

private theorem suffix_whole_statement (fuel : Nat) :
    EvalStmt D TyVarCtx.empty Γ suffix_source fuel suffix_stmt
      (.state .unit Γ (chain_env 2 suffix_target suffix_target)) := by
  have ht : SharedSubtypeVT D TyVarCtx.empty Γ prepared_node
      (.cons "T" 0 [] [] (T_d.fieldTypes 0 [] [])) := by
    simpa [T_d, BC.TypeDecl.fieldTypes, BC.TypeDecl.ctor, BC.Value.substDecl, σ, δ]
      using prepared_node_shared_old
  exact .matchAdt (l := 0) rfl suffix_access suffix_selected has_decl rfl ht
    (suffix_branch_env_write 0) suffix_whole_refine suffix_whole_final_image
    (.empty rfl .refl rfl)

/-- Current-semantics repair of the original fixed-suffix witness. Both future entries
    lower to the same depth-two view, with all actual target typing/checks.
    Preparation is BC-invisible and graph-preserving; an actual cyclic/initial/
    current trace and match start at the ORIGINAL source. The old obstruction
    is retained only for the explicit historical fixed-suffix restriction. -/
theorem whole_future_chain_match_repair :
    ∃ (D : BC.DeclCtx) (Γ : BC.LftCtx) (Ω Ω_p Ω_f : Env)
      (p : BC.Place) (T_d : BC.TypeDecl) (Out : Set BC.Outcome),
      let τ_new := BC.Value.shrLoan (some ⟨"a"⟩)
        (.cons "T" 0 [] [] [.box (.cons "T" 0 [] [] [.box (.adt "T" [] [])])])
      let v_c := Value.shrLoan true ⟨1⟩ (some ⟨"a"⟩)
        (.adt "T" (some 0) true [] [] [.box (.cyclicMutLoan true ⟨0⟩ none τ_new [τ_new])])
      D.WellFormed ∧
      (∀ f f_d, D.HasFunDecl f f_d →
        ∀ hwf : f_d.WellFormed D, f_d.BorrowChecks D hwf) ∧
      D.HasTypeDecl "T" T_d ∧ T_d.constructors.length = 2 ∧
      ((Γ.live : Set Lifetime).Finite ∧ (Γ.frozen : Set Lifetime).Finite ∧
        (Γ.constraints : Set BC.LftConstraint).Finite) ∧
      Env.SimInvariant D TyVarCtx.empty Γ [] Ω ∧ Ω.BorrowDepAcyclic ∧
      Env.SimInvariant D TyVarCtx.empty Γ [] Ω_p ∧ Ω_p.BorrowDepAcyclic ∧
      Env.SimInvariant D TyVarCtx.empty Γ [] Ω_f ∧ Ω_f.BorrowDepAcyclic ∧
      EnvRead Ω ⟨0, [.cycle, .loan, .field 0, .deref]⟩
        (.cyclicMutLoan true ⟨0⟩ none
          (.shrLoan (some ⟨"a"⟩) (.cons "T" 0 [] [] [.box (.adt "T" [] [])]))
          [.shrLoan (some ⟨"a"⟩) (.adt "T" [] [])]) ∧
      Ω_p.lookup 0 = some (.cyclicMutBorrow ⟨0⟩ none
        (.shrLoan (some ⟨"a"⟩) (.adt "T" [] []))
        (.shrLoan (some ⟨"a"⟩) (.adt "T" [] [])) v_c) ∧
      (∀ Α, subtypeSequence D TyVarCtx.empty Γ Α τ_new [τ_new]) ∧
      BC.SharedSubtype D TyVarCtx.empty.toBC Γ τ_new
        (.shrLoan (some ⟨"a"⟩) (.cons "T" 0 [] [] [.box (.adt "T" [] [])])) ∧
      List.Forall₂ (BC.SharedSubtype D TyVarCtx.empty.toBC Γ) [τ_new]
        [.shrLoan (some ⟨"a"⟩) (.adt "T" [] [])] ∧
      (Value.cyclicMutLoan true ⟨0⟩ none τ_new [τ_new]).toBC ≠
        (Value.cyclicMutLoan true ⟨0⟩ none
          (.shrLoan (some ⟨"a"⟩) (.cons "T" 0 [] [] [.box (.adt "T" [] [])]))
          [.shrLoan (some ⟨"a"⟩) (.adt "T" [] [])]).toBC ∧
      HasType D TyVarCtx.empty Γ ∅ v_c τ_new ∧
      HasType D TyVarCtx.empty Γ ∅ v_c (.shrLoan (some ⟨"a"⟩) (.adt "T" [] [])) ∧
      HasType D TyVarCtx.empty Γ {some ⟨"a"⟩}
        (.box (.cyclicMutLoan true ⟨0⟩ none τ_new [τ_new])) (.box (.adt "T" [] [])) ∧
      CheckedCyclicFutureCandidate D TyVarCtx.empty Γ Ω Ω_p ∧
      DirectRefine D TyVarCtx.empty Γ Ω Ω_p ∧
      Ω_p.toBC = Ω.toBC ∧ Ω_p.loanSet = Ω.loanSet ∧
      (∀ i j d, DirectBorrowDep Ω i j d ↔ DirectBorrowDep Ω_p i j d) ∧
      (∀ i j d, BorrowDep Ω i j d ↔ BorrowDep Ω_p i j d) ∧
      BC.EnvAccess Γ Ω.toBC p .immut (.adt "T" [] [])
        ⟨1, [.deref, .field 0, .deref, .field 0, .deref]⟩ ∧
      BC.EnvWrite Ω.toBC ⟨1, [.deref, .field 0, .deref, .field 0, .deref]⟩
        (.cons "T" 0 [] [] (T_d.fieldTypes 0 [] [])) Ω_f.toBC ∧
      Refine D TyVarCtx.empty Γ Ω_p Ω_f ∧
      Refine D TyVarCtx.empty Γ Ω Ω_f ∧
      BC.EvalStmt D TyVarCtx.empty.toBC Γ Ω.toBC (.match p [(0, []), (1, [])]) Out ∧
      (∀ fuel, EvalStmt D TyVarCtx.empty Γ Ω_p fuel
        (.match p [(0, []), (1, [])]) (.state .unit Γ Ω_f)) ∧
      (∀ fuel, EvalStmt D TyVarCtx.empty Γ Ω fuel
        (.match p [(0, []), (1, [])]) (.state .unit Γ Ω_f)) ∧
      Outcome.Sim D TyVarCtx.empty Out (.state .unit Γ Ω_f) ∧
      ¬ FixedSuffixRefine D TyVarCtx.empty Γ Ω Ω_p ∧
      ∀ fuel out, ¬ FixedSuffixMatchEval D TyVarCtx.empty Γ Ω fuel
        (.match p [(0, []), (1, [])]) out := by
  refine ⟨D, Γ, suffix_source, chain_env 2 σ' σ', chain_env 2 suffix_target suffix_target,
    suffix_place, T_d, suffix_branch_outcomes, decls_wf, functions_borrow_check,
    has_decl, rfl, context_finite, suffix_invariant.1, suffix_invariant.2,
    chain_invariant (n := 2) (m := 2) (by decide), future_acyclic,
    chain_invariant (n := 2) (m := 3) (by decide), future_acyclic,
    future_read_cml, rfl, ?_, ?_, ?_, suffix_whole_local_change,
    chain_payload_base 2, chain_payload_current 2,
    ?_, suffix_whole_candidate, suffix_whole_candidate.toDirectRefine,
    suffix_whole_image, future_ids, ?_, ?_,
    suffix_access, ?_, chain_finish 2, suffix_whole_refine, suffix_bc_statement,
    chain_statement 2, suffix_whole_statement, ?_,
    suffix_whole_not_refine, fun _ _ h => suffix_no_statement h⟩
  · intro Α
    exact ⟨.refl rfl, trivial⟩
  · exact (chain_future_down (m := 1) (n := 2) (by decide) ∅).toShared
      decls_wf (chain_future_wf 2)
  · exact .cons ((chain_future_down (m := 0) (n := 2) (by decide) ∅).toShared
      decls_wf (chain_future_wf 2)) .nil
  · obtain ⟨τ, ht, hs⟩ := chain_field_typed 2
    exact ⟨.box τ, .box rfl ht rfl, .box rfl rfl hs⟩
  · intro i j d
    exact future_direct_graph.trans future_direct_graph.symm
  · intro i j d
    exact ⟨future_graph_transfer, future_graph_transfer⟩
  · rw [suffix_whole_final_image]
    exact suffix_branch_env_write 0
  · refine ⟨chain_invariant (n := 2) (m := 3) (by decide), future_acyclic, ?_⟩
    rw [suffix_whole_final_image]
    simp [suffix_branch_outcomes]

private theorem chain_next_candidate (n : Nat) :
    CheckedCyclicFutureCandidate D TyVarCtx.empty Γ
      (chain_env n (chain_type (n + 1)) (chain_type (n + 1)))
      (chain_env (n + 1) (chain_type (n + 1)) (chain_type (n + 1))) := by
  have hbase : BC.SharedSubtype D TyVarCtx.empty.toBC Γ
      (chain_future (n + 1)) (chain_future n) :=
    (chain_future_down (Nat.le_succ n) ∅).toShared decls_wf (chain_future_wf (n + 1))
  exact chain_candidate hbase (.cons hbase .nil)

private theorem chain_next_refine (n : Nat) :
    Refine D TyVarCtx.empty Γ
      (chain_env n (chain_type (n + 1)) (chain_type (n + 1)))
      (chain_env (n + 1) (chain_type (n + 2)) (chain_type (n + 2))) :=
  .step (chain_next_candidate n).toDirectRefine (chain_finish (n + 1))

private theorem chain_original_statement (n fuel : Nat) :
    EvalStmt D TyVarCtx.empty Γ
      (chain_env n (chain_type (n + 1)) (chain_type (n + 1))) fuel
      (.match (chain_place (n + 1)) [(0, []), (1, [])])
      (.state .unit Γ (chain_env (n + 1) (chain_type (n + 2)) (chain_type (n + 2)))) := by
  have himage : (chain_env (n + 1) (chain_type (n + 1)) (chain_type (n + 1))).toBC =
      (chain_env n (chain_type (n + 1)) (chain_type (n + 1))).toBC := future_image
  have hfield : BC.Value.cons "T" 0 [] [] (T_d.fieldTypes 0 [] []) = σ := by
    simp [σ, δ, T_d, BC.TypeDecl.fieldTypes, BC.TypeDecl.ctor, BC.Value.substDecl]
  have ht : SharedSubtypeVT D TyVarCtx.empty Γ (chain_node n)
      (.cons "T" 0 [] [] (T_d.fieldTypes 0 [] [])) := by
    rw [hfield]
    exact chain_node_shared_down (Nat.succ_le_succ (Nat.zero_le n))
  have ha := chain_access_env (n + 1)
  rw [himage] at ha
  have hw := chain_write_env (n + 1)
  rw [himage, ← hfield] at hw
  exact .matchAdt (l := 0) rfl ha (future_selected (n + 1)) has_decl rfl ht hw
    (chain_next_refine n) rfl (.empty rfl .refl rfl)

/-- Actual whole-future cyclic preparation and original-source matching for
    this guarded boxed self-cycle at EVERY finite constructor depth. This
    family does not assert preparation completeness for arbitrary graphs. -/
theorem whole_future_chain_depth_family :
    ∃ (D : BC.DeclCtx) (Γ : BC.LftCtx) (T_d : BC.TypeDecl) (types : Nat → BC.Value),
      D.WellFormed ∧
      (∀ f f_d, D.HasFunDecl f f_d →
        ∀ hwf : f_d.WellFormed D, f_d.BorrowChecks D hwf) ∧
      D.HasTypeDecl "T" T_d ∧ T_d.constructors.length = 2 ∧
      ((Γ.live : Set Lifetime).Finite ∧ (Γ.frozen : Set Lifetime).Finite ∧
        (Γ.constraints : Set BC.LftConstraint).Finite) ∧
      types 0 = .adt "T" [] [] ∧
      (∀ n, types (n + 1) = .cons "T" 0 [] [] [.box (types n)]) ∧
      ∀ n, ∃ (Ω Ω_p Ω_f : Env) (p : BC.Place) (π : BC.Path),
        let τ_new := BC.Value.shrLoan (some ⟨"a"⟩) (types (n + 1))
        let v_c := Value.shrLoan true ⟨1⟩ (some ⟨"a"⟩)
          (.adt "T" (some 0) true [] []
            [.box (.cyclicMutLoan true ⟨0⟩ none τ_new [τ_new])])
        p = ⟨"borrow", .deref :: (List.replicate (n + 1) [BC.Proj.field 0, BC.Proj.deref]).flatten⟩ ∧
        Ω.lookup 1 = some (.shrBorrow ⟨1⟩ [] ⟨"a"⟩ (types (n + 1))
          (some ⟨"a"⟩) (types (n + 1))) ∧
        Ω_f.lookup 1 = some (.shrBorrow ⟨1⟩ [] ⟨"a"⟩ (types (n + 2))
          (some ⟨"a"⟩) (types (n + 2))) ∧
        Env.SimInvariant D TyVarCtx.empty Γ [] Ω ∧ Ω.BorrowDepAcyclic ∧
        Env.SimInvariant D TyVarCtx.empty Γ [] Ω_p ∧ Ω_p.BorrowDepAcyclic ∧
        Env.SimInvariant D TyVarCtx.empty Γ [] Ω_f ∧ Ω_f.BorrowDepAcyclic ∧
        EnvRead Ω ⟨0, [.cycle, .loan, .field 0, .deref]⟩
          (.cyclicMutLoan true ⟨0⟩ none
            (.shrLoan (some ⟨"a"⟩) (types n)) [.shrLoan (some ⟨"a"⟩) (types n)]) ∧
        Ω_p.lookup 0 = some (.cyclicMutBorrow ⟨0⟩ none
          (.shrLoan (some ⟨"a"⟩) (types 0)) (.shrLoan (some ⟨"a"⟩) (types 0)) v_c) ∧
        HasType D TyVarCtx.empty Γ ∅ v_c τ_new ∧
        HasType D TyVarCtx.empty Γ ∅ v_c (.shrLoan (some ⟨"a"⟩) (types 0)) ∧
        (∀ Α, subtypeSequence D TyVarCtx.empty Γ Α τ_new [τ_new]) ∧
        CheckedCyclicFutureCandidate D TyVarCtx.empty Γ Ω Ω_p ∧
        DirectRefine D TyVarCtx.empty Γ Ω Ω_p ∧
        Ω_p.toBC = Ω.toBC ∧ Ω_p.loanSet = Ω.loanSet ∧
        (∀ i j d, DirectBorrowDep Ω i j d ↔ DirectBorrowDep Ω_p i j d) ∧
        (∀ i j d, BorrowDep Ω i j d ↔ BorrowDep Ω_p i j d) ∧
        Place Γ Ω p .immut
          (.adt "T" (some 0) true [] []
            [.box (.cyclicMutLoan true ⟨0⟩ none
              (.shrLoan (some ⟨"a"⟩) (types n)) [.shrLoan (some ⟨"a"⟩) (types n)])])
          ⟨0, [.cycle, .loan]⟩ ∧
        BC.EnvAccess Γ Ω.toBC p .immut (types 0) π ∧
        BC.EnvWrite Ω.toBC π (types 1) Ω_f.toBC ∧
        Refine D TyVarCtx.empty Γ Ω_p Ω_f ∧
        Refine D TyVarCtx.empty Γ Ω Ω_f ∧
        (∀ fuel, EvalStmt D TyVarCtx.empty Γ Ω_p fuel
          (.match p [(0, []), (1, [])]) (.state .unit Γ Ω_f)) ∧
        ∀ fuel, EvalStmt D TyVarCtx.empty Γ Ω fuel
          (.match p [(0, []), (1, [])]) (.state .unit Γ Ω_f) := by
  refine ⟨D, Γ, T_d, chain_type, decls_wf, functions_borrow_check, has_decl, rfl,
    context_finite, rfl,
    fun _ => rfl, ?_⟩
  intro n
  have himage : (chain_env (n + 1) (chain_type (n + 1)) (chain_type (n + 1))).toBC =
      (chain_env n (chain_type (n + 1)) (chain_type (n + 1))).toBC := future_image
  refine ⟨chain_env n (chain_type (n + 1)) (chain_type (n + 1)),
    chain_env (n + 1) (chain_type (n + 1)) (chain_type (n + 1)),
    chain_env (n + 1) (chain_type (n + 2)) (chain_type (n + 2)),
    chain_place (n + 1), ⟨1, .deref :: chain_path (n + 1)⟩,
    ?_, rfl, rfl,
    chain_invariant (Nat.le_refl _), future_acyclic,
    chain_invariant (Nat.le_succ _), future_acyclic,
    chain_invariant (Nat.le_refl _), future_acyclic, future_read_cml, rfl,
    chain_payload_base (n + 1), chain_payload_current (n + 1),
    fun _ => ⟨.refl rfl, trivial⟩, chain_next_candidate n,
    (chain_next_candidate n).toDirectRefine,
    himage, future_ids, ?_, ?_, future_selected (n + 1), ?_, ?_,
    chain_finish (n + 1), chain_next_refine n, chain_statement (n + 1),
    chain_original_statement n⟩
  · simp only [chain_place, chain_projs_eq]
  · intro i j d
    exact future_direct_graph.trans future_direct_graph.symm
  · intro i j d
    exact ⟨future_graph_transfer, future_graph_transfer⟩
  · rw [← himage]
    exact chain_access_env (n + 1)
  · rw [← himage]
    exact chain_write_env (n + 1)

/-- Pointwise lowering alone does not validate the new ordinary chain:
    leaving its folded base unchanged while lowering its suffix to a
    constructor view passes every pointwise bound but reverses the required
    ordinary edge. The existing target binding check must still reject it. -/
theorem whole_future_pointwise_bounds_need_chain_check :
    ∃ (D : BC.DeclCtx) (Γ : BC.LftCtx) (τ θ : BC.Value),
      D.WellFormed ∧ τ.WellFormed D TyVarCtx.empty.toBC ∧
      θ.WellFormed D TyVarCtx.empty.toBC ∧
      List.Forall₂ (BC.SharedSubtype D TyVarCtx.empty.toBC Γ) [τ, θ] [τ, τ] ∧
      (∀ Α, subtypeSequence D TyVarCtx.empty Γ Α τ [τ]) ∧
      ∀ Α, ¬ subtypeSequence D TyVarCtx.empty Γ Α τ [θ] := by
  refine ⟨D, Γ, τ_f, prepared_future, decls_wf, future_wf _,
    prepared_future_wf _, .cons (.refl rfl)
      (.cons ((future_prepend ∅).toShared decls_wf (prepared_future_wf _)) .nil),
    fun _ => ⟨.refl rfl, trivial⟩, ?_⟩
  intro Α h
  exact no_smaller_future h.1

end BorrowCheck.LLBCA.ViewUpdateCyclicFieldCounterexample

end
