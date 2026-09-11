module

public import BorrowCheck.LLBCA.Proofs.Sim.Invariant
public import BorrowCheck.LLBCA.Proofs.Sim.BorrowDep
public import BorrowCheck.LLBCA.Proofs.Typing.SharedSubtypeTrans
public import BorrowCheck.LLBCA.ViewUpdate
public import BorrowCheck.LLBCA.EvalStatement
public import BorrowCheck.LLBCA.Proofs.Sim.Refinement
public import Mathlib.Data.Set.Finite.Basic

@[expose] public section

namespace BorrowCheck.LLBCA.ViewUpdateNestedBorrowCounterexample

private def Γ : BC.LftCtx :=
  ⟨{⟨"a"⟩}, ∅, ∅, by simp, by simp⟩
private def T_d : BC.TypeDecl :=
  { BC.TypeDecl.default with constructors := [⟨[]⟩, ⟨[]⟩] }
private def D : BC.DeclCtx :=
  ⟨fun T => if T = "T" then some T_d else none, fun _ => none⟩
private def δ : BC.Value := .adt "T" [] []
private def σ : BC.Value := .shrBorrow (some ⟨"a"⟩) δ
private def ρ : BC.Value := .cons "T" 0 [] [] []
private def v : Value := .adt "T" (some 0) false [] [] []
private def inner : Value := .shrBorrow ⟨0⟩ [] ⟨"a"⟩ δ (some ⟨"a"⟩) δ
private def outer (τ₀ τ : BC.Value) : Value :=
  .shrBorrow ⟨1⟩ [] ⟨"a"⟩ τ₀ (some ⟨"a"⟩) τ
private def env (τ₀ τ : BC.Value) : Env :=
  ⟨[.binding ⟨.named "data", .tuple []⟩ (.shrLoan true ⟨0⟩ (some ⟨"a"⟩) v),
    .binding ⟨.named "inner", .tuple []⟩ (.shrLoan true ⟨1⟩ (some ⟨"a"⟩) inner),
    .binding ⟨.named "outer", .tuple []⟩ (outer τ₀ τ)]⟩
private def Ω : Env := env σ σ

private theorem context_order {α β : Option Lifetime} (h : BC.LftLe Γ α β) :
    α = some ⟨"a"⟩ → β = some ⟨"a"⟩ := by
  intro hα
  exact BC.LftLe.eq_of_no_outgoing (Γ := Γ)
    (by simp [BC.LftLive, Γ]) (by simp [Γ]) h hα

private theorem context_finite :
    (Γ.live : Set Lifetime).Finite ∧ (Γ.frozen : Set Lifetime).Finite ∧
      (Γ.constraints : Set BC.LftConstraint).Finite :=
  ⟨Γ.live.finite_toSet, Γ.frozen.finite_toSet, Γ.constraints.finite_toSet⟩

private theorem decls_wf : D.WellFormed := by
  constructor
  · intro T Td hT
    have hTd : some T_d = some Td := by
      change (if T = "T" then some T_d else none) = some Td at hT
      split at hT
      · exact hT
      · cases hT
    cases Option.some.inj hTd
    simp [BC.TypeDecl.WellFormed, BC.TypeDecl.Consistent,
      BC.TypeDecl.WellFormedCtors, BC.TypeDecl.WfVarianceCond,
      BC.TypeDecl.WfMoveable, BC.TypeDecl.WfForgettable,
      BC.TypeDecl.WfLftConstraints, T_d, BC.TypeDecl.default]
  · intro f fd hf
    cases hf

private theorem adt_wf : BC.Value.WellFormed D TyVarCtx.empty.toBC δ := by
  simp [δ, BC.Value.WellFormed, BC.DeclCtx.HasTypeDecl, D, T_d, BC.TypeDecl.default]

private theorem value_wf (Α : BC.LftSet) : v.WellFormed D TyVarCtx.empty Γ Α := by
  simp [v, Value.WellFormed, Values.WellFormed, BC.DeclCtx.HasTypeDecl,
    D, T_d, BC.TypeDecl.default, BC.TypeDecl.fieldTypes, BC.TypeDecl.ctor]
  exact adt_wf

private theorem inner_wf (Α : BC.LftSet) : inner.WellFormed D TyVarCtx.empty Γ Α :=
  ⟨.refl rfl, .refl rfl, adt_wf, adt_wf⟩

private theorem σ_wf : BC.Value.WellFormed D TyVarCtx.empty.toBC σ := by
  simpa only [σ, BC.Value.WellFormed] using adt_wf

private theorem read_value {P : PathElems} {w : Value} (h : Read v P w) :
    P = [] ∧ w = v := by
  cases h with
  | base hp hw => exact ⟨hp, hw⟩
  | fieldAdt hv hget hp hr =>
      cases hv
      simp at hget
  | var hv hp hr
  | derefBox hv hp hr
  | derefMutBorrow hv hp hr
  | deadMutBorrow hv hp hr
  | deadShrBorrow hv hp hr
  | cyclicMutBorrow hv hp hr
  | virtualMutLoan hv hp hr
  | fakeMutLoan hv hp hr
  | shrLoan hv hp hr
  | bot hv hp hr
  | fieldTuple hv hget hp hr => cases hv

private theorem read_borrow {ℓ : LoanId} {τ₀ τ : BC.Value} {P : PathElems} {w : Value}
    (h : Read (.shrBorrow ℓ [] ⟨"a"⟩ τ₀ (some ⟨"a"⟩) τ) P w) :
    P = [] ∧ w = .shrBorrow ℓ [] ⟨"a"⟩ τ₀ (some ⟨"a"⟩) τ := by
  cases h with
  | base hp hw => exact ⟨hp, hw⟩
  | var hv hp hr
  | derefBox hv hp hr
  | derefMutBorrow hv hp hr
  | deadMutBorrow hv hp hr
  | deadShrBorrow hv hp hr
  | cyclicMutBorrow hv hp hr
  | virtualMutLoan hv hp hr
  | fakeMutLoan hv hp hr
  | shrLoan hv hp hr
  | bot hv hp hr
  | fieldTuple hv hget hp hr
  | fieldAdt hv hget hp hr => cases hv

private theorem read_loan {ℓ : LoanId} {u : Value} {P : PathElems} {w : Value}
    (hclosed : ∀ {P w}, Read u P w → P = [] ∧ w = u)
    (h : Read (.shrLoan true ℓ (some ⟨"a"⟩) u) P w) :
    (P = [] ∧ w = .shrLoan true ℓ (some ⟨"a"⟩) u) ∨ (P = [.loan] ∧ w = u) := by
  cases h with
  | base hp hw => exact Or.inl ⟨hp, hw⟩
  | shrLoan hv hp hr =>
      cases hv
      obtain ⟨rfl, rfl⟩ := hclosed hr
      exact Or.inr ⟨hp, rfl⟩
  | var hv hp hr
  | derefBox hv hp hr
  | derefMutBorrow hv hp hr
  | deadMutBorrow hv hp hr
  | deadShrBorrow hv hp hr
  | cyclicMutBorrow hv hp hr
  | virtualMutLoan hv hp hr
  | fakeMutLoan hv hp hr
  | bot hv hp hr
  | fieldTuple hv hget hp hr
  | fieldAdt hv hget hp hr => cases hv

private theorem envRead_cases {τ₀ τ : BC.Value} {π : Path} {w : Value}
    (h : EnvRead (env τ₀ τ) π w) :
    (π = ⟨0, []⟩ ∧ w = .shrLoan true ⟨0⟩ (some ⟨"a"⟩) v) ∨
    (π = ⟨0, [.loan]⟩ ∧ w = v) ∨
    (π = ⟨1, []⟩ ∧ w = .shrLoan true ⟨1⟩ (some ⟨"a"⟩) inner) ∨
    (π = ⟨1, [.loan]⟩ ∧ w = inner) ∨
    (π = ⟨2, []⟩ ∧ w = outer τ₀ τ) := by
  obtain ⟨i, P⟩ := π
  cases h with
  | base hlook hr =>
      cases i with
      | zero =>
          have heq : some (Value.shrLoan true ⟨0⟩ (some ⟨"a"⟩) v) = _ := hlook
          cases Option.some.inj heq
          rcases read_loan read_value hr with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
          · exact Or.inl ⟨rfl, rfl⟩
          · exact Or.inr (Or.inl ⟨rfl, rfl⟩)
      | succ i =>
          cases i with
          | zero =>
              have heq : some (Value.shrLoan true ⟨1⟩ (some ⟨"a"⟩) inner) = _ := hlook
              cases Option.some.inj heq
              rcases read_loan read_borrow hr with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
              · exact Or.inr (Or.inr (Or.inl ⟨rfl, rfl⟩))
              · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, rfl⟩)))
          | succ i =>
              cases i with
              | zero =>
                  have heq : some (outer τ₀ τ) = _ := hlook
                  cases Option.some.inj heq
                  obtain ⟨rfl, rfl⟩ := read_borrow hr
                  exact Or.inr (Or.inr (Or.inr (Or.inr ⟨rfl, rfl⟩)))
              | succ i => simp [env, Env.lookup, Env.bindings] at hlook

private theorem loan_origin {τ₀ τ : BC.Value} {π : Path} {w : Value} {ℓ : LoanId}
    (hr : EnvRead (env τ₀ τ) π w) (hid : w.loanId = some ℓ) :
    (ℓ = ⟨0⟩ ∧ π = ⟨0, []⟩ ∧ w = .shrLoan true ⟨0⟩ (some ⟨"a"⟩) v) ∨
    (ℓ = ⟨1⟩ ∧ π = ⟨1, []⟩ ∧ w = .shrLoan true ⟨1⟩ (some ⟨"a"⟩) inner) := by
  rcases envRead_cases hr with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ |
    ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · cases hid
    exact Or.inl ⟨rfl, rfl, rfl⟩
  · cases hid
  · cases hid
    exact Or.inr ⟨rfl, rfl, rfl⟩
  · cases hid
  · cases hid

private theorem no_borrow {τ₀ τ : BC.Value} {π : Path} {w : Value}
    (hr : EnvRead (env τ₀ τ) π w) : w.mutBorrowId = none := by
  rcases envRead_cases hr with ⟨-, rfl⟩ | ⟨-, rfl⟩ | ⟨-, rfl⟩ | ⟨-, rfl⟩ | ⟨-, rfl⟩
  · rfl
  · rfl
  · rfl
  · rfl
  · rfl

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
      simp only [Ω, env, Env.bindings, List.filterMap_cons, List.filterMap_nil,
        List.mem_cons, List.not_mem_nil, or_false] at hb
      rcases hb with rfl | rfl | rfl
      · exact ⟨by simp, value_wf _⟩
      · exact ⟨by simp, inner_wf _⟩
      · exact ⟨.refl rfl, .refl rfl, σ_wf, σ_wf⟩
    · intro π vis ℓ α₀ α τ_f τs hr
      rcases loan_origin hr rfl with ⟨-, -, heq⟩ | ⟨-, -, heq⟩
      · cases heq
      · cases heq
    · intro π ℓ α₀ α τ_p w hr
      have h := no_borrow hr
      cases h
    · intro π vis ℓ α τ_f τs hr
      rcases loan_origin hr rfl with ⟨-, -, heq⟩ | ⟨-, -, heq⟩
      · cases heq
      · cases heq
    · intro π ℓ α τ_p τ_c w hr
      have h := no_borrow hr
      cases h
    · intro π π' ℓ w w' hr hr' hid hid'
      rcases loan_origin hr hid with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩
      · rcases loan_origin hr' hid' with ⟨-, rfl, -⟩ | ⟨hbad, -, -⟩
        · rfl
        · cases hbad
      · rcases loan_origin hr' hid' with ⟨hbad, -, -⟩ | ⟨-, rfl, -⟩
        · cases hbad
        · rfl
    · intro π π' ℓ w w' hr hr' hid hid'
      rw [no_borrow hr] at hid
      cases hid
    · intro π ℓ P α₀ τ₀ α τ hr
      rcases envRead_cases hr with ⟨-, heq⟩ | ⟨-, heq⟩ | ⟨-, heq⟩ |
        ⟨-, heq⟩ | ⟨-, heq⟩
      · cases heq
      · cases heq
      · cases heq
      · cases heq
        refine ⟨⟨0, []⟩, ⟨0, [.loan]⟩, true, some ⟨"a"⟩, v, v,
          .base rfl (.base rfl rfl), .refl rfl, .base rfl rfl, ?_⟩
        exact .adt rfl rfl rfl (BC.Compat.adt rfl rfl rfl (by simp) (by simp))
          rfl (by simp [T_d]) rfl rfl (by simp [T_d, BC.TypeDecl.fieldTypes, BC.TypeDecl.ctor])
      · cases heq
        exact ⟨⟨1, []⟩, ⟨1, [.loan]⟩, true, some ⟨"a"⟩, inner, inner,
          .base rfl (.base rfl rfl), .refl rfl, .base rfl rfl,
          .shrBorrow rfl rfl (.refl rfl) (.refl rfl)⟩
    · intro b hb
      simp only [Ω, env, Env.bindings, List.filterMap_cons, List.filterMap_nil,
        List.mem_cons, List.not_mem_nil, or_false] at hb
      rcases hb with rfl | rfl | rfl
      · simp [Value.AllValidLifetimes, Values.AllValidLifetimes, BC.LftLiveOpt,
          BC.LftLive, Γ, v]
      · simp [Value.AllValidLifetimes, inner, δ, BC.Value.AllValidLifetimes,
          BC.Values.AllValidLifetimes, BC.LftLiveOpt, BC.LftLive, Γ]
      · simp [Value.AllValidLifetimes, outer, σ, δ, BC.Value.AllValidLifetimes,
          BC.Values.AllValidLifetimes, BC.LftLiveOpt, BC.LftLive, Γ]
  · intro b w hb hbad
    simp [Ω, env, Env.bindings] at hb
    rcases hb with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · cases hbad
    · cases hbad
    · cases hbad
  · simp [Ω, env, Env.OuterFramesFrozen, Env.outFrames, Env.bindings]
  · rw [Env.consAnonList_nil]
    intro π vis ℓ α τ_f τs hr
    rcases loan_origin hr rfl with ⟨-, -, heq⟩ | ⟨-, -, heq⟩
    · cases heq
    · cases heq

private theorem acyclic : Ω.BorrowDepAcyclic := by
  have noEdge : ∀ {ℓ ℓ' n}, DirectBorrowDep Ω ℓ ℓ' n → False := by
    intro ℓ ℓ' n h
    cases h with
    | borrow hr hid hinner htarget hn
    | loan hr hid hinner htarget hn =>
        rcases envRead_cases hr with ⟨-, rfl⟩ | ⟨-, rfl⟩ | ⟨-, rfl⟩ |
          ⟨-, rfl⟩ | ⟨-, rfl⟩
        · cases hid
        · cases hid
        · cases hid
        · cases hid
        · cases hid
  have noDep : ∀ {ℓ ℓ' n}, BorrowDep Ω ℓ ℓ' n → False := by
    intro ℓ ℓ' n h
    induction h with
    | single h => exact noEdge h
    | trans hn h₀ h₁ ih₀ ih₁ => exact ih₀
  intro ℓ n h
  exact (noDep h).elim

private theorem no_folded_constructor
    (h : BC.SharedSubtype D TyVarCtx.empty.toBC Γ δ ρ) : False := by
  cases h with
  | adtStruct hv hw hT hcount hhead hfields hlen hsubs =>
      cases hv
      cases hw
      have hdecl := hT.unique (show D.HasTypeDecl "T" T_d from rfl)
      cases hdecl
      simp [T_d] at hcount
  | refl | mutBorrow | shrBorrow | mutLoan | shrLoan | box | tuple | bot
  | mutBorrowDeadRight | shrBorrowDeadRight | mutLoanDeadLeft | shrLoanLeft
  | mutLoanRight | shrLoanRight | adt | cons | consAdt => grind [δ, ρ]

private theorem no_refined_inner
    (h : SharedSubtypeVT D TyVarCtx.empty Γ inner (.shrBorrow (some ⟨"a"⟩) ρ)) :
    False := by
  cases h with
  | shrBorrow hv hw hge hsub =>
      cases hv
      cases hw
      exact no_folded_constructor hsub
  | shrBorrowDeadRight hw hdead hcompat =>
      cases hw
      exact hdead.not_live (by simp [BC.LftLive, Γ])
  | lit | var | tuple | mutBorrow | cyclicMutBorrow | deadMutBorrow
  | deadMutBorrowSkip | deadShrBorrow | deadShrBorrowSkip | mutLoan
  | virtualMutLoan | cyclicMutLoan | fakeMutLoan | virtualMutLoanSkip
  | fakeMutLoanSkip | shrLoan | box | botBot | botEnter | adt | cons | bot
  | shrLoanLeft | mutLoanRight | shrLoanRight | mutBorrowDeadRight => grind [inner]

private theorem no_refined_invariant (τ₀ : BC.Value)
    (h : Env.SimInvariant D TyVarCtx.empty Γ [] (env τ₀ (.shrBorrow (some ⟨"a"⟩) ρ))) :
    False := by
  have hwf : Env.WellFormedAndLive D TyVarCtx.empty Γ
      (env τ₀ (.shrBorrow (some ⟨"a"⟩) ρ)) := by
    simpa only [Env.consAnonList_nil] using h.core.wellFormedAndLive
  have hout : EnvRead (env τ₀ (.shrBorrow (some ⟨"a"⟩) ρ)) ⟨2, []⟩
      (outer τ₀ (.shrBorrow (some ⟨"a"⟩) ρ)) := .base rfl (.base rfl rfl)
  obtain ⟨π_l, π_a, vis, β, v_l, v_a, hloan, hle, hp, hshared⟩ := hwf.sbToSl hout
  rcases loan_origin hloan rfl with ⟨hbad, -, -⟩ | ⟨-, hpath, hvalue⟩
  · cases hbad
  · cases hvalue
    have heq : v_a = inner := by
      cases hp with
      | base hP hv => exact hv
      | derefBox | derefMutBorrow | derefMutBorrowDerefCapa
      | enterDeadMutBorrow | enterDeadShrBorrow | enterSharedLoan
      | enterVirtualMutLoan | enterFakeMutLoan | cyclicMutLoan
      | enterVirtualBottom | fieldTuple | fieldAdt => grind [inner]
    subst v_a
    have hwfOuter := hwf.bindingsWf
      (⟨.named "outer", .tuple []⟩, outer τ₀ (.shrBorrow (some ⟨"a"⟩) ρ))
      (by simp [env, Env.bindings])
    have hview : BC.SharedSubtype D TyVarCtx.empty.toBC Γ
        τ₀ (.shrBorrow (some ⟨"a"⟩) ρ) := hwfOuter.2.1
    exact no_refined_inner (SharedSubtypeVT.trans decls_wf (inner_wf ∅) hshared hview)

private theorem access_inner_path {τ : BC.Value} {Pi : BC.PathElems}
    (h : BC.Access Γ σ [.deref] .immut τ Pi) : Pi = [.deref] := by
  cases h with
  | derefSharedBorrow hv hP hPi hk hr =>
      cases hv
      cases hr with
      | base hp hv hpath =>
          subst_vars
          rfl
      | derefBox | derefMutBorrow | derefSharedBorrow | enterMutableLoan
      | enterSharedLoan | fieldTuple | fieldCons => grind [δ]
  | base | derefBox | derefMutBorrow | enterMutableLoan | enterSharedLoan
  | fieldTuple | fieldCons => grind [σ]

private theorem write_inner {τ : BC.Value}
    (h : BC.Write σ [.deref] ρ τ) : τ = .shrBorrow (some ⟨"a"⟩) ρ := by
  cases h with
  | derefShrBorrow hv hP hout hw =>
      cases hv
      injection hP
      subst_vars
      cases hw with
      | base hp hv =>
          subst_vars
          rfl
      | derefBox | derefMutBorrow | derefShrBorrow | mutLoan | shrLoan
      | fieldTuple | fieldCons => grind
  | base | derefBox | derefMutBorrow | mutLoan | shrLoan | fieldTuple
  | fieldCons => grind [σ]

private theorem update_outer {Α : BC.LftSet} {Λ : Finset LoanId} {out : Value}
    (h : UpdateView D TyVarCtx.empty Γ Α Λ (outer σ σ) [.deref, .deref] ρ out) :
    ∃ τ₀, out = outer τ₀ (.shrBorrow (some ⟨"a"⟩) ρ) := by
  cases h with
  | derefShrBorrow hv hP hα hacc hw hsub₀ hsub hout =>
      cases hv
      injection hP
      subst_vars
      have hpath := access_inner_path hacc
      rw [hpath] at hw
      have htype := write_inner hw
      exact ⟨_, by simp only [outer, htype]; rfl⟩
  | base | derefBox | derefMutBorrow | enterShrLoan | enterFakeMutLoan
  | fieldTuple | fieldAdt => grind [outer]

private theorem update_shape {Ω' : Env}
    (h : UpdateViewPlace D TyVarCtx.empty Γ Ω ⟨"outer", [.deref, .deref]⟩ ρ Ω') :
    ∃ τ₀, Ω' = env τ₀ (.shrBorrow (some ⟨"a"⟩) ρ) := by
  cases h with
  | @place i root out hfind hlook huv hwrite =>
      have hi : i = 2 := Option.some.inj hfind.symm
      subst i
      have hroot : root = outer σ σ := Option.some.inj hlook.symm
      subst root
      obtain ⟨τ₀, rfl⟩ := update_outer huv
      cases hwrite with
      | base hlook' hw hΩ =>
          cases hw with
          | base hP hout =>
              subst_vars
              exact ⟨τ₀, rfl⟩
          | var | derefBox | derefMutBorrow | deadMutBorrow | deadShrBorrow
          | cyclicMutBorrow | virtualMutLoan | fakeMutLoan | bot | shrLoan
          | fieldTuple | fieldAdt => grind

private theorem no_invariant_update :
    ¬ ∃ Ω', UpdateViewPlace D TyVarCtx.empty Γ Ω ⟨"outer", [.deref, .deref]⟩ ρ Ω' ∧
      Env.SimInvariant D TyVarCtx.empty Γ [] Ω' := by
  rintro ⟨Ω', hu, hi⟩
  obtain ⟨τ₀, rfl⟩ := update_shape hu
  exact no_refined_invariant τ₀ hi

private def Ω_c : BC.Env :=
  Ω.toBC.update 2 (.shrBorrow (some ⟨"a"⟩) (.shrBorrow (some ⟨"a"⟩) ρ))

private theorem access :
    BC.EnvAccess Γ Ω.toBC ⟨"outer", [.deref, .deref]⟩ .immut δ
      ⟨2, [.deref, .deref]⟩ :=
  .base rfl rfl
    (.derefSharedBorrow (by simp only [outer, Value.toBC]; rfl) rfl rfl (Or.inl rfl)
      (.derefSharedBorrow rfl rfl rfl (Or.inl rfl) (.base rfl rfl rfl))) rfl

private theorem place :
    Place Γ Ω ⟨"outer", [.deref, .deref]⟩ .immut v ⟨0, [.loan]⟩ :=
  .base rfl rfl
    (.derefShrBorrow rfl (.base (π := ⟨1, []⟩) rfl (.base rfl rfl)) rfl (Or.inl rfl)
      (.derefShrBorrow rfl (.base (π := ⟨0, []⟩) rfl (.base rfl rfl)) rfl
        (Or.inl rfl) (.base rfl rfl)))

private theorem constructor_view : SharedSubtypeVT D TyVarCtx.empty Γ v ρ :=
  .cons rfl rfl (BC.Compat.adt rfl rfl rfl (by simp) (by simp)) rfl (by simp)

private theorem write :
    BC.EnvWrite Ω.toBC ⟨2, [.deref, .deref]⟩ ρ Ω_c :=
  .base rfl
    (.derefShrBorrow (by simp only [outer, Value.toBC]; rfl) rfl rfl
      (.derefShrBorrow rfl rfl rfl (.base rfl rfl))) rfl

private def refinedInner : Value :=
  .shrBorrow ⟨0⟩ [] ⟨"a"⟩ ρ (some ⟨"a"⟩) δ

private def prepared (τ₀ τ : BC.Value) : Env :=
  ⟨[.binding ⟨.named "data", .tuple []⟩ (.shrLoan true ⟨0⟩ (some ⟨"a"⟩) v),
    .binding ⟨.named "inner", .tuple []⟩ (.shrLoan true ⟨1⟩ (some ⟨"a"⟩) refinedInner),
    .binding ⟨.named "outer", .tuple []⟩ (outer τ₀ τ)]⟩

private def σ_c : BC.Value := .shrBorrow (some ⟨"a"⟩) ρ

private theorem prepared_invisible (τ₀ : BC.Value) :
    (prepared τ₀ σ).toBC = Ω.toBC := by
  simp [prepared, Ω, env, refinedInner, inner, outer,
    Env.toBC, Env.curFrame, Env.bindings, bindingsToBC, Value.toBC]

private theorem checked_outer {Ω_s : Env} {old : Value} {τ₀ τ : BC.Value}
    (hget : Ω_s.bindings[2]? = some (⟨.named "outer", .tuple []⟩, old))
    (hlt : 2 < Ω_s.curFrame.bindings.length)
    (hloan : EnvRead Ω_s ⟨1, []⟩
      (.shrLoan true ⟨1⟩ (some ⟨"a"⟩) refinedInner))
    (hwf : (outer τ₀ τ).WellFormed D TyVarCtx.empty Γ ∅)
    (hlive : (outer τ₀ τ).AllValidLifetimes Γ)
    (hshared : SharedSubtypeVT D TyVarCtx.empty Γ refinedInner τ₀) :
    CheckBinding D TyVarCtx.empty Γ Ω_s 2 (outer τ₀ τ) := by
  refine ⟨⟨.named "outer", .tuple []⟩, old, hget, hwf, hlive, ?_, ?_, ?_, ?_⟩
  · intro Q ℓ α₀ α τ_p c hr
    obtain ⟨hp, heq⟩ := read_borrow hr
    cases heq
  · intro Q ℓ P α₀ σ₀ α σ hr
    obtain ⟨hp, heq⟩ := read_borrow hr
    cases heq
    exact ⟨⟨1, []⟩, ⟨1, [.loan]⟩, true, some ⟨"a"⟩, refinedInner, refinedInner,
      hloan, .refl rfl, .base rfl rfl, hshared⟩
  · intro h
    cases h
  · intro h
    exact (Nat.not_le_of_gt hlt h).elim

private theorem checked_steps :
    DirectRefine D TyVarCtx.empty Γ Ω (prepared σ σ) ∧
      DirectRefine D TyVarCtx.empty Γ (prepared σ σ) (prepared σ_c σ) ∧
      DirectRefine D TyVarCtx.empty Γ (prepared σ_c σ) (prepared σ_c σ_c) := by
  have hwρ : ρ.WellFormed D TyVarCtx.empty.toBC := by
    simp [ρ, BC.Value.WellFormed, BC.DeclCtx.HasTypeDecl, D, T_d,
      BC.TypeDecl.default, BC.TypeDecl.fieldTypes, BC.TypeDecl.ctor]
  have hwσ : σ_c.WellFormed D TyVarCtx.empty.toBC := by
    simpa only [σ_c, BC.Value.WellFormed] using hwρ
  have hρ : BC.SharedSubtype D TyVarCtx.empty.toBC Γ ρ δ :=
    .consAdt rfl rfl rfl (.refl rfl) (by simp [T_d]) rfl rfl (by simp)
  have hσ : BC.SharedSubtype D TyVarCtx.empty.toBC Γ σ_c σ :=
    .shrBorrow rfl rfl (.refl rfl) hρ
  have hwinner (Α : BC.LftSet) : refinedInner.WellFormed D TyVarCtx.empty Γ Α :=
    ⟨.refl rfl, hρ, hwρ, adt_wf⟩
  have hcheck₁ : CheckBinding D TyVarCtx.empty Γ Ω 1
      (.shrLoan true ⟨1⟩ (some ⟨"a"⟩) refinedInner) := by
    refine ⟨⟨.named "inner", .tuple []⟩,
      .shrLoan true ⟨1⟩ (some ⟨"a"⟩) inner, rfl,
      ⟨by simp, hwinner _⟩, ?_, ?_, ?_, ?_, ?_⟩
    · simp [refinedInner, ρ, δ, Value.AllValidLifetimes, BC.Value.AllValidLifetimes,
       BC.Values.AllValidLifetimes, BC.LftLiveOpt, BC.LftLive, Γ]
    · intro Q ℓ α₀ α τ_p c hr
      rcases read_loan read_borrow hr with ⟨hp, heq⟩ | ⟨hp, heq⟩
      · cases heq
      · cases heq
    · intro Q ℓ P α₀ τ₀ α τ hr
      rcases read_loan read_borrow hr with ⟨hp, heq⟩ | ⟨hp, heq⟩
      · cases heq
      · cases heq
        exact ⟨⟨0, []⟩, ⟨0, [.loan]⟩, true, some ⟨"a"⟩, v, v,
          .base rfl (.base rfl rfl), .refl rfl, .base rfl rfl, constructor_view⟩
    · intro h
      cases h
    · intro h
      simp [Ω, env, Env.curFrame, Env.bindings] at h
  have hshared : SharedSubtypeVT D TyVarCtx.empty Γ refinedInner σ_c :=
    .shrBorrow rfl rfl (.refl rfl) (.refl rfl)
  have hcheck₂ : CheckBinding D TyVarCtx.empty Γ (prepared σ σ) 2 (outer σ_c σ) :=
    checked_outer rfl (by simp [prepared, Env.curFrame, Env.bindings])
      (.base rfl (.base rfl rfl)) ⟨.refl rfl, hσ, hwσ, σ_wf⟩
      (by simp [outer, σ_c, σ, ρ, δ, Value.AllValidLifetimes, BC.Value.AllValidLifetimes,
       BC.Values.AllValidLifetimes, BC.LftLiveOpt, BC.LftLive, Γ]) hshared
  have hcheck₃ :
      CheckBinding D TyVarCtx.empty Γ (prepared σ_c σ) 2 (outer σ_c σ_c) :=
    checked_outer rfl (by simp [prepared, Env.curFrame, Env.bindings])
      (.base rfl (.base rfl rfl)) ⟨.refl rfl, .refl rfl, hwσ, hwσ⟩
      (by simp [outer, σ_c, ρ, Value.AllValidLifetimes, BC.Value.AllValidLifetimes,
       BC.Values.AllValidLifetimes, BC.LftLiveOpt, BC.LftLive, Γ]) hshared
  refine ⟨.initial (i := 1) rfl (.shrLoan rfl rfl (.base rfl rfl)) hρ hρ
    (.shrLoan rfl rfl rfl (.base rfl rfl)) hcheck₁
    (.base rfl (.base rfl rfl)
      (by simp [Ω, env, prepared, refinedInner, Env.update, Env.updateElems])), ?_, ?_⟩
  · exact .initial (i := 2) rfl (.base rfl rfl) hσ hσ (.base rfl rfl) hcheck₂
      (.base rfl (.base rfl rfl) (by simp [prepared, outer, Env.update, Env.updateElems]))
  · exact .current (i := 2) (Pi := []) rfl rfl (by simp)
      (.refl rfl) hσ (.base rfl rfl) hcheck₃
      (.base rfl (.base rfl rfl) (by simp [prepared, outer, Env.update, Env.updateElems]))

private theorem checked_refinement :
    Refine D TyVarCtx.empty Γ Ω (prepared σ_c σ_c) :=
  .step checked_steps.1
    (.step checked_steps.2.1 (.step checked_steps.2.2 (.refl rfl)))

private theorem prepared_output : (prepared σ_c σ_c).toBC = Ω_c := by
  simp [prepared, Ω_c, Ω, env, refinedInner, inner, outer, σ_c,
    Env.toBC, Env.curFrame, Env.bindings, bindingsToBC, BC.Env.update, Value.toBC]

private theorem checked_evaluation (n : Nat) :
    EvalStmt D TyVarCtx.empty Γ Ω n
      (.match ⟨"outer", [.deref, .deref]⟩ [(0, []), (1, [])])
      (.state .unit Γ (prepared σ_c σ_c)) := by
  refine .matchAdt (T_d := T_d) (l := 0) rfl access place rfl rfl ?_ ?_
    checked_refinement prepared_output (.empty rfl .refl rfl)
  · simpa [v, ρ, T_d, BC.TypeDecl.default, BC.TypeDecl.fieldTypes, BC.TypeDecl.ctor,
      BC.Value.substDecl] using constructor_view
  · simpa [ρ, T_d, BC.TypeDecl.default, BC.TypeDecl.fieldTypes, BC.TypeDecl.ctor,
      BC.Value.substDecl] using write

/-- The nested example now evaluates after three checked steps: prepare the
    inner initial type, prepare the outer initial type, then refine the outer
    current type. Both preparation steps leave the complete BC image unchanged,
    and universal refinement preservation supplies the full output invariant. -/
theorem checked_refinement_regression :
    ∃ (D : BC.DeclCtx) (Δ : TyVarCtx) (Γ : BC.LftCtx)
      (Ω Ω₁ Ω₂ Ω₃ : Env) (Ω_c : BC.Env) (s : BC.Statement),
      D.WellFormed ∧ (Γ.live : Set Lifetime).Finite ∧ (Γ.frozen : Set Lifetime).Finite ∧
      (Γ.constraints : Set BC.LftConstraint).Finite ∧
      Env.SimInvariant D Δ Γ [] Ω ∧ Ω.BorrowDepAcyclic ∧
      DirectRefine D Δ Γ Ω Ω₁ ∧ DirectRefine D Δ Γ Ω₁ Ω₂ ∧
      DirectRefine D Δ Γ Ω₂ Ω₃ ∧
      Ω₁.toBC = Ω.toBC ∧ Ω₂.toBC = Ω.toBC ∧
      Refine D Δ Γ Ω Ω₃ ∧ Ω₃.toBC = Ω_c ∧
      Env.SimInvariant D Δ Γ [] Ω₃ ∧ Ω₃.BorrowDepAcyclic ∧
      ∀ n, EvalStmt D Δ Γ Ω n s (.state .unit Γ Ω₃) := by
  have hout := checked_refinement.preserves invariant acyclic
  exact ⟨D, TyVarCtx.empty, Γ, Ω, prepared σ σ, prepared σ_c σ, prepared σ_c σ_c,
    Ω_c, .match ⟨"outer", [.deref, .deref]⟩ [(0, []), (1, [])],
    decls_wf, context_finite.1, context_finite.2.1, context_finite.2.2,
    invariant, acyclic, checked_steps.1, checked_steps.2.1, checked_steps.2.2,
    prepared_invisible σ, prepared_invisible σ_c, checked_refinement,
    prepared_output, hout.1, hout.2, checked_evaluation⟩

/-- A finite-context LEGACY UpdateView-Place obstruction: the path crosses two
    shared borrows, but that judgement updates only
    the first stored view. Its matching loan still contains an inner borrow
    with a folded initial view of a two-constructor ADT.
    This does not refute checked Refine or assert a statement-level
    evaluation counterexample. -/
theorem counterexample :
    ∃ (D : BC.DeclCtx) (Δ : TyVarCtx) (Γ : BC.LftCtx) (Ω : Env) (Ω_c : BC.Env)
      (p : BC.Place) (π : BC.Path) (π_v : Path) (T_d : BC.TypeDecl),
      D.WellFormed ∧
      (Γ.live : Set Lifetime).Finite ∧ (Γ.frozen : Set Lifetime).Finite ∧
      (Γ.constraints : Set BC.LftConstraint).Finite ∧
      Env.SimInvariant D Δ Γ [] Ω ∧ Ω.BorrowDepAcyclic ∧
      BC.EnvAccess Γ Ω.toBC p .immut (.adt "T" [] []) π ∧
      D.HasTypeDecl "T" T_d ∧
      Place Γ Ω p .immut (.adt "T" (some 0) false [] [] []) π_v ∧
      SharedSubtypeVT D Δ Γ (.adt "T" (some 0) false [] [] [])
        (.cons "T" 0 [] [] (T_d.fieldTypes 0 [] [])) ∧
      BC.EnvWrite Ω.toBC π (.cons "T" 0 [] [] (T_d.fieldTypes 0 [] [])) Ω_c ∧
      ¬ ∃ Ω_l,
        UpdateViewPlace D Δ Γ Ω p (.cons "T" 0 [] [] (T_d.fieldTypes 0 [] [])) Ω_l ∧
        Env.SimInvariant D Δ Γ [] Ω_l ∧
        Ω_l.BorrowDepAcyclic ∧ Ω_l.toBC = Ω_c := by
  refine ⟨D, TyVarCtx.empty, Γ, Ω, Ω_c, ⟨"outer", [.deref, .deref]⟩,
    ⟨2, [.deref, .deref]⟩, ⟨0, [.loan]⟩, T_d, decls_wf,
    context_finite.1, context_finite.2.1, context_finite.2.2,
    invariant, acyclic, access, rfl, place, constructor_view, write, ?_⟩
  rintro ⟨Ω_l, hu, hi, ha, heq⟩
  exact no_invariant_update ⟨Ω_l, hu, hi⟩

end BorrowCheck.LLBCA.ViewUpdateNestedBorrowCounterexample

end
