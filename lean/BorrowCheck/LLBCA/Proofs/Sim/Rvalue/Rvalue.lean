module

public import BorrowCheck.LLBCA.Proofs.Sim.Environment.RbHiddenEqInv418
public import BorrowCheck.LLBCA.Proofs.Sim.Environment.OuterLandingTransport98
public import BorrowCheck.LLBCA.Proofs.Sim.Environment.SimKitOuterWrap
public import BorrowCheck.LLBCA.Proofs.Sim.Environment.VarFrozen
public import BorrowCheck.LLBCA.Proofs.Sim.Environment.KillStepTransports
public import BorrowCheck.LLBCA.Proofs.Sim.Environment.LoansLandedAnon
public import BorrowCheck.LLBCA.Proofs.Sim.Environment.AnchorsContained
public import BorrowCheck.LLBCA.Proofs.Sim.Overwritable
public import BorrowCheck.LLBCA.Proofs.Sim.Core.RvalueNamespace
public import BorrowCheck.LLBCA.Proofs.Sim.Rvalue.SharedAccess
public import BorrowCheck.LLBCA.Proofs.Sim.Operand
public import BorrowCheck.LLBCA.Proofs.Sim.Rvalue.SharedNormalize
public import BorrowCheck.LLBCA.Proofs.Sim.Rvalue.MutBorrowReloc
public import BorrowCheck.LLBCA.Proofs.Sim.Rvalue.ReservedBorrowReloc
public import BorrowCheck.LLBCA.Proofs.Sim.Rvalue.SharedReloc
public import BorrowCheck.LLBCA.Proofs.Sim.Rvalue.HiddenWrap
public import BorrowCheck.LLBCA.Proofs.Sim.Rvalue.EnlargeWalk
public import BorrowCheck.LLBCA.Proofs.Sim.BorrowGraph.BorrowGraphCut
public import BorrowCheck.LLBCA.Proofs.Sim.Environment.OuterRevealedTransport
public import BorrowCheck.BC.Proofs.SymbolsSubtyping
public import BorrowCheck.LLBCA.Proofs.Sim.Core.NamespacePermutation
public import BorrowCheck.LLBCA.Proofs.Sim.Paths.BCUnfold
public import BorrowCheck.BC.Proofs.SigWellFormed
public import BorrowCheck.BC.Proofs.FreshBelowExtend
public import BorrowCheck.LLBCA.Proofs.Sim.Environment.Stage7Env
public import BorrowCheck.LLBCA.Proofs.Sim.Environment.FksV2Transport
public import BorrowCheck.LLBCA.Proofs.Sim.Environment.KitHiddenWrap
public import BorrowCheck.LLBCA.Proofs.Sim.Rvalue.HiddenWrapLost
public import BorrowCheck.LLBCA.Proofs.Sim.Environment.SimKitHTransports
public import BorrowCheck.LLBCA.Proofs.Sim.Call.R2cKitB
public import BorrowCheck.LLBCA.Proofs.Sim.Environment.SimKitRelocate
public import BorrowCheck.LLBCA.Proofs.Sim.Environment.FksCorr208

@[expose] public section

namespace BorrowCheck.LLBCA

open BorrowCheck.BC (LftCtx LftLive LftGe)

/-- Proof-side literal type notation, including transparent singleton views. -/
abbrev Literal.toType (lv : Literal) : BC.Ty := .lit lv.toBC

theorem Literal.toType_eq_toBC (lv : Literal) :
    lv.toType = (Value.lit none lv).toBC := by
  simp only [Literal.toType, Value.toBC]

/-- A BC path realised in a value is visible: it enters only children that `toBC` converts,
    and hidden shared loans. -/
theorem Value.RealizesPath.visibleAlong {v : Value} {Pi : BC.PathElems} {Pi_l : PathElems}
    (h : v.RealizesPath Pi Pi_l) : v.VisibleAlong Pi_l := by
  induction h with
  | hidden hv hP hu ih =>
      subst hv hP
      exact Value.visibleAlong_cons.mpr ⟨_, rfl, ih⟩
  | nil hPi hPl =>
      subst hPl
      exact Value.visibleAlong_nil _
  | @step v c e Pi Pi₀ Pi_l Q hns hPi hc hPl hu hstep ih =>
      subst hPl
      refine Value.visibleAlong_cons.mpr ⟨c, ?_, ih⟩
      cases v with
      | box =>
          cases e with
          | deref => simpa [BC.PathElem.toLLBCA, Value.childAt, Value.visibleChildAt] using hc
          | _ => simp [BC.PathElem.toLLBCA, Value.ImagePathStep] at hstep
      | mutBorrow =>
          cases e with
          | deref => simpa [BC.PathElem.toLLBCA, Value.childAt, Value.visibleChildAt] using hc
          | _ => simp [BC.PathElem.toLLBCA, Value.ImagePathStep] at hstep
      | fakeMutLoan =>
          cases e with
          | loan => simpa [BC.PathElem.toLLBCA, Value.childAt, Value.visibleChildAt] using hc
          | _ => simp [BC.PathElem.toLLBCA, Value.ImagePathStep] at hstep
      | shrLoan vis =>
          cases vis with
          | true =>
              cases e with
              | loan => simpa [BC.PathElem.toLLBCA, Value.childAt, Value.visibleChildAt] using hc
              | _ => simp [BC.PathElem.toLLBCA, Value.ImagePathStep] at hstep
          | false => exact absurd rfl (hns _ _ _)
      | resLoan res =>
          cases res with
          | true =>
              cases e with
              | loan => simpa [BC.PathElem.toLLBCA, Value.childAt, Value.visibleChildAt] using hc
              | _ => simp [BC.PathElem.toLLBCA, Value.ImagePathStep] at hstep
          | false => simp [Value.ImagePathStep] at hstep
      | tuple =>
          cases e with
          | field i => simpa [BC.PathElem.toLLBCA, Value.childAt, Value.visibleChildAt] using hc
          | _ => simp [BC.PathElem.toLLBCA, Value.ImagePathStep] at hstep
      | adt T n cons =>
          cases cons with
          | true =>
              cases e with
              | field i =>
                  simpa [BC.PathElem.toLLBCA, Value.childAt, Value.visibleChildAt] using hc
              | _ => simp [BC.PathElem.toLLBCA, Value.ImagePathStep] at hstep
          | false => simp [Value.ImagePathStep] at hstep
      | _ => simp [Value.ImagePathStep] at hstep

/-- The place of a shared borrow (`Rv-SharedBorrow-Fresh`) is visible. -/
theorem Place.noShrDeref_visiblePath {Γ : LftCtx} {Ω : Env} {p : BC.Place} {v : Value}
    {i : Nat} {Pi : BC.PathElems} {Pi_l : PathElems} (hclosed : Env.ClosedCycles Ω)
    (hpl : Place Γ Ω p .noShrDeref v ⟨i, Pi_l⟩)
    (hreal : ∀ r, Ω.lookup i = some r → r.RealizesPath Pi Pi_l) :
    Ω.VisiblePath ⟨i, Pi_l⟩ := by
  have hfind := place_noShrDeref_findVarPos hclosed hpl
  have hlt := Env.lt_curFrame_length_of_findVarPos hfind
  have hget : Ω.bindings[i]? = some Ω.curFrame.bindings[i] := by
    rw [← Env.curFrame_bindings_getElem?_of_findVarPos hfind, List.getElem?_eq_getElem hlt]
  have hb := Env.binder_of_findVarPos hfind hget
  have hl : Ω.lookup i = some Ω.curFrame.bindings[i].2 := by
    simp [Env.lookup, hget]
  refine ⟨p.var, Ω.curFrame.bindings[i].2, ?_, (hreal _ hl).visibleAlong⟩
  rw [hget, ← hb]
  rfl

/-- `Rv-MutableBorrow` preserves the self-referential invariants: the borrowed value moves into
    the new borrow, whose initial lifetime is not hidden, and the new loan is left behind. -/
theorem Env.selfrefFields_rvMutBorrow {Δ : TyVarCtx} {Γ : LftCtx} {Ω Ω' : Env} {π : Path}
    {v_c : Value} {ℓ : LoanId} {α β : Lifetime} {τ_p : BC.Ty}
    (hr : EnvRead Ω π v_c) (hw : EnvWrite Ω π (.mutLoan true ℓ α α τ_p []) Ω')
    (hvis : Ω.VisiblePath π) (hα : α ∉ Ω.hidden)
    {h : Nat}
    (hsel : Ω.HiddenPinned Γ ∧ Env.PinnedLinks D Δ Γ Ω ∧ Env.FrozenKillStepsHeld D Δ Γ h Ω) :
    (Env.consAnon (.mutBorrow ℓ α (some β) τ_p τ_p v_c) Ω').HiddenPinned Γ ∧
      Env.PinnedLinks D Δ Γ (Env.consAnon (.mutBorrow ℓ α (some β) τ_p τ_p v_c) Ω') ∧
      Env.FrozenKillStepsHeld D Δ Γ (h + 1)
        (Env.consAnon (.mutBorrow ℓ α (some β) τ_p τ_p v_c) Ω') := by
  have hH := Env.mem_hidden_movePlace hr hw rfl rfl
  refine Env.selfrefFields_consAnon_wrap (v := v_c) (u := .mutBorrow ℓ α (some β) τ_p τ_p v_c)
    (e := .deref) ?_ rfl (fun he => by cases he) ?_ (fun _ _ _ _ _ _ _ _ he => by cases he)
    (Env.selfrefFields_moveOut hr hw hvis (fun e => by cases e with | deref | loan | bot | var | cycle | field | ifThenElse => rfl)
      (fun he => by cases he) (fun he => by cases he) rfl
      (by simpa [Value.initLfts] using hα) hsel)
  · intro e c
    cases e with
    | deref => simp [Value.childAt, eq_comm]
    | loan | bot | var | cycle | field | ifThenElse => simp [Value.childAt]
  · intro ℓ' α₀ α' τ₁ τ₂ w he
    simp only [Value.mutBorrow.injEq] at he
    rw [← he.2.1]
    refine ⟨fun hm => hα ((hH α).mp ?_), fun hm => hα ((hH α).mp ?_)⟩
    · rw [Env.hidden_consAnon]
      exact List.mem_append_right _ hm
    · rw [Env.hidden_consAnon]
      exact List.mem_append_left _ hm

/-- `Rv-ReservedBorrow` preserves the self-referential invariants: the borrowed value is wrapped
    in place in the new visible reserved loan, whose initial lifetimes are not hidden. -/
theorem Env.selfrefFields_rvResBorrow {Δ : TyVarCtx} {Γ : LftCtx} {Ω Ω' : Env} {π : Path}
    {v_c : Value} {ℓ : LoanId} {α β : Lifetime} {τ_p τ_f : BC.Ty}
    (hr : EnvRead Ω π v_c)
    (hw : EnvWrite Ω π (.resLoan true ℓ α (some α) τ_p v_c true β (some β) τ_f []) Ω')
    (hvis : Ω.VisiblePath π) (hα : α ∉ Ω.hidden) (hβ : β ∉ Ω.hidden)
    {h : Nat}
    (hsel : Ω.HiddenPinned Γ ∧ Env.PinnedLinks D Δ Γ Ω ∧ Env.FrozenKillStepsHeld D Δ Γ h Ω) :
    (Env.consAnon (.resBorrow true ℓ α α τ_p [] β (some β) τ_f τ_f) Ω').HiddenPinned Γ ∧
      Env.PinnedLinks D Δ Γ (Env.consAnon (.resBorrow true ℓ α α τ_p [] β (some β) τ_f τ_f) Ω') ∧
      Env.FrozenKillStepsHeld D Δ Γ (h + 1)
        (Env.consAnon (.resBorrow true ℓ α α τ_p [] β (some β) τ_f τ_f) Ω') := by
  have hHeq : Ω'.hidden = Ω.hidden := hw.hidden_eq hr rfl
  refine Env.selfrefFields_consAnon_leaf (fun e => by cases e with | deref | loan | bot | var | cycle | field | ifThenElse => rfl)
    (fun he => by cases he) (fun he => by cases he) rfl
    (Env.selfrefFields_wrap (e₀ := .loan) hr hw ?_ rfl (fun he => by cases he)
      (fun he => by cases he) rfl (Or.inl hvis) ?_ hsel)
  · intro e c
    cases e with
    | loan => simp [Value.childAt, eq_comm]
    | deref | bot | var | cycle | field | ifThenElse => simp [Value.childAt]
  · intro a ha
    simp only [Value.initLfts, if_true, Finset.mem_union, Finset.mem_insert,
      Finset.mem_singleton] at ha
    rcases ha with (rfl | rfl) | ha
    · exact Or.inr hα
    · exact Or.inr hβ
    · exact Or.inl ha

/-- `Rv-SharedBorrow-Fresh` preserves the self-referential invariants: the borrowed value is
    wrapped in place in the new visible shared loan. -/
theorem Env.selfrefFields_rvShrBorrowFresh {Δ : TyVarCtx} {Γ : LftCtx} {Ω Ω' : Env}
    {π : Path} {v_a : Value} {ℓ : LoanId} {α β : Lifetime} {τ_c : BC.Ty}
    (hr : EnvRead Ω π v_a) (hw : EnvWrite Ω π (.shrLoan true ℓ (some α) v_a) Ω')
    (hvis : Ω.VisiblePath π)
    {h : Nat}
    (hsel : Ω.HiddenPinned Γ ∧ Env.PinnedLinks D Δ Γ Ω ∧ Env.FrozenKillStepsHeld D Δ Γ h Ω) :
    (Env.consAnon (.shrBorrow ℓ β τ_c (some β) τ_c) Ω').HiddenPinned Γ ∧
      Env.PinnedLinks D Δ Γ (Env.consAnon (.shrBorrow ℓ β τ_c (some β) τ_c) Ω') ∧
      Env.FrozenKillStepsHeld D Δ Γ (h + 1)
        (Env.consAnon (.shrBorrow ℓ β τ_c (some β) τ_c) Ω') := by
  refine Env.selfrefFields_consAnon_leaf (fun e => by cases e with | deref | loan | bot | var | cycle | field | ifThenElse => rfl)
    (fun he => by cases he) (fun he => by cases he) rfl
    (Env.selfrefFields_wrap (e₀ := .loan) hr hw ?_ rfl (fun he => by cases he)
      (fun he => by cases he) rfl (Or.inl hvis) (fun a ha => Or.inl ha) hsel)
  intro e c
  cases e with
  | loan => simp [Value.childAt, eq_comm]
  | deref | bot | var | cycle | field | ifThenElse => simp [Value.childAt]

/-- `Rv-SharedBorrow-Borrow` and `Rv-SharedBorrow-Loan` preserve the self-referential
    invariants: the reached value is wrapped in place in a new hidden shared loan, which keeps
    the BC views and the initial lifetimes of the values above it. -/
theorem Env.selfrefFields_rvShrBorrowHidden {Δ : TyVarCtx} {Γ : LftCtx} {Ω Ω' : Env}
    {π : Path} {v_a : Value} {ℓ : LoanId} {β : Lifetime} {τ_c : BC.Ty}
    (hr : EnvRead Ω π v_a) (hw : EnvWrite Ω π (.shrLoan false ℓ (some β) v_a) Ω')
    {h : Nat}
    (hsel : Ω.HiddenPinned Γ ∧ Env.PinnedLinks D Δ Γ Ω ∧ Env.FrozenKillStepsHeld D Δ Γ h Ω) :
    (Env.consAnon (.shrBorrow ℓ β τ_c (some β) τ_c) Ω').HiddenPinned Γ ∧
      Env.PinnedLinks D Δ Γ (Env.consAnon (.shrBorrow ℓ β τ_c (some β) τ_c) Ω') ∧
      Env.FrozenKillStepsHeld D Δ Γ (h + 1)
        (Env.consAnon (.shrBorrow ℓ β τ_c (some β) τ_c) Ω') := by
  refine Env.selfrefFields_consAnon_leaf (fun e => by cases e with | deref | loan | bot | var | cycle | field | ifThenElse => rfl)
    (fun he => by cases he) (fun he => by cases he) rfl
    (Env.selfrefFields_wrap (e₀ := .loan) hr hw ?_ rfl (fun he => by cases he)
      (fun he => by cases he) rfl
      (Or.inr ⟨by simp [Value.toBC], by simp [Value.initLfts]⟩) (fun a ha => Or.inl ?_) hsel)
  · intro e c
    cases e with
    | loan => simp [Value.childAt, eq_comm]
    | deref | bot | var | cycle | field | ifThenElse => simp [Value.childAt]
  · simpa [Value.initLfts] using ha

/-- Dropping an anonymous value without loans or hidden lifetimes from the top of the stack
    preserves the self-referential invariants. -/
theorem Env.selfrefFields_tail {Δ : TyVarCtx} {Γ : LftCtx} {Ω : Env} {w : Value} {h : Nat}
    (hloans : w.loans = []) (hhid : w.hidden = [])
    (hsel : (Env.consAnonList [w] Ω).HiddenPinned Γ ∧
      Env.PinnedLinks D Δ Γ (Env.consAnonList [w] Ω) ∧
      Env.FrozenKillStepsHeld D Δ Γ (h + 1) (Env.consAnonList [w] Ω)) :
    (Env.consAnonList [] Ω).HiddenPinned Γ ∧
      Env.PinnedLinks D Δ Γ (Env.consAnonList [] Ω) ∧
      Env.FrozenKillStepsHeld D Δ Γ h (Env.consAnonList [] Ω) :=
  (Env.selfrefFields_consAnon_iff hloans hhid).mp hsel

/-- Dropping an anonymous literal from the top of the stack preserves the self-referential
    invariants. -/
theorem Env.selfrefFields_tail_lit {Δ : TyVarCtx} {Γ : LftCtx} {Ω : Env}
    {q : Option (SymbolicId × Bool)} {lv : Literal} {h : Nat}
    (hsel : (Env.consAnonList [.lit q lv] Ω).HiddenPinned Γ ∧
      Env.PinnedLinks D Δ Γ (Env.consAnonList [.lit q lv] Ω) ∧
      Env.FrozenKillStepsHeld D Δ Γ (h + 1) (Env.consAnonList [.lit q lv] Ω)) :
    (Env.consAnonList [] Ω).HiddenPinned Γ ∧
      Env.PinnedLinks D Δ Γ (Env.consAnonList [] Ω) ∧
      Env.FrozenKillStepsHeld D Δ Γ h (Env.consAnonList [] Ω) :=
  Env.selfrefFields_tail (by simp [Value.loans]) (by simp [Value.hidden]) hsel

/-- Replacing the anonymous literal on top of the stack preserves the self-referential
    invariants. -/
theorem Env.selfrefFields_replace_lit {Δ : TyVarCtx} {Γ : LftCtx} {Ω : Env}
    {q : Option (SymbolicId × Bool)} {lv lv' : Literal} {h : Nat}
    (hsel : (Env.consAnonList [.lit q lv] Ω).HiddenPinned Γ ∧
      Env.PinnedLinks D Δ Γ (Env.consAnonList [.lit q lv] Ω) ∧
      Env.FrozenKillStepsHeld D Δ Γ (h + 1) (Env.consAnonList [.lit q lv] Ω)) :
    (Env.consAnonList [.lit none lv'] Ω).HiddenPinned Γ ∧
      Env.PinnedLinks D Δ Γ (Env.consAnonList [.lit none lv'] Ω) ∧
      Env.FrozenKillStepsHeld D Δ Γ (h + 1) (Env.consAnonList [.lit none lv'] Ω) :=
  (Env.selfrefFields_consAnon_iff (by simp [Value.loans]) (by simp [Value.hidden])).mpr
    (Env.selfrefFields_tail_lit hsel)

/-! ### FKS v2 twins (`Env.FrozenKillStepsHeld2`) -/

/-- `Env.selfrefFields_rvMutBorrow` for the held v2 body. -/
theorem Env.FrozenKillStepsHeld2.rvMutBorrow {Δ : TyVarCtx} {Γ : LftCtx} {Ω Ω' : Env}
    {π : Path} {v_c : Value} {ℓ : LoanId} {α β : Lifetime} {τ_p : BC.Ty}
    (hr : EnvRead Ω π v_c) (hw : EnvWrite Ω π (.mutLoan true ℓ α α τ_p []) Ω')
    (hvis : Ω.VisiblePath π) (hα : α ∉ Ω.hidden) {h : Nat} (hp : Ω.HiddenPinned Γ)
    (hf : Env.FrozenKillStepsHeld2 D Δ Γ h Ω) :
    Env.FrozenKillStepsHeld2 D Δ Γ (h + 1)
      (Env.consAnon (.mutBorrow ℓ α (some β) τ_p τ_p v_c) Ω') := by
  have hH := Env.mem_hidden_movePlace hr hw rfl rfl
  refine (hf.moveOut hr hw hvis (fun e => by cases e with | deref | loan | bot | var | cycle | field | ifThenElse => rfl) (fun he => by cases he)
    rfl hp).consAnon_wrap (v := v_c) (e := .deref) ?_ rfl rfl ?_
    (fun _ _ _ _ _ _ _ _ he => by cases he)
  · intro e c
    cases e with
    | deref => simp [Value.childAt, eq_comm]
    | loan | bot | var | cycle | field | ifThenElse => simp [Value.childAt]
  · intro ℓ' α₀ α' τ₁ τ₂ w he
    simp only [Value.mutBorrow.injEq] at he
    rw [← he.2.1]
    refine ⟨fun hm => hα ((hH α).mp ?_), fun hm => hα ((hH α).mp ?_)⟩
    · rw [Env.hidden_consAnon]
      exact List.mem_append_right _ hm
    · rw [Env.hidden_consAnon]
      exact List.mem_append_left _ hm

/-- `Env.selfrefFields_rvResBorrow` for the held v2 body. -/
theorem Env.FrozenKillStepsHeld2.rvResBorrow {Δ : TyVarCtx} {Γ : LftCtx} {Ω Ω' : Env}
    {π : Path} {v_c : Value} {ℓ : LoanId} {α β : Lifetime} {τ_p τ_f : BC.Ty}
    (hr : EnvRead Ω π v_c)
    (hw : EnvWrite Ω π (.resLoan true ℓ α (some α) τ_p v_c true β (some β) τ_f []) Ω')
    (hvis : Ω.VisiblePath π) {h : Nat} (hf : Env.FrozenKillStepsHeld2 D Δ Γ h Ω) :
    Env.FrozenKillStepsHeld2 D Δ Γ (h + 1)
      (Env.consAnon (.resBorrow true ℓ α α τ_p [] β (some β) τ_f τ_f) Ω') := by
  refine Env.FrozenKillStepsHeld2.consAnon_leaf (fun e => by cases e with | deref | loan | bot | var | cycle | field | ifThenElse => rfl)
    (fun he => by cases he) rfl
    (hf.wrap (e₀ := .loan) hr hw ?_ rfl (fun he => by cases he) rfl (Or.inl hvis))
  intro e c
  cases e with
  | loan => simp [Value.childAt, eq_comm]
  | deref | bot | var | cycle | field | ifThenElse => simp [Value.childAt]

/-- `Env.selfrefFields_rvShrBorrowFresh` for the held v2 body. -/
theorem Env.FrozenKillStepsHeld2.rvShrBorrowFresh {Δ : TyVarCtx} {Γ : LftCtx} {Ω Ω' : Env}
    {π : Path} {v_a : Value} {ℓ : LoanId} {α β : Lifetime} {τ_c : BC.Ty}
    (hr : EnvRead Ω π v_a) (hw : EnvWrite Ω π (.shrLoan true ℓ (some α) v_a) Ω')
    (hvis : Ω.VisiblePath π) {h : Nat} (hf : Env.FrozenKillStepsHeld2 D Δ Γ h Ω) :
    Env.FrozenKillStepsHeld2 D Δ Γ (h + 1)
      (Env.consAnon (.shrBorrow ℓ β τ_c (some β) τ_c) Ω') := by
  refine Env.FrozenKillStepsHeld2.consAnon_leaf (fun e => by cases e with | deref | loan | bot | var | cycle | field | ifThenElse => rfl)
    (fun he => by cases he) rfl
    (hf.wrap (e₀ := .loan) hr hw ?_ rfl (fun he => by cases he) rfl (Or.inl hvis))
  intro e c
  cases e with
  | loan => simp [Value.childAt, eq_comm]
  | deref | bot | var | cycle | field | ifThenElse => simp [Value.childAt]

/-- `Env.selfrefFields_rvShrBorrowHidden` for the held v2 body. -/
theorem Env.FrozenKillStepsHeld2.rvShrBorrowHidden {Δ : TyVarCtx} {Γ : LftCtx} {Ω Ω' : Env}
    {π : Path} {v_a : Value} {ℓ : LoanId} {β : Lifetime} {τ_c : BC.Ty}
    (hr : EnvRead Ω π v_a) (hw : EnvWrite Ω π (.shrLoan false ℓ (some β) v_a) Ω')
    {h : Nat} (hf : Env.FrozenKillStepsHeld2 D Δ Γ h Ω) :
    Env.FrozenKillStepsHeld2 D Δ Γ (h + 1)
      (Env.consAnon (.shrBorrow ℓ β τ_c (some β) τ_c) Ω') := by
  refine Env.FrozenKillStepsHeld2.consAnon_leaf (fun e => by cases e with | deref | loan | bot | var | cycle | field | ifThenElse => rfl)
    (fun he => by cases he) rfl
    (hf.wrap (e₀ := .loan) hr hw ?_ rfl (fun he => by cases he) rfl
      (Or.inr (by simp [Value.toBC])))
  intro e c
  cases e with
  | loan => simp [Value.childAt, eq_comm]
  | deref | bot | var | cycle | field | ifThenElse => simp [Value.childAt]

/-- The value held at the head of a simulation environment is well formed at
    `Α = ∅` and `allowDead = false`, and all its lifetimes are live in the
    *same* `Γ`, so it can never be a mutable loan hidden from the BC view;
    WF-CYCLE — the head is read at the `cycle`-free path `⟨0, []⟩` — rules out a
    hidden *cyclic* mutable loan, whose optional lifetime escapes the dead/live
    clash; and a hidden **shared** loan is refuted outright, since at
    `allowDead = false` its justification needs an enclosing visible shared loan
    recorded in `Α`, and `Α = ∅` here. -/
theorem Env.SimInvariant.head_hiddenMutLoan_elim {Δ : TyVarCtx}
    {Γ : LftCtx} {Ω : Env} {v : Value} {τ : BC.Ty}
    (hinv : Env.SimInvariant D Δ Γ [v] Ω)
    (hhidden : v.HiddenMutLoan τ ∨ v.HiddenCyclicMutLoan τ ∨
      v.HiddenShrLoan τ) :
    False := by
  have hwf : v.WellFormed D Δ (Env.hctx Γ (Env.consAnonList [v] Ω)) ∅ :=
    hinv.core.wellFormedAndLive.bindingsWf (.anon, v)
      (by simp [Env.consAnonList, Env.consAnon])
  have hal : Value.AllValidLifetimes (Env.hctx Γ (Env.consAnonList [v] Ω)) v :=
    id <| hinv.core.wellFormedAndLive.allLive (.anon, v)
      (by simp [Env.consAnonList, Env.consAnon])
  rcases hhidden with hmut | hcyc | hshr
  · exact hiddenLoan_absurd (Ω := Env.consAnonList [v] Ω) (π := ⟨0, []⟩)
      hinv.closedCycles (by simp)
      (EnvRead.base rfl (.base rfl rfl)) hwf hal (Or.inl hmut)
  · exact hiddenLoan_absurd (Ω := Env.consAnonList [v] Ω) (π := ⟨0, []⟩)
      hinv.closedCycles (by simp)
      (EnvRead.base rfl (.base rfl rfl)) hwf hal (Or.inr hcyc)
  · obtain ⟨ℓ, α, w, rfl, -⟩ := hshr
    simp only [Value.WellFormed] at hwf
    rcases hwf.1 trivial with ⟨hmode, -⟩ | ⟨γ, hγ, -⟩
    · exact Bool.false_ne_true hmode
    · simp at hγ

/-- A plain literal BC view retains an untagged or hidden-tagged runtime payload.
    §2.4: the hidden-shared-loan disjunct is forced — `toBC`'s hidden-SL case
    erases the wrapper, so a literal's LLBCα witness may be a stack of hidden
    shared loans around it. -/
theorem toBC_lit_inv {v : Value} {τ_lit : BC.Literal.Ty}
    (h : v.toBC = .lit τ_lit) :
    (∃ q, ∃ lv : Literal, v = .lit q lv ∧ lv.toType = .lit τ_lit) ∨
    v.HiddenMutLoan (.lit τ_lit) ∨
    v.HiddenCyclicMutLoan (.lit τ_lit) ∨
    v.HiddenShrLoan (.lit τ_lit) ∨ v.ReservedImage (.lit τ_lit) ∨
    ∃ f τs τ_fn_0, v = .fnPtr f τs (.lit τ_lit) τ_fn_0 := by
  apply Value.toBC_cases h
  case fnPtr =>
      intro f τs τ_fn τ_fn_0 hv hτ
      subst hτ
      exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨f, τs, τ_fn_0, hv⟩))))
  case litUntagged =>
      intro lv hv hτ
      exact Or.inl ⟨none, lv, hv, hτ.symm⟩
  case litHidden =>
      intro s lv hv hτ
      exact Or.inl ⟨some (s, false), lv, hv, hτ.symm⟩
  case mutLoanHidden =>
      intros
      rename_i hv hτ
      exact Or.inr (Or.inl ⟨_, _, _, _, _, hv, hτ.symm⟩)
  case cyclicMutLoanHidden =>
      intros
      rename_i hv hτ
      exact Or.inr (Or.inr (Or.inl ⟨_, _, _, _, _, hv, hτ.symm⟩))
  case shrLoanHidden =>
      intros
      rename_i hv hto hτ
      subst hτ
      exact Or.inr (Or.inr (Or.inr (Or.inl ⟨_, _, _, hv, hto⟩)))
  case cyclicResLoanHidden | resLoanHidden =>
      intros
      rename_i hv ht
      subst hv
      refine Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ?_))))
      exact ⟨by simpa only [Value.toBC] using ht.symm, trivial⟩
  case resLoanReserved | resLoanVisible | resBorrowReserved | resBorrowMutable | activatedResLoan
      | activatedResBorrow | cyclicResLoanVisible | cyclicResBorrow =>
      intros
      simp only [reduceCtorEq] at *
  case var | tuple | mutLoanVisible | mutBorrow | adt | variants | cons | deadMutBorrow
      | virtualMutLoan | cyclicMutLoanVisible | cyclicMutBorrow | pinnedMutBorrow | fakeMutLoan
      | shrLoanVisible | shrBorrow | deadShrBorrow | box | bot
      | litVisible | ifThenElseTrue | ifThenElseFalse =>
      intros
      simp only [reduceCtorEq] at *

theorem Env.SimInvariant.head_lit_inv {Δ : TyVarCtx}
    {Γ : LftCtx} {Ω : Env} {v : Value} {τ : BC.Literal.Ty}
    (h : Env.SimInvariant D Δ Γ [v] Ω) (hto : v.toBC = .lit τ) :
    ∃ q lv, v = .lit q lv ∧ lv.toType = .lit τ := by
  apply (toBC_lit_inv hto).resolve_right
  intro hh
  have hw := h.core.wellFormedAndLive.bindingsWf (.anon, v)
    (by simp [Env.consAnonList, Env.consAnon])
  rcases hh with hm | hc | hs | hr | ⟨f, τs, τ_fn_0, hf⟩
  · exact h.head_hiddenMutLoan_elim (Or.inl hm)
  · exact h.head_hiddenMutLoan_elim (Or.inr (Or.inl hc))
  · exact h.head_hiddenMutLoan_elim (Or.inr (Or.inr hs))
  · have hl := h.core.wellFormedAndLive.allLive (.anon, v)
      (by simp [Env.consAnonList, Env.consAnon])
    exact hr.not_plain hw (id hl) trivial
  · subst hf
    exact Value.WellFormed.visibleFnPtr_foreign_absurd hw rfl

/-- A plain literal image under an injective namespace is already the same
plain literal before renaming. This recovers the runtime scalar-operation guard. -/
theorem Value.toBC_lit_of_toBCWithSymbolicIds {v : Value}
    {ν : SymbolicId → SymbolicId} {τ : BC.Literal.Ty}
    (hinj : Function.Injective ν) (hto : v.toBCWithSymbolicIds ν = .lit τ) :
    v.toBC = .lit τ := by
  classical
  obtain ⟨ρ, hρ⟩ := hinj.hasLeftInverse
  have hid : ρ ∘ ν = id := funext hρ
  have h := congrArg (BC.Ty.substSymbolicIds ρ) hto
  simpa only [Value.toBCWithSymbolicIds, BC.Ty.substSymbolicIds_comp, hid,
    BC.Ty.substSymbolicIds_id, BC.Ty.substSymbolicIds] using h

theorem Env.SimInvariant.head_lit_inv_of_namespace {Δ : TyVarCtx}
    {Γ : LftCtx} {Ω : Env} {v : Value} {τ : BC.Literal.Ty}
    {ν : SymbolicId → SymbolicId}
    (hinj : Function.Injective ν)
    (h : Env.SimInvariant D Δ Γ [v] Ω)
    (hto : v.toBCWithSymbolicIds ν = .lit τ) :
    ∃ q lv, v = .lit q lv ∧ lv.toType = .lit τ := by
  exact h.head_lit_inv (Value.toBC_lit_of_toBCWithSymbolicIds hinj hto)

/-- Dropping an anonymous head value without hidden lifetimes keeps `hidden_wf`. -/
theorem Env.HiddenWf.tail_consAnon {Γ : LftCtx} {Ω : Env} {v : Value}
    (h : Env.HiddenWf Γ (Env.consAnon v Ω)) (hv : v.hidden = []) : Env.HiddenWf Γ Ω := by
  have hhid : (Env.consAnon v Ω).hidden = Ω.hidden := by
    rw [Env.hidden_consAnon, hv, List.nil_append]
  obtain ⟨hnd, hdisj, hnamed, hanchors⟩ := h
  refine ⟨hhid ▸ hnd, hhid ▸ hdisj, fun x w hw => ?_, fun b w hw => ?_⟩
  · rw [← hhid]
    exact hnamed x w (by simp only [Env.bindings_consAnon, List.mem_cons]; exact Or.inr hw)
  · exact hanchors b w (by simp only [Env.bindings_consAnon, List.mem_cons]; exact Or.inr hw)

/-- Replacing an anonymous head value by one with the same hidden list keeps `hidden_wf`. -/
theorem Env.HiddenWf.consAnon_congr {Γ : LftCtx} {Ω : Env} {v w : Value}
    (h : Env.HiddenWf Γ (Env.consAnon v Ω)) (hv : w.hidden = v.hidden)
    (hanc : v.AnchorsHidden → w.AnchorsHidden) : Env.HiddenWf Γ (Env.consAnon w Ω) := by
  have hhid : (Env.consAnon w Ω).hidden = (Env.consAnon v Ω).hidden := by
    rw [Env.hidden_consAnon, Env.hidden_consAnon, hv]
  obtain ⟨hnd, hdisj, hnamed, hanchors⟩ := h
  refine ⟨hhid ▸ hnd, hhid ▸ hdisj, fun x u hu => ?_, fun b u hu => ?_⟩
  · rw [hhid]
    simp only [Env.bindings_consAnon, List.mem_cons, Prod.mk.injEq, reduceCtorEq,
      false_and, false_or] at hu
    exact hnamed x u (by simp only [Env.bindings_consAnon, List.mem_cons]; exact Or.inr hu)
  · simp only [Env.bindings_consAnon, List.mem_cons, Prod.mk.injEq] at hu
    rcases hu with ⟨-, rfl⟩ | hu
    · exact hanc (hanchors .anon v (by simp [Env.bindings_consAnon]))
    · exact hanchors b u (by simp only [Env.bindings_consAnon, List.mem_cons]; exact Or.inr hu)

theorem simInvariant_tail_lit {Δ : TyVarCtx} {Γ : LftCtx} {Ω : Env}
    {q : Option (SymbolicId × Bool)} {lv : Literal}
    (h : Env.SimInvariant D Δ Γ [.lit q lv] Ω) :
    Env.SimInvariant D Δ Γ [] Ω := by
  have hvf := (h.varFrozen.of_consAnonList).consAnonList (vs := []) (by simp)
  /- round m248B: `outer_unexposed` across the pop of the literal -/
  have houT : Env.MembersUnexposed_m210C D Γ (Env.consAnonList [] Ω) :=
    h.outerUnexposed.popNoHidden_m248B (by simp [Value.hidden])
  /- round m354A: `outer_nf_syn` across the pop of the literal -/
  have hnfT : Env.OuterNFSyn_m349I Γ (Env.consAnonList [] Ω) :=
    (show Env.OuterNFSyn_m349I Γ (Env.consAnon (.lit q lv) Ω) from h.outerNFSyn).popAnon_m354A
      (by simp [Value.hidden])
  have hmbT : Env.OuterMbSyn_m353I Γ (Env.consAnonList [] Ω) :=
    (show Env.OuterMbSyn_m353I Γ (Env.consAnon (.lit q lv) Ω) from h.outerMbSyn).popAnon_m367B
      (by simp [Value.hidden])
  have hp2 := h.hiddenPinned2
  have haa := h.anchorsAcyclic
  have hf2 := h.fks2
  have hkS : Env.SimKitB D Δ Γ (Env.consAnon (.lit q lv) Ω) := h.kitB
  -- route (K): pop the literal (no mutable borrow, no hidden lifetime)
  have hkH : Env.SimKitH D Δ Γ [] Ω := h.kitH.popPlain rfl
  have hksT : Env.SimKitKS D Δ Γ [] Ω := Env.SimKitKS.popPlain_kst h rfl
  /- round m203A (plan K3): F‴ₕ across the pop of the literal, no row `Env.SimKitOpen.fksVA` -/
  have hfvaT : Env.FksViewHidUnprot_m112D D Δ Γ (Env.consAnonList [] Ω) := by
    rw [Env.consAnonList_nil]
    exact Env.FksViewHidUnprot_m112D.of_consAnon_m114D (v := .lit q lv) h.fksViewHidUnprot
      (by simp [Env.hidden_consAnon, Value.hidden])
      (by simp [Env.anchors_consAnon, Value.anchorList, Value.folds])
      (Env.hctx_consAnon_of_hidden_nil (by simp [Value.hidden]))
  /- The stored landing clauses (round m98I): the pop keeps the frames below the current one. -/
  obtain ⟨hloT, hploT⟩ := h.outerPopPlain_m98I rfl
  /- round m418B: `rb_hidden_eq` across the pop -/
  have hrbT : Env.RbHiddenEq (Env.consAnonList [] Ω) := by
    rw [Env.consAnonList_nil]
    exact Env.RbHiddenEq.popAnon (v := .lit q lv) h.rbHiddenEq
  have hupS := h.upWf
  have hpin2VS := h.curHiddenPinned2V
  obtain ⟨⟨hwf, hanon, hfrozen, hanch⟩, hclosed, hacyc, hhw, hpin, hlinks, hfks, horc, hac⟩ := h
  replace hfrozen := hfrozen.stored
  replace hanch := hanch.stored
  obtain ⟨hpin', hlinks', hfks'⟩ := Env.selfrefFields_tail_lit ⟨hpin, hlinks, hfks⟩
  have hp2T := Env.HiddenPinned2W.consAnonList_swap (A := [.lit q lv]) (B := []) hp2
      (fun a => by simp [Env.consAnonList, Env.hidden_consAnon, Value.hidden])
      (fun p => by simp [Env.consAnonList, Env.anchors_consAnon, Value.anchorList, Value.folds])
  have hkT : Env.SimKitB D Δ Γ (Env.consAnonList [] Ω) :=
    hkS.of_consAnon_plain rfl
  refine Env.SimInvariant.PreFlip.toSimBO_m90I ?_ hvf hkT hkH (Env.HeldHiddenWf.nil _) hloT hploT
    (hks := hksT) (hfva := hfvaT) (hou := houT) (hnf := hnfT) (hrb := hrbT) (hmb := hmbT)
    (hpin2V := hpin2VS.consAnonList_swap (A := [.lit q lv]) (B := [])
      (fun a => by simp [Env.consAnonList, Env.hidden_consAnon, Value.hidden])
      (fun p => by simp [Env.consAnonList, Env.anchors_consAnon, Value.anchorList, Value.folds]))
  refine ⟨⟨?_, fun hm hb => by
      have h := hanon hm hb
      rwa [show Env.consAnonList [Value.lit q lv] Ω = Env.consAnon (.lit q lv) Ω from rfl,
        Env.hctx_consAnon_of_hidden_nil (by simp [Value.hidden])] at h, ?_, ?_⟩, ?_,
    hacyc.tail_consAnonList, ?_, hpin', hlinks', hfks',
    horc.consAnonList (held' := []) (Ω' := Ω) (fun _ hp => hp)
      (fun a => by simp [Env.consAnonList, Env.hidden_consAnon, Value.hidden])
      (by
        rw [show Env.consAnonList [Value.lit q lv] Ω = Env.consAnon (.lit q lv) Ω from rfl,
          Env.hctx_consAnon_of_hidden_nil (by simp [Value.hidden])]
        rfl),
    Env.AnchorsContained.of_subset hac
      (fun a => by simp [Env.consAnonList, Env.hidden_consAnon, Value.hidden])
      (fun p hp => by
        simpa [Env.consAnonList, Env.anchors_consAnon, Value.anchorList, Value.folds] using hp)
      (fun b v hm => ⟨b, by
        simp only [Env.consAnonList, Env.bindings_consAnon]
        exact List.mem_cons_of_mem _ hm⟩),
    hp2T,
    haa.of_subset fun p hp => by
      simpa [Env.consAnonList, Env.anchors_consAnon, Value.anchorList, Value.folds] using hp,
      Env.FrozenKillSteps2W.ofReal (Env.FrozenKillStepsHeld2.of_consAnon (w := .lit q lv)
        (by simp [Value.hidden]) hf2),
      hupS.popAnon_of_hidden_nil rfl⟩
  · simpa [Env.consAnonList] using
      wf_tail_loanFree hwf (by simp [Value.loans]) (by simp [Value.hidden])
  · exact (hfrozen.consAnonList (held' := []) (Ω' := Ω) (fun _ hp => hp)).toOuterFrozen
      (Env.hctx_frozen_le_of_eq (Env.hctx_consAnon_of_hidden_nil (v := .lit q lv) rfl).symm)
  · exact (hanch.consAnonList (held' := []) (Ω' := Ω) (fun _ hp => hp)).toStored
      (Env.hctx_frozen_le_of_eq (Env.hctx_consAnon_of_hidden_nil (v := .lit q lv) rfl).symm)
  · exact Env.ClosedCycles.tail_consAnonList (held := [Value.lit q lv]) hclosed
  · exact Env.HiddenWf.tail_consAnon (v := .lit q lv) hhw (by simp [Value.hidden])

private theorem simInvariant_cons_opaque_lit {Δ : TyVarCtx} {Γ : LftCtx}
    {Ω : Env} (lv : BC.Literal.Val) (h : Env.SimInvariant D Δ Γ [] Ω) :
    Env.SimInvariant D Δ Γ [.lit none ⟨false, lv⟩] Ω := by
  obtain ⟨Ω', v, he, hi, hΩ, ht⟩ := opLit_sim_held (lv := lv) h
  cases he with
  | lit ho hv henv =>
      cases ho
      subst hv
      simp only [Env.consAnonList_nil] at henv
      subst Ω'
      exact hi
  | literalValue ho hv henv =>
      cases ho
      subst hv
      simp only [Value.toBC, Literal.toBC, BC.Literal.Val.toType,
        BC.Ty.lit.injEq] at ht
      cases lv with
      | bool | int => simp [BC.Literal.Val.ty] at ht
  | move ho | copy ho | tuple ho | cons ho => cases ho

private theorem literal_bool_of_type {lv : Literal}
    (h : lv.toType = BC.Ty.lit .bool) :
    ∃ b, lv = ⟨false, .bool b⟩ := by
  cases lv with
  | mk transparent raw =>
      cases transparent with
      | true => simp [Literal.toType, Literal.toBC] at h
      | false =>
          cases raw with
          | bool b => exact ⟨b, rfl⟩
          | int => simp [Literal.toType, Literal.toBC, BC.Literal.Val.ty] at h

private theorem literal_int_of_type {lv : Literal} {τ_int : BC.IntTy}
    (h : lv.toType = BC.Ty.lit (.int τ_int)) :
    ∃ n, lv = ⟨false, .int τ_int n⟩ := by
  cases lv with
  | mk transparent raw =>
      cases transparent with
      | true => simp [Literal.toType, Literal.toBC] at h
      | false =>
          cases raw with
          | int τ_int' n =>
              simp only [Literal.toType, Literal.toBC, BC.Literal.Val.ty, BC.Ty.lit.injEq,
                BC.Literal.Ty.int.injEq] at h
              subst h
              exact ⟨n, rfl⟩
          | bool => simp [Literal.toType, Literal.toBC, BC.Literal.Val.ty] at h

/-- The result of an arithmetic operation is an opaque literal of the
    operands' integer type. -/
theorem Value.toBCWithSymbolicIds_lit_arith {«⊙_arith» : BC.ArithOp} {τ_int : BC.IntTy}
    {n m : BitVec τ_int.width} (ν : SymbolicId → SymbolicId) :
    (Value.lit none ⟨false, BC.Literal.arith «⊙_arith» τ_int n m⟩).toBCWithSymbolicIds ν =
      .lit (.int τ_int) := by
  cases «⊙_arith» with
  | add => simp [Value.toBCWithSymbolicIds, Value.toBC, Literal.toBC,
      BC.Literal.Val.ty, BC.Literal.arith, BC.Ty.substSymbolicIds]
  | sub => simp [Value.toBCWithSymbolicIds, Value.toBC, Literal.toBC,
      BC.Literal.Val.ty, BC.Literal.arith, BC.Ty.substSymbolicIds]
  | mul => simp [Value.toBCWithSymbolicIds, Value.toBC, Literal.toBC,
      BC.Literal.Val.ty, BC.Literal.arith, BC.Ty.substSymbolicIds]
  | div => simp [Value.toBCWithSymbolicIds, Value.toBC, Literal.toBC,
      BC.Literal.Val.ty, BC.Literal.arith, BC.Ty.substSymbolicIds]
  | rem => simp [Value.toBCWithSymbolicIds, Value.toBC, Literal.toBC,
      BC.Literal.Val.ty, BC.Literal.arith, BC.Ty.substSymbolicIds]

theorem rvOp_sim {Δ : TyVarCtx} {Γ : LftCtx} {Ω : Env} {o : BC.Operand}
    {τ : BC.Ty} {Ω_r' : BC.Env}
    (h : OpSim D Δ Γ Ω o τ Ω_r') :
    RvSim D Δ Γ Ω (.op o) τ Ω_r' := by
  obtain ⟨Ω', v, he, hinv, hΩ, hto⟩ := h
  exact ⟨Ω', v, EvalRv.op rfl he, hinv, hΩ, hto⟩

theorem rvBoolNot_sim_of_namespace {Δ : TyVarCtx} {Γ : LftCtx} {Ω : Env} {o : BC.Operand}
    {Ω_r' : BC.Env}
    {ν : SymbolicId → SymbolicId} (hinj : Function.Injective ν)
    (hinv : Env.SimInvariant D Δ Γ [] Ω)
    (ho : BC.EvalOp D Δ.toBC Γ (Ω.toBCWithSymbolicIds ν) o (.lit .bool) Ω_r') :
    ∃ Ω' v, EvalRv D Δ Γ Ω (.unOp .not o) v Ω' ∧
      Env.SimInvariant D Δ Γ [v] Ω' ∧ Ω'.toBCWithSymbolicIds ν = Ω_r' ∧
      v.toBCWithSymbolicIds ν = .lit .bool := by
  obtain ⟨Ω', v, he, hinv', hΩ, hto⟩ :=
    operand_sim_of_namespace hinj ho hinv
  have hraw := Value.toBC_lit_of_toBCWithSymbolicIds hinj hto
  obtain ⟨q, lv, hv, hty⟩ :=
    hinv'.head_lit_inv hraw
  subst hv
  obtain ⟨b, rfl⟩ := literal_bool_of_type hty
  exact ⟨Ω', .lit none ⟨false, .bool (!b)⟩, EvalRv.boolNot rfl he hraw rfl,
    simInvariant_cons_opaque_lit _ (simInvariant_tail_lit hinv'), hΩ,
    by simp [Value.toBCWithSymbolicIds, Value.toBC, Literal.toBC,
      BC.Literal.Val.ty, BC.Ty.substSymbolicIds]⟩

theorem rvBoolNot_sim {Δ : TyVarCtx} {Γ : LftCtx} {Ω : Env} {o : BC.Operand}
    {Ω_r' : BC.Env}
    (hinv : Env.SimInvariant D Δ Γ [] Ω)
    (ho : BC.EvalOp D Δ.toBC Γ Ω.toBC o (.lit .bool) Ω_r') :
    RvSim D Δ Γ Ω (.unOp .not o) (.lit .bool) Ω_r' := by
  simpa only [RvSim, Env.toBCWithSymbolicIds_id, Value.toBCWithSymbolicIds_id] using
    rvBoolNot_sim_of_namespace Function.injective_id hinv
      (by simpa only [Env.toBCWithSymbolicIds_id] using ho)

theorem rvBinOpArith_sim_of_namespace {Δ : TyVarCtx} {Γ : LftCtx} {Ω : Env}
    {o₁ o₂ : BC.Operand} {«⊙_arith» : BC.ArithOp}
    {τ_int : BC.IntTy} {Ω_r₁ Ω_r' : BC.Env}
    {ν : SymbolicId → SymbolicId} (hinj : Function.Injective ν)
    (hinv : Env.SimInvariant D Δ Γ [] Ω)
    (ho₁ : BC.EvalOp D Δ.toBC Γ (Ω.toBCWithSymbolicIds ν) o₁ (.lit (.int τ_int)) Ω_r₁)
    (ho₂ : BC.EvalOp D Δ.toBC Γ Ω_r₁ o₂ (.lit (.int τ_int)) Ω_r') :
    (∃ Ω' v, EvalRv D Δ Γ Ω (.binOp (.arith «⊙_arith») o₁ o₂) v Ω' ∧
      Env.SimInvariant D Δ Γ [v] Ω' ∧ Ω'.toBCWithSymbolicIds ν = Ω_r' ∧
      v.toBCWithSymbolicIds ν = .lit (.int τ_int)) ∨
      EvalRvAbort D Δ Γ Ω (.binOp (.arith «⊙_arith») o₁ o₂) := by
  obtain ⟨Ω₁, v₁, he₁, hinv₁, hΩ₁, hto₁⟩ :=
    operand_sim_of_namespace hinj ho₁ hinv
  have hraw₁ := Value.toBC_lit_of_toBCWithSymbolicIds hinj hto₁
  obtain ⟨q₁, lv₁, hv₁, hty₁⟩ :=
    hinv₁.head_lit_inv hraw₁
  subst hv₁
  obtain ⟨n, rfl⟩ := literal_int_of_type hty₁
  have hinv₁' := simInvariant_tail_lit hinv₁
  rw [← hΩ₁] at ho₂
  obtain ⟨Ω₂, v₂, he₂, hinv₂, hΩ₂, hto₂⟩ :=
    operand_sim_of_namespace hinj ho₂ hinv₁'
  have hraw₂ := Value.toBC_lit_of_toBCWithSymbolicIds hinj hto₂
  obtain ⟨q₂, lv₂, hv₂, hty₂⟩ :=
    hinv₂.head_lit_inv hraw₂
  subst hv₂
  obtain ⟨m, rfl⟩ := literal_int_of_type hty₂
  by_cases hab : BC.Literal.arithAbort «⊙_arith» τ_int n m
  · exact Or.inr (EvalRvAbort.binOpAbort rfl he₁ hraw₁ he₂ hraw₂ hab)
  · refine Or.inl ⟨Ω₂, .lit none ⟨false, BC.Literal.arith «⊙_arith» τ_int n m⟩,
      EvalRv.binOpArith rfl he₁ hraw₁ he₂ hraw₂ hab rfl,
      simInvariant_cons_opaque_lit _ (simInvariant_tail_lit hinv₂), hΩ₂, ?_⟩
    exact Value.toBCWithSymbolicIds_lit_arith ν

theorem rvBinOpArith_sim {Δ : TyVarCtx} {Γ : LftCtx} {Ω : Env}
    {o₁ o₂ : BC.Operand} {«⊙_arith» : BC.ArithOp}
    {τ_int : BC.IntTy} {Ω_r₁ Ω_r' : BC.Env}
    (hinv : Env.SimInvariant D Δ Γ [] Ω)
    (ho₁ : BC.EvalOp D Δ.toBC Γ Ω.toBC o₁ (.lit (.int τ_int)) Ω_r₁)
    (ho₂ : BC.EvalOp D Δ.toBC Γ Ω_r₁ o₂ (.lit (.int τ_int)) Ω_r') :
    RvSim D Δ Γ Ω (.binOp (.arith «⊙_arith») o₁ o₂) (.lit (.int τ_int)) Ω_r' ∨
      EvalRvAbort D Δ Γ Ω (.binOp (.arith «⊙_arith») o₁ o₂) := by
  simpa only [RvSim, Env.toBCWithSymbolicIds_id, Value.toBCWithSymbolicIds_id] using
    rvBinOpArith_sim_of_namespace Function.injective_id hinv
      (by simpa only [Env.toBCWithSymbolicIds_id] using ho₁) ho₂

theorem rvBinOpCmp_sim_of_namespace {Δ : TyVarCtx} {Γ : LftCtx} {Ω : Env}
    {o₁ o₂ : BC.Operand} {«⊙_cmp» : BC.CmpOp}
    {τ_int : BC.IntTy} {Ω_r₁ Ω_r' : BC.Env}
    {ν : SymbolicId → SymbolicId} (hinj : Function.Injective ν)
    (hinv : Env.SimInvariant D Δ Γ [] Ω)
    (ho₁ : BC.EvalOp D Δ.toBC Γ (Ω.toBCWithSymbolicIds ν) o₁ (.lit (.int τ_int)) Ω_r₁)
    (ho₂ : BC.EvalOp D Δ.toBC Γ Ω_r₁ o₂ (.lit (.int τ_int)) Ω_r') :
    ∃ Ω' v, EvalRv D Δ Γ Ω (.binOp (.cmp «⊙_cmp») o₁ o₂) v Ω' ∧
      Env.SimInvariant D Δ Γ [v] Ω' ∧ Ω'.toBCWithSymbolicIds ν = Ω_r' ∧
      v.toBCWithSymbolicIds ν = .lit .bool := by
  obtain ⟨Ω₁, v₁, he₁, hinv₁, hΩ₁, hto₁⟩ :=
    operand_sim_of_namespace hinj ho₁ hinv
  have hraw₁ := Value.toBC_lit_of_toBCWithSymbolicIds hinj hto₁
  obtain ⟨q₁, lv₁, hv₁, hty₁⟩ :=
    hinv₁.head_lit_inv hraw₁
  subst hv₁
  obtain ⟨n, rfl⟩ := literal_int_of_type hty₁
  have hinv₁' := simInvariant_tail_lit hinv₁
  rw [← hΩ₁] at ho₂
  obtain ⟨Ω₂, v₂, he₂, hinv₂, hΩ₂, hto₂⟩ :=
    operand_sim_of_namespace hinj ho₂ hinv₁'
  have hraw₂ := Value.toBC_lit_of_toBCWithSymbolicIds hinj hto₂
  obtain ⟨q₂, lv₂, hv₂, hty₂⟩ :=
    hinv₂.head_lit_inv hraw₂
  subst hv₂
  obtain ⟨m, rfl⟩ := literal_int_of_type hty₂
  exact ⟨Ω₂, .lit none ⟨false, BC.Literal.cmp «⊙_cmp» τ_int n m⟩,
    EvalRv.binOpCmp rfl he₁ hraw₁ he₂ hraw₂ rfl,
    simInvariant_cons_opaque_lit _ (simInvariant_tail_lit hinv₂), hΩ₂,
    by simp [Value.toBCWithSymbolicIds, Value.toBC, Literal.toBC,
      BC.Literal.Val.ty, BC.Literal.cmp, BC.Ty.substSymbolicIds]⟩

theorem rvBinOpCmp_sim {Δ : TyVarCtx} {Γ : LftCtx} {Ω : Env}
    {o₁ o₂ : BC.Operand} {«⊙_cmp» : BC.CmpOp}
    {τ_int : BC.IntTy} {Ω_r₁ Ω_r' : BC.Env}
    (hinv : Env.SimInvariant D Δ Γ [] Ω)
    (ho₁ : BC.EvalOp D Δ.toBC Γ Ω.toBC o₁ (.lit (.int τ_int)) Ω_r₁)
    (ho₂ : BC.EvalOp D Δ.toBC Γ Ω_r₁ o₂ (.lit (.int τ_int)) Ω_r') :
    RvSim D Δ Γ Ω (.binOp (.cmp «⊙_cmp») o₁ o₂) (.lit .bool) Ω_r' := by
  simpa only [RvSim, Env.toBCWithSymbolicIds_id, Value.toBCWithSymbolicIds_id] using
    rvBinOpCmp_sim_of_namespace Function.injective_id hinv
      (by simpa only [Env.toBCWithSymbolicIds_id] using ho₁) ho₂

theorem rvBinOpBoolCmp_sim_of_namespace {Δ : TyVarCtx} {Γ : LftCtx} {Ω : Env}
    {o₁ o₂ : BC.Operand} {«⊙_cmp» : BC.CmpOp} {Ω_r₁ Ω_r' : BC.Env}
    {ν : SymbolicId → SymbolicId} (hinj : Function.Injective ν)
    (hinv : Env.SimInvariant D Δ Γ [] Ω)
    (ho₁ : BC.EvalOp D Δ.toBC Γ (Ω.toBCWithSymbolicIds ν) o₁ (.lit .bool) Ω_r₁)
    (ho₂ : BC.EvalOp D Δ.toBC Γ Ω_r₁ o₂ (.lit .bool) Ω_r') :
    ∃ Ω' v, EvalRv D Δ Γ Ω (.binOp (.cmp «⊙_cmp») o₁ o₂) v Ω' ∧
      Env.SimInvariant D Δ Γ [v] Ω' ∧ Ω'.toBCWithSymbolicIds ν = Ω_r' ∧
      v.toBCWithSymbolicIds ν = .lit .bool := by
  obtain ⟨Ω₁, v₁, he₁, hinv₁, hΩ₁, hto₁⟩ :=
    operand_sim_of_namespace hinj ho₁ hinv
  have hraw₁ := Value.toBC_lit_of_toBCWithSymbolicIds hinj hto₁
  obtain ⟨q₁, lv₁, hv₁, hty₁⟩ :=
    hinv₁.head_lit_inv hraw₁
  subst hv₁
  obtain ⟨n, rfl⟩ := literal_bool_of_type hty₁
  have hinv₁' := simInvariant_tail_lit hinv₁
  rw [← hΩ₁] at ho₂
  obtain ⟨Ω₂, v₂, he₂, hinv₂, hΩ₂, hto₂⟩ :=
    operand_sim_of_namespace hinj ho₂ hinv₁'
  have hraw₂ := Value.toBC_lit_of_toBCWithSymbolicIds hinj hto₂
  obtain ⟨q₂, lv₂, hv₂, hty₂⟩ :=
    hinv₂.head_lit_inv hraw₂
  subst hv₂
  obtain ⟨m, rfl⟩ := literal_bool_of_type hty₂
  exact ⟨Ω₂, .lit none ⟨false, BC.Literal.cmpBool «⊙_cmp» n m⟩,
    EvalRv.binOpBoolCmp rfl he₁ hraw₁ he₂ hraw₂ rfl,
    simInvariant_cons_opaque_lit _ (simInvariant_tail_lit hinv₂), hΩ₂,
    by simp [Value.toBCWithSymbolicIds, Value.toBC, Literal.toBC,
      BC.Literal.Val.ty, BC.Literal.cmpBool, BC.Ty.substSymbolicIds]⟩

theorem rvBinOpBoolCmp_sim {Δ : TyVarCtx} {Γ : LftCtx} {Ω : Env}
    {o₁ o₂ : BC.Operand} {«⊙_cmp» : BC.CmpOp} {Ω_r₁ Ω_r' : BC.Env}
    (hinv : Env.SimInvariant D Δ Γ [] Ω)
    (ho₁ : BC.EvalOp D Δ.toBC Γ Ω.toBC o₁ (.lit .bool) Ω_r₁)
    (ho₂ : BC.EvalOp D Δ.toBC Γ Ω_r₁ o₂ (.lit .bool) Ω_r') :
    RvSim D Δ Γ Ω (.binOp (.cmp «⊙_cmp») o₁ o₂) (.lit .bool) Ω_r' := by
  simpa only [RvSim, Env.toBCWithSymbolicIds_id, Value.toBCWithSymbolicIds_id] using
    rvBinOpBoolCmp_sim_of_namespace Function.injective_id hinv
      (by simpa only [Env.toBCWithSymbolicIds_id] using ho₁) ho₂

/-- The operand of a unary operation on literals: its concrete value is a
    literal of the operand type, consumed from the held list. -/
private theorem unary_lit_sim {Δ : TyVarCtx} {Γ : LftCtx} {Ω : Env} {o : BC.Operand}
    {ty : BC.Literal.Ty} {Ω_r' : BC.Env}
    {ν : SymbolicId → SymbolicId} (hinj : Function.Injective ν)
    (hinv : Env.SimInvariant D Δ Γ [] Ω)
    (ho : BC.EvalOp D Δ.toBC Γ (Ω.toBCWithSymbolicIds ν) o (.lit ty) Ω_r') :
    ∃ Ω' q lv, EvalOp D Δ Γ Ω o (.lit q lv) Ω' ∧
      (Value.lit q lv).toBC = .lit ty ∧ lv.toType = .lit ty ∧
      Env.SimInvariant D Δ Γ [] Ω' ∧ Ω'.toBCWithSymbolicIds ν = Ω_r' := by
  obtain ⟨Ω', v, he, hinv', hΩ, hto⟩ :=
    operand_sim_of_namespace hinj ho hinv
  have hraw := Value.toBC_lit_of_toBCWithSymbolicIds hinj hto
  obtain ⟨q, lv, hv, hty⟩ :=
    hinv'.head_lit_inv hraw
  subst hv
  exact ⟨Ω', q, lv, he, hraw, hty, simInvariant_tail_lit hinv', hΩ⟩

/-- The operands of a binary operation on literals, evaluated in sequence. -/
private theorem binary_lit_sim {Δ : TyVarCtx} {Γ : LftCtx} {Ω : Env}
    {o₁ o₂ : BC.Operand} {ty₁ ty₂ : BC.Literal.Ty} {Ω_r₁ Ω_r' : BC.Env}
    {ν : SymbolicId → SymbolicId} (hinj : Function.Injective ν)
    (hinv : Env.SimInvariant D Δ Γ [] Ω)
    (ho₁ : BC.EvalOp D Δ.toBC Γ (Ω.toBCWithSymbolicIds ν) o₁ (.lit ty₁) Ω_r₁)
    (ho₂ : BC.EvalOp D Δ.toBC Γ Ω_r₁ o₂ (.lit ty₂) Ω_r') :
    ∃ Ω₁ Ω₂ q₁ lv₁ q₂ lv₂, EvalOp D Δ Γ Ω o₁ (.lit q₁ lv₁) Ω₁ ∧
      (Value.lit q₁ lv₁).toBC = .lit ty₁ ∧ lv₁.toType = .lit ty₁ ∧
      EvalOp D Δ Γ Ω₁ o₂ (.lit q₂ lv₂) Ω₂ ∧
      (Value.lit q₂ lv₂).toBC = .lit ty₂ ∧ lv₂.toType = .lit ty₂ ∧
      Env.SimInvariant D Δ Γ [] Ω₂ ∧ Ω₂.toBCWithSymbolicIds ν = Ω_r' := by
  obtain ⟨Ω₁, q₁, lv₁, he₁, hraw₁, hty₁, hinv₁, hΩ₁⟩ := unary_lit_sim hinj hinv ho₁
  rw [← hΩ₁] at ho₂
  obtain ⟨Ω₂, q₂, lv₂, he₂, hraw₂, hty₂, hinv₂, hΩ₂⟩ := unary_lit_sim hinj hinv₁ ho₂
  exact ⟨Ω₁, Ω₂, q₁, lv₁, q₂, lv₂, he₁, hraw₁, hty₁, he₂, hraw₂, hty₂, hinv₂, hΩ₂⟩

/-- An opaque literal result is seen in BC as its literal type. -/
private theorem toBCWithSymbolicIds_opaque_lit (lv : BC.Literal.Val) (ν : SymbolicId → SymbolicId) :
    (Value.lit none ⟨false, lv⟩).toBCWithSymbolicIds ν = .lit lv.ty := by
  simp [Value.toBCWithSymbolicIds, Value.toBC, Literal.toBC, BC.Ty.substSymbolicIds]

private theorem bit_ty («⊙_bit» : BC.BitOp) (τ_int : BC.IntTy) (n m : BitVec τ_int.width) :
    (BC.Literal.bit «⊙_bit» τ_int n m).ty = .int τ_int := by
  cases «⊙_bit» with
  | and => rfl
  | or => rfl
  | xor => rfl

private theorem shift_ty («⊙_shift» : BC.ShiftOp) (τ_int : BC.IntTy) (n : BitVec τ_int.width)
    (τ'_int : BC.IntTy) (m : BitVec τ'_int.width) :
    (BC.Literal.shift «⊙_shift» τ_int n τ'_int m).ty = .int τ_int := by
  cases «⊙_shift» with
  | shl => rfl
  | shr => rfl

private theorem castBool_ty (τ_int : BC.IntTy) (b : Bool) :
    (BC.Literal.castBool τ_int b).ty = .int τ_int := by
  cases b with
  | false => rfl
  | true => rfl

theorem rvIntNot_sim_of_namespace {Δ : TyVarCtx} {Γ : LftCtx} {Ω : Env} {o : BC.Operand}
    {τ_int : BC.IntTy} {Ω_r' : BC.Env}
    {ν : SymbolicId → SymbolicId} (hinj : Function.Injective ν)
    (hinv : Env.SimInvariant D Δ Γ [] Ω)
    (ho : BC.EvalOp D Δ.toBC Γ (Ω.toBCWithSymbolicIds ν) o (.lit (.int τ_int)) Ω_r') :
    ∃ Ω' v, EvalRv D Δ Γ Ω (.unOp .not o) v Ω' ∧
      Env.SimInvariant D Δ Γ [v] Ω' ∧ Ω'.toBCWithSymbolicIds ν = Ω_r' ∧
      v.toBCWithSymbolicIds ν = .lit (.int τ_int) := by
  obtain ⟨Ω', q, lv, he, hraw, hty, hinv', hΩ⟩ := unary_lit_sim hinj hinv ho
  obtain ⟨n, rfl⟩ := literal_int_of_type hty
  exact ⟨Ω', .lit none ⟨false, BC.Literal.intNot τ_int n⟩, EvalRv.intNot rfl he hraw rfl,
    simInvariant_cons_opaque_lit _ hinv', hΩ, toBCWithSymbolicIds_opaque_lit _ ν⟩

theorem rvIntNeg_sim_of_namespace {Δ : TyVarCtx} {Γ : LftCtx} {Ω : Env} {o : BC.Operand}
    {τ_int : BC.IntTy} {Ω_r' : BC.Env}
    {ν : SymbolicId → SymbolicId} (hinj : Function.Injective ν)
    (hinv : Env.SimInvariant D Δ Γ [] Ω)
    (ho : BC.EvalOp D Δ.toBC Γ (Ω.toBCWithSymbolicIds ν) o (.lit (.int τ_int)) Ω_r')
    (hsigned : τ_int.signed) :
    ∃ Ω' v, EvalRv D Δ Γ Ω (.unOp .neg o) v Ω' ∧
      Env.SimInvariant D Δ Γ [v] Ω' ∧ Ω'.toBCWithSymbolicIds ν = Ω_r' ∧
      v.toBCWithSymbolicIds ν = .lit (.int τ_int) := by
  obtain ⟨Ω', q, lv, he, hraw, hty, hinv', hΩ⟩ := unary_lit_sim hinj hinv ho
  obtain ⟨n, rfl⟩ := literal_int_of_type hty
  exact ⟨Ω', .lit none ⟨false, BC.Literal.neg τ_int n⟩,
    EvalRv.intNeg rfl he hraw hsigned rfl,
    simInvariant_cons_opaque_lit _ hinv', hΩ, toBCWithSymbolicIds_opaque_lit _ ν⟩

theorem rvIntCast_sim_of_namespace {Δ : TyVarCtx} {Γ : LftCtx} {Ω : Env} {o : BC.Operand}
    {τ_int τ'_int : BC.IntTy} {Ω_r' : BC.Env}
    {ν : SymbolicId → SymbolicId} (hinj : Function.Injective ν)
    (hinv : Env.SimInvariant D Δ Γ [] Ω)
    (ho : BC.EvalOp D Δ.toBC Γ (Ω.toBCWithSymbolicIds ν) o (.lit (.int τ'_int)) Ω_r') :
    ∃ Ω' v, EvalRv D Δ Γ Ω (.cast o τ_int) v Ω' ∧
      Env.SimInvariant D Δ Γ [v] Ω' ∧ Ω'.toBCWithSymbolicIds ν = Ω_r' ∧
      v.toBCWithSymbolicIds ν = .lit (.int τ_int) := by
  obtain ⟨Ω', q, lv, he, hraw, hty, hinv', hΩ⟩ := unary_lit_sim hinj hinv ho
  obtain ⟨n, rfl⟩ := literal_int_of_type hty
  exact ⟨Ω', .lit none ⟨false, BC.Literal.cast τ_int τ'_int n⟩,
    EvalRv.intCast rfl he hraw rfl,
    simInvariant_cons_opaque_lit _ hinv', hΩ, toBCWithSymbolicIds_opaque_lit _ ν⟩

theorem rvBoolCast_sim_of_namespace {Δ : TyVarCtx} {Γ : LftCtx} {Ω : Env} {o : BC.Operand}
    {τ_int : BC.IntTy} {Ω_r' : BC.Env}
    {ν : SymbolicId → SymbolicId} (hinj : Function.Injective ν)
    (hinv : Env.SimInvariant D Δ Γ [] Ω)
    (ho : BC.EvalOp D Δ.toBC Γ (Ω.toBCWithSymbolicIds ν) o (.lit .bool) Ω_r') :
    ∃ Ω' v, EvalRv D Δ Γ Ω (.cast o τ_int) v Ω' ∧
      Env.SimInvariant D Δ Γ [v] Ω' ∧ Ω'.toBCWithSymbolicIds ν = Ω_r' ∧
      v.toBCWithSymbolicIds ν = .lit (.int τ_int) := by
  obtain ⟨Ω', q, lv, he, hraw, hty, hinv', hΩ⟩ := unary_lit_sim hinj hinv ho
  obtain ⟨b, rfl⟩ := literal_bool_of_type hty
  refine ⟨Ω', .lit none ⟨false, BC.Literal.castBool τ_int b⟩,
    EvalRv.boolCast rfl he hraw rfl,
    simInvariant_cons_opaque_lit _ hinv', hΩ, ?_⟩
  rw [toBCWithSymbolicIds_opaque_lit, castBool_ty]

theorem rvBinOpBit_sim_of_namespace {Δ : TyVarCtx} {Γ : LftCtx} {Ω : Env}
    {o₁ o₂ : BC.Operand} {«⊙_bit» : BC.BitOp}
    {τ_int : BC.IntTy} {Ω_r₁ Ω_r' : BC.Env}
    {ν : SymbolicId → SymbolicId} (hinj : Function.Injective ν)
    (hinv : Env.SimInvariant D Δ Γ [] Ω)
    (ho₁ : BC.EvalOp D Δ.toBC Γ (Ω.toBCWithSymbolicIds ν) o₁ (.lit (.int τ_int)) Ω_r₁)
    (ho₂ : BC.EvalOp D Δ.toBC Γ Ω_r₁ o₂ (.lit (.int τ_int)) Ω_r') :
    ∃ Ω' v, EvalRv D Δ Γ Ω (.binOp (.bit «⊙_bit») o₁ o₂) v Ω' ∧
      Env.SimInvariant D Δ Γ [v] Ω' ∧ Ω'.toBCWithSymbolicIds ν = Ω_r' ∧
      v.toBCWithSymbolicIds ν = .lit (.int τ_int) := by
  obtain ⟨Ω₁, Ω₂, q₁, lv₁, q₂, lv₂, he₁, hraw₁, hty₁, he₂, hraw₂, hty₂, hinv₂, hΩ₂⟩ :=
    binary_lit_sim hinj hinv ho₁ ho₂
  obtain ⟨n, rfl⟩ := literal_int_of_type hty₁
  obtain ⟨m, rfl⟩ := literal_int_of_type hty₂
  refine ⟨Ω₂, .lit none ⟨false, BC.Literal.bit «⊙_bit» τ_int n m⟩,
    EvalRv.binOpBit rfl he₁ hraw₁ he₂ hraw₂ rfl,
    simInvariant_cons_opaque_lit _ hinv₂, hΩ₂, ?_⟩
  rw [toBCWithSymbolicIds_opaque_lit, bit_ty]

theorem rvBinOpBoolBit_sim_of_namespace {Δ : TyVarCtx} {Γ : LftCtx} {Ω : Env}
    {o₁ o₂ : BC.Operand} {«⊙_bit» : BC.BitOp} {Ω_r₁ Ω_r' : BC.Env}
    {ν : SymbolicId → SymbolicId} (hinj : Function.Injective ν)
    (hinv : Env.SimInvariant D Δ Γ [] Ω)
    (ho₁ : BC.EvalOp D Δ.toBC Γ (Ω.toBCWithSymbolicIds ν) o₁ (.lit .bool) Ω_r₁)
    (ho₂ : BC.EvalOp D Δ.toBC Γ Ω_r₁ o₂ (.lit .bool) Ω_r') :
    ∃ Ω' v, EvalRv D Δ Γ Ω (.binOp (.bit «⊙_bit») o₁ o₂) v Ω' ∧
      Env.SimInvariant D Δ Γ [v] Ω' ∧ Ω'.toBCWithSymbolicIds ν = Ω_r' ∧
      v.toBCWithSymbolicIds ν = .lit .bool := by
  obtain ⟨Ω₁, Ω₂, q₁, lv₁, q₂, lv₂, he₁, hraw₁, hty₁, he₂, hraw₂, hty₂, hinv₂, hΩ₂⟩ :=
    binary_lit_sim hinj hinv ho₁ ho₂
  obtain ⟨b, rfl⟩ := literal_bool_of_type hty₁
  obtain ⟨b', rfl⟩ := literal_bool_of_type hty₂
  exact ⟨Ω₂, .lit none ⟨false, BC.Literal.bitBool «⊙_bit» b b'⟩,
    EvalRv.binOpBoolBit rfl he₁ hraw₁ he₂ hraw₂ rfl,
    simInvariant_cons_opaque_lit _ hinv₂, hΩ₂, toBCWithSymbolicIds_opaque_lit _ ν⟩

theorem rvBinOpShift_sim_of_namespace {Δ : TyVarCtx} {Γ : LftCtx} {Ω : Env}
    {o₁ o₂ : BC.Operand} {«⊙_shift» : BC.ShiftOp}
    {τ_int τ'_int : BC.IntTy} {Ω_r₁ Ω_r' : BC.Env}
    {ν : SymbolicId → SymbolicId} (hinj : Function.Injective ν)
    (hinv : Env.SimInvariant D Δ Γ [] Ω)
    (ho₁ : BC.EvalOp D Δ.toBC Γ (Ω.toBCWithSymbolicIds ν) o₁ (.lit (.int τ_int)) Ω_r₁)
    (ho₂ : BC.EvalOp D Δ.toBC Γ Ω_r₁ o₂ (.lit (.int τ'_int)) Ω_r') :
    ∃ Ω' v, EvalRv D Δ Γ Ω (.binOp (.shift «⊙_shift») o₁ o₂) v Ω' ∧
      Env.SimInvariant D Δ Γ [v] Ω' ∧ Ω'.toBCWithSymbolicIds ν = Ω_r' ∧
      v.toBCWithSymbolicIds ν = .lit (.int τ_int) := by
  obtain ⟨Ω₁, Ω₂, q₁, lv₁, q₂, lv₂, he₁, hraw₁, hty₁, he₂, hraw₂, hty₂, hinv₂, hΩ₂⟩ :=
    binary_lit_sim hinj hinv ho₁ ho₂
  obtain ⟨n, rfl⟩ := literal_int_of_type hty₁
  obtain ⟨m, rfl⟩ := literal_int_of_type hty₂
  refine ⟨Ω₂, .lit none ⟨false, BC.Literal.shift «⊙_shift» τ_int n τ'_int m⟩,
    EvalRv.binOpShift rfl he₁ hraw₁ he₂ hraw₂ rfl,
    simInvariant_cons_opaque_lit _ hinv₂, hΩ₂, ?_⟩
  rw [toBCWithSymbolicIds_opaque_lit, shift_ty]

theorem rvNew_sim_of_namespace {Δ : TyVarCtx} {Γ : LftCtx} {Ω : Env} {o : BC.Operand}
    {τ : BC.Ty} {Ω_r' : BC.Env}
    {ν : SymbolicId → SymbolicId} (hinj : Function.Injective ν)
    (hinv : Env.SimInvariant D Δ Γ [] Ω)
    (ho : BC.EvalOp D Δ.toBC Γ (Ω.toBCWithSymbolicIds ν) o τ Ω_r') :
    ∃ Ω' v, EvalRv D Δ Γ Ω (.new o) v Ω' ∧
      Env.SimInvariant D Δ Γ [v] Ω' ∧ Ω'.toBCWithSymbolicIds ν = Ω_r' ∧
      v.toBCWithSymbolicIds ν = .box τ ∧ Env.HeldPinned Γ [v] Ω' ∧ Env.HeldPinned2 Γ [v] Ω' := by
  obtain ⟨Ω', v, he, hinv', hΩ, hto, hp, hp2⟩ :=
    operand_sim_held_pinned2_of_namespace hinj ho hinv rfl (fun _ h => by cases h)
      (fun _ h => by cases h)
  have hheld2 : Env.HeldPinned2 Γ [Value.box v] Ω' := by
    intro u hu
    simp only [List.mem_singleton] at hu
    subst hu
    refine Value.Pinned2In.of_children (fun _ _ _ _ _ _ h => by cases h) fun e c hc => ?_
    cases e with
    | loan | bot | var | cycle | field | ifThenElse => simp [Value.childAt] at hc
    | deref => ?_
    simp [Value.childAt] at hc
    subst hc
    exact Value.Pinned2In.congr (hp2 _ (List.mem_singleton_self _))
      (fun a => by simp [Env.consAnonList, Env.hidden_consAnon, Value.hidden])
      (fun q => by simp [Env.consAnonList, Env.anchors_consAnon, Value.anchorList, Value.folds])
  have hheld : Env.HeldPinned Γ [Value.box v] Ω' := by
    have hH : (Env.consAnonList [Value.box v] Ω').hidden = (Env.consAnonList [v] Ω').hidden := by
      change (Env.consAnon (.box v) Ω').hidden = (Env.consAnon v Ω').hidden
      rw [Env.hidden_consAnon, Env.hidden_consAnon]
      simp only [Value.hidden]
    have hP : Env.prot Γ (Env.consAnonList [Value.box v] Ω') =
        Env.prot Γ (Env.consAnonList [v] Ω') :=
      Env.prot_congr rfl hH (by
        simp only [Env.anchors_consAnonList, List.flatMap_cons, List.flatMap_nil, Value.anchorList,
          Value.folds])
    intro u hu a ha hm
    simp only [List.mem_singleton] at hu
    subst hu
    rw [hP]
    exact hp v (List.mem_singleton_self _) a (by simpa only [Value.initLfts] using ha) (hH ▸ hm)
  have hvf : Env.VarPayloadsFrozen Γ (Env.consAnonList [Value.box v] Ω') :=
    hinv'.varFrozen.of_payloads_eq (by simp [Call.varPayloads])
  have hp2V := hinv'.hiddenPinned2
  have haaV := hinv'.anchorsAcyclic
  have hf2V := hinv'.fks2
  have hkV : Env.SimKitB D Δ Γ (Env.consAnon v Ω') := hinv'.kitB
  have hhhV := hinv'.hiddenWfHeld
  have hkhV := hinv'.kitH
  /- round m248B: `outer_unexposed` across the box of the held value (anchor pairs kept) -/
  have houT : Env.MembersUnexposed_m210C D Γ (Env.consAnonList [Value.box v] Ω') :=
    hinv'.outerUnexposed.heldSwap_m248B
      (fun p => by simp [Env.consAnonList, Env.anchors_consAnon, Value.anchorList, Value.folds])
  /- round m354A: `outer_nf_syn` likewise (hidden lifetimes and anchor pairs kept) -/
  have hnfT : Env.OuterNFSyn_m349I Γ (Env.consAnonList [Value.box v] Ω') :=
    hinv'.outerNFSyn.heldSwap_m354A
      (fun a => by simp [Env.consAnonList, Env.hidden_consAnon, Value.hidden])
      (fun p => by simp [Env.consAnonList, Env.anchors_consAnon, Value.anchorList, Value.folds])
  have hmbT : Env.OuterMbSyn_m353I Γ (Env.consAnonList [Value.box v] Ω') :=
    hinv'.outerMbSyn.heldSwap_m367B
      (fun a => by simp [Env.consAnonList, Env.hidden_consAnon, Value.hidden])
      (fun p => by simp [Env.consAnonList, Env.anchors_consAnon, Value.anchorList, Value.folds])
  /- The stored landing clauses (round m98I): the pack of the held value keeps the frames below
     the current one. -/
  have hoT := hinv'.outerHeld_m98I [Value.box v]
    (fun a => by simp [Env.consAnonList, Env.hidden_consAnon, Value.hidden])
    (fun p hp => by
      simpa [Env.consAnonList, Env.anchors_consAnon, Value.anchorList, Value.folds] using hp)
  have hksT : Env.SimKitKS D Δ Γ [Value.box v] Ω' := Env.SimKitKS.heldOnly_kst hinv'
    (fun a => by simp [Env.consAnonList, Env.hidden_consAnon, Value.hidden])
    (fun p => by simp [Env.consAnonList, Env.anchors_consAnon, Value.anchorList, Value.folds])
  /- F‴ₕ (round m208A): the box wraps the held head (`Env.fksCorr_wrapHead_m208A`). -/
  have hfvaT : Env.FksViewHidUnprot_m112D D Δ Γ (Env.consAnonList [Value.box v] Ω') :=
    hinv'.fksViewHidUnprot.of_corr_m208A hinv'.hiddenPinned hinv'.hiddenWf
      (fun a => by simp [Env.consAnonList, Env.hidden_consAnon, Value.hidden])
      (fun p => by simp [Env.consAnonList, Env.anchors_consAnon, Value.anchorList, Value.folds])
      (Env.fksCorr_wrapHead_m208A (X := Ω') (u := .box v) (v := v) (e₀ := .deref)
        ⟨fun e c => by cases e with | deref | loan | bot | var | cycle | field | ifThenElse => simp [Value.childAt, eq_comm],
          rfl⟩ (fun _ _ _ _ _ _ h => by cases h)
        (Env.chain_congr_perm (fun a => by simp [Env.hidden_consAnon, Value.hidden])
          (fun p => by simp [Env.anchors_consAnon, Value.anchorList, Value.folds]))).toCorr
  /- round m418B: `rb_hidden_eq` (the box wraps the held head) -/
  have hrbT : Env.RbHiddenEq (Env.consAnonList [Value.box v] Ω') := by
    refine Env.RbHiddenEq.pack_m418B (vs := [v]) (held := []) (by simpa using hinv'.rbHiddenEq)
      (fun _ _ _ _ _ _ _ _ _ _ he => by cases he) (fun e c he => ?_)
      fun a ha => by simpa [Env.consAnonList, Env.hidden_consAnon, Value.hidden] using ha
    cases e with
    | deref =>
        simp only [Value.childAt, Option.some.injEq] at he
        subst he
        exact List.mem_singleton_self _
    | var | loan | cycle | bot | field | ifThenElse => simp [Value.childAt] at he
  have hupV := hinv'.upWf
  have hpin2VV := hinv'.curHiddenPinned2V
  have hhpin2VV := hinv'.heldHiddenPinned2V
  obtain ⟨⟨hwf, hanon, hfrozen, hanch⟩, hclosed', -, hhw, hpinV, hlinksV, hfksV, horcV, hacV⟩ := hinv'
  replace hfrozen := hfrozen.stored
  replace hanch := hanch.stored
  have hwfResult := wf_consAnon_box hwf
  have hp2T := Env.HiddenPinned2W.consAnonList_swap (A := [v]) (B := [.box v]) hp2V
    (fun a => by simp [Env.consAnonList, Env.hidden_consAnon, Value.hidden])
    (fun p => by simp [Env.consAnonList, Env.anchors_consAnon, Value.anchorList, Value.folds])
  have hkT : Env.SimKitB D Δ Γ (Env.consAnonList [Value.box v] Ω') :=
    hkV.wrapTop (e₀ := .deref) ⟨fun e c => by cases e with | deref | loan | bot | var | cycle | field | ifThenElse => simp [Value.childAt, eq_comm],
        rfl⟩ (fun _ _ _ _ _ _ _ h => by cases h) (fun _ _ _ _ _ _ _ _ h => by cases h)
      (fun a => by simp [Env.hidden_consAnon, Value.hidden])
      (fun p => by simp [Env.anchors_consAnon, Value.anchorList, Value.folds])
  have hhw' : Env.HiddenWf Γ (Env.consAnon (.box v) Ω') :=
    Env.HiddenWf.consAnon_congr hhw (by simp only [Value.hidden]) id
  obtain ⟨hpin', hlinks', hfks'⟩ := Env.selfrefFields_consAnon_box ⟨hpinV, hlinksV, hfksV⟩
  refine ⟨Ω', .box v, EvalRv.new rfl he rfl,
    Env.SimInvariant.PreFlip.toSimBO_m90I (hvf := hvf) (hk := hkT) (hks := hksT)
      (hlo := hoT.1) (hplo := hoT.2) (hfva := hfvaT) (hou := houT) (hnf := hnfT) (hrb := hrbT) (hmb := hmbT)
      (hpin2V := hpin2VV.consAnonList_swap (A := [v]) (B := [.box v])
        (fun a => by simp [Env.consAnonList, Env.hidden_consAnon, Value.hidden])
        (fun p => by simp [Env.consAnonList, Env.anchors_consAnon, Value.anchorList, Value.folds]))
      (hhpin2V := fun u hu => by
        rw [List.mem_singleton.mp hu]
        refine Value.Pinned2VIn.of_children (fun _ _ _ _ _ _ h => by cases h) fun e c hc => ?_
        cases e with
        | deref =>
            simp only [Value.childAt, Option.some.injEq] at hc
            subst hc
            exact Value.Pinned2VIn.congr (hhpin2VV v (List.mem_singleton_self _))
              (fun a => by simp [Env.consAnonList, Env.hidden_consAnon, Value.hidden])
              (fun p => by simp [Env.consAnonList, Env.anchors_consAnon, Value.anchorList, Value.folds])
        | var | loan | cycle | bot | field | ifThenElse => simp [Value.childAt] at hc)
      (hkh := hkhV.wrapHead_cE2 hkT
        (fun a => by simp [Env.consAnonList, Env.hidden_consAnon, Value.hidden])
        (fun p => by simp [Env.consAnonList, Env.anchors_consAnon, Value.anchorList, Value.folds]))
      (hhh := hhhV.of_hidden
        (fun a ha => by simpa [Env.consAnonList, Env.hidden_consAnon, Value.hidden] using ha)
        (fun u hu a ha => ⟨v, List.mem_singleton_self _, by
          simp only [List.mem_singleton] at hu
          subst hu
          simpa only [Value.toBC, BC.Ty.lifetimes] using ha⟩)) ⟨⟨by simpa [Env.consAnonList] using hwfResult, fun hm hb => by
        rw [show Env.consAnonList [Value.box v] Ω' = Env.consAnon (.box v) Ω' from rfl,
          (Env.hctx_eq_of_folds_mem (Ω₁ := Env.consAnon (.box v) Ω')
            (Ω₂ := Env.consAnon v Ω') fun f => by simp [Env.folds_consAnon, Value.folds])]
        exact hanon hm hb,
      (hfrozen.consAnonList (held' := [.box v]) (fun _ hp => hp)).toOuterFrozen
        (Env.hctx_frozen_le_of_eq (Env.hctx_consAnon_congr Γ (by simp [Value.folds]))), (hanch.consAnonList (held' := [.box v]) (fun _ hp => hp)).toStored
        (Env.hctx_frozen_le_of_eq (Env.hctx_consAnon_congr Γ (by simp [Value.folds])))⟩,
      ?_, EvalRv.borrowDepAcyclic hinv.borrowDepAcyclic (.new rfl he rfl)
        hwfResult.toWellFormed, by simpa [Env.consAnonList] using hhw', hpin', hlinks', hfks',
      horcV.consAnonList (held' := [.box v]) (fun _ hp => hp)
        (fun a => by simp [Env.consAnonList, Env.hidden_consAnon, Value.hidden])
        (id (Env.hctx_eq_of_folds_mem (Ω₁ := Env.consAnon (.box v) Ω')
            (Ω₂ := Env.consAnon v Ω') fun f => by simp [Env.folds_consAnon, Value.folds])),
      Env.AnchorsContained.consAnon_stack (vals := [v])
        (show Env.AnchorsContained Γ (Env.consAnonList [v].reverse Ω') from hacV)
        (fun a => by simp [Env.consAnonList, Env.hidden_consAnon, Value.hidden])
        (fun p ⟨u, hu, hpu⟩ => by
          rw [List.mem_singleton.mp hu] at hpu
          simpa [Value.anchorList, Value.folds] using hpu)
        (fun _ h => h.1),
      hp2T,
      haaV.of_subset fun p hp => by
        simpa [Env.consAnonList, Env.anchors_consAnon, Value.anchorList, Value.folds] using hp,
      Env.FrozenKillSteps2W.ofReal hf2V.consAnon_box,
      hupV.congr (by simp)
        (fun a ha => by simpa [Env.consAnonList, Env.hidden_consAnon, Value.hidden] using ha)
        (fun p hp => by
          simpa [Env.consAnonList, Env.anchors_consAnon, Value.anchorList, Value.folds] using hp)
        (fun x w hb _ hβ => by
          simp only [Env.consAnonList, Env.bindings_consAnon, List.mem_cons] at hb
          rcases hb with hne | hb
          · cases hne
          · exact ⟨x, w, by simp only [Env.consAnonList, Env.bindings_consAnon, List.mem_cons]; exact .inr hb, hβ⟩)⟩,
    hΩ, (by simpa only [Value.toBCWithSymbolicIds, Value.toBC, BC.Ty.substSymbolicIds] using
      congrArg BC.Ty.box hto), hheld, hheld2⟩
  exact Env.ClosedCycles.consAnon (w := Value.box v)
    hclosed'.tail_consAnonList
    (Value.ClosedCycles.box hclosed'.head_consAnon)

theorem rvNew_sim {Δ : TyVarCtx} {Γ : LftCtx} {Ω : Env} {o : BC.Operand}
    {τ : BC.Ty} {Ω_r' : BC.Env}
    (hinv : Env.SimInvariant D Δ Γ [] Ω)
    (ho : BC.EvalOp D Δ.toBC Γ Ω.toBC o τ Ω_r') :
    RvSim D Δ Γ Ω (.new o) (.box τ) Ω_r' := by
  obtain ⟨Ω', v, he, hi, hb, ht, -⟩ := rvNew_sim_of_namespace Function.injective_id hinv
    (by simpa only [Env.toBCWithSymbolicIds_id] using ho)
  exact ⟨Ω', v, he, hi, by simpa only [Env.toBCWithSymbolicIds_id] using hb,
    by simpa only [Value.toBCWithSymbolicIds_id] using ht⟩

/-- Pull mutable access back to the original runtime; forward determinism
recovers the original namespace image without renaming runtime payloads. -/
theorem access_toBC_mut_supported_of_namespace {Δ : TyVarCtx} {Γ : LftCtx}
    {Ω : Env} {p : BC.Place} {ν : SymbolicId → SymbolicId}
    {τ : BC.Ty} {i_r : Nat} {Pi : BC.PathElems}
    (hinj : Function.Injective ν)
    (hwf : Env.WellFormedAndLive D Δ Γ Ω) (hhw : Env.HiddenWf Γ Ω) (hclosed : Env.ClosedCycles Ω)
    (hbc : BC.Env.PlaceProj Γ (Ω.toBCWithSymbolicIds ν) p .mut τ ⟨i_r, Pi⟩) :
    ∃ v i_l, Place Γ Ω p .mut v ⟨i_l, BC.PathElems.toLLBCA Pi⟩ ∧
      v.toBCWithSymbolicIds ν = τ ∧ Value.AllValidLifetimes (Env.hctx Γ Ω) v ∧
      Env.UnfoldedPath Ω ⟨i_l, BC.PathElems.toLLBCA Pi⟩ ∧
      Env.MutablePath Ω ⟨i_l, BC.PathElems.toLLBCA Pi⟩ v := by
  classical
  obtain ⟨ρ, hρ⟩ := hinj.hasLeftInverse
  have hid : ρ ∘ ν = id := funext hρ
  have hacc : BC.Env.PlaceProj Γ Ω.toBC p .mut (τ.substSymbolicIds ρ) ⟨i_r, Pi⟩ := by
    simpa only [Env.toBCWithSymbolicIds, BC.Env.substSymbolicIds_comp, hid,
      BC.Env.substSymbolicIds_id] using hbc.substSymbolicIds ρ
  have hback : (τ.substSymbolicIds ρ).substSymbolicIds ν = τ :=
    BC.Env.PlaceProj.det (hacc.substSymbolicIds ν) hbc
  obtain ⟨v, i_l, hp, ht, hl, hu, hm⟩ :=
    access_toBC_mut_supported hwf hhw hclosed hacc
  exact ⟨v, i_l, hp, (congrArg (BC.Ty.substSymbolicIds ν) ht).trans hback,
    Value.AllValidLifetimes.hctx_iff.mpr hl, hu, hm⟩

/-- Namespace-aware write transport on the actual runtime path. The inserted
value must realize the checker replacement; no support of arbitrary metadata
is inferred from compatibility. -/
theorem envWrite_toBC_of_namespace {Γ : LftCtx}
    {Ω Ω_l' : Env} {Ω_r' : BC.Env} {p : BC.Place}
    {i_l i_r : Nat} {Pi : BC.PathElems} {v nv : Value}
    {τ nt : BC.Ty} {ν : SymbolicId → SymbolicId}
    (hinj : Function.Injective ν)
    (hpl : Place Γ Ω p .mut v ⟨i_l, BC.PathElems.toLLBCA Pi⟩)
    (hacc : BC.Env.PlaceProj Γ (Ω.toBCWithSymbolicIds ν) p .mut τ ⟨i_r, Pi⟩)
    (hwl : EnvWrite Ω ⟨i_l, BC.PathElems.toLLBCA Pi⟩ nv Ω_l')
    (hwr : BC.Env.Write (Ω.toBCWithSymbolicIds ν) ⟨i_r, Pi⟩ nt Ω_r')
    (hto_new : nv.toBCWithSymbolicIds ν = nt)
    (hclosed : Env.ClosedCycles Ω)
    (hmut : Env.MutablePath Ω ⟨i_l, BC.PathElems.toLLBCA Pi⟩ v)
    (hu : Env.UnfoldedPath Ω ⟨i_l, BC.PathElems.toLLBCA Pi⟩) :
    Ω_l'.toBCWithSymbolicIds ν = Ω_r' := by
  classical
  obtain ⟨ρ, hρ⟩ := hinj.hasLeftInverse
  have hid : ρ ∘ ν = id := funext hρ
  have hacc₀ : BC.Env.PlaceProj Γ Ω.toBC p .mut (τ.substSymbolicIds ρ) ⟨i_r, Pi⟩ := by
    simpa only [Env.toBCWithSymbolicIds, BC.Env.substSymbolicIds_comp, hid,
      BC.Env.substSymbolicIds_id] using hacc.substSymbolicIds ρ
  have hwr₀ : BC.Env.Write Ω.toBC ⟨i_r, Pi⟩ (nt.substSymbolicIds ρ)
      (Ω_r'.substSymbolicIds ρ) := by
    simpa only [Env.toBCWithSymbolicIds, BC.Env.substSymbolicIds_comp, hid,
      BC.Env.substSymbolicIds_id] using hwr.substSymbolicIds ρ
  have ht₀ : nv.toBC = nt.substSymbolicIds ρ := by
    simpa only [Value.toBCWithSymbolicIds, BC.Ty.substSymbolicIds_comp, hid,
      BC.Ty.substSymbolicIds_id] using congrArg (BC.Ty.substSymbolicIds ρ) hto_new
  have hb₀ := envWrite_toBC hpl hacc₀ hwl hwr₀ ht₀ hclosed hmut hu
  have htarget : (nt.substSymbolicIds ρ).substSymbolicIds ν = nt :=
    (congrArg (BC.Ty.substSymbolicIds ν) ht₀).symm.trans hto_new
  have hforward : BC.Env.Write (Ω.toBCWithSymbolicIds ν) ⟨i_r, Pi⟩ nt
      ((Ω_r'.substSymbolicIds ρ).substSymbolicIds ν) := by
    simpa only [Env.toBCWithSymbolicIds, htarget] using hwr₀.substSymbolicIds ν
  exact (congrArg (BC.Env.substSymbolicIds ν) hb₀).trans
    (BC.Env.Write.det hforward hwr)

theorem access_toBC_wellFormed {Δ : TyVarCtx} {Γ : LftCtx} {Ω : Env}
    {p : BC.Place} {k : BC.Capa} {τ : BC.Ty} {π : BC.Path}
    (hw : Env.WellFormedAndLive D Δ Γ Ω)
    (ha : BC.Env.PlaceProj Γ Ω.toBC p k τ π) :
    τ.WellFormedL D Δ.toBC := by
  cases ha with
  | base hf hl ha hp =>
      obtain ⟨i, v, hfind, hlook, hto⟩ := Ω.toBC_resolve hf hl
      obtain ⟨b, hb, he⟩ := Option.map_eq_some_iff.mp hlook
      have hv := hw.bindingsWf b (List.mem_of_getElem? hb)
      rw [he] at hv
      exact ha.wellFormed (hto ▸ hv.toBC)

/-- The type accessed in the BC image of a well-formed environment is closed. -/
theorem access_toBC_closed {Δ : TyVarCtx} {Γ : LftCtx} {Ω : Env}
    {p : BC.Place} {k : BC.Capa} {τ : BC.Ty} {π : BC.Path}
    (hw : Env.WellFormedAndLive D Δ Γ Ω)
    (ha : BC.Env.PlaceProj Γ Ω.toBC p k τ π) : τ.Closed := by
  cases ha with
  | base hf hl ha hp =>
      obtain ⟨i, v, hfind, hlook, hto⟩ := Ω.toBC_resolve hf hl
      obtain ⟨b, hb, he⟩ := Option.map_eq_some_iff.mp hlook
      have hv := hw.bindingsWf b (List.mem_of_getElem? hb)
      rw [he] at hv
      exact ha.closed (hto ▸ hv.toBC_closed)

theorem access_toBCWithSymbolicIds_wellFormed {Δ : TyVarCtx} {Γ : LftCtx} {Ω : Env}
    {p : BC.Place} {k : BC.Capa} {τ : BC.Ty} {π : BC.Path}
    (η : Equiv.Perm SymbolicId)
    (hw : Env.WellFormedAndLive D Δ Γ Ω)
    (ha : BC.Env.PlaceProj Γ (Ω.toBCWithSymbolicIds η) p k τ π) :
    τ.WellFormedL D Δ.toBC := by
  have ha₀ : BC.Env.PlaceProj Γ Ω.toBC p k (τ.substSymbolicIds η.symm) π := by
    simpa only [toBCWithSymbolicIds_perm_pullback] using ha.substSymbolicIds η.symm
  have ht := (access_toBC_wellFormed hw ha₀).substSymbolicIds
    (BC.Ty.ClosedIn.toLCv (access_toBC_closed hw ha₀)) η
  simpa only [substSymbolicIds_perm_symm] using ht

/-- The type accessed in the namespace-renamed image of a well-formed
    environment is closed. -/
theorem access_toBCWithSymbolicIds_closed {Δ : TyVarCtx} {Γ : LftCtx} {Ω : Env}
    {p : BC.Place} {k : BC.Capa} {τ : BC.Ty} {π : BC.Path}
    (η : Equiv.Perm SymbolicId)
    (hw : Env.WellFormedAndLive D Δ Γ Ω)
    (ha : BC.Env.PlaceProj Γ (Ω.toBCWithSymbolicIds η) p k τ π) : τ.Closed := by
  have ha₀ : BC.Env.PlaceProj Γ Ω.toBC p k (τ.substSymbolicIds η.symm) π := by
    simpa only [toBCWithSymbolicIds_perm_pullback] using ha.substSymbolicIds η.symm
  have ht := BC.Ty.ClosedIn.substSymbolicIds η (access_toBC_closed hw ha₀)
  rw [substSymbolicIds_perm_symm] at ht
  exact ht

/-- The type accessed in the namespace-renamed image of an environment whose
    lifetimes are valid has valid lifetimes. -/
theorem access_toBCWithSymbolicIds_valid {Δ : TyVarCtx} {Γ : LftCtx} {Ω : Env}
    {p : BC.Place} {k : BC.Capa} {τ : BC.Ty} {π : BC.Path}
    (η : Equiv.Perm SymbolicId)
    (hw : Env.WellFormedAndLive D Δ Γ Ω) (hhw : Env.HiddenWf Γ Ω)
    (ha : BC.Env.PlaceProj Γ (Ω.toBCWithSymbolicIds η) p k τ π) :
    τ.ValidLifetimes Γ := by
  have ha₀ : BC.Env.PlaceProj Γ Ω.toBC p k (τ.substSymbolicIds η.symm) π := by
    simpa only [toBCWithSymbolicIds_perm_pullback] using ha.substSymbolicIds η.symm
  exact (allValidLifetimes_substSymbolicIds η.symm Γ τ).mp (access_toBC_allLive hw hhw ha₀)

end BorrowCheck.LLBCA

end
