module

public import BorrowCheck.LLBCA.Proofs.Sim.Environment.SimKitOuterWrap
public import BorrowCheck.LLBCA.Proofs.Sim.Environment.VarFrozen
public import BorrowCheck.LLBCA.Proofs.Sim.Environment.KillStepTransports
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
  case var | tuple | mutLoanVisible | mutBorrow | adt | cons | deadMutBorrow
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
  have hp2 := h.hiddenPinned2
  have haa := h.anchorsAcyclic
  have hf2 := h.fks2
  have hkS : Env.SimKitB D Δ Γ (Env.consAnon (.lit q lv) Ω) := h.kitB
  -- route (K): pop the literal (no mutable borrow, no hidden lifetime)
  have hkH : Env.SimKitH D Δ Γ [] Ω := h.kitH.popPlain rfl
  have hksT : Env.SimKitKS D Δ Γ [] Ω := Env.SimKitKS.popPlain_kst h rfl
  have hplT : Env.SimKitPL D Γ [] Ω := Env.SimKitPL.popPlain h rfl
  obtain ⟨⟨hwf, hanon, hfrozen⟩, hclosed, hacyc, hhw, hpin, hlinks, hfks, horc, hac⟩ := h
  replace hfrozen := hfrozen.stored
  obtain ⟨hpin', hlinks', hfks'⟩ := Env.selfrefFields_tail_lit ⟨hpin, hlinks, hfks⟩
  have hp2T := Env.HiddenPinned2W.consAnonList_swap (A := [.lit q lv]) (B := []) hp2
      (fun a => by simp [Env.consAnonList, Env.hidden_consAnon, Value.hidden])
      (fun p => by simp [Env.consAnonList, Env.anchors_consAnon, Value.anchorList, Value.folds])
  have hkT : Env.SimKitB D Δ Γ (Env.consAnonList [] Ω) :=
    hkS.of_consAnon_plain rfl
  refine Env.SimInvariant.PreFlip.toSimB ?_ hvf hkT hkH (hks := hksT) (hpl := hplT)
    (hhl := .nil D Ω)
  refine ⟨⟨?_, fun hm hb => by
      have h := hanon hm hb
      rwa [show Env.consAnonList [Value.lit q lv] Ω = Env.consAnon (.lit q lv) Ω from rfl,
        Env.hctx_consAnon_of_hidden_nil (by simp [Value.hidden])] at h, ?_⟩, ?_,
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
        (by simp [Value.hidden]) hf2)⟩
  · simpa [Env.consAnonList] using
      wf_tail_loanFree hwf (by simp [Value.loans]) (by simp [Value.hidden])
  · exact (hfrozen.consAnonList (held' := []) (Ω' := Ω) (fun _ hp => hp)).toOuterFrozen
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
  have hksT : Env.SimKitKS D Δ Γ [Value.box v] Ω' := Env.SimKitKS.heldOnly_kst hinv'
    (fun a => by simp [Env.consAnonList, Env.hidden_consAnon, Value.hidden])
    (fun p => by simp [Env.consAnonList, Env.anchors_consAnon, Value.anchorList, Value.folds])
  have hhlT : Env.HeldLoansLanded D [Value.box v] Ω' :=
    Env.HeldLoansLanded.pack (vs := [v]) (held := []) hinv'.heldLoansLanded
      (fun a => by simp [Env.consAnonList, Env.hidden_consAnon, Value.hidden])
      (fun p hp => by
        simpa [Env.consAnonList, Env.anchors_consAnon, Value.anchorList, Value.folds] using hp)
      Value.box_packStep.1 Value.box_packStep.2
  have hplT : Env.SimKitPL D Γ [Value.box v] Ω' :=
    Env.SimKitPL.pack (vs := [v]) (held := []) hinv'.kitPL
      (fun a => by simp [Env.consAnonList, Env.hidden_consAnon, Value.hidden])
      (fun p => by simp [Env.consAnonList, Env.anchors_consAnon, Value.anchorList, Value.folds])
      Value.box_packStep.1 (fun _ _ _ _ _ _ h => by cases h)
  obtain ⟨⟨hwf, hanon, hfrozen⟩, hclosed', -, hhw, hpinV, hlinksV, hfksV, horcV, hacV⟩ := hinv'
  replace hfrozen := hfrozen.stored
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
    Env.SimInvariant.PreFlip.toSimB (hvf := hvf) (hk := hkT) (hks := hksT)
      (hhl := hhlT) (hpl := hplT) (hkh := hkhV.wrapHead_cE2 hkT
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
      Env.FrozenKillSteps2W.ofReal hf2V.consAnon_box⟩,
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

/-- The BC view of a fresh visible loan only mentions lifetimes of `Γ`. -/
private theorem mutLoan_toBC_lifetimes_sub {Γ : LftCtx} {ℓ : LoanId} {α : Lifetime}
    {τ_p : BC.Ty} (hα : LftLive Γ α) (hτ : τ_p.ValidLifetimes Γ) :
    ∀ a ∈ (Value.mutLoan true ℓ α α τ_p []).toBC.lifetimes, a ∈ Γ.lifetimes := by
  intro a ha
  simp only [Value.toBC, latestFuture, BC.Ty.lifetimes, Finset.mem_union] at ha
  rcases ha with ha | ha
  · simp [BC.LftVar.freeLifetimes, BC.LftVar.toFree?] at ha
    subst ha
    exact BC.LftCtx.live_sub_lifetimes Γ _ hα
  · exact BC.LftCtx.live_sub_lifetimes Γ _ (BC.Ty.ValidLifetimes.live_of_mem τ_p hτ ha)

theorem rvMutBorrow_sim {Δ : TyVarCtx} {Γ : LftCtx} {Ω : Env} {p : BC.Place}
    {τ_p τ_c : BC.Ty} {π : BC.Path} {α β : Lifetime}
    {Ω_r' : BC.Env}
    (hinv : Env.SimInvariant D Δ Γ [] Ω)
    (hacc : BC.Env.PlaceProj Γ Ω.toBC p .mut τ_c π)
    (hcompat : BC.Compat D τ_p τ_c)
    (hwfτ : BC.Ty.ValidLifetimes Γ τ_p)
    (hβ : LftLive Γ β) (hαβ : LftGe Γ (some α) (some β))
    (hwr : BC.Env.Write Ω.toBC π (.mutLoan (some α) τ_p) Ω_r') :
    ∃ (Ω' : Env) (v : Value), EvalRv D Δ Γ Ω (.mutBorrow p) v Ω' ∧
      Env.SimInvariant D Δ Γ [v] Ω' ∧ Ω'.toBC = Ω_r' ∧
      v.toBC = .mutBorrow (some β) τ_p τ_c ∧ Env.HeldPinned Γ [v] Ω' ∧
      Env.HeldPinned2 Γ [v] Ω' := by
  have hvf₀ : Env.VarPayloadsFrozen Γ Ω := hinv.varFrozen.of_consAnonList (vs := [])
  have hp2 : Env.HiddenPinned2 Γ Ω := hinv.hiddenPinned2.real
  have haa : Env.AnchorsAcyclic Ω := hinv.anchorsAcyclic.real
  have hf2 : Env.FrozenKillStepsHeld2 D Δ Γ 0 Ω := hinv.fks2
  have hkS : Env.SimKitB D Δ Γ Ω := hinv.kitB
  have hdoS := hinv.deadFormsOuter
  have hinvK := hinv
  obtain ⟨⟨hwfHeld, hanon, hfrozen⟩, hclosed, hacyc, hhwHeld, hpin, hlinks, hfks, horc, hac⟩ := hinv
  replace hfrozen := hfrozen.stored
  have hhw : Env.HiddenWf Γ Ω := by simpa [Env.consAnonList] using hhwHeld
  have hwf : Env.WellFormedAndLive D Δ Γ Ω := by
    simpa [Env.consAnonList] using hwfHeld
  have hcp : τ_p.Closed := (hcompat.closed_iff hwf.declsWf).mpr (access_toBC_closed hwf hacc)
  have hwp : BC.Ty.WellFormed D Δ.toBC τ_p :=
    ((BC.Compat.wellFormedL_iff hwf.declsWf hcompat hcp).mpr
      (access_toBC_wellFormed hwf hacc)).toWF hcp
  obtain ⟨i, Pi⟩ := π
  obtain ⟨v_c, i_l, hpl, hto, hal, hup, hmut⟩ :=
    access_toBC_mut_supported hwf hhw hclosed hacc
  have hα : LftLive Γ α :=
    hαβ.live hβ
  obtain ⟨ℓ, hfreshSet⟩ :=
    exists_freshLoanSet Ω.loanSet
  have hfresh : Ω.FreshLoan ℓ := by
    unfold Env.FreshLoan
    simpa [Env.loanSet] using hfreshSet
  obtain ⟨Ω', hwrite⟩ :=
    writeExists_of_place hpl
      (.mutLoan true ℓ α α τ_p [])
  let target :=
    Value.mutBorrow ℓ α (some β) τ_p τ_p v_c
  have hev : EvalRv D Δ Γ Ω (.mutBorrow p) target Ω' :=
    EvalRv.mutBorrow rfl hpl (by simpa only [hto] using hcompat) hwfτ
      hβ hαβ hfresh hwrite rfl
  have hvisπ := Env.visiblePath_of_mutable (Place.findVarPos_of_closed hpl hclosed) hmut hup
    (BC.PathElems.bot_not_mem_toLLBCA Pi)
  obtain ⟨hpin', hlinks', hfks'⟩ := Env.selfrefFields_rvMutBorrow (β := β) (place_envRead hpl)
    hwrite hvisπ (fun hm => hhw.not_live α hm hα)
    ⟨hpin, hlinks, hfks⟩
  have hheld : Env.HeldPinned Γ [target] Ω' := by
    have hc := Env.heldPinned_moveOut (place_envRead hpl) hwrite hvisπ rfl
      (by simpa [Env.consAnonList] using hpin)
    have hH := Env.mem_hidden_movePlace (place_envRead hpl) hwrite rfl
      (w := target) (by simp only [target, Value.hidden])
    intro u hu a ha hm
    simp only [List.mem_singleton] at hu
    subst hu
    simp only [target, Value.initLfts, Finset.mem_union, Finset.mem_singleton] at ha
    rcases ha with rfl | ha
    · exact (hhw.not_live a ((hH a).mp hm) hα).elim
    · have hP : Env.prot Γ (Env.consAnonList [target] Ω') =
          Env.prot Γ (Env.consAnonList [v_c] Ω') :=
        Env.prot_congr_perm rfl fun p => by
          change p ∈ (Env.consAnon target Ω').anchors ↔ p ∈ (Env.consAnon v_c Ω').anchors
          simp only [Env.anchors_consAnon, target, Value.anchorList, Value.folds]
      rw [hP]
      refine hc v_c (List.mem_singleton_self _) a ha ?_
      change a ∈ (Env.consAnon target Ω').hidden at hm
      change a ∈ (Env.consAnon v_c Ω').hidden
      rw [Env.hidden_consAnon] at hm ⊢
      simpa only [target, Value.hidden] using hm
  have hheld2 : Env.HeldPinned2 Γ [target] Ω' := by
    have hH := Env.mem_hidden_movePlace (place_envRead hpl) hwrite rfl (w := target)
      (by simp only [target, Value.hidden])
    have hA : ∀ q, q ∈ (Env.consAnon target Ω').anchors ↔ q ∈ Ω.anchors := fun q => by
      have h := Env.anchors_movePlace (place_envRead hpl) hwrite rfl q
      rw [Env.anchors_consAnon] at h ⊢
      simpa [target, Value.anchorList, Value.folds] using h
    intro u hu
    simp only [List.mem_singleton] at hu
    subst hu
    exact Value.Pinned2In.mutBorrow (fun hm => hhw.not_live α ((hH α).mp hm) hα)
      (Env.pinned2In_moveOut hp2 (place_envRead hpl) hvisπ
        (fun _ _ hb => UnfoldedClean.of_wellFormed hwf.declsWf
          (hwf.bindingsWf _ (List.mem_of_getElem? hb))) hH hA)
  refine ⟨Ω', target, hev,
    ?_,
    envWrite_toBC hpl hacc hwrite hwr
      (by simp only [Value.toBC, latestFuture]; rfl) hclosed hmut hup,
    (by simp only [target, Value.toBC, hto]; rfl), hheld, hheld2⟩
  have hnc : PathElem.cycle ∉ BC.PathElems.toLLBCA Pi :=
    BC.PathElems.cycle_not_mem_toLLBCA Pi
  have hwfResult : Env.WellFormedAndLive D Δ Γ (Env.consAnon target Ω') := by
    simpa [target, WellFormedVal] using
      wf_mutBorrow_relocate
        hwf hhw.not_live hto hwfτ hcompat hwp
        hα hβ hαβ hfresh hwrite hup hmut
        (BC.PathElems.bot_not_mem_toLLBCA Pi)
  have hfrozen₀ : Env.OuterFramesFrozen (Env.hctx Γ Ω) Ω := by
    simpa [Env.consAnonList] using hfrozen
  have hhw' : Env.HiddenWf Γ (Env.consAnon target Ω') :=
    hhw.writePlace_selfref (place_envRead hpl) (hpl.cycleFreePath hclosed)
      (BC.PathElems.bot_not_mem_toLLBCA Pi) hwrite
      (by simp only [target, Value.hidden, List.nil_append, List.Perm.refl])
      (fun h => ⟨trivial, h⟩) (fun a ha => Or.inl (mutLoan_toBC_lifetimes_sub hα hwfτ a ha))
  have hfrozen' : Env.OuterFramesFrozen (Env.hctx Γ Ω) (Env.consAnon target Ω') :=
    hfrozen₀.movePlaceWith hpl hclosed hwrite
  have hWmv : Env.hctx Γ (Env.consAnon target Ω') = Env.hctx Γ Ω :=
    id (Env.hctx_movePlaceWith Γ (place_envRead hpl) hwrite rfl
      (by simp [target, Value.folds]))
  have hvf : Env.VarPayloadsFrozen Γ (Env.consAnonList [target] Ω') :=
    (hvf₀.write hwrite (BC.PathElems.var_not_mem_toLLBCA Pi) (by simp [Call.varPayloads])).consAnon
      (fun w hw => hvf₀.read (place_envRead hpl) w (by simpa [target, Call.varPayloads] using hw))
  have hp2T := hp2.writePush hwrite
      (Read.no_mutBorrow_of_leaf (fun e => by cases e with | deref | loan | bot | var | cycle | field | ifThenElse => rfl) (fun _ _ _ _ _ _ h => by cases h))
      (Env.mem_hidden_movePlace (place_envRead hpl) hwrite rfl (w := target)
        (by simp only [target, Value.hidden]))
      (fun q => by
        have h := Env.anchors_movePlace (place_envRead hpl) hwrite rfl q
        rw [Env.anchors_consAnon] at h ⊢
        simpa [target, Value.anchorList, Value.folds] using h)
  have hnodeMB : ∀ ℓ' α₀ α' τ_p_0 τ_p' w, target = .mutBorrow ℓ' α₀ α' τ_p_0 τ_p' w →
      α₀ ∉ Ω.hidden := by
    intro ℓ' α₀ α' τ_p_0 τ_p' w he
    simp only [target, Value.mutBorrow.injEq] at he
    obtain ⟨-, rfl, -⟩ := he
    exact fun hm => hhw.not_live α hm hα
  have hkT : Env.SimKitB D Δ Γ (Env.consAnon target Ω') :=
    hkS.movePush (place_envRead hpl) hwrite hvisπ
      (Env.mem_hidden_movePlace (place_envRead hpl) hwrite rfl (w := target)
        (by simp only [target, Value.hidden]))
      (fun q => by
        have h := Env.anchors_movePlace (place_envRead hpl) hwrite rfl q
        rw [Env.anchors_consAnon] at h ⊢
        simpa [target, Value.anchorList, Value.folds] using h)
      (fun e => by cases e with | deref | loan | bot | var | cycle | field | ifThenElse => rfl)
      (fun _ _ _ _ _ _ _ h => by cases h) (fun _ _ _ _ _ _ _ _ h => by cases h)
      (.inr (.inl ⟨.deref, ⟨fun e c => by cases e with | deref | loan | bot | var | cycle | field | ifThenElse => simp [target, Value.childAt, eq_comm], rfl⟩,
        fun _ _ _ _ _ _ _ h => by simp [target] at h,
        fun _ _ _ _ _ _ _ _ h => by simp [target] at h, hnodeMB⟩))
  /- The kit of the target (no bridge): the place's value is moved out (`⊥`-like leaf loan written,
     `Env.e2Corr_envWriteHead_cE2`) and wrapped by the new borrow, which has a view lifetime and so
     is no subject (`Env.e2Corr_wrapHead_w2`). -/
  have hAT : ∀ q, q ∈ (Env.consAnonList [target] Ω').anchors ↔ q ∈ (Env.consAnonList [] Ω).anchors :=
    fun q => by
      have h := Env.anchors_movePlace (place_envRead hpl) hwrite rfl q
      change q ∈ (Env.consAnon target Ω').anchors ↔ q ∈ Ω.anchors
      rw [Env.anchors_consAnon] at h ⊢
      simpa [target, Value.anchorList, Value.folds] using h
  have hHv := Env.mem_hidden_movePlace (place_envRead hpl) hwrite rfl rfl
  have hhead : ∃ (q : Nat) (bh : Binder) (rh : Value) (A : PathElems),
      Ω.bindings[q]? = some (bh, rh) ∧ Read rh A v_c ∧ rh.VisibleAlong A := by
    obtain ⟨xr, ur, hgetr, hvr⟩ := id hvisπ
    obtain ⟨b', root', hb', hrd'⟩ := EnvRead.iff_bindings.mp (place_envRead hpl)
    rw [hgetr] at hb'
    obtain ⟨-, rfl⟩ := Prod.mk.inj (Option.some.inj hb')
    exact ⟨_, _, _, _, hgetr, hrd', hvr⟩
  have hcorr₁ := Env.e2Corr_envWriteHead_cE2 (E := Ω) (o := 0) (h' := v_c) (fun _ => rfl) rfl
    hwrite hvisπ (Env.lt_curFrame_length_of_findVarPos (Place.findVarPos_of_closed hpl hclosed))
    (Env.chain_congr_perm hHv (Env.anchors_movePlace (place_envRead hpl) hwrite rfl)) hhead
    (.inr fun S ℓ' α₀ τ_p_0 τ_p' w => Read.no_mutBorrow_of_leaf (fun e => by cases e with | deref | loan | bot | var | cycle | field | ifThenElse => rfl)
      (fun _ _ _ _ _ _ h => by cases h) S ℓ' α₀ none τ_p_0 τ_p' w)
  have hcorr₂ := Env.e2Corr_wrapHead_w2 (X := Ω') (u := target) (v := v_c) (e₀ := .deref)
    ⟨fun e c => by cases e with | deref | loan | bot | var | cycle | field | ifThenElse => simp [target, Value.childAt, eq_comm], rfl⟩
    (fun _ _ _ _ _ h => by simp [target] at h)
    (Env.chain_congr_perm (fun a => by simp [Env.hidden_consAnon, target, Value.hidden])
      (fun q => by simp [Env.anchors_consAnon, target, Value.anchorList, Value.folds]))
  have hkhT : Env.SimKitH D Δ Γ [target] Ω' :=
    Env.SimKitH.of_relocate hdoS hkT (fun a => (Env.mem_hidden_movePlace (place_envRead hpl) hwrite rfl
      (w := target) (by simp only [target, Value.hidden]) a)) hAT (hcorr₂.trans hcorr₁)
  have hoFT : (Env.consAnonList [target] Ω').outFrames = (Env.consAnonList [] Ω).outFrames := by
    rw [Env.outFrames_consAnonList, Env.outFrames_consAnonList]
    exact hwrite.outFrames_of_lt_kst
      (Env.lt_curFrame_length_of_findVarPos (Place.findVarPos_of_closed hpl hclosed))
  /- `held_loans_landed` of the new borrow: its content is the place's value, landed by
     `loans_landed` at the source binding along the mutable place path. -/
  have hhlT : Env.HeldLoansLanded D [target] Ω' := by
    refine (Env.HeldLoansLanded.nil D Ω).push_landed
      (Env.mem_hidden_movePlace (place_envRead hpl) hwrite rfl (w := target)
        (by simp only [target, Value.hidden])) (fun q hq => (hAT q).mpr hq)
      fun P a hl ha => Value.LandedAt.wrapOne (e := .deref) (c := v_c) (fun e' c' h => ?_)
        (fun _ => Iff.rfl) Value.mutBorrow_not_hardLoanAt_nil (fun Q hlc => ?_) P hl
    · cases e' with
      | deref =>
          simp only [target, Value.childAt, Option.some.injEq] at h
          exact ⟨rfl, h.symm⟩
      | _ => simp [target, Value.childAt] at h
    · obtain ⟨xr, ur, hgetr, -⟩ := id hvisπ
      obtain ⟨b', root', hb', hrd'⟩ := EnvRead.iff_bindings.mp (place_envRead hpl)
      rw [hgetr] at hb'
      obtain ⟨-, rfl⟩ := Prod.mk.inj (Option.some.inj hb')
      have hlk : Ω.lookup i_l = some ur := by
        simp only [Env.lookup]
        rw [hgetr]
        rfl
      exact Value.LandedAt.ofMutRead (hmut ur hlk) (hup ur hlk)
        (BC.PathElems.bot_not_mem_toLLBCA Pi)
        (hinvK.loansLanded _ _ _ _ _ hgetr (hlc.append hrd') (.inl ha))
  refine Env.SimInvariant.PreFlip.toSimB ?_ hvf hkT (hkh := hkhT) (hhl := hhlT)
    (hks := Env.SimKitKS.of_outFramesB hinvK (congrArg Env.bindings hoFT)
      (fun a => Env.mem_hidden_movePlace (place_envRead hpl) hwrite rfl (w := target)
        (by simp only [target, Value.hidden]) a) hAT)
    (hhh := Env.HeldHiddenWf.single hhw
      (fun a ha => (Env.mem_hidden_movePlace (place_envRead hpl) hwrite rfl (w := target)
        (by simp only [target, Value.hidden]) a).mp ha)
      (fun a ha => by
        simp only [target, Value.toBC, BC.Ty.lifetimes, Finset.mem_union] at ha
        rcases ha with (ha | ha) | ha
        · simp [BC.LftVar.freeLifetimes, BC.LftVar.toFree?] at ha
          subst ha
          exact Or.inl (BC.LftCtx.live_sub_lifetimes Γ _ hβ)
        · exact Or.inl (BC.LftCtx.live_sub_lifetimes Γ _
            (BC.Ty.ValidLifetimes.live_of_mem τ_p hwfτ ha))
        · exact Or.inr (BC.EnvAccess.not_mem_hidden (held := []) hhwHeld hacc a (hto ▸ ha))))
  refine ⟨⟨hwfResult, fun hm hb => by
      rw [show Env.consAnonList [target] Ω' = Env.consAnon target Ω' from rfl, hWmv]
      exact (hanon.write_place hpl hclosed hwrite) hm hb,
    (by simpa [Env.consAnonList] using hfrozen'.toOuterFrozen (Env.hctx_frozen_le_of_eq
      (Env.hctx_movePlaceWith Γ (place_envRead hpl) hwrite rfl (by simp [target, Value.folds]))))⟩, ?_,
    hacyc.borrow_mutable hpl.read_at_output hfresh hwrite hwfResult.toWellFormed,
    (by simpa [Env.consAnonList] using hhw'), hpin', hlinks', hfks',
    Env.OuterRevealedCovered.movePlaceWith_hctx horc hpl hclosed hwrite
      (Env.mem_hidden_movePlace (place_envRead hpl) hwrite rfl rfl) hWmv,
    Env.AnchorsContained.writePush (show Env.AnchorsContained Γ Ω from hac) (place_envRead hpl)
      hwrite trivial (fun _ _ => trivial)
      ⟨EnvRead.anchorsDead_of_hiddenWf hhw (place_envRead hpl)
          (BC.PathElems.bot_not_mem_toLLBCA Pi),
        (place_envRead hpl).anchorsContained (show Env.AnchorsContained Γ Ω from hac)⟩
      (Env.mem_hidden_movePlace (place_envRead hpl) hwrite rfl rfl)
      (List.sublist_append_right _ _).subperm,
    Env.HiddenPinned2W.ofReal hp2T,
    Env.AnchorsAcyclicW.ofReal (haa.writePush (place_envRead hpl) hwrite
      (fun q hq => by simpa [target, Value.anchorList, Value.folds] using hq)),
      Env.FrozenKillSteps2W.ofReal (hf2.rvMutBorrow (β := β) (place_envRead hpl) hwrite hvisπ
        (fun hm => hhw.not_live α hm hα) hpin)⟩
  have hmove :
        Env.ClosedCycles (Env.consAnon v_c Ω') :=
      Env.ClosedCycles.movePlace hclosed hpl hwrite
        Value.ClosedCycles.mutLoan
  exact Env.ClosedCycles.consAnon (w := target)
    hmove.tail_consAnon
    (Value.ClosedCycles.mutBorrow hmove.head_consAnon)

/-- The BC view of a fresh visible reserved loan adds only lifetimes of `Γ` to its content's. -/
private theorem resLoan_toBC_lifetimes_sub {Γ : LftCtx} {ℓ : LoanId} {α β : Lifetime}
    {τ_p τ_f : BC.Ty} {v : Value} (hα : LftLive Γ α) (hβ : LftLive Γ β)
    (hτp : τ_p.ValidLifetimes Γ) (hτf : τ_f.ValidLifetimes Γ) :
    ∀ a ∈ (Value.resLoan true ℓ α (some α) τ_p v true β β τ_f []).toBC.lifetimes,
      a ∈ Γ.lifetimes ∨ a ∈ v.toBC.lifetimes := by
  intro a ha
  simp only [Value.toBC, latestFuture, BC.Ty.lifetimes, Finset.mem_union] at ha
  rcases ha with (((ha | ha) | ha) | ha) | ha
  · simp [BC.LftVar.freeLifetimes, BC.LftVar.toFree?] at ha
    subst ha
    exact Or.inl (BC.LftCtx.live_sub_lifetimes Γ _ hα)
  · exact Or.inl (BC.LftCtx.live_sub_lifetimes Γ _ (BC.Ty.ValidLifetimes.live_of_mem τ_p hτp ha))
  · exact Or.inr ha
  · simp [BC.LftVar.freeLifetimes, BC.LftVar.toFree?] at ha
    subst ha
    exact Or.inl (BC.LftCtx.live_sub_lifetimes Γ _ hβ)
  · exact Or.inl (BC.LftCtx.live_sub_lifetimes Γ _ (BC.Ty.ValidLifetimes.live_of_mem τ_f hτf ha))

theorem rvResBorrow_sim {Δ : TyVarCtx} {Γ : LftCtx} {Ω : Env} {p : BC.Place}
    {τ_p τ_c τ_f : BC.Ty} {π : BC.Path} {α β : Lifetime} {Ω_r' : BC.Env}
    (hinv : Env.SimInvariant D Δ Γ [] Ω)
    (hacc : BC.Env.PlaceProj Γ Ω.toBC p .mut τ_c π)
    (hα : LftLive Γ α) (hβ : LftLive Γ β) (hab : BC.LftLe Γ (some α) (some β))
    (hpc : BC.Compat D τ_p τ_c) (hpf : BC.Compat D τ_p τ_f)
    (halp : τ_p.ValidLifetimes Γ) (half : τ_f.ValidLifetimes Γ)
    (hwr : BC.Env.Write Ω.toBC π (.resLoan (some α) τ_p τ_c (some β) τ_f) Ω_r') :
    RvSim D Δ Γ Ω (.resBorrow p) (.resBorrow (some α) τ_p (some β) τ_f) Ω_r' := by
  have hvf₀ : Env.VarPayloadsFrozen Γ Ω := hinv.varFrozen.of_consAnonList (vs := [])
  have haa : Env.AnchorsAcyclic Ω := hinv.anchorsAcyclic.real
  have hf2 : Env.FrozenKillStepsHeld2 D Δ Γ 0 Ω := hinv.fks2
  have hp2 : Env.HiddenPinned2W Γ Ω := hinv.hiddenPinned2
  have hkS : Env.SimKitB D Δ Γ Ω := hinv.kitB
  have hdoS := hinv.deadFormsOuter
  have hinvK := hinv
  obtain ⟨⟨hwfHeld, hanon, hfrozen⟩, hclosed, hacyc, hhwHeld, hpin, hlinks, hfks, horc, hac⟩ := hinv
  replace hfrozen := hfrozen.stored
  have hhw : Env.HiddenWf Γ Ω := by simpa [Env.consAnonList] using hhwHeld
  have hwf : Env.WellFormedAndLive D Δ Γ Ω := by
    simpa only [Env.consAnonList_nil] using hwfHeld
  have hcp : τ_p.Closed := (hpc.closed_iff hwf.declsWf).mpr (access_toBC_closed hwf hacc)
  have hwp : BC.Ty.WellFormed D Δ.toBC τ_p :=
    ((BC.Compat.wellFormedL_iff hwf.declsWf hpc hcp).mpr
      (access_toBC_wellFormed hwf hacc)).toWF hcp
  have hwfF : BC.Ty.WellFormed D Δ.toBC τ_f := hpf.wf_fwd hwf.declsWf hwp
  obtain ⟨i, Pi⟩ := π
  obtain ⟨current, i_l, hpl, hto, hal, hup, hmut⟩ :=
    access_toBC_mut_supported hwf hhw hclosed hacc
  have hX : ∀ x ∈ Ω.hidden, x ∉ Γ.live := hhw.not_live
  have hc : current.WellFormed D Δ (Env.hctx Γ Ω) ∅ :=
    hmut.wellFormed hwf.bindingsWf hpl.read_at_output
  have habE : BC.LftLe (Env.hctx Γ Ω) (some α) (some β) :=
    BC.LftLe.hctx_of_not_hidden hX hab (fun a ha hm => by cases ha; exact hX _ hm hα)
  have hvalE : ∀ {τ : BC.Ty}, τ.ValidLifetimes Γ → τ.ValidLifetimes (Env.hctx Γ Ω) :=
    fun h => BC.Ty.ValidLifetimes.hctx h
  have hpc' : BC.Compat D τ_p current.toBC := by simpa only [hto] using hpc
  have hwpL := hwp.toL
  have hwfFL := (BC.Compat.wellFormedL_iff hwf.declsWf hpf hwp.closed).mp hwpL
  obtain ⟨ℓ, hfreshSet⟩ := exists_freshLoanSet Ω.loanSet
  have hfresh : Ω.FreshLoan ℓ := by
    simpa only [Env.FreshLoan, Env.loanSet, List.mem_toFinset] using hfreshSet
  let loan := Value.resLoan true ℓ α (some α) τ_p current true β β τ_f []
  let target := Value.resBorrow true ℓ α α τ_p [] β (some β) τ_f τ_f
  have hloanWf : loan.WellFormed D Δ (Env.hctx Γ Ω) ∅ := by
    simp only [loan, Value.WellFormed]
    exact ⟨.refl, .refl, habE, (by simpa using hc), hpc'.symm, hpf,
      trivial, (by intro he; cases he), (by intro he; cases he), hwp, hwfF, by simp⟩
  have htargetWf : target.WellFormed D Δ (Env.hctx Γ Ω) ∅ := by
    simp only [target, Value.WellFormed, latestFuture]
    exact ⟨.refl, .refl, habE, (by simp), trivial, hpf, .refl, hwp, hwfF, by simp⟩
  have hαE := BC.LftLive.hctx (Ω := Ω) hα
  have hβE := BC.LftLive.hctx (Ω := Ω) hβ
  replace hal := Value.AllValidLifetimes.hctx_iff.mpr hal
  have hloanLive : loan.AllValidLifetimes (Env.hctx Γ Ω) := by
    simp only [loan, Value.AllValidLifetimes]
    exact ⟨hαE, BC.LftValid_some.mpr hαE, hβE, BC.LftValid_some.mpr hβE, hal, hvalE halp,
      hvalE half, by simp⟩
  have htargetLive : target.AllValidLifetimes (Env.hctx Γ Ω) := by
    simp only [target, Value.AllValidLifetimes]
    exact ⟨hαE, hαE, hβE, BC.LftValid_some.mpr hβE, hvalE halp, hvalE half, hvalE half,
      by simp⟩
  obtain ⟨Ω', hwrite⟩ := writeExists_of_place hpl loan
  obtain ⟨root, hlook⟩ : ∃ root, Ω.lookup i_l = some root := by
    cases hpl.read_at_output with
    | base hl hr => exact ⟨_, hl⟩
  have hwfResult : Env.WellFormedAndLive D Δ Γ (Env.consAnon target Ω') :=
    wf_reservedBorrow_relocate hwf hlook (hmut root hlook) hwrite
      hloanWf htargetWf (Value.AllValidLifetimes.hctx_iff.mp hloanLive)
      (Value.AllValidLifetimes.hctx_iff.mp htargetLive) hfreshSet
      (BC.PathElems.bot_not_mem_toLLBCA Pi) (hup root hlook)
  have heval : EvalRv D Δ Γ Ω (.resBorrow p) target Ω' :=
    .resBorrow rfl hpl hfresh hα hβ hab hpc' hpf halp half hwrite rfl
  have hloanClosed : loan.ClosedCycles :=
    Value.ClosedCycles.resLoan (hpl.closedCycles hclosed)
  have hclosed' := hclosed.envWrite hwrite hloanClosed (hpl.cycleFreePath hclosed)
  have hfrozen₀ : Env.OuterFramesFrozen (Env.hctx Γ Ω) Ω := by
    simpa [Env.consAnonList] using hfrozen
  have hhidΩ' : Ω'.hidden = Ω.hidden :=
    EnvWrite.hidden_eq hwrite (place_envRead hpl) (by simp only [loan, Value.hidden])
  have hfrozen' : Env.OuterFramesFrozen (Env.hctx Γ Ω) (Env.consAnon target Ω') :=
    hfrozen₀.of_outFrames (fun q hq => by
      rw [show (Env.consAnon target Ω').outFrames = Ω'.outFrames from
        Env.outFrames_consAnonList [target] Ω', Env.outFrames_write_place hpl hclosed hwrite] at hq
      exact hq)
  have hhw' : Env.HiddenWf Γ (Env.consAnon target Ω') :=
    hhw.writePlace_selfref (place_envRead hpl) (hpl.cycleFreePath hclosed)
      (BC.PathElems.bot_not_mem_toLLBCA Pi) hwrite
      (by simp only [loan, target, Value.hidden, List.append_nil, List.Perm.refl])
      (fun h => ⟨h, trivial⟩) (resLoan_toBC_lifetimes_sub hα hβ halp half)
  have hWres : Env.hctx Γ (Env.consAnon target Ω') = Env.hctx Γ Ω :=
    id ((Env.hctx_consAnon_of_hidden_nil (by simp [target, Value.hidden])).trans
      (EnvWrite.hctx_eq hwrite (place_envRead hpl) (by simp [loan, Value.folds])))
  have hselfRes := Env.selfrefFields_rvResBorrow (place_envRead hpl) hwrite
    (Env.visiblePath_of_mutable (Place.findVarPos_of_closed hpl hclosed) hmut hup
      (BC.PathElems.bot_not_mem_toLLBCA Pi))
    (fun hm => hhw.not_live α hm hα) (fun hm => hhw.not_live β hm hβ) ⟨hpin, hlinks, hfks⟩
  have hvf : Env.VarPayloadsFrozen Γ (Env.consAnonList [target] Ω') :=
    (hvf₀.write hwrite (BC.PathElems.var_not_mem_toLLBCA Pi)
      (fun w hw => hvf₀.read (place_envRead hpl) w (by simpa [loan, Call.varPayloads] using hw))).consAnon
      (by simp [target, Call.varPayloads])
  have hHres : ∀ a, a ∈ (Env.consAnon target Ω').hidden ↔ a ∈ Ω.hidden := fun a => by
    simp only [Env.hidden_consAnon, hhidΩ', target, Value.hidden, List.nil_append]
  have hAres := hwrite.anchors_mem_iff_push (w := target) (place_envRead hpl)
    (by simp [loan, Value.anchorList, Value.folds]) (by simp [target, Value.anchorList, Value.folds])
  have hp2T := hp2.wrapPush (E := .loan) (place_envRead hpl) hwrite
    (fun e d h => by cases e with | deref | loan | bot | var | cycle | field | ifThenElse => simp_all [loan, Value.childAt])
    (by simp [loan, Value.childAt]) (fun _ _ _ _ _ _ h => by simp [loan] at h)
    (fun a => by simp only [Env.hidden_consAnon, hhidΩ', target, Value.hidden, List.nil_append])
    hAres
  have hkT : Env.SimKitB D Δ Γ (Env.consAnon target Ω') :=
    hkS.wrapPlacePush (place_envRead hpl) hwrite
      (Env.visiblePath_of_mutable (Place.findVarPos_of_closed hpl hclosed) hmut hup
        (BC.PathElems.bot_not_mem_toLLBCA Pi)) hHres hAres
      (e₀ := .loan) ⟨fun e c => by cases e with | deref | loan | bot | var | cycle | field | ifThenElse => simp [loan, Value.childAt, eq_comm], rfl⟩
      (fun _ _ _ _ _ _ _ h => by simp [loan] at h) (fun _ _ _ _ _ _ _ _ h => by simp [loan] at h)
      (fun e => by cases e with | deref | loan | bot | var | cycle | field | ifThenElse => rfl)
      (fun _ _ _ _ _ _ _ h => by simp [target] at h)
      (fun _ _ _ _ _ _ _ _ h => by simp [target] at h)
  /- The kit of the target (no bridge): the reserved loan wraps the place's value in place and the
     held reserved borrow is a leaf (`Env.e2Corr_envWrapPlaceHead_w2`). -/
  have hkhT : Env.SimKitH D Δ Γ [target] Ω' :=
    Env.SimKitH.of_relocate hdoS (held := []) (held' := [target]) hkT hHres hAres
      (Env.e2Corr_envWrapPlaceHead_w2 hwrite
        (Env.visiblePath_of_mutable (Place.findVarPos_of_closed hpl hclosed) hmut hup
          (BC.PathElems.bot_not_mem_toLLBCA Pi)) (place_envRead hpl)
        (Env.lt_curFrame_length_of_findVarPos (Place.findVarPos_of_closed hpl hclosed))
        (e₀ := .loan) ⟨fun e c => by cases e with | deref | loan | bot | var | cycle | field | ifThenElse => simp [loan, Value.childAt, eq_comm], rfl⟩
        (fun _ _ _ _ _ h => by simp [loan] at h)
        (fun S ℓ' α₀ τ_p_0 τ_p' w => Read.no_mutBorrow_of_leaf (fun e => by cases e with | deref | loan | bot | var | cycle | field | ifThenElse => rfl)
          (fun _ _ _ _ _ _ h => by simp [target] at h) S ℓ' α₀ none τ_p_0 τ_p' w)
        (Env.chain_congr_perm hHres hAres))
  have hoFT : (Env.consAnonList [target] Ω').outFrames = (Env.consAnonList [] Ω).outFrames := by
    rw [Env.outFrames_consAnonList, Env.outFrames_consAnonList]
    exact hwrite.outFrames_of_lt_kst
      (Env.lt_curFrame_length_of_findVarPos (Place.findVarPos_of_closed hpl hclosed))
  refine ⟨Ω', target, heval,
    Env.SimInvariant.PreFlip.toSimB (hvf := hvf) (hk := hkT) (hkh := hkhT)
      (hhl := Env.HeldLoansLanded.single_hardFree Value.resBorrow_not_hardLoanAt)
      (hks := Env.SimKitKS.of_outFramesB hinvK (congrArg Env.bindings hoFT) hHres hAres)
      (hhh := Env.HeldHiddenWf.single hhw (fun a ha => (hHres a).mp ha) (fun a ha => by
        simp only [target, Value.toBC, latestFuture, BC.Ty.lifetimes, Finset.mem_union] at ha
        rcases ha with ((ha | ha) | ha) | ha
        · simp [BC.LftVar.freeLifetimes, BC.LftVar.toFree?] at ha
          subst ha
          exact Or.inl (BC.LftCtx.live_sub_lifetimes Γ _ hα)
        · exact Or.inl (BC.LftCtx.live_sub_lifetimes Γ _
            (BC.Ty.ValidLifetimes.live_of_mem τ_p halp ha))
        · simp [BC.LftVar.freeLifetimes, BC.LftVar.toFree?] at ha
          subst ha
          exact Or.inl (BC.LftCtx.live_sub_lifetimes Γ _ hβ)
        · exact Or.inl (BC.LftCtx.live_sub_lifetimes Γ _
            (BC.Ty.ValidLifetimes.live_of_mem τ_f half ha)))) ⟨⟨hwfResult, fun hm hb => by
        rw [show Env.consAnonList [target] Ω' = Env.consAnon target Ω' from rfl, hWres]
        exact (hanon.write_place hpl hclosed hwrite) hm hb,
      (by simpa [Env.consAnonList] using hfrozen'.toOuterFrozen (Env.hctx_frozen_le_of_eq
        ((Env.hctx_consAnon_of_hidden_nil (by simp [target, Value.hidden])).trans
          (EnvWrite.hctx_eq hwrite (place_envRead hpl) (by simp [loan, Value.folds])))))⟩,
      hclosed'.consAnon Value.ClosedCycles.resBorrow,
      heval.borrowDepAcyclic hacyc hwfResult.toWellFormed,
      (by simpa [Env.consAnonList] using hhw'), hselfRes.1, hselfRes.2.1, hselfRes.2.2,
      Env.OuterRevealedCovered.movePlaceWith_hctx horc hpl hclosed hwrite (fun a => by
        simp only [Env.consAnonList, Env.hidden_consAnon, hhidΩ', target, Value.hidden,
          List.nil_append]) hWres,
      Env.AnchorsContained.writePush (show Env.AnchorsContained Γ Ω from hac) (place_envRead hpl)
        hwrite ⟨EnvRead.anchorsDead_of_hiddenWf hhw (place_envRead hpl)
            (BC.PathElems.bot_not_mem_toLLBCA Pi),
          (place_envRead hpl).anchorsContained (show Env.AnchorsContained Γ Ω from hac)⟩
        (fun _ h => h) trivial (fun a => by
          simp only [Env.hidden_consAnon, Env.consAnonList_nil, hhidΩ', target, Value.hidden,
          List.nil_append]) (List.sublist_append_left _ _).subperm,
          hp2T,
          Env.AnchorsAcyclicW.ofReal (haa.writePush (place_envRead hpl) hwrite
            (fun q hq => by simpa [loan, target, Value.anchorList, Value.folds] using hq)),
      Env.FrozenKillSteps2W.ofReal (hf2.rvResBorrow (place_envRead hpl) hwrite
        (Env.visiblePath_of_mutable (Place.findVarPos_of_closed hpl hclosed) hmut hup
          (BC.PathElems.bot_not_mem_toLLBCA Pi)))⟩,
    ?_, ?_⟩
  · exact envWrite_toBC hpl hacc hwrite hwr
      (by simp only [loan, Value.toBC, latestFuture, hto]; rfl) hclosed hmut hup
  · simp only [target, Value.toBC, latestFuture]
    rfl

theorem rvShrBorrowFresh_sim {Δ : TyVarCtx} {Γ : LftCtx} {Ω : Env} {p : BC.Place}
    {τ_a τ_c : BC.Ty} {π : BC.Path} {α β : Lifetime}
    {Ω_r' : BC.Env}
    (hinv : Env.SimInvariant D Δ Γ [] Ω)
    (hacc : BC.Env.PlaceProj Γ Ω.toBC p .noDerefShr τ_a π)
    (hβ : LftLive Γ β) (hαβ : LftGe Γ (some α) (some β))
    (hss : BC.SharedSubtype D Δ.toBC Γ τ_a τ_c)
    (hal_c : BC.Ty.ValidLifetimes Γ τ_c)
    (hwr : BC.Env.Write Ω.toBC π (.shrLoan (some α) τ_a) Ω_r')
    (hD : D.WellFormed) :
    RvSim D Δ Γ Ω (.shrBorrow p) (.shrBorrow (some β) τ_c) Ω_r' := by
  have hvf₀ : Env.VarPayloadsFrozen Γ Ω := hinv.varFrozen.of_consAnonList (vs := [])
  have haa : Env.AnchorsAcyclic Ω := hinv.anchorsAcyclic.real
  have hf2 : Env.FrozenKillStepsHeld2 D Δ Γ 0 Ω := hinv.fks2
  have hp2 : Env.HiddenPinned2W Γ Ω := hinv.hiddenPinned2
  have hkS : Env.SimKitB D Δ Γ Ω := hinv.kitB
  have hdoS := hinv.deadFormsOuter
  have hinvK := hinv
  obtain ⟨⟨hwfHeld, hanon, hfrozen⟩, hclosed, hacyc, hhwHeld, hpin, hlinks, hfks, horc, hac⟩ := hinv
  replace hfrozen := hfrozen.stored
  have hhw : Env.HiddenWf Γ Ω := by simpa [Env.consAnonList] using hhwHeld
  have hwf : Env.WellFormedAndLive D Δ Γ Ω := by
    simpa [Env.consAnonList] using hwfHeld
  obtain ⟨i, Pi⟩ := π
  obtain ⟨v_a, i_l, Pi_l, hpl, hto_a, hal_a, hup, hreal, hnh⟩ :=
    BorrowCheck.LLBCA.access_toBC_noShrDeref
      hwf hhw hclosed hacc
  obtain ⟨root, hlookRoot⟩ : ∃ root, Ω.lookup i_l = some root := by
    cases place_noShrDeref_envRead hclosed hpl with
    | base hlook _ => exact ⟨_, hlook⟩
  have hreal_root : root.RealizesPath Pi Pi_l := hreal root hlookRoot
  obtain ⟨ρ, hread_a⟩ := hpl.envRead
  obtain ⟨Α_a, hwf_a⟩ := hwf.wellTyped_of_envRead_hctx hread_a
  have hX : ∀ x ∈ Ω.hidden, x ∉ Γ.live := hhw.not_live
  have hmut_a : v_a.MutBorrowLinked D Δ (Env.hctx Γ Ω) Ω :=
    hwf.mutBorrowLinked_hctx_of_envRead hread_a
  have hshared_a : v_a.SharedBorrowLinked D Δ (Env.hctx Γ Ω) Ω :=
    hwf.sharedBorrowLinked_hctx_of_envRead hread_a
  /- **The rule change of `CAMPAIGN-STATE` §2.5.** `Rv-SharedBorrow-Fresh` now
     writes the *accessed* value into the fresh shared loan, so there is no
     intermediate `v_l`, no plain-subtyping premise and no
     `BC.Subtype.retargetValue` call. The two obligations wave z9 reported —
     the `Α = ∅` well-formedness demand and the `allowDead` mismatch — both
     disappear with it: `hwf_a` is used at its own accumulated index `Α_a` and
     at the default mode. -/
  have hwfτc : BC.Ty.WellFormed D Δ.toBC τ_c :=
    hss.wf_fwd hD (hto_a ▸ (hwf_a.weak hD).toBCWF)
  have hrelE : SharedSubtypeVT D Δ (Env.hctx Γ Ω) v_a τ_c := by
    have hrefl : SharedSubtypeVT D Δ (Env.hctx Γ Ω) v_a τ_a := by
      rw [← hto_a]
      exact hwf_a.shared_toBC hD
    exact SharedSubtypeVT.trans hD hwf_a hrefl
      (BC.SharedSubtype.hctx_hidden hD
        (fun x hx hm => hhw.not_live x hx
          (BC.Ty.lifetimes_allLive (access_toBC_allLive hwf hhw hacc) x hm))
        (fun x hx hm => hhw.not_live x hx (BC.Ty.lifetimes_allLive hal_c x hm))
        (access_toBC_wellFormed hwf hacc) (access_toBC_closed hwf hacc) hwfτc.closed hss)
  obtain ⟨ℓ, hfresh⟩ :=
    exists_freshLoanSet (Ω.loanSet ∪ v_a.loanSet)
  have hfreshΩ : Ω.FreshLoan ℓ := by
    intro hmem
    exact hfresh (Finset.mem_union.mpr
      (Or.inl (by simpa [Env.loanSet] using hmem)))
  have hfreshValue : ℓ ∉ v_a.loanSet := by
    intro hmem
    exact hfresh (Finset.mem_union.mpr (Or.inr hmem))
  obtain ⟨Ω', hwrite⟩ :=
    writeExists_of_place_shared hclosed hpl
      (.shrLoan true ℓ (some α) v_a)
  have hα : LftLive Γ α :=
    hαβ.live hβ
  have hsub_a : Subtype D Δ (Env.hctx Γ Ω) ∅ Ω.loanSet v_a v_a := Subtype.refl rfl
  have hwf' : Env.WellFormedAndLive D Δ Γ Ω' :=
    sharedLoan_write_preserves
      hwf hclosed hpl hsub_a (fun h => h) hal_a hmut_a hshared_a (Value.ACKept.refl _)
      hα hfreshΩ hfreshValue rfl hwrite hup
      (fun r hr => ⟨Pi, hreal r hr⟩)
      (hreal_root.bot_not_mem) (hreal_root.var_not_mem)
  let target :=
    Value.shrBorrow ℓ β τ_c (some β) τ_c
  have hhidΩ' : Ω'.hidden = Ω.hidden :=
    EnvWrite.hidden_eq hwrite (place_noShrDeref_envRead hclosed hpl) (by simp only [Value.hidden])
  have hβE : LftLive (Env.hctx Γ Ω') β := BC.LftLive.hctx hβ
  have hwfTarget : target.WellFormed D Δ (Env.hctx Γ Ω') ∅ :=
    ⟨BC.LftLe.refl, BC.SubtypeM.refl, hwfτc, hwfτc⟩
  have halTarget : target.AllValidLifetimes (Env.hctx Γ Ω') :=
    have hal_cE : τ_c.ValidLifetimes (Env.hctx Γ Ω') :=
      BC.Ty.ValidLifetimes.hctx hal_c
    ⟨hβE, hal_cE, BC.LftValid_some.mpr hβE, hal_cE⟩
  have hαβE : BC.LftLe (Env.hctx Γ Ω') (some β) (some α) := by
    exact BC.LftLe.hctx_of_not_hidden (fun x hx => hX x (hhidΩ' ▸ hx)) hαβ
      (fun a ha hm => by cases ha; exact hX _ (hhidΩ' ▸ hm) hβ)
  have hwfResult :
      Env.WellFormedAndLive D Δ Γ
        (Env.consAnon target Ω') := by
    apply wf_consAnon_shrBorrow_existing
      hwf' hwfTarget halTarget
    exact ⟨⟨i_l, Pi_l⟩, true, some α, v_a,
      hwrite.read_written, hαβE, by
        rw [(EnvWrite.hctx_eq hwrite (place_noShrDeref_envRead hclosed hpl)
          (by simp [Value.folds]))]
        exact hrelE⟩
  have heval : EvalRv D Δ Γ Ω (.shrBorrow p) target Ω' :=
    .shrBorrowFresh rfl hpl hβ hαβ (hrelE.mono (Env.hctx_le_hctx Γ Ω)) hal_c hfreshΩ hwrite rfl
  refine ⟨Ω', target, heval,
    ?_,
    envWrite_toBC_noShrDeref
      hclosed hreal hpl hacc hwrite hwr
      (by simp only [Value.toBC, hto_a]; rfl),
    (by simp only [target, Value.toBC]; rfl)⟩
  have hfrozen₀ : Env.OuterFramesFrozen (Env.hctx Γ Ω) Ω := by
    simpa [Env.consAnonList] using hfrozen
  have hfrozen₁ := hfrozen₀.write_place_shared hclosed hpl hwrite
  have hfrozen' : Env.OuterFramesFrozen (Env.hctx Γ Ω) (Env.consAnon target Ω') :=
    hfrozen₁.of_outFrames (fun q hq => by
      rwa [show (Env.consAnon target Ω').outFrames = Ω'.outFrames from
        Env.outFrames_consAnonList [target] Ω'] at hq)
  have hhw' : Env.HiddenWf Γ (Env.consAnon target Ω') :=
    hhw.writePlace_selfref (place_noShrDeref_envRead hclosed hpl)
      (hpl.noShrDeref_cycleFreePath hclosed) hreal_root.bot_not_mem hwrite
      (by simp only [target, Value.hidden, List.append_nil, List.Perm.refl])
      (fun h => ⟨h, trivial⟩) (fun a ha => by
        simp only [Value.toBC, BC.Ty.lifetimes, Finset.mem_union] at ha
        rcases ha with ha | ha
        · simp [BC.LftVar.freeLifetimes, BC.LftVar.toFree?] at ha
          subst ha
          exact Or.inl (BC.LftCtx.live_sub_lifetimes Γ _ hα)
        · exact Or.inr ha)
  have hselfFresh := Env.selfrefFields_rvShrBorrowFresh (β := β) (τ_c := τ_c)
    (place_noShrDeref_envRead hclosed hpl) hwrite (Place.noShrDeref_visiblePath hclosed hpl hreal)
    ⟨hpin, hlinks, hfks⟩
  have hvf : Env.VarPayloadsFrozen Γ (Env.consAnonList [target] Ω') :=
    (hvf₀.write hwrite hreal_root.var_not_mem (fun w hw => hvf₀.read
      (place_noShrDeref_envRead hclosed hpl) w (by simpa [Call.varPayloads] using hw))).consAnon
      (by simp [target, Call.varPayloads])
  have hHres : ∀ a, a ∈ (Env.consAnon target Ω').hidden ↔ a ∈ Ω.hidden := fun a => by
    simp only [Env.hidden_consAnon, hhidΩ', target, Value.hidden, List.nil_append]
  have hAres := hwrite.anchors_mem_iff_push (w := target) (place_noShrDeref_envRead hclosed hpl)
    (by simp [Value.anchorList, Value.folds]) (by simp [target, Value.anchorList, Value.folds])
  have hp2T := hp2.wrapPush (E := .loan) (place_noShrDeref_envRead hclosed hpl) hwrite
    (fun e d h => by cases e with | deref | loan | bot | var | cycle | field | ifThenElse => simp_all [Value.childAt])
    (by simp [Value.childAt]) (fun _ _ _ _ _ _ h => by cases h) hHres hAres
  have hkT : Env.SimKitB D Δ Γ (Env.consAnon target Ω') :=
    hkS.wrapPlacePush (place_noShrDeref_envRead hclosed hpl) hwrite
      (Place.noShrDeref_visiblePath hclosed hpl hreal) hHres hAres
      (e₀ := .loan) ⟨fun e c => by cases e with | deref | loan | bot | var | cycle | field | ifThenElse => simp [Value.childAt, eq_comm], rfl⟩
      (fun _ _ _ _ _ _ _ h => by cases h) (fun _ _ _ _ _ _ _ _ h => by cases h)
      (fun e => by cases e with | deref | loan | bot | var | cycle | field | ifThenElse => rfl)
      (fun _ _ _ _ _ _ _ h => by simp [target] at h)
      (fun _ _ _ _ _ _ _ _ h => by simp [target] at h)
  /- The kit of the target (no bridge): the fresh shared loan wraps the place's value in place (the
     place is visible, `Place.noShrDeref_visiblePath`) and the held shared borrow is a leaf
     (`Env.e2Corr_envWrapPlaceHead_w2`). -/
  have hkhT : Env.SimKitH D Δ Γ [target] Ω' :=
    Env.SimKitH.of_relocate hdoS (held := []) (held' := [target]) hkT hHres hAres
      (Env.e2Corr_envWrapPlaceHead_w2 hwrite (Place.noShrDeref_visiblePath hclosed hpl hreal)
        (place_noShrDeref_envRead hclosed hpl)
        (Env.lt_curFrame_length_of_findVarPos (place_noShrDeref_findVarPos hclosed hpl))
        (e₀ := .loan) ⟨fun e c => by cases e with | deref | loan | bot | var | cycle | field | ifThenElse => simp [Value.childAt, eq_comm], rfl⟩
        (fun _ _ _ _ _ h => by cases h)
        (fun S ℓ' α₀ τ_p_0 τ_p' w => Read.no_mutBorrow_of_leaf (fun e => by cases e with | deref | loan | bot | var | cycle | field | ifThenElse => rfl)
          (fun _ _ _ _ _ _ h => by simp [target] at h) S ℓ' α₀ none τ_p_0 τ_p' w)
        (Env.chain_congr_perm hHres hAres))
  have hoFT : (Env.consAnonList [target] Ω').outFrames = (Env.consAnonList [] Ω).outFrames := by
    rw [Env.outFrames_consAnonList, Env.outFrames_consAnonList]
    exact hwrite.outFrames_of_lt_kst
      (Env.lt_curFrame_length_of_findVarPos (place_noShrDeref_findVarPos hclosed hpl))
  refine Env.SimInvariant.PreFlip.toSimB ?_ hvf hkT (hkh := hkhT)
    (hhl := Env.HeldLoansLanded.single_hardFree Value.shrBorrow_not_hardLoanAt)
    (hks := Env.SimKitKS.of_outFramesB hinvK (congrArg Env.bindings hoFT) hHres hAres)
    (hhh := Env.HeldHiddenWf.single hhw (fun a ha => (hHres a).mp ha) (fun a ha => by
      simp only [target, Value.toBC, BC.Ty.lifetimes, Finset.mem_union] at ha
      rcases ha with ha | ha
      · simp [BC.LftVar.freeLifetimes, BC.LftVar.toFree?] at ha
        subst ha
        exact Or.inl (BC.LftCtx.live_sub_lifetimes Γ _ hβ)
      · exact Or.inl (BC.LftCtx.live_sub_lifetimes Γ _
          (BC.Ty.ValidLifetimes.live_of_mem τ_c hal_c ha))))
  refine ⟨⟨by
    simpa [Env.consAnonList, target] using hwfResult,
    fun hm hb => by
      rw [show Env.consAnonList [target] Ω' = Env.consAnon target Ω' from rfl,
        Env.hctx_consAnon_of_hidden_nil (by simp [target, Value.hidden]),
        (EnvWrite.hctx_eq hwrite (place_noShrDeref_envRead hclosed hpl)
          (by simp [Value.folds]))]
      exact (hanon.write_place_shared hclosed hpl hwrite) hm hb,
    (by simpa [Env.consAnonList] using hfrozen'.toOuterFrozen (Env.hctx_frozen_le_of_eq
      ((Env.hctx_consAnon_of_hidden_nil (by simp [target, Value.hidden])).trans
        (EnvWrite.hctx_eq hwrite (place_noShrDeref_envRead hclosed hpl)
          (by simp [Value.folds])))))⟩, ?_,
    heval.borrowDepAcyclic hacyc hwfResult.toWellFormed,
    (by simpa [Env.consAnonList] using hhw'), hselfFresh.1, hselfFresh.2.1, hselfFresh.2.2,
    Env.OuterRevealedCovered.write_place_shared horc hclosed hpl hwrite (fun a => by
      simp only [Env.consAnonList, Env.hidden_consAnon, hhidΩ', target, Value.hidden,
        List.nil_append])
      ((Env.hctx_consAnon_of_hidden_nil (by simp [target, Value.hidden])).trans
        (EnvWrite.hctx_eq hwrite (place_noShrDeref_envRead hclosed hpl) (by simp [Value.folds]))),
    Env.AnchorsContained.writePush (show Env.AnchorsContained Γ Ω from hac)
      (place_noShrDeref_envRead hclosed hpl) hwrite
      ((place_noShrDeref_envRead hclosed hpl).anchorsContained
        (show Env.AnchorsContained Γ Ω from hac))
      (fun _ h => h) trivial (fun a => by
        simp only [Env.hidden_consAnon, Env.consAnonList_nil, hhidΩ', target, Value.hidden,
          List.nil_append]) (List.sublist_append_left _ _).subperm,
          hp2T,
          Env.AnchorsAcyclicW.ofReal (haa.writePush (place_noShrDeref_envRead hclosed hpl) hwrite
            (fun q hq => by simpa [target, Value.anchorList, Value.folds] using hq)),
      Env.FrozenKillSteps2W.ofReal (hf2.rvShrBorrowFresh (β := β) (τ_c := τ_c)
        (place_noShrDeref_envRead hclosed hpl) hwrite (Place.noShrDeref_visiblePath hclosed hpl hreal))⟩
  have hreadPl : EnvRead Ω ⟨i_l, Pi_l⟩ v_a :=
    place_noShrDeref_envRead hclosed hpl
  have hccA : Value.ClosedCycles v_a :=
    Env.ClosedCycles.envRead hclosed hreadPl
      (hpl.noShrDeref_cycleFreePath hclosed)
  have hclosed' : Env.ClosedCycles Ω' :=
    Env.ClosedCycles.envWrite hclosed hwrite
      (Value.ClosedCycles.shrLoan hccA)
      (hpl.noShrDeref_cycleFreePath hclosed)
  exact Env.ClosedCycles.consAnon (w := target) hclosed'
    Value.ClosedCycles.shrBorrow

/-- Place evaluation under a `deref β` capability only checks inclusions `β ≤ α₀`, so it moves
    to any context keeping the inclusions of `β`. -/
theorem PlaceEval.changeCtx_deref {Γ Γ' : BC.LftCtx} {Ω : Env} {β : Lifetime}
    (hle : ∀ {b : Option Lifetime}, BC.LftLe Γ (some β) b → BC.LftLe Γ' (some β) b)
    {π π' : Path} {v v' : Value} {P : Projs} {k : Capa} (hk : k = .deref β)
    (h : PlaceEval Γ Ω π v P k v' π') :
    PlaceEval Γ' Ω π v P k v' π' := by
  induction h with
  | base hP hv => exact .base hP hv
  | ifThenElse hv _ ih => exact .ifThenElse hv (ih hk)
  | derefBox hv hP _ ih => exact .derefBox hv hP (ih hk)
  | derefMutBorrow hv hP hk' _ ih => exact .derefMutBorrow hv hP hk' (ih hk)
  | derefMutBorrowDerefCapa hv hP hk' hγ _ ih =>
      have hγβ := Capa.deref.inj (hk'.symm.trans hk)
      subst hγβ
      exact .derefMutBorrowDerefCapa hv hP hk' (hle hγ) (ih hk)
  | derefPinnedMutBorrow hv hP hk' _ ih =>
      refine .derefPinnedMutBorrow hv hP ?_ (ih hk)
      rcases hk' with hk' | ⟨γ, hk', hγ⟩
      · exact .inl hk'
      · have hγβ := Capa.deref.inj (hk'.symm.trans hk)
        subst hγβ
        exact .inr ⟨γ, hk', hle hγ⟩
  | derefShrBorrow hv hr hk' _ ih =>
      refine .derefShrBorrow hv hr ?_ (ih hk)
      rcases hk' with hk' | ⟨γ, hk', hγ⟩
      · exact .inl hk'
      · have hγβ := Capa.deref.inj (hk'.symm.trans hk)
        subst hγβ
        exact .inr ⟨γ, hk', hle hγ⟩
  | enterSharedLoan hv hk' _ ih => exact .enterSharedLoan hv hk' (ih hk)
  | enterVirtualMutLoan hv hk' _ ih => exact .enterVirtualMutLoan hv hk' (ih hk)
  | enterFakeMutLoan hv _ ih => exact .enterFakeMutLoan hv (ih hk)
  | cyclicMutLoan hv hr _ ih => exact .cyclicMutLoan hv hr (ih hk)
  | enterReservedLoan hv hk' _ ih =>
      refine .enterReservedLoan hv ?_ (ih hk)
      rcases hk' with hk' | hk' | hk' | ⟨γ, hk', hγ⟩
      · exact .inl hk'
      · exact .inr (.inl hk')
      · exact .inr (.inr (.inl hk'))
      · have hγβ := Capa.deref.inj (hk'.symm.trans hk)
        subst hγβ
        exact .inr (.inr (.inr ⟨γ, hk', hle hγ⟩))
  | enterActivatedResLoan hv _ ih => exact .enterActivatedResLoan hv (ih hk)
  | enterActivatedResBorrow hv _ ih => exact .enterActivatedResBorrow hv (ih hk)
  | cyclicResBorrow hv hP hk' hr _ ih =>
      refine .cyclicResBorrow hv hP ?_ hr (ih hk)
      rcases hk' with hk' | hk' | hk' | ⟨γ, hk', hγ⟩
      · exact .inl hk'
      · exact .inr (.inl hk')
      · exact .inr (.inr (.inl hk'))
      · have hγβ := Capa.deref.inj (hk'.symm.trans hk)
        subst hγβ
        exact .inr (.inr (.inr ⟨γ, hk', hle hγ⟩))
  | enterVirtualBottom hv _ ih => exact .enterVirtualBottom hv (ih hk)
  | enterDeadMutBorrow hv _ ih => exact .enterDeadMutBorrow hv (ih hk)
  | enterDeadShrBorrow hv _ ih => exact .enterDeadShrBorrow hv (ih hk)
  | fieldTuple hv hg hP _ ih => exact .fieldTuple hv hg hP (ih hk)
  | fieldAdt hv hg hP _ ih => exact .fieldAdt hv hg hP (ih hk)

/-- Wrapping a value in place in a hidden shared loan keeps `hidden_wf`: the hidden lists, the
    fold anchors and the BC views are unchanged. -/
theorem Env.HiddenWf.hiddenWrap {Γ : LftCtx} {Ω Ω' : Env} {π : Path} {root v_a : Value}
    {ℓ : LoanId} {β : Option Lifetime} (hhw : Env.HiddenWf Γ Ω)
    (hlook : Ω.lookup π.pos = some root) (hread : Read root π.projs v_a)
    (hwrite : EnvWrite Ω π (.shrLoan false ℓ β v_a) Ω') :
    Env.HiddenWf Γ Ω' := by
  cases hwrite with
  | @base old out hlook' hw hΩ =>
      obtain rfl : old = root := Option.some.inj (hlook'.symm.trans hlook)
      obtain ⟨⟨b, w₀⟩, hget, heq⟩ := Option.map_eq_some_iff.mp hlook
      change w₀ = old at heq
      subst w₀ hΩ
      have hhid : out.hidden = old.hidden :=
        hw.hidden_eq (fun r hr => by rw [Read.det hr hread]; simp only [Value.hidden])
      have hto : out.toBC = old.toBC := hw.toBC_congr hread (by simp only [Value.toBC])
      have hanc : out.AnchorsHidden :=
        Write.anchorsHidden_of_read hw (fun r hr ha => by
            rw [Read.det hr hread] at ha
            exact ha)
          (hhw.2.2.2 _ _ (List.mem_of_getElem? hget))
      refine (hhw.update hget (hhid ▸ List.Perm.refl _) hanc (fun x hb => ?_)).2
      rw [hto]
      subst hb
      exact hhw.2.2.1 x old (List.mem_of_getElem? hget)


/-- Wrapping a value in a hidden shared loan keeps `outer_revealed_covered`: the inserted node
    `SL(false, ℓ, β, v_a)` has `v_a` as its only child, is not a typed container, has no hard
    initial lifetime and the BC view of `v_a` (`Env.OuterRevealedCovered.insert_hctx`). -/
theorem Env.OuterRevealedCovered.hiddenWrap {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx}
    {Ω Ω' : Env} {π : Path} {root v_a : Value} {ℓ : LoanId} {β : Lifetime}
    (h : Env.OuterRevealedCovered D Δ Γ Ω) (hlook : Ω.lookup π.pos = some root)
    (hpath : HiddenWrapPath root π.projs v_a)
    (hwrite : EnvWrite Ω π (.shrLoan false ℓ (some β) v_a) Ω') :
    Env.OuterRevealedCovered D Δ Γ Ω' := by
  have hr := hpath.read
  have hhid : Ω'.hidden = Ω.hidden :=
    EnvWrite.hidden_eq hwrite (.base hlook hr) (by simp only [Value.hidden])
  have hW : Env.hctx Γ Ω' = Env.hctx Γ Ω :=
    id (EnvWrite.hctx_eq hwrite (.base hlook hr) (by simp only [Value.folds]))
  obtain ⟨hl', hwr, rfl⟩ := hwrite
  rename_i root₀ root'
  have hroot : root₀ = root := Option.some.inj (hl'.symm.trans hlook)
  subst hroot
  refine h.insert_hctx hlook hr hwr (e₀ := .loan) (fun e c hc => ?_) rfl
    (by simp [Value.IsContentContainer]) (by simp [Value.hardInitLfts]) (by simp [Value.toBC])
    (fun a => by rw [hhid]) hW
  cases e with
  | loan =>
      simp only [Value.childAt, Option.some.injEq] at hc
      exact ⟨rfl, hc.symm⟩
  | _ => simp [Value.childAt] at hc

theorem rvShrBorrowBorrow_sim {Δ : TyVarCtx} {Γ : LftCtx} {Ω : Env} {p : BC.Place}
    {P : BC.Projs} {α β : Lifetime} {τ_l τ_a τ_c : BC.Ty}
    {π_b : BC.Path} {Pi : BC.PathElems}
    (hinv : Env.SimInvariant D Δ Γ [] Ω)
    (hacc : BC.Env.PlaceProj Γ Ω.toBC p .immut
      (.shrBorrow (some α) τ_l) π_b)
    (hβ : LftLive Γ β) (hαβ : LftGe Γ (some α) (some β))
    (hproj : BC.Ty.PlaceProj Γ τ_l P (.deref β) τ_a Pi)
    (hss : BC.SharedSubtype D Δ.toBC Γ τ_a τ_c)
    (hal_c : BC.Ty.ValidLifetimes Γ τ_c) :
    RvSim D Δ Γ Ω (.shrBorrow (p ++ .deref :: P))
      (.shrBorrow (some β) τ_c) Ω.toBC := by
  have hinv₀ := hinv
  have hf2 : Env.FrozenKillStepsHeld2 D Δ Γ 0 Ω := hinv.fks2
  obtain ⟨⟨hwfHeld, hanon, hfrozen⟩, hclosed, hacyc, hhwHeld, hpin, hlinks, hfks, horc, hac⟩ := hinv
  replace hfrozen := hfrozen.stored
  have hhw : Env.HiddenWf Γ Ω := by simpa [Env.consAnonList] using hhwHeld
  have hwf : Env.WellFormedAndLive D Δ Γ Ω := by
    simpa [Env.consAnonList] using hwfHeld
  have hX : ∀ x ∈ Ω.hidden, x ∉ Γ.live := hhw.not_live
  have hβX : ∀ a, some β = some a → a ∉ Ω.hidden := fun a ha hm => by
    cases ha
    exact hX _ hm hβ
  obtain ⟨v, π₀, ρ₀, hpl₀, hrel₀, hread₀, -⟩ :=
    access_shared_hctx hwf hhw hacyc hacc
  have halAccess := access_toBC_allLive hwf hhw hacc
  have hαlive : LftLive Γ α := BC.LftValidV_free.mp halAccess.unfoldStep.1
  obtain ⟨ℓ, α₀, τ₀, currentα, τ_b, π_b', ρ_b, π_l, vis, γ, v_l,
      hpl, -, hα₀α, -, hloan, hγα, hrel_l⟩ :=
    Place.normalize_sharedBorrow_hctx hwf hX hacyc hpl₀ hrel₀ hαlive
  have hαβH : LftGe (Env.hctx Γ Ω) (some α) (some β) := BC.LftLe.hctx_of_not_hidden hX hαβ hβX
  have hγβH : LftGe (Env.hctx Γ Ω) γ (some β) :=
    BC.LftLe.trans hαβH hγα
  have hread_l :
      EnvRead Ω (π_l ++ [PathElem.loan]) v_l :=
    hloan.append
      (Read.shrLoan rfl rfl (Read.base rfl rfl))
  have hτlX : ∀ x ∈ Ω.hidden, x ∉ τ_l.lifetimes := fun x hx hm =>
    hX x hx (BC.Ty.lifetimes_allLive halAccess.unfoldStep.2 x hm)
  obtain ⟨v_out, π', hpe, hrel_out, -⟩ :=
    placeEval_shared_subtype_hctx hwf hacyc
      (BC.Access.hctx hX hproj hτlX (fun b hb hm => by cases hb; exact hX _ hm hβ))
      (.deref β rfl rfl) v_l hrel_l (π_l ++ [PathElem.loan]) (π_l ++ [PathElem.loan])
      (BC.Ty.ValidLifetimes.hctx halAccess.unfoldStep.2) hread_l
  obtain ⟨Α_out, hwf_out⟩ :=
    hwf.wellFormed_of_envRead_hctx
      (hpe.envRead_output hread_l).choose_spec
  have hwτa := hrel_out.wellFormedWF hwf.declsWf hwf_out
  have hcτc : τ_c.Closed :=
    (BorrowCheck.BC.SharedSubtype.closed_iff hwf.declsWf hss).mp (BC.Ty.WellFormed.closed _ hwτa)
  have hrel_c :=
    SharedSubtypeVT.trans hwf.declsWf hwf_out hrel_out
      (BC.SharedSubtype.hctx_hidden hwf.declsWf
        (fun x hx ha => hX x hx (BC.Ty.lifetimes_allLive halAccess.unfoldStep.2 x
          (BC.Access.lifetimes_subset hproj ha)))
        (fun x hx ha => hX x hx (BC.Ty.lifetimes_allLive hal_c x ha))
        hwτa.toL (BC.Ty.WellFormed.closed _ hwτa) hcτc hss)
  obtain ⟨Ω₁, v_out₁, henl, hinv₁, hΩ₁, hres, herase⟩ :=
    hpe.enlargeWalk hβ rfl rfl (Env.CyclicSetsEq.refl Ω) hinv₀ rfl
      (hiddenWrapSite_enterLoan_read hwf (BC.LftLive.hctx hβ) hloan hγβH)
  have hvf₁ : Env.VarPayloadsFrozen Γ Ω₁ := by simpa [Env.consAnonList] using hinv₁.varFrozen
  have hwf₁ := hinv₁.wellFormedAndLive
  have haa₁ : Env.AnchorsAcyclic Ω₁ := by simpa [Env.consAnonList] using hinv₁.anchorsAcyclic.real
  have hp2₁ : Env.HiddenPinned2W Γ Ω₁ := hinv₁.hiddenPinned2
  have hagree₁ := hwf₁.toWellFormed.cyclicSetsAgree
  have hk₁ : Env.SimKitB D Δ Γ Ω₁ := hinv₁.kitB
  have hdo₁ : Env.OuterProtForms D Δ Γ Ω₁ := by
    simpa [Env.consAnonList] using hinv₁.outerProtForms
  have hinv₁c := hinv₁
  obtain ⟨⟨-, hanon₁, hfrozen₁⟩, hclosed₁, -, hhw₁Held, hpin₁Held⟩ := hinv₁
  replace hfrozen₁ := hfrozen₁.stored
  have hhw₁ : Env.HiddenWf Γ Ω₁ := by simpa [Env.consAnonList] using hhw₁Held
  have hleH : BC.Ctx.Le (Env.hctx Γ Ω) (Env.hctx Γ Ω₁) := by
    rw [hΩ₁.hctx]
    exact Env.hctx_le_hctx Γ Ω
  obtain ⟨b₁, hpl₁, hb₁⟩ := hpl.cyclicSetsEq hΩ₁ hagree₁
  have hb₁' := Value.eq_shrBorrow_of_eraseCyclicSets hb₁.symm
  subst hb₁'
  obtain ⟨x, hx, hxe⟩ := hloan.cyclicSetsEq hΩ₁
  obtain ⟨u_l, rfl, hu_l⟩ := Value.eq_shrLoan_of_eraseCyclicSets hxe.symm
  obtain ⟨v_a, hpe₁, -⟩ := hpe.cyclicSetsEq hΩ₁ hagree₁
    (hx.append (Read.shrLoan rfl rfl (Read.base rfl rfl))) hu_l.symm
  rw [← (hΩ₁.hctx Γ)] at hpe₁
  have hrel_c₁ : SharedSubtypeVT D Δ (Env.hctx Γ Ω) v_out₁ τ_c :=
    SharedSubtypeVT.of_eraseCyclicSets hrel_c herase.symm
  obtain ⟨root, hlook, hpath, hjust⟩ := hres
  rw [← hΩ₁.hctx Γ] at hjust
  have hva : v_a = v_out₁ :=
    EnvRead.det (hpe₁.read_endpoint (hx.append (Read.shrLoan rfl rfl (Read.base rfl rfl))))
      (EnvRead.base hlook hpath.read)
  subst hva
  have hread_a : EnvRead Ω₁ π' v_a := EnvRead.base hlook hpath.read
  obtain ⟨ℓ', hfresh⟩ := exists_freshLoanSet Ω₁.loanSet
  have hfreshΩ : Ω₁.FreshLoan ℓ' := fun hmem =>
    hfresh (by simpa [Env.loanSet] using hmem)
  obtain ⟨out, hw⟩ := read_write_exists hpath.read (.shrLoan false ℓ' (some β) v_a)
  have hwrite : EnvWrite Ω₁ π' (.shrLoan false ℓ' (some β) v_a)
      (Ω₁.update π'.pos out) := .base hlook hw rfl
  have hclosed₁' : Env.ClosedCycles Ω₁ := by
    simpa [Env.consAnonList] using hclosed₁
  obtain ⟨hwf', hanon', hfrozen', hclosed', hto⟩ :=
    hiddenWrap_preserves hwf₁ hanon₁ hfrozen₁ hclosed₁' hlook hpath hjust hβ hfreshΩ hwrite
  have hhw' : Env.HiddenWf Γ (Ω₁.update π'.pos out) :=
    hhw₁.hiddenWrap hlook hpath.read hwrite
  have hhidΩ' : (Ω₁.update π'.pos out).hidden = Ω₁.hidden :=
    EnvWrite.hidden_eq hwrite hread_a (by simp only [Value.hidden])
  let target := Value.shrBorrow ℓ' β τ_c (some β) τ_c
  have hwfτc : BC.Ty.WellFormed D Δ.toBC τ_c :=
    hrel_c.wellFormedWF hwf.declsWf hwf_out
  have hβE : LftLive (Env.hctx Γ (Ω₁.update π'.pos out)) β :=
    BC.LftLive.hctx hβ
  have hwfTarget : target.WellFormed D Δ (Env.hctx Γ (Ω₁.update π'.pos out)) ∅ :=
    ⟨BC.LftLe.refl, BC.SubtypeM.refl, hwfτc, hwfτc⟩
  have halTarget : target.AllValidLifetimes (Env.hctx Γ (Ω₁.update π'.pos out)) :=
    have hal_cE : τ_c.ValidLifetimes (Env.hctx Γ (Ω₁.update π'.pos out)) :=
      BC.Ty.ValidLifetimes.hctx hal_c
    ⟨hβE, hal_cE, BC.LftValid_some.mpr hβE, hal_cE⟩
  have hrelE : SharedSubtypeVT D Δ (Env.hctx Γ (Ω₁.update π'.pos out)) v_a τ_c := by
    rw [(EnvWrite.hctx_eq hwrite hread_a (by simp [Value.folds])),
      (hΩ₁.hctx Γ)]
    exact hrel_c₁
  have hwfResult :
      Env.WellFormedAndLive D Δ Γ (Env.consAnon target (Ω₁.update π'.pos out)) :=
    wf_consAnon_shrBorrow_existing hwf' hwfTarget halTarget
      ⟨π', false, some β, v_a, hwrite.read_written, BC.LftLe.refl, hrelE⟩
  have heval : EvalRv D Δ Γ Ω (.shrBorrow (p ++ .deref :: P)) target
      (Ω₁.update π'.pos out) :=
    .shrBorrowBorrow rfl henl hpl₁ hx hβ (hleH.lftLe (BC.LftLe.trans hαβH hα₀α))
      (hpe₁.mono (Env.hctx_le_hctx Γ Ω₁)) (hrel_c₁.mono hleH) hal_c hfreshΩ hwrite rfl
  have hfrozenT : Env.OuterFramesFrozen (Env.hctx Γ Ω₁)
      (Env.consAnon target (Ω₁.update π'.pos out)) :=
    hfrozen'.of_outFrames (fun q hq => by
      rwa [show (Env.consAnon target (Ω₁.update π'.pos out)).outFrames =
          (Ω₁.update π'.pos out).outFrames from
        Env.outFrames_consAnonList [target] _] at hq)
  refine ⟨_, target, heval, ?_, hto.trans hΩ₁.toBC.symm,
    (by simp only [target, Value.toBC]; rfl)⟩
  have hHres : ∀ a, a ∈ (Env.consAnon target (Ω₁.update π'.pos out)).hidden ↔ a ∈ Ω₁.hidden :=
    fun a => by simp only [Env.hidden_consAnon, hhidΩ', target, Value.hidden, List.nil_append]
  have hAres := hwrite.anchors_mem_iff_push (w := target) hread_a
    (by simp [Value.anchorList, Value.folds]) (by simp [target, Value.anchorList, Value.folds])
  have hkT : Env.SimKitB D Δ Γ (Env.consAnon target (Ω₁.update π'.pos out)) :=
    Env.SimKitB.hiddenWrapPush ℓ' (some β) hk₁ hread_a hwrite hHres hAres
      (fun e => by cases e with | deref | loan | bot | var | cycle | field | ifThenElse => rfl)
      (fun _ _ _ _ _ _ _ h => by simp [target] at h)
      (fun _ _ _ _ _ _ _ _ h => by simp [target] at h)
  /- The kill-step kit: the wrapped binding reads back (`Value.OuterBackLS.hiddenWrap`), then the
     plain target is pushed. -/
  have hks : Env.SimKitKS D Δ Γ [target] (Ω₁.update π'.pos out) := by
    obtain ⟨⟨bW, rW⟩, hgetW, hrW⟩ := Option.map_eq_some_iff.mp hlook
    simp only at hrW
    subst hrW
    exact (Env.SimKitKS.update_of_backLS hinv₁c hgetW (fun a => by rw [hhidΩ'])
      (hwrite.anchors_mem_iff hread_a (by simp [Value.anchorList, Value.folds]))
      (Value.OuterBackLS.hiddenWrap hw hpath.read)).push_kst (by simp [target, Value.hidden])
  refine Env.SimInvariant.PreFlip.toSimO
      (hhl := Env.HeldLoansLanded.single_hardFree Value.shrBorrow_not_hardLoanAt)
      (hdo := Env.OuterProtForms.hiddenWrapPush hdo₁ hlook
      hpath.read hw hHres hAres) (hks := hks) (hvf := by
    simpa [Env.consAnonList] using
      (hvf₁.write_stable hwf₁.toWellFormed hread_a hwrite (by simp [Call.varPayloads])
        fun hv hrd hwr => hv.write hrd hwr fun hf => ⟨Or.inl rfl, hf⟩).consAnon
        (v := target) (by simp [target, Call.varPayloads])) (hk := hkT)
    (hhh := Env.HeldHiddenWf.single hhw₁ (fun a ha => (hHres a).mp ha) (fun a ha => by
      simp only [target, Value.toBC, BC.Ty.lifetimes, Finset.mem_union] at ha
      rcases ha with ha | ha
      · simp [BC.LftVar.freeLifetimes, BC.LftVar.toFree?] at ha
        subst ha
        exact Or.inl (BC.LftCtx.live_sub_lifetimes Γ _ hβ)
      · exact Or.inl (BC.LftCtx.live_sub_lifetimes Γ _
          (BC.Ty.ValidLifetimes.live_of_mem τ_c hal_c ha)))) ?_
  exact ⟨⟨by simpa [Env.consAnonList, target] using hwfResult,
      fun hm hb => by
        rw [show Env.consAnonList [target] (Ω₁.update π'.pos out) =
            Env.consAnon target (Ω₁.update π'.pos out) from rfl,
          Env.hctx_consAnon_of_hidden_nil (by simp [target, Value.hidden]),
          (EnvWrite.hctx_eq hwrite hread_a (by simp [Value.folds]))]
        exact hanon' hm hb,
      by simpa [Env.consAnonList] using hfrozenT.toOuterFrozen (Env.hctx_frozen_le_of_eq
        ((Env.hctx_consAnon_of_hidden_nil (by simp [target, Value.hidden])).trans
          (EnvWrite.hctx_eq hwrite (.base hlook hpath.read) (by simp [Value.folds]))))⟩,
    Env.ClosedCycles.consAnon (w := target) hclosed' Value.ClosedCycles.shrBorrow,
    heval.borrowDepAcyclic hacyc hwfResult.toWellFormed,
    by simpa [Env.consAnonList] using hhw'.consAnon (v := target) rfl trivial,
    (Env.selfrefFields_rvShrBorrowHidden hread_a hwrite
      ⟨Env.HiddenPinned.of_cyclicSetsEq hpin hΩ₁, Env.PinnedLinks.of_cyclicSetsEq hlinks hΩ₁,
        Env.FrozenKillStepsHeld.of_cyclicSetsEq_nil hfks hΩ₁⟩).1,
    (Env.selfrefFields_rvShrBorrowHidden hread_a hwrite
      ⟨Env.HiddenPinned.of_cyclicSetsEq hpin hΩ₁, Env.PinnedLinks.of_cyclicSetsEq hlinks hΩ₁,
        Env.FrozenKillStepsHeld.of_cyclicSetsEq_nil hfks hΩ₁⟩).2.1,
    (Env.selfrefFields_rvShrBorrowHidden hread_a hwrite
      ⟨Env.HiddenPinned.of_cyclicSetsEq hpin hΩ₁, Env.PinnedLinks.of_cyclicSetsEq hlinks hΩ₁,
        Env.FrozenKillStepsHeld.of_cyclicSetsEq_nil hfks hΩ₁⟩).2.2,
    (Env.OuterRevealedCovered.hiddenWrap (horc.of_cyclicSetsEq hΩ₁) hlook hpath hwrite).consAnonList
      (held := []) (held' := [target]) (Ω' := Ω₁.update π'.pos out) (fun q hq => hq)
      (fun a => by
        rw [show Env.consAnonList [target] (Ω₁.update π'.pos out) =
          Env.consAnon target (Ω₁.update π'.pos out) from rfl, Env.hidden_consAnon]
        exact Iff.rfl)
      (by
        rw [show Env.consAnonList [target] (Ω₁.update π'.pos out) =
          Env.consAnon target (Ω₁.update π'.pos out) from rfl,
          Env.hctx_consAnon_of_hidden_nil (by simp [target, Value.hidden]),
          Env.consAnonList_nil]
        rfl),
    (Env.AnchorsContained.envWrite
      (Env.AnchorsContained.of_cyclicSetsEq (show Env.AnchorsContained Γ Ω from hac) hΩ₁)
      hwrite (.base hlook hpath.read) (fun a => by
        rw [EnvWrite.hidden_eq hwrite (.base hlook hpath.read) (by simp only [Value.hidden])])
      (List.Subperm.refl _)
      ((EnvRead.base hlook hpath.read).anchorsContained
        (Env.AnchorsContained.of_cyclicSetsEq (show Env.AnchorsContained Γ Ω from hac) hΩ₁))
      (fun _ h => h)).consAnon (v := target) rfl trivial,
      hp2₁.wrapPush (E := .loan) hread_a hwrite
        (fun e d h => by cases e with | deref | loan | bot | var | cycle | field | ifThenElse => simp_all [Value.childAt])
        (by simp [Value.childAt]) (fun _ _ _ _ _ _ h => by cases h)
        (fun a => by simp only [Env.hidden_consAnon, Env.consAnonList_nil, hhidΩ', target,
          Value.hidden, List.nil_append])
        (hwrite.anchors_mem_iff_push hread_a (by simp [Value.anchorList, Value.folds])
          (by simp [target, Value.anchorList, Value.folds])),
      Env.AnchorsAcyclicW.ofReal (haa₁.writePush hread_a hwrite
        (fun q hq => by simpa [target, Value.anchorList, Value.folds] using hq)),
      Env.FrozenKillSteps2W.ofReal ((hf2.of_cyclicSetsEq_nil hΩ₁).rvShrBorrowHidden hread_a hwrite)⟩

theorem rvShrBorrowLoan_sim {Δ : TyVarCtx} {Γ : LftCtx} {Ω : Env} {p : BC.Place}
    {P : BC.Projs} {α β : Lifetime} {τ_l τ_a τ_c : BC.Ty}
    {π : BC.Path} {Pi : BC.PathElems}
    (hinv : Env.SimInvariant D Δ Γ [] Ω)
    (hacc : BC.Env.PlaceProj Γ Ω.toBC p .noDerefShr
      (.shrLoan (some α) τ_l) π)
    (hβ : LftLive Γ β) (hαβ : LftGe Γ (some α) (some β))
    (hproj : BC.Ty.PlaceProj Γ τ_l P (.deref β) τ_a Pi)
    (hss : BC.SharedSubtype D Δ.toBC Γ τ_a τ_c)
    (hal_c : BC.Ty.ValidLifetimes Γ τ_c) :
    RvSim D Δ Γ Ω (.shrBorrow (p ++ P))
      (.shrBorrow (some β) τ_c) Ω.toBC := by
  have hinv₀ := hinv
  have hf2 : Env.FrozenKillStepsHeld2 D Δ Γ 0 Ω := hinv.fks2
  obtain ⟨⟨hwfHeld, hanon, hfrozen⟩, hclosed, hacyc, hhwHeld, hpin, hlinks, hfks, horc, hac⟩ := hinv
  replace hfrozen := hfrozen.stored
  have hhw : Env.HiddenWf Γ Ω := by simpa [Env.consAnonList] using hhwHeld
  have hwf : Env.WellFormedAndLive D Δ Γ Ω := by
    simpa [Env.consAnonList] using hwfHeld
  obtain ⟨i, Pi_p⟩ := π
  obtain ⟨v, i_l, Pi_l, hpl, hto, hal, -, hreal, hnh⟩ :=
    BorrowCheck.LLBCA.access_toBC_noShrDeref hwf hhw hclosed hacc
  have hEl : EnvRead Ω ⟨i_l, Pi_l⟩ v :=
    place_noShrDeref_envRead hclosed hpl
  have hncl :
      PathElem.cycle ∉ (⟨i_l, Pi_l⟩ : Path).projs := by
    cases hEl with
    | base hlook _ => exact (hreal _ hlook).cycle_not_mem
  obtain ⟨Α_v, hwf_v⟩ := hwf.wellFormed_of_envRead_hctx hEl
  obtain ⟨ℓ, v_l, rfl, hto_l⟩ :=
    (toBC_shrLoan_inv (α := some α) hwf_v.fnPtrShaped hto).resolve_right
      (fun hhidden => by
        rcases hhidden with hmut | hcyc | ⟨ℓ_h, α_h, w_h, hv_h, -⟩ | hr
        · exact hiddenLoan_absurd hclosed hncl hEl
            hwf_v (hwf.allLive_read_hctx hEl) (Or.inl hmut)
        · exact hiddenLoan_absurd hclosed hncl hEl
            hwf_v (hwf.allLive_read_hctx hEl) (Or.inr hcyc)
        · exact hnh ℓ_h α_h w_h hv_h
        · exact hr.not_plain hwf_v (hwf.allLive_read_hctx hEl) trivial)
  have halAccess : BC.Ty.ValidLifetimes Γ (.shrLoan (some α) τ_l) :=
    access_toBC_allLive hwf hhw hacc
  have hread_l :
      EnvRead Ω ((⟨i_l, Pi_l⟩ : Path) ++ [PathElem.loan]) v_l :=
    hEl.append (Read.shrLoan rfl rfl (Read.base rfl rfl))
  obtain ⟨Α_l, hwf_vl⟩ := hwf.wellFormed_of_envRead_hctx hread_l
  have hrel_l : SharedSubtypeVT D Δ (Env.hctx Γ Ω) v_l τ_l := by
    rw [← hto_l]
    exact hwf_vl.shared_toBC hwf.declsWf
  have hX : ∀ x ∈ Ω.hidden, x ∉ Γ.live := hhw.not_live
  have hβX : ∀ a, some β = some a → a ∉ Ω.hidden := fun a ha hm => by
    cases ha
    exact hX _ hm hβ
  have hτlX : ∀ x ∈ Ω.hidden, x ∉ τ_l.lifetimes := fun x hx hm =>
    hX x hx (BC.Ty.lifetimes_allLive halAccess.unfoldStep.2 x hm)
  obtain ⟨v_out, π', hpe, hrel_out, -⟩ :=
    placeEval_shared_subtype_hctx hwf hacyc
      (BC.Access.hctx hX hproj hτlX (fun b hb hm => by cases hb; exact hX _ hm hβ))
      (.deref β rfl rfl) v_l hrel_l
      ((⟨i_l, Pi_l⟩ : Path) ++ [PathElem.loan])
      ((⟨i_l, Pi_l⟩ : Path) ++ [PathElem.loan])
      (BC.Ty.ValidLifetimes.hctx halAccess.unfoldStep.2) hread_l
  obtain ⟨Α_out, hwf_out⟩ :=
    hwf.wellFormed_of_envRead_hctx
      (hpe.envRead_output hread_l).choose_spec
  have hwτa := hrel_out.wellFormedWF hwf.declsWf hwf_out
  have hcτc : τ_c.Closed :=
    (BorrowCheck.BC.SharedSubtype.closed_iff hwf.declsWf hss).mp (BC.Ty.WellFormed.closed _ hwτa)
  have hrel_c :=
    SharedSubtypeVT.trans hwf.declsWf hwf_out hrel_out
      (BC.SharedSubtype.hctx_hidden hwf.declsWf
        (fun x hx ha => hX x hx (BC.Ty.lifetimes_allLive halAccess.unfoldStep.2 x
          (BC.Access.lifetimes_subset hproj ha)))
        (fun x hx ha => hX x hx (BC.Ty.lifetimes_allLive hal_c x ha))
        hwτa.toL (BC.Ty.WellFormed.closed _ hwτa) hcτc hss)
  obtain ⟨Ω₁, v_out₁, henl, hinv₁, hΩ₁, hres, herase⟩ :=
    hpe.enlargeWalk hβ rfl rfl (Env.CyclicSetsEq.refl Ω) hinv₀ rfl
      (hiddenWrapSite_enterLoan_read hwf (BC.LftLive.hctx hβ) hEl
        (BC.LftLe.hctx_of_not_hidden hX hαβ hβX))
  have hvf₁ : Env.VarPayloadsFrozen Γ Ω₁ := by simpa [Env.consAnonList] using hinv₁.varFrozen
  have hwf₁ := hinv₁.wellFormedAndLive
  have haa₁ : Env.AnchorsAcyclic Ω₁ := by simpa [Env.consAnonList] using hinv₁.anchorsAcyclic.real
  have hp2₁ : Env.HiddenPinned2W Γ Ω₁ := hinv₁.hiddenPinned2
  have hagree₁ := hwf₁.toWellFormed.cyclicSetsAgree
  have hk₁ : Env.SimKitB D Δ Γ Ω₁ := hinv₁.kitB
  have hdo₁ : Env.OuterProtForms D Δ Γ Ω₁ := by
    simpa [Env.consAnonList] using hinv₁.outerProtForms
  have hinv₁c := hinv₁
  obtain ⟨⟨-, hanon₁, hfrozen₁⟩, hclosed₁, -, hhw₁Held, hpin₁Held⟩ := hinv₁
  replace hfrozen₁ := hfrozen₁.stored
  have hhw₁ : Env.HiddenWf Γ Ω₁ := by simpa [Env.consAnonList] using hhw₁Held
  have hleH : BC.Ctx.Le (Env.hctx Γ Ω) (Env.hctx Γ Ω₁) := by
    rw [hΩ₁.hctx]
    exact Env.hctx_le_hctx Γ Ω
  obtain ⟨x, hpl₁, hxe⟩ := hpl.cyclicSetsEq hΩ₁ hagree₁
  obtain ⟨u_l, rfl, hu_l⟩ := Value.eq_shrLoan_of_eraseCyclicSets hxe.symm
  have hclosed₁' : Env.ClosedCycles Ω₁ := by
    simpa [Env.consAnonList] using hclosed₁
  have hx : EnvRead Ω₁ ⟨i_l, Pi_l⟩ (.shrLoan true ℓ (some α) u_l) :=
    place_noShrDeref_envRead hclosed₁' hpl₁
  obtain ⟨v_a, hpe₁, -⟩ := hpe.cyclicSetsEq hΩ₁ hagree₁
    (hx.append (Read.shrLoan rfl rfl (Read.base rfl rfl))) hu_l.symm
  rw [← (hΩ₁.hctx Γ)] at hpe₁
  have hrel_c₁ : SharedSubtypeVT D Δ (Env.hctx Γ Ω) v_out₁ τ_c :=
    SharedSubtypeVT.of_eraseCyclicSets hrel_c herase.symm
  obtain ⟨root, hlook, hpath, hjust⟩ := hres
  rw [← hΩ₁.hctx Γ] at hjust
  have hva : v_a = v_out₁ :=
    EnvRead.det (hpe₁.read_endpoint (hx.append (Read.shrLoan rfl rfl (Read.base rfl rfl))))
      (EnvRead.base hlook hpath.read)
  subst hva
  have hread_a : EnvRead Ω₁ π' v_a := EnvRead.base hlook hpath.read
  obtain ⟨ℓ', hfresh⟩ := exists_freshLoanSet Ω₁.loanSet
  have hfreshΩ : Ω₁.FreshLoan ℓ' := fun hmem =>
    hfresh (by simpa [Env.loanSet] using hmem)
  obtain ⟨out, hw⟩ := read_write_exists hpath.read (.shrLoan false ℓ' (some β) v_a)
  have hwrite : EnvWrite Ω₁ π' (.shrLoan false ℓ' (some β) v_a)
      (Ω₁.update π'.pos out) := .base hlook hw rfl
  obtain ⟨hwf', hanon', hfrozen', hclosed', hto'⟩ :=
    hiddenWrap_preserves hwf₁ hanon₁ hfrozen₁ hclosed₁' hlook hpath hjust hβ hfreshΩ hwrite
  have hhw' : Env.HiddenWf Γ (Ω₁.update π'.pos out) :=
    hhw₁.hiddenWrap hlook hpath.read hwrite
  have hhidΩ' : (Ω₁.update π'.pos out).hidden = Ω₁.hidden :=
    EnvWrite.hidden_eq hwrite hread_a (by simp only [Value.hidden])
  let target := Value.shrBorrow ℓ' β τ_c (some β) τ_c
  have hwfτc : BC.Ty.WellFormed D Δ.toBC τ_c :=
    hrel_c.wellFormedWF hwf.declsWf hwf_out
  have hβE : LftLive (Env.hctx Γ (Ω₁.update π'.pos out)) β :=
    BC.LftLive.hctx hβ
  have hwtTarget : target.WellFormed D Δ (Env.hctx Γ (Ω₁.update π'.pos out)) ∅ :=
    ⟨.refl, .refl, hwfτc, hwfτc⟩
  have halTarget : target.AllValidLifetimes (Env.hctx Γ (Ω₁.update π'.pos out)) :=
    have hal_cE : τ_c.ValidLifetimes (Env.hctx Γ (Ω₁.update π'.pos out)) :=
      BC.Ty.ValidLifetimes.hctx hal_c
    ⟨hβE, hal_cE, BC.LftValid_some.mpr hβE, hal_cE⟩
  have hrelE : SharedSubtypeVT D Δ (Env.hctx Γ (Ω₁.update π'.pos out)) v_a τ_c := by
    rw [(EnvWrite.hctx_eq hwrite hread_a (by simp [Value.folds])),
      (hΩ₁.hctx Γ)]
    exact hrel_c₁
  have hwfResult :
      Env.WellFormedAndLive D Δ Γ (Env.consAnon target (Ω₁.update π'.pos out)) :=
    wf_consAnon_shrBorrow_existing hwf' hwtTarget halTarget
      ⟨π', false, some β, v_a, hwrite.read_written, BC.LftLe.refl, hrelE⟩
  have heval : EvalRv D Δ Γ Ω (.shrBorrow (p ++ P)) target (Ω₁.update π'.pos out) :=
    .shrBorrowLoan rfl henl hpl₁ hβ hαβ (hpe₁.mono (Env.hctx_le_hctx Γ Ω₁))
      (hrel_c₁.mono hleH) hal_c hfreshΩ hwrite rfl
  have hfrozenT : Env.OuterFramesFrozen (Env.hctx Γ Ω₁)
      (Env.consAnon target (Ω₁.update π'.pos out)) :=
    hfrozen'.of_outFrames (fun q hq => by
      rwa [show (Env.consAnon target (Ω₁.update π'.pos out)).outFrames =
          (Ω₁.update π'.pos out).outFrames from
        Env.outFrames_consAnonList [target] _] at hq)
  refine ⟨_, target, heval, ?_, hto'.trans hΩ₁.toBC.symm,
    (by simp only [target, Value.toBC]; rfl)⟩
  have hHres : ∀ a, a ∈ (Env.consAnon target (Ω₁.update π'.pos out)).hidden ↔ a ∈ Ω₁.hidden :=
    fun a => by simp only [Env.hidden_consAnon, hhidΩ', target, Value.hidden, List.nil_append]
  have hAres := hwrite.anchors_mem_iff_push (w := target) hread_a
    (by simp [Value.anchorList, Value.folds]) (by simp [target, Value.anchorList, Value.folds])
  have hkT : Env.SimKitB D Δ Γ (Env.consAnon target (Ω₁.update π'.pos out)) :=
    Env.SimKitB.hiddenWrapPush ℓ' (some β) hk₁ hread_a hwrite hHres hAres
      (fun e => by cases e with | deref | loan | bot | var | cycle | field | ifThenElse => rfl)
      (fun _ _ _ _ _ _ _ h => by simp [target] at h)
      (fun _ _ _ _ _ _ _ _ h => by simp [target] at h)
  /- The kill-step kit: the wrapped binding reads back (`Value.OuterBackLS.hiddenWrap`), then the
     plain target is pushed. -/
  have hks : Env.SimKitKS D Δ Γ [target] (Ω₁.update π'.pos out) := by
    obtain ⟨⟨bW, rW⟩, hgetW, hrW⟩ := Option.map_eq_some_iff.mp hlook
    simp only at hrW
    subst hrW
    exact (Env.SimKitKS.update_of_backLS hinv₁c hgetW (fun a => by rw [hhidΩ'])
      (hwrite.anchors_mem_iff hread_a (by simp [Value.anchorList, Value.folds]))
      (Value.OuterBackLS.hiddenWrap hw hpath.read)).push_kst (by simp [target, Value.hidden])
  refine Env.SimInvariant.PreFlip.toSimO
      (hhl := Env.HeldLoansLanded.single_hardFree Value.shrBorrow_not_hardLoanAt)
      (hdo := Env.OuterProtForms.hiddenWrapPush hdo₁ hlook
      hpath.read hw hHres hAres) (hks := hks) (hvf := by
    simpa [Env.consAnonList] using
      (hvf₁.write_stable hwf₁.toWellFormed hread_a hwrite (by simp [Call.varPayloads])
        fun hv hrd hwr => hv.write hrd hwr fun hf => ⟨Or.inl rfl, hf⟩).consAnon
        (v := target) (by simp [target, Call.varPayloads])) (hk := hkT)
    (hhh := Env.HeldHiddenWf.single hhw₁ (fun a ha => (hHres a).mp ha) (fun a ha => by
      simp only [target, Value.toBC, BC.Ty.lifetimes, Finset.mem_union] at ha
      rcases ha with ha | ha
      · simp [BC.LftVar.freeLifetimes, BC.LftVar.toFree?] at ha
        subst ha
        exact Or.inl (BC.LftCtx.live_sub_lifetimes Γ _ hβ)
      · exact Or.inl (BC.LftCtx.live_sub_lifetimes Γ _
          (BC.Ty.ValidLifetimes.live_of_mem τ_c hal_c ha)))) ?_
  exact ⟨⟨by simpa [Env.consAnonList, target] using hwfResult,
      fun hm hb => by
        rw [show Env.consAnonList [target] (Ω₁.update π'.pos out) =
            Env.consAnon target (Ω₁.update π'.pos out) from rfl,
          Env.hctx_consAnon_of_hidden_nil (by simp [target, Value.hidden]),
          (EnvWrite.hctx_eq hwrite hread_a (by simp [Value.folds]))]
        exact hanon' hm hb,
      by simpa [Env.consAnonList] using hfrozenT.toOuterFrozen (Env.hctx_frozen_le_of_eq
        ((Env.hctx_consAnon_of_hidden_nil (by simp [target, Value.hidden])).trans
          (EnvWrite.hctx_eq hwrite (.base hlook hpath.read) (by simp [Value.folds]))))⟩,
    Env.ClosedCycles.consAnon (w := target) hclosed' Value.ClosedCycles.shrBorrow,
    heval.borrowDepAcyclic hacyc hwfResult.toWellFormed,
    by simpa [Env.consAnonList] using hhw'.consAnon (v := target) rfl trivial,
    (Env.selfrefFields_rvShrBorrowHidden hread_a hwrite
      ⟨Env.HiddenPinned.of_cyclicSetsEq hpin hΩ₁, Env.PinnedLinks.of_cyclicSetsEq hlinks hΩ₁,
        Env.FrozenKillStepsHeld.of_cyclicSetsEq_nil hfks hΩ₁⟩).1,
    (Env.selfrefFields_rvShrBorrowHidden hread_a hwrite
      ⟨Env.HiddenPinned.of_cyclicSetsEq hpin hΩ₁, Env.PinnedLinks.of_cyclicSetsEq hlinks hΩ₁,
        Env.FrozenKillStepsHeld.of_cyclicSetsEq_nil hfks hΩ₁⟩).2.1,
    (Env.selfrefFields_rvShrBorrowHidden hread_a hwrite
      ⟨Env.HiddenPinned.of_cyclicSetsEq hpin hΩ₁, Env.PinnedLinks.of_cyclicSetsEq hlinks hΩ₁,
        Env.FrozenKillStepsHeld.of_cyclicSetsEq_nil hfks hΩ₁⟩).2.2,
    (Env.OuterRevealedCovered.hiddenWrap (horc.of_cyclicSetsEq hΩ₁) hlook hpath hwrite).consAnonList
      (held := []) (held' := [target]) (Ω' := Ω₁.update π'.pos out) (fun q hq => hq)
      (fun a => by
        rw [show Env.consAnonList [target] (Ω₁.update π'.pos out) =
          Env.consAnon target (Ω₁.update π'.pos out) from rfl, Env.hidden_consAnon]
        exact Iff.rfl)
      (by
        rw [show Env.consAnonList [target] (Ω₁.update π'.pos out) =
          Env.consAnon target (Ω₁.update π'.pos out) from rfl,
          Env.hctx_consAnon_of_hidden_nil (by simp [target, Value.hidden]),
          Env.consAnonList_nil]
        rfl),
    (Env.AnchorsContained.envWrite
      (Env.AnchorsContained.of_cyclicSetsEq (show Env.AnchorsContained Γ Ω from hac) hΩ₁)
      hwrite (.base hlook hpath.read) (fun a => by
        rw [EnvWrite.hidden_eq hwrite (.base hlook hpath.read) (by simp only [Value.hidden])])
      (List.Subperm.refl _)
      ((EnvRead.base hlook hpath.read).anchorsContained
        (Env.AnchorsContained.of_cyclicSetsEq (show Env.AnchorsContained Γ Ω from hac) hΩ₁))
      (fun _ h => h)).consAnon (v := target) rfl trivial,
      hp2₁.wrapPush (E := .loan) hread_a hwrite
        (fun e d h => by cases e with | deref | loan | bot | var | cycle | field | ifThenElse => simp_all [Value.childAt])
        (by simp [Value.childAt]) (fun _ _ _ _ _ _ h => by cases h)
        (fun a => by simp only [Env.hidden_consAnon, Env.consAnonList_nil, hhidΩ', target,
          Value.hidden, List.nil_append])
        (hwrite.anchors_mem_iff_push hread_a (by simp [Value.anchorList, Value.folds])
          (by simp [target, Value.anchorList, Value.folds])),
      Env.AnchorsAcyclicW.ofReal (haa₁.writePush hread_a hwrite
        (fun q hq => by simpa [target, Value.anchorList, Value.folds] using hq)),
      Env.FrozenKillSteps2W.ofReal ((hf2.of_cyclicSetsEq_nil hΩ₁).rvShrBorrowHidden hread_a hwrite)⟩

theorem rvMutBorrow_sim2_of_permutation {Δ : TyVarCtx} {Γ : LftCtx}
    {Ω : Env} {p : BC.Place} {τ_p τ_c : BC.Ty} {π : BC.Path}
    {α β : Lifetime} {Ω_r' : BC.Env} (η : Equiv.Perm SymbolicId)
    (hinv : Env.SimInvariant D Δ Γ [] Ω)
    (hacc : BC.Env.PlaceProj Γ (Ω.toBCWithSymbolicIds η) p .mut τ_c π)
    (hcompat : BC.Compat D τ_p τ_c)
    (hwfτ : BC.Ty.ValidLifetimes Γ τ_p)
    (hβ : LftLive Γ β) (hαβ : LftGe Γ (some α) (some β))
    (hwr : BC.Env.Write (Ω.toBCWithSymbolicIds η) π (.mutLoan (some α) τ_p) Ω_r') :
    ∃ Ω' v, EvalRv D Δ Γ Ω (.mutBorrow p) v Ω' ∧
      Env.SimInvariant D Δ Γ [v] Ω' ∧ Ω'.toBCWithSymbolicIds η = Ω_r' ∧
      v.toBCWithSymbolicIds η = .mutBorrow (some β) τ_p τ_c ∧ Env.HeldPinned Γ [v] Ω' ∧
      Env.HeldPinned2 Γ [v] Ω' := by
  have hw := hinv.core.wellFormedAndLive
  have hhw : Env.HiddenWf Γ Ω := by simpa [Env.consAnonList] using hinv.hiddenWf
  have hwc := access_toBCWithSymbolicIds_wellFormed η hw hacc
  have hcp : τ_p.Closed :=
    (hcompat.closed_iff hw.declsWf).mpr (access_toBCWithSymbolicIds_closed η hw hacc)
  have hwp := (BC.Compat.wellFormedL_iff hw.declsWf hcompat hcp).mpr hwc
  have ha₀ : BC.Env.PlaceProj Γ Ω.toBC p .mut (τ_c.substSymbolicIds η.symm) π := by
    simpa only [toBCWithSymbolicIds_perm_pullback] using hacc.substSymbolicIds η.symm
  have hwr₀ : BC.Env.Write Ω.toBC π (.mutLoan (some α) (τ_p.substSymbolicIds η.symm))
      (Ω_r'.substSymbolicIds η.symm) := by
    simpa only [toBCWithSymbolicIds_perm_pullback, BC.Ty.substSymbolicIds] using
      hwr.substSymbolicIds η.symm
  have hl₀ := (allValidLifetimes_substSymbolicIds η.symm Γ τ_p).mpr hwfτ
  obtain ⟨Ω', v, he, hi, hb, ht, hp⟩ := rvMutBorrow_sim hinv ha₀
    (hcompat.substSymbolicIdsRec hwp hwc (BC.Ty.ClosedIn.toLCv hcp)
      (BC.Ty.ClosedIn.toLCv (access_toBCWithSymbolicIds_closed η hw hacc)) η.symm) hl₀ hβ hαβ hwr₀
  refine ⟨Ω', v, he, hi, ?_, ?_, hp⟩
  · exact (congrArg (BC.Env.substSymbolicIds η) hb).trans (env_substSymbolicIds_perm_symm ..)
  · simpa only [Value.toBCWithSymbolicIds, BC.Ty.substSymbolicIds, substSymbolicIds_perm_symm] using
      congrArg (BC.Ty.substSymbolicIds η) ht

/-- `rvMutBorrow_sim2_of_permutation` without the P33 conjunct (for the framing callers). -/
theorem rvMutBorrow_sim_of_permutation {Δ : TyVarCtx} {Γ : LftCtx}
    {Ω : Env} {p : BC.Place} {τ_p τ_c : BC.Ty} {π : BC.Path}
    {α β : Lifetime} {Ω_r' : BC.Env} (η : Equiv.Perm SymbolicId)
    (hinv : Env.SimInvariant D Δ Γ [] Ω)
    (hacc : BC.Env.PlaceProj Γ (Ω.toBCWithSymbolicIds η) p .mut τ_c π)
    (hcompat : BC.Compat D τ_p τ_c)
    (hwfτ : BC.Ty.ValidLifetimes Γ τ_p)
    (hβ : LftLive Γ β) (hαβ : LftGe Γ (some α) (some β))
    (hwr : BC.Env.Write (Ω.toBCWithSymbolicIds η) π (.mutLoan (some α) τ_p) Ω_r') :
    ∃ Ω' v, EvalRv D Δ Γ Ω (.mutBorrow p) v Ω' ∧
      Env.SimInvariant D Δ Γ [v] Ω' ∧ Ω'.toBCWithSymbolicIds η = Ω_r' ∧
      v.toBCWithSymbolicIds η = .mutBorrow (some β) τ_p τ_c ∧ Env.HeldPinned Γ [v] Ω' := by
  obtain ⟨Ω', v, he, hi, hb, ht, hp, -⟩ :=
    rvMutBorrow_sim2_of_permutation η hinv hacc hcompat hwfτ hβ hαβ hwr
  exact ⟨Ω', v, he, hi, hb, ht, hp⟩
theorem rvResBorrow_sim_of_permutation {Δ : TyVarCtx} {Γ : LftCtx}
    {Ω : Env} {p : BC.Place} {τ_p τ_c τ_f : BC.Ty} {π : BC.Path}
    {α β : Lifetime} {Ω_r' : BC.Env} (η : Equiv.Perm SymbolicId)
    (hinv : Env.SimInvariant D Δ Γ [] Ω)
    (hacc : BC.Env.PlaceProj Γ (Ω.toBCWithSymbolicIds η) p .mut τ_c π)
    (hα : LftLive Γ α) (hβ : LftLive Γ β) (hab : BC.LftLe Γ (some α) (some β))
    (hpc : BC.Compat D τ_p τ_c) (hpf : BC.Compat D τ_p τ_f)
    (halp : τ_p.ValidLifetimes Γ) (half : τ_f.ValidLifetimes Γ)
    (hwr : BC.Env.Write (Ω.toBCWithSymbolicIds η) π
      (.resLoan (some α) τ_p τ_c (some β) τ_f) Ω_r') :
    ∃ Ω' v, EvalRv D Δ Γ Ω (.resBorrow p) v Ω' ∧
      Env.SimInvariant D Δ Γ [v] Ω' ∧ Ω'.toBCWithSymbolicIds η = Ω_r' ∧
      v.toBCWithSymbolicIds η = .resBorrow (some α) τ_p (some β) τ_f := by
  have hw := hinv.core.wellFormedAndLive
  have hhw : Env.HiddenWf Γ Ω := by simpa [Env.consAnonList] using hinv.hiddenWf
  have hwc := access_toBCWithSymbolicIds_wellFormed η hw hacc
  have hcp : τ_p.Closed :=
    (hpc.closed_iff hw.declsWf).mpr (access_toBCWithSymbolicIds_closed η hw hacc)
  have hwp := (BC.Compat.wellFormedL_iff hw.declsWf hpc hcp).mpr hwc
  have hwf := (BC.Compat.wellFormedL_iff hw.declsWf hpf hcp).mp hwp
  have ha₀ : BC.Env.PlaceProj Γ Ω.toBC p .mut (τ_c.substSymbolicIds η.symm) π := by
    simpa only [toBCWithSymbolicIds_perm_pullback] using hacc.substSymbolicIds η.symm
  have hwr₀ : BC.Env.Write Ω.toBC π
      (.resLoan (some α) (τ_p.substSymbolicIds η.symm) (τ_c.substSymbolicIds η.symm)
        (some β) (τ_f.substSymbolicIds η.symm)) (Ω_r'.substSymbolicIds η.symm) := by
    simpa only [toBCWithSymbolicIds_perm_pullback, BC.Ty.substSymbolicIds] using
      hwr.substSymbolicIds η.symm
  obtain ⟨Ω', v, he, hi, hb, ht⟩ := rvResBorrow_sim hinv ha₀ hα hβ hab
    (hpc.substSymbolicIdsRec hwp hwc (BC.Ty.ClosedIn.toLCv hcp)
      (BC.Ty.ClosedIn.toLCv (access_toBCWithSymbolicIds_closed η hw hacc)) η.symm)
    (hpf.substSymbolicIdsRec hwp hwf (BC.Ty.ClosedIn.toLCv hcp)
      (BC.Ty.ClosedIn.toLCv ((hpf.closed_iff hw.declsWf).mp hcp)) η.symm)
    ((allValidLifetimes_substSymbolicIds η.symm Γ τ_p).mpr halp)
    ((allValidLifetimes_substSymbolicIds η.symm Γ τ_f).mpr half) hwr₀
  refine ⟨Ω', v, he, hi, ?_, ?_⟩
  · exact (congrArg (BC.Env.substSymbolicIds η) hb).trans (env_substSymbolicIds_perm_symm ..)
  · simpa only [Value.toBCWithSymbolicIds, BC.Ty.substSymbolicIds, substSymbolicIds_perm_symm] using
      congrArg (BC.Ty.substSymbolicIds η) ht

theorem rvShrBorrowFresh_sim_of_permutation {Δ : TyVarCtx} {Γ : LftCtx}
    {Ω : Env} {p : BC.Place} {τ_a τ_c : BC.Ty} {π : BC.Path}
    {α β : Lifetime} {Ω_r' : BC.Env} (η : Equiv.Perm SymbolicId)
    (hinv : Env.SimInvariant D Δ Γ [] Ω)
    (hacc : BC.Env.PlaceProj Γ (Ω.toBCWithSymbolicIds η) p .noDerefShr τ_a π)
    (hβ : LftLive Γ β) (hαβ : LftGe Γ (some α) (some β))
    (hss : BC.SharedSubtype D Δ.toBC Γ τ_a τ_c)
    (hal_c : τ_c.ValidLifetimes Γ)
    (hwr : BC.Env.Write (Ω.toBCWithSymbolicIds η) π (.shrLoan (some α) τ_a) Ω_r') :
    ∃ Ω' v, EvalRv D Δ Γ Ω (.shrBorrow p) v Ω' ∧
      Env.SimInvariant D Δ Γ [v] Ω' ∧ Ω'.toBCWithSymbolicIds η = Ω_r' ∧
      v.toBCWithSymbolicIds η = .shrBorrow (some β) τ_c := by
  have hw := hinv.core.wellFormedAndLive
  have hhw : Env.HiddenWf Γ Ω := by simpa [Env.consAnonList] using hinv.hiddenWf
  have hwa := access_toBCWithSymbolicIds_wellFormed η hw hacc
  have ha₀ : BC.Env.PlaceProj Γ Ω.toBC p .noDerefShr (τ_a.substSymbolicIds η.symm) π := by
    simpa only [toBCWithSymbolicIds_perm_pullback] using hacc.substSymbolicIds η.symm
  have hwr₀ : BC.Env.Write Ω.toBC π (.shrLoan (some α) (τ_a.substSymbolicIds η.symm))
      (Ω_r'.substSymbolicIds η.symm) := by
    simpa only [toBCWithSymbolicIds_perm_pullback, BC.Ty.substSymbolicIds] using
      hwr.substSymbolicIds η.symm
  have hca := access_toBCWithSymbolicIds_closed η hw hacc
  have hs₀ := (BC.SharedSubtype.substSymbolicIds_of_compatRec (h := hss) (hw := hwa)
    (hcv := hca) (hcw := (hss.closed_iff hw.declsWf).mp hca))
    hw.declsWf (fun hw hl => compat_substSymbolicIds_wellFormedL η.symm hw hl)
  obtain ⟨Ω', v, he, hi, hb, ht⟩ := rvShrBorrowFresh_sim hinv ha₀ hβ hαβ hs₀
    ((allValidLifetimes_substSymbolicIds η.symm Γ τ_c).mpr hal_c) hwr₀ hw.declsWf
  refine ⟨Ω', v, he, hi, ?_, ?_⟩
  · exact (congrArg (BC.Env.substSymbolicIds η) hb).trans (env_substSymbolicIds_perm_symm ..)
  · simpa only [Value.toBCWithSymbolicIds, BC.Ty.substSymbolicIds, substSymbolicIds_perm_symm] using
      congrArg (BC.Ty.substSymbolicIds η) ht

theorem rvShrBorrowBorrow_sim_of_permutation {Δ : TyVarCtx} {Γ : LftCtx}
    {Ω : Env} {p : BC.Place} {P : BC.Projs} {α β : Lifetime}
    {τ_l τ_a τ_c : BC.Ty} {π_b : BC.Path} {Pi : BC.PathElems}
    (η : Equiv.Perm SymbolicId)
    (hinv : Env.SimInvariant D Δ Γ [] Ω)
    (hacc : BC.Env.PlaceProj Γ (Ω.toBCWithSymbolicIds η) p .immut
      (.shrBorrow (some α) τ_l) π_b)
    (hβ : LftLive Γ β) (hαβ : LftGe Γ (some α) (some β))
    (hproj : BC.Ty.PlaceProj Γ τ_l P (.deref β) τ_a Pi)
    (hss : BC.SharedSubtype D Δ.toBC Γ τ_a τ_c)
    (hal_c : τ_c.ValidLifetimes Γ) :
    ∃ Ω' v, EvalRv D Δ Γ Ω (.shrBorrow (p ++ .deref :: P)) v Ω' ∧
      Env.SimInvariant D Δ Γ [v] Ω' ∧
      Ω'.toBCWithSymbolicIds η = Ω.toBCWithSymbolicIds η ∧
      v.toBCWithSymbolicIds η = .shrBorrow (some β) τ_c := by
  have hw := hinv.core.wellFormedAndLive
  have hhw : Env.HiddenWf Γ Ω := by simpa [Env.consAnonList] using hinv.hiddenWf
  have hwl := BC.Ty.WellFormedL.shrBorrow_iff.mp
    (access_toBCWithSymbolicIds_wellFormed η hw hacc)
  have hwa := hproj.wellFormed hwl
  have ha₀ : BC.Env.PlaceProj Γ Ω.toBC p .immut
      (.shrBorrow (some α) (τ_l.substSymbolicIds η.symm)) π_b := by
    simpa only [toBCWithSymbolicIds_perm_pullback, BC.Ty.substSymbolicIds] using
      hacc.substSymbolicIds η.symm
  have hvl := access_toBCWithSymbolicIds_valid η hw hhw hacc
  replace hvl := BC.Ty.ValidLifetimes_shrBorrow.mp hvl
  have hca := hproj.closed (access_toBCWithSymbolicIds_closed η hw hacc).2
  have hs₀ := (BC.SharedSubtype.substSymbolicIds_of_compatRec (h := hss) (hw := hwa)
    (hcv := hca) (hcw := (hss.closed_iff hw.declsWf).mp hca))
    hw.declsWf (fun hw hl => compat_substSymbolicIds_wellFormedL η.symm hw hl)
  obtain ⟨Ω', v, he, hi, hb, ht⟩ := rvShrBorrowBorrow_sim hinv ha₀ hβ hαβ
    (hproj.substSymbolicIds η.symm) hs₀
    ((allValidLifetimes_substSymbolicIds η.symm Γ τ_c).mpr hal_c)
  refine ⟨Ω', v, he, hi, congrArg (BC.Env.substSymbolicIds η) hb, ?_⟩
  simpa only [Value.toBCWithSymbolicIds, BC.Ty.substSymbolicIds, substSymbolicIds_perm_symm] using
    congrArg (BC.Ty.substSymbolicIds η) ht

theorem rvShrBorrowLoan_sim_of_permutation {Δ : TyVarCtx} {Γ : LftCtx}
    {Ω : Env} {p : BC.Place} {P : BC.Projs} {α β : Lifetime}
    {τ_l τ_a τ_c : BC.Ty} {π : BC.Path} {Pi : BC.PathElems}
    (η : Equiv.Perm SymbolicId)
    (hinv : Env.SimInvariant D Δ Γ [] Ω)
    (hacc : BC.Env.PlaceProj Γ (Ω.toBCWithSymbolicIds η) p .noDerefShr
      (.shrLoan (some α) τ_l) π)
    (hβ : LftLive Γ β) (hαβ : LftGe Γ (some α) (some β))
    (hproj : BC.Ty.PlaceProj Γ τ_l P (.deref β) τ_a Pi)
    (hss : BC.SharedSubtype D Δ.toBC Γ τ_a τ_c)
    (hal_c : τ_c.ValidLifetimes Γ) :
    ∃ Ω' v, EvalRv D Δ Γ Ω (.shrBorrow (p ++ P)) v Ω' ∧
      Env.SimInvariant D Δ Γ [v] Ω' ∧
      Ω'.toBCWithSymbolicIds η = Ω.toBCWithSymbolicIds η ∧
      v.toBCWithSymbolicIds η = .shrBorrow (some β) τ_c := by
  have hw := hinv.core.wellFormedAndLive
  have hhw : Env.HiddenWf Γ Ω := by simpa [Env.consAnonList] using hinv.hiddenWf
  have hwl := BC.Ty.WellFormedL.shrLoan_iff.mp
    (access_toBCWithSymbolicIds_wellFormed η hw hacc)
  have hwa := hproj.wellFormed hwl
  have ha₀ : BC.Env.PlaceProj Γ Ω.toBC p .noDerefShr
      (.shrLoan (some α) (τ_l.substSymbolicIds η.symm)) π := by
    simpa only [toBCWithSymbolicIds_perm_pullback, BC.Ty.substSymbolicIds] using
      hacc.substSymbolicIds η.symm
  have hvl := access_toBCWithSymbolicIds_valid η hw hhw hacc
  replace hvl := BC.Ty.ValidLifetimes_shrLoan.mp hvl
  have hca := hproj.closed (access_toBCWithSymbolicIds_closed η hw hacc).2
  have hs₀ := (BC.SharedSubtype.substSymbolicIds_of_compatRec (h := hss) (hw := hwa)
    (hcv := hca) (hcw := (hss.closed_iff hw.declsWf).mp hca))
    hw.declsWf (fun hw hl => compat_substSymbolicIds_wellFormedL η.symm hw hl)
  obtain ⟨Ω', v, he, hi, hb, ht⟩ := rvShrBorrowLoan_sim hinv ha₀ hβ hαβ
    (hproj.substSymbolicIds η.symm) hs₀
    ((allValidLifetimes_substSymbolicIds η.symm Γ τ_c).mpr hal_c)
  refine ⟨Ω', v, he, hi, congrArg (BC.Env.substSymbolicIds η) hb, ?_⟩
  simpa only [Value.toBCWithSymbolicIds, BC.Ty.substSymbolicIds, substSymbolicIds_perm_symm] using
    congrArg (BC.Ty.substSymbolicIds η) ht

/-- The lifetimes of a type whose lifetimes are live and nonempty are not `∅`. -/
private theorem allLive_lftsSat_ne_none {Γ : LftCtx} {τ : BC.Ty}
    (h : τ.LiveLifetimes Γ) : τ.LftsSat (· ≠ none) := by
  have hv : ∀ {Γ : LftCtx} {α : Option BC.LftVar}, BC.LftLiveOptV Γ α → α ≠ none := by
    rintro Γ (_ | a) ha
    · exact absurd ha (by simp [BC.LftLiveOptV, BC.LftLiveOpt, BC.LftVar.toFree?])
    · exact nofun
  have hl : ∀ {Γ : LftCtx} {τs : List BC.Ty},
      (∀ τ ∈ τs, ∀ {Γ : LftCtx}, τ.LiveLifetimes Γ → τ.LftsSat (· ≠ none)) →
      (∀ τ ∈ τs, τ.LiveLifetimes Γ) → BC.Tys.LftsSat (· ≠ none) τs := by
    intro Γ τs ih h
    rw [BC.Tys.lftsSat_iff]
    exact fun τ hτ => ih τ hτ (h τ hτ)
  revert Γ
  refine BC.Ty.induct_open (motive := fun τ => ∀ {Γ : LftCtx}, τ.LiveLifetimes Γ →
      τ.LftsSat (· ≠ none)) ?lit ?var ?mutBorrow ?mutLoan ?shrBorrow ?shrLoan ?resBorrow ?resLoan
    ?box ?tuple ?adt ?cons ?bot ?fnPtr ?symbolic ?ifThenElse τ
  case lit => intros; trivial
  case var => intros; trivial
  case bot => intros; trivial
  case symbolic => intros; trivial
  case tuple =>
    intro τs ih Γ h
    simp only [BC.Ty.LftsSat]
    exact hl ih (BC.Ty.LiveLifetimes_tuple.mp h)
  case mutBorrow =>
    intro α τ_p τ_c ihp ihc Γ h
    obtain ⟨hα, hp, hc⟩ := BC.Ty.LiveLifetimes_mutBorrow.mp h
    exact ⟨hv hα, ihp hp, ihc hc⟩
  case shrBorrow =>
    intro α τ ih Γ h
    obtain ⟨hα, hτ⟩ := BC.Ty.LiveLifetimes_shrBorrow.mp h
    exact ⟨hv hα, ih hτ⟩
  case mutLoan =>
    intro α τ ih Γ h
    obtain ⟨hα, hτ⟩ := BC.Ty.LiveLifetimes_mutLoan.mp h
    exact ⟨hv hα, ih hτ⟩
  case shrLoan =>
    intro α τ ih Γ h
    obtain ⟨hα, hτ⟩ := BC.Ty.LiveLifetimes_shrLoan.mp h
    exact ⟨hv hα, ih hτ⟩
  case resLoan =>
    intro α τ_p τ_c β τ_f ihp ihc ihf Γ h
    obtain ⟨hα, hβ, hp, hc, hf⟩ := BC.Ty.LiveLifetimes_resLoan.mp h
    exact ⟨hv hα, hv hβ, ihp hp, ihc hc, ihf hf⟩
  case resBorrow =>
    intro α τ_p β τ_f ihp ihf Γ h
    obtain ⟨hα, hβ, hp, hf⟩ := BC.Ty.LiveLifetimes_resBorrow.mp h
    exact ⟨hv hα, hv hβ, ihp hp, ihf hf⟩
  case box =>
    intro τ ih Γ h
    exact ih (BC.Ty.LiveLifetimes_box.mp h)
  case adt =>
    intro T αs τs ih Γ h
    obtain ⟨hαs, hτs⟩ := BC.Ty.LiveLifetimes_adt.mp h
    simp only [BC.Ty.LftsSat]
    exact ⟨fun α hα => hv (hαs α hα), hl ih hτs⟩
  case cons =>
    intro T n τs υs _ ihυ Γ h
    simp only [BC.Ty.LftsSat]
    exact hl ihυ (BC.Ty.LiveLifetimes_cons.mp h)
  case ifThenElse =>
    intro s τ₀ τ₁ ih₀ ih₁ Γ h
    obtain ⟨h₀, h₁⟩ := BC.Ty.LiveLifetimes_ifThenElse.mp h
    exact ⟨ih₀ h₀, ih₁ h₁⟩
  case fnPtr =>
    intro n C τs τ ihτs ihτ _ Γ h
    obtain ⟨-, hτs, hτ⟩ := BC.Ty.LiveLifetimes_fnPtr.mp h
    simp only [BC.Ty.LftsSat]
    exact ⟨fun _ _ => nofun, hl ihτs hτs, ihτ hτ⟩

/-- **An extension by constraints with live longer endpoints kills nothing**: a
    lifetime of `Γ` or one of the opened `β⃗` stays live in `Γ ∪ {β⃗, C}` when the
    longer endpoint of every constraint of `C` is such a lifetime. -/
theorem mem_extend_live_of_longer_live {Γ : LftCtx} {βs : List Lifetime}
    {C : List BC.LftOptConstraint}
    (hC : ∀ c ∈ C, ∃ y, c.longer = some y ∧ (y ∈ Γ.live ∨ y ∈ βs)) {x : Lifetime}
    (hx : x ∈ Γ.live ∨ x ∈ βs) : x ∈ (Γ.extend βs C).live := by
  rw [BC.LftCtx.extend_eq_killSet]
  simp only [BC.LftCtx.kill, Finset.mem_filter]
  refine ⟨BC.LftCtx.mem_extendPre_live.mpr hx, ?_⟩
  rintro ⟨α, hα, -⟩
  obtain ⟨-, c, hc, -, hd⟩ := BC.LftCtx.mem_extendKilled.mp hα
  obtain ⟨y, hy, hyl⟩ := hC c hc
  rw [hy] at hd
  exact BC.LftDead.some_iff.mp hd (BC.LftCtx.mem_extendPre_live.mpr hyl)

/-- The longer endpoints of the opened constraints of an instantiated signature are
    lifetime arguments. -/
theorem sig_openFree_longer_mem {f_d : BC.FunDecl} (hwf : f_d.WellFormed D)
    {βs : List Lifetime} {κs : List (Option Lifetime)} (hlen : κs.length = f_d.lifetimes.length)
    {τs : List BC.Ty} {n : Nat} {C : List BC.LftVarConstraint} {τs' : List BC.Ty}
    {τ' : BC.Ty} (hshape : f_d.sig βs κs τs = .fnPtr n C τs' τ') :
    ∀ c ∈ BC.LftVarConstraint.openFree (βs.map some) C, c.longer ∈ κs := by
  rw [BC.FunDecl.sig_eq] at hshape
  injection hshape with hn hC
  subst hC
  rw [BC.LftOptConstraint.openFree_closeBody]
  intro c hc
  obtain ⟨c₀, hc₀, rfl⟩ := List.mem_map.mp hc
  exact BC.TypeDecl.lftArg_mem
    (by simpa [BC.TypeDecl.boundLifetimes, BC.FunDecl.binders] using (hwf.validLftCtx c₀ hc₀).2)
    (by simp [BC.FunDecl.binders, hlen])

/-- The function pointer built by `Rv-FnPtr` is well formed and has valid
    lifetimes. -/
private theorem Value.WellFormed.of_rvFnPtr {Δ : TyVarCtx} {Γ Γ' Γl : LftCtx}
    {f : String} {f_d : BC.FunDecl} {n : Nat} {κs : List BC.LftVar} {τs : List BC.Ty}
    {βs : List Lifetime} {τ_fn : BC.Ty} {C : List BC.LftVarConstraint}
    {τs' : List BC.Ty} {τ' : BC.Ty}
    (hD : D.WellFormed) (hf : D.HasFunDecl f f_d)
    (hlκ : κs.length = f_d.lifetimes.length) (hlτ : τs.length = f_d.typeVars.length)
    (hfresh : BC.Fresh n βs (Γ.lifetimes ∪ BC.LftVar.lifetimesOf κs ∪ BC.Tys.lifetimes τs))
    (hsig : τ_fn = D.fnSig f βs (BC.LftVar.openFreeList (βs.map some) κs) τs)
    (hshape : τ_fn = .fnPtr n C τs' τ')
    (hκ : ∀ κ ∈ κs, BC.LftLiveOpt (Γ.addLives βs) (BC.LftVar.openFree (βs.map some) κ))
    (hΓ' : Γ' = Γ.extend βs (BC.LftVarConstraint.openFree (βs.map some) C))
    (hτl : ∀ τ_j ∈ τs, BC.Ty.LiveLifetimes Γl τ_j)
    (hτv : ∀ τ_j ∈ τs, BC.Ty.ValidLifetimes Γ τ_j)
    (hτw : ∀ τ_j ∈ τs, BC.Ty.WellFormed D Δ.toBC τ_j)
    (hτsym : ∀ τ_j ∈ τs, τ_j.symbolicIds = ∅)
    (hmove : ∀ j τ_j, τs[j]? = some τ_j → f_d.varIsMove j = true →
      τ_j.Moveable D Δ.toBC)
    (hcopy : ∀ j τ_j, τs[j]? = some τ_j → f_d.varIsCopy j = true →
      BC.Copyable D Δ.toBC τ_j)
    (hforget : ∀ j τ_j, τs[j]? = some τ_j → f_d.varIsForget j = true →
      BC.Forgettable D Δ.toBC Γ' ∅ false τ_j) :
    (Value.fnPtr f τs τ_fn τ_fn).WellFormed D Δ Γ ∅ ∧
      Value.AllValidLifetimes Γ (.fnPtr f τs τ_fn τ_fn) := by
  have hfdecl := hD.funDecl hf
  have hsigeq : τ_fn = f_d.sig βs (BC.LftVar.openFreeList (βs.map some) κs) τs :=
    hsig.trans (hf.fnSig_eq _ _ _)
  have hlenβ : βs.length = n := hfresh.1
  have hβ : BC.Fresh βs.length βs Γ.lifetimes :=
    hlenβ ▸ hfresh.mono fun x hx => Finset.mem_union_left _ (Finset.mem_union_left _ hx)
  have hτc : ∀ τ ∈ τs, τ.Closed := fun τ hτ => (hτw τ hτ).closed

  have hκ' : ∀ κ ∈ BC.LftVar.openFreeList (βs.map some) κs,
      BC.LftValid (Γ.addLives βs) κ := by
    intro κ hκm
    obtain ⟨κ₀, hκ₀, rfl⟩ := List.mem_map.mp hκm
    exact (hκ κ₀ hκ₀).liveOpt
  have hwsig := BC.FunDecl.sig_wellFormed hD hf (Δ := Δ.toBC) βs
    (BC.LftVar.openFreeList (βs.map some) κs) hlτ hτw
  have hvsig := BC.FunDecl.sig_allValid hD hf hκ' hτv hτc
  rw [← hsigeq] at hwsig hvsig
  have hβsig : ∀ β ∈ βs, β ∉ τ_fn.lifetimes := fun β hb => by
    rw [hsigeq]
    exact BC.FunDecl.not_mem_lifetimes_sig f_d βs _ τs (Or.inl hb)
  obtain ⟨hCv, -, -⟩ := BC.Ty.lifetimes_fnPtr_components (n := n) (C := C) (τs := τs')
    (τ := τ')
  rw [← hshape] at hCv
  have hfrX : ∀ τ_j ∈ τs, BC.Fresh n βs (Γ.lifetimes ∪ (τ_fn.lifetimes ∪ τ_j.lifetimes)) := by
    intro τ_j hτj
    have h1 : BC.Fresh n βs (Γ.lifetimes ∪ τ_j.lifetimes) := hfresh.mono fun x hx => by
      rcases Finset.mem_union.mp hx with hx | hx
      · exact Finset.mem_union_left _ (Finset.mem_union_left _ hx)
      · exact Finset.mem_union_right _ (BC.Tys.mem_foldl_lifetimes hτj hx)
    exact (h1.union_of_not_mem hβsig).mono fun x hx => by
      simp only [Finset.mem_union] at hx ⊢
      tauto
  have hfrF : BC.Fresh n βs (Γ.lifetimes ∪ τ_fn.lifetimes ∪ BC.Tys.lifetimes τs) := by
    have h1 : BC.Fresh n βs (Γ.lifetimes ∪ BC.Tys.lifetimes τs) := hfresh.mono fun x hx => by
      rcases Finset.mem_union.mp hx with hx | hx
      · exact Finset.mem_union_left _ (Finset.mem_union_left _ hx)
      · exact Finset.mem_union_right _ hx
    exact (h1.union_of_not_mem hβsig).mono fun x hx => by
      simp only [Finset.mem_union] at hx ⊢
      tauto
  refine ⟨⟨f_d, hf, hlτ, n, C, τs', τ', hshape,
    ⟨βs, BC.LftVar.openFreeList (βs.map some) κs, hfresh.mono fun x hx => by
        rcases Finset.mem_union.mp hx with hx | hx
        · exact Finset.mem_union_left _ (Finset.mem_union_left _ hx)
        · exact Finset.mem_union_right _ hx,
      by simp [BC.LftVar.openFreeList, hlκ], hsigeq ▸ .refl,
      hsigeq ▸ hvsig⟩,
    hwsig, hτw, hτsym, hτv, hmove, fun j τ_j hj hc => ?_,
    fun γ hγ j τ_j hj => ?_, .refl, hwsig, ⟨n, C, τs', τ', hshape⟩⟩,
    ⟨hτv, hvsig, hvsig⟩⟩
  · -- the forget clause, at the opening lifetimes of `Rv-FnPtr`
    exact ⟨βs, hfrF, hΓ' ▸ hforget j τ_j hj hc⟩
  · -- the `γ`-instance is the type argument itself: the extension kills nothing, so
    -- ending the type argument in it changes nothing, and its lifetimes are nonempty
    have hτj : τ_j ∈ τs := List.mem_of_getElem? hj
    have hγΓ : γ ∉ Γ.live := hγ
    obtain ⟨βs₁, ρ, hfr₁, hmap, hfix, -, -⟩ :=
      BC.Fresh.exists_swap (Y := Γ.lifetimes ∪ {γ} ∪ (τ_fn.lifetimes ∪ τ_j.lifetimes))
        (hfrX τ_j hτj)
    have hfixΓ : ∀ x ∈ Γ.lifetimes, ρ x = x := fun x hx => hfix x (Finset.mem_union_left _ hx)
    have hfixX : ∀ x ∈ τ_fn.lifetimes ∪ τ_j.lifetimes, ρ x = x :=
      fun x hx => hfix x (Finset.mem_union_right _ hx)
    have hE : BC.LftCtx.substLifetimes ρ
        (Γ.extend βs (BC.LftVarConstraint.openFree (βs.map some) C)) =
        Γ.extend βs₁ (BC.LftVarConstraint.openFree (βs₁.map some) C) := by
      rw [BC.LftCtx.extend_substLifetimesR, BC.LftVarConstraint.substLifetimes_openFree, hmap,
        BC.LftVarConstraint.substLifetimes_eq_self
          (fun x hx => hfixX x (Finset.mem_union_left _ (hCv x hx))),
        show BC.LftCtx.substLifetimes ρ Γ = Γ from BC.LftCtx.substLifetimes_eq_self ρ hfixΓ]
    -- the extension at `β⃗` kills nothing
    have hlong : ∀ c ∈ BC.LftVarConstraint.openFree (βs.map some) C,
        ∃ y, c.longer = some y ∧ (y ∈ Γ.live ∨ y ∈ βs) := by
      intro c hc
      have hmem := sig_openFree_longer_mem hfdecl (by simp [BC.LftVar.openFreeList, hlκ])
        (hshape.symm.trans hsigeq).symm c hc
      obtain ⟨κ₀, hκ₀, hκeq⟩ := List.mem_map.mp hmem
      have hlive := hκ κ₀ hκ₀
      rw [hκeq] at hlive
      cases hcl : c.longer with
      | none => rw [hcl] at hlive; exact hlive.elim
      | some y =>
          rw [hcl] at hlive
          exact ⟨y, rfl, BC.LftLive.addLives_iff.mp hlive⟩
    have hliveE : ∀ x, BC.LftLive Γ x →
        BC.LftLive (Γ.extend βs₁ (BC.LftVarConstraint.openFree (βs₁.map some) C)) x := by
      intro x hx
      have hxE := mem_extend_live_of_longer_live hlong (Or.inl hx)
      rw [← hfixΓ x ((BC.LftCtx.mem_lifetimes_iff_live Γ).mpr hx), ← hE]
      exact Finset.mem_image_of_mem ρ hxE
    have hend : τ_j.endDeadLifetimes
        (Γ.extend βs₁ (BC.LftVarConstraint.openFree (βs₁.map some) C)) = τ_j :=
      endDead_self_of_valid ((hτv τ_j hτj).mono hliveE)
    have hγβ₁ : γ ∉ βs₁ := fun hm => hfr₁.not_mem hm (by simp)
    have hγτ : γ ∉ τ_j.lifetimes := fun hm =>
      hγΓ (BC.Ty.lifetimes_allLive (hτv τ_j hτj) γ hm)
    have hγA : γ ∉ (Γ.extend βs₁ (BC.LftVarConstraint.openFree (βs₁.map some) C)).live :=
      BC.LftCtx.not_mem_extend_live hγΓ hγβ₁
    refine ⟨βs₁, BC.Ty.replaceDead
        (Γ.extend βs₁ (BC.LftVarConstraint.openFree (βs₁.map some) C)) γ τ_j,
      hfr₁.mono fun x hx => ?_, rfl, BC.Ty.wellFormed_mapOptLifetimes hD _ (hτw τ_j hτj),
      fun hm => isMoveable_mapOpt_of_allLive (hτl τ_j hτj) (hmove j τ_j hj hm) _,
      fun hc => ?_, fun hc => ?_⟩
    · rcases Finset.mem_union.mp hx with hx | hx
      · simp only [Finset.mem_union, Finset.mem_singleton] at hx ⊢
        tauto
      · have hx' := BC.Ty.lifetimes_mapOpt_substDead_subset _ γ τ_j hx
        simp only [Finset.mem_insert, Finset.mem_union, Finset.mem_singleton] at hx' ⊢
        tauto
    · simp only [BC.Ty.replaceDead]
      refine copyable_mapOpt_of_nonEmpty (g₁ := fun α => α) (substDead_ne_none _ γ) τ_j ?_
      rw [BC.Ty.mapOptLifetimes_id]
      exact hcopy j τ_j hj hc
    -- the permutation exchanging `β⃗` with `β⃗₁` fixes `τ_j` outside its layout annotations
    -- (which may contain `β⃗`), and forgettability only depends on these
    have hF₀ := BC.Forgettable.substLifetimesR ρ (hΓ' ▸ hforget j τ_j hj hc)
    rw [hE, BC.Ty.substLifetimes_eq_mapOpt, Finset.image_empty] at hF₀
    have hF₁ := forgettable_mapOpt_agree hD (hτw τ_j hτj) (k₂ := fun α => α)
      (fun x hx => by simp only [Option.map_some, hfixX x (Finset.mem_union_right _ hx)])
      (.inl rfl) hF₀
    rw [BC.Ty.mapOptLifetimes_id] at hF₁
    have hF₂ := BC.Forgettable.freshBelow hD hγA hγτ (hτw τ_j hτj).toL (hτc τ_j hτj) hF₁
    rw [← BC.Ty.mapOptLifetimes_id τ_j] at hF₂
    -- the type argument is its own `replace_dead` instance outside the layout annotations
    refine forgettable_mapOpt_agree hD (hτw τ_j hτj) (fun x hx => ?_)
      (Or.inr ⟨Γl, hτl τ_j hτj⟩) hF₂
    have hnd : ¬ BC.LftDead (Γ.extend βs₁ (BC.LftVarConstraint.openFree (βs₁.map some) C))
        (some x) := fun hd => BC.LftDead.some_iff.mp hd
          (hliveE x (BC.Ty.lifetimes_allLive (hτv τ_j hτj) x hx))
    simp only [BC.LftCtx.replaceDead, if_neg hnd]

/-- The opened lifetime arguments follow a renaming of the opening lifetimes that fixes their
    free lifetimes. -/
private theorem openFree_rename {ρ : Lifetime → Lifetime} {βs : List Lifetime}
    {κ : BC.LftVar} (hfix : ∀ a, κ = .free a → ρ a = a) :
    (BC.LftVar.openFree (βs.map some) κ).map ρ =
      BC.LftVar.openFree ((βs.map ρ).map some) κ := by
  cases κ with
  | free a =>
      simp [BC.LftVar.openFree, BC.LftVar.open, BC.LftVar.open, BC.LftVar.toFree?,
        hfix a rfl]
  | bound b =>
      obtain ⟨d, i⟩ := b
      by_cases hd : d = 0
      · subst hd
        simp only [BC.LftVar.openFree, BC.LftVar.open, BC.LftVar.open, if_true,
          List.getElem?_map]
        cases βs[i]? with
        | none => simp [BC.LftVar.toFree?]
        | some β => simp [BC.LftVar.ofOpt, BC.LftVar.toFree?]
      · simp [BC.LftVar.openFree, BC.LftVar.open, BC.LftVar.open, hd,
          BC.LftVar.toFree?]

/-- Forgettability in an extension that kills nothing survives adding, below the extension,
    lifetimes unknown to the type. -/
private theorem forgettable_extend_nil_extend {Δ : TyVarCtx} {Γ : LftCtx}
    {X βs : List Lifetime} {C : List BC.LftOptConstraint} {τ : BC.Ty} (hD : D.WellFormed)
    (hC : ∀ c ∈ C, ∃ y, c.longer = some y ∧ (y ∈ Γ.live ∨ y ∈ βs))
    (hτ : τ.lifetimes ⊆ (Γ.extend βs C).live) (hw : τ.WellFormedL D Δ.toBC)
    (hc : τ.Closed) (h : BC.Forgettable D Δ.toBC (Γ.extend βs C) ∅ false τ) :
    BC.Forgettable D Δ.toBC ((Γ.extend X []).extend βs C) ∅ false τ := by
  have hpre : ∀ Γ₀ : LftCtx, (∀ y, y ∈ Γ.live → y ∈ Γ₀.live) →
      Γ₀.extend βs C = Γ₀.extendPre βs C := by
    intro Γ₀ hsub
    have hK : Γ₀.extendKilled βs C = ∅ := by
      ext α
      simp only [Finset.notMem_empty, iff_false]
      intro hα
      obtain ⟨-, c, hc, -, hd⟩ := BC.LftCtx.mem_extendKilled.mp hα
      obtain ⟨y, hy, hyl⟩ := hC c hc
      rw [hy] at hd
      refine BC.LftDead.some_iff.mp hd (BC.LftCtx.mem_extendPre_live.mpr ?_)
      rcases hyl with hyl | hyl
      · exact Or.inl (hsub y hyl)
      · exact Or.inr hyl
    rw [BC.LftCtx.extend_eq_killSet, hK, BC.LftCtx.killSet_empty]
  have hsubE : ∀ y, y ∈ Γ.live → y ∈ (Γ.extend X []).live :=
    fun _ hy => BC.LftCtx.live_extend_nil hy
  have hliveE : ∀ y, y ∈ (Γ.extendPre βs C).live → y ∈ ((Γ.extend X []).extendPre βs C).live := by
    intro y hy
    rcases BC.LftCtx.mem_extendPre_live.mp hy with h | h
    · exact BC.LftCtx.mem_extendPre_live.mpr (Or.inl (hsubE _ h))
    · exact BC.LftCtx.mem_extendPre_live.mpr (Or.inr h)
  refine BorrowCheck.BC.Forgettable.keep hD (F := (Γ.extend βs C).live) (subset_refl _) ?_
    (fun x hx hn => (hn hx).elim) (fun β hβ => by simp at hβ) hτ hw hc h
  intro c hc
  rw [hpre Γ (fun _ hy => hy)] at hc
  rw [hpre _ hsubE]
  obtain ⟨u, v⟩ := c
  rcases BC.LftCtx.mem_extendPre_constraints_iff.mp hc with hc | ⟨hcC, hul, hvl⟩
  · exact BC.LftCtx.mem_extendPre_constraints_iff.mpr
      (Or.inl (BC.LftCtx.mem_extend_nil_constraints.mpr hc))
  · exact BC.LftCtx.mem_extendPre_constraints_iff.mpr
      (Or.inr ⟨hcC, hliveE _ hul, hliveE _ hvl⟩)

/-- A function pointer stays well formed when its (pinned initial) visible type is replaced by a
    layout-equivalent function-pointer type with the same binder and constraints: layout
    annotations are invisible to subtyping and to the lifetimes outside them. -/
private theorem Value.WellFormed.fnPtr_layoutEquivalent {Δ : TyVarCtx} {Γ : LftCtx}
    {f : String} {τs : List BC.Ty} {τ₁ τ : BC.Ty} (hD : D.WellFormed)
    (hw : (Value.fnPtr f τs τ₁ τ₁).WellFormed D Δ Γ ∅)
    (hLE : BC.Ty.LayoutEquivalent D τ₁ τ) (hwτ : BC.Ty.WellFormed D Δ.toBC τ)
    (hC : ∀ n C a b, τ₁ = .fnPtr n C a b → ∃ a' b', τ = .fnPtr n C a' b') :
    (Value.fnPtr f τs τ τ).WellFormed D Δ Γ ∅ := by
  simp only [Value.WellFormed, Bool.false_eq_true, ↓reduceIte] at hw ⊢
  obtain ⟨f_d, hf, hlτ, n, C₀, a, b, h₁, ⟨βs, κs, hfr, hlκ, hss, hval⟩, -, hτw, hsym, hτv,
    hmove, hforget, hγ, -, hw₁, -⟩ := hw
  obtain ⟨a', b', h₂⟩ := hC n C₀ a b h₁
  have hlif := hLE.lifetimes_eq
  refine ⟨f_d, hf, hlτ, n, C₀, a', b', h₂, ⟨βs, κs, hfr, hlκ, ?_, hval⟩, hwτ, hτw, hsym, hτv,
    hmove, ?_, ?_, .refl, hwτ, ⟨n, C₀, a', b', h₂⟩⟩
  · exact BC.SharedSubtype.trans hD (BC.FunDecl.sig_wellFormed hD hf βs κs hlτ hτw) hss
      (hLE.subtype hD Δ.toBC Γ ∅ hw₁ hwτ).1.toSharedRec
  · intro j τ_j hj hc
    rw [← hlif]
    exact hforget j τ_j hj hc
  · intro γ hγΓ j τ_j hj
    rw [← hlif]
    exact hγ γ hγΓ j τ_j hj

/-- **The function pointer built by `Rv-FnPtr` is well formed and valid in `Γ ∪ {X, ∅}`**: its
    binder lifetimes `β⃗` are renamed to `β⃗₁`, away from `X` and from every lifetime of the type
    arguments. `Rv-FnPtr` only asks `β⃗` to be fresh for the lifetimes of the type arguments
    outside their layout annotations, so the renamed signature is only layout-equivalent to the
    original one (`FunDecl.sig_layoutEquivalent_rename`): the well-formedness is first established
    for the renamed signature (`Value.WellFormed.of_rvFnPtr`) and then transported
    (`Value.WellFormed.fnPtr_layoutEquivalent`). The forget clauses are transported to the
    extension of `Γ ∪ {X, ∅}` (it kills nothing). -/
private theorem Value.WellFormed.of_rvFnPtr_extend {Δ : TyVarCtx} {Γ Γ' : LftCtx}
    {X : List Lifetime}
    {f : String} {f_d : BC.FunDecl} {n : Nat} {κs : List BC.LftVar} {τs : List BC.Ty}
    {βs : List Lifetime} {τ_fn : BC.Ty} {C : List BC.LftVarConstraint}
    {τs' : List BC.Ty} {τ' : BC.Ty}
    (hD : D.WellFormed) (hf : D.HasFunDecl f f_d)
    (hlκ : κs.length = f_d.lifetimes.length) (hlτ : τs.length = f_d.typeVars.length)
    (hfresh : BC.Fresh n βs (Γ.lifetimes ∪ BC.LftVar.lifetimesOf κs ∪ BC.Tys.lifetimes τs))
    (hsig : τ_fn = D.fnSig f βs (BC.LftVar.openFreeList (βs.map some) κs) τs)
    (hshape : τ_fn = .fnPtr n C τs' τ')
    (hκ : ∀ κ ∈ κs, BC.LftLiveOpt (Γ.addLives βs) (BC.LftVar.openFree (βs.map some) κ))
    (hΓ' : Γ' = Γ.extend βs (BC.LftVarConstraint.openFree (βs.map some) C))
    (hτl : ∀ τ_j ∈ τs, BC.Ty.LiveLifetimes Γ τ_j)
    (hτw : ∀ τ_j ∈ τs, BC.Ty.WellFormed D Δ.toBC τ_j)
    (hτsym : ∀ τ_j ∈ τs, τ_j.symbolicIds = ∅)
    (hmove : ∀ j τ_j, τs[j]? = some τ_j → f_d.varIsMove j = true →
      τ_j.Moveable D Δ.toBC)
    (hcopy : ∀ j τ_j, τs[j]? = some τ_j → f_d.varIsCopy j = true →
      BC.Copyable D Δ.toBC τ_j)
    (hforget : ∀ j τ_j, τs[j]? = some τ_j → f_d.varIsForget j = true →
      BC.Forgettable D Δ.toBC Γ' ∅ false τ_j) :
    (Value.fnPtr f τs τ_fn τ_fn).WellFormed D Δ (Γ.extend X []) ∅ ∧
      Value.AllValidLifetimes (Γ.extend X []) (.fnPtr f τs τ_fn τ_fn) := by
  have hfdecl := hD.funDecl hf
  have hsigeq : τ_fn = f_d.sig βs (BC.LftVar.openFreeList (βs.map some) κs) τs :=
    hsig.trans (hf.fnSig_eq _ _ _)
  have hβsig : ∀ β ∈ βs, β ∉ τ_fn.fullLifetimes := fun β hb => by
    rw [hsigeq]
    exact BC.FunDecl.not_mem_fullLifetimes_sig f_d βs _ τs (Or.inl hb)
  obtain ⟨hCv, -, -⟩ := BC.Ty.fullLifetimes_fnPtr_components (n := n) (C := C) (τs := τs')
    (τ := τ')
  rw [← hshape] at hCv
  obtain ⟨βs₁, ρ, hfr₁, hmap, hfix, hβ₁X, hfixOut⟩ :=
    BC.Fresh.exists_swap (Y := (Γ.extend X []).lifetimes ∪ BC.LftVar.lifetimesOf κs ∪
      BC.Tys.lifetimes τs ∪ BC.Tys.fullLifetimes τs ∪ τ_fn.fullLifetimes ∪ βs.toFinset) hfresh
  have hfixΓ : ∀ x ∈ Γ.lifetimes, ρ x = x := fun x hx => hfix x (by simp [hx])
  have hfixκ : ∀ x ∈ BC.LftVar.lifetimesOf κs, ρ x = x := fun x hx => hfix x (by simp [hx])
  have hfixτs : ∀ x ∈ BC.Tys.lifetimes τs, ρ x = x := fun x hx => hfix x (by simp [hx])
  have hβ₁fn : ∀ x ∈ βs₁, x ∉ τ_fn.fullLifetimes := fun x hx hm =>
    hfr₁.not_mem hx (by simp [hm])
  have hβ₁βs : ∀ x ∈ βs₁, x ∉ βs := fun x hx hm => hfr₁.not_mem hx (by simp [hm])
  have hβ₁τs : ∀ x ∈ βs₁, x ∉ BC.Tys.fullLifetimes τs := fun x hx hm =>
    hfr₁.not_mem hx (by simp [hm])
  have hfixFn : ∀ x ∈ τ_fn.fullLifetimes, ρ x = x := fun x hx =>
    hfixOut x (fun h => hβsig x h hx) (fun h => hβ₁fn x h hx)
  have hopen : ∀ κ ∈ κs, (BC.LftVar.openFree (βs.map some) κ).map ρ =
      BC.LftVar.openFree (βs₁.map some) κ := by
    intro κ hκm
    rw [← hmap]
    refine openFree_rename (fun a ha => hfixκ a ?_)
    subst ha
    simp only [BC.LftVar.lifetimesOf, List.mem_toFinset, List.mem_filterMap]
    exact ⟨_, hκm, rfl⟩
  have hκΓ₁ : ∀ κ ∈ κs, ∃ y, BC.LftVar.openFree (βs₁.map some) κ = some y ∧
      (y ∈ Γ.live ∨ y ∈ βs₁) := by
    intro κ hκm
    have hl := hκ κ hκm
    rw [← hopen κ hκm]
    cases ho : BC.LftVar.openFree (βs.map some) κ with
    | none =>
        rw [ho] at hl
        exact hl.elim
    | some y =>
        rw [ho] at hl
        refine ⟨ρ y, rfl, ?_⟩
        rcases BC.LftLive.addLives_iff.mp hl with hy | hy
        · left
          rw [hfixΓ y ((BC.LftCtx.mem_lifetimes_iff_live Γ).mpr hy)]
          exact hy
        · right
          rw [← hmap]
          exact List.mem_map_of_mem hy
  have hlist : (BC.LftVar.openFreeList (βs.map some) κs).map (Option.map ρ) =
      BC.LftVar.openFreeList (βs₁.map some) κs := by
    simp only [BC.LftVar.openFreeList, List.map_map]
    exact List.map_congr_left (fun κ hκm => hopen κ hκm)
  have hκnot : ∀ x ∈ βs₁, some x ∉ BC.LftVar.openFreeList (βs.map some) κs := by
    intro x hx hm
    obtain ⟨κ, hκm, hκeq⟩ := List.mem_map.mp hm
    have hl := hκ κ hκm
    rw [hκeq] at hl
    rcases BC.LftLive.addLives_iff.mp hl with hy | hy
    · exact hβ₁X x hx (by simp [(BC.LftCtx.mem_lifetimes_iff_live Γ).mpr hy])
    · exact hβ₁βs x hx hy
  -- the signature at `β⃗₁` is layout-equivalent to `τ_fn`
  have hLE : BC.Ty.LayoutEquivalent D τ_fn
      (f_d.sig βs₁ (BC.LftVar.openFreeList (βs₁.map some) κs) τs) := by
    rw [hsigeq, ← hlist]
    exact BC.FunDecl.sig_layoutEquivalent_rename hD hf ρ hmap hfixOut hκnot
      (fun x hx v hv hm => hβ₁τs x hx (BC.Tys.mem_foldl_fullLifetimes hv hm))
      (fun x hx v hv hm => hfresh.not_mem hx
        (Finset.mem_union_right _ (BC.Tys.mem_foldl_lifetimes hv hm)))
      hlτ (fun τ hτ => (hτw τ hτ).toLayout)
  -- it has the binder and the constraints of `τ_fn`
  have hshape₁ : ∀ n₀ C₀ a b, τ_fn = .fnPtr n₀ C₀ a b → ∃ a' b',
      f_d.sig βs₁ (BC.LftVar.openFreeList (βs₁.map some) κs) τs = .fnPtr n₀ C₀ a' b' := by
    intro n₀ C₀ a b hτ
    have hLE' := hLE
    rw [hτ, BC.FunDecl.sig_eq] at hLE'
    rw [BC.FunDecl.sig_eq]
    cases hLE' with
    | refl he =>
        injection he with hn hC
        subst hn
        subst hC
        exact ⟨_, _, rfl⟩
    | fnPtr he₀ he₁ =>
        injection he₀ with hn hC
        injection he₁ with hn' hC'
        subst hn
        subst hC
        rw [← hn', ← hC']
        exact ⟨_, _, rfl⟩
    | tuple he₀ | mutBorrow he₀ | shrBorrow he₀ | mutLoan he₀ | shrLoan he₀ | resBorrow he₀
    | resLoan he₀ | box he₀ | adt he₀ | cons he₀ | bot he₀ | ifThenElse he₀ => cases he₀
  obtain ⟨τs₁', τ₁', hshape₁'⟩ := hshape₁ n C τs' τ' hshape
  have hsig₁ : f_d.sig βs₁ (BC.LftVar.openFreeList (βs₁.map some) κs) τs =
      D.fnSig f βs₁ (BC.LftVar.openFreeList (βs₁.map some) κs) τs :=
    (hf.fnSig_eq _ _ _).symm
  have hfresh₁ : BC.Fresh n βs₁
      ((Γ.extend X []).lifetimes ∪ BC.LftVar.lifetimesOf κs ∪ BC.Tys.lifetimes τs) :=
    hfr₁.mono fun x hx => by
      simp only [Finset.mem_union] at hx ⊢
      tauto
  have hκ₁ : ∀ κ ∈ κs, BC.LftLiveOpt ((Γ.extend X []).addLives βs₁)
      (BC.LftVar.openFree (βs₁.map some) κ) := by
    intro κ hκm
    obtain ⟨y, hy, hyl⟩ := hκΓ₁ κ hκm
    rw [hy]
    exact BC.LftLive.addLives_iff.mpr (hyl.imp (fun h => BC.LftCtx.live_extend_nil h) id)
  have hτv₁ : ∀ τ_j ∈ τs, BC.Ty.ValidLifetimes (Γ.extend X []) τ_j := fun τ_j hτj =>
    BC.Ty.ValidLifetimes.monoLive (fun _ ha => BC.LftCtx.live_extend_nil ha)
      (hτl τ_j hτj).allValid
  have hlong₁ : ∀ c ∈ BC.LftVarConstraint.openFree (βs₁.map some) C,
      ∃ y, c.longer = some y ∧ (y ∈ Γ.live ∨ y ∈ βs₁) := by
    intro c hc
    have hmem := sig_openFree_longer_mem hfdecl (by simp [BC.LftVar.openFreeList, hlκ])
      hshape₁' c hc
    obtain ⟨κ₀, hκ₀, hκeq⟩ := List.mem_map.mp hmem
    obtain ⟨y, hy, hyl⟩ := hκΓ₁ κ₀ hκ₀
    exact ⟨y, by rw [← hκeq, hy], hyl⟩
  have hE : BC.LftCtx.substLifetimes ρ
      (Γ.extend βs (BC.LftVarConstraint.openFree (βs.map some) C)) =
      Γ.extend βs₁ (BC.LftVarConstraint.openFree (βs₁.map some) C) := by
    rw [BC.LftCtx.extend_substLifetimesR, BC.LftVarConstraint.substLifetimes_openFree, hmap,
      BC.LftVarConstraint.substLifetimes_eq_self (fun x hx => hfixFn x (hCv x hx)),
      show BC.LftCtx.substLifetimes ρ Γ = Γ from BC.LftCtx.substLifetimes_eq_self ρ hfixΓ]
  have hforget₁ : ∀ j τ_j, τs[j]? = some τ_j → f_d.varIsForget j = true →
      BC.Forgettable D Δ.toBC ((Γ.extend X []).extend βs₁
        (BC.LftVarConstraint.openFree (βs₁.map some) C)) ∅ false τ_j := by
    intro j τ_j hj hc
    have hτj : τ_j ∈ τs := List.mem_of_getElem? hj
    have hF₀ := BC.Forgettable.substLifetimesR ρ (hΓ' ▸ hforget j τ_j hj hc)
    rw [hE, BC.Ty.substLifetimes_eq_mapOpt, Finset.image_empty] at hF₀
    -- `ρ` fixes `τ_j` outside its layout annotations, and forgettability only depends on these
    have hF₁ := forgettable_mapOpt_agree hD (hτw τ_j hτj) (k₂ := fun α => α)
      (fun x hx => by
        simp only [Option.map_some, hfixτs x (BC.Tys.mem_foldl_lifetimes hτj hx)])
      (.inl rfl) hF₀
    rw [BC.Ty.mapOptLifetimes_id] at hF₁
    refine forgettable_extend_nil_extend hD hlong₁ (fun x hx => ?_) (hτw τ_j hτj).toL
      (hτw τ_j hτj).closed hF₁
    exact mem_extend_live_of_longer_live hlong₁
      (Or.inl (BC.Ty.lifetimes_allLive (hτl τ_j hτj).allValid x hx))
  obtain ⟨hw₁, hv₁⟩ := Value.WellFormed.of_rvFnPtr hD hf hlκ hlτ hfresh₁ hsig₁ hshape₁' hκ₁ rfl
    hτl hτv₁ hτw hτsym hmove hcopy hforget₁
  have hwτ : BC.Ty.WellFormed D Δ.toBC τ_fn := by
    rw [hsigeq]
    exact BC.FunDecl.sig_wellFormed hD hf βs _ hlτ hτw
  have hval : ∀ {τ₀ : BC.Ty}, BC.Ty.ValidLifetimes (Γ.extend X []) τ₀ →
      BC.Ty.LayoutEquivalent D τ₀ τ_fn → BC.Ty.ValidLifetimes (Γ.extend X []) τ_fn := by
    intro τ₀ h₀ hle
    rw [BC.Ty.allValidLifetimes_iff_lifetimes] at h₀ ⊢
    rw [← hle.lifetimes_eq]
    exact h₀
  refine ⟨Value.WellFormed.fnPtr_layoutEquivalent hD hw₁ hLE.symm hwτ fun n₀ C₀ a b h => ?_,
    hv₁.1, hval hv₁.2.1 hLE.symm, hval hv₁.2.2 hLE.symm⟩
  rw [hshape₁'] at h
  injection h with hn hC
  subst hn
  subst hC
  exact ⟨τs', τ', hshape⟩

private theorem rvFnPtr_sim_of_namespace {Δ : TyVarCtx} {Γ Γ' : LftCtx} {Ω : Env}
    {f : String} {f_d : BC.FunDecl} {n : Nat} {κs : List BC.LftVar} {τs : List BC.Ty}
    {βs : List Lifetime} {τ_fn : BC.Ty} {C : List BC.LftVarConstraint}
    {τs' : List BC.Ty} {τ' : BC.Ty}
    {C_o : List BC.LftOptConstraint}
    (ν : SymbolicId → SymbolicId)
    (hinv : Env.SimInvariant D Δ Γ [] Ω)
    (hf : D.HasFunDecl f f_d)
    (hlκ : κs.length = f_d.lifetimes.length) (hlτ : τs.length = f_d.typeVars.length)
    (hfresh : BC.Fresh n βs (Γ.lifetimes ∪ BC.LftVar.lifetimesOf κs ∪ BC.Tys.lifetimes τs))
    (hsig : τ_fn = D.fnSig f βs (BC.LftVar.openFreeList (βs.map some) κs) τs)
    (hshape : D.fnSig f βs (BC.LftVar.openFreeList (βs.map some) κs) τs = .fnPtr n C τs' τ')
    (hκ : ∀ i (hi : i < κs.length),
      BC.LftLiveOpt (Γ.addLives βs) (BC.LftVar.openFree (βs.map some) κs[i]))
    (hCo : BC.LftVarConstraint.open (βs.map some) 0 C = C_o.map BC.LftOptConstraint.toVar)
    (hΓ' : Γ' = Γ.extend βs C_o)
    (hτl : ∀ j (hj : j < τs.length), BC.Ty.LiveLifetimes Γ τs[j])
    (hτw : ∀ j (hj : j < τs.length), BC.Ty.WellFormed D Δ.toBC τs[j])
    (hτsym : ∀ τ_j ∈ τs, τ_j.symbolicIds = ∅)
    (hmove : ∀ j (hj : j < τs.length), f_d.varIsMove j = true →
      τs[j].Moveable D Δ.toBC)
    (hcopy : ∀ j (hj : j < τs.length), f_d.varIsCopy j = true →
      BC.Copyable D Δ.toBC τs[j])
    (hforget : ∀ j (hj : j < τs.length), f_d.varIsForget j = true →
      BC.Forgettable D Δ.toBC Γ' ∅ false τs[j])
    (hsigSymb : τ_fn.substSymbolicIds ν = τ_fn) :
    ∃ Ω' v, EvalRv D Δ Γ Ω (.fnPtr f n κs τs) v Ω' ∧
      Env.SimInvariant D Δ Γ [v] Ω' ∧
      Ω'.toBCWithSymbolicIds ν = Ω.toBCWithSymbolicIds ν ∧
      v.toBCWithSymbolicIds ν = τ_fn := by
  /- `Rv-FnPtr`'s premises, read in the membership form of `Value.WellFormed.of_rvFnPtr`
     and of the LLBCα rule. -/
  have hshape' : τ_fn = .fnPtr n C τs' τ' := hsig.trans hshape
  have hκ' : ∀ κ ∈ κs, BC.LftLiveOpt (Γ.addLives βs) (BC.LftVar.openFree (βs.map some) κ) := by
    intro κ hκm
    obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hκm
    exact hκ i hi
  have hΓ'' : Γ' = Γ.extend βs (BC.LftVarConstraint.openFree (βs.map some) C) := by
    rw [(BC.LftVarConstraint.openFree_of_openBody_eq hCo).2]
    exact hΓ'
  have hτl' : ∀ τ_j ∈ τs, BC.Ty.LiveLifetimes Γ τ_j := by
    intro τ_j hτj
    obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hτj
    exact hτl j hj
  have hτw' : ∀ τ_j ∈ τs, BC.Ty.WellFormed D Δ.toBC τ_j := by
    intro τ_j hτj
    obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hτj
    exact hτw j hj
  have hmove' : ∀ j τ_j, τs[j]? = some τ_j → f_d.varIsMove j = true →
      τ_j.Moveable D Δ.toBC := by
    intro j τ_j h hc
    obtain ⟨hj, rfl⟩ := List.getElem?_eq_some_iff.mp h
    exact hmove j hj hc
  have hcopy' : ∀ j τ_j, τs[j]? = some τ_j → f_d.varIsCopy j = true →
      BC.Copyable D Δ.toBC τ_j := by
    intro j τ_j h hc
    obtain ⟨hj, rfl⟩ := List.getElem?_eq_some_iff.mp h
    exact hcopy j hj hc
  have hforget' : ∀ j τ_j, τs[j]? = some τ_j → f_d.varIsForget j = true →
      BC.Forgettable D Δ.toBC Γ' ∅ false τ_j := by
    intro j τ_j h hc
    obtain ⟨hj, rfl⟩ := List.getElem?_eq_some_iff.mp h
    exact hforget j hj hc
  have hvf₀ : Env.VarPayloadsFrozen Γ Ω := hinv.varFrozen.of_consAnonList (vs := [])
  have hp2 := hinv.hiddenPinned2
  have haa := hinv.anchorsAcyclic
  have hf2 := hinv.fks2
  have hkS : Env.SimKitH D Δ Γ [] Ω := hinv.kitH
  have hksT : Env.SimKitKS D Δ Γ [Value.fnPtr f τs τ_fn τ_fn] Ω :=
    Env.SimKitKS.pushPlain_kst hinv rfl
  have hplT : Env.SimKitPL D Γ [Value.fnPtr f τs τ_fn τ_fn] Ω :=
    Env.SimKitPL.pushPlain hinv rfl (Read.no_mutBorrow_of_leaf
      (fun e => by cases e with | deref | loan | bot | var | cycle | field | ifThenElse => rfl)
      (fun _ _ _ _ _ _ h => by cases h))
  obtain ⟨⟨hwf, hanon, hfrozen⟩, hclosed, hacyc, hhwHeld, hpin, hlinks, hfks, horc, hac⟩ := hinv
  replace hfrozen := hfrozen.stored
  have hhw : Env.HiddenWf Γ Ω := by simpa only [Env.consAnonList_nil] using hhwHeld
  have hwf₀ : Env.WellFormedAndLive D Δ Γ Ω := by
    simpa only [Env.consAnonList_nil] using hwf
  obtain ⟨hwt, -⟩ := Value.WellFormed.of_rvFnPtr_extend (X := Ω.hidden) hwf₀.declsWf hf hlκ hlτ
    hfresh hsig hshape' hκ' hΓ'' hτl' hτw' hτsym hmove' hcopy' hforget'
  obtain ⟨-, hal⟩ := Value.WellFormed.of_rvFnPtr hwf₀.declsWf hf hlκ hlτ hfresh hsig hshape'
    hκ' hΓ'' hτl' (fun τ_j hτj => (hτl' τ_j hτj).allValid) hτw' hτsym hmove' hcopy' hforget'
  have leaf : ∀ {Q r}, Read (Value.fnPtr f τs τ_fn τ_fn) Q r → r = .fnPtr f τs τ_fn τ_fn := by
    intro Q r hr
    cases Q with
    | nil => exact hr.det (.base rfl rfl)
    | cons e Q =>
        obtain ⟨c, hc, _⟩ := Read.cons_iff.mp hr
        simp [Value.childAt] at hc
  have hwf' := wf_consAnon_loanFree hwf₀ rfl rfl (Value.WellFormed.toHctx hwf₀.declsWf hwt)
    (hal.monoLive fun _ h => BC.LftCtx.live_extend_nil h)
    (fun hr' => absurd (leaf hr') (by simp))
    (fun hr' => absurd (leaf hr') (by simp))
  have hcc : (Value.fnPtr f τs τ_fn τ_fn).ClosedCycles := by
    refine .of_children trivial ?_
    intro e w hc
    cases e with
    | var | deref | loan | cycle | bot | field i | ifThenElse => simp [Value.childAt] at hc
  have hnb : (Value.fnPtr f τs τ_fn τ_fn).NoMutOrCyclicBorrow := by
    intro Q w w_c ℓ hread
    rw [leaf hread]
    simp [Value.toBorrowCurrent, Value.toMutOrCyclicBorrow]
  have heval := EvalRv.fnPtr (D := D) (Δ := Δ) (Ω := Ω) rfl hf hlκ hlτ hfresh hsig hshape' hκ'
    hCo hΓ' hτl' hτw' hmove' hcopy' hforget' hτsym rfl rfl
  obtain ⟨hpin', hlinks', hfks'⟩ := Env.selfrefFields_consAnon_leaf
    (w := .fnPtr f τs τ_fn τ_fn) (fun e => by cases e with | deref | loan | bot | var | cycle | field | ifThenElse => rfl) (fun he => by cases he)
    (fun he => by cases he) rfl ⟨hpin, hlinks, hfks⟩
  have hkT : Env.SimKitH D Δ Γ [Value.fnPtr f τs τ_fn τ_fn] Ω :=
    hkS.pushPlain rfl
      (fun hr => Read.no_mutBorrow_of_leaf (fun e => by cases e with | deref | loan | bot | var | cycle | field | ifThenElse => rfl)
        (fun _ _ _ _ _ _ h => by cases h) _ _ _ _ _ _ _ hr)
      (.of_leaf (fun e => by cases e with | deref | loan | bot | var | cycle | field | ifThenElse => rfl) (fun _ _ _ _ _ _ _ _ h => by cases h))
      (.of_leafNode (fun e => by cases e with | deref | loan | bot | var | cycle | field | ifThenElse => rfl) (fun _ _ _ _ _ _ _ h => by cases h))
  refine ⟨Ω, _, heval,
    Env.SimInvariant.PreFlip.toSimH (hvf := hvf₀.consAnon (by simp [Call.varPayloads])) (hkh := hkT)
      (hhl := Env.HeldLoansLanded.single_hardFree Value.fnPtr_not_hardLoanAt)
      (hks := hksT) (hpl := hplT)
      (hhh := Env.HeldHiddenWf.single hhw
        (fun a ha => by simpa [Env.hidden_consAnon, Value.hidden] using ha)
        (fun a ha => Or.inl (BC.LftCtx.live_sub_lifetimes Γ _
          (BC.Ty.ValidLifetimes.live_of_mem _ hal.2.1 (by simpa only [Value.toBC] using ha))))) ⟨⟨by simpa [Env.consAnonList] using hwf', fun hm hb => by
        rw [show Env.consAnonList [Value.fnPtr f τs τ_fn τ_fn] Ω =
            Env.consAnon (.fnPtr f τs τ_fn τ_fn) Ω from rfl,
          Env.hctx_consAnon_of_hidden_nil (by simp [Value.hidden])]
        exact hanon hm hb,
        (hfrozen.consAnonList (held' := [_]) (fun _ hp => hp)).toOuterFrozen
          (Env.hctx_frozen_le_of_eq (Env.hctx_consAnon_of_hidden_nil rfl))⟩,
      hclosed.consAnon hcc, hacyc.consAnon_noMutOrCyclicBorrow hnb,
      by simpa [Env.consAnonList] using hhw.consAnon (v := .fnPtr f τs τ_fn τ_fn) rfl trivial,
      hpin', hlinks', hfks',
      horc.consAnonList (held' := [_]) (fun _ hp => hp)
        (fun a => by simp [Env.consAnonList, Env.hidden_consAnon, Value.hidden])
        (by
          rw [show Env.consAnonList [Value.fnPtr f τs τ_fn τ_fn] Ω =
              Env.consAnon (.fnPtr f τs τ_fn τ_fn) Ω from rfl,
            Env.hctx_consAnon_of_hidden_nil (by simp [Value.hidden])]
          rfl),
      Env.AnchorsContained.consAnon (show Env.AnchorsContained Γ Ω from hac) rfl trivial,
      hp2.consAnonList_cons rfl, haa.consAnonList_cons (Value.anchorList_eq_nil_of_hidden rfl),
      Env.FrozenKillSteps2W.ofReal (Env.FrozenKillStepsHeld2.consAnon_leaf
        (w := .fnPtr f τs τ_fn τ_fn) (fun e => by cases e with | deref | loan | bot | var | cycle | field | ifThenElse => rfl) (fun he => by cases he)
        rfl hf2)⟩,
    rfl, ?_⟩
  simpa only [Value.toBCWithSymbolicIds, Value.toBC] using hsigSymb

theorem rvalue_sim_of_permutation {Δ : TyVarCtx} {Γ : LftCtx}
    {Ω : Env} {rv : BC.Rvalue} {τ : BC.Ty} {Ω_r' : BC.Env}
    (η : Equiv.Perm SymbolicId)
    (hbc : BC.EvalRv D Δ.toBC Γ (Ω.toBCWithSymbolicIds η) rv τ Ω_r')
    (hinv : Env.SimInvariant D Δ Γ [] Ω) (hsym : RvalueFnArgsSymbolFree rv) :
    (∃ Ω' v, EvalRv D Δ Γ Ω rv v Ω' ∧ Env.SimInvariant D Δ Γ [v] Ω' ∧
      Ω'.toBCWithSymbolicIds η = Ω_r' ∧ v.toBCWithSymbolicIds η = τ) ∨
      EvalRvAbort D Δ Γ Ω rv := by
  cases hbc with
  | resBorrow hrv hacc hα hab hpc hpf halp half hwr hτ =>
      refine Or.inl ?_
      subst hrv; subst hτ
      exact rvResBorrow_sim_of_permutation η hinv hacc hα (BC.LftLe.live hab hα) hab hpc hpf
        halp half hwr
  | op hrv ho =>
      refine Or.inl ?_
      subst hrv
      obtain ⟨Ω', v, he, hi, hb, ht⟩ := operand_sim_of_namespace η.injective ho hinv
      exact ⟨Ω', v, .op rfl he, hi, hb, ht⟩
  | mutBorrow hrv hacc hcompat hwfτ hβ hαβ hwr hτ =>
      refine Or.inl ?_
      subst hrv; subst hτ
      obtain ⟨Ω', v, he, hi, hb, ht, -⟩ :=
        rvMutBorrow_sim2_of_permutation η hinv hacc hcompat hwfτ hβ hαβ hwr
      exact ⟨Ω', v, he, hi, hb, ht⟩
  | shrBorrowFresh hrv hacc hβ hαβ hal_c hwr hτ =>
      refine Or.inl ?_
      subst hrv; subst hτ
      exact rvShrBorrowFresh_sim_of_permutation η hinv hacc hβ hαβ (.refl) hal_c hwr
  | shrBorrowBorrow hrv hacc hβ hαβ hproj hal_c hτ =>
      refine Or.inl ?_
      subst hrv; subst hτ
      exact rvShrBorrowBorrow_sim_of_permutation η hinv hacc hβ hαβ hproj .refl hal_c
  | shrBorrowLoan hrv hacc hβ hαβ hproj hal_c hτ =>
      refine Or.inl ?_
      subst hrv; subst hτ
      exact rvShrBorrowLoan_sim_of_permutation η hinv hacc hβ hαβ hproj .refl hal_c
  | boolNot hrv ho hτ =>
      refine Or.inl ?_
      subst hrv; subst hτ
      exact rvBoolNot_sim_of_namespace η.injective hinv ho
  | binOpArith hrv ho₁ ho₂ hτ =>
      subst hrv; subst hτ
      exact rvBinOpArith_sim_of_namespace η.injective hinv ho₁ ho₂
  | binOpCmp hrv ho₁ ho₂ hτ =>
      refine Or.inl ?_
      subst hrv; subst hτ
      exact rvBinOpCmp_sim_of_namespace η.injective hinv ho₁ ho₂
  | binOpBoolCmp hrv ho₁ ho₂ hτ =>
      refine Or.inl ?_
      subst hrv; subst hτ
      exact rvBinOpBoolCmp_sim_of_namespace η.injective hinv ho₁ ho₂
  | intNot hrv ho hτ =>
      refine Or.inl ?_
      subst hrv; subst hτ
      exact rvIntNot_sim_of_namespace η.injective hinv ho
  | intNeg hrv ho hsigned hτ =>
      refine Or.inl ?_
      subst hrv; subst hτ
      exact rvIntNeg_sim_of_namespace η.injective hinv ho hsigned
  | binOpBit hrv ho₁ ho₂ hτ =>
      refine Or.inl ?_
      subst hrv; subst hτ
      exact rvBinOpBit_sim_of_namespace η.injective hinv ho₁ ho₂
  | binOpBoolBit hrv ho₁ ho₂ hτ =>
      refine Or.inl ?_
      subst hrv; subst hτ
      exact rvBinOpBoolBit_sim_of_namespace η.injective hinv ho₁ ho₂
  | binOpShift hrv ho₁ ho₂ hτ =>
      refine Or.inl ?_
      subst hrv; subst hτ
      exact rvBinOpShift_sim_of_namespace η.injective hinv ho₁ ho₂
  | intCast hrv ho hτ =>
      refine Or.inl ?_
      subst hrv; subst hτ
      exact rvIntCast_sim_of_namespace η.injective hinv ho
  | boolCast hrv ho hτ =>
      refine Or.inl ?_
      subst hrv; subst hτ
      exact rvBoolCast_sim_of_namespace η.injective hinv ho
  | new hrv ho hτ =>
      refine Or.inl ?_
      subst hrv; subst hτ
      obtain ⟨Ω', v, he, hi, hb, ht, -⟩ := rvNew_sim_of_namespace η.injective hinv ho
      exact ⟨Ω', v, he, hi, hb, ht⟩
  | fnPtr hrv hf hlκ hlτ hfresh hsig hshape hκ hCo hΓ' hτl hτw hmove hcopy hforget _ =>
      refine Or.inl ?_
      subst hrv
      have hτsym : ∀ τ ∈ _, BC.Ty.symbolicIds τ = ∅ := hsym
      exact rvFnPtr_sim_of_namespace η hinv hf hlκ hlτ hfresh hsig hshape hκ hCo hΓ' hτl hτw
        hτsym hmove hcopy hforget (by
          rw [hsig, hf.fnSig_eq]
          exact BC.Ty.substSymbolicIds_eq_self_of_symbolicIds _
            (BC.FunDecl.sig_symbolicIds_empty (hinv.1.1.declsWf.funDecl hf) hτsym))

/-- The held-value fact of the rvalues that move nothing: new borrows have live initial
    lifetimes, literals and function pointers none. -/
theorem EvalRv.heldPinned_simple {Δ : TyVarCtx} {Γ : LftCtx} {Ω Ω' : Env} {rv : BC.Rvalue}
    {v : Value} (he : EvalRv D Δ Γ Ω rv v Ω')
    (hhw : Env.HiddenWf Γ (Env.consAnonList [v] Ω'))
    (hop : ∀ o, rv ≠ .op o) (hnew : ∀ o, rv ≠ .new o) (hmb : ∀ p, rv ≠ .mutBorrow p) :
    Env.HeldPinned Γ [v] Ω' := by
  refine Env.HeldPinned.of_live hhw ?_
  intro u hu a ha
  simp only [List.mem_singleton] at hu
  subst hu
  cases he with
  | op hrv => exact absurd hrv (hop _)
  | new hrv => exact absurd hrv (hnew _)
  | mutBorrow hrv => exact absurd hrv (hmb _)
  | shrBorrowFresh _ _ hβ _ _ _ _ _ hv =>
      subst hv
      simp only [Value.initLfts, reduceCtorEq, ↓reduceIte, Finset.mem_singleton] at ha
      subst ha
      exact hβ
  | shrBorrowBorrow _ _ _ _ hβ _ _ _ _ _ _ hv =>
      subst hv
      simp only [Value.initLfts, reduceCtorEq, ↓reduceIte, Finset.mem_singleton] at ha
      subst ha
      exact hβ
  | shrBorrowLoan _ _ _ hβ _ _ _ _ _ _ hv =>
      subst hv
      simp only [Value.initLfts, reduceCtorEq, ↓reduceIte, Finset.mem_singleton] at ha
      subst ha
      exact hβ
  | resBorrow _ _ _ hα hβ _ _ _ _ _ _ hv =>
      subst hv
      simp only [Value.initLfts, reduceCtorEq, ↓reduceIte, Finset.mem_union,
        Finset.mem_singleton] at ha
      rcases ha with rfl | rfl
      · exact hα
      · exact hβ
  | boolNot _ _ _ hv | intNot _ _ _ hv | intCast _ _ _ hv | boolCast _ _ _ hv
  | intNeg _ _ _ _ hv | binOpCmp _ _ _ _ _ hv | binOpBoolCmp _ _ _ _ _ hv
  | binOpBit _ _ _ _ _ hv | binOpBoolBit _ _ _ _ _ hv | binOpShift _ _ _ _ _ hv
  | binOpArith _ _ _ _ _ _ hv =>
      subst hv
      simp [Value.initLfts] at ha
  | fnPtr _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ hv _ =>
      subst hv
      simp [Value.initLfts] at ha

/-- Clause 2 (P33) of the rvalues that move nothing: their results hold no mutable borrow. -/
theorem EvalRv.heldPinned2_simple {Δ : TyVarCtx} {Γ : LftCtx} {Ω Ω' : Env} {rv : BC.Rvalue}
    {v : Value} (he : EvalRv D Δ Γ Ω rv v Ω')
    (hop : ∀ o, rv ≠ .op o) (hnew : ∀ o, rv ≠ .new o) (hmb : ∀ p, rv ≠ .mutBorrow p) :
    Env.HeldPinned2 Γ [v] Ω' := by
  intro u hu
  simp only [List.mem_singleton] at hu
  subst hu
  refine Value.Pinned2In.of_noMB (Read.no_mutBorrow_of_leaf ?_ ?_)
  · cases he with
    | op hrv => exact absurd hrv (hop _)
    | new hrv => exact absurd hrv (hnew _)
    | mutBorrow hrv => exact absurd hrv (hmb _)
    | fnPtr _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ hv _ =>
        subst hv
        intro e
        cases e with
        | deref | loan | bot | var | cycle | field | ifThenElse => rfl
    | shrBorrowFresh | shrBorrowBorrow | shrBorrowLoan | resBorrow | boolNot | binOpArith
      | binOpCmp | binOpBoolCmp | intNot | intNeg | binOpBit | binOpBoolBit | binOpShift
      | intCast | boolCast =>
        rename_i hv _
        subst hv
        intro e
        cases e with
        | deref | loan | bot | var | cycle | field | ifThenElse => rfl
  · cases he with
    | op hrv => exact absurd hrv (hop _)
    | new hrv => exact absurd hrv (hnew _)
    | mutBorrow hrv => exact absurd hrv (hmb _)
    | fnPtr _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ hv _ =>
        subst hv
        intro _ _ _ _ _ _ h
        cases h
    | shrBorrowFresh | shrBorrowBorrow | shrBorrowLoan | resBorrow | boolNot | binOpArith
      | binOpCmp | binOpBoolCmp | intNot | intNeg | binOpBit | binOpBoolBit | binOpShift
      | intCast | boolCast =>
        rename_i hv _
        subst hv
        intro _ _ _ _ _ _ h
        cases h

/-- `rvalue_sim_of_permutation`, also giving the held-value fact of the result. -/
theorem rvalue_sim_pinned_of_permutation {Δ : TyVarCtx} {Γ : LftCtx}
    {Ω : Env} {rv : BC.Rvalue} {τ : BC.Ty} {Ω_r' : BC.Env}
    (η : Equiv.Perm SymbolicId)
    (hbc : BC.EvalRv D Δ.toBC Γ (Ω.toBCWithSymbolicIds η) rv τ Ω_r')
    (hinv : Env.SimInvariant D Δ Γ [] Ω) (hsym : RvalueFnArgsSymbolFree rv) :
    (∃ Ω' v, EvalRv D Δ Γ Ω rv v Ω' ∧ Env.SimInvariant D Δ Γ [v] Ω' ∧
      Env.HeldPinned Γ [v] Ω' ∧ Env.HeldPinned2 Γ [v] Ω' ∧
      Ω'.toBCWithSymbolicIds η = Ω_r' ∧ v.toBCWithSymbolicIds η = τ) ∨
      EvalRvAbort D Δ Γ Ω rv := by
  by_cases hspecial : (∃ o, rv = .op o) ∨ (∃ o, rv = .new o) ∨ (∃ p, rv = .mutBorrow p)
  · refine Or.inl ?_
    rcases hspecial with ⟨o, rfl⟩ | ⟨o, rfl⟩ | ⟨p, rfl⟩
    · cases hbc with
      | op hrv ho =>
          cases hrv
          obtain ⟨Ω', v, he, hi, hb, ht, hp, hp2⟩ :=
            operand_sim_held_pinned2_of_namespace η.injective ho hinv rfl (fun _ h => by cases h)
              (fun _ h => by cases h)
          exact ⟨Ω', v, .op rfl he, hi, hp, hp2, hb, ht⟩
      | resBorrow hrv | mutBorrow hrv | shrBorrowFresh hrv | shrBorrowBorrow hrv
      | shrBorrowLoan hrv | boolNot hrv | binOpArith hrv | binOpCmp hrv | binOpBoolCmp hrv
      | intNot hrv | intNeg hrv | binOpBit hrv | binOpBoolBit hrv | binOpShift hrv
      | intCast hrv | boolCast hrv | new hrv | fnPtr hrv => cases hrv
    · cases hbc with
      | new hrv ho hτ =>
          cases hrv
          subst hτ
          obtain ⟨Ω', v, he, hi, hb, ht, hp, hp2⟩ := rvNew_sim_of_namespace η.injective hinv ho
          exact ⟨Ω', v, he, hi, hp, hp2, hb, ht⟩
      | resBorrow hrv | mutBorrow hrv | shrBorrowFresh hrv | shrBorrowBorrow hrv
      | shrBorrowLoan hrv | boolNot hrv | binOpArith hrv | binOpCmp hrv | binOpBoolCmp hrv
      | intNot hrv | intNeg hrv | binOpBit hrv | binOpBoolBit hrv | binOpShift hrv
      | intCast hrv | boolCast hrv | op hrv | fnPtr hrv => cases hrv
    · cases hbc with
      | mutBorrow hrv hacc hcompat hwfτ hβ hαβ hwr hτ =>
          cases hrv
          subst hτ
          obtain ⟨Ω', v, he, hi, hb, ht, hp, hp2⟩ :=
            rvMutBorrow_sim2_of_permutation η hinv hacc hcompat hwfτ hβ hαβ hwr
          exact ⟨Ω', v, he, hi, hp, hp2, hb, ht⟩
      | resBorrow hrv | new hrv | shrBorrowFresh hrv | shrBorrowBorrow hrv
      | shrBorrowLoan hrv | boolNot hrv | binOpArith hrv | binOpCmp hrv | binOpBoolCmp hrv
      | intNot hrv | intNeg hrv | binOpBit hrv | binOpBoolBit hrv | binOpShift hrv
      | intCast hrv | boolCast hrv | op hrv | fnPtr hrv => cases hrv
  · rcases rvalue_sim_of_permutation η hbc hinv hsym with ⟨Ω', v, he, hi, hb, ht⟩ | hab
    · refine Or.inl ⟨Ω', v, he, hi, EvalRv.heldPinned_simple he hi.hiddenWf ?_ ?_ ?_,
        EvalRv.heldPinned2_simple he ?_ ?_ ?_, hb, ht⟩
      · exact fun o h => hspecial (Or.inl ⟨o, h⟩)
      · exact fun o h => hspecial (Or.inr (Or.inl ⟨o, h⟩))
      · exact fun p h => hspecial (Or.inr (Or.inr ⟨p, h⟩))
      · exact fun o h => hspecial (Or.inl ⟨o, h⟩)
      · exact fun o h => hspecial (Or.inr (Or.inl ⟨o, h⟩))
      · exact fun p h => hspecial (Or.inr (Or.inr ⟨p, h⟩))
    · exact Or.inr hab

theorem rvalue_sim {Δ : TyVarCtx} {Γ : LftCtx} {Ω : Env} {rv : BC.Rvalue}
    {τ : BC.Ty} {Ω_r' : BC.Env}
    (hbc : BC.EvalRv D Δ.toBC Γ Ω.toBC rv τ Ω_r')
    (hinv : Env.SimInvariant D Δ Γ [] Ω)
    (hD : D.WellFormed) (hsym : RvalueFnArgsSymbolFree rv) :
    RvSim D Δ Γ Ω rv τ Ω_r' ∨ EvalRvAbort D Δ Γ Ω rv := by
  cases hbc with
  | resBorrow hrv hacc hα hab hpc hpf halp half hwr hτ =>
      refine Or.inl ?_
      subst hrv
      subst hτ
      exact rvResBorrow_sim hinv hacc hα (BC.LftLe.live hab hα) hab hpc hpf halp half hwr
  | op hrv ho =>
      refine Or.inl ?_
      subst hrv
      exact rvOp_sim (operand_sim ho hinv)
  | mutBorrow hrv hacc hcompat hwfτ hβ hαβ hwr hτ =>
      refine Or.inl ?_
      subst hrv
      subst hτ
      obtain ⟨Ω', v, he, hi, hb, ht, -⟩ := rvMutBorrow_sim hinv hacc hcompat hwfτ hβ hαβ hwr
      exact ⟨Ω', v, he, hi, hb, ht⟩
  | shrBorrowFresh hrv hacc hβ hαβ hal_c hwr hτ =>
      refine Or.inl ?_
      subst hrv
      subst hτ
      exact rvShrBorrowFresh_sim hinv hacc hβ hαβ
        (.refl) hal_c hwr hD
  | shrBorrowBorrow hrv hacc hβ hαβ hproj hal_c hτ =>
      refine Or.inl ?_
      subst hrv
      subst hτ
      exact rvShrBorrowBorrow_sim hinv hacc hβ hαβ hproj .refl hal_c
  | shrBorrowLoan hrv hacc hβ hαβ hproj hal_c hτ =>
      refine Or.inl ?_
      subst hrv
      subst hτ
      exact rvShrBorrowLoan_sim hinv hacc hβ hαβ hproj .refl hal_c
  | boolNot hrv ho hτ =>
      refine Or.inl ?_
      subst hrv
      subst hτ
      exact rvBoolNot_sim hinv ho
  | binOpArith hrv ho₁ ho₂ hτ =>
      subst hrv
      subst hτ
      exact rvBinOpArith_sim hinv ho₁ ho₂
  | binOpCmp hrv ho₁ ho₂ hτ =>
      refine Or.inl ?_
      subst hrv
      subst hτ
      exact rvBinOpCmp_sim hinv ho₁ ho₂
  | binOpBoolCmp hrv ho₁ ho₂ hτ =>
      refine Or.inl ?_
      subst hrv
      subst hτ
      exact rvBinOpBoolCmp_sim hinv ho₁ ho₂
  | intNot hrv ho hτ =>
      refine Or.inl ?_
      subst hrv
      subst hτ
      simpa only [RvSim, Env.toBCWithSymbolicIds_id, Value.toBCWithSymbolicIds_id] using
        rvIntNot_sim_of_namespace Function.injective_id hinv
          (by simpa only [Env.toBCWithSymbolicIds_id] using ho)
  | intNeg hrv ho hsigned hτ =>
      refine Or.inl ?_
      subst hrv
      subst hτ
      simpa only [RvSim, Env.toBCWithSymbolicIds_id, Value.toBCWithSymbolicIds_id] using
        rvIntNeg_sim_of_namespace Function.injective_id hinv
          (by simpa only [Env.toBCWithSymbolicIds_id] using ho) hsigned
  | binOpBit hrv ho₁ ho₂ hτ =>
      refine Or.inl ?_
      subst hrv
      subst hτ
      simpa only [RvSim, Env.toBCWithSymbolicIds_id, Value.toBCWithSymbolicIds_id] using
        rvBinOpBit_sim_of_namespace Function.injective_id hinv
          (by simpa only [Env.toBCWithSymbolicIds_id] using ho₁) ho₂
  | binOpBoolBit hrv ho₁ ho₂ hτ =>
      refine Or.inl ?_
      subst hrv
      subst hτ
      simpa only [RvSim, Env.toBCWithSymbolicIds_id, Value.toBCWithSymbolicIds_id] using
        rvBinOpBoolBit_sim_of_namespace Function.injective_id hinv
          (by simpa only [Env.toBCWithSymbolicIds_id] using ho₁) ho₂
  | binOpShift hrv ho₁ ho₂ hτ =>
      refine Or.inl ?_
      subst hrv
      subst hτ
      simpa only [RvSim, Env.toBCWithSymbolicIds_id, Value.toBCWithSymbolicIds_id] using
        rvBinOpShift_sim_of_namespace Function.injective_id hinv
          (by simpa only [Env.toBCWithSymbolicIds_id] using ho₁) ho₂
  | intCast hrv ho hτ =>
      refine Or.inl ?_
      subst hrv
      subst hτ
      simpa only [RvSim, Env.toBCWithSymbolicIds_id, Value.toBCWithSymbolicIds_id] using
        rvIntCast_sim_of_namespace Function.injective_id hinv
          (by simpa only [Env.toBCWithSymbolicIds_id] using ho)
  | boolCast hrv ho hτ =>
      refine Or.inl ?_
      subst hrv
      subst hτ
      simpa only [RvSim, Env.toBCWithSymbolicIds_id, Value.toBCWithSymbolicIds_id] using
        rvBoolCast_sim_of_namespace Function.injective_id hinv
          (by simpa only [Env.toBCWithSymbolicIds_id] using ho)
  | new hrv ho hτ =>
      refine Or.inl ?_
      subst hrv
      subst hτ
      exact rvNew_sim hinv ho
  | fnPtr hrv hf hlκ hlτ hfresh hsig hshape hκ hCo hΓ' hτl hτw hmove hcopy hforget _ =>
      refine Or.inl ?_
      subst hrv
      simpa only [RvSim, Env.toBCWithSymbolicIds_id, Value.toBCWithSymbolicIds_id] using
        rvFnPtr_sim_of_namespace id hinv hf hlκ hlτ hfresh hsig hshape hκ hCo hΓ' hτl hτw
          hsym hmove hcopy hforget (BC.Ty.substSymbolicIds_id _)

end BorrowCheck.LLBCA

end
