module

public import BorrowCheck.LLBCA.Proofs.Sim.Rvalue.SharedReloc
public import BorrowCheck.LLBCA.Proofs.Sim.Rvalue.WrapClosedCycles
public import BorrowCheck.LLBCA.Proofs.Sim.Rvalue.HiddenWrapEnv
public import BorrowCheck.LLBCA.Proofs.Sim.Rvalue.ViewSatHwrap
public import BorrowCheck.LLBCA.Proofs.Sim.Environment.BindingImages
public import BorrowCheck.LLBCA.Proofs.Sim.Call.Frame.FrameRelations
public import BorrowCheck.LLBCA.Proofs.Sim.Move.MoveReloc
public import BorrowCheck.LLBCA.Proofs.Sim.Refinement.RefinementViews
public import BorrowCheck.LLBCA.Proofs.EraseHidden
public import BorrowCheck.LLBCA.Proofs.Sim.Reorg.EndLifetimes.Preservation.Preserve

/-! # Wrapping a value in place in a fresh hidden shared loan

`Rv-SharedBorrow-Borrow` and `Rv-SharedBorrow-Loan` replace the value `v` found
at the end of a place evaluation by `SL false ℓ' (some β) v`, for a fresh `ℓ'`.
This file proves that the wrap preserves the simulation invariant whenever the
write path is a `HiddenWrapPath` (it enters no opaque `.var` payload) and `β`
is subsumed by the enclosing-loan index the well-formedness descent reaches at
the endpoint. The cross-value obligations of `Env.WellFormed` are transported
by `Env.WellFormedAndLive.hwrap` (`HiddenWrapEnv.lean`). -/

@[expose] public section

namespace BorrowCheck.LLBCA

open BorrowCheck.BC (LftCtx)

/-- The write paths the hidden-loan wrap is proved for: every read step, including
    entering an opaque `.var` payload (whose `Value.Frozen` obligation exempts
    hidden loans). Kept as a separate inductive so that the wrap lemmas can be
    proved by induction on it. -/
inductive HiddenWrapPath : Value → PathElems → Value → Prop where
  | base : ∀ {v : Value}, HiddenWrapPath v [] v
  | var : ∀ {name : String} {c r : Value} {P : PathElems},
      HiddenWrapPath c P r → HiddenWrapPath (.var name c) (.var :: P) r
  | ifThenElse : ∀ {s : SymbolId} {b : Bool} {c r : Value} {τ_i_0 τ : BC.Value}
      {P : PathElems},
      HiddenWrapPath c P r →
      HiddenWrapPath (.ifThenElse s b c τ_i_0 τ) (.ifThenElse :: P) r
  | box : ∀ {c r : Value} {P : PathElems},
      HiddenWrapPath c P r → HiddenWrapPath (.box c) (.deref :: P) r
  | mutBorrow : ∀ {ℓ : LoanId} {α₀ : Lifetime} {α : Option Lifetime}
      {τ_p_0 τ_p : BC.Value} {c r : Value} {P : PathElems},
      HiddenWrapPath c P r →
      HiddenWrapPath (.mutBorrow ℓ α₀ α τ_p_0 τ_p c) (.deref :: P) r
  | fakeMutLoan : ∀ {α : Option Lifetime} {c r : Value} {P : PathElems},
      HiddenWrapPath c P r →
      HiddenWrapPath (.fakeMutLoan α c) (.loan :: P) r
  | shrLoan : ∀ {vis : Bool} {ℓ : LoanId} {α : Option Lifetime} {c r : Value}
      {P : PathElems},
      HiddenWrapPath c P r →
      HiddenWrapPath (.shrLoan vis ℓ α c) (.loan :: P) r
  | resLoan : ∀ {res vis : Bool} {ℓ : LoanId} {α₀ β₀ : Lifetime}
      {α β : Option Lifetime} {τ_p τ_f : BC.Value} {τs : List BC.Value}
      {c r : Value} {P : PathElems},
      HiddenWrapPath c P r →
      HiddenWrapPath (.resLoan res ℓ α₀ α τ_p c vis β₀ β τ_f τs) (.loan :: P) r
  | virtualMutLoan : ∀ {α₀ α : Lifetime} {τ_f : BC.Value} {τs : List BC.Value}
      {c r : Value} {P : PathElems},
      HiddenWrapPath c P r →
      HiddenWrapPath (.virtualMutLoan α₀ α c τ_f τs) (.loan :: P) r
  | bot : ∀ {τ : BC.Value} {c r : Value} {P : PathElems},
      HiddenWrapPath c P r →
      HiddenWrapPath (.bot (some c) τ) (.bot :: P) r
  | cyclicMutBorrow : ∀ {ℓ : LoanId} {Α_c : BC.LftSet} {β : Option Lifetime}
      {τ_p_0 τ_p τ_c_0 τ_c : BC.Value} {c r : Value} {P : PathElems},
      HiddenWrapPath c P r →
      HiddenWrapPath (.cyclicMutBorrow ℓ Α_c β τ_p_0 τ_p τ_c_0 τ_c c) (.cycle :: P) r
  | cyclicResLoan : ∀ {vis : Bool} {ℓ : LoanId} {Α_c : BC.LftSet} {β₀ β : Lifetime} {τ_f : BC.Value}
      {τs : List BC.Value} {c r : Value} {P : PathElems},
      HiddenWrapPath c P r →
      HiddenWrapPath (.cyclicResLoan vis ℓ Α_c β₀ β τ_f τs c) (.loan :: P) r
  | activatedResBorrow : ∀ {α β : Option Lifetime} {τ_p τ_f : BC.Value}
      {c r : Value} {P : PathElems},
      HiddenWrapPath c P r →
      HiddenWrapPath (.activatedResBorrow α τ_p β τ_f c) (.loan :: P) r
  | activatedResLoan : ∀ {α β : Option Lifetime} {τ_p τ_c τ_f : BC.Value}
      {c r : Value} {P : PathElems} {ηs : List Lifetime},
      HiddenWrapPath c P r →
      HiddenWrapPath (.activatedResLoan α τ_p τ_c β τ_f c ηs) (.loan :: P) r
  | ghost : ∀ {c r : Value} {P : PathElems} {ηs : List Lifetime},
      HiddenWrapPath c P r →
      HiddenWrapPath (.ghost c ηs) (.loan :: P) r
  | tuple : ∀ {vs : List Value} {i : Nat} {c r : Value} {P : PathElems},
      vs[i]? = some c → HiddenWrapPath c P r →
      HiddenWrapPath (.tuple vs) (.field i :: P) r
  | adt : ∀ {T : String} {n : Nat} {cons : Bool} {αs : Option (List (Option Lifetime))}
      {τs : List BC.Value} {vs : List Value} {ηs : List Lifetime} {i : Nat} {c r : Value}
      {P : PathElems},
      vs[i]? = some c → HiddenWrapPath c P r →
      HiddenWrapPath (.adt T n cons αs τs vs ηs) (.field i :: P) r

theorem HiddenWrapPath.read {v r : Value} {P : PathElems}
    (h : HiddenWrapPath v P r) : Read v P r := by
  induction h with
  | base => exact .base rfl rfl
  | var _ ih => exact .var rfl rfl ih
  | ifThenElse _ ih => exact .ifThenElse rfl rfl ih
  | box _ ih => exact .derefBox rfl rfl ih
  | mutBorrow _ ih => exact .derefMutBorrow rfl rfl ih
  | fakeMutLoan _ ih => exact .fakeMutLoan rfl rfl ih
  | shrLoan _ ih => exact .shrLoan rfl rfl ih
  | resLoan _ ih => exact .resLoan rfl rfl ih
  | virtualMutLoan _ ih => exact .virtualMutLoan rfl rfl ih
  | bot _ ih => exact .bot rfl rfl ih
  | cyclicMutBorrow _ ih => exact .cyclicMutBorrow rfl rfl ih
  | cyclicResLoan _ ih => exact .cyclicResLoan rfl rfl ih
  | activatedResBorrow _ ih => exact .activatedResBorrow rfl rfl ih
  | activatedResLoan _ ih => exact .activatedResLoan rfl rfl ih
  | ghost _ ih => exact .ghost rfl rfl ih
  | tuple hget _ ih => exact .fieldTuple rfl hget rfl ih
  | adt hget _ ih => exact .fieldAdt rfl hget rfl ih

/-- Every read path is a `HiddenWrapPath`. -/
theorem Read.hiddenWrapPath {v r : Value} {P : PathElems}
    (h : Read v P r) : HiddenWrapPath v P r := by
  induction h with
  | base hP hv =>
      subst hP
      subst hv
      exact .base
  | var hv hP _ ih =>
      subst hv
      subst hP
      exact .var ih
  | derefBox hv hP _ ih =>
      subst hv
      subst hP
      exact .box ih
  | derefMutBorrow hv hP _ ih =>
      subst hv
      subst hP
      exact .mutBorrow ih
  | cyclicMutBorrow hv hP _ ih =>
      subst hv
      subst hP
      exact .cyclicMutBorrow ih
  | virtualMutLoan hv hP _ ih =>
      subst hv
      subst hP
      exact .virtualMutLoan ih
  | fakeMutLoan hv hP _ ih =>
      subst hv
      subst hP
      exact .fakeMutLoan ih
  | bot hv hP _ ih =>
      subst hv
      subst hP
      exact .bot ih
  | shrLoan hv hP _ ih =>
      subst hv
      subst hP
      exact .shrLoan ih
  | activatedResBorrow hv hP _ ih =>
      subst hv
      subst hP
      exact .activatedResBorrow ih
  | resLoan hv hP _ ih =>
      subst hv
      subst hP
      exact .resLoan ih
  | activatedResLoan hv hP _ ih =>
      subst hv
      subst hP
      exact .activatedResLoan ih
  | ghost hv hP _ ih =>
      subst hv
      subst hP
      exact .ghost ih
  | cyclicResLoan hv hP _ ih =>
      subst hv
      subst hP
      exact .cyclicResLoan ih
  | fieldTuple hv hget hP _ ih =>
      subst hv
      subst hP
      exact .tuple hget ih
  | fieldAdt hv hget hP _ ih =>
      subst hv
      subst hP
      exact .adt hget ih
  | ifThenElse hv hP _ ih =>
      subst hv
      subst hP
      exact .ifThenElse ih

theorem Write.inv_fieldTuple {vs : List Value} {i : Nat} {P : PathElems}
    {new out : Value} (h : Write (.tuple vs) (.field i :: P) new out) :
    ∃ c c', vs[i]? = some c ∧ Write c P new c' ∧ out = .tuple (vs.set i c') := by
  cases h with
  | fieldTuple hv hl hp hout hw =>
      cases hv
      injection hp with he hp
      injection he with he
      subst he
      subst hp
      exact ⟨_, _, hl, hw, hout⟩
  | _ => simp_all

theorem Write.inv_fieldAdt {T : String} {n : Nat} {cons : Bool}
    {αs : Option (List (Option Lifetime))} {τs : List BC.Value}
    {vs : List Value} {ηs : List Lifetime} {i : Nat} {P : PathElems}
    {new out : Value} (h : Write (.adt T n cons αs τs vs ηs) (.field i :: P) new out) :
    ∃ c c', vs[i]? = some c ∧ Write c P new c' ∧
      out = .adt T n cons αs τs (vs.set i c') ηs := by
  cases h with
  | fieldAdt hv hl hp hout hw =>
      cases hv
      injection hp with he hp
      injection he with he
      subst he
      subst hp
      exact ⟨_, _, hl, hw, hout⟩
  | _ => simp_all

private theorem foldl_hiddenAdt_set {vs : List Value} {i : Nat} {c c' : Value}
    (hlookup : vs[i]? = some c) (h : c'.hiddenAdt = c.hiddenAdt) (acc : Finset Lifetime) :
    (vs.set i c').foldl (fun acc v => acc ∪ v.hiddenAdt) acc =
      vs.foldl (fun acc v => acc ∪ v.hiddenAdt) acc := by
  induction vs generalizing i acc with
  | nil => simp
  | cons v vs ih =>
      cases i with
      | zero =>
          simp only [List.getElem?_cons_zero, Option.some.injEq] at hlookup
          subst hlookup
          simp only [List.set_cons_zero, List.foldl_cons, h]
      | succ i =>
          simp only [List.getElem?_cons_succ] at hlookup
          simp only [List.set_cons_succ, List.foldl_cons]
          exact ih hlookup _

/-- The wrap does not change the hidden lifetimes: a shared loan hides exactly
    the hidden lifetimes of its content. -/
theorem HiddenWrapPath.hiddenAdt_write {root v_a out : Value} {Pi : PathElems}
    {ℓ : LoanId} {β : Option Lifetime}
    (hpath : HiddenWrapPath root Pi v_a)
    (hwrite : Write root Pi (.shrLoan false ℓ β v_a) out) :
    out.hiddenAdt = root.hiddenAdt := by
  induction hpath generalizing out with
  | base =>
      cases hwrite with
      | base _ hout =>
          subst hout
          simp only [Value.hiddenAdt]
      | _ => simp_all
  | var _ ih =>
      cases hwrite with
      | var hv hp hout hw =>
          cases hv
          injection hp with _ hp
          subst hp
          subst hout
          simp only [Value.hiddenAdt]
          exact ih hw
      | _ => simp_all
  | ifThenElse _ ih =>
      cases hwrite with
      | ifThenElse hv hp hout hw =>
          cases hv
          injection hp with _ hp
          subst hp
          subst hout
          simp only [Value.hiddenAdt]
          exact ih hw
      | _ => simp_all
  | box _ ih =>
      cases hwrite with
      | derefBox hv hp hout hw =>
          cases hv
          injection hp with _ hp
          subst hp
          subst hout
          simp only [Value.hiddenAdt]
          exact ih hw
      | _ => simp_all
  | mutBorrow _ ih =>
      cases hwrite with
      | derefMutBorrow hv hp hout hw =>
          cases hv
          injection hp with _ hp
          subst hp
          subst hout
          simp only [Value.hiddenAdt]
          exact ih hw
      | _ => simp_all
  | fakeMutLoan _ ih =>
      cases hwrite with
      | fakeMutLoan hv hp hout hw =>
          cases hv
          injection hp with _ hp
          subst hp
          subst hout
          simp only [Value.hiddenAdt]
          exact ih hw
      | _ => simp_all
  | shrLoan _ ih =>
      cases hwrite with
      | shrLoan hv hp hout hw =>
          cases hv
          injection hp with _ hp
          subst hp
          subst hout
          simp only [Value.hiddenAdt]
          exact ih hw
      | _ => simp_all
  | resLoan _ ih =>
      cases hwrite with
      | resLoan hv hp hout hw =>
          cases hv
          injection hp with _ hp
          subst hp
          subst hout
          simp only [Value.hiddenAdt]
          exact ih hw
      | _ => simp_all
  | virtualMutLoan _ ih =>
      cases hwrite with
      | virtualMutLoan hv hp hout hw =>
          cases hv
          injection hp with _ hp
          subst hp
          subst hout
          simp only [Value.hiddenAdt]
          exact ih hw
      | _ => simp only [reduceCtorEq] at *
  | bot _ ih =>
      cases hwrite with
      | bot hv hp hout hw =>
          cases hv
          injection hp with _ hp
          subst hp
          subst hout
          simp only [Value.hiddenAdt]
          exact ih hw
      | _ => simp only [reduceCtorEq] at *
  | cyclicMutBorrow _ ih =>
      cases hwrite with
      | cyclicMutBorrow hv hp hout hw =>
          cases hv
          injection hp with _ hp
          subst hp
          subst hout
          simp only [Value.hiddenAdt]
          exact ih hw
      | _ => simp only [reduceCtorEq] at *
  | cyclicResLoan _ ih =>
      cases hwrite with
      | cyclicResLoan hv hp hout hw =>
          cases hv
          injection hp with _ hp
          subst hp
          subst hout
          simp only [Value.hiddenAdt]
          exact ih hw
      | _ => simp only [reduceCtorEq] at *
  | activatedResBorrow _ ih =>
      cases hwrite with
      | activatedResBorrow hv hp hout hw =>
          cases hv
          injection hp with _ hp
          subst hp
          subst hout
          simp only [Value.hiddenAdt]
          exact ih hw
      | _ => simp only [reduceCtorEq] at *
  | activatedResLoan _ ih =>
      cases hwrite with
      | activatedResLoan hv hp hout hw =>
          cases hv
          injection hp with _ hp
          subst hp
          subst hout
          simp only [Value.hiddenAdt]
          exact ih hw
      | _ => simp only [reduceCtorEq] at *
  | ghost _ ih =>
      cases hwrite with
      | ghost hv hp hout hw =>
          cases hv
          injection hp with _ hp
          subst hp
          subst hout
          simp only [Value.hiddenAdt]
          exact ih hw
      | _ => simp only [reduceCtorEq] at *
  | tuple hlookup _ ih =>
      obtain ⟨c', target, hlookup', hw, hout⟩ := Write.inv_fieldTuple hwrite
      subst hout
      obtain rfl := Option.some.inj (hlookup.symm.trans hlookup')
      simp only [Value.hiddenAdt]
      exact foldl_hiddenAdt_set hlookup (ih hw) ∅
  | adt hlookup _ ih =>
      obtain ⟨c', target, hlookup', hw, hout⟩ := Write.inv_fieldAdt hwrite
      subst hout
      obtain rfl := Option.some.inj (hlookup.symm.trans hlookup')
      simp only [Value.hiddenAdt]
      rw [foldl_hiddenAdt_set hlookup (ih hw) ∅]

/-- The wrap does not change the hidden lifetimes (ADT hidden lists and retained lists). -/
theorem HiddenWrapPath.hiddenOf_write {root v_a out : Value} {Pi : PathElems}
    {ℓ : LoanId} {β : Option Lifetime}
    (hpath : HiddenWrapPath root Pi v_a)
    (hwrite : Write root Pi (.shrLoan false ℓ β v_a) out) :
    out.hiddenOf = root.hiddenOf :=
  hwrite.hiddenOf_congr hpath.read (by simp only [Value.hiddenAdt])
    (by simp only [Value.retained])

/-- Forgettability survives the wrap: a hidden shared loan is forgotten by
    forgetting its content, and the BC image under every borrow is unchanged. -/
theorem HiddenWrapPath.forgettable {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : BC.ExtLftCtx}
    {μ : Option Lifetime}
    {root v_a out : Value} {Pi : PathElems} {Α : BC.LftSet} {Y U : Multiset Lifetime}
    {ins : Bool} {ℓ : LoanId} {β : Option Lifetime}
    (hpath : HiddenWrapPath root Pi v_a)
    (hwrite : Write root Pi (.shrLoan false ℓ β v_a) out)
    (hf : ForgettableU D Δ Γ μ Α Y U ins root) :
    ForgettableU D Δ Γ μ Α Y U ins out := by
  induction hpath generalizing Γ μ Α Y U ins out with
  | base =>
      cases hwrite with
      | base _ hout =>
          subst hout
          exact .shrLoan rfl (fun h => by cases h) hf
      | _ => simp only [reduceCtorEq] at *
  | var _ _ =>
      cases hwrite with
      | var hv hp hout hw =>
          cases hv
          injection hp with _ hp
          subst hp
          subst hout
          cases hf with
          | var he hfv =>
              cases he
              exact .var rfl hfv
          | _ => simp only [reduceCtorEq] at *
      | _ => simp only [reduceCtorEq] at *
  | ifThenElse hinner ih =>
      cases hwrite with
      | ifThenElse hv hp hout hw =>
          cases hv
          injection hp with _ hp
          subst hp
          subst hout
          cases hf with
          | ifThenElse he hin hτ =>
              cases he
              exact .ifThenElse rfl (ih hw hin) hτ
          | _ => simp only [reduceCtorEq] at *
      | _ => simp only [reduceCtorEq] at *
  | box hinner ih =>
      cases hwrite with
      | derefBox hv hp hout hw =>
          cases hv
          injection hp with _ hp
          subst hp
          subst hout
          cases hf with
          | box he hin =>
              cases he
              exact .box rfl (ih hw hin)
          | _ => simp only [reduceCtorEq] at *
      | _ => simp only [reduceCtorEq] at *
  | mutBorrow hinner ih =>
      cases hwrite with
      | derefMutBorrow hv hp hout hw =>
          cases hv
          injection hp with _ hp
          subst hp
          subst hout
          cases hf with
          | mutBorrow he hY hcs hsub hnf hin =>
              cases he
              refine .mutBorrow rfl hY hcs ?_ ?_ (ih hw hin)
              · rw [hw.toBC_congr hinner.read (by simp only [Value.toBC])]
                exact hsub
              · rw [hw.toBC_congr hinner.read (by simp only [Value.toBC])]
                exact hnf
          | _ => simp only [reduceCtorEq] at *
      | _ => simp only [reduceCtorEq] at *
  | fakeMutLoan hinner ih =>
      cases hwrite with
      | fakeMutLoan hv hp hout hw =>
          cases hv
          injection hp with _ hp
          subst hp
          subst hout
          cases hf with
          | fakeMutLoan he hdead hin =>
              cases he
              exact .fakeMutLoan rfl hdead (ih hw hin)
          | _ => simp only [reduceCtorEq] at *
      | _ => simp only [reduceCtorEq] at *
  | shrLoan hinner ih =>
      cases hwrite with
      | shrLoan hv hp hout hw =>
          cases hv
          injection hp with _ hp
          subst hp
          subst hout
          cases hf with
          | shrLoan he hvis hin =>
              cases he
              exact .shrLoan rfl hvis (ih hw hin)
          | _ => simp only [reduceCtorEq] at *
      | _ => simp only [reduceCtorEq] at *
  | resLoan hinner ih =>
      cases hwrite with
      | resLoan hv hp hout hw =>
          cases hv
          injection hp with _ hp
          subst hp
          subst hout
          cases hf with
          | resLoan he hY hcs hsub hnf hin hbc =>
              cases he
              refine .resLoan rfl hY hcs ?_ ?_ (ih hw hin) hbc
              · rw [hw.toBC_congr hinner.read (by simp only [Value.toBC])]
                exact hsub
              · rw [hw.toBC_congr hinner.read (by simp only [Value.toBC])]
                exact hnf
          | _ => simp only [reduceCtorEq] at *
      | _ => simp only [reduceCtorEq] at *
  | virtualMutLoan hinner ih =>
      cases hwrite with
      | virtualMutLoan hv hp hout hw =>
          cases hv
          injection hp with _ hp
          subst hp
          subst hout
          cases hf with
          | virtualMutLoan he hbc hin =>
              cases he
              exact .virtualMutLoan rfl hbc (ih hw hin)
          | _ => simp only [reduceCtorEq] at *
      | _ => simp only [reduceCtorEq] at *
  | bot hinner _ =>
      cases hwrite with
      | bot hv hp hout hw =>
          subst hout
          exact .bot rfl
      | _ => simp only [reduceCtorEq] at *
  | cyclicMutBorrow hinner ih =>
      cases hwrite with
      | cyclicMutBorrow hv hp hout hw =>
          cases hv
          injection hp with _ hp
          subst hp
          subst hout
          cases hf with
          | cyclicMutBorrow he hY hcs hsub hin =>
              cases he
              refine .cyclicMutBorrow rfl hY hcs hsub ?_
              rw [hinner.hiddenOf_write hw]
              exact ih hw hin
          | _ => simp only [reduceCtorEq] at *
      | _ => simp only [reduceCtorEq] at *
  | cyclicResLoan _ _ =>
      cases hwrite with
      | cyclicResLoan hv hp hout hw =>
          cases hv
          subst hout
          cases hf with
          | cyclicResLoan he hbc =>
              cases he
              exact .cyclicResLoan rfl hbc
          | _ => simp only [reduceCtorEq] at *
      | _ => simp only [reduceCtorEq] at *
  | activatedResBorrow hinner ih =>
      cases hwrite with
      | activatedResBorrow hv hp hout hw =>
          cases hv
          injection hp with _ hp
          subst hp
          subst hout
          cases hf with
          | activatedResBorrow he hbc hin =>
              cases he
              exact .activatedResBorrow rfl hbc (ih hw hin)
          | _ => simp only [reduceCtorEq] at *
      | _ => simp only [reduceCtorEq] at *
  | activatedResLoan hinner ih =>
      cases hwrite with
      | activatedResLoan hv hp hout hw =>
          cases hv
          injection hp with _ hp
          subst hp
          subst hout
          cases hf with
          | activatedResLoan he hnf hloan hin =>
              cases he
              exact .activatedResLoan rfl hnf hloan (ih hw hin)
          | _ => simp only [reduceCtorEq] at *
      | _ => simp only [reduceCtorEq] at *
  | ghost hinner ih =>
      cases hwrite with
      | ghost hv hp hout hw =>
          cases hv
          injection hp with _ hp
          subst hp
          subst hout
          cases hf with
          | ghost he hin =>
              cases he
              exact .ghost rfl (ih hw hin)
          | _ => simp only [reduceCtorEq] at *
      | _ => simp only [reduceCtorEq] at *
  | @tuple vs i c r P hlookup hinner ih =>
      obtain ⟨c', target, hlookup', hw, hout⟩ := Write.inv_fieldTuple hwrite
      subst hout
      obtain rfl := Option.some.inj (hlookup.symm.trans hlookup')
      obtain ⟨hi, hget⟩ := List.getElem?_eq_some_iff.mp hlookup
      cases hf with
      | tuple he hlenY hsumY hfund hlenU hsumU hUs hall =>
          cases he
          refine .tuple rfl (by simpa using hlenY) hsumY (fun j hj hj' => ?_) (by simpa using hlenU)
            hsumU hUs (fun j hj hj' hj'' => ?_)
          · by_cases hji : j = i
            · subst j
              simp only [List.getElem_set_self]
              rw [hinner.hiddenOf_write hw]
              simpa [hget] using hfund i hi hj'
            · simp only [List.getElem_set_ne (fun h => hji h.symm)]
              exact hfund j (by simpa using hj) hj'
          by_cases hji : j = i
          · subst j
            simp only [List.getElem_set_self]
            exact ih hw (by simpa [hget] using hall i hi hj' hj'')
          · simp only [List.getElem_set_ne (fun h => hji h.symm)]
            exact hall j (by simpa using hj) hj' hj''
      | _ => simp only [reduceCtorEq] at *
  | @adt T n cons αs τs vs ηs i c r P hlookup hinner ih =>
      obtain ⟨c', target, hlookup', hw, hout⟩ := Write.inv_fieldAdt hwrite
      subst hout
      obtain rfl := Option.some.inj (hlookup.symm.trans hlookup')
      obtain ⟨hi, hget⟩ := List.getElem?_eq_some_iff.mp hlookup
      cases hf with
      | adt he hd hcons hlenτ hn hlenvs hfold hnil hγ hγcs hΓ' hlenY hlenU hconsY hnconsY hUs hall =>
          cases he
          refine .adt rfl hd hcons hlenτ hn (by simpa using hlenvs) hfold hnil hγ hγcs hΓ'
            (by simpa using hlenY) (by simpa using hlenU)
            (fun hc => ⟨(hconsY hc).1, (hconsY hc).2.1, fun j hj hj' => ?_⟩)
            (fun hc j hj hj' => ?_) hUs (fun j hj hj' hj'' => ?_)
          · by_cases hji : j = i
            · subst j
              simp only [List.getElem_set_self]
              rw [hinner.hiddenOf_write hw]
              simpa [hget] using (hconsY hc).2.2 i hi hj'
            · simp only [List.getElem_set_ne (fun h => hji h.symm)]
              exact (hconsY hc).2.2 j (by simpa using hj) hj'
          · rw [hnconsY hc j (by simpa using hj) hj']
            by_cases hji : j = i
            · subst j
              simp only [List.getElem_set_self, hget]
              rw [hinner.hiddenOf_write hw]
            · simp only [List.getElem_set_ne (fun h => hji h.symm)]
          by_cases hji : j = i
          · subst j
            simp only [List.getElem_set_self]
            exact ih hw (by simpa [hget] using hall i hi hj' hj'')
          · simp only [List.getElem_set_ne (fun h => hji h.symm)]
            exact hall j (by simpa using hj) hj' hj''
      | _ => simp only [reduceCtorEq] at *

private theorem hiddenWrap_toBC {c out' v_a : Value} {P : PathElems} {ℓ : LoanId}
    {β : Option Lifetime} (hpath : HiddenWrapPath c P v_a)
    (hw : Write c P (.shrLoan false ℓ β v_a) out') : out'.toBC = c.toBC :=
  hw.toBC_congr hpath.read (by simp only [Value.toBC])

/-- A hidden-wrap path continues into the child on its first element. -/
theorem HiddenWrapPath.step {u c r : Value} {e : PathElem} {Q : PathElems}
    (h : HiddenWrapPath u (e :: Q) r) (hc : u.childAt e = some c) : HiddenWrapPath c Q r := by
  cases h with
  | var hp => simp only [Value.childAt, Option.some.injEq] at hc; subst hc; exact hp
  | ifThenElse hp => simp only [Value.childAt, Option.some.injEq] at hc; subst hc; exact hp
  | box hp => simp only [Value.childAt, Option.some.injEq] at hc; subst hc; exact hp
  | mutBorrow hp => simp only [Value.childAt, Option.some.injEq] at hc; subst hc; exact hp
  | fakeMutLoan hp => simp only [Value.childAt, Option.some.injEq] at hc; subst hc; exact hp
  | shrLoan hp => simp only [Value.childAt, Option.some.injEq] at hc; subst hc; exact hp
  | resLoan hp => simp only [Value.childAt, Option.some.injEq] at hc; subst hc; exact hp
  | virtualMutLoan hp => simp only [Value.childAt, Option.some.injEq] at hc; subst hc; exact hp
  | bot hp => simp only [Value.childAt, Option.some.injEq] at hc; subst hc; exact hp
  | cyclicMutBorrow hp => simp only [Value.childAt, Option.some.injEq] at hc; subst hc; exact hp
  | cyclicResLoan hp => simp only [Value.childAt, Option.some.injEq] at hc; subst hc; exact hp
  | activatedResBorrow hp =>
      simp only [Value.childAt, Option.some.injEq] at hc; subst hc; exact hp
  | activatedResLoan hp =>
      simp only [Value.childAt, Option.some.injEq] at hc; subst hc; exact hp
  | ghost hp => simp only [Value.childAt, Option.some.injEq] at hc; subst hc; exact hp
  | tuple hget hp =>
      simp only [Value.childAt, hget, Option.some.injEq] at hc
      subst hc
      exact hp
  | adt hget hp =>
      simp only [Value.childAt, hget, Option.some.injEq] at hc
      subst hc
      exact hp

/-- **The positional typing survives the hidden-loan wrap**: wrapping the value reached by a
    hidden-wrap path in a hidden shared loan keeps the BC image, the hidden lifetimes and the
    lists held by every node above it (HasType-SharedLoan-Hidden is transparent). -/
theorem HasType.of_hiddenWrap {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx} {Α : BC.LftSet}
    {c out' v_a : Value} {P : PathElems} {ℓ : LoanId} {β : Option Lifetime} {τ : BC.Value}
    (hpath : HiddenWrapPath c P v_a) (hw : Write c P (.shrLoan false ℓ β v_a) out')
    (h : HasType D Δ Γ Α c τ) : HasType D Δ Γ Α out' τ :=
  HasType.write_congr (Ok := fun u Q => HiddenWrapPath u Q v_a)
    (by simp only [Value.toBC]) (by simp only [Value.hiddenAdt])
    (by simp only [Value.retained]) (fun ht => .shrLoanHidden rfl ht)
    (fun hok hc => hok.step hc) (fun hok _ hw' hf => hok.forgettable hw' hf) h hpath
    hpath.read hw

private theorem Value.hwrap_loanId_mem {v : Value} {ℓ : LoanId}
    (h : v.loanId = some ℓ) : ℓ ∈ v.loanSet := by
  rcases Value.loanId_eq_some_iff.mp h with
    ⟨vis, a₀, a, f, ts, rfl⟩ | ⟨vis, A, a, f, ts, rfl⟩ | ⟨vis, a, c, rfl⟩ |
    ⟨res, a₀, a, p, c, vis, b₀, b, f, ts, rfl⟩ | ⟨vis, A, b₀, b, f, ts, c, rfl⟩
  · simp [Value.loanSet, Value.loans]
  · simp [Value.loanSet, Value.loans]
  · simp [Value.loanSet, Value.loans]
  · simp [Value.loanSet, Value.loans]
  · simp [Value.loanSet, Value.loans]

theorem CompatType.hwrap_congr {D : BC.DeclCtx} {v v' : Value} {τ : BC.Value}
    (heq : v'.toBC = v.toBC) (h : CompatType D v τ) : CompatType D v' τ := by
  unfold CompatType at *
  rw [heq]
  exact h

/-- **Well-formedness survives the hidden-loan wrap**, wherever the wrapped
    value sits — including inside the retained content of dead and cyclic
    borrows. The caller supplies the binding-local facts (`hwfOut`, `halOut`);
    every cross-value obligation of `Env.WellFormed` is transported here. -/
theorem Env.WellFormedAndLive.hwrap {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx}
    {Ω : Env} {i : Nat} {b : Binder} {P : PathElems} {root cur out : Value}
    {ℓ' : LoanId} {βw : Option Lifetime}
    (hwf : Env.WellFormedAndLive D Δ Γ Ω)
    (hget : Ω.bindings[i]? = some (b, root)) (hcur : Read root P cur)
    (hwrite : Write root P (.shrLoan false ℓ' βw cur) out)
    (hfresh : ℓ' ∉ Ω.loanSet)
    (hwfOut : out.WellFormed D Δ Γ ∅) (halOut : out.AllValidLifetimes Γ) :
    Env.WellFormedAndLive D Δ Γ (Ω.update i out) := by
  have hl : Ω.lookup i = some root := by
    unfold Env.lookup
    rw [hget]
    rfl
  have hmem : ∀ {p}, p ∈ (Ω.update i out).bindings → p ∈ Ω.bindings ∨ p = (b, out) := by
    intro p hp
    rw [Env.bindings_update _ _ _ hget] at hp
    exact List.mem_or_eq_of_mem_set hp
  refine
    { declsWf := hwf.declsWf
      tyVarsWf := hwf.tyVarsWf
      bindingsWf := ?_
      mlToMb := ?_
      mbToMl := ?_
      cmlToCmb := ?_
      cmbToCml := ?_
      rlToRb := ?_
      rbToRl := ?_
      crlToCrb := ?_
      crbToCrl := ?_
      cmbContent := by
        intro π_b ℓ Α_c β τ_p_0 τ_p τ_c_0 τ_c v_c hr
        obtain ⟨π, c, hr₀, hrel⟩ := Env.hwrap_cyclicMutBorrow_origin hl hcur hwrite rfl hr
        obtain ⟨π_l, vis, α, τ_f, τs, hl', hty⟩ := hwf.cmbContent hr₀
        obtain ⟨ρ, -, hl''⟩ := Env.hwrap_leaf_forward hl hcur hwrite hl'
          (fun e => by cases e with | _ => rfl)
        refine ⟨ρ, vis, α, τ_f, τs, hl'', ?_⟩
        rcases hrel with rfl | ⟨S', hrS', hwS'⟩
        · exact hty
        · exact HasType.of_hiddenWrap hrS'.hiddenWrapPath hwS' hty
      crlContent := by
        intro π_l vis ℓ Α_c β₀ β_l τ_f_l τ_s_l v_c hr
        obtain ⟨π, c, hr₀, hrel⟩ := Env.hwrap_cyclicResLoan_origin hl hcur hwrite rfl hr
        obtain ⟨π_b, β_b, τ_f_b₀, τ_f_b, τ_p, τ_s_b, hb, hty⟩ := hwf.crlContent hr₀
        obtain ⟨ρ, -, hb'⟩ := Env.hwrap_leaf_forward hl hcur hwrite hb
          (fun e => by cases e with | _ => rfl)
        refine ⟨ρ, β_b, τ_f_b₀, τ_f_b, τ_p, τ_s_b, hb', ?_⟩
        rcases hrel with rfl | ⟨S', hrS', hwS'⟩
        · exact hty
        · exact HasType.of_hiddenWrap hrS'.hiddenWrapPath hwS' hty
      loanUnique := ?_
      borrowUnique := ?_
      sbToSl := ?_
      symbolicAgreement := ?_
      symbolicConditionalAgreement := ?_
      conditionalAgreement := ?_
      allLive := ?_ }
  · intro p hp
    rcases hmem hp with h | rfl
    · exact hwf.bindingsWf p h
    · exact hwfOut
  · intro π_l vis ℓ α_l₀ α_l τ_f τs hr
    obtain ⟨π, -, hr₀⟩ := Env.hwrap_leaf_origin hl hcur hwrite hr
      (fun e => by cases e with | _ => rfl)
    obtain ⟨π_b, α_b₀, α_b, τ_p_0, τ_p, v_cur, hb, hrel⟩ := hwf.mlToMb hr₀
    obtain ⟨ρ, c', hb'⟩ := Env.hwrap_mutBorrow_forward hl hcur hwrite hb
    exact ⟨ρ, α_b₀, α_b, τ_p_0, τ_p, c', hb', hrel⟩
  · intro π_b ℓ α_b₀ α_b τ_p_0 τ_p v_cur hr
    obtain ⟨π, c, hr₀⟩ := Env.hwrap_mutBorrow_origin hl hcur hwrite hr
    obtain ⟨π_l, vis, α_l₀, α_l, τ_f, τs, hl', hrel⟩ := hwf.mbToMl hr₀
    obtain ⟨ρ, -, hl''⟩ := Env.hwrap_leaf_forward hl hcur hwrite hl'
      (fun e => by cases e with | _ => rfl)
    exact ⟨ρ, vis, α_l₀, α_l, τ_f, τs, hl'', hrel⟩
  · intro π_l vis ℓ Α_c α τ_f τs hr
    obtain ⟨π, -, hr₀⟩ := Env.hwrap_leaf_origin hl hcur hwrite hr
      (fun e => by cases e with | _ => rfl)
    obtain ⟨π_b, β, τ_p_0, τ_p, τ_c_0, τ_c, v_c, hb, hty⟩ := hwf.cmlToCmb hr₀
    obtain ⟨ρ, c', hb', -⟩ := Env.hwrap_cyclicMutBorrow_forward hl hcur hwrite rfl hb
    exact ⟨ρ, β, τ_p_0, τ_p, τ_c_0, τ_c, c', hb', hty⟩
  · intro π_b ℓ Α_c β τ_p_0 τ_p τ_c_0 τ_c v_c hr
    obtain ⟨π, c, hr₀, -⟩ := Env.hwrap_cyclicMutBorrow_origin hl hcur hwrite rfl hr
    obtain ⟨π_l, vis, α, τ_f, τs, hl', hty⟩ := hwf.cmbToCml hr₀
    obtain ⟨ρ, -, hl''⟩ := Env.hwrap_leaf_forward hl hcur hwrite hl'
      (fun e => by cases e with | _ => rfl)
    exact ⟨ρ, vis, α, τ_f, τs, hl'', hty⟩
  · intro π_l res vis ℓ α₀ β₀ β_l α_l τ_p_l τ_f_l τ_s_l v_c hr
    obtain ⟨π, c, hr₀⟩ := Env.hwrap_resLoan_origin hl hcur hwrite hr
    obtain ⟨π_b, res_b, α_b, β_b, τ_p_b, τ_f_b₀, τ_f_b, τ_s_b, hb, h₁, h₂⟩ := hwf.rlToRb hr₀
    obtain ⟨ρ, -, hb'⟩ := Env.hwrap_leaf_forward hl hcur hwrite hb
      (fun e => by cases e with | _ => rfl)
    exact ⟨ρ, res_b, α_b, β_b, τ_p_b, τ_f_b₀, τ_f_b, τ_s_b, hb', h₁, h₂⟩
  · intro π_b res_b ℓ α₀ α_b β₀ β_b τ_p_b τ_f_b₀ τ_f_b τ_s_b hr
    obtain ⟨π, -, hr₀⟩ := Env.hwrap_leaf_origin hl hcur hwrite hr
      (fun e => by cases e with | _ => rfl)
    obtain ⟨π_l, res, vis, α_l, β_l, τ_p_l, τ_f_l, τ_s_l, v_c, hl', h₁, h₂⟩ :=
      hwf.rbToRl hr₀
    obtain ⟨ρ, c', hl''⟩ := Env.hwrap_resLoan_forward hl hcur hwrite hl'
    exact ⟨ρ, res, vis, α_l, β_l, τ_p_l, τ_f_l, τ_s_l, c', hl'', h₁, h₂⟩
  · intro π_l vis ℓ Α_c β₀ β_l τ_f_l τ_s_l v_c hr
    obtain ⟨π, c, hr₀, hrel⟩ := Env.hwrap_cyclicResLoan_origin hl hcur hwrite rfl hr
    obtain ⟨π_b, β_b, τ_f_b₀, τ_f_b, τ_p, τ_s_b, hb, hty, hsub⟩ := hwf.crlToCrb hr₀
    obtain ⟨ρ, -, hb'⟩ := Env.hwrap_leaf_forward hl hcur hwrite hb
      (fun e => by cases e with | _ => rfl)
    exact ⟨ρ, β_b, τ_f_b₀, τ_f_b, τ_p, τ_s_b, hb', (by
      rcases hrel with rfl | ⟨S', hrS', hwS'⟩
      · exact hty
      · exact hty.imp fun _ hp => ⟨HasType.of_hiddenWrap hrS'.hiddenWrapPath hwS' hp.1, hp.2⟩),
      hsub⟩
  · intro π_b ℓ Α_c β₀ β_b τ_f_b₀ τ_f_b τ_p τ_s_b hr
    obtain ⟨π, -, hr₀⟩ := Env.hwrap_leaf_origin hl hcur hwrite hr
      (fun e => by cases e with | _ => rfl)
    obtain ⟨π_l, vis, β_l, τ_f_l, τ_s_l, v_c, hl', hty, hsub⟩ := hwf.crbToCrl hr₀
    obtain ⟨ρ, c', hl'', hrel⟩ := Env.hwrap_cyclicResLoan_forward hl hcur hwrite rfl hl'
    exact ⟨ρ, vis, β_l, τ_f_l, τ_s_l, c', hl'', (by
      rcases hrel with rfl | ⟨S', hrS', hwS'⟩
      · exact hty
      · exact hty.imp fun _ hp => ⟨HasType.of_hiddenWrap hrS'.hiddenWrapPath hwS' hp.1, hp.2⟩),
      hsub⟩
  · intro π π' ℓ v v' hr hr' hv hv'
    have hside : ∀ {ρ : Path} {w : Value}, EnvRead (Ω.update i out) ρ w →
        w.loanId = some ℓ →
        (ρ = ⟨i, P⟩ ∧ ℓ = ℓ') ∨
        ∃ π₀ w₀, Env.NestedPath i P π₀ ρ ∧ EnvRead Ω π₀ w₀ ∧ w₀.loanId = some ℓ := by
      intro ρ w hr hw
      rcases Env.hwrap_origin hl hcur hwrite hr with
        ⟨hρ, rfl⟩ | ⟨π₀, w₀, hπ, hr₀, rfl | ⟨S, hS, -, hwS⟩⟩
      · simp only [Value.loanId, Option.some.injEq] at hw
        exact .inl ⟨hρ, hw.symm⟩
      · exact .inr ⟨π₀, w, hπ, hr₀, hw⟩
      · exact .inr ⟨π₀, w₀, hπ, hr₀, (hwS.hwrap_loanId hS).symm.trans hw⟩
    have hnot : ∀ {π₀ : Path} {w₀ : Value}, EnvRead Ω π₀ w₀ → w₀.loanId = some ℓ' →
        False := fun hr₀ hw₀ => hfresh (hr₀.loanSet_subset (Value.hwrap_loanId_mem hw₀))
    rcases hside hr hv with ⟨rfl, rfl⟩ | ⟨π₀, w₀, hπ, hr₀, hw₀⟩
    · rcases hside hr' hv' with ⟨rfl, -⟩ | ⟨π₀', w₀', -, hr₀', hw₀'⟩
      · rfl
      · exact (hnot hr₀' hw₀').elim
    · rcases hside hr' hv' with ⟨-, rfl⟩ | ⟨π₀', w₀', hπ', hr₀', hw₀'⟩
      · exact (hnot hr₀ hw₀).elim
      · have he := hwf.loanUnique hr₀ hr₀' hw₀ hw₀'
        subst he
        exact hπ'.functional hπ
  · intro π π' ℓ v v' hr hr' hv hv'
    have hside : ∀ {ρ : Path} {w : Value}, EnvRead (Ω.update i out) ρ w →
        w.mutBorrowId = some ℓ →
        ∃ π₀ w₀, Env.NestedPath i P π₀ ρ ∧ EnvRead Ω π₀ w₀ ∧
          w₀.mutBorrowId = some ℓ := by
      intro ρ w hr hw
      rcases Env.hwrap_origin hl hcur hwrite hr with
        ⟨-, rfl⟩ | ⟨π₀, w₀, hπ, hr₀, rfl | ⟨S, hS, -, hwS⟩⟩
      · simp [Value.mutBorrowId] at hw
      · exact ⟨π₀, w, hπ, hr₀, hw⟩
      · exact ⟨π₀, w₀, hπ, hr₀, (hwS.hwrap_mutBorrowId hS).symm.trans hw⟩
    obtain ⟨π₀, w₀, hπ, hr₀, hw₀⟩ := hside hr hv
    obtain ⟨π₀', w₀', hπ', hr₀', hw₀'⟩ := hside hr' hv'
    have he := hwf.borrowUnique hr₀ hr₀' hw₀ hw₀'
    subst he
    exact hπ'.functional hπ
  · intro π_b ℓ α₀ τ₀ α τ hr
    obtain ⟨π, -, hr₀⟩ := Env.hwrap_leaf_origin hl hcur hwrite hr
      (fun e => by cases e with | _ => rfl)
    obtain ⟨π_l, vis, β, v_l, hl', hle, U, hαU, -⟩ := hwf.sbToSl hr₀
    obtain ⟨ρ, c', hl'', -⟩ := Env.hwrap_shrLoan_forward hl hcur hwrite hl'
    refine ⟨ρ, vis, β, c', hl'', hle, U, hαU, ?_⟩
    -- TODO(exadt-w1): the bounded view and its bounds along a hidden wrap. The view: unchanged,
    -- or (the wrap below the loan) `SharedSubtypeVT.hwrap` and `Value.SatBelow.of_hwrap`
    -- restated on `SharedSubtypeVTB U` / `Value.SatBelowBound`, used through
    -- `SharedSubtypeVTB.UpToSat.map` as for the VT view before the bounded switch. The bounds:
    -- `Value.BoundAt` relocated along the wrap (`Env.hwrap_shrLoan_forward` for the bounding
    -- loan; the logical read crosses the new hidden ADT wrapper, which adds no path condition).
    sorry
  · intro π π' s vis vis' v_lit v'_lit hr hr'
    obtain ⟨π₀, -, hr₀⟩ := Env.hwrap_leaf_origin hl hcur hwrite hr
      (fun e => by cases e with | _ => rfl)
    obtain ⟨π₀', -, hr₀'⟩ := Env.hwrap_leaf_origin hl hcur hwrite hr'
      (fun e => by cases e with | _ => rfl)
    exact hwf.symbolicAgreement hr₀ hr₀'
  · intro π π' s v_lit vis b v τ_i_0 τ hr hr'
    obtain ⟨π₀, -, hr₀⟩ := Env.hwrap_leaf_origin hl hcur hwrite hr
      (fun e => by cases e with | _ => rfl)
    obtain ⟨π₀', c, -, hr₀'⟩ := Env.hwrap_ifThenElse_origin hl hcur hwrite hr'
    exact hwf.symbolicConditionalAgreement hr₀ hr₀'
  · intro π π' s b b' v v' τ_i_0 τ τ'_i_0 τ' hr hr'
    obtain ⟨π₀, c, -, hr₀⟩ := Env.hwrap_ifThenElse_origin hl hcur hwrite hr
    obtain ⟨π₀', c', -, hr₀'⟩ := Env.hwrap_ifThenElse_origin hl hcur hwrite hr'
    exact hwf.conditionalAgreement hr₀ hr₀'
  · intro p hp
    rcases hmem hp with h | rfl
    · exact hwf.allLive p h
    · exact halOut

/-- Well-formedness survives the wrap: the hidden loan is justified by a live
    lifetime of the index the descent reaches at the endpoint, and every
    enclosing node keeps the BC image of its content. The content of dead and
    cyclic borrows is covered too: there the wrap is checked directly against
    the `Value.WellFormed` clause, with no `Subtype` step. -/
theorem HiddenWrapPath.wellFormed {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx}
    {root v_a out : Value} {Pi : PathElems} {Α : BC.LftSet} {ad : Bool}
    {ℓ : LoanId} {β : Lifetime}
    (hpath : HiddenWrapPath root Pi v_a)
    (hwrite : Write root Pi (.shrLoan false ℓ (some β) v_a) out)
    (hwfRoot : root.WellFormed D Δ Γ Α ad)
    (hjust : ∃ γ ∈ Value.alphaAt Γ Α root Pi,
      BC.LftLe Γ (some β) γ ∧ ¬ BC.LftDead Γ γ) :
    out.WellFormed D Δ Γ Α ad := by
  induction hpath generalizing Α ad out with
  | base =>
      cases hwrite with
      | base _ hout =>
          subst hout
          exact ⟨fun _ => Or.inr hjust, hwfRoot⟩
      | _ => simp only [reduceCtorEq] at *
  | var hinner ih =>
      cases hwrite with
      | var hv hp hout hw =>
          cases hv
          injection hp with _ hp
          subst hp
          subst hout
          obtain ⟨τ, hτ, hwfc, hty, hfz, hτwf, hfg⟩ := hwfRoot
          refine ⟨τ, hτ, ih hw hwfc (by simpa only [Value.alphaAt] using hjust), ?_, ?_,
            hτwf, fun h => (hinner.forgettable hw (hfg h)).of_hiddenOf_eq (hinner.hiddenOf_write hw)⟩
          · exact hty.of_hiddenWrap hinner hw
          · exact hfz.write hinner.read hw (fun h => ⟨Or.inl rfl, h⟩)
      | _ => simp only [reduceCtorEq] at *
  | ifThenElse hinner ih =>
      cases hwrite with
      | ifThenElse hv hp hout hw =>
          cases hv
          injection hp with _ hp
          subst hp
          subst hout
          exact ⟨ih hw hwfRoot.1 hjust, hwfRoot.2.1,
            hwfRoot.2.2.1.hwrap_congr (hiddenWrap_toBC hinner hw), hwfRoot.2.2.2⟩
      | _ => simp only [reduceCtorEq] at *
  | box hinner ih =>
      cases hwrite with
      | derefBox hv hp hout hw =>
          cases hv
          injection hp with _ hp
          subst hp
          subst hout
          have h := ih hw (by simpa only [Value.WellFormed] using hwfRoot) hjust
          simpa only [Value.WellFormed] using h
      | _ => simp only [reduceCtorEq] at *
  | mutBorrow hinner ih =>
      cases hwrite with
      | derefMutBorrow hv hp hout hw =>
          cases hv
          injection hp with _ hp
          subst hp
          subst hout
          exact ⟨hwfRoot.1, hwfRoot.2.1.hwrap_congr (hiddenWrap_toBC hinner hw),
            hwfRoot.2.2.1, ih hw hwfRoot.2.2.2.1 hjust, hwfRoot.2.2.2.2⟩
      | _ => simp only [reduceCtorEq] at *
  | fakeMutLoan hinner ih =>
      cases hwrite with
      | fakeMutLoan hv hp hout hw =>
          cases hv
          injection hp with _ hp
          subst hp
          subst hout
          have h := ih hw (by simpa only [Value.WellFormed] using hwfRoot) hjust
          simpa only [Value.WellFormed] using h
      | _ => simp only [reduceCtorEq] at *
  | shrLoan hinner ih =>
      cases hwrite with
      | shrLoan hv hp hout hw =>
          cases hv
          injection hp with _ hp
          subst hp
          subst hout
          exact ⟨hwfRoot.1, ih hw hwfRoot.2 hjust⟩
      | _ => simp only [reduceCtorEq] at *
  | resLoan hinner ih =>
      cases hwrite with
      | resLoan hv hp hout hw =>
          cases hv
          injection hp with _ hp
          subst hp
          subst hout
          have hc := hiddenWrap_toBC hinner hw
          obtain ⟨h₁, h₂, h₃, h₄, h₅, h₆, h₇, h₈, h₉, h₁₀, h₁₁, h₁₂⟩ := hwfRoot
          refine ⟨h₁, h₂, h₃, ih hw h₄ hjust, h₅.hwrap_congr hc, h₆, h₇, fun hres => ?_,
            h₉, h₁₀, h₁₁, h₁₂⟩
          obtain ⟨hdead, hty, hf⟩ := h₈ hres
          exact ⟨hdead, hty.of_hiddenWrap hinner hw,
            (hinner.forgettable hw hf).of_hiddenOf_eq (hinner.hiddenOf_write hw)⟩
      | _ => simp only [reduceCtorEq] at *
  | virtualMutLoan hinner ih =>
      cases hwrite with
      | virtualMutLoan hv hp hout hw =>
          cases hv
          injection hp with _ hp
          subst hp
          subst hout
          obtain ⟨h₁, h₂, h₃, h₄, h₅, h₆, h₇⟩ := hwfRoot
          exact ⟨ih hw h₁ hjust, h₂,
            h₃.of_hiddenWrap hinner hw, h₄,
            (hinner.forgettable hw h₅).of_hiddenOf_eq (hinner.hiddenOf_write hw), h₆, h₇⟩
      | _ => simp only [reduceCtorEq] at *
  | bot hinner ih =>
      cases hwrite with
      | bot hv hp hout hw =>
          cases hv
          injection hp with _ hp
          subst hp
          subst hout
          obtain ⟨h₁, h₂, h₃, h₄⟩ := hwfRoot
          exact ⟨(hinner.forgettable hw h₁).of_hiddenOf_eq (hinner.hiddenOf_write hw), h₂.hwrap_congr (hiddenWrap_toBC hinner hw),
            ih hw h₃ hjust, h₄⟩
      | _ => simp only [reduceCtorEq] at *
  | cyclicMutBorrow hinner ih =>
      cases hwrite with
      | cyclicMutBorrow hv hp hout hw =>
          cases hv
          injection hp with _ hp
          subst hp
          subst hout
          obtain ⟨h₁, h₂, h₃, h₄, h₅, h₆⟩ := hwfRoot
          exact ⟨h₁, h₂, h₃.of_hiddenWrap hinner hw,
            ih hw h₄ hjust, h₅, h₆⟩
      | _ => simp only [reduceCtorEq] at *
  | cyclicResLoan hinner ih =>
      cases hwrite with
      | cyclicResLoan hv hp hout hw =>
          cases hv
          injection hp with _ hp
          subst hp
          subst hout
          obtain ⟨h₁, h₂, h₃, h₄, h₅, h₆, h₇⟩ := hwfRoot
          exact ⟨h₁, h₂, h₃, ih hw h₄ hjust,
            (hinner.forgettable hw h₅).of_hiddenOf_eq (hinner.hiddenOf_write hw), h₆, h₇⟩
      | _ => simp only [reduceCtorEq] at *
  | activatedResBorrow hinner ih =>
      cases hwrite with
      | activatedResBorrow hv hp hout hw =>
          cases hv
          injection hp with _ hp
          subst hp
          subst hout
          exact ⟨hwfRoot.1, ih hw hwfRoot.2.1 hjust,
            hwfRoot.2.2.of_hiddenWrap hinner hw⟩
      | _ => simp only [reduceCtorEq] at *
  | activatedResLoan hinner ih =>
      cases hwrite with
      | activatedResLoan hv hp hout hw =>
          cases hv
          injection hp with _ hp
          subst hp
          subst hout
          exact ⟨hwfRoot.1, hwfRoot.2.1, ih hw hwfRoot.2.2.1 hjust,
            hwfRoot.2.2.2.of_hiddenWrap hinner hw⟩
      | _ => simp only [reduceCtorEq] at *
  | ghost hinner ih =>
      cases hwrite with
      | ghost hv hp hout hw =>
          cases hv
          injection hp with _ hp
          subst hp
          subst hout
          exact (ih hw hwfRoot hjust :)
      | _ => simp only [reduceCtorEq] at *
  | @tuple vs i c r P hlookup hinner ih =>
      obtain ⟨c', target, hlookup', hw, hout⟩ := Write.inv_fieldTuple hwrite
      subst hout
      obtain rfl := Option.some.inj (hlookup.symm.trans hlookup')
      obtain ⟨hi, hget⟩ := List.getElem?_eq_some_iff.mp hlookup
      refine Values.WellFormed.set
        (by simpa only [Value.WellFormed] using hwfRoot) hi ?_
      have hcompRoot :=
        Values.WellFormed.get (by simpa only [Value.WellFormed] using hwfRoot) _ hi
      rw [hget] at hcompRoot
      exact ih hw hcompRoot (by simpa only [Value.alphaAt, hlookup] using hjust)
  | @adt T n cons αs τs vs ηs i c r P hlookup hinner ih =>
      obtain ⟨c', target, hlookup', hw, hout⟩ := Write.inv_fieldAdt hwrite
      subst hout
      obtain rfl := Option.some.inj (hlookup.symm.trans hlookup')
      obtain ⟨hi, hget⟩ := List.getElem?_eq_some_iff.mp hlookup
      have hc : target.toBC = vs[i].toBC := by
        rw [hget]
        exact hiddenWrap_toBC hinner hw
      obtain ⟨⟨T_d, hd, hcons, hαs, hτs, hn, hηs, hall⟩, hvs, hτwf⟩ := hwfRoot
      refine ⟨⟨T_d, hd, hcons, hαs, hτs, hn, hηs, fun τf hτf => ?_⟩,
        Values.WellFormed.set hvs hi ?_, hτwf⟩
      · obtain ⟨hlen, hcompat, hfold⟩ := hall τf hτf
        refine ⟨by simpa using hlen, fun k hk hk' => ?_,
          fun hc' => ⟨(hfold hc').1, (hfold hc').2.1, fun k hk hk' => ?_⟩⟩
        · by_cases hki : k = i
          · subst k
            simp only [List.getElem_set_self]
            exact (hcompat i hi hk').hwrap_congr hc
          · simp only [List.getElem_set_ne (fun h => hki h.symm)]
            exact hcompat k (by simpa using hk) hk'
        · by_cases hki : k = i
          · subst k
            simp only [List.getElem_set_self]
            have hfield := (hfold hc').2.2 i hi hk'
            rw [hget] at hfield
            exact hfield.of_hiddenWrap hinner hw
          · simp only [List.getElem_set_ne (fun h => hki h.symm)]
            exact (hfold hc').2.2 k (by simpa using hk) hk'
      · have hcompRoot := Values.WellFormed.get hvs _ hi
        rw [hget] at hcompRoot
        exact ih hw hcompRoot (by simpa only [Value.alphaAt, hlookup] using hjust)

private theorem Write.hiddenWrap_source_mutBorrow
    {source new : Value} {Pi : PathElems}
    {k : LoanId} {α₀ : Lifetime} {α : Option Lifetime}
    {τ_p_0 τ_p : BC.Value} {current : Value}
    (hwrite : Write source Pi new (.mutBorrow k α₀ α τ_p_0 τ_p current))
    (hPi : Pi ≠ []) :
    ∃ sourceCurrent, source = .mutBorrow k α₀ α τ_p_0 τ_p sourceCurrent := by
  cases hwrite with
  | base hPi' hout => exact (hPi hPi').elim
  | derefMutBorrow hsource hpath hout hinner =>
      injection hout
      subst_vars
      exact ⟨_, rfl⟩
  | _ => simp only [reduceCtorEq] at *

private theorem Write.hiddenWrap_not_sharedBorrow
    {source new : Value} {Pi : PathElems}
    {k : LoanId} {α₀ : Lifetime}
    {τ₀ : BC.Value} {α : Option Lifetime} {τ : BC.Value}
    (hwrite : Write source Pi new (.shrBorrow k α₀ τ₀ α τ))
    (hPi : Pi ≠ []) :
    False := by
  cases hwrite with
  | base hPi' hout => exact hPi hPi'
  | _ => simp only [reduceCtorEq] at *

theorem Write.mutBorrowLinked_hiddenWrap {D : BC.DeclCtx} {Δ : TyVarCtx}
    {Γ : LftCtx} {Ω : Env}
    {root out v_l : Value} {Pi : PathElems}
    {ℓ : LoanId} {β : Option Lifetime}
    (hwrite : Write root Pi (.shrLoan false ℓ β v_l) out)
    (hsource : root.MutBorrowLinked D Δ Γ Ω)
    (hvalue : v_l.MutBorrowLinked D Δ Γ Ω) :
    out.MutBorrowLinked D Δ Γ Ω := by
  intro Q k α₀ α' τ_p_0 τ_p current hread
  rcases write_read_cases hwrite hread with
    ⟨_, hreadSource⟩ |
    ⟨suffix, hQ, hreadNew⟩ |
    ⟨suffix, _, hsuffix, mid, hmid, hwriteMid⟩
  · exact hsource hreadSource
  · subst Q
    cases hreadNew with
    | shrLoan hv hP hinner =>
        injection hv
        subst_vars
        exact hvalue hinner
    | _ => simp only [reduceCtorEq] at *
  · obtain ⟨sourceCurrent, hsourceEq⟩ :=
      hwriteMid.hiddenWrap_source_mutBorrow hsuffix
    subst mid
    exact hsource hmid

theorem Write.sharedBorrowLinked_hiddenWrap {D : BC.DeclCtx} {Δ : TyVarCtx}
    {Γ : LftCtx} {Ω : Env}
    {root out v_l : Value} {Pi : PathElems}
    {ℓ : LoanId} {β : Option Lifetime}
    (hwrite : Write root Pi (.shrLoan false ℓ β v_l) out)
    (hsource : root.SharedBorrowLinked D Δ Γ Ω)
    (hvalue : v_l.SharedBorrowLinked D Δ Γ Ω) :
    out.SharedBorrowLinked D Δ Γ Ω := by
  intro Q k α₀ τ₀ α' τ hread
  rcases write_read_cases hwrite hread with
    ⟨_, hreadSource⟩ |
    ⟨suffix, hQ, hreadNew⟩ |
    ⟨suffix, _, hsuffix, mid, _, hwriteMid⟩
  · exact hsource hreadSource
  · subst Q
    cases hreadNew with
    | shrLoan hv hP hinner =>
        injection hv
        subst_vars
        exact hvalue hinner
    | _ => simp only [reduceCtorEq] at *
  · exact (hwriteMid.hiddenWrap_not_sharedBorrow hsuffix).elim

theorem HiddenWrapPath.append {root v w : Value} {Q R : PathElems}
    (h₁ : HiddenWrapPath root Q v) (h₂ : HiddenWrapPath v R w) :
    HiddenWrapPath root (Q ++ R) w := by
  induction h₁ with
  | base => exact h₂
  | var _ ih => exact .var (ih h₂)
  | ifThenElse _ ih => exact .ifThenElse (ih h₂)
  | box _ ih => exact .box (ih h₂)
  | mutBorrow _ ih => exact .mutBorrow (ih h₂)
  | fakeMutLoan _ ih => exact .fakeMutLoan (ih h₂)
  | shrLoan _ ih => exact .shrLoan (ih h₂)
  | resLoan _ ih => exact .resLoan (ih h₂)
  | virtualMutLoan _ ih => exact .virtualMutLoan (ih h₂)
  | bot _ ih => exact .bot (ih h₂)
  | cyclicMutBorrow _ ih => exact .cyclicMutBorrow (ih h₂)
  | cyclicResLoan _ ih => exact .cyclicResLoan (ih h₂)
  | activatedResBorrow _ ih => exact .activatedResBorrow (ih h₂)
  | activatedResLoan _ ih => exact .activatedResLoan (ih h₂)
  | ghost _ ih => exact .ghost (ih h₂)
  | tuple hget _ ih => exact .tuple hget (ih h₂)
  | adt hget _ ih => exact .adt hget (ih h₂)

/-- A position the hidden-loan wrap is proved for: the path from the binding's
    root is a `HiddenWrapPath`, and `β` is below a live lifetime of the index
    the well-formedness descent reaches there. -/
def HiddenWrapSite (Γ : LftCtx) (Ω : Env) (β : Lifetime) (π : Path) (v : Value) : Prop :=
  ∃ root, Ω.lookup π.pos = some root ∧ HiddenWrapPath root π.projs v ∧
    ∃ γ ∈ Value.alphaAt Γ ∅ root π.projs, BC.LftLe Γ (some β) γ ∧ ¬ BC.LftDead Γ γ

theorem hiddenWrap_notDead {Γ : LftCtx} {β : Lifetime} {γ : Option Lifetime}
    (hle : BC.LftLe Γ (some β) γ) (hβ : BC.LftLive Γ β) : ¬ BC.LftDead Γ γ := by
  obtain ⟨δ, rfl, hδ⟩ := hle.live_right β rfl hβ
  exact BC.LftLiveNonempty.not_dead hδ

theorem hiddenWrap_mem_filterLe {Γ : LftCtx} {β α₀ : Lifetime} {Α : BC.LftSet}
    (hβ : BC.LftLive Γ β) (hle : BC.LftLe Γ (some β) (some α₀))
    (hjust : ∃ γ ∈ Α, BC.LftLe Γ (some β) γ ∧ ¬ BC.LftDead Γ γ) :
    ∃ γ ∈ BC.LftSet.filterLe Γ (some α₀) Α,
      BC.LftLe Γ (some β) γ ∧ ¬ BC.LftDead Γ γ := by
  obtain ⟨γ, hγ, hβγ, -⟩ := hjust
  refine ⟨some β, ?_, BC.LftLe.refl rfl, hiddenWrap_notDead (BC.LftLe.refl rfl) hβ⟩
  exact BC.LftSet.mem_filterLe.mpr ⟨hβ, hle, γ, hγ, hβγ⟩

theorem Env.WellFormedAndLive.root_wellFormed {D : BC.DeclCtx} {Δ : TyVarCtx}
    {Γ : LftCtx} {Ω : Env} (hwf : Env.WellFormedAndLive D Δ Γ Ω) {i : Nat}
    {root : Value} (hlook : Ω.lookup i = some root) :
    root.WellFormed D Δ Γ ∅ := by
  obtain ⟨⟨b, w₀⟩, hget, heq⟩ := Option.map_eq_some_iff.mp hlook
  change w₀ = root at heq
  subst w₀
  exact hwf.bindingsWf (b, root) (List.mem_of_getElem? hget)

theorem HiddenWrapSite.envRead {Γ : LftCtx} {Ω : Env} {β : Lifetime} {π : Path}
    {v : Value} (hs : HiddenWrapSite Γ Ω β π v) : EnvRead Ω π v := by
  obtain ⟨root, hlook, hpath, -⟩ := hs
  exact EnvRead.base hlook hpath.read

/-- One step of descent keeps the position a site, provided the step is a
    `HiddenWrapPath` step and carries the justification across it. -/
theorem HiddenWrapSite.step {Γ : LftCtx} {Ω : Env} {β : Lifetime} {π : Path}
    {v w : Value} {e : PathElem} (hs : HiddenWrapSite Γ Ω β π v)
    (hstep : HiddenWrapPath v [e] w)
    (hjust : ∀ Α : BC.LftSet,
      (∃ γ ∈ Α, BC.LftLe Γ (some β) γ ∧ ¬ BC.LftDead Γ γ) →
      ∃ γ ∈ Value.alphaAt Γ Α v [e], BC.LftLe Γ (some β) γ ∧ ¬ BC.LftDead Γ γ) :
    HiddenWrapSite Γ Ω β (π ++ [e]) w := by
  obtain ⟨root, hlook, hpath, hj⟩ := hs
  refine ⟨root, by simpa using hlook, by simpa using hpath.append hstep, ?_⟩
  rw [Path.append_projs, Value.alphaAt_append hpath.read]
  exact hjust _ hj

/-- Entering a shared loan the path to which is a `HiddenWrapPath`, with `β`
    below the loan's lifetime: a visible loan inserts its lifetime into the
    index, a hidden one is itself justified by a live lifetime of the index. -/
theorem hiddenWrapSite_enterLoan {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx}
    {Ω : Env} (hwf : Env.WellFormedAndLive D Δ Γ Ω) {β : Lifetime}
    (hβ : BC.LftLive Γ β) {π : Path} {root v : Value} {vis : Bool}
    {ℓ : LoanId} {βl : Option Lifetime}
    (hlook : Ω.lookup π.pos = some root)
    (hpath : HiddenWrapPath root π.projs (.shrLoan vis ℓ βl v))
    (hle : BC.LftLe Γ (some β) βl) :
    HiddenWrapSite Γ Ω β (π ++ [PathElem.loan]) v := by
  have hwfL := Value.WellFormed.read_at (hwf.root_wellFormed hlook) hpath.read hwf.declsWf
  refine ⟨root, by simpa using hlook,
    by simpa using hpath.append (.shrLoan .base), ?_⟩
  rw [Path.append_projs, Value.alphaAt_append hpath.read]
  simp only [Value.alphaAt]
  cases vis with
  | true =>
      exact ⟨βl, by simp, hle, hiddenWrap_notDead hle hβ⟩
  | false =>
      rcases hwfL.1 rfl with ⟨-, hdead⟩ | ⟨γ, hγ, hlγ, hnd⟩
      · exact (hiddenWrap_notDead hle hβ hdead).elim
      · exact ⟨γ, by simpa using hγ, BC.LftLe.trans hle hlγ, hnd⟩

/-- Entering a shared loan read from the environment, with `β` below the
    loan's lifetime, yields a site. -/
theorem hiddenWrapSite_enterLoan_read {D : BC.DeclCtx} {Δ : TyVarCtx}
    {Γ : LftCtx} {Ω : Env} (hwf : Env.WellFormedAndLive D Δ Γ Ω) {β : Lifetime}
    (hβ : BC.LftLive Γ β) {π : Path} {vis : Bool} {ℓ : LoanId}
    {βl : Option Lifetime} {v : Value}
    (hread : EnvRead Ω π (.shrLoan vis ℓ βl v))
    (hle : BC.LftLe Γ (some β) βl) :
    HiddenWrapSite Γ Ω β (π ++ [PathElem.loan]) v := by
  obtain ⟨pos, projs⟩ := π
  cases hread with
  | @base root hlook hrd =>
      exact hiddenWrapSite_enterLoan hwf hβ (π := ⟨pos, projs⟩) hlook hrd.hiddenWrapPath hle

/-- The content of a cyclic mutable borrow is a site as soon as its stored set
    holds a live lifetime above `β`. -/
theorem hiddenWrapSite_cyclicMutBorrow {Γ : LftCtx} {Ω : Env} {β : Lifetime}
    {π : Path} {ℓ : LoanId} {Α_c : BC.LftSet} {βb : Option Lifetime}
    {τ_p_0 τ_p τ_c_0 τ_c : BC.Value} {v : Value}
    (hread : EnvRead Ω π (.cyclicMutBorrow ℓ Α_c βb τ_p_0 τ_p τ_c_0 τ_c v))
    (hjust : ∃ γ ∈ Α_c, BC.LftLe Γ (some β) γ ∧ ¬ BC.LftDead Γ γ) :
    HiddenWrapSite Γ Ω β (π ++ [PathElem.cycle]) v := by
  obtain ⟨pos, projs⟩ := π
  cases hread with
  | @base root hlook hrd =>
      refine ⟨root, by simpa using hlook,
        by simpa using hrd.hiddenWrapPath.append (.cyclicMutBorrow .base), ?_⟩
      rw [Path.append_projs, Value.alphaAt_append hrd]
      simpa only [Value.alphaAt] using hjust

/-- The content of a cyclic reserved loan is a site as soon as its stored set
    holds a live lifetime above `β`. -/
theorem hiddenWrapSite_cyclicResLoan {Γ : LftCtx} {Ω : Env} {β : Lifetime}
    {π : Path} {vis : Bool} {ℓ : LoanId} {Α_c : BC.LftSet} {β₀ βl : Lifetime}
    {τ_f : BC.Value} {τs : List BC.Value} {v : Value}
    (hread : EnvRead Ω π (.cyclicResLoan vis ℓ Α_c β₀ βl τ_f τs v))
    (hjust : ∃ γ ∈ Α_c, BC.LftLe Γ (some β) γ ∧ ¬ BC.LftDead Γ γ) :
    HiddenWrapSite Γ Ω β (π ++ [PathElem.loan]) v := by
  obtain ⟨pos, projs⟩ := π
  cases hread with
  | @base root hlook hrd =>
      refine ⟨root, by simpa using hlook,
        by simpa using hrd.hiddenWrapPath.append (.cyclicResLoan .base), ?_⟩
      rw [Path.append_projs, Value.alphaAt_append hrd]
      simpa only [Value.alphaAt] using hjust

namespace Call

/-- Wrapping a value in place in a fresh hidden shared loan keeps every
binding's BC image (hidden loans are invisible) and its erased validity
(the erased wrapper `SL false ℓ none` carries no lifetime). -/
theorem hiddenWrap_frameTransport {Ω Ω' : Env} {π : Path} {v : Value}
    {ℓ : LoanId} {β : Option Lifetime}
    (hr : EnvRead Ω π v) (hw : EnvWrite Ω π (.shrLoan false ℓ β v) Ω') :
    FrameTransport Ω Ω' := by
  cases hw with
  | @base root target hl hwr hΩ =>
      subst Ω'
      cases hr with
      | @base root' hl' hrd =>
          have hroot := Option.some.inj (hl'.symm.trans hl)
          subst root'
          obtain ⟨⟨b, w₀⟩, hg, heq⟩ := Option.map_eq_some_iff.mp hl
          change w₀ = root at heq
          subst w₀
          refine ⟨(Env.frames_update _ _ _).symm, ?_⟩
          rw [Env.bindings_update _ _ _ hg]
          apply List.forall₂_iff_get.mpr
          refine ⟨by simp, ?_⟩
          intro i hi hi'
          simp only [List.get_eq_getElem]
          by_cases hpos : i = π.pos
          · subst i
            simp only [List.getElem_set_self]
            rw [(List.getElem?_eq_some_iff.mp hg).2]
            refine ⟨rfl, hwr.toBC_congr hrd (by simp only [Value.toBC]), fun Ξ hv => ?_⟩
            exact Value.AllValidLifetimes.write hv hwr.eraseHidden.eraseCyclicSets
              ⟨trivial, Value.AllValidLifetimes.read (Γ := LftCtx.ofBC Ξ) hv
                hrd.eraseHidden.eraseCyclicSets⟩
          · simp [Ne.symm hpos]

end Call

/-- **The hidden-loan wrap preserves the simulation invariant.** Writing
    `SL false ℓ (some β) v_a` in place of the value `v_a` at `π`, for a fresh
    `ℓ` and a live `β`, keeps the environment well formed and live, its
    anonymous bindings droppable, its outer frames frozen, its cycles closed,
    and its BC image unchanged — provided the write path is a
    `HiddenWrapPath` and `β` is below a live lifetime of the index the
    well-formedness descent reaches at `π` (the justification the hidden loan
    needs). -/
theorem hiddenWrap_preserves {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx}
    {Ω Ω' : Env} {π : Path} {root v_a : Value} {ℓ : LoanId} {β : Lifetime}
    (hwf : Env.WellFormedAndLive D Δ Γ Ω)
    (hanon : Env.AnonDroppable D Δ Γ Ω)
    (hfrozen : Env.OuterFramesFrozen Γ Ω)
    (hclosed : Env.ClosedCycles Ω)
    (hlook : Ω.lookup π.pos = some root)
    (hpath : HiddenWrapPath root π.projs v_a)
    (hjust : ∃ γ ∈ Value.alphaAt Γ ∅ root π.projs,
      BC.LftLe Γ (some β) γ ∧ ¬ BC.LftDead Γ γ)
    (hβ : BC.LftLive Γ β)
    (hfresh : Ω.FreshLoan ℓ)
    (hwrite : EnvWrite Ω π (.shrLoan false ℓ (some β) v_a) Ω') :
    Env.WellFormedAndLive D Δ Γ Ω' ∧ Env.AnonDroppable D Δ Γ Ω' ∧
      Env.OuterFramesFrozen Γ Ω' ∧ Env.ClosedCycles Ω' ∧ Ω'.toBC = Ω.toBC := by
  have hreadRoot : Read root π.projs v_a := hpath.read
  have hread : EnvRead Ω π v_a := EnvRead.base hlook hreadRoot
  have htransport := Call.hiddenWrap_frameTransport hread hwrite
  have hclosed' : Env.ClosedCycles Ω' := Env.ClosedCycles.wrap hclosed hread hwrite
  have hfrozen' : Env.OuterFramesFrozen Γ Ω' :=
    Call.binding_validity_outer_frozen htransport.frames
      (htransport.bindings.imp (fun _ _ hp => hp.2.2)) hfrozen
  cases hwrite with
  | @base old out hlook' hw hΩ =>
      obtain rfl : old = root := Option.some.inj (hlook'.symm.trans hlook)
      obtain ⟨⟨b, w₀⟩, hget, heq⟩ := Option.map_eq_some_iff.mp hlook
      change w₀ = old at heq
      subst w₀
      have hrootRead : EnvRead Ω ⟨π.pos, []⟩ old :=
        EnvRead.base hlook (Read.base rfl rfl)
      have hwfRoot : old.WellFormed D Δ Γ ∅ :=
        hwf.bindingsWf (b, old) (List.mem_of_getElem? hget)
      have hΛ : ℓ ∉ Ω.loanSet := by
        unfold Env.FreshLoan at hfresh
        simpa [Env.loanSet] using hfresh
      have hwfOut : out.WellFormed D Δ Γ ∅ := hpath.wellFormed hw hwfRoot hjust
      have halOut : out.AllValidLifetimes Γ :=
        Value.AllValidLifetimes.write (hwf.allLive_of_envRead hrootRead) hw
          ⟨by simpa [BC.LftLiveOpt] using hβ, hwf.allLive_of_envRead hread⟩
      have hforget : b = .anon → Forgettable₀ D Δ (.ext Γ) ∅ false out :=
        fun hb => (hpath.forgettable hw (hanon (List.mem_of_getElem? hget) hb)).of_hiddenOf_eq
          (hpath.hiddenOf_write hw)
      subst hΩ
      refine ⟨Env.WellFormedAndLive.hwrap hwf hget hreadRoot hw hΛ hwfOut halOut, ?_,
        hfrozen', hclosed', ?_⟩
      · intro b' v' hmem hAnon
        rw [Env.bindings_update _ _ _ hget] at hmem
        rcases List.mem_or_eq_of_mem_set hmem with h | h
        · exact hanon h hAnon
        · cases h
          exact hforget hAnon
      · exact (Env.BindingImages.update hget
          (hw.toBC_congr hreadRoot (by simp only [Value.toBC]))).toBC_eq
          (Env.curFrame_bindings_length_update _ _ _)

end BorrowCheck.LLBCA

end
