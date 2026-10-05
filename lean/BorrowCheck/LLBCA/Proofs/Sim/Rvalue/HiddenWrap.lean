module

public import BorrowCheck.LLBCA.Proofs.Sim.Rvalue.SharedReloc
public import BorrowCheck.LLBCA.Proofs.Sim.Rvalue.WrapClosedCycles
public import BorrowCheck.LLBCA.Proofs.Sim.Rvalue.HiddenWrapEnv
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
  | ifThenElse : ∀ {s : SymbolId} {b : Bool} {c r : Value} {τ : BC.Value}
      {P : PathElems},
      HiddenWrapPath c P r →
      HiddenWrapPath (.ifThenElse s b c τ) (.ifThenElse :: P) r
  | box : ∀ {c r : Value} {P : PathElems},
      HiddenWrapPath c P r → HiddenWrapPath (.box c) (.deref :: P) r
  | mutBorrow : ∀ {ℓ : LoanId} {α₀ : Lifetime} {α : Option Lifetime}
      {τ_p : BC.Value} {c r : Value} {P : PathElems},
      HiddenWrapPath c P r →
      HiddenWrapPath (.mutBorrow ℓ α₀ α τ_p c) (.deref :: P) r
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
  | deadMutBorrow : ∀ {α : Option Lifetime} {τ_p τ_c : BC.Value} {c r : Value}
      {P : PathElems},
      HiddenWrapPath c P r →
      HiddenWrapPath (.deadMutBorrow α τ_p τ_c (some c)) (.bot :: P) r
  | deadShrBorrow : ∀ {α : Option Lifetime} {τ : BC.Value} {c r : Value}
      {P : PathElems},
      HiddenWrapPath c P r →
      HiddenWrapPath (.deadShrBorrow α τ (some c)) (.bot :: P) r
  | cyclicMutBorrow : ∀ {ℓ : LoanId} {Α_c : BC.LftSet} {β : Option Lifetime} {τ_p τ_c : BC.Value}
      {c r : Value} {P : PathElems},
      HiddenWrapPath c P r →
      HiddenWrapPath (.cyclicMutBorrow ℓ Α_c β τ_p τ_c c) (.cycle :: P) r
  | cyclicResLoan : ∀ {vis : Bool} {ℓ : LoanId} {Α_c : BC.LftSet} {β₀ β : Lifetime} {τ_f : BC.Value}
      {τs : List BC.Value} {c r : Value} {P : PathElems},
      HiddenWrapPath c P r →
      HiddenWrapPath (.cyclicResLoan vis ℓ Α_c β₀ β τ_f τs c) (.loan :: P) r
  | activatedResBorrow : ∀ {α β : Option Lifetime} {τ_p τ_f : BC.Value}
      {c r : Value} {P : PathElems},
      HiddenWrapPath c P r →
      HiddenWrapPath (.activatedResBorrow α τ_p β τ_f c) (.loan :: P) r
  | activatedResLoan : ∀ {α β : Option Lifetime} {τ_p τ_c τ_f : BC.Value}
      {c r : Value} {P : PathElems},
      HiddenWrapPath c P r →
      HiddenWrapPath (.activatedResLoan α τ_p τ_c β τ_f c) (.loan :: P) r
  | tuple : ∀ {vs : List Value} {i : Nat} {c r : Value} {P : PathElems},
      vs[i]? = some c → HiddenWrapPath c P r →
      HiddenWrapPath (.tuple vs) (.field i :: P) r
  | adt : ∀ {T : String} {n : Nat} {cons : Bool} {αs : Option (List (Option Lifetime))}
      {τs : List BC.Value} {vs : List Value} {i : Nat} {c r : Value}
      {P : PathElems},
      vs[i]? = some c → HiddenWrapPath c P r →
      HiddenWrapPath (.adt T n cons αs τs vs) (.field i :: P) r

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
  | deadMutBorrow _ ih => exact .deadMutBorrow rfl rfl ih
  | deadShrBorrow _ ih => exact .deadShrBorrow rfl rfl ih
  | cyclicMutBorrow _ ih => exact .cyclicMutBorrow rfl rfl ih
  | cyclicResLoan _ ih => exact .cyclicResLoan rfl rfl ih
  | activatedResBorrow _ ih => exact .activatedResBorrow rfl rfl ih
  | activatedResLoan _ ih => exact .activatedResLoan rfl rfl ih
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
  | deadMutBorrow hv hP _ ih =>
      subst hv
      subst hP
      exact .deadMutBorrow ih
  | cyclicMutBorrow hv hP _ ih =>
      subst hv
      subst hP
      exact .cyclicMutBorrow ih
  | deadShrBorrow hv hP _ ih =>
      subst hv
      subst hP
      exact .deadShrBorrow ih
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
    {vs : List Value} {i : Nat} {P : PathElems}
    {new out : Value} (h : Write (.adt T n cons αs τs vs) (.field i :: P) new out) :
    ∃ c c', vs[i]? = some c ∧ Write c P new c' ∧
      out = .adt T n cons αs τs (vs.set i c') := by
  cases h with
  | fieldAdt hv hl hp hout hw =>
      cases hv
      injection hp with he hp
      injection he with he
      subst he
      subst hp
      exact ⟨_, _, hl, hw, hout⟩
  | _ => simp_all

/-- Forgettability survives the wrap: a hidden shared loan is forgotten by
    forgetting its content, and the BC image under every borrow is unchanged. -/
theorem HiddenWrapPath.forgettable {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx}
    {root v_a out : Value} {Pi : PathElems} {Α : BC.LftSet} {ins : Bool}
    {ℓ : LoanId} {β : Option Lifetime}
    (hpath : HiddenWrapPath root Pi v_a)
    (hwrite : Write root Pi (.shrLoan false ℓ β v_a) out)
    (hf : Forgettable D Δ Γ Α ins root) :
    Forgettable D Δ Γ Α ins out := by
  induction hpath generalizing Α ins out with
  | base =>
      cases hwrite with
      | base _ hout =>
          subst hout
          exact .shrLoan rfl (fun h => by cases h) hf
      | _ => simp_all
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
          | _ => simp_all
      | _ => simp_all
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
          | _ => simp_all
      | _ => simp_all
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
          | _ => simp_all
      | _ => simp_all
  | mutBorrow hinner ih =>
      cases hwrite with
      | derefMutBorrow hv hp hout hw =>
          cases hv
          injection hp with _ hp
          subst hp
          subst hout
          cases hf with
          | mutBorrow he hsub hin =>
              cases he
              refine .mutBorrow rfl ?_ (ih hw hin)
              rw [hw.toBC_congr hinner.read (by simp only [Value.toBC])]
              exact hsub
          | _ => simp_all
      | _ => simp_all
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
          | _ => simp_all
      | _ => simp_all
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
          | _ => simp_all
      | _ => simp_all
  | resLoan hinner ih =>
      cases hwrite with
      | resLoan hv hp hout hw =>
          cases hv
          injection hp with _ hp
          subst hp
          subst hout
          cases hf with
          | resLoan he hsub hin hbc =>
              cases he
              refine .resLoan rfl ?_ (ih hw hin) hbc
              rw [hw.toBC_congr hinner.read (by simp only [Value.toBC])]
              exact hsub
          | _ => simp_all
      | _ => simp_all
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
  | deadMutBorrow _ _ =>
      cases hwrite with
      | deadMutBorrow hv hp hout hw =>
          cases hv
          subst hout
          cases hf with
          | deadMutBorrow he hbc =>
              cases he
              exact .deadMutBorrow rfl hbc
          | _ => simp only [reduceCtorEq] at *
      | _ => simp only [reduceCtorEq] at *
  | deadShrBorrow _ _ =>
      cases hwrite with
      | deadShrBorrow hv hp hout hw =>
          subst hout
          exact .deadShrBorrow rfl
      | _ => simp only [reduceCtorEq] at *
  | cyclicMutBorrow _ _ =>
      cases hwrite with
      | cyclicMutBorrow hv hp hout hw =>
          cases hv
          subst hout
          cases hf with
          | cyclicMutBorrow he hsub hbc =>
              cases he
              exact .cyclicMutBorrow rfl hsub hbc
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
          | activatedResLoan he hbc hin =>
              cases he
              exact .activatedResLoan rfl hbc (ih hw hin)
          | _ => simp only [reduceCtorEq] at *
      | _ => simp only [reduceCtorEq] at *
  | @tuple vs i c r P hlookup hinner ih =>
      obtain ⟨c', target, hlookup', hw, hout⟩ := Write.inv_fieldTuple hwrite
      subst hout
      obtain rfl := Option.some.inj (hlookup.symm.trans hlookup')
      obtain ⟨hi, hget⟩ := List.getElem?_eq_some_iff.mp hlookup
      cases hf with
      | tuple he hall =>
          cases he
          refine .tuple rfl (fun j hj => ?_)
          by_cases hji : j = i
          · subst j
            simp only [List.getElem_set_self]
            exact ih hw (by simpa [hget] using hall i hi)
          · simp only [List.getElem_set_ne (fun h => hji h.symm)]
            exact hall j (by simpa using hj)
      | _ => simp_all
  | @adt T n cons αs τs vs i c r P hlookup hinner ih =>
      obtain ⟨c', target, hlookup', hw, hout⟩ := Write.inv_fieldAdt hwrite
      subst hout
      obtain rfl := Option.some.inj (hlookup.symm.trans hlookup')
      obtain ⟨hi, hget⟩ := List.getElem?_eq_some_iff.mp hlookup
      cases hf with
      | adt he hd hcons hlenτ hn hlenvs hfold hall =>
          cases he
          refine .adt rfl hd hcons hlenτ hn (by simpa using hlenvs) hfold
            (fun j hj => ?_)
          by_cases hji : j = i
          · subst j
            simp only [List.getElem_set_self]
            exact ih hw (by simpa [hget] using hall i hi)
          · simp only [List.getElem_set_ne (fun h => hji h.symm)]
            exact hall j (by simpa using hj)
      | _ => simp_all

private theorem hiddenWrap_toBC {c out' v_a : Value} {P : PathElems} {ℓ : LoanId}
    {β : Option Lifetime} (hpath : HiddenWrapPath c P v_a)
    (hw : Write c P (.shrLoan false ℓ β v_a) out') : out'.toBC = c.toBC :=
  hw.toBC_congr hpath.read (by simp only [Value.toBC])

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
            hτwf, fun h => hinner.forgettable hw (hfg h)⟩
          · change BC.Subtype _ _ _ _ _ _
            rw [hiddenWrap_toBC hinner hw]
            exact hty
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
            hwfRoot.2.2.hwrap_congr (hiddenWrap_toBC hinner hw)⟩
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
            ih hw hwfRoot.2.2.1 hjust, hwfRoot.2.2.2⟩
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
          exact ⟨hdead, hty.hwrap_congr hc, hinner.forgettable hw hf⟩
      | _ => simp only [reduceCtorEq] at *
  | virtualMutLoan hinner ih =>
      cases hwrite with
      | virtualMutLoan hv hp hout hw =>
          cases hv
          injection hp with _ hp
          subst hp
          subst hout
          obtain ⟨h₁, h₂, h₃, h₄, h₅, h₆, h₇⟩ := hwfRoot
          exact ⟨ih hw h₁ hjust, h₂, h₃.hwrap_congr (hiddenWrap_toBC hinner hw), h₄,
            hinner.forgettable hw h₅, h₆, h₇⟩
      | _ => simp only [reduceCtorEq] at *
  | bot hinner ih =>
      cases hwrite with
      | bot hv hp hout hw =>
          cases hv
          injection hp with _ hp
          subst hp
          subst hout
          obtain ⟨h₁, h₂, h₃, h₄⟩ := hwfRoot
          exact ⟨hinner.forgettable hw h₁, h₂.hwrap_congr (hiddenWrap_toBC hinner hw),
            ih hw h₃ hjust, h₄⟩
      | _ => simp only [reduceCtorEq] at *
  | deadMutBorrow hinner ih =>
      cases hwrite with
      | deadMutBorrow hv hp hout hw =>
          cases hv
          injection hp with _ hp
          subst hp
          subst hout
          obtain ⟨h₁, h₂, h₃, h₄, h₅, h₆, h₇⟩ := hwfRoot
          exact ⟨h₁, h₂, h₃.hwrap_congr (hiddenWrap_toBC hinner hw),
            hinner.forgettable hw h₄, ih hw h₅ hjust, h₆, h₇⟩
      | _ => simp only [reduceCtorEq] at *
  | deadShrBorrow hinner ih =>
      cases hwrite with
      | deadShrBorrow hv hp hout hw =>
          cases hv
          injection hp with _ hp
          subst hp
          subst hout
          obtain ⟨h₁, h₂, h₃, h₄, h₅⟩ := hwfRoot
          exact ⟨h₁, h₂.hwrap_congr (hiddenWrap_toBC hinner hw),
            hinner.forgettable hw h₃, ih hw h₄ hjust, h₅⟩
      | _ => simp only [reduceCtorEq] at *
  | cyclicMutBorrow hinner ih =>
      cases hwrite with
      | cyclicMutBorrow hv hp hout hw =>
          cases hv
          injection hp with _ hp
          subst hp
          subst hout
          obtain ⟨h₁, h₂, h₃, h₄, h₅, h₆⟩ := hwfRoot
          exact ⟨h₁, h₂, h₃.hwrap_congr (hiddenWrap_toBC hinner hw), ih hw h₄ hjust, h₅, h₆⟩
      | _ => simp only [reduceCtorEq] at *
  | cyclicResLoan hinner ih =>
      cases hwrite with
      | cyclicResLoan hv hp hout hw =>
          cases hv
          injection hp with _ hp
          subst hp
          subst hout
          obtain ⟨h₁, h₂, h₃, h₄, h₅, h₆, h₇⟩ := hwfRoot
          exact ⟨h₁, h₂, h₃, ih hw h₄ hjust, hinner.forgettable hw h₅, h₆, h₇⟩
      | _ => simp only [reduceCtorEq] at *
  | activatedResBorrow hinner ih =>
      cases hwrite with
      | activatedResBorrow hv hp hout hw =>
          cases hv
          injection hp with _ hp
          subst hp
          subst hout
          exact ⟨hwfRoot.1, ih hw hwfRoot.2.1 hjust,
            hwfRoot.2.2.hwrap_congr (hiddenWrap_toBC hinner hw)⟩
      | _ => simp only [reduceCtorEq] at *
  | activatedResLoan hinner ih =>
      cases hwrite with
      | activatedResLoan hv hp hout hw =>
          cases hv
          injection hp with _ hp
          subst hp
          subst hout
          exact ⟨hwfRoot.1, hwfRoot.2.1, ih hw hwfRoot.2.2.1 hjust,
            hwfRoot.2.2.2.hwrap_congr (hiddenWrap_toBC hinner hw)⟩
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
  | @adt T n cons αs τs vs i c r P hlookup hinner ih =>
      obtain ⟨c', target, hlookup', hw, hout⟩ := Write.inv_fieldAdt hwrite
      subst hout
      obtain rfl := Option.some.inj (hlookup.symm.trans hlookup')
      obtain ⟨hi, hget⟩ := List.getElem?_eq_some_iff.mp hlookup
      have hc : target.toBC = vs[i].toBC := by
        rw [hget]
        exact hiddenWrap_toBC hinner hw
      obtain ⟨⟨T_d, hd, hcons, hαs, hτs, hn, hall⟩, hvs, hτwf⟩ := hwfRoot
      refine ⟨⟨T_d, hd, hcons, hαs, hτs, hn, fun τf hτf => ?_⟩,
        Values.WellFormed.set hvs hi ?_, hτwf⟩
      · obtain ⟨hlen, hcompat, hfold⟩ := hall τf hτf
        refine ⟨by simpa using hlen, fun k hk hk' => ?_, fun hc' k hk hk' => ?_⟩
        · by_cases hki : k = i
          · subst k
            simp only [List.getElem_set_self]
            exact (hcompat i hi hk').hwrap_congr hc
          · simp only [List.getElem_set_ne (fun h => hki h.symm)]
            exact hcompat k (by simpa using hk) hk'
        · by_cases hki : k = i
          · subst k
            simp only [List.getElem_set_self]
            exact (hfold hc' i hi hk').hwrap_congr hc
          · simp only [List.getElem_set_ne (fun h => hki h.symm)]
            exact hfold hc' k (by simpa using hk) hk'
      · have hcompRoot := Values.WellFormed.get hvs _ hi
        rw [hget] at hcompRoot
        exact ih hw hcompRoot (by simpa only [Value.alphaAt, hlookup] using hjust)

private theorem Write.hiddenWrap_source_mutBorrow
    {source new : Value} {Pi : PathElems}
    {k : LoanId} {α₀ : Lifetime} {α : Option Lifetime}
    {τ_p : BC.Value} {current : Value}
    (hwrite : Write source Pi new (.mutBorrow k α₀ α τ_p current))
    (hPi : Pi ≠ []) :
    ∃ sourceCurrent, source = .mutBorrow k α₀ α τ_p sourceCurrent := by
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
  intro Q k α₀ α' τ_p current hread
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
  | deadMutBorrow _ ih => exact .deadMutBorrow (ih h₂)
  | deadShrBorrow _ ih => exact .deadShrBorrow (ih h₂)
  | cyclicMutBorrow _ ih => exact .cyclicMutBorrow (ih h₂)
  | cyclicResLoan _ ih => exact .cyclicResLoan (ih h₂)
  | activatedResBorrow _ ih => exact .activatedResBorrow (ih h₂)
  | activatedResLoan _ ih => exact .activatedResLoan (ih h₂)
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
  have hwfL := Value.WellFormed.read_at (hwf.root_wellFormed hlook) hpath.read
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
    {τ_p τ_c : BC.Value} {v : Value}
    (hread : EnvRead Ω π (.cyclicMutBorrow ℓ Α_c βb τ_p τ_c v))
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

/-- A walk at `.deref β` from inside a visible shared loan of lifetime above `β`
    to `π_t`: the premise of `Env.WellFormed.cyclicSetComplete`. -/
def HiddenWrapReach (Γ : LftCtx) (Ω : Env) (β : Lifetime) (w : Value) (π_t : Path) : Prop :=
  ∃ (π_s : Path) (ℓ_s : LoanId) (g' : Lifetime) (v_s : Value) (P_s : Projs),
    EnvRead Ω π_s (.shrLoan true ℓ_s (some g') v_s) ∧ BC.LftLe Γ (some β) (some g') ∧
    PlaceEval Γ Ω (π_s ++ [PathElem.loan]) v_s P_s (.deref β) w π_t

/-- The trivial reach: the walk from inside a visible shared loan is empty. -/
theorem HiddenWrapReach.of_visible {Γ : LftCtx} {Ω : Env} {β : Lifetime} {π : Path}
    {ℓ : LoanId} {g' : Lifetime} {v : Value}
    (hread : EnvRead Ω π (.shrLoan true ℓ (some g') v))
    (hle : BC.LftLe Γ (some β) (some g')) :
    ∀ {Q : Projs} {w : Value} {π_t : Path},
      PlaceEval Γ Ω (π ++ [PathElem.loan]) v Q (.deref β) w π_t →
      HiddenWrapReach Γ Ω β w π_t := by
  intro Q w π_t h
  exact ⟨π, ℓ, g', v, Q, hread, hle, h⟩

/-- A walk reaching a cyclic anchor from inside a visible shared loan above `β`
    makes the stored set justify `β` (`Env.WellFormed.cyclicSetComplete`). -/
theorem HiddenWrapReach.justify_cml {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx}
    {Ω : Env} (hwf : Env.WellFormedAndLive D Δ Γ Ω) {β : Lifetime}
    (hβ : BC.LftLive Γ β) {π : Path} {vis : Bool} {ℓ : LoanId} {Α_c : BC.LftSet}
    {α : Option Lifetime} {τ_f : BC.Value} {τs : List BC.Value}
    (hread : EnvRead Ω π (.cyclicMutLoan vis ℓ Α_c α τ_f τs))
    (hr : HiddenWrapReach Γ Ω β (.cyclicMutLoan vis ℓ Α_c α τ_f τs) π) :
    ∃ γ ∈ Α_c, BC.LftLe Γ (some β) γ ∧ ¬ BC.LftDead Γ γ := by
  obtain ⟨π_s, ℓ_s, g', v_s, P_s, hsl, hle, hwalk⟩ := hr
  obtain ⟨g'', hmem, hle''⟩ :=
    hwf.toWellFormed.cyclicSetComplete.1 hread hsl hβ hle hwalk
  exact ⟨some g'', hmem, hle'', hiddenWrap_notDead hle'' hβ⟩

/-- The reserved counterpart of `HiddenWrapReach.justify_cml`. -/
theorem HiddenWrapReach.justify_crb {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx}
    {Ω : Env} (hwf : Env.WellFormedAndLive D Δ Γ Ω) {β : Lifetime}
    (hβ : BC.LftLive Γ β) {π : Path} {ℓ : LoanId} {Α_c : BC.LftSet}
    {β₀ : Lifetime} {β_b : Option Lifetime} {τ_b τ_p : BC.Value} {τs : List BC.Value}
    (hread : EnvRead Ω π (.cyclicResBorrow ℓ Α_c β₀ β_b τ_b τ_p τs))
    (hr : HiddenWrapReach Γ Ω β (.cyclicResBorrow ℓ Α_c β₀ β_b τ_b τ_p τs) π) :
    ∃ γ ∈ Α_c, BC.LftLe Γ (some β) γ ∧ ¬ BC.LftDead Γ γ := by
  obtain ⟨π_s, ℓ_s, g', v_s, P_s, hsl, hle, hwalk⟩ := hr
  obtain ⟨g'', hmem, hle''⟩ :=
    hwf.toWellFormed.cyclicSetComplete.2 hread hsl hβ hle hwalk
  exact ⟨some g'', hmem, hle'', hiddenWrap_notDead hle'' hβ⟩

/-- Place evaluation at a dereferencing capability `.deref β`, started at a
    site that some visible shared loan above `β` reaches, ends at a site. The
    continuation `hreach` turns every walk from the current position into a walk
    from that visible loan; at a cyclic jump it supplies the premise of
    `Env.WellFormed.cyclicSetComplete`, which puts a live lifetime above `β`
    into the stored set the content is indexed at. -/
theorem PlaceEval.hiddenWrapSite {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx}
    {Ω : Env} (hwf : Env.WellFormedAndLive D Δ Γ Ω) {β : Lifetime}
    (hβ : BC.LftLive Γ β) {π π'' : Path} {v v' : Value} {P : Projs} {k : Capa}
    (hpe : PlaceEval Γ Ω π v P k v' π'') (hk : k = .deref β)
    (hs : HiddenWrapSite Γ Ω β π v)
    (hreach : ∀ {Q : Projs} {w : Value} {π_t : Path},
      PlaceEval Γ Ω π v Q k w π_t → HiddenWrapReach Γ Ω β w π_t) :
    HiddenWrapSite Γ Ω β π'' v' := by
  induction hpe with
  | base hP hv =>
      subst hv
      exact hs
  | ifThenElse hsrc _ ih =>
      subst hsrc
      exact ih hk (hs.step (.ifThenElse .base) (fun _ h => by simpa [Value.alphaAt] using h))
        (fun h => hreach (.ifThenElse rfl h))
  | derefBox hsrc hP _ ih =>
      subst hsrc
      subst hP
      exact ih hk (hs.step (.box .base) (fun _ h => by simpa [Value.alphaAt] using h))
        (fun h => hreach (.derefBox rfl rfl h))
  | derefMutBorrow _ _ hk' _ _ =>
      subst hk
      rcases hk' with h | h | h
      · cases h
      · cases h
      · cases h
  | derefMutBorrowDerefCapa hsrc hP hkγ hle _ ih =>
      subst hsrc
      subst hP
      subst hk
      cases hkγ
      exact ih rfl (hs.step (.mutBorrow .base) (fun _ h => by
        simpa [Value.alphaAt] using hiddenWrap_mem_filterLe hβ hle h))
        (fun h => hreach (.derefMutBorrowDerefCapa rfl rfl rfl hle h))
  | @derefShrBorrow π₀ πl π₂ v₀ vl v₂ ℓ α₀ τ₀ α βl τ vis P' k₀ hsrc hsl hk' _ ih =>
      subst hsrc
      subst hk
      have hle : BC.LftLe Γ (some β) (some α₀) := by
        rcases hk' with h | ⟨γ, h, hγ⟩
        · cases h
        · cases h
          exact hγ
      obtain ⟨πl', vis', βl', vl', hsl', hα₀l, -⟩ :=
        hwf.sharedBorrowLinked_of_envRead hs.envRead (Read.base rfl rfl)
      have hπ := hwf.toWellFormed.slUnique hsl hsl'
      rw [hπ] at hsl'
      have hdet := EnvRead.det hsl hsl'
      injection hdet with hvis hℓ hβl hvl
      subst hβl
      exact ih rfl (hiddenWrapSite_enterLoan_read hwf hβ hsl (BC.LftLe.trans hle hα₀l))
        (fun h => hreach (.derefShrBorrow rfl hsl hk' h))
  | enterDeadMutBorrow hsrc hk' _ ih =>
      subst hsrc
      exact ih hk (hs.step (.deadMutBorrow .base) (fun _ h => by
        simpa [Value.alphaAt] using h))
        (fun h => hreach (.enterDeadMutBorrow rfl hk' h))
  | enterDeadShrBorrow hsrc hk' _ ih =>
      subst hsrc
      exact ih hk (hs.step (.deadShrBorrow .base) (fun _ h => by
        simpa [Value.alphaAt] using h))
        (fun h => hreach (.enterDeadShrBorrow rfl hk' h))
  | enterSharedLoan hsrc hk' _ ih =>
      subst hsrc
      exact ih hk (hs.step (.shrLoan .base) (fun _ h => by
        obtain ⟨γ, hγ, hle, hnd⟩ := h
        refine ⟨γ, ?_, hle, hnd⟩
        simp only [Value.alphaAt]
        split
        · exact Finset.mem_insert_of_mem hγ
        · exact hγ))
        (fun h => hreach (.enterSharedLoan rfl hk' h))
  | enterVirtualMutLoan hsrc hk' _ ih =>
      subst hsrc
      exact ih hk (hs.step (.virtualMutLoan .base) (fun _ h => by
        simpa [Value.alphaAt] using h))
        (fun h => hreach (.enterVirtualMutLoan rfl hk' h))
  | enterFakeMutLoan hsrc _ ih =>
      subst hsrc
      exact ih hk (hs.step (.fakeMutLoan .base) (fun _ h => by simpa [Value.alphaAt] using h))
        (fun h => hreach (.enterFakeMutLoan rfl h))
  | cyclicMutLoan hsrc hcmb _ ih =>
      subst hsrc
      have hjust := HiddenWrapReach.justify_cml hwf hβ hs.envRead (hreach (.base rfl rfl))
      exact ih hk (hiddenWrapSite_cyclicMutBorrow hcmb hjust)
        (fun h => hreach (.cyclicMutLoan rfl hcmb h))
  | enterVirtualBottom hsrc _ ih =>
      subst hsrc
      exact ih hk (hs.step (.bot .base) (fun _ h => by simpa [Value.alphaAt] using h))
        (fun h => hreach (.enterVirtualBottom rfl h))
  | enterActivatedResBorrow hsrc _ ih =>
      subst hsrc
      exact ih hk (hs.step (.activatedResBorrow .base) (fun _ h => by
        simpa [Value.alphaAt] using h))
        (fun h => hreach (.enterActivatedResBorrow rfl h))
  | cyclicResBorrow hsrc hP hk' hcrl _ ih =>
      subst hsrc
      subst hP
      have hjust := HiddenWrapReach.justify_crb hwf hβ hs.envRead (hreach (.base rfl rfl))
      exact ih hk (hiddenWrapSite_cyclicResLoan hcrl hjust)
        (fun h => hreach (.cyclicResBorrow rfl rfl hk' hcrl h))
  | @enterReservedLoan π₀ π₂ v₀ v_c v₂ res vis ℓ α₀ β₀ α βr τ_p τ_f τs P k₀
      hsrc hk' _ ih =>
      subst hsrc
      subst hk
      rcases hk' with h | h | h | ⟨γ, h, hle⟩
      · cases h
      · cases h
      · cases h
      · cases h
        exact ih rfl (hs.step (.resLoan .base) (fun _ h => by
          simpa [Value.alphaAt] using hiddenWrap_mem_filterLe hβ hle h))
          (fun h => hreach (.enterReservedLoan rfl (Or.inr (Or.inr (Or.inr ⟨β, rfl, hle⟩))) h))
  | enterActivatedResLoan hsrc _ ih =>
      subst hsrc
      exact ih hk (hs.step (.activatedResLoan .base) (fun _ h => by
        simpa [Value.alphaAt] using h))
        (fun h => hreach (.enterActivatedResLoan rfl h))
  | fieldTuple hsrc hget hP _ ih =>
      subst hsrc
      subst hP
      exact ih hk (hs.step (.tuple hget .base) (fun _ h => by
        simpa [Value.alphaAt, hget] using h))
        (fun h => hreach (.fieldTuple rfl hget rfl h))
  | @fieldAdt π₀ π₂ v₀ υ_f v₂ T n cons αs τs υs f P Q k₀ hsrc hget hP _ ih =>
      subst hsrc
      subst hP
      exact ih hk (hs.step (.adt hget .base) (fun _ h => by
        simpa [Value.alphaAt, hget] using h))
        (fun h => hreach (.fieldAdt rfl hget rfl h))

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
            exact Value.AllValidLifetimes.write hv hwr.eraseHidden
              ⟨trivial, Value.AllValidLifetimes.read hv hrd.eraseHidden⟩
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
      have hforget : b = .anon → Forgettable D Δ Γ ∅ false out :=
        fun hb => hpath.forgettable hw (hanon (List.mem_of_getElem? hget) hb)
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
