module

public import BorrowCheck.LLBCA.Proofs.Sim.Rvalue.SharedReloc
public import BorrowCheck.LLBCA.Proofs.Sim.Rvalue.WrapClosedCycles
public import BorrowCheck.LLBCA.Proofs.Sim.Rvalue.HiddenWrapEnv
public import BorrowCheck.LLBCA.Proofs.Sim.Environment.BindingImages
public import BorrowCheck.LLBCA.Proofs.Sim.Call.Frame.FrameRelations
public import BorrowCheck.LLBCA.Proofs.Sim.Move.MoveReloc
public import BorrowCheck.LLBCA.Proofs.Sim.Refinement.RefinementViews
public import BorrowCheck.LLBCA.Proofs.EraseHidden
public import BorrowCheck.LLBCA.Proofs.ExpandTyping
public import BorrowCheck.LLBCA.Proofs.Sim.Reorg.EndLifetimes.Preservation.Preserve
public import BorrowCheck.LLBCA.Proofs.KillStepWrite
public import BorrowCheck.LLBCA.Proofs.KillStepRechoose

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
      {c r : Value} {P : PathElems},
      HiddenWrapPath c P r →
      HiddenWrapPath (.activatedResLoan α τ_p τ_c β τ_f c) (.loan :: P) r
  | tuple : ∀ {vs : List Value} {i : Nat} {c r : Value} {P : PathElems},
      vs[i]? = some c → HiddenWrapPath c P r →
      HiddenWrapPath (.tuple vs) (.field i :: P) r
  | adt : ∀ {T : String} {n : Nat} {cons : Bool} {αs : Option (List (Option Lifetime))}
      {τs : List BC.Value} {vs : List Value} {ηs : List Lifetime} {τ_h_0? : Option BC.Value}
      {i : Nat} {c r : Value} {P : PathElems},
      vs[i]? = some c → HiddenWrapPath c P r →
      HiddenWrapPath (.adt T n cons αs τs vs ηs τ_h_0?) (.field i :: P) r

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
    {vs : List Value} {ηs : List Lifetime} {τ_h_0? : Option BC.Value} {i : Nat} {P : PathElems}
    {new out : Value} (h : Write (.adt T n cons αs τs vs ηs τ_h_0?) (.field i :: P) new out) :
    ∃ c c', vs[i]? = some c ∧ Write c P new c' ∧
      out = .adt T n cons αs τs (vs.set i c') ηs τ_h_0? := by
  cases h with
  | fieldAdt hv hl hp hout hw =>
      cases hv
      injection hp with he hp
      injection he with he
      subst he
      subst hp
      exact ⟨_, _, hl, hw, hout⟩
  | _ => simp_all

/-- Wrapping a sub-value into a shared loan keeps the hidden lists. -/
theorem Write.hiddenLists_shrLoanWrap {root out v_a : Value} {Pi : PathElems}
    {vis : Bool} {ℓ : LoanId} {β : Option Lifetime}
    (hread : Read root Pi v_a) (hwrite : Write root Pi (.shrLoan vis ℓ β v_a) out) :
    out.hiddenLists = root.hiddenLists := by
  apply Value.hiddenLists_congr
  intro η
  constructor
  · rintro ⟨R, T, n, cons, αs?, τs, υs, ηs, τ_h_0?, hr, hη⟩
    rcases Write.read_cases hwrite hr with ⟨-, hr'⟩ | ⟨S, rfl, hS⟩ |
        ⟨S, rfl, hSne, old, hold, hw⟩
    · exact ⟨R, T, n, cons, αs?, τs, υs, ηs, τ_h_0?, hr', hη⟩
    · cases hS with
      | shrLoan hv hp hinner =>
          cases hv
          subst hp
          exact ⟨Pi ++ _, T, n, cons, αs?, τs, υs, ηs, τ_h_0?, hread.append hinner, hη⟩
      | base _ hv => cases hv
      | _ => simp_all
    · obtain ⟨υs₀, rfl⟩ := Write.adt_out_inv hw hSne rfl
      exact ⟨R, T, n, cons, αs?, τs, υs₀, ηs, τ_h_0?, hold, hη⟩
  · rintro ⟨R, T, n, cons, αs?, τs, υs, ηs, τ_h_0?, hr, hη⟩
    by_cases hpre : Pi <+: R
    · obtain ⟨S, rfl⟩ := hpre
      obtain ⟨mid, hmid, hrest⟩ := hr.split
      obtain rfl := Read.det hmid hread
      exact ⟨Pi ++ (.loan :: S), T, n, cons, αs?, τs, υs, ηs, τ_h_0?,
        (Write.readback hwrite).append (.shrLoan rfl rfl hrest), hη⟩
    · by_cases hpre' : R <+: Pi
      · obtain ⟨S, rfl⟩ := hpre'
        have hS : S ≠ [] := by
          rintro rfl
          exact hpre (by simp)
        obtain ⟨old, out', hreadOld, hwriteOld, hwriteOuter⟩ := Write.split hwrite
        obtain rfl := Read.det hr hreadOld
        cases hwriteOld with
        | fieldAdt hv _ _ hout _ =>
            cases hv
            subst hout
            exact ⟨R, T, n, cons, αs?, τs, _, ηs, τ_h_0?, Write.readback hwriteOuter, hη⟩
        | base hP _ => exact absurd hP hS
        | _ => simp_all
      · exact ⟨R, T, n, cons, αs?, τs, υs, ηs, τ_h_0?,
          (Write.read_disjoint_value hwrite ⟨hpre, hpre'⟩).mpr hr, hη⟩

/-- The kill-step of Forgettable-MutableBorrow / -ReservedLoan survives the wrap of a place of
    the content in a hidden shared loan, after a re-choice of the fresh set `V` away from the
    lifetime of the new loan. -/
theorem KillStep.hiddenWrap {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx}
    {β γ : Option Lifetime} {v u w : Value} {P : PathElems} {ℓ : LoanId} {τ_p : BC.Value}
    {H V : Finset Lifetime}
    (hread : Read v P u) (hwrite : Write v P (.shrLoan false ℓ γ u) w)
    (hU : v.ListsUnconstrained Γ.toLftCtx) (hnl : H \ V ≠ ∅ → Value.NotInHiddenLists β v)
    (hk : KillStep D Δ Γ β v τ_p H V) :
    ∃ V' H', H' \ V' = H \ V ∧ KillStep D Δ Γ β w τ_p H' V' := by
  obtain ⟨V', H', hdisj, hHV, hk'⟩ :=
    hk.rechoose (fun η hη => (hU η hη).1) hnl (optionalLifetimeSet γ)
  refine ⟨V', H', hHV, KillStep.of_write hwrite hread
    (Write.hiddenLists_shrLoanWrap hread hwrite) (S := optionalLifetimeSet γ) ?_ ?_ ?_ ?_ ?_
    ListedWriteRefl.shrLoan_hidden hk'⟩
  · intro x hx
    simp only [Value.allLifetimes, Finset.mem_union] at hx ⊢
    rcases hx with hx | hx
    · exact Or.inr hx
    · exact Or.inl hx
  · intro x hx hxV
    have hm : x ∈ V' ∩ optionalLifetimeSet γ := Finset.mem_inter.mpr ⟨hxV, hx⟩
    rw [hdisj] at hm
    exact Finset.notMem_empty x hm
  · simp only [Value.toBC]
  · intro κ h
    exact .shrLoanHidden rfl rfl h
  · simp only [Value.visLifetimes, subset_refl]

/-- Forgettability survives the wrap: a hidden shared loan is forgotten by
    forgetting its content, and the BC image under every borrow is unchanged. -/
theorem HiddenWrapPath.forgettable {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx}
    {root v_a out : Value} {Pi : PathElems} {Α : BC.LftSet} {ins : Bool}
    {ℓ : LoanId} {β : Option Lifetime}
    (hpath : HiddenWrapPath root Pi v_a)
    (hwrite : Write root Pi (.shrLoan false ℓ β v_a) out)
    (hU : root.ListsUnconstrained Γ.toLftCtx)
    (hf : Forgettable D Δ Γ Α ins root) :
    Forgettable D Δ Γ Α ins out := by
  induction hpath generalizing Γ Α ins out with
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
          | ifThenElse he hin =>
              cases he
              exact .ifThenElse rfl (ih hw (hU.read (.ifThenElse rfl rfl (.base rfl rfl))) hin)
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
              exact .box rfl (ih hw (hU.read (.derefBox rfl rfl (.base rfl rfl))) hin)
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
          | mutBorrow he hnl hV hHl hloc hgv hpre hsub hin =>
              cases he
              have hUc := hU.read (.derefMutBorrow rfl rfl (.base rfl rfl))
              have hlists := Write.hiddenLists_shrLoanWrap hinner.read hw
              obtain ⟨V', H', hHV, hk'⟩ := KillStep.hiddenWrap hinner.read hw hUc hnl
                (KillStep.intro hV hHl hloc hgv hpre hsub)
              refine Forgettable.mutBorrow_of_killStep ?_ hk' ?_
              · exact Value.NotInHiddenLists.transport hnl hHV hlists
              · rw [hHV]
                exact ih hw (hUc.extendLeSet hnl) hin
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
              exact .fakeMutLoan rfl hdead (ih hw (hU.read (.fakeMutLoan rfl rfl (.base rfl rfl))) hin)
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
              exact .shrLoan rfl hvis (ih hw (hU.read (.shrLoan rfl rfl (.base rfl rfl))) hin)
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
          | resLoan he hnl hV hHl hloc hgv hpre hsub hin hbc =>
              cases he
              have hUc := hU.read (.resLoan rfl rfl (.base rfl rfl))
              have hlists := Write.hiddenLists_shrLoanWrap hinner.read hw
              obtain ⟨V', H', hHV, hk'⟩ := KillStep.hiddenWrap hinner.read hw hUc hnl
                (KillStep.intro hV hHl hloc hgv hpre hsub)
              refine Forgettable.resLoan_of_killStep ?_ hk' ?_ hbc
              · exact Value.NotInHiddenLists.transport hnl hHV hlists
              · rw [hHV]
                exact ih hw (hUc.extendLeSet hnl) hin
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
              exact .virtualMutLoan rfl hbc (ih hw (hU.read (.virtualMutLoan rfl rfl (.base rfl rfl))) hin)
          | _ => simp only [reduceCtorEq] at *
      | _ => simp only [reduceCtorEq] at *
  | bot hinner _ =>
      cases hwrite with
      | bot hv hp hout hw =>
          subst hout
          exact .bot rfl
      | _ => simp only [reduceCtorEq] at *
  | cyclicMutBorrow _ _ =>
      cases hwrite with
      | cyclicMutBorrow hv hp hout hw =>
          cases hv
          subst hout
          cases hf with
          | cyclicMutBorrow he =>
              cases he
              exact .cyclicMutBorrow rfl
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
              exact .activatedResBorrow rfl hbc (ih hw (hU.read (.activatedResBorrow rfl rfl (.base rfl rfl))) hin)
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
              exact .activatedResLoan rfl hbc (ih hw (hU.read (.activatedResLoan rfl rfl (.base rfl rfl))) hin)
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
            exact ih hw (hU.read (.fieldTuple rfl hlookup rfl (.base rfl rfl))) (by simpa [hget] using hall i hi)
          · simp only [List.getElem_set_ne (fun h => hji h.symm)]
            exact hall j (by simpa using hj)
      | _ => simp only [reduceCtorEq] at *
  | @adt T n cons αs τs vs ηs τ_h_0? i c r P hlookup hinner ih =>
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
            exact ih hw (hU.read (.fieldAdt rfl hlookup rfl (.base rfl rfl))) (by simpa [hget] using hall i hi)
          · simp only [List.getElem_set_ne (fun h => hji h.symm)]
            exact hall j (by simpa using hj)
      | _ => simp only [reduceCtorEq] at *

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
    (hU : root.ListsUnconstrained Γ.toLftCtx)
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
          obtain ⟨τ, hτ, hwfc, hty, hfz, hτwf, hfg, hcp⟩ := hwfRoot
          refine ⟨τ, hτ, ih hw hwfc (hU.read (.var rfl rfl (.base rfl rfl))) (by simpa only [Value.alphaAt] using hjust), ?_, ?_,
            hτwf, fun h => hinner.forgettable hw (hU.read (.var rfl rfl (.base rfl rfl))) (hfg h), hcp⟩
          · change BC.Subtype _ _ _ _ _ _
            rw [hiddenWrap_toBC hinner hw]
            exact hty
          · exact Value.FrozenValue.write_node hfz hinner.read hw
              (fun h => by simpa only [Value.toBC] using h)
              (fun h => ⟨Or.inl rfl, h⟩) (fun h => .shrLoan rfl h)
              Value.hiddenLists_shrLoan.subset
      | _ => simp only [reduceCtorEq] at *
  | ifThenElse hinner ih =>
      cases hwrite with
      | ifThenElse hv hp hout hw =>
          cases hv
          injection hp with _ hp
          subst hp
          subst hout
          exact ⟨ih hw hwfRoot.1 (hU.read (.ifThenElse rfl rfl (.base rfl rfl))) hjust, hwfRoot.2.1,
            hwfRoot.2.2.1.hwrap_congr (hiddenWrap_toBC hinner hw), hwfRoot.2.2.2⟩
      | _ => simp only [reduceCtorEq] at *
  | box hinner ih =>
      cases hwrite with
      | derefBox hv hp hout hw =>
          cases hv
          injection hp with _ hp
          subst hp
          subst hout
          have h := ih hw (by simpa only [Value.WellFormed] using hwfRoot) (hU.read (.derefBox rfl rfl (.base rfl rfl))) hjust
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
            hwfRoot.2.2.1, ih hw hwfRoot.2.2.2.1 (hU.read (.derefMutBorrow rfl rfl (.base rfl rfl))) hjust, hwfRoot.2.2.2.2⟩
      | _ => simp only [reduceCtorEq] at *
  | fakeMutLoan hinner ih =>
      cases hwrite with
      | fakeMutLoan hv hp hout hw =>
          cases hv
          injection hp with _ hp
          subst hp
          subst hout
          have h := ih hw (by simpa only [Value.WellFormed] using hwfRoot) (hU.read (.fakeMutLoan rfl rfl (.base rfl rfl))) hjust
          simpa only [Value.WellFormed] using h
      | _ => simp only [reduceCtorEq] at *
  | shrLoan hinner ih =>
      cases hwrite with
      | shrLoan hv hp hout hw =>
          cases hv
          injection hp with _ hp
          subst hp
          subst hout
          exact ⟨hwfRoot.1, ih hw hwfRoot.2 (hU.read (.shrLoan rfl rfl (.base rfl rfl))) hjust⟩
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
          refine ⟨h₁, h₂, h₃, ih hw h₄ (hU.read (.resLoan rfl rfl (.base rfl rfl))) hjust, h₅.hwrap_congr hc, h₆, h₇, fun hres => ?_,
            h₉, h₁₀, h₁₁, h₁₂⟩
          obtain ⟨hdead, hty, hf⟩ := h₈ hres
          exact ⟨hdead, hty.hwrap_congr hc, hinner.forgettable hw (hU.read (.resLoan rfl rfl (.base rfl rfl))) hf⟩
      | _ => simp only [reduceCtorEq] at *
  | virtualMutLoan hinner ih =>
      cases hwrite with
      | virtualMutLoan hv hp hout hw =>
          cases hv
          injection hp with _ hp
          subst hp
          subst hout
          obtain ⟨h₁, h₂, h₃, h₄, h₅, h₆, h₇⟩ := hwfRoot
          exact ⟨ih hw h₁ (hU.read (.virtualMutLoan rfl rfl (.base rfl rfl))) hjust, h₂, h₃.hwrap_congr (hiddenWrap_toBC hinner hw), h₄,
            hinner.forgettable hw (hU.read (.virtualMutLoan rfl rfl (.base rfl rfl))) h₅, h₆, h₇⟩
      | _ => simp only [reduceCtorEq] at *
  | bot hinner ih =>
      cases hwrite with
      | bot hv hp hout hw =>
          cases hv
          injection hp with _ hp
          subst hp
          subst hout
          obtain ⟨h₁, h₂, h₃, h₄⟩ := hwfRoot
          exact ⟨hinner.forgettable hw (hU.read (.bot rfl rfl (.base rfl rfl))) h₁, h₂.hwrap_congr (hiddenWrap_toBC hinner hw),
            ih hw h₃ (hU.read (.bot rfl rfl (.base rfl rfl))) hjust, h₄⟩
      | _ => simp only [reduceCtorEq] at *
  | cyclicMutBorrow hinner ih =>
      cases hwrite with
      | cyclicMutBorrow hv hp hout hw =>
          cases hv
          injection hp with _ hp
          subst hp
          subst hout
          obtain ⟨h₁, h₂, h₃, h₄, h₅, h₆⟩ := hwfRoot
          exact ⟨h₁, h₂, h₃.hwrap_congr (hiddenWrap_toBC hinner hw), ih hw h₄ (hU.read (.cyclicMutBorrow rfl rfl (.base rfl rfl))) hjust, h₅, h₆⟩
      | _ => simp only [reduceCtorEq] at *
  | cyclicResLoan hinner ih =>
      cases hwrite with
      | cyclicResLoan hv hp hout hw =>
          cases hv
          injection hp with _ hp
          subst hp
          subst hout
          obtain ⟨h₁, h₂, h₃, h₄, h₅, h₆, h₇⟩ := hwfRoot
          exact ⟨h₁, h₂, h₃, ih hw h₄ (hU.read (.cyclicResLoan rfl rfl (.base rfl rfl))) hjust, hinner.forgettable hw (hU.read (.cyclicResLoan rfl rfl (.base rfl rfl))) h₅, h₆, h₇⟩
      | _ => simp only [reduceCtorEq] at *
  | activatedResBorrow hinner ih =>
      cases hwrite with
      | activatedResBorrow hv hp hout hw =>
          cases hv
          injection hp with _ hp
          subst hp
          subst hout
          exact ⟨hwfRoot.1, ih hw hwfRoot.2.1 (hU.read (.activatedResBorrow rfl rfl (.base rfl rfl))) hjust,
            hwfRoot.2.2.hwrap_congr (hiddenWrap_toBC hinner hw)⟩
      | _ => simp only [reduceCtorEq] at *
  | activatedResLoan hinner ih =>
      cases hwrite with
      | activatedResLoan hv hp hout hw =>
          cases hv
          injection hp with _ hp
          subst hp
          subst hout
          exact ⟨hwfRoot.1, hwfRoot.2.1, ih hw hwfRoot.2.2.1 (hU.read (.activatedResLoan rfl rfl (.base rfl rfl))) hjust,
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
      exact ih hw hcompRoot (hU.read (.fieldTuple rfl hlookup rfl (.base rfl rfl))) (by simpa only [Value.alphaAt, hlookup] using hjust)
  | @adt T n cons αs τs vs ηs τ_h_0? i c r P hlookup hinner ih =>
      obtain ⟨c', target, hlookup', hw, hout⟩ := Write.inv_fieldAdt hwrite
      subst hout
      obtain rfl := Option.some.inj (hlookup.symm.trans hlookup')
      obtain ⟨hi, hget⟩ := List.getElem?_eq_some_iff.mp hlookup
      have hc : target.toBC = vs[i].toBC := by
        rw [hget]
        exact hiddenWrap_toBC hinner hw
      obtain ⟨hvs, hτwf, T_d, hd, hcons, hn, hτs, hαs, hηs, hfold, hlenf, hcompat, htype, hpin,
        hpinNone⟩ := hwfRoot
      refine ⟨Values.WellFormed.set hvs hi ?_, hτwf, T_d, hd, hcons, hn, hτs, hαs, hηs, hfold,
        by simpa using hlenf, ?_, ?_, hpin, hpinNone⟩
      · have hcompRoot := Values.WellFormed.get hvs _ hi
        rw [hget] at hcompRoot
        exact ih hw hcompRoot (hU.read (.fieldAdt rfl hlookup rfl (.base rfl rfl))) (by simpa only [Value.alphaAt, hlookup] using hjust)
      · dsimp only
        intro k hk hk'
        by_cases hki : k = i
        · subst k
          simp only [List.getElem_set_self]
          exact (hcompat i hi hk').hwrap_congr hc
        · simp only [List.getElem_set_ne (fun h => hki h.symm)]
          exact hcompat k (by simpa using hk) hk'
      · intro αs' hαs'
        dsimp only
        intro k hk hk'
        by_cases hki : k = i
        · subst k
          simp only [List.getElem_set_self]
          exact (htype αs' hαs' i hi hk').hwrap_congr hc
        · simp only [List.getElem_set_ne (fun h => hki h.symm)]
          exact htype αs' hαs' k (by simpa using hk) hk'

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
binding's BC image (hidden loans are invisible) and its initial-lifetime checks
(the wrapper has no initial lifetime). -/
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
            refine ⟨rfl, fun _ _ => ⟨hwr.toBC_congr hrd (by simp only [Value.toBC]),
              ⟨fun F X => ⟨fun h => h.write_node hrd hwr fun h' => .shrLoan rfl h',
                fun h => h.write_node hrd hwr fun h' => .shrLoan rfl h'⟩,
                fun S h => h.write_node hrd hwr fun h' => h'.shrLoan⟩⟩⟩
          · rw [List.getElem_set_ne (Ne.symm hpos)]
            exact BindingTransport.refl _

end Call

/-- **The hidden-loan wrap preserves the simulation invariant.** Writing
    `SL false ℓ (some β) v_a` in place of the value `v_a` at `π`, for a fresh
    `ℓ` and a live `β`, keeps the environment well formed and live, its
    anonymous bindings droppable, the framing rule, its cycles closed,
    and its BC image unchanged — provided the write path is a
    `HiddenWrapPath` and `β` is below a live lifetime of the index the
    well-formedness descent reaches at `π` (the justification the hidden loan
    needs). -/
theorem hiddenWrap_preserves {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx}
    {Ω Ω' : Env} {π : Path} {root v_a : Value} {ℓ : LoanId} {β : Lifetime}
    (hwf : Env.WellFormedAndLive D Δ Γ Ω)
    (hanon : Env.AnonDroppable D Δ Γ Ω)
    (hview : Env.OuterFramesViewFrozen Γ Ω)
    (hkept : Env.OuterFramesInitsKept Γ Ω)
    (hclosed : Env.ClosedCycles Ω)
    (hlook : Ω.lookup π.pos = some root)
    (hpath : HiddenWrapPath root π.projs v_a)
    (hU : root.ListsUnconstrained Γ.toLftCtx)
    (hjust : ∃ γ ∈ Value.alphaAt Γ ∅ root π.projs,
      BC.LftLe Γ (some β) γ ∧ ¬ BC.LftDead Γ γ)
    (hβ : BC.LftLive Γ β)
    (hfresh : Ω.FreshLoan ℓ)
    (hwrite : EnvWrite Ω π (.shrLoan false ℓ (some β) v_a) Ω') :
    Env.WellFormedAndLive D Δ Γ Ω' ∧ Env.AnonDroppable D Δ Γ Ω' ∧
      Env.OuterFramesViewFrozen Γ Ω' ∧ Env.OuterFramesInitsKept Γ Ω' ∧ Env.ClosedCycles Ω' ∧
      Ω'.toBC = Ω.toBC := by
  have hreadRoot : Read root π.projs v_a := hpath.read
  have hread : EnvRead Ω π v_a := EnvRead.base hlook hreadRoot
  have hclosed' : Env.ClosedCycles Ω' := Env.ClosedCycles.wrap hclosed hread hwrite
  have hlists : (Value.shrLoan false ℓ (some β) v_a).hiddenLists ⊆ Ω.hiddenLists := by
    rw [Value.hiddenLists_shrLoan]
    exact hread.hiddenLists_subset
  have hview' : Env.OuterFramesViewFrozen Γ Ω' :=
    hview.envWrite_node hread hwrite hlists (by simp only [Value.toBC]; exact subset_refl _)
      fun h => .shrLoan rfl h
  have hkept' : Env.OuterFramesInitsKept Γ Ω' :=
    hkept.envWrite_node hread hwrite hlists fun h => .shrLoan rfl h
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
      have hwfOut : out.WellFormed D Δ Γ ∅ := hpath.wellFormed hw hwfRoot hU hjust
      have halOut : out.AllValidLifetimes Γ :=
        Value.AllValidLifetimes.write (hwf.allLive_of_envRead hrootRead) hw
          ⟨by simpa [BC.LftLiveOpt] using hβ, hwf.allLive_of_envRead hread⟩
      have hforget : b = .anon → Forgettable D Δ Γ ∅ false out :=
        fun hb => hpath.forgettable hw hU (hanon (List.mem_of_getElem? hget) hb)
      subst hΩ
      refine ⟨Env.WellFormedAndLive.hwrap hwf hget hreadRoot hw hΛ hwfOut halOut, ?_,
        hview', hkept', hclosed', ?_⟩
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
