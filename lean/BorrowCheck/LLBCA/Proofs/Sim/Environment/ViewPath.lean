/-
  BorrowCheck.LLBCA.Proofs.Sim.Environment.ViewPath — descending into payloads along the view

  `valuefrozen(Γ, v)` (`Value.FrozenValue`) constrains the BC view of a type-variable payload
  and the initial lifetimes of its visible loans and borrows; these two conjuncts descend along
  a *view path* (a read that only enters the children whose BC view is part of the parent's BC
  view). With the other two conjuncts (`lists(v) = ∅`, `frozen_in`), `valuefrozen` descends
  along every read (`Value.FrozenValue.read`).
-/
module

public import BorrowCheck.LLBCA.Proofs.Sim.Environment.FramingRule
public import BorrowCheck.LLBCA.Proofs.WellFormed

@[expose] public section

namespace BorrowCheck.LLBCA

/-- A view path (proof-only): a `Read` restricted to the children whose BC view is part of
    the BC view of the parent — box contents, the content of a mutable borrow, of a fake
    mutable loan, of a shared loan, of a conditional value and of a reserved loan whose
    reservation is active (`res = true`), tuple fields and the fields of an ADT seen by BC as
    a constructor application. It has the steps of `Value.InitsPath`. Equality premises, as
    for `Read`. -/
inductive Value.ViewPath : Value → PathElems → Value → Prop where
  | base : ∀ {v w : Value} {P : PathElems}, P = [] → w = v → ViewPath v P w
  | derefBox : ∀ {v w : Value} {P : PathElems} {v₀ : Value} {Q : PathElems},
      v = .box v₀ → P = .deref :: Q → ViewPath v₀ Q w → ViewPath v P w
  | derefMutBorrow : ∀ {v w : Value} {P : PathElems} {ℓ : LoanId} {α₀ : Lifetime}
      {α : Option Lifetime} {τ_p_0 τ_p : BC.Value} {v_c : Value} {Q : PathElems},
      v = .mutBorrow ℓ α₀ α τ_p_0 τ_p v_c → P = .deref :: Q → ViewPath v_c Q w →
      ViewPath v P w
  | fakeMutLoan : ∀ {v w : Value} {P : PathElems} {α : Option Lifetime} {v₀ : Value}
      {Q : PathElems},
      v = .fakeMutLoan α v₀ → P = .loan :: Q → ViewPath v₀ Q w → ViewPath v P w
  | shrLoan : ∀ {v w : Value} {P : PathElems} {vis : Bool} {ℓ : LoanId} {α : Option Lifetime}
      {v₀ : Value} {Q : PathElems},
      v = .shrLoan vis ℓ α v₀ → P = .loan :: Q → ViewPath v₀ Q w → ViewPath v P w
  | ifThenElse : ∀ {v w : Value} {P : PathElems} {s : SymbolId} {b : Bool} {v₀ : Value}
      {τ_i_0 τ : BC.Value} {Q : PathElems},
      v = .ifThenElse s b v₀ τ_i_0 τ → P = .ifThenElse :: Q → ViewPath v₀ Q w →
      ViewPath v P w
  | resLoan : ∀ {v w : Value} {P : PathElems} {vis : Bool} {ℓ : LoanId} {α₀ : Lifetime}
      {α : Option Lifetime} {τ_p : BC.Value} {v_c : Value} {β₀ : Lifetime}
      {β : Option Lifetime} {τ_f : BC.Value} {τs : List BC.Value} {Q : PathElems},
      v = .resLoan true ℓ α₀ α τ_p v_c vis β₀ β τ_f τs → P = .loan :: Q →
      ViewPath v_c Q w → ViewPath v P w
  | fieldTuple : ∀ {v w : Value} {P : PathElems} {vs : List Value} {i : Nat} {v_i : Value}
      {Q : PathElems},
      v = .tuple vs → vs[i]? = some v_i → P = .field i :: Q → ViewPath v_i Q w →
      ViewPath v P w
  | fieldAdt : ∀ {v w : Value} {P : PathElems} {T : String} {n : Nat}
      {αs? : Option (List (Option Lifetime))} {τs : List BC.Value} {υs : List Value}
      {ηs : List Lifetime} {τ_h_0? : Option BC.Value} {f : Nat} {υ_f : Value} {Q : PathElems},
      v = .adt T n true αs? τs υs ηs τ_h_0? → υs[f]? = some υ_f → P = .field f :: Q →
      ViewPath υ_f Q w → ViewPath v P w

/-- A view path is an `inits_frozen` path. -/
theorem Value.ViewPath.initsPath {v w : Value} {P : PathElems} (h : Value.ViewPath v P w) :
    Value.InitsPath v P w := by
  induction h with
  | base hP hw => exact .base hP hw
  | derefBox hv hP _ ih => exact .derefBox hv hP ih
  | derefMutBorrow hv hP _ ih => exact .derefMutBorrow hv hP ih
  | fakeMutLoan hv hP _ ih => exact .fakeMutLoan hv hP ih
  | shrLoan hv hP _ ih => exact .shrLoan hv hP ih
  | ifThenElse hv hP _ ih => exact .ifThenElse hv hP ih
  | resLoan hv hP _ ih => exact .resLoan hv hP ih
  | fieldTuple hv hget hP _ ih => exact .fieldTuple hv hget hP ih
  | fieldAdt hv hget hP _ ih => exact .fieldAdt hv hget hP ih

/-- `frozen_lifetimes(Γ, toBC(·))` descends along a view path. -/
theorem BCValueAllFrozenDeep.viewPath {Γ : BC.LftCtx} {v w : Value} {P : PathElems}
    (h : BCValueAllFrozenDeep Γ v.toBC) (hp : Value.ViewPath v P w) :
    BCValueAllFrozenDeep Γ w.toBC := by
  induction hp with
  | base _ hw =>
      subst hw
      exact h
  | derefBox hv _ _ ih =>
      subst hv
      rw [Value.toBC, BCValueAllFrozenDeep] at h
      exact ih h
  | derefMutBorrow hv _ _ ih =>
      subst hv
      rw [Value.toBC, BCValueAllFrozenDeep] at h
      exact ih h.2.2
  | fakeMutLoan hv _ _ ih =>
      subst hv
      rw [Value.toBC, BCValueAllFrozenDeep] at h
      exact ih h.2
  | @shrLoan v w P vis ℓ α v₀ Q hv _ _ ih =>
      subst hv
      cases vis with
      | true =>
          rw [Value.toBC, BCValueAllFrozenDeep] at h
          exact ih h.2
      | false =>
          rw [Value.toBC] at h
          exact ih h
  | @ifThenElse v w P s b v₀ τ_i_0 τ Q hv _ _ ih =>
      subst hv
      cases b with
      | true =>
          rw [Value.toBC, if_pos rfl, BCValueAllFrozenDeep] at h
          exact ih h.1
      | false =>
          rw [Value.toBC, if_neg Bool.false_ne_true, BCValueAllFrozenDeep] at h
          exact ih h.2
  | resLoan hv _ _ ih =>
      subst hv
      rw [Value.toBC, BCValueAllFrozenDeep] at h
      exact ih h.2.2.2.1
  | fieldTuple hv hget _ _ ih =>
      subst hv
      rw [Value.toBC, BCValueAllFrozenDeep] at h
      exact ih (h _ (List.mem_map.mpr ⟨_, List.mem_of_getElem? hget, rfl⟩))
  | fieldAdt hv hget _ _ ih =>
      subst hv
      rw [Value.toBC, BCValueAllFrozenDeep] at h
      exact ih (h _ (List.mem_map.mpr ⟨_, List.mem_of_getElem? hget, rfl⟩))

/-- A view path is a read. -/
theorem Value.ViewPath.read {v w : Value} {P : PathElems} (h : Value.ViewPath v P w) :
    Read v P w := by
  induction h with
  | base hP hw => exact .base hP hw
  | derefBox hv hP _ ih => exact .derefBox hv hP ih
  | derefMutBorrow hv hP _ ih => exact .derefMutBorrow hv hP ih
  | fakeMutLoan hv hP _ ih => exact .fakeMutLoan hv hP ih
  | shrLoan hv hP _ ih => exact .shrLoan hv hP ih
  | ifThenElse hv hP _ ih => exact .ifThenElse hv hP ih
  | resLoan hv hP _ ih => exact .resLoan hv hP ih
  | fieldTuple hv hget hP _ ih => exact .fieldTuple hv hget hP ih
  | fieldAdt hv hget hP _ ih => exact .fieldAdt hv hget hP ih

/-- `valuefrozen(Γ, ·)` descends along a view path. -/
theorem Value.FrozenValue.viewPath {Γ : LftCtx} {v w : Value} {P : PathElems}
    (h : v.FrozenValue Γ) (hp : Value.ViewPath v P w) : w.FrozenValue Γ :=
  ⟨h.1.viewPath hp, h.2.1.initsPath hp.initsPath,
    Finset.subset_empty.mp (h.2.2.1 ▸ hp.read.hiddenLists_subset), h.2.2.2.read hp.read⟩

/-- A cyclic mutable borrow satisfying `valuefrozen` has a frozen current lifetime: its view
    is `&β mut (τ_p | τ_c)`. -/
theorem Value.FrozenValue.cyclicMutBorrow_frozen {Γ : LftCtx} {ℓ : LoanId} {Α_c : BC.LftSet}
    {β : Option Lifetime} {τ_p_0 τ_p τ_c_0 τ_c : BC.Value} {v_c : Value}
    (h : (Value.cyclicMutBorrow ℓ Α_c β τ_p_0 τ_p τ_c_0 τ_c v_c).FrozenValue Γ) :
    BC.LftFrozenOpt Γ.toLftCtx β := by
  have hd := h.1
  rw [Value.toBC, BCValueAllFrozenDeep] at hd
  cases β with
  | none => exact hd.1
  | some b => exact hd.1

/-- A cyclic mutable borrow whose current lifetime is dead is never on the view of a payload
    satisfying `valuefrozen`. -/
theorem Value.FrozenValue.not_viewPath_cyclicMutBorrow {Γ : LftCtx} {v : Value}
    {P : PathElems} {ℓ : LoanId} {Α_c : BC.LftSet} {β : Option Lifetime}
    {τ_p_0 τ_p τ_c_0 τ_c : BC.Value} {v_c : Value}
    (h : v.FrozenValue Γ) (hd : BC.LftDead Γ.toLftCtx β)
    (hp : Value.ViewPath v P (.cyclicMutBorrow ℓ Α_c β τ_p_0 τ_p τ_c_0 τ_c v_c)) : False := by
  have hf := (h.viewPath hp).cyclicMutBorrow_frozen
  cases β with
  | none => exact hf
  | some b =>
      cases hd with
      | mem hn => exact hn (Γ.frozenLive hf)

end BorrowCheck.LLBCA

end
