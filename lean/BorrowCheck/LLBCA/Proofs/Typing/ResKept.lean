module

public import BorrowCheck.LLBCA.Proofs.Typing.TransportLiveSubtypeBackward
public import BorrowCheck.LLBCA.Proofs.Typing.Strictify
public import BorrowCheck.LLBCA.Proofs.Typing.PinOrigin

@[expose] public section

/-!
  The unreserved reserved loans of a value (`Value.resFalseLoans`) are exactly the loans of the
  reserved loans read in it with `res = false`; the strict view keeps them.
-/

namespace BorrowCheck.LLBCA

theorem Value.loanId_of_resLoanFlag {u : Value} {r : LoanId} {b : Bool}
    (h : u.resLoanFlag = some (r, b)) : u.loanId = some r := by
  cases u <;> simp_all [Value.resLoanFlag, Value.loanId]

/-- An unreserved loan of a child is an unreserved loan of the parent. -/
theorem Value.mem_resFalseLoans_of_child {v c : Value} {e : PathElem} {r : LoanId}
    (hc : v.childAt e = some c) (hr : r ∈ c.resFalseLoans) : r ∈ v.resFalseLoans := by
  cases v with
  | tuple vs | adt _ _ _ _ _ vs | variants _ _ _ vs =>
      cases e <;> simp only [Value.childAt, reduceCtorEq] at hc
      simp only [Value.resFalseLoans]
      exact Values.mem_resFalseLoans.mpr ⟨c, List.mem_of_getElem? hc, hr⟩
  | resLoan res =>
      cases e <;> simp only [Value.childAt, reduceCtorEq, Option.some.injEq] at hc
      subst hc
      simp [Value.resFalseLoans, hr]
  | bot w =>
      cases w <;> cases e <;> simp only [Value.childAt, reduceCtorEq, Option.some.injEq] at hc
      subst hc
      simpa [Value.resFalseLoans] using hr
  | deadMutBorrow _ _ _ _ _ w | deadShrBorrow _ _ _ w =>
      cases w with
      | none =>
          cases e with
          | var | deref | loan | cycle | bot | field | ifThenElse => simp [Value.childAt] at hc
      | some c' =>
          cases e with
          | bot =>
              simp only [Value.childAt, Option.some.injEq] at hc
              subst hc
              simpa [Value.resFalseLoans] using hr
          | var | deref | loan | cycle | field | ifThenElse => simp [Value.childAt] at hc
  | _ =>
      cases e <;> simp only [Value.childAt, reduceCtorEq, Option.some.injEq] at hc
      all_goals (subst hc; simpa [Value.resFalseLoans] using hr)

/-- An unreserved loan of `v` is the root's or one of a child. -/
theorem Value.resFalseLoans_cases {v : Value} {r : LoanId} (hr : r ∈ v.resFalseLoans) :
    v.resLoanFlag = some (r, false) ∨ ∃ e c, v.childAt e = some c ∧ r ∈ c.resFalseLoans := by
  cases v with
  | tuple vs | adt _ _ _ _ _ vs | variants _ _ _ vs =>
      simp only [Value.resFalseLoans] at hr
      obtain ⟨c, hc, hrc⟩ := Values.mem_resFalseLoans.mp hr
      obtain ⟨k, hk, rfl⟩ := List.getElem_of_mem hc
      exact .inr ⟨.field k, vs[k], by simp [Value.childAt, hk], hrc⟩
  | resLoan res ℓ _ _ _ c =>
      cases res with
      | true =>
          simp only [Value.resFalseLoans, ite_true, List.nil_append] at hr
          exact .inr ⟨.loan, c, rfl, hr⟩
      | false =>
          simp only [Value.resFalseLoans, Bool.false_eq_true, ite_false, List.singleton_append,
            List.mem_cons] at hr
          rcases hr with rfl | hr
          · exact .inl rfl
          · exact .inr ⟨.loan, c, rfl, hr⟩
  | bot w =>
      cases w with
      | none => simp [Value.resFalseLoans] at hr
      | some c => exact .inr ⟨.bot, c, rfl, by simpa [Value.resFalseLoans] using hr⟩
  | deadMutBorrow _ _ _ _ _ w | deadShrBorrow _ _ _ w =>
      cases w with
      | none => simp [Value.resFalseLoans] at hr
      | some c => exact .inr ⟨.bot, c, rfl, by simpa [Value.resFalseLoans] using hr⟩
  | lit | mutLoan | cyclicMutLoan | shrBorrow | resBorrow
  | cyclicResBorrow | fnPtr => simp [Value.resFalseLoans] at hr
  | var _ c => exact .inr ⟨.var, c, rfl, hr⟩
  | mutBorrow _ _ _ _ _ c => exact .inr ⟨.deref, c, rfl, hr⟩
  | pinnedMutBorrow _ _ _ _ _ _ c => exact .inr ⟨.deref, c, rfl, hr⟩
  | cyclicMutBorrow _ _ _ _ _ _ _ c => exact .inr ⟨.cycle, c, rfl, hr⟩
  | virtualMutLoan _ _ c => exact .inr ⟨.loan, c, rfl, hr⟩
  | fakeMutLoan _ c => exact .inr ⟨.loan, c, rfl, hr⟩
  | shrLoan _ _ _ c => exact .inr ⟨.loan, c, rfl, hr⟩
  | activatedResLoan _ _ _ _ _ c => exact .inr ⟨.loan, c, rfl, hr⟩
  | activatedResBorrow _ _ _ _ c => exact .inr ⟨.loan, c, rfl, hr⟩
  | cyclicResLoan _ _ _ _ _ _ _ c => exact .inr ⟨.loan, c, rfl, hr⟩
  | box c => exact .inr ⟨.deref, c, rfl, hr⟩
  | ifThenElse _ _ c => exact .inr ⟨.ifThenElse, c, rfl, hr⟩

/-- The loan of an unreserved reserved loan read in `v` is an unreserved loan of `v`. -/
theorem Read.mem_resFalseLoans {v u : Value} {Q : PathElems} {r : LoanId} (h : Read v Q u)
    (hu : u.resLoanFlag = some (r, false)) : r ∈ v.resFalseLoans := by
  induction Q generalizing v with
  | nil =>
      cases Read.det h (.base rfl rfl)
      cases u with
      | resLoan res ℓ =>
          simp only [Value.resLoanFlag, Option.some.injEq, Prod.mk.injEq] at hu
          obtain ⟨rfl, rfl⟩ := hu
          simp [Value.resFalseLoans]
      | _ => simp [Value.resLoanFlag] at hu
  | cons e Q ih =>
      obtain ⟨c, hc, hcu⟩ := Read.cons_iff.mp h
      exact Value.mem_resFalseLoans_of_child hc (ih hcu)

/-- Every unreserved loan of `v` is read in `v` as an unreserved reserved loan. -/
theorem Value.exists_read_of_mem_resFalseLoans {r : LoanId} :
    ∀ (v : Value), r ∈ v.resFalseLoans →
      ∃ Q u, Read v Q u ∧ u.resLoanFlag = some (r, false) := by
  intro v
  induction hsize : sizeOf v using Nat.strong_induction_on generalizing v with
  | _ n ih =>
      intro hr
      rcases Value.resFalseLoans_cases hr with h | ⟨e, c, hc, hrc⟩
      · exact ⟨[], v, .base rfl rfl, h⟩
      · obtain ⟨Q, u, hQ, hu⟩ := ih _ (hsize ▸ Value.sizeOf_childAt hc) c rfl hrc
        exact ⟨e :: Q, u, Read.cons_iff.mpr ⟨c, hc, hQ⟩, hu⟩

private theorem Values.strictView_eq_map (vs : List Value) :
    Values.strictView vs = vs.map Value.strictView := by
  induction vs with
  | nil => rfl
  | cons v vs ih => simp only [Values.strictView, List.map_cons, ih]

/-- The strict view keeps the unreserved loans. -/
theorem Value.resKept_strictView : ∀ (v : Value), v.ResKept v.strictView := by
  intro v
  induction hsize : sizeOf v using Nat.strong_induction_on generalizing v with
  | _ n ih =>
      intro r hr
      have ihc : ∀ {c : Value} {e : PathElem}, v.childAt e = some c →
          r ∈ c.resFalseLoans → r ∈ c.strictView.resFalseLoans :=
        fun hc h => ih _ (hsize ▸ Value.sizeOf_childAt hc) _ rfl r h
      cases v with
      | tuple vs | adt _ _ _ _ _ vs | variants _ _ _ vs =>
          simp only [Value.resFalseLoans, Value.strictView] at hr ⊢
          obtain ⟨c, hc, hrc⟩ := Values.mem_resFalseLoans.mp hr
          obtain ⟨k, hk, rfl⟩ := List.getElem_of_mem hc
          rw [Values.strictView_eq_map]
          exact Values.mem_resFalseLoans.mpr ⟨vs[k].strictView, List.mem_map_of_mem
            (List.getElem_mem hk), ihc (e := .field k) (by simp [Value.childAt, hk]) hrc⟩
      | resLoan res ℓ α₀ α p c =>
          simp only [Value.strictView]
          cases res with
          | true =>
              simp only [Value.resFalseLoans, ite_true, List.nil_append] at hr ⊢
              exact ihc (e := .loan) rfl hr
          | false =>
              simp only [Value.resFalseLoans, Bool.false_eq_true, ite_false,
                List.singleton_append, List.mem_cons] at hr ⊢
              exact hr.imp_right (ihc (e := .loan) rfl)
      | shrLoan vis ℓ α c =>
          cases vis <;> cases α <;> simp only [Value.strictView, Value.resFalseLoans] at hr ⊢ <;>
            exact ihc (e := .loan) rfl hr
      | bot w τ =>
          cases w with
          | none => simp [Value.resFalseLoans] at hr
          | some c =>
              simp only [Value.strictView, Value.resFalseLoans] at hr ⊢
              exact ihc (e := .bot) rfl hr
      | mutBorrow _ _ _ _ _ c =>
          simp only [Value.strictView, Value.resFalseLoans] at hr ⊢
          exact ihc (e := .deref) rfl hr
      | box c =>
          simp only [Value.strictView, Value.resFalseLoans] at hr ⊢
          exact ihc (e := .deref) rfl hr
      | virtualMutLoan _ _ c | fakeMutLoan _ c | activatedResLoan _ _ _ _ _ c
      | activatedResBorrow _ _ _ _ c =>
          simp only [Value.strictView, Value.resFalseLoans] at hr ⊢
          exact ihc (e := .loan) rfl hr
      | ifThenElse _ _ c =>
          simp only [Value.strictView, Value.resFalseLoans] at hr ⊢
          exact ihc (e := .ifThenElse) rfl hr
      | deadMutBorrow _ _ _ _ _ w | deadShrBorrow _ _ _ w =>
          cases w with
          | none => simp [Value.resFalseLoans] at hr
          | some c =>
              simp only [Value.strictView, Value.resFalseLoans] at hr ⊢
              exact ihc (e := .bot) rfl hr
      | lit | var | mutLoan | cyclicMutLoan | cyclicMutBorrow | pinnedMutBorrow
      | shrBorrow | resBorrow | cyclicResLoan | cyclicResBorrow | fnPtr =>
          simpa only [Value.strictView] using hr

mutual
/-- The strict view keeps the dead fold anchors. -/
theorem Value.anchorsDead_strictView {Γa : BC.LftCtx} :
    ∀ (v : Value), v.AnchorsDead Γa → v.strictView.AnchorsDead Γa
  | .tuple vs, h | .variants _ _ _ vs _, h => by
      simp only [Value.strictView, Value.AnchorsDead] at h ⊢
      exact Values.anchorsDead_strictView vs h
  | .adt _ _ _ _ _ vs _ _ _, h => by
      simp only [Value.strictView, Value.AnchorsDead] at h ⊢
      exact ⟨h.1, Values.anchorsDead_strictView vs h.2⟩
  | .shrLoan vis _ α c, h => by
      cases vis <;> cases α <;> simp only [Value.strictView, Value.AnchorsDead] at h ⊢ <;>
        exact Value.anchorsDead_strictView c h
  | .bot w _, _ => by cases w <;> simp only [Value.strictView, Value.AnchorsDead]
  | .mutBorrow _ _ _ _ _ c, h | .box c, h | .virtualMutLoan _ _ c _ _, h
  | .fakeMutLoan _ c, h | .activatedResLoan _ _ _ _ _ c, h | .activatedResBorrow _ _ _ _ c, h
  | .resLoan _ _ _ _ _ c _ _ _ _ _, h | .ifThenElse _ _ c _ _, h => by
      simp only [Value.strictView, Value.AnchorsDead] at h ⊢
      exact Value.anchorsDead_strictView c h
  | .deadMutBorrow _ _ _ _ _ none, _ | .deadMutBorrow _ _ _ _ _ (some _), _
  | .deadShrBorrow _ _ _ none, _ | .deadShrBorrow _ _ _ (some _), _ => by
      simp only [Value.strictView, Value.AnchorsDead]
  | .lit .., h | .var .., h | .mutLoan .., h | .cyclicMutLoan .., h
  | .cyclicMutBorrow .., h | .pinnedMutBorrow .., h | .shrBorrow .., h
  | .resBorrow .., h | .cyclicResLoan .., h | .cyclicResBorrow .., h | .fnPtr .., h => by
      simpa only [Value.strictView] using h

theorem Values.anchorsDead_strictView {Γa : BC.LftCtx} :
    ∀ (vs : List Value), Values.AnchorsDead Γa vs → Values.AnchorsDead Γa (Values.strictView vs)
  | [], _ => trivial
  | v :: vs, h => ⟨Value.anchorsDead_strictView v h.1, Values.anchorsDead_strictView vs h.2⟩
end

mutual
/-- The strict view keeps the contained fold anchors. -/
theorem Value.anchorsContained_strictView {Γa : BC.LftCtx} :
    ∀ (v : Value), v.AnchorsContained Γa → v.strictView.AnchorsContained Γa
  | .tuple vs, h | .adt _ _ _ _ _ vs _ _ _, h | .variants _ _ _ vs _, h => by
      simp only [Value.strictView, Value.AnchorsContained] at h ⊢
      exact Values.anchorsContained_strictView vs h
  | .shrLoan vis _ α c, h => by
      cases vis <;> cases α <;> simp only [Value.strictView, Value.AnchorsContained] at h ⊢ <;>
        exact Value.anchorsContained_strictView c h
  | .bot none _, _ => by simp only [Value.strictView, Value.AnchorsContained]
  | .bot (some c) _, h => by
      simp only [Value.strictView, Value.AnchorsContained] at h ⊢
      exact Value.anchorsContained_strictView c h
  | .mutBorrow _ _ _ _ _ c, h | .virtualMutLoan _ _ c _ _, h
  | .resLoan _ _ _ _ _ c _ _ _ _ _, h => by
      simp only [Value.strictView, Value.AnchorsContained] at h ⊢
      exact ⟨Value.anchorsDead_strictView c h.1, Value.anchorsContained_strictView c h.2⟩
  | .box c, h | .fakeMutLoan _ c, h | .activatedResLoan _ _ _ _ _ c, h
  | .activatedResBorrow _ _ _ _ c, h | .ifThenElse _ _ c _ _, h => by
      simp only [Value.strictView, Value.AnchorsContained] at h ⊢
      exact Value.anchorsContained_strictView c h
  | .deadMutBorrow _ _ _ _ _ none, _ | .deadShrBorrow _ _ _ none, _ => by
      simp only [Value.strictView, Value.AnchorsContained]
  | .deadMutBorrow _ _ _ _ _ (some c), h | .deadShrBorrow _ _ _ (some c), h => by
      simp only [Value.strictView, Value.AnchorsContained] at h ⊢
      exact Value.anchorsContained_strictView c h
  | .lit .., h | .var .., h | .mutLoan .., h | .cyclicMutLoan .., h
  | .cyclicMutBorrow .., h | .pinnedMutBorrow .., h | .shrBorrow .., h
  | .resBorrow .., h | .cyclicResLoan .., h | .cyclicResBorrow .., h | .fnPtr .., h => by
      simpa only [Value.strictView] using h

theorem Values.anchorsContained_strictView {Γa : BC.LftCtx} :
    ∀ (vs : List Value), Values.AnchorsContained Γa vs →
      Values.AnchorsContained Γa (Values.strictView vs)
  | [], _ => trivial
  | v :: vs, h =>
      ⟨Value.anchorsContained_strictView v h.1, Values.anchorsContained_strictView vs h.2⟩
end

/-- The strict view keeps the dead and contained fold anchors. -/
theorem Value.acKept_strictView (v : Value) : v.ACKept v.strictView := fun hd =>
  ⟨v.anchorsDead_strictView hd, v.anchorsContained_strictView⟩

theorem Values.resFalseLoans_set_perm {x y : Value} {R N : List LoanId}
    (he : (x.resFalseLoans ++ R).Perm (y.resFalseLoans ++ N)) :
    ∀ {vs : List Value} {k : Nat}, vs[k]? = some y →
      (Values.resFalseLoans (vs.set k x) ++ R).Perm (Values.resFalseLoans vs ++ N)
  | [], _, h => by simp at h
  | v :: vs, 0, h => by
      simp only [List.getElem?_cons_zero, Option.some.injEq] at h
      subst h
      rw [List.perm_iff_count] at he ⊢
      intro a
      have := he a
      simp only [List.set_cons_zero, Values.resFalseLoans, List.count_append] at this ⊢
      omega
  | v :: vs, k + 1, h => by
      simp only [List.getElem?_cons_succ] at h
      simp only [List.set_cons_succ, Values.resFalseLoans, List.append_assoc]
      exact (Values.resFalseLoans_set_perm he h).append_left v.resFalseLoans

theorem Write.resFalseLoans_perm {w w' nt : Value} {P : PathElems} (h : Write w P nt w') :
    ∃ r, Read w P r ∧ (w'.resFalseLoans ++ r.resFalseLoans).Perm (w.resFalseLoans ++ nt.resFalseLoans) := by
  induction h with
  | base hP hout =>
      subst hout
      exact ⟨_, .base hP rfl, List.perm_append_comm⟩
  | fieldTuple hv hl hP hout _ ih =>
      subst hv hout
      obtain ⟨r, hr, hp⟩ := ih
      exact ⟨r, .fieldTuple rfl hl hP hr, by
        simpa only [Value.resFalseLoans] using Values.resFalseLoans_set_perm hp hl⟩
  | fieldAdt hv hl hP hout _ ih =>
      subst hv hout
      obtain ⟨r, hr, hp⟩ := ih
      exact ⟨r, .fieldAdt rfl hl hP hr, by
        simpa only [Value.resFalseLoans] using Values.resFalseLoans_set_perm hp hl⟩
  | fieldVariants hv hl hP hout _ ih =>
      subst hv hout
      obtain ⟨r, hr, hp⟩ := ih
      exact ⟨r, .fieldVariants rfl hl hP hr, by
        simpa only [Value.resFalseLoans] using Values.resFalseLoans_set_perm hp hl⟩
  | var hv hP hout _ ih =>
      subst hv hout
      obtain ⟨r, hr, hp⟩ := ih
      exact ⟨r, .var rfl hP hr, by simpa only [Value.resFalseLoans] using hp⟩
  | derefBox hv hP hout _ ih =>
      subst hv hout
      obtain ⟨r, hr, hp⟩ := ih
      exact ⟨r, .derefBox rfl hP hr, by simpa only [Value.resFalseLoans] using hp⟩
  | derefMutBorrow hv hP hout _ ih =>
      subst hv hout
      obtain ⟨r, hr, hp⟩ := ih
      exact ⟨r, .derefMutBorrow rfl hP hr, by simpa only [Value.resFalseLoans] using hp⟩
  | pinnedMutBorrow hv hP hout _ ih =>
      subst hv hout
      obtain ⟨r, hr, hp⟩ := ih
      exact ⟨r, .pinnedMutBorrow rfl hP hr, by simpa only [Value.resFalseLoans] using hp⟩
  | cyclicMutBorrow hv hP hout _ ih =>
      subst hv hout
      obtain ⟨r, hr, hp⟩ := ih
      exact ⟨r, .cyclicMutBorrow rfl hP hr, by simpa only [Value.resFalseLoans] using hp⟩
  | virtualMutLoan hv hP hout _ ih =>
      subst hv hout
      obtain ⟨r, hr, hp⟩ := ih
      exact ⟨r, .virtualMutLoan rfl hP hr, by simpa only [Value.resFalseLoans] using hp⟩
  | fakeMutLoan hv hP hout _ ih =>
      subst hv hout
      obtain ⟨r, hr, hp⟩ := ih
      exact ⟨r, .fakeMutLoan rfl hP hr, by simpa only [Value.resFalseLoans] using hp⟩
  | bot hv hP hout _ ih =>
      subst hv hout
      obtain ⟨r, hr, hp⟩ := ih
      exact ⟨r, .bot rfl hP hr, by simpa only [Value.resFalseLoans] using hp⟩
  | deadMutBorrow hv hP hout _ ih =>
      subst hv hout
      obtain ⟨r, hr, hp⟩ := ih
      exact ⟨r, .deadMutBorrow rfl hP hr, by simpa only [Value.resFalseLoans] using hp⟩
  | deadShrBorrow hv hP hout _ ih =>
      subst hv hout
      obtain ⟨r, hr, hp⟩ := ih
      exact ⟨r, .deadShrBorrow rfl hP hr, by simpa only [Value.resFalseLoans] using hp⟩
  | shrLoan hv hP hout _ ih =>
      subst hv hout
      obtain ⟨r, hr, hp⟩ := ih
      exact ⟨r, .shrLoan rfl hP hr, by simpa only [Value.resFalseLoans] using hp⟩
  | activatedResBorrow hv hP hout _ ih =>
      subst hv hout
      obtain ⟨r, hr, hp⟩ := ih
      exact ⟨r, .activatedResBorrow rfl hP hr, by simpa only [Value.resFalseLoans] using hp⟩
  | resLoan hv hP hout _ ih =>
      subst hv hout
      obtain ⟨r, hr, hp⟩ := ih
      refine ⟨r, .resLoan rfl hP hr, ?_⟩
      simp only [Value.resFalseLoans, List.append_assoc]
      exact hp.append_left _
  | activatedResLoan hv hP hout _ ih =>
      subst hv hout
      obtain ⟨r, hr, hp⟩ := ih
      exact ⟨r, .activatedResLoan rfl hP hr, by simpa only [Value.resFalseLoans] using hp⟩
  | cyclicResLoan hv hP hout _ ih =>
      subst hv hout
      obtain ⟨r, hr, hp⟩ := ih
      exact ⟨r, .cyclicResLoan rfl hP hr, by simpa only [Value.resFalseLoans] using hp⟩
  | ifThenElse hv hP hout _ ih =>
      subst hv hout
      obtain ⟨r, hr, hp⟩ := ih
      exact ⟨r, .ifThenElse rfl hP hr, by simpa only [Value.resFalseLoans] using hp⟩

/-- A write of a value with the unreserved loans of the overwritten one keeps the unreserved
    loans. -/
theorem Write.resKept {w w' nt : Value} {P : PathElems} (h : Write w P nt w')
    (hold : ∀ r, Read w P r → nt.resFalseLoans.Perm r.resFalseLoans) : w.ResKept w' := by
  obtain ⟨r, hr, hp⟩ := h.resFalseLoans_perm
  have hp' : (w'.resFalseLoans ++ r.resFalseLoans).Perm (w.resFalseLoans ++ r.resFalseLoans) :=
    hp.trans ((hold r hr).append_left _)
  intro x hx
  exact ((List.perm_append_right_iff _).mp hp').mem_iff.mpr hx

/-- A write of a value keeping the unreserved loans of the overwritten one keeps them. -/
theorem Write.resKept_of {w w' nt : Value} {P : PathElems} (h : Write w P nt w')
    (hold : ∀ r, Read w P r → r.ResKept nt) : w.ResKept w' := by
  obtain ⟨r, hr, hp⟩ := h.resFalseLoans_perm
  intro x hx
  have hx' : x ∈ w'.resFalseLoans ++ r.resFalseLoans :=
    hp.mem_iff.mpr (List.mem_append_left _ hx)
  rcases List.mem_append.mp hx' with hx' | hx'
  · exact hx'
  · obtain ⟨Q, u, hQ, hu⟩ := Value.exists_read_of_mem_resFalseLoans nt (hold r hr x hx')
    exact Read.mem_resFalseLoans (h.readback.append hQ) hu

end BorrowCheck.LLBCA

end
