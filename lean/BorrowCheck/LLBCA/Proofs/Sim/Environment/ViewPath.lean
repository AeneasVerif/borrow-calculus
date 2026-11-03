/-
  BorrowCheck.LLBCA.Proofs.Sim.Environment.ViewPath — descending into payloads along the view

  `valuefrozen(Γ, v)` (`Value.FrozenValue`) constrains the BC view of a type-variable payload
  and the initial lifetimes of its visible loans and borrows; its third conjunct
  `frozen_local` reaches the off-view positions (`⊥` contents, retained values, folded
  fields, …), but checks the fields of a folded ADT value with its hidden list counted as
  frozen. So `valuefrozen` is not preserved by an arbitrary read (as the former deep check
  `Value.Frozen` was, `Value.Frozen.read`). It is preserved along a *view path*: a read that
  only enters the children whose BC view is part of the parent's BC view.
-/
module

public import BorrowCheck.LLBCA.Proofs.Sim.Environment.FramingRule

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

/-- `frozen_local` of an element of a list. -/
theorem Values.FrozenLocal.get {Γ : BC.LftCtx} :
    ∀ {vs : List Value} {i : Nat} {v : Value}, Values.FrozenLocal Γ vs → vs[i]? = some v →
      v.FrozenLocal Γ
  | [], _, _, _, hget => by simp at hget
  | w :: ws, 0, v, h, hget => by
      simp only [List.getElem?_cons_zero, Option.some.injEq] at hget
      subst hget
      exact h.1
  | w :: ws, i + 1, v, h, hget => by
      simp only [List.getElem?_cons_succ] at hget
      exact Values.FrozenLocal.get h.2 hget

/-- `frozen_local(Γ, ·)` descends along a view path (which never enters the fields of a
    folded ADT value). -/
theorem Value.FrozenLocal.viewPath {Γ : BC.LftCtx} {v w : Value} {P : PathElems}
    (hp : Value.ViewPath v P w) (h : v.FrozenLocal Γ) : w.FrozenLocal Γ := by
  induction hp with
  | base _ hw =>
      subst hw
      exact h
  | derefBox hv _ _ ih =>
      subst hv
      exact ih h
  | derefMutBorrow hv _ _ ih =>
      subst hv
      exact ih h.2.2.2.2
  | fakeMutLoan hv _ _ ih =>
      subst hv
      exact ih h.2
  | shrLoan hv _ _ ih =>
      subst hv
      exact ih h.2
  | ifThenElse hv _ _ ih =>
      subst hv
      exact ih h.1
  | resLoan hv _ _ ih =>
      subst hv
      exact ih h.2.2.2.2.1
  | fieldTuple hv hget _ _ ih =>
      subst hv
      exact ih (Values.FrozenLocal.get h hget)
  | fieldAdt hv hget _ _ ih =>
      subst hv
      exact ih (Values.FrozenLocal.get h.1 hget)

/-- `valuefrozen(Γ, ·)` descends along a view path: the replacement of `Value.Frozen.read`,
    which is false for `valuefrozen` along arbitrary reads (the view checks do not reach the
    off-view positions, and `frozen_local` counts the hidden list of a folded value as frozen
    in its fields). -/
theorem Value.FrozenValue.viewPath {Γ : LftCtx} {v w : Value} {P : PathElems}
    (h : v.FrozenValue Γ) (hp : Value.ViewPath v P w) : w.FrozenValue Γ :=
  ⟨h.1.viewPath hp, h.2.1.initsPath hp.initsPath, h.2.2.viewPath hp⟩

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
    satisfying `valuefrozen`: the replacement of the payload part of
    `cyclic_borrow_read_no_var` (under the new check such a borrow may sit *off* the view of
    a payload, in the fields of a folded value listing its lifetime, so the conclusion is
    restricted to view paths). -/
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

mutual
/-- **`frozen_local` gives the former payload check.** If `v` is `frozen_local` in `Γ` and
    its hidden lists are in `H`, then every inspected lifetime of `v` is in `Γ.frozen ∪ H`
    (`Value.FrozenIn`): with `H = hidden(Γ)` (`hidden_wf`, second point), this is
    `Value.Frozen`, which the ending proofs read below a `var`
    (`Env.WellFormed.envRead_frozen_of_underVar`). -/
theorem Value.FrozenLocal.frozenIn {H : Finset Lifetime} :
    ∀ {Γ Γ' : BC.LftCtx} (v : Value), Γ.frozen ∪ H ⊆ Γ'.frozen → v.hiddenLists ⊆ H →
      v.FrozenLocal Γ → v.FrozenIn Γ'
  | _, _, .lit _ _, _, _, h => h
  | _, _, .var _ v, hs, hl, h =>
      Value.FrozenLocal.frozenIn v hs
        ((Value.hiddenLists_childAt (e := .var) rfl).trans hl) h
  | _, _, .tuple vs, hs, hl, h =>
      Values.FrozenLocal.frozenIn vs hs
        (fun u hu => (Value.hiddenLists_tuple_mem hu).trans hl) h
  | _, _, .mutLoan _ _ _ _ _ _, hs, _, h =>
      have hf := (Finset.subset_union_left).trans hs
      ⟨hf h.1, hf h.2.1, BCValueAllFrozenDeep.mono hf h.2.2.1,
        fun τ hτ => BCValueAllFrozenDeep.mono hf (h.2.2.2 τ hτ)⟩
  | _, _, .mutBorrow _ _ _ _ _ v, hs, hl, h =>
      have hf := (Finset.subset_union_left).trans hs
      ⟨hf h.1, BC.LftFrozenOpt.mono hf h.2.1, BCValueAllFrozenDeep.mono hf h.2.2.1,
        BCValueAllFrozenDeep.mono hf h.2.2.2.1,
        Value.FrozenLocal.frozenIn v hs
          ((Value.hiddenLists_childAt (e := .deref) rfl).trans hl) h.2.2.2.2⟩
  | _, _, .deadMutBorrow _ _ _ _ _, hs, _, h =>
      have hf := (Finset.subset_union_left).trans hs
      ⟨BC.LftFrozenOpt.mono hf h.1, BCValueAllFrozenDeep.mono hf h.2.1,
        BCValueAllFrozenDeep.mono hf h.2.2.1, BCValueAllFrozenDeep.mono hf h.2.2.2.1,
        BCValueAllFrozenDeep.mono hf h.2.2.2.2⟩
  | _, _, .cyclicMutLoan _ _ _ _ _ _, _, _, h => h.elim
  | _, _, .cyclicMutBorrow _ _ _ _ _ _ _ v, hs, hl, h =>
      have hf := (Finset.subset_union_left).trans hs
      ⟨BC.LftFrozenOpt.mono hf h.1, BCValueAllFrozenDeep.mono hf h.2.1,
        BCValueAllFrozenDeep.mono hf h.2.2.1, BCValueAllFrozenDeep.mono hf h.2.2.2.1,
        BCValueAllFrozenDeep.mono hf h.2.2.2.2.1,
        Value.FrozenLocal.frozenIn v hs
          ((Value.hiddenLists_childAt (e := .cycle) rfl).trans hl) h.2.2.2.2.2⟩
  | _, _, .virtualMutLoan _ _ v _ _, hs, hl, h =>
      have hf := (Finset.subset_union_left).trans hs
      ⟨hf h.1, hf h.2.1,
        Value.FrozenLocal.frozenIn v hs
          ((Value.hiddenLists_childAt (e := .loan) rfl).trans hl) h.2.2.1,
        BCValueAllFrozenDeep.mono hf h.2.2.2.1,
        fun τ hτ => BCValueAllFrozenDeep.mono hf (h.2.2.2.2 τ hτ)⟩
  | _, _, .fakeMutLoan _ v, hs, hl, h =>
      have hf := (Finset.subset_union_left).trans hs
      ⟨BC.LftFrozenOpt.mono hf h.1,
        Value.FrozenLocal.frozenIn v hs
          ((Value.hiddenLists_childAt (e := .loan) rfl).trans hl) h.2⟩
  | _, _, .shrLoan _ _ _ v, hs, hl, h =>
      have hf := (Finset.subset_union_left).trans hs
      ⟨h.1.imp id (BC.LftFrozenOpt.mono hf),
        Value.FrozenLocal.frozenIn v hs
          ((Value.hiddenLists_childAt (e := .loan) rfl).trans hl) h.2⟩
  | _, _, .shrBorrow _ _ _ _ _, hs, _, h =>
      have hf := (Finset.subset_union_left).trans hs
      ⟨hf h.1, BCValueAllFrozenDeep.mono hf h.2.1, BC.LftFrozenOpt.mono hf h.2.2.1,
        BCValueAllFrozenDeep.mono hf h.2.2.2⟩
  | _, _, .deadShrBorrow _ _ _, hs, _, h =>
      have hf := (Finset.subset_union_left).trans hs
      ⟨BC.LftFrozenOpt.mono hf h.1, BCValueAllFrozenDeep.mono hf h.2.1,
        BCValueAllFrozenDeep.mono hf h.2.2⟩
  | _, _, .resBorrow _ _ _ _ _ _ _ _ _ _, hs, _, h => by
      have hf := (Finset.subset_union_left).trans hs
      obtain ⟨ha₀, ha, hb₀, hb, hp, hf₀, hf', hts⟩ := h
      exact ⟨hf ha₀, hf ha, hf hb₀, BC.LftFrozenOpt.mono hf hb,
        BCValueAllFrozenDeep.mono hf hp, BCValueAllFrozenDeep.mono hf hf₀,
        BCValueAllFrozenDeep.mono hf hf', fun τ hτ => BCValueAllFrozenDeep.mono hf (hts τ hτ)⟩
  | _, _, .activatedResBorrow _ _ _ _ v, hs, hl, h => by
      have hf := (Finset.subset_union_left).trans hs
      obtain ⟨ha, hb, hv, hp, hf'⟩ := h
      exact ⟨BC.LftFrozenOpt.mono hf ha, BC.LftFrozenOpt.mono hf hb,
        Value.FrozenLocal.frozenIn v hs
          ((Value.hiddenLists_childAt (e := .loan) rfl).trans hl) hv,
        BCValueAllFrozenDeep.mono hf hp, BCValueAllFrozenDeep.mono hf hf'⟩
  | _, _, .cyclicResBorrow _ _ _ _ _ _ _ _, hs, _, h => by
      have hf := (Finset.subset_union_left).trans hs
      obtain ⟨hb₀, hb, hf₀, hf', hp, hts⟩ := h
      exact ⟨hf hb₀, BC.LftFrozenOpt.mono hf hb, BCValueAllFrozenDeep.mono hf hf₀,
        BCValueAllFrozenDeep.mono hf hf', BCValueAllFrozenDeep.mono hf hp,
        fun τ hτ => BCValueAllFrozenDeep.mono hf (hts τ hτ)⟩
  | _, _, .resLoan _ _ _ _ _ v _ _ _ _ _, hs, hl, h => by
      have hf := (Finset.subset_union_left).trans hs
      obtain ⟨ha₀, ha, hb₀, hb, hc, hp, hf', hts⟩ := h
      exact ⟨hf ha₀, BC.LftFrozenOpt.mono hf ha, hf hb₀, BC.LftFrozenOpt.mono hf hb,
        Value.FrozenLocal.frozenIn v hs
          ((Value.hiddenLists_childAt (e := .loan) rfl).trans hl) hc,
        BCValueAllFrozenDeep.mono hf hp, BCValueAllFrozenDeep.mono hf hf',
        fun τ hτ => BCValueAllFrozenDeep.mono hf (hts τ hτ)⟩
  | _, _, .activatedResLoan _ _ _ _ _ v, hs, hl, h => by
      have hf := (Finset.subset_union_left).trans hs
      obtain ⟨ha, hb, hv, hp, hc, hf'⟩ := h
      exact ⟨BC.LftFrozenOpt.mono hf ha, BC.LftFrozenOpt.mono hf hb,
        Value.FrozenLocal.frozenIn v hs
          ((Value.hiddenLists_childAt (e := .loan) rfl).trans hl) hv,
        BCValueAllFrozenDeep.mono hf hp, BCValueAllFrozenDeep.mono hf hc,
        BCValueAllFrozenDeep.mono hf hf'⟩
  | _, _, .cyclicResLoan _ _ _ _ _ _ _ v, hs, hl, h => by
      have hf := (Finset.subset_union_left).trans hs
      obtain ⟨hb₀, hb, hc, hf', hts⟩ := h
      exact ⟨hf hb₀, hf hb,
        Value.FrozenLocal.frozenIn v hs
          ((Value.hiddenLists_childAt (e := .loan) rfl).trans hl) hc,
        BCValueAllFrozenDeep.mono hf hf', fun τ hτ => BCValueAllFrozenDeep.mono hf (hts τ hτ)⟩
  | _, _, .box v, hs, hl, h =>
      Value.FrozenLocal.frozenIn v hs
        ((Value.hiddenLists_childAt (e := .deref) rfl).trans hl) h
  | _, _, .adt _ _ true _ _ vs _ _, hs, hl, h =>
      have hf := (Finset.subset_union_left).trans hs
      ⟨Values.FrozenLocal.frozenIn vs hs
          (fun u hu => (Value.hiddenLists_adt_mem hu).trans hl) h.1,
        fun η hη => hf (h.2 η hη), (fun hc => nomatch hc), (fun hc => nomatch hc)⟩
  | Γ, Γ', .adt _ _ false _ _ vs ηs _, hs, hl, h => by
      have hf := (Finset.subset_union_left).trans hs
      have hη : ∀ η ∈ ηs, η ∈ H := fun η hη => hl (Value.mem_hiddenLists_adt hη)
      obtain ⟨hvs, ⟨αs, hαs, hlfts, htypes⟩, hpin⟩ := h
      have hs' : (Γ.addFrozen ηs).frozen ∪ H ⊆ Γ'.frozen := by
        intro x hx
        rcases Finset.mem_union.mp hx with hx | hx
        · rcases Finset.mem_union.mp hx with hx | hx
          · exact hs (Finset.mem_union_left _ hx)
          · exact hs (Finset.mem_union_right _ (hη x (List.mem_toFinset.mp hx)))
        · exact hs (Finset.mem_union_right _ hx)
      exact ⟨Values.FrozenLocal.frozenIn vs hs'
          (fun u hu => (Value.hiddenLists_adt_mem hu).trans hl) hvs,
        fun η hm => hs (Finset.mem_union_right _ (hη η hm)),
        fun _ => ⟨αs, hαs, fun α hα => BC.LftFrozenOpt.mono hf (hlfts α hα),
          fun τ hτ => BCValueAllFrozenDeep.mono hf (htypes τ hτ)⟩,
        fun _ hne τ hτ => BCValueAllFrozenDeep.mono hf (hpin hne τ hτ)⟩
  | _, _, .bot none _, _, _, h => h
  | _, _, .bot (some v) _, hs, hl, h =>
      Value.FrozenLocal.frozenIn v hs
        ((Value.hiddenLists_childAt (e := .bot) rfl).trans hl) h
  | _, _, .fnPtr _ _ _ _, hs, _, h =>
      have hf := (Finset.subset_union_left).trans hs
      ⟨fun τ hτ => BCValueAllFrozenDeep.mono hf (h.1 τ hτ),
        BCValueAllFrozenDeep.mono hf h.2.1, BCValueAllFrozenDeep.mono hf h.2.2⟩
  | _, _, .ifThenElse _ _ v _ _, hs, hl, h =>
      have hf := (Finset.subset_union_left).trans hs
      ⟨Value.FrozenLocal.frozenIn v hs
          ((Value.hiddenLists_childAt (e := .ifThenElse) rfl).trans hl) h.1,
        BCValueAllFrozenDeep.mono hf h.2.1, BCValueAllFrozenDeep.mono hf h.2.2⟩

/-- `Value.FrozenLocal.frozenIn` on lists. -/
theorem Values.FrozenLocal.frozenIn {H : Finset Lifetime} :
    ∀ {Γ Γ' : BC.LftCtx} (vs : List Value), Γ.frozen ∪ H ⊆ Γ'.frozen →
      (∀ u ∈ vs, u.hiddenLists ⊆ H) → Values.FrozenLocal Γ vs → Values.FrozenIn Γ' vs
  | _, _, [], _, _, h => h
  | _, _, v :: vs, hs, hl, h =>
      ⟨Value.FrozenLocal.frozenIn v hs (hl v List.mem_cons_self) h.1,
        Values.FrozenLocal.frozenIn vs hs (fun u hu => hl u (List.mem_cons_of_mem _ hu)) h.2⟩
end

/-- `valuefrozen` with hidden lists in `hidden(Γ)` gives the former payload check
    `Value.Frozen` (every inspected lifetime frozen or hidden). -/
theorem Value.FrozenValue.frozen {Γ : LftCtx} {v : Value} (h : v.FrozenValue Γ)
    (hl : v.hiddenLists ⊆ Γ.hidden) : v.Frozen Γ :=
  Value.FrozenLocal.frozenIn v (subset_refl _) hl h.2.2

end BorrowCheck.LLBCA

end
