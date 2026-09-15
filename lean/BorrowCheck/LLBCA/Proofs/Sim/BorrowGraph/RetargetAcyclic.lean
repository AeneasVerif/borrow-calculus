/- Retargeting preserves zero-distance loan occurrences. -/
module

public import BorrowCheck.LLBCA.Proofs.Sim.BorrowGraph.BorrowDep
public import BorrowCheck.LLBCA.Proofs.Sim.Reorg.RetargetDefs
public import BorrowCheck.LLBCA.Proofs.RetargetSharedUnique

@[expose] public section

namespace BorrowCheck.LLBCA

mutual

/-- Mutable and cyclic loan identifiers reachable without crossing a pointer
    indirection. Shared loans are transparent but are not dependency targets. -/
def Value.zeroLoans : Value → List LoanId
  | .mutLoan _ ℓ _ _ _ _ => [ℓ]
  | .cyclicMutLoan _ ℓ _ _ _ => [ℓ]
  | .var _ v => v.zeroLoans
  | .tuple vs => Values.zeroLoans vs
  | .adt _ _ _ _ _ vs => Values.zeroLoans vs
  | .virtualMutLoan _ _ v _ _ => v.zeroLoans
  | .fakeMutLoan _ v => v.zeroLoans
  | .shrLoan _ _ _ v => v.zeroLoans
  | .deadMutBorrow _ _ _ (some v) => v.zeroLoans
  | .deadShrBorrow _ _ (some v) => v.zeroLoans
  | .bot (some v) _ => v.zeroLoans
  | _ => []

def Values.zeroLoans : List Value → List LoanId
  | [] => []
  | v :: vs => v.zeroLoans ++ Values.zeroLoans vs

end

private theorem Values.zeroLoans_flatMap (vs : List Value) :
    Values.zeroLoans vs = vs.flatMap Value.zeroLoans := by
  induction vs with
  | nil => rfl
  | cons v vs ih => simp only [Values.zeroLoans, List.flatMap_cons, ih]

private theorem Values.zeroLoans_congr {vs ws : List Value}
    (hlen : vs.length = ws.length)
    (h : ∀ i (hi : i < vs.length), ws[i].zeroLoans = vs[i].zeroLoans) :
    Values.zeroLoans ws = Values.zeroLoans vs := by
  rw [Values.zeroLoans_flatMap, Values.zeroLoans_flatMap]
  have heq : ws.map Value.zeroLoans = vs.map Value.zeroLoans := by
    apply List.ext_getElem (by simp [hlen])
    intro i hi hi'
    simpa only [List.getElem_map] using h i (by simpa using hi')
  have hflat : ∀ xs : List Value,
      xs.flatMap Value.zeroLoans = (xs.map Value.zeroLoans).flatten := by
    intro xs
    induction xs with
    | nil => rfl
    | cons v vs ih =>
        simp only [List.flatMap_cons, List.map_cons, List.flatten_cons, ih]
  rw [hflat, hflat, heq]

/-- Ordinary value subtyping preserves the complete list of zero-distance
    mutable/cyclic loans. No well-formedness or acyclicity premise is needed. -/
theorem Subtype.zeroLoans {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : BC.LftCtx}
    {Α : BC.LftSet} {Λ : Finset LoanId} {v w : Value}
    (h : Subtype D Δ Γ Α Λ v w) : w.zeroLoans = v.zeroLoans := by
  apply Subtype.rec (t := h)
    (motive_1 := fun _ _ v w _ => w.zeroLoans = v.zeroLoans)
    (motive_2 := fun _ _ _ _ => True)
  case refl => intros; subst_vars; rfl
  case transRule =>
    intro Α Λ v₀ v₁ v₂ h₀ h₁ ih₀ ih₁
    exact ih₁.trans ih₀
  case mutBorrow => intros; subst_vars; rfl
  case cyclicMutBorrow => intros; subst_vars; rfl
  case deadMutBorrow =>
    intros
    subst_vars
    rename_i inner hle hpromise hcurrent
    cases inner with
    | none => rfl
    | some v => rfl
  case shrBorrow => intros; subst_vars; rfl
  case deadShrBorrow =>
    intros
    subst_vars
    rename_i inner hle hview
    cases inner with
    | none => rfl
    | some v => rfl
  case mutLoan => intros; subst_vars; rfl
  case cyclicMutLoan => intros; subst_vars; rfl
  case virtualMutLoan => intros; subst_vars; assumption
  case fakeMutLoan => intros; subst_vars; assumption
  case virtualMutLoanDeadLeft =>
    intro Α Λ v v' inner α₀ α τ_f τs vl hv hd hlen hfirst hlast hsubs htos ihs
    subst v
    have hchain : ∀ i (hi : i ≤ (τ_f :: τs).length),
        (vl[i]'(by omega)).zeroLoans = (vl[0]'(by omega)).zeroLoans := by
      intro i hi
      induction i with
      | zero => rfl
      | succ i ih =>
          exact (ihs i (by omega)).trans (ih (by omega))
    have hfinal := hchain (τ_f :: τs).length le_rfl
    simpa only [hfirst, hlast, Value.zeroLoans] using hfinal
  case fakeMutLoanDeadLeft => intros; subst_vars; assumption
  case shrLoan => intros; subst_vars; assumption
  case shrLoanDeadLeft => intros; subst_vars; assumption
  case box => intros; subst_vars; rfl
  case tuple =>
    intros
    subst_vars
    apply Values.zeroLoans_congr
    · assumption
    · assumption
  case adt =>
    intros
    subst_vars
    apply Values.zeroLoans_congr
    · assumption
    · assumption
  case bot => intros; subst_vars; assumption
  case botBotEmpty => intros; subst_vars; rfl
  case botBotValue => intros; subst_vars; assumption
  case mutBorrowDeadRight => intros; subst_vars; rfl
  case shrBorrowDeadRight => intros; subst_vars; rfl
  case virtualMutLoanRight => intros; subst_vars; assumption
  case fakeMutLoanRight => intros; subst_vars; assumption
  case shrLoanRight => intros; subst_vars; assumption
  case lit => intros; trivial
  case var => intros; trivial
  case tuple => intros; trivial
  case mutBorrow => intros; trivial
  case cyclicMutBorrow => intros; trivial
  case deadMutBorrow => intros; trivial
  case mutLoan => intros; trivial
  case cyclicMutLoan => intros; trivial
  case virtualMutLoan => intros; trivial
  case fakeMutLoan => intros; trivial
  case shrBorrow => intros; trivial
  case deadShrBorrow => intros; trivial
  case shrLoan => intros; trivial
  case box => intros; trivial
  case bot => intros; trivial
  case adt => intros; trivial

theorem SubtypeSteps.zeroLoans {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : BC.LftCtx}
    {v w : Value} (h : SubtypeSteps D Δ Γ v w) : w.zeroLoans = v.zeroLoans := by
  induction h with
  | refl => rfl
  | step hsub => exact hsub.zeroLoans
  | trans h₀ h₁ ih₀ ih₁ => exact ih₁.trans ih₀

private theorem Value.root_loan_mem_zeroLoans {v : Value} {ℓ : LoanId}
    (h : v.toMutOrCyclicLoan = some ℓ) : ℓ ∈ v.zeroLoans := by
  cases v with
  | mutLoan vis id α₀ α τ_f τs =>
      cases h
      simp [Value.zeroLoans]
  | cyclicMutLoan vis id α τ_f τs =>
      cases h
      simp [Value.zeroLoans]
  | lit l
  | var name v
  | tuple vs
  | box v
  | mutBorrow id α₀ α τ_p v
  | deadMutBorrow α τ_p τ_c v
  | cyclicMutBorrow id α τ_p τ_c v
  | virtualMutLoan α₀ α v τ_f τs
  | fakeMutLoan α v
  | shrLoan vis id α v
  | shrBorrow id P α₀ τ₀ α τ
  | deadShrBorrow α τ v
  | adt T n cons αs τs vs
  | bot v τ => cases h

/-- A zero-distance path to a mutable/cyclic loan contributes its identifier
    to the source's `zeroLoans` list. -/
theorem Read.mem_zeroLoans {v w : Value} {P : PathElems} {ℓ : LoanId}
    (hr : Read v P w) (hzero : P.derefCount = 0)
    (hid : w.toMutOrCyclicLoan = some ℓ) : ℓ ∈ v.zeroLoans := by
  revert hzero hid
  induction hr with
  | base hP hw =>
      intro hz hid
      subst_vars
      exact Value.root_loan_mem_zeroLoans hid
  | var hv hP hr ih
  | deadMutBorrow hv hP hr ih
  | deadShrBorrow hv hP hr ih
  | virtualMutLoan hv hP hr ih
  | fakeMutLoan hv hP hr ih
  | shrLoan hv hP hr ih
  | bot hv hP hr ih =>
      intro hz hid
      subst_vars
      exact ih (by simpa [PathElem.derefCount] using hz) hid
  | derefBox hv hP hr ih
  | derefMutBorrow hv hP hr ih
  | cyclicMutBorrow hv hP hr ih =>
      intro hz hid
      subst_vars
      simp [PathElem.derefCount] at hz
  | fieldTuple hv hget hP hr ih
  | fieldAdt hv hget hP hr ih =>
      intro hz hid
      subst_vars
      simp only [Value.zeroLoans, Values.zeroLoans_flatMap, List.mem_flatMap]
      exact ⟨_, List.mem_of_getElem? hget,
        ih (by simpa [PathElem.derefCount] using hz) hid⟩

/-- Every identifier counted by `zeroLoans` has an actual zero-distance read. -/
theorem Value.zeroLoans_read {v : Value} {ℓ : LoanId} (h : ℓ ∈ v.zeroLoans) :
    ∃ P w, Read v P w ∧ w.toMutOrCyclicLoan = some ℓ ∧ P.derefCount = 0 := by
  have aux : ∀ n (v : Value), sizeOf v ≤ n → ℓ ∈ v.zeroLoans →
      ∃ P w, Read v P w ∧ w.toMutOrCyclicLoan = some ℓ ∧ P.derefCount = 0 := by
    intro n
    induction n using Nat.strong_induction_on with
    | h n ih =>
      intro v hsize hmem
      cases v with
      | mutLoan vis id α₀ α τ_f τs =>
          simp only [Value.zeroLoans, List.mem_singleton] at hmem
          subst id
          exact ⟨[], _, .base rfl rfl, rfl, rfl⟩
      | cyclicMutLoan vis id α τ_f τs =>
          simp only [Value.zeroLoans, List.mem_singleton] at hmem
          subst id
          exact ⟨[], _, .base rfl rfl, rfl, rfl⟩
      | var name v =>
          obtain ⟨P, w, hr, hid, hz⟩ := ih (sizeOf v)
            (by simp only [Value.var.sizeOf_spec] at hsize; omega) v le_rfl hmem
          exact ⟨.var :: P, w, .var rfl rfl hr, hid,
            by simpa [PathElem.derefCount] using hz⟩
      | virtualMutLoan α₀ α v τ_f τs =>
          obtain ⟨P, w, hr, hid, hz⟩ := ih (sizeOf v)
            (by simp only [Value.virtualMutLoan.sizeOf_spec] at hsize; omega) v le_rfl hmem
          exact ⟨.loan :: P, w, .virtualMutLoan rfl rfl hr, hid,
            by simpa [PathElem.derefCount] using hz⟩
      | fakeMutLoan α v =>
          obtain ⟨P, w, hr, hid, hz⟩ := ih (sizeOf v)
            (by simp only [Value.fakeMutLoan.sizeOf_spec] at hsize; omega) v le_rfl hmem
          exact ⟨.loan :: P, w, .fakeMutLoan rfl rfl hr, hid,
            by simpa [PathElem.derefCount] using hz⟩
      | shrLoan vis id α v =>
          obtain ⟨P, w, hr, hid, hz⟩ := ih (sizeOf v)
            (by simp only [Value.shrLoan.sizeOf_spec] at hsize; omega) v le_rfl hmem
          exact ⟨.loan :: P, w, .shrLoan rfl rfl hr, hid,
            by simpa [PathElem.derefCount] using hz⟩
      | deadMutBorrow α τ_p τ_c v =>
          cases v with
          | none => simp [Value.zeroLoans] at hmem
          | some v =>
              obtain ⟨P, w, hr, hid, hz⟩ := ih (sizeOf v)
                (by simp only [Value.deadMutBorrow.sizeOf_spec, Option.some.sizeOf_spec]
                      at hsize
                    omega) v le_rfl hmem
              exact ⟨.bot :: P, w, .deadMutBorrow rfl rfl hr, hid,
                by simpa [PathElem.derefCount] using hz⟩
      | deadShrBorrow α τ v =>
          cases v with
          | none => simp [Value.zeroLoans] at hmem
          | some v =>
              obtain ⟨P, w, hr, hid, hz⟩ := ih (sizeOf v)
                (by simp only [Value.deadShrBorrow.sizeOf_spec, Option.some.sizeOf_spec]
                      at hsize
                    omega) v le_rfl hmem
              exact ⟨.bot :: P, w, .deadShrBorrow rfl rfl hr, hid,
                by simpa [PathElem.derefCount] using hz⟩
      | bot v τ =>
          cases v with
          | none => simp [Value.zeroLoans] at hmem
          | some v =>
              obtain ⟨P, w, hr, hid, hz⟩ := ih (sizeOf v)
                (by simp only [Value.bot.sizeOf_spec, Option.some.sizeOf_spec] at hsize
                    omega) v le_rfl hmem
              exact ⟨.bot :: P, w, .bot rfl rfl hr, hid,
                by simpa [PathElem.derefCount] using hz⟩
      | tuple vs =>
          simp only [Value.zeroLoans, Values.zeroLoans_flatMap, List.mem_flatMap] at hmem
          obtain ⟨v_i, hvi, hmem⟩ := hmem
          obtain ⟨i, hget⟩ := List.getElem?_of_mem hvi
          have hsmaller := List.sizeOf_lt_of_mem hvi
          obtain ⟨P, w, hr, hid, hz⟩ := ih (sizeOf v_i)
            (by simp only [Value.tuple.sizeOf_spec] at hsize; omega) v_i le_rfl hmem
          exact ⟨.field i :: P, w, .fieldTuple rfl hget rfl hr, hid,
            by simpa [PathElem.derefCount] using hz⟩
      | adt T index cons αs τs vs =>
          simp only [Value.zeroLoans, Values.zeroLoans_flatMap, List.mem_flatMap] at hmem
          obtain ⟨v_i, hvi, hmem⟩ := hmem
          obtain ⟨i, hget⟩ := List.getElem?_of_mem hvi
          have hsmaller := List.sizeOf_lt_of_mem hvi
          obtain ⟨P, w, hr, hid, hz⟩ := ih (sizeOf v_i)
            (by simp only [Value.adt.sizeOf_spec] at hsize; omega) v_i le_rfl hmem
          exact ⟨.field i :: P, w, .fieldAdt rfl hget rfl hr, hid,
            by simpa [PathElem.derefCount] using hz⟩
      | lit l
      | box v
      | mutBorrow id α₀ α τ_p v
      | cyclicMutBorrow id α τ_p τ_c v
      | shrBorrow id P α₀ τ₀ α τ => simp [Value.zeroLoans] at hmem
  exact aux (sizeOf v) v le_rfl h

/-- Zero-distance loan reads can be transported backwards across any finite
    sequence of ordinary value subtypings. -/
theorem SubtypeSteps.zero_loan_origin {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : BC.LftCtx}
    {v w u : Value} {P : PathElems} {ℓ : LoanId}
    (h : SubtypeSteps D Δ Γ v w) (hr : Read w P u)
    (hid : u.toMutOrCyclicLoan = some ℓ) (hz : P.derefCount = 0) :
    ∃ Q u₀, Read v Q u₀ ∧ u₀.toMutOrCyclicLoan = some ℓ ∧ Q.derefCount = 0 := by
  have hmem := hr.mem_zeroLoans hz hid
  rw [h.zeroLoans] at hmem
  exact Value.zeroLoans_read hmem

/-- A zero-count cycle uses only zero-count direct edges. Transporting those
    edges suffices for the counted acyclicity invariant. -/
theorem Env.BorrowDepAcyclic.of_zero_direct_origin {Ω Ω' : Env}
    (hacyc : Ω.BorrowDepAcyclic)
    (horigin : ∀ {ℓ ℓ'}, DirectBorrowDep Ω' ℓ ℓ' 0 → DirectBorrowDep Ω ℓ ℓ' 0) :
    Ω'.BorrowDepAcyclic := by
  have lift : ∀ {ℓ ℓ' n}, BorrowDep Ω' ℓ ℓ' n → n = 0 → BorrowDep Ω ℓ ℓ' 0 := by
    intro ℓ ℓ' n hdep
    induction hdep with
    | single hdir =>
        intro hn
        rw [hn] at hdir
        exact .single (horigin hdir)
    | @trans ℓ ℓ'' ℓ' n n₀ m hsum h₀ h₁ ih₀ ih₁ =>
        intro hn
        have hn₀ : n₀ = 0 := by omega
        have hm : m = 0 := by omega
        exact .trans rfl (ih₀ hn₀) (ih₁ hm)
  intro ℓ n hdep
  by_cases hn : n = 0
  · subst n
    exact hacyc (lift hdep rfl)
  · omega

private theorem RetargetedBindings.binding_origin {D : BC.DeclCtx} {Δ : TyVarCtx}
    {Γ : BC.LftCtx} {Ω : Env} {Λ : Finset LoanId}
    {source target : List (Binder × Value)}
    (h : RetargetedBindings D Δ Γ Ω Λ source target)
    {i : Nat} {b' : Binder × Value} (hget : target[i]? = some b') :
    ∃ b, source[i]? = some b ∧ BindingRetargets D Δ Γ Ω b b' := by
  induction h generalizing i b' with
  | nil => simp at hget
  | @cons Λ sourceHead targetHead sourceTail targetTail hhead hsub htail ih =>
      cases i with
      | zero =>
          simp only [List.getElem?_cons_zero, Option.some.injEq] at hget
          subst b'
          exact ⟨sourceHead, rfl, hhead⟩
      | succ i =>
          simp only [List.getElem?_cons_succ] at hget
          obtain ⟨b, hsource, hrel⟩ := ih hget
          exact ⟨b, by simpa only [List.getElem?_cons_succ] using hsource, hrel⟩

/-- Every target mutable/cyclic borrow comes from a source borrow with the same
    identifier and exactly the same zero-distance loan list in its pointee.
    Target uniqueness identifies the pointee supplied by borrow transport with
    the particular target borrow being read. -/
theorem RetargetedBindings.borrow_zeroLoans_origin
    {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : BC.LftCtx}
    {Ω Ω' : Env} {Λ : Finset LoanId} {allowDead allowDead' : Bool}
    (hD : D.WellFormed) (hwf : Ω.WellFormed D Δ Γ allowDead)
    (hwf' : Ω'.WellFormed D Δ Γ allowDead')
    (h : RetargetedBindings D Δ Γ Ω Λ Ω.bindings Ω'.bindings)
    {π : Path} {v_b v_c : Value} {ℓ : LoanId}
    (hr : EnvRead Ω' π v_b) (hid : v_b.toMutOrCyclicBorrow = some (ℓ, v_c)) :
    ∃ π₀ v_b₀ v_c₀, EnvRead Ω π₀ v_b₀ ∧
      v_b₀.toMutOrCyclicBorrow = some (ℓ, v_c₀) ∧
      v_c₀.zeroLoans = v_c.zeroLoans := by
  cases hr with
  | @base target hlook hinner =>
      obtain ⟨b', hget', htarget⟩ := Option.map_eq_some_iff.mp hlook
      obtain ⟨b, hget, hrel⟩ := h.binding_origin hget'
      have hlook₀ : Ω.lookup π.pos = some b.2 := by
        unfold Env.lookup
        rw [hget]
        rfl
      have hroot := hwf.bindingsWf b (List.mem_of_getElem? hget)
      have hsub := hrel.2.2.1
      rw [htarget] at hsub
      cases v_b with
      | mutBorrow id α₀ α τ_p inner =>
          simp only [Value.toMutOrCyclicBorrow, Option.some.injEq, Prod.mk.injEq] at hid
          rcases hid with ⟨rfl, rfl⟩
          obtain ⟨Q₀, β₀, β, σ_p, w_c, hread₀, htrace₀⟩ :=
            hsub.mutBorrowOrigin hinner
          obtain ⟨Q', γ, τ'_p, w'_c, hread', htrace', hge, hpromise, hsteps⟩ :=
            (hsub.mutBorrowTargets hD hroot).read hread₀
          have hanchor : EnvRead Ω' π (.mutBorrow id α₀ α τ_p inner) :=
            .base hlook hinner
          have htargetRead : EnvRead Ω' ⟨π.pos, Q'⟩
              (.mutBorrow id β₀ γ τ'_p w'_c) := .base hlook hread'
          have hpath := hwf'.borrowUnique hanchor htargetRead rfl rfl
          rw [hpath] at htargetRead
          have hvalue := EnvRead.det htargetRead hanchor
          have hcur := (Value.mutBorrow.inj hvalue).2.2.2.2
          rw [hcur] at hsteps
          exact ⟨⟨π.pos, Q₀⟩, _, w_c, .base hlook₀ hread₀, rfl, hsteps.zeroLoans.symm⟩
      | cyclicMutBorrow id α τ_p τ_c inner =>
          simp only [Value.toMutOrCyclicBorrow, Option.some.injEq, Prod.mk.injEq] at hid
          rcases hid with ⟨rfl, rfl⟩
          obtain ⟨Q₀, β, σ_p, σ_c, hread₀, htrace⟩ :=
            hsub.cyclicLinks.borrowOrigin hinner
          exact ⟨⟨π.pos, Q₀⟩, _, inner, .base hlook₀ hread₀, rfl, rfl⟩
      | lit l
      | var name v
      | tuple vs
      | box v
      | deadMutBorrow α τ_p τ_c v
      | mutLoan vis id α₀ α τ_f τs
      | cyclicMutLoan vis id α τ_f τs
      | virtualMutLoan α₀ α v τ_f τs
      | fakeMutLoan α v
      | shrLoan vis id α v
      | shrBorrow id P α₀ τ₀ α τ
      | deadShrBorrow α τ v
      | adt T n cons αs τs vs
      | bot v τ => cases hid

/-- A well-formed environment obtained by ordinary binding retargeting preserves
    counted borrow-dependency acyclicity. Only zero-distance loan reads need
    transport; no unjustified preservation of full pointer paths is assumed. -/
theorem RetargetedBindings.borrowDepAcyclic
    {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : BC.LftCtx}
    {Ω Ω' : Env} {Λ : Finset LoanId} {allowDead allowDead' : Bool}
    (hD : D.WellFormed) (hwf : Ω.WellFormed D Δ Γ allowDead)
    (hwf' : Ω'.WellFormed D Δ Γ allowDead')
    (h : RetargetedBindings D Δ Γ Ω Λ Ω.bindings Ω'.bindings)
    (hacyc : Ω.BorrowDepAcyclic) : Ω'.BorrowDepAcyclic := by
  apply hacyc.of_zero_direct_origin
  intro ℓ ℓ' hdep
  cases hdep with
  | borrow hanchor hid hread hborrow hn => omega
  | loan hanchor hid hread hloan hn =>
      obtain ⟨π₀, v_b₀, v_c₀, hanchor₀, hid₀, heq⟩ :=
        h.borrow_zeroLoans_origin hD hwf hwf' hanchor hid
      have hmem := hread.mem_zeroLoans hn.symm hloan
      rw [← heq] at hmem
      obtain ⟨Q, u, hread₀, hloan₀, hz⟩ := Value.zeroLoans_read hmem
      exact .loan hanchor₀ hid₀ hread₀ hloan₀ hz.symm

end BorrowCheck.LLBCA

end
