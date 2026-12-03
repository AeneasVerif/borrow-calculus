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
  | .resLoan _ ℓ _ _ _ v _ _ _ _ _ | .cyclicResLoan _ ℓ _ _ _ _ _ v => ℓ :: v.zeroLoans
  | .activatedResLoan _ _ _ _ _ v | .activatedResBorrow _ _ _ _ v => v.zeroLoans
  | .mutLoan _ ℓ _ _ _ _ => [ℓ]
  | .cyclicMutLoan _ ℓ _ _ _ _ => [ℓ]
  | .var _ v => v.zeroLoans
  | .ifThenElse _ _ v _ _ => v.zeroLoans
  | .tuple vs => Values.zeroLoans vs
  | .adt _ _ _ _ _ vs => Values.zeroLoans vs
  | .variants _ _ _ vs _ => Values.zeroLoans vs
  | .virtualMutLoan _ _ v _ _ => v.zeroLoans
  | .fakeMutLoan _ v => v.zeroLoans
  | .shrLoan _ _ _ v => v.zeroLoans
  | .bot (some v) _ => v.zeroLoans
  | .deadMutBorrow _ _ _ _ _ (some v) | .deadShrBorrow _ _ _ (some v) => v.zeroLoans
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
  case literalValue | symbolicElim | symbolicSubtype | fnPtr =>
    intros; subst_vars; simp only [Value.zeroLoans]
  case ifThenElse =>
    intros; subst_vars; simp only [Value.zeroLoans]; assumption
  case ifThenElse => intros; trivial
  case resLoan =>
    intros
    subst_vars
    rename_i ih ihf
    exact congrArg (List.cons _) ih
  case resBorrow | cyclicResLoan | cyclicResBorrow | activatedResLoanRight | activatedResBorrowRight =>
    intros; subst_vars; rfl
  case activatedResLoan | activatedResBorrow | activatedResLoanLeft | activatedResBorrowLeft =>
    intros; subst_vars; assumption
  case resLoan | resBorrow | cyclicResLoan | cyclicResBorrow | activatedResLoan | activatedResBorrow =>
    intros; trivial
  case refl => intros; subst_vars; rfl
  case transRule =>
    intro Α Λ v₀ v₁ v₂ h₀ h₁ ih₀ ih₁
    exact ih₁.trans ih₀
  case mutBorrow => intros; subst_vars; rfl
  case cyclicMutBorrow => intros; subst_vars; rfl
  case deadMutBorrow =>
    intro Α Λ source target α β τ_p_0 p p' τ_c_0 c c' v? hs ht ha hp hc
    subst hs; subst ht
    cases v? with
    | none => rfl
    | some w => rfl
  case shrBorrow => intros; subst_vars; rfl
  case deadShrBorrow =>
    intro Α Λ source target α β τ₀ τ τ' v? hs ht ha htau
    subst hs; subst ht
    cases v? with
    | none => rfl
    | some w => rfl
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
  case adt | variants | consVariants | variantsCons | variantsAdt =>
    intros
    subst_vars
    apply Values.zeroLoans_congr
    · assumption
    · assumption
  case bot | mutBorrowDeadRight | shrBorrowDeadRight => intros; subst_vars; assumption
  case botBotEmpty => intros; subst_vars; rfl
  case botBotValue | deadMutBorrowValue | deadShrBorrowValue =>
    intros; subst_vars; assumption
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
  case variants => intros; trivial
  case fnPtr => intros; trivial

theorem SubtypeSteps.zeroLoans {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : BC.LftCtx}
    {v w : Value} (h : SubtypeSteps D Δ Γ v w) : w.zeroLoans = v.zeroLoans := by
  induction h with
  | refl => rfl
  | step hsub => exact hsub.zeroLoans
  | trans h₀ h₁ ih₀ ih₁ => exact ih₁.trans ih₀

private theorem Value.root_loan_mem_zeroLoans {v : Value} {ℓ : LoanId}
    (h : v.toMutOrCyclicLoan = some ℓ) : ℓ ∈ v.zeroLoans := by
  cases v with
  | ifThenElse => cases h
  | resLoan | cyclicResLoan =>
      cases h
      simp [Value.zeroLoans]
  | resBorrow | activatedResLoan | activatedResBorrow | cyclicResBorrow => cases h
  | mutLoan vis id α₀ α τ_f τs =>
      cases h
      simp [Value.zeroLoans]
  | cyclicMutLoan vis id Α_c α τ_f τs =>
      cases h
      simp [Value.zeroLoans]
  | lit l
  | var name v
  | tuple vs
  | box v
  | mutBorrow id α₀ α τ_p v
  | deadMutBorrow α τ_p τ_c v
  | cyclicMutBorrow id Α_c α τ_p_0 τ_p τ_c_0 τ_c v
  | virtualMutLoan α₀ α v τ_f τs
  | fakeMutLoan α v
  | shrLoan vis id α v
  | shrBorrow id α₀ τ₀ α τ
  | deadShrBorrow α τ v
  | adt T n cons αs τs vs
  | variants T n τs vs V
  | bot v τ | fnPtr f τs τ_fn => cases h

/-- A zero-distance path to a mutable/cyclic loan contributes its identifier
    to the source's `zeroLoans` list. -/
theorem Read.mem_zeroLoans {v w : Value} {P : PathElems} {ℓ : LoanId}
    (hr : Read v P w) (hzero : P.derefCount = 0)
    (hid : w.toMutOrCyclicLoan = some ℓ) : ℓ ∈ v.zeroLoans := by
  revert hzero hid
  induction hr with
  | resLoan hv hp hi ih | cyclicResLoan hv hp hi ih =>
      intro hz hid
      subst hv; subst hp
      exact List.mem_cons_of_mem _ (ih (by simpa [PathElem.derefCount] using hz) hid)
  | activatedResLoan hv hp hi ih | activatedResBorrow hv hp hi ih | ifThenElse hv hp hi ih =>
      intro hz hid
      subst hv; subst hp
      exact ih (by simpa [PathElem.derefCount] using hz) hid
  | base hP hw =>
      intro hz hid
      subst_vars
      exact Value.root_loan_mem_zeroLoans hid
  | var hv hP hr ih
  | virtualMutLoan hv hP hr ih
  | fakeMutLoan hv hP hr ih
  | shrLoan hv hP hr ih
  | bot hv hP hr ih =>
      intro hz hid
      subst_vars
      exact ih (by simpa [PathElem.derefCount] using hz) hid
  | deadMutBorrow hv hP hr ih =>
      intro hz hid
      subst_vars
      exact ih (by simpa [PathElem.derefCount] using hz) hid
  | deadShrBorrow hv hP hr ih =>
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
  | fieldAdt hv hget hP hr ih
  | fieldVariants hv hget hP hr ih =>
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
      | ifThenElse s b inner τ_i_0 τ =>
          obtain ⟨P, w, hr, hid, hz⟩ := ih (sizeOf inner)
            (by simp only [Value.ifThenElse.sizeOf_spec] at hsize; omega) inner le_rfl hmem
          exact ⟨.ifThenElse :: P, w, .ifThenElse rfl rfl hr, hid,
            by simpa [PathElem.derefCount] using hz⟩
      | resLoan res id α₀ α p c vis β₀ β f ts =>
          simp only [Value.zeroLoans, List.mem_cons] at hmem
          rcases hmem with rfl | hmem
          · exact ⟨[], _, .base rfl rfl, rfl, rfl⟩
          · obtain ⟨P, w, hr, hid, hz⟩ := ih (sizeOf c)
              (by simp at hsize; omega) c le_rfl hmem
            exact ⟨.loan :: P, w, .resLoan rfl rfl hr, hid,
              by simpa [PathElem.derefCount] using hz⟩
      | cyclicResLoan vis id Α_c β₀ β f ts c =>
          simp only [Value.zeroLoans, List.mem_cons] at hmem
          rcases hmem with rfl | hmem
          · exact ⟨[], _, .base rfl rfl, rfl, rfl⟩
          · obtain ⟨P, w, hr, hid, hz⟩ := ih (sizeOf c)
              (by simp at hsize; omega) c le_rfl hmem
            exact ⟨.loan :: P, w, .cyclicResLoan rfl rfl hr, hid,
              by simpa [PathElem.derefCount] using hz⟩
      | activatedResLoan α p c β f inner =>
          obtain ⟨P, w, hr, hid, hz⟩ := ih (sizeOf inner)
            (by simp at hsize; omega) inner le_rfl hmem
          exact ⟨.loan :: P, w, .activatedResLoan rfl rfl hr, hid,
            by simpa [PathElem.derefCount] using hz⟩
      | activatedResBorrow α p β f inner =>
          obtain ⟨P, w, hr, hid, hz⟩ := ih (sizeOf inner)
            (by simp at hsize; omega) inner le_rfl hmem
          exact ⟨.loan :: P, w, .activatedResBorrow rfl rfl hr, hid,
            by simpa [PathElem.derefCount] using hz⟩
      | resBorrow | cyclicResBorrow => simp [Value.zeroLoans] at hmem
      | mutLoan vis id α₀ α τ_f τs =>
          simp only [Value.zeroLoans, List.mem_singleton] at hmem
          subst id
          exact ⟨[], _, .base rfl rfl, rfl, rfl⟩
      | cyclicMutLoan vis id Α_c α τ_f τs =>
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
      | deadMutBorrow α τ_p_0 τ_p τ_c_0 τ_c v =>
          cases v with
          | none => simp [Value.zeroLoans] at hmem
          | some v =>
              obtain ⟨P, w, hr, hid, hz⟩ := ih (sizeOf v)
                (by simp only [Value.deadMutBorrow.sizeOf_spec, Option.some.sizeOf_spec] at hsize
                    omega) v le_rfl hmem
              exact ⟨.bot :: P, w, .deadMutBorrow rfl rfl hr, hid,
                by simpa [PathElem.derefCount] using hz⟩
      | deadShrBorrow α τ₀ τ v =>
          cases v with
          | none => simp [Value.zeroLoans] at hmem
          | some v =>
              obtain ⟨P, w, hr, hid, hz⟩ := ih (sizeOf v)
                (by simp only [Value.deadShrBorrow.sizeOf_spec, Option.some.sizeOf_spec] at hsize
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
      | variants T index τs vs V =>
          simp only [Value.zeroLoans, Values.zeroLoans_flatMap, List.mem_flatMap] at hmem
          obtain ⟨v_i, hvi, hmem⟩ := hmem
          obtain ⟨i, hget⟩ := List.getElem?_of_mem hvi
          have hsmaller := List.sizeOf_lt_of_mem hvi
          obtain ⟨P, w, hr, hid, hz⟩ := ih (sizeOf v_i)
            (by simp only [Value.variants.sizeOf_spec] at hsize; omega) v_i le_rfl hmem
          exact ⟨.field i :: P, w, .fieldVariants rfl hget rfl hr, hid,
            by simpa [PathElem.derefCount] using hz⟩
      | lit l
      | box v
      | mutBorrow id α₀ α τ_p v
      | cyclicMutBorrow id Α_c α τ_p_0 τ_p τ_c_0 τ_c v
      | shrBorrow id α₀ τ₀ α τ | fnPtr f τs τ_fn => simp [Value.zeroLoans] at hmem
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

mutual
/-- Proof-only owner signatures: each retained-current owner is paired with
    the zero-distance loan list in its current value. -/
def Value.ownerZeroKeys : Value → List (LoanId × List LoanId)
  | .ifThenElse _ _ v _ _ => v.ownerZeroKeys
  | .mutBorrow ℓ _ _ _ _ v | .cyclicMutBorrow ℓ _ _ _ _ _ _ v
  | .resLoan _ ℓ _ _ _ v _ _ _ _ _ | .cyclicResLoan _ ℓ _ _ _ _ _ v =>
      (ℓ, v.zeroLoans) :: v.ownerZeroKeys
  | .var _ v | .box v | .virtualMutLoan _ _ v _ _ | .fakeMutLoan _ v
  | .shrLoan _ _ _ v
  | .bot (some v) _ | .activatedResLoan _ _ _ _ _ v | .activatedResBorrow _ _ _ _ v
  | .deadMutBorrow _ _ _ _ _ (some v) | .deadShrBorrow _ _ _ (some v) =>
      v.ownerZeroKeys
  | .tuple vs | .adt _ _ _ _ _ vs | .variants _ _ _ vs _ => Values.ownerZeroKeys vs
  | _ => []

def Values.ownerZeroKeys : List Value → List (LoanId × List LoanId)
  | [] => []
  | v :: vs => v.ownerZeroKeys ++ Values.ownerZeroKeys vs
end

private theorem Values.ownerZeroKeys_flatMap (vs : List Value) :
    Values.ownerZeroKeys vs = vs.flatMap Value.ownerZeroKeys := by
  induction vs with
  | nil => rfl
  | cons v vs ih => simp only [Values.ownerZeroKeys, List.flatMap_cons, ih]

private theorem Values.ownerZeroKeys_congr {vs ws : List Value}
    (hlen : vs.length = ws.length)
    (h : ∀ i (hi : i < vs.length), ws[i].ownerZeroKeys = vs[i].ownerZeroKeys) :
    Values.ownerZeroKeys ws = Values.ownerZeroKeys vs := by
  rw [Values.ownerZeroKeys_flatMap, Values.ownerZeroKeys_flatMap]
  have hm : ws.map Value.ownerZeroKeys = vs.map Value.ownerZeroKeys := by
    apply List.ext_getElem (by simp [hlen])
    intro i hi hi'
    simpa only [List.getElem_map] using h i (by simpa using hi')
  have hflat : ∀ xs : List Value,
      xs.flatMap Value.ownerZeroKeys = (xs.map Value.ownerZeroKeys).flatten := by
    intro xs
    induction xs with
    | nil => rfl
    | cons v vs ih => simp only [List.flatMap_cons, List.map_cons, List.flatten_cons, ih]
  rw [hflat, hflat, hm]

theorem Subtype.ownerZeroKeys {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : BC.LftCtx}
    {Α : BC.LftSet} {Λ : Finset LoanId} {v w : Value}
    (h : Subtype D Δ Γ Α Λ v w) : w.ownerZeroKeys = v.ownerZeroKeys := by
  apply Subtype.rec (t := h)
    (motive_1 := fun _ _ v w _ => w.ownerZeroKeys = v.ownerZeroKeys)
    (motive_2 := fun _ _ _ _ => True)
  case literalValue | symbolicElim | symbolicSubtype | fnPtr =>
    intros; subst_vars; simp only [Value.ownerZeroKeys]
  case ifThenElse =>
    intros; subst_vars; simp only [Value.ownerZeroKeys]; assumption
  case ifThenElse => intros; trivial
  case refl => intros; subst_vars; rfl
  case transRule =>
    intro Α Λ v₀ v₁ v₂ h₀ h₁ ih₀ ih₁
    exact ih₁.trans ih₀
  case mutBorrow =>
    intro Α Λ source target ℓ α₀ α β p₀ p p' c c' hs ht ha hp hc ih
    subst hs; subst ht
    simp only [Value.ownerZeroKeys, hc.zeroLoans, ih]
  case resLoan =>
    intro Α Λ source target c c' res res' vis vis' ℓ α₀ β₀ α α' β β'
      p p' f ts ts' hs ht ha hb hp hc hpre hseq hd hf hty hvis ih ihf
    subst hs; subst ht
    simp only [Value.ownerZeroKeys, hc.zeroLoans, ih]
  case cyclicMutBorrow | cyclicResLoan | resBorrow | cyclicResBorrow
  | mutLoan | cyclicMutLoan | botBotEmpty
  | activatedResLoanRight | activatedResBorrowRight =>
    intros; subst_vars; rfl
  case deadMutBorrow =>
    intro Α Λ source target α β τ_p_0 p p' τ_c_0 c c' v? hs ht ha hp hc
    subst hs; subst ht
    cases v? with
    | none => rfl
    | some w => rfl
  case deadShrBorrow =>
    intro Α Λ source target α β τ₀ τ τ' v? hs ht ha htau
    subst hs; subst ht
    cases v? with
    | none => rfl
    | some w => rfl
  case shrBorrow => intros; subst_vars; rfl
  case virtualMutLoan | fakeMutLoan | fakeMutLoanDeadLeft | shrLoan | shrLoanDeadLeft
  | box | bot | botBotValue | deadMutBorrowValue | deadShrBorrowValue
  | virtualMutLoanRight | fakeMutLoanRight | shrLoanRight
  | mutBorrowDeadRight | shrBorrowDeadRight
  | activatedResLoan | activatedResBorrow | activatedResLoanLeft | activatedResBorrowLeft =>
    intros; subst_vars; assumption
  case tuple | adt | variants | consVariants | variantsCons | variantsAdt =>
    intros; subst_vars
    apply Values.ownerZeroKeys_congr
    · assumption
    · assumption
  case virtualMutLoanDeadLeft =>
    intro Α Λ source target c α₀ α f ts vl hs hd hlen hfirst hlast hsubs htos ih
    subst hs
    have hchain : ∀ i (hi : i ≤ (f :: ts).length),
        (vl[i]'(by omega)).ownerZeroKeys = (vl[0]'(by omega)).ownerZeroKeys := by
      intro i hi'
      induction i with
      | zero => rfl
      | succ i ih' => exact (ih i (by omega)).trans (ih' (by omega))
    have he := hchain (f :: ts).length le_rfl
    simpa only [hfirst, hlast, Value.ownerZeroKeys] using he
  case lit | var | tuple | adt | variants | mutBorrow | deadMutBorrow | shrBorrow | deadShrBorrow
  | mutLoan | cyclicMutLoan | cyclicMutBorrow | virtualMutLoan | fakeMutLoan | shrLoan
  | box | bot | resLoan | resBorrow | activatedResLoan | activatedResBorrow | cyclicResLoan
  | cyclicResBorrow | fnPtr => intros; trivial

private theorem Value.ownerZeroKeys_root {v c : Value} {ℓ : LoanId}
    (h : v.toBorrowCurrent = some (ℓ, c)) : (ℓ, c.zeroLoans) ∈ v.ownerZeroKeys := by
  cases v with
  | ifThenElse => simp [Value.toBorrowCurrent, Value.toMutOrCyclicBorrow] at h
  | mutBorrow | cyclicMutBorrow | resLoan | cyclicResLoan =>
      simp only [Value.toBorrowCurrent, Value.toMutOrCyclicBorrow, Option.some.injEq, Prod.mk.injEq] at h
      obtain ⟨rfl, rfl⟩ := h
      exact List.mem_cons_self
  | lit | var | tuple | mutLoan | deadMutBorrow | virtualMutLoan | fakeMutLoan | shrLoan
  | shrBorrow | deadShrBorrow | box | adt | variants | bot | cyclicMutLoan | resBorrow
      | activatedResLoan
  | activatedResBorrow | cyclicResBorrow | fnPtr => simp [Value.toBorrowCurrent, Value.toMutOrCyclicBorrow] at h

theorem Read.ownerZeroKeys_mem {v w c : Value} {P : PathElems} {ℓ : LoanId}
    (hr : Read v P w) (hc : w.toBorrowCurrent = some (ℓ, c)) :
    (ℓ, c.zeroLoans) ∈ v.ownerZeroKeys := by
  induction hr with
  | base hp hv => subst hv; exact Value.ownerZeroKeys_root hc
  | derefMutBorrow hv hp hi ih | cyclicMutBorrow hv hp hi ih
  | resLoan hv hp hi ih | cyclicResLoan hv hp hi ih =>
      subst hv
      exact List.mem_cons_of_mem _ (ih hc)
  | var hv hp hi ih | derefBox hv hp hi ih
  | virtualMutLoan hv hp hi ih | fakeMutLoan hv hp hi ih
  | shrLoan hv hp hi ih | bot hv hp hi ih | deadMutBorrow hv hp hi ih | deadShrBorrow hv hp hi ih | activatedResLoan hv hp hi ih
  | activatedResBorrow hv hp hi ih | ifThenElse hv hp hi ih =>
      subst hv
      exact ih hc
  | fieldTuple hv hg hp hi ih | fieldAdt hv hg hp hi ih | fieldVariants hv hg hp hi ih =>
      subst hv
      simp only [Value.ownerZeroKeys, Values.ownerZeroKeys_flatMap, List.mem_flatMap]
      exact ⟨_, List.mem_of_getElem? hg, ih hc⟩

theorem Value.ownerZeroKeys_read {v : Value} {ℓ : LoanId} {zs : List LoanId}
    (h : (ℓ, zs) ∈ v.ownerZeroKeys) :
    ∃ P w c, Read v P w ∧ w.toBorrowCurrent = some (ℓ, c) ∧ c.zeroLoans = zs := by
  induction hn : sizeOf v using Nat.strong_induction_on generalizing v with
  | h n ih =>
      cases v with
      | ifThenElse s b inner τ_i_0 τ =>
          obtain ⟨P, w, c, hr, hc, hz⟩ :=
            ih (sizeOf inner) (by simp at hn; omega) (v := inner) h rfl
          exact ⟨.ifThenElse :: P, w, c, .ifThenElse rfl rfl hr, hc, hz⟩
      | mutBorrow id α₀ α p₀ p c =>
          simp only [Value.ownerZeroKeys, List.mem_cons, Prod.mk.injEq] at h
          rcases h with ⟨rfl, rfl⟩ | h
          · exact ⟨[], _, c, .base rfl rfl, rfl, rfl⟩
          · obtain ⟨P, w, d, hr, hc, hz⟩ := ih (sizeOf c) (by simp at hn; omega) h rfl
            exact ⟨.deref :: P, w, d, .derefMutBorrow rfl rfl hr, hc, hz⟩
      | cyclicMutBorrow id Α_c α τ_p_0 p τ_c_0 c v =>
          simp only [Value.ownerZeroKeys, List.mem_cons, Prod.mk.injEq] at h
          rcases h with ⟨rfl, rfl⟩ | h
          · exact ⟨[], _, v, .base rfl rfl, rfl, rfl⟩
          · obtain ⟨P, w, d, hr, hc, hz⟩ := ih (sizeOf v) (by simp at hn; omega) h rfl
            exact ⟨.cycle :: P, w, d, .cyclicMutBorrow rfl rfl hr, hc, hz⟩
      | resLoan res id α₀ α p c vis β₀ β f ts =>
          simp only [Value.ownerZeroKeys, List.mem_cons, Prod.mk.injEq] at h
          rcases h with ⟨rfl, rfl⟩ | h
          · exact ⟨[], _, c, .base rfl rfl, rfl, rfl⟩
          · obtain ⟨P, w, d, hr, hc, hz⟩ := ih (sizeOf c) (by simp at hn; omega) h rfl
            exact ⟨.loan :: P, w, d, .resLoan rfl rfl hr, hc, hz⟩
      | cyclicResLoan vis id Α_c β₀ β f ts c =>
          simp only [Value.ownerZeroKeys, List.mem_cons, Prod.mk.injEq] at h
          rcases h with ⟨rfl, rfl⟩ | h
          · exact ⟨[], _, c, .base rfl rfl, rfl, rfl⟩
          · obtain ⟨P, w, d, hr, hc, hz⟩ := ih (sizeOf c) (by simp at hn; omega) h rfl
            exact ⟨.loan :: P, w, d, .cyclicResLoan rfl rfl hr, hc, hz⟩
      | var x c =>
          obtain ⟨P, w, d, hr, hc, hz⟩ := ih (sizeOf c) (by simp at hn; omega) (v := c) h rfl
          exact ⟨.var :: P, w, d, .var rfl rfl hr, hc, hz⟩
      | box c =>
          obtain ⟨P, w, d, hr, hc, hz⟩ := ih (sizeOf c) (by simp at hn; omega) (v := c) h rfl
          exact ⟨.deref :: P, w, d, .derefBox rfl rfl hr, hc, hz⟩
      | virtualMutLoan α₀ α c f ts =>
          obtain ⟨P, w, d, hr, hc, hz⟩ := ih (sizeOf c) (by simp at hn; omega) (v := c) h rfl
          exact ⟨.loan :: P, w, d, .virtualMutLoan rfl rfl hr, hc, hz⟩
      | fakeMutLoan α c =>
          obtain ⟨P, w, d, hr, hc, hz⟩ := ih (sizeOf c) (by simp at hn; omega) (v := c) h rfl
          exact ⟨.loan :: P, w, d, .fakeMutLoan rfl rfl hr, hc, hz⟩
      | shrLoan vis id α c =>
          obtain ⟨P, w, d, hr, hc, hz⟩ := ih (sizeOf c) (by simp at hn; omega) (v := c) h rfl
          exact ⟨.loan :: P, w, d, .shrLoan rfl rfl hr, hc, hz⟩
      | activatedResLoan α p c β f v =>
          obtain ⟨P, w, d, hr, hc, hz⟩ := ih (sizeOf v) (by simp at hn; omega) (v := v) h rfl
          exact ⟨.loan :: P, w, d, .activatedResLoan rfl rfl hr, hc, hz⟩
      | activatedResBorrow α p β f v =>
          obtain ⟨P, w, d, hr, hc, hz⟩ := ih (sizeOf v) (by simp at hn; omega) (v := v) h rfl
          exact ⟨.loan :: P, w, d, .activatedResBorrow rfl rfl hr, hc, hz⟩
      | deadMutBorrow α τ_p_0 p τ_c_0 c inner =>
          cases inner with
          | none => cases h
          | some v =>
              obtain ⟨P, w, d, hr, hc, hz⟩ := ih (sizeOf v) (by simp at hn; omega) (v := v) h rfl
              exact ⟨.bot :: P, w, d, .deadMutBorrow rfl rfl hr, hc, hz⟩
      | deadShrBorrow α τ₀ p inner =>
          cases inner with
          | none => cases h
          | some v =>
              obtain ⟨P, w, d, hr, hc, hz⟩ := ih (sizeOf v) (by simp at hn; omega) (v := v) h rfl
              exact ⟨.bot :: P, w, d, .deadShrBorrow rfl rfl hr, hc, hz⟩
      | bot inner p =>
          cases inner with
          | none => cases h
          | some v =>
              obtain ⟨P, w, d, hr, hc, hz⟩ := ih (sizeOf v) (by simp at hn; omega) (v := v) h rfl
              exact ⟨.bot :: P, w, d, .bot rfl rfl hr, hc, hz⟩
      | tuple vs =>
          simp only [Value.ownerZeroKeys, Values.ownerZeroKeys_flatMap, List.mem_flatMap] at h
          obtain ⟨c, hc, hm⟩ := h
          obtain ⟨i, hg⟩ := List.getElem?_of_mem hc
          have hsz := List.sizeOf_lt_of_mem hc
          obtain ⟨P, w, d, hr, hd, hz⟩ := ih (sizeOf c) (by simp at hn; omega) hm rfl
          exact ⟨.field i :: P, w, d, .fieldTuple rfl hg rfl hr, hd, hz⟩
      | adt T n cons αs ts vs =>
          simp only [Value.ownerZeroKeys, Values.ownerZeroKeys_flatMap, List.mem_flatMap] at h
          obtain ⟨c, hc, hm⟩ := h
          obtain ⟨i, hg⟩ := List.getElem?_of_mem hc
          have hsz := List.sizeOf_lt_of_mem hc
          obtain ⟨P, w, d, hr, hd, hz⟩ := ih (sizeOf c) (by simp at hn; omega) hm rfl
          exact ⟨.field i :: P, w, d, .fieldAdt rfl hg rfl hr, hd, hz⟩
      | variants T n ts vs V =>
          simp only [Value.ownerZeroKeys, Values.ownerZeroKeys_flatMap, List.mem_flatMap] at h
          obtain ⟨c, hc, hm⟩ := h
          obtain ⟨i, hg⟩ := List.getElem?_of_mem hc
          have hsz := List.sizeOf_lt_of_mem hc
          obtain ⟨P, w, d, hr, hd, hz⟩ := ih (sizeOf c) (by simp at hn; omega) hm rfl
          exact ⟨.field i :: P, w, d, .fieldVariants rfl hg rfl hr, hd, hz⟩
      | lit | mutLoan | cyclicMutLoan | resBorrow | cyclicResBorrow | shrBorrow | fnPtr => cases h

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

/-- Every target current owner comes from a source owner with the same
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
    (hr : EnvRead Ω' π v_b) (hid : v_b.toBorrowCurrent = some (ℓ, v_c)) :
    ∃ π₀ v_b₀ v_c₀, EnvRead Ω π₀ v_b₀ ∧
      v_b₀.toBorrowCurrent = some (ℓ, v_c₀) ∧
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
      | ifThenElse => simp [Value.toBorrowCurrent, Value.toMutOrCyclicBorrow] at hid
      | resLoan | cyclicResLoan =>
          have hm := hinner.ownerZeroKeys_mem hid
          rw [hsub.ownerZeroKeys] at hm
          obtain ⟨Q, w, c, hr₀, hc, hz⟩ := Value.ownerZeroKeys_read hm
          exact ⟨⟨π.pos, Q⟩, w, c, .base hlook₀ hr₀, hc, hz⟩
      | resBorrow | activatedResLoan | activatedResBorrow | cyclicResBorrow => cases hid
      | mutBorrow id α₀ α τ_p_0 τ_p inner =>
          simp only [Value.toBorrowCurrent, Value.toMutOrCyclicBorrow, Option.some.injEq, Prod.mk.injEq] at hid
          rcases hid with ⟨rfl, rfl⟩
          obtain ⟨Q₀, β₀, β, σ_p, w_c, hread₀, htrace₀⟩ :=
            hsub.mutBorrowOrigin hinner
          obtain ⟨Q', γ, τ'_p, w'_c, hread', htrace', hge, hpromise, hsteps⟩ :=
            (hsub.mutBorrowTargets hD hroot).read hread₀
          have hanchor : EnvRead Ω' π (.mutBorrow id α₀ α τ_p_0 τ_p inner) :=
            .base hlook hinner
          have htargetRead : EnvRead Ω' ⟨π.pos, Q'⟩
              (.mutBorrow id β₀ γ τ_p_0 τ'_p w'_c) := .base hlook hread'
          have hpath := hwf'.borrowUnique hanchor htargetRead rfl rfl
          rw [hpath] at htargetRead
          have hvalue := EnvRead.det htargetRead hanchor
          have hcur := (Value.mutBorrow.inj hvalue).2.2.2.2.2
          rw [hcur] at hsteps
          exact ⟨⟨π.pos, Q₀⟩, _, w_c, .base hlook₀ hread₀, rfl, hsteps.zeroLoans.symm⟩
      | cyclicMutBorrow id Α_c α τ_p_0 τ_p τ_c_0 τ_c inner =>
          simp only [Value.toBorrowCurrent, Value.toMutOrCyclicBorrow, Option.some.injEq, Prod.mk.injEq] at hid
          rcases hid with ⟨rfl, rfl⟩
          obtain ⟨Q₀, β, σ_p_0, σ_p, σ_c_0, σ_c, hread₀, htrace⟩ :=
            hsub.cyclicLinks.borrowOrigin hinner
          exact ⟨⟨π.pos, Q₀⟩, _, inner, .base hlook₀ hread₀, rfl, rfl⟩
      | lit l
      | var name v
      | tuple vs
      | box v
      | deadMutBorrow α τ_p τ_c v
      | mutLoan vis id α₀ α τ_f τs
      | cyclicMutLoan vis id Α_c α τ_f τs
      | virtualMutLoan α₀ α v τ_f τs
      | fakeMutLoan α v
      | shrLoan vis id α v
      | shrBorrow id α₀ τ₀ α τ
      | deadShrBorrow α τ v
      | adt T n cons αs τs vs
      | variants T n τs vs V
      | bot v τ | fnPtr f τs τ_fn => cases hid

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
