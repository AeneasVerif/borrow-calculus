/-
  BorrowCheck.LLBCA.Proofs.Sim.Refinement.Cyclic.Snapshot.CyclicSnapshotValid —
  lifetime validity of realized values and cyclic snapshots (moved out of
  `CyclicSnapshotChecks` so that `CyclicSnapshotLocal` can use it).
-/
module

public import BorrowCheck.LLBCA.Proofs.Sim.Refinement.Cyclic.Snapshot.CyclicSnapshot
public import BorrowCheck.LLBCA.Proofs.Typing.ForgettableToBC
public import BorrowCheck.LLBCA.Proofs.Sim.Refinement.Constructors.ConstructorViewFrozen
public import BorrowCheck.LLBCA.Proofs.Sim.Environment.EnlargePreserve
public import BorrowCheck.LLBCA.Proofs.Sim.Paths.BCUnfold

@[expose] public section

namespace BorrowCheck.LLBCA

private theorem Values.AllValidLifetimes.of_forall_getElem {Γ : BC.LftCtx} {vs : List Value}
    (h : ∀ i (hi : i < vs.length), vs[i].AllValidLifetimes Γ) :
    Values.AllValidLifetimes Γ vs := by
  induction vs with
  | nil => trivial
  | cons v vs ih =>
      exact ⟨h 0 (by simp), ih (fun i hi => h (i + 1) (by simpa using hi))⟩

private theorem SuffixStep.allValid {D : BC.DeclCtx} {Γ Γ' : BC.LftCtx}
    {b : BC.Ty} {τs τs' : List BC.Ty} (hs : SuffixStep D Γ b τs τs')
    (hb : b.ValidLifetimes Γ') (hτs : ∀ τ ∈ τs, τ.ValidLifetimes Γ') :
    ∀ τ ∈ τs', τ.ValidLifetimes Γ' := by
  intro τ hτ
  rcases hs with rfl | ⟨e, rfl, F, he⟩
  · exact hτs τ hτ
  · rcases List.mem_append.mp hτ with hτ | hτ
    · exact hτs τ hτ
    · rw [List.mem_singleton.mp hτ]
      exact he.allValidLifetimes Γ' (BC.Ty.ValidLifetimes.latestFuture hb hτs)

/-- Realization keeps every lifetime valid: it only appends erased views and replaces
    annotations by erasures. -/
theorem Value.Realized.allValid {D : BC.DeclCtx} {Γ Γ' : BC.LftCtx}
    {s d : Value} (h : Value.Realized D Γ s d) (hs : s.AllValidLifetimes Γ') : d.AllValidLifetimes Γ' := by
  induction h with
  | refl he =>
      subst he
      exact hs
  | tuple hv hw hlen _ ih =>
      subst hv hw
      exact Values.AllValidLifetimes.of_forall_getElem fun i hi =>
        ih i (by omega) (Values.AllValidLifetimes.get hs i (by omega))
  | @adt v w T n cons αs τs vs ws _ _ _ hv hw hlen _ ih =>
      subst hv hw
      have hf : ∀ (hvs : Values.AllValidLifetimes Γ' vs), Values.AllValidLifetimes Γ' ws :=
        fun hvs => Values.AllValidLifetimes.of_forall_getElem fun i hi =>
          ih i (by omega) (Values.AllValidLifetimes.get hvs i (by omega))
      cases αs with
      | none => exact ⟨hs.1, hf hs.2⟩
      | some αs => exact ⟨hs.1, hs.2.1, hs.2.2.1, hs.2.2.2.1, hf hs.2.2.2.2⟩
  | box hv hw _ ih =>
      subst hv hw
      exact ih hs
  | fakeMutLoan hv hw _ ih | shrLoan hv hw _ _ ih =>
      subst hv hw
      exact ⟨hs.1, ih hs.2⟩
  | mutBorrow hv hw _ ih =>
      subst hv hw
      exact ⟨hs.1, hs.2.1, hs.2.2.1, hs.2.2.2.1, ih hs.2.2.2.2⟩
  | ifThenElse hv hw _ hτ ih =>
      subst hv hw
      obtain ⟨F, he⟩ := hτ
      exact ⟨ih hs.1, hs.2.1, he.allValidLifetimes Γ' hs.2.2⟩
  | mutLoan hv hw hstep =>
      subst hv hw
      exact ⟨hs.1, hs.2.1, hs.2.2.1, hstep.allValid hs.2.2.1 hs.2.2.2⟩
  | virtualMutLoan hv hw hstep =>
      subst hv hw
      exact ⟨hs.1, hs.2.1, hs.2.2.1, hs.2.2.2.1, hstep.allValid hs.2.2.2.1 hs.2.2.2.2⟩
  | cyclicMutLoan hv hw hstep =>
      subst hv hw
      exact ⟨hs.1, hs.2.1, hs.2.2.1, hstep.allValid hs.2.2.1 hs.2.2.2⟩
  | resLoan hv hw _ hstep ih =>
      subst hv hw
      exact ⟨hs.1, hs.2.1, hs.2.2.1, hs.2.2.2.1, ih hs.2.2.2.2.1, hs.2.2.2.2.2.1,
        hs.2.2.2.2.2.2.1, hstep.allValid hs.2.2.2.2.2.2.1 hs.2.2.2.2.2.2.2⟩
  | cyclicResLoan hv hw hstep =>
      subst hv hw
      exact ⟨hs.1, hs.2.1, hs.2.2.1, hs.2.2.2.1, hs.2.2.2.2.1,
        hstep.allValid hs.2.2.2.2.1 hs.2.2.2.2.2⟩
  | resBorrow hv hw hstep =>
      subst hv hw
      exact ⟨hs.1, hs.2.1, hs.2.2.1, hs.2.2.2.1, hs.2.2.2.2.1, hs.2.2.2.2.2.1,
        hs.2.2.2.2.2.2.1, hstep.allValid hs.2.2.2.2.1 hs.2.2.2.2.2.2.2⟩
  | cyclicResBorrow hv hw hstep =>
      subst hv hw
      exact ⟨hs.1, hs.2.1, hs.2.2.1, hs.2.2.2.1, hs.2.2.2.2.1, hs.2.2.2.2.2.1,
        hstep.allValid hs.2.2.2.2.2.1 hs.2.2.2.2.2.2⟩
  | activatedResLoan hv hw hf =>
      subst hv hw
      obtain ⟨F, he⟩ := hf
      exact ⟨hs.1, hs.2.1, hs.2.2.1, hs.2.2.2.1, hs.2.2.2.2.1,
        he.allValidLifetimes Γ' hs.2.2.2.2.2⟩
  | activatedResBorrow hv hw hp =>
      subst hv hw
      obtain ⟨F, he⟩ := hp
      exact ⟨hs.1, hs.2.1, hs.2.2.1, he.allValidLifetimes Γ' hs.2.2.2.1, hs.2.2.2.2⟩
  | variants hv hw hlen _ _ hann ih =>
      subst hv hw
      obtain ⟨F, he⟩ := hann
      exact ⟨Values.AllValidLifetimes.of_forall_getElem fun i hi =>
        ih i (by omega) (Values.AllValidLifetimes.get hs.1 i (by omega)),
        he.allValidLifetimes Γ' hs.2⟩

/-- Realization commutes with the erasure of the cyclic sets. -/
theorem Value.Realized.eraseCyclicSets {D : BC.DeclCtx} {Γ : BC.LftCtx} {s d : Value}
    (h : Value.Realized D Γ s d) : Value.Realized D Γ s.eraseCyclicSets d.eraseCyclicSets := by
  have hlen : ∀ vs : List Value, (Values.eraseCyclicSets vs).length = vs.length := by
    intro vs
    induction vs with
    | nil => rfl
    | cons v vs ih => simp only [Values.eraseCyclicSets, List.length_cons, ih]
  have hget : ∀ (vs : List Value) i (hi : i < vs.length),
      (Values.eraseCyclicSets vs)[i]'(by rw [hlen]; exact hi) = vs[i].eraseCyclicSets := by
    intro vs
    induction vs with
    | nil => intro i hi; cases hi
    | cons v vs ih =>
        intro i hi
        cases i with
        | zero => simp only [Values.eraseCyclicSets, List.getElem_cons_zero]
        | succ i =>
            simp only [Values.eraseCyclicSets, List.getElem_cons_succ]
            exact ih i (by simpa using hi)
  induction h with
  | refl he =>
      subst he
      exact .refl rfl
  | tuple hv hw hl _ ih =>
      subst hv hw
      refine .tuple rfl rfl (by rw [hlen, hlen, hl]) fun i hi => ?_
      rw [hget, hget]
      exact ih i (by rw [hlen] at hi; exact hi)
  | adt hv hw hl _ ih =>
      subst hv hw
      refine .adt rfl rfl (by rw [hlen, hlen, hl]) fun i hi => ?_
      rw [hget, hget]
      exact ih i (by rw [hlen] at hi; exact hi)
  | variants hv hw hl _ hnV hann ih =>
      subst hv hw
      refine .variants rfl rfl (by rw [hlen, hlen, hl]) (fun i hi => ?_) hnV hann
      rw [hget, hget]
      exact ih i (by rw [hlen] at hi; exact hi)
  | box hv hw _ ih =>
      subst hv hw
      exact .box rfl rfl ih
  | fakeMutLoan hv hw _ ih =>
      subst hv hw
      exact .fakeMutLoan rfl
        rfl ih
  | mutBorrow hv hw _ ih =>
      subst hv hw
      exact .mutBorrow rfl
        rfl ih
  | shrLoan hv hw hvis _ ih =>
      subst hv hw
      exact .shrLoan rfl
        rfl hvis ih
  | ifThenElse hv hw _ hτ ih =>
      subst hv hw
      exact .ifThenElse rfl
        rfl ih hτ
  | mutLoan hv hw hs =>
      subst hv hw
      exact .mutLoan rfl
        rfl hs
  | virtualMutLoan hv hw hs =>
      subst hv hw
      exact .virtualMutLoan rfl
        rfl hs
  | cyclicMutLoan hv hw hs =>
      subst hv hw
      exact .cyclicMutLoan rfl
        rfl hs
  | resLoan hv hw _ hs ih =>
      subst hv hw
      exact .resLoan rfl
        rfl ih hs
  | cyclicResLoan hv hw hs =>
      subst hv hw
      exact .cyclicResLoan rfl
        rfl hs
  | resBorrow hv hw hs =>
      subst hv hw
      exact .resBorrow rfl
        rfl hs
  | cyclicResBorrow hv hw hs =>
      subst hv hw
      exact .cyclicResBorrow rfl
        rfl hs
  | activatedResLoan hv hw hf =>
      subst hv hw
      exact .activatedResLoan rfl
        rfl hf
  | activatedResBorrow hv hw hp =>
      subst hv hw
      exact .activatedResBorrow rfl
        rfl hp

/-- Realization keeps the lifetimes of the BC image valid. -/
theorem Value.Realized.toBC_allValid {D : BC.DeclCtx}
    {Γ Γ' : BC.LftCtx} {s d : Value} (h : Value.Realized D Γ s d) (hs : s.toBC.ValidLifetimes Γ') :
    d.toBC.ValidLifetimes Γ' := by
  have hlatest : ∀ {b : BC.Ty} {τs τs' : List BC.Ty}, SuffixStep D Γ b τs τs' →
      (latestFuture b τs).ValidLifetimes Γ' → (latestFuture b τs').ValidLifetimes Γ' := by
    intro b τs τs' hst hl
    rcases hst with rfl | ⟨e, rfl, F, he⟩
    · exact hl
    · rw [latestFuture_append_one]
      exact he.allValidLifetimes Γ' hl
  induction h with
  | refl he =>
      subst he
      exact hs
  | tuple hv hw hlen _ ih =>
      subst hv hw
      simp only [Value.toBC, BC.Ty.ValidLifetimes_tuple,
          ← BC.Tys.allValidLifetimes_iff] at hs ⊢
      refine BC.Tys.allValidLifetimes_of_getElem (by simp [hlen]) (fun i hi hx => ?_) hs
      simpa only [List.getElem_map] using ih i (by simpa using hi)
        (by simpa only [List.getElem_map] using hx)
  | @adt v w T n cons αs τs vs ws _ _ _ hv hw hlen _ ih =>
      subst hv hw
      cases cons with
      | true =>
          simp only [Value.toBC, BC.Ty.ValidLifetimes_cons,
              ← BC.Tys.allValidLifetimes_iff] at hs ⊢
          refine BC.Tys.allValidLifetimes_of_getElem (by simp [hlen]) (fun i hi hx => ?_) hs
          simpa only [List.getElem_map] using ih i (by simpa using hi)
            (by simpa only [List.getElem_map] using hx)
      | false =>
          cases αs with
          | none => simpa only [Value.toBC] using hs
          | some αs => obtain ⟨αs, θ₀⟩ := αs; simpa only [Value.toBC] using hs
  | @variants v w T n τs vs ws V V' hv hw hlen _ hnV hann ih =>
      subst hv hw
      obtain ⟨F, he⟩ := hann
      obtain ⟨W, hW, hlenW, -, -, -⟩ := he.inv_variants
      obtain ⟨-, -, rfl⟩ := BC.Ty.variants.inj hW
      simp only [Value.toBC, BC.Ty.ValidLifetimes_variants] at hs ⊢
      have hV : BC.Ty.ValidLifetimes Γ' (.variants T τs V) := by
        rw [BC.Ty.ValidLifetimes_variants]
        intro υs hυs
        obtain ⟨m, hm⟩ := BC.Variants.exists_lookup_of_mem hυs
        have hmn : m ≠ n := by
          rintro rfl
          rw [hnV] at hm
          cases hm
        exact hs υs (BC.Variants.lookup_mem (by rw [BC.Variants.lookup_set_ne hmn]; exact hm))
      have hV' := BC.Ty.ValidLifetimes_variants.mp (he.allValidLifetimes Γ' hV)
      intro υs hυs υ hυ
      obtain ⟨m, hm⟩ := BC.Variants.exists_lookup_of_mem hυs
      by_cases hmn : m = n
      · subst hmn
        have hlt : m < V'.length := by simpa using BC.Variants.lt_length_of_lookup hm
        rw [BC.Variants.lookup_set_self (by simpa using hlt)] at hm
        cases hm
        obtain ⟨x, hx, rfl⟩ := List.mem_map.mp hυ
        obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hx
        have hi' : i < vs.length := by omega
        have hvs := hs (vs.map Value.toBC) (BC.Variants.lookup_mem
          (BC.Variants.lookup_set_self (by simpa [hlenW] using hlt)))
        exact ih i hi' (hvs _ (List.mem_map_of_mem (List.getElem_mem hi')))
      · rw [BC.Variants.lookup_set_ne hmn] at hm
        exact hV' υs (BC.Variants.lookup_mem hm) υ hυ
  | box hv hw _ ih =>
      subst hv hw
      simp only [Value.toBC, BC.Ty.ValidLifetimes_box] at hs ⊢
      exact ih hs
  | fakeMutLoan hv hw _ ih =>
      subst hv hw
      simp only [Value.toBC, BC.Ty.ValidLifetimes_mutLoan,
          BC.LftVar.monadLift_eq_ofOpt] at hs ⊢
      exact ⟨hs.1, ih hs.2⟩
  | mutBorrow hv hw _ ih =>
      subst hv hw
      simp only [Value.toBC, BC.Ty.ValidLifetimes_mutBorrow,
          BC.LftVar.monadLift_eq_ofOpt] at hs ⊢
      exact ⟨hs.1, hs.2.1, ih hs.2.2⟩
  | @shrLoan v w c c' vis vis' ℓ α hv hw hvis _ ih =>
      subst hv hw
      rcases hvis with rfl | rfl
      · cases vis' with
        | false =>
            simp only [Value.toBC] at hs ⊢
            exact ih hs
        | true =>
            simp only [Value.toBC, BC.Ty.ValidLifetimes_shrLoan,
                BC.LftVar.monadLift_eq_ofOpt] at hs ⊢
            exact ⟨hs.1, ih hs.2⟩
      · cases vis with
        | false =>
            simp only [Value.toBC] at hs ⊢
            exact ih hs
        | true =>
            simp only [Value.toBC, BC.Ty.ValidLifetimes_shrLoan,
                BC.LftVar.monadLift_eq_ofOpt] at hs ⊢
            exact ih hs.2
  | @ifThenElse v w c c' s b τ_i_0 τ τ' hv hw _ hτ ih =>
      subst hv hw
      obtain ⟨F, he⟩ := hτ
      cases b with
      | false =>
          simp only [Value.toBC, Bool.false_eq_true, ↓reduceIte,
              BC.Ty.ValidLifetimes_ifThenElse] at hs ⊢
          exact ⟨he.allValidLifetimes Γ' hs.1, ih hs.2⟩
      | true =>
          simp only [Value.toBC, ↓reduceIte, BC.Ty.ValidLifetimes_ifThenElse] at hs ⊢
          exact ⟨ih hs.1, he.allValidLifetimes Γ' hs.2⟩
  | @mutLoan v w vis ℓ α₀ α τ_f τs τs' hv hw hst =>
      subst hv hw
      cases vis with
      | false =>
          simp only [Value.toBC] at hs ⊢
          exact hlatest hst hs
      | true =>
          simp only [Value.toBC, BC.Ty.ValidLifetimes_mutLoan] at hs ⊢
          exact ⟨hs.1, hlatest hst hs.2⟩
  | virtualMutLoan hv hw hst =>
      subst hv hw
      simp only [Value.toBC, BC.Ty.ValidLifetimes_mutLoan] at hs ⊢
      exact ⟨hs.1, hlatest hst hs.2⟩
  | @cyclicMutLoan v w vis ℓ Α_c α τ_f τs τs' hv hw hst =>
      subst hv hw
      cases vis with
      | false =>
          simp only [Value.toBC] at hs ⊢
          exact hlatest hst hs
      | true =>
          simp only [Value.toBC, BC.Ty.ValidLifetimes_mutLoan,
              BC.LftVar.monadLift_eq_ofOpt] at hs ⊢
          exact ⟨hs.1, hlatest hst hs.2⟩
  | @resLoan v w c c' res vis ℓ α₀ β₀ α β p f ts ts' hv hw _ hst ih =>
      subst hv hw
      cases res with
      | false =>
          cases vis with
          | false =>
              simp only [Value.toBC] at hs ⊢
              exact hlatest hst hs
          | true =>
              simp only [Value.toBC, BC.Ty.ValidLifetimes_mutLoan,
                  BC.LftVar.monadLift_eq_ofOpt] at hs ⊢
              exact ⟨hs.1, hlatest hst hs.2⟩
      | true =>
          simp only [Value.toBC, BC.Ty.ValidLifetimes_resLoan,
              BC.LftVar.monadLift_eq_ofOpt] at hs ⊢
          exact ⟨hs.1, hs.2.1, hs.2.2.1, ih hs.2.2.2.1, hlatest hst hs.2.2.2.2⟩
  | @cyclicResLoan v w c vis ℓ Α_c β₀ β f ts ts' hv hw hst =>
      subst hv hw
      cases vis with
      | false =>
          simp only [Value.toBC] at hs ⊢
          exact hlatest hst hs
      | true =>
          simp only [Value.toBC, BC.Ty.ValidLifetimes_mutLoan] at hs ⊢
          exact ⟨hs.1, hlatest hst hs.2⟩
  | @resBorrow v w res ℓ α₀ α β₀ β p f₀ f ts ts' hv hw hst =>
      subst hv hw
      cases res with
      | false =>
          simp only [Value.toBC, BC.Ty.ValidLifetimes_mutBorrow,
              BC.LftVar.monadLift_eq_ofOpt] at hs ⊢
          exact ⟨hs.1, hs.2.1, hlatest hst hs.2.2⟩
      | true =>
          simp only [Value.toBC, BC.Ty.ValidLifetimes_resBorrow,
              BC.LftVar.monadLift_eq_ofOpt] at hs ⊢
          exact ⟨hs.1, hs.2.1, hlatest hst hs.2.2.1, hs.2.2.2⟩
  | cyclicResBorrow hv hw hst =>
      subst hv hw
      simp only [Value.toBC, BC.Ty.ValidLifetimes_mutBorrow,
          BC.LftVar.monadLift_eq_ofOpt] at hs ⊢
      exact ⟨hs.1, hs.2.1, hlatest hst hs.2.2⟩
  | activatedResLoan hv hw hf =>
      subst hv hw
      obtain ⟨F, he⟩ := hf
      simp only [Value.toBC, BC.Ty.ValidLifetimes_resLoan,
          BC.LftVar.monadLift_eq_ofOpt] at hs ⊢
      exact ⟨hs.1, hs.2.1, hs.2.2.1, hs.2.2.2.1, he.allValidLifetimes Γ' hs.2.2.2.2⟩
  | activatedResBorrow hv hw hp =>
      subst hv hw
      obtain ⟨F, he⟩ := hp
      simp only [Value.toBC, BC.Ty.ValidLifetimes_resBorrow,
          BC.LftVar.monadLift_eq_ofOpt] at hs ⊢
      exact ⟨hs.1, hs.2.1, he.allValidLifetimes Γ' hs.2.2.1, hs.2.2.2⟩

/-- Realization keeps every lifetime of the erased view valid: a shared loan it hides
    loses its lifetime in the erasure. -/
theorem Value.Realized.allValid_eraseHidden {D : BC.DeclCtx}
    {Γ Γ' : BC.LftCtx} {s d : Value} (h : Value.Realized D Γ s d)
    (hs : s.eraseHiddenLoanLifetimes.AllValidLifetimes Γ') :
    d.eraseHiddenLoanLifetimes.AllValidLifetimes Γ' := by
  have hlist : ∀ {vs ws : List Value} (hlen : vs.length = ws.length),
      (∀ i (hi : i < vs.length),
        vs[i].eraseHiddenLoanLifetimes.AllValidLifetimes Γ' →
          (ws[i]'(hlen ▸ hi)).eraseHiddenLoanLifetimes.AllValidLifetimes Γ') →
      Values.AllValidLifetimes Γ' (Values.eraseHiddenLoanLifetimes vs) →
      Values.AllValidLifetimes Γ' (Values.eraseHiddenLoanLifetimes ws) := by
    intro vs ws hlen ih hvs
    rw [Values.eraseHiddenLoanLifetimes_eq_map] at hvs ⊢
    refine Values.AllValidLifetimes.of_forall_getElem fun i hi => ?_
    have hi₀ : i < vs.length := by simpa [hlen] using hi
    have hx := Values.AllValidLifetimes.get hvs i (by simpa using hi₀)
    rw [List.getElem_map] at hx ⊢
    exact ih i hi₀ hx
  induction h with
  | refl he =>
      subst he
      exact hs
  | tuple hv hw hlen _ ih =>
      subst hv hw
      simp only [Value.eraseHiddenLoanLifetimes, Value.AllValidLifetimes] at hs ⊢
      exact hlist hlen ih hs
  | @adt v w T n cons αs τs vs ws _ _ _ hv hw hlen _ ih =>
      subst hv hw
      cases αs with
      | none =>
          simp only [Value.eraseHiddenLoanLifetimes, Value.AllValidLifetimes] at hs ⊢
          exact ⟨hs.1, hlist hlen ih hs.2⟩
      | some αs =>
          simp only [Value.eraseHiddenLoanLifetimes, Value.AllValidLifetimes] at hs ⊢
          exact ⟨hs.1, hs.2.1, hs.2.2.1, hs.2.2.2.1, hlist hlen ih hs.2.2.2.2⟩
  | variants hv hw hlen _ _ hann ih =>
      subst hv hw
      obtain ⟨F, he⟩ := hann
      simp only [Value.eraseHiddenLoanLifetimes, Value.AllValidLifetimes] at hs ⊢
      exact ⟨hlist hlen ih hs.1, he.allValidLifetimes Γ' hs.2⟩
  | box hv hw _ ih =>
      subst hv hw
      simp only [Value.eraseHiddenLoanLifetimes, Value.AllValidLifetimes] at hs ⊢
      exact ih hs
  | fakeMutLoan hv hw _ ih =>
      subst hv hw
      simp only [Value.eraseHiddenLoanLifetimes, Value.AllValidLifetimes] at hs ⊢
      exact ⟨hs.1, ih hs.2⟩
  | @shrLoan v w c c' vis vis' ℓ α hv hw hvis _ ih =>
      subst hv hw
      rcases hvis with rfl | rfl
      · simp only [Value.eraseHiddenLoanLifetimes, Value.AllValidLifetimes] at hs ⊢
        exact ⟨hs.1, ih hs.2⟩
      · simp only [Value.eraseHiddenLoanLifetimes, Value.AllValidLifetimes, Bool.false_eq_true,
          ↓reduceIte] at hs ⊢
        exact ⟨(Or.inl rfl), ih hs.2⟩
  | mutBorrow hv hw _ ih =>
      subst hv hw
      simp only [Value.eraseHiddenLoanLifetimes, Value.AllValidLifetimes] at hs ⊢
      exact ⟨hs.1, hs.2.1, hs.2.2.1, hs.2.2.2.1, ih hs.2.2.2.2⟩
  | ifThenElse hv hw _ hτ ih =>
      subst hv hw
      obtain ⟨F, he⟩ := hτ
      simp only [Value.eraseHiddenLoanLifetimes, Value.AllValidLifetimes] at hs ⊢
      exact ⟨ih hs.1, hs.2.1, he.allValidLifetimes Γ' hs.2.2⟩
  | mutLoan hv hw hstep =>
      subst hv hw
      simp only [Value.eraseHiddenLoanLifetimes, Value.AllValidLifetimes] at hs ⊢
      exact ⟨hs.1, hs.2.1, hs.2.2.1, hstep.allValid hs.2.2.1 hs.2.2.2⟩
  | virtualMutLoan hv hw hstep =>
      subst hv hw
      simp only [Value.eraseHiddenLoanLifetimes, Value.AllValidLifetimes] at hs ⊢
      exact ⟨hs.1, hs.2.1, hs.2.2.1, hs.2.2.2.1, hstep.allValid hs.2.2.2.1 hs.2.2.2.2⟩
  | cyclicMutLoan hv hw hstep =>
      subst hv hw
      simp only [Value.eraseHiddenLoanLifetimes, Value.AllValidLifetimes] at hs ⊢
      exact ⟨hs.1, hs.2.1, hs.2.2.1, hstep.allValid hs.2.2.1 hs.2.2.2⟩
  | resLoan hv hw _ hstep ih =>
      subst hv hw
      simp only [Value.eraseHiddenLoanLifetimes, Value.AllValidLifetimes] at hs ⊢
      exact ⟨hs.1, hs.2.1, hs.2.2.1, hs.2.2.2.1, ih hs.2.2.2.2.1, hs.2.2.2.2.2.1,
        hs.2.2.2.2.2.2.1, hstep.allValid hs.2.2.2.2.2.2.1 hs.2.2.2.2.2.2.2⟩
  | cyclicResLoan hv hw hstep =>
      subst hv hw
      simp only [Value.eraseHiddenLoanLifetimes, Value.AllValidLifetimes] at hs ⊢
      exact ⟨hs.1, hs.2.1, hs.2.2.1, hs.2.2.2.1, hs.2.2.2.2.1,
        hstep.allValid hs.2.2.2.2.1 hs.2.2.2.2.2⟩
  | resBorrow hv hw hstep =>
      subst hv hw
      simp only [Value.eraseHiddenLoanLifetimes, Value.AllValidLifetimes] at hs ⊢
      exact ⟨hs.1, hs.2.1, hs.2.2.1, hs.2.2.2.1, hs.2.2.2.2.1, hs.2.2.2.2.2.1,
        hs.2.2.2.2.2.2.1, hstep.allValid hs.2.2.2.2.1 hs.2.2.2.2.2.2.2⟩
  | cyclicResBorrow hv hw hstep =>
      subst hv hw
      simp only [Value.eraseHiddenLoanLifetimes, Value.AllValidLifetimes] at hs ⊢
      exact ⟨hs.1, hs.2.1, hs.2.2.1, hs.2.2.2.1, hs.2.2.2.2.1, hs.2.2.2.2.2.1,
        hstep.allValid hs.2.2.2.2.2.1 hs.2.2.2.2.2.2⟩
  | activatedResLoan hv hw hf =>
      subst hv hw
      obtain ⟨F, he⟩ := hf
      simp only [Value.eraseHiddenLoanLifetimes, Value.AllValidLifetimes] at hs ⊢
      exact ⟨hs.1, hs.2.1, hs.2.2.1, hs.2.2.2.1, hs.2.2.2.2.1,
        he.allValidLifetimes Γ' hs.2.2.2.2.2⟩
  | activatedResBorrow hv hw hp =>
      subst hv hw
      obtain ⟨F, he⟩ := hp
      simp only [Value.eraseHiddenLoanLifetimes, Value.AllValidLifetimes] at hs ⊢
      exact ⟨hs.1, hs.2.1, hs.2.2.1, he.allValidLifetimes Γ' hs.2.2.2.1, hs.2.2.2.2⟩

theorem Values.eraseCyclicSets_length (vs : List Value) :
    (Values.eraseCyclicSets vs).length = vs.length := by
  induction vs with
  | nil => rfl
  | cons v vs ih => simp only [Values.eraseCyclicSets, List.length_cons, ih]

theorem Values.eraseCyclicSets_getElem (vs : List Value) (i : Nat) (hi : i < vs.length) :
    (Values.eraseCyclicSets vs)[i]'(by rw [Values.eraseCyclicSets_length]; exact hi) =
      vs[i].eraseCyclicSets := by
  induction vs generalizing i with
  | nil => cases hi
  | cons v vs ih =>
      cases i with
      | zero => simp only [Values.eraseCyclicSets, List.getElem_cons_zero]
      | succ i =>
          simp only [Values.eraseCyclicSets, List.getElem_cons_succ]
          exact ih i (by simpa using hi)

/-- Realized fields keep their lifetimes valid. -/
theorem SnapTable.realizeFields_allValid (bases : SnapTable)
    {Γ : BC.LftCtx} {hidden : Bool} {A : BC.LftSet} {T : String} {n : Nat} {cons : Bool}
    {αs : Option AdtHeader} {τs : List BC.Ty} {ss : List Value}
    (h : Values.AllValidLifetimes Γ ss) :
    Values.AllValidLifetimes Γ (bases.realizeFields hidden A T n cons αs τs ss) := by
  refine Values.AllValidLifetimes.of_forall_getElem fun i hi => ?_
  have hi₀ : i < ss.length := by simpa only [SnapTable.realizeFields_length] using hi
  rw [SnapTable.realizeFields_getElem]
  exact (bases.realizeAt_realized hidden A T n cons αs τs i _).allValid
    (Values.AllValidLifetimes.get h i hi₀)

/-- Realized fields keep their lifetimes valid, cyclic sets erased. -/
theorem SnapTable.realizeFields_allValid_ecs (bases : SnapTable) {Γ : BC.LftCtx}
    {hidden : Bool} {A : BC.LftSet} {T : String} {n : Nat} {cons : Bool}
    {αs : Option AdtHeader} {τs : List BC.Ty} {ss : List Value}
    (h : Values.AllValidLifetimes Γ (Values.eraseCyclicSets ss)) :
    Values.AllValidLifetimes Γ
      (Values.eraseCyclicSets (bases.realizeFields hidden A T n cons αs τs ss)) := by
  refine Values.AllValidLifetimes.of_forall_getElem fun i hi => ?_
  have hi₀ : i < ss.length := by
    simpa only [Values.eraseCyclicSets_length, SnapTable.realizeFields_length] using hi
  rw [Values.eraseCyclicSets_getElem _ i (by simpa only [SnapTable.realizeFields_length]
    using hi₀), SnapTable.realizeFields_getElem]
  have hx := Values.AllValidLifetimes.get h i (by rw [Values.eraseCyclicSets_length]; exact hi₀)
  rw [Values.eraseCyclicSets_getElem _ _ hi₀] at hx
  exact (bases.realizeAt_realized hidden A T n cons αs τs i _).eraseCyclicSets.allValid hx

/-- Lifetime validity of the table entries a snapshot of `v` materializes: the
    cyclic-loan bases and rollback views, and the reserved-borrow views. -/
structure Value.SnapshotLives (Γ : BC.LftCtx) (bases : SnapTable) (v : Value) : Prop where
  cml : ∀ P vis ℓ Α_c α τ_f τs, Read v P (.cyclicMutLoan vis ℓ Α_c α τ_f τs) →
    (bases ℓ).ValidLifetimes Γ ∧ (bases.lview ℓ).ValidLifetimes Γ
  rb : ∀ {P : PathElems} {res : Bool} {ℓ : LoanId} {α₀ α : Lifetime} {p : BC.Ty}
    {ts : List BC.Ty} {β₀ : Lifetime} {β : Option Lifetime} {f₀ f : BC.Ty},
    Read v P (.resBorrow res ℓ α₀ α p ts β₀ β f₀ f) → (bases.bview ℓ).ValidLifetimes Γ
  crb : ∀ {P : PathElems} {ℓ : LoanId} {Α_c : BC.LftSet} {β₀ : Lifetime}
    {β : Option Lifetime} {f₀ f p : BC.Ty} {ts : List BC.Ty},
    Read v P (.cyclicResBorrow ℓ Α_c β₀ β f₀ f p ts) → (bases.bview ℓ).ValidLifetimes Γ
  erase : ∀ F x y, x.ValidLifetimes Γ → (bases.erase F x y).ValidLifetimes Γ
  /-- The declarations of the realizations are well formed. -/
  declsWf : bases.decls.WellFormed

theorem Value.SnapshotLives.subread
    {Γ : BC.LftCtx} {bases : SnapTable} {v c : Value} {P : PathElems}
    (h : v.SnapshotLives Γ bases) (hr : Read v P c) :
    c.SnapshotLives Γ bases where
  cml _ _ _ _ _ _ _ hc := h.cml _ _ _ _ _ _ _ (hr.append hc)
  rb hc := h.rb (hr.append hc)
  crb hc := h.crb (hr.append hc)
  erase := h.erase
  declsWf := h.declsWf

private theorem replicate_allValid {Γ : BC.LftCtx} {σ : BC.Ty} {n : Nat}
    (h : σ.ValidLifetimes Γ) : ∀ τ ∈ List.replicate n σ, τ.ValidLifetimes Γ := by
  intro τ hτ
  obtain ⟨_, rfl⟩ := List.mem_replicate.mp hτ
  exact h

private theorem Values.snapshot_allValid
    {Γ : BC.LftCtx} {bases : SnapTable} {hidden : Bool} {A : BC.LftSet}
    (vs : List Value)
    (h : ∀ i (hi : i < vs.length), (vs[i].cyclicSnapshot bases hidden A).AllValidLifetimes Γ) :
    Values.AllValidLifetimes Γ (Values.cyclicSnapshot bases hidden A vs) := by
  induction vs with
  | nil =>
      rw [Values.cyclicSnapshot]
      trivial
  | cons v vs ih =>
      rw [Values.cyclicSnapshot]
      exact ⟨h 0 (by simp), ih (fun i hi => h (i + 1) (by simpa using hi))⟩

private theorem Values.snapshot_allValid_ecs
    {Γ : BC.LftCtx} {bases : SnapTable} {hidden : Bool} {A : BC.LftSet}
    (vs : List Value)
    (h : ∀ i (hi : i < vs.length),
      (vs[i].cyclicSnapshot bases hidden A).eraseCyclicSets.AllValidLifetimes Γ) :
    Values.AllValidLifetimes Γ
      (Values.eraseCyclicSets (Values.cyclicSnapshot bases hidden A vs)) := by
  induction vs with
  | nil =>
      rw [Values.cyclicSnapshot, Values.eraseCyclicSets]
      trivial
  | cons v vs ih =>
      rw [Values.cyclicSnapshot, Values.eraseCyclicSets]
      exact ⟨h 0 (by simp), ih (fun i hi => h (i + 1) (by simpa using hi))⟩

private theorem Values.AllValidLifetimes.get_eh_ecs {Γ : BC.LftCtx} {vs : List Value}
    (h : Values.AllValidLifetimes Γ
      (Values.eraseCyclicSets (Values.eraseHiddenLoanLifetimes vs))) :
    ∀ i (hi : i < vs.length),
      vs[i].eraseHiddenLoanLifetimes.eraseCyclicSets.AllValidLifetimes Γ := by
  induction vs with
  | nil => intro i hi; cases hi
  | cons v vs ih =>
      rw [Values.eraseHiddenLoanLifetimes, Values.eraseCyclicSets] at h
      intro i hi
      cases i with
      | zero => exact h.1
      | succ i => exact ih h.2 i (by simpa using hi)

/-- Validity of the erased view follows from validity, cyclic sets erased. -/
theorem Value.AllValidLifetimes.eraseHidden_ecs {Γ : BC.LftCtx} {v : Value}
    (h : v.eraseCyclicSets.AllValidLifetimes Γ) :
    v.eraseHiddenLoanLifetimes.eraseCyclicSets.AllValidLifetimes Γ := by
  rw [Value.eraseCyclicSets_eraseHidden]
  exact h.eraseHidden

private theorem Values.AllValidLifetimes.of_eh_ecs {Γ : BC.LftCtx} {vs : List Value}
    (h : ∀ i (hi : i < vs.length),
      vs[i].eraseHiddenLoanLifetimes.eraseCyclicSets.AllValidLifetimes Γ) :
    Values.AllValidLifetimes Γ
      (Values.eraseCyclicSets (Values.eraseHiddenLoanLifetimes vs)) := by
  induction vs with
  | nil =>
      rw [Values.eraseHiddenLoanLifetimes, Values.eraseCyclicSets]
      trivial
  | cons v vs ih =>
      rw [Values.eraseHiddenLoanLifetimes, Values.eraseCyclicSets]
      exact ⟨h 0 (by simp), ih (fun i hi => h (i + 1) (by simpa using hi))⟩

private theorem Values.snapshot_allValid_eh_ecs
    {Γ : BC.LftCtx} {bases : SnapTable} {hidden : Bool} {A : BC.LftSet}
    (vs : List Value)
    (h : ∀ i (hi : i < vs.length), (vs[i].cyclicSnapshot bases hidden A)
      |>.eraseHiddenLoanLifetimes.eraseCyclicSets.AllValidLifetimes Γ) :
    Values.AllValidLifetimes Γ (Values.eraseCyclicSets
      (Values.eraseHiddenLoanLifetimes (Values.cyclicSnapshot bases hidden A vs))) := by
  refine Values.AllValidLifetimes.of_eh_ecs fun i hi => ?_
  have hi₀ : i < vs.length := by simpa only [Values.cyclicSnapshot_length] using hi
  rw [Values.cyclicSnapshot_get bases hidden A vs i hi₀]
  exact h i hi₀

/-- Realized fields keep the lifetimes of their erased view valid. -/
theorem SnapTable.realizeFields_allValid_eh_ecs (bases : SnapTable) {Γ : BC.LftCtx}
    {hidden : Bool} {A : BC.LftSet} {T : String} {n : Nat} {cons : Bool}
    {αs : Option AdtHeader} {τs : List BC.Ty} {ss : List Value}
    (h : Values.AllValidLifetimes Γ
      (Values.eraseCyclicSets (Values.eraseHiddenLoanLifetimes ss))) :
    Values.AllValidLifetimes Γ (Values.eraseCyclicSets
      (Values.eraseHiddenLoanLifetimes (bases.realizeFields hidden A T n cons αs τs ss))) := by
  refine Values.AllValidLifetimes.of_eh_ecs fun i hi => ?_
  have hi₀ : i < ss.length := by simpa only [SnapTable.realizeFields_length] using hi
  rw [SnapTable.realizeFields_getElem]
  have hx := Values.AllValidLifetimes.get_eh_ecs h i hi₀
  rw [Value.eraseCyclicSets_eraseHidden] at hx ⊢
  exact (bases.realizeAt_realized hidden A T n cons αs τs i _).eraseCyclicSets
    |>.allValid_eraseHidden hx

private theorem Values.snapshotImage_allValid
    {Γ : BC.LftCtx} {bases : SnapTable} {A : BC.LftSet} (vs : List Value)
    (h : ∀ i (hi : i < vs.length),
      (vs[i].cyclicSnapshot bases true A).toBC.ValidLifetimes Γ) :
    BC.Tys.ValidLifetimes Γ ((Values.cyclicSnapshot bases true A vs).map Value.toBC) := by
  induction vs with
  | nil =>
      intro τ hτ
      simp only [Values.cyclicSnapshot, List.map_nil, List.not_mem_nil] at hτ
  | cons v vs ih =>
      rw [Values.cyclicSnapshot, List.map_cons]
      exact (BC.Tys.ValidLifetimes.ofUnfoldStep ⟨h 0 (by simp), ih (fun i hi => h (i + 1) (by simpa using hi))⟩)

private theorem Values.AllValidLifetimes.get_ecs {Γ : BC.LftCtx} {vs : List Value}
    (h : Values.AllValidLifetimes Γ (Values.eraseCyclicSets vs)) :
    ∀ i (hi : i < vs.length), vs[i].eraseCyclicSets.AllValidLifetimes Γ := by
  induction vs with
  | nil => intro i hi; cases hi
  | cons v vs ih =>
      rw [Values.eraseCyclicSets] at h
      intro i hi
      cases i with
      | zero => exact h.1
      | succ i => exact ih h.2 i (by simpa using hi)

/-- Hidden snapshots expose every visited ADT, so their BC images are live
    without an additional weak-WF assumption on malformed folded heads. Only the
    lifetimes of the erased view (`eraseHiddenLoanLifetimes`) are needed: the BC
    image forgets the lifetimes of hidden shared loans. -/
theorem Value.cyclicSnapshot_image_allValid_eh
    {Γ : BC.LftCtx} {bases : SnapTable}
    (v : Value) (A : BC.LftSet)
    (hal : v.eraseHiddenLoanLifetimes.eraseCyclicSets.AllValidLifetimes Γ)
    (hb : v.SnapshotLives Γ bases) :
    (v.cyclicSnapshot bases true A).toBC.ValidLifetimes Γ := by
  rw [Value.cyclicSnapshot.eq_def]
  cases v with
  | lit q l =>
      cases q with
      | none => simp only [Value.toBC, BC.Ty.ValidLifetimes_lit]
      | some tag =>
          obtain ⟨s, vis⟩ := tag
          cases vis with
          | false => simp only [Value.toBC, BC.Ty.ValidLifetimes_lit]
          | true => simp only [Value.toBC, BC.Ty.ValidLifetimes_symbolic]
  | ifThenElse s b child τ_i_0 τ =>
      have hc := child.cyclicSnapshot_image_allValid_eh A hal.1
        (hb.subread (.ifThenElse rfl rfl (.base rfl rfl)))
      cases b with
      | false =>
          simp only [Value.toBC]
          exact (BC.Ty.ValidLifetimes.ofUnfoldStep ⟨hal.2.2, hc⟩)
      | true =>
          simp only [Value.toBC]
          exact (BC.Ty.ValidLifetimes.ofUnfoldStep ⟨hc, hal.2.2⟩)
  | var name child => simp only [Value.toBC, BC.Ty.ValidLifetimes_var]
  | fnPtr f τs τ_fn τ_fn_0 =>
      simp only [Value.eraseHiddenLoanLifetimes, Value.eraseCyclicSets,
          Value.AllValidLifetimes] at hal
      simpa only [Value.cyclicSnapshot, Value.toBC] using hal.2.1
  | box child =>
      simp only [Value.toBC, BC.Ty.ValidLifetimes_box]
      exact child.cyclicSnapshot_image_allValid_eh _ hal
        (hb.subread (.derefBox rfl rfl (.base rfl rfl)))
  | mutBorrow ℓ α₀ α p₀ p child =>
      simp only [Value.toBC, BC.Ty.ValidLifetimes_mutBorrow, BC.LftVar.monadLift_eq_ofOpt,
          BC.LftValidV_ofOpt]
      exact ⟨hal.2.1, hal.2.2.2.1, child.cyclicSnapshot_image_allValid_eh _ hal.2.2.2.2
        (hb.subread (.derefMutBorrow rfl rfl (.base rfl rfl)))⟩
  | fakeMutLoan α child =>
      simp only [Value.toBC, BC.Ty.ValidLifetimes_mutLoan, BC.LftVar.monadLift_eq_ofOpt,
          BC.LftValidV_ofOpt]
      exact ⟨hal.1, child.cyclicSnapshot_image_allValid_eh _ hal.2
        (hb.subread (.fakeMutLoan rfl rfl (.base rfl rfl)))⟩
  | shrLoan vis ℓ α child =>
      have hc := child.cyclicSnapshot_image_allValid_eh
        (if vis then insert α A else A) hal.2
        (hb.subread (.shrLoan rfl rfl (.base rfl rfl)))
      cases vis with
      | false => simpa only [Value.toBC] using hc
      | true => simp only [Value.toBC, BC.Ty.ValidLifetimes_shrLoan,
          BC.LftVar.monadLift_eq_ofOpt, BC.LftValidV_ofOpt]; exact ⟨hal.1, hc⟩
  | shrBorrow ℓ α₀ τ₀ α τ =>
      simp only [Value.toBC, BC.Ty.ValidLifetimes_shrBorrow, BC.LftVar.monadLift_eq_ofOpt,
          BC.LftValidV_ofOpt]
      exact ⟨hal.2.2.1, hal.2.1⟩
  | mutLoan vis ℓ α₀ α f ts =>
      have hf := BC.Ty.ValidLifetimes.latestFuture hal.2.2.1 hal.2.2.2
      cases vis with
      | false => simpa only [Value.toBC] using hf
      | true => simp only [Value.toBC, BC.Ty.ValidLifetimes_mutLoan,
          BC.LftValidV_ofOpt]; exact ⟨(BC.LftValid_some.mpr (hal.2.1)), hf⟩
  | cyclicMutLoan vis ℓ Α_c α f ts =>
      have hb' := hb.cml [] vis ℓ Α_c α f ts (.base rfl rfl)
      have hf : (latestFuture (bases ℓ)
          (List.replicate ts.length (bases.lview ℓ))).ValidLifetimes Γ :=
        BC.Ty.ValidLifetimes.latestFuture hb'.1 (replicate_allValid hb'.2)
      cases vis with
      | false => simpa only [Value.toBC] using hf
      | true => simp only [Value.toBC, BC.Ty.ValidLifetimes_mutLoan,
          BC.LftVar.monadLift_eq_ofOpt, BC.LftValidV_ofOpt]; exact ⟨hal.1, hf⟩
  | cyclicMutBorrow ℓ Α_c α τ_p_0 p τ_c_0 c child =>
      simp only [Value.toBC, BC.Ty.ValidLifetimes_mutBorrow, BC.LftVar.monadLift_eq_ofOpt,
          BC.LftValidV_ofOpt]
      exact ⟨hal.1, hal.2.2.2.1, hal.2.2.2.2.2.1⟩
  | pinnedMutBorrow ℓ α₀ β_c τ_p_0 p c child =>
      simp only [Value.toBC, BC.Ty.ValidLifetimes_mutBorrow, BC.LftVar.monadLift_eq_ofOpt,
          BC.LftValidV_ofOpt]
      exact ⟨hal.2.1, hal.2.2.2.1, hal.2.2.2.2.1⟩
  | virtualMutLoan α₀ α child f ts =>
      simp only [Value.toBC, BC.Ty.ValidLifetimes_mutLoan, BC.LftValidV_free]
      exact ⟨hal.2.1, BC.Ty.ValidLifetimes.latestFuture hal.2.2.2.1 hal.2.2.2.2⟩
  | resLoan res ℓ α₀ α p child vis β₀ β f ts =>
      obtain ⟨ha₀, ha, hb₀, hβ, hc, hp, hf, hs⟩ := hal
      have hfuture := BC.Ty.ValidLifetimes.latestFuture hf hs
      cases res with
      | false =>
          cases vis with
          | false => simpa only [Value.toBC] using hfuture
          | true => simp only [Value.toBC, BC.Ty.ValidLifetimes_mutLoan,
              BC.LftVar.monadLift_eq_ofOpt, BC.LftValidV_ofOpt]; exact ⟨hβ, hfuture⟩
      | true =>
          simp only [Value.toBC, BC.Ty.ValidLifetimes_resLoan, BC.LftVar.monadLift_eq_ofOpt,
              BC.LftValidV_ofOpt]
          exact ⟨ha, hβ, hp, child.cyclicSnapshot_image_allValid_eh _ hc
            (hb.subread (.resLoan rfl rfl (.base rfl rfl))), hfuture⟩
  | resBorrow res_b ℓ α₀ α p ts β₀ β f₀ f =>
      obtain ⟨ha₀, ha, hb₀, hβ, hp, -, hf, hs⟩ := hal
      have hl := BC.Ty.ValidLifetimes.latestFuture hp
        (replicate_allValid (n := ts.length) (hb.rb (.base rfl rfl)))
      cases res_b with
      | false =>
          simp only [Value.toBC, ↓reduceIte, BC.Ty.ValidLifetimes_mutBorrow,
              BC.LftVar.monadLift_eq_ofOpt, BC.LftValidV_ofOpt]
          exact ⟨hβ, hf, hl⟩
      | true =>
          simp only [Value.toBC, ↓reduceIte, BC.Ty.ValidLifetimes_resBorrow,
              BC.LftVar.monadLift_eq_ofOpt, BC.LftValidV_ofOpt, BC.LftValidV_free]
          exact ⟨ha, hβ, hl, hf⟩
  | activatedResLoan α p c β f child =>
      have hc := child.cyclicSnapshot_image_allValid_eh A hal.2.2.1
        (hb.subread (.activatedResLoan rfl rfl (.base rfl rfl)))
      simp only [Value.toBC, BC.Ty.ValidLifetimes_resLoan, BC.LftVar.monadLift_eq_ofOpt,
          BC.LftValidV_ofOpt]
      refine ⟨hal.1, hal.2.1, hal.2.2.2.1, hal.2.2.2.2.1, ?_⟩
      cases β with
      | none => exact hb.erase _ _ _ hc
      | some β => exact hal.2.2.2.2.2
  | activatedResBorrow α p β f child =>
      have hchildLive := child.cyclicSnapshot_image_allValid_eh A hal.2.2.1
        (hb.subread (.activatedResBorrow rfl rfl (.base rfl rfl)))
      simp only [Value.toBC, BC.Ty.ValidLifetimes_resBorrow, BC.LftVar.monadLift_eq_ofOpt,
          BC.LftValidV_ofOpt]
      refine ⟨hal.1, hal.2.1, ?_, hal.2.2.2.2⟩
      cases β with
      | none => exact hal.2.2.2.1
      | some β =>
          simp only [Bool.true_and, Option.isSome_some, ↓reduceIte]
          cases he : (child.cyclicSnapshot bases true A).toBC.borrowCurrent with
          | none => simpa only [he, Option.map_none, Option.getD_none] using hal.2.2.2.1
          | some current =>
              simpa only [he, Option.map_some, Option.getD_some] using
                hb.erase _ _ _ (BC.Ty.borrowCurrent_allValid hchildLive he)
  | cyclicResLoan vis ℓ Α_c β₀ β f ts child =>
      have hf := BC.Ty.ValidLifetimes.latestFuture hal.2.2.2.2.1 hal.2.2.2.2.2
      cases vis with
      | false => simpa only [Value.toBC] using hf
      | true => simp only [Value.toBC, BC.Ty.ValidLifetimes_mutLoan,
          BC.LftValidV_free]; exact ⟨hal.2.1, hf⟩
  | cyclicResBorrow ℓ Α_c β₀ β f₀ f p ts =>
      simp only [Value.toBC, ↓reduceIte, BC.Ty.ValidLifetimes_mutBorrow,
          BC.LftVar.monadLift_eq_ofOpt, BC.LftValidV_ofOpt]
      exact ⟨hal.2.1, hal.2.2.2.2.1, BC.Ty.ValidLifetimes.latestFuture hal.2.2.2.2.2.1
        (replicate_allValid (n := ts.length) (hb.crb (.base rfl rfl)))⟩
  | deadMutBorrow α τ_p_0 p τ_c_0 c ov =>
      simp only [Value.toBC, BC.Ty.ValidLifetimes_mutBorrow, BC.LftVar.monadLift_eq_ofOpt,
          BC.LftValidV_ofOpt]
      cases ov with
      | none => exact ⟨hal.1, hal.2.2.1, hal.2.2.2.2⟩
      | some w => exact ⟨hal.1, hal.2.2.1, hal.2.2.2.2.1⟩
  | deadShrBorrow α τ₀ τ ov =>
      simp only [Value.toBC, BC.Ty.ValidLifetimes_shrBorrow, BC.LftVar.monadLift_eq_ofOpt,
          BC.LftValidV_ofOpt]
      cases ov with
      | none => exact ⟨hal.1, hal.2.2⟩
      | some w => exact ⟨hal.1, hal.2.2.1⟩
  | bot child τ => simp only [Value.toBC, BC.Ty.ValidLifetimes_bot]
  | tuple vs =>
      simp only [Value.toBC, BC.Ty.ValidLifetimes_tuple, ← BC.Tys.allValidLifetimes_iff]
      apply Values.snapshotImage_allValid
      intro i hi
      have hsize := List.sizeOf_lt_of_mem (List.getElem_mem hi)
      exact vs[i].cyclicSnapshot_image_allValid_eh _ (Values.AllValidLifetimes.get_eh_ecs hal i hi)
        (hb.subread (.fieldTuple rfl (List.getElem?_eq_getElem hi) rfl (.base rfl rfl)))
  | adt T n cons αs τs vs ηs ζ φ =>
      have hfields : Values.AllValidLifetimes Γ
          (Values.eraseCyclicSets (Values.eraseHiddenLoanLifetimes vs)) := by
        cases αs with
        | none => exact hal.2
        | some αs => exact hal.2.2.2.2
      cases hk : (cons || (ηs.isEmpty || αs.isNone)) with
      | false =>
          obtain ⟨rfl, hk⟩ := Bool.or_eq_false_iff.mp hk
          obtain ⟨hE, hN⟩ := Bool.or_eq_false_iff.mp hk
          cases αs with
          | none => simp at hN
          | some αs =>
              obtain ⟨αs, θ₀⟩ := αs
              simp only [hN, Bool.or_false, Bool.not_false, Bool.and_false,
                Bool.false_eq_true, ↓reduceIte, Value.toBC]
              rw [coeLft_eq_map]
              refine BC.Ty.ValidLifetimes_adt.mpr ⟨fun α hα => ?_, hal.2.1⟩
              obtain ⟨a, ha, rfl⟩ := List.mem_map.mp hα
              exact BC.LftValidV_ofOpt.mpr (hal.1 a ha)
      | true => ?_
      simp only [Bool.true_and, hk, Value.toBC, BC.Ty.ValidLifetimes_cons,
          ← BC.Tys.allValidLifetimes_iff]
      rw [BC.Tys.allValidLifetimes_iff]
      intro x hx
      obtain ⟨d, hd, rfl⟩ := List.mem_map.mp hx
      obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hd
      have hi₀ : i < vs.length := by
        simpa only [SnapTable.realizeFields_length, Values.cyclicSnapshot_length] using hi
      have hsize := List.sizeOf_lt_of_mem (List.getElem_mem hi₀)
      rw [SnapTable.realizeFields_getElem, Values.cyclicSnapshot_get bases true A vs i hi₀]
      exact (bases.realizeAt_realized _ A T n cons αs τs i _).toBC_allValid
        (vs[i].cyclicSnapshot_image_allValid_eh _
          (Values.AllValidLifetimes.get_eh_ecs hfields i hi₀)
          (hb.subread (.fieldAdt rfl (List.getElem?_eq_getElem hi₀) rfl (.base rfl rfl))))
  | variants T n τs vs V =>
      simp only [↓reduceIte, Value.toBC, BC.Ty.ValidLifetimes_cons,
          ← BC.Tys.allValidLifetimes_iff]
      rw [BC.Tys.allValidLifetimes_iff]
      intro x hx
      obtain ⟨d, hd, rfl⟩ := List.mem_map.mp hx
      obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hd
      have hi₀ : i < vs.length := by simpa only [Values.cyclicSnapshot_length] using hi
      have hsize := List.sizeOf_lt_of_mem (List.getElem_mem hi₀)
      rw [Values.cyclicSnapshot_get bases true A vs i hi₀]
      exact vs[i].cyclicSnapshot_image_allValid_eh _
        (Values.AllValidLifetimes.get_eh_ecs hal.1 i hi₀)
        (hb.subread (.fieldVariants rfl (List.getElem?_eq_getElem hi₀) rfl (.base rfl rfl)))
termination_by sizeOf v
decreasing_by
  all_goals
    remove_invImage_assumptions
    subst_vars
    simp_wf <;> omega

/-- `Value.cyclicSnapshot_image_allValid_eh` from validity, cyclic sets erased. -/
theorem Value.cyclicSnapshot_image_allValid
    {Γ : BC.LftCtx} {bases : SnapTable}
    (v : Value) (A : BC.LftSet) (hal : v.eraseCyclicSets.AllValidLifetimes Γ)
    (hb : v.SnapshotLives Γ bases) :
    (v.cyclicSnapshot bases true A).toBC.ValidLifetimes Γ :=
  v.cyclicSnapshot_image_allValid_eh A hal.eraseHidden_ecs hb

theorem Value.cyclicSnapshot_allValid
    {Γ : BC.LftCtx} {bases : SnapTable}
    (v : Value) (hidden : Bool) (A : BC.LftSet)
    (hal : v.AllValidLifetimes Γ) (hb : v.SnapshotLives Γ bases) :
    (v.cyclicSnapshot bases hidden A).AllValidLifetimes Γ := by
  rw [Value.cyclicSnapshot.eq_def]
  cases v with
  | ifThenElse s b child τ_i_0 τ =>
      exact ⟨child.cyclicSnapshot_allValid hidden _ hal.1
        (hb.subread (.ifThenElse rfl rfl (.base rfl rfl))), hal.2⟩
  | resLoan res ℓ α₀ α p c vis β₀ β f ts =>
      exact ⟨hal.1, hal.2.1, hal.2.2.1, hal.2.2.2.1,
        c.cyclicSnapshot_allValid hidden _ hal.2.2.2.2.1
          (hb.subread (Read.resLoan rfl rfl (.base rfl rfl))), hal.2.2.2.2.2⟩
  | resBorrow res_b ℓ a₀ α p ts b₀ β f₀ f =>
      cases hidden with
      | false => exact hal
      | true =>
          exact ⟨hal.1, hal.2.1, hal.2.2.1, hal.2.2.2.1,
            hal.2.2.2.2.1, hal.2.2.2.2.2.1, hal.2.2.2.2.2.2.1,
            replicate_allValid (hb.rb (.base rfl rfl))⟩
  | cyclicResBorrow ℓ Α_c b₀ β f₀ f p ts =>
      cases hidden with
      | false => exact hal
      | true =>
          exact ⟨hal.1, hal.2.1, hal.2.2.1, hal.2.2.2.1, hal.2.2.2.2.1, hal.2.2.2.2.2.1,
            replicate_allValid (hb.crb (.base rfl rfl))⟩
  | activatedResLoan α p c β f l =>
      have hbc := hb.subread (Read.activatedResLoan rfl rfl (.base rfl rfl))
      refine ⟨hal.1, hal.2.1, l.cyclicSnapshot_allValid hidden A hal.2.2.1 hbc,
        hal.2.2.2.1, hal.2.2.2.2.1, ?_⟩
      cases hidden with
      | false => exact hal.2.2.2.2.2
      | true =>
          cases β with
          | none =>
              exact hb.erase _ _ _ (l.cyclicSnapshot_image_allValid A
                (Value.AllValidLifetimes.eraseCyclicSets hal.2.2.1) hbc)
          | some β => exact hal.2.2.2.2.2
  | activatedResBorrow α p β f b =>
      refine ⟨hal.1, hal.2.1, b.cyclicSnapshot_allValid hidden A hal.2.2.1
        (hb.subread (Read.activatedResBorrow rfl rfl (.base rfl rfl))), ?_, hal.2.2.2.2⟩
      cases hidden with
      | false => exact hal.2.2.2.1
      | true =>
          cases β with
          | none => exact hal.2.2.2.1
          | some β =>
              simp only [Bool.true_and, Option.isSome_some, ↓reduceIte]
              have hchildLive := b.cyclicSnapshot_image_allValid A
                (Value.AllValidLifetimes.eraseCyclicSets hal.2.2.1)
                (hb.subread (.activatedResBorrow rfl rfl (.base rfl rfl)))
              cases he : (b.cyclicSnapshot bases true A).toBC.borrowCurrent with
              | none => simpa only [he, Option.map_none, Option.getD_none] using hal.2.2.2.1
              | some current =>
                  simpa only [he, Option.map_some, Option.getD_some] using
                    hb.erase _ _ _ (BC.Ty.borrowCurrent_allValid hchildLive he)
  | cyclicResLoan vis ℓ Α_c β₀ β f ts c =>
      exact ⟨hal.1, hal.2.1, hal.2.2.1, c.cyclicSnapshot_allValid true _ hal.2.2.2.1
        (hb.subread (Read.cyclicResLoan rfl rfl (.base rfl rfl))), hal.2.2.2.2⟩
  | lit q l | mutLoan vis ℓ α₀ α τ_f τs | fnPtr => exact hal
  | var name c =>
      exact c.cyclicSnapshot_allValid hidden _ hal
        (hb.subread (Read.var rfl rfl (.base rfl rfl)))
  | box c =>
      exact c.cyclicSnapshot_allValid hidden _ hal
        (hb.subread (Read.derefBox rfl rfl (.base rfl rfl)))
  | mutBorrow ℓ α₀ α τ₀ τ c =>
      exact ⟨hal.1, hal.2.1, hal.2.2.1, hal.2.2.2.1, c.cyclicSnapshot_allValid hidden _ hal.2.2.2.2
        (hb.subread (Read.derefMutBorrow rfl rfl (.base rfl rfl)))⟩
  | cyclicMutBorrow ℓ Α_c α τ_p_0 τ_p τ_c_0 τ_c c =>
      exact ⟨hal.1, hal.2.1, hal.2.2.1, hal.2.2.2.1, hal.2.2.2.2.1, hal.2.2.2.2.2.1,
        c.cyclicSnapshot_allValid true _ hal.2.2.2.2.2.2
        (hb.subread (Read.cyclicMutBorrow rfl rfl (.base rfl rfl)))⟩
  | pinnedMutBorrow ℓ α₀ β_c τ_p_0 τ_p τ_c c =>
      exact ⟨hal.1, hal.2.1, hal.2.2.1, hal.2.2.2.1, hal.2.2.2.2.1,
        c.cyclicSnapshot_allValid true _ hal.2.2.2.2.2
        (hb.subread (Read.pinnedMutBorrow rfl rfl (.base rfl rfl)))⟩
  | virtualMutLoan α₀ α c τ_f τs =>
      exact ⟨hal.1, hal.2.1, c.cyclicSnapshot_allValid hidden _ hal.2.2.1
        (hb.subread (Read.virtualMutLoan rfl rfl (.base rfl rfl))), hal.2.2.2⟩
  | fakeMutLoan α c =>
      exact ⟨hal.1, c.cyclicSnapshot_allValid hidden _ hal.2
        (hb.subread (Read.fakeMutLoan rfl rfl (.base rfl rfl)))⟩
  | shrLoan vis ℓ α c =>
      exact ⟨hal.1, c.cyclicSnapshot_allValid hidden _ hal.2
        (hb.subread (Read.shrLoan rfl rfl (.base rfl rfl)))⟩
  | shrBorrow ℓ α₀ τ₀ α τ =>
      cases hidden with
      | false => exact hal
      | true => exact ⟨hal.1, hal.2.1, hal.2.2.1, hal.2.1⟩
  | cyclicMutLoan vis ℓ Α_c α τ_f τs =>
      have hbase := hb.cml [] vis ℓ Α_c α τ_f τs (.base rfl rfl)
      exact ⟨hal.1, hal.2.1, hbase.1, replicate_allValid hbase.2⟩
  | deadMutBorrow α τ_p_0 τ_p τ_c_0 τ_c c =>
      dsimp only
      rw [Value.cyclicSnapshotOpt.eq_def]
      cases c with
      | none => exact hal
      | some c =>
          exact ⟨hal.1, hal.2.1, hal.2.2.1, hal.2.2.2.1, hal.2.2.2.2.1,
            c.cyclicSnapshot_allValid hidden _ hal.2.2.2.2.2
              (hb.subread (Read.deadMutBorrow rfl rfl (.base rfl rfl)))⟩
  | deadShrBorrow α τ₀ τ c =>
      dsimp only
      rw [Value.cyclicSnapshotOpt.eq_def]
      cases c with
      | none => exact hal
      | some c =>
          exact ⟨hal.1, hal.2.1, hal.2.2.1,
            c.cyclicSnapshot_allValid hidden _ hal.2.2.2
              (hb.subread (Read.deadShrBorrow rfl rfl (.base rfl rfl)))⟩
  | bot c τ =>
      dsimp only
      rw [Value.cyclicSnapshotOpt.eq_def]
      cases c with
      | none => trivial
      | some c =>
          exact c.cyclicSnapshot_allValid hidden _ hal
            (hb.subread (Read.bot rfl rfl (.base rfl rfl)))
  | tuple cs =>
      apply Values.snapshot_allValid
      intro i hi
      have hsize := List.sizeOf_lt_of_mem (List.getElem_mem hi)
      exact cs[i].cyclicSnapshot_allValid hidden _ (Values.AllValidLifetimes.get hal i hi)
        (hb.subread (Read.fieldTuple rfl (List.getElem?_eq_getElem hi) rfl (.base rfl rfl)))
  | adt T n cons αs τs cs ηs =>
      have hfields : Values.AllValidLifetimes Γ cs := by
        cases αs with
        | none => exact hal.2
        | some αs => exact hal.2.2.2.2
      have hout : Values.AllValidLifetimes Γ (Values.cyclicSnapshot bases hidden A cs) := by
        apply Values.snapshot_allValid
        intro i hi
        have hsize := List.sizeOf_lt_of_mem (List.getElem_mem hi)
        exact cs[i].cyclicSnapshot_allValid hidden _ (Values.AllValidLifetimes.get hfields i hi)
          (hb.subread (Read.fieldAdt rfl (List.getElem?_eq_getElem hi) rfl (.base rfl rfl)))
      have hout' := bases.realizeFields_allValid
        (hidden := hidden && (ηs.isEmpty || αs.isNone)) (A := A) (T := T)
        (n := n) (cons := cons) (αs := αs) (τs := τs) hout
      dsimp only
      split
      · exact ⟨Or.inl rfl, hout'⟩
      · cases αs with
        | none => exact ⟨hal.1, hout'⟩
        | some αs => exact ⟨hal.1, hal.2.1, hal.2.2.1, hal.2.2.2.1, hout'⟩
  | variants T n τs cs V =>
      have hout : Values.AllValidLifetimes Γ (Values.cyclicSnapshot bases hidden A cs) := by
        apply Values.snapshot_allValid
        intro i hi
        have hsize := List.sizeOf_lt_of_mem (List.getElem_mem hi)
        exact cs[i].cyclicSnapshot_allValid hidden _
          (Values.AllValidLifetimes.get hal.1 i hi)
          (hb.subread (Read.fieldVariants rfl (List.getElem?_eq_getElem hi) rfl (.base rfl rfl)))
      dsimp only
      split
      · exact ⟨by simp [BC.LftValid], hout⟩
      · exact ⟨hout, hal.2⟩
termination_by sizeOf v
decreasing_by
  all_goals
    remove_invImage_assumptions
    subst_vars
    simp_wf <;> omega

theorem Value.cyclicSnapshot_allValid_ecs
    {Γ : BC.LftCtx} {bases : SnapTable}
    (v : Value) (hidden : Bool) (A : BC.LftSet)
    (hal : v.eraseCyclicSets.AllValidLifetimes Γ) (hb : v.SnapshotLives Γ bases) :
    (v.cyclicSnapshot bases hidden A).eraseCyclicSets.AllValidLifetimes Γ := by
  rw [Value.cyclicSnapshot.eq_def]
  cases v with
  | ifThenElse s b child τ_i_0 τ =>
      exact ⟨child.cyclicSnapshot_allValid_ecs hidden _ hal.1
        (hb.subread (.ifThenElse rfl rfl (.base rfl rfl))), hal.2⟩
  | resLoan res ℓ α₀ α p c vis β₀ β f ts =>
      exact ⟨hal.1, hal.2.1, hal.2.2.1, hal.2.2.2.1,
        c.cyclicSnapshot_allValid_ecs hidden _ hal.2.2.2.2.1
          (hb.subread (Read.resLoan rfl rfl (.base rfl rfl))), hal.2.2.2.2.2⟩
  | resBorrow res_b ℓ a₀ α p ts b₀ β f₀ f =>
      cases hidden with
      | false => exact hal
      | true =>
          exact ⟨hal.1, hal.2.1, hal.2.2.1, hal.2.2.2.1,
            hal.2.2.2.2.1, hal.2.2.2.2.2.1, hal.2.2.2.2.2.2.1,
            replicate_allValid (hb.rb (.base rfl rfl))⟩
  | cyclicResBorrow ℓ Α_c b₀ β f₀ f p ts =>
      cases hidden with
      | false => exact hal
      | true =>
          exact ⟨hal.1, hal.2.1, hal.2.2.1, hal.2.2.2.1, hal.2.2.2.2.1, hal.2.2.2.2.2.1,
            replicate_allValid (hb.crb (.base rfl rfl))⟩
  | activatedResLoan α p c β f l =>
      have hbc := hb.subread (Read.activatedResLoan rfl rfl (.base rfl rfl))
      refine ⟨hal.1, hal.2.1, l.cyclicSnapshot_allValid_ecs hidden A hal.2.2.1 hbc,
        hal.2.2.2.1, hal.2.2.2.2.1, ?_⟩
      cases hidden with
      | false => exact hal.2.2.2.2.2
      | true =>
          cases β with
          | none =>
              exact hb.erase _ _ _ (l.cyclicSnapshot_image_allValid A
                hal.2.2.1 hbc)
          | some β => exact hal.2.2.2.2.2
  | activatedResBorrow α p β f b =>
      refine ⟨hal.1, hal.2.1, b.cyclicSnapshot_allValid_ecs hidden A hal.2.2.1
        (hb.subread (Read.activatedResBorrow rfl rfl (.base rfl rfl))), ?_, hal.2.2.2.2⟩
      cases hidden with
      | false => exact hal.2.2.2.1
      | true =>
          cases β with
          | none => exact hal.2.2.2.1
          | some β =>
              simp only [Bool.true_and, Option.isSome_some, ↓reduceIte]
              have hchildLive := b.cyclicSnapshot_image_allValid A
                hal.2.2.1
                (hb.subread (.activatedResBorrow rfl rfl (.base rfl rfl)))
              cases he : (b.cyclicSnapshot bases true A).toBC.borrowCurrent with
              | none => simpa only [he, Option.map_none, Option.getD_none] using hal.2.2.2.1
              | some current =>
                  simpa only [he, Option.map_some, Option.getD_some] using
                    hb.erase _ _ _ (BC.Ty.borrowCurrent_allValid hchildLive he)
  | cyclicResLoan vis ℓ Α_c β₀ β f ts c =>
      exact ⟨hal.1, hal.2.1, hal.2.2.1, c.cyclicSnapshot_allValid_ecs true _ hal.2.2.2.1
        (hb.subread (Read.cyclicResLoan rfl rfl (.base rfl rfl))), hal.2.2.2.2⟩
  | lit q l | mutLoan vis ℓ α₀ α τ_f τs | fnPtr => exact hal
  | var name c =>
      exact c.cyclicSnapshot_allValid_ecs hidden _ hal
        (hb.subread (Read.var rfl rfl (.base rfl rfl)))
  | box c =>
      exact c.cyclicSnapshot_allValid_ecs hidden _ hal
        (hb.subread (Read.derefBox rfl rfl (.base rfl rfl)))
  | mutBorrow ℓ α₀ α τ₀ τ c =>
      exact ⟨hal.1, hal.2.1, hal.2.2.1, hal.2.2.2.1,
        c.cyclicSnapshot_allValid_ecs hidden _ hal.2.2.2.2
        (hb.subread (Read.derefMutBorrow rfl rfl (.base rfl rfl)))⟩
  | cyclicMutBorrow ℓ Α_c α τ_p_0 τ_p τ_c_0 τ_c c =>
      exact ⟨hal.1, hal.2.1, hal.2.2.1, hal.2.2.2.1, hal.2.2.2.2.1, hal.2.2.2.2.2.1,
        c.cyclicSnapshot_allValid_ecs true _ hal.2.2.2.2.2.2
        (hb.subread (Read.cyclicMutBorrow rfl rfl (.base rfl rfl)))⟩
  | pinnedMutBorrow ℓ α₀ β_c τ_p_0 τ_p τ_c c =>
      exact ⟨hal.1, hal.2.1, hal.2.2.1, hal.2.2.2.1, hal.2.2.2.2.1,
        c.cyclicSnapshot_allValid_ecs true _ hal.2.2.2.2.2
        (hb.subread (Read.pinnedMutBorrow rfl rfl (.base rfl rfl)))⟩
  | virtualMutLoan α₀ α c τ_f τs =>
      exact ⟨hal.1, hal.2.1, c.cyclicSnapshot_allValid_ecs hidden _ hal.2.2.1
        (hb.subread (Read.virtualMutLoan rfl rfl (.base rfl rfl))), hal.2.2.2⟩
  | fakeMutLoan α c =>
      exact ⟨hal.1, c.cyclicSnapshot_allValid_ecs hidden _ hal.2
        (hb.subread (Read.fakeMutLoan rfl rfl (.base rfl rfl)))⟩
  | shrLoan vis ℓ α c =>
      exact ⟨hal.1, c.cyclicSnapshot_allValid_ecs hidden _ hal.2
        (hb.subread (Read.shrLoan rfl rfl (.base rfl rfl)))⟩
  | shrBorrow ℓ α₀ τ₀ α τ =>
      cases hidden with
      | false => exact hal
      | true => exact ⟨hal.1, hal.2.1, hal.2.2.1, hal.2.1⟩
  | cyclicMutLoan vis ℓ Α_c α τ_f τs =>
      have hbase := hb.cml [] vis ℓ Α_c α τ_f τs (.base rfl rfl)
      exact ⟨hal.1, hal.2.1, hbase.1, replicate_allValid hbase.2⟩
  | deadMutBorrow α τ_p_0 τ_p τ_c_0 τ_c c =>
      dsimp only
      rw [Value.cyclicSnapshotOpt.eq_def]
      cases c with
      | none => exact hal
      | some c =>
          exact ⟨hal.1, hal.2.1, hal.2.2.1, hal.2.2.2.1, hal.2.2.2.2.1,
            c.cyclicSnapshot_allValid_ecs hidden _ hal.2.2.2.2.2
              (hb.subread (Read.deadMutBorrow rfl rfl (.base rfl rfl)))⟩
  | deadShrBorrow α τ₀ τ c =>
      dsimp only
      rw [Value.cyclicSnapshotOpt.eq_def]
      cases c with
      | none => exact hal
      | some c =>
          exact ⟨hal.1, hal.2.1, hal.2.2.1,
            c.cyclicSnapshot_allValid_ecs hidden _ hal.2.2.2
              (hb.subread (Read.deadShrBorrow rfl rfl (.base rfl rfl)))⟩
  | bot c τ =>
      dsimp only
      rw [Value.cyclicSnapshotOpt.eq_def]
      cases c with
      | none => trivial
      | some c =>
          exact c.cyclicSnapshot_allValid_ecs hidden _ hal
            (hb.subread (Read.bot rfl rfl (.base rfl rfl)))
  | tuple cs =>
      apply Values.snapshot_allValid_ecs
      intro i hi
      have hsize := List.sizeOf_lt_of_mem (List.getElem_mem hi)
      exact cs[i].cyclicSnapshot_allValid_ecs hidden _ (Values.AllValidLifetimes.get_ecs hal i hi)
        (hb.subread (Read.fieldTuple rfl (List.getElem?_eq_getElem hi) rfl (.base rfl rfl)))
  | adt T n cons αs τs cs ηs =>
      have hfields : Values.AllValidLifetimes Γ (Values.eraseCyclicSets cs) := by
        cases αs with
        | none => exact hal.2
        | some αs => exact hal.2.2.2.2
      have hout : Values.AllValidLifetimes Γ
          (Values.eraseCyclicSets (Values.cyclicSnapshot bases hidden A cs)) := by
        apply Values.snapshot_allValid_ecs
        intro i hi
        have hsize := List.sizeOf_lt_of_mem (List.getElem_mem hi)
        exact cs[i].cyclicSnapshot_allValid_ecs hidden _
          (Values.AllValidLifetimes.get_ecs hfields i hi)
          (hb.subread (Read.fieldAdt rfl (List.getElem?_eq_getElem hi) rfl (.base rfl rfl)))
      have hout' := bases.realizeFields_allValid_ecs
        (hidden := hidden && (ηs.isEmpty || αs.isNone)) (A := A) (T := T)
        (n := n) (cons := cons) (αs := αs) (τs := τs) hout
      dsimp only
      split
      · exact ⟨Or.inl rfl, hout'⟩
      · cases αs with
        | none => exact ⟨hal.1, hout'⟩
        | some αs => exact ⟨hal.1, hal.2.1, hal.2.2.1, hal.2.2.2.1, hout'⟩
  | variants T n τs cs V =>
      have hout : Values.AllValidLifetimes Γ
          (Values.eraseCyclicSets (Values.cyclicSnapshot bases hidden A cs)) := by
        apply Values.snapshot_allValid_ecs
        intro i hi
        have hsize := List.sizeOf_lt_of_mem (List.getElem_mem hi)
        exact cs[i].cyclicSnapshot_allValid_ecs hidden _
          (Values.AllValidLifetimes.get_ecs hal.1 i hi)
          (hb.subread (Read.fieldVariants rfl (List.getElem?_eq_getElem hi) rfl (.base rfl rfl)))
      dsimp only
      split
      · exact ⟨by simp [BC.LftValid], hout⟩
      · exact ⟨hout, hal.2⟩
termination_by sizeOf v
decreasing_by
  all_goals
    remove_invImage_assumptions
    subst_vars
    simp_wf <;> omega

/-- Erased form of `Value.cyclicSnapshot_allValid_ecs`: validity of the erased view
    (`eraseHiddenLoanLifetimes`) survives the pass. -/
theorem Value.cyclicSnapshot_allValid_eh_ecs
    {Γ : BC.LftCtx} {bases : SnapTable}
    (v : Value) (hidden : Bool) (A : BC.LftSet)
    (hal : v.eraseHiddenLoanLifetimes.eraseCyclicSets.AllValidLifetimes Γ)
    (hb : v.SnapshotLives Γ bases) :
    (v.cyclicSnapshot bases hidden A).eraseHiddenLoanLifetimes.eraseCyclicSets.AllValidLifetimes
      Γ := by
  rw [Value.cyclicSnapshot.eq_def]
  cases v with
  | ifThenElse s b child τ_i_0 τ =>
      exact ⟨child.cyclicSnapshot_allValid_eh_ecs hidden _ hal.1
        (hb.subread (.ifThenElse rfl rfl (.base rfl rfl))), hal.2⟩
  | resLoan res ℓ α₀ α p c vis β₀ β f ts =>
      exact ⟨hal.1, hal.2.1, hal.2.2.1, hal.2.2.2.1,
        c.cyclicSnapshot_allValid_eh_ecs hidden _ hal.2.2.2.2.1
          (hb.subread (Read.resLoan rfl rfl (.base rfl rfl))), hal.2.2.2.2.2⟩
  | resBorrow res_b ℓ a₀ α p ts b₀ β f₀ f =>
      cases hidden with
      | false => exact hal
      | true =>
          exact ⟨hal.1, hal.2.1, hal.2.2.1, hal.2.2.2.1,
            hal.2.2.2.2.1, hal.2.2.2.2.2.1, hal.2.2.2.2.2.2.1,
            replicate_allValid (hb.rb (.base rfl rfl))⟩
  | cyclicResBorrow ℓ Α_c b₀ β f₀ f p ts =>
      cases hidden with
      | false => exact hal
      | true =>
          exact ⟨hal.1, hal.2.1, hal.2.2.1, hal.2.2.2.1, hal.2.2.2.2.1, hal.2.2.2.2.2.1,
            replicate_allValid (hb.crb (.base rfl rfl))⟩
  | activatedResLoan α p c β f l =>
      have hbc := hb.subread (Read.activatedResLoan rfl rfl (.base rfl rfl))
      refine ⟨hal.1, hal.2.1, l.cyclicSnapshot_allValid_eh_ecs hidden A hal.2.2.1 hbc,
        hal.2.2.2.1, hal.2.2.2.2.1, ?_⟩
      cases hidden with
      | false => exact hal.2.2.2.2.2
      | true =>
          cases β with
          | none =>
              exact hb.erase _ _ _ (l.cyclicSnapshot_image_allValid_eh A
                hal.2.2.1 hbc)
          | some β => exact hal.2.2.2.2.2
  | activatedResBorrow α p β f b =>
      refine ⟨hal.1, hal.2.1, b.cyclicSnapshot_allValid_eh_ecs hidden A hal.2.2.1
        (hb.subread (Read.activatedResBorrow rfl rfl (.base rfl rfl))), ?_, hal.2.2.2.2⟩
      cases hidden with
      | false => exact hal.2.2.2.1
      | true =>
          cases β with
          | none => exact hal.2.2.2.1
          | some β =>
              simp only [Bool.true_and, Option.isSome_some, ↓reduceIte]
              have hchildLive := b.cyclicSnapshot_image_allValid_eh A
                hal.2.2.1
                (hb.subread (.activatedResBorrow rfl rfl (.base rfl rfl)))
              cases he : (b.cyclicSnapshot bases true A).toBC.borrowCurrent with
              | none => simpa only [he, Option.map_none, Option.getD_none] using hal.2.2.2.1
              | some current =>
                  simpa only [he, Option.map_some, Option.getD_some] using
                    hb.erase _ _ _ (BC.Ty.borrowCurrent_allValid hchildLive he)
  | cyclicResLoan vis ℓ Α_c β₀ β f ts c =>
      exact ⟨hal.1, hal.2.1, hal.2.2.1, c.cyclicSnapshot_allValid_eh_ecs true _ hal.2.2.2.1
        (hb.subread (Read.cyclicResLoan rfl rfl (.base rfl rfl))), hal.2.2.2.2⟩
  | lit q l | mutLoan vis ℓ α₀ α τ_f τs | fnPtr => exact hal
  | var name c =>
      exact c.cyclicSnapshot_allValid_eh_ecs hidden _ hal
        (hb.subread (Read.var rfl rfl (.base rfl rfl)))
  | box c =>
      exact c.cyclicSnapshot_allValid_eh_ecs hidden _ hal
        (hb.subread (Read.derefBox rfl rfl (.base rfl rfl)))
  | mutBorrow ℓ α₀ α τ₀ τ c =>
      exact ⟨hal.1, hal.2.1, hal.2.2.1, hal.2.2.2.1,
        c.cyclicSnapshot_allValid_eh_ecs hidden _ hal.2.2.2.2
        (hb.subread (Read.derefMutBorrow rfl rfl (.base rfl rfl)))⟩
  | cyclicMutBorrow ℓ Α_c α τ_p_0 τ_p τ_c_0 τ_c c =>
      exact ⟨hal.1, hal.2.1, hal.2.2.1, hal.2.2.2.1, hal.2.2.2.2.1, hal.2.2.2.2.2.1,
        c.cyclicSnapshot_allValid_eh_ecs true _ hal.2.2.2.2.2.2
        (hb.subread (Read.cyclicMutBorrow rfl rfl (.base rfl rfl)))⟩
  | pinnedMutBorrow ℓ α₀ β_c τ_p_0 τ_p τ_c c =>
      exact ⟨hal.1, hal.2.1, hal.2.2.1, hal.2.2.2.1, hal.2.2.2.2.1,
        c.cyclicSnapshot_allValid_eh_ecs true _ hal.2.2.2.2.2
        (hb.subread (Read.pinnedMutBorrow rfl rfl (.base rfl rfl)))⟩
  | virtualMutLoan α₀ α c τ_f τs =>
      exact ⟨hal.1, hal.2.1, c.cyclicSnapshot_allValid_eh_ecs hidden _ hal.2.2.1
        (hb.subread (Read.virtualMutLoan rfl rfl (.base rfl rfl))), hal.2.2.2⟩
  | fakeMutLoan α c =>
      exact ⟨hal.1, c.cyclicSnapshot_allValid_eh_ecs hidden _ hal.2
        (hb.subread (Read.fakeMutLoan rfl rfl (.base rfl rfl)))⟩
  | shrLoan vis ℓ α c =>
      exact ⟨hal.1, c.cyclicSnapshot_allValid_eh_ecs hidden _ hal.2
        (hb.subread (Read.shrLoan rfl rfl (.base rfl rfl)))⟩
  | shrBorrow ℓ α₀ τ₀ α τ =>
      cases hidden with
      | false => exact hal
      | true => exact ⟨hal.1, hal.2.1, hal.2.2.1, hal.2.1⟩
  | cyclicMutLoan vis ℓ Α_c α τ_f τs =>
      have hbase := hb.cml [] vis ℓ Α_c α τ_f τs (.base rfl rfl)
      exact ⟨hal.1, hal.2.1, hbase.1, replicate_allValid hbase.2⟩
  | deadMutBorrow α τ_p_0 τ_p τ_c_0 τ_c c =>
      dsimp only
      rw [Value.cyclicSnapshotOpt.eq_def]
      cases c with
      | none => exact hal
      | some c =>
          exact ⟨hal.1, hal.2.1, hal.2.2.1, hal.2.2.2.1, hal.2.2.2.2.1,
            c.cyclicSnapshot_allValid_eh_ecs hidden _ hal.2.2.2.2.2
              (hb.subread (Read.deadMutBorrow rfl rfl (.base rfl rfl)))⟩
  | deadShrBorrow α τ₀ τ c =>
      dsimp only
      rw [Value.cyclicSnapshotOpt.eq_def]
      cases c with
      | none => exact hal
      | some c =>
          exact ⟨hal.1, hal.2.1, hal.2.2.1,
            c.cyclicSnapshot_allValid_eh_ecs hidden _ hal.2.2.2
              (hb.subread (Read.deadShrBorrow rfl rfl (.base rfl rfl)))⟩
  | bot c τ =>
      dsimp only
      rw [Value.cyclicSnapshotOpt.eq_def]
      cases c with
      | none => trivial
      | some c =>
          exact c.cyclicSnapshot_allValid_eh_ecs hidden _ hal
            (hb.subread (Read.bot rfl rfl (.base rfl rfl)))
  | tuple cs =>
      apply Values.snapshot_allValid_eh_ecs
      intro i hi
      have hsize := List.sizeOf_lt_of_mem (List.getElem_mem hi)
      exact cs[i].cyclicSnapshot_allValid_eh_ecs hidden _
        (Values.AllValidLifetimes.get_eh_ecs hal i hi)
        (hb.subread (Read.fieldTuple rfl (List.getElem?_eq_getElem hi) rfl (.base rfl rfl)))
  | adt T n cons αs τs cs ηs =>
      have hfields : Values.AllValidLifetimes Γ
          (Values.eraseCyclicSets (Values.eraseHiddenLoanLifetimes cs)) := by
        cases αs with
        | none => exact hal.2
        | some αs => exact hal.2.2.2.2
      have hout : Values.AllValidLifetimes Γ (Values.eraseCyclicSets
          (Values.eraseHiddenLoanLifetimes (Values.cyclicSnapshot bases hidden A cs))) := by
        apply Values.snapshot_allValid_eh_ecs
        intro i hi
        have hsize := List.sizeOf_lt_of_mem (List.getElem_mem hi)
        exact cs[i].cyclicSnapshot_allValid_eh_ecs hidden _
          (Values.AllValidLifetimes.get_eh_ecs hfields i hi)
          (hb.subread (Read.fieldAdt rfl (List.getElem?_eq_getElem hi) rfl (.base rfl rfl)))
      have hout' := bases.realizeFields_allValid_eh_ecs
        (hidden := hidden && (ηs.isEmpty || αs.isNone)) (A := A) (T := T)
        (n := n) (cons := cons) (αs := αs) (τs := τs) hout
      dsimp only
      split
      · exact ⟨Or.inl rfl, hout'⟩
      · cases αs with
        | none => exact ⟨hal.1, hout'⟩
        | some αs => exact ⟨hal.1, hal.2.1, hal.2.2.1, hal.2.2.2.1, hout'⟩
  | variants T n τs cs V =>
      have hout : Values.AllValidLifetimes Γ (Values.eraseCyclicSets
          (Values.eraseHiddenLoanLifetimes (Values.cyclicSnapshot bases hidden A cs))) := by
        apply Values.snapshot_allValid_eh_ecs
        intro i hi
        have hsize := List.sizeOf_lt_of_mem (List.getElem_mem hi)
        exact cs[i].cyclicSnapshot_allValid_eh_ecs hidden _
          (Values.AllValidLifetimes.get_eh_ecs hal.1 i hi)
          (hb.subread (Read.fieldVariants rfl (List.getElem?_eq_getElem hi) rfl (.base rfl rfl)))
      dsimp only
      split
      · exact ⟨by simp [BC.LftValid], hout⟩
      · exact ⟨hout, hal.2⟩
termination_by sizeOf v
decreasing_by
  all_goals
    remove_invImage_assumptions
    subst_vars
    simp_wf <;> omega

/-- Same-binding partners and the source bounds make the pass preserve lifetime
    validity in ANY source lifetime set, including the frozen-only context of
    outer frames: the rollback views are erasures, which keep validity. -/
theorem Value.snapshot_lives_of_partners
    {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ Γ' : BC.LftCtx} {Α : BC.LftSet}
    {bases : SnapTable} {v : Value} (hD : D.WellFormed)
    (hw : v.WeakWellFormed D Δ)
    (hal : v.AllValidLifetimes Γ')
    (hb : v.SnapshotBounds D Δ Γ Α bases)
    (hp : ∀ P vis ℓ Α_c α τ_f τs, Read v P (.cyclicMutLoan vis ℓ Α_c α τ_f τs) →
      ∃ Q β τ_p_0 τ_p τ_c_0 τ_c c, Read v Q (.cyclicMutBorrow ℓ Α_c β τ_p_0 τ_p τ_c_0 τ_c c) ∧ bases ℓ = c.toBC) :
    v.SnapshotLives Γ' bases where
  cml P vis ℓ Α_c α τ_f τs hr := by
    obtain ⟨Q, β, τ_p_0, τ_p, τ_c_0, τ_c, c, hc, heq⟩ := hp _ _ _ _ _ _ _ hr
    have hbase : (bases ℓ).ValidLifetimes Γ' := by
      rw [heq]
      exact toBC_allLive (hw.read hc).2.2.1 (hal.read hc).2.2.2.2.2.2 rfl
    exact ⟨hbase, (hb.cmlView hr).1.allValidLifetimes Γ' hbase⟩
  rb hr := (hb.rb hr).1.allValidLifetimes Γ' (hal.read hr).2.2.2.2.1
  crb hr := (hb.crb hr).1.allValidLifetimes Γ' (hal.read hr).2.2.2.2.2.1
  erase F x y hx := (hb.erase F x y).allValidLifetimes Γ' hx
  declsWf := hb.decls ▸ hD

/-- The fields of an ADT value have valid lifetimes when the value has. -/
theorem Value.AllValidLifetimes.adt_fields {Γ : BC.LftCtx} {T : String} {n : Nat}
    {cons : Bool} {αs? : Option AdtHeader} {τs : List BC.Ty}
    {vs : List Value} (h : (Value.adt T n cons αs? τs vs ηs ζ φ).AllValidLifetimes Γ) :
    Values.AllValidLifetimes Γ vs := by
  cases αs? with
  | none => exact h.2
  | some αs => exact h.2.2.2.2

/-- The table entries a snapshot of `v` materializes have valid lifetimes when
    `v` has: the bases come with their validity, and the views are erasures. -/
theorem Value.SnapshotBounds.lives
    {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : BC.LftCtx} {Α : BC.LftSet}
    {bases : SnapTable} {v : Value} (hD : D.WellFormed)
    (hb : v.SnapshotBounds D Δ Γ Α bases) :
    v.SnapshotLives Γ bases where
  cml := fun _ _ _ _ _ _ _ hr =>
    ⟨hb.cmlLive _ _ _ _ _ _ _ hr,
      (hb.cmlView hr).1.allValidLifetimes Γ (hb.cmlLive _ _ _ _ _ _ _ hr)⟩
  rb hr := (hb.rb hr).1.allValidLifetimes Γ (hb.live.read hr).2.2.2.2.1
  crb hr := (hb.crb hr).1.allValidLifetimes Γ (hb.live.read hr).2.2.2.2.2.1
  erase F x y hx := (hb.erase F x y).allValidLifetimes Γ hx
  declsWf := hb.decls ▸ hD

/-- The snapshot of a value within its bounds has valid lifetimes. -/
theorem Value.SnapshotBounds.snapshot_allValid
    {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : BC.LftCtx} {Α : BC.LftSet}
    {bases : SnapTable} {v : Value} (hD : D.WellFormed)
    (hb : v.SnapshotBounds D Δ Γ Α bases) (hidden : Bool) (A : BC.LftSet) :
    (v.cyclicSnapshot bases hidden A).AllValidLifetimes Γ :=
  v.cyclicSnapshot_allValid hidden A hb.live (hb.lives hD)

end BorrowCheck.LLBCA

end
