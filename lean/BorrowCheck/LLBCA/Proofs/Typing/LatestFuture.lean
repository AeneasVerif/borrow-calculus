module

public import BorrowCheck.LLBCA.Typing
public import BorrowCheck.LLBCA.Proofs.WellFormed
public import BorrowCheck.LLBCA.Proofs.WeakWellFormed

@[expose] public section

namespace BorrowCheck.LLBCA

open BorrowCheck.BC (LftCtx)

theorem subtypeSequence.snoc {Δ : TyVarCtx} {Γ : LftCtx}
    {Α : BC.LftSet} {τ_f τ' : BC.Value} {τs : List BC.Value}
    (hseq : subtypeSequence D Δ Γ Α τ_f τs)
    (hsub : BC.Subtype D Δ.toBC Γ Α (latestFuture τ_f τs) τ') :
    subtypeSequence D Δ Γ Α τ_f (τs ++ [τ']) := by
  induction τs generalizing τ_f with
  | nil => simpa [subtypeSequence, latestFuture] using hsub
  | cons τ τs ih => exact ⟨hseq.1, ih hseq.2 hsub⟩

theorem BC.Value.AllValidLifetimes.latestFuture
    {Γ : BC.LftCtx} {τ_f : BC.Value} {τs : List BC.Value}
    (hf : BC.Value.AllValidLifetimes Γ τ_f)
    (hs : ∀ τ ∈ τs, BC.Value.AllValidLifetimes Γ τ) :
    BC.Value.AllValidLifetimes Γ (latestFuture τ_f τs) := by
  induction τs generalizing τ_f with
  | nil => exact hf
  | cons τ τs ih =>
      exact ih (hs τ (by simp))
        (fun τ' hτ' => hs τ' (by simp [hτ']))

/-- `latestFuture` of types with valid lifetimes is closed outside its layout
    annotations. -/
theorem latestFuture_LCv {Γ : BC.LftCtx} {τ_f : BC.Value} {τs : List BC.Value}
    (hf : BC.Value.AllValidLifetimes Γ τ_f)
    (hs : ∀ τ ∈ τs, BC.Value.AllValidLifetimes Γ τ) :
    (latestFuture τ_f τs).LCv [] :=
  (BC.Value.AllValidLifetimes.latestFuture hf hs).toLCv

/-- `latestFuture` of well-formed types is well formed. -/
theorem BC.Value.WellFormed.latestFuture {D : BC.DeclCtx} {Δ : TyVarCtx}
    {τ_f : BC.Value} {τs : List BC.Value}
    (hf : τ_f.WellFormed D Δ.toBC)
    (hs : ∀ τ ∈ τs, τ.WellFormed D Δ.toBC) :
    (latestFuture τ_f τs).WellFormed D Δ.toBC := by
  induction τs generalizing τ_f with
  | nil => exact hf
  | cons τ τs ih =>
      exact ih (hs τ (by simp)) (fun τ' hτ' => hs τ' (by simp [hτ']))

/-- `latestFuture` of structurally well-formed types is structurally well formed. -/
theorem BC.Value.WellFormedRec.latestFuture {D : BC.DeclCtx} {Δ : TyVarCtx}
    {τ_f : BC.Value} {τs : List BC.Value}
    (hf : τ_f.WellFormedRec D Δ.toBC)
    (hs : ∀ τ ∈ τs, τ.WellFormedRec D Δ.toBC) :
    (latestFuture τ_f τs).WellFormedRec D Δ.toBC := by
  induction τs generalizing τ_f with
  | nil => exact hf
  | cons τ τs ih =>
      exact ih (hs τ (by simp)) (fun τ' hτ' => hs τ' (by simp [hτ']))

private theorem BC.Values.AllValidLifetimes.of_get {Γ : LftCtx}
    {τs : List BC.Value}
    (h : ∀ i (hi : i < τs.length), τs[i].AllValidLifetimes Γ) :
    BC.Values.AllValidLifetimes Γ τs := by
  induction τs with
  | nil => trivial
  | cons τ τs ih =>
      exact ⟨by
          convert h 0 (by simp) using 1
          simp only [List.getElem_cons_zero],
        ih (fun i hi => by
          convert h (i + 1)
            (by simpa using Nat.succ_lt_succ hi) using 1
          simp only [List.getElem_cons_succ])⟩

/-- Conversion preserves liveness for structurally well-formed values.
    Weak WF supplies cons/list consistency throughout recursive conversion,
    excluding malformed nested ADTs as well as malformed roots. -/
theorem toBC_allLive {D : BC.DeclCtx} {Δ : TyVarCtx}
    {Γ : LftCtx} {v : Value} {τ_v : BC.Value}
    (hwf : v.WeakWellFormed D Δ)
    (hal : Value.AllValidLifetimes Γ v) (h : v.toBC = τ_v) :
    τ_v.AllValidLifetimes Γ := by
  subst τ_v
  induction hsize : sizeOf v using Nat.strong_induction_on generalizing v with
  | h n ih =>
      cases v with
      | lit q lv =>
          cases q with
          | none => simp only [Value.toBC, BC.Value.AllValidLifetimes]
          | some tag =>
              obtain ⟨s, vis⟩ := tag
              cases vis with
              | false => simp only [Value.toBC, BC.Value.AllValidLifetimes]
              | true => simp only [Value.toBC, BC.Value.AllValidLifetimes]
      | ifThenElse s b v τ_i_0 τ =>
          have hv := ih (sizeOf v) (by simp at hsize; omega) hwf.1 hal.1 rfl
          cases b with
          | false =>
              simp only [Value.toBC, Bool.false_eq_true, ↓reduceIte, BC.Value.AllValidLifetimes]
              exact ⟨hal.2.2, hv⟩
          | true =>
              simp only [Value.toBC, ↓reduceIte, BC.Value.AllValidLifetimes]
              exact ⟨hv, hal.2.2⟩
      | var name inner => simp only [Value.toBC, BC.Value.AllValidLifetimes]
      | fnPtr f τs τ_fn τ_fn_0 => simpa only [Value.toBC] using hal.2.1
      | tuple vs =>
          simp only [Value.toBC, BC.Value.AllValidLifetimes]
          apply BC.Values.AllValidLifetimes.of_get
          intro i hi
          have hi' : i < vs.length := by simpa only [List.length_map] using hi
          have hv := ih (sizeOf vs[i]) (by
            have hlt := Value.getElem_size_lt vs i hi'
            omega) (Values.WeakWellFormed.mem hwf (List.getElem_mem hi'))
            (Values.AllValidLifetimes.get hal i hi') rfl
          exact (List.getElem_map Value.toBC (h := hi)).symm ▸ hv
      | mutLoan vis ℓ α₀ α τ_f τs =>
          have hfuture := BC.Value.AllValidLifetimes.latestFuture hal.2.2.1 hal.2.2.2
          cases vis with
          | false => simpa only [Value.toBC] using hfuture
          | true =>
              simp only [Value.toBC, BC.Value.AllValidLifetimes]
              exact ⟨hal.2.1, hfuture⟩
      | mutBorrow ℓ α₀ α τ_p_0 τ_p inner =>
          have hv := ih (sizeOf inner) (by
            simp only [Value.mutBorrow.sizeOf_spec] at hsize
            omega) hwf.2.1 hal.2.2.2.2 rfl
          simp only [Value.toBC, BC.Value.AllValidLifetimes, validOrBound_coe]
          exact ⟨hal.2.1, hal.2.2.2.1, hv⟩
      | deadMutBorrow α τ_p_0 τ_p τ_c_0 τ_c =>
          simp only [Value.toBC, BC.Value.AllValidLifetimes, validOrBound_coe]
          exact ⟨hal.1, hal.2.2.1, hal.2.2.2.2⟩
      | cyclicMutLoan vis ℓ Α_c α τ_f τs =>
          have hfuture := BC.Value.AllValidLifetimes.latestFuture hal.2.2.1 hal.2.2.2
          cases vis with
          | false => simpa only [Value.toBC] using hfuture
          | true =>
              simp only [Value.toBC, BC.Value.AllValidLifetimes, validOrBound_coe]
              exact ⟨hal.1, hfuture⟩
      | cyclicMutBorrow ℓ Α_c α τ_p_0 τ_p τ_c_0 τ_c inner =>
          simp only [Value.toBC, BC.Value.AllValidLifetimes, validOrBound_coe]
          exact ⟨hal.1, hal.2.2.2.1, hal.2.2.2.2.2.1⟩
      | virtualMutLoan α₀ α inner τ_f τs =>
          simp only [Value.toBC, BC.Value.AllValidLifetimes]
          exact ⟨hal.2.1,
            BC.Value.AllValidLifetimes.latestFuture hal.2.2.2.1 hal.2.2.2.2⟩
      | fakeMutLoan α inner =>
          have hv := ih (v := inner) (sizeOf inner) (by
            simp only [Value.fakeMutLoan.sizeOf_spec] at hsize
            omega) hwf hal.2 rfl
          simp only [Value.toBC, BC.Value.AllValidLifetimes, validOrBound_coe]
          exact ⟨hal.1, hv⟩
      | shrLoan vis ℓ α inner =>
          have hv := ih (v := inner) (sizeOf inner) (by
            simp only [Value.shrLoan.sizeOf_spec] at hsize
            omega) hwf hal.2 rfl
          cases vis with
          | false => simpa only [Value.toBC] using hv
          | true =>
              simp only [Value.toBC, BC.Value.AllValidLifetimes, validOrBound_coe]
              exact ⟨hal.1, hv⟩
      | shrBorrow ℓ α₀ τ₀ α τ =>
          simp only [Value.toBC, BC.Value.AllValidLifetimes, validOrBound_coe]
          exact ⟨hal.2.2.1, hal.2.2.2⟩
      | resLoan res ℓ α₀ α τ_p inner vis β₀ β τ_f τs =>
          obtain ⟨ha₀, ha, hb₀, hb, hc, hp, hf, hs⟩ := hal
          have hfuture := BC.Value.AllValidLifetimes.latestFuture hf hs
          cases res with
          | false =>
              cases vis with
              | false => simpa only [Value.toBC] using hfuture
              | true =>
                  simp only [Value.toBC, BC.Value.AllValidLifetimes, validOrBound_coe]
                  exact ⟨hb, hfuture⟩
          | true =>
              have hcurrent := ih (sizeOf inner) (by
                simp only [Value.resLoan.sizeOf_spec] at hsize
                omega) hwf.1 hc rfl
              simp only [Value.toBC, BC.Value.AllValidLifetimes, validOrBound_coe]
              exact ⟨ha, hb, hp, hcurrent, hfuture⟩
      | resBorrow res_b ℓ α₀ α τ_p τs β₀ β τ_f_0 τ_f =>
          obtain ⟨ha₀, ha, hb₀, hb, hp, _, hf, hs⟩ := hal
          cases res_b with
          | false =>
              simp only [Value.toBC, BC.Value.AllValidLifetimes, validOrBound_coe]
              exact ⟨hb, hf, BC.Value.AllValidLifetimes.latestFuture hp hs⟩
          | true =>
              simp only [Value.toBC, BC.Value.AllValidLifetimes, validOrBound_coe]
              exact ⟨ha, hb, BC.Value.AllValidLifetimes.latestFuture hp hs, hf⟩
      | activatedResLoan =>
          simp only [Value.toBC, BC.Value.AllValidLifetimes, validOrBound_coe]
          exact ⟨hal.1, hal.2.1, hal.2.2.2⟩
      | activatedResBorrow =>
          simp only [Value.toBC, BC.Value.AllValidLifetimes, validOrBound_coe]
          exact ⟨hal.1, hal.2.1, hal.2.2.2⟩
      | cyclicResLoan vis ℓ Α_c β₀ β τ_f τs v_c =>
          have hfuture :=
            BC.Value.AllValidLifetimes.latestFuture hal.2.2.2.2.1 hal.2.2.2.2.2
          cases vis with
          | false => simpa only [Value.toBC] using hfuture
          | true =>
              simp only [Value.toBC, BC.Value.AllValidLifetimes]
              exact ⟨hal.2.1, hfuture⟩
      | cyclicResBorrow =>
          simp only [Value.toBC, BC.Value.AllValidLifetimes, validOrBound_coe]
          exact ⟨hal.2.1, hal.2.2.2.2.1,
            BC.Value.AllValidLifetimes.latestFuture hal.2.2.2.2.2.1 hal.2.2.2.2.2.2⟩
      | deadShrBorrow α τ₀ τ =>
          simp only [Value.toBC, BC.Value.AllValidLifetimes, validOrBound_coe]
          exact ⟨hal.1, hal.2.2⟩
      | box inner =>
          simp only [Value.toBC, BC.Value.AllValidLifetimes]
          exact ih (sizeOf inner) (by
            simp only [Value.box.sizeOf_spec] at hsize
            omega) hwf hal rfl
      | adt T index cons αs τs vs =>
          cases cons with
          | false =>
              cases αs with
              | none =>
                  obtain ⟨T_d, hd, hshape, _⟩ := hwf.1
                  simp at hshape
              | some αs =>
                  simp only [Value.toBC, BC.Value.AllValidLifetimes]
                  refine ⟨fun α hα => ?_, BC.Values.AllValidLifetimes.of_get
                    (fun i hi => hal.2.1 _ (List.getElem_mem hi))⟩
                  simp only [List.bind_eq_flatMap, List.mem_flatMap, List.pure_def,
                    List.mem_singleton] at hα
                  obtain ⟨a, ha, rfl⟩ := hα
                  have h := hal.1 a ha
                  cases a with
                  | none => exact h
                  | some a => exact h
          | true =>
              have hvs : Values.AllValidLifetimes Γ vs := by
                cases αs with
                | none => exact hal
                | some αs => exact hal.2.2
              simp only [Value.toBC, BC.Value.AllValidLifetimes]
              apply BC.Values.AllValidLifetimes.of_get
              intro i hi
              have hi' : i < vs.length := by simpa only [List.length_map] using hi
              have hv := ih (sizeOf vs[i]) (by
                have hlt := Values.getElem_sizeOf_lt vs i hi'
                simp only [Value.adt.sizeOf_spec] at hsize
                omega) (Values.WeakWellFormed.mem hwf.2.1 (List.getElem_mem hi'))
                (Values.AllValidLifetimes.get hvs i hi') rfl
              exact (List.getElem_map Value.toBC (h := hi)).symm ▸ hv
      | bot inner τ => simp only [Value.toBC, BC.Value.AllValidLifetimes]

end BorrowCheck.LLBCA

end
