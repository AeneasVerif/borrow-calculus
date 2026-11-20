module

public import BorrowCheck.LLBCA.Proofs.Typing.ActRealizedDefs269
public import BorrowCheck.LLBCA.Proofs.Expand
public import BorrowCheck.LLBCA.Proofs.Sim.Reorg.EndLifetimes.Core.Lift
public import BorrowCheck.LLBCA.Proofs.Typing.Strictify
public import BorrowCheck.BC.Proofs.HR.LCv
public import BorrowCheck.Tactics.Termination

/-!
# The spine view: commutations (round m275B)

`reports/bc3-wB-m275.md`. The node facts of `act_realized` compare the child's spine view
`Value.spineView_m275B` (`Typing/ActRealizedDefs269.lean`). The kit's transports
(`Typing/ActRealizedKit257.lean`) read the `toBC` commutations of lifetime renaming, switch
expansion, the closing `Value.EndLifetimes` and the strict view; these are their spine-view twins:

* `Value.spineView_substLifetimes_m275B`;
* `Value.spineView_expand_m275B` (under guard agreement), `Value.spineView_LCv_m275B`;
* `Value.EndLifetimes.spineView_clean_m275B`;
* `Value.strictView_spineView_m275B`.
-/

@[expose] public section

namespace BorrowCheck.LLBCA
open BorrowCheck

/-! ## Renaming -/

theorem latestFuture_substLifetimes_m275B (σ : Lifetime → Lifetime) (τ_f : BC.Ty)
    (τs : List BC.Ty) :
    latestFuture (τ_f.substLifetimes σ) (τs.map (BC.Ty.substLifetimes σ)) =
      (latestFuture τ_f τs).substLifetimes σ := by
  induction τs generalizing τ_f with
  | nil => rfl
  | cons τ τs ih => simpa [latestFuture] using ih τ

/-- Renaming commutes with the embedding of a list of LLBCα lifetimes (copy of the private
    `listOfOpt_map_rename` of `Sim/Reorg/Substitution.lean`). -/
theorem listOfOpt_map_rename_m275B (σ : Lifetime → Lifetime) (l : List (Option Lifetime)) :
    (l.map (Option.map σ)).flatMap (fun a => [BC.LftVar.ofOpt a]) =
      (l.flatMap fun a => [BC.LftVar.ofOpt a]).map (Option.map (BC.LftVar.rename σ)) := by
  induction l with
  | nil => rfl
  | cons a l ih => simpa using ih

/-- **The spine view commutes with a lifetime renaming** (twin of `Value.toBC_substLifetimes`). -/
theorem Value.spineView_substLifetimes_m275B (σ : Lifetime → Lifetime) (v : Value) :
    (v.substLifetimes σ).spineView_m275B = v.spineView_m275B.substLifetimes σ := by
  induction hsize : sizeOf v using Nat.strong_induction_on generalizing v with
  | h n ih =>
      cases v with
      | ifThenElse s b inner τ_i_0 τ =>
          have hi := ih (sizeOf inner) (by simp at hsize; omega) inner rfl
          cases b with
          | false =>
              simp only [Value.substLifetimes, Value.spineView_m275B, Bool.false_eq_true,
                if_false, BC.Ty.substLifetimes, hi]
          | true =>
              simp only [Value.substLifetimes, Value.spineView_m275B, if_true,
                BC.Ty.substLifetimes, hi]
      | resLoan res ℓ a₀ α p c vis b₀ β f ts =>
          cases res with
          | false =>
              cases vis with
              | false => simp only [Value.substLifetimes, Value.spineView_m275B,
                  latestFuture_substLifetimes_m275B]
              | true =>
                  simp only [Value.substLifetimes, BC.LftVar.monadLift_eq_ofOpt,
                    BC.LftVar.map_rename_ofOpt, Value.spineView_m275B, BC.Ty.substLifetimes,
                    latestFuture_substLifetimes_m275B]
          | true =>
              have hc := ih (sizeOf c) (by simp at hsize; omega) c rfl
              simp only [Value.substLifetimes, BC.LftVar.monadLift_eq_ofOpt,
                BC.LftVar.map_rename_ofOpt, Value.spineView_m275B, BC.Ty.substLifetimes,
                latestFuture_substLifetimes_m275B, hc]
      | resBorrow res =>
          cases res with
          | false =>
              simp only [Value.substLifetimes, BC.LftVar.monadLift_eq_ofOpt,
                BC.LftVar.map_rename_ofOpt, Value.spineView_m275B, BC.Ty.substLifetimes,
                latestFuture_substLifetimes_m275B]
          | true =>
              simp only [Value.substLifetimes, BC.LftVar.monadLift_eq_ofOpt,
                BC.LftVar.map_rename_ofOpt, BC.LftVar.rename, Value.spineView_m275B,
                BC.Ty.substLifetimes, latestFuture_substLifetimes_m275B, Option.map_some]
      | activatedResLoan =>
          simp only [Value.substLifetimes, BC.LftVar.monadLift_eq_ofOpt,
            BC.LftVar.map_rename_ofOpt, Value.spineView_m275B, BC.Ty.substLifetimes, List.map_nil]
      | activatedResBorrow =>
          simp only [Value.substLifetimes, BC.LftVar.monadLift_eq_ofOpt,
            BC.LftVar.map_rename_ofOpt, Value.spineView_m275B, BC.Ty.substLifetimes]
      | cyclicResLoan vis =>
          cases vis with
          | false | true =>
              simp only [Value.substLifetimes, BC.LftVar.rename, Value.spineView_m275B,
                BC.Ty.substLifetimes, latestFuture_substLifetimes_m275B, Option.map_some]
      | cyclicResBorrow =>
          simp only [Value.substLifetimes, BC.LftVar.monadLift_eq_ofOpt,
            BC.LftVar.map_rename_ofOpt, Value.spineView_m275B, BC.Ty.substLifetimes,
            latestFuture_substLifetimes_m275B]
      | lit q lv =>
          cases q with
          | none =>
              cases lv with
              | mk transparent lit =>
                  cases transparent with
                  | false | true =>
                      simp [Value.substLifetimes, Value.spineView_m275B, Literal.toBC,
                        BC.Ty.substLifetimes]
          | some tag =>
              obtain ⟨s, vis⟩ := tag
              cases lv with
              | mk transparent lit =>
                  cases vis with
                  | false =>
                      cases transparent with
                      | false | true =>
                          simp [Value.substLifetimes, Value.spineView_m275B, Literal.toBC,
                            BC.Ty.substLifetimes]
                  | true =>
                      cases transparent with
                      | false | true =>
                          simp [Value.substLifetimes, Value.spineView_m275B, Literal.toBC,
                            BC.Ty.substLifetimes]
      | fnPtr f τs τ_fn τ_fn_0 =>
          simp only [Value.substLifetimes, Value.spineView_m275B]
      | var name inner =>
          simp only [Value.substLifetimes, Value.spineView_m275B, BC.Ty.substLifetimes]
      | tuple vs =>
          simp only [Value.substLifetimes, Value.spineView_m275B, BC.Ty.substLifetimes,
            BC.Ty.tuple.injEq, List.map_map]
          apply List.map_congr_left
          intro inner hmem
          exact ih (sizeOf inner) (by
            have hlt := List.sizeOf_lt_of_mem hmem
            simp only [Value.tuple.sizeOf_spec] at hsize
            omega) inner rfl
      | mutLoan vis ℓ α₀ α τ_f τs =>
          cases vis with
          | false =>
              simp only [Value.substLifetimes, Value.spineView_m275B,
                latestFuture_substLifetimes_m275B]
          | true =>
              simp only [Value.substLifetimes, BC.LftVar.map_rename_ofOpt, Value.spineView_m275B,
                BC.Ty.substLifetimes, Option.map_some, latestFuture_substLifetimes_m275B]
      | mutBorrow ℓ α₀ α τ_p_0 τ_p inner =>
          have hi := ih (sizeOf inner) (by
            simp only [Value.mutBorrow.sizeOf_spec] at hsize
            omega) inner rfl
          simp only [Value.substLifetimes, BC.LftVar.monadLift_eq_ofOpt,
            BC.LftVar.map_rename_ofOpt, Value.spineView_m275B, BC.Ty.substLifetimes, hi]
      | deadMutBorrow α τ_p_0 τ_p τ_c_0 τ_c ov =>
          cases ov with
          | none => simp only [Value.substLifetimes, Value.spineView_m275B, BC.Ty.substLifetimes,
              List.map_nil]
          | some w => simp only [Value.substLifetimes, Value.spineView_m275B,
              BC.Ty.substLifetimes, List.map_nil]
      | cyclicMutLoan vis ℓ Α_c α τ_f τs =>
          cases vis with
          | false =>
              simp only [Value.substLifetimes, Value.spineView_m275B,
                latestFuture_substLifetimes_m275B]
          | true =>
              simp only [Value.substLifetimes, BC.LftVar.monadLift_eq_ofOpt,
                BC.LftVar.map_rename_ofOpt, Value.spineView_m275B, BC.Ty.substLifetimes,
                latestFuture_substLifetimes_m275B]
      | cyclicMutBorrow ℓ Α_c α τ_p_0 τ_p τ_c_0 τ_c inner =>
          simp only [Value.substLifetimes, Value.spineView_m275B, BC.Ty.substLifetimes,
            List.map_nil]
      | pinnedMutBorrow ℓ α₀ β_c τ_p_0 τ_p τ_c inner =>
          simp only [Value.substLifetimes, Value.spineView_m275B, BC.Ty.substLifetimes,
            List.map_nil]
      | virtualMutLoan α₀ α inner τ_f τs =>
          simp only [Value.substLifetimes, BC.LftVar.rename, Value.spineView_m275B,
            BC.Ty.substLifetimes, Option.map_some, List.map_nil]
      | fakeMutLoan α inner =>
          have hi := ih (sizeOf inner) (by
            simp only [Value.fakeMutLoan.sizeOf_spec] at hsize
            omega) inner rfl
          simp only [Value.substLifetimes, BC.LftVar.monadLift_eq_ofOpt,
            BC.LftVar.map_rename_ofOpt, Value.spineView_m275B, BC.Ty.substLifetimes, hi]
      | shrLoan vis ℓ α inner =>
          have hi := ih (sizeOf inner) (by
            simp only [Value.shrLoan.sizeOf_spec] at hsize
            omega) inner rfl
          cases vis with
          | false => simp only [Value.substLifetimes, Value.spineView_m275B, hi]
          | true => simp only [Value.substLifetimes, BC.LftVar.monadLift_eq_ofOpt,
              BC.LftVar.map_rename_ofOpt, Value.spineView_m275B, BC.Ty.substLifetimes, hi]
      | shrBorrow ℓ α₀ τ₀ α τ =>
          simp only [Value.substLifetimes, BC.LftVar.monadLift_eq_ofOpt,
            BC.LftVar.map_rename_ofOpt, Value.spineView_m275B, BC.Ty.substLifetimes]
      | deadShrBorrow α τ₀ τ ov =>
          cases ov with
          | none => simp only [Value.substLifetimes, BC.LftVar.monadLift_eq_ofOpt,
              BC.LftVar.map_rename_ofOpt, Value.spineView_m275B, BC.Ty.substLifetimes]
          | some w => simp only [Value.substLifetimes, BC.LftVar.monadLift_eq_ofOpt,
              BC.LftVar.map_rename_ofOpt, Value.spineView_m275B, BC.Ty.substLifetimes]
      | box inner =>
          have hi := ih (sizeOf inner) (by
            simp only [Value.box.sizeOf_spec] at hsize
            omega) inner rfl
          simp only [Value.substLifetimes, Value.spineView_m275B, BC.Ty.substLifetimes, hi]
      | adt T index flag αs τs vs =>
          cases flag with
          | false =>
              cases αs with
              | none =>
                  simp only [Value.substLifetimes, Option.map_none, Value.spineView_m275B,
                    BC.Ty.substLifetimes, List.map_nil]
              | some hdr =>
                  obtain ⟨lfts, θ₀⟩ := hdr
                  simp [Value.substLifetimes, Value.spineView_m275B, BC.Ty.substLifetimes,
                    listOfOpt_map_rename_m275B]
          | true =>
              simp only [Value.substLifetimes, Value.spineView_m275B, BC.Ty.substLifetimes,
                BC.Ty.cons.injEq, true_and, List.map_map]
              apply List.map_congr_left
              intro inner hmem
              exact ih (sizeOf inner) (by
                have hlt := List.sizeOf_lt_of_mem hmem
                simp only [Value.adt.sizeOf_spec] at hsize
                omega) inner rfl
      | bot inner τ =>
          cases inner with
          | none => simp only [Value.substLifetimes, Value.spineView_m275B, BC.Ty.substLifetimes]
          | some inner =>
              simp only [Value.substLifetimes, Value.spineView_m275B, BC.Ty.substLifetimes]

/-! ## Switch expansion -/

/-- **Under guard agreement, the spine view commutes with the switch simplification** (twin of
    `Value.toBC_expand`). -/
theorem Value.spineView_expand_m275B (s : SymbolicId) (c : Bool) (v : Value)
    (h : v.GuardsAgree s c) :
    (v.expandFn s c).spineView_m275B = v.spineView_m275B.expandFn s c := by
  revert h
  apply Value.rec
    (motive_1 := fun v => v.GuardsAgree s c →
      (v.expandFn s c).spineView_m275B = v.spineView_m275B.expandFn s c)
    (motive_2 := fun vs => ∀ v ∈ vs, v.GuardsAgree s c →
      (v.expandFn s c).spineView_m275B = v.spineView_m275B.expandFn s c)
    (motive_3 := fun _ => True)
    (t := v)
  case lit =>
    intro q lv _
    rcases q with _ | ⟨t, vis⟩
    · simp only [Value.expandFn, Value.spineView_m275B, BC.Ty.expandFn]
    · cases vis with
      | false => simp only [Value.expandFn, Value.spineView_m275B, BC.Ty.expandFn]
      | true => simp only [Value.expandFn, Value.spineView_m275B, BC.Ty.expandFn]
  case var | cyclicMutBorrow | pinnedMutBorrow | shrBorrow | activatedResBorrow
      | activatedResLoan =>
    intros
    simp only [Value.expandFn, Value.spineView_m275B, BC.Ty.expandFn]
  case fnPtr =>
    intros
    simp only [Value.expandFn, Value.spineView_m275B]
  case cyclicResBorrow =>
    intros
    simp only [Value.expandFn, Value.spineView_m275B, BC.Ty.expandFn, latestFuture_map]
  case deadMutBorrow =>
    intro α p₀ p c₀ c ov _ _
    cases ov with
    | none => simp only [Value.expandFn, Value.spineView_m275B, BC.Ty.expandFn]
    | some v => simp only [Value.expandFn, Value.spineView_m275B, BC.Ty.expandFn]
  case deadShrBorrow =>
    intro α τ₀ τ ov _ _
    cases ov with
    | none => simp only [Value.expandFn, Value.spineView_m275B, BC.Ty.expandFn]
    | some v => simp only [Value.expandFn, Value.spineView_m275B, BC.Ty.expandFn]
  case bot =>
    intro ov τ _ _
    cases ov with
    | none => simp only [Value.expandFn, Value.spineView_m275B, BC.Ty.expandFn]
    | some v => simp only [Value.expandFn, Value.spineView_m275B, BC.Ty.expandFn]
  case tuple =>
    intro vs ih h
    simp only [Value.expandFn, Value.spineView_m275B, BC.Ty.expandFn, List.map_map]
    congr 1
    apply List.map_congr_left
    intro v hv
    obtain ⟨i, hi⟩ := List.mem_iff_getElem?.mp hv
    exact ih v hv (fun hr => h (.fieldTuple rfl hi rfl hr))
  case mutLoan =>
    intro vis ℓ α₀ α f ts _
    cases vis with
    | false => simp only [Value.expandFn, Value.spineView_m275B, latestFuture_map]
    | true =>
        simp only [Value.expandFn, Value.spineView_m275B, BC.Ty.expandFn, latestFuture_map]
  case cyclicMutLoan =>
    intro vis ℓ _ α f ts _
    cases vis with
    | false => simp only [Value.expandFn, Value.spineView_m275B, latestFuture_map]
    | true =>
        simp only [Value.expandFn, Value.spineView_m275B, BC.Ty.expandFn, latestFuture_map]
  case mutBorrow =>
    intro ℓ α₀ α p₀ p v ih h
    simp only [Value.expandFn, Value.spineView_m275B, BC.Ty.expandFn,
      ih (fun hr => h (.derefMutBorrow rfl rfl hr))]
  case virtualMutLoan =>
    intro α₀ α v f ts ih _
    simp only [Value.expandFn, Value.spineView_m275B, BC.Ty.expandFn]
  case fakeMutLoan =>
    intro α v ih h
    simp only [Value.expandFn, Value.spineView_m275B, BC.Ty.expandFn,
      ih (fun hr => h (.fakeMutLoan rfl rfl hr))]
  case shrLoan =>
    intro vis ℓ α v ih h
    have hv := ih (fun hr => h (.shrLoan rfl rfl hr))
    cases vis with
    | false => simp only [Value.expandFn, Value.spineView_m275B, hv]
    | true => simp only [Value.expandFn, Value.spineView_m275B, BC.Ty.expandFn, hv]
  case resBorrow =>
    intro res ℓ α₀ α p ts β₀ β f₀ f _
    cases res with
    | false =>
        simp only [Value.expandFn, Value.spineView_m275B, BC.Ty.expandFn, latestFuture_map]
    | true =>
        simp only [Value.expandFn, Value.spineView_m275B, BC.Ty.expandFn, latestFuture_map]
  case resLoan =>
    intro res ℓ α₀ α p v vis β₀ β f ts ih h
    have hv := ih (fun hr => h (.resLoan rfl rfl hr))
    cases res with
    | true =>
        simp only [Value.expandFn, Value.spineView_m275B, BC.Ty.expandFn, latestFuture_map, hv]
    | false =>
        cases vis with
        | false => simp only [Value.expandFn, Value.spineView_m275B, latestFuture_map]
        | true =>
            simp only [Value.expandFn, Value.spineView_m275B, BC.Ty.expandFn, latestFuture_map]
  case cyclicResLoan =>
    intro vis ℓ _ β₀ β f ts v ih _
    cases vis with
    | false => simp only [Value.expandFn, Value.spineView_m275B, latestFuture_map]
    | true =>
        simp only [Value.expandFn, Value.spineView_m275B, BC.Ty.expandFn, latestFuture_map]
  case box =>
    intro v ih h
    simp only [Value.expandFn, Value.spineView_m275B, BC.Ty.expandFn,
      ih (fun hr => h (.derefBox rfl rfl hr))]
  case adt =>
    intro T n cons αs ts vs ηs ζ φ ih h
    cases cons with
    | true =>
        simp only [Value.expandFn, Value.spineView_m275B, BC.Ty.expandFn, List.map_map,
          ↓reduceIte]
        congr 1
        apply List.map_congr_left
        intro v hv
        obtain ⟨i, hi⟩ := List.mem_iff_getElem?.mp hv
        exact ih v hv (fun hr => h (.fieldAdt rfl hi rfl hr))
    | false =>
        cases αs with
        | none =>
            simp only [Value.expandFn, Value.spineView_m275B, BC.Ty.expandFn,
              Bool.false_eq_true, ↓reduceIte, Option.map_none]
        | some hd =>
            obtain ⟨αs, θ₀⟩ := hd
            simp only [Value.expandFn, Value.spineView_m275B, BC.Ty.expandFn,
              Bool.false_eq_true, ↓reduceIte, Option.map_some]
  case ifThenElse =>
    intro s' b' v τ_i_0 τ ih h
    have hv := ih (fun hr => h (.ifThenElse rfl rfl hr))
    by_cases he : s = s'
    · subst s'
      have hb : b' = c := h (.base rfl rfl)
      subst b'
      cases c with
      | false =>
          simp only [Value.expandFn, Value.spineView_m275B, BC.Ty.expandFn, ↓reduceIte,
            Bool.false_eq_true, hv]
      | true => simp only [Value.expandFn, Value.spineView_m275B, BC.Ty.expandFn, ↓reduceIte, hv]
    · cases b' with
      | false =>
          simp only [Value.expandFn, Value.spineView_m275B, BC.Ty.expandFn, he, ↓reduceIte,
            Bool.false_eq_true, hv]
      | true =>
          simp only [Value.expandFn, Value.spineView_m275B, BC.Ty.expandFn, he, ↓reduceIte, hv]
  case nil =>
    intro v hv
    cases hv
  case cons =>
    intro v vs ih iht w hw
    rcases List.mem_cons.mp hw with rfl | hw
    · exact ih
    · exact iht w hw
  case none => trivial
  case some => intros; trivial


/-- The spine view is locally closed outside the layout annotations when the BC view is. -/
theorem Value.spineView_LCv_m275B {A : List Nat} :
    ∀ (v : Value), v.toBC.LCv A → v.spineView_m275B.LCv A
  | .tuple vs, h => by
      simp only [Value.toBC, BC.Ty.LCv, BC.Tys.LCv_iff, List.mem_map] at h
      simp only [Value.spineView_m275B, BC.Ty.LCv, BC.Tys.LCv_iff, List.mem_map]
      rintro _ ⟨w, hw, rfl⟩
      have : sizeOf w < sizeOf vs := List.sizeOf_lt_of_mem hw
      exact Value.spineView_LCv_m275B w (h _ ⟨w, hw, rfl⟩)
  | .adt T n true hd τs vs ηs ζ φ, h => by
      simp only [Value.toBC, BC.Ty.LCv, BC.Tys.LCv_iff, List.mem_map] at h
      simp only [Value.spineView_m275B, BC.Ty.LCv, BC.Tys.LCv_iff, List.mem_map]
      rintro _ ⟨w, hw, rfl⟩
      have : sizeOf w < sizeOf vs := List.sizeOf_lt_of_mem hw
      exact Value.spineView_LCv_m275B w (h _ ⟨w, hw, rfl⟩)
  | .adt T n false hd τs vs ηs ζ φ, h => by
      cases hd with
      | none => simpa only [Value.toBC, Value.spineView_m275B] using h
      | some hd =>
          obtain ⟨αs, θ₀⟩ := hd
          simpa only [Value.toBC, Value.spineView_m275B] using h
  | .mutBorrow ℓ α₀ α τ_p_0 τ_p v, h => by
      simp only [Value.toBC, BC.Ty.LCv] at h
      simp only [Value.spineView_m275B, BC.Ty.LCv]
      exact ⟨h.1, h.2.1, Value.spineView_LCv_m275B v h.2.2⟩
  | .deadMutBorrow α τ_p_0 τ_p τ_c_0 τ_c o, h => by
      simp only [Value.spineView_m275B, BC.Ty.LCv]
  | .virtualMutLoan α₀ α v τ_f τs, h => by
      simp only [Value.toBC, BC.Ty.LCv] at h
      simp only [Value.spineView_m275B, BC.Ty.LCv]
      exact ⟨h.1, trivial⟩
  | .fakeMutLoan α v, h => by
      simp only [Value.toBC, BC.Ty.LCv] at h
      simp only [Value.spineView_m275B, BC.Ty.LCv]
      exact ⟨h.1, Value.spineView_LCv_m275B v h.2⟩
  | .shrLoan vis ℓ α v, h => by
      cases vis with
      | true =>
          simp only [Value.toBC, BC.Ty.LCv] at h
          simp only [Value.spineView_m275B, BC.Ty.LCv]
          exact ⟨h.1, Value.spineView_LCv_m275B v h.2⟩
      | false =>
          simp only [Value.toBC] at h
          simp only [Value.spineView_m275B]
          exact Value.spineView_LCv_m275B v h
  | .resLoan res ℓ α₀ α τ_p v vis β₀ β τ_f τs, h => by
      cases res with
      | true =>
          simp only [Value.toBC, BC.Ty.LCv] at h
          simp only [Value.spineView_m275B, BC.Ty.LCv]
          exact ⟨h.1, h.2.1, Value.spineView_LCv_m275B v h.2.2.1, h.2.2.2⟩
      | false =>
          cases vis with
          | true => simpa only [Value.spineView_m275B, Value.toBC] using h
          | false => simpa only [Value.spineView_m275B, Value.toBC] using h
  | .box v, h => by
      simp only [Value.toBC, BC.Ty.LCv] at h
      simp only [Value.spineView_m275B, BC.Ty.LCv]
      exact Value.spineView_LCv_m275B v h
  | .ifThenElse s b v τ_i_0 τ, h => by
      cases b with
      | true =>
          simp only [Value.toBC, if_true, BC.Ty.LCv] at h
          simp only [Value.spineView_m275B, if_true, BC.Ty.LCv]
          exact ⟨Value.spineView_LCv_m275B v h.1, h.2⟩
      | false =>
          simp only [Value.toBC, Bool.false_eq_true, if_false, BC.Ty.LCv] at h
          simp only [Value.spineView_m275B, Bool.false_eq_true, if_false, BC.Ty.LCv]
          exact ⟨h.1, Value.spineView_LCv_m275B v h.2⟩
  | .lit q lv, h => by
      rcases q with _ | ⟨s, _ | _⟩
      · simpa only [Value.spineView_m275B, Value.toBC] using h
      · simpa only [Value.spineView_m275B, Value.toBC] using h
      · simpa only [Value.spineView_m275B, Value.toBC] using h
  | .var name v, h => by simpa only [Value.spineView_m275B, Value.toBC] using h
  | .mutLoan vis ℓ α₀ α τ_f τs, h => by
      cases vis with
      | true => simpa only [Value.spineView_m275B, Value.toBC] using h
      | false => simpa only [Value.spineView_m275B, Value.toBC] using h
  | .cyclicMutLoan vis ℓ Α α τ_f τs, h => by
      cases vis with
      | true => simpa only [Value.spineView_m275B, Value.toBC] using h
      | false => simpa only [Value.spineView_m275B, Value.toBC] using h
  | .cyclicMutBorrow .., h => by simp only [Value.spineView_m275B, BC.Ty.LCv]
  | .pinnedMutBorrow .., h => by simp only [Value.spineView_m275B, BC.Ty.LCv]
  | .shrBorrow .., h => by simpa only [Value.spineView_m275B, Value.toBC] using h
  | .deadShrBorrow .., h => by simpa only [Value.spineView_m275B, Value.toBC] using h
  | .resBorrow res ℓ α₀ α τ_p τs β₀ β τ_f_0 τ_f, h => by
      cases res with
      | true => simpa only [Value.spineView_m275B, Value.toBC] using h
      | false => simpa only [Value.spineView_m275B, Value.toBC] using h
  | .activatedResBorrow .., h => by simpa only [Value.spineView_m275B, Value.toBC] using h
  | .cyclicResBorrow .., h => by simpa only [Value.spineView_m275B, Value.toBC] using h
  | .activatedResLoan .., h => by
      simp only [Value.toBC, BC.Ty.LCv] at h
      simp only [Value.spineView_m275B, BC.Ty.LCv]
      exact ⟨h.1, h.2.1, trivial, h.2.2.2⟩
  | .cyclicResLoan vis ℓ Α β₀ β τ_f τs v, h => by
      cases vis with
      | true => simpa only [Value.spineView_m275B, Value.toBC] using h
      | false => simpa only [Value.spineView_m275B, Value.toBC] using h
  | .bot o τ, h => by simpa only [Value.spineView_m275B, Value.toBC] using h
  | .fnPtr .., h => by simpa only [Value.spineView_m275B, Value.toBC] using h
termination_by v => sizeOf v
decreasing_by
  all_goals simp_wf
  all_goals omega

/-! ## The strict view -/

/-- Local copy of the private `strictView_list_map` (`Typing/Strictify.lean`). -/
theorem strictView_list_map_m275B (vs : List Value) :
    Values.strictView vs = vs.map Value.strictView := by
  induction vs with
  | nil => rfl
  | cons v vs ih => simp only [Values.strictView, List.map_cons, ih]

/-- The strict view keeps the spine view (twin of `Value.strictView_toBC`). -/
theorem Value.strictView_spineView_m275B (v : Value) :
    v.strictView.spineView_m275B = v.spineView_m275B := by
  cases v with
  | ifThenElse s b v τ_i_0 τ =>
      simp only [Value.strictView, Value.spineView_m275B, Value.strictView_spineView_m275B v]
  | lit | var | mutLoan | cyclicMutLoan | cyclicMutBorrow | pinnedMutBorrow
  | shrBorrow | resBorrow | cyclicResLoan | cyclicResBorrow | fnPtr =>
      simp only [Value.strictView]
  | deadMutBorrow α p₀ p c₀ c ov =>
      cases ov with
      | none => simp only [Value.strictView]
      | some w => simp only [Value.strictView, Value.spineView_m275B]
  | deadShrBorrow α τ₀ τ ov =>
      cases ov with
      | none => simp only [Value.strictView]
      | some w => simp only [Value.strictView, Value.spineView_m275B]
  | virtualMutLoan α₀ α c f ts | activatedResLoan α p cty β f c
  | activatedResBorrow α p β f c =>
      simp only [Value.strictView, Value.spineView_m275B]
  | mutBorrow ℓ α₀ α p₀ p c | fakeMutLoan α c | box c =>
      simp only [Value.strictView, Value.spineView_m275B, Value.strictView_spineView_m275B c]
  | resLoan res ℓ α₀ α p c vis β₀ β f ts =>
      cases res with
      | false =>
          cases vis with
          | false => simp only [Value.strictView, Value.spineView_m275B]
          | true => simp only [Value.strictView, Value.spineView_m275B]
      | true =>
          simp only [Value.strictView, Value.spineView_m275B, Value.strictView_spineView_m275B c]
  | shrLoan vis ℓ α c =>
      cases vis with
      | false =>
          cases α with
          | none =>
              simpa only [Value.strictView, Value.spineView_m275B] using
                Value.strictView_spineView_m275B c
          | some a =>
              simpa only [Value.strictView, Value.spineView_m275B] using
                Value.strictView_spineView_m275B c
      | true =>
          simp only [Value.strictView, Value.spineView_m275B, Value.strictView_spineView_m275B c]
  | tuple vs =>
      simp only [Value.strictView, Value.spineView_m275B]
      apply congrArg BC.Ty.tuple
      rw [strictView_list_map_m275B, List.map_map]
      apply List.map_congr_left
      intro v hv
      have hs := List.sizeOf_lt_of_mem hv
      exact Value.strictView_spineView_m275B v
  | adt T n cons αs ts vs =>
      cases cons with
      | false =>
          cases αs with
          | none => simp only [Value.strictView, Value.spineView_m275B]
          | some hdr =>
              obtain ⟨as, θ₀⟩ := hdr
              simp only [Value.strictView, Value.spineView_m275B]
      | true =>
          simp only [Value.strictView, Value.spineView_m275B]
          apply congrArg (BC.Ty.cons T n ts)
          rw [strictView_list_map_m275B, List.map_map]
          apply List.map_congr_left
          intro v hv
          have hs := List.sizeOf_lt_of_mem hv
          exact Value.strictView_spineView_m275B v
  | bot ov τ =>
      cases ov with
      | none => simp only [Value.strictView]
      | some c => simp only [Value.strictView, Value.spineView_m275B]
termination_by sizeOf v
decreasing_by
  all_goals
    remove_invImage_assumptions
    subst_vars
    simp_wf <;> omega

/-! ## The closing `Value.EndLifetimes` -/

/-- Local copy of the private `Values.noLifetimeFor_get` (`Core/Lift.lean`). -/
theorem Values.noLifetimeFor_get_m275B {Ξ : BC.LftCtx} {vs : List Value}
    (h : Values.noLifetimeFor Ξ vs) (i : Nat) (hi : i < vs.length) :
    vs[i].noLifetimeFor Ξ := by
  simp only [Values.noLifetimeFor] at h
  exact h vs[i] (List.getElem_mem hi)

/-- The cut ends to itself. -/
theorem cutTy_endLifetimes_m275B (D : BC.DeclCtx) (Ξ : BC.LftCtx) :
    BC.Ty.EndLifetimes D Ξ cutTy_m275B cutTy_m275B :=
  .bot rfl rfl .refl

/-- **The closing `Value.EndLifetimes` ends the spine view** of a value storing no dead lifetime
    (twin of `Value.EndLifetimes.toBC_clean`). -/
theorem Value.EndLifetimes.spineView_clean_m275B {D : BC.DeclCtx} {Ξ : BC.LftCtx} {v v' : Value}
    (hend : v.EndLifetimes D Ξ v') (hnone : v.noLifetimeFor Ξ) :
    BC.Ty.EndLifetimes D Ξ v.spineView_m275B v'.spineView_m275B := by
  induction hend with
  | fnPtr hs ho _ _ hτ =>
      subst hs; subst ho
      simpa only [Value.spineView_m275B] using hτ
  | ifThenElse hs ho hi hi₀ ht ih =>
      subst_vars
      simp only [Value.noLifetimeFor] at hnone
      simp only [Value.spineView_m275B]
      split
      case isTrue hb => exact .ifThenElse rfl rfl (ih hnone) ht
      case isFalse hb => exact .ifThenElse rfl rfl ht (ih hnone)
  | @resLoan _ _ _ _ res vis _ _ _ _ _ _ _ _ _ _ _ hs ho hp hc hf hlen hts ih =>
      subst hs; subst ho
      simp only [Value.noLifetimeFor] at hnone
      have hlatest := latestFuture.endLifetimes hf hlen hts
      cases res with
      | false =>
          cases vis with
          | false => simpa only [Value.spineView_m275B] using hlatest
          | true =>
              simp only [Value.spineView_m275B]
              exact .mutLoan_valid hnone.2.2.2.1 hlatest
      | true =>
          simp only [Value.spineView_m275B]
          exact .resLoan rfl rfl (BC.LftCtx.endLft_eq_self hnone.2.1).symm
            (BC.LftCtx.endLft_eq_self hnone.2.2.2.1).symm
            hp (ih hnone.2.2.2.2) hlatest
  | resBorrow hs ho hp hlen hts hf₀ hf =>
      subst hs; subst ho
      rename_i res ℓ α₀ α β₀ β p p' f₀ f₀' f f' ts ts'
      simp only [Value.noLifetimeFor] at hnone
      cases res with
      | false =>
          simp only [Value.spineView_m275B]
          exact .mutBorrow_valid hnone.2.2.2 hf (latestFuture.endLifetimes hp hlen hts)
      | true =>
          simp only [Value.spineView_m275B]
          exact .resBorrow rfl rfl
            (BC.LftCtx.endLft_eq_self (α := some _) (BC.LftValid_some.mpr hnone.2.1)).symm
            (BC.LftCtx.endLft_eq_self hnone.2.2.2).symm
            (latestFuture.endLifetimes hp hlen hts) hf
  | activatedResLoan hs ho hp hc hf hv ih =>
      subst hs; subst ho
      simp only [Value.noLifetimeFor] at hnone
      simp only [Value.spineView_m275B]
      exact .resLoan rfl rfl (BC.LftCtx.endLft_eq_self hnone.1).symm
        (BC.LftCtx.endLft_eq_self hnone.2.1).symm hp (cutTy_endLifetimes_m275B _ _) hf
  | activatedResBorrow hs ho hp hf hv ih =>
      subst hs; subst ho
      simp only [Value.noLifetimeFor] at hnone
      simp only [Value.spineView_m275B]
      exact .resBorrow rfl rfl (BC.LftCtx.endLft_eq_self hnone.1).symm
        (BC.LftCtx.endLft_eq_self hnone.2.1).symm hp hf
  | @cyclicResLoan _ _ _ _ vis _ _ _ _ _ _ _ _ hs ho hf hlen hts hc ih =>
      subst hs; subst ho
      simp only [Value.noLifetimeFor] at hnone
      have hlatest := latestFuture.endLifetimes hf hlen hts
      cases vis with
      | false => simpa only [Value.spineView_m275B] using hlatest
      | true =>
          simp only [Value.spineView_m275B]
          exact .mutLoan_valid (α := some _) (BC.LftValid_some.mpr hnone.2.1) hlatest
  | cyclicResBorrow hs ho hp hlen hts hf₀ hf =>
      subst hs; subst ho
      simp only [Value.noLifetimeFor] at hnone
      simp only [Value.spineView_m275B]
      exact .mutBorrow_valid hnone.2 hf (latestFuture.endLifetimes hp hlen hts)
  | lit hsource htarget =>
      subst_vars
      rename_i q lv
      cases q with
      | none =>
          simp only [Value.spineView_m275B]
          exact .lit rfl rfl
      | some tag =>
          rcases tag with ⟨s, vis⟩
          cases vis with
          | false =>
              simp only [Value.spineView_m275B]
              exact .lit rfl rfl
          | true =>
              simp only [Value.spineView_m275B]
              exact .symbolic rfl rfl
  | var hsource htarget hinner ih =>
      subst_vars
      simp only [Value.spineView_m275B]
      exact .var rfl rfl
  | tuple hsource htarget hlen hends ih =>
      subst_vars
      simp only [Value.noLifetimeFor] at hnone
      simp only [Value.spineView_m275B]
      exact .tuple rfl rfl (by simpa) (fun i hi => by
        have hcomponent := ih i
          (by simpa only [List.length_map] using hi)
          (Values.noLifetimeFor_get_m275B hnone i
            (by simpa only [List.length_map] using hi))
        simpa only [List.getElem_map] using hcomponent)
  | @mutLoan _ _ vis ℓ α₀ α τ_f τ'_f τs τs' hsource htarget hf hlen hs =>
      subst_vars
      simp only [Value.noLifetimeFor] at hnone
      have hlatest := latestFuture.endLifetimes hf hlen hs
      cases vis with
      | true =>
          simp only [Value.spineView_m275B]
          exact .mutLoan_valid (α := some _) (BC.LftValid_some.mpr hnone.2) hlatest
      | false =>
          simp only [Value.spineView_m275B]
          exact hlatest
  | mutBorrow hsource htarget hp₀ hp hcurrent ih =>
      subst_vars
      simp only [Value.noLifetimeFor] at hnone
      simp only [Value.spineView_m275B]
      exact .mutBorrow_valid hnone.2.1 hp (ih hnone.2.2)
  | deadMutBorrowNone hsource htarget _ hp _ hc =>
      subst_vars
      simp only [Value.spineView_m275B]
      exact cutTy_endLifetimes_m275B _ _
  | deadMutBorrowSome hsource htarget _ hp _ hc _ _ =>
      subst_vars
      simp only [Value.spineView_m275B]
      exact cutTy_endLifetimes_m275B _ _
  | @cyclicMutLoan _ _ vis ℓ Α_c α τ_f τ'_f τs τs' hsource htarget hf hlen hs =>
      subst_vars
      simp only [Value.noLifetimeFor] at hnone
      have hlatest := latestFuture.endLifetimes hf hlen hs
      cases vis with
      | true =>
          simp only [Value.spineView_m275B]
          exact .mutLoan_valid hnone hlatest
      | false =>
          simp only [Value.spineView_m275B]
          exact hlatest
  | cyclicMutBorrow hsource htarget _ hp _ hc hcurrent ih =>
      subst_vars
      simp only [Value.spineView_m275B]
      exact cutTy_endLifetimes_m275B _ _
  | pinnedMutBorrow hsource htarget _ hp hc hcurrent ih =>
      subst_vars
      simp only [Value.spineView_m275B]
      exact cutTy_endLifetimes_m275B _ _
  | virtualMutLoan hsource htarget hcurrent hf hlen hs ih =>
      subst_vars
      simp only [Value.noLifetimeFor] at hnone
      simp only [Value.spineView_m275B]
      exact .mutLoan_valid (α := some _) (BC.LftValid_some.mpr hnone.2.1)
        (cutTy_endLifetimes_m275B _ _)
  | fakeMutLoan hsource htarget hcurrent ih =>
      subst_vars
      simp only [Value.noLifetimeFor] at hnone
      simp only [Value.spineView_m275B]
      exact .mutLoan_valid hnone.1 (ih hnone.2)
  | @shrLoan _ _ _ _ vis ℓ α hsource htarget hcurrent ih =>
      subst_vars
      simp only [Value.noLifetimeFor] at hnone
      cases vis with
      | true =>
          simp only [Value.spineView_m275B]
          exact .shrLoan_valid hnone.1 (ih hnone.2)
      | false =>
          simp only [Value.spineView_m275B]
          exact ih hnone.2
  | shrBorrow hsource htarget h₀ hτ =>
      subst_vars
      simp only [Value.noLifetimeFor] at hnone
      simp only [Value.spineView_m275B]
      exact .shrBorrow_valid hnone.2 hτ
  | deadShrBorrowNone hsource htarget _ hτ =>
      subst_vars
      simp only [Value.noLifetimeFor] at hnone
      simp only [Value.spineView_m275B]
      exact .shrBorrow_valid hnone hτ
  | deadShrBorrowSome hsource htarget _ hτ _ _ =>
      subst_vars
      simp only [Value.noLifetimeFor] at hnone
      simp only [Value.spineView_m275B]
      exact .shrBorrow_valid hnone.1 hτ
  | box hsource htarget hcurrent ih =>
      subst_vars
      simp only [Value.noLifetimeFor] at hnone
      simp only [Value.spineView_m275B]
      exact .box rfl rfl (ih hnone)
  | botNone hsource htarget hc =>
      subst_vars
      simp only [Value.spineView_m275B]
      exact .bot rfl rfl hc
  | botSome hsource htarget hcurrent hc ih =>
      subst_vars
      simp only [Value.spineView_m275B]
      exact .bot rfl rfl hc
  | adt hsource htarget hlenα hendsα hlenτ hendsτ hlenυ hendsυ ih =>
      subst_vars
      simp only [Value.spineView_m275B, coeLft_eq_map]
      exact .adt rfl rfl hlenα hendsα hlenτ hendsτ
  | cons hsource htarget hlenτ hcompτ hlenυ hendsυ ih =>
      subst_vars
      simp only [Value.noLifetimeFor] at hnone
      simp only [Value.spineView_m275B]
      exact .cons rfl rfl hlenτ hcompτ (by simpa using hlenυ)
        (fun i hi => by
          have hcomponent := ih i (by simpa only [List.length_map] using hi)
            (Values.noLifetimeFor_get_m275B hnone i (by simpa only [List.length_map] using hi))
          simpa only [List.getElem_map] using hcomponent)

end BorrowCheck.LLBCA

end
