module

public import BorrowCheck.LLBCA.Typing
public import BorrowCheck.LLBCA.Proofs.WellFormed
public import BorrowCheck.LLBCA.Proofs.WeakWellFormed

@[expose] public section

namespace BorrowCheck.LLBCA

open BorrowCheck.BC (LftCtx)

theorem subtypeSequence.snoc {Δ : TyVarCtx} {Γ : LftCtx}
    {Α : BC.LftSet} {τ_f τ' : BC.Ty} {τs : List BC.Ty}
    (hseq : subtypeSequence D Δ Γ Α τ_f τs)
    (hsub : BC.Subtype D Δ.toBC Γ Α (latestFuture τ_f τs) τ') :
    subtypeSequence D Δ Γ Α τ_f (τs ++ [τ']) := by
  induction τs generalizing τ_f with
  | nil => simpa [subtypeSequence, latestFuture] using hsub
  | cons τ τs ih => exact ⟨hseq.1, ih hseq.2 hsub⟩

theorem BC.Ty.ValidLifetimes.latestFuture
    {Γ : BC.LftCtx} {τ_f : BC.Ty} {τs : List BC.Ty}
    (hf : BC.Ty.ValidLifetimes Γ τ_f)
    (hs : ∀ τ ∈ τs, BC.Ty.ValidLifetimes Γ τ) :
    BC.Ty.ValidLifetimes Γ (latestFuture τ_f τs) := by
  induction τs generalizing τ_f with
  | nil => exact hf
  | cons τ τs ih =>
      exact ih (hs τ (by simp))
        (fun τ' hτ' => hs τ' (by simp [hτ']))

/-- `latestFuture` of types closed outside their layout annotations is closed
    outside its layout annotations. -/
theorem latestFuture_LCv {τ_f : BC.Ty} {τs : List BC.Ty}
    (hf : τ_f.LCv []) (hs : ∀ τ ∈ τs, τ.LCv []) :
    (latestFuture τ_f τs).LCv [] := by
  induction τs generalizing τ_f with
  | nil => exact hf
  | cons τ τs ih =>
      exact ih (hs τ (by simp)) (fun τ' hτ' => hs τ' (by simp [hτ']))

/-- `latestFuture` of well-formed types is well formed. -/
theorem BC.Ty.WellFormed.latestFuture {D : BC.DeclCtx} {Δ : TyVarCtx}
    {τ_f : BC.Ty} {τs : List BC.Ty}
    (hf : τ_f.WellFormed D Δ.toBC)
    (hs : ∀ τ ∈ τs, τ.WellFormed D Δ.toBC) :
    (latestFuture τ_f τs).WellFormed D Δ.toBC := by
  induction τs generalizing τ_f with
  | nil => exact hf
  | cons τ τs ih =>
      exact ih (hs τ (by simp)) (fun τ' hτ' => hs τ' (by simp [hτ']))

/-- `latestFuture` of structurally well-formed types is structurally well formed. -/
theorem BC.Ty.WellFormedL.latestFuture {D : BC.DeclCtx} {Δ : TyVarCtx}
    {τ_f : BC.Ty} {τs : List BC.Ty}
    (hf : τ_f.WellFormedL D Δ.toBC)
    (hs : ∀ τ ∈ τs, τ.WellFormedL D Δ.toBC) :
    (latestFuture τ_f τs).WellFormedL D Δ.toBC := by
  induction τs generalizing τ_f with
  | nil => exact hf
  | cons τ τs ih =>
      exact ih (hs τ (by simp)) (fun τ' hτ' => hs τ' (by simp [hτ']))

/-- Conversion preserves liveness for structurally well-formed values.
    Weak WF supplies cons/list consistency throughout recursive conversion,
    excluding malformed nested ADTs as well as malformed roots. -/
theorem toBC_allLive {D : BC.DeclCtx} {Δ : TyVarCtx}
    {Γ : LftCtx} {v : Value} {τ_v : BC.Ty}
    (hwf : v.WeakWellFormed D Δ)
    (hal : Value.AllValidLifetimes Γ v) (h : v.toBC = τ_v) :
    τ_v.ValidLifetimes Γ := by
  subst τ_v
  induction hsize : sizeOf v using Nat.strong_induction_on generalizing v with
  | h n ih =>
      cases v with
      | lit q lv =>
          cases q with
          | none =>
              simp only [Value.toBC]
              exact .lit rfl
          | some tag =>
              obtain ⟨s, vis⟩ := tag
              cases vis with
              | false =>
                  simp only [Value.toBC]
                  exact .lit rfl
              | true =>
                  simp only [Value.toBC]
                  exact .symbolic rfl
      | ifThenElse s b v τ_i_0 τ =>
          have hv := ih (sizeOf v) (by simp at hsize; omega) hwf.1 hal.1 rfl
          cases b with
          | false =>
              simp only [Value.toBC, Bool.false_eq_true, ↓reduceIte]
              exact .ifThenElse rfl hal.2.2 hv
          | true =>
              simp only [Value.toBC, ↓reduceIte]
              exact .ifThenElse rfl hv hal.2.2
      | var name inner =>
          simp only [Value.toBC]
          exact .var rfl
      | fnPtr f τs τ_fn τ_fn_0 => simpa only [Value.toBC] using hal.2.1
      | tuple vs =>
          simp only [Value.toBC]
          refine .tuple rfl (fun i hi => ?_)
          have hi' : i < vs.length := by simpa only [List.length_map] using hi
          have hv := ih (sizeOf vs[i]) (by
            have hlt := Value.getElem_size_lt vs i hi'
            omega) (Values.WeakWellFormed.mem hwf (List.getElem_mem hi'))
            (Values.AllValidLifetimes.get hal i hi') rfl
          exact (List.getElem_map Value.toBC (h := hi)).symm ▸ hv
      | mutLoan vis ℓ α₀ α τ_f τs =>
          have hfuture := BC.Ty.ValidLifetimes.latestFuture hal.2.2.1 hal.2.2.2
          cases vis with
          | false => simpa only [Value.toBC] using hfuture
          | true =>
              simp only [Value.toBC]
              exact .mutLoan (α := some α) rfl (BC.LftValid_some.mpr hal.2.1) hfuture
      | mutBorrow ℓ α₀ α τ_p_0 τ_p inner =>
          have hv := ih (sizeOf inner) (by
            simp only [Value.mutBorrow.sizeOf_spec] at hsize
            omega) hwf.2.1 hal.2.2.2.2 rfl
          simp only [Value.toBC]
          exact .mutBorrow rfl hal.2.1 hal.2.2.2.1 hv
      | deadMutBorrow α τ_p_0 τ_p τ_c_0 τ_c v? =>
          simp only [Value.toBC]
          cases v? with
          | none => exact .mutBorrow rfl hal.1 hal.2.2.1 hal.2.2.2.2
          | some w => exact .mutBorrow rfl hal.1 hal.2.2.1 hal.2.2.2.2.1
      | cyclicMutLoan vis ℓ Α_c α τ_f τs =>
          have hfuture := BC.Ty.ValidLifetimes.latestFuture hal.2.2.1 hal.2.2.2
          cases vis with
          | false => simpa only [Value.toBC] using hfuture
          | true =>
              simp only [Value.toBC]
              exact .mutLoan rfl hal.1 hfuture
      | cyclicMutBorrow ℓ Α_c α τ_p_0 τ_p τ_c_0 τ_c inner =>
          simp only [Value.toBC]
          exact .mutBorrow rfl hal.1 hal.2.2.2.1 hal.2.2.2.2.2.1
      | pinnedMutBorrow ℓ α₀ β_c τ_p_0 τ_p τ_c inner =>
          simp only [Value.toBC]
          exact .mutBorrow rfl hal.2.1 hal.2.2.2.1 hal.2.2.2.2.1
      | virtualMutLoan α₀ α inner τ_f τs =>
          simp only [Value.toBC]
          exact .mutLoan (α := some α) rfl (BC.LftValid_some.mpr hal.2.1)
            (BC.Ty.ValidLifetimes.latestFuture hal.2.2.2.1 hal.2.2.2.2)
      | fakeMutLoan α inner =>
          have hv := ih (v := inner) (sizeOf inner) (by
            simp only [Value.fakeMutLoan.sizeOf_spec] at hsize
            omega) hwf hal.2 rfl
          simp only [Value.toBC]
          exact .mutLoan rfl hal.1 hv
      | shrLoan vis ℓ α inner =>
          have hv := ih (v := inner) (sizeOf inner) (by
            simp only [Value.shrLoan.sizeOf_spec] at hsize
            omega) hwf hal.2 rfl
          cases vis with
          | false => simpa only [Value.toBC] using hv
          | true =>
              simp only [Value.toBC]
              exact .shrLoan rfl hal.1 hv
      | shrBorrow ℓ α₀ τ₀ α τ =>
          simp only [Value.toBC]
          exact .shrBorrow rfl hal.2.2.1 hal.2.2.2
      | resLoan res ℓ α₀ α τ_p inner vis β₀ β τ_f τs =>
          obtain ⟨ha₀, ha, hb₀, hb, hc, hp, hf, hs⟩ := hal
          have hfuture := BC.Ty.ValidLifetimes.latestFuture hf hs
          cases res with
          | false =>
              cases vis with
              | false => simpa only [Value.toBC] using hfuture
              | true =>
                  simp only [Value.toBC]
                  exact .mutLoan rfl hb hfuture
          | true =>
              have hcurrent := ih (sizeOf inner) (by
                simp only [Value.resLoan.sizeOf_spec] at hsize
                omega) hwf.1 hc rfl
              simp only [Value.toBC]
              exact .resLoan rfl ha hb hp hcurrent hfuture
      | resBorrow res_b ℓ α₀ α τ_p τs β₀ β τ_f_0 τ_f =>
          obtain ⟨ha₀, ha, hb₀, hb, hp, _, hf, hs⟩ := hal
          cases res_b with
          | false =>
              simp only [Value.toBC]
              exact .mutBorrow rfl hb hf (BC.Ty.ValidLifetimes.latestFuture hp hs)
          | true =>
              simp only [Value.toBC]
              exact .resBorrow (α := some α) rfl (BC.LftValid_some.mpr ha) hb
                (BC.Ty.ValidLifetimes.latestFuture hp hs) hf
      | activatedResLoan =>
          simp only [Value.toBC]
          exact .resLoan rfl hal.1 hal.2.1 hal.2.2.2.1 hal.2.2.2.2.1 hal.2.2.2.2.2
      | activatedResBorrow =>
          simp only [Value.toBC]
          exact .resBorrow rfl hal.1 hal.2.1 hal.2.2.2.1 hal.2.2.2.2
      | cyclicResLoan vis ℓ Α_c β₀ β τ_f τs v_c =>
          have hfuture :=
            BC.Ty.ValidLifetimes.latestFuture hal.2.2.2.2.1 hal.2.2.2.2.2
          cases vis with
          | false => simpa only [Value.toBC] using hfuture
          | true =>
              simp only [Value.toBC]
              exact .mutLoan (α := some β) rfl (BC.LftValid_some.mpr hal.2.1) hfuture
      | cyclicResBorrow =>
          simp only [Value.toBC]
          exact .mutBorrow rfl hal.2.1 hal.2.2.2.2.1
            (BC.Ty.ValidLifetimes.latestFuture hal.2.2.2.2.2.1 hal.2.2.2.2.2.2)
      | deadShrBorrow α τ₀ τ v? =>
          simp only [Value.toBC]
          cases v? with
          | none => exact .shrBorrow rfl hal.1 hal.2.2
          | some w => exact .shrBorrow rfl hal.1 hal.2.2.1
      | box inner =>
          simp only [Value.toBC]
          exact .box rfl (ih (sizeOf inner) (by
            simp only [Value.box.sizeOf_spec] at hsize
            omega) hwf hal rfl)
      | adt T index cons αs τs vs =>
          cases cons with
          | false =>
              cases αs with
              | none =>
                  obtain ⟨T_d, hd, hshape, _⟩ := hwf.1
                  simp at hshape
              | some hdr =>
                  obtain ⟨αs, θ₀⟩ := hdr
                  simp only [Value.toBC, coeLft_eq_map]
                  exact .adt rfl (fun i hi => hal.1 _ (List.getElem_mem hi))
                    (fun j hj => hal.2.1 _ (List.getElem_mem hj))
          | true =>
              have hvs : Values.AllValidLifetimes Γ vs := by
                cases αs with
                | none => exact hal.2
                | some αs => exact hal.2.2.2.2
              simp only [Value.toBC]
              refine .cons rfl (fun i hi => ?_)
              have hi' : i < vs.length := by simpa only [List.length_map] using hi
              have hv := ih (sizeOf vs[i]) (by
                have hlt := Values.getElem_sizeOf_lt vs i hi'
                simp only [Value.adt.sizeOf_spec] at hsize
                omega) (Values.WeakWellFormed.mem hwf.2.1 (List.getElem_mem hi'))
                (Values.AllValidLifetimes.get hvs i hi') rfl
              exact (List.getElem_map Value.toBC (h := hi)).symm ▸ hv
      | variants T idx τs vs V =>
          have hV := BC.Ty.ValidLifetimes_variants.mp hal.2
          simp only [Value.toBC]
          refine BC.Ty.ValidLifetimes_variants.mpr fun υs hυs υ hυ => ?_
          rcases BC.Variants.mem_of_mem_set hυs with hm | he
          · exact hV υs hm υ hυ
          · cases he
            obtain ⟨w, hw, rfl⟩ := List.mem_map.mp hυ
            obtain ⟨i, hi', rfl⟩ := List.getElem_of_mem hw
            exact ih (sizeOf vs[i]) (by
              have hlt := Values.getElem_sizeOf_lt vs i hi'
              simp only [Value.variants.sizeOf_spec] at hsize
              omega) (Values.WeakWellFormed.mem hwf.2.2 (List.getElem_mem hi'))
              (Values.AllValidLifetimes.get hal.1 i hi') rfl
      | bot inner τ =>
          simp only [Value.toBC]
          exact .bot rfl

end BorrowCheck.LLBCA

end
