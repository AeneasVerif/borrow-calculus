module

public import BorrowCheck.LLBC.Proofs.Sim.Invariant
public import BorrowCheck.LLBC.Proofs.Sim.Translation.Erasure
public import BorrowCheck.LLBCA.Proofs.Sim.Call.Instantiation.TotalSubstitution

@[expose] public section

namespace BorrowCheck.LLBCA

/-- Declaration field instantiation commutes with the ordinary operand substitution. -/
theorem fieldTypes_operand_subst {D : BC.DeclCtx} {σ : BC.Subst} {T : String}
    {T_d : BC.TypeDecl} {n : Nat} {αs : List Lifetime} {τs : List BC.Value}
    (hD : D.WellFormed) (hd : D.HasTypeDecl T T_d)
    (hlen : T_d.typeVars.length ≤ τs.length) :
    (T_d.fieldTypes n (αs.map some) τs).map (BC.Value.subst σ) =
      T_d.fieldTypes n ((αs.map σ.lft).map some) (τs.map (BC.Value.subst σ)) := by
  simpa only [List.map_map, Function.comp_def, Option.map_some, BC.Subst.applyLft] using
    (Call.fieldTypes_subst (σ := σ) (αs := αs.map some) hD hd hlen)

private theorem map_subst_eq_self (Δ : TyVarCtx) {τs : List BC.Value}
    (h : ∀ τ ∈ τs, τ.subst Δ.layoutSubst = τ) :
    τs.map (BC.Value.subst Δ.layoutSubst) = τs := by
  calc
    _ = τs.map id := List.map_congr_left h
    _ = τs := List.map_id τs

private theorem subst_layout_noVar (Δ : TyVarCtx) (τ : BC.Value) :
    τ.hasNoVariable → τ.subst Δ.layoutSubst = τ := by
  induction τ using BC.Value.induct with
  | symbolic s l => intro h; simp only [BC.Value.subst]
  | ifThenElse s left right ihl ihr =>
      intro h
      simp only [BC.Value.hasNoVariable] at h
      simp only [BC.Value.subst, ihl h.1, ihr h.2]
  | lit l => intro h; simp [BC.Value.subst]
  | var a => intro h; simp [BC.Value.hasNoVariable] at h
  | tuple τs ih =>
      intro h
      simp only [BC.Value.hasNoVariable] at h
      have hm := map_subst_eq_self Δ (fun τ ht => ih τ ht (h τ ht))
      simpa only [BC.Value.subst] using congrArg BC.Value.tuple hm
  | mutBorrow α p c ihp ihc =>
      intro h
      simp only [BC.Value.hasNoVariable] at h
      simp only [BC.Value.subst, ihp h.1, ihc h.2]
      simp [TyVarCtx.layoutSubst]
  | resBorrow α p β f ihp ihf =>
      intro h
      simp only [BC.Value.hasNoVariable] at h
      simp only [BC.Value.subst, ihp h.1, ihf h.2]
      simp [TyVarCtx.layoutSubst]
  | resLoan α p c β f ihp ihc ihf =>
      intro h
      simp only [BC.Value.hasNoVariable] at h
      simp only [BC.Value.subst, ihp h.1, ihc h.2.1, ihf h.2.2]
      simp [TyVarCtx.layoutSubst]
  | shrBorrow α τ ih =>
      intro h
      simp only [BC.Value.hasNoVariable] at h
      simp only [BC.Value.subst, ih h]
      simp [TyVarCtx.layoutSubst]
  | mutLoan α τ ih =>
      intro h
      simp only [BC.Value.hasNoVariable] at h
      simp only [BC.Value.subst, ih h]
      simp [TyVarCtx.layoutSubst]
  | shrLoan α τ ih =>
      intro h
      simp only [BC.Value.hasNoVariable] at h
      simp only [BC.Value.subst, ih h]
      simp [TyVarCtx.layoutSubst]
  | box τ ih =>
      intro h
      simp only [BC.Value.hasNoVariable] at h
      simpa only [BC.Value.subst] using congrArg BC.Value.box (ih h)
  | adt T αs τs ih =>
      intro h
      simp only [BC.Value.hasNoVariable] at h
      have hm := map_subst_eq_self Δ (fun τ ht => ih τ ht (h τ ht))
      simp only [BC.Value.subst, hm]
      simp [TyVarCtx.layoutSubst]
  | cons T n τs vs iht ihv =>
      intro h
      simp only [BC.Value.hasNoVariable] at h
      have ht := map_subst_eq_self Δ (fun τ hm => iht τ hm (h.1 τ hm))
      have hv := map_subst_eq_self Δ (fun τ hm => ihv τ hm (h.2 τ hm))
      simp only [BC.Value.subst, ht, hv]
  | bot τ ih =>
      intro h
      simp only [BC.Value.hasNoVariable] at h
      simpa only [BC.Value.subst] using congrArg BC.Value.bot (ih h)

private theorem hasType_layout_compat {D : BC.DeclCtx} {Δ : TyVarCtx}
    {Γ Ξ : BC.LftCtx} {Α Β : BC.LftSet} {allowDead : Bool} {v : Value} {τ : BC.Value}
    (hD : D.WellFormed) (hw : v.WellFormed D Δ Γ Α allowDead)
    (ht : HasType D Δ Ξ Β v τ) :
    BC.Compat D (v.toBC.subst Δ.layoutSubst) (τ.subst Δ.layoutSubst) := by
  exact Call.compat_subst hD hw.toBC.arityOk (ht.toCompat hD hw.toBC)

private theorem compatType_layout_compat {D : BC.DeclCtx} {Δ : TyVarCtx}
    {Γ : BC.LftCtx} {Α : BC.LftSet} {allowDead : Bool} {v : Value} {τ : BC.Value}
    (hD : D.WellFormed) (hw : v.WellFormed D Δ Γ Α allowDead)
    (ht : CompatType D v τ) :
    BC.Compat D (v.toBC.subst Δ.layoutSubst) (τ.subst Δ.layoutSubst) := by
  exact Call.compat_subst hD hw.toBC.arityOk ht

private theorem sequence_layout_compat {D : BC.DeclCtx} {Δ : TyVarCtx}
    {Γ : BC.LftCtx} {Α : BC.LftSet} {τ : BC.Value} {τs : List BC.Value}
    (hD : D.WellFormed) (hw : τ.WellFormed D Δ.toBC)
    (hs : subtypeSequence D Δ Γ Α τ τs) :
    BC.Compat D (τ.subst Δ.layoutSubst) ((latestFuture τ τs).subst Δ.layoutSubst) :=
  Call.compat_subst hD hw.arityOk ((subtypeSequence.baseToLatest hD hw hs).toCompat hD hw)

private theorem tuple_compat {D : BC.DeclCtx} {τs υs : List BC.Value}
    (h : List.Forall₂ (BC.Compat D) τs υs) :
    BC.Compat D (.tuple τs) (.tuple υs) := by
  refine .tuple rfl rfl h.length_eq ?_
  intro i hi
  exact h.get hi (by simpa only [h.length_eq] using hi)

private theorem literal_layout_compat {D : BC.DeclCtx} (lv : Literal) :
    BC.Compat D lv.lit.toType (.lit lv.toBC) := by
  cases lv with
  | mk transparent lit =>
      cases transparent with
      | false => exact .refl rfl
      | true => exact (BC.Compat.literalValue rfl rfl).symm

mutual

/-- Every related target has a layout compatible with the source's instantiated BC view. -/
theorem Value.WellFormed.layout_toLLBC {D : BC.DeclCtx} {Δ : TyVarCtx}
    {Γ : BC.LftCtx} {Α : BC.LftSet} {allowDead : Bool} {v : Value} {w : LLBC.Value}
    (hD : D.WellFormed) (hΔ : TyVarCtx.WellFormed D Δ Γ)
    (hw : v.WellFormed D Δ Γ Α allowDead) (he : ToLLBC D Δ v w) :
    ∃ τ_l, LLBC.Value.HasLayout D w τ_l ∧
      BC.Compat D τ_l (v.toBC.subst Δ.layoutSubst) := by
  cases v with
  | ifThenElse s b child other =>
      obtain ⟨τ_l, hl, hc⟩ :=
        Value.WellFormed.layout_toLLBC hD hΔ hw.1 (ToLLBC.cases_iff.mp he)
      have ho := compatType_layout_compat hD hw.1 hw.2.2
      refine ⟨τ_l, hl, ?_⟩
      cases b with
      | false =>
          simp only [Value.toBC, Bool.false_eq_true, if_false, BC.Value.subst]
          exact (BC.Compat.ifThenElse rfl (ho.symm.trans hc.symm) hc.symm).symm
      | true =>
          simp only [Value.toBC, if_true, BC.Value.subst]
          exact (BC.Compat.ifThenElse rfl hc.symm (ho.symm.trans hc.symm)).symm
  | lit tag lv =>
      rw [ToLLBC.cases_iff] at he
      subst w
      refine ⟨lv.lit.toType, ?_, ?_⟩
      · simp [LLBC.Value.HasLayout, LLBC.Value.layout]
      · cases tag with
        | none => simpa only [Value.toBC, BC.Value.subst] using literal_layout_compat (D := D) lv
        | some tag =>
            obtain ⟨s, visible⟩ := tag
            cases visible with
            | false =>
                simpa only [Value.toBC, BC.Value.subst] using literal_layout_compat (D := D) lv
            | true =>
                simp only [Value.toBC, BC.Value.subst]
                exact (literal_layout_compat lv).trans (BC.Compat.symbolic rfl (.refl rfl)).symm
  | var name v =>
      rw [ToLLBC.cases_iff] at he
      simp only [Value.WellFormed] at hw
      obtain ⟨τ, hlookup, hwv, ht, hf, hτ, hforget⟩ := hw
      obtain ⟨τ_l, hl, hc⟩ := Value.WellFormed.layout_toLLBC hD hΔ hwv he
      have hlink := hasType_layout_compat hD hwv ht
      have hfixed := subst_layout_noVar Δ τ (hΔ.concrete hlookup)
      have hvar : (BC.Value.var name).subst Δ.layoutSubst = τ := by
        simp [BC.Value.subst, TyVarCtx.layoutSubst, hlookup]
      refine ⟨τ_l, ?_, ?_⟩
      · exact hl
      · simpa only [Value.toBC, hvar, hfixed] using hc.trans hlink
  | tuple vs =>
      rw [ToLLBC.cases_iff] at he
      obtain ⟨ws, rfl, he⟩ := he
      simp only [Value.WellFormed] at hw
      obtain ⟨τs, hl, hc⟩ := Values.WellFormed.layout_toLLBC hD hΔ hw he
      refine ⟨.tuple τs, ?_, ?_⟩
      · simp [LLBC.Value.HasLayout, LLBC.Value.layout, hl]
      · simpa [Value.toBC, BC.Value.subst, List.map_map, Function.comp_def] using tuple_compat hc
  | mutLoan vis ℓ α₀ α τ_f τs =>
      rw [ToLLBC.cases_iff] at he
      obtain ⟨τ_l, rfl, hAnn⟩ := he
      simp only [Value.WellFormed] at hw
      obtain ⟨hle, hhidden, hs, hbase, htail⟩ := hw
      have hc := hAnn.symm.trans (sequence_layout_compat hD hbase hs)
      refine ⟨τ_l, ?_, ?_⟩
      · simp [LLBC.Value.HasLayout, LLBC.Value.layout]
      · cases vis with
        | false => simpa only [Value.toBC] using hc
        | true =>
            simp only [Value.toBC, BC.Value.subst]
            exact BC.Compat.symm (BC.Compat.mutLoan rfl hc.symm)
  | mutBorrow ℓ α₀ α τ_p_0 τ_p v =>
      rw [ToLLBC.cases_iff] at he
      obtain ⟨w_c, rfl, he⟩ := he
      simp only [Value.WellFormed] at hw
      obtain ⟨hle, ht, -, hwv, hτ⟩ := hw
      obtain ⟨τ_l, hl, hc⟩ := Value.WellFormed.layout_toLLBC hD hΔ hwv he
      have hp := compatType_layout_compat hD hwv ht
      simp only [LLBC.Value.HasLayout] at hl
      refine ⟨.mutBorrow none τ_l τ_l, ?_, ?_⟩
      · simp [LLBC.Value.HasLayout, LLBC.Value.layout, hl, LLBC.erasedLifetime]
      · simp only [Value.toBC, BC.Value.subst]
        exact .mutBorrow rfl rfl (hc.trans hp) hc
  | deadMutBorrow α τ_p τ_c ov =>
      cases ov with
      | none =>
          rw [ToLLBC.cases_iff] at he
          obtain ⟨τ_l, rfl, hAnn⟩ := he
          refine ⟨τ_l, ?_, ?_⟩
          · simp [LLBC.Value.HasLayout, LLBC.Value.layout]
          · simpa only [Value.toBC] using hAnn.symm
      | some v =>
          rw [ToLLBC.cases_iff] at he
          simp only [Value.WellFormed] at hw
          obtain ⟨hcpc, hd, ht, hf, hwv, hτp, hτc⟩ := hw
          obtain ⟨τ_l, hl, hc⟩ := Value.WellFormed.layout_toLLBC hD hΔ hwv he
          have hlink := hasType_layout_compat hD hwv ht
          exact ⟨τ_l, hl,
            by simpa only [Value.toBC] using hc.trans hlink⟩
  | cyclicMutLoan vis ℓ Α_c α τ_f τs =>
      rw [ToLLBC.cases_iff] at he
      obtain ⟨τ_l, rfl, hAnn⟩ := he
      simp only [Value.WellFormed] at hw
      obtain ⟨hhidden, -, hs, hbase, htail⟩ := hw
      have hc := hAnn.symm.trans (sequence_layout_compat hD hbase hs)
      refine ⟨τ_l, ?_, ?_⟩
      · simp [LLBC.Value.HasLayout, LLBC.Value.layout]
      · cases vis with
        | false => simpa only [Value.toBC] using hc
        | true =>
            simp only [Value.toBC, BC.Value.subst]
            exact BC.Compat.symm (BC.Compat.mutLoan rfl hc.symm)
  | cyclicMutBorrow ℓ Α_c β τ_p τ_c v =>
      rw [ToLLBC.cases_iff] at he
      obtain ⟨τ_l, w_c, rfl, hAnn, he⟩ := he
      refine ⟨τ_l, ?_, ?_⟩
      · simp [LLBC.Value.HasLayout, LLBC.Value.layout]
      · simpa only [Value.toBC] using hAnn.symm
  | resBorrow res_b ℓ α₀ α p ts β₀ β f₀ f =>
      obtain ⟨τ, rfl, hAnn⟩ := ToLLBC.cases_iff.mp he
      obtain ⟨hle, hβ, hαβ, hres, hs, hpf, -, hp, hf, hts⟩ := hw
      have hc := sequence_layout_compat hD hp hs
      have hpf' := (Call.compat_subst (σ := Δ.layoutSubst) hD hf.arityOk hpf.symm).symm
      refine ⟨.mutBorrow none τ τ, by simp [LLBC.Value.HasLayout, LLBC.Value.layout,
        LLBC.erasedLifetime], ?_⟩
      cases res_b with
      | false =>
          simp only [Value.toBC, BC.Value.subst]
          exact (BC.Compat.mutBorrow rfl rfl
            (hpf'.symm.trans (hc.symm.trans hAnn)) (hc.symm.trans hAnn)).symm
      | true =>
          simp only [Value.toBC, BC.Value.subst]
          exact (BC.Compat.resBorrow rfl
            (.mutBorrow rfl rfl (hpf'.symm.trans (hc.symm.trans hAnn)) (hc.symm.trans hAnn))).symm
  | cyclicResBorrow ℓ Α_c β₀ β f₀ f p ts =>
      obtain ⟨τ, rfl, hAnn⟩ := ToLLBC.cases_iff.mp he
      obtain ⟨hle, -, hfp, -, hs, hf, hp, hts⟩ := hw
      have hc := sequence_layout_compat hD hp hs
      have hfp' := Call.compat_subst (σ := Δ.layoutSubst) hD hf.arityOk hfp
      refine ⟨.mutBorrow none τ τ, by simp [LLBC.Value.HasLayout, LLBC.Value.layout,
        LLBC.erasedLifetime], ?_⟩
      simp only [Value.toBC, BC.Value.subst]
      exact .mutBorrow rfl rfl (hAnn.symm.trans (hc.trans hfp'.symm)) (hAnn.symm.trans hc)
  | activatedResBorrow α p β f v =>
      have hsource := hw.toBC
      simp only [Value.toBC] at hsource ⊢
      obtain ⟨hmeta, hwv, ht⟩ := hw
      obtain ⟨τ, hl, hc⟩ :=
        Value.WellFormed.layout_toLLBC hD hΔ hwv (ToLLBC.cases_iff.mp he)
      have hlink := hasType_layout_compat hD hwv ht
      have hview : BC.Compat D (.resBorrow α p β f) (.mutBorrow β f p) :=
        .resBorrow rfl (.refl rfl)
      exact ⟨τ, hl, (hc.trans hlink).trans
        (Call.compat_subst hD hsource.arityOk hview).symm⟩
  | resLoan res ℓ α₀ α p v vis β₀ β f ts =>
      have hsource := hw.toBC
      obtain ⟨τ, w_c, rfl, he', hAnn⟩ := ToLLBC.cases_iff.mp he
      obtain ⟨hle, hβ, hαβ, hwv, hcp, hpf, hs, hhidden, hvis, hp, hf, hts⟩ := hw
      have hseq := (subtypeSequence.baseToLatest hD hf hs).toCompat hD hf
      have hcurrent : BC.Compat D v.toBC f := hcp.trans hpf
      have hview : BC.Compat D
          (Value.resLoan res ℓ α₀ α p v vis β₀ β f ts).toBC f := by
        cases res with
        | false =>
            cases vis with
            | false => simpa only [Value.toBC] using hseq.symm
            | true => simp only [Value.toBC]; exact .mutLoan rfl hseq.symm
        | true => simp only [Value.toBC]; exact .resLoan rfl hcp.symm (hcurrent.trans hseq) hcurrent
      exact ⟨τ, by simp [LLBC.Value.HasLayout, LLBC.Value.layout],
        hAnn.symm.trans (Call.compat_subst hD hsource.arityOk hview).symm⟩
  | activatedResLoan α p c β f v =>
      have hsource := hw.toBC
      simp only [Value.toBC] at hsource ⊢
      obtain ⟨hd, hmeta, hwv, ht⟩ := hw
      obtain ⟨hpc, hpf, hp, hc, hf⟩ := BC.Value.WellFormed.resLoan_iff.mp hmeta
      obtain ⟨τ, hl, hcompat⟩ :=
        Value.WellFormed.layout_toLLBC hD hΔ hwv (ToLLBC.cases_iff.mp he)
      have hlink := hasType_layout_compat hD hwv ht
      have hcf := hpc.symm.trans hpf
      have hview : BC.Compat D (.resLoan α p c β f) (.mutLoan β f) :=
        .resLoan rfl hpc hcf (.symm (.mutLoan rfl hcf.symm))
      exact ⟨τ, hl, (hcompat.trans hlink).trans
        (Call.compat_subst hD hsource.arityOk hview).symm⟩
  | cyclicResLoan vis ℓ Α_c β₀ β f ts v =>
      obtain ⟨τ, w_c, rfl, he', hAnn⟩ := ToLLBC.cases_iff.mp he
      obtain ⟨hle, hhidden, hs, hwv, hforget, hf, hts⟩ := hw
      have hc := hAnn.symm.trans (sequence_layout_compat hD hf hs)
      refine ⟨τ, by simp [LLBC.Value.HasLayout, LLBC.Value.layout], ?_⟩
      cases vis with
      | false => simpa only [Value.toBC] using hc
      | true =>
          simp only [Value.toBC, BC.Value.subst]
          exact (BC.Compat.mutLoan rfl hc.symm).symm
  | virtualMutLoan α₀ α v τ_f τs =>
      rw [ToLLBC.cases_iff] at he
      simp only [Value.WellFormed] at hw
      obtain ⟨hwv, hle, ht, hs, hf, hbase, htail⟩ := hw
      obtain ⟨τ_l, hl, hc⟩ := Value.WellFormed.layout_toLLBC hD hΔ hwv he
      have hlink := hasType_layout_compat hD hwv ht
      have hseq := sequence_layout_compat hD hbase hs
      refine ⟨τ_l, ?_, ?_⟩
      · exact hl
      · simp only [Value.toBC, BC.Value.subst]
        exact BC.Compat.symm (BC.Compat.mutLoan rfl (hc.trans (hlink.trans hseq)).symm)
  | fakeMutLoan α v =>
      rw [ToLLBC.cases_iff] at he
      simp only [Value.WellFormed] at hw
      obtain ⟨τ_l, hl, hc⟩ := Value.WellFormed.layout_toLLBC hD hΔ hw he
      refine ⟨τ_l, ?_, ?_⟩
      · exact hl
      · simp only [Value.toBC, BC.Value.subst]
        exact BC.Compat.symm (BC.Compat.mutLoan rfl hc.symm)
  | shrLoan vis ℓ α v =>
      rw [ToLLBC.cases_iff] at he
      obtain ⟨w_c, rfl, he⟩ := he
      simp only [Value.WellFormed] at hw
      obtain ⟨τ_l, hl, hc⟩ := Value.WellFormed.layout_toLLBC hD hΔ hw.2 he
      simp only [LLBC.Value.HasLayout] at hl
      refine ⟨τ_l, ?_, ?_⟩
      · simpa only [LLBC.Value.HasLayout, LLBC.Value.layout] using hl
      · cases vis with
        | false => simpa only [Value.toBC] using hc
        | true =>
            simp only [Value.toBC, BC.Value.subst]
            exact BC.Compat.symm (BC.Compat.shrLoan rfl hc.symm)
  | shrBorrow ℓ α₀ τ₀ α τ =>
      rw [ToLLBC.cases_iff] at he
      obtain ⟨τ', rfl, hAnn⟩ := he
      refine ⟨.shrBorrow none τ', ?_, ?_⟩
      · simp [LLBC.Value.HasLayout, LLBC.Value.layout, LLBC.erasedLifetime]
      · simp only [Value.toBC, BC.Value.subst]
        exact .shrBorrow rfl rfl hAnn.symm
  | deadShrBorrow α τ ov =>
      cases ov with
      | none =>
          rw [ToLLBC.cases_iff] at he
          obtain ⟨τ_l, rfl, hAnn⟩ := he
          refine ⟨τ_l, ?_, ?_⟩
          · simp [LLBC.Value.HasLayout, LLBC.Value.layout]
          · simpa only [Value.toBC] using hAnn.symm
      | some v =>
          rw [ToLLBC.cases_iff] at he
          simp only [Value.WellFormed] at hw
          obtain ⟨hd, ht, hf, hwv, hτ⟩ := hw
          obtain ⟨τ_l, hl, hc⟩ := Value.WellFormed.layout_toLLBC hD hΔ hwv he
          have hlink := compatType_layout_compat hD hwv ht
          exact ⟨τ_l, hl,
            by simpa only [Value.toBC] using hc.trans hlink⟩
  | box v =>
      rw [ToLLBC.cases_iff] at he
      obtain ⟨id_box, w_c, rfl, he⟩ := he
      simp only [Value.WellFormed] at hw
      obtain ⟨τ_l, hl, hc⟩ := Value.WellFormed.layout_toLLBC hD hΔ hw he
      simp only [LLBC.Value.HasLayout] at hl
      refine ⟨.box τ_l, ?_, ?_⟩
      · simp [LLBC.Value.HasLayout, LLBC.Value.layout, hl]
      · simp only [Value.toBC, BC.Value.subst]
        exact .box rfl rfl hc
  | adt T n cons αs τs vs =>
      rw [ToLLBC.cases_iff] at he
      obtain ⟨τs', ws, rfl, hAnn, he⟩ := he
      have hwBC := hw.toBC
      simp only [Value.WellFormed] at hw
      obtain ⟨⟨T_d, hd, hshape, hα, hτ, hvalid, hfields⟩, hvs, hwargs⟩ := hw
      have hfoldWF : BC.Value.WellFormed D Δ.toBC
          (.adt T (List.replicate T_d.lifetimes.length none) τs) :=
        BC.Value.WellFormed.adt_iff.mpr
          ⟨⟨T_d, hd, by simp, hτ.symm⟩, hwargs⟩
      have hfold : BC.Compat D (Value.adt T n cons αs τs vs).toBC
          (.adt T (List.replicate T_d.lifetimes.length none) τs) := by
        apply BC.Compat.ofShape hwBC hfoldWF
        cases cons with
        | false =>
            cases αs with
            | none => simp [Value.toBC, BC.Value.shape]
            | some lfts => simp [Value.toBC, BC.Value.shape]
        | true => simp [Value.toBC, BC.Value.shape]
      have hfold' := Call.compat_subst (σ := Δ.layoutSubst) hD hwBC.arityOk hfold
      have hheader : BC.Compat D
          (.adt T (List.replicate T_d.lifetimes.length LLBC.erasedLifetime)
            τs')
          ((BC.Value.adt T (List.replicate T_d.lifetimes.length none) τs).subst Δ.layoutSubst) := by
        simp only [BC.Value.subst]
        refine .adt rfl rfl ?_ ?_ ?_
        · simp only [List.length_replicate, List.length_map]
        · simpa only [List.length_map] using hAnn.length_eq.symm
        · intro j hj
          have hi : j < τs.length := by simpa only [hAnn.length_eq] using hj
          simpa only [List.get_eq_getElem, List.getElem_map] using (hAnn.get hi hj).symm
      refine ⟨.adt T (List.replicate T_d.lifetimes.length LLBC.erasedLifetime)
        τs', ?_, hheader.trans hfold'.symm⟩
      simp only [BC.DeclCtx.HasTypeDecl] at hd
      simp [LLBC.Value.HasLayout, LLBC.Value.layout, hd]
  | bot ov τ =>
      cases ov with
      | none =>
          rw [ToLLBC.cases_iff] at he
          obtain ⟨τ', rfl, hAnn⟩ := he
          refine ⟨τ', ?_, ?_⟩
          · simp [LLBC.Value.HasLayout, LLBC.Value.layout]
          · simp only [Value.toBC, BC.Value.subst]
            exact BC.Compat.symm (BC.Compat.bot rfl hAnn)
      | some v =>
          rw [ToLLBC.cases_iff] at he
          simp only [Value.WellFormed] at hw
          obtain ⟨hf, ht, hwv, hτ⟩ := hw
          obtain ⟨τ_l, hl, hc⟩ := Value.WellFormed.layout_toLLBC hD hΔ hwv he
          have hlink := compatType_layout_compat hD hwv ht
          refine ⟨τ_l, ?_, ?_⟩
          · exact hl
          · simp only [Value.toBC, BC.Value.subst]
            exact BC.Compat.symm (BC.Compat.bot rfl (hc.trans hlink).symm)
termination_by sizeOf v

theorem Values.WellFormed.layout_toLLBC {D : BC.DeclCtx} {Δ : TyVarCtx}
    {Γ : BC.LftCtx} {Α : BC.LftSet} {allowDead : Bool} {vs : List Value} {ws : List LLBC.Value}
    (hD : D.WellFormed) (hΔ : TyVarCtx.WellFormed D Δ Γ)
    (hw : Values.WellFormed D Δ Γ Α vs allowDead) (he : List.Forall₂ (ToLLBC D Δ) vs ws) :
    ∃ τs, ws.mapM (LLBC.Value.layout D) = some τs ∧
      List.Forall₂ (BC.Compat D) τs (vs.map (fun v => v.toBC.subst Δ.layoutSubst)) := by
  cases vs with
  | nil => cases he; exact ⟨[], rfl, .nil⟩
  | cons v vs =>
      cases he with
      | cons hv hs =>
          simp only [Values.WellFormed] at hw
          obtain ⟨τ, hl, hc⟩ := Value.WellFormed.layout_toLLBC hD hΔ hw.1 hv
          obtain ⟨τs, hls, hcs⟩ := Values.WellFormed.layout_toLLBC hD hΔ hw.2 hs
          simp only [LLBC.Value.HasLayout] at hl
          refine ⟨τ :: τs, ?_, .cons hc hcs⟩
          simp [List.mapM_cons, hl, hls]
termination_by sizeOf vs

end

/-- Transport a source field compatibility check to the supplied target value. -/
theorem CompatType.toLLBC {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : BC.LftCtx}
    {Α : BC.LftSet} {allowDead : Bool} {v : Value} {w : LLBC.Value} {τ : BC.Value}
    (hD : D.WellFormed) (hΔ : TyVarCtx.WellFormed D Δ Γ)
    (hw : v.WellFormed D Δ Γ Α allowDead) (ht : CompatType D v τ)
    (he : ToLLBC D Δ v w) : w.Compatible D (τ.subst Δ.layoutSubst) := by
  obtain ⟨τ_l, hl, hc⟩ := hw.layout_toLLBC hD hΔ he
  exact ⟨τ_l, hl, hc.trans (compatType_layout_compat hD hw ht)⟩

private theorem weak_compat_layout {D : BC.DeclCtx} {Δ : TyVarCtx}
    {v : Value} {τ : BC.Value} (hD : D.WellFormed) (hw : v.WeakWellFormed D Δ)
    (ht : CompatType D v τ) :
    BC.Compat D (v.toBC.subst Δ.layoutSubst) (τ.subst Δ.layoutSubst) := by
  exact Call.compat_subst hD hw.toBC.arityOk ht

private theorem weak_sequence_layout {D : BC.DeclCtx} {Δ : TyVarCtx}
    {τ : BC.Value} {ts : List BC.Value} (hD : D.WellFormed)
    (hτ : τ.WellFormed D Δ.toBC)
    (ht : ∀ t ∈ ts, t.WellFormed D Δ.toBC ∧ BC.Compat D τ t) :
    BC.Compat D (τ.subst Δ.layoutSubst) ((latestFuture τ ts).subst Δ.layoutSubst) :=
  Call.compat_subst hD hτ.arityOk (weak_latestFuture hτ ht).2

mutual

theorem Value.WeakWellFormed.layout_toLLBC {D : BC.DeclCtx} {Δ : TyVarCtx}
    {Γ : BC.LftCtx} {v : Value} {w : LLBC.Value}
    (hD : D.WellFormed) (hΔ : TyVarCtx.WellFormed D Δ Γ)
    (hw : v.WeakWellFormed D Δ) (he : ToLLBC D Δ v w) :
    ∃ τ_l, LLBC.Value.HasLayout D w τ_l ∧
      BC.Compat D τ_l (v.toBC.subst Δ.layoutSubst) := by
  cases v with
  | ifThenElse s b child other =>
      obtain ⟨τ_l, hl, hc⟩ :=
        Value.WeakWellFormed.layout_toLLBC hD hΔ hw.1 (ToLLBC.cases_iff.mp he)
      have ho := weak_compat_layout hD hw.1 hw.2.2
      refine ⟨τ_l, hl, ?_⟩
      cases b with
      | false =>
          simp only [Value.toBC, Bool.false_eq_true, if_false, BC.Value.subst]
          exact (BC.Compat.ifThenElse rfl (ho.symm.trans hc.symm) hc.symm).symm
      | true =>
          simp only [Value.toBC, if_true, BC.Value.subst]
          exact (BC.Compat.ifThenElse rfl hc.symm (ho.symm.trans hc.symm)).symm
  | lit tag lv =>
      rw [ToLLBC.cases_iff] at he
      subst w
      refine ⟨lv.lit.toType, ?_, ?_⟩
      · simp [LLBC.Value.HasLayout, LLBC.Value.layout]
      · cases tag with
        | none => simpa only [Value.toBC, BC.Value.subst] using literal_layout_compat (D := D) lv
        | some tag =>
            obtain ⟨s, visible⟩ := tag
            cases visible with
            | false =>
                simpa only [Value.toBC, BC.Value.subst] using literal_layout_compat (D := D) lv
            | true =>
                simp only [Value.toBC, BC.Value.subst]
                exact (literal_layout_compat lv).trans (BC.Compat.symbolic rfl (.refl rfl)).symm
  | var name v =>
      rw [ToLLBC.cases_iff] at he
      obtain ⟨τ, hlookup, hτ, ht, hwv⟩ := hw
      obtain ⟨τ_l, hl, hc⟩ := Value.WeakWellFormed.layout_toLLBC hD hΔ hwv he
      have hlink := weak_compat_layout hD hwv ht
      have hfixed := subst_layout_noVar Δ τ (hΔ.concrete hlookup)
      have hvar : (BC.Value.var name).subst Δ.layoutSubst = τ := by
        simp [BC.Value.subst, TyVarCtx.layoutSubst, hlookup]
      exact ⟨τ_l, hl, by simpa only [Value.toBC, hvar, hfixed] using hc.trans hlink⟩
  | tuple vs =>
      rw [ToLLBC.cases_iff] at he
      obtain ⟨ws, rfl, he⟩ := he
      simp only [Value.WeakWellFormed] at hw
      obtain ⟨τs, hl, hc⟩ := Values.WeakWellFormed.layout_toLLBC hD hΔ hw he
      refine ⟨.tuple τs, ?_, ?_⟩
      · simp [LLBC.Value.HasLayout, LLBC.Value.layout, hl]
      · simpa [Value.toBC, BC.Value.subst, List.map_map, Function.comp_def] using tuple_compat hc
  | mutLoan vis ℓ α₀ α τ ts | cyclicMutLoan vis ℓ Α_c α τ ts =>
      rw [ToLLBC.cases_iff] at he
      obtain ⟨τ_l, rfl, hAnn⟩ := he
      obtain ⟨hbase, htail⟩ := hw
      have hc := hAnn.symm.trans (weak_sequence_layout hD hbase htail)
      refine ⟨τ_l, ?_, ?_⟩
      · simp [LLBC.Value.HasLayout, LLBC.Value.layout]
      · cases vis with
        | false => simpa only [Value.toBC] using hc
        | true =>
            simp only [Value.toBC, BC.Value.subst]
            exact (BC.Compat.mutLoan rfl hc.symm).symm
  | mutBorrow ℓ α₀ α τ_0 τ v =>
      rw [ToLLBC.cases_iff] at he
      obtain ⟨w_c, rfl, he⟩ := he
      obtain ⟨ht, hwv, hτ⟩ := hw
      obtain ⟨τ_l, hl, hc⟩ := Value.WeakWellFormed.layout_toLLBC hD hΔ hwv he
      have hp := weak_compat_layout hD hwv ht
      simp only [LLBC.Value.HasLayout] at hl
      refine ⟨.mutBorrow none τ_l τ_l, ?_, ?_⟩
      · simp [LLBC.Value.HasLayout, LLBC.Value.layout, hl, LLBC.erasedLifetime]
      · simp only [Value.toBC, BC.Value.subst]
        exact .mutBorrow rfl rfl (hc.trans hp) hc
  | deadMutBorrow α tp tc ov =>
      cases ov with
      | none =>
          rw [ToLLBC.cases_iff] at he
          obtain ⟨τ_l, rfl, hAnn⟩ := he
          refine ⟨τ_l, ?_, ?_⟩
          · simp [LLBC.Value.HasLayout, LLBC.Value.layout]
          · simpa only [Value.toBC] using hAnn.symm
      | some v =>
          rw [ToLLBC.cases_iff] at he
          obtain ⟨hcpc, ht, hwv, hp, hcur⟩ := hw
          obtain ⟨τ_l, hl, hc⟩ := Value.WeakWellFormed.layout_toLLBC hD hΔ hwv he
          exact ⟨τ_l, hl,
            by simpa only [Value.toBC] using hc.trans (weak_compat_layout hD hwv ht)⟩
  | cyclicMutBorrow ℓ Α_c α tp tc v =>
      rw [ToLLBC.cases_iff] at he
      obtain ⟨τ_l, w_c, rfl, hAnn, he⟩ := he
      refine ⟨τ_l, ?_, ?_⟩
      · simp [LLBC.Value.HasLayout, LLBC.Value.layout]
      · simpa only [Value.toBC] using hAnn.symm
  | resBorrow res_b ℓ α₀ α p ts β₀ β f₀ f =>
      obtain ⟨τ, rfl, hAnn⟩ := ToLLBC.cases_iff.mp he
      obtain ⟨hpf, hp, hf, hfpin, hwfpin, hs⟩ := hw
      have hc := weak_sequence_layout hD hp hs
      have hpf' := Call.compat_subst (σ := Δ.layoutSubst) hD hp.arityOk hpf
      refine ⟨.mutBorrow none τ τ, by simp [LLBC.Value.HasLayout, LLBC.Value.layout,
        LLBC.erasedLifetime], ?_⟩
      cases res_b with
      | false =>
          simp only [Value.toBC, BC.Value.subst]
          exact (BC.Compat.mutBorrow rfl rfl
            (hpf'.symm.trans hAnn) (hc.symm.trans hAnn)).symm
      | true =>
          simp only [Value.toBC, BC.Value.subst]
          exact (BC.Compat.resBorrow rfl
            (.mutBorrow rfl rfl (hpf'.symm.trans hAnn) (hc.symm.trans hAnn))).symm
  | cyclicResBorrow ℓ Α_c β₀ β f₀ f p ts =>
      obtain ⟨τ, rfl, hAnn⟩ := ToLLBC.cases_iff.mp he
      obtain ⟨hfp, hf, hfpin, hwfpin, hp, hs⟩ := hw
      have hc := weak_sequence_layout hD hp hs
      have hfp' := Call.compat_subst (σ := Δ.layoutSubst) hD hf.arityOk hfp
      refine ⟨.mutBorrow none τ τ, by simp [LLBC.Value.HasLayout, LLBC.Value.layout,
        LLBC.erasedLifetime], ?_⟩
      simp only [Value.toBC, BC.Value.subst]
      exact .mutBorrow rfl rfl (hAnn.symm.trans hfp'.symm) (hAnn.symm.trans hc)
  | activatedResBorrow α p β f v =>
      have hsource := hw.toBC
      simp only [Value.toBC] at hsource ⊢
      obtain ⟨hmeta, hwv, ht⟩ := hw
      obtain ⟨τ, hl, hc⟩ :=
        Value.WeakWellFormed.layout_toLLBC hD hΔ hwv (ToLLBC.cases_iff.mp he)
      have hlink := weak_compat_layout hD hwv ht
      have hview : BC.Compat D (.resBorrow α p β f) (.mutBorrow β f p) :=
        .resBorrow rfl (.refl rfl)
      exact ⟨τ, hl, (hc.trans hlink).trans
        (Call.compat_subst hD hsource.arityOk hview).symm⟩
  | resLoan res ℓ α₀ α p v vis β₀ β f ts =>
      have hsource := hw.toBC
      obtain ⟨τ, w_c, rfl, he', hAnn⟩ := ToLLBC.cases_iff.mp he
      obtain ⟨hwv, hcp, hpf, hp, hf, hs⟩ := hw
      have hseq := (weak_latestFuture hf hs).2
      have hcurrent : BC.Compat D v.toBC f := hcp.trans hpf
      have hview : BC.Compat D
          (Value.resLoan res ℓ α₀ α p v vis β₀ β f ts).toBC f := by
        cases res with
        | false =>
            cases vis with
            | false => simpa only [Value.toBC] using hseq.symm
            | true => simp only [Value.toBC]; exact .mutLoan rfl hseq.symm
        | true => simp only [Value.toBC]; exact .resLoan rfl hcp.symm (hcurrent.trans hseq) hcurrent
      exact ⟨τ, by simp [LLBC.Value.HasLayout, LLBC.Value.layout],
        hAnn.symm.trans (Call.compat_subst hD hsource.arityOk hview).symm⟩
  | activatedResLoan α p c β f v =>
      have hsource := hw.toBC
      simp only [Value.toBC] at hsource ⊢
      obtain ⟨hmeta, hwv, ht⟩ := hw
      obtain ⟨hpc, hpf, hp, hc, hf⟩ := BC.Value.WellFormed.resLoan_iff.mp hmeta
      obtain ⟨τ, hl, hcompat⟩ :=
        Value.WeakWellFormed.layout_toLLBC hD hΔ hwv (ToLLBC.cases_iff.mp he)
      have hlink := weak_compat_layout hD hwv ht
      have hcf := hpc.symm.trans hpf
      have hview : BC.Compat D (.resLoan α p c β f) (.mutLoan β f) :=
        .resLoan rfl hpc hcf (.symm (.mutLoan rfl hcf.symm))
      exact ⟨τ, hl, (hcompat.trans hlink).trans
        (Call.compat_subst hD hsource.arityOk hview).symm⟩
  | cyclicResLoan vis ℓ Α_c β₀ β f ts v =>
      obtain ⟨τ, w_c, rfl, he', hAnn⟩ := ToLLBC.cases_iff.mp he
      obtain ⟨hwv, hf, hs⟩ := hw
      have hc := hAnn.symm.trans (weak_sequence_layout hD hf hs)
      refine ⟨τ, by simp [LLBC.Value.HasLayout, LLBC.Value.layout], ?_⟩
      cases vis with
      | false => simpa only [Value.toBC] using hc
      | true =>
          simp only [Value.toBC, BC.Value.subst]
          exact (BC.Compat.mutLoan rfl hc.symm).symm
  | virtualMutLoan α₀ α v τ ts =>
      rw [ToLLBC.cases_iff] at he
      obtain ⟨hwv, ht, hbase, htail⟩ := hw
      obtain ⟨τ_l, hl, hc⟩ := Value.WeakWellFormed.layout_toLLBC hD hΔ hwv he
      have hlink := weak_compat_layout hD hwv ht
      have hseq := weak_sequence_layout hD hbase htail
      refine ⟨τ_l, hl, ?_⟩
      simp only [Value.toBC, BC.Value.subst]
      exact (BC.Compat.mutLoan rfl (hc.trans (hlink.trans hseq)).symm).symm
  | fakeMutLoan α v =>
      rw [ToLLBC.cases_iff] at he
      simp only [Value.WeakWellFormed] at hw
      obtain ⟨τ_l, hl, hc⟩ := Value.WeakWellFormed.layout_toLLBC hD hΔ hw he
      refine ⟨τ_l, hl, ?_⟩
      simp only [Value.toBC, BC.Value.subst]
      exact (BC.Compat.mutLoan rfl hc.symm).symm
  | shrLoan vis ℓ α v =>
      rw [ToLLBC.cases_iff] at he
      obtain ⟨w_c, rfl, he⟩ := he
      simp only [Value.WeakWellFormed] at hw
      obtain ⟨τ_l, hl, hc⟩ := Value.WeakWellFormed.layout_toLLBC hD hΔ hw he
      refine ⟨τ_l, ?_, ?_⟩
      · simpa only [LLBC.Value.HasLayout, LLBC.Value.layout] using hl
      · cases vis with
        | false => simpa only [Value.toBC] using hc
        | true =>
            simp only [Value.toBC, BC.Value.subst]
            exact (BC.Compat.shrLoan rfl hc.symm).symm
  | shrBorrow ℓ α₀ τ₀ α τ =>
      rw [ToLLBC.cases_iff] at he
      obtain ⟨τ', rfl, hAnn⟩ := he
      refine ⟨.shrBorrow none τ', ?_, ?_⟩
      · simp [LLBC.Value.HasLayout, LLBC.Value.layout, LLBC.erasedLifetime]
      · simp only [Value.toBC, BC.Value.subst]
        exact .shrBorrow rfl rfl hAnn.symm
  | deadShrBorrow α τ ov =>
      cases ov with
      | none =>
          rw [ToLLBC.cases_iff] at he
          obtain ⟨τ_l, rfl, hAnn⟩ := he
          refine ⟨τ_l, ?_, ?_⟩
          · simp [LLBC.Value.HasLayout, LLBC.Value.layout]
          · simpa only [Value.toBC] using hAnn.symm
      | some v =>
          rw [ToLLBC.cases_iff] at he
          obtain ⟨ht, hwv, hτ⟩ := hw
          obtain ⟨τ_l, hl, hc⟩ := Value.WeakWellFormed.layout_toLLBC hD hΔ hwv he
          exact ⟨τ_l, hl,
            by simpa only [Value.toBC] using hc.trans (weak_compat_layout hD hwv ht)⟩
  | box v =>
      rw [ToLLBC.cases_iff] at he
      obtain ⟨id_box, w_c, rfl, he⟩ := he
      simp only [Value.WeakWellFormed] at hw
      obtain ⟨τ_l, hl, hc⟩ := Value.WeakWellFormed.layout_toLLBC hD hΔ hw he
      simp only [LLBC.Value.HasLayout] at hl
      refine ⟨.box τ_l, ?_, ?_⟩
      · simp [LLBC.Value.HasLayout, LLBC.Value.layout, hl]
      · simp only [Value.toBC, BC.Value.subst]
        exact .box rfl rfl hc
  | adt T tag cons αs ts vs =>
      rw [ToLLBC.cases_iff] at he
      obtain ⟨ts', ws, rfl, hAnn, he⟩ := he
      have hwBC := hw.toBC
      obtain ⟨⟨Td, hd, hshape, hα, ht, hn, hfields⟩, hvs, hwargs⟩ := hw
      have hheader : BC.Value.WellFormed D Δ.toBC
          (.adt T (List.replicate Td.lifetimes.length none) ts) :=
        BC.Value.WellFormed.adt_iff.mpr
          ⟨⟨Td, hd, by simp, ht.symm⟩, hwargs⟩
      have hfold : BC.Compat D (Value.adt T tag cons αs ts vs).toBC
          (.adt T (List.replicate Td.lifetimes.length none) ts) := by
        apply BC.Compat.ofShape hwBC hheader
        cases cons with
        | false =>
            cases αs with
            | none => simp [Value.toBC, BC.Value.shape]
            | some lfts => simp [Value.toBC, BC.Value.shape]
        | true => simp [Value.toBC, BC.Value.shape]
      have hfold' := Call.compat_subst (σ := Δ.layoutSubst) hD hwBC.arityOk hfold
      have hhead : BC.Compat D (.adt T (List.replicate Td.lifetimes.length LLBC.erasedLifetime) ts')
          ((BC.Value.adt T (List.replicate Td.lifetimes.length none) ts).subst Δ.layoutSubst) := by
        simp only [BC.Value.subst]
        refine .adt rfl rfl ?_ ?_ ?_
        · simp only [List.length_replicate, List.length_map]
        · simpa only [List.length_map] using hAnn.length_eq.symm
        · intro j hj
          have hj' : j < ts.length := by simpa only [hAnn.length_eq] using hj
          simpa only [List.get_eq_getElem, List.getElem_map] using (hAnn.get hj' hj).symm
      refine ⟨.adt T (List.replicate Td.lifetimes.length LLBC.erasedLifetime) ts',
        ?_, hhead.trans hfold'.symm⟩
      simp only [BC.DeclCtx.HasTypeDecl] at hd
      simp [LLBC.Value.HasLayout, LLBC.Value.layout, hd]
  | bot ov τ =>
      cases ov with
      | none =>
          rw [ToLLBC.cases_iff] at he
          obtain ⟨τ', rfl, hAnn⟩ := he
          refine ⟨τ', ?_, ?_⟩
          · simp [LLBC.Value.HasLayout, LLBC.Value.layout]
          · simp only [Value.toBC, BC.Value.subst]
            exact (BC.Compat.bot rfl hAnn).symm
      | some v =>
          rw [ToLLBC.cases_iff] at he
          obtain ⟨ht, hwv, hτ⟩ := hw
          obtain ⟨τ_l, hl, hc⟩ := Value.WeakWellFormed.layout_toLLBC hD hΔ hwv he
          refine ⟨τ_l, hl, ?_⟩
          simp only [Value.toBC, BC.Value.subst]
          exact (BC.Compat.bot rfl (hc.trans (weak_compat_layout hD hwv ht)).symm).symm
termination_by sizeOf v

theorem Values.WeakWellFormed.layout_toLLBC {D : BC.DeclCtx} {Δ : TyVarCtx}
    {Γ : BC.LftCtx} {vs : List Value} {ws : List LLBC.Value}
    (hD : D.WellFormed) (hΔ : TyVarCtx.WellFormed D Δ Γ)
    (hw : Values.WeakWellFormed D Δ vs) (he : List.Forall₂ (ToLLBC D Δ) vs ws) :
    ∃ τs, ws.mapM (LLBC.Value.layout D) = some τs ∧
      List.Forall₂ (BC.Compat D) τs (vs.map (fun v => v.toBC.subst Δ.layoutSubst)) := by
  cases vs with
  | nil => cases he; exact ⟨[], rfl, .nil⟩
  | cons v vs =>
      cases he with
      | cons hv hs =>
          simp only [Values.WeakWellFormed] at hw
          obtain ⟨τ, hl, hc⟩ := Value.WeakWellFormed.layout_toLLBC hD hΔ hw.1 hv
          obtain ⟨ts, hls, hcs⟩ := Values.WeakWellFormed.layout_toLLBC hD hΔ hw.2 hs
          simp only [LLBC.Value.HasLayout] at hl
          refine ⟨τ :: ts, ?_, .cons hc hcs⟩
          simp [List.mapM_cons, hl, hls]
termination_by sizeOf vs

end

theorem CompatType.toLLBC_weak {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : BC.LftCtx}
    {v : Value} {w : LLBC.Value} {τ : BC.Value}
    (hD : D.WellFormed) (hΔ : TyVarCtx.WellFormed D Δ Γ)
    (hw : v.WeakWellFormed D Δ) (ht : CompatType D v τ)
    (he : ToLLBC D Δ v w) : w.Compatible D (τ.subst Δ.layoutSubst) := by
  obtain ⟨τ_l, hl, hc⟩ := hw.layout_toLLBC hD hΔ he
  exact ⟨τ_l, hl, hc.trans (weak_compat_layout hD hw ht)⟩

theorem _root_.BorrowCheck.LLBC.SimInv.layout_toLLBC {D : BC.DeclCtx} {Δ : TyVarCtx}
    {Γ : BC.LftCtx} {Ω : Env} {π : Path} {v : Value} {w : LLBC.Value}
    (hinv : LLBC.SimInv D Δ Γ Ω) (hr : EnvRead Ω π v) (he : ToLLBC D Δ v w) :
    ∃ τ_l, LLBC.Value.HasLayout D w τ_l ∧
      BC.Compat D τ_l (v.toBC.subst Δ.layoutSubst) := by
  exact Value.WeakWellFormed.layout_toLLBC hinv.1.declsWf hinv.1.tyVarsWf (hinv.1.read hr) he

end BorrowCheck.LLBCA

end
