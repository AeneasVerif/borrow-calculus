module

public import BorrowCheck.LLBCA.Proofs.Sim.Call.Source.SourceAccess
import all BorrowCheck.BC.Proofs.SubstDecl

@[expose] public section

namespace BorrowCheck.LLBCA.Call

open private BorrowCheck.BC.Compat.cons_of_wellFormedL
  from BorrowCheck.BC.Proofs.SubstDecl

theorem layout_compat_of_wellFormed
    {D : BC.DeclCtx} {Δ : BC.TyVarCtx} {v w : BC.Value}
    (h : BC.Value.LayoutEquivalent D v w) (hw : v.WellFormedL D Δ) (hlc : v.LCv []) :
    BC.Compat D v w := by
  induction h with
  | refl he => exact .refl he
  | tuple hv hw' hlen hs ih =>
      subst hv
      subst hw'
      simp only [BC.Value.WellFormedL] at hw
      simp only [BC.Value.LCv, BC.Values.LCv_iff] at hlc
      exact .tuple rfl rfl hlen (fun i hi =>
        ih i hi (hw _ (List.getElem_mem hi)) (hlc _ (List.getElem_mem hi)))
  | fnPtr hv hw' hlen hs h ihs ih =>
    -- TODO(port): proof not yet ported to the open-binders rules (function-pointer binders opened at fresh lifetimes).
    sorry
  | mutBorrow hv hw' hp hc ihp ihc =>
      subst hv
      subst hw'
      simp only [BC.Value.WellFormedL] at hw
      simp only [BC.Value.LCv] at hlc
      obtain ⟨a, rfl⟩ := BC.LftVar.exists_monadLift_of_closed hlc.1
      exact .mutBorrow rfl rfl (ihp hw.2.1 hlc.2.1) (ihc hw.2.2 hlc.2.2)
  | shrBorrow hv hw' h ih =>
      subst hv
      subst hw'
      simp only [BC.Value.WellFormedL] at hw
      simp only [BC.Value.LCv] at hlc
      obtain ⟨a, rfl⟩ := BC.LftVar.exists_monadLift_of_closed hlc.1
      exact .shrBorrow rfl rfl (ih hw hlc.2)
  | mutLoan hv hw' h ih =>
      subst hv
      subst hw'
      simp only [BC.Value.WellFormedL] at hw
      simp only [BC.Value.LCv] at hlc
      obtain ⟨a, rfl⟩ := BC.LftVar.exists_monadLift_of_closed hlc.1
      exact (BC.Compat.mutLoan rfl (ih hw hlc.2)).trans (BC.Compat.mutLoan rfl (.refl rfl)).symm
  | shrLoan hv hw' h ih =>
      subst hv
      subst hw'
      simp only [BC.Value.WellFormedL] at hw
      simp only [BC.Value.LCv] at hlc
      obtain ⟨a, rfl⟩ := BC.LftVar.exists_monadLift_of_closed hlc.1
      exact (BC.Compat.shrLoan rfl (ih hw hlc.2)).trans (BC.Compat.shrLoan rfl (.refl rfl)).symm
  | resBorrow hv hw' hp hf ihp ihf =>
      subst hv
      subst hw'
      simp only [BC.Value.WellFormedL] at hw
      simp only [BC.Value.LCv] at hlc
      obtain ⟨a, rfl⟩ := BC.LftVar.exists_monadLift_of_closed hlc.1
      obtain ⟨c, rfl⟩ := BC.LftVar.exists_monadLift_of_closed hlc.2.2.1
      exact (BC.Compat.resBorrow rfl
        (.mutBorrow rfl rfl (ihf hw.2.2 hlc.2.2.2) (ihp hw.2.1 hlc.2.1))).trans
        (BC.Compat.resBorrow rfl (.refl rfl)).symm
  | resLoan hv hw' hp hc hf ihp ihc ihf =>
      subst hv
      subst hw'
      simp only [BC.Value.WellFormedL] at hw
      simp only [BC.Value.LCv] at hlc
      obtain ⟨a, rfl⟩ := BC.LftVar.exists_monadLift_of_closed hlc.1
      obtain ⟨b, rfl⟩ := BC.LftVar.exists_monadLift_of_closed hlc.2.2.2.1
      have hpp := ihp hw.2.2.1 hlc.2.1
      have hcc := ihc hw.2.2.2.1 hlc.2.2.1
      have hff := ihf hw.2.2.2.2 hlc.2.2.2.2
      have hpc := hpp.symm.trans (hw.1.trans hcc)
      have hcf := hcc.symm.trans (hw.1.symm.trans (hw.2.1.trans hff))
      exact (BC.Compat.resLoan rfl hw.1 (hw.1.symm.trans hw.2.1) hcc).trans
        (BC.Compat.resLoan rfl hpc hcf (.refl rfl)).symm
  | box hv hw' h ih =>
      subst hv
      subst hw'
      simp only [BC.Value.WellFormedL] at hw
      simp only [BC.Value.LCv] at hlc
      exact .box rfl rfl (ih hw hlc)
  | adt hv hw' hd hlen hs ih =>
      subst hv
      subst hw'
      simp only [BC.Value.WellFormedL] at hw
      simp only [BC.Value.LCv, BC.Values.LCv_iff] at hlc
      obtain ⟨αs, rfl⟩ := BC.LftVar.exists_map_ofOpt_of_closed hlc.1
      exact .adt rfl rfl rfl hlen (fun i hi =>
        ih i hi (hw.2 _ (List.getElem_mem hi)) (hlc.2 _ (List.getElem_mem hi)))
  | cons hv hw' hlenτ hargs hlen hs ih =>
      subst hv
      subst hw'
      simp only [BC.Value.LCv, BC.Values.LCv_iff] at hlc
      exact BC.Compat.cons_of_wellFormedL hw hlenτ hargs hlen
        (fun i hi => ih i hi ((BC.Value.WellFormedL.cons_iff.mp hw).2.2 _
          (List.getElem_mem hi)) (hlc _ (List.getElem_mem hi)))
  | bot hv hw' hc =>
      subst hv
      subst hw'
      exact (BC.Compat.bot rfl hc).trans (BC.Compat.bot rfl (.refl rfl)).symm
  | ifThenElse hv hw' h₀ h₁ ih₀ ih₁ =>
      subst hv
      subst hw'
      simp only [BC.Value.WellFormedL] at hw
      simp only [BC.Value.LCv] at hlc
      have hc₀ := ih₀ hw.2.1 hlc.1
      have hc₁ := ih₁ hw.2.2 hlc.2
      exact (BC.Compat.ifThenElse rfl hc₀ (hw.1.symm.trans hc₀)).trans
        (BC.Compat.ifThenElse rfl (.refl rfl) (hc₁.symm.trans (hw.1.symm.trans hc₀))).symm

theorem layout_wellFormed
    {D : BC.DeclCtx} {Δ : BC.TyVarCtx} {v w : BC.Value}
    (hD : D.WellFormed) (h : BC.Value.LayoutEquivalent D v w)
    (hw : v.WellFormedL D Δ) (hlc : v.LCv []) : w.WellFormedL D Δ :=
  ((layout_compat_of_wellFormed h hw hlc).wellFormedL_iff hD).mp hw

theorem source_fieldTypes_instantiate_layout
    {D : BC.DeclCtx} {Δ_s Δ : BC.TyVarCtx} {T : String} {T_d : BC.TypeDecl}
    {αs : List (Option Lifetime)} {ts : List BC.Value} {n : Nat}
    (ν : SymbolId → SymbolId) (σ : BC.Subst) (η : Equiv.Perm SymbolId)
    (hη : ∀ a ∈ Δ_s.names,
      (σ.applyTy a).substSymbols η = (σ.applyTy a).substSymbols ν)
    (hD : D.WellFormed)
    (hd : D.HasTypeDecl T T_d) (hn : n < T_d.constructors.length)
    (hw : (BC.Value.adt T (αs.map BC.LftVar.ofOpt) ts).WellFormedV D Δ_s)
    (hi : ∀ v ∈ ts, (instantiateValueWithSymbols ν σ v).WellFormedV D Δ)
    (k : Nat) (hk : k < (T_d.fieldTypes n αs ts).length) :
    BC.Value.LayoutEquivalent D
      (instantiateValueWithSymbols ν σ (T_d.fieldTypes n αs ts)[k])
      ((T_d.fieldTypes n (αs.map (Option.map σ.applyLft))
        (ts.map (instantiateValueWithSymbols ν σ)))[k]'(by
          simpa only [BC.TypeDecl.fieldTypes, List.length_map] using hk)) := by
  let tsθ := ts.map (BC.Value.substSymbols η.symm)
  let tsσ := tsθ.map (BC.Value.subst σ)
  let αsσ := αs.map (Option.map σ.applyLft)
  obtain ⟨⟨U_d, hu, hα, hτ⟩, hargs⟩ := BC.Value.WellFormedL.adt_iff.mp hw.toL
  cases hd.unique hu
  have hconj (v : BC.Value) (hv : v.WellFormedL D Δ_s) :
      ((v.substSymbols η.symm).subst σ).substSymbols η =
        instantiateValueWithSymbols ν σ v :=
    instantiate_value_conjugate_wellFormed σ ν η hη v hv
  have hargsσ : ∀ v ∈ tsσ, v.WellFormedL D Δ := by
    intro v hv
    obtain ⟨u, hu, rfl⟩ := List.mem_map.mp hv
    obtain ⟨w, hw, rfl⟩ := List.mem_map.mp hu
    have hw' := ((hi w hw).substSymbols η.symm).toL
    rw [← hconj w (hargs w hw)] at hw'
    have hid : (η.symm : SymbolId → SymbolId) ∘ η = id := funext η.symm_apply_apply
    simpa only [BC.Value.substSymbols_comp, hid, BC.Value.substSymbols_id] using hw'
  have hwθ : (BC.Value.adt T (αs.map BC.LftVar.ofOpt) tsθ).WellFormedL D Δ_s := by
    simpa only [BC.Value.substSymbols] using hw.toL.substSymbols hw.1 η.symm
  -- The closedness of the type arguments relies on the convention-fix gap
  -- `BC.Value.WellFormedL.adt_args_closed` (TransFree).
  have hclts : ∀ v ∈ ts, v.Closed := (BC.Value.WellFormedL.adt_args_closed hw.toL hw.toL).1
  have hwσ : (BC.Value.adt T (αsσ.map BC.LftVar.ofOpt) tsσ).WellFormedL D Δ :=
    BC.Value.WellFormedL.adt_iff.mpr ⟨⟨T_d, hd, by simpa only [αsσ, List.length_map] using hα,
      by simpa only [tsσ, tsθ, List.length_map] using hτ⟩, hargsσ⟩
  have hcltsσ : ∀ v ∈ tsσ, v.Closed := (BC.Value.WellFormedL.adt_args_closed hwσ hwσ).1
  have hkθ : k < (T_d.fieldTypes n αs tsθ).length := by
    simpa only [BC.TypeDecl.fieldTypes, List.length_map] using hk
  have hkσ : k < (T_d.fieldTypes n αsσ tsσ).length := by
    simpa only [BC.TypeDecl.fieldTypes, List.length_map] using hk
  have hfield := BC.TypeDecl.fieldTypes_wellFormedL hD hd hw.toL k hk
  have hfieldθ := BC.TypeDecl.fieldTypes_wellFormedL hD hd hwθ k hkθ
  have hrelθ := BC.TypeDecl.fieldTypes_substSymbols_layoutEquivalent
    η.symm (substSymbols_wf_okRec η.symm hD hτ hargs hclts) hd hn k hk
  have hfieldc := BC.TypeDecl.fieldTypes_LCv (n := n) (αs := αs) hD hd hw.1.2 k hk
  have hrelσ := hrelθ.substRec hD (σ := σ) (hfield.substSymbols hfieldc η.symm) hfieldθ
  have hrelη := hrelσ.substSymbols η
  have hraw : (T_d.fieldTypes n αs tsθ).map (BC.Value.subst σ) =
      T_d.fieldTypes n αsσ tsσ :=
    fieldTypes_subst hD hd (by simpa only [tsθ, List.length_map] using Nat.le_of_eq hτ)
  have hrawAt : (T_d.fieldTypes n αs tsθ)[k].subst σ =
      (T_d.fieldTypes n αsσ tsσ)[k] := by
    have he := congrArg (fun vs : List BC.Value => vs[k]?) hraw
    simpa only [List.getElem?_map, List.getElem?_eq_getElem hkθ,
      List.getElem?_eq_getElem hkσ, Option.map_some, Option.some.injEq] using he
  change BC.Value.LayoutEquivalent D
    (((T_d.fieldTypes n αs ts)[k].substSymbols η.symm).subst σ |>.substSymbols η)
    (((T_d.fieldTypes n αs tsθ)[k].subst σ).substSymbols η) at hrelη
  rw [hrawAt, hconj _ hfield] at hrelη
  have hrel_last := BC.TypeDecl.fieldTypes_substSymbols_layoutEquivalent
    η (substSymbols_wf_okRec η hD (by simpa only [tsσ, tsθ, List.length_map] using hτ) hargsσ
      hcltsσ) hd hn k hkσ
  have hconjArgs : tsσ.map (BC.Value.substSymbols η) =
      ts.map (instantiateValueWithSymbols ν σ) := by
    simp only [tsσ, tsθ, List.map_map]
    apply List.map_congr_left
    intro v hv
    exact hconj v (hargs v hv)
  simpa only [αsσ, hconjArgs] using hrelη.trans hrel_last

theorem source_instantiate_compat
    {D : BC.DeclCtx} {Δ_s Δ : BC.TyVarCtx}
    (ν : SymbolId → SymbolId) (σ : BC.Subst) (η : Equiv.Perm SymbolId)
    (hη : ∀ a ∈ Δ_s.names,
      (σ.applyTy a).substSymbols η = (σ.applyTy a).substSymbols ν)
    (hD : D.WellFormed) {v : BC.Value} (hw : v.WellFormedV D Δ_s)
    (hi : (instantiateValueWithSymbols ν σ v).WellFormedV D Δ) :
    BC.Compat D (v.subst σ) (instantiateValueWithSymbols ν σ v) := by
  have he := instantiate_value_conjugate_wellFormed σ ν η hη v hw.toL
  have hw' := hi.substSymbols η.symm
  rw [← he] at hw'
  have hid : (η.symm : SymbolId → SymbolId) ∘ η = id := funext η.symm_apply_apply
  simp only [BC.Value.substSymbols_comp, hid, BC.Value.substSymbols_id] at hw'
  have hc := compat_subst (σ := σ) hD hw.toL.arityOk (hw.toL.compat_substSymbols hw.1 η.symm)
  rw [← he]
  exact hc.trans (hw'.toL.compat_substSymbols hw'.1 η)

theorem source_unfold_cons_layout
    {D : BC.DeclCtx} {Δ_s Δ : BC.TyVarCtx} {T : String} {T_d : BC.TypeDecl}
    {αs : List (Option Lifetime)} {ts : List BC.Value} {n : Nat}
    (ν : SymbolId → SymbolId) (σ : BC.Subst) (η : Equiv.Perm SymbolId)
    (hη : ∀ a ∈ Δ_s.names,
      (σ.applyTy a).substSymbols η = (σ.applyTy a).substSymbols ν)
    (hD : D.WellFormed)
    (hd : D.HasTypeDecl T T_d) (hn : n < T_d.constructors.length)
    (hw : (BC.Value.adt T (αs.map BC.LftVar.ofOpt) ts).WellFormedV D Δ_s)
    (hi : ∀ v ∈ ts, (instantiateValueWithSymbols ν σ v).WellFormedV D Δ) :
    BC.Value.LayoutEquivalent D
      (.cons T n (ts.map (instantiateValueWithSymbols ν σ))
        (T_d.fieldTypes n (αs.map (Option.map σ.applyLft))
          (ts.map (instantiateValueWithSymbols ν σ))))
      (instantiateValueWithSymbols ν σ (.cons T n ts (T_d.fieldTypes n αs ts))) := by
  simp only [instantiateValueWithSymbols]
  refine .cons rfl rfl (by simp only [List.length_map]) ?_ ?_ ?_
  · intro i hi'
    simp only [List.length_map] at hi'
    have hm := List.getElem_mem hi'
    simpa only [List.getElem_map] using
      (source_instantiate_compat ν σ η hη hD
        ((BC.Value.WellFormedV.adt_iff.mp hw).2.1 _ hm) (hi _ hm)).symm
  · simp only [BC.TypeDecl.fieldTypes, List.length_map]
  · intro k hk
    have hk' : k < (T_d.fieldTypes n αs ts).length := by
      simpa only [BC.TypeDecl.fieldTypes, List.length_map] using hk
    simpa only [List.getElem_map] using
      (source_fieldTypes_instantiate_layout ν σ η hη hD hd hn hw hi k hk').symm

theorem source_env_write
    {D : BC.DeclCtx} {Δ_s : BC.TyVarCtx}
    (ν : SymbolId → SymbolId) (σ : BC.Subst) (η : Equiv.Perm SymbolId)
    (hη : ∀ a ∈ Δ_s.names,
      (σ.applyTy a).substSymbols η = (σ.applyTy a).substSymbols ν)
    {Ω Ω' : BC.Env} {v : BC.Value} {π : BC.Path}
    (hw : ∀ p ∈ Ω.bindings, p.2.WellFormedV D Δ_s)
    (hw' : ∀ p ∈ Ω'.bindings, p.2.WellFormedV D Δ_s)
    (hv : v.WellFormedL D Δ_s) (he : BC.EnvWrite Ω π v Ω') :
    BC.EnvWrite (instantiateEnvWithSymbols ν σ Ω) π
      (instantiateValueWithSymbols ν σ v) (instantiateEnvWithSymbols ν σ Ω') := by
  have h := (envWrite_subst (σ := σ) (he.substSymbols η.symm)).substSymbols η
  rw [instantiate_env_conjugate_wellFormed σ ν η hη Ω hw,
    instantiate_env_conjugate_wellFormed σ ν η hη Ω' hw',
    instantiate_value_conjugate_wellFormed σ ν η hη v hv] at h
  exact h

theorem source_folded_branch
    {D : BC.DeclCtx} {Δ_s Δ : BC.TyVarCtx} {Ξ : BC.LftCtx}
    {T : String} {T_d : BC.TypeDecl} {αs : List (Option Lifetime)}
    {ts us : List BC.Value} {c : Nat} {Ω Ω' Ω_a : BC.Env}
    {p : BC.Place} {π : BC.Path}
    (ν : SymbolId → SymbolId) (σ : BC.Subst) (η : Equiv.Perm SymbolId)
    (hη : ∀ a ∈ Δ_s.names,
      (σ.applyTy a).substSymbols η = (σ.applyTy a).substSymbols ν)
    (hD : D.WellFormed) (hd : D.HasTypeDecl T T_d)
    (hc : c < T_d.constructors.length)
    (hw : ∀ p ∈ Ω.bindings, p.2.WellFormedV D Δ_s)
    (ha : BC.EnvAccess Ξ Ω p .immut (.adt T (αs.map BC.LftVar.ofOpt) ts) π)
    (hi : (BC.Value.adt T ((αs.map (Option.map σ.applyLft)).map BC.LftVar.ofOpt) us).WellFormedV D Δ)
    (hlen : us.length = (ts.map (instantiateValueWithSymbols ν σ)).length)
    (hargs : ∀ i (hi : i < us.length), BC.Value.LayoutEquivalent D us[i]
      (ts.map (instantiateValueWithSymbols ν σ))[i])
    (hb : BC.Env.LayoutEquivalent D Ω_a (instantiateEnvWithSymbols ν σ Ω))
    (he : BC.EnvWrite Ω π (.cons T c ts (T_d.fieldTypes c αs ts)) Ω') :
    ∃ Ω_a', BC.EnvWrite Ω_a π
        (.cons T c us (T_d.fieldTypes c (αs.map (Option.map σ.applyLft)) us)) Ω_a' ∧
      BC.Env.LayoutEquivalent D Ω_a' (instantiateEnvWithSymbols ν σ Ω') ∧
      (∀ p ∈ Ω'.bindings, p.2.WellFormedV D Δ_s) := by
  have hwroot := envAccess_wellFormed hw ha
  have hcompat := unfold_cons_compat hd hc hwroot
  have hlc := adt_unfold_lcv (n := c) hD hd hwroot
  have hwnew := (BC.Compat.wellFormedL_iff hD hcompat).mpr hwroot.toL
  have hwout := envWrite_wellFormed hD he (envAccess_read ha) hw hcompat hlc
  have hrelArgs := BC.Value.LayoutEquivalent.adt
    (αs := (αs.map (Option.map σ.applyLft)).map BC.LftVar.ofOpt) rfl rfl hd hlen hargs
  have hwi := layout_wellFormed hD hrelArgs hi.2 hi.1
  have hlci := hrelArgs.LCv hi.1
  have hiargs : ∀ v ∈ ts, (instantiateValueWithSymbols ν σ v).WellFormedV D Δ := by
    intro v hv
    exact ⟨BC.Values.LCv_iff.mp hlci.2 _ (List.mem_map.mpr ⟨v, hv, rfl⟩),
      (BC.Value.WellFormedL.adt_iff.mp hwi).2 _ (List.mem_map.mpr ⟨v, hv, rfl⟩)⟩
  have hbridge := source_unfold_cons_layout ν σ η hη hD hd hc hwroot hiargs
  have hnew := (unfold_cons_layout hD hd hc hi hwi hlen hargs).trans hbridge
  have hwrite := source_env_write ν σ η hη hw hwout hwnew he
  obtain ⟨Ω_a', hwrite', hlayout⟩ := hb.write hnew hwrite
  exact ⟨Ω_a', hwrite', hlayout, hwout⟩

theorem source_unfold_symbols_subset
    {D : BC.DeclCtx} {Δ : BC.TyVarCtx} {T : String} {T_d : BC.TypeDecl}
    {αs : List (Option Lifetime)} {ts : List BC.Value} {c : Nat}
    (hD : D.WellFormed) (hd : D.HasTypeDecl T T_d)
    (hc : c < T_d.constructors.length)
    (hw : (BC.Value.adt T (αs.map BC.LftVar.ofOpt) ts).WellFormedV D Δ) :
    (BC.Value.cons T c ts (T_d.fieldTypes c αs ts)).symbols ⊆
      (BC.Value.adt T (αs.map BC.LftVar.ofOpt) ts).symbols := by
  classical
  intro s hs
  by_contra hnot
  let U := (BC.Value.cons T c ts (T_d.fieldTypes c αs ts)).symbols
  let t : SymbolId := ⟨U.sup BC.SymbolId.id + 1⟩
  have ht : t ∉ U := by
    intro hm
    have hle := Finset.le_sup (f := BC.SymbolId.id) hm
    change U.sup BC.SymbolId.id + 1 ≤ U.sup BC.SymbolId.id at hle
    omega
  let ρ : SymbolId → SymbolId := Function.update id s t
  have hts : ts.map (BC.Value.substSymbols ρ) = ts := by
    calc
      ts.map (BC.Value.substSymbols ρ) = ts.map id := by
        apply List.map_congr_left
        intro v hv
        change v.substSymbols ρ = v
        trans v.substSymbols id
        · apply BC.Value.substSymbols_congr
          intro u hu
          have hmem : u ∈ (BC.Value.adt T (αs.map BC.LftVar.ofOpt) ts).symbols := by
            simp only [BC.Value.symbols]
            exact (mem_foldl_union BC.Value.symbols ts ∅ u).mpr (Or.inr ⟨v, hv, hu⟩)
          have hne : u ≠ s := fun he => hnot (he ▸ hmem)
          simp only [ρ, Function.update_of_ne hne, id_eq]
        · exact BC.Value.substSymbols_id v
      _ = ts := List.map_id _
  have hrel := unfold_cons_rename_layout ρ hD hd hc hw.toL
  rw [hts] at hrel
  have he := hrel.symbols
  rw [BC.Value.symbols_substSymbols] at he
  apply ht
  change t ∈ (BC.Value.cons T c ts (T_d.fieldTypes c αs ts)).symbols
  rw [he]
  exact Finset.mem_image.mpr ⟨s, hs, by simp [ρ]⟩

end BorrowCheck.LLBCA.Call
