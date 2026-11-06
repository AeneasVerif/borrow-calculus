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
  induction hsz : v.size using Nat.strong_induction_on generalizing v w with
  | _ m IH =>
  have IH' : ∀ (v' w' : BC.Value), v'.size < v.size → BC.Value.LayoutEquivalent D v' w' →
      v'.WellFormedL D Δ → v'.LCv [] → BC.Compat D v' w' :=
    fun v' w' hs h' hw' hl' => IH v'.size (hsz ▸ hs) h' hw' hl' rfl
  clear IH hsz
  cases h with
  | refl he => exact .refl he
  | tuple hv hw' hlen hs =>
      subst hv
      subst hw'
      simp only [BC.Value.WellFormedL] at hw
      simp only [BC.Value.LCv, BC.Values.LCv_iff] at hlc
      exact .tuple rfl rfl hlen (fun i hi =>
        IH' _ _ (by have := BC.Values.size_lt_of_mem (List.getElem_mem hi)
                    simp only [BC.Value.size]; omega)
          (hs i hi) (hw _ (List.getElem_mem hi)) (hlc _ (List.getElem_mem hi)))
  | @fnPtr _ _ n C τs τs' τ τ' hv hw' hlen hs h =>
      subst hv
      subst hw'
      obtain ⟨γs, hlenγ, hC, hτs, hτ⟩ := BC.Value.WellFormedL.fnPtr_iff.mp hw
      simp only [BC.Value.LCv, BC.Values.LCv_iff] at hlc
      have hγ : (γs.map some).length = n := by simp [hlenγ]
      refine .fnPtr rfl rfl hlenγ hlenγ hlen hC hC (fun k hk => ?_) ?_
      · exact IH' _ _ (by
            have := BC.Values.size_lt_of_mem (List.getElem_mem hk)
            simp only [BC.Value.size, BC.Value.openBody, BC.Value.size_openLft]; omega)
          (hs γs hlenγ k hk) (hτs _ (List.getElem_mem hk))
          (BC.Value.LCv_openBody hγ (hlc.2.1 _ (List.getElem_mem hk)))
      · exact IH' _ _ (by simp only [BC.Value.size, BC.Value.openBody, BC.Value.size_openLft]; omega)
          (h γs hlenγ) hτ (BC.Value.LCv_openBody hγ hlc.2.2)
  | mutBorrow hv hw' hp hc =>
      subst hv
      subst hw'
      simp only [BC.Value.WellFormedL] at hw
      simp only [BC.Value.LCv] at hlc
      obtain ⟨a, rfl⟩ := BC.LftVar.exists_monadLift_of_closed hlc.1
      exact .mutBorrow rfl rfl
        (IH' _ _ (by simp only [BC.Value.size]; omega) hp hw.2.1 hlc.2.1)
        (IH' _ _ (by simp only [BC.Value.size]; omega) hc hw.2.2 hlc.2.2)
  | shrBorrow hv hw' h =>
      subst hv
      subst hw'
      simp only [BC.Value.WellFormedL] at hw
      simp only [BC.Value.LCv] at hlc
      obtain ⟨a, rfl⟩ := BC.LftVar.exists_monadLift_of_closed hlc.1
      exact .shrBorrow rfl rfl (IH' _ _ (by simp only [BC.Value.size]; omega) h hw hlc.2)
  | mutLoan hv hw' h =>
      subst hv
      subst hw'
      simp only [BC.Value.WellFormedL] at hw
      simp only [BC.Value.LCv] at hlc
      obtain ⟨a, rfl⟩ := BC.LftVar.exists_monadLift_of_closed hlc.1
      exact (BC.Compat.mutLoan rfl (IH' _ _ (by simp only [BC.Value.size]; omega) h hw hlc.2)).trans
        (BC.Compat.mutLoan rfl (.refl rfl)).symm
  | shrLoan hv hw' h =>
      subst hv
      subst hw'
      simp only [BC.Value.WellFormedL] at hw
      simp only [BC.Value.LCv] at hlc
      obtain ⟨a, rfl⟩ := BC.LftVar.exists_monadLift_of_closed hlc.1
      exact (BC.Compat.shrLoan rfl (IH' _ _ (by simp only [BC.Value.size]; omega) h hw hlc.2)).trans
        (BC.Compat.shrLoan rfl (.refl rfl)).symm
  | resBorrow hv hw' hp hf =>
      subst hv
      subst hw'
      simp only [BC.Value.WellFormedL] at hw
      simp only [BC.Value.LCv] at hlc
      obtain ⟨a, rfl⟩ := BC.LftVar.exists_monadLift_of_closed hlc.1
      obtain ⟨c, rfl⟩ := BC.LftVar.exists_monadLift_of_closed hlc.2.2.1
      exact (BC.Compat.resBorrow rfl
        (.mutBorrow rfl rfl (IH' _ _ (by simp only [BC.Value.size]; omega) hf hw.2.2 hlc.2.2.2)
          (IH' _ _ (by simp only [BC.Value.size]; omega) hp hw.2.1 hlc.2.1))).trans
        (BC.Compat.resBorrow rfl (.refl rfl)).symm
  | resLoan hv hw' hp hc hf =>
      subst hv
      subst hw'
      simp only [BC.Value.WellFormedL] at hw
      simp only [BC.Value.LCv] at hlc
      obtain ⟨a, rfl⟩ := BC.LftVar.exists_monadLift_of_closed hlc.1
      obtain ⟨b, rfl⟩ := BC.LftVar.exists_monadLift_of_closed hlc.2.2.2.1
      have hpp := IH' _ _ (by simp only [BC.Value.size]; omega) hp hw.2.2.1 hlc.2.1
      have hcc := IH' _ _ (by simp only [BC.Value.size]; omega) hc hw.2.2.2.1 hlc.2.2.1
      have hff := IH' _ _ (by simp only [BC.Value.size]; omega) hf hw.2.2.2.2 hlc.2.2.2.2
      have hpc := hpp.symm.trans (hw.1.trans hcc)
      have hcf := hcc.symm.trans (hw.1.symm.trans (hw.2.1.trans hff))
      exact (BC.Compat.resLoan rfl hw.1 (hw.1.symm.trans hw.2.1) hcc).trans
        (BC.Compat.resLoan rfl hpc hcf (.refl rfl)).symm
  | box hv hw' h =>
      subst hv
      subst hw'
      simp only [BC.Value.WellFormedL] at hw
      simp only [BC.Value.LCv] at hlc
      exact .box rfl rfl (IH' _ _ (by simp only [BC.Value.size]; omega) h hw hlc)
  | adt hv hw' hd hlen hs =>
      subst hv
      subst hw'
      simp only [BC.Value.WellFormedL] at hw
      simp only [BC.Value.LCv, BC.Values.LCv_iff] at hlc
      obtain ⟨αs, rfl⟩ := BC.LftVar.exists_map_ofOpt_of_closed hlc.1
      exact .adt rfl rfl rfl hlen (fun i hi =>
        IH' _ _ (by have := BC.Values.size_lt_of_mem (List.getElem_mem hi)
                    simp only [BC.Value.size]; omega)
          (hs i hi) (hw.2 _ (List.getElem_mem hi)) (hlc.2 _ (List.getElem_mem hi)))
  | cons hv hw' hlenτ hargs hlen hs =>
      subst hv
      subst hw'
      simp only [BC.Value.LCv, BC.Values.LCv_iff] at hlc
      exact BC.Compat.cons_of_wellFormedL hw hlenτ hargs hlen
        (fun i hi => IH' _ _ (by have := BC.Values.size_lt_of_mem (List.getElem_mem hi)
                                 simp only [BC.Value.size]; omega)
          (hs i hi) ((BC.Value.WellFormedL.cons_iff.mp hw).2.2 _
          (List.getElem_mem hi)) (hlc _ (List.getElem_mem hi)))
  | bot hv hw' hc =>
      subst hv
      subst hw'
      exact (BC.Compat.bot rfl hc).trans (BC.Compat.bot rfl (.refl rfl)).symm
  | ifThenElse hv hw' h₀ h₁ =>
      subst hv
      subst hw'
      simp only [BC.Value.WellFormedL] at hw
      simp only [BC.Value.LCv] at hlc
      have hc₀ := IH' _ _ (by simp only [BC.Value.size]; omega) h₀ hw.2.1 hlc.1
      have hc₁ := IH' _ _ (by simp only [BC.Value.size]; omega) h₁ hw.2.2 hlc.2
      exact (BC.Compat.ifThenElse rfl hc₀ (hw.1.symm.trans hc₀)).trans
        (BC.Compat.ifThenElse rfl (.refl rfl) (hc₁.symm.trans (hw.1.symm.trans hc₀))).symm

theorem layout_wellFormed
    {D : BC.DeclCtx} {Δ : BC.TyVarCtx} {v w : BC.Value}
    (hD : D.WellFormed) (h : BC.Value.LayoutEquivalent D v w)
    (hw : v.WellFormedL D Δ) (hlc : v.Closed) : w.WellFormedL D Δ :=
  ((layout_compat_of_wellFormed h hw hlc.toLCv).wellFormedL_iff hD hlc).mp hw

theorem source_fieldTypes_instantiate_layout
    {D : BC.DeclCtx} {Δ_s Δ : BC.TyVarCtx} {T : String} {T_d : BC.TypeDecl}
    {αs : List (Option Lifetime)} {ts : List BC.Value} {n : Nat} {γs : List (Option Lifetime)}
    (ν : SymbolId → SymbolId) (σ : BC.Subst) (η : Equiv.Perm SymbolId)
    (hη : ∀ a ∈ Δ_s.names,
      (σ.applyTy a).substSymbols η = (σ.applyTy a).substSymbols ν)
    (hD : D.WellFormed) (hσc : ∀ x ∈ Δ_s.names, (σ.ty x).ClosedIn [])
    (hd : D.HasTypeDecl T T_d) (hn : n < T_d.constructors.length)
    (hw : (BC.Value.adt T (αs.map BC.LftVar.ofOpt) ts).WellFormedV D Δ_s)
    (hi : ∀ v ∈ ts, (instantiateValueWithSymbols ν σ v).WellFormedLayout D Δ)
    (k : Nat) (hk : k < (T_d.fieldTypes n αs ts γs).length) :
    BC.Value.LayoutEquivalent D
      (instantiateValueWithSymbols ν σ (T_d.fieldTypes n αs ts γs)[k])
      ((T_d.fieldTypes n (αs.map (Option.map σ.applyLft))
        (ts.map (instantiateValueWithSymbols ν σ)) (γs.map (Option.map σ.applyLft)))[k]'(by
          simpa only [BC.TypeDecl.fieldTypes, List.length_map] using hk)) := by
  let tsθ := ts.map (BC.Value.substSymbols η.symm)
  let tsσ := tsθ.map (BC.Value.subst σ)
  let αsσ := αs.map (Option.map σ.applyLft)
  let γsσ := γs.map (Option.map σ.applyLft)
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
    simpa only [BC.Value.substSymbols] using hw.toL.substSymbols hw.1.toLCv η.symm
  have hclts : ∀ v ∈ ts, v.Closed := BC.Values.LC_iff.mp hw.1.2
  have hwσ : (BC.Value.adt T (αsσ.map BC.LftVar.ofOpt) tsσ).WellFormedL D Δ :=
    BC.Value.WellFormedL.adt_iff.mpr ⟨⟨T_d, hd, by simpa only [αsσ, List.length_map] using hα,
      by simpa only [tsσ, tsθ, List.length_map] using hτ⟩, hargsσ⟩
  have hcltsσ : ∀ v ∈ tsσ, v.Closed := by
    intro v hv
    obtain ⟨u, hu, rfl⟩ := List.mem_map.mp hv
    obtain ⟨w, hw, rfl⟩ := List.mem_map.mp hu
    have hc' := BC.Value.ClosedIn.substSymbols η.symm ((hi w hw).closed _)
    rw [← hconj w (hargs w hw)] at hc'
    have hid : (η.symm : SymbolId → SymbolId) ∘ η = id := funext η.symm_apply_apply
    simp only [BC.Value.substSymbols_comp, hid, BC.Value.substSymbols_id] at hc'
    exact hc'
  have hkθ : k < (T_d.fieldTypes n αs tsθ γs).length := by
    simpa only [BC.TypeDecl.fieldTypes, List.length_map] using hk
  have hkσ : k < (T_d.fieldTypes n αsσ tsσ γsσ).length := by
    simpa only [BC.TypeDecl.fieldTypes, List.length_map] using hk
  have hfield := BC.TypeDecl.fieldTypes_wellFormedL hD hd hw.toL k hk
  have hfieldθ := BC.TypeDecl.fieldTypes_wellFormedL hD hd hwθ k hkθ
  have hrelθ := BC.TypeDecl.fieldTypes_substSymbols_layoutEquivalent
    η.symm (substSymbols_wf_okRec η.symm hD hτ hargs hclts) hd hn k hk
  have hfieldc : (T_d.fieldTypes n αs ts γs)[k].LCv [] := BC.Value.ClosedIn.toLCv
    (BC.TypeDecl.fieldTypes_getElem_closed (n := n) (αs := αs) hD hd hw.1.2 k hk)
  have hrelσ := hrelθ.substRec hD (σ := σ) hσc (hfield.substSymbols hfieldc η.symm) hfieldθ
  have hrelη := hrelσ.substSymbols η
  have hraw : (T_d.fieldTypes n αs tsθ γs).map (BC.Value.subst σ) =
      T_d.fieldTypes n αsσ tsσ γsσ :=
    fieldTypes_subst_exists hD hd (by simpa only [tsθ, List.length_map] using Nat.le_of_eq hτ)
  have hrawAt : (T_d.fieldTypes n αs tsθ γs)[k].subst σ =
      (T_d.fieldTypes n αsσ tsσ γsσ)[k] := by
    have he := congrArg (fun vs : List BC.Value => vs[k]?) hraw
    simpa only [List.getElem?_map, List.getElem?_eq_getElem hkθ,
      List.getElem?_eq_getElem hkσ, Option.map_some, Option.some.injEq] using he
  change BC.Value.LayoutEquivalent D
    (((T_d.fieldTypes n αs ts γs)[k].substSymbols η.symm).subst σ |>.substSymbols η)
    (((T_d.fieldTypes n αs tsθ γs)[k].subst σ).substSymbols η) at hrelη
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
  simpa only [αsσ, γsσ, hconjArgs] using hrelη.trans hrel_last

theorem source_instantiate_compat
    {D : BC.DeclCtx} {Δ_s Δ : BC.TyVarCtx}
    (ν : SymbolId → SymbolId) (σ : BC.Subst) (η : Equiv.Perm SymbolId)
    (hη : ∀ a ∈ Δ_s.names,
      (σ.applyTy a).substSymbols η = (σ.applyTy a).substSymbols ν)
    (hD : D.WellFormed) (hσc : ∀ x ∈ Δ_s.names, (σ.ty x).ClosedIn [])
    {v : BC.Value} (hw : v.WellFormedV D Δ_s)
    (hi : (instantiateValueWithSymbols ν σ v).WellFormedLayout D Δ) :
    BC.Compat D (v.subst σ) (instantiateValueWithSymbols ν σ v) := by
  have he := instantiate_value_conjugate_wellFormed σ ν η hη v hw.toL
  have hw' := hi.substSymbols η.symm
  rw [← he] at hw'
  have hid : (η.symm : SymbolId → SymbolId) ∘ η = id := funext η.symm_apply_apply
  simp only [BC.Value.substSymbols_comp, hid, BC.Value.substSymbols_id] at hw'
  have hc := compat_subst_wfl (σ := σ) hD hσc hw.toL (hw.substSymbols η.symm).toL
    (hw.toL.compat_substSymbols hw.1.toLCv η.symm)
  rw [← he]
  exact hc.trans (hw'.toL.compat_substSymbols (BC.Value.ClosedIn.toLCv (hw'.closed _)) η)

theorem source_unfold_cons_layout
    {D : BC.DeclCtx} {Δ_s Δ : BC.TyVarCtx} {T : String} {T_d : BC.TypeDecl}
    {αs : List (Option Lifetime)} {ts : List BC.Value} {n : Nat} {γs : List (Option Lifetime)}
    (ν : SymbolId → SymbolId) (σ : BC.Subst) (η : Equiv.Perm SymbolId)
    (hη : ∀ a ∈ Δ_s.names,
      (σ.applyTy a).substSymbols η = (σ.applyTy a).substSymbols ν)
    (hD : D.WellFormed) (hσc : ∀ x ∈ Δ_s.names, (σ.ty x).ClosedIn [])
    (hd : D.HasTypeDecl T T_d) (hn : n < T_d.constructors.length)
    (hw : (BC.Value.adt T (αs.map BC.LftVar.ofOpt) ts).WellFormedV D Δ_s)
    (hi : ∀ v ∈ ts, (instantiateValueWithSymbols ν σ v).WellFormedLayout D Δ) :
    BC.Value.LayoutEquivalent D
      (.cons T n (ts.map (instantiateValueWithSymbols ν σ))
        (T_d.fieldTypes n (αs.map (Option.map σ.applyLft))
          (ts.map (instantiateValueWithSymbols ν σ)) (γs.map (Option.map σ.applyLft))))
      (instantiateValueWithSymbols ν σ (.cons T n ts (T_d.fieldTypes n αs ts γs))) := by
  simp only [instantiateValueWithSymbols]
  refine .cons rfl rfl (by simp only [List.length_map]) ?_ ?_ ?_
  · intro i hi'
    simp only [List.length_map] at hi'
    have hm := List.getElem_mem hi'
    simpa only [List.getElem_map] using
      (source_instantiate_compat ν σ η hη hD hσc
        ((BC.Value.WellFormedV.adt_iff.mp hw).2.1 _ hm) (hi _ hm)).symm
  · simp only [BC.TypeDecl.fieldTypes, List.length_map]
  · intro k hk
    have hk' : k < (T_d.fieldTypes n αs ts γs).length := by
      simpa only [BC.TypeDecl.fieldTypes, List.length_map] using hk
    simpa only [List.getElem_map] using
      (source_fieldTypes_instantiate_layout ν σ η hη hD hσc hd hn hw hi k hk').symm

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
    {ts us : List BC.Value} {c : Nat} {γs : List (Option Lifetime)} {Ω Ω' Ω_a : BC.Env}
    {p : BC.Place} {π : BC.Path}
    (ν : SymbolId → SymbolId) (σ : BC.Subst) (η : Equiv.Perm SymbolId)
    (hη : ∀ a ∈ Δ_s.names,
      (σ.applyTy a).substSymbols η = (σ.applyTy a).substSymbols ν)
    (hD : D.WellFormed) (hσc : ∀ x ∈ Δ_s.names, (σ.ty x).ClosedIn []) (hd : D.HasTypeDecl T T_d)
    (hc : c < T_d.constructors.length)
    (hw : ∀ p ∈ Ω.bindings, p.2.WellFormedV D Δ_s)
    (ha : BC.EnvAccess Ξ Ω p .immut (.adt T (αs.map BC.LftVar.ofOpt) ts) π)
    (hi : (BC.Value.adt T ((αs.map (Option.map σ.applyLft)).map BC.LftVar.ofOpt) us).WellFormedV D Δ)
    (hlen : us.length = (ts.map (instantiateValueWithSymbols ν σ)).length)
    (hargs : ∀ i (hi : i < us.length), BC.Value.LayoutEquivalent D us[i]
      (ts.map (instantiateValueWithSymbols ν σ))[i])
    (hb : BC.Env.LayoutEquivalent D Ω_a (instantiateEnvWithSymbols ν σ Ω))
    (he : BC.EnvWrite Ω π (.cons T c ts (T_d.fieldTypes c αs ts γs)) Ω') :
    ∃ Ω_a', BC.EnvWrite Ω_a π
        (.cons T c us (T_d.fieldTypes c (αs.map (Option.map σ.applyLft)) us
          (γs.map (Option.map σ.applyLft)))) Ω_a' ∧
      BC.Env.LayoutEquivalent D Ω_a' (instantiateEnvWithSymbols ν σ Ω') ∧
      (∀ p ∈ Ω'.bindings, p.2.WellFormedV D Δ_s) := by
  have hwroot := envAccess_wellFormed hw ha
  have hcompat := unfold_cons_compat_exists (γs := γs) hD hd hc hwroot
  have hwnew := (BC.Compat.wellFormedL_iff hD hcompat).mpr hwroot.toL
  have hwout := envWrite_wellFormed hD he (envAccess_read ha) hw hcompat
  have hrelArgs := BC.Value.LayoutEquivalent.adt
    (αs := (αs.map (Option.map σ.applyLft)).map BC.LftVar.ofOpt) rfl rfl hd hlen hargs
  have hwi := layout_wellFormed hD hrelArgs hi.toL hi.1
  have hlci := (hrelArgs.closed_iff hD).mp hi.1
  have hiargs : ∀ v ∈ ts, (instantiateValueWithSymbols ν σ v).WellFormedLayout D Δ := by
    intro v hv
    exact ((BC.Value.WellFormedL.adt_iff.mp hwi).2 _ (List.mem_map.mpr ⟨v, hv, rfl⟩)).toLayout
      (BC.Values.LC_iff.mp hlci.2 _ (List.mem_map.mpr ⟨v, hv, rfl⟩))
  have hbridge := source_unfold_cons_layout (γs := γs) ν σ η hη hD hσc hd hc hwroot hiargs
  have hnew := (unfold_cons_layout hD hd hi hwi hlen hargs).trans hbridge
  have hwrite := source_env_write ν σ η hη hw hwout hwnew he
  obtain ⟨Ω_a', hwrite', hlayout⟩ := hb.write hnew hwrite
  exact ⟨Ω_a', hwrite', hlayout, hwout⟩

/-- Instantiating a symbol-free declared type only brings the symbols of the type
    arguments. -/
private theorem symbols_substDecl_subset {T_d : BC.TypeDecl} :
    ∀ (f : BC.Value) (αs : List (Option BC.LftVar)) (τs : List BC.Value), f.symbols = ∅ →
      ∀ x ∈ (f.substDecl T_d αs τs).symbols,
        x ∈ τs.foldl (fun acc τ => acc ∪ τ.symbols) ∅ := by
  have hl : ∀ (αs : List (Option BC.LftVar)) (τs : List BC.Value) (vs : List BC.Value),
      (∀ v ∈ vs, ∀ (αs : List (Option BC.LftVar)) (τs : List BC.Value), v.symbols = ∅ →
        ∀ x ∈ (v.substDecl T_d αs τs).symbols,
          x ∈ τs.foldl (fun acc τ => acc ∪ τ.symbols) ∅) →
      vs.foldl (fun acc τ => acc ∪ τ.symbols) ∅ = ∅ →
      ∀ x ∈ (vs.map (BC.Value.substDecl T_d αs τs)).foldl (fun acc τ => acc ∪ τ.symbols) ∅,
        x ∈ τs.foldl (fun acc τ => acc ∪ τ.symbols) ∅ := by
    intro αs τs vs ih h x hx
    rw [BC.Values.foldl_symbols_eq_empty] at h
    obtain ⟨v, hv, hxv⟩ := ((mem_foldl_union BC.Value.symbols _ ∅ x).mp hx).resolve_left
      (Finset.notMem_empty x)
    obtain ⟨v₀, hv₀, rfl⟩ := List.mem_map.mp hv
    exact ih v₀ hv₀ αs τs (h.2 v₀ hv₀) x hxv
  intro f
  induction f using BC.Value.induct with
  | lit => intro _ _ _ x hx; simp [BC.Value.substDecl, BC.Value.symbols] at hx
  | symbolic => intro _ _ h; simp [BC.Value.symbols] at h
  | bot τ _ => intro _ _ _ x hx; simp [BC.Value.substDecl, BC.Value.symbols] at hx
  | ifThenElse s τ₀ τ₁ _ _ => intro _ _ h; simp [BC.Value.symbols] at h
  | var a =>
      intro αs τs _ x hx
      simp only [BC.Value.substDecl, BC.TypeDecl.tyArg] at hx
      split at hx
      · rename_i j _
        cases hj : τs[j]? with
        | none => rw [hj] at hx; simp [BC.Value.symbols] at hx
        | some τ_j =>
            rw [hj, Option.getD_some] at hx
            exact (mem_foldl_union BC.Value.symbols τs ∅ x).mpr
              (Or.inr ⟨τ_j, List.mem_of_getElem? hj, hx⟩)
      · simp [BC.Value.symbols] at hx
  | tuple vs ih =>
      intro αs τs h x hx
      simp only [BC.Value.symbols] at h
      simp only [BC.Value.substDecl, BC.Value.symbols] at hx
      exact hl αs τs vs ih h x hx
  | adt T βs vs ih =>
      intro αs τs h x hx
      simp only [BC.Value.symbols] at h
      simp only [BC.Value.substDecl, BC.Value.symbols] at hx
      exact hl αs τs vs ih h x hx
  | cons T n vs ws _ ihw =>
      intro αs τs h x hx
      simp only [BC.Value.symbols] at h
      simp only [BC.Value.substDecl, BC.Value.symbols] at hx
      exact hl αs τs ws ihw h x hx
  | mutBorrow α p c ihp ihc =>
      intro αs τs h x hx
      simp only [BC.Value.symbols, Finset.union_eq_empty] at h
      simp only [BC.Value.substDecl, BC.Value.symbols, Finset.mem_union] at hx
      rcases hx with hx | hx
      · exact ihp αs τs h.1 x hx
      · exact ihc αs τs h.2 x hx
  | shrBorrow α τ ih | mutLoan α τ ih | shrLoan α τ ih | box τ ih =>
      intro αs τs h x hx
      simp only [BC.Value.symbols] at h
      simp only [BC.Value.substDecl, BC.Value.symbols] at hx
      exact ih αs τs h x hx
  | resBorrow α p β f ihp ihf =>
      intro αs τs h x hx
      simp only [BC.Value.symbols, Finset.union_eq_empty] at h
      simp only [BC.Value.substDecl, BC.Value.symbols, Finset.mem_union] at hx
      rcases hx with hx | hx
      · exact ihp αs τs h.1 x hx
      · exact ihf αs τs h.2 x hx
  | resLoan α p c β f ihp ihc ihf =>
      intro αs τs h x hx
      simp only [BC.Value.symbols, Finset.union_eq_empty] at h
      simp only [BC.Value.substDecl, BC.Value.symbols, Finset.mem_union] at hx
      rcases hx with (hx | hx) | hx
      · exact ihp αs τs h.1.1 x hx
      · exact ihc αs τs h.1.2 x hx
      · exact ihf αs τs h.2 x hx
  | fnPtr n C vs τ ihs ih =>
      intro αs τs h x hx
      have hshift : ∀ y ∈ (τs.map (BC.Value.shiftLft 0)).foldl (fun acc τ => acc ∪ τ.symbols) ∅,
          y ∈ τs.foldl (fun acc τ => acc ∪ τ.symbols) ∅ := by
        intro y hy
        obtain ⟨τ', hτ', hy⟩ := ((mem_foldl_union BC.Value.symbols _ ∅ y).mp hy).resolve_left
          (Finset.notMem_empty y)
        obtain ⟨τ, hτ, rfl⟩ := List.mem_map.mp hτ'
        rw [BC.Value.symbols_shiftLft] at hy
        exact (mem_foldl_union BC.Value.symbols τs ∅ y).mpr (Or.inr ⟨τ, hτ, hy⟩)
      simp only [BC.Value.symbols, Finset.union_eq_empty] at h
      simp only [BC.Value.substDecl, BC.Value.symbols, Finset.mem_union] at hx
      rcases hx with hx | hx
      · exact hshift x (hl _ _ vs ihs h.1 x hx)
      · exact hshift x (ih _ _ h.2 x hx)

theorem source_unfold_symbols_subset
    {D : BC.DeclCtx} {T : String} {T_d : BC.TypeDecl}
    {αs : List (Option Lifetime)} {ts : List BC.Value} {c : Nat} {γs : List (Option Lifetime)}
    (hD : D.WellFormed) (hd : D.HasTypeDecl T T_d)
    (hc : c < T_d.constructors.length) :
    (BC.Value.cons T c ts (T_d.fieldTypes c αs ts γs)).symbols ⊆
      (BC.Value.adt T (αs.map BC.LftVar.ofOpt) ts).symbols := by
  intro s hs
  obtain ⟨-, -, -, -, -, -, -, -, -, -, hsym⟩ :=
    hD.consistent hd
  have hctor : T_d.ctor c ∈ T_d.constructors := by
    simp only [BC.TypeDecl.ctor, List.getElem?_eq_getElem hc, Option.getD_some]
    exact List.getElem_mem hc
  simp only [BC.Value.symbols] at hs ⊢
  obtain ⟨υ, hυ, hsυ⟩ := ((mem_foldl_union BC.Value.symbols _ ∅ s).mp hs).resolve_left
    (Finset.notMem_empty s)
  unfold BC.TypeDecl.fieldTypes at hυ
  obtain ⟨f, hf, rfl⟩ := List.mem_map.mp hυ
  exact symbols_substDecl_subset f _ ts (hsym _ hctor f hf) s hsυ

end BorrowCheck.LLBCA.Call
