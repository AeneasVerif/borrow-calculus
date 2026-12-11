module

public import BorrowCheck.LLBCA.Proofs.Sim.Call.Source.SourceAccess
import all BorrowCheck.BC.Proofs.SubstDecl
public import BorrowCheck.LLBCA.Proofs.RenSubst

@[expose] public section

namespace BorrowCheck.LLBCA.Call

open private BorrowCheck.BC.Compat.cons_of_wellFormedL
  from BorrowCheck.BC.Proofs.SubstDecl

theorem layout_compat_of_wellFormed
    {D : BC.DeclCtx} {Δ : BC.TyVarCtx} {v w : BC.Ty}
    (h : BC.Ty.LayoutEquivalent D v w) (hw : v.WellFormedL D Δ) (hlc : v.LCv []) :
    BC.Compat D v w := by
  induction hsz : v.size using Nat.strong_induction_on generalizing v w with
  | _ m IH =>
  have IH' : ∀ (v' w' : BC.Ty), v'.size < v.size → BC.Ty.LayoutEquivalent D v' w' →
      v'.WellFormedL D Δ → v'.LCv [] → BC.Compat D v' w' :=
    fun v' w' hs h' hw' hl' => IH v'.size (hsz ▸ hs) h' hw' hl' rfl
  clear IH hsz
  cases h with
  | refl he => exact .reflOld he
  | tuple hv hw' hlen hs =>
      subst hv
      subst hw'
      simp only [BC.Ty.WellFormedL] at hw
      simp only [BC.Ty.LCv, BC.Tys.LCv_iff] at hlc
      exact .tuple rfl rfl hlen (fun i hi =>
        IH' _ _ (by have := BC.Tys.size_lt_of_mem (List.getElem_mem hi)
                    simp only [BC.Ty.size]; omega)
          (hs i hi) (hw _ (List.getElem_mem hi)) (hlc _ (List.getElem_mem hi)))
  | @fnPtr _ _ n C τs τs' τ τ' hv hw' hlen hs h =>
      subst hv
      subst hw'
      obtain ⟨γs, hlenγ, hC, hτs, hτ⟩ := BC.Ty.WellFormedL.fnPtr_iff.mp hw
      simp only [BC.Ty.LCv, BC.Tys.LCv_iff] at hlc
      have hγ : (γs.map some).length = n := by simp [hlenγ]
      refine .fnPtr rfl rfl hlenγ hlenγ hlen hC hC (fun k hk => ?_) ?_
      · exact IH' _ _ (by
            have := BC.Tys.size_lt_of_mem (List.getElem_mem hk)
            simp only [BC.Ty.size, BC.Ty.size_openLft]; omega)
          (hs γs hlenγ k hk) (hτs _ (List.getElem_mem hk))
          (BC.Ty.LCv_openBody hγ (hlc.2.1 _ (List.getElem_mem hk)))
      · exact IH' _ _ (by simp only [BC.Ty.size, BC.Ty.size_openLft]; omega)
          (h γs hlenγ) hτ (BC.Ty.LCv_openBody hγ hlc.2.2)
  | mutBorrow hv hw' hp hc =>
      subst hv
      subst hw'
      simp only [BC.Ty.WellFormedL] at hw
      simp only [BC.Ty.LCv] at hlc
      obtain ⟨a, rfl⟩ := BC.LftVar.exists_monadLift_of_closed hlc.1
      exact .mutBorrow rfl rfl
        (IH' _ _ (by simp only [BC.Ty.size]; omega) hp hw.2.1 hlc.2.1)
        (IH' _ _ (by simp only [BC.Ty.size]; omega) hc hw.2.2 hlc.2.2)
  | shrBorrow hv hw' h =>
      subst hv
      subst hw'
      simp only [BC.Ty.WellFormedL] at hw
      simp only [BC.Ty.LCv] at hlc
      obtain ⟨a, rfl⟩ := BC.LftVar.exists_monadLift_of_closed hlc.1
      exact .shrBorrow rfl rfl (IH' _ _ (by simp only [BC.Ty.size]; omega) h hw hlc.2)
  | mutLoan hv hw' h =>
      subst hv
      subst hw'
      simp only [BC.Ty.WellFormedL] at hw
      simp only [BC.Ty.LCv] at hlc
      obtain ⟨a, rfl⟩ := BC.LftVar.exists_monadLift_of_closed hlc.1
      exact (BC.Compat.mutLoan rfl (IH' _ _ (by simp only [BC.Ty.size]; omega) h hw hlc.2)).trans
        (BC.Compat.mutLoan rfl (.refl)).symm
  | shrLoan hv hw' h =>
      subst hv
      subst hw'
      simp only [BC.Ty.WellFormedL] at hw
      simp only [BC.Ty.LCv] at hlc
      obtain ⟨a, rfl⟩ := BC.LftVar.exists_monadLift_of_closed hlc.1
      exact (BC.Compat.shrLoan rfl (IH' _ _ (by simp only [BC.Ty.size]; omega) h hw hlc.2)).trans
        (BC.Compat.shrLoan rfl (.refl)).symm
  | resBorrow hv hw' hp hf =>
      subst hv
      subst hw'
      simp only [BC.Ty.WellFormedL] at hw
      simp only [BC.Ty.LCv] at hlc
      obtain ⟨a, rfl⟩ := BC.LftVar.exists_monadLift_of_closed hlc.1
      obtain ⟨c, rfl⟩ := BC.LftVar.exists_monadLift_of_closed hlc.2.2.1
      exact (BC.Compat.resBorrow rfl
        (.mutBorrow rfl rfl (IH' _ _ (by simp only [BC.Ty.size]; omega) hf hw.2.2 hlc.2.2.2)
          (IH' _ _ (by simp only [BC.Ty.size]; omega) hp hw.2.1 hlc.2.1))).trans
        (BC.Compat.resBorrow rfl (.refl)).symm
  | resLoan hv hw' hp hc hf =>
      subst hv
      subst hw'
      simp only [BC.Ty.WellFormedL] at hw
      simp only [BC.Ty.LCv] at hlc
      obtain ⟨a, rfl⟩ := BC.LftVar.exists_monadLift_of_closed hlc.1
      obtain ⟨b, rfl⟩ := BC.LftVar.exists_monadLift_of_closed hlc.2.2.2.1
      have hpp := IH' _ _ (by simp only [BC.Ty.size]; omega) hp hw.2.2.1 hlc.2.1
      have hcc := IH' _ _ (by simp only [BC.Ty.size]; omega) hc hw.2.2.2.1 hlc.2.2.1
      have hff := IH' _ _ (by simp only [BC.Ty.size]; omega) hf hw.2.2.2.2 hlc.2.2.2.2
      have hpc := hpp.symm.trans (hw.1.trans hcc)
      have hcf := hcc.symm.trans (hw.1.symm.trans (hw.2.1.trans hff))
      exact (BC.Compat.resLoan rfl hw.1 (hw.1.symm.trans hw.2.1) hcc).trans
        (BC.Compat.resLoan rfl hpc hcf (.refl)).symm
  | box hv hw' h =>
      subst hv
      subst hw'
      simp only [BC.Ty.WellFormedL] at hw
      simp only [BC.Ty.LCv] at hlc
      exact .box rfl rfl (IH' _ _ (by simp only [BC.Ty.size]; omega) h hw hlc)
  | adt hv hw' hd hlen hs =>
      subst hv
      subst hw'
      simp only [BC.Ty.WellFormedL] at hw
      simp only [BC.Ty.LCv, BC.Tys.LCv_iff] at hlc
      obtain ⟨αs, rfl⟩ := BC.LftVar.exists_map_ofOpt_of_closed hlc.1
      exact .adt rfl rfl rfl hlen (fun i hi =>
        IH' _ _ (by have := BC.Tys.size_lt_of_mem (List.getElem_mem hi)
                    simp only [BC.Ty.size]; omega)
          (hs i hi) (hw.2 _ (List.getElem_mem hi)) (hlc.2 _ (List.getElem_mem hi)))
  | cons hv hw' hlenτ hargs hlen hs =>
      subst hv
      subst hw'
      simp only [BC.Ty.LCv, BC.Tys.LCv_iff] at hlc
      exact BC.Compat.cons_of_wellFormedL hw hlenτ hargs hlen
        (fun i hi => IH' _ _ (by have := BC.Tys.size_lt_of_mem (List.getElem_mem hi)
                                 simp only [BC.Ty.size]; omega)
          (hs i hi) ((BC.Ty.WellFormedL.cons_iff.mp hw).2.2 _
          (List.getElem_mem hi)) (hlc _ (List.getElem_mem hi)))
  | variants hv hw' hlenτ hargs hlenV hnone hlenυ hs =>
      subst hv
      subst hw'
      rename_i T τs τs' V V'
      have hlcV : ∀ υs, some υs ∈ V → ∀ υ ∈ υs, υ.LCv [] := by
        simpa only [BC.Ty.LCv, BC.Variants.LCv_iff] using hlc
      obtain ⟨-, ⟨T_d, hd, harity, hVc, hlenF, hcomp⟩, hυwf⟩ :=
        BC.Ty.WellFormedL.variants_iff.mp hw
      have hsome' : ∀ n υs', BC.Variants.lookup V' n = some υs' →
          ∃ υs, BC.Variants.lookup V n = some υs := by
        intro n υs' hn'
        cases hn : BC.Variants.lookup V n with
        | none =>
            rw [(hnone n).mp hn] at hn'
            cases hn'
        | some υs => exact ⟨υs, rfl⟩
      have hold : BC.Compat D (.variants T τs V)
          (.adt T (T_d.emptyLftArgs.map BC.LftVar.ofOpt) τs) :=
        .variantsAdt rfl rfl hd (by simp [BC.TypeDecl.emptyLftArgs]) rfl harity.symm
          (fun _ _ => .refl) hVc.symm rfl (fun n υs hn => (hlenF n υs hn).symm)
          (fun n υs hn k hk hk' => (hcomp n υs hn k hk hk').symm)
      have hnew : BC.Compat D (.variants T τs' V')
          (.adt T (T_d.emptyLftArgs.map BC.LftVar.ofOpt) τs) := by
        refine .variantsAdt rfl rfl hd (by simp [BC.TypeDecl.emptyLftArgs]) hlenτ.symm
          harity.symm (fun j hj => (hargs j (by omega)).symm) (by omega) rfl ?_ ?_
        · intro n υs' hn'
          obtain ⟨υs, hn⟩ := hsome' n υs' hn'
          rw [← hlenυ n υs υs' hn hn']
          exact (hlenF n υs hn).symm
        · intro n υs' hn' k hk hk'
          obtain ⟨υs, hn⟩ := hsome' n υs' hn'
          have hk₀ : k < υs.length := by have := hlenυ n υs υs' hn hn'; omega
          have hmem := BC.Variants.lookup_mem hn
          have hsize : υs[k].size < (BC.Ty.variants T τs V).size := by
            have h₁ := BC.Tys.size_getElem_lt hk₀
            have h₂ := BC.Variants.size_lt_of_mem hmem
            simp only [BC.Ty.size]
            omega
          have hc := IH' _ _ hsize (hs n υs υs' hn hn' k hk₀ hk)
            (hυwf υs hmem _ (List.getElem_mem hk₀)) (hlcV υs hmem _ (List.getElem_mem hk₀))
          exact hc.symm.trans (hcomp n υs hn k hk₀ hk').symm
      exact hold.trans hnew.symm
  | bot hv hw' hc =>
      subst hv
      subst hw'
      exact (BC.Compat.bot rfl hc).trans (BC.Compat.bot rfl (.refl)).symm
  | ifThenElse hv hw' h₀ h₁ =>
      subst hv
      subst hw'
      simp only [BC.Ty.WellFormedL] at hw
      simp only [BC.Ty.LCv] at hlc
      have hc₀ := IH' _ _ (by simp only [BC.Ty.size]; omega) h₀ hw.2.1 hlc.1
      have hc₁ := IH' _ _ (by simp only [BC.Ty.size]; omega) h₁ hw.2.2 hlc.2
      exact (BC.Compat.ifThenElse rfl hc₀ (hw.1.symm.trans hc₀)).trans
        (BC.Compat.ifThenElse rfl (.refl) (hc₁.symm.trans (hw.1.symm.trans hc₀))).symm

theorem layout_wellFormed
    {D : BC.DeclCtx} {Δ : BC.TyVarCtx} {v w : BC.Ty}
    (hD : D.WellFormed) (h : BC.Ty.LayoutEquivalent D v w)
    (hw : v.WellFormedL D Δ) (hlc : v.Closed) : w.WellFormedL D Δ :=
  ((layout_compat_of_wellFormed h hw hlc.toLCv).wellFormedL_iff hD hlc).mp hw

theorem source_fieldTypes_instantiate_layout
    {D : BC.DeclCtx} {Δ_s Δ : BC.TyVarCtx} {T : String} {T_d : BC.TypeDecl}
    {αs : List (Option Lifetime)} {ts : List BC.Ty} {n : Nat} {γs : List (Option Lifetime)}
    (ν : SymbolicId → SymbolicId) (σ : BC.RenSubst) (η : Equiv.Perm SymbolicId)
    (hη : ∀ a ∈ Δ_s.names,
      (σ.applyTy a).substSymbolicIds η = (σ.applyTy a).substSymbolicIds ν)
    (hD : D.WellFormed) (hσc : ∀ x ∈ Δ_s.names, (σ.ty x).ClosedIn [])
    (hd : D.HasTypeDecl T T_d) (hn : n < T_d.constructors.length)
    (hw : (BC.Ty.adt T (αs.map BC.LftVar.ofOpt) ts).WellFormedV D Δ_s)
    (hi : ∀ v ∈ ts, (instantiateValueWithSymbolicIds ν σ v).WellFormedLayout D Δ)
    (k : Nat) (hk : k < (T_d.fieldTypesExists n αs ts γs).length) :
    BC.Ty.LayoutEquivalent D
      (instantiateValueWithSymbolicIds ν σ (T_d.fieldTypesExists n αs ts γs)[k])
      ((T_d.fieldTypesExists n (αs.map (Option.map σ.applyLft))
        (ts.map (instantiateValueWithSymbolicIds ν σ)) (γs.map (Option.map σ.applyLft)))[k]'(by
          simpa only [BC.TypeDecl.length_fieldTypesExists] using hk)) := by
  let tsθ := ts.map (BC.Ty.substSymbolicIds η.symm)
  let tsσ := tsθ.map (BC.Ty.subst σ)
  let αsσ := αs.map (Option.map σ.applyLft)
  let γsσ := γs.map (Option.map σ.applyLft)
  obtain ⟨⟨U_d, hu, hα, hτ⟩, hargs⟩ := BC.Ty.WellFormedL.adt_iff.mp hw.toL
  cases hd.unique hu
  have hconj (v : BC.Ty) (hv : v.WellFormedL D Δ_s) :
      ((v.substSymbolicIds η.symm).subst σ).substSymbolicIds η =
        instantiateValueWithSymbolicIds ν σ v :=
    instantiate_value_conjugate_wellFormed σ ν η hη v hv
  have hargsσ : ∀ v ∈ tsσ, v.WellFormedL D Δ := by
    intro v hv
    obtain ⟨u, hu, rfl⟩ := List.mem_map.mp hv
    obtain ⟨w, hw, rfl⟩ := List.mem_map.mp hu
    have hw' := ((hi w hw).substSymbolicIds η.symm).toL
    rw [← hconj w (hargs w hw)] at hw'
    have hid : (η.symm : SymbolicId → SymbolicId) ∘ η = id := funext η.symm_apply_apply
    simpa only [BC.Ty.substSymbolicIds_comp, hid, BC.Ty.substSymbolicIds_id] using hw'
  have hwθ : (BC.Ty.adt T (αs.map BC.LftVar.ofOpt) tsθ).WellFormedL D Δ_s := by
    simpa only [BC.Ty.substSymbolicIds] using hw.toL.substSymbolicIds hw.1.toLCv η.symm
  have hclts : ∀ v ∈ ts, v.Closed := BC.Tys.LC_iff.mp hw.1.2
  have hwσ : (BC.Ty.adt T (αsσ.map BC.LftVar.ofOpt) tsσ).WellFormedL D Δ :=
    BC.Ty.WellFormedL.adt_iff.mpr ⟨⟨T_d, hd, by simpa only [αsσ, List.length_map] using hα,
      by simpa only [tsσ, tsθ, List.length_map] using hτ⟩, hargsσ⟩
  have hcltsσ : ∀ v ∈ tsσ, v.Closed := by
    intro v hv
    obtain ⟨u, hu, rfl⟩ := List.mem_map.mp hv
    obtain ⟨w, hw, rfl⟩ := List.mem_map.mp hu
    have hc' := BC.Ty.ClosedIn.substSymbolicIds η.symm ((hi w hw).closed _)
    rw [← hconj w (hargs w hw)] at hc'
    have hid : (η.symm : SymbolicId → SymbolicId) ∘ η = id := funext η.symm_apply_apply
    simp only [BC.Ty.substSymbolicIds_comp, hid, BC.Ty.substSymbolicIds_id] at hc'
    exact hc'
  have hkθ : k < (T_d.fieldTypesExists n αs tsθ γs).length := by
    simpa only [BC.TypeDecl.length_fieldTypesExists] using hk
  have hkσ : k < (T_d.fieldTypesExists n αsσ tsσ γsσ).length := by
    simpa only [BC.TypeDecl.length_fieldTypesExists] using hk
  have hfield := BC.TypeDecl.fieldTypesExists_wellFormedL hD hd hw.toL k hk
  have hfieldθ := BC.TypeDecl.fieldTypesExists_wellFormedL hD hd hwθ k hkθ
  have hrelθ := BC.TypeDecl.fieldTypesExists_substSymbolicIds_layoutEquivalent
    η.symm (substSymbolicIds_wf_okRec η.symm hD hτ hargs hclts) hd hn k hk
  have hfieldc : (T_d.fieldTypesExists n αs ts γs)[k].LCv [] := BC.Ty.ClosedIn.toLCv
    (BC.TypeDecl.fieldTypesExists_closed hD hd (BC.Tys.LC_iff.mp hw.1.2) _ (List.getElem_mem hk))
  have hrelσ := hrelθ.substRec hD (σ := σ) hσc (hfield.substSymbolicIds hfieldc η.symm) hfieldθ
  have hrelη := hrelσ.substSymbolicIds η
  have hraw : (T_d.fieldTypesExists n αs tsθ γs).map (BC.Ty.subst σ) =
      T_d.fieldTypesExists n αsσ tsσ γsσ :=
    fieldTypes_subst_exists hD hd (by simpa only [tsθ, List.length_map] using Nat.le_of_eq hτ)
  have hrawAt : (T_d.fieldTypesExists n αs tsθ γs)[k].subst σ =
      (T_d.fieldTypesExists n αsσ tsσ γsσ)[k] := by
    have he := congrArg (fun vs : List BC.Ty => vs[k]?) hraw
    simpa only [List.getElem?_map, List.getElem?_eq_getElem hkθ,
      List.getElem?_eq_getElem hkσ, Option.map_some, Option.some.injEq] using he
  change BC.Ty.LayoutEquivalent D
    (((T_d.fieldTypesExists n αs ts γs)[k].substSymbolicIds η.symm).subst σ |>.substSymbolicIds η)
    (((T_d.fieldTypesExists n αs tsθ γs)[k].subst σ).substSymbolicIds η) at hrelη
  rw [hrawAt, hconj _ hfield] at hrelη
  have hrel_last := BC.TypeDecl.fieldTypesExists_substSymbolicIds_layoutEquivalent
    η (substSymbolicIds_wf_okRec η hD (by simpa only [tsσ, tsθ, List.length_map] using hτ) hargsσ
      hcltsσ) hd hn k hkσ
  have hconjArgs : tsσ.map (BC.Ty.substSymbolicIds η) =
      ts.map (instantiateValueWithSymbolicIds ν σ) := by
    simp only [tsσ, tsθ, List.map_map]
    apply List.map_congr_left
    intro v hv
    exact hconj v (hargs v hv)
  simpa only [αsσ, γsσ, hconjArgs] using hrelη.trans hrel_last

theorem source_instantiate_compat
    {D : BC.DeclCtx} {Δ_s Δ : BC.TyVarCtx}
    (ν : SymbolicId → SymbolicId) (σ : BC.RenSubst) (η : Equiv.Perm SymbolicId)
    (hη : ∀ a ∈ Δ_s.names,
      (σ.applyTy a).substSymbolicIds η = (σ.applyTy a).substSymbolicIds ν)
    (hD : D.WellFormed) (hσc : ∀ x ∈ Δ_s.names, (σ.ty x).ClosedIn [])
    {v : BC.Ty} (hw : v.WellFormedV D Δ_s)
    (hi : (instantiateValueWithSymbolicIds ν σ v).WellFormedLayout D Δ) :
    BC.Compat D (v.subst σ) (instantiateValueWithSymbolicIds ν σ v) := by
  have he := instantiate_value_conjugate_wellFormed σ ν η hη v hw.toL
  have hw' := hi.substSymbolicIds η.symm
  rw [← he] at hw'
  have hid : (η.symm : SymbolicId → SymbolicId) ∘ η = id := funext η.symm_apply_apply
  simp only [BC.Ty.substSymbolicIds_comp, hid, BC.Ty.substSymbolicIds_id] at hw'
  have hc := compat_subst_wfl (σ := σ) hD hσc hw.toL (hw.substSymbolicIds η.symm).toL
    (hw.toL.compat_substSymbolicIds hw.1.toLCv η.symm)
  rw [← he]
  exact hc.trans (hw'.toL.compat_substSymbolicIds (BC.Ty.ClosedIn.toLCv (hw'.closed _)) η)

theorem source_unfold_cons_layout
    {D : BC.DeclCtx} {Δ_s Δ : BC.TyVarCtx} {T : String} {T_d : BC.TypeDecl}
    {αs : List (Option Lifetime)} {ts : List BC.Ty} {n : Nat} {γs : List (Option Lifetime)}
    (ν : SymbolicId → SymbolicId) (σ : BC.RenSubst) (η : Equiv.Perm SymbolicId)
    (hη : ∀ a ∈ Δ_s.names,
      (σ.applyTy a).substSymbolicIds η = (σ.applyTy a).substSymbolicIds ν)
    (hD : D.WellFormed) (hσc : ∀ x ∈ Δ_s.names, (σ.ty x).ClosedIn [])
    (hd : D.HasTypeDecl T T_d) (hn : n < T_d.constructors.length)
    (hw : (BC.Ty.adt T (αs.map BC.LftVar.ofOpt) ts).WellFormedV D Δ_s)
    (hi : ∀ v ∈ ts, (instantiateValueWithSymbolicIds ν σ v).WellFormedLayout D Δ) :
    BC.Ty.LayoutEquivalent D
      (.cons T n (ts.map (instantiateValueWithSymbolicIds ν σ))
        (T_d.fieldTypesExists n (αs.map (Option.map σ.applyLft))
          (ts.map (instantiateValueWithSymbolicIds ν σ)) (γs.map (Option.map σ.applyLft))))
      (instantiateValueWithSymbolicIds ν σ (.cons T n ts (T_d.fieldTypesExists n αs ts γs))) := by
  simp only [instantiateValueWithSymbolicIds]
  refine .cons rfl rfl (by simp only [List.length_map]) ?_ ?_ ?_
  · intro i hi'
    simp only [List.length_map] at hi'
    have hm := List.getElem_mem hi'
    simpa only [List.getElem_map] using
      (source_instantiate_compat ν σ η hη hD hσc
        ((BC.Ty.WellFormedV.adt_iff.mp hw).2.1 _ hm) (hi _ hm)).symm
  · simp only [BC.TypeDecl.length_fieldTypesExists, List.length_map]
  · intro k hk
    have hk' : k < (T_d.fieldTypesExists n αs ts γs).length := by
      simpa only [BC.TypeDecl.length_fieldTypesExists] using hk
    simpa only [List.getElem_map] using
      (source_fieldTypes_instantiate_layout ν σ η hη hD hσc hd hn hw hi k hk').symm

theorem source_env_write
    {D : BC.DeclCtx} {Δ_s : BC.TyVarCtx}
    (ν : SymbolicId → SymbolicId) (σ : BC.RenSubst) (η : Equiv.Perm SymbolicId)
    (hη : ∀ a ∈ Δ_s.names,
      (σ.applyTy a).substSymbolicIds η = (σ.applyTy a).substSymbolicIds ν)
    {Ω Ω' : BC.Env} {v : BC.Ty} {π : BC.Path}
    (hw : ∀ p ∈ Ω.bindings, p.2.WellFormedV D Δ_s)
    (hw' : ∀ p ∈ Ω'.bindings, p.2.WellFormedV D Δ_s)
    (hv : v.WellFormedL D Δ_s) (he : BC.Env.Write Ω π v Ω') :
    BC.Env.Write (instantiateEnvWithSymbolicIds ν σ Ω) π
      (instantiateValueWithSymbolicIds ν σ v) (instantiateEnvWithSymbolicIds ν σ Ω') := by
  have h := (envWrite_subst (σ := σ) (he.substSymbolicIds η.symm)).substSymbolicIds η
  rw [instantiate_env_conjugate_wellFormed σ ν η hη Ω hw,
    instantiate_env_conjugate_wellFormed σ ν η hη Ω' hw',
    instantiate_value_conjugate_wellFormed σ ν η hη v hv] at h
  exact h

theorem source_folded_branch
    {D : BC.DeclCtx} {Δ_s Δ : BC.TyVarCtx} {Ξ : BC.LftCtx}
    {T : String} {T_d : BC.TypeDecl} {αs : List (Option Lifetime)}
    {ts us : List BC.Ty} {c : Nat} {γs : List (Option Lifetime)} {Ω Ω' Ω_a : BC.Env}
    {p : BC.Place} {π : BC.Path}
    (ν : SymbolicId → SymbolicId) (σ : BC.RenSubst) (η : Equiv.Perm SymbolicId)
    (hη : ∀ a ∈ Δ_s.names,
      (σ.applyTy a).substSymbolicIds η = (σ.applyTy a).substSymbolicIds ν)
    (hD : D.WellFormed) (hσc : ∀ x ∈ Δ_s.names, (σ.ty x).ClosedIn []) (hd : D.HasTypeDecl T T_d)
    (hc : c < T_d.constructors.length)
    (hw : ∀ p ∈ Ω.bindings, p.2.WellFormedV D Δ_s)
    (ha : BC.Env.PlaceProj Ξ Ω p .immut (.adt T (αs.map BC.LftVar.ofOpt) ts) π)
    (hi : (BC.Ty.adt T ((αs.map (Option.map σ.applyLft)).map BC.LftVar.ofOpt) us).WellFormedV D Δ)
    (hlen : us.length = (ts.map (instantiateValueWithSymbolicIds ν σ)).length)
    (hargs : ∀ i (hi : i < us.length), BC.Ty.LayoutEquivalent D us[i]
      (ts.map (instantiateValueWithSymbolicIds ν σ))[i])
    (hb : BC.Env.LayoutEquivalent D Ω_a (instantiateEnvWithSymbolicIds ν σ Ω))
    (he : BC.Env.Write Ω π (.cons T c ts (T_d.fieldTypesExists c αs ts γs)) Ω') :
    ∃ Ω_a', BC.Env.Write Ω_a π
        (.cons T c us (T_d.fieldTypesExists c (αs.map (Option.map σ.applyLft)) us
          (γs.map (Option.map σ.applyLft)))) Ω_a' ∧
      BC.Env.LayoutEquivalent D Ω_a' (instantiateEnvWithSymbolicIds ν σ Ω') ∧
      (∀ p ∈ Ω'.bindings, p.2.WellFormedV D Δ_s) := by
  have hwroot := envAccess_wellFormed hw ha
  have hcompat := unfold_cons_compat_exists (γs := γs) hD hd hc hwroot
  have hwnew := (BC.Compat.wellFormedL_iff hD hcompat).mpr hwroot.toL
  have hwout := envWrite_wellFormed hD he (envAccess_read ha) hw hcompat
  have hrelArgs := BC.Ty.LayoutEquivalent.adt
    (αs := (αs.map (Option.map σ.applyLft)).map BC.LftVar.ofOpt) rfl rfl hd hlen hargs
  have hwi := layout_wellFormed hD hrelArgs hi.toL hi.1
  have hlci := (hrelArgs.closed_iff hD).mp hi.1
  have hiargs : ∀ v ∈ ts, (instantiateValueWithSymbolicIds ν σ v).WellFormedLayout D Δ := by
    intro v hv
    exact ((BC.Ty.WellFormedL.adt_iff.mp hwi).2 _ (List.mem_map.mpr ⟨v, hv, rfl⟩)).toLayout
      (BC.Tys.LC_iff.mp hlci.2 _ (List.mem_map.mpr ⟨v, hv, rfl⟩))
  have hbridge := source_unfold_cons_layout (γs := γs) ν σ η hη hD hσc hd hc hwroot hiargs
  have hnew := (unfold_cons_layout hD hd hi hwi hlen hargs).trans hbridge
  have hwrite := source_env_write ν σ η hη hw hwout hwnew he
  obtain ⟨Ω_a', hwrite', hlayout⟩ := hb.write hnew hwrite
  exact ⟨Ω_a', hwrite', hlayout, hwout⟩

/-- Instantiating a symbol-free declared type only brings the symbolic ids of the type
    arguments. -/
private theorem symbolicIds_substDecl_subset {T_d : BC.TypeDecl} :
    ∀ (f : BC.Ty) (αs : List (Option BC.LftVar)) (τs : List BC.Ty), f.symbolicIds = ∅ →
      ∀ x ∈ (f.substDecl T_d αs τs).symbolicIds,
        x ∈ τs.foldl (fun acc τ => acc ∪ τ.symbolicIds) ∅ := by
  have hl : ∀ (αs : List (Option BC.LftVar)) (τs : List BC.Ty) (vs : List BC.Ty),
      (∀ v ∈ vs, ∀ (αs : List (Option BC.LftVar)) (τs : List BC.Ty), v.symbolicIds = ∅ →
        ∀ x ∈ (v.substDecl T_d αs τs).symbolicIds,
          x ∈ τs.foldl (fun acc τ => acc ∪ τ.symbolicIds) ∅) →
      vs.foldl (fun acc τ => acc ∪ τ.symbolicIds) ∅ = ∅ →
      ∀ x ∈ (vs.map (BC.Ty.substDecl T_d αs τs)).foldl (fun acc τ => acc ∪ τ.symbolicIds) ∅,
        x ∈ τs.foldl (fun acc τ => acc ∪ τ.symbolicIds) ∅ := by
    intro αs τs vs ih h x hx
    rw [BC.Tys.foldl_symbolicIds_eq_empty] at h
    obtain ⟨v, hv, hxv⟩ := ((mem_foldl_union BC.Ty.symbolicIds _ ∅ x).mp hx).resolve_left
      (Finset.notMem_empty x)
    obtain ⟨v₀, hv₀, rfl⟩ := List.mem_map.mp hv
    exact ih v₀ hv₀ αs τs (h.2 v₀ hv₀) x hxv
  intro f
  induction f using BC.Ty.induct with
  | lit => intro _ _ _ x hx; simp [BC.Ty.substDecl, BC.Ty.symbolicIds] at hx
  | symbolic => intro _ _ h; simp [BC.Ty.symbolicIds] at h
  | bot τ _ => intro _ _ _ x hx; simp [BC.Ty.substDecl, BC.Ty.symbolicIds] at hx
  | ifThenElse s τ₀ τ₁ _ _ => intro _ _ h; simp [BC.Ty.symbolicIds] at h
  | var a =>
      intro αs τs _ x hx
      simp only [BC.Ty.substDecl, BC.TypeDecl.tyArg] at hx
      split at hx
      · rename_i j _
        cases hj : τs[j]? with
        | none => rw [hj] at hx; simp [BC.Ty.symbolicIds] at hx
        | some τ_j =>
            rw [hj, Option.getD_some] at hx
            exact (mem_foldl_union BC.Ty.symbolicIds τs ∅ x).mpr
              (Or.inr ⟨τ_j, List.mem_of_getElem? hj, hx⟩)
      · simp [BC.Ty.symbolicIds] at hx
  | tuple vs ih =>
      intro αs τs h x hx
      simp only [BC.Ty.symbolicIds] at h
      simp only [BC.Ty.substDecl, BC.Ty.symbolicIds] at hx
      exact hl αs τs vs ih h x hx
  | adt T βs vs ih =>
      intro αs τs h x hx
      simp only [BC.Ty.symbolicIds] at h
      simp only [BC.Ty.substDecl, BC.Ty.symbolicIds] at hx
      exact hl αs τs vs ih h x hx
  | cons T n vs ws _ ihw =>
      intro αs τs h x hx
      simp only [BC.Ty.symbolicIds] at h
      simp only [BC.Ty.substDecl, BC.Ty.symbolicIds] at hx
      exact hl αs τs ws ihw h x hx
  | mutBorrow α p c ihp ihc =>
      intro αs τs h x hx
      simp only [BC.Ty.symbolicIds, Finset.union_eq_empty] at h
      simp only [BC.Ty.substDecl, BC.Ty.symbolicIds, Finset.mem_union] at hx
      rcases hx with hx | hx
      · exact ihp αs τs h.1 x hx
      · exact ihc αs τs h.2 x hx
  | shrBorrow α τ ih | mutLoan α τ ih | shrLoan α τ ih | box τ ih =>
      intro αs τs h x hx
      simp only [BC.Ty.symbolicIds] at h
      simp only [BC.Ty.substDecl, BC.Ty.symbolicIds] at hx
      exact ih αs τs h x hx
  | resBorrow α p β f ihp ihf =>
      intro αs τs h x hx
      simp only [BC.Ty.symbolicIds, Finset.union_eq_empty] at h
      simp only [BC.Ty.substDecl, BC.Ty.symbolicIds, Finset.mem_union] at hx
      rcases hx with hx | hx
      · exact ihp αs τs h.1 x hx
      · exact ihf αs τs h.2 x hx
  | resLoan α p c β f ihp ihc ihf =>
      intro αs τs h x hx
      simp only [BC.Ty.symbolicIds, Finset.union_eq_empty] at h
      simp only [BC.Ty.substDecl, BC.Ty.symbolicIds, Finset.mem_union] at hx
      rcases hx with (hx | hx) | hx
      · exact ihp αs τs h.1.1 x hx
      · exact ihc αs τs h.1.2 x hx
      · exact ihf αs τs h.2 x hx
  | variants U us V _ ihV =>
      intro αs τs h x hx
      rw [BC.Ty.substDecl_variants, BC.Ty.mem_symbolicIds_variants] at hx
      obtain ⟨ws, hws, w, hw, hxw⟩ := hx
      obtain ⟨ws?, hws?, hwseq⟩ := List.mem_map.mp hws
      obtain ⟨vs, rfl, rfl⟩ := Option.map_eq_some_iff.mp hwseq
      obtain ⟨v, hv, rfl⟩ := List.mem_map.mp hw
      have hv₀ : v.symbolicIds = ∅ := by
        apply Finset.eq_empty_iff_forall_notMem.mpr
        intro y hy
        have hy' : y ∈ (BC.Ty.variants U us V).symbolicIds :=
          BC.Ty.mem_symbolicIds_variants.mpr ⟨vs, hws?, v, hv, hy⟩
        rw [h] at hy'
        exact Finset.notMem_empty y hy'
      exact ihV vs hws? v hv αs τs hv₀ x hxw
  | fnPtr n C vs τ ihs ih =>
      intro αs τs h x hx
      have hshift : ∀ y ∈ (τs.map (BC.Ty.shiftLft 0)).foldl (fun acc τ => acc ∪ τ.symbolicIds) ∅,
          y ∈ τs.foldl (fun acc τ => acc ∪ τ.symbolicIds) ∅ := by
        intro y hy
        obtain ⟨τ', hτ', hy⟩ := ((mem_foldl_union BC.Ty.symbolicIds _ ∅ y).mp hy).resolve_left
          (Finset.notMem_empty y)
        obtain ⟨τ, hτ, rfl⟩ := List.mem_map.mp hτ'
        rw [BC.Ty.symbolicIds_shiftLft] at hy
        exact (mem_foldl_union BC.Ty.symbolicIds τs ∅ y).mpr (Or.inr ⟨τ, hτ, hy⟩)
      simp only [BC.Ty.symbolicIds, Finset.union_eq_empty] at h
      simp only [BC.Ty.substDecl, BC.Ty.symbolicIds, Finset.mem_union] at hx
      rcases hx with hx | hx
      · exact hshift x (hl _ _ vs ihs h.1 x hx)
      · exact hshift x (ih _ _ h.2 x hx)

theorem source_unfold_symbolicIds_subset
    {D : BC.DeclCtx} {T : String} {T_d : BC.TypeDecl}
    {αs : List (Option Lifetime)} {ts : List BC.Ty} {c : Nat} {γs : List (Option Lifetime)}
    (hD : D.WellFormed) (hd : D.HasTypeDecl T T_d)
    (hc : c < T_d.constructors.length) :
    (BC.Ty.cons T c ts (T_d.fieldTypesExists c αs ts γs)).symbolicIds ⊆
      (BC.Ty.adt T (αs.map BC.LftVar.ofOpt) ts).symbolicIds := by
  intro s hs
  obtain ⟨-, -, -, -, -, -, -, -, -, -, hsym⟩ :=
    hD.consistent hd
  have hctor : T_d.ctor c ∈ T_d.constructors := by
    simp only [BC.TypeDecl.ctor, List.getElem?_eq_getElem hc, Option.getD_some]
    exact List.getElem_mem hc
  simp only [BC.Ty.symbolicIds] at hs ⊢
  obtain ⟨υ, hυ, hsυ⟩ := ((mem_foldl_union BC.Ty.symbolicIds _ ∅ s).mp hs).resolve_left
    (Finset.notMem_empty s)
  rw [BC.TypeDecl.fieldTypesExists_eq_substDecl] at hυ
  obtain ⟨f, hf, rfl⟩ := List.mem_map.mp hυ
  exact symbolicIds_substDecl_subset f _ ts (hsym _ hctor f hf) s hsυ

end BorrowCheck.LLBCA.Call
