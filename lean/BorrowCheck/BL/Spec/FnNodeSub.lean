module

public import BorrowCheck.BL.Spec.FnServeOpen
public import BorrowCheck.BL.Spec.FnLeHead
public import BorrowCheck.BL.Spec.FnSubAdt

@[expose] public section

set_option linter.unusedSectionVars false
set_option linter.concreteInstances false

/-! The owner's order between two pointer nodes from BC's `fnptr` derivation alone (no semantic premise on the
    components): the core of `Subtype-FnPtr`, also used at the pointer templates of a declared type. -/

namespace BorrowCheck.BL.Sound

open BorrowCheck.BC BorrowCheck.BL.FromBC Share

variable [Adts] {A : Type} {W : Type} [Worlds W A] {ι : Interp A} {w : W} {D : DeclCtx} {Δ : TyVarCtx}

/-- **Pointer nodes ordered by BC's `fnptr` derivation**, the source well formed. -/
theorem fnNode_le [AdtsDecls D] (hD : D.WellFormed) {Γ : LftCtx} {τ τ' : Ty}
    (hder : SubtypeM D Δ Γ ∅ .fnptr τ τ') (hwf : τ.WellFormed D Δ)
    (hτ : ∃ n C τs τo, τ = .fnPtr n C τs τo) (hτ' : ∃ n C τs τo, τ' = .fnPtr n C τs τo)
    (hfin : Δ.names.Finite) (hR : ReadsOn ι.args) (hm : Models ι.lft Γ w) :
    ∀ v, w ≤ v → v ⊩ shareIn ι τ ≤ shareIn ι τ' := by
  have e : τ.shape = τ'.shape := (hder.wf_compat hD hwf).toShape
  have e' : ι.shapeOf τ = ι.shapeOf τ' := by unfold Interp.shapeOf; rw [e]
  have hD' : Adts.decls.WellFormed := AdtsDecls.decls_eq (D := D) ▸ hD
  have hder' : SubtypeM Adts.decls Δ Γ ∅ .fnptr τ τ' := AdtsDecls.decls_eq (D := D) ▸ hder
  have hwf' : τ.WellFormed Adts.decls Δ := AdtsDecls.decls_eq (D := D) ▸ hwf
  obtain ⟨a₁, a₂, a₃, a₄, rfl⟩ := hτ
  obtain ⟨b₁, b₂, b₃, b₄, rfl⟩ := hτ'
  intro v hv
  show v ⊩ Share.fn (FnNode.ty (BCLeaf.ty (((Ty.fnPtr a₁ a₂ a₃ a₄).resolve ι.sym).skelIn ι.args.codeSk)
      (ι.shapeOf (.fnPtr a₁ a₂ a₃ a₄)))) (((Ty.fnPtr a₁ a₂ a₃ a₄).resolve ι.sym).atomsIn ι.lft ι.args.codeAtoms)
      (ι.shapeOf (.fnPtr a₁ a₂ a₃ a₄)) ≤
    Share.fn (FnNode.ty (BCLeaf.ty (((Ty.fnPtr b₁ b₂ b₃ b₄).resolve ι.sym).skelIn ι.args.codeSk)
      (ι.shapeOf (.fnPtr b₁ b₂ b₃ b₄)))) (((Ty.fnPtr b₁ b₂ b₃ b₄).resolve ι.sym).atomsIn ι.lft ι.args.codeAtoms)
      (ι.shapeOf (.fnPtr b₁ b₂ b₃ b₄))
  rw [e']
  refine fnTy_le_fnTy fun u hu k₀ as₀ hs => ?_
  obtain ⟨g, shs, -, -, rfl, -, rfl, -⟩ := servesBC_iff.1 hs
  rw [← e'] at hs
  try rw [e']
  exact servesBC_open_sub hD' hfin hR hder' hwf' ⟨_, _, _, _, rfl⟩ hm (hv.trans hu) hs

/-- **BC's `fnptr` comparison of the two instances of a pointer template**, from the premises of `Subtype-Adt`
    (positional) and the well-formedness of both sides. -/
theorem fnInst_sub (hD : D.WellFormed) {Γ : LftCtx} {m : SubtypeMode} {T : String} {T_d : TypeDecl}
    {αs αs' : List (Option Lifetime)} {τs τs' : List Ty} (hd : D.HasTypeDecl T T_d)
    (hlenα : αs.length = αs'.length) (hlenτ : τs.length = τs'.length)
    (hl : ∀ i (hi : i < αs.length), LftComp Γ (T_d.lftVariance i) αs[i] αs'[i])
    (ht : ∀ j (hj : j < τs.length), SubtypeMV D Δ Γ (T_d.adtMode j m) (T_d.tyVarVariance j) τs[j] (τs'[j]'(by omega)))
    (hw : (Ty.adt T (αs.map LftVar.ofOpt) τs).WellFormed D Δ)
    (hw' : (Ty.adt T (αs'.map LftVar.ofOpt) τs').WellFormed D Δ)
    {q : Variance} {F : Ty} (hF : WfDeclTy D q T_d F) (hfn : ∃ n C τs τ, F = .fnPtr n C τs τ) :
    SubtypeMV D Δ Γ .fnptr q (F.subst (T_d.substParams αs τs)) (F.subst (T_d.substParams αs' τs')) := by
  obtain ⟨n, C, fs, f₀, rfl⟩ := hfn
  have hwa := Ty.WellFormed.adt_iff.mp hw
  have hwa' := Ty.WellFormed.adt_iff.mp hw'
  obtain ⟨T_d₁, hd₁, _, hlenτd⟩ := hwa.1
  obtain rfl := hd.unique hd₁
  have hcons := hD.consistent hd
  have hshape : τs.map Ty.shape = τs'.map Ty.shape := by
    refine List.ext_getElem (by simpa using hlenτ) fun j hj _ => ?_
    simp only [List.getElem_map]
    exact (ht j (by simpa using hj)).toShape
  have hok : SubstWfOk D T_d Δ τs τs' :=
    ⟨hD, hlenτd, by omega, fun v hv => (hwa.2.1 v hv).toL, fun v hv => (hwa'.2.1 v hv).toL, hshape,
      fun v hv => (hwa.2.1 v hv).closed, fun v hv => (hwa'.2.1 v hv).closed⟩
  have hokC : SubstWfOkC D T_d Δ τs τs' :=
    SubstWfOkC.of_positional hok hwa.2.1 hwa'.2.1 hcons.2.2.2.2.2.1
  have hlftB := TypeDecl.lftArg_bridge hcons.2.2.2.2.1 hlenα hl
  rw [Ty.subst_substParams, Ty.subst_substParams]
  refine fnSub_of_adt (m := m) hcons.2.2.2.2.2.1 hF.variance hF.fnv hshape hlftB (fun j hj _ => ?_) hokC hF.wf hF.arity
    hF.noEmpty
  have hjτ : j < τs.length := by omega
  rw [TypeDecl.tyArg_getElem hcons.2.2.2.2.2.1 hj, TypeDecl.tyArg_getElem hcons.2.2.2.2.2.1 hj,
    List.getElem?_eq_getElem hjτ, List.getElem?_eq_getElem (show j < τs'.length by omega)]
  simpa [TypeDecl.tyVarVariance_getElem hj] using ht j hjτ

/-- The instances of a template of `T_d` at the arguments of a well-formed `adt T αs τs` are well formed. -/
theorem adtInst_wf (hD : D.WellFormed) {T : String} {T_d : TypeDecl} {αs : List (Option Lifetime)} {τs : List Ty}
    (hd : D.HasTypeDecl T T_d) (hw : (Ty.adt T (αs.map LftVar.ofOpt) τs).WellFormed D Δ) {F : Ty}
    (hF : F.WellFormed D T_d.tyVarCtx) : (F.subst (T_d.substParams αs τs)).WellFormed D Δ := by
  have hwa := Ty.WellFormed.adt_iff.mp hw
  obtain ⟨T_d₁, hd₁, _, hlenτd⟩ := hwa.1
  obtain rfl := hd.unique hd₁
  have hok : SubstWfOk D T_d Δ τs τs :=
    ⟨hD, hlenτd, hlenτd, fun v hv => (hwa.2.1 v hv).toL, fun v hv => (hwa.2.1 v hv).toL, rfl,
      fun v hv => (hwa.2.1 v hv).closed, fun v hv => (hwa.2.1 v hv).closed⟩
  rw [Ty.subst_substParams]
  exact (SubstWfOkC.of_positional hok hwa.2.1 hwa.2.1 (hD.consistent hd).2.2.2.2.2.1).wfInst hF

/-- **The two instances of a pointer template of a declared type, ordered at every future** in the directions the
    template's variance allows, from the premises of `Subtype-Adt`. -/
theorem fnInst_le [AdtsDecls D] (hD : D.WellFormed) {Γ : LftCtx} {m : SubtypeMode} {T : String} {T_d : TypeDecl}
    {αs αs' : List (Option Lifetime)} {τs τs' : List Ty} (hd : D.HasTypeDecl T T_d)
    (hlenα : αs.length = αs'.length) (hlenτ : τs.length = τs'.length)
    (hl : ∀ i (hi : i < αs.length), LftComp Γ (T_d.lftVariance i) αs[i] αs'[i])
    (ht : ∀ j (hj : j < τs.length), SubtypeMV D Δ Γ (T_d.adtMode j m) (T_d.tyVarVariance j) τs[j] (τs'[j]'(by omega)))
    (hw : (Ty.adt T (αs.map LftVar.ofOpt) τs).WellFormed D Δ)
    (hw' : (Ty.adt T (αs'.map LftVar.ofOpt) τs').WellFormed D Δ)
    {q : Variance} {F : Ty} (hF : WfDeclTy D q T_d F) (hfn : ∃ n C τs τ, F = .fnPtr n C τs τ)
    (hfin : Δ.names.Finite) (hR : ReadsOn ι.args) (hm : Models ι.lft Γ w) :
    (q ≠ .contravariant → ∀ v, w ≤ v →
      v ⊩ shareIn ι (F.subst (T_d.substParams αs τs)) ≤ shareIn ι (F.subst (T_d.substParams αs' τs'))) ∧
    (q ≠ .covariant → ∀ v, w ≤ v →
      v ⊩ shareIn ι (F.subst (T_d.substParams αs' τs')) ≤ shareIn ι (F.subst (T_d.substParams αs τs))) := by
  have hS := fnInst_sub hD hd hlenα hlenτ hl ht hw hw' hF hfn
  have fi : ∀ {αs : List (Option Lifetime)} {τs : List Ty},
      ∃ n C τs₁ τ, F.subst (T_d.substParams αs τs) = .fnPtr n C τs₁ τ := fun {_ _} => by
    obtain ⟨n, C, fs, f₀, rfl⟩ := hfn
    simp only [Ty.subst]; exact ⟨_, _, _, _, rfl⟩
  have w₁ := adtInst_wf hD hd hw hF.wf
  have w₂ := adtInst_wf hD hd hw' hF.wf
  refine ⟨fun hq => ?_, fun hq => ?_⟩
  · cases hS with
    | covariant h => exact fnNode_le hD h w₁ fi fi hfin hR hm
    | invariant h _ => exact fnNode_le hD h w₁ fi fi hfin hR hm
    | contravariant _ => exact absurd rfl hq
  · cases hS with
    | contravariant h => exact fnNode_le hD h w₂ fi fi hfin hR hm
    | invariant _ h => exact fnNode_le hD h w₂ fi fi hfin hR hm
    | covariant _ => exact absurd rfl hq

/-- **The two instances of a pointer template of a declared type at an argument list and its ending**, ordered
    both ways at every future (End-Adt; BC's `Ty.substDecl_endLifetimes` and `EndCollapse.subtype_fnPtr`). -/
theorem fnInst_end [AdtsDecls D] (hD : D.WellFormed) {Γ : LftCtx} {T : String} {T_d : TypeDecl}
    {αs αs' : List (Option Lifetime)} {τs τs' : List Ty} (hd : D.HasTypeDecl T T_d)
    (hlenα : αs.length = αs'.length) (hα : ∀ i (hi : i < αs.length), αs'[i] = Γ.endLft αs[i])
    (hlen : τs.length = τs'.length) (hargs : ∀ j (hj : j < τs.length), Ty.EndLifetimes D Γ τs[j] (τs'[j]'(by omega)))
    (hw : (Ty.adt T (αs.map LftVar.ofOpt) τs).WellFormed D Δ)
    {q : Variance} {F : Ty} (hF : WfDeclTy D q T_d F) (hfn : ∃ n C τs τ, F = .fnPtr n C τs τ)
    (hfin : Δ.names.Finite) (hR : ReadsOn ι.args) (hm : Models ι.lft Γ w) :
    (∀ v, w ≤ v → v ⊩ shareIn ι (F.subst (T_d.substParams αs τs)) ≤ shareIn ι (F.subst (T_d.substParams αs' τs'))) ∧
    (∀ v, w ≤ v → v ⊩ shareIn ι (F.subst (T_d.substParams αs' τs')) ≤ shareIn ι (F.subst (T_d.substParams αs τs))) := by
  have hend : Ty.EndLifetimes D Γ (Ty.adt T (αs.map LftVar.ofOpt) τs) (Ty.adt T (αs'.map LftVar.ofOpt) τs') :=
    .adt rfl rfl hlenα hα hlen hargs
  have hw' := hend.wf_fwd hD hw
  have hwa := Ty.WellFormed.adt_iff.mp hw
  have hwa' := Ty.WellFormed.adt_iff.mp hw'
  obtain ⟨T_d₁, hd₁, _, hlenτd⟩ := hwa.1
  obtain rfl := hd.unique hd₁
  have hshape : τs.map Ty.shape = τs'.map Ty.shape := by
    refine List.ext_getElem (by simpa using hlen) fun j hj _ => ?_
    simp only [List.getElem_map]
    exact ((hargs j (by simpa using hj)).shape).symm
  have hok : SubstWfOk D T_d Δ τs τs' :=
    ⟨hD, hlenτd, by omega, fun v hv => (hwa.2.1 v hv).toL, fun v hv => (hwa'.2.1 v hv).toL, hshape,
      fun v hv => (hwa.2.1 v hv).closed, fun v hv => (hwa'.2.1 v hv).closed⟩
  have hokC : SubstWfOkC D T_d Δ τs τs' :=
    SubstWfOkC.of_positional hok hwa.2.1 hwa'.2.1 (hD.consistent hd).2.2.2.2.2.1
  have hαe : αs' = endLftArgs Γ αs :=
    List.ext_getElem (by simp [endLftArgs, hlenα]) fun i h₁ _ => by
      simp only [endLftArgs, List.getElem_map]; exact hα i (by omega)
  have hE := Ty.substDecl_endLifetimes (αs := αs) hok hokC.annOk hlen hargs F hF.wf.toLayoutBound hF.wf
  rw [← hαe, ← Ty.subst_substParams, ← Ty.subst_substParams] at hE
  have w₁ := adtInst_wf hD hd hw hF.wf
  have w₂ := hE.wf_fwd hD w₁
  have fi : ∀ {αs : List (Option Lifetime)} {τs : List Ty},
      ∃ n C τs₁ τ, F.subst (T_d.substParams αs τs) = .fnPtr n C τs₁ τ := fun {_ _} => by
    obtain ⟨n, C, fs, f₀, rfl⟩ := hfn
    simp only [Ty.subst]; exact ⟨_, _, _, _, rfl⟩
  obtain ⟨n₁, C₁, fs₁, f₁, e₁⟩ := fi (αs := αs) (τs := τs)
  have hb := EndCollapse.subtype_fnPtr hD (Δ := Δ) (endCollapse_id Γ) (e₁ ▸ w₁.toL) (e₁ ▸ w₁.closed) (e₁ ▸ hE) ∅ .fnptr
  rw [Ty.substLifetimes_id, ← e₁] at hb
  exact ⟨fnNode_le hD hb.2 w₁ fi fi hfin hR hm, fnNode_le hD hb.1 w₂ fi fi hfin hR hm⟩

end BorrowCheck.BL.Sound
