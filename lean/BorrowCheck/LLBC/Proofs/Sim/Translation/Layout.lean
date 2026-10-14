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
  have h := Call.fieldTypes_subst (σ := σ) (n := n)
    (αs := (αs.map some : List (Option BC.LftVar))) hD hd hlen
  convert h using 2
  clear h
  induction αs with
  | nil => rfl
  | cons a l ih =>
      simp only [List.map_cons] at ih ⊢
      exact congrArg (List.cons _) ih

private theorem rename_id_opt (α : Option BC.LftVar) : α.map (BC.LftVar.rename id) = α := by
  cases α with
  | none => rfl
  | some a =>
      cases a with
      | free a => rfl
      | bound b => rfl

private theorem map_subst_eq_self {σ : BC.Subst} {τs : List BC.Value}
    (h : ∀ τ ∈ τs, τ.subst σ = τ) :
    τs.map (BC.Value.subst σ) = τs := by
  calc
    _ = τs.map id := List.map_congr_left h
    _ = τs := List.map_id τs

private theorem subst_noVar_of_lft_id (τ : BC.Value) :
    ∀ σ : BC.Subst, σ.lft = id → τ.hasNoVariable → τ.subst σ = τ := by
  induction τ using BC.Value.induct with
  | symbolic s l => intro σ _ h; simp only [BC.Value.subst]
  | ifThenElse s left right ihl ihr =>
      intro σ hσ h
      simp only [BC.Value.hasNoVariable] at h
      simp only [BC.Value.subst, ihl σ hσ h.1, ihr σ hσ h.2]
  | lit l => intro σ _ h; simp [BC.Value.subst]
  | var a => intro σ _ h; simp [BC.Value.hasNoVariable] at h
  | fnPtr n C τs τ ihs ih =>
      intro σ hσ h
      simp only [BC.Value.hasNoVariable] at h
      have hσ' : σ.shift.lft = id := hσ
      have hm := map_subst_eq_self (fun τ' ht => ihs τ' ht σ.shift hσ' (h.1 τ' ht))
      have hC : C.map (fun c => (⟨c.shorter.map (BC.LftVar.rename σ.lft),
          c.longer.map (BC.LftVar.rename σ.lft)⟩ : BC.LftVarConstraint)) = C := by
        rw [hσ]
        calc
          _ = C.map id := List.map_congr_left (fun c _ => by
                simp only [rename_id_opt, id])
          _ = C := List.map_id C
      simp only [BC.Value.subst, hm, ih σ.shift hσ' h.2, hC]
  | tuple τs ih =>
      intro σ hσ h
      simp only [BC.Value.hasNoVariable] at h
      have hm := map_subst_eq_self (fun τ ht => ih τ ht σ hσ (h τ ht))
      simpa only [BC.Value.subst] using congrArg BC.Value.tuple hm
  | mutBorrow α p c ihp ihc =>
      intro σ hσ h
      simp only [BC.Value.hasNoVariable] at h
      simp only [BC.Value.subst, ihp σ hσ h.1, ihc σ hσ h.2, hσ, rename_id_opt]
  | resBorrow α p β f ihp ihf =>
      intro σ hσ h
      simp only [BC.Value.hasNoVariable] at h
      simp only [BC.Value.subst, ihp σ hσ h.1, ihf σ hσ h.2, hσ, rename_id_opt]
  | resLoan α p c β f ihp ihc ihf =>
      intro σ hσ h
      simp only [BC.Value.hasNoVariable] at h
      simp only [BC.Value.subst, ihp σ hσ h.1, ihc σ hσ h.2.1, ihf σ hσ h.2.2, hσ,
        rename_id_opt]
  | shrBorrow α τ ih =>
      intro σ hσ h
      simp only [BC.Value.hasNoVariable] at h
      simp only [BC.Value.subst, ih σ hσ h, hσ, rename_id_opt]
  | mutLoan α τ ih =>
      intro σ hσ h
      simp only [BC.Value.hasNoVariable] at h
      simp only [BC.Value.subst, ih σ hσ h, hσ, rename_id_opt]
  | shrLoan α τ ih =>
      intro σ hσ h
      simp only [BC.Value.hasNoVariable] at h
      simp only [BC.Value.subst, ih σ hσ h, hσ, rename_id_opt]
  | box τ ih =>
      intro σ hσ h
      simp only [BC.Value.hasNoVariable] at h
      simpa only [BC.Value.subst] using congrArg BC.Value.box (ih σ hσ h)
  | adt T αs τs ih =>
      intro σ hσ h
      simp only [BC.Value.hasNoVariable] at h
      have hm := map_subst_eq_self (fun τ ht => ih τ ht σ hσ (h τ ht))
      simp only [BC.Value.subst, hm, hσ, rename_id_opt, List.map_id']
  | cons T n τs vs iht ihv =>
      intro σ hσ h
      simp only [BC.Value.hasNoVariable] at h
      have ht := map_subst_eq_self (fun τ hm => iht τ hm σ hσ (h.1 τ hm))
      have hv := map_subst_eq_self (fun τ hm => ihv τ hm σ hσ (h.2 τ hm))
      simp only [BC.Value.subst, ht, hv]
  | bot τ ih =>
      intro σ hσ h
      simp only [BC.Value.hasNoVariable] at h
      simpa only [BC.Value.subst] using congrArg BC.Value.bot (ih σ hσ h)

private theorem map_shape_congr {f g : BC.Value → BC.Value} {τs : List BC.Value}
    (h : ∀ τ ∈ τs, (f τ).shape = (g τ).shape) :
    (τs.map f).map BC.Value.shape = (τs.map g).map BC.Value.shape := by
  simp only [List.map_map]
  exact List.map_congr_left h

/-- The shape of a substituted type only depends on the shapes of the types
    substituted for the type variables. -/
private theorem shape_subst_congr (τ : BC.Value) :
    ∀ σ σ' : BC.Subst, (∀ a, (σ.ty a).shape = (σ'.ty a).shape) →
      (τ.subst σ).shape = (τ.subst σ').shape := by
  induction τ using BC.Value.induct with
  | symbolic s l => intro σ σ' _; simp only [BC.Value.subst]
  | ifThenElse s left right ihl ihr =>
      intro σ σ' h
      simpa only [BC.Value.subst, BC.Value.shape] using ihl σ σ' h
  | lit l => intro σ σ' _; simp only [BC.Value.subst]
  | var a => intro σ σ' h; simpa only [BC.Value.subst] using h a
  | fnPtr n C τs τ ihs ih =>
      intro σ σ' h
      have h' : ∀ a, (σ.shift.ty a).shape = (σ'.shift.ty a).shape := by
        intro a
        simp only [BC.Subst.shift, BC.Value.shape_shiftLft]
        exact h a
      simp only [BC.Value.subst, BC.Value.shape,
        map_shape_congr (fun τ' ht => ihs τ' ht σ.shift σ'.shift h'), ih σ.shift σ'.shift h']
  | tuple τs ih =>
      intro σ σ' h
      simp only [BC.Value.subst, BC.Value.shape, map_shape_congr (fun τ ht => ih τ ht σ σ' h)]
  | mutBorrow α p c ihp ihc =>
      intro σ σ' h
      simp only [BC.Value.subst, BC.Value.shape, ihp σ σ' h, ihc σ σ' h]
  | resBorrow α p β f ihp ihf =>
      intro σ σ' h
      simp only [BC.Value.subst, BC.Value.shape, ihp σ σ' h, ihf σ σ' h]
  | resLoan α p c β f ihp ihc ihf =>
      intro σ σ' h
      simpa only [BC.Value.subst, BC.Value.shape] using ihc σ σ' h
  | shrBorrow α τ ih =>
      intro σ σ' h
      simp only [BC.Value.subst, BC.Value.shape, ih σ σ' h]
  | mutLoan α τ ih =>
      intro σ σ' h
      simpa only [BC.Value.subst, BC.Value.shape] using ih σ σ' h
  | shrLoan α τ ih =>
      intro σ σ' h
      simpa only [BC.Value.subst, BC.Value.shape] using ih σ σ' h
  | box τ ih =>
      intro σ σ' h
      simp only [BC.Value.subst, BC.Value.shape, ih σ σ' h]
  | adt T αs τs ih =>
      intro σ σ' h
      simp only [BC.Value.subst, BC.Value.shape, map_shape_congr (fun τ ht => ih τ ht σ σ' h)]
  | cons T n τs vs iht ihv =>
      intro σ σ' h
      simp only [BC.Value.subst, BC.Value.shape, map_shape_congr (fun τ ht => iht τ ht σ σ' h)]
  | bot τ ih =>
      intro σ σ' h
      simpa only [BC.Value.subst, BC.Value.shape] using ih σ σ' h

private theorem subst_layout_noVar (Δ : TyVarCtx) (τ : BC.Value) :
    τ.hasNoVariable → τ.subst Δ.layoutSubst = τ :=
  subst_noVar_of_lft_id τ Δ.layoutSubst rfl

private theorem hasType_layout_compat {D : BC.DeclCtx} {Δ : TyVarCtx}
    {Γ Ξ : BC.LftCtx} {Α Β : BC.LftSet} {allowDead : Bool} {v : Value} {τ : BC.Value}
    (hD : D.WellFormed) (hw : v.WellFormed D Δ Γ Α allowDead)
    (ht : HasType D Δ Ξ Β v τ) :
    BC.Compat D (v.toBC.subst Δ.layoutSubst) (τ.subst Δ.layoutSubst) := by
  exact Call.compat_subst hD hw.toBC.arityOk (ht.toCompatRec hD hw.toBC)

private theorem compatType_layout_compat {D : BC.DeclCtx} {Δ : TyVarCtx}
    {Γ : BC.LftCtx} {Α : BC.LftSet} {allowDead : Bool} {v : Value} {τ : BC.Value}
    (hD : D.WellFormed) (hw : v.WellFormed D Δ Γ Α allowDead)
    (ht : CompatType D v τ) :
    BC.Compat D (v.toBC.subst Δ.layoutSubst) (τ.subst Δ.layoutSubst) := by
  exact Call.compat_subst hD hw.toBC.arityOk ht

private theorem sequence_layout_compat {D : BC.DeclCtx} {Δ : TyVarCtx}
    {Γ : BC.LftCtx} {Α : BC.LftSet} {τ : BC.Value} {τs : List BC.Value}
    (hD : D.WellFormed) (hw : τ.WellFormedRec D Δ.toBC)
    (hs : subtypeSequence D Δ Γ Α τ τs) :
    BC.Compat D (τ.subst Δ.layoutSubst) ((latestFuture τ τs).subst Δ.layoutSubst) :=
  Call.compat_subst hD hw.arityOk ((subtypeSequence.baseToLatest hs).toCompatRec hD hw)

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

theorem cons_wf_transport {D : BC.DeclCtx} {δ : BC.TyVarCtx}
    {T : String} {n : Nat}
    {ts ts' vs vs' : List BC.Value} (hD : D.WellFormed)
    (hw : (BC.Value.cons T n ts vs).WellFormedRec D δ)
    (hh : List.Forall₂ (BC.Compat D) ts ts')
    (hv : List.Forall₂ (BC.Compat D) vs vs') :
    (BC.Value.cons T n ts' vs').WellFormedRec D δ :=
  BC.Value.WellFormedRec.cons_transport hD hw hh hv

/-- A lifetime map preserves compatibility. -/
theorem bc_mapOpt_compat {D : BC.DeclCtx} {δ : BC.TyVarCtx}
    (hD : D.WellFormed) (σ : Option Lifetime → Option Lifetime) {τ : BC.Value}
    (hw : τ.WellFormedRec D δ) : BC.Compat D τ (τ.mapOptLifetimes σ) :=
  BC.Value.compat_mapOptLifetimesRec hD σ hw

/-- Mapping the lifetimes of a type is reversible up to compatibility, reading
    the well-formedness of the *mapped* type. -/
private theorem bc_mapOpt_compat_rev {D : BC.DeclCtx} {δ : BC.TyVarCtx}
    (hD : D.WellFormed) (g : Option Lifetime → Option Lifetime) {τ : BC.Value}
    (hw : (τ.mapOptLifetimes g).WellFormedRec D δ) : BC.Compat D (τ.mapOptLifetimes g) τ := by
  induction τ using BC.Value.induct with
  | lit l => exact .refl (by simp [BC.Value.mapOptLifetimes])
  | symbolic s l => exact .refl (by simp [BC.Value.mapOptLifetimes])
  | var a => exact .refl (by simp [BC.Value.mapOptLifetimes])
  | fnPtr m C ts t ihs ih =>
      simp only [BC.Value.mapOptLifetimes] at hw ⊢
      rw [BC.Value.WellFormedRec.fnPtr_iff] at hw
      refine .fnPtr rfl rfl (by simp) ?_ (ih hw.2)
      intro i hi
      have hi' : i < ts.length := by simpa using hi
      simpa only [List.getElem_map] using
        ihs _ (List.getElem_mem hi') (hw.1 _ (List.mem_map_of_mem (List.getElem_mem hi')))
  | ifThenElse s τ₀ τ₁ ih₀ ih₁ =>
      simp only [BC.Value.mapOptLifetimes] at hw ⊢
      have hw := BC.Value.WellFormedRec.ifThenElse_iff.mp hw
      have h₀ := ih₀ hw.2.1
      have h₁ := ih₁ hw.2.2
      have h₁₀ : BC.Compat D (τ₁.mapOptLifetimes g) τ₀ := hw.1.symm.trans h₀
      have h₁₀' : BC.Compat D τ₁ τ₀ := h₁.symm.trans h₁₀
      exact (BC.Compat.ifThenElse rfl h₀ h₁₀).trans
        (BC.Compat.ifThenElse rfl (.refl rfl) h₁₀').symm
  | tuple ts ih =>
      simp only [BC.Value.mapOptLifetimes] at hw ⊢
      rw [BC.Value.WellFormedRec.tuple_iff] at hw
      refine .tuple rfl rfl (by simp) ?_
      intro i hi
      have hi' : i < ts.length := by simpa using hi
      simpa only [List.getElem_map] using
        ih _ (List.getElem_mem hi') (hw _ (List.mem_map_of_mem (List.getElem_mem hi')))
  | mutBorrow α p c ihp ihc =>
      simp only [BC.Value.mapOptLifetimes] at hw ⊢
      obtain ⟨-, hp, hc⟩ := BC.Value.WellFormedRec.mutBorrow_iff.mp hw
      exact .mutBorrow rfl rfl (ihp hp) (ihc hc)
  | resBorrow α p β f ihp ihf =>
      simp only [BC.Value.mapOptLifetimes] at hw ⊢
      obtain ⟨-, hp, hf⟩ := BC.Value.WellFormedRec.resBorrow_iff.mp hw
      exact (BC.Compat.resBorrow rfl (.mutBorrow rfl rfl (ihf hf) (ihp hp))).trans
        (BC.Compat.resBorrow rfl (.refl rfl)).symm
  | resLoan α p c β f ihp ihc ihf =>
      simp only [BC.Value.mapOptLifetimes] at hw ⊢
      obtain ⟨hpc, hpf, hp, hc, hf⟩ := BC.Value.WellFormedRec.resLoan_iff.mp hw
      have hpc' := (ihp hp).symm.trans (hpc.trans (ihc hc))
      have hcf := hpc.symm.trans hpf
      have hcf' := (ihc hc).symm.trans (hcf.trans (ihf hf))
      exact (BC.Compat.resLoan rfl hpc hcf (ihc hc)).trans
        (BC.Compat.resLoan rfl hpc' hcf' (.refl rfl)).symm
  | shrBorrow α τ ih =>
      simp only [BC.Value.mapOptLifetimes] at hw ⊢
      rw [BC.Value.WellFormedRec.shrBorrow_iff] at hw
      exact .shrBorrow rfl rfl (ih hw)
  | mutLoan α τ ih =>
      simp only [BC.Value.mapOptLifetimes] at hw ⊢
      rw [BC.Value.WellFormedRec.mutLoan_iff] at hw
      exact (BC.Compat.mutLoan rfl (ih hw)).trans (BC.Compat.mutLoan rfl (.refl rfl)).symm
  | shrLoan α τ ih =>
      simp only [BC.Value.mapOptLifetimes] at hw ⊢
      rw [BC.Value.WellFormedRec.shrLoan_iff] at hw
      exact (BC.Compat.shrLoan rfl (ih hw)).trans (BC.Compat.shrLoan rfl (.refl rfl)).symm
  | box τ ih =>
      simp only [BC.Value.mapOptLifetimes] at hw ⊢
      rw [BC.Value.WellFormedRec.box_iff] at hw
      exact .box rfl rfl (ih hw)
  | bot τ ih =>
      simp only [BC.Value.mapOptLifetimes] at hw ⊢
      rw [BC.Value.WellFormedRec.bot_iff] at hw
      exact (BC.Compat.bot rfl (ih hw)).trans (BC.Compat.bot rfl (.refl rfl)).symm
  | adt T αs ts ih =>
      simp only [BC.Value.mapOptLifetimes] at hw ⊢
      have hargs := (BC.Value.WellFormedRec.adt_iff.mp hw).2
      refine .adt rfl rfl (by simp) (by simp) ?_
      intro i hi
      have hi' : i < ts.length := by simpa using hi
      simpa only [List.getElem_map] using
        ih _ (List.getElem_mem hi') (hargs _ (List.mem_map_of_mem (List.getElem_mem hi')))
  | cons T n ts vs iht ihv =>
      simp only [BC.Value.mapOptLifetimes] at hw ⊢
      obtain ⟨hargs, -, hvalues⟩ := BC.Value.WellFormedRec.cons_iff.mp hw
      have hheader : List.Forall₂ (BC.Compat D) (ts.map (BC.Value.mapOptLifetimes g)) ts := by
        apply List.forall₂_of_length_eq_of_get (by simp)
        intro i hi hi'
        simpa only [List.get_eq_getElem, List.getElem_map] using
          iht _ (List.getElem_mem hi') (hargs _ (List.mem_map_of_mem (List.getElem_mem hi')))
      have hv : List.Forall₂ (BC.Compat D) (vs.map (BC.Value.mapOptLifetimes g)) vs := by
        apply List.forall₂_of_length_eq_of_get (by simp)
        intro i hi hi'
        simpa only [List.get_eq_getElem, List.getElem_map] using
          ihv _ (List.getElem_mem hi') (hvalues _ (List.mem_map_of_mem (List.getElem_mem hi')))
      have hw' := cons_wf_transport hD hw hheader hv
      have hshape : (BC.Value.cons T n
            (ts.map (BC.Value.mapOptLifetimes g)) (vs.map (BC.Value.mapOptLifetimes g))).shape =
          (BC.Value.cons T n ts vs).shape := by
        simp only [BC.Value.shape]
        congr 1
        apply List.ext_getElem
        · simp
        · intro i hi hi'
          have hi₁ : i < ts.length := by simpa using hi'
          have hget := (hheader.get (by simpa using hi₁) hi₁).toShape
          simp only [List.get_eq_getElem, List.getElem_map] at hget
          simpa only [List.getElem_map, List.map_map, Function.comp_apply] using hget
      exact BC.Compat.ofShapeRec hw hw' hshape

/-- Types equal up to lifetimes are compatible, reading the well-formedness of
    one side. -/
theorem compat_of_eraseLifetimes {D : BC.DeclCtx} {δ : BC.TyVarCtx}
    (hD : D.WellFormed) {τ τ' : BC.Value} (hw : τ.WellFormedRec D δ)
    (he : τ'.eraseLifetimes = τ.eraseLifetimes) :
    τ'.WellFormedRec D δ ∧ BC.Compat D τ' τ := by
  have hc : BC.Compat D τ τ.eraseLifetimes := bc_mapOpt_compat hD _ hw
  have hwe : τ'.eraseLifetimes.WellFormedRec D δ := by
    rw [he]
    exact (BC.Compat.wellFormedRec_iff hD hc).mp hw
  have hc' : BC.Compat D τ'.eraseLifetimes τ' := bc_mapOpt_compat_rev hD _ hwe
  refine ⟨(BC.Compat.wellFormedRec_iff hD hc').mp hwe, ?_⟩
  rw [he] at hc'
  exact hc'.symm.trans hc.symm

private theorem map_eq_forall₂ {α β γ : Type} {f : α → γ} {g : β → γ}
    {xs : List α} {ys : List β} (h : xs.map f = ys.map g) :
    List.Forall₂ (fun x y => f x = g y) xs ys := by
  induction xs generalizing ys with
  | nil =>
      cases ys with
      | nil => exact .nil
      | cons y ys => cases h
  | cons x xs ih =>
      cases ys with
      | nil => cases h
      | cons y ys =>
          have he := List.cons.inj h
          exact .cons he.1 (ih he.2)

/-- The layout of a converted function pointer is compatible with the
    instantiated visible type: the LLBC layout is the declared signature
    instantiated at erased lifetimes and the converted type arguments, which
    are the layout-substituted ones up to lifetimes; the instantiated
    signature (at any lifetime arguments) is compatible with the visible type. -/
private theorem fnPtr_layout_toLLBC_core {D : BC.DeclCtx} {Δ : TyVarCtx}
    {Γ : BC.LftCtx} {f : String} {f_d : BC.FunDecl} {n : Nat}
    {κs : List (Option BC.LftVar)} {τs τs' : List BC.Value} {τ_fn : BC.Value}
    (hD : D.WellFormed) (hΔ : TyVarCtx.WellFormed D Δ Γ) (hf : D.HasFunDecl f f_d)
    (hlτ : τs.length = f_d.typeVars.length) (hwfs : ∀ τ ∈ τs, τ.WellFormed D Δ.toBC)
    (hsc : BC.Compat D (f_d.sig n κs τs).type τ_fn)
    (hτs : τs'.map BC.Value.eraseLifetimes =
      τs.map (fun τ => (τ.subst Δ.layoutSubst).eraseLifetimes)) :
    ∃ τ_l, LLBC.Value.HasLayout D (.fnPtr f τs') τ_l ∧
      BC.Compat D τ_l (τ_fn.subst Δ.layoutSubst) := by
  have hσ : ∀ a ∈ Δ.toBC.names,
      (Δ.layoutSubst.applyTy a).WellFormed D BC.TyVarCtx.empty := by
    intro a ha
    obtain ⟨μ, hm⟩ := ha
    simpa only [BC.Subst.applyTy, TyVarCtx.layoutSubst, hm, Option.getD_some] using hΔ.typesWf hm
  have hwL : ∀ τ ∈ τs, (τ.subst Δ.layoutSubst).WellFormed D BC.TyVarCtx.empty :=
    fun τ hτ => Call.value_subst_wellFormed hD Δ.layoutSubst hσ (hwfs τ hτ)
  have hrel := map_eq_forall₂ hτs
  have hlen : τs'.length = τs.length := hrel.length_eq
  have hpoint : ∀ i (hi : i < τs'.length) (hi' : i < τs.length),
      τs'[i].WellFormedRec D BC.TyVarCtx.empty ∧
        BC.Compat D τs'[i] (τs[i].subst Δ.layoutSubst) :=
    fun i hi hi' =>
      compat_of_eraseLifetimes hD (hwL _ (List.getElem_mem hi')).toRec (hrel.get hi hi')
  have hwτs' : ∀ τ ∈ τs', τ.WellFormedRec D BC.TyVarCtx.empty := by
    intro τ hτ
    obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hτ
    exact (hpoint i hi (hlen ▸ hi)).1
  have hshapes : τs'.map BC.Value.shape =
      (τs.map (BC.Value.subst Δ.layoutSubst)).map BC.Value.shape := by
    apply List.ext_getElem
    · simpa using hlen
    · intro i hi hi'
      have hi₁ : i < τs'.length := by simpa using hi
      have hi₂ : i < τs.length := by simpa using hi'
      simpa only [List.getElem_map] using (hpoint i hi₁ hi₂).2.toShape
  have hshift : (τs.map (BC.Value.subst Δ.layoutSubst.shift)).map BC.Value.shape =
      τs'.map BC.Value.shape := by
    rw [hshapes]
    refine map_shape_congr (fun τ _ => shape_subst_congr τ _ _ (fun a => ?_))
    simp only [BC.Subst.shift, BC.Value.shape_shiftLft]
  obtain ⟨-, -, -, -, hsig, -⟩ := hD.2 f f_d hf
  have hbound : f_d.binders.boundTypeVars = f_d.typeVars.toFinset := by
    ext a
    simp [BC.FunDecl.binders, BC.TypeDecl.boundTypeVars]
  have hlenB : f_d.binders.typeVars.length ≤ τs.length := by
    simp [BC.FunDecl.binders, hlτ]
  have hone : ∀ τ ∈ f_d.inputs.map Prod.snd ++ [f_d.output], ∀ αs : List (Option BC.LftVar),
      ((τ.substDecl f_d.binders κs τs).subst Δ.layoutSubst.shift).shape =
        (τ.substDecl f_d.binders αs τs').shape := by
    intro τ hτ αs
    have hscope : τ.typeVars ⊆ f_d.binders.boundTypeVars := by
      rw [hbound]
      exact (hsig τ hτ).2
    rw [Call.substDecl_subst hlenB hscope]
    exact BC.Value.shape_substDecl hshift τ
  have hsigRec := BC.FunDecl.sig_wellFormedRec hD hf n κs hlτ (fun τ hτ => (hwfs τ hτ).toRec)
  have hc := Call.compat_subst (σ := Δ.layoutSubst) hD hsigRec.arityOk hsc
  have hlay : LLBC.Value.HasLayout D (.fnPtr f τs')
      (f_d.sig 0 (List.replicate f_d.lifetimes.length LLBC.erasedLifetime) τs').type := by
    unfold BC.DeclCtx.HasFunDecl at hf
    simp [LLBC.Value.HasLayout, LLBC.Value.layout, hf]
  refine ⟨_, hlay, BC.Compat.trans ?_ hc⟩
  refine BC.Compat.ofShapeRec
    (BC.FunDecl.sig_wellFormedRec hD hf 0 _ (hlen.trans hlτ) hwτs')
    (Call.value_subst_wellFormedRec hD Δ.layoutSubst (fun a ha => (hσ a ha).toRec) hsigRec) ?_
  simp only [BC.FunDecl.sig, BC.Value.subst, BC.Value.shape, List.map_map, Function.comp_def]
  congr 1
  · apply List.map_congr_left
    intro p hp
    exact (hone p.2 (List.mem_append_left _ (List.mem_map_of_mem hp)) _).symm
  · exact (hone f_d.output (List.mem_append_right _ (List.mem_singleton_self _)) _).symm

/-- The layout of a converted function pointer is compatible with the
    instantiated visible type (well-formed values). -/
theorem fnPtr_layout_toLLBC_wf {D : BC.DeclCtx} {Δ : TyVarCtx}
    {Γ : BC.LftCtx} {Α : BC.LftSet} {allowDead : Bool} {f : String}
    {τs τs' : List BC.Value} {τ_fn τ_fn_0 : BC.Value}
    (hD : D.WellFormed) (hΔ : TyVarCtx.WellFormed D Δ Γ)
    (hw : (Value.fnPtr f τs τ_fn τ_fn_0).WellFormed D Δ Γ Α allowDead)
    (hτs : τs'.map BC.Value.eraseLifetimes =
      τs.map (fun τ => (τ.subst Δ.layoutSubst).eraseLifetimes)) :
    ∃ τ_l, LLBC.Value.HasLayout D (.fnPtr f τs') τ_l ∧
      BC.Compat D τ_l (τ_fn.subst Δ.layoutSubst) := by
  obtain ⟨hpin, hw₀, -⟩ := hw.fnPtr_pin
  obtain ⟨f_d, hf, hlτ, ⟨n, -, -, -, -, κs, -, hsub, -⟩, -, hwfs, -⟩ := hw
  exact fnPtr_layout_toLLBC_core hD hΔ hf hlτ hwfs
    ((hsub.toCompatRec hD (BC.FunDecl.sig_wellFormedRec hD hf n κs hlτ
      (fun τ hτ => (hwfs τ hτ).toRec))).trans (hpin.toCompatRec hD hw₀)) hτs

mutual

/-- Every related target has a layout compatible with the source's instantiated BC view. -/
theorem Value.WellFormed.layout_toLLBC {D : BC.DeclCtx} {Δ : TyVarCtx}
    {Γ : BC.LftCtx} {Α : BC.LftSet} {allowDead : Bool} {v : Value} {w : LLBC.Value}
    (hD : D.WellFormed) (hΔ : TyVarCtx.WellFormed D Δ Γ)
    (hw : v.WellFormed D Δ Γ Α allowDead) (he : ToLLBC D Δ v w) :
    ∃ τ_l, LLBC.Value.HasLayout D w τ_l ∧
      BC.Compat D τ_l (v.toBC.subst Δ.layoutSubst) := by
  cases v with
  | ifThenElse s b child τ_i_0 other =>
      obtain ⟨τ_l, hl, hc⟩ :=
        Value.WellFormed.layout_toLLBC hD hΔ hw.1 (ToLLBC.cases_iff.mp he)
      have ho := compatType_layout_compat hD hw.1 hw.2.2.1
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
  | fnPtr f τs τ_fn τ_fn_0 =>
      rw [ToLLBC.cases_iff] at he
      obtain ⟨τs', hτs, rfl⟩ := he
      simpa only [Value.toBC] using fnPtr_layout_toLLBC_wf hD hΔ hw hτs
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
  | deadMutBorrow α τ_p_0 τ_p τ_c_0 τ_c =>
      rw [ToLLBC.cases_iff] at he
      obtain ⟨τ_l, rfl, hAnn⟩ := he
      refine ⟨τ_l, ?_, ?_⟩
      · simp [LLBC.Value.HasLayout, LLBC.Value.layout]
      · simpa only [Value.toBC] using hAnn.symm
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
  | cyclicMutBorrow ℓ Α_c β τ_p_0 τ_p τ_c_0 τ_c v =>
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
      have hseq := (subtypeSequence.baseToLatest hs).toCompatRec hD hf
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
      obtain ⟨hpc, hpf, hp, hc, hf⟩ := BC.Value.WellFormedRec.resLoan_iff.mp hmeta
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
  | deadShrBorrow α τ₀ τ =>
      rw [ToLLBC.cases_iff] at he
      obtain ⟨τ_l, rfl, hAnn⟩ := he
      refine ⟨τ_l, ?_, ?_⟩
      · simp [LLBC.Value.HasLayout, LLBC.Value.layout]
      · simpa only [Value.toBC] using hAnn.symm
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
      have hfoldWF : BC.Value.WellFormedRec D Δ.toBC
          (.adt T (List.replicate T_d.lifetimes.length none) τs) :=
        BC.Value.WellFormedRec.adt_iff.mpr
          ⟨⟨T_d, hd, by simp, hτ.symm⟩, hwargs⟩
      have hfold : BC.Compat D (Value.adt T n cons αs τs vs).toBC
          (.adt T (List.replicate T_d.lifetimes.length none) τs) := by
        apply BC.Compat.ofShapeRec hwBC hfoldWF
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
    (hτ : τ.WellFormedRec D Δ.toBC)
    (ht : ∀ t ∈ ts, t.WellFormedRec D Δ.toBC ∧ BC.Compat D τ t) :
    BC.Compat D (τ.subst Δ.layoutSubst) ((latestFuture τ ts).subst Δ.layoutSubst) :=
  Call.compat_subst hD hτ.arityOk (weak_latestFuture hτ ht).2

/-- The weak well-formedness counterpart of `fnPtr_layout_toLLBC_wf`: the weak
    invariant records the arity and `Compat(sig(α⃗?, τ⃗), τ_fn)`. -/
theorem fnPtr_layout_toLLBC_weak {D : BC.DeclCtx} {Δ : TyVarCtx}
    {Γ : BC.LftCtx} {f : String}
    {τs τs' : List BC.Value} {τ_fn τ_fn_0 : BC.Value}
    (hD : D.WellFormed) (hΔ : TyVarCtx.WellFormed D Δ Γ)
    (hw : (Value.fnPtr f τs τ_fn τ_fn_0).WeakWellFormed D Δ)
    (hτs : τs'.map BC.Value.eraseLifetimes =
      τs.map (fun τ => (τ.subst Δ.layoutSubst).eraseLifetimes)) :
    ∃ τ_l, LLBC.Value.HasLayout D (.fnPtr f τs') τ_l ∧
      BC.Compat D τ_l (τ_fn.subst Δ.layoutSubst) := by
  obtain ⟨hwfs, -, f_d, hf, ⟨_, _, hc⟩, hlτ, -⟩ := hw
  exact fnPtr_layout_toLLBC_core hD hΔ hf hlτ hwfs hc hτs

mutual

theorem Value.WeakWellFormed.layout_toLLBC {D : BC.DeclCtx} {Δ : TyVarCtx}
    {Γ : BC.LftCtx} {v : Value} {w : LLBC.Value}
    (hD : D.WellFormed) (hΔ : TyVarCtx.WellFormed D Δ Γ)
    (hw : v.WeakWellFormed D Δ) (he : ToLLBC D Δ v w) :
    ∃ τ_l, LLBC.Value.HasLayout D w τ_l ∧
      BC.Compat D τ_l (v.toBC.subst Δ.layoutSubst) := by
  cases v with
  | ifThenElse s b child τ_i_0 other =>
      obtain ⟨τ_l, hl, hc⟩ :=
        Value.WeakWellFormed.layout_toLLBC hD hΔ hw.1 (ToLLBC.cases_iff.mp he)
      have ho := weak_compat_layout hD hw.1 hw.2.2.1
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
  | fnPtr f τs τ_fn τ_fn_0 =>
      rw [ToLLBC.cases_iff] at he
      obtain ⟨τs', hτs, rfl⟩ := he
      simpa only [Value.toBC] using fnPtr_layout_toLLBC_weak hD hΔ hw hτs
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
  | deadMutBorrow α τ_p_0 tp τ_c_0 tc =>
      rw [ToLLBC.cases_iff] at he
      obtain ⟨τ_l, rfl, hAnn⟩ := he
      refine ⟨τ_l, ?_, ?_⟩
      · simp [LLBC.Value.HasLayout, LLBC.Value.layout]
      · simpa only [Value.toBC] using hAnn.symm
  | cyclicMutBorrow ℓ Α_c α τ_p_0 tp τ_c_0 tc v =>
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
      obtain ⟨hpc, hpf, hp, hc, hf⟩ := BC.Value.WellFormedRec.resLoan_iff.mp hmeta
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
  | deadShrBorrow α τ₀ τ =>
      rw [ToLLBC.cases_iff] at he
      obtain ⟨τ_l, rfl, hAnn⟩ := he
      refine ⟨τ_l, ?_, ?_⟩
      · simp [LLBC.Value.HasLayout, LLBC.Value.layout]
      · simpa only [Value.toBC] using hAnn.symm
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
      have hheader : BC.Value.WellFormedRec D Δ.toBC
          (.adt T (List.replicate Td.lifetimes.length none) ts) :=
        BC.Value.WellFormedRec.adt_iff.mpr
          ⟨⟨Td, hd, by simp, ht.symm⟩, hwargs⟩
      have hfold : BC.Compat D (Value.adt T tag cons αs ts vs).toBC
          (.adt T (List.replicate Td.lifetimes.length none) ts) := by
        apply BC.Compat.ofShapeRec hwBC hheader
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
