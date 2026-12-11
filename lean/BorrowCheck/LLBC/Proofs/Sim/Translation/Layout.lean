module

public import BorrowCheck.LLBC.Proofs.Sim.Invariant
public import BorrowCheck.LLBC.Proofs.Sim.Translation.Erasure
public import BorrowCheck.LLBCA.Proofs.Sim.Call.Instantiation.TotalSubstitution

@[expose] public section

namespace BorrowCheck.LLBCA

/-- The layout substitution is the renaming substitution with the identity
    lifetime renaming. -/
theorem layoutSubst_eq_ren (Δ : TyVarCtx) :
    Δ.layoutSubst = ((⟨id, Δ.layoutSubst.tyVars⟩ : BC.RenSubst) : BC.Subst) := rfl

/-- Declaration field instantiation commutes with the layout substitution. -/
theorem fieldTypes_operand_subst {D : BC.DeclCtx} {Δ : TyVarCtx} {T : String}
    {T_d : BC.TypeDecl} {n : Nat} {τs : List BC.Ty}
    (hD : D.WellFormed) (hd : D.HasTypeDecl T T_d)
    (hlen : T_d.typeVars.length ≤ τs.length) :
    (T_d.fieldTypes n T_d.emptyLftArgs τs).map (BC.Ty.subst Δ.layoutSubst) =
      T_d.fieldTypes n T_d.emptyLftArgs (τs.map (BC.Ty.subst Δ.layoutSubst)) := by
  rw [layoutSubst_eq_ren, Call.fieldTypes_subst hD hd hlen]
  simp [BC.TypeDecl.emptyLftArgs]

private theorem lftVar_subst_of_lft_some {σ : BC.Subst} (hσ : σ.lftVars = some)
    (α : Option BC.LftVar) : BC.LftVar.subst σ α = α := by
  cases α with
  | none => rfl
  | some a =>
      cases a with
      | free a => simp [BC.LftVar.subst, hσ, BC.LftVar.ofOpt]
      | bound b => rfl

/-- The layout substitution leaves lifetimes unchanged. -/
theorem layout_rename (Δ : TyVarCtx) (α : Option BC.LftVar) :
    BC.LftVar.subst Δ.layoutSubst α = α :=
  lftVar_subst_of_lft_some rfl α

/-- The layout substitution leaves lifetimes unchanged (unapplied form). -/
theorem layout_lftVar_subst (Δ : TyVarCtx) : BC.LftVar.subst Δ.layoutSubst = id :=
  funext (layout_rename Δ)

/-- Pointwise closedness of a list of types. -/
theorem values_closedIn_of_forall {A : List Nat} :
    ∀ {τs : List BC.Ty}, (∀ τ ∈ τs, τ.ClosedIn A) → BC.Tys.ClosedIn A τs
  | [], _ => trivial
  | τ :: τs, h => ⟨h τ (by simp), values_closedIn_of_forall fun t ht => h t (by simp [ht])⟩

private theorem map_subst_eq_self {σ : BC.Subst} {τs : List BC.Ty}
    (h : ∀ τ ∈ τs, τ.subst σ = τ) :
    τs.map (BC.Ty.subst σ) = τs := by
  calc
    _ = τs.map id := List.map_congr_left h
    _ = τs := List.map_id τs

private theorem subst_noVar_of_lft_id (τ : BC.Ty) :
    ∀ σ : BC.Subst, σ.lftVars = some → τ.hasNoVariable → τ.subst σ = τ := by
  induction τ using BC.Ty.induct with
  | symbolic s l => intro σ _ h; simp only [BC.Ty.subst]
  | ifThenElse s left right ihl ihr =>
      intro σ hσ h
      simp only [BC.Ty.hasNoVariable] at h
      simp only [BC.Ty.subst, ihl σ hσ h.1, ihr σ hσ h.2]
  | lit l => intro σ _ h; simp [BC.Ty.subst]
  | var a => intro σ _ h; simp [BC.Ty.hasNoVariable] at h
  | fnPtr n C τs τ ihs ih =>
      intro σ hσ h
      simp only [BC.Ty.hasNoVariable] at h
      have hσ' : σ.shift.lftVars = some := hσ
      have hm := map_subst_eq_self (fun τ' ht => ihs τ' ht σ.shift hσ' (h.1 τ' ht))
      have hC : C.map (fun c => (⟨BC.LftVar.subst σ c.shorter,
          BC.LftVar.subst σ c.longer⟩ : BC.LftVarConstraint)) = C := by
        calc
          _ = C.map id := List.map_congr_left (fun c _ => by
                simp only [lftVar_subst_of_lft_some hσ, id])
          _ = C := List.map_id C
      simp only [BC.Ty.subst, hm, ih σ.shift hσ' h.2, hC]
  | tuple τs ih =>
      intro σ hσ h
      simp only [BC.Ty.hasNoVariable] at h
      have hm := map_subst_eq_self (fun τ ht => ih τ ht σ hσ (h τ ht))
      simpa only [BC.Ty.subst] using congrArg BC.Ty.tuple hm
  | mutBorrow α p c ihp ihc =>
      intro σ hσ h
      simp only [BC.Ty.hasNoVariable] at h
      simp only [BC.Ty.subst, ihp σ hσ h.1, ihc σ hσ h.2, lftVar_subst_of_lft_some hσ]
  | resBorrow α p β f ihp ihf =>
      intro σ hσ h
      simp only [BC.Ty.hasNoVariable] at h
      simp only [BC.Ty.subst, ihp σ hσ h.1, ihf σ hσ h.2, lftVar_subst_of_lft_some hσ]
  | resLoan α p c β f ihp ihc ihf =>
      intro σ hσ h
      simp only [BC.Ty.hasNoVariable] at h
      simp only [BC.Ty.subst, ihp σ hσ h.1, ihc σ hσ h.2.1, ihf σ hσ h.2.2,
        lftVar_subst_of_lft_some hσ]
  | shrBorrow α τ ih =>
      intro σ hσ h
      simp only [BC.Ty.hasNoVariable] at h
      simp only [BC.Ty.subst, ih σ hσ h, lftVar_subst_of_lft_some hσ]
  | mutLoan α τ ih =>
      intro σ hσ h
      simp only [BC.Ty.hasNoVariable] at h
      simp only [BC.Ty.subst, ih σ hσ h, lftVar_subst_of_lft_some hσ]
  | shrLoan α τ ih =>
      intro σ hσ h
      simp only [BC.Ty.hasNoVariable] at h
      simp only [BC.Ty.subst, ih σ hσ h, lftVar_subst_of_lft_some hσ]
  | box τ ih =>
      intro σ hσ h
      simp only [BC.Ty.hasNoVariable] at h
      simpa only [BC.Ty.subst] using congrArg BC.Ty.box (ih σ hσ h)
  | adt T αs τs ih =>
      intro σ hσ h
      simp only [BC.Ty.hasNoVariable] at h
      have hm := map_subst_eq_self (fun τ ht => ih τ ht σ hσ (h τ ht))
      have hf : BC.LftVar.subst σ = id := funext (lftVar_subst_of_lft_some hσ)
      simp only [BC.Ty.subst, hm, hf, List.map_id]
  | cons T n τs vs iht ihv =>
      intro σ hσ h
      simp only [BC.Ty.hasNoVariable] at h
      have ht := map_subst_eq_self (fun τ hm => iht τ hm σ hσ (h.1 τ hm))
      have hv := map_subst_eq_self (fun τ hm => ihv τ hm σ hσ (h.2 τ hm))
      simp only [BC.Ty.subst, ht, hv]
  | bot τ ih =>
      intro σ hσ h
      simp only [BC.Ty.hasNoVariable] at h
      simpa only [BC.Ty.subst] using congrArg BC.Ty.bot (ih σ hσ h)
  | variants T τs V iht ihV =>
      intro σ hσ h
      simp only [BC.Ty.hasNoVariable] at h
      rw [BC.Ty.subst_variants, map_subst_eq_self (fun τ hm => iht τ hm σ hσ (h.1 τ hm)),
        BC.Variants.map_optMap_id (fun υs hυs =>
          map_subst_eq_self (fun υ hυ => ihV υs hυs υ hυ σ hσ (h.2 υs hυs υ hυ)))]

private theorem subst_layout_noVar (Δ : TyVarCtx) (τ : BC.Ty) :
    τ.hasNoVariable → τ.subst Δ.layoutSubst = τ :=
  subst_noVar_of_lft_id τ Δ.layoutSubst rfl

private theorem tuple_compat {D : BC.DeclCtx} {τs υs : List BC.Ty}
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
      | false => exact .refl
      | true => exact (BC.Compat.literalValue rfl rfl).symm

theorem cons_wf_transport {D : BC.DeclCtx} {δ : BC.TyVarCtx}
    {T : String} {n : Nat}
    {ts ts' vs vs' : List BC.Ty} (hD : D.WellFormed)
    (hw : (BC.Ty.cons T n ts vs).Closed ∧ (BC.Ty.cons T n ts vs).WellFormedL D δ)
    (hh : List.Forall₂ (BC.Compat D) ts ts')
    (hv : List.Forall₂ (BC.Compat D) vs vs') :
    (BC.Ty.cons T n ts' vs').Closed ∧ (BC.Ty.cons T n ts' vs').WellFormedL D δ := by
  have hlist : ∀ {xs ys : List BC.Ty}, List.Forall₂ (BC.Compat D) xs ys →
      BC.Tys.ClosedIn [] xs → BC.Tys.ClosedIn [] ys := by
    intro xs ys h hx
    induction h with
    | nil => trivial
    | cons hxy _ ih => exact ⟨(BC.Compat.closed_iff hD hxy).mp hx.1, ih hx.2⟩
  exact ⟨⟨hlist hh hw.1.1, hlist hv hw.1.2⟩,
    BC.Ty.WellFormedL.cons_transport hD hw.2 hw.1 hh hv⟩

/-- A lifetime map preserves compatibility of a closed type. -/
theorem bc_mapOpt_compat {D : BC.DeclCtx} {δ : BC.TyVarCtx}
    (hD : D.WellFormed) (σ : Option Lifetime → Option Lifetime) {τ : BC.Ty}
    (hw : τ.WellFormedL D δ) (hc : τ.Closed) : BC.Compat D τ (τ.mapOptLifetimes σ) :=
  BC.Ty.compat_mapOptLifetimesRec hD σ hw hc (BC.Ty.LC_mapOptLifetimes σ τ hc)

/-- Mapping the lifetimes of a closed type is reversible up to compatibility, reading
    the well-formedness of the *mapped* type. -/
private theorem bc_mapOpt_compat_rev {D : BC.DeclCtx} {δ : BC.TyVarCtx}
    (hD : D.WellFormed) (g : Option Lifetime → Option Lifetime) {τ : BC.Ty}
    (hw : (τ.mapOptLifetimes g).WellFormedL D δ) (hc : (τ.mapOptLifetimes g).Closed) :
    BC.Compat D (τ.mapOptLifetimes g) τ := by
  have hτc := BC.Ty.LC_of_mapOptLifetimes g τ hc
  exact (bc_mapOpt_compat hD g ((BC.Ty.WellFormedL.mapOptLifetimes_iff hD τ g hτc).mp hw)
    hτc).symm

/-- Types equal up to lifetimes are compatible, reading the well-formedness of
    one side. -/
theorem compat_of_eraseLifetimes {D : BC.DeclCtx} {δ : BC.TyVarCtx}
    (hD : D.WellFormed) {τ τ' : BC.Ty} (hw : τ.WellFormedL D δ) (hcl : τ.Closed)
    (he : τ'.eraseLifetimes = τ.eraseLifetimes) :
    τ'.WellFormedL D δ ∧ BC.Compat D τ' τ := by
  have hc : BC.Compat D τ τ.eraseLifetimes := bc_mapOpt_compat hD _ hw hcl
  have hwe : τ'.eraseLifetimes.WellFormedL D δ := by
    rw [he]
    exact (BC.Compat.wellFormedL_iff hD hc).mp hw
  have hce : τ'.eraseLifetimes.Closed := by
    rw [he]
    exact BC.Ty.LC_mapOptLifetimes _ τ hcl
  have hc' : BC.Compat D τ'.eraseLifetimes τ' := bc_mapOpt_compat_rev hD _ hwe hce
  refine ⟨(BC.Compat.wellFormedL_iff hD hc').mp hwe, ?_⟩
  rw [he] at hc'
  exact hc'.symm.trans hc.symm


private theorem weak_compat_layout {D : BC.DeclCtx} {Δ : TyVarCtx}
    {v : Value} {τ : BC.Ty} (hD : D.WellFormed) (hw : v.WeakWellFormed D Δ)
    (ht : CompatType D v τ)
    (hΔc : Δ.TypesClosed := by types_closed) :
    BC.Compat D (v.toBC.subst Δ.layoutSubst) (τ.subst Δ.layoutSubst) := by
  exact Call.compat_layout hD hw.toBC.arityOk ht

private theorem weak_sequence_layout {D : BC.DeclCtx} {Δ : TyVarCtx}
    {τ : BC.Ty} {ts : List BC.Ty} (hD : D.WellFormed)
    (hτ : τ.WellFormedL D Δ.toBC)
    (ht : ∀ t ∈ ts, t.WellFormedL D Δ.toBC ∧ BC.Compat D τ t)
    (hΔc : Δ.TypesClosed := by types_closed) :
    BC.Compat D (τ.subst Δ.layoutSubst) ((latestFuture τ ts).subst Δ.layoutSubst) :=
  Call.compat_layout hD hτ.arityOk (weak_latestFuture hτ ht).2

/-- `TyVarCtx.WellFormed.layout_type` for layouts. -/
theorem TyVarCtx.WellFormed.layout_typeLayout {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : BC.LftCtx}
    (hD : D.WellFormed) (hΔ : TyVarCtx.WellFormed D Δ Γ)
    {τ : BC.Ty} (ht : τ.WellFormedLayout D Δ.toBC) :
    (τ.subst Δ.layoutSubst).WellFormedLayout D BC.TyVarCtx.empty := by
  refine Call.value_subst_wellFormedLayout hD ⟨id, Δ.layoutSubst.tyVars⟩ ?_ ht
  intro a ha
  obtain ⟨μ, hm⟩ := ha
  simpa only [BC.RenSubst.applyTy, TyVarCtx.layoutSubst, hm, Option.getD_some] using
    (hΔ.typesWf hm).toLayout

theorem TyVarCtx.WellFormed.layout_type {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : BC.LftCtx}
    (hD : D.WellFormed) (hΔ : TyVarCtx.WellFormed D Δ Γ)
    {τ : BC.Ty} (ht : τ.WellFormed D Δ.toBC) :
    (τ.subst Δ.layoutSubst).WellFormed D BC.TyVarCtx.empty := by
  refine Call.value_subst_wellFormed hD ⟨id, Δ.layoutSubst.tyVars⟩ ?_ ht
  intro a ha
  obtain ⟨μ, hm⟩ := ha
  simpa only [BC.RenSubst.applyTy, TyVarCtx.layoutSubst, hm, Option.getD_some] using hΔ.typesWf hm

/-- Substituting the type variables of a shape (proof-only). -/
private def shapeSubstTy (F : String → BC.Shape) : BC.Shape → BC.Shape
  | .lit l => .lit l
  | .var a => F a
  | .tuple ss => .tuple (ss.map (shapeSubstTy F))
  | .mutBorrow p c => .mutBorrow (shapeSubstTy F p) (shapeSubstTy F c)
  | .shrBorrow s => .shrBorrow (shapeSubstTy F s)
  | .box s => .box (shapeSubstTy F s)
  | .adt T ss => .adt T (ss.map (shapeSubstTy F))
  | .fnPtr ss s => .fnPtr (ss.map (shapeSubstTy F)) (shapeSubstTy F s)

/-- The shape of a substituted type is the substituted shape. -/
private theorem shape_subst (τ : BC.Ty) :
    ∀ σ : BC.Subst, (τ.subst σ).shape = shapeSubstTy (fun a => (σ.tyVars a).shape) τ.shape := by
  apply BC.Ty.rec
    (motive_1 := fun τ => ∀ σ : BC.Subst,
      (τ.subst σ).shape = shapeSubstTy (fun a => (σ.tyVars a).shape) τ.shape)
    (motive_2 := fun τs => ∀ σ : BC.Subst,
      (τs.map (BC.Ty.subst σ)).map BC.Ty.shape =
        (τs.map BC.Ty.shape).map (shapeSubstTy (fun a => (σ.tyVars a).shape)))
    (motive_3 := fun _ => True) (motive_4 := fun _ => True)
    (t := τ)
  case lit => intro l σ; simp only [BC.Ty.subst, BC.Ty.shape, shapeSubstTy]
  case symbolic => intro s l σ; simp only [BC.Ty.subst, BC.Ty.shape, shapeSubstTy]
  case var => intro a σ; simp only [BC.Ty.subst, BC.Ty.shape, shapeSubstTy]
  case tuple => intro τs ih σ; simp only [BC.Ty.subst, BC.Ty.shape, shapeSubstTy, ih]
  case mutBorrow =>
    intro α p c ihp ihc σ
    simp only [BC.Ty.subst, BC.Ty.shape, shapeSubstTy, ihp, ihc]
  case shrBorrow => intro α τ ih σ; simp only [BC.Ty.subst, BC.Ty.shape, shapeSubstTy, ih]
  case mutLoan => intro α τ ih σ; simp only [BC.Ty.subst, BC.Ty.shape, ih]
  case shrLoan => intro α τ ih σ; simp only [BC.Ty.subst, BC.Ty.shape, ih]
  case resBorrow =>
    intro α p β f ihp ihf σ
    simp only [BC.Ty.subst, BC.Ty.shape, shapeSubstTy, ihp, ihf]
  case resLoan => intro α p c β f _ ihc _ σ; simp only [BC.Ty.subst, BC.Ty.shape, ihc]
  case box => intro τ ih σ; simp only [BC.Ty.subst, BC.Ty.shape, shapeSubstTy, ih]
  case adt => intro T αs τs ih σ; simp only [BC.Ty.subst, BC.Ty.shape, shapeSubstTy, ih]
  case cons => intro T n τs υs ih _ σ; simp only [BC.Ty.subst, BC.Ty.shape, shapeSubstTy, ih]
  case bot => intro τ ih σ; simp only [BC.Ty.subst, BC.Ty.shape, ih]
  case ifThenElse => intro s τ₀ τ₁ ih₀ _ σ; simp only [BC.Ty.subst, BC.Ty.shape, ih₀]
  case fnPtr =>
    intro n C τs τ ihs ih σ
    have hF : (fun a => (σ.shift.tyVars a).shape) = (fun a => (σ.tyVars a).shape) := by
      funext a
      simp only [BC.Subst.shift, BC.Ty.shape_shiftLft]
    simp only [BC.Ty.subst, BC.Ty.shape, shapeSubstTy, ihs σ.shift, ih σ.shift, hF]
  case variants =>
    intro T τs V ih _ σ
    simp only [BC.Ty.subst_variants, BC.Ty.shape, shapeSubstTy, ih]
  case nil => intro σ; rfl
  case cons =>
    intro τ τs ih ihs σ
    simp only [List.map_cons, ih σ, ihs σ]
  case nil => trivial
  case cons => intros; trivial
  case none => trivial
  case some => intros; trivial

/-- The shape of a signature instantiated at substituted type arguments is the
    substituted shape of the signature. -/
private theorem sig_shape_subst {D : BC.DeclCtx} (hD : D.WellFormed) {f : String}
    {f_d : BC.FunDecl} (hf : D.HasFunDecl f f_d) (σ : BC.RenSubst) (βs : List Lifetime)
    (κs : List (Option Lifetime)) {τs : List BC.Ty}
    (hlτ : τs.length = f_d.typeVars.length) :
    (f_d.sig βs κs (τs.map (BC.Ty.subst σ))).shape =
      shapeSubstTy (fun a => (σ.ty a).shape) (f_d.sig βs κs τs).shape := by
  have hwf := hD.funDecl hf
  have hscope : ∀ τ ∈ f_d.inputs.map Prod.snd ++ [f_d.output],
      (τ.substDecl f_d.binders (κs.map BC.LftVar.ofOpt) (τs.map (BC.Ty.subst σ))).shape =
        shapeSubstTy (fun a => (σ.ty a).shape)
          (τ.substDecl f_d.binders (κs.map BC.LftVar.ofOpt) τs).shape := by
    intro τ hτ
    have hτwf : τ.WellFormed D f_d.tyVarCtx := BC.FunDecl.WellFormed.typesWf hwf τ (by
      simp only [List.mem_append, List.mem_map, List.mem_singleton] at hτ ⊢
      rcases hτ with ⟨p, hp, rfl⟩ | rfl
      · exact Or.inl ⟨p, Or.inl hp, rfl⟩
      · exact Or.inr rfl)
    have hsc : τ.allTypeVars ⊆ f_d.binders.boundTypeVars := by
      intro a ha
      have hn := Call.typeVars_mem_names hτwf.toL a ha
      rw [← BC.FunDecl.binders_boundTyVarCtx_names] at hn
      simpa [BC.TypeDecl.boundTyVarCtx] using hn
    rw [BC.Ty.shape_substDecl (αs' := (κs.map BC.LftVar.ofOpt).map
        (Option.map (BC.LftVar.rename σ.lft))) (τs' := τs.map (BC.Ty.subst σ)) rfl τ,
      ← Call.substDecl_subst (by simp [BC.FunDecl.binders, hlτ]) hsc, shape_subst]
    rfl
  simp only [BC.FunDecl.sig_eq, BC.Ty.shape, shapeSubstTy, List.map_map, Function.comp_def,
    BC.Ty.shape_closeBody]
  congr 1
  · exact List.map_congr_left (fun p hp =>
      hscope p.2 (List.mem_append_left _ (List.mem_map_of_mem hp)))
  · exact hscope f_d.output (List.mem_append_right _ (List.mem_singleton_self _))

/-- The layout of a converted weakly well-formed function pointer is compatible
    with its visible type: the weak invariant records the arity and
    `Compat(sig(α⃗?, τ⃗), τ_fn)`. -/
theorem fnPtr_layout_toLLBC_weak {D : BC.DeclCtx} {Δ : TyVarCtx}
    {Γ : BC.LftCtx} {f : String}
    {τs τs' : List BC.Ty} {τ_fn τ_fn_0 : BC.Ty}
    (hD : D.WellFormed) (hΔ : TyVarCtx.WellFormed D Δ Γ)
    (hw : (Value.fnPtr f τs τ_fn τ_fn_0).WeakWellFormed D Δ)
    (hτs : τs'.map BC.Ty.eraseLifetimes =
      τs.map (fun τ => (τ.subst Δ.layoutSubst).eraseLifetimes)) :
    ∃ τ_l, LLBC.Value.HasLayout D (.fnPtr f τs') τ_l ∧
      BC.Compat D τ_l (τ_fn.subst Δ.layoutSubst) := by
  simp only [Value.WeakWellFormed] at hw
  obtain ⟨hwτs, hwfn, f_d, hf, ⟨βs, κs, -, hsig⟩, hlτ, -, -⟩ := hw
  have hlen' : τs'.length = τs.length := by simpa using congrArg List.length hτs
  have hsrc : ∀ i (hi : i < τs.length),
      (τs[i].subst Δ.layoutSubst).WellFormed D BC.TyVarCtx.empty := fun i hi =>
    hΔ.layout_type hD (hwτs _ (List.getElem_mem hi))
  have htgt : ∀ i (hi : i < τs'.length), τs'[i].WellFormed D BC.TyVarCtx.empty ∧
      τs'[i].shape = ((τs[i]'(hlen' ▸ hi)).subst Δ.layoutSubst).shape := by
    intro i hi
    have hi₀ : i < τs.length := hlen' ▸ hi
    have he : τs'[i].eraseLifetimes = (τs[i].subst Δ.layoutSubst).eraseLifetimes := by
      have h := List.getElem_of_eq hτs (by simpa only [List.length_map] using hi)
      simpa only [List.getElem_map] using h
    have hw₀ := hsrc i hi₀
    obtain ⟨hwL, hc⟩ := compat_of_eraseLifetimes hD hw₀.toL hw₀.closed he
    have hcl : τs'[i].Closed := by
      apply BC.Ty.LC_of_mapOptLifetimes (fun _ => none)
      have h := BC.Ty.LC_mapOptLifetimes (fun _ => none) _ hw₀.closed
      simp only [BC.Ty.eraseLifetimes] at he
      rw [he]
      exact h
    exact ⟨hwL.toWF hcl, hc.toShape⟩
  have hwτs' : ∀ t ∈ τs', t.WellFormed D BC.TyVarCtx.empty := by
    intro t ht
    obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem ht
    exact (htgt i hi).1
  have hshape : τs'.map BC.Ty.shape = (τs.map (BC.Ty.subst Δ.layoutSubst)).map BC.Ty.shape := by
    apply List.ext_getElem (by simpa using hlen')
    intro i hi hi'
    simp only [List.getElem_map]
    exact (htgt i (by simpa using hi)).2
  have hlτ' : τs'.length = f_d.typeVars.length := hlen'.trans hlτ
  refine ⟨f_d.sig (LLBC.FunDecl.erasedArgs f_d) (LLBC.FunDecl.erasedLayoutArgs f_d) τs', ?_, ?_⟩
  · have hlookup : D.funs.find? (·.name = f) = some f_d := hf
    simp [LLBC.Value.HasLayout, LLBC.Value.layout, hlookup]
  · refine BC.FunDecl.sig_compat_of_shape hD hf _ _ hlτ' (fun τ hτ => (hwτs' τ hτ).toLayout)
      (hΔ.layout_type hD hwfn) ?_
    rw [f_d.sig_shape _ βs _ κs hshape, layoutSubst_eq_ren,
      sig_shape_subst hD hf ⟨id, Δ.layoutSubst.tyVars⟩ βs κs hlτ,
      BC.Compat.toShape hsig, shape_subst]
    rfl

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
          simp only [Value.toBC, Bool.false_eq_true, if_false, BC.Ty.subst]
          exact (BC.Compat.ifThenElse rfl (ho.symm.trans hc.symm) hc.symm).symm
      | true =>
          simp only [Value.toBC, if_true, BC.Ty.subst]
          exact (BC.Compat.ifThenElse rfl hc.symm (ho.symm.trans hc.symm)).symm
  | lit tag lv =>
      rw [ToLLBC.cases_iff] at he
      subst w
      refine ⟨lv.lit.toType, ?_, ?_⟩
      · simp [LLBC.Value.HasLayout, LLBC.Value.layout]
      · cases tag with
        | none => simpa only [Value.toBC, BC.Ty.subst] using literal_layout_compat (D := D) lv
        | some tag =>
            obtain ⟨s, visible⟩ := tag
            cases visible with
            | false =>
                simpa only [Value.toBC, BC.Ty.subst] using literal_layout_compat (D := D) lv
            | true =>
                simp only [Value.toBC, BC.Ty.subst]
                exact (literal_layout_compat lv).trans (BC.Compat.symbolic rfl (.refl)).symm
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
      have hvar : (BC.Ty.var name).subst Δ.layoutSubst = τ := by
        simp [BC.Ty.subst, TyVarCtx.layoutSubst, hlookup]
      exact ⟨τ_l, hl, by simpa only [Value.toBC, hvar, hfixed] using hc.trans hlink⟩
  | tuple vs =>
      rw [ToLLBC.cases_iff] at he
      obtain ⟨ws, rfl, he⟩ := he
      simp only [Value.WeakWellFormed] at hw
      obtain ⟨τs, hl, hc⟩ := Values.WeakWellFormed.layout_toLLBC hD hΔ hw he
      refine ⟨.tuple τs, ?_, ?_⟩
      · simp [LLBC.Value.HasLayout, LLBC.Value.layout, hl]
      · simpa [Value.toBC, BC.Ty.subst, List.map_map, Function.comp_def] using tuple_compat hc
  | mutLoan vis ℓ α₀ α τ ts | cyclicMutLoan vis ℓ Α_c α τ ts =>
      rw [ToLLBC.cases_iff] at he
      obtain ⟨τ_l, rfl, hAnn⟩ := he
      obtain ⟨hbase, htail⟩ := hw
      have hc := hAnn.symm.trans (weak_sequence_layout hD hbase.toL (fun _x _hx => ⟨(htail _x _hx).1.toL, (htail _x _hx).2⟩))
      refine ⟨τ_l, ?_, ?_⟩
      · simp [LLBC.Value.HasLayout, LLBC.Value.layout]
      · cases vis with
        | false => simpa only [Value.toBC] using hc
        | true =>
            simp only [Value.toBC, BC.Ty.subst, layout_rename]
            exact (BC.Compat.mutLoan (α := α) rfl hc.symm).symm
  | mutBorrow ℓ α₀ α τ_0 τ v =>
      rw [ToLLBC.cases_iff] at he
      obtain ⟨w_c, rfl, he⟩ := he
      obtain ⟨ht, hwv, hτ⟩ := hw
      obtain ⟨τ_l, hl, hc⟩ := Value.WeakWellFormed.layout_toLLBC hD hΔ hwv he
      have hp := weak_compat_layout hD hwv ht
      simp only [LLBC.Value.HasLayout] at hl
      refine ⟨.mutBorrow none τ_l τ_l, ?_, ?_⟩
      · simp [LLBC.Value.HasLayout, LLBC.Value.layout, hl, LLBC.erasedLifetime]
      · simp only [Value.toBC, BC.Ty.subst, layout_rename]
        exact .mutBorrow (α := none) rfl rfl (hc.trans hp) hc
  | pinnedMutBorrow ℓ α₀ β_c τ_p_0 tp tc v =>
      rw [ToLLBC.cases_iff] at he
      obtain ⟨w_c, rfl, he⟩ := he
      obtain ⟨hpc, ht, hwv, -, hwc, -, -⟩ := hw
      obtain ⟨τ_l, hl, hc⟩ := Value.WeakWellFormed.layout_toLLBC hD hΔ hwv he
      have hcl := weak_compat_layout hD hwv ht
      have hcp := Call.compat_layout (Δ := Δ) hD hwc.arityOk hpc.symm
      simp only [LLBC.Value.HasLayout] at hl
      refine ⟨.mutBorrow none τ_l τ_l, ?_, ?_⟩
      · simp [LLBC.Value.HasLayout, LLBC.Value.layout, hl, LLBC.erasedLifetime]
      · simp only [Value.toBC, BC.Ty.subst, layout_rename]
        exact .mutBorrow (α := none) rfl rfl ((hc.trans hcl).trans hcp)
          (hc.trans hcl)
  | deadMutBorrow α τ_p_0 tp τ_c_0 tc ov =>
      cases ov with
      | none =>
          rw [ToLLBC.cases_iff] at he
          obtain ⟨τ_l, rfl, hAnn⟩ := he
          refine ⟨τ_l, ?_, ?_⟩
          · simp [LLBC.Value.HasLayout, LLBC.Value.layout]
          · simpa only [Value.toBC] using hAnn.symm
      | some v =>
          rw [ToLLBC.cases_iff] at he
          obtain ⟨-, -, -, -, -, -, -, hct, hwv⟩ := hw
          obtain ⟨τ_l, hl, hc⟩ := Value.WeakWellFormed.layout_toLLBC hD hΔ hwv he
          refine ⟨τ_l, hl, ?_⟩
          simpa only [Value.toBC] using hc.trans (weak_compat_layout hD hwv hct)
  | cyclicMutBorrow ℓ Α_c α τ_p_0 tp τ_c_0 tc v =>
      rw [ToLLBC.cases_iff] at he
      obtain ⟨τ_l, w_c, rfl, hAnn, he⟩ := he
      refine ⟨τ_l, ?_, ?_⟩
      · simp [LLBC.Value.HasLayout, LLBC.Value.layout]
      · simpa only [Value.toBC] using hAnn.symm
  | resBorrow res_b ℓ α₀ α p ts β₀ β f₀ f =>
      obtain ⟨τ, rfl, hAnn⟩ := ToLLBC.cases_iff.mp he
      obtain ⟨hpf, hp, hf, hfpin, hwfpin, hs⟩ := hw
      have hc := weak_sequence_layout hD hp.toL (fun _x _hx => ⟨(hs _x _hx).1.toL, (hs _x _hx).2⟩)
      have hpf' := Call.compat_layout (Δ := Δ) hD hp.arityOk hpf
      refine ⟨.mutBorrow none τ τ, by simp [LLBC.Value.HasLayout, LLBC.Value.layout,
        LLBC.erasedLifetime], ?_⟩
      cases res_b with
      | false =>
          simp only [Value.toBC, BC.Ty.subst, layout_rename]
          exact (BC.Compat.mutBorrow (α := β) (β := none) rfl rfl
            (hpf'.symm.trans hAnn) (hc.symm.trans hAnn)).symm
      | true =>
          simp only [Value.toBC, BC.Ty.subst, layout_rename]
          exact (BC.Compat.resBorrow (α := some α) (β := β) rfl
            (BC.Compat.mutBorrow (α := β) (β := none) rfl rfl (hpf'.symm.trans hAnn) (hc.symm.trans hAnn))).symm
  | cyclicResBorrow ℓ Α_c β₀ β f₀ f p ts =>
      obtain ⟨τ, rfl, hAnn⟩ := ToLLBC.cases_iff.mp he
      obtain ⟨hfp, hf, hfpin, hwfpin, hp, hs⟩ := hw
      have hc := weak_sequence_layout hD hp.toL (fun _x _hx => ⟨(hs _x _hx).1.toL, (hs _x _hx).2⟩)
      have hfp' := Call.compat_layout (Δ := Δ) hD hf.arityOk hfp
      refine ⟨.mutBorrow none τ τ, by simp [LLBC.Value.HasLayout, LLBC.Value.layout,
        LLBC.erasedLifetime], ?_⟩
      simp only [Value.toBC, BC.Ty.subst, layout_rename]
      exact .mutBorrow (α := none) rfl rfl (hAnn.symm.trans hfp'.symm) (hAnn.symm.trans hc)
  | activatedResBorrow α p β f v =>
      have hsource := hw.toBC
      simp only [Value.toBC] at hsource ⊢
      obtain ⟨hmeta, hwv, ht⟩ := hw
      obtain ⟨τ, hl, hc⟩ :=
        Value.WeakWellFormed.layout_toLLBC hD hΔ hwv (ToLLBC.cases_iff.mp he)
      have hlink := weak_compat_layout hD hwv ht
      have hview : BC.Compat D (.resBorrow α p β f) (.mutBorrow β f p) :=
        .resBorrow rfl (.refl)
      exact ⟨τ, hl, (hc.trans hlink).trans
        (Call.compat_layout hD hsource.arityOk hview).symm⟩
  | resLoan res ℓ α₀ α p v vis β₀ β f ts =>
      have hsource := hw.toBC
      obtain ⟨τ, w_c, rfl, he', hAnn⟩ := ToLLBC.cases_iff.mp he
      obtain ⟨hwv, hcp, hpf, hp, hf, hs⟩ := hw
      have hseq := (weak_latestFuture hf.toL (fun _x _hx => ⟨(hs _x _hx).1.toL, (hs _x _hx).2⟩)).2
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
        hAnn.symm.trans (Call.compat_layout hD hsource.arityOk hview).symm⟩
  | activatedResLoan α p c β f v =>
      have hsource := hw.toBC
      simp only [Value.toBC] at hsource ⊢
      obtain ⟨hmeta, hwv, ht⟩ := hw
      obtain ⟨hpc, hpf, hp, hc, hf⟩ := BC.Ty.WellFormedL.resLoan_iff.mp hmeta.toL
      obtain ⟨τ, hl, hcompat⟩ :=
        Value.WeakWellFormed.layout_toLLBC hD hΔ hwv (ToLLBC.cases_iff.mp he)
      have hlink := weak_compat_layout hD hwv ht
      have hcf := hpc.symm.trans hpf
      have hview : BC.Compat D (.resLoan α p c β f) (.mutLoan β f) :=
        .resLoan rfl hpc hcf (.symm (.mutLoan rfl hcf.symm))
      exact ⟨τ, hl, (hcompat.trans hlink).trans
        (Call.compat_layout hD hsource.arityOk hview).symm⟩
  | cyclicResLoan vis ℓ Α_c β₀ β f ts v =>
      obtain ⟨τ, w_c, rfl, he', hAnn⟩ := ToLLBC.cases_iff.mp he
      obtain ⟨hwv, hf, hs⟩ := hw
      have hc := hAnn.symm.trans (weak_sequence_layout hD hf.toL (fun _x _hx => ⟨(hs _x _hx).1.toL, (hs _x _hx).2⟩))
      refine ⟨τ, by simp [LLBC.Value.HasLayout, LLBC.Value.layout], ?_⟩
      cases vis with
      | false => simpa only [Value.toBC] using hc
      | true =>
          simp only [Value.toBC, BC.Ty.subst, layout_rename]
          exact (BC.Compat.mutLoan (α := some β) rfl hc.symm).symm
  | virtualMutLoan α₀ α v τ ts =>
      rw [ToLLBC.cases_iff] at he
      obtain ⟨hwv, ht, hbase, htail⟩ := hw
      obtain ⟨τ_l, hl, hc⟩ := Value.WeakWellFormed.layout_toLLBC hD hΔ hwv he
      have hlink := weak_compat_layout hD hwv ht
      have hseq := weak_sequence_layout hD hbase.toL (fun _x _hx => ⟨(htail _x _hx).1.toL, (htail _x _hx).2⟩)
      refine ⟨τ_l, hl, ?_⟩
      simp only [Value.toBC, BC.Ty.subst, layout_rename]
      exact (BC.Compat.mutLoan (α := some α) rfl (hc.trans (hlink.trans hseq)).symm).symm
  | fakeMutLoan α v =>
      rw [ToLLBC.cases_iff] at he
      simp only [Value.WeakWellFormed] at hw
      obtain ⟨τ_l, hl, hc⟩ := Value.WeakWellFormed.layout_toLLBC hD hΔ hw he
      refine ⟨τ_l, hl, ?_⟩
      simp only [Value.toBC, BC.Ty.subst, layout_rename]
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
            simp only [Value.toBC, BC.Ty.subst, layout_rename]
            exact (BC.Compat.shrLoan rfl hc.symm).symm
  | shrBorrow ℓ α₀ τ₀ α τ =>
      rw [ToLLBC.cases_iff] at he
      obtain ⟨τ', rfl, hAnn⟩ := he
      refine ⟨.shrBorrow none τ', ?_, ?_⟩
      · simp [LLBC.Value.HasLayout, LLBC.Value.layout, LLBC.erasedLifetime]
      · simp only [Value.toBC, BC.Ty.subst, layout_rename]
        exact .shrBorrow (α := none) rfl rfl hAnn.symm
  | deadShrBorrow α τ₀ τ ov =>
      cases ov with
      | none =>
          rw [ToLLBC.cases_iff] at he
          obtain ⟨τ_l, rfl, hAnn⟩ := he
          refine ⟨τ_l, ?_, ?_⟩
          · simp [LLBC.Value.HasLayout, LLBC.Value.layout]
          · simpa only [Value.toBC] using hAnn.symm
      | some v =>
          rw [ToLLBC.cases_iff] at he
          obtain ⟨-, -, -, hct, hwv⟩ := hw
          obtain ⟨τ_l, hl, hc⟩ := Value.WeakWellFormed.layout_toLLBC hD hΔ hwv he
          refine ⟨τ_l, hl, ?_⟩
          simpa only [Value.toBC] using hc.trans (weak_compat_layout hD hwv hct)
  | box v =>
      rw [ToLLBC.cases_iff] at he
      obtain ⟨id_box, w_c, rfl, he⟩ := he
      simp only [Value.WeakWellFormed] at hw
      obtain ⟨τ_l, hl, hc⟩ := Value.WeakWellFormed.layout_toLLBC hD hΔ hw he
      simp only [LLBC.Value.HasLayout] at hl
      refine ⟨.box τ_l, ?_, ?_⟩
      · simp [LLBC.Value.HasLayout, LLBC.Value.layout, hl]
      · simp only [Value.toBC, BC.Ty.subst]
        exact .box rfl rfl hc
  | adt T tag cons αs ts vs ηs ζ φ =>
      rw [ToLLBC.cases_iff] at he
      obtain ⟨ts', ws, rfl, hAnn, he⟩ := he
      have hwBC := hw.toBC
      have hcl := hw.toBC_closed
      obtain ⟨⟨Td, hd, hshape, hα, ht, hn, hcons, hfields⟩, hvs, hwargs⟩ := hw
      have hheader : BC.Ty.WellFormedL D Δ.toBC
          (.adt T (List.replicate Td.lifetimes.length none) ts) :=
        BC.Ty.WellFormedL.adt_iff.mpr
          ⟨⟨Td, hd, by simp, ht.symm⟩, (fun _x _hx => (hwargs _x _hx).toL)⟩
      have hfoldCl : (BC.Ty.adt T (List.replicate Td.lifetimes.length none) ts).Closed :=
        ⟨fun α hα => by rw [List.eq_of_mem_replicate hα]; trivial,
          values_closedIn_of_forall fun τ hτ => (hwargs τ hτ).closed⟩
      have hfold : BC.Compat D (Value.adt T tag cons αs ts vs ηs ζ φ).toBC
          (.adt T (List.replicate Td.lifetimes.length none) ts) := by
        apply BC.Compat.ofShapeRec hwBC hheader hcl hfoldCl
        cases cons with
        | false =>
            cases αs with
            | none => simp [Value.toBC, BC.Ty.shape]
            | some hdr =>
                obtain ⟨lfts, θ₀⟩ := hdr
                simp [Value.toBC, BC.Ty.shape]
        | true => simp [Value.toBC, BC.Ty.shape]
      have hfold' := Call.compat_layout (Δ := Δ) hD hwBC.arityOk hfold
      have hhead : BC.Compat D (.adt T (List.replicate Td.lifetimes.length LLBC.erasedLifetime) ts')
          ((BC.Ty.adt T (List.replicate Td.lifetimes.length none) ts).subst Δ.layoutSubst) := by
        simp only [BC.Ty.subst, List.map_replicate, layout_rename]
        refine .adt (αs := List.replicate Td.lifetimes.length LLBC.erasedLifetime)
          (αs' := List.replicate Td.lifetimes.length none) (T := T) (τs := ts')
          (τs' := ts.map (BC.Ty.subst Δ.layoutSubst)) ?_ ?_ ?_ ?_ ?_
        · simp only [List.map_replicate, BC.LftVar.monadLift_eq_ofOpt]
        · simp only [List.map_replicate, BC.LftVar.ofOpt_none]
        · simp only [List.length_replicate]
        · simpa only [List.length_map] using hAnn.length_eq.symm
        · intro j hj
          have hj' : j < ts.length := by simpa only [hAnn.length_eq] using hj
          simpa only [List.get_eq_getElem, List.getElem_map] using (hAnn.get hj' hj).symm
      refine ⟨.adt T (List.replicate Td.lifetimes.length LLBC.erasedLifetime) ts',
        ?_, hhead.trans hfold'.symm⟩
      simp only [BC.DeclCtx.HasTypeDecl] at hd
      simp [LLBC.Value.HasLayout, LLBC.Value.layout, hd]
  | variants T tag ts vs V =>
      rw [ToLLBC.cases_iff] at he
      obtain ⟨ts', ws, rfl, hAnn, he⟩ := he
      have hwBC := hw.toBC
      have hcl := hw.toBC_closed
      obtain ⟨-, ⟨Td₀, -, -, hbc, -⟩, -⟩ := hw
      obtain ⟨-, ⟨Td, hd, ht, -⟩, -⟩ := BC.Ty.WellFormedL.variants_iff.mp hbc.toL
      have hwargs := (BC.Ty.WellFormed.variants_inv hbc).1
      have hheader : BC.Ty.WellFormedL D Δ.toBC
          (.adt T (List.replicate Td.lifetimes.length none) ts) :=
        BC.Ty.WellFormedL.adt_iff.mpr
          ⟨⟨Td, hd, by simp, ht⟩, (fun x hx => (hwargs x hx).toL)⟩
      have hfoldCl : (BC.Ty.adt T (List.replicate Td.lifetimes.length none) ts).Closed :=
        ⟨fun α hα => by rw [List.eq_of_mem_replicate hα]; trivial,
          values_closedIn_of_forall fun τ hτ => (hwargs τ hτ).closed⟩
      have hfold : BC.Compat D (Value.variants T tag ts vs V).toBC
          (.adt T (List.replicate Td.lifetimes.length none) ts) := by
        apply BC.Compat.ofShapeRec hwBC hheader hcl hfoldCl
        simp [Value.toBC, BC.Ty.shape]
      have hfold' := Call.compat_layout (Δ := Δ) hD hwBC.arityOk hfold
      have hhead : BC.Compat D (.adt T (List.replicate Td.lifetimes.length LLBC.erasedLifetime) ts')
          ((BC.Ty.adt T (List.replicate Td.lifetimes.length none) ts).subst Δ.layoutSubst) := by
        simp only [BC.Ty.subst, List.map_replicate, layout_rename]
        refine .adt (αs := List.replicate Td.lifetimes.length LLBC.erasedLifetime)
          (αs' := List.replicate Td.lifetimes.length none) (T := T) (τs := ts')
          (τs' := ts.map (BC.Ty.subst Δ.layoutSubst)) ?_ ?_ ?_ ?_ ?_
        · simp only [List.map_replicate, BC.LftVar.monadLift_eq_ofOpt]
        · simp only [List.map_replicate, BC.LftVar.ofOpt_none]
        · simp only [List.length_replicate]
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
          · simp only [Value.toBC, BC.Ty.subst]
            exact (BC.Compat.bot rfl hAnn).symm
      | some v =>
          rw [ToLLBC.cases_iff] at he
          obtain ⟨ht, hwv, hτ⟩ := hw
          obtain ⟨τ_l, hl, hc⟩ := Value.WeakWellFormed.layout_toLLBC hD hΔ hwv he
          refine ⟨τ_l, hl, ?_⟩
          simp only [Value.toBC, BC.Ty.subst]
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
    {v : Value} {w : LLBC.Value} {τ : BC.Ty}
    (hD : D.WellFormed) (hΔ : TyVarCtx.WellFormed D Δ Γ)
    (hw : v.WeakWellFormed D Δ) (ht : CompatType D v τ)
    (he : ToLLBC D Δ v w) : w.Compatible D (τ.subst Δ.layoutSubst) := by
  obtain ⟨τ_l, hl, hc⟩ := hw.layout_toLLBC hD hΔ he
  exact ⟨τ_l, hl, hc.trans (weak_compat_layout hD hw ht)⟩

/-- A weakly well-formed set of variants views as its actual constructor. -/
theorem Value.WeakWellFormed.variants_cons {D : BC.DeclCtx} {Δ : TyVarCtx} {T : String}
    {n : Nat} {τs : List BC.Ty} {vs : List Value} {V : List (Option (List BC.Ty))}
    (hw : (Value.variants T n τs vs V).WeakWellFormed D Δ) :
    (Value.adt T n true none τs vs [] none false).WeakWellFormed D Δ ∧
      BC.Compat D (Value.variants T n τs vs V).toBC
        (Value.adt T n true none τs vs [] none false).toBC := by
  have hsrc := hw
  obtain ⟨-, ⟨Td, hd, hn, hVwf, hf⟩, hvs⟩ := hw
  obtain ⟨-, ⟨Td', hd', hτlen, -⟩, -⟩ := BC.Ty.WellFormedL.variants_iff.mp hVwf.toL
  obtain rfl := hd.unique hd'
  have hn' : (Value.adt T n true none τs vs [] none false).WeakWellFormed D Δ := by
    refine ⟨⟨Td, hd, by simp, by simp, hτlen.symm, hn, by simp, ?_⟩, hvs,
      fun t ht => hVwf.variants_inv.1 t ht⟩
    exact hf
  refine ⟨hn', BC.Compat.ofShapeRec hsrc.toBC hn'.toBC hsrc.toBC_closed hn'.toBC_closed ?_⟩
  rw [Value.variants_toBC_shape]
  simp only [Value.toBC, BC.Ty.shape]

end BorrowCheck.LLBCA

end
