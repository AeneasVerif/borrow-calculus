module

public import BorrowCheck.BC.Proofs.Reorganization
public import BorrowCheck.LLBC.Proofs.Sim.Operand.Preservation
public import BorrowCheck.LLBCA.Proofs.AnnotationsWf
public import BorrowCheck.BC.Proofs.Basic
@[expose] public section

namespace BorrowCheck.LLBCA

theorem _root_.BorrowCheck.LLBC.SimInv.annotationsWf {D : BC.DeclCtx} {Δ : TyVarCtx}
    {Γ : BC.LftCtx} {Ω : Env} (h : LLBC.SimInv D Δ Γ Ω) : Ω.AnnotationsWf D Δ.toBC := by
  intro π v hr
  exact (h.1.read hr).annotationsWf

private theorem coeLfts_eq_map (as : List (Option Lifetime)) :
    (do let a ← as; pure (BC.LftVar.ofOpt a) : List (Option BC.LftVar)) =
      as.map BC.LftVar.ofOpt := by
  induction as with
  | nil => rfl
  | cons a as ih =>
      simp only [List.bind_eq_flatMap, List.pure_def, List.flatMap_cons,
        List.singleton_append, List.map_cons] at ih ⊢
      rw [ih]

/-- Physical ADT fields retain their declared layout even when the BC view is folded. -/
def Value.CtorWf (D : BC.DeclCtx) (δ : BC.TyVarCtx) (v : Value) : Prop :=
  ∀ {T tag cons αs ts vs}, v = .adt T tag cons αs ts vs →
    (BC.Ty.cons T tag ts (vs.map Value.toBC)).Closed ∧
      (BC.Ty.cons T tag ts (vs.map Value.toBC)).WellFormedL D δ

theorem Value.WellFormed.ctorWf {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : BC.LftCtx}
    {Α : BC.LftSet} {allowDead : Bool} {v : Value}
    (h : v.WellFormed D Δ Γ Α allowDead) (hD : D.WellFormed) : v.CtorWf D Δ.toBC := by
  intro T tag cons αs ts vs he
  subst v
  obtain ⟨⟨T_d, hd, hshape, hα, hτ, hn, hfields⟩, hvalues, hargs⟩ := h
  obtain ⟨hlen, hcompat, htyped⟩ := hfields _ rfl
  have ha : ((αs.getD (List.replicate T_d.lifetimes.length none)).map
      BC.LftVar.ofOpt).length = T_d.lifetimes.length := by
    simp only [List.length_map]
    cases αs with
    | none => simp
    | some as => exact hα as rfl
  have hheader : (BC.Ty.adt T ((αs.getD (List.replicate T_d.lifetimes.length none)).map
      BC.LftVar.ofOpt) ts).WellFormedL D Δ.toBC :=
    BC.Ty.WellFormedL.adt_iff.mpr ⟨⟨T_d, hd, ha.symm, hτ.symm⟩, (fun _x _hx => (hargs _x _hx).toL)⟩
  have hheader' : (BC.Ty.adt T ((List.replicate T_d.lifetimes.length none).map
      BC.LftVar.ofOpt) ts).WellFormedL D Δ.toBC :=
    BC.Ty.WellFormedL.adt_iff.mpr
      ⟨⟨T_d, hd, by simp, hτ.symm⟩, (fun _x _hx => (hargs _x _hx).toL)⟩
  have hcl : ∀ τ ∈ ts, τ.Closed := fun τ h => (hargs τ h).closed
  refine ⟨⟨BC.Tys.LC_iff.mpr hcl, BC.Tys.LC_iff.mpr fun μ hμ => ?_⟩, ?_⟩
  · obtain ⟨u, hu, rfl⟩ := List.mem_map.mp hμ
    exact hvalues.toBC_closed u hu
  refine BC.Ty.WellFormedL.cons_iff.mpr ⟨(fun _x _hx => (hargs _x _hx).toL), ⟨T_d, hd, hτ.symm, hn, ?_, ?_⟩, ?_⟩
  · simpa only [BC.TypeDecl.fieldTypes, List.length_map] using hlen.symm
  · intro i hi hi'
    have hiv : i < vs.length := by simpa only [List.length_map] using hi'
    have hif : i < (T_d.fieldTypes tag (αs.getD (List.replicate T_d.lifetimes.length none)) ts).length := by
      simpa only [BC.TypeDecl.fieldTypes, List.length_map] using hi
    have hc := BC.TypeDecl.fieldTypes_compatRec hD hd hheader hheader' rfl hcl hcl i hif hi
    simpa only [List.getElem_map] using hc.symm.trans (hcompat i hiv hif).symm
  · intro μ hm
    obtain ⟨u, hu, rfl⟩ := List.mem_map.mp hm
    obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hu
    exact (Values.WellFormed.get hvalues i hi).toBC

theorem Value.WeakWellFormed.ctorWf {D : BC.DeclCtx} {Δ : TyVarCtx} {v : Value}
    (h : v.WeakWellFormed D Δ) (hD : D.WellFormed) : v.CtorWf D Δ.toBC := by
  intro T tag cons αs ts vs he
  subst v
  obtain ⟨⟨T_d, hd, hshape, hα, hτ, hn, hfields⟩, hvalues, hargs⟩ := h
  obtain ⟨hlen, hcompat⟩ := hfields _ rfl
  have ha : ((αs.getD (List.replicate T_d.lifetimes.length none)).map
      BC.LftVar.ofOpt).length = T_d.lifetimes.length := by
    simp only [List.length_map]
    cases αs with
    | none => simp
    | some as => exact hα as rfl
  have hheader : (BC.Ty.adt T ((αs.getD (List.replicate T_d.lifetimes.length none)).map
      BC.LftVar.ofOpt) ts).WellFormedL D Δ.toBC :=
    BC.Ty.WellFormedL.adt_iff.mpr ⟨⟨T_d, hd, ha.symm, hτ.symm⟩, (fun _x _hx => (hargs _x _hx).toL)⟩
  have hheader' : (BC.Ty.adt T ((List.replicate T_d.lifetimes.length none).map
      BC.LftVar.ofOpt) ts).WellFormedL D Δ.toBC :=
    BC.Ty.WellFormedL.adt_iff.mpr
      ⟨⟨T_d, hd, by simp, hτ.symm⟩, (fun _x _hx => (hargs _x _hx).toL)⟩
  have hcl : ∀ τ ∈ ts, τ.Closed := fun τ h => (hargs τ h).closed
  refine ⟨⟨BC.Tys.LC_iff.mpr hcl, BC.Tys.LC_iff.mpr fun μ hμ => ?_⟩, ?_⟩
  · obtain ⟨u, hu, rfl⟩ := List.mem_map.mp hμ
    exact hvalues.toBC_closed u hu
  refine BC.Ty.WellFormedL.cons_iff.mpr ⟨(fun _x _hx => (hargs _x _hx).toL), ⟨T_d, hd, hτ.symm, hn, ?_, ?_⟩, ?_⟩
  · simpa only [BC.TypeDecl.fieldTypes, List.length_map] using hlen.symm
  · intro i hi hi'
    have hiv : i < vs.length := by simpa only [List.length_map] using hi'
    have hif : i < (T_d.fieldTypes tag (αs.getD (List.replicate T_d.lifetimes.length none)) ts).length := by
      simpa only [BC.TypeDecl.fieldTypes, List.length_map] using hi
    have hc := BC.TypeDecl.fieldTypes_compatRec hD hd hheader hheader' rfl hcl hcl i hif hi
    simpa only [List.getElem_map] using hc.symm.trans (hcompat i hiv hif).symm
  · intro μ hm
    obtain ⟨u, hu, rfl⟩ := List.mem_map.mp hm
    exact (hvalues.mem hu).toBC

structure MemoryFacts (D : BC.DeclCtx) (Δ : TyVarCtx) (v : Value) : Prop where
  layout : OperandPreservation.LayoutFacts D Δ v
  annotations : v.AnnotationsWf D Δ.toBC
  ctor : v.CtorWf D Δ.toBC

structure Value.MemoryWf (D : BC.DeclCtx) (Δ : TyVarCtx) (v : Value) : Prop where
  atRead : ∀ {P u}, Read v P u → MemoryFacts D Δ u

theorem MemoryFacts.of_weak {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : BC.LftCtx}
    {v : Value} (hD : D.WellFormed) (hΔ : TyVarCtx.WellFormed D Δ Γ)
    (h : v.WeakWellFormed D Δ) : MemoryFacts D Δ v :=
  ⟨OperandPreservation.LayoutFacts.of_weak hD hΔ h, h.annotationsWf, h.ctorWf hD⟩

theorem Value.MemoryWf.of_weak {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : BC.LftCtx}
    {v : Value} (hD : D.WellFormed) (hΔ : TyVarCtx.WellFormed D Δ Γ)
    (h : v.WeakWellFormed D Δ) : v.MemoryWf D Δ := by
  constructor
  intro P u hr
  exact MemoryFacts.of_weak hD hΔ (h.read hr)

theorem Value.MemoryWf.root {D : BC.DeclCtx} {Δ : TyVarCtx} {v : Value}
    (h : v.MemoryWf D Δ) : MemoryFacts D Δ v :=
  h.atRead (.base rfl rfl)

theorem Value.MemoryWf.layout {D : BC.DeclCtx} {Δ : TyVarCtx} {v : Value}
    (h : v.MemoryWf D Δ) : OperandPreservation.LayoutTree D Δ v := by
  intro P u hr
  exact (h.atRead hr).layout

theorem Value.MemoryWf.read {D : BC.DeclCtx} {Δ : TyVarCtx} {v u : Value} {P : PathElems}
    (h : v.MemoryWf D Δ) (hr : Read v P u) : u.MemoryWf D Δ :=
  ⟨fun hq => h.atRead (hr.append hq)⟩

theorem Value.MemoryWf.botNone {D : BC.DeclCtx} {Δ : TyVarCtx} {τ : BC.Ty}
    (hτ : τ.WellFormed D Δ.toBC) : (Value.bot none τ).MemoryWf D Δ := by
  constructor
  intro P u hr
  obtain ⟨rfl, rfl⟩ := OperandSafety.read_leaf_self
    (by intro e; simp [Value.childAt]) hr
  refine ⟨OperandPreservation.LayoutTree.root (OperandPreservation.LayoutTree.bot hτ), ?_, ?_⟩
  · simp only [Value.AnnotationsWf]
    exact ⟨hτ, fun v he => by cases he⟩
  · intro T tag cons αs ts vs he
    cases he

theorem Value.MemoryWf.of_children {D : BC.DeclCtx} {Δ : TyVarCtx} {v : Value}
    (h : MemoryFacts D Δ v) (hc : ∀ {e u}, v.childAt e = some u → u.MemoryWf D Δ) :
    v.MemoryWf D Δ := by
  constructor
  intro P u hr
  cases P with
  | nil =>
      have he := hr.det (.base rfl rfl)
      subst u
      exact h
  | cons e Q =>
      obtain ⟨u₀, hg, hq⟩ := Read.cons_iff.mp hr
      exact (hc hg).atRead hq

structure ReorgMemory (D : BC.DeclCtx) (Δ : TyVarCtx) (Ω : Env) : Prop where
  declsWf : D.WellFormed
  atRead : ∀ {π v}, EnvRead Ω π v → MemoryFacts D Δ v

theorem ReorgMemory.of_simInv {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : BC.LftCtx} {Ω : Env}
    (h : LLBC.SimInv D Δ Γ Ω) : ReorgMemory D Δ Ω := by
  refine ⟨h.1.declsWf, ?_⟩
  intro π v hr
  exact MemoryFacts.of_weak h.1.declsWf h.1.tyVarsWf (h.1.read hr)

theorem ReorgMemory.of_weak {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : BC.LftCtx} {Ω : Env}
    (h : Ω.WeakWellFormed D Δ Γ) : ReorgMemory D Δ Ω := by
  refine ⟨h.declsWf, ?_⟩
  intro π v hr
  exact MemoryFacts.of_weak h.declsWf h.tyVarsWf (h.read hr)

theorem ReorgMemory.read {D : BC.DeclCtx} {Δ : TyVarCtx} {Ω : Env} {π : Path} {v : Value}
    (h : ReorgMemory D Δ Ω) (hr : EnvRead Ω π v) : v.MemoryWf D Δ :=
  ⟨fun hq => h.atRead (hr.append hq)⟩

theorem MemoryFacts.write {D : BC.DeclCtx} {Δ : TyVarCtx}
    {v out old new : Value} {P : PathElems} (hD : D.WellFormed)
    (hw : Write v P new out) (hr : Read v P old)
    (h : v.MemoryWf D Δ) (hn : new.MemoryWf D Δ)
    (hc : BC.Compat D old.toBC new.toBC)
    (hΔc : Δ.TypesClosed := by types_closed) : MemoryFacts D Δ out := by
  refine ⟨OperandPreservation.LayoutFacts.write hD hw hr h.layout hn.root.layout hc,
    Value.AnnotationsWf.write hw h.root.annotations hn.root.annotations, ?_⟩
  intro T tag cons αs ts vs he
  cases hw with
  | ifThenElse hv hp ho hi => subst ho; cases he
  | base hp hout => subst hout; exact hn.root.ctor he
  | var hv hp hout hw => subst hout; cases he
  | derefBox hv hp hout hw => subst hout; cases he
  | derefMutBorrow hv hp hout hw => subst hout; cases he
  | cyclicMutBorrow hv hp hout hw => subst hout; cases he
  | virtualMutLoan hv hp hout hw => subst hout; cases he
  | fakeMutLoan hv hp hout hw => subst hout; cases he
  | activatedResBorrow hv hp hout hw | activatedResLoan hv hp hout hw
  | resLoan hv hp hout hw | cyclicResLoan hv hp hout hw => subst hout; cases he
  | bot hv hp hout hw => subst hout; cases he
  | deadShrBorrow hv hp hout hw => subst hout; cases he
  | deadMutBorrow hv hp hout hw => subst hout; cases he
  | shrLoan hv hp hout hw => subst hout; cases he
  | fieldTuple hv hg hp hout hw => subst hout; cases he
  | fieldVariants hv hg hp hout hw => subst hout; cases he
  | @fieldAdt v new out vi vi' T₀ tag₀ cons₀ αs₀ ts₀ vs₀ i P Q hv hg hp hout hw =>
      subst hv; subst hp; subst hout
      injection he with hT htag hcons hα hts hvs
      subst T; subst tag; subst cons; subst αs; subst ts; subst vs
      have hctor := h.root.ctor rfl
      have hi := h.read (.fieldAdt rfl hg rfl (.base rfl rfl))
      have hcomp := OperandPreservation.write_toBC_compat hw (hr.after_child hg) hi.layout hc
      have hfields := OperandPreservation.list_compat_set_at Value.toBC hg hcomp
      exact cons_wf_transport hD hctor (List.forall₂_same.mpr (fun _ _ => .refl)) hfields

theorem Value.MemoryWf.write {D : BC.DeclCtx} {Δ : TyVarCtx}
    {v out old new : Value} {P : PathElems} (hD : D.WellFormed)
    (hw : Write v P new out) (hr : Read v P old)
    (h : v.MemoryWf D Δ) (hn : new.MemoryWf D Δ)
    (hc : BC.Compat D old.toBC new.toBC)
    (hΔc : Δ.TypesClosed := by types_closed) : out.MemoryWf D Δ := by
  constructor
  intro Q u hu
  rcases OperandPreservation.write_read_cases hw hu with
    ⟨hdis, hr'⟩ | ⟨R, he, hr'⟩ | ⟨R, before, he, hb, hi⟩
  · exact h.atRead hr'
  · exact hn.atRead hr'
  · subst P
    obtain ⟨mid, hm, hrest⟩ := hr.split
    have heq := hm.det hb
    subst mid
    exact MemoryFacts.write hD hi hrest (h.read hb) hn hc

theorem ReorgMemory.write {D : BC.DeclCtx} {Δ : TyVarCtx} {Ω Ω' : Env}
    {π : Path} {old new : Value} (h : ReorgMemory D Δ Ω)
    (hr : EnvRead Ω π old) (hw : EnvWrite Ω π new Ω')
    (hn : new.MemoryWf D Δ) (hc : BC.Compat D old.toBC new.toBC)
    (hΔc : Δ.TypesClosed := by types_closed) :
    ReorgMemory D Δ Ω' := by
  refine ⟨h.declsWf, ?_⟩
  intro ρ u hu
  rcases OperandPreservation.env_write_read_cases hw hu with
    ⟨R, he, hi⟩ | ⟨before, hb, he | ⟨R, he, hi⟩⟩
  · exact hn.atRead hi
  · subst u
    exact h.atRead hb
  · subst π
    obtain ⟨mid, hm, hrest⟩ := hr.split
    have heq := hm.det hb
    subst mid
    exact MemoryFacts.write h.declsWf hi hrest (h.read hb) hn hc

/-- Root metadata arity needed to construct memory facts for arbitrary raw values. -/
def Value.CtorDeclared (D : BC.DeclCtx) (v : Value) : Prop :=
  ∀ {T tag cons αs ts vs}, v = .adt T tag cons αs ts vs →
    ∃ Td, D.HasTypeDecl T Td ∧
      (Value.operandLifetimes D T αs).length = Td.lifetimes.length

theorem Value.MemoryWf.ctorDeclared {D : BC.DeclCtx} {Δ : TyVarCtx} {v : Value}
    (h : v.MemoryWf D Δ) : v.CtorDeclared D := by
  intro T tag cons αs ts vs he
  exact (OperandPreservation.LayoutTree.declared h.layout).1 (.base rfl he.symm)

theorem MemoryFacts.of_shape_layout {D : BC.DeclCtx} {Δ : TyVarCtx}
    {v v' : Value} {w w' : LLBC.Value} (hD : D.WellFormed)
    (hdecl : OperandPreservation.Declared D v') (hfn : OperandPreservation.FnDeclared D Δ v')
    (hshape : v.toBC.shape = v'.toBC.shape)
    (h : v.MemoryWf D Δ) (hr : ToLLBC D Δ v w) (hr' : ToLLBC D Δ v' w')
    (hl : w.layout D = w'.layout D)
    (hbc : ∀ {P u}, Read v' P u → u.toBC.WellFormed D Δ.toBC)
    (ha : v'.AnnotationsWf D Δ.toBC) (hctor : v'.CtorWf D Δ.toBC)
    (hcopy : ∀ {ℓ α₀ τ₀ α τ}, v' = .shrBorrow ℓ α₀ τ₀ α τ →
      τ₀.WellFormed D Δ.toBC ∧ BC.Compat D τ₀ τ)
    (hreserved : ∀ {res vis ℓ α₀ α p c β₀ β f ts},
      v' = .resLoan res ℓ α₀ α p c vis β₀ β f ts → BC.Compat D c.toBC f)
    (hΔc : Δ.TypesClosed := by types_closed) : MemoryFacts D Δ v' := by
  have hw := hbc (.base rfl rfl)
  obtain ⟨μ, hμ, hview⟩ := OperandPreservation.LayoutTree.compatible hD h.layout hr
  obtain ⟨ν, hν, hview'⟩ := OperandPreservation.layout_of_related hD hdecl hfn hr'
  have he : μ = ν := Option.some.inj (hμ.symm.trans (hl.trans hν))
  subst ν
  have hcomp := BC.Compat.ofShape h.root.layout.bcWf hw hshape
  have hsubst := Call.compat_layout (Δ := Δ) hD h.root.layout.bcWf.toL.arityOk hcomp
  exact ⟨⟨hw, hview'.symm.trans (hview.trans hsubst), hcopy, hreserved,
    fun heq => hfn (.base rfl heq.symm)⟩, ha, hctor⟩

theorem Value.MemoryWf.of_shape_layout {D : BC.DeclCtx} {Δ : TyVarCtx}
    {v v' : Value} {w w' : LLBC.Value} (hD : D.WellFormed)
    (hdecl : v'.CtorDeclared D)
    (hshape : v.toBC.shape = v'.toBC.shape)
    (h : v.MemoryWf D Δ) (hr : ToLLBC D Δ v w) (hr' : ToLLBC D Δ v' w')
    (hl : w.layout D = w'.layout D) (hw : v'.toBC.WellFormed D Δ.toBC)
    (ha : v'.AnnotationsWf D Δ.toBC) (hctor : v'.CtorWf D Δ.toBC)
    (hcopy : ∀ {ℓ α₀ τ₀ α τ}, v' = .shrBorrow ℓ α₀ τ₀ α τ →
      τ₀.WellFormed D Δ.toBC ∧ BC.Compat D τ₀ τ)
    (hchildren : ∀ {e u}, v'.childAt e = some u → u.MemoryWf D Δ)
    (hreserved : ∀ {res vis ℓ α₀ α p c β₀ β f ts},
      v' = .resLoan res ℓ α₀ α p c vis β₀ β f ts → BC.Compat D c.toBC f := by
        intros; contradiction)
    (hfnRoot : ∀ {f τs τ_fn τ_fn_0}, v' = .fnPtr f τs τ_fn τ_fn_0 →
      (Value.fnPtr f τs τ_fn τ_fn_0).WeakWellFormed D Δ ∧ ∃ Γ, TyVarCtx.WellFormed D Δ Γ := by
        intro _ _ _ _ h; cases h)
    (hΔc : Δ.TypesClosed := by types_closed) : v'.MemoryWf D Δ := by
  have hbc : ∀ {P u}, Read v' P u → u.toBC.WellFormed D Δ.toBC := by
    intro P u hu
    cases P with
    | nil =>
        have he := hu.det (.base rfl rfl)
        subst u
        exact hw
    | cons e Q =>
        obtain ⟨u₀, hg, hq⟩ := Read.cons_iff.mp hu
        exact ((hchildren hg).atRead hq).layout.bcWf
  have hd : OperandPreservation.Declared D v' := by
    refine ⟨fun {P T tag cons αs ts vs} hr => ?_, fun {P T tag ts vs V} hr => ?_⟩
    · cases P with
      | nil => exact hdecl ((hr.det (.base rfl rfl)).symm)
      | cons e Q =>
          obtain ⟨u, hg, hq⟩ := Read.cons_iff.mp hr
          exact (OperandPreservation.LayoutTree.declared (hchildren hg).layout).1 hq
    · cases P with
      | nil =>
          have hwv := hbc hr
          simp only [Value.toBC] at hwv
          obtain ⟨-, ⟨T_d, hT, -⟩, -⟩ := BC.Ty.WellFormedL.variants_iff.mp hwv.toL
          exact ⟨T_d, hT⟩
      | cons e Q =>
          obtain ⟨u, hg, hq⟩ := Read.cons_iff.mp hr
          exact (OperandPreservation.LayoutTree.declared (hchildren hg).layout).2 hq
  have hfn : OperandPreservation.FnDeclared D Δ v' := by
    intro P f τs τ_fn τ_fn_0 hr
    cases P with
    | nil => exact hfnRoot (hr.det (.base rfl rfl)).symm
    | cons e Q =>
        obtain ⟨u, hg, hq⟩ := Read.cons_iff.mp hr
        exact OperandPreservation.LayoutTree.fnDeclared (hchildren hg).layout hq
  apply Value.MemoryWf.of_children
  · exact MemoryFacts.of_shape_layout hD hd hfn hshape h hr hr' hl hbc ha hctor hcopy hreserved
  · exact hchildren

theorem Value.MemoryWf.of_subtype_layout {D : BC.DeclCtx} {Δ : TyVarCtx}
    {Γ : BC.LftCtx} {Α : BC.LftSet} {Λ : Finset LoanId} {v v' : Value}
    {w w' : LLBC.Value} (hD : D.WellFormed) (hdecl : v'.CtorDeclared D)
    (hs : Subtype D Δ Γ Α Λ v v')
    (h : v.MemoryWf D Δ) (hr : ToLLBC D Δ v w) (hr' : ToLLBC D Δ v' w')
    (hl : w.layout D = w'.layout D) (hw : v'.toBC.WellFormed D Δ.toBC)
    (ha : v'.AnnotationsWf D Δ.toBC) (hctor : v'.CtorWf D Δ.toBC)
    (hcopy : ∀ {ℓ α₀ τ₀ α τ}, v' = .shrBorrow ℓ α₀ τ₀ α τ →
      τ₀.WellFormed D Δ.toBC ∧ BC.Compat D τ₀ τ)
    (hchildren : ∀ {e u}, v'.childAt e = some u → u.MemoryWf D Δ)
    (hweak : v.WeakWellFormed D Δ := by assumption)
    (hreserved : ∀ {res vis ℓ α₀ α p c β₀ β f ts},
      v' = .resLoan res ℓ α₀ α p c vis β₀ β f ts → BC.Compat D c.toBC f := by
        intros; contradiction)
    (hfnRoot : ∀ {f τs τ_fn τ_fn_0}, v' = .fnPtr f τs τ_fn τ_fn_0 →
      (Value.fnPtr f τs τ_fn τ_fn_0).WeakWellFormed D Δ ∧ ∃ Γ, TyVarCtx.WellFormed D Δ Γ := by
        intro _ _ _ _ h; cases h)
    (hΔc : Δ.TypesClosed := by types_closed) : v'.MemoryWf D Δ :=
  Value.MemoryWf.of_shape_layout hD hdecl (hs.toBC_shape hD hweak)
    h hr hr' hl hw ha hctor hcopy hchildren hreserved hfnRoot

theorem Value.MemoryWf.deadMutBorrow {D : BC.DeclCtx} {Δ : TyVarCtx}
    {α : Option Lifetime} {τ_p_0 τ_p τ_c_0 τ_c : BC.Ty}
    (hw : (BC.Ty.mutBorrow α τ_p τ_c).WellFormed D Δ.toBC) :
    (Value.deadMutBorrow α τ_p_0 τ_p τ_c_0 τ_c none).MemoryWf D Δ := by
  have hparts := BC.Ty.WellFormed.mutBorrow_iff.mp hw
  apply Value.MemoryWf.of_children
  · refine ⟨⟨?_, ?_, ?_, by intros; contradiction, by intros; contradiction⟩, ?_, ?_⟩
    · simpa only [Value.toBC] using hw
    · apply BC.Compat.reflOld
      simp [Value.operandLayout, Value.toBC]
    · intro ℓ α₀ τ₀ α τ he
      cases he
    · simp only [Value.AnnotationsWf]
      exact ⟨hparts.2.1, hparts.2.2.1, fun _ he => by cases he⟩
    · intro T tag cons αs ts vs he
      cases he
  · intro e u he
    simp [Value.childAt] at he

theorem Value.MemoryWf.deadShrBorrow {D : BC.DeclCtx} {Δ : TyVarCtx}
    {α : Option Lifetime} {τ₀ τ : BC.Ty} (hw : τ.WellFormed D Δ.toBC) :
    (Value.deadShrBorrow α τ₀ τ none).MemoryWf D Δ := by
  apply Value.MemoryWf.of_children
  · refine ⟨⟨?_, ?_, ?_, by intros; contradiction, by intros; contradiction⟩, ?_, ?_⟩
    · simp only [Value.toBC]
      refine BC.Ty.WellFormed.shrBorrow_iff.mpr ⟨hw, ?_⟩
      cases α with
      | none => trivial
      | some a => trivial
    · apply BC.Compat.reflOld
      simp [Value.operandLayout, Value.toBC]
    · intro ℓ α₀ τ₀ α τ he
      cases he
    · simp only [Value.AnnotationsWf]
      exact ⟨hw, fun _ he => by cases he⟩
    · intro T tag cons αs ts vs he
      cases he
  · intro e u he
    simp [Value.childAt] at he

theorem Value.MemoryWf.cyclicMutBorrow {D : BC.DeclCtx} {Δ : TyVarCtx}
    {ℓ : LoanId} {β : Option Lifetime} {τ_p_0 τ_p τ_c_0 τ_c : BC.Ty} {v : Value}
    (hw : (BC.Ty.mutBorrow β τ_p τ_c).WellFormed D Δ.toBC) (hv : v.MemoryWf D Δ) :
    (Value.cyclicMutBorrow ℓ Α_c β τ_p_0 τ_p τ_c_0 τ_c v).MemoryWf D Δ := by
  have hparts := BC.Ty.WellFormed.mutBorrow_iff.mp hw
  apply Value.MemoryWf.of_children
  · refine ⟨⟨?_, ?_, ?_, by intros; contradiction, by intros; contradiction⟩, ?_, ?_⟩
    · simpa only [Value.toBC] using hw
    · apply BC.Compat.reflOld
      simp [Value.operandLayout, Value.toBC]
    · intro ℓ α₀ τ₀ α τ he
      cases he
    · simp only [Value.AnnotationsWf]
      exact ⟨hparts.2.1, hparts.2.2.1, hv.root.annotations⟩
    · intro T tag cons αs ts vs he
      cases he
  · intro e u hg
    have he : u = v := by unfold Value.childAt at hg; grind
    subst u
    exact hv

theorem Value.MemoryWf.fakeMutLoan {D : BC.DeclCtx} {Δ : TyVarCtx}
    {α : Option Lifetime} {v : Value} (hv : v.MemoryWf D Δ) :
    (Value.fakeMutLoan α v).MemoryWf D Δ := by
  apply Value.MemoryWf.of_children
  · refine ⟨⟨?_, ?_, ?_, by intros; contradiction, by intros; contradiction⟩, ?_, ?_⟩
    · simp only [Value.toBC]
      refine BC.Ty.WellFormed.mutLoan_iff.mpr ⟨hv.root.layout.bcWf, ?_⟩
      cases α with
      | none => trivial
      | some a => trivial
    · simp only [Value.operandLayout, Value.toBC, BC.Ty.subst, layout_rename]
      exact hv.root.layout.aligned.trans (BC.Compat.mutLoan rfl (.refl)).symm
    · intro ℓ α₀ τ₀ α τ he
      cases he
    · simpa only [Value.AnnotationsWf] using hv.root.annotations
    · intro T tag cons αs ts vs he
      cases he
  · intro e u hg
    have he : u = v := by unfold Value.childAt at hg; grind
    subst u
    exact hv

theorem ReorgMemory.binding {D : BC.DeclCtx} {Δ : TyVarCtx} {Ω : Env}
    {b : Binder} {v : Value} (h : ReorgMemory D Δ Ω) (hv : (b, v) ∈ Ω.bindings) :
    v.MemoryWf D Δ := by
  obtain ⟨i, hi, he⟩ := List.getElem_of_mem hv
  have hl : Ω.lookup i = some v := by simp [Env.lookup, List.getElem?_eq_getElem hi, he]
  exact h.read (EnvRead.base (π := ⟨i, []⟩) hl (.base rfl rfl))

theorem ReorgMemory.of_bindings {D : BC.DeclCtx} {Δ : TyVarCtx} {Ω : Env}
    (hD : D.WellFormed) (h : ∀ b v, (b, v) ∈ Ω.bindings → v.MemoryWf D Δ) :
    ReorgMemory D Δ Ω := by
  refine ⟨hD, ?_⟩
  intro π v hr
  cases hr with
  | @base root hl hp =>
      obtain ⟨b, hb⟩ := Env.mem_bindings_of_lookup hl
      exact (h b root hb).atRead hp

theorem ReorgMemory.cons {D : BC.DeclCtx} {Δ : TyVarCtx} {Ω : Env} {v : Value}
    (h : ReorgMemory D Δ Ω) (b : Binder) (hv : v.MemoryWf D Δ) :
    ReorgMemory D Δ ⟨.binding b v :: Ω.elems⟩ := by
  apply ReorgMemory.of_bindings h.declsWf
  intro b' v' hm
  simp only [Env.bindings, List.filterMap_cons, List.mem_cons] at hm
  rcases hm with he | hm
  · cases he
    exact hv
  · exact h.binding hm

theorem ReorgMemory.tail {D : BC.DeclCtx} {Δ : TyVarCtx} {Ω : Env}
    {b : Binder} {v : Value} (h : ReorgMemory D Δ ⟨.binding b v :: Ω.elems⟩) :
    ReorgMemory D Δ Ω := by
  apply ReorgMemory.of_bindings h.declsWf
  intro b' v' hm
  apply h.binding (b := b')
  simpa only [Env.bindings, List.filterMap_cons] using List.mem_cons_of_mem (b, v) hm

theorem ReorgMemory.pushFrame {D : BC.DeclCtx} {Δ : TyVarCtx} {Ω : Env}
    (h : ReorgMemory D Δ Ω) : ReorgMemory D Δ Ω.pushFrame := by
  apply ReorgMemory.of_bindings h.declsWf
  intro b v hm
  exact h.binding (by simpa [Env.bindings, Env.pushFrame] using hm)

theorem ReorgMemory.of_pushFrame {D : BC.DeclCtx} {Δ : TyVarCtx} {Ω : Env}
    (h : ReorgMemory D Δ Ω.pushFrame) : ReorgMemory D Δ Ω := by
  apply ReorgMemory.of_bindings h.declsWf
  intro b v hm
  exact h.binding (by simpa [Env.bindings, Env.pushFrame] using hm)

end BorrowCheck.LLBCA

end
