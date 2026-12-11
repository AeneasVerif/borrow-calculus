module

public import BorrowCheck.LLBCA.Proofs.Sim.Environment.HidingShapesHide81
public import BorrowCheck.LLBCA.Proofs.Sim.Environment.HidingShapesRes102d
public import BorrowCheck.LLBCA.Proofs.Sim.Environment.HidingShapesRowLtK392

@[expose] public section

/-! # The dispatch at a nested folded structure (round m87D, task F2a)

Proof-only (`reports/bc3-wD-m87.md`, plan of `reports/bc3-wD-m81.md` cp. 4). At a descent state
(`Env.DescState_m73D`) whose node is a nested folded **structure** (one constructor, no
existential lifetime), the trans-free rule of `toBC N ≤ t` is analysed:

* Subtype-Refl, Subtype-Bot: contradictions (`Env.descRefl_m73D`, `Env.descBot_m73D`);
* the Dead-Right rules: the target is a borrow, of the wrong shape;
* the right peels (MutableLoan-Right, SharedLoan-Right, ReservedLoan-Right, ReservedBorrow-Right,
  RightForget at `∅`): the same node at a smaller target (induction on the target);
* RightForget at a live lifetime: the EC wrap row (`Env.descRowWrapB_m82A`), the node not being
  the landing node;
* Subtype-Adt (with the field-type subtyping induced by the headers,
  `BC.TypeDecl.fieldTypesExists_subtype`) and the round trip `adtStructAdt`:
  `Env.foldStructAdtStepJ_m97D`; Subtype-Adt-Struct: `Env.foldStructStepJ_m97D`.

The residual obligation is a hypothesis (round m113C: at the derivation's index, `Env.HideNtAt_m113C`). Round m97D: every result is over round
m92C's order at round m81D's counts (`Env.lt6_m97D`), at a descent state with or without the `⊥`
closure (`Env.DescStateC_m89A false c`); Subtype-Bot is the `⊥` row when no closure is carried.
Round m104D: every result is generic in the kind `b` of the loan path (`b = true`: the nested fold
lies inside the content of a live reservation, `Value.SLPathR_m82A`); the `⊥` row is round
m102D's `Env.descRowBotB_m102D` (index fact `Env.BotIndexB_m102D b`), the EC wrap
`Env.descRowWrapB_m82A`, and the steps are `Env.FoldFieldRewrite`s along a loan spine (legal
inside reserved content). -/

namespace BorrowCheck.LLBCA

open BorrowCheck.LLBCA.HidingShapes

variable {D : BC.DeclCtx}

/-- The view of a folded ADT with a header. -/
theorem Value.toBC_adtF_m87D {T : String} {n : Nat} {αs : List (Option Lifetime)} {θ : BC.Ty}
    {τs : List BC.Ty} {vs : List Value} {ηs : List Lifetime} {ζ : Option Lifetime} {φ : Bool} :
    (Value.adt T n false (some (αs, θ)) τs vs ηs ζ φ).toBC =
      .adt T (αs.map BC.LftVar.ofOpt) τs :=
  ABS.toBC_adtF

/-- A trans-free variance comparison between well-formed types is a compatibility. -/
theorem _root_.BorrowCheck.BC.SubtypeVTF.compat_m87D (hD : D.WellFormed) {Δ : BC.TyVarCtx}
    {Γ : BC.LftCtx}
    {p : BC.Variance} {τ τ' : BC.Ty} (h : BC.SubtypeVTF D Δ Γ p τ τ')
    (hw : τ.WellFormed D Δ) (hw' : τ'.WellFormed D Δ) : BC.Compat D τ τ' := by
  cases h with
  | covariant h => exact h.toSubtype.toCompat hD hw
  | contravariant h => exact BC.Compat.symm (h.toSubtype.toCompat hD hw')
  | invariant h _ => exact h.toSubtype.toCompat hD hw

/-- **The facts of a nested folded node at a descent state**, read off its well-formedness: the
    header and argument lengths, the constructor, the number of fields, the arguments' validity,
    and the compatibility of each field's view with its declared type. -/
theorem Env.DescStateC_m89A.foldNode_m87D {b c : Bool} {Δ : TyVarCtx} {Γ : BC.LftCtx} {Ω : Env} {i : Nat}
    (hs : Env.RealState_m68D D Δ Γ Ω) {F : Env.FoldSite_m73D D Ω i} {P : PathElems}
    {a : Lifetime} {u : Value} {R : PathElems} {R' : BC.PathElems} {Rrest : PathElems}
    {π : List HStep_m61D} {t : BC.Ty} {Αn : BC.LftSet} {Γw : BC.LftCtx}
    {T₂ : String} {n₂ : Nat} {αs₂ : List (Option Lifetime)} {θ₂ : BC.Ty}
    {τs₂ : List BC.Ty} {ws : List Value} {ηs₂ : List Lifetime} {φ₂ : Bool}
    (hst : Env.DescStateC_m89A b c D Δ Γ Ω i F P a u R R'
      (.adt T₂ n₂ false (some (αs₂, θ₂)) τs₂ ws ηs₂ none φ₂) Rrest π t Αn Γw)
    {T_d₂ : BC.TypeDecl} (hT₂ : D.HasTypeDecl T₂ T_d₂) :
    αs₂.length = T_d₂.lifetimes.length ∧ τs₂.length = T_d₂.typeVars.length ∧
    n₂ < T_d₂.constructors.length ∧ ηs₂.length = (T_d₂.ctorExists n₂).length ∧
    ws.length = (T_d₂.fieldTypesExists n₂ αs₂ τs₂ (ηs₂.map some)).length ∧
    (∀ τ ∈ τs₂, τ.WellFormed D Δ.toBC) ∧
    ∀ j (hj : j < ws.length)
      (hj' : j < (T_d₂.fieldTypesExists n₂ αs₂ τs₂ (ηs₂.map some)).length),
      BC.Compat D ws[j].toBC (T_d₂.fieldTypesExists n₂ αs₂ τs₂ (ηs₂.map some))[j] := by
  have hD : D.WellFormed := hs.1.declsWf
  obtain ⟨hpath, hread, -⟩ := id hst
  obtain ⟨hnwf, -⟩ := Env.nestedNodeL_wf_m104D hs F.hget F.hQ F.hrK F.hk hpath.loanSpine hread
  obtain ⟨T_d, hT, -, hhd, hτs, hn, -, hc2, hlen, -, hty, hvs, hτwf⟩ := hnwf
  cases hT.unique hT₂
  obtain ⟨hαl, -⟩ := hhd αs₂ θ₂ rfl
  obtain ⟨hηl, -⟩ := hc2 rfl
  simp only [Bool.false_eq_true, if_false, Option.map_some, Option.getD_some] at hlen hty
  refine ⟨hαl, hτs, hn, hηl, hlen, hτwf, fun j hj hj' => ?_⟩
  have hwj : (ws[j]'hj).toBC.WellFormed D Δ.toBC :=
    ((Values.WellFormed.get hvs j hj).weak hD).toBCWF
  have h1 : BC.Subtype D Δ.toBC _ _ (ws[j]'hj).toBC
      (T_d₂.fieldTypesExists n₂ αs₂ τs₂ (ηs₂.map some))[j] := hty trivial j hj hj'
  exact h1.toCompat hD hwj

/-- **The layout premise of the unfold** (`hcf` of the consumers): the fields' views are
    compatible with the declared field types at the target's arguments (and any header). -/
theorem Env.unfoldLayout_m87D (hD : D.WellFormed) {Δ : TyVarCtx} {T₂ : String}
    {T_d₂ : BC.TypeDecl} (hT₂ : D.HasTypeDecl T₂ T_d₂) {αs₂ αs' : List (Option Lifetime)}
    {τs₂ τs' : List BC.Ty} {ws : List Value}
    (hτs : τs₂.length = T_d₂.typeVars.length) (hlenτ : τs₂.length = τs'.length)
    (hτwf : ∀ τ ∈ τs₂, τ.WellFormed D Δ.toBC)
    (hwT' : ∀ j (hj : j < τs'.length), BC.Ty.WellFormed D Δ.toBC τs'[j])
    (hc : ∀ j (hj : j < τs₂.length), BC.Compat D τs₂[j] (τs'[j]'(hlenτ ▸ hj)))
    (hlenw : ws.length = (T_d₂.fieldTypes 0 αs₂ τs₂).length)
    (hcw : ∀ j (hj : j < ws.length) (hj' : j < (T_d₂.fieldTypes 0 αs₂ τs₂).length),
      BC.Compat D ws[j].toBC (T_d₂.fieldTypes 0 αs₂ τs₂)[j]) :
    ∀ j (hj : j < ws.length) (hj' : j < (T_d₂.fieldTypes 0 αs' τs').length),
      BC.Compat D ws[j].toBC (T_d₂.fieldTypes 0 αs' τs')[j] := by
  intro j hj hj'
  have hj₂ : j < (T_d₂.fieldTypes 0 αs₂ τs₂).length := hlenw ▸ hj
  refine BC.Compat.trans (hcw j hj hj₂) ?_
  exact BC.TypeDecl.fieldTypes_compat_of_args hD hT₂ hτs.symm hlenτ
    (fun v hv => (hτwf v hv).toLayout)
    (fun v hv => by
      obtain ⟨k, hk, rfl⟩ := List.getElem_of_mem hv
      exact (hwT' k hk).toLayout)
    hc j hj₂ hj'

/-- Proof-only (round m87D): **the induction hypothesis of the dispatch** at a target `t`: every
    descent state at the nested folded structure with target `t` gives a step of the pass.
    Round m97D: states with (`c = true`) or without (`c = false`) the `⊥` closure, steps of the
    pass over the order `Env.lt6_m97D`, at a fixed rest `Rrest` of the path (the dispatch does not
    move along the path). -/
def Env.FoldStructIH_m87D (b c : Bool) (D : BC.DeclCtx) (Δ : TyVarCtx) (Γ : BC.LftCtx) (Ω : Env)
    (i : Nat) (F : Env.FoldSite_m73D D Ω i) (P : PathElems) (a : Lifetime) (u : Value) (N : Value)
    (Rrest : PathElems) (t : BC.Ty) : Prop :=
  ∀ (R : PathElems) (R' : BC.PathElems) (π : List HStep_m61D)
    (Αn : BC.LftSet) (Γw : BC.LftCtx),
    Env.DescStateC_m89A b c D Δ Γ Ω i F P a u R R' N Rrest π t Αn Γw →
    Env.RealDecL_m89A D Δ Γ Env.lt6_m97D Ω

/-- Proof-only (round m392B): `Env.FoldStructIH_m87D` at any order `lt`. -/
def Env.FoldStructIHK_m392B (lt : Env → Env → Prop) (b c : Bool) (D : BC.DeclCtx) (Δ : TyVarCtx)
    (Γ : BC.LftCtx) (Ω : Env) (i : Nat) (F : Env.FoldSite_m73D D Ω i) (P : PathElems) (a : Lifetime)
    (u : Value) (N : Value) (Rrest : PathElems) (t : BC.Ty) : Prop :=
  ∀ (R : PathElems) (R' : BC.PathElems) (π : List HStep_m61D)
    (Αn : BC.LftSet) (Γw : BC.LftCtx),
    Env.DescStateC_m89A b c D Δ Γ Ω i F P a u R R' N Rrest π t Αn Γw →
    Env.RealDecL_m89A D Δ Γ lt Ω

/-- **Subtype-Adt at a nested folded structure** (proved): the field-type subtyping induced by
    the headers (`BC.TypeDecl.fieldTypesExists_subtype`, at the descent's index) is the premise
    `hfl` of `Env.foldStructAdtStepJ_m97D`. -/
theorem Env.foldStructAdtTA_m87D {b c : Bool} {Δ : TyVarCtx} {Γ : BC.LftCtx} {Ω : Env} {i : Nat}
    (hs : Env.RealState_m68D D Δ Γ Ω) (hnt : Env.HideNtAt_m113C D Δ Γ Ω)
    (F : Env.FoldSite_m73D D Ω i) {P : PathElems}
    {a : Lifetime} {u : Value} {R : PathElems} {R' : BC.PathElems} {Rrest : PathElems}
    {π : List HStep_m61D} {Αn : BC.LftSet} {Γw : BC.LftCtx}
    {T₂ : String} {αs₂ αs' : List (Option Lifetime)} {θ₂ : BC.Ty}
    {τs₂ τs' : List BC.Ty} {ws : List Value} {φ₂ : Bool}
    (hst : Env.DescStateC_m89A b c D Δ Γ Ω i F P a u R R'
      (.adt T₂ 0 false (some (αs₂, θ₂)) τs₂ ws [] none φ₂) Rrest π
      (.adt T₂ (αs'.map BC.LftVar.ofOpt) τs') Αn Γw)
    {T_d₂ : BC.TypeDecl} (hT₂ : D.HasTypeDecl T₂ T_d₂) (hone : T_d₂.constructors.length = 1)
    (hex : T_d₂.ctorExists 0 = [])
    (hlenα : αs₂.length = αs'.length)
    (hα : ∀ j (hj : j < αs₂.length),
      BC.LftComp (Env.hctx Γ Ω) (T_d₂.lftVariance j) αs₂[j] (αs'[j]'(hlenα ▸ hj)))
    (hlenτ : τs₂.length = τs'.length)
    (hτ : ∀ j (hj : j < τs₂.length),
      BC.SubtypeVTF D Δ.toBC (Env.hctx Γ Ω) (T_d₂.tyVarVariance j) τs₂[j] (τs'[j]'(hlenτ ▸ hj)))
    (hcall : ∀ j (hj : j < τs₂.length), T_d₂.varIsCall j = true →
      BC.SubtypeMV D Δ.toBC (Env.hctx Γ Ω) .fnptr (T_d₂.tyVarVariance j) τs₂[j]
        (τs'[j]'(hlenτ ▸ hj)))
    (hwT' : ∀ j (hj : j < τs'.length), BC.Ty.WellFormed D Δ.toBC τs'[j]) :
    Env.RealDecL_m89A D Δ Γ Env.lt6_m97D Ω := by
  have hD : D.WellFormed := hs.1.declsWf
  obtain ⟨hαl, hτs, -, -, hlen, hτwf, hcw⟩ := hst.foldNode_m87D hs hT₂
  have he : ∀ (αs : List (Option Lifetime)) (τs : List BC.Ty),
      T_d₂.fieldTypesExists 0 αs τs (([] : List Lifetime).map some) =
        T_d₂.fieldTypes 0 αs τs := fun αs τs => by
    rw [List.map_nil, show ([] : List (Option Lifetime)) = List.replicate 0 none from rfl,
      BC.TypeDecl.fieldTypesExists_replicate_none]
  rw [he] at hlen hcw
  have hwτ' : ∀ v ∈ τs', BC.Ty.WellFormed D Δ.toBC v := by
    intro v hv
    obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hv
    exact hwT' j hj
  have hwτj : ∀ j (hj : j < τs₂.length), BC.Ty.WellFormed D Δ.toBC τs₂[j] :=
    fun j hj => hτwf _ (List.getElem_mem hj)
  have hc : ∀ j (hj : j < τs₂.length), BC.Compat D τs₂[j] (τs'[j]'(hlenτ ▸ hj)) :=
    fun j hj => (hτ j hj).compat_m87D hD (hwτj j hj) (hwT' j (hlenτ ▸ hj))
  have hshape : τs₂.map BC.Ty.shape = τs'.map BC.Ty.shape := by
    refine List.ext_getElem (by simpa using hlenτ) fun j hj _ => ?_
    simp only [List.getElem_map]
    exact (hτ j (by simpa using hj)).toSubtypeV.toShape
  have hok : BC.SubstWfOk D T_d₂ Δ.toBC τs₂ τs' :=
    ⟨hD, hτs.symm, hlenτ ▸ hτs.symm, fun v hv => (hτwf v hv).toL, fun v hv => (hwτ' v hv).toL,
      hshape, fun v hv => (hτwf v hv).closed, fun v hv => (hwτ' v hv).closed⟩
  have hfs := BC.TypeDecl.fieldTypesExists_subtype (Α := Αn) (γs := ([] : List Lifetime).map some)
    (n := 0) (hD.consistent hT₂) (hD.wfVarianceCond hT₂) (hD.wellFormedCtors hT₂) (hD.wfCall hT₂)
    hok hlenα hα hlenτ (fun j hj => by
      unfold BC.TypeDecl.adtMode
      split
      · exact hcall j hj ‹_›
      · exact (hτ j hj).toSubtypeV) hτwf hwτ'
  have hlenf : (T_d₂.fieldTypes 0 αs₂ τs₂).length = (T_d₂.fieldTypes 0 αs' τs').length := by
    simp only [BC.TypeDecl.length_fieldTypes]
  have hfwf := BC.TypeDecl.fieldTypes_wellFormed_of_args (n := 0) (αs := αs₂) hD hT₂ hτs.symm hτwf
  refine Env.foldStructAdtStepJ_m97D hs hnt F hst hT₂ hex (by omega) (hlenτ.symm.trans hτs)
    (hlenα.symm.trans hαl) hlenτ hc hwT' hlenf (fun k hk => ?_) hlen
    (Env.unfoldLayout_m87D hD hT₂ hτs hlenτ hτwf hwT' hc hlen hcw)
  have hk' : k < (T_d₂.fieldTypesExists 0 αs₂ τs₂ (([] : List Lifetime).map some)).length := by
    rw [he]
    exact hk
  have h1 := hfs k hk'
  simp only [he] at h1
  exact BC.Subtype.toTransFree hD (hfwf k hk) h1

/-- **A goal of the descent of either kind gives a decrease** (round m104D): a row of round
    m72D (`Env.RowAt_m73D.decL_m89A`) or, inside reserved content, a row of round m82A
    (`Env.RowAtR_m82A.decL_m89A`). -/
theorem Env.GoalB_m82A.decL_m104D {b : Bool} {Δ : TyVarCtx} {Γ : BC.LftCtx}
    {lt : Env → Env → Prop} (hlt : Env.RowLt_m89A D Δ Γ lt) {Ω : Env}
    (hs : Env.RealState_m68D D Δ Γ Ω) (h : Env.GoalB_m82A b D Δ Γ Ω) :
    Env.RealDecL_m89A D Δ Γ lt Ω := by
  cases b with
  | false => exact Env.RowAt_m73D.decL_m89A hlt hs h
  | true =>
      rcases h with h | h
      · exact Env.RowAt_m73D.decL_m89A hlt hs h
      · exact Env.RowAtR_m82A.decL_m89A hlt h

/-- Round m639A: **Subtype-Adt-Variants at a nested fold: a step of the pass, from the residual
    obligation** (the analogue of `Env.foldStructStepJ_m97D` for a set of variants as target). At
    a descent state whose node is a nested folded structure related to a set of variants by the
    trans-free rule `adtVariants` (the rule's premises given): by `Env.HideNtAt_m113C`, either the
    node's fields are typed at the target-side index and the node is unfolded in place at the
    target's type arguments (`Env.descUnfoldFirstJ_m97D`; the constructed node is below the target
    by Subtype-Cons-Variants, `BC.Subtype.cons_variants_of_shape_m638B`), or a step lowering the
    order exists. The type arguments are compatible by the shapes of the core derivation. -/
theorem Env.foldStructVariantsStepJ_m639 {b c : Bool} {Δ : TyVarCtx} {Γ : BC.LftCtx} {Ω : Env}
    {i : Nat} (hs : Env.RealState_m68D D Δ Γ Ω) (hnt : Env.HideNtAt_m113C D Δ Γ Ω)
    (F : Env.FoldSite_m73D D Ω i) {P : PathElems}
    {a : Lifetime} {u : Value} {R : PathElems} {R' : BC.PathElems} {Rrest : PathElems}
    {π : List HStep_m61D} {Αn : BC.LftSet} {Γw : BC.LftCtx}
    {T₂ : String} {αs₂ : List (Option Lifetime)} {θ₂ : BC.Ty}
    {τs₂ τs' υs' : List BC.Ty} {V' : List (Option (List BC.Ty))} {ws : List Value} {φ₂ : Bool}
    (hst : Env.DescStateC_m89A b c D Δ Γ Ω i F P a u R R'
      (.adt T₂ 0 false (some (αs₂, θ₂)) τs₂ ws [] none φ₂) Rrest π (.variants T₂ τs' V') Αn Γw)
    {T_d₂ : BC.TypeDecl} (hT₂ : D.HasTypeDecl T₂ T_d₂) (hex : T_d₂.ctorExists 0 = [])
    (hcore : BC.Subtype D Δ.toBC (Env.hctx Γ Ω) Αn (.adt T₂ (αs₂.map BC.LftVar.ofOpt) τs₂)
      (.variants T₂ τs' V'))
    (hlk : BC.Variants.lookup V' 0 = some υs')
    (hlenυ : (T_d₂.fieldTypes 0 αs₂ τs₂).length = υs'.length)
    (hfl : ∀ k (hk : k < (T_d₂.fieldTypes 0 αs₂ τs₂).length),
      BC.SubtypeTF D Δ.toBC (Env.hctx Γ Ω) Αn (T_d₂.fieldTypes 0 αs₂ τs₂)[k]
        (υs'[k]'(hlenυ ▸ hk))) :
    Env.RealDecL_m89A D Δ Γ Env.lt6_m97D Ω := by
  have hD : D.WellFormed := hs.1.declsWf
  obtain ⟨hpath, hread, -, -, -, -, htw, -⟩ := id hst
  obtain ⟨-, hτs, -, -, hlen, hτwf, hcw⟩ := hst.foldNode_m87D hs hT₂
  have he : T_d₂.fieldTypesExists 0 αs₂ τs₂ (([] : List Lifetime).map some) =
      T_d₂.fieldTypes 0 αs₂ τs₂ := by
    rw [List.map_nil, show ([] : List (Option Lifetime)) = List.replicate 0 none from rfl,
      BC.TypeDecl.fieldTypesExists_replicate_none]
  rw [he] at hlen hcw
  have hwτ' := (BC.Ty.WellFormed.variants_inv htw).1
  have hwT' : ∀ j (hj : j < τs'.length), BC.Ty.WellFormed D Δ.toBC τs'[j] :=
    fun j hj => hwτ' _ (List.getElem_mem hj)
  have hsh : τs₂.map BC.Ty.shape = τs'.map BC.Ty.shape := by
    have h := hcore.toShape
    simp only [BC.Ty.shape, BC.Shape.adt.injEq] at h
    exact h.2
  obtain ⟨hlenτ, hc⟩ := BC.Tys.compat_of_shape hτwf hwτ' hsh
  rcases hnt b c i F P a u R R' T₂ αs₂ θ₂ τs₂ ws φ₂ Rrest π _ Αn Γw T_d₂ hst hT₂ hex
    with hNt | hstep
  · obtain ⟨hnwf, -⟩ := Env.nestedNodeL_wf_m104D hs F.hget F.hQ F.hrK F.hk hpath.loanSpine hread
    have hvs : Values.WellFormed D Δ (Env.hctx Γ Ω)
        (Value.alphaAt (Env.hctx Γ Ω) (Value.alphaAt (Env.hctx Γ Ω) ∅ F.root F.Q₀) F.fld R) ws
        false := by
      obtain ⟨-, -, -, -, -, -, -, -, -, -, -, hvs, -⟩ := hnwf
      exact hvs
    have hlenw : (ws.map Value.toBC).length = υs'.length := by
      rw [List.length_map, hlen, hlenυ]
    have hfs : ∀ k (hk : k < (ws.map Value.toBC).length),
        BC.Subtype D Δ.toBC (Env.hctx Γ Ω) Αn (ws.map Value.toBC)[k] (υs'[k]'(hlenw ▸ hk)) := by
      intro k hk
      have hkw : k < ws.length := by simpa using hk
      have h1 := BC.SubtypeM.trans (hNt k hkw (hlen ▸ hkw)) (hfl k (hlen ▸ hkw)).toSubtype
      simpa only [List.getElem_map] using h1
    have hfsTF : ∀ k (hk : k < (ws.map Value.toBC).length),
        BC.SubtypeTF D Δ.toBC (Env.hctx Γ Ω) Αn (ws.map Value.toBC)[k]
          (υs'[k]'(hlenw ▸ hk)) := by
      intro k hk
      have hkw : k < ws.length := by simpa using hk
      have hwk : (ws[k]'hkw).toBC.WellFormed D Δ.toBC :=
        ((Values.WellFormed.get hvs k hkw).weak hD).toBCWF
      exact BC.Subtype.toTransFree hD (by simpa only [List.getElem_map] using hwk) (hfs k hk)
    exact Env.descUnfoldFirstJ_m97D hs F hst (fun T_d hT => by cases hT.unique hT₂; exact hex)
      hlenτ hc hwτ'
      (fun T_d hT j hj hj' => by
        cases hT.unique hT₂
        exact Env.unfoldLayout_m87D hD hT₂ hτs hlenτ hτwf hwT' hc hlen hcw j hj hj')
      (.consVariants rfl rfl
        (BC.Subtype.cons_variants_of_shape_m638B htw rfl (fun _ _ => BC.Compat.refl) hlk hlenw
          (fun k hk _ => hfs k hk))
        hlk hlenw hfsTF)
  · exact hstep

/-- Round m392B: `Env.foldDispatch_m87D` at any order `lt` of the guarded interface `Env.RowLtK_m392B κ` (the subject's path out of activated content only under `κ`). -/
theorem Env.foldDispatchK_m392B {κ : Prop} {lt : Env → Env → Prop} {b c : Bool} {Δ : TyVarCtx} {Γ : BC.LftCtx} {Ω : Env} {i : Nat}
    (hs : Env.RealState_m68D D Δ Γ Ω) (hnt : Env.HideNtAt_m113C D Δ Γ Ω)
    (F : Env.FoldSite_m73D D Ω i) {P : PathElems} {a : Lifetime} {u : Value}
    (hspP : F.root.FoldedSpineAlong P) (harl : κ → ¬ F.root.InArlArbContent P)
    (hlt : Env.RowLtK_m392B κ D Δ Γ lt)
    (hun : u.LandNode_m62D a)
    (hbi : c = false → Env.BotRowB_m111C b lt D Δ Γ Ω i F P a u)
    {T₂ : String} {n₂ : Nat} {αs₂ : List (Option Lifetime)} {θ₂ : BC.Ty} {τs₂ : List BC.Ty}
    {ws : List Value} {ηs₂ : List Lifetime} {φ₂ : Bool} {Rrest : PathElems}
    (hA : ∀ (R : PathElems) (R' : BC.PathElems) (π : List HStep_m61D)
      (Αn : BC.LftSet) (Γw : BC.LftCtx) (αs' : List (Option Lifetime)) (τs' : List BC.Ty)
      (T_d₂ : BC.TypeDecl),
      Env.DescStateC_m89A b c D Δ Γ Ω i F P a u R R'
        (.adt T₂ n₂ false (some (αs₂, θ₂)) τs₂ ws ηs₂ none φ₂) Rrest π
        (.adt T₂ (αs'.map BC.LftVar.ofOpt) τs') Αn Γw →
      D.HasTypeDecl T₂ T_d₂ → (hlenα : αs₂.length = αs'.length) →
      (∀ j (hj : j < αs₂.length),
        BC.LftComp (Env.hctx Γ Ω) (T_d₂.lftVariance j) αs₂[j] (αs'[j]'(hlenα ▸ hj))) →
      (hlenτ : τs₂.length = τs'.length) →
      (∀ j (hj : j < τs₂.length),
        BC.SubtypeVTF D Δ.toBC (Env.hctx Γ Ω) (T_d₂.tyVarVariance j) τs₂[j]
          (τs'[j]'(hlenτ ▸ hj))) →
      (∀ j (hj : j < τs₂.length), T_d₂.varIsCall j = true →
        BC.SubtypeMV D Δ.toBC (Env.hctx Γ Ω) .fnptr (T_d₂.tyVarVariance j) τs₂[j]
          (τs'[j]'(hlenτ ▸ hj))) →
      (∀ j (hj : j < τs'.length), BC.Ty.WellFormed D Δ.toBC τs'[j]) →
      Env.RealDecL_m89A D Δ Γ lt Ω) :
    ∀ (sz : Nat) (t : BC.Ty), sizeOf t = sz →
      Env.FoldStructIHK_m392B lt b c D Δ Γ Ω i F P a u
        (.adt T₂ n₂ false (some (αs₂, θ₂)) τs₂ ws ηs₂ none φ₂) Rrest t := by
  intro sz
  induction sz using Nat.strong_induction_on with
  | _ sz ihsz =>
  intro t hsz R R' π Αn Γw hst
  have ihT : ∀ t', sizeOf t' < sizeOf t → Env.FoldStructIHK_m392B lt b c D Δ Γ Ω i F P a u
      (.adt T₂ n₂ false (some (αs₂, θ₂)) τs₂ ws ηs₂ none φ₂) Rrest t' :=
    fun t' hlt => ihsz (sizeOf t') (hsz ▸ hlt) t' rfl
  have hN : (Value.adt T₂ n₂ false (some (αs₂, θ₂)) τs₂ ws ηs₂ none φ₂).toBC =
      .adt T₂ (αs₂.map BC.LftVar.ofOpt) τs₂ := Value.toBC_adtF_m87D
  have hnr : ¬ (Value.adt T₂ n₂ false (some (αs₂, θ₂)) τs₂ ws ηs₂ none φ₂).HoldsLiveRes := by
    simp only [Value.HoldsLiveRes, not_false_eq_true]
  obtain ⟨hpath, hread, hP, hsp, hsub, hreb, htw, htv, hle, hse, hns, hnb⟩ := id hst
  have hstB := hst
  rw [hN] at hsub
  cases hsub with
  | refl he => exact (Env.descRefl_m73D hstB (hN.trans he)).elim
  | bot h0 he hf hc hwb =>
      subst he h0
      cases c with
      | true => exact (hnb _ [] .nil List.nil_prefix).elim
      | false =>
          exact hbi rfl R R' _ Rrest π _ Αn Γw hst hnr (by rw [hN]; exact hf)
            (by rw [hN]; exact hc) hwb
  | mutBorrowDeadRight _ _ _ _ hc =>
      have hsh := hc.toShape
      simp [BC.Ty.shape] at hsh
  | shrBorrowDeadRight _ _ _ hc =>
      have hsh := hc.toShape
      simp [BC.Ty.shape] at hsh
  | @mutLoanRight _ _ _ _ α _ τ' he₀ he hsub' =>
      subst he₀ he
      exact ihT τ' (by simp only [BC.Ty.mutLoan.sizeOf_spec]; omega) R R' π Αn
        (Γw.killOpt α)
        (hstB.peel (by rw [hN]; exact hsub') (fun w hw => .mutLoanRight rfl rfl hw)
          (BC.Ty.WellFormed.mutLoan_iff.mp htw).1
          (BC.Ty.ValidLifetimes_mutLoan.mp htv).2 (hle.trans (BC.Ctx.Le.kill_self Γw α))
          (hse.mono (BC.Ctx.Le.kill_self Γw α))
          (fun ⟨Γe, τe, hw, hd⟩ =>
            hns ⟨Γe, τe, .mutLoanL (BC.LftVar.monadLift_eq_ofOpt α) hw, hd⟩)
          (fun _ _ h _ => .tyMutLoan rfl h))
  | @shrLoanRight _ _ _ _ α _ τ' he₀ he hsub' =>
      subst he₀ he
      exact ihT τ' (by simp only [BC.Ty.shrLoan.sizeOf_spec]; omega) R R' π
        (insert α Αn) Γw
        (hstB.peel (by rw [hN]; exact hsub') (fun w hw => .shrLoanRight rfl rfl hw)
          (BC.Ty.WellFormed.shrLoan_iff.mp htw).1
          (BC.Ty.ValidLifetimes_shrLoan.mp htv).2 hle hse
          (fun ⟨Γe, τe, hw, hd⟩ => hns ⟨Γe, τe, .shrLoanL hw, hd⟩)
          (fun _ _ h _ => .tyShrLoan rfl h))
  | @resLoanRight _ _ _ _ α β τ_p τ_c τ_f he hd hpc hcf hsub' hwp hwc =>
      subst he
      obtain ⟨-, -, -, -, hwf', -, hβc⟩ := BC.Ty.WellFormed.resLoan_iff.mp htw
      obtain ⟨-, hβv, -, -, hfv⟩ := BC.Ty.ValidLifetimes_resLoan.mp htv
      have hα := sizeOf_opt_pos_m73D (α >>= fun x => pure (BC.LftVar.free x))
      refine ihT _ (by simp only [BC.Ty.mutLoan.sizeOf_spec, BC.Ty.resLoan.sizeOf_spec]; omega)
        R R' π Αn Γw (hstB.peel (by rw [hN]; exact hsub')
          (fun w hw => .resLoanRight rfl hd hpc hcf hw hwp hwc)
          (BC.Ty.WellFormed.mutLoan_iff.mpr ⟨hwf', hβc⟩)
          (BC.Ty.ValidLifetimes_mutLoan.mpr ⟨hβv, hfv⟩) hle hse (fun hs' => ?_)
          (fun A S h hpre => Value.StructAtD.toResLoan_m73D h rfl hsp hpre hnr))
      obtain ⟨Γe, τe, hw, hd'⟩ := hs'
      cases hw with
      | nil => exact hns ⟨_, _, .nil, hd'⟩
      | mutLoanL he hk => exact hns ⟨Γe, τe, .resLoanF he hk, hd'⟩
  | @resBorrowRight _ _ _ _ α β τ_p τ_f he hsub' hwf =>
      subst he
      obtain ⟨hpf, hwp, hwf', -, hβc⟩ := BC.Ty.WellFormed.resBorrow_iff.mp htw
      obtain ⟨-, hβv, hpv, hfv⟩ := BC.Ty.ValidLifetimes_resBorrow.mp htv
      have hα := sizeOf_opt_pos_m73D (α >>= fun x => pure (BC.LftVar.free x))
      refine ihT _ (by simp only [BC.Ty.mutBorrow.sizeOf_spec, BC.Ty.resBorrow.sizeOf_spec]; omega)
        R R' π Αn Γw (hstB.peel (by rw [hN]; exact hsub')
          (fun w hw => .resBorrowRight rfl hw hwf)
          (BC.Ty.WellFormed.mutBorrow_iff.mpr ⟨BC.Compat.symm hpf, hwf', hwp, hβc⟩)
          (BC.Ty.ValidLifetimes_mutBorrow.mpr ⟨hβv, hfv, hpv⟩) hle hse (fun hs' => ?_)
          (fun A S h _ => ?_))
      · obtain ⟨Γe, τe, hw, hd⟩ := hs'
        cases hw with
        | nil => exact hns ⟨_, _, .nil, hd⟩
        | mutBorrow hk => exact hns ⟨Γe, τe, .resBorrow hk, hd⟩
      · rcases Value.StructAtD.resBorrow_of_mutBorrow h rfl with h' | ⟨hu, -⟩
        · exact h'
        · cases hu
  | @mutLoanRightForget _ _ _ _ α _ τ' he₀ he hkill hf =>
      subst he₀ he
      cases α with
      | none =>
          exact ihT τ' (by simp only [BC.Ty.mutLoan.sizeOf_spec]; omega) R R' π Αn
            (Γw.killOpt none)
            (hstB.peel (by rw [hN]; exact hkill) (fun w hw => .mutLoanRight rfl rfl hw)
              (BC.Ty.WellFormed.mutLoan_iff.mp htw).1
              (BC.Ty.ValidLifetimes_mutLoan.mp htv).2 (hle.trans (BC.Ctx.Le.kill_self Γw none))
              (hse.mono (BC.Ctx.Le.kill_self Γw none))
              (fun ⟨Γe, τe, hw, hd⟩ =>
                hns ⟨Γe, τe, .mutLoanL (BC.LftVar.monadLift_eq_ofOpt none) hw, hd⟩)
              (fun _ _ h _ => .tyMutLoan rfl h))
      | some ρ =>
          have hρ : BC.LftLive (Env.hctx Γ Ω) ρ := by
            have hv := (BC.Ty.ValidLifetimes_mutLoan.mp htv).1
            rw [BC.LftVar.monadLift_eq_ofOpt, BC.LftValidV_ofOpt] at hv
            rcases hv with hv | hv
            · cases hv
            · exact hv
          have hreb' : ∀ w' σ', BC.Ty.LoanReplaceB_m82A b F.fld.toBC R'
              (Value.adt T₂ n₂ false (some (αs₂, θ₂)) τs₂ ws ηs₂ none φ₂).toBC w' σ' →
              BC.SubtypeTF D Δ.toBC (Env.hctx Γ Ω) Αn w'
                (.mutLoan (BC.LftVar.ofOpt (some ρ)) τ') →
              BC.SubtypeTF D Δ.toBC (Env.hctx Γ Ω) (F.ΑD Δ Γ) σ' F.τk := by
            intro w' σ' hr hw
            refine hreb w' σ' hr ?_
            rw [BC.LftVar.monadLift_eq_ofOpt]
            exact hw
          by_cases hRr : Rrest = []
          · subst hRr
            cases hsp
            exact hun.elim
          · obtain ⟨e, rest, rfl⟩ := List.exists_cons_of_ne_nil hRr
            have hsp' : F.root.FoldedSpineAlong ((F.Q₀ ++ .field F.k :: R) ++ e :: rest) := by
              rw [hP] at hspP
              simpa using hspP
            by_cases hκ : κ
            · have harl' : ¬ F.root.InArlArbContent ((F.Q₀ ++ .field F.k :: R) ++ e :: rest) := by
                have harl := harl hκ
                rw [hP] at harl
                simpa using harl
              exact Env.GoalB_m82A.decL_m104D hlt.rowLt hs
                (Env.descRowWrapB_m82A hs F hpath hread hρ (by rw [hN]; exact hkill)
                  (by rw [hN]; exact hf) hreb' (Env.wrapSiteOpen_of_spine_m89A F.hget hsp' harl'))
            · obtain ⟨Ω', hat, hFF⟩ := Env.descWrapAtB_m392B hs F hpath hread hρ
                (by rw [hN]; exact hkill) (by rw [hN]; exact hf) hreb'
              exact hlt.goalA Ω hκ Ω' i _ hat hFF (Env.wrapSiteA_of_read_m392B F.hget
                (F.hrK.append (.fieldAdt rfl (List.getElem?_eq_getElem F.hk) rfl hread))
                (Value.notWrapA_of_notWrapP_m392B (by simp [Value.IsWrapP_m79C])))
  | @adt _ _ _ _ T T_d αs αs' τs τs' hv₀ hv₁ hd hlenα hα hlenτ hτ hcall hw' _ =>
      simp only [BC.Ty.adt.injEq] at hv₀
      obtain ⟨rfl, hαv, rfl⟩ := hv₀
      have hαs : αs₂ = αs :=
        List.map_injective_iff.mpr (fun x y hxy => BC.LftVar.ofOpt_inj.mp hxy) hαv
      subst hαs hv₁
      exact hA R R' π Αn Γw αs' τs' T_d hst hd hlenα hα hlenτ hτ hcall hw'
  | @adtStruct _ _ _ _ T T_d αs τs τs' υs τf _ hv₀ hv₁ hd _ hone hex hlenτ hc hτf hlenυ hfl _ hw' =>
      simp only [BC.Ty.adt.injEq] at hv₀
      obtain ⟨rfl, hαv, rfl⟩ := hv₀
      have hαs : αs₂ = αs :=
        List.map_injective_iff.mpr (fun x y hxy => BC.LftVar.ofOpt_inj.mp hxy) hαv
      subst hαs hv₁ hτf
      have hD : D.WellFormed := hs.1.declsWf
      obtain ⟨-, -, hn₂, hη₂, -⟩ := hst.foldNode_m87D hs hd
      obtain rfl : n₂ = 0 := by omega
      rw [hex] at hη₂
      obtain rfl : ηs₂ = [] := List.eq_nil_of_length_eq_zero (by simpa using hη₂)
      obtain ⟨-, hτs, -, -, hlen, hτwf, hcw⟩ := hst.foldNode_m87D hs hd
      have he : T_d.fieldTypesExists 0 αs₂ τs₂ (([] : List Lifetime).map some) =
          T_d.fieldTypes 0 αs₂ τs₂ := by
        rw [List.map_nil, show ([] : List (Option Lifetime)) = List.replicate 0 none from rfl,
          BC.TypeDecl.fieldTypesExists_replicate_none]
      rw [he] at hlen hcw
      exact (Env.foldStructStepJ_m97D hs hnt F hst hd hex hlenτ hc hw' hlenυ hfl hlen
        (Env.unfoldLayout_m87D hD hd hτs hlenτ hτwf hw' hc hlen hcw)).mono_m392B hlt.of6
  | @adtStructAdt _ _ _ _ T T_d αs αs' τs τs' hτ' hv₀ hv₁ hd hone hex _ hα' hlenτ hc hw' hfl _ =>
      simp only [BC.Ty.adt.injEq] at hv₀
      obtain ⟨rfl, hαv, rfl⟩ := hv₀
      have hαs : αs₂ = αs :=
        List.map_injective_iff.mpr (fun x y hxy => BC.LftVar.ofOpt_inj.mp hxy) hαv
      subst hαs hv₁
      have hD : D.WellFormed := hs.1.declsWf
      obtain ⟨-, -, hn₂, hη₂, -⟩ := hst.foldNode_m87D hs hd
      obtain rfl : n₂ = 0 := by omega
      rw [hex] at hη₂
      obtain rfl : ηs₂ = [] := List.eq_nil_of_length_eq_zero (by simpa using hη₂)
      obtain ⟨-, hτs, -, -, hlen, hτwf, hcw⟩ := hst.foldNode_m87D hs hd
      have he : T_d.fieldTypesExists 0 αs₂ τs₂ (([] : List Lifetime).map some) =
          T_d.fieldTypes 0 αs₂ τs₂ := by
        rw [List.map_nil, show ([] : List (Option Lifetime)) = List.replicate 0 none from rfl,
          BC.TypeDecl.fieldTypesExists_replicate_none]
      rw [he] at hlen hcw
      have hlenf : (T_d.fieldTypes 0 αs₂ τs₂).length = (T_d.fieldTypes 0 αs' τs').length := by
        simp only [BC.TypeDecl.length_fieldTypes]
      exact (Env.foldStructAdtStepJ_m97D hs hnt F hst hd hex (by omega) hτ' hα' hlenτ hc hw'
        hlenf hfl hlen (Env.unfoldLayout_m87D hD hd hτs hlenτ hτwf hw' hc hlen hcw)).mono_m392B hlt.of6
  | @adtVariants _ _ _ _ T T_d αs τs τs' υs' V' hv₀ hv₁ hcore hd _ hex hlk hlenυ hfl =>
      simp only [BC.Ty.adt.injEq] at hv₀
      obtain ⟨rfl, hαv, rfl⟩ := hv₀
      have hαs : αs₂ = αs :=
        List.map_injective_iff.mpr (fun x y hxy => BC.LftVar.ofOpt_inj.mp hxy) hαv
      subst hαs hv₁
      obtain ⟨-, -, hn₂, hη₂, -⟩ := hst.foldNode_m87D hs hd
      obtain rfl : n₂ = 0 := by omega
      rw [hex] at hη₂
      obtain rfl : ηs₂ = [] := List.eq_nil_of_length_eq_zero (by simpa using hη₂)
      exact (Env.foldStructVariantsStepJ_m639 hs hnt F hst hd hex hcore hlk hlenυ hfl).mono_m392B
        hlt.of6
  | _ => contradiction

/-- **The dispatch at a nested folded ADT** (proved, round m87D; plan of round m81D; round m97D:
    over the order, at a state with or without the `⊥` closure). At a descent state whose node is
    a nested folded ADT with a header, some composite restricted step lowers the order
    `Env.lt6_m97D`, given the residual obligation `Env.HideNt_m81D` (used at structures), the
    `⊥` row when no `⊥` closure is carried (`hbi`, the hook `Env.BotRowB_m111C` — round m111C:
    formerly the index fact; Subtype-Bot is then that row, and a contradiction otherwise) and a
    step for the case Subtype-Adt
    (`hA`). The subject's path is only asked to lie on the root's folded spine, out of activated
    content (round m89A's `hspP`, `harl`, which `¬ LandedAt` gives). By induction on the size of
    the target; the rule of `toBC N ≤ t` is one of the cases listed in the module docstring. -/
theorem Env.foldDispatch_m87D {b c : Bool} {Δ : TyVarCtx} {Γ : BC.LftCtx} {Ω : Env} {i : Nat}
    (hs : Env.RealState_m68D D Δ Γ Ω) (hnt : Env.HideNtAt_m113C D Δ Γ Ω)
    (F : Env.FoldSite_m73D D Ω i) {P : PathElems} {a : Lifetime} {u : Value}
    (hspP : F.root.FoldedSpineAlong P) (harl : ¬ F.root.InArlArbContent P)
    (hun : u.LandNode_m62D a)
    (hbi : c = false → Env.BotRowB_m111C b Env.lt6_m97D D Δ Γ Ω i F P a u)
    {T₂ : String} {n₂ : Nat} {αs₂ : List (Option Lifetime)} {θ₂ : BC.Ty} {τs₂ : List BC.Ty}
    {ws : List Value} {ηs₂ : List Lifetime} {φ₂ : Bool} {Rrest : PathElems}
    (hA : ∀ (R : PathElems) (R' : BC.PathElems) (π : List HStep_m61D)
      (Αn : BC.LftSet) (Γw : BC.LftCtx) (αs' : List (Option Lifetime)) (τs' : List BC.Ty)
      (T_d₂ : BC.TypeDecl),
      Env.DescStateC_m89A b c D Δ Γ Ω i F P a u R R'
        (.adt T₂ n₂ false (some (αs₂, θ₂)) τs₂ ws ηs₂ none φ₂) Rrest π
        (.adt T₂ (αs'.map BC.LftVar.ofOpt) τs') Αn Γw →
      D.HasTypeDecl T₂ T_d₂ → (hlenα : αs₂.length = αs'.length) →
      (∀ j (hj : j < αs₂.length),
        BC.LftComp (Env.hctx Γ Ω) (T_d₂.lftVariance j) αs₂[j] (αs'[j]'(hlenα ▸ hj))) →
      (hlenτ : τs₂.length = τs'.length) →
      (∀ j (hj : j < τs₂.length),
        BC.SubtypeVTF D Δ.toBC (Env.hctx Γ Ω) (T_d₂.tyVarVariance j) τs₂[j]
          (τs'[j]'(hlenτ ▸ hj))) →
      (∀ j (hj : j < τs₂.length), T_d₂.varIsCall j = true →
        BC.SubtypeMV D Δ.toBC (Env.hctx Γ Ω) .fnptr (T_d₂.tyVarVariance j) τs₂[j]
          (τs'[j]'(hlenτ ▸ hj))) →
      (∀ j (hj : j < τs'.length), BC.Ty.WellFormed D Δ.toBC τs'[j]) →
      Env.RealDecL_m89A D Δ Γ Env.lt6_m97D Ω) :
    ∀ (sz : Nat) (t : BC.Ty), sizeOf t = sz →
      Env.FoldStructIH_m87D b c D Δ Γ Ω i F P a u
        (.adt T₂ n₂ false (some (αs₂, θ₂)) τs₂ ws ηs₂ none φ₂) Rrest t :=
  Env.foldDispatchK_m392B hs hnt F hspP (fun _ => harl) Env.rowLtK6_m392B hun hbi hA

/-- Round m392B: `Env.foldStruct_m87D` at any order `lt` of the guarded interface `Env.RowLtK_m392B κ` (the subject's path out of activated content only under `κ`). -/
theorem Env.foldStructK_m392B {κ : Prop} {lt : Env → Env → Prop} {b c : Bool} {Δ : TyVarCtx} {Γ : BC.LftCtx} {Ω : Env} {i : Nat}
    (hs : Env.RealState_m68D D Δ Γ Ω) (hnt : Env.HideNtAt_m113C D Δ Γ Ω)
    (F : Env.FoldSite_m73D D Ω i) {P : PathElems} {a : Lifetime} {u : Value}
    (hspP : F.root.FoldedSpineAlong P) (harl : κ → ¬ F.root.InArlArbContent P)
    (hlt : Env.RowLtK_m392B κ D Δ Γ lt)
    (hun : u.LandNode_m62D a)
    (hbi : c = false → Env.BotRowB_m111C b lt D Δ Γ Ω i F P a u)
    {T₂ : String} {αs₂ : List (Option Lifetime)} {θ₂ : BC.Ty} {τs₂ : List BC.Ty}
    {ws : List Value} {φ₂ : Bool} {T_d₂ : BC.TypeDecl} (hT₂ : D.HasTypeDecl T₂ T_d₂)
    (hone : T_d₂.constructors.length = 1) (hex : T_d₂.ctorExists 0 = []) {Rrest : PathElems} :
    ∀ (sz : Nat) (t : BC.Ty), sizeOf t = sz →
      Env.FoldStructIHK_m392B lt b c D Δ Γ Ω i F P a u
        (.adt T₂ 0 false (some (αs₂, θ₂)) τs₂ ws [] none φ₂) Rrest t :=
  Env.foldDispatchK_m392B hs hnt F hspP harl hlt hun hbi
    (fun _ _ _ _ _ _ _ T_d hst hT hlenα hα hlenτ hτ hcall hw' => by
      cases hT.unique hT₂
      exact (Env.foldStructAdtTA_m87D hs hnt F hst hT₂ hone hex hlenα hα hlenτ hτ hcall hw').mono_m392B
        hlt.of6)

/-- **F2a — the dispatch at a nested folded structure** (proved, round m87D): the dispatch with
    Subtype-Adt answered by `Env.foldStructAdtTA_m87D`. -/
theorem Env.foldStruct_m87D {b c : Bool} {Δ : TyVarCtx} {Γ : BC.LftCtx} {Ω : Env} {i : Nat}
    (hs : Env.RealState_m68D D Δ Γ Ω) (hnt : Env.HideNtAt_m113C D Δ Γ Ω)
    (F : Env.FoldSite_m73D D Ω i) {P : PathElems} {a : Lifetime} {u : Value}
    (hspP : F.root.FoldedSpineAlong P) (harl : ¬ F.root.InArlArbContent P)
    (hun : u.LandNode_m62D a)
    (hbi : c = false → Env.BotRowB_m111C b Env.lt6_m97D D Δ Γ Ω i F P a u)
    {T₂ : String} {αs₂ : List (Option Lifetime)} {θ₂ : BC.Ty} {τs₂ : List BC.Ty}
    {ws : List Value} {φ₂ : Bool} {T_d₂ : BC.TypeDecl} (hT₂ : D.HasTypeDecl T₂ T_d₂)
    (hone : T_d₂.constructors.length = 1) (hex : T_d₂.ctorExists 0 = []) {Rrest : PathElems} :
    ∀ (sz : Nat) (t : BC.Ty), sizeOf t = sz →
      Env.FoldStructIH_m87D b c D Δ Γ Ω i F P a u
        (.adt T₂ 0 false (some (αs₂, θ₂)) τs₂ ws [] none φ₂) Rrest t :=
  Env.foldStructK_m392B hs hnt F hspP (fun _ => harl) Env.rowLtK6_m392B hun hbi hT₂ hone hex

/-- Proof-only (round m87D): **the declaration of a type is a structure**: one constructor, no
    existential lifetime. -/
def _root_.BorrowCheck.BC.TypeDecl.IsStruct_m87D (T_d : BC.TypeDecl) : Prop :=
  T_d.constructors.length = 1 ∧ T_d.ctorExists 0 = []

/-- Round m392B: `Env.foldStructAt_m87D` at any order `lt` of the guarded interface `Env.RowLtK_m392B κ` (the subject's path out of activated content only under `κ`). -/
theorem Env.foldStructAtK_m392B {κ : Prop} {lt : Env → Env → Prop} {b c : Bool} {Δ : TyVarCtx} {Γ : BC.LftCtx} {Ω : Env} {i : Nat}
    (hs : Env.RealState_m68D D Δ Γ Ω) (hnt : Env.HideNtAt_m113C D Δ Γ Ω)
    (F : Env.FoldSite_m73D D Ω i) {P : PathElems} {a : Lifetime} {u : Value}
    (hspP : F.root.FoldedSpineAlong P) (harl : κ → ¬ F.root.InArlArbContent P)
    (hlt : Env.RowLtK_m392B κ D Δ Γ lt)
    (hun : u.LandNode_m62D a)
    (hbi : c = false → Env.BotRowB_m111C b lt D Δ Γ Ω i F P a u)
    {R : PathElems} {R' : BC.PathElems} {Rrest : PathElems} {π : List HStep_m61D} {t : BC.Ty}
    {Αn : BC.LftSet} {Γw : BC.LftCtx}
    {T : String} {n : Nat} {hd : Option AdtHeader} {τs : List BC.Ty} {vs : List Value}
    {ηs : List Lifetime} {φ : Bool}
    (hst : Env.DescStateC_m89A b c D Δ Γ Ω i F P a u R R'
      (.adt T n false hd τs vs ηs none φ) Rrest π t Αn Γw)
    {T_d : BC.TypeDecl} (hT : D.HasTypeDecl T T_d) (hstr : T_d.IsStruct_m87D) :
    Env.RealDecL_m89A D Δ Γ lt Ω := by
  obtain ⟨hone, hex⟩ := hstr
  obtain ⟨hpath, hread, -⟩ := id hst
  obtain ⟨hnwf, -⟩ := Env.nestedNodeL_wf_m104D hs F.hget F.hQ F.hrK F.hk hpath.loanSpine hread
  obtain ⟨T_d', hT', hcons, -, -, hn, -, hc2, -⟩ := hnwf
  cases hT'.unique hT
  obtain ⟨αs, θ, rfl⟩ : ∃ αs θ, hd = some (αs, θ) := by
    rcases hd with _ | ⟨αs, θ⟩
    · exact absurd (hcons.mpr rfl) (by simp)
    · exact ⟨αs, θ, rfl⟩
  obtain rfl : n = 0 := by omega
  obtain ⟨hηl, -⟩ := hc2 rfl
  rw [hex] at hηl
  obtain rfl : ηs = [] := List.eq_nil_of_length_eq_zero (by simpa using hηl)
  exact Env.foldStructK_m392B hs hnt F hspP harl hlt hun hbi hT hone hex _ t rfl R R' π Αn Γw
    hst

/-- **F2a in the form of the open field `fold`** (proved): at a descent state whose node is any
    nested folded ADT (no anchor) of a structure type, given `Env.HideNt_m81D`, a step of the
    pass lowers the extended measure. The header, the constructor index `0` and the empty list
    of existential lifetimes are read off the node's well-formedness. -/
theorem Env.foldStructAt_m87D {b c : Bool} {Δ : TyVarCtx} {Γ : BC.LftCtx} {Ω : Env} {i : Nat}
    (hs : Env.RealState_m68D D Δ Γ Ω) (hnt : Env.HideNtAt_m113C D Δ Γ Ω)
    (F : Env.FoldSite_m73D D Ω i) {P : PathElems} {a : Lifetime} {u : Value}
    (hspP : F.root.FoldedSpineAlong P) (harl : ¬ F.root.InArlArbContent P)
    (hun : u.LandNode_m62D a)
    (hbi : c = false → Env.BotRowB_m111C b Env.lt6_m97D D Δ Γ Ω i F P a u)
    {R : PathElems} {R' : BC.PathElems} {Rrest : PathElems} {π : List HStep_m61D} {t : BC.Ty}
    {Αn : BC.LftSet} {Γw : BC.LftCtx}
    {T : String} {n : Nat} {hd : Option AdtHeader} {τs : List BC.Ty} {vs : List Value}
    {ηs : List Lifetime} {φ : Bool}
    (hst : Env.DescStateC_m89A b c D Δ Γ Ω i F P a u R R'
      (.adt T n false hd τs vs ηs none φ) Rrest π t Αn Γw)
    {T_d : BC.TypeDecl} (hT : D.HasTypeDecl T T_d) (hstr : T_d.IsStruct_m87D) :
    Env.RealDecL_m89A D Δ Γ Env.lt6_m97D Ω :=
  Env.foldStructAtK_m392B hs hnt F hspP (fun _ => harl) Env.rowLtK6_m392B hun hbi hst hT hstr

end BorrowCheck.LLBCA

end
