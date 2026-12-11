module

public import BorrowCheck.LLBCA.Proofs.Sim.Reorg.EndLifetimes.Cleanup.PostWalkChain
public import BorrowCheck.LLBCA.Proofs.Sim.Reorg.FoldDeadRight
public import BorrowCheck.LLBCA.Proofs.Sim.Reorg.EndLifetimes.Cleanup.TrigCovKit471

/-!
# A producer of RAISE-DR (round m396B, P6a of `reports/bc3-wI-m390.md`)

RAISE-DR (`Env.PostWalkStepRD_m385I`, the walk's fifth step kind, round m391A) had no producer. This
file gives one for the class of crate KD3C (`reports/bc3-wC-m383.md` cp. 3, `reports/bc3-wI-m385.md`
cp. 3): a folded value `K₁` nested, at a structural path `R`, in the field `k` of a walk anchor `K`
(header kept), whose header is raised `τs₁ ↦ τs₁'` (type arguments only, the lifetime arguments
kept) by a Subtype-Adt comparison that the anchor's field typing re-checks (`hreb`), and whose field
`k₁`, typed against the RAISED field types (K₁'s own field typing composed with
`BC.TypeDecl.fieldTypesExists_subtype`), crosses along a structural path a mutable borrow related
to the raised field type only by Subtype-MutableBorrow-Dead-Right. The step is `Value.RaiseDR_m385I.leafDR`
at `K₁` under the anchor `K` (DEAD-RIGHT-F inside the raised nested fold): exactly m385I's step at
KD3C.

* `BC.HdrRaise_m396B`: the componentwise data of BC Subtype-Adt with the lifetime arguments kept;
  `BC.HdrRaise_m396B.subtype` (the header subtyping at every index), `.compat`, `.fieldSub` (the field
  types at the raised arguments are supertypes, `BC.TypeDecl.fieldTypesExists_subtype`);
* `Value.foldedRetarget_m396B`: the header retarget of a folded value, fields kept (a copy of
  `Value.foldedRetarget_m69D`, which is downstream of this file);
* `Env.RaiseDRSomewhereT_m396B`: the dispatch's test (the data above, the crossed mutable borrows of
  the step's path not selected by the walk gate);
* `Env.PostWalkStepRD_m385I.of_raiseDRT_m396B`: the producer.

Proof-side; no rule, invariant or definition of the simulation is changed.
-/

@[expose] public section

namespace BorrowCheck.LLBCA

variable {D : BC.DeclCtx}

/-! ### The header raise, componentwise -/

/-- Proof-only (round m396B): **the data of BC Subtype-Adt from `T⟨αs, τs⟩` to `T⟨αs, τs'⟩`** (the
    lifetime arguments kept; `T_d` the declaration of `T`). -/
def BC.HdrRaise_m396B (D : BC.DeclCtx) (Δ : BC.TyVarCtx) (Γ : BC.LftCtx) (T_d : BC.TypeDecl)
    (τs τs' : List BC.Ty) : Prop :=
  ∃ hlenτ : τs.length = τs'.length,
    (∀ j (hj : j < τs.length),
      BC.SubtypeVTF D Δ Γ (T_d.tyVarVariance j) τs[j] (τs'[j]'(hlenτ ▸ hj))) ∧
    (∀ j (hj : j < τs.length), T_d.varIsCall j = true →
      BC.SubtypeMV D Δ Γ .fnptr (T_d.tyVarVariance j) τs[j] (τs'[j]'(hlenτ ▸ hj))) ∧
    (∀ j (hj : j < τs'.length), BC.Ty.WellFormed D Δ τs'[j])

/-- A trans-free variance comparison between well-formed types is a compatibility (a copy of
    `BC.SubtypeVTF.compat_m87D`, downstream of this file). -/
theorem BC.SubtypeVTF.compat_m396B (hD : D.WellFormed) {Δ : BC.TyVarCtx} {Γ : BC.LftCtx}
    {p : BC.Variance} {τ τ' : BC.Ty} (h : BC.SubtypeVTF D Δ Γ p τ τ')
    (hw : τ.WellFormed D Δ) (hw' : τ'.WellFormed D Δ) : BC.Compat D τ τ' := by
  cases h with
  | covariant h => exact h.toSubtype.toCompat hD hw
  | contravariant h => exact BC.Compat.symm (h.toSubtype.toCompat hD hw')
  | invariant h _ => exact h.toSubtype.toCompat hD hw

namespace BC.HdrRaise_m396B

variable {Δ : BC.TyVarCtx} {Γ : BC.LftCtx} {T_d : BC.TypeDecl} {τs τs' : List BC.Ty}

/-- **The header subtyping at every index** (BC Subtype-Adt, the lifetime arguments by
    reflexivity). -/
theorem subtype (h : BC.HdrRaise_m396B D Δ Γ T_d τs τs') {T : String}
    (hT : D.HasTypeDecl T T_d) {αs : List (Option Lifetime)}
    (hwτ : ∀ j (hj : j < τs.length), BC.Ty.WellFormed D Δ τs[j]) (Α : BC.LftSet) :
    BC.Subtype D Δ Γ Α (.adt T (αs.map BC.LftVar.ofOpt) τs) (.adt T (αs.map BC.LftVar.ofOpt) τs') :=
  let ⟨hlenτ, hτ, hcall, hwτ'⟩ := h
  (BC.SubtypeTF.adt rfl rfl hT rfl (fun i _ => BC.LftComp.refl' Γ _ αs[i]) hlenτ hτ hcall hwτ'
    hwτ).toSubtype

/-- **The raised arguments are compatible with the old ones.** -/
theorem compat (h : BC.HdrRaise_m396B D Δ Γ T_d τs τs') (hD : D.WellFormed)
    (hwτ : ∀ j (hj : j < τs.length), BC.Ty.WellFormed D Δ τs[j]) :
    ∀ j (hj : j < τs.length) (hj' : j < τs'.length), BC.Compat D τs[j] τs'[j] := by
  obtain ⟨hlenτ, hτ, -, hwτ'⟩ := h
  intro j hj hj'
  exact BC.SubtypeVTF.compat_m396B hD (hτ j hj) (hwτ j hj) (hwτ' j hj')

/-- **The field types at the raised arguments are supertypes of the old ones**
    (`BC.TypeDecl.fieldTypesExists_subtype`, the existential lifetimes kept). -/
theorem fieldSub (h : BC.HdrRaise_m396B D Δ Γ T_d τs τs') (hD : D.WellFormed) {T : String}
    (hT : D.HasTypeDecl T T_d) (hτs : τs.length = T_d.typeVars.length)
    (hwτ : ∀ τ ∈ τs, BC.Ty.WellFormed D Δ τ) {αs : List (Option Lifetime)} (n : Nat)
    (γs : List (Option Lifetime)) (Α : BC.LftSet) :
    ∀ j (hj : j < (T_d.fieldTypesExists n αs τs γs).length)
      (hj' : j < (T_d.fieldTypesExists n αs τs' γs).length),
      BC.Subtype D Δ Γ Α (T_d.fieldTypesExists n αs τs γs)[j]
        (T_d.fieldTypesExists n αs τs' γs)[j] := by
  obtain ⟨hlenτ, hτ, hcall, hwτ'⟩ := h
  have hwτ'' : ∀ v ∈ τs', BC.Ty.WellFormed D Δ v := by
    intro v hv
    obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.mp hv
    exact hwτ' j hj
  have hshape : τs.map BC.Ty.shape = τs'.map BC.Ty.shape := by
    refine List.ext_getElem (by simpa using hlenτ) fun j hj _ => ?_
    simp only [List.getElem_map]
    exact (hτ j (by simpa using hj)).toSubtypeV.toShape
  have hok : BC.SubstWfOk D T_d Δ τs τs' :=
    ⟨hD, hτs.symm, hlenτ ▸ hτs.symm, fun v hv => (hwτ v hv).toL, fun v hv => (hwτ'' v hv).toL,
      hshape, fun v hv => (hwτ v hv).closed, fun v hv => (hwτ'' v hv).closed⟩
  intro j hj _
  exact BC.TypeDecl.fieldTypesExists_subtype (Α := Α) (γs := γs) (n := n)
    (hD.consistent hT) (hD.wfVarianceCond hT) (hD.wellFormedCtors hT) (hD.wfCall hT) hok
    rfl (fun i _ => BC.LftComp.refl' Γ _ αs[i]) hlenτ (fun j hj => by
      unfold BC.TypeDecl.adtMode
      split
      · exact hcall j hj ‹_›
      · exact (hτ j hj).toSubtypeV) hwτ hwτ'' j hj

end BC.HdrRaise_m396B

/-- The coerced lifetime arguments of an ADT type are their `ofOpt` images (a copy of
    `adtCoe_m69D`, downstream of this file). -/
theorem adtCoe_m396B (T : String) (αs : List (Option Lifetime)) (τs : List BC.Ty) :
    (BC.Ty.adt T αs τs) = BC.Ty.adt T (αs.map BC.LftVar.ofOpt) τs := by
  congr 1
  induction αs with
  | nil => rfl
  | cons a αs ih =>
      simp only [List.map_cons, ← ih]
      simp

/-- **The header retarget of a folded value, fields kept** (a copy of `Value.foldedRetarget_m69D`,
    `Environment/HidingShapesExist.lean`, downstream of this file): given BC Subtype-Adt between
    the headers at every index, compatible well-formed new type arguments and the fields re-checked
    at the new arguments, the retargeted value is well formed at the same index and an LLBCα
    subtype of the old one. -/
theorem Value.foldedRetarget_m396B {Δ : TyVarCtx} {Γ : BC.LftCtx} {Α : BC.LftSet}
    (hD : D.WellFormed) {T : String} {n : Nat} {αs : List (Option Lifetime)} {θ₀ : BC.Ty}
    {τs τs' : List BC.Ty} {vs : List Value} {ηs : List Lifetime} {ζ : Option Lifetime}
    {φ : Bool}
    (hwf : (Value.adt T n false (some (αs, θ₀)) τs vs ηs ζ φ).WellFormed D Δ Γ Α)
    (hlen : τs.length = τs'.length)
    (hc : ∀ j (hj : j < τs.length), BC.Compat D τs[j] (τs'[j]'(hlen ▸ hj)))
    (hhdr : ∀ Α', BC.Subtype D Δ.toBC Γ Α' (.adt T (αs.map BC.LftVar.ofOpt) τs)
      (.adt T (αs.map BC.LftVar.ofOpt) τs'))
    (hwτ : ∀ τ ∈ τs', τ.WellFormed D Δ.toBC)
    (hfld : ∀ T_d, D.HasTypeDecl T T_d → ∀ k (hk : k < vs.length)
      (hk' : k < (T_d.fieldTypesExists n αs τs' (ηs.map some)).length),
      BC.Subtype D Δ.toBC (Γ.killOpt ζ) Α vs[k].toBC
        (T_d.fieldTypesExists n αs τs' (ηs.map some))[k]) :
    (Value.adt T n false (some (αs, θ₀)) τs' vs ηs ζ φ).WellFormed D Δ Γ Α ∧
      ∀ Λ, Subtype D Δ Γ Α Λ (Value.adt T n false (some (αs, θ₀)) τs vs ηs ζ φ)
        (Value.adt T n false (some (αs, θ₀)) τs' vs ηs ζ φ) := by
  obtain ⟨T_d, hT, hshape, hα, hτs, hnlt, hcons, hncons, hlenF, -, -, hvs, -⟩ := hwf
  simp only [Bool.false_eq_true, ↓reduceIte, Option.map_some, Option.getD_some] at hlenF
  have hlenF' : vs.length = (T_d.fieldTypesExists n αs τs' (ηs.map some)).length := by
    rw [BC.TypeDecl.length_fieldTypesExists]
    rw [BC.TypeDecl.length_fieldTypesExists] at hlenF
    exact hlenF
  constructor
  · refine ⟨T_d, hT, hshape, fun as' θ' h => ?_, hlen ▸ hτs, hnlt, hcons, hncons, ?_, ?_, ?_,
      hvs, hwτ⟩
    · cases h
      obtain ⟨h1, h2, h3, h4⟩ := hα αs θ₀ rfl
      exact ⟨h1, h2, h3, BC.SharedSubtype.trans hD h3 h4 (hhdr ∅).toShared⟩
    · simpa only [Bool.false_eq_true, ↓reduceIte, Option.map_some, Option.getD_some] using hlenF'
    · intro k hk hk'
      simp only [Bool.false_eq_true, ↓reduceIte, Option.map_some, Option.getD_some] at hk' ⊢
      unfold CompatType
      exact (hfld T_d hT k hk hk').toCompat hD ((Values.WellFormed.get hvs k hk).weak hD).toBCWF
    · intro _ k hk hk'
      simp only [Bool.false_eq_true, ↓reduceIte, Option.map_some, Option.getD_some] at hk' ⊢
      exact hfld T_d hT k hk hk'
  · intro Λ
    refine .adt rfl rfl hshape hshape hlen hc
      (fun as θ as' θ' h₀ h₁ => by
        cases h₀
        cases h₁
        refine ⟨rfl, ?_⟩
        rw [adtCoe_m396B, adtCoe_m396B]
        exact hhdr Α)
      (fun _ => ⟨rfl, rfl⟩) (by simp) (by simp) (fun h => absurd rfl h) rfl
      (fun k _ => .refl rfl) ?_
    intro _
    refine ⟨T_d, αs, θ₀, rfl, fun h => absurd h (by simp), hT, (hα αs θ₀ rfl).1, hnlt,
      (hncons rfl).1, ?_⟩
    intro σ he k hk hk'
    subst he
    simpa only [BC.TypeDecl.fieldTypesExists, BC.Constructor.types, List.getElem_map] using
      hfld T_d hT k hk (by
        simpa only [BC.TypeDecl.length_fieldTypesExists, BC.Constructor.types,
          List.length_map] using hk')

/-! ### The dispatch's test and the producer -/

/-- Proof-only (round m396B): **a RAISE-DR at a nested fold of the binding** (`root`, binding `i`):
    the walk anchor `K` at the folded spine `Q` (no fold anchor) holds in its field `k`, at the
    structural path `R`, a folded `K₁` (no fold anchor); `K₁`'s header raised `τs₁ ↦ τs₁'`
    (`BC.HdrRaise_m396B`, the lifetime arguments kept, valid) re-checks in `K`'s field typing
    (`hreb`: the field with the raised header at `R` is still below `K`'s field type); `K₁`'s field
    `k₁`, typed against the RAISED field types, crosses along the structural path `Q₁` a mutable
    borrow related to the raised field type only by Subtype-MutableBorrow-Dead-Right
    (`BC.SubtypeTF.DeadRightAlong`, at `K₁`'s index); and the walk gate selects no mutable borrow
    crossed on the way (`R ++ field k₁ :: Q₁`), so the step's crossing fact is vacuous. Crate KD3C
    (`reports/bc3-wC-m383.md` cp. 3): `K = kk`, `R = []`, `K₁ = k`, `τs₁ = [T] ↦ [T']`, `Q₁ = [deref]`
    (the trigger `M` itself), no borrow crossed. -/
def Env.RaiseDRSomewhereT_m396B (D : BC.DeclCtx) (Δ : TyVarCtx) (Γ : BC.LftCtx)
    (Tr : Nat → Lifetime → Prop) (Ω : Env) (i : Nat) (root : Value) : Prop :=
  ∃ (Q : PathElems) (T : String) (n : Nat) (αs : List (Option Lifetime)) (θ₀ : BC.Ty)
    (τs : List BC.Ty) (vs : List Value) (ηs : List Lifetime) (φ : Bool) (k : Nat)
    (hk : k < vs.length) (R : PathElems) (T₁ : String) (n₁ : Nat)
    (αs₁ : List (Option Lifetime)) (θ₁ : BC.Ty) (τs₁ τs₁' : List BC.Ty) (vs₁ : List Value)
    (ηs₁ : List Lifetime) (φ₁ : Bool) (k₁ : Nat) (hk₁ : k₁ < vs₁.length) (Q₁ : PathElems)
    (T₁_d : BC.TypeDecl) (_ : D.HasTypeDecl T₁ T₁_d)
    (hk₁' : k₁ < (T₁_d.fieldTypesExists n₁ αs₁ τs₁' (ηs₁.map some)).length),
    root.FoldedSpineAlong Q ∧ Read root Q (.adt T n false (some (αs, θ₀)) τs vs ηs none φ) ∧
    vs[k].StructAlong R ∧
    Read vs[k] R (.adt T₁ n₁ false (some (αs₁, θ₁)) τs₁ vs₁ ηs₁ none φ₁) ∧
    BC.HdrRaise_m396B D Δ.toBC (Env.hctx Γ Ω) T₁_d τs₁ τs₁' ∧
    (∀ τ ∈ τs₁', τ.ValidLifetimes (Env.hctx Γ Ω)) ∧
    (∀ σ', BC.Ty.ReplaceAt vs[k].toBC (PathElems.toBCS R)
        (.adt T₁ (αs₁.map BC.LftVar.ofOpt) τs₁) (.adt T₁ (αs₁.map BC.LftVar.ofOpt) τs₁') σ' →
      ∀ T_d, D.HasTypeDecl T T_d →
        ∀ (hk' : k < (T_d.fieldTypesExists n αs τs (ηs.map some)).length),
          BC.Subtype D Δ.toBC (Env.hctx Γ Ω) (Value.alphaAt (Env.hctx Γ Ω) ∅ root Q) σ'
            (T_d.fieldTypesExists n αs τs (ηs.map some))[k]) ∧
    vs₁[k₁].StructAlong Q₁ ∧
    BC.SubtypeTF.DeadRightAlong D Δ.toBC (Env.hctx Γ Ω)
      (Value.alphaAt (Env.hctx Γ Ω) (Value.alphaAt (Env.hctx Γ Ω) ∅ root Q) vs[k] R)
      vs₁[k₁].toBC (T₁_d.fieldTypesExists n₁ αs₁ τs₁' (ηs₁.map some))[k₁]
      (PathElems.toBCS Q₁) ∧
    (∀ (P₁ P₂ : PathElems) (ℓ : LoanId) (α₀ : Lifetime) (α : Option Lifetime)
      (τ_p_0 τ_p : BC.Ty) (w : Value), R ++ .field k₁ :: Q₁ = P₁ ++ .deref :: P₂ →
      Read vs[k] P₁ (.mutBorrow ℓ α₀ α τ_p_0 τ_p w) → ¬ Env.WalkGate D Γ Tr Ω i root Q α₀ α)

/-- The view of a folded ADT with a header. -/
theorem Value.toBC_adtF_m396B {T : String} {n : Nat} {αs : List (Option Lifetime)} {θ : BC.Ty}
    {τs : List BC.Ty} {vs : List Value} {ηs : List Lifetime} {ζ : Option Lifetime} {φ : Bool} :
    (Value.adt T n false (some (αs, θ)) τs vs ηs ζ φ).toBC =
      .adt T (αs.map BC.LftVar.ofOpt) τs := by
  simp only [Value.toBC]
  exact adtCoe_m396B T αs τs

/-- **The producer of RAISE-DR** (round m396B): at a current-frame binding, the test
    `Env.RaiseDRSomewhereT_m396B` gives a RAISE-DR step (`Value.RaiseDR_m385I.leafDR` at the nested
    fold under the anchor). The leaf is LLBCα Subtype-MutableBorrow-Dead-Right at the first crossing
    of the raised field typing (`BC.SubtypeTF.DeadRightAlong.first_fdr`; the crossed borrow's
    forgettability from BC's Dead-Right premise, `Forgettable.of_toBC`), the new nested field
    re-checks by the rebuild above the crossing against the RAISED field type, the other fields by
    `BC.HdrRaise_m396B.fieldSub`, the raised nested fold is well formed
    (`Value.foldedRetarget_m396B` then `Value.WellFormed.replaceFoldedField`), the anchor's field
    re-checks by `hreb`, and no selected borrow is crossed. Round m471B (`reports/bc3-wB-m471.md`):
    the step keeps the trigger cover — it is located at its anchor and chain
    (`Env.memberBack_anchor_m471B`), and a failing subject crossed there would be a selected borrow
    crossed on the raise path, which the test excludes (`Env.CrossSafe_m471B`); `hHA` carries the
    hidden lifetimes and the anchor pairs across the step. -/
theorem Env.PostWalkStepRD_m385I.of_raiseDRT_m396B {Δ : TyVarCtx} {Γ : BC.LftCtx} {Ω : Env}
    {Tr : Nat → Lifetime → Prop} (hc : Env.SimInvariantCore D Δ Γ Ω) {i : Nat} {x : String}
    {root : Value} (hb : Ω.bindings[i]? = some (.named x, root))
    (hcur : i < Ω.curFrame.bindings.length)
    (hT : Env.RaiseDRSomewhereT_m396B D Δ Γ Tr Ω i root)
    (hHA : ∀ Ω', Env.PostWalkStepRD_m385I D Δ Γ Tr Ω Ω' →
      Ω'.hidden = Ω.hidden ∧ Ω'.anchors = Ω.anchors) :
    ∃ Ω', Env.PostWalkStepRD_m385I D Δ Γ Tr Ω Ω' ∧
      (Env.TrigCov_m466B D Δ Γ Ω → Env.TrigCov_m466B D Δ Γ Ω') := by
  obtain ⟨Q, T, n, αs, θ₀, τs, vs, ηs, φ, k, hk, R, T₁, n₁, αs₁, θ₁, τs₁, τs₁', vs₁, ηs₁, φ₁,
    k₁, hk₁, Q₁, T₁_d, hT₁, hk₁', hQ, hrK, hR, hrK₁, hhr, hvτ', hreb, hQ₁, hdr, hsel⟩ := hT
  have hcons : Env.consAnonList [] Ω = Ω := by simp [Env.consAnonList]
  have hwf : Env.WellFormedAndLive D Δ Γ Ω := hcons ▸ hc.core.wellFormedAndLive
  have hhw : Env.HiddenWf Γ Ω := hc.hiddenWf
  have hD : D.WellFormed := hwf.declsWf
  have hmem : (BC.Binder.named x, root) ∈ Ω.bindings := List.mem_of_getElem? hb
  have hl : Ω.lookup i = some root := by simp [Env.lookup, hb]
  set Γh := Env.hctx Γ Ω
  set ΑK := Value.alphaAt Γh ∅ root Q
  set Α₁ := Value.alphaAt Γh ΑK vs[k] R
  -- the anchor and the nested fold
  have hwfK := Value.WellFormed.read_at_spine hrK (hwf.bindingsWf _ hmem) hQ
  have hwfk : vs[k].WellFormed D Δ Γh ΑK := (hwfK.foldedField hk).1
  have hKR : (Value.adt T n false (some (αs, θ₀)) τs vs ηs none φ).FoldedSpineAlong
      (.field k :: R) :=
    ⟨vs[k], List.getElem?_eq_getElem hk, Value.StructAlong.foldedSpine R hR⟩
  have hwfK₁ := Value.WellFormed.read_at_spine
    (Read.cons_iff.mpr ⟨vs[k], by simp [Value.childAt, hk], hrK₁⟩) hwfK hKR
  simp only [Value.alphaAt, List.getElem?_eq_getElem hk] at hwfK₁
  change (Value.adt T₁ n₁ false (some (αs₁, θ₁)) τs₁ vs₁ ηs₁ none φ₁).WellFormed D Δ Γh Α₁
    at hwfK₁
  have hrAK₁ : Read root (Q ++ .field k :: R) (.adt T₁ n₁ false (some (αs₁, θ₁)) τs₁ vs₁ ηs₁ none φ₁) :=
    hrK.append (.fieldAdt rfl (List.getElem?_eq_getElem hk) rfl hrK₁)
  have halK₁ : (Value.adt T₁ n₁ false (some (αs₁, θ₁)) τs₁ vs₁ ηs₁ none φ₁).AllValidLifetimes Γh :=
    (hwf.allLive_read_hctx (EnvRead.base (π := ⟨i, []⟩) hl (.base rfl rfl))).read hrAK₁
  have hwfK₁₀ := hwfK₁
  obtain ⟨T₁_d', hT₁', -, -, hτs₁, -, -, -, hlen₁, -, hty₁, hvs₁, hτwf₁⟩ := hwfK₁₀
  cases hT₁.unique hT₁'
  simp only [Bool.false_eq_true, if_false, Option.map_some, Option.getD_some] at hlen₁ hty₁
  -- the header raise
  obtain ⟨hlenτ, hτv, hcallv, hwτ'⟩ := hhr
  have hwτ₁ : ∀ j (hj : j < τs₁.length), BC.Ty.WellFormed D Δ.toBC τs₁[j] :=
    fun j hj => hτwf₁ _ (List.getElem_mem hj)
  have hwτ₁' : ∀ τ ∈ τs₁', BC.Ty.WellFormed D Δ.toBC τ := by
    intro v hv
    obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.mp hv
    exact hwτ' j hj
  have hhdr : ∀ Α', BC.Subtype D Δ.toBC Γh Α' (.adt T₁ (αs₁.map BC.LftVar.ofOpt) τs₁)
      (.adt T₁ (αs₁.map BC.LftVar.ofOpt) τs₁') :=
    fun Α' => BC.HdrRaise_m396B.subtype ⟨hlenτ, hτv, hcallv, hwτ'⟩ hT₁ hwτ₁ Α'
  have hcmp : ∀ j (hj : j < τs₁.length) (hj' : j < τs₁'.length), BC.Compat D τs₁[j] τs₁'[j] :=
    BC.HdrRaise_m396B.compat ⟨hlenτ, hτv, hcallv, hwτ'⟩ hD hwτ₁
  have hfs := BC.HdrRaise_m396B.fieldSub ⟨hlenτ, hτv, hcallv, hwτ'⟩ hD hT₁ hτs₁ hτwf₁ (αs := αs₁)
    n₁ (ηs₁.map some) Α₁
  have hfld : ∀ T_d, D.HasTypeDecl T₁ T_d → ∀ j (hj : j < vs₁.length)
      (hj' : j < (T_d.fieldTypesExists n₁ αs₁ τs₁' (ηs₁.map some)).length),
      BC.Subtype D Δ.toBC (Γh.killOpt none) Α₁ vs₁[j].toBC
        (T_d.fieldTypesExists n₁ αs₁ τs₁' (ηs₁.map some))[j] := by
    intro T_d hT' j hj hj'
    cases hT₁.unique hT'
    have hjo : j < (T₁_d.fieldTypesExists n₁ αs₁ τs₁ (ηs₁.map some)).length := hlen₁ ▸ hj
    exact BC.SubtypeM.trans (hty₁ trivial j hj hjo) (hfs j hjo hj')
  obtain ⟨hwfK₁r, -⟩ := Value.foldedRetarget_m396B hD hwfK₁ hlenτ (fun j hj => hcmp j hj _)
    hhdr hwτ₁' hfld
  -- the crossing in the raised field typing
  have hwfk₁ : vs₁[k₁].WellFormed D Δ Γh Α₁ := (hwfK₁.foldedField hk₁).1
  have hfwf : vs₁[k₁].toBC.WellFormed D Δ.toBC := (hwfk₁.weak hD).toBCWF
  have hsub₁ : BC.Subtype D Δ.toBC Γh Α₁ vs₁[k₁].toBC
      (T₁_d.fieldTypesExists n₁ αs₁ τs₁' (ηs₁.map some))[k₁] := hfld T₁_d hT₁ k₁ hk₁ hk₁'
  have hτkwf : (T₁_d.fieldTypesExists n₁ αs₁ τs₁' (ηs₁.map some))[k₁].WellFormed D Δ.toBC :=
    BC.TypeDecl.fieldTypesExists_wellFormed_of_args hD hT₁ (hlenτ ▸ hτs₁).symm hwτ₁' k₁ hk₁'
  obtain ⟨Q₁b, Q₂b, α, β, τ_p, τ_c, τ'_p, τ'_c, hQe, hσ₁, hτ₁, hodr, hfB, hcomp, hrebL⟩ :=
    BC.SubtypeTF.DeadRightAlong.first_fdr hfwf (hsub₁.toTransFree hD hfwf) hdr
  obtain ⟨P₁, P₂, ℓ, α₀, α', τ_p_0, τ_p', w, rfl, rfl, hrC⟩ := hQ₁.mutBorrow_of_toBC_drr hQe hσ₁
  have hP₁ : vs₁[k₁].StructAlong P₁ := Value.StructAlong.prefix_fdr hQ₁ hrC
  have hCto : (Value.mutBorrow ℓ α₀ α' τ_p_0 τ_p' w).toBC = .mutBorrow α τ_p τ_c :=
    (Read.structAt_toBC hrC hP₁).det hσ₁
  -- the crossed borrow's well-formedness, validity, hidden liveness and anchors
  have hK₁sp : (Value.adt T₁ n₁ false (some (αs₁, θ₁)) τs₁ vs₁ ηs₁ none φ₁).FoldedSpineAlong
      (.field k₁ :: P₁) :=
    ⟨vs₁[k₁], List.getElem?_eq_getElem hk₁, Value.StructAlong.foldedSpine P₁ hP₁⟩
  have hnwf := Value.WellFormed.read_at_spine
    (Read.cons_iff.mpr ⟨vs₁[k₁], by simp [Value.childAt, hk₁], hrC⟩) hwfK₁ hK₁sp
  simp only [Value.alphaAt, List.getElem?_eq_getElem hk₁] at hnwf
  have hrAll : Read root (Q ++ .field k :: (R ++ .field k₁ :: P₁))
      (.mutBorrow ℓ α₀ α' τ_p_0 τ_p' w) :=
    hrK.append (.fieldAdt rfl (List.getElem?_eq_getElem hk) rfl
      (hrK₁.append (.fieldAdt rfl (List.getElem?_eq_getElem hk₁) rfl hrC)))
  have hEN : EnvRead Ω ⟨i, Q ++ .field k :: (R ++ .field k₁ :: P₁)⟩
      (.mutBorrow ℓ α₀ α' τ_p_0 τ_p' w) := .base hl hrAll
  have halN : (Value.mutBorrow ℓ α₀ α' τ_p_0 τ_p' w).AllValidLifetimes Γh :=
    (hwf.allLive_read_hctx (EnvRead.base (π := ⟨i, []⟩) hl (.base rfl rfl))).read hrAll
  have hHLN : (Value.mutBorrow ℓ α₀ α' τ_p_0 τ_p' w).HiddenLive Γh := fun η hη =>
    (Env.hctx_live_mem_iff Γ Ω η).mpr (.inr (hEN.hidden_subset η hη))
  have hbot : PathElem.bot ∉ Q ++ .field k :: (R ++ .field k₁ :: P₁) := by
    simp only [List.mem_append, List.mem_cons, reduceCtorEq, false_or, not_or]
    exact ⟨hQ.var_bot_not_mem.2, (Value.StructAlong.foldedSpine R hR).var_bot_not_mem.2,
      (Value.StructAlong.foldedSpine P₁ hP₁).var_bot_not_mem.2⟩
  have hancN : (Value.mutBorrow ℓ α₀ α' τ_p_0 τ_p' w).AnchorsDead Γh :=
    Read.anchorsDead_of_binding hhw hmem hrAll hbot
  -- the forgettability, at the LLBCα index
  have hret := Value.alphaS_retarget (Γ := Γh) (Α' := Α₁) (f := vs₁[k₁]) P₁ hwfk₁ hP₁
    (fun β hβ => .inr ⟨β, hβ, .reflOld rfl⟩)
  have hfB' : BC.Forgettable D Δ.toBC Γh (Value.alphaAt Γh Α₁ vs₁[k₁] P₁) false
      (Value.mutBorrow ℓ α₀ α' τ_p_0 τ_p' w).toBC := hCto ▸ hfB.change_alpha hret
  have hforg := Forgettable.of_toBC hD hnwf halN rfl hfB' hHLN hancN
  -- the target node (in the RAISED field type)
  have hwτT := hτ₁.wellFormed hτkwf
  obtain ⟨hpc, hwp, hwc, -⟩ := BC.Ty.WellFormed.mutBorrow_iff.mp hwτT
  obtain ⟨hαs₁, -, -, -, -⟩ := halK₁
  have hηs₁ : ∀ γ ∈ ηs₁.map some, BC.LftLiveOpt Γh γ := by
    intro γ hγ
    obtain ⟨η, hη, rfl⟩ := List.mem_map.mp hγ
    exact (Env.hctx_live_mem_iff _ Ω η).mpr
      (.inr ((EnvRead.base (π := ⟨i, Q ++ .field k :: R⟩) hl hrAK₁).hidden_subset η
        (by simp [Value.hidden, hη])))
  have hτf := BC.TypeDecl.fieldTypesExists_allLive hαs₁ hvτ' n₁ (fun γ hγ => (hηs₁ γ hγ).valid)
    (List.getElem_mem hk₁')
  obtain ⟨hβv, hτ'pv, hτ'cv⟩ := BC.Ty.ValidLifetimes_mutBorrow.mp (hτ₁.allValid_wvs hτf)
  have hcompT : CompatType D (.mutBorrow ℓ α₀ α' τ_p_0 τ_p' w) (.mutBorrow β τ'_p τ'_c) := by
    unfold CompatType
    rw [hCto]
    exact hcomp
  -- the leaf
  have hxwf : (Value.deadMutBorrow β τ'_p τ'_p τ'_c τ'_c
      (some (.mutBorrow ℓ α₀ α' τ_p_0 τ_p' w))).WellFormed D Δ Γh
      (Value.alphaAt Γh Α₁ vs₁[k₁] P₁) := by
    unfold Value.WellFormed
    exact ⟨hpc, hodr.1, hwp, hwc, .reflOld rfl, .refl, hwc, hforg, hcompT, hnwf⟩
  have hleaf : ∀ Λ, Subtype D Δ Γh (Value.alphaAt Γh Α₁ vs₁[k₁] P₁) Λ
      (.mutBorrow ℓ α₀ α' τ_p_0 τ_p' w)
      (.deadMutBorrow β τ'_p τ'_p τ'_c τ'_c (some (.mutBorrow ℓ α₀ α' τ_p_0 τ_p' w))) :=
    fun _ => .mutBorrowDeadRight rfl hodr.1 (.refl rfl) hforg hpc hcompT
  have hval : (Value.deadMutBorrow β τ'_p τ'_p τ'_c τ'_c
      (some (.mutBorrow ℓ α₀ α' τ_p_0 τ_p' w))).AllValidLifetimes Γh :=
    ⟨BC.LftValidV_ofOpt.mp (by simpa only [BC.LftVar.monadLift_eq_ofOpt] using hβv), hτ'pv,
      hτ'pv, hτ'cv, hτ'cv, halN⟩
  obtain ⟨f₁', hwP⟩ := read_write_exists hrC (.deadMutBorrow β τ'_p τ'_p τ'_c τ'_c
    (some (.mutBorrow ℓ α₀ α' τ_p_0 τ_p' w)))
  have hrep := Write.toBC_replaceAt_struct P₁ hP₁ hrC hwP
  rw [hCto] at hrep
  have hre₁ : BC.Subtype D Δ.toBC Γh Α₁ f₁'.toBC
      (T₁_d.fieldTypesExists n₁ αs₁ τs₁' (ηs₁.map some))[k₁] :=
    (hrebL _ _ hrep (.refl (by simp [Value.toBC]))).toSubtype
  -- the raised nested fold, its field rewritten
  have hrf₁ : EnvRead Ω ⟨i, (Q ++ .field k :: R) ++ [.field k₁]⟩ vs₁[k₁] :=
    EnvRead.append (EnvRead.base (π := ⟨i, Q ++ .field k :: R⟩) hl hrAK₁)
      (Read.cons_iff.mpr ⟨vs₁[k₁], by simp [Value.childAt, hk₁], .base rfl rfl⟩)
  have hHLf₁ : vs₁[k₁].HiddenLive Γh := fun η hη =>
    (Env.hctx_live_mem_iff Γ Ω η).mpr (.inr (hrf₁.hidden_subset η hη))
  have hsubf₁ : ∀ Λ', vs₁[k₁].loanSet ⊆ Λ' → Subtype D Δ Γh Α₁ Λ' vs₁[k₁] f₁' := fun Λ' hΛ' =>
    Subtype.write_spine hD P₁ (Value.StructAlong.loanSpine (act := false) P₁ hP₁)
      (fun h => by cases h) hwfk₁ hrC hwP hΛ' fun Λ'' _ => hleaf Λ''
  have hwff₁' : f₁'.WellFormed D Δ Γh Α₁ :=
    hwP.wellFormed_strict hwfk₁ (hwfk₁.subtype (hHL := hHLf₁) hD (hsubf₁ _ subset_rfl)) hxwf
  obtain ⟨-, hfield₁r⟩ := hwfK₁r.foldedField hk₁
  obtain ⟨hwfK₁', -⟩ := Value.WellFormed.replaceFoldedField (Λ := vs₁[k₁].loanSet) hwfK₁r hk₁
    (fun T_d hT' hk'' => by
      cases hT₁.unique hT'
      exact ⟨.trans (BC.Compat.symm
        (Subtype.weak_compat (hsubf₁ _ subset_rfl) hD (hwfk₁.weak hD)).2)
        (hfield₁r T₁_d hT₁ hk'').1, hre₁⟩) hwff₁' hsubf₁
  have hRD : Value.RaiseDR_m385I D Δ Γh Α₁
      (.adt T₁ n₁ false (some (αs₁, θ₁)) τs₁ vs₁ ηs₁ none φ₁)
      (.adt T₁ n₁ false (some (αs₁, θ₁)) τs₁' (vs₁.set k₁ f₁') ηs₁ none φ₁)
      (.field k₁ :: P₁) (.mutBorrow ℓ α₀ α' τ_p_0 τ_p' w) :=
    .leafDR hk₁ (hhdr ∅) hcmp hvτ' hwfK₁ (Value.StructAlong.loanSpine P₁ hP₁) hrC hwP
      (fun Λ => hleaf Λ) hval hwfK₁'
      ⟨[], ℓ, α₀, α', τ_p_0, τ_p', w, .base rfl rfl, by simp, Value.NoVmlAlong.nil⟩
  -- the anchor
  obtain ⟨f', hwR⟩ := read_write_exists hrK₁
    (.adt T₁ n₁ false (some (αs₁, θ₁)) τs₁' (vs₁.set k₁ f₁') ηs₁ none φ₁)
  obtain ⟨out, hwK⟩ := read_write_exists hrK
    (.adt T n false (some (αs, θ₀)) τs (vs.set k f') ηs none φ)
  have hrf : EnvRead Ω ⟨i, Q ++ [.field k]⟩ vs[k] :=
    EnvRead.append (EnvRead.base (π := ⟨i, Q⟩) hl hrK)
      (Read.cons_iff.mpr ⟨vs[k], by simp [Value.childAt, hk], .base rfl rfl⟩)
  have hHLf : vs[k].HiddenLive Γh := fun η hη =>
    (Env.hctx_live_mem_iff Γ Ω η).mpr (.inr (hrf.hidden_subset η hη))
  have hsubf : ∀ Λ', vs[k].loanSet ⊆ Λ' → Subtype D Δ Γh ΑK Λ' vs[k] f' := fun Λ' hΛ' =>
    Subtype.write_spine hD R (Value.StructAlong.loanSpine (act := false) R hR)
      (fun h => by cases h) hwfk hrK₁ hwR hΛ' fun Λ'' hΛ'' =>
        hRD.subtype hD Λ'' ((Read.loanSet_subset hrK₁).trans (hΛ'.trans hΛ''))
  have hwff' : f'.WellFormed D Δ Γh ΑK :=
    hwR.wellFormed_strict hwfk (hwfk.subtype (hHL := hHLf) hD (hsubf _ subset_rfl)) hwfK₁'
  have hrepR := Write.toBC_replaceAt_struct R hR hrK₁ hwR
  rw [Value.toBC_adtF_m396B, Value.toBC_adtF_m396B] at hrepR
  obtain ⟨-, hfield⟩ := hwfK.foldedField hk
  obtain ⟨hwfK', -⟩ := Value.WellFormed.replaceFoldedField (Λ := vs[k].loanSet) hwfK hk
    (fun T_d hT' hk'' => ⟨.trans (BC.Compat.symm
        (Subtype.weak_compat (hsubf _ subset_rfl) hD (hwfk.weak hD)).2)
        (hfield T_d hT' hk'').1, hreb _ hrepR T_d hT' hk''⟩) hwff' hsubf
  -- the crossing fact: no crossed borrow is selected
  have hcr : Value.WalkCrossTracked D Δ Γh (Env.WalkGate D Γ Tr Ω i root Q)
      (.adt T n false (some (αs, θ₀)) τs vs ηs none φ)
      (.adt T n false (some (αs, θ₀)) τs (vs.set k f') ηs none φ)
      (.field k :: (R ++ .field k₁ :: P₁)) := by
    intro X₁ X₂ ℓ' β₀ β' σp0 σp w₁ w₁' hPe hr₁ _ hS
    cases X₁ with
    | nil => cases hPe
    | cons e X =>
        simp only [List.cons_append, List.cons.injEq] at hPe
        obtain ⟨rfl, hPe⟩ := hPe
        obtain ⟨c, hc', hcr'⟩ := Read.cons_iff.mp hr₁
        simp only [Value.childAt, List.getElem?_eq_getElem hk, Option.some.injEq] at hc'
        subst hc'
        refine absurd hS (hsel X (X₂ ++ .deref :: P₂) ℓ' β₀ β' σp0 σp w₁ ?_ hcr')
        have he : R ++ .field k₁ :: (P₁ ++ .deref :: P₂) =
            (R ++ .field k₁ :: P₁) ++ .deref :: P₂ := by simp
        rw [he, hPe]
        simp
  have halK : (Value.adt T n false (some (αs, θ₀)) τs vs ηs none φ).AllValidLifetimes Γh :=
    (hwf.allLive_read_hctx (EnvRead.base (π := ⟨i, []⟩) hl (.base rfl rfl))).read hrK
  have hstep := Env.PostWalkStepRD_m385I.of_field_m428B hk hcr hb hQ hrK hwK hwfK hwfK'
    (Value.StructAlong.loanSpine R hR) hrK₁ hRD hwR halK.2.1 hcur
  obtain ⟨hh, ha⟩ := hHA _ hstep
  have hhid : ∀ a, a ∈ (Ω.update i out).hidden ↔ a ∈ Ω.hidden := fun a => by rw [hh]
  have hanc : ∀ p, p ∈ (Ω.update i out).anchors ↔ p ∈ Ω.anchors := fun p => by rw [ha]
  /- the step is located at its anchor and chain -/
  have hsbR := Value.subjBackR_write_m471B hwR hrK₁ (Value.StructAlong.loanSpine R hR)
    (hwfK.variantsGuarded_m638.adtField_m638 hk) hRD.subjBackR_m471B
  have hm := Env.memberBack_anchor_m471B (Pc := .field k :: (R ++ .field k₁ :: P₁)) hb hQ hrK hwK
    (by simp [Value.toBC]) Value.visibleChildAt_fold_m471B Value.visibleChildAt_fold_m471B
    (Value.subjBackR_adtField_m471B hk hsbR)
    (hcr.hx_m471B fun _ _ _ _ _ _ he => by cases he) hhid hanc
  /- a failing subject crossed there is a selected borrow crossed on the raise path -/
  have hsafe : Env.CrossSafe_m471B D Δ Γ Ω i Q (.field k :: (R ++ .field k₁ :: P₁)) := by
    intro U Y x' root' ℓ' β₀ β' σp0 σp w₁ hPc hs _ _
    obtain ⟨-, hget', hrr, -, hal, hβ₀, hβ₀p⟩ := hs
    rw [hb] at hget'
    obtain ⟨-, rfl⟩ := Prod.mk.inj (Option.some.inj hget')
    cases U with
    | nil => cases hPc
    | cons e X =>
        simp only [List.cons_append, List.cons.injEq] at hPc
        obtain ⟨rfl, hPc⟩ := hPc
        obtain ⟨K₀, hK₀, hrest⟩ := Read.split hrr
        cases hK₀.det hrK
        obtain ⟨c, hc', hcr'⟩ := Read.cons_iff.mp hrest
        simp only [Value.childAt, List.getElem?_eq_getElem hk, Option.some.injEq] at hc'
        subst hc'
        have hnh : ¬ Ω.InsideFoldedHidingChain ((⟨i, Q⟩ : Path) ++ (.field k :: X)) β₀ :=
          Value.PinnableAlong.not_ifhc_m437A (π := ⟨i, Q ++ .field k :: X⟩) hb hal
        refine absurd (Env.WalkGate.of_fks_m440B (Tr := Tr) (root := root) (α := some β') (.inl
          (Finset.mem_sdiff.mpr ⟨List.mem_toFinset.mpr hβ₀, hβ₀p⟩)) hnh)
          (hsel X (Y ++ .deref :: P₂) ℓ' β₀ (some β') σp0 σp w₁ ?_ hcr')
        have he : R ++ .field k₁ :: (P₁ ++ .deref :: P₂) =
            (R ++ .field k₁ :: P₁) ++ .deref :: P₂ := by simp
        rw [he, hPc]
        simp
  exact ⟨_, hstep, fun h => h.memberBack_m471B hm hsafe (Env.hctx_congr hhid hanc)⟩

end BorrowCheck.LLBCA
