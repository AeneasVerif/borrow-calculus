module

public import BorrowCheck.LLBC.Proofs.Sim.Reorg.EndLifetimes
public import BorrowCheck.LLBCA.Proofs.Sim.Reorg.Substitution
public import Mathlib.Data.Fintype.Sum
public import Mathlib.GroupTheory.Perm.Basic

/-!
# Reorg-RenameHidden under `toLLBC` and the weak invariant

`ρ · v` (`Value.rename`) is `ρ(v)` (`Value.substLifetimes`) except at the layout annotations
(the type of a bottom, the type arguments of a constructor application, also inside the stored
BC types), which it leaves unchanged. For a left inverse `g` of `ρ`, it is therefore `ρ(v)` with
`g` applied at the layout annotations and `ρ · (g(τ))` at the stored BC types `τ`
(`Value.layoutSubst`). Every relation below only reads the layout annotations and the stored
BC types up to compatibility, which ignores lifetimes, so it is insensitive to
`Value.layoutSubst`, and the renaming inherits the transports already proved for
`Value.substLifetimes`.
-/

@[expose] public section

namespace BorrowCheck.LLBCA

/-- The map that `Value.layoutSubst ρ g` applies to a BC type stored in a value outside the
    layout annotations: `g`, then `ρ · _` (`renameBC`). Proof-only. -/
def fixBC (ρ g : Lifetime → Lifetime) (τ : BC.Ty) : BC.Ty :=
  renameBC ρ (τ.substLifetimes g)

/-- The type arguments of an ADT value: `g` applied when they are layout annotations (the value
    is a constructor application), `fixBC ρ g` otherwise. Proof-only. -/
def layoutArgs (ρ g : Lifetime → Lifetime) :
    Bool → Option LLBCA.AdtHeader → List BC.Ty → List BC.Ty
  | true, none, τs => τs.map (BC.Ty.substLifetimes g)
  | true, some _, τs => τs.map (fixBC ρ g)
  | false, _, τs => τs.map (fixBC ρ g)

/-- `v` with `g` applied to the lifetimes of its layout annotations (the type of a bottom, the
    type arguments of a constructor application) and `fixBC ρ g` to its other stored BC types.
    Proof-only. -/
def Value.layoutSubst (ρ g : Lifetime → Lifetime) : Value → Value
  | .lit q l => .lit q l
  | .var name v => .var name (v.layoutSubst ρ g)
  | .tuple vs => .tuple (vs.map (Value.layoutSubst ρ g))
  | .mutLoan vis ℓ α₀ α τ_f τs =>
      .mutLoan vis ℓ α₀ α (fixBC ρ g τ_f) (τs.map (fixBC ρ g))
  | .mutBorrow ℓ α₀ α τ_p_0 τ_p v =>
      .mutBorrow ℓ α₀ α (fixBC ρ g τ_p_0) (fixBC ρ g τ_p) (v.layoutSubst ρ g)
  | .deadMutBorrow α τ_p_0 τ_p τ_c_0 τ_c none =>
      .deadMutBorrow α (fixBC ρ g τ_p_0) (fixBC ρ g τ_p) (fixBC ρ g τ_c_0) (fixBC ρ g τ_c) none
  | .deadMutBorrow α τ_p_0 τ_p τ_c_0 τ_c (some v) =>
      .deadMutBorrow α (fixBC ρ g τ_p_0) (fixBC ρ g τ_p) (fixBC ρ g τ_c_0) (fixBC ρ g τ_c)
        (some (v.layoutSubst ρ g))
  | .cyclicMutLoan vis ℓ Α_c α τ_f τs =>
      .cyclicMutLoan vis ℓ Α_c α (fixBC ρ g τ_f) (τs.map (fixBC ρ g))
  | .cyclicMutBorrow ℓ Α_c β τ_p_0 τ_p τ_c_0 τ_c v =>
      .cyclicMutBorrow ℓ Α_c β (fixBC ρ g τ_p_0) (fixBC ρ g τ_p) (fixBC ρ g τ_c_0)
        (fixBC ρ g τ_c) (v.layoutSubst ρ g)
  | .pinnedMutBorrow ℓ α₀ β_c τ_p_0 τ_p τ_c v =>
      .pinnedMutBorrow ℓ α₀ β_c (fixBC ρ g τ_p_0) (fixBC ρ g τ_p) (fixBC ρ g τ_c) (v.layoutSubst ρ g)
  | .virtualMutLoan α₀ α v τ_f τs =>
      .virtualMutLoan α₀ α (v.layoutSubst ρ g) (fixBC ρ g τ_f) (τs.map (fixBC ρ g))
  | .fakeMutLoan α v => .fakeMutLoan α (v.layoutSubst ρ g)
  | .shrLoan vis ℓ α v => .shrLoan vis ℓ α (v.layoutSubst ρ g)
  | .shrBorrow ℓ α₀ τ₀ α τ => .shrBorrow ℓ α₀ (fixBC ρ g τ₀) α (fixBC ρ g τ)
  | .deadShrBorrow α τ₀ τ none => .deadShrBorrow α (fixBC ρ g τ₀) (fixBC ρ g τ) none
  | .deadShrBorrow α τ₀ τ (some v) =>
      .deadShrBorrow α (fixBC ρ g τ₀) (fixBC ρ g τ) (some (v.layoutSubst ρ g))
  | .resBorrow res ℓ α₀ α τ_p τs β₀ β τ_f_0 τ_f =>
      .resBorrow res ℓ α₀ α (fixBC ρ g τ_p) (τs.map (fixBC ρ g)) β₀ β (fixBC ρ g τ_f_0)
        (fixBC ρ g τ_f)
  | .activatedResBorrow α τ_p β τ_f v_b =>
      .activatedResBorrow α (fixBC ρ g τ_p) β (fixBC ρ g τ_f) (v_b.layoutSubst ρ g)
  | .cyclicResBorrow ℓ Α_c β₀ β τ_f_0 τ_f τ_p τs =>
      .cyclicResBorrow ℓ Α_c β₀ β (fixBC ρ g τ_f_0) (fixBC ρ g τ_f) (fixBC ρ g τ_p)
        (τs.map (fixBC ρ g))
  | .resLoan res ℓ α₀ α τ_p v_c vis β₀ β τ_f τs =>
      .resLoan res ℓ α₀ α (fixBC ρ g τ_p) (v_c.layoutSubst ρ g) vis β₀ β (fixBC ρ g τ_f)
        (τs.map (fixBC ρ g))
  | .activatedResLoan α τ_p τ_c β τ_f v_l =>
      .activatedResLoan α (fixBC ρ g τ_p) (fixBC ρ g τ_c) β (fixBC ρ g τ_f)
        (v_l.layoutSubst ρ g)
  | .cyclicResLoan vis ℓ Α_c β₀ β τ_f τs v_c =>
      .cyclicResLoan vis ℓ Α_c β₀ β (fixBC ρ g τ_f) (τs.map (fixBC ρ g)) (v_c.layoutSubst ρ g)
  | .box v => .box (v.layoutSubst ρ g)
  | .adt T n cons αs? τs vs ηs ζ φ =>
      .adt T n cons (αs?.map fun (αs, θ₀) => (αs, fixBC ρ g θ₀)) (layoutArgs ρ g cons αs? τs)
        (vs.map (Value.layoutSubst ρ g)) ηs ζ φ
  | .variants T n τs vs V =>
      .variants T n (τs.map (BC.Ty.substLifetimes g)) (vs.map (Value.layoutSubst ρ g))
        (V.map (Option.map (List.map (fixBC ρ g))))
  | .bot none τ => .bot none (τ.substLifetimes g)
  | .bot (some v) τ => .bot (some (v.layoutSubst ρ g)) (τ.substLifetimes g)
  | .fnPtr f τs τ_fn τ_fn_0 =>
      .fnPtr f (τs.map (fixBC ρ g)) (fixBC ρ g τ_fn) (fixBC ρ g τ_fn_0)
  | .ifThenElse s b v τ_i_0 τ =>
      .ifThenElse s b (v.layoutSubst ρ g) (fixBC ρ g τ_i_0) (fixBC ρ g τ)

/-- `Value.layoutSubst` applied to every binding. Proof-only. -/
def Env.layoutSubst (ρ g : Lifetime → Lifetime) (Ω : Env) : Env :=
  { elems := Ω.elems.map (fun e =>
      match e with
      | .binding b v => .binding b (v.layoutSubst ρ g)
      | .frame => .frame)
    upConstraints := Ω.upConstraints }

private theorem substLifetimes_left_inv {ρ g : Lifetime → Lifetime} (hg : ∀ x, g (ρ x) = x)
    (τ : BC.Ty) : (τ.substLifetimes ρ).substLifetimes g = τ := by
  rw [BC.Ty.substLifetimes_comp, show g ∘ ρ = id from funext hg, BC.Ty.substLifetimes_id]

theorem fixBC_substLifetimes {ρ g : Lifetime → Lifetime} (hg : ∀ x, g (ρ x) = x)
    (τ : BC.Ty) : fixBC ρ g (τ.substLifetimes ρ) = renameBC ρ τ := by
  rw [fixBC, substLifetimes_left_inv hg]

private theorem fixBC_map_substLifetimes {ρ g : Lifetime → Lifetime} (hg : ∀ x, g (ρ x) = x)
    (τs : List BC.Ty) :
    (τs.map (BC.Ty.substLifetimes ρ)).map (fixBC ρ g) = τs.map (renameBC ρ) := by
  rw [List.map_map]
  apply List.map_congr_left
  intro τ _
  exact fixBC_substLifetimes hg τ

theorem renameBC_wellFormed {D : BC.DeclCtx} {δ : BC.TyVarCtx} (hD : D.WellFormed)
    (ρ : Lifetime → Lifetime) {τ : BC.Ty} (hw : τ.WellFormed D δ) :
    (renameBC ρ τ).WellFormed D δ :=
  BC.Ty.wellFormed_mapOptLifetimesNoLayout hD _ hw

/-- `fixBC` keeps the shape `T<α⃗₀, τ⃗₀>` of a pinned header. -/
private theorem fixBC_adt (ρ g : Lifetime → Lifetime) (T : String)
    (αs₀ : List (Option Lifetime)) (τs₀ : List BC.Ty) :
    fixBC ρ g (.adt T (αs₀.map BC.LftVar.ofOpt) τs₀) =
      .adt T ((αs₀.map fun a => (a.map g).map ρ).map BC.LftVar.ofOpt)
        (τs₀.map (fixBC ρ g)) := by
  simp only [fixBC, renameBC, BC.Ty.substLifetimes, BC.Ty.mapOptLifetimesNoLayout,
    List.map_map, Function.comp_def]
  congr 2
  funext a
  cases a with
  | none => rfl
  | some α => rfl

theorem fixBC_wellFormed {D : BC.DeclCtx} {δ : BC.TyVarCtx} (hD : D.WellFormed)
    (ρ g : Lifetime → Lifetime) {τ : BC.Ty} (hw : τ.WellFormed D δ) :
    (fixBC ρ g τ).WellFormed D δ :=
  renameBC_wellFormed hD ρ (BC.Ty.WellFormed.renameLifetimes g hw)

theorem shape_fixBC (ρ g : Lifetime → Lifetime) (τ : BC.Ty) :
    (fixBC ρ g τ).shape = τ.shape := by
  rw [fixBC, renameBC, BC.Ty.shape_mapOptLifetimesNoLayout, BC.Ty.shape_renameLifetimes]

theorem compat_fixBC {D : BC.DeclCtx} {δ : BC.TyVarCtx} (hD : D.WellFormed)
    (ρ g : Lifetime → Lifetime) {τ : BC.Ty} (hw : τ.WellFormed D δ) :
    BC.Compat D τ (fixBC ρ g τ) := by
  have hw' := fixBC_wellFormed hD ρ g hw
  exact BC.Compat.ofShapeRec hw.toL hw'.toL hw.closed hw'.closed (shape_fixBC ρ g τ).symm

/-- `fixBC` preserves compatibility of well-formed types. -/
theorem Compat.fixBC {D : BC.DeclCtx} {δ : BC.TyVarCtx} (hD : D.WellFormed)
    (ρ g : Lifetime → Lifetime) {τ τ' : BC.Ty} (hw : τ.WellFormed D δ)
    (hw' : τ'.WellFormed D δ) (h : BC.Compat D τ τ') :
    BC.Compat D (fixBC ρ g τ) (fixBC ρ g τ') :=
  ((compat_fixBC hD ρ g hw).symm.trans h).trans (compat_fixBC hD ρ g hw')

theorem eraseLifetimes_subst_fixBC (ρ g : Lifetime → Lifetime) (σ : BC.Subst)
    (τ : BC.Ty) :
    ((fixBC ρ g τ).subst σ).eraseLifetimes = (τ.subst σ).eraseLifetimes := by
  rw [fixBC, renameBC, BC.Ty.eraseLifetimes_subst_mapOptNoLayout,
    BC.Ty.eraseLifetimes_subst_substLifetimes]

/-- `ρ · v` is `ρ(v)` with the layout annotations mapped back by a left inverse `g` of `ρ`,
    and `ρ · _` applied to the other stored BC types. -/
theorem Value.rename_eq_layoutSubst {ρ g : Lifetime → Lifetime} (hg : ∀ x, g (ρ x) = x)
    (v : Value) : v.rename ρ = (v.substLifetimes ρ).layoutSubst ρ g := by
  cases v with
  | lit => simp only [Value.rename, Value.substLifetimes, Value.layoutSubst]
  | var a v =>
      simp only [Value.rename, Value.substLifetimes, Value.layoutSubst]
      rw [Value.rename_eq_layoutSubst hg v]
  | tuple vs =>
      simp only [Value.rename, Value.substLifetimes, Value.layoutSubst, List.map_map]
      congr 1
      apply List.map_congr_left
      intro u hu
      exact Value.rename_eq_layoutSubst hg u
  | deadMutBorrow _ _ _ _ _ o =>
      cases o with
      | none =>
          simp only [Value.rename, Value.substLifetimes, Value.layoutSubst,
            fixBC_substLifetimes hg]
      | some v =>
          simp only [Value.rename, Value.substLifetimes, Value.layoutSubst,
            fixBC_substLifetimes hg]
          rw [Value.rename_eq_layoutSubst hg v]
  | deadShrBorrow _ _ _ o =>
      cases o with
      | none =>
          simp only [Value.rename, Value.substLifetimes, Value.layoutSubst,
            fixBC_substLifetimes hg]
      | some v =>
          simp only [Value.rename, Value.substLifetimes, Value.layoutSubst,
            fixBC_substLifetimes hg]
          rw [Value.rename_eq_layoutSubst hg v]
  | mutLoan | cyclicMutLoan | shrBorrow | resBorrow | cyclicResBorrow | fnPtr =>
      simp only [Value.rename, Value.substLifetimes, Value.layoutSubst,
        fixBC_substLifetimes hg, fixBC_map_substLifetimes hg]
  | mutBorrow ℓ α₀ α τ_p_0 τ_p v =>
      simp only [Value.rename, Value.substLifetimes, Value.layoutSubst, fixBC_substLifetimes hg]
      rw [Value.rename_eq_layoutSubst hg v]
  | cyclicMutBorrow ℓ Α_c β τ_p_0 τ_p τ_c_0 τ_c v =>
      simp only [Value.rename, Value.substLifetimes, Value.layoutSubst, fixBC_substLifetimes hg]
      rw [Value.rename_eq_layoutSubst hg v]
  | pinnedMutBorrow ℓ α₀ β_c τ_p_0 τ_p τ_c v =>
      simp only [Value.rename, Value.substLifetimes, Value.layoutSubst, fixBC_substLifetimes hg]
      rw [Value.rename_eq_layoutSubst hg v]
  | virtualMutLoan α₀ α v τ_f τs =>
      simp only [Value.rename, Value.substLifetimes, Value.layoutSubst, fixBC_substLifetimes hg,
        fixBC_map_substLifetimes hg]
      rw [Value.rename_eq_layoutSubst hg v]
  | fakeMutLoan α v =>
      simp only [Value.rename, Value.substLifetimes, Value.layoutSubst]
      rw [Value.rename_eq_layoutSubst hg v]
  | shrLoan vis ℓ α v =>
      simp only [Value.rename, Value.substLifetimes, Value.layoutSubst]
      rw [Value.rename_eq_layoutSubst hg v]
  | activatedResBorrow α τ_p β τ_f v =>
      simp only [Value.rename, Value.substLifetimes, Value.layoutSubst, fixBC_substLifetimes hg]
      rw [Value.rename_eq_layoutSubst hg v]
  | resLoan res ℓ α₀ α τ_p v vis β₀ β τ_f τs =>
      simp only [Value.rename, Value.substLifetimes, Value.layoutSubst, fixBC_substLifetimes hg,
        fixBC_map_substLifetimes hg]
      rw [Value.rename_eq_layoutSubst hg v]
  | activatedResLoan α τ_p τ_c β τ_f v =>
      simp only [Value.rename, Value.substLifetimes, Value.layoutSubst, fixBC_substLifetimes hg]
      rw [Value.rename_eq_layoutSubst hg v]
  | cyclicResLoan vis ℓ Α_c β₀ β τ_f τs v =>
      simp only [Value.rename, Value.substLifetimes, Value.layoutSubst, fixBC_substLifetimes hg,
        fixBC_map_substLifetimes hg]
      rw [Value.rename_eq_layoutSubst hg v]
  | box v =>
      simp only [Value.rename, Value.substLifetimes, Value.layoutSubst]
      rw [Value.rename_eq_layoutSubst hg v]
  | ifThenElse s b v τ_i_0 τ =>
      simp only [Value.rename, Value.substLifetimes, Value.layoutSubst, fixBC_substLifetimes hg]
      rw [Value.rename_eq_layoutSubst hg v]
  | bot ov τ =>
      cases ov with
      | none =>
          simp only [Value.rename, Value.substLifetimes, Value.layoutSubst,
            substLifetimes_left_inv hg]
      | some v =>
          simp only [Value.rename, Value.substLifetimes, Value.layoutSubst,
            substLifetimes_left_inv hg]
          rw [Value.rename_eq_layoutSubst hg v]
  | adt T n cons αs? τs vs ηs ζ φ =>
      have hvs : vs.map (Value.rename ρ) =
          (vs.map (Value.substLifetimes ρ)).map (Value.layoutSubst ρ g) := by
        rw [List.map_map]
        apply List.map_congr_left
        intro u hu
        exact Value.rename_eq_layoutSubst hg u
      cases cons with
      | true =>
          cases αs? with
          | none =>
              simp only [Value.rename, Value.substLifetimes, Value.layoutSubst, layoutArgs,
                Option.map_none, List.map_map, Function.comp_def, substLifetimes_left_inv hg,
                List.map_id', hvs]
          | some αs =>
              simp only [Value.rename, Value.substLifetimes, Value.layoutSubst, layoutArgs,
                Option.map_some, hvs, fixBC_map_substLifetimes hg, fixBC_substLifetimes hg]
      | false =>
          simp only [Value.rename, Value.substLifetimes, Value.layoutSubst, layoutArgs, hvs,
            fixBC_map_substLifetimes hg, Option.map_map, Function.comp_def,
            fixBC_substLifetimes hg]
  | variants T n τs vs V =>
      have hvs : vs.map (Value.rename ρ) =
          (vs.map (Value.substLifetimes ρ)).map (Value.layoutSubst ρ g) := by
        rw [List.map_map]
        apply List.map_congr_left
        intro u hu
        exact Value.rename_eq_layoutSubst hg u
      have hτs : (τs.map (BC.Ty.substLifetimes ρ)).map (BC.Ty.substLifetimes g) = τs := by
        simp only [List.map_map, Function.comp_def, substLifetimes_left_inv hg, List.map_id']
      simp only [Value.rename, Value.substLifetimes, Value.layoutSubst, hτs, hvs,
        Value.variants.injEq, true_and, List.map_map]
      apply List.map_congr_left
      intro o _
      cases o with
      | none => rfl
      | some υs =>
          simp only [Function.comp_apply, Option.map_some, fixBC_map_substLifetimes hg]
termination_by sizeOf v

theorem Env.rename_eq_layoutSubst {ρ g : Lifetime → Lifetime} (hg : ∀ x, g (ρ x) = x)
    (Ω : Env) : Ω.rename ρ = (Ω.substLifetimes ρ).layoutSubst ρ g := by
  obtain ⟨es, U⟩ := Ω
  simp only [Env.rename, Env.substLifetimes, Env.layoutSubst, List.map_map, Env.mk.injEq, and_true]
  apply List.map_congr_left
  intro e _
  cases e with
  | frame => rfl
  | binding b v =>
      simp only [Function.comp_apply]
      rw [Value.rename_eq_layoutSubst hg v]

theorem Value.childAt_layoutSubst (ρ g : Lifetime → Lifetime) (v : Value) (e : PathElem) :
    (v.layoutSubst ρ g).childAt e = (v.childAt e).map (Value.layoutSubst ρ g) := by
  cases v with
  | deadMutBorrow _ _ _ _ _ o =>
      cases o with
      | none => simp [Value.layoutSubst, Value.childAt]
      | some v =>
          cases e with
          | var | deref | bot | cycle | field | loan | ifThenElse =>
              simp [Value.layoutSubst, Value.childAt]
  | deadShrBorrow _ _ _ o =>
      cases o with
      | none => simp [Value.layoutSubst, Value.childAt]
      | some v =>
          cases e with
          | var | deref | bot | cycle | field | loan | ifThenElse =>
              simp [Value.layoutSubst, Value.childAt]
  | lit | mutLoan | cyclicMutLoan | shrBorrow | resBorrow | cyclicResBorrow | fnPtr =>
      cases e with
      | var | deref | bot | cycle | field | loan | ifThenElse =>
          simp [Value.layoutSubst, Value.childAt]
  | var | mutBorrow | cyclicMutBorrow | pinnedMutBorrow | virtualMutLoan | fakeMutLoan | shrLoan | box
  | activatedResBorrow | resLoan | activatedResLoan | cyclicResLoan | ifThenElse =>
      cases e with
      | var | deref | bot | cycle | field | loan | ifThenElse =>
          simp [Value.layoutSubst, Value.childAt]
  | bot ov τ =>
      cases ov with
      | none => simp [Value.layoutSubst, Value.childAt]
      | some v =>
          cases e with
          | var | deref | bot | cycle | field | loan | ifThenElse =>
              simp [Value.layoutSubst, Value.childAt]
  | tuple vs =>
      cases e with
      | var | deref | bot | cycle | loan | ifThenElse => simp [Value.layoutSubst, Value.childAt]
      | field i => simp [Value.layoutSubst, Value.childAt, List.getElem?_map]
  | adt T n cons αs ts vs =>
      cases e with
      | var | deref | bot | cycle | loan | ifThenElse => simp [Value.layoutSubst, Value.childAt]
      | field i => simp [Value.layoutSubst, Value.childAt, List.getElem?_map]
  | variants T n ts vs V =>
      cases e with
      | var | deref | bot | cycle | loan | ifThenElse => simp [Value.layoutSubst, Value.childAt]
      | field i => simp [Value.layoutSubst, Value.childAt, List.getElem?_map]

theorem Read.layoutSubst (ρ g : Lifetime → Lifetime) {v u : Value} {P : PathElems}
    (hr : Read v P u) : Read (v.layoutSubst ρ g) P (u.layoutSubst ρ g) := by
  induction P generalizing v with
  | nil =>
      have he := hr.det (.base rfl rfl)
      subst u
      exact .base rfl rfl
  | cons e P ih =>
      obtain ⟨c, hc, hrest⟩ := Read.cons_iff.mp hr
      exact Read.cons_iff.mpr ⟨c.layoutSubst ρ g, by rw [Value.childAt_layoutSubst, hc]; rfl,
        ih hrest⟩

theorem Read.layoutSubst_inv (ρ g : Lifetime → Lifetime) {v u' : Value} {P : PathElems}
    (hr : Read (v.layoutSubst ρ g) P u') : ∃ u, Read v P u ∧ u.layoutSubst ρ g = u' := by
  induction P generalizing v with
  | nil =>
      have he := hr.det (.base rfl rfl)
      exact ⟨v, .base rfl rfl, he.symm⟩
  | cons e P ih =>
      obtain ⟨child', hg, hrest⟩ := Read.cons_iff.mp hr
      rw [Value.childAt_layoutSubst] at hg
      obtain ⟨child, hchild, he⟩ := Option.map_eq_some_iff.mp hg
      subst child'
      obtain ⟨u, hu, he_u⟩ := ih hrest
      exact ⟨u, Read.cons_iff.mpr ⟨child, hchild, hu⟩, he_u⟩

theorem Env.bindings_layoutSubst (ρ g : Lifetime → Lifetime) (Ω : Env) :
    (Ω.layoutSubst ρ g).bindings = Ω.bindings.map (fun p => (p.1, p.2.layoutSubst ρ g)) := by
  obtain ⟨es, -⟩ := Ω
  induction es with
  | nil => rfl
  | cons e es ih =>
      cases e with
      | frame => simpa [Env.layoutSubst, Env.bindings] using ih
      | binding b v =>
          simpa [Env.layoutSubst, Env.bindings] using
            congrArg (List.cons (b, v.layoutSubst ρ g)) ih

theorem Env.frames_layoutSubst (ρ g : Lifetime → Lifetime) (Ω : Env) :
    (Ω.layoutSubst ρ g).frames = Ω.frames := by
  obtain ⟨es, -⟩ := Ω
  induction es with
  | nil => rfl
  | cons e es ih =>
      cases e with
      | frame => simpa [Env.layoutSubst, Env.frames] using congrArg (List.cons true) ih
      | binding b v => simpa [Env.layoutSubst, Env.frames] using congrArg (List.cons false) ih

theorem Env.lookup_layoutSubst (ρ g : Lifetime → Lifetime) (Ω : Env) (i : Nat) :
    (Ω.layoutSubst ρ g).lookup i = (Ω.lookup i).map (Value.layoutSubst ρ g) := by
  unfold Env.lookup
  rw [Env.bindings_layoutSubst]
  simp [List.getElem?_map, Function.comp_def]

theorem EnvRead.layoutSubst (ρ g : Lifetime → Lifetime) {Ω : Env} {π : Path} {v : Value}
    (h : EnvRead Ω π v) : EnvRead (Ω.layoutSubst ρ g) π (v.layoutSubst ρ g) := by
  cases h with
  | base hlook hread =>
      exact .base (by rw [Env.lookup_layoutSubst, hlook]; rfl) (Read.layoutSubst ρ g hread)

theorem EnvRead.layoutSubst_inv (ρ g : Lifetime → Lifetime) {Ω : Env} {π : Path} {v' : Value}
    (h : EnvRead (Ω.layoutSubst ρ g) π v') : ∃ v, EnvRead Ω π v ∧ v.layoutSubst ρ g = v' := by
  cases h with
  | base hlook hread =>
      rw [Env.lookup_layoutSubst] at hlook
      obtain ⟨r, hr, rfl⟩ := Option.map_eq_some_iff.mp hlook
      obtain ⟨u, hu, rfl⟩ := Read.layoutSubst_inv ρ g hread
      exact ⟨u, .base hr hu, rfl⟩

theorem Value.layoutSubst_eq_mutLoan {ρ g : Lifetime → Lifetime} {v : Value}
    {vis : Bool} {ℓ : LoanId} {α₀ α : Lifetime} {τ_f : BC.Ty} {τs : List BC.Ty}
    (h : v.layoutSubst ρ g = .mutLoan vis ℓ α₀ α τ_f τs) :
    ∃ τ_f₀ τs₀, v = .mutLoan vis ℓ α₀ α τ_f₀ τs₀ ∧
      fixBC ρ g τ_f₀ = τ_f ∧ τs₀.map (fixBC ρ g) = τs := by
  cases v with
  | mutLoan =>
      simp only [Value.layoutSubst, Value.mutLoan.injEq] at h
      obtain ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩ := h
      exact ⟨_, _, rfl, rfl, rfl⟩
  | bot ov τ =>
      cases ov with
      | none => simp [Value.layoutSubst] at h
      | some => simp [Value.layoutSubst] at h
  | deadMutBorrow _ _ _ _ _ o =>
      cases o with
      | none => simp [Value.layoutSubst] at h
      | some => simp [Value.layoutSubst] at h
  | deadShrBorrow _ _ _ o =>
      cases o with
      | none => simp [Value.layoutSubst] at h
      | some => simp [Value.layoutSubst] at h
  | lit | var | tuple | mutBorrow | cyclicMutLoan | cyclicMutBorrow | pinnedMutBorrow
  | virtualMutLoan | fakeMutLoan | shrLoan | shrBorrow | resBorrow | activatedResBorrow
  | cyclicResBorrow | resLoan | activatedResLoan | cyclicResLoan | box | adt | fnPtr
  | ifThenElse | variants =>
      simp [Value.layoutSubst] at h

theorem Value.layoutSubst_eq_cyclicMutLoan {ρ g : Lifetime → Lifetime} {v : Value}
    {vis : Bool} {ℓ : LoanId} {Α_c : BC.LftSet} {α : Option Lifetime} {τ_f : BC.Ty}
    {τs : List BC.Ty}
    (h : v.layoutSubst ρ g = .cyclicMutLoan vis ℓ Α_c α τ_f τs) :
    ∃ τ_f₀ τs₀, v = .cyclicMutLoan vis ℓ Α_c α τ_f₀ τs₀ ∧
      fixBC ρ g τ_f₀ = τ_f ∧ τs₀.map (fixBC ρ g) = τs := by
  cases v with
  | cyclicMutLoan =>
      simp only [Value.layoutSubst, Value.cyclicMutLoan.injEq] at h
      obtain ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩ := h
      exact ⟨_, _, rfl, rfl, rfl⟩
  | bot ov τ =>
      cases ov with
      | none => simp [Value.layoutSubst] at h
      | some => simp [Value.layoutSubst] at h
  | deadMutBorrow _ _ _ _ _ o =>
      cases o with
      | none => simp [Value.layoutSubst] at h
      | some => simp [Value.layoutSubst] at h
  | deadShrBorrow _ _ _ o =>
      cases o with
      | none => simp [Value.layoutSubst] at h
      | some => simp [Value.layoutSubst] at h
  | lit | var | tuple | mutLoan | mutBorrow | cyclicMutBorrow | pinnedMutBorrow
  | virtualMutLoan | fakeMutLoan | shrLoan | shrBorrow | resBorrow | activatedResBorrow
  | cyclicResBorrow | resLoan | activatedResLoan | cyclicResLoan | box | adt | fnPtr
  | ifThenElse | variants =>
      simp [Value.layoutSubst] at h

theorem Value.layoutSubst_eq_resBorrow {ρ g : Lifetime → Lifetime} {v : Value}
    {res : Bool} {ℓ : LoanId} {α₀ α : Lifetime} {τ_p : BC.Ty} {τs : List BC.Ty}
    {β₀ : Lifetime} {β : Option Lifetime} {τ_f_0 τ_f : BC.Ty}
    (h : v.layoutSubst ρ g = .resBorrow res ℓ α₀ α τ_p τs β₀ β τ_f_0 τ_f) :
    ∃ τ_p₀ τs₀ τ_f_0₀ τ_f₀, v = .resBorrow res ℓ α₀ α τ_p₀ τs₀ β₀ β τ_f_0₀ τ_f₀ ∧
      fixBC ρ g τ_p₀ = τ_p ∧ τs₀.map (fixBC ρ g) = τs ∧ fixBC ρ g τ_f_0₀ = τ_f_0 ∧ fixBC ρ g τ_f₀ = τ_f := by
  cases v with
  | resBorrow =>
      simp only [Value.layoutSubst, Value.resBorrow.injEq] at h
      obtain ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ := h
      exact ⟨_, _, _, _, rfl, rfl, rfl, rfl, rfl⟩
  | bot ov τ =>
      cases ov with
      | none => simp [Value.layoutSubst] at h
      | some => simp [Value.layoutSubst] at h
  | deadMutBorrow _ _ _ _ _ o =>
      cases o with
      | none => simp [Value.layoutSubst] at h
      | some => simp [Value.layoutSubst] at h
  | deadShrBorrow _ _ _ o =>
      cases o with
      | none => simp [Value.layoutSubst] at h
      | some => simp [Value.layoutSubst] at h
  | lit | var | tuple | mutLoan | mutBorrow | cyclicMutLoan | cyclicMutBorrow
  | pinnedMutBorrow | virtualMutLoan | fakeMutLoan | shrLoan | shrBorrow | activatedResBorrow
  | cyclicResBorrow | resLoan | activatedResLoan | cyclicResLoan | box | adt | fnPtr
  | ifThenElse | variants =>
      simp [Value.layoutSubst] at h

theorem Value.layoutSubst_eq_cyclicResBorrow {ρ g : Lifetime → Lifetime} {v : Value}
    {ℓ : LoanId} {Α_c : BC.LftSet} {β₀ : Lifetime} {β : Option Lifetime}
    {τ_f_0 τ_f τ_p : BC.Ty} {τs : List BC.Ty}
    (h : v.layoutSubst ρ g = .cyclicResBorrow ℓ Α_c β₀ β τ_f_0 τ_f τ_p τs) :
    ∃ τ_f_0₀ τ_f₀ τ_p₀ τs₀, v = .cyclicResBorrow ℓ Α_c β₀ β τ_f_0₀ τ_f₀ τ_p₀ τs₀ ∧
      fixBC ρ g τ_f_0₀ = τ_f_0 ∧ fixBC ρ g τ_f₀ = τ_f ∧ fixBC ρ g τ_p₀ = τ_p ∧ τs₀.map (fixBC ρ g) = τs := by
  cases v with
  | cyclicResBorrow =>
      simp only [Value.layoutSubst, Value.cyclicResBorrow.injEq] at h
      obtain ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ := h
      exact ⟨_, _, _, _, rfl, rfl, rfl, rfl, rfl⟩
  | bot ov τ =>
      cases ov with
      | none => simp [Value.layoutSubst] at h
      | some => simp [Value.layoutSubst] at h
  | deadMutBorrow _ _ _ _ _ o =>
      cases o with
      | none => simp [Value.layoutSubst] at h
      | some => simp [Value.layoutSubst] at h
  | deadShrBorrow _ _ _ o =>
      cases o with
      | none => simp [Value.layoutSubst] at h
      | some => simp [Value.layoutSubst] at h
  | lit | var | tuple | mutLoan | mutBorrow | cyclicMutLoan | cyclicMutBorrow
  | pinnedMutBorrow | virtualMutLoan | fakeMutLoan | shrLoan | shrBorrow | resBorrow
  | activatedResBorrow | resLoan | activatedResLoan | cyclicResLoan | box | adt | fnPtr
  | ifThenElse | variants =>
      simp [Value.layoutSubst] at h

theorem Value.layoutSubst_eq_mutBorrow {ρ g : Lifetime → Lifetime} {v : Value}
    {ℓ : LoanId} {α₀ : Lifetime} {α : Option Lifetime} {τ_p_0 τ_p : BC.Ty} {v_c : Value}
    (h : v.layoutSubst ρ g = .mutBorrow ℓ α₀ α τ_p_0 τ_p v_c) :
    ∃ τ_p_0₀ τ_p₀ v_c₀, v = .mutBorrow ℓ α₀ α τ_p_0₀ τ_p₀ v_c₀ ∧
      fixBC ρ g τ_p_0₀ = τ_p_0 ∧ fixBC ρ g τ_p₀ = τ_p ∧ v_c₀.layoutSubst ρ g = v_c := by
  cases v with
  | mutBorrow =>
      simp only [Value.layoutSubst, Value.mutBorrow.injEq] at h
      obtain ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩ := h
      exact ⟨_, _, _, rfl, rfl, rfl, rfl⟩
  | bot ov τ =>
      cases ov with
      | none => simp [Value.layoutSubst] at h
      | some => simp [Value.layoutSubst] at h
  | deadMutBorrow _ _ _ _ _ o =>
      cases o with
      | none => simp [Value.layoutSubst] at h
      | some => simp [Value.layoutSubst] at h
  | deadShrBorrow _ _ _ o =>
      cases o with
      | none => simp [Value.layoutSubst] at h
      | some => simp [Value.layoutSubst] at h
  | lit | var | tuple | mutLoan | cyclicMutLoan | cyclicMutBorrow | pinnedMutBorrow
  | virtualMutLoan | fakeMutLoan | shrLoan | shrBorrow | resBorrow | activatedResBorrow
  | cyclicResBorrow | resLoan | activatedResLoan | cyclicResLoan | box | adt | fnPtr
  | ifThenElse | variants =>
      simp [Value.layoutSubst] at h

theorem Value.layoutSubst_eq_cyclicMutBorrow {ρ g : Lifetime → Lifetime} {v : Value}
    {ℓ : LoanId} {Α_c : BC.LftSet} {β : Option Lifetime}
    {τ_p_0 τ_p τ_c_0 τ_c : BC.Ty} {v_c : Value}
    (h : v.layoutSubst ρ g = .cyclicMutBorrow ℓ Α_c β τ_p_0 τ_p τ_c_0 τ_c v_c) :
    ∃ τ_p_0₀ τ_p₀ τ_c_0₀ τ_c₀ v_c₀, v = .cyclicMutBorrow ℓ Α_c β τ_p_0₀ τ_p₀ τ_c_0₀ τ_c₀ v_c₀ ∧
      fixBC ρ g τ_p_0₀ = τ_p_0 ∧ fixBC ρ g τ_p₀ = τ_p ∧ fixBC ρ g τ_c_0₀ = τ_c_0 ∧ fixBC ρ g τ_c₀ = τ_c ∧ v_c₀.layoutSubst ρ g = v_c := by
  cases v with
  | cyclicMutBorrow =>
      simp only [Value.layoutSubst, Value.cyclicMutBorrow.injEq] at h
      obtain ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ := h
      exact ⟨_, _, _, _, _, rfl, rfl, rfl, rfl, rfl, rfl⟩
  | bot ov τ =>
      cases ov with
      | none => simp [Value.layoutSubst] at h
      | some => simp [Value.layoutSubst] at h
  | deadMutBorrow _ _ _ _ _ o =>
      cases o with
      | none => simp [Value.layoutSubst] at h
      | some => simp [Value.layoutSubst] at h
  | deadShrBorrow _ _ _ o =>
      cases o with
      | none => simp [Value.layoutSubst] at h
      | some => simp [Value.layoutSubst] at h
  | lit | var | tuple | mutLoan | mutBorrow | cyclicMutLoan | pinnedMutBorrow | virtualMutLoan
  | fakeMutLoan | shrLoan | shrBorrow | resBorrow | activatedResBorrow | cyclicResBorrow
  | resLoan | activatedResLoan | cyclicResLoan | box | adt | fnPtr | ifThenElse | variants =>
      simp [Value.layoutSubst] at h

theorem Value.layoutSubst_eq_resLoan {ρ g : Lifetime → Lifetime} {v : Value}
    {res : Bool} {ℓ : LoanId} {α₀ : Lifetime} {α : Option Lifetime} {τ_p : BC.Ty}
    {v_c : Value} {vis : Bool} {β₀ : Lifetime} {β : Option Lifetime} {τ_f : BC.Ty}
    {τs : List BC.Ty}
    (h : v.layoutSubst ρ g = .resLoan res ℓ α₀ α τ_p v_c vis β₀ β τ_f τs) :
    ∃ τ_p₀ v_c₀ τ_f₀ τs₀, v = .resLoan res ℓ α₀ α τ_p₀ v_c₀ vis β₀ β τ_f₀ τs₀ ∧
      fixBC ρ g τ_p₀ = τ_p ∧ v_c₀.layoutSubst ρ g = v_c ∧ fixBC ρ g τ_f₀ = τ_f ∧ τs₀.map (fixBC ρ g) = τs := by
  cases v with
  | resLoan =>
      simp only [Value.layoutSubst, Value.resLoan.injEq] at h
      obtain ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ := h
      exact ⟨_, _, _, _, rfl, rfl, rfl, rfl, rfl⟩
  | bot ov τ =>
      cases ov with
      | none => simp [Value.layoutSubst] at h
      | some => simp [Value.layoutSubst] at h
  | deadMutBorrow _ _ _ _ _ o =>
      cases o with
      | none => simp [Value.layoutSubst] at h
      | some => simp [Value.layoutSubst] at h
  | deadShrBorrow _ _ _ o =>
      cases o with
      | none => simp [Value.layoutSubst] at h
      | some => simp [Value.layoutSubst] at h
  | lit | var | tuple | mutLoan | mutBorrow | cyclicMutLoan | cyclicMutBorrow
  | pinnedMutBorrow | virtualMutLoan | fakeMutLoan | shrLoan | shrBorrow | resBorrow
  | activatedResBorrow | cyclicResBorrow | activatedResLoan | cyclicResLoan | box | adt
  | fnPtr | ifThenElse | variants =>
      simp [Value.layoutSubst] at h

theorem Value.layoutSubst_eq_cyclicResLoan {ρ g : Lifetime → Lifetime} {v : Value}
    {vis : Bool} {ℓ : LoanId} {Α_c : BC.LftSet} {β₀ β : Lifetime} {τ_f : BC.Ty}
    {τs : List BC.Ty} {v_c : Value}
    (h : v.layoutSubst ρ g = .cyclicResLoan vis ℓ Α_c β₀ β τ_f τs v_c) :
    ∃ τ_f₀ τs₀ v_c₀, v = .cyclicResLoan vis ℓ Α_c β₀ β τ_f₀ τs₀ v_c₀ ∧
      fixBC ρ g τ_f₀ = τ_f ∧ τs₀.map (fixBC ρ g) = τs ∧ v_c₀.layoutSubst ρ g = v_c := by
  cases v with
  | cyclicResLoan =>
      simp only [Value.layoutSubst, Value.cyclicResLoan.injEq] at h
      obtain ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ := h
      exact ⟨_, _, _, rfl, rfl, rfl, rfl⟩
  | bot ov τ =>
      cases ov with
      | none => simp [Value.layoutSubst] at h
      | some => simp [Value.layoutSubst] at h
  | deadMutBorrow _ _ _ _ _ o =>
      cases o with
      | none => simp [Value.layoutSubst] at h
      | some => simp [Value.layoutSubst] at h
  | deadShrBorrow _ _ _ o =>
      cases o with
      | none => simp [Value.layoutSubst] at h
      | some => simp [Value.layoutSubst] at h
  | lit | var | tuple | mutLoan | mutBorrow | cyclicMutLoan | cyclicMutBorrow
  | pinnedMutBorrow | virtualMutLoan | fakeMutLoan | shrLoan | shrBorrow | resBorrow
  | activatedResBorrow | cyclicResBorrow | resLoan | activatedResLoan | box | adt | fnPtr
  | ifThenElse | variants =>
      simp [Value.layoutSubst] at h

theorem Value.loanId_layoutSubst (ρ g : Lifetime → Lifetime) (v : Value) :
    (v.layoutSubst ρ g).loanId = v.loanId := by
  cases v with
  | bot ov τ =>
      cases ov with
      | none => simp [Value.layoutSubst, Value.loanId]
      | some => simp [Value.layoutSubst, Value.loanId]
  | deadMutBorrow _ _ _ _ _ o =>
      cases o with
      | none => simp [Value.layoutSubst, Value.loanId]
      | some => simp [Value.layoutSubst, Value.loanId]
  | deadShrBorrow _ _ _ o =>
      cases o with
      | none => simp [Value.layoutSubst, Value.loanId]
      | some => simp [Value.layoutSubst, Value.loanId]
  | lit | var | tuple | mutLoan | mutBorrow | cyclicMutLoan | cyclicMutBorrow
  | pinnedMutBorrow | virtualMutLoan | fakeMutLoan | shrLoan | shrBorrow | resBorrow
  | activatedResBorrow | cyclicResBorrow | resLoan | activatedResLoan | cyclicResLoan | box
  | adt | fnPtr | ifThenElse | variants =>
      simp [Value.layoutSubst, Value.loanId]

theorem Value.mutBorrowId_layoutSubst (ρ g : Lifetime → Lifetime) (v : Value) :
    (v.layoutSubst ρ g).mutBorrowId = v.mutBorrowId := by
  cases v with
  | bot ov τ =>
      cases ov with
      | none => simp [Value.layoutSubst, Value.mutBorrowId]
      | some => simp [Value.layoutSubst, Value.mutBorrowId]
  | deadMutBorrow _ _ _ _ _ o =>
      cases o with
      | none => simp [Value.layoutSubst, Value.mutBorrowId]
      | some => simp [Value.layoutSubst, Value.mutBorrowId]
  | deadShrBorrow _ _ _ o =>
      cases o with
      | none => simp [Value.layoutSubst, Value.mutBorrowId]
      | some => simp [Value.layoutSubst, Value.mutBorrowId]
  | lit | var | tuple | mutLoan | mutBorrow | cyclicMutLoan | cyclicMutBorrow
  | pinnedMutBorrow | virtualMutLoan | fakeMutLoan | shrLoan | shrBorrow | resBorrow
  | activatedResBorrow | cyclicResBorrow | resLoan | activatedResLoan | cyclicResLoan | box
  | adt | fnPtr | ifThenElse | variants =>
      simp [Value.layoutSubst, Value.mutBorrowId]

/-- The layout annotations only rename lifetimes, which the shape of the BC view ignores. -/
theorem Value.shape_toBC_layoutSubst (ρ g : Lifetime → Lifetime) (v : Value) :
    (v.layoutSubst ρ g).toBC.shape = v.toBC.shape := by
  cases v with
  | lit => simp [Value.layoutSubst]
  | mutLoan vis ℓ α₀ α τ_f τs =>
      cases vis with
      | false => simp [Value.layoutSubst, Value.toBC, latestFuture_map, shape_fixBC]
      | true =>
          simp [Value.layoutSubst, Value.toBC, latestFuture_map, BC.Ty.shape, shape_fixBC]
  | cyclicMutLoan vis ℓ Α_c α τ_f τs =>
      cases vis with
      | false => simp [Value.layoutSubst, Value.toBC, latestFuture_map, shape_fixBC]
      | true =>
          simp [Value.layoutSubst, Value.toBC, latestFuture_map, BC.Ty.shape, shape_fixBC]
  | resBorrow res ℓ α₀ α τ_p τs β₀ β τ_f_0 τ_f =>
      cases res with
      | false =>
          simp [Value.layoutSubst, Value.toBC, latestFuture_map, BC.Ty.shape, shape_fixBC]
      | true =>
          simp [Value.layoutSubst, Value.toBC, latestFuture_map, BC.Ty.shape, shape_fixBC]
  | deadMutBorrow _ _ _ _ _ o =>
      cases o with
      | none => simp [Value.layoutSubst, Value.toBC, BC.Ty.shape, shape_fixBC]
      | some => simp [Value.layoutSubst, Value.toBC, BC.Ty.shape, shape_fixBC]
  | deadShrBorrow _ _ _ o =>
      cases o with
      | none => simp [Value.layoutSubst, Value.toBC, BC.Ty.shape, shape_fixBC]
      | some => simp [Value.layoutSubst, Value.toBC, BC.Ty.shape, shape_fixBC]
  | shrBorrow | cyclicResBorrow | fnPtr | cyclicMutBorrow | pinnedMutBorrow
  | activatedResBorrow | activatedResLoan =>
      simp [Value.layoutSubst, Value.toBC, latestFuture_map, BC.Ty.shape, shape_fixBC]
  | var | virtualMutLoan =>
      simp [Value.layoutSubst, Value.toBC, latestFuture_map, BC.Ty.shape, shape_fixBC]
  | cyclicResLoan vis ℓ Α_c β₀ β τ_f τs v =>
      cases vis with
      | false => simp [Value.layoutSubst, Value.toBC, latestFuture_map, shape_fixBC]
      | true =>
          simp [Value.layoutSubst, Value.toBC, latestFuture_map, BC.Ty.shape, shape_fixBC]
  | tuple vs =>
      simp only [Value.layoutSubst, Value.toBC, BC.Ty.shape, List.map_map]
      congr 1
      apply List.map_congr_left
      intro u hu
      exact Value.shape_toBC_layoutSubst ρ g u
  | mutBorrow ℓ α₀ α τ_p_0 τ_p v =>
      simp only [Value.layoutSubst, Value.toBC, shape_fixBC, BC.Ty.shape,
        Value.shape_toBC_layoutSubst ρ g v]
  | fakeMutLoan α v =>
      simp only [Value.layoutSubst, Value.toBC, BC.Ty.shape,
        Value.shape_toBC_layoutSubst ρ g v]
  | shrLoan vis ℓ α v =>
      cases vis with
      | false =>
          simp only [Value.layoutSubst, Value.toBC, Value.shape_toBC_layoutSubst ρ g v]
      | true =>
          simp only [Value.layoutSubst, Value.toBC, BC.Ty.shape,
            Value.shape_toBC_layoutSubst ρ g v]
  | resLoan res ℓ α₀ α τ_p v vis β₀ β τ_f τs =>
      cases res with
      | false =>
          cases vis with
          | false => simp [Value.layoutSubst, shape_fixBC, Value.toBC, latestFuture_map]
          | true =>
              simp [Value.layoutSubst, shape_fixBC, Value.toBC, latestFuture_map,
                BC.Ty.shape]
      | true =>
          simp only [Value.layoutSubst, Value.toBC, BC.Ty.shape,
            Value.shape_toBC_layoutSubst ρ g v]
  | box v =>
      simp only [Value.layoutSubst, Value.toBC, BC.Ty.shape,
        Value.shape_toBC_layoutSubst ρ g v]
  | ifThenElse s b v τ_i_0 τ =>
      cases b with
      | false => simp [Value.layoutSubst, shape_fixBC, Value.toBC, BC.Ty.shape]
      | true =>
          simp only [Value.layoutSubst, Value.toBC, BC.Ty.shape, if_true,
            Value.shape_toBC_layoutSubst ρ g v]
  | adt T n cons αs? τs vs ηs ζ φ =>
      cases cons with
      | false =>
          cases αs? with
          | none =>
              simp [Value.layoutSubst, shape_fixBC, Value.toBC, layoutArgs, BC.Ty.shape,
                Function.comp_def]
          | some αs =>
              obtain ⟨αs, θ₀⟩ := αs
              simp [Value.layoutSubst, shape_fixBC, Value.toBC, layoutArgs, BC.Ty.shape,
                Function.comp_def]
      | true =>
          cases αs? with
          | none =>
              simp only [Value.layoutSubst, Value.toBC, BC.Ty.shape, layoutArgs,
                List.map_map, Function.comp_def, BC.Ty.shape_renameLifetimes]
          | some αs => simp [Value.layoutSubst, shape_fixBC, Value.toBC, layoutArgs, BC.Ty.shape]
  | bot ov τ =>
      cases ov with
      | none =>
          simp only [Value.layoutSubst, Value.toBC, BC.Ty.shape,
            BC.Ty.shape_renameLifetimes]
      | some v =>
          simp only [Value.layoutSubst, Value.toBC, BC.Ty.shape,
            BC.Ty.shape_renameLifetimes]
  | variants T n τs vs V =>
      simp only [Value.layoutSubst, Value.toBC, BC.Ty.shape, List.map_map, Function.comp_def,
        BC.Ty.shape_renameLifetimes]
termination_by sizeOf v

/-- Two weakly well-formed values whose BC views have the same shape have compatible
    BC views. -/
theorem Value.WeakWellFormed.compat_of_shape {D : BC.DeclCtx} {Δ : TyVarCtx} {v w : Value}
    (hv : v.WeakWellFormed D Δ) (hw : w.WeakWellFormed D Δ)
    (h : v.toBC.shape = w.toBC.shape) : BC.Compat D v.toBC w.toBC :=
  BC.Compat.ofShapeRec hv.toBC hw.toBC hv.toBC_closed hw.toBC_closed h

/-- `CompatType` survives `Value.layoutSubst` of the value. -/
theorem CompatType.layoutSubst {D : BC.DeclCtx} {Δ : TyVarCtx} {ρ g : Lifetime → Lifetime}
    {v : Value} {τ : BC.Ty} (hv : v.WeakWellFormed D Δ)
    (hv' : (v.layoutSubst ρ g).WeakWellFormed D Δ) (h : CompatType D v τ) :
    CompatType D (v.layoutSubst ρ g) τ :=
  (hv'.compat_of_shape hv (Value.shape_toBC_layoutSubst ρ g v)).trans h

/-- `CompatType` survives `Value.layoutSubst` of the value and the lifetime renaming of the
    type by the same map. -/
theorem CompatType.layoutSubst_subst {D : BC.DeclCtx} {Δ : TyVarCtx} {ρ g : Lifetime → Lifetime}
    (hD : D.WellFormed) {v : Value} {τ : BC.Ty} (hv : v.WeakWellFormed D Δ)
    (hv' : (v.layoutSubst ρ g).WeakWellFormed D Δ) (h : CompatType D v τ) :
    CompatType D (v.layoutSubst ρ g) (τ.substLifetimes g) := by
  have hs := Value.WeakWellFormed.renameLifetimes hD g hv
  have h₁ : BC.Compat D (v.layoutSubst ρ g).toBC (v.substLifetimes g).toBC :=
    hv'.compat_of_shape hs (by
      rw [Value.shape_toBC_layoutSubst, Value.toBC_renameLifetimes,
        BC.Ty.shape_renameLifetimes])
  have h₂ : BC.Compat D (v.substLifetimes g).toBC (τ.substLifetimes g) := by
    rw [Value.toBC_renameLifetimes]
    exact BC.Compat.renameLifetimes g h
  exact h₁.trans h₂

/-- `CompatType` survives `Value.layoutSubst` of the value and `fixBC` of the type. -/
theorem CompatType.layoutSubst_fix {D : BC.DeclCtx} {Δ : TyVarCtx} {ρ g : Lifetime → Lifetime}
    (hD : D.WellFormed) {v : Value} {τ : BC.Ty} (hv : v.WeakWellFormed D Δ)
    (hv' : (v.layoutSubst ρ g).WeakWellFormed D Δ) (hτ : τ.WellFormed D Δ.toBC)
    (h : CompatType D v τ) : CompatType D (v.layoutSubst ρ g) (fixBC ρ g τ) :=
  BC.Compat.trans (CompatType.layoutSubst hv hv' h) (compat_fixBC hD ρ g hτ)

private theorem fixBC_futures {D : BC.DeclCtx} {δ : BC.TyVarCtx} (hD : D.WellFormed)
    (ρ g : Lifetime → Lifetime) {τ_f : BC.Ty} {τs : List BC.Ty}
    (hf : τ_f.WellFormed D δ) (h : ∀ τ ∈ τs, τ.WellFormed D δ ∧ BC.Compat D τ_f τ) :
    ∀ τ ∈ τs.map (fixBC ρ g), τ.WellFormed D δ ∧ BC.Compat D (fixBC ρ g τ_f) τ := by
  intro τ hτ
  obtain ⟨τ₀, hτ₀, rfl⟩ := List.mem_map.mp hτ
  obtain ⟨hw, hc⟩ := h τ₀ hτ₀
  exact ⟨fixBC_wellFormed hD ρ g hw, Compat.fixBC hD ρ g hf hw hc⟩

private theorem fixBC_all_wf {D : BC.DeclCtx} {δ : BC.TyVarCtx} (hD : D.WellFormed)
    (ρ g : Lifetime → Lifetime) {τs : List BC.Ty} (h : ∀ τ ∈ τs, τ.WellFormed D δ) :
    ∀ τ ∈ τs.map (fixBC ρ g), τ.WellFormed D δ := by
  intro τ hτ
  obtain ⟨τ₀, hτ₀, rfl⟩ := List.mem_map.mp hτ
  exact fixBC_wellFormed hD ρ g (h τ₀ hτ₀)

/-- The field types of an ADT at `fixBC`-mapped type arguments are compatible with the
    original ones. -/
private theorem fieldTypes_fixBC {D : BC.DeclCtx} {δ : BC.TyVarCtx} (hD : D.WellFormed)
    (ρ g : Lifetime → Lifetime) {T : String} {T_d : BC.TypeDecl} (hd : D.HasTypeDecl T T_d)
    {n : Nat} {αs : List (Option Lifetime)} {τs : List BC.Ty}
    (hlen : τs.length = T_d.typeVars.length) (hw : ∀ τ ∈ τs, τ.WellFormed D δ) (k : Nat)
    (hk : k < (T_d.fieldTypes n αs τs).length) :
    ∃ hk' : k < (T_d.fieldTypes n αs (τs.map (fixBC ρ g))).length,
      BC.Compat D (T_d.fieldTypes n αs τs)[k]
        (T_d.fieldTypes n αs (τs.map (fixBC ρ g)))[k] := by
  have hk' : k < (T_d.fieldTypes n αs (τs.map (fixBC ρ g))).length := by
    rw [BC.TypeDecl.length_fieldTypes] at hk ⊢
    exact hk
  refine ⟨hk', BC.TypeDecl.fieldTypes_compat_of_args hD hd hlen.symm (by simp)
    (fun τ hτ => (hw τ hτ).toLayout) (fun τ hτ => (fixBC_all_wf hD ρ g hw τ hτ).toLayout) ?_ k hk hk'⟩
  intro j hj
  simpa only [List.getElem_map] using compat_fixBC hD ρ g (hw _ (List.getElem_mem hj))

/-- The non-layout ADT case of `Value.WeakWellFormed.layoutSubst`: the type arguments are
    mapped by `fixBC`. -/
private theorem adt_fields_fixBC {D : BC.DeclCtx} {Δ : TyVarCtx} (hD : D.WellFormed)
    (ρ g : Lifetime → Lifetime) {T : String} {T_d : BC.TypeDecl} (hd : D.HasTypeDecl T T_d)
    {n : Nat} {αs : List (Option Lifetime)} {τs : List BC.Ty} {vs : List Value}
    (hlenτ : τs.length = T_d.typeVars.length) (hargs : ∀ τ ∈ τs, τ.WellFormed D Δ.toBC)
    (hget : ∀ k (hk : k < vs.length),
      vs[k].WeakWellFormed D Δ ∧ (vs[k].layoutSubst ρ g).WeakWellFormed D Δ)
    (hf : ∀ τf, T_d.fieldTypes n αs τs = τf →
      vs.length = τf.length ∧
        ∀ k (hk : k < vs.length) (hk' : k < τf.length), CompatType D vs[k] τf[k]) :
    ∀ τf, T_d.fieldTypes n αs (τs.map (fixBC ρ g)) = τf →
      (vs.map (Value.layoutSubst ρ g)).length = τf.length ∧
        ∀ k (hk : k < (vs.map (Value.layoutSubst ρ g)).length) (hk' : k < τf.length),
          CompatType D (vs.map (Value.layoutSubst ρ g))[k] τf[k] := by
  intro τf he
  subst τf
  obtain ⟨hlen, hfields⟩ := hf _ rfl
  refine ⟨by rw [List.length_map, hlen, BC.TypeDecl.length_fieldTypes,
    BC.TypeDecl.length_fieldTypes], ?_⟩
  intro k hk hk'
  have hkv : k < vs.length := by simpa using hk
  have hk₀ : k < (T_d.fieldTypes n αs τs).length := hlen ▸ hkv
  obtain ⟨h₀, h₁⟩ := hget k hkv
  obtain ⟨hk₁, hc⟩ := fieldTypes_fixBC hD ρ g hd (αs := αs) hlenτ hargs k hk₀
  simpa only [List.getElem_map, CompatType] using
    BC.Compat.trans (CompatType.layoutSubst h₀ h₁ (hfields k hkv hk₀)) hc

/-- Round m638B: the field types of a constructor at the empty lifetime arguments commute with a
    lifetime renaming of the type arguments. -/
private theorem fieldTypes_empty_substLifetimes {T_d : BC.TypeDecl} (m : Nat) (τs : List BC.Ty)
    (g : Lifetime → Lifetime) :
    T_d.fieldTypes m T_d.emptyLftArgs (τs.map (BC.Ty.substLifetimes g)) =
      (T_d.fieldTypes m T_d.emptyLftArgs τs).map (BC.Ty.substLifetimes g) := by
  have h := BC.TypeDecl.fieldTypes_substLifetimes (T_d := T_d) (n := m) (αs := T_d.emptyLftArgs)
    (τs := τs) (σ := g) rfl
  simpa only [BC.TypeDecl.emptyLftArgs, List.map_replicate, Option.map_none] using h

/-- Round m638B: **the BC header of a set of variants** (its actual constructor `n` read at its
    declared field types, `Value.WeakWellFormed`) under `Value.layoutSubst`: the type arguments
    renamed by `g`, the other variants by `fixBC ρ g`. -/
private theorem variants_header_layoutSubst {D : BC.DeclCtx} {δ : BC.TyVarCtx}
    (hD : D.WellFormed) (ρ g : Lifetime → Lifetime) {T : String} {τs : List BC.Ty}
    {V : List (Option (List BC.Ty))} {T_d : BC.TypeDecl} {n : Nat} (hd : D.HasTypeDecl T T_d)
    (hnc : n < T_d.constructors.length)
    (hw : (BC.Ty.variants T τs (V.set n (some (T_d.fieldTypes n T_d.emptyLftArgs τs)))).WellFormed
      D δ) :
    (BC.Ty.variants T (τs.map (BC.Ty.substLifetimes g))
      ((V.map (Option.map (List.map (fixBC ρ g)))).set n
        (some (T_d.fieldTypes n T_d.emptyLftArgs (τs.map (BC.Ty.substLifetimes g)))))).WellFormed
      D δ := by
  cases hw with
  | variants hv hτs hd' hτlen hVlen hσ hflen hcomp hυs =>
      injection hv with hT hτ hV
      subst hT hτ hV hσ
      obtain rfl := hd.unique hd'
      have hn : n < V.length := by
        rw [List.length_set] at hVlen
        omega
      have hlk : ∀ m υs', BC.Variants.lookup ((V.map (Option.map (List.map (fixBC ρ g)))).set n
          (some (T_d.fieldTypes n T_d.emptyLftArgs (τs.map (BC.Ty.substLifetimes g))))) m =
            some υs' →
          (m = n ∧ υs' = (T_d.fieldTypes n T_d.emptyLftArgs τs).map (BC.Ty.substLifetimes g)) ∨
          (∃ υs, BC.Variants.lookup (V.set n (some (T_d.fieldTypes n T_d.emptyLftArgs τs))) m =
            some υs ∧ υs' = υs.map (fixBC ρ g)) := by
        intro m υs' h
        by_cases hmn : m = n
        · subst hmn
          rw [BC.Variants.lookup_set_self (by simpa using hn), fieldTypes_empty_substLifetimes]
            at h
          exact .inl ⟨rfl, (Option.some.inj h).symm⟩
        · rw [BC.Variants.lookup_set_ne hmn, BC.Variants.lookup_map_optMap] at h
          obtain ⟨υs, hυl, rfl⟩ := Option.map_eq_some_iff.mp h
          exact .inr ⟨υs, by rw [BC.Variants.lookup_set_ne hmn]; exact hυl, rfl⟩
      refine .variants rfl (fun j hj => ?_) hd (by simpa using hτlen) (by simpa using hVlen) rfl
        (fun m υs' h => ?_) (fun m υs' h k hk hk' => ?_) (fun m υs' h k hk => ?_)
      · simpa only [List.getElem_map] using
          BC.Ty.WellFormed.renameLifetimes g (hτs j (by simpa using hj))
      · rcases hlk m υs' h with ⟨rfl, rfl⟩ | ⟨υs, hυl, rfl⟩
        · rw [List.length_map]
          exact hflen m _ (BC.Variants.lookup_set_self hn)
        · rw [List.length_map]
          exact hflen m υs hυl
      · rcases hlk m υs' h with ⟨rfl, rfl⟩ | ⟨υs, hυl, rfl⟩
        · have hkf : k < (T_d.fieldTypes m T_d.emptyLftArgs (τs.map (BC.Ty.substLifetimes g))).length := by
            simpa only [fieldTypes_empty_substLifetimes, List.length_map] using hk
          have he : ((T_d.fieldTypes m T_d.emptyLftArgs τs).map (BC.Ty.substLifetimes g))[k] =
              (T_d.fieldTypes m T_d.emptyLftArgs (τs.map (BC.Ty.substLifetimes g)))[k] := by
            simp only [fieldTypes_empty_substLifetimes]
          rw [he, BC.TypeDecl.getElem_fieldTypes hkf hk']
          exact BC.Compat.reflOld rfl
        · have hk₀ : k < υs.length := by simpa using hk
          have hkf₀ : k < (T_d.fieldTypes m T_d.emptyLftArgs τs).length := by
            simpa [BC.TypeDecl.fieldTypes, BC.Constructor.types] using hk'
          have hkf : k < (T_d.fieldTypes m T_d.emptyLftArgs (τs.map (BC.Ty.substLifetimes g))).length := by
            simpa only [fieldTypes_empty_substLifetimes, List.length_map] using hkf₀
          have hsub : BC.Ty.subst (T_d.substParams T_d.emptyLftArgs (τs.map (BC.Ty.substLifetimes g)))
              (T_d.ctor m).fields[k] =
              (BC.Ty.subst (T_d.substParams T_d.emptyLftArgs τs) (T_d.ctor m).fields[k]).substLifetimes g := by
            rw [← BC.TypeDecl.getElem_fieldTypes hkf hk', ← BC.TypeDecl.getElem_fieldTypes hkf₀ hk']
            simp only [fieldTypes_empty_substLifetimes, List.getElem_map]
          have hυw := hυs m υs hυl k hk₀
          rw [hsub, List.getElem_map]
          exact (BC.Compat.renameLifetimes g (hcomp m υs hυl k hk₀ hk')).trans
            ((hυw.compat_substLifetimes g).symm.trans (compat_fixBC hD ρ g hυw))
      · rcases hlk m υs' h with ⟨rfl, rfl⟩ | ⟨υs, hυl, rfl⟩
        · have hk₀ : k < (T_d.fieldTypes m T_d.emptyLftArgs τs).length := by simpa using hk
          simpa only [List.getElem_map] using BC.Ty.WellFormed.renameLifetimes g
            (hυs m _ (BC.Variants.lookup_set_self hn) k hk₀)
        · have hk₀ : k < υs.length := by simpa using hk
          simpa only [List.getElem_map] using fixBC_wellFormed hD ρ g (hυs m υs hυl k hk₀)
  | lit hv => cases hv
  | var hv => cases hv
  | tuple hv => cases hv
  | adt hv => cases hv
  | cons hv => cases hv
  | box hv => cases hv
  | mutBorrow hv => cases hv
  | shrBorrow hv => cases hv
  | mutLoan hv => cases hv
  | shrLoan hv => cases hv
  | resBorrow hv => cases hv
  | resLoan hv => cases hv
  | bot hv => cases hv
  | symbolic hv => cases hv
  | ifThenElse hv => cases hv
  | fnPtr hv => cases hv

mutual

theorem Value.WeakWellFormed.layoutSubst {D : BC.DeclCtx} {Δ : TyVarCtx}
    (hD : D.WellFormed) (ρ g : Lifetime → Lifetime) {v : Value}
    (hw : v.WeakWellFormed D Δ) : (v.layoutSubst ρ g).WeakWellFormed D Δ := by
  have fw := fun {τ : BC.Ty} (h : τ.WellFormed D Δ.toBC) => fixBC_wellFormed hD ρ g h
  have fc : ∀ {τ τ' : BC.Ty}, τ.WellFormed D Δ.toBC → τ'.WellFormed D Δ.toBC →
      BC.Compat D τ τ' → BC.Compat D (fixBC ρ g τ) (fixBC ρ g τ') :=
    fun h h' hc => Compat.fixBC hD ρ g h h' hc
  cases v with
  | lit =>
      simp only [Value.layoutSubst]
      exact hw
  | mutLoan vis ℓ α₀ α τ_f τs =>
      simp only [Value.layoutSubst, Value.WeakWellFormed] at hw ⊢
      exact ⟨fw hw.1, fixBC_futures hD ρ g hw.1 hw.2⟩
  | cyclicMutLoan vis ℓ Α_c α τ_f τs =>
      simp only [Value.layoutSubst, Value.WeakWellFormed] at hw ⊢
      exact ⟨fw hw.1, fixBC_futures hD ρ g hw.1 hw.2⟩
  | deadMutBorrow α τ_p_0 τ_p τ_c_0 τ_c ov =>
      cases ov with
      | none =>
          simp only [Value.layoutSubst, Value.WeakWellFormed] at hw ⊢
          obtain ⟨hpc, hp, hc, hpp, hp₀, hcc, hc₀⟩ := hw
          exact ⟨fc hp hc hpc, fw hp, fw hc, fc hp hp₀ hpp, fw hp₀, fc hc₀ hc hcc, fw hc₀⟩
      | some v =>
          simp only [Value.layoutSubst, Value.WeakWellFormed] at hw ⊢
          obtain ⟨hpc, hp, hc, hpp, hp₀, hcc, hc₀, hct, hv⟩ := hw
          have hv' := Value.WeakWellFormed.layoutSubst hD ρ g hv
          exact ⟨fc hp hc hpc, fw hp, fw hc, fc hp hp₀ hpp, fw hp₀, fc hc₀ hc hcc, fw hc₀,
            BC.Compat.trans (CompatType.layoutSubst hv hv' hct)
              (.mutBorrow rfl rfl (compat_fixBC hD ρ g hp) (compat_fixBC hD ρ g hc)), hv'⟩
  | shrBorrow ℓ α₀ τ₀ α τ =>
      simp only [Value.layoutSubst, Value.WeakWellFormed] at hw ⊢
      obtain ⟨hc, h₀, h⟩ := hw
      exact ⟨fc h₀ h hc, fw h₀, fw h⟩
  | deadShrBorrow α τ₀ τ ov =>
      cases ov with
      | none =>
          simp only [Value.layoutSubst, Value.WeakWellFormed] at hw ⊢
          obtain ⟨h, hc, h₀⟩ := hw
          exact ⟨fw h, fc h₀ h hc, fw h₀⟩
      | some v =>
          simp only [Value.layoutSubst, Value.WeakWellFormed] at hw ⊢
          obtain ⟨h, hc, h₀, hct, hv⟩ := hw
          have hv' := Value.WeakWellFormed.layoutSubst hD ρ g hv
          exact ⟨fw h, fc h₀ h hc, fw h₀,
            BC.Compat.trans (CompatType.layoutSubst hv hv' hct)
              (.shrBorrow rfl rfl (compat_fixBC hD ρ g h)), hv'⟩
  | resBorrow res ℓ α₀ α τ_p τs β₀ β τ_f_0 τ_f =>
      simp only [Value.layoutSubst, Value.WeakWellFormed] at hw ⊢
      obtain ⟨hpf, hp, hf, hff, hf₀, hτs⟩ := hw
      exact ⟨fc hp hf hpf, fw hp, fw hf, fc hf hf₀ hff, fw hf₀, fixBC_futures hD ρ g hp hτs⟩
  | cyclicResBorrow ℓ Α_c β₀ β τ_f_0 τ_f τ_p τs =>
      simp only [Value.layoutSubst, Value.WeakWellFormed] at hw ⊢
      obtain ⟨hfp, hf, hff, hf₀, hp, hτs⟩ := hw
      exact ⟨fc hf hp hfp, fw hf, fc hf hf₀ hff, fw hf₀, fw hp, fixBC_futures hD ρ g hp hτs⟩
  | fnPtr f τs τ_fn τ_fn_0 =>
      simp only [Value.layoutSubst, Value.WeakWellFormed] at hw ⊢
      obtain ⟨hwτs, hwfn, f_d, hf, ⟨βs, κs, hκ, hsig⟩, hlτ, hfn₀, hwfn₀⟩ := hw
      have hwτs' := fixBC_all_wf hD ρ g hwτs
      have hshape : (τs.map (fixBC ρ g)).map BC.Ty.shape = τs.map BC.Ty.shape := by
        simp only [List.map_map, Function.comp_def, shape_fixBC]
      refine ⟨hwτs', fw hwfn, f_d, hf, ⟨βs, κs, hκ, ?_⟩,
        by simpa only [List.length_map] using hlτ, fc hwfn₀ hwfn hfn₀, fw hwfn₀⟩
      refine BC.FunDecl.sig_compat_of_shape hD hf βs κs
        (by simpa only [List.length_map] using hlτ) (fun τ hτ => (hwτs' τ hτ).toLayout)
        (fw hwfn) ?_
      rw [f_d.sig_shape βs βs κs κs hshape, BC.Compat.toShape hsig, shape_fixBC]
  | var a v =>
      simp only [Value.layoutSubst, Value.WeakWellFormed] at hw ⊢
      obtain ⟨τ, hl, ht, hc, hv⟩ := hw
      have hv' := Value.WeakWellFormed.layoutSubst hD ρ g hv
      exact ⟨τ, hl, ht, CompatType.layoutSubst hv hv' hc, hv'⟩
  | tuple vs =>
      simp only [Value.layoutSubst, Value.WeakWellFormed] at hw ⊢
      exact Values.WeakWellFormed.layoutSubst hD ρ g hw
  | mutBorrow ℓ α₀ α τ_p_0 τ_p v =>
      simp only [Value.layoutSubst, Value.WeakWellFormed] at hw ⊢
      obtain ⟨hc, hv, hp, hpp, hp₀⟩ := hw
      have hv' := Value.WeakWellFormed.layoutSubst hD ρ g hv
      exact ⟨CompatType.layoutSubst_fix hD hv hv' hp hc, hv', fw hp, fc hp hp₀ hpp, fw hp₀⟩
  | cyclicMutBorrow ℓ Α_c β τ_p_0 τ_p τ_c_0 τ_c v =>
      simp only [Value.layoutSubst, Value.WeakWellFormed] at hw ⊢
      obtain ⟨hpc, hc, hv, hp, hcw, hpp, hp₀, hcc, hc₀⟩ := hw
      have hv' := Value.WeakWellFormed.layoutSubst hD ρ g hv
      exact ⟨fc hp hcw hpc, CompatType.layoutSubst_fix hD hv hv' hcw hc, hv', fw hp, fw hcw,
        fc hp hp₀ hpp, fw hp₀, fc hc₀ hcw hcc, fw hc₀⟩
  | pinnedMutBorrow ℓ α₀ β_c τ_p_0 τ_p τ_c v =>
      simp only [Value.layoutSubst, Value.WeakWellFormed] at hw ⊢
      obtain ⟨hpc, hc, hv, hp, hcw, hpp, hp₀⟩ := hw
      have hv' := Value.WeakWellFormed.layoutSubst hD ρ g hv
      exact ⟨fc hp hcw hpc, CompatType.layoutSubst_fix hD hv hv' hcw hc, hv', fw hp, fw hcw,
        fc hp hp₀ hpp, fw hp₀⟩
  | virtualMutLoan α₀ α v τ_f τs =>
      simp only [Value.layoutSubst, Value.WeakWellFormed] at hw ⊢
      obtain ⟨hv, hc, hf, hτs⟩ := hw
      have hv' := Value.WeakWellFormed.layoutSubst hD ρ g hv
      exact ⟨hv', CompatType.layoutSubst_fix hD hv hv' hf hc, fw hf, fixBC_futures hD ρ g hf hτs⟩
  | fakeMutLoan α v =>
      simp only [Value.layoutSubst, Value.WeakWellFormed] at hw ⊢
      exact Value.WeakWellFormed.layoutSubst hD ρ g hw
  | shrLoan vis ℓ α v =>
      simp only [Value.layoutSubst, Value.WeakWellFormed] at hw ⊢
      exact Value.WeakWellFormed.layoutSubst hD ρ g hw
  | box v =>
      simp only [Value.layoutSubst, Value.WeakWellFormed] at hw ⊢
      exact Value.WeakWellFormed.layoutSubst hD ρ g hw
  | activatedResBorrow α τ_p β τ_f v =>
      simp only [Value.layoutSubst, Value.WeakWellFormed] at hw ⊢
      obtain ⟨hrb, hv, hc⟩ := hw
      obtain ⟨hpf, hp, hf, hα, hβ⟩ := BC.Ty.WellFormed.resBorrow_iff.mp hrb
      have hv' := Value.WeakWellFormed.layoutSubst hD ρ g hv
      refine ⟨BC.Ty.WellFormed.resBorrow_iff.mpr ⟨fc hp hf hpf, fw hp, fw hf, hα, hβ⟩, hv', ?_⟩
      exact BC.Compat.trans (CompatType.layoutSubst hv hv' hc)
        (BC.Compat.mutBorrow rfl rfl (compat_fixBC hD ρ g hf) (compat_fixBC hD ρ g hp))
  | resLoan res ℓ α₀ α τ_p v vis β₀ β τ_f τs =>
      simp only [Value.layoutSubst, Value.WeakWellFormed] at hw ⊢
      obtain ⟨hv, hc, hpf, hp, hf, hτs⟩ := hw
      have hv' := Value.WeakWellFormed.layoutSubst hD ρ g hv
      exact ⟨hv', CompatType.layoutSubst_fix hD hv hv' hp hc, fc hp hf hpf, fw hp, fw hf,
        fixBC_futures hD ρ g hf hτs⟩
  | activatedResLoan α τ_p τ_c β τ_f v =>
      simp only [Value.layoutSubst, Value.WeakWellFormed] at hw ⊢
      obtain ⟨hrl, hv, hc⟩ := hw
      obtain ⟨hpc, hpf, hp, hcw, hf, hα, hβ⟩ := BC.Ty.WellFormed.resLoan_iff.mp hrl
      have hv' := Value.WeakWellFormed.layoutSubst hD ρ g hv
      refine ⟨BC.Ty.WellFormed.resLoan_iff.mpr ⟨fc hp hcw hpc, fc hp hf hpf, fw hp, fw hcw,
        fw hf, hα, hβ⟩, hv', ?_⟩
      exact BC.Compat.trans (CompatType.layoutSubst hv hv' hc)
        (BC.Compat.mutLoan rfl (BC.Compat.trans (compat_fixBC hD ρ g hf)
          (BC.Compat.symm (BC.Compat.mutLoan rfl (BC.Compat.reflOld rfl)))))
  | cyclicResLoan vis ℓ Α_c β₀ β τ_f τs v =>
      simp only [Value.layoutSubst, Value.WeakWellFormed] at hw ⊢
      obtain ⟨hv, hf, hτs⟩ := hw
      exact ⟨Value.WeakWellFormed.layoutSubst hD ρ g hv, fw hf, fixBC_futures hD ρ g hf hτs⟩
  | ifThenElse s b v τ_i_0 τ =>
      simp only [Value.layoutSubst, Value.WeakWellFormed] at hw ⊢
      obtain ⟨hv, ht, hc, hic, hi⟩ := hw
      have hv' := Value.WeakWellFormed.layoutSubst hD ρ g hv
      exact ⟨hv', fw ht, CompatType.layoutSubst_fix hD hv hv' ht hc, fc hi ht hic, fw hi⟩
  | bot ov τ =>
      cases ov with
      | none =>
          simp only [Value.layoutSubst, Value.WeakWellFormed] at hw ⊢
          exact BC.Ty.WellFormed.renameLifetimes g hw
      | some v =>
          simp only [Value.layoutSubst, Value.WeakWellFormed] at hw ⊢
          have hv' := Value.WeakWellFormed.layoutSubst hD ρ g hw.2.1
          exact ⟨CompatType.layoutSubst_subst hD hw.2.1 hv' hw.1, hv',
            BC.Ty.WellFormed.renameLifetimes g hw.2.2⟩
  | variants T n τs vs V =>
      simp only [Value.layoutSubst, Value.WeakWellFormed] at hw ⊢
      obtain ⟨hnone, ⟨Td, hd, hn, hVwf, hf⟩, hvs⟩ := hw
      have hvs' := Values.WeakWellFormed.layoutSubst hD ρ g hvs
      refine ⟨by rw [BC.Variants.lookup_map_optMap, hnone]; rfl,
        ⟨Td, hd, hn, variants_header_layoutSubst hD ρ g hd hn hVwf, ?_⟩, hvs'⟩
      intro τf he
      rw [fieldTypes_empty_substLifetimes] at he
      subst τf
      obtain ⟨hlen, hfields⟩ := hf _ rfl
      refine ⟨by simpa using hlen, ?_⟩
      intro k hk hk'
      have hkv : k < vs.length := by simpa using hk
      have h₀ : vs[k].WeakWellFormed D Δ := Values.WeakWellFormed.get hvs (List.getElem?_eq_getElem hkv)
      have h₁ : (vs[k].layoutSubst ρ g).WeakWellFormed D Δ :=
        Values.WeakWellFormed.get hvs' (by rw [List.getElem?_map, List.getElem?_eq_getElem hkv]; rfl)
      simpa only [List.getElem_map] using
        CompatType.layoutSubst_subst hD h₀ h₁ (hfields k hkv (by simpa using hk'))
  | adt T n cons αs? τs vs ηs ζ φ =>
      simp only [Value.layoutSubst, Value.WeakWellFormed] at hw ⊢
      obtain ⟨⟨Td, hd, hshape, hα, ht, hn, hcons₃, hf⟩, hvs, hargs⟩ := hw
      have hα'' : ∀ τs'' : List BC.Ty, (αs?.isSome → τs'' = τs.map (fixBC ρ g)) →
          ∀ αs θ₀, αs?.map (fun (αs, θ₀) => (αs, fixBC ρ g θ₀)) = some (αs, θ₀) →
          αs.length = Td.lifetimes.length ∧
          (∃ (αs₀ : List (Option Lifetime)) (τs₀ : List BC.Ty),
            θ₀ = .adt T (αs₀.map BC.LftVar.ofOpt) τs₀ ∧
            αs₀.length = Td.lifetimes.length ∧ τs₀.length = Td.typeVars.length) ∧
          BC.Ty.WellFormed D Δ.toBC θ₀ ∧
          BC.Compat D θ₀ (.adt T (αs.map BC.LftVar.ofOpt) τs'') := by
        intro τs'' hτs'' αs θ he
        cases αs? with
        | none => cases he
        | some h =>
            obtain ⟨αs', θ'⟩ := h
            simp only [Option.map_some, Option.some.injEq, Prod.mk.injEq] at he
            obtain ⟨rfl, rfl⟩ := he
            obtain rfl := hτs'' rfl
            obtain ⟨hl, ⟨αs₀, τs₀, rfl, h₁, h₂⟩, hw, hc⟩ := hα _ θ' rfl
            refine ⟨hl, ⟨_, _, fixBC_adt ρ g T αs₀ τs₀, by simpa using h₁, by simpa using h₂⟩,
              fixBC_wellFormed hD ρ g hw, ?_⟩
            exact (compat_fixBC hD ρ g hw).symm.trans (adtHeader_compat_args hc rfl (by simp)
              fun j hj => by simpa using compat_fixBC hD ρ g (hargs _ (List.getElem_mem hj)))
      have hshape' : cons = true ↔ αs?.map (fun (αs, θ₀) => (αs, fixBC ρ g θ₀)) = none := by
        simpa only [Option.map_eq_none_iff] using hshape
      have hvs' := Values.WeakWellFormed.layoutSubst hD ρ g hvs
      have hget : ∀ k (hk : k < vs.length),
          vs[k].WeakWellFormed D Δ ∧ (vs[k].layoutSubst ρ g).WeakWellFormed D Δ := by
        intro k hk
        refine ⟨Values.WeakWellFormed.get hvs (List.getElem?_eq_getElem hk), ?_⟩
        exact Values.WeakWellFormed.get hvs' (by rw [List.getElem?_map, List.getElem?_eq_getElem hk]; rfl)
      cases cons with
      | true =>
          cases αs? with
          | none =>
              have hα' := hα'' (τs.map (BC.Ty.substLifetimes g)) (fun h => by simp at h)
              dsimp only [layoutArgs] at hf ⊢
              refine ⟨⟨Td, hd, hshape', hα', by simpa using ht, hn, hcons₃, ?_⟩, hvs', ?_⟩
              · intro τf he
                have hcomm := BC.TypeDecl.fieldTypes_substLifetimes
                  (T_d := Td) (n := n) (αs := List.replicate Td.lifetimes.length none)
                  (τs := τs) (σ := g) rfl
                simp only [List.map_replicate, Option.map_none] at hcomm
                simp only [Option.map_none, Option.getD_none] at hf he
                rw [hcomm] at he
                subst τf
                obtain ⟨hlen, hfields⟩ :=
                  hf (Td.fieldTypes n (List.replicate Td.lifetimes.length none) τs) rfl
                refine ⟨by simpa using hlen, ?_⟩
                intro k hk hk'
                have hkv : k < vs.length := by simpa using hk
                obtain ⟨h₀, h₁⟩ := hget k hkv
                simpa only [List.getElem_map] using
                  CompatType.layoutSubst_subst hD h₀ h₁ (hfields k hkv (by simpa using hk'))
              · intro τ hτ
                obtain ⟨τ₀, hτ₀, rfl⟩ := List.mem_map.mp hτ
                exact BC.Ty.WellFormed.renameLifetimes g (hargs τ₀ hτ₀)
          | some αs =>
              obtain ⟨αs, θ₀⟩ := αs
              have hα' := hα'' (τs.map (fixBC ρ g)) (fun _ => rfl)
              dsimp only [layoutArgs, Option.map_some] at hf hα' hshape' ⊢
              exact ⟨⟨Td, hd, hshape', hα', by simpa using ht, hn, hcons₃,
                adt_fields_fixBC hD ρ g hd ht hargs hget hf⟩, hvs', fixBC_all_wf hD ρ g hargs⟩
      | false =>
          cases αs? with
          | none =>
              have hα' := hα'' (τs.map (fixBC ρ g)) (fun _ => rfl)
              dsimp only [layoutArgs, Option.map_none] at hf hα' hshape' ⊢
              exact ⟨⟨Td, hd, hshape', hα', by simpa using ht, hn, hcons₃,
                adt_fields_fixBC hD ρ g hd ht hargs hget hf⟩, hvs', fixBC_all_wf hD ρ g hargs⟩
          | some αs =>
              obtain ⟨αs, θ₀⟩ := αs
              have hα' := hα'' (τs.map (fixBC ρ g)) (fun _ => rfl)
              dsimp only [layoutArgs, Option.map_some] at hf hα' hshape' ⊢
              exact ⟨⟨Td, hd, hshape', hα', by simpa using ht, hn, hcons₃,
                adt_fields_fixBC hD ρ g hd ht hargs hget hf⟩, hvs', fixBC_all_wf hD ρ g hargs⟩
termination_by sizeOf v

theorem Values.WeakWellFormed.layoutSubst {D : BC.DeclCtx} {Δ : TyVarCtx}
    (hD : D.WellFormed) (ρ g : Lifetime → Lifetime) {vs : List Value}
    (hw : Values.WeakWellFormed D Δ vs) :
    Values.WeakWellFormed D Δ (vs.map (Value.layoutSubst ρ g)) := by
  cases vs with
  | nil => trivial
  | cons v vs =>
      exact ⟨Value.WeakWellFormed.layoutSubst hD ρ g hw.1,
        Values.WeakWellFormed.layoutSubst hD ρ g hw.2⟩
termination_by sizeOf vs

end

/-- The weak invariant only reads the layout annotations up to compatibility. -/
theorem Env.WeakWellFormed.layoutSubst {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : BC.LftCtx}
    {Ω : Env} (ρ g : Lifetime → Lifetime) (h : Ω.WeakWellFormed D Δ Γ) :
    (Ω.layoutSubst ρ g).WeakWellFormed D Δ Γ := by
  have hD := h.declsWf
  refine ⟨hD, h.tyVarsWf, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro p hp
    rw [Env.bindings_layoutSubst] at hp
    obtain ⟨⟨b, v⟩, hv, rfl⟩ := List.mem_map.mp hp
    exact Value.WeakWellFormed.layoutSubst hD ρ g (h.bindingsWf (b, v) hv)
  · intro π π' ℓ v v' hr hr' hid hid'
    obtain ⟨v₀, h₀, rfl⟩ := EnvRead.layoutSubst_inv ρ g hr
    obtain ⟨v₁, h₁, rfl⟩ := EnvRead.layoutSubst_inv ρ g hr'
    rw [Value.loanId_layoutSubst] at hid hid'
    exact h.loanUnique h₀ h₁ hid hid'
  · intro π π' ℓ v v' hr hr' hid hid'
    obtain ⟨v₀, h₀, rfl⟩ := EnvRead.layoutSubst_inv ρ g hr
    obtain ⟨v₁, h₁, rfl⟩ := EnvRead.layoutSubst_inv ρ g hr'
    rw [Value.mutBorrowId_layoutSubst] at hid hid'
    exact h.borrowUnique h₀ h₁ hid hid'
  · intro π vis ℓ α₀ α tf ts hr
    obtain ⟨v₀, h₀, hv⟩ := EnvRead.layoutSubst_inv ρ g hr
    obtain ⟨tf₀, ts₀, rfl, rfl, rfl⟩ := Value.layoutSubst_eq_mutLoan hv
    obtain ⟨π_b, β₀, β, tp₀, tp, vc, hb, hc⟩ := h.mlToMb h₀
    rcases hb with hb | ⟨τ_c, hb⟩
    · have hb' := EnvRead.layoutSubst ρ g hb
      simp only [Value.layoutSubst] at hb'
      have hwl := h.read h₀
      have hwb := h.read hb
      simp only [Value.WeakWellFormed] at hwl hwb
      exact ⟨π_b, β₀, β, _, _, _, Or.inl hb', Compat.fixBC hD ρ g hwl.1 hwb.2.2.1 hc⟩
    · have hb' := EnvRead.layoutSubst ρ g hb
      simp only [Value.layoutSubst] at hb'
      have hwl := h.read h₀
      have hwb := h.read hb
      simp only [Value.WeakWellFormed] at hwl hwb
      exact ⟨π_b, β₀, β, _, _, _, Or.inr ⟨_, hb'⟩, Compat.fixBC hD ρ g hwl.1 hwb.2.2.2.1 hc⟩
  · intro π ℓ β₀ β tp₀ tp vc' hr
    obtain ⟨v₀, h₀, hv⟩ := EnvRead.layoutSubst_inv ρ g hr
    obtain ⟨tp₀', tp', vc, rfl, rfl, rfl, rfl⟩ := Value.layoutSubst_eq_mutBorrow hv
    obtain ⟨π_l, vis, α₀, α, tf, ts, hl, hc⟩ := h.mbToMl h₀
    have hl' := EnvRead.layoutSubst ρ g hl
    simp only [Value.layoutSubst] at hl'
    have hwl := h.read hl
    have hwb := h.read h₀
    simp only [Value.WeakWellFormed] at hwl hwb
    exact ⟨π_l, vis, α₀, α, _, _, hl', Compat.fixBC hD ρ g hwl.1 hwb.2.2.1 hc⟩
  · intro π vis ℓ A α tf ts hr
    obtain ⟨v₀, h₀, hv⟩ := EnvRead.layoutSubst_inv ρ g hr
    obtain ⟨tf₀, ts₀, rfl, rfl, rfl⟩ := Value.layoutSubst_eq_cyclicMutLoan hv
    obtain ⟨π_b, β, tp₀, tp, tc₀, tc, vc, hb, hc⟩ := h.cmlToCmb h₀
    have hb' := EnvRead.layoutSubst ρ g hb
    simp only [Value.layoutSubst] at hb'
    have hwl := h.read h₀
    have hwb := h.read hb
    simp only [Value.WeakWellFormed] at hwl hwb
    exact ⟨π_b, β, _, _, _, _, _, hb', CompatType.layoutSubst_fix hD hwb.2.2.1
      (Value.WeakWellFormed.layoutSubst hD ρ g hwb.2.2.1) hwl.1 hc⟩
  · intro π ℓ A β tp₀ tp tc₀ tc vc' hr
    obtain ⟨v₀, h₀, hv⟩ := EnvRead.layoutSubst_inv ρ g hr
    obtain ⟨tp₀', tp', tc₀', tc', vc, rfl, rfl, rfl, rfl, rfl, rfl⟩ :=
      Value.layoutSubst_eq_cyclicMutBorrow hv
    obtain ⟨π_l, vis, α, tf, ts, hl, hc⟩ := h.cmbToCml h₀
    have hl' := EnvRead.layoutSubst ρ g hl
    simp only [Value.layoutSubst] at hl'
    have hwl := h.read hl
    have hwb := h.read h₀
    simp only [Value.WeakWellFormed] at hwl hwb
    exact ⟨π_l, vis, α, _, _, hl', CompatType.layoutSubst_fix hD hwb.2.2.1
      (Value.WeakWellFormed.layoutSubst hD ρ g hwb.2.2.1) hwl.1 hc⟩
  · intro π_l π_b res res_b vis ℓ α_l₀ α_b₀ α_b β_l₀ β_b₀ α_l β_b β_l
      p_l p_b f_l f_b₀ f_b ts_l ts_b vc hl hb
    obtain ⟨vl, hl₀, hvl⟩ := EnvRead.layoutSubst_inv ρ g hl
    obtain ⟨vb, hb₀, hvb⟩ := EnvRead.layoutSubst_inv ρ g hb
    obtain ⟨p₀, c, f₀, ts₀, rfl, -, -, rfl, -⟩ := Value.layoutSubst_eq_resLoan hvl
    obtain ⟨pb₀, tsb₀, fb0₀, fb₀, rfl, -, -, -, rfl⟩ := Value.layoutSubst_eq_resBorrow hvb
    have hwl := h.read hl₀
    have hwb := h.read hb₀
    simp only [Value.WeakWellFormed] at hwl hwb
    exact Compat.fixBC hD ρ g hwl.2.2.2.2.1 hwb.2.2.1 (h.rlRbCompat hl₀ hb₀)
  · intro π_l π_b vis ℓ A β_l₀ β_b₀ β_l β_b f_l f_b₀ f_b p ts_l ts_b vc hl hb
    obtain ⟨vl, hl₀, hvl⟩ := EnvRead.layoutSubst_inv ρ g hl
    obtain ⟨vb, hb₀, hvb⟩ := EnvRead.layoutSubst_inv ρ g hb
    obtain ⟨f₀, ts₀, c, rfl, rfl, -, -⟩ := Value.layoutSubst_eq_cyclicResLoan hvl
    obtain ⟨fb0₀, fb₀, p₀, tsb₀, rfl, -, rfl, -, -⟩ := Value.layoutSubst_eq_cyclicResBorrow hvb
    have hwl := h.read hl₀
    have hwb := h.read hb₀
    simp only [Value.WeakWellFormed] at hwl hwb
    exact Compat.fixBC hD ρ g hwl.2.1 hwb.2.1 (h.crlCrbCompat hl₀ hb₀)

/-- `closed_cycles` only reads the loans, the borrows and the paths. -/
theorem Env.ClosedCycles.layoutSubst {Ω : Env} (ρ g : Lifetime → Lifetime)
    (h : Ω.ClosedCycles) : (Ω.layoutSubst ρ g).ClosedCycles := by
  constructor
  · intro π_l vis ℓ A α τ_f τs hread
    obtain ⟨v₀, h₀, hv⟩ := EnvRead.layoutSubst_inv ρ g hread
    obtain ⟨τ_f₀, τs₀, rfl, -, -⟩ := Value.layoutSubst_eq_cyclicMutLoan hv
    obtain ⟨π_b, β, τ_p_0, τ_p, τ_c_0, τ_c, v_c, hborrow, hcontain⟩ := h.1 h₀
    have hb' := EnvRead.layoutSubst ρ g hborrow
    simp only [Value.layoutSubst] at hb'
    exact ⟨π_b, β, _, _, _, _, _, hb', hcontain⟩
  · intro π ℓ A b₀ b f_0 f p ts hr
    obtain ⟨v₀, h₀, hv⟩ := EnvRead.layoutSubst_inv ρ g hr
    obtain ⟨f_0₀, f₀, p₀, ts₀, rfl, -, -, -, -⟩ := Value.layoutSubst_eq_cyclicResBorrow hv
    obtain ⟨π_l, vis, β, τ_f, τs', v_c, hl, hp⟩ := h.2 h₀
    have hl' := EnvRead.layoutSubst ρ g hl
    simp only [Value.layoutSubst] at hl'
    exact ⟨π_l, vis, β, _, _, _, hl', hp⟩

private theorem layout_lifetime_compat {D : BC.DeclCtx} {Δ : TyVarCtx}
    (hD : D.WellFormed) (g : Lifetime → Lifetime) {τ : BC.Ty}
    (hw : τ.WellFormed D Δ.toBC)
    (hΔc : Δ.TypesClosed := by types_closed) :
    BC.Compat D (τ.subst Δ.layoutSubst) ((τ.substLifetimes g).subst Δ.layoutSubst) :=
  Call.compat_layout hD hw.toL.arityOk (bc_lifetime_compat hD g hw)

private theorem compat_layout_of {D : BC.DeclCtx} {Δ : TyVarCtx} (hD : D.WellFormed)
    {a a' τ : BC.Ty} (ha : a.ArityOk D) (hc : BC.Compat D a a')
    (h : BC.Compat D (a.subst Δ.layoutSubst) τ) (hΔc : Δ.TypesClosed := by types_closed) :
    BC.Compat D (a'.subst Δ.layoutSubst) τ :=
  (Call.compat_layout hD ha hc).symm.trans h

private theorem compat_layout_fix {D : BC.DeclCtx} {Δ : TyVarCtx} (hD : D.WellFormed)
    (ρ g : Lifetime → Lifetime) {τ τ' : BC.Ty} (hw : τ.WellFormed D Δ.toBC)
    (h : BC.Compat D (τ.subst Δ.layoutSubst) τ') (hΔc : Δ.TypesClosed := by types_closed) :
    BC.Compat D ((fixBC ρ g τ).subst Δ.layoutSubst) τ' :=
  compat_layout_of hD hw.toL.arityOk (compat_fixBC hD ρ g hw) h

/-- The conversion to LLBC only reads the layout annotations up to compatibility. -/
theorem ToLLBC.layoutSubst {D : BC.DeclCtx} {Δ : TyVarCtx} {v : Value} {w : LLBC.Value}
    (hr : ToLLBC D Δ v w) (hD : D.WellFormed) (hw : v.WeakWellFormed D Δ)
    (ρ g : Lifetime → Lifetime) (hΔc : Δ.TypesClosed := by types_closed) :
    ToLLBC D Δ (v.layoutSubst ρ g) w := by
  revert hw
  induction hr with
  | lit hv hw =>
      subst hv; subst hw
      intro _
      simp only [Value.layoutSubst]
      exact .lit rfl rfl
  | var hv hr ih =>
      subst hv
      intro hw
      simp only [Value.WeakWellFormed] at hw
      obtain ⟨_, -, -, -, hv⟩ := hw
      simp only [Value.layoutSubst]
      exact .var rfl (ih hv)
  | @tuple v w vs ws hv hw hlen hrs ih =>
      subst hv; subst hw
      intro hwv
      simp only [Value.WeakWellFormed] at hwv
      simp only [Value.layoutSubst]
      refine .tuple rfl rfl (by simpa only [List.length_map] using hlen) ?_
      intro i hi
      have hiv : i < vs.length := by simpa only [List.length_map] using hi
      simpa only [List.getElem_map] using
        ih i hiv (Values.WeakWellFormed.get hwv (List.getElem?_eq_getElem hiv))
  | mutLoan hv hc hw =>
      subst hv; subst hw
      intro hwv
      simp only [Value.WeakWellFormed] at hwv
      simp only [Value.layoutSubst]
      exact .mutLoan rfl (compat_layout_fix hD ρ g hwv.1 hc) rfl
  | mutBorrow hv hr hw ih =>
      subst hv; subst hw
      intro hwv
      simp only [Value.WeakWellFormed] at hwv
      simp only [Value.layoutSubst]
      exact .mutBorrow rfl (ih hwv.2.1) rfl
  | pinnedMutBorrow hv hr hw ih =>
      subst hv; subst hw
      intro hwv
      simp only [Value.WeakWellFormed] at hwv
      simp only [Value.layoutSubst]
      exact .pinnedMutBorrow rfl (ih hwv.2.2.1) rfl
  | deadMutBorrowNone hv hc hw =>
      subst hv; subst hw
      intro hwv
      have ha := (Value.WeakWellFormed.toBC hwv).arityOk
      simp only [Value.WeakWellFormed] at hwv
      simp only [Value.toBC] at ha
      simp only [Value.layoutSubst]
      exact .deadMutBorrowNone rfl (compat_layout_of hD ha (BC.Compat.mutBorrow rfl rfl
        (compat_fixBC hD ρ g hwv.2.1) (compat_fixBC hD ρ g hwv.2.2.1)) hc) rfl
  | cyclicMutLoan hv hc hw =>
      subst hv; subst hw
      intro hwv
      simp only [Value.WeakWellFormed] at hwv
      simp only [Value.layoutSubst]
      exact .cyclicMutLoan rfl (compat_layout_fix hD ρ g hwv.1 hc) rfl
  | cyclicMutBorrow hv hc hr hw ih =>
      subst hv; subst hw
      intro hwv
      have ha := (Value.WeakWellFormed.toBC hwv).arityOk
      simp only [Value.WeakWellFormed] at hwv
      simp only [Value.toBC] at ha
      simp only [Value.layoutSubst]
      exact .cyclicMutBorrow rfl (compat_layout_of hD ha (BC.Compat.mutBorrow rfl rfl
        (compat_fixBC hD ρ g hwv.2.2.2.1) (compat_fixBC hD ρ g hwv.2.2.2.2.1)) hc)
        (ih hwv.2.2.1) rfl
  | virtualMutLoan hv hr ih =>
      subst hv
      intro hwv
      simp only [Value.WeakWellFormed] at hwv
      simp only [Value.layoutSubst]
      exact .virtualMutLoan rfl (ih hwv.1)
  | fakeMutLoan hv hr ih =>
      subst hv
      intro hwv
      simp only [Value.WeakWellFormed] at hwv
      simp only [Value.layoutSubst]
      exact .fakeMutLoan rfl (ih hwv)
  | shrLoan hv hr hw ih =>
      subst hv; subst hw
      intro hwv
      simp only [Value.WeakWellFormed] at hwv
      simp only [Value.layoutSubst]
      exact .shrLoan rfl (ih hwv) rfl
  | shrBorrow hv hc hw =>
      subst hv; subst hw
      intro hwv
      simp only [Value.WeakWellFormed] at hwv
      simp only [Value.layoutSubst]
      exact .shrBorrow rfl (compat_layout_fix hD ρ g hwv.2.2 hc) rfl
  | deadShrBorrowNone hv hc hw =>
      subst hv; subst hw
      intro hwv
      have ha := (Value.WeakWellFormed.toBC hwv).arityOk
      simp only [Value.WeakWellFormed] at hwv
      simp only [Value.toBC] at ha
      simp only [Value.layoutSubst]
      exact .deadShrBorrowNone rfl (compat_layout_of hD ha
        (BC.Compat.shrBorrow rfl rfl (compat_fixBC hD ρ g hwv.1)) hc) rfl
  | deadMutBorrowSome hv hr ih =>
      subst hv
      intro hwv
      simp only [Value.WeakWellFormed] at hwv
      simp only [Value.layoutSubst]
      exact .deadMutBorrowSome rfl (ih hwv.2.2.2.2.2.2.2.2)
  | deadShrBorrowSome hv hr ih =>
      subst hv
      intro hwv
      simp only [Value.WeakWellFormed] at hwv
      simp only [Value.layoutSubst]
      exact .deadShrBorrowSome rfl (ih hwv.2.2.2.2)
  | resBorrow hv hc hw =>
      subst hv; subst hw
      intro hwv
      simp only [Value.WeakWellFormed] at hwv
      simp only [Value.layoutSubst]
      exact .resBorrow rfl (compat_layout_fix hD ρ g hwv.2.1 hc) rfl
  | activatedResBorrow hv hr ih =>
      subst hv
      intro hwv
      simp only [Value.WeakWellFormed] at hwv
      simp only [Value.layoutSubst]
      exact .activatedResBorrow rfl (ih hwv.2.1)
  | cyclicResBorrow hv hc hw =>
      subst hv; subst hw
      intro hwv
      simp only [Value.WeakWellFormed] at hwv
      simp only [Value.layoutSubst]
      exact .cyclicResBorrow rfl (compat_layout_fix hD ρ g hwv.2.2.2.2.1 hc) rfl
  | resLoan hv hr hc hw ih =>
      subst hv; subst hw
      intro hwv
      simp only [Value.WeakWellFormed] at hwv
      simp only [Value.layoutSubst]
      exact .resLoan rfl (ih hwv.1) (compat_layout_fix hD ρ g hwv.2.2.2.2.1 hc) rfl
  | activatedResLoan hv hr ih =>
      subst hv
      intro hwv
      simp only [Value.WeakWellFormed] at hwv
      simp only [Value.layoutSubst]
      exact .activatedResLoan rfl (ih hwv.2.1)
  | cyclicResLoan hv hr hc hw ih =>
      subst hv; subst hw
      intro hwv
      simp only [Value.WeakWellFormed] at hwv
      simp only [Value.layoutSubst]
      exact .cyclicResLoan rfl (ih hwv.1) (compat_layout_fix hD ρ g hwv.2.1 hc) rfl
  | box hv hr hw ih =>
      subst hv; subst hw
      intro hwv
      simp only [Value.WeakWellFormed] at hwv
      simp only [Value.layoutSubst]
      exact .box rfl (ih hwv) rfl
  | @adt v w T n cons αs? ts ts_l vs ws ηs ζ φ hv hlent hlenv hts hvs hw ih =>
      subst hv; subst hw
      intro hwv
      simp only [Value.WeakWellFormed] at hwv
      obtain ⟨-, hvsw, hargs⟩ := hwv
      have hlen' : (vs.map (Value.layoutSubst ρ g)).length = ws.length := by
        simpa only [List.length_map] using hlenv
      have hfields : ∀ k (hk : k < (vs.map (Value.layoutSubst ρ g)).length),
          ToLLBC D Δ (vs.map (Value.layoutSubst ρ g))[k] ws[k] := by
        intro k hk
        have hkv : k < vs.length := by simpa only [List.length_map] using hk
        simpa only [List.getElem_map] using
          ih k hkv (Values.WeakWellFormed.get hvsw (List.getElem?_eq_getElem hkv))
      simp only [Value.layoutSubst]
      cases cons with
      | true =>
          cases αs? with
          | none =>
              dsimp only [layoutArgs]
              refine .adt rfl (by simpa only [List.length_map] using hlent)
                hlen' ?_ hfields rfl
              intro j hj
              have hjt : j < ts.length := by simpa only [List.length_map] using hj
              simpa only [List.getElem_map] using
                (layout_lifetime_compat hD g (hargs _ (List.getElem_mem hjt))).symm.trans
                  (hts j hjt)
          | some αs =>
              dsimp only [layoutArgs]
              refine .adt rfl (by simpa only [List.length_map] using hlent) hlen' ?_ hfields rfl
              intro j hj
              have hjt : j < ts.length := by simpa only [List.length_map] using hj
              simpa only [List.getElem_map] using
                compat_layout_fix hD ρ g (hargs _ (List.getElem_mem hjt)) (hts j hjt)
      | false =>
          dsimp only [layoutArgs]
          refine .adt rfl (by simpa only [List.length_map] using hlent) hlen' ?_ hfields rfl
          intro j hj
          have hjt : j < ts.length := by simpa only [List.length_map] using hj
          simpa only [List.getElem_map] using
            compat_layout_fix hD ρ g (hargs _ (List.getElem_mem hjt)) (hts j hjt)
  | @variants v w T n ts ts_l vs ws V hv hlent hlenv hts hvs hw ih =>
      subst hv; subst hw
      intro hwv
      simp only [Value.WeakWellFormed] at hwv
      obtain ⟨-, ⟨Td, -, -, hVwf, -⟩, hvsw⟩ := hwv
      have hargs := (BC.Ty.WellFormed.variants_inv hVwf).1
      have hlen' : (vs.map (Value.layoutSubst ρ g)).length = ws.length := by
        simpa only [List.length_map] using hlenv
      have hfields : ∀ k (hk : k < (vs.map (Value.layoutSubst ρ g)).length),
          ToLLBC D Δ (vs.map (Value.layoutSubst ρ g))[k] ws[k] := by
        intro k hk
        have hkv : k < vs.length := by simpa only [List.length_map] using hk
        simpa only [List.getElem_map] using
          ih k hkv (Values.WeakWellFormed.get hvsw (List.getElem?_eq_getElem hkv))
      simp only [Value.layoutSubst]
      refine .variants rfl (by simpa only [List.length_map] using hlent) hlen' ?_ hfields rfl
      intro j hj
      have hjt : j < ts.length := by simpa only [List.length_map] using hj
      simpa only [List.getElem_map] using
        (layout_lifetime_compat hD g (hargs _ (List.getElem_mem hjt))).symm.trans (hts j hjt)
  | botNone hv hc hw =>
      subst hv; subst hw
      intro hwv
      simp only [Value.WeakWellFormed] at hwv
      simp only [Value.layoutSubst]
      exact .botNone rfl ((layout_lifetime_compat hD g hwv).symm.trans hc) rfl
  | botSome hv hr ih =>
      subst hv
      intro hwv
      simp only [Value.WeakWellFormed] at hwv
      simp only [Value.layoutSubst]
      exact .botSome rfl (ih hwv.2.1)
  | ifThenElse hv hr ih =>
      subst hv
      intro hwv
      simp only [Value.WeakWellFormed] at hwv
      simp only [Value.layoutSubst]
      exact .ifThenElse rfl (ih hwv.1)
  | fnPtr hv hτs hw =>
      subst hv; subst hw
      intro _
      simp only [Value.layoutSubst]
      refine .fnPtr rfl ?_ rfl
      rw [hτs, List.map_map]
      apply List.map_congr_left
      intro τ _
      exact (eraseLifetimes_subst_fixBC ρ g _ τ).symm

theorem EnvToLLBC.layoutSubst {D : BC.DeclCtx} {Δ : TyVarCtx}
    {Ω_r : Env} {Ω_l : LLBC.Env} (hr : EnvToLLBC D Δ Ω_r Ω_l) (hD : D.WellFormed)
    (hw : ∀ p ∈ Ω_r.bindings, p.2.WeakWellFormed D Δ) (ρ g : Lifetime → Lifetime)
    (hΔc : Δ.TypesClosed := by types_closed) :
    EnvToLLBC D Δ (Ω_r.layoutSubst ρ g) Ω_l := by
  apply EnvToLLBC.of_frames_bindings
  · rw [Env.frames_layoutSubst]
    exact hr.frames
  · have hb := hr.bindings
    rw [Env.bindings_layoutSubst]
    apply List.forall₂_of_length_eq_of_get (by simpa only [List.length_map] using hb.length_eq)
    intro i hi hi'
    have hiv : i < Ω_r.bindings.length := by simpa only [List.length_map] using hi
    obtain ⟨hbind, hvalue⟩ := hb.get hiv hi'
    simp only [List.get_eq_getElem, List.getElem_map] at hbind hvalue ⊢
    exact ⟨hbind, hvalue.layoutSubst hD (hw _ (List.getElem_mem hiv)) ρ g⟩

/-- A renaming fixing the lifetimes of a context leaves it unchanged. -/
private theorem substLifetimes_ctx_eq_self {ρ : Lifetime → Lifetime} {Γ : BC.LftCtx}
    (h : ∀ x ∈ Γ.lifetimes, ρ x = x) : BC.LftCtx.substLifetimes ρ Γ = Γ := by
  have hl : ∀ x ∈ Γ.live, ρ x = x := fun x hx =>
    h x (by simp [BC.LftCtx.lifetimes, hx])
  have hf : ∀ x ∈ Γ.frozen, ρ x = x := fun x hx =>
    h x (by simp [BC.LftCtx.lifetimes, hx])
  have hc : ∀ c ∈ Γ.constraints, BC.LftConstraint.substLifetimes ρ c = c := by
    intro c hc
    have h₁ : ρ c.shorter = c.shorter :=
      h _ (by simp only [BC.LftCtx.lifetimes, Finset.mem_union]; exact Or.inl (Γ.liveValid c hc).1)
    have h₂ : ρ c.longer = c.longer :=
      h _ (by simp only [BC.LftCtx.lifetimes, Finset.mem_union]; exact Or.inl (Γ.liveValid c hc).2)
    cases c
    simp_all [BC.LftConstraint.substLifetimes]
  ext x
  · simp only [BC.LftCtx.substLifetimes, Finset.mem_image]
    constructor
    · rintro ⟨y, hy, rfl⟩; rwa [hl y hy]
    · intro hx; exact ⟨x, hx, hl x hx⟩
  · simp only [BC.LftCtx.substLifetimes, Finset.mem_image]
    constructor
    · rintro ⟨y, hy, rfl⟩; rwa [hf y hy]
    · intro hx; exact ⟨x, hx, hf x hx⟩
  · simp only [BC.LftCtx.substLifetimes, Finset.mem_image]
    constructor
    · rintro ⟨c, hc', rfl⟩; rwa [hc c hc']
    · intro hx; exact ⟨x, hx, hc x hx⟩

/-- Reorg-RenameHidden keeps the weak invariant. -/
theorem Env.WeakWellFormed.rename {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : BC.LftCtx} {Ω : Env}
    {ρ : Lifetime → Lifetime} (hinj : Function.Injective ρ)
    (hfix : ∀ α ∈ Γ.lifetimes, ρ α = α) (h : Ω.WeakWellFormed D Δ Γ)
    (hc : Ω.ClosedCycles) : (Ω.rename ρ).WeakWellFormed D Δ Γ := by
  classical
  rw [Env.rename_eq_layoutSubst (Function.leftInverse_invFun hinj)]
  have h₁ := h.renameLifetimes ρ (LftSubstCompat.of_injective hinj)
    (fun α hα => hfix α (by simp [BC.LftCtx.lifetimes, hα])) hc
  rw [substLifetimes_ctx_eq_self hfix] at h₁
  exact h₁.layoutSubst ρ _

/-- Reorg-RenameHidden keeps `closed_cycles`. -/
theorem Env.ClosedCycles.rename {Ω : Env} {ρ : Lifetime → Lifetime}
    (hinj : Function.Injective ρ) (h : Ω.ClosedCycles) : (Ω.rename ρ).ClosedCycles := by
  classical
  rw [Env.rename_eq_layoutSubst (Function.leftInverse_invFun hinj)]
  exact (Env.ClosedCycles.renameLifetimes ρ h).layoutSubst ρ _

/-- Reorg-RenameHidden is the identity under `toLLBC`. -/
theorem EnvToLLBC.rename {D : BC.DeclCtx} {Δ : TyVarCtx} {Ω : Env} {Ω_l : LLBC.Env}
    {ρ : Lifetime → Lifetime} (hr : EnvToLLBC D Δ Ω Ω_l) (hm : ReorgMemory D Δ Ω)
    (hw : ∀ p ∈ Ω.bindings, p.2.WeakWellFormed D Δ) (hinj : Function.Injective ρ)
    (hΔc : Δ.TypesClosed := by types_closed) :
    EnvToLLBC D Δ (Ω.rename ρ) Ω_l := by
  classical
  rw [Env.rename_eq_layoutSubst (Function.leftInverse_invFun hinj)]
  refine (hr.substLifetimes hm ρ).layoutSubst hm.declsWf ?_ ρ _
  intro p hp
  rw [Env.bindings_substLifetimes_eq] at hp
  obtain ⟨q, hq, rfl⟩ := List.mem_map.mp hp
  exact Value.WeakWellFormed.renameLifetimes hm.declsWf ρ (hw q hq)

/-- The memory facts of the reorganization survive Reorg-RenameHidden. -/
theorem ReorgMemory.rename {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : BC.LftCtx} {Ω : Env}
    {ρ : Lifetime → Lifetime} (hD : D.WellFormed) (hΔ : TyVarCtx.WellFormed D Δ Γ)
    (hw : ∀ p ∈ Ω.bindings, p.2.WeakWellFormed D Δ) (hinj : Function.Injective ρ) :
    ReorgMemory D Δ (Ω.rename ρ) := by
  classical
  apply ReorgMemory.of_bindings hD
  intro b v hv
  rw [Env.rename_eq_layoutSubst (Function.leftInverse_invFun hinj), Env.bindings_layoutSubst,
    Env.bindings_substLifetimes_eq, List.map_map] at hv
  obtain ⟨q, hq, he⟩ := List.mem_map.mp hv
  cases he
  exact Value.MemoryWf.of_weak hD hΔ
    ((Value.WeakWellFormed.renameLifetimes hD ρ (hw q hq)).layoutSubst hD ρ _)

/-! ### Reorg-Fold under the weak invariant and `toLLBC` -/

private theorem wellFormed_of_compat {D : BC.DeclCtx} {δ : BC.TyVarCtx} (hD : D.WellFormed)
    {τ τ' : BC.Ty} (hw : τ.WellFormed D δ) (hc : BC.Compat D τ τ') : τ'.WellFormed D δ :=
  BC.Ty.WellFormed.iff_closed_L.mpr
    ⟨(BC.Compat.closed_iff hD hc).mp hw.closed, (BC.Compat.wellFormedL_iff hD hc hw.closed).mp hw.toL⟩

/-- The value folded by Fold-Value is weakly well formed: its type arguments are compatible
    with those of the constructor application, hence well formed, and its fields keep their
    compatibility with the field types. -/
theorem FoldValue.weak {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : BC.LftCtx} {ζ : Option Lifetime}
    {γs : List Lifetime} {v v' : Value} (hD : D.WellFormed) (hf : FoldValue D Δ Γ ζ γs v v')
    (hw : v.WeakWellFormed D Δ) : v'.WeakWellFormed D Δ := by
  cases hf with
  | @value T T_d n αs' τs τs' τf υs φ hv hv' hd hn hαs hlenτ hτs hγ hnd hτf hυ hfields hφ =>
      subst hv; subst hv'
      simp only [Value.WeakWellFormed] at hw
      obtain ⟨⟨Td, hd', -, -, ht, -, -, hf'⟩, hvs, hargs⟩ := hw
      obtain rfl := BC.DeclCtx.HasTypeDecl.unique hd' hd
      have hargs' : ∀ τ ∈ τs', τ.WellFormed D Δ.toBC := by
        intro τ hτ
        obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hτ
        have hj' : j < τs.length := hlenτ ▸ hj
        exact wellFormed_of_compat hD (hargs _ (List.getElem_mem hj')) (hτs j hj')
      obtain ⟨hlen₀, hfields₀⟩ := hf' _ rfl
      simp only [Value.WeakWellFormed, Option.map_some, Option.getD_some]
      have hθ : (BC.Ty.adt T (αs'.map BC.LftVar.ofOpt) τs').WellFormed D Δ.toBC :=
        BC.Ty.WellFormed.adt_iff.mpr
          ⟨⟨Td, hd, by rw [List.length_map, hαs], (hlenτ ▸ ht).symm⟩, hargs',
            fun α hα₀ => by
              obtain ⟨a, -, rfl⟩ := List.mem_map.mp hα₀
              cases a with
              | none => trivial
              | some a => trivial⟩
      refine ⟨⟨Td, hd, by simp, fun αs θ₀ h => by
          cases h
          exact ⟨hαs, ⟨αs', τs', rfl, hαs, hlenτ ▸ ht⟩, hθ, .reflOld rfl⟩,
        hlenτ ▸ ht, hn, by simp, ?_⟩, hvs, hargs'⟩
      intro τf' he
      subst τf'
      refine ⟨by rw [hlen₀, BC.TypeDecl.length_fieldTypes, BC.TypeDecl.length_fieldTypes], ?_⟩
      intro k hk hk'
      have hk₀ : k < (Td.fieldTypes n (List.replicate Td.lifetimes.length none) τs).length :=
        hlen₀ ▸ hk
      exact BC.Compat.trans (hfields₀ k hk hk₀)
        (BC.TypeDecl.fieldTypes_compat_of_args hD hd ht.symm hlenτ
          (fun τ hτ => (hargs τ hτ).toLayout) (fun τ hτ => (hargs' τ hτ).toLayout) hτs k hk₀ hk')

/-- Fold-Value keeps the BC view up to compatibility. -/
theorem FoldValue.compat_toBC {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : BC.LftCtx}
    {ζ : Option Lifetime} {γs : List Lifetime} {v v' : Value} (hD : D.WellFormed)
    (hf : FoldValue D Δ Γ ζ γs v v') (hw : v.WeakWellFormed D Δ) :
    BC.Compat D v.toBC v'.toBC := by
  have hw' := hf.weak hD hw
  apply hw.compat_of_shape hw'
  cases hf with
  | @value T T_d n αs' τs τs' τf υs φ hv hv' hd hn hαs hlenτ hτs hγ hnd hτf hυ hfields hφ =>
      subst hv; subst hv'
      have hsh : τs.map BC.Ty.shape = τs'.map BC.Ty.shape := by
        apply List.ext_getElem (by simpa using hlenτ)
        intro j hj hj'
        simp only [List.getElem_map]
        exact BC.Compat.toShape (hτs j (by simpa using hj))
      simp [Value.toBC, BC.Ty.shape, hsh]

/-- Fold-Value is the identity under `toLLBC`. -/
theorem FoldValue.toLLBC {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : BC.LftCtx}
    {ζ : Option Lifetime} {γs : List Lifetime} {v v' : Value} {w : LLBC.Value}
    (hD : D.WellFormed) (hf : FoldValue D Δ Γ ζ γs v v') (hw : v.WeakWellFormed D Δ)
    (hr : ToLLBC D Δ v w) (hΔc : Δ.TypesClosed := by types_closed) : ToLLBC D Δ v' w := by
  cases hf with
  | @value T T_d n αs' τs τs' τf υs φ hv hv' hd hn hαs hlenτ hτs hγ hnd hτf hυ hfields hφ =>
      subst hv; subst hv'
      simp only [Value.WeakWellFormed] at hw
      obtain ⟨-, -, hargs⟩ := hw
      rw [ToLLBC.cases_iff] at hr ⊢
      obtain ⟨τsl, ws, rfl, hts, hvs⟩ := hr
      refine ⟨τsl, ws, rfl, ?_, hvs⟩
      apply List.forall₂_of_length_eq_of_get (hlenτ ▸ hts.length_eq)
      intro j hj hjl
      have hj₀ : j < τs.length := hlenτ ▸ hj
      have hwj := hargs _ (List.getElem_mem hj₀)
      exact (Call.compat_layout hD hwj.toL.arityOk (hτs j hj₀)).symm.trans
        (hts.get hj₀ (hts.length_eq ▸ hj₀))

/-- A lifetime of `A`, which no nontrivial constraint targets, outlives only
    itself and the dead lifetimes. -/
private theorem lftLe_of_unconstrained {Γ : BC.LftCtx} {A : Finset BC.Lifetime}
    (hc : ∀ c ∈ Γ.constraints, c.shorter ≠ c.longer → c.longer ∉ A)
    {γ : BC.Lifetime} (hγ : γ ∈ A) {x : Option BC.Lifetime} (h : BC.LftLe Γ x (some γ)) :
    x = some γ ∨ BC.LftDead Γ x := by
  generalize hy : (some γ : Option BC.Lifetime) = y at h ⊢
  induction h with
  | refl he => exact .inl he
  | assum hmem =>
      rename_i α β
      injection hy with hγβ
      subst hγβ
      by_cases hαγ : α = γ
      · exact .inl (by rw [hαγ])
      · exact absurd hγ (hc _ hmem hαγ)
  | trans h₁ h₂ ih₁ ih₂ =>
      rcases ih₂ hy with he | hd
      · subst he
        exact ih₁ hy
      · exact .inr (hd.leDead h₁)
  | deadLe hd => exact .inr hd

/-- Killing unfrozen lifetimes targeted by no nontrivial constraint keeps every frozen lifetime
    live. -/
theorem noOutliveFrozen_of_unconstrained {Γ : BC.LftCtx} {A : Finset BC.Lifetime}
    (hfr : A ∩ Γ.frozen = ∅)
    (hc : ∀ c ∈ Γ.constraints, c.shorter ≠ c.longer → c.longer ∉ A) :
    BC.NoOutliveFrozen Γ A := by
  classical
  intro β hβ
  simp only [BC.LftLive, BC.LftCtx.kill, Finset.mem_filter]
  refine ⟨Γ.frozenLive hβ, ?_⟩
  rintro ⟨γ, hγ, hle⟩
  rcases lftLe_of_unconstrained hc hγ hle with h | h
  · injection h with hβγ
    subst hβγ
    have hmem : β ∈ A ∩ Γ.frozen := Finset.mem_inter.mpr ⟨hγ, hβ⟩
    rw [hfr] at hmem
    exact Finset.notMem_empty β hmem
  · cases h with
    | dead hdeq hn => cases hdeq; exact hn (Γ.frozenLive hβ)
    | emptyDead hdeq => cases hdeq

/-! ### Reorg-Unfold: the renaming `{η⃗ ↦ γ⃗}` agrees with a permutation -/

theorem mem_foldl_union {β : Type} (f : β → Finset Lifetime) {l : List β}
    {acc : Finset Lifetime} {x : Lifetime} :
    x ∈ l.foldl (fun acc b => acc ∪ f b) acc ↔ x ∈ acc ∨ ∃ b ∈ l, x ∈ f b := by
  induction l generalizing acc with
  | nil => simp
  | cons b l ih =>
      rw [List.foldl_cons, ih, Finset.mem_union]
      constructor
      · rintro ((h | h) | ⟨c, hc, h⟩)
        · exact Or.inl h
        · exact Or.inr ⟨b, List.mem_cons_self, h⟩
        · exact Or.inr ⟨c, List.mem_cons_of_mem _ hc, h⟩
      · rintro (h | ⟨c, hc, h⟩)
        · exact Or.inl (Or.inl h)
        · rcases List.mem_cons.mp hc with rfl | hc
          · exact Or.inl (Or.inr h)
          · exact Or.inr ⟨c, hc, h⟩

private theorem lookup_zip_mem {ηs γs : List Lifetime} {x g : Lifetime}
    (h : (ηs.zip γs).lookup x = some g) : g ∈ γs := by
  induction ηs generalizing γs with
  | nil => simp at h
  | cons η ηs ih =>
      cases γs with
      | nil => simp at h
      | cons γ γs =>
          by_cases hx : x = η
          · subst hx
            simp only [List.zip_cons_cons, List.lookup_cons, beq_self_eq_true,
              Option.some.injEq] at h
            subst h
            exact List.mem_cons_self
          · have hb : (x == η) = false := beq_eq_false_iff_ne.mpr hx
            simp only [List.zip_cons_cons, List.lookup_cons, hb] at h
            exact List.mem_cons_of_mem _ (ih h)

private theorem lookup_zip_isSome {ηs γs : List Lifetime} {x : Lifetime}
    (hlen : ηs.length = γs.length) (hx : x ∈ ηs) : ∃ g, (ηs.zip γs).lookup x = some g := by
  induction ηs generalizing γs with
  | nil => simp at hx
  | cons η ηs ih =>
      cases γs with
      | nil => simp at hlen
      | cons γ γs =>
          by_cases hxη : x = η
          · subst hxη
            exact ⟨γ, by simp only [List.zip_cons_cons, List.lookup_cons, beq_self_eq_true]⟩
          · have hb : (x == η) = false := beq_eq_false_iff_ne.mpr hxη
            simp only [List.zip_cons_cons, List.lookup_cons, hb]
            exact ih (by simpa using hlen) ((List.mem_cons.mp hx).resolve_left hxη)

private theorem lookup_zip_none {ηs γs : List Lifetime} {x : Lifetime} (hx : x ∉ ηs) :
    (ηs.zip γs).lookup x = none := by
  induction ηs generalizing γs with
  | nil => simp
  | cons η ηs ih =>
      cases γs with
      | nil => simp
      | cons γ γs =>
          have hxη : x ≠ η := fun h => hx (h ▸ List.mem_cons_self)
          have hb : (x == η) = false := beq_eq_false_iff_ne.mpr hxη
          simp only [List.zip_cons_cons, List.lookup_cons, hb]
          exact ih (fun h => hx (List.mem_cons_of_mem _ h))

private theorem lookup_zip_inj {ηs γs : List Lifetime} (hnd : γs.Nodup) {x y g : Lifetime}
    (hx : (ηs.zip γs).lookup x = some g) (hy : (ηs.zip γs).lookup y = some g) : x = y := by
  induction ηs generalizing γs with
  | nil => simp at hx
  | cons η ηs ih =>
      cases γs with
      | nil => simp at hx
      | cons γ γs =>
          have hγ : γ ∉ γs := (List.nodup_cons.mp hnd).1
          by_cases hxη : x = η
          · by_cases hyη : y = η
            · rw [hxη, hyη]
            · subst hxη
              have hb : (y == x) = false := beq_eq_false_iff_ne.mpr hyη
              simp only [List.zip_cons_cons, List.lookup_cons, beq_self_eq_true,
                Option.some.injEq] at hx
              simp only [List.zip_cons_cons, List.lookup_cons, hb] at hy
              subst hx
              exact absurd (lookup_zip_mem hy) hγ
          · have hbx : (x == η) = false := beq_eq_false_iff_ne.mpr hxη
            by_cases hyη : y = η
            · subst hyη
              simp only [List.zip_cons_cons, List.lookup_cons, beq_self_eq_true,
                Option.some.injEq] at hy
              simp only [List.zip_cons_cons, List.lookup_cons, hbx] at hx
              subst hy
              exact absurd (lookup_zip_mem hx) hγ
            · have hby : (y == η) = false := beq_eq_false_iff_ne.mpr hyη
              simp only [List.zip_cons_cons, List.lookup_cons, hbx] at hx
              simp only [List.zip_cons_cons, List.lookup_cons, hby] at hy
              exact ih (List.nodup_cons.mp hnd).2 hx hy

/-- `{η⃗ ↦ γ⃗}` is injective on a set whose lifetimes outside `η⃗` avoid the pairwise distinct
    `γ⃗`. -/
theorem renameMap_injOn {ηs γs : List Lifetime} {L : Finset Lifetime}
    (hlen : ηs.length = γs.length) (hnd : γs.Nodup) (hfresh : ∀ x ∈ L, x ∉ ηs → x ∉ γs) :
    Set.InjOn (renameMap ηs γs) L := by
  intro x hx y hy hxy
  simp only [renameMap] at hxy
  by_cases hxη : x ∈ ηs
  · obtain ⟨g, hg⟩ := lookup_zip_isSome hlen hxη
    by_cases hyη : y ∈ ηs
    · obtain ⟨g', hg'⟩ := lookup_zip_isSome hlen hyη
      rw [hg, hg', Option.getD_some, Option.getD_some] at hxy
      subst hxy
      exact lookup_zip_inj hnd hg hg'
    · rw [hg, lookup_zip_none hyη, Option.getD_some, Option.getD_none] at hxy
      subst hxy
      exact absurd (lookup_zip_mem hg) (hfresh _ hy hyη)
  · by_cases hyη : y ∈ ηs
    · obtain ⟨g', hg'⟩ := lookup_zip_isSome hlen hyη
      rw [lookup_zip_none hxη, hg', Option.getD_some, Option.getD_none] at hxy
      subst hxy
      exact absurd (lookup_zip_mem hg') (hfresh _ hx hxη)
    · rwa [lookup_zip_none hxη, lookup_zip_none hyη, Option.getD_none, Option.getD_none] at hxy

/-- A map injective on a finite set agrees there with a permutation. -/
theorem exists_perm_eqOn {L : Finset Lifetime} {f : Lifetime → Lifetime}
    (hf : Set.InjOn f L) : ∃ e : Equiv.Perm Lifetime, ∀ x ∈ L, e x = f x := by
  classical
  let U : Finset Lifetime := L ∪ L.image f
  let s : Finset U := L.attach.image (fun x => ⟨x.1, Finset.mem_union_left _ x.2⟩)
  have hcard : Fintype.card U = U.card := Fintype.card_coe U
  obtain ⟨g, hg⟩ := Finset.exists_equiv_extend_of_card_eq hcard (s := s)
    (f := fun x : U => f x.1)
    (by
      intro y hy
      obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hy
      obtain ⟨x', hx', rfl⟩ := Finset.mem_image.mp hx
      exact Finset.mem_union_right _ (Finset.mem_image_of_mem f x'.2))
    (by
      intro x hx y hy hxy
      obtain ⟨x', -, rfl⟩ := Finset.mem_image.mp (Finset.mem_coe.mp hx)
      obtain ⟨y', -, rfl⟩ := Finset.mem_image.mp (Finset.mem_coe.mp hy)
      exact Subtype.ext (hf x'.2 y'.2 hxy))
  refine ⟨Equiv.Perm.ofSubtype g, fun x hx => ?_⟩
  have hxU : x ∈ U := Finset.mem_union_left _ hx
  rw [Equiv.Perm.ofSubtype_apply_of_mem g hxU]
  exact hg ⟨x, hxU⟩ (Finset.mem_image.mpr ⟨⟨x, hx⟩, Finset.mem_attach _ _, rfl⟩)

/-! ### `ρ · v` only depends on `ρ` at `lifetimes_nl(v)` -/

private theorem optMap_congr {ρ₁ ρ₂ : Lifetime → Lifetime} {α : Option Lifetime}
    (h : ∀ x ∈ optionalLifetimeSet α, ρ₁ x = ρ₂ x) : α.map ρ₁ = α.map ρ₂ := by
  cases α with
  | none => rfl
  | some a => simp [h a (by simp [optionalLifetimeSet])]

private theorem lftSet_congr {ρ₁ ρ₂ : Lifetime → Lifetime} {Α : BC.LftSet}
    (h : ∀ x ∈ lftSetLifetimes Α, ρ₁ x = ρ₂ x) :
    Α.image (Option.map ρ₁) = Α.image (Option.map ρ₂) := by
  apply Finset.image_congr
  intro a ha
  apply optMap_congr
  intro x hx
  exact h x (Finset.mem_biUnion.mpr ⟨a, ha, hx⟩)

theorem renameBC_congr {ρ₁ ρ₂ : Lifetime → Lifetime} (τ : BC.Ty)
    (h : ∀ x ∈ τ.lifetimes, ρ₁ x = ρ₂ x) : renameBC ρ₁ τ = renameBC ρ₂ τ := by
  unfold renameBC
  exact mapOptNoLayout_congr_lifetimes (f := Option.map ρ₁) (g := Option.map ρ₂) rfl τ
    (fun x hx => by rw [Option.map_some, Option.map_some, h x hx])

private theorem renameBCs_congr {ρ₁ ρ₂ : Lifetime → Lifetime} (τs : List BC.Ty)
    (h : ∀ x ∈ τs.foldl (fun acc τ => acc ∪ τ.lifetimes) ∅, ρ₁ x = ρ₂ x) :
    τs.map (renameBC ρ₁) = τs.map (renameBC ρ₂) := by
  apply List.map_congr_left
  intro τ hτ
  exact renameBC_congr τ (fun x hx =>
    h x ((mem_foldl_union BC.Ty.lifetimes).mpr (Or.inr ⟨τ, hτ, hx⟩)))

/-- `ρ · v` only reads `ρ` at the non-layout lifetimes of a weakly well-formed `v`. -/
theorem Value.rename_congr {D : BC.DeclCtx} {Δ : TyVarCtx} {ρ₁ ρ₂ : Lifetime → Lifetime}
    (v : Value) (hw : v.WeakWellFormed D Δ) (h : ∀ x ∈ v.lifetimes, ρ₁ x = ρ₂ x) :
    v.rename ρ₁ = v.rename ρ₂ := by
  have hvs : ∀ vs : List Value, (∀ u ∈ vs, sizeOf u < sizeOf v) → Values.WeakWellFormed D Δ vs →
      (∀ x ∈ vs.foldl (fun acc u => acc ∪ u.lifetimes) ∅, ρ₁ x = ρ₂ x) →
      vs.map (Value.rename ρ₁) = vs.map (Value.rename ρ₂) := by
    intro vs hsz hws hx
    apply List.map_congr_left
    intro u hu
    have := hsz u hu
    exact Value.rename_congr u (hws.mem hu) (fun x hxu =>
      hx x ((mem_foldl_union Value.lifetimes).mpr (Or.inr ⟨u, hu, hxu⟩)))
  cases v with
  | lit => simp only [Value.rename]
  | var a u =>
      simp only [Value.WeakWellFormed] at hw
      obtain ⟨-, -, -, -, hu⟩ := hw
      simp only [Value.rename, Value.rename_congr u hu (fun x hx => h x (by simpa [Value.lifetimes] using hx))]
  | tuple vs =>
      simp only [Value.WeakWellFormed] at hw
      simp only [Value.rename]
      rw [hvs vs (fun u hu => by simp_wf; have := List.sizeOf_lt_of_mem hu; omega) hw
        (fun x hx => h x (by simpa [Value.lifetimes] using hx))]
  | mutLoan vis ℓ α₀ α τ_f τs =>
      simp only [Value.rename,
        h α₀ (by simp [Value.lifetimes]), h α (by simp [Value.lifetimes]),
        renameBC_congr τ_f (fun x hx => h x (by simp [Value.lifetimes, hx])),
        renameBCs_congr τs (fun x hx => h x (by simp [Value.lifetimes, hx]))]
  | mutBorrow ℓ α₀ α τ_p_0 τ_p u =>
      simp only [Value.WeakWellFormed] at hw
      simp only [Value.rename,
        h α₀ (by simp [Value.lifetimes]),
        optMap_congr (α := α) (fun x hx => h x (by simp [Value.lifetimes, hx])),
        renameBC_congr τ_p_0 (fun x hx => h x (by simp [Value.lifetimes, hx])),
        renameBC_congr τ_p (fun x hx => h x (by simp [Value.lifetimes, hx])),
        Value.rename_congr u hw.2.1 (fun x hx => h x (by simp [Value.lifetimes, hx]))]
  | deadMutBorrow α τ_p_0 τ_p τ_c_0 τ_c ou =>
      cases ou with
      | none =>
          simp only [Value.rename,
            optMap_congr (α := α) (fun x hx => h x (by simp [Value.lifetimes, hx])),
            renameBC_congr τ_p_0 (fun x hx => h x (by simp [Value.lifetimes, hx])),
            renameBC_congr τ_p (fun x hx => h x (by simp [Value.lifetimes, hx])),
            renameBC_congr τ_c_0 (fun x hx => h x (by simp [Value.lifetimes, hx])),
            renameBC_congr τ_c (fun x hx => h x (by simp [Value.lifetimes, hx]))]
      | some u =>
          simp only [Value.WeakWellFormed] at hw
          simp only [Value.rename,
            optMap_congr (α := α) (fun x hx => h x (by simp [Value.lifetimes, hx])),
            renameBC_congr τ_p_0 (fun x hx => h x (by simp [Value.lifetimes, hx])),
            renameBC_congr τ_p (fun x hx => h x (by simp [Value.lifetimes, hx])),
            renameBC_congr τ_c_0 (fun x hx => h x (by simp [Value.lifetimes, hx])),
            renameBC_congr τ_c (fun x hx => h x (by simp [Value.lifetimes, hx])),
            Value.rename_congr u hw.2.2.2.2.2.2.2.2
              (fun x hx => h x (by simp [Value.lifetimes, hx]))]
  | cyclicMutLoan vis ℓ Α_c α τ_f τs =>
      simp only [Value.rename,
        lftSet_congr (Α := Α_c) (fun x hx => h x (by simp [Value.lifetimes, hx])),
        optMap_congr (α := α) (fun x hx => h x (by simp [Value.lifetimes, hx])),
        renameBC_congr τ_f (fun x hx => h x (by simp [Value.lifetimes, hx])),
        renameBCs_congr τs (fun x hx => h x (by simp [Value.lifetimes, hx]))]
  | cyclicMutBorrow ℓ Α_c β τ_p_0 τ_p τ_c_0 τ_c u =>
      simp only [Value.WeakWellFormed] at hw
      simp only [Value.rename,
        lftSet_congr (Α := Α_c) (fun x hx => h x (by simp [Value.lifetimes, hx])),
        optMap_congr (α := β) (fun x hx => h x (by simp [Value.lifetimes, hx])),
        renameBC_congr τ_p_0 (fun x hx => h x (by simp [Value.lifetimes, hx])),
        renameBC_congr τ_p (fun x hx => h x (by simp [Value.lifetimes, hx])),
        renameBC_congr τ_c_0 (fun x hx => h x (by simp [Value.lifetimes, hx])),
        renameBC_congr τ_c (fun x hx => h x (by simp [Value.lifetimes, hx])),
        Value.rename_congr u hw.2.2.1 (fun x hx => h x (by simp [Value.lifetimes, hx]))]
  | pinnedMutBorrow ℓ α₀ β_c τ_p_0 τ_p τ_c u =>
      simp only [Value.WeakWellFormed] at hw
      simp only [Value.rename,
        h α₀ (by simp [Value.lifetimes]),
        optMap_congr (α := β_c) (fun x hx => h x (by simp [Value.lifetimes, hx])),
        renameBC_congr τ_p_0 (fun x hx => h x (by simp [Value.lifetimes, hx])),
        renameBC_congr τ_p (fun x hx => h x (by simp [Value.lifetimes, hx])),
        renameBC_congr τ_c (fun x hx => h x (by simp [Value.lifetimes, hx])),
        Value.rename_congr u hw.2.2.1 (fun x hx => h x (by simp [Value.lifetimes, hx]))]
  | virtualMutLoan α₀ α u τ_f τs =>
      simp only [Value.WeakWellFormed] at hw
      simp only [Value.rename,
        h α₀ (by simp [Value.lifetimes]), h α (by simp [Value.lifetimes]),
        renameBC_congr τ_f (fun x hx => h x (by simp [Value.lifetimes, hx])),
        renameBCs_congr τs (fun x hx => h x (by simp [Value.lifetimes, hx])),
        Value.rename_congr u hw.1 (fun x hx => h x (by simp [Value.lifetimes, hx]))]
  | fakeMutLoan α u =>
      simp only [Value.WeakWellFormed] at hw
      simp only [Value.rename,
        optMap_congr (α := α) (fun x hx => h x (by simp [Value.lifetimes, hx])),
        Value.rename_congr u hw (fun x hx => h x (by simp [Value.lifetimes, hx]))]
  | shrLoan vis ℓ α u =>
      simp only [Value.WeakWellFormed] at hw
      simp only [Value.rename,
        optMap_congr (α := α) (fun x hx => h x (by simp [Value.lifetimes, hx])),
        Value.rename_congr u hw (fun x hx => h x (by simp [Value.lifetimes, hx]))]
  | shrBorrow ℓ α₀ τ₀ α τ =>
      simp only [Value.rename,
        h α₀ (by simp [Value.lifetimes]),
        optMap_congr (α := α) (fun x hx => h x (by simp [Value.lifetimes, hx])),
        renameBC_congr τ₀ (fun x hx => h x (by simp [Value.lifetimes, hx])),
        renameBC_congr τ (fun x hx => h x (by simp [Value.lifetimes, hx]))]
  | deadShrBorrow α τ₀ τ ou =>
      cases ou with
      | none =>
          simp only [Value.rename,
            optMap_congr (α := α) (fun x hx => h x (by simp [Value.lifetimes, hx])),
            renameBC_congr τ₀ (fun x hx => h x (by simp [Value.lifetimes, hx])),
            renameBC_congr τ (fun x hx => h x (by simp [Value.lifetimes, hx]))]
      | some u =>
          simp only [Value.WeakWellFormed] at hw
          simp only [Value.rename,
            optMap_congr (α := α) (fun x hx => h x (by simp [Value.lifetimes, hx])),
            renameBC_congr τ₀ (fun x hx => h x (by simp [Value.lifetimes, hx])),
            renameBC_congr τ (fun x hx => h x (by simp [Value.lifetimes, hx])),
            Value.rename_congr u hw.2.2.2.2 (fun x hx => h x (by simp [Value.lifetimes, hx]))]
  | resBorrow res ℓ α₀ α τ_p τs β₀ β τ_f_0 τ_f =>
      simp only [Value.rename,
        h α₀ (by simp [Value.lifetimes]), h α (by simp [Value.lifetimes]),
        h β₀ (by simp [Value.lifetimes]),
        optMap_congr (α := β) (fun x hx => h x (by simp [Value.lifetimes, hx])),
        renameBC_congr τ_p (fun x hx => h x (by simp [Value.lifetimes, hx])),
        renameBCs_congr τs (fun x hx => h x (by simp [Value.lifetimes, hx])),
        renameBC_congr τ_f_0 (fun x hx => h x (by simp [Value.lifetimes, hx])),
        renameBC_congr τ_f (fun x hx => h x (by simp [Value.lifetimes, hx]))]
  | activatedResBorrow α τ_p β τ_f u =>
      simp only [Value.WeakWellFormed] at hw
      simp only [Value.rename,
        optMap_congr (α := α) (fun x hx => h x (by simp [Value.lifetimes, hx])),
        optMap_congr (α := β) (fun x hx => h x (by simp [Value.lifetimes, hx])),
        renameBC_congr τ_p (fun x hx => h x (by simp [Value.lifetimes, hx])),
        renameBC_congr τ_f (fun x hx => h x (by simp [Value.lifetimes, hx])),
        Value.rename_congr u hw.2.1 (fun x hx => h x (by simp [Value.lifetimes, hx]))]
  | cyclicResBorrow ℓ Α_c β₀ β τ_f_0 τ_f τ_p τs =>
      simp only [Value.rename,
        lftSet_congr (Α := Α_c) (fun x hx => h x (by simp [Value.lifetimes, hx])),
        h β₀ (by simp [Value.lifetimes]),
        optMap_congr (α := β) (fun x hx => h x (by simp [Value.lifetimes, hx])),
        renameBC_congr τ_f_0 (fun x hx => h x (by simp [Value.lifetimes, hx])),
        renameBC_congr τ_f (fun x hx => h x (by simp [Value.lifetimes, hx])),
        renameBC_congr τ_p (fun x hx => h x (by simp [Value.lifetimes, hx])),
        renameBCs_congr τs (fun x hx => h x (by simp [Value.lifetimes, hx]))]
  | resLoan res ℓ α₀ α τ_p u vis β₀ β τ_f τs =>
      simp only [Value.WeakWellFormed] at hw
      simp only [Value.rename,
        h α₀ (by simp [Value.lifetimes]), h β₀ (by simp [Value.lifetimes]),
        optMap_congr (α := α) (fun x hx => h x (by simp [Value.lifetimes, hx])),
        optMap_congr (α := β) (fun x hx => h x (by simp [Value.lifetimes, hx])),
        renameBC_congr τ_p (fun x hx => h x (by simp [Value.lifetimes, hx])),
        renameBC_congr τ_f (fun x hx => h x (by simp [Value.lifetimes, hx])),
        renameBCs_congr τs (fun x hx => h x (by simp [Value.lifetimes, hx])),
        Value.rename_congr u hw.1 (fun x hx => h x (by simp [Value.lifetimes, hx]))]
  | activatedResLoan α τ_p τ_c β τ_f u =>
      simp only [Value.WeakWellFormed] at hw
      simp only [Value.rename,
        optMap_congr (α := α) (fun x hx => h x (by simp [Value.lifetimes, hx])),
        optMap_congr (α := β) (fun x hx => h x (by simp [Value.lifetimes, hx])),
        renameBC_congr τ_p (fun x hx => h x (by simp [Value.lifetimes, hx])),
        renameBC_congr τ_c (fun x hx => h x (by simp [Value.lifetimes, hx])),
        renameBC_congr τ_f (fun x hx => h x (by simp [Value.lifetimes, hx])),
        Value.rename_congr u hw.2.1 (fun x hx => h x (by simp [Value.lifetimes, hx]))]
  | cyclicResLoan vis ℓ Α_c β₀ β τ_f τs u =>
      simp only [Value.WeakWellFormed] at hw
      simp only [Value.rename,
        lftSet_congr (Α := Α_c) (fun x hx => h x (by simp [Value.lifetimes, hx])),
        h β₀ (by simp [Value.lifetimes]), h β (by simp [Value.lifetimes]),
        renameBC_congr τ_f (fun x hx => h x (by simp [Value.lifetimes, hx])),
        renameBCs_congr τs (fun x hx => h x (by simp [Value.lifetimes, hx])),
        Value.rename_congr u hw.1 (fun x hx => h x (by simp [Value.lifetimes, hx]))]
  | box u =>
      simp only [Value.WeakWellFormed] at hw
      simp only [Value.rename,
        Value.rename_congr u hw (fun x hx => h x (by simpa [Value.lifetimes] using hx))]
  | bot ou τ =>
      cases ou with
      | none => simp only [Value.rename]
      | some u =>
          simp only [Value.WeakWellFormed] at hw
          simp only [Value.rename,
            Value.rename_congr u hw.2.1 (fun x hx => h x (by simpa [Value.lifetimes] using hx))]
  | fnPtr f τs τ_fn τ_fn_0 =>
      simp only [Value.rename,
        renameBCs_congr τs (fun x hx => h x (by simp [Value.lifetimes, hx])),
        renameBC_congr τ_fn (fun x hx => h x (by simp [Value.lifetimes, hx])),
        renameBC_congr τ_fn_0 (fun x hx => h x (by simp [Value.lifetimes, hx]))]
  | ifThenElse s b u τ_i_0 τ =>
      simp only [Value.WeakWellFormed] at hw
      simp only [Value.rename,
        renameBC_congr τ_i_0 (fun x hx => h x (by simp [Value.lifetimes, hx])),
        renameBC_congr τ (fun x hx => h x (by simp [Value.lifetimes, hx])),
        Value.rename_congr u hw.1 (fun x hx => h x (by simp [Value.lifetimes, hx]))]
  | adt T n cons αs? τs vs ηs ζ φ =>
      simp only [Value.WeakWellFormed] at hw
      obtain ⟨⟨Td, -, hcons, -⟩, hws, -⟩ := hw
      have hηs : ηs.map ρ₁ = ηs.map ρ₂ := by
        apply List.map_congr_left
        intro x hx
        exact h x (by simp [Value.lifetimes, hx])
      have hζ : ζ.map ρ₁ = ζ.map ρ₂ :=
        optMap_congr (fun x hx => h x (by simp [Value.lifetimes, hx]))
      have hvs' : vs.map (Value.rename ρ₁) = vs.map (Value.rename ρ₂) :=
        hvs vs (fun u hu => by simp_wf; have := List.sizeOf_lt_of_mem hu; omega) hws
          (fun x hx => h x (by simp [Value.lifetimes, hx]))
      cases cons with
      | true =>
          cases αs? with
          | none => simp only [Value.rename, hηs, hζ, hvs']
          | some αs => simp at hcons
      | false =>
          have hτs := renameBCs_congr (ρ₁ := ρ₁) (ρ₂ := ρ₂) τs
            (fun x hx => h x (by simp [Value.lifetimes, hx]))
          have hαs :
              αs?.map (fun ((αs, θ₀) : AdtHeader) =>
                (List.map (fun α => Option.map ρ₁ α) αs, renameBC ρ₁ θ₀)) =
              αs?.map (fun ((αs, θ₀) : AdtHeader) =>
                (List.map (fun α => Option.map ρ₂ α) αs, renameBC ρ₂ θ₀)) := by
            cases αs? with
            | none => rfl
            | some hdr =>
                obtain ⟨αs, θ₀⟩ := hdr
                simp only [Option.map_some, Option.some.injEq, Prod.mk.injEq]
                refine ⟨?_, renameBC_congr θ₀ fun x hx =>
                  h x (by simp [Value.lifetimes, headerLifetimes, hx])⟩
                apply List.map_congr_left
                intro α hα
                apply optMap_congr
                intro x hx
                apply h x
                cases α with
                | none => simp [optionalLifetimeSet] at hx
                | some a =>
                    simp only [optionalLifetimeSet, Finset.mem_singleton] at hx
                    subst hx
                    simp [Value.lifetimes, headerLifetimes, hα]
          simp only [Value.rename, hαs, hτs, hηs, hζ, hvs']
  | variants T n τs vs V =>
      simp only [Value.WeakWellFormed] at hw
      obtain ⟨-, -, hws⟩ := hw
      have hvs' : vs.map (Value.rename ρ₁) = vs.map (Value.rename ρ₂) :=
        hvs vs (fun u hu => by simp_wf; have := List.sizeOf_lt_of_mem hu; omega) hws
          (fun x hx => h x (by simp [Value.lifetimes, hx]))
      simp only [Value.rename, hvs', Value.variants.injEq, true_and]
      apply List.map_congr_left
      intro o ho
      cases o with
      | none => rfl
      | some υs =>
          simp only [Option.some.injEq]
          apply List.map_congr_left
          intro υ hυ
          exact renameBC_congr υ fun x hx => h x (by
            simp only [Value.lifetimes, Finset.mem_union]
            exact .inl (BC.Ty.mem_lifetimes_variants.mpr ⟨υs, ho, υ, hυ, hx⟩))
termination_by sizeOf v

theorem Env.rename_congr_elems {D : BC.DeclCtx} {Δ : TyVarCtx} {ρ₁ ρ₂ : Lifetime → Lifetime}
    {Ω : Env} (hw : ∀ p ∈ Ω.bindings, p.2.WeakWellFormed D Δ)
    (h : ∀ x ∈ Ω.lifetimesNl, ρ₁ x = ρ₂ x) : (Ω.rename ρ₁).elems = (Ω.rename ρ₂).elems := by
  obtain ⟨es, U⟩ := Ω
  simp only [Env.rename]
  apply List.map_congr_left
  intro e he
  cases e with
  | frame => rfl
  | binding b v =>
      have hb : (b, v) ∈ (Env.mk es U).bindings := List.mem_filterMap.mpr ⟨_, he, rfl⟩
      simp only [EnvElem.binding.injEq, true_and]
      exact Value.rename_congr v (hw _ hb) (fun x hx => h x
        ((mem_foldl_union (fun bv : Binder × Value => bv.2.lifetimes)).mpr
          (Or.inr ⟨(b, v), hb, hx⟩)))

theorem Env.rename_congr {D : BC.DeclCtx} {Δ : TyVarCtx} {ρ₁ ρ₂ : Lifetime → Lifetime}
    {Ω : Env} (hw : ∀ p ∈ Ω.bindings, p.2.WeakWellFormed D Δ)
    (h : ∀ x ∈ Ω.lifetimesNl, ρ₁ x = ρ₂ x)
    (hup : ∀ c ∈ Ω.upConstraints, ρ₁ c.shorter = ρ₂ c.shorter ∧ ρ₁ c.longer = ρ₂ c.longer) :
    Ω.rename ρ₁ = Ω.rename ρ₂ := by
  have he := Env.rename_congr_elems hw h
  cases Ω with
  | mk es U =>
      simp only [Env.rename, Env.mk.injEq] at he ⊢
      refine ⟨he, ?_⟩
      ext c
      simp only [Finset.mem_image]
      constructor
      · rintro ⟨c₀, hc₀, rfl⟩
        obtain ⟨hs, hl⟩ := hup c₀ hc₀
        exact ⟨c₀, hc₀, by simp [BC.LftConstraint.substLifetimes, hs, hl]⟩
      · rintro ⟨c₀, hc₀, rfl⟩
        obtain ⟨hs, hl⟩ := hup c₀ hc₀
        exact ⟨c₀, hc₀, by simp [BC.LftConstraint.substLifetimes, hs, hl]⟩

/-- `ρ · v` keeps weak well-formedness for an injective `ρ`. -/
theorem Value.WeakWellFormed.rename {D : BC.DeclCtx} {Δ : TyVarCtx} (hD : D.WellFormed)
    {ρ : Lifetime → Lifetime} (hinj : Function.Injective ρ) {v : Value}
    (hw : v.WeakWellFormed D Δ) : (v.rename ρ).WeakWellFormed D Δ := by
  classical
  rw [Value.rename_eq_layoutSubst (Function.leftInverse_invFun hinj)]
  exact (Value.WeakWellFormed.renameLifetimes hD ρ hw).layoutSubst hD ρ _

/-- Reorg-RenameHidden keeps the weak invariant, in any lifetime context whose type-variable
    context is well formed. -/
theorem Env.WeakWellFormed.rename_to {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ Γ' : BC.LftCtx}
    {Ω : Env} {ρ : Lifetime → Lifetime} (hinj : Function.Injective ρ)
    (hΔ : TyVarCtx.WellFormed D Δ Γ') (h : Ω.WeakWellFormed D Δ Γ) (hc : Ω.ClosedCycles) :
    (Ω.rename ρ).WeakWellFormed D Δ Γ' := by
  classical
  rw [Env.rename_eq_layoutSubst (Function.leftInverse_invFun hinj)]
  exact (h.renameLifetimes_to ρ hΔ hc).layoutSubst ρ _

theorem compat_renameBC {D : BC.DeclCtx} {δ : BC.TyVarCtx} (hD : D.WellFormed)
    (ρ : Lifetime → Lifetime) {τ : BC.Ty} (hw : τ.WellFormed D δ) :
    BC.Compat D τ (renameBC ρ τ) := by
  have hw' := renameBC_wellFormed hD ρ hw
  exact BC.Compat.ofShapeRec hw.toL hw'.toL hw.closed hw'.closed
    (BC.Ty.shape_mapOptLifetimesNoLayout _ τ).symm

/-! ### Reorg-Unfold: the unfolded value -/

/-- The constructor application written by Reorg-Unfold is weakly well formed when its type
    arguments are well formed and compatible with those of the folded value. -/
theorem unfold_weak {D : BC.DeclCtx} {Δ : TyVarCtx} (hD : D.WellFormed) {T : String} {n : Nat}
    {αs : List (Option Lifetime)} {θ₀ : BC.Ty} {τs τs' : List BC.Ty} {us : List Value}
    {ηs : List Lifetime} {ζ : Option Lifetime} {φ : Bool}
    (hw : (Value.adt T n false (some (αs, θ₀)) τs' us ηs ζ φ).WeakWellFormed D Δ)
    (hτs : ∀ τ ∈ τs, τ.WellFormed D Δ.toBC) (hlen : τs.length = τs'.length)
    (hc : ∀ j (hj : j < τs.length), BC.Compat D τs[j] τs'[j]) :
    (Value.adt T n true none τs us [] none false).WeakWellFormed D Δ := by
  simp only [Value.WeakWellFormed, Option.map_some, Option.getD_some] at hw
  obtain ⟨⟨Td, hd, -, -, ht, hn, -, hf⟩, hws, hargs'⟩ := hw
  obtain ⟨hlen₀, hfields₀⟩ := hf _ rfl
  simp only [Value.WeakWellFormed, Option.map_none, Option.getD_none]
  refine ⟨⟨Td, hd, by simp, by simp, hlen.trans ht, hn, fun _ => ⟨trivial, trivial, trivial⟩, ?_⟩, hws, hτs⟩
  intro τf he
  subst τf
  refine ⟨by rw [hlen₀, BC.TypeDecl.length_fieldTypes, BC.TypeDecl.length_fieldTypes], ?_⟩
  intro k hk hk'
  have hk₀ : k < (Td.fieldTypes n αs τs').length := hlen₀ ▸ hk
  exact BC.Compat.trans (hfields₀ k hk hk₀)
    (BC.TypeDecl.fieldTypes_compat_of_args hD hd ht.symm hlen.symm
      (fun τ hτ => (hargs' τ hτ).toLayout) (fun τ hτ => (hτs τ hτ).toLayout)
      (fun j hj => (hc j (hlen ▸ hj)).symm) k hk₀ hk')

theorem unfold_compat_toBC {D : BC.DeclCtx} {Δ : TyVarCtx} {T : String} {n : Nat}
    {αs : List (Option Lifetime)} {θ₀ : BC.Ty} {τs τs' : List BC.Ty} {us : List Value}
    {ηs : List Lifetime} {ζ : Option Lifetime} {φ : Bool}
    (hw : (Value.adt T n false (some (αs, θ₀)) τs' us ηs ζ φ).WeakWellFormed D Δ)
    (hw' : (Value.adt T n true none τs us [] none false).WeakWellFormed D Δ)
    (hlen : τs.length = τs'.length) (hc : ∀ j (hj : j < τs.length), BC.Compat D τs[j] τs'[j]) :
    BC.Compat D (Value.adt T n false (some (αs, θ₀)) τs' us ηs ζ φ).toBC
      (Value.adt T n true none τs us [] none false).toBC := by
  apply hw.compat_of_shape hw'
  have hsh : τs'.map BC.Ty.shape = τs.map BC.Ty.shape := by
    apply List.ext_getElem (by simpa using hlen.symm)
    intro j hj hj'
    simp only [List.getElem_map]
    exact (BC.Compat.toShape (hc j (by simpa using hj'))).symm
  simp [Value.toBC, BC.Ty.shape, hsh]

theorem unfold_toLLBC {D : BC.DeclCtx} {Δ : TyVarCtx} (hD : D.WellFormed) {T : String} {n : Nat}
    {αs : List (Option Lifetime)} {θ₀ : BC.Ty} {τs τs' : List BC.Ty} {us : List Value}
    {ηs : List Lifetime} {ζ : Option Lifetime} {φ : Bool} {w : LLBC.Value}
    (hw : (Value.adt T n false (some (αs, θ₀)) τs' us ηs ζ φ).WeakWellFormed D Δ)
    (hlen : τs.length = τs'.length) (hc : ∀ j (hj : j < τs.length), BC.Compat D τs[j] τs'[j])
    (hr : ToLLBC D Δ (Value.adt T n false (some (αs, θ₀)) τs' us ηs ζ φ) w)
    (hΔc : Δ.TypesClosed := by types_closed) :
    ToLLBC D Δ (Value.adt T n true none τs us [] none false) w := by
  simp only [Value.WeakWellFormed] at hw
  obtain ⟨-, -, hargs'⟩ := hw
  rw [ToLLBC.cases_iff] at hr ⊢
  obtain ⟨τsl, ws, rfl, hts, hvs⟩ := hr
  refine ⟨τsl, ws, rfl, ?_, hvs⟩
  apply List.forall₂_of_length_eq_of_get (hlen ▸ hts.length_eq)
  intro j hj hjl
  have hj' : j < τs'.length := hlen ▸ hj
  have hwj := hargs' _ (List.getElem_mem hj')
  exact (Call.compat_layout hD hwj.toL.arityOk (hc j hj).symm).symm.trans
    (hts.get hj' (hts.length_eq ▸ hj'))

end BorrowCheck.LLBCA

end
