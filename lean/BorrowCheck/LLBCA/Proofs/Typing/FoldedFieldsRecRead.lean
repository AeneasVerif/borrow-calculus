module

public import BorrowCheck.LLBCA.Proofs.Typing.FoldedFieldsRec
public import BorrowCheck.LLBCA.Proofs.Typing.MbOrigin
public import BorrowCheck.LLBCA.Reorganization

/-!
# `Value.FFAR` node by node

`Value.FFAR` (R10.3, structurally) is the root condition `Value.FFRoot` at every node reached by a
`Read`, and it survives the strict view (`Value.strictView`, which keeps every field's BC view).
-/

@[expose] public section

namespace BorrowCheck.LLBCA

open BorrowCheck.BC (LftCtx)

/-- The root condition of `Value.FFAR`: a folded ADT value with a header has its fields typed at
    the empty index against the header's field types. -/
def Value.FFRoot (D : BC.DeclCtx) (Δ : TyVarCtx) (Γ : LftCtx) : Value → Prop
  | .adt T n cons hd τs vs ηs ζ _ =>
      ∀ (αs : List (Option Lifetime)) (θ₀ : BC.Ty) (T_d : BC.TypeDecl),
        cons = false → hd = some (αs, θ₀) → D.HasTypeDecl T T_d →
        ∀ k (hk : k < vs.length) (hk' : k < (T_d.fieldTypesExists n αs τs (ηs.map some)).length),
          HasType D Δ (Γ.killOpt ζ) ∅ vs[k] (T_d.fieldTypesExists n αs τs (ηs.map some))[k]
  | _ => True

section
variable {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx}

private theorem Values.FFAR_iff_get {vs : List Value} :
    Values.FFAR D Δ Γ vs ↔ ∀ (f : Nat) (c : Value), vs[f]? = some c → c.FFAR D Δ Γ := by
  constructor
  · intro h f c hc
    obtain ⟨hf, rfl⟩ := List.getElem?_eq_some_iff.mp hc
    exact h.get f hf
  · intro h
    exact Values.FFAR.of_get fun k hk => h k _ (List.getElem?_eq_getElem hk)

/-- `Value.FFAR` is the root condition and `Value.FFAR` of every child. -/
theorem Value.FFAR_iff_children {v : Value} :
    v.FFAR D Δ Γ ↔ v.FFRoot D Δ Γ ∧ ∀ e c, v.childAt e = some c → c.FFAR D Δ Γ := by
  cases v with
  | lit | mutLoan | cyclicMutLoan | shrBorrow | resBorrow | cyclicResBorrow | fnPtr =>
      simp [Value.FFAR, Value.FFRoot, Value.childAt]
  | deadMutBorrow α p₀ p c₀ c ov =>
      cases ov with
      | none => simp [Value.FFAR, Value.FFRoot, Value.childAt]
      | some w =>
          simp only [Value.FFAR, Value.FFRoot, true_and]
          refine ⟨fun h e c hc => ?_, fun h => h .bot w rfl⟩
          cases e with
          | bot => simp only [Value.childAt, Option.some.injEq] at hc; exact hc ▸ h
          | var | deref | loan | cycle | field | ifThenElse => simp [Value.childAt] at hc
  | deadShrBorrow α τ₀ τ ov =>
      cases ov with
      | none => simp [Value.FFAR, Value.FFRoot, Value.childAt]
      | some w =>
          simp only [Value.FFAR, Value.FFRoot, true_and]
          refine ⟨fun h e c hc => ?_, fun h => h .bot w rfl⟩
          cases e with
          | bot => simp only [Value.childAt, Option.some.injEq] at hc; exact hc ▸ h
          | var | deref | loan | cycle | field | ifThenElse => simp [Value.childAt] at hc
  | bot ov τ =>
      cases ov with
      | none => simp [Value.FFAR, Value.FFRoot, Value.childAt]
      | some w =>
          simp only [Value.FFAR, Value.FFRoot, true_and]
          refine ⟨fun h e c hc => ?_, fun h => h .bot w rfl⟩
          cases e with
          | bot => simp only [Value.childAt, Option.some.injEq] at hc; exact hc ▸ h
          | var | deref | loan | cycle | field | ifThenElse => simp [Value.childAt] at hc
  | var x w =>
      simp only [Value.FFAR, Value.FFRoot, true_and]
      refine ⟨fun h e c hc => ?_, fun h => h .var w rfl⟩
      cases e with
      | var => simp only [Value.childAt, Option.some.injEq] at hc; exact hc ▸ h
      | deref | loan | cycle | bot | field | ifThenElse => simp [Value.childAt] at hc
  | box w =>
      simp only [Value.FFAR, Value.FFRoot, true_and]
      refine ⟨fun h e c hc => ?_, fun h => h .deref w rfl⟩
      cases e with
      | deref => simp only [Value.childAt, Option.some.injEq] at hc; exact hc ▸ h
      | var | loan | cycle | bot | field | ifThenElse => simp [Value.childAt] at hc
  | mutBorrow ℓ α₀ α p₀ p w =>
      simp only [Value.FFAR, Value.FFRoot, true_and]
      refine ⟨fun h e c hc => ?_, fun h => h .deref w rfl⟩
      cases e with
      | deref => simp only [Value.childAt, Option.some.injEq] at hc; exact hc ▸ h
      | var | loan | cycle | bot | field | ifThenElse => simp [Value.childAt] at hc
  | pinnedMutBorrow ℓ α₀ β p₀ p c₀ w =>
      simp only [Value.FFAR, Value.FFRoot, true_and]
      refine ⟨fun h e c hc => ?_, fun h => h .deref w rfl⟩
      cases e with
      | deref => simp only [Value.childAt, Option.some.injEq] at hc; exact hc ▸ h
      | var | loan | cycle | bot | field | ifThenElse => simp [Value.childAt] at hc
  | cyclicMutBorrow ℓ Α_c β p₀ p c₀ c₁ w =>
      simp only [Value.FFAR, Value.FFRoot, true_and]
      refine ⟨fun h e c hc => ?_, fun h => h .cycle w rfl⟩
      cases e with
      | cycle => simp only [Value.childAt, Option.some.injEq] at hc; exact hc ▸ h
      | var | deref | loan | bot | field | ifThenElse => simp [Value.childAt] at hc
  | virtualMutLoan α₀ α w f ts =>
      simp only [Value.FFAR, Value.FFRoot, true_and]
      refine ⟨fun h e c hc => ?_, fun h => h .loan w rfl⟩
      cases e with
      | loan => simp only [Value.childAt, Option.some.injEq] at hc; exact hc ▸ h
      | var | deref | cycle | bot | field | ifThenElse => simp [Value.childAt] at hc
  | fakeMutLoan α w =>
      simp only [Value.FFAR, Value.FFRoot, true_and]
      refine ⟨fun h e c hc => ?_, fun h => h .loan w rfl⟩
      cases e with
      | loan => simp only [Value.childAt, Option.some.injEq] at hc; exact hc ▸ h
      | var | deref | cycle | bot | field | ifThenElse => simp [Value.childAt] at hc
  | shrLoan vis ℓ α w =>
      simp only [Value.FFAR, Value.FFRoot, true_and]
      refine ⟨fun h e c hc => ?_, fun h => h .loan w rfl⟩
      cases e with
      | loan => simp only [Value.childAt, Option.some.injEq] at hc; exact hc ▸ h
      | var | deref | cycle | bot | field | ifThenElse => simp [Value.childAt] at hc
  | resLoan res ℓ α₀ α p w vis β₀ β f ts =>
      simp only [Value.FFAR, Value.FFRoot, true_and]
      refine ⟨fun h e c hc => ?_, fun h => h .loan w rfl⟩
      cases e with
      | loan => simp only [Value.childAt, Option.some.injEq] at hc; exact hc ▸ h
      | var | deref | cycle | bot | field | ifThenElse => simp [Value.childAt] at hc
  | activatedResLoan α p c₀ β f w =>
      simp only [Value.FFAR, Value.FFRoot, true_and]
      refine ⟨fun h e c hc => ?_, fun h => h .loan w rfl⟩
      cases e with
      | loan => simp only [Value.childAt, Option.some.injEq] at hc; exact hc ▸ h
      | var | deref | cycle | bot | field | ifThenElse => simp [Value.childAt] at hc
  | activatedResBorrow α p β f w =>
      simp only [Value.FFAR, Value.FFRoot, true_and]
      refine ⟨fun h e c hc => ?_, fun h => h .loan w rfl⟩
      cases e with
      | loan => simp only [Value.childAt, Option.some.injEq] at hc; exact hc ▸ h
      | var | deref | cycle | bot | field | ifThenElse => simp [Value.childAt] at hc
  | cyclicResLoan ℓ Α_c α β₀ β f ts w =>
      simp only [Value.FFAR, Value.FFRoot, true_and]
      refine ⟨fun h e c hc => ?_, fun h => h .loan w rfl⟩
      cases e with
      | loan => simp only [Value.childAt, Option.some.injEq] at hc; exact hc ▸ h
      | var | deref | cycle | bot | field | ifThenElse => simp [Value.childAt] at hc
  | ifThenElse s b w τ₀ τ =>
      simp only [Value.FFAR, Value.FFRoot, true_and]
      refine ⟨fun h e c hc => ?_, fun h => h .ifThenElse w rfl⟩
      cases e with
      | ifThenElse => simp only [Value.childAt, Option.some.injEq] at hc; exact hc ▸ h
      | var | deref | loan | cycle | bot | field => simp [Value.childAt] at hc
  | tuple vs | variants _ _ _ vs _ =>
      simp only [Value.FFAR, Value.FFRoot, true_and]
      rw [Values.FFAR_iff_get]
      refine ⟨fun h e c hc => ?_, fun h f c hc => h (.field f) c hc⟩
      cases e with
      | field f => exact h f c hc
      | var | deref | loan | cycle | bot | ifThenElse => simp [Value.childAt] at hc
  | adt T n cons hd τs vs ηs ζ φ =>
      simp only [Value.FFAR, Value.FFRoot]
      rw [Values.FFAR_iff_get]
      refine and_congr_right fun _ => ⟨fun h e c hc => ?_, fun h f c hc => h (.field f) c hc⟩
      cases e with
      | field f => exact h f c hc
      | var | deref | loan | cycle | bot | ifThenElse => simp [Value.childAt] at hc

/-- `Value.FFAR` is the root condition at every reachable node. -/
theorem Value.FFAR_iff_read {v : Value} :
    v.FFAR D Δ Γ ↔ ∀ P u, Read v P u → u.FFRoot D Δ Γ := by
  induction hs : sizeOf v using Nat.strong_induction_on generalizing v with
  | h n ih =>
      subst hs
      rw [Value.FFAR_iff_children]
      constructor
      · rintro ⟨hroot, hch⟩ P u hr
        cases P with
        | nil =>
            cases Read.det hr (.base rfl rfl)
            exact hroot
        | cons e P =>
            obtain ⟨c, hc, hcr⟩ := Read.cons_iff.mp hr
            exact (ih (sizeOf c) (Value.sizeOf_childAt hc) rfl).mp (hch e c hc) P u hcr
      · intro h
        refine ⟨h [] v (.base rfl rfl), fun e c hc => ?_⟩
        exact (ih (sizeOf c) (Value.sizeOf_childAt hc) rfl).mpr fun P u hr =>
          h (e :: P) u (Read.cons_iff.mpr ⟨c, hc, hr⟩)

/-- `Value.FFAR` passes to a reachable node. -/
theorem Value.FFAR.read {v u : Value} {P : PathElems} (h : v.FFAR D Δ Γ) (hr : Read v P u) :
    u.FFAR D Δ Γ :=
  Value.FFAR_iff_read.mpr fun _ _ hu => Value.FFAR_iff_read.mp h _ _ (hr.append hu)

private theorem Values.strictView_eq_map_m486 (vs : List Value) :
    Values.strictView vs = vs.map Value.strictView := by
  induction vs with
  | nil => rfl
  | cons v vs ih => simp only [Values.strictView, List.map_cons, ih]

/-- The root condition of the strict view of a node that is not a hidden empty shared wrapper:
    the strict view keeps the node's shape, header and fields' BC views. -/
theorem Value.FFRoot.strictView {x : Value} (h : x.FFRoot D Δ Γ)
    (hx : ∀ ℓ u, x ≠ .shrLoan false ℓ none u) : x.strictView.FFRoot D Δ Γ := by
  cases x with
  | adt T n cons hd τs vs ηs ζ φ =>
      simp only [Value.strictView, Value.FFRoot] at h ⊢
      intro αs θ₀ T_d hc hhd hT k hk hk'
      have hlen : (Values.strictView vs).length = vs.length := by
        simp [Values.strictView_eq_map_m486]
      have hget : (Values.strictView vs)[k] = (vs[k]'(by omega)).strictView := by
        simp [Values.strictView_eq_map_m486]
      have h' := h αs θ₀ T_d hc hhd hT k (by omega) hk'
      unfold HasType at h' ⊢
      rw [hget, Value.strictView_toBC]
      exact h'
  | shrLoan vis ℓ α w =>
      cases vis with
      | true => simp [Value.strictView, Value.FFRoot]
      | false =>
          cases α with
          | none => exact absurd rfl (hx ℓ w)
          | some a => simp [Value.strictView, Value.FFRoot]
  | tuple | mutBorrow | virtualMutLoan | fakeMutLoan | resLoan | activatedResLoan
  | activatedResBorrow | box | ifThenElse | variants =>
      simp [Value.strictView, Value.FFRoot]
  | lit | var | mutLoan | cyclicMutLoan | cyclicMutBorrow | pinnedMutBorrow | shrBorrow
  | resBorrow | cyclicResLoan | cyclicResBorrow | fnPtr =>
      simp [Value.strictView, Value.FFRoot]
  | deadMutBorrow α p₀ p c₀ c ov =>
      cases ov with
      | none => simp [Value.strictView, Value.FFRoot]
      | some w => simp [Value.strictView, Value.FFRoot]
  | deadShrBorrow α τ₀ τ ov =>
      cases ov with
      | none => simp [Value.strictView, Value.FFRoot]
      | some w => simp [Value.strictView, Value.FFRoot]
  | bot ov τ =>
      cases ov with
      | none => simp [Value.strictView, Value.FFRoot]
      | some w => simp [Value.strictView, Value.FFRoot]

/-- **R10.3 survives the strict view** (`Value.strictView_read_back`). -/
theorem Value.FFAR.strictView {v : Value} (h : v.FFAR D Δ Γ) : v.strictView.FFAR D Δ Γ := by
  refine Value.FFAR_iff_read.mpr fun P u hu => ?_
  obtain ⟨Q, x, hr, hx, -⟩ := Value.strictView_read_back hu
  have hroot := Value.FFAR_iff_read.mp h Q x hr
  rcases hx with rfl | ⟨rfl, hne⟩
  · exact hroot
  · exact hroot.strictView hne

/-- The root condition along a context weakening (`BC.Ctx.Le`). -/
theorem Value.FFRoot.mono {Γ' : LftCtx} {x : Value} (hle : BC.Ctx.Le Γ Γ')
    (h : x.FFRoot D Δ Γ) : x.FFRoot D Δ Γ' := by
  cases x with
  | adt T n cons hd τs vs ηs ζ φ =>
      intro αs θ₀ T_d hc hhd hT k hk hk'
      exact (h αs θ₀ T_d hc hhd hT k hk hk').mono (hle.kill ζ)
  | lit | var | tuple | mutLoan | mutBorrow | deadMutBorrow | cyclicMutLoan | cyclicMutBorrow
  | pinnedMutBorrow | virtualMutLoan | fakeMutLoan | shrLoan | shrBorrow | deadShrBorrow
  | resBorrow | activatedResBorrow | cyclicResBorrow | resLoan | activatedResLoan | cyclicResLoan
  | box | bot | fnPtr | ifThenElse | variants => trivial

/-- **R10.3 along a context weakening** (G1: a killed lifetime, an added constraint, an
    equivalent context): the field typings move to the weaker context. -/
theorem Value.FFAR.mono {Γ' : LftCtx} {v : Value} (hle : BC.Ctx.Le Γ Γ')
    (h : v.FFAR D Δ Γ) : v.FFAR D Δ Γ' :=
  Value.FFAR_iff_read.mpr fun P u hu => (Value.FFAR_iff_read.mp h P u hu).mono hle

/-- **R10.3 across the end of a set of lifetimes** (`Γ.kill Α`, Reorg-End's context change). -/
theorem Value.FFAR.kill {v : Value} (h : v.FFAR D Δ Γ) (Alpha : Finset Lifetime) :
    v.FFAR D Δ (Γ.kill Alpha) :=
  h.mono (BC.Ctx.Le.killSet_self Γ Alpha)

/-- **R10.3 of a freshly folded value** (G0, LLBCα `Fold`, `FoldValue`): the new fold's fields are
    typed at `∅` in `Γ.kill ζ` by the rule's own premise, which moves to any weakening `Γ'` of the
    fold's context; below the fold, the constructed value's own R10.3. -/
theorem FoldValue.ffar {Γ' : LftCtx} {ζ : Option Lifetime} {γs : List Lifetime} {v v' : Value}
    (h : FoldValue D Δ Γ ζ γs v v') (hle : BC.Ctx.Le Γ Γ') (hv : v.FFAR D Δ Γ') :
    v'.FFAR D Δ Γ' := by
  cases h with
  | value hv₀ hv₁ hT _ _ _ _ _ _ hτf _ hty _ =>
      subst hv₀ hv₁ hτf
      refine ⟨fun αs θ₀ T_d _ hhd hT' k hk hk' => ?_, hv.2⟩
      simp only [Option.some.injEq, Prod.mk.injEq] at hhd
      obtain ⟨rfl, rfl⟩ := hhd
      obtain rfl := hT.unique hT'
      exact (hty k hk hk').mono (hle.kill ζ)

/-- **R10.3 across an index-free header re-choice** (Subtype-Adt's variance premises): the
    fields, typed at `∅` against the old header's field types, are typed at `∅` against the new
    ones, since `fieldTypesExists_subtype` holds at every index. Covers the transport's
    Subtype-Adt case, LOWER (dead lifetime arguments to `∅`), RAISE-DR and the variance disjunct
    of the header re-choices (`reports/bc3-wC-m485.md` C2). -/
theorem Value.FFRoot.reheadVariance {T : String} {n : Nat} {αs αs' : List (Option Lifetime)}
    {θ₀ θ₀' : BC.Ty} {τs τs' : List BC.Ty} {vs : List Value} {ηs : List Lifetime}
    {ζ : Option Lifetime} {φ φ' : Bool} {T_d : BC.TypeDecl}
    (hT : D.HasTypeDecl T T_d) (hok : BC.SubstWfOk D T_d Δ.toBC τs τs')
    (hlenα : αs.length = αs'.length)
    (hα : ∀ i (hi : i < αs.length), BC.LftComp Γ (T_d.lftVariance i) αs[i] (αs'[i]'(hlenα ▸ hi)))
    (hlenτ : τs.length = τs'.length)
    (hτ : ∀ j (hj : j < τs.length),
      BC.SubtypeMV D Δ.toBC Γ (T_d.adtMode j .regular) (T_d.tyVarVariance j) τs[j]
        (τs'[j]'(hlenτ ▸ hj)))
    (hargs : ∀ v ∈ τs, v.WellFormed D Δ.toBC) (hargs' : ∀ v ∈ τs', v.WellFormed D Δ.toBC)
    (h : (Value.adt T n false (some (αs, θ₀)) τs vs ηs ζ φ).FFRoot D Δ Γ) :
    (Value.adt T n false (some (αs', θ₀')) τs' vs ηs ζ φ').FFRoot D Δ Γ := by
  intro αs₁ θ₁ T_d' _ hhd hT' k hk hk'
  simp only [Option.some.injEq, Prod.mk.injEq] at hhd
  obtain ⟨rfl, rfl⟩ := hhd
  obtain rfl := hT.unique hT'
  have hfs := BC.TypeDecl.fieldTypesExists_subtype (Α := ∅) (γs := ηs.map some) (n := n)
    (hok.decls.consistent hT) (hok.decls.wfVarianceCond hT) (hok.decls.wellFormedCtors hT)
    (hok.decls.wfCall hT) hok hlenα hα hlenτ hτ hargs hargs'
  have hk₀ : k < (T_d.fieldTypesExists n αs τs (ηs.map some)).length := by
    simpa only [BC.TypeDecl.length_fieldTypesExists] using hk'
  exact BC.Subtype.trans (h αs θ₀ T_d rfl rfl hT k hk hk₀)
    ((hfs k hk₀).mono (BC.Ctx.Le.kill_self Γ ζ))

/-- **A fold's field rewritten, re-checked at `∅`** (the generic cascade / pass move inside a
    fold field, `reports/bc3-wC-m485.md` C3): the node condition is kept when the new field is
    typed at `∅` against the field type. -/
theorem Value.FFRoot.setField {T : String} {n : Nat} {cons : Bool} {hd : Option AdtHeader}
    {τs : List BC.Ty} {vs : List Value} {ηs : List Lifetime} {ζ : Option Lifetime} {φ : Bool}
    {j : Nat} {f' : Value}
    (h : (Value.adt T n cons hd τs vs ηs ζ φ).FFRoot D Δ Γ)
    (hf : ∀ (αs : List (Option Lifetime)) (θ₀ : BC.Ty) (T_d : BC.TypeDecl),
      cons = false → hd = some (αs, θ₀) → D.HasTypeDecl T T_d →
      ∀ (hj : j < (T_d.fieldTypesExists n αs τs (ηs.map some)).length),
        HasType D Δ (Γ.killOpt ζ) ∅ f' (T_d.fieldTypesExists n αs τs (ηs.map some))[j]) :
    (Value.adt T n cons hd τs (vs.set j f') ηs ζ φ).FFRoot D Δ Γ := by
  intro αs θ₀ T_d hc hhd hT k hk hk'
  have hk₀ : k < vs.length := by simpa using hk
  by_cases hkj : k = j
  · subst hkj
    simp only [List.getElem_set_self]
    exact hf αs θ₀ T_d hc hhd hT hk'
  · simp only [List.getElem_set_ne (Ne.symm hkj)]
    exact h αs θ₀ T_d hc hhd hT k hk₀ hk'

/-- **A fold's field rewritten by a lifetime-end step** (G3): the end steps come with a BC step
    back at `∅` (`Value.EndTransform.subtypeBack`: the new view is below the old one with no
    enclosing shared loan), which composes with the old field typing at `∅`. -/
theorem Value.FFRoot.setField_back {T : String} {n : Nat} {cons : Bool} {hd : Option AdtHeader}
    {τs : List BC.Ty} {vs : List Value} {ηs : List Lifetime} {ζ : Option Lifetime} {φ : Bool}
    {j : Nat} {f' : Value} (hj : j < vs.length)
    (h : (Value.adt T n cons hd τs vs ηs ζ φ).FFRoot D Δ Γ)
    (hback : BC.Subtype D Δ.toBC Γ ∅ f'.toBC (vs[j]'hj).toBC) :
    (Value.adt T n cons hd τs (vs.set j f') ηs ζ φ).FFRoot D Δ Γ :=
  h.setField fun αs θ₀ T_d hc hhd hT hj' =>
    BC.Subtype.trans (hback.mono (BC.Ctx.Le.kill_self Γ ζ)) (h αs θ₀ T_d hc hhd hT j hj hj')

/-- **R10.3 of a fold whose field is rewritten** (`Value.FFRoot.setField` with the new field's own
    R10.3). -/
theorem Value.FFAR.setField {T : String} {n : Nat} {cons : Bool} {hd : Option AdtHeader}
    {τs : List BC.Ty} {vs : List Value} {ηs : List Lifetime} {ζ : Option Lifetime} {φ : Bool}
    {j : Nat} {f' : Value}
    (h : (Value.adt T n cons hd τs vs ηs ζ φ).FFAR D Δ Γ)
    (hroot : (Value.adt T n cons hd τs (vs.set j f') ηs ζ φ).FFRoot D Δ Γ)
    (hf' : f'.FFAR D Δ Γ) :
    (Value.adt T n cons hd τs (vs.set j f') ηs ζ φ).FFAR D Δ Γ := by
  refine ⟨hroot, Values.FFAR.of_get fun k hk => ?_⟩
  have hk₀ : k < vs.length := by simpa using hk
  by_cases hkj : k = j
  · subst hkj
    simpa only [List.getElem_set_self] using hf'
  · simpa only [List.getElem_set_ne (Ne.symm hkj)] using h.2.get k hk₀

/-- **R10.3 along a structural value map** (G1: lifetime substitution, renaming): a map commuting
    with `Value.childAt` and keeping the node condition keeps R10.3. -/
theorem Value.FFAR.map {Γ' : LftCtx} {f : Value → Value}
    (hch : ∀ v e, (f v).childAt e = (v.childAt e).map f)
    (hroot : ∀ v, v.FFRoot D Δ Γ → (f v).FFRoot D Δ Γ') :
    ∀ {v : Value}, v.FFAR D Δ Γ → (f v).FFAR D Δ Γ' := by
  intro v
  induction hs : sizeOf v using Nat.strong_induction_on generalizing v with
  | h n ih =>
      subst hs
      intro h
      obtain ⟨hr, hc⟩ := Value.FFAR_iff_children.mp h
      refine Value.FFAR_iff_children.mpr ⟨hroot v hr, fun e c' hc' => ?_⟩
      rw [hch] at hc'
      obtain ⟨c, hcv, rfl⟩ := Option.map_eq_some_iff.mp hc'
      exact ih (sizeOf c) (Value.sizeOf_childAt hcv) rfl (hc e c hcv)

/-- `Value.FFKept` up to the strict view of the target. -/
theorem Value.FFKept.strictView {v w : Value} (h : v.FFKept D Δ Γ w) :
    v.FFAR D Δ Γ → w.strictView.FFAR D Δ Γ :=
  fun hv => (h.2 hv).strictView

end

end BorrowCheck.LLBCA

end
