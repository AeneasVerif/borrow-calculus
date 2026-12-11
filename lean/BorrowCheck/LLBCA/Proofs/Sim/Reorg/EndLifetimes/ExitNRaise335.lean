module

public import BorrowCheck.LLBCA.Proofs.Sim.Reorg.EndLifetimes.ExitLower

/-!
# NRAISE: re-choosing the type arguments of a stale nested folded header (round m335A, R2⁺)

`reports/bc3-wI-m334.md` cp. 5 (crate KW-AFC-N, gap k of m267C / m331C T4(k)): a folded value `K₁`
nested in the field `k` of a folded value `K` keeps its fold-time header when `K`'s header is raised
(Subtype-Adt folded→folded keeps the fields), so the field type `K` gives `K₁`'s position (its image)
can be strictly above `K₁`'s own header. ActLOWER / SYNC below `K₁` re-check against `K₁`'s stale
field types, and fail. **NRAISE** (`Env.NestedRaiseStep_m334I`, m334I's name): in the CURRENT frame,
`K₁`'s type arguments `τs₁` are re-chosen as `τs'₁` (in practice: those of the image), its fields
kept — LLBCα Subtype-Adt folded→folded (`Subtype.raiseFoldedHeader_m335A`, the type-argument twin of
`Subtype.lowerFoldedHeader`: the fields re-typed by the declared variance,
`BC.TypeDecl.fieldTypesExists_subtype`), `K`'s header kept (BC view kept), the new field re-checked
against `K`'s field type (the premise). The step is current-frame only and records (CF) at the
written position, and `K₁`'s lifetime arguments are kept. Round m446B (NRAISE-B,
`reports/bc3-wC-m442.md`): the former clause "the new type arguments keep the old ones' erased
shape" is DELETED — its one reader (the End kit's landing pair) uses the current-frame transport
`updateCur_m350B` instead, and the LLBCα leaf already carries Subtype-Adt's `Compat`.
-/

@[expose] public section

namespace BorrowCheck.LLBCA

/-- **The type-argument twin of `Subtype.lowerFoldedHeader`** (round m335A): the type arguments of
    an unanchored folded value may move along their declared variance (`hτ`, the premise of
    Subtype-Adt), its lifetime arguments and initial header kept. LLBCα Subtype-Adt folded→folded
    with the fields Refl; the fields are re-checked against the new field types by
    `BC.TypeDecl.fieldTypesExists_subtype`, and `θ₀ ⊑ T<αs; τs'>` by transitivity. -/
theorem Subtype.raiseFoldedHeader_m335A {D : BC.DeclCtx} (hD : D.WellFormed) {Δ : TyVarCtx}
    {Γ : BC.LftCtx} {Α : BC.LftSet} {ad : Bool} {T : String} {n : Nat}
    {αs : List (Option Lifetime)} {θ₀ : BC.Ty} {τs τs' : List BC.Ty} {vs : List Value}
    {ηs : List Lifetime} {φ : Bool} {T_d : BC.TypeDecl} (hT : D.HasTypeDecl T T_d)
    (hlenτ : τs.length = τs'.length)
    (hτ : ∀ j (hj : j < τs.length), BC.SubtypeMV D Δ.toBC Γ (T_d.adtMode j .regular)
      (T_d.tyVarVariance j) τs[j] (τs'[j]'(hlenτ ▸ hj)))
    (hτwf' : ∀ v ∈ τs', BC.Ty.WellFormed D Δ.toBC v)
    (hwf : (Value.adt T n false (some (αs, θ₀)) τs vs ηs none φ).WellFormed D Δ Γ Α ad) :
    (∀ Λ, Subtype D Δ Γ Α Λ (.adt T n false (some (αs, θ₀)) τs vs ηs none φ)
      (.adt T n false (some (αs, θ₀)) τs' vs ηs none φ)) ∧
    (Value.adt T n false (some (αs, θ₀)) τs' vs ηs none φ).WellFormed D Δ Γ Α ad := by
  obtain ⟨T_d', hT', hcons, hhdr, hτs, hn, hc1, hc2, hlen, hcompat, hty, hvs, hτwf⟩ := hwf
  cases hT.unique hT'
  simp only [Bool.false_eq_true, if_false, Option.map_some, Option.getD_some] at hlen hcompat hty
  obtain ⟨hαlen, hθ, hθwf, hsh⟩ := hhdr αs θ₀ rfl
  have hα : ∀ i (hi : i < αs.length), BC.LftComp Γ (T_d.lftVariance i) αs[i] αs[i] :=
    fun i _ => BC.LftComp.of_deadToEmpty _ (.inl rfl)
  have hH : BC.Subtype D Δ.toBC Γ Α (.adt T (αs.map BC.LftVar.ofOpt) τs)
      (.adt T (αs.map BC.LftVar.ofOpt) τs') :=
    .adtOld rfl rfl hT rfl hα hlenτ hτ
  have hτs' : τs'.length = T_d.typeVars.length := hlenτ ▸ hτs
  have hok : BC.SubstWfOk D T_d Δ.toBC τs τs' :=
    ⟨hD, hτs.symm, hτs'.symm, fun v hv => (hτwf v hv).toL, fun v hv => (hτwf' v hv).toL,
      List.ext_getElem (by simpa using hlenτ) fun j hj _ => by
        simp only [List.getElem_map]
        exact (hτ j (by simpa using hj)).toShape,
      fun v hv => (hτwf v hv).closed, fun v hv => (hτwf' v hv).closed⟩
  have hfs := BC.TypeDecl.fieldTypesExists_subtype (Α := Α) (γs := ηs.map some) (n := n)
    (hD.consistent hT) (hD.wfVarianceCond hT) (hD.wellFormedCtors hT) (hD.wfCall hT) hok rfl hα
    hlenτ hτ hτwf hτwf'
  have hlenF : (T_d.fieldTypesExists n αs τs' (ηs.map some)).length =
      (T_d.fieldTypesExists n αs τs (ηs.map some)).length := by
    simp only [BC.TypeDecl.length_fieldTypesExists]
  have hnew : ∀ k (hk : k < vs.length) (hk' : k < (T_d.fieldTypesExists n αs τs' (ηs.map some)).length),
      CompatType D vs[k] (T_d.fieldTypesExists n αs τs' (ηs.map some))[k] ∧
      HasType D Δ (Γ.killOpt none) Α vs[k] (T_d.fieldTypesExists n αs τs' (ηs.map some))[k] := by
    intro k hk hk'
    have hk₀ : k < (T_d.fieldTypesExists n αs τs (ηs.map some)).length := hlenF ▸ hk'
    have hsub := hfs k hk₀
    refine ⟨.trans (hcompat k hk hk₀) (BC.Subtype.toCompat hD hsub
      (BC.TypeDecl.fieldTypesExists_wellFormed_of_args hD hT hτs.symm hτwf k hk₀)), ?_⟩
    exact BC.Subtype.trans (hty trivial k hk hk₀) hsub
  have hwf' : (Value.adt T n false (some (αs, θ₀)) τs' vs ηs none φ).WellFormed D Δ Γ Α ad := by
    refine ⟨T_d, hT, by simp, fun a t h => ?_, hτs', hn, hc1, hc2, ?_, ?_, ?_, hvs, hτwf'⟩
    · cases h
      exact ⟨hαlen, hθ, hθwf, BC.SharedSubtype.trans hD hθwf hsh hH.toShared⟩
    · simpa [hlenF] using hlen
    · simpa using fun k hk hk' => (hnew k hk hk').1
    · simpa using fun k hk hk' => (hnew k hk hk').2
  refine ⟨fun Λ => ?_, hwf'⟩
  refine .adt rfl rfl (by simp) (by simp) hlenτ (fun j hj => ?_)
    (fun _ _ _ _ h h' => ?_) (fun _ => ⟨rfl, rfl⟩) (by simp) (by simp) (fun h => absurd rfl h)
    rfl (fun j _ => .refl rfl)
    (fun _ => ⟨T_d, αs, θ₀, rfl, by simp, hT, hαlen, hn, (hc2 rfl).1,
      fieldsσ_of_fieldTypesExists fun τf hτf j hj hj' => by
        subst hτf; exact (hnew j hj hj').2⟩)
  · have hw₀ := hτwf _ (List.getElem_mem hj)
    have hw₁ := hτwf' _ (List.getElem_mem (hlenτ ▸ hj))
    exact (BC.Compat.iff_shape hw₀.toL hw₁.toL hw₀.closed hw₁.closed).mpr (hτ j hj).toShape
  · cases h
    cases h'
    refine ⟨rfl, ?_⟩
    simpa only [List.bind_eq_flatMap, List.pure_def, ← List.map_eq_flatMap] using hH

/-- The children of an ADT value do not depend on its header and type arguments. -/
theorem Value.childAt_adt_headerTy_m335A {T : String} {n : Nat} {cons : Bool}
    {h h' : Option (List (Option Lifetime) × BC.Ty)} {τs τs' : List BC.Ty} {vs : List Value}
    {ηs : List Lifetime} {ζ : Option Lifetime} {φ : Bool} (e : PathElem) :
    (Value.adt T n cons h' τs' vs ηs ζ φ).childAt e = (Value.adt T n cons h τs vs ηs ζ φ).childAt e := by
  cases e with
  | deref | loan | bot | var | cycle | field | ifThenElse => rfl

/-- ADT values keep their walk shape across a change of the header and type arguments. -/
theorem Value.walkShape_adt_headerTy_m335A (T : String) (n : Nat) (cons : Bool)
    (h h' : Option (List (Option Lifetime) × BC.Ty)) (τs τs' : List BC.Ty) (vs : List Value)
    (ηs : List Lifetime) (ζ : Option Lifetime) (φ : Bool) :
    (Value.adt T n cons h τs vs ηs ζ φ).WalkShape (.adt T n cons h' τs' vs ηs ζ φ) where
  child e := by cases e with | deref | loan | bot | var | cycle | field | ifThenElse => simp [Value.childAt]
  source e := by cases e with | deref | loan | bot | var | cycle | field | ifThenElse => simp [Value.forgetSourceAt]
  keep e _ h := by cases e with | _ => simp [Value.forgetSourceAt] at h
  hard := by simp [Value.hardInitLfts]
  ctor := rfl
  fold := rfl
  init := by simp [Value.ownInitLfts]

/-- The walk of NRAISE's leaf: the ADT node is crossed, its fields are kept. -/
theorem Value.walkTree_headerTy_m335A (T : String) (n : Nat) (cons : Bool)
    (h h' : Option (List (Option Lifetime) × BC.Ty)) (τs τs' : List BC.Ty) (vs : List Value)
    (ηs : List Lifetime) (ζ : Option Lifetime) (φ : Bool) :
    Nonempty {t : Value.WalkTree (.adt T n cons h τs vs ηs ζ φ) (.adt T n cons h' τs' vs ηs ζ φ) //
      t.WrapGood []} := by
  refine ⟨⟨.node (Value.walkShape_adt_headerTy_m335A T n cons h h' τs τs' vs ηs ζ φ)
    (fun e c c' _ hc hc' =>
      have hcc : c = c' :=
        Option.some.inj (hc.symm.trans ((Value.childAt_adt_headerTy_m335A e).symm.trans hc'))
      hcc ▸ .same c), fun P' x hcr hx => ?_⟩⟩
  cases hcr with
  | node => exact .inr rfl
  | @child _ _ _ _ e₁ c₁ c₁' _ hc₁ hc₁' P₁ hcr₁ =>
      obtain ⟨d, hd, hdx⟩ := Read.cons_iff.mp hx
      have hdc : c₁ = d := Option.some.inj (hc₁.symm.trans hd)
      subst hdc
      have e3 : c₁ = c₁' :=
        Option.some.inj (hc₁.symm.trans ((Value.childAt_adt_headerTy_m335A e₁).symm.trans hc₁'))
      subst e3
      exact .inl ((Value.WalkTree.wrapGood_same (P := P₁ ++ [.bot]) P₁ x hcr₁ hdx).resolve_right
        (by simp))

/-- An ADT value whose header and type arguments are replaced keeps the mutable-borrow links. -/
theorem Value.mutBorrowLinked_headerTy_m335A {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : BC.LftCtx}
    {Ω : Env} {T : String} {n : Nat} {cons : Bool}
    {h h' : Option (List (Option Lifetime) × BC.Ty)} {τs τs' : List BC.Ty} {vs : List Value}
    {ηs : List Lifetime} {ζ : Option Lifetime} {φ : Bool}
    (hl : (Value.adt T n cons h τs vs ηs ζ φ).MutBorrowLinked D Δ Γ Ω) :
    (Value.adt T n cons h' τs' vs ηs ζ φ).MutBorrowLinked D Δ Γ Ω := by
  intro Q ℓ' α_b₀ α_b τ_p_0' τ_p' v_c hr
  cases Q with
  | nil => cases hr.det (.base rfl rfl)
  | cons e Q =>
      obtain ⟨c, hc, hrc⟩ := Read.cons_iff.mp hr
      exact hl (Read.cons_iff.mpr ⟨c, (Value.childAt_adt_headerTy_m335A e) ▸ hc, hrc⟩)

/-- An ADT value whose header and type arguments are replaced keeps the shared-borrow links. -/
theorem Value.sharedBorrowLinked_headerTy_m335A {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : BC.LftCtx}
    {Ω : Env} {T : String} {n : Nat} {cons : Bool}
    {h h' : Option (List (Option Lifetime) × BC.Ty)} {τs τs' : List BC.Ty} {vs : List Value}
    {ηs : List Lifetime} {ζ : Option Lifetime} {φ : Bool}
    (hl : (Value.adt T n cons h τs vs ηs ζ φ).SharedBorrowLinked D Δ Γ Ω) :
    (Value.adt T n cons h' τs' vs ηs ζ φ).SharedBorrowLinked D Δ Γ Ω := by
  intro Q ℓ' β₀ τ₀ β τ hr
  cases Q with
  | nil => cases hr.det (.base rfl rfl)
  | cons e Q =>
      obtain ⟨c, hc, hrc⟩ := Read.cons_iff.mp hr
      exact hl (Read.cons_iff.mpr ⟨c, (Value.childAt_adt_headerTy_m335A e) ▸ hc, hrc⟩)

/-- **NRAISE below a folded value** (round m335A; m334I's `Env.NestedRaiseStep_m334I`, restricted to
    the current frame): in the named binding `i` of the CURRENT frame, the
    folded value `K` is read at `Q` along a folded spine; inside its field `k`, the unanchored folded
    value `K₁` at the loan spine `P` gets the lifetime arguments `αs'₁` and the type arguments
    `τs'₁`, its initial header and fields kept, by the LLBCα subtyping `K₁ ≤ K₁'` at its index (in
    practice `Subtype.raiseFoldedHeader_m335A`, or `Subtype.relaxFoldedHeader` when the lifetime
    arguments move too), `K₁'` well formed and its type and lifetime arguments valid there; the
    nodes on `P` with a hard initial lifetime have it frozen or hidden; the new field re-checks
    against `K`'s field type; and (CF) holds at the written position.
    **Round m420A (NRAISE-L, `reports/bc3-wI-m414.md` rank 1):** generalized in place from the type
    arguments only to the lifetime arguments too (`αs₁ ↦ αs'₁`, new conjunct `∀ a ∈ αs'₁,
    BC.LftValid (Env.hctx Γ Ω) a`): crate HBV-L's `W<'j> ↦ W<∅>` with `'j` hidden (live), which
    LOWER (dead ↦ `∅`) cannot write. The m335A step is the instance `αs'₁ := αs₁`
    (`Env.nestedRaise_m335A`).
    **Round m446B (NRAISE-B, `reports/bc3-wC-m442.md` cp. 2c):** the clause
    `τs'₁.map eraseLifetimes = τs₁.map eraseLifetimes` is deleted: the re-typing may change the
    erased shape of the type arguments (a `⊥` in a type argument: crate HBV-NBI of
    `reports/bc3-wI-m439.md`).
    **Round m525B (H0 of `reports/bc3-wI-m523.md`):** the hard-initial-lifetime clause is asked in
    OUTER frames only (as m449B's ActNORM clause); NRAISE being current-frame only, it is vacuous.
    Its one reader, `Env.OuterRevealedCovered` in `Env.RetargetFacts.nestedRaiseStep_m335A`, is
    kept by a current-frame write without it. A live reservation on `P` (crate HBV-RA of
    `reports/bc3-wI-m523.md`) no longer blocks the step. -/
def Env.NestedRaiseStep_m334I (D : BC.DeclCtx) (Δ : TyVarCtx) (Γ : BC.LftCtx) (i : Nat)
    (Ω Ω' : Env) : Prop :=
  ∃ (x : String) (root out : Value) (Q : PathElems) (T : String) (n : Nat)
    (αs : List (Option Lifetime)) (θ₀ : BC.Ty) (τs : List BC.Ty) (vs : List Value)
    (ηs : List Lifetime) (ζ : Option Lifetime) (φ : Bool) (k : Nat) (hk : k < vs.length)
    (P : PathElems) (T₁ : String) (n₁ : Nat) (αs₁ αs'₁ : List (Option Lifetime))
    (θ₁ : BC.Ty) (τs₁ τs'₁ : List BC.Ty) (vs₁ : List Value) (ηs₁ : List Lifetime) (φ₁ : Bool)
    (f' : Value),
    Ω.bindings[i]? = some (.named x, root) ∧
    root.FoldedSpineAlong Q ∧ Read root Q (.adt T n false (some (αs, θ₀)) τs vs ηs ζ φ) ∧
    Write root Q (.adt T n false (some (αs, θ₀)) τs (vs.set k f') ηs ζ φ) out ∧
    (Value.adt T n false (some (αs, θ₀)) τs vs ηs ζ φ).WellFormed D Δ (Env.hctx Γ Ω)
      (Value.alphaAt (Env.hctx Γ Ω) ∅ root Q) ∧
    vs[k].LoanSpineAlong false P ∧
    Read vs[k] P (.adt T₁ n₁ false (some (αs₁, θ₁)) τs₁ vs₁ ηs₁ none φ₁) ∧
    Write vs[k] P (.adt T₁ n₁ false (some (αs'₁, θ₁)) τs'₁ vs₁ ηs₁ none φ₁) f' ∧
    (∀ Λ, Subtype D Δ (Env.hctx Γ Ω)
      (Value.alphaAt (Env.hctx Γ Ω) (Value.alphaAt (Env.hctx Γ Ω) ∅ root Q) vs[k] P) Λ
      (.adt T₁ n₁ false (some (αs₁, θ₁)) τs₁ vs₁ ηs₁ none φ₁)
      (.adt T₁ n₁ false (some (αs'₁, θ₁)) τs'₁ vs₁ ηs₁ none φ₁)) ∧
    (Value.adt T₁ n₁ false (some (αs'₁, θ₁)) τs'₁ vs₁ ηs₁ none φ₁).WellFormed D Δ (Env.hctx Γ Ω)
      (Value.alphaAt (Env.hctx Γ Ω) (Value.alphaAt (Env.hctx Γ Ω) ∅ root Q) vs[k] P) ∧
    (∀ τ ∈ τs'₁, τ.ValidLifetimes (Env.hctx Γ Ω)) ∧
    (∀ a ∈ αs'₁, BC.LftValid (Env.hctx Γ Ω) a) ∧
    (Ω.curFrame.bindings.length ≤ i → ∀ P' S x, P = P' ++ S → Read vs[k] P' x →
      vs[k].ForgetFreeAlong P' → ∀ a ∈ x.hardInitLfts, a ∈ Γ.frozen ∨ a ∈ Ω.hidden) ∧
    (∀ T_d, D.HasTypeDecl T T_d →
      ∀ (hk' : k < (T_d.fieldTypesExists n αs τs (ηs.map some)).length),
        BC.Subtype D Δ.toBC ((Env.hctx Γ Ω).killOpt ζ) (Value.alphaAt (Env.hctx Γ Ω) ∅ root Q)
          f'.toBC (T_d.fieldTypesExists n αs τs (ηs.map some))[k]) ∧
    i < Ω.curFrame.bindings.length ∧
    Env.CrossNonSubj_m230I Γ Ω ⟨i, Q ++ .field k :: P⟩ ∧
    Ω' = Ω.update i out

private theorem nraise_vav_getElem {Γ : BC.LftCtx} :
    ∀ {vs : List Value}, Values.AllValidLifetimes Γ vs →
      ∀ k (hk : k < vs.length), vs[k].AllValidLifetimes Γ
  | [], _, k, hk => by simp at hk
  | _ :: _, h, 0, _ => h.1
  | _ :: _, h, k + 1, hk => nraise_vav_getElem h.2 k (by simpa using hk)

private theorem nraise_vav_set {Γ : BC.LftCtx} {w : Value} (hw : w.AllValidLifetimes Γ) :
    ∀ {vs : List Value}, Values.AllValidLifetimes Γ vs → ∀ k,
      Values.AllValidLifetimes Γ (vs.set k w)
  | [], _, _ => by simp [Values.AllValidLifetimes]
  | _ :: _, h, 0 => ⟨hw, h.2⟩
  | _ :: _, h, k + 1 => ⟨h.1, nraise_vav_set hw h.2 k⟩

/-- **One NRAISE is a `Reorg-Subtype`** keeping the structural invariants and the BC view (as
    `Env.LowerStepAtDepthF.reorg`, with the leaf given). -/
theorem Env.NestedRaiseStep_m334I.reorg {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : BC.LftCtx}
    {i : Nat} {Ω Ω' : Env}
    (hwf : Env.WellFormedAndLive D Δ Γ Ω) (hhw : Env.HiddenWf Γ Ω) (hacyc : Ω.BorrowDepAcyclic)
    (hcc : Ω.ClosedCycles) (h : Env.NestedRaiseStep_m334I D Δ Γ i Ω Ω') :
    Reorg D Δ Γ Ω Γ Ω' ∧ Env.WellFormedAndLive D Δ Γ Ω' ∧ Ω'.BorrowDepAcyclic ∧
      Ω'.ClosedCycles ∧ Ω'.toBC = Ω.toBC ∧
      RetargetedBindings D Δ Γ Ω Ω.loanSet Ω.bindings Ω'.bindings ∧
      Ω'.hidden = Ω.hidden ∧ Ω'.anchors = Ω.anchors := by
  obtain ⟨x, root, out, Q, T, n, αs, θ₀, τs, vs, ηs, ζ, φ, k, hk, P, T₁, n₁, αs₁, αs'₁, θ₁, τs₁,
    τs'₁, vs₁, ηs₁, φ₁, f', hget, hQ, hrK, hwK, hwfK, hP, hrc, hwP, hleafSub, hleafWf, hvalτ, hvalα,
    -, hre, -, -, rfl⟩ := h
  have hD : D.WellFormed := hwf.declsWf
  set Γh := Env.hctx Γ Ω
  set ΑK := Value.alphaAt Γh ∅ root Q
  have hmem : (BC.Binder.named x, root) ∈ Ω.bindings := List.mem_of_getElem? hget
  have hl : Ω.lookup i = some root := by simp [Env.lookup, hget]
  have hrootRead : EnvRead Ω ⟨i, []⟩ root := .base hl (.base rfl rfl)
  have hwfRoot := hwf.bindingsWf _ hmem
  have halRoot : root.AllValidLifetimes Γh := hwf.allLive_read_hctx hrootRead
  have hHL : root.HiddenLive Γh := fun η hη =>
    (Env.hctx_live_mem_iff Γ Ω η).mpr (.inr (hrootRead.hidden_subset η hη))
  have hrf : EnvRead Ω ⟨i, Q ++ [.field k]⟩ vs[k] :=
    EnvRead.append (EnvRead.base (π := ⟨i, Q⟩) hl hrK)
      (Read.cons_iff.mpr ⟨vs[k], by simp [Value.childAt, hk], .base rfl rfl⟩)
  have hHLf : vs[k].HiddenLive Γh := fun η hη =>
    (Env.hctx_live_mem_iff Γ Ω η).mpr (.inr (hrf.hidden_subset η hη))
  obtain ⟨hwff, hfield⟩ := hwfK.foldedField hk
  have hsubf : ∀ Λ', Ω.loanSet ⊆ Λ' → Subtype D Δ Γh ΑK Λ' vs[k] f' := fun Λ' hΛ' =>
    Subtype.write_spine hD P hP (fun h _ => by cases h) hwff hrc hwP
      (hrf.loanSet_subset.trans hΛ') fun Λ'' _ => hleafSub Λ''
  have hwff' : f'.WellFormed D Δ Γh ΑK :=
    hwP.wellFormed_strict hwff (hwff.subtype (hHL := hHLf) hD (hsubf _ subset_rfl)) hleafWf
  have hfty : ∀ T_d, D.HasTypeDecl T T_d →
      ∀ (hk' : k < (T_d.fieldTypesExists n αs τs (ηs.map some)).length),
        BC.Compat D f'.toBC (T_d.fieldTypesExists n αs τs (ηs.map some))[k] ∧
        BC.Subtype D Δ.toBC (Γh.killOpt ζ) ΑK f'.toBC
          (T_d.fieldTypesExists n αs τs (ηs.map some))[k] := by
    intro T_d hT hk'
    obtain ⟨hcf, -⟩ := hfield T_d hT hk'
    exact ⟨.trans (BC.Compat.symm
      (Subtype.weak_compat (hsubf _ subset_rfl) hD (hwff.weak hD)).2) hcf, hre T_d hT hk'⟩
  obtain ⟨hwfK', -⟩ := Value.WellFormed.replaceFoldedField (Λ := Ω.loanSet) hwfK hk hfty
    hwff' hsubf
  have hto : (Value.adt T n false (some (αs, θ₀)) τs (vs.set k f') ηs ζ φ).toBC =
      (Value.adt T n false (some (αs, θ₀)) τs vs ηs ζ φ).toBC := Value.toBC_wrapFoldedField k _
  have hs : Subtype D Δ Γh ∅ Ω.loanSet root out :=
    Subtype.congr_of_toBC_eq hD Q hQ hrK hwK hto hwfRoot.to_allowDead (fun Λ' hΛ' =>
      (Value.WellFormed.replaceFoldedField (Λ := Λ') hwfK hk hfty hwff'
        fun Λ'' h => hsubf Λ'' (hΛ'.trans h)).2) _ subset_rfl
  have hwfOut := hwK.wellFormed_strict hwfRoot (hwfRoot.subtype (hHL := hHL) hD hs) hwfK'
  have halK : (Value.adt T n false (some (αs, θ₀)) τs vs ηs ζ φ).AllValidLifetimes Γh :=
    halRoot.read hrK
  obtain ⟨ha₁, ha₂, ha₃, ha₄, ha₅⟩ := halK
  have half : vs[k].AllValidLifetimes Γh := nraise_vav_getElem ha₅ k hk
  have half' : f'.AllValidLifetimes Γh := half.write hwP (by
    obtain ⟨-, -, h3, h4, h5⟩ := half.read hrc
    exact ⟨hvalα, hvalτ, h3, h4, h5⟩)
  have halOut := halRoot.write hwK
    (show (Value.adt T n false (some (αs, θ₀)) τs (vs.set k f') ηs ζ φ).AllValidLifetimes Γh from
      ⟨ha₁, ha₂, ha₃, ha₄, nraise_vav_set half' ha₅ k⟩)
  have hmbK : (Value.adt T n false (some (αs, θ₀)) τs vs ηs ζ φ).MutBorrowLinked D Δ Γh Ω :=
    hwf.mutBorrowLinked_hctx_of_envRead (EnvRead.base (π := ⟨i, Q⟩) hl hrK)
  have hsbK : (Value.adt T n false (some (αs, θ₀)) τs vs ηs ζ φ).SharedBorrowLinked D Δ Γh Ω :=
    hwf.sharedBorrowLinked_hctx_of_envRead (EnvRead.base (π := ⟨i, Q⟩) hl hrK)
  have hmbf : vs[k].MutBorrowLinked D Δ Γh Ω := hwf.mutBorrowLinked_hctx_of_envRead hrf
  have hsbf : vs[k].SharedBorrowLinked D Δ Γh Ω := hwf.sharedBorrowLinked_hctx_of_envRead hrf
  have hrcE : EnvRead Ω ⟨i, (Q ++ [.field k]) ++ P⟩
      (.adt T₁ n₁ false (some (αs₁, θ₁)) τs₁ vs₁ ηs₁ none φ₁) :=
    EnvRead.append hrf hrc
  have hmbf' : f'.MutBorrowLinked D Δ Γh Ω := hwP.mutBorrowLinked hmbf
    (Value.mutBorrowLinked_headerTy_m335A (hwf.mutBorrowLinked_hctx_of_envRead hrcE))
  have hsbf' : f'.SharedBorrowLinked D Δ Γh Ω := hwP.sharedBorrowLinked hsbf
    (Value.sharedBorrowLinked_headerTy_m335A (hwf.sharedBorrowLinked_hctx_of_envRead hrcE))
  have hmbK' : (Value.adt T n false (some (αs, θ₀)) τs (vs.set k f') ηs ζ φ).MutBorrowLinked
      D Δ Γh Ω := fun hr => by
    rcases Read.of_replaceFoldedField hk hr (fun _ _ _ _ _ _ _ _ _ h => by cases h) with
      ⟨Q', hQ'⟩ | ⟨R, hR⟩
    · exact hmbK hQ'
    · exact hmbf' hR
  have hsbK' : (Value.adt T n false (some (αs, θ₀)) τs (vs.set k f') ηs ζ φ).SharedBorrowLinked
      D Δ Γh Ω := fun hr => by
    rcases Read.of_replaceFoldedField hk hr (fun _ _ _ _ _ _ _ _ _ h => by cases h) with
      ⟨Q', hQ'⟩ | ⟨R, hR⟩
    · exact hsbK hQ'
    · exact hsbf' hR
  have hmbOut : out.MutBorrowLinked D Δ Γh Ω :=
    hwK.mutBorrowLinked (hwf.mutBorrowLinked_hctx_of_envRead hrootRead) hmbK'
  have hsbOut : out.SharedBorrowLinked D Δ Γh Ω :=
    hwK.sharedBorrowLinked (hwf.sharedBorrowLinked_hctx_of_envRead hrootRead) hsbK'
  have hb := RetargetedBindings.updateNamed hwf hget rfl hs halOut hwfOut hmbOut hsbOut
    (Value.ACKept.of_anchors (hwK.anchors_of_anchors hrK
      (Value.anchors_setField hk (hwP.anchors_of_anchors hrc ⟨id, id⟩))))
  have hwf' := hb.wellFormedAndLive_of_hidden_eq hD (hwf.mono_allowDead)
  have hvv := Env.VariantsValid.update_of_hiddenWf_m637 hwf'.allLive hhw hget hb.hidden_eq
    (hwK.toBC_congr hrK hto)
  exact ⟨Reorg.single (DirectReorg.subtype rfl (hb.envSubtype (Env.frames_update _ _ _).symm)
      hwf'.allLive hvv),
    hwf', hb.borrowDepAcyclic hD hwf.toWellFormed hwf'.toWellFormed hacyc,
    hcc.update_subtype hl hs, Env.toBC_update_of_toBC hl (hwK.toBC_congr hrK hto),
    hb, hb.hidden_eq, hb.anchors_eq⟩

/-- An NRAISE inside the field `k` of a folded value read at `Q` keeps the unreserved loans. -/
theorem Write.resKept_nraise_m335A {root out f' : Value} {Q P : PathElems} {T : String}
    {n : Nat} {αs : List (Option Lifetime)} {θ₀ : BC.Ty} {τs : List BC.Ty}
    {vs : List Value} {ηs : List Lifetime} {ζ : Option Lifetime} {φ : Bool} {k : Nat}
    {T₁ : String} {n₁ : Nat} {h₁ h'₁ : Option (List (Option Lifetime) × BC.Ty)}
    {τs₁ τs'₁ : List BC.Ty} {vs₁ : List Value} {ηs₁ : List Lifetime} {ζ₁ : Option Lifetime}
    {φ₁ : Bool} (hk : k < vs.length)
    (hrK : Read root Q (.adt T n false (some (αs, θ₀)) τs vs ηs ζ φ))
    (hwK : Write root Q (.adt T n false (some (αs, θ₀)) τs (vs.set k f') ηs ζ φ) out)
    (hrc : Read vs[k] P (.adt T₁ n₁ false h₁ τs₁ vs₁ ηs₁ ζ₁ φ₁))
    (hwP : Write vs[k] P (.adt T₁ n₁ false h'₁ τs'₁ vs₁ ηs₁ ζ₁ φ₁) f') : root.ResKept out := by
  have hget : vs[k]? = some vs[k] := List.getElem?_eq_getElem hk
  have hwK' : Write (.adt T n false (some (αs, θ₀)) τs vs ηs ζ φ) (.field k :: P)
      (.adt T₁ n₁ false h'₁ τs'₁ vs₁ ηs₁ ζ₁ φ₁)
      (.adt T n false (some (αs, θ₀)) τs (vs.set k f') ηs ζ φ) :=
    .fieldAdt rfl hget rfl rfl hwP
  have hrK' : Read (.adt T n false (some (αs, θ₀)) τs vs ηs ζ φ) (.field k :: P)
      (.adt T₁ n₁ false h₁ τs₁ vs₁ ηs₁ ζ₁ φ₁) := .fieldAdt rfl hget rfl hrc
  exact hwK.resKept_of fun r hr => by
    obtain rfl := hr.det hrK
    exact hwK'.resKept_of fun r' hr' x hx => by
      obtain rfl := hr'.det hrK'
      simpa [Value.resFalseLoans] using hx

/-- **NRAISE, retarget data** (as `Env.RetargetFacts.lowerStepAtDepthF`). -/
theorem Env.RetargetFacts.nestedRaiseStep_m335A {D : BC.DeclCtx} {Δ : TyVarCtx}
    {Γ : BC.LftCtx} {i : Nat} {Ω Ω' : Env} (hinv : Env.SimInvariantCore D Δ Γ Ω)
    (h : Env.NestedRaiseStep_m334I D Δ Γ i Ω Ω') :
    Reorg D Δ Γ Ω Γ Ω' ∧ Env.RetargetFacts D Δ Γ Ω Ω' ∧ Ω'.toBC = Ω.toBC ∧
      Ω'.anchors = Ω.anchors := by
  have hwf : Env.WellFormedAndLive D Δ Γ Ω := by
    simpa only [Env.consAnonList_nil] using hinv.core.wellFormedAndLive
  obtain ⟨hr, -, -, -, hto, hb, hh, ha⟩ :=
    h.reorg hwf hinv.hiddenWf hinv.borrowDepAcyclic hinv.closedCycles
  obtain ⟨x, root, out, Q, T, n, αs, θ₀, τs, vs, ηs, ζ, φ, k, hk, P, T₁, n₁, αs₁, αs'₁, θ₁, τs₁,
    τs'₁, vs₁, ηs₁, φ₁, f', hget, -, hrK, hwK, -, -, hrc, hwP, -, -, -, -, -, -, hcur, -,
    rfl⟩ := h
  have hctK : (Value.adt T n false (some (αs, θ₀)) τs vs ηs ζ φ).IsContentContainer := by
    simp [Value.IsContentContainer]
  have hwe : Write root (Q ++ [.field k]) f' out :=
    Write.append hrK (.fieldAdt rfl (List.getElem?_eq_getElem hk) rfl rfl (.base rfl rfl)) hwK
  have hto' : out.toBC = root.toBC := Write.toBC_through hwe hrK hctK
  have hin' : out.initLfts = root.initLfts :=
    Write.initLfts_congr hwK hrK (by rw [Value.IsContentContainer.initLfts_eq hctK,
      Value.IsContentContainer.initLfts_eq (by simp [Value.IsContentContainer])])
  have horc : Env.OuterRevealedCovered D Δ Γ (Ω.update i out) :=
    hinv.outerRevealedCovered.of_outFrames_hctx
      (fun p hp => by rwa [Env.outFrames_bindings_update_of_lt Ω i out hcur] at hp)
      (fun a => by rw [hh]) hb.hctx_eq
  exact ⟨hr, Env.RetargetFacts.updateAny hinv.hiddenWf hget hb hh hto' hin'
    (Write.resKept_nraise_m335A hk hrK hwK hrc hwP) horc
    (fun _ => Value.AnchStep_m155I.fold_m158I hrK hwK), hto, ha⟩

/-- **NRAISE keeps the FKS-free part of `sim_inv`** (as
    `Env.LowerStepAtDepthF.simInvariantCore_outer`). -/
theorem Env.NestedRaiseStep_m334I.simInvariantCore {D : BC.DeclCtx} {Δ : TyVarCtx}
    {Γ : BC.LftCtx} {i : Nat} {Ω Ω' : Env} (hinv : Env.SimInvariantCore D Δ Γ Ω)
    (h : Env.NestedRaiseStep_m334I D Δ Γ i Ω Ω') :
    Reorg D Δ Γ Ω Γ Ω' ∧ Env.SimInvariantCore D Δ Γ Ω' ∧ Ω'.toBC = Ω.toBC ∧
      Ω'.hidden = Ω.hidden ∧ Ω'.anchors = Ω.anchors := by
  obtain ⟨hr, hf, hto, ha⟩ := Env.RetargetFacts.nestedRaiseStep_m335A hinv h
  exact ⟨hr, hf.simInvariantCore hinv, hto, hf.hidden, ha⟩

end BorrowCheck.LLBCA

end
