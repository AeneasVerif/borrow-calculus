module

public import BorrowCheck.LLBCA.Proofs.Sim.Reorg.FoldLeafStep

/-!
# P-RELAX and P-DEMOTE as fold-pass steps

`reports/bc3-inv-rlrec.md` §6.1 (P-RELAX, "LOWER-τ", crate RRN), R27.14 (P-DEMOTE). Both are
instances of the generic leaf rewrite below a folded value (`Env.LeafStepAtDepthF`):

* **P-RELAX** re-types the header of a nested unanchored folded value `F`, lifetime arguments and
  **type arguments**, to an instance above it along the declared variances (in the pass: the
  enclosing fold's field-type view at `F`'s position): LLBCα Subtype-Adt folded→folded with `θ₀`
  kept (`Subtype.relaxFoldedHeader`, the generalization of `Subtype.lowerFoldedHeader` from the
  lifetime arguments to the type arguments).
* **P-DEMOTE** demotes a reserved loan with a current (`RL(true) ↦ RL(false, ∅, vis)`), with the
  data of `Env.DemoteStepAtDepthF` but **P37 guarded to outer frames**
  (`Env.DemoteStepAtDepthFG`; w3's `Env.DemoteStepAtDepthF` keeps the unguarded P37).

Proof-only; no rule or invariant changes.
-/

@[expose] public section

namespace BorrowCheck.LLBCA

/-! ### P-RELAX: the leaf -/

/-- **P-RELAX's leaf** (`reports/bc3-inv-rlrec.md` §6.1): the header of an unanchored folded value
    may move, lifetime arguments and type arguments, along the declared variances (BC
    Subtype-Adt's premises). LLBCα Subtype-Adt folded→folded with `θ₀` kept; the fields are
    re-checked against the new field types (`BC.TypeDecl.fieldTypes_subtype`), and
    `θ₀ ⊑ T<αs', τs'>` by transitivity. -/
theorem Subtype.relaxFoldedHeader {D : BC.DeclCtx} (hD : D.WellFormed) {Δ : TyVarCtx}
    {Γ : BC.LftCtx} {Α : BC.LftSet} {ad : Bool} {T : String} {n : Nat}
    {αs αs' : List (Option Lifetime)} {θ₀ : BC.Ty} {τs τs' : List BC.Ty} {vs : List Value}
    {ηs : List Lifetime} {φ : Bool} {T_d : BC.TypeDecl} (hT : D.HasTypeDecl T T_d)
    (hlenα : αs.length = αs'.length)
    (hα : ∀ i (hi : i < αs.length), BC.LftComp Γ (T_d.lftVariance i) αs[i] (αs'[i]'(hlenα ▸ hi)))
    (hlenτ : τs.length = τs'.length)
    (hτ : ∀ j (hj : j < τs.length), BC.SubtypeMV D Δ.toBC Γ (T_d.adtMode j .regular)
      (T_d.tyVarVariance j) τs[j] (τs'[j]'(hlenτ ▸ hj)))
    (hcτ : ∀ j (hj : j < τs.length), BC.Compat D τs[j] (τs'[j]'(hlenτ ▸ hj)))
    (hτ'wf : ∀ v ∈ τs', v.WellFormed D Δ.toBC)
    (hwf : (Value.adt T n false (some (αs, θ₀)) τs vs ηs none φ).WellFormed D Δ Γ Α ad) :
    (∀ Λ, Subtype D Δ Γ Α Λ (.adt T n false (some (αs, θ₀)) τs vs ηs none φ)
      (.adt T n false (some (αs', θ₀)) τs' vs ηs none φ)) ∧
    (Value.adt T n false (some (αs', θ₀)) τs' vs ηs none φ).WellFormed D Δ Γ Α ad := by
  obtain ⟨T_d', hT', hcons, hhdr, hτs, hn, hc1, hc2, hlen, hcompat, hty, hvs, hτwf⟩ := hwf
  cases hT.unique hT'
  simp only [Bool.false_eq_true, if_false, Option.map_some, Option.getD_some] at hlen hcompat hty
  obtain ⟨hαlen, hθ, hθwf, hsh⟩ := hhdr αs θ₀ rfl
  have hH : BC.Subtype D Δ.toBC Γ Α (.adt T (αs.map BC.LftVar.ofOpt) τs)
      (.adt T (αs'.map BC.LftVar.ofOpt) τs') :=
    .adt rfl rfl hT hlenα hlenτ hα hτ
  have hshape : τs.map BC.Ty.shape = τs'.map BC.Ty.shape := by
    refine List.ext_getElem (by simpa using hlenτ) fun j hj _ => ?_
    simp only [List.getElem_map]
    exact (hτ j (by simpa using hj)).toShape
  have hok : BC.SubstWfOk D T_d Δ.toBC τs τs' :=
    ⟨hD, hτs.symm, hτs.symm.trans hlenτ, fun v hv => (hτwf v hv).toL,
      fun v hv => (hτ'wf v hv).toL, hshape, fun v hv => (hτwf v hv).closed,
      fun v hv => (hτ'wf v hv).closed⟩
  have hfs := BC.TypeDecl.fieldTypesExists_subtype (Α := Α) (γs := ηs.map some) (n := n)
    (hD.consistent hT) (hD.wfVarianceCond hT) (hD.wellFormedCtors hT) (hD.wfCall hT) hok hlenα hα
    hlenτ hτ hτwf hτ'wf
  have hlenF : (T_d.fieldTypesExists n αs' τs' (ηs.map some)).length =
      (T_d.fieldTypesExists n αs τs (ηs.map some)).length := by
    simp only [BC.TypeDecl.fieldTypes_eq_substDecl, BC.TypeDecl.fieldTypesExists_eq_substDecl, List.length_map]
  have hnew : ∀ k (hk : k < vs.length) (hk' : k < (T_d.fieldTypesExists n αs' τs' (ηs.map some)).length),
      CompatType D vs[k] (T_d.fieldTypesExists n αs' τs' (ηs.map some))[k] ∧
      HasType D Δ (Γ.killOpt none) Α vs[k] (T_d.fieldTypesExists n αs' τs' (ηs.map some))[k] := by
    intro k hk hk'
    have hk₀ : k < (T_d.fieldTypesExists n αs τs (ηs.map some)).length := hlenF ▸ hk'
    have hsub := hfs k hk₀
    refine ⟨.trans (hcompat k hk hk₀) (BC.Subtype.toCompat hD hsub
      (BC.TypeDecl.fieldTypesExists_wellFormed_of_args hD hT hτs.symm hτwf k hk₀)), ?_⟩
    exact BC.Subtype.trans (hty trivial k hk hk₀) hsub
  have hwf' : (Value.adt T n false (some (αs', θ₀)) τs' vs ηs none φ).WellFormed D Δ Γ Α ad := by
    refine ⟨T_d, hT, by simp, fun a t h => ?_, hlenτ.symm.trans hτs, hn, hc1, hc2, ?_, ?_, ?_, hvs,
      hτ'wf⟩
    · cases h
      exact ⟨hlenα ▸ hαlen, hθ, hθwf, BC.SharedSubtype.trans hD hθwf hsh hH.toShared⟩
    · simpa [hlenF] using hlen
    · simpa using fun k hk hk' => (hnew k hk hk').1
    · simpa using fun k hk hk' => (hnew k hk hk').2
  refine ⟨fun Λ => ?_, hwf'⟩
  refine .adt rfl rfl (by simp) (by simp) hlenτ hcτ
    (fun _ _ _ _ h h' => ?_) (fun _ => ⟨rfl, rfl⟩) (by simp) (by simp) (fun h => absurd rfl h)
    rfl (fun j _ => .refl rfl)
    (fun _ => ⟨T_d, αs', θ₀, rfl, by simp, hT, hlenα ▸ hαlen, hn, (hc2 rfl).1,
      fun τf hτf j hj hj' => by
        subst hτf
        have h := (hnew j hj (by
          rw [BC.TypeDecl.length_fieldTypesExists, BC.Constructor.length_types]; exact hj')).2
        simpa only [HasType, BC.TypeDecl.fieldTypesExists, List.getElem_map,
          BC.Constructor.getElem_types] using h⟩)
  cases h
  cases h'
  refine ⟨rfl, ?_⟩
  simpa only [List.bind_eq_flatMap, List.pure_def, ← List.map_eq_flatMap] using hH

/-- **P-RELAX's leaf for a structure round trip** (#15 (b′-struct)): the header of an unanchored
    folded value may move to any header BC accepts as a supertype (LLBCα Subtype-Adt
    folded→folded asks only `T<αs, τs> ≤ T<αs', τs'>` and the fields at the new field types),
    when the old field types are below the new ones field-wise (the premises of the proof-only
    `BC.SubtypeTF.adtStructAdt`). -/
theorem Subtype.relaxFoldedHeaderStruct {D : BC.DeclCtx} (hD : D.WellFormed) {Δ : TyVarCtx}
    {Γ : BC.LftCtx} {Α : BC.LftSet} {ad : Bool} {T : String} {n : Nat}
    {αs αs' : List (Option Lifetime)} {θ₀ : BC.Ty} {τs τs' : List BC.Ty} {vs : List Value}
    {ηs : List Lifetime} {φ : Bool} {T_d : BC.TypeDecl} (hT : D.HasTypeDecl T T_d)
    (hlenα : αs.length = αs'.length) (hlenτ : τs.length = τs'.length)
    (hcτ : ∀ j (hj : j < τs.length), BC.Compat D τs[j] (τs'[j]'(hlenτ ▸ hj)))
    (hτ'wf : ∀ v ∈ τs', v.WellFormed D Δ.toBC)
    (hH : BC.Subtype D Δ.toBC Γ Α (.adt T (αs.map BC.LftVar.ofOpt) τs)
      (.adt T (αs'.map BC.LftVar.ofOpt) τs'))
    (hfs : ∀ k (hk : k < (T_d.fieldTypesExists n αs τs (ηs.map some)).length),
      BC.Subtype D Δ.toBC Γ Α (T_d.fieldTypesExists n αs τs (ηs.map some))[k]
        ((T_d.fieldTypesExists n αs' τs' (ηs.map some))[k]'(by
          simpa only [BC.TypeDecl.fieldTypes_eq_substDecl, BC.TypeDecl.fieldTypesExists_eq_substDecl, List.length_map] using hk)))
    (hwf : (Value.adt T n false (some (αs, θ₀)) τs vs ηs none φ).WellFormed D Δ Γ Α ad) :
    (∀ Λ, Subtype D Δ Γ Α Λ (.adt T n false (some (αs, θ₀)) τs vs ηs none φ)
      (.adt T n false (some (αs', θ₀)) τs' vs ηs none φ)) ∧
    (Value.adt T n false (some (αs', θ₀)) τs' vs ηs none φ).WellFormed D Δ Γ Α ad := by
  obtain ⟨T_d', hT', hcons, hhdr, hτs, hn, hc1, hc2, hlen, hcompat, hty, hvs, hτwf⟩ := hwf
  cases hT.unique hT'
  simp only [Bool.false_eq_true, if_false, Option.map_some, Option.getD_some] at hlen hcompat hty
  obtain ⟨hαlen, hθ, hθwf, hsh⟩ := hhdr αs θ₀ rfl
  have hlenF : (T_d.fieldTypesExists n αs' τs' (ηs.map some)).length =
      (T_d.fieldTypesExists n αs τs (ηs.map some)).length := by
    simp only [BC.TypeDecl.fieldTypes_eq_substDecl, BC.TypeDecl.fieldTypesExists_eq_substDecl, List.length_map]
  have hnew : ∀ k (hk : k < vs.length) (hk' : k < (T_d.fieldTypesExists n αs' τs' (ηs.map some)).length),
      CompatType D vs[k] (T_d.fieldTypesExists n αs' τs' (ηs.map some))[k] ∧
      HasType D Δ (Γ.killOpt none) Α vs[k] (T_d.fieldTypesExists n αs' τs' (ηs.map some))[k] := by
    intro k hk hk'
    have hk₀ : k < (T_d.fieldTypesExists n αs τs (ηs.map some)).length := hlenF ▸ hk'
    have hsub := hfs k hk₀
    refine ⟨.trans (hcompat k hk hk₀) (BC.Subtype.toCompat hD hsub
      (BC.TypeDecl.fieldTypesExists_wellFormed_of_args hD hT hτs.symm hτwf k hk₀)), ?_⟩
    exact BC.Subtype.trans (hty trivial k hk hk₀) hsub
  have hwf' : (Value.adt T n false (some (αs', θ₀)) τs' vs ηs none φ).WellFormed D Δ Γ Α ad := by
    refine ⟨T_d, hT, by simp, fun a t h => ?_, hlenτ.symm.trans hτs, hn, hc1, hc2, ?_, ?_, ?_, hvs,
      hτ'wf⟩
    · cases h
      exact ⟨hlenα ▸ hαlen, hθ, hθwf, BC.SharedSubtype.trans hD hθwf hsh hH.toShared⟩
    · simpa [hlenF] using hlen
    · simpa using fun k hk hk' => (hnew k hk hk').1
    · simpa using fun k hk hk' => (hnew k hk hk').2
  refine ⟨fun Λ => ?_, hwf'⟩
  refine .adt rfl rfl (by simp) (by simp) hlenτ hcτ
    (fun _ _ _ _ h h' => ?_) (fun _ => ⟨rfl, rfl⟩) (by simp) (by simp) (fun h => absurd rfl h)
    rfl (fun j _ => .refl rfl)
    (fun _ => ⟨T_d, αs', θ₀, rfl, by simp, hT, hlenα ▸ hαlen, hn, (hc2 rfl).1,
      fun τf hτf j hj hj' => by
        subst hτf
        have h := (hnew j hj (by
          rw [BC.TypeDecl.length_fieldTypesExists, BC.Constructor.length_types]; exact hj')).2
        simpa only [HasType, BC.TypeDecl.fieldTypesExists, List.getElem_map,
          BC.Constructor.getElem_types] using h⟩)
  cases h
  cases h'
  refine ⟨rfl, ?_⟩
  simpa only [List.bind_eq_flatMap, List.pure_def, ← List.map_eq_flatMap] using hH

/-- Proof-only: **the header data of a P-RELAX** from `T<αs, τs>` to `T<αs', τs'>` (the existentials
    `ηs`, at index `Α` of `Γ`): BC Subtype-Adt's premises (variances), or a structure round trip
    (header subtyping and field-wise subtyping of the field types). -/
def Env.RelaxHeaderData (D : BC.DeclCtx) (Δ : TyVarCtx) (Γ : BC.LftCtx) (Α : BC.LftSet)
    (T : String) (T_d : BC.TypeDecl) (n : Nat) (αs αs' : List (Option Lifetime))
    (τs τs' : List BC.Ty) (ηs : List Lifetime) : Prop :=
  (∃ (hlen : αs.length = αs'.length) (hlenτ : τs.length = τs'.length),
    (∀ j (hj : j < αs.length), BC.LftComp Γ (T_d.lftVariance j) αs[j] (αs'[j]'(hlen ▸ hj))) ∧
    (∀ j (hj : j < τs.length), BC.SubtypeMV D Δ.toBC Γ (T_d.adtMode j .regular)
      (T_d.tyVarVariance j) τs[j] (τs'[j]'(hlenτ ▸ hj))) ∧
    (∀ j (hj : j < τs.length), BC.Compat D τs[j] (τs'[j]'(hlenτ ▸ hj))) ∧
    (∀ v ∈ τs', v.WellFormed D Δ.toBC)) ∨
  (∃ (hlen : αs.length = αs'.length) (hlenτ : τs.length = τs'.length),
    (∀ j (hj : j < τs.length), BC.Compat D τs[j] (τs'[j]'(hlenτ ▸ hj))) ∧
    (∀ v ∈ τs', v.WellFormed D Δ.toBC) ∧
    BC.Subtype D Δ.toBC Γ Α (.adt T (αs.map BC.LftVar.ofOpt) τs)
      (.adt T (αs'.map BC.LftVar.ofOpt) τs') ∧
    ∀ k (hk : k < (T_d.fieldTypesExists n αs τs (ηs.map some)).length),
      BC.Subtype D Δ.toBC Γ Α (T_d.fieldTypesExists n αs τs (ηs.map some))[k]
        ((T_d.fieldTypesExists n αs' τs' (ηs.map some))[k]'(by
          simpa only [BC.TypeDecl.fieldTypes_eq_substDecl, BC.TypeDecl.fieldTypesExists_eq_substDecl, List.length_map] using hk)))

/-- P-RELAX's leaf from its header data. -/
theorem Subtype.relaxFoldedHeaderData {D : BC.DeclCtx} (hD : D.WellFormed) {Δ : TyVarCtx}
    {Γ : BC.LftCtx} {Α : BC.LftSet} {ad : Bool} {T : String} {n : Nat}
    {αs αs' : List (Option Lifetime)} {θ₀ : BC.Ty} {τs τs' : List BC.Ty} {vs : List Value}
    {ηs : List Lifetime} {φ : Bool} {T_d : BC.TypeDecl} (hT : D.HasTypeDecl T T_d)
    (hd : Env.RelaxHeaderData D Δ Γ Α T T_d n αs αs' τs τs' ηs)
    (hwf : (Value.adt T n false (some (αs, θ₀)) τs vs ηs none φ).WellFormed D Δ Γ Α ad) :
    (∀ Λ, Subtype D Δ Γ Α Λ (.adt T n false (some (αs, θ₀)) τs vs ηs none φ)
      (.adt T n false (some (αs', θ₀)) τs' vs ηs none φ)) ∧
    (Value.adt T n false (some (αs', θ₀)) τs' vs ηs none φ).WellFormed D Δ Γ Α ad := by
  rcases hd with ⟨hlen, hlenτ, hα, hτ, hcτ, hτ'wf⟩ | ⟨hlen, hlenτ, hcτ, hτ'wf, hH, hfs⟩
  · exact Subtype.relaxFoldedHeader hD hT hlen hα hlenτ hτ hcτ hτ'wf hwf
  · exact Subtype.relaxFoldedHeaderStruct hD hT hlen hlenτ hcτ hτ'wf hH hfs hwf

/-- The walk of a header rewrite: the ADT node is crossed (no hard initial lifetime, same
    children), its fields are kept. -/
theorem Value.walkTree_relaxHeader (T : String) (n : Nat) (cons : Bool)
    (h h' : Option (List (Option Lifetime) × BC.Ty)) (τs τs' : List BC.Ty) (vs : List Value)
    (ηs : List Lifetime) (ζ : Option Lifetime) (φ : Bool) :
    Nonempty {t : Value.WalkTree (.adt T n cons h τs vs ηs ζ φ) (.adt T n cons h' τs' vs ηs ζ φ) //
      t.SpineGood []} := by
  have hch : ∀ e, (Value.adt T n cons h' τs' vs ηs ζ φ).childAt e =
      (Value.adt T n cons h τs vs ηs ζ φ).childAt e := fun e => by cases e with | _ => rfl
  have hshape : (Value.adt T n cons h τs vs ηs ζ φ).WalkShape (.adt T n cons h' τs' vs ηs ζ φ) :=
    { child := fun e => by rw [hch e]
      source := fun e => by cases e with | _ => simp [Value.forgetSourceAt]
      keep := fun e _ hs => by cases e with | _ => simp [Value.forgetSourceAt] at hs
      hard := by simp [Value.hardInitLfts]
      ctor := rfl
      fold := rfl
      init := by simp [Value.ownInitLfts] }
  refine ⟨⟨.node hshape (fun e c c' _ hc hc' =>
      have hcc : c = c' := Option.some.inj (hc.symm.trans ((hch e).symm.trans hc'))
      hcc ▸ .same c), fun P' x hcr hx => ?_⟩⟩
  cases hcr with
  | node => exact .inr ⟨[], rfl⟩
  | @child _ _ _ _ e₁ c₁ c₁' _ hc₁ hc₁' P₁ hcr₁ =>
      obtain ⟨d, hd, hdx⟩ := Read.cons_iff.mp hx
      have hdc : c₁ = d := Option.some.inj (hc₁.symm.trans hd)
      subst hdc
      have e3 : c₁ = c₁' := Option.some.inj (hc₁.symm.trans ((hch e₁).symm.trans hc₁'))
      subst e3
      exact .inl ((Value.WalkTree.wrapGood_same (P := P₁ ++ [.bot]) P₁ x hcr₁ hdx).resolve_right
        (by simp))

/-- **P-RELAX at depth** (`reports/bc3-inv-rlrec.md` §6.1): inside the field `k` of a folded value
    `K` read at `Q`, the unanchored folded value at the loan spine `P` has its header
    `(αs₁, τs₁)` re-typed to `(αs'₁, τs'₁)` along the declared variances or by a structure round
    trip (`Env.RelaxHeaderData`), the new header valid, as a generic leaf rewrite
    (`Env.LeafStepAtDepthF`). -/
def Env.RelaxStepAtDepthF (D : BC.DeclCtx) (Δ : TyVarCtx) (Γ : BC.LftCtx) (i : Nat)
    (Ω Ω' : Env) : Prop :=
  ∃ (x : String) (root out : Value) (Q : PathElems) (T : String) (n : Nat)
    (αs : List (Option Lifetime)) (θ₀ : BC.Ty) (τs : List BC.Ty) (vs : List Value)
    (ηs : List Lifetime) (ζ : Option Lifetime) (φ : Bool) (k : Nat) (hk : k < vs.length)
    (P : PathElems) (T₁ : String) (n₁ : Nat) (αs₁ αs'₁ : List (Option Lifetime))
    (θ₁ : BC.Ty) (τs₁ τs'₁ : List BC.Ty) (vs₁ : List Value) (ηs₁ : List Lifetime)
    (φ₁ : Bool) (T_d₁ : BC.TypeDecl) (f' : Value),
    Ω.bindings[i]? = some (.named x, root) ∧
    root.FoldedSpineAlong Q ∧ Read root Q (.adt T n false (some (αs, θ₀)) τs vs ηs ζ φ) ∧
    Write root Q (.adt T n false (some (αs, θ₀)) τs (vs.set k f') ηs ζ φ) out ∧
    (Value.adt T n false (some (αs, θ₀)) τs vs ηs ζ φ).WellFormed D Δ (Env.hctx Γ Ω)
      (Value.alphaAt (Env.hctx Γ Ω) ∅ root Q) ∧
    vs[k].LoanSpineAlong false P ∧
    Read vs[k] P (.adt T₁ n₁ false (some (αs₁, θ₁)) τs₁ vs₁ ηs₁ none φ₁) ∧
    Write vs[k] P (.adt T₁ n₁ false (some (αs'₁, θ₁)) τs'₁ vs₁ ηs₁ none φ₁) f' ∧
    D.HasTypeDecl T₁ T_d₁ ∧
    Env.RelaxHeaderData D Δ (Env.hctx Γ Ω)
      (Value.alphaAt (Env.hctx Γ Ω) (Value.alphaAt (Env.hctx Γ Ω) ∅ root Q) vs[k] P) T₁ T_d₁ n₁
      αs₁ αs'₁ τs₁ τs'₁ ηs₁ ∧
    (∀ a ∈ αs'₁, BC.LftValid (Env.hctx Γ Ω) a) ∧
    (∀ v ∈ τs'₁, BC.Ty.ValidLifetimes (Env.hctx Γ Ω) v) ∧
    (Ω.curFrame.bindings.length ≤ i → ∀ P' S x, P = P' ++ S → Read vs[k] P' x →
      vs[k].ForgetFreeAlong P' → ∀ a ∈ x.hardInitLfts, a ∈ Γ.frozen ∨ a ∈ Ω.hidden) ∧
    (Value.adt T₁ n₁ false (some (αs₁, θ₁)) τs₁ vs₁ ηs₁ none φ₁).WellFormed D Δ (Env.hctx Γ Ω)
      (Value.alphaAt (Env.hctx Γ Ω) (Value.alphaAt (Env.hctx Γ Ω) ∅ root Q) vs[k] P) ∧
    (∀ T_d, D.HasTypeDecl T T_d →
      ∀ (hk' : k < (T_d.fieldTypesExists n αs τs (ηs.map some)).length),
        BC.Subtype D Δ.toBC ((Env.hctx Γ Ω).killOpt ζ) (Value.alphaAt (Env.hctx Γ Ω) ∅ root Q)
          f'.toBC (T_d.fieldTypesExists n αs τs (ηs.map some))[k]) ∧
    Ω' = Ω.update i out

/-- **P-RELAX is a leaf rewrite**, hence (`Env.LeafStepAtDepthF.reorg`,
    `.simInvariant_outer`) a legal LLBCα `Reorg-Subtype` keeping `sim_inv` and the BC view. -/
theorem Env.RelaxStepAtDepthF.toLeaf {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : BC.LftCtx} {i : Nat}
    {Ω Ω' : Env} (hD : D.WellFormed) (h : Env.RelaxStepAtDepthF D Δ Γ i Ω Ω') :
    Env.LeafStepAtDepthF D Δ Γ i Ω Ω' := by
  obtain ⟨x, root, out, Q, T, n, αs, θ₀, τs, vs, ηs, ζ, φ, k, hk, P, T₁, n₁, αs₁, αs'₁, θ₁, τs₁,
    τs'₁, vs₁, ηs₁, φ₁, T_d₁, f', hget, hQ, hrK, hwK, hwfK, hP, hrc, hwP, hT₁,
    hdata, hlive, hvalτ, hP37, hcwf, hre, rfl⟩ := h
  obtain ⟨hsub, hwf'⟩ := Subtype.relaxFoldedHeaderData hD hT₁ hdata hcwf
  refine ⟨x, root, out, Q, T, n, αs, θ₀, τs, vs, ηs, ζ, φ, k, hk, P, _, _, f', hget, hQ, hrK,
    hwK, hwfK, hP, hrc, hwP, hsub, hwf', fun hv => ?_, (fun e => by cases e with | _ => rfl),
    (fun _ _ _ _ _ _ he => by cases he), (fun _ _ _ _ _ he => by cases he),
    (fun _ _ he => by cases he), (by simp [Value.openMbCount]), ⟨id, id⟩,
    (fun x hx => by simpa [Value.resFalseLoans] using hx),
    Value.walkTree_relaxHeader T₁ n₁ false _ _ τs₁ τs'₁ vs₁ ηs₁ none φ₁, Value.relaxLeafLand_m14,
    hP37, hre, rfl⟩
  obtain ⟨-, -, h3, h4, h5⟩ := hv
  exact ⟨hlive, hvalτ, h3, h4, h5⟩

/-! ### P-DEMOTE with P37 guarded to outer frames -/

/-- **P-DEMOTE below a folded value, P37 guarded** (R27.14 §1): the data of
    `Env.DemoteStepAtDepthF` with the hard-initial-lifetime premise (P37 (b)) required only in an
    outer frame, as for `Env.NormStepAtDepthF` (`reports/bc3-inv-fp1326-residues.md` item 2 (d2)).
    ⚠ For w3: guard P37 the same way in `Env.DemoteStepAtDepthF` (ExitDemote.lean) and its consumer
    `Env.RetargetFacts.demoteStepAtDepthF` (current frame:
    `Env.OuterRevealedCovered.of_outFrames_hctx`); this relation can then be replaced by it. -/
def Env.DemoteStepAtDepthFG (D : BC.DeclCtx) (Δ : TyVarCtx) (Γ : BC.LftCtx) (i : Nat)
    (Ω Ω' : Env) : Prop :=
  ∃ (x : String) (root out : Value) (Q : PathElems) (T : String) (n : Nat)
    (αs : List (Option Lifetime)) (θ₀ : BC.Ty) (τs : List BC.Ty) (vs : List Value)
    (ηs : List Lifetime) (ζ : Option Lifetime) (φ : Bool) (k : Nat) (hk : k < vs.length)
    (P : PathElems) (ℓ : LoanId) (α₀ β₀ : Lifetime) (α β : Option Lifetime) (τ_p : BC.Ty)
    (v_c : Value) (vis : Bool) (τ_f : BC.Ty) (τs_f : List BC.Ty) (f' : Value),
    Ω.bindings[i]? = some (.named x, root) ∧
    root.FoldedSpineAlong Q ∧ Read root Q (.adt T n false (some (αs, θ₀)) τs vs ηs ζ φ) ∧
    Write root Q (.adt T n false (some (αs, θ₀)) τs (vs.set k f') ηs ζ φ) out ∧
    (Value.adt T n false (some (αs, θ₀)) τs vs ηs ζ φ).WellFormed D Δ (Env.hctx Γ Ω)
      (Value.alphaAt (Env.hctx Γ Ω) ∅ root Q) ∧
    vs[k].LoanSpineAlong false P ∧
    Read vs[k] P (.resLoan true ℓ α₀ α τ_p v_c vis β₀ β τ_f τs_f) ∧
    Write vs[k] P (.resLoan false ℓ α₀ none τ_p v_c true β₀ β τ_f τs_f) f' ∧
    (∀ Λ, Subtype D Δ (Env.hctx Γ Ω)
      (Value.alphaAt (Env.hctx Γ Ω) (Value.alphaAt (Env.hctx Γ Ω) ∅ root Q) vs[k] P) Λ
      (.resLoan true ℓ α₀ α τ_p v_c vis β₀ β τ_f τs_f)
      (.resLoan false ℓ α₀ none τ_p v_c true β₀ β τ_f τs_f)) ∧
    (Value.resLoan false ℓ α₀ none τ_p v_c true β₀ β τ_f τs_f).WellFormed D Δ (Env.hctx Γ Ω)
      (Value.alphaAt (Env.hctx Γ Ω) (Value.alphaAt (Env.hctx Γ Ω) ∅ root Q) vs[k] P) ∧
    (∀ P₁ P₂ ℓ' α₀' α' τ_p_0' τ_p' w' w'', P = P₁ ++ .deref :: P₂ →
      Read vs[k] P₁ (.mutBorrow ℓ' α₀' α' τ_p_0' τ_p' w') →
      Write w' P₂ (.resLoan false ℓ α₀ none τ_p v_c true β₀ β τ_f τs_f) w'' →
      ∀ Θ, HasType D Δ Θ ∅ w' τ_p' → HasType D Δ Θ ∅ w'' τ_p') ∧
    (Ω.curFrame.bindings.length ≤ i → ∀ P' S x, P = P' ++ S → Read vs[k] P' x →
      vs[k].ForgetFreeAlong P' → ∀ a ∈ x.hardInitLfts, a ∈ Γ.frozen ∨ a ∈ Ω.hidden) ∧
    (∀ T_d, D.HasTypeDecl T T_d →
      ∀ (hk' : k < (T_d.fieldTypesExists n αs τs (ηs.map some)).length),
        BC.Subtype D Δ.toBC ((Env.hctx Γ Ω).killOpt ζ) (Value.alphaAt (Env.hctx Γ Ω) ∅ root Q)
          f'.toBC (T_d.fieldTypesExists n αs τs (ηs.map some))[k]) ∧
    Ω' = Ω.update i out

/-- w3's P-DEMOTE (unguarded P37) is a guarded one. -/
theorem Env.DemoteStepAtDepthF.toG {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : BC.LftCtx} {i : Nat}
    {Ω Ω' : Env} (h : Env.DemoteStepAtDepthF D Δ Γ i Ω Ω') : Env.DemoteStepAtDepthFG D Δ Γ i Ω Ω' := by
  obtain ⟨x, root, out, Q, T, n, αs, θ₀, τs, vs, ηs, ζ, φ, k, hk, P, ℓ, α₀, β₀, α, β, τ_p, v_c,
    vis, τ_f, τs_f, f', h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14⟩ := h
  exact ⟨x, root, out, Q, T, n, αs, θ₀, τs, vs, ηs, ζ, φ, k, hk, P, ℓ, α₀, β₀, α, β, τ_p, v_c,
    vis, τ_f, τs_f, f', h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, fun _ => h12, h13, h14⟩

/-- **The guarded P-DEMOTE is a leaf rewrite**, hence a legal LLBCα `Reorg-Subtype` keeping
    `sim_inv` in any frame (`Env.LeafStepAtDepthF.simInvariant_outer`). -/
theorem Env.DemoteStepAtDepthFG.toLeaf {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : BC.LftCtx} {i : Nat}
    {Ω Ω' : Env} (h : Env.DemoteStepAtDepthFG D Δ Γ i Ω Ω') :
    Env.LeafStepAtDepthF D Δ Γ i Ω Ω' := by
  obtain ⟨x, root, out, Q, T, n, αs, θ₀, τs, vs, ηs, ζ, φ, k, hk, P, ℓ, α₀, β₀, α, β, τ_p, v_c,
    vis, τ_f, τs_f, f', hget, hQ, hrK, hwK, hwfK, hP, hrc, hwP, hleafSub, hleafWf, -, hP37, hre,
    rfl⟩ := h
  refine ⟨x, root, out, Q, T, n, αs, θ₀, τs, vs, ηs, ζ, φ, k, hk, P, _, _, f', hget, hQ, hrK,
    hwK, hwfK, hP, hrc, hwP, hleafSub, hleafWf, fun hv => ?_, (fun e => by cases e with | _ => rfl),
    (fun _ _ _ _ _ _ he => by cases he), (fun _ _ _ _ _ he => by cases he),
    (fun _ _ he => by cases he), (by simp [Value.openMbCount]), ⟨id, id⟩,
    (fun x hx => ?_), ⟨⟨.stop (.inr ⟨.loan, v_c, rfl⟩) (by simp [Value.hardInitLfts]),
      fun _ _ hcr _ => by
        cases hcr
        exact .inr ⟨[], rfl⟩⟩⟩, Value.demoteLeafLand_m14, hP37, hre, rfl⟩
  · obtain ⟨h1, -, h3, h4, h5, h6, h7, h8⟩ := hv
    exact ⟨h1, by simp, h3, h4, h5, h6, h7, h8⟩
  · simp only [Value.resFalseLoans, Bool.false_eq_true, ↓reduceIte, List.nil_append,
      List.singleton_append, List.mem_cons] at hx ⊢
    exact .inr hx

end BorrowCheck.LLBCA

end
