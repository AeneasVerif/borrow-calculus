module

public import BorrowCheck.LLBCA.Proofs.Sim.Reorg.RetargetOne

/-!
# LOWER at depth below a folded value (env level)

The env-level form of `Subtype.lowerFoldedHeader` (`reports/bc3-hcs-design-v17.md` R6.3; design
v17 R17.1 case (A)/(B) of the live pass at the End exit): inside the field `k` of a folded value
`K` read at `Q` along a folded spine, an unanchored folded value at a loan spine `P` has its
header lowered along its declared variance. BC sees only `K`'s header, so the step keeps the BC
view; the new field is re-checked against `K`'s field type (the premise, as for NORM,
`Env.NormStepAtDepthF`). Proof-side.
-/

@[expose] public section

namespace BorrowCheck.LLBCA

/-- Proof-only (round m233A; m230I's (CF), `reports/bc3-wI-m230.md` Checkpoint 3): **the borrows
    crossed by a write at `π` are no subjects of the hidden gate**: a live-view or dead-view mutable
    borrow of `Ω` strictly above `π` with a hidden unprotected initial lifetime lies inside a fold
    hiding it or its chain. Every write position at a prefix of a current-frame walk violator's
    path has it (`Env.WalkViolator.crossNonSubj_m230I`); the current-frame clauses of the step
    relations of the End exit record it (`Env.ExitWrapStepAct`, `Env.ActNormStep`,
    `Env.NormStepAtDepthFN`, `Env.ActLowerStep`). -/
def Env.CrossNonSubj_m230I (Γ : BC.LftCtx) (Ω : Env) (π : Path) : Prop :=
  ∀ (q : Path) (S : PathElems) (ℓ : LoanId) (β₀ : Lifetime) (β' : Option Lifetime)
    (σ_0 σ : BC.Ty) (u₀ : Value), π = q ++ S → S ≠ [] →
    EnvRead Ω q (.mutBorrow ℓ β₀ β' σ_0 σ u₀) →
    (β₀ ∈ Ω.hidden → β₀ ∉ Env.prot Γ Ω → Ω.InsideFoldedHidingChain q β₀) ∧
    (∀ a, β' = some a → a ∈ Ω.hidden → a ∉ Env.prot Γ Ω → Ω.InsideFoldedHidingChain q a)


private theorem lower_vav_getElem {Γ : BC.LftCtx} :
    ∀ {vs : List Value}, Values.AllValidLifetimes Γ vs →
      ∀ k (hk : k < vs.length), vs[k].AllValidLifetimes Γ
  | [], _, k, hk => by simp at hk
  | _ :: _, h, 0, _ => h.1
  | _ :: _, h, k + 1, hk => lower_vav_getElem h.2 k (by simpa using hk)

private theorem lower_vav_set {Γ : BC.LftCtx} {w : Value} (hw : w.AllValidLifetimes Γ) :
    ∀ {vs : List Value}, Values.AllValidLifetimes Γ vs → ∀ k,
      Values.AllValidLifetimes Γ (vs.set k w)
  | [], _, _ => by simp [Values.AllValidLifetimes]
  | _ :: _, h, 0 => ⟨hw, h.2⟩
  | _ :: _, h, k + 1 => ⟨h.1, lower_vav_set hw h.2 k⟩

/-- The children of an ADT value do not depend on its header. -/
theorem Value.childAt_adt_header {T : String} {n : Nat} {cons : Bool}
    {h h' : Option (List (Option Lifetime) × BC.Ty)} {τs : List BC.Ty} {vs : List Value}
    {ηs : List Lifetime} {ζ : Option Lifetime} {φ : Bool} (e : PathElem) :
    (Value.adt T n cons h' τs vs ηs ζ φ).childAt e = (Value.adt T n cons h τs vs ηs ζ φ).childAt e := by
  cases e with
  | deref | loan | bot | var | cycle | field | ifThenElse => rfl

/-- An ADT value whose header is replaced keeps the mutable-borrow links of the old one. -/
theorem Value.mutBorrowLinked_lowerHeader {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : BC.LftCtx}
    {Ω : Env} {T : String} {n : Nat} {cons : Bool}
    {h h' : Option (List (Option Lifetime) × BC.Ty)} {τs : List BC.Ty} {vs : List Value}
    {ηs : List Lifetime} {ζ : Option Lifetime} {φ : Bool}
    (hl : (Value.adt T n cons h τs vs ηs ζ φ).MutBorrowLinked D Δ Γ Ω) :
    (Value.adt T n cons h' τs vs ηs ζ φ).MutBorrowLinked D Δ Γ Ω := by
  intro Q ℓ' α_b₀ α_b τ_p_0' τ_p' v_c hr
  cases Q with
  | nil => cases hr.det (.base rfl rfl)
  | cons e Q =>
      obtain ⟨c, hc, hrc⟩ := Read.cons_iff.mp hr
      exact hl (Read.cons_iff.mpr ⟨c, (Value.childAt_adt_header e) ▸ hc, hrc⟩)

/-- An ADT value whose header is replaced keeps the shared-borrow links of the old one. -/
theorem Value.sharedBorrowLinked_lowerHeader {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : BC.LftCtx}
    {Ω : Env} {T : String} {n : Nat} {cons : Bool}
    {h h' : Option (List (Option Lifetime) × BC.Ty)} {τs : List BC.Ty} {vs : List Value}
    {ηs : List Lifetime} {ζ : Option Lifetime} {φ : Bool}
    (hl : (Value.adt T n cons h τs vs ηs ζ φ).SharedBorrowLinked D Δ Γ Ω) :
    (Value.adt T n cons h' τs vs ηs ζ φ).SharedBorrowLinked D Δ Γ Ω := by
  intro Q ℓ' β₀ τ₀ β τ hr
  cases Q with
  | nil => cases hr.det (.base rfl rfl)
  | cons e Q =>
      obtain ⟨c, hc, hrc⟩ := Read.cons_iff.mp hr
      exact hl (Read.cons_iff.mpr ⟨c, (Value.childAt_adt_header e) ▸ hc, hrc⟩)

/-- A lifetime kept, or a dead one replaced by `∅`, respects every variance. -/
theorem BC.LftComp.of_deadToEmpty {Θ : BC.LftCtx} (p : BC.Variance) {a a' : Option Lifetime}
    (h : a' = a ∨ (BC.LftDead Θ a ∧ a' = none)) : BC.LftComp Θ p a a' := by
  rcases h with rfl | ⟨hd, rfl⟩
  · cases p with
    | covariant => exact .reflOld rfl
    | contravariant => exact .reflOld rfl
    | invariant => exact ⟨.reflOld rfl, .reflOld rfl⟩
  · cases p with
    | covariant => exact .deadLe (.emptyDead rfl)
    | contravariant => exact .deadLe hd
    | invariant => exact ⟨.deadLe hd, .deadLe (.emptyDead rfl)⟩

/-- **LOWER at depth below a folded value** (`reports/bc3-hcs-design-v17.md` R6.3, HD′ (iii)): in
    the named binding `i`, the folded value `K` is read at `Q` along a folded spine; inside its
    field `k`, the unanchored folded value at the loan spine `P` (no activated node crossed) has
    its header `αs₁` replaced by `αs'₁`, where each argument is kept or, when dead, replaced by
    `∅` (R27.11.2 item 2: LOWER is dead ↦ `∅`; this respects every declared variance,
    `BC.LftComp.of_deadToEmpty`, `Subtype.lowerFoldedHeader`), each new header lifetime being
    valid. In an OUTER frame the nodes on `P` with a hard initial lifetime have it frozen or
    hidden (round m525B, H0 of `reports/bc3-wI-m523.md`: as m449B's ActNORM clause; its one reader
    is `Env.OuterRevealedCovered`, kept by a current-frame write without it). The field re-check
    of the new field against `K`'s field type is the premise. -/
def Env.LowerStepAtDepthF (D : BC.DeclCtx) (Δ : TyVarCtx) (Γ : BC.LftCtx) (i : Nat)
    (Ω Ω' : Env) : Prop :=
  ∃ (x : String) (root out : Value) (Q : PathElems) (T : String) (n : Nat)
    (αs : List (Option Lifetime)) (θ₀ : BC.Ty) (τs : List BC.Ty) (vs : List Value)
    (ηs : List Lifetime) (ζ : Option Lifetime) (φ : Bool) (k : Nat) (hk : k < vs.length)
    (P : PathElems) (T₁ : String) (n₁ : Nat) (αs₁ αs'₁ : List (Option Lifetime))
    (θ₁ : BC.Ty) (τs₁ : List BC.Ty) (vs₁ : List Value) (ηs₁ : List Lifetime) (φ₁ : Bool)
    (T_d₁ : BC.TypeDecl) (hlen₁ : αs₁.length = αs'₁.length) (f' : Value),
    Ω.bindings[i]? = some (.named x, root) ∧
    root.FoldedSpineAlong Q ∧ Read root Q (.adt T n false (some (αs, θ₀)) τs vs ηs ζ φ) ∧
    Write root Q (.adt T n false (some (αs, θ₀)) τs (vs.set k f') ηs ζ φ) out ∧
    (Value.adt T n false (some (αs, θ₀)) τs vs ηs ζ φ).WellFormed D Δ (Env.hctx Γ Ω)
      (Value.alphaAt (Env.hctx Γ Ω) ∅ root Q) ∧
    vs[k].LoanSpineAlong false P ∧
    Read vs[k] P (.adt T₁ n₁ false (some (αs₁, θ₁)) τs₁ vs₁ ηs₁ none φ₁) ∧
    Write vs[k] P (.adt T₁ n₁ false (some (αs'₁, θ₁)) τs₁ vs₁ ηs₁ none φ₁) f' ∧
    D.HasTypeDecl T₁ T_d₁ ∧
    (∀ j (hj : j < αs₁.length), αs'₁[j]'(hlen₁ ▸ hj) = αs₁[j] ∨
      (BC.LftDead (Env.hctx Γ Ω) αs₁[j] ∧ αs'₁[j]'(hlen₁ ▸ hj) = none)) ∧
    (∀ a ∈ αs'₁, BC.LftLiveOpt (Env.hctx Γ Ω) a) ∧
    (Ω.curFrame.bindings.length ≤ i → ∀ P' S x, P = P' ++ S → Read vs[k] P' x →
      vs[k].ForgetFreeAlong P' → ∀ a ∈ x.hardInitLfts, a ∈ Γ.frozen ∨ a ∈ Ω.hidden) ∧
    (Value.adt T₁ n₁ false (some (αs₁, θ₁)) τs₁ vs₁ ηs₁ none φ₁).WellFormed D Δ (Env.hctx Γ Ω)
      (Value.alphaAt (Env.hctx Γ Ω) (Value.alphaAt (Env.hctx Γ Ω) ∅ root Q) vs[k] P) ∧
    (∀ T_d, D.HasTypeDecl T T_d →
      ∀ (hk' : k < (T_d.fieldTypesExists n αs τs (ηs.map some)).length),
        BC.Subtype D Δ.toBC ((Env.hctx Γ Ω).killOpt ζ) (Value.alphaAt (Env.hctx Γ Ω) ∅ root Q)
          f'.toBC (T_d.fieldTypesExists n αs τs (ηs.map some))[k]) ∧
    Ω' = Ω.update i out

/-- The lifetimes of the other variants of a set of variants are lifetimes of its BC view (a
    local copy of `Value.lifetimes_variants_set_none_subset_toBC`, `Environment/VariantsValid.lean`,
    which this module does not import). -/
private theorem Value.lifetimes_variants_set_none_subset_toBC_el {T : String} {n : Nat}
    {τs : List BC.Ty} {vs : List Value} {V : List (Option (List BC.Ty))} :
    (BC.Ty.variants T τs (V.set n none)).lifetimes ⊆
      (Value.variants T n τs vs V).toBC.lifetimes := by
  intro x hx
  obtain ⟨υs, hυs, υ, hυ, hx⟩ := BC.Ty.mem_lifetimes_variants.mp hx
  obtain ⟨m, hm, he⟩ := List.getElem_of_mem hυs
  have hmn : m ≠ n := by
    rintro rfl
    simp at he
  rw [List.getElem_set_ne (Ne.symm hmn)] at he
  simp only [Value.toBC]
  refine BC.Ty.mem_lifetimes_variants.mpr ⟨υs, List.mem_iff_getElem.mpr ⟨m, by simpa using hm, ?_⟩,
    υ, hυ, hx⟩
  rw [List.getElem_set_ne (Ne.symm hmn)]
  exact he

/-- `Env.VariantsValid` from `Env.AllValidLifetimes` and the third conjunct of `hidden_wf` (a local
    copy of `Env.VariantsValid.of_hidden`, `Environment/VariantsValid.lean`). -/
private theorem Env.VariantsValid.of_hidden_el {Γ : BC.LftCtx} {Ω : Env}
    (hal : Env.AllValidLifetimes Γ Ω)
    (h3 : ∀ x v, (BC.Binder.named x, v) ∈ Ω.bindings →
      Ω.hidden.toFinset ∩ v.toBC.lifetimes = ∅) : Env.VariantsValid Γ Ω := by
  intro x v hv P T n τs vs V hvis hr
  have hV : (BC.Ty.variants T τs V).ValidLifetimes (Env.hctx Γ Ω) := ((hal _ hv).read hr).2
  rw [BC.Ty.allValidLifetimes_iff_lifetimes] at hV ⊢
  intro a ha
  have hlive := hV a (BC.Ty.mem_lifetimes_variants.mpr
    (by
      obtain ⟨υs, hυs, υ, hυ, hx⟩ := BC.Ty.mem_lifetimes_variants.mp ha
      exact ⟨υs, (List.mem_or_eq_of_mem_set hυs).resolve_right (by simp), υ, hυ, hx⟩))
  have hbc := Read.toBC_lifetimes_subset hr hvis
    (Value.lifetimes_variants_set_none_subset_toBC_el ha)
  rcases Finset.mem_union.mp hlive with h | h
  · exact h
  · have hmem : a ∈ Ω.hidden.toFinset ∩ v.toBC.lifetimes := Finset.mem_inter.mpr ⟨h, hbc⟩
    rw [h3 x v hv] at hmem
    simp at hmem

/-- **`Env.VariantsValid` after replacing a named binding by a value with the same BC view**,
    from `hidden_wf` of the source (round m637A; discharges the `VariantsValid` premise of
    `DirectReorg.subtype` in the End exit's single-binding steps). -/
theorem Env.VariantsValid.update_of_hiddenWf_m637 {Γ : BC.LftCtx} {Ω : Env} {i : Nat}
    {x : String} {root out : Value} (hal : Env.AllValidLifetimes Γ (Ω.update i out))
    (hhw : Env.HiddenWf Γ Ω) (hget : Ω.bindings[i]? = some (.named x, root))
    (hh : (Ω.update i out).hidden = Ω.hidden) (hto : out.toBC = root.toBC) :
    Env.VariantsValid Γ (Ω.update i out) := by
  refine Env.VariantsValid.of_hidden_el hal fun y v hv => ?_
  rw [hh]
  rw [Env.bindings_update Ω i out hget] at hv
  rcases List.mem_or_eq_of_mem_set hv with hv | hv
  · exact hhw.2.2.1 y v hv
  · simp only [Prod.mk.injEq] at hv
    obtain ⟨-, rfl⟩ := hv
    rw [hto]
    exact hhw.2.2.1 x root (List.mem_of_getElem? hget)

/-- **One LOWER at depth below a folded value is a `Reorg-Subtype`** keeping the structural
    invariants and the BC view. -/
theorem Env.LowerStepAtDepthF.reorg {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : BC.LftCtx} {i : Nat}
    {Ω Ω' : Env}
    (hwf : Env.WellFormedAndLive D Δ Γ Ω) (hhw : Env.HiddenWf Γ Ω) (hacyc : Ω.BorrowDepAcyclic)
    (hcc : Ω.ClosedCycles) (h : Env.LowerStepAtDepthF D Δ Γ i Ω Ω') :
    Reorg D Δ Γ Ω Γ Ω' ∧ Env.WellFormedAndLive D Δ Γ Ω' ∧ Ω'.BorrowDepAcyclic ∧
      Ω'.ClosedCycles ∧ Ω'.toBC = Ω.toBC ∧
      RetargetedBindings D Δ Γ Ω Ω.loanSet Ω.bindings Ω'.bindings ∧
      Ω'.hidden = Ω.hidden ∧ Ω'.anchors = Ω.anchors := by
  obtain ⟨x, root, out, Q, T, n, αs, θ₀, τs, vs, ηs, ζ, φ, k, hk, P, T₁, n₁, αs₁, αs'₁, θ₁, τs₁,
    vs₁, ηs₁, φ₁, T_d₁, hlen₁, f', hget, hQ, hrK, hwK, hwfK, hP, hrc, hwP, hT₁, hcomp, hlive, -,
    hcwf, hre, rfl⟩ := h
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
  obtain ⟨hleafSub, hleafWf⟩ := Subtype.lowerFoldedHeader hD hT₁ hlen₁
    (fun j hj => BC.LftComp.of_deadToEmpty _ (hcomp j hj)) hcwf
  -- the field: LLBCα subtyping and well-formedness
  have hsubf : ∀ Λ', Ω.loanSet ⊆ Λ' → Subtype D Δ Γh ΑK Λ' vs[k] f' := fun Λ' hΛ' =>
    Subtype.write_spine hD P hP (fun h _ => by cases h) hwff hrc hwP
      (hrf.loanSet_subset.trans hΛ') fun Λ'' _ => hleafSub Λ''
  have hwff' : f'.WellFormed D Δ Γh ΑK :=
    hwP.wellFormed_strict hwff (hwff.subtype (hHL := hHLf) hD (hsubf _ subset_rfl)) hleafWf
  have hfty : ∀ T_d, D.HasTypeDecl T T_d →
      ∀ (hk' : k < (T_d.fieldTypesExists n αs τs (ηs.map some)).length),
        BC.Compat D f'.toBC (T_d.fieldTypesExists n αs τs (ηs.map some))[k] ∧
        BC.Subtype D Δ.toBC (Γh.killOpt ζ) ΑK f'.toBC (T_d.fieldTypesExists n αs τs (ηs.map some))[k] := by
    intro T_d hT hk'
    obtain ⟨hcf, -⟩ := hfield T_d hT hk'
    exact ⟨.trans (BC.Compat.symm
      (Subtype.weak_compat (hsubf _ subset_rfl) hD (hwff.weak hD)).2) hcf, hre T_d hT hk'⟩
  obtain ⟨hwfK', -⟩ := Value.WellFormed.replaceFoldedField (Λ := Ω.loanSet) hwfK hk hfty
    hwff' hsubf
  -- the root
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
  have half : vs[k].AllValidLifetimes Γh := lower_vav_getElem ha₅ k hk
  have half' : f'.AllValidLifetimes Γh := half.write hwP (by
    obtain ⟨-, h2, h3, h4, h5⟩ := half.read hrc
    exact ⟨fun a ha => (hlive a ha).valid, h2, h3, h4, h5⟩)
  have halOut := halRoot.write hwK
    (show (Value.adt T n false (some (αs, θ₀)) τs (vs.set k f') ηs ζ φ).AllValidLifetimes Γh from
      ⟨ha₁, ha₂, ha₃, ha₄, lower_vav_set half' ha₅ k⟩)
  -- linkage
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
    (Value.mutBorrowLinked_lowerHeader (hwf.mutBorrowLinked_hctx_of_envRead hrcE))
  have hsbf' : f'.SharedBorrowLinked D Δ Γh Ω := hwP.sharedBorrowLinked hsbf
    (Value.sharedBorrowLinked_lowerHeader (hwf.sharedBorrowLinked_hctx_of_envRead hrcE))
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

/-- ADT values keep their walk shape across a change of the header. -/
theorem Value.walkShape_adt_header (T : String) (n : Nat) (cons : Bool)
    (h h' : Option (List (Option Lifetime) × BC.Ty)) (τs : List BC.Ty) (vs : List Value)
    (ηs : List Lifetime) (ζ : Option Lifetime) (φ : Bool) :
    (Value.adt T n cons h τs vs ηs ζ φ).WalkShape (.adt T n cons h' τs vs ηs ζ φ) where
  child e := by cases e with | deref | loan | bot | var | cycle | field | ifThenElse => simp [Value.childAt]
  source e := by cases e with | deref | loan | bot | var | cycle | field | ifThenElse => simp [Value.forgetSourceAt]
  keep e _ h := by cases e with | _ => simp [Value.forgetSourceAt] at h
  hard := by simp [Value.hardInitLfts]
  ctor := rfl
  fold := rfl
  init := by simp [Value.ownInitLfts]

/-- The walk of LOWER's leaf: the ADT node is crossed (it has no hard initial lifetime), its
    fields are kept. -/
theorem Value.walkTree_lowerHeader (T : String) (n : Nat) (cons : Bool)
    (h h' : Option (List (Option Lifetime) × BC.Ty)) (τs : List BC.Ty) (vs : List Value)
    (ηs : List Lifetime) (ζ : Option Lifetime) (φ : Bool) :
    Nonempty {t : Value.WalkTree (.adt T n cons h τs vs ηs ζ φ) (.adt T n cons h' τs vs ηs ζ φ) //
      t.WrapGood []} := by
  refine ⟨⟨.node (Value.walkShape_adt_header T n cons h h' τs vs ηs ζ φ)
    (fun e c c' _ hc hc' =>
      have hcc : c = c' :=
        Option.some.inj (hc.symm.trans ((Value.childAt_adt_header e).symm.trans hc'))
      hcc ▸ .same c), fun P' x hcr hx => ?_⟩⟩
  cases hcr with
  | node => exact .inr rfl
  | @child _ _ _ _ e₁ c₁ c₁' _ hc₁ hc₁' P₁ hcr₁ =>
      obtain ⟨d, hd, hdx⟩ := Read.cons_iff.mp hx
      have hdc : c₁ = d := Option.some.inj (hc₁.symm.trans hd)
      subst hdc
      have e3 : c₁ = c₁' :=
        Option.some.inj (hc₁.symm.trans ((Value.childAt_adt_header e₁).symm.trans hc₁'))
      subst e3
      exact .inl ((Value.WalkTree.wrapGood_same (P := P₁ ++ [.bot]) P₁ x hcr₁ hdx).resolve_right
        (by simp))

/-- A LOWER inside the field `k` of a folded value read at `Q` keeps the unreserved loans. -/
theorem Write.resKept_lowerAtDepth {root out f' : Value} {Q P : PathElems} {T : String}
    {n : Nat} {αs : List (Option Lifetime)} {θ₀ : BC.Ty} {τs : List BC.Ty}
    {vs : List Value} {ηs : List Lifetime} {ζ : Option Lifetime} {φ : Bool} {k : Nat}
    {T₁ : String} {n₁ : Nat} {h₁ h'₁ : Option (List (Option Lifetime) × BC.Ty)}
    {τs₁ : List BC.Ty} {vs₁ : List Value} {ηs₁ : List Lifetime} {ζ₁ : Option Lifetime}
    {φ₁ : Bool} (hk : k < vs.length)
    (hrK : Read root Q (.adt T n false (some (αs, θ₀)) τs vs ηs ζ φ))
    (hwK : Write root Q (.adt T n false (some (αs, θ₀)) τs (vs.set k f') ηs ζ φ) out)
    (hrc : Read vs[k] P (.adt T₁ n₁ false h₁ τs₁ vs₁ ηs₁ ζ₁ φ₁))
    (hwP : Write vs[k] P (.adt T₁ n₁ false h'₁ τs₁ vs₁ ηs₁ ζ₁ φ₁) f') : root.ResKept out := by
  have hget : vs[k]? = some vs[k] := List.getElem?_eq_getElem hk
  have hwK' : Write (.adt T n false (some (αs, θ₀)) τs vs ηs ζ φ) (.field k :: P)
      (.adt T₁ n₁ false h'₁ τs₁ vs₁ ηs₁ ζ₁ φ₁)
      (.adt T n false (some (αs, θ₀)) τs (vs.set k f') ηs ζ φ) :=
    .fieldAdt rfl hget rfl rfl hwP
  have hrK' : Read (.adt T n false (some (αs, θ₀)) τs vs ηs ζ φ) (.field k :: P)
      (.adt T₁ n₁ false h₁ τs₁ vs₁ ηs₁ ζ₁ φ₁) := .fieldAdt rfl hget rfl hrc
  exact hwK.resKept_of fun r hr => by
    obtain rfl := hr.det hrK
    exact hwK'.resKept_of fun r' hr' x hx => by
      obtain rfl := hr'.det hrK'
      simpa [Value.resFalseLoans] using hx

/-- **LOWER in any frame, retarget data** (as `Env.RetargetFacts.normStepAtDepthF`): the walk of
    the LOWER crosses the loan spine and the ADT node; in an outer frame those with a hard initial
    lifetime (reserved loans) have it frozen or hidden (the step's premise); in the current frame
    `Env.OuterRevealedCovered` is kept by any write (round m525B). -/
theorem Env.RetargetFacts.lowerStepAtDepthF {D : BC.DeclCtx} {Δ : TyVarCtx}
    {Γ : BC.LftCtx} {i : Nat} {Ω Ω' : Env} (hinv : Env.SimInvariantCore D Δ Γ Ω)
    (h : Env.LowerStepAtDepthF D Δ Γ i Ω Ω') :
    Reorg D Δ Γ Ω Γ Ω' ∧ Env.RetargetFacts D Δ Γ Ω Ω' ∧ Ω'.toBC = Ω.toBC ∧
      Ω'.anchors = Ω.anchors := by
  have hwf : Env.WellFormedAndLive D Δ Γ Ω := by
    simpa only [Env.consAnonList_nil] using hinv.core.wellFormedAndLive
  obtain ⟨hr, -, -, -, hto, hb, hh, ha⟩ := h.reorg hwf hinv.hiddenWf hinv.borrowDepAcyclic hinv.closedCycles
  obtain ⟨x, root, out, Q, T, n, αs, θ₀, τs, vs, ηs, ζ, φ, k, hk, P, T₁, n₁, αs₁, αs'₁, θ₁, τs₁,
    vs₁, ηs₁, φ₁, T_d₁, hlen₁, f', hget, -, hrK, hwK, -, hP, hrc, hwP, -, -, -, hP37, -, -,
    rfl⟩ := h
  have hl : Ω.lookup i = some root := by simp [Env.lookup, hget]
  have hctK : (Value.adt T n false (some (αs, θ₀)) τs vs ηs ζ φ).IsContentContainer := by
    simp [Value.IsContentContainer]
  have hKc : (Value.adt T n false (some (αs, θ₀)) τs vs ηs ζ φ).childAt (.field k) =
      some vs[k] := by simp [Value.childAt, hk]
  have hwe : Write root (Q ++ [.field k]) f' out :=
    Write.append hrK (.fieldAdt rfl (List.getElem?_eq_getElem hk) rfl rfl (.base rfl rfl)) hwK
  have hto' : out.toBC = root.toBC := Write.toBC_through hwe hrK hctK
  have hin' : out.initLfts = root.initLfts :=
    Write.initLfts_congr hwK hrK (by rw [Value.IsContentContainer.initLfts_eq hctK,
      Value.IsContentContainer.initLfts_eq (by simp [Value.IsContentContainer])])
  obtain ⟨⟨t, ht⟩⟩ := Value.walkTree_writeAt_spine
    (let ⟨⟨t₀, ht₀⟩⟩ := Value.walkTree_lowerHeader T₁ n₁ false (some (αs₁, θ₁))
      (some (αs'₁, θ₁)) τs₁ vs₁ ηs₁ none φ₁; ⟨⟨t₀, ht₀.spineGood⟩⟩)
    P hP hrc hwP
  have horc : Env.OuterRevealedCovered D Δ Γ (Ω.update i out) := by
    by_cases hcur : i < Ω.curFrame.bindings.length
    · exact hinv.outerRevealedCovered.of_outFrames_hctx
        (fun p hp => by rwa [Env.outFrames_bindings_update_of_lt Ω i out hcur] at hp)
        (fun a => by rw [hh]) hb.hctx_eq
    refine Env.OuterRevealedCovered.walk hinv.outerRevealedCovered hwf hinv.hiddenWf hl hrK
      hctK hKc hwe t (fun P' y hcr hy hff a ha' => ?_) (fun a => by rw [hh]) hb.hctx_eq
    rcases ht P' y hcr hy with h0 | ⟨S, hS⟩
    · rw [h0] at ha'
      exact absurd ha' (Finset.notMem_empty a)
    · exact hP37 (Nat.le_of_not_lt hcur) P' S y hS hy hff a ha'
  exact ⟨hr, Env.RetargetFacts.updateAny hinv.hiddenWf hget hb hh hto' hin'
    (Write.resKept_lowerAtDepth hk hrK hwK hrc hwP) horc
    (fun _ => Value.AnchStep_m155I.fold_m158I hrK hwK), hto, ha⟩

/-- **LOWER keeps the FKS-free part of `sim_inv` in any frame** (as
    `Env.NormStepAtDepthF.simInvariantCore_outer`). -/
theorem Env.LowerStepAtDepthF.simInvariantCore_outer {D : BC.DeclCtx} {Δ : TyVarCtx}
    {Γ : BC.LftCtx} {i : Nat} {Ω Ω' : Env} (hinv : Env.SimInvariantCore D Δ Γ Ω)
    (h : Env.LowerStepAtDepthF D Δ Γ i Ω Ω') :
    Reorg D Δ Γ Ω Γ Ω' ∧ Env.SimInvariantCore D Δ Γ Ω' ∧ Ω'.toBC = Ω.toBC ∧
      Ω'.hidden = Ω.hidden ∧ Ω'.anchors = Ω.anchors := by
  obtain ⟨hr, hf, hto, ha⟩ := Env.RetargetFacts.lowerStepAtDepthF hinv h
  exact ⟨hr, hf.simInvariantCore hinv, hto, hf.hidden, ha⟩

end BorrowCheck.LLBCA

end
