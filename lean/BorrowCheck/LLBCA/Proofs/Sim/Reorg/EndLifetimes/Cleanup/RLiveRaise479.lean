module

public import BorrowCheck.LLBCA.Proofs.Sim.Reorg.EndLifetimes.Cleanup.RaiseDRChain479
public import BorrowCheck.LLBCA.Proofs.Sim.Reorg.EndLifetimes.Cleanup.OutDRNS465
public import BorrowCheck.LLBCA.Proofs.Sim.Reorg.EndLifetimes.Cleanup.GVisDG491
public import BorrowCheck.LLBCA.Proofs.Sim.Reorg.EndLifetimes.Cleanup.VisDeadIdx497

/-!
# VIS-DEAD across nested fold headers: the RAISE-DR of a failing crossing's folds (round m479B)

`reports/bc3-wB-m479.md`, P2 of `reports/bc3-wI-m478.md` (R-LIVE / R-NS of row
`Env.ProgressOpen.deadRightUngated`, `reports/bc3-wB-m440.md`, `reports/bc3-wA-m465.md`; row
`Env.ProgressOpen.leafSharedCur_m135D`).

A crossed borrow `Y` (at the structural path `P₁` of the field `k` of the fold `K` at `Q`) loses the
typing of its content at its promise; `K`'s own field type may type `Y` at a LIVE node (a bad header
naming a hidden lifetime, crate KBH), where no Dead-Right exists at `K`'s level. From an anchor `K₀`
at a prefix `Q₀` of `Q` (`Q = Q₀ ++ L`, its header kept), a raise prefix
(`Value.RDPrefix_m479B`) raises every fold between `K₀` and `K` — each to the header its parent's
RAISED field type assigns it — and `K` to `τs'`. The raised field type `F'` of `K` is DEAD-GOOD (the
anchor's view is, at an endable entry root, and dead-goodness goes down the prefix,
`Value.RDPrefix_m479B.deadGood`), and `K`'s field is typed against it at the empty index. VIS-DEAD at
`Y` in `F'` (`Value.visDeadNS_m465A`) gives a Dead-Right at or above `Y` — then, unless a selected
borrow is crossed above its first crossing, the multi-level test `Env.RaiseDRChainT_m479B` holds and
its ordered step exists (`Env.PostWalkStepRD_m385I.of_chainOrd_m479B`) — or one of the shapes of
`Env.OutDRNSShape_m465A` in `F'`.

* `Env.RLiveRes1_m479B` / `Env.RLiveRes_m479B`: what remains when no RAISE-DR step keeping the
  trigger cover exists (for one / every anchor and raise prefix);
* `Env.rLiveRes_of_noRD_m479B`: the producer's contrapositive;
* `Env.OutDRRes_m497B` (was `OutDRRes_m479B`, `OutDRRes_m491A`): row `deadRightUngated`'s residue with it.

Proof-side; no rule, invariant or definition of the simulation is changed.
-/

@[expose] public section

namespace BorrowCheck.LLBCA

variable {D : BC.DeclCtx}

/-- Proof-only (round m479B): **the residue of the multi-level RAISE-DR at one anchor and one raise
    prefix**: the anchor `Ka` at `Q₀`, the prefix along `L` down to the fold `K` (field `k`, field
    value `vk`) raised to `τs'`, the crossed borrow `Y = MB(…, α, …, τ_p, w)` at `P₁` of `vk` (new
    content `w'`): `k` indexes the raised field types and
    * (U2) `Y`'s position in `K`'s RAISED field type has a shape of `Env.OutDRNSShape_m465A` (no
      Dead-Right at or above `Y`; LIVE: a live node naming a hidden lifetime of `Y`'s chain, named
      by `K`'s lifetime arguments or by the anchor's header), or
    * (U3) the raised typing of `vk` crosses a Dead-Right at a borrow at `P₁' <+: P₁` (the first one at
      or above `Y`: the would-be leaf) and a borrow selected by the walk gate at `Q₀` is crossed
      strictly above it on `L ++ field k :: P₁'` (the multi-level test's gate clause fails).
    Round m497B (P5a): `K`'s field is typed at its LLBCα index `alphaAt ∅ root (Q₀ ++ L)` (was: the
    empty index): the U3 Dead-Right is tracked at it, the U2 shape's (NB) at the index tracked to
    `Y` from it. -/
def Env.RLiveRes1_m479B (D : BC.DeclCtx) (Δ : TyVarCtx) (Γ : BC.LftCtx)
    (Tr : Nat → Lifetime → Prop) (Ω : Env) (i : Nat) (root : Value) (Q₀ : PathElems) (Ka : Value)
    (L : PathElems) (n : Nat) (T_d : BC.TypeDecl) (αs : List (Option Lifetime))
    (τs' : List BC.Ty) (ηs : List Lifetime) (k : Nat) (vk : Value) (P₁ : PathElems)
    (α : Option Lifetime) (τ_p : BC.Ty) (w w' : Value) : Prop :=
  ∃ hk' : k < (T_d.fieldTypesExists n αs τs' (ηs.map some)).length,
    Env.OutDRNSShape_m465A D Δ (Env.hctx Γ Ω)
        (BC.Ty.alphaS (Env.hctx Γ Ω) (Value.alphaAt (Env.hctx Γ Ω) ∅ root (Q₀ ++ L)) vk.toBC
          (PathElems.toBCS P₁))
        (T_d.fieldTypesExists n αs τs' (ηs.map some))[k] P₁ α τ_p w w' ∨
      ∃ P₁' : PathElems, P₁' <+: P₁ ∧ vk.StructAlong (P₁' ++ [.deref]) ∧
        BC.SubtypeTF.DeadRightAlong D Δ.toBC (Env.hctx Γ Ω)
          (Value.alphaAt (Env.hctx Γ Ω) ∅ root (Q₀ ++ L)) vk.toBC
          (T_d.fieldTypesExists n αs τs' (ηs.map some))[k] (PathElems.toBCS (P₁' ++ [.deref])) ∧
        ∃ (X₁ X₂ : PathElems) (ℓ : LoanId) (α₀' : Lifetime) (α' : Option Lifetime)
          (τ_p_0' τ_p' : BC.Ty) (w₁ : Value),
          L ++ .field k :: P₁' = X₁ ++ .deref :: X₂ ∧
          Read Ka X₁ (.mutBorrow ℓ α₀' α' τ_p_0' τ_p' w₁) ∧ Env.WalkGate D Γ Tr Ω i root Q₀ α₀' α'

/-- Proof-only (round m479B): **the residue of the multi-level RAISE-DR**: for EVERY anchor `Ka` at
    a prefix `Q₀` of `Q` (folded spine, header kept) and EVERY raise prefix from it down to `Y`'s fold
    `K` (`Value.RDPrefix_m479B`, `K` raised to `τs'` with its own header raise and valid arguments),
    the residue `Env.RLiveRes1_m479B`. Vacuous where no anchor has a raise prefix down to `K` (U1: a
    fold between them reached through a loan or a conditional, a non-structural node or a Dead-Right
    above a nested fold in a raised field type, changed lifetime arguments, the structure round
    trip — not separated). The empty prefix (`Ka = K`, `τs' = τs`) is the Dead-Right in `K`'s own
    field. -/
def Env.RLiveRes_m479B (D : BC.DeclCtx) (Δ : TyVarCtx) (Γ : BC.LftCtx)
    (Tr : Nat → Lifetime → Prop) (Ω : Env) (i : Nat) (root : Value) (Q : PathElems) (T : String)
    (n : Nat) (αs : List (Option Lifetime)) (θ₀ : BC.Ty) (τs : List BC.Ty) (vs : List Value)
    (ηs : List Lifetime) (φ : Bool) (k : Nat) (vk : Value) (T_d : BC.TypeDecl) (P₁ : PathElems)
    (α : Option Lifetime) (τ_p : BC.Ty) (w w' : Value) : Prop :=
  ∀ (Q₀ L : PathElems) (Ta : String) (na : Nat) (αsa : List (Option Lifetime)) (θa : BC.Ty)
    (τsa : List BC.Ty) (vsa : List Value) (ηsa : List Lifetime) (φa : Bool) (Α' : BC.LftSet)
    (τs' : List BC.Ty),
    Q = Q₀ ++ L → root.FoldedSpineAlong Q₀ →
    Read root Q₀ (.adt Ta na false (some (αsa, θa)) τsa vsa ηsa none φa) →
    Value.RDPrefix_m479B D Δ (Env.hctx Γ Ω) (Value.alphaAt (Env.hctx Γ Ω) ∅ root Q₀)
      (.adt Ta na false (some (αsa, θa)) τsa vsa ηsa none φa) τsa L Α'
      (.adt T n false (some (αs, θ₀)) τs vs ηs none φ) τs' →
    BC.HdrRaise_m396B D Δ.toBC (Env.hctx Γ Ω) T_d τs τs' →
    (∀ τ ∈ τs', τ.ValidLifetimes (Env.hctx Γ Ω)) →
    Env.RLiveRes1_m479B D Δ Γ Tr Ω i root Q₀ (.adt Ta na false (some (αsa, θa)) τsa vsa ηsa none φa)
      L n T_d αs τs' ηs k vk P₁ α τ_p w w'

/-- Proof-only (round m609A, `reports/bc3-wA-m609.md`): **`Env.RLiveRes1_m479B` at a chosen index `ΑK` of `K`'s
    field** (there: `K`'s LLBCα index `alphaAt ∅ root (Q₀ ++ L)`; here any index, e.g. `∅` at a field-local fold,
    `Value.FoldedFieldsLocal`): the U2 shape at the index tracked to `Y` from `ΑK`, or the U3 Dead-Right at `ΑK`
    with a selected borrow crossed above it. -/
def Env.RLiveRes1At_m609A (D : BC.DeclCtx) (Δ : TyVarCtx) (Γ : BC.LftCtx)
    (Tr : Nat → Lifetime → Prop) (Ω : Env) (i : Nat) (root : Value) (Q₀ : PathElems) (Ka : Value)
    (L : PathElems) (n : Nat) (T_d : BC.TypeDecl) (αs : List (Option Lifetime))
    (τs' : List BC.Ty) (ηs : List Lifetime) (k : Nat) (vk : Value) (P₁ : PathElems)
    (α : Option Lifetime) (τ_p : BC.Ty) (w w' : Value) (ΑK : BC.LftSet) : Prop :=
  ∃ hk' : k < (T_d.fieldTypesExists n αs τs' (ηs.map some)).length,
    Env.OutDRNSShape_m465A D Δ (Env.hctx Γ Ω)
        (BC.Ty.alphaS (Env.hctx Γ Ω) ΑK vk.toBC (PathElems.toBCS P₁))
        (T_d.fieldTypesExists n αs τs' (ηs.map some))[k] P₁ α τ_p w w' ∨
      ∃ P₁' : PathElems, P₁' <+: P₁ ∧ vk.StructAlong (P₁' ++ [.deref]) ∧
        BC.SubtypeTF.DeadRightAlong D Δ.toBC (Env.hctx Γ Ω) ΑK vk.toBC
          (T_d.fieldTypesExists n αs τs' (ηs.map some))[k] (PathElems.toBCS (P₁' ++ [.deref])) ∧
        ∃ (X₁ X₂ : PathElems) (ℓ : LoanId) (α₀' : Lifetime) (α' : Option Lifetime)
          (τ_p_0' τ_p' : BC.Ty) (w₁ : Value),
          L ++ .field k :: P₁' = X₁ ++ .deref :: X₂ ∧
          Read Ka X₁ (.mutBorrow ℓ α₀' α' τ_p_0' τ_p' w₁) ∧ Env.WalkGate D Γ Tr Ω i root Q₀ α₀' α'

/-- Proof-only (round m609A): **`Env.RLiveRes_m479B` with `K`'s field typed at `∅`** — for every anchor and raise
    prefix down to `K`, `Env.RLiveRes1At_m609A` at the empty index (the residue at a field-local fold,
    `Env.rLiveResZ_of_noRD_m609A`). -/
def Env.RLiveResZ_m609A (D : BC.DeclCtx) (Δ : TyVarCtx) (Γ : BC.LftCtx)
    (Tr : Nat → Lifetime → Prop) (Ω : Env) (i : Nat) (root : Value) (Q : PathElems) (T : String)
    (n : Nat) (αs : List (Option Lifetime)) (θ₀ : BC.Ty) (τs : List BC.Ty) (vs : List Value)
    (ηs : List Lifetime) (φ : Bool) (k : Nat) (vk : Value) (T_d : BC.TypeDecl) (P₁ : PathElems)
    (α : Option Lifetime) (τ_p : BC.Ty) (w w' : Value) : Prop :=
  ∀ (Q₀ L : PathElems) (Ta : String) (na : Nat) (αsa : List (Option Lifetime)) (θa : BC.Ty)
    (τsa : List BC.Ty) (vsa : List Value) (ηsa : List Lifetime) (φa : Bool) (Α' : BC.LftSet)
    (τs' : List BC.Ty),
    Q = Q₀ ++ L → root.FoldedSpineAlong Q₀ →
    Read root Q₀ (.adt Ta na false (some (αsa, θa)) τsa vsa ηsa none φa) →
    Value.RDPrefix_m479B D Δ (Env.hctx Γ Ω) (Value.alphaAt (Env.hctx Γ Ω) ∅ root Q₀)
      (.adt Ta na false (some (αsa, θa)) τsa vsa ηsa none φa) τsa L Α'
      (.adt T n false (some (αs, θ₀)) τs vs ηs none φ) τs' →
    BC.HdrRaise_m396B D Δ.toBC (Env.hctx Γ Ω) T_d τs τs' →
    (∀ τ ∈ τs', τ.ValidLifetimes (Env.hctx Γ Ω)) →
    Env.RLiveRes1At_m609A D Δ Γ Tr Ω i root Q₀ (.adt Ta na false (some (αsa, θa)) τsa vsa ηsa none φa)
      L n T_d αs τs' ηs k vk P₁ α τ_p w w' ∅

/-- **VIS-DEAD at one anchor and one raise prefix, at a sub-index** (round m609A, `reports/bc3-wA-m609.md`;
    the body of `Env.rLiveRes1_of_noRD_m491A` with `K`'s field typed at ANY sub-index `ΑK` of its LLBCα index,
    `hsubK`; e.g. `ΑK = ∅` at a field-local fold, `Value.FoldedFieldsLocal`): VIS-DEAD at `ΑK`
    (`Value.visDeadNSA_m497B`) and, at a Dead-Right, the chain's leaf at the sub-index (`Value.RDChain_m479B.leaf`). -/
theorem Env.rLiveRes1At_of_noRD_m609A {Δ : TyVarCtx} {Γ : BC.LftCtx} {Ω : Env}
    {Tr : Nat → Lifetime → Prop} (hc : Env.SimInvariantCore D Δ Γ Ω) {i : Nat} {x : String}
    {root : Value} (hb : Ω.bindings[i]? = some (.named x, root))
    (hcur : i < Ω.curFrame.bindings.length)
    (hHA : ∀ Ω', Env.PostWalkStepRD_m385I D Δ Γ Tr Ω Ω' →
      Ω'.hidden = Ω.hidden ∧ Ω'.anchors = Ω.anchors)
    (hrd : ¬ ∃ Ω₃, Env.PostWalkStepRD_m385I D Δ Γ Tr Ω Ω₃ ∧
      (Env.TrigCov_m466B D Δ Γ Ω → Env.TrigCov_m466B D Δ Γ Ω₃))
    {Q : PathElems} {T : String} {n : Nat} {αs : List (Option Lifetime)} {θ₀ : BC.Ty}
    {τs : List BC.Ty} {vs : List Value} {ηs : List Lifetime} {φ : Bool} {k : Nat}
    (hk : k < vs.length) (hQ : root.FoldedSpineAlong Q)
    (hrK : Read root Q (.adt T n false (some (αs, θ₀)) τs vs ηs none φ))
    {T_d : BC.TypeDecl} (hTd : D.HasTypeDecl T T_d)
    {P₁ : PathElems} {ℓ : LoanId} {α₀ : Lifetime} {α : Option Lifetime} {τ_p_0 τ_p : BC.Ty}
    {w w' : Value} (hP₁ : vs[k].StructAlong P₁)
    (hrY : Read vs[k] P₁ (.mutBorrow ℓ α₀ α τ_p_0 τ_p w))
    {ΑK : BC.LftSet} (hΑK : ΑK ⊆ Value.alphaAt (Env.hctx Γ Ω) ∅ root Q)
    (hsubK : ∀ hk'o : k < (T_d.fieldTypesExists n αs τs (ηs.map some)).length,
      BC.Subtype D Δ.toBC (Env.hctx Γ Ω) ΑK vs[k].toBC
        (T_d.fieldTypesExists n αs τs (ηs.map some))[k])
    (hflt : BC.LftSet.filterLe (Env.hctx Γ Ω) α
      (BC.Ty.alphaS (Env.hctx Γ Ω) ΑK vs[k].toBC (PathElems.toBCS P₁)) = ∅)
    (hnt : ¬ HasType D Δ (Env.hctx Γ Ω) ∅ w' τ_p)
    {Q₀ L : PathElems} {Ta : String} {na : Nat} {αsa : List (Option Lifetime)} {θa : BC.Ty}
    {τsa : List BC.Ty} {vsa : List Value} {ηsa : List Lifetime} {φa : Bool} {Α' : BC.LftSet}
    {τs' : List BC.Ty} (hQe : Q = Q₀ ++ L) (hQ₀ : root.FoldedSpineAlong Q₀)
    (hrKa : Read root Q₀ (.adt Ta na false (some (αsa, θa)) τsa vsa ηsa none φa))
    (hpre : Value.RDPrefix_m479B D Δ (Env.hctx Γ Ω) (Value.alphaAt (Env.hctx Γ Ω) ∅ root Q₀)
      (.adt Ta na false (some (αsa, θa)) τsa vsa ηsa none φa) τsa L Α'
      (.adt T n false (some (αs, θ₀)) τs vs ηs none φ) τs')
    (hhr : BC.HdrRaise_m396B D Δ.toBC (Env.hctx Γ Ω) T_d τs τs')
    (hvτ' : ∀ τ ∈ τs', τ.ValidLifetimes (Env.hctx Γ Ω))
    (hcl : ∀ hk' : k < (T_d.fieldTypesExists n αs τs' (ηs.map some)).length,
      BC.Ty.DeadClauseAt_m491A D Δ.toBC (Env.hctx Γ Ω)
        (T_d.fieldTypesExists n αs τs' (ηs.map some))[k] (PathElems.toBCS P₁)) :
    Env.RLiveRes1At_m609A D Δ Γ Tr Ω i root Q₀ (.adt Ta na false (some (αsa, θa)) τsa vsa ηsa none φa)
      L n T_d αs τs' ηs k vs[k] P₁ α τ_p w w' ΑK := by
  have hcons : Env.consAnonList [] Ω = Ω := by simp [Env.consAnonList]
  have hwf : Env.WellFormedAndLive D Δ Γ Ω := hcons ▸ hc.core.wellFormedAndLive
  have hD : D.WellFormed := hwf.declsWf
  have hmem : (BC.Binder.named x, root) ∈ Ω.bindings := List.mem_of_getElem? hb
  set Γh := Env.hctx Γ Ω
  have hwfR := hwf.bindingsWf _ hmem
  subst hQe
  /- the indices: `K`'s is the fold's LLBCα index -/
  have hΑ' : Α' = Value.alphaAt Γh ∅ root (Q₀ ++ L) := by
    rw [hpre.alpha, ← Value.alphaAt_append hrKa]
  have hwfK := Value.WellFormed.read_at_spine hrK hwfR hQ
  have hwfK₀ := hwfK
  obtain ⟨T_d', hT', -, -, hτs, -, -, -, hlen, -, -, hvs, hτwf⟩ := hwfK₀
  cases hTd.unique hT'
  simp only [Bool.false_eq_true, if_false, Option.map_some, Option.getD_some] at hlen
  have hk' : k < (T_d.fieldTypesExists n αs τs' (ηs.map some)).length := by
    rw [BC.TypeDecl.length_fieldTypesExists]
    rw [BC.TypeDecl.length_fieldTypesExists] at hlen
    exact hlen ▸ hk
  have hk'o : k < (T_d.fieldTypesExists n αs τs (ηs.map some)).length := hlen ▸ hk
  refine ⟨hk', ?_⟩
  /- `K`'s field typed against the raised field type, at the sub-index `ΑK` -/
  obtain ⟨hlenτ, hτv, hcallv, hwτ'⟩ := hhr
  have hwτs' : ∀ τ ∈ τs', BC.Ty.WellFormed D Δ.toBC τ := by
    intro v hv
    obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.mp hv
    exact hwτ' j hj
  have hfs := BC.HdrRaise_m396B.fieldSub ⟨hlenτ, hτv, hcallv, hwτ'⟩ hD hTd hτs hτwf (αs := αs)
    n (ηs.map some) ΑK
  have hfwf : vs[k].toBC.WellFormed D Δ.toBC :=
    ((Values.WellFormed.get hvs k hk).weak hD).toBCWF
  have hFwf : (T_d.fieldTypesExists n αs τs' (ηs.map some))[k].WellFormed D Δ.toBC :=
    BC.TypeDecl.fieldTypesExists_wellFormed_of_args hD hTd (hlenτ ▸ hτs).symm hwτs' k hk'
  have hsub : BC.Subtype D Δ.toBC Γh ΑK vs[k].toBC
      (T_d.fieldTypesExists n αs τs' (ηs.map some))[k] :=
    BC.SubtypeM.trans (hsubK hk'o) (hfs k hk'o hk')
  rcases Value.visDeadNSA_m497B hfwf hFwf (hsub.toTransFree hD hfwf) hflt (hcl hk') hP₁ hrY hnt with
    hdr | hshape
  swap
  · exact .inl hshape
  /- a Dead-Right at or above `Y`: its first crossing `P₁'` is the would-be leaf; the chain test holds
     unless a selected borrow is crossed above it -/
  have hS₂ : vs[k].StructAlong (P₁ ++ [.deref]) :=
    Value.StructAlong.append hrY hP₁ (by simp [Value.StructAlong])
  have htoP : ∀ L : PathElems, PathElems.toBCS (L ++ [.deref]) = PathElems.toBCS L ++ [.deref] :=
    fun L => by
      rw [PathElems.toBCS_append_m409B]
      rfl
  obtain ⟨Q₁b, Q₂b, ab, bb, tp, tc, tp', tc', hQe', hσ₁, hτ₁, hodr⟩ := hdr
  obtain ⟨P₁', P₂', ℓ'', α₀'', α'', τ_p_0'', τ_p'', w'', hPe', hto', hrL⟩ :=
    hS₂.mutBorrow_of_toBC_drr hQe' hσ₁
  have hpreP : P₁' <+: P₁ := PathElems.prefix_of_deref_m465A hPe'
  have hSL : vs[k].StructAlong (P₁' ++ [.deref]) :=
    Value.StructAlong.append hrL (Value.StructAlong.prefix_fdr (hPe' ▸ hS₂) hrL)
      (by simp [Value.StructAlong])
  have hdrL : BC.SubtypeTF.DeadRightAlong D Δ.toBC Γh ΑK vs[k].toBC
      (T_d.fieldTypesExists n αs τs' (ηs.map some))[k] (PathElems.toBCS (P₁' ++ [.deref])) :=
    ⟨Q₁b, [], ab, bb, tp, tc, tp', tc', by rw [htoP, hto'], hσ₁, hτ₁, hodr⟩
  by_cases hsel : ∃ (X₁ X₂ : PathElems) (ℓ' : LoanId) (α₀' : Lifetime) (α' : Option Lifetime)
      (τ_p_0' τ_p' : BC.Ty) (w₁ : Value),
      L ++ .field k :: P₁' = X₁ ++ .deref :: X₂ ∧
      Read (.adt Ta na false (some (αsa, θa)) τsa vsa ηsa none φa) X₁
        (.mutBorrow ℓ' α₀' α' τ_p_0' τ_p' w₁) ∧ Env.WalkGate D Γ Tr Ω i root Q₀ α₀' α'
  · exact .inr ⟨P₁', hpreP, hSL, hdrL, hsel⟩
  exfalso
  have hleaf : Value.RDChain_m479B D Δ Γh Α' (.adt T n false (some (αs, θ₀)) τs vs ηs none φ) τs'
      (.field k :: P₁') :=
    .leaf hk hTd hk' ⟨hlenτ, hτv, hcallv, hwτ'⟩ hvτ' hSL (by rw [hΑ']; exact hΑK) hsub hdrL
  refine hrd (Env.PostWalkStepRD_m385I.of_chainOrd_m479B hc hb hcur
    ⟨Q₀, Ta, na, αsa, θa, τsa, vsa, ηsa, φa, L ++ .field k :: P₁', hQ₀, hrKa, hpre.chain hleaf,
      fun X₁ X₂ ℓ' α₀' α' τ_p_0' τ_p' w₁ he hr' hg =>
        hsel ⟨X₁, X₂, ℓ', α₀', α', τ_p_0', τ_p', w₁, he, hr', hg⟩⟩ hHA)

/-- **VIS-DEAD at one anchor and one raise prefix** (round m491A; the body of round m479B's
    `Env.rLiveRes_of_noRD_m479B` at a fixed anchor `Ka` at `Q₀` and raise prefix down to `Y`'s fold `K`):
    with no RAISE-DR step keeping the trigger cover (`hrd`), if the raised field type `F'` of `K` has
    its dead clause at `Y`'s node (`hcl`), the crossed borrow `Y` whose new content misses its promise is
    in `Env.RLiveRes1_m479B`: `K`'s field is typed against `F'` (its stored typing and
    `BC.HdrRaise_m396B.fieldSub`), VIS-DEAD at `Y` (`Value.visDeadNS_m465A`) gives a shape (U2) or a
    Dead-Right at or above `Y`, whose first crossing is the leaf of a RAISE-DR chain
    (`Value.RDPrefix_m479B.chain`) unless a selected borrow is crossed above it (U3); the chain's ordered
    step (`of_chainOrd_m479B`) contradicts `hrd`. No DEAD-GOOD is read: the empty prefix serves a
    non-endable root with no G_vis (P7, `reports/bc3-wA-m491.md`).
    Round m497B (P5a): `K` at ANY LLBCα index `Α = alphaAt ∅ root Q` (was: `hΑ : Α = ∅`), given that
    `Y`'s content is compared at `∅` (`hflt`; every crossing the gate selects at the current frame,
    when `Α` has no hidden member, `Env.selFlt_m497B`): VIS-DEAD at `Α` (`Value.visDeadNSA_m497B`). -/
theorem Env.rLiveRes1_of_noRD_m491A {Δ : TyVarCtx} {Γ : BC.LftCtx} {Ω : Env}
    {Tr : Nat → Lifetime → Prop} (hc : Env.SimInvariantCore D Δ Γ Ω) {i : Nat} {x : String}
    {root : Value} (hb : Ω.bindings[i]? = some (.named x, root))
    (hcur : i < Ω.curFrame.bindings.length)
    (hHA : ∀ Ω', Env.PostWalkStepRD_m385I D Δ Γ Tr Ω Ω' →
      Ω'.hidden = Ω.hidden ∧ Ω'.anchors = Ω.anchors)
    (hrd : ¬ ∃ Ω₃, Env.PostWalkStepRD_m385I D Δ Γ Tr Ω Ω₃ ∧
      (Env.TrigCov_m466B D Δ Γ Ω → Env.TrigCov_m466B D Δ Γ Ω₃))
    {Q : PathElems} {T : String} {n : Nat} {αs : List (Option Lifetime)} {θ₀ : BC.Ty}
    {τs : List BC.Ty} {vs : List Value} {ηs : List Lifetime} {φ : Bool} {k : Nat}
    (hk : k < vs.length) (hQ : root.FoldedSpineAlong Q)
    (hrK : Read root Q (.adt T n false (some (αs, θ₀)) τs vs ηs none φ))
    {T_d : BC.TypeDecl} (hTd : D.HasTypeDecl T T_d)
    {P₁ : PathElems} {ℓ : LoanId} {α₀ : Lifetime} {α : Option Lifetime} {τ_p_0 τ_p : BC.Ty}
    {w w' : Value} (hP₁ : vs[k].StructAlong P₁)
    (hrY : Read vs[k] P₁ (.mutBorrow ℓ α₀ α τ_p_0 τ_p w))
    (hflt : BC.LftSet.filterLe (Env.hctx Γ Ω) α
      (BC.Ty.alphaS (Env.hctx Γ Ω) (Value.alphaAt (Env.hctx Γ Ω) ∅ root Q) vs[k].toBC
        (PathElems.toBCS P₁)) = ∅)
    (hnt : ¬ HasType D Δ (Env.hctx Γ Ω) ∅ w' τ_p)
    {Q₀ L : PathElems} {Ta : String} {na : Nat} {αsa : List (Option Lifetime)} {θa : BC.Ty}
    {τsa : List BC.Ty} {vsa : List Value} {ηsa : List Lifetime} {φa : Bool} {Α' : BC.LftSet}
    {τs' : List BC.Ty} (hQe : Q = Q₀ ++ L) (hQ₀ : root.FoldedSpineAlong Q₀)
    (hrKa : Read root Q₀ (.adt Ta na false (some (αsa, θa)) τsa vsa ηsa none φa))
    (hpre : Value.RDPrefix_m479B D Δ (Env.hctx Γ Ω) (Value.alphaAt (Env.hctx Γ Ω) ∅ root Q₀)
      (.adt Ta na false (some (αsa, θa)) τsa vsa ηsa none φa) τsa L Α'
      (.adt T n false (some (αs, θ₀)) τs vs ηs none φ) τs')
    (hhr : BC.HdrRaise_m396B D Δ.toBC (Env.hctx Γ Ω) T_d τs τs')
    (hvτ' : ∀ τ ∈ τs', τ.ValidLifetimes (Env.hctx Γ Ω))
    (hcl : ∀ hk' : k < (T_d.fieldTypesExists n αs τs' (ηs.map some)).length,
      BC.Ty.DeadClauseAt_m491A D Δ.toBC (Env.hctx Γ Ω)
        (T_d.fieldTypesExists n αs τs' (ηs.map some))[k] (PathElems.toBCS P₁)) :
    Env.RLiveRes1_m479B D Δ Γ Tr Ω i root Q₀ (.adt Ta na false (some (αsa, θa)) τsa vsa ηsa none φa)
      L n T_d αs τs' ηs k vs[k] P₁ α τ_p w w' := by
  have hcons : Env.consAnonList [] Ω = Ω := by simp [Env.consAnonList]
  have hwf : Env.WellFormedAndLive D Δ Γ Ω := hcons ▸ hc.core.wellFormedAndLive
  have hmem : (BC.Binder.named x, root) ∈ Ω.bindings := List.mem_of_getElem? hb
  have hwfK := Value.WellFormed.read_at_spine hrK (hwf.bindingsWf _ hmem) hQ
  obtain ⟨T_d', hT', -, -, -, -, -, -, -, -, hty, -, -⟩ := hwfK
  cases hTd.unique hT'
  simp only [Bool.false_eq_true, if_false, Option.map_some, Option.getD_some] at hty
  have h := Env.rLiveRes1At_of_noRD_m609A hc hb hcur hHA hrd hk hQ hrK hTd hP₁ hrY subset_rfl
    (fun hk'o => hty trivial k hk hk'o) hflt hnt hQe hQ₀ hrKa hpre hhr hvτ' hcl
  subst hQe
  exact h

/-- **VIS-DEAD across nested fold headers** (round m479B): at a current-frame binding whose BC view
    is dead-good, with no RAISE-DR step keeping the trigger cover (`hrd`), a crossed borrow `Y` (at
    the structural path `P₁` of the field `k` of the fold `K` at the folded spine `Q`, `K` at the
    empty index) whose new content `w'` misses its promise is in the residue `Env.RLiveRes_m479B`:
    for every anchor and raise prefix down to `K`, the raised field type `F'` is dead-good
    (`Value.RDPrefix_m479B.deadGood`), so it has its dead clause at `Y`'s node, and
    `Env.rLiveRes1_of_noRD_m491A` applies.
    Round m491A (P7, `reports/bc3-wA-m491.md`): the dead-good root is replaced by a G_vis node of `Q`
    (`hgv : Env.TrigGVis_m471B … root Q`, a dead-good node at a visible prefix of `Q`; a dead-good root
    gives it, `Env.TrigGVis_m471B.of_root_m491A`): every anchor's view is dead-good from it
    (`Env.TrigGVis_m471B.anchorDG_m491A`), so the lemma also serves non-endable roots with G_vis.
    Round m497B (P5a): `K` at any LLBCα index, `Y`'s content compared at `∅` (`hflt`). -/
theorem Env.rLiveRes_of_noRD_m479B {Δ : TyVarCtx} {Γ : BC.LftCtx} {Ω : Env}
    {Tr : Nat → Lifetime → Prop} (hc : Env.SimInvariantCore D Δ Γ Ω) {i : Nat} {x : String}
    {root : Value} (hb : Ω.bindings[i]? = some (.named x, root))
    (hcur : i < Ω.curFrame.bindings.length)
    (hHA : ∀ Ω', Env.PostWalkStepRD_m385I D Δ Γ Tr Ω Ω' →
      Ω'.hidden = Ω.hidden ∧ Ω'.anchors = Ω.anchors)
    (hrd : ¬ ∃ Ω₃, Env.PostWalkStepRD_m385I D Δ Γ Tr Ω Ω₃ ∧
      (Env.TrigCov_m466B D Δ Γ Ω → Env.TrigCov_m466B D Δ Γ Ω₃))
    {Q : PathElems} (hgv : Env.TrigGVis_m471B D Δ (Env.hctx Γ Ω) root Q) {T : String} {n : Nat}
    {αs : List (Option Lifetime)} {θ₀ : BC.Ty}
    {τs : List BC.Ty} {vs : List Value} {ηs : List Lifetime} {φ : Bool} {k : Nat}
    (hk : k < vs.length) (hQ : root.FoldedSpineAlong Q)
    (hrK : Read root Q (.adt T n false (some (αs, θ₀)) τs vs ηs none φ))
    {T_d : BC.TypeDecl} (hTd : D.HasTypeDecl T T_d)
    {P₁ : PathElems} {ℓ : LoanId} {α₀ : Lifetime} {α : Option Lifetime} {τ_p_0 τ_p : BC.Ty}
    {w w' : Value} (hP₁ : vs[k].StructAlong P₁)
    (hrY : Read vs[k] P₁ (.mutBorrow ℓ α₀ α τ_p_0 τ_p w))
    (hflt : BC.LftSet.filterLe (Env.hctx Γ Ω) α
      (BC.Ty.alphaS (Env.hctx Γ Ω) (Value.alphaAt (Env.hctx Γ Ω) ∅ root Q) vs[k].toBC
        (PathElems.toBCS P₁)) = ∅)
    (hnt : ¬ HasType D Δ (Env.hctx Γ Ω) ∅ w' τ_p) :
    Env.RLiveRes_m479B D Δ Γ Tr Ω i root Q T n αs θ₀ τs vs ηs φ k vs[k] T_d P₁ α τ_p w w' := by
  intro Q₀ L Ta na αsa θa τsa vsa ηsa φa Α' τs' hQe hQ₀ hrKa hpre hhr hvτ'
  have hcons : Env.consAnonList [] Ω = Ω := by simp [Env.consAnonList]
  have hwf : Env.WellFormedAndLive D Δ Γ Ω := hcons ▸ hc.core.wellFormedAndLive
  have hhw : Env.HiddenWf Γ Ω := hc.hiddenWf
  have hD : D.WellFormed := hwf.declsWf
  have hmem : (BC.Binder.named x, root) ∈ Ω.bindings := List.mem_of_getElem? hb
  have hl : Ω.lookup i = some root := by simp [Env.lookup, hb]
  set Γh := Env.hctx Γ Ω
  have hwfR := hwf.bindingsWf _ hmem
  have hHLR : root.HiddenLive Γh := Env.hiddenLive_of_lookup_hctx hl _
  /- the raised field type is dead-good -/
  have hwfKa := Value.WellFormed.read_at_spine hrKa hwfR hQ₀
  have hgKa := hgv.anchorDG_m491A hD hQe hQ₀ hrKa hwfR (hhw.2.2.2 _ _ hmem) hHLR
  rw [Value.toBC_adtF_m396B] at hgKa
  have hgK := hpre.deadGood hwfKa (fun η hη => hHLR η (hrKa.hidden_subset η hη)) hgKa
  have hgK' : BC.Ty.DeadGood_m256A D Δ.toBC Γh (.adt T (αs.map BC.LftVar.ofOpt) τs') := hgK
  have hwfK := Value.WellFormed.read_at_spine hrK hwfR hQ
  obtain ⟨T_d', hT', -, -, -, -, -, hex, -⟩ := hwfK
  cases hTd.unique hT'
  obtain ⟨hηl, -, -⟩ := hex rfl
  have hok : ∀ g ∈ ηs.map some, ¬ BC.LftDead Γh g := by
    intro g hg' hdead
    obtain ⟨η, hη, rfl⟩ := List.mem_map.mp hg'
    cases hdead with
    | dead heq hnl =>
        cases heq
        exact hnl (hHLR η (hrK.hidden_subset η (by simp [Value.hidden, hη])))
    | emptyDead heq => cases heq
  exact Env.rLiveRes1_of_noRD_m491A hc hb hcur hHA hrd hk hQ hrK hTd hP₁ hrY hflt hnt hQe hQ₀ hrKa
    hpre hhr hvτ' fun hk' => BC.Ty.DeadGood_m256A.deadClause_m491A
      (hgK'.along (.adt hTd (by simpa using hηl) hok (List.getElem?_eq_getElem hk') .nil)) _

/-- **VIS-DEAD across nested fold headers at a field-local fold** (round m609A, `reports/bc3-wA-m609.md`;
    `Env.rLiveRes_of_noRD_m479B` with `K`'s field typed at `∅`): when `K` is field-local
    (`Value.FoldedFieldsLocal`: its fields typed at `∅`), the crossing's content is compared at `∅` for free
    (`BC.Ty.alphaS_empty`), and every anchor and raise prefix give `Env.RLiveRes1At_m609A` at `∅`
    (`Env.rLiveRes1At_of_noRD_m609A`), whatever the fold's LLBCα index. -/
theorem Env.rLiveResZ_of_noRD_m609A {Δ : TyVarCtx} {Γ : BC.LftCtx} {Ω : Env}
    {Tr : Nat → Lifetime → Prop} (hc : Env.SimInvariantCore D Δ Γ Ω) {i : Nat} {x : String}
    {root : Value} (hb : Ω.bindings[i]? = some (.named x, root))
    (hcur : i < Ω.curFrame.bindings.length)
    (hHA : ∀ Ω', Env.PostWalkStepRD_m385I D Δ Γ Tr Ω Ω' →
      Ω'.hidden = Ω.hidden ∧ Ω'.anchors = Ω.anchors)
    (hrd : ¬ ∃ Ω₃, Env.PostWalkStepRD_m385I D Δ Γ Tr Ω Ω₃ ∧
      (Env.TrigCov_m466B D Δ Γ Ω → Env.TrigCov_m466B D Δ Γ Ω₃))
    {Q : PathElems} (hgv : Env.TrigGVis_m471B D Δ (Env.hctx Γ Ω) root Q) {T : String} {n : Nat}
    {αs : List (Option Lifetime)} {θ₀ : BC.Ty}
    {τs : List BC.Ty} {vs : List Value} {ηs : List Lifetime} {φ : Bool} {k : Nat}
    (hk : k < vs.length) (hQ : root.FoldedSpineAlong Q)
    (hrK : Read root Q (.adt T n false (some (αs, θ₀)) τs vs ηs none φ))
    (hFL : (Value.adt T n false (some (αs, θ₀)) τs vs ηs none φ).FoldedFieldsLocal D Δ
      (Env.hctx Γ Ω))
    {T_d : BC.TypeDecl} (hTd : D.HasTypeDecl T T_d)
    {P₁ : PathElems} {ℓ : LoanId} {α₀ : Lifetime} {α : Option Lifetime} {τ_p_0 τ_p : BC.Ty}
    {w w' : Value} (hP₁ : vs[k].StructAlong P₁)
    (hrY : Read vs[k] P₁ (.mutBorrow ℓ α₀ α τ_p_0 τ_p w))
    (hnt : ¬ HasType D Δ (Env.hctx Γ Ω) ∅ w' τ_p) :
    Env.RLiveResZ_m609A D Δ Γ Tr Ω i root Q T n αs θ₀ τs vs ηs φ k vs[k] T_d P₁ α τ_p w w' := by
  intro Q₀ L Ta na αsa θa τsa vsa ηsa φa Α' τs' hQe hQ₀ hrKa hpre hhr hvτ'
  have hcons : Env.consAnonList [] Ω = Ω := by simp [Env.consAnonList]
  have hwf : Env.WellFormedAndLive D Δ Γ Ω := hcons ▸ hc.core.wellFormedAndLive
  have hhw : Env.HiddenWf Γ Ω := hc.hiddenWf
  have hD : D.WellFormed := hwf.declsWf
  have hmem : (BC.Binder.named x, root) ∈ Ω.bindings := List.mem_of_getElem? hb
  have hl : Ω.lookup i = some root := by simp [Env.lookup, hb]
  set Γh := Env.hctx Γ Ω
  have hwfR := hwf.bindingsWf _ hmem
  have hHLR : root.HiddenLive Γh := Env.hiddenLive_of_lookup_hctx hl _
  /- the raised field type is dead-good -/
  have hwfKa := Value.WellFormed.read_at_spine hrKa hwfR hQ₀
  have hgKa := hgv.anchorDG_m491A hD hQe hQ₀ hrKa hwfR (hhw.2.2.2 _ _ hmem) hHLR
  rw [Value.toBC_adtF_m396B] at hgKa
  have hgK := hpre.deadGood hwfKa (fun η hη => hHLR η (hrKa.hidden_subset η hη)) hgKa
  have hgK' : BC.Ty.DeadGood_m256A D Δ.toBC Γh (.adt T (αs.map BC.LftVar.ofOpt) τs') := hgK
  have hwfK := Value.WellFormed.read_at_spine hrK hwfR hQ
  obtain ⟨T_d', hT', -, -, -, -, -, hex, -⟩ := hwfK
  cases hTd.unique hT'
  obtain ⟨hηl, -, -⟩ := hex rfl
  have hok : ∀ g ∈ ηs.map some, ¬ BC.LftDead Γh g := by
    intro g hg' hdead
    obtain ⟨η, hη, rfl⟩ := List.mem_map.mp hg'
    cases hdead with
    | dead heq hnl =>
        cases heq
        exact hnl (hHLR η (hrK.hidden_subset η (by simp [Value.hidden, hη])))
    | emptyDead heq => cases heq
  /- `K`'s fields at `∅`; the content compared at `∅` -/
  have hsubK : ∀ hk'o : k < (T_d.fieldTypesExists n αs τs (ηs.map some)).length,
      BC.Subtype D Δ.toBC Γh ∅ vs[k].toBC (T_d.fieldTypesExists n αs τs (ηs.map some))[k] :=
    fun hk'o => by
      have h' := hFL T n αs θ₀ τs vs ηs none φ T_d rfl hTd k hk hk'o
      simpa [HasType, BC.LftCtx.killOpt] using h'
  have hflt : BC.LftSet.filterLe Γh α (BC.Ty.alphaS Γh ∅ vs[k].toBC (PathElems.toBCS P₁)) = ∅ := by
    rw [BC.Ty.alphaS_empty]
    simp
  exact Env.rLiveRes1At_of_noRD_m609A hc hb hcur hHA hrd hk hQ hrK hTd hP₁ hrY
    (Finset.empty_subset _) hsubK hflt hnt hQe hQ₀ hrKa hpre hhr hvτ' fun hk' =>
      BC.Ty.DeadGood_m256A.deadClause_m491A
        (hgK'.along (.adt hTd (by simpa using hηl) hok (List.getElem?_eq_getElem hk') .nil)) _

/-- Proof-only (round m479B): **the residue of row `deadRightUngated`** (`Env.OutDRRes_m465A` with
    its R-NS shape disjunct and its R-LIVE disjunct each conjoined with `Env.RLiveRes_m479B`: the
    one-fold-out RAISE-DR at the failing crossing `Y` fails at every enclosing fold at a structural
    distance — the readers take that step when it exists, `Env.rLiveRes_of_noRD_m479B`).
    Round m491A (P7, `reports/bc3-wA-m491.md`; was `Env.OutDRRes_m479B`): (1) the written location
    `⟨i, Q ++ field k :: P⟩` is SAFE (`Env.CrossSafeF_m471B`: every failing IFR subject of the trigger
    cover crossed there has G_vis), as at every reader; (2) the endable-entry-root guard is replaced by
    G_vis at the fold's position (`Env.TrigGVis_m471B … root Q`, implied by it): the R-NS disjunct
    holds it in place of `Env.EntryEndableRoot_m409B`; (3) the R-CR disjunct (DU-6) is narrowed: no
    dead-good node at a visible prefix of the fold (`¬ Env.TrigGVis_m471B … root Q`; with (1), every
    crossed cover subject passed (R) before the step), and a selected crossing `Y` whose new content
    misses its promise at a position that is not structural, or has a shape of
    `Env.OutDRNSShape_m465A` (NH / NB / LIVE / DC), or is a dead node of the field type WITHOUT its
    dead clause (`¬ BC.Ty.DeadClauseAt_m491A`: m405I's bad dead node, F4) — a Dead-Right at or above
    `Y` is a strictly shorter outer-level DEAD-RIGHT-F, taken by the readers at either End.
    **Round m497B (P5a + R1, `reports/bc3-wB-m497.md`; was `Env.OutDRRes_m491A`):** (4) R-IDX (DU-5)
    is narrowed from "the fold's LLBCα index is non-empty" to "the fold's folded spine crosses a
    VISIBLE shared loan of a HIDDEN lifetime" (`Value.alphaAt_hiddenSL_m497B`: the only source of a
    hidden member of the index): with no hidden member, every crossing the gate selects at the
    current frame has its content compared at `∅` (`Env.selFlt_m497B`) and VIS-DEAD runs at the
    fold's index (`Value.visDeadKA_m495I`, `Value.visDeadNSA_m497B`); so the R-NS and R-CR disjuncts
    carry "no hidden member" in place of "empty index", their (NB) shape is typed at the index tracked
    to `Y`, and `Env.RLiveRes_m479B` is at the fold's index; (5) R-CR's bad dead node (m405I F4) also
    has `Y`'s BC view NOT forgettable at the index tracked to it (R1: otherwise DEAD-RIGHT-F at `Y`
    itself, `Env.FoldDeadRightAt.of_forgNode_m497B`). -/
def Env.OutDRRes_m497B (D : BC.DeclCtx) (Δ : TyVarCtx) (Γ : BC.LftCtx)
    (Tr : Nat → Lifetime → Prop) (Alpha : Finset Lifetime) (Ω₀ Ω₁ : Env) (i : Nat)
    (Ω₂ : Env) : Prop :=
  ∃ (x : String) (root out : Value) (Q : PathElems) (T : String) (n : Nat)
    (αs : List (Option Lifetime)) (θ₀ : BC.Ty) (τs : List BC.Ty) (vs : List Value)
    (ηs : List Lifetime) (φ : Bool) (k : Nat) (_ : k < vs.length) (P : PathElems) (f' C : Value)
    (β : Option Lifetime) (τ'_p τ'_c : BC.Ty),
    Ω₁.bindings[i]? = some (.named x, root) ∧
    Read root Q (.adt T n false (some (αs, θ₀)) τs vs ηs none φ) ∧
    Write root Q (.adt T n false (some (αs, θ₀)) τs (vs.set k f') ηs none φ) out ∧
    Ω₂ = Ω₁.update i out ∧ Read vs[k] P C ∧
    Write vs[k] P (.deadMutBorrow β τ'_p τ'_p τ'_c τ'_c (some C)) f' ∧
    Env.CrossSafeF_m471B D Δ (Γ.endLifetimes Alpha) Ω₁ i (Q ++ .field k :: P) ∧
    ((¬ (vs[k].StructAlong P ∧ ∀ T_d, D.HasTypeDecl T T_d →
        ∀ (hk' : k < (T_d.fieldTypesExists n αs τs (ηs.map some)).length),
          BC.Ty.StructAt (T_d.fieldTypesExists n αs τs (ηs.map some))[k] (PathElems.toBCS P)
            (.mutBorrow β τ'_p τ'_c)) ∧
        (∀ η, some η ∈ Value.alphaAt (Env.hctx (Γ.endLifetimes Alpha) Ω₁) ∅ root Q →
          η ∉ Ω₁.hidden) ∧
        Env.TrigGVis_m471B D Δ (Env.hctx (Γ.endLifetimes Alpha) Ω₁) root Q ∧
        ∃ (P₁ P₂ : PathElems) (ℓ : LoanId) (α₀ : Lifetime) (α : Option Lifetime)
          (τ_p_0 τ_p : BC.Ty) (w w' : Value) (T_d : BC.TypeDecl) (_ : D.HasTypeDecl T T_d)
          (hk' : k < (T_d.fieldTypesExists n αs τs (ηs.map some)).length),
          P = P₁ ++ .deref :: P₂ ∧ Read vs[k] P₁ (.mutBorrow ℓ α₀ α τ_p_0 τ_p w) ∧
          Read f' P₁ (.mutBorrow ℓ α₀ α τ_p_0 τ_p w') ∧
          (Env.WalkGate D (Γ.endLifetimes Alpha) Tr Ω₁ i root Q α₀ α ∨
            Env.DrMemberSel_m294A (Γ.endLifetimes Alpha) Ω₁ i α₀ α) ∧
          ¬ HasType D Δ (Env.hctx (Γ.endLifetimes Alpha) Ω₁) ∅ w' τ_p ∧
          (¬ vs[k].StructAlong P₁ ∨
            (Env.OutDRNSShape_m465A D Δ (Env.hctx (Γ.endLifetimes Alpha) Ω₁)
              (BC.Ty.alphaS (Env.hctx (Γ.endLifetimes Alpha) Ω₁)
                (Value.alphaAt (Env.hctx (Γ.endLifetimes Alpha) Ω₁) ∅ root Q) vs[k].toBC
                (PathElems.toBCS P₁))
              (T_d.fieldTypesExists n αs τs (ηs.map some))[k] P₁ α τ_p w w' ∧
              Env.RLiveRes_m479B D Δ (Γ.endLifetimes Alpha) Tr Ω₁ i root Q T n αs θ₀ τs vs ηs φ k vs[k] T_d P₁
                α τ_p w w'))) ∨
      (∃ (Q₁ Q₂ : PathElems) (ℓ : LoanId) (η : Lifetime) (u : Value), Q = Q₁ ++ .loan :: Q₂ ∧
        Read root Q₁ (.shrLoan true ℓ (some η) u) ∧ η ∈ Ω₁.hidden) ∨
      (¬ Env.EntryEndableRoot_m409B D Δ Γ Alpha Ω₀ x ∧
        ¬ Env.TrigGVis_m471B D Δ (Env.hctx (Γ.endLifetimes Alpha) Ω₁) root Q ∧
        (∀ η, some η ∈ Value.alphaAt (Env.hctx (Γ.endLifetimes Alpha) Ω₁) ∅ root Q →
          η ∉ Ω₁.hidden) ∧
        ∃ (P₁ P₂ : PathElems) (ℓ : LoanId) (α₀ : Lifetime) (α : Option Lifetime)
          (τ_p_0 τ_p : BC.Ty) (w w' : Value) (T_d : BC.TypeDecl) (_ : D.HasTypeDecl T T_d)
          (hk' : k < (T_d.fieldTypesExists n αs τs (ηs.map some)).length),
          P = P₁ ++ .deref :: P₂ ∧ Read vs[k] P₁ (.mutBorrow ℓ α₀ α τ_p_0 τ_p w) ∧
          Read f' P₁ (.mutBorrow ℓ α₀ α τ_p_0 τ_p w') ∧
          (Env.WalkGate D (Γ.endLifetimes Alpha) Tr Ω₁ i root Q α₀ α ∨
            Env.DrMemberSel_m294A (Γ.endLifetimes Alpha) Ω₁ i α₀ α) ∧
          ¬ HasType D Δ (Env.hctx (Γ.endLifetimes Alpha) Ω₁) ∅ w' τ_p ∧
          (¬ vs[k].StructAlong P₁ ∨
            Env.OutDRNSShape_m465A D Δ (Env.hctx (Γ.endLifetimes Alpha) Ω₁)
              (BC.Ty.alphaS (Env.hctx (Γ.endLifetimes Alpha) Ω₁)
                (Value.alphaAt (Env.hctx (Γ.endLifetimes Alpha) Ω₁) ∅ root Q) vs[k].toBC
                (PathElems.toBCS P₁))
              (T_d.fieldTypesExists n αs τs (ηs.map some))[k] P₁ α τ_p w w' ∨
            (¬ BC.Ty.DeadClauseAt_m491A D Δ.toBC (Env.hctx (Γ.endLifetimes Alpha) Ω₁)
              (T_d.fieldTypesExists n αs τs (ηs.map some))[k] (PathElems.toBCS P₁) ∧
              ¬ BC.Forgettable D Δ.toBC (Env.hctx (Γ.endLifetimes Alpha) Ω₁)
                (BC.Ty.alphaS (Env.hctx (Γ.endLifetimes Alpha) Ω₁)
                  (Value.alphaAt (Env.hctx (Γ.endLifetimes Alpha) Ω₁) ∅ root Q) vs[k].toBC
                  (PathElems.toBCS P₁)) false (.mutBorrow α τ_p w.toBC)))) ∨
      ∃ (P₁ P₂ : PathElems) (ℓ : LoanId) (α₀ : Lifetime) (α : Option Lifetime)
        (τ_p_0 τ_p : BC.Ty) (w w' : Value) (T_d : BC.TypeDecl) (_ : D.HasTypeDecl T T_d)
        (hk' : k < (T_d.fieldTypesExists n αs τs (ηs.map some)).length)
        (b : Option Lifetime) (p c : BC.Ty),
        P = P₁ ++ .deref :: P₂ ∧ Read vs[k] P₁ (.mutBorrow ℓ α₀ α τ_p_0 τ_p w) ∧
        Read f' P₁ (.mutBorrow ℓ α₀ α τ_p_0 τ_p w') ∧
        (Env.WalkGate D (Γ.endLifetimes Alpha) Tr Ω₁ i root Q α₀ α ∨
          Env.DrMemberSel_m294A (Γ.endLifetimes Alpha) Ω₁ i α₀ α) ∧
        ¬ HasType D Δ (Env.hctx (Γ.endLifetimes Alpha) Ω₁) ∅ w' τ_p ∧
        BC.Ty.StructAt (T_d.fieldTypesExists n αs τs (ηs.map some))[k] (PathElems.toBCS P₁)
          (.mutBorrow b p c) ∧
        ¬ BC.LftDead (Env.hctx (Γ.endLifetimes Alpha) Ω₁) b ∧
        BC.LftGe (Env.hctx (Γ.endLifetimes Alpha) Ω₁) α b ∧
        (∃ b', b = some b' ∧ b' ∈ Ω₁.hidden ∧ b' ∉ ηs ∧
          b' ∈ (BC.Ty.adt T (αs.map BC.LftVar.ofOpt) τs).lifetimes ∧
          (b' = α₀ ∨ b' ∈ Env.chain Ω₁ α₀)) ∧
        Env.RLiveRes_m479B D Δ (Γ.endLifetimes Alpha) Tr Ω₁ i root Q T n αs θ₀ τs vs ηs φ k vs[k] T_d P₁ α τ_p
          w w')

end BorrowCheck.LLBCA

end
