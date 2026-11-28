module

public import BorrowCheck.LLBCA.Proofs.Sim.Reorg.EndLifetimes.Cleanup.Wrap
public import BorrowCheck.LLBCA.Proofs.Sim.Reorg.EndLifetimes.Cleanup.ShrWrap
public import BorrowCheck.LLBCA.Proofs.Sim.Reorg.EndLifetimes.Cleanup.WalkGate
public import BorrowCheck.LLBCA.Proofs.Sim.Reorg.FoldLeafStep
public import BorrowCheck.LLBCA.Proofs.Sim.Reorg.EndLifetimes.ExitWrapStep
public import BorrowCheck.LLBCA.Proofs.Sim.Reorg.EndLifetimes.ExitWrapCarry
public import BorrowCheck.LLBCA.Proofs.Sim.Environment.DeepBot
public import BorrowCheck.LLBCA.Proofs.Sim.Call.Frame.TrackedUncrossableCore
public import BorrowCheck.LLBCA.Proofs.Sim.Call.Frame.P3Exposed
public import BorrowCheck.LLBCA.Proofs.Sim.Reorg.EndLifetimes.ExitKit
public import BorrowCheck.LLBCA.Proofs.Sim.Reorg.EndLifetimes.Cleanup.WalkUnburied
public import BorrowCheck.LLBCA.Proofs.Sim.Reorg.EndLifetimes.Cleanup.WalkMeasureArl
public import BorrowCheck.LLBCA.Proofs.Sim.Reorg.EndLifetimes.Cleanup.P3DNext
public import BorrowCheck.LLBCA.Proofs.Sim.Reorg.EndLifetimes.Cleanup.DrCrossGoodHeader
public import BorrowCheck.LLBCA.Proofs.Sim.Environment.TrackedFreeDef312

/-!
# The post-phase walk step with leaves and chains (designs R27.36 §2.2, R27.37 §1)

`Env.PostWalkStep` generalises the old `Env.PostWrapStep` (deleted round 40; the ⊥-wrap at depth
below a folded value) in two directions:

* **leaves** (`Value.WrapLeaf`, R27.37 §1.1): the written node is a ⊥ `⊥(some c) τ_b` (R27.36's
  leaf, whose field type may now reach the ⊥ through type-level loan layers and `ifThenElse`
  nodes, guided by the value, `Value.StructAtD D true`) or a self-typed virtual mutable loan
  `VML(ρ, ρ, N, N.toBC, [])` written at the first type-level `mut_loan ρ` typed by RightForget
  (OWRAP-L, R27.37 §1.3; at a frozen `ρ`, or, fix of `reports/bc3-atk-r2737.md` Y4/Y9, at a hidden
  `ρ` hidden by an enclosing fold);
* **chains** (`Value.RaiseWrap.step`, `reports/bc3-inv-wrapraise.md` §3.1): the leaf may sit in
  inner folded values of the anchor's field, whose headers are raised (Subtype-Adt
  folded→folded with the BC header premise, crates CNM, CNMD, CNMW, CNME). The anchor's own header
  is unchanged.

Round 37 (`reports/bc3-atk-walkcarry.md`, fixes W1, W2 and R-ITE/R-LOAN): the walk paths are
`Value.LoanSpineAlong false` paths (boxes, tuples, mutable borrows, constructed ADT fields, fake
and shared loans, two-phase reserved loans, `ifThenElse` nodes; crates CNMI, CNML); a raised
header names valid lifetimes only (W1, crate `InvWCRaiseValidScratch`); every leaf carries the
re-check of its folded value (W2).

Round 45 (F6″ WP-10, `reports/bc3-design-f6b.md` §9.3): a third leaf, the de-reservation
`RL(true) ↦ RL(false)` at an activation site (`Value.RaiseWrap.leafRes`, kind (R),
`Env.PostWalkStepR`); a chain raise went to exactly the arguments the parent's crossing walk
assigns (F-WKC3′, relaxed by `Value.NamedRightAlong` for R-NF; since round m244B a BETWEEN-raise
keeping every landing walk, `Value.RaiseLocal_m224B`, see `Value.RaiseWrap.step`); the step's crossed borrows are
unburied (`Env.CrossedUnburied`). Round 46: a fourth leaf, the ARL wrap (`leafArl`, kind (A),
`Env.PostWalkStepA`; its walk is `Value.WalkTreeF.wrapARL`). Round 47: the measure's second
component is `Value.rlFreeCount` (the live reservations that are not an ARL's direct content), so
an ARL wrap of a live reservation lowers it (`Cleanup/WalkMeasureArl.lean`).

The crossed mutable borrows selected by the gate (`Env.WalkGate`) carry the crossing fact
(`Value.WalkCrossTracked`). The measure `(openMbCount, rlFreeCount)` decreases lexicographically
(`Value.RaiseWrap.lex_lt`, `Env.walkWrite_lex_lt`). The carry (`Env.PostWalkStep.carry`,
`Cleanup/PostWalkChain.lean`) is proved for every kind of step (⊥ leaf, VML leaf, chain,
de-reservation, ARL wrap; round 42: `outer_revealed_covered` at a VML leaf through
`Env.OuterRevealedCovered.walkF`). Proof-only.
-/

@[expose] public section

namespace BorrowCheck.LLBCA

variable {D : BC.DeclCtx}

/-- Proof-only: **the node a walk step writes at its leaf** (design R27.37 §1.1): a ⊥ of BC type
    `τ_b`, or the virtual mutable loan of lifetime `ρ` typed by `τ_N` (round m16: the field type's
    content at the leaf, as WRAP-V-F; was the self-typed `toBC c`); F6″ (`reports/bc3-design-f6b.md`
    §9.3.1): or the de-reserved loan `RL(false)` (current future erased) replacing a live
    reservation `RL(true)` with the same fields (`res`); or (ARL-WRAP, w3 round 46) an activated
    reserved loan `ARL(α', τ_p', τ_c', β', X, c)` wrapping it (`arl`). -/
inductive Value.WrapLeaf
  | bot (τ_b : BC.Ty)
  | vml (ρ : Lifetime) (τ_N : BC.Ty)
  | res (ℓ : LoanId) (α₀ : Lifetime) (τ_p : BC.Ty) (v_c : Value) (vis : Bool) (β₀ : Lifetime)
      (β : Option Lifetime) (τ_f : BC.Ty) (τs_l : List BC.Ty)
  | arl (α' : Option Lifetime) (τ_p' τ_c' : BC.Ty) (β' : Option Lifetime) (X : BC.Ty)

/-- The written node, over the wrapped node `c` (a `res` leaf replaces `c`, keeping its
    content). -/
def Value.WrapLeaf.node : Value.WrapLeaf → Value → Value
  | .bot τ_b, c => .bot (some c) τ_b
  | .vml ρ τ_N, c => .virtualMutLoan ρ ρ c τ_N []
  | .res ℓ α₀ τ_p v_c vis β₀ β τ_f τs_l, _ => .resLoan false ℓ α₀ none τ_p v_c vis β₀ β τ_f τs_l
  | .arl α' τ_p' τ_c' β' X, c => .activatedResLoan α' τ_p' τ_c' β' X c

/-- The leaves that wrap the node they are written over and block its mutable borrows for the
    measure (a ⊥ or a VML; not a `res` or an `arl` leaf). -/
def Value.WrapLeaf.IsWrap : Value.WrapLeaf → Prop
  | .res .. | .arl .. => False
  | _ => True

/-- The de-reservation leaves. -/
def Value.WrapLeaf.IsRes : Value.WrapLeaf → Prop
  | .res .. => True
  | _ => False

/-- The ARL-wrap leaves. -/
def Value.WrapLeaf.IsArl : Value.WrapLeaf → Prop
  | .arl .. => True
  | _ => False

/-- The leaves whose written node has the wrapped node as its only child (all but `res`). -/
def Value.WrapLeaf.Keeps : Value.WrapLeaf → Prop
  | .res .. => False
  | _ => True

theorem Value.WrapLeaf.openMbCount_node (lf : Value.WrapLeaf) (hw : lf.IsWrap) (c : Value) :
    (lf.node c).openMbCount = 0 := by
  cases lf with
  | bot τ_b => simp [Value.WrapLeaf.node, Value.openMbCount]
  | vml ρ τ_N => simp [Value.WrapLeaf.node, Value.openMbCount]
  | res | arl => exact hw.elim

/-- Proof-only: **a mutable borrow off a `⊥` and off a VML in `c`** (the trigger a walk step
    wraps; it makes the measure decrease). -/
def Value.HasOpenMb (c : Value) : Prop :=
  ∃ (R : PathElems) (ℓ : LoanId) (α₀ : Lifetime) (α : Option Lifetime) (τ_p_0 τ_p : BC.Ty)
    (w : Value), Read c R (.mutBorrow ℓ α₀ α τ_p_0 τ_p w) ∧ PathElem.bot ∉ R ∧ c.NoVmlAlong R

/-- Proof-only (R-NF, F6″ §9.3.3–§9.4): **the path `R` of a value `v` of type `τ` passes a named
    type-level `mut_loan` layer over a node that is not forgettable at `inside = true`** (a layer
    MutableLoan-Right types): the crossing walk reaches the layer `mut_loan ρ σ` at `R₁`
    (`Value.StructAtD D false`) and the node `N` read there has `¬ Forgettable(true, N.toBC)`. -/
def Value.NamedRightAlong (D : BC.DeclCtx) (Δ : TyVarCtx) (Γ : BC.LftCtx) (Α : BC.LftSet)
    (v : Value) (τ : BC.Ty) (R : PathElems) : Prop :=
  ∃ (R₁ R₂ : PathElems) (N : Value) (ρ : Lifetime) (σ : BC.Ty), R = R₁ ++ R₂ ∧
    Value.StructAtD D false v τ R₁ (.mutLoan (some (.free ρ)) σ) ∧ Read v R₁ N ∧
    ¬ BC.Forgettable D Δ.toBC Γ (Value.alphaAt Γ Α v R₁) true N.toBC

/-- Proof-only: **a wrap below a chain of folded values** (`reports/bc3-inv-wrapraise.md` §3.1,
    design R27.37 §1.4). `RaiseWrap Γ Α K K' P c lf`: `K` is a folded value (checked at the set
    `Α`, in `Γ`), `K'` is `K` with `lf.node c` written at `P` and the headers of the folds strictly
    below `K` on the way raised (`step`), `K`'s own header raised to `τs'` (`BC` header subtyping,
    `Compat` argumentwise).
    * `leafBot`: the ⊥-wrap in field `k` at a loan-spine path `P`, the field type
      `fieldTypes n αs τs' γs` reaching a `⊥ A` along `P` guided by the value
      (`Value.StructAtD D true`: type-level loan layers and `ifThenElse` types, value-level loans
      and `ifThenElse` nodes), with the premises of `Env.PostWrapStep` at the wrapped node, and
      `K'` well formed (W2);
    * `leafVml`: Subtype-VirtualMutableLoan-Right at the first type-level `mut_loan ρ` of the field
      type, typed by RightForget (`ρ` live, `N` forgettable at `inside = true`), the VML's stored
      type `toBC N` valid (round 38, the W1 of the leaf; round 40: derived from the validity and
      weak well-formedness of `N`, `toBC_allLive`, so no premise), and `K'` well formed;
    * `leafRes` (F6″ §9.3.1, de-reservation at an activation site): the live reservation `RL(true)`
      at `P` becomes `RL(false)` with its current future erased, an LLBCα subtyping at every loan
      set containing the field's (w1's `Env.FoldResFlipStep` states it at `Ω.loanSet`), and `K'`
      well formed (the re-check with the leaf `RL(false).toBC`);
    * `leafArl` (F6″ ARL-WRAP, w3 round 46; w1's `Env.FoldArlWrapStep` at the anchor): `N` at `P`
      is wrapped as `ARL(α', τ_p', τ_c', β', X, N)`, an LLBCα subtyping (in practice
      Subtype-ActivatedReservedLoan-Right) at every loan set containing the field's, its
      lifetimes and types valid (round m15: `β'` valid, was live — only validity is used), `K'`
      well formed, and `N` holding a live reservation (round 48,
      `reports/bc3-inv-p3darl.md`: an ARL only wraps a live reservation or a holder of one);
    * `step`: the wrap lies in a folded value `K₁` read at a loan-spine path `R` of field `k`,
      raised by an inner `RaiseWrap`; `K'` well formed (the re-check of field `k` and the other
      fields at the raised header); the chain raise is a BETWEEN-raise (round m244B,
      `reports/bc3-wC-m242.md` P1; was F6″ F-WKC3′ §9.3.3, "raised to EXACTLY the arguments the
      crossing walk of the raised field type assigns it"): (i) the crossing-path half only — the
      crossing walk of the raised field type reaches `R` at SOME header (`Value.StructAtD D false`
      along `R` to an `adt` type), or `R` passes a named Right layer over a non-forgettable node
      (`Value.NamedRightAlong`, the relaxation the residue R-NF covers); the sandwich
      `old ≤ new ≤ assigned` is the inner raise's header subtyping and the re-check `K'` well
      formed; (ii) clause 4 of the fold pass's certificate ("keeps buried") at the raised inner
      fold, `Value.RaiseLocal_m224B` read at its NEW children (`Value.RaiseWrap.hdrChain`: leaf
      write first, then the header writes). The former clause 5 of `Env.RaiseCert_m174C` (removed
      from the certificate in round m250A, kept family-relative for P3-X) is deliberately NOT
      asked: it is false for the partial raise of crate KF2P (m242C,
      `kf2p_partial_raise_clause5_fails`). The exact raise had no reader (m242C's kernel-term
      scan) and, at KF2P, un-buried an outer-frame borrow (m240C), which made row
      `p3CallEntry` false at that use.
    In all five the raised arguments `τs'` name valid lifetimes only (W1). -/
inductive Value.RaiseWrap (D : BC.DeclCtx) (Δ : TyVarCtx) (Γ : BC.LftCtx) :
    BC.LftSet → Value → Value → PathElems → Value → Value.WrapLeaf → Prop
  | leafBot {Α : BC.LftSet} {T : String} {n : Nat} {αs : List (Option Lifetime)} {θ : BC.Ty}
      {τs τs' : List BC.Ty} {vs : List Value} {ηs : List Lifetime} {ζ : Option Lifetime}
      {φ : Bool} {k : Nat} (hk : k < vs.length) {P : PathElems} {c f' : Value}
      {τ_b A : BC.Ty} :
      BC.Subtype D Δ.toBC Γ ∅ (.adt T (αs.map BC.LftVar.ofOpt) τs)
        (.adt T (αs.map BC.LftVar.ofOpt) τs') →
      (∀ j (hj : j < τs.length) (hj' : j < τs'.length), BC.Compat D τs[j] τs'[j]) →
      (∀ τ ∈ τs', τ.ValidLifetimes Γ) →
      (Value.adt T n false (some (αs, θ)) τs vs ηs ζ φ).WellFormed D Δ Γ Α →
      vs[k].LoanSpineAlong false P → Read vs[k] P c → Write vs[k] P (.bot (some c) τ_b) f' →
      (∀ T_d, D.HasTypeDecl T T_d →
        ∀ (hk' : k < (T_d.fieldTypesExists n αs τs' (ηs.map some)).length),
          Value.StructAtD D true vs[k] (T_d.fieldTypesExists n αs τs' (ηs.map some))[k] P (.bot A) ∧
          (T_d.fieldTypesExists n αs τs' (ηs.map some))[k].WellFormed D Δ.toBC) →
      BC.Compat D A (.bot τ_b) →
      c.WellFormed D Δ Γ (Value.alphaAt Γ Α vs[k] P) →
      Forgettable D Δ Γ (Value.alphaAt Γ Α vs[k] P) false c →
      CompatType D c τ_b → BC.Ty.WellFormed D Δ.toBC τ_b →
      (Value.adt T n false (some (αs, θ)) τs' (vs.set k f') ηs ζ φ).WellFormed D Δ Γ Α →
      Value.RaiseWrap D Δ Γ Α (.adt T n false (some (αs, θ)) τs vs ηs ζ φ)
        (.adt T n false (some (αs, θ)) τs' (vs.set k f') ηs ζ φ) (.field k :: P) c (.bot τ_b)
  | leafVml {Α : BC.LftSet} {T : String} {n : Nat} {αs : List (Option Lifetime)} {θ : BC.Ty}
      {τs τs' : List BC.Ty} {vs : List Value} {ηs : List Lifetime} {ζ : Option Lifetime}
      {φ : Bool} {k : Nat} (hk : k < vs.length) {P : PathElems} {N f' : Value} {ρ : Lifetime}
      {τ_N : BC.Ty} :
      BC.Subtype D Δ.toBC Γ ∅ (.adt T (αs.map BC.LftVar.ofOpt) τs)
        (.adt T (αs.map BC.LftVar.ofOpt) τs') →
      (∀ j (hj : j < τs.length) (hj' : j < τs'.length), BC.Compat D τs[j] τs'[j]) →
      (∀ τ ∈ τs', τ.ValidLifetimes Γ) →
      (Value.adt T n false (some (αs, θ)) τs vs ηs ζ φ).WellFormed D Δ Γ Α →
      vs[k].LoanSpineAlong false P → Read vs[k] P N →
      Write vs[k] P (.virtualMutLoan ρ ρ N τ_N []) f' →
      (∀ T_d, D.HasTypeDecl T T_d →
        ∀ (hk' : k < (T_d.fieldTypesExists n αs τs' (ηs.map some)).length),
          ∃ τ', Value.StructAtD D true vs[k] (T_d.fieldTypesExists n αs τs' (ηs.map some))[k] P
            (.mutLoan (some (.free ρ)) τ')) →
      BC.LftLive Γ ρ →
      Forgettable D Δ Γ (Value.alphaAt Γ Α vs[k] P) true N →
      BC.Subtype D Δ.toBC (Γ.killOpt (some ρ)) (Value.alphaAt Γ Α vs[k] P) N.toBC τ_N →
      τ_N.ValidLifetimes Γ →
      (Value.adt T n false (some (αs, θ)) τs' (vs.set k f') ηs ζ φ).WellFormed D Δ Γ Α →
      Value.RaiseWrap D Δ Γ Α (.adt T n false (some (αs, θ)) τs vs ηs ζ φ)
        (.adt T n false (some (αs, θ)) τs' (vs.set k f') ηs ζ φ) (.field k :: P) N (.vml ρ τ_N)
  | leafRes {Α : BC.LftSet} {T : String} {n : Nat} {αs : List (Option Lifetime)} {θ : BC.Ty}
      {τs τs' : List BC.Ty} {vs : List Value} {ηs : List Lifetime} {ζ : Option Lifetime}
      {φ : Bool} {k : Nat} (hk : k < vs.length) {P : PathElems} {f' : Value} {ℓ : LoanId}
      {α₀ : Lifetime} {α : Option Lifetime} {τ_p : BC.Ty} {v_c : Value} {vis : Bool}
      {β₀ : Lifetime} {β : Option Lifetime} {τ_f : BC.Ty} {τs_l : List BC.Ty} :
      BC.Subtype D Δ.toBC Γ ∅ (.adt T (αs.map BC.LftVar.ofOpt) τs)
        (.adt T (αs.map BC.LftVar.ofOpt) τs') →
      (∀ j (hj : j < τs.length) (hj' : j < τs'.length), BC.Compat D τs[j] τs'[j]) →
      (∀ τ ∈ τs', τ.ValidLifetimes Γ) →
      (Value.adt T n false (some (αs, θ)) τs vs ηs ζ φ).WellFormed D Δ Γ Α →
      vs[k].LoanSpineAlong false P →
      Read vs[k] P (.resLoan true ℓ α₀ α τ_p v_c vis β₀ β τ_f τs_l) →
      Write vs[k] P (.resLoan false ℓ α₀ none τ_p v_c vis β₀ β τ_f τs_l) f' →
      (∀ Λ, vs[k].loanSet ⊆ Λ → Subtype D Δ Γ (Value.alphaAt Γ Α vs[k] P) Λ
        (.resLoan true ℓ α₀ α τ_p v_c vis β₀ β τ_f τs_l)
        (.resLoan false ℓ α₀ none τ_p v_c vis β₀ β τ_f τs_l)) →
      (Value.adt T n false (some (αs, θ)) τs' (vs.set k f') ηs ζ φ).WellFormed D Δ Γ Α →
      Value.RaiseWrap D Δ Γ Α (.adt T n false (some (αs, θ)) τs vs ηs ζ φ)
        (.adt T n false (some (αs, θ)) τs' (vs.set k f') ηs ζ φ) (.field k :: P)
        (.resLoan true ℓ α₀ α τ_p v_c vis β₀ β τ_f τs_l) (.res ℓ α₀ τ_p v_c vis β₀ β τ_f τs_l)
  | leafArl {Α : BC.LftSet} {T : String} {n : Nat} {αs : List (Option Lifetime)} {θ : BC.Ty}
      {τs τs' : List BC.Ty} {vs : List Value} {ηs : List Lifetime} {ζ : Option Lifetime}
      {φ : Bool} {k : Nat} (hk : k < vs.length) {P : PathElems} {N f' : Value}
      {α' β' : Option Lifetime} {τ_p' τ_c' X : BC.Ty} :
      BC.Subtype D Δ.toBC Γ ∅ (.adt T (αs.map BC.LftVar.ofOpt) τs)
        (.adt T (αs.map BC.LftVar.ofOpt) τs') →
      (∀ j (hj : j < τs.length) (hj' : j < τs'.length), BC.Compat D τs[j] τs'[j]) →
      (∀ τ ∈ τs', τ.ValidLifetimes Γ) →
      (Value.adt T n false (some (αs, θ)) τs vs ηs ζ φ).WellFormed D Δ Γ Α →
      vs[k].LoanSpineAlong false P → Read vs[k] P N →
      Write vs[k] P (.activatedResLoan α' τ_p' τ_c' β' X N) f' →
      (∀ Λ, vs[k].loanSet ⊆ Λ → Subtype D Δ Γ (Value.alphaAt Γ Α vs[k] P) Λ N
        (.activatedResLoan α' τ_p' τ_c' β' X N)) →
      (BC.LftValid Γ α' ∧ BC.LftValid Γ β' ∧ τ_p'.ValidLifetimes Γ ∧
        τ_c'.ValidLifetimes Γ ∧ X.ValidLifetimes Γ) →
      (Value.adt T n false (some (αs, θ)) τs' (vs.set k f') ηs ζ φ).WellFormed D Δ Γ Α →
      N.HoldsLiveResW →
      Value.RaiseWrap D Δ Γ Α (.adt T n false (some (αs, θ)) τs vs ηs ζ φ)
        (.adt T n false (some (αs, θ)) τs' (vs.set k f') ηs ζ φ) (.field k :: P) N
        (.arl α' τ_p' τ_c' β' X)
  | step {Α : BC.LftSet} {T : String} {n : Nat} {αs : List (Option Lifetime)} {θ : BC.Ty}
      {τs τs' : List BC.Ty} {vs : List Value} {ηs : List Lifetime} {ζ : Option Lifetime}
      {φ : Bool} {k : Nat} (hk : k < vs.length) {R P : PathElems} {K₁ K₁' f' c : Value}
      {lf : Value.WrapLeaf} :
      BC.Subtype D Δ.toBC Γ ∅ (.adt T (αs.map BC.LftVar.ofOpt) τs)
        (.adt T (αs.map BC.LftVar.ofOpt) τs') →
      (∀ j (hj : j < τs.length) (hj' : j < τs'.length), BC.Compat D τs[j] τs'[j]) →
      (∀ τ ∈ τs', τ.ValidLifetimes Γ) →
      (Value.adt T n false (some (αs, θ)) τs vs ηs ζ φ).WellFormed D Δ Γ Α →
      vs[k].LoanSpineAlong false R → Read vs[k] R K₁ →
      Value.RaiseWrap D Δ Γ (Value.alphaAt Γ Α vs[k] R) K₁ K₁' P c lf →
      Write vs[k] R K₁' f' →
      (Value.adt T n false (some (αs, θ)) τs' (vs.set k f') ηs ζ φ).WellFormed D Δ Γ Α →
      (∀ T_d, D.HasTypeDecl T T_d →
          ∀ (hk' : k < (T_d.fieldTypesExists n αs τs' (ηs.map some)).length),
            (∃ (T₁ : String) (αsA : List (Option Lifetime)) (τsA : List BC.Ty),
              Value.StructAtD D false vs[k] (T_d.fieldTypesExists n αs τs' (ηs.map some))[k] R
                (.adt T₁ (αsA.map BC.LftVar.ofOpt) τsA)) ∨
              Value.NamedRightAlong D Δ Γ Α vs[k] (T_d.fieldTypesExists n αs τs' (ηs.map some))[k] R) →
      (∀ (T₁ : String) (n₁ : Nat) (αs₁ : List (Option Lifetime)) (θ₁ : BC.Ty)
        (τs₁ τs₁' : List BC.Ty) (vs₁ vs₁' : List Value) (ηs₁ : List Lifetime)
        (ζ₁ : Option Lifetime) (φ₁ : Bool),
        K₁ = .adt T₁ n₁ false (some (αs₁, θ₁)) τs₁ vs₁ ηs₁ ζ₁ φ₁ →
        K₁' = .adt T₁ n₁ false (some (αs₁, θ₁)) τs₁' vs₁' ηs₁ ζ₁ φ₁ →
        Value.RaiseLocal_m224B D T₁ n₁ αs₁ αs₁ τs₁ τs₁' vs₁' ηs₁) →
      Value.RaiseWrap D Δ Γ Α (.adt T n false (some (αs, θ)) τs vs ηs ζ φ)
        (.adt T n false (some (αs, θ)) τs' (vs.set k f') ηs ζ φ) (.field k :: (R ++ P)) c lf

/-- A loan-spine path passes no `⊥` and no virtual mutable loan. -/
theorem Value.LoanSpineAlong.botVml {act : Bool} {v : Value} {P : PathElems}
    (h : v.LoanSpineAlong act P) : PathElem.bot ∉ P ∧ v.NoVmlAlong P :=
  ⟨(Value.FoldedSpineAlong.var_bot_not_mem (Value.LoanSpineAlong.foldedSpine P h)).2,
    (Value.LoanSpineAlong.foldedSpine P h).noVml⟩

/-- An open mutable borrow of the written node is at least one open mutable borrow. -/
theorem Value.HasOpenMb.pos {c : Value} (h : c.HasOpenMb) : 0 < c.openMbCount := by
  obtain ⟨R, ℓ, α₀, α, τ_p_0, τ_p, w, hR, hbR, hnvR⟩ := h
  have h2 := hR.openMbCount_le hbR hnvR
  simp only [Value.openMbCount] at h2
  omega

/-- A write into field `k` of a folded value decreasing the field's measure decreases its. -/
theorem Value.openMbCount_adt_set_lt {T : String} {n : Nat} {h : Option AdtHeader}
    {τs τs' : List BC.Ty} {vs : List Value} {ηs : List Lifetime} {ζ : Option Lifetime}
    {φ : Bool} {k : Nat} (hk : k < vs.length) {f' : Value}
    (hlt : f'.openMbCount < vs[k].openMbCount) :
    (Value.adt T n false h τs' (vs.set k f') ηs ζ φ).openMbCount <
      (Value.adt T n false h τs vs ηs ζ φ).openMbCount := by
  have hs := Values.openMbCount_set (x := f') (List.getElem?_eq_getElem hk)
  simp only [Value.openMbCount]
  omega

/-- **A wrap below a chain decreases the measure**: the wrapped node holds an open mutable borrow,
    the written node none, and the raise creates none. -/
theorem Value.RaiseWrap.openMbCount_lt {Δ : TyVarCtx} {Γ : BC.LftCtx} {Α : BC.LftSet}
    {K K' c : Value} {P : PathElems} {lf : Value.WrapLeaf}
    (h : Value.RaiseWrap D Δ Γ Α K K' P c lf) (hm : c.HasOpenMb) (hw : lf.IsWrap) :
    K'.openMbCount < K.openMbCount := by
  induction h with
  | leafBot hk _ _ _ _ hP hrc hwP =>
      refine Value.openMbCount_adt_set_lt hk ?_
      obtain ⟨hb, hnv⟩ := hP.botVml
      have h1 := hwP.openMbCount_add hrc hb hnv
      have h2 := hm.pos
      simp only [Value.openMbCount] at h1
      omega
  | leafVml hk _ _ _ _ hP hrc hwP =>
      refine Value.openMbCount_adt_set_lt hk ?_
      obtain ⟨hb, hnv⟩ := hP.botVml
      have h1 := hwP.openMbCount_add hrc hb hnv
      have h2 := hm.pos
      simp only [Value.openMbCount] at h1
      omega
  | leafRes | leafArl => exact hw.elim
  | step hk _ _ _ _ hR hrK _ hwR _ _ _ ih =>
      refine Value.openMbCount_adt_set_lt hk ?_
      obtain ⟨hb, hnv⟩ := hR.botVml
      have h1 := hwR.openMbCount_add hrK hb hnv
      have h2 := ih hm hw
      omega

/-! ### The walk step -/

/-- Proof-only: **the leaf condition of a walk step** at the anchor `⟨i, Q⟩` (path `P` from the
    anchor `K`): for a ⊥ leaf, the hard initial lifetimes of the wrapped node frozen or hidden when
    no forgettability source lies on the way (`Env.PostWrapStep`'s P37 condition); for a VML leaf
    (design R27.37 §1.4, fix of `reports/bc3-atk-r2737.md` Y4/Y9), `ρ` frozen, or hidden by a fold
    enclosing the leaf. Round 44 (`reports/bc3-inv-p3drest.md` route R1): the enclosing fold hides
    `ρ` itself (`Env.InsideFoldedHiding`, not only a lifetime of its anchor chain). A
    de-reservation leaf (F6″) has no leaf condition: it only drops the hard initial lifetime `α₀`
    of the node it replaces. Round m24 (w3): a ⊥ leaf has none either. After the wrap the node
    lies below an LLBCα `⊥`, a forgettability source, so `outer_revealed_covered` (P37, the
    clause's only reader) no longer reads it; no carry used the clause
    (`Env.PostWalkStepW.kinds`). The wrapped node's hard lifetimes still enter through the
    endpoint instance of `Env.WalkSpineOk` (`P = P' ++ []`), as for every leaf. Round m139A
    (`reports/bc3-wD-m138.md` Q1, `reports/m138D-part-A.md` A1/A4): the VML clause is **guarded
    to outer frames** (`Ω.curFrame.bindings.length ≤ i`) and reads `ρ ∈ Ω.hidden` without the
    `Env.InsideFoldedHiding` witness: its only proved reader, `outer_revealed_covered` (P37,
    `Env.PostWalkStepV.horcV`, the chain's walk tree), is read only when the step changes the
    outer frames (`Env.curLen_le_of_outFrames_ne`) and discards the witness. The old clause was
    FALSE at a current-frame anchor with a live local `ρ` (`Tests/M138DACrateScratch.lean`). -/
def Env.WalkLeafOk (Γ : BC.LftCtx) (Ω : Env) (i : Nat) : Value.WrapLeaf → Prop
  | .bot _ => True
  | .vml ρ _ => Ω.curFrame.bindings.length ≤ i → ρ ∈ Γ.frozen ∨ ρ ∈ Ω.hidden
  | .res .. | .arl .. => True

/-- Proof-only (round m289A, the correction of `reports/bc3-wC-m286.md` cp. 3 to m285I's clause
    `Env.WalkVmlOuterEncl_m285I`): **the enclosing-fold witness of a hidden VML leaf at an outer
    anchor, on the step's own leaf path** `L` (`Q ++ P` in `Env.PostWalkStepW`): at a binding
    outside the current frame, a VML leaf whose `ρ` is hidden lies inside a fold of the binding's
    root hiding `ρ` or a lifetime of its anchor chain (`Value.InsideFoldedHidingChainAlong`, the
    disjunct `Value.LandedAt` reads). The value-level CHAIN form on the leaf path covers chain
    steps (m285I's clause, stated outside the step on a single VML write, was vacuous at a step
    raising an inner header, m286C cp. 2). The witness dropped from `Env.WalkLeafOk` in round
    m139A. -/
def Env.WalkLeafEncl_m286C (Ω : Env) (i : Nat) (root : Value) (L : PathElems)
    (lf : Value.WrapLeaf) : Prop :=
  Ω.curFrame.bindings.length ≤ i → ∀ ρ τ_N, lf = .vml ρ τ_N → ρ ∈ Ω.hidden →
    root.InsideFoldedHidingChainAlong Ω L ρ

/-- A leaf other than a VML owes no enclosing-fold witness. -/
theorem Env.WalkLeafEncl_m286C.of_not_vml {Ω : Env} {i : Nat} {root : Value} {L : PathElems}
    {lf : Value.WrapLeaf} (h : ∀ ρ τ_N, lf ≠ .vml ρ τ_N) : Env.WalkLeafEncl_m286C Ω i root L lf :=
  fun _ ρ τ_N he => absurd he (h ρ τ_N)

/-- Proof-only (round m298B, `reports/bc3-wB-m298.md`; item (2) of `reports/bc3-wB-m295.md`):
    **the leaf path of a walk step is unburied at an outer anchor**: at a binding outside the
    current frame, every strict prefix of the leaf path `L` (the positions the step crosses) — and,
    when `E` holds, `L` itself (the replaced node of a non-`⊥` leaf) — is neither deep below a `⊥`
    (`Value.BelowBotD`) nor in activated content (`Value.InArlArbContent`). The dispatch proves it
    for the whole realized site path (`hnb` and `Env.WalkTrigSubj_m140D.notArb_m208A`,
    `Env.WalkPathUnburied_m298B.of_siteOnTrigger`, `Cleanup/PostWalkKit.lean`). The endpoint of a
    `⊥` leaf is NOT asked: the anchor's field type reaches the `⊥` exactly there, so that path is
    `Value.BelowBotD` (with `S₂ = []`). Read by the covers carry (`Cleanup/WalkReveal298.lean`):
    a crossed live reservation of a tracked lifetime would be landed (RES-L), i.e. off every
    folded spine, deep below `⊥` or in activated content. -/
def Env.WalkPathUnburied_m298B (D : BC.DeclCtx) (Ω : Env) (i : Nat) (root : Value)
    (L : PathElems) (E : Prop) : Prop :=
  Ω.curFrame.bindings.length ≤ i → ∀ L₁ S, L = L₁ ++ S → (S ≠ [] ∨ E) →
    ¬ root.BelowBotD D L₁ ∧ ¬ root.InArlArbContent L₁

/-- The clause with the endpoint gives it with any endpoint condition. -/
theorem Env.WalkPathUnburied_m298B.of_true_m298B {Ω : Env} {i : Nat} {root : Value}
    {L : PathElems} {E : Prop} (h : Env.WalkPathUnburied_m298B D Ω i root L True) :
    Env.WalkPathUnburied_m298B D Ω i root L E :=
  fun hi L₁ S hL _ => h hi L₁ S hL (.inr trivial)

/-- Proof-only (round m312A, `reports/bc3-wA-m312.md`; F1 of `reports/bc3-wC-m308.md` cp. 4–5):
    **a walk step names, at an exposed position, only what was named at an exposed position
    before it**, at an outer anchor (binding `i` outside the current frame), for the step's own
    leaf path `L` (`Q ++ P` in `Env.PostWalkStepW`), leaf `lf` and wrapped node `c`:
    (VML) a VML leaf's `ρ` is hidden, or named (`Value.SpineNames_m312A`) by the node of `root` at a
    strict prefix of `L` (m308C's `Env.WalkVmlNamed_m308C` on the step's own decomposition; at a
    direct leaf, the anchor's own header, m308C's `named_of_route`); (chain) when the step is not
    the plain leaf write (a chain: inner headers raised), every node of the new value `out` at an
    exposed position (`Value.ExposedMB`) that names a lifetime is matched by a node of `root` at an
    exposed position naming it (the chain-raise clause: a raised inner header introduces no
    lifetime at an exposed position, m308C cp. 4 item 2, `raise_new_lft`; vacuous at a direct leaf).
    Read by the carry of `Env.TrackedFree_m312A` along the walk and by the covers carry
    (`Cleanup/WalkFree312.lean`). Only the open row `Env.ProgressOpen.candidateT_m206C` (the one
    producer of chain steps) owes it without proof. -/
def Env.WalkNamed_m312A (D : BC.DeclCtx) (Ω : Env) (i : Nat) (root out : Value) (L : PathElems)
    (lf : Value.WrapLeaf) (c : Value) : Prop :=
  Ω.curFrame.bindings.length ≤ i →
    (∀ ρ τ_N, lf = .vml ρ τ_N → ρ ∈ Ω.hidden ∨
      ∃ (L₁ S : PathElems) (v : Value), L = L₁ ++ S ∧ S ≠ [] ∧ Read root L₁ v ∧
        v.SpineNames_m312A ρ) ∧
    (¬ Write root L (lf.node c) out → ∀ (S : PathElems) (v' : Value) (a : Lifetime),
      Read out S v' → v'.SpineNames_m312A a → out.ExposedMB D S →
      ∃ (S₀ : PathElems) (v : Value), Read root S₀ v ∧ v.SpineNames_m312A a ∧
        root.ExposedMB D S₀)

/-- Proof-only: **the leaf condition a chain carries** (rounds 42, 44): a VML leaf's `ρ` is frozen
    or hidden, at an anchor (binding `π.pos`) of an outer frame (the VML part of
    `Env.WalkLeafOk`; round m139A: guarded to outer frames, no `Env.InsideFoldedHiding`
    witness). -/
def Env.WalkLeafVmlAt (Γ : BC.LftCtx) (Ω : Env) (π : Path) (lf : Value.WrapLeaf) : Prop :=
  Ω.curFrame.bindings.length ≤ π.pos → ∀ ρ τ_N, lf = .vml ρ τ_N → ρ ∈ Γ.frozen ∨ ρ ∈ Ω.hidden

/-- Proof-only: **the crossed nodes of a walk step have their hard initial lifetimes frozen or
    hidden** (P37 (b) along the whole written path `P` of the anchor `K`, the wrapped node
    included): a node read at a prefix of `P` crossing no forgettability source. Round 38: the
    walk paths are loan spines, whose crossed two-phase reserved loans have hard initial
    lifetimes (`Value.walkTree_writeAt_spine`); every other crossed node has none. Round 40
    (`reports/bc3-atk-walkspine.md` §3): required at an anchor of an outer frame only (binding
    `i` past the current frame) — a current-frame carry leaves the outer frames, hence
    `outer_revealed_covered`, alone. -/
def Env.WalkSpineOk (Γ : BC.LftCtx) (Ω : Env) (i : Nat) (K : Value) (P : PathElems) : Prop :=
  Ω.curFrame.bindings.length ≤ i → ∀ P' S y, P = P' ++ S → Read K P' y → K.ForgetFreeAlong P' →
    ∀ a ∈ y.hardInitLfts, a ∈ Γ.frozen ∨ a ∈ Ω.hidden

/-- Proof-only (round m30, w3): **`Env.WalkSpineOk` at the strict prefixes of the path** (the
    crossed spine nodes; the endpoint node excluded). -/
def Env.WalkSpineOkS_m30w3 (Γ : BC.LftCtx) (Ω : Env) (i : Nat) (K : Value) (P : PathElems) :
    Prop :=
  Ω.curFrame.bindings.length ≤ i → ∀ P' S y, P = P' ++ S → S ≠ [] → Read K P' y →
    K.ForgetFreeAlong P' → ∀ a ∈ y.hardInitLfts, a ∈ Γ.frozen ∨ a ∈ Ω.hidden

/-- Proof-only (round m30, w3): **`Env.WalkSpineOk` at the endpoint of the path** (the node the
    leaf rewrites; owed by the VML, de-reservation and ARL leaves, not by a ⊥ leaf, whose node
    ends below an LLBCα `⊥`). -/
def Env.WalkSpineEnd_m30w3 (Γ : BC.LftCtx) (Ω : Env) (i : Nat) (K : Value) (P : PathElems) :
    Prop :=
  Ω.curFrame.bindings.length ≤ i → ∀ y, Read K P y → K.ForgetFreeAlong P →
    ∀ a ∈ y.hardInitLfts, a ∈ Γ.frozen ∨ a ∈ Ω.hidden

/-- Proof-only (round m30, w3): **the spine condition of a walk step with leaf `lf`**: the strict
    part always, the endpoint part unless the leaf is a `⊥`. -/
def Env.WalkSpineOkL_m30w3 (Γ : BC.LftCtx) (Ω : Env) (i : Nat) (K : Value) (P : PathElems)
    (lf : Value.WrapLeaf) : Prop :=
  Env.WalkSpineOkS_m30w3 Γ Ω i K P ∧
    ((∀ τ, lf ≠ .bot τ) → Env.WalkSpineEnd_m30w3 Γ Ω i K P)

/-- The full spine condition gives the leaf-dependent one. -/
theorem Env.WalkSpineOk.toL_m30w3 {Γ : BC.LftCtx} {Ω : Env} {i : Nat} {K : Value}
    {P : PathElems} (h : Env.WalkSpineOk Γ Ω i K P) (lf : Value.WrapLeaf) :
    Env.WalkSpineOkL_m30w3 Γ Ω i K P lf :=
  ⟨fun hge P' S y hP _ => h hge P' S y hP, fun _ hge y hy hff => h hge P [] y (by simp) hy hff⟩

/-- `Env.WalkSpineOk` is its strict part and its endpoint part. -/
theorem Env.WalkSpineOk.split_m30w3 {Γ : BC.LftCtx} {Ω : Env} {i : Nat} {K : Value}
    {P : PathElems} (h : Env.WalkSpineOk Γ Ω i K P) :
    Env.WalkSpineOkS_m30w3 Γ Ω i K P ∧ Env.WalkSpineEnd_m30w3 Γ Ω i K P :=
  ⟨fun hge P' S y hP _ => h hge P' S y hP, fun hge y hy hff => h hge P [] y (by simp) hy hff⟩

/-- `Env.WalkSpineOk` from its two parts. -/
theorem Env.WalkSpineOk.of_split_m30w3 {Γ : BC.LftCtx} {Ω : Env} {i : Nat} {K : Value}
    {P : PathElems} (hS : Env.WalkSpineOkS_m30w3 Γ Ω i K P)
    (hE : Env.WalkSpineEnd_m30w3 Γ Ω i K P) : Env.WalkSpineOk Γ Ω i K P := by
  intro hge P' S y hP hy hff
  by_cases hS0 : S = []
  · subst hS0
    have hP' : P' = P := by simpa using hP.symm
    rw [hP'] at hy hff
    exact hE hge y hy hff
  · exact hS hge P' S y hP hS0 hy hff

/-- Proof-only (R-NF, `reports/bc3-atk-cnmk.md`): **the anchor at `Q` is topmost**: no
    `Value.TypeAnchor` strictly above it has a landing walk (`Value.StructAtD D true` to a ⊥)
    passing it. -/
def Env.WalkAnchorTop (D : BC.DeclCtx) (root : Value) (Q : PathElems) : Prop :=
  ∀ (Q₀ : PathElems) (v : Value) (τ : BC.Ty) (S₁ : PathElems) (A : BC.Ty),
    root.TypeAnchor D Q₀ v τ → Q₀ <+: Q → Q₀ ≠ Q → Value.StructAtD D true v τ S₁ (.bot A) →
    ¬ Q <+: Q₀ ++ S₁

/-- Proof-only: **one step of the post-phase walk** (designs R27.36 §2.2, R27.37 §1.4;
    replaces `Env.PostWrapStep`, the case of a ⊥ leaf in a field of the anchor at a box/borrow
    path). At a named binding `i` of any
    frame, the folded value `K` at a folded spine `Q` is rewritten by a wrap below a chain of
    folded values (`Value.RaiseWrap`) keeping `K`'s own header; the crossed mutable borrows
    selected by `Env.WalkGate` carry the crossing fact (`Value.WalkCrossTracked`); the leaf
    condition holds (`Env.WalkLeafOk`), and so does P37 (b) along the path (`Env.WalkSpineOk`);
    F6″ (F-CK2 of `reports/bc3-atk-cnmk.md`): the crossed mutable borrows are unburied at an
    outer-frame anchor (`Env.CrossedUnburied`, for the TU half of R-WALKKILL). Round m289A
    (`reports/bc3-wC-m286.md` cp. 3, attacker-approved; EL-2 of `reports/bc3-wI-m285.md`): one
    more conjunct after the leaf condition, `Env.WalkLeafEncl_m286C` on the leaf path `Q ++ P`
    (a hidden VML leaf at an outer anchor lies inside a fold hiding its chain), read by the
    landing carry `Env.LoansLandedOuter.postWalkStepW_m289A`. Round m298B (`reports/bc3-wB-m298.md`):
    one more conjunct after `Env.CrossedUnburied`, `Env.WalkPathUnburied_m298B` on the leaf path
    `Q ++ P` (its strict prefixes, and the endpoint unless the leaf is a `⊥`, unburied at an
    outer anchor), read by the covers carry `Env.PostWalkStepW.revealCarry_m298B`; a restatement of
    what the dispatch proves for the realized site (`hnb`, `notArb_m208A`). Round m312A
    (`reports/bc3-wA-m312.md`): one more conjunct after it, `Env.WalkNamed_m312A` on the leaf path
    (a VML leaf's `ρ` and a raised header's lifetimes named before the step), read by the carry of
    `Env.TrackedFree_m312A` and the covers carry. -/
def Env.PostWalkStepW (D : BC.DeclCtx) (Δ : TyVarCtx) (Γ : BC.LftCtx)
    (Tr : Nat → Lifetime → Prop) (Ω Ω' : Env) : Prop :=
  ∃ (i : Nat) (x : String) (root out : Value) (Q : PathElems) (T : String) (n : Nat)
    (αs : List (Option Lifetime)) (θ₀ : BC.Ty) (τs : List BC.Ty) (vs vs' : List Value)
    (ηs : List Lifetime) (ζ : Option Lifetime) (φ : Bool) (P : PathElems) (c : Value)
    (lf : Value.WrapLeaf),
    Ω.bindings[i]? = some (.named x, root) ∧ root.FoldedSpineAlong Q ∧
    Read root Q (.adt T n false (some (αs, θ₀)) τs vs ηs ζ φ) ∧
    Value.RaiseWrap D Δ (Env.hctx Γ Ω) (Value.alphaAt (Env.hctx Γ Ω) ∅ root Q)
      (.adt T n false (some (αs, θ₀)) τs vs ηs ζ φ) (.adt T n false (some (αs, θ₀)) τs vs' ηs ζ φ)
      P c lf ∧
    Value.WalkCrossTracked D Δ (Env.hctx Γ Ω) (Env.WalkGate D Γ Tr Ω i root Q)
      (.adt T n false (some (αs, θ₀)) τs vs ηs ζ φ) (.adt T n false (some (αs, θ₀)) τs vs' ηs ζ φ)
      P ∧
    Env.WalkLeafOk Γ Ω i lf ∧ Env.WalkLeafEncl_m286C Ω i root (Q ++ P) lf ∧
    Env.WalkSpineOkL_m30w3 Γ Ω i (.adt T n false (some (αs, θ₀)) τs vs ηs ζ φ) P lf ∧
    Env.CrossedUnburied D Ω i root (Q ++ P) ∧
    Env.WalkPathUnburied_m298B D Ω i root (Q ++ P) (∀ τ, lf ≠ .bot τ) ∧
    Env.WalkNamed_m312A D Ω i root out (Q ++ P) lf c ∧
    Write root Q (.adt T n false (some (αs, θ₀)) τs vs' ηs ζ φ) out ∧ Ω' = Ω.update i out

/-- Proof-only: **a DEAD-RIGHT-F step of the walk** (round m15, w3): w1's `Env.FoldDeadRightAt`
    (`Reorg/FoldDeadRight.lean`) at a binding `i` of any frame: inside a field of a fold anchor
    with no fold anchor (`ζ = none`), the mutable borrow `C` crossed along a structural path and
    related to the field type only by Subtype-MutableBorrow-Dead-Right becomes the dead borrow
    `DMB(β, τ'_p, τ'_p, τ'_c, τ'_c, some C)`. The walk takes it where realizing a pending site
    below the crossing would owe a re-check through the crossing (FALSE in general, #16 of
    `reports/bc3-inv-deadright.md`). -/
def Env.PostWalkStepDR (D : BC.DeclCtx) (Δ : TyVarCtx) (Γ : BC.LftCtx) (Ω Ω' : Env) : Prop :=
  ∃ i, Env.FoldDeadRightAt D Δ Γ i Ω Ω'

/-- Proof-only (round m294A): **the members of the End kit's kill-step half at an outer anchor**
    (binding `i` outside the current frame): a borrow whose initial lifetime or view is a member
    lifetime (`Env.memLfts_m210C`: live or protected, neither frozen nor frozen-reached). The
    subjects of F-OUT2 and P2-K-H are selected by their initial lifetime, those of P2-K-W by their
    (live, not frozen, not hidden) view. Round m302A (RET-KS V2, R3 of `reports/bc3-wA-m297.md`
    cp. 6): also a borrow whose initial lifetime is hidden and frozen-reached
    (`α₀ ∈ Ω.hidden ∧ α₀ ∈ Env.frz Γ Ω`) — the reach-tracked subjects of a callee body
    (`Env.RFormsG_m297A`, `α₀ ∈ reach(F)` with `F` frozen in the callee), whose kill-step forms
    the walk must carry for the caller (`Env.RFormsG_m297A.postWalkFrz_m302A`). -/
def Env.DrMemberSel_m294A (Γ : BC.LftCtx) (Ω : Env) (i : Nat) (α₀ : Lifetime)
    (α : Option Lifetime) : Prop :=
  Ω.curFrame.bindings.length ≤ i ∧
    ((α₀ ∈ Env.memLfts_m210C Γ Ω ∨ ∃ a, α = some a ∧ a ∈ Env.memLfts_m210C Γ Ω) ∨
      (α₀ ∈ Ω.hidden ∧ α₀ ∈ Env.frz Γ Ω))

/-- Proof-only (round m20, w3, option (A) of `reports/bc3-inv-drcross-m18.md` §3): **a DEAD-RIGHT-F
    step of the walk in the binding `i` is gated**: for its write (any decomposition `Ω' =
    Ω.update i out` through the fold at `Q` and the field path `P`), every mutable borrow crossed
    by `P` and selected by the walk gate is in the good case (`Value.DrCrossGood_m19w3`: good
    header, structural path, no Dead-Right crossing at or above it, dead index) in every context
    `G ≥ Θ` where its old content is typed at its promise. Then the crossing fact is
    `Value.DrCrossGood_m19w3.hasType`. Round m294A (END-KS, the DRG step at an unburied anchor of
    `reports/bc3-wI-m281.md` cp. 6 / `reports/bc3-wC-m202.md` cp. 3): the selection is widened
    from `Env.WalkGate` to `Env.WalkGate ∨ Env.DrMemberSel_m294A` — the crossed borrows at an
    outer anchor whose initial lifetime or view is a member lifetime (`Env.memLfts_m210C`), i.e.
    the subjects of the End kit's kill-step half (F-OUT2, P2-K-W, P2-K-H), whose kill-step
    the walk must carry (`Env.SimKitKS.postWalk_m294A`). At a buried anchor `Env.WalkGate`
    already selects every crossed borrow, so the widening adds the members crossed at an
    UNBURIED anchor; m202C argues [A] that a producer-taken DEAD-RIGHT-F crosses none there. The
    producers decide the gate by `by_cases`, so a step failing the wider gate goes to the row
    `Env.ProgressOpen.deadRightUngated` (statement text unchanged, premise weaker; verdict
    there). Round m302A (RET-KS V2): `Env.DrMemberSel_m294A` also selects the borrows at an outer
    anchor with a hidden, frozen-reached initial lifetime (the reach-tracked subjects of a callee
    body); same mechanism and cost as round m294A. -/
def Env.DrStepGated_m20w3 (D : BC.DeclCtx) (Δ : TyVarCtx) (Γ : BC.LftCtx)
    (Tr : Nat → Lifetime → Prop) (Ω : Env) (i : Nat) (Ω' : Env) : Prop :=
  ∀ (x : String) (root out : Value) (Q : PathElems) (T : String) (n : Nat)
    (αs : List (Option Lifetime)) (θ₀ : BC.Ty) (τs : List BC.Ty) (vs : List Value)
    (ηs : List Lifetime) (φ : Bool) (k : Nat) (hk : k < vs.length) (P : PathElems)
    (f' C nd : Value),
    Ω.bindings[i]? = some (.named x, root) →
    Read root Q (.adt T n false (some (αs, θ₀)) τs vs ηs none φ) →
    Write root Q (.adt T n false (some (αs, θ₀)) τs (vs.set k f') ηs none φ) out →
    Ω' = Ω.update i out → Read vs[k] P C → Write vs[k] P nd f' →
    ∀ (P₁ P₂ : PathElems) (ℓ : LoanId) (α₀ : Lifetime) (α : Option Lifetime)
      (τ_p_0 τ_p : BC.Ty) (w w' : Value), P = P₁ ++ .deref :: P₂ →
      Read vs[k] P₁ (.mutBorrow ℓ α₀ α τ_p_0 τ_p w) →
      Read f' P₁ (.mutBorrow ℓ α₀ α τ_p_0 τ_p w') →
      (Env.WalkGate D Γ Tr Ω i root Q α₀ α ∨ Env.DrMemberSel_m294A Γ Ω i α₀ α) →
      ∀ G : BC.LftCtx, BC.Ctx.Le (Env.hctx Γ Ω) G → HasType D Δ G ∅ w τ_p →
      ∀ T_d, D.HasTypeDecl T T_d →
        ∀ (hk' : k < (T_d.fieldTypesExists n αs τs (ηs.map some)).length),
          Value.DrCrossGood_m19w3 D Δ (Env.hctx Γ Ω) G
            (Value.alphaAt (Env.hctx Γ Ω) ∅ root Q) f'
            (T_d.fieldTypesExists n αs τs (ηs.map some))[k] P₁ α

/-- Proof-only (round m20): **a gated DEAD-RIGHT-F step of the walk** (`Env.PostWalkStepDR` with
    `Env.DrStepGated_m20w3` at its binding). -/
def Env.PostWalkStepDRG (D : BC.DeclCtx) (Δ : TyVarCtx) (Γ : BC.LftCtx)
    (Tr : Nat → Lifetime → Prop) (Ω Ω' : Env) : Prop :=
  ∃ i, Env.FoldDeadRightAt D Δ Γ i Ω Ω' ∧ Env.DrStepGated_m20w3 D Δ Γ Tr Ω i Ω'

theorem Env.PostWalkStepDRG.toDR {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : BC.LftCtx}
    {Tr : Nat → Lifetime → Prop} {Ω Ω' : Env} (h : Env.PostWalkStepDRG D Δ Γ Tr Ω Ω') :
    Env.PostWalkStepDR D Δ Γ Ω Ω' :=
  let ⟨i, hfd, _⟩ := h
  ⟨i, hfd⟩

/-- Proof-only (round m141A, W4b of `reports/bc3-wD-m140.md`; port of m140D's step):
    **ARL-LIFT, the walk's twin of the realization pass's ACT-LIFT** (content kept): at a named
    binding `i` of any frame, in the field `k` of the fold at the folded spine `Q`, the node `N`
    (a holder of a live reservation) at the loan-spine path `P` becomes
    `SL(ℓ₁, γ₁){… SL(ℓ_m, γ_m){ARL(α', τ_p', τ_c', β', X, N)}}` — the lifetimes `γ` of `L`
    materialized as fresh visible shared loans around the ARL wrap of `N`. The LLBCα subtyping of
    the leaf is asked at the ACTUAL loan set `Ω.loanSet` (Subtype-SharedLoan-Right needs fresh
    identifiers); the rewritten anchor is well formed (the field re-check); the gate, spine and
    unburied conjuncts are those of `Env.PostWalkStepW`. With `L = []` it is the ARL kind
    `Env.PostWalkStepA` (at one loan set). Round m298B: one more conjunct after
    `Env.CrossedUnburied`, the leaf path unburied at an outer anchor
    (`Env.WalkPathUnburied_m298B`, endpoint included), as in `Env.PostWalkStepW`. -/
def Env.PostWalkStepAL_m140D (D : BC.DeclCtx) (Δ : TyVarCtx) (Γ : BC.LftCtx)
    (Tr : Nat → Lifetime → Prop) (Ω Ω' : Env) : Prop :=
  ∃ (i : Nat) (x : String) (root out : Value) (Q : PathElems) (T : String) (n : Nat)
    (αs : List (Option Lifetime)) (θ₀ : BC.Ty) (τs : List BC.Ty) (vs : List Value)
    (ηs : List Lifetime) (ζ : Option Lifetime) (φ : Bool) (k : Nat) (hk : k < vs.length)
    (P : PathElems) (N : Value) (L : List (LoanId × Option Lifetime)) (α' β' : Option Lifetime)
    (τ_p' τ_c' X : BC.Ty) (f' : Value),
    Value.WalkCrossTracked D Δ (Env.hctx Γ Ω) (Env.WalkGate D Γ Tr Ω i root Q)
      (.adt T n false (some (αs, θ₀)) τs vs ηs ζ φ)
      (.adt T n false (some (αs, θ₀)) τs (vs.set k f') ηs ζ φ) (.field k :: P) ∧
    Ω.bindings[i]? = some (.named x, root) ∧
    root.FoldedSpineAlong Q ∧ Read root Q (.adt T n false (some (αs, θ₀)) τs vs ηs ζ φ) ∧
    Write root Q (.adt T n false (some (αs, θ₀)) τs (vs.set k f') ηs ζ φ) out ∧
    (Value.adt T n false (some (αs, θ₀)) τs vs ηs ζ φ).WellFormed D Δ (Env.hctx Γ Ω)
      (Value.alphaAt (Env.hctx Γ Ω) ∅ root Q) ∧
    (Value.adt T n false (some (αs, θ₀)) τs (vs.set k f') ηs ζ φ).WellFormed D Δ
      (Env.hctx Γ Ω) (Value.alphaAt (Env.hctx Γ Ω) ∅ root Q) ∧
    vs[k].LoanSpineAlong false P ∧ Read vs[k] P N ∧
    Write vs[k] P (Value.shrWrap_m117C L (.activatedResLoan α' τ_p' τ_c' β' X N)) f' ∧
    Subtype D Δ (Env.hctx Γ Ω)
      (Value.alphaAt (Env.hctx Γ Ω) (Value.alphaAt (Env.hctx Γ Ω) ∅ root Q) vs[k] P) Ω.loanSet N
      (Value.shrWrap_m117C L (.activatedResLoan α' τ_p' τ_c' β' X N)) ∧
    (BC.LftValid (Env.hctx Γ Ω) α' ∧ BC.LftValid (Env.hctx Γ Ω) β' ∧
      τ_p'.ValidLifetimes (Env.hctx Γ Ω) ∧ τ_c'.ValidLifetimes (Env.hctx Γ Ω) ∧
      X.ValidLifetimes (Env.hctx Γ Ω)) ∧
    (∀ p ∈ L, BC.LftValid (Env.hctx Γ Ω) p.2) ∧
    Env.WalkSpineOk Γ Ω i (.adt T n false (some (αs, θ₀)) τs vs ηs ζ φ) (.field k :: P) ∧
    Env.CrossedUnburied D Ω i root (Q ++ .field k :: P) ∧
    Env.WalkPathUnburied_m298B D Ω i root (Q ++ .field k :: P) True ∧
    N.HoldsLiveResW ∧ Ω' = Ω.update i out

/-- Proof-only (round m332A; design `reports/bc3-wI-m323.md` Option A, corrected by
    `reports/bc3-wC-m327.md`): **AW, the walk's fourth step kind** — the End exit's activated
    W-DR (`Env.ExitWrapDRStepAct`, the relation unchanged: LLBCα Reorg-Subtype with
    Subtype-ActivatedReservedBorrow over Subtype-MutableBorrow-Dead-Right, BC image refl) whose
    dead-wrap write is a CURRENT-frame position `π`, not visible, with (CF) at `π`
    (`Env.CrossNonSubj_m230I`: no crossed borrow has a hidden unprotected initial lifetime
    outside a fold hiding its chain). The second conjunct is the body of
    `Env.ExitWrapDRCurW_m243A` (`ExitWrapDR.lean`, not upstream of this file), so the step is an
    `Env.ExitWrapDRStepG` (`Env.PostWalkStepAW_m323I.toG`). It wraps a current-frame ARB-direct
    subject `M` (or the outermost crossing above it) whose live form (R) fails — m319C's TC3-ARB(a),
    m327C's TC3-ARB(a)-BOT — before the walk's end stores (R) in FKS v2. -/
def Env.PostWalkStepAW_m323I (D : BC.DeclCtx) (Δ : TyVarCtx) (Γ : BC.LftCtx) (Ω Ω' : Env) :
    Prop :=
  Env.ExitWrapDRStepAct D Δ Γ Ω Ω' ∧
    ∃ (π : Path) (n d : Value), EnvRead Ω π n ∧ EnvWrite Ω π d Ω' ∧ d.DeadWrapOf n ∧
      n.childAt .bot = none ∧ ¬ Ω.VisiblePath π ∧ ¬ Ω.OutsideCurFrame π ∧
      Env.CrossNonSubj_m230I Γ Ω π

/-- Proof-only: **one step of the post-phase walk**: the write (`Env.PostWalkStepW`), or (round
    m15) a DEAD-RIGHT-F step (`Env.PostWalkStepDR`), gated (round m20, option (A):
    `Env.PostWalkStepDRG`). Round m136D (`reports/bc3-wD-m135.md` Checkpoints 2–3, plan P1): the
    walk order (`Env.WalkNoSiteAbove`, round m5) and the realization dispatch
    (`Env.WalkRealizeOk`, round m8) are no longer conjuncts of the step: every proved elimination
    of the step discarded them (kernel-term scan of round m135D, re-run in m136D); their only
    readers are the parked `Env.P3DNext` transports (`Cleanup/PostWalkP3D.lean`), which take the
    ordered step `Env.PostWalkStepOrd_m136D` as an explicit hypothesis (it covers the first two
    disjuncts only; it is unreached). Round m141A (W4b of `reports/bc3-wD-m140.md` §2.1): a
    THIRD disjunct, the ARL-LIFT step `Env.PostWalkStepAL_m140D` (a live reservation of a walk
    anchor's field wrapped by an ARL under fresh visible shared loans, content kept); its carry
    (`Env.PostWalkStepAL_m140D.carry`), measure (`.walkLex`) and End-exit kit (`.kitRest`) are
    proved. `Value.RaiseWrap`, `Value.WrapLeaf` and `Env.PostWalkStepW.kinds` are untouched.
    Round m332A (`reports/bc3-wI-m323.md` A2, `reports/bc3-wC-m327.md`): a FOURTH disjunct, AW
    (`Env.PostWalkStepAW_m323I`: the activated W-DR at a current-frame position with (CF)); its
    carry (`Env.PostWalkStepAW_m323I.carry`), measure (`.walkLex`) and per-carry lemmas are in
    `Cleanup/WalkArb332.lean`. -/
def Env.PostWalkStep (D : BC.DeclCtx) (Δ : TyVarCtx) (Γ : BC.LftCtx)
    (Tr : Nat → Lifetime → Prop) (Ω Ω' : Env) : Prop :=
  Env.PostWalkStepW D Δ Γ Tr Ω Ω' ∨ Env.PostWalkStepDRG D Δ Γ Tr Ω Ω' ∨
    Env.PostWalkStepAL_m140D D Δ Γ Tr Ω Ω' ∨ Env.PostWalkStepAW_m323I D Δ Γ Ω Ω'

/-- Proof-only: **a walk step whose leaf is a ⊥ in a field of the anchor** (the `leafBot` kind of
    `Value.RaiseWrap` at the anchor, no chain; its field typing may pass type-level loan layers and
    its path value-level loans and conditionals). Its carry is `Env.PostWalkStepB.carry`. -/
def Env.PostWalkStepB (D : BC.DeclCtx) (Δ : TyVarCtx) (Γ : BC.LftCtx)
    (Tr : Nat → Lifetime → Prop) (Ω Ω' : Env) : Prop :=
  ∃ (i : Nat) (x : String) (root out : Value) (Q : PathElems) (T : String) (n : Nat)
    (αs : List (Option Lifetime)) (θ₀ : BC.Ty) (τs : List BC.Ty) (vs : List Value)
    (ηs : List Lifetime) (ζ : Option Lifetime) (φ : Bool) (k : Nat) (hk : k < vs.length)
    (P : PathElems) (c : Value) (τ_b : BC.Ty) (f' : Value),
    Value.WalkCrossTracked D Δ (Env.hctx Γ Ω) (Env.WalkGate D Γ Tr Ω i root Q) vs[k] f' P ∧
    Ω.bindings[i]? = some (.named x, root) ∧
    root.FoldedSpineAlong Q ∧ Read root Q (.adt T n false (some (αs, θ₀)) τs vs ηs ζ φ) ∧
    Write root Q (.adt T n false (some (αs, θ₀)) τs (vs.set k f') ηs ζ φ) out ∧
    (Value.adt T n false (some (αs, θ₀)) τs vs ηs ζ φ).WellFormed D Δ (Env.hctx Γ Ω)
      (Value.alphaAt (Env.hctx Γ Ω) ∅ root Q) ∧
    (Value.adt T n false (some (αs, θ₀)) τs (vs.set k f') ηs ζ φ).WellFormed D Δ
      (Env.hctx Γ Ω) (Value.alphaAt (Env.hctx Γ Ω) ∅ root Q) ∧
    vs[k].LoanSpineAlong false P ∧ Read vs[k] P c ∧ Write vs[k] P (.bot (some c) τ_b) f' ∧
    Forgettable D Δ (Env.hctx Γ Ω)
      (Value.alphaAt (Env.hctx Γ Ω) (Value.alphaAt (Env.hctx Γ Ω) ∅ root Q) vs[k] P) false c ∧
    CompatType D c τ_b ∧
    (Ω.curFrame.bindings.length ≤ i → ∀ P' S y, P = P' ++ S → S ≠ [] → Read vs[k] P' y →
      vs[k].ForgetFreeAlong P' → ∀ a ∈ y.hardInitLfts, a ∈ Γ.frozen ∨ a ∈ Ω.hidden) ∧
    Ω' = Ω.update i out

/-- Proof-only: **a walk step whose leaf is a VML in a field of the anchor** (the `leafVml` kind
    of `Value.RaiseWrap` at the anchor, no chain; OWRAP-L, design R27.37 §1.3): `N` at a loan-spine
    path `P` of the field `k` becomes `VML(ρ, ρ, N, toBC N, [])`. Its carry is
    `Env.PostWalkStepV.carry`. -/
def Env.PostWalkStepV (D : BC.DeclCtx) (Δ : TyVarCtx) (Γ : BC.LftCtx)
    (Tr : Nat → Lifetime → Prop) (Ω Ω' : Env) : Prop :=
  ∃ (i : Nat) (x : String) (root out : Value) (Q : PathElems) (T : String) (n : Nat)
    (αs : List (Option Lifetime)) (θ₀ : BC.Ty) (τs : List BC.Ty) (vs : List Value)
    (ηs : List Lifetime) (ζ : Option Lifetime) (φ : Bool) (k : Nat) (hk : k < vs.length)
    (P : PathElems) (N : Value) (ρ : Lifetime) (τ_N : BC.Ty) (f' : Value),
    Value.WalkCrossTracked D Δ (Env.hctx Γ Ω) (Env.WalkGate D Γ Tr Ω i root Q) vs[k] f' P ∧
    Ω.bindings[i]? = some (.named x, root) ∧
    root.FoldedSpineAlong Q ∧ Read root Q (.adt T n false (some (αs, θ₀)) τs vs ηs ζ φ) ∧
    Write root Q (.adt T n false (some (αs, θ₀)) τs (vs.set k f') ηs ζ φ) out ∧
    (Value.adt T n false (some (αs, θ₀)) τs vs ηs ζ φ).WellFormed D Δ (Env.hctx Γ Ω)
      (Value.alphaAt (Env.hctx Γ Ω) ∅ root Q) ∧
    (Value.adt T n false (some (αs, θ₀)) τs (vs.set k f') ηs ζ φ).WellFormed D Δ
      (Env.hctx Γ Ω) (Value.alphaAt (Env.hctx Γ Ω) ∅ root Q) ∧
    vs[k].LoanSpineAlong false P ∧ Read vs[k] P N ∧
    Write vs[k] P (.virtualMutLoan ρ ρ N τ_N []) f' ∧
    BC.LftLive (Env.hctx Γ Ω) ρ ∧
    Forgettable D Δ (Env.hctx Γ Ω)
      (Value.alphaAt (Env.hctx Γ Ω) (Value.alphaAt (Env.hctx Γ Ω) ∅ root Q) vs[k] P) true N ∧
    BC.Subtype D Δ.toBC ((Env.hctx Γ Ω).killOpt (some ρ))
      (Value.alphaAt (Env.hctx Γ Ω) (Value.alphaAt (Env.hctx Γ Ω) ∅ root Q) vs[k] P) N.toBC τ_N ∧
    τ_N.ValidLifetimes (Env.hctx Γ Ω) ∧
    (Ω.curFrame.bindings.length ≤ i → ρ ∈ Γ.frozen ∨ ρ ∈ Ω.hidden) ∧
    (Ω.curFrame.bindings.length ≤ i → ∀ P' S y, P = P' ++ S → Read vs[k] P' y →
      vs[k].ForgetFreeAlong P' → ∀ a ∈ y.hardInitLfts, a ∈ Γ.frozen ∨ a ∈ Ω.hidden) ∧
    Ω' = Ω.update i out

/-- Proof-only: **a walk step whose leaf is a de-reservation in a field of the anchor** (the
    `leafRes` kind of `Value.RaiseWrap` at the anchor, no chain; F6″ §9.3.1, kind "res"): the live
    reservation at a loan-spine path `P` of the field `k` becomes `RL(false)` with its current
    future erased. Its carry is `Env.PostWalkStepR.carry`. -/
def Env.PostWalkStepR (D : BC.DeclCtx) (Δ : TyVarCtx) (Γ : BC.LftCtx)
    (Tr : Nat → Lifetime → Prop) (Ω Ω' : Env) : Prop :=
  ∃ (i : Nat) (x : String) (root out : Value) (Q : PathElems) (T : String) (n : Nat)
    (αs : List (Option Lifetime)) (θ₀ : BC.Ty) (τs : List BC.Ty) (vs : List Value)
    (ηs : List Lifetime) (ζ : Option Lifetime) (φ : Bool) (k : Nat) (hk : k < vs.length)
    (P : PathElems) (ℓ : LoanId) (α₀ : Lifetime) (α : Option Lifetime) (τ_p : BC.Ty)
    (v_c : Value) (vis : Bool) (β₀ : Lifetime) (β : Option Lifetime) (τ_f : BC.Ty)
    (τs_l : List BC.Ty) (f' : Value),
    Value.WalkCrossTracked D Δ (Env.hctx Γ Ω) (Env.WalkGate D Γ Tr Ω i root Q)
      (.adt T n false (some (αs, θ₀)) τs vs ηs ζ φ)
      (.adt T n false (some (αs, θ₀)) τs (vs.set k f') ηs ζ φ) (.field k :: P) ∧
    Ω.bindings[i]? = some (.named x, root) ∧
    root.FoldedSpineAlong Q ∧ Read root Q (.adt T n false (some (αs, θ₀)) τs vs ηs ζ φ) ∧
    Write root Q (.adt T n false (some (αs, θ₀)) τs (vs.set k f') ηs ζ φ) out ∧
    (Value.adt T n false (some (αs, θ₀)) τs vs ηs ζ φ).WellFormed D Δ (Env.hctx Γ Ω)
      (Value.alphaAt (Env.hctx Γ Ω) ∅ root Q) ∧
    (Value.adt T n false (some (αs, θ₀)) τs (vs.set k f') ηs ζ φ).WellFormed D Δ
      (Env.hctx Γ Ω) (Value.alphaAt (Env.hctx Γ Ω) ∅ root Q) ∧
    vs[k].LoanSpineAlong false P ∧
    Read vs[k] P (.resLoan true ℓ α₀ α τ_p v_c vis β₀ β τ_f τs_l) ∧
    Write vs[k] P (.resLoan false ℓ α₀ none τ_p v_c vis β₀ β τ_f τs_l) f' ∧
    (∀ Λ, vs[k].loanSet ⊆ Λ → Subtype D Δ (Env.hctx Γ Ω)
      (Value.alphaAt (Env.hctx Γ Ω) (Value.alphaAt (Env.hctx Γ Ω) ∅ root Q) vs[k] P) Λ
      (.resLoan true ℓ α₀ α τ_p v_c vis β₀ β τ_f τs_l)
      (.resLoan false ℓ α₀ none τ_p v_c vis β₀ β τ_f τs_l)) ∧
    Env.WalkSpineOk Γ Ω i (.adt T n false (some (αs, θ₀)) τs vs ηs ζ φ) (.field k :: P) ∧
    Ω' = Ω.update i out

/-- Proof-only: **a walk step whose leaf is an ARL wrap in a field of the anchor** (the `leafArl`
    kind of `Value.RaiseWrap` at the anchor, no chain; F6″ ARL-WRAP, kind "arl"; w1's
    `Env.FoldArlWrapStep` in any frame): the node `N` at a loan-spine path `P` of the field `k`
    becomes `ARL(α', τ_p', τ_c', β', X, N)`, `N` holding a live reservation (round 48,
    `reports/bc3-inv-p3darl.md`, ADOPTED). Its carry is `Env.PostWalkStepA.carry`. -/
def Env.PostWalkStepA (D : BC.DeclCtx) (Δ : TyVarCtx) (Γ : BC.LftCtx)
    (Tr : Nat → Lifetime → Prop) (Ω Ω' : Env) : Prop :=
  ∃ (i : Nat) (x : String) (root out : Value) (Q : PathElems) (T : String) (n : Nat)
    (αs : List (Option Lifetime)) (θ₀ : BC.Ty) (τs : List BC.Ty) (vs : List Value)
    (ηs : List Lifetime) (ζ : Option Lifetime) (φ : Bool) (k : Nat) (hk : k < vs.length)
    (P : PathElems) (N : Value) (α' β' : Option Lifetime) (τ_p' τ_c' X : BC.Ty) (f' : Value),
    Value.WalkCrossTracked D Δ (Env.hctx Γ Ω) (Env.WalkGate D Γ Tr Ω i root Q)
      (.adt T n false (some (αs, θ₀)) τs vs ηs ζ φ)
      (.adt T n false (some (αs, θ₀)) τs (vs.set k f') ηs ζ φ) (.field k :: P) ∧
    Ω.bindings[i]? = some (.named x, root) ∧
    root.FoldedSpineAlong Q ∧ Read root Q (.adt T n false (some (αs, θ₀)) τs vs ηs ζ φ) ∧
    Write root Q (.adt T n false (some (αs, θ₀)) τs (vs.set k f') ηs ζ φ) out ∧
    (Value.adt T n false (some (αs, θ₀)) τs vs ηs ζ φ).WellFormed D Δ (Env.hctx Γ Ω)
      (Value.alphaAt (Env.hctx Γ Ω) ∅ root Q) ∧
    (Value.adt T n false (some (αs, θ₀)) τs (vs.set k f') ηs ζ φ).WellFormed D Δ
      (Env.hctx Γ Ω) (Value.alphaAt (Env.hctx Γ Ω) ∅ root Q) ∧
    vs[k].LoanSpineAlong false P ∧ Read vs[k] P N ∧
    Write vs[k] P (.activatedResLoan α' τ_p' τ_c' β' X N) f' ∧
    (∀ Λ, vs[k].loanSet ⊆ Λ → Subtype D Δ (Env.hctx Γ Ω)
      (Value.alphaAt (Env.hctx Γ Ω) (Value.alphaAt (Env.hctx Γ Ω) ∅ root Q) vs[k] P) Λ N
      (.activatedResLoan α' τ_p' τ_c' β' X N)) ∧
    (BC.LftValid (Env.hctx Γ Ω) α' ∧ BC.LftValid (Env.hctx Γ Ω) β' ∧
      τ_p'.ValidLifetimes (Env.hctx Γ Ω) ∧ τ_c'.ValidLifetimes (Env.hctx Γ Ω) ∧
      X.ValidLifetimes (Env.hctx Γ Ω)) ∧
    Env.WalkSpineOk Γ Ω i (.adt T n false (some (αs, θ₀)) τs vs ηs ζ φ) (.field k :: P) ∧
    N.HoldsLiveResW ∧ Ω' = Ω.update i out

/-- Proof-only: **a walk step whose anchor's raise is a chain** (the `step` kind of
    `Value.RaiseWrap` at the anchor): the field `k` holds, at a loan-spine path `R`, a folded value
    `K₁` raised into `K₁'` (`Value.RaiseWrap`, with the anchor's root and spine and the leaf
    satisfying `L`; round 45: `L` sees the anchor, for the topmost-anchor premise of R-NF). Its
    carry is `Env.PostWalkStepC.carry`. -/
def Env.PostWalkStepC (D : BC.DeclCtx) (Δ : TyVarCtx) (Γ : BC.LftCtx)
    (Tr : Nat → Lifetime → Prop) (Ω Ω' : Env) (L : Value → PathElems → Value.WrapLeaf → Prop) :
    Prop :=
  ∃ (i : Nat) (x : String) (root out : Value) (Q : PathElems) (T : String) (n : Nat)
    (αs : List (Option Lifetime)) (θ₀ : BC.Ty) (τs : List BC.Ty) (vs : List Value)
    (ηs : List Lifetime) (ζ : Option Lifetime) (φ : Bool) (k : Nat) (hk : k < vs.length)
    (R P₁ : PathElems) (K₁ K₁' f' c : Value) (lf : Value.WrapLeaf),
    L root Q lf ∧ Env.WalkLeafVmlAt Γ Ω ⟨i, Q ++ .field k :: (R ++ P₁)⟩ lf ∧
    Value.WalkCrossTracked D Δ (Env.hctx Γ Ω) (Env.WalkGate D Γ Tr Ω i root Q)
      (.adt T n false (some (αs, θ₀)) τs vs ηs ζ φ)
      (.adt T n false (some (αs, θ₀)) τs (vs.set k f') ηs ζ φ) (.field k :: (R ++ P₁)) ∧
    Ω.bindings[i]? = some (.named x, root) ∧
    root.FoldedSpineAlong Q ∧ Read root Q (.adt T n false (some (αs, θ₀)) τs vs ηs ζ φ) ∧
    Write root Q (.adt T n false (some (αs, θ₀)) τs (vs.set k f') ηs ζ φ) out ∧
    (Value.adt T n false (some (αs, θ₀)) τs vs ηs ζ φ).WellFormed D Δ (Env.hctx Γ Ω)
      (Value.alphaAt (Env.hctx Γ Ω) ∅ root Q) ∧
    (Value.adt T n false (some (αs, θ₀)) τs (vs.set k f') ηs ζ φ).WellFormed D Δ
      (Env.hctx Γ Ω) (Value.alphaAt (Env.hctx Γ Ω) ∅ root Q) ∧
    vs[k].LoanSpineAlong false R ∧ Read vs[k] R K₁ ∧
    Value.RaiseWrap D Δ (Env.hctx Γ Ω)
      (Value.alphaAt (Env.hctx Γ Ω) (Value.alphaAt (Env.hctx Γ Ω) ∅ root Q) vs[k] R)
      K₁ K₁' P₁ c lf ∧
    Write vs[k] R K₁' f' ∧
    Env.WalkSpineOkL_m30w3 Γ Ω i (.adt T n false (some (αs, θ₀)) τs vs ηs ζ φ)
      (.field k :: (R ++ P₁)) lf ∧
    Ω' = Ω.update i out

/-- Proof-only (round m3, w3): **a chain of the walk at binding `i`**, writing the raised node
    `x` (read `u` before) at `W = Q ++ [field k] ++ R` of `root`, giving `out`: the body of
    `Env.PostWalkStepC` (with no leaf fact) with these fixed. -/
def Env.PostWalkStepCAt (D : BC.DeclCtx) (Δ : TyVarCtx) (Γ : BC.LftCtx)
    (Tr : Nat → Lifetime → Prop) (Ω : Env) (i : Nat) (root out : Value) (W : PathElems)
    (u x : Value) : Prop :=
  ∃ (xn : String) (Q : PathElems) (T : String) (n : Nat)
    (αs : List (Option Lifetime)) (θ₀ : BC.Ty) (τs : List BC.Ty) (vs : List Value)
    (ηs : List Lifetime) (ζ : Option Lifetime) (φ : Bool) (k : Nat) (hk : k < vs.length)
    (R P₁ : PathElems) (f' c : Value) (lf : Value.WrapLeaf),
    W = Q ++ .field k :: R ∧
    Env.WalkLeafVmlAt Γ Ω ⟨i, Q ++ .field k :: (R ++ P₁)⟩ lf ∧
    Value.WalkCrossTracked D Δ (Env.hctx Γ Ω) (Env.WalkGate D Γ Tr Ω i root Q)
      (.adt T n false (some (αs, θ₀)) τs vs ηs ζ φ)
      (.adt T n false (some (αs, θ₀)) τs (vs.set k f') ηs ζ φ) (.field k :: (R ++ P₁)) ∧
    Ω.bindings[i]? = some (.named xn, root) ∧
    root.FoldedSpineAlong Q ∧ Read root Q (.adt T n false (some (αs, θ₀)) τs vs ηs ζ φ) ∧
    Write root Q (.adt T n false (some (αs, θ₀)) τs (vs.set k f') ηs ζ φ) out ∧
    (Value.adt T n false (some (αs, θ₀)) τs vs ηs ζ φ).WellFormed D Δ (Env.hctx Γ Ω)
      (Value.alphaAt (Env.hctx Γ Ω) ∅ root Q) ∧
    (Value.adt T n false (some (αs, θ₀)) τs (vs.set k f') ηs ζ φ).WellFormed D Δ
      (Env.hctx Γ Ω) (Value.alphaAt (Env.hctx Γ Ω) ∅ root Q) ∧
    vs[k].LoanSpineAlong false R ∧ Read vs[k] R u ∧
    Value.RaiseWrap D Δ (Env.hctx Γ Ω)
      (Value.alphaAt (Env.hctx Γ Ω) (Value.alphaAt (Env.hctx Γ Ω) ∅ root Q) vs[k] R)
      u x P₁ c lf ∧
    Write vs[k] R x f' ∧
    Env.WalkSpineOkL_m30w3 Γ Ω i (.adt T n false (some (αs, θ₀)) τs vs ηs ζ φ)
      (.field k :: (R ++ P₁)) lf

/-- **A chain fixes its binding and its written node** (`Env.PostWalkStepCAt`). -/
theorem Env.PostWalkStepC.at_m3w3 {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : BC.LftCtx}
    {Tr : Nat → Lifetime → Prop} {Ω Ω' : Env} {L : Value → PathElems → Value.WrapLeaf → Prop}
    (h : Env.PostWalkStepC D Δ Γ Tr Ω Ω' L) :
    ∃ i root out W u x, Ω' = Ω.update i out ∧ Env.PostWalkStepCAt D Δ Γ Tr Ω i root out W u x := by
  obtain ⟨i, xn, root, out, Q, T, n, αs, θ₀, τs, vs, ηs, ζ, φ, k, hk, R, P₁, K₁, K₁', f', c, lf,
    -, h₁, h₂, h₃, h₄, h₅, h₆, h₇, h₈, h₉, h₁₀, h₁₁, h₁₂, h₁₃, rfl⟩ := h
  exact ⟨i, root, out, _, K₁, K₁', rfl, xn, Q, T, n, αs, θ₀, τs, vs, ηs, ζ, φ, k, hk, R, P₁, f',
    c, lf, rfl, h₁, h₂, h₃, h₄, h₅, h₆, h₇, h₈, h₉, h₁₀, h₁₁, h₁₂, h₁₃⟩

/-- The raised node of a raise is a fold. -/
theorem Value.RaiseWrap.not_holdsLiveRes_m3w3 {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : BC.LftCtx}
    {Α : BC.LftSet} {K K' : Value} {P : PathElems} {c : Value} {lf : Value.WrapLeaf}
    (h : Value.RaiseWrap D Δ Γ Α K K' P c lf) : ¬ K'.HoldsLiveRes := by
  cases h with
  | leafBot | leafVml | leafRes | leafArl | step => simp [Value.HoldsLiveRes]

/-- **What a chain writes** (`Env.PostWalkStepCAt`): the binding, the write of the raised node at
    `W` and its read before. -/
theorem Env.PostWalkStepCAt.facts_m3w3 {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : BC.LftCtx}
    {Tr : Nat → Lifetime → Prop} {Ω : Env} {i : Nat} {root out u x : Value} {W : PathElems}
    (h : Env.PostWalkStepCAt D Δ Γ Tr Ω i root out W u x) :
    (∃ xn, Ω.bindings[i]? = some (.named xn, root)) ∧ Write root W x out ∧ Read root W u ∧
      ¬ x.HoldsLiveRes := by
  obtain ⟨xn, Q, T, n, αs, θ₀, τs, vs, ηs, ζ, φ, k, hk, R, P₁, f', c, lf, rfl, -, -, hget, -,
    hrK, hwK, -, -, -, hrR, hraise, hwR, -⟩ := h
  have hkc : (Value.adt T n false (some (αs, θ₀)) τs vs ηs ζ φ).childAt (.field k) =
      some vs[k] := by simp [Value.childAt, hk]
  exact ⟨⟨xn, hget⟩, Write.append hrK (Write.of_cons_tuD hkc hwR) hwK,
    Read.append hrK (Read.cons_iff.mpr ⟨_, hkc, hrR⟩), hraise.not_holdsLiveRes_m3w3⟩

/-- The crossing fact at the anchor gives the one in the wrapped field. -/
theorem Value.WalkCrossTracked.field {Δ : TyVarCtx} {Θ : BC.LftCtx}
    {Sel : Lifetime → Option Lifetime → Prop} {T : String} {n : Nat} {h : Option AdtHeader}
    {τs : List BC.Ty} {vs : List Value} {ηs : List Lifetime} {ζ : Option Lifetime} {φ : Bool}
    {k : Nat} (hk : k < vs.length) {f' : Value} {P : PathElems}
    (hc : Value.WalkCrossTracked D Δ Θ Sel (.adt T n false h τs vs ηs ζ φ)
      (.adt T n false h τs (vs.set k f') ηs ζ φ) (.field k :: P)) :
    Value.WalkCrossTracked D Δ Θ Sel vs[k] f' P := by
  intro P₁ P₂ ℓ α₀ α τ_p_0 τ_p w w' hP h₁ h₂ hS
  refine hc (.field k :: P₁) P₂ ℓ α₀ α τ_p_0 τ_p w w' (by rw [hP]; rfl)
    (Read.cons_iff.mpr ⟨vs[k], by simp [Value.childAt, hk], h₁⟩)
    (Read.cons_iff.mpr ⟨f', by simp [Value.childAt, hk], h₂⟩) hS

/-- The crossing fact in the wrapped field gives the one at the anchor. -/
theorem Value.WalkCrossTracked.ofField {Δ : TyVarCtx} {Θ : BC.LftCtx}
    {Sel : Lifetime → Option Lifetime → Prop} {T : String} {n : Nat} {h : Option AdtHeader}
    {τs : List BC.Ty} {vs : List Value} {ηs : List Lifetime} {ζ : Option Lifetime} {φ : Bool}
    {k : Nat} (hk : k < vs.length) {f' : Value} {P : PathElems}
    (hc : Value.WalkCrossTracked D Δ Θ Sel vs[k] f' P) :
    Value.WalkCrossTracked D Δ Θ Sel (.adt T n false h τs vs ηs ζ φ)
      (.adt T n false h τs (vs.set k f') ηs ζ φ) (.field k :: P) := by
  intro P₁ P₂ ℓ α₀ α τ_p_0 τ_p w w' hP h₁ h₂ hS
  cases P₁ with
  | nil => cases hP
  | cons e P₁ =>
      simp only [List.cons_append, List.cons.injEq] at hP
      obtain ⟨rfl, rfl⟩ := hP
      obtain ⟨u, hu, hu₁⟩ := Read.cons_iff.mp h₁
      obtain ⟨u', hu', hu₂⟩ := Read.cons_iff.mp h₂
      simp only [Value.childAt, List.getElem?_eq_getElem hk, Option.some.injEq] at hu
      simp only [Value.childAt, List.getElem?_set_self hk, Option.some.injEq] at hu'
      subst hu hu'
      exact hc P₁ P₂ ℓ α₀ α τ_p_0 τ_p w w' rfl hu₁ hu₂ hS

/-- The forget-freeness of a path in the wrapped field is the anchor's. -/
theorem Value.forgetFreeAlong_adt_field {T : String} {n : Nat} {h : Option AdtHeader}
    {τs : List BC.Ty} {vs : List Value} {ηs : List Lifetime} {ζ : Option Lifetime} {φ : Bool}
    {k : Nat} (hk : k < vs.length) {P : PathElems}
    (hf : (Value.adt T n false h τs vs ηs ζ φ).ForgetFreeAlong (.field k :: P)) :
    vs[k].ForgetFreeAlong P :=
  hf.2 vs[k] (by simp [Value.childAt, hk])

/-- Proof-only: **what a walk step carries** (the conclusion of `Env.PostWrapStep.carry` without
    `Env.OuterWrapped`, which only relates outer ⊥-wraps): the `Reorg`, the FKS-free part of
    `sim_inv`, the pre-wrap `frozen_kill_steps`, the BC view, the hidden lifetimes, the anchor
    pairs, the frozenness of the variable payloads, the pin premises and the outer frames'
    transport. -/
def Env.PostWalkCarry (D : BC.DeclCtx) (Δ : TyVarCtx) (Γ : BC.LftCtx) (Ω Ω' : Env) : Prop :=
  Reorg D Δ Γ Ω Γ Ω' ∧ Env.SimInvariantCore D Δ Γ Ω' ∧
    Env.FrozenKillStepsPreWrap D Δ Γ Ω' ∧ Ω'.toBC = Ω.toBC ∧ Ω'.hidden = Ω.hidden ∧
    Ω'.anchors = Ω.anchors ∧
    (∀ Γ₀ : BC.LftCtx, Env.VarPayloadsFrozen Γ₀ Ω → Env.VarPayloadsFrozen Γ₀ Ω') ∧
    (Env.EndPinPremises D Δ Γ Ω → Env.EndPinPremises D Δ Γ Ω') ∧
    Call.FrameTransport Ω.outFrames Ω'.outFrames

/-- Proof-only (round m298B, `reports/bc3-wB-m298.md`; the state half of m295B's envelope
    `Env.WalkRevealGood_m295B`, which it replaces): **RES-L for the family `(L, Φ)` at `Ω`** — the
    tracked lifetimes are not hidden, and a tracked live reservation of a named binding of the
    outer frames at depth `d` is landed (`Call.Env.ResLanded_m245I`, inlined here). At the use the
    tracked lifetimes are frozen (`L ⊆ Γ.frozen`), hence not hidden (`hidden_wf`); RES-L itself is
    the per-depth landing carry L1 of `reports/bc3-wB-m295.md`, not threaded yet. -/
def Env.WalkResL_m298B (D : BC.DeclCtx) (L Φ : Nat → Finset Lifetime) (Ω : Env) : Prop :=
  (∀ d a, a ∈ L d → a ∉ Φ d → a ∉ Ω.hidden) ∧
  ∀ (d p : Nat) (x : String) (root : Value) (P : PathElems) (ℓ : LoanId) (α₀ : Lifetime)
    (α : Option Lifetime) (τ_p : BC.Ty) (c : Value) (vis : Bool) (β₀ : Lifetime)
    (β : Option Lifetime) (τ_f : BC.Ty) (ts : List BC.Ty),
    Call.Env.outOffset (d + 1) Ω ≤ p → Ω.bindings[p]? = some (.named x, root) →
    Read root P (.resLoan true ℓ α₀ α τ_p c vis β₀ β τ_f ts) →
    ∀ a, a = α₀ ∨ a = β₀ → a ∈ L d → a ∉ Φ d → root.LandedAt D Ω P a

/-- Proof-only (round m298B, `reports/bc3-wB-m298.md`): **`Ω'` is `Ω` with a VML leaf of a TRACKED
    `ρ` written by a walk raise** (direct or below raised folds) at a binding `i` held by the outer
    frames at a depth `d` where `ρ` is tracked (`ρ ∈ L d \ Φ d`). The one leaf kind the covers
    carry does not cover (item (4) of `reports/bc3-wB-m295.md`): `Env.WalkLeafOk` allows a FROZEN
    `ρ` at an outer anchor, and every tracked lifetime is frozen. -/
def Env.WalkVmlTracked_m298B (D : BC.DeclCtx) (Δ : TyVarCtx) (Γ : BC.LftCtx)
    (L Φ : Nat → Finset Lifetime) (Ω Ω' : Env) : Prop :=
  ∃ (i : Nat) (x : String) (root out : Value) (Q : PathElems) (K K' : Value) (P : PathElems)
    (c : Value) (ρ : Lifetime) (τ_N : BC.Ty) (d : Nat),
    Ω.bindings[i]? = some (.named x, root) ∧ Read root Q K ∧
    Value.RaiseWrap D Δ (Env.hctx Γ Ω) (Value.alphaAt (Env.hctx Γ Ω) ∅ root Q) K K' P c
      (.vml ρ τ_N) ∧
    Write root Q K' out ∧ Ω' = Ω.update i out ∧
    Call.Env.outOffset (d + 1) Ω ≤ i ∧ ρ ∈ L d ∧ ρ ∉ Φ d

/-- Proof-only (round m315B, T3 of `reports/bc3-wA-m312.md`): **the two shapes at which the
    tracked-free fact `Env.TrackedFree_m312A D L Φ Ω'` is not carried from the move relation**:
    (a) MEMBER FREEDOM (`Ω' = Ω`): at a state of `sim_inv` in `Γ`, the fact for a family of live,
    non-frozen lifetimes of `Γ` tracked against nothing — no exposed node of a named binding of the
    frames below the current one names a member lifetime (the `Env.TrackedFree_m312A` twin of the
    stored conjunct `outer_unexposed`, NOT stored; m308C's route (b)); read at a
    Reorg-CollapseLifetimes `α ↦ β` onto a tracked `β` (for `{α}`) and at a call body's entry at
    depth `≥ 1` (for the caller's member lifetimes);
    (b) the fold pass's outer RAISE (`Env.RaiseStepOuter_m174C`): the raised header is only a BC
    supertype of the old one and a subtype of the anchor's assigned field type
    (`Env.RelaxHeaderData`, the field re-check), so it may name a lifetime neither names; the move
    relation does not record that the pass raises to the old or the assigned arguments. -/
def Env.TFOpenAt_m315B (D : BC.DeclCtx) (Δ : TyVarCtx) (L Φ : Nat → Finset Lifetime)
    (Ω Ω' : Env) : Prop :=
  (∃ Γ : BC.LftCtx, Env.SimInvariant D Δ Γ [] Ω ∧ (∀ k, L k ⊆ Γ.live \ Γ.frozen) ∧
    (∀ k, Φ k = ∅) ∧ Ω' = Ω) ∨
  (∃ (Γ : BC.LftCtx) (i : Nat), Env.RaiseStepOuter_m174C D Δ Γ i Ω Ω' ∧
    Env.TrackedFree_m312A D L Φ Ω)

/-- Proof-only: **the open obligations of the post-phase walk** (designs R27.36 §2–§3,
    R27.37 §1–§3), indexed by the proposition each one owes; each constructor is deleted when
    proved (the `Env.P3Open` pattern). -/
inductive Env.WalkOpen (D : BC.DeclCtx) : Prop → Prop where
  /-- **R-WALKKILL, the carry** (round m139A: the carry half of the former row `walkKillCarry`,
      `reports/m138D-part-C.md` C2–C4, statement kernel-checked as `Env.WalkCarryStmt_m138D`): a
      walk step at the gate `Tr` carries the caller kill-steps (`Call.Env.KillCarry`, at the walk's
      own context `Ξ := Γ`, the only one B8 uses) of any family `L` tracked against `Φ` whose
      tracked lifetimes the gate selects (`hTr`, the tie: `a ∈ L d \ Φ d → Tr d a`). No P3-X: P3-X
      was only the old source of "no tracked borrow is crossed"; the gate's crossing fact
      (`Value.WalkCrossTracked`'s second disjunct under the tie, `Env.DrStepGated_m20w3`) gives
      the positive fact instead. Verdict: **TRUE-argued, not mechanized** — `steps`/`stepsV` per
      kind: (B) by `Env.KillStepsCarry.outerWrapAtCT` / `KillStepsCarryV.outerWrapAtCT` (direct),
      (V) a gated re-proof of `Call.Env.KillCarry.outerVml` (~150 lines), (R)/(A)/(C)/(DR) by
      `one_write` with the gate's fact (argued); `frz` by `Env.FrzCarry`; `outer` per kind
      (argued). **Open point (UNKNOWN): the `reveal` component** — at an outer anchor no node
      read at a forget-free strict prefix of the leaf path may have a hard initial lifetime in
      `L d \ Φ d` (`hcrossF` of `Env.RevealCarry.outerWrapAt_lsp`); with the tie and
      `L ⊆ Γ.frozen` this is: no crossed outer `RL(true)` has a tracked hard initial lifetime.
      The step gives only "frozen or hidden" (`Env.WalkSpineOk`); not crated, not known false at
      a reachable use. History of the former row:
      **R-WALKKILL** (round 40; replaces the old walk's `Env.PostWrapStep.killCarry_unc`,
      `Env.TrackedUncrossable.postWrapStep` and `Env.PostWrapStep.crossH_open`): a walk step
      carries the caller kill-steps (`Call.Env.KillCarry`) of a family `L` tracked against `Φ`
      under P3 (`Env.TrackedUncrossable`) at its source, and keeps P3. Verdicts:
      * the carry: TRUE-argued (medium) — kind (B) is the old step's
        `KillCarry.outerWrapAt_unc` with the crossing premises from P3
        (`TrackedUncrossable.crossed`) on loan-spine paths (`ExitWrapCarry.lean`'s `StructAlong`
        copies extended to the loan kinds), its outer forms by
        `Call.Env.OuterFormsCarry.outerWrapAt_oftCT` (the hidden crossing fact
        `Env.WrapCrossHAtCT`);
        kind (V) is `Env.OuterVmlWrite`'s carry (`Env.OuterVmlWrite.killCarry`, proved given
        the covers, round 57);
        kind (C) is (B)/(V) below raised folds (a raise changes no BC view of a caller binding);
      * P3 at the target: UNKNOWN for kind (C) — a raised inner header may put a `⊥` in a field
        type and make a borrow inside the raised fold wrap-crossable from it
        (`Value.WrapCrossableAt` reads the fold's field types); (B) and (V) write no fold
        (`Value.WrapCrossableAt.write_back` for (B), its VML twin for (V)). The design replaces
        P3 by P3D (`Env.PostWalkStep.p3D`) for this reason.
      Round m50 (worker B): P3 is P3-X here (`Env.TrackedUncrossableX`, hypothesis and
      conclusion). The carry reads P3 only at the step's crossings, which are unburied
      (`Env.CrossedUnburied`) and on folded spines, i.e. exposed, so P3-X suffices for it; the
      P3-X half has the twins `envWrite_bot_m23` (B) and `envWrite_insert_noSpine_m23` (V), and
      (C) stays UNKNOWN. Round m139A (`reports/bc3-wD-m138.md` Q6, `reports/m138D-part-C.md`
      C2–C4): split into the carry `walkCarry_m139A` (gate tied to `(L, Φ)`, no P3-X) and the
      P3-X half `walkP3X_m139A`. The former row `walkKillCarry` is deleted.
      Round m141A (W4b of `reports/bc3-wD-m140.md` §2.5): `Env.PostWalkStep` has a third disjunct,
      the ARL-LIFT step `Env.PostWalkStepAL_m140D`. This row quantifies over walk steps, so it is
      now STRONGER: it is also owed at an ARL-LIFT step. That case is ARGUED as kind (A) (the ARL
      wrap), NOT kernel-checked: the step carries the gate's crossing fact
      (`Value.WalkCrossTracked`), the wrapped node's content is kept, and the new nodes are an ARL
      (activated content, a cover) and visible shared loans (no borrow, no reservation, inside a
      folded field: not in the binding's `toBC` nor its `initLfts`). Verdict unchanged by
      argument, not by proof.
      **Round m163B: narrowed; at an ARL-LIFT step only the covers are owed.** The conclusion is
      now the `reveal` component of `Call.Env.KillCarry` at every step, and the whole carry only
      at a write step (`Env.PostWalkStepW`) or a gated DEAD-RIGHT-F step: at an ARL-LIFT step the
      other four components are proved (`Env.PostWalkStepAL_m140D.killCarry_m163B`,
      `Cleanup/WalkAL.lean`: the step is an insertion of `SL…SL(ARL(N))` over `N`, the
      kill-steps by the insertion kit with the gate's crossing fact under the tie, the outer forms
      with its hidden disjunct), and the readers go through `Env.PostWalkStep.walkCarry_m163B`.
      The AL case of the open point `reveal` is the same as kind (A)'s: the crossed nodes on the
      loan-spine path give only "frozen or hidden" (`Env.WalkSpineOk`). Verdict unchanged:
      **TRUE-argued, open point `reveal` UNKNOWN**. Round m167B (m161I's F3): the conclusion is
      the carry WITHOUT its anchor field (`Call.Env.KillCarryNA`); the anchor carry of the step
      is not owed here (it is proved at `Env.PostWalkStep.walkCarry_m163B`).
      **Round m191A: narrowed to the covers at a write or ARL-LIFT step.** At a write and at a gated
      DEAD-RIGHT-F step the four other components of `Call.Env.KillCarryNA` (`steps`, `stepsV`,
      `frz`, `outer`) are proved (`Env.PostWalkStepW.killCarry_m191A`,
      `Env.PostWalkStepDRG.killCarry_m191A`, `Cleanup/WalkCarry191.lean`: both steps rewrite a fold
      anchor whose borrows correspond and whose visible borrows stay in place, m183A's kit; the
      crossed borrows are selected by the gate through the tie, the hidden ones for the outer
      forms by its last disjunct). At a gated DEAD-RIGHT-F step the covers are proved too
      (`Env.PostWalkStepDRG.revealCarry_m191A`: `Env.FoldDeadRightAt` asks that no node on the
      step's path has a hard initial lifetime — exactly the crossing premise below — and the dead
      borrow keeps its content behind a forgettability source; via
      `Call.Env.RevealCarry.insertAt_lsp_m191A`, the generalization of
      `Env.RevealCarry.outerWrapAt_lsp` to any such leaf). The row now owes ONLY
      `Call.Env.RevealCarry` across a write step or an ARL-LIFT step; the reader is still
      `Env.PostWalkStep.walkCarry_m163B` (moved to `Cleanup/WalkCarry191.lean`). What `reveal`
      needs (round m191A, from the code): a payload query reads a node `u` below a typed container at a VISIBLE path of an
      outer binding; a visible path cannot enter the fold anchor's fields, but the query's tail
      `R` can, down the walk's path (`Env.RevealPayload`). A cover off the written path, or at or
      above the anchor (the anchor's BC view does not read its fields), is kept; a cover strictly
      inside the anchor on the walk's path above the leaf is crossed and changes, so the carry
      needs that no crossed node on a forget-free prefix of the leaf path has a hard initial
      lifetime in `L d \ Φ d` (P37 (b), `hP37b` of `Env.RevealCarry.walk`, `hcrossF` of
      `Env.RevealCarry.outerWrapAt_lsp`), and, for a node `u` below the leaf, a cover argument
      per leaf kind. The step gives only "frozen or hidden" (`Env.WalkSpineOk`/`WalkSpineOkL`)
      for those nodes, which does not exclude a tracked lifetime (at the use the tracked
      lifetimes are frozen, `L ⊆ Γ.frozen`); on a loan spine (`Value.LoanSpineAlong false`) the
      only crossed node kind with a hard initial lifetime is a reserved loan `RL(true)`. At a
      write step with a `⊥` leaf and no chain this is exactly `hcrossF` of
      `Env.RevealCarry.outerWrapAt_lsp`; beyond it, the VML leaf is a new node with a hard initial
      lifetime (`ρ`, live: its own cover is owed), the `RL(false)` leaf rewrites a hard node
      (`RL(true)`, whose cover may be itself), the ARL leaf keeps
      its content reachable forget-free below it (the covers of that content may be crossed
      nodes above the leaf), and the chains rewrite raised folded values on the path (a
      leaf-kind / chain cover argument, not written); at an ARL-LIFT step the content `N` stays
      reachable forget-free below the ARL, as for the ARL leaf. The open point is the same at W and AL steps. Verdict: **TRUE-argued, UNKNOWN** (the open point).
      **Round m239B — finding of `reports/bc3-wI-m236.md` (2, cp. 3), recorded, not repaired:
      verdict FALSE at crate KRES JOINTLY with row `Env.ProgressOpen.candidateT_m206C`; under
      investigation.** At KRES (`Tests/M236IKRESScratch.lean` in `int`: a trigger subject in the
      content of a live outer reservation `RL(true)` of a fold's field, the landed content deep
      below the `⊥` of the header's reserved-loan current) the only walk step is the `⊥` leaf below
      the reservation, produced by the open row `candidateT_m206C`; the payload of `F = {'a}`
      (the reservation is its own cover: its BC view is forgettable) holds before the step and
      fails after it (a `⊥` current is below no box promise, kernel-checked core
      `bot_not_le_box`). So the two rows cannot both hold as stated at KRES; m234I's repair (NR)
      makes `candidateT_m206C` false at its use instead. Needs design (m236I cp. 3: restate on the
      phase-entry payload, which narrows but is argued false at KRES′, or exempt the trigger).
      **Round m244B — `reports/bc3-wI-m241.md` (m241I), recorded; row NOT restated yet.** The KRES
      conflict does NOT arise at the use: at the callee body's family (`Call/ExecutionStep.lean`,
      `Φ_b 0` holds every caller-live lifetime carried by a hard head of the caller at the call)
      the reservation's lifetimes `'a`, `'b` are in `Φ_b 0`, so not tracked at depth 0
      (`kres_untracked_depth0_m241I`, kernel-checked in `int`); depth 1 does not read the caller's
      frame. So the `⊥` leaf is the right step at KRES and the carry holds across it at the family
      of the use. What is wrong is THIS ROW'S STATEMENT: **FALSE for an arbitrary family** (no
      premise ties `Φ` to the crossed nodes; kernel core `kres_payload_after_false_m241I`: after
      the leaf the payload of any `F ∋ 'a` is false in every context). The kit premise `hcrossF`
      was also asked one depth too deep; corrected in round m244B
      (`Call.Env.RevealCarry.insertAt_lsp_m191A` at `outOffset (d + 1) Ω ≤ p`). The intended
      restatement adds RES-0 at the step's source for the family of the conclusion
      (`Call.Env.ResUntracked_m241I L Φ Ω`, `Call/Frame/ResUntracked.lean`; m241's
      `WalkCarryRow_m241I`); its `⊥`-leaf, no-chain case is proved from it
      (`Env.PostWalkStepW.revealCarry_botLeaf_m241I`, `Cleanup/WalkCarry191.lean`). The
      restatement waited for an attacker pass, m245I (`reports/bc3-wI-m245.md`): **RES-0 (and
      RES-T) are FALSE at reachable states as carried premises** (crates KHR, KGB, KGX); the
      carrier is RES-L (`Call.Env.ResLanded_m245I`: a tracked live outer reservation is landed;
      RES-0 implies it; at a call entry it follows from the existing landing carry `hLand_e`,
      `Call.Env.resLanded_callEntry_m245I`), and the write step owes the clause (NL)
      (`Call.Env.WalkCrossedUnlanded_m245I`: no crossed live reservation is landed;
      `Call.Env.PostWalkStepWNL_m245I`). **The corrected row is m245I's `WalkCarryRowNL_m245I`
      (RES-L + (NL)), NOT the RES-0 form**; its `⊥`-leaf case is proved,
      `Call.Env.RevealCarry.outerWrapAt_resL_m245I`. The row is NOT restated in round m244B.
      Verdict: FALSE as stated for an arbitrary family; not known false at
      a reachable use (TRUE-argued at the families of the uses, open point `reveal` UNKNOWN for the
      non-`⊥` leaves and the chains).
      **Round m295B (`reports/bc3-wB-m295.md`): narrowed by the envelope
      `Env.WalkRevealGood_m295B` (hypothesis `hbad`, its negation).** Inside the envelope the covers
      are PROVED (`Env.revealCarry_good_m295B`): RES-L and the unburied leaf path make every
      crossed live reservation, and the de-reserved endpoint, untracked (a tracked lifetime is
      frozen, hence not hidden, so its landing is not through a hiding fold); the leaf `⊥`,
      `RL(false)` and VML are forgettability sources whose hard initial lifetime is untracked.
      The row now owes the covers only where the envelope fails: (i) RES-L fails at `Ω` for the
      family (TRUE-argued unreachable: RES-L is the per-depth landing carry L1, not yet threaded
      through `Call.OutcomeCarry`); (ii) the leaf path is buried at an outer anchor (TRUE-argued:
      the dispatch's `hnb` / `Env.WalkTrigSubj_m140D.notArb_m208A`, not a step clause yet);
      (iii) a chain step (TRUE-argued by the walk tree `Value.RaiseWrap.walkTreeF` with the same
      untracked crossing; not mechanized: the descent through a raised fold needs well-formedness
      at the thawed context); (iv) a VML leaf whose `ρ` is tracked (UNKNOWN: the frozen exemption
      of `Env.WalkLeafOk` across a return). ARL leaves and ARL-LIFT steps are inside the
      envelope (moved-path covers, `Call.Env.RevealCarry.insertWrap_lsp_m295B`).
      **Round m298B (`reports/bc3-wB-m298.md`): items (ii) and (iii) PROVED; the envelope is
      replaced by its state half.** (ii): the step relations carry the clause
      `Env.WalkPathUnburied_m298B` (the strict prefixes of the leaf path, and its endpoint unless the
      leaf is a `⊥`, unburied at an outer anchor; `Env.PostWalkStepW` and `Env.PostWalkStepAL_m140D`),
      discharged by the dispatch (`Env.WalkPathUnburied_m298B.of_siteOnTrigger`). (m295B's clause
      "the leaf path is not `BelowBotD`" was never true for a `⊥` leaf at an outer anchor: the field
      type reaches the `⊥` exactly at the leaf.) (iii): the covers across a chain are carried by the
      context-split descent through the raised folds (`Call.Value.forgettable_foldField_m298B`,
      `Call.Value.RaiseWrap.trackedCovers_m298B`, `Cleanup/WalkReveal298.lean`). So the covers are
      PROVED at every write step (any leaf, any chain) and every ARL-LIFT step under RES-L
      (`Env.PostWalkStepW.revealCarry_m298B`, `Env.PostWalkStepAL_m140D.revealCarry_m298B`), but at a
      write step whose leaf is a VML of a tracked `ρ`. **The row now owes the covers only under
      `hbad : ¬ Env.WalkResL_m298B D L Φ Ω ∨ Env.WalkVmlTracked_m298B D Δ Γ L Φ Ω Ω'`:**
      (1) RES-L fails at `Ω` for the family (or a tracked lifetime is hidden) — TRUE-argued
      unreachable at the uses (`L ⊆ Γ.frozen`, so not hidden; RES-L is the per-depth landing carry
      L1 of `reports/bc3-wB-m295.md`, not threaded through `Call.OutcomeCarry` yet — so at the use
      nothing supplies RES-L and the row is still READ at every W / ARL-LIFT step until L1 lands);
      (4) a VML leaf (direct or below raised folds) of a tracked `ρ` at a binding of the depth's
      outer frames — **UNKNOWN**: `Env.WalkLeafOk` allows a frozen `ρ` at an outer anchor, every
      tracked lifetime is frozen, and the new VML node's cover is not given by the leaf's typing
      (`N.toBC ≤ τ_N`, the wrong direction); recommended next step: an attacker crate (m295B item 4).
      Verdict of the row as stated: as before, FALSE for an arbitrary family only through (4) /
      missing RES-L; not known false at a reachable use.
      **Round m300C (`reports/bc3-wC-m300.md`): case (4) was FALSE-AT-USE** (crate KV, BC acceptance
      and values kernel-checked, `Tests/M300C{KV,Val}Scratch.lean` in `int`): a caller lifetime `'x`
      named ONLY by a caller fold header (a pending RightForget site `W<mut_loan 'x σ>`) avoided
      every hard head and every mutable-borrow view at the call, so the callee body tracked it at
      depth 0 (`'x ∉ Φ_b 0`); the End of a revealed caller-hidden lifetime in the body triggers the
      proved dispatch (`Env.progress_of_siteRA_m7w3`, visible outer anchor,
      `Env.rfRoute_outerVisible_m139A`) to write `VML('x, 'x, q, σ, [])` at that fold, whose view
      `mut_loan 'x σ` is forgettable in no context, so this row's conclusion (depth 0, `F = {'x}`)
      was false there (`kv_revealCarry_false`); nothing stored was false (the return's
      `CallerFreshFacts` at `{'x}` was carried, never consumed).
      **Round m304A (`reports/bc3-wA-m304.md`): fix C — KV is no longer a use.** The body's depth-0
      family tracks only the caller's lifetimes FRESH AT THE CALL (`Env.FreshAtCall_m304A`: no hard
      head, no mutable-borrow view, and no fold header of a named binding names it;
      `Φ_b 0 = Γ.live.filter (frozen ∨ ¬ FreshAtCall)`, `Call/ExecutionStep.lean`), and
      `CallerFreshFacts` is asked only at such sets; its one consumer (`CallPtr`, `{γ}`) discharges
      the new clause (`EvalOp.avoidsHdr_m304A`). Regression `Tests/M304AKVScratch.lean`
      (kernel-checked): at KV `'x` passed the old filter (`kv_k_avoids`, `kv_k_avoidsView`), is not
      fresh (`kv_x_notFresh`), hence in `Φ_b 0` (`kv_x_untracked`); KV's depth-0 tracked set is empty
      and the restricted carry holds across the VML step (`kv_revealCarry_restricted`). Deeper
      depths inherit the caller's own exemptions (`Φ_b (k + 1) = Φ k ∩ Γ.frozen ∪ Γ₀.frozen`), so a
      KV fold one frame further down is exempt through the intermediate call's `Φ 0`. The row's
      STATEMENT is unchanged (it quantifies over every family: still FALSE for an arbitrary family,
      e.g. KV's old one, and through missing RES-L, KRES). **What (4) owes at the uses now:** a VML
      written at an outer binding whose `ρ` is tracked at that depth: at depth 0 a lifetime fresh at
      the call (named by NO caller fold header then); at depth `k + 1` a non-frozen lifetime of the
      intermediate caller (created after the frames read there became outer: named by none of
      their headers either, all of which were valid when it was fresh), or one tracked by that
      caller at its own depth `k`. So `ρ` must have ENTERED an outer fold header after tracking
      began, which no walk step does (`Env.PostWalkCarry`: `Ω'.toBC = Ω.toBC`, headers kept): only
      (a) a give-back of a callee-built folded value into an outer loan slot (End of a revealed
      caller-hidden lifetime, as KV's `'g2`; correction of round m312A after
      `reports/bc3-wC-m308.md`: the given-back value's headers may name a TRACKED lifetime — for a
      plain call any caller lifetime named only by a borrow promise or a loan future,
      `ka_a_tracked`, `ka_k_names_a`; at a CallPtr also `γ` — but the arrival is always landed,
      not by a hiding chain, hence off the folded spines, deep below `⊥` or in activated content,
      where no VML leaf is written: `ka_belowBot`, `ka_noVml`, `ifhc_of_not_hidden`), (b) an env-wide renaming onto `ρ` (Reorg-CollapseLifetimes of
      a revealed caller-hidden lifetime into `γ`, the `{γ}` scenario of `CallPtr`), or (c) a VML whose
      `ρ` is not read off the anchor's header (correction of round m312A after
      `reports/bc3-wC-m308.md`: `Value.RaiseWrap.leafVml` DOES tie a direct leaf's `ρ` to the
      anchor's field type at its own header, which `Env.PostWalkStepW` keeps — m308C's
      `named_of_route`; only a CHAIN leaf's `ρ` is tied to an inner RAISED header alone, which a
      between-raise may introduce, `raise_new_lft`, and only `candidateT_m206C` produces chains).
      **Verdict of (4) at the uses: UNKNOWN** (no longer known false; next step: an attacker crate
      for (a)/(b) at a CallPtr `γ`, or the carried family fact "a tracked lifetime is named by no
      header of the frames read at its depth" with a step clause tying a VML's `ρ` to the anchor's
      header). (1) RES-L missing: unchanged, TRUE-argued, L1 not threaded.
      **Round m312A (`reports/bc3-wA-m312.md`): F1 in the step, F2 + RES-L in one carried fact;
      the row now owes the covers only where that fact fails at the step's source.** The carried
      fact is `Env.TrackedFree_m312A D L Φ Ω` (P3-N's twin: a node of a named binding of the frames
      read at depth `k` naming a lifetime tracked at `k` — a fold header's lifetime or type
      arguments, a live reservation's `α₀` / `β₀` — is not `Value.ExposedMB`, m308C's "unburied
      folded-spine position"); with the tracked lifetimes not hidden it gives RES-L
      (`Env.TrackedFree_m312A.walkResL_m312A`) and, with the step's new clause
      `Env.WalkNamed_m312A` (F1: a VML leaf's `ρ` is hidden or named at an exposed strict prefix of
      the leaf path; a chain names nothing new at an exposed position), excludes case (4) (m308C's
      `case4_closed` on the step's own decomposition): the covers are PROVED at every W step
      (`Env.PostWalkStepW.revealCarry_m312A`) and ARL-LIFT step under it
      (`Cleanup/WalkFree312.lean`). The fact is carried along the walk
      (`Env.PostWalkStep.trackedFree_m312A`, `Env.TrackedFree_m312A.postWalk_m312A`) and from the
      End's entry to the walk's start (`Env.TrackedFree_m312A.walkStart_m312A`,
      `Call/Frame/TrackedFreeEnd312.lean`, through the existing row
      `Env.P3DTransportOpen.outerSlotRobust` at an arrival, as P3-N). **What the row owes now
      (`hbad`): the covers at a W / ARL-LIFT step whose source lacks the fact (or a tracked
      lifetime is hidden).** At the uses tracked lifetimes are frozen, hence not hidden; the fact
      itself is not yet threaded to the End's entry through `Call.OutcomeCarry` (the exit pass,
      the statement producers and the call entry / return; at a collapse onto a tracked lifetime
      and at the entry's depth ≥ 1 member lifetimes it needs the header freedom of member
      lifetimes at the outer frames, m308C's route (b), argued only). Verdict: TRUE-argued at the
      uses (the fact is what F2/L1 supply), not mechanized; as stated, FALSE for an arbitrary
      family as before.
      **Round m315B (`reports/bc3-wB-m315.md`): the row is moved off the walk to the shapes where
      the fact is not carried (T3).** The fact is threaded through `Call.OutcomeCarry` /
      `Call.PreparedReorgFrameResult` (their X half takes it at the source and returns it at the
      target), every statement producer, the exit pass (the step contract
      `Env.ExitLiveStepCarryE_m115I`), the call entry and the return; B8 supplies it at every walk
      state (`walkStart_m312A`, `postWalk_m312A`), so the reader `Env.PostWalkStep.walkCarry_m163B`
      TAKES it and no longer reads this row. What the row owes now is the fact itself at the two
      shapes of `Env.TFOpenAt_m315B`: (a) member freedom at a `sim_inv` state (read at a
      Reorg-CollapseLifetimes onto a tracked lifetime and at the body's entry at depth `≥ 1`:
      `reports/bc3-wA-m312.md` cp. 3 item 3, m308C's route (b)); (b) a fold-pass outer RAISE (the
      move relation does not record the raised arguments). Verdict: (a) **UNKNOWN**
      (TRUE-argued at reachable states by m308C's route (b), not mechanized; as stated, at an
      arbitrary state of `sim_inv`, not implied: `outer_frozen` / `hidden_wf` read only the BC
      views, which do not see nested headers); (b) **UNKNOWN** (argued: the pass raises to the old
      or the assigned arguments, which an exposed anchor's tracked-free header does not make
      tracked; the move does not record it — the same gap class as m311I's R4). -/
  | walkCarry_m139A {Δ : TyVarCtx} {L Φ : Nat → Finset Lifetime} {Ω Ω' : Env}
      (h : Env.TFOpenAt_m315B D Δ L Φ Ω Ω') :
      Env.WalkOpen D (Env.TrackedFree_m312A D L Φ Ω')

/-- Proof-only (round m132D, `reports/bc3-wI-m130.md` plan R1, part D checkpoints D2/D4):
    **the parked obligations of the P3D transports along the post-phase walk**, the four former rows
    of `Env.WalkOpen` reached only through B8's P3DK / P3DNext thread (`raiseSubjectAbs`,
    `raiseBorrowAbs`, `raiseSubjectPromiseAbs`, used only by `Env.P3DNext.chain_m3w3`;
    `leafInSiteDeadRight`, used only by `Env.WalkOpen.chainInPendingSite_m3w3` /
    `leafInPendingSite_m2w3`, themselves used only by the `Env.P3DNext` transports). The thread fed
    only a component of `Env.ProgressPremises` no proved lemma read and is cut in B8; the
    `Env.P3DNext` transports (`Cleanup/PostWalkP3D.lean`) are kept as a library taking this
    structure as an explicit hypothesis. Nothing reached from the top-level theorem takes it. -/
structure Env.WalkParked_m132D (D : BC.DeclCtx) : Prop where
  /-- **R-RAISE, landing half of a chain at its written node, reduced to ABS′** (round m3, w3;
      round m5, Route B): a chain in an outer frame (`Env.PostWalkStepCAt`, raised node `x` at
      `W`) and a subject of the new value at or below `W`, not tracked out (`α₀ ∉ Φ k`): landed,
      or ABS′'s hypotheses hold for it at a typing anchor above it (`Value.AbsAt`). Verdict
      (round m132D, per `reports/m130I-part-D.md` D4): **UNKNOWN** — the former "TRUE-argued
      (medium)" is not supported: the statement is mis-stated (`Γh` is free while `Value.AbsAt`
      asks typing and liveness at `Γh`; `Value.AbsAt` needs a hard loan but the subject may be
      soft; `L` is unused), and `hup` / the subject shape are R-RAISE's design claim, not derived.
      Parked in round m132D (former row `Env.WalkOpen.raiseSubjectAbs`). -/
  raiseSubjectAbs : ∀ {Δ : TyVarCtx} {Γ : BC.LftCtx} {Tr : Nat → Lifetime → Prop} {Ω : Env}
      {i : Nat} {root out u x : Value} {W : PathElems},
      Env.PostWalkStepCAt D Δ Γ Tr Ω i root out W u x → Env.SimInvariantCore D Δ Γ Ω →
      (Ω.update i out).outFrames ≠ Ω.outFrames → ∀ {Γh : BC.LftCtx}
      {L Φ : Nat → Finset Lifetime}, Env.P3DNext D Δ Γh L Φ Ω →
      (∀ k a, a ∈ Γ.frozen → a ∈ Φ k) → ∀ {k : Nat} {P : PathElems} {α₀ : Lifetime},
      W <+: P → out.LandSubjectAt P α₀ → α₀ ∉ Φ k →
      out.LandedAt D Ω P α₀ ∨ Value.AbsAt D Δ Γh out P α₀
  /-- **R-RAISE, promise half, an exposed borrow at or below the written node, reduced to ABS′**
      (round m3, w3; round m5, Route B): a mutable borrow of the new value at `S` below the chain's
      raised node, exposed, with a subject at `X` of its content `w'`: promise-landed, or ABS′'s
      hypotheses hold for the subject at a typing anchor of the content. Verdict (round m132D):
      **UNKNOWN** (same defects as `raiseSubjectAbs`). Parked in round m132D (former row
      `Env.WalkOpen.raiseBorrowAbs`). -/
  raiseBorrowAbs : ∀ {Δ : TyVarCtx} {Γ : BC.LftCtx} {Tr : Nat → Lifetime → Prop} {Ω : Env}
      {i : Nat} {root out u x : Value} {W : PathElems},
      Env.PostWalkStepCAt D Δ Γ Tr Ω i root out W u x → Env.SimInvariantCore D Δ Γ Ω →
      (Ω.update i out).outFrames ≠ Ω.outFrames → ∀ {Γh : BC.LftCtx}
      {L Φ : Nat → Finset Lifetime}, Env.P3DNext D Δ Γh L Φ Ω →
      (∀ k a, a ∈ Γ.frozen → a ∈ Φ k) → ∀ {k : Nat} {S X : PathElems} {ℓ : LoanId}
      {α₀ a : Lifetime} {α : Option Lifetime} {τ_p_0 τ_p : BC.Ty} {w' : Value},
      W <+: S → Read out S (.mutBorrow ℓ α₀ α τ_p_0 τ_p w') → out.ExposedMB D S →
      w'.LandSubjectAt X a → a ∉ Φ k →
      Value.PromiseLanded D Ω out S w' τ_p X a ∨ Value.AbsAt D Δ Γh w' X a
  /-- **R-RAISE, promise half, a subject at or below the written node in an outer borrow's
      content, reduced to ABS′** (round m3, w3; round m5, Route B): the chain's raised node lies
      in the content `w` of an exposed mutable borrow at `S` (`W = S ++ deref :: Y`); a subject at
      `Y ++ T` of the new content: promise-landed or below a pending site, or (`T = []`) the old
      content's subject with its promise landing carried, or ABS′'s hypotheses at an anchor of the
      new content. Verdict (round m132D): **UNKNOWN** (same defects as `raiseSubjectAbs`). Parked
      in round m132D (former row `Env.WalkOpen.raiseSubjectPromiseAbs`). -/
  raiseSubjectPromiseAbs : ∀ {Δ : TyVarCtx} {Γ : BC.LftCtx} {Tr : Nat → Lifetime → Prop}
      {Ω : Env} {i : Nat} {root out u x : Value} {W : PathElems},
      Env.PostWalkStepCAt D Δ Γ Tr Ω i root out W u x → Env.SimInvariantCore D Δ Γ Ω →
      (Ω.update i out).outFrames ≠ Ω.outFrames → ∀ {Γh : BC.LftCtx}
      {L Φ : Nat → Finset Lifetime}, Env.P3DNext D Δ Γh L Φ Ω →
      (∀ k a, a ∈ Γ.frozen → a ∈ Φ k) → ∀ {k : Nat} {S Y T : PathElems} {ℓ : LoanId}
      {α₀ a : Lifetime} {α : Option Lifetime} {τ_p_0 τ_p : BC.Ty} {w w' : Value},
      W = S ++ .deref :: Y → Read out S (.mutBorrow ℓ α₀ α τ_p_0 τ_p w') → out.ExposedMB D S →
      Write w Y x w' → Read w Y u → w'.LandSubjectAt (Y ++ T) a → a ∉ Φ k →
      ((Value.PromiseLanded D Ω out S w' τ_p (Y ++ T) a ∨
          Value.BelowPendingSite D Δ Γh out (S ++ .deref :: (Y ++ T))) ∨
        (T = [] ∧ w.LandSubjectAt Y a ∧
          (Value.PromiseLanded D Ω root S w τ_p Y a → Value.PromiseLanded D Ω out S w' τ_p Y a))) ∨
        Value.AbsAt D Δ Γh w' (Y ++ T) a
  /-- **R-SITEKEEP at a Dead-Right site** (round m2, w3; the single residue of R-SITEKEEP since
      round m5): a walk leaf (⊥, VML, de-reservation, ARL), a chain's raised node or a
      DEAD-RIGHT-F step's dead borrow written strictly inside the node of a pending Dead-Right site
      (`Value.SiteDR`), the site's node strictly inside the field of the step's anchor `Q_K`
      (`hnK`), keeps a pending site above the position. RightForget and activation sites are kept
      by the walk order, dead-borrow-type sites and Dead-Right sites at or above the anchor by
      round m3's transports. Verdict: **UNKNOWN** — the Dead-Right merge residues are open,
      `reports/bc3-inv-deadright.md`. Parked in round m132D (former row
      `Env.WalkOpen.leafInSiteDeadRight`). -/
  leafInSiteDeadRight : ∀ {Δ : TyVarCtx} {Γ : BC.LftCtx} {Tr : Nat → Lifetime → Prop} {Ω : Env}
      {i : Nat} {b : BC.Binder} {root out x v : Value} {τ : BC.Ty} {Q₀ Q₁ R Z : PathElems},
      (((Env.PostWalkStepB D Δ Γ Tr Ω (Ω.update i out) ∨
        Env.PostWalkStepV D Δ Γ Tr Ω (Ω.update i out) ∨
        Env.PostWalkStepR D Δ Γ Tr Ω (Ω.update i out) ∨
        Env.PostWalkStepA D Δ Γ Tr Ω (Ω.update i out)) ∨
        ∃ u, Env.PostWalkStepCAt D Δ Γ Tr Ω i root out (Q₀ ++ Q₁ ++ Z) u x) ∨
        Env.PostWalkStepDR D Δ Γ Ω (Ω.update i out)) →
      (Ω.update i out).outFrames ≠ Ω.outFrames → ∀ {Γh : BC.LftCtx},
      Ω.bindings[i]? = some (b, root) → Write root (Q₀ ++ Q₁ ++ Z) x out → Z ≠ [] →
      root.TypeAnchor D Q₀ v τ → Value.SiteDR D Δ Γh v τ Q₁ →
      ∀ {Q_K P' : PathElems} {k' : Nat} {T' : String} {n' : Nat} {hd' : Option AdtHeader}
        {τs' : List BC.Ty} {vs' : List Value} {ηs' : List Lifetime} {ζ' : Option Lifetime}
        {φ' : Bool}, Q₀ ++ Q₁ ++ Z = Q_K ++ .field k' :: P' →
      Read root Q_K (.adt T' n' false hd' τs' vs' ηs' ζ' φ') → ¬ Q₀ ++ Q₁ <+: Q_K →
      Value.BelowPendingSite D Δ Γh out (Q₀ ++ Q₁ ++ R)

/-- TODO(selfref): **the open obligations of the post-phase walk** (`Env.WalkOpen`), the single
    open proof of the walk package. Verdicts per constructor: `walkP3DRest` (split round m3)
    TRUE-argued, medium; `exitWrapArm` (R-EXITWRAP, TRUE-argued under P3D and the carry levels,
    unreachable) deleted in round m83I with the End-exit P3D threading
    (`reports/bc3-wI-m80.md` §5); `walkKillCarry`: the carry TRUE-argued, the P3 half UNKNOWN
    for chains; round 45 (F6″): `raiseLanded` (R-RAISE) TRUE-argued;
    round 48: `walkArlCross` TRUE-argued; round 53: `actCrossedEntry` (KC-R3) TRUE-argued (round m9:
    deleted, FALSE as stated, `reports/bc3-w4-m9.md` §5 F3, unused);
    round 59 (K11″ K-WALK): the walk carries `Env.P3DNext` (`walkP3DRest`, `walkLeafNext`,
    `walkArlCross` restated), R-NF's `rightLayerChain` deleted (it only fed TU-D, no use;
    `reports/bc3-atk-k11c.md` C10); round m1: `walkP3DRest` narrowed to outer frames,
    `walkLeafNext` and `walkArlCross` deleted (the leaves keep `Env.P3DNext`,
    `Env.TrackedCrossPromiseNext.leaf_m1w3` and `Env.OuterLoansLandedDNext.leaf_m1w3`), up to the
    new `leafInPendingSite`; round m2: `leafInPendingSite` split by site class and leaf kind into
    `leafInSiteRF`, `leafInSiteAct` (TRUE-argued), `leafInSiteArlDeres` (UNKNOWN) and
    `leafInSiteDeadRight` (UNKNOWN, `reports/bc3-inv-deadright.md`), reassembled by
    `Env.WalkOpen.leafInPendingSite_m2w3`; round m3: `walkP3DRest` split
    (`Env.P3DNext.chain_m3w3` proves the subjects off the chain's written node) into
    `raiseSubjectLanded`, `raiseBorrowPromise`, `raiseSubjectPromise` (R-RAISE / ABS′, TRUE-argued,
    medium) and `chainInPendingSite` (UNKNOWN); the unused `raiseLanded` (R-RAISE on the Next form,
    subsumed by `raiseSubjectLanded`) deleted; round m5 (Route A′, walk order
    `Env.WalkNoSiteAbove`): `leafInSiteRF`, `leafInSiteAct`, `leafInSiteArlDeres` deleted and
    `chainInPendingSite` merged into `leafInSiteDeadRight` (UNKNOWN), the single R-SITEKEEP
    residue; round m5 (Route B): `raiseSubjectLanded`, `raiseBorrowPromise`,
    `raiseSubjectPromise` reduced to ABS′'s hypotheses (`raiseSubjectAbs`, `raiseBorrowAbs`,
    `raiseSubjectPromiseAbs`, TRUE-argued, medium) and the site at the subject's own node
    (`raiseSiteAtSubject`, `raiseSiteAtSubjectPromise`, UNKNOWN); round m6: `Value.BelowPendingSite`
    widened to "at or below", the two `raiseSiteAtSubject*` deleted; round m8: the realization
    of a site by a write at its own node is the step's premise `Env.WalkRealizeOk` (its
    residues `realizeAtSiteLanded`, `realizeAtSitePromise` deleted); round m19: `deadRightCross`
    narrowed to bad headers (`Value.DrCrossGood_m19w3`); round m20: deleted, the walk's
    DEAD-RIGHT-F is gated (`Env.PostWalkStepDRG`, option (A)) and its ungated dispatch is
    `Env.ProgressOpen.deadRightUngated`; round m17: `deadRightCarry`
    reduced to the crossing fact `deadRightCross` (verdict revised to UNKNOWN), `deadRightP3D`
    deleted (`Env.P3DNext.deadRight_m17w3`, the DR step under the walk order) up to
    `leafInSiteDeadRight`, widened to DEAD-RIGHT-F steps. Round m132D
    (`reports/bc3-wI-m130.md` plan R1): B8's P3DK / P3DNext thread is cut (no proved consumer);
    `raiseSubjectAbs`, `raiseBorrowAbs`, `raiseSubjectPromiseAbs` (verdict corrected to UNKNOWN)
    and `leafInSiteDeadRight` (UNKNOWN), reached only through it, are deleted and parked as the
    fields of `Env.WalkParked_m132D`; `walkKillCarry` is the single row left. Round m139A
    (`reports/bc3-wD-m138.md` Q6): `walkKillCarry` split into `walkCarry_m139A` (TRUE-argued,
    open point `reveal`, UNKNOWN) and `walkP3X_m139A` (chains: false bare, UNKNOWN at use).
    Round m273A: `walkP3X_m139A` deleted (its single reader, B8, reads P3-X off the P3-N carry
    along the walk, `Env.PostWalkStep.tuN_m252B`). -/
theorem Env.WalkOpen.residue_TODO {D : BC.DeclCtx} {p : Prop} (h : Env.WalkOpen D p) : p := by
  sorry

/-- Proof-only (round m13, w3): **a value from which LLBCα subtyping can reach an activated
    reserved loan whose region is `a`**: that loan itself, or a node whose subtyping can pass
    to the target through its only child (the Left rules and the congruences of activated
    nodes, fake, shared and virtual loans). -/
inductive Value.ArlLiveSrc (a : Lifetime) : Value → Prop
  | arl {τ_p τ_c τ_f : BC.Ty} {β : Option Lifetime} {v : Value} :
      Value.ArlLiveSrc a (.activatedResLoan (some a) τ_p τ_c β τ_f v)
  | arlIn {α β : Option Lifetime} {τ_p τ_c τ_f : BC.Ty} {v : Value} :
      Value.ArlLiveSrc a v → Value.ArlLiveSrc a (.activatedResLoan α τ_p τ_c β τ_f v)
  | arbIn {α β : Option Lifetime} {τ_p τ_f : BC.Ty} {v : Value} :
      Value.ArlLiveSrc a v → Value.ArlLiveSrc a (.activatedResBorrow α τ_p β τ_f v)
  | fake {α : Option Lifetime} {v : Value} :
      Value.ArlLiveSrc a v → Value.ArlLiveSrc a (.fakeMutLoan α v)
  | shr {vis : Bool} {ℓ : LoanId} {α : Option Lifetime} {v : Value} :
      Value.ArlLiveSrc a v → Value.ArlLiveSrc a (.shrLoan vis ℓ α v)
  | vml {α₀ α : Lifetime} {v : Value} {τ_f : BC.Ty} {τs : List BC.Ty} :
      Value.ArlLiveSrc a v → Value.ArlLiveSrc a (.virtualMutLoan α₀ α v τ_f τs)

/-- **An activated reserved loan of a live region is reached only from its own sources**
    (round m13, w3, kernel-checked inversion): the rules introducing an ARL target —
    Subtype-ActivatedReservedLoan and its Right variant — ask its region dead. -/
theorem Subtype.arlLiveSrc_back_m13w3 {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : BC.LftCtx}
    {Α : BC.LftSet} {Λ : Finset LoanId} {v w : Value} (h : Subtype D Δ Γ Α Λ v w)
    {a : Lifetime} (ha : a ∈ Γ.live) (hw : Value.ArlLiveSrc a w) : Value.ArlLiveSrc a v := by
  induction h with
  | refl he => subst he; exact hw
  | transRule _ _ ih₁ ih₂ => exact ih₁ (ih₂ hw)
  | activatedResLoan hv hv' _ hd _ _ ih =>
      subst hv hv'
      cases hw with
      | arl => cases hd with
        | dead he hn => cases he; exact absurd ha hn
        | emptyDead he => cases he
      | arlIn h => exact .arlIn (ih h)
  | activatedResLoanRight hv' hd _ _ _ =>
      subst hv'
      cases hw with
      | arl => cases hd with
        | dead he hn => cases he; exact absurd ha hn
        | emptyDead he => cases he
      | arlIn h => exact h
  | activatedResLoanLeft hv _ _ _ _ ih => subst hv; exact .arlIn (ih hw)
  | activatedResBorrowLeft hv _ _ _ ih => subst hv; exact .arbIn (ih hw)
  | activatedResBorrow hv hv' _ _ _ ih =>
      subst hv hv'
      cases hw with
      | arbIn h => exact .arbIn (ih h)
  | activatedResBorrowRight hv' _ =>
      subst hv'
      cases hw with
      | arbIn h => exact h
  | fakeMutLoanDeadLeft hv _ _ ih => subst hv; exact .fake (ih hw)
  | shrLoanDeadLeft hv _ _ ih => subst hv; exact .shr (ih hw)
  | fakeMutLoan hv hv' _ _ ih => subst hv hv'; cases hw with | fake h => exact .fake (ih h)
  | shrLoan hv hv' _ _ _ ih => subst hv hv'; cases hw with | shr h => exact .shr (ih h)
  | virtualMutLoan hv hv' _ _ _ _ _ _ ih =>
      subst hv hv'; cases hw with | vml h => exact .vml (ih h)
  | fakeMutLoanRight hv hv' _ ih => subst hv hv'; cases hw with | fake h => exact ih h
  | shrLoanRight hv hv' _ _ _ _ ih => subst hv hv'; cases hw with | shr h => exact ih h
  | virtualMutLoanRight hv hv' _ _ _ _ _ ih =>
      subst hv hv'; cases hw with | vml h => exact ih h
  | @virtualMutLoanDeadLeft _ _ _ _ _ _ _ τ_f τ_s vl hv _ hlen h0 hn _ _ ih =>
      subst hv
      have key : ∀ m j (hj : j < vl.length), j + m = (τ_f :: τ_s).length →
          Value.ArlLiveSrc a vl[j] := by
        intro m
        induction m with
        | zero =>
            intro j hj hjm
            simp only [Nat.add_zero] at hjm
            subst hjm
            rw [hn]
            exact hw
        | succ m ihm =>
            intro j hj hjm
            exact ih j (by omega) (ihm (j + 1) (by omega) (by omega))
      have h0' := key (τ_f :: τ_s).length 0 (by rw [hlen]; omega) (by simp)
      rw [h0] at h0'
      exact .vml h0'
  | _ =>
      first
        | (subst_vars; cases hw)

/-- A holder of a live reservation is no such source. -/
theorem Value.HoldsLiveResW.not_arlLiveSrc_m13w3 {a : Lifetime} :
    ∀ {N : Value}, N.HoldsLiveResW → ¬ Value.ArlLiveSrc a N
  | .resLoan true .., _, h => by cases h
  | .shrLoan _ _ _ m, hN, h => by
      cases h with
      | shr h' => exact Value.HoldsLiveResW.not_arlLiveSrc_m13w3 (N := m) hN h'
  | .fakeMutLoan _ m, hN, h => by
      cases h with
      | fake h' => exact Value.HoldsLiveResW.not_arlLiveSrc_m13w3 (N := m) hN h'
  | .ifThenElse _ _ m _ _, _, h => by cases h

/-- **No holder of a live reservation is below an ARL of a live region** (round m13: the ARL
    leaf was unsatisfiable under `LftLiveOpt α'`, `reports/bc3-w3-m12.md` §2). -/
theorem Subtype.not_arl_live_m13w3 {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : BC.LftCtx} {Α : BC.LftSet}
    {Λ : Finset LoanId} {N : Value} {α' β' : Option Lifetime} {τ_p' τ_c' X : BC.Ty}
    (hN : N.HoldsLiveResW) (hlv : BC.LftLiveOpt Γ α')
    (hsub : Subtype D Δ Γ Α Λ N (.activatedResLoan α' τ_p' τ_c' β' X N)) : False := by
  cases α' with
  | none => exact hlv
  | some a => exact hN.not_arlLiveSrc_m13w3 (hsub.arlLiveSrc_back_m13w3 hlv .arl)

/-- The raised node of a raise is a folded value. -/
theorem Value.RaiseWrap.isAdt_m8w3 {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : BC.LftCtx}
    {Α : BC.LftSet} {K K' : Value} {P : PathElems} {c : Value} {lf : Value.WrapLeaf}
    (h : Value.RaiseWrap D Δ Γ Α K K' P c lf) :
    ∃ (T : String) (n : Nat) (hd : Option AdtHeader) (τs : List BC.Ty) (vs : List Value)
      (ηs : List Lifetime) (ζ : Option Lifetime) (φ : Bool),
      K' = .adt T n false hd τs vs ηs ζ φ := by
  cases h with
  | leafBot => exact ⟨_, _, _, _, _, _, _, _, rfl⟩
  | leafVml => exact ⟨_, _, _, _, _, _, _, _, rfl⟩
  | leafRes => exact ⟨_, _, _, _, _, _, _, _, rfl⟩
  | leafArl => exact ⟨_, _, _, _, _, _, _, _, rfl⟩
  | step => exact ⟨_, _, _, _, _, _, _, _, rfl⟩

/-- **A walk step whose wrapped node holds an open mutable borrow decreases the measure**
    (`Value.RaiseWrap.openMbCount_lt`; the anchor is reached along a folded spine, off a `⊥` and
    off a VML). -/
theorem Env.walkWrite_openMbCount_lt {Ω : Env} {i : Nat} {x : String} {root out K K' : Value}
    {Q : PathElems} (hget : Ω.bindings[i]? = some (.named x, root)) (hQ : root.FoldedSpineAlong Q)
    (hrK : Read root Q K) (hwK : Write root Q K' out) (hlt : K'.openMbCount < K.openMbCount) :
    (Ω.update i out).openMbCount < Ω.openMbCount := by
  have h1 := hwK.openMbCount_add hrK (Value.FoldedSpineAlong.var_bot_not_mem hQ).2 hQ.noVml
  exact Env.openMbCount_update_lt hget (by omega)

end BorrowCheck.LLBCA

end
