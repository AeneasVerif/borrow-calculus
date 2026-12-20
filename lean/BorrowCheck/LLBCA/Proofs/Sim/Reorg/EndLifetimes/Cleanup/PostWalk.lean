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
public import BorrowCheck.LLBCA.Proofs.Sim.Reorg.EndLifetimes.SlrStep453
public import BorrowCheck.LLBCA.Proofs.Sim.Reorg.EndLifetimes.LeafRel561
public import BorrowCheck.LLBCA.Proofs.Sim.Reorg.EndLifetimes.Cleanup.PostWalkFFDef605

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

/-- Proof-only (round m620A, `reports/bc3-wA-m620.md`; design `reports/bc3-wI-m614.md` RC-W,
    `reports/bc3-wC-m616.md` C1–C4): **RC-W, the seventh kind of the post-phase walk** — the post-walk
    retarget cascade. At the opaque pin child `e` (content `c`) of a node `X` read at a VISIBLE
    position `Q` of the CURRENT-frame named binding `i`, the content is re-realized exactly against
    its component and, top-down, every opaque node of the result (`M614I.run_all`); the new content
    `c'` is written at `Q ++ [e]`, keeping `X`'s BC view. The step states the facts its run proves:
    the walk carry (`Env.PostWalkCarry`, the pre-wrap FKS checked at the END of the run,
    `M614I.fks_end`), the End-exit kit's rest and F‴ₕ kept, the reserved borrows' initial lifetimes
    kept, and, at every pin-path subject of the new content with a hidden unprotected initial lifetime
    off the folds hiding its chain, a view that is not hidden and (R) (`M614I.subj_end`); the
    current frame's anchor form (part `mb` of the peeled per-root form, `Value.AnchMBP_m207B`,
    stated here unfolded, at `Γ.live ∪ prot(Γ, Ω)`) is kept. Round m625A (`reports/bc3-wA-m625.md`):
    with the anchor form weakened to "`α₀` in the set OR view `none`" (ANCH-N, m622I's form A,
    vetted by `reports/bc3-wC-m624.md`), the run keeps it at a VISIBLE activated reserved loan
    container too (a re-derived borrow with a hidden unprotected `α₀` has the view `none`,
    `M625A.anch_arl`), so RC-W is the SEVENTH disjunct of `Env.PostWalkStep`. -/
def Env.PostWalkStepRC_m620A (D : BC.DeclCtx) (Δ : TyVarCtx) (Γ : BC.LftCtx) (Ω Ω' : Env) :
    Prop :=
  ∃ (i : Nat) (x : String) (root out X c c' : Value) (Q : PathElems) (e : PathElem),
    Ω.bindings[i]? = some (.named x, root) ∧ i < Ω.curFrame.bindings.length ∧
    root.VisibleAlong Q ∧ Read root Q X ∧ X.pinChildAt e = some c ∧
    (∀ e', X.visibleChildAt e' = none) ∧ (∀ e', (X.setChildTuD e c').visibleChildAt e' = none) ∧
    root.PinAlong (Q ++ [e]) ∧ Write root (Q ++ [e]) c' out ∧
    (X.setChildTuD e c').toBC = X.toBC ∧
    Env.PostWalkCarry D Δ Γ Ω Ω' ∧
    (Env.ExitKitRest D Δ Γ Ω → Env.ExitKitRest D Δ Γ Ω') ∧
    (Env.FksViewHidUnprot_m112D D Δ Γ Ω → Env.FksViewHidUnprot_m112D D Δ Γ Ω') ∧
    (∀ H : List Lifetime, root.RbEqOn H → out.RbEqOn H) ∧
    (∀ (S : PathElems) (ℓ : LoanId) (β₀ : Lifetime) (β : Option Lifetime) (σ_p_0 σ_p : BC.Ty)
      (u : Value), c'.PinAlong S → Read c' S (.mutBorrow ℓ β₀ β σ_p_0 σ_p u) →
      β₀ ∈ Ω'.hidden.toFinset \ Env.prot Γ Ω' →
      ¬ Ω'.InsideFoldedHidingChain ⟨i, Q ++ e :: S⟩ β₀ →
      (∀ b, β = some b → b ∉ Ω'.hidden) ∧ HasType D Δ (Env.hctx Γ Ω') ∅ u σ_p) ∧
    ((∀ (Q₁ : PathElems) (a : Option Lifetime) (τ_p₁ τ_c₁ : BC.Ty) (β : Option Lifetime)
        (τ_f : BC.Ty) (γ : Option Lifetime) (v : Value) (R : PathElems) (ℓ : LoanId)
        (α₀ : Lifetime) (α : Option Lifetime) (τ_p_0 τ_p : BC.Ty) (w : Value),
        root.peelW_m155I.VisibleAlong Q₁ →
        Read root.peelW_m155I Q₁ (.activatedResLoan a τ_p₁ τ_c₁ β τ_f (.fakeMutLoan γ v)) →
        v.StructAlong R → Read v R (.mutBorrow ℓ α₀ α τ_p_0 τ_p w) →
        α₀ ∈ Γ.live ∪ Env.prot Γ Ω ∨ α = none) →
      ∀ (Q₁ : PathElems) (a : Option Lifetime) (τ_p₁ τ_c₁ : BC.Ty) (β : Option Lifetime)
        (τ_f : BC.Ty) (γ : Option Lifetime) (v : Value) (R : PathElems) (ℓ : LoanId)
        (α₀ : Lifetime) (α : Option Lifetime) (τ_p_0 τ_p : BC.Ty) (w : Value),
        out.peelW_m155I.VisibleAlong Q₁ →
        Read out.peelW_m155I Q₁ (.activatedResLoan a τ_p₁ τ_c₁ β τ_f (.fakeMutLoan γ v)) →
        v.StructAlong R → Read v R (.mutBorrow ℓ α₀ α τ_p_0 τ_p w) →
        α₀ ∈ Γ.live ∪ Env.prot Γ Ω ∨ α = none) ∧
    Ω' = Ω.update i out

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
    `Env.TrackedFree_m312A` and the covers carry. Round m364A (round I1 of way I,
    `reports/bc3-wI-m357.md` cp. 4, `reports/bc3-wC-m358.md`): one more LAST conjunct, **the
    step's binding is in the current frame** (`i < Ω.curFrame.bindings.length`): the dispatch
    `Env.postWalk_progress_m7w3` refutes every trigger at an outer binding
    (`Env.WalkTrigSubj_m140D.outer_false_m358C`, from `outer_mb_syn` at the walk's state — round
    m366A: proved, `Env.OuterMbSyn_m353I.walkState_m366A` — and the slot burial, round m374A:
    proved, `Env.OuterSlotSubjBuried_m355C.walkState_m374A`, the row
    `Env.WalkOpen.slotBuried_m366A` deleted), so
    every producer steps at a current-frame site; the walk reader
    `Env.PostWalkStep.walkCarry_m163B` then keeps the outer frames by
    `Call.Env.KillCarry.of_outFrames_eq`, with no `Env.TrackedFree_m312A`. -/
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
    Write root Q (.adt T n false (some (αs, θ₀)) τs vs' ηs ζ φ) out ∧ Ω' = Ω.update i out ∧
    i < Ω.curFrame.bindings.length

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
      (α₀ ∈ Ω.hidden ∧ α₀ ∈ Env.frz Γ Ω) ∨
      ∃ a, α = some a ∧ a ∈ Ω.hidden ∧ a ∈ Env.frz Γ Ω)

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
    body); same mechanism and cost as round m294A. Round m391A (R-G, G-SEM of
    `reports/bc3-wI-m390.md` cp. 3): the gate's conclusion is the crossing fact ITSELF (the new
    content `w'` typed at the promise wherever the old one was, as the W kind asks), no longer the
    syntactic good case `Value.DrCrossGood_m19w3` at the field type (its `.hasType` was the only
    use). The syntactic form quantified over EVERY decomposition of the write, including one at an
    enclosing fold whose path crosses a nested FOLDED value, where the good case is false
    (`StructAlong` stops at a fold) although the crossing is harmless: crate KD3X-N (m390I cp. 2),
    where the row `deadRightUngated` was FALSE at a use. Round m440B (G-LS of
    `reports/bc3-wI-m390.md` cp. 3, with G-IFHC of `Env.WalkGate`): the decompositions are the
    loan-spine ones (`vs[k].LoanSpineAlong false P`, the only ones `Env.FoldDeadRightAt` produces
    and every consumer reads), so a decomposition never crosses a nested FOLDED value and the
    crossings it selects are the step's own (`Env.drCrossFail_m440B`). -/
def Env.DrStepGated_m20w3 (D : BC.DeclCtx) (Δ : TyVarCtx) (Γ : BC.LftCtx)
    (Tr : Nat → Lifetime → Prop) (Ω : Env) (i : Nat) (Ω' : Env) : Prop :=
  ∀ (x : String) (root out : Value) (Q : PathElems) (T : String) (n : Nat)
    (αs : List (Option Lifetime)) (θ₀ : BC.Ty) (τs : List BC.Ty) (vs : List Value)
    (ηs : List Lifetime) (φ : Bool) (k : Nat) (hk : k < vs.length) (P : PathElems)
    (f' C nd : Value),
    Ω.bindings[i]? = some (.named x, root) →
    Read root Q (.adt T n false (some (αs, θ₀)) τs vs ηs none φ) →
    Write root Q (.adt T n false (some (αs, θ₀)) τs (vs.set k f') ηs none φ) out →
    Ω' = Ω.update i out → Read vs[k] P C → Write vs[k] P nd f' → vs[k].LoanSpineAlong false P →
    ∀ (P₁ P₂ : PathElems) (ℓ : LoanId) (α₀ : Lifetime) (α : Option Lifetime)
      (τ_p_0 τ_p : BC.Ty) (w w' : Value), P = P₁ ++ .deref :: P₂ →
      Read vs[k] P₁ (.mutBorrow ℓ α₀ α τ_p_0 τ_p w) →
      Read f' P₁ (.mutBorrow ℓ α₀ α τ_p_0 τ_p w') →
      (Env.WalkGate D Γ Tr Ω i root Q α₀ α ∨ Env.DrMemberSel_m294A Γ Ω i α₀ α) →
      ∀ G : BC.LftCtx, BC.Ctx.Le (Env.hctx Γ Ω) G → HasType D Δ G ∅ w τ_p →
      HasType D Δ G ∅ w' τ_p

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
    (`Env.WalkPathUnburied_m298B`, endpoint included), as in `Env.PostWalkStepW`. Round m364A
    (round I1 of way I): one more LAST conjunct, the step's binding is in the current frame, as in
    `Env.PostWalkStepW`. -/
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
    N.HoldsLiveResW ∧ Ω' = Ω.update i out ∧ i < Ω.curFrame.bindings.length

/-- **A walk write step is a current-frame update** (round m364A: the last two conjuncts of
    `Env.PostWalkStepW`). -/
theorem Env.PostWalkStepW.cur_m364A {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : BC.LftCtx}
    {Tr : Nat → Lifetime → Prop} {Ω Ω' : Env} (h : Env.PostWalkStepW D Δ Γ Tr Ω Ω') :
    ∃ i out, i < Ω.curFrame.bindings.length ∧ Ω' = Ω.update i out := by
  obtain ⟨i, -, -, out, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -,
    -, he, hi⟩ := h
  exact ⟨i, out, hi, he⟩

/-- **An ARL-LIFT step of the walk is a current-frame update** (round m364A: the last two conjuncts
    of `Env.PostWalkStepAL_m140D`). -/
theorem Env.PostWalkStepAL_m140D.cur_m364A {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : BC.LftCtx}
    {Tr : Nat → Lifetime → Prop} {Ω Ω' : Env} (h : Env.PostWalkStepAL_m140D D Δ Γ Tr Ω Ω') :
    ∃ i out, i < Ω.curFrame.bindings.length ∧ Ω' = Ω.update i out := by
  obtain ⟨i, -, -, out, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -,
    -, -, -, -, -, -, -, -, -, -, -, -, -, he, hi⟩ := h
  exact ⟨i, out, hi, he⟩

/-- Proof-only (round m423B, R-AWC; `reports/bc3-wI-m419.md` cp. 3, `reports/bc3-wC-m421.md`):
    **the semantic crossing fact at a dead wrap at `π`** (G-SEM for AW, as round m391A did for the
    DRG gate): every hidden-unprotected mutable borrow crossed strictly above `π`, outside a fold
    hiding its chain, keeps every typing of its content at its promise in every context above
    `Γ^Ω`. It replaces (CF) (`Env.CrossNonSubj_m230I`, no such crossing at all) in the AW kind; its
    only readers are the FKS pre-wrap and F‴ₕ carries of a dead wrap. -/
def Env.CrossFactW_m419I (D : BC.DeclCtx) (Δ : TyVarCtx) (Γ : BC.LftCtx) (Ω Ω' : Env)
    (π : Path) : Prop :=
  ∀ (q : Path) (S : PathElems) (ℓ : LoanId) (β₀ : Lifetime) (β' : Option Lifetime)
    (σ_0 σ : BC.Ty) (u₀ u₀' : Value), π = q ++ S → S ≠ [] →
    EnvRead Ω q (.mutBorrow ℓ β₀ β' σ_0 σ u₀) → EnvRead Ω' q (.mutBorrow ℓ β₀ β' σ_0 σ u₀') →
    ((β₀ ∈ Ω.hidden ∧ β₀ ∉ Env.prot Γ Ω ∧ ¬ Ω.InsideFoldedHidingChain q β₀) ∨
     (∃ a, β' = some a ∧ a ∈ Ω.hidden ∧ a ∉ Env.prot Γ Ω ∧ ¬ Ω.InsideFoldedHidingChain q a)) →
    ∀ G : BC.LftCtx, BC.Ctx.Le (Env.hctx Γ Ω) G → HasType D Δ G ∅ u₀ σ → HasType D Δ G ∅ u₀' σ

/-- Proof-only (round m456A, `reports/bc3-wA-m456.md`, item (a)): **the position `π` lies on a
    loan spine of the content of an activated reserved BORROW** — the shape of every AWc producer
    (the dead wrap of a node of an ARB's content). A proof-side restriction of the AWc kind: no
    producer wraps inside an activated reserved LOAN. -/
def Env.AWcArb_m456A (Ω : Env) (π : Path) : Prop :=
  ∃ (Q P : PathElems) (a : Option Lifetime) (τ_p : BC.Ty) (β : Option Lifetime) (τ_f : BC.Ty)
    (c : Value), π.projs = Q ++ .loan :: P ∧
    EnvRead Ω ⟨π.pos, Q⟩ (.activatedResBorrow a τ_p β τ_f c) ∧ c.LoanSpineAlong false P

/-! The content relation of the walk-side ACT-LIFT leaf, `Value.LeafRel_m531A`, is defined in
    `Reorg/EndLifetimes/LeafRel561.lean` (round m561A: MOVED there unchanged and imported here, so
    that the End exit's SLR-W step, below this file, can state its content with it). -/

/-- Proof-only (round m458B; design `reports/bc3-wI-m452.md` cp. 3, `reports/bc3-wC-m455.md`):
    **the leaf of an AWc step** written in place of the node `n`: a dead wrap
    (`Value.DeadWrapOf`, the leaf of rounds m332A–m434B), a virtual mutable loan over the live
    reservation `n` (WRAP-V-RES: LLBCα Subtype-VirtualMutableLoan-Right), or the de-reservation of
    the live reservation `n` with its content kept (DEMOTE: `Subtype.dresKept_m339A`). Round m507A
    (`reports/bc3-wI-m506.md` cp. 2, `reports/bc3-wA-m507.md`): a fourth leaf, the walk-side
    SLR-DEMOTE (SLR-W): the live reservation `n` is settled (`RL(false)`, `α' = ∅`) with its
    current rewritten by hides of visible shared loans (`Value.Hides_m453B`), under a stack `L` of
    fresh visible shared loans (`Value.shrWrap_m117C`, LLBCα Subtype-SharedLoan-Right per loan; the
    producer puts one per member of the filtered index of a focused activation of `n`, crate
    RLS-A‴ of `reports/bc3-wC-m505.md`). Round m531A (`reports/bc3-wA-m531.md`, P1′ of
    `reports/bc3-wI-m508.md`): SLR-W's content relation is the interface `Value.LeafRel_m531A` (in
    the state's hidden context `Γh`) instead of the hides: the walk-side ACT-LIFT leaf, whose content
    is a value-level guided erasure (`Value.VGE_m123D`, which gives the interface:
    `Cleanup/WalkArbSlr506.lean`). Round m543A (S1 of `reports/bc3-wC-m542.md`): the VML leaf no
    longer asks `n.IsLiveRes` (no reader used it): WRAP-V over ANY node — in particular WRAP-V-STOP,
    `VML(α_t, α_t, v₁, v₁.toBC, [])` at a RightForget-headed lockstep stop (crates NF2, RL1). -/
def Value.ActLeaf_m452I (D : BC.DeclCtx) (Δ : TyVarCtx) (Γh : BC.LftCtx) (d n : Value) : Prop :=
  d.DeadWrapOf n ∨
  (∃ (ρ : Lifetime) (τ_N : BC.Ty), d = .virtualMutLoan ρ ρ n τ_N []) ∨
  (∃ (ℓ : LoanId) (α₀ : Lifetime) (α : Option Lifetime) (τ_p : BC.Ty) (v_c : Value) (vis : Bool)
      (β₀ : Lifetime) (β : Option Lifetime) (τ_f : BC.Ty) (τs : List BC.Ty),
    n = .resLoan true ℓ α₀ α τ_p v_c vis β₀ β τ_f τs ∧
    d = .resLoan false ℓ α₀ none τ_p v_c true β₀ β τ_f τs) ∨
  (∃ (L : List (LoanId × Option Lifetime)) (ℓ : LoanId) (α₀ : Lifetime) (α : Option Lifetime)
      (τ_p : BC.Ty) (v_c v'_c : Value) (vis : Bool) (β₀ : Lifetime) (β : Option Lifetime)
      (τ_f : BC.Ty) (τs : List BC.Ty),
    n = .resLoan true ℓ α₀ α τ_p v_c vis β₀ β τ_f τs ∧
    d = Value.shrWrap_m117C L (.resLoan false ℓ α₀ none τ_p v'_c true β₀ β τ_f τs) ∧
    Value.LeafRel_m531A D Δ Γh v_c v'_c)

/-- Proof-only (round m458B): **the leaf of an AWc step in the content of the activated node
    `u`**: a dead wrap anywhere; the two reservation leaves of `Value.ActLeaf_m452I` only in the
    content of an activated reserved BORROW (whose content's live reservations are never held by
    an activated reserved loan, so a de-reservation lowers the walk measure). -/
def Value.ActLeafC_m458B (D : BC.DeclCtx) (Δ : TyVarCtx) (Γh : BC.LftCtx) (u d n : Value) :
    Prop :=
  Value.ActLeaf_m452I D Δ Γh d n ∧
    (d.DeadWrapOf n ∨ ∃ (a : Option Lifetime) (τ_p : BC.Ty) (β : Option Lifetime) (τ_f : BC.Ty)
      (c₀ : Value), u = .activatedResBorrow a τ_p β τ_f c₀)

/-- Proof-only (round m423B, R-AWC; `reports/bc3-wI-m419.md` cp. 3, C1–C2 of
    `reports/bc3-wC-m421.md`): **the current-frame twin of `Env.ExitWrapDRStepAct`** — the same
    tuple (LLBCα Reorg-Subtype with Subtype-ActivatedReservedBorrow over
    Subtype-MutableBorrow-Dead-Right, BC image refl), with the hard-free conjunct (P37) asked in
    OUTER frames only (`curLen ≤ i`: its only reader is the outer-frame invariant
    `Env.OuterRevealedCovered`, kept by any current-frame write, as the fold pass's
    `Env.ExitWrapStepAct` has guarded it since round m233A), and the exit relation's current-frame
    crossing conjunct replaced by `i < curLen` (the binding is in the current frame). Crate KH
    (`reports/bc3-wI-m419.md` cp. 2) needs the first change: a live reservation crossed between
    the activated node and the subject. Round m458B: the leaf is `Value.ActLeafC_m458B u d n` (was
    `d.DeadWrapOf n`): a dead wrap, or — in an activated reserved borrow's content — WRAP-V-RES or
    DEMOTE of a live reservation (`Value.ActLeaf_m452I`; crates RLA, RLS-A′, RLS-A″ of
    `reports/bc3-wI-m452.md`, `reports/bc3-wC-m455.md`). Round m507A: the leaf subtyping is asked
    at the actual loan set `Ω.loanSet` (was: at every loan set) — the SLR-W leaf materializes fresh
    shared loans (Subtype-SharedLoan-Right), as round m109C's at-loan-set rewrites. -/
def Env.ExitWrapDRStepActC_m419I (D : BC.DeclCtx) (Δ : TyVarCtx) (Γ : BC.LftCtx) (Ω Ω' : Env) :
    Prop :=
  ∃ (i : Nat) (x : String) (root out : Value) (Q : PathElems) (u c c' : Value) (τ_s : BC.Ty)
    (P : PathElems) (n d : Value),
    Ω.bindings[i]? = some (.named x, root) ∧ root.FoldedSpineAlong Q ∧
    Read root Q u ∧ Write root Q (u.actSet c') out ∧
    u.actStored = some τ_s ∧ u.childAt .loan = some c ∧
    u.WellFormed D Δ (Env.hctx Γ Ω) (Value.alphaAt (Env.hctx Γ Ω) ∅ root Q) ∧
    c.LoanSpineAlong false P ∧ Read c P n ∧ Value.ActLeafC_m458B D Δ (Env.hctx Γ Ω) u d n ∧
    Write c P d c' ∧
    Subtype D Δ (Env.hctx Γ Ω)
      (Value.alphaAt (Env.hctx Γ Ω) (Value.alphaAt (Env.hctx Γ Ω) ∅ root Q) c P) Ω.loanSet n d ∧
    d.WellFormed D Δ (Env.hctx Γ Ω)
      (Value.alphaAt (Env.hctx Γ Ω) (Value.alphaAt (Env.hctx Γ Ω) ∅ root Q) c P) ∧
    d.AllValidLifetimes (Env.hctx Γ Ω) ∧
    BC.Subtype D Δ.toBC (Env.hctx Γ Ω) (Value.alphaAt (Env.hctx Γ Ω) ∅ root Q) c'.toBC τ_s ∧
    (Ω.curFrame.bindings.length ≤ i → ∀ P' S y, P = P' ++ S → Read c P' y → y.hardInitLfts = ∅) ∧
    (∃ (R : PathElems) (ℓ : LoanId) (α₀ : Lifetime) (α : Option Lifetime)
      (τ_p_0 τ_p : BC.Ty) (v : Value),
      Read n R (.mutBorrow ℓ α₀ α τ_p_0 τ_p v) ∧ PathElem.bot ∉ R ∧ n.NoVmlAlong R) ∧
    i < Ω.curFrame.bindings.length ∧
    Ω' = Ω.update i out

/-- Proof-only (round m332A, design `reports/bc3-wI-m323.md` Option A, corrected by
    `reports/bc3-wC-m327.md`; round m423B, R-AWC, `reports/bc3-wI-m419.md` cp. 3 and
    `reports/bc3-wC-m421.md`: AWc replaces AW): **AWc, the walk's fourth step kind** — the End
    exit's activated W-DR in its current-frame form (`Env.ExitWrapDRStepActC_m419I`) whose
    dead-wrap write is a CURRENT-frame position `π`, not visible, with the semantic crossing fact
    at `π` (`Env.CrossFactW_m419I`, in place of AW's (CF)). It wraps a current-frame ARB-direct
    subject `M` (or a node at or above the outermost hidden-unprotected crossing above it) whose
    live form (R) fails — m319C's TC3-ARB(a), m327C's TC3-ARB(a)-BOT, m419I's KH — before the
    walk's end stores (R) in FKS v2. AWc is NOT an `Env.ExitWrapDRStepG` (it has neither the
    exit relation's hard-free conjunct in the current frame nor its crossing conjunct); no walk
    consumer asks it to be one (`reports/bc3-wC-m421.md` cp. 1). Round m456A
    (`reports/bc3-wA-m456.md`, item (a)): one more LAST conjunct of the dead-wrap tuple, the wrap
    position lies on a loan spine of an activated reserved BORROW (`Env.AWcArb_m456A`), which every
    producer supplies (they all act at an ARB, through `Env.ExitWrapDRStepActC_m419I.of_nodeCur`); it
    is read by the walk's cover carry (an AWc step never crosses a subject below an activated
    reserved LOAN). Round m458B: the written node is any leaf `Value.ActLeaf_m452I` (its readers:
    `Cleanup/ActLeaf458.lean`). -/
def Env.PostWalkStepAWc_m419I (D : BC.DeclCtx) (Δ : TyVarCtx) (Γ : BC.LftCtx) (Ω Ω' : Env) :
    Prop :=
  Env.ExitWrapDRStepActC_m419I D Δ Γ Ω Ω' ∧
    ∃ (π : Path) (n d : Value), EnvRead Ω π n ∧ EnvWrite Ω π d Ω' ∧
      Value.ActLeaf_m452I D Δ (Env.hctx Γ Ω) d n ∧
      n.childAt .bot = none ∧ ¬ Ω.VisiblePath π ∧ ¬ Ω.OutsideCurFrame π ∧
      Env.CrossFactW_m419I D Δ Γ Ω Ω' π ∧ Env.AWcArb_m456A Ω π

/-- Proof-only (round m543A, `reports/bc3-wA-m543.md`; m539I's `arbLeafA`): **the reservation
    leaf of a raise chain** written in place of the live reservation `C`: WRAP-V-RES
    `VML(ρ, ρ, C, τ_N, [])` (LLBCα Subtype-VirtualMutableLoan-Right) or DEMOTE `RL(true) ↦ RL(false)`
    with the content kept (`Subtype.dresKept_m339A`) — the second and third leaves of
    `Value.ActLeaf_m452I` (`Value.ArbLeafAOf_m543A.actLeaf`). -/
def Value.ArbLeafAOf_m543A (d C : Value) : Prop :=
  (∃ (ρ : Lifetime) (τ_N : BC.Ty), d = .virtualMutLoan ρ ρ C τ_N [] ∧ C.IsLiveRes) ∨
  (∃ (ℓ : LoanId) (α₀ : Lifetime) (α : Option Lifetime) (τ_p : BC.Ty) (v_c : Value) (vis : Bool)
      (β₀ : Lifetime) (β : Option Lifetime) (τ_f : BC.Ty) (τs : List BC.Ty),
    C = .resLoan true ℓ α₀ α τ_p v_c vis β₀ β τ_f τs ∧
    d = .resLoan false ℓ α₀ none τ_p v_c true β₀ β τ_f τs)

/-- A reservation leaf of a raise chain is a leaf of AWc. -/
theorem Value.ArbLeafAOf_m543A.actLeaf {D : BC.DeclCtx} {Δ : TyVarCtx} {Γh : BC.LftCtx}
    {d C : Value} (h : Value.ArbLeafAOf_m543A d C) : Value.ActLeaf_m452I D Δ Γh d C := by
  rcases h with ⟨ρ, τ_N, he, -⟩ | h
  · exact .inr (.inl ⟨ρ, τ_N, he⟩)
  · exact .inr (.inr (.inl h))

/-- A reservation leaf of a raise chain blocks pinning (a VML, a reserved loan no longer
    reserved). -/
theorem Value.ArbLeafAOf_m543A.pinBlocks {d C : Value} (h : Value.ArbLeafAOf_m543A d C)
    (H : Lifetime → Prop) : d.PinBlocks H := by
  rcases h with ⟨ρ, τ_N, rfl, -⟩ | ⟨ℓ, α₀, α, τ_p, v_c, vis, β₀, β, τ_f, τs, -, rfl⟩
  · simp [Value.PinBlocks]
  · simp [Value.PinBlocks]

/-- A reservation leaf of a raise chain is no mutable borrow. -/
theorem Value.ArbLeafAOf_m543A.ne_mb {d C : Value} (h : Value.ArbLeafAOf_m543A d C) :
    ∀ ℓ α₀ α τ_p_0 τ_p w, d ≠ .mutBorrow ℓ α₀ α τ_p_0 τ_p w := by
  rcases h with ⟨ρ, τ_N, rfl, -⟩ | ⟨ℓ, α₀, α, τ_p, v_c, vis, β₀, β, τ_f, τs, -, rfl⟩
  · exact fun _ _ _ _ _ _ he => by cases he
  · exact fun _ _ _ _ _ _ he => by cases he

/-- The children of a reservation leaf of a raise chain: the reservation itself (a VML) or its
    children (a DEMOTE). -/
theorem Value.ArbLeafAOf_m543A.child {d C x : Value} {e : PathElem}
    (h : Value.ArbLeafAOf_m543A d C) (he : d.childAt e = some x) :
    x = C ∨ C.childAt e = some x := by
  rcases h with ⟨ρ, τ_N, rfl, -⟩ | ⟨ℓ, α₀, α, τ_p, v_c, vis, β₀, β, τ_f, τs, rfl, rfl⟩
  · cases e with
    | loan =>
        simp only [Value.childAt, Option.some.injEq] at he
        exact .inl he.symm
    | var | deref | bot | cycle | field | ifThenElse => simp [Value.childAt] at he
  · right
    cases e with
    | var | deref | loan | bot | cycle | field | ifThenElse => exact he

/-- A reservation leaf of a raise chain is neither a pinned borrow nor a folded value. -/
theorem Value.ArbLeafAOf_m543A.shape {d C : Value} (h : Value.ArbLeafAOf_m543A d C) :
    (∀ ℓ α₀ β τ_p_0 τ_p τ_c u, d ≠ .pinnedMutBorrow ℓ α₀ β τ_p_0 τ_p τ_c u) ∧
      ∀ T n cons hdr τs vs ηs ζ φ, d ≠ .adt T n cons hdr τs vs ηs ζ φ := by
  rcases h with ⟨ρ, τ_N, rfl, -⟩ | ⟨ℓ, α₀, α, τ_p, v_c, vis, β₀, β, τ_f, τs, -, rfl⟩
  · exact ⟨fun _ _ _ _ _ _ _ he => (by cases he), fun _ _ _ _ _ _ _ _ _ he => by cases he⟩
  · exact ⟨fun _ _ _ _ _ _ _ he => (by cases he), fun _ _ _ _ _ _ _ _ _ he => by cases he⟩

/-- A reservation leaf of a raise chain has the folds of the reservation it replaces. -/
theorem Value.ArbLeafAOf_m543A.folds_eq {d C : Value} (h : Value.ArbLeafAOf_m543A d C) :
    d.folds = C.folds := by
  rcases h with ⟨ρ, τ_N, rfl, -⟩ | ⟨ℓ, α₀, α, τ_p, v_c, vis, β₀, β, τ_f, τs, rfl, rfl⟩
  · simp [Value.folds]
  · simp [Value.folds]

/-- Proof-only (round m512A, `reports/bc3-wA-m512.md`; crate HG-X of `reports/bc3-wI-m510.md`
    hunt 3): **ActLOWER-B's data** — inside the field `k` of the unanchored folded value read at the
    folded spine `Q`, the activated reserved BORROW `ARB(a, τ_p, β, τ_f, c)` at the loan spine `P` of
    the field, and new stored types `(τ'_p, τ'_f)`: the BC header subtyping at the node's index, the
    new header well formed and valid, the content re-checking against the new stored type there,
    and the new field re-checking against the fold's field type. Round m543A: MOVED here verbatim
    from `Reorg/EndLifetimes/ExitLive.lean` (name kept), so that the post-phase walk, which lies
    below the End exit in the import order, reads it too (the raise datum of
    `Value.RaiseDR_m385I.arbLeafA`, `reports/bc3-wC-m541.md` C2). -/
def Env.ActSyncBData_m512A (D : BC.DeclCtx) (Δ : TyVarCtx) (Γ : BC.LftCtx) (Ω : Env)
    (root : Value) (Q : PathElems) (k : Nat) (P : PathElems) (a β : Option Lifetime)
    (τ_p τ_f τ'_p τ'_f : BC.Ty) (c : Value) : Prop :=
  ∃ (T : String) (n : Nat) (αs : List (Option Lifetime)) (θ₀ : BC.Ty) (τs : List BC.Ty)
    (vs : List Value) (ηs : List Lifetime) (ζ : Option Lifetime) (φ : Bool) (hk : k < vs.length),
    root.FoldedSpineAlong Q ∧ Read root Q (.adt T n false (some (αs, θ₀)) τs vs ηs ζ φ) ∧
    vs[k].LoanSpineAlong false P ∧ Read vs[k] P (.activatedResBorrow a τ_p β τ_f c) ∧
    BC.Subtype D Δ.toBC (Env.hctx Γ Ω)
      (Value.alphaAt (Env.hctx Γ Ω) (Value.alphaAt (Env.hctx Γ Ω) ∅ root Q) vs[k] P)
      (.resBorrow a τ_p β τ_f) (.resBorrow a τ'_p β τ'_f) ∧
    BC.Ty.WellFormed D Δ.toBC (.resBorrow a τ'_p β τ'_f) ∧
    τ'_p.ValidLifetimes (Env.hctx Γ Ω) ∧ τ'_f.ValidLifetimes (Env.hctx Γ Ω) ∧
    BC.Subtype D Δ.toBC (Env.hctx Γ Ω)
      (Value.alphaAt (Env.hctx Γ Ω) (Value.alphaAt (Env.hctx Γ Ω) ∅ root Q) vs[k] P)
      c.toBC (.mutBorrow β τ'_f τ'_p) ∧
    ∀ f', Write vs[k] P (.activatedResBorrow a τ'_p β τ'_f c) f' →
      ∀ T_d, D.HasTypeDecl T T_d →
        ∀ (hk' : k < (T_d.fieldTypesExists n αs τs (ηs.map some)).length),
          BC.Subtype D Δ.toBC ((Env.hctx Γ Ω).killOpt ζ) (Value.alphaAt (Env.hctx Γ Ω) ∅ root Q)
            f'.toBC (T_d.fieldTypesExists n αs τs (ηs.map some))[k]

/-- Proof-only (round m391A, R-DR1; design `reports/bc3-wI-m385.md` cp. 2, corrected by
    `reports/bc3-wC-m387.md` C-RL; round m428B, R-ARB: `reports/bc3-wI-m422.md` cp. 3,
    `reports/bc3-wC-m425.md` C1–C3): **a raise chain ending in a Dead-Right leaf**, through
    folds and activated reserved borrows. `leafDR`: in field `k` of the folded `K` (its header
    raised `τs ↦ τs'`, possibly `τs' = τs`), the node `C` at the loan-spine path `P` becomes
    `DMB(β, τ'_p, τ'_p, τ'_c, τ'_c, some C)` by an LLBCα subtyping at its index (in practice
    Subtype-MutableBorrow-Dead-Right), valid, and the new `K'` re-checks (against the RAISED field
    types); round m428B (C1, DR-ARB): `C` is any node holding an open mutable borrow
    (`Value.HasOpenMb`; was a mutable borrow) — in practice also a whole activated reserved borrow
    related by Dead-Right in its fold's field (crate HG-F); `step`: the header raise of
    `Value.RaiseWrap.step` over an inner `Value.RaiseDR_m385I`, WITHOUT the two between-raise
    clauses of `Value.RaiseWrap.step` (the `StructAtD`-to-`adt` / `NamedRightAlong` clause and
    `Value.RaiseLocal_m224B`): their readers are all outer-frame (m387C cp. 1–2), and the
    `RaiseLocal_m224B` clause can be false at a raise forgetting a sibling's `⊥` (m387C cp. 3).
    Round m428B (AR-RAISE, m422I's `Value.RaiseArb_m422I` as chain constructors): `arbLeaf`: an
    activated reserved borrow `ARB(a, τ_p, β, τ_f, c)` has its stored current RAISED to `τ_p'`
    (BC Subtype-ReservedBorrow at its index, current covariant; `τ_p' = τ_p` allowed) and the
    dead wrap of `C` written at a loan spine `P` of its content; both ARBs are well formed — the
    new one's typing IS the re-check of the new content against the RAISED stored type (LLBCα
    Subtype-ActivatedReservedBorrow); `arbStep`: the same raise over an inner chain at a loan
    spine `R` of the content (an ARB in an ARB, C2's AW-R recursion, or a fold in an ARB). An ARB
    in a fold field is `step` over `arbLeaf` / `arbStep` (crates HG, HG2). Round m543A
    (`reports/bc3-wA-m543.md`; m539I's `arbLeafA`, corrected by `reports/bc3-wC-m541.md` C2–C3):
    `arbLeafA`: AR-RAISE with a RESERVATION leaf — the activated reserved borrow's stored current
    AND future are re-chosen `(τ_p, τ_f) ↦ (τ_p', τ_f')` (BC Subtype-ReservedBorrow at its index,
    kind 14's re-choice) and the live reservation `C` at a loan spine `P` of its content becomes a
    WRAP-V-RES `VML(ρ, ρ, C, τ_N, [])` or a DEMOTE `RL(false)` (`Value.ArbLeafAOf_m543A`, the
    second and third leaves of `Value.ActLeaf_m452I`); the new node's typing is the re-check of
    the new content against the RE-CHOSEN stored type (crate HR1′ of `reports/bc3-wC-m541.md`: the
    walk runs before the End exit's kind 14, and no other kind writes "raise, then a reservation
    leaf"). -/
inductive Value.RaiseDR_m385I (D : BC.DeclCtx) (Δ : TyVarCtx) (Γ : BC.LftCtx) :
    BC.LftSet → Value → Value → PathElems → Value → Prop
  | leafDR {Α : BC.LftSet} {T : String} {n : Nat} {αs : List (Option Lifetime)} {θ : BC.Ty}
      {τs τs' : List BC.Ty} {vs : List Value} {ηs : List Lifetime} {ζ : Option Lifetime}
      {φ : Bool} {k : Nat} (hk : k < vs.length) {P : PathElems} {f' C : Value}
      {β : Option Lifetime} {τ'_p τ'_c : BC.Ty} :
      BC.Subtype D Δ.toBC Γ ∅ (.adt T (αs.map BC.LftVar.ofOpt) τs)
        (.adt T (αs.map BC.LftVar.ofOpt) τs') →
      (∀ j (hj : j < τs.length) (hj' : j < τs'.length), BC.Compat D τs[j] τs'[j]) →
      (∀ τ ∈ τs', τ.ValidLifetimes Γ) →
      (Value.adt T n false (some (αs, θ)) τs vs ηs ζ φ).WellFormed D Δ Γ Α →
      vs[k].LoanSpineAlong false P → Read vs[k] P C →
      Write vs[k] P (.deadMutBorrow β τ'_p τ'_p τ'_c τ'_c (some C)) f' →
      (∀ Λ, Subtype D Δ Γ (Value.alphaAt Γ Α vs[k] P) Λ C
        (.deadMutBorrow β τ'_p τ'_p τ'_c τ'_c (some C))) →
      (Value.deadMutBorrow β τ'_p τ'_p τ'_c τ'_c (some C)).AllValidLifetimes Γ →
      (Value.adt T n false (some (αs, θ)) τs' (vs.set k f') ηs ζ φ).WellFormed D Δ Γ Α →
      C.HasOpenMb →
      Value.RaiseDR_m385I D Δ Γ Α (.adt T n false (some (αs, θ)) τs vs ηs ζ φ)
        (.adt T n false (some (αs, θ)) τs' (vs.set k f') ηs ζ φ) (.field k :: P) C
  | step {Α : BC.LftSet} {T : String} {n : Nat} {αs : List (Option Lifetime)} {θ : BC.Ty}
      {τs τs' : List BC.Ty} {vs : List Value} {ηs : List Lifetime} {ζ : Option Lifetime}
      {φ : Bool} {k : Nat} (hk : k < vs.length) {R P : PathElems} {K₁ K₁' f' C : Value} :
      BC.Subtype D Δ.toBC Γ ∅ (.adt T (αs.map BC.LftVar.ofOpt) τs)
        (.adt T (αs.map BC.LftVar.ofOpt) τs') →
      (∀ j (hj : j < τs.length) (hj' : j < τs'.length), BC.Compat D τs[j] τs'[j]) →
      (∀ τ ∈ τs', τ.ValidLifetimes Γ) →
      (Value.adt T n false (some (αs, θ)) τs vs ηs ζ φ).WellFormed D Δ Γ Α →
      vs[k].LoanSpineAlong false R → Read vs[k] R K₁ →
      Value.RaiseDR_m385I D Δ Γ (Value.alphaAt Γ Α vs[k] R) K₁ K₁' P C →
      Write vs[k] R K₁' f' →
      (Value.adt T n false (some (αs, θ)) τs' (vs.set k f') ηs ζ φ).WellFormed D Δ Γ Α →
      Value.RaiseDR_m385I D Δ Γ Α (.adt T n false (some (αs, θ)) τs vs ηs ζ φ)
        (.adt T n false (some (αs, θ)) τs' (vs.set k f') ηs ζ φ) (.field k :: (R ++ P)) C
  | arbLeaf {Α : BC.LftSet} {a β : Option Lifetime} {τ_p τ_p' τ_f : BC.Ty} {c c' C : Value}
      {P : PathElems} {β' : Option Lifetime} {τ'_p τ'_c : BC.Ty} :
      BC.Subtype D Δ.toBC Γ Α (.resBorrow a τ_p β τ_f) (.resBorrow a τ_p' β τ_f) →
      τ_p'.ValidLifetimes Γ →
      (Value.activatedResBorrow a τ_p β τ_f c).WellFormed D Δ Γ Α →
      c.LoanSpineAlong false P → Read c P C →
      Write c P (.deadMutBorrow β' τ'_p τ'_p τ'_c τ'_c (some C)) c' →
      (∀ Λ, Subtype D Δ Γ (Value.alphaAt Γ Α c P) Λ C
        (.deadMutBorrow β' τ'_p τ'_p τ'_c τ'_c (some C))) →
      (Value.deadMutBorrow β' τ'_p τ'_p τ'_c τ'_c (some C)).AllValidLifetimes Γ →
      (Value.activatedResBorrow a τ_p' β τ_f c').WellFormed D Δ Γ Α →
      C.HasOpenMb →
      Value.RaiseDR_m385I D Δ Γ Α (.activatedResBorrow a τ_p β τ_f c)
        (.activatedResBorrow a τ_p' β τ_f c') (.loan :: P) C
  | arbStep {Α : BC.LftSet} {a β : Option Lifetime} {τ_p τ_p' τ_f : BC.Ty} {c c' : Value}
      {R P : PathElems} {K₁ K₁' C : Value} :
      BC.Subtype D Δ.toBC Γ Α (.resBorrow a τ_p β τ_f) (.resBorrow a τ_p' β τ_f) →
      τ_p'.ValidLifetimes Γ →
      (Value.activatedResBorrow a τ_p β τ_f c).WellFormed D Δ Γ Α →
      c.LoanSpineAlong false R → Read c R K₁ →
      Value.RaiseDR_m385I D Δ Γ (Value.alphaAt Γ Α c R) K₁ K₁' P C →
      Write c R K₁' c' →
      (Value.activatedResBorrow a τ_p' β τ_f c').WellFormed D Δ Γ Α →
      Value.RaiseDR_m385I D Δ Γ Α (.activatedResBorrow a τ_p β τ_f c)
        (.activatedResBorrow a τ_p' β τ_f c') (.loan :: (R ++ P)) C
  | arbLeafA {Α : BC.LftSet} {a β : Option Lifetime} {τ_p τ_p' τ_f τ_f' : BC.Ty} {c c' C d : Value}
      {P : PathElems} :
      BC.Subtype D Δ.toBC Γ Α (.resBorrow a τ_p β τ_f) (.resBorrow a τ_p' β τ_f') →
      τ_p'.ValidLifetimes Γ → τ_f'.ValidLifetimes Γ →
      (Value.activatedResBorrow a τ_p β τ_f c).WellFormed D Δ Γ Α →
      c.LoanSpineAlong false P → Read c P C → Value.ArbLeafAOf_m543A d C →
      Write c P d c' →
      (∀ Λ, Subtype D Δ Γ (Value.alphaAt Γ Α c P) Λ C d) →
      d.AllValidLifetimes Γ →
      (Value.activatedResBorrow a τ_p' β τ_f' c').WellFormed D Δ Γ Α →
      C.HasOpenMb →
      Value.RaiseDR_m385I D Δ Γ Α (.activatedResBorrow a τ_p β τ_f c)
        (.activatedResBorrow a τ_p' β τ_f' c') (.loan :: P) C

/-- The content of an activated reserved borrow is read at `[loan]`. -/
theorem Read.arbLoan_m428B {a β : Option Lifetime} {τ_p τ_f : BC.Ty} {c : Value} :
    Read (.activatedResBorrow a τ_p β τ_f c) [.loan] c :=
  Read.cons_iff.mpr ⟨c, rfl, .base rfl rfl⟩

/-- Proof-only (round m391A, R-DR1; `reports/bc3-wI-m385.md` cp. 2, `reports/bc3-wC-m387.md`;
    round m428B, R-ARB: restated, the chain starts AT the anchor): **RAISE-DR, the walk's fifth
    step kind**: at a named binding `i` of the CURRENT frame, the node `K` at the folded spine `Q`
    (a fold or an activated reserved borrow: the chain's top) is rewritten by a RAISE-DR chain
    `K ↦ K'` (`Value.RaiseDR_m385I`, path `P`, leaf node `C`) keeping its BC view
    (`K'.toBC = K.toBC`: a fold keeps its header, an activated reserved borrow its stored
    types); the crossed selected mutable borrows carry the crossing fact (as in
    `Env.PostWalkStepW`); the last conjunct (the binding is in the current frame) is read by
    every consumer. It is ONE LLBCα Reorg-Subtype at the anchor's binding (Subtype-Adt
    folded→folded / Subtype-ActivatedReservedBorrow at each raised node over a Dead-Right leaf;
    BC side Reorg-refl). The round-m391A form (a fold anchor with its header kept, the chain at a
    loan spine `R` of its field `k`) is the instance whose top is `step` with `τs' = τs`
    (`Env.PostWalkStepRD_m385I.of_field_m428B`); round m428B adds a Dead-Right leaf directly in
    the anchor's field (`leafDR` at the top, DR-ARB: crate HG-F) and an activated reserved borrow
    as the anchor (`arbStep` / `arbLeaf` at the top with its stored types kept, AW-R: crate
    HG-N). Its carry, measure and per-carry lemmas are in `Cleanup/WalkRaiseDR385.lean`,
    `Cleanup/PostWalkChain.lean` and `Cleanup/PostWalkKit.lean`. -/
def Env.PostWalkStepRD_m385I (D : BC.DeclCtx) (Δ : TyVarCtx) (Γ : BC.LftCtx)
    (Tr : Nat → Lifetime → Prop) (Ω Ω' : Env) : Prop :=
  ∃ (i : Nat) (x : String) (root out : Value) (Q : PathElems) (K K' : Value) (P : PathElems)
    (C : Value),
    Value.WalkCrossTracked D Δ (Env.hctx Γ Ω) (Env.WalkGate D Γ Tr Ω i root Q) K K' P ∧
    Ω.bindings[i]? = some (.named x, root) ∧
    root.FoldedSpineAlong Q ∧ Read root Q K ∧ Write root Q K' out ∧
    Value.RaiseDR_m385I D Δ (Env.hctx Γ Ω) (Value.alphaAt (Env.hctx Γ Ω) ∅ root Q) K K' P C ∧
    K'.toBC = K.toBC ∧
    Ω' = Ω.update i out ∧ i < Ω.curFrame.bindings.length

/-- **A RAISE-DR step of the walk is a current-frame update** (its last two conjuncts). -/
theorem Env.PostWalkStepRD_m385I.cur_m364A {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : BC.LftCtx}
    {Tr : Nat → Lifetime → Prop} {Ω Ω' : Env} (h : Env.PostWalkStepRD_m385I D Δ Γ Tr Ω Ω') :
    ∃ i out, i < Ω.curFrame.bindings.length ∧ Ω' = Ω.update i out := by
  obtain ⟨i, -, -, out, -, -, -, -, -, -, -, -, -, -, -, -, he, hi⟩ := h
  exact ⟨i, out, hi, he⟩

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
    (the activated W-DR at a current-frame position with (CF)); round m423B (R-AWC,
    `reports/bc3-wI-m419.md`, `reports/bc3-wC-m421.md`): AW is replaced by AWc
    (`Env.PostWalkStepAWc_m419I`: no hard-free conjunct in the current frame, the semantic
    crossing fact in place of (CF)); its carry (`Env.PostWalkStepAWc_m419I.carry`), measure
    (`.walkLex`) and per-carry lemmas are in `Cleanup/WalkArb332.lean` and the files of the
    other kinds' lemmas. Round m391A (R-DR1, `reports/bc3-wI-m385.md`,
    `reports/bc3-wC-m387.md`): a FIFTH disjunct, RAISE-DR (`Env.PostWalkStepRD_m385I`: a raise
    chain of nested folded headers ending in a Dead-Right leaf, at a current-frame binding); its
    carry (`Env.PostWalkStepRD_m385I.carry`), measure (`.walkLex`) and per-carry lemmas are in
    `Cleanup/WalkRaiseDR385.lean`, `Cleanup/PostWalkChain.lean` and `Cleanup/PostWalkKit.lean`.
    Round m428B (R-ARB): the RAISE-DR chain passes activated reserved borrows and its kind starts
    the chain at its anchor (a fold or an activated reserved borrow keeping its BC view); the
    disjuncts are unchanged. Round m605B (`reports/bc3-wB-m605.md`, design `reports/bc3-wB-m603.md`
    cp. 1): a SIXTH disjunct, FF-NORM (`Env.PostWalkStepFF_m605B`, `Cleanup/PostWalkFFDef605.lean`: the
    fields of a current-frame fold not typed at `∅` rewritten by a VGE so that they are); it keeps the
    first three components of the walk measure from rising and lowers the fourth
    (`Env.WalkLex4_m605B`); its carry is `Env.PostWalkStepFF_m605B.carry`. Round m625A
    (`reports/bc3-wA-m625.md`; staged by m620A, `reports/bc3-wA-m620.md`): a SEVENTH disjunct, RC-W
    (`Env.PostWalkStepRC_m620A`, the post-walk retarget cascade); it is the only kind the walk's
    dispatcher takes, measured by the number of failing subjects of the trigger cover
    (`M614I.B`). -/
def Env.PostWalkStep (D : BC.DeclCtx) (Δ : TyVarCtx) (Γ : BC.LftCtx)
    (Tr : Nat → Lifetime → Prop) (Ω Ω' : Env) : Prop :=
  Env.PostWalkStepW D Δ Γ Tr Ω Ω' ∨ Env.PostWalkStepDRG D Δ Γ Tr Ω Ω' ∨
    Env.PostWalkStepAL_m140D D Δ Γ Tr Ω Ω' ∨ Env.PostWalkStepAWc_m419I D Δ Γ Ω Ω' ∨
    Env.PostWalkStepRD_m385I D Δ Γ Tr Ω Ω' ∨ Env.PostWalkStepFF_m605B D Δ Γ Ω Ω' ∨
    Env.PostWalkStepRC_m620A D Δ Γ Ω Ω'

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

/-! ### The RC-W kind's shape (round m620A) -/

/-- A write below a child is a write of the node with that child replaced (round m620A; the twin of
    `M614I.lift_child`). -/
theorem Write.liftChild_m620A {root out v w w' : Value} {P : PathElems} {E : PathElem}
    (hr : Read root P v) (hc : v.childAt E = some w) (hw : Write root (P ++ [E]) w' out) :
    Write root P (v.setChildTuD E w') out := by
  obtain ⟨v₁, v₁', hr₁, hw₁, hw₀⟩ := Write.split hw
  cases Read.det hr₁ hr
  obtain rfl := Write.det hw₁ (Write.of_cons_tuD hc (Write.base rfl rfl))
  exact hw₀

namespace Env.PostWalkStepRC_m620A

variable {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : BC.LftCtx} {Ω Ω' : Env}

/-- **RC-W is a one-binding update of the current frame.** -/
theorem update (h : Env.PostWalkStepRC_m620A D Δ Γ Ω Ω') :
    ∃ (i : Nat) (out : Value), i < Ω.curFrame.bindings.length ∧ Ω' = Ω.update i out := by
  obtain ⟨i, -, -, out, -, -, -, -, -, -, hi, -, -, -, -, -, -, -, -, -, -, -, -, -, -, he⟩ := h
  exact ⟨i, out, hi, he⟩

/-- **RC-W keeps the outer frames.** -/
theorem outFrames_eq (h : Env.PostWalkStepRC_m620A D Δ Γ Ω Ω') : Ω'.outFrames = Ω.outFrames := by
  obtain ⟨i, out, hi, rfl⟩ := h.update
  exact Env.outFrames_update_of_lt Ω i out hi

/-- **RC-W keeps the current frame's length.** -/
theorem curLen_eq (h : Env.PostWalkStepRC_m620A D Δ Γ Ω Ω') :
    Ω'.curFrame.bindings.length = Ω.curFrame.bindings.length := by
  obtain ⟨i, out, -, rfl⟩ := h.update
  exact Env.curFrame_bindings_length_update Ω i out

/-- **RC-W keeps the frames.** -/
theorem frames (h : Env.PostWalkStepRC_m620A D Δ Γ Ω Ω') : Ω'.frames = Ω.frames := by
  obtain ⟨i, out, -, rfl⟩ := h.update
  exact Env.frames_update Ω i out

/-- **RC-W is a legal walk move** (its carry conjunct). -/
theorem carry (h : Env.PostWalkStepRC_m620A D Δ Γ Ω Ω') : Env.PostWalkCarry D Δ Γ Ω Ω' := by
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, hc, -⟩ := h
  exact hc

/-- **RC-W keeps the rest of the End-exit kit** (its conjunct). -/
theorem kitRest (h : Env.PostWalkStepRC_m620A D Δ Γ Ω Ω') (hk : Env.ExitKitRest D Δ Γ Ω) :
    Env.ExitKitRest D Δ Γ Ω' := by
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, hk', -⟩ := h
  exact hk' hk

/-- **RC-W keeps F‴ₕ** (its conjunct). -/
theorem fvh (h : Env.PostWalkStepRC_m620A D Δ Γ Ω Ω') (hf : Env.FksViewHidUnprot_m112D D Δ Γ Ω) :
    Env.FksViewHidUnprot_m112D D Δ Γ Ω' := by
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, hf', -⟩ := h
  exact hf' hf

/-- **RC-W keeps the reserved borrows' initial lifetimes** at its root (its conjunct). -/
theorem rbData (h : Env.PostWalkStepRC_m620A D Δ Γ Ω Ω') :
    ∃ (i : Nat) (x : String) (root out : Value), Ω.bindings[i]? = some (.named x, root) ∧
      (∀ H : List Lifetime, root.RbEqOn H → out.RbEqOn H) ∧ Ω' = Ω.update i out := by
  obtain ⟨i, x, root, out, -, -, -, -, -, hget, -, -, -, -, -, -, -, -, -, -, -, -, hrb, -, -,
    he⟩ := h
  exact ⟨i, x, root, out, hget, hrb, he⟩

/-- **RC-W keeps part `mb` of the peeled per-root form at its root** (its conjunct, the form
    `Value.AnchMBP_m207B` unfolded). -/
theorem anchData (h : Env.PostWalkStepRC_m620A D Δ Γ Ω Ω') :
    ∃ (i : Nat) (x : String) (root out : Value), Ω.bindings[i]? = some (.named x, root) ∧
      ((∀ (Q₁ : PathElems) (a : Option Lifetime) (τ_p₁ τ_c₁ : BC.Ty) (β : Option Lifetime)
          (τ_f : BC.Ty) (γ : Option Lifetime) (v : Value) (R : PathElems) (ℓ : LoanId)
          (α₀ : Lifetime) (α : Option Lifetime) (τ_p_0 τ_p : BC.Ty) (w : Value),
          root.peelW_m155I.VisibleAlong Q₁ →
          Read root.peelW_m155I Q₁ (.activatedResLoan a τ_p₁ τ_c₁ β τ_f (.fakeMutLoan γ v)) →
          v.StructAlong R → Read v R (.mutBorrow ℓ α₀ α τ_p_0 τ_p w) →
          α₀ ∈ Γ.live ∪ Env.prot Γ Ω ∨ α = none) →
        ∀ (Q₁ : PathElems) (a : Option Lifetime) (τ_p₁ τ_c₁ : BC.Ty) (β : Option Lifetime)
          (τ_f : BC.Ty) (γ : Option Lifetime) (v : Value) (R : PathElems) (ℓ : LoanId)
          (α₀ : Lifetime) (α : Option Lifetime) (τ_p_0 τ_p : BC.Ty) (w : Value),
          out.peelW_m155I.VisibleAlong Q₁ →
          Read out.peelW_m155I Q₁ (.activatedResLoan a τ_p₁ τ_c₁ β τ_f (.fakeMutLoan γ v)) →
          v.StructAlong R → Read v R (.mutBorrow ℓ α₀ α τ_p_0 τ_p w) →
          α₀ ∈ Γ.live ∪ Env.prot Γ Ω ∨ α = none) ∧
      Ω' = Ω.update i out := by
  obtain ⟨i, x, root, out, -, -, -, -, -, hget, -, -, -, -, -, -, -, -, -, -, -, -, -, -, ha,
    he⟩ := h
  exact ⟨i, x, root, out, hget, ha, he⟩

/-- **RC-W's write and its realized content** (for the readers of subjects): the binding, the
    visible container `X` without visible children, the content written at its opaque child,
    the hidden lifetimes and anchor pairs kept, and the realized content's subjects. -/
theorem walkData (h : Env.PostWalkStepRC_m620A D Δ Γ Ω Ω') :
    ∃ (i : Nat) (x : String) (root out X c c' : Value) (Q : PathElems) (e : PathElem),
      Ω.bindings[i]? = some (.named x, root) ∧ i < Ω.curFrame.bindings.length ∧
      root.VisibleAlong Q ∧ Read root Q X ∧ X.pinChildAt e = some c ∧
      (∀ e', X.visibleChildAt e' = none) ∧ (∀ e', (X.setChildTuD e c').visibleChildAt e' = none) ∧
      root.PinAlong (Q ++ [e]) ∧ Write root (Q ++ [e]) c' out ∧
      (X.setChildTuD e c').toBC = X.toBC ∧ Ω'.hidden = Ω.hidden ∧ Ω'.anchors = Ω.anchors ∧
      (∀ (S : PathElems) (ℓ : LoanId) (β₀ : Lifetime) (β : Option Lifetime) (σ_p_0 σ_p : BC.Ty)
        (u : Value), c'.PinAlong S → Read c' S (.mutBorrow ℓ β₀ β σ_p_0 σ_p u) →
        β₀ ∈ Ω'.hidden.toFinset \ Env.prot Γ Ω' →
        ¬ Ω'.InsideFoldedHidingChain ⟨i, Q ++ e :: S⟩ β₀ →
        (∀ b, β = some b → b ∉ Ω'.hidden) ∧ HasType D Δ (Env.hctx Γ Ω') ∅ u σ_p) ∧
      Ω' = Ω.update i out := by
  obtain ⟨i, x, root, out, X, c, c', Q, e, hget, hi, hvQ, hrX, hpc, hnv, hnv', hpa, hwc, hto, hc,
    -, -, -, hin, -, he⟩ := h
  obtain ⟨-, -, -, -, hh, ha, -⟩ := hc
  exact ⟨i, x, root, out, X, c, c', Q, e, hget, hi, hvQ, hrX, hpc, hnv, hnv', hpa, hwc, hto, hh, ha,
    hin, he⟩

/-- **RC-W at the root of its binding**: the written node keeps its BC view, so the root does. -/
theorem rootData (h : Env.PostWalkStepRC_m620A D Δ Γ Ω Ω') :
    ∃ (i : Nat) (x : String) (root out : Value), Ω.bindings[i]? = some (.named x, root) ∧
      i < Ω.curFrame.bindings.length ∧ out.toBC = root.toBC ∧ Ω' = Ω.update i out := by
  obtain ⟨i, x, root, out, X, c, c', Q, e, hget, hi, -, hrX, hpc, -, -, -, hwc, hto, -, -, -, -, -,
    -, he⟩ := h
  have hwQ := Write.liftChild_m620A hrX (Value.pinChildAt_childAt hpc) hwc
  exact ⟨i, x, root, out, hget, hi, hwQ.toBC_congr hrX hto, he⟩

/-- **At a position outside the current frame RC-W changes nothing** (copy of
    `Env.PostWalkStepFF_m605B.outside`). -/
theorem outside (h : Env.PostWalkStepRC_m620A D Δ Γ Ω Ω') {q : Path}
    (hout : Ω'.OutsideCurFrame q) :
    Ω.OutsideCurFrame q ∧ (∀ v, EnvRead Ω' q v ↔ EnvRead Ω q v) ∧
      (Ω'.VisiblePath q ↔ Ω.VisiblePath q) ∧
      (∀ a, Ω'.InsideFoldedHiding q a ↔ Ω.InsideFoldedHiding q a) ∧
      (∀ a, Ω'.InsideFoldedNotHiding q a ↔ Ω.InsideFoldedNotHiding q a) ∧
      Ω'.bindings[q.pos]? = Ω.bindings[q.pos]? := by
  obtain ⟨i, x, root, out, hget, hi, -, rfl⟩ := h.rootData
  have hl : Ω.lookup i = some root := by simp [Env.lookup, hget]
  have hout₀ : Ω.OutsideCurFrame q := by
    unfold Env.OutsideCurFrame at hout ⊢
    rwa [Env.curFrame_bindings_length_update] at hout
  have hne : i ≠ q.pos := by
    unfold Env.OutsideCurFrame at hout₀
    omega
  have hw : EnvWrite Ω ⟨i, []⟩ out (Ω.update i out) := .base hl (.base rfl rfl) rfl
  have hq : ∀ (e : PathElem) (S : PathElems), q ≠ (⟨i, []⟩ : Path) ++ (e :: S) := by
    intro e S he
    exact hne (congrArg Path.pos he).symm
  have hlk : (Ω.update i out).lookup q.pos = Ω.lookup q.pos := Env.lookup_update_ne hne
  refine ⟨hout₀, fun v => ⟨fun hr => ?_, fun hr => ?_⟩, EnvWrite.visiblePath_iff hw q hq,
    fun a => EnvWrite.insideFoldedHiding_iff hw q hq,
    fun a => EnvWrite.insideFoldedNotHiding_iff hw q hq, ?_⟩
  · obtain ⟨hl', hrd⟩ := hr
    exact .base (hlk ▸ hl') hrd
  · obtain ⟨hl', hrd⟩ := hr
    exact .base (hlk.symm ▸ hl') hrd
  · rw [Env.bindings_update Ω i out hget, List.getElem?_set_ne hne]

end Env.PostWalkStepRC_m620A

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

/- Round m364A (round I3 of way I): `Env.TFOpenAt_m315B` (the two shapes of the tracked-free
   fact owed by the deleted row `Env.WalkOpen.walkCarry_m139A`) is DELETED. -/

/- Round m364A: the inductive `Env.WalkOpen` and its open proof `Env.WalkOpen.residue_TODO`
   moved to `Cleanup/PostWalkKit.lean` (after `Env.ProgressPremises`), whose definitions the new
   row `Env.WalkOpen.outerInert_m364A` reads (round m366A: narrowed to
   `Env.WalkOpen.slotBuried_m366A`; round m374A: the row, the inductive and the residue are
   deleted, the slot burial is proved, `Env.OuterSlotSubjBuried_m355C.walkState_m374A`). -/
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

/- Round m364A: `Env.WalkOpen.residue_TODO` moved to `Cleanup/PostWalkKit.lean`. -/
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
