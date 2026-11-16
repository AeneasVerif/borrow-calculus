module

public import BorrowCheck.LLBCA.Proofs.Sim.Reorg.EndLifetimes.Cleanup.Wrap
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
public import BorrowCheck.LLBCA.Proofs.Sim.Call.Frame.CarryLevels
public import BorrowCheck.LLBCA.Proofs.Sim.Reorg.EndLifetimes.Cleanup.P3DNext
public import BorrowCheck.LLBCA.Proofs.Sim.Reorg.EndLifetimes.Cleanup.DrCrossGoodHeader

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
`Env.PostWalkStepR`); a chain raise goes to exactly the arguments the parent's crossing walk
assigns (F-WKC3′, relaxed by `Value.NamedRightAlong` for R-NF); the step's crossed borrows are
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
      fields at the raised header); F6″ F-WKC3′ (§9.3.3): `K₁` is raised to exactly the arguments
      the crossing walk of the raised field type assigns it (`Value.StructAtD D false` along `R`
      to its header), or `R` passes a named Right layer over a non-forgettable node
      (`Value.NamedRightAlong`, the relaxation the residue R-NF covers).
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
      (∀ (T₁ : String) (n₁ : Nat) (αs₁ : List (Option Lifetime)) (θ₁ : BC.Ty)
        (τs₁' : List BC.Ty) (vs₁' : List Value) (ηs₁ : List Lifetime) (ζ₁ : Option Lifetime)
        (φ₁ : Bool), K₁' = .adt T₁ n₁ false (some (αs₁, θ₁)) τs₁' vs₁' ηs₁ ζ₁ φ₁ →
        ∀ T_d, D.HasTypeDecl T T_d →
          ∀ (hk' : k < (T_d.fieldTypesExists n αs τs' (ηs.map some)).length),
            Value.StructAtD D false vs[k] (T_d.fieldTypesExists n αs τs' (ηs.map some))[k] R
                (.adt T₁ (αs₁.map BC.LftVar.ofOpt) τs₁') ∨
              Value.NamedRightAlong D Δ Γ Α vs[k] (T_d.fieldTypesExists n αs τs' (ηs.map some))[k] R) →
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
  | step hk _ _ _ _ hR hrK _ hwR _ _ ih =>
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
    endpoint instance of `Env.WalkSpineOk` (`P = P' ++ []`), as for every leaf. -/
def Env.WalkLeafOk (Γ : BC.LftCtx) (Ω : Env) (i : Nat) (Q : PathElems) (_K : Value)
    (P : PathElems) (_c : Value) : Value.WrapLeaf → Prop
  | .bot _ => True
  | .vml ρ _ => ρ ∈ Γ.frozen ∨ (ρ ∈ Ω.hidden ∧ Ω.InsideFoldedHiding ⟨i, Q ++ P⟩ ρ)
  | .res .. | .arl .. => True

/-- Proof-only: **the leaf condition a chain carries** (rounds 42, 44): a VML leaf's `ρ` is frozen,
    or hidden by a fold enclosing the leaf position `π` (the VML part of `Env.WalkLeafOk`). -/
def Env.WalkLeafVmlAt (Γ : BC.LftCtx) (Ω : Env) (π : Path) (lf : Value.WrapLeaf) : Prop :=
  ∀ ρ τ_N, lf = .vml ρ τ_N → ρ ∈ Γ.frozen ∨ (ρ ∈ Ω.hidden ∧ Ω.InsideFoldedHiding π ρ)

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
    outer-frame anchor (`Env.CrossedUnburied`, for the TU half of R-WALKKILL). -/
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
    Env.WalkLeafOk Γ Ω i Q (.adt T n false (some (αs, θ₀)) τs vs ηs ζ φ) P c lf ∧
    Env.WalkSpineOkL_m30w3 Γ Ω i (.adt T n false (some (αs, θ₀)) τs vs ηs ζ φ) P lf ∧
    Env.CrossedUnburied D Ω i root (Q ++ P) ∧
    Write root Q (.adt T n false (some (αs, θ₀)) τs vs' ηs ζ φ) out ∧ Ω' = Ω.update i out

/-- Proof-only (round m5, Route A′ of `reports/bc3-inv-siteinside-m4.md`): **the walk realizes
    an outer RightForget or activation site before writing inside its node**: no pending site of
    those classes (`Value.PendingSiteRA`, at the step's context `Env.hctx Γ Ω`) lies strictly above
    a position written by the step. Stated on the environments: for every binding `i` the step
    updates and every write `x` at `W` of its root giving the new root that changes the node there
    (`x ≠ u`; `W` is then at or above the step's write position). -/
def Env.WalkNoSiteAbove (D : BC.DeclCtx) (Δ : TyVarCtx) (Γ : BC.LftCtx) (Ω Ω' : Env) : Prop :=
  ∀ (i : Nat) (b : BC.Binder) (root out x u : Value) (W : PathElems),
    Ω.bindings[i]? = some (b, root) → Ω' = Ω.update i out → Write root W x out →
    Read root W u → x ≠ u → ∀ Q Z, W = Q ++ Z → Z ≠ [] →
    ¬ Value.PendingSiteRA D Δ (Env.hctx Γ Ω) root Q

/-- Proof-only (round m8, w3, approved): **the walk de-reserves a pending site's node only when
    its subjects are landed**: when a step rewrites the node at `W` keeping its children (the
    de-reservation `RL(true) ↦ RL(false)`; every other leaf, and every ancestor of a leaf,
    changes a child) and `W` is a pending site's node (`Value.PendingSite`, at
    `Env.hctx Γ Ω`), every subject at `W` of a lifetime not frozen is landed before the step, and
    so is (promise-landed) a subject at `X` of an exposed borrow's content at `S`,
    `W = S ++ deref :: X`. The dispatch it encodes (`reports/bc3-w3-m7.md` §1.4): an activation
    site whose node is an unlanded subject is realized by an ARL wrap (its content becomes
    activated content), not by a de-reservation. -/
def Env.WalkRealizeOk (D : BC.DeclCtx) (Δ : TyVarCtx) (Γ : BC.LftCtx) (Ω Ω' : Env) : Prop :=
  ∀ (i : Nat) (b : BC.Binder) (root out x u : Value) (W : PathElems),
    Ω.bindings[i]? = some (b, root) → Ω' = Ω.update i out → Write root W x out →
    Read root W u → x ≠ u → (∀ e, x.childAt e = u.childAt e) →
    Value.PendingSite D Δ (Env.hctx Γ Ω) root W →
    (∀ a, root.LandSubjectAt W a → a ∉ Γ.frozen → root.LandedAt D Ω W a) ∧
    ∀ (S X : PathElems) (ℓ : LoanId) (α₀ : Lifetime) (α : Option Lifetime) (τ_p_0 τ_p : BC.Ty)
      (w : Value) (a : Lifetime), W = S ++ .deref :: X →
      Read root S (.mutBorrow ℓ α₀ α τ_p_0 τ_p w) → root.ExposedMB D S → w.LandSubjectAt X a →
      a ∉ Γ.frozen → Value.PromiseLanded D Ω root S w τ_p X a

/-- Proof-only: **a DEAD-RIGHT-F step of the walk** (round m15, w3): w1's `Env.FoldDeadRightAt`
    (`Reorg/FoldDeadRight.lean`) at a binding `i` of any frame: inside a field of a fold anchor
    with no fold anchor (`ζ = none`), the mutable borrow `C` crossed along a structural path and
    related to the field type only by Subtype-MutableBorrow-Dead-Right becomes the dead borrow
    `DMB(β, τ'_p, τ'_p, τ'_c, τ'_c, some C)`. The walk takes it where realizing a pending site
    below the crossing would owe a re-check through the crossing (FALSE in general, #16 of
    `reports/bc3-inv-deadright.md`). -/
def Env.PostWalkStepDR (D : BC.DeclCtx) (Δ : TyVarCtx) (Γ : BC.LftCtx) (Ω Ω' : Env) : Prop :=
  ∃ i, Env.FoldDeadRightAt D Δ Γ i Ω Ω'

/-- Proof-only (round m20, w3, option (A) of `reports/bc3-inv-drcross-m18.md` §3): **a DEAD-RIGHT-F
    step of the walk in the binding `i` is gated**: for its write (any decomposition `Ω' =
    Ω.update i out` through the fold at `Q` and the field path `P`), every mutable borrow crossed
    by `P` and selected by the walk gate is in the good case (`Value.DrCrossGood_m19w3`: good
    header, structural path, no Dead-Right crossing at or above it, dead index) in every context
    `G ≥ Θ` where its old content is typed at its promise. Then the crossing fact is
    `Value.DrCrossGood_m19w3.hasType`. -/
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
      Env.WalkGate D Γ Tr Ω i root Q α₀ α →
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

/-- Proof-only: **one step of the post-phase walk**: the write (`Env.PostWalkStepW`) under the
    walk order (`Env.WalkNoSiteAbove`, round m5) and the realization dispatch
    (`Env.WalkRealizeOk`, round m8); or (round m15) a DEAD-RIGHT-F step
    (`Env.PostWalkStepDR`), under the walk order (round m17: the dispatch writes the dead borrow at
    a prefix of the outermost site's path, `Env.FoldDeadRightAt.of_deadRightAlongP_m17w3`; its
    realization premise holds vacuously, the dead borrow changes its node's children), and (round
    m20, option (A)) gated: `Env.PostWalkStepDRG`. -/
def Env.PostWalkStep (D : BC.DeclCtx) (Δ : TyVarCtx) (Γ : BC.LftCtx)
    (Tr : Nat → Lifetime → Prop) (Ω Ω' : Env) : Prop :=
  (Env.PostWalkStepW D Δ Γ Tr Ω Ω' ∧ Env.WalkNoSiteAbove D Δ Γ Ω Ω' ∧
    Env.WalkRealizeOk D Δ Γ Ω Ω') ∨
    (Env.PostWalkStepDRG D Δ Γ Tr Ω Ω' ∧ Env.WalkNoSiteAbove D Δ Γ Ω Ω')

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
    (ρ ∈ Γ.frozen ∨ (ρ ∈ Ω.hidden ∧ Ω.InsideFoldedHiding ⟨i, Q ++ .field k :: P⟩ ρ)) ∧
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

/-- Proof-only: **the open obligations of the post-phase walk** (designs R27.36 §2–§3,
    R27.37 §1–§3), indexed by the proposition each one owes; each constructor is deleted when
    proved (the `Env.P3Open` pattern). -/
inductive Env.WalkOpen (D : BC.DeclCtx) : Prop → Prop where
  /-- **R-WALKKILL** (round 40; replaces the old walk's `Env.PostWrapStep.killCarry_unc`,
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
      (C) stays UNKNOWN. -/
  | walkKillCarry {Δ : TyVarCtx} {Γ : BC.LftCtx} {Tr : Nat → Lifetime → Prop} {Ω Ω' : Env}
      (hinv : Env.SimInvariantCore D Δ Γ Ω) (hfks : Env.FrozenKillStepsPreWrap D Δ Γ Ω)
      (h : Env.PostWalkStep D Δ Γ Tr Ω Ω') {L Φ : Nat → Finset Lifetime}
      (hP3 : Env.TrackedUncrossableX D L Φ Ω) (Ξ : BC.LftCtx) :
      Env.WalkOpen D (Call.Env.KillCarry D Δ L Φ Ξ Ω Ξ Ω' ∧ Env.TrackedUncrossableX D L Φ Ω')
  /-- **R-RAISE, landing half of a chain at its written node, reduced to ABS′** (round m3, w3;
      part of the former `walkP3DRest`; round m5, Route B): a chain in an outer frame
      (`Env.PostWalkStepCAt`, raised node `x` at `W`) and a subject of the new value at or below
      `W` (`W <+: P`), not tracked out (`α₀ ∉ Φ k`): landed, or **ABS′'s hypotheses hold for it at
      a typing anchor above it** (`Value.AbsAt`: the trans-free typing of the anchor's value at
      its type — for the raised fold, its assigned field type —, its well-formedness,
      `AnchorsHidden`, `hhid` (`Env.HiddenWf.hhid`), `hup` (no lifetime of the type above `α₀`),
      the subject's liveness, folded spine, hard loan, and the R-ARL / Z0 exclusions). The rest
      is proved: `Value.AbsAt.cases_m5w3` (`Value.landedOrSite`) gives a ⊥ (landed), a site
      at or above the subject (pending; round m6, the former `raiseSiteAtSubject` absorbed by
      widening `Value.BelowPendingSite` to "at or below").
      Verdict: TRUE-argued (medium): the state-level hypotheses are `hinv`'s (`sim_inv` core:
      well-formedness, `hidden_wf`, `AnchorsHidden`); the typing at the assigned field type is the
      raise's re-check (`Value.RaiseWrap`'s `WellFormed` of the raised fold, made trans-free by
      `BC.Subtype.toTransFree`); `hup` and the subject shape are R-RAISE's design claim
      (atk-f6b F6B-12), not derived.
      History (`walkP3DRest`, rounds 41–m2): R-WALKP3D, the open kind; the raised headers change
      the field types the crossing and landing walks of the raised folds read. Round 43–44:
      X5 FALSE under a type-level loan layer (crate CNMKL, `reports/bc3-inv-wkc.md` §3.2), the
      new crossing of a borrow with a frozen lifetime, untracked under `hΦ`; the reduction
      (`Cleanup/HeaderRaise.lean`) leaves `Env.HdrEscFree`, F-WKC3′ (WP-11). Round 59: restated
      on `Env.P3DNext`; round m1: narrowed to outer frames. Round m3 (w3): split by subject
      position (`Env.P3DNext.chain_m3w3` proves every subject off the written node). -/
  | raiseSubjectAbs {Δ : TyVarCtx} {Γ : BC.LftCtx} {Tr : Nat → Lifetime → Prop} {Ω : Env}
      {i : Nat} {root out u x : Value} {W : PathElems}
      (h : Env.PostWalkStepCAt D Δ Γ Tr Ω i root out W u x)
      (hinv : Env.SimInvariantCore D Δ Γ Ω)
      (hout : (Ω.update i out).outFrames ≠ Ω.outFrames) {Γh : BC.LftCtx}
      {L Φ : Nat → Finset Lifetime} (hP3 : Env.P3DNext D Δ Γh L Φ Ω)
      (hΦ : ∀ k a, a ∈ Γ.frozen → a ∈ Φ k) {k : Nat} {P : PathElems} {α₀ : Lifetime}
      (hWP : W <+: P) (hl : out.LandSubjectAt P α₀) (hn : α₀ ∉ Φ k) :
      Env.WalkOpen D (out.LandedAt D Ω P α₀ ∨ Value.AbsAt D Δ Γh out P α₀)
  /-- **R-RAISE, promise half, an exposed borrow at or below the written node, reduced to ABS′**
      (round m3, w3; round m5, Route B): a mutable borrow of the new value at `S` below the chain's
      raised node (`W <+: S`), exposed, with a subject at `X` of its content `w'`: promise-landed,
      or ABS′'s hypotheses hold for the subject at a typing anchor **of the content**
      (`Value.AbsAt D Δ Γh w' X a`; its sites lift to the value through the exposed borrow,
      `Value.BelowPendingSite.lift_mutBorrow_m5w3`). Verdict: TRUE-argued (medium; the TCP-S rows
      of `reports/bc3-design-k11.md` §3.1, row W at a raise; the content's anchors are the raised
      folds inside it). -/
  | raiseBorrowAbs {Δ : TyVarCtx} {Γ : BC.LftCtx} {Tr : Nat → Lifetime → Prop} {Ω : Env}
      {i : Nat} {root out u x : Value} {W : PathElems}
      (h : Env.PostWalkStepCAt D Δ Γ Tr Ω i root out W u x)
      (hinv : Env.SimInvariantCore D Δ Γ Ω)
      (hout : (Ω.update i out).outFrames ≠ Ω.outFrames) {Γh : BC.LftCtx}
      {L Φ : Nat → Finset Lifetime} (hP3 : Env.P3DNext D Δ Γh L Φ Ω)
      (hΦ : ∀ k a, a ∈ Γ.frozen → a ∈ Φ k) {k : Nat} {S X : PathElems} {ℓ : LoanId}
      {α₀ a : Lifetime} {α : Option Lifetime} {τ_p_0 τ_p : BC.Ty} {w' : Value}
      (hWS : W <+: S) (hm : Read out S (.mutBorrow ℓ α₀ α τ_p_0 τ_p w'))
      (he : out.ExposedMB D S) (hl : w'.LandSubjectAt X a) (ha : a ∉ Φ k) :
      Env.WalkOpen D (Value.PromiseLanded D Ω out S w' τ_p X a ∨ Value.AbsAt D Δ Γh w' X a)
  /-- **R-RAISE, promise half, a subject at or below the written node in an outer borrow's
      content, reduced to ABS′** (round m3, w3; round m5, Route B): the chain's raised node lies
      in the content `w` of an exposed mutable borrow at `S` (`W = S ++ deref :: Y`); a subject at
      `Y ++ T` of the new content: promise-landed or below a pending site, or (`T = []`) the old
      content's subject with its promise landing carried, or ABS′'s hypotheses at an anchor of the
      new content. Verdict: TRUE-argued (medium). -/
  | raiseSubjectPromiseAbs {Δ : TyVarCtx} {Γ : BC.LftCtx} {Tr : Nat → Lifetime → Prop}
      {Ω : Env} {i : Nat} {root out u x : Value} {W : PathElems}
      (h : Env.PostWalkStepCAt D Δ Γ Tr Ω i root out W u x)
      (hinv : Env.SimInvariantCore D Δ Γ Ω)
      (hout : (Ω.update i out).outFrames ≠ Ω.outFrames) {Γh : BC.LftCtx}
      {L Φ : Nat → Finset Lifetime} (hP3 : Env.P3DNext D Δ Γh L Φ Ω)
      (hΦ : ∀ k a, a ∈ Γ.frozen → a ∈ Φ k) {k : Nat} {S Y T : PathElems} {ℓ : LoanId}
      {α₀ a : Lifetime} {α : Option Lifetime} {τ_p_0 τ_p : BC.Ty} {w w' : Value}
      (hWS : W = S ++ .deref :: Y) (hm : Read out S (.mutBorrow ℓ α₀ α τ_p_0 τ_p w'))
      (he : out.ExposedMB D S) (hww : Write w Y x w') (hrY : Read w Y u)
      (hl : w'.LandSubjectAt (Y ++ T) a) (ha : a ∉ Φ k) :
      Env.WalkOpen D (((Value.PromiseLanded D Ω out S w' τ_p (Y ++ T) a ∨
          Value.BelowPendingSite D Δ Γh out (S ++ .deref :: (Y ++ T))) ∨
        (T = [] ∧ w.LandSubjectAt Y a ∧
          (Value.PromiseLanded D Ω root S w τ_p Y a → Value.PromiseLanded D Ω out S w' τ_p Y a))) ∨
        Value.AbsAt D Δ Γh w' (Y ++ T) a)
  /-- **R-SITEKEEP at a Dead-Right site** (round m2, w3; the single residue of R-SITEKEEP since
      round m5): a walk leaf (⊥, VML, de-reservation, ARL), a chain's raised node or (round m17,
      the former `deadRightP3D`) a DEAD-RIGHT-F step's dead borrow written strictly inside the
      node of a pending Dead-Right site (`Value.SiteDR`: the node holds a live reservation and
      is typed through Subtype-ReservedLoan-Dead-Right), the site's node strictly inside the field of the step's anchor `Q_K` (`hnK`). Proved elsewhere: RightForget and
      activation sites are never written inside (the walk order `Env.WalkNoSiteAbove`, a premise
      of `Env.PostWalkStep`, round m5, Route A′ of `reports/bc3-inv-siteinside-m4.md`);
      dead-borrow-type sites (`Value.SiteDB.writeBelow_m3w3`) and Dead-Right sites at or above the
      anchor (`Value.SiteDR.writeIn_fold_m3w3`: the write passes a fold) are kept. Inside the
      anchor's field the write changes the node's view (a ⊥/VML/de-reservation/ARL, or a raised
      header) and may replace the live reservation the node holds (upstream F6″ D4); no walk step
      realizes a Dead-Right site. Verdict: **UNKNOWN** — the Dead-Right merge residues are open,
      `reports/bc3-inv-deadright.md` (no existing invariant excludes Dead-Right typings of folded
      fields, §1.0). -/
  | leafInSiteDeadRight {Δ : TyVarCtx} {Γ : BC.LftCtx} {Tr : Nat → Lifetime → Prop} {Ω : Env}
      {i : Nat} {b : BC.Binder} {root out x v : Value} {τ : BC.Ty} {Q₀ Q₁ R Z : PathElems}
      (h : ((Env.PostWalkStepB D Δ Γ Tr Ω (Ω.update i out) ∨
        Env.PostWalkStepV D Δ Γ Tr Ω (Ω.update i out) ∨
        Env.PostWalkStepR D Δ Γ Tr Ω (Ω.update i out) ∨
        Env.PostWalkStepA D Δ Γ Tr Ω (Ω.update i out)) ∨
        ∃ u, Env.PostWalkStepCAt D Δ Γ Tr Ω i root out (Q₀ ++ Q₁ ++ Z) u x) ∨
        Env.PostWalkStepDR D Δ Γ Ω (Ω.update i out))
      (hout : (Ω.update i out).outFrames ≠ Ω.outFrames) {Γh : BC.LftCtx}
      (hget : Ω.bindings[i]? = some (b, root))
      (hw : Write root (Q₀ ++ Q₁ ++ Z) x out) (hZ : Z ≠ [])
      (hanc : root.TypeAnchor D Q₀ v τ)
      (hsite : Value.SiteDR D Δ Γh v τ Q₁)
      {Q_K P' : PathElems} {k' : Nat} {T' : String} {n' : Nat} {hd' : Option AdtHeader}
      {τs' : List BC.Ty} {vs' : List Value} {ηs' : List Lifetime} {ζ' : Option Lifetime}
      {φ' : Bool} (hWK : Q₀ ++ Q₁ ++ Z = Q_K ++ .field k' :: P')
      (hK : Read root Q_K (.adt T' n' false hd' τs' vs' ηs' ζ' φ'))
      (hnK : ¬ Q₀ ++ Q₁ <+: Q_K) :
      Env.WalkOpen D (Value.BelowPendingSite D Δ Γh out (Q₀ ++ Q₁ ++ R))
  /-- **R-EXITWRAP**, narrowed (round 37, `reports/bc3-inv-exitouter.md`): the activated arm of
      an End-exit WRAP writing in an outer frame carries the caller kill-steps, covers, frozen
      hidden lifetimes and outer-view kill-steps of a tracked family `L ⊆ Γ.frozen`, **given P3D
      at the step's source** (`Env.P3D D L Φ Ω`). The field arm is proved
      (`Env.ExitWrapStepField.killCarry`, F-N) and so is the activated arm's outer forms
      (`Call.Env.OuterFormsCarry.outerActWrap_oft`, F-H). Route: the activated twins of
      `KillCarry.outerWrapAt_unc`'s four fields (w1's `outerActWrap(_unc)`), the crossing premises
      from TU (`hP3.1`) at an anchor not deep below `⊥`, `deepCrossFact_exit` at a deep anchor.
      Verdict: TRUE-argued (medium) under the fixes F1/F2 of `reports/bc3-atk-r2736.md`.
      Round 53 (`reports/bc3-inv-kc1.md` KC-3, ADOPTED): with the carry-level premise
      (`Env.CarryLevels Z L`, `Z.Grows`); without it FALSE-argued once TU-D is gone (crate KD,
      `L 0 = {'e}`). Round m9: its former support `Env.ExitWrapStepAct.crossed_nonSubject` and
      that lemma's residue `actCrossedEntry` (KC-R3) are deleted — the residue was **FALSE as
      stated** (w4, `reports/bc3-w4-m9.md` §5 F3: at `Z := fun _ => ∅`, `Grows` holds trivially and
      crate KC gives a crossed borrow neither frozen at entry nor of dead image) and had no
      consumer. -/
  | exitWrapArm {Δ : TyVarCtx} {Γ : BC.LftCtx} {Ω Ω' : Env}
      (hinv : Env.SimInvariantCore D Δ Γ Ω) (hpre : Env.EndPinPremises D Δ Γ Ω)
      (h : Env.ExitWrapStepAct D Δ Γ Ω Ω') (hout : Ω'.outFrames ≠ Ω.outFrames)
      (L Φ : Nat → Finset Lifetime) (hL : ∀ k a, a ∈ L k → a ∈ Γ.frozen)
      {Z : Env.EntryFrozen} (hZ : Z.Grows) (hlev : Env.CarryLevels Z L)
      (hP3 : Env.P3D D L Φ Ω) :
      Env.WalkOpen D (Call.Env.KillCarryOld D Δ L Φ Γ Ω Γ Ω')

/-- TODO(selfref): **the open obligations of the post-phase walk** (`Env.WalkOpen`), the single
    open proof of the walk package. Verdicts per constructor: `walkP3DRest` (split round m3) and
    `exitWrapArm` (R-EXITWRAP) TRUE-argued, medium; `walkKillCarry`: the carry TRUE-argued, the
    P3 half UNKNOWN for chains; round 45 (F6″): `raiseLanded` (R-RAISE) TRUE-argued;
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
    `leafInSiteDeadRight`, widened to DEAD-RIGHT-F steps. -/
theorem Env.WalkOpen.residue_TODO {D : BC.DeclCtx} {p : Prop} (h : Env.WalkOpen D p) : p := by
  sorry

/-- **A pending site is kept by a write passing a fold inside its node** (round m3, w3): every
    site class (`Value.SiteRF.writeIn_fold_m3w3`, `Value.SiteAct.writeIn_fold_m3w3`,
    `Value.SiteDR.writeIn_fold_m3w3`, `Value.SiteDB.writeBelow_m3w3`). -/
theorem Value.BelowPendingSite.writeIn_siteFold_m3w3 {D : BC.DeclCtx} {Δ : TyVarCtx}
    {Γh : BC.LftCtx} {root out x v : Value} {τ : BC.Ty} {Q₀ Q₁ R Z Q_K P' : PathElems}
    {k' : Nat} {T' : String} {n' : Nat} {hd' : Option AdtHeader} {τs' : List BC.Ty}
    {vs' : List Value} {ηs' : List Lifetime} {ζ' : Option Lifetime} {φ' : Bool}
    (hw : Write root (Q₀ ++ Q₁ ++ Z) x out) (hZ : Z ≠ [])
    (hanc : root.TypeAnchor D Q₀ v τ) (hsite : Value.SiteAt D Δ Γh v τ Q₁)
    (hWK : Q₀ ++ Q₁ ++ Z = Q_K ++ .field k' :: P')
    (hK : Read root Q_K (.adt T' n' false hd' τs' vs' ηs' ζ' φ')) (hQK : Q₀ ++ Q₁ <+: Q_K)
    (hxH : x.HoldsLiveRes → ∀ m, Read root (Q₀ ++ Q₁ ++ Z) m → m.HoldsLiveRes) :
    Value.BelowPendingSite D Δ Γh out (Q₀ ++ Q₁ ++ R) := by
  obtain ⟨Zf, rfl⟩ := hQK
  have hZ' : Z = Zf ++ .field k' :: P' := by simpa [List.append_assoc] using hWK
  subst hZ'
  refine Value.BelowPendingSite.writeIn_fold_m3w3 hw hanc hsite (fun v' hwv hKv hx => ?_) hK
    hxH
  rcases hsite.cases_m2w3 with hs | hs | hs | hs
  · exact .inl (hs.writeIn_fold_m3w3 hwv hKv hx)
  · exact .inr (.inl (hs.writeIn_fold_m3w3 hwv hKv hx))
  · exact .inr (.inr (.inl (hs.writeIn_fold_m3w3 hwv hKv hx)))
  · exact .inr (.inr (.inr (hs.writeBelow_m3w3 hwv hZ hx)))

/-- **Under the walk order, a RightForget or activation site is kept** (round m5, Route A′): a
    step writing strictly inside a pending site's node of those classes is excluded by
    `Env.WalkNoSiteAbove` unless the write changes nothing. -/
theorem Value.BelowPendingSite.of_noSiteAbove_m5w3 {D : BC.DeclCtx} {Δ : TyVarCtx}
    {Γ : BC.LftCtx} {Ω : Env} {i : Nat} {b : BC.Binder} {root out x u v : Value} {τ : BC.Ty}
    {Q₀ Q₁ R Z : PathElems} (hNS : Env.WalkNoSiteAbove D Δ Γ Ω (Ω.update i out))
    {Γh : BC.LftCtx} (hΓh : Γh = Env.hctx Γ Ω) (hget : Ω.bindings[i]? = some (b, root))
    (hw : Write root (Q₀ ++ Q₁ ++ Z) x out) (hr : Read root (Q₀ ++ Q₁ ++ Z) u)
    (hZ : Z ≠ []) (hanc : root.TypeAnchor D Q₀ v τ)
    (hs : Value.SiteRF D Δ Γh v τ Q₁ ∨ Value.SiteAct D Δ Γh v τ Q₁) :
    Value.BelowPendingSite D Δ Γh out (Q₀ ++ Q₁ ++ R) := by
  by_cases hxu : x = u
  · subst hxu
    obtain rfl := Call.Write.same_of_read hr hw
    exact ⟨Q₀ ++ Q₁, R, rfl, Q₀, Q₁, v, τ, rfl, hanc,
      hs.elim (fun h => .inl h) fun h => .inr (.inl h)⟩
  · subst hΓh
    exact absurd ⟨Q₀, Q₁, v, τ, rfl, hanc, hs⟩
      (hNS i b root out x u _ hget rfl hw hr hxu (Q₀ ++ Q₁) Z rfl hZ)

/-- **R-SITEKEEP for a chain** (round m3, w3; round m5): the chain's raised node written strictly
    inside a pending site's node above `P` keeps a pending site: RightForget and activation sites
    by the walk order (`Value.BelowPendingSite.of_noSiteAbove_m5w3`), dead-borrow-type sites and
    sites at or above the chain's anchor through the anchor's fold
    (`Value.BelowPendingSite.writeIn_siteFold_m3w3`); otherwise the residue
    `Env.WalkOpen.leafInSiteDeadRight`. -/
theorem Env.WalkOpen.chainInPendingSite_m3w3 {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : BC.LftCtx}
    {Tr : Nat → Lifetime → Prop} {Ω : Env} {i : Nat} {root out u x : Value} {W : PathElems}
    (h : Env.PostWalkStepCAt D Δ Γ Tr Ω i root out W u x)
    (hNS : Env.WalkNoSiteAbove D Δ Γ Ω (Ω.update i out))
    (hout : (Ω.update i out).outFrames ≠ Ω.outFrames) {Γh : BC.LftCtx}
    (hΓh : Γh = Env.hctx Γ Ω) {P : PathElems}
    (hin : Value.WriteInPendingSite D Δ Γh root P W) :
    Value.BelowPendingSite D Δ Γh out P := by
  obtain ⟨⟨xn, hget⟩, hw, hr, hxH⟩ := h.facts_m3w3
  obtain ⟨Q, R, Z, rfl, rfl, hZ, Q₀, Q₁, v, τ, rfl, hanc, hsite⟩ := id hin
  obtain ⟨xn', Q_K, T, n, αs, θ₀, τs, vs, ηs, ζ, φ, k, hk, R', P₁, f', c, lf, hW, -, -, -, -, hrK,
    -⟩ := id h
  have hxH' : x.HoldsLiveRes → ∀ m, Read root (Q₀ ++ Q₁ ++ Z) m → m.HoldsLiveRes :=
    fun hx => absurd hx hxH
  rcases hsite.cases_m2w3 with hs | hs | hs | hs
  · exact Value.BelowPendingSite.of_noSiteAbove_m5w3 hNS hΓh hget hw hr hZ hanc (.inl hs)
  · exact Value.BelowPendingSite.of_noSiteAbove_m5w3 hNS hΓh hget hw hr hZ hanc (.inr hs)
  · by_cases hQK : Q₀ ++ Q₁ <+: Q_K
    · exact Value.BelowPendingSite.writeIn_siteFold_m3w3 hw hZ hanc hsite hW hrK hQK hxH'
    · exact Env.WalkOpen.residue_TODO
        (.leafInSiteDeadRight (.inl (.inr ⟨u, h⟩)) hout hget hw hZ hanc hs hW hrK hQK)
  · exact Value.BelowPendingSite.writeIn_m3w3 hw hZ hanc hsite
      (fun v' hwv hx => .inr (.inr (.inr (hs.writeBelow_m3w3 hwv hZ hx)))) hxH'

/-- **R-SITEKEEP** (round m1, w3; what `Env.OuterLoansLandedDNext.leaf_m1w3` and
    `Env.TrackedCrossPromiseNext.leaf_m1w3` leave open): a leaf (⊥, VML, de-reservation, ARL)
    written in an outer frame strictly inside the node of a pending realization site above the
    position `P` (`Value.WriteInPendingSite`) keeps a pending site above `P`. Round m5: RightForget
    and activation sites by the walk order (`Value.BelowPendingSite.of_noSiteAbove_m5w3`),
    dead-borrow-type sites and Dead-Right sites at or above the walk's anchor `Q_K` (`hK`: the
    leaf is written in a field of the fold at `Q_K`) by round m3's transports; the rest is the
    residue `Env.WalkOpen.leafInSiteDeadRight`. -/
theorem Env.WalkOpen.leafInPendingSite_m2w3 {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : BC.LftCtx}
    {Tr : Nat → Lifetime → Prop} {Ω : Env} {i : Nat} {b : BC.Binder} {root out x u : Value}
    (h : (Env.PostWalkStepB D Δ Γ Tr Ω (Ω.update i out) ∨
      Env.PostWalkStepV D Δ Γ Tr Ω (Ω.update i out) ∨
      Env.PostWalkStepR D Δ Γ Tr Ω (Ω.update i out) ∨
      Env.PostWalkStepA D Δ Γ Tr Ω (Ω.update i out)) ∨
      Env.PostWalkStepDR D Δ Γ Ω (Ω.update i out))
    (hNS : Env.WalkNoSiteAbove D Δ Γ Ω (Ω.update i out))
    (hout : (Ω.update i out).outFrames ≠ Ω.outFrames) {Γh : BC.LftCtx}
    (hΓh : Γh = Env.hctx Γ Ω)
    (hget : Ω.bindings[i]? = some (b, root)) {W P : PathElems}
    (hw : Write root W x out) (hr : Read root W u) (hxH : ¬ x.HoldsLiveRes)
    (hK : ∃ (Q_K P' : PathElems) (k' : Nat) (T' : String) (n' : Nat) (hd' : Option AdtHeader)
      (τs' : List BC.Ty) (vs' : List Value) (ηs' : List Lifetime) (ζ' : Option Lifetime)
      (φ' : Bool), W = Q_K ++ .field k' :: P' ∧
        Read root Q_K (.adt T' n' false hd' τs' vs' ηs' ζ' φ'))
    (hin : Value.WriteInPendingSite D Δ Γh root P W) :
    Value.BelowPendingSite D Δ Γh out P := by
  obtain ⟨Q, R, Z, rfl, rfl, hZ, Q₀, Q₁, v, τ, rfl, hanc, hsite⟩ := hin
  obtain ⟨Q_K, P', k', T', n', hd', τs', vs', ηs', ζ', φ', hWK, hKr⟩ := hK
  have hxH' : x.HoldsLiveRes → ∀ m, Read root (Q₀ ++ Q₁ ++ Z) m → m.HoldsLiveRes :=
    fun hx => absurd hx hxH
  rcases hsite.cases_m2w3 with hs | hs | hs | hs
  · exact Value.BelowPendingSite.of_noSiteAbove_m5w3 hNS hΓh hget hw hr hZ hanc (.inl hs)
  · exact Value.BelowPendingSite.of_noSiteAbove_m5w3 hNS hΓh hget hw hr hZ hanc (.inr hs)
  · by_cases hQK : Q₀ ++ Q₁ <+: Q_K
    · exact Value.BelowPendingSite.writeIn_siteFold_m3w3 hw hZ hanc hsite hWK hKr hQK hxH'
    · exact Env.WalkOpen.residue_TODO
        (.leafInSiteDeadRight (h.imp_left .inl) hout hget hw hZ hanc hs hWK hKr hQK)
  · exact Value.BelowPendingSite.writeIn_m3w3 hw hZ hanc hsite
      (fun v' hwv hx => .inr (.inr (.inr (hs.writeBelow_m3w3 hwv hZ hx)))) hxH'

/-- **A write at a pending site's own node keeping its children keeps its subject landed or
    pending** (round m8, w3): `Env.WalkRealizeOk`, or the write changes nothing. Replaces the
    residue `realizeAtSiteLanded`. -/
theorem Env.WalkRealizeOk.landed_m8w3 {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : BC.LftCtx}
    {Ω : Env} {i : Nat} {b : BC.Binder} {root out x u : Value} {P : PathElems}
    (hRO : Env.WalkRealizeOk D Δ Γ Ω (Ω.update i out)) {Γh : BC.LftCtx}
    (hΓh : Γh = Env.hctx Γ Ω) (hget : Ω.bindings[i]? = some (b, root))
    (hw : Write root P x out) (hr : Read root P u) (hsame : ∀ e, x.childAt e = u.childAt e)
    (hsite : Value.PendingSite D Δ Γh root P) {a : Lifetime} (hl₀ : root.LandSubjectAt P a)
    (hlift : root.LandedAt D Ω P a → out.LandedAt D Ω P a) (ha : a ∉ Γ.frozen) :
    out.LandedAt D Ω P a ∨ Value.BelowPendingSite D Δ Γh out P := by
  by_cases hxu : x = u
  · subst hxu
    obtain rfl := Call.Write.same_of_read hr hw
    exact .inr ⟨P, [], by simp, hsite⟩
  · subst hΓh
    exact .inl (hlift ((hRO i b root out x u P hget rfl hw hr hxu hsame hsite).1 a hl₀ ha))

/-- **A write at a pending site's own node keeping its children keeps a promise subject there
    promise-landed or pending** (round m8, w3): as `Env.WalkRealizeOk.landed_m8w3`. Replaces the
    residue `realizeAtSitePromise`. -/
theorem Env.WalkRealizeOk.promise_m8w3 {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : BC.LftCtx}
    {Ω : Env} {i : Nat} {b : BC.Binder} {root out x u : Value} {S X : PathElems}
    (hRO : Env.WalkRealizeOk D Δ Γ Ω (Ω.update i out)) {Γh : BC.LftCtx}
    (hΓh : Γh = Env.hctx Γ Ω) (hget : Ω.bindings[i]? = some (b, root))
    (hw : Write root (S ++ .deref :: X) x out) (hr : Read root (S ++ .deref :: X) u)
    (hsame : ∀ e, x.childAt e = u.childAt e)
    (hsite : Value.PendingSite D Δ Γh root (S ++ .deref :: X)) {ℓ : LoanId} {α₀ a : Lifetime}
    {α : Option Lifetime} {τ_p_0 τ_p : BC.Ty} {w w' : Value}
    (hmr : Read root S (.mutBorrow ℓ α₀ α τ_p_0 τ_p w)) (he₀ : root.ExposedMB D S)
    (hl₀ : w.LandSubjectAt X a)
    (hlift : Value.PromiseLanded D Ω root S w τ_p X a →
      Value.PromiseLanded D Ω out S w' τ_p X a) (ha : a ∉ Γ.frozen) :
    Value.PromiseLanded D Ω out S w' τ_p X a ∨
      Value.BelowPendingSite D Δ Γh out (S ++ .deref :: X) := by
  by_cases hxu : x = u
  · subst hxu
    obtain rfl := Call.Write.same_of_read hr hw
    exact .inr ⟨_, [], by simp, hsite⟩
  · subst hΓh
    exact .inl (hlift ((hRO i b root out x u _ hget rfl hw hr hxu hsame hsite).2 S X ℓ α₀ α
      τ_p_0 τ_p w a rfl hmr he₀ hl₀ ha))

/-- **Two single-binding updates giving the same environment** update the same binding with the
    same value, or the second leaves its binding unchanged. -/
theorem Env.update_eq_m8w3 {Ω : Env} {i i' : Nat} {b b' : BC.Binder} {root root' out out' : Value}
    (hget : Ω.bindings[i]? = some (b, root)) (hget' : Ω.bindings[i']? = some (b', root'))
    (he : Ω.update i out = Ω.update i' out') :
    (i' = i ∧ root' = root ∧ out' = out) ∨ out' = root' := by
  have h1 := congrArg (fun E : Env => E.bindings[i']?) he
  simp only [Env.bindings_update Ω i out hget, Env.bindings_update Ω i' out' hget'] at h1
  by_cases hii : i' = i
  · subst hii
    rw [hget] at hget'
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj hget')
    have hlt : i' < Ω.bindings.length := (List.getElem?_eq_some_iff.mp hget).1
    rw [List.getElem?_set_self hlt, List.getElem?_set_self hlt] at h1
    exact .inl ⟨rfl, rfl, (Prod.mk.inj (Option.some.inj h1)).2.symm⟩
  · have hlt : i' < Ω.bindings.length := (List.getElem?_eq_some_iff.mp hget').1
    rw [List.getElem?_set_ne (Ne.symm hii), hget', List.getElem?_set_self hlt] at h1
    exact .inr (Prod.mk.inj (Option.some.inj h1)).2.symm

/-- **A write keeping the children of the node it rewrites changes nothing off the prefixes of
    its path**: any other write giving the same value at a path where it changes the node lies at
    a prefix of it. -/
theorem Write.prefix_of_sameChildren_m8w3 {root out x₀ u₀ x u : Value} {W₀ W : PathElems}
    (hw₀ : Write root W₀ x₀ out) (hr₀ : Read root W₀ u₀)
    (hc : ∀ e, x₀.childAt e = u₀.childAt e) (hw : Write root W x out) (hr : Read root W u)
    (hxu : x ≠ u) : W <+: W₀ := by
  obtain ⟨m', hm', hcase⟩ := Write.read_same_tuD hw₀ hr₀ hc hr
  obtain rfl := Read.det hm' hw.readback
  rcases hcase with ⟨rfl, -, -⟩ | rfl | ⟨Z, rfl, -, -⟩
  · exact List.prefix_rfl
  · exact absurd rfl hxu
  · exact List.prefix_append _ _

/-- **A same-children rewrite is the only same-children change of its write**: a write at a path
    `W` keeping the children there, giving the same value as a write at `W₀` changing its node,
    is at `W₀`. -/
theorem Write.eq_of_sameChildren_m8w3 {root out x₀ u₀ x u : Value} {W₀ W : PathElems}
    (hw₀ : Write root W₀ x₀ out) (hr₀ : Read root W₀ u₀)
    (hc₀ : ∀ e, x₀.childAt e = u₀.childAt e) (hxu₀ : x₀ ≠ u₀) (hw : Write root W x out)
    (hr : Read root W u) (hc : ∀ e, x.childAt e = u.childAt e) (hxu : x ≠ u) : W = W₀ := by
  obtain ⟨Z, rfl⟩ := Write.prefix_of_sameChildren_m8w3 hw₀ hr₀ hc₀ hw hr hxu
  cases Z with
  | nil => exact (List.append_nil W).symm
  | cons e Z =>
      exfalso
      obtain ⟨m, hm, hrest⟩ := Read.split hw₀.readback
      obtain rfl := Read.det hm hw.readback
      obtain ⟨c, hce, hrc⟩ := Read.cons_iff.mp hrest
      rw [hc e] at hce
      exact hxu₀ (Read.det (hr.append (Read.cons_iff.mpr ⟨c, hce, hrc⟩)) hr₀)

/-- **The walk order for a same-children rewrite** (round m8, the de-reservation): no pending
    RightForget or activation site strictly above its path gives `Env.WalkNoSiteAbove`. -/
theorem Env.WalkNoSiteAbove.of_sameChildren_m8w3 {D : BC.DeclCtx} {Δ : TyVarCtx}
    {Γ : BC.LftCtx} {Ω : Env} {i : Nat} {b : BC.Binder} {root out x₀ u₀ : Value}
    {W₀ : PathElems} (hget : Ω.bindings[i]? = some (b, root)) (hw₀ : Write root W₀ x₀ out)
    (hr₀ : Read root W₀ u₀) (hc : ∀ e, x₀.childAt e = u₀.childAt e)
    (hno : ∀ Q Z, W₀ = Q ++ Z → Z ≠ [] → ¬ Value.PendingSiteRA D Δ (Env.hctx Γ Ω) root Q) :
    Env.WalkNoSiteAbove D Δ Γ Ω (Ω.update i out) := by
  intro i' b' root' out' x u W hget' he hw hr hxu Q Z hWQ hZ
  rcases Env.update_eq_m8w3 hget hget' he with ⟨rfl, rfl, rfl⟩ | rfl
  · obtain ⟨Y, hY⟩ := Write.prefix_of_sameChildren_m8w3 hw₀ hr₀ hc hw hr hxu
    exact hno Q (Z ++ Y) (by rw [← hY, hWQ, List.append_assoc]) (by simp [hZ])
  · exact absurd (Read.det hw.readback hr) hxu

/-- **The realization premise for a same-children rewrite whose node's subjects are landed**
    (round m8, the de-reservation at an activation site whose subjects are landed). -/
theorem Env.WalkRealizeOk.of_sameChildren_m8w3 {D : BC.DeclCtx} {Δ : TyVarCtx}
    {Γ : BC.LftCtx} {Ω : Env} {i : Nat} {b : BC.Binder} {root out x₀ u₀ : Value}
    {W₀ : PathElems} (hget : Ω.bindings[i]? = some (b, root)) (hw₀ : Write root W₀ x₀ out)
    (hr₀ : Read root W₀ u₀) (hc : ∀ e, x₀.childAt e = u₀.childAt e) (hxu₀ : x₀ ≠ u₀)
    (hland : (∀ a, root.LandSubjectAt W₀ a → a ∉ Γ.frozen → root.LandedAt D Ω W₀ a) ∧
      ∀ (S X : PathElems) (ℓ : LoanId) (α₀ : Lifetime) (α : Option Lifetime)
        (τ_p_0 τ_p : BC.Ty) (w : Value) (a : Lifetime), W₀ = S ++ .deref :: X →
        Read root S (.mutBorrow ℓ α₀ α τ_p_0 τ_p w) → root.ExposedMB D S →
        w.LandSubjectAt X a → a ∉ Γ.frozen → Value.PromiseLanded D Ω root S w τ_p X a) :
    Env.WalkRealizeOk D Δ Γ Ω (Ω.update i out) := by
  intro i' b' root' out' x u W hget' he hw hr hxu hsame _
  rcases Env.update_eq_m8w3 hget hget' he with ⟨rfl, rfl, rfl⟩ | rfl
  · obtain rfl := Write.eq_of_sameChildren_m8w3 hw₀ hr₀ hc hxu₀ hw hr hsame hxu
    exact hland
  · exact absurd (Read.det hw.readback hr) hxu

/-- **No write strictly inside a node yields the VML over that node** (round m9, the size
    argument; round m16: any future type, for a node that is no VML — a write inside a node keeps
    its constructor). -/
theorem Write.not_vml_self_m9w3 {u x : Value} {e : PathElem} {Z : PathElems} {ρ : Lifetime}
    {τ_N : BC.Ty} (hu : ∀ a b w τ τs, u ≠ .virtualMutLoan a b w τ τs)
    (hw : Write u (e :: Z) x (.virtualMutLoan ρ ρ u τ_N [])) : False := by
  cases hw with
  | virtualMutLoan hv _ hout _ => exact hu _ _ _ _ _ hv
  | _ =>
      first
        | (rename_i h; cases h; done)
        | (subst_vars; simp_all)

/-- **A leaf write changes nothing off the prefixes of its path** (round m9): when the new node
    is not the old one written strictly inside (`hnot`), any write giving the same value at a
    path where it changes the node lies at a prefix of the leaf's path. -/
theorem Write.prefix_of_leaf_m9w3 {root out x₀ u₀ x u : Value} {W₀ W : PathElems}
    (hw₀ : Write root W₀ x₀ out) (hr₀ : Read root W₀ u₀)
    (hnot : ∀ e Z y, ¬ Write u₀ (e :: Z) y x₀) (hw : Write root W x out) (hr : Read root W u)
    (hxu : x ≠ u) : W <+: W₀ := by
  by_cases hWW : W₀ <+: W
  · obtain ⟨Z, rfl⟩ := hWW
    cases Z with
    | nil => exact (List.append_nil W₀).symm ▸ List.prefix_rfl
    | cons e Z =>
        exfalso
        obtain ⟨v₁, v₁', hr₁, hw₁, hw₁'⟩ := Write.split hw
        obtain rfl := Read.det hr₁ hr₀
        obtain rfl := Read.det hw₁'.readback hw₀.readback
        exact hnot e Z x hw₁
  · obtain ⟨n', hn', hcase⟩ := Write.read_not_below_tuD hw₀ hr hWW
    obtain rfl := Read.det hn' hw.readback
    rcases hcase with rfl | ⟨Z, rfl, -, -⟩
    · exact absurd rfl hxu
    · exact List.prefix_append _ _

/-- **The walk order for a leaf write** (round m9): as `Env.WalkNoSiteAbove.of_sameChildren_m8w3`,
    for a leaf not obtained by writing strictly inside the old node. -/
theorem Env.WalkNoSiteAbove.of_leaf_m9w3 {D : BC.DeclCtx} {Δ : TyVarCtx}
    {Γ : BC.LftCtx} {Ω : Env} {i : Nat} {b : BC.Binder} {root out x₀ u₀ : Value}
    {W₀ : PathElems} (hget : Ω.bindings[i]? = some (b, root)) (hw₀ : Write root W₀ x₀ out)
    (hr₀ : Read root W₀ u₀) (hnot : ∀ e Z y, ¬ Write u₀ (e :: Z) y x₀)
    (hno : ∀ Q Z, W₀ = Q ++ Z → Z ≠ [] → ¬ Value.PendingSiteRA D Δ (Env.hctx Γ Ω) root Q) :
    Env.WalkNoSiteAbove D Δ Γ Ω (Ω.update i out) := by
  intro i' b' root' out' x u W hget' he hw hr hxu Q Z hWQ hZ
  rcases Env.update_eq_m8w3 hget hget' he with ⟨rfl, rfl, rfl⟩ | rfl
  · obtain ⟨Y, hY⟩ := Write.prefix_of_leaf_m9w3 hw₀ hr₀ hnot hw hr hxu
    exact hno Q (Z ++ Y) (by rw [← hY, hWQ, List.append_assoc]) (by simp [hZ])
  · exact absurd (Read.det hw.readback hr) hxu

/-- **A VML leaf satisfies the realization premise vacuously** (round m9, the size argument): no
    node it changes keeps its children — at the leaf, the VML's only child is the old node; above
    it, a kept child would read the old node back at the leaf. -/
theorem Env.WalkRealizeOk.of_vml_m9w3 {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : BC.LftCtx}
    {Ω : Env} {i : Nat} {b : BC.Binder} {root out N : Value} {ρ : Lifetime} {τ_N : BC.Ty}
    {W₀ : PathElems} (hget : Ω.bindings[i]? = some (b, root))
    (hw₀ : Write root W₀ (.virtualMutLoan ρ ρ N τ_N []) out) (hr₀ : Read root W₀ N)
    (hnot : ∀ e Z y, ¬ Write N (e :: Z) y (.virtualMutLoan ρ ρ N τ_N [])) :
    Env.WalkRealizeOk D Δ Γ Ω (Ω.update i out) := by
  intro i' b' root' out' x u W hget' he hw hr hxu hsame _
  rcases Env.update_eq_m8w3 hget hget' he with ⟨rfl, rfl, rfl⟩ | rfl
  · exfalso
    have hne : (Value.virtualMutLoan ρ ρ N τ_N []) ≠ N := fun h => by
      have h' := congrArg sizeOf h
      simp at h'
      omega
    obtain ⟨Z, rfl⟩ := Write.prefix_of_leaf_m9w3 hw₀ hr₀ hnot hw hr hxu
    cases Z with
    | nil =>
        rw [List.append_nil] at hw₀ hr₀
        obtain rfl := Read.det hw.readback hw₀.readback
        obtain rfl := Read.det hr hr₀
        have hc := hsame .loan
        simp only [Value.childAt] at hc
        have hlt := Value.sizeOf_childAt hc.symm
        omega
    | cons e Z =>
        obtain ⟨m, hm, hrest⟩ := Read.split hw₀.readback
        obtain rfl := Read.det hm hw.readback
        obtain ⟨c, hce, hrc⟩ := Read.cons_iff.mp hrest
        rw [hsame e] at hce
        exact hne (Read.det (hr.append (Read.cons_iff.mpr ⟨c, hce, hrc⟩)) hr₀)
  · exact absurd (Read.det hw.readback hr) hxu

/-- **A leaf keeping none of its node's children satisfies the realization premise vacuously**
    (round m9): no node the write changes keeps its children — at the leaf by `hns`; above it,
    a kept child would read the old node back at the leaf (`hne`). -/
theorem Env.WalkRealizeOk.of_leaf_m9w3 {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : BC.LftCtx}
    {Ω : Env} {i : Nat} {b : BC.Binder} {root out x₀ u₀ : Value} {W₀ : PathElems}
    (hget : Ω.bindings[i]? = some (b, root)) (hw₀ : Write root W₀ x₀ out)
    (hr₀ : Read root W₀ u₀) (hnot : ∀ e Z y, ¬ Write u₀ (e :: Z) y x₀) (hne : x₀ ≠ u₀)
    (hns : ¬ ∀ e, x₀.childAt e = u₀.childAt e) :
    Env.WalkRealizeOk D Δ Γ Ω (Ω.update i out) := by
  intro i' b' root' out' x u W hget' he hw hr hxu hsame _
  rcases Env.update_eq_m8w3 hget hget' he with ⟨rfl, rfl, rfl⟩ | rfl
  · exfalso
    obtain ⟨Z, rfl⟩ := Write.prefix_of_leaf_m9w3 hw₀ hr₀ hnot hw hr hxu
    cases Z with
    | nil =>
        rw [List.append_nil] at hw₀ hr₀
        obtain rfl := Read.det hw.readback hw₀.readback
        obtain rfl := Read.det hr hr₀
        exact hns hsame
    | cons e Z =>
        obtain ⟨m, hm, hrest⟩ := Read.split hw₀.readback
        obtain rfl := Read.det hm hw.readback
        obtain ⟨c, hce, hrc⟩ := Read.cons_iff.mp hrest
        rw [hsame e] at hce
        exact hne (Read.det (hr.append (Read.cons_iff.mpr ⟨c, hce, hrc⟩)) hr₀)
  · exact absurd (Read.det hw.readback hr) hxu

/-- **No write strictly inside a live reservation yields an activated reserved loan.** -/
theorem Write.not_arl_of_resLoan_m9w3 {ℓ : LoanId} {α₀ β₀ : Lifetime} {α β α' β' : Option Lifetime}
    {τ_p τ_f τ_p' τ_c' X : BC.Ty} {v_c N y : Value} {vis : Bool} {τs_l : List BC.Ty}
    {e : PathElem} {Z : PathElems}
    (hw : Write (.resLoan true ℓ α₀ α τ_p v_c vis β₀ β τ_f τs_l) (e :: Z) y
      (.activatedResLoan α' τ_p' τ_c' β' X N)) : False := by
  cases hw with
  | _ =>
      first
        | (rename_i h; cases h; done)
        | (subst_vars; simp_all)

/-- **An ARL wrap of a live reservation keeps none of its children** (its only child is the
    reservation itself, strictly larger than the reservation's content). -/
theorem Value.arl_not_sameChildren_m9w3 {ℓ : LoanId} {α₀ β₀ : Lifetime}
    {α β α' β' : Option Lifetime} {τ_p τ_f τ_p' τ_c' X : BC.Ty} {v_c : Value} {vis : Bool}
    {τs_l : List BC.Ty} :
    ¬ ∀ e, (Value.activatedResLoan α' τ_p' τ_c' β' X
        (.resLoan true ℓ α₀ α τ_p v_c vis β₀ β τ_f τs_l)).childAt e =
      (Value.resLoan true ℓ α₀ α τ_p v_c vis β₀ β τ_f τs_l).childAt e := by
  intro h
  have hc := h .loan
  simp only [Value.childAt, Option.some.injEq] at hc
  have h' := congrArg sizeOf hc
  simp at h'
  omega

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

/-- **The terminal WRAP of the End exit in an outer frame carries the caller kill-steps under P3D**
    (design R27.36 §2.6, `Env.exitStep_outerKillCarry` with the `P3D` premise). The field arm by
    `Env.ExitWrapStepField.killCarry`; the activated arm's outer forms by
    `Call.Env.OuterFormsCarry.outerActWrap_oft`, its other fields the residue
    `Env.WalkOpen.exitWrapArm`. The cascade arm of the former statement stays in
    `Env.exitStep_outerKillCarry_TODO` until P3D is threaded to the exit pass (w1's E1). -/
theorem Env.exitStep_outerKillCarry {Δ : TyVarCtx} {Γ : BC.LftCtx} {Ω Ω' : Env}
    (hinv : Env.SimInvariantCore D Δ Γ Ω) (hpre : Env.EndPinPremises D Δ Γ Ω)
    (h : Env.ExitWrapStep D Δ Γ Ω Ω') (hout : Ω'.outFrames ≠ Ω.outFrames)
    (L Φ : Nat → Finset Lifetime) (hL : ∀ k a, a ∈ L k → a ∈ Γ.frozen)
    {Z : Env.EntryFrozen} (hZ : Z.Grows) (hlev : Env.CarryLevels Z L)
    (hP3 : Env.P3D D L Φ Ω) : Call.Env.KillCarry D Δ L Φ Γ Ω Γ Ω' := by
  obtain ⟨-, -, -, -, -, hh, ha, -⟩ := h.facts hinv hpre
  rcases h with hA | hF
  · have hold := Env.WalkOpen.residue_TODO (.exitWrapArm hinv hpre hA hout L Φ hL hZ hlev hP3)
    obtain ⟨i, x, root, out, Q, u, c, c', τ_s, P, n, τ_b, hget, -, hrK, hwK, hs, hc, -, -, hrc,
      hwP, -, -, -, -, -, -, -, hcH, rfl⟩ := hA
    have hi : Ω.curFrame.bindings.length ≤ i := by
      by_contra hlt
      exact hout (Env.outFrames_update_of_lt Ω i out (Nat.lt_of_not_le hlt))
    have hl : Ω.lookup i = some root := by simp [Env.lookup, hget]
    exact Call.Env.KillCarry.ofOld hold
      (Call.Env.OuterFormsCarry.outerActWrap_oft hl hrK hwK hs hc hrc hwP hh ha (hcH hi))
  · exact hF.killCarry hinv hpre L Φ Γ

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
