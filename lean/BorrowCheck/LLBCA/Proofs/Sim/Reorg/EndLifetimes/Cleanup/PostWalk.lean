module

public import BorrowCheck.LLBCA.Proofs.Sim.Reorg.EndLifetimes.Cleanup.Wrap
public import BorrowCheck.LLBCA.Proofs.Sim.Reorg.EndLifetimes.Cleanup.WalkGate
public import BorrowCheck.LLBCA.Proofs.Sim.Reorg.FoldLeafStep
public import BorrowCheck.LLBCA.Proofs.Sim.Reorg.EndLifetimes.ExitWrapStep
public import BorrowCheck.LLBCA.Proofs.Sim.Reorg.EndLifetimes.ExitWrapCarry
public import BorrowCheck.LLBCA.Proofs.Sim.Environment.DeepBot
public import BorrowCheck.LLBCA.Proofs.Sim.Call.Frame.TrackedUncrossableCore
public import BorrowCheck.LLBCA.Proofs.Sim.Reorg.EndLifetimes.ExitKit
public import BorrowCheck.LLBCA.Proofs.Sim.Reorg.EndLifetimes.Cleanup.WalkUnburied
public import BorrowCheck.LLBCA.Proofs.Sim.Reorg.EndLifetimes.Cleanup.WalkMeasureArl
public import BorrowCheck.LLBCA.Proofs.Sim.Call.Frame.CarryLevels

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
    `τ_b`, or the self-typed virtual mutable loan of lifetime `ρ`; F6″ (`reports/bc3-design-f6b.md`
    §9.3.1): or the de-reserved loan `RL(false)` (current future erased) replacing a live
    reservation `RL(true)` with the same fields (`res`); or (ARL-WRAP, w3 round 46) an activated
    reserved loan `ARL(α', τ_p', τ_c', β', X, c)` wrapping it (`arl`). -/
inductive Value.WrapLeaf
  | bot (τ_b : BC.Value)
  | vml (ρ : Lifetime)
  | res (ℓ : LoanId) (α₀ : Lifetime) (τ_p : BC.Value) (v_c : Value) (vis : Bool) (β₀ : Lifetime)
      (β : Option Lifetime) (τ_f : BC.Value) (τs_l : List BC.Value)
  | arl (α' : Option Lifetime) (τ_p' τ_c' : BC.Value) (β' : Option Lifetime) (X : BC.Value)

/-- The written node, over the wrapped node `c` (a `res` leaf replaces `c`, keeping its
    content). -/
def Value.WrapLeaf.node : Value.WrapLeaf → Value → Value
  | .bot τ_b, c => .bot (some c) τ_b
  | .vml ρ, c => .virtualMutLoan ρ ρ c c.toBC []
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
  | vml ρ => simp [Value.WrapLeaf.node, Value.openMbCount]
  | res | arl => exact hw.elim

/-- Proof-only: **a mutable borrow off a `⊥` and off a VML in `c`** (the trigger a walk step
    wraps; it makes the measure decrease). -/
def Value.HasOpenMb (c : Value) : Prop :=
  ∃ (R : PathElems) (ℓ : LoanId) (α₀ : Lifetime) (α : Option Lifetime) (τ_p_0 τ_p : BC.Value)
    (w : Value), Read c R (.mutBorrow ℓ α₀ α τ_p_0 τ_p w) ∧ PathElem.bot ∉ R ∧ c.NoVmlAlong R

/-- Proof-only (R-NF, F6″ §9.3.3–§9.4): **the path `R` of a value `v` of type `τ` passes a named
    type-level `mut_loan` layer over a node that is not forgettable at `inside = true`** (a layer
    MutableLoan-Right types): the crossing walk reaches the layer `mut_loan ρ σ` at `R₁`
    (`Value.StructAtD D false`) and the node `N` read there has `¬ Forgettable(true, N.toBC)`. -/
def Value.NamedRightAlong (D : BC.DeclCtx) (Δ : TyVarCtx) (Γ : BC.LftCtx) (Α : BC.LftSet)
    (v : Value) (τ : BC.Value) (R : PathElems) : Prop :=
  ∃ (R₁ R₂ : PathElems) (N : Value) (ρ : Lifetime) (σ : BC.Value), R = R₁ ++ R₂ ∧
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
      lifetimes and types valid, `K'` well formed, and `N` holding a live reservation (round 48,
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
  | leafBot {Α : BC.LftSet} {T : String} {n : Nat} {αs : List (Option Lifetime)} {θ : BC.Value}
      {τs τs' : List BC.Value} {vs : List Value} {ηs : List Lifetime} {ζ : Option Lifetime}
      {φ : Bool} {k : Nat} (hk : k < vs.length) {P : PathElems} {c f' : Value}
      {τ_b A : BC.Value} :
      BC.Subtype D Δ.toBC Γ ∅ (.adt T (αs.map BC.LftVar.ofOpt) τs)
        (.adt T (αs.map BC.LftVar.ofOpt) τs') →
      (∀ j (hj : j < τs.length) (hj' : j < τs'.length), BC.Compat D τs[j] τs'[j]) →
      (∀ τ ∈ τs', τ.AllValidLifetimes Γ) →
      (Value.adt T n false (some (αs, θ)) τs vs ηs ζ φ).WellFormed D Δ Γ Α →
      vs[k].LoanSpineAlong false P → Read vs[k] P c → Write vs[k] P (.bot (some c) τ_b) f' →
      (∀ T_d, D.HasTypeDecl T T_d →
        ∀ (hk' : k < (T_d.fieldTypes n αs τs' (ηs.map some)).length),
          Value.StructAtD D true vs[k] (T_d.fieldTypes n αs τs' (ηs.map some))[k] P (.bot A) ∧
          (T_d.fieldTypes n αs τs' (ηs.map some))[k].WellFormed D Δ.toBC) →
      BC.Compat D A (.bot τ_b) →
      c.WellFormed D Δ Γ (Value.alphaAt Γ Α vs[k] P) →
      Forgettable D Δ Γ (Value.alphaAt Γ Α vs[k] P) false c →
      CompatType D c τ_b → BC.Value.WellFormed D Δ.toBC τ_b →
      (Value.adt T n false (some (αs, θ)) τs' (vs.set k f') ηs ζ φ).WellFormed D Δ Γ Α →
      Value.RaiseWrap D Δ Γ Α (.adt T n false (some (αs, θ)) τs vs ηs ζ φ)
        (.adt T n false (some (αs, θ)) τs' (vs.set k f') ηs ζ φ) (.field k :: P) c (.bot τ_b)
  | leafVml {Α : BC.LftSet} {T : String} {n : Nat} {αs : List (Option Lifetime)} {θ : BC.Value}
      {τs τs' : List BC.Value} {vs : List Value} {ηs : List Lifetime} {ζ : Option Lifetime}
      {φ : Bool} {k : Nat} (hk : k < vs.length) {P : PathElems} {N f' : Value} {ρ : Lifetime} :
      BC.Subtype D Δ.toBC Γ ∅ (.adt T (αs.map BC.LftVar.ofOpt) τs)
        (.adt T (αs.map BC.LftVar.ofOpt) τs') →
      (∀ j (hj : j < τs.length) (hj' : j < τs'.length), BC.Compat D τs[j] τs'[j]) →
      (∀ τ ∈ τs', τ.AllValidLifetimes Γ) →
      (Value.adt T n false (some (αs, θ)) τs vs ηs ζ φ).WellFormed D Δ Γ Α →
      vs[k].LoanSpineAlong false P → Read vs[k] P N →
      Write vs[k] P (.virtualMutLoan ρ ρ N N.toBC []) f' →
      (∀ T_d, D.HasTypeDecl T T_d →
        ∀ (hk' : k < (T_d.fieldTypes n αs τs' (ηs.map some)).length),
          ∃ τ', Value.StructAtD D true vs[k] (T_d.fieldTypes n αs τs' (ηs.map some))[k] P
            (.mutLoan (some (.free ρ)) τ')) →
      BC.LftLive Γ ρ →
      Forgettable D Δ Γ (Value.alphaAt Γ Α vs[k] P) true N →
      (Value.adt T n false (some (αs, θ)) τs' (vs.set k f') ηs ζ φ).WellFormed D Δ Γ Α →
      Value.RaiseWrap D Δ Γ Α (.adt T n false (some (αs, θ)) τs vs ηs ζ φ)
        (.adt T n false (some (αs, θ)) τs' (vs.set k f') ηs ζ φ) (.field k :: P) N (.vml ρ)
  | leafRes {Α : BC.LftSet} {T : String} {n : Nat} {αs : List (Option Lifetime)} {θ : BC.Value}
      {τs τs' : List BC.Value} {vs : List Value} {ηs : List Lifetime} {ζ : Option Lifetime}
      {φ : Bool} {k : Nat} (hk : k < vs.length) {P : PathElems} {f' : Value} {ℓ : LoanId}
      {α₀ : Lifetime} {α : Option Lifetime} {τ_p : BC.Value} {v_c : Value} {vis : Bool}
      {β₀ : Lifetime} {β : Option Lifetime} {τ_f : BC.Value} {τs_l : List BC.Value} :
      BC.Subtype D Δ.toBC Γ ∅ (.adt T (αs.map BC.LftVar.ofOpt) τs)
        (.adt T (αs.map BC.LftVar.ofOpt) τs') →
      (∀ j (hj : j < τs.length) (hj' : j < τs'.length), BC.Compat D τs[j] τs'[j]) →
      (∀ τ ∈ τs', τ.AllValidLifetimes Γ) →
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
  | leafArl {Α : BC.LftSet} {T : String} {n : Nat} {αs : List (Option Lifetime)} {θ : BC.Value}
      {τs τs' : List BC.Value} {vs : List Value} {ηs : List Lifetime} {ζ : Option Lifetime}
      {φ : Bool} {k : Nat} (hk : k < vs.length) {P : PathElems} {N f' : Value}
      {α' β' : Option Lifetime} {τ_p' τ_c' X : BC.Value} :
      BC.Subtype D Δ.toBC Γ ∅ (.adt T (αs.map BC.LftVar.ofOpt) τs)
        (.adt T (αs.map BC.LftVar.ofOpt) τs') →
      (∀ j (hj : j < τs.length) (hj' : j < τs'.length), BC.Compat D τs[j] τs'[j]) →
      (∀ τ ∈ τs', τ.AllValidLifetimes Γ) →
      (Value.adt T n false (some (αs, θ)) τs vs ηs ζ φ).WellFormed D Δ Γ Α →
      vs[k].LoanSpineAlong false P → Read vs[k] P N →
      Write vs[k] P (.activatedResLoan α' τ_p' τ_c' β' X N) f' →
      (∀ Λ, vs[k].loanSet ⊆ Λ → Subtype D Δ Γ (Value.alphaAt Γ Α vs[k] P) Λ N
        (.activatedResLoan α' τ_p' τ_c' β' X N)) →
      (BC.LftLiveOpt Γ α' ∧ BC.LftLiveOpt Γ β' ∧ τ_p'.AllValidLifetimes Γ ∧
        τ_c'.AllValidLifetimes Γ ∧ X.AllValidLifetimes Γ) →
      (Value.adt T n false (some (αs, θ)) τs' (vs.set k f') ηs ζ φ).WellFormed D Δ Γ Α →
      N.HoldsLiveResW →
      Value.RaiseWrap D Δ Γ Α (.adt T n false (some (αs, θ)) τs vs ηs ζ φ)
        (.adt T n false (some (αs, θ)) τs' (vs.set k f') ηs ζ φ) (.field k :: P) N
        (.arl α' τ_p' τ_c' β' X)
  | step {Α : BC.LftSet} {T : String} {n : Nat} {αs : List (Option Lifetime)} {θ : BC.Value}
      {τs τs' : List BC.Value} {vs : List Value} {ηs : List Lifetime} {ζ : Option Lifetime}
      {φ : Bool} {k : Nat} (hk : k < vs.length) {R P : PathElems} {K₁ K₁' f' c : Value}
      {lf : Value.WrapLeaf} :
      BC.Subtype D Δ.toBC Γ ∅ (.adt T (αs.map BC.LftVar.ofOpt) τs)
        (.adt T (αs.map BC.LftVar.ofOpt) τs') →
      (∀ j (hj : j < τs.length) (hj' : j < τs'.length), BC.Compat D τs[j] τs'[j]) →
      (∀ τ ∈ τs', τ.AllValidLifetimes Γ) →
      (Value.adt T n false (some (αs, θ)) τs vs ηs ζ φ).WellFormed D Δ Γ Α →
      vs[k].LoanSpineAlong false R → Read vs[k] R K₁ →
      Value.RaiseWrap D Δ Γ (Value.alphaAt Γ Α vs[k] R) K₁ K₁' P c lf →
      Write vs[k] R K₁' f' →
      (Value.adt T n false (some (αs, θ)) τs' (vs.set k f') ηs ζ φ).WellFormed D Δ Γ Α →
      (∀ (T₁ : String) (n₁ : Nat) (αs₁ : List (Option Lifetime)) (θ₁ : BC.Value)
        (τs₁' : List BC.Value) (vs₁' : List Value) (ηs₁ : List Lifetime) (ζ₁ : Option Lifetime)
        (φ₁ : Bool), K₁' = .adt T₁ n₁ false (some (αs₁, θ₁)) τs₁' vs₁' ηs₁ ζ₁ φ₁ →
        ∀ T_d, D.HasTypeDecl T T_d →
          ∀ (hk' : k < (T_d.fieldTypes n αs τs' (ηs.map some)).length),
            Value.StructAtD D false vs[k] (T_d.fieldTypes n αs τs' (ηs.map some))[k] R
                (.adt T₁ (αs₁.map BC.LftVar.ofOpt) τs₁') ∨
              Value.NamedRightAlong D Δ Γ Α vs[k] (T_d.fieldTypes n αs τs' (ηs.map some))[k] R) →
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
    {τs τs' : List BC.Value} {vs : List Value} {ηs : List Lifetime} {ζ : Option Lifetime}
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
    of the node it replaces. -/
def Env.WalkLeafOk (Γ : BC.LftCtx) (Ω : Env) (i : Nat) (Q : PathElems) (K : Value)
    (P : PathElems) (c : Value) : Value.WrapLeaf → Prop
  | .bot _ => K.ForgetFreeAlong P → ∀ a ∈ c.hardInitLfts, a ∈ Γ.frozen ∨ a ∈ Ω.hidden
  | .vml ρ => ρ ∈ Γ.frozen ∨ (ρ ∈ Ω.hidden ∧ Ω.InsideFoldedHiding ⟨i, Q ++ P⟩ ρ)
  | .res .. | .arl .. => True

/-- Proof-only: **the leaf condition a chain carries** (rounds 42, 44): a VML leaf's `ρ` is frozen,
    or hidden by a fold enclosing the leaf position `π` (the VML part of `Env.WalkLeafOk`). -/
def Env.WalkLeafVmlAt (Γ : BC.LftCtx) (Ω : Env) (π : Path) (lf : Value.WrapLeaf) : Prop :=
  ∀ ρ, lf = .vml ρ → ρ ∈ Γ.frozen ∨ (ρ ∈ Ω.hidden ∧ Ω.InsideFoldedHiding π ρ)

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

/-- Proof-only (R-NF, `reports/bc3-atk-cnmk.md`): **the anchor at `Q` is topmost**: no
    `Value.TypeAnchor` strictly above it has a landing walk (`Value.StructAtD D true` to a ⊥)
    passing it. -/
def Env.WalkAnchorTop (D : BC.DeclCtx) (root : Value) (Q : PathElems) : Prop :=
  ∀ (Q₀ : PathElems) (v : Value) (τ : BC.Value) (S₁ : PathElems) (A : BC.Value),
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
def Env.PostWalkStep (D : BC.DeclCtx) (Δ : TyVarCtx) (Γ : BC.LftCtx)
    (Tr : Nat → Lifetime → Prop) (Ω Ω' : Env) : Prop :=
  ∃ (i : Nat) (x : String) (root out : Value) (Q : PathElems) (T : String) (n : Nat)
    (αs : List (Option Lifetime)) (θ₀ : BC.Value) (τs : List BC.Value) (vs vs' : List Value)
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
    Env.WalkSpineOk Γ Ω i (.adt T n false (some (αs, θ₀)) τs vs ηs ζ φ) P ∧
    Env.CrossedUnburied D Ω i root (Q ++ P) ∧
    Write root Q (.adt T n false (some (αs, θ₀)) τs vs' ηs ζ φ) out ∧ Ω' = Ω.update i out

/-- Proof-only: **a walk step whose leaf is a ⊥ in a field of the anchor** (the `leafBot` kind of
    `Value.RaiseWrap` at the anchor, no chain; its field typing may pass type-level loan layers and
    its path value-level loans and conditionals). Its carry is `Env.PostWalkStepB.carry`. -/
def Env.PostWalkStepB (D : BC.DeclCtx) (Δ : TyVarCtx) (Γ : BC.LftCtx)
    (Tr : Nat → Lifetime → Prop) (Ω Ω' : Env) : Prop :=
  ∃ (i : Nat) (x : String) (root out : Value) (Q : PathElems) (T : String) (n : Nat)
    (αs : List (Option Lifetime)) (θ₀ : BC.Value) (τs : List BC.Value) (vs : List Value)
    (ηs : List Lifetime) (ζ : Option Lifetime) (φ : Bool) (k : Nat) (hk : k < vs.length)
    (P : PathElems) (c : Value) (τ_b : BC.Value) (f' : Value),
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
    (Ω.curFrame.bindings.length ≤ i → ∀ P' S y, P = P' ++ S → Read vs[k] P' y →
      vs[k].ForgetFreeAlong P' → ∀ a ∈ y.hardInitLfts, a ∈ Γ.frozen ∨ a ∈ Ω.hidden) ∧
    Ω' = Ω.update i out

/-- Proof-only: **a walk step whose leaf is a VML in a field of the anchor** (the `leafVml` kind
    of `Value.RaiseWrap` at the anchor, no chain; OWRAP-L, design R27.37 §1.3): `N` at a loan-spine
    path `P` of the field `k` becomes `VML(ρ, ρ, N, toBC N, [])`. Its carry is
    `Env.PostWalkStepV.carry`. -/
def Env.PostWalkStepV (D : BC.DeclCtx) (Δ : TyVarCtx) (Γ : BC.LftCtx)
    (Tr : Nat → Lifetime → Prop) (Ω Ω' : Env) : Prop :=
  ∃ (i : Nat) (x : String) (root out : Value) (Q : PathElems) (T : String) (n : Nat)
    (αs : List (Option Lifetime)) (θ₀ : BC.Value) (τs : List BC.Value) (vs : List Value)
    (ηs : List Lifetime) (ζ : Option Lifetime) (φ : Bool) (k : Nat) (hk : k < vs.length)
    (P : PathElems) (N : Value) (ρ : Lifetime) (f' : Value),
    Value.WalkCrossTracked D Δ (Env.hctx Γ Ω) (Env.WalkGate D Γ Tr Ω i root Q) vs[k] f' P ∧
    Ω.bindings[i]? = some (.named x, root) ∧
    root.FoldedSpineAlong Q ∧ Read root Q (.adt T n false (some (αs, θ₀)) τs vs ηs ζ φ) ∧
    Write root Q (.adt T n false (some (αs, θ₀)) τs (vs.set k f') ηs ζ φ) out ∧
    (Value.adt T n false (some (αs, θ₀)) τs vs ηs ζ φ).WellFormed D Δ (Env.hctx Γ Ω)
      (Value.alphaAt (Env.hctx Γ Ω) ∅ root Q) ∧
    (Value.adt T n false (some (αs, θ₀)) τs (vs.set k f') ηs ζ φ).WellFormed D Δ
      (Env.hctx Γ Ω) (Value.alphaAt (Env.hctx Γ Ω) ∅ root Q) ∧
    vs[k].LoanSpineAlong false P ∧ Read vs[k] P N ∧
    Write vs[k] P (.virtualMutLoan ρ ρ N N.toBC []) f' ∧
    BC.LftLive (Env.hctx Γ Ω) ρ ∧
    Forgettable D Δ (Env.hctx Γ Ω)
      (Value.alphaAt (Env.hctx Γ Ω) (Value.alphaAt (Env.hctx Γ Ω) ∅ root Q) vs[k] P) true N ∧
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
    (αs : List (Option Lifetime)) (θ₀ : BC.Value) (τs : List BC.Value) (vs : List Value)
    (ηs : List Lifetime) (ζ : Option Lifetime) (φ : Bool) (k : Nat) (hk : k < vs.length)
    (P : PathElems) (ℓ : LoanId) (α₀ : Lifetime) (α : Option Lifetime) (τ_p : BC.Value)
    (v_c : Value) (vis : Bool) (β₀ : Lifetime) (β : Option Lifetime) (τ_f : BC.Value)
    (τs_l : List BC.Value) (f' : Value),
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
    (αs : List (Option Lifetime)) (θ₀ : BC.Value) (τs : List BC.Value) (vs : List Value)
    (ηs : List Lifetime) (ζ : Option Lifetime) (φ : Bool) (k : Nat) (hk : k < vs.length)
    (P : PathElems) (N : Value) (α' β' : Option Lifetime) (τ_p' τ_c' X : BC.Value) (f' : Value),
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
    (BC.LftLiveOpt (Env.hctx Γ Ω) α' ∧ BC.LftLiveOpt (Env.hctx Γ Ω) β' ∧
      τ_p'.AllValidLifetimes (Env.hctx Γ Ω) ∧ τ_c'.AllValidLifetimes (Env.hctx Γ Ω) ∧
      X.AllValidLifetimes (Env.hctx Γ Ω)) ∧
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
    (αs : List (Option Lifetime)) (θ₀ : BC.Value) (τs : List BC.Value) (vs : List Value)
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
    Env.WalkSpineOk Γ Ω i (.adt T n false (some (αs, θ₀)) τs vs ηs ζ φ)
      (.field k :: (R ++ P₁)) ∧
    Ω' = Ω.update i out

/-- The crossing fact at the anchor gives the one in the wrapped field. -/
theorem Value.WalkCrossTracked.field {Δ : TyVarCtx} {Θ : BC.LftCtx}
    {Sel : Lifetime → Option Lifetime → Prop} {T : String} {n : Nat} {h : Option AdtHeader}
    {τs : List BC.Value} {vs : List Value} {ηs : List Lifetime} {ζ : Option Lifetime} {φ : Bool}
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
    {τs : List BC.Value} {vs : List Value} {ηs : List Lifetime} {ζ : Option Lifetime} {φ : Bool}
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
    {τs : List BC.Value} {vs : List Value} {ηs : List Lifetime} {ζ : Option Lifetime} {φ : Bool}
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
        P3 by P3D (`Env.PostWalkStep.p3D`) for this reason. -/
  | walkKillCarry {Δ : TyVarCtx} {Γ : BC.LftCtx} {Tr : Nat → Lifetime → Prop} {Ω Ω' : Env}
      (hinv : Env.SimInvariantCore D Δ Γ Ω) (hfks : Env.FrozenKillStepsPreWrap D Δ Γ Ω)
      (h : Env.PostWalkStep D Δ Γ Tr Ω Ω') {L Φ : Nat → Finset Lifetime}
      (hP3 : Env.TrackedUncrossable D L Φ Ω) (Ξ : BC.LftCtx) :
      Env.WalkOpen D (Call.Env.KillCarry D Δ L Φ Ξ Ω Ξ Ω' ∧ Env.TrackedUncrossable D L Φ Ω')
  /-- **R-WALKP3D, the open kind** (rounds 41–44; `Env.PostWalkStep.p3D` proves a ⊥ leaf and a VML
      leaf — round 44: its hidden `ρ` is directly enclosed, `Env.WalkLeafOk`): a chain. The
      raised headers change the field types the crossing walks of the raised folds read
      (`Value.TypeAnchor`'s field case), creating crossings anchored at a raised fold's field.
      Round 43 (`reports/bc3-w3-r43.md` §1): X5 is FALSE for a raise under a type-level loan
      layer of the parent's assigned type (crate CNMKL of `reports/bc3-inv-wkc.md` §3.2) and for
      a raise strictly between the old and the assigned header; there the new crossing is of a
      borrow with a frozen lifetime, untracked under `hΦ`. Round 44: the reduction
      (`Cleanup/HeaderRaise.lean`, `Value.RaiseWrap.hdrChain`, `Env.P3D.update_hdrChain`) leaves
      only `Env.HdrEscFree` at each raised fold, which F6″'s F-WKC3′ supplies (WP-11).
      Verdict: TRUE-argued (medium) under F6″. -/
  | walkP3DRest {Δ : TyVarCtx} {Γ : BC.LftCtx} {Tr : Nat → Lifetime → Prop} {Ω Ω' : Env}
      (h : Env.PostWalkStepC D Δ Γ Tr Ω Ω' fun _ _ _ => True)
      {L Φ : Nat → Finset Lifetime} (hP3 : Env.P3D D L Φ Ω)
      (hΦ : ∀ k a, a ∈ Γ.frozen → a ∈ Φ k) :
      Env.WalkOpen D (Env.P3D D L Φ Ω')
  /-- **R-WALKP3D, the crossing half of the ARL kind** (rounds 46, 48;
      `reports/bc3-inv-p3darl.md`): an ARL wrap of a holder of a live reservation keeps TU-D. The
      landing half is proved (`Env.OuterLoansLandedD.update_arlIns`), and in the current frame
      the whole of P3D. Route (inv-p3darl §2, ~150 lines): the SL insertion kit
      (`Value.P3DBackTuD.of_slIns_tuD`) and an SL→ARL head swap through `P3DBackTuD` and
      `update_back_tuD`; the one anchor the wrap may create (F2′'s third disjunct at the holder's
      loan child) crosses nothing (`holds_no_deref`, kernel-checked in the scratch). Kept named
      since TU-D is being replaced (CK-11, `reports/bc3-design-k11.md`), under which the crossing
      half holds for any wrapped node. Verdict: TRUE-argued (FALSE without `HoldsLiveRes`,
      `InvPA.crossable_new`). -/
  | walkArlCross {Δ : TyVarCtx} {Γ : BC.LftCtx} {Tr : Nat → Lifetime → Prop} {Ω Ω' : Env}
      (h : Env.PostWalkStepA D Δ Γ Tr Ω Ω') (hout : Ω'.outFrames ≠ Ω.outFrames)
      {L Φ : Nat → Finset Lifetime} (hP3 : Env.P3D D L Φ Ω) :
      Env.WalkOpen D (Env.TrackedUncrossableD D L Φ Ω')
  /-- **R-RAISE** (F6″ §9.4, F6B-12 corrected): after a chain raise of an outer-frame fold to its
      assigned header, a loan landed through the old inner anchor is landed, or lies below a site
      the walk realizes next (a VML at a named RightForget or forgettable Right layer, a
      de-reservation at an activation, an ARL wrap where the activation holds only at
      `filterLe ≠ ∅` — round 46, F6B-12's correction). Route: ABS′ (`Value.landedOrSite`,
      `reports/bc3-design-f6b.md` D4, w2's F6′-ABS, not yet mechanized) on the raised fold's
      assigned field type at the outermost witness. Verdict: TRUE-argued (atk-f6b F6B-12). -/
  | raiseLanded {Δ : TyVarCtx} {Γ : BC.LftCtx} {Tr : Nat → Lifetime → Prop} {Ω Ω' : Env}
      (h : Env.PostWalkStepC D Δ Γ Tr Ω Ω' fun _ _ _ => True)
      (hll : Env.OuterLoansLandedD D (fun _ => Γ.frozen) Ω) :
      Env.WalkOpen D (Env.OuterLoansLandedD D (fun _ => Γ.frozen) Ω' ∨
        ∃ Ω'', (Env.PostWalkStepV D Δ Γ Tr Ω' Ω'' ∨ Env.PostWalkStepR D Δ Γ Tr Ω' Ω'' ∨
          Env.PostWalkStepA D Δ Γ Tr Ω' Ω'') ∧
          Env.OuterLoansLandedD D (fun _ => Γ.frozen) Ω'')
  /-- **R-NF** (F6″ §9.4, restated per `reports/bc3-atk-cnmk.md` with the topmost-anchor premise;
      with `TrackedBuried` it is FALSE, AtkCK9): a chain step at a topmost anchor
      (`Env.WalkAnchorTop`) keeps TU-D. The case not covered by F-WKC3′'s crossing-path premise is a
      raise whose parent path passes a named Right layer over a non-forgettable node
      (`Value.NamedRightAlong`); stated for every chain step at a topmost anchor (the other raises
      reduce to `Env.HdrEscFree`, `Cleanup/HeaderRaise.lean`). Verdict: TRUE-argued modulo the
      R-VAR upward-shape lemma (atk-cnmk). -/
  | rightLayerChain {Δ : TyVarCtx} {Γ : BC.LftCtx} {Tr : Nat → Lifetime → Prop} {Ω Ω' : Env}
      (h : Env.PostWalkStepC D Δ Γ Tr Ω Ω' fun root Q _ => Env.WalkAnchorTop D root Q)
      {L Φ : Nat → Finset Lifetime} (hP3 : Env.TrackedUncrossableD D L Φ Ω) :
      Env.WalkOpen D (Env.TrackedUncrossableD D L Φ Ω')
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
      `L 0 = {'e}`); the crossed borrows are untracked by
      `Env.ExitWrapStepAct.crossed_nonSubject`. -/
  | exitWrapArm {Δ : TyVarCtx} {Γ : BC.LftCtx} {Ω Ω' : Env}
      (hinv : Env.SimInvariantCore D Δ Γ Ω) (hpre : Env.EndPinPremises D Δ Γ Ω)
      (h : Env.ExitWrapStepAct D Δ Γ Ω Ω') (hout : Ω'.outFrames ≠ Ω.outFrames)
      (L Φ : Nat → Finset Lifetime) (hL : ∀ k a, a ∈ L k → a ∈ Γ.frozen)
      {Z : Env.EntryFrozen} (hZ : Z.Grows) (hlev : Env.CarryLevels Z L)
      (hP3 : Env.P3D D L Φ Ω) :
      Env.WalkOpen D (Call.Env.KillCarryOld D Δ L Φ Γ Ω Γ Ω')
  /-- **KC-R3, the uncovered step of `Env.ExitWrapStepAct.crossed_nonSubject`** (round 53,
      `reports/bc3-inv-kc1.md` §4 R3, §6.1, ADOPTED as a named residue, no new invariant): a
      mutable borrow crossed by an activated End-exit WRAP in an outer frame (at a prefix `P₁` of
      the wrapped path, below the activated node's loan child) has its initial lifetime and its
      view frozen at the entry of the frame just above its binding (R3(a)–(c): an ARL-era borrow,
      `f`-born and frozen in every callee; a hidden view is frozen-reached and protected), unless
      the image of its type in the stored type is a mutable-borrow type with a dead region (R3(d):
      a callee's Unfold renaming it finds the image region dead; R4: the dead class, PIN-E's).
      Verdict: TRUE-argued (KC1-7, KC1-9 under attack). -/
  | actCrossedEntry {Δ : TyVarCtx} {Γ : BC.LftCtx} {Ω : Env} (hinv : Env.SimInvariantCore D Δ Γ Ω)
      {Z : Env.EntryFrozen} (hZ : Z.Grows) {i : Nat} {x : String} {root u c n : Value}
      {Q P P₁ P₂ : PathElems} {τ_s : BC.Value} (hget : Ω.bindings[i]? = some (.named x, root))
      (hi : Ω.curFrame.bindings.length ≤ i) (hQ : root.FoldedSpineAlong Q) (hrK : Read root Q u)
      (hs : u.actStored = some τ_s) (hc : u.childAt .loan = some c)
      (hP : c.LoanSpineAlong false P) (hrc : Read c P n) (hPe : P = P₁ ++ .deref :: P₂)
      {ℓ : LoanId} {β₀ a : Lifetime} {σ_0 σ : BC.Value} {w : Value}
      (hM : Read c P₁ (.mutBorrow ℓ β₀ (some a) σ_0 σ w)) :
      Env.WalkOpen D ((β₀ ∈ Env.frozenAtEntry Z Ω i ∧ a ∈ Env.frozenAtEntry Z Ω i) ∨
        ∃ (ρ : Option BC.LftVar) (p κ : BC.Value),
          BC.Value.StructAt τ_s (PathElems.toBCS P₁) (.mutBorrow ρ p κ) ∧
          BC.LftDead (Env.hctx Γ Ω) (BC.LftVar.toFree? ρ))

/-- TODO(selfref): **the open obligations of the post-phase walk** (`Env.WalkOpen`), the single
    open proof of the walk package. Verdicts per constructor: `walkP3DRest` and
    `exitWrapArm` (R-EXITWRAP) TRUE-argued, medium; `walkKillCarry`: the carry TRUE-argued, the
    P3 half UNKNOWN for chains; round 45 (F6″): `raiseLanded` (R-RAISE) TRUE-argued,
    `rightLayerChain` (R-NF) TRUE-argued modulo R-VAR; round 48: `walkArlCross` TRUE-argued;
    round 53: `actCrossedEntry` (KC-R3) TRUE-argued (their docstrings). -/
theorem Env.WalkOpen.residue_TODO {D : BC.DeclCtx} {p : Prop} (h : Env.WalkOpen D p) : p := by
  sorry

/-- **The crossed borrows of an activated End-exit WRAP are not tracked**
    (`ExitWrapStepAct.crossed_nonSubject`, round 53, `reports/bc3-inv-kc1.md` §6.1, ADOPTED with
    its uncovered step as the named residue `Env.WalkOpen.actCrossedEntry`): a mutable borrow
    crossed by the WRAP in an outer frame either has a dead image region in the stored type (the
    dead class: PIN-E, `Env.exitLiveWalk_arlCross_pinE` with the widened guard) or has its
    initial lifetime and view untracked at every depth reading its frame, for carry levels `L`
    (`Env.CarryLevels.not_mem_of_frozenAtEntry`). -/
theorem Env.ExitWrapStepAct.crossed_nonSubject {Δ : TyVarCtx} {Γ : BC.LftCtx} {Ω : Env}
    (hinv : Env.SimInvariantCore D Δ Γ Ω) {Z : Env.EntryFrozen} (hZ : Z.Grows)
    {L : Nat → Finset Lifetime} (hlev : Env.CarryLevels Z L) {i : Nat} {x : String}
    {root u c n : Value} {Q P P₁ P₂ : PathElems} {τ_s : BC.Value}
    (hget : Ω.bindings[i]? = some (.named x, root)) (hi : Ω.curFrame.bindings.length ≤ i)
    (hQ : root.FoldedSpineAlong Q) (hrK : Read root Q u) (hs : u.actStored = some τ_s)
    (hc : u.childAt .loan = some c) (hP : c.LoanSpineAlong false P) (hrc : Read c P n)
    (hPe : P = P₁ ++ .deref :: P₂) {ℓ : LoanId} {β₀ a : Lifetime} {σ_0 σ : BC.Value} {w : Value}
    (hM : Read c P₁ (.mutBorrow ℓ β₀ (some a) σ_0 σ w)) :
    (∃ (ρ : Option BC.LftVar) (p κ : BC.Value),
        BC.Value.StructAt τ_s (PathElems.toBCS P₁) (.mutBorrow ρ p κ) ∧
        BC.LftDead (Env.hctx Γ Ω) (BC.LftVar.toFree? ρ)) ∨
      ∀ k, k + 1 ≤ Ω.frameDepth i → β₀ ∉ L k ∧ a ∉ L k := by
  rcases Env.WalkOpen.residue_TODO
      (.actCrossedEntry hinv hZ hget hi hQ hrK hs hc hP hrc hPe hM) with ⟨hβ, ha⟩ | hdead
  · exact .inr fun k hk =>
      ⟨hlev.not_mem_of_frozenAtEntry hZ hk hβ, hlev.not_mem_of_frozenAtEntry hZ hk ha⟩
  · exact .inl hdead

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
