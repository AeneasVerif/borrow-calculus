module

public import BorrowCheck.BC.Reorganization
public import BorrowCheck.LLBCA.EvalRvalue
public import BorrowCheck.LLBCA.Compatibility

@[expose] public section

namespace BorrowCheck.LLBCA

open BorrowCheck.BC (LftCtx LftLive LftDead)

@[typst "pnolft" [true, true] false]
def Value.noLifetimeFor (Alpha : Finset Lifetime) : Value → Prop
  | .lit _ => True
  | .var _ v => v.noLifetimeFor Alpha
  | .tuple vs => ∀ v ∈ vs, v.noLifetimeFor Alpha
  | .mutLoan _ _ α_s α _ _ => α_s ∉ Alpha ∧ α ∉ Alpha
  | .mutBorrow _ α₀ α _ v =>
      α₀ ∉ Alpha ∧ ¬ BC.LftMem α Alpha ∧ v.noLifetimeFor Alpha
  | .deadMutBorrow α _ _ none => ¬ BC.LftMem α Alpha
  | .deadMutBorrow α _ _ (some v) =>
      ¬ BC.LftMem α Alpha ∧ v.noLifetimeFor Alpha
  | .cyclicMutLoan _ _ α _ _ => ¬ BC.LftMem α Alpha
  | .cyclicMutBorrow _ β _ _ v =>
      ¬ BC.LftMem β Alpha ∧ v.noLifetimeFor Alpha
  | .virtualMutLoan α_s α v _ _ =>
      ¬ BC.LftMem α_s Alpha ∧ ¬ BC.LftMem α Alpha ∧
        v.noLifetimeFor Alpha
  | .fakeMutLoan α v =>
      ¬ BC.LftMem α Alpha ∧ v.noLifetimeFor Alpha
  | .shrLoan _ _ α v => ¬ BC.LftMem α Alpha ∧ v.noLifetimeFor Alpha
  | .shrBorrow _ _ α₀ _ α _ =>
      α₀ ∉ Alpha ∧ ¬ BC.LftMem α Alpha
  | .deadShrBorrow α _ none => ¬ BC.LftMem α Alpha
  | .deadShrBorrow α _ (some v) =>
      ¬ BC.LftMem α Alpha ∧ v.noLifetimeFor Alpha
  | .box v => v.noLifetimeFor Alpha
  -- The lifetime parameters of an ADT designate no loan or borrow, so the
  -- reorganization rules cannot eliminate them: they are ignored here and
  -- eliminated by the lifetime-ending judgement instead.
  | .adt _ _ _ _ _ vs => ∀ v ∈ vs, v.noLifetimeFor Alpha
  | .bot none _ => True
  | .bot (some v) _ => v.noLifetimeFor Alpha

/-- `closed_cycles(Ω)`: every cyclic mutable loan lies *inside* its matching
    cyclic mutable borrow.

    `ReorgEnd-MutableBorrow-Cyclic` creates a cyclic pair with the loan inside
    the borrow, so the property holds by construction at that point. The cycle
    is *broken* when some intervening borrow is ended and moves the loan back
    out, and `ReorgEnd-CyclicMutableBorrow` then dissolves the pair. Between
    those two moments the property fails.

    This single predicate plays both roles: it is the phase-exit condition of
    `Reorg-EndLifetimes` — no cycle may be left broken when the phase ends — and
    it is the corresponding conjunct of the simulation invariant. -/
@[typst "pclosedcycles" [true] false]
def Env.ClosedCycles (Ω : Env) : Prop :=
  ∀ {π_l : Path} {vis : Bool} {ℓ : LoanId} {α : Option Lifetime}
    {τ_f : BC.Value} {τs : List BC.Value},
    EnvRead Ω π_l (.cyclicMutLoan vis ℓ α τ_f τs) →
    ∃ (π_b : Path) (β : Option Lifetime) (τ_p τ_c : BC.Value) (v_c : Value),
      EnvRead Ω π_b (.cyclicMutBorrow ℓ β τ_p τ_c v_c) ∧
      Path.IsPrefix (π_b ++ [PathElem.cycle]) π_l

abbrev Values.noLifetimeFor
    (Alpha : Finset Lifetime) (vs : List Value) : Prop :=
  ∀ v ∈ vs, v.noLifetimeFor Alpha

@[rules "LLBCα lifetime-ending rules", "EndValue", typst "jend" [true, true, true, true]]
inductive Value.EndLifetimes (D : BC.DeclCtx) (Alpha : Finset Lifetime) :
    Value → Value → Prop where
  | lit : ∀ {v v' : Value} {l : Literal},
      v = .lit l →
      v' = .lit l →
      EndLifetimes D Alpha v v'
  | var : ∀ {v v' v_inner v'_inner : Value} {name : String},
      v = .var name v_inner →
      v' = .var name v'_inner →
      EndLifetimes D Alpha v_inner v'_inner →
      EndLifetimes D Alpha v v'
  | tuple : ∀ {v v' : Value} {vs vs' : List Value},
      v = .tuple vs →
      v' = .tuple vs' →
      (hlen : vs.length = vs'.length) →
      (∀ i (hi : i < vs.length),
        EndLifetimes D Alpha vs[i] vs'[i]) →
      EndLifetimes D Alpha v v'
  | mutLoan : ∀ {v v' : Value} {vis : Bool} {ℓ : LoanId}
      {α₀ α : Lifetime} {τ_f τ'_f : BC.Value}
      {τs τs' : List BC.Value},
      v = .mutLoan vis ℓ α₀ α τ_f τs →
      v' = .mutLoan vis ℓ α₀ α τ'_f τs' →
      τ_f.EndLifetimes D Alpha τ'_f →
      (hlen : τs.length = τs'.length) →
      (∀ i (hi : i < τs.length),
        BC.Value.EndLifetimes D Alpha τs[i] τs'[i]) →
      EndLifetimes D Alpha v v'
  | mutBorrow : ∀ {v v' v_c v'_c : Value} {ℓ : LoanId}
      {α₀ : Lifetime} {α : Option Lifetime}
      {τ_p τ'_p : BC.Value},
      v = .mutBorrow ℓ α₀ α τ_p v_c →
      v' = .mutBorrow ℓ α₀ α τ'_p v'_c →
      τ_p.EndLifetimes D Alpha τ'_p →
      EndLifetimes D Alpha v_c v'_c →
      EndLifetimes D Alpha v v'
  | deadMutBorrowNone : ∀ {v v' : Value} {α : Option Lifetime}
      {τ_p τ'_p τ_c τ'_c : BC.Value},
      v = .deadMutBorrow α τ_p τ_c none →
      v' = .deadMutBorrow α τ'_p τ'_c none →
      τ_p.EndLifetimes D Alpha τ'_p →
      τ_c.EndLifetimes D Alpha τ'_c →
      EndLifetimes D Alpha v v'
  | deadMutBorrowSome : ∀ {v v' v₀ v'₀ : Value}
      {α : Option Lifetime} {τ_p τ'_p τ_c τ'_c : BC.Value},
      v = .deadMutBorrow α τ_p τ_c (some v₀) →
      v' = .deadMutBorrow α τ'_p τ'_c (some v'₀) →
      τ_p.EndLifetimes D Alpha τ'_p →
      τ_c.EndLifetimes D Alpha τ'_c →
      EndLifetimes D Alpha v₀ v'₀ →
      EndLifetimes D Alpha v v'
  | cyclicMutLoan : ∀ {v v' : Value} {vis : Bool} {ℓ : LoanId}
      {α : Option Lifetime} {τ_f τ'_f : BC.Value}
      {τs τs' : List BC.Value},
      v = .cyclicMutLoan vis ℓ α τ_f τs →
      v' = .cyclicMutLoan vis ℓ α τ'_f τs' →
      τ_f.EndLifetimes D Alpha τ'_f →
      (hlen : τs.length = τs'.length) →
      (∀ i (hi : i < τs.length),
        BC.Value.EndLifetimes D Alpha τs[i] τs'[i]) →
      EndLifetimes D Alpha v v'
  | cyclicMutBorrow : ∀ {v v' v_c v'_c : Value} {ℓ : LoanId}
      {β : Option Lifetime} {τ_p τ'_p τ_c τ'_c : BC.Value},
      v = .cyclicMutBorrow ℓ β τ_p τ_c v_c →
      v' = .cyclicMutBorrow ℓ β τ'_p τ'_c v'_c →
      τ_p.EndLifetimes D Alpha τ'_p →
      τ_c.EndLifetimes D Alpha τ'_c →
      EndLifetimes D Alpha v_c v'_c →
      EndLifetimes D Alpha v v'
  | virtualMutLoan : ∀ {v v' v₀ v'₀ : Value}
      {α₀ α : Lifetime} {τ_f τ'_f : BC.Value}
      {τs τs' : List BC.Value},
      v = .virtualMutLoan α₀ α v₀ τ_f τs →
      v' = .virtualMutLoan α₀ α v'₀ τ'_f τs' →
      EndLifetimes D Alpha v₀ v'₀ →
      τ_f.EndLifetimes D Alpha τ'_f →
      (hlen : τs.length = τs'.length) →
      (∀ i (hi : i < τs.length),
        BC.Value.EndLifetimes D Alpha τs[i] τs'[i]) →
      EndLifetimes D Alpha v v'
  | fakeMutLoan : ∀ {v v' v₀ v'₀ : Value}
      {α : Option Lifetime},
      v = .fakeMutLoan α v₀ →
      v' = .fakeMutLoan α v'₀ →
      EndLifetimes D Alpha v₀ v'₀ →
      EndLifetimes D Alpha v v'
  | shrLoan : ∀ {v v' v₀ v'₀ : Value} {vis : Bool} {ℓ : LoanId}
      {α : Option Lifetime},
      v = .shrLoan vis ℓ α v₀ →
      v' = .shrLoan vis ℓ α v'₀ →
      EndLifetimes D Alpha v₀ v'₀ →
      EndLifetimes D Alpha v v'
  | shrBorrow : ∀ {v v' : Value} {ℓ : LoanId} {P : Projs}
      {α₀ : Lifetime} {α : Option Lifetime}
      {τ₀ τ'₀ τ τ' : BC.Value},
      v = .shrBorrow ℓ P α₀ τ₀ α τ →
      v' = .shrBorrow ℓ P α₀ τ'₀ α τ' →
      τ₀.EndLifetimes D Alpha τ'₀ →
      τ.EndLifetimes D Alpha τ' →
      EndLifetimes D Alpha v v'
  | deadShrBorrowNone : ∀ {v v' : Value} {α : Option Lifetime}
      {τ τ' : BC.Value},
      v = .deadShrBorrow α τ none →
      v' = .deadShrBorrow α τ' none →
      τ.EndLifetimes D Alpha τ' →
      EndLifetimes D Alpha v v'
  | deadShrBorrowSome : ∀ {v v' v₀ v'₀ : Value}
      {α : Option Lifetime} {τ τ' : BC.Value},
      v = .deadShrBorrow α τ (some v₀) →
      v' = .deadShrBorrow α τ' (some v'₀) →
      τ.EndLifetimes D Alpha τ' →
      EndLifetimes D Alpha v₀ v'₀ →
      EndLifetimes D Alpha v v'
  | box : ∀ {v v' v₀ v'₀ : Value},
      v = .box v₀ →
      v' = .box v'₀ →
      EndLifetimes D Alpha v₀ v'₀ →
      EndLifetimes D Alpha v v'
  | adt : ∀ {v v' : Value} {T : String} {n? : Option Nat} {cons : Bool}
      {αs : List (Option Lifetime)} {τs ρs : List BC.Value}
      {υs υs' : List Value},
      v = .adt T n? cons αs τs υs →
      v' = .adt T n? cons (BC.endLftArgs Alpha αs) ρs υs' →
      (hlenτ : τs.length = ρs.length) →
      (∀ j (hj : j < τs.length), BC.Value.EndLifetimes D Alpha τs[j] ρs[j]) →
      (hlenυ : υs.length = υs'.length) →
      (∀ k (hk : k < υs.length), EndLifetimes D Alpha υs[k] υs'[k]) →
      EndLifetimes D Alpha v v'
  /-- EndValue-Bottom-None: as in BC, the stored BC type is only a
      memory-layout witness, so it may be replaced by any compatible type. -/
  | botNone : ∀ {v v' : Value} {τ τ' : BC.Value},
      v = .bot none τ →
      v' = .bot none τ' →
      BC.Compat D τ τ' →
      EndLifetimes D Alpha v v'
  /-- EndValue-Bottom-Some -/
  | botSome : ∀ {v v' v₀ v'₀ : Value} {τ τ' : BC.Value},
      v = .bot (some v₀) τ →
      v' = .bot (some v'₀) τ' →
      EndLifetimes D Alpha v₀ v'₀ →
      BC.Compat D τ τ' →
      EndLifetimes D Alpha v v'

@[typst "pnolft" [true, true] false]
def Env.noLifetimeFor (Alpha : Finset Lifetime) (Ω : Env) : Prop :=
  ∀ p ∈ Ω.bindings, p.2.noLifetimeFor Alpha

/-- The frame shape of an environment: `true` at a `Frame`, `false` at a binding.

    Two environments with the same shape and pointwise-related bindings are
    related element by element, which is how the reference lifts a value relation
    to environments (`doc/Proofs/llbca.typ`, § Lifetime ending). Stating the
    lifting this way, rather than as a `Forall₂` over `Env.elems`, keeps every
    consumer phrased in terms of `Env.bindings`. -/
def Env.frames (Ω : Env) : List Bool :=
  Ω.elems.map fun e =>
    match e with
    | .frame => true
    | .binding _ _ => false

@[typst "jend" [true, true, true, true]]
def Env.EndLifetimes (D : BC.DeclCtx) (Alpha : Finset Lifetime)
    (Ω Ω' : Env) : Prop :=
  Ω.frames = Ω'.frames ∧
  List.Forall₂
    (fun p p' =>
      p.1.binder = p'.1.binder ∧
      BC.Value.EndLifetimes D Alpha p.1.ty p'.1.ty ∧
      Value.EndLifetimes D Alpha p.2 p'.2)
    Ω.bindings Ω'.bindings

@[typst "lsubst" [true, true] false]
def Value.substLifetimes (σ : Lifetime → Lifetime) : Value → Value
  | .lit l => .lit l
  | .var name v => .var name (v.substLifetimes σ)
  | .tuple vs => .tuple (vs.map (Value.substLifetimes σ))
  | .mutLoan vis ℓ α₀ α τ_f τs =>
      .mutLoan vis ℓ (σ α₀) (σ α)
        (τ_f.substLifetimes σ) (τs.map (BC.Value.substLifetimes σ))
  | .mutBorrow ℓ α₀ α τ_p v =>
      .mutBorrow ℓ (σ α₀) (α.map σ)
        (τ_p.substLifetimes σ) (v.substLifetimes σ)
  | .deadMutBorrow α τ_p τ_c none =>
      .deadMutBorrow (α.map σ)
        (τ_p.substLifetimes σ) (τ_c.substLifetimes σ)
        none
  | .deadMutBorrow α τ_p τ_c (some v) =>
      .deadMutBorrow (α.map σ)
        (τ_p.substLifetimes σ) (τ_c.substLifetimes σ)
        (some (v.substLifetimes σ))
  | .cyclicMutLoan vis ℓ α τ_f τs =>
      .cyclicMutLoan vis ℓ (α.map σ)
        (τ_f.substLifetimes σ) (τs.map (BC.Value.substLifetimes σ))
  | .cyclicMutBorrow ℓ β τ_p τ_c v =>
      .cyclicMutBorrow ℓ (β.map σ) (τ_p.substLifetimes σ) (τ_c.substLifetimes σ)
        (v.substLifetimes σ)
  | .virtualMutLoan α₀ α v τ_f τs =>
      .virtualMutLoan (σ α₀) (σ α) (v.substLifetimes σ)
        (τ_f.substLifetimes σ) (τs.map (BC.Value.substLifetimes σ))
  | .fakeMutLoan α v =>
      .fakeMutLoan (α.map σ) (v.substLifetimes σ)
  | .shrLoan vis ℓ α v =>
      .shrLoan vis ℓ (α.map σ) (v.substLifetimes σ)
  | .shrBorrow ℓ P α₀ τ₀ α τ =>
      .shrBorrow ℓ P (σ α₀) (τ₀.substLifetimes σ)
        (α.map σ) (τ.substLifetimes σ)
  | .deadShrBorrow α τ none =>
      .deadShrBorrow (α.map σ) (τ.substLifetimes σ)
        none
  | .deadShrBorrow α τ (some v) =>
      .deadShrBorrow (α.map σ) (τ.substLifetimes σ)
        (some (v.substLifetimes σ))
  | .box v => .box (v.substLifetimes σ)
  | .adt T n? cons αs τs vs =>
      .adt T n? cons (αs.map (fun α => α.map σ))
        (τs.map (BC.Value.substLifetimes σ))
        (vs.map (Value.substLifetimes σ))
  | .bot none τ =>
      .bot none (τ.substLifetimes σ)
  | .bot (some v) τ =>
      .bot (some (v.substLifetimes σ)) (τ.substLifetimes σ)

def substTypedBinderLifetimes
    (σ : Lifetime → Lifetime) (b : TypedBinder) : TypedBinder :=
  { binder := b.binder
    ty := b.ty.substLifetimes σ }

@[typst "lsubst" [true, true] false]
def Env.substLifetimes (σ : Lifetime → Lifetime) (Ω : Env) : Env :=
  { elems := Ω.elems.map (fun e =>
      match e with
      | .binding b v => .binding (substTypedBinderLifetimes σ b) (v.substLifetimes σ)
      | .frame => .frame) }

def RetargetFixedLft (Γ : LftCtx) (α_s α γ : Lifetime) : Prop :=
  (LftLive Γ α_s ∧ γ = α_s) ∨ (LftDead Γ α_s ∧ γ = α)

/-- `sub_env(𝒟, Δ, Γ, Λ, Ω, Ω')` — the auxiliary of environment subtyping,
    carrying the loan set.

    The two element lists must have the same *shape*: a binding faces a binding
    and a `Frame` faces a `Frame`. `Λ` is seeded with the loans of the source
    environment and grown, at each binding, with the loans of the target just
    produced, exactly as `Subtype-Tuple` threads its own loan set across sibling
    fields; without that accumulation two bindings could invent the same fresh
    loan identifier.

    See `doc/Proofs/llbca.typ` (§ Environment subtyping). -/
@[typst "psubenvaux" [true, true, true, true, true, true] false]
def EnvSubtypeAux (D : BC.DeclCtx) (Δ : TyVarCtx) (Γ : LftCtx) :
    Finset LoanId → List EnvElem → List EnvElem → Prop
  | _, [], [] => True
  | Λ, .binding b v :: el, .binding b' v' :: el' =>
      b = b' ∧ Subtype D Δ Γ ∅ Λ v v' ∧
        EnvSubtypeAux D Δ Γ (Λ ∪ v'.loanSet) el el'
  | Λ, .frame :: el, .frame :: el' => EnvSubtypeAux D Δ Γ Λ el el'
  | _, _, _ => False

@[typst "jsubenv" [true, true, true, true, true]]
def EnvSubtype (D : BC.DeclCtx) (Δ : TyVarCtx) (Γ : LftCtx) (Ω Ω' : Env) : Prop :=
  EnvSubtypeAux D Δ Γ Ω.loanSet Ω.elems Ω'.elems

def EndingHasType (D : BC.DeclCtx) (Δ : TyVarCtx) (Γ : LftCtx) (Alpha : Finset Lifetime)
    (v : Value) (τ : BC.Value) : Prop :=
  ∃ τ_v τ'_v τ',
    ToBC v τ_v ∧
    BC.Value.EndLifetimes D Alpha τ_v τ'_v ∧
    BC.Value.EndLifetimes D Alpha τ τ' ∧
    BC.Subtype D Δ.toBC Γ ∅ τ'_v τ'

/-- Recursive endability for LLBCα values. Subvalues omitted from BC are not
    traversed. -/
def Value.Endable
    (D : BC.DeclCtx) (Δ : TyVarCtx) (Γ : LftCtx) (Alpha : Finset Lifetime)
    : Value → Prop
  | .lit _ => True
  | .var _ v => v.Endable D Δ Γ Alpha
  | .tuple vs => ∀ v ∈ vs, v.Endable D Δ Γ Alpha
  | .mutLoan _ _ _ _ τ_f τs =>
      (latestFuture τ_f τs).Endable D Δ.toBC Γ Alpha
  /- Mirrors BC's clause: the recursion into the current value is
     unconditional, and only the give-back check is guarded. -/
  | .mutBorrow _ _ α τ_p v_c =>
      ((α = none ∨ BC.LftMem α Alpha) → HasType D Δ (Γ.killSet Alpha) ∅ v_c τ_p) ∧
      v_c.Endable D Δ Γ Alpha
  /- Like the cyclic case below, a dead mutable borrow records that its *BC
     projection* is endable. Answering `True` would make LLBCα's `Endable`
     strictly weaker than BC's on this constructor, which breaks
     `Value.Endable v → BC.Value.Endable v.toBC`. -/
  | .deadMutBorrow α τ_p τ_c _ =>
      (BC.Value.mutBorrow α τ_p τ_c).Endable D Δ.toBC Γ Alpha
  | .cyclicMutLoan _ _ _ τ_f τs =>
      (latestFuture τ_f τs).Endable D Δ.toBC Γ Alpha
  | .cyclicMutBorrow _ β τ_p τ_c _ =>
      /- `Endable` records that the *BC projection* of the environment was
         endable, and BC sees a cyclic mutable borrow as `mut_borrow β τ_p τ_c`
         — the retained value is erased. So the obligation is exactly BC's own,
         on the projection; unfolded it reads
           `((β = ∅ ∨ β ∈ Α) → Γ∖Α ⊢ τ_c ≤ τ_p) ∧ τ_c.Endable`,
         i.e. the recursion into `τ_c` is unconditional and only the give-back
         check is guarded. -/
      (BC.Value.mutBorrow β τ_p τ_c).Endable D Δ.toBC Γ Alpha
  | .virtualMutLoan _ _ _ τ_f τs =>
      (latestFuture τ_f τs).Endable D Δ.toBC Γ Alpha
  | .fakeMutLoan _ v =>
      v.Endable D Δ Γ Alpha
  | .shrLoan _ _ _ v =>
      v.Endable D Δ Γ Alpha
  | .shrBorrow .. => True
  | .deadShrBorrow _ _ none => True
  | .deadShrBorrow _ _ (some _) => True
  | .box v => v.Endable D Δ Γ Alpha
  -- Folded ADT fields are omitted from BC and are not traversed. Their folded
  -- BC type remains endable for its declared field types.
  | .adt T _ cons αs τs vs =>
      if cons then
        ∀ v ∈ vs, v.Endable D Δ Γ Alpha
      else
        (BC.Value.adt T αs τs).Endable D Δ.toBC Γ Alpha
  | .bot none _ => True
  | .bot (some _) _ => True

abbrev Values.Endable
    (D : BC.DeclCtx) (Δ : TyVarCtx) (Γ : LftCtx) (Alpha : Finset Lifetime)
    (vs : List Value) : Prop :=
  ∀ v ∈ vs, v.Endable D Δ Γ Alpha

/-- Recursive endability of an LLBCα environment. Only the named bindings of
    the current frame are represented in BC and therefore checked; the anonymous
    ones are skipped by quantifying over named bindings directly, exactly as the
    reference writes `∀ x ↦ v ∈ Ω.currentFrame.bindings, endable(𝒟, Δ, Γ, Α, v)`
    (`doc/Proofs/llbca.typ`, § Reorganizations). -/
@[typst "pendable" [true, true, true, true, true] false]
def Endable
    (D : BC.DeclCtx) (Δ : TyVarCtx) (Γ : LftCtx)
    (Alpha : Finset Lifetime) (Ω : Env) : Prop :=
  ∀ {x : String} {τ : BC.Value} {v : Value},
    (⟨.named x, τ⟩, v) ∈ Ω.curFrame.bindings → v.Endable D Δ Γ Alpha

@[rules "LLBCα rules for ending individual loans and borrows (without reflexivity and transitivity)", "ReorgEnd",
  typst "jreorgend" [true, true, true, true, true, true]]
inductive DirectReorgEnd (D : BC.DeclCtx) (Δ : TyVarCtx) (Γ : LftCtx)
    (Alpha : Finset Lifetime)
    (Ω Ω' : Env) : Prop where
  | deadMutBorrow : ∀ {π : Path} {α : Option Lifetime}
      {τ_p τ_c : BC.Value} {v_inner : Option Value},
      EnvRead Ω π (.deadMutBorrow α τ_p τ_c v_inner) →
      EnvWrite Ω π (.deadMutBorrow none τ_p τ_c v_inner) Ω' →
      DirectReorgEnd D Δ Γ Alpha Ω Ω'
  | deadShrBorrow : ∀ {π : Path} {α : Option Lifetime}
      {τ : BC.Value} {v_inner : Option Value},
      EnvRead Ω π (.deadShrBorrow α τ v_inner) →
      EnvWrite Ω π (.deadShrBorrow none τ v_inner) Ω' →
      DirectReorgEnd D Δ Γ Alpha Ω Ω'
  | shrBorrowKeep : ∀ {π : Path} {ℓ : LoanId} {P : Projs}
      {α₀ : Lifetime} {τ₀ : BC.Value} {α : Option Lifetime}
      {τ : BC.Value},
      EnvRead Ω π (.shrBorrow ℓ P α₀ τ₀ α τ) →
      LftDead Γ α →
      LftLive Γ α₀ →
      EnvWrite Ω π (.shrBorrow ℓ P α₀ τ₀ none τ) Ω' →
      DirectReorgEnd D Δ Γ Alpha Ω Ω'
  | shrBorrowKill : ∀ {π : Path} {ℓ : LoanId} {P : Projs}
      {α₀ : Lifetime} {τ₀ : BC.Value} {α : Option Lifetime}
      {τ : BC.Value},
      EnvRead Ω π (.shrBorrow ℓ P α₀ τ₀ α τ) →
      LftDead Γ (some α₀) →
      EnvWrite Ω π (.deadShrBorrow none τ none) Ω' →
      DirectReorgEnd D Δ Γ Alpha Ω Ω'
  | shrLoan : ∀ {π : Path} {vis : Bool} {ℓ : LoanId}
      {α : Option Lifetime} {v : Value},
      EnvRead Ω π (.shrLoan vis ℓ α v) →
      LftDead Γ α →
      EnvWrite Ω π (.shrLoan vis ℓ none v) Ω' →
      DirectReorgEnd D Δ Γ Alpha Ω Ω'
  | mutBorrowKeep : ∀ {π : Path} {ℓ : LoanId}
      {α₀ : Lifetime} {α : Option Lifetime}
      {τ_p : BC.Value} {v_c : Value},
      EnvRead Ω π (.mutBorrow ℓ α₀ α τ_p v_c) →
      LftDead Γ α →
      LftLive Γ α₀ →
      EnvWrite Ω π (.mutBorrow ℓ α₀ none τ_p v_c) Ω' →
      DirectReorgEnd D Δ Γ Alpha Ω Ω'
  | mutBorrowKill : ∀ {π_b π_l π_src : Path} {vis_l : Bool} {ℓ : LoanId}
      {α₀ α_l : Lifetime} {α α'_l : Option Lifetime}
      {τ_p τ_c τ_f : BC.Value} {τs : List BC.Value}
      {v_c v_f v_src : Value} {Ω₁ : Env}
      {Α_l : BC.LftSet} {P_src : Projs},
      EnvRead Ω π_b (.mutBorrow ℓ α₀ α τ_p v_c) →
      EnvRead Ω π_l (.mutLoan vis_l ℓ α₀ α_l τ_f τs) →
      Path.Disjoint π_b π_l →
      LftDead Γ (some α₀) →
      ((LftLive Γ α_l ∧ α'_l = some α_l) ∨
        (LftDead Γ (some α_l) ∧ α'_l = none)) →
      ToBC v_c τ_c →
      EnvWrite Ω π_b (.deadMutBorrow none τ_p τ_c none) Ω₁ →
      EnvRead Ω π_src v_src →
      OuterSharedLoans Ω ∅ π_src v_src P_src Α_l π_l →
      subtypedValSequence D Δ Γ Α_l Ω.loanSet v_c (τ_f :: τs) v_f →
      /- A hidden loan is absent from the BC view and a fake mutable loan is not,
         so giving one back would introduce a mutable loan into that view. In
         that case the bare value is written instead, leaving the BC view
         unchanged: `v_f` converts to exactly the hidden loan's own BC image. -/
      EnvWrite Ω₁ π_l (if vis_l then .fakeMutLoan α'_l v_f else v_f) Ω' →
      DirectReorgEnd D Δ Γ Alpha Ω Ω'
  /-- ReorgEnd-MutableBorrow-Cyclic: the loan sits *inside* its own borrow, so
      the borrowed value cannot be given back. The pair becomes cyclic instead;
      the future snapshots are consumed later, by `cyclicMutBorrow`. -/
  | mutBorrowCyclic : ∀ {π_b : Path} {π_l : PathElems}
      {vis_l : Bool} {ℓ : LoanId}
      {α₀ α_l : Lifetime} {α α'_l : Option Lifetime}
      {τ_p τ_c τ_f : BC.Value} {τs : List BC.Value}
      {v_c v'_c : Value},
      EnvRead Ω π_b (.mutBorrow ℓ α₀ α τ_p v_c) →
      EnvRead Ω (π_b ++ (PathElem.deref :: π_l))
        (.mutLoan vis_l ℓ α₀ α_l τ_f τs) →
      LftDead Γ (some α₀) →
      ((LftLive Γ α_l ∧ α'_l = some α_l) ∨
        (LftDead Γ (some α_l) ∧ α'_l = none)) →
      Write v_c π_l (.cyclicMutLoan vis_l ℓ α'_l τ_f τs) v'_c →
      /- `τ_c` is the BC type of the retained value at the moment the borrow is
         ended; from here on BC sees `τ_c` and never `v'_c` itself. -/
      ToBC v'_c τ_c →
      EnvWrite Ω π_b (.cyclicMutBorrow ℓ none τ_p τ_c v'_c) Ω' →
      DirectReorgEnd D Δ Γ Alpha Ω Ω'
  /-- ReorgEnd-CyclicMutableBorrow: `mutBorrowKill` transposed to a cyclic pair,
      applicable once the cycle has been broken. -/
  | cyclicMutBorrow : ∀ {π_b π_l π_src : Path} {vis_l : Bool} {ℓ : LoanId}
      {α_l β : Option Lifetime}
      {τ_p τ_c τ_f : BC.Value} {τs : List BC.Value}
      {v_c v_f v_src : Value} {Ω₁ : Env}
      {Α_l : BC.LftSet} {P_src : Projs},
      EnvRead Ω π_b (.cyclicMutBorrow ℓ β τ_p τ_c v_c) →
      EnvRead Ω π_l (.cyclicMutLoan vis_l ℓ α_l τ_f τs) →
      Path.Disjoint π_b π_l →
      /- The stored types are exactly the dead borrow's, so the BC view of `π_b`
         does not move at all. -/
      EnvWrite Ω π_b (.deadMutBorrow none τ_p τ_c none) Ω₁ →
      EnvRead Ω π_src v_src →
      OuterSharedLoans Ω ∅ π_src v_src P_src Α_l π_l →
      subtypedValSequence D Δ Γ Α_l Ω.loanSet v_c (τ_f :: τs) v_f →
      EnvWrite Ω₁ π_l (if vis_l then .fakeMutLoan α_l v_f else v_f) Ω' →
      DirectReorgEnd D Δ Γ Alpha Ω Ω'
  /-- ReorgEnd-CyclicMutableBorrow-Keep: a cyclic mutable borrow is a dead
      borrow, so — exactly like `ReorgEnd-DeadMutableBorrow` — its retained
      lifetime may be dropped to `∅`. -/
  | cyclicMutBorrowKeep : ∀ {π : Path} {ℓ : LoanId}
      {β : Option Lifetime} {τ_p τ_c : BC.Value} {v_c : Value},
      EnvRead Ω π (.cyclicMutBorrow ℓ β τ_p τ_c v_c) →
      EnvWrite Ω π (.cyclicMutBorrow ℓ none τ_p τ_c v_c) Ω' →
      DirectReorgEnd D Δ Γ Alpha Ω Ω'
  /-- ReorgEnd-CyclicMutableLoan -/
  | cyclicMutLoan : ∀ {π : Path} {vis : Bool} {ℓ : LoanId}
      {α : Option Lifetime} {τ_f : BC.Value} {τs : List BC.Value},
      EnvRead Ω π (.cyclicMutLoan vis ℓ α τ_f τs) →
      LftDead Γ α →
      EnvWrite Ω π (.cyclicMutLoan vis ℓ none τ_f τs) Ω' →
      DirectReorgEnd D Δ Γ Alpha Ω Ω'
  | virtualMutLoan : ∀ {π_l π_src : Path} {α₀ α : Lifetime}
      {α' : Option Lifetime} {v v_f v_src : Value}
      {τ_f : BC.Value} {τs : List BC.Value}
      {Α_l : BC.LftSet} {P_src : Projs},
      EnvRead Ω π_l (.virtualMutLoan α₀ α v τ_f τs) →
      LftDead Γ (some α₀) →
      ((LftLive Γ α ∧ α' = some α) ∨
        (LftDead Γ (some α) ∧ α' = none)) →
      EnvRead Ω π_src v_src →
      OuterSharedLoans Ω ∅ π_src v_src P_src Α_l π_l →
      subtypedValSequence D Δ Γ Α_l Ω.loanSet v (τ_f :: τs) v_f →
      EnvWrite Ω π_l (.fakeMutLoan α' v_f) Ω' →
      DirectReorgEnd D Δ Γ Alpha Ω Ω'
  | fakeMutLoan : ∀ {π : Path} {α : Option Lifetime} {v : Value},
      EnvRead Ω π (.fakeMutLoan α v) →
      LftDead Γ α →
      EnvWrite Ω π (.fakeMutLoan none v) Ω' →
      DirectReorgEnd D Δ Γ Alpha Ω Ω'

/-- Reorganization restricted to ending the lifetimes of `Alpha`.

    As for `Reorg` below, the reference states reflexivity and transitivity as
    rules of the judgement; here the judgement is the reflexive-transitive
    closure of the direct rules above. -/
@[typst "jreorgend" [true, true, true, true, true, true]]
def ReorgEnd (D : BC.DeclCtx) (Δ : TyVarCtx) (Γ : LftCtx)
    (Alpha : Finset Lifetime) (Ω Ω' : Env) : Prop :=
  Relation.ReflTransGen (DirectReorgEnd D Δ Γ Alpha) Ω Ω'

@[rules "LLBCα reorganization rules (without reflexivity and transitivity)", "Reorg",
  typst "jreorg" [true, true, true, true, true, true]]
inductive DirectReorg (D : BC.DeclCtx) (Δ : TyVarCtx) (Γ : LftCtx)
    (Ω : Env) (Γ' : LftCtx) (Ω' : Env) : Prop where
  | subtype :
      Γ' = Γ →
      EnvSubtype D Δ Γ Ω Ω' →
      Env.AllValidLifetimes Γ Ω' →
      DirectReorg D Δ Γ Ω Γ' Ω'
  /- `Reorg-Equiv`: a lifetime context may be replaced by an equivalent one,
     the environment being left untouched. -/
  | equiv :
      BC.LftCtx.Le Γ Γ' →
      BC.LftCtx.Le Γ' Γ →
      Ω' = Ω →
      DirectReorg D Δ Γ Ω Γ' Ω'
  | freshLifetime : ∀ {α : Lifetime},
      Γ.fresh α →
      Γ' = Γ.addLive α →
      Ω' = Ω →
      DirectReorg D Δ Γ Ω Γ' Ω'
  | addConstraint : ∀ {α β : Lifetime},
      LftLive Γ α →
      LftLive Γ β →
      Γ' = Γ.addConstraint ⟨α, β⟩ →
      Ω' = Ω →
      DirectReorg D Δ Γ Ω Γ' Ω'
  /- `Reorg-CollapseLifetimes`. See `BC.DirectReorg.collapseLifetimes`: `σ`
     collapses the single non-frozen lifetime `α` onto `β` and fixes every
     other lifetime, `Γ ⊢ α = β` keeping the collapse sound. -/
  | collapseLifetimes : ∀ {σ : Lifetime → Lifetime} {α β : Lifetime},
      σ α = β →
      BC.LftEq Γ (some α) (some β) →
      α ∉ Γ.frozen →
      (∀ α' ≠ α, σ α' = α') →
      Γ' = BC.LftCtx.substLifetimes σ Γ →
      Ω' = Env.substLifetimes σ Ω →
      DirectReorg D Δ Γ Ω Γ' Ω'
  | substLifetimes : ∀ {σ : Lifetime → Lifetime},
      Function.Injective σ →
      (∀ α ∈ Γ.frozen, σ α = α) →
      BC.LftCtx.substLifetimes σ Γ = Γ' →
      Env.substLifetimes σ Ω = Ω' →
      DirectReorg D Δ Γ Ω Γ' Ω'
  | endLifetimes : ∀ {Alpha : Finset Lifetime} {Ωe : Env},
      BC.IsEndableLftGroup Γ Alpha →
      Endable D Δ Γ Alpha Ω →
      Γ' = Γ.endLifetimes Alpha →
      ReorgEnd D Δ (Γ.killSet Alpha) Alpha Ω Ωe →
      Ωe.noLifetimeFor Alpha →
      /- Phase-exit condition: no cycle may be left broken when the phase ends,
         which is exactly the simulation invariant's own requirement. -/
      Ωe.ClosedCycles →
      Env.EndLifetimes D Alpha Ωe Ω' →
      DirectReorg D Δ Γ Ω Γ' Ω'

/-- The full reorganization judgement.

    The reference states `Reorg-Refl` and `Reorg-Trans` as rules of the
    judgement itself. Here the judgement is instead the reflexive-transitive
    closure of the direct rules above, so those two have no constructor of their
    own and do not appear in the generated document. The two presentations are
    equivalent. -/
@[typst "jreorg" [true, true, true, true, true, true]]
def Reorg (D : BC.DeclCtx) (Δ : TyVarCtx) (Γ : LftCtx)
    (Ω : Env) (Γ' : LftCtx) (Ω' : Env) : Prop :=
  Relation.ReflTransGen
    (fun s t : LftCtx × Env => DirectReorg D Δ s.1 s.2 t.1 t.2)
    (Γ, Ω) (Γ', Ω')

/-! ### DocGen annotations -/
attribute [docRule "Literal"] Value.EndLifetimes.lit
attribute [docRule "Var"] Value.EndLifetimes.var
attribute [docRule "Tuple"] Value.EndLifetimes.tuple
attribute [docRule "MutLoan"] Value.EndLifetimes.mutLoan
attribute [docRule "MutBorrow"] Value.EndLifetimes.mutBorrow
attribute [docRule "DeadMutBorrow-None"] Value.EndLifetimes.deadMutBorrowNone
attribute [docRule "DeadMutBorrow-Some"] Value.EndLifetimes.deadMutBorrowSome
attribute [docRule "CyclicMutLoan"] Value.EndLifetimes.cyclicMutLoan
attribute [docRule "CyclicMutBorrow"] Value.EndLifetimes.cyclicMutBorrow
attribute [docRule "VirtualMutLoan"] Value.EndLifetimes.virtualMutLoan
attribute [docRule "FakeMutableLoan"] Value.EndLifetimes.fakeMutLoan
attribute [docRule "SharedLoan"] Value.EndLifetimes.shrLoan
attribute [docRule "SharedBorrow"] Value.EndLifetimes.shrBorrow
attribute [docRule "DeadSharedBorrow-None"] Value.EndLifetimes.deadShrBorrowNone
attribute [docRule "DeadSharedBorrow-Some"] Value.EndLifetimes.deadShrBorrowSome
attribute [docRule "Box"] Value.EndLifetimes.box
attribute [docRule "Adt"] Value.EndLifetimes.adt
attribute [docRule "Bottom-None"] Value.EndLifetimes.botNone
attribute [docRule "Bottom-Some"] Value.EndLifetimes.botSome

attribute [docRule "DeadMutableBorrow"] DirectReorgEnd.deadMutBorrow
attribute [docRule "DeadSharedBorrow"] DirectReorgEnd.deadShrBorrow
attribute [docRule "SharedBorrow-Keep"] DirectReorgEnd.shrBorrowKeep
attribute [docRule "SharedBorrow-Kill"] DirectReorgEnd.shrBorrowKill
attribute [docRule "SharedLoan"] DirectReorgEnd.shrLoan
attribute [docRule "MutableBorrow-Keep"] DirectReorgEnd.mutBorrowKeep
attribute [docRule "MutableBorrow-Kill"] DirectReorgEnd.mutBorrowKill
attribute [docRule "MutableBorrow-Cyclic"] DirectReorgEnd.mutBorrowCyclic
attribute [docRule "CyclicMutableBorrow"] DirectReorgEnd.cyclicMutBorrow
attribute [docRule "CyclicMutableBorrow-Keep"] DirectReorgEnd.cyclicMutBorrowKeep
attribute [docRule "CyclicMutableLoan"] DirectReorgEnd.cyclicMutLoan
attribute [docRule "VirtualMutLoan"] DirectReorgEnd.virtualMutLoan
attribute [docRule "FakeMutableLoan"] DirectReorgEnd.fakeMutLoan

attribute [docRule "Subtype"] DirectReorg.subtype
attribute [docRule "Equiv"] DirectReorg.equiv
attribute [docRule "FreshLifetime"] DirectReorg.freshLifetime
attribute [docRule "AddConstraint"] DirectReorg.addConstraint
attribute [docRule "CollapseLifetimes"] DirectReorg.collapseLifetimes
attribute [docRule "SubstLifetimes"] DirectReorg.substLifetimes
attribute [docRule "EndLifetimes"] DirectReorg.endLifetimes

end BorrowCheck.LLBCA

end
