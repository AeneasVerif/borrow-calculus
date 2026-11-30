module

public import BorrowCheck.LLBCA.Proofs.Sim.Call.Frame.TrackedUncrossableD
public import BorrowCheck.LLBCA.Proofs.Sim.Environment.SpineFixed
public import BorrowCheck.LLBCA.Proofs.Sim.Call.Frame.GiveBackDef
public import BorrowCheck.LLBCA.Proofs.Sim.Call.Frame.CallerLandedCarry
public import BorrowCheck.LLBCA.Proofs.Sim.Call.Frame.P3Exposed
public import BorrowCheck.LLBCA.Proofs.Sim.Call.Frame.HolderLink288
public import BorrowCheck.LLBCA.Proofs.Sim.Call.Frame.SlotSafeBase328
public import BorrowCheck.LLBCA.Proofs.Sim.Reorg.EndLifetimes.ActTUDef118
public import BorrowCheck.LLBCA.Proofs.Sim.Reorg.EndLifetimes.ExitOSVDef

/-!
# The open value-level obligations of the P3D transports (proof layer)

`Env.P3DTransportOpen` and its single open proof `Env.P3DTransportOpen.residue_TODO`, with the
value-level pull-back `Value.P3DBackTuD` they are stated with. Round 42: moved here from
`TrackedUncrossableDOpen.lean` (unchanged but for the F6″ subjects `Value.HardLoanAt` in
`Value.P3DBackTuD`) so that the write kit (`TrackedUncrossableDWrite.lean`) could use the
round-42 constructor `deadEndCrossEnd`, deleted with `spineFixedInertLoan` in round 48 (fix N of
`reports/bc3-inv-deadend.md`: the `∅` layers no longer read the node).
Round m352A: `Env.P3DTransportOpen` and `Env.P3DTransportOpen.residue_TODO` moved further down, to
`Environment/Invariant.lean` (so that the temporary default row of the field
`Env.SimInvariant.outerNFSyn` is one of its constructors); what stays here are the helpers and
projections of its rows (`Env.endPromSafe_m333B`) and the parked obligations `Env.P3DParked_m132D`.
-/

@[expose] public section

namespace BorrowCheck.LLBCA

open BorrowCheck.BC (LftCtx)

variable {D : BC.DeclCtx}

/-- Proof-only: **the lifetime map `f` carries the anchor chains of `E` into those of `E'`** (what
    the hiding-chain disjunct of `Value.LandedAt` reads of its environment). -/
def Env.ChainMapTuD (f : Lifetime → Lifetime) (E E' : Env) : Prop :=
  ∀ a η, η ∈ Env.chain E a → f η ∈ Env.chain E' (f a)

/-- Proof-only: **the deep crossability and the landing of `v'` pull back to `v`**, through the
    lifetime map `f` of the heads (`id` but for a lifetime substitution): a crossable borrow of
    `v'` is the image of a crossable borrow of `v` (its view, or `none`), and a hard loan of `v'`
    (F6″) is landed or the image of a loan of `v` whose landing carries over, read in any
    environments whose anchor chains `f` carries. -/
def Value.P3DBackTuD (D : BC.DeclCtx) (f : Lifetime → Lifetime) (v v' : Value) : Prop :=
  (∀ (S : PathElems) (ℓ : LoanId) (α₀ : Lifetime) (α : Option Lifetime) (τ_p_0 τ_p : BC.Ty)
      (w : Value), Read v' S (.mutBorrow ℓ α₀ α τ_p_0 τ_p w) → v'.CrossableD D S →
    ∃ (S₀ : PathElems) (ℓ' : LoanId) (α₀' : Lifetime) (α' : Option Lifetime) (τ₁ τ₂ : BC.Ty)
      (w₀ : Value), Read v S₀ (.mutBorrow ℓ' α₀' α' τ₁ τ₂ w₀) ∧ α₀ = f α₀' ∧
      (α = α'.map f ∨ α = none) ∧ v.CrossableD D S₀) ∧
  ∀ (E E' : Env), Env.ChainMapTuD f E E' → ∀ (P : PathElems) (α₀ : Lifetime), v'.HardLoanAt P α₀ →
    v'.LandedAt D E' P α₀ ∨ ∃ (P₀ : PathElems) (α₀' : Lifetime), v.HardLoanAt P₀ α₀' ∧ α₀ = f α₀' ∧
      (v.LandedAt D E P₀ α₀' → v'.LandedAt D E' P α₀)


/-- Proof-only (round m63A): **the landing half of `Value.P3DBackTuD`** (its second conjunct): a
    hard loan of `v'` is landed, or the image of a hard loan of `v` whose landing carries over.
    What a P3D transport owes at the empty tracked family (`Env.P3D.dropDeadHidden`). -/
def Value.P3DLandBackTuD_m63A (D : BC.DeclCtx) (f : Lifetime → Lifetime) (v v' : Value) : Prop :=
  ∀ (E E' : Env), Env.ChainMapTuD f E E' → ∀ (P : PathElems) (α₀ : Lifetime), v'.HardLoanAt P α₀ →
    v'.LandedAt D E' P α₀ ∨ ∃ (P₀ : PathElems) (α₀' : Lifetime), v.HardLoanAt P₀ α₀' ∧ α₀ = f α₀' ∧
      (v.LandedAt D E P₀ α₀' → v'.LandedAt D E' P α₀)

/-- Proof-only (round m7, K-KIT soft twins): **the soft half of a landing pull-back**: a soft
    landing subject of `v'` (`Value.SoftLoanAt`) is landed, or is the image through `f` of a
    landing subject of `v` whose landing carries over (the soft twin of `Value.P3DBackTuD`'s
    landing conjunct). Round m132D: moved here from
    `TrackedUncrossableDEndPhase.lean` (the theorem `Env.slRemoveEdge_m285I` concludes it; before
    round m289A, the parked field `Env.P3DParked_m132D.slRemoveEdge`). -/
def Value.P3DSoftBackTuD (D : BC.DeclCtx) (f : Lifetime → Lifetime) (v v' : Value) : Prop :=
  ∀ (E E' : Env), Env.ChainMapTuD f E E' → ∀ (P : PathElems) (α₀ : Lifetime),
    v'.SoftLoanAt P α₀ → v'.LandedAt D E' P α₀ ∨ ∃ (P₀ : PathElems) (α₀' : Lifetime),
      v.LandSubjectAt P₀ α₀' ∧ α₀ = f α₀' ∧ (v.LandedAt D E P₀ α₀' → v'.LandedAt D E' P α₀)

/-- Proof-only (round 48, `reports/bc3-inv-gbcyc.md` §3): **a soft slot**, a node a give-back may
    write without a hard loan there: a cyclic mutable loan or a cyclic reserved borrow, a cyclic
    reserved loan, a reservation `RL(false)` or a reserved borrow whose trigger lifetime is not in
    the frozen set `F`. -/
def Value.SoftSlotD (F : Finset Lifetime) (n : Value) : Prop :=
  (∃ (vis : Bool) (ℓ : LoanId) (Α_c : BC.LftSet) (α : Option Lifetime) (τ_f : BC.Ty)
      (τs : List BC.Ty), n = .cyclicMutLoan vis ℓ Α_c α τ_f τs) ∨
  (∃ (ℓ : LoanId) (Α_c : BC.LftSet) (β₀ : Lifetime) (β : Option Lifetime) (τ₀ τ τ_p : BC.Ty)
      (τs : List BC.Ty), n = .cyclicResBorrow ℓ Α_c β₀ β τ₀ τ τ_p τs) ∨
  (∃ (vis : Bool) (ℓ : LoanId) (Α_c : BC.LftSet) (β₀ : Lifetime) (β : Lifetime) (τ_f : BC.Ty)
      (τs : List BC.Ty) (c : Value), n = .cyclicResLoan vis ℓ Α_c β₀ β τ_f τs c ∧ β₀ ∉ F) ∨
  (∃ (ℓ : LoanId) (α₀ : Lifetime) (α : Option Lifetime) (τ_p : BC.Ty) (c : Value) (vis : Bool)
      (β₀ : Lifetime) (β : Option Lifetime) (τ_f : BC.Ty) (τs : List BC.Ty),
      n = .resLoan false ℓ α₀ α τ_p c vis β₀ β τ_f τs ∧ α₀ ∉ F) ∨
  (∃ (res : Bool) (ℓ : LoanId) (α₀ α : Lifetime) (τ_p : BC.Ty) (τs : List BC.Ty)
      (β₀ : Lifetime) (β : Option Lifetime) (τ₀ τ_f : BC.Ty),
      n = .resBorrow res ℓ α₀ α τ_p τs β₀ β τ₀ τ_f ∧ α₀ ∉ F)

/-- Proof-only (round m132D; m130's `Value.SoftSlotB_m130I`, `reports/m130I-part-A.md` A4):
    **the soft slots that are not landing subjects** — the kinds 1, 2, 5 of `Value.SoftSlotD`
    (cyclic mutable loans, cyclic reserved borrows, reserved borrows whose trigger lifetime is not
    in `F`). The kinds 3, 4 (cyclic reserved loans, reservations `RL(false)`) are landing subjects,
    whose slot fact at a dying lifetime is `Env.DyingOuterLanded` itself. -/
def Value.SoftSlotB_m130I (F : Finset Lifetime) (n : Value) : Prop :=
  (∃ (vis : Bool) (ℓ : LoanId) (Α_c : BC.LftSet) (α : Option Lifetime) (τ_f : BC.Ty)
      (τs : List BC.Ty), n = .cyclicMutLoan vis ℓ Α_c α τ_f τs) ∨
  (∃ (ℓ : LoanId) (Α_c : BC.LftSet) (β₀ : Lifetime) (β : Option Lifetime) (τ₀ τ τ_p : BC.Ty)
      (τs : List BC.Ty), n = .cyclicResBorrow ℓ Α_c β₀ β τ₀ τ τ_p τs) ∨
  (∃ (res : Bool) (ℓ : LoanId) (α₀ α : Lifetime) (τ_p : BC.Ty) (τs : List BC.Ty)
      (β₀ : Lifetime) (β : Option Lifetime) (τ₀ τ_f : BC.Ty),
      n = .resBorrow res ℓ α₀ α τ_p τs β₀ β τ₀ τ_f ∧ α₀ ∉ F)

/-- Proof-only (round m50, worker B): **a wrap crossing of the borrow at `S` whose walk passes
    strictly through `W`**: `Value.WrapCrossableAt` with the extra clause that the crossing path
    (from the folded value at `Q`, through its field `k`, the borrow's dereference, to the `⊥`) is
    `W ++ e :: Y`. The crossings a write at `W` can create are of this form
    (`Value.WrapCrossableAt.write_back_notThru_m50B`). -/
def Value.WrapCrossThru_m50B (D : BC.DeclCtx) (root : Value) (S W : PathElems) : Prop :=
  ∃ (Q : PathElems) (T : String) (n : Nat) (αs : List (Option Lifetime)) (θ₀ : BC.Ty)
    (τs : List BC.Ty) (vs : List Value) (ηs : List Lifetime) (ζ : Option Lifetime) (φ : Bool)
    (k : Nat) (_ : k < vs.length) (R P₂ : PathElems) (e : PathElem) (Y : PathElems),
    S = Q ++ .field k :: R ∧ root.FoldedSpineAlong Q ∧
    Read root Q (.adt T n false (some (αs, θ₀)) τs vs ηs ζ φ) ∧
    vs[k].BoxBorrowIteAlong (R ++ .deref :: P₂) ∧
    (∀ T_d, D.HasTypeDecl T T_d →
      ∀ (hk' : k < (T_d.fieldTypesExists n αs τs (ηs.map some)).length), ∃ A : BC.Ty,
        BC.Ty.StructAtI (T_d.fieldTypesExists n αs τs (ηs.map some))[k]
          (PathElems.toBCI (R ++ .deref :: P₂)) (.bot A)) ∧
    Q ++ .field k :: (R ++ .deref :: P₂) = W ++ e :: Y

/-- Proof-only (round m53A): **a wrap crossing of the borrow at `S` whose walk ends at or above
    `W`**: `Value.WrapCrossableAt` with the extra clause that `W` extends the crossing path (from
    the folded value at `Q`, through its field `k` and the borrow's dereference, to the `⊥` of the
    field type). Such a crossing is not changed by a write at `W`
    (`Value.WrapCrossAbove_m53A.write_back_m53A`). -/
def Value.WrapCrossAbove_m53A (D : BC.DeclCtx) (root : Value) (S W : PathElems) : Prop :=
  ∃ (Q : PathElems) (T : String) (n : Nat) (αs : List (Option Lifetime)) (θ₀ : BC.Ty)
    (τs : List BC.Ty) (vs : List Value) (ηs : List Lifetime) (ζ : Option Lifetime) (φ : Bool)
    (k : Nat) (_ : k < vs.length) (R P₂ Z : PathElems),
    S = Q ++ .field k :: R ∧ root.FoldedSpineAlong Q ∧
    Read root Q (.adt T n false (some (αs, θ₀)) τs vs ηs ζ φ) ∧
    vs[k].BoxBorrowIteAlong (R ++ .deref :: P₂) ∧
    (∀ T_d, D.HasTypeDecl T T_d →
      ∀ (hk' : k < (T_d.fieldTypesExists n αs τs (ηs.map some)).length), ∃ A : BC.Ty,
        BC.Ty.StructAtI (T_d.fieldTypesExists n αs τs (ηs.map some))[k]
          (PathElems.toBCI (R ++ .deref :: P₂)) (.bot A)) ∧
    W = Q ++ .field k :: (R ++ .deref :: P₂) ++ Z

/-- Proof-only (round m55A): **the promise subjects of `v'` pull back to `v`**: every exposed
    mutable borrow of `v'` with a landing subject in its content is promise-landed in `v'` (the
    hiding chain read in `E'`), or the same initial lifetime's borrow of `v` (with the same view,
    or the view of `v'` is `none`) is exposed with a landing subject of the same lifetime, or of a
    lifetime satisfying `N` (an arrival below a slot: the slot's lifetime), whose promise landing
    (the chain read in `E`) carries over. -/
def Value.TCPBack_m55A (D : BC.DeclCtx) (N : Lifetime → Prop) (E E' : Env) (v v' : Value) :
    Prop :=
  ∀ (S : PathElems) (ℓ : LoanId) (α₀ : Lifetime) (α : Option Lifetime) (τ_p_0 τ_p : BC.Ty)
    (w : Value) (X : PathElems) (a : Lifetime),
    Read v' S (.mutBorrow ℓ α₀ α τ_p_0 τ_p w) → v'.ExposedMB D S → w.LandSubjectAt X a →
    Value.PromiseLanded D E' v' S w τ_p X a ∨
    ∃ (S₀ : PathElems) (ℓ' : LoanId) (α' : Option Lifetime) (τ₁ τ₂ : BC.Ty) (w₀ : Value)
      (X₀ : PathElems) (a₀ : Lifetime),
      Read v S₀ (.mutBorrow ℓ' α₀ α' τ₁ τ₂ w₀) ∧ (α = α' ∨ α = none) ∧ v.ExposedMB D S₀ ∧
      w₀.LandSubjectAt X₀ a₀ ∧ (a₀ = a ∨ N a₀) ∧
      (Value.PromiseLanded D E v S₀ w₀ τ₂ X₀ a₀ → Value.PromiseLanded D E' v' S w τ_p X a)

/-! ### The open value-level obligations -/

/-- **P3 for the union of two families** (round m2, w3). -/
theorem Env.TrackedUncrossable.union_m2w3 {L₁ L₂ Φ : Nat → Finset Lifetime} {Ω : Env}
    (h₁ : Env.TrackedUncrossable D L₁ Φ Ω) (h₂ : Env.TrackedUncrossable D L₂ Φ Ω) :
    Env.TrackedUncrossable D (fun k => L₁ k ∪ L₂ k) Φ Ω := by
  intro k π x root ℓ α₀ α τ_p_0 τ_p w hout hb hr htr
  rcases htr with ⟨hl₀, hn⟩ | ⟨a, ha, hla, hn⟩
  · rcases Finset.mem_union.mp hl₀ with h | h
    · exact h₁ k π x root ℓ α₀ α τ_p_0 τ_p w hout hb hr (.inl ⟨h, hn⟩)
    · exact h₂ k π x root ℓ α₀ α τ_p_0 τ_p w hout hb hr (.inl ⟨h, hn⟩)
  · rcases Finset.mem_union.mp hla with h | h
    · exact h₁ k π x root ℓ α₀ α τ_p_0 τ_p w hout hb hr (.inr ⟨a, ha, h, hn⟩)
    · exact h₂ k π x root ℓ α₀ α τ_p_0 τ_p w hout hb hr (.inr ⟨a, ha, h, hn⟩)

/-- **P3-X for the union of two families** (round m50, worker B; twin of
    `Env.TrackedUncrossable.union_m2w3`). -/
theorem Env.TrackedUncrossableX.union_m50B {L₁ L₂ Φ : Nat → Finset Lifetime} {Ω : Env}
    (h₁ : Env.TrackedUncrossableX D L₁ Φ Ω) (h₂ : Env.TrackedUncrossableX D L₂ Φ Ω) :
    Env.TrackedUncrossableX D (fun k => L₁ k ∪ L₂ k) Φ Ω := by
  intro k π x root ℓ α₀ α τ_p_0 τ_p w hout hb hr htr hx
  rcases htr with ⟨hl₀, hn⟩ | ⟨a, ha, hla, hn⟩
  · rcases Finset.mem_union.mp hl₀ with h | h
    · exact h₁ k π x root ℓ α₀ α τ_p_0 τ_p w hout hb hr (.inl ⟨h, hn⟩) hx
    · exact h₂ k π x root ℓ α₀ α τ_p_0 τ_p w hout hb hr (.inl ⟨h, hn⟩) hx
  · rcases Finset.mem_union.mp hla with h | h
    · exact h₁ k π x root ℓ α₀ α τ_p_0 τ_p w hout hb hr (.inr ⟨a, ha, h, hn⟩) hx
    · exact h₂ k π x root ℓ α₀ α τ_p_0 τ_p w hout hb hr (.inr ⟨a, ha, h, hn⟩) hx

/-- Proof-only (round m132D; m130's `Env.CallerLandedResidual_m130I`, `reports/m130I-part-B.md`
    B2): the residual slice of `Env.CallerLandedCarry_m21w3 D L F Ω` at a body state whose context is
    `Γ_b`: the subjects the body's stored outer clauses do not cover. Landing half: a landing
    subject of a frame below the caller's whose lifetime is not hidden, frozen in `Γ_b`, not in
    `F`. Promise half: the borrow is no promise subject of `Γ_b`, or the content subject's
    lifetime is not hidden and frozen in `Γ_b`. -/
def Env.CallerLandedResidual_m130I (D : BC.DeclCtx) (Γ_b : BC.LftCtx) (L F : Finset Lifetime)
    (Ω : Env) : Prop :=
  (∀ (π : Path) (x : String) (root : Value) (α₀ : Lifetime),
    Ω.outFrames.OutsideCurFrame π → Ω.outFrames.bindings[π.pos]? = some (.named x, root) →
    root.LandSubjectAt π.projs α₀ → α₀ ∉ F → α₀ ∉ Ω.hidden → α₀ ∈ Γ_b.frozen →
    root.LandedAt D Ω π.projs α₀) ∧
  ∀ (π : Path) (x : String) (root : Value) (ℓ : LoanId) (α₀ : Lifetime)
    (α : Option Lifetime) (τ_p_0 τ_p : BC.Ty) (w : Value) (X : PathElems) (a : Lifetime),
    Ω.outFrames.OutsideCurFrame π → Ω.outFrames.bindings[π.pos]? = some (.named x, root) →
    Read root π.projs (.mutBorrow ℓ α₀ α τ_p_0 τ_p w) →
    ((α₀ ∈ Ω.hidden ∨ ∃ b, α = some b ∧ b ∈ Ω.hidden) ∨
      ((α₀ ∈ L ∧ α₀ ∉ F) ∨ ∃ b, α = some b ∧ b ∈ L ∧ b ∉ F)) →
    root.ExposedMB D π.projs → w.LandSubjectAt X a → a ∉ F →
    ((¬ (α₀ ∈ Ω.hidden ∨ ∃ b, α = some b ∧ b ∈ Ω.hidden) ∧
        ¬ ((α₀ ∈ Γ_b.live ∧ α₀ ∉ Γ_b.frozen) ∨ ∃ b, α = some b ∧ b ∈ Γ_b.live ∧ b ∉ Γ_b.frozen)) ∨
      (a ∉ Ω.hidden ∧ a ∈ Γ_b.frozen)) →
    Value.PromiseLanded D Ω root π.projs w τ_p X a

/-- A binding of the frames below the caller's frame, seen from the body, is a binding of the body
    environment outside its current frame. -/
theorem Env.outOut_binding_m130I {Ω : Env} {π : Path} {b : Binder} {root : Value}
    (hb : Ω.outFrames.bindings[π.pos]? = some (b, root)) :
    Ω.bindings[Ω.curFrame.bindings.length + π.pos]? = some (b, root) ∧
      Ω.curFrame.bindings.length ≤ Ω.curFrame.bindings.length + π.pos := by
  have h := Env.outFrames_getElem?_of_ge (Ω := Ω)
    (i := Ω.curFrame.bindings.length + π.pos) (Nat.le_add_right _ _)
  rw [Nat.add_sub_cancel_left] at h
  exact ⟨h ▸ hb, Nat.le_add_right _ _⟩

/-- **`callBodyLanded` reduced**: the carry at the body's final state follows from the body's
    stored outer landing clauses (conjuncts of its final `Env.SimInvariant`) and the residual
    slice. -/
theorem Env.CallerLandedCarry.of_outer_m130I {Γ_b : BC.LftCtx} {L F : Finset Lifetime} {Ω : Env}
    (hlo : Env.LoansLandedOuter D Γ_b Ω) (hpo : Env.PromiseLandedOuter D Γ_b Ω)
    (hres : Env.CallerLandedResidual_m130I D Γ_b L F Ω) :
    Env.CallerLandedCarry_m21w3 D L F Ω := by
  refine ⟨fun π x root α₀ hout hb hs hF => ?_, fun π x root ℓ α₀ α τ_p_0 τ_p w X a hout hb hr
    hsub hexp hs ha => ?_⟩
  · obtain ⟨hb', hi⟩ := Env.outOut_binding_m130I hb
    by_cases hh : α₀ ∈ Ω.hidden
    · exact hlo _ x root π.projs α₀ hb' hs hi (.inl hh)
    · by_cases hf : α₀ ∈ Γ_b.frozen
      · exact hres.1 π x root α₀ hout hb hs hF hh hf
      · exact hlo _ x root π.projs α₀ hb' hs hi (.inr hf)
  · obtain ⟨hb', hi⟩ := Env.outOut_binding_m130I hb
    by_cases hsb : (α₀ ∈ Ω.hidden ∨ ∃ b, α = some b ∧ b ∈ Ω.hidden) ∨
        ((α₀ ∈ Γ_b.live ∧ α₀ ∉ Γ_b.frozen) ∨ ∃ b, α = some b ∧ b ∈ Γ_b.live ∧ b ∉ Γ_b.frozen)
    · by_cases hcov : a ∈ Ω.hidden ∨ a ∉ Γ_b.frozen
      · have hps : Env.PromiseSubject Γ_b Ω (Ω.curFrame.bindings.length + π.pos) α₀ α := by
          rcases hsb with h | h
          · exact .inl h
          · exact .inr ⟨hi, h⟩
        exact hpo _ x root π.projs ℓ α₀ α τ_p_0 τ_p w X a hb' hr hi hps hexp hs hcov
      · exact hres.2 π x root ℓ α₀ α τ_p_0 τ_p w X a hout hb hr hsub hexp hs ha
          (.inr ⟨fun h => hcov (.inl h), Classical.byContradiction fun h => hcov (.inr h)⟩)
    · exact hres.2 π x root ℓ α₀ α τ_p_0 τ_p w X a hout hb hr hsub hexp hs ha
        (.inl ⟨fun h => hsb (.inl h), fun h => hsb (.inr h)⟩)

/- Round m352A: the definition `Env.CallerLandedResidualN_m270I` moved verbatim to
   `Environment/OpenRowDefs352.lean` (below `Invariant.lean`, where the row
   `Env.P3DTransportOpen.callBodyLandedRes_m130I` that reads it now lives). -/

/-- Proof-only (round m321A): **G-SLOT at the root**, the first part of the row
    `Env.P3DTransportOpen.outerSlotRobust` from round m321A to round m328B (its statement before
    round m321A, verbatim): at a named binding outside the current frame, a slot `W` on a folded
    spine, not in activated content, deep below `⊥`, receiving a node `n` along whose path `X` the
    first node without a conditional child holds a live reservation, is still covered at `W ++ X`.
    Round m328B: **no longer asserted by the row** (its seven arrival uses take the slot premise
    `Env.SlotSafeAt_m328B` and read `Value.BelowBotD.arrivalT_m328B`); kept as a named statement
    for the scratch regressions (KD7, KD9H). -/
def Env.OuterSlotRobust_m321A (D : BC.DeclCtx) : Prop :=
  ∀ {Ω : Env} {p : Nat} {x : String} {root root' n : Value} {W X : PathElems},
    Ω.curFrame.bindings.length ≤ p → Ω.bindings[p]? = some (.named x, root) →
    root.BelowBotD D W → root.FoldedSpineAlong W → ¬ root.InArlArbContent W →
    Write root W n root' → (∃ y, Read n X y) →
    (∃ Z z, Z <+: X ∧ Read n Z z ∧ z.HoldsLiveRes ∧
      ∀ Z' z', Z' <+: Z → Z' ≠ Z → Read n Z' z' → z'.childAt .ifThenElse ≠ none) →
    root'.BelowBotD D (W ++ X)

/- Round m352A: `Env.EndSlotSafeRow_m328B` (the first part of the row
   `Env.P3DTransportOpen.outerSlotRobust`, the slot fact `Env.OuterSlotSafeL_m328B` at an End's
   entry; FALSE as a consequence of `sim_inv` alone) is DELETED: B8 derives the slot fact from the
   stored conjunct `outer_nf_syn` (`Env.SimInvariant.outerNFSyn`,
   `Env.OuterNFSyn_m349I.outerSlotSafe'`, `Call/Frame/OuterNFSyn349.lean`; design C2-FD of
   `reports/bc3-wI-m349.md`, attacked by `reports/bc3-wC-m351.md`). -/

/- Round m352A: `Env.EndPromSafeRow_m333B` moved verbatim to `Environment/Invariant.lean` (with
   the residue `Env.P3DTransportOpen`, below the builders of `Env.SimInvariant`). -/

/-- Proof-only (round m316A, EL-3 of `reports/bc3-wI-m285.md`; moved here from
    `TrackedCrossPromiseKit.lean` in round m321A): **the residue of the parked field
    `Env.P3DParked_m132D.coversHolder` as a named proposition** (its statement verbatim): a promise
    walk ending at a link above an arrival holding a live reservation survives the arrival. The
    TCP-S kit's hard-slot lemmas take it as an explicit hypothesis (`hcov`). The **promise twin**
    of `Env.OuterSlotRobust_m321A` (the slot below a link chain under the `⊥`, for the promise walk
    of a borrow's content instead of an anchor walk of the root). Round m321A: the second part of
    the row `Env.P3DTransportOpen.outerSlotRobust` (`Env.coversHolderLink_m321A`). UNKNOWN.
    Round m333B: **no longer asserted by the row** (the End run's arrivals take the promise-slot
    premise `Env.PromSafeAt_m333B`, `Value.PromiseLandedFree_m316A.slotS_m333B`); kept as a named
    statement for the parked kit (`Env.P3DParked_m132D`, `Env.TrackedCrossPromise.giveBackH_m316A`). -/
def Env.CoversHolderLink_m316A (D : BC.DeclCtx) : Prop :=
  ∀ {v v' x n m : Value} {W P : PathElems} {τ u : BC.Ty},
    Value.StructAtD D true v τ P u → Write v W x v' → Read v W n → P <+: W → ¬ W <+: P →
    Read v P m → m.IsLink_m288I → x.HoldsLiveRes → ¬ n.HoldsLiveRes →
    Value.StructAtD D true v' τ P u

/-- Proof-only (round m316A; moved here from `TrackedCrossPromiseKit.lean` in round m321A): **the
    parked field `Env.P3DParked_m132D.tcpSlotLive_m55A` as a named proposition** (its statement
    verbatim): G-SLOT at a live reservation in a borrow's content — the **promise twin** of
    `Env.OuterSlotRobust_m321A` (the cover of the slot by the borrow's promise walk, or deep `⊥`
    inside the content, survives an arrival holding a live reservation). Round m321A: the third part
    of the row `Env.P3DTransportOpen.outerSlotRobust` (`Env.tcpSlotLive_m321A`); round m333B: no
    longer asserted by the row (as `Env.CoversHolderLink_m316A`). FALSE as a bare
    value-level proposition (as the first part); TRUE-argued at its use, tied to OSC-2 (the slot
    fact established at the reveal carried to the End), as the first part. Read only by
    `Value.slotCover_m55A`. -/
def Env.TcpSlotLive_m316A (D : BC.DeclCtx) : Prop :=
  ∀ {w₀ w x : Value} {Y Z : PathElems} {τ : BC.Ty},
    Write w₀ Y x w → (∃ y, Read x Z y) →
    ((∃ B, Value.StructAtD D true w₀ τ Y (.bot B)) ∨ w₀.BelowBotD D Y) →
    (∃ Z' z, Z' <+: Z ∧ Read x Z' z ∧ z.HoldsLiveRes ∧
      ∀ Z'' z', Z'' <+: Z' → Z'' ≠ Z' → Read x Z'' z' → z'.childAt .ifThenElse ≠ none) →
    Value.PromiseCovers D w τ (Y ++ Z) ∨ w.BelowBotD D (Y ++ Z)

/- Round m352A (`reports/bc3-wA-m352.md` cp. 1): the residue `Env.P3DTransportOpen` (its
   constructors and docstrings verbatim) and its open proof `Env.P3DTransportOpen.residue_TODO`
   moved to `Environment/Invariant.lean`, right after `Env.SimInvariant`, so that the temporary
   default row of the field `Env.SimInvariant.outerNFSyn` (`outerNFSyn_m352A`) can be one of its
   constructors: the builders of `Env.SimInvariant` start in `Invariant.lean`, and no other residue
   lives that low. The definitions its rows read moved to `Environment/OpenRowDefs352.lean`. -/

/-- Proof-only (round m132D, `reports/bc3-wI-m130.md` plan R1): **the parked obligations of B8's
    P3DK / P3DNext thread**, the five former rows of `Env.P3DTransportOpen` that were reached only
    through it (`slRemoveEdge`, `coversHolder`, `tcpSlotLive_m55A`, `tcpGiveBackSoft_m55A`,
    `tcpSlEdge_m58A`; kernel-term cut census, `reports/bc3-wD-m132.md` Checkpoint 0). B8
    (`reorganization_endLifetimes_caller_framed_of`) recomputed `Env.P3DK` (TCP-S ∧
    `Env.OuterLoansLandedD`) across the End run, the metadata End and the dead-hidden cleanup, and
    `Env.P3DNext` along the post-phase walk, only to fill a component of `Env.ProgressPremises` that
    no proved lemma read (m130 F-1); the thread is cut there. Its kit (the TCP-S kit
    `TrackedCrossPromiseKit.lean`, `Env.P3D.dropDeadHidden`, `Env.P3D.endPhase_dl`, …) is kept as a
    library taking this structure as an explicit hypothesis, for the design round that gives it a
    real consumer (m130 B-R4: a per-depth `Env.P3DK D Λ Ψ` in `Call.OutcomeCarry`). Nothing reached
    from the top-level theorem takes it. The fields keep the rows' statements and verdicts.
    Round m289A (EL-1 of `reports/bc3-wI-m285.md`): the fields `slRemoveEdge` and
    `tcpSlEdge_m58A` are **deleted** — the first is the theorem `Env.slRemoveEdge_m285I`
    (`TrackedUncrossableDEndPhase.lean`, its statement verbatim, both halves), the second was
    FALSE as a bare proposition and is not needed at its only use
    (`Value.PromiseLanded.slIn_m58A` is proved without it, `TrackedCrossPromiseKit.lean`).
    Round m292A: the field `writeHolderAny` (added round m284A) is **deleted** (its readers have a
    non-link subject node, `Value.BelowBotD.write_res_tuD`); `coversHolder` is **narrowed** to an
    arrival strictly below the walk's end at a link (its other cases are
    `Value.StructAtD.coversHolder_closed_m288I` / `.coversHolder_below_m292A`). -/
structure Env.P3DParked_m132D (D : BC.DeclCtx) : Prop where
  /-- **A promise's `⊥` cover across a write creating a holder of a live reservation** (round 57,
      the `writeHolder` family for `Value.StructAtD`, used by `Value.StructAtD.write_res_m55A`): a
      write of `x` holding a live reservation over a node `n` holding none, not above the end of
      the walk, can remove a reserved-loan future the walk reads (F2′). Owed: the walk survives.
      Parked in round m132D (former row `Env.P3DTransportOpen.coversHolder`).
      Round m292A (`reports/bc3-wI-m288.md` item 3): **narrowed to its residue**. The walk is
      kept whenever no node it reads reaches the write through links
      (`Value.StructAtD.write_link_m288I`, `Call/Frame/HolderLink288.lean`); in particular when the
      node at the walk's end, or at a path below it not below the write, is not a link
      (`Value.StructAtD.coversHolder_closed_m288I`, `.coversHolder_below_m292A`: the promise kits'
      writes off the subject, `Value.PromiseLanded.write_in_m55A` and
      `Value.PromiseLanded.writeContent_pk`, no longer read this field). Left: an arrival
      strictly below the walk's end (`hPW`) whose end node is a link (`hm`) — the promise twin of
      `Env.P3DTransportOpen.outerSlotRobust` (the slot below a link chain under the `⊥`), read only
      by `Value.PromiseLanded.slot_m55A`. UNKNOWN (the promise-walk cut of m288I item 3;
      `tcpSlotLive_m55A`'s open sub-case). -/
  coversHolder : ∀ {v v' x n m : Value} {W P : PathElems} {τ u : BC.Ty},
      Value.StructAtD D true v τ P u → Write v W x v' → Read v W n → P <+: W → ¬ W <+: P →
      Read v P m → m.IsLink_m288I → x.HoldsLiveRes → ¬ n.HoldsLiveRes →
      Value.StructAtD D true v' τ P u
  /-- **G-SLOT at a live reservation, in the content of a borrow** (round m55A; the promise twin of
      `Env.P3DTransportOpen.outerSlotRobust`, used by `Value.PromiseLanded.slot_m55A`): a
      give-back writes `x` at the slot `Y` of the content `w₀` of an exposed outer borrow, whose
      promise walk reaches `⊥` exactly at the slot, or which is deep below `⊥` there (`hcov`);
      along the path `Z` of an arrived subject, the first node without a conditional child is a
      live reservation (`hlive`). Owed: the arrival is covered in `w`. FALSE as a bare value-level
      proposition (as `outerSlotRobust`); TRUE-argued (unreachable) at its use, by the argument of
      `outerSlotRobust` (`reports/bc3-atk-c5.md`; re-based by `reports/m130I-part-A.md` A5 on "no
      outer `⊥` witness goes through a reserved-loan type's future above a dying slot"). Parked in
      round m132D (former row `Env.P3DTransportOpen.tcpSlotLive_m55A`). -/
  tcpSlotLive_m55A : ∀ {w₀ w x : Value} {Y Z : PathElems} {τ : BC.Ty},
      Write w₀ Y x w → (∃ y, Read x Z y) →
      ((∃ B, Value.StructAtD D true w₀ τ Y (.bot B)) ∨ w₀.BelowBotD D Y) →
      (∃ Z' z, Z' <+: Z ∧ Read x Z' z ∧ z.HoldsLiveRes ∧
        ∀ Z'' z', Z'' <+: Z' → Z'' ≠ Z' → Read x Z'' z' → z'.childAt .ifThenElse ≠ none) →
      Value.PromiseCovers D w τ (Y ++ Z) ∨ w.BelowBotD D (Y ++ Z)
  /-- **TCP-S across the give-backs at a soft slot or with a reserved node** (round m55A; used
      only for the constructors `cyclicMutBorrow`, `resBorrowCyclic`, `resBorrowActivate`,
      `cyclicResBorrow`, `cyclicResBorrowMutReturn` of `DirectReorgEnd.GiveBack` in
      `Env.TrackedCrossPromise.giveBack_m55A`). Owed: `Env.TrackedCrossPromise` after the step,
      from it before it, the dying outer loans' landing, the soft-slot landing `hsl`, the unhidden
      dying lifetimes `hG` and the chain inclusions `hC` (round m63A restatement; FALSE as a bare
      proposition before it; round m219A: `hC` of the whole environment only, depth 0 — the
      all-depth inclusion is FALSE at a give-back crossing a frame, crate KGL; the TCP-S kit reads
      the chains of the whole environment only, so the verdict is unchanged). Verdict: TRUE-argued except the soft slots landed deep below `⊥` of
      an anchor above the borrow and `cyclicResBorrow` (UNKNOWN); not mechanized. Parked in round
      m132D (former row `Env.P3DTransportOpen.tcpGiveBackSoft_m55A`). -/
  tcpGiveBackSoft_m55A : ∀ {Δ : TyVarCtx} {G : BC.LftCtx} {L Φ : Nat → Finset Lifetime}
      {a b : Env} {F : Finset Lifetime},
      DirectReorgEnd.GiveBack D Δ G a b → Env.TrackedCrossPromise D L Φ a →
      Env.OuterLoansLandedD D (fun _ => G.live) a → (∀ k, Φ k ⊆ G.live) →
      (∀ (i : Nat) (x : String) (root : Value) (P : PathElems) (n : Value),
        a.curFrame.bindings.length ≤ i → a.bindings[i]? = some (.named x, root) → Read root P n →
        n.SoftSlotD F → ¬ root.FoldedSpineAlong P ∨ root.BelowBotD D P ∨ root.InArlArbContent P) →
      (∀ α₀, α₀ ∉ G.live → α₀ ∉ a.hidden) →
      (Env.ChainSubTuD a b) →
      Env.TrackedCrossPromise D L Φ b
  /- Round m292A: the field `writeHolderAny` (deep below ⊥ across any write creating a holder of a
     live reservation; the former statement of `Env.P3DTransportOpen.writeHolder`, parked in round
     m284A) is **deleted**: every parked reader has a non-link node at the path (a mutable borrow,
     a landing subject) and reads `Value.BelowBotD.write_res_tuD` (row-free) instead. -/

/- Round m352A: `Env.endSlotSafe_m328B` (the projection of the row's former first part,
   `Env.EndSlotSafeRow_m328B`) is DELETED with it; B8 reads
   `Env.OuterNFSyn_m349I.outerSlotSafe'` of the stored conjunct `outer_nf_syn` instead. -/

/-- **The row `Env.P3DTransportOpen.outerSlotRobust`** (round m333B; its only part since round
    m352A): the promise-slot fact at an End's entry (`Env.EndPromSafeRow_m333B`; verdict in the
    row's docstring). Round m333B: replaces the projections `Env.coversHolderLink_m321A`,
    `Env.tcpSlotLive_m321A` (the former second and third parts, deleted). -/
theorem Env.endPromSafe_m333B {Δ : TyVarCtx} {Γ : BC.LftCtx} {Alpha : Finset Lifetime} {Ω : Env}
    (hinv : Env.SimInvariant D Δ Γ [] Ω) (hgroup : BC.NoOutliveFrozen Γ Alpha) :
    Env.DyingPromSafe_m333B D (fun _ => Ω.hidden.toFinset) (fun _ => Γ.frozen)
      (Env.hctx (Γ.kill Alpha) Ω) Ω :=
  Env.P3DTransportOpen.residue_TODO .outerSlotRobust hinv hgroup

end BorrowCheck.LLBCA

end
