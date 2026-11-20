module

public import BorrowCheck.LLBCA.Proofs.Sim.Call.Frame.TrackedUncrossableD
public import BorrowCheck.LLBCA.Proofs.Sim.Environment.SpineFixed
public import BorrowCheck.LLBCA.Proofs.Sim.Call.Frame.GiveBackDef
public import BorrowCheck.LLBCA.Proofs.Sim.Call.Frame.CallerLandedCarry
public import BorrowCheck.LLBCA.Proofs.Sim.Call.Frame.P3Exposed
public import BorrowCheck.LLBCA.Proofs.Sim.Call.Frame.HolderLink288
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

/-- The residual of `Env.CallerLandedResidual_m130I` left after the body's N carry (round m270I; moved here in round m284A, the conclusion of the row
    `Env.P3DTransportOpen.callBodyLandedRes_m130I`):
    landing half unchanged; promise half only at the second disjunct, for a borrow neither of whose
    lifetimes is tracked at depth 1 by the reach-closed family. -/
def Env.CallerLandedResidualN_m270I (D : BC.DeclCtx) (Γ_b : BC.LftCtx) (L F : Finset Lifetime)
    (Ω : Env) : Prop :=
  (∀ (π : Path) (x : String) (root : Value) (α₀ : Lifetime),
    Ω.outFrames.OutsideCurFrame π → Ω.outFrames.bindings[π.pos]? = some (.named x, root) →
    root.LandSubjectAt π.projs α₀ → α₀ ∉ F → α₀ ∉ Ω.hidden → α₀ ∈ Γ_b.frozen →
    root.LandedAt D Ω π.projs α₀) ∧
  ∀ (π : Path) (x : String) (root : Value) (ℓ : LoanId) (α₀ : Lifetime)
    (α : Option Lifetime) (τ_p_0 τ_p : BC.Ty) (w : Value) (X : PathElems) (a : Lifetime),
    Ω.outFrames.OutsideCurFrame π → Ω.outFrames.bindings[π.pos]? = some (.named x, root) →
    Read root π.projs (.mutBorrow ℓ α₀ α τ_p_0 τ_p w) →
    (α₀ ∈ Ω.hidden ∨ ∃ b, α = some b ∧ b ∈ Ω.hidden) →
    ¬ ((α₀ ∈ L ∪ Ω.reach L ∧ α₀ ∉ F ∪ Ω.reach F) ∨
        ∃ b, α = some b ∧ b ∈ L ∪ Ω.reach L ∧ b ∉ F ∪ Ω.reach F) →
    root.ExposedMB D π.projs → w.LandSubjectAt X a → a ∉ F →
    a ∉ Ω.hidden → a ∈ Γ_b.frozen →
    Value.PromiseLanded D Ω root π.projs w τ_p X a

/-- Proof-only: **the open value-level obligations of the P3D transports** (round 35), indexed
    by the proposition each owes; `Env.P3DTransportOpen.residue_TODO` is their single open proof.
    Each constructor is deleted when proved. Round 36 closed `substLifetimes` and
    `eraseCyclicSets` (the node-wise kit, `StructAtDKit.lean`); round 38 narrowed `hiddenWrap` and
    `dropDeadHidden` to their edges (`hiddenWrapArlChild`, `slRemoveEdge`; the path-shifting kit,
    `SlShiftKit.lean`); round 39 closed `cyclicRepr` (fix F-A′, `Value.P3DBackTuD.of_spineFixed`).
    `endLifetimes` is UNKNOWN. Round m3 (w3): the unused `expandFn` (FALSE as stated, round 38)
    and `hiddenWrapArlChild` deleted with their only users (`Env.P3D.expandFn`,
    `Env.P3D.hiddenWrap`, no callers; `reports/bc3-inv-census-m5.md` A2). -/
inductive Env.P3DTransportOpen (D : BC.DeclCtx) : Prop → Prop where
  /- Round m292A (round WH-1 of `reports/bc3-wI-m288.md`): the row `writeHolder` (deep below ⊥
     across a write creating a holder of a live reservation; round 48, fix T; narrowed to the
     arrivals in round m284A; UNKNOWN, exotic) is **deleted**: it is a theorem once the node at
     the subject path `S` is not a link (`SL` / `FML` / `ite`) —
     `Value.BelowBotD.writeHolder_closed_m288I` (`Call/Frame/HolderLink288.lean`, port of m288I's
     kernel-checked scratch): a write changes `Value.HoldsLiveRes` only along the link chain above
     it, and link chains do not branch, so a walk ending at a non-link node not below the write
     never reads a holder the write changes. `Value.BelowBotD.write_res_tuD` takes that premise
     instead of the row's `hsp` / `hslot`; its three users supply it (`Env.TrackedUnexposed.slotWrite`:
     the mutable borrow; `Env.OuterLoansLandedIn.slotWrite`: the landing subject,
     `Value.LandSubjectAt.nonLink_m292A`; `Env.SoftSlotsC_m210C.slotWrite_m284A`: the soft slot,
     `Value.SoftSlotC_m210C.not_link_m292A`). -/
  /- Round m244B: the former row `p3CollapseTracked_m55A` (P3-X across a collapse of lifetimes,
     at the collapsed lifetime; round m55A, restated round m95D, TRUE-argued) is DELETED: under the
     stored conjunct `outer_unexposed` (field `Env.SimInvariant.outerUnexposed`, round m244B) it has
     no instance (`Env.MembersUnexposed_m210C.collapseRow_m238I`,
     `Call/Frame/OuterUnexposedCollapse.lean`: the collapsed `α` is neither frozen nor hidden, so a
     borrow carrying it is a member and not exposed); its use `collapse_tracked_m55A`
     (`Call/Source/PreparedRuntimeReorganization.lean`) now takes the rule's `α ∉ Ω.hidden`. -/
  /- Round m244B: the former row `p3CallEntry` (P3 at the entry of a call body, depths `k + 1`,
     for the caller's live non-frozen lifetimes; round m2; FALSE at crate KF2P before the
     correction of the walk's chain step in the same round, m240C / m242C) is DELETED: its
     conclusion follows verbatim from the caller's stored conjunct `outer_unexposed`
     (`Env.SimInvariant.p3CallEntry_m244B`, from m238I's `p3CallEntry_m238I`,
     `Call/Frame/OuterUnexposed.lean`). The stored conjunct itself is supplied by every
     producer (m238's rounds R2–R6; the temporary row `outerUnexposed_m238I` that supplied it in
     the meantime is deleted, round m268B). -/
  /-- **G-SLOT at a live reservation, at an outer slot** (round 44, claim C-5 of
      `reports/bc3-atk-held.md`; restated round 49 per `reports/bc3-atk-c5.md` §4 (R1)): a value
      given back at the slot of a named binding outside the current frame, deep below `⊥`, whose
      first node without a conditional child along the path `X` of an arrived loan is a live
      reservation. FALSE as a bare value-level proposition (inv-c5 K-W1/K-W2); TRUE-argued
      (unreachable) at its only use, `Env.OuterLoansLandedIn.slotWrite`: a callee give-back's outer
      slot is BC-invisible at the caller's hiding of its lifetime, so its landing witness reaches
      `⊥` at a strict prefix or through type-only steps at the slot, which survive any arrival
      (crate C5-1 refuted, `AtkC5Scratch.lean`). Mechanizing it needs an outer-frame
      BC-invisibility fact, an invariant conjunct (owner decision, R2). Also used by
      `Env.TrackedUncrossableX.slotWrite_m50B` (round m50) and, through it since round m95D, at the
      reserved borrow's path of ReorgEnd-ReservedBorrow-Activate / ReorgEnd-CyclicReservedBorrow
      (a soft slot deep below `⊥` receiving the new borrow over the reservation's content): the
      same shape (an arrival at an outer slot deep below `⊥`); the verdict is carried over, not
      re-examined for that slot.
      Round m132D (`reports/bc3-wI-m130.md` plan R3, `reports/m130I-part-A.md` A5): restated with
      the two premises its uses had for free — the slot is on a folded spine (`hsp`) and not in
      activated content (`hna`; `Value.LandedFreeD.arrival_tuD` now consults those before
      `BelowBotD`). Verdict re-checked: **FALSE as a bare value-level proposition** (unchanged);
      the hiding-shapes objection is moot (the `⊥` witness `h` is given); the row fails only if
      that witness takes `Value.StructAtD.tyResLoan` (a reserved-loan type's future, barred at a
      holder of a live reservation) at the slot or at its shared / fake-loan / conditional chain,
      which needs a Dead-Right reserved-loan type over an `ML` slot (atk-c5 §1.2 (3)(iii): the
      type keeps `β` BC-visible, blocking the hiding fold); **TRUE-argued (unreachable) at its uses**
      on that argument, not on BC-invisibility. The m95D extension (the reserved borrow's path of
      ReorgEnd-ReservedBorrow-Activate / -CyclicReservedBorrow in `slotWrite_m50B`) is **not
      reached**: the value written there is a `mutBorrow` / ARB, whose root has no conditional
      child and holds no live reservation (m130 A5). Uses: `Env.OuterLoansLandedIn.slotWrite`
      (twice), `Env.TrackedUncrossableX.slotWrite_m50B`, the parked
      `Env.TrackedCrossPromiseIn_m55A.slotWrite`. Round m183A (census m181I cp. 3, kernel cut
      walk): reached from the top-level theorem only inside proofs of P3-X statements (the landing
      kit is reached only through `Env.TrackedUncrossableX.endPhase_giveBack_m50B`).
      Round m292A (docstring; `reports/bc3-wA-m284.md` nit, `reports/bc3-wI-m288.md` cp. 1–3):
      **current uses** — `Env.OuterLoansLandedIn.slotWrite` (twice), `Env.TrackedUnexposed.slotWrite`,
      `Env.SoftSlotsC_m210C.slotWrite_m284A` (round m284A), the parked
      `Env.TrackedCrossPromiseIn_m55A.slotWrite` (`Env.TrackedUncrossableX.slotWrite_m50B` no longer
      reads it). **The "unreachable" verdict above is corrected: its premises ARE reached** (m288I
      crate KR1, BC acceptance and value facts kernel-checked: a caller two-phase reservation, moved
      into a mutable borrow at the `res_loan` and hidden by a fold, is given back `FML(∅, RL(true))`
      at an outer slot on a folded spine at a callee End), and its conclusion holds there.
      Round m292A's verdict ("TRUE-argued (reached)", closing from the cut fact
      `Value.SlotCut_m288I` through `Value.BelowBotD.outerSlotRobust_of_cut_m288I`,
      `Call/Frame/HolderLink288.lean`) is WITHDRAWN (round m294A): attacker m291C
      (`reports/bc3-wC-m291.md`) refuted the cut fact as a carried invariant — crates KD1 and KD2
      (BC acceptance kernel-checked) reach, right after a callee's reveal, an in-class dying outer
      slot with `¬ Value.SlotCut_m288I` (KD1: a Dead-Right `⊥` exactly AT the slot; KD2: a
      reserved-loan type with a `⊥` future there), while the row's conclusion still holds at both.
      So the lemma `outerSlotRobust_of_cut_m288I` stays proved but does not close the row.
      Verdict: **UNKNOWN** (no reachable counterexample to the row itself; its closure is pending
      m291C's correction C-DR — the Dead-Right outcome counted as a landing end — which is under
      attack).
      Round m301B (docstring only; `reports/bc3-wC-m296.md`, `reports/bc3-wI-m299.md`): the UNKNOWN
      verdict above is superseded. Verdict: **FALSE AT A REACHABLE USE** (crates KD5, KD7 of m296C,
      KD8 of m299I; BC acceptance kernel-checked: `kd5_bc`, `kd7_bc`, `kd8_bc`). At the End of the
      revealed lifetime in the callee, `reorganization_endLifetimes_caller_framed_of` →
      `Env.MembersUnexposed_m210C.endExit_m237A` → `.endTarget_m229B` → `.endRun_m229B` →
      `Env.TrackedUnexposed.endRun_m229B` → `giveBackC_m210C` (`mutBorrowKill`) →
      `Env.TrackedUnexposed.slotWrite` applies this row with every premise true and its conclusion
      false (`kd5_row_instance`, `kd7_row_instance`, re-checked for every view of the arrived member
      borrow by m299I): the arrival `FML(∅, RL(true, …, MB(ℓt, m, …)))` at the slot holds a live
      reservation at `Z = []` and every anchor walk to `W ++ X` is forced through the
      reservation's content at type `B`, which is no `⊥`. Cause: the current simulation applies no
      DEAD-RIGHT-F to the caller's Dead-Right-typed borrow above the slot at the callee's reveal
      (`reveal_sim` rewrites the current frame only). Fix in progress: DR-F at the reveal (m293C,
      corrected by m296C's C-DRL, adopted by m299I); round DRF-L (m301B, loan-aware existence
      `Env.FoldDeadRightAtFH_m301B.of_deadRightAlongL_m301B`) done, round DRF-R (`reveal_sim`) next;
      the row is then to be deleted by OSC-1′/OSC-2.
      Round m306B (DRF-R, docstring only; `reports/bc3-wB-m306.md`): `reveal_sim` now takes a
      maximal run of guarded outer DEAD-RIGHT-F steps (`Env.revealDrf_maxRun_m306B`, strict P37,
      m172A guard). At KD5 / KD8 the caller's Dead-Right borrow above the slot is rewritten at the
      reveal (`Env.revealDrf_noTrigger_m306B`; scratch `kd5_drf_at_reveal`), so at the End the slot
      is OFF every folded spine and `Value.LandedFreeD.arrival_tuD` takes its off-spine branch: the
      row is no longer applied there (`kd58_drf_fixed`). At KD7 (a caller reservation with frozen
      hard initial lifetimes crossed above the Dead-Right borrow) the step is not in the class (its
      caller-frame kill carry is not available at families tracking those lifetimes), DR-F does not
      fire, and the row is still applied with a false conclusion. Verdict: **FALSE AT A REACHABLE
      USE (KD7)**; no longer reached at KD5 / KD8. Its use in `Env.TrackedUnexposed.slotWrite` is
      NOT avoidable yet: the End's proof receives only `Value.LandedFreeD` at the dying slot (from
      the stored `loans_landed`), and the off-spine fact established at the reveal is neither a
      stored conjunct nor carried across the callee body to the End (that carry is OSC-2). -/
  | outerSlotRobust {Ω : Env} {p : Nat} {x : String} {root root' n : Value} {W X : PathElems}
      (hout : Ω.curFrame.bindings.length ≤ p) (hb : Ω.bindings[p]? = some (.named x, root))
      (h : root.BelowBotD D W) (hsp : root.FoldedSpineAlong W) (hna : ¬ root.InArlArbContent W)
      (hw : Write root W n root') (hX : ∃ y, Read n X y)
      (hlive : ∃ Z z, Z <+: X ∧ Read n Z z ∧ z.HoldsLiveRes ∧
        ∀ Z' z', Z' <+: Z → Z' ≠ Z → Read n Z' z' → z'.childAt .ifThenElse ≠ none) :
      Env.P3DTransportOpen D (root'.BelowBotD D (W ++ X))
  /- Round m284A: the row `softSlotFold` (Q-FOLD, round 48, restated round m132D on
     `Value.SoftSlotB_m130I`: a non-visible soft slot of an outer named binding inside a folded value
     is landed chain-free; TRUE-argued for kinds 1, 2, UNKNOWN for kind 5) is DELETED with its only
     producer `Env.BorrowSlotsLanded_m130I.of_outerFrozen` / `ReorgEnd.Checked.softSlotsLanded`:
     the End run carries the soft-slot fact `Env.SoftSlotsC_m210C` (kinds: cyclic mutable loans,
     cyclic reserved borrows, reserved borrows `res = false`) from its entry, a theorem
     (`Env.SoftSlotsC_m210C.entry`, m210C), step by step with the dying outer loans
     (`ReorgEnd.Checked.dyingSoftC_m284A`, `Call/Frame/SoftSlotsRun284.lean`); the P3-N give-back
     reads it (`Env.TrackedUnexposed.giveBackC_m210C`: a reserved borrow `res = true` is activated in
     place, its new borrow in activated content), and so does the landing half
     (`Env.OuterLoansLandedD.giveBackC_m284A`). The carried fact's transports reach only the
     existing rows `outerSlotRobust` (arrivals) and `writeHolder` (writes off the path). -/
  /- Round m262B: the row `p3xSlotCross_m50B` (P3-X across an arrival, the crossings through the
     slot; UNKNOWN at its only use, `Env.TrackedUncrossableX.slotWrite_m50B`) is DELETED with its
     reader: the caller carries are P3-N (`Env.TrackedUnexposed.giveBack` reads no row of its own),
     `reports/bc3-wB-m262.md`. -/
  /-- **The caller's landing across a call body, residual slice** (round m21, w3, row
      `callBodyLanded`; restated in round m132D as m130's `callBodyLandedRes_m130I`,
      `reports/m130I-part-B.md` B2). The carry `Env.CallerLandedCarry_m21w3 D L F` (the depth-1
      landing and promise facts of the caller's outer frames, `L` the caller's live set frozen in the
      body, `F` its frozen set) at the body's final state follows from the body's final stored outer
      clauses (`Env.LoansLandedOuter`, `Env.PromiseLandedOuter`, conjuncts of its final
      `Env.SimInvariant` `hfin`) and this residual (`Env.CallerLandedCarry.of_outer_m130I`,
      kernel-checked): the subjects the stored clauses exempt — a landing subject of a frame below
      the caller's whose lifetime is not hidden, frozen in the body's final context `Γ_b`, not in
      `F`; a promise subject whose borrow is no `Env.PromiseSubject` of `Γ_b` or whose content
      subject's lifetime is not hidden and frozen in `Γ_b`. Since `Γ_c.live ⊆ Γ_b.frozen`, these are
      the caller-live non-frozen lifetimes and callee lifetimes frozen at the return point (a
      `return` inside a loop). The former row was mis-stated for the current invariant (it did not
      take `hfin`, which is in scope at its use) and its non-residual part is now proved.
      Verdict: **UNKNOWN, TRUE-leaning**; not known false as a bare proposition. Argument: these
      subjects sit in frames below the caller's; the body changes those frames only by End
      give-backs at outer slots, outer walk steps and whole-environment steps — the per-depth P3D
      landing transport (`Env.OuterLoansLandedD` / TCP-S at a threaded family, the kit parked in
      round m132D, `Env.P3DParked_m132D`); crate NSC no longer hits it (its subject is hidden at
      entry and callee-live after the reveal: both in the stored clause). The honest structural
      form is the depth-1 slice of a per-depth landing carry in `Call.OutcomeCarry` (m130 B-R4).
      Round m284A (item 4 of `reports/bc3-wI-m270.md`): **narrowed** to
      `Env.CallerLandedResidualN_m270I` — the body's reach-closed P3-N carry (`hNret` at the use,
      `Call/ExecutionStep.lean`) gives the rest (`Env.CallerLandedResidual.of_N_m270I`,
      `Call/Frame/MembersUnexposed.lean`): the promise half's first disjunct (a non-hidden borrow
      live non-frozen in `Γ_b`) is vacuous (such a borrow is tracked by the carry, hence not
      exposed), and the second is owed only for a borrow with a hidden `α₀` or view, neither
      lifetime tracked at depth 1 (`∉ (L ∪ reach L) \ (F ∪ reach F)`). The landing half (loans)
      is unchanged: P3-N speaks of borrows. Verdict unchanged: **UNKNOWN, TRUE-leaning**; both
      halves need a carry of the caller's landing / promise facts across the body (m238's L1; the
      body's final stored clauses exempt exactly these subjects). -/
  | callBodyLandedRes_m130I {Δ : TyVarCtx} {Γ_c Γ_b : BC.LftCtx} {Ω_e Ω_b : Env} {n : Nat}
      {b : BC.Block} {r : BC.Result} {L F : Finset Lifetime}
      (hinv : Env.SimInvariant D Δ Γ_c [] Ω_e)
      (he : EvalBlock D Δ Γ_c Ω_e n b (.state r Γ_b Ω_b))
      (hL : L ⊆ Γ_c.frozen) (hF : F ⊆ L) (hc : Env.CallerLandedCarry_m21w3 D L F Ω_e)
      (hfin : Env.SimInvariant D Δ Γ_b [] Ω_b) :
      Env.P3DTransportOpen D (Env.CallerLandedResidualN_m270I D Γ_b L F Ω_b)
  /- Round m213A (round G0 of `reports/bc3-wC-m209.md`): the row `crossGapTracked_m131A` (a
     tracked crossed borrow in the gap of an outer activated WRAP / NORM keeps its typings; UNKNOWN)
     is **deleted**. Its two readers (`Env.ExitWrapStepAct.killCarry_m133A`,
     `Env.ActNormStep.killCarry_m105A`) read it only on the gap disjunct in an outer frame; that
     disjunct is removed from both step relations, whose outer clause is now the kept form
     `Env.ActCrossKeptT_m131A` at the trivial class. Every producer supplies it: the walk's
     violator is at a structural path of a visible activated reserved loan's given-back value, so
     a crossing makes the frame not outer (`Env.WalkViolator.actCrossKept_outer_m209C`, from
     `Env.WalkViolator.not_outer_arlStruct_m146D`, i.e. OSV / the stored `outer_anchor`); the
     other producers cross nothing or were already in the kept form. -/
  /- Round m151D: the row `outerStruct_m146D` (OSV at the exit pass's start, round m146D) is
     deleted: B8 reads OSV off the stored conjunct `outer_anchor` (field `outerAnch` of
     `Env.CoreSimInvariant`, `Env.OuterAnchStoredP_m155I.views` and `Env.OuterAnchViews_m147D.osv`). -/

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

/-- TODO(selfref): **the open value-level obligations of the P3D transports**
    (`Env.P3DTransportOpen`), the round-35 temporary open proof of the migration (+1; design R27.36
    §4: the structural-walk kit across the whole-value maps). Verdicts per constructor are in its
    docstrings: `slRemoveEdge` (round m63A: landing half only, its crossing half removed with
    `Env.P3D.dropDeadHidden` restated at `L = ∅`) (E1) TRUE-leaning,
    (E2) TRUE-argued, unreachable, (E3) TRUE-argued (round m3: `hiddenWrapArlChild` and the FALSE
    `expandFn` deleted, unused);
    `endLifetimes` FALSE as stated (round m58A, fix N's `∅` loan layers), deleted with its only
    use restated at the empty tracked family (`Env.P3D.endLifetimes`); round 41's End-exit steps
    `exitLower`, `exitActLower` (FALSE as stated, round m58A, argued; used only by the End-exit
    P3D threading `ExitP3D.lean`, not reached from the top-level theorem) deleted with that
    threading in round m83I (`reports/bc3-wI-m80.md` §5); round 44's
    `giveBackSlotLive` restated round 49 as `outerSlotRobust`, TRUE-argued (unreachable,
    `reports/bc3-atk-c5.md`; widened to `Value.HoldsLiveRes` round 48); round 48's `writeHolder`
    and round 50's `anchorHolder` UNKNOWN, exotic (fix T; deleted round m178A), `softSlotFold`
    (Q-FOLD) and
    `crlFrozenSlot` UNKNOWN (`giveBackOther` deleted); round 50's `softTransport` FALSE as a bare
    proposition, TRUE-argued at each use (K-KIT owes the soft twins); round m2's `p3ReorgRun`
    (FALSE as stated, round m55A) replaced by `p3CollapseTracked_m55A` (TRUE-argued since its
    restatement with `hx`, round m95D), `p3EvalStmt`
    restricted to assignments (round m55A; FALSE as stated before), proved and deleted round m58A
    (`EvalRv.trackedUncrossableX_shrBorrow_m58A`, threaded through `assign_sim_framed_of_namespace`), `p3CallEntry` (round m39: deeper depths only, depth 0 proved) TRUE-argued
    for the initial lifetimes and UNKNOWN for the views, `p3LiftFrozen` FALSE as a bare proposition, UNKNOWN at its uses (round m58A: the TRUE argument refuted by Eval-Loop); round m11's `coverThruRes` UNKNOWN (deleted in round m127I: its only user `Env.PromiseLandedInv.resWrap_pk`, a transport of the old current-frame `promise_landed`, was not reached; now its explicit hypothesis `Value.CoverThruRes_m127I`; both deleted in round m178A, no
    caller); round m21's
    `callBodyLanded` TRUE-argued off the body's frozen set, UNKNOWN (TRUE-leaning) on it (round
    m132D: restated as `callBodyLandedRes_m130I`, owing only that residual); round
    m55A's TCP-S rows (the promise half of `endPhase_TODO` (iii-k)): `tcpSlotLive_m55A` FALSE as a
    bare proposition, TRUE-argued (unreachable) at its use; `tcpGiveBackSoft_m55A` TRUE-argued
    except the anchor-above-the-borrow soft slots and `cyclicResBorrow` (UNKNOWN; round m63A:
    FALSE as a bare proposition as stated before, restated with the soft-slot landing `hsl` and
    the chain premises `hG`, `hC`);
    round m58A: `tcpEndLifetimes_m55A` proved and deleted; `tcpDropDeadHidden_m55A` proved but for its
    edges, now `tcpSlEdge_m58A` (E1 UNKNOWN TRUE-leaning, E2 FALSE as a bare proposition,
    TRUE-argued unreachable).
    Round m95D: `p3xGbReserved_m50B` (FALSE as a bare proposition, `reports/bc3-wC-m85.md` (a))
    deleted — both constructors are proved in `Env.TrackedUncrossableX.giveBack_m50B` from the
    soft-slot landing of the reserved borrow's path (`softSlotFold`, `p3xSlotCross_m50B`,
    `outerSlotRobust` carry the new uses); `p3CollapseTracked_m55A` restated with the borrow's
    exposure `hx` (FALSE as a bare proposition before), TRUE-argued.
    Round m118A: `actTuAtExit_m115I` (ACT-TU⁺ at the End exit pass's entry, the bridging row that
    replaces the deleted residue `Env.exitStep_outerKillCarry_TODO`) FALSE as a bare proposition,
    TRUE-argued at its use (B8). Round m122A: it is narrowed to `actTuEndRun_m122A` (ACT-TU⁺ at
    the end of the End's runtime cleanup; the metadata End, the dead-hidden cleanup and the
    post-phase walk are theorems), same verdict. Round m128C restated it to ACT-HF; m129 argued it
    false at a reachable use (shape KH-B). Round m133A (design KEEP, `reports/bc3-wA-m131.md`):
    `actTuEndRun_m122A` is **deleted** — no fact is threaded from the call entry any more — and
    replaced by `crossGapTracked_m131A` (UNKNOWN; true only for a producer that picks its rewritten
    node by the keep, `reports/bc3-wI-m134.md`; not reached by a proved outer-frame producer).
    Round m213A (round G0 of `reports/bc3-wC-m209.md`): `crossGapTracked_m131A` is **deleted** —
    the two step relations record the kept form in an outer frame, supplied by every producer
    (`Env.WalkViolator.actCrossKept_outer_m209C`).
    Round m132D (`reports/bc3-wI-m130.md` plan R1): B8's P3DK / P3DNext thread is cut (it had no
    proved consumer); the five rows reached only through it — `slRemoveEdge`, `coversHolder`,
    `tcpSlotLive_m55A`, `tcpGiveBackSoft_m55A`, `tcpSlEdge_m58A` — are deleted and parked as the
    fields of `Env.P3DParked_m132D`, an explicit hypothesis of the kit lemmas that used them.
    Round m132D (plan R2, port of `Tests/M130IASoftScratch.lean`): `softTransport` and
    `crlFrozenSlot` are **proved away and deleted** — `Env.OuterLoansLandedD.giveBack` no longer
    uses them (soft arms of `Env.OuterLoansLandedIn.slotWrite` / `selfWrite`, node swap
    `Env.OuterLoansLandedIn.nodeSwap_m130I` for ReorgEnd-CyclicReservedBorrow); the optional
    `hLLs` / `hbs` / `hRs` defaults of `Env.OuterLoansLandedIn.update`, `Env.P3D.update_tuD`,
    `Env.P3D.update_back_tuD`, `Env.P3D.of_bindingsRel_tuD`, `Env.P3D.mapValues_tuD` are now
    ordinary hypotheses; the soft edge of the dead-hidden cleanup is part of the parked field
    `Env.P3DParked_m132D.slRemoveEdge`; `Env.ResFlipAt.landedOff` (no caller) takes `hown`.
    Round m178A (N6a of `reports/bc3-wC-m164.md`): `anchorHolder` is **deleted**. Its only user
    was `Value.CrossableD.write_back_tuD` (the crossing half of the P3D dead-end transports), and
    every use reached from the top-level theorem was at the empty tracked family
    (`ReorgEnd.Checked.dyingOuterLanded`, `Env.P3D.shrEnvEnd` read by
    `Call.Env.TrackedUncrossableX.endPhase_giveBack_m50B`; kernel walk
    `Tests/M178ACensusScratch.lean`). The dead-end transports are now stated at `L = fun _ => ∅`,
    where their crossing half is vacuous; `write_back_tuD`, `write_back_deadEnd_tuD`,
    `write_back_loanChild` and `Value.TypeAnchor.write_res_tuD` are deleted.
    Round m244B (R1 of `reports/bc3-wI-m238.md`): `p3CallEntry` and `p3CollapseTracked_m55A` are
    **deleted** — the field `outerUnexposed` (`outer_unexposed`) of `Env.SimInvariant` gives the
    first (`Env.SimInvariant.p3CallEntry_m244B`) and refutes every instance of the second
    (`Env.MembersUnexposed_m210C.collapseRow_m238I`).
    Round m284A (`reports/bc3-wA-m284.md`): `callBodyLandedRes_m130I` **narrowed** to
    `Env.CallerLandedResidualN_m270I` (the body's P3-N carry gives the rest,
    `Env.CallerLandedResidual.of_N_m270I`); `softSlotFold` **deleted** (the End run carries
    `Env.SoftSlotsC_m210C`, `ReorgEnd.Checked.dyingSoftC_m284A`). Rows left: `writeHolder`,
    `outerSlotRobust`, `callBodyLandedRes_m130I`.
    Round m292A (`reports/bc3-wA-m292.md`): `writeHolder` **deleted** — a theorem once the subject
    node is not a link (`Value.BelowBotD.writeHolder_closed_m288I`, `Call/Frame/HolderLink288.lean`),
    which its three users supply. Rows left: `outerSlotRobust`, `callBodyLandedRes_m130I`. -/
theorem Env.P3DTransportOpen.residue_TODO {p : Prop} (h : Env.P3DTransportOpen D p) : p := by
  -- TODO(selfref): the constructors of `Env.P3DTransportOpen`, verdicts in the docstrings.
  sorry

end BorrowCheck.LLBCA

end
