module

public import BorrowCheck.LLBCA.Proofs.Sim.Call.Frame.TrackedUncrossableD
public import BorrowCheck.LLBCA.Proofs.Sim.Environment.SpineFixed
public import BorrowCheck.LLBCA.Proofs.Sim.Call.Frame.GiveBackDef
public import BorrowCheck.LLBCA.Proofs.Sim.Call.Frame.CallerLandedCarry
public import BorrowCheck.LLBCA.Proofs.Sim.Call.Frame.P3Exposed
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
    `TrackedUncrossableDEndPhase.lean` (the field `Env.P3DParked_m132D.slRemoveEdge` concludes it). -/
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
  /-- **Deep below ⊥ across a write creating a holder of a live reservation** (round 48, fix T of
      `reports/bc3-inv-deadend.md` with `reports/bc3-atk-deadend.md` T.2): the landing walk's
      future reading of a reserved-loan type (`tyResLoan`) is barred at a node holding a live
      reservation through shared, fake mutable loans and conditionals (`Value.HoldsLiveRes`), which
      is not node-local. A write of a value `x` holding one over a node `n` holding none, strictly
      below such a chain read by a landing walk, removes that reading above the write. Owed: deep
      below ⊥ of a path not at or below the write is kept. UNKNOWN, exotic (the claim C-5 family:
      a write delivering a live reservation, possibly wrapped, where none was, below an
      SL/FML/conditional chain an anchor types at a reserved-loan type); the writes whose value
      holds no live reservation (`⊥`, kills, VML/ML/MB nodes) are proved
      (`Value.BelowBotD.write_tuD`). -/
  | writeHolder {root root' x n : Value} {W S : PathElems} (h : root.BelowBotD D S)
      (hw : Write root W x root') (hr : Read root W n) (hW : ¬ W <+: S)
      (hx : x.HoldsLiveRes) (hn : ¬ n.HoldsLiveRes) :
      Env.P3DTransportOpen D (root'.BelowBotD D S)
  /-- **P3-X across a collapse of lifetimes, at the collapsed lifetime** (round m55A; the only
      slice left of the former row `p3ReorgRun`). The former row quantified over **any**
      `Reorg` and was **FALSE as stated** (`reports/bc3-atk-p3x.md` Target 1, checked against the
      Lean in round m55A): `Reorg.subtype` (`EnvSubtype`, Reorganization.lean:822) relates every
      element of the environment, the frames below the current one included, and
      Subtype-MutableBorrow (Subtyping.lean:755) lowers a borrow's view (`LftGe Γ α β`) under
      reflexive subtyping elsewhere; so a run can turn the untracked view of an outer exposed,
      wrap-crossable borrow (inside a fold, a position BC does not see, so `FrameTransportOn`
      does not exclude it) into a tracked one, with `Φ` free. Its producers are now discharged
      one by one (`Call/Source/PreparedRuntimeReorganization.lean`): the reveal and the hidden
      renames by their own P3-X transports (`reveal_sim_framed`, `callee_hiddenAway`), the forget
      and the fresh lifetime by `of_outFrames_eq`, the fold pass by the open premise of
      `runtime_fold_framed`, and the collapse by `Env.TrackedUncrossableX.substLifetimes_m23`
      except at this row. Owed: an outer named borrow whose initial lifetime or view is the
      collapsed `α` (`hα`), and whose image under the collapse `σ` is tracked (`htr`), was
      tracked. Since `α` is not frozen and `L ⊆ Γ.frozen`, this is the collapse's `hnoα`
      (`reports/bc3-w1-r21.md` part 4). Verdict before round m95D: **UNKNOWN**, and **FALSE at
      reachable states** for a buried borrow (`reports/bc3-wC-m85.md` (a): an arrival viewing a
      callee-local `γ`, collapsed onto a tracked caller lifetime: its image is tracked, `γ` was
      not in `L`).
      Round m95D: restated with the borrow's exposure `hx` before the collapse (P3-X reads only
      exposed borrows; `Env.TrackedUncrossableX.substLifetimes_m23` now passes it). Verdict:
      **TRUE-argued** (`reports/bc3-wC-m85.md` (a) item 5), not crated: `α` is neither frozen nor
      hidden (the collapse's premises), so it is neither a caller lifetime (those are frozen in
      the callee) nor hidden by a caller fold; a borrow of an outer frame at an exposed position
      (on a folded spine, not below `⊥`, not in activated content) is typed by its fold's field
      types, whose lifetimes are the fold header's (caller-visible, hence frozen, or hidden by an
      enclosing fold) — so its initial lifetime and view are not `α`, and the row is vacuous.
      The only way an outer borrow carries a callee-local lifetime is an arrival, which lands
      buried (G-SLOT). Weak links: a view below a field's view by `LftGe` (not equal to a header
      lifetime), and a callee rename reaching a caller fold (anchor locality, A-7). -/
  | p3CollapseTracked_m55A {Δ : TyVarCtx} {Γ : BC.LftCtx} {L Φ : Nat → Finset Lifetime}
      {Ω : Env} {σ : Lifetime → Lifetime} {α β : Lifetime} {k : Nat} {π : Path} {x : String}
      {root : Value} {ℓ : LoanId} {α₀ : Lifetime} {α' : Option Lifetime} {τ_p_0 τ_p : BC.Ty}
      {w : Value}
      (hinv : Env.SimInvariant D Δ Γ [] Ω) (hmap : σ α = β) (hnot : α ∉ Γ.frozen)
      (hfix : ∀ a ≠ α, σ a = a) (hL : ∀ k, L k ⊆ Γ.frozen)
      (ho : (Env.outFrames^[k] Ω).OutsideCurFrame π)
      (hb : (Env.outFrames^[k] Ω).bindings[π.pos]? = some (.named x, root))
      (hr : Read root π.projs (.mutBorrow ℓ α₀ α' τ_p_0 τ_p w)) (hx : root.ExposedMB D π.projs)
      (hα : α₀ = α ∨ α' = some α)
      (htr : (σ α₀ ∈ L k ∧ σ α₀ ∉ Φ k) ∨ ∃ a, α'.map σ = some a ∧ a ∈ L k ∧ a ∉ Φ k) :
      Env.P3DTransportOpen D ((α₀ ∈ L k ∧ α₀ ∉ Φ k) ∨ ∃ a, α' = some a ∧ a ∈ L k ∧ a ∉ Φ k)
  /-- **P3 at the entry of a call body, deeper depths, for the caller's live non-frozen
      lifetimes** (round m2, w3; the P3 threading of `call_frozen_induction_step_prot`, which
      replaces the FALSE part (i) of `Env.TrackedUncrossable.endPhase_TODO`). The body's family is
      the caller's live set at every depth, with the frozen sets `Φ_b` of the call. Proved at the
      use: the caller-frozen lifetimes below the caller's frame (`Env.TrackedUncrossable.callEntry`)
      and, round m39 (w3, AvoidsView of `reports/bc3-w3-m36.md`), all of depth `0`
      (`Env.TrackedUncrossable.depth0_avoids_m39w3`: `Φ_b 0` contains every lifetime some hard
      head or some mutable borrow view of the caller's environment carries, and the evaluation of
      the arguments keeps both avoidances, `EvalOp.chain_avoidsHard`/`chain_avoidsView`). This
      constructor owes the rest: at the depths `k + 1` (the frames below the caller's), for the
      caller's live lifetimes that are not caller-frozen, which `Φ_b (k + 1) ⊆ Γ.frozen` tracks.
      Verdict: **TRUE-argued for the initial lifetimes** (the initial lifetimes of the frames below
      the caller are caller-frozen or reached from hidden ones, `outer_frozen`), **UNKNOWN for the
      views** (a borrow of an outer frame viewing a caller-live non-frozen lifetime: the same
      buried-arrival shape as crate TA of `reports/bc3-w3-m27.md`, one frame up). Candidate:
      m28's restriction of P3 to exposed borrows (`Env.TrackedUncrossableX`, `P3Exposed.lean`),
      under which only unburied such borrows are owed. Round m50 (worker B): now owed in the P3-X
      form (the threaded carry is P3-X). Crate TA's shape one frame up (an arrival below a caller
      fold's `⊥`) is buried, so vacuous here; the views half stays **UNKNOWN** for an exposed outer
      borrow viewing a caller-live non-frozen lifetime. Round m183A (census m181I item 9, recording
      m162C F-1): at the top-level call the row is **not derivable from `sim_inv`** (argued false
      as a bare proposition at an arbitrary `Ω`; vacuous at the wrapper); it stays a base row
      (m164C F-1) unless the call contract changes. -/
  | p3CallEntry {Δ : TyVarCtx} {Γ : BC.LftCtx} {Ω Ω_args Ω_e : Env} {held : List Value}
      {Φ_b : Nat → Finset Lifetime}
      (hi : Env.SimInvariant D Δ Γ [] Ω) (hargs : Env.SimInvariant D Δ Γ held Ω_args)
      (hargs_out : Ω_args.outFrames = Ω.outFrames)
      (he_out : Ω_e.outFrames = Ω_args) :
      Env.P3DTransportOpen D (Env.TrackedUncrossableX D
        (fun k => if k = 0 then ∅ else Γ.live \ Γ.frozen) Φ_b Ω_e)
  /-- **P3 for the frozen set of a body context from P3 for the caller's live set** (round m2,
      w3; the P3 threading of a nested call in `Call/Source/SourceExecution.lean`): the nested
      call's interface asks P3 for the frozen set of the body's lifted context
      `liftContext Γ Ξ σ` (`Γ.live ∪ σ(Ξ.frozen)`), the body's result carries P3 for `Γ.live`.
      Verdict: TRUE-argued (no BC rule freezes a lifetime inside a body, so `Ξ.frozen` is the
      signature's frozen lifetimes, whose `σ`-images are the call's lifetime arguments, live in
      the caller's context: the two families coincide). Round m50: in the P3-X form, by the same
      argument (`Env.TrackedUncrossableX.mono`). Round m58A: **that argument is refuted**: BC
      Eval-Loop (`BC/EvalStatement.lean`, the loop rule's `Γ.Le Γ_f`) runs the loop body in a
      fixpoint context whose frozen set may be strictly larger (`LftCtx.Le` only asks
      `Γ.frozen ⊆ Γ_f.frozen`), e.g. a body-local lifetime, whose `σ`-image is not in `Γ.live`;
      and the row quantifies over any `Ξ` (the use site, `SourceStatementLayoutFor`, only gives
      the lower bound `∀ α ∈ f_d.lifetimes, α ∈ Ξ.frozen`). Verdict: **FALSE as a bare
      proposition** (`Ξ` with a frozen `β`, `σ β ∉ Γ.live`, and an outer exposed wrap-crossable
      borrow viewing `σ β`: `hP3` says nothing about it, the conclusion tracks it, and
      `Env.SimInvariant` has no P3 conjunct to exclude it); **UNKNOWN at its uses** (the
      loop-frozen lifetime must also be the view of an outer exposed crossable borrow, reachable
      only through the whole-environment `EnvSubtype` view lowering of round m55A). Restating
      needs a decision on the nested call's P3 interface (`reports/bc3-wA-m58.md`). -/
  | p3LiftFrozen {Δ : TyVarCtx} {Γ Ξ : BC.LftCtx} {σ : Lifetime → Lifetime} {E : Env}
      {Φ : Nat → Finset Lifetime}
      (hinv : Env.SimInvariant D Δ (Call.liftContext Γ Ξ σ) [] E)
      (hP3 : Env.TrackedUncrossableX D (fun _ => Γ.live) Φ E) :
      Env.P3DTransportOpen D
        (Env.TrackedUncrossableX D (fun _ => (Call.liftContext Γ Ξ σ).frozen) Φ E)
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
      kit is reached only through `Env.TrackedUncrossableX.endPhase_giveBack_m50B`). -/
  | outerSlotRobust {Ω : Env} {p : Nat} {x : String} {root root' n : Value} {W X : PathElems}
      (hout : Ω.curFrame.bindings.length ≤ p) (hb : Ω.bindings[p]? = some (.named x, root))
      (h : root.BelowBotD D W) (hsp : root.FoldedSpineAlong W) (hna : ¬ root.InArlArbContent W)
      (hw : Write root W n root') (hX : ∃ y, Read n X y)
      (hlive : ∃ Z z, Z <+: X ∧ Read n Z z ∧ z.HoldsLiveRes ∧
        ∀ Z' z', Z' <+: Z → Z' ≠ Z → Read n Z' z' → z'.childAt .ifThenElse ≠ none) :
      Env.P3DTransportOpen D (root'.BelowBotD D (W ++ X))
  /-- **Q-FOLD** (round 48, `reports/bc3-inv-gbcyc.md` §2, claim GB-5): a soft slot
      (`Value.SoftSlotD`) of a named binding outside the current frame, not visible
      (`Value.VisibleAlong`: else `outer_frozen` puts its trigger lifetime in the frozen set, or
      `Env.OuterCycleFree` excludes it), on a folded spine, not in activated content, is inside a
      folded value (`hfold`) and must be landed chain-free. UNKNOWN for the reservations, reserved
      borrows and cyclic reserved loans (a callee-live trigger lifetime inside a caller fold:
      only by an earlier landed arrival, or by a callee Unfold of a lifetime occurring in a caller
      fold, the anchor-locality question A-7); TRUE-argued for the cyclic loans and cyclic
      reserved borrows (below their cycle partner at the End's entry, `Env.ClosedCycles`; a
      cyclic reserved borrow leaves its cyclic reserved loan's content only inside the content of
      a borrow given back in the same run, i.e. inside an arrival at a landed slot,
      `reports/bc3-wC-m85.md` (a) item 4 — m85's `Env.BrokenCrbBuried`). Not true as a bare
      proposition in general (no premise records the run; argued, not crated). Round m95D: this row is now also the
      source of the non-exposure of the reserved borrow's path at ReorgEnd-ReservedBorrow-Activate
      (reserved borrow, dying `α₀`: UNKNOWN) and ReorgEnd-CyclicReservedBorrow (cyclic reserved
      borrow: TRUE-argued), the premise `hnx` of m85's correction of the deleted row
      `p3xGbReserved_m50B` (`Env.TrackedUncrossableX.giveBack_m50B`).
      Round m132D (`reports/bc3-wI-m130.md` plan R3, `reports/m130I-part-A.md` A4): **restated on
      the three kinds that are not landing subjects** (`hn : n.SoftSlotB_m130I F`: cyclic mutable
      loans, cyclic reserved borrows, reserved borrows with `α₀ ∉ F`). The kinds cyclic reserved
      loan and reservation `RL(false)` are landing subjects; their consumers read them only at a
      dying lifetime, where `Env.DyingOuterLanded` (soft subjects included, dead ⇒ chain-free)
      already gives the slot (`Env.DyingOuterLanded.softSlot_m130I`), or at
      ReorgEnd-CyclicReservedBorrow's loan slot, which needs no slot fact (node swap); their
      former UNKNOWN slices disappear. The producer is now `Env.BorrowSlotsLanded_m130I.of_outerFrozen`.
      Verdicts per kind: cyclic mutable loans and cyclic reserved borrows **TRUE-argued**
      (`Env.ClosedCycles`, m85's `Env.BrokenCrbBuried`); reserved borrows of a callee-dying trigger
      at an exposed folded position **UNKNOWN** (not a consequence of `Env.LoansLandedOuter`: a
      reserved borrow is no landing subject). Still not true as a bare proposition (asked at every
      intermediate state of the End run with no premise recording the run).
      Round m178A (N7 of `reports/bc3-wC-m164.md`, attempted, row unchanged): kind 5 cannot be
      narrowed while P3-X is the carried fact. Its `res = true` slice is still read by
      `Env.TrackedUncrossableX.giveBack_m50B` (ReorgEnd-ReservedBorrow-Activate, `res_b = true`,
      writes `ARB(MB(v_p))` at the reserved borrow's path: `Env.TrackedUncrossableX.selfWrite_m53A`
      does not apply, its `Value.LoanOnlyBBI_m53A` fails at the borrow's `deref`, and the new
      box/borrow path through the written borrow can make an exposed borrow above the slot
      wrap-crossable, which `slotWrite_m50B` excludes by the slot fact). The landing transport does
      not read it (`Env.OuterLoansLandedD.giveBack` uses `selfWrite` there), nor would the P3-N
      twin (`selfWrite`): the slice goes with the P3-N switch. The `res = false` slice needs a
      run-carried fact (no exposed `resBorrow false` node; vacuous at the End entry, m164's
      `no_resBorrowFalse` scratch), with its own transport kit, not written. Checked [L]: no
      `DirectReorgEnd` rule flips `res` in place (`resBorrowKeep` keeps it, `activatedResBorrow`
      rewrites views only); the subtyped values (`subtypedValSequence`) are written only by the
      give-backs, at a loan slot or at the reserved borrow's path. Verdicts unchanged.
      Round m183A (census m181I cp. 3, kernel cut walk): reached from the top-level theorem only
      inside proofs of P3-X statements (its producer `Env.BorrowSlotsLanded_m130I.of_outerFrozen`
      feeds the landing kit, which is reached only through
      `Env.TrackedUncrossableX.endPhase_giveBack_m50B`). -/
  | softSlotFold {Γ : LftCtx} {F : Finset Lifetime} {Ω : Env} {π : Path} {x : String}
      {root n : Value} (hF : Env.OuterFrozen Γ Ω) (hFF : (Env.hctx Γ Ω).frozen ⊆ F)
      (hout : Ω.curFrame.bindings.length ≤ π.pos)
      (hb : Ω.bindings[π.pos]? = some (.named x, root)) (hr : Read root π.projs n)
      (hn : n.SoftSlotB_m130I F) (hvis : ¬ root.VisibleAlong π.projs)
      (hsp : root.FoldedSpineAlong π.projs) (harl : ¬ root.InArlArbContent π.projs)
      (hfold : ∃ (Q : PathElems) (e : PathElem) (S : PathElems) (T : String) (m : Nat)
        (αs : Option AdtHeader) (τs : List BC.Ty) (υs : List Value) (ηs : List Lifetime)
        (ζ : Option Lifetime) (φ : Bool), π.projs = Q ++ e :: S ∧
          Read root Q (.adt T m false αs τs υs ηs ζ φ)) :
      Env.P3DTransportOpen D
        (¬ root.FoldedSpineAlong π.projs ∨ root.BelowBotD D π.projs ∨
          root.InArlArbContent π.projs)
  /-- **P3-X across an arrival, the crossings through the slot** (round m50, worker B; part (ii) of
      `Env.TrackedUncrossable.endPhase_TODO` in its P3-X form, `Env.TrackedUncrossableX.slotWrite_m50B`):
      a give-back writes `x` at the slot `W` of a named binding outside the current frame, landed
      chain-free and on a folded spine (so deep below `⊥` or in activated content: the off-spine
      slot is proved). A mutable borrow `M` at `S`, not inside the arrived value
      (`¬ W <+: S`), exposed after the write, is wrap-crossable after it by a walk passing strictly
      through `W` (`Value.WrapCrossThru_m50B`). Owed: `M` was wrap-crossable before (its exposure
      and head are pulled back by the caller). The other crossings, the arrived borrows (not
      exposed: `Value.LandedFreeD.arrival_tuD`) and the off-spine slot are proved.
      Round m53A: the sub-case where a `⊥` of `M`'s crossing fold's field type lies on a crossing
      walk of `M` at or above the slot is proved (`Value.WrapCrossAbove_m53A.write_back_m53A`: that
      shorter crossing ends at or above `W`, so it is a crossing before the write) and excluded
      here by `hnab`. Left: the `⊥` burying the slot is reached by no crossing walk of `M` at or
      above `W`, i.e. it comes from another anchor — an activated reserved borrow or loan in `M`'s
      content (`hbur`'s second disjunct, or a `BelowBotD` anchored at one), a fold above `M`'s
      whose type arguments differ from `M`'s fold's by a Dead-Right subtyping (crate TA's
      `⊥(P) ≤ P` in `kill('q)`) — or from `M`'s own fold through the landing walk only
      (`Value.StructAtD`'s type-level loan / reserved-loan layers, which `BC.Ty.StructAtI` does
      not pass; argued vacuous, not mechanized: the crossing walk passes that position and could
      not continue below it). Verdict: **FALSE as a bare value-level proposition** (no typing
      relates the anchor that buries the slot to `M`'s fold); at its only use, **UNKNOWN**.
      Round m95D: the same use (`slotWrite_m50B`) is now also reached by the two reserved
      give-backs that create a mutable borrow at the reserved borrow's path (ReorgEnd-ReservedBorrow-
      Activate, ReorgEnd-CyclicReservedBorrow; the former row `p3xGbReserved_m50B`): their slot is the
      reserved borrow's path, a soft slot landed chain-free (`Env.SoftSlotsLanded`), and `M` above it
      crosses through the new borrow into its content; same verdict, **UNKNOWN**. -/
  | p3xSlotCross_m50B {root out x n : Value} {W S : PathElems} {ℓ : LoanId} {α₀ : Lifetime}
      {α : Option Lifetime} {τ_p_0 τ_p : BC.Ty} {w : Value}
      (hw : Write root W x out) (hrW : Read root W n) (hs : root.FoldedSpineAlong W)
      (hbur : root.BelowBotD D W ∨ root.InArlArbContent W) (hWS : ¬ W <+: S)
      (hr : Read out S (.mutBorrow ℓ α₀ α τ_p_0 τ_p w)) (hx : out.ExposedMB D S)
      (hthru : out.WrapCrossThru_m50B D S W) (hnab : ¬ out.WrapCrossAbove_m53A D S W) :
      Env.P3DTransportOpen D
        (∃ w₀, Read root S (.mutBorrow ℓ α₀ α τ_p_0 τ_p w₀) ∧ root.WrapCrossableAt D S)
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
      form is the depth-1 slice of a per-depth landing carry in `Call.OutcomeCarry` (m130 B-R4). -/
  | callBodyLandedRes_m130I {Δ : TyVarCtx} {Γ_c Γ_b : BC.LftCtx} {Ω_e Ω_b : Env} {n : Nat}
      {b : BC.Block} {r : BC.Result} {L F : Finset Lifetime}
      (hinv : Env.SimInvariant D Δ Γ_c [] Ω_e)
      (he : EvalBlock D Δ Γ_c Ω_e n b (.state r Γ_b Ω_b))
      (hL : L ⊆ Γ_c.frozen) (hF : F ⊆ L) (hc : Env.CallerLandedCarry_m21w3 D L F Ω_e)
      (hfin : Env.SimInvariant D Δ Γ_b [] Ω_b) :
      Env.P3DTransportOpen D (Env.CallerLandedResidual_m130I D Γ_b L F Ω_b)
  /-- **A tracked crossed borrow in the gap of an outer activated WRAP / NORM keeps its typings**
      (round m133A, design KEEP of `reports/bc3-wA-m131.md` Checkpoint 5; it replaces the bridging
      row `actTuEndRun_m122A`, deleted: ACT-HF after the End's runtime cleanup and metadata End,
      argued false at a reachable use, m129). An End-exit activated rewrite in an outer frame (the
      named binding `root` at `i`, the activated node `u` at `Q` with stored type `τ_s`, its content
      `c` rewritten into `c'` at the loan-spine path `P`: a `⊥`-wrap of a node `n`, or a NORM of a
      mutable borrow with its full form — `Env.ActCrossWrite_m133A`, which also fixes the gap `G`
      to the step's `Env.WrapGap_m133A` / `Env.NormGap_m133A`), with the step's re-check `hre`, the
      visibility clause `hvisX`, and the step's crossing clause `hkeep` (every crossed borrow keeps
      its typings in every killed context of `Γ^Ω`, or is in the gap; proved by the producers from
      `Env.wrapCross_retype_or_recE` / `Env.normCross_retype_or_rec`), at a depth `k` whose frames
      below the current one contain the binding, for a family `(L, Φ)` of frozen lifetimes with
      P3-X at the step's source: every mutable borrow of `c` crossed by `P` that is **tracked** at
      `k` (`Env.TrackedAt_m133A`) and **in the gap** keeps, with its new current, its typings in
      every killed context of `Γ.thaw^Ω`. The kill carry of the two steps reads it through
      `Env.ActCrossKeepG_m131A.keptT_thaw` (`Env.ExitWrapStepAct.killCarry_m133A`,
      `Env.ActNormStep.killCarry_m105A`).
      Verdict: **UNKNOWN** (not TRUE-argued; m131's truth argument was refuted in both halves by
      the attack `reports/bc3-wI-m134.md` Checkpoint 3). A tracked crossed borrow below the `⊥`
      image is kept because the re-check `hre` asks the node at the `⊥` image forgettable (m134
      KG-A); one above it, congruently imaged, is kept inside the good-header gate, and outside it
      only if the producer chose the rewritten node by the keep — at a WRAP of a crossed borrow of
      live view the gap `Env.CrossLbWE` is the wrapped borrow's own type in the promise above it,
      which no tie excludes (m134 KW-A, `Tests/M134I*Scratch.lean` in `bcsr-par/int`). Not reached
      by a proved producer in an outer frame (m134 (G): the caller's own fold pass repairs the would-be
      violator before the call). `hre` and `hkeep` are what make the row survive KW-A and KG-A (at
      KG-A `hre` fails for the WRAP of `M`; at KW-A, as crated, `hkeep` fails at the root borrow
      crossed through the fake loan); a KW-A variant where `hkeep` holds everywhere and the
      conclusion fails is not built, and nothing known excludes it. True only for a producer that
      picks its node by the keep. As a Lean statement, given `hkeep`, it is equivalent to "every
      tracked crossed borrow keeps its typings" (the gap only narrows where it is read); the
      families are those of the carry's consumers (frozen lifetimes, P3-X at the source); over a
      junk family that satisfies P3-X and tracks a crossed borrow whose typing is not kept (m131's
      KC′ / KD) it would fail — not checked. It asks more than the carry reads (every `b`, where
      the carry reads `b ∈ {none, some α₀, view}`; at depth 0 also view-tracked borrows, where only
      `α₀`-tracked ones are read): a narrowing candidate. Not FALSE at a known reachable use.
      Round m150D: a step in the KEPT form (every crossed borrow kept, the second disjunct of
      `Env.ExitWrapStepAct`'s outer clause, supplied by the End exit's candidate producer
      `Env.exitLiveWalk_actCand_m150D`) does not read this row: its statement is then a theorem
      (`Env.CrossGapTracked_m131A.of_kept_m147D`). The row is read only by the producers of the
      first disjunct (kept ∨ gap) and by the ActNORM.
      Round m183A (m162C, census m181I item 6): the premise `hP3` (P3-X of `(L, Φ)` at the step's
      source) is **dropped**: it was dead — P3-X is silent on the crossed borrows, which lie in
      activated content and are not exposed (`Value.actCrossed_notExposed_m156C`), and no proof
      read it; the family is constrained by `hL` (frozen lifetimes) only. The phrase "with P3-X at
      the source" above is history. Verdict unchanged: **UNKNOWN**. -/
  | crossGapTracked_m131A {Δ : TyVarCtx} {Γ : LftCtx} {L Φ : Nat → Finset Lifetime} {Ω : Env}
      {i : Nat} {x : String} {root out u c c' : Value} {Q P : PathElems} {τ_s : BC.Ty} {k : Nat}
      {G : PathElems → PathElems → BC.Ty → Value → Value → Prop}
      (hinv : Env.SimInvariantCore D Δ Γ Ω) (hL : ∀ k a, a ∈ L k → a ∈ Γ.frozen)
      (hget : Ω.bindings[i]? = some (.named x, root)) (hi : Ω.curFrame.bindings.length ≤ i)
      (hrK : Read root Q u) (hwc : Write root (Q ++ [.loan]) c' out)
      (hs : u.actStored = some τ_s) (hc : u.childAt .loan = some c) (hP : c.LoanSpineAlong false P)
      (hre : BC.Subtype D Δ.toBC (Env.hctx Γ Ω) (Value.alphaAt (Env.hctx Γ Ω) ∅ root Q) c'.toBC
        τ_s)
      (hvisX : Env.CrossVisible_m100A root Q c P) (hwr : Env.ActCrossWrite_m133A D Δ Γ Ω c P c' G)
      (hkeep : Env.ActCrossKeepG_m131A D Δ (Env.hctx Γ Ω) G c c' P)
      (hk : Call.Env.outOffset (k + 1) Ω ≤ i) :
      Env.P3DTransportOpen D
        (Env.CrossGapTracked_m131A D Δ (Env.hctx Γ.thaw Ω) (Env.TrackedAt_m133A L Φ k) G c c' P)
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
    from the top-level theorem takes it. The fields keep the rows' statements and verdicts. -/
structure Env.P3DParked_m132D (D : BC.DeclCtx) : Prop where
  /-- **The removal of one shared loan node at an edge** (the dead-hidden cleanup removes them one
      at a time, `Value.dropDeadHidden_chain_tuD`; the other removals are
      `Value.P3DBackTuD.of_slRemove_tuD`). Three edges. E1: the content `m` is a conditional
      value, and the landing walk of `big` may take a type-level conditional step (`tyIte`) at
      the removed node, which `m` does not allow. E3 (round 43, F6″): `m` is a live reservation.
      E2: the removed node is the child of an activated reserved loan, whose anchor then moves
      from `m` to the content of `m`. Round m63A: landing half only (the use is at the empty
      tracked family). Verdicts (`reports/m130I-part-C.md`): E1 **FALSE as a bare proposition**
      (the kit statement behind it, refuted by m130's `tcpSlEdge_E1_false` walk; at a reachable
      hidden dead shared loan over a conditional value: UNKNOWN); E3 (a live reservation `m`)
      **proved away in round m132D (plan R3)**: the shift kit's `¬ m.IsLiveRes` premise was never
      used since fix T (`Tests/M130ICE3DeadScratch.lean`) and is dropped, so E3 is no longer an
      edge; E2 the old
      argument "an activated reserved loan holds a fake or mutable loan node" is wrong
      (`mutBorrowKill` at a hidden `ML` writes the bare value): UNKNOWN. Round m132D: the field
      also owes the soft half (`Value.P3DSoftBackTuD`, the former use of the row `softTransport` in
      `Value.P3DSoftBackTuD.of_slRemoveTuD`: a soft subject is pulled back by
      `Value.LandSubjectAt.slFwd_tuD`, only the landing lift is owed at the edge, exactly as for the
      hard subjects; m130 part A, A2). Parked in round m132D
      (former row `Env.P3DTransportOpen.slRemoveEdge`). -/
  slRemoveEdge : ∀ {x x' m : Value} {W : PathElems} {vis : Bool} {ℓ : LoanId}
      {α : Option Lifetime}, Read x W m → Write x W (.shrLoan vis ℓ α m) x' →
      (m.childAt .ifThenElse ≠ none ∨ ∃ Z, W = Z ++ [.loan] ∧
        ∃ (α₁ : Option Lifetime) (τ_p τ_c : BC.Ty) (β : Option Lifetime) (τ_f : BC.Ty)
          (c : Value), Read x Z (.activatedResLoan α₁ τ_p τ_c β τ_f c)) →
      Value.P3DLandBackTuD_m63A D id x' x ∧ Value.P3DSoftBackTuD D id x' x
  /-- **A promise's `⊥` cover across a write creating a holder of a live reservation** (round 57,
      the `writeHolder` family for `Value.StructAtD`, used by `Env.PromiseLandedInv.store_pk` and
      `Value.StructAtD.write_res_m55A`): a write of `x` holding a live reservation over a node `n`
      holding none, not above the end of the walk, can remove an activated anchor the walk crosses
      (F2′). Owed: the walk survives. UNKNOWN, exotic (as `Env.P3DTransportOpen.writeHolder`);
      writes whose value holds no live reservation are proved (`Value.StructAtD.write_tuD`).
      Parked in round m132D (former row `Env.P3DTransportOpen.coversHolder`). -/
  coversHolder : ∀ {v v' x n : Value} {W P : PathElems} {τ u : BC.Ty},
      Value.StructAtD D true v τ P u → Write v W x v' → Read v W n → ¬ W <+: P →
      x.HoldsLiveRes → ¬ n.HoldsLiveRes → Value.StructAtD D true v' τ P u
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
      proposition before it). Verdict: TRUE-argued except the soft slots landed deep below `⊥` of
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
      (∀ k, Env.ChainSubTuD (Env.outFrames^[k] a) (Env.outFrames^[k] b)) →
      Env.TrackedCrossPromise D L Φ b
  /-- **TCP-S across the removal of a shared loan node in a borrow's content, at the edges**
      (round m58A; what is left of the round-m55A row `tcpDropDeadHidden_m55A`, whose non-edge
      part is proved: `Value.SlRemoveTuD.tcpBack_m58A`, `Value.PromiseLanded.slIn_m58A`). `w'` is
      the content `w` with the shared loan `SL(vis, ℓ, α, m)` inserted at `W₁` above `m`; `X` and
      `X'` are corresponding paths. Owed: the promise cover or the deep-⊥ landing of `X'` in `w'`
      is one of `X` in `w`, at the edges E1 (`m` conditional or a live reservation) and E2 (the
      inserted node is the child of an activated reserved loan). Verdicts: E1 **FALSE as a bare
      proposition, kernel-checked** (`tcpSlEdge_E1_false`, `Tests/M130ICSlEdgeScratch.lean`:
      `m = ite(s′, true, ())`, `τ = ite(s, ite(s′,⊥,()), ite(s′,⊥,()))`, `s ≠ s′`), its
      live-reservation half proved away in round m132D (dead conjunct of the shift kit, dropped:
      E1 is now only "`m` is a conditional"); E2 FALSE as a bare
      proposition, UNKNOWN at its use (m130 part C, C4). Parked in round m132D (former row
      `Env.P3DTransportOpen.tcpSlEdge_m58A`). -/
  tcpSlEdge_m58A : ∀ {w w' m : Value} {W₁ X X' : PathElems} {vis : Bool} {ℓ : LoanId}
      {α : Option Lifetime} {τ : BC.Ty},
      Read w W₁ m → Write w W₁ (.shrLoan vis ℓ α m) w' →
      ((X = X' ∧ ∀ e Y, X' ≠ W₁ ++ e :: Y) ∨ ∃ Y, X = W₁ ++ Y ∧ X' = W₁ ++ .loan :: Y) →
      (∃ y, Read w' X' y) →
      (m.childAt .ifThenElse ≠ none ∨ ∃ Z, W₁ = Z ++ [.loan] ∧
        ∃ (α₁ : Option Lifetime) (τ_p τ_c : BC.Ty) (β : Option Lifetime) (τ_f : BC.Ty)
          (c : Value), Read w Z (.activatedResLoan α₁ τ_p τ_c β τ_f c)) →
      (Value.PromiseCovers D w' τ X' ∨ w'.BelowBotD D X') →
      Value.PromiseCovers D w τ X ∨ w.BelowBotD D X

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
    `write_back_loanChild` and `Value.TypeAnchor.write_res_tuD` are deleted. -/
theorem Env.P3DTransportOpen.residue_TODO {p : Prop} (h : Env.P3DTransportOpen D p) : p := by
  -- TODO(selfref): the constructors of `Env.P3DTransportOpen`, verdicts in the docstrings.
  sorry

end BorrowCheck.LLBCA

end
