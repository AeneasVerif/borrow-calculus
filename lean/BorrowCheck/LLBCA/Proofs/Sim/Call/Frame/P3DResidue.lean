module

public import BorrowCheck.LLBCA.Proofs.Sim.Call.Frame.TrackedUncrossableD
public import BorrowCheck.LLBCA.Proofs.Sim.Environment.SpineFixed
public import BorrowCheck.LLBCA.Proofs.Sim.Call.Frame.GiveBackDef
public import BorrowCheck.LLBCA.Proofs.Sim.Call.Frame.CallerLandedCarry
public import BorrowCheck.LLBCA.Proofs.Sim.Call.Frame.P3Exposed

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

/-- Proof-only (round 51): **the crossing half of `Value.P3DBackTuD`** (its first conjunct): a
    crossable borrow of `v'` is the image of a crossable borrow of `v`. -/
def Value.P3DCrossBackTuD (D : BC.DeclCtx) (f : Lifetime → Lifetime) (v v' : Value) : Prop :=
  ∀ (S : PathElems) (ℓ : LoanId) (α₀ : Lifetime) (α : Option Lifetime) (τ_p_0 τ_p : BC.Ty)
    (w : Value), Read v' S (.mutBorrow ℓ α₀ α τ_p_0 τ_p w) → v'.CrossableD D S →
  ∃ (S₀ : PathElems) (ℓ' : LoanId) (α₀' : Lifetime) (α' : Option Lifetime) (τ₁ τ₂ : BC.Ty)
    (w₀ : Value), Read v S₀ (.mutBorrow ℓ' α₀' α' τ₁ τ₂ w₀) ∧ α₀ = f α₀' ∧
    (α = α'.map f ∨ α = none) ∧ v.CrossableD D S₀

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
  /-- **The removal of one shared loan node at an edge** (the dead-hidden cleanup removes them one
      at a time, `Value.dropDeadHidden_chain_tuD`; the other removals are
      `Value.P3DBackTuD.of_slRemove_tuD`). Three edges. E1: the content `m` is a conditional
      value, and the landing walk of `big` may take a type-level conditional step (`tyIte`) at
      the removed node, which `m` does not allow; TRUE-leaning (a conditional value is typed by a
      conditional type on its own symbol, whose `ite` step replaces `tyIte`), not proved. E3
      (round 43, F6″): `m` is a live reservation, and the landing walk of `big` may take a
      reserved-loan type's future (`tyResLoan`) at the removed node, which `m` does not allow;
      TRUE-argued (a hidden shared loan never holds a live reservation). E2: the removed node is
      the child of an activated reserved loan, whose anchor then moves from `m` to the content
      of `m`; TRUE-argued, unreachable (an activated reserved loan holds a fake or mutable loan
      node, never a hidden shared loan).
      Round m63A: **the crossing half is removed**. Before, the row owed the whole
      `Value.P3DBackTuD D id x' x` (deep crossability and landing); its only use is the
      dead-hidden cleanup `Env.P3D.dropDeadHidden`, whose only callers are at the empty tracked
      family (`Env.P3D.endPhase_dl`, from B8 at `L := fun _ => ∅`; `Env.P3D.endPhase`, no
      caller), where the TU-D half is vacuous. `Env.P3D.dropDeadHidden` now takes
      `hL : ∀ k, L k = ∅` and pulls back only the landing half
      (`Value.P3DLandBackTuD_m63A`), so the row owes the landing half only, at the same three
      edges (verdicts unchanged: E1 TRUE-leaning, E2 TRUE-argued unreachable, E3 TRUE-argued). -/
  | slRemoveEdge {x x' m : Value} {W : PathElems} {vis : Bool} {ℓ : LoanId}
      {α : Option Lifetime} (hr : Read x W m) (hw : Write x W (.shrLoan vis ℓ α m) x')
      (hedge : m.childAt .ifThenElse ≠ none ∨ m.IsLiveRes ∨ ∃ Z, W = Z ++ [.loan] ∧
        ∃ (α₁ : Option Lifetime) (τ_p τ_c : BC.Ty) (β : Option Lifetime) (τ_f : BC.Ty)
          (c : Value), Read x Z (.activatedResLoan α₁ τ_p τ_c β τ_f c)) :
      Env.P3DTransportOpen D (Value.P3DLandBackTuD_m63A D id x' x)
  /-- **A LOWER of an unanchored fold's header, crossing half** (the End exit's live cascade,
      `Env.LowerStepAtDepthF`; round 41): the lifetime arguments of the fold's header change
      (each kept or, dead, replaced by `∅`), nothing else. Round 51: the landing half is proved
      (F6(b)'s two-target `tyIte`, the ⊥-skeleton kit `SkelKit.lean`,
      `Value.landingBack_skel_tuD`); this constructor owes the crossing half only (TU-D, to be
      restated under K11′'s `TrackedCrossPromise`). TRUE-argued (`reports/bc3-inv-actlower.md`
      §2.1: the crossing walk reads no lifetime), with the landing-dependent `¬ BelowBotD` of the
      anchor now transported by the same kit. Round m58A: **that argument predates fix N and is
      refuted**: the crossing walk passes an `∅` type-level loan layer (`tyMutLoanE`,
      `tyShrLoanE`) but not `mutLoan (some α)` / `shrLoan (some α)` (landing-only), and a
      declared field type may hold a loan layer over a lifetime parameter (self-referential
      declarations; `BC.Ty.noEmptyLifetime` only asks it non-empty), which the LOWER turns into
      `∅`: a borrow below that layer becomes crossable. Verdict: **FALSE as stated** (argued,
      no kernel-checked crate). Its only producer, `Env.exitCascadeStep_p3D`, is general in the
      tracked family; no consumer is known to read P3D's TU-D half at a non-empty family
      (`Env.P3DK` replaced it by `Env.TrackedCrossPromise`), see `reports/bc3-wA-m58.md`.
      Round m63A census (`reports/bc3-wA-m63.md`): there is exactly one such consumer,
      `Env.WalkOpen.exitWrapArm` (its route reads `hP3.1` at the kill-carry family
      `L ⊆ Γ.frozen`), reached through `Env.exitStep_outerKillCarry` ←
      `Env.ExitWrapStep.killCarryD` ← `Env.exitLiveStepCarryD_all`, which gets P3D at the WRAP's
      source through the cascade, i.e. through this row. That chain ends in
      `Call.Env.endPinsExitCarryD_all`, which has no user: a kernel-level reachability scan
      from `BorrowCheck.Sim.program_does_not_go_wrong` reaches neither this row, `exitActLower`,
      `Env.exitCascadeStep_p3D`, `Env.exitStep_outerKillCarry` nor `exitWrapArm`. So the
      restatement at `L = ∅` is not possible without dropping that route (the consumer rests on
      this FALSE row), and the top-level theorem does not depend on it. Unchanged. -/
  | exitLower {root out : Value} {W : PathElems} {T : String} {n : Nat}
      {αs αs' : List (Option Lifetime)} {θ : BC.Ty} {τs : List BC.Ty} {vs : List Value}
      {ηs : List Lifetime} {φ : Bool}
      (hr : Read root W (.adt T n false (some (αs, θ)) τs vs ηs none φ))
      (hw : Write root W (.adt T n false (some (αs', θ)) τs vs ηs none φ) out)
      (hlen : αs.length = αs'.length)
      (hα : ∀ j (hj : j < αs.length), αs'[j]'(hlen ▸ hj) = αs[j] ∨ αs'[j]'(hlen ▸ hj) = none) :
      Env.P3DTransportOpen D (Value.P3DCrossBackTuD D id root out)
  /-- **A re-choice of an activated reserved loan's future type, crossing half** (ActLOWER,
      `Env.ActLowerStep`; round 41): the anchor's type `τ_f` becomes `τ'_f`, with
      `resLoan(…, τ_f) ≤ resLoan(…, τ'_f)` (`hsub`) and equal up to lifetimes (`he`, fix [K] of
      `reports/bc3-inv-actlower.md`: without it FALSE as stated, the re-choice moving a `⊥`).
      Round 51: the landing half is proved (`Value.landingBack_skel_tuD`); this constructor owes
      the crossing half only (TU-D). TRUE-argued with `he`; no producer of the step exists yet.
      Round m58A: `he` (equal up to lifetimes) does not exclude `shrLoan (some α)` becoming
      `shrLoan none` in `τ'_f`, which the crossing walk passes (fix N), so **FALSE as stated**
      by the same mechanism as `exitLower` (argued). The use site (`Env.exitCascadeStep_p3D`)
      does supply `he` (`herase`). Round m63A: as `exitLower`, its only consumer chain
      (`Env.WalkOpen.exitWrapArm` through `Env.exitLiveStepCarryD_all`) reads the TU-D half at a
      non-empty family and is not reached from the top-level theorem (kernel scan,
      `reports/bc3-wA-m63.md`). Unchanged. -/
  | exitActLower {root out : Value} {W : PathElems} {a β : Option Lifetime}
      {τ_p τ_c τ_f τ'_f : BC.Ty} {c : Value} {Δ : BC.TyVarCtx} {Γ : BC.LftCtx}
      {A : BC.LftSet}
      (hr : Read root W (.activatedResLoan a τ_p τ_c β τ_f c))
      (hw : Write root W (.activatedResLoan a τ_p τ_c β τ'_f c) out)
      (hsub : BC.Subtype D Δ Γ A (.resLoan a τ_p τ_c β τ_f) (.resLoan a τ_p τ_c β τ'_f))
      (he : τ'_f.eraseLifetimes = τ_f.eraseLifetimes) :
      Env.P3DTransportOpen D (Value.P3DCrossBackTuD D id root out)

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
  /-- **A typing anchor across a write creating a holder of a live reservation** (round 50, F2′
      of `reports/bc3-design-k11.md` §K′0.4: an activated reserved loan anchors its content only
      when the loan node it holds holds no live reservation, `Value.HoldsLiveRes`, which is not
      node-local). A write of `x` holding one over a node `n` holding none, strictly inside such a
      loan node, removes that anchor. Owed: the anchor (or its typed node) survives. UNKNOWN,
      exotic (the `writeHolder` family: a live reservation delivered into activated content below
      a shared/fake-loan/conditional chain); writes whose value holds no live reservation are
      proved (`Value.TypeAnchor.write_tuD`). -/
  | anchorHolder {root root' x n v : Value} {W Q : PathElems} {τ : BC.Ty}
      (h : root.TypeAnchor D Q v τ) (hw : Write root W x root') (hr : Read root W n)
      (hW : ¬ W <+: Q) (hx : x.HoldsLiveRes) (hn : ¬ n.HoldsLiveRes) :
      Env.P3DTransportOpen D (∃ v', root'.TypeAnchor D Q v' τ ∧
        (v' = v ∨ ∃ Z, W = Q ++ Z ∧ Z ≠ [] ∧ Write v Z x v'))
  /-- **A promise's `⊥` cover across a write creating a holder of a live reservation** (round 57,
      the `writeHolder` family for `Value.StructAtD`, used by `Env.PromiseLandedInv.store_pk`): a
      write of `x` holding a live reservation over a node `n` holding none, not above the end of
      the walk, can remove an activated anchor the walk crosses (F2′). Owed: the walk survives.
      UNKNOWN, exotic (as `writeHolder`); writes whose value holds no live reservation are proved
      (`Value.StructAtD.write_tuD`). -/
  | coversHolder {v v' x n : Value} {W P : PathElems} {τ u : BC.Ty}
      (h : Value.StructAtD D true v τ P u) (hw : Write v W x v') (hr : Read v W n)
      (hW : ¬ W <+: P) (hx : x.HoldsLiveRes) (hn : ¬ n.HoldsLiveRes) :
      Env.P3DTransportOpen D (Value.StructAtD D true v' τ P u)
  /-- **A promise's `⊥` cover through a newly reserved place** (round m11, w1; the reserved
      borrow step `Rv-ReservedBorrow` at a current-frame place, `rvResBorrow_sim`'s
      `promise_landed`): the content `w₀` of a borrow on the mutable place path has a landing walk
      at its promise type `τ` reaching a ⊥ at `R ++ Y`, strictly through the place `R` the step
      wraps in a live reservation `RL(true)` (giving `w`). The new node stops such a walk: the
      value-level loan step `vLoan` never passes a live reservation and `resLoanCur` needs a
      reserved-loan type at `R`. Owed: the subject at `R ++ loan :: (Y ++ Z)` of the new content
      is still covered by the promise. Not ruled out by BC: `PlaceProj-Deref-MutableBorrow` puts no
      liveness condition on the borrow it dereferences, so the borrow above the place may be a
      promise subject (hidden initial lifetime or view) whose promise type has a ⊥ inside the
      place. UNKNOWN (no counterexample known; the type-level steps `tyMutLoan`, `tyShrLoan`,
      `botBelow`, `tyIte` and `resLoanCur` at a reserved-loan type still pass the new node). -/
  | coverThruRes {w₀ w m : Value} {R Y Z : PathElems} {τ B : BC.Ty} {ℓ : LoanId}
      {α₀ β₀ : Lifetime} {α β : Option Lifetime} {τ_p τ_f : BC.Ty} {vis : Bool}
      {τs : List BC.Ty} (h : Value.StructAtD D true w₀ τ (R ++ Y) (.bot B)) (hr : Read w₀ R m)
      (hw : Write w₀ R (.resLoan true ℓ α₀ α τ_p m vis β₀ β τ_f τs) w) :
      Env.P3DTransportOpen D (Value.PromiseCovers D w τ (R ++ .loan :: (Y ++ Z)))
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
      (`reports/bc3-w1-r21.md` part 4). Verdict: **UNKNOWN** (`reports/bc3-atk-p3x.md` Target 3
      (2): leaning not refuted at reachable states; FALSE as a bare proposition). -/
  | p3CollapseTracked_m55A {Δ : TyVarCtx} {Γ : BC.LftCtx} {L Φ : Nat → Finset Lifetime}
      {Ω : Env} {σ : Lifetime → Lifetime} {α β : Lifetime} {k : Nat} {π : Path} {x : String}
      {root : Value} {ℓ : LoanId} {α₀ : Lifetime} {α' : Option Lifetime} {τ_p_0 τ_p : BC.Ty}
      {w : Value}
      (hinv : Env.SimInvariant D Δ Γ [] Ω) (hmap : σ α = β) (hnot : α ∉ Γ.frozen)
      (hfix : ∀ a ≠ α, σ a = a) (hL : ∀ k, L k ⊆ Γ.frozen)
      (ho : (Env.outFrames^[k] Ω).OutsideCurFrame π)
      (hb : (Env.outFrames^[k] Ω).bindings[π.pos]? = some (.named x, root))
      (hr : Read root π.projs (.mutBorrow ℓ α₀ α' τ_p_0 τ_p w)) (hα : α₀ = α ∨ α' = some α)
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
      borrow viewing a caller-live non-frozen lifetime. -/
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
  /-- **The soft arm of a P3D landing transport** (round 50, K11″ D5 / F-QF1: `loans_landed`,
      `outer_loans_landed` and `held_loans_landed` read the soft subjects `Value.SoftLoanAt` too).
      Used only by the TU-D kit's transports that do not yet carry a soft twin
      (`Env.P3D.update_tuD`'s default `hLLs`, `Env.OuterLoansLandedIn.update`'s default `hLLs`,
      `Env.P3D.endPhase_map`'s soft arm); the transports with a soft twin (dead-end and same-shape
      writes, `Value.LandSubjectAt.write_back_deadEnd_tuD`, `…write_back_same_tuD`) do not use it.
      FALSE as a bare value-level proposition (a soft subject need not be landed); TRUE-argued at
      each use: a soft subject is a node-kind fact (a non-live reservation or a cyclic reserved
      loan at the path) transported like the hard subjects of the same step. Owed by K-KIT
      (`reports/bc3-design-k11.md` §K″5 WP 3: the soft arm in every landing transport). -/
  | softTransport {v : Value} {E : Env} {P : PathElems} {a : Lifetime} (hs : v.SoftLoanAt P a) :
      Env.P3DTransportOpen D (v.LandedAt D E P a)
  /-- **G-SLOT at a live reservation, at an outer slot** (round 44, claim C-5 of
      `reports/bc3-atk-held.md`; restated round 49 per `reports/bc3-atk-c5.md` §4 (R1)): a value
      given back at the slot of a named binding outside the current frame, deep below `⊥`, whose
      first node without a conditional child along the path `X` of an arrived loan is a live
      reservation. FALSE as a bare value-level proposition (inv-c5 K-W1/K-W2); TRUE-argued
      (unreachable) at its only use, `Env.OuterLoansLandedIn.slotWrite`: a callee give-back's outer
      slot is BC-invisible at the caller's hiding of its lifetime, so its landing witness reaches
      `⊥` at a strict prefix or through type-only steps at the slot, which survive any arrival
      (crate C5-1 refuted, `AtkC5Scratch.lean`). Mechanizing it needs an outer-frame
      BC-invisibility fact, an invariant conjunct (owner decision, R2). -/
  | outerSlotRobust {Ω : Env} {p : Nat} {x : String} {root root' n : Value} {W X : PathElems}
      (hout : Ω.curFrame.bindings.length ≤ p) (hb : Ω.bindings[p]? = some (.named x, root))
      (h : root.BelowBotD D W) (hw : Write root W n root') (hX : ∃ y, Read n X y)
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
      reserved borrows (below their cycle partner at the End's entry, `Env.ClosedCycles`). -/
  | softSlotFold {Γ : LftCtx} {F : Finset Lifetime} {Ω : Env} {π : Path} {x : String}
      {root n : Value} (hF : Env.OuterFrozen Γ Ω) (hFF : (Env.hctx Γ Ω).frozen ⊆ F)
      (hout : Ω.curFrame.bindings.length ≤ π.pos)
      (hb : Ω.bindings[π.pos]? = some (.named x, root)) (hr : Read root π.projs n)
      (hn : n.SoftSlotD F) (hvis : ¬ root.VisibleAlong π.projs)
      (hsp : root.FoldedSpineAlong π.projs) (harl : ¬ root.InArlArbContent π.projs)
      (hfold : ∃ (Q : PathElems) (e : PathElem) (S : PathElems) (T : String) (m : Nat)
        (αs : Option AdtHeader) (τs : List BC.Ty) (υs : List Value) (ηs : List Lifetime)
        (ζ : Option Lifetime) (φ : Bool), π.projs = Q ++ e :: S ∧
          Read root Q (.adt T m false αs τs υs ηs ζ φ)) :
      Env.P3DTransportOpen D
        (¬ root.FoldedSpineAlong π.projs ∨ root.BelowBotD D π.projs ∨
          root.InArlArbContent π.projs)
  /-- **A broken cyclic reserved loan of a frozen initial lifetime outside the family**
      (round 48, `reports/bc3-inv-gbcyc.md` §2 row 2b, claim GB-4): ReorgEnd-CyclicReservedBorrow
      writes `ML(β₀)` at the cyclic reserved loan's slot; when `β₀` is in the frozen set `F` but
      not in the family `Φ k` (`hβΦ`), the slot (possibly visible) must be landed chain-free.
      Vacuous for the families containing `F` (the dying family `G.live`); at B8's family
      `Γ.frozen`, `β₀` is a hidden frozen lifetime (`frz(Γ, Ω)`). FALSE as a bare proposition
      (any root); UNKNOWN at the reachable configurations. -/
  | crlFrozenSlot {F : Finset Lifetime} {k : Nat} {Φ : Nat → Finset Lifetime} {root : Value}
      {P : PathElems} {vis : Bool} {ℓ : LoanId} {Α_c : BC.LftSet} {β₀ β : Lifetime}
      {τ_f : BC.Ty} {τs : List BC.Ty} {c : Value}
      (hr : Read root P (.cyclicResLoan vis ℓ Α_c β₀ β τ_f τs c)) (hβ : β₀ ∈ F)
      (hβΦ : β₀ ∉ Φ k) :
      Env.P3DTransportOpen D
        (¬ root.FoldedSpineAlong P ∨ root.BelowBotD D P ∨ root.InArlArbContent P)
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
      relates the anchor that buries the slot to `M`'s fold); at its only use, **UNKNOWN**. -/
  | p3xSlotCross_m50B {root out x n : Value} {W S : PathElems} {ℓ : LoanId} {α₀ : Lifetime}
      {α : Option Lifetime} {τ_p_0 τ_p : BC.Ty} {w : Value}
      (hw : Write root W x out) (hrW : Read root W n) (hs : root.FoldedSpineAlong W)
      (hbur : root.BelowBotD D W ∨ root.InArlArbContent W) (hWS : ¬ W <+: S)
      (hr : Read out S (.mutBorrow ℓ α₀ α τ_p_0 τ_p w)) (hx : out.ExposedMB D S)
      (hthru : out.WrapCrossThru_m50B D S W) (hnab : ¬ out.WrapCrossAbove_m53A D S W) :
      Env.P3DTransportOpen D
        (∃ w₀, Read root S (.mutBorrow ℓ α₀ α τ_p_0 τ_p w₀) ∧ root.WrapCrossableAt D S)
  /-- **P3-X across the reserved give-backs writing outside the current frame** (round m50, worker
      B; part (ii) of `Env.TrackedUncrossable.endPhase_TODO`). Used only for the constructors
      `resBorrowActivate` and `cyclicResBorrow` of `DirectReorgEnd.GiveBack`
      (`Env.TrackedUncrossableX.giveBack_m50B`; the six others are proved, modulo
      `p3xSlotCross_m50B`): `hnew` records their common shape, the step's last write creating a
      mutable borrow `MB(ℓ, β₀, β_b, …, v_p)` (possibly as the content of an activated reserved
      borrow) at the borrow's path. Round m53A: `resBorrowCyclic` is proved
      (`Env.TrackedUncrossableX.selfWrite_m53A`: the written node is an activated reserved loan,
      a cyclic reserved loan or a fake loan over one; its borrows are in activated content or
      below a cyclic reserved loan, which no folded spine passes, and a crossing through the slot
      ends at most two `loan` steps below it, which `PathElems.toBCI` erases). Verdict:
      **UNKNOWN**: the new mutable borrow at the borrow's path (outside activated content when
      `res_b = false`) is exposed and tracked when `β₀` or `β_b` is, and wrap-crossable through
      its new content; no fact at the source covers it. -/
  | p3xGbReserved_m50B {Δ : TyVarCtx} {G : BC.LftCtx} {L Φ : Nat → Finset Lifetime} {a b : Env}
      (hg : DirectReorgEnd.GiveBack D Δ G a b) (hout : b.outFrames ≠ a.outFrames)
      (hP : Env.TrackedUncrossableX D L Φ a)
      (hnew : ∃ (Ω₁ : Env) (π_b : Path) (ℓ : LoanId) (β₀ : Lifetime) (β_b : Option Lifetime)
        (τ_b_0 τ_b : BC.Ty) (v_p : Value),
        EnvWrite Ω₁ π_b (.mutBorrow ℓ β₀ β_b τ_b_0 τ_b v_p) b ∨
          ∃ (α : Option Lifetime) (τ_a : BC.Ty) (β : Option Lifetime) (τ_f : BC.Ty),
            EnvWrite Ω₁ π_b (.activatedResBorrow α τ_a β τ_f (.mutBorrow ℓ β₀ β_b τ_b_0 τ_b v_p))
              b) :
      Env.P3DTransportOpen D (Env.TrackedUncrossableX D L Φ b)
  /-- **The caller's landing across a call body** (round m21, w3; the carry of
      `Call.simInvariant_restore_held`, `reports/bc3-w1-m18.md` §3): the depth-1 landing and
      promise facts of the caller's outer frames (`Env.CallerLandedCarry_m21w3`, for the caller's
      live set `L`, frozen in the body's context, and its frozen set `F`) are kept by the body's
      evaluation. Proved at the entry (`Env.CallerLandedCarry.entry_m21w3`) and read back at the
      return (`Env.CallerLandedCarry.return_m21w3`); this constructor owes the body. Mechanizing
      it means threading the slice through every body step, as `Env.KillCarry`'s components are
      (a sixth component, or the P3D slot of `Call.OutcomeCarry`); the TU-D/P3D kits give part of
      the per-step transports, `Env.TrackedCrossPromise` has none at a threaded family yet.
      Verdict: **TRUE-argued** for the subjects whose lifetime is not frozen in the body's final
      context (the body's own `loans_landed`/`promise_landed` cover every frame below its
      current one); **UNKNOWN, TRUE-leaning** for the others (a lifetime of `L \ F`, frozen in
      the body: no End of the body gives back its loans, and a body step reaches the caller's
      outer frames only through a write below the current frame, as the assignments (former row
      `p3EvalStmt`, proved round m58A), or a
      whole-environment step, End's metadata and the folds' hiding chains). -/
  | callBodyLanded {Δ : TyVarCtx} {Γ_c Γ_b : BC.LftCtx} {Ω_e Ω_b : Env} {n : Nat}
      {b : BC.Block} {r : BC.Result} {L F : Finset Lifetime}
      (hinv : Env.SimInvariant D Δ Γ_c [] Ω_e)
      (he : EvalBlock D Δ Γ_c Ω_e n b (.state r Γ_b Ω_b))
      (hL : L ⊆ Γ_c.frozen) (hF : F ⊆ L) (hc : Env.CallerLandedCarry_m21w3 D L F Ω_e) :
      Env.P3DTransportOpen D (Env.CallerLandedCarry_m21w3 D L F Ω_b)
  /-- **G-SLOT at a live reservation, in the content of a borrow** (round m55A; the promise twin of
      `outerSlotRobust`, used by `Value.PromiseLanded.slot_m55A`): a give-back writes `x` at the
      slot `Y` of the content `w₀` of an exposed outer borrow (a dying hard loan), whose promise
      walk reaches `⊥` exactly at the slot, or which is deep below `⊥` of an anchor inside `w₀`
      there (`hcov`); along the path `Z` of an arrived subject, the first node without a
      conditional child is a live reservation (`hlive`), so the walk cannot be re-routed into
      `x` (`Value.StructAtD.reroute_tuD`). Owed: the arrival is covered in `w`. FALSE as a bare
      value-level proposition (as `outerSlotRobust`); TRUE-argued (unreachable) at its use, by
      the argument of `outerSlotRobust` (`reports/bc3-atk-c5.md`): the slot of a dying loan of an
      outer frame is BC-invisible at the hiding, so its cover reaches `⊥` at a strict prefix or
      through type-only steps, which survive any arrival. -/
  | tcpSlotLive_m55A {w₀ w x : Value} {Y Z : PathElems} {τ : BC.Ty}
      (hwv : Write w₀ Y x w) (hX : ∃ y, Read x Z y)
      (hcov : (∃ B, Value.StructAtD D true w₀ τ Y (.bot B)) ∨ w₀.BelowBotD D Y)
      (hlive : ∃ Z' z, Z' <+: Z ∧ Read x Z' z ∧ z.HoldsLiveRes ∧
        ∀ Z'' z', Z'' <+: Z' → Z'' ≠ Z' → Read x Z'' z' → z'.childAt .ifThenElse ≠ none) :
      Env.P3DTransportOpen D (Value.PromiseCovers D w τ (Y ++ Z) ∨ w.BelowBotD D (Y ++ Z))
  /-- **TCP-S across the give-backs at a soft slot or with a reserved node** (round m55A; the
      promise half of the give-back rows of `reports/bc3-design-k11.md` §3.1 row G and K″5
      package 5 "K-END"). Used only for the constructors `cyclicMutBorrow`, `resBorrowCyclic`,
      `resBorrowActivate`, `cyclicResBorrow`, `cyclicResBorrowMutReturn` of
      `DirectReorgEnd.GiveBack` (`Env.TrackedCrossPromise.giveBack_m55A`; the three hard-slot
      give-backs `mutBorrowKill`, `pinnedMutBorrowKill`, `virtualMutLoan` are proved by
      `Env.TrackedCrossPromise.slotWrite_m55A`: their slot is a dying hard loan, itself a promise
      subject, whose promise landing the arrivals inherit). Owed: `Env.TrackedCrossPromise` after
      the step, from it before it and the dying outer loans' landing. Verdict per constructor:
      the soft slots (cyclic loans, cyclic reserved loans, reservations, reserved borrows of a
      dying initial lifetime) are not promise subjects, so an arrival below such a slot in the
      content of an exposed tracked borrow inherits only the slot's root landing
      (`Env.SoftSlotsLanded`): **TRUE-argued** when that landing is off-spine, in activated
      content, or deep below `⊥` of an anchor inside the content (G-SLOT in the content),
      **UNKNOWN** when it is deep below `⊥` of an anchor above the borrow (design K-END:
      `Env.CyclicSoftLanded`, not mechanized); the soft subjects written by `resBorrowCyclic`
      (a cyclic reserved loan, a soft node) and the activations (`resBorrowActivate`: the content
      moves to the activated side, design §3.1 row "activation") are TRUE-argued by the design's
      ARB/ARL producers, not mechanized; `cyclicResBorrow` writes a new mutable borrow at the
      borrow's path, which may be an exposed tracked borrow whose content's subjects have no
      promise fact at the source: **UNKNOWN** (the TCP-S twin of `p3xGbReserved_m50B`).
      Round m63A, re-check against the Lean statement: as stated before (premises `hg`, `hP`,
      `hdl`, `hΦG` only) the row was **FALSE as a bare proposition** (argued): its TRUE argument
      reads the slot's chain-free root landing (`Env.SoftSlotsLanded`), but a cyclic mutable
      loan, a cyclic reserved borrow or a reserved borrow is no landing subject, so `hdl` says
      nothing about it; take an outer exposed tracked borrow whose content is a cyclic mutable
      loan on its folded spine (no `⊥`, no anchor) and a give-back writing a mutable loan of an
      untracked lifetime there: the source TCP-S is vacuous, the target needs a promise landing
      the content does not have. The hiding-chain disjunct of `Value.PromiseLanded` also needs the
      chain inclusion `hC` and the unhidden dying lifetimes `hG` (as the proved hard-slot cases).
      Restated with the three premises its use (`Env.TrackedCrossPromise.giveBack_m55A`) supplies:
      `hsl` (the unfolded `Env.SoftSlotsLanded D F a`, not importable here), `hG`, `hC`. Verdicts
      per constructor unchanged (TRUE-argued except the anchor-above-the-borrow soft slots and
      `cyclicResBorrow`, UNKNOWN); not mechanized. -/
  | tcpGiveBackSoft_m55A {Δ : TyVarCtx} {G : BC.LftCtx} {L Φ : Nat → Finset Lifetime} {a b : Env}
      {F : Finset Lifetime}
      (hg : DirectReorgEnd.GiveBack D Δ G a b) (hP : Env.TrackedCrossPromise D L Φ a)
      (hdl : Env.OuterLoansLandedD D (fun _ => G.live) a) (hΦG : ∀ k, Φ k ⊆ G.live)
      (hsl : ∀ (i : Nat) (x : String) (root : Value) (P : PathElems) (n : Value),
        a.curFrame.bindings.length ≤ i → a.bindings[i]? = some (.named x, root) → Read root P n →
        n.SoftSlotD F → ¬ root.FoldedSpineAlong P ∨ root.BelowBotD D P ∨ root.InArlArbContent P)
      (hG : ∀ α₀, α₀ ∉ G.live → α₀ ∉ a.hidden)
      (hC : ∀ k, Env.ChainSubTuD (Env.outFrames^[k] a) (Env.outFrames^[k] b)) :
      Env.P3DTransportOpen D (Env.TrackedCrossPromise D L Φ b)
  /-- **TCP-S across the removal of a shared loan node in a borrow's content, at the edges**
      (round m58A; what is left of the round-m55A row `tcpDropDeadHidden_m55A`, whose
      non-edge part is proved: `Value.SlRemoveTuD.tcpBack_m58A`, `Value.PromiseLanded.slIn_m58A`,
      `TrackedCrossPromiseKit.lean`). `w'` is the content `w` of an exposed borrow with the shared
      loan `SL(vis, ℓ, α, m)` inserted at `W₁` above `m` (the dead-hidden cleanup removes it); `X`
      and `X'` are corresponding paths (`PathElems.ShiftTuD W₁ X X'`, unfolded: `SlShiftKit.lean`
      is not importable here), `X'` read in `w'`. Owed: the promise cover or the deep-⊥ landing
      of `X'` in `w'` is one of `X` in `w`, at the two edges of the shift kit
      (`Value.StructAtD.slBack_tuD`, `Value.BelowBotD.slBack_tuD`): E1, `m` is a conditional or a
      live reservation (the landing walk may take a type-level conditional or reserved-loan step at
      the inserted node, which `m` does not allow); E2, the inserted node is the child of an
      activated reserved loan, whose anchor (F2) then types `m` instead of `m`'s content (only
      for the deep-⊥ landing). The exposure edge of the borrow itself is the existing
      `Env.SimKitOpen.p3xSlEdge`. Verdict: E1 **TRUE-leaning, UNKNOWN** (as `slRemoveEdge` E1 and
      `p3xSlEdge`: the type-level conditional step reaches `⊥` in both branches, one of which
      `m`'s own conditional step follows; not mechanized); E2 **FALSE as a bare value-level
      proposition** (an activated reserved loan whose content is `SL(m)` over a non-loan `m`, with
      `τ_f` reaching `⊥` below `m`: the anchor of `w'` at `m` has no counterpart in `w`),
      **TRUE-argued, unreachable** (an activated reserved loan holds a fake or mutable loan node,
      never a hidden shared loan; as `slRemoveEdge` E2). -/
  | tcpSlEdge_m58A {w w' m : Value} {W₁ X X' : PathElems} {vis : Bool} {ℓ : LoanId}
      {α : Option Lifetime} {τ : BC.Ty}
      (hr : Read w W₁ m) (hw : Write w W₁ (.shrLoan vis ℓ α m) w')
      (hX : (X = X' ∧ ∀ e Y, X' ≠ W₁ ++ e :: Y) ∨ ∃ Y, X = W₁ ++ Y ∧ X' = W₁ ++ .loan :: Y)
      (hrX : ∃ y, Read w' X' y)
      (hedge : ¬ (m.childAt .ifThenElse = none ∧ ¬ m.IsLiveRes) ∨ ∃ Z, W₁ = Z ++ [.loan] ∧
        ∃ (α₁ : Option Lifetime) (τ_p τ_c : BC.Ty) (β : Option Lifetime) (τ_f : BC.Ty)
          (c : Value), Read w Z (.activatedResLoan α₁ τ_p τ_c β τ_f c))
      (h : Value.PromiseCovers D w' τ X' ∨ w'.BelowBotD D X') :
      Env.P3DTransportOpen D (Value.PromiseCovers D w τ X ∨ w.BelowBotD D X)

/-- TODO(selfref): **the open value-level obligations of the P3D transports**
    (`Env.P3DTransportOpen`), the round-35 temporary open proof of the migration (+1; design R27.36
    §4: the structural-walk kit across the whole-value maps). Verdicts per constructor are in its
    docstrings: `slRemoveEdge` (round m63A: landing half only, its crossing half removed with
    `Env.P3D.dropDeadHidden` restated at `L = ∅`) (E1) TRUE-leaning,
    (E2) TRUE-argued, unreachable, (E3) TRUE-argued (round m3: `hiddenWrapArlChild` and the FALSE
    `expandFn` deleted, unused);
    `endLifetimes` FALSE as stated (round m58A, fix N's `∅` loan layers), deleted with its only
    use restated at the empty tracked family (`Env.P3D.endLifetimes`); round 41's End-exit steps:
    `exitLower`, `exitActLower` FALSE as stated (round m58A, argued), used only by the End-exit
    P3D threading (`ExitP3D.lean`), which the top-level theorem does not reach (round m63A
    kernel scan); round 44's
    `giveBackSlotLive` restated round 49 as `outerSlotRobust`, TRUE-argued (unreachable,
    `reports/bc3-atk-c5.md`; widened to `Value.HoldsLiveRes` round 48); round 48's `writeHolder`
    and round 50's `anchorHolder` UNKNOWN, exotic (fix T), `softSlotFold` (Q-FOLD) and
    `crlFrozenSlot` UNKNOWN (`giveBackOther` deleted); round 50's `softTransport` FALSE as a bare
    proposition, TRUE-argued at each use (K-KIT owes the soft twins); round m2's `p3ReorgRun`
    (FALSE as stated, round m55A) replaced by `p3CollapseTracked_m55A` (UNKNOWN), `p3EvalStmt`
    restricted to assignments (round m55A; FALSE as stated before), proved and deleted round m58A
    (`EvalRv.trackedUncrossableX_shrBorrow_m58A`, threaded through `assign_sim_framed_of_namespace`), `p3CallEntry` (round m39: deeper depths only, depth 0 proved) TRUE-argued
    for the initial lifetimes and UNKNOWN for the views, `p3LiftFrozen` FALSE as a bare proposition, UNKNOWN at its uses (round m58A: the TRUE argument refuted by Eval-Loop); round m11's `coverThruRes` UNKNOWN; round m21's
    `callBodyLanded` TRUE-argued off the body's frozen set, UNKNOWN (TRUE-leaning) on it; round
    m55A's TCP-S rows (the promise half of `endPhase_TODO` (iii-k)): `tcpSlotLive_m55A` FALSE as a
    bare proposition, TRUE-argued (unreachable) at its use; `tcpGiveBackSoft_m55A` TRUE-argued
    except the anchor-above-the-borrow soft slots and `cyclicResBorrow` (UNKNOWN; round m63A:
    FALSE as a bare proposition as stated before, restated with the soft-slot landing `hsl` and
    the chain premises `hG`, `hC`);
    round m58A: `tcpEndLifetimes_m55A` proved and deleted; `tcpDropDeadHidden_m55A` proved but for its
    edges, now `tcpSlEdge_m58A` (E1 UNKNOWN TRUE-leaning, E2 FALSE as a bare proposition,
    TRUE-argued unreachable). -/
theorem Env.P3DTransportOpen.residue_TODO {p : Prop} (h : Env.P3DTransportOpen D p) : p := by
  -- TODO(selfref): the constructors of `Env.P3DTransportOpen`, verdicts in the docstrings.
  sorry

end BorrowCheck.LLBCA

end
