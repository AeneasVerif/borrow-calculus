module

public import BorrowCheck.LLBCA.Proofs.Sim.Call.Frame.TrackedUncrossableD
public import BorrowCheck.LLBCA.Proofs.Sim.Environment.SpineFixed
public import BorrowCheck.LLBCA.Proofs.Sim.Call.Frame.GiveBackDef
public import BorrowCheck.LLBCA.Proofs.Sim.Call.Frame.CallerLandedCarry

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
  /-- **The metadata End** (EndValue), **crossing half** (round 51). The landing half is
      proved (w3's END-KIT, `Value.EndLifetimes.p3DBack_landing`, `EndLandShape.lean`, under F6(b)'s
      two-target `tyIte`). Owed: a crossable borrow after the End was a crossable borrow before
      (TU-D, to be restated under K11′'s `TrackedCrossPromise`). TRUE-argued (round 36: every
      constructor and child is kept and types change only in regions, `⊥` annotations, constructor
      type arguments and function pointers, which the crossing walk does not read; the anchor's
      `¬ BelowBotD` pulls back by the same landing-shape kit). -/
  | endLifetimes {Γ : LftCtx} {v v' : Value} (h : Value.EndLifetimes D Γ v v') :
      Env.P3DTransportOpen D (Value.P3DCrossBackTuD D id v v')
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
      node, never a hidden shared loan). -/
  | slRemoveEdge {x x' m : Value} {W : PathElems} {vis : Bool} {ℓ : LoanId}
      {α : Option Lifetime} (hr : Read x W m) (hw : Write x W (.shrLoan vis ℓ α m) x')
      (hedge : m.childAt .ifThenElse ≠ none ∨ m.IsLiveRes ∨ ∃ Z, W = Z ++ [.loan] ∧
        ∃ (α₁ : Option Lifetime) (τ_p τ_c : BC.Ty) (β : Option Lifetime) (τ_f : BC.Ty)
          (c : Value), Read x Z (.activatedResLoan α₁ τ_p τ_c β τ_f c)) :
      Env.P3DTransportOpen D (Value.P3DBackTuD D id x' x)
  /-- **A LOWER of an unanchored fold's header, crossing half** (the End exit's live cascade,
      `Env.LowerStepAtDepthF`; round 41): the lifetime arguments of the fold's header change
      (each kept or, dead, replaced by `∅`), nothing else. Round 51: the landing half is proved
      (F6(b)'s two-target `tyIte`, the ⊥-skeleton kit `SkelKit.lean`,
      `Value.landingBack_skel_tuD`); this constructor owes the crossing half only (TU-D, to be
      restated under K11′'s `TrackedCrossPromise`). TRUE-argued (`reports/bc3-inv-actlower.md`
      §2.1: the crossing walk reads no lifetime), with the landing-dependent `¬ BelowBotD` of the
      anchor now transported by the same kit. -/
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
      the crossing half only (TU-D). TRUE-argued with `he`; no producer of the step exists yet. -/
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
  /-- **P3 along a reorganization run of the callee's source** (round m2, w3; the P3 threading
      that replaces the FALSE part (i) of `Env.TrackedUncrossable.endPhase_TODO`, "P3 at the End's
      entry for a free `Φ`"): P3 (`Env.TrackedUncrossable`) for a family `L` bounded by the frozen
      lifetimes of the run's start context, at a simulated state, is kept by the run. Used by the
      producers of `Call.PreparedReorgFrameResult` whose step has no mechanized P3 transport yet
      (`Call/Source/PreparedRuntimeReorganization.lean`: the reveal of an unfold, the fold pass of
      a hide, the dead-lifetime End of a match, the fresh `addLive`, the collapse, the hidden
      rename). Mechanized rows elsewhere: the End (`reorganization_endLifetimes_caller_framed_of`,
      through `endPhase_TODO` (ii)/(iii-c) and `Env.WalkOpen.walkKillCarry`), the current-frame
      writes (`Env.TrackedUncrossable.of_outFrames_eq`), `substLifetimes_fix`, `expandFn`,
      `of_cyclicSetsEq`, `collapse` (given `hnoα`). Verdict: TRUE-argued (the design claim "P3 is
      kept by every step", `reports/bc3-w1-r19.md` part 2), modulo the End's give-backs (UNKNOWN,
      `endPhase_TODO` (ii)) and the collapse's `hnoα` (not derivable from `sim_inv` for the borrows
      inside folded values, `reports/bc3-w1-r21.md` part 3; UNKNOWN). -/
  | p3ReorgRun {Δ : TyVarCtx} {Γ Γ' : BC.LftCtx} {L Φ : Nat → Finset Lifetime} {Ω Ω' : Env}
      (hinv : Env.SimInvariant D Δ Γ [] Ω) (hr : Reorg D Δ Γ Ω Γ' Ω')
      (hL : ∀ k, L k ⊆ Γ.frozen) (hP3 : Env.TrackedUncrossable D L Φ Ω) :
      Env.P3DTransportOpen D (Env.TrackedUncrossable D L Φ Ω')
  /-- **P3 across a statement of the callee's body** (round m2, w3; the P3 threading of
      `Call.OutcomeFrame`, which replaces the FALSE part (i) of `endPhase_TODO`): P3
      (`Env.TrackedUncrossable`) at a simulated state is kept by a statement evaluation reaching a
      state. Used only by the assignment producer of `Call/Source/SourceExecution.lean`
      (`assign_sim_framed_extending_namespace` relates the frames below the current one by a
      `FrameTransport` only: an assignment may write through a borrow into an outer frame). The
      other producers there are mechanized: `free` and the loop entry keep the frames below
      (`Env.TrackedUncrossable.of_outFrames_eq`), the symbolic switch expands
      (`Env.TrackedUncrossable.expandFn`), the match refines (`Env.TrackedUncrossable.refine`) or
      reveals (`reveal_sim_framed`), the calls thread P3 through their interface. Verdict:
      TRUE-argued for writes keeping the frames below; **UNKNOWN** for a write through a borrow
      into an outer frame (it may put a `⊥` below a tracked outer borrow; P3 is claimed only at
      the simulation's families, `reports/bc3-w1-r19.md` part 2, and this statement is for any
      family). -/
  | p3EvalStmt {Δ : TyVarCtx} {Ξ Ξ' : BC.LftCtx} {Ω Ω' : Env} {n : Nat} {s : BC.Statement}
      {r : BC.Result} {L Φ : Nat → Finset Lifetime}
      (hinv : Env.SimInvariant D Δ Ξ [] Ω) (he : EvalStmt D Δ Ξ Ω n s (.state r Ξ' Ω'))
      (hP3 : Env.TrackedUncrossable D L Φ Ω) :
      Env.P3DTransportOpen D (Env.TrackedUncrossable D L Φ Ω')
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
      under which only unburied such borrows are owed. -/
  | p3CallEntry {Δ : TyVarCtx} {Γ : BC.LftCtx} {Ω Ω_args Ω_e : Env} {held : List Value}
      {Φ_b : Nat → Finset Lifetime}
      (hi : Env.SimInvariant D Δ Γ [] Ω) (hargs : Env.SimInvariant D Δ Γ held Ω_args)
      (hargs_out : Ω_args.outFrames = Ω.outFrames)
      (he_out : Ω_e.outFrames = Ω_args) :
      Env.P3DTransportOpen D (Env.TrackedUncrossable D
        (fun k => if k = 0 then ∅ else Γ.live \ Γ.frozen) Φ_b Ω_e)
  /-- **P3 for the frozen set of a body context from P3 for the caller's live set** (round m2,
      w3; the P3 threading of a nested call in `Call/Source/SourceExecution.lean`): the nested
      call's interface asks P3 for the frozen set of the body's lifted context
      `liftContext Γ Ξ σ` (`Γ.live ∪ σ(Ξ.frozen)`), the body's result carries P3 for `Γ.live`.
      Verdict: TRUE-argued (no BC rule freezes a lifetime inside a body, so `Ξ.frozen` is the
      signature's frozen lifetimes, whose `σ`-images are the call's lifetime arguments, live in
      the caller's context: the two families coincide). -/
  | p3LiftFrozen {Δ : TyVarCtx} {Γ Ξ : BC.LftCtx} {σ : Lifetime → Lifetime} {E : Env}
      {Φ : Nat → Finset Lifetime}
      (hinv : Env.SimInvariant D Δ (Call.liftContext Γ Ξ σ) [] E)
      (hP3 : Env.TrackedUncrossable D (fun _ => Γ.live) Φ E) :
      Env.P3DTransportOpen D
        (Env.TrackedUncrossable D (fun _ => (Call.liftContext Γ Ξ σ).frozen) Φ E)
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
      outer frames only through a write below the current frame, as `p3EvalStmt`, or a
      whole-environment step, End's metadata and the folds' hiding chains). -/
  | callBodyLanded {Δ : TyVarCtx} {Γ_c Γ_b : BC.LftCtx} {Ω_e Ω_b : Env} {n : Nat}
      {b : BC.Block} {r : BC.Result} {L F : Finset Lifetime}
      (hinv : Env.SimInvariant D Δ Γ_c [] Ω_e)
      (he : EvalBlock D Δ Γ_c Ω_e n b (.state r Γ_b Ω_b))
      (hL : L ⊆ Γ_c.frozen) (hF : F ⊆ L) (hc : Env.CallerLandedCarry_m21w3 D L F Ω_e) :
      Env.P3DTransportOpen D (Env.CallerLandedCarry_m21w3 D L F Ω_b)

/-- TODO(selfref): **the open value-level obligations of the P3D transports**
    (`Env.P3DTransportOpen`), the round-35 temporary open proof of the migration (+1; design R27.36
    §4: the structural-walk kit across the whole-value maps). Verdicts per constructor are in its
    docstrings: `slRemoveEdge` (E1) TRUE-leaning,
    (E2) TRUE-argued, unreachable, (E3) TRUE-argued (round m3: `hiddenWrapArlChild` and the FALSE
    `expandFn` deleted, unused);
    `endLifetimes` UNKNOWN (F6(b)); round 41's End-exit steps: `exitLower` FALSE as stated modulo a
    declaration shape, TRUE with F6(b)'s `tyIte`; `exitActLower` TRUE-argued with the adopted
    erasure premise; round 44's
    `giveBackSlotLive` restated round 49 as `outerSlotRobust`, TRUE-argued (unreachable,
    `reports/bc3-atk-c5.md`; widened to `Value.HoldsLiveRes` round 48); round 48's `writeHolder`
    and round 50's `anchorHolder` UNKNOWN, exotic (fix T), `softSlotFold` (Q-FOLD) and
    `crlFrozenSlot` UNKNOWN (`giveBackOther` deleted); round 50's `softTransport` FALSE as a bare
    proposition, TRUE-argued at each use (K-KIT owes the soft twins); round m2's `p3ReorgRun`
    TRUE-argued modulo the End's give-backs and the collapse's `hnoα` (UNKNOWN), `p3EvalStmt`
    UNKNOWN in general, `p3CallEntry` (round m39: deeper depths only, depth 0 proved) TRUE-argued
    for the initial lifetimes and UNKNOWN for the views, `p3LiftFrozen` TRUE-argued; round m11's `coverThruRes` UNKNOWN; round m21's
    `callBodyLanded` TRUE-argued off the body's frozen set, UNKNOWN (TRUE-leaning) on it. -/
theorem Env.P3DTransportOpen.residue_TODO {p : Prop} (h : Env.P3DTransportOpen D p) : p := by
  -- TODO(selfref): the constructors of `Env.P3DTransportOpen`, verdicts in the docstrings.
  sorry

end BorrowCheck.LLBCA

end
