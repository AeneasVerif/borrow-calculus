module

public import BorrowCheck.LLBCA.Proofs.Sim.Call.Frame.TrackedUncrossableD
public import BorrowCheck.LLBCA.Proofs.Sim.Environment.SpineFixed
public import BorrowCheck.LLBCA.Proofs.Sim.Call.Frame.GiveBackDef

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
  (∀ (S : PathElems) (ℓ : LoanId) (α₀ : Lifetime) (α : Option Lifetime) (τ_p_0 τ_p : BC.Value)
      (w : Value), Read v' S (.mutBorrow ℓ α₀ α τ_p_0 τ_p w) → v'.CrossableD D S →
    ∃ (S₀ : PathElems) (ℓ' : LoanId) (α₀' : Lifetime) (α' : Option Lifetime) (τ₁ τ₂ : BC.Value)
      (w₀ : Value), Read v S₀ (.mutBorrow ℓ' α₀' α' τ₁ τ₂ w₀) ∧ α₀ = f α₀' ∧
      (α = α'.map f ∨ α = none) ∧ v.CrossableD D S₀) ∧
  ∀ (E E' : Env), Env.ChainMapTuD f E E' → ∀ (P : PathElems) (α₀ : Lifetime), v'.HardLoanAt P α₀ →
    v'.LandedAt D E' P α₀ ∨ ∃ (P₀ : PathElems) (α₀' : Lifetime), v.HardLoanAt P₀ α₀' ∧ α₀ = f α₀' ∧
      (v.LandedAt D E P₀ α₀' → v'.LandedAt D E' P α₀)


/-- Proof-only (round 51): **the crossing half of `Value.P3DBackTuD`** (its first conjunct): a
    crossable borrow of `v'` is the image of a crossable borrow of `v`. -/
def Value.P3DCrossBackTuD (D : BC.DeclCtx) (f : Lifetime → Lifetime) (v v' : Value) : Prop :=
  ∀ (S : PathElems) (ℓ : LoanId) (α₀ : Lifetime) (α : Option Lifetime) (τ_p_0 τ_p : BC.Value)
    (w : Value), Read v' S (.mutBorrow ℓ α₀ α τ_p_0 τ_p w) → v'.CrossableD D S →
  ∃ (S₀ : PathElems) (ℓ' : LoanId) (α₀' : Lifetime) (α' : Option Lifetime) (τ₁ τ₂ : BC.Value)
    (w₀ : Value), Read v S₀ (.mutBorrow ℓ' α₀' α' τ₁ τ₂ w₀) ∧ α₀ = f α₀' ∧
    (α = α'.map f ∨ α = none) ∧ v.CrossableD D S₀

/-- Proof-only (round 48, `reports/bc3-inv-gbcyc.md` §3): **a soft slot**, a node a give-back may
    write without a hard loan there: a cyclic mutable loan or a cyclic reserved borrow, a cyclic
    reserved loan, a reservation `RL(false)` or a reserved borrow whose trigger lifetime is not in
    the frozen set `F`. -/
def Value.SoftSlotD (F : Finset Lifetime) (n : Value) : Prop :=
  (∃ (vis : Bool) (ℓ : LoanId) (Α_c : BC.LftSet) (α : Option Lifetime) (τ_f : BC.Value)
      (τs : List BC.Value), n = .cyclicMutLoan vis ℓ Α_c α τ_f τs) ∨
  (∃ (ℓ : LoanId) (Α_c : BC.LftSet) (β₀ : Lifetime) (β : Option Lifetime) (τ₀ τ τ_p : BC.Value)
      (τs : List BC.Value), n = .cyclicResBorrow ℓ Α_c β₀ β τ₀ τ τ_p τs) ∨
  (∃ (vis : Bool) (ℓ : LoanId) (Α_c : BC.LftSet) (β₀ : Lifetime) (β : Lifetime) (τ_f : BC.Value)
      (τs : List BC.Value) (c : Value), n = .cyclicResLoan vis ℓ Α_c β₀ β τ_f τs c ∧ β₀ ∉ F) ∨
  (∃ (ℓ : LoanId) (α₀ : Lifetime) (α : Option Lifetime) (τ_p : BC.Value) (c : Value) (vis : Bool)
      (β₀ : Lifetime) (β : Option Lifetime) (τ_f : BC.Value) (τs : List BC.Value),
      n = .resLoan false ℓ α₀ α τ_p c vis β₀ β τ_f τs ∧ α₀ ∉ F) ∨
  (∃ (res : Bool) (ℓ : LoanId) (α₀ α : Lifetime) (τ_p : BC.Value) (τs : List BC.Value)
      (β₀ : Lifetime) (β : Option Lifetime) (τ₀ τ_f : BC.Value),
      n = .resBorrow res ℓ α₀ α τ_p τs β₀ β τ₀ τ_f ∧ α₀ ∉ F)

/-! ### The open value-level obligations -/

/-- Proof-only: **the open value-level obligations of the P3D transports** (round 35), indexed
    by the proposition each owes; `Env.P3DTransportOpen.residue_TODO` is their single open proof.
    Each constructor is deleted when proved. Round 36 closed `substLifetimes` and
    `eraseCyclicSets` (the node-wise kit, `StructAtDKit.lean`); round 38 narrowed `hiddenWrap` and
    `dropDeadHidden` to their edges (`hiddenWrapArlChild`, `slRemoveEdge`; the path-shifting kit,
    `SlShiftKit.lean`); round 39 closed `cyclicRepr` (fix F-A′, `Value.P3DBackTuD.of_spineFixed`).
    `endLifetimes` is UNKNOWN; `expandFn` is FALSE as stated (round 38). -/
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
  /-- **A symbolic expansion** (`Value.expandFn`). FALSE as stated (argued, round 38,
      `reports/bc3-w1-r38.md` §3): the expansion also resolves the conditional *types* on `s`, and
      the crossing walk has no type-level conditional step (F1). At a non-conditional value whose
      anchor type has a conditional `ite s τ₀ τ₁` on the walk (the shape `tyIte` exists for), the
      crossing walk of `v` stops there, while the one of `v.expandFn s c` continues in `τ_c` and
      may reach a ⊥ through a mutable borrow: a borrow not crossable before is crossable after.
      Second shape: a conditional value `if s : b' (w, …)` with `b' ≠ c` is expanded to `w` while
      its type becomes `τ_c`, the branch `w` is not typed by. Not a rule question of LLBCα: a
      definition question of `Value.CrossableD` (proposal F7 in the report: a crossing
      conditional step through either branch), or a reachability premise (no conditional type on
      `s` along a crossing walk at a non-conditional value, guards agreeing with `c`). -/
  | expandFn (s : SymbolId) (c : Bool) (v : Value) :
      Env.P3DTransportOpen D (Value.P3DBackTuD D id v (v.expandFn s c))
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
        ∃ (α₁ : Option Lifetime) (τ_p τ_c : BC.Value) (β : Option Lifetime) (τ_f : BC.Value)
          (c : Value), Read x Z (.activatedResLoan α₁ τ_p τ_c β τ_f c)) :
      Env.P3DTransportOpen D (Value.P3DBackTuD D id x' x)
  /-- **The hidden wrap of a shared reborrow at the edge below an activated reserved loan**:
      `SL(false, ℓ, β, n)` inserted above the node `n` the reserved loan at `Z` holds
      (`W = Z ++ [loan]`), `n` neither a loan node folded spines pass nor without a child (the
      other wraps are `Value.P3DBackTuD.of_slIns_tuD`). F2's anchor then appears at `n`, which had
      none: a crossing walk from `n` may cross a borrow below it. TRUE-argued, unreachable (an
      activated reserved loan holds a fake loan node, which folded spines pass, or a mutable
      loan node, which has no child). -/
  | hiddenWrapArlChild {v v' n : Value} {W Z : PathElems} {ℓ : LoanId} {β : Option Lifetime}
      (hr : Read v W n) (hw : Write v W (.shrLoan false ℓ β n) v') (hWZ : W = Z ++ [.loan])
      (hA : ∃ (α₁ : Option Lifetime) (τ_p τ_c : BC.Value) (β' : Option Lifetime)
        (τ_f : BC.Value) (c : Value), Read v Z (.activatedResLoan α₁ τ_p τ_c β' τ_f c))
      (hn : ¬ n.FoldedSpineAlong [.loan]) (hc : ∃ e c, n.childAt e = some c) :
      Env.P3DTransportOpen D (Value.P3DBackTuD D id v v')
  /-- **A LOWER of an unanchored fold's header, crossing half** (the End exit's live cascade,
      `Env.LowerStepAtDepthF`; round 41): the lifetime arguments of the fold's header change
      (each kept or, dead, replaced by `∅`), nothing else. Round 51: the landing half is proved
      (F6(b)'s two-target `tyIte`, the ⊥-skeleton kit `SkelKit.lean`,
      `Value.landingBack_skel_tuD`); this constructor owes the crossing half only (TU-D, to be
      restated under K11′'s `TrackedCrossPromise`). TRUE-argued (`reports/bc3-inv-actlower.md`
      §2.1: the crossing walk reads no lifetime), with the landing-dependent `¬ BelowBotD` of the
      anchor now transported by the same kit. -/
  | exitLower {root out : Value} {W : PathElems} {T : String} {n : Nat}
      {αs αs' : List (Option Lifetime)} {θ : BC.Value} {τs : List BC.Value} {vs : List Value}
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
      {τ_p τ_c τ_f τ'_f : BC.Value} {c : Value} {Δ : BC.TyVarCtx} {Γ : BC.LftCtx}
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
  | anchorHolder {root root' x n v : Value} {W Q : PathElems} {τ : BC.Value}
      (h : root.TypeAnchor D Q v τ) (hw : Write root W x root') (hr : Read root W n)
      (hW : ¬ W <+: Q) (hx : x.HoldsLiveRes) (hn : ¬ n.HoldsLiveRes) :
      Env.P3DTransportOpen D (∃ v', root'.TypeAnchor D Q v' τ ∧
        (v' = v ∨ ∃ Z, W = Q ++ Z ∧ Z ≠ [] ∧ Write v Z x v'))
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
        (αs : Option AdtHeader) (τs : List BC.Value) (υs : List Value) (ηs : List Lifetime)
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
      {τ_f : BC.Value} {τs : List BC.Value} {c : Value}
      (hr : Read root P (.cyclicResLoan vis ℓ Α_c β₀ β τ_f τs c)) (hβ : β₀ ∈ F)
      (hβΦ : β₀ ∉ Φ k) :
      Env.P3DTransportOpen D
        (¬ root.FoldedSpineAlong P ∨ root.BelowBotD D P ∨ root.InArlArbContent P)

/-- TODO(selfref): **the open value-level obligations of the P3D transports**
    (`Env.P3DTransportOpen`), the round-35 temporary open proof of the migration (+1; design R27.36
    §4: the structural-walk kit across the whole-value maps). Verdicts per constructor are in its
    docstrings: `hiddenWrapArlChild` TRUE-argued, unreachable; `slRemoveEdge` (E1) TRUE-leaning,
    (E2) TRUE-argued, unreachable, (E3) TRUE-argued; `expandFn` FALSE as stated (proposal F7);
    `endLifetimes` UNKNOWN (F6(b)); round 41's End-exit steps: `exitLower` FALSE as stated modulo a
    declaration shape, TRUE with F6(b)'s `tyIte`; `exitActLower` TRUE-argued with the adopted
    erasure premise; round 44's
    `giveBackSlotLive` restated round 49 as `outerSlotRobust`, TRUE-argued (unreachable,
    `reports/bc3-atk-c5.md`; widened to `Value.HoldsLiveRes` round 48); round 48's `writeHolder`
    and round 50's `anchorHolder` UNKNOWN, exotic (fix T), `softSlotFold` (Q-FOLD) and
    `crlFrozenSlot` UNKNOWN (`giveBackOther` deleted); round 50's `softTransport` FALSE as a bare
    proposition, TRUE-argued at each use (K-KIT owes the soft twins). -/
theorem Env.P3DTransportOpen.residue_TODO {p : Prop} (h : Env.P3DTransportOpen D p) : p := by
  -- TODO(selfref): the constructors of `Env.P3DTransportOpen`, verdicts in the docstrings.
  sorry

end BorrowCheck.LLBCA

end
