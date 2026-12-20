module

public import BorrowCheck.LLBCA.Proofs.Sim.Environment.DeepBot
public import BorrowCheck.LLBCA.Anchors

@[expose] public section

/-! # Definitions read by the former rows of `Env.P3DTransportOpen` and by the stored clause C2-FD (round m352A)

Proof-only. Round m352A (`reports/bc3-wA-m352.md` cp. 1): the residue `Env.P3DTransportOpen` moved down
to `Environment/Invariant.lean` (right after `Env.SimInvariant`), so that the temporary default row
of the new field `Env.SimInvariant.outerNFSyn` can live in it without a new residue (the builders of
`Env.SimInvariant` start in `Invariant.lean`). The definitions its rows' statements read are moved
here VERBATIM (same names, namespaces and bodies) from the files named in each docstring:
`Value.IsLink_m288I`, `Value.LinkAlong_m288I` (`Call/Frame/HolderLink288.lean`), `Call.Env.outOffset`
(`Call/Frame/OutOffset.lean`), `Value.GbSlot_m328B`, `Value.PromCut_m333B`, `Value.PromSlotSafe_m333B`,
`Env.DyingPromSafe_m333B` (`Call/Frame/SlotSafeBase328.lean`), `Env.CallerLandedCarry_m21w3`
(`Call/Frame/CallerLandedCarry.lean`), `Env.CallerLandedResidualN_m270I` (`Call/Frame/P3DResidue.lean`).
New: the stored clause of design C2-FD, `Env.OuterNFSyn_m349I` (`reports/bc3-wI-m349.md` cp. 4,
attacked by `reports/bc3-wC-m351.md`: ADOPT). Round m430A: the residue `Env.P3DTransportOpen` is
deleted (its last two rows follow from `Env.OuterNFSyn_m349I`, `Call/Frame/P3DClose427.lean`), and
with it `Env.CallerLandedResidualN_m270I`; the other definitions stay (read by proved lemmas). -/

namespace BorrowCheck.LLBCA.Call

/-- Proof-only: the number of bindings in the `k` frames above `outFrames^[k] Ω`, by which the
    positions of `outFrames^[k] Ω` are shifted in `Ω`. (Moved from `Call/Frame/OutOffset.lean`,
    round m352A.) -/
def Env.outOffset : Nat → Env → Nat
  | 0, _ => 0
  | k + 1, Ω => Ω.curFrame.bindings.length + Env.outOffset k Ω.outFrames

end BorrowCheck.LLBCA.Call

namespace BorrowCheck.LLBCA

/-- Proof-only: **a link**, one of the three node kinds through which `Value.HoldsLiveRes` looks
    at a child (a shared loan, a fake mutable loan, a conditional). (Moved from
    `Call/Frame/HolderLink288.lean`, round m352A.) -/
def Value.IsLink_m288I : Value → Prop
  | .shrLoan .. | .fakeMutLoan .. | .ifThenElse .. => True
  | _ => False

/-- Proof-only: **`P` steps from `v` only through links**, along their (unique) child. (Moved from
    `Call/Frame/HolderLink288.lean`, round m352A.) -/
def Value.LinkAlong_m288I : Value → PathElems → Prop
  | _, [] => True
  | v, e :: P => v.IsLink_m288I ∧ ∃ c, v.childAt e = some c ∧ c.LinkAlong_m288I P

/-- Proof-only (round m328B): **a give-back slot of the End run at the context `G`**: a landing
    subject of a lifetime dead in `G` (a mutable or virtual mutable loan, a live reservation of a
    dead initial or initial future lifetime, a reservation or cyclic reserved loan of a dead
    lifetime), or a cyclic mutable loan — the nodes the End rules give a borrowed value back to.
    (Moved from `Call/Frame/SlotSafeBase328.lean`, round m352A.) -/
def Value.GbSlot_m328B (G : BC.LftCtx) : Value → Prop
  | .mutLoan _ _ α₀ _ _ _ => α₀ ∉ G.live
  | .virtualMutLoan α₀ _ _ _ _ => α₀ ∉ G.live
  | .resLoan true _ α₀ _ _ _ _ β₀ _ _ _ => α₀ ∉ G.live ∨ β₀ ∉ G.live
  | .resLoan false _ α₀ _ _ _ _ _ _ _ _ => α₀ ∉ G.live
  | .cyclicResLoan _ _ _ β₀ _ _ _ _ => β₀ ∉ G.live
  | .cyclicMutLoan .. => True
  | _ => False

/-- Proof-only (round m333B; the promise twin of `Value.SlotCut_m288I`): **the promise cut at `Y`
    in the content `w` of a borrow of promise `τ`**: at a prefix `P` of `Y`, the promise walk
    reaches a `⊥` (or an anchor inside `w` puts `P` deep below `⊥`), and no link chain from a
    prefix of `P` reaches `Y` (the `⊥` sits strictly above the link chain of the slot). (Moved from
    `Call/Frame/SlotSafeBase328.lean`, round m352A.) -/
def Value.PromCut_m333B (D : BC.DeclCtx) (w : Value) (τ : BC.Ty) (Y : PathElems) : Prop :=
  ∃ P, P <+: Y ∧ ((∃ B, Value.StructAtD D true w τ P (.bot B)) ∨ w.BelowBotD D P) ∧
    ∀ Z Z' m, Y = Z ++ Z' → Z <+: P → Read w Z m → m.LinkAlong_m288I Z' → False

/-- Proof-only (round m333B; the promise twin of `Value.SlotSafe_m310B`, design of
    `reports/bc3-wB-m328.md` cp. 3): **a give-back slot at `Y` in a borrow's content that arrivals
    cannot uncover**: whenever it is on the content's folded spine, not in activated content, and
    covered by the promise or deep below `⊥` inside the content, it is cut. (Moved from
    `Call/Frame/SlotSafeBase328.lean`, round m352A.) -/
def Value.PromSlotSafe_m333B (D : BC.DeclCtx) (w : Value) (τ : BC.Ty) (Y : PathElems) : Prop :=
  w.FoldedSpineAlong Y → ¬ w.InArlArbContent Y →
    (Value.PromiseCovers D w τ Y ∨ w.BelowBotD D Y) → Value.PromCut_m333B D w τ Y

/-- Proof-only (round m333B): **the promise twin of `Env.DyingOuterSafe_m328B`, carried along the
    End run**: at every depth `k`, every give-back slot (`Value.GbSlot_m328B G`) in the content of an
    exposed borrow of a named binding of the frames below the current one, tracked against
    `(L k, Φ k)`, is promise-safe (`Value.PromSlotSafe_m333B`). It replaces the named propositions
    `Env.CoversHolderLink_m316A` / `Env.TcpSlotLive_m316A` at the End run's arrivals. (Moved from
    `Call/Frame/SlotSafeBase328.lean`, round m352A.) -/
def Env.DyingPromSafe_m333B (D : BC.DeclCtx) (L Φ : Nat → Finset Lifetime) (G : BC.LftCtx)
    (Ω : Env) : Prop :=
  ∀ (k i : Nat) (x : String) (root : Value) (S : PathElems) (ℓ : LoanId) (α₀ : Lifetime)
    (α : Option Lifetime) (τ_p_0 τ_p : BC.Ty) (w : Value) (Y : PathElems) (n : Value),
    Call.Env.outOffset (k + 1) Ω ≤ i → Ω.bindings[i]? = some (.named x, root) →
    Read root S (.mutBorrow ℓ α₀ α τ_p_0 τ_p w) →
    ((α₀ ∈ L k ∧ α₀ ∉ Φ k) ∨ ∃ b, α = some b ∧ b ∈ L k ∧ b ∉ Φ k) →
    root.ExposedMB D S → Read w Y n → n.GbSlot_m328B G → Value.PromSlotSafe_m333B D w τ_p Y

/-- Proof-only (round m21, w3): **the caller's landing at depth 1 of a body environment** `Ω`
    (the frames below the caller's current frame, `Ω.outFrames`'s outer frames), for the caller's
    live set `L` and frozen set `F`: the depth-1 slice of `Env.OuterLoansLandedD` (subjects
    untracked against `F`) and of `Env.TrackedCrossPromise` (for subjects tracked in `L` against
    `F`, and for hidden subjects, as `Env.PromiseSubject`), both read in the whole of `Ω`. (Moved
    from `Call/Frame/CallerLandedCarry.lean`, round m352A.) -/
def Env.CallerLandedCarry_m21w3 (D : BC.DeclCtx) (L F : Finset Lifetime) (Ω : Env) : Prop :=
  (∀ (π : Path) (x : String) (root : Value) (α₀ : Lifetime),
    Ω.outFrames.OutsideCurFrame π → Ω.outFrames.bindings[π.pos]? = some (.named x, root) →
    root.LandSubjectAt π.projs α₀ → α₀ ∉ F → root.LandedAt D Ω π.projs α₀) ∧
  ∀ (π : Path) (x : String) (root : Value) (ℓ : LoanId) (α₀ : Lifetime)
    (α : Option Lifetime) (τ_p_0 τ_p : BC.Ty) (w : Value) (X : PathElems) (a : Lifetime),
    Ω.outFrames.OutsideCurFrame π → Ω.outFrames.bindings[π.pos]? = some (.named x, root) →
    Read root π.projs (.mutBorrow ℓ α₀ α τ_p_0 τ_p w) →
    ((α₀ ∈ Ω.hidden ∨ ∃ b, α = some b ∧ b ∈ Ω.hidden) ∨
      ((α₀ ∈ L ∧ α₀ ∉ F) ∨ ∃ b, α = some b ∧ b ∈ L ∧ b ∉ F)) →
    root.ExposedMB D π.projs → w.LandSubjectAt X a → a ∉ F →
    Value.PromiseLanded D Ω root π.projs w τ_p X a

/- Round m430A: `Env.CallerLandedResidualN_m270I` (the conclusion of the row
   `Env.P3DTransportOpen.callBodyLandedRes_m130I`) is DELETED with the row. -/

/-- Proof-only (round m402A, V1's carried fact OuterRbEq of `reports/bc3-wI-m363.md` cp. 3): **a
    reserved borrow of initial lifetime `a` whose borrow lifetime `β₀` differs from `a`**, read at `P`.
    It is a subject of `a` of the stored clause `outer_nf_syn` (`Env.OuterNFSyn_m349I`): on an outer
    folded spine, out of every fold hiding `a`'s chain, a reserved borrow whose initial lifetime is not
    frozen has `β₀ = α₀`, so that its activation at an End ending `α₀` writes a mutable borrow of a
    dying lifetime (killed in the same End). -/
def Value.RbNeAt_m402A (root : Value) (P : PathElems) (a : Lifetime) : Prop :=
  ∃ (res : Bool) (ℓ : LoanId) (α : Lifetime) (τ_p : BC.Ty) (τs : List BC.Ty) (β₀ : Lifetime)
    (β : Option Lifetime) (τ_f_0 τ_f : BC.Ty),
    Read root P (.resBorrow res ℓ a α τ_p τs β₀ β τ_f_0 τ_f) ∧ β₀ ≠ a

/-- Proof-only (round m402A): **the subjects of the stored clause `outer_nf_syn`**: the landing
    subjects (`Value.LandSubjectAt`, hard or soft loans of `a`) and the reserved borrows of initial
    lifetime `a` with a different borrow lifetime (`Value.RbNeAt_m402A`). -/
def Value.SubjA_m402A (root : Value) (P : PathElems) (a : Lifetime) : Prop :=
  root.LandSubjectAt P a ∨ root.RbNeAt_m402A P a

/-- Proof-only (round m352A; design C2-FD of `reports/bc3-wI-m349.md` cp. 4, attacked by
    `reports/bc3-wC-m351.md`: ADOPT AS WRITTEN; round m402A: V1's form, `reports/bc3-wI-m363.md`
    cp. 4–5, attacked by `reports/bc3-wC-m365.md`: ADOPT): **the stored clause `outer_nf_syn`** — in
    every frame below the current one, a subject (`Value.SubjA_m402A`: a landing subject, hard or
    soft, or a reserved borrow whose borrow lifetime differs from its initial lifetime) of a lifetime
    that is not frozen is off the binding's folded spine or chain-landed (inside a folded value hiding
    it or a lifetime of its anchor chain). Round m402A: the activated-content disjunct is dropped (V1's
    `Env.OuterNFSynA_m363I`; the call-time pass realizes activated content too, round m394B's
    `Env.callRealizeA11_m394B`), and the reserved borrows with `β₀ ≠ α₀` are subjects (V1's carried
    fact OuterRbEq, m363I cp. 3: at the call entry it follows from `RbHiddenEq`; it makes every
    activation of an outer reserved borrow on a folded spine at an End write a borrow of a dying
    lifetime). Its class contains the hidden lifetimes (a reveal does not change it) and the live
    non-frozen ones. It is syntactic (spines, fold lists): header rewrites and type changes are
    neutral. Stored as the field `Env.SimInvariant.outerNFSyn` (`doc/Proofs/llbca.typ`, *Syntactic
    landing of the outer subjects*); it gives B8's walk-start fact `Env.OuterSlotSafeL_m328B` with no
    hypothesis (`Env.OuterNFSyn_m349I.outerSlotSafe'`, `Call/Frame/OuterNFSyn349.lean`). -/
def Env.OuterNFSyn_m349I (Γ : BC.LftCtx) (Ω : Env) : Prop :=
  ∀ (i : Nat) (x : String) (root : Value) (P : PathElems) (a : Lifetime),
    Ω.curFrame.bindings.length ≤ i → Ω.bindings[i]? = some (.named x, root) →
    ((root.LandSubjectAt P a ∧ a ∉ Γ.frozen) ∨
      (root.RbNeAt_m402A P a ∧ a ∉ Γ.frozen ∧ a ∉ Env.frz Γ Ω)) →
    ¬ root.FoldedSpineAlong P ∨ root.InsideFoldedHidingChainAlong Ω P a

/-- The landing-subject half of `Env.OuterNFSyn_m349I`. -/
theorem Env.OuterNFSyn_m349I.land {Γ : BC.LftCtx} {Ω : Env} (h : Env.OuterNFSyn_m349I Γ Ω)
    {i : Nat} {x : String} {root : Value} {P : PathElems} {a : Lifetime}
    (hi : Ω.curFrame.bindings.length ≤ i) (hb : Ω.bindings[i]? = some (.named x, root))
    (hl : root.LandSubjectAt P a) (hf : a ∉ Γ.frozen) :
    ¬ root.FoldedSpineAlong P ∨ root.InsideFoldedHidingChainAlong Ω P a :=
  h i x root P a hi hb (.inl ⟨hl, hf⟩)

/-- The reserved-borrow half of `Env.OuterNFSyn_m349I`. -/
theorem Env.OuterNFSyn_m349I.rbNe {Γ : BC.LftCtx} {Ω : Env} (h : Env.OuterNFSyn_m349I Γ Ω)
    {i : Nat} {x : String} {root : Value} {P : PathElems} {a : Lifetime}
    (hi : Ω.curFrame.bindings.length ≤ i) (hb : Ω.bindings[i]? = some (.named x, root))
    (hr : root.RbNeAt_m402A P a) (hf : a ∉ Γ.frozen) (hfrz : a ∉ Env.frz Γ Ω) :
    ¬ root.FoldedSpineAlong P ∨ root.InsideFoldedHidingChainAlong Ω P a :=
  h i x root P a hi hb (.inr ⟨hr, hf, hfrz⟩)

/-- Constructing `Env.OuterNFSyn_m349I` from its landing-subject and reserved-borrow halves. -/
theorem Env.OuterNFSyn_m349I.of_parts {Γ : BC.LftCtx} {Ω : Env}
    (hL : ∀ (i : Nat) (x : String) (root : Value) (P : PathElems) (a : Lifetime),
      Ω.curFrame.bindings.length ≤ i → Ω.bindings[i]? = some (.named x, root) →
      root.LandSubjectAt P a → a ∉ Γ.frozen →
      ¬ root.FoldedSpineAlong P ∨ root.InsideFoldedHidingChainAlong Ω P a)
    (hR : ∀ (i : Nat) (x : String) (root : Value) (P : PathElems) (a : Lifetime),
      Ω.curFrame.bindings.length ≤ i → Ω.bindings[i]? = some (.named x, root) →
      root.RbNeAt_m402A P a → a ∉ Γ.frozen → a ∉ Env.frz Γ Ω →
      ¬ root.FoldedSpineAlong P ∨ root.InsideFoldedHidingChainAlong Ω P a) :
    Env.OuterNFSyn_m349I Γ Ω := by
  intro i x root P a hi hb hs
  rcases hs with ⟨hl, hf⟩ | ⟨hr, hf, hfrz⟩
  · exact hL i x root P a hi hb hl hf
  · exact hR i x root P a hi hb hr hf hfrz

/-- Proof-only (round m364A, round B1 of design D3, `reports/bc3-wI-m353.md` cp. 2, attacked by
    `reports/bc3-wC-m355.md`: ADOPT as defined; round m402A: V1's form, m353I's
    `Env.OuterMbSynA_m353I`, attacked by `reports/bc3-wC-m365.md`: ADOPT): **the stored clause
    `outer_mb_syn`** — the BORROW twin of `outer_nf_syn` (`Env.OuterNFSyn_m349I`): in every frame
    below the current one, a mutable borrow whose initial lifetime is neither frozen nor
    frozen-reached (`α₀ ∉ Γ.frozen ∪ frz(Γ, Ω)`) is off the binding's folded spine or inside a folded
    value hiding its initial lifetime's chain. Round m402A: the activated-content disjunct is dropped,
    so no exit-walk violator and no fold-pass subject is outer
    (`Env.WalkViolator.outerMbSynA_false_m399I`). It is `outer_unexposed`
    (`Env.MembersUnexposed_m210C`) with the type-level burial `BelowBotD` replaced by the value-level
    one (where a bad fold header bites, m190's KPL). Its class is empty at the call (L7.2 and the
    freeze, `Env.OuterMbSyn_m353I.entry_m367B`, no realization step); arrivals land off spine by
    `outer_nf_syn`. Stored as the field `Env.SimInvariant.outerMbSyn`; every producer supplies it by
    theorem. -/
def Env.OuterMbSyn_m353I (Γ : BC.LftCtx) (Ω : Env) : Prop :=
  ∀ (i : Nat) (x : String) (root : Value) (P : PathElems) (ℓ : LoanId) (α₀ : Lifetime)
    (α : Option Lifetime) (τ_p_0 τ_p : BC.Ty) (w : Value),
    Ω.curFrame.bindings.length ≤ i → Ω.bindings[i]? = some (.named x, root) →
    Read root P (.mutBorrow ℓ α₀ α τ_p_0 τ_p w) →
    (α₀ ∉ Γ.frozen → α₀ ∉ Env.frz Γ Ω →
      ¬ root.FoldedSpineAlong P ∨ root.InsideFoldedHidingChainAlong Ω P α₀) ∧
    (∀ a, α = some a → a ∉ Γ.frozen → a ∉ Env.frz Γ Ω →
      ¬ root.FoldedSpineAlong P ∨ root.InsideFoldedHidingChainAlong Ω P a)

end BorrowCheck.LLBCA

end
