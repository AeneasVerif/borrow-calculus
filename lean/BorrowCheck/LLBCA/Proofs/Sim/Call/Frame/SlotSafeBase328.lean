module

public import BorrowCheck.LLBCA.Proofs.Sim.Call.Frame.HolderLink288
public import BorrowCheck.LLBCA.Proofs.Sim.Reorg.EndLifetimes.Preservation.CheckedTrace
public import BorrowCheck.LLBCA.Proofs.Sim.Reorg.EndLifetimes.SharedBorrows.EndShrBorrows
public import BorrowCheck.LLBCA.Proofs.Sim.Call.Frame.OutOffset
public import BorrowCheck.LLBCA.Proofs.Sim.Call.Frame.GiveBackDef

/-!
# The slot fact of OSC-2: definitions (round m328B)

Low in the import graph (below `P3DResidue.lean`, which states the row
`Env.P3DTransportOpen.outerSlotRobust` with them): `Value.SlotSafe_m310B` (round m310B, moved from
`SlotSafe325.lean`) and `.arrival`, the top holders `Value.TopHolds_m328B`, the give-back slots
`Value.GbSlot_m328B`, the run-carried fact `Env.DyingOuterSafe_m328B`, the arrival premise
`Env.SlotSafeAt_m328B` and the fact at every state of an End's checked run
`Env.EndRunSafe_m328B`. The lemmas are in `SlotSafeDef328.lean` / `SlotSafeEnd328.lean`.
Proof-only. -/

@[expose] public section

namespace BorrowCheck.LLBCA

variable {D : BC.DeclCtx}

open BorrowCheck.BC (LftCtx LftLive LftDead)

/-- Proof-only (round m310B, `reports/bc3-wB-m310.md` cp. 3): **a give-back slot that arrivals
    cannot expose**: off the folded spines, in activated content, not deep below `⊥`, or cut
    (`Value.SlotCut_m288I`). A property of the root value alone. -/
def Value.SlotSafe_m310B (D : BC.DeclCtx) (root : Value) (W : PathElems) : Prop :=
  root.FoldedSpineAlong W → ¬ root.InArlArbContent W → root.BelowBotD D W →
    Value.SlotCut_m288I D root W

theorem Value.SlotSafe_m310B.of_offSpine {root : Value} {W : PathElems}
    (h : ¬ root.FoldedSpineAlong W) : root.SlotSafe_m310B D W :=
  fun hs => absurd hs h

theorem Value.SlotSafe_m310B.of_arl {root : Value} {W : PathElems}
    (h : root.InArlArbContent W) : root.SlotSafe_m310B D W :=
  fun _ hna => absurd h hna

theorem Value.SlotSafe_m310B.of_notBelow {root : Value} {W : PathElems}
    (h : ¬ root.BelowBotD D W) : root.SlotSafe_m310B D W :=
  fun _ _ hb => absurd hb h

theorem Value.SlotSafe_m310B.of_cut {root : Value} {W : PathElems}
    (h : Value.SlotCut_m288I D root W) : root.SlotSafe_m310B D W :=
  fun _ _ _ => h

/-- **The cut closes the row**: whatever arrives at a safe slot is deep below `⊥` along every path
    through it whenever the slot was on a folded spine, off activated content, deep below `⊥`. -/
theorem Value.SlotSafe_m310B.arrival {root root' x n : Value} {W X : PathElems}
    (hs : root.SlotSafe_m310B D W) (hw : Write root W x root') (hn : Read root W n) :
    root.FoldedSpineAlong W → ¬ root.InArlArbContent W → root.BelowBotD D W →
      root'.BelowBotD D (W ++ X) :=
  fun hsp hna hbb => Value.BelowBotD.outerSlotRobust_of_cut_m288I (hs hsp hna hbb) hw hn hna

/-- Proof-only (round m328B): **`x` is a top holder**: a node of `x` reached through conditional
    nodes only holds a live reservation (the negation of the premise of
    `Value.BelowBotD.write_slot_tuD`). -/
def Value.TopHolds_m328B (x : Value) : Prop :=
  ∃ Z z, Read x Z z ∧ z.HoldsLiveRes ∧
    ∀ Z' z', Z' <+: Z → Z' ≠ Z → Read x Z' z' → z'.childAt .ifThenElse ≠ none

/-- Proof-only (round m328B): **a give-back slot of the End run at the context `G`**: a landing
    subject of a lifetime dead in `G` (a mutable or virtual mutable loan, a live reservation of a
    dead initial or initial future lifetime, a reservation or cyclic reserved loan of a dead
    lifetime), or a cyclic mutable loan — the nodes the End rules give a borrowed value back to. -/
def Value.GbSlot_m328B (G : BC.LftCtx) : Value → Prop
  | .mutLoan _ _ α₀ _ _ _ => α₀ ∉ G.live
  | .virtualMutLoan α₀ _ _ _ _ => α₀ ∉ G.live
  | .resLoan true _ α₀ _ _ _ _ β₀ _ _ _ => α₀ ∉ G.live ∨ β₀ ∉ G.live
  | .resLoan false _ α₀ _ _ _ _ _ _ _ _ => α₀ ∉ G.live
  | .cyclicResLoan _ _ _ β₀ _ _ _ _ => β₀ ∉ G.live
  | .cyclicMutLoan .. => True
  | _ => False

/-- Proof-only (round m328B): **the slot fact carried along the End run**: every give-back slot
    (`Value.GbSlot_m328B`) of a named binding outside the current frame is safe. -/
def Env.DyingOuterSafe_m328B (D : BC.DeclCtx) (G : BC.LftCtx) (Ω : Env) : Prop :=
  ∀ (i : Nat) (x : String) (root : Value) (P : PathElems) (n : Value),
    Ω.curFrame.bindings.length ≤ i → Ω.bindings[i]? = some (.named x, root) → Read root P n →
    n.GbSlot_m328B G → root.SlotSafe_m310B D P

/-- Proof-only (round m328B): **the slot premise of an arrival transport**: at the written slot
    `π_l`, where it is a named binding outside the current frame, the slot is safe whenever the
    arrival `x` is a top holder. -/
def Env.SlotSafeAt_m328B (D : BC.DeclCtx) (Ω : Env) (π_l : Path) (x : Value) : Prop :=
  ∀ k x' root, Call.Env.outOffset (k + 1) Ω ≤ π_l.pos →
    Ω.bindings[π_l.pos]? = some (.named x', root) → x.TopHolds_m328B →
    root.SlotSafe_m310B D π_l.projs

/-- Proof-only (round m328B): **the slot fact at every state of the End's checked run** (the
    premise the run-level arrival transports take; established from the End's entry by
    `Env.EndRunSafe_m328B.of_entry_m328B`, `Call/Frame/SlotSafeEnd328.lean`). -/
def Env.EndRunSafe_m328B (D : BC.DeclCtx) (Δ : TyVarCtx) (Γ : BC.LftCtx) (Alpha : Finset Lifetime)
    (Ω : Env) : Prop :=
  ∀ a, ReorgEnd.Checked D Δ (Env.hctx (Γ.kill Alpha) Ω)
      (Ω.endHardShrBorrows (Env.hctx (Γ.kill Alpha) Ω)) a →
    Env.DyingOuterSafe_m328B D (Env.hctx (Γ.kill Alpha) Ω) a

/-- Proof-only (round m328B; m310B's `Env.OuterSlotSafe_m310B` widened to the soft landing
    subjects): **the slot fact of OSC-2 at a state**: every landing subject (hard or soft) of a
    named binding outside the current frame whose lifetime is neither frozen nor hidden is a safe
    slot. Its instance at an End's entry gives the End run's carried fact
    (`Env.OuterSlotSafeL_m328B.toDying_m328B`); it is to be carried per depth as a body carry
    (G4 of `reports/bc3-wB-m325.md`). -/
def Env.OuterSlotSafeL_m328B (D : BC.DeclCtx) (Γ : BC.LftCtx) (Ω : Env) : Prop :=
  ∀ (i : Nat) (x : String) (root : Value) (P : PathElems) (n : Value) (a : Lifetime),
    Ω.curFrame.bindings.length ≤ i → Ω.bindings[i]? = some (.named x, root) → Read root P n →
    (n.HardLoanAt [] a ∨ n.SoftNode a) → a ∉ Γ.frozen → a ∉ Ω.hidden →
    root.SlotSafe_m310B D P

/- Round m333B: `Env.ArrivalSlotSafe_m328B` (the open sub-case of an arrival, G2 (c) of
   `reports/bc3-wB-m325.md`) and its support `DirectReorgEnd.GiveBack.ArrivalW_m328B` (the open
   arrivals of the give-back steps) are DELETED: every arrival of the End run is at a give-back slot
   landed chain-free, which closes it (`Env.DyingOuterSafe_m328B.arriveL_m333B`,
   `Env.DyingOuterSafe_m328B.softArrive_m333B`, `Call/Frame/SlotSafeEnd328.lean`). -/

/-! ### The promise twins (round m333B) -/

/-- Proof-only (round m333B; the promise twin of `Value.SlotCut_m288I`): **the promise cut at `Y`
    in the content `w` of a borrow of promise `τ`**: at a prefix `P` of `Y`, the promise walk
    reaches a `⊥` (or an anchor inside `w` puts `P` deep below `⊥`), and no link chain from a
    prefix of `P` reaches `Y` (the `⊥` sits strictly above the link chain of the slot). -/
def Value.PromCut_m333B (D : BC.DeclCtx) (w : Value) (τ : BC.Ty) (Y : PathElems) : Prop :=
  ∃ P, P <+: Y ∧ ((∃ B, Value.StructAtD D true w τ P (.bot B)) ∨ w.BelowBotD D P) ∧
    ∀ Z Z' m, Y = Z ++ Z' → Z <+: P → Read w Z m → m.LinkAlong_m288I Z' → False

/-- Proof-only (round m333B; the promise twin of `Value.SlotSafe_m310B`, design of
    `reports/bc3-wB-m328.md` cp. 3): **a give-back slot at `Y` in a borrow's content that arrivals
    cannot uncover**: whenever it is on the content's folded spine, not in activated content, and
    covered by the promise or deep below `⊥` inside the content, it is cut. -/
def Value.PromSlotSafe_m333B (D : BC.DeclCtx) (w : Value) (τ : BC.Ty) (Y : PathElems) : Prop :=
  w.FoldedSpineAlong Y → ¬ w.InArlArbContent Y →
    (Value.PromiseCovers D w τ Y ∨ w.BelowBotD D Y) → Value.PromCut_m333B D w τ Y

/-- Proof-only (round m333B): **the promise twin of `Env.DyingOuterSafe_m328B`, carried along the
    End run**: at every depth `k`, every give-back slot (`Value.GbSlot_m328B G`) in the content of an
    exposed borrow of a named binding of the frames below the current one, tracked against
    `(L k, Φ k)`, is promise-safe (`Value.PromSlotSafe_m333B`). It replaces the named propositions
    `Env.CoversHolderLink_m316A` / `Env.TcpSlotLive_m316A` at the End run's arrivals. -/
def Env.DyingPromSafe_m333B (D : BC.DeclCtx) (L Φ : Nat → Finset Lifetime) (G : BC.LftCtx)
    (Ω : Env) : Prop :=
  ∀ (k i : Nat) (x : String) (root : Value) (S : PathElems) (ℓ : LoanId) (α₀ : Lifetime)
    (α : Option Lifetime) (τ_p_0 τ_p : BC.Ty) (w : Value) (Y : PathElems) (n : Value),
    Call.Env.outOffset (k + 1) Ω ≤ i → Ω.bindings[i]? = some (.named x, root) →
    Read root S (.mutBorrow ℓ α₀ α τ_p_0 τ_p w) →
    ((α₀ ∈ L k ∧ α₀ ∉ Φ k) ∨ ∃ b, α = some b ∧ b ∈ L k ∧ b ∉ Φ k) →
    root.ExposedMB D S → Read w Y n → n.GbSlot_m328B G → Value.PromSlotSafe_m333B D w τ_p Y

/-- Proof-only (round m333B): **the promise-slot premise of an arrival** at `π_l`: in the content of
    every tracked exposed borrow above the written slot, the slot is promise-safe whenever the
    arrival `x` is a top holder (the only arrivals that can uncover it). -/
def Env.PromSafeAt_m333B (D : BC.DeclCtx) (L Φ : Nat → Finset Lifetime) (Ω : Env) (π_l : Path)
    (x : Value) : Prop :=
  ∀ k xn root, Call.Env.outOffset (k + 1) Ω ≤ π_l.pos →
    Ω.bindings[π_l.pos]? = some (.named xn, root) →
    ∀ (S : PathElems) (ℓ : LoanId) (α₀ : Lifetime) (α : Option Lifetime) (τ_p_0 τ_p : BC.Ty)
      (w₀ : Value) (Y : PathElems), π_l.projs = S ++ .deref :: Y →
      Read root S (.mutBorrow ℓ α₀ α τ_p_0 τ_p w₀) →
      ((α₀ ∈ L k ∧ α₀ ∉ Φ k) ∨ ∃ b, α = some b ∧ b ∈ L k ∧ b ∉ Φ k) →
      root.ExposedMB D S → x.TopHolds_m328B → Value.PromSlotSafe_m333B D w₀ τ_p Y

/-- Proof-only (round m333B): **the promise-slot fact at every state of the End's checked run**
    (twin of `Env.EndRunSafe_m328B`). -/
def Env.EndRunPromSafe_m333B (D : BC.DeclCtx) (Δ : TyVarCtx) (L Φ : Nat → Finset Lifetime)
    (Γ : BC.LftCtx) (Alpha : Finset Lifetime) (Ω : Env) : Prop :=
  ∀ a, ReorgEnd.Checked D Δ (Env.hctx (Γ.kill Alpha) Ω)
      (Ω.endHardShrBorrows (Env.hctx (Γ.kill Alpha) Ω)) a →
    Env.DyingPromSafe_m333B D L Φ (Env.hctx (Γ.kill Alpha) Ω) a

end BorrowCheck.LLBCA

end
