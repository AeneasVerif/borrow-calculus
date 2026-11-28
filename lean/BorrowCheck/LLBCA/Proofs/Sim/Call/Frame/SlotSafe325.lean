module

public import BorrowCheck.LLBCA.Proofs.Sim.Call.Frame.TrackedNotExposed
public import BorrowCheck.LLBCA.Proofs.Sim.Call.Frame.SoftSlotsRun284
public import BorrowCheck.LLBCA.Proofs.Sim.Call.Frame.TrackedFreeEnd312
public import BorrowCheck.LLBCA.Proofs.Sim.Call.Frame.TrackedCrossPromiseKit
public import BorrowCheck.LLBCA.Proofs.Sim.Call.Frame.HolderLink288

/-!
# The slot fact of OSC-2 and the row-free users of `outerSlotRobust` (round m325B)

`reports/bc3-wB-m310.md` cp. 3 (design, scratch `Tests/M310BSlotSafeScratch.lean`) and
`reports/bc3-wC-m313.md` (D1, C1, the body-carry verdict), moved into the build:

* `Value.SlotSafe_m310B D root W` (round m328B: moved to `SlotSafeDef328.lean`, with `.arrival`):
  the slot at `W` is off the folded spines, or in activated content, or not deep below `⊥`, or
  cut (`Value.SlotCut_m288I`). It is a property of the ROOT value alone.
* `Env.OuterSlotSafe_m310B D Γ Ω`: every hard loan of a named binding outside the current frame
  whose lifetime is neither frozen nor hidden (the slots a callee End kills) is safe.
  `.of_live_frozen` (D1, m313C: vacuous at a call body's entry), `.of_outFrames` (any step keeping
  the outer roots and not growing the class), `.slot` (the users' premise at a dying slot).
* Round m328B: the six row-free twins of round m325B (`slotWriteS_m310B` / `_m325B`) are deleted:
  the users themselves now take the slot premise `Env.SlotSafeAt_m328B` instead of the row
  (`Value.BelowBotD.arrivalT_m328B`, `GiveBackLanding.lean`), and the End run carries it
  (`Env.DyingOuterSafe_m328B`, `Env.EndRunSafe_m328B`). Proof-only.
-/

@[expose] public section

namespace BorrowCheck.LLBCA

variable {D : BC.DeclCtx} {Δ : TyVarCtx}

/-- No folded spine crosses a `.bot` step (`Value.FoldedSpineAlong.var_bot_not_mem`). -/
theorem Value.not_foldedSpineAlong_bot_m310B (root : Value) (A B : PathElems) :
    ¬ root.FoldedSpineAlong (A ++ .bot :: B) := fun h =>
  h.var_bot_not_mem.2 (by simp)

/-- **A slot below a DEAD-RIGHT-F'd borrow is safe** (any `.bot` step on its path): the slots the
    reveal's run moves (KD5, KD7, KD8, KD9H). -/
theorem Value.SlotSafe_m310B.of_bot {root : Value} {A B : PathElems} :
    root.SlotSafe_m310B D (A ++ .bot :: B) :=
  .of_offSpine (Value.not_foldedSpineAlong_bot_m310B root A B)

/-- Proof-only (round m310B): **the slot fact of OSC-2**: every hard loan of a named binding
    outside the current frame whose lifetime is neither frozen nor hidden is a safe slot.
    `reports/bc3-wC-m313.md`: FALSE as a stored conjunct before C1 (crate KD9H, right after the
    reveal); to be carried per depth as a body carry, not stored. -/
def Env.OuterSlotSafe_m310B (D : BC.DeclCtx) (Γ : BC.LftCtx) (Ω : Env) : Prop :=
  ∀ (x : String) (root : Value) (W : PathElems) (a : Lifetime),
    (BC.Binder.named x, root) ∈ Ω.outFrames.bindings → root.HardLoanAt W a →
    a ∉ Γ.frozen → a ∉ Ω.hidden → root.SlotSafe_m310B D W

/-- A hard loan's lifetime is a hard initial lifetime of the node read there (m313C). -/
theorem Value.HardLoanAt.mem_hardInitLfts_m313C {root : Value} {W : PathElems} {a : Lifetime}
    (h : root.HardLoanAt W a) : ∃ u, Read root W u ∧ a ∈ u.hardInitLfts := by
  rcases h with (⟨vis, ℓ, α, τ_f, τs, hr⟩ | ⟨α, v, τ_f, τs, hr⟩) |
      ⟨ℓ, α₀, α, τ_p, v_c, vis, β₀, β, τ_f, τs, hr, ha⟩
  · exact ⟨_, hr, by simp [Value.hardInitLfts]⟩
  · exact ⟨_, hr, by simp [Value.hardInitLfts]⟩
  · refine ⟨_, hr, ?_⟩
    simp only [Value.hardInitLfts, if_true, Finset.mem_insert, Finset.mem_singleton]
    exact ha

/-- **(D1) The slot fact is vacuous when every live lifetime is frozen** — the state right after
    `freeze_all` (Eval-Call), m313C: every hard initial lifetime of a node is live in
    `Γ ∪ hidden(Ω)` (`Env.AllValidLifetimes`), hence frozen or hidden. -/
theorem Env.OuterSlotSafe_m310B.of_live_frozen {Γ : BC.LftCtx} {Ω : Env}
    (hal : Env.AllValidLifetimes Γ Ω) (hfr : Γ.live ⊆ Γ.frozen) :
    Env.OuterSlotSafe_m310B D Γ Ω := by
  intro x root W a hmem hl hfz hh
  obtain ⟨u, hr, ha⟩ := hl.mem_hardInitLfts_m313C
  have hroot := hal _ (Env.mem_bindings_of_mem_outFrames hmem)
  have hu' := Value.AllValidLifetimes.read hroot hr
  rcases (BC.LftCtx.extend_nil_live Γ Ω.hidden a).1
      (BC.LftLive.hctx_iff.mp (hu'.hardInitLfts_live a ha)) with hl' | hl'
  · exact absurd (hfr hl') hfz
  · exact absurd hl' hh

/-- **The slot fact across a step keeping the outer roots** (a current-frame step), when the class
    does not grow: no lifetime leaves the frozen set or becomes unhidden. The fact is a property of
    the outer roots alone. -/
theorem Env.OuterSlotSafe_m310B.of_outFrames {Γ Γ' : BC.LftCtx} {Ω Ω' : Env}
    (h : Env.OuterSlotSafe_m310B D Γ Ω) (hout : Ω'.outFrames.bindings = Ω.outFrames.bindings)
    (hfr : Γ.frozen ⊆ Γ'.frozen) (hhid : ∀ a ∈ Ω.hidden, a ∈ Ω'.hidden) :
    Env.OuterSlotSafe_m310B D Γ' Ω' := fun x root W a hmem hl hfz hh =>
  h x root W a (hout ▸ hmem) hl (fun h' => hfz (hfr h')) (fun h' => hh (hhid a h'))

/-- **The slot fact across a step keeping the outer roots that reveals lifetimes** (the plain
    unfold of a reveal): the slots of the lifetimes it unhides (`hnew`) are the only new ones. -/
theorem Env.OuterSlotSafe_m310B.of_outFrames_reveal {Γ Γ' : BC.LftCtx} {Ω Ω' : Env}
    (h : Env.OuterSlotSafe_m310B D Γ Ω) (hout : Ω'.outFrames.bindings = Ω.outFrames.bindings)
    (hfr : Γ.frozen ⊆ Γ'.frozen)
    (hnew : ∀ (x : String) (root : Value) (W : PathElems) (a : Lifetime),
      (BC.Binder.named x, root) ∈ Ω.outFrames.bindings → root.HardLoanAt W a →
      a ∉ Γ'.frozen → a ∈ Ω.hidden → a ∉ Ω'.hidden → root.SlotSafe_m310B D W) :
    Env.OuterSlotSafe_m310B D Γ' Ω' := by
  intro x root W a hmem hl hfz hh
  rw [hout] at hmem
  by_cases ha : a ∈ Ω.hidden
  · exact hnew x root W a hmem hl hfz ha hh
  · exact h x root W a hmem hl (fun h' => hfz (hfr h')) ha

/-- **The slot fact gives the users' premise at a dying slot**: a give-back's slot in a named
    binding outside the current frame is a hard loan of the dying lifetime, neither frozen nor
    hidden. -/
theorem Env.OuterSlotSafe_m310B.slot {Γ : BC.LftCtx} {Ω : Env} {π_l : Path} {a : Lifetime}
    (h : Env.OuterSlotSafe_m310B D Γ Ω) (hout : Ω.curFrame.bindings.length ≤ π_l.pos)
    (hloan : ∀ x root, Ω.bindings[π_l.pos]? = some (.named x, root) →
      root.HardLoanAt π_l.projs a)
    (hfr : a ∉ Γ.frozen) (hhid : a ∉ Ω.hidden) :
    ∀ k x root, Call.Env.outOffset (k + 1) Ω ≤ π_l.pos →
      Ω.bindings[π_l.pos]? = some (.named x, root) → root.SlotSafe_m310B D π_l.projs := by
  intro _ x root _ hb
  refine h x root π_l.projs a ?_ (hloan x root hb) hfr hhid
  exact Env.mem_outFrames_bindings_iff_m151D.mpr ⟨π_l.pos, hout, hb⟩

end BorrowCheck.LLBCA

end
