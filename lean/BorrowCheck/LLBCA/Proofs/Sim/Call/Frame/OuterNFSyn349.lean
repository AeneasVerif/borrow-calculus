module

public import BorrowCheck.LLBCA.Proofs.Sim.Call.Frame.SlotSafeBase328

@[expose] public section

/-! # The stored clause `outer_nf_syn` gives B8's walk-start slot fact (round m352A)

Port of §3 / §7 of `Tests/M349IDropScratch.lean` (investigator m349I, `reports/bc3-wI-m349.md`
cp. 4, 6, 7; kernel-checked there and re-run by attacker m351C, `reports/bc3-wC-m351.md`). The
stored clause `Env.OuterNFSyn_m349I` (field `Env.SimInvariant.outerNFSyn`) gives the slot fact of
OSC-2, `Env.OuterSlotSafeL_m328B`, with no hypothesis (`Env.OuterNFSyn_m349I.outerSlotSafe'`): in its
class (neither frozen nor hidden) the chain disjunct is impossible
(`Value.InsideFoldedHidingChainAlong.hidden_m349I`), and `Value.SlotSafe_m310B` holds off the spine
and in activated content. B8 (`reorganization_endLifetimes_caller_framed_of`) reads it through
`Env.SimInvariant.outerSlotSafe_m352A`; the former row part `Env.EndSlotSafeRow_m328B` is deleted.

Low in the import graph (below `MetadataChoice.lean`, which is itself below the call-time pass
files): the pass-side half of C2-FD is in `Environment/HidDrop349.lean`. Proof-only. -/

namespace BorrowCheck.LLBCA

variable {D : BC.DeclCtx}

/-- A chain-landed subject's lifetime is hidden (its fold's `ηs` are hidden lifetimes of `Ω`; a
    non-hidden lifetime has an empty chain). -/
theorem Value.InsideFoldedHidingChainAlong.hidden_m349I {Ω : Env} {i : Nat} {b : BC.Binder}
    {root : Value} {P : PathElems} {a : Lifetime} (hb : Ω.bindings[i]? = some (b, root))
    (h : root.InsideFoldedHidingChainAlong Ω P a) : a ∈ Ω.hidden := by
  by_contra hna
  obtain ⟨Q, e, S, Tau, n, αs, τs, υs, ηs, ζ, φ, -, hr, hm⟩ := h
  rcases hm with hm | ⟨η, -, hη⟩
  · have hl : Ω.lookup i = some root := by simp [Env.lookup, hb]
    exact hna (Env.mem_hidden_of_lookup hl a (hr.hidden_subset a (by simp [Value.hidden, hm])))
  · rw [Env.chain_eq_empty_of_not_hidden hna] at hη
    exact absurd hη (Finset.notMem_empty η)

/-- A read hard loan / soft node is a landing subject at its path. -/
theorem Value.landSubjectAt_of_node_m349I {root n : Value} {P : PathElems} {a : Lifetime}
    (hr : Read root P n) (hn : n.HardLoanAt [] a ∨ n.SoftNode a) : root.LandSubjectAt P a := by
  rcases hn with ((⟨vis, ℓ, α, τ_f, τs, h⟩ | ⟨α, v, τ_f, τs, h⟩) |
      ⟨ℓ, α₀, α, τ_p, v_c, vis, β₀, β, τ_f, τs, h, ha⟩) | hs
  · cases Read.det h (.base rfl rfl)
    exact .inl (.inl (.inl ⟨vis, ℓ, α, τ_f, τs, hr⟩))
  · cases Read.det h (.base rfl rfl)
    exact .inl (.inl (.inr ⟨α, v, τ_f, τs, hr⟩))
  · cases Read.det h (.base rfl rfl)
    exact .inl (.inr ⟨ℓ, α₀, α, τ_p, v_c, vis, β₀, β, τ_f, τs, hr, ha⟩)
  · exact .inr (Value.softLoanAt_iff.mpr ⟨n, hr, hs⟩)

/-- The clause gives `SlotSafe` at every non-chain-landed outer subject of a non-frozen lifetime
    (`Value.SlotSafe_m310B` is vacuous off spine). -/
theorem Env.OuterNFSyn_m349I.slotSafe {Γ : BC.LftCtx} {Ω : Env} (h : Env.OuterNFSyn_m349I Γ Ω)
    {i : Nat} {x : String} {root : Value} {P : PathElems} {a : Lifetime}
    (hi : Ω.curFrame.bindings.length ≤ i) (hb : Ω.bindings[i]? = some (.named x, root))
    (hsub : root.LandSubjectAt P a) (hf : a ∉ Γ.frozen)
    (hnc : ¬ root.InsideFoldedHidingChainAlong Ω P a) : root.SlotSafe_m310B D P := by
  rcases h i x root P a hi hb (.inl ⟨hsub, hf⟩) with h1 | h4
  · exact Value.SlotSafe_m310B.of_offSpine h1
  · exact absurd h4 hnc

/-- **The stored clause gives `Env.OuterSlotSafeL_m328B`** whenever the subject's node reads as a
    landing subject at its path: in its class (not frozen, not hidden) the chain case is
    impossible. -/
theorem Env.OuterNFSyn_m349I.outerSlotSafe {Γ : BC.LftCtx} {Ω : Env}
    (h : Env.OuterNFSyn_m349I Γ Ω)
    (hsubj : ∀ (root : Value) (P : PathElems) (n : Value) (a : Lifetime), Read root P n →
      (n.HardLoanAt [] a ∨ n.SoftNode a) → root.LandSubjectAt P a) :
    Env.OuterSlotSafeL_m328B D Γ Ω := by
  intro i x root P n a hi hb hr hn hf hh
  rcases h i x root P a hi hb (.inl ⟨hsubj root P n a hr hn, hf⟩) with h1 | h4
  · exact Value.SlotSafe_m310B.of_offSpine h1
  · exact absurd (h4.hidden_m349I hb) hh

/-- **B8's walk-start slot fact from the stored clause, unconditionally.** -/
theorem Env.OuterNFSyn_m349I.outerSlotSafe' {Γ : BC.LftCtx} {Ω : Env}
    (h : Env.OuterNFSyn_m349I Γ Ω) : Env.OuterSlotSafeL_m328B D Γ Ω :=
  h.outerSlotSafe fun _ _ _ _ hr hn => Value.landSubjectAt_of_node_m349I hr hn

/-- **`outer_nf_syn` at an environment whose every read node is `⊥`** (round m352A; e.g. the
    wrapper's initial environment `x ↦ ⊥(u32)`): there is no landing subject at all. -/
theorem Env.OuterNFSyn_m349I.of_allBot {Γ : BC.LftCtx} {Ω : Env}
    (h : ∀ {π : Path} {v : Value}, EnvRead Ω π v → ∃ τ, v = .bot none τ) :
    Env.OuterNFSyn_m349I Γ Ω := by
  intro i x root P a _ hb hsub
  have hr : ∀ {n : Value}, Read root P n → ∃ τ, n = .bot none τ := fun hrn =>
    h (π := ⟨i, P⟩) (.base (by simp [Env.lookup, hb]) hrn)
  exfalso
  rcases hsub with ⟨hsub, -⟩ | ⟨⟨_, _, _, _, _, _, _, _, _, hn, -⟩, -, -⟩
  swap
  · obtain ⟨_, he⟩ := hr hn
    cases he
  rcases hsub with ((⟨_, _, _, _, _, hn⟩ | ⟨_, _, _, _, hn⟩) |
      ⟨_, _, _, _, _, _, _, _, _, _, hn, -⟩) | (⟨_, _, _, _, _, _, _, _, _, hn⟩ |
      ⟨_, _, _, _, _, _, _, hn⟩)
  · obtain ⟨_, he⟩ := hr hn
    cases he
  · obtain ⟨_, he⟩ := hr hn
    cases he
  · obtain ⟨_, he⟩ := hr hn
    cases he
  · obtain ⟨_, he⟩ := hr hn
    cases he
  · obtain ⟨_, he⟩ := hr hn
    cases he

/-- **The slot fact of OSC-2 at a `sim_inv` state** (round m352A): from the field
    `Env.SimInvariant.outerNFSyn` (`outer_nf_syn`). Read by B8 at the End's entry, in place of the
    deleted row part `Env.EndSlotSafeRow_m328B`. -/
theorem Env.SimInvariant.outerSlotSafe_m352A {Δ : TyVarCtx} {Γ : BC.LftCtx} {Ω : Env}
    (hinv : Env.SimInvariant D Δ Γ [] Ω) : Env.OuterSlotSafeL_m328B D Γ Ω :=
  Env.OuterNFSyn_m349I.outerSlotSafe' (by simpa only [Env.consAnonList_nil] using hinv.outerNFSyn)

end BorrowCheck.LLBCA

end
