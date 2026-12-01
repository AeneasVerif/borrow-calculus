module

public import BorrowCheck.LLBCA.Proofs.Sim.Call.Frame.OuterNFSyn349
public import BorrowCheck.LLBCA.Proofs.Sim.Call.Frame.MembersUnexposed
public import BorrowCheck.LLBCA.Proofs.Sim.Call.Frame.CallerLandedCarry

@[expose] public section

/-! # The last two rows of the former residue `Env.P3DTransportOpen`, from `outer_nf_syn` (round m430A)

Port of investigator m427I's kernel-checked scratches (`reports/bc3-wI-m427.md` cp. 1–2,
`Tests/M427I{PromSafe,Gap}Scratch.lean` of tree `w4`). The stored clause `outer_nf_syn` (V1 form,
`Env.OuterNFSyn_m349I`) gives both facts the two last rows owed:

- the promise-slot fact at an End's entry, `Env.DyingPromSafe_m333B` (former row
  `outerSlotRobust`): a give-back slot of a dying lifetime (neither frozen nor hidden) or a cyclic
  mutable loan in an outer frame is off the root's folded spine (the chain disjunct needs a hidden
  lifetime), while an exposed borrow is on it, so `Value.PromSlotSafe_m333B` is vacuous
  (`Env.SimInvariant.endPromSafe_m427I`, read by B8);
- the caller's landing gap at the return, `Env.RestoreLandedGap_m21w3` (the only use of the former
  row `callBodyLandedRes_m130I`): it follows from `outer_nf_syn` at the popped state
  (`Env.OuterNFSyn_m349I.restoreLandedGap_m427I`, read by `Call/ExecutionStep.lean`).

Proof-only. Imported by `Framing/Refinement/MetadataChoice.lean`. -/

namespace BorrowCheck.LLBCA

variable {D : BC.DeclCtx}

/-- `outOffset (k + 1)` is at least the current frame's length. -/
theorem Env.curLen_le_outOffset_m427I {k : Nat} {Ω : Env} :
    Ω.curFrame.bindings.length ≤ Call.Env.outOffset (k + 1) Ω := by
  simp only [Call.Env.outOffset]
  exact Nat.le_add_right _ _

/-- A give-back slot of `(Γ.kill Alpha)^Ω` read at `P` of an outer named binding is off the root's
    folded spine, under `outer_nf_syn` and closed cycles (the twin of
    `Env.OuterSlotSafeL_m328B`'s off-spine case). -/
theorem Env.gbSlot_offSpine_m427I {Γ : BC.LftCtx} {Alpha : Finset Lifetime} {Ω : Env}
    (hnf : Env.OuterNFSyn_m349I Γ Ω) (hgroup : BC.NoOutliveFrozen Γ Alpha)
    (hcc : Ω.ClosedCycles) {i : Nat} {x : String} {root n : Value} {P : PathElems}
    (hi : Ω.curFrame.bindings.length ≤ i) (hb : Ω.bindings[i]? = some (.named x, root))
    (hr : Read root P n) (hn : n.GbSlot_m328B (Env.hctx (Γ.kill Alpha) Ω)) :
    ¬ root.FoldedSpineAlong P := by
  have hdead : ∀ a, a ∉ (Env.hctx (Γ.kill Alpha) Ω).live → a ∉ Γ.frozen ∧ a ∉ Ω.hidden :=
    fun a ha => ⟨fun hf => ha ((Env.hctx_live_mem_iff _ _ a).2 (.inl (hgroup a hf))),
      fun hh => ha ((Env.hctx_live_mem_iff _ _ a).2 (.inr hh))⟩
  have hsubj : ∀ a, root.LandSubjectAt P a → a ∉ Γ.frozen → a ∉ Ω.hidden →
      ¬ root.FoldedSpineAlong P := fun a hs hf hh => by
    rcases hnf i x root P a hi hb (.inl hs) hf with h1 | h4
    · exact h1
    · exact absurd (h4.hidden_m349I hb) hh
  cases n with
  | mutLoan vis ℓ α₀ α τ_f τs =>
      exact hsubj α₀ (.inl (.inl (.inl ⟨vis, ℓ, α, τ_f, τs, hr⟩))) (hdead α₀ hn).1 (hdead α₀ hn).2
  | virtualMutLoan α₀ α v τ_f τs =>
      exact hsubj α₀ (.inl (.inl (.inr ⟨α, v, τ_f, τs, hr⟩))) (hdead α₀ hn).1 (hdead α₀ hn).2
  | resLoan res ℓ α₀ α τ_p v_c vis β₀ β τ_f τs =>
      cases res with
      | true =>
          rcases hn with hn | hn
          · exact hsubj α₀ (.inl (.inr ⟨ℓ, α₀, α, τ_p, v_c, vis, β₀, β, τ_f, τs, hr, .inl rfl⟩))
              (hdead α₀ hn).1 (hdead α₀ hn).2
          · exact hsubj β₀ (.inl (.inr ⟨ℓ, α₀, α, τ_p, v_c, vis, β₀, β, τ_f, τs, hr, .inr rfl⟩))
              (hdead β₀ hn).1 (hdead β₀ hn).2
      | false =>
          exact hsubj α₀ (.inr (.inl ⟨ℓ, α, τ_p, v_c, vis, β₀, β, τ_f, τs, hr⟩))
            (hdead α₀ hn).1 (hdead α₀ hn).2
  | cyclicResLoan vis ℓ Α_c β₀ β τ_f τs v_c =>
      exact hsubj β₀ (.inr (.inr ⟨vis, ℓ, Α_c, β, τ_f, τs, v_c, hr⟩)) (hdead β₀ hn).1
        (hdead β₀ hn).2
  | cyclicMutLoan => exact hcc.cml_offSpine_m210C hb hr
  | _ => exact hn.elim

/-- **The promise-slot fact at an End's entry from `outer_nf_syn`**, at ANY tracked family `L Φ`
    (B8 asks it at `(H₀, Γ.frozen)`): the slot `n` at `Y` in the content `w` of the exposed borrow
    at `S` is read at `S ++ deref :: Y` of the root, which is on the root's folded spine
    (`ExposedMB` gives the spine to `S`, the premise of `PromSlotSafe` gives `w`'s spine along
    `Y`), contradicting `Env.gbSlot_offSpine_m427I`. -/
theorem Env.OuterNFSyn_m349I.dyingPromSafe_m427I {Γ : BC.LftCtx} {Alpha : Finset Lifetime}
    {Ω : Env} (hnf : Env.OuterNFSyn_m349I Γ Ω) (hgroup : BC.NoOutliveFrozen Γ Alpha)
    (hcc : Ω.ClosedCycles) (L Φ : Nat → Finset Lifetime) :
    Env.DyingPromSafe_m333B D L Φ (Env.hctx (Γ.kill Alpha) Ω) Ω := by
  intro k i x root S ℓ α₀ α τ_p_0 τ_p w Y n hi hb hrS _ hexp hrY hn hspY _ _
  exfalso
  have hrP : Read root (S ++ .deref :: Y) n := hrS.append (.derefMutBorrow rfl rfl hrY)
  refine Env.gbSlot_offSpine_m427I hnf hgroup hcc (le_trans Env.curLen_le_outOffset_m427I hi)
    hb hrP hn ?_
  exact (Value.FoldedSpineAlong.append_iff_tuD hrS).mpr ⟨hexp.1, hspY⟩

/-- **The promise-slot fact at an End's entry** (B8's reader; the statement of the former row
    `Env.P3DTransportOpen.outerSlotRobust` / `Env.EndPromSafeRow_m333B`, and of its former
    projection `Env.endPromSafe_m333B`), from the stored conjuncts `outer_nf_syn` and
    `closed_cycles`. -/
theorem Env.SimInvariant.endPromSafe_m427I {Δ : TyVarCtx} {Γ : BC.LftCtx}
    {Alpha : Finset Lifetime} {Ω : Env}
    (hinv : Env.SimInvariant D Δ Γ [] Ω) (hgroup : BC.NoOutliveFrozen Γ Alpha) :
    Env.DyingPromSafe_m333B D (fun _ => Ω.hidden.toFinset) (fun _ => Γ.frozen)
      (Env.hctx (Γ.kill Alpha) Ω) Ω :=
  Env.OuterNFSyn_m349I.dyingPromSafe_m427I
    (by simpa only [Env.consAnonList_nil] using hinv.outerNFSyn) hgroup
    (by simpa only [Env.consAnonList_nil] using hinv.closedCycles) _ _

/-- A landing subject of the content `w` of a mutable borrow read at `S` is a landing subject of
    the root at `S ++ deref :: Y`. -/
theorem Value.landSubject_mb_m427I {root w : Value} {S Y : PathElems} {ℓ : LoanId}
    {α₀ : Lifetime} {α : Option Lifetime} {τ_p_0 τ_p : BC.Ty} {a : Lifetime}
    (hr : Read root S (.mutBorrow ℓ α₀ α τ_p_0 τ_p w)) (hs : w.LandSubjectAt Y a) :
    root.LandSubjectAt (S ++ .deref :: Y) a := by
  have hR : ∀ {n : Value}, Read w Y n → Read root (S ++ .deref :: Y) n :=
    fun hn => hr.append (.derefMutBorrow rfl rfl hn)
  rcases hs with ((⟨vis, ℓ', α', τ_f, τs, hn⟩ | ⟨α', v, τ_f, τs, hn⟩) |
      ⟨ℓ', α₀', α', τ_p', v_c, vis, β₀, β, τ_f, τs, hn, ha⟩) |
      (⟨ℓ', α', τ_p', v_c, vis, β₀, β, τ_f, τs, hn⟩ | ⟨vis, ℓ', Α_c, β, τ_f, τs, v_c, hn⟩)
  · exact .inl (.inl (.inl ⟨vis, ℓ', α', τ_f, τs, hR hn⟩))
  · exact .inl (.inl (.inr ⟨α', v, τ_f, τs, hR hn⟩))
  · exact .inl (.inr ⟨ℓ', α₀', α', τ_p', v_c, vis, β₀, β, τ_f, τs, hR hn, ha⟩)
  · exact .inr (.inl ⟨ℓ', α', τ_p', v_c, vis, β₀, β, τ_f, τs, hR hn⟩)
  · exact .inr (.inr ⟨vis, ℓ', Α_c, β, τ_f, τs, v_c, hR hn⟩)

/-- **`outer_nf_syn` gives the caller's landing gap**, at every tracked set `L` and the frozen set
    `Γ.frozen` (the clause's own exemption): the landing half is the clause's off-spine / chain
    disjunct of `LandedAt`; the promise half is off the root's spine, hence off `w`'s spine
    (`ExposedMB` gives the spine to `S`), or the chain disjunct, which is `PromiseLanded`'s fifth
    disjunct. Replaces the former row `Env.P3DTransportOpen.callBodyLandedRes_m130I` at its only
    use (the return in `Call/ExecutionStep.lean`). -/
theorem Env.OuterNFSyn_m349I.restoreLandedGap_m427I {Γ : BC.LftCtx} {X : Env}
    (hnf : Env.OuterNFSyn_m349I Γ X) (L : Finset Lifetime) :
    Env.RestoreLandedGap_m21w3 D L Γ.frozen X := by
  refine ⟨fun i x root P α₀ hb hi hs hF => ?_,
    fun i x root S ℓ α₀ α τ_p_0 τ_p w Y a hb hi hr _ hexp hs ha => ?_⟩
  · rcases hnf i x root P α₀ hi hb (.inl hs) hF with h1 | h4
    · exact .inl h1
    · exact .inr (.inr (.inr h4))
  · rcases hnf i x root (S ++ .deref :: Y) a hi hb (.inl (Value.landSubject_mb_m427I hr hs))
        ha with h1 | h4
    · exact .inr (.inl fun hw =>
        h1 ((Value.FoldedSpineAlong.append_iff_tuD hr).mpr ⟨hexp.1, hw⟩))
    · exact .inr (.inr (.inr (.inr h4)))

end BorrowCheck.LLBCA

end
