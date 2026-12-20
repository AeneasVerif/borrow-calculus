module

public import BorrowCheck.LLBCA.Proofs.Sim.Call.Frame.SynCurDefs537

@[expose] public section

/-! # The caller's own frame off the folded spine across a call: the loan subjects (round m537A)

Proof-only (`reports/bc3-wA-m537.md`, R-COV P1; the loan twin of round m443A's
`Call.CallerMbSyn_m443A`, `reports/bc3-wI-m532.md` cp. 2). The per-depth syntactic carry of a
callee body (`Env.SynCarry_m372B`) carries `outer_nf_syn` at any frozen set `G` below the caller's
live set, in particular in the caller's own frame (depth `1` of the body). Read at a named binding
of the caller's frame after the call, it is the per-binding fact `Call.CallerNfSyn_m537`: a subject
of `outer_nf_syn` (`Value.SubjA_m402A`) whose lifetime is not in `G` is off the binding's folded
spine or inside a folded value hiding its chain. Its entry needs the lifetimes of the caller's live
set outside `G` to be the lifetime of no subject of the caller's environment
(`Env.AvoidsLandB_m537`, kept by the evaluation of the arguments). The kit is
`Call/Frame/NfSynKit537.lean`.
-/

namespace BorrowCheck.LLBCA

/-- Proof-only (round m537A): no subject of `outer_nf_syn` of `v` has the lifetime `a`. -/
def Value.AvoidsLand_m537 (a : Lifetime) (v : Value) : Prop :=
  ∀ P, ¬ v.SubjA_m402A P a

/-- Proof-only (round m537A): every binding of `Ω` avoids the subject lifetime `a`. -/
def Env.AvoidsLandB_m537 (a : Lifetime) (Ω : Env) : Prop :=
  ∀ b ∈ Ω.bindings, b.2.AvoidsLand_m537 a

end BorrowCheck.LLBCA

namespace BorrowCheck.LLBCA.Call

/-- Proof-only (round m537A, `reports/bc3-wA-m537.md`): **the caller's own frame off the folded
    spine after a call, for the loan subjects** — at a named binding `u` of the caller's frame after
    a call made in `Γ` from `Ω` (reaching `Ω'`), for every set `G` of the caller's live lifetimes
    whose rest `Γ.live \ G` is the lifetime of no subject of `Ω`: a subject of `outer_nf_syn` of `u`
    whose lifetime is not in `G` is off `u`'s folded spine or inside a folded value hiding its chain
    in `Ω'`. Read by Eval-CallPtr at `G = Γ.live` (the CallPtr's `γ` is the rest): at the
    `End {γ}`'s entry the landing sites of the dying lifetime at the caller's relevant roots are
    off the folded spines (`ReorgEnd.PinIfHard_m447A`'s NF conjunct). -/
def CallerNfSyn_m537 (Γ : BC.LftCtx) (Ω Ω' : Env) (u : Value) : Prop :=
  ∀ G : Finset Lifetime, G ⊆ Γ.live → (∀ a ∈ Γ.live \ G, Ω.AvoidsLandB_m537 a) →
    (∀ p ∈ Ω.anchors, p.1 ∉ Γ.live \ G) →
    Value.SynV_m537 Value.SubjA_m402A (fun a => a ∉ G ∧ a ∉ Ω'.reach G) Ω' u

end BorrowCheck.LLBCA.Call

end
