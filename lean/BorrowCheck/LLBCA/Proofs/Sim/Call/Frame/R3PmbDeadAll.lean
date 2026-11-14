module

public import BorrowCheck.LLBCA.Proofs.Sim.Call.Frame.ContainerCover
public import BorrowCheck.LLBCA.Proofs.Sim.Reorg.PmbAnchorsHiddenReorgEnd
public import BorrowCheck.LLBCA.Proofs.Sim.Reorg.EndLifetimes.SharedBorrows.EndShrBorrowsReorg

/-!
# Dead fold anchors below every pinned mutable borrow, along the cleanup run

Proof-only (G-7, `reports/bc3-w1-r3.md` task 1). `Value.PmbDeadAll K v`
(`Call/Frame/ContainerCover.lean`) is `Value.PmbAnchorsHiddenG` at the trivial guard, i.e.
`Value.PmbAnchorsHidden K v` without "the initial lifetime of the pinned mutable borrow is live in
`K`". At the entry of an End it follows from `pmb_anchors_hidden` and valid lifetimes
(`Value.PmbAnchorsHidden.contentsHidden`); every single `ReorgEnd` step keeps it in the killed
context (`Env.PmbAnchorsHiddenGIn.reorgEndStep`, which is guard-generic). It excludes the pinned
anchored residue of the cover route (`Value.PmbDeadAll.not_pinnedAnchoredAt`), also below a pinned
borrow whose initial lifetime dies in the End.
-/

@[expose] public section

namespace BorrowCheck.LLBCA

variable {D : BC.DeclCtx}

/-- `Value.PmbDeadAll` at every binding of `Ω`, in the fixed context `K`. -/
def Env.PmbDeadAllIn (K : BC.LftCtx) (Ω : Env) : Prop :=
  Env.PmbAnchorsHiddenGIn (fun _ => True) K Ω

/-- **Every single `ReorgEnd` step keeps `Env.PmbDeadAllIn` in the killed context**:
    `Env.PmbAnchorsHiddenGIn.reorgEndStep` at the trivial guard. -/
theorem Env.PmbDeadAllIn.reorgEndStep {Δ : TyVarCtx} {Ξ Γ : BC.LftCtx} {Α : Finset Lifetime}
    {Ω Ω' : Env} (hK : ∀ x, x ∈ Ξ.live ↔ x ∈ (Env.hctx (Γ.killSet Α) Ω).live)
    (hwf : Env.HiddenWfEnd Γ Α Ω) (hstep : DirectReorgEnd D Δ Ξ Ω Ω')
    (hin : Env.PmbDeadAllIn (Env.hctx (Γ.killSet Α) Ω) Ω) :
    Env.PmbDeadAllIn (Env.hctx (Γ.killSet Α) Ω) Ω' :=
  Env.PmbAnchorsHiddenGIn.reorgEndStep hK hwf hstep hin

/-- **At the entry of an End**: `pmb_anchors_hidden` with valid lifetimes gives dead fold anchors
    below every pinned mutable borrow, in every context (the initial lifetime of every pinned
    borrow is valid, so the guard of `Env.PmbAnchorsHidden` always holds,
    `Env.PmbAnchorsHidden.contentsHidden`). -/
theorem Env.PmbDeadAllIn.of_pmbAnchorsHidden {Γ K : BC.LftCtx} {Ω : Env}
    (h : Env.PmbAnchorsHidden Γ Ω) (hval : Env.AllValidLifetimes Γ Ω) : Env.PmbDeadAllIn K Ω :=
  fun b v hm Q ℓ α₀ β τ_p_0 τ_p τ_c u hr _ =>
    (h.contentsHidden hval b v hm Q ℓ α₀ β τ_p_0 τ_p τ_c u hr).anchorsDead

/-- **The batch of hard shared borrows keeps `Env.PmbDeadAllIn`**: each step writes a leaf. -/
theorem Env.PmbDeadAllIn.shrEnvEnd {K Ξ : BC.LftCtx} {Ω Ω' : Env} (hs : ShrEnvEnd Ξ Ω Ω')
    (h : Env.PmbDeadAllIn K Ω) : Env.PmbDeadAllIn K Ω' := by
  induction hs with
  | refl => exact h
  | tail _ hlast ih =>
      cases hlast with
      | kill hr _ hw =>
          exact Env.PmbAnchorsHiddenGIn.envWrite ih hw hr
            (Value.PmbAnchorsHiddenG.of_leaf (by intros; simp) (fun e => by
              cases e with | var | deref | loan | cycle | bot | field _ | ifThenElse => rfl))
            (fun _ _ => trivial)

end BorrowCheck.LLBCA

end
