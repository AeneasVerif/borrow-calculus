module

public import BorrowCheck.LLBCA.Proofs.Sim.Environment.SimKitPhi
public import BorrowCheck.LLBCA.Proofs.Sim.Reorg.PmbAnchorsHiddenG7
public import BorrowCheck.LLBCA.Proofs.Sim.Environment.SimKitHTransports

@[expose] public section

namespace BorrowCheck.LLBCA

open BorrowCheck.BC (LftCtx)

/-! # The invariant kit across a retargeting (Reorg-Subtype) (proof layer)

`reports/bc3-hcs-design-v17.md` R27.13, R27.16; `reports/bc3-w2-ki-reorg.md`. Proof-only.

* `phi_fold_exists` across a retargeting: `Env.PhiFoldExists.of_retarget` (`Subtype.phiOk`).
* `pmb_anchors_hidden`: `Env.PmbAnchorsHidden.of_retarget` (`PmbAnchorsHiddenG7.lean`).
* No dead forms: the producer's `sim_inv` takes the conjuncts above (`Env.SimKitB`) and the E2
  family from its kit. The former residue R-DF-RT (the old header-relative dead forms across a
  retargeting, FALSE as stated) had no other consumer and is deleted (`reports/bc3-w2-r2b.md`). -/

/-- **`phi_fold_exists` across a retargeting**: every binding of the target is an LLBCα subtype
    of the binding of the source (`Subtype.phiOk`). -/
theorem Env.PhiFoldExists.of_retarget {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : BC.LftCtx}
    {Ω Ω' : Env} (h : Env.PhiFoldExists Ω)
    (hfa : List.Forall₂ (BindingRetargets D Δ Γ Ω) Ω.bindings Ω'.bindings) :
    Env.PhiFoldExists Ω' := by
  refine Env.phiFoldExists_iff.mpr fun b v' hm => ?_
  obtain ⟨⟨b₀, v⟩, hm₀, hret⟩ := forall₂_exists_left_of_mem hfa hm
  exact (hret.2.2.1.phiOk (Env.phiFoldExists_iff.mp h b₀ v hm₀).phiOk).phiFoldExists

/-- **The kit conjuncts `pmb_anchors_hidden`, `phi_fold_exists` across a retargeting.** -/
theorem Env.SimKitB.of_retarget {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : BC.LftCtx} {Ω Ω' : Env}
    (hk : Env.SimKitB D Δ Γ Ω) (hW : Env.hctx Γ Ω' = Env.hctx Γ Ω)
    (hfa : List.Forall₂ (BindingRetargets D Δ Γ Ω) Ω.bindings Ω'.bindings) :
    Env.SimKitB D Δ Γ Ω' :=
  ⟨hk.pmbAnchorsHidden.of_retarget hW hfa,
    Env.PhiFoldExists.of_retarget hk.phiFoldExists hfa⟩

end BorrowCheck.LLBCA

end
