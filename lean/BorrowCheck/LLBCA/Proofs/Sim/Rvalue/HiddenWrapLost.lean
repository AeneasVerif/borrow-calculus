module

public import BorrowCheck.LLBCA.Proofs.Sim.Environment.KitHiddenWrap
public import BorrowCheck.LLBCA.Proofs.Sim.Environment.SimKitHTransports

@[expose] public section

namespace BorrowCheck.LLBCA

open BorrowCheck.BC (LftCtx)

/-! # The kit conjuncts at a hidden wrap, without the header-relative dead forms

`reports/bc3-w1-ki-c.md` (KI-c), `reports/bc3-w2-r2b.md`. Rv-SharedBorrow-Borrow and
Rv-SharedBorrow-Loan wrap the value read at `π` in a hidden shared loan. The old header-relative
kit transport needed the forms of the dead mutable borrows losing their (folded) BC header
(`hlost`, residue R-HWRAP-DF, FALSE at its use; deleted with that kit in R2c). Under E2
(`reports/bc3-hcs-design-v17.md` R27.20–R27.27) the producers' `sim_inv` reads only
`pmb_anchors_hidden` and `phi_fold_exists` from the kit (`Env.SimKitB`), and neither needs
`hlost`. -/

/-- **The conjuncts `Env.SimKitB` at Rv-SharedBorrow-Borrow / Rv-SharedBorrow-Loan**: the value
    read at `π` is wrapped in place in a hidden shared loan, and a leaf without hidden lifetimes is
    pushed. -/
theorem Env.SimKitB.hiddenWrapPush {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx} {Ω₀ Ω₁ : Env}
    (ℓ : LoanId) (α : Option Lifetime) {π : Path} {v_a u : Value} (hk : Env.SimKitB D Δ Γ Ω₀)
    (hr : EnvRead Ω₀ π v_a) (hw : EnvWrite Ω₀ π (hwrap ℓ α v_a) Ω₁)
    (hH : ∀ a, a ∈ (Env.consAnon u Ω₁).hidden ↔ a ∈ Ω₀.hidden)
    (hA : ∀ p, p ∈ (Env.consAnon u Ω₁).anchors ↔ p ∈ Ω₀.anchors)
    (hleaf : ∀ e, u.childAt e = none)
    (hupmb : ∀ ℓ α₀ β τ_p_0 τ_p τ_c c, u ≠ .pinnedMutBorrow ℓ α₀ β τ_p_0 τ_p τ_c c)
    (huphi : ∀ T n cons hdr τs vs ηs ζ, u ≠ .adt T n cons hdr τs vs ηs ζ true) :
    Env.SimKitB D Δ Γ (Env.consAnon u Ω₁) := by
  have hK : Env.hctx Γ (Env.consAnon u Ω₁) = Env.hctx Γ Ω₀ :=
    Env.hctx_congr hH hA (by cases hw with | base _ _ hΩ => simp [hΩ])
  obtain ⟨b₀, r, -, hb, -, -⟩ := hw.binding_cases
  have hrr : Read r π.projs v_a := by
    obtain ⟨b', v', hb'', hrd⟩ := EnvRead.iff_bindings.mp hr
    rw [hb] at hb''
    cases hb''
    exact hrd
  have hmem : (b₀, r) ∈ Ω₀.bindings := List.mem_of_getElem? hb
  have hpfe := Env.phiFoldExists_iff_in.mp hk.phiFoldExists
  have hpmb := Env.pmbAnchorsHidden_iff_in.mp hk.pmbAnchorsHidden
  refine Env.SimKitB.of_parts ?_ ?_
  · exact (hpfe.envWrite hw (((hpfe _ _ hmem).read hrr).wrap (hwrap_wrapOf ℓ α)
      fun _ _ _ _ _ _ _ _ he => by cases he)).consAnon (.of_leaf hleaf huphi)
  · rw [hK]
    exact (Env.PmbAnchorsHiddenIn.envWrite hpmb hw hr
      (((hpmb _ _ hmem).read hrr).wrap (hwrap_wrapOf ℓ α) fun _ _ _ _ _ _ _ h => by cases h)
      (fun _ hd => by simpa [Value.AnchorsDead] using hd)).consAnon (.of_leafNode hleaf hupmb)

end BorrowCheck.LLBCA

end
