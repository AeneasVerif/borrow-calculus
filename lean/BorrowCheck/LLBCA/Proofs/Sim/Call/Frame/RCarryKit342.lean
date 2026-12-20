module

public import BorrowCheck.LLBCA.Proofs.Sim.Call.Frame.RCarry297
public import BorrowCheck.LLBCA.Proofs.Sim.Call.Frame.RevealPayload
public import BorrowCheck.LLBCA.Proofs.Sim.Call.Frame.RCarrySubst297

/-!
# Small combinators of the reach-tracked carry (round m342B, R5 of `reports/bc3-wI-m311.md`)

The interfaces `Call.PreparedReorgFrameResult` and `Call.OutcomeCarry` carry the reach-tracked
carry `Env.RCarry_m297A` for every family below their bound (`Env.RCarryB_m342`); these are its
combinators: from the premise-free carry of every family (`Env.RCarryB_m342.ofF_m342`), the steps
keeping the outer frames and the folds (`Env.RCarryF_m297A.of_folds_eq_m342`), composition along
the N half (`Env.RCarryB_m342.trans_m342`). Proof-only.
-/

@[expose] public section

namespace BorrowCheck.LLBCA

open BorrowCheck.BC (LftCtx)

variable {D : BC.DeclCtx} {Δ : TyVarCtx}

/-- Proof-only (round m342B): **the reach-tracked carry for every family below `B`**. -/
def Env.RCarryB_m342 (D : BC.DeclCtx) (Δ : TyVarCtx) (B : Finset Lifetime) (Ξ : LftCtx)
    (Ω : Env) (Ξ' : LftCtx) (Ω' : Env) : Prop :=
  ∀ L : Finset Lifetime, L ⊆ B → Env.RCarry_m297A D Δ L Ξ Ω Ξ' Ω'

theorem Env.RCarryB_m342.refl {B : Finset Lifetime} (Ξ : LftCtx) (Ω : Env) :
    Env.RCarryB_m342 D Δ B Ξ Ω Ξ Ω :=
  fun _ _ => Env.RCarry_m297A.refl Ξ Ω

/-- **The premise-free carry of every family** gives the carry below every bound. -/
theorem Env.RCarryB_m342.ofF_m342 {B : Finset Lifetime} {Ξ Ξ' : LftCtx} {Ω Ω' : Env}
    (h : ∀ L : Finset Lifetime, Env.RCarryF_m297A D Δ L Ξ Ω Ξ' Ω') :
    Env.RCarryB_m342 D Δ B Ξ Ω Ξ' Ω' :=
  fun L _ => (h L).toR

/-- A smaller bound. -/
theorem Env.RCarryB_m342.mono_m342 {B B' : Finset Lifetime} {Ξ Ξ' : LftCtx} {Ω Ω' : Env}
    (h : Env.RCarryB_m342 D Δ B Ξ Ω Ξ' Ω') (hB : B' ⊆ B) : Env.RCarryB_m342 D Δ B' Ξ Ω Ξ' Ω' :=
  fun L hL => h L (hL.trans hB)

/-- **Composition along the N half**. -/
theorem Env.RCarryB_m342.trans_m342 {B : Finset Lifetime} {Ξ Ξ₁ Ξ₂ : LftCtx} {Ω Ω₁ Ω₂ : Env}
    (h₁ : Env.RCarryB_m342 D Δ B Ξ Ω Ξ₁ Ω₁) (hN : Env.NCarryR_m262B D B Ω Ω₁)
    (h₂ : Env.RCarryB_m342 D Δ B Ξ₁ Ω₁ Ξ₂ Ω₂) : Env.RCarryB_m342 D Δ B Ξ Ω Ξ₂ Ω₂ :=
  fun L hL => (h₁ L hL).trans (hN.mono hL) (h₂ L hL)

/-- **A step keeping the frames below the current one and the folds** (as a set), in the same
    context. -/
theorem Env.RCarryF_m297A.of_folds_eq_m342 {L : Finset Lifetime} {Ξ : LftCtx} {Ω Ω' : Env}
    (hout : Ω'.outFrames = Ω.outFrames) (hf : ∀ f, f ∈ Ω'.folds ↔ f ∈ Ω.folds)
    (hu : Ω'.upConstraints = Ω.upConstraints := by rfl) :
    Env.RCarryF_m297A D Δ L Ξ Ω Ξ Ω' :=
  Env.RCarryF_m297A.of_outFrames hout
    (Call.Env.anchors_mem_of_folds fun f h => (hf f).mp h)
    (Call.Env.hidden_mem_of_folds fun f h => (hf f).mp h)
    (Env.hctx_le_of_anchors (Call.Env.hidden_mem_of_folds fun f h => (hf f).mp h)
      (Call.Env.anchors_mem_of_folds fun f h => (hf f).mpr h)
      (fun _ hc hsh hl hnh => .assum (Env.mem_hctx_constraints.mpr (.inr (.inr
        ⟨hu.symm ▸ hc, Call.Env.hidden_mem_of_folds (fun f h => (hf f).mpr h) _ hsh, hl,
          fun h => hnh (Call.Env.hidden_mem_of_folds (fun f h => (hf f).mp h) _ h)⟩)))))

/-- **A step keeping the frames below the current one, the hidden lifetimes and the anchor pairs**
    (as sets), in the same context. -/
theorem Env.RCarryF_m297A.of_hidAnc_m342 {L : Finset Lifetime} {Ξ : LftCtx} {Ω Ω' : Env}
    (hout : Ω'.outFrames = Ω.outFrames) (hh : ∀ a, a ∈ Ω'.hidden ↔ a ∈ Ω.hidden)
    (ha : ∀ p, p ∈ Ω'.anchors ↔ p ∈ Ω.anchors)
    (hu : Ω'.upConstraints = Ω.upConstraints := by rfl) :
    Env.RCarryF_m297A D Δ L Ξ Ω Ξ Ω' :=
  Env.RCarryF_m297A.of_outFrames hout (fun p hp => (ha p).mp hp) (fun a hx => (hh a).mp hx)
    (Env.hctx_le_of_anchors (fun a hx => (hh a).mp hx) (fun p hp => (ha p).mpr hp)
      (fun _ hc hsh hl hnh => .assum (Env.mem_hctx_constraints.mpr (.inr (.inr
        ⟨hu.symm ▸ hc, (hh _).mpr hsh, hl, fun h => hnh ((hh _).mp h)⟩)))))

/-- **A weaker context, the environment kept** (Reorg-Equiv, Reorg-AddConstraint,
    Reorg-FreshLifetime), the hidden lifetimes live in neither context. -/
theorem Env.RCarryF_m297A.of_ctxLe_m342 {L : Finset Lifetime} {Ξ Ξ' : LftCtx} {Ω : Env}
    (hle : BC.Ctx.Le Ξ Ξ') (hX : ∀ x ∈ Ω.hidden, x ∉ Ξ.live)
    (hX' : ∀ x ∈ Ω.hidden, x ∉ Ξ'.live)
    (hup_live : ∀ c ∈ Ω.upConstraints, c.longer ∈ Ξ.live → c.longer ∈ Ξ'.live) :
    Env.RCarryF_m297A D Δ L Ξ Ω Ξ' Ω :=
  Env.RCarryF_m297A.of_outFrames rfl (fun _ h => h) (fun _ h => h)
    (Env.hctx_le (Call.BC.Ctx.Le.thaw_extend_mono hle (fun _ h => h) hX hX') (fun _ _ h _ => .inl h)
      (fun c hc hsh hl hnh => .assum (Env.mem_hctx_constraints.mpr (.inr (.inr
        ⟨hc, hsh, hup_live c hc hl, hnh⟩)))))

/-- **An injective renaming fixing the bound** (Reorg-SubstLifetimes, the reveal's
    normalization, the renaming of hidden lifetimes away). -/
theorem Env.RCarryB_m342.substInj_m342 {B : Finset Lifetime} {Ξ : LftCtx} {Ω : Env}
    (σ : Lifetime → Lifetime) (hinj : Function.Injective σ) (hfix : ∀ a ∈ B, σ a = a) :
    Env.RCarryB_m342 D Δ B Ξ Ω (BC.LftCtx.substLifetimes σ Ξ) (Ω.substLifetimes σ) :=
  fun _ hL =>
    have : LftSubstCompat σ Ξ.thaw := LftSubstCompat.of_injective hinj
    (Env.RCarryF_m297A.substInj_m297A σ hinj fun a ha => hfix a (hL ha)).toR

end BorrowCheck.LLBCA

end
