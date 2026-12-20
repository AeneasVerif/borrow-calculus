module

public import BorrowCheck.LLBCA.Proofs.Sim.Call.Frame.RCarry297
public import BorrowCheck.LLBCA.Proofs.Sim.Call.Frame.CallCarry

/-!
# The reach-tracked carry of a nested call (round m297A)

`Eval-Call-Body-Return` inside a callee body: the caller's carry at depth `k` is the body's carry
at depth `k + 1`, as for the outer-view carry (`Env.KillStepsCarryV.callBodyReturn`). The entry
keeps the anchor pairs (so the reach) and adds no hidden lifetime; the return adds no anchor pair
and no hidden lifetime; the contexts are converted once at each end. The body's P3-NR premise is
built from the caller's by the entry seed (`hR`, `Env.TrackedUnexposedR_m210C.callEntry_m262B` at
the use). Proof-only.
-/

@[expose] public section

namespace BorrowCheck.LLBCA

open BorrowCheck.BC (LftCtx)
open Call

variable {D : BC.DeclCtx} {Δ : TyVarCtx}

/-- **The reach-tracked carry of `Eval-Call-Body-Return`** (round m297A), from the body's, one
    frame deeper. -/
theorem Env.RCarry_m297A.callBodyReturn_m297A {L L_b : Finset Lifetime}
    {Γ Γ_out Γ_e Γ_b : LftCtx} {Ω Ω_args Ω_e Ω_b₀ Ω_b Ω_r Ω'' : Env} {held : List Value}
    (hargs_out : Ω_args.outFrames = Ω.outFrames)
    (hargs_hid : ∀ a ∈ (Env.consAnonList held Ω_args).hidden, a ∈ Ω.hidden)
    (he_out : Ω_e.outFrames = Ω_args)
    (he_hid : ∀ a ∈ Ω_e.hidden, a ∈ (Env.consAnonList held Ω_args).hidden)
    (hentry : BC.Ctx.Le Γ Γ_e) (he_live : ∀ x ∈ Ω_e.hidden, x ∉ Γ.live)
    (he_live' : ∀ x ∈ Ω_e.hidden, x ∉ Γ_e.live)
    (he_anc : ∀ p, p ∈ Ω_e.anchors ↔ p ∈ Ω.anchors)
    (hbody : Env.RCarry_m297A D Δ L_b Γ_e Ω_e Γ_b Ω_b₀)
    (hR : ∀ Φ : Nat → Finset Lifetime, (∀ k, Φ k ⊆ L) →
      Env.TrackedUnexposedR_m210C D (fun _ => L) Φ Ω →
      ∃ Φ_b : Nat → Finset Lifetime, (∀ k, Φ_b k ⊆ L_b) ∧
        Env.TrackedUnexposedR_m210C D (fun _ => L_b) Φ_b Ω_e ∧
        ∀ k a, a ∈ L → a ∉ Φ k → a ∈ L_b ∧ a ∉ Φ_b (k + 1))
    (hreturn : BC.Ctx.Le Γ_b Γ_out)
    (hrest_out : Ω_b.outFrames.afterCurFrame = Ω_b₀.outFrames.afterCurFrame)
    (hrest_hid : Ω_b.hidden = Ω_b₀.hidden)
    (hr_out : Ω_r.outFrames = Ω_b.outFrames)
    (hfin_out : Ω''.outFrames = Ω_r.popFrame.outFrames)
    (hfin_hid : ∀ a ∈ Ω''.hidden, a ∈ Ω_b.hidden)
    (hfin_live : ∀ x ∈ Ω''.hidden, x ∉ Γ_b.live) (hfin_live' : ∀ x ∈ Ω''.hidden, x ∉ Γ_out.live)
    (hfin_anc : ∀ p, p ∈ Ω''.anchors ↔ p ∈ Ω_b₀.anchors)
    (he_up : ∀ c ∈ Ω.upConstraints, c.shorter ∈ Ω.hidden → c.longer ∈ Γ.thaw.live →
      c.longer ∉ Ω.hidden → BC.LftLe (Env.hctx Γ_e.thaw Ω_e) (some c.shorter) (some c.longer))
    (hfin_up : ∀ c ∈ Ω_b₀.upConstraints, c.shorter ∈ Ω_b₀.hidden → c.longer ∈ Γ_b.thaw.live →
      c.longer ∉ Ω_b₀.hidden → BC.LftLe (Env.hctx Γ_out.thaw Ω'') (some c.shorter) (some c.longer)) :
    Env.RCarry_m297A D Δ L Γ Ω Γ_out Ω'' := by
  have hfin : Ω''.outFrames = Ω_b₀.outFrames.outFrames := by
    rw [hfin_out, popFrame_outFrames, hr_out, Env.outFrames_eq_of_afterCurFrame hrest_out]
  have hle_e : BC.Ctx.Le (Env.hctx Γ.thaw Ω) (Env.hctx Γ_e.thaw Ω_e) :=
    Env.hctx_le (BC.Ctx.Le.thaw_extend_mono hentry (fun a ha => hargs_hid a (he_hid a ha)) he_live
      he_live') (fun ζ η h _ => .inl ((he_anc (ζ, η)).mpr h)) he_up
  have hle_b : BC.Ctx.Le (Env.hctx Γ_b.thaw Ω_b₀) (Env.hctx Γ_out.thaw Ω'') :=
    Env.hctx_le (BC.Ctx.Le.thaw_extend_mono hreturn (fun a ha => hrest_hid ▸ hfin_hid a ha)
      hfin_live hfin_live') (fun ζ η h _ => .inl ((hfin_anc (ζ, η)).mpr h)) hfin_up
  intro Φ hΦ hRΦ k F hF h
  obtain ⟨Φ_b, hΦ_b, hR_b, hsh⟩ := hR Φ hΦ hRΦ
  have hF_b : F ⊆ L_b \ Φ_b (k + 1) := fun a ha => by
    obtain ⟨haL, haΦ⟩ := Finset.mem_sdiff.mp (hF ha)
    obtain ⟨h₁, h₂⟩ := hsh k a haL haΦ
    exact Finset.mem_sdiff.mpr ⟨h₁, h₂⟩
  have h_e : Env.RFormsX_m297A D Δ (Ω_e.reach F) Ω_e.hidden.toFinset (Env.hctx Γ_e.thaw Ω_e)
      (Env.outFrames^[k + 1] Ω_e) := by
    rw [Env.iterate_outFrames_succ, he_out]
    exact (h.iterate_congr_outFrames hargs_out k).mono
      (Env.reach_mono_of_anchors subset_rfl fun p hp => (he_anc p).mp hp)
      (fun a ha => List.mem_toFinset.mpr
        (hargs_hid a (he_hid a (List.mem_toFinset.mp ha)))) hle_e
  have h_b := hbody Φ_b hΦ_b hR_b (k + 1) F hF_b h_e
  rw [Env.iterate_outFrames_succ] at h_b
  exact (h_b.iterate_congr_outFrames hfin k).mono
    (Env.reach_mono_of_anchors subset_rfl fun p hp => (hfin_anc p).mp hp)
    (fun a ha => List.mem_toFinset.mpr
      (hrest_hid ▸ hfin_hid a (List.mem_toFinset.mp ha))) hle_b

end BorrowCheck.LLBCA

end
