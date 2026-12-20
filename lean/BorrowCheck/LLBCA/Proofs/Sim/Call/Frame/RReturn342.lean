module

public import BorrowCheck.LLBCA.Proofs.Sim.Call.Frame.RCarryCall297

/-!
# The reach-tracked forms at a return state (round m342B, RET-KS V2)

The return (`Call.simInvariant_restore_held`) reads the reach-tracked forms
(`Env.RFormsS_m297A`) at the popped state `E` in the caller's context, at the subjects reached
from the lifetimes `F` the callee froze and the caller did not (classes (a), (a′):
`Env.restoreClassA_of_rForms_m297A`, `Env.restoreClassAH_of_rForms_m297A`). They are the caller's
forms at the call's source state (`Env.SimInvariant.rForms_m297A`), carried by the body's
reach-tracked carry one frame down (depth `1` of the body's entry, as in
`Env.RCarry_m297A.callBodyReturn_m297A`), for one exempt family of the body `Φ_b` with P3-NR at the
entry and `F` outside `Φ_b 1`. Proof-only.
-/

@[expose] public section

namespace BorrowCheck.LLBCA

open BorrowCheck.BC (LftCtx)
open Call

variable {D : BC.DeclCtx} {Δ : TyVarCtx}

/-- **The reach-tracked forms at the return state**, from the caller's at the call's source and
    the body's carry one frame down. -/
theorem Env.RCarry_m297A.returnForms_m342 {L_b F : Finset Lifetime}
    {Γ Γ_out Γ_e Γ_b : LftCtx} {Ω Ω_args Ω_e Ω_b₀ Ω_b Ω_r E : Env} {held : List Value}
    {Φ_b : Nat → Finset Lifetime}
    (hargs_out : Ω_args.outFrames = Ω.outFrames)
    (hargs_hid : ∀ a ∈ (Env.consAnonList held Ω_args).hidden, a ∈ Ω.hidden)
    (he_out : Ω_e.outFrames = Ω_args)
    (he_hid : ∀ a ∈ Ω_e.hidden, a ∈ (Env.consAnonList held Ω_args).hidden)
    (hentry : BC.Ctx.Le Γ Γ_e) (he_live : ∀ x ∈ Ω_e.hidden, x ∉ Γ.live)
    (he_live' : ∀ x ∈ Ω_e.hidden, x ∉ Γ_e.live)
    (he_anc : ∀ p, p ∈ Ω_e.anchors ↔ p ∈ Ω.anchors)
    (hbody : Env.RCarry_m297A D Δ L_b Γ_e Ω_e Γ_b Ω_b₀) (hΦ_b : ∀ k, Φ_b k ⊆ L_b)
    (hR_b : Env.TrackedUnexposedR_m210C D (fun _ => L_b) Φ_b Ω_e) (hF : F ⊆ L_b \ Φ_b 1)
    (hreturn : BC.Ctx.Le Γ_b Γ_out)
    (hrest_out : Ω_b.outFrames.afterCurFrame = Ω_b₀.outFrames.afterCurFrame)
    (hrest_hid : Ω_b.hidden = Ω_b₀.hidden)
    (hr_out : Ω_r.outFrames = Ω_b.outFrames)
    (hfin_out : E.outFrames = Ω_r.popFrame.outFrames)
    (hfin_hid : ∀ a ∈ E.hidden, a ∈ Ω_b.hidden)
    (hfin_live : ∀ x ∈ E.hidden, x ∉ Γ_b.live) (hfin_live' : ∀ x ∈ E.hidden, x ∉ Γ_out.live)
    (hfin_anc : ∀ p, p ∈ E.anchors ↔ p ∈ Ω_b₀.anchors)
    (h₀ : Env.RFormsS_m297A D Δ (Ω.reach F) Ω.hidden.toFinset (Env.hctx Γ Ω) Ω)
    (hvl₀ : ∀ {π : Path} {ℓ : LoanId} {α₀ a : Lifetime} {τ_p_0 τ_p : BC.Ty} {w : Value},
      EnvRead Ω π (.mutBorrow ℓ α₀ (some a) τ_p_0 τ_p w) →
        BC.LftLe (Env.hctx Γ Ω) (some a) (some α₀))
    (hvl : ∀ {π : Path} {ℓ : LoanId} {α₀ a : Lifetime} {τ_p_0 τ_p : BC.Ty} {w : Value},
      EnvRead E π (.mutBorrow ℓ α₀ (some a) τ_p_0 τ_p w) →
        BC.LftLe (Env.hctx Γ_b E) (some a) (some α₀))
    (he_up : ∀ c ∈ Ω.upConstraints, c.shorter ∈ Ω.hidden → c.longer ∈ Γ.thaw.live →
      c.longer ∉ Ω.hidden → BC.LftLe (Env.hctx Γ_e.thaw Ω_e) (some c.shorter) (some c.longer))
    (hfin_up : ∀ c ∈ Ω_b₀.upConstraints, c.shorter ∈ Ω_b₀.hidden → c.longer ∈ Γ_b.thaw.live →
      c.longer ∉ Ω_b₀.hidden → BC.LftLe (Env.hctx Γ_out.thaw E) (some c.shorter) (some c.longer))
    (hE_up : ∀ c ∈ E.upConstraints, c.shorter ∈ E.hidden → c.longer ∈ Γ_b.thaw.live →
      c.longer ∉ E.hidden → BC.LftLe (Env.hctx Γ_out.thaw E) (some c.shorter) (some c.longer)) :
    Env.RFormsS_m297A D Δ (E.reach F) E.hidden.toFinset (Env.hctx Γ_out E) E := by
  have hfin : E.outFrames = Ω_b₀.outFrames.outFrames := by
    rw [hfin_out, popFrame_outFrames, hr_out, Env.outFrames_eq_of_afterCurFrame hrest_out]
  have hle_e : BC.Ctx.Le (Env.hctx Γ.thaw Ω) (Env.hctx Γ_e.thaw Ω_e) :=
    Env.hctx_le (BC.Ctx.Le.thaw_extend_mono hentry (fun a ha => hargs_hid a (he_hid a ha)) he_live
      he_live') (fun ζ η h _ => .inl ((he_anc (ζ, η)).mpr h)) he_up
  have hle_b : BC.Ctx.Le (Env.hctx Γ_b.thaw Ω_b₀) (Env.hctx Γ_out.thaw E) :=
    Env.hctx_le (BC.Ctx.Le.thaw_extend_mono hreturn (fun a ha => hrest_hid ▸ hfin_hid a ha)
      hfin_live hfin_live') (fun ζ η h _ => .inl ((hfin_anc (ζ, η)).mpr h)) hfin_up
  have hle_v : BC.Ctx.Le (Env.hctx Γ_b E) (Env.hctx Γ_out.thaw E) :=
    (Env.hctx_le_thaw Γ_b E).trans
      (Env.hctx_le (BC.Ctx.Le.thaw_extend_mono hreturn (fun a ha => ha) hfin_live hfin_live')
        (fun _ _ h _ => .inl h) hE_up)
  have h : Env.RFormsX_m297A D Δ (Ω.reach F) Ω.hidden.toFinset (Env.hctx Γ.thaw Ω) Ω :=
    (h₀.toX hvl₀).mono subset_rfl subset_rfl (Env.hctx_le_thaw Γ Ω)
  have h_e : Env.RFormsX_m297A D Δ (Ω_e.reach F) Ω_e.hidden.toFinset (Env.hctx Γ_e.thaw Ω_e)
      (Env.outFrames^[1] Ω_e) := by
    rw [Function.iterate_one, he_out]
    exact (h.congr_outFrames hargs_out).mono
      (Env.reach_mono_of_anchors subset_rfl fun p hp => (he_anc p).mp hp)
      (fun a ha => List.mem_toFinset.mpr
        (hargs_hid a (he_hid a (List.mem_toFinset.mp ha)))) hle_e
  have h_b := hbody Φ_b hΦ_b hR_b 1 F hF h_e
  rw [Function.iterate_one] at h_b
  have h_E : Env.RFormsX_m297A D Δ (E.reach F) E.hidden.toFinset (Env.hctx Γ_out.thaw E) E :=
    (h_b.congr_outFrames hfin).mono
      (Env.reach_mono_of_anchors subset_rfl fun p hp => (hfin_anc p).mp hp)
      (fun a ha => List.mem_toFinset.mpr
        (hrest_hid ▸ hfin_hid a (List.mem_toFinset.mp ha))) hle_b
  exact (h_E.toS fun hr => hle_v.lftLe (hvl hr)).mono subset_rfl (Env.hctx_thaw_le Γ_out E)

end BorrowCheck.LLBCA

end
