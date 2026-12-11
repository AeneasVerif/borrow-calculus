module

public import BorrowCheck.LLBCA.Proofs.Sim.Reorg.EndLifetimes.ExitSameFoldCarry

/-!
# ActHIDE carries the caller kill-steps (round m356B)

ActHIDE (`Env.ActHideStep_m356B`) writes, below the activated reserved node `u` (a content
container), a hidden shared loan in place of the visible one: same children and fold data
(`Value.SameFold.hide_m356B`), no forgettability source, no hard initial lifetime, no mutable
borrow; a crossed mutable borrow keeps every typing of its content (round m416A, ActHIDE-X:
`Write.hideCross_m408C`, by `Write.hide_image`). The forgettability of every
ancestor-or-self of the loan inside `u`'s content is kept because its BC view only goes DOWN
(`Write.hide_image`, Forgettable-Subtype); the anchor step by the peel
(`Value.AnchStep_m155I.shrHide_m356B`). So the same-fold kit `Env.KillCarry.of_sameFoldA_m339A`
applies, in every frame and for every family. Proof-only.
-/

@[expose] public section

namespace BorrowCheck.LLBCA

namespace Call

variable {D : BC.DeclCtx} {Δ : TyVarCtx}

/-- **ActHIDE carries the caller kill-steps**, for every tracked family, in any frame (round
    m356B; as `Env.ActDemoteStep_m334I.killCarry_m339A`). -/
theorem _root_.BorrowCheck.LLBCA.Env.ActHideStep_m356B.killCarry_m356B {Γ : BC.LftCtx}
    {i : Nat} {Ω Ω' : Env} (hinv : Env.SimInvariantCore D Δ Γ Ω)
    (h : Env.ActHideStep_m356B D Δ Γ i Ω Ω') (hh : Ω'.hidden = Ω.hidden)
    (hanc : Ω'.anchors = Ω.anchors) (L Φ : Nat → Finset Lifetime) :
    Env.KillCarry D Δ L Φ Γ Ω Γ Ω' := by
  have hwf : Env.WellFormedAndLive D Δ Γ Ω := by
    simpa only [Env.consAnonList_nil] using hinv.core.wellFormedAndLive
  have hD : D.WellFormed := hwf.declsWf
  obtain ⟨x, root, out, Q, u, c, c', τ_s, S, ℓ, γ, w, hget, -, hrK, hwK, hs, hc, hwfK, -,
    hrc, hwP, -, -, -, rfl⟩ := h
  have hl : Ω.lookup i = some root := by simp [Env.lookup, hget]
  obtain ⟨hctK, -⟩ := Value.actStored_contentContainer hs c'
  obtain ⟨hrAll, hwAll, -, -, -⟩ := Env.ActNormStep.readWrite hrK hwK hs hc hrc hwP
  have hwc : c.WeakWellFormed D Δ := (Value.actStored_wellFormed hs hc hwfK).weak hD
  refine Env.KillCarry.of_sameFoldA_m339A hl hrK hctK hc (Value.actStored_write hs c') hwK hrc hwP
    hh hanc (Value.SameFold.hide_m356B _ _ _)
    (fun e _ => by
      cases e with
      | var | deref | loan | cycle | bot | field | ifThenElse => simp [Value.forgetSourceAt])
    (by simp [Value.hardInitLfts]) (fun _ _ _ _ _ _ he => by cases he)
    (fun _ _ _ _ _ _ he => by cases he)
    (fun P₁ P₂ ℓ' β₀' β' σ_0 σ w₀ w' hPe hr₁ hw₁ G _ ht => by
      subst hPe
      exact Write.hideCross_m408C hrc hr₁ hw₁ hwc G ht)
    (fun P₁ P₂ y y' Α inside hPe hy hwy hf => ?_)
    (Value.AnchStep_m155I.shrHide_m356B hrAll hwAll)
  /- the forgettability of an ancestor-or-self: its BC view only goes down -/
  subst hPe
  obtain ⟨m, hm, hmy⟩ := hrc.split
  obtain rfl := Read.det hm hy
  exact BC.Forgettable.subtype (Write.hide_image hmy hwy (hwc.read hy) _ _) hf

end Call

end BorrowCheck.LLBCA

end
