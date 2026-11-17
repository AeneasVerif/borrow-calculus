module

public import BorrowCheck.LLBCA.Proofs.Sim.Reorg.EndLifetimes.ExitActWrapKit
public import BorrowCheck.LLBCA.Proofs.Sim.Call.Frame.TrackedSource96
public import BorrowCheck.LLBCA.Proofs.Sim.Reorg.EndLifetimes.ExitKillCarry

/-!
# The activated arm of the End exit's terminal WRAP under ACT-TU⁺ (round m100A)

`reports/bc3-wA-m100.md`, plan R3b of `reports/bc3-wC-m96.md`. Under ACT-TU⁺
(`Env.TrackedActUnimaged_m96C`, a tracked borrow of an outer named binding has no congruence
image of its current in the stored type of a BC-visible activated anchor), the activated WRAP of
the End exit carries the caller kill-steps: the step records, in an outer frame, that a crossed
anchor is visible (`Env.CrossVisible_m100A`) and the congruence `⊥` of the crossed borrows
(`Env.ActWrapCrossImg_m80I`), so no crossed borrow is tracked
(`Env.TrackedActUnimaged_m96C.innerCross_m100A`) and the `⊥`-wrap kit
(`Call.Env.KillCarry.of_actBotWrap_m83I`) applies. Proof-only.
-/

@[expose] public section

namespace BorrowCheck.LLBCA

variable {D : BC.DeclCtx} {Δ : TyVarCtx}

/-- **The activated arm of the End exit's terminal WRAP carries the caller kill-steps under
    ACT-TU⁺** (round m100A; the activated arm of the former residue
    `Env.exitStep_outerKillCarry_TODO`, deleted in round m118A). When the step keeps the outer frames,
    `Call.Env.KillCarry.of_outFrames_eq`; otherwise the step writes in an outer frame, its
    visibility and image clauses with ACT-TU⁺ give "no crossed borrow is tracked"
    (`Env.TrackedActUnimaged_m96C.innerCross_m100A`), its hard-free clause the covers premise,
    and `Call.Env.KillCarry.of_actBotWrap_m83I` the carry (outer forms by the step's F-H crossing
    fact). -/
theorem Env.ExitWrapStepAct.killCarry_actTU_m100A {Γ : BC.LftCtx} {Ω Ω' : Env}
    (hinv : Env.SimInvariantCore D Δ Γ Ω) (hpre : Env.EndPinPremises D Δ Γ Ω)
    (h : Env.ExitWrapStepAct D Δ Γ Ω Ω') (L Φ : Nat → Finset Lifetime)
    (hT : Env.TrackedActUnimaged_m96C D L Φ Ω) : Call.Env.KillCarry D Δ L Φ Γ Ω Γ Ω' := by
  obtain ⟨-, -, -, -, -, hh, ha, -⟩ := Env.ExitWrapStep.facts hinv hpre (.inl h)
  by_cases hout : Ω'.outFrames = Ω.outFrames
  · exact Call.Env.KillCarry.of_outFrames_eq hout (fun a ha' => by rw [hh] at ha'; exact ha')
      (fun q hq => by rw [ha]; exact hq)
  have hwf : Env.WellFormedAndLive D Δ Γ Ω := by
    simpa only [Env.consAnonList_nil] using hinv.core.wellFormedAndLive
  have hD : D.WellFormed := hwf.declsWf
  obtain ⟨i, x, root, out, Q, u, c, c', τ_s, P, n, τ_b, hget, -, hrK, hwK, hs, hc, hwfK, hP, hrc,
    hwP, -, -, -, -, -, -, -, hcH, himg, hfree, hvisX, rfl⟩ := h
  have hi : Ω.curFrame.bindings.length ≤ i := by
    by_contra hlt
    exact hout (Env.outFrames_update_of_lt Ω i out (Nat.lt_of_not_le hlt))
  have hl : Ω.lookup i = some root := by simp [Env.lookup, hget]
  have hnt := hT.innerCross_m100A hget hrK hs hc hP (hvisX hi) (himg hi).toNormImg_m96C
  /- the covers premise: no live reservation strictly above the wrapped node, by the step's
     outer-frame hard-free clause -/
  have hres : ∀ k, Call.Env.outOffset k Ω ≤ i →
      ∀ (P' S : PathElems) (ℓ : LoanId) (α₀ : Lifetime) (α : Option Lifetime) (τ_p : BC.Ty)
        (v : Value) (vis : Bool) (β₀ : Lifetime) (β : Option Lifetime) (τ_f : BC.Ty)
        (τs : List BC.Ty), P = P' ++ S → S ≠ [] →
        Read c P' (.resLoan true ℓ α₀ α τ_p v vis β₀ β τ_f τs) → c.ForgetFreeAlong P' →
        α₀ ∉ L k \ Φ k ∧ β₀ ∉ L k \ Φ k := by
    intro k _ P' S ℓ α₀ α τ_p v vis β₀ β τ_f τs hS hSn hy _
    have h₀ := hfree hi P' S _ hS hSn hy
    simp [Value.hardInitLfts] at h₀
  exact Call.Env.KillCarry.of_actBotWrap_m83I hD hl hrK hwK hs hc
    ((Value.actStored_wellFormed hs hc hwfK).weak hD) hP hrc hwP hh ha (hcH hi) hnt hres

end BorrowCheck.LLBCA

end
