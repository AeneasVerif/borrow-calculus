module

public import BorrowCheck.LLBCA.Proofs.Sim.Call.Frame.RFold311
public import BorrowCheck.LLBCA.Proofs.Sim.Reorg.RevealDrf310
public import BorrowCheck.LLBCA.Proofs.Sim.Call.Frame.RCarryKit342

/-!
# The reach-tracked carry across the reveal's DEAD-RIGHT-F run (round m342B)

The run of `reveal_sim_framed` (`Env.revealDrfU_maxRun_m310B`) takes three step kinds; each keeps
the hidden lifetimes and the anchor pairs, and its crossing fact transfers every crossed borrow
with a hidden initial lifetime (m314A's DEAD-RIGHT kit, `Call/Frame/RFold311.lean`):
- strict (`Env.RevealDrfStep_m306B`, the m172A guard): `Env.FoldDeadRightAt.vCarryG_m314`;
- relaxed (`Env.RevealDrfStepF_m310B`, the m172A guard at a P37-relaxed step):
  `Env.FoldDeadRightAtFH_m301B.vCarryG172_m342` (the same argument);
- the m176C guard (`Env.RevealDrfStep176_m325B`): `Env.FoldDeadRightAtFH_m301B.rCarryF176_m314`.
Proof-only.
-/

@[expose] public section

namespace BorrowCheck.LLBCA

open BorrowCheck.BC (LftCtx)

variable {D : BC.DeclCtx} {Δ : TyVarCtx}

/-- **The carry of a relaxed DR-F under the m172A guard** (`Env.FoldDeadRightAt.vCarryG_m314`,
    the step relaxed to `Env.FoldDeadRightAtFH_m301B`, the guard unconditional). -/
theorem Env.FoldDeadRightAtFH_m301B.vCarryG172_m342 {Γ : LftCtx} {i : Nat} {Ω Ω' : Env}
    (hinv : Env.SimInvariant D Δ Γ [] Ω) (h : Env.FoldDeadRightAtFH_m301B D Δ Γ i Ω Ω')
    (hg : Env.DrOuterGuard_m172A D Δ Γ i Ω Ω') : Env.VCarryG_m314 D Δ (Env.hctx Γ Ω) Ω Ω' := by
  have hD : D.WellFormed := by
    have h' : Env.WellFormedAndLive D Δ Γ (Env.consAnonList [] Ω) := hinv.core.wellFormedAndLive
    exact h'.declsWf
  refine h.vCarryG_of_m314 fun x root out Q T n αs θ₀ τs vs ηs φ k hk P f' ℓ α₀ α
    τ_p_0 τ_p w β τ'_p τ'_c _ hget hQ hrK hwK hΩ hP hrN hwP hleaf hxwf hre => ?_
  obtain ⟨hwf', T_d, hT, hk'⟩ := Env.drFieldWf_m314 hinv hk hget hQ hrK hP hrN hwP hleaf hxwf
  exact (hg x root out Q T n αs θ₀ τs vs ηs φ k vs[k] P f' ℓ α₀ α τ_p_0 τ_p w β τ'_p τ'_c
    hget hrK hwK hΩ (List.getElem?_eq_getElem hk) hrN hwP).hidCrossT_m314 hk hD hwf' hT hk'
    (hre T_d hT hk') Ω.hidden

/-- **A step of the reveal's DR-F run carries the reach-tracked forms**, for every family. -/
theorem Env.RevealDrfStepU_m310B.rCarryF_m342 {Γ : LftCtx} {Φ : Nat → Finset Lifetime}
    {Ω Ω' : Env} (hinv : Env.SimInvariant D Δ Γ [] Ω)
    (h : Env.RevealDrfStepU_m310B D Δ Γ Φ Ω Ω') (L : Finset Lifetime) :
    Env.RCarryF_m297A D Δ L Γ Ω Γ Ω' := by
  obtain ⟨⟨-, -, -, hhid, hanc, -, hfr, -⟩, -⟩ := Env.RevealDrfStepU_m310B.carry hinv h
  rcases h with ⟨i, -, hdr, hg⟩ | ⟨i, -, hdr, hg, -⟩ | ⟨i, -, hdr, hg, -⟩
  · exact Env.RCarryF_m297A.of_vCarryX_m314 hhid hanc (hdr.vCarryG_m314 hinv fun _ => hg).toX
      hfr.upConstraints_eq
  · exact Env.RCarryF_m297A.of_vCarryX_m314 hhid hanc (hdr.vCarryG172_m342 hinv hg).toX
      hfr.upConstraints_eq
  · exact hdr.rCarryF176_m314 hinv (fun _ => hg) hhid hanc L

/-- **The reveal's DR-F run carries the reach-tracked forms**, for every family. -/
theorem Env.revealDrfRun_rCarryF_m342 {Γ : LftCtx} {Φ : Nat → Finset Lifetime} {Ω Ω' : Env}
    (hinv : Env.SimInvariant D Δ Γ [] Ω)
    (h : Relation.ReflTransGen (Env.RevealDrfStepU_m310B D Δ Γ Φ) Ω Ω') (L : Finset Lifetime) :
    Env.RCarryF_m297A D Δ L Γ Ω Γ Ω' := by
  induction h with
  | refl => exact Env.RCarryF_m297A.refl _ _
  | tail hpre hs ih =>
      exact ih.trans (hs.rCarryF_m342 (Env.RevealDrfCarryF_m310B.ofRun hinv hpre).2.1 L)

end BorrowCheck.LLBCA

end
