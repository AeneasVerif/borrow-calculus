module

public import BorrowCheck.LLBCA.Proofs.Sim.Call.Frame.RRun302

/-!
# The reach-tracked forms from an End's entry to its exit pass (round m302A)

Composition of R1 (`ReorgEnd.rFormsG_runExit_m302A`: the checked run), phases 2–3
(`Env.RFormsG_m297A.endExit_m297A`) and the post-phase walk with the DEAD-RIGHT-F point
discharged (`Env.RFormsG_m297A.postWalkFrz_m302A`, R3): `ReorgEnd.rFormsG_walkExit_m302A`.
For the exit pass (R2), the per-step lemma `Env.RFormsG_m297A.stepV_m302A` (the twin of
`Env.SimKitKS.stepV_m216A`: every outer, non-visible subject of the target, off the folds hiding
its chain, is carried from a non-visible outer subject of the source with its typings in every
killed context, or the step supplies its clause). Proof-only.
-/

@[expose] public section

namespace BorrowCheck.LLBCA

open BorrowCheck.BC (LftCtx)

variable {D : BC.DeclCtx} {Δ : TyVarCtx}

/-- **The gated reach-tracked forms across a step keeping the subjects** (round m302A, R2's
    per-step lemma; the twin of `Env.SimKitKS.stepV_m216A`): each outer, non-visible subject of
    the target off the folds hiding its chain is carried — a non-visible outer borrow of the source
    with the same signature, whose typings transfer in every killed context of `Θ`, not leaving a
    fold hiding its chain — or the step supplies its clause. -/
theorem Env.RFormsG_m297A.stepV_m302A {k : Nat} {S H : Finset Lifetime} {Θ : LftCtx}
    {Ω Ω₁ : Env}
    (h : Env.RFormsG_m297A D Δ k S H Θ Ω)
    (hstep1 : ∀ (q : Path) (ℓ : LoanId) (α₀ a : Lifetime) (τ_p_0 τ_p : BC.Ty) (w : Value),
      EnvRead Ω₁ q (.mutBorrow ℓ α₀ (some a) τ_p_0 τ_p w) →
      Call.Env.outOffset (k + 1) Ω₁ ≤ q.pos →
      ¬ Ω₁.VisiblePath q → α₀ ∈ S → ¬ Ω₁.InsideFoldedHidingChain q α₀ →
      (∃ (q₀ : Path) (w₀ : Value), EnvRead Ω q₀ (.mutBorrow ℓ α₀ (some a) τ_p_0 τ_p w₀) ∧
        (∀ b : Option Lifetime, HasType D Δ (Θ.killOpt b) ∅ w₀ τ_p →
          HasType D Δ (Θ.killOpt b) ∅ w τ_p) ∧
        (Ω.InsideFoldedHidingChain q₀ α₀ → Ω₁.InsideFoldedHidingChain q α₀) ∧
        Call.Env.outOffset (k + 1) Ω ≤ q₀.pos ∧ ¬ Ω.VisiblePath q₀) ∨
      HasType D Δ (Θ.killOpt (some α₀)) ∅ w τ_p)
    (hstep2 : ∀ (q : Path) (ℓ : LoanId) (α₀ a : Lifetime) (τ_p_0 τ_p : BC.Ty) (w : Value),
      EnvRead Ω₁ q (.mutBorrow ℓ α₀ (some a) τ_p_0 τ_p w) →
      Call.Env.outOffset (k + 1) Ω₁ ≤ q.pos →
      ¬ Ω₁.VisiblePath q → a ∈ S →
      (∃ (q₀ : Path) (w₀ : Value), EnvRead Ω q₀ (.mutBorrow ℓ α₀ (some a) τ_p_0 τ_p w₀) ∧
        (∀ b : Option Lifetime, HasType D Δ (Θ.killOpt b) ∅ w₀ τ_p →
          HasType D Δ (Θ.killOpt b) ∅ w τ_p) ∧
        Call.Env.outOffset (k + 1) Ω ≤ q₀.pos ∧ ¬ Ω.VisiblePath q₀) ∨
      HasType D Δ (Θ.killOpt (some a)) ∅ w τ_p) :
    Env.RFormsG_m297A D Δ k S H Θ Ω₁ := by
  refine ⟨fun q ℓ α₀ a τ_p_0 τ_p w hr hnv hout hS hfc => ?_,
    fun q ℓ α₀ a τ_p_0 τ_p w hr hnv hout hS => ?_⟩
  · rcases hstep1 q ℓ α₀ a τ_p_0 τ_p w hr hout hnv hS hfc with
      ⟨q₀, w₀, hr₀, key, hifhc, hout₀, hnv₀⟩ | hk
    · exact key _ (h.1 q₀ ℓ α₀ a τ_p_0 τ_p w₀ hr₀ hnv₀ hout₀ hS fun hc => hfc (hifhc hc))
    · exact hk
  · rcases hstep2 q ℓ α₀ a τ_p_0 τ_p w hr hout hnv hS with
      ⟨q₀, w₀, hr₀, key, hout₀, hnv₀⟩ | hk
    · exact key _ (h.2 q₀ ℓ α₀ a τ_p_0 τ_p w₀ hr₀ hnv₀ hout₀ hS)
    · exact hk

section REnd302

variable {Γ : BC.LftCtx} {Alpha : Finset Lifetime} {Ω Ω_b Ω_f Ω' Ω_w : Env} {Ω'_r : BC.Env}

/-- **The gated reach-tracked forms from an End's entry to the exit of its post-phase walk**
    (round m302A: R1, phases 2–3, R3 composed). No row. -/
theorem ReorgEnd.rFormsG_walkExit_m302A {k : Nat} {S H : Finset Lifetime}
    {Tr : Nat → Lifetime → Prop}
    (hinv : Env.SimInvariant D Δ Γ [] Ω)
    (hbatch : ShrEnvEnd (Env.hctx (Γ.kill Alpha) Ω) Ω Ω_b)
    (hsteps : ReorgEnd.Checked D Δ (Env.hctx (Γ.kill Alpha) Ω) Ω_b Ω_f)
    (hinvf : Env.ReorgInvariant D Δ Γ Alpha Ω'_r Ω_f)
    (hend : Env.EndLifetimes D (Γ.kill Alpha) Ω_f Ω')
    (hwalk : Relation.ReflTransGen (Env.PostWalkStep D Δ (Γ.endLifetimes Alpha) Tr)
      Ω'.dropDeadHidden Ω_w)
    (hcore : Env.SimInvariantCore D Δ (Γ.endLifetimes Alpha) Ω'.dropDeadHidden)
    (hfks : Env.FrozenKillStepsPreWrap D Δ (Γ.endLifetimes Alpha) Ω'.dropDeadHidden)
    (hmu : ∀ X, Relation.ReflTransGen (Env.PostWalkStep D Δ (Γ.endLifetimes Alpha) Tr)
      Ω'.dropDeadHidden X → Env.SelUnexposed_m297A D k (fun α₀ a => α₀ ∈ S ∨ a ∈ S) X)
    (hSh : ∀ x ∈ S, x ∈ Ω.hidden)
    (hS : S ⊆ Env.frz (Γ.endLifetimes Alpha) Ω'.dropDeadHidden)
    (hoff₁ : Call.Env.outOffset (k + 1) Ω_f = Call.Env.outOffset (k + 1) Ω)
    (hoff₂ : Call.Env.outOffset (k + 1) Ω' = Call.Env.outOffset (k + 1) Ω_f)
    (hoff₃ : Call.Env.outOffset (k + 1) Ω'.dropDeadHidden = Call.Env.outOffset (k + 1) Ω')
    (h : Env.RFormsG_m297A D Δ k S H (Env.hctx Γ Ω) Ω) :
    Env.RFormsG_m297A D Δ k S H (Env.hctx (Γ.endLifetimes Alpha) Ω'.dropDeadHidden) Ω_w := by
  classical
  have htr : ReorgEnd D Δ (Env.hctx (Γ.kill Alpha) Ω) Ω Ω_f :=
    (ShrEnvEnd.reorgEnd (D := D) (Δ := Δ) hbatch).trans hsteps.toReorgEnd
  have hhw : Env.HiddenWf Γ Ω := by simpa [Env.consAnonList] using hinv.hiddenWf
  have hle : BC.Ctx.Le (Env.hctx Γ Ω) (Env.hctx (Γ.kill Alpha) Ω) :=
    Env.hctx_le_mono (BC.Ctx.Le.killSet_self Γ Alpha) hhw.not_live
      (fun x hx hl => hhw.not_live x hx (Finset.mem_filter.mp hl).1)
      (fun c hc _ => hinvf.upWf.2 c ((ReorgEnd.upConstraints_eq htr).symm ▸ hc))
  have h₁ := ReorgEnd.rFormsG_runExit_m302A hinv hbatch hsteps hinvf hSh hle hoff₁ h
  have h₂ := Env.RFormsG_m297A.endExit_m297A hinvf hend hoff₂ hoff₃ h₁
  exact h₂.postWalkFrz_m302A hwalk hcore hfks hmu hS

end REnd302

end BorrowCheck.LLBCA

end
