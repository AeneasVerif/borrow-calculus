module

public import BorrowCheck.LLBCA.Proofs.Sim.Reorg.EndLifetimes.ExitLower
public import BorrowCheck.LLBCA.Proofs.Sim.Reorg.EndLifetimes.ExitCascadeFks
public import BorrowCheck.LLBCA.Proofs.Sim.Reorg.LeafLanding

/-!
# LOWER at depth keeps `sim_inv` along its write path

Proof-only (`reports/bc3-w1-r3.md` tasks 2′, 2″). `Env.LowerStepAtDepthF.simInvariant_outer` (moved
here from `Reorg/EndLifetimes/ExitLower.lean`, statement unchanged): LOWER rewrites the header of a
folded value (`Value.SameFold.adtHeader`), so the borrows off the write path and below the
rewritten node are kept (`EnvWrite.keptFrom_off`, `EnvWrite.keptFrom_belowSameFold`), and the
residue `Env.RetargetFacts.passCrossed_TODO` is left only at the positions crossed by the write
path (`Env.PassCrossedAt`).
-/

@[expose] public section

namespace BorrowCheck.LLBCA

/-- `EnvWrite.keptFrom_below` for a node written with the same fold data
    (`Value.SameFold`): a borrow strictly below the written node is the source's, with the same
    folded ancestors hiding a lifetime and live-form clause
    (`EnvWrite.insideFoldedHiding_below_sameFold`, `EnvWrite.insideFoldedNotHiding_below_sameFold`);
    `hinvis` is the invisibility of the source position. -/
theorem EnvWrite.keptFrom_belowSameFold {Ω Ω' : Env} {π : Path} {old nt : Value}
    (hr₀ : EnvRead Ω π old) (hw : EnvWrite Ω π nt Ω') (hs : old.SameFold nt) {e : PathElem}
    {S : PathElems}
    (hb : ∃ b v v', Ω.bindings[π.pos]? = some (b, v) ∧ Ω'.bindings[π.pos]? = some (b, v'))
    {ℓ : LoanId} {α₀ : Lifetime} {α : Option Lifetime} {τ_p_0 τ_p : BC.Ty} {w : Value}
    (hr : EnvRead Ω' (π ++ (e :: S)) (.mutBorrow ℓ α₀ α τ_p_0 τ_p w))
    (hinvis : ¬ Ω.VisiblePath (π ++ (e :: S))) :
    Env.KeptFrom Ω Ω' (π ++ (e :: S)) ⟨ℓ, α₀, α, τ_p_0, τ_p, w.toBC⟩ :=
  EnvWrite.keptFrom_below hr₀ hw hs.read.mp
    (fun _ h => (hw.insideFoldedHiding_below_sameFold hr₀ hs e S).mpr h)
    (fun _ h => hw.insideFoldedNotHiding_below_sameFold hr₀ hs e S h) hb hr hinvis

/-- **LOWER keeps `sim_inv` in any frame**, along its write path:
    `Env.RetargetFacts.simInvariantKept` with the positions crossed by the write path
    `Q ++ .field k :: P` as the residue (`Env.RetargetFacts.passCrossed_TODO`). -/
theorem Env.LowerStepAtDepthF.simInvariant_outer {D : BC.DeclCtx} {Δ : TyVarCtx}
    {Γ : BC.LftCtx} {i : Nat} {Ω Ω' : Env} (hinv : Env.SimInvariant D Δ Γ [] Ω)
    (h : Env.LowerStepAtDepthF D Δ Γ i Ω Ω') :
    Reorg D Δ Γ Ω Γ Ω' ∧ Env.SimInvariant D Δ Γ [] Ω' ∧ Ω'.toBC = Ω.toBC ∧
      Ω'.hidden = Ω.hidden ∧ Ω'.anchors = Ω.anchors := by
  obtain ⟨hr, hf, hto, ha⟩ := Env.RetargetFacts.lowerStepAtDepthF hinv.toCore h
  have hwfΩ : Env.WellFormedAndLive D Δ Γ Ω := by
    simpa [Env.consAnonList] using hinv.core.wellFormedAndLive
  have hD : D.WellFormed := hwfΩ.declsWf
  obtain ⟨-, hwf', -⟩ := h.reorg hwfΩ hinv.borrowDepAcyclic hinv.closedCycles
  obtain ⟨x, root, out, Q, T, n, αs, θ₀, τs, vs, ηs, ζ, φ, k, hk, P, T₁, n₁, αs₁, αs'₁, θ₁, τs₁,
    vs₁, ηs₁, φ₁, T_d₁, hlen₁, f', hget, -, hrK, hwK, -, -, hrc, hwP, -, -, -, -, -, hre,
    rfl⟩ := h
  have hl : Ω.lookup i = some root := by simp [Env.lookup, hget]
  have hwAll : Write root (Q ++ .field k :: P)
      (.adt T₁ n₁ false (some (αs'₁, θ₁)) τs₁ vs₁ ηs₁ none φ₁) out :=
    Write.append hrK (.fieldAdt rfl (List.getElem?_eq_getElem hk) rfl rfl hwP) hwK
  have hr₀' : Read root (Q ++ .field k :: P)
      (.adt T₁ n₁ false (some (αs₁, θ₁)) τs₁ vs₁ ηs₁ none φ₁) :=
    hrK.append (.fieldAdt rfl (List.getElem?_eq_getElem hk) rfl hrc)
  have hr₀ : EnvRead Ω ⟨i, Q ++ .field k :: P⟩
      (.adt T₁ n₁ false (some (αs₁, θ₁)) τs₁ vs₁ ηs₁ none φ₁) :=
    .base hl (hrK.append (.fieldAdt rfl (List.getElem?_eq_getElem hk) rfl hrc))
  have hew : EnvWrite Ω ⟨i, Q ++ .field k :: P⟩
      (.adt T₁ n₁ false (some (αs'₁, θ₁)) τs₁ vs₁ ηs₁ none φ₁) (Ω.update i out) :=
    .base hl hwAll rfl
  refine ⟨hr, hf.simInvariantKept hinv (Env.update_rest hget out)
    (fun q => Env.PassCrossedAt (Q ++ .field k :: P) q ∨
      (false = true ∧ ∃ e S, q = (Q ++ .field k :: P) ++ e :: S))
    (Env.update_keptFrom_pass hget hwAll
      (fun q => false = true ∧ ∃ e S, q = (Q ++ .field k :: P) ++ e :: S)
      fun e S _ _ _ _ _ _ _ hrd => ?_)
    (fun hi => Env.PassRowsAt.union Env.passCrossed_split
      (hf.passCrossed_TODO hinv hget hi hk hrK hwK hwP hre false).1
      (Env.PassRowsAt.of_node hew.read_written fun _ _ _ _ _ _ h => by cases h))
    (hllf := fun _ => by
      obtain ⟨hH, hH', hA, hnl⟩ := Value.lowerHeads_m14 (T := T₁) (n := n₁) (αs := αs₁)
        (αs' := αs'₁) (θ := θ₁) (τs := τs₁) (vs := vs₁) (ηs := ηs₁) (ζ := none) (φ := φ₁)
      have hget' : (Ω.update i out).bindings[i]? = some (.named x, out) := by
        rw [Env.bindings_update Ω i out hget,
          List.getElem?_set_self (List.getElem?_eq_some_iff.mp hget).1]
      have hl' : (Ω.update i out).lookup i = some out := by simp [Env.lookup, hget']
      have hwo := hwf'.bindingsWf _ (List.mem_of_getElem? hget')
      have hao := hwf'.allLive_read_hctx (EnvRead.base (π := ⟨i, []⟩) hl' (.base rfl rfl))
      simpa [Env.consAnonList] using Env.LoansLandedOuter.update_shape_m98I
        (by simpa [Env.consAnonList] using hinv.loansLandedOuter) hget hwAll hr₀' hH hH' hA
        (fun a hx => absurd hx (hnl a))
        (fun _ y hy => ⟨_, Value.EndLifetimes.refl_of_valid hD ((hwo.weak hD).read hy)
          (hao.read hy)⟩)
        (fun a => by rw [hf.hidden]) (fun p => by rw [hf.bindings.anchors_eq])), hto,
    hf.hidden, ha⟩
  refine EnvWrite.keptFrom_belowSameFold hr₀ hew
    (Value.SameFold.adtHeader T₁ n₁ false _ _ τs₁ vs₁ ηs₁ none φ₁)
    (Env.update_sameBinder hget out) hrd ?_
  have hn := Env.not_visiblePath_below_folded hget hrK (.field k) (P ++ e :: S)
  change ¬ Ω.VisiblePath ⟨i, (Q ++ .field k :: P) ++ e :: S⟩
  simpa only [List.append_assoc, List.cons_append] using hn

end BorrowCheck.LLBCA

end
