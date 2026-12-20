module

public import BorrowCheck.LLBCA.Proofs.Sim.Call.Frame.KillCarry
public import BorrowCheck.LLBCA.Proofs.Sim.Reorg.Fresh
import all BorrowCheck.LLBCA.Proofs.Sim.Reorg.Fresh

/-!
# The kill-step carry across a fresh lifetime

Reorg-FreshLifetime makes a lifetime live that occurs nowhere in the environment. The carried
kill-steps are typed in the step's own context, so they move to the context with the new live
lifetime as the step's own `frozen_kill_steps` do (`BC.Subtype.addLive`). Proof-only.
-/

@[expose] public section

namespace BorrowCheck.LLBCA.Call

/-- **The carry across Reorg-FreshLifetime.** -/
theorem Env.KillCarry.addLive {D : BC.DeclCtx} {Δ : TyVarCtx} {L Φ : Nat → Finset Lifetime}
    {Γ : BC.LftCtx} {Ω : Env} {α : Lifetime} (hinv : Env.SimInvariant D Δ Γ [] Ω)
    (hfresh : Γ.fresh α) (hαX : α ∉ Ω.hidden) :
    Env.KillCarry D Δ L Φ Γ Ω (Γ.addLive α) Ω := by
  have hw : Env.WellFormedAndLive D Δ Γ Ω := by
    simpa only [Env.consAnonList_nil] using hinv.core.wellFormedAndLive
  have hfreshH : (Γ.extend Ω.hidden []).fresh α := BC.LftCtx.fresh_extend_nil hfresh hαX
  have hfreshT : Γ.thaw.fresh α := ⟨hfresh.1, Finset.notMem_empty _, hfresh.2.2⟩
  have hanch := Env.AllValidLifetimes.anchor_ne hw.allLive hfresh.1 hαX
  have hfreshTH : (Env.hctx Γ.thaw Ω).fresh α := Env.hctx_fresh hfreshT hαX hanch
  have hthaw : (Γ.addLive α).thaw = Γ.thaw.addLive α := rfl
  have hcomm : Env.hctx (Γ.thaw.addLive α) Ω = (Env.hctx Γ.thaw Ω).addLive α :=
    Env.hctx_addLive hanch fun c hc he =>
      hfresh.1 (he ▸ ((show Env.UpWf Γ Ω by simpa only [Env.consAnonList_nil] using hinv.upWf).1 c hc).2)
  have hnot : ∀ {τ : BC.Ty}, BC.Ty.ValidLifetimes (Γ.extend Ω.hidden []) τ →
      α ∉ τ.lifetimes :=
    fun hτ => BC.Ty.ValidLifetimes.not_mem_lifetimes hfreshH hτ
  have hold : Env.KillCarryOld D Δ L Φ Γ Ω (Γ.addLive α) Ω := by
    refine ⟨fun k F _ h => ?_, fun k F _ h => ?_, Env.FrzCarry.refl _ _,
      .ofReal (Env.KillStepsCarryV.of_pairs_m290B fun k _ _ h => ?_), Env.AnchCarryP_m155I.refl _ _⟩
    rotate_right
    · -- the outer-view kill-steps: `BC.Subtype.addLive`, the current lifetime not being `α`
      intro π_b ℓ α₀ a τ_p_0 τ_p w hr hnv hout hP
      have ht := h π_b ℓ α₀ a τ_p_0 τ_p w hr hnv hout hP
      obtain ⟨π', hb⟩ := EnvRead.of_iterate_outFrames k hr
      have hlb := hw.allLive_read hb
      obtain ⟨_, hwb⟩ := hw.toWellFormed.wellFormed_read_hctx hb
      have ha : (some a : Option Lifetime) ≠ some α := BC.LftValid.ne_fresh hfreshH hlb.2.1
      rw [hthaw, hcomm, BC.LftCtx.addLive_kill hfreshTH ha]
      exact BC.Subtype.addLive hw.declsWf BC.LftSet.empty_ne (Value.WellFormed.toBC hwb.2.2.2.1)
        (hnot (toBC_allLive (hwb.2.2.2.1.weak hw.declsWf) hlb.2.2.2.2 rfl))
        (hnot hlb.2.2.2.1) (hwb.2.2.2.1.weak hw.declsWf).toBC_closed
        (hwb.2.2.2.2.closed _) ht
    swap
    · -- the carried covers: `Env.OuterRevealedCovered.addLive` at the depth of the cover
      intro x root Q₀ e R y c u hmem hvis hy hct hyc hu hfree hmb ha
      obtain ⟨R₁, R₂, w, hR, hw₁, Α, inside, hf⟩ :=
        h x root Q₀ e R y c u hmem hvis hy hct hyc hu hfree hmb ha
      obtain ⟨i, hr⟩ := Env.OuterRevealedCovered.envRead hmem hy hyc hw₁
      obtain ⟨π', hr'⟩ := EnvRead.of_iterate_outFrames k hr
      obtain ⟨Αw, hwf⟩ := hw.toWellFormed.wellFormed_read_hctx hr'
      have hnot' : α ∉ w.toBC.lifetimes :=
        hnot (toBC_allLive (hwf.weak hw.declsWf) (hw.allLive_read hr') rfl)
      refine ⟨R₁, R₂, w, hR, hw₁, Α.filter (· ≠ some α), inside, ?_⟩
      rw [hthaw, hcomm]
      refine BC.Forgettable.addLive hw.declsWf (fun β hβ => (Finset.mem_filter.mp hβ).2) hwf.toBC
        hnot' hwf.toBC_closed (hf.change_alpha fun β hβ => ?_)
      by_cases hb : β = some α
      · subst hb
        exact .inl (.dead rfl hfreshTH.1)
      · exact .inr ⟨β, Finset.mem_filter.mpr ⟨hβ, hb⟩, BC.LftLe.reflOld rfl⟩
    intro π_b ℓ α₀ α' τ_p_0 τ_p w hr hnv hout hF hfr hfold
    obtain ⟨hn, hs⟩ := h π_b ℓ α₀ α' τ_p_0 τ_p w hr hnv hout hF hfr hfold
    obtain ⟨π', hb⟩ := EnvRead.of_iterate_outFrames k hr
    have hlb := hw.allLive_read hb
    obtain ⟨_, hwb⟩ := hw.toWellFormed.wellFormed_read_hctx hb
    have hα₀ : (some α₀ : Option Lifetime) ≠ some α :=
      BC.LftValid.ne_fresh hfreshH (BC.LftValid_some.mpr hlb.1)
    have tr : ∀ {Γ₀ : BC.LftCtx}, HasType D Δ Γ₀ ∅ w τ_p →
        HasType D Δ (Γ₀.addLive α) ∅ w τ_p := fun ht =>
      BC.Subtype.addLive hw.declsWf BC.LftSet.empty_ne (Value.WellFormed.toBC hwb.2.2.2.1)
        (hnot (toBC_allLive (hwb.2.2.2.1.weak hw.declsWf) hlb.2.2.2.2 rfl))
        (hnot hlb.2.2.2.1) (hwb.2.2.2.1.weak hw.declsWf).toBC_closed
        (hwb.2.2.2.2.closed _) ht
    rw [hthaw, hcomm]
    refine ⟨fun hnone => tr (hn hnone), fun hsome => ?_⟩
    rw [BC.LftCtx.addLive_kill hfreshTH hα₀]
    exact tr (hs hsome)
  have ho : Env.OuterFormsCarry D Δ L Γ Ω (Γ.addLive α) Ω := by
    intro k F _ h π_b ℓ α₀ τ_p_0 τ_p w hd hr hex hh
    refine (h π_b ℓ α₀ τ_p_0 τ_p w hd hr hex hh).imp (fun ht => ?_) id
    have hlb := hw.allLive_read hr
    obtain ⟨_, hwb⟩ := hw.toWellFormed.wellFormed_read_hctx hr
    rw [hthaw, hcomm]
    exact BC.Subtype.addLive hw.declsWf BC.LftSet.empty_ne (Value.WellFormed.toBC hwb.2.2.2.1)
      (hnot (toBC_allLive (hwb.2.2.2.1.weak hw.declsWf) hlb.2.2.2.2 rfl))
      (hnot hlb.2.2.2.1) (hwb.2.2.2.1.weak hw.declsWf).toBC_closed
      (hwb.2.2.2.2.closed _) ht
  exact Env.KillCarry.ofOld hold ho

/-- **The carry across a growth of the context** `Γ ≤ Γ'` (the context of a loop): the new live
    lifetimes are fresh, hence added one by one (`Env.KillCarry.addLive`), and `Γ'` then weakens
    the grown context. -/
theorem Env.KillCarry.of_lftCtxLe {D : BC.DeclCtx} {Δ : TyVarCtx} {L Φ : Nat → Finset Lifetime}
    {Γ Γ' : BC.LftCtx} {Ω : Env} (hinv : Env.SimInvariant D Δ Γ [] Ω) (hle : Γ.Le Γ')
    (hX' : ∀ x ∈ Ω.hidden, x ∉ Γ'.live) : Env.KillCarry D Δ L Φ Γ Ω Γ' Ω := by
  classical
  suffices h : ∀ (N : List Lifetime) (Γ₁ : BC.LftCtx), Env.SimInvariant D Δ Γ₁ [] Ω →
      Γ₁.Le Γ' → (∀ x ∈ Γ'.live, x ∈ Γ₁.live ∨ x ∈ N) → Env.KillCarry D Δ L Φ Γ₁ Ω Γ' Ω from
    h (Γ'.live \ Γ.live).toList Γ hinv hle fun x hx => by
      by_cases h : x ∈ Γ.live
      · exact .inl h
      · exact .inr (Finset.mem_toList.mpr (Finset.mem_sdiff.mpr ⟨hx, h⟩))
  intro N
  induction N with
  | nil =>
      intro Γ₁ hi₁ hle₁ hcov
      have hX : ∀ x ∈ Ω.hidden, x ∉ Γ₁.live := by
        simpa only [Env.consAnonList_nil] using hi₁.hiddenWf.not_live
      refine Env.KillCarry.of_ctxLe ⟨fun c hc => hle₁.2.2 _ _ (.assum hc), fun x hx => ?_⟩ hX hX'
        (fun c _ h => hle₁.1 _ h)
      refine .dead rfl fun hl => hx ?_
      rcases hcov x hl with h | h
      · exact h
      · cases h
  | cons z N ih =>
      intro Γ₁ hi₁ hle₁ hcov
      by_cases hz : z ∈ Γ'.live ∧ z ∉ Γ₁.live
      · have hfresh : Γ₁.fresh z := ⟨hz.2, fun hf => hz.2 (Γ₁.frozenLive hf),
          fun c hc => ⟨fun he => hz.2 (he ▸ (Γ₁.liveValid c hc).1),
            fun he => hz.2 (he ▸ (Γ₁.liveValid c hc).2)⟩⟩
        have hzX : z ∉ Ω.hidden := fun hm => hX' z hm hz.1
        refine (Env.KillCarry.addLive hi₁ hfresh hzX).trans
          (ih _ (hi₁.addLive hfresh hzX fun c hc he =>
            hfresh.1 (he ▸ ((show Env.UpWf Γ₁ Ω by
              simpa only [Env.consAnonList_nil] using hi₁.upWf).1 c hc).2))
            ⟨fun x hx => ?_, hle₁.2.1,
            fun a b hab => hle₁.2.2 a b ((BC.Ctx.Le.addLive_rev z).lftLe hab)⟩ fun x hx => ?_)
        · rcases Finset.mem_insert.mp hx with rfl | hx
          · exact hz.1
          · exact hle₁.1 x hx
        · rcases hcov x hx with h | h
          · exact .inl (Finset.mem_insert_of_mem h)
          · rcases List.mem_cons.mp h with rfl | h
            · exact .inl (Finset.mem_insert_self _ _)
            · exact .inr h
      · refine ih Γ₁ hi₁ hle₁ fun x hx => ?_
        rcases hcov x hx with h | h
        · exact .inl h
        · rcases List.mem_cons.mp h with rfl | h
          · by_cases hl : x ∈ Γ₁.live
            · exact .inl hl
            · exact absurd ⟨hx, hl⟩ hz
          · exact .inr h

end BorrowCheck.LLBCA.Call

end
