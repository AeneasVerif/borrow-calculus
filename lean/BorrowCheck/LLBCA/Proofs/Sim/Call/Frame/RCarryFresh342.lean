module

public import BorrowCheck.LLBCA.Proofs.Sim.Call.Frame.FreshCarry
public import BorrowCheck.LLBCA.Proofs.Sim.Call.Frame.RCarryKit342
public import BorrowCheck.LLBCA.Proofs.Sim.Reorg.Fresh
import all BorrowCheck.LLBCA.Proofs.Sim.Reorg.Fresh
import all BorrowCheck.LLBCA.Proofs.Sim.Call.Frame.FreshCarry

/-!
# The reach-tracked carry across a fresh lifetime (round m342B)

Reorg-FreshLifetime makes a lifetime `α` live that occurs nowhere in the environment: the
environment is kept, and each clause of the reach-tracked forms moves to the context with `α` live
(`BC.Subtype.addLive`; the killed lifetimes — the view, the initial lifetime — are not `α`), as
in the outer-view part of `Env.KillCarry.addLive`. Proof-only.
-/

@[expose] public section

namespace BorrowCheck.LLBCA

open BorrowCheck.BC (LftCtx)

variable {D : BC.DeclCtx} {Δ : TyVarCtx}

/-- **The reach-tracked carry across Reorg-FreshLifetime**, for every family. -/
theorem Env.RCarryF_m297A.addLive_m342 {L : Finset Lifetime} {Γ : LftCtx} {Ω : Env}
    {α : Lifetime} (hinv : Env.SimInvariant D Δ Γ [] Ω) (hfresh : Γ.fresh α)
    (hαX : α ∉ Ω.hidden) : Env.RCarryF_m297A D Δ L Γ Ω (Γ.addLive α) Ω := by
  have hw : Env.WellFormedAndLive D Δ Γ Ω := by
    simpa only [Env.consAnonList_nil] using hinv.core.wellFormedAndLive
  have hfreshH : (Γ.extend Ω.hidden []).fresh α := BC.LftCtx.fresh_extend_nil hfresh hαX
  have hfreshT : Γ.thaw.fresh α := ⟨hfresh.1, Finset.notMem_empty _, hfresh.2.2⟩
  have hanch := Env.AllValidLifetimes.anchor_ne hw.allLive hfresh.1 hαX
  have hfreshTH : (Env.hctx Γ.thaw Ω).fresh α := Env.hctx_fresh hfreshT hαX hanch
  have hthaw : (Γ.addLive α).thaw = Γ.thaw.addLive α := rfl
  have hup : Env.UpWf Γ Ω := by
    simpa only [Env.consAnonList_nil] using hinv.upWf
  have hcomm : Env.hctx (Γ.thaw.addLive α) Ω = (Env.hctx Γ.thaw Ω).addLive α :=
    Env.hctx_addLive hanch (fun c hc hEq => hfresh.1 (hEq ▸ (hup.1 c hc).2))
  have hnot : ∀ {τ : BC.Ty}, BC.Ty.ValidLifetimes (Γ.extend Ω.hidden []) τ →
      α ∉ τ.lifetimes :=
    fun hτ => BC.Ty.ValidLifetimes.not_mem_lifetimes hfreshH hτ
  intro k F _ h x π_b ℓ α₀ a τ_p_0 τ_p w hr hnv hout hP
  have ht := h x π_b ℓ α₀ a τ_p_0 τ_p w hr hnv hout hP
  obtain ⟨π', hb⟩ := Call.EnvRead.of_iterate_outFrames k hr
  have hlb := hw.allLive_read hb
  obtain ⟨_, hwb⟩ := hw.toWellFormed.wellFormed_read_hctx hb
  have ha : (some a : Option Lifetime) ≠ some α := BC.LftValid.ne_fresh hfreshH hlb.2.1
  have hα₀ : (some α₀ : Option Lifetime) ≠ some α :=
    BC.LftValid.ne_fresh hfreshH (BC.LftValid_some.mpr hlb.1)
  have tr : ∀ {Γ₀ : BC.LftCtx}, HasType D Δ Γ₀ ∅ w τ_p →
      HasType D Δ (Γ₀.addLive α) ∅ w τ_p := fun ht =>
    BC.Subtype.addLive hw.declsWf BC.LftSet.empty_ne (Value.WellFormed.toBC hwb.2.2.2.1)
      (hnot (toBC_allLive (hwb.2.2.2.1.weak hw.declsWf) hlb.2.2.2.2 rfl))
      (hnot hlb.2.2.2.1) (hwb.2.2.2.1.weak hw.declsWf).toBC_closed
      (hwb.2.2.2.2.closed _) ht
  rw [hthaw, hcomm]
  cases x with
  | none =>
      rw [show ((Env.hctx Γ.thaw Ω).addLive α).killOpt none = (Env.hctx Γ.thaw Ω).addLive α from
        rfl, BC.LftCtx.addLive_kill hfreshTH ha]
      exact tr ht
  | some y =>
      obtain ⟨rfl, -⟩ := hP
      rw [BC.LftCtx.addLive_kill hfreshTH hα₀,
        BC.LftCtx.addLive_kill (BC.LftCtx.fresh_kill hfreshTH) ha]
      exact tr ht

/-- **The reach-tracked carry across a context extension `Γ ≤ Γ'`** (a loop entry; the twin of
    `Call.Env.KillCarry.of_lftCtxLe`): the new live lifetimes are added one by one
    (`addLive_m342`), then the context weakens (`of_ctxLe_m342`). -/
theorem Env.RCarryF_m297A.of_lftCtxLe_m342 {L : Finset Lifetime} {Γ Γ' : LftCtx} {Ω : Env}
    (hinv : Env.SimInvariant D Δ Γ [] Ω) (hle : Γ.Le Γ')
    (hX' : ∀ x ∈ Ω.hidden, x ∉ Γ'.live) : Env.RCarryF_m297A D Δ L Γ Ω Γ' Ω := by
  classical
  suffices h : ∀ (N : List Lifetime) (Γ₁ : LftCtx), Env.SimInvariant D Δ Γ₁ [] Ω →
      Γ₁.Le Γ' → (∀ x ∈ Γ'.live, x ∈ Γ₁.live ∨ x ∈ N) → Env.RCarryF_m297A D Δ L Γ₁ Ω Γ' Ω from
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
      refine Env.RCarryF_m297A.of_ctxLe_m342
        ⟨fun c hc => hle₁.2.2 _ _ (.assum hc), fun x hx => ?_⟩ hX hX'
        (fun c _ hl => hle₁.1 _ hl)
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
        refine (Env.RCarryF_m297A.addLive_m342 hi₁ hfresh hzX).trans
          (ih _ (hi₁.addLive hfresh hzX
              (fun c hc hEq => hfresh.1 (hEq ▸ ((by simpa only [Env.consAnonList_nil] using hi₁.upWf :
                Env.UpWf Γ₁ Ω).1 c hc).2)))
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

end BorrowCheck.LLBCA

end
