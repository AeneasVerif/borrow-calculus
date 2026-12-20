module

public import BorrowCheck.LLBCA.Proofs.Sim.Call.Frame.RCarry297
public import BorrowCheck.LLBCA.Proofs.Sim.Call.Frame.CallCarry
public import BorrowCheck.LLBCA.Proofs.Sim.Call.Frame.CarryR262Subst
public import BorrowCheck.LLBCA.Proofs.Sim.Call.Frame.RFormsEntry297
import all BorrowCheck.LLBCA.Proofs.Sim.Reorg.Substitution

/-!
# The reach-tracked carry across an injective renaming (round m297A)

Reorg-SubstLifetimes, the reveal's normalization and Reorg-RenameHidden rename lifetimes in the
whole environment, injectively, fixing the caller family `L`. A subject at the target is the image
of one at the source (`EnvRead.substLifetimes_inv`); its initial lifetime is reached from `F` at
the target iff its preimage is at the source (`Env.mem_reach_substLifetimes_fix_m262B`), its view
is hidden iff its preimage is; the clauses are transported by `Call.Env.CallerKillStepsV.substCompat`
(component `some y` in the killed context, `LftSubstCompat.kill`, `BC.LftCtx.substLifetimesTight_kill`)
and weakened to the target's context as the outer-view carry does (`Env.hctx_subst_of_extend`).
Proof-only.
-/

@[expose] public section

namespace BorrowCheck.LLBCA

open BorrowCheck.BC (LftCtx)
open Call

variable {D : BC.DeclCtx} {Δ : TyVarCtx}

/-- **The reach-tracked carry across an injective renaming fixing the caller family**
    (round m297A). -/
theorem Env.RCarryF_m297A.substInj_m297A {L : Finset Lifetime} {Ξ : LftCtx} {Ω : Env}
    (σ : Lifetime → Lifetime) [hc : LftSubstCompat σ Ξ.thaw] (hinj : Function.Injective σ)
    (hfix : ∀ a ∈ L, σ a = a) :
    Env.RCarryF_m297A D Δ L Ξ Ω (BC.LftCtx.substLifetimes σ Ξ) (Ω.substLifetimes σ) := by
  classical
  have hsep : LftSubstSep σ Ω.hidden := LftSubstSep.of_injective hinj _
  obtain ⟨hcW, hleW, -, -⟩ := Env.hctx_subst_of_extend (σ := σ) (Γ := Ξ.thaw) (Ω := Ω)
    ⟨LftSubstCompat.extend_sep (fun c hc => absurd hc List.not_mem_nil) hsep, by
      rw [Env.hidden_substLifetimes]
      exact LftSubstCompat.tight_extend_sep (hc := hc) (ηs := Ω.hidden) (C := [])
        (fun c hc => absurd hc List.not_mem_nil) hsep⟩
    (fun c _ _ hnh hm => by
      rw [Env.hidden_substLifetimes] at hm
      obtain ⟨η, hη, he⟩ := List.mem_map.mp hm
      exact hnh ((hsep η hη c.longer he.symm) ▸ hη))
  rw [BC.LftCtx.substLifetimesTight_thaw] at hleW
  intro k F hF h
  have hfF : ∀ a ∈ F, σ a = a := fun a ha => hfix a (hF ha)
  have hS : ∀ a, σ a ∈ (Ω.substLifetimes σ).reach F ↔ a ∈ Ω.reach F := fun a =>
    Env.mem_reach_substLifetimes_fix_m262B hinj hfF
  intro x
  rw [Env.iterate_outFrames_substLifetimes]
  cases x with
  | none =>
      have h' := Env.CallerKillStepsV.substCompat (hcΘ := hcW)
        (P := Env.rPair_m297A ((Ω.substLifetimes σ).reach F)
          (Ω.substLifetimes σ).hidden.toFinset none) σ
        ((h none).mono (fun _ a hP => (hS a).mp hP) (BC.Ctx.Le.refl _))
      exact h'.mono (fun _ _ hP => hP) hleW
  | some y' =>
      by_cases hy : ∃ y, σ y = y'
      · obtain ⟨y, rfl⟩ := hy
        have h' := Env.CallerKillStepsV.substCompat
          (hcΘ := LftSubstCompat.kill (hc := hcW) (some y))
          (P := Env.rPair_m297A ((Ω.substLifetimes σ).reach F)
            (Ω.substLifetimes σ).hidden.toFinset (some (σ y))) σ
          ((h (some y)).mono (fun α₀ _ hP => ⟨hinj hP.1, (hS α₀).mp hP.2⟩)
            (BC.Ctx.Le.refl _))
        rw [@BC.LftCtx.substLifetimesTight_kill σ _ hcW (some y), Option.map_some] at h'
        exact h'.mono (fun _ _ hP => hP) (hleW.kill _)
      · intro π_b ℓ α₀ a τ_p_0 τ_p w hr _ _ hP
        obtain ⟨v₀, -, hv⟩ := EnvRead.substLifetimes_inv σ hr
        obtain ⟨α₀', -, -, -, -, -, he, -⟩ := Value.substLifetimes_eq_mutBorrow hv
        exact absurd ⟨α₀', he.trans hP.1⟩ hy

/-- **The reach-tracked carry across a collapse** of `α` onto `β` (Reorg-CollapseLifetimes; round
    m297A). The hidden lifetimes are fixed, a subject of the target is the image of one of the
    source with the same initial lifetime; an anchor path of the target from `F` is the image of
    one of the source from `F` or from `α` (`Env.transGen_anchorStep_subst_back_m262B`): the
    subjects reached from `α` are members of the source's context (`α` live, not frozen, not
    hidden), whose forms the source's invariant gives (`Env.SimInvariant.rForms_m297A`). Round
    m342B: `α` need not be live — a lifetime neither live nor hidden anchors no fold
    (`Env.AllValidLifetimes.anchor_ne`), so then nothing is reached from it. -/
theorem Env.RCarryF_m297A.collapse_m297A {L : Finset Lifetime} {Γ : LftCtx} {Ω : Env}
    {σ : Lifetime → Lifetime} {α β : Lifetime} (hmap : σ α = β)
    (heq : BC.LftEq Γ (some α) (some β)) (hnot : α ∉ Γ.frozen)
    (hfix : ∀ a ≠ α, σ a = a) (hαH : α ∉ Ω.hidden) (hβH : β ∉ Ω.hidden)
    (hinv : Env.SimInvariant D Δ Γ [] Ω) (hL : L ⊆ Γ.frozen) :
    Env.RCarryF_m297A D Δ L Γ Ω (BC.LftCtx.substLifetimes σ Γ) (Ω.substLifetimes σ) := by
  classical
  have heq' : BC.LftEq Γ.thaw (some α) (some β) :=
    ⟨(BC.Ctx.Le.thaw_self Γ).lftLe heq.1, (BC.Ctx.Le.thaw_self Γ).lftLe heq.2⟩
  have hc : LftSubstCompat σ Γ.thaw := LftSubstCompat.of_collapse hmap heq' hfix
  obtain ⟨hfixH, hpreH⟩ := collapse_fixesHidden hmap hfix hαH hβH
  have hsep : LftSubstSep σ Ω.hidden := fun η hη y he => hpreH η hη y (he.trans (hfixH η hη))
  obtain ⟨hcW, hleW, -, -⟩ := Env.hctx_subst_of_extend (σ := σ) (Γ := Γ.thaw) (Ω := Ω)
    ⟨LftSubstCompat.extend_sep (fun c hc => absurd hc List.not_mem_nil) hsep, by
      rw [Env.hidden_substLifetimes]
      exact LftSubstCompat.tight_extend_sep (hc := hc) (ηs := Ω.hidden) (C := [])
        (fun c hc => absurd hc List.not_mem_nil) hsep⟩
    (fun c _ _ hnh hm => by
      rw [Env.hidden_substLifetimes] at hm
      obtain ⟨η, hη, he⟩ := List.mem_map.mp hm
      exact hnh ((hsep η hη c.longer he.symm) ▸ hη))
  rw [BC.LftCtx.substLifetimesTight_thaw] at hleW
  have hwf : Env.WellFormedAndLive D Δ Γ Ω := by
    simpa only [Env.consAnonList_nil] using hinv.core.wellFormedAndLive
  have hmH : ∀ a, σ a ≠ a → σ a ∉ Ω.hidden := fun a ha => by
    have ha' : a = α := Classical.byContradiction fun h => ha (hfix a h)
    subst ha'
    rw [hmap]
    exact hβH
  /- a hidden lifetime of the target is hidden at the source, and fixed -/
  have hHid : ∀ a, σ a ∈ (Ω.substLifetimes σ).hidden.toFinset → a ∈ Ω.hidden.toFinset ∧ σ a = a := by
    intro a ha
    rw [Env.hidden_substLifetimes, List.mem_toFinset, List.mem_map] at ha
    obtain ⟨b, hb, he⟩ := ha
    have hb' : σ b = b := hfixH b hb
    have hab : a = b := hpreH b hb a (he.symm.trans hb')
    subst hab
    exact ⟨List.mem_toFinset.mpr hb, hb'⟩
  intro k F hF h
  have hfF : ∀ a ∈ F, σ a = a := fun a ha =>
    hfix a fun he => hnot (he ▸ hL (hF ha))
  /- the subjects of the target, pulled back: reached from `F` or from `α` at the source -/
  have hS : ∀ a, σ a ∈ (Ω.substLifetimes σ).reach F → a ∈ Ω.reach F ∪ Ω.reach {α} := by
    intro a ha
    have haH := (Env.mem_reach.mp ha).mem_hidden
    obtain ⟨-, haσ⟩ := hHid a (List.mem_toFinset.mpr haH)
    obtain ⟨r, hr, hp⟩ := Env.mem_reach.mp ha
    rw [haσ] at hp
    obtain ⟨x, hx, hpx⟩ := Env.transGen_anchorStep_subst_back_m262B hfixH hmH hp
    by_cases hxα : x = α
    · subst hxα
      exact Finset.mem_union_right _ (Env.mem_reach.mpr ⟨x, Finset.mem_singleton_self _, hpx⟩)
    · rw [hfix x hxα] at hx
      subst hx
      exact Finset.mem_union_left _ (Env.mem_reach.mpr ⟨x, hr, hpx⟩)
  /- the source's own forms at `{α}`, at depth `k` -/
  have hRα : Env.RFormsX_m297A D Δ (Ω.reach {α}) Ω.hidden.toFinset (Env.hctx Γ Ω) Ω := by
    by_cases hαl : α ∈ Γ.live
    · have hS₀ : Env.RFormsS_m297A D Δ (Ω.reach {α}) Ω.hidden.toFinset (Env.hctx Γ Ω) Ω := by
        simpa only [Env.consAnonList_nil] using
          hinv.rForms_m297A (F := {α}) (Finset.singleton_subset_iff.mpr hαl)
            (fun z hz => by rw [Finset.mem_singleton.mp hz]; exact hnot)
      exact hS₀.toX fun hr => hwf.toWellFormed.viewLe_m107B hr
    · have hne := Env.AllValidLifetimes.anchor_ne hwf.allLive hαl hαH
      have hR0 : Ω.reach {α} ⊆ Ω.reach ∅ := Env.reach_subset_of_sources fun p hp hm =>
        absurd (Finset.mem_singleton.mp hm) (hne p hp)
      have hS₀ : Env.RFormsS_m297A D Δ (Ω.reach {α}) Ω.hidden.toFinset (Env.hctx Γ Ω) Ω :=
        ⟨fun _ _ _ _ _ _ _ _ _ _ hs => by
            obtain ⟨ζ, hζ, -⟩ := Env.mem_reach.mp (hR0 hs)
            exact absurd hζ (Finset.notMem_empty ζ),
          fun _ _ _ _ _ _ _ _ _ _ hs => by
            obtain ⟨ζ, hζ, -⟩ := Env.mem_reach.mp (hR0 hs)
            exact absurd hζ (Finset.notMem_empty ζ)⟩
      exact hS₀.toX fun hr => hwf.toWellFormed.viewLe_m107B hr
  have hcomb : Env.RFormsX_m297A D Δ (Ω.reach F ∪ Ω.reach {α}) Ω.hidden.toFinset
      (Env.hctx Γ.thaw Ω) (Env.outFrames^[k] Ω) := by
    intro x
    have h₂ := ((hRα x).iterate_outFrames k).mono (fun _ _ hP => hP)
      ((Env.hctx_le_thaw Γ Ω).kill x)
    refine ((h x).or h₂).mono (fun α₀ a hP => ?_) (BC.Ctx.Le.refl _)
    cases x with
    | none => exact Finset.mem_union.mp hP
    | some y =>
        rcases Finset.mem_union.mp hP.2 with h₁ | h₁
        · exact .inl ⟨hP.1, h₁⟩
        · exact .inr ⟨hP.1, h₁⟩
  intro x
  rw [Env.iterate_outFrames_substLifetimes]
  cases x with
  | none =>
      have h' := Env.CallerKillStepsV.substCompat (hcΘ := hcW)
        (P := Env.rPair_m297A ((Ω.substLifetimes σ).reach F)
          (Ω.substLifetimes σ).hidden.toFinset none) σ
        ((hcomb none).mono (fun _ a hP => hS a hP) (BC.Ctx.Le.refl _))
      exact h'.mono (fun _ _ hP => hP) hleW
  | some y' =>
      by_cases hy : y' ∈ Ω.hidden.toFinset
      · have hyσ : σ y' = y' := hfixH y' (List.mem_toFinset.mp hy)
        have h' := Env.CallerKillStepsV.substCompat
          (hcΘ := LftSubstCompat.kill (hc := hcW) (some y'))
          (P := Env.rPair_m297A ((Ω.substLifetimes σ).reach F)
            (Ω.substLifetimes σ).hidden.toFinset (some y')) σ
          ((hcomb (some y')).mono (fun α₀ _ hP => by
              have hα₀ := hHid α₀ (List.mem_toFinset.mpr (Env.mem_reach.mp hP.2).mem_hidden)
              exact ⟨hα₀.2.symm.trans hP.1, hS α₀ hP.2⟩)
            (BC.Ctx.Le.refl _))
        rw [@BC.LftCtx.substLifetimesTight_kill σ _ hcW (some y'), Option.map_some, hyσ] at h'
        exact h'.mono (fun _ _ hP => hP) (hleW.kill _)
      · intro π_b ℓ α₀ a τ_p_0 τ_p w hr _ _ hP
        obtain ⟨rfl, hS'⟩ := hP
        obtain ⟨v₀, -, hv⟩ := EnvRead.substLifetimes_inv σ hr
        obtain ⟨α₀', -, -, -, -, -, he, -⟩ := Value.substLifetimes_eq_mutBorrow hv
        subst he
        obtain ⟨h₁, h₂⟩ := hHid α₀' (List.mem_toFinset.mpr (Env.mem_reach.mp hS').mem_hidden)
        exact absurd (by rw [h₂]; exact h₁) hy

end BorrowCheck.LLBCA

end
