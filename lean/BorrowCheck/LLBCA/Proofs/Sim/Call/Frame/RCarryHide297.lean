module

public import BorrowCheck.LLBCA.Proofs.Sim.Call.Frame.RCarry297
public import BorrowCheck.LLBCA.Proofs.Sim.Call.Frame.RFormsEntry297
public import BorrowCheck.LLBCA.Proofs.Sim.Call.Frame.CallCarry

/-!
# The reach-tracked carry across a hide (round m297A)

A hide (Reorg-Forget-MutableBorrow; the folds of the fold pass add none, m262B A-HIDE) keeps the
frames below the current one but adds anchor pairs `(β, γ)` onto newly hidden lifetimes `γ ∈ G`
(live, not frozen, not hidden at the source), and hides `G`. A subject at the target whose initial
lifetime is reached from `F` is (`Env.reach_hide_cases_m297A`):
- reached from `F` at the source — a carried subject; its view may be newly hidden (`a ∈ G`),
  then its kill-step at the view is P2-K-W of the source's invariant (`α₀` hidden, `a` neither
  hidden nor frozen);
- in `G` — not hidden at the source, not frozen: `frozen_kill_steps` (O) of the source's invariant
  gives the kill-step at its view, hence at `α₀` (`viewLe`);
- reached from `G` at the source — a member of the source's context: the reach-tracked forms at
  `G` from the source's invariant (`Env.SimInvariant.rForms_m297A`), and P2-K-W for a newly hidden
  view.
Proof-only.
-/

@[expose] public section

namespace BorrowCheck.LLBCA

open BorrowCheck.BC (LftCtx)

variable {D : BC.DeclCtx} {Δ : TyVarCtx}

/-- **Reach across a hide**: along anchor pairs of the target that are pairs of the source or new
    pairs onto `G`, a lifetime reached from `F` is reached from `F` at the source, in `G`, or
    reached from `G` at the source. -/
theorem Env.reach_hide_cases_m297A {Ω Ω' : Env} {F G : Finset Lifetime}
    (hanc : ∀ q ∈ Ω'.anchors, q ∈ Ω.anchors ∨ q.2 ∈ G) {α₀ : Lifetime}
    (hR : α₀ ∈ Ω'.reach F) : α₀ ∈ Ω.reach F ∨ α₀ ∈ G ∨ α₀ ∈ Ω.reach G := by
  obtain ⟨r, hr, hp⟩ := Env.mem_reach.mp hR
  have key : ∀ {η : Lifetime}, Relation.TransGen (Env.AnchorStep Ω') r η →
      η ∈ Ω.reach F ∨ η ∈ G ∨ η ∈ Ω.reach G := by
    intro η h
    induction h with
    | single hs =>
        rcases hanc _ hs.1 with ho | hn
        · exact .inl (Env.mem_reach.mpr ⟨r, hr, .single (Env.anchorStep_iff.mpr ho)⟩)
        · exact .inr (.inl hn)
    | @tail b c _ hs ih =>
        rcases hanc _ hs.1 with ho | hn
        · have hst : Env.AnchorStep Ω b c := Env.anchorStep_iff.mpr ho
          rcases ih with hb | hb | hb
          · obtain ⟨z, hz, hzb⟩ := Env.mem_reach.mp hb
            exact .inl (Env.mem_reach.mpr ⟨z, hz, hzb.tail hst⟩)
          · exact .inr (.inr (Env.mem_reach.mpr ⟨b, hb, .single hst⟩))
          · obtain ⟨z, hz, hzb⟩ := Env.mem_reach.mp hb
            exact .inr (.inr (Env.mem_reach.mpr ⟨z, hz, hzb.tail hst⟩))
        · exact .inr (.inl hn)
  exact key hp

/-- **The reach-tracked carry across a hide** (round m297A): the frames below the current one
    kept, the new anchor pairs onto `G` and the new hidden lifetimes in `G` (live, not frozen, not
    hidden at the source), the context weakened. The new subjects' forms come from the source's
    invariant. -/
theorem Env.RCarryF_m297A.of_hide_m297A {L : Finset Lifetime} {Ξ Ξ' : LftCtx} {Ω Ω' : Env}
    (hinv : Env.SimInvariant D Δ Ξ [] Ω) (hout : Ω'.outFrames = Ω.outFrames)
    {G : Finset Lifetime} (hGl : G ⊆ Ξ.live) (hGf : ∀ z ∈ G, z ∉ Ξ.frozen)
    (hGh : ∀ z ∈ G, z ∉ Ω.hidden)
    (hanc : ∀ q ∈ Ω'.anchors, q ∈ Ω.anchors ∨ q.2 ∈ G)
    (hhid : ∀ a ∈ Ω'.hidden, a ∈ Ω.hidden ∨ a ∈ G)
    (hle : BC.Ctx.Le (Env.hctx Ξ.thaw Ω) (Env.hctx Ξ'.thaw Ω')) :
    Env.RCarryF_m297A D Δ L Ξ Ω Ξ' Ω' := by
  classical
  intro k F _ hsrc
  have hwf : Env.WellFormedAndLive D Δ Ξ Ω := by
    simpa only [Env.consAnonList_nil] using hinv.core.wellFormedAndLive
  have hle₀ : BC.Ctx.Le (Env.hctx Ξ Ω) (Env.hctx Ξ'.thaw Ω') := (Env.hctx_le_thaw Ξ Ω).trans hle
  /- the source's own forms at `G` and its P2-K-W and (O) -/
  have hRG : Env.RFormsS_m297A D Δ (Ω.reach G) Ω.hidden.toFinset (Env.hctx Ξ Ω) Ω := by
    simpa only [Env.consAnonList_nil] using hinv.rForms_m297A hGl hGf
  have hW : Env.FksViewKillProt D Δ Ξ Ω := by
    simpa only [Env.consAnonList_nil] using hinv.fksViewKillProt
  have hO := Call.Env.SimInvariant.callerKillStepsV hinv
  have hvl : ∀ {π : Path} {ℓ : LoanId} {α₀ a : Lifetime} {τ_p_0 τ_p : BC.Ty} {w : Value},
      EnvRead Ω π (.mutBorrow ℓ α₀ (some a) τ_p_0 τ_p w) →
      BC.LftLe (Env.hctx Ξ Ω) (some a) (some α₀) := fun hr => hwf.toWellFormed.viewLe_m107B hr
  /- the new pairs, at the source, at depth 0 -/
  have hN : ∀ x : Option Lifetime, Call.Env.CallerKillStepsV D Δ
      (fun α₀ a => Env.rPair_m297A (Ω'.reach F) Ω'.hidden.toFinset x α₀ a ∧
        ¬ Env.rPair_m297A (Ω.reach F) Ω.hidden.toFinset x α₀ a)
      ((Env.hctx Ξ Ω).killOpt x) Ω := by
    intro x π ℓ α₀ a τ_p_0 τ_p w hr hnv hout hP
    obtain ⟨hP', hnP⟩ := hP
    /- the kill-step at `rSel (hidden Ω')` of a new pair, at the source -/
    have hsel : HasType D Δ ((Env.hctx Ξ Ω).killOpt
        (some (Env.rSel_m297A Ω'.hidden.toFinset α₀ a))) ∅ w τ_p ∨
        (α₀ ∈ Ω.reach F ∧ a ∈ Ω.hidden.toFinset) := by
      have hS' : α₀ ∈ Ω'.reach F := by
        cases x with
        | none => exact hP'.1
        | some y => exact hP'.2
      by_cases hSa : α₀ ∈ Ω.reach F ∧ a ∈ Ω.hidden.toFinset
      · exact .inr hSa
      refine .inl ?_
      /- a newly hidden view: P2-K-W at the source -/
      have hviewW : a ∉ Ω.hidden.toFinset → a ∈ Ω'.hidden.toFinset → α₀ ∈ Ω.hidden.toFinset →
          HasType D Δ ((Env.hctx Ξ Ω).killOpt (some a)) ∅ w τ_p := by
        intro ha ha' hα
        rcases hhid a (List.mem_toFinset.mp ha') with h | h
        · exact absurd (List.mem_toFinset.mpr h) ha
        · exact hW π ℓ α₀ a τ_p_0 τ_p w hr hnv hout hα ha (hGf a h)
      rcases Env.reach_hide_cases_m297A hanc hS' with hS | hG | hRG'
      · /- a carried subject whose view is newly hidden -/
        have ha : a ∉ Ω.hidden.toFinset := fun ha => hSa ⟨hS, ha⟩
        have hα : α₀ ∈ Ω.hidden.toFinset :=
          List.mem_toFinset.mpr (Env.mem_reach.mp hS).mem_hidden
        by_cases ha' : a ∈ Ω'.hidden.toFinset
        · rw [Env.rSel_of_mem_m297A ha']
          exact hviewW ha ha' hα
        · /- not newly hidden either: the pair is not a target pair of `none`; at `some` the
             source covers it -/
          cases x with
          | none => exact absurd hP'.2 ha'
          | some y =>
              exact absurd ⟨hP'.1, hS⟩ hnP
      · /- `α₀ ∈ G`: not hidden at the source, not frozen: (O) at the view -/
        have hv : HasType D Δ ((Env.hctx Ξ Ω).killOpt (some a)) ∅ w τ_p :=
          hO π ℓ α₀ a τ_p_0 τ_p w hr hnv hout ⟨hGh α₀ hG, .inr (hGf α₀ hG)⟩
        by_cases ha' : a ∈ Ω'.hidden.toFinset
        · rwa [Env.rSel_of_mem_m297A ha']
        · rw [Env.rSel_of_not_mem_m297A ha']
          exact (Env.estPair_of_killStep_m107B (hvl hr) hv).2 (Option.some_ne_none _)
      · /- reached from `G` at the source: the source's forms at `G` -/
        have hs := hRG π ℓ α₀ a τ_p_0 τ_p w hr hnv hout hRG'
        have hα : α₀ ∈ Ω.hidden.toFinset :=
          List.mem_toFinset.mpr (Env.mem_reach.mp hRG').mem_hidden
        by_cases ha : a ∈ Ω.hidden.toFinset
        · rw [Env.rSel_of_mem_m297A ha] at hs
          by_cases ha' : a ∈ Ω'.hidden.toFinset
          · rwa [Env.rSel_of_mem_m297A ha']
          · rw [Env.rSel_of_not_mem_m297A ha']
            exact (Env.estPair_of_killStep_m107B (hvl hr) hs).2 (Option.some_ne_none _)
        · rw [Env.rSel_of_not_mem_m297A ha] at hs
          by_cases ha' : a ∈ Ω'.hidden.toFinset
          · rw [Env.rSel_of_mem_m297A ha']
            exact hviewW ha ha' hα
          · rwa [Env.rSel_of_not_mem_m297A ha']
    cases x with
    | none =>
        rcases hsel with hsel | hc
        · rwa [Env.rSel_of_mem_m297A hP'.2] at hsel
        · exact absurd hc hnP
    | some y =>
        obtain ⟨rfl, -⟩ := hP'
        have hdead := Env.lftDead_kill_of_le_m297A (hvl hr)
        rw [BC.LftCtx.kill_eq_of_dead hdead]
        rcases hsel with hsel | hc
        · by_cases ha' : a ∈ Ω'.hidden.toFinset
          · rw [Env.rSel_of_mem_m297A ha'] at hsel
            exact (Env.estPair_of_killStep_m107B (hvl hr) hsel).2 (Option.some_ne_none _)
          · rwa [Env.rSel_of_not_mem_m297A ha'] at hsel
        · exact absurd ⟨rfl, hc.1⟩ hnP
  /- the target pairs: the carried ones, or the new ones -/
  intro x
  have hc := ((hsrc x).iterate_congr_outFrames hout k).mono (fun _ _ h => h) (hle.kill x)
  have hn := ((hN x).iterate_outFrames k).iterate_congr_outFrames hout k |>.mono
    (fun _ _ h => h) (hle₀.kill x)
  refine (hc.or hn).mono (fun α₀ a hP => ?_) (BC.Ctx.Le.refl _)
  by_cases hold : Env.rPair_m297A (Ω.reach F) Ω.hidden.toFinset x α₀ a
  · exact .inl hold
  · exact .inr ⟨hP, hold⟩

end BorrowCheck.LLBCA

end
