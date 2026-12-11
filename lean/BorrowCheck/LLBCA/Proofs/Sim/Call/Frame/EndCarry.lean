module

public import BorrowCheck.LLBCA.Proofs.Sim.Call.Frame.GiveBackCarry
public import BorrowCheck.LLBCA.Proofs.Sim.Call.Frame.RevealEndOrc
public import BorrowCheck.LLBCA.Proofs.Sim.Call.Frame.ContainerCover
public import BorrowCheck.LLBCA.Proofs.Sim.Call.Frame.PendingQRun
public import BorrowCheck.LLBCA.Proofs.Sim.Call.Frame.RBCyclicBelow
public import BorrowCheck.LLBCA.Proofs.Sim.Call.Frame.R3PmbDeadAll
public import BorrowCheck.LLBCA.Proofs.Sim.Call.Frame.CyclicConvert
public import BorrowCheck.LLBCA.Proofs.Sim.Call.Frame.CallerKillStepsV
public import BorrowCheck.LLBCA.Proofs.Sim.Call.Framing.Reorganization.NamedCleanupFrame
public import BorrowCheck.LLBCA.Proofs.Sim.Reorg.EndLifetimes.Core.FksLower
public import BorrowCheck.LLBCA.Proofs.Sim.Reorg.EndLifetimes.Preservation.CheckedTrace
public import BorrowCheck.LLBCA.Proofs.Sim.Reorg.EndLifetimes.SharedBorrows.EndShrBorrowsReorg
public import BorrowCheck.LLBCA.Proofs.Sim.Reorg.EndLifetimes.EndCarryStored
public import BorrowCheck.LLBCA.Proofs.Sim.Call.Frame.PathElemCases
public import BorrowCheck.LLBCA.Proofs.Sim.Call.Frame.CallerEvidence
public import BorrowCheck.LLBCA.Proofs.Sim.Call.Frame.AnchEndCarry
public import BorrowCheck.LLBCA.Proofs.Sim.Call.Frame.O1Class239
import all BorrowCheck.LLBCA.Proofs.Sim.Reorg.EndLifetimes.Core.FksExit

/-!
# The kill-step carry across the cleanup run of Reorg-EndLifetimes

The callee's runtime `ReorgEnd` steps may rewrite the frames of its callers. A lowering step
writes one node, and the lifetime it drops is dead in the step's context, hence in every reference
context whose live lifetimes are frozen (`no_outlive_frozen`); the lowering lemmas of
`KillStepsOuter.lean` then apply at the depth of the write (`EnvWrite.iterate_outFrames`). The
moving steps lower the written nodes too, and the moved content is re-typed from the state the
step reaches (`GiveBackCarry.lean`, `ContainerCover.lean`); MB-Keep takes the live form of the
kept borrow from the state the step reaches. Proof-only.
-/

@[expose] public section

namespace BorrowCheck.LLBCA.Call

theorem Env.CyclicSetsEq.iterate_outFrames {Ω Ω' : Env} (h : Env.CyclicSetsEq Ω Ω') (k : Nat) :
    Env.CyclicSetsEq (Env.outFrames^[k] Ω) (Env.outFrames^[k] Ω') := by
  induction k generalizing Ω Ω' with
  | zero => exact h
  | succ k ih =>
      simp only [Function.iterate_succ_apply]
      exact ih h.outFrames

/-- **The carry up to the sets of the cyclic values** (`Reorg-EnlargeCyclicSets`). -/
theorem Env.KillCarry.of_cyclicSetsEq {D : BC.DeclCtx} {Δ : TyVarCtx} {L Φ : Nat → Finset Lifetime}
    {Ω Ω' : Env} {Ξ : BC.LftCtx} (h : Env.CyclicSetsEq Ω Ω') : Env.KillCarry D Δ L Φ Ξ Ω Ξ Ω' := by
  refine Env.KillCarry.ofOld ⟨fun k F _ hk => ?_, fun k F _ hk => ?_, fun k F _ hk x v' hm => ?_,
    .ofReal (Env.KillStepsCarryV.of_pairs_m290B fun k _ _ hk => ?_), fun k F _ hb hA => ?_⟩
    (Env.OuterFormsCarry.touch_TODO (.cyclicSetsEq h))
  case refine_5 =>
    /- the anchor carry (round m167B): a root of `Ω'` is one of `Ω` up to the cyclic sets, with
       the same BC view and initial lifetimes, and the peeled per-root form is blind to the cyclic
       sets (`Value.AnchStoredP_m155I.of_eraseCyclicSets`) -/
    have hmono : F ∪ Ω.reach F ⊆ F ∪ Ω'.reach F :=
      Finset.union_subset_union subset_rfl
        (Env.reach_mono_of_anchors subset_rfl fun p hp => by rwa [Env.anchors, h.folds])
    have back : ∀ x v', (BC.Binder.named x, v') ∈ (Env.outFrames^[k + 1] Ω').bindings →
        ∃ v, (BC.Binder.named x, v) ∈ (Env.outFrames^[k + 1] Ω).bindings ∧
          v'.eraseCyclicSets = v.eraseCyclicSets := by
      intro x v' hm
      have hk' := Env.CyclicSetsEq.iterate_outFrames h (k + 1)
      have hm' : (BC.Binder.named x, v'.eraseCyclicSets) ∈
          (Env.outFrames^[k + 1] Ω').eraseCyclicSets.bindings := by
        rw [Env.eraseCyclicSets_bindings]
        exact List.mem_map.mpr ⟨_, hm, rfl⟩
      rw [← hk', Env.eraseCyclicSets_bindings] at hm'
      obtain ⟨⟨b, v⟩, hv, he⟩ := List.mem_map.mp hm'
      simp only [Prod.mk.injEq] at he
      obtain ⟨rfl, he⟩ := he
      exact ⟨v, hv, he.symm⟩
    refine ⟨fun x v' hm => ?_, fun x v' hm => ?_⟩
    · obtain ⟨v, hv, he⟩ := back x v' hm
      have hi : v'.initLfts = v.initLfts := by
        rw [← Value.initLfts_eraseCyclicSets v', he, Value.initLfts_eraseCyclicSets]
      have ht : v'.toBC = v.toBC := by
        rw [← Value.toBC_eraseCyclicSets v', he, Value.toBC_eraseCyclicSets]
      rw [hi, ht]
      exact (hb x v hv).trans hmono
    · obtain ⟨v, hv, he⟩ := back x v' hm
      exact ((hA x v hv).of_eraseCyclicSets he).mono hmono
  case refine_1 =>
    simp only [h.hctx Ξ.thaw]
    exact hk.of_cyclicSetsEq (Env.CyclicSetsEq.iterate_outFrames h k)
  case refine_2 =>
    simp only [h.hctx Ξ.thaw]
    exact hk.of_cyclicSetsEq (Env.CyclicSetsEq.iterate_outFrames h k)
  case refine_4 =>
    simp only [h.hctx Ξ.thaw]
    exact hk.of_cyclicSetsEq (Env.CyclicSetsEq.iterate_outFrames h k)
  case refine_3 =>
    have hk' := Env.CyclicSetsEq.iterate_outFrames h (k + 1)
    have hm' : (BC.Binder.named x, v'.eraseCyclicSets) ∈
        (Env.outFrames^[k + 1] Ω').eraseCyclicSets.bindings := by
      rw [Env.eraseCyclicSets_bindings]
      exact List.mem_map.mpr ⟨_, hm, rfl⟩
    rw [← hk', Env.eraseCyclicSets_bindings] at hm'
    obtain ⟨⟨b, v⟩, hv, he⟩ := List.mem_map.mp hm'
    simp only [Prod.mk.injEq] at he
    obtain ⟨rfl, he⟩ := he
    have hi : v'.initLfts = v.initLfts := by
      rw [← Value.initLfts_eraseCyclicSets v', ← he, Value.initLfts_eraseCyclicSets]
    rw [hi]
    refine (hk x v hv).trans (Finset.union_subset_union subset_rfl
      (Env.reach_mono_of_anchors subset_rfl fun p hp => ?_))
    rwa [Env.anchors, h.folds]

/-- **The carry across a write keeping the hidden lifetimes**, given the step on the outer frames
    at the depth of the write. -/
theorem Env.KillStepsCarry.of_write {D : BC.DeclCtx} {Δ : TyVarCtx} {L Φ : Nat → Finset Lifetime}
    {Ω Ω' : Env} {Ξ : BC.LftCtx} {π : Path} {old new : Value} (hr : EnvRead Ω π old)
    (hw : EnvWrite Ω π new Ω') (hK : Env.hctx Ξ Ω = Env.hctx Ξ Ω')
    (hvw : Env.VariantsWf D Δ Ω)
    (hstep : ∀ (F : Finset Lifetime) (E E' : Env) (π' : Path),
      EnvRead E π' old → EnvWrite E π' new E' → Env.VariantsWf D Δ E →
      Env.KillStepsOutside D Δ (Env.hctx Ξ Ω).thaw F Ω.hidden E →
      Env.KillStepsOutside D Δ (Env.hctx Ξ Ω).thaw F Ω.hidden E') :
    Env.KillStepsCarry D Δ L Φ Ξ Ω Ξ Ω' := by
  intro k F _ hk
  rcases EnvWrite.iterate_outFrames hr hw k with heq | ⟨π', hr', hw'⟩
  · rw [heq]
    exact Env.KillStepsOutside.ofRun hK hk.toRun
  · refine Env.KillStepsOutside.ofRun hK (hstep F _ _ π' hr' hw' ?_ hk.toRun)
    intro ρ u hu
    obtain ⟨ρ', hu'⟩ := EnvRead.of_iterate_outFrames k hu
    exact hvw ρ' u hu'

/-- A lifetime dead in the context of a cleanup run is dead in its thawed form, with fewer hidden
    lifetimes. -/
theorem lftDead_of_end {Ξ : BC.LftCtx} {X Y : List Lifetime} (hY : ∀ a ∈ Y, a ∈ X)
    {α : Option Lifetime} (hd : BC.LftDead (Ξ.extend X []) α) : BC.LftDead (Ξ.thaw.extend Y []) α :=
  ((BC.Ctx.Le.extend_thaw Ξ X).trans (BC.Ctx.Le.extend_nil_subset Ξ.thaw hY)).lftDead hd

/-- **The outer-view clauses below a same-shape rewrite**, from the source's: a borrow strictly
    below the written node is one of the source with the same value and visibility; the written
    node itself is not a live mutable borrow. -/
theorem Env.CallerKillStepsVBelow.of_sameShape {D : BC.DeclCtx} {Δ : TyVarCtx}
    {P : Lifetime → Lifetime → Prop} {Θ : BC.LftCtx} {Ω Ω' : Env} {π : Path} {old new : Value}
    (h : Env.CallerKillStepsV D Δ P Θ Ω) (hr : EnvRead Ω π old) (hw : EnvWrite Ω π new Ω')
    (hs : old.SameShape new)
    (hno : ∀ ℓ α₀ a τ_p_0 τ_p w, new ≠ .mutBorrow ℓ α₀ (some a) τ_p_0 τ_p w) :
    Env.CallerKillStepsVBelow D Δ P Θ Ω' π := by
  intro S ℓ α₀ a τ_p_0 τ_p w hx hnv hout hP
  obtain ⟨v₁, hv₁, hrx⟩ := EnvRead.split (π₀ := π.projs) (pos := π.pos) hx
  obtain rfl := EnvRead.det hv₁ hw.read_written
  cases S with
  | nil => exact absurd (Read.det hrx (.base rfl rfl)).symm (hno ℓ α₀ a τ_p_0 τ_p w)
  | cons e S =>
      have hout₀ : Ω.OutsideCurFrame (π ++ (e :: S)) := by
        cases hw with
        | base _ _ hΩ =>
            subst hΩ
            unfold Env.OutsideCurFrame at hout ⊢
            rw [Env.curFrame_bindings_length_update] at hout
            exact hout
      exact h _ ℓ α₀ a τ_p_0 τ_p w (EnvRead.append hr (hs.read.mp hrx))
        (fun hv => hnv ((hw.visiblePath_below hr hs e S).mpr hv)) hout₀ hP

/-- **The outer-view carry across a same-shape lowering** (the lowerings and MB-Keep): the
    clauses below the written node are the source's (`Env.CallerKillStepsVBelow.of_sameShape`). -/
theorem Env.KillStepsCarryV.sameShape {D : BC.DeclCtx} {Δ : TyVarCtx}
    {L Φ : Nat → Finset Lifetime} {Ξ : BC.LftCtx} {Ω Ω' : Env} {π : Path} {old new : Value}
    (hr : EnvRead Ω π old) (hw : EnvWrite Ω π new Ω')
    (hsub : ∀ Α, BC.Subtype D Δ.toBC (Env.hctx Ξ.thaw Ω) Α new.toBC old.toBC)
    (hK : Env.hctx Ξ Ω = Env.hctx Ξ Ω') (hs : old.SameShape new)
    (hno : ∀ ℓ α₀ a τ_p_0 τ_p w, new ≠ .mutBorrow ℓ α₀ (some a) τ_p_0 τ_p w)
    (hvw : Env.VariantsWf D Δ Ω) :
    Env.KillStepsCarryV D Δ L Φ Ξ Ω Ξ Ω' := Env.KillStepsCarryV.of_pairs_m290B fun k _ _ hk => by
  have hk' := hk.mono (fun _ _ => id) (Env.hctx_thaw_le_run Ξ Ω)
  refine (Env.CallerKillStepsV.iterate_write k hr hw
    (fun Α => (hsub Α).mono (Env.hctx_thaw_le_run Ξ Ω)) (.inl hvw) (fun π' hp hq _ => ?_) hk').mono
    (fun _ _ => id) (Env.hctx_run_le_thaw hK)
  obtain ⟨hr', hw'⟩ := EnvWrite.iterate_outFrames_at hr hw k hp hq
  exact Env.CallerKillStepsVBelow.of_sameShape hk' hr' hw' hs hno

/-- A moving write's site read at depth `k` outside its frame (`Env.ContainerLive`'s premise) is a
    caller position of the state the write reaches (`reports/bc3-atk-landing.md` X1): at depth
    `0` by the premise itself, deeper by the frame offset. -/
theorem Env.caller_of_moving_ec {Ω₁ Ω' : Env} {π_w : Path} {new : Value}
    (hw : EnvWrite Ω₁ π_w new Ω') :
    ∀ (k : Nat) {p : Nat}, p + Env.outOffset k Ω₁ = π_w.pos →
      (Env.outFrames^[k] Ω').curFrame.bindings.length ≤ p →
      Ω'.curFrame.bindings.length ≤ π_w.pos
  | 0, p, hp, ho => by
      simp only [Env.outOffset, Nat.add_zero, Function.iterate_zero, id] at hp ho
      omega
  | k + 1, p, hp, _ => by
      have h1 := EnvWrite.outOffset_eq hw 1
      simp only [Env.outOffset, Nat.add_zero] at h1 hp
      omega

/-- **The carry across a step of the cleanup run.** The lowerings carry by the lemmas of
    `KillStepsOuter.lean`. The moving steps carry by `Env.KillCarry.one_write` /
    `Env.KillCarry.two_writes`, the moved content being re-typed from the state the step reaches
    (`htgt`, `Env.CallerKillStepsBelow.of_facts`), below a typed container from the cover of the
    loan given back into (`Env.CallerContainerBelow.of_write`). MB-Keep carries by
    `Env.KillStepsOutside.mutBorrowKeep`, the live form of the kept borrow being its clause in the
    state the step reaches, where its current lifetime is `∅`. The carried covers of
    `outer_revealed_covered` survive every write off the written subtree
    (`Env.RevealPayload.write`); below a written leaf or a written value keeping the tracked hard
    lifetimes of the replaced node they are those of the replaced node
    (`Env.RevealPayload.envWrite_hardIn`), below a swapped head they are those of the same
    children (`Env.RevealPayload.swap`), below a moving site they are the cover, in the callee's
    own `outer_revealed_covered` of the run (`horc`), of the loan given back into
    (`Env.RevealPayload.write_orc`), and a cyclic conversion relabels them
    (`Env.RevealPayload.cyclicConvert`).
    Round m33 (F-a1, `reports/bc3-w2-m33.md`): the kill-steps are carried with pending live forms
    (`Env.KillCarryQ`): the source's pending positions `Pd` stay pending, and the step adds the
    positions of its landed live-viewed subjects inside a folded value not hiding their initial
    lifetime (`Env.LandedAtM33`), whose live form fails during the run (crate `AtkF15GB`) and is
    released by the post-phase walk (`Call.Env.pendingRunLanded_m49w3` and `Env.PostWalkStep.walkStepQ_m163B`). -/
theorem Env.KillCarry.reorgEndStep {D : BC.DeclCtx} {Δ : TyVarCtx} {L Φ : Nat → Finset Lifetime}
    {Ξ : BC.LftCtx} {Ω Ω' : Env}
    (hwf : Env.WellFormed D Δ (Env.hctx Ξ Ω) Ω true)
    (htgt : Env.CleanupFacts D Δ (Env.hctx Ξ Ω) Ω')
    (hcont : ∀ p ∈ Ω'.bindings, p.2.AnchorsContained (Env.hctx Ξ Ω))
    (hstep : DirectReorgEnd D Δ (Env.hctx Ξ Ω) Ω Ω')
    (hhid : ∀ a ∈ Ω'.hidden, a ∈ Ω.hidden)
    {Γs : BC.LftCtx} {Alpha : Finset Lifetime} (hΞ : Ξ = Γs.kill Alpha)
    (hgroup : BC.NoOutliveFrozen Γs Alpha) {Γf : BC.LftCtx} (hF : Env.OuterFramesFrozen Γf Ω)
    (hfl : ∀ a ∈ Γf.frozen, a ∈ Γs.frozen ∨ a ∈ Ω.hidden)
    (hC : Ω.OuterCycleFree) (horc : Env.OuterRevealedCoveredAt D Δ Ξ Ω.hidden (Env.hctx Ξ Ω) Ω)
    (hvf : Env.VarFrozenAt Φ Ω') (hpmb : Env.PmbDeadAllIn (Env.hctx Ξ Ω) Ω')
    {Ω₀ Ω_b Ω_f : Env} {Ω'_r : BC.Env}
    (hinv₀ : Env.SimInvariant D Δ Γs [] Ω₀)
    (hbatch : ShrEnvEnd (Env.hctx (Γs.kill Alpha) Ω₀) Ω₀ Ω_b)
    (hpre : ReorgEnd.Checked D Δ (Env.hctx (Γs.kill Alpha) Ω₀) Ω_b Ω)
    (hpost : ReorgEnd.Checked D Δ (Env.hctx (Γs.kill Alpha) Ω₀) Ω Ω_f)
    (hinvf : Env.ReorgInvariant D Δ Γs Alpha Ω'_r Ω_f)
    (hanon : Env.AnonDroppable D Δ (Env.hctx Ξ Ω) Ω)
    (hFp : ∀ a ∈ Γf.frozen, a ∈ Γs.frozen ∨ a ∈ Env.prot Γs Ω₀)
    (hvar : ∀ b ∈ Ω.bindings, ∀ {P : PathElems} {name : String} {w : Value},
      Read b.2 P (.var name w) → w.Frozen (Env.frozenCtx Γs.frozen))
    (hpostT : ∃ (Γ₀ : BC.LftCtx) (A₀ : Finset Lifetime) (Ω_r : BC.Env),
      Env.hctx Ξ Ω = Env.hctx (Γ₀.kill A₀) Ω' ∧ Env.ReorgInvariant D Δ Γ₀ A₀ Ω_r Ω')
    {Ω_rs : BC.Env} (hsri : Env.ReorgInvariant D Δ Γs Alpha Ω_rs Ω)
    (hsrcF : Env.PhaseOuterFacts D Δ Γs Alpha Ω) (Pd : Nat → Path → Prop)
    (hanch : Env.AnchCarryP_m155I L Ω Ω') :
    Env.KillCarryQ D Δ L Φ Ξ Ω Ξ Ω' Pd (Env.PdStepM33 D Δ (Env.hctx Ξ Ω) Ω Ω' Pd) := by
  have hD : D.WellFormed := hwf.declsWf
  have hvwΩ : Env.VariantsWf D Δ Ω := hwf.variantsWf
  have hPdL : ∀ k ρ, Pd k ρ → Env.PdStepM33 D Δ (Env.hctx Ξ Ω) Ω Ω' Pd k ρ :=
    fun _ _ h => .inl h
  /- E2 at the step's source (round 30): the endable source of each give-back's landed value,
     from the run's own reorganization invariant and outer-frame facts at the source
     (`Call.Env.LandingSource_oft.of_phase`); the cases of `Call.Env.GiveBackOpen_oft` by the
     run-carried `outer_revealed_covered` at the caller landing place (round 34,
     `Call.Env.GiveBackOpen_oft.evidence_ce`) -/
  have hland : ∀ {Ω₁ : Env} {π : Path} {nv : Value},
      Env.GiveBackLast_oft D Δ (Env.hctx Ξ Ω) Ω Ω' Ω₁ π nv →
        Ω'.curFrame.bindings.length ≤ π.pos →
        Env.LandingSource_oft D Δ (Env.hctx Ξ Ω) nv := fun hgb hcaller => by
    subst hΞ
    exact Env.LandingSource_oft.of_phase hsri hsrcF hgb
      (fun hop hn => hop.evidence_ce hsri hsrcF horc hcaller hn)
  have hext : (Env.hctx Ξ Ω).extend Ω.hidden [] = Env.hctx Ξ Ω :=
    BC.LftCtx.extend_nil_of_live fun x hx => (Env.hctx_live_mem_iff Ξ Ω x).2 (Or.inr hx)
  have hwfb := hwf.bindingsWf
  simp only [Env.hctx_idem] at hwfb
  have readV : ∀ {π : Path} {v : Value}, EnvRead Ω π v →
      ∃ Α : BC.LftSet, v.WellFormed D Δ (Env.hctx Ξ Ω) Α true := fun hr => by
    obtain ⟨Α, hv⟩ := hwf.readValue_hctx hr
    simp only [Env.hctx_idem] at hv
    exact ⟨Α, hv⟩
  have hdead : ∀ {α : Option Lifetime}, BC.LftDead (Env.hctx Ξ Ω) α →
      BC.LftDead (Env.hctx Ξ.thaw Ω) α :=
    fun hd => (Env.hctx_le_thaw Ξ Ω).lftDead hd
  have hK : Env.hctx Ξ Ω = Env.hctx Ξ Ω' :=
    (id (ReorgEnd.hctx_eq (D := D) (Δ := Δ) (Relation.ReflTransGen.single hstep))).symm
  have htgt' : Env.CleanupFacts D Δ ((Env.hctx Ξ Ω).extend Ω.hidden []) Ω' := by
    rw [hext]
    exact htgt
  have hpmb' : ∀ p ∈ Ω'.bindings, p.2.PmbDeadAll ((Env.hctx Ξ Ω).extend Ω.hidden []) :=
    fun p hp => by
      rw [hext]
      exact hpmb p.1 p.2 hp
  /- the fold anchors of the state reached are closed in the run context `Γ^Ω`, which is `Γ^Ω'`
     (`Env.anchorClosed_of_mem`), and contained there (`hidden_wf_end`) -/
  have hA : Env.AnchorFacts ((Env.hctx Ξ Ω).extend Ω.hidden []) Ω' := by
    rw [hext]
    intro p hp
    refine ⟨?_, hcont p hp⟩
    rw [hK]
    exact Env.anchorClosed_of_mem (b := p.1) hp
  /- a give-back into a loan covered by the run's `outer_revealed_covered`, in the run context -/
  have coverOf : ∀ {Ω₀ : Env} {π : Path} {n : Value},
      Env.OuterRevealedCoveredAt D Δ Ξ Ω.hidden (Env.hctx Ξ Ω) Ω₀ →
      (∀ ℓ α₀ α τ_p_0 τ_p w, n ≠ .mutBorrow ℓ α₀ α τ_p_0 τ_p w) →
      (∀ x root, (BC.Binder.named x, root) ∈ Ω₀.outFrames.bindings → Read root π.projs n →
        ¬ root.VisibleAlong π.projs ∧
          ((∃ a ∈ n.hardInitLfts, a ∉ Ξ.frozen ∧ a ∉ Ω.hidden) ∨ n.EscapedAt root π.projs)) →
      ∀ nv, Env.MovingWrite D Δ (Env.hctx Ξ Ω) Ω.hidden Ω₀ π n nv := by
    intro Ω₀ π n horc₀ hn hob nv
    have hfz : ∀ {a : Lifetime}, a ∉ Ξ.frozen → a ∉ Ω.hidden → a ∉ (Env.hctx Ξ Ω).frozen :=
      fun h₁ h₂ h => by
        rw [Env.hctx_frozen] at h
        rcases Finset.mem_union.mp h with h | h
        · exact h₁ h
        · exact h₂ (List.mem_toFinset.mp (Env.frz_subset_hidden Ξ Ω h))
    refine .inl ⟨hn, fun x root Q₀ e R y c u hm hvis hy hct hyc hu hfree hmb hob' => ?_,
      fun x root hm hrd => (hob x root hm hrd).imp_right
        (Or.imp_left fun ⟨a, ha, h₁, h₂⟩ => ⟨a, ha, hfz h₁ h₂, h₂⟩)⟩
    rw [hext]
    exact horc₀ x root Q₀ e R y c u hm hvis hy hct hyc hu hfree hmb
      (hob'.imp_left fun ⟨a, ha, h₁, h₂⟩ =>
        ⟨a, ha, fun h => h₁ (by rw [Env.hctx_frozen]; exact Finset.mem_union_left _ h), h₂⟩)
  /- The clauses below the moving site the last write of the step rewrites, in the state it
     reaches: re-typed from the forgettability of their context, below a typed container from the
     cover of the loan given back into (`Env.CallerContainerBelow.of_write`). -/
  have hbelow : ∀ (π_w : Path) (v_w : Value) (Ω₁ : Env) (new : Value), EnvRead Ω₁ π_w v_w →
      EnvWrite Ω₁ π_w new Ω' → Env.VariantsWf D Δ Ω₁ →
      (∀ Α, BC.Subtype D Δ.toBC (Env.hctx Ξ.thaw Ω) Α new.toBC v_w.toBC) →
      (∀ k, Env.outOffset k Ω₁ = Env.outOffset k Ω) →
      Env.MovingWrite D Δ (Env.hctx Ξ Ω) Ω.hidden Ω₁ π_w v_w new →
      Env.MovingWriteProv D Δ (Env.hctx Ξ Ω) Ω Ω' Ω₁ π_w new →
      Env.KillCarryBelowQ D Δ L Φ Ξ Ω Ω' π_w Pd (Env.PdStepM33 D Δ (Env.hctx Ξ Ω) Ω Ω' Pd) := by
    intro π_w v_w Ω₁ new hr₁ hw hv₁ hsub hoff hcase hprov k F hF hsrc π' hp hq
    have hp' : π'.pos + Env.outOffset k Ω₁ = π_w.pos := by rw [hoff]; exact hp
    have hdisj := Finset.disjoint_of_subset_left hF Finset.sdiff_disjoint
    /- the dead-viewed borrows of a give-back's landed value: E2 (round 30); its live-viewed ones
       inside a folded value not hiding their initial lifetime: pending (F-a1, round m33,
       `Env.LandedAtM33`); the subjects below a ReservedBorrow-Cyclic write (round 54,
       `Call.Env.ContainerLive.rbCyclic_tuQ`, round m32 `Env.deadBelowSource_m32`) -/
    have hlive : Env.ContainerLive D Δ (Env.hctx Ξ Ω) F Ω.hidden
        (Env.LandedAtM33 D Δ (Env.hctx Ξ Ω) Ω Ω' k) (Env.outFrames^[k] Ω') π' := by
      cases hprov with
      | giveBack hgb =>
          intro S ℓ α₀ α τ_p_0 τ_p w hx hnv hout hF' hfr h₁ h₂
          cases α with
          | some a =>
              exact .inr ⟨Ω₁, π_w, new, π', S, hgb, hp, hq, rfl, ℓ, α₀, a, τ_p_0, τ_p, w, hx,
                h₂.resolve_left (Option.some_ne_none a)⟩
          | none =>
              have hrd := (EnvWrite.iterate_outFrames_at hr₁ hw k hp' hq).2.read_written
              obtain ⟨v₁, hv₁, hS⟩ := EnvRead.split hx
              obtain rfl := EnvRead.det hv₁ hrd
              have hleK : BC.Ctx.Le (Env.hctx Ξ Ω) ((Env.hctx Ξ Ω).thaw.extend Ω.hidden []) := by
                have h := BC.Ctx.Le.extend_thaw (Env.hctx Ξ Ω) Ω.hidden
                rw [hext] at h
                exact h
              exact .inl (HasType.mono hleK
                ((hland hgb (Env.caller_of_moving_ec hw k hp' hout)).hasType hpostT hgb.read hS))
      | @resBorrowCyclic π_l Pi_b res_l res_b vis ℓ Α_c α₀ α_b β₀ α_l β_b β_l τ_p_l τ_f_l τ_p_b
          τ_f_b_0 τ_f_b τ_s_l τ_s_b v_c v'_c hl hrb hdc hwi hw' =>
          obtain ⟨hsrcR, hwk⟩ := EnvWrite.iterate_outFrames_at hl hw k hp' hq
          cases res_l with
          | false =>
              simp only [Bool.false_eq_true, if_false] at hwk
              exact (Env.ContainerLive.rbCyclic_tuQ
                ⟨hsrcR, rfl, hwk, Value.cycInner_read, Value.opaqueRB_cyclicResLoan, rfl,
                  fun _ _ _ _ _ _ _ hS => Value.cycInner_subjects hS, hwi, hrb,
                  Value.rbConv_toBC, Value.rbConv_noMB⟩ Value.opaqueRB_resLoan_false
                  hsrc).mono_pd fun _ h => h.elim
          | true =>
              simp only [if_true] at hwk
              have hdead := Env.CallerContainerBelow.residual_open_live_TODO
                (.belowWriteRBAct (F := F) k hΞ hinv₀ hbatch hpre hpost hinvf
                  (.resBorrowCyclic hl hrb hdc hwi hw') ⟨_, _, _, _, _, _, rfl⟩ hp' hq hD htgt' hA
                  hhid hvf hpmb' hdisj)
              refine (Env.ContainerLive.rbCyclicDead_tuD
                (Lc := .loan :: (if (vis && β_l.isNone) = true then [.loan] else []))
                ⟨hsrcR, rfl, hwk, Read.cons_iff.mpr ⟨_, rfl, Value.cycInner_read⟩,
                  Value.opaqueRB_cyclicResLoan, rfl, ?_, hwi, hrb, Value.rbConv_toBC,
                  Value.rbConv_noMB⟩ hdead).mono_pd fun _ h => h.elim
              intro S _ _ _ _ _ _ hS
              obtain ⟨S', rfl, hS'⟩ := Value.mb_below_loanChild rfl
                (fun e he => by
                  cases e with
                  | loan => exact absurd rfl he
                  | var | deref | cycle | bot | field | ifThenElse => rfl)
                (fun _ _ _ _ _ _ h => by cases h) hS
              obtain ⟨T, rfl⟩ := Value.cycInner_subjects hS'
              exact ⟨T, rfl⟩
    refine Env.CallerKillStepsBelowQ.of_P (Env.CallerKillStepsBelowP.of_facts k hD htgt' hhid
      (Env.CallerContainerBelow.of_writeP k hD htgt' hhid hr₁ hw hv₁
        (fun Α => by rw [hext]; exact (hsub Α).mono (Env.hctx_thaw_le Ξ Ω))
        hp' hq hvf hdisj hcase hA hpmb' hlive)) fun q hq' => ⟨?_, .inr hq'⟩
    obtain ⟨-, -, -, -, -, -, -, -, -, ℓ, α₀, a, p₀, p, w, hr', -⟩ := hq'
    exact ⟨ℓ, α₀, a, p₀, p, w, hr'⟩
  have hbelowO := hbelow
  have hth := Env.hctx_le_thaw Ξ Ω
  have hleW : BC.Ctx.Le (Env.hctx Ξ.thaw Ω) (Env.hctx Ξ.thaw Ω') := by
    simp only [ReorgEnd.hctx_eq (D := D) (Δ := Δ) (Relation.ReflTransGen.single hstep)]
    exact BC.Ctx.Le.refl _
  /- The covers below the moving sites come from the callee's own `outer_revealed_covered` of
     the run (`horc`): the loan given back into has a dying hard initial lifetime, or is an
     escaped cycle entry, at an invisible outer path (`hF`, `hC`). -/
  have hfnd : ∀ {a : Lifetime}, a ∈ Γf.frozen → BC.LftDead (Env.hctx Ξ Ω) (some a) →
      False := fun ha hd => by
    rcases hfl _ ha with ha | ha
    · subst hΞ
      exact frozen_not_dying hgroup ha (BC.LftDead.hctx_iff.mp hd)
    · cases hd with
      | dead hdeq hn => cases hdeq; exact hn ((Env.hctx_live_mem_iff Ξ Ω _).2 (Or.inr ha))
      | emptyDead hdeq => cases hdeq
  have hdnf : ∀ {a : Lifetime}, BC.LftDead (Env.hctx Ξ Ω) (some a) →
      a ∉ Ξ.frozen ∧ a ∉ Ω.hidden := fun hd => by
    subst hΞ
    exact dying_not_frozen_hidden hgroup (BC.LftDead.hctx_iff.mp hd)
  have dyingOb : ∀ {Ω₀ : Env} {P : PathElems} {n : Value} {a : Lifetime},
      Env.OuterFramesFrozen Γf Ω₀ → a ∈ n.initLfts → a ∈ n.hardInitLfts →
      BC.LftDead (Env.hctx Ξ Ω) (some a) →
      ∀ x root, (BC.Binder.named x, root) ∈ Ω₀.outFrames.bindings → Read root P n →
        ¬ root.VisibleAlong P ∧
          ((∃ a ∈ n.hardInitLfts, a ∉ Ξ.frozen ∧ a ∉ Ω.hidden) ∨ n.EscapedAt root P) :=
    fun hF₀ hai hah hd x root hm hrd => ⟨fun hvis => hfnd
      ((Finset.union_subset_union (hrd.toBC_lifetimes_subset hvis)
        (hrd.initLfts_subset hvis)).trans (hF₀ x root hm) (Finset.mem_union_right _ hai)) hd,
      .inl ⟨_, hah, hdnf hd⟩⟩
  /- a node with a dying initial lifetime lies at an invisible path of the frames below the
     current one (`outer_frozen`), at every depth -/
  have hinvis : ∀ {k : Nat} {π' : Path} {n : Value} {a : Lifetime}, a ∈ n.initLfts →
      BC.LftDead (Env.hctx Ξ Ω) (some a) → EnvRead (Env.outFrames^[k] Ω) π' n →
      ∀ x root, (Env.outFrames^[k] Ω).lookup π'.pos = some root →
        (BC.Binder.named x, root) ∈ (Env.outFrames^[k] Ω).outFrames.bindings →
        ¬ root.VisibleAlong π'.projs := by
    intro k π' n a hai hd hr x root hlk hm hvis
    obtain ⟨hl₀, hrd⟩ := hr
    rw [hlk] at hl₀
    cases hl₀
    exact hfnd ((Finset.union_subset_union (hrd.toBC_lifetimes_subset hvis)
      (hrd.initLfts_subset hvis)).trans (hF x root (Env.mem_outFrames_of_iterate k hm))
      (Finset.mem_union_right _ hai)) hd
  /- the site of a node with a dying initial lifetime is invisible at every depth (lemma 21) -/
  have invisAt : ∀ {π : Path} {n nv : Value} {a : Lifetime}, a ∈ n.initLfts →
      BC.LftDead (Env.hctx Ξ Ω) (some a) → EnvRead Ω π n → EnvWrite Ω π nv Ω' →
      ∀ k (π' : Path), π'.pos + Env.outOffset k Ω = π.pos → π'.projs = π.projs →
        (Env.outFrames^[k] Ω).OutsideCurFrame π' → ¬ (Env.outFrames^[k] Ω).VisiblePath π' := by
    intro π n nv a ha hd hr hw k π' hp hq hout ⟨x, root, hget, hvis⟩
    exact hinvis ha hd (EnvWrite.iterate_outFrames_at hr hw k hp hq).1 x root
      (by simp [Env.lookup, hget]) (Env.mem_outFrames_of_ge hout hget) hvis
  have giveR : ∀ {Ω₀ Ω₂ : Env} {π : Path} {n nv : Value},
      Env.OuterRevealedCoveredAt D Δ Ξ Ω.hidden (Env.hctx Ξ Ω) Ω₀ →
      (∀ Α, BC.Subtype D Δ.toBC (Env.hctx Ξ.thaw Ω) Α nv.toBC n.toBC) →
      (∀ ℓ α₀ α τ_p_0 τ_p w, n ≠ .mutBorrow ℓ α₀ α τ_p_0 τ_p w) →
      (∀ x root, (BC.Binder.named x, root) ∈ Ω₀.outFrames.bindings → Read root π.projs n →
        ¬ root.VisibleAlong π.projs ∧
          ((∃ a ∈ n.hardInitLfts, a ∉ Ξ.frozen ∧ a ∉ Ω.hidden) ∨ n.EscapedAt root π.projs)) →
      ∀ (k : Nat) (F : Finset Lifetime) (π' : Path), π'.projs = π.projs →
        EnvRead (Env.outFrames^[k] Ω₀) π' n →
        EnvWrite (Env.outFrames^[k] Ω₀) π' nv (Env.outFrames^[k] Ω₂) →
        Env.VariantsWf D Δ (Env.outFrames^[k] Ω₀) →
        Env.RevealPayload D Δ (Env.hctx Ξ.thaw Ω) F (Env.outFrames^[k] Ω₀) →
        Env.RevealPayload D Δ (Env.hctx Ξ.thaw Ω) F (Env.outFrames^[k] Ω₂) :=
    fun horc₀ hsub hn hob k F π' hq hr' hw' hv' h => Env.RevealPayload.envWrite hr' hw'
      fun root _ hl hrd hwr => h.write_orc hl hv' hrd hwr hsub
        (fun _ _ hm => Env.mem_outFrames_of_iterate k hm) horc₀ hth hn
        fun x hm => by rw [hq]; exact hob x root hm (by rw [← hq]; exact hrd)
  have leafR : ∀ {π : Path} {n nv : Value}, EnvRead Ω π n → EnvWrite Ω π nv Ω' →
      (∀ Α, BC.Subtype D Δ.toBC (Env.hctx Ξ Ω) Α nv.toBC n.toBC) →
      nv.HardIn n.hardInitLfts → (∀ ℓ α₀ α τ_p_0 τ_p w, n ≠ .mutBorrow ℓ α₀ α τ_p_0 τ_p w) →
      Env.RevealCarry D Δ (fun k => L k \ Φ k) Ξ Ω Ξ Ω' :=
    fun hr hw hsub hin hmb => Env.RevealCarry.of_writeV hr hw hleW hvwΩ
      fun _ _ _ _ _ _ hr' hw' hv' h => h.envWrite_hardIn hv' hr' hw' (fun Α => (hsub Α).mono hth) hin hmb
  have swapR : ∀ {π : Path} {n nv : Value}, EnvRead Ω π n → EnvWrite Ω π nv Ω' →
      (∀ e, nv.childAt e = n.childAt e) →
      (∀ e c, nv.visibleChildAt e = some c → n.visibleChildAt e = some c) →
      (nv.IsContentContainer → n.IsContentContainer) →
      (∀ e, nv.forgetSourceAt e = none → n.forgetSourceAt e = none) →
      nv.hardInitLfts ⊆ n.hardInitLfts →
      ((∀ ℓ α₀ α τ_p_0 τ_p w, nv ≠ .mutBorrow ℓ α₀ α τ_p_0 τ_p w) →
        ∀ ℓ α₀ α τ_p_0 τ_p w, n ≠ .mutBorrow ℓ α₀ α τ_p_0 τ_p w) →
      (∀ Α, BC.Subtype D Δ.toBC (Env.hctx Ξ Ω) Α nv.toBC n.toBC) →
      Env.RevealCarry D Δ (fun k => L k \ Φ k) Ξ Ω Ξ Ω' :=
    fun hr hw hc hv hct hfs hh hm hsub => Env.RevealCarry.of_writeV hr hw hleW hvwΩ
      fun _ _ _ _ _ _ hr' hw' hv' h => Env.RevealPayload.envWrite hr' hw' fun _ _ hl hrd hwr =>
        Env.RevealPayload.swap h hl hv' hrd hwr hc hv hct hfs
          (fun _ ha _ => hh ha) hm fun Α => (hsub Α).mono hth
  /- the outer-view clauses below the site of the last write of the step, in the state it reaches
     (`Env.KillCarryBelowV.of_write`) -/
  have hbelowV : ∀ (π_w : Path) (v_w : Value) (Ω₁ : Env) (new : Value), EnvRead Ω₁ π_w v_w →
      EnvWrite Ω₁ π_w new Ω' → Env.VariantsWf D Δ Ω₁ →
      (∀ Α, BC.Subtype D Δ.toBC (Env.hctx Ξ.thaw Ω) Α new.toBC v_w.toBC) →
      (∀ k, Env.outOffset k Ω₁ = Env.outOffset k Ω) →
      Env.MovingWrite D Δ (Env.hctx Ξ Ω) Ω.hidden Ω₁ π_w v_w new →
      Env.KillCarryBelowV D Δ Φ Ξ Ω Ω' π_w :=
    fun _ _ _ _ hr₁ hw hv₁ hsub hoff hcase => Env.KillCarryBelowV.of_write hD htgt' hhid hr₁ hw hv₁
      (fun Α => by rw [hext]; exact (hsub Α).mono (Env.hctx_thaw_le Ξ Ω)) hoff hvf hcase hA hpmb'
  /- a node of no children, not a mutable borrow, has no mutable borrow below it -/
  have leafSrc : ∀ {nv : Value}, (∀ e, nv.childAt e = none) →
      (∀ ℓ α₀ α τ_p_0 τ_p w, nv ≠ .mutBorrow ℓ α₀ α τ_p_0 τ_p w) → nv.MutBorrowsSourced :=
    fun hc hmb => Value.MutBorrowsSourced.of_children hmb fun e d hd => by
      rw [hc e] at hd
      cases hd
  have leafV : ∀ {π : Path} {n nv : Value}, EnvRead Ω π n → EnvWrite Ω π nv Ω' →
      (∀ Α, BC.Subtype D Δ.toBC (Env.hctx Ξ Ω) Α nv.toBC n.toBC) →
      nv.HardIn n.hardInitLfts → (∀ ℓ α₀ α τ_p_0 τ_p w, n ≠ .mutBorrow ℓ α₀ α τ_p_0 τ_p w) →
      (∀ e, nv.childAt e = none) →
      (∀ ℓ α₀ α τ_p_0 τ_p w, nv ≠ .mutBorrow ℓ α₀ α τ_p_0 τ_p w) →
      Env.KillStepsCarryVW D Δ L Φ Ξ Ω Ξ Ω' :=
    fun hr hw hsub _ _ hc hmb => .ofReal <| Env.KillStepsCarryV.one_write hr hw
      (fun Α => (hsub Α).mono hth) hK
      (hbelowV _ _ _ _ hr hw hvwΩ (fun Α => (hsub Α).mono hth) (fun _ => rfl)
        (.inr (leafSrc hc hmb))) (.inl hvwΩ)
  have swapV : ∀ {π : Path} {n nv : Value},
      EnvRead Ω π n → EnvWrite Ω π nv Ω' →
      n.SameShape nv → (∀ ℓ α₀ a τ_p_0 τ_p w, nv ≠ .mutBorrow ℓ α₀ (some a) τ_p_0 τ_p w) →
      (∀ e, nv.childAt e = n.childAt e) →
      (∀ e c, nv.visibleChildAt e = some c → n.visibleChildAt e = some c) →
      (nv.IsContentContainer → n.IsContentContainer) →
      (∀ e, nv.forgetSourceAt e = none → n.forgetSourceAt e = none) →
      nv.hardInitLfts ⊆ n.hardInitLfts →
      ((∀ ℓ α₀ α τ_p_0 τ_p w, nv ≠ .mutBorrow ℓ α₀ α τ_p_0 τ_p w) →
        ∀ ℓ α₀ α τ_p_0 τ_p w, n ≠ .mutBorrow ℓ α₀ α τ_p_0 τ_p w) →
      (∀ Α, BC.Subtype D Δ.toBC (Env.hctx Ξ Ω) Α nv.toBC n.toBC) →
      Env.KillStepsCarryVW D Δ L Φ Ξ Ω Ξ Ω' :=
    fun hr hw hs hno _ _ _ _ _ _ hsub => .ofReal <| Env.KillStepsCarryV.sameShape hr hw
      (fun Α => (hsub Α).mono hth) hK hs hno hvwΩ
  have hfrz : Env.FrzCarry L Ω Ω' := by
    refine Env.FrzCarry.of_frameTransport ?_ fun p hp =>
      ((DirectReorgEnd.hiddenEndStep (K := Env.hctx Ξ Ω) (fun _ => Iff.rfl) hstep).anchorsPerm.mem_iff).2 hp
    exact DirectReorgEnd.namedOuterFrame (Γ := Env.frozenCtx Γf.frozen) (Alpha := ∅)
      (Env.frozenCtx_noOutlive _) hwf hstep hF hC fun a ha =>
        (Env.hctx_live_mem_iff _ _ a).2 ((hfl a (Env.frozenCtx_killSet_live ha)).imp
          (fun h => by subst hΞ; exact hgroup a h) id)
  /- The outer forms (round 13): the touched caller subjects, `Env.OuterFormsCarry.touch_TODO`
     (`endStep`; its open part, MB-Keep and the give-backs, is `touchOpen_TODO`). -/
  have ho : Env.OuterFormsCarry D Δ L Ξ Ω Ξ Ω' :=
    Env.OuterFormsCarry.touch_TODO (.endStep hwf hstep hΞ hgroup hF hfl hC hinv₀ hbatch hpre hpost
      hinvf hanon hFp hvar hpostT hland Env.slotForms_m44)
  suffices hold : Env.KillCarryOldQ D Δ L Φ Ξ Ω Ξ Ω' Pd
      (Env.PdStepM33 D Δ (Env.hctx Ξ Ω) Ω Ω' Pd) from
    ⟨hold.steps, hold.reveal, hold.frz, hold.stepsV, ho, hanch⟩
  cases hstep with
  | deadMutBorrow hr hw =>
      rename_i α τ_p_0 τ_p τ_c_0 τ_c v?
      have hwr₀ := Env.wellFormed_read_at hwfb hr hwf.declsWf
      cases v? with
      | none =>
          have hd := hwr₀.2.1
          exact ⟨Env.KillStepsCarryQ.of_write hr hw hK hPdL hvwΩ fun _ _ _ _ _ hr' hw' hv' h =>
            Env.KillStepsOutsideQ.deadMutBorrow h hv' hr' (Env.lftDead_run hd) hw',
            leafR hr hw (fun _ => by
              simp only [Value.toBC]
              exact .mutBorrow rfl rfl (.deadLe hd) (.reflOld rfl) (.reflOld rfl))
            (.of_leaf (by simp [Value.hardInitLfts]) (by simp [Value.IsContentContainer])
              (fun e => by cases e with | _ => rfl)) (fun _ _ _ _ _ _ h => by cases h), hfrz,
            leafV hr hw (fun _ => by
              simp only [Value.toBC]
              exact .mutBorrow rfl rfl (.deadLe hd) (.reflOld rfl) (.reflOld rfl))
            (.of_leaf (by simp [Value.hardInitLfts]) (by simp [Value.IsContentContainer])
              (fun e => by cases e with | _ => rfl)) (fun _ _ _ _ _ _ h => by cases h)
              (fun e => by cases e with | _ => rfl) (fun _ _ _ _ _ _ h => by cases h)⟩
      | some _ =>
          have hd := hwr₀.2.1
          exact ⟨Env.KillStepsCarryQ.of_write hr hw hK hPdL hvwΩ fun _ _ _ _ _ hr' hw' hv' h =>
              Env.KillStepsOutsideQ.deadMutBorrow h hv' hr' (Env.lftDead_run hd) hw',
            swapR hr hw (fun e => by cases e with | _ => rfl)
              (fun e c => by cases e with | _ => simp [Value.visibleChildAt])
              (by simp [Value.IsContentContainer])
              (fun e => by cases e with | _ => simp [Value.forgetSourceAt])
              (by simp [Value.hardInitLfts]) (fun _ _ _ _ _ _ _ h => by cases h) (fun _ => by
                simp only [Value.toBC]
                exact .mutBorrow rfl rfl (.deadLe hd) (.reflOld rfl) (.reflOld rfl)), hfrz,
            swapV hr hw ⟨(fun e => by cases e with | _ => rfl),
                (fun e => by cases e with | _ => rfl),
                (fun e => by cases e with | _ => rfl),
                (fun _ _ _ _ _ _ _ _ => ⟨(fun h => by cases h), (fun h => by cases h)⟩)⟩
              (fun _ _ _ _ _ _ h => by cases h) (fun e => by cases e with | _ => rfl)
              (fun e c => by cases e with | _ => simp [Value.visibleChildAt])
              (by simp [Value.IsContentContainer])
              (fun e => by cases e with | _ => simp [Value.forgetSourceAt])
              (by simp [Value.hardInitLfts]) (fun _ _ _ _ _ _ _ h => by cases h) fun _ => by
                simp only [Value.toBC]
                exact .mutBorrow rfl rfl (.deadLe hd) (.reflOld rfl) (.reflOld rfl)⟩
  | deadShrBorrow hr hw =>
      rename_i α τ₀ τ v?
      have hwr₀ := Env.wellFormed_read_at hwfb hr hwf.declsWf
      cases v? with
      | none =>
          have hd := hwr₀.1
          exact ⟨Env.KillStepsCarryQ.of_write hr hw hK hPdL hvwΩ fun _ _ _ _ _ hr' hw' hv' h =>
            Env.KillStepsOutsideQ.deadShrBorrow h hv' hr' (Env.lftDead_run hd) hw',
            leafR hr hw (fun _ => by
              simp only [Value.toBC]
              exact .shrBorrow rfl rfl (.deadLe hd) (.reflOld rfl))
            (.of_leaf (by simp [Value.hardInitLfts]) (by simp [Value.IsContentContainer])
              (fun e => by cases e with | _ => rfl)) (fun _ _ _ _ _ _ h => by cases h), hfrz,
            leafV hr hw (fun _ => by
              simp only [Value.toBC]
              exact .shrBorrow rfl rfl (.deadLe hd) (.reflOld rfl))
            (.of_leaf (by simp [Value.hardInitLfts]) (by simp [Value.IsContentContainer])
              (fun e => by cases e with | _ => rfl)) (fun _ _ _ _ _ _ h => by cases h)
              (fun e => by cases e with | _ => rfl) (fun _ _ _ _ _ _ h => by cases h)⟩
      | some _ =>
          have hd := hwr₀.1
          exact ⟨Env.KillStepsCarryQ.of_write hr hw hK hPdL hvwΩ fun _ _ _ _ _ hr' hw' hv' h =>
              Env.KillStepsOutsideQ.deadShrBorrow h hv' hr' (Env.lftDead_run hd) hw',
            swapR hr hw (fun e => by cases e with | _ => rfl)
              (fun e c => by cases e with | _ => simp [Value.visibleChildAt])
              (by simp [Value.IsContentContainer])
              (fun e => by cases e with | _ => simp [Value.forgetSourceAt])
              (by simp [Value.hardInitLfts]) (fun _ _ _ _ _ _ _ h => by cases h) (fun _ => by
                simp only [Value.toBC]
                exact .shrBorrow rfl rfl (.deadLe hd) (.reflOld rfl)), hfrz,
            swapV hr hw ⟨(fun e => by cases e with | _ => rfl),
                (fun e => by cases e with | _ => rfl),
                (fun e => by cases e with | _ => rfl),
                (fun _ _ _ _ _ _ _ _ => ⟨(fun h => by cases h), (fun h => by cases h)⟩)⟩
              (fun _ _ _ _ _ _ h => by cases h) (fun e => by cases e with | _ => rfl)
              (fun e c => by cases e with | _ => simp [Value.visibleChildAt])
              (by simp [Value.IsContentContainer])
              (fun e => by cases e with | _ => simp [Value.forgetSourceAt])
              (by simp [Value.hardInitLfts]) (fun _ _ _ _ _ _ _ h => by cases h) fun _ => by
                simp only [Value.toBC]
                exact .shrBorrow rfl rfl (.deadLe hd) (.reflOld rfl)⟩
  | shrBorrowKeep hr hd _ hw =>
      have hlv := leafV hr hw (fun _ => by
          simp only [Value.toBC]
          exact .shrBorrow rfl rfl (.deadLe hd) (.reflOld rfl))
        (.of_leaf (by simp [Value.hardInitLfts]) (by simp [Value.IsContentContainer])
          (PathElem.forall_tu rfl rfl rfl rfl rfl (fun _ => rfl) rfl)) (fun _ _ _ _ _ _ h => by cases h)
          (PathElem.forall_tu rfl rfl rfl rfl rfl (fun _ => rfl) rfl) (fun _ _ _ _ _ _ h => by cases h)
      exact ⟨Env.KillStepsCarryQ.of_write hr hw hK hPdL hvwΩ fun _ _ _ _ _ hr' hw' hv' h =>
        Env.KillStepsOutsideQ.shrBorrowKeep h hv' hr' (Env.lftDead_run hd) hw',
        leafR hr hw (fun _ => by
          simp only [Value.toBC]
          exact .shrBorrow rfl rfl (.deadLe hd) (.reflOld rfl))
        (.of_leaf (by simp [Value.hardInitLfts]) (by simp [Value.IsContentContainer])
          (PathElem.forall_tu rfl rfl rfl rfl rfl (fun _ => rfl) rfl)) (fun _ _ _ _ _ _ h => by cases h), hfrz, hlv⟩
  | shrBorrowKill hr hd hw =>
      have hle := (Env.wellFormed_read_at hwfb hr hwf.declsWf).1
      have hlv := leafV hr hw (fun _ => by
          simp only [Value.toBC]
          exact .shrBorrow rfl rfl (.deadLe (BC.LftDead.leDead hd hle)) (.reflOld rfl))
        (.of_leaf (by simp [Value.hardInitLfts]) (by simp [Value.IsContentContainer])
          (PathElem.forall_tu rfl rfl rfl rfl rfl (fun _ => rfl) rfl)) (fun _ _ _ _ _ _ h => by cases h)
          (PathElem.forall_tu rfl rfl rfl rfl rfl (fun _ => rfl) rfl) (fun _ _ _ _ _ _ h => by cases h)
      exact ⟨Env.KillStepsCarryQ.of_write hr hw hK hPdL hvwΩ fun _ _ _ _ _ hr' hw' hv' h =>
        Env.KillStepsOutsideQ.shrBorrowKill h hv' hr' (Env.lftDead_run (BC.LftDead.leDead hd hle)) hw',
        leafR hr hw (fun _ => by
          simp only [Value.toBC]
          exact .shrBorrow rfl rfl (.deadLe (BC.LftDead.leDead hd hle)) (.reflOld rfl))
        (.of_leaf (by simp [Value.hardInitLfts]) (by simp [Value.IsContentContainer])
          (PathElem.forall_tu rfl rfl rfl rfl rfl (fun _ => rfl) rfl)) (fun _ _ _ _ _ _ h => by cases h), hfrz, hlv⟩
  | @shrLoan π vis ℓ α v hr _ hw =>
      have hsv := swapV hr hw (⟨(PathElem.forall_tu rfl rfl rfl rfl rfl (fun _ => rfl) rfl),
          (PathElem.forall_tu rfl rfl rfl rfl rfl (fun _ => rfl) rfl),
          (PathElem.forall_tu rfl rfl rfl rfl rfl (fun _ => rfl) rfl),
          (fun _ _ _ _ _ _ _ _ => ⟨(fun h => by cases h), (fun h => by cases h)⟩)⟩)
          (fun _ _ _ _ _ _ h => by cases h) (PathElem.forall_tu rfl rfl rfl rfl rfl (fun _ => rfl) rfl)
            (PathElem.forall_tu (fun _ => by simp [Value.visibleChildAt]) (fun _ => by simp [Value.visibleChildAt]) (fun _ => by simp [Value.visibleChildAt]) (fun _ => by simp [Value.visibleChildAt]) (fun _ => by simp [Value.visibleChildAt]) (fun _ _ => by simp [Value.visibleChildAt]) (fun _ => by simp [Value.visibleChildAt]))
          (by simp [Value.IsContentContainer])
          (PathElem.forall_tu (by simp [Value.forgetSourceAt]) (by simp [Value.forgetSourceAt]) (by simp [Value.forgetSourceAt]) (by simp [Value.forgetSourceAt]) (by simp [Value.forgetSourceAt]) (fun _ => by simp [Value.forgetSourceAt]) (by simp [Value.forgetSourceAt]))
          (by simp [Value.hardInitLfts]) (fun _ _ _ _ _ _ _ h => by cases h) fun _ => by
          cases vis with
          | true =>
              simp only [Value.toBC]
              exact .shrLoan rfl rfl (.deadLe (.emptyDead rfl)) (.reflOld rfl)
          | false => simp only [Value.toBC]; exact .reflOld rfl
      exact ⟨Env.KillStepsCarryQ.of_write hr hw hK hPdL hvwΩ fun _ _ _ _ _ hr' hw' hv' h =>
        Env.KillStepsOutsideQ.shrLoan h hv' hr' hw',
        swapR hr hw (PathElem.forall_tu rfl rfl rfl rfl rfl (fun _ => rfl) rfl)
            (PathElem.forall_tu (fun _ => by simp [Value.visibleChildAt]) (fun _ => by simp [Value.visibleChildAt]) (fun _ => by simp [Value.visibleChildAt]) (fun _ => by simp [Value.visibleChildAt]) (fun _ => by simp [Value.visibleChildAt]) (fun _ _ => by simp [Value.visibleChildAt]) (fun _ => by simp [Value.visibleChildAt]))
          (by simp [Value.IsContentContainer])
          (PathElem.forall_tu (by simp [Value.forgetSourceAt]) (by simp [Value.forgetSourceAt]) (by simp [Value.forgetSourceAt]) (by simp [Value.forgetSourceAt]) (by simp [Value.forgetSourceAt]) (fun _ => by simp [Value.forgetSourceAt]) (by simp [Value.forgetSourceAt]))
          (by simp [Value.hardInitLfts]) (fun _ _ _ _ _ _ _ h => by cases h) fun _ => by
          cases vis with
          | true =>
              simp only [Value.toBC]
              exact .shrLoan rfl rfl (.deadLe (.emptyDead rfl)) (.reflOld rfl)
          | false => simp only [Value.toBC]; exact .reflOld rfl, hfrz, hsv⟩
  | @mutBorrowKeep π ℓ α₀ α τ_p_0 τ_p v_c hr hd hl hw =>
      have hsv := swapV hr hw (⟨(PathElem.forall_tu rfl rfl rfl rfl rfl (fun _ => rfl) rfl),
          (PathElem.forall_tu rfl rfl rfl rfl rfl (fun _ => rfl) rfl),
          (PathElem.forall_tu rfl rfl rfl rfl rfl (fun _ => rfl) rfl),
          (fun _ _ _ _ _ _ _ _ => ⟨(fun h => by cases h), (fun h => by cases h)⟩)⟩)
          (fun _ _ _ _ _ _ h => by cases h) (PathElem.forall_tu rfl rfl rfl rfl rfl (fun _ => rfl) rfl)
          (PathElem.forall_tu (fun _ => by simp [Value.visibleChildAt]) (fun _ => by simp [Value.visibleChildAt]) (fun _ => by simp [Value.visibleChildAt]) (fun _ => by simp [Value.visibleChildAt]) (fun _ => by simp [Value.visibleChildAt]) (fun _ _ => by simp [Value.visibleChildAt]) (fun _ => by simp [Value.visibleChildAt]))
        (by simp [Value.IsContentContainer])
          (PathElem.forall_tu (by simp [Value.forgetSourceAt]) (by simp [Value.forgetSourceAt]) (by simp [Value.forgetSourceAt]) (by simp [Value.forgetSourceAt]) (by simp [Value.forgetSourceAt]) (fun _ => by simp [Value.forgetSourceAt]) (by simp [Value.forgetSourceAt]))
        (by simp [Value.hardInitLfts]) (fun h => absurd rfl (h _ _ _ _ _ _)) fun _ => by
        simp only [Value.toBC]
        exact .mutBorrow rfl rfl (.deadLe hd) (.reflOld rfl) (.reflOld rfl)
      refine ⟨fun k F hFΦ hk => ?_, swapR hr hw (PathElem.forall_tu rfl rfl rfl rfl rfl (fun _ => rfl) rfl)
          (PathElem.forall_tu (fun _ => by simp [Value.visibleChildAt]) (fun _ => by simp [Value.visibleChildAt]) (fun _ => by simp [Value.visibleChildAt]) (fun _ => by simp [Value.visibleChildAt]) (fun _ => by simp [Value.visibleChildAt]) (fun _ _ => by simp [Value.visibleChildAt]) (fun _ => by simp [Value.visibleChildAt]))
        (by simp [Value.IsContentContainer])
          (PathElem.forall_tu (by simp [Value.forgetSourceAt]) (by simp [Value.forgetSourceAt]) (by simp [Value.forgetSourceAt]) (by simp [Value.forgetSourceAt]) (by simp [Value.forgetSourceAt]) (fun _ => by simp [Value.forgetSourceAt]) (by simp [Value.forgetSourceAt]))
        (by simp [Value.hardInitLfts]) (fun h => absurd rfl (h _ _ _ _ _ _)) fun _ => by
        simp only [Value.toBC]
        exact .mutBorrow rfl rfl (.deadLe hd) (.reflOld rfl) (.reflOld rfl), hfrz, hsv⟩
      rcases EnvWrite.iterate_outFrames_offset hr hw k with heq | ⟨π', hp', hq', hr', hw'⟩
      · rw [heq]
        exact (Env.KillStepsOutsideQ.ofRun hK hk.toRun).mono_pd (hPdL k)
      refine (Env.KillStepsOutsideQ.ofRun hK (Env.KillStepsOutsideQ.mutBorrowKeep hk.toRun
        (Env.VariantsWf.iterate_outFrames hvwΩ k) hr' (Env.lftDead_run hd) (fun hnv hout hF hfr => ?_) hw')).mono_pd (hPdL k)
      /- a kept borrow already dead (`α = none`, M0 of `reports/bc3-inv-mbkeep.md` §3.2): the
         source clause -/
      by_cases hα0 : α = none
      · subst hα0
        exact ((hk.toRun π' ℓ α₀ none τ_p_0 τ_p v_c hr' hnv hout hF hfr (.inl rfl)).1
          (.inl rfl)).resolve_right fun hh => hh.1 rfl
      /- the live form of the kept borrow, in the state the step reaches (current lifetime `∅`):
         by `Env.killStep_or_container` there, the kill-step at `∅`, a `var` payload (vacuous:
         its borrows are frozen in `Φ k`, untracked), or a typed container above it
         (M1 by O1, M2 by P2-K-W along the phase; round m278B) -/
      have hρ : ∀ (e : PathElem) (S : PathElems), π ≠ π ++ (e :: S) := fun e S h => by
        have h' : π.projs.length = (π.projs ++ e :: S).length :=
          congrArg (fun p : Path => p.projs.length) h
        simp at h'
      have hnv' : ¬ Ω'.VisiblePath π := by
        intro hv
        obtain ⟨x, v, hb, hvis⟩ := (hw.visiblePath_iff π hρ).mp hv
        refine hnv ⟨x, v, ?_, by rw [hq']; exact hvis⟩
        rw [Env.iterate_outFrames_getElem?, hp']
        exact hb
      have hlive' : ∀ η ∈ Ω'.hidden, η ∈ (Env.hctx Ξ Ω).live :=
        fun η h => (Env.hctx_live_mem_iff Ξ Ω η).2 (.inr (hhid η h))
      have hle : BC.Ctx.Le (Env.hctx Ξ Ω) ((Env.hctx Ξ Ω).thaw.extend Ω.hidden []) := by
        have h := BC.Ctx.Le.extend_thaw (Env.hctx Ξ Ω) Ω.hidden
        rwa [hext] at h
      rcases Env.killStep_or_container (K := Env.hctx Ξ Ω) hD htgt.1 hlive' htgt.2.1
          hw.read_written hnv' with
        hk | ⟨π_y, y, e, c, R, hy, hty | ⟨name, hyv⟩, hce, hcR, hpos, hproj⟩
      · rw [BC.LftCtx.kill_eq_of_dead (.emptyDead rfl)] at hk
        exact HasType.mono hle hk
      · obtain ⟨a, rfl⟩ := Option.ne_none_iff_exists'.mp hα0
        have hnvΩ : ¬ Ω.VisiblePath π := fun hv => hnv' ((hw.visiblePath_iff π hρ).mpr hv)
        have houtΩ : Ω.OutsideCurFrame π := by
          have h₁ := Env.outsideCurFrame_iterate_tuD hout
          have h₂ : Ω.curFrame.bindings.length ≤ Env.outOffset (k + 1) Ω := by
            show Ω.curFrame.bindings.length ≤
              Ω.curFrame.bindings.length + Env.outOffset k Ω.outFrames
            omega
          unfold Env.OutsideCurFrame
          omega
        /- `α₀` not hidden at the phase start (M1 of `reports/bc3-inv-mbkeep.md` §3.2): O1 along
           the trace as a class carry at the gate G₁ᵗ (round m239B, W1 of
           `reports/bc3-wI-m234.md`: `ReorgEnd.o1_mbKeep_m234I`, no `Env.MovingLanded`) -/
        by_cases hM1 : α₀ ∉ Ω₀.hidden
        · subst hΞ
          exact HasType.mono hle (ReorgEnd.o1_mbKeep_m234I hinv₀ hgroup hbatch hpre hpost hinvf hr
            hnvΩ houtΩ hM1 hd Env.slotForms_m44)
        /- `α₀` hidden at the phase start (M2; round m278B, P2-K-W: protected after the kill or
           not, inside the chain folds or not — m274I's `ReorgEnd.tcK_mbKeepW_oft_m274I`): P2-K
           along the phase (`ReorgEnd.tcK_mbKeepProt_oft`, no protection premise). The former
           row `Env.ResidualLiveOpen.mbKeepContainer` / `Env.ResidualLiveRest.mbKeepExempt` and
           the residue lemma `residual_rest_TODO` are gone. -/
        subst hΞ
        exact HasType.mono hle (ReorgEnd.tcK_mbKeepProt_oft hinv₀ hbatch hpre hpost hinvf hr hnvΩ
          (Env.depth_of_outsideCurFrame hr houtΩ) (not_not.mp hM1) hd Env.slotForms_m44)
      · subst hyv
        obtain ⟨b, v, hgb, hrd⟩ := EnvRead.iff_bindings.1 hy
        have hΦ : α₀ ∈ Φ k := ((hvf k _ (List.mem_of_getElem? hgb) hrd).read hcR).1
        exact absurd hΦ (Finset.mem_sdiff.1 (hFΦ hF)).2
  | @mutBorrowKill π_b π_l π_src vis_l ℓ α₀ α_l α α'_l τ_p_0 τ_p τ_f τs v_c v_f v_src Ω₁ Α_l
      P_src hb hl hdisj hα₀ hsplit hw₀ hsrc hos hseq hw₁ =>
      obtain ⟨Α, hv⟩ := readV hb
      have h₁ := horc.envWrite hF hC hb hw₀ fun root root' hlk hrd hwr _ hvisF =>
        horc.write_cover hlk hrd hwr (hvwΩ.root hlk)
          (fun hvis => hfnd ((hvisF hvis).1 (Finset.mem_union_right _ (by simp [Value.initLfts])))
            hα₀)
          (fun Α => by
            simp only [Value.toBC]
            exact .mutBorrow rfl rfl (.deadLe (hα₀.leDead hv.1)) (.reflOld rfl) (.reflOld rfl))
          (hnew_of_empty (.of_leaf (by simp [Value.hardInitLfts]) rfl
            (PathElem.forall_tu rfl rfl rfl rfl rfl (fun _ => rfl) rfl)))
      obtain ⟨hF₁, hC₁⟩ := hF.envWrite_cycleFree hC hb hw₀ fun _ _ hold _ =>
        (hfnd (hold (by simp [Value.initLfts])) hα₀).elim
      have hs₀ := EnvWrite.subtype_at (D := D) (Δ := Δ.toBC) (G := Env.hctx Ξ.thaw Ω)
          hb hw₀ fun _ _ _ => by
        simp only [Value.toBC]
        exact .mutBorrow rfl rfl (.deadLe (hdead (hα₀.leDead hv.1))) (.reflOld rfl) (.reflOld rfl)
      have hs₁ := EnvWrite.subtype_at (D := D) (Δ := Δ.toBC) (G := Env.hctx Ξ.thaw Ω)
        ((hw₀.read_disjoint hdisj).mpr hl) hw₁ fun _ _ =>
          Value.giveBack_mutLoan_le hseq.toBC_latest (hsplit.imp (·.2) (·.2))
      have hvw₁ := hw₀.variantsWf hvwΩ (.of_leaf (fun _ _ _ _ _ => nofun) (fun e => by cases e with | var | deref | loan | cycle | bot | field | ifThenElse => rfl))
      exact ⟨Env.KillStepsCarryQ.two_writes (hvw := hvwΩ) (hvn₀ := (.of_leaf (fun _ _ _ _ _ => nofun) (fun e => by cases e with | var | deref | loan | cycle | bot | field | ifThenElse => rfl))) hb hw₀ hs₀
        (Value.NoMutBorrow.of_childless (PathElem.forall_tu rfl rfl rfl rfl rfl (fun _ => rfl) rfl)
          (fun _ _ _ _ _ _ => nofun))
        ((hw₀.read_disjoint hdisj).mpr hl) hw₁ hs₁ hK hPdL
        (hbelowO _ _ _ _ ((hw₀.read_disjoint hdisj).mpr hl) hw₁ hvw₁ hs₁ (EnvWrite.outOffset_eq hw₀)
          (coverOf h₁ (fun _ _ _ _ _ _ h => by cases h)
          (dyingOb hF₁ (by simp [Value.initLfts]) (by simp [Value.hardInitLfts]) hα₀) _)
          (.giveBack (.mutBorrowKill hb hl hdisj hα₀ hsplit hw₀ hsrc hos hseq hw₁))),
        Env.RevealCarry.two_writes_step (hvw := hvwΩ) (hvn₀ := (.of_leaf (fun _ _ _ _ _ => nofun) (fun e => by cases e with | var | deref | loan | cycle | bot | field | ifThenElse => rfl))) hb hw₀ (fun _ _ _ _ hr' hw' hv' h => h.envWrite_leaf hv' hr' hw' hs₀
          (PathElem.forall_tu rfl rfl rfl rfl rfl (fun _ => rfl) rfl) (by simp [Value.IsContentContainer])
          (by simp [Value.hardInitLfts])) ((hw₀.read_disjoint hdisj).mpr hl) hw₁
          (giveR h₁ hs₁ (fun _ _ _ _ _ _ h => by cases h)
            (dyingOb hF₁ (by simp [Value.initLfts]) (by simp [Value.hardInitLfts]) hα₀))
          hleW, hfrz,
        .ofReal <| Env.KillStepsCarryV.two_writes (hvw := hvwΩ) (hvn₀ := (.of_leaf (fun _ _ _ _ _ => nofun) (fun e => by cases e with | var | deref | loan | cycle | bot | field | ifThenElse => rfl))) hb hw₀ hs₀
        (Value.NoMutBorrow.of_childless (PathElem.forall_tu rfl rfl rfl rfl rfl (fun _ => rfl) rfl)
          (fun _ _ _ _ _ _ => nofun))
        ((hw₀.read_disjoint hdisj).mpr hl) hw₁ hs₁ hK
        (hbelowV _ _ _ _ ((hw₀.read_disjoint hdisj).mpr hl) hw₁ hvw₁ hs₁ (EnvWrite.outOffset_eq hw₀)
          (coverOf h₁ (fun _ _ _ _ _ _ h => by cases h)
          (dyingOb hF₁ (by simp [Value.initLfts]) (by simp [Value.hardInitLfts]) hα₀) _))⟩
  | @pinnedMutBorrowKill π_b π_l π_src vis_l ℓ α₀ α_l β α'_l τ_p_0 τ_p τ_c τ_f τs v_c v_f v_src
      Ω₁ Α_l P_src hb hl hdisj hd hsplit hw₀ hsrc hos hseq hw₁ =>
      obtain ⟨Α, hv⟩ := readV hb
      have h₁ := horc.envWrite hF hC hb hw₀ fun root root' hlk hrd hwr _ _ => by
        by_cases hvis : root.VisibleAlong π_b.projs
        · exact horc.write_visibleLeaf hlk hrd hwr hvis
            ⟨by simp [Value.IsContentContainer], PathElem.forall_tu rfl rfl rfl rfl rfl (fun _ => rfl) rfl⟩
        · exact horc.write_cover hlk hrd hwr (hvwΩ.root hlk) hvis (fun Α => by
              simp only [Value.toBC]
              exact .mutBorrow rfl rfl (.deadLe hv.2.2.2.2.2.2) (.reflOld rfl) (.reflOld rfl))
            (hnew_of_empty (.of_leaf (by simp [Value.hardInitLfts]) rfl
              (PathElem.forall_tu rfl rfl rfl rfl rfl (fun _ => rfl) rfl)))
      obtain ⟨hF₁, hC₁⟩ := hF.envWrite_cycleFree hC hb hw₀ fun _ _ hold _ =>
        ⟨fun x hx => hold (by
          simp [Value.toBC, Value.initLfts, BC.Ty.lifetimes, BC.LftVar.freeLifetimes] at hx ⊢
          tauto), .of_leaf rfl fun e => by
          cases e with
          | var | deref | loan | cycle | bot | field | ifThenElse => rfl⟩
      have hs₀ := EnvWrite.subtype_at (D := D) (Δ := Δ.toBC) (G := Env.hctx Ξ.thaw Ω)
          hb hw₀ fun _ _ _ => by
        simp only [Value.toBC]
        exact .mutBorrow rfl rfl (.deadLe (hdead hv.2.2.2.2.2.2)) (.reflOld rfl) (.reflOld rfl)
      have hs₁ := EnvWrite.subtype_at (D := D) (Δ := Δ.toBC) (G := Env.hctx Ξ.thaw Ω)
        ((hw₀.read_disjoint hdisj).mpr hl) hw₁ fun _ _ =>
          Value.giveBack_mutLoan_le hseq.toBC_latest (hsplit.imp (·.2) (·.2))
      have hvw₁ := hw₀.variantsWf hvwΩ (.of_leaf (fun _ _ _ _ _ => nofun) (fun e => by cases e with | var | deref | loan | cycle | bot | field | ifThenElse => rfl))
      exact ⟨Env.KillStepsCarryQ.two_writes (hvw := hvwΩ) (hvn₀ := (.of_leaf (fun _ _ _ _ _ => nofun) (fun e => by cases e with | var | deref | loan | cycle | bot | field | ifThenElse => rfl))) hb hw₀ hs₀
        (Value.NoMutBorrow.of_childless (PathElem.forall_tu rfl rfl rfl rfl rfl (fun _ => rfl) rfl)
          (fun _ _ _ _ _ _ => nofun))
        ((hw₀.read_disjoint hdisj).mpr hl) hw₁ hs₁ hK hPdL
        (hbelowO _ _ _ _ ((hw₀.read_disjoint hdisj).mpr hl) hw₁ hvw₁ hs₁ (EnvWrite.outOffset_eq hw₀)
          (coverOf h₁ (fun _ _ _ _ _ _ h => by cases h)
          (dyingOb hF₁ (by simp [Value.initLfts]) (by simp [Value.hardInitLfts]) hd) _)
          (.giveBack (.pinnedMutBorrowKill hb hl hdisj hd hsplit hw₀ hsrc hos hseq hw₁))),
        Env.RevealCarry.two_writes_step (hvw := hvwΩ) (hvn₀ := (.of_leaf (fun _ _ _ _ _ => nofun) (fun e => by cases e with | var | deref | loan | cycle | bot | field | ifThenElse => rfl))) hb hw₀ (fun _ _ _ _ hr' hw' hv' h => h.envWrite_leaf hv' hr' hw' hs₀
          (PathElem.forall_tu rfl rfl rfl rfl rfl (fun _ => rfl) rfl) (by simp [Value.IsContentContainer])
          (by simp [Value.hardInitLfts])) ((hw₀.read_disjoint hdisj).mpr hl) hw₁
          (giveR h₁ hs₁ (fun _ _ _ _ _ _ h => by cases h)
            (dyingOb hF₁ (by simp [Value.initLfts]) (by simp [Value.hardInitLfts]) hd))
          hleW, hfrz,
        .ofReal <| Env.KillStepsCarryV.two_writes (hvw := hvwΩ) (hvn₀ := (.of_leaf (fun _ _ _ _ _ => nofun) (fun e => by cases e with | var | deref | loan | cycle | bot | field | ifThenElse => rfl))) hb hw₀ hs₀
        (Value.NoMutBorrow.of_childless (PathElem.forall_tu rfl rfl rfl rfl rfl (fun _ => rfl) rfl)
          (fun _ _ _ _ _ _ => nofun))
        ((hw₀.read_disjoint hdisj).mpr hl) hw₁ hs₁ hK
        (hbelowV _ _ _ _ ((hw₀.read_disjoint hdisj).mpr hl) hw₁ hvw₁ hs₁ (EnvWrite.outOffset_eq hw₀)
          (coverOf h₁ (fun _ _ _ _ _ _ h => by cases h)
          (dyingOb hF₁ (by simp [Value.initLfts]) (by simp [Value.hardInitLfts]) hd) _))⟩
  | @cyclicMutBorrow π_b π_l π_src vis_l ℓ Α_c α_l β τ_p_0 τ_p τ_c_0 τ_c τ_f τs v_c v_f v_src Ω₁
      Α_l P_src hb hl hdisj hw₀ hsrc hos hseq hw₁ =>
      obtain ⟨Α, hv⟩ := readV hb
      have h₁ := horc.envWrite hF hC hb hw₀ fun root root' hlk hrd hwr _ _ => by
        by_cases hvis : root.VisibleAlong π_b.projs
        · exact horc.write_visibleLeaf hlk hrd hwr hvis
            ⟨by simp [Value.IsContentContainer], PathElem.forall_tu rfl rfl rfl rfl rfl (fun _ => rfl) rfl⟩
        · exact horc.write_cover hlk hrd hwr (hvwΩ.root hlk) hvis (fun Α => by
            simp only [Value.toBC]
            exact .mutBorrow rfl rfl (.deadLe hv.2.1) (.reflOld rfl) (.reflOld rfl))
            (hnew_of_empty (.of_leaf (by simp [Value.hardInitLfts]) rfl
              (PathElem.forall_tu rfl rfl rfl rfl rfl (fun _ => rfl) rfl)))
      obtain ⟨hF₁, hC₁⟩ := hF.envWrite_cycleFree hC hb hw₀ fun _ _ hold _ =>
        ⟨fun x hx => hold (by
          simp [Value.toBC, Value.initLfts, BC.Ty.lifetimes, BC.LftVar.freeLifetimes] at hx ⊢
          tauto), .of_leaf rfl fun e => by
          cases e with
          | var | deref | loan | cycle | bot | field | ifThenElse => rfl⟩
      /- the cyclic mutable loan given back into is an escaped cycle entry at an invisible
         outer path: its borrow, at the disjoint `π_b`, is the only one of identifier `ℓ` -/
      have hobC : ∀ x root, (BC.Binder.named x, root) ∈ Ω₁.outFrames.bindings →
          Read root π_l.projs (.cyclicMutLoan vis_l ℓ Α_c α_l τ_f τs) →
          ¬ root.VisibleAlong π_l.projs ∧
            ((∃ a ∈ (Value.cyclicMutLoan vis_l ℓ Α_c α_l τ_f τs).hardInitLfts,
              a ∉ Ξ.frozen ∧ a ∉ Ω.hidden) ∨
              (Value.cyclicMutLoan vis_l ℓ Α_c α_l τ_f τs).EscapedAt root π_l.projs) := by
        intro x root hm hrd
        obtain ⟨j, hj, hgj⟩ := Env.mem_outFrames_bindings_iff.mp hm
        have hlk : Ω₁.lookup j = some root := by simp [Env.lookup, hgj]
        refine ⟨fun hvis => ?_, .inr (.inr ⟨ℓ, rfl, fun S T y hPS hT hy hid => ?_⟩)⟩
        · have := hC₁.read (π := ⟨j, π_l.projs⟩) (.base hlk hrd) ⟨x, root, hgj, hvis⟩
            (by unfold Env.OutsideCurFrame; omega) [] _ (.base rfl rfl) (Value.visibleAlong_nil _)
          simp [Value.isCycleEntry] at this
        · have hq : EnvRead Ω₁ ⟨j, S⟩ y := .base hlk hy
          rcases EnvWrite.read_cases hw₀ hq with ⟨hd, hq₀⟩ | ⟨S', hqe, hS'⟩ |
              ⟨S', hpe, hS'ne, old, hold, hwo⟩
          · have he := hwf.borrowUnique hb hq₀ (by simp [Value.mutBorrowId]) hid
            subst he
            exact hd.1 ⟨rfl, List.prefix_refl _⟩
          · cases S' with
            | nil =>
                obtain rfl : y = _ := Read.det hS' (.base rfl rfl)
                simp [Value.mutBorrowId] at hid
            | cons e S' =>
                obtain ⟨d, hd, -⟩ := Read.cons_iff.mp hS'
                cases e with | deref | loan | bot | var | cycle | field _ | ifThenElse => simp [Value.childAt] at hd
          · cases S' with
            | nil => exact hS'ne rfl
            | cons e₁ S' =>
                have he := hwf.borrowUnique hb hold (by simp [Value.mutBorrowId])
                  (hwo.mutBorrowId_cons ▸ hid)
                rw [he] at hpe
                have := congrArg (fun p : Path => p.projs.length) hpe
                simp at this
      have hs₀ := EnvWrite.subtype_at (D := D) (Δ := Δ.toBC) (G := Env.hctx Ξ.thaw Ω)
          hb hw₀ fun _ _ _ => by
        simp only [Value.toBC]
        exact .mutBorrow rfl rfl (.deadLe (hdead hv.2.1)) (.reflOld rfl) (.reflOld rfl)
      have hs₁ := EnvWrite.subtype_at (D := D) (Δ := Δ.toBC) (G := Env.hctx Ξ.thaw Ω)
        ((hw₀.read_disjoint hdisj).mpr hl) hw₁ fun _ _ =>
          Value.giveBack_cyclicMutLoan_le hseq.toBC_latest
      have hvw₁ := hw₀.variantsWf hvwΩ (.of_leaf (fun _ _ _ _ _ => nofun) (fun e => by cases e with | var | deref | loan | cycle | bot | field | ifThenElse => rfl))
      exact ⟨Env.KillStepsCarryQ.two_writes (hvw := hvwΩ) (hvn₀ := (.of_leaf (fun _ _ _ _ _ => nofun) (fun e => by cases e with | var | deref | loan | cycle | bot | field | ifThenElse => rfl))) hb hw₀ hs₀
        (Value.NoMutBorrow.of_childless (PathElem.forall_tu rfl rfl rfl rfl rfl (fun _ => rfl) rfl)
          (fun _ _ _ _ _ _ => nofun))
        ((hw₀.read_disjoint hdisj).mpr hl) hw₁ hs₁ hK hPdL
        (hbelowO _ _ _ _ ((hw₀.read_disjoint hdisj).mpr hl) hw₁ hvw₁ hs₁ (EnvWrite.outOffset_eq hw₀)
          (coverOf h₁ (fun _ _ _ _ _ _ h => by cases h) hobC _)
          (.giveBack (.cyclicMutBorrow hb hl hdisj hw₀ hsrc hos hseq hw₁))),
        Env.RevealCarry.two_writes_step (hvw := hvwΩ) (hvn₀ := (.of_leaf (fun _ _ _ _ _ => nofun) (fun e => by cases e with | var | deref | loan | cycle | bot | field | ifThenElse => rfl))) hb hw₀ (fun _ _ _ _ hr' hw' hv' h => h.envWrite_leaf hv' hr' hw' hs₀
          (PathElem.forall_tu rfl rfl rfl rfl rfl (fun _ => rfl) rfl) (by simp [Value.IsContentContainer])
          (by simp [Value.hardInitLfts])) ((hw₀.read_disjoint hdisj).mpr hl) hw₁
          (giveR h₁ hs₁ (fun _ _ _ _ _ _ h => by cases h) hobC) hleW, hfrz,
        .ofReal <| Env.KillStepsCarryV.two_writes (hvw := hvwΩ) (hvn₀ := (.of_leaf (fun _ _ _ _ _ => nofun) (fun e => by cases e with | var | deref | loan | cycle | bot | field | ifThenElse => rfl))) hb hw₀ hs₀
        (Value.NoMutBorrow.of_childless (PathElem.forall_tu rfl rfl rfl rfl rfl (fun _ => rfl) rfl)
          (fun _ _ _ _ _ _ => nofun))
        ((hw₀.read_disjoint hdisj).mpr hl) hw₁ hs₁ hK
        (hbelowV _ _ _ _ ((hw₀.read_disjoint hdisj).mpr hl) hw₁ hvw₁ hs₁ (EnvWrite.outOffset_eq hw₀)
          (coverOf h₁ (fun _ _ _ _ _ _ h => by cases h) hobC _))⟩
  | virtualMutLoan hl hd hsplit hsrc hos hseq hw =>
      have hs := EnvWrite.subtype_at (D := D) (Δ := Δ.toBC) (G := Env.hctx Ξ.thaw Ω)
          hl hw fun _ _ =>
        Value.giveBack_virtualMutLoan_le hseq.toBC_latest (hsplit.imp (·.2) (·.2))
      exact ⟨Env.KillStepsCarryQ.one_write (hvw := .inl hvwΩ) hl hw hs hK hPdL (hbelowO _ _ _ _ hl hw hvwΩ hs (fun _ => rfl)
          (coverOf horc (fun _ _ _ _ _ _ h => by cases h)
          (dyingOb hF (by simp [Value.initLfts]) (by simp [Value.hardInitLfts]) hd) _)
          (.giveBack (.virtualMutLoan hl hd hsplit hsrc hos hseq hw))),
        Env.RevealCarry.of_writeV hl hw hleW hvwΩ fun k F π' _ _ hq hr' hw' hv' h =>
          giveR horc hs (fun _ _ _ _ _ _ h => by cases h)
            (dyingOb hF (by simp [Value.initLfts]) (by simp [Value.hardInitLfts]) hd) k F π' hq hr'
            hw' hv' h, hfrz,
        .ofReal <| Env.KillStepsCarryV.one_write (hvw := .inl hvwΩ) hl hw hs hK (hbelowV _ _ _ _ hl hw hvwΩ hs (fun _ => rfl)
          (coverOf horc (fun _ _ _ _ _ _ h => by cases h)
          (dyingOb hF (by simp [Value.initLfts]) (by simp [Value.hardInitLfts]) hd) _))⟩
  | @mutBorrowCyclic π_b π_l vis_l ℓ Α_c α₀ α_l α α'_l τ_p_0 τ_p τ_f τs v_c v'_c hb hl hα₀ hsplit
      hwi hw =>
      obtain ⟨Α, hv⟩ := readV hb
      have hle := hwi.subtype_back_le (D := D) (Δ := Δ) (Γ := Env.hctx Ξ.thaw Ω)
        (hb.child_read rfl hl) (Value.cyclicMutLoan_le_mutLoan (hsplit.imp (·.2) (·.2)))
        ((hvwΩ _ _ hb).child (e := .deref) rfl)
      have hs := EnvWrite.subtype_at (D := D) (Δ := Δ.toBC) (G := Env.hctx Ξ.thaw Ω)
          hb hw fun _ _ _ => by
        simp only [Value.toBC]
        exact .mutBorrow rfl rfl (.deadLe (hdead (hα₀.leDead hv.1))) (.reflOld rfl) (hle _)
      have hcv := hb.child_read rfl hl
      have hlo : ∀ e, (Value.mutLoan vis_l ℓ α₀ α_l τ_f τs).childAt e = none :=
        PathElem.forall_tu rfl rfl rfl rfl rfl (fun _ => rfl) rfl
      have hln : ∀ e, (Value.cyclicMutLoan vis_l ℓ Α_c α'_l τ_f τs).childAt e = none :=
        PathElem.forall_tu rfl rfl rfl rfl rfl (fun _ => rfl) rfl
      have hlow := Value.cyclicMutLoan_le_mutLoan (D := D) (Δ := Δ)
        (K := Env.hctx Ξ.thaw Ω) (vis_l := vis_l) (ℓ := ℓ) (Α_c := Α_c) (α₀ := α₀) (τ_f := τ_f)
        (τs := τs) (hsplit.imp (·.2) (·.2))
      have hnv : ∀ k (π' : Path), π'.pos + Env.outOffset k Ω = π_b.pos → π'.projs = π_b.projs →
          (Env.outFrames^[k] Ω).OutsideCurFrame π' →
          ∀ S, ¬ (Env.outFrames^[k] Ω).VisiblePath (π' ++ (PathElem.deref :: S)) :=
        fun k π' hp hq hout S => Env.not_visiblePath_append
          (invisAt (by simp [Value.initLfts]) hα₀ hb hw k π' hp hq hout) (PathElem.deref :: S)
      refine ⟨Env.KillStepsCarryQ.cyclicConvert (hvw := hvwΩ) hPdL hb hw hs hK hnv rfl
          (fun _ _ _ _ _ _ _ _ _ h => by cases h) hcv hwi hlo hln
          (fun _ _ _ _ _ _ _ _ _ h => by cases h) hlow,
        Env.RevealCarry.of_writeV hb hw hleW hvwΩ fun k F π' _ _ hq hr' hw' hv' h =>
          Env.RevealPayload.envWrite hr' hw' fun root root' hlk hrd hwr => ?_, hfrz,
        .ofReal <| Env.KillStepsCarryV.cyclicConvert (hvw := hvwΩ) hb hw hs hK hnv rfl
          (fun _ _ _ _ _ _ _ _ _ h => by cases h) hcv hwi hlo hln
          (fun _ _ _ _ _ _ _ _ _ h => by cases h) hlow⟩
      rw [hq] at hrd hwr
      refine h.cyclicConvert hlk hv' hrd hwr (.inl fun x r hm hr'' hvis => ?_)
        (hrd.append (Read.cons_iff.mpr ⟨v_c, rfl, hcv⟩)) hwi
        (hth.lftLe (lftLe_of_live_or_dead hsplit)) (.derefMutBorrow rfl rfl rfl (.base rfl rfl))
        rfl rfl (fun e d hd' => by
          cases e with
          | cycle =>
              simp [Value.childAt] at hd' ⊢
              exact hd'.symm
          | deref | loan | bot | var | field _ | ifThenElse => simp [Value.childAt] at hd') rfl
        (by simp [Value.hardInitLfts]) (fun Α => by
          simp only [Value.toBC]
          exact .mutBorrow rfl rfl (.deadLe (hdead (hα₀.leDead hv.1))) (.reflOld rfl) (.reflOld rfl))
      have hm₀ := Env.mem_outFrames_of_iterate k hm
      rcases hr'' with hr'' | hr''
      · exact hfnd ((Finset.union_subset_union (hr''.toBC_lifetimes_subset hvis)
          (hr''.initLfts_subset hvis)).trans (hF x r hm₀)
          (Finset.mem_union_right _ (by simp [Value.initLfts]))) hα₀
      · exact hfnd ((Finset.union_subset_union (hr''.toBC_lifetimes_subset hvis)
          (hr''.initLfts_subset hvis)).trans (hF x r hm₀)
          (Finset.mem_union_right _ (by simp [Value.initLfts]))) hα₀
  | @pinnedMutBorrowCyclic π_b π_l vis_l ℓ Α_c α₀ α_l β α'_l τ_p_0 τ_p τ_c τ_f τs v_c v'_c hb hl
      hα₀d hsplit hwi hw =>
      obtain ⟨Α, hv⟩ := readV hb
      have hs := EnvWrite.subtype_at (D := D) (Δ := Δ.toBC) (G := Env.hctx Ξ.thaw Ω)
          hb hw fun _ _ _ => by
        simp only [Value.toBC]
        exact .mutBorrow rfl rfl (.deadLe (hdead hv.2.2.2.2.2.2)) (.reflOld rfl) (.reflOld rfl)
      have hcv := hb.child_read rfl hl
      have hlo : ∀ e, (Value.mutLoan vis_l ℓ α₀ α_l τ_f τs).childAt e = none :=
        PathElem.forall_tu rfl rfl rfl rfl rfl (fun _ => rfl) rfl
      have hln : ∀ e, (Value.cyclicMutLoan vis_l ℓ Α_c α'_l τ_f τs).childAt e = none :=
        PathElem.forall_tu rfl rfl rfl rfl rfl (fun _ => rfl) rfl
      have hlow := Value.cyclicMutLoan_le_mutLoan (D := D) (Δ := Δ)
        (K := Env.hctx Ξ.thaw Ω) (vis_l := vis_l) (ℓ := ℓ) (Α_c := Α_c) (α₀ := α₀) (τ_f := τ_f)
        (τs := τs) (hsplit.imp (·.2) (·.2))
      have hnv : ∀ k (π' : Path), π'.pos + Env.outOffset k Ω = π_b.pos → π'.projs = π_b.projs →
          (Env.outFrames^[k] Ω).OutsideCurFrame π' →
          ∀ S, ¬ (Env.outFrames^[k] Ω).VisiblePath (π' ++ (PathElem.deref :: S)) :=
        fun k π' hp hq _ => Env.not_visiblePath_deref (EnvWrite.iterate_outFrames_at hb hw k hp hq).1
          rfl
      refine ⟨Env.KillStepsCarryQ.cyclicConvert (hvw := hvwΩ) hPdL hb hw hs hK hnv rfl
          (fun _ _ _ _ _ _ _ _ _ h => by cases h) hcv hwi hlo hln
          (fun _ _ _ _ _ _ _ _ _ h => by cases h) hlow,
        Env.RevealCarry.of_writeV hb hw hleW hvwΩ fun k F π' _ _ hq hr' hw' hv' h =>
          Env.RevealPayload.envWrite hr' hw' fun root root' hlk hrd hwr => ?_, hfrz,
        .ofReal <| Env.KillStepsCarryV.cyclicConvert (hvw := hvwΩ) hb hw hs hK hnv rfl
          (fun _ _ _ _ _ _ _ _ _ h => by cases h) hcv hwi hlo hln
          (fun _ _ _ _ _ _ _ _ _ h => by cases h) hlow⟩
      rw [hq] at hrd hwr
      exact h.cyclicConvert hlk hv' hrd hwr
        (.inr ⟨by simp [Value.IsContentContainer], by simp [Value.IsContentContainer]⟩)
        (hrd.append (Read.cons_iff.mpr ⟨v_c, rfl, hcv⟩)) hwi
        (hth.lftLe (lftLe_of_live_or_dead hsplit)) (.pinnedMutBorrow rfl rfl rfl (.base rfl rfl))
        rfl rfl (fun e d hd' => by
          cases e with
          | cycle =>
              simp [Value.childAt] at hd' ⊢
              exact hd'.symm
          | deref | loan | bot | var | field _ | ifThenElse => simp [Value.childAt] at hd') rfl
        (by simp [Value.hardInitLfts]) (fun Α => by
          simp only [Value.toBC]
          exact .mutBorrow rfl rfl (.deadLe (hdead hv.2.2.2.2.2.2)) (.reflOld rfl) (.reflOld rfl))
  | fakeMutLoan hr _ hw =>
      have hsv := swapV hr hw (⟨(PathElem.forall_tu rfl rfl rfl rfl rfl (fun _ => rfl) rfl),
          (PathElem.forall_tu rfl rfl rfl rfl rfl (fun _ => rfl) rfl),
          (PathElem.forall_tu rfl rfl rfl rfl rfl (fun _ => rfl) rfl),
          (fun _ _ _ _ _ _ _ _ => ⟨(fun h => by cases h), (fun h => by cases h)⟩)⟩)
          (fun _ _ _ _ _ _ h => by cases h) (PathElem.forall_tu rfl rfl rfl rfl rfl (fun _ => rfl) rfl)
            (PathElem.forall_tu (fun _ => by simp [Value.visibleChildAt]) (fun _ => by simp [Value.visibleChildAt]) (fun _ => by simp [Value.visibleChildAt]) (fun _ => by simp [Value.visibleChildAt]) (fun _ => by simp [Value.visibleChildAt]) (fun _ _ => by simp [Value.visibleChildAt]) (fun _ => by simp [Value.visibleChildAt]))
          (by simp [Value.IsContentContainer])
          (PathElem.forall_tu (by simp [Value.forgetSourceAt]) (by simp [Value.forgetSourceAt]) (by simp [Value.forgetSourceAt]) (by simp [Value.forgetSourceAt]) (by simp [Value.forgetSourceAt]) (fun _ => by simp [Value.forgetSourceAt]) (by simp [Value.forgetSourceAt]))
          (by simp [Value.hardInitLfts]) (fun _ _ _ _ _ _ _ h => by cases h) fun _ => by
          simp only [Value.toBC]
          exact .mutLoan rfl rfl (.deadLe (.emptyDead rfl)) (.reflOld rfl)
      exact ⟨Env.KillStepsCarryQ.of_write hr hw hK hPdL hvwΩ fun _ _ _ _ _ hr' hw' hv' h =>
        Env.KillStepsOutsideQ.fakeMutLoan h hv' hr' hw',
        swapR hr hw (PathElem.forall_tu rfl rfl rfl rfl rfl (fun _ => rfl) rfl)
            (PathElem.forall_tu (fun _ => by simp [Value.visibleChildAt]) (fun _ => by simp [Value.visibleChildAt]) (fun _ => by simp [Value.visibleChildAt]) (fun _ => by simp [Value.visibleChildAt]) (fun _ => by simp [Value.visibleChildAt]) (fun _ _ => by simp [Value.visibleChildAt]) (fun _ => by simp [Value.visibleChildAt]))
          (by simp [Value.IsContentContainer])
          (PathElem.forall_tu (by simp [Value.forgetSourceAt]) (by simp [Value.forgetSourceAt]) (by simp [Value.forgetSourceAt]) (by simp [Value.forgetSourceAt]) (by simp [Value.forgetSourceAt]) (fun _ => by simp [Value.forgetSourceAt]) (by simp [Value.forgetSourceAt]))
          (by simp [Value.hardInitLfts]) (fun _ _ _ _ _ _ _ h => by cases h) fun _ => by
          simp only [Value.toBC]
          exact .mutLoan rfl rfl (.deadLe (.emptyDead rfl)) (.reflOld rfl), hfrz, hsv⟩
  | cyclicMutBorrowKeep hr hw =>
      have hd := (Env.wellFormed_read_at hwfb hr hwf.declsWf).2.1
      have hsv := swapV hr hw (⟨(PathElem.forall_tu rfl rfl rfl rfl rfl (fun _ => rfl) rfl),
          (PathElem.forall_tu rfl rfl rfl rfl rfl (fun _ => rfl) rfl),
          (PathElem.forall_tu rfl rfl rfl rfl rfl (fun _ => rfl) rfl),
          (fun _ _ _ _ _ _ _ _ => ⟨(fun h => by cases h), (fun h => by cases h)⟩)⟩)
          (fun _ _ _ _ _ _ h => by cases h) (PathElem.forall_tu rfl rfl rfl rfl rfl (fun _ => rfl) rfl)
            (PathElem.forall_tu (fun _ => by simp [Value.visibleChildAt]) (fun _ => by simp [Value.visibleChildAt]) (fun _ => by simp [Value.visibleChildAt]) (fun _ => by simp [Value.visibleChildAt]) (fun _ => by simp [Value.visibleChildAt]) (fun _ _ => by simp [Value.visibleChildAt]) (fun _ => by simp [Value.visibleChildAt]))
          (by simp [Value.IsContentContainer])
          (PathElem.forall_tu (by simp [Value.forgetSourceAt]) (by simp [Value.forgetSourceAt]) (by simp [Value.forgetSourceAt]) (by simp [Value.forgetSourceAt]) (by simp [Value.forgetSourceAt]) (fun _ => by simp [Value.forgetSourceAt]) (by simp [Value.forgetSourceAt]))
          (by simp [Value.hardInitLfts]) (fun _ _ _ _ _ _ _ h => by cases h) fun _ => by
          simp only [Value.toBC]
          exact .mutBorrow rfl rfl (.deadLe hd) (.reflOld rfl) (.reflOld rfl)
      exact ⟨Env.KillStepsCarryQ.of_write hr hw hK hPdL hvwΩ fun _ _ _ _ _ hr' hw' hv' h =>
        Env.KillStepsOutsideQ.cyclicMutBorrowKeep h hv' hr' (Env.lftDead_run hd) hw',
        swapR hr hw (PathElem.forall_tu rfl rfl rfl rfl rfl (fun _ => rfl) rfl)
            (PathElem.forall_tu (fun _ => by simp [Value.visibleChildAt]) (fun _ => by simp [Value.visibleChildAt]) (fun _ => by simp [Value.visibleChildAt]) (fun _ => by simp [Value.visibleChildAt]) (fun _ => by simp [Value.visibleChildAt]) (fun _ _ => by simp [Value.visibleChildAt]) (fun _ => by simp [Value.visibleChildAt]))
          (by simp [Value.IsContentContainer])
          (PathElem.forall_tu (by simp [Value.forgetSourceAt]) (by simp [Value.forgetSourceAt]) (by simp [Value.forgetSourceAt]) (by simp [Value.forgetSourceAt]) (by simp [Value.forgetSourceAt]) (fun _ => by simp [Value.forgetSourceAt]) (by simp [Value.forgetSourceAt]))
          (by simp [Value.hardInitLfts]) (fun _ _ _ _ _ _ _ h => by cases h) fun _ => by
          simp only [Value.toBC]
          exact .mutBorrow rfl rfl (.deadLe hd) (.reflOld rfl) (.reflOld rfl), hfrz, hsv⟩
  | pinnedMutBorrowReset hr _ hw =>
      have hd := (Env.wellFormed_read_at hwfb hr hwf.declsWf).2.2.2.2.2.2
      have hsv := swapV hr hw (⟨(PathElem.forall_tu rfl rfl rfl rfl rfl (fun _ => rfl) rfl),
          (PathElem.forall_tu rfl rfl rfl rfl rfl (fun _ => rfl) rfl),
          (PathElem.forall_tu rfl rfl rfl rfl rfl (fun _ => rfl) rfl),
          (fun _ _ _ _ _ _ _ _ => ⟨(fun h => by cases h), (fun h => by cases h)⟩)⟩)
          (fun _ _ _ _ _ _ h => by cases h) (PathElem.forall_tu rfl rfl rfl rfl rfl (fun _ => rfl) rfl)
            (PathElem.forall_tu (fun _ => by simp [Value.visibleChildAt]) (fun _ => by simp [Value.visibleChildAt]) (fun _ => by simp [Value.visibleChildAt]) (fun _ => by simp [Value.visibleChildAt]) (fun _ => by simp [Value.visibleChildAt]) (fun _ _ => by simp [Value.visibleChildAt]) (fun _ => by simp [Value.visibleChildAt]))
          (by simp [Value.IsContentContainer])
          (PathElem.forall_tu (by simp [Value.forgetSourceAt]) (by simp [Value.forgetSourceAt]) (by simp [Value.forgetSourceAt]) (by simp [Value.forgetSourceAt]) (by simp [Value.forgetSourceAt]) (fun _ => by simp [Value.forgetSourceAt]) (by simp [Value.forgetSourceAt]))
          (by simp [Value.hardInitLfts]) (fun _ _ _ _ _ _ _ h => by cases h) fun _ => by
          simp only [Value.toBC]
          exact .mutBorrow rfl rfl (.deadLe hd) (.reflOld rfl) (.reflOld rfl)
      exact ⟨Env.KillStepsCarryQ.of_write hr hw hK hPdL hvwΩ fun _ _ _ _ _ hr' hw' hv' h =>
        Env.KillStepsOutsideQ.pinnedMutBorrowReset h hv' hr' (Env.lftDead_run hd) hw',
        swapR hr hw (PathElem.forall_tu rfl rfl rfl rfl rfl (fun _ => rfl) rfl)
            (PathElem.forall_tu (fun _ => by simp [Value.visibleChildAt]) (fun _ => by simp [Value.visibleChildAt]) (fun _ => by simp [Value.visibleChildAt]) (fun _ => by simp [Value.visibleChildAt]) (fun _ => by simp [Value.visibleChildAt]) (fun _ _ => by simp [Value.visibleChildAt]) (fun _ => by simp [Value.visibleChildAt]))
          (by simp [Value.IsContentContainer])
          (PathElem.forall_tu (by simp [Value.forgetSourceAt]) (by simp [Value.forgetSourceAt]) (by simp [Value.forgetSourceAt]) (by simp [Value.forgetSourceAt]) (by simp [Value.forgetSourceAt]) (fun _ => by simp [Value.forgetSourceAt]) (by simp [Value.forgetSourceAt]))
          (by simp [Value.hardInitLfts]) (fun _ _ _ _ _ _ _ h => by cases h) fun _ => by
          simp only [Value.toBC]
          exact .mutBorrow rfl rfl (.deadLe hd) (.reflOld rfl) (.reflOld rfl), hfrz, hsv⟩
  | @cyclicMutLoan π vis ℓ Α_c α τ_f τs hr _ hw =>
      have hlv := leafV hr hw (fun _ => by
          cases vis with
          | true =>
              simp only [Value.toBC]
              exact .mutLoan rfl rfl (.deadLe (.emptyDead rfl)) (.reflOld rfl)
          | false => simp only [Value.toBC]; exact .reflOld rfl)
        (.of_leaf (by simp [Value.hardInitLfts]) (by simp [Value.IsContentContainer])
          (PathElem.forall_tu rfl rfl rfl rfl rfl (fun _ => rfl) rfl)) (fun _ _ _ _ _ _ h => by cases h)
          (PathElem.forall_tu rfl rfl rfl rfl rfl (fun _ => rfl) rfl) (fun _ _ _ _ _ _ h => by cases h)
      exact ⟨Env.KillStepsCarryQ.of_write hr hw hK hPdL hvwΩ fun _ _ _ _ _ hr' hw' hv' h =>
        Env.KillStepsOutsideQ.cyclicMutLoan h hv' hr' hw',
        leafR hr hw (fun _ => by
          cases vis with
          | true =>
              simp only [Value.toBC]
              exact .mutLoan rfl rfl (.deadLe (.emptyDead rfl)) (.reflOld rfl)
          | false => simp only [Value.toBC]; exact .reflOld rfl)
        (.of_leaf (by simp [Value.hardInitLfts]) (by simp [Value.IsContentContainer])
          (PathElem.forall_tu rfl rfl rfl rfl rfl (fun _ => rfl) rfl)) (fun _ _ _ _ _ _ h => by cases h), hfrz, hlv⟩
  | @resBorrowKeep π res ℓ α₀ α β₀ β τ_p τ_f_0 τ_f τs hr hd _ hw =>
      have hlv := leafV hr hw (fun _ => by
          cases res with
          | true =>
              simp only [Value.toBC]
              exact .resBorrow (α := some α) (α' := some α) (β := none) (β' := β)
                (τ_p := latestFuture τ_p τs) (τ'_p := latestFuture τ_p τs) (τ_f := τ_f)
                (τ'_f := τ_f) rfl (by cases β with | none => rfl | some _ => rfl) (.reflOld rfl) (.deadLe hd)
                (.reflOld rfl) (.reflOld rfl)
          | false =>
              simp only [Value.toBC]
              exact .mutBorrow rfl rfl (.deadLe hd) (.reflOld rfl) (.reflOld rfl))
          (.of_leaf (fun a ha => by simpa [Value.hardInitLfts] using ha)
            (by simp [Value.IsContentContainer])
            (PathElem.forall_tu rfl rfl rfl rfl rfl (fun _ => rfl) rfl)) (fun _ _ _ _ _ _ h => by cases h)
          (PathElem.forall_tu rfl rfl rfl rfl rfl (fun _ => rfl) rfl) (fun _ _ _ _ _ _ h => by cases h)
      exact ⟨Env.KillStepsCarryQ.of_write hr hw hK hPdL hvwΩ fun _ _ _ _ _ hr' hw' hv' h =>
        Env.KillStepsOutsideQ.resBorrowKeep h hv' hr' (Env.lftDead_run hd) hw',
        leafR hr hw (fun _ => by
          cases res with
          | true =>
              simp only [Value.toBC]
              exact .resBorrow (α := some α) (α' := some α) (β := none) (β' := β)
                (τ_p := latestFuture τ_p τs) (τ'_p := latestFuture τ_p τs) (τ_f := τ_f)
                (τ'_f := τ_f) rfl (by cases β with | none => rfl | some _ => rfl) (.reflOld rfl) (.deadLe hd)
                (.reflOld rfl) (.reflOld rfl)
          | false =>
              simp only [Value.toBC]
              exact .mutBorrow rfl rfl (.deadLe hd) (.reflOld rfl) (.reflOld rfl))
          (.of_leaf (fun a ha => by simpa [Value.hardInitLfts] using ha)
            (by simp [Value.IsContentContainer])
            (PathElem.forall_tu rfl rfl rfl rfl rfl (fun _ => rfl) rfl)) (fun _ _ _ _ _ _ h => by cases h), hfrz, hlv⟩
  | @resBorrowActivate π_l π_b π_src res_l res_b vis vis' ℓ α₀ α_b β₀ β'_l α_l β_b β_l τ_p_l τ_f_l
      τ_p_b τ_f_b_0 τ_f_b τ_s_l τ_s_b v_c v_p v_b v'_b v_l v'_l v''_l v_src Ω₁ P_src Α_b
      hl hb hd hdisj hsrc hos hseq hvb hv'b hβ' hvis' hvl hv'l hv''l hw₀ hw₁ =>
      subst hvb hv'b hβ' hvis' hvl hv'l hv''l
      have h₁ := horc.envWrite hF hC hl hw₀ fun root root' hlk hrd hwr _ hvisF => by
        have hP : ¬ root.VisibleAlong π_l.projs := fun hvis => hfnd
          ((hvisF hvis).1 (Finset.mem_union_right _ (by simp [Value.initLfts]))) hd
        refine horc.write_cover hlk hrd hwr (hvwΩ.root hlk) hP (fun Α => ?_) ?_
        · cases res_l with
          | false =>
              cases vis with
              | false =>
                  cases β_l with
                  | none =>
                      simp [Value.toBC]
                      exact .reflOld rfl
                  | some _ =>
                      simp [Value.toBC]
                      exact .reflOld rfl
              | true =>
                  cases β_l with
                  | none =>
                      simp [Value.toBC]
                      exact .reflOld rfl
                  | some _ =>
                      simp [Value.toBC]
                      exact .reflOld rfl
          | true =>
              cases vis with
              | false =>
                  cases β_l with
                  | none =>
                      simp [Value.toBC]
                      exact .reflOld rfl
                  | some _ =>
                      simp [Value.toBC]
                      exact .reflOld rfl
              | true =>
                  cases β_l with
                  | none =>
                      simp [Value.toBC]
                      exact .reflOld rfl
                  | some _ =>
                      simp [Value.toBC]
                      exact .reflOld rfl
        · cases res_l with
          | true =>
              exact hnew_of_qualified (fun _ _ _ _ _ _ hne => by cases hne)
                (by simp [Value.hardInitLfts]) (hdnf hd)
          | false =>
              refine hnew_of_hardWithin (fun _ _ _ _ _ _ hne => by cases hne) ?_
              cases vis with
              | false =>
                cases β_l with
                | none =>
                    simp only [Bool.false_eq_true, ↓reduceIte, Bool.and_true, Bool.and_false,
                      Option.isNone_none, Option.isSome_none,
                      Option.getD_none]
                    exact .of_children (by simp [Value.hardInitLfts]) rfl fun e c hc _ => by
                      cases e with
                      | loan =>
                          simp only [Value.childAt, reduceCtorEq] at hc
                      | deref | bot | var | cycle | field _ | ifThenElse => simp [Value.childAt] at hc
                | some _ =>
                    simp only [Bool.false_eq_true, ↓reduceIte, Bool.and_true, Bool.and_false,
                      Option.isNone_some, Option.isSome_some,
                      Option.getD_some]
                    exact .of_children (by simp [Value.hardInitLfts]) rfl fun e c hc _ => by
                      cases e with
                      | loan =>
                          simp only [Value.childAt, reduceCtorEq] at hc
                      | deref | bot | var | cycle | field _ | ifThenElse => simp [Value.childAt] at hc
              | true =>
                cases β_l with
                | none =>
                    simp only [Bool.false_eq_true, ↓reduceIte, Bool.and_true, Bool.and_false,
                      Option.isNone_none, Option.isSome_none,
                      Option.getD_none]
                    exact .of_children (by simp [Value.hardInitLfts]) rfl fun e c hc _ => by
                      cases e with
                      | loan =>
                          simp only [Value.childAt, Option.some.injEq] at hc
                          subst hc
                          exact .of_children (by simp [Value.hardInitLfts]) rfl fun e c hc _ => by
                            cases e with
                            | deref | loan | bot | var | cycle | field _ | ifThenElse =>
                                simp [Value.childAt] at hc
                      | deref | bot | var | cycle | field _ | ifThenElse => simp [Value.childAt] at hc
                | some _ =>
                    simp only [Bool.false_eq_true, ↓reduceIte, Bool.and_true, Bool.and_false,
                      Option.isNone_some, Option.isSome_some,
                      Option.getD_some]
                    exact .of_children (by simp [Value.hardInitLfts]) rfl fun e c hc _ => by
                      cases e with
                      | loan =>
                          simp only [Value.childAt, reduceCtorEq] at hc
                      | deref | bot | var | cycle | field _ | ifThenElse => simp [Value.childAt] at hc
      obtain ⟨hF₁, hC₁⟩ := hF.envWrite_cycleFree hC hl hw₀ fun _ _ hold _ =>
        (hfnd (hold (by simp [Value.initLfts])) hd).elim
      obtain ⟨heq₀, hno₀⟩ := Value.resActivate_loan
      have hs₁ := EnvWrite.subtype_at (D := D) (Δ := Δ.toBC) (G := Env.hctx Ξ.thaw Ω)
        ((hw₀.read_disjoint hdisj).mpr hb) hw₁ fun _ _ _ =>
          .reflOld (Value.resActivate_borrow hseq.toBC_latest)
      have hvw₁ := hw₀.variantsWf hvwΩ Value.resBorrowActivate_loan_variantsWf
      exact ⟨Env.KillStepsCarryQ.two_writes (hvw := hvwΩ) (hvn₀ := Value.resBorrowActivate_loan_variantsWf) hl hw₀ (fun _ => .reflOld heq₀) hno₀
        ((hw₀.read_disjoint hdisj).mpr hb) hw₁ hs₁ hK hPdL
        (hbelowO _ _ _ _ ((hw₀.read_disjoint hdisj).mpr hb) hw₁ hvw₁ hs₁ (EnvWrite.outOffset_eq hw₀)
          (coverOf h₁ (fun _ _ _ _ _ _ h => by cases h)
          (dyingOb hF₁ (by simp [Value.initLfts]) (by simp [Value.hardInitLfts]) hd) _)
          (.giveBack (.resBorrowActivate hl hb hd hdisj hsrc hos hseq rfl rfl rfl rfl rfl rfl rfl
            hw₀ hw₁))),
        Env.RevealCarry.two_writes_step (hvw := hvwΩ) (hvn₀ := Value.resBorrowActivate_loan_variantsWf) hl hw₀ (fun _ _ _ _ hr' hw' hv' h =>
          h.envWrite_hardAll hv' hr' hw' (fun _ => .reflOld heq₀) Value.resActivate_loan_hardAll
            (fun _ _ _ _ _ _ h => by cases h)
            (hinvis (by simp [Value.initLfts]) hd hr'))
          ((hw₀.read_disjoint hdisj).mpr hb) hw₁
          (giveR h₁ hs₁ (fun _ _ _ _ _ _ h => by cases h)
            (dyingOb hF₁ (by simp [Value.initLfts]) (by simp [Value.hardInitLfts]) hd))
          hleW, hfrz,
        .ofReal <| Env.KillStepsCarryV.two_writes (hvw := hvwΩ) (hvn₀ := Value.resBorrowActivate_loan_variantsWf) hl hw₀ (fun _ => .reflOld heq₀) hno₀
        ((hw₀.read_disjoint hdisj).mpr hb) hw₁ hs₁ hK
        (hbelowV _ _ _ _ ((hw₀.read_disjoint hdisj).mpr hb) hw₁ hvw₁ hs₁ (EnvWrite.outOffset_eq hw₀)
          (coverOf h₁ (fun _ _ _ _ _ _ h => by cases h)
          (dyingOb hF₁ (by simp [Value.initLfts]) (by simp [Value.hardInitLfts]) hd) _))⟩
  | @resBorrowCyclic π_l Pi_b res_l res_b vis vis' ℓ Α_c α₀ α_b β₀ β'_l α_l β_b β_l τ_p_l τ_f_l
      τ_p_b τ_f_b_0 τ_f_b τ_s_l τ_s_b v_c v'_c v_b v'_b v_l v'_l v''_l
      hl hrb hdc hvb hv'b hwi hβ' hvis' hvl hv'l hv''l hw =>
      subst hvb hv'b hβ' hvis' hvl hv'l hv''l
      have hle := hwi.subtype_back_le (D := D) (Δ := Δ) (Γ := Env.hctx Ξ.thaw Ω) hrb
        (fun _ => .reflOld Value.resCyclic_borrow) ((hvwΩ _ _ hl).child (e := .loan) rfl)
      /- the content given back lies below the cyclic reserved loan, a forgettability source -/
      have hsrc : ∀ {u : Value}, u.MutBorrowsSourced → ∀ {a : Option Lifetime} {b : BC.Ty}
          {c : Option Lifetime} {d : BC.Ty} {f : BC.Ty},
          (Value.activatedResLoan a b f c d u).MutBorrowsSourced := fun hu =>
        Value.MutBorrowsSourced.of_children (fun _ _ _ _ _ _ h => by cases h) fun e d hd => by
          cases e with
          | loan =>
              simp only [Value.childAt, Option.some.injEq] at hd
              subst hd
              exact hu
          | _ => simp [Value.childAt] at hd
      have hL : (Value.cyclicResLoan (vis && β_l.isSome) ℓ Α_c β₀ (β_l.getD β₀) τ_f_l τ_s_l
          v'_c).MutBorrowsSourced :=
        Value.MutBorrowsSourced.of_sources (fun _ _ _ _ _ _ h => by cases h) fun e d hd => by
          cases e with
          | loan => simp [Value.forgetSourceAt]
          | _ => simp [Value.childAt] at hd
      have hL' : (if (vis && β_l.isNone) = true then
          Value.fakeMutLoan none (.cyclicResLoan (vis && β_l.isSome) ℓ Α_c β₀ (β_l.getD β₀) τ_f_l
            τ_s_l v'_c)
          else .cyclicResLoan (vis && β_l.isSome) ℓ Α_c β₀ (β_l.getD β₀) τ_f_l τ_s_l
            v'_c).MutBorrowsSourced := by
        split
        · refine Value.MutBorrowsSourced.of_children (fun _ _ _ _ _ _ h => by cases h)
            fun e d hd => ?_
          cases e with
          | loan =>
              simp only [Value.childAt, Option.some.injEq] at hd
              subst hd
              exact hL
          | _ => simp [Value.childAt] at hd
        · exact hL
      have hmw : Env.MovingWrite D Δ (Env.hctx Ξ Ω) Ω.hidden Ω π_l
          (.resLoan res_l ℓ α₀ α_l τ_p_l v_c vis β₀ β_l τ_f_l τ_s_l)
          (if res_l then .activatedResLoan α_l τ_p_l v'_c.toBC β_l (latestFuture τ_f_l τ_s_l)
            (if (vis && β_l.isNone) = true then
              Value.fakeMutLoan none (.cyclicResLoan (vis && β_l.isSome) ℓ Α_c β₀ (β_l.getD β₀)
                τ_f_l τ_s_l v'_c)
            else .cyclicResLoan (vis && β_l.isSome) ℓ Α_c β₀ (β_l.getD β₀) τ_f_l τ_s_l v'_c)
          else if (vis && β_l.isNone) = true then
              Value.fakeMutLoan none (.cyclicResLoan (vis && β_l.isSome) ℓ Α_c β₀ (β_l.getD β₀)
                τ_f_l τ_s_l v'_c)
            else .cyclicResLoan (vis && β_l.isSome) ℓ Α_c β₀ (β_l.getD β₀) τ_f_l τ_s_l v'_c) :=
          .inr (by
        split
        · exact hsrc hL'
        · exact hL')
      exact ⟨Env.KillStepsCarryQ.one_write (hvw := .inl hvwΩ) hl hw (Value.resCyclic_loan_le hle) hK hPdL
        (hbelowO _ _ _ _ hl hw hvwΩ (Value.resCyclic_loan_le hle) (fun _ => rfl) hmw
          (.resBorrowCyclic hl hrb hdc hwi hw)),
        Env.RevealCarry.of_writeV hl hw hleW hvwΩ fun _ _ _ _ _ _ hr' hw' hv' h =>
          h.envWrite_within hv' hr' hw' (Value.resCyclic_loan_le hle)
            (fun _ _ _ _ _ => hinvis (by simp [Value.initLfts]) hdc hr')
            fun S u hS hf _ ⟨a, ha, haF⟩ => ⟨(fun _ _ _ _ _ _ h => by cases h), a,
              (Value.resCyclic_loan_hardInFree (α₀ := α₀) (v_c := v_c) S u hS hf) ha, haF⟩, hfrz,
        .ofReal <| Env.KillStepsCarryV.one_write (hvw := .inl hvwΩ) hl hw (Value.resCyclic_loan_le hle) hK
        (hbelowV _ _ _ _ hl hw hvwΩ (Value.resCyclic_loan_le hle) (fun _ => rfl) hmw)⟩
  | @cyclicResBorrow π_l π_b π_src vis ℓ Α_c β₀ β β_b τ_f τ_b_0 τ_b τ_p τs τs' v_c v_p v_src Ω₁
      P_src Α_b hl hb hdisj hsrc hos hseq hw₀ hw₁ =>
      have h₁ := horc.envWrite hF hC hl hw₀ fun root root' hlk hrd hwr _ _ => by
        by_cases hvis : root.VisibleAlong π_l.projs
        · exact horc.write_visibleLeaf hlk hrd hwr hvis
            ⟨by simp [Value.IsContentContainer], PathElem.forall_tu rfl rfl rfl rfl rfl (fun _ => rfl) rfl⟩
        · exact horc.write_cover hlk hrd hwr (hvwΩ.root hlk) hvis
            (fun Α => by
              cases vis with
              | false | true =>
                simp only [Value.toBC]
                exact .reflOld rfl)
            (hnew_of_hardWithin (fun _ _ _ _ _ _ hne => by cases hne)
              (.of_leaf (by simp [Value.hardInitLfts]) rfl (PathElem.forall_tu rfl rfl rfl rfl rfl (fun _ => rfl) rfl)))
      obtain ⟨hF₁, hC₁⟩ := hF.envWrite_cycleFree hC hl hw₀ fun _ _ hold _ =>
        ⟨fun x hx => hold (by
          cases vis with
          | false => simpa [Value.toBC, Value.initLfts] using hx
          | true =>
              simp [Value.toBC, Value.initLfts, BC.Ty.lifetimes, BC.LftVar.freeLifetimes]
                at hx ⊢
              tauto), .of_leaf rfl fun e => by
          cases e with
          | var | deref | loan | cycle | bot | field | ifThenElse => rfl⟩
      /- the cyclic reserved borrow, an escaped cycle entry at an invisible outer path -/
      have hobB : ∀ x root, (BC.Binder.named x, root) ∈ Ω₁.outFrames.bindings →
          Read root π_b.projs (.cyclicResBorrow ℓ Α_c β₀ β_b τ_b_0 τ_b τ_p τs') →
          ¬ root.VisibleAlong π_b.projs ∧
            ((∃ a ∈ (Value.cyclicResBorrow ℓ Α_c β₀ β_b τ_b_0 τ_b τ_p τs').hardInitLfts,
              a ∉ Ξ.frozen ∧ a ∉ Ω.hidden) ∨
              (Value.cyclicResBorrow ℓ Α_c β₀ β_b τ_b_0 τ_b τ_p τs').EscapedAt root
                π_b.projs) := by
        intro x root hm hrd
        obtain ⟨j, hj, hgj⟩ := Env.mem_outFrames_bindings_iff.mp hm
        have hlk : Ω₁.lookup j = some root := by simp [Env.lookup, hgj]
        refine ⟨fun hvis => ?_, .inr (.inl rfl)⟩
        have := hC₁.read (π := ⟨j, π_b.projs⟩) (.base hlk hrd) ⟨x, root, hgj, hvis⟩
          (by unfold Env.OutsideCurFrame; omega) [] _ (.base rfl rfl) (Value.visibleAlong_nil _)
        simp [Value.isCycleEntry] at this
      have hs₁ := EnvWrite.subtype_at (D := D) (Δ := Δ.toBC) (G := Env.hctx Ξ.thaw Ω)
        ((hw₀.read_disjoint hdisj).mpr hb) hw₁ fun _ _ _ =>
          .reflOld (Value.cyclicResBorrow_mutBorrow hseq.toBC_latest)
      have hvw₁ := hw₀.variantsWf hvwΩ Value.VariantsWf.mutLoan
      exact ⟨Env.KillStepsCarryQ.two_writes (hvw := hvwΩ) (hvn₀ := Value.VariantsWf.mutLoan) hl hw₀ (fun _ => .reflOld Value.cyclicResLoan_mutLoan)
        Value.NoMutBorrow.mutLoan ((hw₀.read_disjoint hdisj).mpr hb) hw₁ hs₁ hK hPdL
        (hbelowO _ _ _ _ ((hw₀.read_disjoint hdisj).mpr hb) hw₁ hvw₁ hs₁
          (EnvWrite.outOffset_eq hw₀)
          (coverOf h₁ (fun _ _ _ _ _ _ h => by cases h) hobB _)
          (.giveBack (.cyclicResBorrow hl hb hdisj hsrc hos hseq hw₀ hw₁))),
        Env.RevealCarry.two_writes_step (hvw := hvwΩ) (hvn₀ := Value.VariantsWf.mutLoan) hl hw₀ (fun _ _ _ _ hr' hw' hv' h =>
          h.envWrite_hardIn hv' hr' hw' (fun _ => .reflOld Value.cyclicResLoan_mutLoan)
            (.of_leaf (fun a ha => by simpa [Value.hardInitLfts] using ha)
              (by simp [Value.IsContentContainer]) (PathElem.forall_tu rfl rfl rfl rfl rfl (fun _ => rfl) rfl))
            (fun _ _ _ _ _ _ h => by cases h))
          ((hw₀.read_disjoint hdisj).mpr hb) hw₁
          (giveR h₁ hs₁ (fun _ _ _ _ _ _ h => by cases h) hobB) hleW, hfrz,
        .ofReal <| Env.KillStepsCarryV.two_writes (hvw := hvwΩ) (hvn₀ := Value.VariantsWf.mutLoan) hl hw₀ (fun _ => .reflOld Value.cyclicResLoan_mutLoan)
        Value.NoMutBorrow.mutLoan ((hw₀.read_disjoint hdisj).mpr hb) hw₁ hs₁ hK
        (hbelowV _ _ _ _ ((hw₀.read_disjoint hdisj).mpr hb) hw₁ hvw₁ hs₁
          (EnvWrite.outOffset_eq hw₀)
          (coverOf h₁ (fun _ _ _ _ _ _ h => by cases h) hobB _))⟩
  | cyclicResBorrowMutReturn hl hrb hd hwc hseq0 hsrc hos hseq hβ hv hw =>
      subst hβ hv
      have hs := EnvWrite.subtype_at (D := D) (Δ := Δ.toBC) (G := Env.hctx Ξ.thaw Ω)
          hl hw fun _ _ =>
        Value.mutReturn_le hseq.toBC_latest (BC.LftLe.endLft_le _ hth).1
      exact ⟨Env.KillStepsCarryQ.one_write (hvw := .inl hvwΩ) hl hw hs hK hPdL (hbelowO _ _ _ _ hl hw hvwΩ hs (fun _ => rfl)
          (coverOf horc (fun _ _ _ _ _ _ h => by cases h)
          (dyingOb hF (by simp [Value.initLfts]) (by simp [Value.hardInitLfts]) hd) _)
          (.giveBack (.cyclicResBorrowMutReturn hl hrb hd hwc hseq0 hsrc hos hseq rfl rfl hw))),
        Env.RevealCarry.of_writeV hl hw hleW hvwΩ fun k F π' _ _ hq hr' hw' hv' h =>
          giveR horc hs (fun _ _ _ _ _ _ h => by cases h)
            (dyingOb hF (by simp [Value.initLfts]) (by simp [Value.hardInitLfts]) hd) k F π' hq hr'
            hw' hv' h, hfrz,
        .ofReal <| Env.KillStepsCarryV.one_write (hvw := .inl hvwΩ) hl hw hs hK (hbelowV _ _ _ _ hl hw hvwΩ hs (fun _ => rfl)
          (coverOf horc (fun _ _ _ _ _ _ h => by cases h)
          (dyingOb hF (by simp [Value.initLfts]) (by simp [Value.hardInitLfts]) hd) _))⟩
  | cyclicResBorrowKeep hr hd _ hw =>
      have hlv := leafV hr hw (fun _ => by
          simp only [Value.toBC]
          exact .mutBorrow rfl rfl (.deadLe hd) (.reflOld rfl) (.reflOld rfl))
          (.of_leaf (fun a ha => by simpa [Value.hardInitLfts] using ha)
            (by simp [Value.IsContentContainer])
            (PathElem.forall_tu rfl rfl rfl rfl rfl (fun _ => rfl) rfl)) (fun _ _ _ _ _ _ h => by cases h)
          (PathElem.forall_tu rfl rfl rfl rfl rfl (fun _ => rfl) rfl) (fun _ _ _ _ _ _ h => by cases h)
      exact ⟨Env.KillStepsCarryQ.of_write hr hw hK hPdL hvwΩ fun _ _ _ _ _ hr' hw' hv' h =>
        Env.KillStepsOutsideQ.cyclicResBorrowKeep h hv' hr' (Env.lftDead_run hd) hw',
        leafR hr hw (fun _ => by
          simp only [Value.toBC]
          exact .mutBorrow rfl rfl (.deadLe hd) (.reflOld rfl) (.reflOld rfl))
          (.of_leaf (fun a ha => by simpa [Value.hardInitLfts] using ha)
            (by simp [Value.IsContentContainer])
            (PathElem.forall_tu rfl rfl rfl rfl rfl (fun _ => rfl) rfl)) (fun _ _ _ _ _ _ h => by cases h), hfrz, hlv⟩
  | activatedResBorrow hr hα hβ hw =>
      subst hα hβ
      have hsv := swapV hr hw (⟨(PathElem.forall_tu rfl rfl rfl rfl rfl (fun _ => rfl) rfl),
          (PathElem.forall_tu rfl rfl rfl rfl rfl (fun _ => rfl) rfl),
          (PathElem.forall_tu rfl rfl rfl rfl rfl (fun _ => rfl) rfl),
          (fun _ _ _ _ _ _ _ _ => ⟨(fun h => by cases h), (fun h => by cases h)⟩)⟩)
          (fun _ _ _ _ _ _ h => by cases h) (PathElem.forall_tu rfl rfl rfl rfl rfl (fun _ => rfl) rfl)
            (PathElem.forall_tu (fun _ => by simp [Value.visibleChildAt]) (fun _ => by simp [Value.visibleChildAt]) (fun _ => by simp [Value.visibleChildAt]) (fun _ => by simp [Value.visibleChildAt]) (fun _ => by simp [Value.visibleChildAt]) (fun _ _ => by simp [Value.visibleChildAt]) (fun _ => by simp [Value.visibleChildAt]))
          (by simp [Value.IsContentContainer])
          (PathElem.forall_tu (by simp [Value.forgetSourceAt]) (by simp [Value.forgetSourceAt]) (by simp [Value.forgetSourceAt]) (by simp [Value.forgetSourceAt]) (by simp [Value.forgetSourceAt]) (fun _ => by simp [Value.forgetSourceAt]) (by simp [Value.forgetSourceAt]))
          (by simp [Value.hardInitLfts]) (fun _ _ _ _ _ _ _ h => by cases h) fun _ => by
          simp only [Value.toBC]
          exact .resBorrow rfl rfl (BC.LftLe.endLft_le _ (BC.Ctx.Le.refl _)).1
            (BC.LftLe.endLft_le _ (BC.Ctx.Le.refl _)).2
            (.reflOld rfl) (.reflOld rfl)
      exact ⟨Env.KillStepsCarryQ.of_write hr hw hK hPdL hvwΩ fun _ _ _ _ _ hr' hw' hv' h =>
        Env.KillStepsOutsideQ.activatedResBorrow h hv' (fun _ hd => Env.lftDead_run hd) hr' hw',
        swapR hr hw (PathElem.forall_tu rfl rfl rfl rfl rfl (fun _ => rfl) rfl)
            (PathElem.forall_tu (fun _ => by simp [Value.visibleChildAt]) (fun _ => by simp [Value.visibleChildAt]) (fun _ => by simp [Value.visibleChildAt]) (fun _ => by simp [Value.visibleChildAt]) (fun _ => by simp [Value.visibleChildAt]) (fun _ _ => by simp [Value.visibleChildAt]) (fun _ => by simp [Value.visibleChildAt]))
          (by simp [Value.IsContentContainer])
          (PathElem.forall_tu (by simp [Value.forgetSourceAt]) (by simp [Value.forgetSourceAt]) (by simp [Value.forgetSourceAt]) (by simp [Value.forgetSourceAt]) (by simp [Value.forgetSourceAt]) (fun _ => by simp [Value.forgetSourceAt]) (by simp [Value.forgetSourceAt]))
          (by simp [Value.hardInitLfts]) (fun _ _ _ _ _ _ _ h => by cases h) fun _ => by
          simp only [Value.toBC]
          exact .resBorrow rfl rfl (BC.LftLe.endLft_le _ (BC.Ctx.Le.refl _)).1
            (BC.LftLe.endLft_le _ (BC.Ctx.Le.refl _)).2
            (.reflOld rfl) (.reflOld rfl), hfrz, hsv⟩
  | @resLoanKeep π res vis ℓ α₀ β₀ α β τ_p τ_f τs v_c hr hd _ hw =>
      have hsv := swapV hr hw (⟨(PathElem.forall_tu rfl rfl rfl rfl rfl (fun _ => rfl) rfl),
          (PathElem.forall_tu (by cases res with | false => rfl | true => rfl) (by cases res with | false => rfl | true => rfl) (by cases res with | false => rfl | true => rfl) (by cases res with | false => rfl | true => rfl) (by cases res with | false => rfl | true => rfl) (fun _ => by cases res with | false => rfl | true => rfl) (by cases res with | false => rfl | true => rfl)),
          (PathElem.forall_tu (by cases res with | false => rfl | true => rfl) (by cases res with | false => rfl | true => rfl) (by cases res with | false => rfl | true => rfl) (by cases res with | false => rfl | true => rfl) (by cases res with | false => rfl | true => rfl) (fun _ => by cases res with | false => rfl | true => rfl) (by cases res with | false => rfl | true => rfl)),
          (fun _ _ _ _ _ _ _ _ => ⟨(fun h => by cases h), (fun h => by cases h)⟩)⟩)
          (fun _ _ _ _ _ _ h => by cases h) (PathElem.forall_tu rfl rfl rfl rfl rfl (fun _ => rfl) rfl)
            (PathElem.forall_tu (fun _ => by cases res with | false => simp [Value.visibleChildAt] | true => simp [Value.visibleChildAt]) (fun _ => by cases res with | false => simp [Value.visibleChildAt] | true => simp [Value.visibleChildAt]) (fun _ => by cases res with | false => simp [Value.visibleChildAt] | true => simp [Value.visibleChildAt]) (fun _ => by cases res with | false => simp [Value.visibleChildAt] | true => simp [Value.visibleChildAt]) (fun _ => by cases res with | false => simp [Value.visibleChildAt] | true => simp [Value.visibleChildAt]) (fun _ _ => by cases res with | false => simp [Value.visibleChildAt] | true => simp [Value.visibleChildAt]) (fun _ => by cases res with | false => simp [Value.visibleChildAt] | true => simp [Value.visibleChildAt]))
          (by simp [Value.IsContentContainer])
          (PathElem.forall_tu (by cases res with | false => simp [Value.forgetSourceAt] | true => simp [Value.forgetSourceAt]) (by cases res with | false => simp [Value.forgetSourceAt] | true => simp [Value.forgetSourceAt]) (by cases res with | false => simp [Value.forgetSourceAt] | true => simp [Value.forgetSourceAt]) (by cases res with | false => simp [Value.forgetSourceAt] | true => simp [Value.forgetSourceAt]) (by cases res with | false => simp [Value.forgetSourceAt] | true => simp [Value.forgetSourceAt]) (fun _ => by cases res with | false => simp [Value.forgetSourceAt] | true => simp [Value.forgetSourceAt]) (by cases res with | false => simp [Value.forgetSourceAt] | true => simp [Value.forgetSourceAt]))
          (by simp [Value.hardInitLfts]) (fun _ _ _ _ _ _ _ h => by cases h) fun _ => by
          cases res with
          | false =>
              cases vis with
              | false | true =>
                simp only [Value.toBC]
                exact .reflOld rfl
          | true =>
              simp only [Value.toBC]
              exact .resLoan rfl rfl (.deadLe hd) (.reflOld rfl) (.reflOld rfl) (.reflOld rfl)
                (.reflOld rfl)
      exact ⟨Env.KillStepsCarryQ.of_write hr hw hK hPdL hvwΩ fun _ _ _ _ _ hr' hw' hv' h =>
        Env.KillStepsOutsideQ.resLoanKeep h hv' hr' (Env.lftDead_run hd) hw',
        swapR hr hw (PathElem.forall_tu rfl rfl rfl rfl rfl (fun _ => rfl) rfl)
            (PathElem.forall_tu (fun _ => by cases res with | false => simp [Value.visibleChildAt] | true => simp [Value.visibleChildAt]) (fun _ => by cases res with | false => simp [Value.visibleChildAt] | true => simp [Value.visibleChildAt]) (fun _ => by cases res with | false => simp [Value.visibleChildAt] | true => simp [Value.visibleChildAt]) (fun _ => by cases res with | false => simp [Value.visibleChildAt] | true => simp [Value.visibleChildAt]) (fun _ => by cases res with | false => simp [Value.visibleChildAt] | true => simp [Value.visibleChildAt]) (fun _ _ => by cases res with | false => simp [Value.visibleChildAt] | true => simp [Value.visibleChildAt]) (fun _ => by cases res with | false => simp [Value.visibleChildAt] | true => simp [Value.visibleChildAt]))
          (by simp [Value.IsContentContainer])
          (PathElem.forall_tu (by cases res with | false => simp [Value.forgetSourceAt] | true => simp [Value.forgetSourceAt]) (by cases res with | false => simp [Value.forgetSourceAt] | true => simp [Value.forgetSourceAt]) (by cases res with | false => simp [Value.forgetSourceAt] | true => simp [Value.forgetSourceAt]) (by cases res with | false => simp [Value.forgetSourceAt] | true => simp [Value.forgetSourceAt]) (by cases res with | false => simp [Value.forgetSourceAt] | true => simp [Value.forgetSourceAt]) (fun _ => by cases res with | false => simp [Value.forgetSourceAt] | true => simp [Value.forgetSourceAt]) (by cases res with | false => simp [Value.forgetSourceAt] | true => simp [Value.forgetSourceAt]))
          (by simp [Value.hardInitLfts]) (fun _ _ _ _ _ _ _ h => by cases h) fun _ => by
          cases res with
          | false =>
              cases vis with
              | false | true =>
                simp only [Value.toBC]
                exact .reflOld rfl
          | true =>
              simp only [Value.toBC]
              exact .resLoan rfl rfl (.deadLe hd) (.reflOld rfl) (.reflOld rfl) (.reflOld rfl)
                (.reflOld rfl), hfrz, hsv⟩
  | activatedResLoan hr hα hβ hw =>
      subst hα hβ
      have hsv := swapV hr hw (⟨(PathElem.forall_tu rfl rfl rfl rfl rfl (fun _ => rfl) rfl),
          (PathElem.forall_tu rfl rfl rfl rfl rfl (fun _ => rfl) rfl),
          (PathElem.forall_tu rfl rfl rfl rfl rfl (fun _ => rfl) rfl),
          (fun _ _ _ _ _ _ _ _ => ⟨(fun h => by cases h), (fun h => by cases h)⟩)⟩)
          (fun _ _ _ _ _ _ h => by cases h) (PathElem.forall_tu rfl rfl rfl rfl rfl (fun _ => rfl) rfl)
            (PathElem.forall_tu (fun _ => by simp [Value.visibleChildAt]) (fun _ => by simp [Value.visibleChildAt]) (fun _ => by simp [Value.visibleChildAt]) (fun _ => by simp [Value.visibleChildAt]) (fun _ => by simp [Value.visibleChildAt]) (fun _ _ => by simp [Value.visibleChildAt]) (fun _ => by simp [Value.visibleChildAt]))
          (by simp [Value.IsContentContainer])
          (PathElem.forall_tu (by simp [Value.forgetSourceAt]) (by simp [Value.forgetSourceAt]) (by simp [Value.forgetSourceAt]) (by simp [Value.forgetSourceAt]) (by simp [Value.forgetSourceAt]) (fun _ => by simp [Value.forgetSourceAt]) (by simp [Value.forgetSourceAt]))
          (by simp [Value.hardInitLfts]) (fun _ _ _ _ _ _ _ h => by cases h) fun _ => by
          simp only [Value.toBC]
          exact .resLoan rfl rfl (BC.LftLe.endLft_le _ (BC.Ctx.Le.refl _)).2
            (BC.LftLe.endLft_le _ (BC.Ctx.Le.refl _)).1
            (.reflOld rfl) (.reflOld rfl) (.reflOld rfl)
      exact ⟨Env.KillStepsCarryQ.of_write hr hw hK hPdL hvwΩ fun _ _ _ _ _ hr' hw' hv' h =>
        Env.KillStepsOutsideQ.activatedResLoan h hv' (fun _ hd => Env.lftDead_run hd) hr' hw',
        swapR hr hw (PathElem.forall_tu rfl rfl rfl rfl rfl (fun _ => rfl) rfl)
            (PathElem.forall_tu (fun _ => by simp [Value.visibleChildAt]) (fun _ => by simp [Value.visibleChildAt]) (fun _ => by simp [Value.visibleChildAt]) (fun _ => by simp [Value.visibleChildAt]) (fun _ => by simp [Value.visibleChildAt]) (fun _ _ => by simp [Value.visibleChildAt]) (fun _ => by simp [Value.visibleChildAt]))
          (by simp [Value.IsContentContainer])
          (PathElem.forall_tu (by simp [Value.forgetSourceAt]) (by simp [Value.forgetSourceAt]) (by simp [Value.forgetSourceAt]) (by simp [Value.forgetSourceAt]) (by simp [Value.forgetSourceAt]) (fun _ => by simp [Value.forgetSourceAt]) (by simp [Value.forgetSourceAt]))
          (by simp [Value.hardInitLfts]) (fun _ _ _ _ _ _ _ h => by cases h) fun _ => by
          simp only [Value.toBC]
          exact .resLoan rfl rfl (BC.LftLe.endLft_le _ (BC.Ctx.Le.refl _)).2
            (BC.LftLe.endLft_le _ (BC.Ctx.Le.refl _)).1
            (.reflOld rfl) (.reflOld rfl) (.reflOld rfl), hfrz, hsv⟩
  | enlargeCyclicSets he =>
      have hc := Env.KillCarry.of_cyclicSetsEq (D := D) (Δ := Δ) (L := L) (Φ := Φ) (Ξ := Ξ)
        he.cyclicSetsEq
      exact ⟨fun k F _ hk => by
          simp only [he.cyclicSetsEq.hctx Ξ.thaw]
          exact (hk.of_cyclicSetsEq (Env.CyclicSetsEq.iterate_outFrames he.cyclicSetsEq k)).mono_pd
            (hPdL k),
        hc.reveal, hc.frz, hc.stepsV⟩

/-- **The carry across a checked cleanup run** in the run's context
    `Env.hctx (Γs.kill Alpha) Ω`, whose end satisfies the reorganization invariant (each step
    reaches the source of the next one, or the end: `Env.CleanupFacts` of the state it reaches).
    Round 30: each step source satisfies the run's own reorganization invariant and outer-frame
    facts, from which the step gets the endable source of the value a give-back lands
    (`Call.Env.LandingSource_oft.of_phase`, E2 at the step's source). Round 32: the run is
    checked at the run's own witness (`ReorgEnd.CheckedAt`), which gives the invariant at each
    step source; `hphase` gives the outer-frame facts from it. -/
theorem Env.KillCarry.reorgEndChecked {D : BC.DeclCtx} {Δ : TyVarCtx} {L Φ : Nat → Finset Lifetime}
    {Γs : BC.LftCtx} {Alpha : Finset Lifetime} {Ω Ω' : Env} {Ω_r : BC.Env}
    (hstepsAt : ReorgEnd.CheckedAt D Δ (Env.hctx (Γs.kill Alpha) Ω) Γs Alpha Ω Ω')
    (hfin : Env.ReorgInvariant D Δ Γs Alpha Ω_r Ω')
    (hgroup : BC.NoOutliveFrozen Γs Alpha) {Γf : BC.LftCtx} (hF : Env.OuterFramesFrozen Γf Ω)
    (hfl : ∀ a ∈ Γf.frozen, a ∈ Γs.frozen ∨ a ∈ Ω.hidden)
    (hC : Ω.OuterCycleFree)
    (horc : Env.OuterRevealedCoveredAt D Δ (Γs.kill Alpha) Ω.hidden
      (Env.hctx (Γs.kill Alpha) Ω) Ω)
    (hvf : ∀ s, ReorgEnd.Checked D Δ (Env.hctx (Γs.kill Alpha) Ω) Ω s → Env.VarFrozenAt Φ s)
    (hpmb : Env.PmbDeadAllIn (Env.hctx (Γs.kill Alpha) Ω) Ω)
    {Ω₀ : Env} (hinv₀ : Env.SimInvariant D Δ Γs [] Ω₀)
    (hbatch : ShrEnvEnd (Env.hctx (Γs.kill Alpha) Ω₀) Ω₀ Ω)
    (hFp : ∀ a ∈ Γf.frozen, a ∈ Γs.frozen ∨ a ∈ Env.prot Γs Ω₀)
    (hvar₀ : ∀ s, ReorgEnd.Checked D Δ (Env.hctx (Γs.kill Alpha) Ω) Ω s →
      ∀ b ∈ s.bindings, ∀ {P : PathElems} {name : String} {w : Value},
        Read b.2 P (.var name w) → w.Frozen (Env.frozenCtx Γs.frozen))
    (hphase : ∀ s (Ω_rs : BC.Env),
      ReorgEnd.Checked D Δ (Env.hctx (Γs.kill Alpha) Ω) Ω s →
      Env.ReorgInvariant D Δ Γs Alpha Ω_rs s → Env.PhaseOuterFacts D Δ Γs Alpha s)
    (hLf : ∀ k, L k ⊆ Γs.frozen) :
    ∃ Pd' : Nat → Path → Prop,
      Env.KillCarryQ D Δ L Φ (Γs.kill Alpha) Ω (Γs.kill Alpha) Ω' (fun _ _ => False) Pd' ∧
      ∀ k q, Pd' k q → Env.RunLandedM33 D Δ (Env.hctx (Γs.kill Alpha) Ω) Ω Ω' k q := by
  have hsteps := hstepsAt.toChecked
  have hctx₀ : Env.hctx (Γs.kill Alpha) Ω = Env.hctx (Γs.kill Alpha) Ω₀ :=
    id (ReorgEnd.hctx_eq (D := D) (Δ := Δ) (ShrEnvEnd.toReorgEnd' hbatch))
  /- Round m167B (m161I's F2): the run's own per-root form of `outer_anchor` on the peeled outer
     roots, with (C2), against the frozen lifetimes `G₀` of `Γs^Ω₀`: seeded at the batch's source
     from the stored conjunct (`Env.anchCleanP_root_m160A`), kept along the batch and along each
     step of the run (`DirectReorgEnd.anchOKP_m160A`); each step reads (C2) from it. -/
  have hhid₀ : ∀ a, a ∈ Ω.hidden ↔ a ∈ Ω₀.hidden :=
    ReorgEnd.hidden_iff (D := D) (Δ := Δ) (ShrEnvEnd.toReorgEnd' hbatch)
  have hG₀ : ∀ a ∈ (Env.hctx Γs Ω₀).frozen, BC.LftLive (Env.hctx (Γs.kill Alpha) Ω) a := by
    intro a ha
    rcases Finset.mem_union.mp (show a ∈ Γs.frozen ∪ Env.frz Γs Ω₀ from ha) with hf | hf
    · exact (Env.hctx_live_mem_iff _ _ a).2 (.inl (hgroup.frozen_live hf))
    · exact (Env.hctx_live_mem_iff _ _ a).2
        (.inr ((hhid₀ a).mpr (List.mem_toFinset.mp (Env.frz_subset_hidden Γs Ω₀ hf))))
  have hA₀ : Env.AnchOKAllP_m160A (Env.hctx Γs Ω₀).frozen (fun _ _ => False) Ω := by
    have hOF : Env.OuterFrozen Γs Ω₀ := by
      simpa only [Env.consAnonList_nil] using hinv₀.core.outerFrozen
    have hAs : Env.OuterAnchStoredP_m155I Γs Ω₀ := by
      simpa only [Env.consAnonList_nil] using hinv₀.core.outerAnch
    have hcc : Ω₀.ClosedCycles := by simpa only [Env.consAnonList_nil] using hinv₀.closedCycles
    have hwf₀ : Env.WellFormedAndLive D Δ Γs Ω₀ := by
      simpa [Env.consAnonList] using hinv₀.core.wellFormedAndLive
    have hstart : Env.AnchOKAllP_m160A (Env.hctx Γs Ω₀).frozen (fun _ _ => False) Ω₀ :=
      fun i x root hi hget => Value.AnchStored_m151D.toAnchOK_m151D
        (hAs x root (Env.mem_outFrames_bindings_iff_m151D.mpr ⟨i, hi, hget⟩))
        (Env.anchCleanP_root_m160A hwf₀ hcc hget)
    have hG₀' : ∀ a ∈ (Env.hctx Γs Ω₀).frozen, BC.LftLive (Env.hctx (Γs.kill Alpha) Ω₀) a := by
      intro a ha
      rw [← hctx₀]
      exact hG₀ a ha
    exact ReorgEnd.anchOKP_m160A (D := D) (Δ := Δ) (Γf := Env.frozenCtx (Env.hctx Γs Ω₀).frozen)
      (ShrEnvEnd.toReorgEnd' hbatch) (fun x v hm => hOF x v hm) hcc.outerCycleFree hG₀' hG₀' hstart
  have facts : ∀ s : Env, (∃ (Γ₀ : BC.LftCtx) (A₀ : Finset Lifetime) (Ω_r : BC.Env),
      Env.hctx (Γs.kill Alpha) Ω = Env.hctx (Γ₀.kill A₀) s ∧
        Env.ReorgInvariant D Δ Γ₀ A₀ Ω_r s) →
      Env.CleanupFacts D Δ (Env.hctx (Γs.kill Alpha) Ω) s := by
    rintro s ⟨Γ₀, A₀, Ω_r, heq, hri⟩
    rw [heq]
    exact ⟨fun p hp => hri.wellFormed.bindingsWf p hp, hri.anonDroppable,
      fun p hp => Value.AnchorsDead.hctx_iff_hctx.mp (hri.hiddenWf.2.2.2.1 p.1 p.2 hp), _,
      hri.allValid⟩
  have hfinF : Env.CleanupFacts D Δ (Env.hctx (Γs.kill Alpha) Ω) Ω' :=
    facts Ω' ⟨Γs, Alpha, Ω_r, (id (ReorgEnd.hctx_eq hsteps.toReorgEnd)).symm, hfin⟩
  /- the contained fold anchors of a state of the run (`hidden_wf_end`) -/
  have contained : ∀ s : Env, (∃ (Γ₀ : BC.LftCtx) (A₀ : Finset Lifetime) (Ω_r : BC.Env),
      Env.hctx (Γs.kill Alpha) Ω = Env.hctx (Γ₀.kill A₀) s ∧
        Env.ReorgInvariant D Δ Γ₀ A₀ Ω_r s) →
      ∀ p ∈ s.bindings, p.2.AnchorsContained (Env.hctx (Γs.kill Alpha) Ω) := by
    rintro s ⟨Γ₀, A₀, Ω_r, heq, hri⟩ p hp
    rw [heq]
    exact hri.hiddenWf.2.2.2.2 p.1 p.2 hp
  suffices key : ∀ s,
      ReorgEnd.CheckedAt D Δ (Env.hctx (Γs.kill Alpha) Ω) Γs Alpha s Ω' →
      ReorgEnd.Checked D Δ (Env.hctx (Γs.kill Alpha) Ω) Ω s →
      Env.hctx (Γs.kill Alpha) s = Env.hctx (Γs.kill Alpha) Ω →
      (∀ a, a ∈ s.hidden ↔ a ∈ Ω.hidden) → Env.OuterFramesFrozen Γf s → s.OuterCycleFree →
      Env.AnchOKAllP_m160A (Env.hctx Γs Ω₀).frozen (fun _ _ => False) s →
      Env.OuterRevealedCoveredAt D Δ (Γs.kill Alpha) Ω.hidden
        (Env.hctx (Γs.kill Alpha) Ω) s →
      Env.PmbDeadAllIn (Env.hctx (Γs.kill Alpha) Ω) s →
      ∀ Pd : Nat → Path → Prop, ∃ Pd' : Nat → Path → Prop,
        Env.KillCarryQ D Δ L Φ (Γs.kill Alpha) s (Γs.kill Alpha) Ω' Pd Pd' ∧
        ∀ k q, Pd' k q → Pd k q ∨ Env.RunLandedM33 D Δ (Env.hctx (Γs.kill Alpha) Ω) s Ω' k q from by
    obtain ⟨Pd', h, hc⟩ := key Ω hstepsAt .refl rfl (fun _ => Iff.rfl) hF hC hA₀ horc hpmb
      (fun _ _ => False)
    exact ⟨Pd', h, fun k q hq => (hc k q hq).resolve_left id⟩
  intro s hs
  induction hs using Relation.ReflTransGen.head_induction_on with
  | refl =>
      exact fun _ _ _ _ _ _ _ _ Pd => ⟨Pd, Env.KillCarryQ.refl _ _ Pd, fun _ _ h => .inl h⟩
  | @head s t hlast hrest ih =>
      intro hpre hKs hh hFs hCs hAs horcs hpmbs Pd
      obtain ⟨hwf, hcyc, hstep, heq₀, Ω_rs, hsri⟩ := hlast
      /- the anchor carry of the step (round m167B), from the run's own per-root form -/
      have hlive_s : ∀ a ∈ Γf.frozen, BC.LftLive (Env.hctx (Γs.kill Alpha) Ω) a := fun a ha =>
        (Env.hctx_live_mem_iff _ _ a).2 ((hfl a ha).imp (hgroup a) id)
      have hAt := hstep.anchOKP_m160A hFs hCs hlive_s hG₀ hAs
      have hanch : Env.AnchCarryP_m155I L s t := DirectReorgEnd.anchCarryP_m167B hstep hFs hCs
        hlive_s (fun k a ha => (Env.hctx_live_mem_iff _ _ a).2 (.inl (hgroup a (hLf k ha))))
        (fun a ha => (Env.hctx_live_mem_iff _ _ a).2 (.inr ((hh a).mp ha)))
        (Env.AnchCleanP_m167B.of_own hAs)
        (DirectReorgEnd.namedOuterFrame (Γ := Env.frozenCtx Γf.frozen) (Alpha := ∅)
          (Env.frozenCtx_noOutlive _) hwf hstep hFs hCs fun a ha =>
            (Env.hctx_live_mem_iff _ _ a).2
              ((hfl a (Env.frozenCtx_killSet_live ha)).imp (hgroup a) id))
        (fun p hp => ((DirectReorgEnd.hiddenEndStep (K := Env.hctx (Γs.kill Alpha) Ω)
          (fun _ => Iff.rfl) hstep).anchorsPerm.mem_iff).2 hp)
      have hwfK := hwf
      have hlastC : ReorgEnd.CheckedAtStep D Δ (Env.hctx (Γs.kill Alpha) Ω) Γs Alpha s t :=
        ⟨hwf, hcyc, hstep, heq₀, Ω_rs, hsri⟩
      have hpret : ReorgEnd.Checked D Δ (Env.hctx (Γs.kill Alpha) Ω) Ω t :=
        hpre.trans (ReorgEnd.CheckedAt.toChecked (Relation.ReflTransGen.single hlastC))
      have hpostS : ReorgEnd.Checked D Δ (Env.hctx (Γs.kill Alpha) Ω₀) s Ω' := by
        rw [← hctx₀]
        exact ReorgEnd.CheckedAt.toChecked (Relation.ReflTransGen.head hlastC hrest)
      have hpreS : ReorgEnd.Checked D Δ (Env.hctx (Γs.kill Alpha) Ω₀) Ω s := by
        rw [← hctx₀]
        exact hpre
      have hvarS := hvar₀ s hpre
      have hsrcF := hphase s Ω_rs hpre hsri
      /- the contents of the pinned mutable borrows keep dead fold anchors in the run context
         (`Env.PmbDeadAllIn.reorgEndStep`, with `hidden_wf_end` at the source of the step) -/
      have hpmbt : Env.PmbDeadAllIn (Env.hctx (Γs.kill Alpha) Ω) t := by
        have h := Env.PmbDeadAllIn.reorgEndStep (Γ := Γs) (Α := Alpha) (fun x => by rw [heq₀])
          hsri.hiddenWf hstep (by rw [← heq₀]; exact hpmbs)
        rw [← heq₀] at h
        exact h
      obtain ⟨hFt, hCt⟩ := hstep.outerFramesFrozen_of_live hFs hCs fun a ha =>
        (Env.hctx_live_mem_iff _ _ a).2 ((hfl a ha).imp (hgroup a) id)
      have horct := hstep.outerRevealedCoveredAt hgroup hwf hFs hCs hh horcs (hfl := hfl)
      have hhs : ∀ a, a ∈ t.hidden ↔ a ∈ s.hidden :=
        fun a => (DirectReorgEnd.hidden_perm hstep).mem_iff
      have hKt : Env.hctx (Γs.kill Alpha) t = Env.hctx (Γs.kill Alpha) Ω :=
        (id (ReorgEnd.hctx_eq (D := D) (Δ := Δ)
          (Relation.ReflTransGen.single hstep))).trans hKs
      have htgt : Env.CleanupFacts D Δ (Env.hctx (Γs.kill Alpha) Ω) t := by
        rcases Relation.ReflTransGen.cases_head hrest with rfl |
          ⟨c, ⟨-, -, -, heq₁, Ω_r₁, hri₁⟩, -⟩
        · exact hfinF
        · exact facts t ⟨Γs, Alpha, Ω_r₁, heq₁, hri₁⟩
      have hcont : ∀ p ∈ t.bindings, p.2.AnchorsContained (Env.hctx (Γs.kill Alpha) Ω) := by
        rcases Relation.ReflTransGen.cases_head hrest with rfl |
          ⟨c, ⟨-, -, -, heq₁, Ω_r₁, hri₁⟩, -⟩
        · exact contained t ⟨Γs, Alpha, Ω_r, (id (ReorgEnd.hctx_eq hsteps.toReorgEnd)).symm, hfin⟩
        · exact contained t ⟨Γs, Alpha, Ω_r₁, heq₁, hri₁⟩
      have hpostT : ∃ (Γ₀ : BC.LftCtx) (A₀ : Finset Lifetime) (Ω_r : BC.Env),
          Env.hctx (Γs.kill Alpha) s = Env.hctx (Γ₀.kill A₀) t ∧
            Env.ReorgInvariant D Δ Γ₀ A₀ Ω_r t := by
        rcases Relation.ReflTransGen.cases_head hrest with rfl |
          ⟨c, ⟨-, -, -, heq₁, Ω_r₁, hri₁⟩, -⟩
        · exact ⟨Γs, Alpha, Ω_r, hKs.trans (id (ReorgEnd.hctx_eq hsteps.toReorgEnd)).symm, hfin⟩
        · exact ⟨Γs, Alpha, Ω_r₁, hKs.trans heq₁, hri₁⟩
      have hstepK : DirectReorgEnd D Δ (Env.hctx (Γs.kill Alpha) Ω) s t := hstep
      have hrestK : ReorgEnd D Δ (Env.hctx (Γs.kill Alpha) Ω) t Ω' :=
        (ReorgEnd.CheckedAt.toChecked hrest).toReorgEnd
      rw [← hKs] at hwf hstep htgt hcont
      have horcs' : Env.OuterRevealedCoveredAt D Δ (Γs.kill Alpha) s.hidden
          (Env.hctx (Γs.kill Alpha) s) s := by
        rw [hKs]
        exact horcs.congrX hh
      obtain ⟨Pd'', hc', hch⟩ := ih hpret hKt (fun a => (hhs a).trans (hh a)) hFt hCt hAt horct
        hpmbt
        (Env.PdStepM33 D Δ (Env.hctx (Γs.kill Alpha) s) s t Pd)
      refine ⟨Pd'', (Env.KillCarry.reorgEndStep hwf htgt hcont hstep (fun a ha => (hhs a).mp ha) rfl hgroup
        hFs (fun a ha => (hfl a ha).imp id fun h => (hh a).mpr h) hCs horcs' (hvf t hpret)
        (by rw [hKs]; exact hpmbt) hinv₀ hbatch hpreS hpostS hfin
        (by rw [hKs, heq₀]; exact hsri.anonDroppable) hFp hvarS hpostT hsri hsrcF Pd
        hanch).trans hc',
        fun k q hq => ?_⟩
      rcases hch k q hq with (h | h) | h
      · exact .inl h
      · rw [hKs] at h
        exact .inr ⟨s, t, .refl, hwfK, hstepK, hrestK, h⟩
      · obtain ⟨u, u', h₁, h₀, h₂, h₃, h₄⟩ := h
        exact .inr ⟨u, u', Relation.ReflTransGen.head ⟨hwfK, hstepK⟩ h₁, h₀, h₂, h₃, h₄⟩

/-- **The carry across the batch of hard shared borrows**: each step is
    ReorgEnd-SharedBorrow-Kill on a shared borrow of the source, whose current lifetime is below
    its initial one. -/
theorem Env.KillCarry.shrEnvEnd {D : BC.DeclCtx} {Δ : TyVarCtx} {L Φ : Nat → Finset Lifetime}
    {Ξ : BC.LftCtx} {Ω Ω' : Env}
    (hsteps : ShrEnvEnd (Env.hctx Ξ Ω) Ω Ω')
    (hsb : ∀ ρ ℓ α₀ τ₀ α τ, EnvRead Ω ρ (.shrBorrow ℓ α₀ τ₀ α τ) →
      BC.LftLe (Env.hctx Ξ Ω) α (some α₀)) (hvw : Env.VariantsWf D Δ Ω) :
    Env.KillCarry D Δ L Φ Ξ Ω Ξ Ω' ∧ ∀ a, a ∈ Ω'.hidden ↔ a ∈ Ω.hidden := by
  suffices h : Env.KillCarry D Δ L Φ Ξ Ω Ξ Ω' ∧ (∀ a, a ∈ Ω'.hidden ↔ a ∈ Ω.hidden) ∧
      Env.hctx Ξ Ω' = Env.hctx Ξ Ω from ⟨h.1, h.2.1⟩
  induction hsteps with
  | refl => exact ⟨Env.KillCarry.refl _ _, fun _ => Iff.rfl, rfl⟩
  | @tail b c hprefix hlast ih =>
      obtain ⟨hk, hh, hKb⟩ := ih
      cases hlast with
      | @kill π ℓ α₀ τ₀ α τ hr hd hw =>
          have hle := hsb _ _ _ _ _ _ (ShrEnvEnd.shrBorrow_read_back hprefix hr)
          have hdd := BC.LftDead.leDead hd hle
          rw [← hKb] at hdd
          have hWcb : Env.hctx Ξ c = Env.hctx Ξ b :=
            id (EnvWrite.hctx_eq hw hr (by simp only [Value.folds]))
          refine ⟨hk.trans (Env.KillCarry.ofOld ⟨Env.KillStepsCarry.of_write hr hw hWcb.symm
            (ShrEnvEnd.variantsWf hprefix hvw) fun _ _ _ _ hr' hw' hv' h =>
            Env.KillStepsOutside.shrBorrowKill h hv' hr' (Env.lftDead_run hdd) hw',
            Env.RevealCarry.of_writeV hr hw (by
                simp only [EnvWrite.hctx_eq hw hr (by simp only [Value.folds])]
                exact BC.Ctx.Le.refl _) (ShrEnvEnd.variantsWf hprefix hvw)
              fun _ _ _ _ _ _ hr' hw' hv' h => h.envWrite_leaf hv' hr' hw' (fun _ => by
                simp only [Value.toBC]
                exact .shrBorrow rfl rfl (.deadLe ((Env.hctx_le_thaw Ξ b).lftDead hdd))
                  (.reflOld rfl))
                (PathElem.forall_tu rfl rfl rfl rfl rfl (fun _ => rfl) rfl) (by simp [Value.IsContentContainer])
                (by simp [Value.hardInitLfts]), Env.FrzCarry.of_write hr hw (by simp [Value.initLfts]) (hw.anchors_sub hr (by simp [Value.anchorList, Value.folds])),
            .ofReal <| Env.KillStepsCarryV.write_noMB hr hw (fun _ => by
                simp only [Value.toBC]
                exact .shrBorrow rfl rfl (.deadLe ((Env.hctx_le_thaw Ξ b).lftDead hdd))
                  (.reflOld rfl)) hWcb.symm
              (Value.NoMutBorrow.of_childless (PathElem.forall_tu rfl rfl rfl rfl rfl (fun _ => rfl) rfl)
                (fun _ _ _ _ _ _ => nofun)) (.inl (ShrEnvEnd.variantsWf hprefix hvw)),
            Env.AnchCarryP_m155I.of_envWrite_m167B hr hw (fun _ _ _ _ hrd hwr =>
                Value.AnchRootStep_m167B.leaf hrd hwr
                  (fun e => by
                    cases e with | var | deref | loan | cycle | bot | field | ifThenElse => rfl)
                  (fun _ _ _ _ _ _ he => by cases he) (fun _ _ => trivial)
                  (by simp [Value.toBC, BC.Ty.lifetimes]) (by simp [Value.initLfts]))
              (hw.anchors_sub hr (by simp [Value.anchorList, Value.folds]))⟩
              (Env.OuterFormsCarry.touch_TODO
              (.shrBorrowKill hr hdd hw (ShrEnvEnd.variantsWf hprefix hvw)))),
            fun a => (hw.hidden_mem_iff_of_eq hr rfl a).trans (hh a), hWcb.trans hKb⟩

end BorrowCheck.LLBCA.Call

end
