module

public import BorrowCheck.LLBCA.Proofs.Sim.Reorg.EndLifetimes.Cleanup.WalkRCKind620

/-!
# The post-phase walk by RC-W (round m625A)

Proof-only (`reports/bc3-wA-m625.md`; design `reports/bc3-wI-m614.md`, staged by round m620A,
`reports/bc3-wA-m620.md`; ANCH-N of `reports/bc3-wC-m624.md`). The walk takes ONE kind of step,
RC-W (`Env.PostWalkStepRC_m620A`, the seventh disjunct of `Env.PostWalkStep`), at every state that
is not done:

* a state that is not done has a current-frame failing subject of the trigger cover — a walk
  trigger (`Env.walkTrig_iff_m140D`: an outer one is refuted, `outer_false_m358C`; its reduced
  subject fails (R), `curView_m386B`) or a failing ARB-direct subject (`M620A.arbView`,
  `M620A.arbPin`);
* the UNRESTRICTED trigger cover (`Env.TrigCovAll_m620A`, at the walk's start
  `ReorgEnd.walkStartTrigAll_m620A`, kept by RC-W `M620A.trigCovAll_rcw`) gives it a dead-good node
  at a visible prefix, where RC-W is a step lowering the number of failing subjects
  (`M620A.rcw_kind`, `M614I.B`) and keeping the rest of the End-exit kit;
* the walk is an induction on `M614I.B`.

It replaces the trigger-driven dispatch of `Cleanup/PostWalkKit.lean` and its open cases (the six
rows of the former `Env.ProgressOpen`, deleted with `Env.ProgressOpen.residue_TODO`).
-/

@[expose] public section

namespace BorrowCheck.LLBCA

variable {D : BC.DeclCtx}

/-- **A reached state of the post-phase walk that is not done makes an RC-W step** (round m625A):
    the step lowers the number of failing subjects of the trigger cover (`M614I.B`) and keeps the
    rest of the End-exit kit. -/
theorem Env.postWalk_progressRC_m625A {Δ : TyVarCtx} {Γ : BC.LftCtx} {Φ : Nat → Finset Lifetime}
    {Alpha : Finset Lifetime} {Ω₀ Ω : Env} {Γh : BC.LftCtx} {Ω₁ : Env}
    (hpp : Env.ProgressPremises D Δ Γ Φ Alpha Ω₀ Ω Γh Ω₁)
    (hmb : Env.OuterMbSyn_m353I (Γ.endLifetimes Alpha) Ω₁)
    (hsb : Env.OuterSlotSubjBuried_m355C Ω₀ Ω₁)
    (hlen : Ω₁.curFrame.bindings.length = Ω₀.curFrame.bindings.length)
    (hfks : Env.FrozenKillStepsPreWrap D Δ (Γ.endLifetimes Alpha) Ω₁)
    (htc : Env.TrigCovAll_m620A D Δ (Γ.endLifetimes Alpha) Ω₁)
    (hkr : Env.ExitKitRest D Δ (Γ.endLifetimes Alpha) Ω₁)
    (hnd : ¬ (Env.WrapDoneRW_m140D D Δ (Γ.endLifetimes Alpha) Ω₁ ∧
      Env.FksV2RArbCur_m323I D Δ (Γ.endLifetimes Alpha) Ω₁ ∧ ¬ Env.LandingTriggerI_m140D Ω₀ Ω₁)) :
    ∃ Ω₂, Env.PostWalkStepRC_m620A D Δ (Γ.endLifetimes Alpha) Ω₁ Ω₂ ∧
      M614I.B D Δ (Γ.endLifetimes Alpha) Ω₂ < M614I.B D Δ (Γ.endLifetimes Alpha) Ω₁ ∧
      Env.ExitKitRest D Δ (Γ.endLifetimes Alpha) Ω₂ := by
  have hcore : Env.SimInvariantCore D Δ (Γ.endLifetimes Alpha) Ω₁ :=
    hpp.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have hcons : ∀ b v, (b, v) ∈ Ω₁.bindings → v.ConsHidesNothing := by
    have hc : Env.consAnonList [] Ω₁ = Ω₁ := by simp [Env.consAnonList]
    exact (hc ▸ hcore.core.wellFormedAndLive).consHidesNothing
  /- at a covered failing subject, RC-W -/
  have key : ∀ (π : Path) (x : String) (root : Value) (ℓ : LoanId) (α₀ a : Lifetime)
      (τ_p_0 τ_p : BC.Ty) (w : Value),
      Env.TrigSubj_m466B (Γ.endLifetimes Alpha) Ω₁ π x root ℓ α₀ a τ_p_0 τ_p w →
      ¬ HasType D Δ (Env.hctx (Γ.endLifetimes Alpha) Ω₁) ∅ w τ_p →
      ∃ Ω₂, Env.PostWalkStepRC_m620A D Δ (Γ.endLifetimes Alpha) Ω₁ Ω₂ ∧
        M614I.B D Δ (Γ.endLifetimes Alpha) Ω₂ < M614I.B D Δ (Γ.endLifetimes Alpha) Ω₁ ∧
        Env.ExitKitRest D Δ (Γ.endLifetimes Alpha) Ω₂ := by
    intro π x root ℓ α₀ a τ_p_0 τ_p w hs hnt
    rcases htc π x root ℓ α₀ a τ_p_0 τ_p w hs with hR | ⟨⟨Q₀, R₀, n, hPQ, hvis, hrn, hdg⟩, -⟩
    · exact absurd hR hnt
    · exact M620A.rcw_kind hcore hfks hkr hs hnt hPQ hvis hrn hdg
  by_cases hold : Env.WrapDoneRW_m140D D Δ (Γ.endLifetimes Alpha) Ω₁ ∧
      ¬ Env.LandingTriggerI_m140D Ω₀ Ω₁
  · /- a failing ARB-direct subject (`Env.FksV2RArbCur_m323I` fails) -/
    have hna : ¬ Env.FksV2RArbCur_m323I D Δ (Γ.endLifetimes Alpha) Ω₁ :=
      fun ha => hnd ⟨hold.1, ha, hold.2⟩
    unfold Env.FksV2RArbCur_m323I at hna
    push Not at hna
    obtain ⟨⟨p, W⟩, ℓ, α₀, α, τ_p_0, τ_p, w, hr, hnv, hα, hch, hcur, harb, hnt⟩ := hna
    obtain ⟨a, rfl⟩ := M620A.arbView hfks hr hnv hα hch hnt
    obtain ⟨x, root, -, -, -, -, -, -, -, hb, -⟩ := id harb
    exact key _ x root ℓ α₀ a τ_p_0 τ_p w (M620A.arbPin hcons hb hcur hr hα hch harb) hnt
  · /- a walk trigger: in the current frame, its reduced subject failing (R) -/
    have hnd' : ¬ Env.WrapDoneRW_m140D D Δ (Γ.endLifetimes Alpha) Ω₁ ∨
        Env.LandingTriggerI_m140D Ω₀ Ω₁ := by
      by_cases h₁ : Env.WrapDoneRW_m140D D Δ (Γ.endLifetimes Alpha) Ω₁
      · by_cases h₃ : Env.LandingTriggerI_m140D Ω₀ Ω₁
        · exact .inr h₃
        · exact absurd ⟨h₁, h₃⟩ hold
      · exact .inl h₁
    obtain ⟨i, W, ht⟩ := Env.walkTrig_iff_m140D.mp hnd'
    obtain ⟨x, root, -, -, -, -, -, -, -, -, -, -, -, -, -, hb, -⟩ := ht.normal
    have hcur : i < Ω₁.curFrame.bindings.length :=
      Nat.lt_of_not_le fun hi => ht.outer_false_m358C hi hcore.hiddenWf hmb hsb
    obtain ⟨ℓ, α₀, a, τ_p_0, τ_p, w, hr, hα, hch, hin, -, hnt⟩ := ht.curView_m386B hcur hlen hfks
    exact key _ x root ℓ α₀ a τ_p_0 τ_p w
      (Env.trigSubj_of_trigger_m466B hcons hb hcur hr hα hch hin) hnt

/-- **The post-phase walk exists** (round m625A; replaces the trigger-driven `Env.postPhaseWalk_walk`
    of `Cleanup/PostWalkKit.lean` and its open cases `Env.ProgressOpen`): by induction on the number
    of failing subjects of the trigger cover (`M614I.B`), every state reached by RC-W steps that is
    not done makes an RC-W step (`Env.postWalk_progressRC_m625A`), keeping the unrestricted trigger
    cover (`M620A.trigCovAll_rcw`; at the walk's start, `htc₀`) and the rest of the End-exit kit (at
    the walk's start, `hkr₀`). At its end `Env.WrapDone` holds (assembled as before:
    `Env.WrapDone.of_RWA_m323I` from the walk's `Done`, the outer rest of (R)
    `Env.fksRRestOuter_of_mbSyn_m386B`, and (O) `Env.FksV2O_m140D.of_halves_m247A`) and no restricted
    landing trigger remains. -/
theorem Env.postPhaseWalk_walk_m625A {Δ : TyVarCtx} {Γ : BC.LftCtx} {Φ : Nat → Finset Lifetime}
    {Alpha : Finset Lifetime} {Ω₀ Ω_b Ω_f Ω : Env} {Ω'_r : BC.Env} {Γh : BC.LftCtx}
    (hinv : Env.SimInvariant D Δ Γ [] Ω₀)
    (hbatch : ShrEnvEnd (Env.hctx (Γ.kill Alpha) Ω₀) Ω₀ Ω_b)
    (hsteps : ReorgEnd.Checked D Δ (Env.hctx (Γ.kill Alpha) Ω₀) Ω_b Ω_f)
    (hinvf : Env.ReorgInvariant D Δ Γ Alpha Ω'_r Ω_f)
    (hend : Env.EndLifetimes D (Γ.kill Alpha) Ω_f Ω)
    (hw : Env.WellFormedAndLive D Δ (Γ.endLifetimes Alpha) Ω true)
    (hd : Env.AnonDroppable D Δ (Env.hctx (Γ.endLifetimes Alpha) Ω) Ω) (hc : Ω.ClosedCycles)
    (hacyc : Ω.BorrowDepAcyclic) (hhw : Env.HiddenWf (Γ.endLifetimes Alpha) Ω)
    (hf : Env.OuterFrozen (Γ.endLifetimes Alpha) Ω)
    (hp : Env.OuterPinned (Γ.endLifetimes Alpha) Ω)
    (hpl : Env.PinnedLinks D Δ (Γ.endLifetimes Alpha) Ω)
    (horc : Env.OuterRevealedCovered D Δ (Γ.endLifetimes Alpha) Ω.dropDeadHidden)
    (hac : Env.AnchorsContained (Γ.endLifetimes Alpha) Ω)
    (hvf : Env.VarPayloadsFrozen (Γ.endLifetimes Alpha) Ω)
    (hgroup : BC.NoOutliveFrozen Γ Alpha) (hll₀ : Env.LoansLandedOuter D Γ Ω₀)
    (hPin : ReorgEnd.PinIfHard_m447A D Δ Γ Alpha Ω₀)
    (hΓh : ∀ Ω₁, Relation.ReflTransGen (Env.PostWalkStep D Δ (Γ.endLifetimes Alpha)
        (fun k a => a ∈ Γ.frozen ∧ a ∉ Φ k)) Ω.dropDeadHidden Ω₁ →
      Γh = Env.hctx (Γ.endLifetimes Alpha) Ω₁)
    (hcoreW : ∀ Ω₁, Relation.ReflTransGen (Env.PostWalkStep D Δ (Γ.endLifetimes Alpha)
        (fun k a => a ∈ Γ.frozen ∧ a ∉ Φ k)) Ω.dropDeadHidden Ω₁ →
      Env.SimInvariantCore D Δ (Γ.endLifetimes Alpha) Ω₁)
    (hUW : ∀ Ω₁, Relation.ReflTransGen (Env.PostWalkStep D Δ (Γ.endLifetimes Alpha)
        (fun k a => a ∈ Γ.frozen ∧ a ∉ Φ k)) Ω.dropDeadHidden Ω₁ →
      Call.Env.OuterCurKillStepsU_m234I D Δ (Γ.endLifetimes Alpha) Ω₁)
    (hmbW : ∀ Ω₁, Relation.ReflTransGen (Env.PostWalkStep D Δ (Γ.endLifetimes Alpha)
        (fun k a => a ∈ Γ.frozen ∧ a ∉ Φ k)) Ω.dropDeadHidden Ω₁ →
      Env.OuterMbSyn_m353I (Γ.endLifetimes Alpha) Ω₁)
    (hsbW : ∀ Ω₁, Relation.ReflTransGen (Env.PostWalkStep D Δ (Γ.endLifetimes Alpha)
        (fun k a => a ∈ Γ.frozen ∧ a ∉ Φ k)) Ω.dropDeadHidden Ω₁ →
      Env.OuterSlotSubjBuried_m355C Ω₀ Ω₁)
    (hlenW : ∀ Ω₁, Relation.ReflTransGen (Env.PostWalkStep D Δ (Γ.endLifetimes Alpha)
        (fun k a => a ∈ Γ.frozen ∧ a ∉ Φ k)) Ω.dropDeadHidden Ω₁ →
      Ω₁.curFrame.bindings.length = Ω₀.curFrame.bindings.length)
    (hfksW : ∀ Ω₁, Relation.ReflTransGen (Env.PostWalkStep D Δ (Γ.endLifetimes Alpha)
        (fun k a => a ∈ Γ.frozen ∧ a ∉ Φ k)) Ω.dropDeadHidden Ω₁ →
      Env.FrozenKillStepsPreWrap D Δ (Γ.endLifetimes Alpha) Ω₁)
    (htc₀ : Env.TrigCovAll_m620A D Δ (Γ.endLifetimes Alpha) Ω.dropDeadHidden)
    (hkr₀ : Env.ExitKitRest D Δ (Γ.endLifetimes Alpha) Ω.dropDeadHidden) :
    ∃ Ω_w, Relation.ReflTransGen
        (Env.PostWalkStep D Δ (Γ.endLifetimes Alpha)
          (fun k a => a ∈ Γ.frozen ∧ a ∉ Φ k))
        Ω.dropDeadHidden Ω_w ∧
      Env.WrapDone D Δ (Γ.endLifetimes Alpha) Ω_w ∧ ¬ Env.LandingTriggerI_m140D Ω₀ Ω_w := by
  have hwalk : ∀ (k : Nat) (Ω₁ : Env), M614I.B D Δ (Γ.endLifetimes Alpha) Ω₁ = k →
      Relation.ReflTransGen (Env.PostWalkStep D Δ (Γ.endLifetimes Alpha)
        (fun k a => a ∈ Γ.frozen ∧ a ∉ Φ k)) Ω.dropDeadHidden Ω₁ →
      Env.TrigCovAll_m620A D Δ (Γ.endLifetimes Alpha) Ω₁ →
      Env.ExitKitRest D Δ (Γ.endLifetimes Alpha) Ω₁ →
      ∃ Ω_w, Relation.ReflTransGen (Env.PostWalkStep D Δ (Γ.endLifetimes Alpha)
          (fun k a => a ∈ Γ.frozen ∧ a ∉ Φ k)) Ω.dropDeadHidden Ω_w ∧
        Env.WrapDoneRW_m140D D Δ (Γ.endLifetimes Alpha) Ω_w ∧
        Env.FksV2RArbCur_m323I D Δ (Γ.endLifetimes Alpha) Ω_w ∧
        ¬ Env.LandingTriggerI_m140D Ω₀ Ω_w := by
    intro k
    induction k using Nat.strong_induction_on with
    | _ k ih =>
        intro Ω₁ hk hreach htc hkr
        by_cases hdone : Env.WrapDoneRW_m140D D Δ (Γ.endLifetimes Alpha) Ω₁ ∧
            Env.FksV2RArbCur_m323I D Δ (Γ.endLifetimes Alpha) Ω₁ ∧
            ¬ Env.LandingTriggerI_m140D Ω₀ Ω₁
        · exact ⟨Ω₁, hreach, hdone⟩
        · have hpp₁ : Env.ProgressPremises D Δ Γ Φ Alpha Ω₀ Ω Γh Ω₁ :=
            ⟨hinv, ⟨_, _, _, hbatch, hsteps, hinvf, hend⟩, hw, hd, hc, hacyc, hhw, hf, hp, hpl,
              horc, hac, hvf, hreach, hgroup, hll₀, hΓh Ω₁ hreach, hcoreW Ω₁ hreach, hPin⟩
          obtain ⟨Ω₂, hs, hlt, hkr₂⟩ := Env.postWalk_progressRC_m625A hpp₁ (hmbW Ω₁ hreach)
            (hsbW Ω₁ hreach) (hlenW Ω₁ hreach) (hfksW Ω₁ hreach) htc hkr hdone
          have hs' : Env.PostWalkStep D Δ (Γ.endLifetimes Alpha)
              (fun k a => a ∈ Γ.frozen ∧ a ∉ Φ k) Ω₁ Ω₂ :=
            .inr (.inr (.inr (.inr (.inr (.inr hs)))))
          exact ih _ (hk ▸ hlt) Ω₂ rfl (hreach.tail hs') (M620A.trigCovAll_rcw htc hs) hkr₂
  obtain ⟨Ω_w, hwk, hdL, hArb, hnl⟩ := hwalk _ Ω.dropDeadHidden rfl .refl htc₀ hkr₀
  have hppw : Env.ProgressPremises D Δ Γ Φ Alpha Ω₀ Ω Γh Ω_w :=
    ⟨hinv, ⟨_, _, _, hbatch, hsteps, hinvf, hend⟩, hw, hd, hc, hacyc, hhw, hf, hp, hpl, horc,
      hac, hvf, hwk, hgroup, hll₀, hΓh Ω_w hwk, hcoreW Ω_w hwk, hPin⟩
  exact ⟨Ω_w, hwk, Env.WrapDone.of_RWA_m323I hdL hArb
    (Env.fksRRestOuter_of_mbSyn_m386B (hmbW Ω_w hwk) (hcoreW Ω_w hwk).hiddenWf)
    (Env.FksV2O_m140D.of_halves_m247A (hUW Ω_w hwk)
      (Env.fksOuterView_of_premises_m317I hppw))
    (hcoreW Ω_w hwk).variantsGuarded_m637, hnl⟩

/-- **The post-phase walk** (round m625A: the former `Env.postPhaseWalk_kit` of
    `Cleanup/PostWalkKit.lean`, over the RC-W walk `Env.postPhaseWalk_walk_m625A`): after the closing
    End and the drop of the hidden shared loans at `∅`, the walk reaches a state of `sim_inv` up to
    policy P's pins, with the same BC image, the outer frames transported, the same hidden lifetimes
    and anchor pairs, the variable payloads and pin premises kept, no landing trigger left, and every
    property kept by the walk's steps at its gate carried. Its hypotheses are the former kit's, but
    for the walk's: the unrestricted trigger cover (`htc₀`) and the rest of the End-exit kit (`hkr₀`)
    at the walk's start (the former `hfvW`, `hdgW` and `htcW`, read only by the deleted dispatch, are
    dropped). -/
theorem Env.postPhaseWalk_kit_m625A {Δ : TyVarCtx} {Γ : BC.LftCtx} {Φ : Nat → Finset Lifetime}
    {Alpha : Finset Lifetime} {Ω₀ Ω_b Ω_f Ω : Env} {Ω'_r : BC.Env}
    (hinv : Env.SimInvariant D Δ Γ [] Ω₀)
    (hbatch : ShrEnvEnd (Env.hctx (Γ.kill Alpha) Ω₀) Ω₀ Ω_b)
    (hsteps : ReorgEnd.Checked D Δ (Env.hctx (Γ.kill Alpha) Ω₀) Ω_b Ω_f)
    (hinvf : Env.ReorgInvariant D Δ Γ Alpha Ω'_r Ω_f)
    (hG19 : ReorgEnd.G19RunIfHard_m384A D Δ Γ Alpha Ω₀)
    (hPin : ReorgEnd.PinIfHard_m447A D Δ Γ Alpha Ω₀)
    (hend : Env.EndLifetimes D (Γ.kill Alpha) Ω_f Ω)
    (hw : Env.WellFormedAndLive D Δ (Γ.endLifetimes Alpha) Ω true)
    (hd : Env.AnonDroppable D Δ (Env.hctx (Γ.endLifetimes Alpha) Ω) Ω) (hc : Ω.ClosedCycles)
    (hacyc : Ω.BorrowDepAcyclic) (hhw : Env.HiddenWf (Γ.endLifetimes Alpha) Ω)
    (hf : Env.OuterFrozen (Γ.endLifetimes Alpha) Ω)
    (hA : Env.OuterAnchStoredP_m155I (Γ.endLifetimes Alpha) Ω)
    (hp : Env.OuterPinned (Γ.endLifetimes Alpha) Ω)
    (hpl : Env.PinnedLinks D Δ (Γ.endLifetimes Alpha) Ω)
    (horc : Env.OuterRevealedCovered D Δ (Γ.endLifetimes Alpha) Ω.dropDeadHidden)
    (hac : Env.AnchorsContained (Γ.endLifetimes Alpha) Ω)
    (hvf : Env.VarPayloadsFrozen (Γ.endLifetimes Alpha) Ω)
    (hgroup : BC.NoOutliveFrozen Γ Alpha) (hll₀ : Env.LoansLandedOuter D Γ Ω₀)
    {Γh : BC.LftCtx}
    (hΓh : ∀ Ω₁, Relation.ReflTransGen (Env.PostWalkStep D Δ (Γ.endLifetimes Alpha)
        (fun k a => a ∈ Γ.frozen ∧ a ∉ Φ k)) Ω.dropDeadHidden Ω₁ →
      Γh = Env.hctx (Γ.endLifetimes Alpha) Ω₁)
    {S : Set Nat}
    (hsrc : Env.SourceAt D Δ (Env.hctx Γ Ω₀) (Env.hctx Γ Ω₀) (Alpha.filter (· ∉ Ω₀.hidden)) S
      Ω_b)
    (hS : ∀ {pos : Nat} {x : String} {v : Value}, Ω₀.curFrame.bindings[pos]? = some (.named x, v) →
      v.Endable D Δ (Env.hctx (Γ.kill Alpha) Ω₀) → pos ∈ S)
    (hSE : S ⊆ Env.endableRootPos D Δ (Env.hctx (Γ.kill Alpha) Ω₀) Ω₀)
    (hUW : ∀ Ω₁, Relation.ReflTransGen (Env.PostWalkStep D Δ (Γ.endLifetimes Alpha)
        (fun k a => a ∈ Γ.frozen ∧ a ∉ Φ k)) Ω.dropDeadHidden Ω₁ →
      Call.Env.OuterCurKillStepsU_m234I D Δ (Γ.endLifetimes Alpha) Ω₁)
    (hmbW : ∀ Ω₁, Relation.ReflTransGen (Env.PostWalkStep D Δ (Γ.endLifetimes Alpha)
        (fun k a => a ∈ Γ.frozen ∧ a ∉ Φ k)) Ω.dropDeadHidden Ω₁ →
      Env.OuterMbSyn_m353I (Γ.endLifetimes Alpha) Ω₁)
    (hsbW : ∀ Ω₁, Relation.ReflTransGen (Env.PostWalkStep D Δ (Γ.endLifetimes Alpha)
        (fun k a => a ∈ Γ.frozen ∧ a ∉ Φ k)) Ω.dropDeadHidden Ω₁ →
      Env.OuterSlotSubjBuried_m355C Ω₀ Ω₁)
    (hlenW : ∀ Ω₁, Relation.ReflTransGen (Env.PostWalkStep D Δ (Γ.endLifetimes Alpha)
        (fun k a => a ∈ Γ.frozen ∧ a ∉ Φ k)) Ω.dropDeadHidden Ω₁ →
      Ω₁.curFrame.bindings.length = Ω₀.curFrame.bindings.length)
    (htc₀ : Env.TrigCovAll_m620A D Δ (Γ.endLifetimes Alpha) Ω.dropDeadHidden)
    (hkr₀ : Env.ExitKitRest D Δ (Γ.endLifetimes Alpha) Ω.dropDeadHidden) :
    ∃ Ω_w, Reorg D Δ (Γ.endLifetimes Alpha) Ω (Γ.endLifetimes Alpha) Ω_w ∧
      Env.SimInvariantPending D Δ (Γ.endLifetimes Alpha) Ω_w ∧ Ω_w.toBC = Ω.toBC ∧
      (∀ Γ₀ : BC.LftCtx, (∀ b ∈ Ω.bindings, ∀ {P name w},
          Read b.2 P (.var name w) → w.Frozen Γ₀) →
        ∀ b ∈ Ω_w.bindings, ∀ {P name w}, Read b.2 P (.var name w) → w.Frozen Γ₀) ∧
      (Env.EndPinPremises D Δ (Γ.endLifetimes Alpha) Ω.dropDeadHidden →
        Env.EndPinPremises D Δ (Γ.endLifetimes Alpha) Ω_w) ∧
      Call.FrameTransport Ω.dropDeadHidden.outFrames Ω_w.outFrames ∧
      Ω_w.hidden = Ω.dropDeadHidden.hidden ∧
      Ω_w.anchors.Perm Ω.dropDeadHidden.anchors ∧
      ¬ Env.LandingTriggerI_m140D Ω₀ Ω_w ∧
      ∀ K : Env → Prop, Env.WalkStableAt D Δ (Γ.endLifetimes Alpha)
        (fun k a => a ∈ Γ.frozen ∧ a ∉ Φ k) K → K Ω.dropDeadHidden → K Ω_w := by
  have haa : Env.AnchorsAcyclic Ω :=
    (hinvf.anchorsAcyclic.mono fun _ hp => (hend.mem_anchors.mp hp).1).real
  have hfks : Env.FrozenKillStepsPreWrap D Δ (Γ.endLifetimes Alpha) Ω.dropDeadHidden :=
    Env.FrozenKillStepsPreWrap.reorgEnd_exit hinv hbatch hsteps hinvf Env.slotForms_m44 hG19 hend
      hsrc hS hSE
  obtain ⟨hdropStep, hstart, htoStart⟩ :=
    Env.dropDeadHidden_simPreWrap hw.declsWf hw hd hc hacyc hhw hf hA hp hpl hfks horc hac hvf haa
  have hcoreW : ∀ Ω₁, Relation.ReflTransGen (Env.PostWalkStep D Δ (Γ.endLifetimes Alpha)
      (fun k a => a ∈ Γ.frozen ∧ a ∉ Φ k)) Ω.dropDeadHidden Ω₁ →
      Env.SimInvariantCore D Δ (Γ.endLifetimes Alpha) Ω₁ := fun _ hr =>
    (Env.postWalk_carry hr hstart.toCore hstart.frozenKillStepsPre.preWrap).2.1
  have hfksW : ∀ Ω₁, Relation.ReflTransGen (Env.PostWalkStep D Δ (Γ.endLifetimes Alpha)
      (fun k a => a ∈ Γ.frozen ∧ a ∉ Φ k)) Ω.dropDeadHidden Ω₁ →
      Env.FrozenKillStepsPreWrap D Δ (Γ.endLifetimes Alpha) Ω₁ := fun _ hr =>
    (Env.postWalk_carry hr hstart.toCore hstart.frozenKillStepsPre.preWrap).2.2.1
  obtain ⟨Ω_w, hwalk, hdone, hnl⟩ := Env.postPhaseWalk_walk_m625A hinv hbatch hsteps hinvf
    hend hw hd hc hacyc hhw hf hp hpl horc hac hvf hgroup hll₀ hPin hΓh hcoreW hUW hmbW hsbW
    hlenW hfksW htc₀ hkr₀
  obtain ⟨hr, hcore, hfks', hto, hh, ha, hv, hpin, hF⟩ :=
    Env.postWalk_carry hwalk hstart.toCore hstart.frozenKillStepsPre.preWrap
  refine ⟨Ω_w, hdropStep.trans hr, hcore.toPending_wrapDone hfks' hdone, hto.trans htoStart,
    fun Γ₀ hv₀ => hv Γ₀ (Env.VarPayloadsFrozen.dropDeadHidden hv₀), hpin, hF,
    hh, ?_, hnl, fun K hKs hk => ?_⟩
  · rw [ha]
  · clear hr hcore hfks' hto hh ha hv hpin hF hdone hnl
    induction hwalk with
    | refl => exact hk
    | tail _ hlast ih => exact hKs _ _ hlast ih

end BorrowCheck.LLBCA

end
