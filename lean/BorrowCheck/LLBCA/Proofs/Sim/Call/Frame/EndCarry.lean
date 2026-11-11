module

public import BorrowCheck.LLBCA.Proofs.Sim.Call.Frame.GiveBackCarry
public import BorrowCheck.LLBCA.Proofs.Sim.Call.Frame.RevealEndOrc
public import BorrowCheck.LLBCA.Proofs.Sim.Call.Frame.ContainerCover
public import BorrowCheck.LLBCA.Proofs.Sim.Call.Frame.CyclicConvert
public import BorrowCheck.LLBCA.Proofs.Sim.Call.Frame.CallerKillStepsV
public import BorrowCheck.LLBCA.Proofs.Sim.Call.Framing.Reorganization.NamedCleanupFrame
public import BorrowCheck.LLBCA.Proofs.Sim.Reorg.EndLifetimes.Core.FksLower
public import BorrowCheck.LLBCA.Proofs.Sim.Reorg.EndLifetimes.Preservation.CheckedTrace
public import BorrowCheck.LLBCA.Proofs.Sim.Reorg.EndLifetimes.SharedBorrows.EndShrBorrowsReorg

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
  refine ⟨fun k F _ hk => ?_, fun k F _ hk => ?_, fun k F _ hk x v' hm => ?_,
    .ofReal fun k _ _ _ _ hk => ?_⟩
  · simp only [h.hctx Ξ.thaw]
    exact hk.of_cyclicSetsEq (Env.CyclicSetsEq.iterate_outFrames h k)
  · simp only [h.hctx Ξ.thaw]
    exact hk.of_cyclicSetsEq (Env.CyclicSetsEq.iterate_outFrames h k)
  rotate_left
  · simp only [h.hctx Ξ.thaw]
    exact hk.of_cyclicSetsEq (Env.CyclicSetsEq.iterate_outFrames h k)
  · have hk' := Env.CyclicSetsEq.iterate_outFrames h (k + 1)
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
    (hstep : ∀ (F : Finset Lifetime) (E E' : Env) (π' : Path),
      EnvRead E π' old → EnvWrite E π' new E' →
      Env.KillStepsOutside D Δ (Env.hctx Ξ Ω).thaw F Ω.hidden E →
      Env.KillStepsOutside D Δ (Env.hctx Ξ Ω).thaw F Ω.hidden E') :
    Env.KillStepsCarry D Δ L Φ Ξ Ω Ξ Ω' := by
  intro k F _ hk
  rcases EnvWrite.iterate_outFrames hr hw k with heq | ⟨π', hr', hw'⟩
  · rw [heq]
    exact Env.KillStepsOutside.ofRun hK hk.toRun
  · exact Env.KillStepsOutside.ofRun hK (hstep F _ _ π' hr' hw' hk.toRun)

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
    (hno : ∀ ℓ α₀ a τ_p_0 τ_p w, new ≠ .mutBorrow ℓ α₀ (some a) τ_p_0 τ_p w) :
    Env.KillStepsCarryV D Δ L Φ Ξ Ω Ξ Ω' := fun k _ _ _ _ hk => by
  have hk' := hk.mono (fun _ _ => id) (Env.hctx_thaw_le_run Ξ Ω)
  refine (Env.CallerKillStepsV.iterate_write k hr hw
    (fun Α => (hsub Α).mono (Env.hctx_thaw_le_run Ξ Ω)) (fun π' hp hq _ => ?_) hk').mono
    (fun _ _ => id) (Env.hctx_run_le_thaw hK)
  obtain ⟨hr', hw'⟩ := EnvWrite.iterate_outFrames_at hr hw k hp hq
  exact Env.CallerKillStepsVBelow.of_sameShape hk' hr' hw' hs hno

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
    (`Env.RevealPayload.cyclicConvert`). -/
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
    (hvf : Env.VarFrozenAt Φ Ω') :
    Env.KillCarry D Δ L Φ Ξ Ω Ξ Ω' := by
  have hD : D.WellFormed := hwf.declsWf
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
      EnvWrite Ω₁ π_w new Ω' →
      (∀ Α, BC.Subtype D Δ.toBC (Env.hctx Ξ.thaw Ω) Α new.toBC v_w.toBC) →
      (∀ k, Env.outOffset k Ω₁ = Env.outOffset k Ω) →
      Env.MovingWrite D Δ (Env.hctx Ξ Ω) Ω.hidden Ω₁ π_w v_w new →
      Env.KillCarryBelow D Δ L Φ Ξ Ω Ω' π_w := by
    intro π_w v_w Ω₁ new hr₁ hw hsub hoff hcase k F hF _ π' hp hq
    exact Env.CallerKillStepsBelow.of_facts k hD htgt' hhid
      (Env.CallerContainerBelow.of_write k hD htgt' hhid hr₁ hw
        (fun Α => by rw [hext]; exact (hsub Α).mono (Env.hctx_thaw_le Ξ Ω))
        (by rw [hoff]; exact hp) hq hvf (Finset.disjoint_of_subset_left hF Finset.sdiff_disjoint)
        hcase hA)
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
        Env.RevealPayload D Δ (Env.hctx Ξ.thaw Ω) F (Env.outFrames^[k] Ω₀) →
        Env.RevealPayload D Δ (Env.hctx Ξ.thaw Ω) F (Env.outFrames^[k] Ω₂) :=
    fun horc₀ hsub hn hob k F π' hq hr' hw' h => Env.RevealPayload.envWrite hr' hw'
      fun root _ hl hrd hwr => h.write_orc hl hrd hwr hsub
        (fun _ _ hm => Env.mem_outFrames_of_iterate k hm) horc₀ hth hn
        fun x hm => by rw [hq]; exact hob x root hm (by rw [← hq]; exact hrd)
  have leafR : ∀ {π : Path} {n nv : Value}, EnvRead Ω π n → EnvWrite Ω π nv Ω' →
      (∀ Α, BC.Subtype D Δ.toBC (Env.hctx Ξ Ω) Α nv.toBC n.toBC) →
      nv.HardIn n.hardInitLfts → (∀ ℓ α₀ α τ_p_0 τ_p w, n ≠ .mutBorrow ℓ α₀ α τ_p_0 τ_p w) →
      Env.RevealCarry D Δ L Ξ Ω Ξ Ω' :=
    fun hr hw hsub hin hmb => Env.RevealCarry.of_write hr hw hleW
      fun _ _ _ _ _ _ hr' hw' h => h.envWrite_hardIn hr' hw' (fun Α => (hsub Α).mono hth) hin hmb
  have swapR : ∀ {π : Path} {n nv : Value}, EnvRead Ω π n → EnvWrite Ω π nv Ω' →
      (∀ e, nv.childAt e = n.childAt e) →
      (∀ e c, nv.visibleChildAt e = some c → n.visibleChildAt e = some c) →
      (nv.IsContentContainer → n.IsContentContainer) →
      (∀ e, nv.forgetSourceAt e = none → n.forgetSourceAt e = none) →
      nv.hardInitLfts ⊆ n.hardInitLfts →
      ((∀ ℓ α₀ α τ_p_0 τ_p w, nv ≠ .mutBorrow ℓ α₀ α τ_p_0 τ_p w) →
        ∀ ℓ α₀ α τ_p_0 τ_p w, n ≠ .mutBorrow ℓ α₀ α τ_p_0 τ_p w) →
      (∀ Α, BC.Subtype D Δ.toBC (Env.hctx Ξ Ω) Α nv.toBC n.toBC) →
      Env.RevealCarry D Δ L Ξ Ω Ξ Ω' :=
    fun hr hw hc hv hct hfs hh hm hsub => Env.RevealCarry.of_write hr hw hleW
      fun _ _ _ _ _ _ hr' hw' h => Env.RevealPayload.envWrite hr' hw' fun _ _ hl hrd hwr =>
        Env.RevealPayload.swap h hl hrd hwr hc hv hct hfs
          (fun _ ha _ => hh ha) hm fun Α => (hsub Α).mono hth
  /- the outer-view clauses below the site of the last write of the step, in the state it reaches
     (`Env.KillCarryBelowV.of_write`) -/
  have hbelowV : ∀ (π_w : Path) (v_w : Value) (Ω₁ : Env) (new : Value), EnvRead Ω₁ π_w v_w →
      EnvWrite Ω₁ π_w new Ω' →
      (∀ Α, BC.Subtype D Δ.toBC (Env.hctx Ξ.thaw Ω) Α new.toBC v_w.toBC) →
      (∀ k, Env.outOffset k Ω₁ = Env.outOffset k Ω) →
      Env.MovingWrite D Δ (Env.hctx Ξ Ω) Ω.hidden Ω₁ π_w v_w new →
      Env.KillCarryBelowV D Δ Φ Ξ Ω Ω' π_w :=
    fun _ _ _ _ hr₁ hw hsub hoff hcase => Env.KillCarryBelowV.of_write hD htgt' hhid hr₁ hw
      (fun Α => by rw [hext]; exact (hsub Α).mono (Env.hctx_thaw_le Ξ Ω)) hoff hvf hcase hA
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
      (hbelowV _ _ _ _ hr hw (fun Α => (hsub Α).mono hth) (fun _ => rfl)
        (.inr (leafSrc hc hmb)))
  have swapV : ∀ {π : Path} {n nv : Value}, EnvRead Ω π n → EnvWrite Ω π nv Ω' →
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
      (fun Α => (hsub Α).mono hth) hK hs hno
  have hfrz : Env.FrzCarry L Ω Ω' := by
    refine Env.FrzCarry.of_frameTransport ?_ fun p hp =>
      ((DirectReorgEnd.hiddenEndStep (K := Env.hctx Ξ Ω) (fun _ => Iff.rfl) hstep).anchorsPerm.mem_iff).2 hp
    exact DirectReorgEnd.namedOuterFrame (Γ := Env.frozenCtx Γf.frozen) (Alpha := ∅)
      (Env.frozenCtx_noOutlive _) hwf hstep hF hC fun a ha =>
        (Env.hctx_live_mem_iff _ _ a).2 ((hfl a (Env.frozenCtx_killSet_live ha)).imp
          (fun h => by subst hΞ; exact hgroup a h) id)
  cases hstep with
  | deadMutBorrow hr hw =>
      rename_i α τ_p_0 τ_p τ_c_0 τ_c v?
      have hwr₀ := Env.wellFormed_read_at hwfb hr hwf.declsWf
      cases v? with
      | none =>
          have hd := hwr₀.2.1
          exact ⟨Env.KillStepsCarry.of_write hr hw hK fun _ _ _ _ hr' hw' h =>
            Env.KillStepsOutside.deadMutBorrow h hr' (Env.lftDead_run hd) hw',
            leafR hr hw (fun _ => by
              simp only [Value.toBC]
              exact .mutBorrow rfl rfl (.deadLe hd) (.reflOld rfl) (.reflOld rfl))
            (.of_leaf (by simp [Value.hardInitLfts]) (by simp [Value.IsContentContainer])
              (fun e => by cases e <;> rfl)) (fun _ _ _ _ _ _ h => by cases h), hfrz,
            leafV hr hw (fun _ => by
              simp only [Value.toBC]
              exact .mutBorrow rfl rfl (.deadLe hd) (.reflOld rfl) (.reflOld rfl))
            (.of_leaf (by simp [Value.hardInitLfts]) (by simp [Value.IsContentContainer])
              (fun e => by cases e <;> rfl)) (fun _ _ _ _ _ _ h => by cases h)
              (fun e => by cases e with | _ => rfl) (fun _ _ _ _ _ _ h => by cases h)⟩
      | some _ =>
          have hd := hwr₀.2.1
          exact ⟨Env.KillStepsCarry.of_write hr hw hK fun _ _ _ _ hr' hw' h =>
              Env.KillStepsOutside.deadMutBorrow h hr' (Env.lftDead_run hd) hw',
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
          exact ⟨Env.KillStepsCarry.of_write hr hw hK fun _ _ _ _ hr' hw' h =>
            Env.KillStepsOutside.deadShrBorrow h hr' (Env.lftDead_run hd) hw',
            leafR hr hw (fun _ => by
              simp only [Value.toBC]
              exact .shrBorrow rfl rfl (.deadLe hd) (.reflOld rfl))
            (.of_leaf (by simp [Value.hardInitLfts]) (by simp [Value.IsContentContainer])
              (fun e => by cases e <;> rfl)) (fun _ _ _ _ _ _ h => by cases h), hfrz,
            leafV hr hw (fun _ => by
              simp only [Value.toBC]
              exact .shrBorrow rfl rfl (.deadLe hd) (.reflOld rfl))
            (.of_leaf (by simp [Value.hardInitLfts]) (by simp [Value.IsContentContainer])
              (fun e => by cases e <;> rfl)) (fun _ _ _ _ _ _ h => by cases h)
              (fun e => by cases e with | _ => rfl) (fun _ _ _ _ _ _ h => by cases h)⟩
      | some _ =>
          have hd := hwr₀.1
          exact ⟨Env.KillStepsCarry.of_write hr hw hK fun _ _ _ _ hr' hw' h =>
              Env.KillStepsOutside.deadShrBorrow h hr' (Env.lftDead_run hd) hw',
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
      exact ⟨Env.KillStepsCarry.of_write hr hw hK fun _ _ _ _ hr' hw' h =>
        Env.KillStepsOutside.shrBorrowKeep h hr' (Env.lftDead_run hd) hw',
        leafR hr hw (fun _ => by
          simp only [Value.toBC]
          exact .shrBorrow rfl rfl (.deadLe hd) (.reflOld rfl))
        (.of_leaf (by simp [Value.hardInitLfts]) (by simp [Value.IsContentContainer])
          (fun e => by cases e <;> rfl)) (fun _ _ _ _ _ _ h => by cases h), hfrz,
        leafV hr hw (fun _ => by
          simp only [Value.toBC]
          exact .shrBorrow rfl rfl (.deadLe hd) (.reflOld rfl))
        (.of_leaf (by simp [Value.hardInitLfts]) (by simp [Value.IsContentContainer])
          (fun e => by cases e <;> rfl)) (fun _ _ _ _ _ _ h => by cases h)
          (fun e => by cases e with | _ => rfl) (fun _ _ _ _ _ _ h => by cases h)⟩
  | shrBorrowKill hr hd hw =>
      have hle := (Env.wellFormed_read_at hwfb hr hwf.declsWf).1
      exact ⟨Env.KillStepsCarry.of_write hr hw hK fun _ _ _ _ hr' hw' h =>
        Env.KillStepsOutside.shrBorrowKill h hr' (Env.lftDead_run (BC.LftDead.leDead hd hle)) hw',
        leafR hr hw (fun _ => by
          simp only [Value.toBC]
          exact .shrBorrow rfl rfl (.deadLe (BC.LftDead.leDead hd hle)) (.reflOld rfl))
        (.of_leaf (by simp [Value.hardInitLfts]) (by simp [Value.IsContentContainer])
          (fun e => by cases e <;> rfl)) (fun _ _ _ _ _ _ h => by cases h), hfrz,
        leafV hr hw (fun _ => by
          simp only [Value.toBC]
          exact .shrBorrow rfl rfl (.deadLe (BC.LftDead.leDead hd hle)) (.reflOld rfl))
        (.of_leaf (by simp [Value.hardInitLfts]) (by simp [Value.IsContentContainer])
          (fun e => by cases e <;> rfl)) (fun _ _ _ _ _ _ h => by cases h)
          (fun e => by cases e with | _ => rfl) (fun _ _ _ _ _ _ h => by cases h)⟩
  | @shrLoan π vis ℓ α v hr _ hw =>
      exact ⟨Env.KillStepsCarry.of_write hr hw hK fun _ _ _ _ hr' hw' h =>
        Env.KillStepsOutside.shrLoan h hr' hw',
        swapR hr hw (fun e => by cases e <;> rfl)
            (fun e c => by cases e <;> simp [Value.visibleChildAt])
          (by simp [Value.IsContentContainer])
          (fun e => by cases e <;> simp [Value.forgetSourceAt])
          (by simp [Value.hardInitLfts]) (fun _ _ _ _ _ _ _ h => by cases h) fun _ => by
          cases vis with
          | true =>
              simp only [Value.toBC]
              exact .shrLoanOld rfl rfl (.deadLe (.emptyDead rfl)) (.reflOld rfl)
          | false => simp only [Value.toBC]; exact .reflOld rfl, hfrz,
        swapV hr hw (⟨(fun e => by cases e with | _ => rfl),
          (fun e => by cases e with | _ => rfl),
          (fun e => by cases e with | _ => rfl),
          (fun _ _ _ _ _ _ _ _ => ⟨(fun h => by cases h), (fun h => by cases h)⟩)⟩)
          (fun _ _ _ _ _ _ h => by cases h) (fun e => by cases e <;> rfl)
            (fun e c => by cases e <;> simp [Value.visibleChildAt])
          (by simp [Value.IsContentContainer])
          (fun e => by cases e <;> simp [Value.forgetSourceAt])
          (by simp [Value.hardInitLfts]) (fun _ _ _ _ _ _ _ h => by cases h) fun _ => by
          cases vis with
          | true =>
              simp only [Value.toBC]
              exact .shrLoanOld rfl rfl (.deadLe (.emptyDead rfl)) (.reflOld rfl)
          | false => simp only [Value.toBC]; exact .reflOld rfl⟩
  | mutBorrowKeep hr hd _ hw =>
      refine ⟨fun k F hFΦ hk => ?_, swapR hr hw (fun e => by cases e <;> rfl)
          (fun e c => by cases e <;> simp [Value.visibleChildAt])
        (by simp [Value.IsContentContainer])
          (fun e => by cases e <;> simp [Value.forgetSourceAt])
        (by simp [Value.hardInitLfts]) (fun h => absurd rfl (h _ _ _ _ _ _)) fun _ => by
        simp only [Value.toBC]
        exact .mutBorrow rfl rfl (.deadLe hd) (.reflOld rfl) (.reflOld rfl), hfrz, swapV hr hw (⟨(fun e => by cases e with | _ => rfl),
          (fun e => by cases e with | _ => rfl),
          (fun e => by cases e with | _ => rfl),
          (fun _ _ _ _ _ _ _ _ => ⟨(fun h => by cases h), (fun h => by cases h)⟩)⟩)
          (fun _ _ _ _ _ _ h => by cases h) (fun e => by cases e <;> rfl)
          (fun e c => by cases e <;> simp [Value.visibleChildAt])
        (by simp [Value.IsContentContainer])
          (fun e => by cases e <;> simp [Value.forgetSourceAt])
        (by simp [Value.hardInitLfts]) (fun h => absurd rfl (h _ _ _ _ _ _)) fun _ => by
        simp only [Value.toBC]
        exact .mutBorrow rfl rfl (.deadLe hd) (.reflOld rfl) (.reflOld rfl)⟩
      rcases EnvWrite.iterate_outFrames_offset hr hw k with heq | ⟨π', hp', hq', hr', hw'⟩
      · rw [heq]
        exact Env.KillStepsOutside.ofRun hK hk.toRun
      refine Env.KillStepsOutside.ofRun hK (Env.KillStepsOutside.mutBorrowKeep hk.toRun hr'
        (Env.lftDead_run hd) (fun hnv hout hF hfr => ?_) hw')
      /- the live form of the kept borrow: its clause in the state the step reaches, where its
         current lifetime is `∅` (`Env.CallerContainerBelow.residual_open`) -/
      have hρ : ∀ (e : PathElem) (S : PathElems), π' ≠ π' ++ (e :: S) := fun e S h => by
        have h' : π'.projs.length = (π'.projs ++ e :: S).length :=
          congrArg (fun p : Path => p.projs.length) h
        simp at h'
      have hcb := (Env.CallerContainerBelow.residual_open (F := F) k hD htgt' hA hhid hr hw (fun _ => by
          rw [hext]
          simp only [Value.toBC]
          exact .mutBorrow rfl rfl (.deadLe hd) (.reflOld rfl) (.reflOld rfl)) hp' hq'
          (Finset.disjoint_of_subset_left hFΦ Finset.sdiff_disjoint)).2
      have hout' : (Env.outFrames^[k] Ω').OutsideCurFrame (π' ++ ([] : PathElems)) := by
        rw [Path.append_empty]
        cases hw' with
        | base _ _ hΩ =>
            unfold Env.OutsideCurFrame at hout ⊢
            rw [hΩ, Env.curFrame_bindings_length_update]
            exact hout
      exact (hcb [] _ _ _ _ _ _ (by rw [Path.append_empty]; exact hw'.read_written)
        (by rw [Path.append_empty]; exact fun hv => hnv ((hw'.visiblePath_iff π' hρ).mp hv))
        hout' hF hfr (.inl rfl) (.inl rfl)).resolve_right id
  | @mutBorrowKill π_b π_l π_src vis_l ℓ α₀ α_l α α'_l τ_p_0 τ_p τ_f τs v_c v_f v_src Ω₁ Α_l
      P_src hb hl hdisj hα₀ hsplit hw₀ _ _ hseq hw₁ =>
      obtain ⟨Α, hv⟩ := readV hb
      have h₁ := horc.envWrite hF hC hb hw₀ fun root root' hlk hrd hwr _ hvisF =>
        horc.write_cover hlk hrd hwr
          (fun hvis => hfnd ((hvisF hvis).1 (Finset.mem_union_right _ (by simp [Value.initLfts])))
            hα₀)
          (fun Α => by
            simp only [Value.toBC]
            exact .mutBorrow rfl rfl (.deadLe (hα₀.leDead hv.1)) (.reflOld rfl) (.reflOld rfl))
          (hnew_of_empty (.of_leaf (by simp [Value.hardInitLfts]) rfl
            (fun e => by cases e <;> rfl)))
      obtain ⟨hF₁, hC₁⟩ := hF.envWrite_cycleFree hC hb hw₀ fun _ _ hold _ =>
        (hfnd (hold (by simp [Value.initLfts])) hα₀).elim
      have hs₀ := EnvWrite.subtype_at (D := D) (Δ := Δ.toBC) (G := Env.hctx Ξ.thaw Ω)
          hb hw₀ fun _ _ _ => by
        simp only [Value.toBC]
        exact .mutBorrow rfl rfl (.deadLe (hdead (hα₀.leDead hv.1))) (.reflOld rfl) (.reflOld rfl)
      have hs₁ := EnvWrite.subtype_at (D := D) (Δ := Δ.toBC) (G := Env.hctx Ξ.thaw Ω)
        ((hw₀.read_disjoint hdisj).mpr hl) hw₁ fun _ _ =>
          Value.giveBack_mutLoan_le hseq.toBC_latest (hsplit.imp (·.2) (·.2))
      exact ⟨Env.KillStepsCarry.two_writes hb hw₀ hs₀
        (Value.NoMutBorrow.of_childless (fun e => by cases e <;> rfl) (fun _ _ _ _ _ _ => nofun))
        ((hw₀.read_disjoint hdisj).mpr hl) hw₁ hs₁ hK
        (hbelow _ _ _ _ ((hw₀.read_disjoint hdisj).mpr hl) hw₁ hs₁ (EnvWrite.outOffset_eq hw₀) 
          (coverOf h₁ (fun _ _ _ _ _ _ h => by cases h)
          (dyingOb hF₁ (by simp [Value.initLfts]) (by simp [Value.hardInitLfts]) hα₀) _)),
        Env.RevealCarry.two_writes_step hb hw₀ (fun _ _ _ _ hr' hw' h => h.envWrite_leaf hr' hw' hs₀
          (fun e => by cases e <;> rfl) (by simp [Value.IsContentContainer])
          (by simp [Value.hardInitLfts])) ((hw₀.read_disjoint hdisj).mpr hl) hw₁
          (giveR h₁ hs₁ (fun _ _ _ _ _ _ h => by cases h)
            (dyingOb hF₁ (by simp [Value.initLfts]) (by simp [Value.hardInitLfts]) hα₀))
          hleW, hfrz,
        .ofReal <| Env.KillStepsCarryV.two_writes hb hw₀ hs₀
        (Value.NoMutBorrow.of_childless (fun e => by cases e <;> rfl) (fun _ _ _ _ _ _ => nofun))
        ((hw₀.read_disjoint hdisj).mpr hl) hw₁ hs₁ hK
        (hbelowV _ _ _ _ ((hw₀.read_disjoint hdisj).mpr hl) hw₁ hs₁ (EnvWrite.outOffset_eq hw₀) 
          (coverOf h₁ (fun _ _ _ _ _ _ h => by cases h)
          (dyingOb hF₁ (by simp [Value.initLfts]) (by simp [Value.hardInitLfts]) hα₀) _))⟩
  | @pinnedMutBorrowKill π_b π_l π_src vis_l ℓ α₀ α_l β α'_l τ_p_0 τ_p τ_c τ_f τs v_c v_f v_src
      Ω₁ Α_l P_src hb hl hdisj hd hsplit hw₀ _ _ hseq hw₁ =>
      obtain ⟨Α, hv⟩ := readV hb
      have h₁ := horc.envWrite hF hC hb hw₀ fun root root' hlk hrd hwr _ _ => by
        by_cases hvis : root.VisibleAlong π_b.projs
        · exact horc.write_visibleLeaf hlk hrd hwr hvis
            ⟨by simp [Value.IsContentContainer], fun e => by cases e <;> rfl⟩
        · exact horc.write_cover hlk hrd hwr hvis (fun Α => by
              simp only [Value.toBC]
              exact .mutBorrow rfl rfl (.deadLe hv.2.2.2.2.2.2) (.reflOld rfl) (.reflOld rfl))
            (hnew_of_empty (.of_leaf (by simp [Value.hardInitLfts]) rfl
              (fun e => by cases e <;> rfl)))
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
      exact ⟨Env.KillStepsCarry.two_writes hb hw₀ hs₀
        (Value.NoMutBorrow.of_childless (fun e => by cases e <;> rfl) (fun _ _ _ _ _ _ => nofun))
        ((hw₀.read_disjoint hdisj).mpr hl) hw₁ hs₁ hK
        (hbelow _ _ _ _ ((hw₀.read_disjoint hdisj).mpr hl) hw₁ hs₁ (EnvWrite.outOffset_eq hw₀) 
          (coverOf h₁ (fun _ _ _ _ _ _ h => by cases h)
          (dyingOb hF₁ (by simp [Value.initLfts]) (by simp [Value.hardInitLfts]) hd) _)),
        Env.RevealCarry.two_writes_step hb hw₀ (fun _ _ _ _ hr' hw' h => h.envWrite_leaf hr' hw' hs₀
          (fun e => by cases e <;> rfl) (by simp [Value.IsContentContainer])
          (by simp [Value.hardInitLfts])) ((hw₀.read_disjoint hdisj).mpr hl) hw₁
          (giveR h₁ hs₁ (fun _ _ _ _ _ _ h => by cases h)
            (dyingOb hF₁ (by simp [Value.initLfts]) (by simp [Value.hardInitLfts]) hd))
          hleW, hfrz,
        .ofReal <| Env.KillStepsCarryV.two_writes hb hw₀ hs₀
        (Value.NoMutBorrow.of_childless (fun e => by cases e <;> rfl) (fun _ _ _ _ _ _ => nofun))
        ((hw₀.read_disjoint hdisj).mpr hl) hw₁ hs₁ hK
        (hbelowV _ _ _ _ ((hw₀.read_disjoint hdisj).mpr hl) hw₁ hs₁ (EnvWrite.outOffset_eq hw₀) 
          (coverOf h₁ (fun _ _ _ _ _ _ h => by cases h)
          (dyingOb hF₁ (by simp [Value.initLfts]) (by simp [Value.hardInitLfts]) hd) _))⟩
  | @cyclicMutBorrow π_b π_l π_src vis_l ℓ Α_c α_l β τ_p_0 τ_p τ_c_0 τ_c τ_f τs v_c v_f v_src Ω₁
      Α_l P_src hb hl hdisj hw₀ _ _ hseq hw₁ =>
      obtain ⟨Α, hv⟩ := readV hb
      have h₁ := horc.envWrite hF hC hb hw₀ fun root root' hlk hrd hwr _ _ => by
        by_cases hvis : root.VisibleAlong π_b.projs
        · exact horc.write_visibleLeaf hlk hrd hwr hvis
            ⟨by simp [Value.IsContentContainer], fun e => by cases e <;> rfl⟩
        · exact horc.write_cover hlk hrd hwr hvis (fun Α => by
            simp only [Value.toBC]
            exact .mutBorrow rfl rfl (.deadLe hv.2.1) (.reflOld rfl) (.reflOld rfl))
            (hnew_of_empty (.of_leaf (by simp [Value.hardInitLfts]) rfl
              (fun e => by cases e <;> rfl)))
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
                cases e <;> simp [Value.childAt] at hd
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
      exact ⟨Env.KillStepsCarry.two_writes hb hw₀ hs₀
        (Value.NoMutBorrow.of_childless (fun e => by cases e <;> rfl) (fun _ _ _ _ _ _ => nofun))
        ((hw₀.read_disjoint hdisj).mpr hl) hw₁ hs₁ hK
        (hbelow _ _ _ _ ((hw₀.read_disjoint hdisj).mpr hl) hw₁ hs₁ (EnvWrite.outOffset_eq hw₀) 
          (coverOf h₁ (fun _ _ _ _ _ _ h => by cases h) hobC _)),
        Env.RevealCarry.two_writes_step hb hw₀ (fun _ _ _ _ hr' hw' h => h.envWrite_leaf hr' hw' hs₀
          (fun e => by cases e <;> rfl) (by simp [Value.IsContentContainer])
          (by simp [Value.hardInitLfts])) ((hw₀.read_disjoint hdisj).mpr hl) hw₁
          (giveR h₁ hs₁ (fun _ _ _ _ _ _ h => by cases h) hobC) hleW, hfrz,
        .ofReal <| Env.KillStepsCarryV.two_writes hb hw₀ hs₀
        (Value.NoMutBorrow.of_childless (fun e => by cases e <;> rfl) (fun _ _ _ _ _ _ => nofun))
        ((hw₀.read_disjoint hdisj).mpr hl) hw₁ hs₁ hK
        (hbelowV _ _ _ _ ((hw₀.read_disjoint hdisj).mpr hl) hw₁ hs₁ (EnvWrite.outOffset_eq hw₀) 
          (coverOf h₁ (fun _ _ _ _ _ _ h => by cases h) hobC _))⟩
  | virtualMutLoan hl hd hsplit _ _ hseq hw =>
      have hs := EnvWrite.subtype_at (D := D) (Δ := Δ.toBC) (G := Env.hctx Ξ.thaw Ω)
          hl hw fun _ _ =>
        Value.giveBack_virtualMutLoan_le hseq.toBC_latest (hsplit.imp (·.2) (·.2))
      exact ⟨Env.KillStepsCarry.one_write hl hw hs hK (hbelow _ _ _ _ hl hw hs (fun _ => rfl) 
          (coverOf horc (fun _ _ _ _ _ _ h => by cases h)
          (dyingOb hF (by simp [Value.initLfts]) (by simp [Value.hardInitLfts]) hd) _)),
        Env.RevealCarry.of_write hl hw hleW fun k F π' _ _ hq hr' hw' h =>
          giveR horc hs (fun _ _ _ _ _ _ h => by cases h)
            (dyingOb hF (by simp [Value.initLfts]) (by simp [Value.hardInitLfts]) hd) k F π' hq hr'
            hw' h, hfrz,
        .ofReal <| Env.KillStepsCarryV.one_write hl hw hs hK (hbelowV _ _ _ _ hl hw hs (fun _ => rfl) 
          (coverOf horc (fun _ _ _ _ _ _ h => by cases h)
          (dyingOb hF (by simp [Value.initLfts]) (by simp [Value.hardInitLfts]) hd) _))⟩
  | @mutBorrowCyclic π_b π_l vis_l ℓ Α_c α₀ α_l α α'_l τ_p_0 τ_p τ_f τs v_c v'_c hb hl hα₀ hsplit
      hwi hw =>
      obtain ⟨Α, hv⟩ := readV hb
      have hle := hwi.subtype_back_le (D := D) (Δ := Δ) (Γ := Env.hctx Ξ.thaw Ω)
        (hb.child_read rfl hl) (Value.cyclicMutLoan_le_mutLoan (hsplit.imp (·.2) (·.2)))
      have hs := EnvWrite.subtype_at (D := D) (Δ := Δ.toBC) (G := Env.hctx Ξ.thaw Ω)
          hb hw fun _ _ _ => by
        simp only [Value.toBC]
        exact .mutBorrow rfl rfl (.deadLe (hdead (hα₀.leDead hv.1))) (.reflOld rfl) (hle _)
      have hcv := hb.child_read rfl hl
      have hlo : ∀ e, (Value.mutLoan vis_l ℓ α₀ α_l τ_f τs).childAt e = none :=
        fun e => by cases e with | _ => rfl
      have hln : ∀ e, (Value.cyclicMutLoan vis_l ℓ Α_c α'_l τ_f τs).childAt e = none :=
        fun e => by cases e with | _ => rfl
      have hlow := Value.cyclicMutLoan_le_mutLoan (D := D) (Δ := Δ)
        (K := Env.hctx Ξ.thaw Ω) (vis_l := vis_l) (ℓ := ℓ) (Α_c := Α_c) (α₀ := α₀) (τ_f := τ_f)
        (τs := τs) (hsplit.imp (·.2) (·.2))
      have hnv : ∀ k (π' : Path), π'.pos + Env.outOffset k Ω = π_b.pos → π'.projs = π_b.projs →
          (Env.outFrames^[k] Ω).OutsideCurFrame π' →
          ∀ S, ¬ (Env.outFrames^[k] Ω).VisiblePath (π' ++ (PathElem.deref :: S)) :=
        fun k π' hp hq hout S => Env.not_visiblePath_append
          (invisAt (by simp [Value.initLfts]) hα₀ hb hw k π' hp hq hout) (PathElem.deref :: S)
      refine ⟨Env.KillStepsCarry.cyclicConvert hb hw hs hK hnv rfl
          (fun _ _ _ _ _ _ _ _ _ h => by cases h) hcv hwi hlo hln
          (fun _ _ _ _ _ _ _ _ _ h => by cases h) hlow,
        Env.RevealCarry.of_write hb hw hleW fun k F π' _ _ hq hr' hw' h =>
          Env.RevealPayload.envWrite hr' hw' fun root root' hlk hrd hwr => ?_, hfrz,
        .ofReal <| Env.KillStepsCarryV.cyclicConvert hb hw hs hK hnv rfl
          (fun _ _ _ _ _ _ _ _ _ h => by cases h) hcv hwi hlo hln
          (fun _ _ _ _ _ _ _ _ _ h => by cases h) hlow⟩
      rw [hq] at hrd hwr
      refine h.cyclicConvert hlk hrd hwr (.inl fun x r hm hr'' hvis => ?_)
        (hrd.append (Read.cons_iff.mpr ⟨v_c, rfl, hcv⟩)) hwi
        (hth.lftLe (lftLe_of_live_or_dead hsplit)) (.derefMutBorrow rfl rfl rfl (.base rfl rfl))
        rfl rfl (fun e d hd' => by cases e <;> simp [Value.childAt] at hd' ⊢; exact hd'.symm) rfl
        (by simp [Value.hardInitLfts]) (fun Α => by
          simp only [Value.toBC]
          exact .mutBorrow rfl rfl (.deadLe (hdead (hα₀.leDead hv.1))) (.reflOld rfl) (.reflOld rfl))
      have hm₀ := Env.mem_outFrames_of_iterate k hm
      rcases hr'' with hr'' | hr'' <;>
        exact hfnd ((Finset.union_subset_union (hr''.toBC_lifetimes_subset hvis)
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
        fun e => by cases e with | _ => rfl
      have hln : ∀ e, (Value.cyclicMutLoan vis_l ℓ Α_c α'_l τ_f τs).childAt e = none :=
        fun e => by cases e with | _ => rfl
      have hlow := Value.cyclicMutLoan_le_mutLoan (D := D) (Δ := Δ)
        (K := Env.hctx Ξ.thaw Ω) (vis_l := vis_l) (ℓ := ℓ) (Α_c := Α_c) (α₀ := α₀) (τ_f := τ_f)
        (τs := τs) (hsplit.imp (·.2) (·.2))
      have hnv : ∀ k (π' : Path), π'.pos + Env.outOffset k Ω = π_b.pos → π'.projs = π_b.projs →
          (Env.outFrames^[k] Ω).OutsideCurFrame π' →
          ∀ S, ¬ (Env.outFrames^[k] Ω).VisiblePath (π' ++ (PathElem.deref :: S)) :=
        fun k π' hp hq _ => Env.not_visiblePath_deref (EnvWrite.iterate_outFrames_at hb hw k hp hq).1
          rfl
      refine ⟨Env.KillStepsCarry.cyclicConvert hb hw hs hK hnv rfl
          (fun _ _ _ _ _ _ _ _ _ h => by cases h) hcv hwi hlo hln
          (fun _ _ _ _ _ _ _ _ _ h => by cases h) hlow,
        Env.RevealCarry.of_write hb hw hleW fun k F π' _ _ hq hr' hw' h =>
          Env.RevealPayload.envWrite hr' hw' fun root root' hlk hrd hwr => ?_, hfrz,
        .ofReal <| Env.KillStepsCarryV.cyclicConvert hb hw hs hK hnv rfl
          (fun _ _ _ _ _ _ _ _ _ h => by cases h) hcv hwi hlo hln
          (fun _ _ _ _ _ _ _ _ _ h => by cases h) hlow⟩
      rw [hq] at hrd hwr
      exact h.cyclicConvert hlk hrd hwr
        (.inr ⟨by simp [Value.IsContentContainer], by simp [Value.IsContentContainer]⟩)
        (hrd.append (Read.cons_iff.mpr ⟨v_c, rfl, hcv⟩)) hwi
        (hth.lftLe (lftLe_of_live_or_dead hsplit)) (.pinnedMutBorrow rfl rfl rfl (.base rfl rfl))
        rfl rfl (fun e d hd' => by cases e <;> simp [Value.childAt] at hd' ⊢; exact hd'.symm) rfl
        (by simp [Value.hardInitLfts]) (fun Α => by
          simp only [Value.toBC]
          exact .mutBorrow rfl rfl (.deadLe (hdead hv.2.2.2.2.2.2)) (.reflOld rfl) (.reflOld rfl))
  | fakeMutLoan hr _ hw =>
      exact ⟨Env.KillStepsCarry.of_write hr hw hK fun _ _ _ _ hr' hw' h =>
        Env.KillStepsOutside.fakeMutLoan h hr' hw',
        swapR hr hw (fun e => by cases e <;> rfl)
            (fun e c => by cases e <;> simp [Value.visibleChildAt])
          (by simp [Value.IsContentContainer])
          (fun e => by cases e <;> simp [Value.forgetSourceAt])
          (by simp [Value.hardInitLfts]) (fun _ _ _ _ _ _ _ h => by cases h) fun _ => by
          simp only [Value.toBC]
          exact .mutLoan rfl rfl (.deadLe (.emptyDead rfl)) (.reflOld rfl), hfrz,
        swapV hr hw (⟨(fun e => by cases e with | _ => rfl),
          (fun e => by cases e with | _ => rfl),
          (fun e => by cases e with | _ => rfl),
          (fun _ _ _ _ _ _ _ _ => ⟨(fun h => by cases h), (fun h => by cases h)⟩)⟩)
          (fun _ _ _ _ _ _ h => by cases h) (fun e => by cases e <;> rfl)
            (fun e c => by cases e <;> simp [Value.visibleChildAt])
          (by simp [Value.IsContentContainer])
          (fun e => by cases e <;> simp [Value.forgetSourceAt])
          (by simp [Value.hardInitLfts]) (fun _ _ _ _ _ _ _ h => by cases h) fun _ => by
          simp only [Value.toBC]
          exact .mutLoan rfl rfl (.deadLe (.emptyDead rfl)) (.reflOld rfl)⟩
  | cyclicMutBorrowKeep hr hw =>
      have hd := (Env.wellFormed_read_at hwfb hr hwf.declsWf).2.1
      exact ⟨Env.KillStepsCarry.of_write hr hw hK fun _ _ _ _ hr' hw' h =>
        Env.KillStepsOutside.cyclicMutBorrowKeep h hr' (Env.lftDead_run hd) hw',
        swapR hr hw (fun e => by cases e <;> rfl)
            (fun e c => by cases e <;> simp [Value.visibleChildAt])
          (by simp [Value.IsContentContainer])
          (fun e => by cases e <;> simp [Value.forgetSourceAt])
          (by simp [Value.hardInitLfts]) (fun _ _ _ _ _ _ _ h => by cases h) fun _ => by
          simp only [Value.toBC]
          exact .mutBorrow rfl rfl (.deadLe hd) (.reflOld rfl) (.reflOld rfl), hfrz,
        swapV hr hw (⟨(fun e => by cases e with | _ => rfl),
          (fun e => by cases e with | _ => rfl),
          (fun e => by cases e with | _ => rfl),
          (fun _ _ _ _ _ _ _ _ => ⟨(fun h => by cases h), (fun h => by cases h)⟩)⟩)
          (fun _ _ _ _ _ _ h => by cases h) (fun e => by cases e <;> rfl)
            (fun e c => by cases e <;> simp [Value.visibleChildAt])
          (by simp [Value.IsContentContainer])
          (fun e => by cases e <;> simp [Value.forgetSourceAt])
          (by simp [Value.hardInitLfts]) (fun _ _ _ _ _ _ _ h => by cases h) fun _ => by
          simp only [Value.toBC]
          exact .mutBorrow rfl rfl (.deadLe hd) (.reflOld rfl) (.reflOld rfl)⟩
  | pinnedMutBorrowReset hr _ hw =>
      have hd := (Env.wellFormed_read_at hwfb hr hwf.declsWf).2.2.2.2.2.2
      exact ⟨Env.KillStepsCarry.of_write hr hw hK fun _ _ _ _ hr' hw' h =>
        Env.KillStepsOutside.pinnedMutBorrowReset h hr' (Env.lftDead_run hd) hw',
        swapR hr hw (fun e => by cases e <;> rfl)
            (fun e c => by cases e <;> simp [Value.visibleChildAt])
          (by simp [Value.IsContentContainer])
          (fun e => by cases e <;> simp [Value.forgetSourceAt])
          (by simp [Value.hardInitLfts]) (fun _ _ _ _ _ _ _ h => by cases h) fun _ => by
          simp only [Value.toBC]
          exact .mutBorrow rfl rfl (.deadLe hd) (.reflOld rfl) (.reflOld rfl), hfrz,
        swapV hr hw (⟨(fun e => by cases e with | _ => rfl),
          (fun e => by cases e with | _ => rfl),
          (fun e => by cases e with | _ => rfl),
          (fun _ _ _ _ _ _ _ _ => ⟨(fun h => by cases h), (fun h => by cases h)⟩)⟩)
          (fun _ _ _ _ _ _ h => by cases h) (fun e => by cases e <;> rfl)
            (fun e c => by cases e <;> simp [Value.visibleChildAt])
          (by simp [Value.IsContentContainer])
          (fun e => by cases e <;> simp [Value.forgetSourceAt])
          (by simp [Value.hardInitLfts]) (fun _ _ _ _ _ _ _ h => by cases h) fun _ => by
          simp only [Value.toBC]
          exact .mutBorrow rfl rfl (.deadLe hd) (.reflOld rfl) (.reflOld rfl)⟩
  | @cyclicMutLoan π vis ℓ Α_c α τ_f τs hr _ hw =>
      exact ⟨Env.KillStepsCarry.of_write hr hw hK fun _ _ _ _ hr' hw' h =>
        Env.KillStepsOutside.cyclicMutLoan h hr' hw',
        leafR hr hw (fun _ => by
          cases vis with
          | true =>
              simp only [Value.toBC]
              exact .mutLoan rfl rfl (.deadLe (.emptyDead rfl)) (.reflOld rfl)
          | false => simp only [Value.toBC]; exact .reflOld rfl)
        (.of_leaf (by simp [Value.hardInitLfts]) (by simp [Value.IsContentContainer])
          (fun e => by cases e <;> rfl)) (fun _ _ _ _ _ _ h => by cases h), hfrz,
        leafV hr hw (fun _ => by
          cases vis with
          | true =>
              simp only [Value.toBC]
              exact .mutLoan rfl rfl (.deadLe (.emptyDead rfl)) (.reflOld rfl)
          | false => simp only [Value.toBC]; exact .reflOld rfl)
        (.of_leaf (by simp [Value.hardInitLfts]) (by simp [Value.IsContentContainer])
          (fun e => by cases e <;> rfl)) (fun _ _ _ _ _ _ h => by cases h)
          (fun e => by cases e with | _ => rfl) (fun _ _ _ _ _ _ h => by cases h)⟩
  | @resBorrowKeep π res ℓ α₀ α β₀ β τ_p τ_f_0 τ_f τs hr hd _ hw =>
      exact ⟨Env.KillStepsCarry.of_write hr hw hK fun _ _ _ _ hr' hw' h =>
        Env.KillStepsOutside.resBorrowKeep h hr' (Env.lftDead_run hd) hw',
        leafR hr hw (fun _ => by
          cases res with
          | true =>
              simp only [Value.toBC]
              exact .resBorrow (α := some α) (α' := some α) (β := none) (β' := β)
                (τ_p := latestFuture τ_p τs) (τ'_p := latestFuture τ_p τs) (τ_f := τ_f)
                (τ'_f := τ_f) rfl (by cases β <;> rfl) (.reflOld rfl) (.deadLe hd)
                (.reflOld rfl) (.reflOld rfl)
          | false =>
              simp only [Value.toBC]
              exact .mutBorrow rfl rfl (.deadLe hd) (.reflOld rfl) (.reflOld rfl))
          (.of_leaf (fun a ha => by simpa [Value.hardInitLfts] using ha)
            (by simp [Value.IsContentContainer])
            (fun e => by cases e <;> rfl)) (fun _ _ _ _ _ _ h => by cases h), hfrz,
        leafV hr hw (fun _ => by
          cases res with
          | true =>
              simp only [Value.toBC]
              exact .resBorrow (α := some α) (α' := some α) (β := none) (β' := β)
                (τ_p := latestFuture τ_p τs) (τ'_p := latestFuture τ_p τs) (τ_f := τ_f)
                (τ'_f := τ_f) rfl (by cases β <;> rfl) (.reflOld rfl) (.deadLe hd)
                (.reflOld rfl) (.reflOld rfl)
          | false =>
              simp only [Value.toBC]
              exact .mutBorrow rfl rfl (.deadLe hd) (.reflOld rfl) (.reflOld rfl))
          (.of_leaf (fun a ha => by simpa [Value.hardInitLfts] using ha)
            (by simp [Value.IsContentContainer])
            (fun e => by cases e <;> rfl)) (fun _ _ _ _ _ _ h => by cases h)
          (fun e => by cases e with | _ => rfl) (fun _ _ _ _ _ _ h => by cases h)⟩
  | @resBorrowActivate π_l π_b π_src res_l res_b vis vis' ℓ α₀ α_b β₀ β'_l α_l β_b β_l τ_p_l τ_f_l
      τ_p_b τ_f_b_0 τ_f_b τ_s_l τ_s_b v_c v_p v_b v'_b v_l v'_l v''_l v_src Ω₁ P_src Α_b
      hl hb hd hdisj _ _ hseq hvb hv'b hβ' hvis' hvl hv'l hv''l hw₀ hw₁ =>
      subst hvb hv'b hβ' hvis' hvl hv'l hv''l
      have h₁ := horc.envWrite hF hC hl hw₀ fun root root' hlk hrd hwr _ hvisF => by
        have hP : ¬ root.VisibleAlong π_l.projs := fun hvis => hfnd
          ((hvisF hvis).1 (Finset.mem_union_right _ (by simp [Value.initLfts]))) hd
        refine horc.write_cover hlk hrd hwr hP (fun Α => ?_) ?_
        · cases res_l <;> cases vis <;> cases β_l <;> simp [Value.toBC] <;> exact .reflOld rfl
        · cases res_l with
          | true =>
              exact hnew_of_qualified (fun _ _ _ _ _ _ hne => by cases hne)
                (by simp [Value.hardInitLfts]) (hdnf hd)
          | false =>
              refine hnew_of_hardWithin (fun _ _ _ _ _ _ hne => by cases hne) ?_
              cases vis <;> cases β_l <;>
                simp only [Bool.false_eq_true, ↓reduceIte, Bool.and_true, Bool.and_false,
                  Option.isNone_none, Option.isSome_none, Option.isNone_some, Option.isSome_some,
                  Option.getD_none, Option.getD_some] <;>
                exact .of_children (by simp [Value.hardInitLfts]) rfl fun e c hc _ => by
                  cases e <;> simp [Value.childAt] at hc <;> subst hc <;>
                    exact .of_children (by simp [Value.hardInitLfts]) rfl fun e c hc _ => by
                      cases e <;> simp [Value.childAt] at hc
      obtain ⟨hF₁, hC₁⟩ := hF.envWrite_cycleFree hC hl hw₀ fun _ _ hold _ =>
        (hfnd (hold (by simp [Value.initLfts])) hd).elim
      obtain ⟨heq₀, hno₀⟩ := Value.resActivate_loan
      have hs₁ := EnvWrite.subtype_at (D := D) (Δ := Δ.toBC) (G := Env.hctx Ξ.thaw Ω)
        ((hw₀.read_disjoint hdisj).mpr hb) hw₁ fun _ _ _ =>
          .reflOld (Value.resActivate_borrow hseq.toBC_latest)
      exact ⟨Env.KillStepsCarry.two_writes hl hw₀ (fun _ => .reflOld heq₀) hno₀
        ((hw₀.read_disjoint hdisj).mpr hb) hw₁ hs₁ hK
        (hbelow _ _ _ _ ((hw₀.read_disjoint hdisj).mpr hb) hw₁ hs₁ (EnvWrite.outOffset_eq hw₀) 
          (coverOf h₁ (fun _ _ _ _ _ _ h => by cases h)
          (dyingOb hF₁ (by simp [Value.initLfts]) (by simp [Value.hardInitLfts]) hd) _)),
        Env.RevealCarry.two_writes_step hl hw₀ (fun _ _ _ _ hr' hw' h =>
          h.envWrite_hardAll hr' hw' (fun _ => .reflOld heq₀) Value.resActivate_loan_hardAll
            (fun _ _ _ _ _ _ h => by cases h)
            (hinvis (by simp [Value.initLfts]) hd hr'))
          ((hw₀.read_disjoint hdisj).mpr hb) hw₁
          (giveR h₁ hs₁ (fun _ _ _ _ _ _ h => by cases h)
            (dyingOb hF₁ (by simp [Value.initLfts]) (by simp [Value.hardInitLfts]) hd))
          hleW, hfrz,
        .ofReal <| Env.KillStepsCarryV.two_writes hl hw₀ (fun _ => .reflOld heq₀) hno₀
        ((hw₀.read_disjoint hdisj).mpr hb) hw₁ hs₁ hK
        (hbelowV _ _ _ _ ((hw₀.read_disjoint hdisj).mpr hb) hw₁ hs₁ (EnvWrite.outOffset_eq hw₀) 
          (coverOf h₁ (fun _ _ _ _ _ _ h => by cases h)
          (dyingOb hF₁ (by simp [Value.initLfts]) (by simp [Value.hardInitLfts]) hd) _))⟩
  | @resBorrowCyclic π_l Pi_b res_l res_b vis vis' ℓ Α_c α₀ α_b β₀ β'_l α_l β_b β_l τ_p_l τ_f_l
      τ_p_b τ_f_b_0 τ_f_b τ_s_l τ_s_b v_c v'_c v_b v'_b v_l v'_l v''_l
      hl hrb hdc hvb hv'b hwi hβ' hvis' hvl hv'l hv''l hw =>
      subst hvb hv'b hβ' hvis' hvl hv'l hv''l
      have hle := hwi.subtype_back_le (D := D) (Δ := Δ) (Γ := Env.hctx Ξ.thaw Ω) hrb
        (fun _ => .reflOld Value.resCyclic_borrow)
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
      exact ⟨Env.KillStepsCarry.one_write hl hw (Value.resCyclic_loan_le hle) hK
        (hbelow _ _ _ _ hl hw (Value.resCyclic_loan_le hle) (fun _ => rfl) hmw),
        Env.RevealCarry.of_write hl hw hleW fun _ _ _ _ _ _ hr' hw' h =>
          h.envWrite_within hr' hw' (Value.resCyclic_loan_le hle)
            (fun _ _ _ _ _ => hinvis (by simp [Value.initLfts]) hdc hr')
            fun S u hS hf _ ⟨a, ha, haF⟩ => ⟨(fun _ _ _ _ _ _ h => by cases h), a,
              (Value.resCyclic_loan_hardInFree (α₀ := α₀) (v_c := v_c) S u hS hf) ha, haF⟩, hfrz,
        .ofReal <| Env.KillStepsCarryV.one_write hl hw (Value.resCyclic_loan_le hle) hK
        (hbelowV _ _ _ _ hl hw (Value.resCyclic_loan_le hle) (fun _ => rfl) hmw)⟩
  | @cyclicResBorrow π_l π_b π_src vis ℓ Α_c β₀ β β_b τ_f τ_b_0 τ_b τ_p τs τs' v_c v_p v_src Ω₁
      P_src Α_b hl hb hdisj _ _ hseq hw₀ hw₁ =>
      have h₁ := horc.envWrite hF hC hl hw₀ fun root root' hlk hrd hwr _ _ => by
        by_cases hvis : root.VisibleAlong π_l.projs
        · exact horc.write_visibleLeaf hlk hrd hwr hvis
            ⟨by simp [Value.IsContentContainer], fun e => by cases e <;> rfl⟩
        · exact horc.write_cover hlk hrd hwr hvis
            (fun Α => by cases vis <;> simp only [Value.toBC] <;> exact .reflOld rfl)
            (hnew_of_hardWithin (fun _ _ _ _ _ _ hne => by cases hne)
              (.of_leaf (by simp [Value.hardInitLfts]) rfl (fun e => by cases e <;> rfl)))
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
      exact ⟨Env.KillStepsCarry.two_writes hl hw₀ (fun _ => .reflOld Value.cyclicResLoan_mutLoan)
        Value.NoMutBorrow.mutLoan ((hw₀.read_disjoint hdisj).mpr hb) hw₁ hs₁ hK
        (hbelow _ _ _ _ ((hw₀.read_disjoint hdisj).mpr hb) hw₁ hs₁
          (EnvWrite.outOffset_eq hw₀) 
          (coverOf h₁ (fun _ _ _ _ _ _ h => by cases h) hobB _)),
        Env.RevealCarry.two_writes_step hl hw₀ (fun _ _ _ _ hr' hw' h =>
          h.envWrite_hardIn hr' hw' (fun _ => .reflOld Value.cyclicResLoan_mutLoan)
            (.of_leaf (fun a ha => by simpa [Value.hardInitLfts] using ha)
              (by simp [Value.IsContentContainer]) (fun e => by cases e <;> rfl))
            (fun _ _ _ _ _ _ h => by cases h))
          ((hw₀.read_disjoint hdisj).mpr hb) hw₁
          (giveR h₁ hs₁ (fun _ _ _ _ _ _ h => by cases h) hobB) hleW, hfrz,
        .ofReal <| Env.KillStepsCarryV.two_writes hl hw₀ (fun _ => .reflOld Value.cyclicResLoan_mutLoan)
        Value.NoMutBorrow.mutLoan ((hw₀.read_disjoint hdisj).mpr hb) hw₁ hs₁ hK
        (hbelowV _ _ _ _ ((hw₀.read_disjoint hdisj).mpr hb) hw₁ hs₁
          (EnvWrite.outOffset_eq hw₀) 
          (coverOf h₁ (fun _ _ _ _ _ _ h => by cases h) hobB _))⟩
  | cyclicResBorrowMutReturn hl _ hd _ _ _ _ hseq hβ hv hw =>
      subst hβ hv
      have hs := EnvWrite.subtype_at (D := D) (Δ := Δ.toBC) (G := Env.hctx Ξ.thaw Ω)
          hl hw fun _ _ =>
        Value.mutReturn_le hseq.toBC_latest (BC.LftLe.endLft_le _ hth).1
      exact ⟨Env.KillStepsCarry.one_write hl hw hs hK (hbelow _ _ _ _ hl hw hs (fun _ => rfl) 
          (coverOf horc (fun _ _ _ _ _ _ h => by cases h)
          (dyingOb hF (by simp [Value.initLfts]) (by simp [Value.hardInitLfts]) hd) _)),
        Env.RevealCarry.of_write hl hw hleW fun k F π' _ _ hq hr' hw' h =>
          giveR horc hs (fun _ _ _ _ _ _ h => by cases h)
            (dyingOb hF (by simp [Value.initLfts]) (by simp [Value.hardInitLfts]) hd) k F π' hq hr'
            hw' h, hfrz,
        .ofReal <| Env.KillStepsCarryV.one_write hl hw hs hK (hbelowV _ _ _ _ hl hw hs (fun _ => rfl) 
          (coverOf horc (fun _ _ _ _ _ _ h => by cases h)
          (dyingOb hF (by simp [Value.initLfts]) (by simp [Value.hardInitLfts]) hd) _))⟩
  | cyclicResBorrowKeep hr hd _ hw =>
      exact ⟨Env.KillStepsCarry.of_write hr hw hK fun _ _ _ _ hr' hw' h =>
        Env.KillStepsOutside.cyclicResBorrowKeep h hr' (Env.lftDead_run hd) hw',
        leafR hr hw (fun _ => by
          simp only [Value.toBC]
          exact .mutBorrow rfl rfl (.deadLe hd) (.reflOld rfl) (.reflOld rfl))
          (.of_leaf (fun a ha => by simpa [Value.hardInitLfts] using ha)
            (by simp [Value.IsContentContainer])
            (fun e => by cases e <;> rfl)) (fun _ _ _ _ _ _ h => by cases h), hfrz,
        leafV hr hw (fun _ => by
          simp only [Value.toBC]
          exact .mutBorrow rfl rfl (.deadLe hd) (.reflOld rfl) (.reflOld rfl))
          (.of_leaf (fun a ha => by simpa [Value.hardInitLfts] using ha)
            (by simp [Value.IsContentContainer])
            (fun e => by cases e <;> rfl)) (fun _ _ _ _ _ _ h => by cases h)
          (fun e => by cases e with | _ => rfl) (fun _ _ _ _ _ _ h => by cases h)⟩
  | activatedResBorrow hr hα hβ hw =>
      subst hα hβ
      exact ⟨Env.KillStepsCarry.of_write hr hw hK fun _ _ _ _ hr' hw' h =>
        Env.KillStepsOutside.activatedResBorrow h (fun _ hd => Env.lftDead_run hd) hr' hw',
        swapR hr hw (fun e => by cases e <;> rfl)
            (fun e c => by cases e <;> simp [Value.visibleChildAt])
          (by simp [Value.IsContentContainer])
          (fun e => by cases e <;> simp [Value.forgetSourceAt])
          (by simp [Value.hardInitLfts]) (fun _ _ _ _ _ _ _ h => by cases h) fun _ => by
          simp only [Value.toBC]
          exact .resBorrow rfl rfl (BC.LftLe.endLft_le _ (BC.Ctx.Le.refl _)).1
            (BC.LftLe.endLft_le _ (BC.Ctx.Le.refl _)).2
            (.reflOld rfl) (.reflOld rfl), hfrz,
        swapV hr hw (⟨(fun e => by cases e with | _ => rfl),
          (fun e => by cases e with | _ => rfl),
          (fun e => by cases e with | _ => rfl),
          (fun _ _ _ _ _ _ _ _ => ⟨(fun h => by cases h), (fun h => by cases h)⟩)⟩)
          (fun _ _ _ _ _ _ h => by cases h) (fun e => by cases e <;> rfl)
            (fun e c => by cases e <;> simp [Value.visibleChildAt])
          (by simp [Value.IsContentContainer])
          (fun e => by cases e <;> simp [Value.forgetSourceAt])
          (by simp [Value.hardInitLfts]) (fun _ _ _ _ _ _ _ h => by cases h) fun _ => by
          simp only [Value.toBC]
          exact .resBorrow rfl rfl (BC.LftLe.endLft_le _ (BC.Ctx.Le.refl _)).1
            (BC.LftLe.endLft_le _ (BC.Ctx.Le.refl _)).2
            (.reflOld rfl) (.reflOld rfl)⟩
  | @resLoanKeep π res vis ℓ α₀ β₀ α β τ_p τ_f τs v_c hr hd _ hw =>
      exact ⟨Env.KillStepsCarry.of_write hr hw hK fun _ _ _ _ hr' hw' h =>
        Env.KillStepsOutside.resLoanKeep h hr' (Env.lftDead_run hd) hw',
        swapR hr hw (fun e => by cases e <;> rfl)
            (fun e c => by cases e <;> cases res <;> simp [Value.visibleChildAt])
          (by simp [Value.IsContentContainer])
          (fun e => by cases e <;> cases res <;> simp [Value.forgetSourceAt])
          (by simp [Value.hardInitLfts]) (fun _ _ _ _ _ _ _ h => by cases h) fun _ => by
          cases res with
          | false => cases vis <;> simp only [Value.toBC] <;> exact .reflOld rfl
          | true =>
              simp only [Value.toBC]
              exact .resLoan rfl rfl (.deadLe hd) (.reflOld rfl) (.reflOld rfl) (.reflOld rfl)
                (.reflOld rfl), hfrz,
        swapV hr hw (⟨(fun e => by cases e with | _ => rfl),
          (fun e => by cases e with | _ => (cases res with | _ => rfl)),
          (fun e => by cases e with | _ => (cases res with | _ => rfl)),
          (fun _ _ _ _ _ _ _ _ => ⟨(fun h => by cases h), (fun h => by cases h)⟩)⟩)
          (fun _ _ _ _ _ _ h => by cases h) (fun e => by cases e <;> rfl)
            (fun e c => by cases e <;> cases res <;> simp [Value.visibleChildAt])
          (by simp [Value.IsContentContainer])
          (fun e => by cases e <;> cases res <;> simp [Value.forgetSourceAt])
          (by simp [Value.hardInitLfts]) (fun _ _ _ _ _ _ _ h => by cases h) fun _ => by
          cases res with
          | false => cases vis <;> simp only [Value.toBC] <;> exact .reflOld rfl
          | true =>
              simp only [Value.toBC]
              exact .resLoan rfl rfl (.deadLe hd) (.reflOld rfl) (.reflOld rfl) (.reflOld rfl)
                (.reflOld rfl)⟩
  | activatedResLoan hr hα hβ hw =>
      subst hα hβ
      exact ⟨Env.KillStepsCarry.of_write hr hw hK fun _ _ _ _ hr' hw' h =>
        Env.KillStepsOutside.activatedResLoan h (fun _ hd => Env.lftDead_run hd) hr' hw',
        swapR hr hw (fun e => by cases e <;> rfl)
            (fun e c => by cases e <;> simp [Value.visibleChildAt])
          (by simp [Value.IsContentContainer])
          (fun e => by cases e <;> simp [Value.forgetSourceAt])
          (by simp [Value.hardInitLfts]) (fun _ _ _ _ _ _ _ h => by cases h) fun _ => by
          simp only [Value.toBC]
          exact .resLoan rfl rfl (BC.LftLe.endLft_le _ (BC.Ctx.Le.refl _)).2
            (BC.LftLe.endLft_le _ (BC.Ctx.Le.refl _)).1
            (.reflOld rfl) (.reflOld rfl) (.reflOld rfl), hfrz,
        swapV hr hw (⟨(fun e => by cases e with | _ => rfl),
          (fun e => by cases e with | _ => rfl),
          (fun e => by cases e with | _ => rfl),
          (fun _ _ _ _ _ _ _ _ => ⟨(fun h => by cases h), (fun h => by cases h)⟩)⟩)
          (fun _ _ _ _ _ _ h => by cases h) (fun e => by cases e <;> rfl)
            (fun e c => by cases e <;> simp [Value.visibleChildAt])
          (by simp [Value.IsContentContainer])
          (fun e => by cases e <;> simp [Value.forgetSourceAt])
          (by simp [Value.hardInitLfts]) (fun _ _ _ _ _ _ _ h => by cases h) fun _ => by
          simp only [Value.toBC]
          exact .resLoan rfl rfl (BC.LftLe.endLft_le _ (BC.Ctx.Le.refl _)).2
            (BC.LftLe.endLft_le _ (BC.Ctx.Le.refl _)).1
            (.reflOld rfl) (.reflOld rfl) (.reflOld rfl)⟩
  | enlargeCyclicSets he => exact Env.KillCarry.of_cyclicSetsEq he.cyclicSetsEq

/-- **The carry across a checked cleanup run** in the run's context
    `Env.hctx (Γs.killSet Alpha) Ω`, whose end satisfies the reorganization invariant (each step
    reaches the source of the next one, or the end: `Env.CleanupFacts` of the state it reaches). -/
theorem Env.KillCarry.reorgEndChecked {D : BC.DeclCtx} {Δ : TyVarCtx} {L Φ : Nat → Finset Lifetime}
    {Γs : BC.LftCtx} {Alpha : Finset Lifetime} {Ω Ω' : Env} {Ω_r : BC.Env}
    (hsteps : ReorgEnd.Checked D Δ (Env.hctx (Γs.kill Alpha) Ω) Ω Ω')
    (hfin : Env.ReorgInvariant D Δ Γs Alpha Ω_r Ω')
    (hgroup : BC.NoOutliveFrozen Γs Alpha) {Γf : BC.LftCtx} (hF : Env.OuterFramesFrozen Γf Ω)
    (hfl : ∀ a ∈ Γf.frozen, a ∈ Γs.frozen ∨ a ∈ Ω.hidden)
    (hC : Ω.OuterCycleFree)
    (horc : Env.OuterRevealedCoveredAt D Δ (Γs.kill Alpha) Ω.hidden
      (Env.hctx (Γs.kill Alpha) Ω) Ω)
    (hvf : ∀ s, ReorgEnd.Checked D Δ (Env.hctx (Γs.kill Alpha) Ω) Ω s → Env.VarFrozenAt Φ s) :
    Env.KillCarry D Δ L Φ (Γs.kill Alpha) Ω (Γs.kill Alpha) Ω' := by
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
  suffices key : ∀ s, ReorgEnd.Checked D Δ (Env.hctx (Γs.kill Alpha) Ω) s Ω' →
      ReorgEnd.Checked D Δ (Env.hctx (Γs.kill Alpha) Ω) Ω s →
      Env.hctx (Γs.kill Alpha) s = Env.hctx (Γs.kill Alpha) Ω →
      (∀ a, a ∈ s.hidden ↔ a ∈ Ω.hidden) → Env.OuterFramesFrozen Γf s → s.OuterCycleFree →
      Env.OuterRevealedCoveredAt D Δ (Γs.kill Alpha) Ω.hidden
        (Env.hctx (Γs.kill Alpha) Ω) s →
      Env.KillCarry D Δ L Φ (Γs.kill Alpha) s (Γs.kill Alpha) Ω' from
    key Ω hsteps .refl rfl (fun _ => Iff.rfl) hF hC horc
  intro s hs
  induction hs using Relation.ReflTransGen.head_induction_on with
  | refl => exact fun _ _ _ _ _ _ => Env.KillCarry.refl _ _
  | @head s t hlast hrest ih =>
      intro hpre hKs hh hFs hCs horcs
      have hpret := hpre.tail hlast
      obtain ⟨hwf, -, hstep, -⟩ := hlast
      obtain ⟨hFt, hCt⟩ := hstep.outerFramesFrozen_of_live hFs hCs fun a ha =>
        (Env.hctx_live_mem_iff _ _ a).2 ((hfl a ha).imp (hgroup a) id)
      have horct := hstep.outerRevealedCoveredAt hgroup hwf hFs hCs hh horcs (hfl := hfl)
      have hhs : ∀ a, a ∈ t.hidden ↔ a ∈ s.hidden :=
        fun a => (DirectReorgEnd.hidden_perm hstep).mem_iff
      have hKt : Env.hctx (Γs.kill Alpha) t = Env.hctx (Γs.kill Alpha) Ω :=
        (id (ReorgEnd.hctx_eq (D := D) (Δ := Δ)
          (Relation.ReflTransGen.single hstep))).trans hKs
      have htgt : Env.CleanupFacts D Δ (Env.hctx (Γs.kill Alpha) Ω) t := by
        rcases Relation.ReflTransGen.cases_head hrest with rfl | ⟨c, ⟨-, -, -, hnext⟩, -⟩
        · exact hfinF
        · exact facts t hnext
      have hcont : ∀ p ∈ t.bindings, p.2.AnchorsContained (Env.hctx (Γs.kill Alpha) Ω) := by
        rcases Relation.ReflTransGen.cases_head hrest with rfl | ⟨c, ⟨-, -, -, hnext⟩, -⟩
        · exact contained t ⟨Γs, Alpha, Ω_r, (id (ReorgEnd.hctx_eq hsteps.toReorgEnd)).symm, hfin⟩
        · exact contained t hnext
      rw [← hKs] at hwf hstep htgt hcont
      have horcs' : Env.OuterRevealedCoveredAt D Δ (Γs.kill Alpha) s.hidden
          (Env.hctx (Γs.kill Alpha) s) s := by
        rw [hKs]
        exact horcs.congrX hh
      exact (Env.KillCarry.reorgEndStep hwf htgt hcont hstep (fun a ha => (hhs a).mp ha) rfl hgroup
        hFs (fun a ha => (hfl a ha).imp id fun h => (hh a).mpr h) hCs horcs' (hvf t hpret)).trans
        (ih hpret hKt (fun a => (hhs a).trans (hh a)) hFt hCt horct)

/-- **The carry across the batch of hard shared borrows**: each step is
    ReorgEnd-SharedBorrow-Kill on a shared borrow of the source, whose current lifetime is below
    its initial one. -/
theorem Env.KillCarry.shrEnvEnd {D : BC.DeclCtx} {Δ : TyVarCtx} {L Φ : Nat → Finset Lifetime}
    {Ξ : BC.LftCtx} {Ω Ω' : Env}
    (hsteps : ShrEnvEnd (Env.hctx Ξ Ω) Ω Ω')
    (hsb : ∀ ρ ℓ α₀ τ₀ α τ, EnvRead Ω ρ (.shrBorrow ℓ α₀ τ₀ α τ) →
      BC.LftLe (Env.hctx Ξ Ω) α (some α₀)) :
    Env.KillCarry D Δ L Φ Ξ Ω Ξ Ω' ∧ ∀ a, a ∈ Ω'.hidden ↔ a ∈ Ω.hidden := by
  suffices h : Env.KillCarry D Δ L Φ Ξ Ω Ξ Ω' ∧ (∀ a, a ∈ Ω'.hidden ↔ a ∈ Ω.hidden) ∧
      Env.hctx Ξ Ω' = Env.hctx Ξ Ω from ⟨h.1, h.2.1⟩
  induction hsteps with
  | refl => exact ⟨Env.KillCarry.refl _ _, fun _ => Iff.rfl, rfl⟩
  | @tail b c hprefix hlast ih =>
      obtain ⟨hk, hh, hKb⟩ := ih
      cases hlast with
      | kill hr hd hw =>
          have hle := hsb _ _ _ _ _ _ (ShrEnvEnd.shrBorrow_read_back hprefix hr)
          have hdd := BC.LftDead.leDead hd hle
          rw [← hKb] at hdd
          have hWcb : Env.hctx Ξ c = Env.hctx Ξ b :=
            id (EnvWrite.hctx_eq hw hr (by simp only [Value.folds]))
          refine ⟨hk.trans ⟨Env.KillStepsCarry.of_write hr hw hWcb.symm fun _ _ _ _ hr' hw' h =>
            Env.KillStepsOutside.shrBorrowKill h hr' (Env.lftDead_run hdd) hw',
            Env.RevealCarry.of_write hr hw (by
                simp only [EnvWrite.hctx_eq hw hr (by simp only [Value.folds])]
                exact BC.Ctx.Le.refl _)
              fun _ _ _ _ _ _ hr' hw' h => h.envWrite_leaf hr' hw' (fun _ => by
                simp only [Value.toBC]
                exact .shrBorrow rfl rfl (.deadLe ((Env.hctx_le_thaw Ξ b).lftDead hdd))
                  (.reflOld rfl))
                (fun e => by cases e <;> rfl) (by simp [Value.IsContentContainer])
                (by simp [Value.hardInitLfts]), Env.FrzCarry.of_write hr hw (by simp [Value.initLfts]) (hw.anchors_sub hr (by simp [Value.anchorList, Value.folds])),
            .ofReal <| Env.KillStepsCarryV.write_noMB hr hw (fun _ => by
                simp only [Value.toBC]
                exact .shrBorrow rfl rfl (.deadLe ((Env.hctx_le_thaw Ξ b).lftDead hdd))
                  (.reflOld rfl)) hWcb.symm
              (Value.NoMutBorrow.of_childless (fun e => by cases e <;> rfl)
                (fun _ _ _ _ _ _ => nofun))⟩,
            fun a => (hw.hidden_mem_iff_of_eq hr rfl a).trans (hh a), hWcb.trans hKb⟩

end BorrowCheck.LLBCA.Call

end
