module

public import BorrowCheck.LLBCA.Proofs.Sim.Reorg.EndLifetimes.Cleanup.PostWalk
public import BorrowCheck.LLBCA.Proofs.Sim.Reorg.EndLifetimes.ExitWrapDR
public import BorrowCheck.LLBCA.Proofs.Sim.Reorg.EndLifetimes.ExitLiveCandDR
public import BorrowCheck.LLBCA.Proofs.Sim.Reorg.EndLifetimes.Cleanup.ActLeaf458
public import BorrowCheck.LLBCA.Proofs.Sim.Reorg.EndLifetimes.Cleanup.SubtypeAtLoanSet

/-!
# AWc: the post-phase walk's fourth step kind (round m332A; round m423B, R-AWC)

Design `reports/bc3-wI-m323.md` (Option A, rounds A1–A2), corrected by the attacker
`reports/bc3-wC-m327.md` (C1–C4); round m423B (R-AWC, `reports/bc3-wI-m419.md` cp. 3,
`reports/bc3-wC-m421.md` C1–C3): the fourth kind is AWc (`Env.PostWalkStepAWc_m419I`,
`Cleanup/PostWalk.lean`), the End exit's activated W-DR in its current-frame form
(`Env.ExitWrapDRStepActC_m419I`: the hard-free conjunct asked in outer frames only) whose
dead-wrap write is at a current-frame position with the semantic crossing fact
(`Env.CrossFactW_m419I`) in place of (CF). This file proves what every carry of the walk reads off
it (the interface m421C kernel-checked in scratch, `M421CAWcPortScratch.lean`, and m419I's carry,
`M419IAWcScratch.lean`):

* `Env.PostWalkStepAWc_m419I.update`, `.outFrames_eq`, `.curLen_eq`, `.rootData`,
  `.outside_m332A`: a one-binding update of the current frame keeping the root's BC view — every
  OUTER-frame carried fact is kept by the `of_outFrames_eq` lemmas;
* `Env.FrozenKillStepsPreWrap.deadWrapX_m419I`, `Env.FksViewHidUnprot_m112D.deadWrapX_m419I`:
  the pre-wrap `frozen_kill_steps` and F‴ₕ across a dead wrap with the crossing fact (a crossed
  hidden-unprotected borrow keeps its clauses: the crossing fact read at `Γ^Ω` and at its kill);
* `Env.OuterRevealedCovered.awc_m419I`: `outer_revealed_covered` across a current-frame update
  (no hard-free premise);
* `Env.PostWalkStepAWc_m419I.carry`: `Env.PostWalkCarry`.

AW (`Env.PostWalkStepAW_m323I`) and `Env.PostWalkStepAW_m323I.toG` are deleted (C1 of m421C: AWc
is not an `Env.ExitWrapDRStepG`, and no walk consumer asked AW to be one).

Round m458B: the leaf is any `Value.ActLeaf_m452I` (dead wrap, WRAP-V-RES, DEMOTE); the lemmas above
read it through its API (`Cleanup/ActLeaf458.lean`: `Env.actLeaf_writeAt_m458B`,
`EnvWrite.insertActLeaf_back_m458B`, `.acKept`, `.borrows`, `Write.resKept_actLeaf_m458B`); the
outer-frame `AnchStep` premise of the carry is vacuous (`i < curLen`).

Proof-side; no rule, invariant or definition of the simulation is changed.
-/

@[expose] public section

namespace BorrowCheck.LLBCA

variable {D : BC.DeclCtx}

/-- (CF) gives the crossing fact (vacuously: no hidden-unprotected crossing outside a fold hiding
    its chain). -/
theorem Env.CrossFactW_m419I.of_cf {Δ : TyVarCtx} {Γ : BC.LftCtx} {Ω Ω' : Env} {π : Path}
    (h : Env.CrossNonSubj_m230I Γ Ω π) : Env.CrossFactW_m419I D Δ Γ Ω Ω' π := by
  intro q S ℓ β₀ β' σ_0 σ u₀ _ hπ hS hr _ hdisj
  have hc := h q S ℓ β₀ β' σ_0 σ u₀ hπ hS hr
  rcases hdisj with ⟨hh, hp, hch⟩ | ⟨a, rfl, hh, hp, hch⟩
  · exact absurd (hc.1 hh hp) hch
  · exact absurd (hc.2 a rfl hh hp) hch

/-- **AWc is a one-binding update of the current frame.** -/
theorem Env.PostWalkStepAWc_m419I.update {Δ : TyVarCtx} {Γ : BC.LftCtx} {Ω Ω' : Env}
    (h : Env.PostWalkStepAWc_m419I D Δ Γ Ω Ω') :
    ∃ (i : Nat) (out : Value), i < Ω.curFrame.bindings.length ∧ Ω' = Ω.update i out := by
  obtain ⟨⟨i, x, root, out, Q, u, c, c', τ_s, P, n, d, -, -, -, -, -, -, -, -, -, -, -, -, -, -,
    -, -, -, hi, rfl⟩, -⟩ := h
  exact ⟨i, out, hi, rfl⟩

/-- **AWc keeps the outer frames.** -/
theorem Env.PostWalkStepAWc_m419I.outFrames_eq {Δ : TyVarCtx} {Γ : BC.LftCtx} {Ω Ω' : Env}
    (h : Env.PostWalkStepAWc_m419I D Δ Γ Ω Ω') : Ω'.outFrames = Ω.outFrames := by
  obtain ⟨i, out, hi, rfl⟩ := h.update
  exact Env.outFrames_update_of_lt Ω i out hi

/-- **AWc keeps the current frame's length.** -/
theorem Env.PostWalkStepAWc_m419I.curLen_eq {Δ : TyVarCtx} {Γ : BC.LftCtx} {Ω Ω' : Env}
    (h : Env.PostWalkStepAWc_m419I D Δ Γ Ω Ω') :
    Ω'.curFrame.bindings.length = Ω.curFrame.bindings.length := by
  obtain ⟨i, out, -, rfl⟩ := h.update
  exact Env.curFrame_bindings_length_update Ω i out

/-- **AWc at the root of its binding**: a current-frame named binding whose root is replaced by
    one with the same BC view. -/
theorem Env.PostWalkStepAWc_m419I.rootData {Δ : TyVarCtx} {Γ : BC.LftCtx} {Ω Ω' : Env}
    (h : Env.PostWalkStepAWc_m419I D Δ Γ Ω Ω') :
    ∃ (i : Nat) (x : String) (root out : Value), Ω.bindings[i]? = some (.named x, root) ∧
      i < Ω.curFrame.bindings.length ∧ out.toBC = root.toBC ∧ Ω' = Ω.update i out := by
  obtain ⟨⟨i, x, root, out, Q, u, c, c', τ_s, P, n, d, hget, hQ, hrK, hwK, hs, hc, -, hP, hrM,
    hdw, hwP, -, -, -, -, -, -, hi, rfl⟩, -⟩ := h
  obtain ⟨-, -, -, hwu, -⟩ := Env.ActNormStep.readWrite hrK hwK hs hc hrM hwP
  obtain ⟨hctK, hctK'⟩ := Value.actStored_contentContainer hs c'
  obtain ⟨hto', -, -⟩ := Env.actLeaf_writeAt_m458B hdw.1 hget hQ hrK hwK hctK hctK' (by simp)
    hc hwu (Value.actStored_write hs c') (Value.LoanSpineAlong.foldedSpine P hP) hrM
  exact ⟨i, x, root, out, hget, hi, hto', rfl⟩

/-- **At a position outside the current frame an AWc step changes nothing** (the reads, the
    visibility, the folds hiding or not hiding, the binding). -/
theorem Env.PostWalkStepAWc_m419I.outside_m332A {Δ : TyVarCtx} {Γ : BC.LftCtx} {Ω Ω' : Env}
    (h : Env.PostWalkStepAWc_m419I D Δ Γ Ω Ω') {q : Path} (hout : Ω'.OutsideCurFrame q) :
    Ω.OutsideCurFrame q ∧ (∀ v, EnvRead Ω' q v ↔ EnvRead Ω q v) ∧
      (Ω'.VisiblePath q ↔ Ω.VisiblePath q) ∧
      (∀ a, Ω'.InsideFoldedHiding q a ↔ Ω.InsideFoldedHiding q a) ∧
      (∀ a, Ω'.InsideFoldedNotHiding q a ↔ Ω.InsideFoldedNotHiding q a) ∧
      Ω'.bindings[q.pos]? = Ω.bindings[q.pos]? := by
  obtain ⟨i, x, root, out, hget, hi, -, rfl⟩ := h.rootData
  have hl : Ω.lookup i = some root := by simp [Env.lookup, hget]
  have hout₀ : Ω.OutsideCurFrame q := by
    unfold Env.OutsideCurFrame at hout ⊢
    rwa [Env.curFrame_bindings_length_update] at hout
  have hne : i ≠ q.pos := by
    unfold Env.OutsideCurFrame at hout₀
    omega
  have hw : EnvWrite Ω ⟨i, []⟩ out (Ω.update i out) := .base hl (.base rfl rfl) rfl
  have hq : ∀ (e : PathElem) (S : PathElems), q ≠ (⟨i, []⟩ : Path) ++ (e :: S) := by
    intro e S he
    exact hne (congrArg Path.pos he).symm
  have hlk : (Ω.update i out).lookup q.pos = Ω.lookup q.pos := Env.lookup_update_ne hne
  refine ⟨hout₀, fun v => ⟨fun hr => ?_, fun hr => ?_⟩, EnvWrite.visiblePath_iff hw q hq,
    fun a => EnvWrite.insideFoldedHiding_iff hw q hq,
    fun a => EnvWrite.insideFoldedNotHiding_iff hw q hq, ?_⟩
  · obtain ⟨hl', hrd⟩ := hr
    exact .base (hlk ▸ hl') hrd
  · obtain ⟨hl', hrd⟩ := hr
    exact .base (hlk.symm ▸ hl') hrd
  · rw [Env.bindings_update Ω i out hget, List.getElem?_set_ne hne]

/-- **F‴ₕ across a dead wrap with the crossing fact at its position** (round m332A with (CF);
    round m423B, m419I's `deadWrapX_m419I`): a borrow below the dead borrow is the wrapped one,
    with its old view typing; one off the written path is the old one; a crossed one keeps its
    view typing by the crossing fact (read at the kill of `Γ^Ω`). -/
theorem Env.FksViewHidUnprot_m112D.deadWrapX_m419I {Δ : TyVarCtx} {Γ : BC.LftCtx}
    {Ω Ω' : Env} {π : Path} {n d : Value} (hfv : Env.FksViewHidUnprot_m112D D Δ Γ Ω)
    (hdw : Value.ActLeaf_m452I D Δ (Env.hctx Γ Ω) d n) (hrπ : EnvRead Ω π n)
    (hwπ : EnvWrite Ω π d Ω')
    (hnvπ : ¬ Ω.VisiblePath π) (hX : Env.CrossFactW_m419I D Δ Γ Ω Ω' π)
    (hh : Ω'.hidden = Ω.hidden) (ha : Ω'.anchors = Ω.anchors) :
    Env.FksViewHidUnprot_m112D D Δ Γ Ω' := by
  have hu : Ω'.upConstraints = Ω.upConstraints := by
    obtain ⟨-, -, rfl⟩ := hwπ
    rfl
  have hW : Env.hctx Γ Ω' = Env.hctx Γ Ω :=
    Env.hctx_congr (fun a => by rw [hh]) (fun q => by rw [ha]) hu
  obtain ⟨-, hP', hch⟩ := Call.wrapAt_envFacts (Γ := Γ) hwπ hh ha
  intro q ℓ α₀ a τ_p_0 τ_p w hx hnv hne hnp
  rw [hW]
  rcases EnvWrite.insertActLeaf_back_m458B hdw hrπ hwπ hx with ⟨T, T', w₁, rfl, -, hx₀, hIFH, htr⟩ |
    ⟨hnb, w₀, hold, rfl | ⟨P₂, hπq, -⟩⟩
  · have hnv₀ : ¬ Ω.VisiblePath (π ++ T') := by
      rintro ⟨x, v, hv, hvis⟩
      apply hnvπ
      refine ⟨x, v, hv, ?_⟩
      obtain ⟨hl, hrd⟩ := hrπ
      have hl' : Ω.lookup π.pos = some v := by
        change Ω.bindings[π.pos]? = _ at hv
        simp [Env.lookup, hv]
      obtain rfl := Option.some.inj (hl'.symm.trans hl)
      change v.VisibleAlong (π.projs ++ T') at hvis
      exact ((Read.visibleAlong_append hrd _).mp hvis).1
    have htr_ex : ∀ y, ¬ Ω'.InsideFoldedHidingChain (π ++ T) y →
        ¬ Ω.InsideFoldedHidingChain (π ++ T') y := fun y hfold hi =>
      hfold (Env.InsideFoldedHidingChain.transport (fun η hη => (hch y) ▸ hη) hIFH hi)
    exact (htr (some a) τ_p).2 (hfv _ ℓ α₀ a τ_p_0 τ_p w₁ hx₀ hnv₀ hne
      (hnp.imp
        (fun ⟨hhid, hnp', hfold⟩ => ⟨by rwa [hh] at hhid, by rwa [hP'] at hnp', htr_ex α₀ hfold⟩)
        (fun ⟨hhid, hnp', hfold⟩ => ⟨by rwa [hh] at hhid, by rwa [hP'] at hnp', htr_ex a hfold⟩)))
  · have hpk := Env.posKept_of_write hwπ q hnb
    have htr_ex : ∀ y, ¬ Ω'.InsideFoldedHidingChain q y → ¬ Ω.InsideFoldedHidingChain q y :=
      fun y hfold hi =>
        hfold (Env.InsideFoldedHidingChain.transport (fun η hη => (hch y) ▸ hη) hpk.2.1 hi)
    exact hfv q ℓ α₀ a τ_p_0 τ_p w hold (hpk.1 hnv) hne
      (hnp.imp
        (fun ⟨hhid, hnp', hfold⟩ => ⟨by rwa [hh] at hhid, by rwa [hP'] at hnp', htr_ex α₀ hfold⟩)
        (fun ⟨hhid, hnp', hfold⟩ => ⟨by rwa [hh] at hhid, by rwa [hP'] at hnp', htr_ex a hfold⟩))
  · have hpk := Env.posKept_of_write hwπ q fun e' T heq => by
      have h₁ := congrArg (fun p : Path => p.projs.length) heq
      rw [hπq] at h₁
      simp only [Path.append_projs, List.length_append, List.length_cons] at h₁
      omega
    have htr_ex : ∀ y, ¬ Ω'.InsideFoldedHidingChain q y → ¬ Ω.InsideFoldedHidingChain q y :=
      fun y hfold hi =>
        hfold (Env.InsideFoldedHidingChain.transport (fun η hη => (hch y) ▸ hη) hpk.2.1 hi)
    have hnp₀ : (α₀ ∈ Ω.hidden.toFinset ∧ α₀ ∉ Env.prot Γ Ω ∧ ¬ Ω.InsideFoldedHidingChain q α₀) ∨
        (a ∈ Ω.hidden.toFinset ∧ a ∉ Env.prot Γ Ω ∧ ¬ Ω.InsideFoldedHidingChain q a) :=
      hnp.imp
        (fun ⟨hhid, hnp', hfold⟩ => ⟨by rwa [hh] at hhid, by rwa [hP'] at hnp', htr_ex α₀ hfold⟩)
        (fun ⟨hhid, hnp', hfold⟩ => ⟨by rwa [hh] at hhid, by rwa [hP'] at hnp', htr_ex a hfold⟩)
    exact hX q (.deref :: P₂) ℓ α₀ (some a) τ_p_0 τ_p w₀ w hπq (List.cons_ne_nil _ _) hold hx
      (hnp₀.imp (fun ⟨h1, h2, h3⟩ => ⟨List.mem_toFinset.mp h1, h2, h3⟩)
        (fun ⟨h1, h2, h3⟩ => ⟨a, rfl, List.mem_toFinset.mp h1, h2, h3⟩))
      _ (BC.Ctx.Le.kill_self _ _)
      (hfv q ℓ α₀ a τ_p_0 τ_p w₀ hold (hpk.1 hnv) hne hnp₀)

/-- **F‴ₕ across an AWc step.** -/
theorem Env.PostWalkStepAWc_m419I.fvh_m332A {Δ : TyVarCtx} {Γ : BC.LftCtx} {Ω Ω' : Env}
    (h : Env.PostWalkStepAWc_m419I D Δ Γ Ω Ω') (hfv : Env.FksViewHidUnprot_m112D D Δ Γ Ω)
    (hh : Ω'.hidden = Ω.hidden) (ha : Ω'.anchors = Ω.anchors) :
    Env.FksViewHidUnprot_m112D D Δ Γ Ω' := by
  obtain ⟨-, π, n, d, hr, hw, hdw, -, hnv, -, hX, -⟩ := h
  exact hfv.deadWrapX_m419I hdw hr hw hnv hX hh ha

/-- **The pre-wrap `frozen_kill_steps` across a dead wrap with the crossing fact at its position**
    (round m332A with (CF); round m423B, m419I's `deadWrapX_m419I`): a mutable borrow of `Ω'`
    below the dead borrow is the wrapped one, with its old clauses (same content, not visible,
    same subject class, the hiding folds kept, `EnvWrite.insertDW_back`); one off the written
    path is the old one; one crossed strictly above the wrap keeps its clauses by the crossing
    fact (read at `Γ^Ω` and at its kill, `BC.Ctx.Le.kill_self`). -/
theorem Env.FrozenKillStepsPreWrap.deadWrapX_m419I {Δ : TyVarCtx} {Γ : BC.LftCtx}
    {Ω Ω' : Env} {π : Path} {n d : Value} (hfks : Env.FrozenKillStepsPreWrap D Δ Γ Ω)
    (hdw : Value.ActLeaf_m452I D Δ (Env.hctx Γ Ω) d n) (hrπ : EnvRead Ω π n)
    (hwπ : EnvWrite Ω π d Ω')
    (hnvπ : ¬ Ω.VisiblePath π) (hcur : ¬ Ω.OutsideCurFrame π)
    (hX : Env.CrossFactW_m419I D Δ Γ Ω Ω' π) (hh : Ω'.hidden = Ω.hidden)
    (ha : Ω'.anchors = Ω.anchors) : Env.FrozenKillStepsPreWrap D Δ Γ Ω' := by
  have hu : Ω'.upConstraints = Ω.upConstraints := by
    obtain ⟨-, -, rfl⟩ := hwπ
    rfl
  have hW : Env.hctx Γ Ω' = Env.hctx Γ Ω :=
    Env.hctx_congr (fun a => by rw [hh]) (fun q => by rw [ha]) hu
  obtain ⟨hlen, hP', hch⟩ := Call.wrapAt_envFacts (Γ := Γ) hwπ hh ha
  rintro q ℓ α₀ α τ_p_0 τ_p w ⟨hx, hnv, hcond, hfold⟩
  rw [hW]
  rcases EnvWrite.insertActLeaf_back_m458B hdw hrπ hwπ hx with ⟨T, T', w₁, rfl, -, hx₀, hIFH, htr⟩ |
    ⟨hnb, w₀, hold, rfl | ⟨P₂, hπq, -⟩⟩
  · have hnv₀ : ¬ Ω.VisiblePath (π ++ T') := by
      rintro ⟨x, v, hv, hvis⟩
      apply hnvπ
      refine ⟨x, v, hv, ?_⟩
      obtain ⟨hl, hrd⟩ := hrπ
      have hl' : Ω.lookup π.pos = some v := by
        change Ω.bindings[π.pos]? = _ at hv
        simp [Env.lookup, hv]
      obtain rfl := Option.some.inj (hl'.symm.trans hl)
      change v.VisibleAlong (π.projs ++ T') at hvis
      exact ((Read.visibleAlong_append hrd _).mp hvis).1
    obtain ⟨h₁, h₂⟩ := hfks _ ℓ α₀ α τ_p_0 τ_p w₁ ⟨hx₀, hnv₀,
      Env.wrapAt_subject hh hP' hlen rfl hcond,
      fun hi => hfold (Env.InsideFoldedHidingChain.transport (fun η hη => (hch α₀) ▸ hη)
        hIFH hi)⟩
    exact ⟨fun hα => (htr none τ_p).1 (h₁ hα), fun hα => (htr (some α₀) τ_p).2 (h₂ hα)⟩
  · have hpk := Env.posKept_of_write hwπ q hnb
    exact hfks q ℓ α₀ α τ_p_0 τ_p w ⟨hold, hpk.1 hnv, Env.wrapAt_subject hh hP' hlen rfl hcond,
      fun hi => hfold (Env.InsideFoldedHidingChain.transport (fun η hη => (hch α₀) ▸ hη)
        hpk.2.1 hi)⟩
  · /- the crossed branch: the crossing fact -/
    have hpk := Env.posKept_of_write hwπ q fun e' T heq => by
      have h₁ := congrArg (fun p : Path => p.projs.length) heq
      rw [hπq] at h₁
      simp only [Path.append_projs, List.length_append, List.length_cons] at h₁
      omega
    have hpos : q.pos = π.pos := (congrArg Path.pos hπq).symm
    have hfold₀ : ¬ Ω.InsideFoldedHidingChain q α₀ := fun hi => hfold
      (Env.InsideFoldedHidingChain.transport (fun η hη => (hch α₀) ▸ hη) hpk.2.1 hi)
    have hcond₀ := Env.wrapAt_subject (q' := q) hh hP' hlen rfl hcond
    obtain ⟨h₁, h₂⟩ := hfks q ℓ α₀ α τ_p_0 τ_p w₀ ⟨hold, hpk.1 hnv, hcond₀, hfold₀⟩
    rcases hcond₀ with hu | ⟨hout, -⟩
    · obtain ⟨hh₀, hp₀⟩ := Finset.mem_sdiff.mp hu
      have hX' := hX q (.deref :: P₂) ℓ α₀ α τ_p_0 τ_p w₀ w hπq (List.cons_ne_nil _ _) hold hx
        (.inl ⟨List.mem_toFinset.mp hh₀, hp₀, hfold₀⟩)
      exact ⟨fun hα => hX' _ (BC.Ctx.Le.refl _) (h₁ hα),
        fun hα => hX' _ (BC.Ctx.Le.kill_self _ _) (h₂ hα)⟩
    · exact absurd (by unfold Env.OutsideCurFrame at hout ⊢; rwa [hpos] at hout) hcur

/-- **`outer_revealed_covered` across an AWc step** (round m423B, m419I's `awc_m419I`): a
    current-frame update keeping the hidden lifetimes and `Env.hctx`
    (`Env.OuterRevealedCovered.envWrite_of_lt_hctx`); the hard-free conjunct is not needed. -/
theorem Env.OuterRevealedCovered.awc_m419I {Δ : TyVarCtx} {Γ : BC.LftCtx} {Ω Ω' : Env}
    {i : Nat} {root out : Value} (h : Env.OuterRevealedCovered D Δ Γ Ω)
    (hl : Ω.lookup i = some root)
    (hi : i < Ω.curFrame.bindings.length) (hE : Ω' = Ω.update i out)
    (hh : Ω'.hidden = Ω.hidden) (ha : Ω'.anchors = Ω.anchors) :
    Env.OuterRevealedCovered D Δ Γ Ω' := by
  subst hE
  have hW : Env.hctx Γ (Ω.update i out) = Env.hctx Γ Ω :=
    Env.hctx_congr (fun a => by rw [hh]) fun q => by rw [ha]
  exact h.envWrite_of_lt_hctx (π := ⟨i, []⟩) (.base hl (.base rfl rfl) rfl) hi
    (fun a => by rw [hh]) hW

/-- **ActC is a `Reorg-Subtype`** (the proof of `Env.ExitWrapDRStepAct.reorg`, verbatim: it never
    read the hard-free conjunct). -/
theorem Env.ExitWrapDRStepActC_m419I.reorg {Δ : TyVarCtx} {Γ : BC.LftCtx}
    {Ω Ω' : Env} (hwf : Env.WellFormedAndLive D Δ Γ Ω) (hhw : Env.HiddenWf Γ Ω)
    (hacyc : Ω.BorrowDepAcyclic) (hcc : Ω.ClosedCycles)
    (h : Env.ExitWrapDRStepActC_m419I D Δ Γ Ω Ω') :
    Reorg D Δ Γ Ω Γ Ω' ∧ Env.WellFormedAndLive D Δ Γ Ω' ∧ Ω'.BorrowDepAcyclic ∧
      Ω'.ClosedCycles ∧ Ω'.toBC = Ω.toBC ∧
      RetargetedBindings D Δ Γ Ω Ω.loanSet Ω.bindings Ω'.bindings ∧
      Ω'.hidden = Ω.hidden ∧ Ω'.anchors = Ω.anchors := by
  obtain ⟨i, x, root, out, Q, u, c, c', τ_s, P, n, d, hget, hQ, hrK, hwK, hs, hc, hwfK, hP, hrc,
    hdw, hwP, hleaf, hbwf, hbal, hre, -, -, -, rfl⟩ := h
  obtain ⟨hrAll, hwAll, -, -, -⟩ := Env.ActNormStep.readWrite hrK hwK hs hc hrc hwP
  have hD : D.WellFormed := hwf.declsWf
  set Γh := Env.hctx Γ Ω
  set ΑK := Value.alphaAt Γh ∅ root Q
  have hmem : (BC.Binder.named x, root) ∈ Ω.bindings := List.mem_of_getElem? hget
  have hl : Ω.lookup i = some root := by simp [Env.lookup, hget]
  have hrootRead : EnvRead Ω ⟨i, []⟩ root := .base hl (.base rfl rfl)
  have hwfRoot := hwf.bindingsWf _ hmem
  have halRoot : root.AllValidLifetimes Γh := hwf.allLive_read_hctx hrootRead
  have hHL : root.HiddenLive Γh := fun η hη =>
    (Env.hctx_live_mem_iff Γ Ω η).mpr (.inr (hrootRead.hidden_subset η hη))
  have hrf : EnvRead Ω ⟨i, Q ++ [.loan]⟩ c :=
    EnvRead.append (EnvRead.base (π := ⟨i, Q⟩) hl hrK) (Read.cons_iff.mpr ⟨c, hc, .base rfl rfl⟩)
  have hHLf : c.HiddenLive Γh := fun η hη =>
    (Env.hctx_live_mem_iff Γ Ω η).mpr (.inr (hrf.hidden_subset η hη))
  have hwff : c.WellFormed D Δ Γh ΑK := Value.actStored_wellFormed hs hc hwfK
  /- round m507A: the leaf subtyping at `Ω.loanSet` (round m109C's at-loan-set congruences) -/
  have hsubf : Subtype D Δ Γh ΑK Ω.loanSet c c' :=
    Subtype.write_spine_at_m109C hD P hP (fun h => by cases h) hwff hrc hwP hrf.loanSet_subset hleaf
  have hwff' : c'.WellFormed D Δ Γh ΑK :=
    hwP.wellFormed_strict hwff (hwff.subtype (hHL := hHLf) hD hsubf) hbwf
  have hwfK' : (u.actSet c').WellFormed D Δ Γh ΑK := Value.WellFormed.actSet hs hwfK hwff' hre
  have hto : (u.actSet c').toBC = u.toBC := Value.actStored_toBC hs c'
  have hs' : Subtype D Δ Γh ∅ Ω.loanSet root out :=
    Subtype.congr_of_toBC_eq_at_m109C hD Q hQ hrK hwK hto hwfRoot.to_allowDead
      hrootRead.loanSet_subset (Subtype.actSet hs hc hwfK hsubf hre)
  have hwfOut := hwK.wellFormed_strict hwfRoot (hwfRoot.subtype (hHL := hHL) hD hs') hwfK'
  have halOut := halRoot.write hwAll hbal
  have hrnE : EnvRead Ω ⟨i, Q ++ .loan :: P⟩ n := .base hl hrAll
  have hmbn : n.MutBorrowLinked D Δ Γh Ω := hwf.mutBorrowLinked_hctx_of_envRead hrnE
  have hsbn : n.SharedBorrowLinked D Δ Γh Ω := hwf.sharedBorrowLinked_hctx_of_envRead hrnE
  have hmbOut : out.MutBorrowLinked D Δ Γh Ω :=
    hwAll.mutBorrowLinked (hwf.mutBorrowLinked_hctx_of_envRead hrootRead) fun hr => by
      rcases hdw.1.borrows hr with ⟨hne, -⟩ | ⟨R, hR⟩ | ⟨R, ℓ', α₀', α', τ_p_0', τ_p', w, w', he, hR⟩
      · exact (hne _ _ _ _ _ _ rfl).elim
      · exact hmbn hR
      · cases he
        exact hmbn hR
  have hsbOut : out.SharedBorrowLinked D Δ Γh Ω :=
    hwAll.sharedBorrowLinked (hwf.sharedBorrowLinked_hctx_of_envRead hrootRead) fun hr => by
      rcases hdw.1.borrows hr with ⟨-, hne⟩ | ⟨R, hR⟩ | ⟨R, ℓ', α₀', α', τ_p_0', τ_p', w, w', he, -⟩
      · exact (hne _ _ _ _ _ rfl).elim
      · exact hsbn hR
      · cases he
  have hbotA : PathElem.bot ∉ Q ++ .loan :: P := by
    simp only [List.mem_append, List.mem_cons, reduceCtorEq, false_or, not_or]
    exact ⟨hQ.bot_not_mem, (Value.LoanSpineAlong.foldedSpine P hP).bot_not_mem⟩
  have hb := RetargetedBindings.updateNamed hwf hget rfl hs' halOut hwfOut hmbOut hsbOut
    (hwAll.acKept hrAll hbotA hdw.1.acKept)
  have hwf' := hb.wellFormedAndLive_of_hidden_eq hD (hwf.mono_allowDead)
  have hvv := Env.VariantsValid.update_of_hiddenWf_m637 hwf'.allLive hhw hget hb.hidden_eq
    (hwK.toBC_congr hrK hto)
  exact ⟨Reorg.single (DirectReorg.subtype rfl (hb.envSubtype (Env.frames_update _ _ _).symm)
      hwf'.allLive hvv),
    hwf', hb.borrowDepAcyclic hD hwf.toWellFormed hwf'.toWellFormed hacyc,
    hcc.update_subtype hl hs', Env.toBC_update_of_toBC hl (hwK.toBC_congr hrK hto),
    hb, hb.hidden_eq, hb.anchors_eq⟩

/-- **The carry of an AWc step** (`Env.PostWalkCarry`; round m332A, A2 of
    `reports/bc3-wI-m323.md`; round m423B, m419I's carry): the `Reorg` and the structural
    invariants by `Env.ExitWrapDRStepActC_m419I.reorg`; the FKS-free part of `sim_inv` by
    `Env.RetargetFacts.updateAny` (`outer_revealed_covered` by the current-frame transport
    `Env.OuterRevealedCovered.awc_m419I`); the pre-wrap FKS v1 by
    `Env.FrozenKillStepsPreWrap.deadWrapX_m419I`; the BC view, the outer frames and the variable
    payloads by `Env.exitWrapDR_writeAt`; the pin premises by `Env.EndPinPremises.containerWrite`.
    -/
theorem Env.PostWalkStepAWc_m419I.carry {Δ : TyVarCtx} {Γ : BC.LftCtx} {Ω Ω' : Env}
    (hinv : Env.SimInvariantCore D Δ Γ Ω) (hfks : Env.FrozenKillStepsPreWrap D Δ Γ Ω)
    (h : Env.PostWalkStepAWc_m419I D Δ Γ Ω Ω') : Env.PostWalkCarry D Δ Γ Ω Ω' := by
  have hwf : Env.WellFormedAndLive D Δ Γ Ω := by
    simpa only [Env.consAnonList_nil] using hinv.core.wellFormedAndLive
  obtain ⟨hr, -, -, -, hto, hb, hh, ha⟩ :=
    h.1.reorg hwf hinv.hiddenWf hinv.borrowDepAcyclic hinv.closedCycles
  obtain ⟨hstep, π, n₀, d₀, hrπ, hwπ, hdw₀, -, hnvπ, hcurπ, hXπ, -⟩ := h
  have hfks' := hfks.deadWrapX_m419I hdw₀ hrπ hwπ hnvπ hcurπ hXπ hh ha
  obtain ⟨i, x, root, out, Q, u, c, c', τ_s, P, n, d, hget, hQ, hrK, hwK, hs, hc, -, hP,
    hrM, hdw, hwP, -, -, -, -, -, -, hi, rfl⟩ := hstep
  obtain ⟨hrAll, hwAll, hru, hwu, -⟩ := Env.ActNormStep.readWrite hrK hwK hs hc hrM hwP
  have hl : Ω.lookup i = some root := by simp [Env.lookup, hget]
  obtain ⟨hctK, hctK'⟩ := Value.actStored_contentContainer hs c'
  obtain ⟨hto', hft, hvar⟩ := Env.actLeaf_writeAt_m458B hdw.1 hget hQ hrK hwK hctK hctK'
    (by simp) hc hwu (Value.actStored_write hs c') (Value.LoanSpineAlong.foldedSpine P hP) hrM
  have hKv : ∀ e, (u.actSet c').visibleChildAt e = none := fun e => by
    cases u with
    | activatedResBorrow => simp [Value.actSet, Value.visibleChildAt]
    | activatedResLoan => simp [Value.actSet, Value.visibleChildAt]
    | _ => simp [Value.actStored] at hs
  have hin' : out.initLfts = root.initLfts :=
    Write.initLfts_congr hwK hrK (by rw [Value.IsContentContainer.initLfts_eq hctK,
      Value.IsContentContainer.initLfts_eq hctK'])
  have horc : Env.OuterRevealedCovered D Δ Γ (Ω.update i out) :=
    hinv.outerRevealedCovered.awc_m419I hl hi rfl hh ha
  have hres : root.ResKept out := hwK.resKept_of fun r hr' => by
    obtain rfl := hr'.det hrK
    exact Write.resKept_actLeaf_m458B hdw.1 hwu hru
  have hcore : Env.SimInvariantCore D Δ Γ (Ω.update i out) :=
    (Env.RetargetFacts.updateAny hinv.hiddenWf hget hb hh hto' hin' hres horc
      (fun hle => absurd hle (Nat.not_le.mpr hi))).simInvariantCore hinv
  refine ⟨hr, hcore, hfks', hto, hh, ha, fun Γ₀ hv => ?_,
    fun hpre => hpre.containerWrite hget hrK hwK (Value.actStored_toBC hs c') hKv hh ha, hft⟩
  exact Env.VarPayloadsFrozen.of_envRead fun hx => by
    obtain ⟨ρ', hx'⟩ := hvar hx
    exact hv.envRead hx'

/-! ### The constructors (A1 of `reports/bc3-wI-m323.md`, C1 of `reports/bc3-wC-m327.md`) -/

/-- **An AWc step from the node's BC Dead-Right data** (round m332A; round m423B, m419I's
    `of_nodeCur`, WITHOUT the hard-free premise — crate KH): `Env.ExitWrapDRStepAct.of_node` (the
    exit pass's constructor, its proof replayed) at a CURRENT-frame binding with the crossing fact
    at the wrapped node's position (for the written state), returning the AWc step (the dead-wrap
    write's position is the node's, not visible: it lies in an activated node's content). -/
theorem Env.ExitWrapDRStepActC_m419I.of_nodeCur {Δ : TyVarCtx} {Γ : BC.LftCtx} {Ω : Env}
    (hwf : Env.WellFormedAndLive D Δ Γ Ω) (hhw : Env.HiddenWf Γ Ω) {i : Nat} {x : String}
    {root : Value} {Q : PathElems} {u c : Value} {τ_s : BC.Ty} {P : PathElems} {ℓ : LoanId}
    {α₀ : Lifetime} {α : Option Lifetime} {τ_p_0 τ_p : BC.Ty} {w : Value} {β : Option Lifetime}
    {τ'_p τ'_c : BC.Ty}
    (hget : Ω.bindings[i]? = some (.named x, root)) (hcur : i < Ω.curFrame.bindings.length)
    (hQ : root.FoldedSpineAlong Q)
    (hrK : Read root Q u) (hArb : ∃ (a : Option Lifetime) (τ_p₁ : BC.Ty) (β₁ : Option Lifetime)
      (τ_f : BC.Ty) (c₀ : Value), u = .activatedResBorrow a τ_p₁ β₁ τ_f c₀)
    (hs : u.actStored = some τ_s) (hc : u.childAt .loan = some c)
    (hwfK : u.WellFormed D Δ (Env.hctx Γ Ω) (Value.alphaAt (Env.hctx Γ Ω) ∅ root Q))
    (hcwf : c.WellFormed D Δ (Env.hctx Γ Ω) (Value.alphaAt (Env.hctx Γ Ω) ∅ root Q))
    (hP : c.LoanSpineAlong false P) (hrM : Read c P (.mutBorrow ℓ α₀ α τ_p_0 τ_p w))
    {Α' : BC.LftSet} (hfB : BC.Forgettable D Δ.toBC (Env.hctx Γ Ω) Α' false
      (Value.mutBorrow ℓ α₀ α τ_p_0 τ_p w).toBC)
    (hd : BC.LftDead (Env.hctx Γ Ω) β)
    (hcomp : BC.Compat D (Value.mutBorrow ℓ α₀ α τ_p_0 τ_p w).toBC (.mutBorrow β τ'_p τ'_c))
    (hwT : (BC.Ty.mutBorrow β τ'_p τ'_c).WellFormed D Δ.toBC)
    (hvT : (BC.Ty.mutBorrow β τ'_p τ'_c).ValidLifetimes (Env.hctx Γ Ω))
    (hre : ∀ c', Write c P
        (.deadMutBorrow β τ'_p τ'_p τ'_c τ'_c (some (.mutBorrow ℓ α₀ α τ_p_0 τ_p w))) c' →
      BC.Subtype D Δ.toBC (Env.hctx Γ Ω) (Value.alphaAt (Env.hctx Γ Ω) ∅ root Q) c'.toBC τ_s)
    (hX : ∀ c' out, Write c P
        (.deadMutBorrow β τ'_p τ'_p τ'_c τ'_c (some (.mutBorrow ℓ α₀ α τ_p_0 τ_p w))) c' →
      Write root Q (u.actSet c') out →
      Env.CrossFactW_m419I D Δ Γ Ω (Ω.update i out) ⟨i, Q ++ .loan :: P⟩) :
    ∃ out, Env.PostWalkStepAWc_m419I D Δ Γ Ω (Ω.update i out) := by
  have hD : D.WellFormed := hwf.declsWf
  have hmem : (BC.Binder.named x, root) ∈ Ω.bindings := List.mem_of_getElem? hget
  have hl : Ω.lookup i = some root := by simp [Env.lookup, hget]
  obtain ⟨c', hwP⟩ := read_write_exists hrM
    (.deadMutBorrow β τ'_p τ'_p τ'_c τ'_c (some (.mutBorrow ℓ α₀ α τ_p_0 τ_p w)))
  obtain ⟨out, hwK⟩ := read_write_exists hrK (u.actSet c')
  obtain ⟨hrAll, hwAll, -, -, -⟩ := Env.ActNormStep.readWrite hrK hwK hs hc hrM hwP
  have hPf := Value.LoanSpineAlong.foldedSpine P hP
  have hnwf := Value.WellFormed.read_at_spine hrM hcwf hPf
  have halN : (Value.mutBorrow ℓ α₀ α τ_p_0 τ_p w).AllValidLifetimes (Env.hctx Γ Ω) :=
    (hwf.allLive_read_hctx (EnvRead.base (π := ⟨i, []⟩) hl (.base rfl rfl))).read hrAll
  have hrw : Read root (Q ++ .loan :: P ++ [.deref]) w := by
    have h := hrAll.append (Read.cons_iff.mpr ⟨w, rfl, .base rfl rfl⟩ :
      Read (.mutBorrow ℓ α₀ α τ_p_0 τ_p w) [.deref] w)
    simpa using h
  have hEw : EnvRead Ω ⟨i, Q ++ .loan :: P ++ [.deref]⟩ w := .base hl hrw
  have halw : w.AllValidLifetimes (Env.hctx Γ Ω) :=
    (hwf.allLive_read_hctx (EnvRead.base (π := ⟨i, []⟩) hl (.base rfl rfl))).read hrw
  have hHLw : w.HiddenLive (Env.hctx Γ Ω) := fun η hη =>
    (Env.hctx_live_mem_iff Γ Ω η).mpr (.inr (hEw.hidden_subset η hη))
  have hbot : PathElem.bot ∉ Q ++ .loan :: P ++ [.deref] := by
    simp only [List.mem_append, List.mem_cons, reduceCtorEq, false_or, not_or, List.not_mem_nil,
      or_false]
    exact ⟨hQ.bot_not_mem, hPf.bot_not_mem⟩
  have hancw : w.AnchorsDead (Env.hctx Γ Ω) := Read.anchorsDead_of_binding hhw hmem hrw hbot
  have hforg := Forgettable.mutBorrow_of_bc
    (Α := Value.alphaAt (Env.hctx Γ Ω) (Value.alphaAt (Env.hctx Γ Ω) ∅ root Q) c P) hD
    (hnwf.weak hD).toBCWF hfB hnwf.2.2.2.1 halw hHLw hancw
  obtain ⟨hpc, hwp, hwc, -⟩ := BC.Ty.WellFormed.mutBorrow_iff.mp hwT
  obtain ⟨hβv, hτ'pv, hτ'cv⟩ := BC.Ty.ValidLifetimes_mutBorrow.mp hvT
  have hcompT : CompatType D (.mutBorrow ℓ α₀ α τ_p_0 τ_p w) (.mutBorrow β τ'_p τ'_c) := hcomp
  have hxwf : (Value.deadMutBorrow β τ'_p τ'_p τ'_c τ'_c
      (some (.mutBorrow ℓ α₀ α τ_p_0 τ_p w))).WellFormed D Δ (Env.hctx Γ Ω)
      (Value.alphaAt (Env.hctx Γ Ω) (Value.alphaAt (Env.hctx Γ Ω) ∅ root Q) c P) := by
    unfold Value.WellFormed
    exact ⟨hpc, hd, hwp, hwc, .reflOld rfl, .refl, hwc, hforg, hcompT, hnwf⟩
  have hnv : ¬ Ω.VisiblePath ⟨i, Q ++ .loan :: P⟩ := fun ⟨x', v', hv', hvis⟩ => by
    change Ω.bindings[i]? = _ at hv'
    rw [hget] at hv'
    obtain ⟨-, rfl⟩ := Prod.mk.inj (Option.some.inj hv')
    change root.VisibleAlong (Q ++ .loan :: P) at hvis
    have hu := ((Read.visibleAlong_append hrK _).mp hvis).2
    cases u with
    | activatedResBorrow => simp [Value.VisibleAlong] at hu
    | activatedResLoan => simp [Value.VisibleAlong] at hu
    | _ => simp [Value.actStored] at hs
  have hstep : Env.ExitWrapDRStepActC_m419I D Δ Γ Ω (Ω.update i out) :=
    ⟨i, x, root, out, Q, u, c, c', τ_s, P, _, _, hget, hQ, hrK, hwK, hs, hc, hwfK, hP,
      hrM, .dw (.inl ⟨β, τ'_p, τ'_c, rfl⟩), hwP,
      .mutBorrowDeadRight rfl hd (.refl rfl) hforg hpc hcompT, hxwf,
      ⟨BC.LftValidV_ofOpt.mp (by simpa only [BC.LftVar.monadLift_eq_ofOpt] using hβv), hτ'pv,
        hτ'pv, hτ'cv, hτ'cv, halN⟩, hre c' hwP, fun h => absurd h (Nat.not_le.mpr hcur),
      ⟨[], ℓ, α₀, α, τ_p_0, τ_p, w, .base rfl rfl, by simp, Value.NoVmlAlong.nil⟩,
      hcur, rfl⟩
  have hcw : ¬ Ω.OutsideCurFrame ⟨i, Q ++ .loan :: P⟩ := Nat.not_le.mpr hcur
  /- round m456A (item (a)): the wrap lies on a loan spine of an activated reserved borrow -/
  have harb : Env.AWcArb_m456A Ω ⟨i, Q ++ .loan :: P⟩ := by
    obtain ⟨a, τ_p₁, β₁, τ_f, c₀, rfl⟩ := hArb
    simp only [Value.childAt, Option.some.injEq] at hc
    subst hc
    exact ⟨Q, P, a, τ_p₁, β₁, τ_f, c₀, rfl, .base hl hrK, hP⟩
  exact ⟨out, hstep, ⟨i, Q ++ .loan :: P⟩, _, _, .base hl hrAll, .base hl hwAll rfl,
    .dw (.inl ⟨β, τ'_p, τ'_c, rfl⟩), by simp [Value.childAt], hnv, hcw, hX c' out hwP hwK, harb⟩

/-- **The AWc step at the first Dead-Right crossing** (A1 of `reports/bc3-wI-m323.md`, m323I's
    `of_arbCrossing_m323I`, proved there in scratch, ported; the ARB twin of
    `Env.ExitWrapDRStepAct.of_arlCrossing`): `u = ARB(a, τ_p₁, β, τ_f, c)` at a folded spine of a
    current-frame named binding, its stored typing in trans-free form (`hsub`, from `u`'s
    well-formedness), and a Dead-Right crossing `hdr` of the structural path `R₀ ++ [.deref]` of
    `c` (the subject `M` at `R₀` itself included). The FIRST crossing (`first_wdr`, a prefix `P₁`
    of `R₀`) is rewritten into `DMB(β', τ'_p, τ'_p, τ'_c, τ'_c, some C)`, the re-check rebuilt
    above it with a reflexive leaf; (CF) moves from `M`'s position to the crossing
    (`Env.CrossNonSubj_m230I.prefix_m243A`). -/
theorem Env.ExitWrapDRStepActC_m419I.of_arbCrossing {Δ : TyVarCtx}
    {Γ : BC.LftCtx} {Ω : Env} (hwf : Env.WellFormedAndLive D Δ Γ Ω) (hhw : Env.HiddenWf Γ Ω)
    {i : Nat} {x : String} {root : Value} {Q : PathElems} {a : Option Lifetime} {τ_p₁ : BC.Ty}
    {β : Option Lifetime} {τ_f : BC.Ty} {c : Value} {R₀ : PathElems}
    (hget : Ω.bindings[i]? = some (.named x, root)) (hcur : i < Ω.curFrame.bindings.length)
    (hQ : root.FoldedSpineAlong Q)
    (hrK : Read root Q (.activatedResBorrow a τ_p₁ β τ_f c)) (hR : c.StructAlong (R₀ ++ [.deref]))
    (hsub : BC.SubtypeTF D Δ.toBC (Env.hctx Γ Ω) (Value.alphaAt (Env.hctx Γ Ω) ∅ root Q) c.toBC
      (.mutBorrow β τ_f τ_p₁))
    (hdr : BC.SubtypeTF.DeadRightAlong D Δ.toBC (Env.hctx Γ Ω)
      (Value.alphaAt (Env.hctx Γ Ω) ∅ root Q) c.toBC (.mutBorrow β τ_f τ_p₁)
      (PathElems.toBCS (R₀ ++ [.deref])))
    (hcf : Env.CrossNonSubj_m230I Γ Ω ⟨i, Q ++ .loan :: R₀⟩) :
    ∃ out, Env.PostWalkStepAWc_m419I D Δ Γ Ω (Ω.update i out) := by
  have hD : D.WellFormed := hwf.declsWf
  have hmem : (BC.Binder.named x, root) ∈ Ω.bindings := List.mem_of_getElem? hget
  have hl : Ω.lookup i = some root := by simp [Env.lookup, hget]
  have hwfK := Value.WellFormed.read_at_spine hrK (hwf.bindingsWf _ hmem) hQ
  have hwfK₀ := hwfK
  obtain ⟨hbw, hwfc, -⟩ := hwfK₀
  have hwfcB : c.toBC.WellFormed D Δ.toBC := (hwfc.weak hD).toBCWF
  obtain ⟨hpf, hwp, hwf', -, hβc⟩ := BC.Ty.WellFormed.resBorrow_iff.mp hbw
  have hwT : (BC.Ty.mutBorrow β τ_f τ_p₁).WellFormed D Δ.toBC :=
    BC.Ty.WellFormed.mutBorrow_iff.mpr ⟨hpf.symm, hwf', hwp, hβc⟩
  have halK : (Value.activatedResBorrow a τ_p₁ β τ_f c).AllValidLifetimes (Env.hctx Γ Ω) :=
    (hwf.allLive_read_hctx (EnvRead.base (π := ⟨i, []⟩) hl (.base rfl rfl))).read hrK
  obtain ⟨-, hβv, -, hpv, hfv⟩ := halK
  have hvT : (BC.Ty.mutBorrow β τ_f τ_p₁).ValidLifetimes (Env.hctx Γ Ω) :=
    BC.Ty.ValidLifetimes_mutBorrow.mpr
      ⟨by simpa only [BC.LftVar.monadLift_eq_ofOpt] using BC.LftValidV_ofOpt.mpr hβv, hfv, hpv⟩
  obtain ⟨Q₁, Q₂, α', β', τ_p, τ_c, τ'_p, τ'_c, hQe, hσ₁, hτ₁, hodr, hfB, hcomp, hreb⟩ :=
    BC.SubtypeTF.DeadRightAlong.first_wdr hwfcB hsub hdr
  obtain ⟨P₁, P₂, ℓ, α₀, α, τ_p_0, τ_p', w, hPe, hPQ, hrC⟩ := hR.mutBorrow_of_toBC_wdr hQe hσ₁
  subst hPQ
  have hP₁ : c.StructAlong P₁ := Value.StructAlong.prefix_wdr (hPe ▸ hR) hrC
  have hCto : (Value.mutBorrow ℓ α₀ α τ_p_0 τ_p' w).toBC = .mutBorrow α' τ_p τ_c :=
    (Read.structAt_toBC hrC hP₁).det hσ₁
  have hcP : c.LoanSpineAlong false P₁ := Value.StructAlong.loanSpine P₁ hP₁
  have hre : ∀ c', Write c P₁ (.deadMutBorrow β' τ'_p τ'_p τ'_c τ'_c
      (some (.mutBorrow ℓ α₀ α τ_p_0 τ_p' w))) c' →
      BC.Subtype D Δ.toBC (Env.hctx Γ Ω) (Value.alphaAt (Env.hctx Γ Ω) ∅ root Q) c'.toBC
        (.mutBorrow β τ_f τ_p₁) := by
    intro c'' hw
    have hrep := Write.toBC_replaceAt_struct P₁ hP₁ hrC hw
    rw [hCto] at hrep
    exact (hreb _ _ hrep (.refl (by simp [Value.toBC]))).toSubtype
  /- (CF) at the crossing: `P₁` is a prefix of `R₀` -/
  obtain ⟨T, hT⟩ : ∃ T, R₀ = P₁ ++ T := by
    rcases List.append_eq_append_iff.mp hPe with ⟨a', h1, h2⟩ | ⟨c', h1, -⟩
    · refine ⟨[], ?_⟩
      have ha : a' = [] := by
        cases a' with
        | nil => rfl
        | cons y ys => simp at h2
      subst ha
      simp [h1]
    · exact ⟨c', h1⟩
  have hcf₁ : Env.CrossNonSubj_m230I Γ Ω ⟨i, Q ++ .loan :: P₁⟩ :=
    hcf.prefix_m243A (S := T) (by rw [hT]; simp)
  exact Env.ExitWrapDRStepActC_m419I.of_nodeCur hwf hhw hget hcur hQ hrK ⟨_, _, _, _, _, rfl⟩ rfl rfl hwfK
    (by simpa only [Value.alphaAt] using hwfc) hcP hrC (hCto ▸ hfB) hodr.1 (hCto ▸ hcomp)
    (hτ₁.wellFormed hwT) (hτ₁.allValid_wvs hvT) hre fun _ _ _ _ => .of_cf hcf₁

/-- **The AWc step at a `⊥` image** (C1 of `reports/bc3-wC-m327.md`, m327C's
    `of_arbBot_m327C`, proved there in scratch, ported): `u = ARB(a, τ_p₁, β, τ_f, c)` at a folded
    spine of a current-frame named binding, `M` at a structural path `R₀` of `c`, the stored typing
    reaching `M`'s position structurally with image `⊥ τ_b` (the leaf data `hfB`, `hcb`, `hwb`
    and the rebuild `hreb`: outcome 1 of `SubtypeTF.structPath_inv`, the leaf inverted), (CF) at
    `M`'s position. `M` becomes `DMB(∅, ⊥τ_p, ⊥τ_p, ⊥τ_p, ⊥τ_p, some M)`; the re-check is rebuilt
    with the leaf by Subtype-Bot. Reaches TC3-ARB(a)-BOT, outside the Dead-Right route. -/
theorem Env.ExitWrapDRStepActC_m419I.of_arbBot {Δ : TyVarCtx}
    {Γ : BC.LftCtx} {Ω : Env} (hwf : Env.WellFormedAndLive D Δ Γ Ω) (hhw : Env.HiddenWf Γ Ω)
    {i : Nat} {x : String} {root : Value} {Q : PathElems} {a : Option Lifetime} {τ_p₁ : BC.Ty}
    {β : Option Lifetime} {τ_f : BC.Ty} {c : Value} {R₀ : PathElems} {ℓ : LoanId}
    {α₀ : Lifetime} {α : Option Lifetime} {τ_p_0 τ_p : BC.Ty} {w : Value} {τ_b : BC.Ty}
    (hget : Ω.bindings[i]? = some (.named x, root)) (hcur : i < Ω.curFrame.bindings.length)
    (hQ : root.FoldedSpineAlong Q)
    (hrK : Read root Q (.activatedResBorrow a τ_p₁ β τ_f c)) (hR : c.StructAlong R₀)
    (hrM : Read c R₀ (.mutBorrow ℓ α₀ α τ_p_0 τ_p w))
    (hfB : BC.Forgettable D Δ.toBC (Env.hctx Γ Ω)
      (BC.Ty.alphaS (Env.hctx Γ Ω) (Value.alphaAt (Env.hctx Γ Ω) ∅ root Q) c.toBC
        (PathElems.toBCS R₀)) false (Value.mutBorrow ℓ α₀ α τ_p_0 τ_p w).toBC)
    (hcb : BC.Compat D τ_b (Value.mutBorrow ℓ α₀ α τ_p_0 τ_p w).toBC)
    (hwb : τ_b.WellFormed D Δ.toBC)
    (hreb : ∀ v σ', BC.Ty.ReplaceAt c.toBC (PathElems.toBCS R₀)
        (Value.mutBorrow ℓ α₀ α τ_p_0 τ_p w).toBC v σ' →
      BC.SubtypeTF D Δ.toBC (Env.hctx Γ Ω)
        (BC.Ty.alphaS (Env.hctx Γ Ω) (Value.alphaAt (Env.hctx Γ Ω) ∅ root Q) c.toBC
          (PathElems.toBCS R₀)) v (.bot τ_b) →
      BC.SubtypeTF D Δ.toBC (Env.hctx Γ Ω) (Value.alphaAt (Env.hctx Γ Ω) ∅ root Q) σ'
        (.mutBorrow β τ_f τ_p₁))
    (hcf : Env.CrossNonSubj_m230I Γ Ω ⟨i, Q ++ .loan :: R₀⟩) :
    ∃ out, Env.PostWalkStepAWc_m419I D Δ Γ Ω (Ω.update i out) := by
  have hmem : (BC.Binder.named x, root) ∈ Ω.bindings := List.mem_of_getElem? hget
  have hwfK := Value.WellFormed.read_at_spine hrK (hwf.bindingsWf _ hmem) hQ
  have hwfK₀ := hwfK
  obtain ⟨-, hwfc, -⟩ := hwfK₀
  have hcwf : c.WellFormed D Δ (Env.hctx Γ Ω) (Value.alphaAt (Env.hctx Γ Ω) ∅ root Q) := by
    simpa only [Value.alphaAt] using hwfc
  have hcP : c.LoanSpineAlong false R₀ := Value.StructAlong.loanSpine R₀ hR
  have hMwf := Value.WellFormed.read_at_spine hrM hcwf (Value.LoanSpineAlong.foldedSpine R₀ hcP)
  obtain ⟨-, hcw, -, -, hwτ⟩ := hMwf
  /- the new node's BC view `&∅ mut (⊥τ_p | ⊥τ_p)` -/
  have hcpb : BC.Compat D τ_p (.bot τ_p) := .symm (.bot rfl .refl)
  have hcomp : BC.Compat D (Value.mutBorrow ℓ α₀ α τ_p_0 τ_p w).toBC
      (.mutBorrow none (.bot τ_p) (.bot τ_p)) := by
    simp only [Value.toBC]
    exact .mutBorrow (α := α) (β := none) rfl rfl hcpb (.symm (.bot rfl (.symm hcw)))
  have hwT : (BC.Ty.mutBorrow none (.bot τ_p) (.bot τ_p)).WellFormed D Δ.toBC :=
    BC.Ty.WellFormed.mutBorrow_iff.mpr ⟨.refl, .bot rfl hwτ, .bot rfl hwτ,
      by simp [BC.LftVar.ClosedIn]⟩
  have hvT : (BC.Ty.mutBorrow none (.bot τ_p) (.bot τ_p)).ValidLifetimes (Env.hctx Γ Ω) := by
    simp [BC.Ty.ValidLifetimes, BC.Ty.allLifetimes, BC.LftValid, BC.LftVar.toFree?]
  have hre : ∀ c', Write c R₀
      (.deadMutBorrow none (.bot τ_p) (.bot τ_p) (.bot τ_p) (.bot τ_p)
        (some (.mutBorrow ℓ α₀ α τ_p_0 τ_p w))) c' →
      BC.Subtype D Δ.toBC (Env.hctx Γ Ω) (Value.alphaAt (Env.hctx Γ Ω) ∅ root Q) c'.toBC
        (.mutBorrow β τ_f τ_p₁) := by
    intro c' hw
    have hrep := Write.toBC_replaceAt_struct R₀ hR hrM hw
    refine (hreb _ _ hrep ?_).toSubtype
    simp only [Value.toBC]
    exact .bot rfl rfl (.mutBorrow (β := none) rfl .refl (.bot rfl)) (.trans hcb hcomp) hwb
  exact Env.ExitWrapDRStepActC_m419I.of_nodeCur hwf hhw hget hcur hQ hrK ⟨_, _, _, _, _, rfl⟩ rfl rfl hwfK hcwf hcP hrM
    hfB (.emptyDead rfl) hcomp hwT hvT hre fun _ _ _ _ => .of_cf hcf

/-! ### The new `Done` clause and the narrowed rest (A3–A4 of `reports/bc3-wI-m323.md`) -/

/-- Proof-only (round m332A; m323I's definition, unchanged): **the walkable ARB-direct part of
    (R)** — the live form at the subjects of (R) directly in the content of an activated reserved
    borrow (`Env.ArbDirectPath_m140D`) of the CURRENT frame. The new clause of the walk's `Done`
    (`Env.postPhaseWalk_walk`): the walk wraps a failing subject (an AW step) before it ends. -/
def Env.FksV2RArbCur_m323I (D : BC.DeclCtx) (Δ : TyVarCtx) (Γ : BC.LftCtx) (Ω : Env) : Prop :=
  ∀ (π_b : Path) (ℓ : LoanId) (α₀ : Lifetime) (α : Option Lifetime) (τ_p_0 τ_p : BC.Ty)
    (w : Value),
    EnvRead Ω π_b (.mutBorrow ℓ α₀ α τ_p_0 τ_p w) → ¬ Ω.VisiblePath π_b →
    α₀ ∈ Ω.hidden.toFinset \ Env.prot Γ Ω → ¬ Ω.InsideFoldedHidingChain π_b α₀ →
    π_b.pos < Ω.curFrame.bindings.length → Ω.ArbDirectPath_m140D π_b →
    HasType D Δ (Env.hctx Γ Ω) ∅ w τ_p

/-- Proof-only (round m332A; m323I's definition, unchanged): **the narrowed rest of (R)** — the
    subjects of `Env.FksV2RRest_m140D` OUTSIDE the current frame (both of m140D's shapes there:
    ARB-direct, or IFR below an activated reserved borrow). The conclusion of the row
    `Env.ProgressOpen.fksRRestOuter_m323I`, which replaces `fksRRest_m140D`. -/
def Env.FksV2RRestOuter_m323I (D : BC.DeclCtx) (Δ : TyVarCtx) (Γ : BC.LftCtx) (Ω : Env) : Prop :=
  ∀ (π_b : Path) (ℓ : LoanId) (α₀ : Lifetime) (α : Option Lifetime) (τ_p_0 τ_p : BC.Ty)
    (w : Value),
    EnvRead Ω π_b (.mutBorrow ℓ α₀ α τ_p_0 τ_p w) → ¬ Ω.VisiblePath π_b →
    α₀ ∈ Ω.hidden.toFinset \ Env.prot Γ Ω → ¬ Ω.InsideFoldedHidingChain π_b α₀ →
    Ω.RevealablePath π_b → ¬ Ω.InsideFoldedNotHiding π_b α₀ → Ω.OutsideCurFrame π_b →
    HasType D Δ (Env.hctx Γ Ω) ∅ w τ_p

/-- **The old rest gives the narrowed rest** (the narrowed row is strictly weaker): an outer
    subject is not a current-frame IFR one. -/
theorem Env.FksV2RRest_m140D.toOuter_m332A {Δ : TyVarCtx} {Γ : BC.LftCtx} {Ω : Env}
    (h : Env.FksV2RRest_m140D D Δ Γ Ω) : Env.FksV2RRestOuter_m323I D Δ Γ Ω := by
  intro π_b ℓ α₀ α τ_p_0 τ_p w hr hnv hα hch hrev hin hout
  refine h π_b ℓ α₀ α τ_p_0 τ_p w hr hnv hα hch hrev hin fun hc => ?_
  have hlt := hc.1
  unfold Env.OutsideCurFrame at hout
  omega

/-- The named bindings of a simulated environment have their sets of variants guarded
    (merge m637: from their well-formedness, `Value.WellFormed.variants_lt_length_ksb`). -/
theorem Env.SimInvariantCore.variantsGuarded_m637 {Δ : TyVarCtx} {Γ : BC.LftCtx} {Ω : Env}
    (hinv : Env.SimInvariantCore D Δ Γ Ω) :
    ∀ x root, (BC.Binder.named x, root) ∈ Ω.bindings → root.VariantsGuarded_m637 := by
  have hwf : Env.WellFormedAndLive D Δ Γ Ω := by
    simpa only [Env.consAnonList_nil] using hinv.core.wellFormedAndLive
  intro x root hm Q T n τs vs V hq
  exact ((hwf.bindingsWf _ hm).read_at hq hwf.declsWf).variants_lt_length_ksb

/-- **The rest of (R) from the new `Done` clause and the narrowed rest** (m323I, kernel-checked in
    scratch there, ported): a current-frame subject of the rest is ARB-direct
    (`Env.fksV2RRest_shape_m140D`). -/
theorem Env.FksV2RRest_m140D.of_arbCur_outer_m323I {Δ : TyVarCtx}
    {Γ : BC.LftCtx} {Ω : Env} (ha : Env.FksV2RArbCur_m323I D Δ Γ Ω)
    (ho : Env.FksV2RRestOuter_m323I D Δ Γ Ω)
    (hg : ∀ x root, (BC.Binder.named x, root) ∈ Ω.bindings → root.VariantsGuarded_m637) :
    Env.FksV2RRest_m140D D Δ Γ Ω := by
  intro π_b ℓ α₀ α τ_p_0 τ_p w hr hnv hα hch hrev hin hnw
  by_cases hout : Ω.OutsideCurFrame π_b
  · exact ho π_b ℓ α₀ α τ_p_0 τ_p w hr hnv hα hch hrev hin hout
  · rcases Env.fksV2RRest_shape_m140D hrev hnv hch hnw hg with h | ⟨ho', -⟩
    · refine ha π_b ℓ α₀ α τ_p_0 τ_p w hr hnv hα hch ?_ h
      unfold Env.OutsideCurFrame at hout
      omega
    · exact absurd ho' hout

/-- **`Env.WrapDone` from the walk's new `Done`, the narrowed rest and (O)** (m323I's assembly,
    ported). -/
theorem Env.WrapDone.of_RWA_m323I {Δ : TyVarCtx} {Γ : BC.LftCtx} {Ω : Env}
    (hd : Env.WrapDoneRW_m140D D Δ Γ Ω) (ha : Env.FksV2RArbCur_m323I D Δ Γ Ω)
    (ho : Env.FksV2RRestOuter_m323I D Δ Γ Ω) (hO : Env.FksV2O_m140D D Δ Γ Ω)
    (hg : ∀ x root, (BC.Binder.named x, root) ∈ Ω.bindings → root.VariantsGuarded_m637) :
    Env.WrapDone D Δ Γ Ω :=
  Env.WrapDone.of_RW_m140D hd (Env.FksV2RRest_m140D.of_arbCur_outer_m323I ha ho hg) hO

/-! ### The proved routes of the progress at a failing ARB-direct subject -/

/-- **Route (P)** (m323I cp. 7, at a failing current-frame ARB-direct subject `M` at
    `π_b = ⟨p, P₁ ++ .loan :: P₂⟩`): the content's path to `M` and below it is structural, the
    ARB's stored typing crosses it by Subtype-MutableBorrow-Dead-Right (`hdr`), (CF) at `M`. The
    folded spine of the ARB is its revealable path (`Value.RevealableAlong.foldedSpine_m140D`),
    its trans-free stored typing comes from its well-formedness. TC3-ARB(a) takes this route. -/
theorem Env.SimInvariantCore.arbRouteP_m332A {Δ : TyVarCtx} {Γ : BC.LftCtx} {Ω : Env}
    (hinv : Env.SimInvariantCore D Δ Γ Ω) {p : Nat} {x : String} {root : Value}
    {P₁ P₂ : PathElems} {a : Option Lifetime} {τ_p₁ : BC.Ty} {β : Option Lifetime}
    {τ_f : BC.Ty} {c : Value}
    (hget : Ω.bindings[p]? = some (.named x, root)) (hcur : p < Ω.curFrame.bindings.length)
    (hrev : root.RevealableAlong P₁) (hrK : Read root P₁ (.activatedResBorrow a τ_p₁ β τ_f c))
    (hR : c.StructAlong (P₂ ++ [.deref]))
    (hdr : BC.SubtypeTF.DeadRightAlong D Δ.toBC (Env.hctx Γ Ω)
      (Value.alphaAt (Env.hctx Γ Ω) ∅ root P₁) c.toBC (.mutBorrow β τ_f τ_p₁)
      (PathElems.toBCS (P₂ ++ [.deref])))
    (hcf : Env.CrossNonSubj_m230I Γ Ω ⟨p, P₁ ++ .loan :: P₂⟩) :
    ∃ Ω', Env.PostWalkStepAWc_m419I D Δ Γ Ω Ω' := by
  have hwf : Env.WellFormedAndLive D Δ Γ Ω := by
    simpa only [Env.consAnonList_nil] using hinv.core.wellFormedAndLive
  have hD : D.WellFormed := hwf.declsWf
  have hQ := Value.RevealableAlong.foldedSpine_m140D P₁ hrev
  have hmem : (BC.Binder.named x, root) ∈ Ω.bindings := List.mem_of_getElem? hget
  have hwfK := Value.WellFormed.read_at_spine hrK (hwf.bindingsWf _ hmem) hQ
  obtain ⟨-, hwfc, hty⟩ := hwfK
  have hsub : BC.SubtypeTF D Δ.toBC (Env.hctx Γ Ω) (Value.alphaAt (Env.hctx Γ Ω) ∅ root P₁)
      c.toBC (.mutBorrow β τ_f τ_p₁) :=
    BC.Subtype.toTransFree hD (hwfc.weak hD).toBCWF hty
  obtain ⟨out, h⟩ := Env.ExitWrapDRStepActC_m419I.of_arbCrossing hwf hinv.hiddenWf hget hcur hQ
    hrK hR hsub hdr hcf
  exact ⟨_, h⟩

/-- **Route (⊥)** (C1 of `reports/bc3-wC-m327.md`, at a failing current-frame ARB-direct subject
    `M` at `π_b = ⟨p, P₁ ++ .loan :: P₂⟩`): the content's path to `M` is structural, the stored
    typing relates `M` structurally to an image `⊥ τ_b` (the leaf data of outcome 1 of
    `SubtypeTF.structPath_inv`), (CF) at `M`. TC3-ARB(a)-BOT takes this route. -/
theorem Env.SimInvariantCore.arbRouteB_m332A {Δ : TyVarCtx} {Γ : BC.LftCtx} {Ω : Env}
    (hinv : Env.SimInvariantCore D Δ Γ Ω) {p : Nat} {x : String} {root : Value}
    {P₁ P₂ : PathElems} {a : Option Lifetime} {τ_p₁ : BC.Ty} {β : Option Lifetime}
    {τ_f : BC.Ty} {c : Value} {ℓ : LoanId} {α₀ : Lifetime} {α : Option Lifetime}
    {τ_p_0 τ_p : BC.Ty} {w : Value} {τ_b : BC.Ty}
    (hget : Ω.bindings[p]? = some (.named x, root)) (hcur : p < Ω.curFrame.bindings.length)
    (hrev : root.RevealableAlong P₁) (hrK : Read root P₁ (.activatedResBorrow a τ_p₁ β τ_f c))
    (hR : c.StructAlong P₂) (hrM : Read c P₂ (.mutBorrow ℓ α₀ α τ_p_0 τ_p w))
    (hfB : BC.Forgettable D Δ.toBC (Env.hctx Γ Ω)
      (BC.Ty.alphaS (Env.hctx Γ Ω) (Value.alphaAt (Env.hctx Γ Ω) ∅ root P₁) c.toBC
        (PathElems.toBCS P₂)) false (Value.mutBorrow ℓ α₀ α τ_p_0 τ_p w).toBC)
    (hcb : BC.Compat D τ_b (Value.mutBorrow ℓ α₀ α τ_p_0 τ_p w).toBC)
    (hwb : τ_b.WellFormed D Δ.toBC)
    (hreb : ∀ v σ', BC.Ty.ReplaceAt c.toBC (PathElems.toBCS P₂)
        (Value.mutBorrow ℓ α₀ α τ_p_0 τ_p w).toBC v σ' →
      BC.SubtypeTF D Δ.toBC (Env.hctx Γ Ω)
        (BC.Ty.alphaS (Env.hctx Γ Ω) (Value.alphaAt (Env.hctx Γ Ω) ∅ root P₁) c.toBC
          (PathElems.toBCS P₂)) v (.bot τ_b) →
      BC.SubtypeTF D Δ.toBC (Env.hctx Γ Ω) (Value.alphaAt (Env.hctx Γ Ω) ∅ root P₁) σ'
        (.mutBorrow β τ_f τ_p₁))
    (hcf : Env.CrossNonSubj_m230I Γ Ω ⟨p, P₁ ++ .loan :: P₂⟩) :
    ∃ Ω', Env.PostWalkStepAWc_m419I D Δ Γ Ω Ω' := by
  have hwf : Env.WellFormedAndLive D Δ Γ Ω := by
    simpa only [Env.consAnonList_nil] using hinv.core.wellFormedAndLive
  obtain ⟨out, h⟩ := Env.ExitWrapDRStepActC_m419I.of_arbBot hwf hinv.hiddenWf hget hcur
    (Value.RevealableAlong.foldedSpine_m140D P₁ hrev) hrK hR hrM hfB hcb hwb hreb hcf
  exact ⟨_, h⟩

end BorrowCheck.LLBCA

end
