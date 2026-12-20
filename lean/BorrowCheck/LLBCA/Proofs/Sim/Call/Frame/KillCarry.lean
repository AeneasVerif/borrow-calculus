module

public import BorrowCheck.LLBCA.Proofs.Sim.Call.Frame.CallerKillSteps
public import BorrowCheck.LLBCA.Proofs.Sim.Call.Frame.OuterFormsTouch
public import BorrowCheck.LLBCA.Proofs.Sim.Call.Frame.CallerKillStepsH
public import BorrowCheck.LLBCA.Proofs.Sim.Call.Frame.OutOffset
public import BorrowCheck.LLBCA.Proofs.Sim.Call.Frame.AnchCarry

@[expose] public section

/-! # The kill carry across a callee body (proof layer)

`reports/bc3-hcs-design-v17.md` R27.17 §1, R27.28 §3, R27.29 §2 ("H"). `Call.Env.KillCarry` carries,
from `Ω` in `Ξ` to `Ω'` in `Ξ'`, the obligations of the frames below a caller that a callee's
invariant drops: the caller kill-steps (header-free, `Env.KillStepsCarry`), the covers of
`outer_revealed_covered`, the frozen hidden initial lifetimes of `outer_frozen` and the outer-view
kill-steps of FKS v2.

**H (round 11):** the header-relative stored parts KC-1 had added (`stepsN`, `stepsVN`: the
`Env.CallerKillStepsN`/`Env.CallerKillStepsVN` clauses of the header-less borrows) are retired. No
consumer read them (the return reads the header-free `steps`, sourced at the call entry from
`sim_inv`'s `frozen_kill_steps`, `Env.SimInvariant.callerKillSteps_outer`). Their dead clause is the
FKS dead class, whose forms at a simulation state are `dead_forms_outer`'s form disjunct
(`Env.SimInvariant.fksDead_of`; the outer dead class is not empty, I1, `reports/bc3-w1-i1.md`). With
them go their residues (B1 R-HWRAP-LOST, B2 R-WRAP-LOST, B3 R-HDR-EXP's carry half, B5
`pinBelowHeader`, B6 `end_TODO`, B7 `mutBorrowCyclic_TODO`, R-PREP-CONV's carry half) and their
per-producer lemmas. -/

namespace BorrowCheck.LLBCA.Call

/-- Proof-only: **the carry of KC-0**: the caller kill-steps (`Env.KillStepsCarry`), the covers of
    `outer_revealed_covered` (`Env.RevealCarry`), the frozen hidden initial lifetimes of
    `outer_frozen` (`Env.FrzCarry`) and the outer-view kill-steps of FKS v2
    (`Env.KillStepsCarryV`, behind its alias until the FKS v2 flip), for the tracked lifetimes
    `L`. Since H (round 11) it has the fields of `Env.KillCarry` (`Env.KillCarry.ofOld`). -/
structure Env.KillCarryOld (D : BC.DeclCtx) (Δ : TyVarCtx) (L Φ : Nat → Finset Lifetime)
    (Ξ : BC.LftCtx) (Ω : Env) (Ξ' : BC.LftCtx) (Ω' : Env) : Prop where
  steps : Env.KillStepsCarry D Δ L Φ Ξ Ω Ξ' Ω'
  reveal : Env.RevealCarry D Δ (fun k => L k \ Φ k) Ξ Ω Ξ' Ω'
  frz : Env.FrzCarry L Ω Ω'
  stepsV : Env.KillStepsCarryVW D Δ L Φ Ξ Ω Ξ' Ω'
  anch : Env.AnchCarryP_m155I L Ω Ω'

/-- Proof-only: **the obligations of the frames below a caller that a callee's invariant drops are
    carried from `Ω` in `Ξ` to `Ω'` in `Ξ'`**: the caller kill-steps (`Env.KillStepsCarry`), the
    covers of `outer_revealed_covered` (`Env.RevealCarry`), the frozen hidden initial
    lifetimes of `outer_frozen` (`Env.FrzCarry`) and the outer-view kill-steps of FKS v2
    (`Env.KillStepsCarryV`, behind its alias until the FKS v2 flip), for the tracked lifetimes
    `L`, and (round 13, `reports/bc3-w1-r13.md` Checkpoint 2) the caller's `dead_forms_outer`
    with its escape relative to the tracked frozen sets (`Env.OuterFormsCarry`, consumed at the
    return for R-RET-FRZ). The header-relative stored parts are retired (H, module docstring).
    Round 27 (w1): the covers are carried for the tracked sets outside the caller frozen set
    `Φ k` only (`F ⊆ L k \ Φ k`, as the kill-steps): their only reader, `CallerFreshFacts` at the
    return, uses sets disjoint from `Φ_b 0`. Round m167B: the per-depth anchor carry
    (`Env.AnchCarryP_m155I`, field `anch`), read at the return for the caller's `outer_anchor`
    (`Env.ReturnAnchCarryP_m167B`). -/
structure Env.KillCarry (D : BC.DeclCtx) (Δ : TyVarCtx) (L Φ : Nat → Finset Lifetime)
    (Ξ : BC.LftCtx) (Ω : Env) (Ξ' : BC.LftCtx) (Ω' : Env) : Prop where
  steps : Env.KillStepsCarry D Δ L Φ Ξ Ω Ξ' Ω'
  reveal : Env.RevealCarry D Δ (fun k => L k \ Φ k) Ξ Ω Ξ' Ω'
  frz : Env.FrzCarry L Ω Ω'
  stepsV : Env.KillStepsCarryVW D Δ L Φ Ξ Ω Ξ' Ω'
  outer : Env.OuterFormsCarry D Δ L Ξ Ω Ξ' Ω'
  anch : Env.AnchCarryP_m155I L Ω Ω'

/-- Proof-only (round m167B, m161I's F3): **`Env.KillCarry` without the anchor carry**, the
    conclusion of the residue rows that stand for a whole carry (`Env.WalkOpen.walkCarry_m139A`):
    the anchor half of their steps is proved beside them (`Env.KillCarry.ofNA`), so that the
    anchor carry does not enter an existing row. -/
structure Env.KillCarryNA (D : BC.DeclCtx) (Δ : TyVarCtx) (L Φ : Nat → Finset Lifetime)
    (Ξ : BC.LftCtx) (Ω : Env) (Ξ' : BC.LftCtx) (Ω' : Env) : Prop where
  steps : Env.KillStepsCarry D Δ L Φ Ξ Ω Ξ' Ω'
  reveal : Env.RevealCarry D Δ (fun k => L k \ Φ k) Ξ Ω Ξ' Ω'
  frz : Env.FrzCarry L Ω Ω'
  stepsV : Env.KillStepsCarryVW D Δ L Φ Ξ Ω Ξ' Ω'
  outer : Env.OuterFormsCarry D Δ L Ξ Ω Ξ' Ω'

section Compat

variable {D : BC.DeclCtx} {Δ : TyVarCtx} {L Φ : Nat → Finset Lifetime} {Ξ Ξ' : BC.LftCtx}
  {Ω Ω' : Env}

theorem Env.KillCarry.ofOld (h : Env.KillCarryOld D Δ L Φ Ξ Ω Ξ' Ω')
    (ho : Env.OuterFormsCarry D Δ L Ξ Ω Ξ' Ω') : Env.KillCarry D Δ L Φ Ξ Ω Ξ' Ω' :=
  ⟨h.steps, h.reveal, h.frz, h.stepsV, ho, h.anch⟩

theorem Env.KillCarry.toOld (h : Env.KillCarry D Δ L Φ Ξ Ω Ξ' Ω') :
    Env.KillCarryOld D Δ L Φ Ξ Ω Ξ' Ω' :=
  ⟨h.steps, h.reveal, h.frz, h.stepsV, h.anch⟩

theorem Env.KillCarry.ofNA (h : Env.KillCarryNA D Δ L Φ Ξ Ω Ξ' Ω')
    (hanch : Env.AnchCarryP_m155I L Ω Ω') : Env.KillCarry D Δ L Φ Ξ Ω Ξ' Ω' :=
  ⟨h.steps, h.reveal, h.frz, h.stepsV, h.outer, hanch⟩

theorem Env.KillCarry.toNA (h : Env.KillCarry D Δ L Φ Ξ Ω Ξ' Ω') :
    Env.KillCarryNA D Δ L Φ Ξ Ω Ξ' Ω' :=
  ⟨h.steps, h.reveal, h.frz, h.stepsV, h.outer⟩

end Compat

/-! ### The generic lemmas -/

theorem Env.KillCarry.refl {D : BC.DeclCtx} {Δ : TyVarCtx} {L Φ : Nat → Finset Lifetime}
    (Ξ : BC.LftCtx) (Ω : Env) : Env.KillCarry D Δ L Φ Ξ Ω Ξ Ω :=
  ⟨fun _ _ _ h => h, Env.RevealCarry.refl Ξ Ω, Env.FrzCarry.refl L Ω,
    .ofReal (Env.KillStepsCarryV.refl Ξ Ω), Env.OuterFormsCarry.refl Ξ Ω,
    Env.AnchCarryP_m155I.refl L Ω⟩

theorem Env.KillCarry.of_eq {D : BC.DeclCtx} {Δ : TyVarCtx} {L Φ : Nat → Finset Lifetime}
    {Ξ : BC.LftCtx} {Ω Ω' : Env} (h : Ω' = Ω) : Env.KillCarry D Δ L Φ Ξ Ω Ξ Ω' := by
  subst h
  exact Env.KillCarry.refl Ξ Ω'

theorem Env.KillCarry.trans {D : BC.DeclCtx} {Δ : TyVarCtx} {L Φ : Nat → Finset Lifetime}
    {Ξ Ξ₁ Ξ₂ : BC.LftCtx} {Ω Ω₁ Ω₂ : Env} (h₁ : Env.KillCarry D Δ L Φ Ξ Ω Ξ₁ Ω₁)
    (h₂ : Env.KillCarry D Δ L Φ Ξ₁ Ω₁ Ξ₂ Ω₂) : Env.KillCarry D Δ L Φ Ξ Ω Ξ₂ Ω₂ :=
  ⟨fun k F hF h => h₂.1 k F hF (h₁.1 k F hF h), h₁.2.trans h₂.2, h₁.frz.trans h₂.frz,
    Env.KillStepsCarryV.trans h₁.stepsV h₂.stepsV, h₁.outer.trans h₂.outer,
    h₁.anch.trans h₂.anch⟩

/-- A carry for a larger set of kept lifetimes is one for a smaller set. -/
theorem Env.KillCarry.mono {D : BC.DeclCtx} {Δ : TyVarCtx} {L L' Φ : Nat → Finset Lifetime}
    {Ξ Ξ' : BC.LftCtx} {Ω Ω' : Env} (h : Env.KillCarry D Δ L Φ Ξ Ω Ξ' Ω') (hL : ∀ k, L' k ⊆ L k) :
    Env.KillCarry D Δ L' Φ Ξ Ω Ξ' Ω' :=
  ⟨fun k F hF => h.1 k F (hF.trans (Finset.sdiff_subset_sdiff (hL k) subset_rfl)),
    h.2.mono fun k => Finset.sdiff_subset_sdiff (hL k) subset_rfl, h.frz.mono hL,
    Env.KillStepsCarryV.mono h.stepsV hL, h.outer.mono hL, h.anch.mono hL⟩

/-- **The carry across a change of context keeping the environment**, when the new context
    weakens the old one around the hidden lifetimes. -/
theorem Env.KillCarry.of_ctx {D : BC.DeclCtx} {Δ : TyVarCtx} {L Φ : Nat → Finset Lifetime}
    {Ξ Ξ' : BC.LftCtx} {Ω : Env}
    (hle : BC.Ctx.Le (Env.hctx Ξ.thaw Ω) (Env.hctx Ξ'.thaw Ω)) :
    Env.KillCarry D Δ L Φ Ξ Ω Ξ' Ω := by
  exact ⟨fun _ _ _ h => h.mono_ctx hle fun _ ha _ => ⟨ha, Finset.notMem_empty _⟩,
    Env.RevealCarry.of_ctx hle, Env.FrzCarry.refl L Ω,
    .ofReal ⟨fun _ _ _ _ _ h => h.mono (fun _ _ => id) hle, fun _ _ _ h => h.mono (fun _ _ => id) hle⟩,
    Env.OuterFormsCarry.of_ctx hle,
    Env.AnchCarryP_m155I.refl L Ω⟩

/-- **The carry across a step keeping the outer frames**, the new context weakening the old one
    around the hidden lifetimes; a caller subject whose initial lifetime becomes hidden has its
    form at the source (`hnew`, for the outer forms). -/
theorem Env.KillCarry.of_outFrames_ctx {D : BC.DeclCtx} {Δ : TyVarCtx} {L Φ : Nat → Finset Lifetime}
    {Ξ Ξ' : BC.LftCtx} {Ω Ω' : Env} (hout : Ω'.outFrames = Ω.outFrames)
    (hle : BC.Ctx.Le (Env.hctx Ξ.thaw Ω) (Env.hctx Ξ'.thaw Ω'))
    (hanc : ∀ p ∈ Ω.anchors, p ∈ Ω'.anchors)
    (hnew : ∀ (π : Path) (ℓ : LoanId) (α₀ : Lifetime) (τ_p_0 τ_p : BC.Ty) (w : Value),
      1 ≤ Ω.frameDepth π.pos → EnvRead Ω π (.mutBorrow ℓ α₀ none τ_p_0 τ_p w) →
      ¬ Ω.InsideFoldedHidingChain π α₀ → α₀ ∈ Ω'.hidden → α₀ ∉ Ω.hidden →
      HasType D Δ (Env.hctx Ξ.thaw Ω) ∅ w τ_p) :
    Env.KillCarry D Δ L Φ Ξ Ω Ξ' Ω' := by
  refine ⟨fun k F _ h => ?_, Env.RevealCarry.of_outFrames_ctx hout hle,
    Env.FrzCarry.of_outFrames_eq hout hanc,
    .ofReal ⟨fun k _ _ _ _ h => (h.iterate_congr_outFrames hout k).mono (fun _ _ => id) hle,
      fun k _ _ h => (h.iterate_congr_outFrames hout k).mono (fun _ _ => id) hle⟩,
    Env.OuterFormsCarry.of_outFrames_ctx hout hle hanc hnew,
    Env.AnchCarryP_m155I.of_outFrames_eq hout hanc⟩
  cases k with
  | zero => exact (h.congr_outFrames hout).mono_ctx hle fun _ ha _ => ⟨ha, Finset.notMem_empty _⟩
  | succ k =>
      rw [Function.iterate_succ_apply, hout]
      rw [Function.iterate_succ_apply] at h
      exact h.mono_ctx hle fun _ ha _ => ⟨ha, Finset.notMem_empty _⟩

/-- **The carry across a step keeping the context and the outer frames**, not adding hidden
    lifetimes, keeping the anchor pairs, and preserving upward hidden constraints (writes and
    retargetings in the current frame, `pushAnon`, loop entry; `Env.hctx_le_of_anchors`). -/
theorem Env.KillCarry.of_outFrames_eq {D : BC.DeclCtx} {Δ : TyVarCtx} {L Φ : Nat → Finset Lifetime}
    {Ξ : BC.LftCtx} {Ω Ω' : Env} (hout : Ω'.outFrames = Ω.outFrames)
    (hhid : ∀ a ∈ Ω'.hidden, a ∈ Ω.hidden) (hanc : ∀ p ∈ Ω.anchors, p ∈ Ω'.anchors)
    (hu : ∀ c ∈ Ω.upConstraints, c.shorter ∈ Ω.hidden → c.longer ∈ Ξ.live → c.longer ∉ Ω.hidden →
      BC.LftLe (Env.hctx Ξ.thaw Ω') (some c.shorter) (some c.longer)) :
    Env.KillCarry D Δ L Φ Ξ Ω Ξ Ω' :=
  Env.KillCarry.of_outFrames_ctx hout (Env.hctx_le_of_anchors hhid hanc hu) hanc
    fun _ _ _ _ _ _ _ _ _ ha hn => absurd (hhid _ ha) hn

/-- `Env.KillCarry.of_outFrames_eq` for a step keeping the folded values (up to membership) and
    preserving upward hidden constraints. -/
theorem Env.KillCarry.of_outFrames_folds {D : BC.DeclCtx} {Δ : TyVarCtx} {L Φ : Nat → Finset Lifetime}
    {Ξ : BC.LftCtx} {Ω Ω' : Env} (hout : Ω'.outFrames = Ω.outFrames)
    (hf : ∀ f, f ∈ Ω'.folds ↔ f ∈ Ω.folds)
    (hu : Ω.upConstraints ⊆ Ω'.upConstraints := by simp) :
    Env.KillCarry D Δ L Φ Ξ Ω Ξ Ω' :=
  have hhid : ∀ a ∈ Ω'.hidden, a ∈ Ω.hidden := Env.hidden_mem_of_folds fun f h => (hf f).mp h
  have hhid' : ∀ a ∈ Ω.hidden, a ∈ Ω'.hidden := Env.hidden_mem_of_folds fun f h => (hf f).mpr h
  Env.KillCarry.of_outFrames_eq hout hhid
    (Env.anchors_mem_of_folds fun f h => (hf f).mpr h)
    (Env.hctx_up_of_sub hu (fun x hx => .inl (hhid' x hx))
      (fun _ _ hl hnh => ⟨hl, fun h => hnh (hhid _ h)⟩))


/-- `Env.KillCarry.of_ctx` for a weakening `Ξ ≤ Ξ'`, the hidden lifetimes live in neither and
    upward targets staying live. -/
theorem Env.KillCarry.of_ctxLe {D : BC.DeclCtx} {Δ : TyVarCtx} {L Φ : Nat → Finset Lifetime}
    {Ξ Ξ' : BC.LftCtx} {Ω : Env} (hle : BC.Ctx.Le Ξ Ξ') (hX : ∀ x ∈ Ω.hidden, x ∉ Ξ.live)
    (hX' : ∀ x ∈ Ω.hidden, x ∉ Ξ'.live)
    (hup_live : ∀ c ∈ Ω.upConstraints, c.longer ∈ Ξ.live → c.longer ∈ Ξ'.live) :
    Env.KillCarry D Δ L Φ Ξ Ω Ξ' Ω :=
  Env.KillCarry.of_ctx (Env.hctx_le (BC.Ctx.Le.thaw_extend_mono hle (fun _ h => h) hX hX')
    (fun _ _ h _ => .inl h)
    (Env.hctx_up_of_sub (Finset.Subset.refl _) (fun _ hx => .inl hx)
      (fun c hc hl hnh => ⟨hup_live c hc hl, hnh⟩)))


/-- **The anchor carry across a symbolic expansion** (round m173B): every outer root takes a root
    step (`Value.AnchRootStep_m167B`): the BC view only loses lifetimes (`Value.toBC_expand`,
    `BC.Ty.mem_lifetimes_expandFn`), the initial lifetimes are kept (`Value.initLfts_expandFn`),
    and the peeled per-root form is kept (`Value.AnchStep_m155I.expandFn_m166A`). -/
theorem Env.AnchCarryP_m155I.expandFn_m173B {L : Nat → Finset Lifetime} {Ω : Env}
    {s : SymbolicId} {c : Bool} (hg : ∀ k, (Env.outFrames^[k] Ω).GuardsAgree s c) :
    Env.AnchCarryP_m155I L Ω (Ω.expandFn s c) := by
  have hanc : ∀ p ∈ Ω.anchors, p ∈ (Ω.expandFn s c).anchors := fun p hp => by
    simpa only [Env.anchors, Env.folds, Env.expand_bindings, List.flatMap_map,
      Value.folds_expandFn] using hp
  intro k F _ hB hA
  have hmono : F ∪ Ω.reach F ⊆ F ∪ (Ω.expandFn s c).reach F :=
    Finset.union_subset_union subset_rfl (Env.reach_mono_of_anchors subset_rfl hanc)
  have key : ∀ x v', (BC.Binder.named x, v') ∈ (Env.outFrames^[k + 1] (Ω.expandFn s c)).bindings →
      ∃ v, (BC.Binder.named x, v) ∈ (Env.outFrames^[k + 1] Ω).bindings ∧
        v.AnchRootStep_m167B v' := by
    intro x v' hm
    rw [Env.iterate_outFrames_expandFn, Env.expand_bindings] at hm
    obtain ⟨⟨b, v⟩, hm₀, he⟩ := List.mem_map.mp hm
    simp only [Prod.mk.injEq] at he
    obtain ⟨rfl, rfl⟩ := he
    refine ⟨v, hm₀, ?_, Value.AnchStep_m155I.expandFn_m166A s c v⟩
    rw [Value.toBC_expand s c v (Env.GuardsAgree.mem (hg (k + 1)) hm₀),
      Value.initLfts_expandFn]
    intro a ha
    rcases Finset.mem_union.mp ha with ha | ha
    · exact Finset.mem_union_left _ (BC.Ty.mem_lifetimes_expandFn s c _ ha)
    · exact Finset.mem_union_right _ ha
  refine ⟨fun x v' hm => ?_, fun x v' hm => ?_⟩
  · obtain ⟨v, hv, hsub, -⟩ := key x v' hm
    exact hsub.trans ((hB x v hv).trans hmono)
  · obtain ⟨v, hv, hsub, hstep⟩ := key x v' hm
    exact (hstep _ (hsub.trans (hB x v hv)) (hA x v hv)).mono hmono

/-- **The carry across a symbolic expansion** (`Eval-Switch-Symbolic`). (Its header-relative
    fields, with their former residue R-HDR-EXP (`expandFn_TODO`), are retired with H.) -/
theorem Env.KillCarry.expandFn {D : BC.DeclCtx} {Δ : TyVarCtx} {L Φ : Nat → Finset Lifetime} {Ω : Env}
    {Ξ : BC.LftCtx} (hD : D.WellFormed) {s : SymbolicId} {c : Bool} (hg : Ω.GuardsAgree s c)
    (hwk : ∀ {π : Path} {v : Value}, EnvRead Ω π v → v.WeakWellFormed D Δ) :
    Env.KillCarry D Δ L Φ Ξ Ω Ξ (Ω.expandFn s c) := by
  refine Env.KillCarry.ofOld ?_ (Env.OuterFormsCarry.touch_TODO (.expandFn hD hg hwk))
  have hanc : (Ω.expandFn s c).anchors = Ω.anchors := by
    simp only [Env.anchors, Env.folds, Env.expand_bindings, List.flatMap_map, Value.folds_expandFn]
  have hctxE := Env.hctx_eq_of_folds (Γ := Ξ.thaw) (Ω₁ := Ω.expandFn s c) (Ω₂ := Ω)
    (by simp only [Env.folds, Env.expand_bindings, List.flatMap_map, Value.folds_expandFn])
  refine ⟨fun k F _ h => ?_, fun k F _ h => ?_, fun k F _ h x v hm => ?_,
    .ofReal (Env.KillStepsCarryV.of_pairs_m290B fun k _ _ h => ?_),
    Env.AnchCarryP_m155I.expandFn_m173B fun k =>
      (Env.iterate_outFrames_reads (D := D) (Δ := Δ) k hg hwk).1⟩
  rotate_right 2
  · rw [Env.iterate_outFrames_expandFn, Env.expand_bindings] at hm
    obtain ⟨⟨b, v₀⟩, hm₀, he⟩ := List.mem_map.mp hm
    simp only [Prod.mk.injEq] at he
    obtain ⟨rfl, rfl⟩ := he
    rw [Value.initLfts_expandFn]
    exact (h x v₀ hm₀).trans (Finset.union_subset_union subset_rfl
      (Env.reach_mono_of_anchors subset_rfl fun p hp => by rw [hanc]; exact hp))
  · rw [hctxE, Env.iterate_outFrames_expandFn]
    obtain ⟨hgk, hwkk⟩ := Env.iterate_outFrames_reads (D := D) (Δ := Δ) k hg hwk
    exact h.expandFn hD hgk hwkk
  · rw [hctxE, Env.iterate_outFrames_expandFn]
    obtain ⟨hgk, hwkk⟩ := Env.iterate_outFrames_reads (D := D) (Δ := Δ) k hg hwk
    exact h.expandFn hD hgk hwkk
  · rw [hctxE, Env.iterate_outFrames_expandFn]
    obtain ⟨hgk, hwkk⟩ := Env.iterate_outFrames_reads (D := D) (Δ := Δ) k hg hwk
    exact h.expandFn hD hgk hwkk

end BorrowCheck.LLBCA.Call

end
