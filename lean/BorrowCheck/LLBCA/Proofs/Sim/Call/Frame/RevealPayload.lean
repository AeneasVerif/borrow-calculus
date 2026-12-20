module

public import BorrowCheck.LLBCA.Proofs.Sim.Environment.Invariant
public import BorrowCheck.LLBCA.Proofs.Sim.Environment.HiddenTransport
public import BorrowCheck.LLBCA.Proofs.WfCtxP2

/-!
# The return carry of `outer_revealed_covered`

Proof-only (`reports/bc3-hcs-design-v16.md` §5.10). `outer_revealed_covered` exempts the hard
initial lifetimes frozen in the context. Inside a callee the live lifetimes of its caller are
frozen, so the callee's invariant drops the covers of the nodes of the frames below the caller
whose hard initial lifetimes are among them; the caller needs them back at the return. They are
carried **step by step** through the callee body (`Env.RevealCarry`), as the caller kill-steps
are (`Env.KillCarry`): an entry snapshot cannot cover a node the callee reveals and then collapses
onto a frozen caller name, whose cover the carry takes from the callee's own invariant at the
collapse.
-/

@[expose] public section

namespace BorrowCheck.LLBCA.Call

/-- Proof-only: `Γ` with no frozen lifetime. The carry types the kill-steps in the step's own
    context; the tracked initial lifetimes are given by a set, not by the frozen set. -/
def _root_.BorrowCheck.BC.LftCtx.thaw (Γ : BC.LftCtx) : BC.LftCtx where
  live := Γ.live
  frozen := ∅
  constraints := Γ.constraints
  frozenLive := Finset.empty_subset _
  liveValid := Γ.liveValid

theorem BC.Ctx.Le.thaw_self (Γ : BC.LftCtx) : BC.Ctx.Le Γ Γ.thaw :=
  ⟨fun _ hc => .assum hc, fun _ hx => .dead rfl hx⟩

theorem BC.Ctx.Le.of_thaw (Γ : BC.LftCtx) : BC.Ctx.Le Γ.thaw Γ :=
  ⟨fun _ hc => .assum hc, fun _ hx => .dead rfl hx⟩

theorem BC.Ctx.Le.thaw {Γ Γ' : BC.LftCtx} (h : BC.Ctx.Le Γ Γ') : BC.Ctx.Le Γ.thaw Γ'.thaw :=
  (BC.Ctx.Le.of_thaw Γ).trans (h.trans (BC.Ctx.Le.thaw_self Γ'))

/-- `Γ ∪ {X, ∅}` and `thaw(Γ) ∪ {X, ∅}` have the same live lifetimes and constraints. -/
theorem BC.Ctx.Le.extend_thaw (Γ : BC.LftCtx) (X : List Lifetime) :
    BC.Ctx.Le (Γ.extend X []) (Γ.thaw.extend X []) := by
  refine ⟨fun c hc => BC.LftLe.assum ?_, fun x hx => BC.LftDead.dead rfl fun hl => hx ?_⟩
  · have h : c ∈ Γ.constraints := BC.LftCtx.mem_extend_nil_constraints.mp hc
    exact BC.LftCtx.mem_extend_nil_constraints (Γ := Γ.thaw) |>.mpr h
  · have h := (BC.LftCtx.extend_nil_live Γ.thaw X x).1 hl
    exact (BC.LftCtx.extend_nil_live Γ X x).2 h

theorem BC.Ctx.Le.thaw_extend (Γ : BC.LftCtx) (X : List Lifetime) :
    BC.Ctx.Le (Γ.thaw.extend X []) (Γ.extend X []) := by
  refine ⟨fun c hc => BC.LftLe.assum ?_, fun x hx => BC.LftDead.dead rfl fun hl => hx ?_⟩
  · have h : c ∈ Γ.thaw.constraints := BC.LftCtx.mem_extend_nil_constraints.mp hc
    exact BC.LftCtx.mem_extend_nil_constraints (Γ := Γ) |>.mpr h
  · have h := (BC.LftCtx.extend_nil_live Γ X x).1 hl
    exact (BC.LftCtx.extend_nil_live Γ.thaw X x).2 h

/-- A weakening of the step's context, with fewer hidden lifetimes, none of them live. -/
theorem BC.Ctx.Le.thaw_extend_mono {Γ Γ' : BC.LftCtx} {X Y : List Lifetime}
    (h : BC.Ctx.Le Γ Γ') (hYX : ∀ a ∈ Y, a ∈ X) (hY : ∀ x ∈ Y, x ∉ Γ.live)
    (hY' : ∀ x ∈ Y, x ∉ Γ'.live) :
    BC.Ctx.Le (Γ.thaw.extend X []) (Γ'.thaw.extend Y []) :=
  (BC.Ctx.Le.extend_nil_subset Γ.thaw hYX).trans
    (BC.Ctx.Le.extend_nil_mono (BC.Ctx.Le.thaw h) hY hY')

/-- Proof-only: the covers, typed in `G`, of the nodes of the frames below the current one of `Ω`
    with a hard initial lifetime in `F` (the clauses of `outer_revealed_covered` for the tracked
    lifetimes `F`, with the reference context fixed). -/
def Env.RevealPayload (D : BC.DeclCtx) (Δ : TyVarCtx) (G : BC.LftCtx) (F : Finset Lifetime)
    (Ω : Env) : Prop :=
  ∀ (x : String) (root : Value) (Q₀ : PathElems) (e : PathElem) (R : PathElems)
    (y c u : Value),
    (BC.Binder.named x, root) ∈ Ω.outFrames.bindings →
    root.VisibleAlong Q₀ → Read root Q₀ y → y.IsContentContainer → y.childAt e = some c →
    Read c R u → root.ForgetFreeAlong (Q₀ ++ e :: R) →
    (∀ ℓ α₀ α τ_p_0 τ_p w, u ≠ .mutBorrow ℓ α₀ α τ_p_0 τ_p w) →
    (∃ a ∈ u.hardInitLfts, a ∈ F) →
    ∃ R₁ R₂ w, R = R₁ ++ R₂ ∧ Read c R₁ w ∧
      ∃ Α inside, BC.Forgettable D Δ.toBC G Α inside w.toBC

/-- A weaker typing context, and fewer tracked lifetimes. -/
theorem Env.RevealPayload.mono {D : BC.DeclCtx} {Δ : TyVarCtx} {G G' : BC.LftCtx}
    {F F' : Finset Lifetime} {Ω : Env} (h : Env.RevealPayload D Δ G F Ω) (hle : BC.Ctx.Le G G')
    (hF : F' ⊆ F) : Env.RevealPayload D Δ G' F' Ω := by
  intro x root Q₀ e R y c u hmem hvis hy hct hyc hu hfree hmb ⟨a, ha, haF⟩
  obtain ⟨R₁, R₂, w, hR, hw, Α, inside, hf⟩ := h x root Q₀ e R y c u hmem hvis hy hct hyc hu
    hfree hmb ⟨a, ha, hF haF⟩
  exact ⟨R₁, R₂, w, hR, hw, Α, inside, hf.mono hle⟩

/-- The payload of the union of two tracked sets. -/
theorem Env.RevealPayload.union {D : BC.DeclCtx} {Δ : TyVarCtx} {G : BC.LftCtx}
    {F N : Finset Lifetime} {Ω : Env} (h : Env.RevealPayload D Δ G F Ω)
    (h' : Env.RevealPayload D Δ G N Ω) : Env.RevealPayload D Δ G (F ∪ N) Ω := by
  intro x root Q₀ e R y c u hmem hvis hy hct hyc hu hfree hmb ⟨a, ha, haF⟩
  rcases Finset.mem_union.mp haF with haF | haF
  · exact h x root Q₀ e R y c u hmem hvis hy hct hyc hu hfree hmb ⟨a, ha, haF⟩
  · exact h' x root Q₀ e R y c u hmem hvis hy hct hyc hu hfree hmb ⟨a, ha, haF⟩

/-- No tracked lifetime, no obligation. -/
theorem Env.RevealPayload.empty {D : BC.DeclCtx} {Δ : TyVarCtx} {G : BC.LftCtx} {Ω : Env} :
    Env.RevealPayload D Δ G ∅ Ω :=
  fun _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ ⟨_, _, ha⟩ => absurd ha (Finset.notMem_empty _)

/-- The payload only reads the frames below the current one. -/
theorem Env.RevealPayload.of_outFrames_eq {D : BC.DeclCtx} {Δ : TyVarCtx} {G : BC.LftCtx}
    {F : Finset Lifetime} {Ω Ω' : Env} (h : Env.RevealPayload D Δ G F Ω)
    (hout : Ω'.outFrames = Ω.outFrames) : Env.RevealPayload D Δ G F Ω' := by
  intro x root Q₀ e R y c u hmem
  rw [hout] at hmem
  exact h x root Q₀ e R y c u hmem

/-- `Env.RevealPayload.of_outFrames_eq` at every depth. -/
theorem Env.RevealPayload.iterate_of_outFrames_eq {D : BC.DeclCtx} {Δ : TyVarCtx}
    {G : BC.LftCtx} {F : Finset Lifetime} {Ω Ω' : Env} (hout : Ω'.outFrames = Ω.outFrames)
    (k : Nat) (h : Env.RevealPayload D Δ G F (Env.outFrames^[k] Ω)) :
    Env.RevealPayload D Δ G F (Env.outFrames^[k] Ω') := by
  cases k with
  | zero => exact h.of_outFrames_eq hout
  | succ k =>
      rw [Function.iterate_succ_apply, hout]
      rwa [Function.iterate_succ_apply] at h

/-- `outer_revealed_covered` gives the payload of the lifetimes it does not exempt. -/
theorem _root_.BorrowCheck.LLBCA.Env.OuterRevealedCovered.revealPayload {D : BC.DeclCtx}
    {Δ : TyVarCtx} {Γ : BC.LftCtx}
    {F : Finset Lifetime} {Ω : Env} (h : Env.OuterRevealedCovered D Δ Γ Ω)
    (hF : ∀ a ∈ F, a ∉ Γ.frozen ∧ a ∉ Ω.hidden) :
    Env.RevealPayload D Δ (Env.hctx Γ Ω) F Ω := by
  intro x root Q₀ e R y c u hmem hvis hy hct hyc hu hfree hmb ⟨a, ha, haF⟩
  exact h x root Q₀ e R y c u hmem hvis hy hct hyc hu hfree hmb ⟨a, ha, hF a haF⟩

/-- Proof-only (`reports/bc3-hcs-design-v16.md` §5.10): **the covers of `outer_revealed_covered`
    that a callee's invariant drops are carried from `Ω` in the context `Ξ` to `Ω'` in the context
    `Ξ'`**, at every depth `k` (the frames below the current one of `Env.outFrames^[k] Ω`;
    depth `0`: for a callee body, its caller's own frame), for every set `F` of tracked hard
    initial lifetimes in `L`. They are typed in the step's own context, thawed
    (`Ξ.thaw ∪ {hidden(Ω), ∅}`), so the names frozen in the callee are tracked, and given back to
    the caller once, at the return. -/
def Env.RevealCarry (D : BC.DeclCtx) (Δ : TyVarCtx) (L : Nat → Finset Lifetime) (Ξ : BC.LftCtx)
    (Ω : Env) (Ξ' : BC.LftCtx) (Ω' : Env) : Prop :=
  ∀ (k : Nat) (F : Finset Lifetime), F ⊆ L k →
    Env.RevealPayload D Δ (Env.hctx Ξ.thaw Ω) F (Env.outFrames^[k] Ω) →
    Env.RevealPayload D Δ (Env.hctx Ξ'.thaw Ω') F (Env.outFrames^[k] Ω')

theorem Env.RevealCarry.refl {D : BC.DeclCtx} {Δ : TyVarCtx} {L : Nat → Finset Lifetime}
    (Ξ : BC.LftCtx) (Ω : Env) : Env.RevealCarry D Δ L Ξ Ω Ξ Ω :=
  fun _ _ _ h => h

theorem Env.RevealCarry.trans {D : BC.DeclCtx} {Δ : TyVarCtx} {L : Nat → Finset Lifetime}
    {Ξ Ξ₁ Ξ₂ : BC.LftCtx} {Ω Ω₁ Ω₂ : Env} (h₁ : Env.RevealCarry D Δ L Ξ Ω Ξ₁ Ω₁)
    (h₂ : Env.RevealCarry D Δ L Ξ₁ Ω₁ Ξ₂ Ω₂) : Env.RevealCarry D Δ L Ξ Ω Ξ₂ Ω₂ :=
  fun k F hF h => h₂ k F hF (h₁ k F hF h)

theorem Env.RevealCarry.mono {D : BC.DeclCtx} {Δ : TyVarCtx} {L L' : Nat → Finset Lifetime}
    {Ξ Ξ' : BC.LftCtx} {Ω Ω' : Env} (h : Env.RevealCarry D Δ L Ξ Ω Ξ' Ω') (hL : ∀ k, L' k ⊆ L k) :
    Env.RevealCarry D Δ L' Ξ Ω Ξ' Ω' :=
  fun k F hF => h k F (hF.trans (hL k))

/-- **The carry across a step keeping the outer frames**, the new context weakening the old one
    around the hidden lifetimes. -/
theorem Env.RevealCarry.of_outFrames_ctx {D : BC.DeclCtx} {Δ : TyVarCtx} {L : Nat → Finset Lifetime}
    {Ξ Ξ' : BC.LftCtx} {Ω Ω' : Env} (hout : Ω'.outFrames = Ω.outFrames)
    (hle : BC.Ctx.Le (Env.hctx Ξ.thaw Ω) (Env.hctx Ξ'.thaw Ω')) :
    Env.RevealCarry D Δ L Ξ Ω Ξ' Ω' := by
  intro k F _ h
  cases k with
  | zero => exact (h.of_outFrames_eq hout).mono hle (Finset.Subset.refl _)
  | succ k =>
      rw [Function.iterate_succ_apply, hout]
      rw [Function.iterate_succ_apply] at h
      exact h.mono hle (Finset.Subset.refl _)

/-- **The carry across a change of context keeping the environment.** -/
theorem Env.RevealCarry.of_ctx {D : BC.DeclCtx} {Δ : TyVarCtx} {L : Nat → Finset Lifetime}
    {Ξ Ξ' : BC.LftCtx} {Ω : Env}
    (hle : BC.Ctx.Le (Env.hctx Ξ.thaw Ω) (Env.hctx Ξ'.thaw Ω)) :
    Env.RevealCarry D Δ L Ξ Ω Ξ' Ω :=
  fun _ _ _ h => h.mono hle (Finset.Subset.refl _)

/-- An anchor pair of an environment is an anchor pair of every environment with at least its
    folded values. -/
theorem Env.anchors_mem_of_folds {Ω Ω' : Env} (h : ∀ f ∈ Ω.folds, f ∈ Ω'.folds) :
    ∀ p ∈ Ω.anchors, p ∈ Ω'.anchors := by
  intro p hp
  simp only [Env.anchors, List.mem_flatMap] at hp ⊢
  obtain ⟨f, hf, hp⟩ := hp
  exact ⟨f, h f hf, hp⟩

/-- A hidden lifetime of an environment is one of every environment with at least its folded
    values. -/
theorem Env.hidden_mem_of_folds {Ω Ω' : Env} (h : ∀ f ∈ Ω.folds, f ∈ Ω'.folds) :
    ∀ a ∈ Ω.hidden, a ∈ Ω'.hidden := by
  intro a ha
  rw [Env.hidden_eq_folds, List.mem_flatMap] at ha ⊢
  obtain ⟨f, hf, ha⟩ := ha
  exact ⟨f, h f hf, ha⟩

/-- **The carry across a step keeping the context and the outer frames**, not adding hidden
    lifetimes, keeping the anchor pairs, and preserving upward hidden constraints
    (`Env.hctx_le_of_anchors`). -/
theorem Env.RevealCarry.of_outFrames_eq {D : BC.DeclCtx} {Δ : TyVarCtx} {L : Nat → Finset Lifetime}
    {Ξ : BC.LftCtx} {Ω Ω' : Env} (hout : Ω'.outFrames = Ω.outFrames)
    (hhid : ∀ a ∈ Ω'.hidden, a ∈ Ω.hidden) (hanc : ∀ p ∈ Ω.anchors, p ∈ Ω'.anchors)
    (hu : ∀ c ∈ Ω.upConstraints, c.shorter ∈ Ω.hidden → c.longer ∈ Ξ.live → c.longer ∉ Ω.hidden →
      BC.LftLe (Env.hctx Ξ.thaw Ω') (some c.shorter) (some c.longer)) :
    Env.RevealCarry D Δ L Ξ Ω Ξ Ω' :=
  Env.RevealCarry.of_outFrames_ctx hout (Env.hctx_le_of_anchors hhid hanc hu)

/-- **The carry across a write keeping the hidden lifetimes**, given the step on the frames at
    the depth of the write. -/
theorem Env.RevealCarry.of_iterate {D : BC.DeclCtx} {Δ : TyVarCtx} {L : Nat → Finset Lifetime}
    {Ξ Ξ' : BC.LftCtx} {Ω Ω' : Env}
    (hle : BC.Ctx.Le (Env.hctx Ξ.thaw Ω) (Env.hctx Ξ'.thaw Ω'))
    (hstep : ∀ (k : Nat) (F : Finset Lifetime), F ⊆ L k →
      Env.outFrames^[k] Ω' ≠ Env.outFrames^[k] Ω →
      Env.RevealPayload D Δ (Env.hctx Ξ.thaw Ω) F (Env.outFrames^[k] Ω) →
      Env.RevealPayload D Δ (Env.hctx Ξ'.thaw Ω') F (Env.outFrames^[k] Ω')) :
    Env.RevealCarry D Δ L Ξ Ω Ξ' Ω' := by
  intro k F hF h
  by_cases heq : Env.outFrames^[k] Ω' = Env.outFrames^[k] Ω
  · rw [heq]
    exact h.mono hle (Finset.Subset.refl _)
  · exact hstep k F hF heq h

end BorrowCheck.LLBCA.Call

end
