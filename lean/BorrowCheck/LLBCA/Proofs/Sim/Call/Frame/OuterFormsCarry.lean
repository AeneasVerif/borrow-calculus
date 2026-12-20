module

public import BorrowCheck.LLBCA.Proofs.Sim.Call.Frame.CallerKillSteps
public import BorrowCheck.LLBCA.Proofs.Sim.Call.Frame.OutOffset
public import BorrowCheck.LLBCA.Proofs.Sim.Call.Frame.FrameDeadFormsCarry
public import BorrowCheck.LLBCA.Proofs.Sim.Refinement.Preparation.SharedPreparation
public import BorrowCheck.LLBCA.Proofs.Sim.Refinement.Preparation.CyclicPreparation
public import BorrowCheck.LLBCA.Proofs.Sim.Reorg.EndLifetimes.Cleanup.DropHidden
public import BorrowCheck.LLBCA.Proofs.Sim.Environment.CyclicSetsEq
public import BorrowCheck.LLBCA.Proofs.Sim.Reorg.SubstCompat
public import BorrowCheck.LLBCA.Proofs.Sim.Environment.WrapWalkEnv
public import BorrowCheck.LLBCA.Proofs.Sim.Reorg.EndLifetimes.Core.FksExit
public import BorrowCheck.LLBCA.Proofs.Sim.Call.Frame.LandingSource

@[expose] public section

/-! # The outer forms carried across a callee body (proof layer)

`reports/bc3-w1-r13.md` Checkpoint 2 (approved, round 13): the `KillCarry` field carrying the
caller's `dead_forms_outer` across a callee body. A caller subject whose initial lifetime is live in
the caller's context is frozen in the callee, so the callee's `dead_forms_outer` stores only its
frozen escape; after the return the caller's `dead_forms_outer` asks for its form (R-RET-FRZ).

* `Env.OuterFormsF D Δ K F k Ω`: the depth-`≥ k` part of `dead_forms_outer` at the subjects with a
  **hidden** initial lifetime (the only class R-RET-FRZ reads: the escape it lacks is
  `frz ⊆ hidden`), typed in the context `K`, with the escape relative to a set `F` of frozen
  lifetimes (`α₀ ∈ F ∪ reach(Ω, F)`). `dead_forms_outer` gives it at `K = Γ^Ω`, `F = Γ.frozen`,
  `k = 1` (`Env.DeadFormsOuter.outerFormsF`), and it gives `dead_forms_outer` at the hidden
  subjects (`Env.OuterFormsF.deadFormsOuter`).
* `Call.Env.OuterFormsCarry`: the carry, from `Ω` in `Ξ` to `Ω'` in `Ξ'`, at every depth `k + 1`
  and for every tracked `F ⊆ L k`, **typed in the step's own context, thawed**, like the other
  `KillCarry` fields; it is converted to the caller's context once, at the return. Unlike a carry in
  the caller's context it needs no relation between the callee's and the caller's constraints (that
  relation is false at a callee End: `Env.thetaClaimConstraint_fails_oe2`).
* The structural transfer `Env.OuterFormsF.of_iterate` (the frames below a depth are the same
  bindings) gives the steps keeping the outer frames and the nested call.
* The steps touching a caller frame are one constructor of `Call.Env.OuterTouchStep` per producer
  case, dispatched by `Call.Env.OuterFormsCarry.touch_TODO` (`OuterFormsTouch.lean`). -/

namespace BorrowCheck.LLBCA

open BorrowCheck.BC (LftCtx)

variable {D : BC.DeclCtx} {Δ : TyVarCtx}

/-- The depth-`≥ k` part of `dead_forms_outer` at the subjects with a hidden initial lifetime,
    typed in `K`, with the frozen escape relative to the set `F`. -/
def Env.OuterFormsF (D : BC.DeclCtx) (Δ : TyVarCtx) (K : LftCtx) (F : Finset Lifetime) (k : Nat)
    (Ω : Env) : Prop :=
  ∀ (π_b : Path) (ℓ : LoanId) (α₀ : Lifetime) (τ_p_0 τ_p : BC.Ty) (w : Value),
    k ≤ Ω.frameDepth π_b.pos →
    EnvRead Ω π_b (.mutBorrow ℓ α₀ none τ_p_0 τ_p w) →
    ¬ Ω.InsideFoldedHidingChain π_b α₀ → α₀ ∈ Ω.hidden →
    HasType D Δ K ∅ w τ_p ∨ α₀ ∈ F ∪ Ω.reach F

/-- `dead_forms_outer` gives the outer forms at depth `1`, in `Γ^Ω`, with `F = Γ.frozen`. -/
theorem Env.DeadFormsOuter.outerFormsF {Γ : LftCtx} {Ω : Env} (h : Env.DeadFormsOuter D Δ Γ Ω) :
    Env.OuterFormsF D Δ (Env.hctx Γ Ω) Γ.frozen 1 Ω :=
  fun π_b ℓ α₀ τ_p_0 τ_p w hd hr hex _ =>
    h π_b ℓ α₀ τ_p_0 τ_p w hr hex (Env.outsideCurFrame_of_depth hd)

/-- The outer forms at depth `1`, in `Γ^Ω` with `F = Γ.frozen`, are `dead_forms_outer` at the
    subjects with a hidden initial lifetime. -/
theorem Env.OuterFormsF.deadFormsOuter {Γ : LftCtx} {Ω : Env}
    (h : Env.OuterFormsF D Δ (Env.hctx Γ Ω) Γ.frozen 1 Ω) {π_b : Path} {ℓ : LoanId}
    {α₀ : Lifetime} {τ_p_0 τ_p : BC.Ty} {w : Value}
    (hr : EnvRead Ω π_b (.mutBorrow ℓ α₀ none τ_p_0 τ_p w))
    (hex : ¬ Ω.InsideFoldedHidingChain π_b α₀) (hout : Ω.OutsideCurFrame π_b)
    (hh : α₀ ∈ Ω.hidden) :
    HasType D Δ (Env.hctx Γ Ω) ∅ w τ_p ∨ α₀ ∈ Γ.frozen ∪ Env.frz Γ Ω :=
  h π_b ℓ α₀ τ_p_0 τ_p w (Env.depth_of_outsideCurFrame hr hout) hr hex hh

/-- A weaker typing context. -/
theorem Env.OuterFormsF.mono {K K' : LftCtx} {F : Finset Lifetime} {k : Nat} {Ω : Env}
    (hle : BC.Ctx.Le K K') (h : Env.OuterFormsF D Δ K F k Ω) : Env.OuterFormsF D Δ K' F k Ω :=
  fun π_b ℓ α₀ τ_p_0 τ_p w hd hr hex hh =>
    (h π_b ℓ α₀ τ_p_0 τ_p w hd hr hex hh).imp (HasType.mono hle) id

/-! ### Frame depths below a depth -/

private theorem Env.depthAt_curFrame_add_ofc (U : Finset BC.LftConstraint) :
    ∀ (es : List EnvElem) (j : Nat),
    j < (Env.mk es U).outFrames.bindings.length →
    Env.depthAt es ((Env.mk es U).curFrame.bindings.length + j) =
      Env.depthAt (Env.mk es U).outFrames.elems j + 1
  | [], j, h => by simp [Env.outFrames, Env.bindings] at h
  | .frame :: es, j, _ => by
      simp [Env.curFrame, Env.outFrames, Env.depthAt]
  | .binding b v :: es, j, h => by
      have hout : (Env.mk (.binding b v :: es) U).outFrames = (Env.mk es U).outFrames := by
        simp [Env.outFrames]
      have hcur : (Env.mk (.binding b v :: es) U).curFrame.bindings.length =
          (Env.mk es U).curFrame.bindings.length + 1 := by
        simp [Env.curFrame, Env.bindings]
      rw [hout] at h ⊢
      rw [hcur, Nat.add_right_comm]
      exact Env.depthAt_curFrame_add_ofc U es j h

/-- The depth of a position of the frames below the current one. -/
theorem Env.frameDepth_curFrame_add_ofc (Ω : Env) {j : Nat}
    (hj : j < Ω.outFrames.bindings.length) :
    Ω.frameDepth (Ω.curFrame.bindings.length + j) = Ω.outFrames.frameDepth j + 1 := by
  obtain ⟨es, U⟩ := Ω
  exact Env.depthAt_curFrame_add_ofc U es j hj

/-- **The depth of a position below the frames above depth `a`.** -/
theorem Env.frameDepth_outOffset_ofc : ∀ (a : Nat) (Ω : Env) {j : Nat},
    j < (Env.outFrames^[a] Ω).bindings.length →
    Ω.frameDepth (Call.Env.outOffset a Ω + j) = (Env.outFrames^[a] Ω).frameDepth j + a
  | 0, Ω, j, _ => by simp [Call.Env.outOffset]
  | a + 1, Ω, j, hj => by
      rw [Function.iterate_succ_apply] at hj ⊢
      have hlt : Call.Env.outOffset a Ω.outFrames + j < Ω.outFrames.bindings.length := by
        have h := Env.iterate_outFrames_getElem? a Ω.outFrames j
        rw [List.getElem?_eq_getElem hj] at h
        exact (List.getElem?_eq_some_iff.mp h.symm).1
      have hoff : Call.Env.outOffset (a + 1) Ω =
          Ω.curFrame.bindings.length + Call.Env.outOffset a Ω.outFrames := rfl
      rw [hoff, Nat.add_assoc, Env.frameDepth_curFrame_add_ofc Ω hlt,
        Env.frameDepth_outOffset_ofc a Ω.outFrames hj]
      omega

/-- **A position of depth `≥ a` lies below the frames above depth `a`.** -/
theorem Env.outOffset_le_of_depth_ofc : ∀ (a : Nat) (Ω : Env) {i : Nat},
    i < Ω.bindings.length → a ≤ Ω.frameDepth i →
    Call.Env.outOffset a Ω ≤ i ∧ i - Call.Env.outOffset a Ω < (Env.outFrames^[a] Ω).bindings.length
  | 0, Ω, i, hi, _ => by simpa [Call.Env.outOffset] using hi
  | a + 1, Ω, i, hi, hd => by
      have hout : Ω.curFrame.bindings.length ≤ i :=
        Env.outsideCurFrame_of_depth (π := ⟨i, []⟩) (show 1 ≤ Ω.frameDepth i by omega)
      obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le hout
      have hj : j < Ω.outFrames.bindings.length := by
        rw [Ω.bindings_eq_curFrame_append, List.length_append] at hi
        rw [Env.outFrames_bindings]
        omega
      rw [Env.frameDepth_curFrame_add_ofc Ω hj] at hd
      obtain ⟨h₁, h₂⟩ := Env.outOffset_le_of_depth_ofc a Ω.outFrames hj (by omega)
      have hoff : Call.Env.outOffset (a + 1) Ω =
          Ω.curFrame.bindings.length + Call.Env.outOffset a Ω.outFrames := rfl
      rw [hoff, Function.iterate_succ_apply]
      refine ⟨by omega, ?_⟩
      have he : Ω.curFrame.bindings.length + j -
          (Ω.curFrame.bindings.length + Call.Env.outOffset a Ω.outFrames) =
          j - Call.Env.outOffset a Ω.outFrames := by omega
      rw [he]
      exact h₂

/-! ### The structural transfer -/

/-- **The outer forms along a map of the positions** keeping the bindings and the depth bound, the
    anchor pairs kept: every subject of the target is the same subject of the source, outside the
    folded values hiding its chain there (`Env.ifhc_keep_of_anchors`); a subject whose initial
    lifetime becomes hidden has its form at the source (`hnew`). -/
theorem Env.OuterFormsF.of_map' {K K' : LftCtx} {F : Finset Lifetime} {k k' : Nat} {Ω Ω' : Env}
    (f : Nat → Nat)
    (hmap : ∀ i b v, k' ≤ Ω'.frameDepth i → Ω'.bindings[i]? = some (b, v) →
      Ω.bindings[f i]? = some (b, v) ∧ k ≤ Ω.frameDepth (f i))
    (hanc : ∀ p ∈ Ω.anchors, p ∈ Ω'.anchors)
    (hnew : ∀ (π : Path) (ℓ : LoanId) (α₀ : Lifetime) (τ_p_0 τ_p : BC.Ty) (w : Value),
      k ≤ Ω.frameDepth π.pos → EnvRead Ω π (.mutBorrow ℓ α₀ none τ_p_0 τ_p w) →
      ¬ Ω.InsideFoldedHidingChain π α₀ → α₀ ∈ Ω'.hidden → α₀ ∉ Ω.hidden → HasType D Δ K ∅ w τ_p)
    (hle : BC.Ctx.Le K K') (h : Env.OuterFormsF D Δ K F k Ω) : Env.OuterFormsF D Δ K' F k' Ω' := by
  intro π' ℓ α₀ τ_p_0 τ_p w hd hr hex hh
  obtain ⟨b, v, hb, hrv⟩ := EnvRead.iff_bindings.mp hr
  obtain ⟨hb₀, hd₀⟩ := hmap _ _ _ hd hb
  have hr₀ : EnvRead Ω ⟨f π'.pos, π'.projs⟩ (.mutBorrow ℓ α₀ none τ_p_0 τ_p w) :=
    EnvRead.iff_bindings.mpr ⟨b, v, hb₀, hrv⟩
  have hex₀ : ¬ Ω.InsideFoldedHidingChain ⟨f π'.pos, π'.projs⟩ α₀ := by
    refine fun hi => hex (Env.ifhc_keep_of_anchors (π := ⟨f π'.pos, π'.projs⟩) (π' := π') hanc rfl
      ?_ hi)
    intro P_f T n αs τs υs ηs ζ φ hrf _
    obtain ⟨b₁, v₁, hb₁, hrf₁⟩ := EnvRead.iff_bindings.mp hrf
    simp only at hb₁ hrf₁
    rw [hb₀] at hb₁
    cases hb₁
    exact ⟨T, n, αs, τs, υs, ζ, φ, EnvRead.iff_bindings.mpr ⟨b, v, hb, hrf₁⟩⟩
  by_cases hh₀ : α₀ ∈ Ω.hidden
  · exact (h _ ℓ α₀ τ_p_0 τ_p w hd₀ hr₀ hex₀ hh₀).imp (HasType.mono hle)
      fun hz => Finset.union_subset_union subset_rfl (Env.reach_mono_of_anchors subset_rfl hanc) hz
  · exact .inl (HasType.mono hle (hnew _ ℓ α₀ τ_p_0 τ_p w hd₀ hr₀ hex₀ hh hh₀))

/-- `Env.OuterFormsF.of_map'` adding no hidden lifetime. -/
theorem Env.OuterFormsF.of_map {K K' : LftCtx} {F : Finset Lifetime} {k k' : Nat} {Ω Ω' : Env}
    (f : Nat → Nat)
    (hmap : ∀ i b v, k' ≤ Ω'.frameDepth i → Ω'.bindings[i]? = some (b, v) →
      Ω.bindings[f i]? = some (b, v) ∧ k ≤ Ω.frameDepth (f i))
    (hanc : ∀ p ∈ Ω.anchors, p ∈ Ω'.anchors) (hhid : ∀ a ∈ Ω'.hidden, a ∈ Ω.hidden)
    (hle : BC.Ctx.Le K K') (h : Env.OuterFormsF D Δ K F k Ω) : Env.OuterFormsF D Δ K' F k' Ω' :=
  Env.OuterFormsF.of_map' f hmap hanc (fun _ _ _ _ _ _ _ _ _ ha hn => absurd (hhid _ ha) hn) hle h

/-- **The outer forms below equal frames**: the frames below depth `a` of `Ω'` are those below
    depth `b` of `Ω`, so the depth-`(a + m)` subjects of `Ω'` are depth-`(b + m)` subjects of
    `Ω`. -/
theorem Env.OuterFormsF.of_iterate' {K K' : LftCtx} {F : Finset Lifetime} {a b m : Nat}
    {Ω Ω' : Env} (hout : Env.outFrames^[a] Ω' = Env.outFrames^[b] Ω)
    (hanc : ∀ p ∈ Ω.anchors, p ∈ Ω'.anchors)
    (hnew : ∀ (π : Path) (ℓ : LoanId) (α₀ : Lifetime) (τ_p_0 τ_p : BC.Ty) (w : Value),
      b + m ≤ Ω.frameDepth π.pos → EnvRead Ω π (.mutBorrow ℓ α₀ none τ_p_0 τ_p w) →
      ¬ Ω.InsideFoldedHidingChain π α₀ → α₀ ∈ Ω'.hidden → α₀ ∉ Ω.hidden → HasType D Δ K ∅ w τ_p)
    (hle : BC.Ctx.Le K K') (h : Env.OuterFormsF D Δ K F (b + m) Ω) :
    Env.OuterFormsF D Δ K' F (a + m) Ω' := by
  refine Env.OuterFormsF.of_map' (fun i => i - Call.Env.outOffset a Ω' + Call.Env.outOffset b Ω)
    (fun i b' v hd hb => ?_) hanc hnew hle h
  have hi : i < Ω'.bindings.length := (List.getElem?_eq_some_iff.mp hb).1
  obtain ⟨hoff, hj⟩ := Env.outOffset_le_of_depth_ofc a Ω' hi (by omega)
  have hb' : (Env.outFrames^[a] Ω').bindings[i - Call.Env.outOffset a Ω']? = some (b', v) := by
    rw [Env.iterate_outFrames_getElem?, Nat.add_sub_cancel' hoff]
    exact hb
  rw [hout] at hb' hj
  have hd' := Env.frameDepth_outOffset_ofc a Ω' (j := i - Call.Env.outOffset a Ω')
    (by rw [hout]; exact hj)
  rw [Nat.add_sub_cancel' hoff, hout] at hd'
  rw [Nat.add_comm (i - Call.Env.outOffset a Ω')]
  refine ⟨?_, ?_⟩
  · rw [← Env.iterate_outFrames_getElem?]
    exact hb'
  · rw [Env.frameDepth_outOffset_ofc b Ω hj]
    omega

end BorrowCheck.LLBCA

namespace BorrowCheck.LLBCA.Call

open BorrowCheck.BC (LftCtx)

/-- `Env.OuterFormsF.of_iterate'` adding no hidden lifetime. -/
theorem Env.OuterFormsF.of_iterate {K K' : LftCtx} {F : Finset Lifetime} {a b m : Nat}
    {Ω Ω' : Env} (hout : Env.outFrames^[a] Ω' = Env.outFrames^[b] Ω)
    (hanc : ∀ p ∈ Ω.anchors, p ∈ Ω'.anchors) (hhid : ∀ a ∈ Ω'.hidden, a ∈ Ω.hidden)
    (hle : BC.Ctx.Le K K') (h : Env.OuterFormsF D Δ K F (b + m) Ω) :
    Env.OuterFormsF D Δ K' F (a + m) Ω' :=
  Env.OuterFormsF.of_iterate' hout hanc (fun _ _ _ _ _ _ _ _ _ ha hn => absurd (hhid _ ha) hn)
    hle h

/-! ### The carry -/

/-- Proof-only: **the outer forms are carried from `Ω` in `Ξ` to `Ω'` in `Ξ'`**, at every depth
    `k + 1` (the frames below the current one of `Env.outFrames^[k] Ω`, as the other fields of
    `Env.KillCarry`), for every tracked set `F ⊆ L k` of frozen lifetimes of the escape, typed in
    the step's own context, thawed. -/
def Env.OuterFormsCarry (D : BC.DeclCtx) (Δ : TyVarCtx) (L : Nat → Finset Lifetime)
    (Ξ : LftCtx) (Ω : Env) (Ξ' : LftCtx) (Ω' : Env) : Prop :=
  ∀ (k : Nat) (F : Finset Lifetime), F ⊆ L k →
    Env.OuterFormsF D Δ (Env.hctx Ξ.thaw Ω) F (k + 1) Ω →
    Env.OuterFormsF D Δ (Env.hctx Ξ'.thaw Ω') F (k + 1) Ω'

variable {D : BC.DeclCtx} {Δ : TyVarCtx} {L : Nat → Finset Lifetime}

theorem Env.OuterFormsCarry.refl (Ξ : LftCtx) (Ω : Env) : Env.OuterFormsCarry D Δ L Ξ Ω Ξ Ω :=
  fun _ _ _ h => h

theorem Env.OuterFormsCarry.trans {Ξ Ξ₁ Ξ₂ : LftCtx} {Ω Ω₁ Ω₂ : Env}
    (h₁ : Env.OuterFormsCarry D Δ L Ξ Ω Ξ₁ Ω₁) (h₂ : Env.OuterFormsCarry D Δ L Ξ₁ Ω₁ Ξ₂ Ω₂) :
    Env.OuterFormsCarry D Δ L Ξ Ω Ξ₂ Ω₂ :=
  fun k F hF h => h₂ k F hF (h₁ k F hF h)

theorem Env.OuterFormsCarry.mono {L' : Nat → Finset Lifetime} {Ξ Ξ' : LftCtx} {Ω Ω' : Env}
    (h : Env.OuterFormsCarry D Δ L Ξ Ω Ξ' Ω') (hL : ∀ k, L' k ⊆ L k) :
    Env.OuterFormsCarry D Δ L' Ξ Ω Ξ' Ω' :=
  fun k F hF => h k F (hF.trans (hL k))

/-- **A change of context at a fixed state**, weakening the thawed hidden extension. -/
theorem Env.OuterFormsCarry.of_ctx {Ξ Ξ' : LftCtx} {Ω : Env}
    (hle : BC.Ctx.Le (Env.hctx Ξ.thaw Ω) (Env.hctx Ξ'.thaw Ω)) :
    Env.OuterFormsCarry D Δ L Ξ Ω Ξ' Ω :=
  fun _ _ _ h => h.mono hle

/-- **A step keeping the outer frames**, weakening the thawed hidden extension and keeping the
    anchor pairs; a caller subject whose initial lifetime becomes hidden (a fold of the current
    frame hiding it) has its form at the source (`hnew`). -/
theorem Env.OuterFormsCarry.of_outFrames_ctx {Ξ Ξ' : LftCtx} {Ω Ω' : Env}
    (hout : Ω'.outFrames = Ω.outFrames)
    (hle : BC.Ctx.Le (Env.hctx Ξ.thaw Ω) (Env.hctx Ξ'.thaw Ω'))
    (hanc : ∀ p ∈ Ω.anchors, p ∈ Ω'.anchors)
    (hnew : ∀ (π : Path) (ℓ : LoanId) (α₀ : Lifetime) (τ_p_0 τ_p : BC.Ty) (w : Value),
      1 ≤ Ω.frameDepth π.pos → EnvRead Ω π (.mutBorrow ℓ α₀ none τ_p_0 τ_p w) →
      ¬ Ω.InsideFoldedHidingChain π α₀ → α₀ ∈ Ω'.hidden → α₀ ∉ Ω.hidden →
      HasType D Δ (Env.hctx Ξ.thaw Ω) ∅ w τ_p) :
    Env.OuterFormsCarry D Δ L Ξ Ω Ξ' Ω' := by
  intro k F _ h
  rw [Nat.add_comm] at h ⊢
  exact Env.OuterFormsF.of_iterate' (a := 1) (b := 1) hout hanc
    (fun π ℓ α₀ τ_p_0 τ_p w hd => hnew π ℓ α₀ τ_p_0 τ_p w (by omega)) hle h

/-- **The outer forms of `Eval-Call-Body-Return`**, from the body's one frame deeper (as
    `Env.KillCarry.callBodyReturn`): the arguments keep the outer frames, the callee's entry has
    the caller's environment as outer frames, and the return keeps the frames below the caller. -/
theorem Env.OuterFormsCarry.callBodyReturn {Γ Γ_out Γ_e Γ_b : LftCtx} {L_b : Nat → Finset Lifetime}
    {Ω Ω_args Ω_e Ω_b₀ Ω'' : Env}
    (hargs_out : Ω_args.outFrames = Ω.outFrames) (he_out : Ω_e.outFrames = Ω_args)
    (hle_e : BC.Ctx.Le (Env.hctx Γ.thaw Ω) (Env.hctx Γ_e.thaw Ω_e))
    (hbody : Env.OuterFormsCarry D Δ L_b Γ_e Ω_e Γ_b Ω_b₀) (hshift : ∀ k, L k ⊆ L_b (k + 1))
    (hle_b : BC.Ctx.Le (Env.hctx Γ_b.thaw Ω_b₀) (Env.hctx Γ_out.thaw Ω''))
    (hfin : Ω''.outFrames = Ω_b₀.outFrames.outFrames)
    (he_anc : ∀ p ∈ Ω.anchors, p ∈ Ω_e.anchors) (hfin_anc : ∀ p ∈ Ω_b₀.anchors, p ∈ Ω''.anchors)
    (he_hid : ∀ a ∈ Ω_e.hidden, a ∈ Ω.hidden) (hfin_hid : ∀ a ∈ Ω''.hidden, a ∈ Ω_b₀.hidden) :
    Env.OuterFormsCarry D Δ L Γ Ω Γ_out Ω'' := by
  intro k F hF h
  have h_e : Env.OuterFormsF D Δ (Env.hctx Γ_e.thaw Ω_e) F (k + 1 + 1) Ω_e := by
    rw [Nat.add_comm k 1] at h
    rw [show k + 1 + 1 = 2 + k by omega]
    refine Env.OuterFormsF.of_iterate (a := 2) (b := 1) ?_ he_anc he_hid hle_e h
    simp only [Function.iterate_succ_apply, Function.iterate_zero_apply, he_out, hargs_out]
  have h_b := hbody (k + 1) F (hF.trans (hshift k)) h_e
  rw [show k + 1 + 1 = 2 + k by omega] at h_b
  rw [Nat.add_comm k 1]
  refine Env.OuterFormsF.of_iterate (a := 1) (b := 2) ?_ hfin_anc hfin_hid hle_b h_b
  simp only [Function.iterate_succ_apply, Function.iterate_zero_apply, hfin]

/-! ### The residue: the steps touching a caller frame -/

/-- Proof-only (round 28, `reports/bc3-inv-call.md` §2.3, `reports/bc3-atk-call.md` claim 4): **the
    crossing fact of the dead borrows with a hidden initial lifetime crossed by a ⊥-wrap** at `P`
    in `v` (the wrapped node `c`, under `⊥ τ_b`): retyping every such borrow's content, the case
    `P₂ = []` (the `⊥` replaces the borrow's whole content, `w' = ⊥(some w) τ_b`) included. These
    borrows are outer-forms subjects, protected or not; without this fact the outer wraps are FALSE
    as stated (`AtkCallWrapScratch`). -/
def Env.WrapCrossHAt (D : BC.DeclCtx) (Δ : TyVarCtx) (Ω : Env) (v : Value) (P : PathElems)
    (c : Value) (τ_b : BC.Ty) : Prop :=
  ∀ (P₁ P₂ : PathElems) (ℓ : LoanId) (α₀ : Lifetime) (τ_p_0 τ_p : BC.Ty) (w w' : Value),
    P = P₁ ++ .deref :: P₂ → Read v P₁ (.mutBorrow ℓ α₀ none τ_p_0 τ_p w) →
    Write w P₂ (.bot (some c) τ_b) w' → α₀ ∈ Ω.hidden →
    ∀ G : LftCtx, HasType D Δ G ∅ w τ_p → HasType D Δ G ∅ w' τ_p

/-- Proof-only (round 41): `Env.WrapCrossHAt` in the form of `Value.CrossTransfer`, the retyping
    asked only in the contexts at least as dead as `Θ` (the post-phase walk's gate produces this
    form). -/
def Env.WrapCrossHAtCT (D : BC.DeclCtx) (Δ : TyVarCtx) (Θ : LftCtx) (Ω : Env) (v : Value)
    (P : PathElems) (c : Value) (τ_b : BC.Ty) : Prop :=
  ∀ (P₁ P₂ : PathElems) (ℓ : LoanId) (α₀ : Lifetime) (τ_p_0 τ_p : BC.Ty) (w w' : Value),
    P = P₁ ++ .deref :: P₂ → Read v P₁ (.mutBorrow ℓ α₀ none τ_p_0 τ_p w) →
    Write w P₂ (.bot (some c) τ_b) w' → α₀ ∈ Ω.hidden →
    ∀ G : LftCtx, BC.Ctx.Le Θ G → HasType D Δ G ∅ w τ_p → HasType D Δ G ∅ w' τ_p

/-- The context-free crossing fact gives it at every context. -/
theorem Env.WrapCrossHAt.toCT {Δ : TyVarCtx} {Θ : LftCtx} {Ω : Env} {v : Value} {P : PathElems}
    {c : Value} {τ_b : BC.Ty} (h : Env.WrapCrossHAt D Δ Ω v P c τ_b) :
    Env.WrapCrossHAtCT D Δ Θ Ω v P c τ_b :=
  fun P₁ P₂ ℓ α₀ τ_p_0 τ_p w w' hP h₁ h₂ hh G _ =>
    h P₁ P₂ ℓ α₀ τ_p_0 τ_p w w' hP h₁ h₂ hh G


/-- Proof-only: **the producer cases of `Env.OuterFormsCarry` not derived structurally**, one
    constructor per producer of `Env.KillCarry` whose step may change a subject of a caller frame,
    with the producer's hypotheses that bear on the forms (see `Env.OuterFormsCarry.touch_TODO`
    for the per-case verdicts, argued from these hypotheses only). -/
inductive Env.OuterTouchStep (D : BC.DeclCtx) (Δ : TyVarCtx) (L : Nat → Finset Lifetime) :
    LftCtx → Env → LftCtx → Env → Prop where
  /-- `Eval-Switch-Symbolic`'s expansion of a symbolic value, in every frame
      (`Env.KillCarry.expandFn`). -/
  | expandFn {Ξ : LftCtx} {Ω : Env} {s : SymbolicId} {c : Bool} (hD : D.WellFormed)
      (hg : Ω.GuardsAgree s c)
      (hwk : ∀ {π : Path} {v : Value}, EnvRead Ω π v → v.WeakWellFormed D Δ) :
      Env.OuterTouchStep D Δ L Ξ Ω Ξ (Ω.expandFn s c)
  /-- A runtime step of a callee `Reorg-EndLifetimes` phase, in the run context
      (`Env.KillCarry.reorgEndStep`): the step, WF at its source and the outer-frozen facts. The
      producer's target and cover facts (`Env.CleanupFacts`, `AnchorsContained`,
      `Env.OuterRevealedCoveredAt`, `Env.VarFrozenAt`, `Env.PmbDeadAllIn`) are not carried: they do
      not type a caller content, and two of them are defined downstream of `Env.KillCarry`.
      Round 16: the step's position in the phase trace (the phase start `Ω₀` in `sim_inv`, the
      batch of hard shared borrows, the checked trace through the step to the final
      reorganization invariant, as `ReorgEnd.tcK_mbKeep` takes it), the anonymous droppability
      at the step's source, the frozen set of `hF` relative to the phase's protection, and the
      var payloads frozen in `Γs`. Round 25: the reorganization invariant at the step's target
      (`hpostT`, the next state of the checked trace, or its end), in the run context. Round 30:
      the endable source of the value each give-back lands (`hland`, `Call.Env.LandingSource_oft`,
      E2 at the step's source, `Call.Env.LandingSource_oft.of_phase`, produced by
      `Env.KillCarry.reorgEndStep`); with `hpostT` it serves the landing forms of the give-backs
      (`Env.LandingForms_oft.of_source`). Round m223A: the forms on the covered slots and the
      give-back forms (`hSl`, `Env.SlotFormsM10`: a closed fact, proved downstream of this file by
      `Env.slotForms_m44`), which give P2-K's moving rest at G₂
      (`Env.ClassKillFormsMovingRest.g2_m223A`). -/
  | endStep {Ξ Γs Γf : LftCtx} {Alpha : Finset Lifetime} {Ω Ω' : Env}
      (hwf : Env.WellFormed D Δ (Env.hctx Ξ Ω) Ω true)
      (hstep : DirectReorgEnd D Δ (Env.hctx Ξ Ω) Ω Ω')
      (hΞ : Ξ = Γs.kill Alpha) (hgroup : BC.NoOutliveFrozen Γs Alpha)
      (hF : Env.OuterFramesFrozen Γf Ω) (hfl : ∀ a ∈ Γf.frozen, a ∈ Γs.frozen ∨ a ∈ Ω.hidden)
      (hC : Ω.OuterCycleFree) {Ω₀ Ω_b Ω_f : Env} {Ω'_r : BC.Env}
      (hinv₀ : Env.SimInvariant D Δ Γs [] Ω₀)
      (hbatch : ShrEnvEnd (Env.hctx (Γs.kill Alpha) Ω₀) Ω₀ Ω_b)
      (hpre : ReorgEnd.Checked D Δ (Env.hctx (Γs.kill Alpha) Ω₀) Ω_b Ω)
      (hpost : ReorgEnd.Checked D Δ (Env.hctx (Γs.kill Alpha) Ω₀) Ω Ω_f)
      (hinvf : Env.ReorgInvariant D Δ Γs Alpha Ω'_r Ω_f)
      (hanon : Env.AnonDroppable D Δ (Env.hctx Ξ Ω) Ω)
      (hFp : ∀ a ∈ Γf.frozen, a ∈ Γs.frozen ∨ a ∈ Env.prot Γs Ω₀)
      (hvar : ∀ b ∈ Ω.bindings, ∀ {P : PathElems} {name : String} {w : Value},
        Read b.2 P (.var name w) → w.Frozen (Env.frozenCtx Γs.frozen))
      (hpostT : ∃ (Γ₀ : LftCtx) (A₀ : Finset Lifetime) (Ω_r : BC.Env),
        Env.hctx Ξ Ω = Env.hctx (Γ₀.kill A₀) Ω' ∧ Env.ReorgInvariant D Δ Γ₀ A₀ Ω_r Ω')
      (hland : ∀ {Ω₁ : Env} {π : Path} {nv : Value},
        Env.GiveBackLast_oft D Δ (Env.hctx Ξ Ω) Ω Ω' Ω₁ π nv →
          Ω'.curFrame.bindings.length ≤ π.pos →
          Env.LandingSource_oft D Δ (Env.hctx Ξ Ω) nv)
      (hSl : Env.SlotFormsM10 D Δ) :
      Env.OuterTouchStep D Δ L Ξ Ω Ξ Ω'
  /-- ReorgEnd-SharedBorrow-Kill of a hard shared borrow (`Env.KillCarry.shrEnvEnd`). -/
  | shrBorrowKill {Ξ : LftCtx} {Ω Ω' : Env} {π : Path} {ℓ : LoanId} {α₀ : Lifetime}
      {τ₀ : BC.Ty} {α : Option Lifetime} {τ : BC.Ty}
      (hr : EnvRead Ω π (.shrBorrow ℓ α₀ τ₀ α τ)) (hd : BC.LftDead (Env.hctx Ξ Ω) α)
      (hw : EnvWrite Ω π (.deadShrBorrow none τ₀ τ none) Ω') (hvw : Env.VariantsWf D Δ Ω) :
      Env.OuterTouchStep D Δ L Ξ Ω Ξ Ω'
  /-- Reorg-PinDeadMutableBorrow at an invisible path, any frame (`Env.KillCarry.pin`). -/
  | pin {Ξ : LftCtx} {Ω Ω' : Env} {π : Path} {ℓ : LoanId} {α₀ : Lifetime} {τ_p_0 τ_p : BC.Ty}
      {w : Value} (hr : EnvRead Ω π (.mutBorrow ℓ α₀ none τ_p_0 τ_p w))
      (hw : EnvWrite Ω π (.pinnedMutBorrow ℓ α₀ none τ_p_0 τ_p w.toBC w) Ω')
      (hnv : ∀ b root, Ω.bindings[π.pos]? = some (b, root) → ¬ root.VisibleAlong π.projs)
      (hh : Ω'.hidden = Ω.hidden) (ha : ∀ q, q ∈ Ω'.anchors ↔ q ∈ Ω.anchors) :
      Env.OuterTouchStep D Δ L Ξ Ω Ξ Ω'
  /-- An outer `⊥`-wrap of a field, any frame (`Env.KillCarry.outerWrap`). -/
  | outerWrap {Ξ : LftCtx} {Ω Ω' : Env} {π : Path} {k : Nat} {T : String} {n : Nat}
      {h : Option AdtHeader} {τs : List BC.Ty} {vs : List Value} {ηs : List Lifetime}
      {ζ : Option Lifetime} {φ : Bool} {τ_b : BC.Ty} (hk : k < vs.length)
      (hr : EnvRead Ω π (.adt T n false h τs vs ηs ζ φ))
      (hw : EnvWrite Ω π (.adt T n false h τs (vs.set k (.bot (some vs[k]) τ_b)) ηs ζ φ) Ω')
      (hh : Ω'.hidden = Ω.hidden) (ha : Ω'.anchors = Ω.anchors) :
      Env.OuterTouchStep D Δ L Ξ Ω Ξ Ω'
  /-- An outer `⊥`-wrap at depth inside a field, any frame (`Env.KillCarry.outerWrapAt`). -/
  | outerWrapAt {Ξ : LftCtx} {Ω Ω' : Env} {p : Nat} {Q P : PathElems} {c f' : Value}
      {Tr : Lifetime → Prop} {k : Nat} {T : String} {n : Nat} {h : Option AdtHeader}
      {τs : List BC.Ty} {vs : List Value} {ηs : List Lifetime} {ζ : Option Lifetime} {φ : Bool}
      {τ_b : BC.Ty} (hD : D.WellFormed) (hk : k < vs.length)
      (hr : EnvRead Ω ⟨p, Q⟩ (.adt T n false h τs vs ηs ζ φ))
      (hw : EnvWrite Ω ⟨p, Q⟩ (.adt T n false h τs (vs.set k f') ηs ζ φ) Ω')
      (hwfv : vs[k].WeakWellFormed D Δ) (hP : vs[k].BoxBorrowAlong P) (hrc : Read vs[k] P c)
      (hwP : Write vs[k] P (.bot (some c) τ_b) f')
      (hh : Ω'.hidden = Ω.hidden) (ha : Ω'.anchors = Ω.anchors)
      (hcross : ∀ (P₁ P₂ : PathElems) (ℓ : LoanId) (α₀ : Lifetime) (α : Option Lifetime)
        (τ_p_0 τ_p : BC.Ty) (w w' : Value), P = P₁ ++ .deref :: P₂ →
        Read vs[k] P₁ (.mutBorrow ℓ α₀ α τ_p_0 τ_p w) → Write w P₂ (.bot (some c) τ_b) w' →
        (Tr α₀ ∨ ∃ b, α = some b ∧ Tr b) → ∀ G : LftCtx, HasType D Δ G ∅ w τ_p → HasType D Δ G ∅ w' τ_p)
      (hL : ∀ k' a, a ∈ L k' → Env.outOffset (k' + 1) Ω ≤ p → Tr a)
      (hcrossH : Env.WrapCrossHAt D Δ Ω vs[k] P c τ_b) :
      Env.OuterTouchStep D Δ L Ξ Ω Ξ Ω'
  /-- The hidden shared-loan wrap of a shared borrow's place, any frame
      (`Env.KillCarry.hiddenWrap`). -/
  | hiddenWrap {Ξ : LftCtx} {Ω Ω' : Env} {π : Path} {v_a : Value} {ℓ : LoanId}
      {β : Option Lifetime} (hr : EnvRead Ω π v_a)
      (hw : EnvWrite Ω π (.shrLoan false ℓ β v_a) Ω') :
      Env.OuterTouchStep D Δ L Ξ Ω Ξ Ω'
  /-- A change of the sets stored in the cyclic values only (`Env.KillCarry.of_cyclicSetsEq`). -/
  | cyclicSetsEq {Ξ : LftCtx} {Ω Ω' : Env} (h : Env.CyclicSetsEq Ω Ω') :
      Env.OuterTouchStep D Δ L Ξ Ω Ξ Ω'
  /-- The initial-view preparation of a `match`, every frame
      (`Env.KillCarry.initialPreparation`). -/
  | initialPreparation {Γ : LftCtx} {Ω Ω' : Env} (h : InitialPreparation D Δ Γ Ω Ω')
      (hinv : Env.SimInvariant D Δ Γ [] Ω) :
      Env.OuterTouchStep D Δ L Γ Ω Γ Ω'
  /-- The cyclic preparation of a `match`, every frame (`Env.KillCarry.cyclicPreparation`). -/
  | cyclicPreparation {Γ : LftCtx} {Ω Ω' : Env} (h : CyclicPreparation D Δ Γ Ω Ω')
      (hinv : Env.SimInvariant D Δ Γ [] Ω) :
      Env.OuterTouchStep D Δ L Γ Ω Γ Ω'
  /-- Dropping the dead hidden lifetimes of the folded values (`Env.KillCarry.dropDeadHidden`). -/
  | dropDeadHidden {Ξ : LftCtx} (Ω : Env) :
      Env.OuterTouchStep D Δ L Ξ Ω Ξ Ω.dropDeadHidden
  /-- The BC `End` transform of the whole environment (`Env.KillCarry.endLifetimes`). -/
  | endLifetimes {Ξ : LftCtx} {Ω Ω' : Env} {allowDead : Bool} (hD : D.WellFormed)
      (hwf : ∀ p ∈ Ω.bindings, p.2.WellFormed D Δ (Env.hctx Ξ Ω) ∅ allowDead)
      (hnone : Ω.noLifetimeFor Ξ) (hend : Env.EndLifetimes D Ξ Ω Ω') (hL : ∀ k, L k ⊆ Ξ.live) :
      Env.OuterTouchStep D Δ L Ξ Ω Ξ Ω'
  /-- A substitution of lifetimes compatible with the context, fixing the tracked lifetimes
      (`Env.KillCarry.substCompat`). -/
  | substCompat {Ξ : LftCtx} {Ω : Env} (σ : Lifetime → Lifetime) (hc : LftSubstCompat σ Ξ.thaw)
      (hsep : LftSubstSep σ Ω.hidden) (hfixL : ∀ k, ∀ a ∈ L k, σ a = a) :
      Env.OuterTouchStep D Δ L Ξ Ω (BC.LftCtx.substLifetimes σ Ξ) (Ω.substLifetimes σ)

end BorrowCheck.LLBCA.Call

end
