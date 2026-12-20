module

public import BorrowCheck.LLBCA.Proofs.Sim.Reorg.EndLifetimes.Cleanup.WrapWalk
public import BorrowCheck.LLBCA.Proofs.Sim.Call.Frame.TrackedUncrossableCore

@[expose] public section

/-! # P3: the tracked borrows of the outer frames are not wrap-crossable (proof layer)

Design v17 R22–R23 (route (A), P3), `reports/bc3-w1-r17.md` part 2. A depth ⊥-wrap at a
box/borrow path crosses the mutable borrows on that path. P3,
`Env.TrackedUncrossable`, says that no borrow of an outer frame whose initial lifetime or view
is tracked can be crossed: a live lifetime outside the per-depth frozen set `Φ k`. Under P3, the
kill-steps of the tracked lifetimes (`steps`, `stepsV`) are carried across the walk without any
crossing fact.

The definitions and the value-level pull-backs are in `TrackedUncrossableCore.lean`, upstream of
the fold pass. This file has:
* `Env.KillStepsCarry.outerWrapAt_unc`, `Env.KillStepsCarryV.outerWrapAt_unc`,
  `Env.KillCarry.outerWrapAt_unc`: the depth-wrap carries with "a crossed tracked borrow is
  impossible" in place of the crossing fact.
Round 40: the old walk step `Env.PostWrapStep` and its carries (`postWrapStep`, `killCarry_unc`,
`crossH_open`) are deleted; the new walk's caller carry is `Env.WalkOpen.walkKillCarry` (w3; round m139A:
`Env.WalkOpen.walkCarry_m139A` and `Env.WalkOpen.walkP3X_m139A`).
* `Env.KillStepsCarryV.antitone`, `Env.KillCarry.antitone`: the carry for larger frozen sets. -/

namespace BorrowCheck.LLBCA

open BorrowCheck.BC (LftCtx)

variable {D : BC.DeclCtx}

end BorrowCheck.LLBCA

namespace BorrowCheck.LLBCA.Call

variable {D : BC.DeclCtx} {Δ : TyVarCtx}

/-- **The kill-steps carry across an outer ⊥-wrap at depth with no crossing fact**: the twin of
    `Env.KillStepsCarry.outerWrapAt` when no crossed borrow has its initial lifetime tracked
    (`hunc`, from P3). -/
theorem Env.KillStepsCarry.outerWrapAt_unc {L Φ : Nat → Finset Lifetime} {Ξ : BC.LftCtx}
    {Ω Ω' : Env} {p : Nat} {Q P : PathElems} {c f' : Value} {k : Nat} {T : String} {n : Nat}
    {h : Option AdtHeader} {τs : List BC.Ty} {vs : List Value} {ηs : List Lifetime}
    {ζ : Option Lifetime} {φ : Bool} {τ_b : BC.Ty}
    (hk : k < vs.length) (hr : EnvRead Ω ⟨p, Q⟩ (.adt T n false h τs vs ηs ζ φ))
    (hw : EnvWrite Ω ⟨p, Q⟩ (.adt T n false h τs (vs.set k f') ηs ζ φ) Ω')
    (hrc : Read vs[k] P c) (hwP : Write vs[k] P (.bot (some c) τ_b) f')
    (hK : Env.hctx Ξ Ω = Env.hctx Ξ Ω')
    (hunc : ∀ d, Env.outOffset (d + 1) Ω ≤ p → ∀ (P₁ P₂ : PathElems) (ℓ : LoanId)
      (α₀ : Lifetime) (α : Option Lifetime) (τ_p_0 τ_p : BC.Ty) (w : Value),
      P = P₁ ++ .deref :: P₂ → Read vs[k] P₁ (.mutBorrow ℓ α₀ α τ_p_0 τ_p w) →
      α₀ ∈ L d → α₀ ∉ Φ d → False) :
    Env.KillStepsCarry D Δ L Φ Ξ Ω Ξ Ω' :=
  Env.KillStepsCarry.one_write (hvw := .inr (by rw [Value.toBC_fold_content h vs])) hr hw
    (fun _ => by rw [Value.toBC_fold_content h vs]; exact BC.Subtype.refl' _) hK
    fun k' F hF hk' π' hp hq => by
      obtain ⟨hr', hw'⟩ := EnvWrite.iterate_outFrames_at hr hw k' hp hq
      obtain ⟨p', Q'⟩ := π'
      change Q' = Q at hq
      subst hq
      change p' + Env.outOffset k' Ω = p at hp
      by_cases hlt : p' < (Env.outFrames^[k'] Ω).curFrame.bindings.length
      · exact Env.CallerKillStepsBelow.of_lt_curFrame
          (by rw [EnvWrite.curFrame_length_eq hw']; exact hlt)
      · have hoff : Env.outOffset (k' + 1) Ω ≤ p := by
          rw [Env.outOffset_succ_iterate]
          omega
        exact Env.CallerKillStepsBelow.of_wrapAt hk hk'.toRun hr' hw' hrc hwP
          fun P₁ P₂ ℓ α₀ α τ_p_0 τ_p w w' hP h₁ _ hF₀ =>
            (hunc k' hoff P₁ P₂ ℓ α₀ α τ_p_0 τ_p w hP h₁ (Finset.mem_sdiff.mp (hF hF₀)).1
              (Finset.mem_sdiff.mp (hF hF₀)).2).elim

/-- **The outer-view kill-steps carry across an outer ⊥-wrap at depth with no crossing fact**:
    the twin of `Env.KillStepsCarryV.outerWrapAt` when no crossed borrow has a tracked pair
    (`hunc`, from P3). -/
theorem Env.KillStepsCarryV.outerWrapAt_unc {L Φ : Nat → Finset Lifetime} {Ξ : BC.LftCtx}
    {Ω Ω' : Env} {p : Nat} {Q P : PathElems} {c f' : Value} {k : Nat} {T : String} {n : Nat}
    {h : Option AdtHeader} {τs : List BC.Ty} {vs : List Value} {ηs : List Lifetime}
    {ζ : Option Lifetime} {φ : Bool} {τ_b : BC.Ty}
    (hk : k < vs.length) (hr : EnvRead Ω ⟨p, Q⟩ (.adt T n false h τs vs ηs ζ φ))
    (hw : EnvWrite Ω ⟨p, Q⟩ (.adt T n false h τs (vs.set k f') ηs ζ φ) Ω')
    (hrc : Read vs[k] P c) (hwP : Write vs[k] P (.bot (some c) τ_b) f')
    (hW : Env.hctx Ξ.thaw Ω' = Env.hctx Ξ.thaw Ω)
    (hunc : ∀ d, Env.outOffset (d + 1) Ω ≤ p → ∀ (P₁ P₂ : PathElems) (ℓ : LoanId)
      (α₀ a : Lifetime) (τ_p_0 τ_p : BC.Ty) (w : Value),
      P = P₁ ++ .deref :: P₂ → Read vs[k] P₁ (.mutBorrow ℓ α₀ (some a) τ_p_0 τ_p w) →
      ((α₀ ∈ L d ∧ α₀ ∉ Φ d) ∨ (a ∈ L d ∧ a ∉ Φ d)) → False) :
    Env.KillStepsCarryV D Δ L Φ Ξ Ω Ξ Ω' := Env.KillStepsCarryV.of_tracked_m290B fun k' Pr hPr hk' => by
  rw [hW]
  refine Env.CallerKillStepsV.iterate_write k' hr hw
    (fun _ => by rw [Value.toBC_fold_content h vs]; exact BC.Subtype.refl' _)
    (.inr (by rw [Value.toBC_fold_content h vs])) (fun π' hp hq _ => ?_) hk'
  obtain ⟨hr', hw'⟩ := EnvWrite.iterate_outFrames_at hr hw k' hp hq
  obtain ⟨p', Q'⟩ := π'
  change Q' = Q at hq
  subst hq
  change p' + Env.outOffset k' Ω = p at hp
  by_cases hlt : p' < (Env.outFrames^[k'] Ω).curFrame.bindings.length
  · exact Env.CallerKillStepsVBelow.of_lt_curFrame
      (by rw [EnvWrite.curFrame_length_eq hw']; exact hlt)
  · have hoff : Env.outOffset (k' + 1) Ω ≤ p := by
      rw [Env.outOffset_succ_iterate]
      omega
    exact Env.CallerKillStepsVBelow.of_wrapAt hk hk' hr' hw' hrc hwP
      fun P₁ P₂ ℓ α₀ a τ_p_0 τ_p w w' hP h₁ _ hpr =>
        (hunc k' hoff P₁ P₂ ℓ α₀ a τ_p_0 τ_p w hP h₁ (hPr α₀ a hpr)).elim

/-- **`Env.KillCarry` across an outer ⊥-wrap at depth with no crossing fact** (the twin of
    `Env.KillCarry.outerWrapAt` under P3): the kill-steps and the outer-view kill-steps by
    `hunc`/`hunc'`, the covers and the frozen hidden lifetimes as there, and the outer forms through
    `touchOpen_TODO` (`outerWrapAtUnc`, with the crossing fact `hcrossH` of the dead hidden-`α₀`
    borrows, round 28). -/
theorem Env.KillCarry.outerWrapAt_unc {L Φ : Nat → Finset Lifetime} {Ξ : BC.LftCtx}
    {Ω Ω' : Env} {p : Nat} {Q P : PathElems} {c f' : Value} {k : Nat} {T : String} {n : Nat}
    {h : Option AdtHeader} {τs : List BC.Ty} {vs : List Value} {ηs : List Lifetime}
    {ζ : Option Lifetime} {φ : Bool} {τ_b : BC.Ty}
    (hD : D.WellFormed) (hk : k < vs.length)
    (hr : EnvRead Ω ⟨p, Q⟩ (.adt T n false h τs vs ηs ζ φ))
    (hw : EnvWrite Ω ⟨p, Q⟩ (.adt T n false h τs (vs.set k f') ηs ζ φ) Ω')
    (hwfv : vs[k].WeakWellFormed D Δ) (hP : vs[k].BoxBorrowAlong P) (hrc : Read vs[k] P c)
    (hwP : Write vs[k] P (.bot (some c) τ_b) f')
    (hh : Ω'.hidden = Ω.hidden) (ha : Ω'.anchors = Ω.anchors)
    (hunc : ∀ d, Env.outOffset (d + 1) Ω ≤ p → ∀ (P₁ P₂ : PathElems) (ℓ : LoanId)
      (α₀ : Lifetime) (α : Option Lifetime) (τ_p_0 τ_p : BC.Ty) (w : Value),
      P = P₁ ++ .deref :: P₂ → Read vs[k] P₁ (.mutBorrow ℓ α₀ α τ_p_0 τ_p w) →
      α₀ ∈ L d → α₀ ∉ Φ d → False)
    (hunc' : ∀ d, Env.outOffset (d + 1) Ω ≤ p → ∀ (P₁ P₂ : PathElems) (ℓ : LoanId)
      (α₀ a : Lifetime) (τ_p_0 τ_p : BC.Ty) (w : Value),
      P = P₁ ++ .deref :: P₂ → Read vs[k] P₁ (.mutBorrow ℓ α₀ (some a) τ_p_0 τ_p w) →
      ((α₀ ∈ L d ∧ α₀ ∉ Φ d) ∨ (a ∈ L d ∧ a ∉ Φ d)) → False)
    (hcrossH : Env.WrapCrossHAt D Δ Ω vs[k] P c τ_b) :
    Env.KillCarry D Δ L Φ Ξ Ω Ξ Ω' := by
  have hU : Ω'.upConstraints = Ω.upConstraints := by
    cases hw with | base _ _ hΩ => subst hΩ; rfl
  have hctx : ∀ Θ : BC.LftCtx, Env.hctx Θ Ω' = Env.hctx Θ Ω := fun Θ =>
    Env.hctx_congr (fun a => by rw [hh]) (fun p => by rw [ha]) hU
  exact Env.KillCarry.ofOld
    ⟨Env.KillStepsCarry.outerWrapAt_unc hk hr hw hrc hwP (hctx Ξ).symm hunc,
      Env.RevealCarry.outerWrapAt hD hk hr hw hwfv hP hrc hwP (hctx Ξ.thaw),
      Env.FrzCarry.walk hr (by simp [Value.IsContentContainer]) hw
        (fun p hp => by rw [ha]; exact hp),
      .ofReal (Env.KillStepsCarryV.outerWrapAt_unc hk hr hw hrc hwP (hctx Ξ.thaw) hunc'), Env.AnchCarryP_m155I.of_envWrite_m167B hr hw
        (fun _ _ _ _ hrd hwr => Value.AnchRootStep_m167B.fold hrd hwr)
        (fun p hp => by rw [ha]; exact hp)⟩
    (Env.OuterFormsCarry.touchOpen_TODO
      (.outerWrapAtUnc hD hk hr hw hwfv hP hrc hwP hh ha hcrossH))

/-! ### `KillCarry` is antitone in the frozen sets (R24.1 fallback (ii)) -/

/-- **The outer-view carry for larger frozen sets**: a pair tracked at `Φ'` is tracked at `Φ` by
    one of its two members alone; each half is carried at `Φ` and the halves recombine.
    Prepared, unused (round 19, `reports/bc3-w1-r19.md`): to be wired by the
    `PreparedReorgFrameResult`/`OutcomeFrame` threading. -/
theorem Env.KillStepsCarryV.antitone {L Φ Φ' : Nat → Finset Lifetime} {Ξ Ξ' : BC.LftCtx}
    {Ω Ω' : Env} (h : Env.KillStepsCarryV D Δ L Φ Ξ Ω Ξ' Ω') (hΦ : ∀ k, Φ k ⊆ Φ' k) :
    Env.KillStepsCarryV D Δ L Φ' Ξ Ω Ξ' Ω' := by
  refine ⟨fun k Z F hZ hF hsrc => ?_, fun k F hF hsrc =>
    h.2 k F (hF.trans (Finset.sdiff_subset_sdiff subset_rfl (hΦ k))) hsrc⟩
  have h₁ := h.1 k (Z \ Φ' k) F (Finset.sdiff_subset.trans hZ) hF (hsrc.mono
    (fun α₀ a hp => ⟨(Finset.mem_sdiff.mp hp.1).1, hp.2.1, .inl (Finset.mem_sdiff.mp hp.1).2⟩)
    (BC.Ctx.Le.refl _))
  have h₂ := h.1 k Z (F \ Φ' k) hZ (Finset.sdiff_subset.trans hF) (hsrc.mono
    (fun α₀ a hp => ⟨hp.1, (Finset.mem_sdiff.mp hp.2.1).1, .inr (Finset.mem_sdiff.mp hp.2.1).2⟩)
    (BC.Ctx.Le.refl _))
  refine (h₁.or h₂).mono (fun α₀ a hp => ?_) (BC.Ctx.Le.refl _)
  rcases hp.2.2 with hn | hn
  · exact .inl ⟨Finset.mem_sdiff.mpr ⟨hp.1, hn⟩, hp.2.1, .inl fun hm => hn (hΦ k hm)⟩
  · exact .inr ⟨hp.1, Finset.mem_sdiff.mpr ⟨hp.2.1, hn⟩, .inr fun hm => hn (hΦ k hm)⟩

/-- **`KillCarry` for larger frozen sets** (fewer tracked lifetimes).
    Prepared, unused (round 19, `reports/bc3-w1-r19.md`): to be wired by the
    `PreparedReorgFrameResult`/`OutcomeFrame` threading. -/
theorem Env.KillCarry.antitone {L Φ Φ' : Nat → Finset Lifetime} {Ξ Ξ' : BC.LftCtx}
    {Ω Ω' : Env} (h : Env.KillCarry D Δ L Φ Ξ Ω Ξ' Ω') (hΦ : ∀ k, Φ k ⊆ Φ' k) :
    Env.KillCarry D Δ L Φ' Ξ Ω Ξ' Ω' :=
  ⟨fun k F hF => h.steps k F (hF.trans (Finset.sdiff_subset_sdiff subset_rfl (hΦ k))),
    h.reveal.mono fun k => Finset.sdiff_subset_sdiff subset_rfl (hΦ k), h.frz,
    Env.KillStepsCarryV.antitone h.stepsV hΦ, h.outer, h.anch⟩

end BorrowCheck.LLBCA.Call
