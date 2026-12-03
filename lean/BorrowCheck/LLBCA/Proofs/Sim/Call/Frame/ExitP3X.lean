module

public import BorrowCheck.LLBCA.Proofs.Sim.Call.Frame.RbHiddenEqExit418
public import BorrowCheck.LLBCA.Proofs.Sim.Call.Frame.TrackedUncrossableXEval
public import BorrowCheck.LLBCA.Proofs.Sim.Call.Frame.SkelKit
public import BorrowCheck.LLBCA.Proofs.Sim.Reorg.EndLifetimes.ExitKillCarry
public import BorrowCheck.LLBCA.Proofs.Sim.Reorg.EndLifetimes.EndKitExit216
public import BorrowCheck.LLBCA.Proofs.Sim.Call.Frame.RFormsExit315
public import BorrowCheck.LLBCA.Proofs.Sim.Reorg.EndLifetimes.SlrCarry453

/-!
# P3 at exposed borrows across the End exit's walk steps (round m34)

The P3-X (`Env.TrackedUncrossableX`, P3 restricted to exposed borrows) transports of the End
exit pass, the twins of the P3 (`Env.TrackedUncrossable`) transports of `ExitKillCarry.lean`,
`ExitLive.lean`, `WrapV.lean` and `ExitWrapDR.lean`, on w1's P3-X write kit
(`TrackedUncrossableXCore.lean`, `TrackedUncrossableXEval.lean`):
* the pins of policy P, DEMOTE and WRAP-DR write a node no box/borrow path and no folded spine
  passes (`Env.TrackedUncrossableX.envWrite_leaf_m23`); the terminal WRAP a `⊥`
  (`envWrite_bot_m23`); WRAP-V a virtual mutable loan (`envWrite_insert_noSpine_m23`);
* NORM and ActNORM rewrite a mutable borrow's view with the same walk head
  (`envWrite_same_m23`);
* LOWER and ActLOWER change an anchor's types up to skeleton only (a folded value's header
  lifetimes, an activated reserved loan's future type): the exposure pulls back through the
  skeleton kit (`Value.BelowBotD.write_skel_tuD`, `Value.InArlArbContent.write_skel_tuD`), so
  the twin `Env.TrackedUncrossableX.envWrite_sameSkel_m34w4` of `envWrite_sameH_m23` takes
  `Value.AnchorHeadSkelTuD` for `Value.AnchorHeadEqTuD`.

Proof-only; no rule, invariant or definition of the simulation is changed.
-/

@[expose] public section

namespace BorrowCheck.LLBCA

variable {D : BC.DeclCtx}

/-! ### The skeleton twin of the same-head write -/

/- Round m252B: `Value.ExposedMB.write_back_skel_m34w4` moved, unchanged, to
   `Call/Frame/MembersExitPass252.lean`. -/

/-- **P3-X across a same-children rewrite changing anchor types up to skeleton** (the twin of
    `Env.TrackedUncrossableX.envWrite_sameH_m23` with `Value.AnchorHeadSkelTuD`): the crossing
    pulls back as there, the exposure by `Value.ExposedMB.write_back_skel_m34w4`. -/
theorem Env.TrackedUncrossableX.envWrite_sameSkel_m34w4 {L Φ : Nat → Finset Lifetime}
    {Ω Ω' : Env} {π : Path} {u x : Value} (hP3 : Env.TrackedUncrossableX D L Φ Ω)
    (hr : EnvRead Ω π u) (hw : EnvWrite Ω π x Ω') (hc : ∀ e, x.childAt e = u.childAt e)
    (hB : ∀ Y, x.BoxBorrowAlong Y → u.BoxBorrowAlong Y)
    (hS : ∀ Y, x.FoldedSpineAlong Y → u.FoldedSpineAlong Y)
    (hK : ∀ T n αs' θ₀' τs vs ηs ζ φ, x = .adt T n false (some (αs', θ₀')) τs vs ηs ζ φ →
      ∃ αs θ₀, u = .adt T n false (some (αs, θ₀)) τs vs ηs ζ φ)
    (hM : ∀ ℓ α₀ α τ_p_0 τ_p w, x ≠ .mutBorrow ℓ α₀ α τ_p_0 τ_p w)
    (hH : Value.WalkHeadEqTuD u x) (hA : Value.AnchorHeadSkelTuD u x) :
    Env.TrackedUncrossableX D L Φ Ω' := by
  obtain ⟨p, W⟩ := π
  cases hw with
  | @base root out hl hwr hΩ =>
  cases hr with
  | base hl' hrd =>
  rw [hl] at hl'
  cases hl'
  obtain ⟨⟨b, root₀⟩, hget, hroot⟩ := Option.map_eq_some_iff.mp hl
  change root₀ = root at hroot
  subst hroot hΩ
  refine hP3.update_m23 hget fun k x' _ S ℓ α₀ α τ_p_0 τ_p w hrr htr hx hcr => ?_
  have hcr₀ := Value.WrapCrossableAt.write_back_same hrd hwr hc
    (Value.boxBorrowIteAlong_of_same hc hB hS) hS hK hcr
  obtain ⟨α₁, w₀, hr₀, hα⟩ := Write.mutBorrow_read_back_same hrd hwr hc
    (fun ℓ' a₀ a τ₁ τ₂ w' he => absurd he (hM ℓ' a₀ a τ₁ τ₂ w')) hrr
  refine ⟨S, ℓ, α₀, α₁, τ_p_0, τ_p, w₀, hr₀, ?_,
    hx.write_back_skel_m34w4 hrd hwr hS hH hA, hcr₀⟩
  rcases hα with rfl | rfl
  · exact htr
  · exact absurd (Read.det hwr.readback hrr) (hM ℓ α₀ α τ_p_0 τ_p w)

/-! ### The node rewrites of the live cascade -/

/-- P3-X across a node write at a full path of a binding, with the side conditions of
    `Env.TrackedUncrossableX.envWrite_same_m23` (the twin of `Env.TrackedUncrossable.nodeWrite`). -/
theorem Env.TrackedUncrossableX.nodeWrite_m34w4 {L Φ : Nat → Finset Lifetime}
    {Ω : Env} {i : Nat} {b : BC.Binder} {root out u x : Value} {R : PathElems}
    (hP3 : Env.TrackedUncrossableX D L Φ Ω) (hget : Ω.bindings[i]? = some (b, root))
    (hr : Read root R u) (hw : Write root R x out)
    (hc : ∀ e, x.childAt e = u.childAt e)
    (hB : ∀ Y, x.BoxBorrowAlong Y → u.BoxBorrowAlong Y)
    (hS : ∀ Y, x.FoldedSpineAlong Y → u.FoldedSpineAlong Y)
    (hK : ∀ T n h τs vs ηs ζ φ, x = .adt T n false h τs vs ηs ζ φ → u = x)
    (hM : ∀ ℓ α₀ α τ_p_0 τ_p w, x = .mutBorrow ℓ α₀ α τ_p_0 τ_p w →
      ∃ α₁, u = .mutBorrow ℓ α₀ α₁ τ_p_0 τ_p w)
    (hview : ∀ (k : Nat) (ℓ : LoanId) (α₀ : Lifetime) (α α₁ : Option Lifetime)
      (τ_p_0 τ_p : BC.Ty) (w : Value), x = .mutBorrow ℓ α₀ α τ_p_0 τ_p w →
      u = .mutBorrow ℓ α₀ α₁ τ_p_0 τ_p w → (∃ a, α = some a ∧ a ∈ L k ∧ a ∉ Φ k) →
      (α₀ ∈ L k ∧ α₀ ∉ Φ k) ∨ ∃ a, α₁ = some a ∧ a ∈ L k ∧ a ∉ Φ k)
    (hH : Value.WalkHeadEqTuD u x) (hA : Value.AnchorHeadEqTuD u x) :
    Env.TrackedUncrossableX D L Φ (Ω.update i out) := by
  have hl : Ω.lookup i = some root := by simp [Env.lookup, hget]
  exact hP3.envWrite_same_m23 (π := ⟨i, R⟩) (.base hl hr) (.base hl hw rfl) hc hB hS hK hM hview
    hH hA

/-- P3-X across the write at a full path of a binding of a node that no box/borrow path and no
    folded spine passes, and that is neither a folded value nor a mutable borrow
    (`Env.TrackedUncrossableX.envWrite_leaf_m23`). -/
theorem Env.TrackedUncrossableX.leafWrite_m34w4 {L Φ : Nat → Finset Lifetime}
    {Ω : Env} {i : Nat} {b : BC.Binder} {root out x : Value} {R : PathElems}
    (hP3 : Env.TrackedUncrossableX D L Φ Ω) (hget : Ω.bindings[i]? = some (b, root))
    (hw : Write root R x out) (hxB : ∀ e Y, ¬ x.BoxBorrowIteAlong (e :: Y))
    (hxS : ∀ e Y, ¬ x.FoldedSpineAlong (e :: Y))
    (hxK : ∀ T n αs θ₀ τs vs ηs ζ φ, x ≠ .adt T n false (some (αs, θ₀)) τs vs ηs ζ φ)
    (hxM : ∀ ℓ α₀ α τ_p_0 τ_p w, x ≠ .mutBorrow ℓ α₀ α τ_p_0 τ_p w) :
    Env.TrackedUncrossableX D L Φ (Ω.update i out) := by
  have hl : Ω.lookup i = some root := by simp [Env.lookup, hget]
  exact hP3.envWrite_leaf_m23 (π := ⟨i, R⟩) (.base hl hw rfl) hxB hxS hxK hxM

/-- P3-X across a NORM / ActNORM of a mutable borrow's view to `∅` (the twin of
    `Env.TrackedUncrossable.mbNone`): same children, spines and walk head, and the new view is
    not tracked. -/
theorem Env.TrackedUncrossableX.mbNone_m34w4 {L Φ : Nat → Finset Lifetime}
    {Ω : Env} {i : Nat} {b : BC.Binder} {root out : Value} {R : PathElems} {ℓ : LoanId}
    {α₀ : Lifetime} {α : Option Lifetime} {τ_p_0 τ_p : BC.Ty} {w : Value}
    (hP3 : Env.TrackedUncrossableX D L Φ Ω) (hget : Ω.bindings[i]? = some (b, root))
    (hr : Read root R (.mutBorrow ℓ α₀ α τ_p_0 τ_p w))
    (hw : Write root R (.mutBorrow ℓ α₀ none τ_p_0 τ_p w) out) :
    Env.TrackedUncrossableX D L Φ (Ω.update i out) := by
  refine hP3.nodeWrite_m34w4 hget hr hw (fun e => Value.childAt_mutBorrow_view e)
    (fun Y hY => ?_) (fun Y hY => ?_) (fun _ _ _ _ _ _ _ _ he => by cases he)
    (fun _ _ _ _ _ _ he => ?_) (fun _ _ _ _ _ _ _ _ he _ ha => ?_)
    Value.walkHeadEq_mutBorrow_tuD
    (Value.AnchorHeadEqTuD.of_not_tuD (fun _ _ _ _ _ _ _ _ _ he => by cases he)
      (fun _ _ _ _ _ he => by cases he) (fun _ _ _ _ _ _ he => by cases he))
  · cases Y with
    | nil => simp [Value.BoxBorrowAlong]
    | cons e Y =>
        cases e with
        | deref => simpa [Value.BoxBorrowAlong] using hY
        | _ => simp [Value.BoxBorrowAlong] at hY
  · cases Y with
    | nil => simp [Value.FoldedSpineAlong]
    | cons e Y =>
        cases e with
        | deref => simpa [Value.FoldedSpineAlong] using hY
        | _ => simp [Value.FoldedSpineAlong] at hY
  · simp only [Value.mutBorrow.injEq] at he
    obtain ⟨rfl, rfl, -, rfl, rfl, rfl⟩ := he
    exact ⟨α, rfl⟩
  · simp only [Value.mutBorrow.injEq] at he
    obtain ⟨-, -, rfl, -⟩ := he
    obtain ⟨a, ha, -⟩ := ha
    cases ha

/-- P3-X across a demotion of a reserved loan (P-DEMOTE): `RL(false)` is passed by no
    box/borrow path and no folded spine. -/
theorem Env.TrackedUncrossableX.demote_m34w4 {L Φ : Nat → Finset Lifetime}
    {Ω : Env} {i : Nat} {b : BC.Binder} {root out : Value} {R : PathElems} {ℓ : LoanId}
    {α₀ : Lifetime} {τ_p : BC.Ty} {v_c : Value} {β₀ : Lifetime} {β : Option Lifetime}
    {τ_f : BC.Ty} {τs_f : List BC.Ty}
    (hP3 : Env.TrackedUncrossableX D L Φ Ω) (hget : Ω.bindings[i]? = some (b, root))
    (hw : Write root R (.resLoan false ℓ α₀ none τ_p v_c true β₀ β τ_f τs_f) out) :
    Env.TrackedUncrossableX D L Φ (Ω.update i out) :=
  hP3.leafWrite_m34w4 hget hw (fun _ _ h => by simp [Value.BoxBorrowIteAlong] at h)
    (fun _ _ h => by simp [Value.FoldedSpineAlong] at h)
    (fun _ _ _ _ _ _ _ _ _ h => by cases h) (fun _ _ _ _ _ _ h => by cases h)

/-- **P3-X across a step of the End exit's live cascade**, in any frame: NORM and ActNORM by
    `Env.TrackedUncrossableX.mbNone_m34w4`, DEMOTE by `demote_m34w4`, LOWER and ActLOWER by the
    skeleton twin `envWrite_sameSkel_m34w4` (`Value.headSkel_adtHeader_tuD`,
    `Value.headSkel_arlFuture_tuD`). -/
theorem Env.exitCascadeStep_tuX {Δ : TyVarCtx} {Γ : BC.LftCtx} {Ω Ω' : Env}
    (h : Env.ExitCascadeStep D Δ Γ Ω Ω') (L Φ : Nat → Finset Lifetime)
    (hP3 : Env.TrackedUncrossableX D L Φ Ω) : Env.TrackedUncrossableX D L Φ Ω' := by
  obtain ⟨i, hL | hN | hA | hAL | hDm | hNR | hAD | hAH | hSA | hNU | hAM | hAU | hAR⟩ := h
  rotate_right 1
  · /- round m483A: ActNRAISE (current frame) -/
    obtain ⟨x, root, out, Q, u, c, c', τ_s, S, T, n, αs, αs', θ, τs, τs', vs, ηs, φ, T_d,
      -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, hcur, -, rfl⟩ := hAR
    exact hP3.of_outFrames_eq (Env.outFrames_update_of_lt Ω i out hcur)
  rotate_right 2
  · obtain ⟨x, root, out, Q, u, c, τ_s, ℓ, ρ, hget, hcur, -, -, -, -, -, -, -, -, -, -, -,
      rfl⟩ := hAM.pos_m475B
    exact hP3.of_outFrames_eq (Env.outFrames_update_of_lt Ω i out hcur)
  rotate_right 1
  · obtain ⟨x, root, out, Q, T, n, αs, θ₀, τs, vs, ηs, ζ, φ, k, hk, P, T₁, n₁, h₁, τs₁, vs₁, φ₁,
      T_d₁, f', -, -, -, -, -, -, -, -, -, -, -, -, hcur, -, rfl⟩ := hNU
    exact hP3.of_outFrames_eq (Env.outFrames_update_of_lt Ω i out hcur)
  · obtain ⟨x, root, out, Q, u, c, c', τ_s, S, T, n, hd, τs, vs, φ, T_d,
      -, -, -, -, -, -, -, -, -, -, -, -, -, -, hcur, -, rfl⟩ := hAU
    exact hP3.of_outFrames_eq (Env.outFrames_update_of_lt Ω i out hcur)
  rotate_right 4
  · obtain ⟨x, root, out, Q, T, n, αs, θ₀, τs, vs, ηs, ζ, φ, k, hk, P, T₁, n₁, αs₁, αs'₁, θ₁, τs₁,
      τs'₁, vs₁, ηs₁, φ₁, f', -, -, -, -, -, -, -, -, -, -, -, -, -, -, hcur, -, rfl⟩ := hNR
    exact hP3.of_outFrames_eq (Env.outFrames_update_of_lt Ω i out hcur)
  · obtain ⟨x, root, out, Q, P, u, c, c', τ_s, ℓ, α₀, α, τ_p, v_c, vis, β₀, β, τ_f, τs, hget, -,
      -, -, -, -, -, -, -, hwAll, -, -, rfl⟩ := hAD.pos_m339A
    exact hP3.demote_m34w4 hget hwAll
  · obtain ⟨x, root, out, Q, S, u, c, c', τ_s, ℓ, γ, w, hget, -, -, -, -, -, -, -, hrAll,
      hwAll, -, rfl⟩ := hAH.pos
    refine hP3.nodeWrite_m34w4 hget hrAll hwAll (fun e => Value.childAt_shrHide_m356B e)
      (fun Y hY => ?_) (fun _ hY => Value.foldedSpineAlong_shrHide_m356B hY)
      (fun _ _ _ _ _ _ _ _ he => by cases he) (fun _ _ _ _ _ _ he => by cases he)
      (fun _ _ _ _ _ _ _ _ he => by cases he) Value.walkHeadEq_shrHide_m356B
      Value.anchorHeadEq_shrLoan_m356B
    rw [Value.boxBorrowAlong_shrLoan_m356B hY]
    trivial
  · obtain ⟨x, root, out, Q, S, u, c, c', τ_s, a, τ_p, τ_c, β, τ_f, τ'_f, c₁, -, -, -, -, -, -,
      -, -, -, -, -, hcur, -, rfl⟩ := hSA.pos
    exact hP3.of_outFrames_eq (Env.outFrames_update_of_lt Ω i out hcur)
  · obtain ⟨x, root, out, Q, T, n, αs, θ₀, τs, vs, ηs, ζ, φ, k, hk, P, T₁, n₁, αs₁, αs'₁, θ₁,
      τs₁, vs₁, ηs₁, φ₁, T_d₁, hlen₁, f', hget, -, hrK, hwK, -, -, hrc, hwP, -, -, -, -, -, -,
      rfl⟩ := hL
    obtain ⟨hr, hw⟩ := Call.Env.fieldWrite_full hk hrK hwK hrc hwP
    obtain ⟨hH, -, hA, -⟩ := Value.headSkel_adtHeader_tuD (T := T₁) (k := n₁) (αs := αs₁)
      (αs' := αs'₁) (θ := θ₁) (τs := τs₁) (vs := vs₁) (ηs := ηs₁) (φ := φ₁)
    have hl : Ω.lookup i = some root := by simp [Env.lookup, hget]
    refine hP3.envWrite_sameSkel_m34w4 (π := ⟨i, Q ++ .field k :: P⟩) (.base hl hr)
      (.base hl hw rfl)
      (fun e => by cases e with | var | loan | cycle | deref | field _ | ifThenElse | bot => rfl)
      (fun Y hY => ?_) (fun Y hY => ?_) (fun _ _ _ _ _ _ _ _ _ he => ?_)
      (fun _ _ _ _ _ _ he => by cases he) hH hA
    · cases Y with
      | nil => simp [Value.BoxBorrowAlong]
      | cons e Y => simp [Value.BoxBorrowAlong] at hY
    · cases Y with
      | nil => simp [Value.FoldedSpineAlong]
      | cons e Y =>
          cases e with
          | field j => simpa [Value.FoldedSpineAlong] using hY
          | _ => simp [Value.FoldedSpineAlong] at hY
    · simp only [Value.adt.injEq] at he
      obtain ⟨rfl, rfl, -, -, rfl, rfl, rfl, rfl, rfl⟩ := he
      exact ⟨αs₁, θ₁, rfl⟩
  · obtain ⟨x, root, out, Q, T, n, αs, θ₀, τs, vs, ηs, ζ, φ, k, hk, P, ℓ, α₀, α, τ_p_0, τ_p, w,
      f', act, hget, hQ, hrK, hwK, -, hP, -, hrc, hwP, -, -, -, rfl⟩ := hN.toF
    obtain ⟨hr, hw⟩ := Call.Env.fieldWrite_full hk hrK hwK hrc hwP
    exact hP3.mbNone_m34w4 hget hr hw
  · obtain ⟨x, root, out, Q, u, c, c', τ_s, P, ℓ, α₀, α, τ_p_0, τ_p, w, hget, hQ, hrK, hwK, hs,
      hc, -, hP, hrc, hwP, -, -, -, -, rfl⟩ := hA
    obtain ⟨hr, hw, -⟩ := Env.ActNormStep.readWrite hrK hwK hs hc hrc hwP
    exact hP3.mbNone_m34w4 hget hr hw
  · obtain ⟨x, root, out, Q, T, n, αs, θ₀, τs, vs, ηs, ζ, φ, k, hk, P, a, τ_p, τ_c, β, τ_f, τ'_f,
      c, f', hget, hQ, hrK, hwK, -, hP, hrc, hwP, -, -, -, -, -, -, -, ⟨herase, -⟩, rfl⟩ := hAL
    obtain ⟨hr, hw⟩ := Call.Env.fieldWrite_full hk hrK hwK hrc hwP
    have hsk : τ'_f.skelTuD = τ_f.skelTuD := by
      rw [← BC.Ty.skel_eraseLifetimes_tuD τ'_f, herase, BC.Ty.skel_eraseLifetimes_tuD]
    obtain ⟨hH, -, hA, -⟩ := Value.headSkel_arlFuture_tuD (a := a) (β := β) (τ_p := τ_p)
      (τ_c := τ_c) (c := c) hsk
    have hl : Ω.lookup i = some root := by simp [Env.lookup, hget]
    refine hP3.envWrite_sameSkel_m34w4 (π := ⟨i, Q ++ .field k :: P⟩) (.base hl hr)
      (.base hl hw rfl)
      (fun e => by cases e with | deref | loan | bot | var | cycle | field | ifThenElse => rfl)
      (fun Y hY => ?_) (fun Y hY => ?_) (fun _ _ _ _ _ _ _ _ _ he => by cases he)
      (fun _ _ _ _ _ _ he => by cases he) hH hA
    · cases Y with
      | nil => simp [Value.BoxBorrowAlong]
      | cons e Y => simp [Value.BoxBorrowAlong] at hY
    · cases Y with
      | nil => simp [Value.FoldedSpineAlong]
      | cons e Y =>
          cases e with
          | loan => simpa [Value.FoldedSpineAlong] using hY
          | _ => simp [Value.FoldedSpineAlong] at hY
  · obtain ⟨x, root, out, Q, T, n, αs, θ₀, τs, vs, ηs, ζ, φ, k, hk, P, ℓ, α₀, β₀, α, β, τ_p, v_c,
      vis, τ_f, τs_f, f', hget, hQ, hrK, hwK, -, hP, hrc, hwP, -, -, -, -, -, rfl⟩ := hDm.toF
    obtain ⟨-, hw⟩ := Call.Env.fieldWrite_full hk hrK hwK hrc hwP
    exact hP3.demote_m34w4 hget hw

/-- **P3-X along the End exit's live cascade.** -/
theorem Env.exitCascade_tuX {Δ : TyVarCtx} {Γ : BC.LftCtx} {Ω Ω₁ : Env}
    (h : Relation.ReflTransGen (Env.ExitCascadeStep D Δ Γ) Ω Ω₁) (L Φ : Nat → Finset Lifetime)
    (hP3 : Env.TrackedUncrossableX D L Φ Ω) : Env.TrackedUncrossableX D L Φ Ω₁ := by
  induction h with
  | refl => exact hP3
  | tail _ hs ih => exact Env.exitCascadeStep_tuX hs L Φ ih

/-! ### The pins and the terminal steps

The pins' twin `Env.TrackedUncrossableX.pinStable` is in `ExitLive.lean` (round m50). -/

/-- **P3-X across the End exit's terminal WRAP**: the wrapped node becomes a `⊥`
    (`Env.TrackedUncrossableX.envWrite_bot_m23`). -/
theorem Env.ExitWrapStep.tuX {Δ : TyVarCtx} {Γ : BC.LftCtx} {Ω Ω' : Env}
    (h : Env.ExitWrapStep D Δ Γ Ω Ω') (L Φ : Nat → Finset Lifetime)
    (hP3 : Env.TrackedUncrossableX D L Φ Ω) : Env.TrackedUncrossableX D L Φ Ω' := by
  rcases h with hA | hF | hC
  · obtain ⟨i, x, root, out, Q, u, c, c', τ_s, P, n, τ_b, hget, -, hrK, hwK, hs, hc, -, -, hrc,
      hwP, -, -, -, -, -, -, -, -, -, -, -, rfl⟩ := hA
    obtain ⟨-, hw, -⟩ := Env.ActNormStep.readWrite hrK hwK hs hc hrc hwP
    have hl : Ω.lookup i = some root := by simp [Env.lookup, hget]
    exact hP3.envWrite_bot_m23 (π := ⟨i, _⟩) (.base hl hw rfl)
  · obtain ⟨i, x, root, out, Q, T, n, αs, θ₀, τs, vs, ηs, ζ, φ, k, hk, P, c, τ_b, A, f', hget, -,
      hrK, hwK, -, -, hrc, hwP, -, -, -, -, -, -, -, -, -, rfl⟩ := hF
    obtain ⟨-, hw⟩ := Call.Env.fieldWrite_full hk hrK hwK hrc hwP
    have hl : Ω.lookup i = some root := by simp [Env.lookup, hget]
    exact hP3.envWrite_bot_m23 (π := ⟨i, _⟩) (.base hl hw rfl)
  · obtain ⟨i, x, root, out, Q, T, n, αs, θ₀, τs, vs, ηs, ζ, φ, k, hk, P, c, τ_b, f', hget, -, -,
      hrK, hwK, -, ⟨-, hrc, hwP, -⟩, -, -, -, rfl⟩ := hC
    obtain ⟨-, hw⟩ := Call.Env.fieldWrite_full hk hrK hwK hrc hwP
    have hl : Ω.lookup i = some root := by simp [Env.lookup, hget]
    exact hP3.envWrite_bot_m23 (π := ⟨i, _⟩) (.base hl hw rfl)

/-- **P3-X across WRAP-V**: the inserted `VML(ρ, ρ, n, τ_N, [])` has the single child `n` and is
    passed by no folded spine (`Env.TrackedUncrossableX.envWrite_insert_noSpine_m23`). -/
theorem Env.ExitWrapVStep.tuX {Δ : TyVarCtx} {Γ : BC.LftCtx} {Ω Ω' : Env}
    (h : Env.ExitWrapVStep D Δ Γ Ω Ω') (L Φ : Nat → Finset Lifetime)
    (hP3 : Env.TrackedUncrossableX D L Φ Ω) : Env.TrackedUncrossableX D L Φ Ω' := by
  obtain ⟨i, x, root, out, W, n, ρ, τ_N, hget, hr, hw, rfl⟩ :
      ∃ (i : Nat) (x : String) (root out : Value) (W : PathElems) (n : Value) (ρ : Lifetime)
        (τ_N : BC.Ty), Ω.bindings[i]? = some (.named x, root) ∧ Read root W n ∧
        Write root W (.virtualMutLoan ρ ρ n τ_N []) out ∧ Ω' = Ω.update i out := by
    rcases h with ⟨i, x, root, out, Q, u, c, c', τ_s, P, n, ρ, τ_N, hget, -, hrK, hwK, hs, hc, -,
      -, hrc, hwP, -, -, -, -, -, -, -, -, -, -, rfl⟩ | h
    · obtain ⟨hr, hw, -⟩ := Env.ActNormStep.readWrite hrK hwK hs hc hrc hwP
      exact ⟨i, x, root, out, _, n, ρ, τ_N, hget, hr, hw, rfl⟩
    · /- round m350B: the fold-field arm -/
      obtain ⟨i, x, root, out, W, n, ρ, τ_N, -, hget, hr, hw, rfl⟩ := h.envWrite
      exact ⟨i, x, root, out, W, n, ρ, τ_N, hget, hr, hw, rfl⟩
  have hl : Ω.lookup i = some root := by simp [Env.lookup, hget]
  exact hP3.envWrite_insert_noSpine_m23 (π := ⟨i, _⟩) (e₀ := .loan) (.base hl hr)
    (.base hl hw rfl) rfl
    (fun e d hd => by
      cases e with
      | loan =>
          simp only [Value.childAt, Option.some.injEq] at hd
          exact ⟨rfl, hd.symm⟩
      | var | deref | cycle | bot | field | ifThenElse => simp [Value.childAt] at hd)
    (fun e _ h => by
      cases e with
      | var | deref | loan | cycle | bot | field | ifThenElse => exact (show False from h).elim)
    (fun e _ h => by
      cases e with
      | var | deref | loan | cycle | bot | field | ifThenElse => exact (show False from h).elim)
    (fun _ _ _ _ _ _ _ _ _ he => by cases he) (fun _ _ _ _ _ _ he => by cases he)

/-- **P3-X across WRAP-DR** (W-DR): the new dead borrow (`DMB(β, …, some n)` or
    `DSB(β, …, some n)`) is passed by no box/borrow path and no folded spine
    (`Env.TrackedUncrossableX.envWrite_leaf_m23`). -/
theorem Env.ExitWrapDRStep.tuX {Δ : TyVarCtx} {Γ : BC.LftCtx} {Ω Ω' : Env}
    (h : Env.ExitWrapDRStep D Δ Γ Ω Ω') (L Φ : Nat → Finset Lifetime)
    (hP3 : Env.TrackedUncrossableX D L Φ Ω) : Env.TrackedUncrossableX D L Φ Ω' := by
  have hleaf : ∀ {i : Nat} {b : BC.Binder} {root out d M : Value} {R : PathElems},
      Ω.bindings[i]? = some (b, root) → d.DeadWrapOf M → Write root R d out →
      Env.TrackedUncrossableX D L Φ (Ω.update i out) := by
    intro i b root out d M R hget hdw hw
    rcases hdw with ⟨_, _, _, rfl⟩ | ⟨_, _, rfl⟩
    · exact hP3.leafWrite_m34w4 hget hw (fun _ _ h => by simp [Value.BoxBorrowIteAlong] at h)
        (fun _ _ h => by simp [Value.FoldedSpineAlong] at h)
        (fun _ _ _ _ _ _ _ _ _ h => by cases h) (fun _ _ _ _ _ _ h => by cases h)
    · exact hP3.leafWrite_m34w4 hget hw (fun _ _ h => by simp [Value.BoxBorrowIteAlong] at h)
        (fun _ _ h => by simp [Value.FoldedSpineAlong] at h)
        (fun _ _ _ _ _ _ _ _ _ h => by cases h) (fun _ _ _ _ _ _ h => by cases h)
  rcases h with ⟨i, x, root, out, Q, u, c, c', τ_s, P, M, d, hget, -, hrK, hwK, hs, hc, -, -, hrM,
      hdw, hwP, -, -, -, -, -, -, -, -, rfl⟩ |
    ⟨i, x, root, out, Q, T, n, αs, θ₀, τs, vs, ηs, ζ, φ, k, hk, P, f', M, d, hget, -, hrK, hwK, -,
      -, hrM, hdw, hwP, -, -, -, -, -, -, -, rfl⟩
  · obtain ⟨-, hw, -⟩ := Env.ActNormStep.readWrite hrK hwK hs hc hrM hwP
    exact hleaf hget hdw hw
  · obtain ⟨-, hw⟩ := Call.Env.fieldWrite_full hk hrK hwK hrM hwP
    exact hleaf hget hdw hw

end BorrowCheck.LLBCA

namespace BorrowCheck.LLBCA.Call

/-- **Every End-exit live step carries the caller kill-steps** (`Ar := True`;
    `reports/bc3-inv-l72-flip.md` §2.2–§2.4, option (A)): the live step of `Env.exitLiveStep` (the
    walk, its cascade, then a PIN or the terminal WRAP), run with the `endable` evidence `hend` of
    the roots in `E` (`S` empty), as `end_pins_exit_carry_of`. The kit conjunct is kept as by
    `Env.exitLiveStep`. Round m50 (worker B): moved here from `ExitKillCarry.lean`; P3-X
    (`Env.TrackedUncrossableX`) is carried, by w4's exit transports above
    (`Env.exitCascade_tuX`, `Env.TrackedUncrossableX.pinStable`, `Env.ExitWrapStep.tuX`,
    `Env.ExitWrapVStep.tuX`, `Env.ExitWrapDRStep.tuX`). Round m118A (`reports/bc3-wI-m115.md`
    Checkpoint 3.1, the split contract `Env.ExitLiveStepCarryE_m115I`): the outer forms for every
    family (`Env.exitCascade_outerForms_m118A`, `Env.exitStep_outerForms_m118A`, the `outer` field of
    the PIN, WRAP-V and WRAP-DR carries); the full carry under ACT-TU⁺ at the source
    (`Env.exitCascade_killCarry`, `Env.exitStep_killCarry` with
    `Env.ExitWrapStepAct.killCarry_actTU_m100A`), ACT-TU⁺ carried by `Env.actTUExitStable_m118A`
    (a theorem since round m120A). Round m128C: the threaded fact is ACT-HF
    (`Env.TrackedActHiddenFree_m124A`), carried by `Env.actHFExitStable_m128C` (both deleted in
    round m133A).
    The former residue `Env.exitStep_outerKillCarry_TODO` is deleted. Round m133A (design KEEP,
    `reports/bc3-wA-m131.md` Checkpoint 5): no fact is threaded; the full carry for the families
    with P3-X at the step's source (`Env.exitCascade_killCarry` with P3-X along the cascade by
    `Env.exitCascadeStep_tuX`, `Env.exitStep_killCarry` with `Env.ExitWrapStepAct.killCarry_m133A`
    at the terminal WRAP). Round m146D: OSV (`Env.OuterStructViews_m146D`) is read by the walk and
    returned at the step's target (`Env.exitCascade_osv_m146D`,
    `Env.OuterStructViews_m146D.pinStable`, `Env.ExitWrapStep.osv_m146D`, `Env.ExitWrapVStep.osv_m146D`,
    `Env.ExitWrapDRStep.osv_m146D`). Round m216A: the End kit `Env.EndKit_m196C` is carried
    (`EndKitExit216.lean`: `exitCascade_m216A`, then `endPins_m216A` / `exitWrap_m216A` /
    `exitWrapV_m224B` / `exitWrapDR_m216A`; their named residues read the rows at the step's
    target; round m224B: WRAP-V has none). Round m252B: the member fact `outer_unexposed`
    (`Env.MembersUnexposed_m210C.exitCascade_m243A`, `pinStable_m243A`, `exitWrap_m243A`,
    `exitWrapV_m243A`, `exitWrapDR_m243A`, `Call/Frame/MembersExitPass252.lean`). Round m315B:
    the tracked-free fact `Env.TrackedFree_m312A` for every family
    (`Env.exitCascade_tf_m315B`, `pinStable_m315B`, `Env.ExitWrapStep.tf_m315B`,
    `Env.ExitWrapVStep.tf_m315B`, `Env.ExitWrapDRStep.tf_m315B`,
    `Call/Frame/TrackedFreeExit315.lean`; removed from the contract in round m364A, way I). Round
    m360A: the stored clause `outer_nf_syn`
    (`Env.exitCascade_nf_m360A`, `Env.OuterNFSyn_m349I.pinStable_m360A`, `Env.ExitWrapStep.nf_m360A`,
    `Env.ExitWrapVStep.nf_m360A`, `Env.ExitWrapDRStep.nf_m360A`, `Call/Frame/OuterNFSynExit360.lean`;
    the chain restored by the kept hidden lifetimes and anchor pairs). Round m367B: the stored
    clause `outer_mb_syn` (`Env.exitCascade_mb_m367B`, `Env.OuterMbSyn_m353I.pinStable_m367B`,
    `Env.ExitWrapStep.mb_m367B`, `Env.ExitWrapVStep.mb_m367B`, `Env.ExitWrapDRStep.mb_m367B`,
    `Call/Frame/OuterMbSynExit367B.lean`; gate and chain read at the step's source, restored by
    the kept hidden lifetimes and anchor pairs). Round m372B: the per-depth clauses
    (`Env.SynStep_m372B`: `Env.exitCascade_synStep_m372B`, `Env.SynStep_m372B.of_pins_m372B`,
    `Env.ExitWrapStep.synStep_m372B`, `Env.ExitWrapVStep.synStep_m372B` at the cascade's state of
    `outer_mb_syn`, `Env.ExitWrapDRStep.synStep_m372B`, `Call/Frame/SynKit372.lean`). -/
theorem Env.exitLiveStepCarryE_all {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : BC.LftCtx}
    (E : String → Prop) (hps : Env.CurAnchPassStable_m207B D Δ Γ E) :
    Env.ExitLiveStepCarryE_m115I D Δ Γ E (fun _ _ => True) := by
  intro Ω hinv hpre hend hdead hod hstar Fz hfz hopf hosv hca hmb hcov
  have hadr : Env.ArlDeadRegionProtOn (fun _ => False) Γ Ω :=
    Env.ArlDeadRegionProtOn.of_false fun _ h => h
  obtain ⟨Ω₁, hch, hfr, -, hM⟩ :=
    Env.exitLiveWalkDR Ω hinv hpre hend hdead hod hstar hadr hfz hopf hosv hca hmb hcov
  obtain ⟨hr, hinv₁, hpre₁, hto, hft, hhid, hanc, hvar, hom⟩ :=
    Env.exitCascade_simInvariantPending hch hinv hpre hfr
  have hD := hinv.core.wellFormedAndLive.declsWf
  have hrl := Env.exitCascade_rlTrueCount_le hD hch
  have hosv₁ : Env.OuterStructViews_m146D Γ Ω₁ := Env.exitCascade_osv_m146D hch hinv.toCore hpre hosv
  have hca₁ : Env.CurAnchHard_m205B Γ E Ω₁ := hps.cascade hch hinv hpre hfr hca
  /- round m437A: the walk's cover along the cascade -/
  have hcov₁ : Env.WalkCov_m437A D Δ Γ E Ω₁ := Env.exitCascade_cov_m437A hch hinv.toCore hpre hcov
  /- round m252B: the member fact along the cascade (anchors kept); round m262B: P3-N for every
     family -/
  have hU₁ : ∀ L Φ : Nat → Finset Lifetime,
      Env.TrackedUnexposed D L Φ Ω → Env.TrackedUnexposed D L Φ Ω₁ :=
    fun L Φ h => Env.exitCascade_tuN_m243A hch L Φ h
  /- round m360A: the stored clause `outer_nf_syn` along the cascade (its chain read at the
     cascade's start, restored by the kept hidden lifetimes and anchor pairs) -/
  have hN₁ : Env.OuterNFSyn_m349I Γ Ω → Env.OuterNFSyn_m349I Γ Ω₁ := fun h =>
    ((Env.exitCascade_nf_m360A hch h.toInA_m402A).chain_m402A
      (Env.chain_sub_of_iff_m354A (fun a => by rw [hhid]) fun p => by rw [hanc])).toNF_m402A
  /- round m367B: the stored clause `outer_mb_syn` along the cascade (its gate and chain read at
     the cascade's start) -/
  have hB₁ : Env.OuterMbSyn_m353I Γ Ω → Env.OuterMbSynIn_m367B Γ Ω Ω₁ := fun h =>
    Env.exitCascade_mb_m367B hch h.toIn_m367B
  have hB₁' : Env.OuterMbSyn_m353I Γ Ω → Env.OuterMbSyn_m353I Γ Ω₁ := fun h =>
    (hB₁ h).toMb_of_perm_m367B hhid (hanc ▸ List.Perm.refl _)
  /- round m372B: the per-depth clauses along the cascade -/
  have hS₁ : Env.SynStep_m372B Ω Ω₁ := Env.exitCascade_synStep_m372B hch
    (fun x hx => by rw [hhid]; exact hx) fun p hp => by rw [hanc]; exact hp
  /- round m315B (R2-rest): the gated forms along the cascade, then at the live step; their
     premises (P3-N at the selection, the selection hidden) along the cascade -/
  have hctx₁ : Env.hctx Γ Ω₁ = Env.hctx Γ Ω :=
    Env.hctx_congr (fun x => by rw [hhid]) fun p => by rw [hanc]
  have hRF₁ : ∀ (k : Nat) (S H : Finset Lifetime), (∀ x ∈ S, x ∈ Ω.hidden) →
      Env.TrackedUnexposed D (fun _ => S) (Env.exAt_m342 k S) Ω →
      Env.RFormsGE_m315B D Δ k S H (Env.hctx Γ Ω) Ω →
      Env.TrackedUnexposed D (fun _ => S) (Env.exAt_m342 k S) Ω₁ ∧ (∀ x ∈ S, x ∈ Ω₁.hidden) ∧
        Env.RFormsGE_m315B D Δ k S H (Env.hctx Γ Ω₁) Ω₁ := fun k S H hSh hU hR =>
    ⟨Env.exitCascade_tuN_m243A hch _ _ hU, fun x hx => by rw [hhid]; exact hSh x hx,
      hctx₁ ▸ hR.exitCascade_m315B hU hSh hch hinv.toCore hpre⟩
  have hof₁ : ∀ L : Nat → Finset Lifetime, Env.OuterFormsCarry D Δ L Γ Ω Γ Ω₁ := fun L =>
    (Env.exitCascade_outerForms_m118A hch hinv.toCore hpre L).1
  have hkc₁ : ∀ L Φ : Nat → Finset Lifetime,
      Env.TrackedUncrossableX D L Φ Ω → Env.KillCarry D Δ L Φ Γ Ω Γ Ω₁ := fun L Φ hP3 =>
    (Env.exitCascade_killCarry hch hinv.toCore hpre L Φ
      (fun _ _ hs h => Env.exitCascadeStep_tuX hs L Φ h) hP3).1
  have htu₁ : ∀ L Φ : Nat → Finset Lifetime,
      Env.TrackedUncrossableX D L Φ Ω → Env.TrackedUncrossableX D L Φ Ω₁ :=
    fun L Φ h => Env.exitCascade_tuX hch L Φ h
  rcases hM with ⟨π, x, root, ℓ, α₀, τ_p_0, τ_p, v_c, hget, hrr, hpa, hnv, hpin⟩ |
    ⟨Ω₂, hwW, hfr₂⟩ | hlt | ⟨Ω₂, hwvW⟩ | ⟨Ω₂, hwdW⟩
  · obtain ⟨Ω₂, hr₂, hinv₂, hpre₂, hto₂, hft₂, hhid₂, hanc₂, hvar₂, hom₂, hK₂, hkc₂⟩ :=
      Env.exitLivePin hinv₁ hpre₁ hget hrr hpa hnv hpin
    have hrl₂ : Ω₂.rlTrueCount = Ω₁.rlTrueCount :=
      hK₂ _ (Env.rlTrueCount_pinStable Γ Ω₁.rlTrueCount) rfl
    refine ⟨Ω₂, hr.trans hr₂, hinv₂, hpre₂, hto₂.trans hto, hft.trans hft₂, hhid₂.trans hhid,
      hanc₂.trans (hanc ▸ List.Perm.refl _), fun hx => ⟨_, hvar (hvar₂ hx)⟩,
      Env.WalkLt.of_om (by omega) (by omega),
      fun hk => hK₂ _ (Env.ExitKit.pinStable D Δ Γ) (hk.exitCascade hD hch),
      fun hE => (hE.exitCascade_m216A hch hinv.toCore hpre).endPins_m216A hinv₁.toCore hK₂,
      fun L Φ h => hK₂ _ (Env.TrackedUnexposed.pinStable_m243A Γ L Φ) (hU₁ L Φ h),
      fun h => hK₂ _ (Env.OuterNFSyn_m349I.pinStable_m360A Γ Γ) (hN₁ h),
      fun h => hK₂ _ (Env.OuterMbSyn_m353I.pinStable_m367B Γ Γ) (hB₁' h),
      fun h => (hK₂ _ (Env.RbOn_m418B.pinStable Γ Ω.hidden)
        (Env.exitCascade_rb_m418B hch h.toOn_m418B)).toRb fun a ha => by
          rw [hhid₂, hhid] at ha
          exact ha,
      fun _ => hS₁.trans (Env.SynStep_m372B.of_pins_m372B hK₂),
      fun k S H hSh hU hR => by
        have h₂ := hK₂ _ (Env.RFormsGE_m315B.pinStable_m315B D Δ Γ k S H) (hRF₁ k S H hSh hU hR)
        have hctx₂ : Env.hctx Γ Ω₂ = Env.hctx Γ Ω :=
          (Env.hctx_congr (fun x => by rw [hhid₂]) fun p => hanc₂.mem_iff).trans hctx₁
        exact hctx₂ ▸ h₂.2.2,
      hK₂ _ (Env.OuterStructViews_m146D.pinStable Γ) hosv₁, hK₂ _ hps.pin hca₁,
      fun L _ => (hof₁ L).trans (hkc₂ L L Γ).outer,
      fun L Φ hL hP3 => (hkc₁ L Φ hP3).trans (hkc₂ L Φ Γ),
      fun L Φ h => hK₂ _ (Env.TrackedUncrossableX.pinStable D Γ L Φ) (htu₁ L Φ h),
      hK₂ _ (Env.WalkCov_m437A.pinStable D Δ Γ E) hcov₁⟩
  · have hw := hwW.toStep
    obtain ⟨hr₂, hinv₂, hpre₂, hto₂, hft₂, hhid₂, hanc₂, hvar₂, hom₂, hk₂⟩ :=
      Env.exitWrap_simInvariantPending hw hinv₁ hpre₁ hfr₂
    obtain ⟨-, -, -, -, -, -, -, -, -, π, x, root, c, τ_b, Α, hget, hrw, hww, -, -, -,
      -⟩ := hw.facts hinv₁.toCore hpre₁
    have hrl₂ : Ω₂.rlTrueCount = Ω₁.rlTrueCount := EnvWrite.rlTrueCount_wrap hrw hww
    refine ⟨Ω₂, hr.trans hr₂, hinv₂, hpre₂, hto₂.trans hto, hft.trans hft₂, hhid₂.trans hhid,
      (hanc₂.trans hanc) ▸ List.Perm.refl _, fun hx => ?_, Env.WalkLt.of_om (by omega) (by omega),
      fun hk => hk₂ (hk.exitCascade hD hch),
      fun hE => (hE.exitCascade_m216A hch hinv.toCore hpre).exitWrap_m216A hinv₁.toCore hpre₁ hw,
      fun L Φ h => hw.tuN_m243A L Φ (hU₁ L Φ h),
      fun h => ((hw.nf_m360A (hN₁ h).toInA_m402A).chain_m402A
        (Env.chain_sub_of_iff_m354A (fun a => by rw [hhid₂]) fun p => by rw [hanc₂])).toNF_m402A,
      fun h => (hw.mb_m367B (hB₁ h)).toMb_of_perm_m367B (hhid₂.trans hhid)
        ((hanc₂.trans hanc) ▸ List.Perm.refl _),
      fun h => (hw.rb_m418B (Env.exitCascade_rb_m418B hch h.toOn_m418B)).toRb fun a ha => by
        rw [hhid₂, hhid] at ha
        exact ha,
      fun _ => hS₁.trans (hw.synStep_m372B (fun x hx => by rw [hhid₂]; exact hx)
        fun p hp => by rw [hanc₂]; exact hp),
      fun k S H hSh hU hR => by
        obtain ⟨hU₁, hSh₁, hR₁⟩ := hRF₁ k S H hSh hU hR
        have h₂ := hR₁.exitWrap_m315B hU₁ hSh₁ hinv₁.toCore hpre₁ hw
        rwa [hctx₁] at h₂,
      hw.osv_m146D hhid₂ hanc₂ hosv₁,
      hps.wrap hw hinv₁ hpre₁ hfr₂ hca₁,
      fun L _ => (hof₁ L).trans
        (Env.exitStep_outerForms_m118A hinv₁.toCore hpre₁ (.inr hw) L),
      fun L Φ hL hP3 => (hkc₁ L Φ hP3).trans
        (Env.exitStep_killCarry hinv₁.toCore hpre₁ (.inr hw) L Φ),
      fun L Φ h => hw.tuX L Φ (htu₁ L Φ h),
      hwW.cov_m437A hhid₂ hanc₂ hcov₁⟩
    obtain ⟨ρ', hρ'⟩ := hvar₂ hx
    exact ⟨ρ', hvar hρ'⟩
  · exact ⟨Ω₁, hr, hinv₁, hpre₁, hto, hft, hhid, hanc ▸ List.Perm.refl _,
      fun hx => ⟨_, hvar hx⟩, Env.WalkLt.of_rl hlt, fun hk => hk.exitCascade hD hch,
      fun hE => hE.exitCascade_m216A hch hinv.toCore hpre, hU₁, hN₁, hB₁',
      fun h => (Env.exitCascade_rb_m418B hch h.toOn_m418B).toRb fun a ha => by
        rw [hhid] at ha
        exact ha, fun _ => hS₁,
      fun k S H hSh hU hR => hctx₁ ▸ (hRF₁ k S H hSh hU hR).2.2, hosv₁, hca₁,
      fun L _ => hof₁ L, fun L Φ hL hP3 => hkc₁ L Φ hP3, htu₁, hcov₁⟩
  · rcases hwvW.toStep with hwv | hslr
    · -- WRAP-V: `Env.ExitWrapVStep.facts`
      obtain ⟨hr₂, hinv₂, hpre₂, hto₂, hft₂, hhid₂, hanc₂, hvar₂, hk₂, -, hkc₂, -⟩ :=
        hwv.facts hinv₁ hpre₁
      have hom₂ := hwv.openMbCount_lt
      have hrl₂ := hwv.rlTrueCount_eq
      refine ⟨Ω₂, hr.trans hr₂, hinv₂, hpre₂, hto₂.trans hto, hft.trans hft₂, hhid₂.trans hhid,
        (hanc₂.trans hanc) ▸ List.Perm.refl _, fun hx => ?_, Env.WalkLt.of_om (by omega) (by omega),
        fun hk => hk₂ (hk.exitCascade hD hch),
        fun hE => (hE.exitCascade_m216A hch hinv.toCore hpre).exitWrapV_m224B hinv₁.toCore hhid₂
          hanc₂ hwv,
        fun L Φ h => hwv.tuN_m243A L Φ (hU₁ L Φ h),
        fun h => ((hwv.nf_m360A (hB₁' hmb) (hN₁ h).toInA_m402A).chain_m402A
          (Env.chain_sub_of_iff_m354A (fun a => by rw [hhid₂]) fun p => by rw [hanc₂])).toNF_m402A,
        fun h => (hwv.mb_m367B (hB₁ h)).toMb_of_perm_m367B (hhid₂.trans hhid)
          ((hanc₂.trans hanc) ▸ List.Perm.refl _),
        fun h => (hwv.rb_m418B (Env.exitCascade_rb_m418B hch h.toOn_m418B)).toRb fun a ha => by
          rw [hhid₂, hhid] at ha
          exact ha,
        fun h => hS₁.trans (hwv.synStep_m372B (hB₁' h) (fun x hx => by rw [hhid₂]; exact hx)
          fun p hp => by rw [hanc₂]; exact hp),
        fun k S H hSh hU hR => by
          obtain ⟨hU₁, hSh₁, hR₁⟩ := hRF₁ k S H hSh hU hR
          have h₂ := hR₁.exitWrapV_m315B hU₁ hSh₁ hhid₂ hanc₂ hwv
          rwa [hctx₁] at h₂,
        hwv.osv_m146D hhid₂ hanc₂ hosv₁,
        hps.wrapV hwv hinv₁ hpre₁ hca₁,
        fun L hL => (hof₁ L).trans (hkc₂ L L fun k a ha => (hL k a ha).1).outer,
        fun L Φ hL hP3 => (hkc₁ L Φ hP3).trans
          (hkc₂ L Φ fun k a ha => (hL k a ha).1),
        fun L Φ h => hwv.tuX L Φ (htu₁ L Φ h),
        hwvW.cov_m437A hhid₂ hanc₂ hcov₁⟩
      obtain ⟨ρ', hρ'⟩ := hvar₂ hx
      exact ⟨ρ', hvar hρ'⟩
    · -- SLR-DEMOTE (round m453B): `Env.ExitWrapVStepSlr_m453B.facts`, `rlTrueCount` drops
      obtain ⟨hr₂, hinv₂, hpre₂, hto₂, hft₂, hhid₂, hanc₂, hvar₂, hk₂, -, hkc₂, -⟩ :=
        hslr.facts hinv₁ hpre₁
      have hrl₂ := hslr.rlTrueCount_lt
      refine ⟨Ω₂, hr.trans hr₂, hinv₂, hpre₂, hto₂.trans hto, hft.trans hft₂, hhid₂.trans hhid,
        (hanc₂.trans hanc) ▸ List.Perm.refl _, fun hx => ?_, Env.WalkLt.of_rl (by omega),
        fun hk => hk₂ (hk.exitCascade hD hch),
        fun hE => (hE.exitCascade_m216A hch hinv.toCore hpre).exitSlr_m453B hinv₁.toCore hhid₂
          hanc₂ hslr,
        fun L Φ h => hslr.tuN_m453B L Φ (hU₁ L Φ h),
        fun h => ((hslr.nf_m453B (hN₁ h).toInA_m402A).chain_m402A
          (Env.chain_sub_of_iff_m354A (fun a => by rw [hhid₂]) fun p => by rw [hanc₂])).toNF_m402A,
        fun h => (hslr.mb_m453B (hB₁ h)).toMb_of_perm_m367B (hhid₂.trans hhid)
          ((hanc₂.trans hanc) ▸ List.Perm.refl _),
        fun h => (hslr.rb_m453B (Env.exitCascade_rb_m418B hch h.toOn_m418B)).toRb fun a ha => by
          rw [hhid₂, hhid] at ha
          exact ha,
        fun _ => hS₁.trans (hslr.synStep_m453B (fun x hx => by rw [hhid₂]; exact hx)
          fun p hp => by rw [hanc₂]; exact hp),
        fun k S H hSh hU hR => by
          obtain ⟨hU₁, hSh₁, hR₁⟩ := hRF₁ k S H hSh hU hR
          have h₂ := hR₁.exitSlr_m453B hU₁ hSh₁ hhid₂ hanc₂ hslr
          rwa [hctx₁] at h₂,
        hslr.osv_m453B hhid₂ hanc₂ hosv₁,
        hslr.curAnchHard_m453B hanc₂ hca₁,
        fun L hL => (hof₁ L).trans (hkc₂ L L fun k a ha => (hL k a ha).1).outer,
        fun L Φ hL hP3 => (hkc₁ L Φ hP3).trans
          (hkc₂ L Φ fun k a ha => (hL k a ha).1),
        fun L Φ h => hslr.tuX_m453B L Φ (htu₁ L Φ h),
        hwvW.cov_m437A hhid₂ hanc₂ hcov₁⟩
      obtain ⟨ρ', hρ'⟩ := hvar₂ hx
      exact ⟨ρ', hvar hρ'⟩
  · -- WRAP-DR (W-DR): `Env.ExitWrapDRStep.facts`
    have hwd := hwdW.1
    obtain ⟨hr₂, hinv₂, hpre₂, hto₂, hft₂, hhid₂, hanc₂, hvar₂, hk₂, -, hkc₂, -⟩ :=
      hwd.1.facts hinv₁ hpre₁ hwd.2
    obtain ⟨hom₂, hrl₂⟩ := hwd.1.measure
    refine ⟨Ω₂, hr.trans hr₂, hinv₂, hpre₂, hto₂.trans hto, hft.trans hft₂, hhid₂.trans hhid,
      (hanc₂.trans hanc) ▸ List.Perm.refl _, fun hx => ?_, Env.WalkLt.of_om (by omega) (by omega),
      fun hk => hk₂ (hk.exitCascade hD hch),
      fun hE => (hE.exitCascade_m216A hch hinv.toCore hpre).exitWrapDR_m216A hinv₁.toCore hwd
        hhid₂ hanc₂,
      fun L Φ h => hwd.1.tuN_m243A L Φ (hU₁ L Φ h),
      fun h => ((hwd.1.nf_m360A (hN₁ h).toInA_m402A).chain_m402A
        (Env.chain_sub_of_iff_m354A (fun a => by rw [hhid₂]) fun p => by rw [hanc₂])).toNF_m402A,
      fun h => (hwd.1.mb_m367B (hB₁ h)).toMb_of_perm_m367B (hhid₂.trans hhid)
        ((hanc₂.trans hanc) ▸ List.Perm.refl _),
      fun h => (hwd.1.rb_m418B (Env.exitCascade_rb_m418B hch h.toOn_m418B)).toRb fun a ha => by
        rw [hhid₂, hhid] at ha
        exact ha,
      fun _ => hS₁.trans (hwd.1.synStep_m372B (fun x hx => by rw [hhid₂]; exact hx)
        fun p hp => by rw [hanc₂]; exact hp),
      fun k S H hSh hU hR => by
        obtain ⟨hU₁, hSh₁, hR₁⟩ := hRF₁ k S H hSh hU hR
        have h₂ := hR₁.exitWrapDR_m315B hU₁ hSh₁ hinv₁.toCore hwd hhid₂ hanc₂
        rwa [hctx₁] at h₂,
      hwd.1.osv_m146D hhid₂ hanc₂ hosv₁,
      hps.wrapDR hwd hinv₁ hpre₁ hca₁,
      fun L hL => (hof₁ L).trans (hkc₂ L L fun k a ha => (hL k a ha).1).outer,
      fun L Φ hL hP3 => (hkc₁ L Φ hP3).trans
        (hkc₂ L Φ fun k a ha => (hL k a ha).1),
      fun L Φ h => hwd.1.tuX L Φ (htu₁ L Φ h),
      hwdW.cov_m437A hhid₂ hanc₂ hcov₁⟩
    obtain ⟨ρ', hρ'⟩ := hvar₂ hx
    exact ⟨ρ', hvar hρ'⟩

end BorrowCheck.LLBCA.Call

end
