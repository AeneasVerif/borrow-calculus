module

public import BorrowCheck.LLBCA.Proofs.Sim.Call.Frame.MembersUnexposed
public import BorrowCheck.LLBCA.Proofs.Sim.Call.Frame.SkelKit
public import BorrowCheck.LLBCA.Proofs.Sim.Reorg.EndLifetimes.ExitCascadeFks
public import BorrowCheck.LLBCA.Proofs.Sim.Reorg.EndLifetimes.ExitWrapDR
public import BorrowCheck.LLBCA.Proofs.Sim.Reorg.EndLifetimes.WrapV
public import BorrowCheck.LLBCA.Proofs.Sim.Reorg.EndLifetimes.ExitWrapStep
public import BorrowCheck.LLBCA.Proofs.Sim.Reorg.EndLifetimes.ExitActNorm
public import BorrowCheck.LLBCA.Proofs.Sim.Call.Frame.HideShrHeads356

/-!
# The member fact across the exit pass, below the exit pass (round m252B)

Moved, unchanged (names and statements), from `Call/Frame/MembersExit243.lean` (round m243A) and
`Call/Frame/ExitP3X.lean` (`Value.ExposedMB.write_back_skel_m34w4`), so that
`Reorg/EndLifetimes/ExitLive.lean` (the exit pass `end_pins_exit_carry_with`) and
`Call/Frame/ExitP3X.lean` (its step contract `Env.exitLiveStepCarryE_all`) can carry the member
fact `outer_unexposed` (m238I's R4): the member-lifetime congruence
(`Env.memLfts_congr_m243A`, `Env.MembersUnexposed_m210C.of_tuN_m243A`), the P3-N write twins, the
exit-pass P3-N transports and their member forms, and the pins of policy P
(`Env.MembersUnexposed_m210C.pinStable_m243A`). `Env.fieldWrite_full_m252B` is a verbatim twin of
`Call.Env.fieldWrite_full` (`ExitKillCarry.lean`, above this file).

Proof-only.
-/

@[expose] public section

namespace BorrowCheck.LLBCA

variable {D : BC.DeclCtx}

/-- Verbatim twin of `Call.Env.fieldWrite_full` (round m252B, low): the full-path read and write of
    a field rewrite inside a folded value. -/
theorem Env.fieldWrite_full_m252B {root out : Value} {Q P : PathElems} {T : String} {n : Nat}
    {h : Option AdtHeader} {τs : List BC.Ty} {vs : List Value} {ηs : List Lifetime}
    {ζ : Option Lifetime} {φ : Bool} {k : Nat} (hk : k < vs.length) {u x f' : Value}
    (hrK : Read root Q (.adt T n false h τs vs ηs ζ φ))
    (hwK : Write root Q (.adt T n false h τs (vs.set k f') ηs ζ φ) out)
    (hru : Read vs[k] P u) (hwu : Write vs[k] P x f') :
    Read root (Q ++ .field k :: P) u ∧ Write root (Q ++ .field k :: P) x out :=
  ⟨hrK.append (Read.cons_iff.mpr ⟨vs[k], by simp [Value.childAt, hk], hru⟩),
    Write.append hrK (.fieldAdt rfl (List.getElem?_eq_getElem hk) rfl rfl hwu) hwK⟩

/-- **An exposed borrow after a same-shape rewrite changing anchor types up to skeleton was
    exposed before** (the skeleton twin of `Value.ExposedMB.write_back_same_m23`). -/
theorem Value.ExposedMB.write_back_skel_m34w4 {root root' u x : Value} {W S : PathElems}
    (h : root'.ExposedMB D S) (hr : Read root W u) (hw : Write root W x root')
    (hS : ∀ Y, x.FoldedSpineAlong Y → u.FoldedSpineAlong Y)
    (hH : Value.WalkHeadEqTuD u x) (hA : Value.AnchorHeadSkelTuD u x) : root.ExposedMB D S :=
  ⟨Value.FoldedSpineAlong.write_back_same hr hw hS h.1,
    fun hb => h.2.1 (hb.write_skel_tuD hw hr hH hA),
    fun ha => h.2.2 (ha.write_skel_tuD hw hr hH hA)⟩

/-! ### The member lifetimes read the anchor pairs only -/

/-- **The member lifetimes are kept when the anchor pairs are.** -/
theorem Env.memLfts_congr_m243A (Γ : BC.LftCtx) {Ω Ω' : Env}
    (ha : ∀ p, p ∈ Ω'.anchors ↔ p ∈ Ω.anchors) :
    Env.memLfts_m210C Γ Ω' = Env.memLfts_m210C Γ Ω := by
  unfold Env.memLfts_m210C
  rw [Env.prot_congr_perm rfl ha, Env.frz_congr_m146D ha]

/-- **A family-agnostic P3-N transport keeping the anchor pairs is a member transport.** -/
theorem Env.MembersUnexposed_m210C.of_tuN_m243A {Γ : BC.LftCtx} {Ω Ω' : Env}
    (h : Env.MembersUnexposed_m210C D Γ Ω)
    (hstep : ∀ L Φ : Nat → Finset Lifetime, Env.TrackedUnexposed D L Φ Ω →
      Env.TrackedUnexposed D L Φ Ω')
    (ha : Ω'.anchors = Ω.anchors) : Env.MembersUnexposed_m210C D Γ Ω' :=
  h.of_tracked hstep fun a ha' => by
    rwa [Env.memLfts_congr_m243A (Ω := Ω) (Ω' := Ω') Γ fun p => by rw [ha]] at ha'

/-! ### P3-N write twins -/

/-- **P3-N across a same-children rewrite changing anchor types up to skeleton** (the P3-N twin
    of `Env.TrackedUncrossableX.envWrite_sameSkel_m34w4`): the borrow's head reads back, its
    exposure pulls back by `Value.ExposedMB.write_back_skel_m34w4`. -/
theorem Env.TrackedUnexposed.envWrite_sameSkel_m243A {L Φ : Nat → Finset Lifetime}
    {Ω Ω' : Env} {π : Path} {u x : Value} (hP3 : Env.TrackedUnexposed D L Φ Ω)
    (hr : EnvRead Ω π u) (hw : EnvWrite Ω π x Ω') (hc : ∀ e, x.childAt e = u.childAt e)
    (hS : ∀ Y, x.FoldedSpineAlong Y → u.FoldedSpineAlong Y)
    (hM : ∀ ℓ α₀ α τ_p_0 τ_p w, x ≠ .mutBorrow ℓ α₀ α τ_p_0 τ_p w)
    (hH : Value.WalkHeadEqTuD u x) (hA : Value.AnchorHeadSkelTuD u x) :
    Env.TrackedUnexposed D L Φ Ω' := by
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
  refine hP3.update hget fun k x' _ S ℓ α₀ α τ_p_0 τ_p w hrr htr hx => ?_
  obtain ⟨α₁, w₀, hr₀, hα⟩ := Write.mutBorrow_read_back_same hrd hwr hc
    (fun ℓ' a₀ a τ₁ τ₂ w' he => absurd he (hM ℓ' a₀ a τ₁ τ₂ w')) hrr
  refine ⟨S, ℓ, α₀, α₁, τ_p_0, τ_p, w₀, hr₀, ?_, hx.write_back_skel_m34w4 hrd hwr hS hH hA⟩
  rcases hα with rfl | rfl
  · exact htr
  · exact absurd (Read.det hwr.readback hrr) (hM ℓ α₀ α τ_p_0 τ_p w)

/-- P3-N across a NORM / ActNORM of a mutable borrow's view to `∅` (the twin of
    `Env.TrackedUncrossableX.mbNone_m34w4`): same children, spines and walk head, and the new view
    is not tracked. -/
theorem Env.TrackedUnexposed.mbNone_m243A {L Φ : Nat → Finset Lifetime}
    {Ω : Env} {i : Nat} {b : BC.Binder} {root out : Value} {R : PathElems} {ℓ : LoanId}
    {α₀ : Lifetime} {α : Option Lifetime} {τ_p_0 τ_p : BC.Ty} {w : Value}
    (hP3 : Env.TrackedUnexposed D L Φ Ω) (hget : Ω.bindings[i]? = some (b, root))
    (hr : Read root R (.mutBorrow ℓ α₀ α τ_p_0 τ_p w))
    (hw : Write root R (.mutBorrow ℓ α₀ none τ_p_0 τ_p w) out) :
    Env.TrackedUnexposed D L Φ (Ω.update i out) := by
  have hl : Ω.lookup i = some root := by simp [Env.lookup, hget]
  refine hP3.envWrite_same (π := ⟨i, R⟩) (.base hl hr) (.base hl hw rfl)
    (fun e => Value.childAt_mutBorrow_view e) (fun Y hY => ?_) (fun _ _ _ _ _ _ he => ?_)
    (fun _ _ _ _ _ _ _ _ he _ ha => ?_) Value.walkHeadEq_mutBorrow_tuD
    (Value.AnchorHeadEqTuD.of_not_tuD (fun _ _ _ _ _ _ _ _ _ he => by cases he)
      (fun _ _ _ _ _ he => by cases he) (fun _ _ _ _ _ _ he => by cases he))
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

/-- P3-N across the write, at a full path of a binding, of a node no folded spine passes and that
    is no mutable borrow (`Env.TrackedUnexposed.envWrite_leaf`). -/
theorem Env.TrackedUnexposed.leafWrite_m243A {L Φ : Nat → Finset Lifetime}
    {Ω : Env} {i : Nat} {b : BC.Binder} {root out x : Value} {R : PathElems}
    (hP3 : Env.TrackedUnexposed D L Φ Ω) (hget : Ω.bindings[i]? = some (b, root))
    (hw : Write root R x out) (hxS : ∀ e Y, ¬ x.FoldedSpineAlong (e :: Y))
    (hxM : ∀ ℓ α₀ α τ_p_0 τ_p w, x ≠ .mutBorrow ℓ α₀ α τ_p_0 τ_p w) :
    Env.TrackedUnexposed D L Φ (Ω.update i out) := by
  have hl : Ω.lookup i = some root := by simp [Env.lookup, hget]
  exact hP3.envWrite_leaf (π := ⟨i, R⟩) (.base hl hw rfl) hxS hxM

/-- A dead wrap is passed by no folded spine and is no mutable borrow. -/
theorem Value.DeadWrapOf.leaf_m243A {d n : Value} (hd : d.DeadWrapOf n) :
    (∀ e Y, ¬ d.FoldedSpineAlong (e :: Y)) ∧
      ∀ ℓ α₀ α τ_p_0 τ_p w, d ≠ .mutBorrow ℓ α₀ α τ_p_0 τ_p w := by
  rcases hd with ⟨_, _, _, rfl⟩ | ⟨_, _, rfl⟩
  · exact ⟨fun e Y h => by simp [Value.FoldedSpineAlong] at h,
      fun _ _ _ _ _ _ h => by cases h⟩
  · exact ⟨fun e Y h => by simp [Value.FoldedSpineAlong] at h,
      fun _ _ _ _ _ _ h => by cases h⟩

/-! ### The exit pass -/

/-- **P3-N across a step of the End exit's live cascade**, in any frame: NORM and ActNORM by
    `Env.TrackedUnexposed.mbNone_m243A`, DEMOTE by `leafWrite_m243A` (`RL(false)` is passed by no
    folded spine), LOWER and ActLOWER by the skeleton twin `envWrite_sameSkel_m243A`. -/
theorem Env.exitCascadeStep_tuN_m243A {Δ : TyVarCtx} {Γ : BC.LftCtx} {Ω Ω' : Env}
    (h : Env.ExitCascadeStep D Δ Γ Ω Ω') (L Φ : Nat → Finset Lifetime)
    (hP3 : Env.TrackedUnexposed D L Φ Ω) : Env.TrackedUnexposed D L Φ Ω' := by
  obtain ⟨i, hL | hN | hA | hAL | hDm | hNR | hAD | hAH | hSA | hNU | hAM | hAU | hAR | hAB⟩ := h
  rotate_right 1
  · /- round m512A / m552A: ActLOWER-B or ActLOWER-BA (current frame) -/
    obtain ⟨out, hcur, rfl⟩ := hAB.cur_m552A
    exact hP3.of_outFrames_eq (Env.outFrames_update_of_lt Ω i out hcur)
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
    exact hP3.leafWrite_m243A hget hwAll (fun _ _ h => by simp [Value.FoldedSpineAlong] at h)
      (fun _ _ _ _ _ _ h => by cases h)
  · obtain ⟨x, root, out, Q, S, u, c, c', τ_s, ℓ, γ, w, hget, -, -, -, -, -, -, -, hrAll,
      hwAll, -, rfl⟩ := hAH.pos
    have hl : Ω.lookup i = some root := by simp [Env.lookup, hget]
    exact hP3.envWrite_same (π := ⟨i, Q ++ .loan :: S⟩) (.base hl hrAll) (.base hl hwAll rfl)
      (fun e => Value.childAt_shrHide_m356B e) (fun _ hY => Value.foldedSpineAlong_shrHide_m356B hY)
      (fun _ _ _ _ _ _ he => by cases he) (fun _ _ _ _ _ _ _ _ he => by cases he)
      Value.walkHeadEq_shrHide_m356B Value.anchorHeadEq_shrLoan_m356B
  · obtain ⟨x, root, out, Q, S, u, c, c', τ_s, a, τ_p, τ_c, β, τ_f, τ'_f, c₁, -, -, -, -, -, -,
      -, -, -, -, -, hcur, -, rfl⟩ := hSA.pos
    exact hP3.of_outFrames_eq (Env.outFrames_update_of_lt Ω i out hcur)
  · obtain ⟨x, root, out, Q, T, n, αs, θ₀, τs, vs, ηs, ζ, φ, k, hk, P, T₁, n₁, αs₁, αs'₁, θ₁,
      τs₁, vs₁, ηs₁, φ₁, T_d₁, hlen₁, f', hget, -, hrK, hwK, -, -, hrc, hwP, -, -, -, -, -, -,
      rfl⟩ := hL
    obtain ⟨hr, hw⟩ := Env.fieldWrite_full_m252B hk hrK hwK hrc hwP
    obtain ⟨hH, -, hA, -⟩ := Value.headSkel_adtHeader_tuD (T := T₁) (k := n₁) (αs := αs₁)
      (αs' := αs'₁) (θ := θ₁) (τs := τs₁) (vs := vs₁) (ηs := ηs₁) (φ := φ₁)
    have hl : Ω.lookup i = some root := by simp [Env.lookup, hget]
    refine hP3.envWrite_sameSkel_m243A (π := ⟨i, Q ++ .field k :: P⟩) (.base hl hr)
      (.base hl hw rfl)
      (fun e => by cases e with | var | loan | cycle | deref | field _ | ifThenElse | bot => rfl)
      (fun Y hY => ?_) (fun _ _ _ _ _ _ he => by cases he) hH hA
    cases Y with
    | nil => simp [Value.FoldedSpineAlong]
    | cons e Y =>
        cases e with
        | field j => simpa [Value.FoldedSpineAlong] using hY
        | _ => simp [Value.FoldedSpineAlong] at hY
  · obtain ⟨x, root, out, Q, T, n, αs, θ₀, τs, vs, ηs, ζ, φ, k, hk, P, ℓ, α₀, α, τ_p_0, τ_p, w,
      f', act, hget, hQ, hrK, hwK, -, hP, -, hrc, hwP, -, -, -, rfl⟩ := hN.toF
    obtain ⟨hr, hw⟩ := Env.fieldWrite_full_m252B hk hrK hwK hrc hwP
    exact hP3.mbNone_m243A hget hr hw
  · obtain ⟨x, root, out, Q, u, c, c', τ_s, P, ℓ, α₀, α, τ_p_0, τ_p, w, hget, hQ, hrK, hwK, hs,
      hc, -, hP, hrc, hwP, -, -, -, -, rfl⟩ := hA
    obtain ⟨hr, hw, -⟩ := Env.ActNormStep.readWrite hrK hwK hs hc hrc hwP
    exact hP3.mbNone_m243A hget hr hw
  · obtain ⟨x, root, out, Q, T, n, αs, θ₀, τs, vs, ηs, ζ, φ, k, hk, P, a, τ_p, τ_c, β, τ_f, τ'_f,
      c, f', hget, hQ, hrK, hwK, -, hP, hrc, hwP, -, -, -, -, -, -, -, ⟨herase, -⟩, rfl⟩ := hAL
    obtain ⟨hr, hw⟩ := Env.fieldWrite_full_m252B hk hrK hwK hrc hwP
    have hsk : τ'_f.skelTuD = τ_f.skelTuD := by
      rw [← BC.Ty.skel_eraseLifetimes_tuD τ'_f, herase, BC.Ty.skel_eraseLifetimes_tuD]
    obtain ⟨hH, -, hA, -⟩ := Value.headSkel_arlFuture_tuD (a := a) (β := β) (τ_p := τ_p)
      (τ_c := τ_c) (c := c) hsk
    have hl : Ω.lookup i = some root := by simp [Env.lookup, hget]
    refine hP3.envWrite_sameSkel_m243A (π := ⟨i, Q ++ .field k :: P⟩) (.base hl hr)
      (.base hl hw rfl)
      (fun e => by cases e with | deref | loan | bot | var | cycle | field | ifThenElse => rfl)
      (fun Y hY => ?_) (fun _ _ _ _ _ _ he => by cases he) hH hA
    cases Y with
    | nil => simp [Value.FoldedSpineAlong]
    | cons e Y =>
        cases e with
        | loan => simpa [Value.FoldedSpineAlong] using hY
        | _ => simp [Value.FoldedSpineAlong] at hY
  · obtain ⟨x, root, out, Q, T, n, αs, θ₀, τs, vs, ηs, ζ, φ, k, hk, P, ℓ, α₀, β₀, α, β, τ_p, v_c,
      vis, τ_f, τs_f, f', hget, hQ, hrK, hwK, -, hP, hrc, hwP, -, -, -, -, -, rfl⟩ := hDm.toF
    obtain ⟨-, hw⟩ := Env.fieldWrite_full_m252B hk hrK hwK hrc hwP
    exact hP3.leafWrite_m243A hget hw (fun _ _ h => by simp [Value.FoldedSpineAlong] at h)
      (fun _ _ _ _ _ _ h => by cases h)

/-- **P3-N along the End exit's live cascade.** -/
theorem Env.exitCascade_tuN_m243A {Δ : TyVarCtx} {Γ : BC.LftCtx} {Ω Ω₁ : Env}
    (h : Relation.ReflTransGen (Env.ExitCascadeStep D Δ Γ) Ω Ω₁) (L Φ : Nat → Finset Lifetime)
    (hP3 : Env.TrackedUnexposed D L Φ Ω) : Env.TrackedUnexposed D L Φ Ω₁ := by
  induction h with
  | refl => exact hP3
  | tail _ hs ih => exact Env.exitCascadeStep_tuN_m243A hs L Φ ih

/-- **P3-N across the End exit's terminal WRAP** (activated arm, field arm; ENCL-WRAP is a field
    arm): the wrapped node becomes a `⊥` (`Env.TrackedUnexposed.envWrite_bot`). -/
theorem Env.ExitWrapStep.tuN_m243A {Δ : TyVarCtx} {Γ : BC.LftCtx} {Ω Ω' : Env}
    (h : Env.ExitWrapStep D Δ Γ Ω Ω') (L Φ : Nat → Finset Lifetime)
    (hP3 : Env.TrackedUnexposed D L Φ Ω) : Env.TrackedUnexposed D L Φ Ω' := by
  rcases h with hA | hF | hC
  · obtain ⟨i, x, root, out, Q, u, c, c', τ_s, P, n, τ_b, hget, -, hrK, hwK, hs, hc, -, -, hrc,
      hwP, -, -, -, -, -, -, -, -, -, -, -, rfl⟩ := hA
    obtain ⟨-, hw, -⟩ := Env.ActNormStep.readWrite hrK hwK hs hc hrc hwP
    have hl : Ω.lookup i = some root := by simp [Env.lookup, hget]
    exact hP3.envWrite_bot (π := ⟨i, _⟩) (.base hl hw rfl)
  · obtain ⟨i, x, root, out, Q, T, n, αs, θ₀, τs, vs, ηs, ζ, φ, k, hk, P, c, τ_b, A, f', hget, -,
      hrK, hwK, -, -, hrc, hwP, -, -, -, -, -, -, -, -, -, rfl⟩ := hF
    obtain ⟨-, hw⟩ := Env.fieldWrite_full_m252B hk hrK hwK hrc hwP
    have hl : Ω.lookup i = some root := by simp [Env.lookup, hget]
    exact hP3.envWrite_bot (π := ⟨i, _⟩) (.base hl hw rfl)
  · /- round m247A: the current-frame crossing arm is a field `⊥`-write too -/
    obtain ⟨i, x, root, out, Q, T, n, αs, θ₀, τs, vs, ηs, ζ, φ, k, hk, P, c, τ_b, f', hget, -, -,
      hrK, hwK, -, ⟨-, hrc, hwP, -⟩, -, -, -, rfl⟩ := hC
    obtain ⟨-, hw⟩ := Env.fieldWrite_full_m252B hk hrK hwK hrc hwP
    have hl : Ω.lookup i = some root := by simp [Env.lookup, hget]
    exact hP3.envWrite_bot (π := ⟨i, _⟩) (.base hl hw rfl)

/-- **P3-N across WRAP-V**: the inserted `VML(ρ, ρ, n, τ_N, [])` is passed by no folded spine
    (`Env.TrackedUnexposed.envWrite_leaf`; unlike P3-X, no crossing to transport). -/
theorem Env.ExitWrapVStep.tuN_m243A {Δ : TyVarCtx} {Γ : BC.LftCtx} {Ω Ω' : Env}
    (h : Env.ExitWrapVStep D Δ Γ Ω Ω') (L Φ : Nat → Finset Lifetime)
    (hP3 : Env.TrackedUnexposed D L Φ Ω) : Env.TrackedUnexposed D L Φ Ω' := by
  rcases h with ⟨i, x, root, out, Q, u, c, c', τ_s, P, n, ρ, τ_N, hget, -, hrK, hwK, hs, hc, -, -,
    hrc, hwP, -, -, -, -, -, -, -, -, -, -, rfl⟩ | h
  · obtain ⟨-, hw, -⟩ := Env.ActNormStep.readWrite hrK hwK hs hc hrc hwP
    exact hP3.leafWrite_m243A hget hw (fun _ _ h => by simp [Value.FoldedSpineAlong] at h)
      (fun _ _ _ _ _ _ h => by cases h)
  · /- round m350B: the fold-field arm -/
    obtain ⟨i, x, root, out, W, N, ρ, τ_N, -, hget, -, hw, rfl⟩ := h.envWrite
    exact hP3.leafWrite_m243A hget hw (fun _ _ h => by simp [Value.FoldedSpineAlong] at h)
      (fun _ _ _ _ _ _ h => by cases h)

/-- **P3-N across WRAP-DR** (W-DR, both arms): the new dead borrow is passed by no folded spine. -/
theorem Env.ExitWrapDRStep.tuN_m243A {Δ : TyVarCtx} {Γ : BC.LftCtx} {Ω Ω' : Env}
    (h : Env.ExitWrapDRStep D Δ Γ Ω Ω') (L Φ : Nat → Finset Lifetime)
    (hP3 : Env.TrackedUnexposed D L Φ Ω) : Env.TrackedUnexposed D L Φ Ω' := by
  rcases h with ⟨i, x, root, out, Q, u, c, c', τ_s, P, M, d, hget, -, hrK, hwK, hs, hc, -, -, hrM,
      hdw, hwP, -, -, -, -, -, -, -, -, rfl⟩ |
    ⟨i, x, root, out, Q, T, n, αs, θ₀, τs, vs, ηs, ζ, φ, k, hk, P, f', M, d, hget, -, hrK, hwK, -,
      -, hrM, hdw, hwP, -, -, -, -, -, -, -, rfl⟩
  · obtain ⟨-, hw, -⟩ := Env.ActNormStep.readWrite hrK hwK hs hc hrM hwP
    exact hP3.leafWrite_m243A hget hw hdw.leaf_m243A.1 hdw.leaf_m243A.2
  · obtain ⟨-, hw⟩ := Env.fieldWrite_full_m252B hk hrK hwK hrM hwP
    exact hP3.leafWrite_m243A hget hw hdw.leaf_m243A.1 hdw.leaf_m243A.2

/-- **P3-N across the pins of policy P** (the written pinned borrow is passed by no folded
    spine). -/
theorem Env.TrackedUnexposed.pinStable_m243A (Γ : BC.LftCtx) (L Φ : Nat → Finset Lifetime) :
    Env.PinStable Γ (Env.TrackedUnexposed D L Φ) := by
  intro Ω Ω' π x root ℓ α₀ τ_p_0 τ_p v_c _ _ _ _ hw hk
  exact hk.envWrite_leaf hw (fun _ _ h => by simp [Value.FoldedSpineAlong] at h)
    (fun _ _ _ _ _ _ h => by cases h)

/-! ### The member fact across the exit pass -/

/-- **The member fact along the live cascade** (LOWER, NORM, ActNORM, ActLOWER, DEMOTE): the
    anchor pairs are kept (`Env.exitCascade_pos`). -/
theorem Env.MembersUnexposed_m210C.exitCascade_m243A {Δ : TyVarCtx} {Γ : BC.LftCtx}
    {Ω Ω₁ : Env} (h : Env.MembersUnexposed_m210C D Γ Ω)
    (hch : Relation.ReflTransGen (Env.ExitCascadeStep D Δ Γ) Ω Ω₁)
    (ha : Ω₁.anchors = Ω.anchors) : Env.MembersUnexposed_m210C D Γ Ω₁ :=
  h.of_tuN_m243A (fun L Φ => Env.exitCascade_tuN_m243A hch L Φ) ha

/-- **The member fact across the terminal WRAP / ENCL-WRAP** (anchors kept:
    `Env.ExitWrapStep.facts`). -/
theorem Env.MembersUnexposed_m210C.exitWrap_m243A {Δ : TyVarCtx} {Γ : BC.LftCtx}
    {Ω Ω' : Env} (h : Env.MembersUnexposed_m210C D Γ Ω) (hs : Env.ExitWrapStep D Δ Γ Ω Ω')
    (ha : Ω'.anchors = Ω.anchors) : Env.MembersUnexposed_m210C D Γ Ω' :=
  h.of_tuN_m243A (fun L Φ => hs.tuN_m243A L Φ) ha

/-- **The member fact across WRAP-V** (anchors kept: `Env.ExitWrapVStep.facts`). -/
theorem Env.MembersUnexposed_m210C.exitWrapV_m243A {Δ : TyVarCtx} {Γ : BC.LftCtx}
    {Ω Ω' : Env} (h : Env.MembersUnexposed_m210C D Γ Ω) (hs : Env.ExitWrapVStep D Δ Γ Ω Ω')
    (ha : Ω'.anchors = Ω.anchors) : Env.MembersUnexposed_m210C D Γ Ω' :=
  h.of_tuN_m243A (fun L Φ => hs.tuN_m243A L Φ) ha

/-- **The member fact across W-DR** (anchors kept: `Env.ExitWrapDRStep.facts`). -/
theorem Env.MembersUnexposed_m210C.exitWrapDR_m243A {Δ : TyVarCtx} {Γ : BC.LftCtx}
    {Ω Ω' : Env} (h : Env.MembersUnexposed_m210C D Γ Ω) (hs : Env.ExitWrapDRStep D Δ Γ Ω Ω')
    (ha : Ω'.anchors = Ω.anchors) : Env.MembersUnexposed_m210C D Γ Ω' :=
  h.of_tuN_m243A (fun L Φ => hs.tuN_m243A L Φ) ha

/-- **The member fact across the pins of policy P**: the pinned borrow keeps the folds of the
    borrow it replaces, so the anchor pairs are kept (`EnvWrite.anchors_iff_of_folds`). -/
theorem Env.MembersUnexposed_m210C.pinStable_m243A (Γ : BC.LftCtx) :
    Env.PinStable Γ (Env.MembersUnexposed_m210C D Γ) := by
  intro Ω Ω' π x root ℓ α₀ τ_p_0 τ_p v_c hhw hget hr hpa hw hk
  have hl : Ω.lookup π.pos = some root := by simp [Env.lookup, hget]
  refine hk.of_tracked (fun L Φ hP3 => Env.TrackedUnexposed.pinStable_m243A Γ L Φ hhw hget hr hpa
    hw hP3) ?_
  intro a ha'
  rwa [Env.memLfts_congr_m243A (Ω := Ω) (Ω' := Ω') Γ
    (hw.anchors_iff_of_folds (.base hl hr) (by simp [Value.folds]))] at ha'

end BorrowCheck.LLBCA

end
