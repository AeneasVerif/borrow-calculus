module

public import BorrowCheck.LLBCA.Proofs.Sim.Call.Frame.TrackedFreeEnd312
public import BorrowCheck.LLBCA.Proofs.Sim.Call.Frame.MembersExitPass252

/-!
# The tracked-free fact across the End exit's pass (round m315B, T2 of `reports/bc3-wA-m312.md`)

The `Env.TrackedFree_m312A` twins of P3-N's exit-pass transports
(`Call/Frame/MembersExitPass252.lean`), family-agnostic:
* `Env.TrackedFree_m312A.envWrite_sameSkel_m315B` (a same-children rewrite changing anchor types up
  to skeleton and naming no more), `.mbNone_m315B` (NORM / ActNORM: a mutable borrow names
  nothing), `.leafWrite_m315B`;
* `Env.exitCascadeStep_tf_m315B` (LOWER: the lowered header names a sub-list of the old one;
  ActLOWER: an activated reserved loan names nothing; DEMOTE: `RL(false)` names nothing),
  `Env.exitCascade_tf_m315B`, `Env.ExitWrapStep.tf_m315B` (a `⊥`), `Env.ExitWrapVStep.tf_m315B`
  (a `VML`), `Env.ExitWrapDRStep.tf_m315B` (a dead borrow), `Env.TrackedFree_m312A.pinStable_m315B`
  (a pinned borrow).
Proof-only.
-/

@[expose] public section

namespace BorrowCheck.LLBCA

variable {D : BC.DeclCtx}

/-! ### Write twins -/

/-- **The fact across a same-children rewrite changing anchor types up to skeleton and naming no
    more** (the twin of `Env.TrackedUnexposed.envWrite_sameSkel_m243A`). -/
theorem Env.TrackedFree_m312A.envWrite_sameSkel_m315B {L Φ : Nat → Finset Lifetime}
    {Ω Ω' : Env} {π : Path} {u x : Value} (h : Env.TrackedFree_m312A D L Φ Ω)
    (hN : ∀ a, x.SpineNames_m312A a → u.SpineNames_m312A a)
    (hr : EnvRead Ω π u) (hw : EnvWrite Ω π x Ω') (hc : ∀ e, x.childAt e = u.childAt e)
    (hS : ∀ Y, x.FoldedSpineAlong Y → u.FoldedSpineAlong Y)
    (hH : Value.WalkHeadEqTuD u x) (hA : Value.AnchorHeadSkelTuD u x) :
    Env.TrackedFree_m312A D L Φ Ω' := by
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
  refine h.update_m312A hget fun _ _ _ _ S v' a hrr hn _ _ hx => ?_
  obtain ⟨y, hy, hcase⟩ := Write.read_back_sameChildren_m146D hrd hwr hc hrr
  refine ⟨S, y, hy, ?_, hx.write_back_skel_m34w4 hrd hwr hS hH hA⟩
  rcases hcase with rfl | ⟨-, rfl, rfl⟩ | ⟨e, Z, -, hwy⟩
  · exact hn
  · exact hN a hn
  · exact Write.spineNames_back_m312A hwy hn

/-- The fact across a NORM / ActNORM of a mutable borrow's view to `∅` (the twin of
    `Env.TrackedUnexposed.mbNone_m243A`): a mutable borrow names nothing. -/
theorem Env.TrackedFree_m312A.mbNone_m315B {L Φ : Nat → Finset Lifetime}
    {Ω : Env} {i : Nat} {b : BC.Binder} {root out : Value} {R : PathElems} {ℓ : LoanId}
    {α₀ : Lifetime} {α : Option Lifetime} {τ_p_0 τ_p : BC.Ty} {w : Value}
    (h : Env.TrackedFree_m312A D L Φ Ω) (hget : Ω.bindings[i]? = some (b, root))
    (hr : Read root R (.mutBorrow ℓ α₀ α τ_p_0 τ_p w))
    (hw : Write root R (.mutBorrow ℓ α₀ none τ_p_0 τ_p w) out) :
    Env.TrackedFree_m312A D L Φ (Ω.update i out) := by
  have hl : Ω.lookup i = some root := by simp [Env.lookup, hget]
  refine h.envWrite_same_m312A (π := ⟨i, R⟩) (fun _ hn => by simp [Value.SpineNames_m312A] at hn)
    (.base hl hr) (.base hl hw rfl)
    (fun e => Value.childAt_mutBorrow_view e) (fun Y hY => ?_) Value.walkHeadEq_mutBorrow_tuD
    (Value.AnchorHeadEqTuD.of_not_tuD (fun _ _ _ _ _ _ _ _ _ he => by cases he)
      (fun _ _ _ _ _ he => by cases he) (fun _ _ _ _ _ _ he => by cases he))
  cases Y with
  | nil => simp [Value.FoldedSpineAlong]
  | cons e Y =>
      cases e with
      | deref => simpa [Value.FoldedSpineAlong] using hY
      | _ => simp [Value.FoldedSpineAlong] at hY

/-- The fact across the write, at a full path of a binding, of a node no folded spine passes and
    naming nothing. -/
theorem Env.TrackedFree_m312A.leafWrite_m315B {L Φ : Nat → Finset Lifetime}
    {Ω : Env} {i : Nat} {b : BC.Binder} {root out x : Value} {R : PathElems}
    (h : Env.TrackedFree_m312A D L Φ Ω) (hget : Ω.bindings[i]? = some (b, root))
    (hw : Write root R x out) (hxS : ∀ e Y, ¬ x.FoldedSpineAlong (e :: Y))
    (hxN : ∀ a, ¬ x.SpineNames_m312A a) :
    Env.TrackedFree_m312A D L Φ (Ω.update i out) := by
  have hl : Ω.lookup i = some root := by simp [Env.lookup, hget]
  exact h.envWrite_leaf_m312A (π := ⟨i, R⟩) (.base hl hw rfl) hxS hxN

/-- A dead wrap names nothing. -/
theorem Value.DeadWrapOf.noNames_m315B {d n : Value} (hd : d.DeadWrapOf n) :
    ∀ a, ¬ d.SpineNames_m312A a := by
  rcases hd with ⟨_, _, _, rfl⟩ | ⟨_, _, rfl⟩
  · exact fun _ h => by simp [Value.SpineNames_m312A] at h
  · exact fun _ h => by simp [Value.SpineNames_m312A] at h

/-! ### The exit pass -/

/-- **The fact across a step of the End exit's live cascade**, in any frame: NORM and ActNORM by
    `mbNone_m315B`, DEMOTE by `leafWrite_m315B` (`RL(false)` names nothing and is passed by no
    folded spine), LOWER by the skeleton twin (the lowered header keeps or empties each lifetime
    argument and keeps the type arguments), ActLOWER by the skeleton twin (an activated reserved
    loan names nothing). -/
theorem Env.exitCascadeStep_tf_m315B {Δ : TyVarCtx} {Γ : BC.LftCtx} {Ω Ω' : Env}
    (h : Env.ExitCascadeStep D Δ Γ Ω Ω') (L Φ : Nat → Finset Lifetime)
    (hP : Env.TrackedFree_m312A D L Φ Ω) : Env.TrackedFree_m312A D L Φ Ω' := by
  obtain ⟨i, hL | hN | hA | hAL | hDm | hNR | hAD | hAH | hSA | hNU | hAM | hAU | hAR | hAB⟩ := h
  rotate_right 1
  · /- round m512A / m552A: ActLOWER-B or ActLOWER-BA (current frame) -/
    obtain ⟨out, hcur, rfl⟩ := hAB.cur_m552A
    exact hP.of_outFrames_eq (Env.outFrames_update_of_lt Ω i out hcur)
  rotate_right 1
  · /- round m483A: ActNRAISE (current frame) -/
    obtain ⟨x, root, out, Q, u, c, c', τ_s, S, T, n, αs, αs', θ, τs, τs', vs, ηs, φ, T_d,
      -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, hcur, -, rfl⟩ := hAR
    exact hP.of_outFrames_eq (Env.outFrames_update_of_lt Ω i out hcur)
  rotate_right 2
  · obtain ⟨x, root, out, Q, u, c, τ_s, ℓ, ρ, hget, hcur, -, -, -, -, -, -, -, -, -, -, -,
      rfl⟩ := hAM.pos_m475B
    exact hP.of_outFrames_eq (Env.outFrames_update_of_lt Ω i out hcur)
  rotate_right 1
  · obtain ⟨x, root, out, Q, T, n, αs, θ₀, τs, vs, ηs, ζ, φ, k, hk, P, T₁, n₁, h₁, τs₁, vs₁, φ₁,
      T_d₁, f', -, -, -, -, -, -, -, -, -, -, -, -, hcur, -, rfl⟩ := hNU
    exact hP.of_outFrames_eq (Env.outFrames_update_of_lt Ω i out hcur)
  · obtain ⟨x, root, out, Q, u, c, c', τ_s, S, T, n, hd, τs, vs, φ, T_d,
      -, -, -, -, -, -, -, -, -, -, -, -, -, -, hcur, -, rfl⟩ := hAU
    exact hP.of_outFrames_eq (Env.outFrames_update_of_lt Ω i out hcur)
  rotate_right 4
  · obtain ⟨x, root, out, Q, T, n, αs, θ₀, τs, vs, ηs, ζ, φ, k, hk, P, T₁, n₁, αs₁, αs'₁, θ₁, τs₁,
      τs'₁, vs₁, ηs₁, φ₁, f', -, -, -, -, -, -, -, -, -, -, -, -, -, -, hcur, -, rfl⟩ := hNR
    exact hP.of_outFrames_eq (Env.outFrames_update_of_lt Ω i out hcur)
  · obtain ⟨x, root, out, Q, P, u, c, c', τ_s, ℓ, α₀, α, τ_p, v_c, vis, β₀, β, τ_f, τs, hget, -,
      -, -, -, -, -, -, -, hwAll, -, -, rfl⟩ := hAD.pos_m339A
    exact hP.leafWrite_m315B hget hwAll (fun _ _ h => by simp [Value.FoldedSpineAlong] at h)
      (fun _ h => by simp [Value.SpineNames_m312A] at h)
  · obtain ⟨x, root, out, Q, S, u, c, c', τ_s, ℓ, γ, w, hget, -, -, -, -, -, -, -, hrAll,
      hwAll, -, rfl⟩ := hAH.pos
    have hl : Ω.lookup i = some root := by simp [Env.lookup, hget]
    exact hP.envWrite_same_m312A (π := ⟨i, Q ++ .loan :: S⟩)
      (fun _ hn => by simp [Value.SpineNames_m312A] at hn) (.base hl hrAll) (.base hl hwAll rfl)
      (fun e => Value.childAt_shrHide_m356B e) (fun _ hY => Value.foldedSpineAlong_shrHide_m356B hY)
      Value.walkHeadEq_shrHide_m356B Value.anchorHeadEq_shrLoan_m356B
  · obtain ⟨x, root, out, Q, S, u, c, c', τ_s, a, τ_p, τ_c, β, τ_f, τ'_f, c₁, -, -, -, -, -, -,
      -, -, -, -, -, hcur, -, rfl⟩ := hSA.pos
    exact hP.of_outFrames_eq (Env.outFrames_update_of_lt Ω i out hcur)
  · obtain ⟨x, root, out, Q, T, n, αs, θ₀, τs, vs, ηs, ζ, φ, k, hk, P, T₁, n₁, αs₁, αs'₁, θ₁,
      τs₁, vs₁, ηs₁, φ₁, T_d₁, hlen₁, f', hget, -, hrK, hwK, -, -, hrc, hwP, -, hαs, -, -, -, -,
      rfl⟩ := hL
    obtain ⟨hr, hw⟩ := Env.fieldWrite_full_m252B hk hrK hwK hrc hwP
    obtain ⟨hH, -, hA, -⟩ := Value.headSkel_adtHeader_tuD (T := T₁) (k := n₁) (αs := αs₁)
      (αs' := αs'₁) (θ := θ₁) (τs := τs₁) (vs := vs₁) (ηs := ηs₁) (φ := φ₁)
    have hl : Ω.lookup i = some root := by simp [Env.lookup, hget]
    refine hP.envWrite_sameSkel_m315B (π := ⟨i, Q ++ .field k :: P⟩) (fun a hn => ?_)
      (.base hl hr) (.base hl hw rfl)
      (fun e => by cases e with | var | loan | cycle | deref | field _ | ifThenElse | bot => rfl)
      (fun Y hY => ?_) hH hA
    · simp only [Value.SpineNames_m312A] at hn ⊢
      rcases hn with hm | hτ
      · left
        obtain ⟨j, hj, hjq⟩ := List.getElem_of_mem hm
        have hj' : j < αs₁.length := hlen₁ ▸ hj
        rcases hαs j hj' with he | ⟨-, he⟩
        · rw [he] at hjq
          exact hjq ▸ List.getElem_mem hj'
        · rw [he] at hjq
          cases hjq
      · exact .inr hτ
    · cases Y with
      | nil => simp [Value.FoldedSpineAlong]
      | cons e Y =>
          cases e with
          | field j => simpa [Value.FoldedSpineAlong] using hY
          | _ => simp [Value.FoldedSpineAlong] at hY
  · obtain ⟨x, root, out, Q, T, n, αs, θ₀, τs, vs, ηs, ζ, φ, k, hk, P, ℓ, α₀, α, τ_p_0, τ_p, w,
      f', act, hget, hQ, hrK, hwK, -, hP', -, hrc, hwP, -, -, -, rfl⟩ := hN.toF
    obtain ⟨hr, hw⟩ := Env.fieldWrite_full_m252B hk hrK hwK hrc hwP
    exact hP.mbNone_m315B hget hr hw
  · obtain ⟨x, root, out, Q, u, c, c', τ_s, P, ℓ, α₀, α, τ_p_0, τ_p, w, hget, hQ, hrK, hwK, hs,
      hc, -, hP', hrc, hwP, -, -, -, -, rfl⟩ := hA
    obtain ⟨hr, hw, -⟩ := Env.ActNormStep.readWrite hrK hwK hs hc hrc hwP
    exact hP.mbNone_m315B hget hr hw
  · obtain ⟨x, root, out, Q, T, n, αs, θ₀, τs, vs, ηs, ζ, φ, k, hk, P, a, τ_p, τ_c, β, τ_f, τ'_f,
      c, f', hget, hQ, hrK, hwK, -, hP', hrc, hwP, -, -, -, -, -, -, -, ⟨herase, -⟩, rfl⟩ :=
      hAL
    obtain ⟨hr, hw⟩ := Env.fieldWrite_full_m252B hk hrK hwK hrc hwP
    have hsk : τ'_f.skelTuD = τ_f.skelTuD := by
      rw [← BC.Ty.skel_eraseLifetimes_tuD τ'_f, herase, BC.Ty.skel_eraseLifetimes_tuD]
    obtain ⟨hH, -, hA, -⟩ := Value.headSkel_arlFuture_tuD (a := a) (β := β) (τ_p := τ_p)
      (τ_c := τ_c) (c := c) hsk
    have hl : Ω.lookup i = some root := by simp [Env.lookup, hget]
    refine hP.envWrite_sameSkel_m315B (π := ⟨i, Q ++ .field k :: P⟩)
      (fun _ hn => by simp [Value.SpineNames_m312A] at hn) (.base hl hr) (.base hl hw rfl)
      (fun e => by cases e with | deref | loan | bot | var | cycle | field | ifThenElse => rfl)
      (fun Y hY => ?_) hH hA
    cases Y with
    | nil => simp [Value.FoldedSpineAlong]
    | cons e Y =>
        cases e with
        | loan => simpa [Value.FoldedSpineAlong] using hY
        | _ => simp [Value.FoldedSpineAlong] at hY
  · obtain ⟨x, root, out, Q, T, n, αs, θ₀, τs, vs, ηs, ζ, φ, k, hk, P, ℓ, α₀, β₀, α, β, τ_p, v_c,
      vis, τ_f, τs_f, f', hget, hQ, hrK, hwK, -, hP', hrc, hwP, -, -, -, -, -, rfl⟩ := hDm.toF
    obtain ⟨-, hw⟩ := Env.fieldWrite_full_m252B hk hrK hwK hrc hwP
    exact hP.leafWrite_m315B hget hw (fun _ _ h => by simp [Value.FoldedSpineAlong] at h)
      (fun _ h => by simp [Value.SpineNames_m312A] at h)

/-- **The fact along the End exit's live cascade.** -/
theorem Env.exitCascade_tf_m315B {Δ : TyVarCtx} {Γ : BC.LftCtx} {Ω Ω₁ : Env}
    (h : Relation.ReflTransGen (Env.ExitCascadeStep D Δ Γ) Ω Ω₁) (L Φ : Nat → Finset Lifetime)
    (hP : Env.TrackedFree_m312A D L Φ Ω) : Env.TrackedFree_m312A D L Φ Ω₁ := by
  induction h with
  | refl => exact hP
  | tail _ hs ih => exact Env.exitCascadeStep_tf_m315B hs L Φ ih

/-- **The fact across the End exit's terminal WRAP** (the wrapped node becomes a `⊥`). -/
theorem Env.ExitWrapStep.tf_m315B {Δ : TyVarCtx} {Γ : BC.LftCtx} {Ω Ω' : Env}
    (h : Env.ExitWrapStep D Δ Γ Ω Ω') (L Φ : Nat → Finset Lifetime)
    (hP : Env.TrackedFree_m312A D L Φ Ω) : Env.TrackedFree_m312A D L Φ Ω' := by
  have hbS : ∀ (o : Option Value) (τ : BC.Ty) e Y, ¬ (Value.bot o τ).FoldedSpineAlong (e :: Y) :=
    fun _ _ _ _ h => by simp [Value.FoldedSpineAlong] at h
  have hbN : ∀ (o : Option Value) (τ : BC.Ty) a, ¬ (Value.bot o τ).SpineNames_m312A a :=
    fun _ _ _ h => by simp [Value.SpineNames_m312A] at h
  rcases h with hA | hF | hC
  · obtain ⟨i, x, root, out, Q, u, c, c', τ_s, P, n, τ_b, hget, -, hrK, hwK, hs, hc, -, -, hrc,
      hwP, -, -, -, -, -, -, -, -, -, -, -, rfl⟩ := hA
    obtain ⟨-, hw, -⟩ := Env.ActNormStep.readWrite hrK hwK hs hc hrc hwP
    exact hP.leafWrite_m315B hget hw (hbS _ _) (hbN _ _)
  · obtain ⟨i, x, root, out, Q, T, n, αs, θ₀, τs, vs, ηs, ζ, φ, k, hk, P, c, τ_b, A, f', hget, -,
      hrK, hwK, -, -, hrc, hwP, -, -, -, -, -, -, -, -, -, rfl⟩ := hF
    obtain ⟨-, hw⟩ := Env.fieldWrite_full_m252B hk hrK hwK hrc hwP
    exact hP.leafWrite_m315B hget hw (hbS _ _) (hbN _ _)
  · obtain ⟨i, x, root, out, Q, T, n, αs, θ₀, τs, vs, ηs, ζ, φ, k, hk, P, c, τ_b, f', hget, -, -,
      hrK, hwK, -, ⟨-, hrc, hwP, -⟩, -, -, -, rfl⟩ := hC
    obtain ⟨-, hw⟩ := Env.fieldWrite_full_m252B hk hrK hwK hrc hwP
    exact hP.leafWrite_m315B hget hw (hbS _ _) (hbN _ _)

/-- **The fact across WRAP-V**: the inserted `VML` names nothing and is passed by no folded spine. -/
theorem Env.ExitWrapVStep.tf_m315B {Δ : TyVarCtx} {Γ : BC.LftCtx} {Ω Ω' : Env}
    (h : Env.ExitWrapVStep D Δ Γ Ω Ω') (L Φ : Nat → Finset Lifetime)
    (hP : Env.TrackedFree_m312A D L Φ Ω) : Env.TrackedFree_m312A D L Φ Ω' := by
  rcases h with ⟨i, x, root, out, Q, u, c, c', τ_s, P, n, ρ, τ_N, hget, -, hrK, hwK, hs, hc, -, -,
    hrc, hwP, -, -, -, -, -, -, -, -, -, -, rfl⟩ | h
  · obtain ⟨-, hw, -⟩ := Env.ActNormStep.readWrite hrK hwK hs hc hrc hwP
    exact hP.leafWrite_m315B hget hw (fun _ _ h => by simp [Value.FoldedSpineAlong] at h)
      (fun _ h => by simp [Value.SpineNames_m312A] at h)
  · /- round m350B: the fold-field arm -/
    obtain ⟨i, x, root, out, W, N, ρ, τ_N, -, hget, -, hw, rfl⟩ := h.envWrite
    exact hP.leafWrite_m315B hget hw (fun _ _ h => by simp [Value.FoldedSpineAlong] at h)
      (fun _ h => by simp [Value.SpineNames_m312A] at h)

/-- **The fact across WRAP-DR** (both arms): the new dead borrow names nothing. -/
theorem Env.ExitWrapDRStep.tf_m315B {Δ : TyVarCtx} {Γ : BC.LftCtx} {Ω Ω' : Env}
    (h : Env.ExitWrapDRStep D Δ Γ Ω Ω') (L Φ : Nat → Finset Lifetime)
    (hP : Env.TrackedFree_m312A D L Φ Ω) : Env.TrackedFree_m312A D L Φ Ω' := by
  rcases h with ⟨i, x, root, out, Q, u, c, c', τ_s, P, M, d, hget, -, hrK, hwK, hs, hc, -, -, hrM,
      hdw, hwP, -, -, -, -, -, -, -, -, rfl⟩ |
    ⟨i, x, root, out, Q, T, n, αs, θ₀, τs, vs, ηs, ζ, φ, k, hk, P, f', M, d, hget, -, hrK, hwK, -,
      -, hrM, hdw, hwP, -, -, -, -, -, -, -, rfl⟩
  · obtain ⟨-, hw, -⟩ := Env.ActNormStep.readWrite hrK hwK hs hc hrM hwP
    exact hP.leafWrite_m315B hget hw hdw.leaf_m243A.1 hdw.noNames_m315B
  · obtain ⟨-, hw⟩ := Env.fieldWrite_full_m252B hk hrK hwK hrM hwP
    exact hP.leafWrite_m315B hget hw hdw.leaf_m243A.1 hdw.noNames_m315B

/-- **The fact across the pins of policy P** (the pinned borrow names nothing and is passed by no
    folded spine). -/
theorem Env.TrackedFree_m312A.pinStable_m315B (Γ : BC.LftCtx) (L Φ : Nat → Finset Lifetime) :
    Env.PinStable Γ (Env.TrackedFree_m312A D L Φ) := by
  intro Ω Ω' π x root ℓ α₀ τ_p_0 τ_p v_c _ _ _ _ hw hk
  exact hk.envWrite_leaf_m312A hw (fun _ _ h => by simp [Value.FoldedSpineAlong] at h)
    (fun _ h => by simp [Value.SpineNames_m312A] at h)

end BorrowCheck.LLBCA

end
