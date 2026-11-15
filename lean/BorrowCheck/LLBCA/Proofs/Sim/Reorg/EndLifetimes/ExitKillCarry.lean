module

public import BorrowCheck.LLBCA.Proofs.Sim.Reorg.EndLifetimes.ExitLive
public import BorrowCheck.LLBCA.Proofs.Sim.Reorg.EndLifetimes.ExitWrapCarry
public import BorrowCheck.LLBCA.Proofs.Sim.Call.Framing.Operations.WriteProvenance

/-!
# The caller kill-step carry across the End-exit pins (design v17 R18.4 (1))

`Call.Env.KillCarry.endPinsExitOF` is `end_pins_exit_carry_of` in the shape of w1's explicit
hypothesis `Env.EndPinsExitCarry` (`MetadataChoice`): the variable payloads' frozenness instead of
their read-back, and the tracked families bounded by a set `F` of frozen lifetimes, restricted at
each depth `k` to `Ar k` (the arrival-only carry, `reports/bc3-assess-g17.md` §4 (i) 2,
depth-indexed per `reports/bc3-swap-l7l8-aliases.md` Round 64). Its live steps are the
explicit hypothesis `Env.ExitLiveStepCarryE` (`reports/bc3-migrate-P3.md` Round 77), discharged by
`Env.exitLiveStepCarryE_all` up to the outer-frame steps (`Env.exitStep_outerKillCarry_TODO`).
-/

@[expose] public section

namespace BorrowCheck.LLBCA.Call

/-! ### P3 across the cascade's node rewrites (round 20b) -/

/-- P3 across a write of a node at a full path of a named-or-anonymous binding, with the
    side conditions of `Env.TrackedUncrossable.envWrite_same`. -/
theorem _root_.BorrowCheck.LLBCA.Env.TrackedUncrossable.nodeWrite {D : BC.DeclCtx} {L Φ : Nat → Finset Lifetime}
    {Ω : Env} {i : Nat} {b : BC.Binder} {root out u x : Value} {R : PathElems}
    (hP3 : Env.TrackedUncrossable D L Φ Ω) (hget : Ω.bindings[i]? = some (b, root))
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
      (α₀ ∈ L k ∧ α₀ ∉ Φ k) ∨ ∃ a, α₁ = some a ∧ a ∈ L k ∧ a ∉ Φ k) :
    Env.TrackedUncrossable D L Φ (Ω.update i out) := by
  have hl : Ω.lookup i = some root := by simp [Env.lookup, hget]
  exact hP3.envWrite_same (π := ⟨i, R⟩) (.base hl hr) (.base hl hw rfl) hc hB hS hK hM hview

/-- P3 across a NORM / LOWER of a mutable borrow's view to `∅`: same children and spines (the
    view is read by neither), and the new view is not tracked. -/
theorem _root_.BorrowCheck.LLBCA.Env.TrackedUncrossable.mbNone {D : BC.DeclCtx} {L Φ : Nat → Finset Lifetime}
    {Ω : Env} {i : Nat} {b : BC.Binder} {root out : Value} {R : PathElems} {ℓ : LoanId}
    {α₀ : Lifetime} {α : Option Lifetime} {τ_p_0 τ_p : BC.Ty} {w : Value}
    (hP3 : Env.TrackedUncrossable D L Φ Ω) (hget : Ω.bindings[i]? = some (b, root))
    (hr : Read root R (.mutBorrow ℓ α₀ α τ_p_0 τ_p w))
    (hw : Write root R (.mutBorrow ℓ α₀ none τ_p_0 τ_p w) out) :
    Env.TrackedUncrossable D L Φ (Ω.update i out) := by
  refine hP3.nodeWrite hget hr hw (fun e => Value.childAt_mutBorrow_view e) (fun Y hY => ?_)
    (fun Y hY => ?_) (fun _ _ _ _ _ _ _ _ he => by cases he) (fun _ _ _ _ _ _ he => ?_)
    (fun _ _ _ _ _ _ _ _ he _ ha => ?_)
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

/-- P3 across a re-choice of an activated reserved loan's future type (ActLOWER). -/
theorem _root_.BorrowCheck.LLBCA.Env.TrackedUncrossable.arlFuture {D : BC.DeclCtx} {L Φ : Nat → Finset Lifetime}
    {Ω : Env} {i : Nat} {b : BC.Binder} {root out : Value} {R : PathElems}
    {a : Option Lifetime} {τ_p τ_c : BC.Ty} {β : Option Lifetime} {τ_f τ'_f : BC.Ty}
    {c : Value} (hP3 : Env.TrackedUncrossable D L Φ Ω) (hget : Ω.bindings[i]? = some (b, root))
    (hr : Read root R (.activatedResLoan a τ_p τ_c β τ_f c))
    (hw : Write root R (.activatedResLoan a τ_p τ_c β τ'_f c) out) :
    Env.TrackedUncrossable D L Φ (Ω.update i out) := by
  refine hP3.nodeWrite hget hr hw (fun e => by cases e with | deref | loan | bot | var | cycle | field | ifThenElse => rfl) (fun Y hY => ?_)
    (fun Y hY => ?_) (fun _ _ _ _ _ _ _ _ he => by cases he) (fun _ _ _ _ _ _ he => by cases he)
    (fun _ _ _ _ _ _ _ _ he => by cases he)
  · cases Y with
    | nil => simp [Value.BoxBorrowAlong]
    | cons e Y => simp [Value.BoxBorrowAlong] at hY
  · cases Y with
    | nil => simp [Value.FoldedSpineAlong]
    | cons e Y =>
        cases e with
        | loan => simpa [Value.FoldedSpineAlong] using hY
        | _ => simp [Value.FoldedSpineAlong] at hY

/-- P3 across a demotion of a reserved loan (P-DEMOTE): the demoted loan is entered by no
    folded spine. -/
theorem _root_.BorrowCheck.LLBCA.Env.TrackedUncrossable.demote {D : BC.DeclCtx} {L Φ : Nat → Finset Lifetime}
    {Ω : Env} {i : Nat} {b : BC.Binder} {root out : Value} {R : PathElems} {ℓ : LoanId}
    {α₀ : Lifetime} {α : Option Lifetime} {τ_p : BC.Ty} {v_c : Value} {vis : Bool}
    {β₀ : Lifetime} {β : Option Lifetime} {τ_f : BC.Ty} {τs_f : List BC.Ty}
    (hP3 : Env.TrackedUncrossable D L Φ Ω) (hget : Ω.bindings[i]? = some (b, root))
    (hr : Read root R (.resLoan true ℓ α₀ α τ_p v_c vis β₀ β τ_f τs_f))
    (hw : Write root R (.resLoan false ℓ α₀ none τ_p v_c true β₀ β τ_f τs_f) out) :
    Env.TrackedUncrossable D L Φ (Ω.update i out) := by
  refine hP3.nodeWrite hget hr hw (fun e => by cases e with | deref | loan | bot | var | cycle | field | ifThenElse => rfl) (fun Y hY => ?_)
    (fun Y hY => ?_) (fun _ _ _ _ _ _ _ _ he => by cases he) (fun _ _ _ _ _ _ he => by cases he)
    (fun _ _ _ _ _ _ _ _ he => by cases he)
  · cases Y with
    | nil => simp [Value.BoxBorrowAlong]
    | cons e Y => simp [Value.BoxBorrowAlong] at hY
  · cases Y with
    | nil => simp [Value.FoldedSpineAlong]
    | cons e Y => simp [Value.FoldedSpineAlong] at hY

/-- The full-path read and write of a field rewrite inside a folded value. -/
theorem Env.fieldWrite_full {root out : Value} {Q P : PathElems} {T : String} {n : Nat}
    {h : Option AdtHeader} {τs : List BC.Ty} {vs : List Value} {ηs : List Lifetime}
    {ζ : Option Lifetime} {φ : Bool} {k : Nat} (hk : k < vs.length) {u x f' : Value}
    (hrK : Read root Q (.adt T n false h τs vs ηs ζ φ))
    (hwK : Write root Q (.adt T n false h τs (vs.set k f') ηs ζ φ) out)
    (hru : Read vs[k] P u) (hwu : Write vs[k] P x f') :
    Read root (Q ++ .field k :: P) u ∧ Write root (Q ++ .field k :: P) x out :=
  ⟨hrK.append (Read.cons_iff.mpr ⟨vs[k], by simp [Value.childAt, hk], hru⟩),
    Write.append hrK (.fieldAdt rfl (List.getElem?_eq_getElem hk) rfl rfl hwu) hwK⟩

/-- **P3 across a LOWER below a folded value, in any frame** (round 25): the lowered fold keeps
    its fields, type arguments and annotations; only its header's lifetime arguments change
    (`Env.TrackedUncrossable.envWrite_sameH`, whose `hK` admits exactly that). -/
theorem _root_.BorrowCheck.LLBCA.Env.TrackedUncrossable.lowerStepF {D : BC.DeclCtx}
    {Δ : TyVarCtx} {Γ : BC.LftCtx} {L Φ : Nat → Finset Lifetime} {i : Nat} {Ω Ω' : Env}
    (hP3 : Env.TrackedUncrossable D L Φ Ω) (h : Env.LowerStepAtDepthF D Δ Γ i Ω Ω') :
    Env.TrackedUncrossable D L Φ Ω' := by
  obtain ⟨x, root, out, Q, T, n, αs, θ₀, τs, vs, ηs, ζ, φ, k, hk, P, T₁, n₁, αs₁, αs'₁, θ₁, τs₁,
    vs₁, ηs₁, φ₁, T_d₁, hlen₁, f', hget, -, hrK, hwK, -, -, hrc, hwP, -, -, -, -, -, -,
    rfl⟩ := h
  obtain ⟨hr, hw⟩ := Env.fieldWrite_full hk hrK hwK hrc hwP
  have hl : Ω.lookup i = some root := by simp [Env.lookup, hget]
  refine hP3.envWrite_sameH (π := ⟨i, Q ++ .field k :: P⟩) (.base hl hr) (.base hl hw rfl)
    (fun e => by cases e with | var | loan | cycle | deref | field _ | ifThenElse | bot => rfl)
    (fun Y hY => ?_) (fun Y hY => ?_)
    (fun _ _ _ _ _ _ _ _ _ he => ?_) (fun _ _ _ _ _ _ he => by cases he)
    (fun _ _ _ _ _ _ _ _ he => by cases he)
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

/-- **Residue: an End-exit cascade or WRAP step that changes the outer frames carries the caller
    kill-steps** (design v17 R18.1/R18.2; `reports/bc3-w3-r17.md` §4). The steps that keep the
    outer frames carry them by `Call.Env.KillCarry.of_outFrames_eq`
    (`Env.exitStep_killCarry`), the live step's PIN by `Call.Env.KillCarry.pin`
    (`Env.exitLivePin`); this is the rest: a LOWER/NORM/ActNORM/ActLOWER/DEMOTE or an activated
    terminal WRAP (`Env.ExitCascadeStep`, `Env.ExitWrapStepAct`) writing in an outer frame. Round
    49: the field arm of the terminal WRAP is no longer part of it (`Env.exitStep_killCarry` closes
    it by `Env.ExitWrapStepField.killCarry`, F-N, no P3 needed).

    TODO(selfref): **FALSE as stated** at the activated WRAP arm without P3 (design R27.36 §3.2,
    crate CBK of `reports/bc3-inv-walk.md`): the WRAP arm is restated with the `P3D` premise as
    `Env.exitStep_outerKillCarry` (`Cleanup/PostWalk.lean`, residue `Env.WalkOpen.exitWrapArm`,
    round 36); this statement is kept only because the exit pass (`Env.ExitLiveStepCarryE`,
    `end_pins_exit_carry_of`, consumed by `MetadataChoice`) does not thread P3D yet (w1's E1).
    Once it does, this residue narrows to its **cascade arm** (`h : Env.ExitCascadeStep …`,
    renamed `Env.exitCascade_outerKillCarry_TODO`), the genuine residue below.
    Round m9 (`reports/bc3-w4-m9.md`): that threading is **blocked as designed**. `Env.P3D`'s
    TU-D half is FALSE at the End's entry (`reports/bc3-design-k11.md` K2) and was dropped from the
    End run (`Env.TrackedUncrossable.endPhase_TODO` (iii-e)), so B8 has no source for
    `Env.P3D D L Φ Ω_w` at the carry's families. The TU available there (`Env.TrackedUncrossable`)
    does not exclude crate KD (an ARL anchor, not a folded-field one). KC-3's replacement premise
    (`Env.CarryLevels Z L`) is ungrounded: `Z` is free, and `Env.WalkOpen.actCrossedEntry` is
    FALSE at `Z := fun _ => ∅` on crate KC (`reports/bc3-inv-kc1.md` §2). The act-WRAP arm needs a
    tracked fact grounded at the call entry (supervisor decision, report §3).
    Cascade arm: TRUE-argued (medium) for reachable states, UNKNOWN as stated (a Lean
    proposition over the step relation from `sim_inv`'s FKS-free part). The cascade writes inside a
    folded field at a folded spine (`exitCascade_write`), so a tracked `E` above the fold keeps its
    BC view (`of_toBC_eq`); a tracked `E` inside the folded field above the written `M` (R18.1 row
    (B)) is closed when `M`'s view is dead (`LoanSpineCrossTracked.of_deadView`) or the region from
    `E` to `M` is dead (`normCross_struct_cases`). The remaining region — a hidden lifetime anchored
    to `M`'s view — is excluded by R18.2 from history only: a pre-existing `M` was protected at the
    call entry and stays protected (`outerProt_persist`), an arrival `M` was typed against a
    caller-era snapshot (`killStep_loan_snapshot_le`, not mechanized); `sim_inv` carries neither
    fact. Open case: a loan between `E` and `M` (shared, fake, `resLoan true`, activated), the
    loan-spine crossing shared with `exitLiveWalkNorm` (R27.12 F2), not known FALSE. The outer WRAP
    is `Call.Env.KillCarry.outerWrapAtH`'s shape: its crossing premise is the same R18.2 fact, and
    its `hcrossH : Call.Env.WrapCrossHAt …` obligation (the hidden-chain crossing of the wrap,
    reviewed base224→229) is **UNKNOWN**.
    The P3 half (`Env.TrackedUncrossable` across the step) is no longer part of this residue: every
    cascade step carries it in any frame (`Env.exitCascadeStep_tu`; the LOWER since round 25 by
    `Env.TrackedUncrossable.lowerStepF`, from the header-changing `envWrite_sameH`), and WRAP by
    `Env.TrackedUncrossable.envWrite_bot`. -/
theorem Env.exitStep_outerKillCarry_TODO {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : BC.LftCtx}
    {Ω Ω' : Env} (hinv : Env.SimInvariantCore D Δ Γ Ω) (hpre : Env.EndPinPremises D Δ Γ Ω)
    (h : Env.ExitCascadeStep D Δ Γ Ω Ω' ∨ Env.ExitWrapStepAct D Δ Γ Ω Ω')
    (hout : Ω'.outFrames ≠ Ω.outFrames) (L Φ : Nat → Finset Lifetime)
    (hL : ∀ k a, a ∈ L k → a ∈ Γ.frozen) :
    Env.KillCarry D Δ L Φ Γ Ω Γ Ω' := by
  sorry

/-- **An End-exit cascade or WRAP step carries the caller kill-steps**: when it keeps the outer
    frames, by `Call.Env.KillCarry.of_outFrames_eq` (the step keeps the hidden lifetimes and the
    anchor pairs); otherwise a field WRAP by `Env.ExitWrapStepField.killCarry`, and the rest the
    residue `Env.exitStep_outerKillCarry_TODO`. -/
theorem Env.exitStep_killCarry {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : BC.LftCtx} {Ω Ω' : Env}
    (hinv : Env.SimInvariantCore D Δ Γ Ω) (hpre : Env.EndPinPremises D Δ Γ Ω)
    (h : Env.ExitCascadeStep D Δ Γ Ω Ω' ∨ Env.ExitWrapStep D Δ Γ Ω Ω')
    (L Φ : Nat → Finset Lifetime) (hL : ∀ k a, a ∈ L k → a ∈ Γ.frozen) :
    Env.KillCarry D Δ L Φ Γ Ω Γ Ω' := by
  by_cases hout : Ω'.outFrames = Ω.outFrames
  · have hha : Ω'.hidden = Ω.hidden ∧ Ω'.anchors = Ω.anchors := by
      rcases h with hc | hw
      · obtain ⟨-, -, -, -, -, hh, ha, -⟩ := hc.facts hinv hpre
        exact ⟨hh, ha⟩
      · obtain ⟨-, -, -, -, -, hh, ha, -⟩ := hw.facts hinv hpre
        exact ⟨hh, ha⟩
    exact Env.KillCarry.of_outFrames_eq hout (fun a ha => by rw [hha.1] at ha; exact ha)
      (fun p hp => by rw [hha.2]; exact hp)
  · rcases h with hc | hA | hF
    · exact Env.exitStep_outerKillCarry_TODO hinv hpre (.inl hc) hout L Φ hL
    · exact Env.exitStep_outerKillCarry_TODO hinv hpre (.inr hA) hout L Φ hL
    · exact hF.killCarry hinv hpre L Φ Γ

/-- **P3 across an End-exit cascade step**, in any frame, by its node rewrite: a LOWER by
    `Env.TrackedUncrossable.lowerStepF`; a NORM, ActNORM, ActLOWER or DEMOTE by
    `Env.TrackedUncrossable.mbNone`, `arlFuture`, `demote`. -/
theorem Env.exitCascadeStep_tu {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : BC.LftCtx} {Ω Ω' : Env}
    (h : Env.ExitCascadeStep D Δ Γ Ω Ω') (L Φ : Nat → Finset Lifetime)
    (hP3 : Env.TrackedUncrossable D L Φ Ω) : Env.TrackedUncrossable D L Φ Ω' := by
  obtain ⟨i, hL | hN | hA | hAL | hDm⟩ := h
  · exact hP3.lowerStepF hL
  · obtain ⟨x, root, out, Q, T, n, αs, θ₀, τs, vs, ηs, ζ, φ, k, hk, P, ℓ, α₀, α, τ_p_0, τ_p, w,
      f', act, hget, hQ, hrK, hwK, -, hP, -, hrc, hwP, -, -, -, rfl⟩ := hN
    obtain ⟨hr, hw⟩ := Env.fieldWrite_full hk hrK hwK hrc hwP
    exact hP3.mbNone hget hr hw
  · obtain ⟨x, root, out, Q, u, c, c', τ_s, P, ℓ, α₀, α, τ_p_0, τ_p, w, hget, hQ, hrK, hwK, hs,
      hc, -, hP, hrc, hwP, -, -, -, rfl⟩ := hA
    obtain ⟨hr, hw, -⟩ := Env.ActNormStep.readWrite hrK hwK hs hc hrc hwP
    exact hP3.mbNone hget hr hw
  · obtain ⟨x, root, out, Q, T, n, αs, θ₀, τs, vs, ηs, ζ, φ, k, hk, P, a, τ_p, τ_c, β, τ_f, τ'_f,
      c, f', hget, hQ, hrK, hwK, -, hP, hrc, hwP, -, -, -, -, -, -, -, -, rfl⟩ := hAL
    obtain ⟨hr, hw⟩ := Env.fieldWrite_full hk hrK hwK hrc hwP
    exact hP3.arlFuture hget hr hw
  · obtain ⟨x, root, out, Q, T, n, αs, θ₀, τs, vs, ηs, ζ, φ, k, hk, P, ℓ, α₀, β₀, α, β, τ_p, v_c,
      vis, τ_f, τs_f, f', hget, hQ, hrK, hwK, -, hP, hrc, hwP, -, -, -, -, -, rfl⟩ := hDm
    obtain ⟨hr, hw⟩ := Env.fieldWrite_full hk hrK hwK hrc hwP
    exact hP3.demote hget hr hw

/-- **The live cascade carries the caller kill-steps**, step by step (`Env.exitStep_killCarry`),
    the FKS-free part of `sim_inv` and the pin premises carried along (`Env.ExitCascadeStep.facts`). -/
theorem Env.exitCascade_killCarry {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : BC.LftCtx} {Ω Ω₁ : Env}
    (h : Relation.ReflTransGen (Env.ExitCascadeStep D Δ Γ) Ω Ω₁)
    (hinv : Env.SimInvariantCore D Δ Γ Ω) (hpre : Env.EndPinPremises D Δ Γ Ω)
    (L Φ : Nat → Finset Lifetime) (hL : ∀ k a, a ∈ L k → a ∈ Γ.frozen) :
    Env.KillCarry D Δ L Φ Γ Ω Γ Ω₁ ∧ Env.SimInvariantCore D Δ Γ Ω₁ ∧
      Env.EndPinPremises D Δ Γ Ω₁ ∧
      ∀ L' Φ' : Nat → Finset Lifetime,
        Env.TrackedUncrossable D L' Φ' Ω → Env.TrackedUncrossable D L' Φ' Ω₁ := by
  induction h with
  | refl => exact ⟨Env.KillCarry.refl Γ Ω, hinv, hpre, fun _ _ h => h⟩
  | tail _ hs ih =>
      obtain ⟨hk, hc, hp, htu⟩ := ih
      obtain ⟨-, hc', hp', -⟩ := hs.facts hc hp
      exact ⟨hk.trans (Env.exitStep_killCarry hc hp (.inl hs) L Φ hL), hc', hp',
        fun L' Φ' h => Env.exitCascadeStep_tu hs L' Φ' (htu L' Φ' h)⟩

/-- **Every End-exit live step carries the caller kill-steps**, for every tracked family of frozen
    lifetimes (`Ar := True`; `reports/bc3-inv-l72-flip.md` §2.2–§2.4, option (A)): the live step
    of `Env.exitLiveStep` (the walk, its cascade, then a PIN or the terminal WRAP), run with the
    `endable` evidence `hend` of the roots in `E` (`S` empty), as `end_pins_exit_carry_of`; the carry by
    `Env.exitCascade_killCarry`, `Env.exitStep_killCarry` (WRAP) and `Env.exitLivePin` (PIN).
    The kit conjunct is kept as by `Env.exitLiveStep`. The outer-frame steps are the residue
    `Env.exitStep_outerKillCarry_TODO`. -/
theorem Env.exitLiveStepCarryE_all {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : BC.LftCtx}
    (E : String → Prop) : Env.ExitLiveStepCarryE D Δ Γ E (fun _ _ => True) := by
  intro Ω hinv hpre hend hdead hod hstar Fz hfz hopf
  have hadr : Env.ArlDeadRegionProtOn (fun _ => False) Γ Ω :=
    Env.ArlDeadRegionProtOn.of_false fun _ h => h
  obtain ⟨Ω₁, hch, hfr, -, hM⟩ :=
    Env.exitLiveWalkDR Ω hinv hpre hend hdead hod hstar hadr hfz hopf
  obtain ⟨hr, hinv₁, hpre₁, hto, hft, hhid, hanc, hvar, hom⟩ :=
    Env.exitCascade_simInvariantPending hch hinv hpre hfr
  have hD := hinv.core.wellFormedAndLive.declsWf
  have hrl := Env.exitCascade_rlTrueCount_le hD hch
  have hkc₁ : ∀ L Φ : Nat → Finset Lifetime, (∀ k a, a ∈ L k → a ∈ Γ.frozen ∧ True) →
      Env.KillCarry D Δ L Φ Γ Ω Γ Ω₁ := fun L Φ hL =>
    (Env.exitCascade_killCarry hch hinv.toCore hpre L Φ fun k a ha => (hL k a ha).1).1
  have htu₁ : ∀ L Φ : Nat → Finset Lifetime,
      Env.TrackedUncrossable D L Φ Ω → Env.TrackedUncrossable D L Φ Ω₁ :=
    (Env.exitCascade_killCarry hch hinv.toCore hpre (fun _ => ∅) (fun _ => ∅)
      (fun _ _ ha => absurd ha (Finset.notMem_empty _))).2.2.2
  rcases hM with ⟨π, x, root, ℓ, α₀, τ_p_0, τ_p, v_c, hget, hrr, hpa, hnv, hpin⟩ |
    ⟨Ω₂, hw, hfr₂⟩ | hlt | ⟨Ω₂, hwv⟩ | ⟨Ω₂, hwd⟩
  · obtain ⟨Ω₂, hr₂, hinv₂, hpre₂, hto₂, hft₂, hhid₂, hanc₂, hvar₂, hom₂, hK₂, hkc₂⟩ :=
      Env.exitLivePin hinv₁ hpre₁ hget hrr hpa hnv hpin
    have hrl₂ : Ω₂.rlTrueCount = Ω₁.rlTrueCount :=
      hK₂ _ (Env.rlTrueCount_pinStable Γ Ω₁.rlTrueCount) rfl
    exact ⟨Ω₂, hr.trans hr₂, hinv₂, hpre₂, hto₂.trans hto, hft.trans hft₂, hhid₂.trans hhid,
      hanc₂.trans (hanc ▸ List.Perm.refl _), fun hx => ⟨_, hvar (hvar₂ hx)⟩,
      Env.WalkLt.of_om (by omega) (by omega),
      fun hk => hK₂ _ (Env.ExitKit.pinStable D Δ Γ) (hk.exitCascade hD hch),
      fun L Φ hL => (hkc₁ L Φ hL).trans (hkc₂ L Φ Γ),
      fun L Φ h => hK₂ _ (Env.TrackedUncrossable.pinStable D Γ L Φ) (htu₁ L Φ h)⟩
  · obtain ⟨hr₂, hinv₂, hpre₂, hto₂, hft₂, hhid₂, hanc₂, hvar₂, hom₂, hk₂⟩ :=
      Env.exitWrap_simInvariantPending hw hinv₁ hpre₁ hfr₂
    obtain ⟨-, -, -, -, -, -, -, -, -, π, x, root, c, τ_b, Α, hget, hrw, hww, -, -, -,
      -⟩ := hw.facts hinv₁.toCore hpre₁
    have hrl₂ : Ω₂.rlTrueCount = Ω₁.rlTrueCount := EnvWrite.rlTrueCount_wrap hrw hww
    refine ⟨Ω₂, hr.trans hr₂, hinv₂, hpre₂, hto₂.trans hto, hft.trans hft₂, hhid₂.trans hhid,
      (hanc₂.trans hanc) ▸ List.Perm.refl _, fun hx => ?_, Env.WalkLt.of_om (by omega) (by omega),
      fun hk => hk₂ (hk.exitCascade hD hch), fun L Φ hL => (hkc₁ L Φ hL).trans
        (Env.exitStep_killCarry hinv₁.toCore hpre₁ (.inr hw) L Φ fun k a ha => (hL k a ha).1),
      fun L Φ h => (htu₁ L Φ h).envWrite_bot hww⟩
    obtain ⟨ρ', hρ'⟩ := hvar₂ hx
    exact ⟨ρ', hvar hρ'⟩
  · exact ⟨Ω₁, hr, hinv₁, hpre₁, hto, hft, hhid, hanc ▸ List.Perm.refl _,
      fun hx => ⟨_, hvar hx⟩, Env.WalkLt.of_rl hlt, fun hk => hk.exitCascade hD hch, hkc₁,
      htu₁⟩
  · -- WRAP-V: `Env.ExitWrapVStep.facts`
    obtain ⟨hr₂, hinv₂, hpre₂, hto₂, hft₂, hhid₂, hanc₂, hvar₂, hk₂, -, hkc₂, htu₂⟩ :=
      hwv.facts hinv₁ hpre₁
    have hom₂ := hwv.openMbCount_lt
    have hrl₂ := hwv.rlTrueCount_eq
    refine ⟨Ω₂, hr.trans hr₂, hinv₂, hpre₂, hto₂.trans hto, hft.trans hft₂, hhid₂.trans hhid,
      (hanc₂.trans hanc) ▸ List.Perm.refl _, fun hx => ?_, Env.WalkLt.of_om (by omega) (by omega),
      fun hk => hk₂ (hk.exitCascade hD hch),
      fun L Φ hL => (hkc₁ L Φ hL).trans (hkc₂ L Φ fun k a ha => (hL k a ha).1),
      fun L Φ h => htu₂ L Φ (htu₁ L Φ h)⟩
    obtain ⟨ρ', hρ'⟩ := hvar₂ hx
    exact ⟨ρ', hvar hρ'⟩
  · -- WRAP-DR (W-DR): `Env.ExitWrapDRStep.facts`
    obtain ⟨hr₂, hinv₂, hpre₂, hto₂, hft₂, hhid₂, hanc₂, hvar₂, hk₂, -, hkc₂, htu₂⟩ :=
      hwd.1.facts hinv₁ hpre₁ hwd.2
    obtain ⟨hom₂, hrl₂⟩ := hwd.1.measure
    refine ⟨Ω₂, hr.trans hr₂, hinv₂, hpre₂, hto₂.trans hto, hft.trans hft₂, hhid₂.trans hhid,
      (hanc₂.trans hanc) ▸ List.Perm.refl _, fun hx => ?_, Env.WalkLt.of_om (by omega) (by omega),
      fun hk => hk₂ (hk.exitCascade hD hch),
      fun L Φ hL => (hkc₁ L Φ hL).trans (hkc₂ L Φ fun k a ha => (hL k a ha).1),
      fun L Φ h => htu₂ L Φ (htu₁ L Φ h)⟩
    obtain ⟨ρ', hρ'⟩ := hvar₂ hx
    exact ⟨ρ', hvar hρ'⟩

/-- **The depth-`1` outer forms at the End's entry**, in the thawed hidden extension with the
    escape `Γ.frozen` (`dead_forms_outer`, `Env.DeadFormsOuter.outerFormsF`): the source of
    `endPinsExitOF`'s `hof`, carried to the exit pass by the `outer` field of the phase's
    `KillCarry`. -/
theorem _root_.BorrowCheck.LLBCA.Env.SimInvariant.outerFormsF_thaw {D : BC.DeclCtx}
    {Δ : TyVarCtx} {Γ : BC.LftCtx} {Ω : Env} (h : Env.SimInvariant D Δ Γ [] Ω) :
    Env.OuterFormsF D Δ (Env.hctx Γ.thaw Ω) Γ.frozen 1 Ω := by
  have hdo : Env.DeadFormsOuter D Δ Γ Ω := by
    simpa only [Env.consAnonList_nil] using h.deadFormsOuter
  have hhw : Env.HiddenWf Γ Ω := by simpa only [Env.consAnonList_nil] using h.hiddenWf
  have hth : BC.Ctx.Le Γ Γ.thaw := ⟨fun _ hc => .assum hc, fun _ hx => .dead rfl hx⟩
  exact hdo.outerFormsF.mono (Env.hctx_le_mono hth hhw.not_live hhw.not_live)

/-- **The End-exit pins carrying `KillCarry` and P3** (R-PDF-OUT, `reports/bc3-w3-r20.md` §5): the same pass,
    given the depth-`1` outer forms at its entry for the tracked escape `F` (`hof`; at the End's
    exit pass, the entry's `dead_forms_outer` carried by the `outer` field of the phase's
    `KillCarry`, the wrap walk by the residue `Env.WalkOpen.walkKillCarry` under P3), the final
    kit by `Env.ExitKit.toSimKitH_of_outerForms` (`end_pins_exit_carry_of`). -/
theorem Env.KillCarry.endPinsExitOF {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ₀ Γ : BC.LftCtx}
    {F : Finset Lifetime} {E : String → Prop} {Ar : Nat → Lifetime → Prop}
    (hlc : Env.ExitLiveStepCarryE D Δ Γ E Ar) (hF : F ⊆ Γ.frozen) (hAr : ∀ k a, a ∈ F → Ar k a) :
    ∀ Ω : Env, Env.SimInvariantPending D Δ Γ Ω → Env.EndPinPremises D Δ Γ Ω →
      Env.ExitKit D Δ Γ Ω → Env.ExitEndable D Δ Γ E Ω →
      (∀ b ∈ Ω.bindings, ∀ {P name w}, Read b.2 P (.var name w) → w.Frozen Γ₀) →
      Env.OuterFormsF D Δ (Env.hctx Γ.thaw Ω) F 1 Ω →
      ∀ Fz : Finset Lifetime, (∀ a ∈ Fz, a ∈ Ω.hidden → a ∈ Env.prot Γ Ω) →
      ∃ Ω₁, Reorg D Δ Γ Ω Γ Ω₁ ∧ Env.SimInvariant D Δ Γ [] Ω₁ ∧ Ω₁.toBC = Ω.toBC ∧
        FrameTransport Ω.outFrames Ω₁.outFrames ∧
        (∀ b ∈ Ω₁.bindings, ∀ {P name w}, Read b.2 P (.var name w) → w.Frozen Γ₀) ∧
        (∀ L Φ : Nat → Finset Lifetime, (∀ k a, a ∈ L k → a ∈ F ∧ Ar k a) →
          Env.KillCarry D Δ L Φ Γ Ω Γ Ω₁) ∧
        ∀ L Φ : Nat → Finset Lifetime,
          Env.TrackedUncrossable D L Φ Ω → Env.TrackedUncrossable D L Φ Ω₁ := by
  intro Ω hpend hpre hk hend hvars hof Fz hfz
  obtain ⟨Ω₁, hr, hs, hto, hft, -, -, hvar, hkc, htu⟩ :=
    end_pins_exit_carry_of hlc _ Ω rfl hpend hpre hk hend hF hAr hof hfz
  exact ⟨Ω₁, hr, hs, hto, hft,
    binding_var_frozen_iff.mpr fun hx =>
      (hvar hx).elim fun _ h => binding_var_frozen_iff.mp hvars h,
    fun L Φ hL => hkc L Φ fun k a ha => ⟨hF (hL k a ha).1, (hL k a ha).2⟩, htu⟩

end BorrowCheck.LLBCA.Call

end
