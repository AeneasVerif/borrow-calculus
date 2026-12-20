module

public import BorrowCheck.LLBCA.Proofs.Sim.Reorg.EndLifetimes.ExitLive
public import BorrowCheck.LLBCA.Proofs.Sim.Reorg.EndLifetimes.ExitWrapCarry
public import BorrowCheck.LLBCA.Proofs.Sim.Call.Framing.Operations.WriteProvenance
public import BorrowCheck.LLBCA.Proofs.Sim.Reorg.EndLifetimes.ExitNormCarry
public import BorrowCheck.LLBCA.Proofs.Sim.Reorg.EndLifetimes.ExitSameFoldCarry
public import BorrowCheck.LLBCA.Proofs.Sim.Reorg.EndLifetimes.HideShrCarry356

/-!
# The caller kill-step carry across the End-exit pins (design v17 R18.4 (1))

`Call.Env.KillCarry.endPinsExitOF` is `end_pins_exit_carry_of` in the shape of w1's explicit
hypothesis `Env.EndPinsExitCarry` (`MetadataChoice`): the variable payloads' frozenness instead of
their read-back, and the tracked families bounded by a set `F` of frozen lifetimes, restricted at
each depth `k` to `Ar k` (the arrival-only carry, `reports/bc3-assess-g17.md` §4 (i) 2,
depth-indexed per `reports/bc3-swap-l7l8-aliases.md` Round 64). Its live steps are the
explicit hypothesis `Env.ExitLiveStepCarryE_m115I` (`reports/bc3-migrate-P3.md` Round 77; split
in round m118A, `reports/bc3-wI-m115.md` Checkpoint 3.1), discharged by
`Env.exitLiveStepCarryE_all` (`Call/Frame/ExitP3X.lean` since round m50, which threads P3-X):
the outer forms for every family (`Env.exitStep_outerForms_m118A`), the full carry under ACT-TU⁺
at the step's source (round m100A: the activated WRAP, `Env.ExitWrapStepAct.killCarry_actTU_m100A`,
`Call/Frame/ExitActTUPlus.lean`, both deleted in round m133A; round m105A: the two NORM arms, `ExitNormCarry.lean`; round
m110A: the LOWER, P-DEMOTE and ActLOWER arms, `ExitSameFoldCarry.lean`). Round m118A: the
former residue `Env.exitStep_outerKillCarry_TODO` (the activated arms where ACT-TU⁺ fails) is
deleted; ACT-TU⁺ at the pass's entry was the bridging row `actTuAtExit_m115I` (B8); round m122A:
it is a theorem from ACT-TU⁺ at the end of the End's runtime cleanup, the narrowed bridging row
`Env.P3DTransportOpen.actTuEndRun_m122A` (`Call/Frame/ActTUEndRun122.lean`, deleted in round
m133A). Round m128C
(`reports/bc3-wA-m124.md` plan Q1): the threaded fact is ACT-HF (`Env.TrackedActHiddenFree_m124A`,
the weakening of ACT-TU⁺, which is FALSE at m124's state DRS) instead of ACT-TU⁺. Round m133A
(design KEEP, `reports/bc3-wA-m131.md` Checkpoint 5): **no fact is threaded** — the activated WRAP
(`Env.ExitWrapStepAct.killCarry_m133A`) and ActNORM (`Env.ActNormStep.killCarry_m105A`) carry the
kill-steps for every family of frozen lifetimes with P3-X at the step's source, from their crossing
clause (since round m213A the kept form `Env.ActCrossKeptT_m131A`; the gap form and the residue
row `crossGapTracked_m131A` are deleted);
the bridging row `actTuEndRun_m122A` is deleted.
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

/-- **The outer activated WRAP keeps the outer forms, for every family** (round m118A,
    `reports/bc3-wI-m115.md` Checkpoint 3.1: no trackedness premise). When the step keeps the
    outer frames, `Call.Env.KillCarry.of_outFrames_eq`; otherwise the step's recorded crossing fact
    (F-H, `Env.WrapCrossHAtIn`) and `Call.Env.OuterFormsCarry.outerActWrap_oft`. -/
theorem _root_.BorrowCheck.LLBCA.Env.ExitWrapStepAct.outerForms_m118A {D : BC.DeclCtx}
    {Δ : TyVarCtx} {Γ : BC.LftCtx} {Ω Ω' : Env} (hinv : Env.SimInvariantCore D Δ Γ Ω)
    (hpre : Env.EndPinPremises D Δ Γ Ω) (h : Env.ExitWrapStepAct D Δ Γ Ω Ω')
    (L : Nat → Finset Lifetime) : Env.OuterFormsCarry D Δ L Γ Ω Γ Ω' := by
  obtain ⟨-, -, -, -, -, hh, ha, -⟩ := Env.ExitWrapStep.facts hinv hpre (.inl h)
  obtain ⟨i, x, root, out, Q, u, c, c', τ_s, P, n, τ_b, hget, -, hrK, hwK, hs, hc, -, -, hrc,
    hwP, -, -, -, -, -, -, -, hcH, -, -, -, rfl⟩ := h
  by_cases hout : (Ω.update i out).outFrames = Ω.outFrames
  · exact (Env.KillCarry.of_outFrames_eq (L := L) (Φ := L) hout
      (fun a ha' => by rw [hh] at ha'; exact ha') (fun q hq => by rw [ha]; exact hq)
      (Env.hctx_up_of_sub (Finset.Subset.refl _) (fun a ha' => .inl (by rw [hh]; exact ha'))
        (fun _ _ hl hnh => ⟨hl, fun h' => hnh (by rw [hh] at h'; exact h')⟩))).outer
  have hi : Ω.curFrame.bindings.length ≤ i := by
    by_contra hlt
    exact hout (Env.outFrames_update_of_lt Ω i out (Nat.lt_of_not_le hlt))
  have hl : Ω.lookup i = some root := by simp [Env.lookup, hget]
  exact Env.OuterFormsCarry.outerActWrap_oft hl hrK hwK hs hc hrc hwP hh ha (hcH hi)

/-- **An End-exit cascade step keeps the outer forms, for every family** (round m118A): when it
    keeps the outer frames by `Call.Env.KillCarry.of_outFrames_eq`; otherwise the `outer` field of
    the proved carries of LOWER, NORM at depth, ActLOWER and P-DEMOTE (every family, read at the
    untracked family `Φ := L`), and `Env.ActNormStep.outerForms_m118A` for the ActNORM. -/
theorem Env.exitCascadeStep_outerForms_m118A {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : BC.LftCtx}
    {Ω Ω' : Env} (hinv : Env.SimInvariantCore D Δ Γ Ω) (hpre : Env.EndPinPremises D Δ Γ Ω)
    (h : Env.ExitCascadeStep D Δ Γ Ω Ω') (L : Nat → Finset Lifetime) :
    Env.OuterFormsCarry D Δ L Γ Ω Γ Ω' := by
  obtain ⟨-, -, -, -, -, hh, ha, -⟩ := h.facts hinv hpre
  by_cases hout : Ω'.outFrames = Ω.outFrames
  · have hU : Ω'.upConstraints = Ω.upConstraints := (h.pos hh ha).upEq
    exact (Env.KillCarry.of_outFrames_eq (L := L) (Φ := L) hout
      (fun a ha' => by rw [hh] at ha'; exact ha') (fun p hp => by rw [ha]; exact hp)
      (Env.hctx_up_of_sub (le_of_eq hU.symm) (fun a ha' => .inl (by rw [hh]; exact ha'))
        (fun _ _ hl hnh => ⟨hl, fun h' => hnh (by rw [hh] at h'; exact h')⟩))).outer
  · obtain ⟨i, hLw | hN | hA | hAL | hDm | hNR | hAD | hAH | hSA | hNU | hAM | hAU | hAR | hAB⟩ := h
    rotate_right 1
    · /- round m512A / m552A: ActLOWER-B or ActLOWER-BA (current frame) -/
      obtain ⟨out, hcur, rfl⟩ := hAB.cur_m552A
      exact absurd (Env.outFrames_update_of_lt Ω i out hcur) hout
    rotate_right 1
    · /- round m483A: ActNRAISE (current frame) -/
      obtain ⟨x, root, out, Q, u, c, c', τ_s, S, T, n, αs, αs', θ, τs, τs', vs, ηs, φ, T_d,
        -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, hcur, -, rfl⟩ := hAR
      exact absurd (Env.outFrames_update_of_lt Ω i out hcur) hout
    rotate_right 2
    · obtain ⟨x, root, out, Q, u, c, τ_s, ℓ, ρ, hget, hcur, -, -, -, -, -, -, -, -, -, -, -,
        rfl⟩ := hAM.pos_m475B
      exact absurd (Env.outFrames_update_of_lt Ω i out hcur) hout
    rotate_right 1
    · obtain ⟨x, root, out, Q, T, n, αs, θ₀, τs, vs, ηs, ζ, φ, k, hk, P, T₁, n₁, h₁, τs₁, vs₁, φ₁,
        T_d₁, f', -, -, -, -, -, -, -, -, -, -, -, -, hcur, -, rfl⟩ := hNU
      exact absurd (Env.outFrames_update_of_lt Ω i out hcur) hout
    · obtain ⟨x, root, out, Q, u, c, c', τ_s, S, T, n, hd, τs, vs, φ, T_d,
        -, -, -, -, -, -, -, -, -, -, -, -, -, -, hcur, -, rfl⟩ := hAU
      exact absurd (Env.outFrames_update_of_lt Ω i out hcur) hout
    · exact (hLw.killCarry_m110A hh ha hinv.core.wellFormedAndLive.toWellFormed.variantsWf L L).outer
    · exact (hN.killCarry_m105A hinv L L).outer
    · exact hA.outerForms_m118A hinv L
    · exact (hAL.killCarry_m110A hh ha hout L L).outer
    · exact (hDm.killCarry_m110A hinv hh ha hout L L).outer
    · obtain ⟨x, root, out, Q, T, n, αs, θ₀, τs, vs, ηs, ζ, φ, k, hk, P, T₁, n₁, αs₁, αs'₁, θ₁, τs₁,
      τs'₁, vs₁, ηs₁, φ₁, f', -, -, -, -, -, -, -, -, -, -, -, -, -, -, hcur, -, rfl⟩ := hNR
      exact absurd (Env.outFrames_update_of_lt Ω i out hcur) hout
    · exact (hAD.killCarry_m339A hinv hh ha hout L L).outer
    · exact (hAH.killCarry_m356B hinv hh ha L L).outer
    · obtain ⟨x, root, out, Q, S, u, c, c', τ_s, a, τ_p, τ_c, β, τ_f, τ'_f, c₁, -, -, -, -, -, -,
        -, -, -, -, -, hcur, -, rfl⟩ := hSA.pos
      exact absurd (Env.outFrames_update_of_lt Ω i out hcur) hout

/-- **An End-exit cascade step carries the caller kill-steps** (round m118A; the
    former residue `Env.exitStep_outerKillCarry_TODO` is deleted, `reports/bc3-wI-m115.md`
    Checkpoint 3.1): when it keeps the outer frames, by `Call.Env.KillCarry.of_outFrames_eq` (the
    step keeps the hidden lifetimes and the anchor pairs); otherwise a NORM at depth by
    `Env.NormStepAtDepthFN.killCarry_m105A`, an ActNORM by `Env.ActNormStep.killCarry_m105A` (round
    m133A: for a family of frozen lifetimes `hL` (round m183A: the dead P3-X premise `hP3` dropped), design KEEP; round
    m118A: its dead-view crossing fact is a clause of the step), a LOWER by
    `Env.LowerStepAtDepthF.killCarry_m110A`, an ActLOWER by `Env.ActLowerStep.killCarry_m110A`, a
    P-DEMOTE by `Env.DemoteStepAtDepthFC.killCarry_m110A`. -/
theorem Env.exitCascadeStep_killCarry_m100A {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : BC.LftCtx}
    {Ω Ω' : Env} (hinv : Env.SimInvariantCore D Δ Γ Ω) (hpre : Env.EndPinPremises D Δ Γ Ω)
    (h : Env.ExitCascadeStep D Δ Γ Ω Ω') (L Φ : Nat → Finset Lifetime) :
    Env.KillCarry D Δ L Φ Γ Ω Γ Ω' := by
  obtain ⟨-, -, -, -, -, hh, ha, -⟩ := h.facts hinv hpre
  by_cases hout : Ω'.outFrames = Ω.outFrames
  · have hU : Ω'.upConstraints = Ω.upConstraints := (h.pos hh ha).upEq
    exact Env.KillCarry.of_outFrames_eq hout (fun a ha' => by rw [hh] at ha'; exact ha')
      (fun p hp => by rw [ha]; exact hp)
      (Env.hctx_up_of_sub (le_of_eq hU.symm) (fun a ha' => .inl (by rw [hh]; exact ha'))
        (fun _ _ hl hnh => ⟨hl, fun h' => hnh (by rw [hh] at h'; exact h')⟩))
  · obtain ⟨i, hLw | hN | hA | hAL | hDm | hNR | hAD | hAH | hSA | hNU | hAM | hAU | hAR | hAB⟩ := h
    rotate_right 1
    · /- round m512A / m552A: ActLOWER-B or ActLOWER-BA (current frame) -/
      obtain ⟨out, hcur, rfl⟩ := hAB.cur_m552A
      exact absurd (Env.outFrames_update_of_lt Ω i out hcur) hout
    rotate_right 1
    · /- round m483A: ActNRAISE (current frame) -/
      obtain ⟨x, root, out, Q, u, c, c', τ_s, S, T, n, αs, αs', θ, τs, τs', vs, ηs, φ, T_d,
        -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, hcur, -, rfl⟩ := hAR
      exact absurd (Env.outFrames_update_of_lt Ω i out hcur) hout
    rotate_right 2
    · obtain ⟨x, root, out, Q, u, c, τ_s, ℓ, ρ, hget, hcur, -, -, -, -, -, -, -, -, -, -, -,
        rfl⟩ := hAM.pos_m475B
      exact absurd (Env.outFrames_update_of_lt Ω i out hcur) hout
    rotate_right 1
    · obtain ⟨x, root, out, Q, T, n, αs, θ₀, τs, vs, ηs, ζ, φ, k, hk, P, T₁, n₁, h₁, τs₁, vs₁, φ₁,
        T_d₁, f', -, -, -, -, -, -, -, -, -, -, -, -, hcur, -, rfl⟩ := hNU
      exact absurd (Env.outFrames_update_of_lt Ω i out hcur) hout
    · obtain ⟨x, root, out, Q, u, c, c', τ_s, S, T, n, hd, τs, vs, φ, T_d,
        -, -, -, -, -, -, -, -, -, -, -, -, -, -, hcur, -, rfl⟩ := hAU
      exact absurd (Env.outFrames_update_of_lt Ω i out hcur) hout
    · exact hLw.killCarry_m110A hh ha hinv.core.wellFormedAndLive.toWellFormed.variantsWf L Φ
    · exact hN.killCarry_m105A hinv L Φ
    · exact hA.killCarry_m105A hinv L Φ
    · exact hAL.killCarry_m110A hh ha hout L Φ
    · exact hDm.killCarry_m110A hinv hh ha hout L Φ
    · obtain ⟨x, root, out, Q, T, n, αs, θ₀, τs, vs, ηs, ζ, φ, k, hk, P, T₁, n₁, αs₁, αs'₁, θ₁, τs₁,
      τs'₁, vs₁, ηs₁, φ₁, f', -, -, -, -, -, -, -, -, -, -, -, -, -, -, hcur, -, rfl⟩ := hNR
      exact absurd (Env.outFrames_update_of_lt Ω i out hcur) hout
    · exact hAD.killCarry_m339A hinv hh ha hout L Φ
    · exact hAH.killCarry_m356B hinv hh ha L Φ
    · obtain ⟨x, root, out, Q, S, u, c, c', τ_s, a, τ_p, τ_c, β, τ_f, τ'_f, c₁, -, -, -, -, -, -,
        -, -, -, -, -, hcur, -, rfl⟩ := hSA.pos
      exact absurd (Env.outFrames_update_of_lt Ω i out hcur) hout

/-- **An End-exit cascade or WRAP step keeps the outer forms, for every family** (round m118A):
    a cascade step by `Env.exitCascadeStep_outerForms_m118A`, an activated WRAP by
    `Env.ExitWrapStepAct.outerForms_m118A`, a field WRAP by the `outer` field of
    `Env.ExitWrapStepField.killCarry`. -/
theorem Env.exitStep_outerForms_m118A {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : BC.LftCtx}
    {Ω Ω' : Env} (hinv : Env.SimInvariantCore D Δ Γ Ω) (hpre : Env.EndPinPremises D Δ Γ Ω)
    (h : Env.ExitCascadeStep D Δ Γ Ω Ω' ∨ Env.ExitWrapStep D Δ Γ Ω Ω')
    (L : Nat → Finset Lifetime) : Env.OuterFormsCarry D Δ L Γ Ω Γ Ω' := by
  rcases h with hc | hA | hF | hC
  · exact Env.exitCascadeStep_outerForms_m118A hinv hpre hc L
  · exact Env.ExitWrapStepAct.outerForms_m118A hinv hpre hA L
  · exact (hF.killCarry hinv hpre L L Γ).outer
  · exact (hC.killCarry_m247A hinv hpre L L Γ).outer

/-- **The activated arm of the End exit's terminal WRAP carries the caller kill-steps** (round
    m133A, design KEEP of `reports/bc3-wA-m131.md` Checkpoint 5; round m100A under ACT-TU⁺ and
    round m128C under ACT-HF, `Env.ExitWrapStepAct.killCarry_actTU_m100A`, before; the activated
    arm of the former residue `Env.exitStep_outerKillCarry_TODO`, deleted in round m118A), for
    every family of frozen lifetimes `hL` (round m183A: the dead P3-X premise `hP3` dropped). When the step keeps the
    outer frames, `Call.Env.KillCarry.of_outFrames_eq`; otherwise the step writes in an outer
    frame, its crossing clause (since round m213A the kept form: every crossed borrow keeps its
    typings in every killed context of `Γ^Ω`; the WRAP gap and the row `crossGapTracked_m131A`
    are deleted) gives `Env.ActCrossKeptT_m131A` at every depth whose frames contain the binding
    (`Env.ActCrossKeptT_m131A.thaw_m147D`), its hard-free clause
    the covers premise, and `Call.Env.KillCarry.of_actBotWrap_m83I` the carry (outer forms by the
    step's F-H crossing fact). Round m150D: a step in the kept form (the outer clause's second
    disjunct) gives `Env.ActCrossKeptT_m131A` at every depth directly
    (`Env.ActCrossKeptT_m131A.thaw_m147D`), with no residue row. -/
theorem _root_.BorrowCheck.LLBCA.Env.ExitWrapStepAct.killCarry_m133A {D : BC.DeclCtx}
    {Δ : TyVarCtx} {Γ : BC.LftCtx} {Ω Ω' : Env} (hinv : Env.SimInvariantCore D Δ Γ Ω)
    (hpre : Env.EndPinPremises D Δ Γ Ω) (h : Env.ExitWrapStepAct D Δ Γ Ω Ω')
    (L Φ : Nat → Finset Lifetime) :
    Env.KillCarry D Δ L Φ Γ Ω Γ Ω' := by
  obtain ⟨-, -, -, -, -, hh, ha, -⟩ := Env.ExitWrapStep.facts hinv hpre (.inl h)
  have hwf : Env.WellFormedAndLive D Δ Γ Ω := by
    simpa only [Env.consAnonList_nil] using hinv.core.wellFormedAndLive
  have hD : D.WellFormed := hwf.declsWf
  obtain ⟨i, x, root, out, Q, u, c, c', τ_s, P, n, τ_b, hget, -, hrK, hwK, hs, hc, hwfK, hP, hrc,
    hwP, -, -, -, -, -, -, -, hcH, hfree, hcl, rfl⟩ := h
  by_cases hout : (Ω.update i out).outFrames = Ω.outFrames
  · exact Env.KillCarry.of_outFrames_eq hout (fun a ha' => by rw [hh] at ha'; exact ha')
      (fun q hq => by rw [ha]; exact hq)
      (Env.hctx_up_of_sub (Finset.Subset.refl _) (fun a ha' => .inl (by rw [hh]; exact ha'))
        (fun _ _ hl hnh => ⟨hl, fun h' => hnh (by rw [hh] at h'; exact h')⟩))
  have hi : Ω.curFrame.bindings.length ≤ i := by
    by_contra hlt
    exact hout (Env.outFrames_update_of_lt Ω i out (Nat.lt_of_not_le hlt))
  have hl : Ω.lookup i = some root := by simp [Env.lookup, hget]
  /- the step's kept form (round m213A: the only outer clause) gives the typings kept by every
     tracked crossed borrow, with no row (`Env.ActCrossKeptT_m131A.thaw_m147D`) -/
  have hkept : ∀ k, Env.outOffset (k + 1) Ω ≤ i →
      Env.ActCrossKeptT_m131A D Δ (Env.hctx Γ.thaw Ω) (Env.TrackedAt_m133A L Φ k) c c' P :=
    fun k _ => (hcl.1 hi).thaw_m147D hinv.hiddenWf (Env.TrackedAt_m133A L Φ k)
  /- the covers premise: no live reservation strictly above the wrapped node, by the step's
     outer-frame hard-free clause -/
  have hres : ∀ k, Env.outOffset k Ω ≤ i →
      ∀ (P' S : PathElems) (ℓ : LoanId) (α₀ : Lifetime) (α : Option Lifetime) (τ_p : BC.Ty)
        (v : Value) (vis : Bool) (β₀ : Lifetime) (β : Option Lifetime) (τ_f : BC.Ty)
        (τs : List BC.Ty), P = P' ++ S → S ≠ [] →
        Read c P' (.resLoan true ℓ α₀ α τ_p v vis β₀ β τ_f τs) → c.ForgetFreeAlong P' →
        α₀ ∉ L k \ Φ k ∧ β₀ ∉ L k \ Φ k := by
    intro k _ P' S ℓ α₀ α τ_p v vis β₀ β τ_f τs hS hSn hy _
    have h₀ := hfree hi P' S _ hS hSn hy
    simp [Value.hardInitLfts] at h₀
  exact Env.KillCarry.of_actBotWrap_m83I hD hl hrK hwK hs hc
    ((Value.actStored_wellFormed hs hc hwfK).weak hD) hP hrc hwP hh ha (hcH hi) hkept hres

/-- **An End-exit cascade or WRAP step carries the caller kill-steps**: when it
    keeps the outer frames, by `Call.Env.KillCarry.of_outFrames_eq` (the step keeps the hidden
    lifetimes and the anchor pairs); otherwise a field WRAP by `Env.ExitWrapStepField.killCarry`,
    an activated WRAP by `Env.ExitWrapStepAct.killCarry_m133A`, a cascade step by
    `Env.exitCascadeStep_killCarry_m100A`. Round m133A (design KEEP): for every family of frozen
    lifetimes `hL` (ACT-HF at the source, round m118A–m128C, is no longer a premise; round m183A:
    nor is P3-X, the dead premise `hP3`). -/
theorem Env.exitStep_killCarry {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : BC.LftCtx} {Ω Ω' : Env}
    (hinv : Env.SimInvariantCore D Δ Γ Ω) (hpre : Env.EndPinPremises D Δ Γ Ω)
    (h : Env.ExitCascadeStep D Δ Γ Ω Ω' ∨ Env.ExitWrapStep D Δ Γ Ω Ω')
    (L Φ : Nat → Finset Lifetime) :
    Env.KillCarry D Δ L Φ Γ Ω Γ Ω' := by
  rcases h with hc | hA | hF | hC
  · exact Env.exitCascadeStep_killCarry_m100A hinv hpre hc L Φ
  · exact hA.killCarry_m133A hinv hpre L Φ
  · exact hF.killCarry hinv hpre L Φ Γ
  · exact hC.killCarry_m247A hinv hpre L Φ Γ

/-- **P3 across an End-exit cascade step**, in any frame, by its node rewrite: a LOWER by
    `Env.TrackedUncrossable.lowerStepF`; a NORM, ActNORM, ActLOWER or DEMOTE by
    `Env.TrackedUncrossable.mbNone`, `arlFuture`, `demote`. -/
theorem Env.exitCascadeStep_tu {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : BC.LftCtx} {Ω Ω' : Env}
    (h : Env.ExitCascadeStep D Δ Γ Ω Ω') (L Φ : Nat → Finset Lifetime)
    (hP3 : Env.TrackedUncrossable D L Φ Ω) : Env.TrackedUncrossable D L Φ Ω' := by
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

  rotate_right 3
  · obtain ⟨x, root, out, Q, P, u, c, c', τ_s, ℓ, α₀, α, τ_p, v_c, vis, β₀, β, τ_f, τs, hget, -,
      -, -, -, -, -, -, hrAll, hwAll, -, -, rfl⟩ := hAD.pos_m339A
    exact hP3.demote hget hrAll hwAll
  · obtain ⟨x, root, out, Q, S, u, c, c', τ_s, ℓ, γ, w, hget, -, -, -, -, -, -, -, hrAll,
      hwAll, -, rfl⟩ := hAH.pos
    have hl : Ω.lookup i = some root := by simp [Env.lookup, hget]
    refine hP3.envWrite_same (π := ⟨i, Q ++ .loan :: S⟩) (.base hl hrAll) (.base hl hwAll rfl)
      (fun e => Value.childAt_shrHide_m356B e) (fun Y hY => ?_) (fun Y hY => ?_)
      (fun _ _ _ _ _ _ _ _ he => by cases he) (fun _ _ _ _ _ _ he => by cases he)
      (fun _ _ _ _ _ _ _ _ he => by cases he)
    · cases Y with
      | nil => trivial
      | cons e Y => simp [Value.BoxBorrowAlong] at hY
    · cases Y with
      | nil => trivial
      | cons e Y =>
          cases e with
          | loan => exact hY
          | var | deref | cycle | bot | field | ifThenElse => simp [Value.FoldedSpineAlong] at hY
  · obtain ⟨x, root, out, Q, S, u, c, c', τ_s, a, τ_p, τ_c, β, τ_f, τ'_f, c₁, -, -, -, -, -, -,
      -, -, -, -, -, hcur, -, rfl⟩ := hSA.pos
    exact hP3.of_outFrames_eq (Env.outFrames_update_of_lt Ω i out hcur)
  · exact hP3.lowerStepF hL
  · obtain ⟨x, root, out, Q, T, n, αs, θ₀, τs, vs, ηs, ζ, φ, k, hk, P, ℓ, α₀, α, τ_p_0, τ_p, w,
      f', act, hget, hQ, hrK, hwK, -, hP, -, hrc, hwP, -, -, -, rfl⟩ := hN.toF
    obtain ⟨hr, hw⟩ := Env.fieldWrite_full hk hrK hwK hrc hwP
    exact hP3.mbNone hget hr hw
  · obtain ⟨x, root, out, Q, u, c, c', τ_s, P, ℓ, α₀, α, τ_p_0, τ_p, w, hget, hQ, hrK, hwK, hs,
      hc, -, hP, hrc, hwP, -, -, -, -, rfl⟩ := hA
    obtain ⟨hr, hw, -⟩ := Env.ActNormStep.readWrite hrK hwK hs hc hrc hwP
    exact hP3.mbNone hget hr hw
  · obtain ⟨x, root, out, Q, T, n, αs, θ₀, τs, vs, ηs, ζ, φ, k, hk, P, a, τ_p, τ_c, β, τ_f, τ'_f,
      c, f', hget, hQ, hrK, hwK, -, hP, hrc, hwP, -, -, -, -, -, -, -, -, rfl⟩ := hAL
    obtain ⟨hr, hw⟩ := Env.fieldWrite_full hk hrK hwK hrc hwP
    exact hP3.arlFuture hget hr hw
  · obtain ⟨x, root, out, Q, T, n, αs, θ₀, τs, vs, ηs, ζ, φ, k, hk, P, ℓ, α₀, β₀, α, β, τ_p, v_c,
      vis, τ_f, τs_f, f', hget, hQ, hrK, hwK, -, hP, hrc, hwP, -, -, -, -, -, rfl⟩ := hDm.toF
    obtain ⟨hr, hw⟩ := Env.fieldWrite_full hk hrK hwK hrc hwP
    exact hP3.demote hget hr hw
  · obtain ⟨x, root, out, Q, T, n, αs, θ₀, τs, vs, ηs, ζ, φ, k, hk, P, T₁, n₁, αs₁, αs'₁, θ₁, τs₁,
      τs'₁, vs₁, ηs₁, φ₁, f', -, -, -, -, -, -, -, -, -, -, -, -, -, -, hcur, -, rfl⟩ := hNR
    exact hP3.of_outFrames_eq (Env.outFrames_update_of_lt Ω i out hcur)

/-- **The live cascade keeps the outer forms, for every family**, step by step
    (`Env.exitCascadeStep_outerForms_m118A`; round m118A), with `sim_inv`'s core and the pin
    premises along it. -/
theorem Env.exitCascade_outerForms_m118A {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : BC.LftCtx}
    {Ω Ω₁ : Env} (h : Relation.ReflTransGen (Env.ExitCascadeStep D Δ Γ) Ω Ω₁)
    (hinv : Env.SimInvariantCore D Δ Γ Ω) (hpre : Env.EndPinPremises D Δ Γ Ω)
    (L : Nat → Finset Lifetime) :
    Env.OuterFormsCarry D Δ L Γ Ω Γ Ω₁ ∧ Env.SimInvariantCore D Δ Γ Ω₁ ∧
      Env.EndPinPremises D Δ Γ Ω₁ := by
  induction h with
  | refl => exact ⟨Env.OuterFormsCarry.refl Γ Ω, hinv, hpre⟩
  | tail _ hs ih =>
      obtain ⟨ho, hc, hp⟩ := ih
      obtain ⟨-, hc', hp', -⟩ := hs.facts hc hp
      exact ⟨ho.trans (Env.exitCascadeStep_outerForms_m118A hc hp hs L), hc', hp'⟩

/-- **The live cascade carries the caller kill-steps**, step by step
    (`Env.exitCascadeStep_killCarry_m100A`), for a family of frozen lifetimes with P3-X at the
    cascade's source, carried along it by `htuX` (round m133A, design KEEP: ACT-HF, carried by the
    former `hst`, is no longer threaded), and P3 by `Env.exitCascadeStep_tu`. -/
theorem Env.exitCascade_killCarry {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : BC.LftCtx} {Ω Ω₁ : Env}
    (h : Relation.ReflTransGen (Env.ExitCascadeStep D Δ Γ) Ω Ω₁)
    (hinv : Env.SimInvariantCore D Δ Γ Ω) (hpre : Env.EndPinPremises D Δ Γ Ω)
    (L Φ : Nat → Finset Lifetime)
    (htuX : ∀ Ω₂ Ω₃ : Env, Env.ExitCascadeStep D Δ Γ Ω₂ Ω₃ →
      Env.TrackedUncrossableX D L Φ Ω₂ → Env.TrackedUncrossableX D L Φ Ω₃)
    (hP3 : Env.TrackedUncrossableX D L Φ Ω) :
    Env.KillCarry D Δ L Φ Γ Ω Γ Ω₁ ∧ Env.TrackedUncrossableX D L Φ Ω₁ ∧
      Env.SimInvariantCore D Δ Γ Ω₁ ∧ Env.EndPinPremises D Δ Γ Ω₁ ∧
      ∀ L' Φ' : Nat → Finset Lifetime,
        Env.TrackedUncrossable D L' Φ' Ω → Env.TrackedUncrossable D L' Φ' Ω₁ := by
  induction h with
  | refl => exact ⟨Env.KillCarry.refl Γ Ω, hP3, hinv, hpre, fun _ _ h => h⟩
  | tail _ hs ih =>
      obtain ⟨hk, hP3', hc, hp, htu⟩ := ih
      obtain ⟨-, hc', hp', -⟩ := hs.facts hc hp
      exact ⟨hk.trans (Env.exitCascadeStep_killCarry_m100A hc hp hs L Φ),
        htuX _ _ hs hP3', hc', hp',
        fun L' Φ' h => Env.exitCascadeStep_tu hs L' Φ' (htu L' Φ' h)⟩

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
  exact hdo.outerFormsF.mono (Env.hctx_le_mono hth hhw.not_live hhw.not_live (fun _ _ h => h))

/-- **The End-exit pins carrying `KillCarry` and P3-X** (R-PDF-OUT, `reports/bc3-w3-r20.md` §5): the same pass,
    given the depth-`1` outer forms at its entry for the tracked escape `F` (`hof`; at the End's
    exit pass, the entry's `dead_forms_outer` carried by the `outer` field of the phase's
    `KillCarry`, the wrap walk by the residue `Env.WalkOpen.walkKillCarry` under P3; round m139A:
    `walkCarry_m139A` and `walkP3X_m139A`), the final
    kit by `Env.ExitKit.toSimKitH_of_outerForms` (`end_pins_exit_carry_of`). Round m118A
    (`reports/bc3-wI-m115.md` Checkpoint 3.1): the full carry is given for the families where
    ACT-HF holds at the pass's entry; round m133A (design KEEP): for the families with P3-X at the
    pass's entry, no fact threaded. Round m146D: OSV at the pass's entry
    (`Env.OuterStructViews_m146D`) is a premise, threaded along the pass. Round m252B: the member
    fact `outer_unexposed` at the pass's entry, a premise (it gives `sim_inv`'s field). Round
    m294A: the landing and kill-step halves of the End kit at the pass's entry, premises; round
    m309A: F‴ₕ at the pass's entry, a premise; round m321A: the promise half too. Round m315B: the
    tracked-free fact for every family is returned (`end_pins_exit_carry_of`). Round m360A: the
    stored clause `outer_nf_syn` at the pass's entry, a premise (it gives `sim_inv`'s field). Round
    m367B: the stored clause `outer_mb_syn` likewise. Round m418B: the stored conjunct `rb_hidden_eq`
    likewise. Round m463B: the walk's cover (`Env.WalkCov_m437A`) likewise. -/
theorem Env.KillCarry.endPinsExitOF {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ₀ Γ : BC.LftCtx}
    {F : Finset Lifetime} {E : String → Prop} {Ar : Nat → Lifetime → Prop}
    (hlc : Env.ExitLiveStepCarryE_m115I D Δ Γ E Ar)
    (hpin : Env.PinStable Γ (Env.CurAnchHard_m205B Γ E)) (hF : F ⊆ Γ.frozen)
    (hAr : ∀ k a, a ∈ F → Ar k a) :
    ∀ Ω : Env, Env.SimInvariantPending D Δ Γ Ω → Env.EndPinPremises D Δ Γ Ω →
      Env.ExitKit D Δ Γ Ω → Env.MembersUnexposed_m210C D Γ Ω → Env.OuterNFSyn_m349I Γ Ω →
      Env.OuterMbSyn_m353I Γ Ω → Env.RbHiddenEq Ω →
      Env.LoansLandedOuter D Γ Ω → Env.PromiseLandedOuter D Γ Ω →
      Env.SimKitKS D Δ Γ [] Ω → Env.FksViewHidUnprot_m112D D Δ Γ Ω → Env.CurHiddenPinned2V Γ Ω →
      Env.ExitEndable D Δ Γ E Ω →
      (∀ b ∈ Ω.bindings, ∀ {P name w}, Read b.2 P (.var name w) → w.Frozen Γ₀) →
      Env.OuterFormsF D Δ (Env.hctx Γ.thaw Ω) F 1 Ω →
      ∀ Fz : Finset Lifetime, (∀ a ∈ Fz, a ∈ Ω.hidden → a ∈ Env.prot Γ Ω) →
      Env.OuterStructViews_m146D Γ Ω → Env.CurAnchHard_m205B Γ E Ω →
      Env.WalkCov_m437A D Δ Γ E Ω →
      ∃ Ω₁, Reorg D Δ Γ Ω Γ Ω₁ ∧ Env.SimInvariant D Δ Γ [] Ω₁ ∧ Ω₁.toBC = Ω.toBC ∧
        FrameTransport Ω.outFrames Ω₁.outFrames ∧ Ω₁.hidden = Ω.hidden ∧
        (∀ b ∈ Ω₁.bindings, ∀ {P name w}, Read b.2 P (.var name w) → w.Frozen Γ₀) ∧
        (∀ L Φ : Nat → Finset Lifetime, (∀ k a, a ∈ L k → a ∈ F ∧ Ar k a) →
          Env.TrackedUncrossableX D L Φ Ω → Env.KillCarry D Δ L Φ Γ Ω Γ Ω₁) ∧
        (∀ L Φ : Nat → Finset Lifetime,
          Env.TrackedUncrossableX D L Φ Ω → Env.TrackedUncrossableX D L Φ Ω₁) ∧
        Ω₁.anchors.Perm Ω.anchors ∧
        (∀ L Φ : Nat → Finset Lifetime,
          Env.TrackedUnexposed D L Φ Ω → Env.TrackedUnexposed D L Φ Ω₁) ∧
        (∀ (k : Nat) (S H : Finset Lifetime), (∀ x ∈ S, x ∈ Ω.hidden) →
          Env.TrackedUnexposed D (fun _ => S) (Env.exAt_m342 k S) Ω →
          Env.RFormsGE_m315B D Δ k S H (Env.hctx Γ Ω) Ω →
          Env.RFormsGE_m315B D Δ k S H (Env.hctx Γ Ω) Ω₁) ∧
        Env.SynStep_m372B Ω Ω₁ ∧ Ω₁.upConstraints = Ω.upConstraints := by
  intro Ω hpend hpre hk hou hnf hmb hrb hlo hplo hks hfv hp2v hend hvars hof Fz hfz hosv hcr hcov
  obtain ⟨Ω₁, hr, hs, hto, hft, hhid, hanc, hvar, -, hkc, htu, htuN, hrf, hS, hup⟩ :=
    end_pins_exit_carry_of hlc hpin _ Ω rfl hpend hpre hk hou hnf hmb hrb hlo hplo hks hfv hp2v
      hend hF hAr hof hfz hosv hcr hcov
  exact ⟨Ω₁, hr, hs, hto, hft, hhid,
    binding_var_frozen_iff.mpr fun hx =>
      (hvar hx).elim fun _ h => binding_var_frozen_iff.mp hvars h,
    fun L Φ hL hP3 => hkc L Φ (fun k a ha => ⟨hF (hL k a ha).1, (hL k a ha).2⟩) hP3, htu, hanc,
    htuN, hrf, hS, hup⟩

end BorrowCheck.LLBCA.Call

end
