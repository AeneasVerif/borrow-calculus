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
`Env.exitLiveStepCarryE_all` (`Call/Frame/ExitP3X.lean` since round m50, which threads P3-X) up
to the outer-frame steps (`Env.exitStep_outerKillCarry_TODO`; round m100A: the activated WRAP
under ACT-TU⁺ is `Env.ExitWrapStepAct.killCarry_actTU_m100A`, `Call/Frame/ExitActTUPlus.lean`).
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

/-- **Residue: an End-exit cascade step, or an activated terminal WRAP at a state where ACT-TU⁺
    fails, that changes the outer frames carries the caller kill-steps** (design v17
    R18.1/R18.2; `reports/bc3-w3-r17.md` §4). The steps that keep the outer frames carry them by
    `Call.Env.KillCarry.of_outFrames_eq`, the live step's PIN by `Call.Env.KillCarry.pin`
    (`Env.exitLivePin`), the field arm of the terminal WRAP by `Env.ExitWrapStepField.killCarry`
    (F-N), and (round m100A) **the activated arm of the terminal WRAP under ACT-TU⁺** by
    `Env.ExitWrapStepAct.killCarry_actTU_m100A` (`Call/Frame/ExitActTUPlus.lean`): the step
    records in an outer frame the visibility of a crossed anchor (`Env.CrossVisible_m100A`) and
    the congruence `⊥` of the crossed borrows (`Env.ActWrapCrossImg_m80I`), so under
    `Env.TrackedActUnimaged_m96C D L Φ Ω` no crossed borrow is tracked
    (`Env.TrackedActUnimaged_m96C.innerCross_m100A`) and the `⊥`-wrap kit applies. What remains
    is this residue: (A) a cascade step (`Env.ExitCascadeStep`: LOWER, NORM at depth with F-N,
    ActNORM, ActLOWER, DEMOTE) writing in an outer frame, for any tracked family; (B) the
    activated WRAP in an outer frame **at a state where ACT-TU⁺ fails for the family**.

    TODO(selfref): **FALSE as stated** (both parts, at a free tracked family; verdicts per part):
    * (B) contains the falsifier of the activated arm (`reports/bc3-wI-m80.md` §1, §4; crates
      KC/KD, `Tests/M80IActScratch.lean`: `e_crossable`, `bot_not_le_box`): the crossed `E` is
      crossable, hence imaged (`Value.ActCrossableAtV_m96C.imaged_m96C`), so ACT-TU⁺ fails there
      and the state falls in (B). In the run (B) is **unreachable, TRUE-argued**: ACT-TU⁺ holds at
      every state of the End exit for the families B8 reads (`reports/bc3-wC-m96.md` 4.3); its
      removal is the threading of ACT-TU⁺ (rounds R3c–R5: the transports of `ExitP3X.lean`'s
      twins, B8, the call / return lifts).
    * (A), NORM at depth (`Env.NormStepAtDepthFN`) and ActNORM (`Env.ActNormStep`): **not
      provable from the step relations as they stand; TRUE-argued in the run**. Round m100A found
      that m96's planned kits (`Env.NormStepAtDepthF.killCarry` with F-N,
      `Env.ActNormStep.killCarry_of_cross` with `Env.InnerCrossUntracked_m96C`) miss the
      **normed borrow's own fresh obligations**: after the NORM `M` is a mutable borrow with the
      view `∅`, so (i) its kill-step clause (`Env.KillStepsOutside`) asks the live form of its
      content, which the source gives only when `M` is inside a folded value not hiding `α₀`
      (always so below a fold field when `α₀` is tracked, since a tracked lifetime is frozen, not
      hidden; not so for an ActNORM at a fold-free anchor path), and (ii) its outer form
      (`Env.OuterFormsF`, read for dead-view borrows with a hidden `α₀`) is new. Both follow from
      `M`'s full form `Γ^Ω ⊢ toBC w ≤ τ_p` (`hfull` of `Env.exitLiveWalk_arlNormCore`; the
      `hdr` premise of `exitLiveWalkNorm_actDirect`), which the steps do not record. ActNORM
      also needs the outer forms of crossed dead-view borrows with a hidden `α₀` (the twin of the
      WRAP's `Env.WrapCrossHAtIn`), and both kits the covers across a view raised to `∅`
      (`Env.RevealPayload`'s forgettability, which the lowering kit `envWrite_hardIn` reads for a
      lowering write only). Corrected kit statements (next round): the step records `M`'s full
      form (and, for ActNORM, a crossing fact for the dead-view crossed borrows), and the ActNORM
      kit takes `Env.InnerCrossUntracked_m96C`, which ACT-TU⁺ gives from the step's clauses
      (`Env.TrackedActUnimaged_m96C.innerCross_m100A`, proved).
    * (A), LOWER (`Env.LowerStepAtDepthF`): **TRUE-argued** for every family. The write replaces
      dead header lifetimes of a folded value by `∅`, which respects every variance in both
      directions (`BC.LftComp.of_deadToEmpty`: both lifetimes are dead in `Γ^Ω`), so every crossed
      borrow's content keeps its BC view up to dead lifetimes in every kill context; no mutable
      borrow is written; the hard initial lifetimes and the outer forms are kept.
    * (A), DEMOTE (`Env.DemoteStepAtDepthF`): **TRUE-argued** for every family: the step records
      the crossing fact for every crossed borrow in every context (`∀ Θ, HasType Θ … w' →
      HasType Θ … w''`), the demoted loan has no hard initial lifetime, no mutable borrow is
      written.
    * (A), ActLOWER (`Env.ActLowerStep`): **FALSE-leaning as stated, not kernel-checked**: the
      step **raises** the activated loan's BC header (`res_loan(…, τ_f) ≤ res_loan(…, τ'_f)`) inside
      the content of the crossed borrows on `P`, and records no crossing fact; a tracked crossed
      `E` whose promise has `res_loan(…, τ_f)` at that position loses its kill form (the mechanism
      of `reports/bc3-wC-m85.md` (d)). **Unreachable today**: `Env.ActLowerStep` has no producer.
      Corrected statement: the step records DEMOTE's crossing fact, or the carry takes
      `Env.InnerCrossUntracked_m96C`.
    History: rounds m80I–m94A (`reports/bc3-wI-m80.md`, `bc3-wI-m83.md`, `bc3-wI-m86.md`,
    `bc3-wA-m94.md`): ACT-TU, the `⊥`-wrap kit `ExitActWrapKit.lean`, the clause
    `Env.ActWrapCrossImg_m80I` (all producers proved), the hard-free clause; round m96C
    (`reports/bc3-wC-m96.md`): ACT-TU⁺ with visible anchors replaces ACT-TU; round m100A
    (`reports/bc3-wA-m100.md`): the step clauses `Env.CrossVisible_m100A` (WRAP, ActNORM),
    `Env.ActNormCrossImg_m96C` (ActNORM), F-N for the cascade's NORM (`Env.NormStepAtDepthFN`),
    and the activated WRAP arm proved under ACT-TU⁺. The P3 half (`Env.TrackedUncrossable`
    across the step) is not part of this residue (`Env.exitCascadeStep_tu`,
    `Env.TrackedUncrossable.envWrite_bot`). -/
theorem Env.exitStep_outerKillCarry_TODO {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : BC.LftCtx}
    {Ω Ω' : Env} (hinv : Env.SimInvariantCore D Δ Γ Ω) (hpre : Env.EndPinPremises D Δ Γ Ω)
    (L Φ : Nat → Finset Lifetime) (hL : ∀ k a, a ∈ L k → a ∈ Γ.frozen)
    (h : Env.ExitCascadeStep D Δ Γ Ω Ω' ∨
      (Env.ExitWrapStepAct D Δ Γ Ω Ω' ∧ ¬ Env.TrackedActUnimaged_m96C D L Φ Ω))
    (hout : Ω'.outFrames ≠ Ω.outFrames) :
    Env.KillCarry D Δ L Φ Γ Ω Γ Ω' := by
  sorry

/-- **An End-exit cascade step carries the caller kill-steps**: when it keeps the outer frames,
    by `Call.Env.KillCarry.of_outFrames_eq` (the step keeps the hidden lifetimes and the anchor
    pairs); otherwise the residue `Env.exitStep_outerKillCarry_TODO` (part (A)). -/
theorem Env.exitCascadeStep_killCarry_m100A {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : BC.LftCtx}
    {Ω Ω' : Env} (hinv : Env.SimInvariantCore D Δ Γ Ω) (hpre : Env.EndPinPremises D Δ Γ Ω)
    (h : Env.ExitCascadeStep D Δ Γ Ω Ω') (L Φ : Nat → Finset Lifetime)
    (hL : ∀ k a, a ∈ L k → a ∈ Γ.frozen) :
    Env.KillCarry D Δ L Φ Γ Ω Γ Ω' := by
  by_cases hout : Ω'.outFrames = Ω.outFrames
  · obtain ⟨-, -, -, -, -, hh, ha, -⟩ := h.facts hinv hpre
    exact Env.KillCarry.of_outFrames_eq hout (fun a ha' => by rw [hh] at ha'; exact ha')
      (fun p hp => by rw [ha]; exact hp)
  · exact Env.exitStep_outerKillCarry_TODO hinv hpre L Φ hL (.inl h) hout

/-- **An End-exit cascade or WRAP step carries the caller kill-steps**: when it keeps the outer
    frames, by `Call.Env.KillCarry.of_outFrames_eq` (the step keeps the hidden lifetimes and the
    anchor pairs); otherwise a field WRAP by `Env.ExitWrapStepField.killCarry`, an activated WRAP
    at a state where ACT-TU⁺ holds for the family by `hAct` (`Env.ExitWrapStepAct.killCarry_actTU_m100A`
    at the caller, `Call/Frame/ExitP3X.lean`; round m100A), and the rest the residue
    `Env.exitStep_outerKillCarry_TODO`. -/
theorem Env.exitStep_killCarry {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : BC.LftCtx} {Ω Ω' : Env}
    (hinv : Env.SimInvariantCore D Δ Γ Ω) (hpre : Env.EndPinPremises D Δ Γ Ω)
    (h : Env.ExitCascadeStep D Δ Γ Ω Ω' ∨ Env.ExitWrapStep D Δ Γ Ω Ω')
    (L Φ : Nat → Finset Lifetime) (hL : ∀ k a, a ∈ L k → a ∈ Γ.frozen)
    (hAct : Env.ExitWrapStepAct D Δ Γ Ω Ω' → Env.TrackedActUnimaged_m96C D L Φ Ω →
      Env.KillCarry D Δ L Φ Γ Ω Γ Ω') :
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
    · exact Env.exitStep_outerKillCarry_TODO hinv hpre L Φ hL (.inl hc) hout
    · by_cases hT : Env.TrackedActUnimaged_m96C D L Φ Ω
      · exact hAct hA hT
      · exact Env.exitStep_outerKillCarry_TODO hinv hpre L Φ hL (.inr ⟨hA, hT⟩) hout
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
      vis, τ_f, τs_f, f', hget, hQ, hrK, hwK, -, hP, hrc, hwP, -, -, -, -, -, rfl⟩ := hDm
    obtain ⟨hr, hw⟩ := Env.fieldWrite_full hk hrK hwK hrc hwP
    exact hP3.demote hget hr hw

/-- **The live cascade carries the caller kill-steps**, step by step (`Env.exitStep_killCarry`),
    the FKS-free part of `sim_inv` and the pin premises carried along (`Env.ExitCascadeStep.facts`;
    round m100A: `Env.exitCascadeStep_killCarry_m100A`). -/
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
      exact ⟨hk.trans (Env.exitCascadeStep_killCarry_m100A hc hp hs L Φ hL), hc', hp',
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
  exact hdo.outerFormsF.mono (Env.hctx_le_mono hth hhw.not_live hhw.not_live)

/-- **The End-exit pins carrying `KillCarry` and P3-X** (R-PDF-OUT, `reports/bc3-w3-r20.md` §5): the same pass,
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
          Env.TrackedUncrossableX D L Φ Ω → Env.TrackedUncrossableX D L Φ Ω₁ := by
  intro Ω hpend hpre hk hend hvars hof Fz hfz
  obtain ⟨Ω₁, hr, hs, hto, hft, -, -, hvar, hkc, htu⟩ :=
    end_pins_exit_carry_of hlc _ Ω rfl hpend hpre hk hend hF hAr hof hfz
  exact ⟨Ω₁, hr, hs, hto, hft,
    binding_var_frozen_iff.mpr fun hx =>
      (hvar hx).elim fun _ h => binding_var_frozen_iff.mp hvars h,
    fun L Φ hL => hkc L Φ fun k a ha => ⟨hF (hL k a ha).1, (hL k a ha).2⟩, htu⟩

end BorrowCheck.LLBCA.Call

end
