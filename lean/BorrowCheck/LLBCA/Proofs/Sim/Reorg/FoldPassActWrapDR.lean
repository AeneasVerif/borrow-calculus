module

public import BorrowCheck.LLBCA.Proofs.Sim.Reorg.FoldPassActWrap
public import BorrowCheck.LLBCA.Proofs.Sim.Reorg.EndLifetimes.ExitLiveCandDR
public import BorrowCheck.LLBCA.Proofs.Sim.Environment.OuterNFSynWrite354
public import BorrowCheck.LLBCA.Proofs.Sim.Environment.OuterMbSynWrite367B

/-!
# The fold pass's activated W-DR (round m185B, round 8b of `reports/bc3-wC-m179.md`, class A1)

The End exit's W-DR step in an activated node's content (`Env.ExitWrapDRStepAct`: the node `n` at a
loan-spine path `P` of the content `c` of an activated reserved node `u` read along a folded spine
`Q` of a named binding is rewritten into a dead borrow `d` retaining it, `Value.DeadWrapOf`, LLBCα
Subtype-MutableBorrow/SharedBorrow-Dead-Right) as a move of the fold's pin pass
(`Env.FoldPassMove.actWrapDR`), at a **W-DR candidate** of m157A (`Env.ActWDRCand_m157A`: the
leaf, (R) — `u`'s re-check after the rewrite —, no hard initial lifetime on the path, the
rewritten node included, and (K) — every mutable borrow crossed by `P` keeps its typings in every
killed context of `Γ^Ω`). The twin of the activated WRAP (`FoldPassActWrap.lean`, round m152A).

* `Env.SimInvariant.actWrapDRKept_m185B`: **the target's full `sim_inv`** (the End exit's
  `Env.ExitWrapDRStep.facts` concludes only the pending form and reads `Env.EndPinPremises`,
  m179C cp. 6 item 1). As `Env.SimInvariant.actWrapKept_m152A`, by
  `Env.RetargetFacts.simInvariantKept`: the borrows off the crossed positions are kept (off the
  write path, or strictly below the dead borrow, whose only child is the old node:
  `EnvWrite.keptFrom_insertDW_m185B`; nothing below an activated node is visible); the outer-class
  rows at the crossed positions are `Env.passRowsActKept_m152A` (generalized in this round to any
  written node; from (K), no residue row); the dead borrow itself is no live borrow; the stored
  landing clauses by `Env.LoansLandedOuter.update_deadEnd_m98I` (a dead borrow is a dead end and
  no loan); F‴ₕ by `Env.FksViewHidUnprot_m112D.rewrite_m119D` with the dead-wrap rider
  (`Value.DeadWrapOf.mbFoldBack_m185B`); `outer_revealed_covered` along the walk whose leaf is
  `stop` at the dead borrow. No `Env.EndPinPremises`; no row beyond the set the activated WRAP's
  `Env.SimInvariant.actWrapKept_m152A` already reaches (through the shared retarget kit).
* `fold_pass_actWrapDR_m185B`: **the step of the pass** (`Env.FoldPassStep`): the gated step by
  `Env.ExitWrapDRStepG.of_wdrCand_m157A`, its kill carry by `Env.ExitWrapDRStep.killCarry_m137A`
  (the whole `Call.Env.KillCarry`, any frame, no P3 premise), the measure by
  `Env.ExitWrapDRStep.measure` (one open mutable borrow fewer, `rlTrueCount` kept: `Value.RlSame`
  has no dead-wrap disjunct, so the conclusion is the count's equality, as DEAD-RIGHT-F's).
Proof-only; no rule, invariant conjunct or definition of the simulation is changed.
-/

@[expose] public section

namespace BorrowCheck.LLBCA

/-- A dead wrap is no mutable borrow. -/
theorem Value.DeadWrapOf.ne_mutBorrow_m185B {d n : Value} (hd : d.DeadWrapOf n)
    (ℓ : LoanId) (α₀ : Lifetime) (α : Option Lifetime) (τ_p_0 τ_p : BC.Ty) (w : Value) :
    d ≠ .mutBorrow ℓ α₀ α τ_p_0 τ_p w := by
  rcases hd with ⟨_, _, _, rfl⟩ | ⟨_, _, rfl⟩
  · exact fun he => by cases he
  · exact fun he => by cases he

/-- A dead wrap is no variable node. -/
theorem Value.DeadWrapOf.ne_var_m185B {d n : Value} (hd : d.DeadWrapOf n) (x : String)
    (w : Value) : d ≠ .var x w := by
  rcases hd with ⟨_, _, _, rfl⟩ | ⟨_, _, rfl⟩
  · exact fun he => by cases he
  · exact fun he => by cases he

/-- A dead wrap starts no folded spine. -/
theorem Value.DeadWrapOf.not_foldedSpine_m185B {d n : Value} (hd : d.DeadWrapOf n)
    (e : PathElem) (Y : PathElems) : ¬ d.FoldedSpineAlong (e :: Y) := by
  rcases hd with ⟨_, _, _, rfl⟩ | ⟨_, _, rfl⟩
  · cases e with
    | var | deref | loan | cycle | bot | field | ifThenElse => simp [Value.FoldedSpineAlong]
  · cases e with
    | var | deref | loan | cycle | bot | field | ifThenElse => simp [Value.FoldedSpineAlong]

/-- A dead wrap is no loan. -/
theorem Value.DeadWrapOf.not_loanAt_m185B {d n : Value} (hd : d.DeadWrapOf n) :
    ∀ α, ¬ d.LoanAt [] α := by
  rcases hd with ⟨_, _, _, rfl⟩ | ⟨_, _, rfl⟩
  · exact Value.not_loanAt_tuD (fun _ _ _ _ _ _ he => by cases he) (fun _ _ _ _ _ he => by cases he)
  · exact Value.not_loanAt_tuD (fun _ _ _ _ _ _ he => by cases he) (fun _ _ _ _ _ he => by cases he)

/-- A dead wrap is no soft node. -/
theorem Value.DeadWrapOf.not_softNode_m185B {d n : Value} (hd : d.DeadWrapOf n) :
    ∀ α, ¬ d.SoftNode α := by
  rcases hd with ⟨_, _, _, rfl⟩ | ⟨_, _, rfl⟩
  · intro _ h
    simp [Value.SoftNode] at h
  · intro _ h
    simp [Value.SoftNode] at h

/-- A dead wrap is no landing subject and holds no live reservation (round m200B: the remaining
    facts of `Env.SimInvariant.outerCut_m98I` for the write of a dead wrap). -/
theorem Value.DeadWrapOf.landingCut_m200B {d n : Value} (hd : d.DeadWrapOf n) :
    (∀ a, ¬ d.LandSubjectAt [] a) ∧ ¬ d.HoldsLiveRes := by
  rcases hd with ⟨_, _, _, rfl⟩ | ⟨_, _, rfl⟩
  · refine ⟨fun a hx => ?_, id⟩
    rcases Value.LandSubjectAt.nil_cases hx with ⟨_, _, _, _, _, h⟩ | ⟨_, _, _, _, h⟩ |
        ⟨_, _, _, _, _, _, _, _, _, _, h⟩ | h
    · cases h
    · cases h
    · cases h
    · simp [Value.SoftNode] at h
  · refine ⟨fun a hx => ?_, id⟩
    rcases Value.LandSubjectAt.nil_cases hx with ⟨_, _, _, _, _, h⟩ | ⟨_, _, _, _, h⟩ |
        ⟨_, _, _, _, _, _, _, _, _, _, h⟩ | h
    · cases h
    · cases h
    · cases h
    · simp [Value.SoftNode] at h

/-- **The rider of a dead wrap** (round m119D's `Value.MbFoldBack_m119D`): the dead borrow has the
    old node as its only child, at `.bot` (`Value.MbFoldBack_m119D.dmbWrap_m119D` for the mutable
    arm, the same wrap rider for the shared arm). -/
theorem Value.DeadWrapOf.mbFoldBack_m185B {d n : Value} (hd : d.DeadWrapOf n) :
    Value.MbFoldBack_m119D n d := by
  rcases hd with ⟨_, _, _, rfl⟩ | ⟨_, _, rfl⟩
  · exact Value.MbFoldBack_m119D.dmbWrap_m119D
  · exact Value.MbFoldBack_m119D.wrap (e₀ := .bot) (fun e c => by
        cases e with
        | bot => simp [Value.childAt, eq_comm]
        | var | deref | loan | cycle | field | ifThenElse => simp [Value.childAt])
      (fun _ _ _ _ _ _ he => by cases he) (fun _ _ he => by cases he)

/-- **Write-local `Env.KeptFrom`, below a dead wrap inserted over the written node** (the twin of
    `EnvWrite.keptFrom_insertBot`): a borrow below the dead borrow is the source's one `.bot`
    shallower, with its folded ancestors hiding a lifetime kept, and inside no folded value not
    hiding a lifetime (`EnvWrite.insideFoldedHiding_insertDW`,
    `EnvWrite.not_insideFoldedNotHiding_insertDW`). -/
theorem EnvWrite.keptFrom_insertDW_m185B {Ω Ω' : Env} {π : Path} {n d : Value}
    (hdw : d.DeadWrapOf n) (hr₀ : EnvRead Ω π n) (hw : EnvWrite Ω π d Ω') {T' : PathElems}
    (hb : ∃ b v v', Ω.bindings[π.pos]? = some (b, v) ∧ Ω'.bindings[π.pos]? = some (b, v'))
    {ℓ : LoanId} {α₀ : Lifetime} {α : Option Lifetime} {τ_p_0 τ_p : BC.Ty} {w : Value}
    (hr : EnvRead Ω (π ++ T') (.mutBorrow ℓ α₀ α τ_p_0 τ_p w))
    (hinvis : ¬ Ω.VisiblePath (π ++ T')) :
    Env.KeptFrom Ω Ω' (π ++ (PathElem.bot :: T')) ⟨ℓ, α₀, α, τ_p_0, τ_p, w.toBC⟩ :=
  Env.KeptFrom.of_env (π₀ := π ++ T') rfl hb hr hinvis rfl
    (fun _ h => EnvWrite.insideFoldedHiding_insertDW hdw hr₀ hw h)
    (fun h => absurd h (EnvWrite.not_insideFoldedNotHiding_insertDW hdw hw T' α₀))

/-- **`sim_inv` across an activated W-DR at a candidate** (round m185B, round 8b of
    `reports/bc3-wC-m179.md`: the rest-state twin of the End exit's `Env.ExitWrapDRStep.facts`,
    which concludes the pending form under `Env.EndPinPremises`; any frame). The step is a
    `Reorg-Subtype` (`Env.ExitWrapDRStepAct.reorg`) with `Env.RetargetFacts`
    (`outer_revealed_covered` along the walk with a `stop` leaf at the dead borrow, the crossed
    nodes having no hard initial lifetime by the candidate); `Env.RetargetFacts.simInvariantKept`
    then needs: the borrows of the binding off the crossed positions kept (off the write path, or
    strictly below the dead borrow, kept from the old node by `EnvWrite.keptFrom_insertDW_m185B`,
    nothing below an activated node being visible); the outer-class rows at the crossed positions
    (`Env.passRowsActKept_m152A`, from (K); the dead borrow is no live borrow); the stored landing
    clauses (`Env.LoansLandedOuter.update_deadEnd_m98I`); F‴ₕ
    (`Env.FksViewHidUnprot_m112D.rewrite_m119D` at the folded spine `Q ++ .loan :: P` with the
    dead-wrap rider `Value.DeadWrapOf.mbFoldBack_m185B`). No residue row of its own: the rows it
    reaches (`SimKitOpen.{subtypeRetarget, subtypeRetargetKS, fksVA, bridge}`,
    `P3DTransportOpen.writeHolder`) are those of the shared retarget kit, the same set as
    `Env.SimInvariant.actWrapKept_m152A`'s. -/
theorem Env.SimInvariant.actWrapDRKept_m185B {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : BC.LftCtx}
    {Ω : Env} (hinv : Env.SimInvariant D Δ Γ [] Ω) {i : Nat} {x : String} {root out : Value}
    {Q : PathElems} {u c c' : Value} {τ_s : BC.Ty} {P : PathElems} {n d : Value}
    (hget : Ω.bindings[i]? = some (.named x, root)) (hQ : root.FoldedSpineAlong Q)
    (hrK : Read root Q u) (hwK : Write root Q (u.actSet c') out) (hs : u.actStored = some τ_s)
    (hc : u.childAt .loan = some c)
    (hcand : Env.ActWDRCand_m157A D Δ Γ Ω root Q c τ_s P n d c')
    (hmb : ∃ (R : PathElems) (ℓ : LoanId) (α₀ : Lifetime) (α : Option Lifetime)
      (τ_p_0 τ_p : BC.Ty) (v : Value),
      Read n R (.mutBorrow ℓ α₀ α τ_p_0 τ_p v) ∧ PathElem.bot ∉ R ∧ n.NoVmlAlong R) :
    Reorg D Δ Γ Ω Γ (Ω.update i out) ∧ Env.SimInvariant D Δ Γ [] (Ω.update i out) ∧
      (Ω.update i out).toBC = Ω.toBC ∧ (Ω.update i out).hidden = Ω.hidden ∧
      (Ω.update i out).anchors = Ω.anchors := by
  have hcore := hinv.toCore
  have hwf : Env.WellFormedAndLive D Δ Γ Ω := by
    simpa only [Env.consAnonList_nil] using hinv.core.wellFormedAndLive
  have hD : D.WellFormed := hwf.declsWf
  obtain ⟨hP, hrc, hdw, hwP, hleaf, hdwf, hdal, hre, hhf, hkT⟩ := hcand
  have hmem : (BC.Binder.named x, root) ∈ Ω.bindings := List.mem_of_getElem? hget
  have hwfK : u.WellFormed D Δ (Env.hctx Γ Ω) (Value.alphaAt (Env.hctx Γ Ω) ∅ root Q) :=
    Value.WellFormed.read_at_spine hrK (hwf.bindingsWf _ hmem) hQ
  have hA : Env.ExitWrapDRStepAct D Δ Γ Ω (Ω.update i out) :=
    ⟨i, x, root, out, Q, u, c, c', τ_s, P, n, d, hget, hQ, hrK, hwK, hs, hc, hwfK, hP, hrc, hdw,
      hwP, hleaf, hdwf, hdal, hre, hhf, hmb, fun _ => .inl hkT, rfl⟩
  obtain ⟨hr, -, -, -, hto, hb, hh, ha⟩ :=
    hA.reorg hwf hcore.hiddenWf hcore.borrowDepAcyclic hcore.closedCycles
  obtain ⟨hrAll, hwAll, hru, hwu, hwe⟩ := Env.ActNormStep.readWrite hrK hwK hs hc hrc hwP
  have hl : Ω.lookup i = some root := by simp [Env.lookup, hget]
  obtain ⟨hctK, hctK'⟩ := Value.actStored_contentContainer hs c'
  have hPf : c.FoldedSpineAlong P := Value.LoanSpineAlong.foldedSpine P hP
  obtain ⟨hto', -, -⟩ := Env.exitWrapDR_writeAt hdw hget hQ hrK hwK hctK hctK' (by simp) hc
    hwu (Value.actStored_write hs c') hPf hrc
  have hin' : out.initLfts = root.initLfts :=
    Write.initLfts_congr hwK hrK (by rw [Value.IsContentContainer.initLfts_eq hctK,
      Value.IsContentContainer.initLfts_eq hctK'])
  /- `outer_revealed_covered`: the walk stops at the dead borrow (a forgettability-source node
     with no hard initial lifetime); the crossed nodes have none (the candidate) -/
  obtain ⟨hfs, hhd⟩ := hdw.forgetSource
  have hleafT : Nonempty {t : Value.WalkTree n d // t.SpineGood []} :=
    ⟨⟨.stop hfs (by rw [hhd]; exact Finset.empty_subset _), fun P' y hcr _ => .inr
      ⟨[], by cases hcr; rfl⟩⟩⟩
  obtain ⟨⟨t, ht⟩⟩ := Value.walkTree_writeAt_spine hleafT P hP hrc hwP
  have horc : Env.OuterRevealedCovered D Δ Γ (Ω.update i out) := by
    refine Env.OuterRevealedCovered.walk hcore.outerRevealedCovered hwf hcore.hiddenWf hl hrK
      hctK hc hwe t (fun P' y hcr hy _ a ha' => ?_) (fun a => by rw [hh]) hb.hctx_eq
    rcases ht P' y hcr hy with h0 | ⟨S, hS⟩
    · rw [h0] at ha'
      exact absurd ha' (Finset.notMem_empty a)
    · rw [hhf P' S y hS hy] at ha'
      exact absurd ha' (Finset.notMem_empty a)
  have hres : root.ResKept out := Write.resKept_deadWrap hdw hwAll hrAll
  have hf := Env.RetargetFacts.updateAny hcore.hiddenWf hget hb hh hto' hin' hres horc
    (fun _ => Value.AnchStep_m155I.deadWrap_m166A hrAll hwAll hdw)
  have hew : EnvWrite Ω ⟨i, Q ++ .loan :: P⟩ d (Ω.update i out) := .base hl hwAll rfl
  have hr₀ : EnvRead Ω ⟨i, Q ++ .loan :: P⟩ n := .base hl hrAll
  /- F‴ₕ: the dead-wrap rider at the folded spine `Q ++ .loan :: P`, not visible below the
     activated node -/
  have hsK : u.FoldedSpineAlong (.loan :: P) := by
    cases u with
    | activatedResBorrow α τ_p β τ_f v =>
        simp only [Value.childAt, Option.some.injEq] at hc
        subst hc
        exact hPf
    | activatedResLoan α τ_p τ_c β τ_f v =>
        simp only [Value.childAt, Option.some.injEq] at hc
        subst hc
        exact hPf
    | _ => simp [Value.actStored] at hs
  have hsp : root.FoldedSpineAlong (Q ++ .loan :: P) :=
    (Value.FoldedSpineAlong.append_iff_tuD hrK).mpr ⟨hQ, hsK⟩
  have hnvR : ¬ root.VisibleAlong (Q ++ .loan :: P) := fun hvis => by
    have hu := ((Read.visibleAlong_append hrK _).mp hvis).2
    obtain ⟨e, he, -⟩ := Value.visibleAlong_cons.mp hu
    rw [hctK.visibleChildAt_none] at he
    cases he
  have hfva : Env.FksViewHidUnprot_m112D D Δ Γ (Ω.update i out) := by
    have hsrc : Env.FksViewHidUnprot_m112D D Δ Γ Ω := by
      simpa only [Env.consAnonList_nil] using hinv.fksViewHidUnprot
    have hp2 : Env.HiddenPinned2 Γ Ω := by
      simpa only [Env.consAnonList_nil] using hinv.hiddenPinned2
    refine hsrc.rewriteNV_guard_m375B hp2 (Value.WellFormed.cons_hidden hD (hwf.bindingsWf _ hmem))
      hget (fun a => by rw [hh]) (fun p => by rw [ha]) hsp
      (fun R' _ _ _ _ _ _ _ => Value.not_visibleAlong_ext_m77B hrAll hnvR R') hrAll hwAll
      (hdw.mbFoldBack_m185B.toK_m126D _) ?_
    intro S e T' ℓ α₀ a τ_p_0 τ_p w w' hP₁ hrS hrS' hnvS' hne hah hnp hifhc
    rcases List.append_eq_append_iff.mp hP₁ with ⟨R, hR, hR'⟩ | ⟨R, hR, hR'⟩
    · cases R with
      | nil =>
          rw [List.append_nil] at hR
          subst hR
          cases Read.det hrS hrK
          simp [Value.actStored] at hs
      | cons e₁ R₁ =>
          simp only [List.cons_append, List.cons.injEq] at hR'
          obtain ⟨rfl, hPR⟩ := hR'
          subst hR
          obtain ⟨m, hm, hmR⟩ := hrS.split
          cases Read.det hm hrK
          obtain ⟨c₁, hc₁, hR₁⟩ := Read.cons_iff.mp hmR
          rw [hc] at hc₁
          cases hc₁
          obtain ⟨m', hm', hmR'⟩ := hrS'.split
          cases Read.det hm' hwK.readback
          obtain ⟨c₁', hc₁', hR₁'⟩ := Read.cons_iff.mp hmR'
          have hcc' : (u.actSet c').childAt .loan = some c' := by
            cases u with
            | activatedResBorrow => simp [Value.actSet, Value.childAt]
            | activatedResLoan => simp [Value.actSet, Value.childAt]
            | _ => simp [Value.actStored] at hs
          rw [hcc'] at hc₁'
          cases hc₁'
          obtain ⟨x₀, hx₀, hx₀R⟩ := (hPR ▸ hrc).split
          cases Read.det hx₀ hR₁
          obtain ⟨d', hd', -⟩ := Read.cons_iff.mp hx₀R
          cases e with
          | deref =>
              exact hkT R₁ T' ℓ α₀ (some a) τ_p_0 τ_p w w' hPR hR₁ hR₁' trivial (some a)
                (hsrc ⟨i, Q ++ .loan :: R₁⟩ ℓ α₀ a τ_p_0 τ_p w (.base hl hrS)
                  (Env.not_visiblePath_belowAct_m152A hget hrK hctK R₁) hne
                  (.inr ⟨List.mem_toFinset.mpr hah, hnp, hifhc⟩))
          | var | loan | cycle | bot | field _ | ifThenElse => simp [Value.childAt] at hd'
    · cases R with
      | nil =>
          rw [List.append_nil] at hR
          subst hR
          cases Read.det hrS hrK
          simp [Value.actStored] at hs
      | cons e₁ R₁ =>
          subst hR
          obtain ⟨m, hm, hmR⟩ := hrK.split
          cases Read.det hm hrS
          obtain ⟨d', hd', hR₁⟩ := Read.cons_iff.mp hmR
          cases e₁ with
          | deref =>
              simp only [Value.childAt, Option.some.injEq] at hd'
              subst hd'
              have hS_ne : ∀ (e₂ : PathElem) (S₂ : PathElems),
                  S ≠ (S ++ .deref :: R₁) ++ e₂ :: S₂ := fun e₂ S₂ hEq => by
                have := congrArg List.length hEq
                simp only [List.length_append, List.length_cons] at this
                omega
              have hnvS : ¬ Ω.VisiblePath ⟨i, S⟩ := fun hv =>
                hnvS' ((EnvWrite.visiblePath_iff (.base (π := ⟨i, S ++ .deref :: R₁⟩) hl hwK rfl)
                  ⟨i, S⟩ (fun e₂ S₂ hEq => hS_ne e₂ S₂ (congrArg Path.projs hEq))).mpr hv)
              have hty := hsrc ⟨i, S⟩ ℓ α₀ a τ_p_0 τ_p w (.base hl hrS) hnvS hne
                (.inr ⟨List.mem_toFinset.mpr hah, hnp, hifhc⟩)
              have hw_eq : w'.toBC = w.toBC := by
                rcases Write.read_cases hwK hrS' with
                  ⟨-, h⟩ | ⟨S', hS', -⟩ | ⟨S', hQ', hne', old, hold, hwo⟩
                · cases Read.det h hrS; rfl
                · exfalso
                  have := congrArg List.length hS'
                  simp only [List.length_append, List.length_cons] at this
                  omega
                · cases S' with
                  | nil => exact absurd rfl hne'
                  | cons e₂ S₂ =>
                      cases Read.det hold hrS
                      cases hwo with
                      | derefMutBorrow hv hp ho hwr =>
                          cases hv; cases ho
                          simp only [List.cons.injEq] at hp
                          obtain ⟨rfl, rfl⟩ := hp
                          have hS₂ : R₁ = S₂ := by
                            simp only [List.append_cancel_left_eq, List.cons.injEq] at hQ'
                            exact hQ'.2
                          subst hS₂
                          exact Write.toBC_congr hwr hR₁ (Value.actStored_toBC hs c')
                      | base hp _ => cases hp
                      | var | derefBox | cyclicMutBorrow | pinnedMutBorrow | virtualMutLoan
                      | fakeMutLoan | bot | deadMutBorrow | deadShrBorrow | shrLoan
                      | activatedResBorrow | resLoan | activatedResLoan | cyclicResLoan
                      | fieldTuple | fieldAdt | fieldVariants | ifThenElse => simp_all
              unfold HasType at hty ⊢
              rwa [hw_eq]
          | var | loan | cycle | bot | field _ | ifThenElse => simp [Value.childAt] at hd'
  refine ⟨hr, hf.simInvariantKept hinv (Env.update_rest hget out)
    (fun q => Env.PassCrossedAt (Q ++ .loan :: P) q ∨
      (false = true ∧ ∃ e S, q = (Q ++ .loan :: P) ++ e :: S))
    (Env.update_keptFrom_pass hget hwAll
      (fun q => false = true ∧ ∃ e S, q = (Q ++ .loan :: P) ++ e :: S)
      fun e S _ _ _ _ _ _ _ hrd => ?_)
    (fun _ => Env.PassRowsAt.union Env.passCrossed_split_m144A
      (Env.passRowsActKept_m152A hinv hf hget hrK hwK hs hc hrc hwP hkT)
      (Env.PassRowsAt.of_node hew.read_written hdw.ne_mutBorrow_m185B))
    (hllf := fun _ => by
      simpa [Env.consAnonList] using Env.LoansLandedOuter.update_deadEnd_m98I
        (by simpa [Env.consAnonList] using hinv.loansLandedOuter) hget hwAll
        hdw.not_foldedSpine_m185B hdw.not_loanAt_m185B
        (fun a => by rw [hf.hidden]) (fun p => by rw [hf.bindings.anchors_eq])
        hdw.not_softNode_m185B)
    /- round m200B (plan K2): the promise clause across the dead wrap (a spine-cutting node, no
       landing subject; `Env.SimInvariant.outerCut_m98I`), no row
       `Env.SimKitOpen.subtypeRetarget` -/
    (hplf := fun _ => (hinv.outerCut_m98I hr₀ hew hdw.not_foldedSpine_m185B
      hdw.landingCut_m200B.1 hdw.landingCut_m200B.2 hdw.ne_mutBorrow_m185B
      (fun a => by rw [hf.hidden]) (fun p => by rw [hf.bindings.anchors_eq])).2)
    (hfvf := fun _ => by simpa only [Env.consAnonList_nil] using hfva)
    /- round m248B (R3 of `reports/bc3-wI-m238.md`): `outer_unexposed` across the activated
       dead-right wrap, a leaf write (`Env.MembersUnexposed_m210C.leaf_m248B`) -/
    (houf := fun _ => by
      have hdH : ¬ d.HoldsLiveRes := by
        rcases hdw with ⟨β, τp, τc, rfl⟩ | ⟨β, τ', rfl⟩
        · simp [Value.HoldsLiveRes]
        · simp [Value.HoldsLiveRes]
      simpa only [Env.consAnonList_nil] using
        (show Env.MembersUnexposed_m210C D Γ Ω by
          simpa only [Env.consAnonList_nil] using hinv.outerUnexposed).leaf_m248B hget
          hrAll hwAll hdw.not_foldedSpine_m185B hdw.ne_mutBorrow_m185B hdH
          (fun p => by rw [ha]))
    /- round m354A: `outer_nf_syn` across the leaf write (`Env.OuterNFSyn_m349I.leaf_m354A`) -/
    (hnff := fun _ => by
      simpa only [Env.consAnonList_nil] using
        (show Env.OuterNFSyn_m349I Γ Ω by
          simpa only [Env.consAnonList_nil] using hinv.outerNFSyn).leaf_m354A hget
        hrAll hwAll
        hdw.not_foldedSpine_m185B
        (by
        rcases hdw with ⟨β, τp, τc, rfl⟩ | ⟨β, τ', rfl⟩
        · exact Value.noSubjA_of_m402A rfl
        · exact Value.noSubjA_of_m402A rfl)
        (Env.frz_sub_of_iff_m367B subset_rfl (fun p => by rw [ha]))
        (Env.chain_sub_of_iff_m354A (fun a => by rw [hh]) (fun p => by rw [ha])))
    /- round m367B: `outer_mb_syn` across the same leaf write (a dead borrow is no mutable
       borrow) -/
    (hmbf := fun _ => by
      simpa only [Env.consAnonList_nil] using
        (show Env.OuterMbSyn_m353I Γ Ω by
          simpa only [Env.consAnonList_nil] using hinv.outerMbSyn).leaf_m367B hget
        hrAll hwAll hdw.not_foldedSpine_m185B hdw.ne_mutBorrow_m185B
        (Env.frz_sub_of_iff_m367B subset_rfl (fun p => by rw [ha]))
        (Env.chain_sub_of_iff_m354A (fun a => by rw [hh]) (fun p => by rw [ha])))
    (hpin2V := fun _ => (by simpa only [Env.consAnonList_nil] using hinv.curHiddenPinned2V :
      Env.CurHiddenPinned2V Γ Ω).writeBlocker hew
      (fun _ => by
        rcases hdw with ⟨_, _, _, rfl⟩ | ⟨_, _, rfl⟩
        · simp [Value.PinBlocks]
        · simp [Value.PinBlocks])
      hdw.ne_mutBorrow_m185B (fun a => by rw [hh]) (fun p => by rw [ha])),
    hto, hh, ha⟩
  obtain ⟨v, hv, hvs⟩ := EnvRead.split hrd
  obtain rfl := EnvRead.det hv hew.read_written
  obtain ⟨y, hy, hyS⟩ := Read.cons_iff.mp hvs
  obtain ⟨rfl, rfl⟩ := hdw.childAt hy
  refine EnvWrite.keptFrom_insertDW_m185B hdw hr₀ hew (Env.update_sameBinder hget out)
    (EnvRead.append hr₀ hyS) ?_
  have hn := Env.not_visiblePath_belowAct_m152A hget hrK hctK (P ++ S)
  change ¬ Ω.VisiblePath ⟨i, (Q ++ .loan :: P) ++ S⟩
  simpa only [List.append_assoc, List.cons_append] using hn

/-- **The fold pass's activated W-DR** (round m185B, `Env.FoldPassMove.actWrapDR`): at a W-DR
    candidate (`Env.ActWDRCand_m157A`) whose rewritten node holds a mutable borrow off a `⊥`
    (`hmb`), the End exit's activated W-DR is a step of the pass (`Env.FoldPassStep`), in any
    frame, removing an open mutable borrow and keeping `rlTrueCount`. `sim_inv` by
    `Env.SimInvariant.actWrapDRKept_m185B`; the step and its gate by
    `Env.ExitWrapDRStepG.of_wdrCand_m157A`; the visible dead pins and the caller-frame facts as the
    activated WRAP (nothing below an activated node is visible; a variable node of the dead borrow
    is one of the old node's, `Value.DeadWrapOf.read`); the caller-frame carry, at every family, by
    the End exit's `Env.ExitWrapDRStep.killCarry_m137A` (the whole `Call.Env.KillCarry`: no
    crossing record, no P3 premise, no row); the measure by `Env.ExitWrapDRStep.measure`. -/
theorem fold_pass_actWrapDR_m185B {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ₀ : BC.LftCtx}
    {A : Lifetime → Prop} {Ω : Env} (hinv : Env.SimInvariant D Δ Γ₀ [] Ω)
    (hdvp : Env.DeadVisiblePinnedP A Ω) {i : Nat} {x : String} {root : Value} {Q : PathElems}
    {u c c' : Value} {τ_s : BC.Ty} {P : PathElems} {n d : Value}
    (hget : Ω.bindings[i]? = some (.named x, root)) (hQ : root.FoldedSpineAlong Q)
    (hrK : Read root Q u) (hs : u.actStored = some τ_s) (hc : u.childAt .loan = some c)
    (hcand : Env.ActWDRCand_m157A D Δ Γ₀ Ω root Q c τ_s P n d c')
    (hmb : ∃ (R : PathElems) (ℓ : LoanId) (α₀ : Lifetime) (α : Option Lifetime)
      (τ_p_0 τ_p : BC.Ty) (v : Value),
      Read n R (.mutBorrow ℓ α₀ α τ_p_0 τ_p v) ∧ PathElem.bot ∉ R ∧ n.NoVmlAlong R) :
    ∃ Ω', Env.FoldPassStep D Δ Γ₀ A Ω Ω' ∧ Ω'.openMbCount < Ω.openMbCount ∧
      Ω'.rlTrueCount = Ω.rlTrueCount := by
  have hwf : Env.WellFormedAndLive D Δ Γ₀ Ω := by
    simpa only [Env.consAnonList_nil] using hinv.core.wellFormedAndLive
  obtain ⟨out, hwK⟩ := read_write_exists hrK (u.actSet c')
  obtain ⟨hG, hg⟩ :=
    Env.ExitWrapDRStepG.of_wdrCand_m157A hinv.toPending hget hQ hrK hwK hs hc hcand hmb
  obtain ⟨hr, hinv', hto, hh, ha⟩ :=
    Env.SimInvariant.actWrapDRKept_m185B hinv hget hQ hrK hwK hs hc hcand hmb
  have hmeas := Env.ExitWrapDRStep.measure hG
  obtain ⟨hP, hrc, hdw, hwP, hleaf, hdwf, hdal, hre, hhf, hkT⟩ := hcand
  have hmem : (BC.Binder.named x, root) ∈ Ω.bindings := List.mem_of_getElem? hget
  have hwfK : u.WellFormed D Δ (Env.hctx Γ₀ Ω) (Value.alphaAt (Env.hctx Γ₀ Ω) ∅ root Q) :=
    Value.WellFormed.read_at_spine hrK (hwf.bindingsWf _ hmem) hQ
  have hA : Env.ExitWrapDRStepAct D Δ Γ₀ Ω (Ω.update i out) :=
    ⟨i, x, root, out, Q, u, c, c', τ_s, P, n, d, hget, hQ, hrK, hwK, hs, hc, hwfK, hP, hrc, hdw,
      hwP, hleaf, hdwf, hdal, hre, hhf, hmb, fun _ => .inl hkT, rfl⟩
  obtain ⟨hrAll, hwAll, -, -, -⟩ := Env.ActNormStep.readWrite hrK hwK hs hc hrc hwP
  have hl : Ω.lookup i = some root := by simp [Env.lookup, hget]
  obtain ⟨hctK, hctK'⟩ := Value.actStored_contentContainer hs c'
  have hPf : c.FoldedSpineAlong P := Value.LoanSpineAlong.foldedSpine P hP
  /- the visible dead pins: nothing below the activated node is visible -/
  have hewQ : EnvWrite Ω ⟨i, Q⟩ (u.actSet c') (Ω.update i out) := .base hl hwK rfl
  have hdvp' := hdvp.write_noVisibleBelow hewQ (fun e S hv => by
      obtain ⟨e', he', -⟩ := Value.visibleAlong_cons.mp hv
      rw [hctK'.visibleChildAt_none] at he'
      cases he')
    (fun ℓ α₀ τ_p_0 τ_p v_c => Value.actSet_ne_mutBorrow_m152A hs ℓ α₀ none τ_p_0 τ_p v_c)
  /- the caller-frame facts: the write is below the activated node; a variable node of the dead
     borrow is one of the old node's -/
  have hnvR : ¬ root.VisibleAlong (Q ++ .loan :: P) := fun hvis => by
    have hu := ((Read.visibleAlong_append hrK _).mp hvis).2
    obtain ⟨e, he, -⟩ := Value.visibleAlong_cons.mp hu
    rw [hctK.visibleChildAt_none] at he
    cases he
  have hvar : PathElem.var ∉ Q ++ .loan :: P := by
    simp only [List.mem_append, List.mem_cons, not_or]
    exact ⟨hQ.var_not_mem, by simp, hPf.var_not_mem⟩
  have hfr : Call.Env.FoldPassFramed Ω (Ω.update i out) :=
    Call.Env.FoldPassFramed.of_write hget hrAll hwAll (fun _ => hnvR) hvar
      (fun R name v hx => by
        rcases hdw.read hx with he | h
        · exact absurd he.symm (hdw.ne_var_m185B name v)
        · exact h)
  /- the carry: the End exit's W-DR kill carry, at every family -/
  have hcarry : Env.FoldPassCarryOn D Δ Γ₀ A Ω (Ω.update i out) := fun _ L Φ _ _ _ _ =>
    Env.FoldPassCarryX.ofKillCarry
      (Env.ExitWrapDRStep.killCarry_m137A hinv.toPending hG hh ha hg L Φ)
  exact ⟨Ω.update i out, ⟨hr, hinv', hto, hdvp', hh, fun q => by rw [ha], hfr, hcarry,
    .single_move ⟨hr, hinv', hto, hdvp', hh, fun q => by rw [ha], hfr⟩ (.actWrapDR hA
      ⟨i, x, root, out, Q, u, c, c', τ_s, P, n, d, hget, hrK, hwK, hs, hc, hrc, hdw, hwP,
        fun _ => hkT, rfl⟩),
    .inl fun hff => hA.ff_m487A hff (Env.hctx_congr (fun a => by rw [hh]) fun q => by rw [ha])⟩,
    hmeas⟩

end BorrowCheck.LLBCA

end
