module

public import BorrowCheck.LLBCA.Proofs.Sim.Reorg.EndLifetimes.Cleanup.WalkStepQ183
public import BorrowCheck.LLBCA.Proofs.Sim.Call.Frame.ResUntracked
public import BorrowCheck.LLBCA.Proofs.Sim.Reorg.EndLifetimes.Cleanup.WalkReveal298
public import BorrowCheck.LLBCA.Proofs.Sim.Reorg.EndLifetimes.Cleanup.WalkFree312

/-!
# The kill carry of the write and DEAD-RIGHT-F walk steps, given the covers (round m191A)

The row `Env.WalkOpen.walkCarry_m139A` owed, at a write (`Env.PostWalkStepW`) or gated DEAD-RIGHT-F
(`Env.PostWalkStepDRG`) step of the post-phase walk, the five-field carry `Call.Env.KillCarryNA`.
Both steps rewrite a fold anchor `K ↦ K'` of a named binding (same header and type arguments)
along a path `Pf`, the mutable borrows of `K'` corresponding to those of `K` (`Value.MbCorr`) and
its visible borrows staying in place (`Value.VisBack_m183A`), with the step's crossing fact
(`Value.WalkCrossTracked`) at the walk's gate (round m183A, `Cleanup/WalkStepQ183.lean`). Four of the
five components follow for every such rewrite, as at an ARL-LIFT step
(`Env.PostWalkStepAL_m140D.killCarry_m163B`):

* `steps`: `Call.Env.KillStepsCarry.anchor_m191A` (from m183A's `Call.Env.KillStepsCarryQ.anchor_m183A`
  with no pending position); a tracked crossed borrow is selected by the gate through the tie;
* `stepsV`: `Call.Env.KillStepsCarryV.anchor_m191A`, the same way;
* `frz`: `Call.Env.FrzCarry.walk` (a folded value has no initial lifetime);
* `outer`: `Call.Env.OuterFormsCarry.anchor_m191A` — a subject below the anchor is one of the source
  (`Call.EnvWrite.anchorBack_m183A`), retyped by the crossing fact (selected by the gate's hidden
  disjunct) when crossed; a subject above the anchor keeps its BC content (the anchor's BC view does
  not read its fields); any other subject is unchanged.

The covers (`reveal`) are proved at a gated DEAD-RIGHT-F step
(`Env.PostWalkStepDRG.revealCarry_m191A`: the step's path crosses no node with a hard initial
lifetime, and the dead borrow hides its content behind a forgettability source); at a write step and
at an ARL-LIFT step they stay owed by the row. Round m244B (m241I's P1a): the `⊥`-leaf, no-chain
case of the covers at a write step, from RES-0 (`Call.Env.ResUntracked_m241I`, at the family of
the conclusion): `Env.PostWalkStepW.revealCarry_botLeaf_m241I`; and (m245I) from RES-L
(`Call.Env.ResLanded_m245I`, the carrier that holds at the reachable states) with the step clause
(NL) `Call.Env.WalkCrossedUnlanded_m245I`: `Call.Env.RevealCarry.outerWrapAt_resL_m245I`; the write
step with (NL) is `Call.Env.PostWalkStepWNL_m245I` (`.toW`). Proof-only.
-/

@[expose] public section

namespace BorrowCheck.LLBCA

variable {D : BC.DeclCtx}

namespace Call

variable {Δ : TyVarCtx}

variable {T : String} {n : Nat} {h : Option AdtHeader} {τs : List BC.Ty} {vs vs' : List Value}
  {ηs : List Lifetime} {ζ : Option Lifetime} {φ : Bool}

/-- **The kill-steps carry across the rewrite of a fold anchor** (the plain twin of
    `Env.KillStepsCarryQ.anchor_m183A`, as `Env.KillStepsCarry.fieldInsert_m163B` is of its Q form). -/
theorem Env.KillStepsCarry.anchor_m191A {L Φ : Nat → Finset Lifetime} {Ξ Θ : BC.LftCtx}
    {Ω Ω' : Env} {p : Nat} {Q Pf : PathElems} {Sel : Lifetime → Option Lifetime → Prop}
    (hr : EnvRead Ω ⟨p, Q⟩ (.adt T n false h τs vs ηs ζ φ))
    (hw : EnvWrite Ω ⟨p, Q⟩ (.adt T n false h τs vs' ηs ζ φ) Ω')
    (hmc : LLBCA.Value.MbCorr (.adt T n false h τs vs ηs ζ φ) (.adt T n false h τs vs' ηs ζ φ) Pf)
    (hvb : LLBCA.Value.VisBack_m183A (.adt T n false h τs vs ηs ζ φ)
      (.adt T n false h τs vs' ηs ζ φ) Pf)
    (hK : Env.hctx Ξ Ω = Env.hctx Ξ Ω')
    (hcross : LLBCA.Value.WalkCrossTracked D Δ Θ Sel (.adt T n false h τs vs ηs ζ φ)
      (.adt T n false h τs vs' ηs ζ φ) Pf)
    (hΘ : BC.Ctx.Le Θ (Env.hctx Ξ.thaw Ω))
    (hL : ∀ k' a α, a ∈ L k' → a ∉ Φ k' → Env.outOffset (k' + 1) Ω ≤ p → Sel a α) :
    Env.KillStepsCarry D Δ L Φ Ξ Ω Ξ Ω' := fun k' F hF hk' =>
  (Env.KillStepsCarryQ.anchor_m183A (Pd := fun _ _ => False) hr hw hmc hvb hK hcross hΘ hL
    k' F hF (Env.CallerKillStepsQ.of_plain hk')).plain

/-- **The outer-view clauses below a rewritten fold anchor**, from the source's
    (`EnvWrite.anchorBack_m183A`), a crossed borrow retyped by the crossing fact at `Θc`. -/
theorem Env.CallerKillStepsVBelow.of_anchor_m191A {Pr : Lifetime → Lifetime → Prop}
    {Θ Θc : BC.LftCtx} {E E' : Env} {p : Nat} {Q Pf : PathElems}
    {Sel : Lifetime → Option Lifetime → Prop} (hpre : Env.CallerKillStepsV D Δ Pr Θ E)
    (hr : EnvRead E ⟨p, Q⟩ (.adt T n false h τs vs ηs ζ φ))
    (hw : EnvWrite E ⟨p, Q⟩ (.adt T n false h τs vs' ηs ζ φ) E')
    (hmc : LLBCA.Value.MbCorr (.adt T n false h τs vs ηs ζ φ) (.adt T n false h τs vs' ηs ζ φ) Pf)
    (hvb : LLBCA.Value.VisBack_m183A (.adt T n false h τs vs ηs ζ φ)
      (.adt T n false h τs vs' ηs ζ φ) Pf)
    (hcross : LLBCA.Value.WalkCrossTracked D Δ Θc Sel (.adt T n false h τs vs ηs ζ φ)
      (.adt T n false h τs vs' ηs ζ φ) Pf)
    (hsel : ∀ α₀ a, Pr α₀ a → Sel α₀ (some a)) (hΘ : BC.Ctx.Le Θc Θ) :
    Env.CallerKillStepsVBelow D Δ Pr Θ E' ⟨p, Q⟩ := by
  intro S ℓ α₀ a τ_p_0 τ_p w hx hnvis hout hP
  obtain ⟨S₀, w₀, hx₀, hnv₀, hout₀, -, -, hcase⟩ := EnvWrite.anchorBack_m183A hr hw hmc hvb hx
  have h₀ := hpre _ ℓ α₀ a τ_p_0 τ_p w₀ hx₀ hnv₀ (hout₀ hout) hP
  rcases hcase with rfl | ⟨P₂, hP', hr₁, hr₂⟩
  · exact h₀
  · exact hcross S P₂ ℓ α₀ (some a) τ_p_0 τ_p w₀ w hP' hr₁ hr₂ (hsel α₀ a hP) _
      (hΘ.trans (BC.Ctx.Le.kill_self _ _)) h₀

/-- **The outer-view kill-steps carry across the rewrite of a fold anchor** (the twin of
    `Env.KillStepsCarryV.fieldInsert_m163B`). -/
theorem Env.KillStepsCarryV.anchor_m191A {L Φ : Nat → Finset Lifetime} {Ξ Θ : BC.LftCtx}
    {Ω Ω' : Env} {p : Nat} {Q Pf : PathElems} {Sel : Lifetime → Option Lifetime → Prop}
    (hr : EnvRead Ω ⟨p, Q⟩ (.adt T n false h τs vs ηs ζ φ))
    (hw : EnvWrite Ω ⟨p, Q⟩ (.adt T n false h τs vs' ηs ζ φ) Ω')
    (hmc : LLBCA.Value.MbCorr (.adt T n false h τs vs ηs ζ φ) (.adt T n false h τs vs' ηs ζ φ) Pf)
    (hvb : LLBCA.Value.VisBack_m183A (.adt T n false h τs vs ηs ζ φ)
      (.adt T n false h τs vs' ηs ζ φ) Pf)
    (hW : Env.hctx Ξ.thaw Ω' = Env.hctx Ξ.thaw Ω)
    (hcross : LLBCA.Value.WalkCrossTracked D Δ Θ Sel (.adt T n false h τs vs ηs ζ φ)
      (.adt T n false h τs vs' ηs ζ φ) Pf)
    (hΘ : BC.Ctx.Le Θ (Env.hctx Ξ.thaw Ω))
    (hL : ∀ k' α₀ a, ((α₀ ∈ L k' ∧ α₀ ∉ Φ k') ∨ (a ∈ L k' ∧ a ∉ Φ k')) →
      Env.outOffset (k' + 1) Ω ≤ p → Sel α₀ (some a)) :
    Env.KillStepsCarryV D Δ L Φ Ξ Ω Ξ Ω' :=
  Env.KillStepsCarryV.of_tracked_m290B fun k' Pr hPr hk' => by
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
    exact Env.CallerKillStepsVBelow.of_anchor_m191A hk' hr' hw' hmc hvb hcross
      (fun α₀ a hpr => hL k' α₀ a (hPr α₀ a hpr) hoff) hΘ

/-- **The outer forms across the rewrite of a fold anchor** (the twin of
    `Env.OuterFormsCarry.fieldInsert_m163B`): a subject below the anchor is one of the source
    (`EnvWrite.anchorBack_m183A`), with its folded ancestors hiding a lifetime kept, retyped by the
    crossing fact (its hidden initial lifetime selected, `hselH`) when `Pf` crosses it; a subject
    above the anchor keeps its BC content (the anchor's BC view does not read its fields); any
    other subject is unchanged. -/
theorem Env.OuterFormsCarry.anchor_m191A {L : Nat → Finset Lifetime} {Ξ Θ : BC.LftCtx}
    {Ω Ω' : Env} {p : Nat} {Q Pf : PathElems} {Sel : Lifetime → Option Lifetime → Prop}
    (hr : EnvRead Ω ⟨p, Q⟩ (.adt T n false h τs vs ηs ζ φ))
    (hw : EnvWrite Ω ⟨p, Q⟩ (.adt T n false h τs vs' ηs ζ φ) Ω')
    (hmc : LLBCA.Value.MbCorr (.adt T n false h τs vs ηs ζ φ) (.adt T n false h τs vs' ηs ζ φ) Pf)
    (hvb : LLBCA.Value.VisBack_m183A (.adt T n false h τs vs ηs ζ φ)
      (.adt T n false h τs vs' ηs ζ φ) Pf)
    (hh : Ω'.hidden = Ω.hidden) (ha : Ω'.anchors = Ω.anchors)
    (hcross : LLBCA.Value.WalkCrossTracked D Δ Θ Sel (.adt T n false h τs vs ηs ζ φ)
      (.adt T n false h τs vs' ηs ζ φ) Pf)
    (hselH : ∀ α₀, α₀ ∈ Ω.hidden → Sel α₀ none) (hΘ : BC.Ctx.Le Θ (Env.hctx Ξ.thaw Ω)) :
    Env.OuterFormsCarry D Δ L Ξ Ω Ξ Ω' := by
  have hctx : Env.hctx Ξ.thaw Ω' = Env.hctx Ξ.thaw Ω :=
    Env.hctx_congr (fun a => by rw [hh]) (fun q => by rw [ha]) (by obtain ⟨-, -, rfl⟩ := hw; rfl)
  have hbc : (Value.adt T n false h τs vs' ηs ζ φ).toBC = (Value.adt T n false h τs vs ηs ζ φ).toBC := by
    rw [Value.toBC_fold_content h vs]
  have hch : ∀ β, Env.chain Ω β = Env.chain Ω' β :=
    Env.chain_congr_perm (fun x => by rw [hh]) (fun q => by rw [ha])
  have hchain : ∀ {q q' : Path} {α₀ : Lifetime},
      (∀ β, Ω.InsideFoldedHiding q β → Ω'.InsideFoldedHiding q' β) →
      Ω.InsideFoldedHidingChain q α₀ → Ω'.InsideFoldedHidingChain q' α₀ := fun hT hi =>
    Env.InsideFoldedHidingChain.transport (fun η hη => hch _ ▸ hη) hT hi
  intro k' F _ hf
  rw [hctx]
  have hreach : Ω.reach F ⊆ Ω'.reach F :=
    Env.reach_mono_of_anchors subset_rfl fun q hq => by rw [ha]; exact hq
  intro q ℓ α₀ τ_p_0 τ_p w hd hq hex hhid
  have hd₀ : k' + 1 ≤ Ω.frameDepth q.pos := by rwa [hw.frameDepth_oe2] at hd
  have hhid₀ : α₀ ∈ Ω.hidden := by rwa [hh] at hhid
  by_cases hbelow : ∃ S : PathElems, q = (⟨p, Q⟩ : Path) ++ S
  · obtain ⟨S, rfl⟩ := hbelow
    obtain ⟨S₀, w₀, hx₀, -, -, hIFH, -, hcase⟩ := EnvWrite.anchorBack_m183A hr hw hmc hvb hq
    refine (hf ((⟨p, Q⟩ : Path) ++ S₀) ℓ α₀ τ_p_0 τ_p w₀ hd₀ hx₀
      (fun hi => hex (hchain hIFH hi)) hhid₀).imp
      (fun ht => ?_) fun hz => Finset.union_subset_union subset_rfl hreach hz
    rcases hcase with rfl | ⟨P₂, hP, hr₁, hr₂⟩
    · exact ht
    · exact hcross S P₂ ℓ α₀ none τ_p_0 τ_p w₀ w hP hr₁ hr₂ (hselH α₀ hhid₀) _ hΘ ht
  have hne : ∀ (e : PathElem) (S : PathElems), q ≠ (⟨p, Q⟩ : Path) ++ (e :: S) :=
    fun e S he => hbelow ⟨e :: S, he⟩
  have hex₀ : ¬ Ω.InsideFoldedHidingChain q α₀ := fun hi =>
    hex (hchain (fun β => (hw.insideFoldedHiding_iff q hne).mpr) hi)
  rcases EnvWrite.read_cases hw hq with ⟨-, hrE⟩ | ⟨S, hqS, -⟩ | ⟨S, hπ, hne', old, hold, hwo⟩
  · exact (hf q ℓ α₀ τ_p_0 τ_p w hd₀ hrE hex₀ hhid₀).imp_right
      fun hz => Finset.union_subset_union subset_rfl hreach hz
  · exact absurd ⟨S, hqS⟩ hbelow
  · cases S with
    | nil => exact absurd rfl hne'
    | cons e S =>
        cases hwo with
        | derefMutBorrow hv hp hout hwr =>
            cases hv
            cases hout
            simp only [List.cons.injEq] at hp
            obtain ⟨rfl, rfl⟩ := hp
            refine (hf q ℓ α₀ τ_p_0 τ_p _ hd₀ hold hex₀ hhid₀).imp (fun ht => ?_)
              fun hz => Finset.union_subset_union subset_rfl hreach hz
            obtain ⟨qp, qP⟩ := q
            have hπP : Q = qP ++ .deref :: S := congrArg Path.projs hπ
            have hpos : p = qp := congrArg Path.pos hπ
            subst hpos hπP
            obtain ⟨m, hm, hmR⟩ := EnvRead.split (π₀ := qP) (π₁ := .deref :: S) hr
            obtain rfl := EnvRead.det hm hold
            obtain ⟨u, hu, huR⟩ := Read.cons_iff.mp hmR
            simp only [Value.childAt, Option.some.injEq] at hu
            subst hu
            unfold HasType at ht ⊢
            rw [Write.toBC_congr hwr huR hbc]
            exact ht
        | base hp _ => cases hp
        | var | derefBox | cyclicMutBorrow | pinnedMutBorrow | virtualMutLoan | fakeMutLoan | bot
        | deadMutBorrow | deadShrBorrow | shrLoan | activatedResBorrow | resLoan | activatedResLoan
        | cyclicResLoan | fieldTuple | fieldAdt | fieldVariants
      | ifThenElse => simp_all

end Call

/-! ### The kill carry of a step rewriting a fold anchor, given the covers -/

/-- **The kill carry of a walk step rewriting a fold anchor, given the covers** (`hrev`, the
    `reveal` component, owed by the row `Env.WalkOpen.walkCarry_m139A`): the kill-steps and the
    outer-view kill-steps by the anchor kit (the tracked crossed borrows are selected by the gate
    through the tie `hTr`), the frozen hidden lifetimes by `Call.Env.FrzCarry.walk`, the outer forms
    by `Call.Env.OuterFormsCarry.anchor_m191A` (the crossed borrows with a hidden initial lifetime
    and no current lifetime are selected by the gate's last disjunct), the anchor carry by the fold
    class (round m167B). -/
theorem Env.killCarry_anchor_m191A {Δ : TyVarCtx} {Γ : BC.LftCtx} {Tr : Nat → Lifetime → Prop}
    {Ω : Env} {i : Nat} {x : String} {root out : Value} {Q Pf : PathElems} {T : String} {n : Nat}
    {h : Option AdtHeader} {τs : List BC.Ty} {vs vs' : List Value} {ηs : List Lifetime}
    {ζ : Option Lifetime} {φ : Bool}
    (hget : Ω.bindings[i]? = some (.named x, root))
    (hrK : Read root Q (.adt T n false h τs vs ηs ζ φ))
    (hwK : Write root Q (.adt T n false h τs vs' ηs ζ φ) out)
    (hmc : Value.MbCorr (.adt T n false h τs vs ηs ζ φ) (.adt T n false h τs vs' ηs ζ φ) Pf)
    (hvb : Value.VisBack_m183A (.adt T n false h τs vs ηs ζ φ)
      (.adt T n false h τs vs' ηs ζ φ) Pf)
    (hcr : Value.WalkCrossTracked D Δ (Env.hctx Γ Ω) (Env.WalkGate D Γ Tr Ω i root Q)
      (.adt T n false h τs vs ηs ζ φ) (.adt T n false h τs vs' ηs ζ φ) Pf)
    (hh : (Ω.update i out).hidden = Ω.hidden) (ha : (Ω.update i out).anchors = Ω.anchors)
    {L Φ : Nat → Finset Lifetime} (hTr : ∀ d a, a ∈ L d → a ∉ Φ d → Tr d a)
    (hrev : Call.Env.RevealCarry D Δ (fun k => L k \ Φ k) Γ Ω Γ (Ω.update i out)) :
    Call.Env.KillCarry D Δ L Φ Γ Ω Γ (Ω.update i out) := by
  have hl : Ω.lookup i = some root := by simp [Env.lookup, hget]
  have hrE : EnvRead Ω ⟨i, Q⟩ (.adt T n false h τs vs ηs ζ φ) := .base hl hrK
  have hwE : EnvWrite Ω ⟨i, Q⟩ (.adt T n false h τs vs' ηs ζ φ) (Ω.update i out) :=
    .base hl hwK rfl
  have hctx : ∀ Θ : BC.LftCtx, Env.hctx Θ (Ω.update i out) = Env.hctx Θ Ω := fun Θ =>
    Env.hctx_congr (fun a => by rw [hh]) (fun q => by rw [ha])
  have hΘ : BC.Ctx.Le (Env.hctx Γ Ω) (Env.hctx Γ.thaw Ω) := Env.hctx_le_thaw Γ Ω
  exact ⟨Call.Env.KillStepsCarry.anchor_m191A hrE hwE hmc hvb (hctx Γ).symm hcr hΘ
      (fun k' a _ ha' hn hoff => .inr (.inl ⟨k', hoff, .inl (hTr k' a ha' hn)⟩)),
    hrev,
    Call.Env.FrzCarry.walk hrE (by simp [Value.IsContentContainer]) hwE
      (fun p hp => by rw [ha]; exact hp),
    .ofReal (Call.Env.KillStepsCarryV.anchor_m191A hrE hwE hmc hvb (hctx Γ.thaw) hcr hΘ
      (fun k' α₀ a htr hoff => .inr (.inl ⟨k', hoff,
        htr.imp (fun h => hTr k' α₀ h.1 h.2) fun h => ⟨a, rfl, hTr k' a h.1 h.2⟩⟩))),
    Call.Env.OuterFormsCarry.anchor_m191A hrE hwE hmc hvb hh ha hcr
      (fun α₀ hα₀ => .inr (.inr (.inr (.inr (.inl ⟨rfl, hα₀⟩))))) hΘ,
    Call.Env.AnchCarryP_m155I.of_update_m167B hl
      (fun _ => Value.AnchRootStep_m167B.fold hrK hwK) (fun q hq => by rw [ha]; exact hq)⟩

/-- **The kill carry of a write step, given the covers**: the step's raise (`Value.RaiseWrap`, any
    leaf, any chain) rewrites the fold anchor with the same header and type arguments, its borrows
    corresponding (`Value.RaiseWrap.mbCorr`) and its visible borrows staying in place
    (`Value.RaiseWrap.visBack_m183A`). -/
theorem Env.PostWalkStepW.killCarry_m191A {Δ : TyVarCtx} {Γ : BC.LftCtx}
    {Tr : Nat → Lifetime → Prop} {Ω Ω' : Env} (hinv : Env.SimInvariantCore D Δ Γ Ω)
    (hfks : Env.FrozenKillStepsPreWrap D Δ Γ Ω) (h : Env.PostWalkStepW D Δ Γ Tr Ω Ω')
    {L Φ : Nat → Finset Lifetime} (hTr : ∀ d a, a ∈ L d → a ∉ Φ d → Tr d a)
    (hrev : Call.Env.RevealCarry D Δ (fun k => L k \ Φ k) Γ Ω Γ Ω') :
    Call.Env.KillCarry D Δ L Φ Γ Ω Γ Ω' := by
  obtain ⟨-, -, -, -, hh, ha, -⟩ := Env.PostWalkStep.carry hinv hfks (.inl h)
  obtain ⟨i, x, root, out, Q, T, n, αs, θ₀, τs, vs, vs', ηs, ζ, φ, P, c, lf, hget, -, hrK, hrw,
    hcr, -, -, -, -, -, -, hwK, rfl, -⟩ := h
  exact Env.killCarry_anchor_m191A hget hrK hwK hrw.mbCorr hrw.visBack_m183A hcr hh ha hTr hrev

/-- **The kill carry of a gated DEAD-RIGHT-F step, given the covers**: the step's anchor rewrite
    (`Env.PostWalkStepDRG.anchor_m191A`, the crossing fact rebuilt from the gate). -/
theorem Env.PostWalkStepDRG.killCarry_m191A {Δ : TyVarCtx} {Γ : BC.LftCtx}
    {Tr : Nat → Lifetime → Prop} {Ω Ω' : Env} (hinv : Env.SimInvariantCore D Δ Γ Ω)
    (hfks : Env.FrozenKillStepsPreWrap D Δ Γ Ω) (h : Env.PostWalkStepDRG D Δ Γ Tr Ω Ω')
    {L Φ : Nat → Finset Lifetime} (hTr : ∀ d a, a ∈ L d → a ∉ Φ d → Tr d a)
    (hrev : Call.Env.RevealCarry D Δ (fun k => L k \ Φ k) Γ Ω Γ Ω') :
    Call.Env.KillCarry D Δ L Φ Γ Ω Γ Ω' := by
  obtain ⟨-, -, -, -, hh, ha, -⟩ := Env.PostWalkStep.carry hinv hfks (.inr (.inl h))
  obtain ⟨i, x, root, out, Q, Pf, T, n, hd, τs, vs, vs', ηs, ζ, φ, hget, hrK, hwK, hmc, hvb, -,
    hcr, rfl⟩ := h.anchor_m191A
  exact Env.killCarry_anchor_m191A hget hrK hwK hmc hvb hcr hh ha hTr hrev

/-! ### The covers across a gated DEAD-RIGHT-F step -/

/-- **The covers across a gated DEAD-RIGHT-F step** (round m191A; the DEAD-RIGHT-F case of the open
    point `reveal` of the row `Env.WalkOpen.walkCarry_m139A`): the dead borrow `DMB(…, some C)` is
    written over the borrow `C` at a loan-spine path of the anchor's field; its only child, `C` at
    `bot`, is behind a forgettability source, and it has no hard initial lifetime; and the step
    itself asks that no node on the path (`P' <+: P`) has a hard initial lifetime (the
    `hardInitLfts = ∅` conjunct of `Env.FoldDeadRightAt`), which is the crossing premise `hcrossF`
    of `Call.Env.RevealCarry.insertAt_lsp_m191A`, for EVERY tracked family. -/
theorem Env.PostWalkStepDRG.revealCarry_m191A {Δ : TyVarCtx} {Γ : BC.LftCtx}
    {Tr : Nat → Lifetime → Prop} {Ω Ω' : Env} (hinv : Env.SimInvariantCore D Δ Γ Ω)
    (hfks : Env.FrozenKillStepsPreWrap D Δ Γ Ω) (h : Env.PostWalkStepDRG D Δ Γ Tr Ω Ω')
    (L : Nat → Finset Lifetime) : Call.Env.RevealCarry D Δ L Γ Ω Γ Ω' := by
  obtain ⟨-, -, -, -, hh, ha, -⟩ := Env.PostWalkStep.carry hinv hfks (.inr (.inl h))
  obtain ⟨i, hfd, -⟩ := h
  have hwf : Env.WellFormedAndLive D Δ Γ Ω := by
    simpa only [Env.consAnonList_nil] using hinv.core.wellFormedAndLive
  have hD : D.WellFormed := hwf.declsWf
  obtain ⟨x, root, out, Q, T, n, αs, θ₀, τs, vs, ηs, φ, k, hk, P, f', ℓ, α₀, α, τ_p_0, τ_p, w,
    β, τ'_p, τ'_c, hget, hQ, hrK, hwK, hP, hrN, hwP, hhard, -, -, -, -, rfl⟩ := hfd
  have hmem : (BC.Binder.named x, root) ∈ Ω.bindings := List.mem_of_getElem? hget
  have hl : Ω.lookup i = some root := by simp [Env.lookup, hget]
  have hwfK := Value.WellFormed.read_at_spine hrK (hwf.bindingsWf _ hmem) hQ
  obtain ⟨hwff, -⟩ := hwfK.foldedField hk
  exact Call.Env.RevealCarry.insertAt_lsp_m191A hD hk (.base hl hrK) (.base hl hwK rfl)
    (hwff.weak hD) hP hrN hwP
    (fun e c' he => by
      cases e with
      | bot =>
          simp only [Value.childAt, Option.some.injEq] at he
          exact ⟨rfl, he.symm⟩
      | var | deref | loan | cycle | field | ifThenElse => simp [Value.childAt] at he)
    (by simp [Value.hardInitLfts])
    (fun _ hb => by simp [Value.ForgetFreeAlong, Value.forgetSourceAt] at hb)
    (Env.hctx_congr (fun a => by rw [hh]) (fun q => by rw [ha]))
    (fun _ _ P' S y hS _ hy _ a ha' => by
      rw [hhard P' S y hS hy] at ha'
      exact absurd ha' (Finset.notMem_empty a))

/-! ### The step-quantified kill carry, dispatched by step kind -/

/-- **The kill carry of a walk step** (round m191A: moved from `Cleanup/WalkAL.lean`): at a gated
    DEAD-RIGHT-F step with no row (`Env.PostWalkStepDRG.killCarry_m191A` with the covers
    `Env.PostWalkStepDRG.revealCarry_m191A`); at a write step and an ARL-LIFT step the covers from
    the row `Env.WalkOpen.walkCarry_m139A` (its only remaining obligation) and the other components
    by `Env.PostWalkStepW.killCarry_m191A`, `Env.PostWalkStepAL_m140D.killCarry_m163B`. Round
    m298B (widening m295B's envelope): under RES-L (`Env.WalkResL_m298B`) the covers are proved at
    every write step but a VML leaf of a tracked `ρ` (`Env.PostWalkStepW.revealCarry_m298B`, any
    leaf, any chain) and at every ARL-LIFT step (`Env.PostWalkStepAL_m140D.revealCarry_m298B`,
    `Cleanup/WalkReveal298.lean`); the row is read only when RES-L fails or the step writes a
    tracked VML (`Env.WalkVmlTracked_m298B`). Round m312A (`reports/bc3-wA-m312.md`): under the
    carried fact `Env.TrackedFree_m312A` (and tracked lifetimes not hidden) the covers are proved
    at every W step (`Env.PostWalkStepW.revealCarry_m312A`: RES-L from the fact, and no tracked VML
    leaf by the step's clause `Env.WalkNamed_m312A`) and ARL-LIFT step; the row is read only when
    the fact fails at the step's source. Round m315B (`reports/bc3-wB-m315.md`): the fact and the
    untracked hidden lifetimes are TAKEN (`hnh`, `hTF`; B8 supplies them at every walk state, the
    fact threaded from the End's entry); the row `Env.WalkOpen.walkCarry_m139A` is no longer read
    here. Round m364A (round I2 of way I, `reports/bc3-wI-m357.md` cp. 4, m358C's
    `Env.PostWalkStep.walkCarry_m358C`): `hnh` and `hTF` are DROPPED — the W and ARL-LIFT steps are
    current-frame updates (their last conjunct, round I1), so their kill carry is
    `Call.Env.KillCarry.of_outFrames_eq` (as AW's); DRG keeps its proof. -/
theorem Env.PostWalkStep.walkCarry_m163B {Δ : TyVarCtx} {Γ : BC.LftCtx}
    {Tr : Nat → Lifetime → Prop} {Ω Ω' : Env} (hinv : Env.SimInvariantCore D Δ Γ Ω)
    (hfks : Env.FrozenKillStepsPreWrap D Δ Γ Ω) (h : Env.PostWalkStep D Δ Γ Tr Ω Ω')
    {L Φ : Nat → Finset Lifetime} (hTr : ∀ d a, a ∈ L d → a ∉ Φ d → Tr d a) :
    Call.Env.KillCarry D Δ L Φ Γ Ω Γ Ω' := by
  obtain ⟨-, -, -, -, hh, ha, -⟩ := Env.PostWalkStep.carry hinv hfks h
  have hcurC : (∃ i out, i < Ω.curFrame.bindings.length ∧ Ω' = Ω.update i out) →
      Call.Env.KillCarry D Δ L Φ Γ Ω Γ Ω' := fun ⟨i, out, hi, he⟩ => by
    subst he
    exact Call.Env.KillCarry.of_outFrames_eq (Env.outFrames_update_of_lt Ω i out hi)
      (fun a h' => by rw [hh] at h'; exact h') (fun p hp => by rw [ha]; exact hp)
      (Env.hctx_up_of_sub (Finset.Subset.refl _) (fun a ha' => .inl (by rw [hh]; exact ha'))
        (fun _ _ hl hnh => ⟨hl, fun h' => hnh (by rw [hh] at h'; exact h')⟩))
  rcases h with h | h | h | h | h | h | h
  · /- round m364A: a W step is a current-frame update -/
    exact hcurC h.cur_m364A
  · exact h.killCarry_m191A hinv hfks hTr (h.revealCarry_m191A hinv hfks _)
  · /- round m364A: an ARL-LIFT step is a current-frame update -/
    exact hcurC h.cur_m364A
  · /- round m332A: an AW step keeps the outer frames -/
    exact hcurC h.update
  · /- round m391A: a RAISE-DR step is a current-frame update -/
    exact hcurC h.cur_m364A
  · /- round m605B: an FF-NORM step is a current-frame update -/
    exact hcurC h.update
  · /- round m620A: an RC-W step is a current-frame update -/
    exact hcurC h.update

/-- **The `⊥`-leaf case (no chain) of row `Env.WalkOpen.walkCarry_m139A` at a walk write step,
    from RES-0** (round m241I, port m244B; the pattern of `Env.PostWalkStepDRG.revealCarry_m191A`):
    the `reveal` carry at the family `L \ Φ` across a write step whose leaf is a `⊥` written at a
    loan-spine path `P` of the field `k` of the anchor, given `Call.Env.ResUntracked_m241I L Φ Ω`
    (no live reservation of the frames read at depth `d` has a hard initial lifetime in
    `L d \ Φ d`; a crossed node with a hard initial lifetime on a loan spine is a live reservation,
    `Value.LoanSpineAlong.hardInitLfts_m83I`). At crate KRES this is the step the walk takes, at the
    family of the use (m241I cp. 1: the reservation's lifetimes are in `Φ_b 0`). -/
theorem Env.PostWalkStepW.revealCarry_botLeaf_m241I {Δ : TyVarCtx} {Γ : BC.LftCtx}
    {Tr : Nat → Lifetime → Prop} {Ω Ω' : Env} (hinv : Env.SimInvariantCore D Δ Γ Ω)
    (hfks : Env.FrozenKillStepsPreWrap D Δ Γ Ω) (hs : Env.PostWalkStepW D Δ Γ Tr Ω Ω')
    {T : String} {n : Nat} {τs : List BC.Ty} {vs : List Value} {ηs : List Lifetime}
    {ζ : Option Lifetime} {φ : Bool} {k : Nat} {τ_b : BC.Ty}
    {i : Nat} {x : String} {root out : Value} {Q : PathElems} {αs : List (Option Lifetime)}
    {θ₀ : BC.Ty} (hk : k < vs.length) {P : PathElems} {c f' : Value}
    (hget : Ω.bindings[i]? = some (.named x, root)) (hQ : root.FoldedSpineAlong Q)
    (hrK : Read root Q (.adt T n false (some (αs, θ₀)) τs vs ηs ζ φ))
    (hwK : Write root Q (.adt T n false (some (αs, θ₀)) τs (vs.set k f') ηs ζ φ) out)
    (hΩ : Ω' = Ω.update i out) (hP : vs[k].LoanSpineAlong false P) (hrc : Read vs[k] P c)
    (hwP : Write vs[k] P (.bot (some c) τ_b) f') {L Φ : Nat → Finset Lifetime}
    (hres : Call.Env.ResUntracked_m241I L Φ Ω) :
    Call.Env.RevealCarry D Δ (fun k => L k \ Φ k) Γ Ω Γ Ω' := by
  obtain ⟨-, -, -, -, hh, ha, -⟩ := Env.PostWalkStep.carry hinv hfks (.inl hs)
  have hwf : Env.WellFormedAndLive D Δ Γ Ω := by
    simpa only [Env.consAnonList_nil] using hinv.core.wellFormedAndLive
  have hD : D.WellFormed := hwf.declsWf
  have hmem : (BC.Binder.named x, root) ∈ Ω.bindings := List.mem_of_getElem? hget
  have hl : Ω.lookup i = some root := by simp [Env.lookup, hget]
  have hwfK := Value.WellFormed.read_at_spine hrK (hwf.bindingsWf _ hmem) hQ
  obtain ⟨hwff, -⟩ := hwfK.foldedField hk
  subst hΩ
  exact Call.Env.RevealCarry.outerWrapAt_res_m241I hD hk (.base hl hrK) (.base hl hwK rfl)
    (hwff.weak hD) hP hrc hwP (Env.hctx_congr (fun a => by rw [hh]) (fun q => by rw [ha])) hres

/-! ### The `⊥` leaf from RES-L and the step clause (NL) (m245I, port m244B) -/

namespace Call

section ResL

variable {Δ : TyVarCtx} {T : String} {n : Nat} {h : Option AdtHeader} {τs : List BC.Ty}
  {vs : List Value} {ηs : List Lifetime} {ζ : Option Lifetime} {φ : Bool} {k : Nat} {τ_b : BC.Ty}

/-- **(NL)**, the step clause RES-L needs: no live reservation crossed by the written path (a
    strict prefix of the leaf path, inside the anchor's field) is landed. State-local, no family.
    With (NL), RES-L says "no crossed live reservation is tracked". -/
def Env.WalkCrossedUnlanded_m245I (D : BC.DeclCtx) (Ω : Env) (root : Value) (Q : PathElems)
    (K : Value) (P : PathElems) : Prop :=
  ∀ P' S y, P = P' ++ S → S ≠ [] → Read K P' y → y.IsLiveRes →
    ∀ a ∈ y.hardInitLfts, ¬ root.LandedAt D Ω (Q ++ P') a

/-- **The `reveal` carry across an outer `⊥`-wrap along a loan spine of a fold's field, from
    RES-L and (NL)** (m241's `Env.RevealCarry.outerWrapAt_res_m241I` with the carrier that is true
    at crates KHR and KGB). -/
theorem Env.RevealCarry.outerWrapAt_resL_m245I {L Φ : Nat → Finset Lifetime} {Ξ : BC.LftCtx}
    {Ω Ω' : Env} {p : Nat} {x : String} {root : Value} {Q P : PathElems} {c f' : Value}
    (hD : D.WellFormed) (hk : k < vs.length)
    (hget : Ω.bindings[p]? = some (.named x, root))
    (hrK : Read root Q (.adt T n false h τs vs ηs ζ φ))
    (hw : EnvWrite Ω ⟨p, Q⟩ (.adt T n false h τs (vs.set k f') ηs ζ φ) Ω')
    (hwfv : vs[k].WeakWellFormed D Δ) (hP : vs[k].LoanSpineAlong false P)
    (hrc : Read vs[k] P c) (hwP : Write vs[k] P (.bot (some c) τ_b) f')
    (hW : Env.hctx Ξ.thaw Ω' = Env.hctx Ξ.thaw Ω)
    (hres : Call.Env.ResLanded_m245I D L Φ Ω)
    (hnl : Env.WalkCrossedUnlanded_m245I D Ω root Q (.adt T n false h τs vs ηs ζ φ)
      (.field k :: P)) :
    Call.Env.RevealCarry D Δ (fun k => L k \ Φ k) Ξ Ω Ξ Ω' :=
  Call.Env.RevealCarry.outerWrapAt_lsp hD hk (.base (by simp [Env.lookup, hget]) hrK) hw hwfv hP
    hrc hwP hW
    fun d hd P' S y hS hSn hy _ a ha hmem => by
      obtain ⟨ℓ, α₀, α, τ_p, c', vis, β₀, β, τ_f, ts, rfl, hor⟩ :=
        Value.LoanSpineAlong.hardInitLfts_m83I (hS ▸ hP) hSn hy a ha
      have hyK : Read (Value.adt T n false h τs vs ηs ζ φ) (.field k :: P')
          (.resLoan true ℓ α₀ α τ_p c' vis β₀ β τ_f ts) :=
        Read.cons_iff.mpr ⟨vs[k], by simp [Value.childAt, hk], hy⟩
      obtain ⟨haL, haΦ⟩ := Finset.mem_sdiff.mp hmem
      have hland := hres d p x root _ ℓ α₀ α τ_p c' vis β₀ β τ_f ts hd hget (hrK.append hyK) a hor
        haL haΦ
      exact hnl (.field k :: P') S _ (by rw [hS]; rfl) hSn hyK trivial a ha hland

/-- `Env.PostWalkStepW` with the clause (NL) next to (S) (`Env.WalkSpineOkL_m30w3`). Round m298B:
    with `Env.PostWalkStepW`'s new clause `Env.WalkPathUnburied_m298B` (after `Env.CrossedUnburied`).
    Round m364A: with `Env.PostWalkStepW`'s new last conjunct (the binding in the current frame). -/
def Env.PostWalkStepWNL_m245I (D : BC.DeclCtx) (Δ : TyVarCtx) (Γ : BC.LftCtx)
    (Tr : Nat → Lifetime → Prop) (Ω Ω' : Env) : Prop :=
  ∃ (i : Nat) (x : String) (root out : Value) (Q : PathElems) (T : String) (n : Nat)
    (αs : List (Option Lifetime)) (θ₀ : BC.Ty) (τs : List BC.Ty) (vs vs' : List Value)
    (ηs : List Lifetime) (ζ : Option Lifetime) (φ : Bool) (P : PathElems) (c : Value)
    (lf : Value.WrapLeaf),
    Ω.bindings[i]? = some (.named x, root) ∧ root.FoldedSpineAlong Q ∧
    Read root Q (.adt T n false (some (αs, θ₀)) τs vs ηs ζ φ) ∧
    Value.RaiseWrap D Δ (Env.hctx Γ Ω) (Value.alphaAt (Env.hctx Γ Ω) ∅ root Q)
      (.adt T n false (some (αs, θ₀)) τs vs ηs ζ φ) (.adt T n false (some (αs, θ₀)) τs vs' ηs ζ φ)
      P c lf ∧
    Value.WalkCrossTracked D Δ (Env.hctx Γ Ω) (Env.WalkGate D Γ Tr Ω i root Q)
      (.adt T n false (some (αs, θ₀)) τs vs ηs ζ φ) (.adt T n false (some (αs, θ₀)) τs vs' ηs ζ φ)
      P ∧
    Env.WalkLeafOk Γ Ω i lf ∧ Env.WalkLeafEncl_m286C Ω i root (Q ++ P) lf ∧
    Env.WalkSpineOkL_m30w3 Γ Ω i (.adt T n false (some (αs, θ₀)) τs vs ηs ζ φ) P lf ∧
    Env.CrossedUnburied D Ω i root (Q ++ P) ∧
    Env.WalkPathUnburied_m298B D Ω i root (Q ++ P) (∀ τ, lf ≠ .bot τ) ∧
    Env.WalkNamed_m312A D Ω i root out (Q ++ P) lf c ∧
    Env.WalkCrossedUnlanded_m245I D Ω root Q (.adt T n false (some (αs, θ₀)) τs vs ηs ζ φ) P ∧
    Write root Q (.adt T n false (some (αs, θ₀)) τs vs' ηs ζ φ) out ∧ Ω' = Ω.update i out ∧
    i < Ω.curFrame.bindings.length

/-- The step with (NL) is a walk write step. -/
theorem Env.PostWalkStepWNL_m245I.toW {Γ : BC.LftCtx} {Tr : Nat → Lifetime → Prop} {Ω Ω' : Env}
    (h : Env.PostWalkStepWNL_m245I D Δ Γ Tr Ω Ω') : Env.PostWalkStepW D Δ Γ Tr Ω Ω' := by
  obtain ⟨i, x, root, out, Q, T, n, αs, θ₀, τs, vs, vs', ηs, ζ, φ, P, c, lf, h1, h2, h3, h4, h5,
    h6, he, h7, h8, hu, hnm, -, h9, h10, h11⟩ := h
  exact ⟨i, x, root, out, Q, T, n, αs, θ₀, τs, vs, vs', ηs, ζ, φ, P, c, lf, h1, h2, h3, h4, h5,
    h6, he, h7, h8, hu, hnm, h9, h10, h11⟩

end ResL

end Call

end BorrowCheck.LLBCA

end
