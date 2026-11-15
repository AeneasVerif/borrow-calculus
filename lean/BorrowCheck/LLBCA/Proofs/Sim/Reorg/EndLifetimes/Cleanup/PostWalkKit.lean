module

public import BorrowCheck.LLBCA.Proofs.Sim.Reorg.EndLifetimes.Cleanup.PostWalkChain
public import BorrowCheck.LLBCA.Proofs.Sim.Reorg.EndLifetimes.Cleanup.PostWalkP3D
public import BorrowCheck.LLBCA.Proofs.Sim.Reorg.EndLifetimes.Cleanup.WalkMeasureArl

/-!
# The post-phase walk with leaves and chains: progress and kit (designs R27.36 §2.6, R27.37 §3)

`Env.postWalk_progress_TODO` restates `Env.postWrapWalk_progress_TODO` (FALSE as stated: crates
CNM, CNMD, CNMW, CNME of `reports/bc3-inv-wrapraise.md` need a raise of inner headers, crate
InvPGWLB of `reports/bc3-inv-pgw.md` a wrap through a type-level loan layer, crate AtkPGWP1 of
`reports/bc3-atk-pgw.md` a VML leaf) over the walk `Env.PostWalkStep`, with the landing trigger
`Env.LandingTrigger` (R27.37 §3): a live mutable borrow below an outer landing slot of the phase,
on a folded spine, outside activated content, below no forgettability source.

`Env.postPhaseWalk_walk` builds the walk (termination on `Env.openMbCount`), `Env.postPhaseWalk_kit`
packages it for `Call/Framing/Refinement/MetadataChoice.lean`. Round 40: the old pipeline
(`Env.postPhaseWrap_kit`, `Env.postWrapWalk_progress_TODO`, `Env.PostWrapStep`) is deleted.
Proof-only.
-/

@[expose] public section

namespace BorrowCheck.LLBCA

variable {D : BC.DeclCtx}

/-- Proof-only: **an outer landing slot of the phase** (design R27.37 §3): a mutable loan of
    initial lifetime `α₀` at `P` of a named binding outside the current frame of the End's entry
    `Ω₀`, gone at `Ω` (given back). -/
def Env.LandingSlot (Ω₀ Ω : Env) (i : Nat) (P : PathElems) (α₀ : Lifetime) : Prop :=
  Ω₀.curFrame.bindings.length ≤ i ∧ ∃ (x : String) (r₀ r : Value),
    Ω₀.bindings[i]? = some (.named x, r₀) ∧ Ω.bindings[i]? = some (.named x, r) ∧
    r₀.LoanAt P α₀ ∧ ¬ r.LoanAt P α₀

/-- Proof-only: **the landing trigger** (design R27.37 §3): a live mutable borrow below an outer
    landing slot on a folded spine, outside the content of an activated reserved node (R-ARL), below
    no forgettability source. It subsumes `Env.WrapArrivalTrigger` (argued, R27.37 §2.3). -/
def Env.LandingTrigger (Ω₀ Ω : Env) : Prop :=
  ∃ (i : Nat) (P : PathElems) (α₀ : Lifetime) (S : PathElems) (x : String) (root : Value)
    (ℓ : LoanId) (a₀ a : Lifetime) (τ_p_0 τ_p : BC.Ty) (w : Value),
    Env.LandingSlot Ω₀ Ω i P α₀ ∧ Ω.bindings[i]? = some (.named x, root) ∧
    root.FoldedSpineAlong P ∧ ¬ root.InArlArbContent P ∧
    Read root (P ++ S) (.mutBorrow ℓ a₀ (some a) τ_p_0 τ_p w) ∧ root.ForgetFreeAlong (P ++ S)

/-! ### The lexicographic measure of a walk step (F6″ §9.3.5) -/

/-- The measures of a folded value with a rewritten field, from the field's. -/
theorem Value.counts_adt_set {T : String} {n : Nat} {h : Option AdtHeader}
    {τs τs' : List BC.Ty} {vs : List Value} {ηs : List Lifetime} {ζ : Option Lifetime}
    {φ : Bool} {k : Nat} (hk : k < vs.length) {f' : Value} :
    (f'.rlFreeCount ≤ vs[k].rlFreeCount →
      (Value.adt T n false h τs' (vs.set k f') ηs ζ φ).rlFreeCount ≤
        (Value.adt T n false h τs vs ηs ζ φ).rlFreeCount) ∧
    (f'.rlFreeCount < vs[k].rlFreeCount →
      (Value.adt T n false h τs' (vs.set k f') ηs ζ φ).rlFreeCount <
        (Value.adt T n false h τs vs ηs ζ φ).rlFreeCount) ∧
    (f'.openMbCount = vs[k].openMbCount →
      (Value.adt T n false h τs' (vs.set k f') ηs ζ φ).openMbCount =
        (Value.adt T n false h τs vs ηs ζ φ).openMbCount) := by
  have h₁ := Values.openMbCount_set (x := f') (List.getElem?_eq_getElem hk)
  have h₂ := Values.rlFreeCount_set (x := f') (List.getElem?_eq_getElem hk)
  simp only [Value.openMbCount, Value.rlFreeCount]
  exact ⟨fun _ => by omega, fun _ => by omega, fun _ => by omega⟩

/-- **A raise adds no free live reservation; a de-reservation, and an ARL wrap of a holder of a
    live reservation, remove one and keep the open mutable borrows** (F6″ Q1-7; rounds 47–48:
    `Value.rlFreeCount` does not count the reservation an ARL holds). Every leaf write is along a
    loan spine (`Write.rlFreeCount_add`). -/
theorem Value.RaiseWrap.counts {Δ : TyVarCtx} {Γ : BC.LftCtx} {Α : BC.LftSet}
    {K K' c : Value} {P : PathElems} {lf : Value.WrapLeaf}
    (h : Value.RaiseWrap D Δ Γ Α K K' P c lf) :
    K'.rlFreeCount ≤ K.rlFreeCount ∧
      (lf.IsRes ∨ lf.IsArl →
        K'.openMbCount = K.openMbCount ∧ K'.rlFreeCount < K.rlFreeCount) := by
  induction h with
  | leafBot hk _ _ _ _ hP hrc hwP =>
      have h1 := hwP.rlFreeCount_add (.inr hP) hrc
      simp only [Value.rlFreeCount] at h1
      exact ⟨(Value.counts_adt_set hk).1 (by omega), fun hw => by
        rcases hw with hw | hw
        · exact hw.elim
        · exact hw.elim⟩
  | leafVml hk _ _ _ _ hP hrN hwP =>
      have h1 := hwP.rlFreeCount_add (.inr hP) hrN
      simp only [Value.rlFreeCount] at h1
      exact ⟨(Value.counts_adt_set hk).1 (by omega), fun hw => by
        rcases hw with hw | hw
        · exact hw.elim
        · exact hw.elim⟩
  | leafRes hk _ _ _ _ hP hrc hwP =>
      obtain ⟨hb, hnv⟩ := hP.botVml
      have h1 := hwP.rlFreeCount_add (.inr hP) hrc
      have h2 := hwP.openMbCount_add hrc hb hnv
      simp only [Value.rlFreeCount, Value.openMbCount] at h1 h2
      exact ⟨(Value.counts_adt_set hk).1 (by omega),
        fun _ => ⟨(Value.counts_adt_set hk).2.2 (by omega), (Value.counts_adt_set hk).2.1
          (by omega)⟩⟩
  | @leafArl _ _ _ _ _ _ _ _ _ _ _ _ hk _ N _ _ _ _ _ _ _ _ _ _ hP hrN hwP _ _ _ hN =>
      obtain ⟨hb, hnv⟩ := hP.botVml
      have h1 := hwP.rlFreeCount_add (.inr hP) hrN
      have h2 := hwP.openMbCount_add hrN hb hnv
      have h3 := Value.holdBit_le N
      have h4 := Value.holdBit_of_holds hN
      simp only [Value.rlFreeCount, Value.openMbCount] at h1 h2
      exact ⟨(Value.counts_adt_set hk).1 (by omega), fun _ =>
        ⟨(Value.counts_adt_set hk).2.2 (by omega), (Value.counts_adt_set hk).2.1 (by omega)⟩⟩
  | step hk _ _ _ _ hR hrK₁ _ hwR _ _ ih =>
      obtain ⟨hb, hnv⟩ := hR.botVml
      have h1 := hwR.rlFreeCount_add (.inr hR) hrK₁
      have h2 := hwR.openMbCount_add hrK₁ hb hnv
      obtain ⟨ih₁, ih₂⟩ := ih
      refine ⟨(Value.counts_adt_set hk).1 (by omega), fun hw => ?_⟩
      obtain ⟨ih₃, ih₄⟩ := ih₂ hw
      exact ⟨(Value.counts_adt_set hk).2.2 (by omega), (Value.counts_adt_set hk).2.1 (by omega)⟩

/-- **A raise decreases the lexicographic measure** `(openMbCount, rlFreeCount)` (F6″ §9.3.5,
    round 47): a wrapping leaf over an open mutable borrow decreases the first component
    (`Value.RaiseWrap.openMbCount_lt`), a de-reservation or an ARL wrap (of a holder of a live
    reservation, `leafArl`'s premise) the second, keeping the first. -/
theorem Value.RaiseWrap.lex_lt {Δ : TyVarCtx} {Γ : BC.LftCtx} {Α : BC.LftSet}
    {K K' c : Value} {P : PathElems} {lf : Value.WrapLeaf}
    (h : Value.RaiseWrap D Δ Γ Α K K' P c lf) (hm : lf.IsWrap → c.HasOpenMb) :
    Prod.Lex (· < ·) (· < ·) (K'.openMbCount, K'.rlFreeCount) (K.openMbCount, K.rlFreeCount) := by
  by_cases hw : lf.IsWrap
  · exact .left _ _ (h.openMbCount_lt (hm hw) hw)
  · have hra : lf.IsRes ∨ lf.IsArl := by
      cases lf with
      | bot => exact absurd trivial hw
      | vml => exact absurd trivial hw
      | res => exact .inl trivial
      | arl => exact .inr trivial
    obtain ⟨he, hl⟩ := h.counts.2 hra
    rw [he]
    exact .right _ hl

/-- **A walk write decreasing the anchor's lexicographic measure decreases the environment's**
    (the anchor is reached along a folded spine, off a `⊥` and off a VML; a folded value is no
    live reservation, so the write is additive for `Value.rlFreeCount`). -/
theorem Env.walkWrite_lex_lt {Ω : Env} {i : Nat} {x : String} {root out : Value}
    {Q : PathElems} {T : String} {n : Nat} {hd hd' : Option AdtHeader} {τs τs' : List BC.Ty}
    {vs vs' : List Value} {ηs ηs' : List Lifetime} {ζ ζ' : Option Lifetime} {φ φ' : Bool}
    (hget : Ω.bindings[i]? = some (.named x, root)) (hQ : root.FoldedSpineAlong Q)
    (hrK : Read root Q (.adt T n false hd τs vs ηs ζ φ))
    (hwK : Write root Q (.adt T n false hd' τs' vs' ηs' ζ' φ') out)
    (hlt : Prod.Lex (· < ·) (· < ·)
      ((Value.adt T n false hd' τs' vs' ηs' ζ' φ').openMbCount,
        (Value.adt T n false hd' τs' vs' ηs' ζ' φ').rlFreeCount)
      ((Value.adt T n false hd τs vs ηs ζ φ).openMbCount,
        (Value.adt T n false hd τs vs ηs ζ φ).rlFreeCount)) :
    Prod.Lex (· < ·) (· < ·) ((Ω.update i out).openMbCount, (Ω.update i out).rlFreeCount)
      (Ω.openMbCount, Ω.rlFreeCount) := by
  have h1 := hwK.openMbCount_add hrK (Value.FoldedSpineAlong.var_bot_not_mem hQ).2 hQ.noVml
  have h2 := hwK.rlFreeCount_add (.inl fun old hr => by
    obtain rfl := Read.det hr hrK
    rfl) hrK
  have h3 := Env.rlFreeCount_update (out := out) hget
  rcases Prod.lex_def.mp hlt with hlt | ⟨he, hlt⟩
  · exact .left _ _ (Env.openMbCount_update_lt hget (by omega))
  · rw [Env.openMbCount_update_eq hget (by simp only at he; omega)]
    exact .right _ (by simp only at hlt; omega)

/-- TODO(selfref): **a state of the post-phase walk is done or makes progress** (designs R27.36
    §2.6, R27.37 §3, with the fixes of `reports/bc3-atk-r2736.md` and `reports/bc3-atk-r2737.md`;
    restates `Env.postWrapWalk_progress_TODO`, FALSE as stated). At every state `Ω₁` reached from
    the closing drop by any sequence of walk steps (`Env.PostWalkStep`: ⊥ or VML leaves, chain
    raises, F6″ de-reservations), if `Env.WrapDone` fails or an arrival trigger
    (`Env.WrapArrivalTrigger`) or a landing trigger (`Env.LandingTrigger`) remains, a walk step
    wraps a live mutable borrow (`Env.openMbCount` decreases) or de-reserves a live reservation
    keeping the open borrows (`Env.rlFreeCount` decreases; F6″ §9.3.5, the value-level fact is
    `Value.RaiseWrap.lex_lt`).
    Proof route (not mechanized):
    * site existence: by the landing lemma (`Env.outerLanding_cover`, R27.37 §2, from
      `loans_landed` with the Z0 disjunct), the trigger lies below a ⊥ that the landing walk of an
      anchor's assigned type reaches, possibly through type-level loan layers; the site lemma
      `Env.landingSite` takes the **outermost** witness (`Value.BelowBotD.outermost`,
      atk-r2737 Y4/Y9) and dispatches at its first type-level `mut_loan ρ`: RightForget at a
      frozen or (enclosed, `Env.hiddenLayer_enclosed` — round 44, `reports/bc3-inv-p3drest.md`
      R1: in the **direct** form, a fold enclosing the leaf hides `ρ` itself,
      `Env.InsideFoldedHiding`; proof route its §1, P3R-1) hidden `ρ` gives a `leafVml`, a live
      layer or a dead `ρ` passes (`leafBot`, its field type walked by `Value.StructAtD D true` along a
      loan-spine path), and the chain's `adt` steps give the raises to the assigned headers
      (`Env.deepBot_chain`; valid, fix W1). Round 40 (`reports/bc3-atk-walkspine.md` §1.3,
      crate `AtkWS.act_bot`): a live `RL(true)` typed down to a `mut_loan ρ` (activation) is
      crossed by `Value.StructAtD`. F6″ dispatch (`reports/bc3-design-f6b.md` §9.3.2) at the first
      **named** type-level `mut_loan ρ σ` on the outermost witness, at node `N`: RightForget →
      `leafVml`; Right over `N` with `Forgettable(true, N.toBC)` → `leafVml` (F-WKC4, by
      `Subtype.mono` and `Ctx.Le.kill_self`); Right over a non-forgettable `N` → descend (residue
      R-NF; its residue `rightLayerChain` deleted round 59 with TU-D); activation at a live
      `RL(true)`
      (`BC.SubtypeTF.resLoan_mutLoan_inv_ws`'s third case) → `leafRes` (`leafArl` when
      `filterLe ≠ ∅`; round 47: both lower `Env.rlFreeCount`, `Value.RaiseWrap.lex_lt`).
      `∅` layers are passed (D1). A chain raise goes to exactly the parent crossing walk's
      assigned arguments (F-WKC3′); the step's crossed borrows are unburied
      (`Env.CrossedUnburied`, F-CK2 of `reports/bc3-atk-cnmk.md`: owed here, from the globally
      outermost witness `Value.BelowBotD.outermostGlobal`, CK-7; the former residue R-CNMK
      `crossedGatedProgress` is refuted, F-CK1);
    * the gate (`Env.WalkGate`): deep anchors by `Env.deepCrossFact` (after F1), (O)-class by TU,
      the dead hidden slice by `Call.Env.WrapCrossHAt`; on the outermost witness a `leafVml` crosses
      no subject (`Env.leafVml_crossesNoSubject`, atk-r2737 Y7);
    * order independence: (O)/(R) kept by the gate, defects monotone (a ⊥ or VML write only
      removes subjects), sites persist (`Forgettable.replace_bot`, `Forgettable.replace_vml`);
    * the kill-step halves of the arrivals at the landing write: `Env.killAtView_of_write`
      (atk-r2737 Y12; not `killStep_or_live`, which is a tautology at a live view).
    Premises (round 37, `reports/bc3-inv-walkcarry.md` §3.1, `reports/bc3-atk-walkcarry.md` §5):
    `hgroup` (a dying `α₀` is not frozen, so the landing slot is in I2's outer clause; WC14),
    `loans_landed` **at the End's entry `Ω₀`** (`hll₀`; at `Ω₁` it says nothing about a landing
    slot, WC9), read with `Value.BelowBotD.persist` along the phase and the walk — to be taken from
    `hinv` once the `sim_inv` field lands (base235; with the Z0 disjunct, without which it is FALSE
    on crate InvFH8 and this statement is vacuous), and P3D at the current walk state (`hP3₁`, the
    gate's (O) slice). Round 40: `Env.WalkSpineOk` is owed at outer-frame anchors only; its strict
    part there (the hard initial lifetimes of a crossed `RL(true)`) is to come from `loans_landed`
    extended to `RL(true)` hard lifetimes (w2) and `Value.BelowBotD.persist` with the global
    outermost witness — an obligation of this statement until then. Round 37: R-ITE and R-LOAN were
    reachable under the former `Value.BoxBorrowAlong` walk paths (crates CNMI, CNML of
    `reports/bc3-atk-walkcarry.md`, the statement FALSE as stated); the walk now follows
    `Value.LoanSpineAlong false` paths and the leaf's field type is walked by
    `Value.StructAtD D true`, so both crates have a step (atk §2, §3). Residues (UNKNOWN): R-live
    (G-17); R-ARL (landing slots landed only through activated content); R-HRF, narrowed to
    RightForget at a live, non-hidden, non-frozen `ρ` on the outermost witness (TRUE-argued
    vacuous, inv-walkcarry §3.2). **Verdict: UNKNOWN**, TRUE-argued modulo R-live and R-ARL.
    Round 59 (K11″ D8, K-WALK; `reports/bc3-atk-k11c.md` C9): P3D at the current walk state is
    `Env.P3DNext` (`hP3₁`, at the hidden-closed context `Γh`), and a subject still below a pending
    realization site (`¬ Env.NoPendingSubject`) is a trigger: the walk realizes that site next
    (F6″ dispatch); the measure is the existing lex pair (C9: `leafArl` lowers neither component,
    unchanged by K11″). Round m5 (w3, Route A′ of `reports/bc3-inv-siteinside-m4.md`): a walk step
    now carries the walk order `Env.WalkNoSiteAbove` (no pending RightForget or activation site,
    `Value.PendingSiteRA`, strictly above a position the step writes), so this statement owes the
    **outermost-site-first** dispatch: a candidate leaf or chain below such a site is replaced by
    the step realizing the outermost one (a VML leaf at a RightForget site — the site's
    `SubtypeTF (mutLoan ρ σ) τQ` inverted to the type-level `mut_loan` the leaf's field-type walk
    stops at, `Forgettable(true, N)` and `LftLive ρ` from the site, `WalkLeafOk`'s
    frozen-or-hidden `ρ` as for every VML dispatch; a de-reservation or an ARL wrap at an
    activation site, the existing F6″ dispatch). Dead-Right and dead-borrow-type sites are not in
    the order (no step realizes them). Verdict unchanged: **UNKNOWN**, TRUE-argued modulo R-live,
    R-ARL and the realizability of the outermost RightForget site (the inversion above, not
    mechanized). -/
theorem Env.postWalk_progress_TODO {Δ : TyVarCtx} {Γ : BC.LftCtx} {Φ : Nat → Finset Lifetime}
    {Alpha : Finset Lifetime} {Ω₀ Ω_b Ω_f Ω : Env} {Ω'_r : BC.Env} {Γh : BC.LftCtx}
    (hinv : Env.SimInvariant D Δ Γ [] Ω₀)
    (hbatch : ShrEnvEnd (Env.hctx (Γ.kill Alpha) Ω₀) Ω₀ Ω_b)
    (hsteps : ReorgEnd.Checked D Δ (Env.hctx (Γ.kill Alpha) Ω₀) Ω_b Ω_f)
    (hinvf : Env.ReorgInvariant D Δ Γ Alpha Ω'_r Ω_f)
    (hend : Env.EndLifetimes D (Γ.kill Alpha) Ω_f Ω)
    (hw : Env.WellFormedAndLive D Δ (Γ.endLifetimes Alpha) Ω true)
    (hd : Env.AnonDroppable D Δ (Env.hctx (Γ.endLifetimes Alpha) Ω) Ω) (hc : Ω.ClosedCycles)
    (hacyc : Ω.BorrowDepAcyclic) (hhw : Env.HiddenWf (Γ.endLifetimes Alpha) Ω)
    (hf : Env.OuterFrozen (Γ.endLifetimes Alpha) Ω)
    (hp : Env.OuterPinned (Γ.endLifetimes Alpha) Ω)
    (hpl : Env.PinnedLinks D Δ (Γ.endLifetimes Alpha) Ω)
    (horc : Env.OuterRevealedCovered D Δ (Γ.endLifetimes Alpha) Ω.dropDeadHidden)
    (hac : Env.AnchorsContained (Γ.endLifetimes Alpha) Ω)
    (hvf : Env.VarPayloadsFrozen (Γ.endLifetimes Alpha) Ω)
    {Ω₁ : Env}
    (hreach : Relation.ReflTransGen (Env.PostWalkStep D Δ (Γ.endLifetimes Alpha)
        (fun k a => a ∈ Γ.frozen ∧ a ∉ Φ k)) Ω.dropDeadHidden Ω₁)
    (hnd : ¬ Env.WrapDone D Δ (Γ.endLifetimes Alpha) Ω₁ ∨
      Env.WrapArrivalTrigger D Γ (Γ.endLifetimes Alpha) Ω₀ Ω₁ ∨ Env.LandingTrigger Ω₀ Ω₁ ∨
      ¬ Env.NoPendingSubject D Δ Γh (fun _ => (Γ.endLifetimes Alpha).live) (fun _ => Γ.frozen) Ω₁)
    (hgroup : BC.NoOutliveFrozen Γ Alpha) (hll₀ : Env.LoansLanded D Γ Ω₀)
    (hP3₁ : Env.P3DNext D Δ Γh (fun _ => (Γ.endLifetimes Alpha).live) (fun _ => Γ.frozen) Ω₁) :
    ∃ Ω₂, Env.PostWalkStep D Δ (Γ.endLifetimes Alpha)
        (fun k a => a ∈ Γ.frozen ∧ a ∉ Φ k) Ω₁ Ω₂ ∧
      Prod.Lex (· < ·) (· < ·) (Ω₂.openMbCount, Ω₂.rlFreeCount)
        (Ω₁.openMbCount, Ω₁.rlFreeCount) := by
  sorry

/-- **The post-phase walk exists** (`Env.walk_of_progressLex` on `(Env.openMbCount,
    Env.rlFreeCount)`, F6″ §9.3.5: a `leafRes` and an ARL wrap lower the second; each state not
    done making progress by `Env.postWalk_progress_TODO`): at its end `Env.WrapDone` holds, no
    arrival or landing trigger remains, and (round 59, K11″ D8) no subject of `Env.P3DNext` is
    still below a pending site (`Env.NoPendingSubject`). -/
theorem Env.postPhaseWalk_walk {Δ : TyVarCtx} {Γ : BC.LftCtx} {Φ : Nat → Finset Lifetime}
    {Alpha : Finset Lifetime} {Ω₀ Ω_b Ω_f Ω : Env} {Ω'_r : BC.Env} {Γh : BC.LftCtx}
    (hinv : Env.SimInvariant D Δ Γ [] Ω₀)
    (hbatch : ShrEnvEnd (Env.hctx (Γ.kill Alpha) Ω₀) Ω₀ Ω_b)
    (hsteps : ReorgEnd.Checked D Δ (Env.hctx (Γ.kill Alpha) Ω₀) Ω_b Ω_f)
    (hinvf : Env.ReorgInvariant D Δ Γ Alpha Ω'_r Ω_f)
    (hend : Env.EndLifetimes D (Γ.kill Alpha) Ω_f Ω)
    (hw : Env.WellFormedAndLive D Δ (Γ.endLifetimes Alpha) Ω true)
    (hd : Env.AnonDroppable D Δ (Env.hctx (Γ.endLifetimes Alpha) Ω) Ω) (hc : Ω.ClosedCycles)
    (hacyc : Ω.BorrowDepAcyclic) (hhw : Env.HiddenWf (Γ.endLifetimes Alpha) Ω)
    (hf : Env.OuterFrozen (Γ.endLifetimes Alpha) Ω)
    (hp : Env.OuterPinned (Γ.endLifetimes Alpha) Ω)
    (hpl : Env.PinnedLinks D Δ (Γ.endLifetimes Alpha) Ω)
    (horc : Env.OuterRevealedCovered D Δ (Γ.endLifetimes Alpha) Ω.dropDeadHidden)
    (hac : Env.AnchorsContained (Γ.endLifetimes Alpha) Ω)
    (hvf : Env.VarPayloadsFrozen (Γ.endLifetimes Alpha) Ω)
    (hgroup : BC.NoOutliveFrozen Γ Alpha) (hll₀ : Env.LoansLanded D Γ Ω₀)
    (hP3 : ∀ Ω₁, Relation.ReflTransGen (Env.PostWalkStep D Δ (Γ.endLifetimes Alpha)
        (fun k a => a ∈ Γ.frozen ∧ a ∉ Φ k)) Ω.dropDeadHidden Ω₁ →
      Env.P3DNext D Δ Γh (fun _ => (Γ.endLifetimes Alpha).live) (fun _ => Γ.frozen) Ω₁) :
    ∃ Ω_w, Relation.ReflTransGen
        (Env.PostWalkStep D Δ (Γ.endLifetimes Alpha)
          (fun k a => a ∈ Γ.frozen ∧ a ∉ Φ k))
        Ω.dropDeadHidden Ω_w ∧
      Env.WrapDone D Δ (Γ.endLifetimes Alpha) Ω_w ∧
      Env.WrapDoneArrivals D Γ (Γ.endLifetimes Alpha) Ω₀ Ω_w ∧ ¬ Env.LandingTrigger Ω₀ Ω_w ∧
      Env.NoPendingSubject D Δ Γh (fun _ => (Γ.endLifetimes Alpha).live) (fun _ => Γ.frozen)
        Ω_w := by
  obtain ⟨Ω_w, hw, hd, hna, hnl, hnp⟩ := Env.walk_of_progressLex
    (I := fun Ω₁ => Relation.ReflTransGen (Env.PostWalkStep D Δ (Γ.endLifetimes Alpha)
        (fun k a => a ∈ Γ.frozen ∧ a ∉ Φ k)) Ω.dropDeadHidden Ω₁)
    (Done := fun Ω₁ => Env.WrapDone D Δ (Γ.endLifetimes Alpha) Ω₁ ∧
      ¬ Env.WrapArrivalTrigger D Γ (Γ.endLifetimes Alpha) Ω₀ Ω₁ ∧ ¬ Env.LandingTrigger Ω₀ Ω₁ ∧
      Env.NoPendingSubject D Δ Γh (fun _ => (Γ.endLifetimes Alpha).live) (fun _ => Γ.frozen)
        Ω₁)
    (fun Ω₁ => (Ω₁.openMbCount, Ω₁.rlFreeCount)) (fun Ω₁ hreach => by
      by_cases hdone : Env.WrapDone D Δ (Γ.endLifetimes Alpha) Ω₁ ∧
          ¬ Env.WrapArrivalTrigger D Γ (Γ.endLifetimes Alpha) Ω₀ Ω₁ ∧
          ¬ Env.LandingTrigger Ω₀ Ω₁ ∧
          Env.NoPendingSubject D Δ Γh (fun _ => (Γ.endLifetimes Alpha).live)
            (fun _ => Γ.frozen) Ω₁
      · exact .inl hdone
      · refine .inr ?_
        have hnd : ¬ Env.WrapDone D Δ (Γ.endLifetimes Alpha) Ω₁ ∨
            Env.WrapArrivalTrigger D Γ (Γ.endLifetimes Alpha) Ω₀ Ω₁ ∨
            Env.LandingTrigger Ω₀ Ω₁ ∨
            ¬ Env.NoPendingSubject D Δ Γh (fun _ => (Γ.endLifetimes Alpha).live)
              (fun _ => Γ.frozen) Ω₁ := by
          by_cases h₁ : Env.WrapDone D Δ (Γ.endLifetimes Alpha) Ω₁
          · by_cases h₂ : Env.WrapArrivalTrigger D Γ (Γ.endLifetimes Alpha) Ω₀ Ω₁
            · exact .inr (.inl h₂)
            · by_cases h₃ : Env.LandingTrigger Ω₀ Ω₁
              · exact .inr (.inr (.inl h₃))
              · exact .inr (.inr (.inr fun h₄ => hdone ⟨h₁, h₂, h₃, h₄⟩))
          · exact .inl h₁
        obtain ⟨Ω₂, hs, hlt⟩ := Env.postWalk_progress_TODO hinv hbatch hsteps hinvf hend hw
          hd hc hacyc hhw hf hp hpl horc hac hvf hreach hnd hgroup hll₀ (hP3 Ω₁ hreach)
        exact ⟨Ω₂, hs, hreach.tail hs, hlt⟩)
    Ω.dropDeadHidden .refl
  exact ⟨Ω_w, hw, hd, Env.WrapDoneArrivals.of_not_trigger hna, hnl, hnp⟩

/-- A property of environments kept by every step of the post-phase walk (`Env.PostWalkStep`,
    any tracked family): `Env.postPhaseWalk_kit` carries it from the closing drop to the end of the
    walk. -/
def Env.WalkStable (D : BC.DeclCtx) (Δ : TyVarCtx) (Γ : BC.LftCtx) (K : Env → Prop) : Prop :=
  ∀ (Tr : Nat → Lifetime → Prop) (Ω Ω' : Env), Env.PostWalkStep D Δ Γ Tr Ω Ω' → K Ω → K Ω'

/-! ### The kit's rest across a raise -/

/-- A node whose only children are its fields, `k` rewritten: a pinned mutable borrow below it is
    one of the source or one of the new field. -/
theorem Value.PmbAnchorsHiddenG.raiseField {G : Lifetime → Prop} {Kc : BC.LftCtx} {T : String}
    {n : Nat} {cons : Bool} {h h' : Option AdtHeader} {τs τs' : List BC.Ty} {vs : List Value}
    {ηs : List Lifetime} {ζ : Option Lifetime} {φ : Bool} {k : Nat} (hk : k < vs.length)
    {f' : Value} (hK : Value.PmbAnchorsHiddenG G Kc (.adt T n cons h τs vs ηs ζ φ))
    (hf : Value.PmbAnchorsHiddenG G Kc f') :
    Value.PmbAnchorsHiddenG G Kc (.adt T n cons h' τs' (vs.set k f') ηs ζ φ) := by
  intro Q ℓ α₀ β τ_p_0 τ_p τ_c u hr hα
  cases Q with
  | nil => cases Read.det hr (.base rfl rfl)
  | cons e Q =>
      obtain ⟨d, hd, hdQ⟩ := Read.cons_iff.mp hr
      cases e with
      | field j =>
          simp only [Value.childAt] at hd
          by_cases hjk : j = k
          · subst hjk
            rw [List.getElem?_set_self hk, Option.some.injEq] at hd
            subst hd
            exact hf Q ℓ α₀ β τ_p_0 τ_p τ_c u hdQ hα
          · rw [List.getElem?_set_ne (Ne.symm hjk)] at hd
            exact hK (.field j :: Q) ℓ α₀ β τ_p_0 τ_p τ_c u
              (Read.cons_iff.mpr ⟨d, by simpa [Value.childAt] using hd, hdQ⟩) hα
      | var | deref | loan | cycle | bot | ifThenElse => simp [Value.childAt] at hd

/-- `phi_fold_exists` of a folded value with a rewritten field and a raised header. -/
theorem Value.PhiFoldExistsV.raiseField {T : String} {n : Nat} {cons : Bool}
    {h h' : Option AdtHeader} {τs τs' : List BC.Ty} {vs : List Value} {ηs : List Lifetime}
    {ζ : Option Lifetime} {φ : Bool} {k : Nat} (hk : k < vs.length) {f' : Value}
    (hK : Value.PhiFoldExistsV (.adt T n cons h τs vs ηs ζ φ)) (hf : Value.PhiFoldExistsV f') :
    Value.PhiFoldExistsV (.adt T n cons h' τs' (vs.set k f') ηs ζ φ) := by
  refine Value.PhiFoldExistsV.of_node (fun T₁ n₁ c₁ h₁ τs₁ vs₁ ηs₁ ζ₁ he => ?_) ?_
  · injection he with _ _ _ _ _ _ e₇ _ e₉
    subst e₇ e₉
    exact hK [] _ _ _ _ _ _ _ _ (.base rfl rfl)
  · intro e d hd
    cases e with
    | field j =>
        simp only [Value.childAt] at hd
        by_cases hjk : j = k
        · subst hjk
          rw [List.getElem?_set_self hk, Option.some.injEq] at hd
          subst hd
          exact hf
        · rw [List.getElem?_set_ne (Ne.symm hjk)] at hd
          exact hK.child (e := .field j) (by simpa [Value.childAt] using hd)
    | var | deref | loan | cycle | bot | ifThenElse => simp [Value.childAt] at hd

/-- The leaf node of a wrapping raise: its only child is the wrapped node. -/
theorem Value.WrapLeaf.node_childAt (lf : Value.WrapLeaf) (hw : lf.Keeps) (c : Value) :
    ∀ e d, (lf.node c).childAt e = some d → d = c := by
  intro e d hd
  cases lf with
  | bot τ_b =>
      cases e with
      | bot =>
          simp only [Value.WrapLeaf.node, Value.childAt, Option.some.injEq] at hd
          exact hd.symm
      | var | deref | loan | cycle | field | ifThenElse =>
          simp [Value.WrapLeaf.node, Value.childAt] at hd
  | vml ρ =>
      cases e with
      | loan =>
          simp only [Value.WrapLeaf.node, Value.childAt, Option.some.injEq] at hd
          exact hd.symm
      | var | deref | bot | cycle | field | ifThenElse =>
          simp [Value.WrapLeaf.node, Value.childAt] at hd
  | res => exact hw.elim
  | arl =>
      cases e with
      | loan =>
          simp only [Value.WrapLeaf.node, Value.childAt, Option.some.injEq] at hd
          exact hd.symm
      | var | deref | bot | cycle | field | ifThenElse =>
          simp [Value.WrapLeaf.node, Value.childAt] at hd

/-- The leaf node of a raise is no pinned mutable borrow. -/
theorem Value.WrapLeaf.node_ne_pinned (lf : Value.WrapLeaf) (c : Value) {ℓ : LoanId}
    {α₀ : Lifetime} {β : Option Lifetime} {τ_p_0 τ_p τ_c : BC.Ty} {u : Value}
    (he : lf.node c = .pinnedMutBorrow ℓ α₀ β τ_p_0 τ_p τ_c u) : False := by
  cases lf with
  | bot τ_b => cases he
  | vml ρ => cases he
  | res | arl => cases he

/-- The leaf node of a raise is no folded value. -/
theorem Value.WrapLeaf.node_ne_adt (lf : Value.WrapLeaf) (c : Value) {T : String} {n : Nat}
    {cons : Bool} {hdr : Option AdtHeader} {τs : List BC.Ty} {vs : List Value}
    {ηs : List Lifetime} {ζ : Option Lifetime} {φ : Bool}
    (he : lf.node c = .adt T n cons hdr τs vs ηs ζ φ) : False := by
  cases lf with
  | bot τ_b => cases he
  | vml ρ => cases he
  | res | arl => cases he

/-- **A raise keeps dead fold anchors** (the dead half of `Value.RaiseWrap.anchors`, with no
    premise: the leaf's anchors are its content's). -/
theorem Value.RaiseWrap.anchorsDead {Δ : TyVarCtx} {Γ : BC.LftCtx} {Α : BC.LftSet}
    {K K' : Value} {P : PathElems} {c : Value} {lf : Value.WrapLeaf}
    (h : Value.RaiseWrap D Δ Γ Α K K' P c lf) {Γa : BC.LftCtx} :
    K.AnchorsDead Γa → K'.AnchorsDead Γa := by
  induction h with
  | leafBot hk _ _ _ _ _ hrc hwP =>
      exact fun hd => ⟨hd.1, hd.2.set (hwP.anchorsDead_of_read hrc (fun _ => trivial)
        (hd.2.get _ hk))⟩
  | leafVml hk _ _ _ _ _ hrN hwP =>
      exact fun hd => ⟨hd.1, hd.2.set (hwP.anchorsDead_of_read hrN id (hd.2.get _ hk))⟩
  | leafRes hk _ _ _ _ _ hrc hwP =>
      exact fun hd => ⟨hd.1, hd.2.set (hwP.anchorsDead_of_read hrc Value.resFlip_anchors.1
        (hd.2.get _ hk))⟩
  | leafArl hk _ _ _ _ _ hrN hwP =>
      exact fun hd => ⟨hd.1, hd.2.set (hwP.anchorsDead_of_read hrN id (hd.2.get _ hk))⟩
  | step hk _ _ _ _ _ hrK₁ _ hwR _ _ ih =>
      exact fun hd => ⟨hd.1, hd.2.set (hwR.anchorsDead_of_read hrK₁ ih (hd.2.get _ hk))⟩

/-- **A raise keeps the folds** up to order (a raise changes headers only, the leaf has the folds
    of its content). -/
theorem Value.RaiseWrap.folds_perm {Δ : TyVarCtx} {Γ : BC.LftCtx} {Α : BC.LftSet}
    {K K' : Value} {P : PathElems} {c : Value} {lf : Value.WrapLeaf}
    (h : Value.RaiseWrap D Δ Γ Α K K' P c lf) : K'.folds.Perm K.folds := by
  have hset : ∀ {vs : List Value} {k : Nat} (hk : k < vs.length) {old nt f' : Value}
      {R : PathElems}, Read vs[k] R old → Write vs[k] R nt f' → nt.folds.Perm old.folds →
      (Values.folds (vs.set k f')).Perm (Values.folds vs) := by
    intro vs k hk old nt f' R hr hw hp
    obtain ⟨r, hr', hpw⟩ := hw.folds_perm
    obtain rfl := Read.det hr hr'
    have hf : f'.folds.Perm vs[k].folds :=
      (List.perm_append_right_iff _).mp (hpw.trans (hp.append_left _))
    simpa using Values.folds_set_perm (R := []) (N := []) (by simpa using hf)
      (List.getElem?_eq_getElem hk)
  induction h with
  | leafBot hk _ _ _ _ _ hrc hwP =>
      exact (hset hk hrc hwP (by simp [Value.folds])).cons _
  | leafVml hk _ _ _ _ _ hrN hwP =>
      exact (hset hk hrN hwP (by simp [Value.folds])).cons _
  | leafRes hk _ _ _ _ _ hrc hwP =>
      exact (hset hk hrc hwP (by simp [Value.folds])).cons _
  | leafArl hk _ _ _ _ _ hrN hwP =>
      exact (hset hk hrN hwP (by simp [Value.folds])).cons _
  | step hk _ _ _ _ _ hrK₁ _ hwR _ _ ih => exact (hset hk hrK₁ hwR ih).cons _

/-- **A raise keeps the pinned contents' dead anchors** (any guard). -/
theorem Value.RaiseWrap.pmbAnchorsHidden {Δ : TyVarCtx} {Γ : BC.LftCtx} {Α : BC.LftSet}
    {K K' : Value} {P : PathElems} {c : Value} {lf : Value.WrapLeaf}
    (h : Value.RaiseWrap D Δ Γ Α K K' P c lf) {G : Lifetime → Prop} {Kc : BC.LftCtx} :
    Value.PmbAnchorsHiddenG G Kc K → Value.PmbAnchorsHiddenG G Kc K' := by
  have hleaf : ∀ (lf : Value.WrapLeaf) (c : Value), lf.Keeps → Value.PmbAnchorsHiddenG G Kc c →
      Value.PmbAnchorsHiddenG G Kc (lf.node c) := fun lf c hw hc =>
    Value.PmbAnchorsHiddenG.of_children
      (fun _ _ _ _ _ _ _ he => lf.node_ne_pinned c he)
      (fun e d hd => by rw [lf.node_childAt hw c e d hd]; exact hc)
  induction h with
  | @leafBot _ _ _ _ _ _ _ _ _ _ _ k hk _ c _ τ_b _ _ _ _ _ _ hrc hwP =>
      intro hK
      have hf := hK.read (Read.adtField_pwc hk)
      exact Value.PmbAnchorsHiddenG.raiseField hk hK
        (hf.write hwP hrc (hleaf (.bot τ_b) c trivial (hf.read hrc)) fun _ _ => trivial)
  | @leafVml _ _ _ _ _ _ _ _ _ _ _ k hk _ N _ ρ _ _ _ _ _ hrN hwP =>
      intro hK
      have hf := hK.read (Read.adtField_pwc hk)
      exact Value.PmbAnchorsHiddenG.raiseField hk hK
        (hf.write hwP hrN (hleaf (.vml ρ) N trivial (hf.read hrN)) fun _ hd => hd)
  | leafRes hk _ _ _ _ _ hrc hwP =>
      intro hK
      have hf := hK.read (Read.adtField_pwc hk)
      exact Value.PmbAnchorsHiddenG.raiseField hk hK
        (hf.write hwP hrc (Value.PmbAnchorsHiddenG.of_sameChildren
          (fun e => Value.resFlip_childAt e) (fun _ _ _ _ _ _ _ h => by cases h) (hf.read hrc))
          fun _ hd => Value.resFlip_anchors.1 hd)
  | @leafArl _ _ _ _ _ _ _ _ _ _ _ k hk _ N _ α' β' τ_p' τ_c' X _ _ _ _ _ hrN hwP =>
      intro hK
      have hf := hK.read (Read.adtField_pwc hk)
      exact Value.PmbAnchorsHiddenG.raiseField hk hK
        (hf.write hwP hrN (hleaf (.arl α' τ_p' τ_c' β' X) N trivial (hf.read hrN)) fun _ hd => hd)
  | step hk _ _ _ _ _ hrK₁ hin hwR _ _ ih =>
      intro hK
      have hf := hK.read (Read.adtField_pwc hk)
      exact Value.PmbAnchorsHiddenG.raiseField hk hK
        (hf.write hwR hrK₁ (ih (hf.read hrK₁)) fun _ => hin.anchorsDead)

/-- **A raise keeps `phi_fold_exists`** (the raised folds keep their hidden lifetimes and `φ`; the
    leaf is no fold). -/
theorem Value.RaiseWrap.phiFoldExists {Δ : TyVarCtx} {Γ : BC.LftCtx} {Α : BC.LftSet}
    {K K' : Value} {P : PathElems} {c : Value} {lf : Value.WrapLeaf}
    (h : Value.RaiseWrap D Δ Γ Α K K' P c lf) :
    Value.PhiFoldExistsV K → Value.PhiFoldExistsV K' := by
  have hleaf : ∀ (lf : Value.WrapLeaf) (c : Value), lf.Keeps → Value.PhiFoldExistsV c →
      Value.PhiFoldExistsV (lf.node c) := fun lf c hw hc =>
    Value.PhiFoldExistsV.of_node (fun _ _ _ _ _ _ _ _ he => (lf.node_ne_adt c he).elim)
      (fun e d hd => by rw [lf.node_childAt hw c e d hd]; exact hc)
  induction h with
  | @leafBot _ _ _ _ _ _ _ _ _ _ _ k hk _ c _ τ_b _ _ _ _ _ _ hrc hwP =>
      intro hK
      have hf := hK.read (Read.adtField_pwc hk)
      exact Value.PhiFoldExistsV.raiseField hk hK
        (hf.write hwP (hleaf (.bot τ_b) c trivial (hf.read hrc)))
  | @leafVml _ _ _ _ _ _ _ _ _ _ _ k hk _ N _ ρ _ _ _ _ _ hrN hwP =>
      intro hK
      have hf := hK.read (Read.adtField_pwc hk)
      exact Value.PhiFoldExistsV.raiseField hk hK
        (hf.write hwP (hleaf (.vml ρ) N trivial (hf.read hrN)))
  | leafRes hk _ _ _ _ _ hrc hwP =>
      intro hK
      have hf := hK.read (Read.adtField_pwc hk)
      exact Value.PhiFoldExistsV.raiseField hk hK (hf.write hwP
        (Value.PhiFoldExistsV.of_node (fun _ _ _ _ _ _ _ _ he => by cases he)
          fun e d hd => (hf.read hrc).child ((Value.resFlip_childAt e).symm.trans hd)))
  | @leafArl _ _ _ _ _ _ _ _ _ _ _ k hk _ N _ α' β' τ_p' τ_c' X _ _ _ _ _ hrN hwP =>
      intro hK
      have hf := hK.read (Read.adtField_pwc hk)
      exact Value.PhiFoldExistsV.raiseField hk hK
        (hf.write hwP (hleaf (.arl α' τ_p' τ_c' β' X) N trivial (hf.read hrN)))
  | step hk _ _ _ _ _ hrK₁ _ hwR _ _ ih =>
      intro hK
      have hf := hK.read (Read.adtField_pwc hk)
      exact Value.PhiFoldExistsV.raiseField hk hK (hf.write hwR (ih (hf.read hrK₁)))

/-- **The rest of the End-exit kit is kept by the walk** (`Env.WalkStable`): the anchor's raise
    keeps the folds (`Value.RaiseWrap.folds_perm`, so `Γ^Ω`), the pinned contents' dead anchors
    (`Value.RaiseWrap.pmbAnchorsHidden`, `Value.RaiseWrap.anchorsDead` for a write below a pinned
    borrow) and `phi_fold_exists` (`Value.RaiseWrap.phiFoldExists`). Round 41: every kind at once,
    replacing the chain residue. -/
theorem Env.ExitKitRest.walkStable (Δ : TyVarCtx) (Γ : BC.LftCtx) :
    Env.WalkStable D Δ Γ (Env.ExitKitRest D Δ Γ) := by
  intro Tr Ω Ω' hs hk
  obtain ⟨i, x, root, out, Q, T, n, αs, θ₀, τs, vs, vs', ηs, ζ, φ, P, c, lf, hget, -, hrK,
    hrw, -, -, -, -, hwK, rfl⟩ := hs.1
  have hl : Ω.lookup i = some root := by simp [Env.lookup, hget]
  have hr : EnvRead Ω ⟨i, Q⟩ (.adt T n false (some (αs, θ₀)) τs vs ηs ζ φ) := .base hl hrK
  have hw : EnvWrite Ω ⟨i, Q⟩ (.adt T n false (some (αs, θ₀)) τs vs' ηs ζ φ) (Ω.update i out) :=
    .base hl hwK rfl
  have hK : Env.hctx Γ (Ω.update i out) = Env.hctx Γ Ω := by
    have hsw := Env.folds_swap_perm hl hrK hwK
    exact Env.hctx_eq_of_folds_perm ((List.perm_append_left_iff _).mp
      (hsw.trans (hrw.folds_perm.append_right _)))
  have hpc := hk.pmbAnchorsHidden.envRead hr
  refine ⟨hk.pmbAnchorsHidden.envWrite hw hr (by rw [hK]) (hrw.pmbAnchorsHidden hpc)
      (fun _ => hrw.anchorsDead),
    Env.PhiFoldExists.envWrite_reads hk.phiFoldExists hw fun hq => ?_⟩
  have hφK : Value.PhiFoldExistsV (.adt T n false (some (αs, θ₀)) τs vs ηs ζ φ) :=
    fun Q' _ _ _ _ _ _ _ _ hq' => hk.phiFoldExists (π := ⟨i, Q ++ Q'⟩) (.base hl (hrK.append hq'))
  exact hrw.phiFoldExists hφK _ _ _ _ _ _ _ _ _ hq

/-- **The post-phase walk** (the former `Env.postPhaseWrap_kit` over `Env.PostWalkStep`): after
    the closing End and the drop of the hidden shared loans at `∅`, the walk reaches a state of
    `sim_inv` up to policy P's pins, with the same BC image, the outer frames transported, the same
    hidden lifetimes and anchor pairs, the variable payloads and pin premises kept, no arrival or
    landing trigger left, and every property kept by the walk's steps (`Env.WalkStable`) carried. -/
theorem Env.postPhaseWalk_kit {Δ : TyVarCtx} {Γ : BC.LftCtx} {Φ : Nat → Finset Lifetime}
    {Alpha : Finset Lifetime} {Ω₀ Ω_b Ω_f Ω : Env} {Ω'_r : BC.Env}
    (hinv : Env.SimInvariant D Δ Γ [] Ω₀)
    (hbatch : ShrEnvEnd (Env.hctx (Γ.kill Alpha) Ω₀) Ω₀ Ω_b)
    (hsteps : ReorgEnd.Checked D Δ (Env.hctx (Γ.kill Alpha) Ω₀) Ω_b Ω_f)
    (hinvf : Env.ReorgInvariant D Δ Γ Alpha Ω'_r Ω_f)
    (hend : Env.EndLifetimes D (Γ.kill Alpha) Ω_f Ω)
    (hw : Env.WellFormedAndLive D Δ (Γ.endLifetimes Alpha) Ω true)
    (hd : Env.AnonDroppable D Δ (Env.hctx (Γ.endLifetimes Alpha) Ω) Ω) (hc : Ω.ClosedCycles)
    (hacyc : Ω.BorrowDepAcyclic) (hhw : Env.HiddenWf (Γ.endLifetimes Alpha) Ω)
    (hf : Env.OuterFrozen (Γ.endLifetimes Alpha) Ω)
    (hp : Env.OuterPinned (Γ.endLifetimes Alpha) Ω)
    (hpl : Env.PinnedLinks D Δ (Γ.endLifetimes Alpha) Ω)
    (horc : Env.OuterRevealedCovered D Δ (Γ.endLifetimes Alpha) Ω.dropDeadHidden)
    (hac : Env.AnchorsContained (Γ.endLifetimes Alpha) Ω)
    (hvf : Env.VarPayloadsFrozen (Γ.endLifetimes Alpha) Ω)
    (hgroup : BC.NoOutliveFrozen Γ Alpha) (hll₀ : Env.LoansLanded D Γ Ω₀)
    {Γh : BC.LftCtx}
    (hP3 : ∀ Ω₁, Relation.ReflTransGen (Env.PostWalkStep D Δ (Γ.endLifetimes Alpha)
        (fun k a => a ∈ Γ.frozen ∧ a ∉ Φ k)) Ω.dropDeadHidden Ω₁ →
      Env.P3DNext D Δ Γh (fun _ => (Γ.endLifetimes Alpha).live) (fun _ => Γ.frozen) Ω₁)
    {S : Set Nat}
    (hsrc : Env.SourceAt D Δ (Env.hctx Γ Ω₀) (Env.hctx Γ Ω₀) (Alpha.filter (· ∉ Ω₀.hidden)) S
      Ω_b)
    (hS : ∀ {pos : Nat} {x : String} {v : Value}, Ω₀.curFrame.bindings[pos]? = some (.named x, v) →
      v.Endable D Δ (Env.hctx (Γ.kill Alpha) Ω₀) → pos ∈ S) :
    ∃ Ω_w, Reorg D Δ (Γ.endLifetimes Alpha) Ω (Γ.endLifetimes Alpha) Ω_w ∧
      Env.SimInvariantPending D Δ (Γ.endLifetimes Alpha) Ω_w ∧ Ω_w.toBC = Ω.toBC ∧
      (∀ Γ₀ : BC.LftCtx, (∀ b ∈ Ω.bindings, ∀ {P name w},
          Read b.2 P (.var name w) → w.Frozen Γ₀) →
        ∀ b ∈ Ω_w.bindings, ∀ {P name w}, Read b.2 P (.var name w) → w.Frozen Γ₀) ∧
      (Env.EndPinPremises D Δ (Γ.endLifetimes Alpha) Ω.dropDeadHidden →
        Env.EndPinPremises D Δ (Γ.endLifetimes Alpha) Ω_w) ∧
      Call.FrameTransport Ω.dropDeadHidden.outFrames Ω_w.outFrames ∧
      Ω_w.hidden = Ω.dropDeadHidden.hidden ∧
      Ω_w.anchors.Perm Ω.dropDeadHidden.anchors ∧
      Env.WrapDoneArrivals D Γ (Γ.endLifetimes Alpha) Ω₀ Ω_w ∧ ¬ Env.LandingTrigger Ω₀ Ω_w ∧
      Env.P3DK D (fun _ => (Γ.endLifetimes Alpha).live) (fun _ => Γ.frozen) Ω_w ∧
      ∀ K : Env → Prop, Env.WalkStable D Δ (Γ.endLifetimes Alpha) K → K Ω.dropDeadHidden →
        K Ω_w := by
  have haa : Env.AnchorsAcyclic Ω :=
    (hinvf.anchorsAcyclic.mono fun _ hp => (hend.mem_anchors.mp hp).1).real
  have hfks : Env.FrozenKillStepsPreWrap D Δ (Γ.endLifetimes Alpha) Ω.dropDeadHidden :=
    Env.FrozenKillStepsPreWrap.reorgEnd_exit hinv hbatch hsteps hinvf hend hsrc hS
  obtain ⟨hdropStep, hstart, htoStart⟩ :=
    Env.dropDeadHidden_simPreWrap hw.declsWf hw hd hc hacyc hhw hf hp hpl hfks horc hac hvf haa
  obtain ⟨Ω_w, hwalk, hdone, harr, hnl, hnp⟩ := Env.postPhaseWalk_walk hinv hbatch hsteps hinvf
    hend hw hd hc hacyc hhw hf hp hpl horc hac hvf hgroup hll₀ hP3
  obtain ⟨hr, hcore, hfks', hto, hh, ha, hv, hpin, hF⟩ :=
    Env.postWalk_carry hwalk hstart.toCore hstart.frozenKillStepsPre.preWrap
  refine ⟨Ω_w, hdropStep.trans hr, hcore.toPending_wrapDone hfks' hdone, hto.trans htoStart,
    fun Γ₀ hv₀ => hv Γ₀ (Env.VarPayloadsFrozen.dropDeadHidden hv₀), hpin, hF,
    hh, ?_, harr, hnl, (hP3 Ω_w hwalk).done hnp, fun K hKs hk => ?_⟩
  · rw [ha]
  · clear hr hcore hfks' hto hh ha hv hpin hF hdone harr hnl hnp
    induction hwalk with
    | refl => exact hk
    | tail _ hlast ih => exact hKs _ _ _ hlast ih

end BorrowCheck.LLBCA

end
