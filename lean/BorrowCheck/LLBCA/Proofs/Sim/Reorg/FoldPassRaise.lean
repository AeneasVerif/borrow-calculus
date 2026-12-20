module

public import BorrowCheck.LLBCA.Proofs.Sim.Reorg.FoldPass
public import BorrowCheck.LLBCA.Proofs.Sim.Reorg.FoldRelax
public import BorrowCheck.LLBCA.Proofs.Sim.Reorg.FoldLeafStep
public import BorrowCheck.LLBCA.Proofs.Sim.Reorg.RetargetOne
public import BorrowCheck.LLBCA.Proofs.Sim.Reorg.EndLifetimes.ExitCascadeFks
public import BorrowCheck.LLBCA.Proofs.Sim.Reorg.EndLifetimes.ExitSameFoldKit
public import BorrowCheck.LLBCA.Proofs.Sim.Call.Frame.ExitP3X
public import BorrowCheck.LLBCA.Proofs.Sim.Reorg.EndLifetimes.Cleanup.PostWalkCarry
public import BorrowCheck.LLBCA.Proofs.Sim.Reorg.EndLifetimes.Cleanup.SubtypeAtLoanSet
public import BorrowCheck.LLBCA.Proofs.Sim.Reorg.FoldPassRaiseMembers252
public import BorrowCheck.LLBCA.Proofs.Sim.Call.Frame.OuterNFSynSame354
public import BorrowCheck.LLBCA.Proofs.Sim.Call.Frame.OuterMbSynSame367B

/-!
# The RAISE kit of the fold pass (round m177B, `reports/bc3-wC-m174.md` cp. 5, plan round 4)

An outer **RAISE** is the build's P-RELAX at depth (`Env.RelaxStepAtDepthF`: inside the field `k`
of a folded anchor, the header of a nested unanchored fold `K₁` is re-typed) in any frame, under a
four-clause certificate (`Env.RaiseCert_m174C`; five clauses before round m250A). Round m180B: the move is the pass's constructor
`Env.FoldPassMove.raise` (the step and its certificate moved to `Reorg/FoldPass.lean`), taken in a
chain ending in a leaf (`fold_pass_raiseWrap_m180B`, `Reorg/FoldPassRun.lean`).
* (j) `Env.RetargetFacts.fieldRewrite_m174C`: the retarget data of any rewrite of a field of a
  folded anchor (port of m174C's scratch).
* (k), first half: `Env.RaiseStepOuter_m174C.retargetFacts` (`Reorg`, `Env.RetargetFacts`, BC view,
  anchors, any frame); the carry `Env.RaiseStepOuter_m174C.killCarry` (`Call.Env.KillCarry` for
  every family, its anchor half `anch` included, by the same-fold kernel
  `Call.Env.KillCarry.of_sameFold_m110A`) and `Env.RaiseStepOuter_m174C.carryOn`.
* (k), the `sim_inv` wrapper `Env.RaiseStepOuter_m174C.simInvariant`, with the new fold case of
  `EnvWrite.keptFrom_below` (`EnvWrite.keptFrom_belowSameFold_m177B`).
* (l) `Env.RaiseStepOuter_m174C.tuX`: P3-X across a certified RAISE, from clause 4 and (round
  m250A) the move's family-relative clause 5 (`Env.RaiseNoNewCrossX_m250A`; the certificate's
  former clause 5 is gone); (l′) `Env.RaiseStepOuter_m174C.tuN_m250A` (P3-N across it, clause 4
  alone) is in `Reorg/FoldPassRaiseN250.lean` (import order: `Env.TrackedUnexposed.update` lies
  downstream of this file).

Proof-only; no rule, invariant, existing statement or definition of the simulation is changed.
-/

@[expose] public section

namespace BorrowCheck.LLBCA

variable {D : BC.DeclCtx} {Δ : TyVarCtx}

/-! ## (j) `Env.RetargetFacts` for ANY rewrite of a field of a folded anchor -/

/-- **Lemma (j)** (m174C, ported in round m177B): the retarget data of a field rewrite (a `⊥` leaf
    at a loan-spine path, a header raise of a nested fold, a chain): the proof of
    `Env.fieldRewrite_carryOAt_m140D` with its internal `hf : Env.RetargetFacts` returned instead
    of `Env.SimInvariantCore`. -/
theorem Env.RetargetFacts.fieldRewrite_m174C {Γ : BC.LftCtx} {Ω : Env}
    (hinv : Env.SimInvariantCore D Δ Γ Ω) {i : Nat} {x : String} {root out : Value}
    {Q : PathElems} {T : String} {n : Nat} {αs : List (Option Lifetime)} {θ₀ : BC.Ty}
    {τs : List BC.Ty} {vs : List Value} {ηs : List Lifetime} {ζ : Option Lifetime} {φ : Bool}
    {k : Nat} (hk : k < vs.length) {f' : Value}
    (hget : Ω.bindings[i]? = some (.named x, root)) (hQ : root.FoldedSpineAlong Q)
    (hrK : Read root Q (.adt T n false (some (αs, θ₀)) τs vs ηs ζ φ))
    (hwK : Write root Q (.adt T n false (some (αs, θ₀)) τs (vs.set k f') ηs ζ φ) out)
    (hwfK : (Value.adt T n false (some (αs, θ₀)) τs vs ηs ζ φ).WellFormed D Δ (Env.hctx Γ Ω)
      (Value.alphaAt (Env.hctx Γ Ω) ∅ root Q))
    (hwfK' : (Value.adt T n false (some (αs, θ₀)) τs (vs.set k f') ηs ζ φ).WellFormed D Δ
      (Env.hctx Γ Ω) (Value.alphaAt (Env.hctx Γ Ω) ∅ root Q))
    (hsubf : Subtype D Δ (Env.hctx Γ Ω) (Value.alphaAt (Env.hctx Γ Ω) ∅ root Q) Ω.loanSet
      vs[k] f')
    (half : vs[k].AllValidLifetimes (Env.hctx Γ Ω) → f'.AllValidLifetimes (Env.hctx Γ Ω))
    (hanc : ∀ {Γa : BC.LftCtx}, (vs[k].AnchorsDead Γa → f'.AnchorsDead Γa) ∧
      (vs[k].AnchorsContained Γa → f'.AnchorsContained Γa))
    (hres : vs[k].ResKept f')
    (horcF : (Ω.update i out).outFrames ≠ Ω.outFrames → (Ω.update i out).hidden = Ω.hidden →
      Env.hctx Γ (Ω.update i out) = Env.hctx Γ Ω →
      Env.OuterRevealedCovered D Δ Γ (Ω.update i out)) :
    Reorg D Δ Γ Ω Γ (Ω.update i out) ∧ Env.RetargetFacts D Δ Γ Ω (Ω.update i out) ∧
      (Ω.update i out).toBC = Ω.toBC ∧ (Ω.update i out).hidden = Ω.hidden ∧
      (Ω.update i out).anchors = Ω.anchors ∧ Env.hctx Γ (Ω.update i out) = Env.hctx Γ Ω ∧
      Call.FrameTransport Ω.outFrames (Ω.update i out).outFrames := by
  have hwf : Env.WellFormedAndLive D Δ Γ Ω := by
    simpa only [Env.consAnonList_nil] using hinv.core.wellFormedAndLive
  have hD : D.WellFormed := hwf.declsWf
  set Γh := Env.hctx Γ Ω
  have hmem : (BC.Binder.named x, root) ∈ Ω.bindings := List.mem_of_getElem? hget
  have hl : Ω.lookup i = some root := by simp [Env.lookup, hget]
  have hrootRead : EnvRead Ω ⟨i, []⟩ root := .base hl (.base rfl rfl)
  have hwfRoot := hwf.bindingsWf _ hmem
  have halRoot : root.AllValidLifetimes Γh := hwf.allLive_read_hctx hrootRead
  have hHL : root.HiddenLive Γh := fun η hη =>
    (Env.hctx_live_mem_iff Γ Ω η).mpr (.inr (hrootRead.hidden_subset η hη))
  have hk2 : k < (vs.set k f').length := by simpa using hk
  obtain ⟨hwff', hfield'⟩ := hwfK'.foldedField hk2
  simp only [List.getElem_set_self] at hwff' hfield'
  have hfty : ∀ T_d, D.HasTypeDecl T T_d →
      ∀ (hk' : k < (T_d.fieldTypesExists n αs τs (ηs.map some)).length),
        BC.Compat D f'.toBC (T_d.fieldTypesExists n αs τs (ηs.map some))[k] ∧
        BC.Subtype D Δ.toBC (Γh.killOpt ζ) (Value.alphaAt Γh ∅ root Q) f'.toBC
          (T_d.fieldTypesExists n αs τs (ηs.map some))[k] := fun T_d hT hk' => hfield' T_d hT hk'
  have hto : (Value.adt T n false (some (αs, θ₀)) τs (vs.set k f') ηs ζ φ).toBC =
      (Value.adt T n false (some (αs, θ₀)) τs vs ηs ζ φ).toBC := Value.toBC_wrapFoldedField k _
  have hs : Subtype D Δ Γh ∅ Ω.loanSet root out :=
    Subtype.congr_of_toBC_eq_at_m109C hD Q hQ hrK hwK hto hwfRoot.to_allowDead
      hrootRead.loanSet_subset
      (Value.WellFormed.replaceFoldedField_at_m109C hwfK hk hfty hwff'
        (EnvRead.base (π := ⟨i, Q⟩) hl hrK).loanSet_subset hsubf).2
  have hwfOut := hwK.wellFormed_strict hwfRoot (hwfRoot.subtype (hHL := hHL) hD hs) hwfK'
  have halK : (Value.adt T n false (some (αs, θ₀)) τs vs ηs ζ φ).AllValidLifetimes Γh :=
    halRoot.read hrK
  obtain ⟨ha₁, ha₂, ha₃, ha₄, ha₅⟩ := halK
  have half' : f'.AllValidLifetimes Γh := half (vav_getElem_pwc ha₅ k hk)
  have halOut := halRoot.write hwK
    (show (Value.adt T n false (some (αs, θ₀)) τs (vs.set k f') ηs ζ φ).AllValidLifetimes Γh from
      ⟨ha₁, ha₂, ha₃, ha₄, vav_set_pwc half' ha₅ k⟩)
  obtain ⟨hmbOut, hsbOut⟩ := hs.linked (hwf.mutBorrowLinked_hctx_of_envRead hrootRead)
    (hwf.sharedBorrowLinked_hctx_of_envRead hrootRead)
  have hb := RetargetedBindings.updateNamed hwf hget rfl hs halOut hwfOut hmbOut hsbOut
    (Value.ACKept.of_anchors (hwK.anchors_of_anchors hrK (Value.anchors_setField hk hanc)))
  have hwf' := hb.wellFormedAndLive_of_hidden_eq hD (hwf.mono_allowDead)
  have hvv := Env.VariantsValid.update_of_hiddenWf_m637 hwf'.allLive hinv.hiddenWf hget hb.hidden_eq
    (hwK.toBC_congr hrK hto)
  have hr : Reorg D Δ Γ Ω Γ (Ω.update i out) :=
    Reorg.single (DirectReorg.subtype rfl (hb.envSubtype (Env.frames_update _ _ _).symm)
      hwf'.allLive hvv)
  have hh : (Ω.update i out).hidden = Ω.hidden := hb.hidden_eq
  have hctK : (Value.adt T n false (some (αs, θ₀)) τs vs ηs ζ φ).IsContentContainer := by
    simp [Value.IsContentContainer]
  have hKc : (Value.adt T n false (some (αs, θ₀)) τs vs ηs ζ φ).childAt (.field k) =
      some vs[k] := by simp [Value.childAt, hk]
  have hwe : Write root (Q ++ [.field k]) f' out :=
    Write.append hrK (.fieldAdt rfl (List.getElem?_eq_getElem hk) rfl rfl (.base rfl rfl)) hwK
  have hto' : out.toBC = root.toBC := Write.toBC_through hwe hrK hctK
  have hin' : out.initLfts = root.initLfts :=
    Write.initLfts_congr hwK hrK (by rw [Value.IsContentContainer.initLfts_eq hctK,
      Value.IsContentContainer.initLfts_eq (by simp [Value.IsContentContainer])])
  have hrfr : Read root (Q ++ [.field k]) vs[k] :=
    hrK.append (Read.cons_iff.mpr ⟨vs[k], hKc, .base rfl rfl⟩)
  have horc : Env.OuterRevealedCovered D Δ Γ (Ω.update i out) := by
    by_cases ho : (Ω.update i out).outFrames = Ω.outFrames
    · exact hinv.outerRevealedCovered.of_outFrames_hctx (fun p hp => by rwa [ho] at hp)
        (fun a => by rw [hh]) hb.hctx_eq
    · exact horcF ho hh hb.hctx_eq
  have hf := Env.RetargetFacts.updateAny hinv.hiddenWf hget hb hh hto' hin'
    (Write.resKept_of_kept hwe hrfr hres) horc
    (fun _ => Value.AnchStep_m155I.fold_m158I hrK hwK)
  have hFT : Call.FrameTransport Ω.outFrames (Ω.update i out).outFrames := by
    by_cases hi : i < Ω.curFrame.bindings.length
    · rw [Env.outFrames_update_of_lt Ω i out hi]
      exact Call.FrameTransport.refl _
    · have hge : Ω.curFrame.bindings.length ≤ i := Nat.le_of_not_lt hi
      rw [Env.outFrames_update_of_ge Ω i out hge]
      exact Call.FrameTransport.of_update
        (by simp [Env.lookup, Env.outFrames_getElem?_of_ge hge, hget]) hto' hin'
  exact ⟨hr, hf, Env.toBC_update_of_toBC hl (hwK.toBC_congr hrK hto), hh,
    hb.anchors_eq, hb.hctx_eq, hFT⟩

/-! ## The RAISE move and its certificate -/

/-- A header raise of a folded value (type arguments changed, fields kept) is a same-fold
    rewrite (`Value.SameFold.adtHeader` asks the same type arguments). -/
theorem Value.SameFold.adtRaise_m174C (T : String) (n : Nat) (h h' : Option AdtHeader)
    (τs τs' : List BC.Ty) (vs : List Value) (ηs : List Lifetime) (ζ : Option Lifetime)
    (φ : Bool) :
    (Value.adt T n false h τs vs ηs ζ φ).SameFold (.adt T n false h' τs' vs ηs ζ φ) where
  child e := by cases e with | deref | loan | bot | var | cycle | field | ifThenElse => rfl
  visible e _ h := by cases e with | deref | loan | bot | var | cycle | field | ifThenElse => exact h
  upToFolded e _ h := by
    cases e with | deref | loan | bot | var | cycle | field | ifThenElse => exact h
  revealable e _ h := by
    cases e with | deref | loan | bot | var | cycle | field | ifThenElse => exact h
  foldNew _ _ _ _ _ _ _ _ he := by
    cases he
    exact ⟨_, _, _, _, _, _, rfl⟩
  foldOld _ _ _ _ _ _ _ _ he := by
    cases he
    exact ⟨_, _, _, _, _, _, rfl⟩

/- `Env.RaiseCert_m174C` and `Env.RaiseStepOuter_m174C` (the outer RAISE and its certificate) are
   in `Reorg/FoldPass.lean` (round m180B: moved there, unchanged, for the pass's move
   `Env.FoldPassMove.raise`). -/

/-! ## (k), first half: retarget data and the caller-frame carry -/

/-- **Lemma (k), first half** (m174C, ported): the `Reorg`, `Env.RetargetFacts`, the BC view and
    the anchor pairs across a RAISE in ANY frame — the build's `Env.RetargetFacts.leafStepAtDepthF`
    (its anchor step is the fold class `Value.AnchStep_m155I.fold_m158I`). -/
theorem Env.RaiseStepOuter_m174C.retargetFacts {Γ : BC.LftCtx} {i : Nat} {Ω Ω' : Env}
    (hinv : Env.SimInvariantCore D Δ Γ Ω) (h : Env.RaiseStepOuter_m174C D Δ Γ i Ω Ω') :
    Reorg D Δ Γ Ω Γ Ω' ∧ Env.RetargetFacts D Δ Γ Ω Ω' ∧ Ω'.toBC = Ω.toBC ∧
      Ω'.anchors = Ω.anchors := by
  have hD : D.WellFormed := by
    have hwf : Env.WellFormedAndLive D Δ Γ Ω := by
      simpa only [Env.consAnonList_nil] using hinv.core.wellFormedAndLive
    exact hwf.declsWf
  exact Env.RetargetFacts.leafStepAtDepthF hinv (h.1.toLeaf hD)

/-- **Lemma (n): the caller-frame carry of a RAISE, every family, no row** (m174C, ported; round
    m177B: with the anchor carry `anch` of base338) — the build's same-fold kernel
    `Call.Env.KillCarry.of_sameFold_m110A`, which gives the `anch` field by the content-container
    class (`Value.AnchStep_m155I.container_m173B`, the rewritten anchor being a folded value, not
    an activated reserved loan); the crossing callback is void (clause 1, zero crossing), the
    forgettability callback is clause 3. -/
theorem Env.RaiseStepOuter_m174C.killCarry {Γ : BC.LftCtx} {i : Nat} {Ω Ω' : Env}
    (h : Env.RaiseStepOuter_m174C D Δ Γ i Ω Ω') (hh : Ω'.hidden = Ω.hidden)
    (hanc : Ω'.anchors = Ω.anchors) (L Φ : Nat → Finset Lifetime) :
    Call.Env.KillCarry D Δ L Φ Γ Ω Γ Ω' := by
  obtain ⟨hstep, hcert, -⟩ := h
  obtain ⟨x, root, out, Q, T, n, αs, θ₀, τs, vs, ηs, ζ, φ, k, hk, P, T₁, n₁, αs₁, αs'₁, θ₁, τs₁,
    τs'₁, vs₁, ηs₁, φ₁, T_d₁, f', hget, -, hrK, hwK, -, -, hrc, hwP, -, -, -, -, -, -, -,
    rfl⟩ := hstep
  obtain ⟨hz, -, hkeep, -⟩ := hcert x root out Q T n αs θ₀ τs vs ηs ζ φ k hk P T₁ n₁ αs₁ αs'₁
    θ₁ τs₁ τs'₁ vs₁ ηs₁ φ₁ f' hget hrK hwK rfl hrc hwP
  have hl : Ω.lookup i = some root := by simp [Env.lookup, hget]
  have hct : (Value.adt T n false (some (αs, θ₀)) τs vs ηs ζ φ).IsContentContainer := by
    simp [Value.IsContentContainer]
  have hKc : (Value.adt T n false (some (αs, θ₀)) τs vs ηs ζ φ).childAt (.field k) =
      some vs[k] := by
    simp [Value.childAt, hk]
  have hwK₁ : Write (Value.adt T n false (some (αs, θ₀)) τs vs ηs ζ φ) [.field k] f'
      (Value.adt T n false (some (αs, θ₀)) τs (vs.set k f') ηs ζ φ) :=
    .fieldAdt rfl (List.getElem?_eq_getElem hk) rfl rfl (.base rfl rfl)
  refine Call.Env.KillCarry.of_sameFold_m110A hl hrK hct hKc hwK₁ hwK hrc hwP hh hanc
    (Value.SameFold.adtRaise_m174C _ _ _ _ _ _ _ _ _ _)
    (fun e _ => by
      cases e with
      | var | deref | loan | cycle | bot | field | ifThenElse => simp [Value.forgetSourceAt])
    (by simp [Value.hardInitLfts]) (fun _ _ _ _ _ _ he => by cases he)
    (fun _ _ _ _ _ _ he => by cases he) ?_ hkeep (fun _ _ _ _ _ _ he => by cases he)
  intro P₁ P₂ ℓ α₀ α τ_p_0 τ_p w w' hP hr₁ _ G _ _
  exact absurd hr₁ (hz P₁ P₂ ℓ α₀ α τ_p_0 τ_p w hP)

/-- **The carry component of a RAISE as a step of the pass** (m174C, ported;
    `Env.FoldPassCarryOn`): every family, no crossing record read, no row. -/
theorem Env.RaiseStepOuter_m174C.carryOn {Γ₀ : BC.LftCtx} {A : Lifetime → Prop} {i : Nat}
    {Ω Ω' : Env} (h : Env.RaiseStepOuter_m174C D Δ Γ₀ i Ω Ω') (hh : Ω'.hidden = Ω.hidden)
    (hanc : Ω'.anchors = Ω.anchors) : Env.FoldPassCarryOn D Δ Γ₀ A Ω Ω' :=
  fun _ L Φ _ _ _ _ => Env.FoldPassCarryX.ofKillCarry (h.killCarry hh hanc L Φ)

/-! ## (k): `sim_inv` across a certified RAISE -/

/-- **Write-local `Env.KeptFrom` strictly below a node written with the same fold data** (round
    m177B; the `Value.SameFold` instance of `EnvWrite.keptFrom_below`, the fold case m174C's (k)
    asks: RAISE's node, a folded value whose header changes; the former
    `EnvWrite.keptFrom_belowSameFold` of LOWER was deleted in round m144A with its only user). -/
theorem EnvWrite.keptFrom_belowSameFold_m177B {Ω Ω' : Env} {π : Path} {old nt : Value}
    (hr₀ : EnvRead Ω π old) (hw : EnvWrite Ω π nt Ω') (hs : old.SameFold nt) {e : PathElem}
    {S : PathElems}
    (hb : ∃ b v v', Ω.bindings[π.pos]? = some (b, v) ∧ Ω'.bindings[π.pos]? = some (b, v'))
    {ℓ : LoanId} {α₀ : Lifetime} {α : Option Lifetime} {τ_p_0 τ_p : BC.Ty} {w : Value}
    (hr : EnvRead Ω' (π ++ (e :: S)) (.mutBorrow ℓ α₀ α τ_p_0 τ_p w))
    (hinvis : ¬ Ω.VisiblePath (π ++ (e :: S))) :
    Env.KeptFrom Ω Ω' (π ++ (e :: S)) ⟨ℓ, α₀, α, τ_p_0, τ_p, w.toBC⟩ :=
  EnvWrite.keptFrom_below hr₀ hw hs.read.mp
    (fun _ h => (EnvWrite.insideFoldedHiding_below_sameFold hr₀ hw hs e S).mpr h)
    (fun _ h => EnvWrite.insideFoldedNotHiding_below_sameFold hr₀ hw hs e S h) hb hr hinvis

/-- **The stored landing clauses across a certified RAISE, in any frame** (round m224B, plan R-E
    of `reports/bc3-wI-m221.md`): `Env.LoansLandedOuter.update_fwd_m224B` and
    `Env.PromiseLandedOuter.update_fwd_m224B` at the raised fold `K₁` (written at
    `Q ++ .field k :: P`): the raise keeps `K₁`'s walk head both ways (`Value.walkHeadEq_adtHdr_m224B`:
    folded spines, the landing walks through `K₁`, the hiding folds and the landing subjects are
    kept), and carries deep `⊥` and activated content forward (`Value.HeadFwd_m224B.raise`: an
    anchor at a field of `K₁` by clause 4, the anchor-local `Value.RaiseLocal_m224B`, at the
    binding's root for `loans_landed` and the exposure of a borrow, inside the borrow's content for
    `promise_landed`). No row. -/
theorem Env.RaiseStepOuter_m174C.landing_m224B {Γ : BC.LftCtx} {i : Nat} {Ω Ω' : Env}
    (h : Env.RaiseStepOuter_m174C D Δ Γ i Ω Ω') (hh : Ω'.hidden = Ω.hidden)
    (hanc : Ω'.anchors = Ω.anchors) (hll : Env.LoansLandedOuter D Γ Ω)
    (hpl : Env.PromiseLandedOuter D Γ Ω) :
    Env.LoansLandedOuter D Γ Ω' ∧ Env.PromiseLandedOuter D Γ Ω' := by
  obtain ⟨hstep, hcert, -⟩ := h
  obtain ⟨x, root, out, Q, T, n, αs, θ₀, τs, vs, ηs, ζ, φ, k, hk, P, T₁, n₁, αs₁, αs'₁, θ₁, τs₁,
    τs'₁, vs₁, ηs₁, φ₁, T_d₁, f', hget, -, hrK, hwK, -, -, hrc, hwP, -, -, -, -, -, -, -,
    rfl⟩ := hstep
  obtain ⟨-, -, -, hloc⟩ := hcert x root out Q T n αs θ₀ τs vs ηs ζ φ k hk P T₁ n₁ αs₁ αs'₁
    θ₁ τs₁ τs'₁ vs₁ ηs₁ φ₁ f' hget hrK hwK rfl hrc hwP
  obtain ⟨hrd, hwr⟩ := Call.Env.fieldWrite_full hk hrK hwK hrc hwP
  have hHid : ∀ a, a ∈ (Ω.update i out).hidden ↔ a ∈ Ω.hidden := fun a => by rw [hh]
  have hA : ∀ p, p ∈ (Ω.update i out).anchors ↔ p ∈ Ω.anchors := fun p => by rw [hanc]
  have hL : ∀ a, (Value.adt T₁ n₁ false (some (αs'₁, θ₁)) τs'₁ vs₁ ηs₁ none φ₁).HardLoanAt [] a →
      (Value.adt T₁ n₁ false (some (αs₁, θ₁)) τs₁ vs₁ ηs₁ none φ₁).HardLoanAt [] a :=
    fun a hl => absurd hl (Value.adt_not_hardLoanAt_m224B a)
  have hS : ∀ a, (Value.adt T₁ n₁ false (some (αs'₁, θ₁)) τs'₁ vs₁ ηs₁ none φ₁).SoftNode a →
      (Value.adt T₁ n₁ false (some (αs₁, θ₁)) τs₁ vs₁ ηs₁ none φ₁).SoftNode a :=
    fun _ h => by simp [Value.SoftNode] at h
  exact ⟨hll.update_fwd_m224B hget hwr hrd Value.walkHeadEq_adtHdr_m224B
      Value.walkHeadEq_adtHdr_m224B (Value.HeadFwd_m224B.raise hloc) hL hS hHid hA,
    hpl.update_fwd_m224B hget hwr hrd Value.walkHeadEq_adtHdr_m224B
      Value.walkHeadEq_adtHdr_m224B (Value.HeadFwd_m224B.raise hloc)
      (fun _ _ _ _ _ _ he => by cases he) hL hS hHid hA⟩

/-- **`outer_nf_syn` across a certified RAISE, in any frame** (round m354A; the syntactic twin of
    `Env.RaiseStepOuter_m174C.landing_m224B`): the raise keeps `K₁`'s walk head both ways
    (`Value.walkHeadEq_adtHdr_m224B`), `Env.OuterNFSyn_m349I.update_same_m354A`. -/
theorem Env.RaiseStepOuter_m174C.outerNFSyn_m354A {Γ : BC.LftCtx} {i : Nat} {Ω Ω' : Env}
    (h : Env.RaiseStepOuter_m174C D Δ Γ i Ω Ω') (hh : Ω'.hidden = Ω.hidden)
    (hanc : Ω'.anchors = Ω.anchors) (hnf : Env.OuterNFSyn_m349I Γ Ω) :
    Env.OuterNFSyn_m349I Γ Ω' := by
  obtain ⟨hstep, -, -⟩ := h
  obtain ⟨x, root, out, Q, T, n, αs, θ₀, τs, vs, ηs, ζ, φ, k, hk, P, T₁, n₁, αs₁, αs'₁, θ₁, τs₁,
    τs'₁, vs₁, ηs₁, φ₁, T_d₁, f', hget, -, hrK, hwK, -, -, hrc, hwP, -, -, -, -, -, -, -,
    rfl⟩ := hstep
  obtain ⟨hrd, hwr⟩ := Call.Env.fieldWrite_full hk hrK hwK hrc hwP
  exact hnf.update_same_m354A hget hwr hrd Value.walkHeadEq_adtHdr_m224B
    Value.walkHeadEq_adtHdr_m224B
    (fun a hl => absurd hl (Value.adt_not_hardLoanAt_m224B a))
    (fun _ h' => by simp [Value.SoftNode] at h') (fun _ h => absurd h (Value.noRbNe_of_m402A rfl _))
    (Env.frz_sub_of_iff_m367B subset_rfl (fun p => by rw [hanc]))
    (Env.chain_sub_of_iff_m354A (fun a => by rw [hh]) (fun p => by rw [hanc]))

/-- **`outer_mb_syn` across a certified RAISE, in any frame** (round m367B; the borrow twin of
    `Env.RaiseStepOuter_m174C.outerNFSyn_m354A`): the raised node is a folded value, no mutable
    borrow (`Env.OuterMbSyn_m353I.update_same_m367B`). -/
theorem Env.RaiseStepOuter_m174C.outerMbSyn_m367B {Γ : BC.LftCtx} {i : Nat} {Ω Ω' : Env}
    (h : Env.RaiseStepOuter_m174C D Δ Γ i Ω Ω') (hh : Ω'.hidden = Ω.hidden)
    (hanc : Ω'.anchors = Ω.anchors) (hmb : Env.OuterMbSyn_m353I Γ Ω) :
    Env.OuterMbSyn_m353I Γ Ω' := by
  obtain ⟨hstep, -, -⟩ := h
  obtain ⟨x, root, out, Q, T, n, αs, θ₀, τs, vs, ηs, ζ, φ, k, hk, P, T₁, n₁, αs₁, αs'₁, θ₁, τs₁,
    τs'₁, vs₁, ηs₁, φ₁, T_d₁, f', hget, -, hrK, hwK, -, -, hrc, hwP, -, -, -, -, -, -, -,
    rfl⟩ := hstep
  obtain ⟨hrd, hwr⟩ := Call.Env.fieldWrite_full hk hrK hwK hrc hwP
  exact hmb.update_same_m367B hget hwr hrd Value.walkHeadEq_adtHdr_m224B
    Value.walkHeadEq_adtHdr_m224B
    (fun _ _ _ _ _ _ he => by cases he)
    (Env.frz_sub_of_iff_m367B subset_rfl (fun p => by rw [hanc]))
    (Env.chain_sub_of_iff_m354A (fun a => by rw [hh]) (fun p => by rw [hanc]))

/-- **Lemma (k): a certified RAISE keeps `sim_inv`, in any frame** (round m177B; m174C's
    `Env.RaiseSimInv_m174C_stmt`, proved). `Env.RaiseStepOuter_m174C.retargetFacts` with
    `Env.RetargetFacts.simInvariantKept`, on the write path `Q ++ .field k :: P` of the raised
    fold `K₁`:
    - the borrows off the path are kept (`Env.update_keptFrom_pass`), those strictly below `K₁`
      too (`EnvWrite.keptFrom_belowSameFold_m177B`: the raise keeps `K₁`'s fields and hidden
      list);
    - the crossed positions: the outer-class rows by `Env.RetargetFacts.passCrossed_m144A` under
      the crossing gate, vacuous by clause 1 (`Env.CrossAllGood_m171C.of_zeroCross`); the written
      node is a folded value, no borrow (`Env.PassRowsAt.of_node`).
    **Landing clauses**: before round m224B, `loans_landed` / `promise_landed` of the outer frames
    went through the defaults `hllf` / `hplf` of `Env.RetargetFacts.simInvariantKept`, i.e. the row
    `Env.SimKitOpen.subtypeRetarget`; since round m224B they are
    `Env.RaiseStepOuter_m174C.landing_m224B` (clause 4 in its anchor-local form), no row.
    `hfvf` is the default
    (`Env.CoreSimInvariant.fksViewHidUnprotTODO`) before round m203A; since then F‴ₕ by
    `Env.SimInvariant.fksField_m203A` (rider `Value.MbFoldBack_m119D.retarget_m119D`). -/
theorem Env.RaiseStepOuter_m174C.simInvariant {Γ : BC.LftCtx} {i : Nat} {Ω Ω' : Env}
    (hinv : Env.SimInvariant D Δ Γ [] Ω) (h : Env.RaiseStepOuter_m174C D Δ Γ i Ω Ω') :
    Reorg D Δ Γ Ω Γ Ω' ∧ Env.SimInvariant D Δ Γ [] Ω' ∧ Ω'.toBC = Ω.toBC ∧
      Ω'.hidden = Ω.hidden ∧ Ω'.anchors = Ω.anchors := by
  obtain ⟨hr, hf, hto, ha⟩ := h.retargetFacts hinv.toCore
  /- round m224B (plan R-E): the stored landing clauses across the raise, no row -/
  have hland := h.landing_m224B hf.hidden ha
    (by simpa only [Env.consAnonList_nil] using hinv.loansLandedOuter)
    (by simpa only [Env.consAnonList_nil] using hinv.promiseLandedOuter)
  /- round m354A: `outer_nf_syn` across the raise -/
  have hnfR := h.outerNFSyn_m354A hf.hidden ha hinv.outerNFSyn_nil_m354A
  /- round m367B: `outer_mb_syn` across the raise -/
  have hmbR := h.outerMbSyn_m367B hf.hidden ha hinv.outerMbSyn_nil_m367B
  obtain ⟨hstep, hcert, -⟩ := h
  obtain ⟨x, root, out, Q, T, n, αs, θ₀, τs, vs, ηs, ζ, φ, k, hk, P, T₁, n₁, αs₁, αs'₁, θ₁, τs₁,
    τs'₁, vs₁, ηs₁, φ₁, T_d₁, f', hget, hQ, hrK, hwK, hwfK, hP, hrc, hwP, hT₁, hdata, -, -, -,
    hcwf, hre, rfl⟩ := hstep
  obtain ⟨hz, -, -, -⟩ := hcert x root out Q T n αs θ₀ τs vs ηs ζ φ k hk P T₁ n₁ αs₁ αs'₁
    θ₁ τs₁ τs'₁ vs₁ ηs₁ φ₁ f' hget hrK hwK rfl hrc hwP
  /- the anchor is unanchored (`hidden_wf`: no fold on a `⊥`-free path of a binding has an
     anchor) -/
  have hmem : (BC.Binder.named x, root) ∈ Ω.bindings := List.mem_of_getElem? hget
  have hhw : Env.HiddenWf Γ Ω := by simpa [Env.consAnonList] using hinv.hiddenWf
  obtain ⟨rfl, -⟩ : ζ = none ∧ _ := hrK.anchorsHidden
    (Value.FoldedSpineAlong.bot_not_mem_tuD hQ) (hhw.2.2.2 _ _ hmem)
  have hD : D.WellFormed := by
    have h' : Env.WellFormedAndLive D Δ Γ (Env.consAnonList [] Ω) := hinv.core.wellFormedAndLive
    exact h'.declsWf
  have hkill : (Env.hctx Γ Ω).killOpt none = Env.hctx Γ Ω :=
    BC.LftCtx.kill_eq_of_dead (.emptyDead rfl)
  have hl : Ω.lookup i = some root := by simp [Env.lookup, hget]
  have hrf : EnvRead Ω ⟨i, Q ++ [.field k]⟩ vs[k] :=
    EnvRead.append (EnvRead.base (π := ⟨i, Q⟩) hl hrK)
      (Read.cons_iff.mpr ⟨vs[k], by simp [Value.childAt, hk], .base rfl rfl⟩)
  have hHLf : vs[k].HiddenLive (Env.hctx Γ Ω) := fun η hη =>
    (Env.hctx_live_mem_iff Γ Ω η).mpr (.inr (hrf.hidden_subset η hη))
  /- the new field is well formed (as in `Env.LeafStepAtDepthF.reorg`) and re-checks in `Γ^Ω`:
     the data of `Env.RetargetFacts.passCrossed_m144A` -/
  obtain ⟨hwff, -⟩ := hwfK.foldedField hk
  obtain ⟨hsub, hwf₁'⟩ := Subtype.relaxFoldedHeaderData hD hT₁ hdata hcwf
  have hsubf : Subtype D Δ (Env.hctx Γ Ω) (Value.alphaAt (Env.hctx Γ Ω) ∅ root Q) Ω.loanSet
      vs[k] f' :=
    Subtype.write_spine hD P hP (fun h _ => by cases h) hwff hrc hwP hrf.loanSet_subset
      fun Λ'' _ => hsub Λ''
  have hwff' : f'.WellFormed D Δ (Env.hctx Γ Ω) (Value.alphaAt (Env.hctx Γ Ω) ∅ root Q) :=
    hwP.wellFormed_strict hwff (hwff.subtype (hHL := hHLf) hD hsubf) hwf₁'
  have hTd : ∃ T_d, D.HasTypeDecl T T_d ∧
      k < (T_d.fieldTypesExists n αs τs (ηs.map some)).length := by
    have hwfK'' := hwfK
    obtain ⟨T_d, hT, -, -, -, -, -, -, hlen, -⟩ := hwfK''
    simp only [Bool.false_eq_true, if_false, Option.map_some, Option.getD_some] at hlen
    exact ⟨T_d, hT, hlen ▸ hk⟩
  have hre' : ∀ T_d, D.HasTypeDecl T T_d →
      ∀ (hk' : k < (T_d.fieldTypesExists n αs τs (ηs.map some)).length),
        BC.Subtype D Δ.toBC (Env.hctx Γ Ω) (Value.alphaAt (Env.hctx Γ Ω) ∅ root Q)
          f'.toBC (T_d.fieldTypesExists n αs τs (ηs.map some))[k] := fun T_d hT hk' => by
    have h' := hre T_d hT hk'
    rwa [hkill] at h'
  /- the write path `Q ++ .field k :: P` -/
  have hwAll : Write root (Q ++ .field k :: P)
      (.adt T₁ n₁ false (some (αs'₁, θ₁)) τs'₁ vs₁ ηs₁ none φ₁) out :=
    Write.append hrK (.fieldAdt rfl (List.getElem?_eq_getElem hk) rfl rfl hwP) hwK
  have hr₀ : EnvRead Ω ⟨i, Q ++ .field k :: P⟩
      (.adt T₁ n₁ false (some (αs₁, θ₁)) τs₁ vs₁ ηs₁ none φ₁) :=
    .base hl (hrK.append (.fieldAdt rfl (List.getElem?_eq_getElem hk) rfl hrc))
  have hew : EnvWrite Ω ⟨i, Q ++ .field k :: P⟩
      (.adt T₁ n₁ false (some (αs'₁, θ₁)) τs'₁ vs₁ ηs₁ none φ₁) (Ω.update i out) :=
    .base hl hwAll rfl
  refine ⟨hr, hf.simInvariantKept hinv (Env.update_rest hget out)
    (fun q => Env.PassCrossedAt (Q ++ .field k :: P) q ∨
      (false = true ∧ ∃ e S, q = (Q ++ .field k :: P) ++ e :: S))
    (Env.update_keptFrom_pass hget hwAll
      (fun q => false = true ∧ ∃ e S, q = (Q ++ .field k :: P) ++ e :: S)
      fun e S _ _ _ _ _ _ _ hrd => ?_)
    (fun _ => Env.PassRowsAt.union Env.passCrossed_split_m144A
      (hf.passCrossed_m144A hinv hget hk hrK hwK hrc hwP (hwff'.weak hD).toBCWF hre' hTd
        (Env.crossGateRows_of_crossAllGood_m172A (Env.CrossAllGood_m171C.of_zeroCross hk hz hrc))
        fun _ _ _ _ _ _ _ he => by cases he).1
      (Env.PassRowsAt.of_node hew.read_written fun _ _ _ _ _ _ he => by cases he))
    /- round m203A (plan K3): F‴ₕ across the header raise (same fields and hidden lifetimes),
       no row `Env.SimKitOpen.fksVA` -/
    (hllf := fun _ => by simpa only [Env.consAnonList_nil] using hland.1)
    (hplf := fun _ => by simpa only [Env.consAnonList_nil] using hland.2)
    (hfvf := fun _ => hinv.fksField_m203A hk hget hQ hrK hwK
      (Value.LoanSpineAlong.foldedSpine P hP) hrc hwP hf.hidden ha
      (Value.MbFoldBack_m119D.retarget_m119D.toK_m126D _)
      fun _ P₁ e T' ℓ α₀ a τ_p_0 τ_p w _ hP₁ hr₁ _ _ _ _ _ => by
        subst hP₁
        obtain ⟨m, hm, hmR⟩ := Read.split hrc
        cases Read.det hm hr₁
        obtain ⟨c, hc, -⟩ := Read.cons_iff.mp hmR
        cases e with
        | deref => exact (hz P₁ T' ℓ α₀ (some a) τ_p_0 τ_p w rfl hr₁).elim
        | var | loan | cycle | bot | field _ | ifThenElse => simp [Value.childAt] at hc)
    /- round m252B: `outer_unexposed` across the raise, by clause 4 (`FoldPassRaiseMembers252.lean`) -/
    (houf := fun _ => hcert.outerUnexposed_m252B hinv hget hrK hwK hrc hwP ha)
    (hnff := fun _ => by simpa only [Env.consAnonList_nil] using hnfR)
    (hmbf := fun _ => by simpa only [Env.consAnonList_nil] using hmbR)
    (hpin2V := fun _ => (by simpa only [Env.consAnonList_nil] using hinv.curHiddenPinned2V :
      Env.CurHiddenPinned2V Γ Ω).sameChild_m216A hget
      (hrK.append (.fieldAdt rfl (List.getElem?_eq_getElem hk) rfl hrc)) hwAll
      (fun e => by cases e with | var | deref | loan | cycle | bot | field _ | ifThenElse => rfl)
      (fun _ hbl => hbl) (fun _ _ _ _ _ _ he => by cases he) hf.hidden (fun p => by rw [ha])),
    hto, hf.hidden, ha⟩
  refine EnvWrite.keptFrom_belowSameFold_m177B hr₀ hew
    (Value.SameFold.adtRaise_m174C T₁ n₁ (some (αs₁, θ₁)) (some (αs'₁, θ₁)) τs₁ τs'₁ vs₁ ηs₁
      none φ₁)
    (Env.update_sameBinder hget out) hrd ?_
  have hn := Env.not_visiblePath_below_folded hget hrK (.field k) (P ++ e :: S)
  change ¬ Ω.VisiblePath ⟨i, (Q ++ .field k :: P) ++ e :: S⟩
  simpa only [List.append_assoc, List.cons_append] using hn

/-! ## (l): P3-X across a certified RAISE -/

/- `Value.InArlArbContent.write_adtRaise_m177B` (activated contents are kept by a header rewrite
   of a folded value) moved to `Reorg/LandingFwd224.lean` in round m224B, unchanged. -/

/-- **Lemma (l), family-relative: P3-X across an N-form RAISE under the family-relative clause 5**
    (round m250A; m242C's `Env.RaiseStepOuterN_m242C.tuX_of_noNewCrossT`): as `tuN_m250A` for the
    exposure; the wrap-crossability pulls back by `Env.RaiseNoNewCrossT_m242C` at the family, the
    borrow being tracked. No row. (For `Env.RelaxStepAtDepthF` alone the statement is FALSE,
    m174C cp. 5.3.) -/
theorem Env.RaiseStepOuter_m174C.tuX_of_noNewCrossT_m250A {Γ : BC.LftCtx} {i : Nat} {Ω Ω' : Env}
    (hstep : Env.RelaxStepAtDepthF D Δ Γ i Ω Ω') (hcert : Env.RaiseCert_m174C D Δ Γ i Ω Ω')
    (L Φ : Nat → Finset Lifetime) (hT : Env.RaiseNoNewCrossT_m242C D L Φ i Ω Ω')
    (hP3 : Env.TrackedUncrossableX D L Φ Ω) : Env.TrackedUncrossableX D L Φ Ω' := by
  obtain ⟨x, root, out, Q, T, n, αs, θ₀, τs, vs, ηs, ζ, φ, k, hk, P, T₁, n₁, αs₁, αs'₁, θ₁, τs₁,
    τs'₁, vs₁, ηs₁, φ₁, T_d₁, f', hget, -, hrK, hwK, -, -, hrc, hwP, -, -, -, -, -, -, -,
    rfl⟩ := hstep
  obtain ⟨-, -, -, hloc⟩ := hcert x root out Q T n αs θ₀ τs vs ηs ζ φ k hk P T₁ n₁ αs₁ αs'₁
    θ₁ τs₁ τs'₁ vs₁ ηs₁ φ₁ f' hget hrK hwK rfl hrc hwP
  obtain ⟨hrd, hwr⟩ := Call.Env.fieldWrite_full hk hrK hwK hrc hwP
  have hS : ∀ Y, (Value.adt T₁ n₁ false (some (αs'₁, θ₁)) τs'₁ vs₁ ηs₁ none φ₁).FoldedSpineAlong Y →
      (Value.adt T₁ n₁ false (some (αs₁, θ₁)) τs₁ vs₁ ηs₁ none φ₁).FoldedSpineAlong Y := by
    intro Y hY
    cases Y with
    | nil => simp [Value.FoldedSpineAlong]
    | cons e Y =>
        cases e with
        | field j => simpa [Value.FoldedSpineAlong] using hY
        | var | deref | loan | cycle | bot | ifThenElse => simp [Value.FoldedSpineAlong] at hY
  refine hP3.update_m23 hget fun d y _ S ℓ α₀ α τ_p_0 τ_p w hrr htr hx hcr => ?_
  obtain ⟨α₁, w₀, hr₀, hα⟩ := Write.mutBorrow_read_back_same hrd hwr
    (fun e => by cases e with | var | deref | loan | cycle | bot | field | ifThenElse => rfl)
    (fun _ _ _ _ _ _ he => by cases he) hrr
  refine ⟨S, ℓ, α₀, α₁, τ_p_0, τ_p, w₀, hr₀, ?_,
    ⟨Value.FoldedSpineAlong.write_back_same hrd hwr hS hx.1,
      fun hb => hx.2.1 (hb.write_raise_m224B hwr hrd hloc),
      fun ha => hx.2.2 (ha.write_adtRaise_m177B hwr hrd)⟩,
    hT _ root out hget rfl d S ℓ α₀ α τ_p_0 τ_p w hrr htr hx hcr⟩
  rcases hα with rfl | hSW
  · exact htr
  · subst hSW
    cases Read.det hwr.readback hrr

/-- **Lemma (l): P3-X across a certified RAISE, every family** (round m177B; m174C's
    `Env.RaiseP3X_m174C_stmt`, proved; round m250A: from the N-form certificate and the move's
    family-relative clause 5 `Env.RaiseNoNewCrossX_m250A`, instantiated at the family, whose P3-X
    at the source is the hypothesis; `tuX_of_noNewCrossT_m250A`). Same statement as before the
    round: its reader `Env.FoldPassMove.tuX_m144A` is unchanged. No row. -/
theorem Env.RaiseStepOuter_m174C.tuX {Γ : BC.LftCtx} {i : Nat} {Ω Ω' : Env}
    (h : Env.RaiseStepOuter_m174C D Δ Γ i Ω Ω') (L Φ : Nat → Finset Lifetime)
    (hP3 : Env.TrackedUncrossableX D L Φ Ω) : Env.TrackedUncrossableX D L Φ Ω' :=
  Env.RaiseStepOuter_m174C.tuX_of_noNewCrossT_m250A h.1 h.2.1 L Φ (h.2.2 L Φ hP3) hP3

end BorrowCheck.LLBCA

end
