module

public import BorrowCheck.LLBCA.Proofs.Sim.Reorg.EndLifetimes.ExitLower
public import BorrowCheck.LLBCA.Proofs.Sim.Reorg.EndLifetimes.CrossVisible100
public import BorrowCheck.LLBCA.Proofs.Sim.Reorg.EndLifetimes.ExitNormPinD115
public import BorrowCheck.LLBCA.Proofs.Sim.Reorg.EndLifetimes.ActTUDef118
public import BorrowCheck.LLBCA.Proofs.Sim.Environment.OuterAnchSkel

/-!
# NORM through an activated reserved node (design v17 R24.3)

The live cascade at the End exit NORMs a mutable borrow `M` below folded values
(`Env.NormStepAtDepthF`). When `M`'s pin path crosses an activated reserved borrow or loan `u`,
that step asks `M`'s current lifetime dead, which a hidden lifetime is not (`Env.hctx`). The
LLBCα congruences Subtype-ActivatedReservedBorrow / -Loan keep `u`'s header, so the liveness of
`M`'s view is irrelevant there: what they ask is the re-check of `u`'s new content against its
stored type (`Value.actStored`), which at `M` is `&∅ mut ≤ &b mut` for `M`'s stored region `b`,
i.e. `b` dead or `∅`.

`Env.ActNormStep` is that NORM: `u` is read along a folded spine of a named binding, `M` along a
loan spine of `u`'s content crossing no further activated node, and the re-check is a premise. It
is a Reorg-Subtype keeping the FKS-free part of `sim_inv`, the BC view (`u`'s BC view is its
header only), the hidden lifetimes and the anchor pairs (`Env.ActNormStep.simInvariantCore_outer`).
Proof-side; no rule or invariant changes.
-/

@[expose] public section

namespace BorrowCheck.LLBCA

/-- A node is an activated reserved borrow or loan. -/
def Value.IsActivatedReserved : Value → Prop
  | .activatedResBorrow .. | .activatedResLoan .. => True
  | _ => False

/- `Value.actStored` is defined in `ActTUDef118.lean` (round m118A). -/

/-- An activated reserved node with its content replaced. -/
def Value.actSet : Value → Value → Value
  | .activatedResBorrow α τ_p β τ_f _, c' => .activatedResBorrow α τ_p β τ_f c'
  | .activatedResLoan α τ_p τ_c β τ_f _, c' => .activatedResLoan α τ_p τ_c β τ_f c'
  | v, _ => v

theorem Value.actStored_isActivatedReserved {u : Value} {τ : BC.Ty}
    (h : u.actStored = some τ) : u.IsActivatedReserved := by
  cases u with
  | activatedResBorrow => trivial
  | activatedResLoan => trivial
  | _ => simp [Value.actStored] at h

theorem Value.actStored_contentContainer {u : Value} {τ : BC.Ty}
    (h : u.actStored = some τ) (c' : Value) :
    u.IsContentContainer ∧ (u.actSet c').IsContentContainer := by
  cases u with
  | activatedResBorrow => exact ⟨trivial, trivial⟩
  | activatedResLoan => exact ⟨trivial, trivial⟩
  | _ => simp [Value.actStored] at h

theorem Value.actStored_toBC {u : Value} {τ : BC.Ty} (h : u.actStored = some τ)
    (c' : Value) : (u.actSet c').toBC = u.toBC := by
  cases u with
  | activatedResBorrow => simp only [Value.actSet, Value.toBC]
  | activatedResLoan => simp only [Value.actSet, Value.toBC]
  | _ => simp [Value.actStored] at h

theorem Value.actStored_visibleChildAt {u : Value} {τ : BC.Ty} (h : u.actStored = some τ)
    (e : PathElem) : u.visibleChildAt e = none := by
  cases u with
  | activatedResBorrow => simp [Value.visibleChildAt]
  | activatedResLoan => simp [Value.visibleChildAt]
  | _ => simp [Value.actStored] at h

/-- The write of an activated node's content. -/
theorem Value.actStored_write {u : Value} {τ : BC.Ty} (h : u.actStored = some τ)
    (c' : Value) : Write u [.loan] c' (u.actSet c') := by
  cases u with
  | activatedResBorrow => exact .activatedResBorrow rfl rfl rfl (.base rfl rfl)
  | activatedResLoan => exact .activatedResLoan rfl rfl rfl (.base rfl rfl)
  | _ => simp [Value.actStored] at h

/-- The content of an activated node is well formed in the node's context. -/
theorem Value.actStored_wellFormed {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : BC.LftCtx}
    {Α : BC.LftSet} {ad : Bool} {u c : Value} {τ : BC.Ty} (h : u.actStored = some τ)
    (hc : u.childAt .loan = some c) (hwf : u.WellFormed D Δ Γ Α ad) :
    c.WellFormed D Δ Γ Α ad := by
  cases u with
  | activatedResBorrow =>
      simp only [Value.childAt, Option.some.injEq] at hc
      subst hc
      exact hwf.2.1
  | activatedResLoan =>
      simp only [Value.childAt, Option.some.injEq] at hc
      subst hc
      exact hwf.2.2.1
  | _ => simp [Value.actStored] at h

/-- **Subtype-ActivatedReservedBorrow / -Loan with the header kept**: a subtype of the content
    whose BC view re-checks against the stored type. -/
theorem Subtype.actSet {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : BC.LftCtx} {Α : BC.LftSet}
    {Λ : Finset LoanId} {ad : Bool} {u c c' : Value} {τ : BC.Ty} (h : u.actStored = some τ)
    (hc : u.childAt .loan = some c) (hwf : u.WellFormed D Δ Γ Α ad)
    (hsub : Subtype D Δ Γ Α Λ c c') (hre : BC.Subtype D Δ.toBC Γ Α c'.toBC τ) :
    Subtype D Δ Γ Α Λ u (u.actSet c') := by
  cases u with
  | activatedResBorrow =>
      simp only [Value.childAt, Option.some.injEq] at hc
      subst hc
      simp only [Value.actStored, Option.some.injEq] at h
      subst h
      exact .activatedResBorrow rfl rfl (.reflOld rfl) hsub hre
  | activatedResLoan =>
      simp only [Value.childAt, Option.some.injEq] at hc
      subst hc
      simp only [Value.actStored, Option.some.injEq] at h
      subst h
      exact .activatedResLoan rfl rfl (.reflOld rfl) hwf.1 hsub hre
  | _ => simp [Value.actStored] at h

/-- An activated node with a well-formed content re-checking against its stored type is well
    formed. -/
theorem Value.WellFormed.actSet {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : BC.LftCtx}
    {Α : BC.LftSet} {ad : Bool} {u c' : Value} {τ : BC.Ty} (h : u.actStored = some τ)
    (hwf : u.WellFormed D Δ Γ Α ad) (hwfc : c'.WellFormed D Δ Γ Α ad)
    (hre : BC.Subtype D Δ.toBC Γ Α c'.toBC τ) : (u.actSet c').WellFormed D Δ Γ Α ad := by
  cases u with
  | activatedResBorrow =>
      simp only [Value.actStored, Option.some.injEq] at h
      subst h
      exact ⟨hwf.1, hwfc, hre⟩
  | activatedResLoan =>
      simp only [Value.actStored, Option.some.injEq] at h
      subst h
      exact ⟨hwf.1, hwf.2.1, hwfc, hre⟩
  | _ => simp [Value.actStored] at h

/-- **NORM through an activated reserved node** (design v17 R24.3): in the named binding `i`, the
    activated reserved borrow or loan `u` is read at `Q` along a folded spine; inside its content
    `c`, the mutable borrow `M` at the loan spine `P` (crossing no further activated node) gets
    the current lifetime `∅` (Subtype-MutableBorrow, `LftGe α ∅`). `u`'s header is kept
    (Subtype-ActivatedReservedBorrow / -Loan with `BC.Subtype.refl` on the header), so its BC
    view is unchanged; the re-check of the new content against `u`'s stored type is the premise
    (at `M`: `&∅ mut ≤ &b mut` for `M`'s stored region `b`, i.e. `b` dead or `∅`). The nodes on
    `P` with a hard initial lifetime (reserved loans) have it frozen or hidden. Round m100A (plan
    R3a of `reports/bc3-wC-m96.md`): in an outer frame the step records that a crossed anchor is
    BC-visible (`Env.CrossVisible_m100A`, read by the row `crossGapTracked_m131A` until round m213A); its image
    clause `Env.ActNormCrossImg_m96C` (read by ACT-TU⁺'s consumer only) was removed in round
    m137A. Round m105A
    (`reports/bc3-wA-m105.md`, the corrected statements of `reports/bc3-wA-m100.md`
    Checkpoint 2): in an outer frame the step also records `M`'s full form (the normed borrow is a
    fresh subject of the caller kill-steps and outer forms, read by
    `Call.Env.KillCarry.of_norm_m105A`) and that no node strictly above `M` on `P` has a hard
    initial lifetime (the covers). Round m118A (`reports/bc3-wI-m115.md` Checkpoint 1): in an
    outer frame the step also records the dead-view crossing fact `Env.NormCrossHAt_m105A` (as
    F-H is recorded by the activated WRAP); every producer supplies it — vacuously, since a crossed
    dead borrow with its full form is pinned by PIN-D before any ActNORM
    (`Env.NormCrossHAt_m105A.of_notPinD_m115I`), or because nothing is crossed. Round m128C's
    hidden-below clause (`Env.ActHidBelow_m128C`, read by ACT-HF's consumer only) was removed in
    round m137A. Round m133A (design KEEP,
    `reports/bc3-wA-m131.md` Checkpoint 5): in an outer frame the step also records the crossing
    clause `Env.ActCrossKeepG_m131A` — every mutable borrow of `c` crossed by `P` keeps its typings
    in every killed context of `Γ^Ω`, or is in the NORM gap `Env.NormGap_m133A` of `M`'s view (the
    producer computes it with `Env.normCross_retype_or_rec`) — read by the kill carry
    (`Env.ActNormStep.killCarry_m105A`). Round m213A (round G0 of `reports/bc3-wC-m209.md`): the
    crossing clause is the **kept form** `Env.ActCrossKeptT_m131A` at the trivial class (the gap
    disjunct and the residue row `crossGapTracked_m131A` that read it are deleted): both producers
    cross nothing in an outer frame (`P = []`, or the walk's violator at a structural path of a
    visible activated reserved loan's given-back value, `Env.WalkViolator.actCrossKept_outer_m209C`);
    the visibility clause was kept, no longer read; round m216A removed it (no reader, confirmed by
    the build). Round m233A (round C5 of `reports/bc3-wI-m230.md`): in the current frame the step
    records (CF) at the written position (`Env.CrossNonSubj_m230I`; both producers write at a
    prefix of the walk's violator's path, `Env.WalkViolator.crossNonSubj_m230I`), read by the End
    kit for F‴ₕ (`Env.FksViewHidUnprot_m112D.sameFoldCF_m230I`). Round m449B (R1 of
    `reports/bc3-wI-m444.md`, verdict ADOPT of `reports/bc3-wC-m445.md`): the hard-initial clause
    (nodes on `P` with a hard initial lifetime have it frozen or hidden) is asked in an OUTER frame
    only; its one reader `Env.RetargetFacts.actNormStep` needs it only for the outer frames'
    covers. -/
def Env.ActNormStep (D : BC.DeclCtx) (Δ : TyVarCtx) (Γ : BC.LftCtx) (i : Nat)
    (Ω Ω' : Env) : Prop :=
  ∃ (x : String) (root out : Value) (Q : PathElems) (u c c' : Value) (τ_s : BC.Ty)
    (P : PathElems) (ℓ : LoanId) (α₀ : Lifetime) (α : Option Lifetime) (τ_p_0 τ_p : BC.Ty)
    (w : Value),
    Ω.bindings[i]? = some (.named x, root) ∧
    root.FoldedSpineAlong Q ∧ Read root Q u ∧ Write root Q (u.actSet c') out ∧
    u.actStored = some τ_s ∧ u.childAt .loan = some c ∧
    u.WellFormed D Δ (Env.hctx Γ Ω) (Value.alphaAt (Env.hctx Γ Ω) ∅ root Q) ∧
    c.LoanSpineAlong false P ∧
    Read c P (.mutBorrow ℓ α₀ α τ_p_0 τ_p w) ∧
    Write c P (.mutBorrow ℓ α₀ none τ_p_0 τ_p w) c' ∧
    (Ω.curFrame.bindings.length ≤ i → ∀ P' S x, P = P' ++ S → Read c P' x →
      c.ForgetFreeAlong P' → ∀ a ∈ x.hardInitLfts, a ∈ Γ.frozen ∨ a ∈ Ω.hidden) ∧
    (.mutBorrow ℓ α₀ α τ_p_0 τ_p w : Value).WellFormed D Δ (Env.hctx Γ Ω)
      (Value.alphaAt (Env.hctx Γ Ω) (Value.alphaAt (Env.hctx Γ Ω) ∅ root Q) c P) ∧
    BC.Subtype D Δ.toBC (Env.hctx Γ Ω) (Value.alphaAt (Env.hctx Γ Ω) ∅ root Q) c'.toBC τ_s ∧
    ((Ω.curFrame.bindings.length ≤ i →
        HasType D Δ (Env.hctx Γ Ω) ∅ w τ_p ∧
        (∀ P' S y, P = P' ++ S → S ≠ [] → Read c P' y → y.hardInitLfts = ∅) ∧
        Env.NormCrossHAt_m105A D Δ Ω c P (.mutBorrow ℓ α₀ none τ_p_0 τ_p w)
          (Env.hctx Γ.thaw Ω) ∧
        Env.ActCrossKeptT_m131A D Δ (Env.hctx Γ Ω) (fun _ _ => True) c c' P) ∧
      (¬ Ω.curFrame.bindings.length ≤ i → Env.CrossNonSubj_m230I Γ Ω ⟨i, Q ++ .loan :: P⟩)) ∧
    Ω' = Ω.update i out

/-- The read and the write of an activated NORM, through the activated node. -/
theorem Env.ActNormStep.readWrite {root out u c c' old new : Value} {Q P : PathElems}
    {τ_s : BC.Ty} (hrK : Read root Q u) (hwK : Write root Q (u.actSet c') out)
    (hs : u.actStored = some τ_s) (hc : u.childAt .loan = some c) (hrc : Read c P old)
    (hwP : Write c P new c') :
    Read root (Q ++ .loan :: P) old ∧ Write root (Q ++ .loan :: P) new out ∧
      Read u (.loan :: P) old ∧ Write u (.loan :: P) new (u.actSet c') ∧
      Write root (Q ++ [.loan]) c' out := by
  have hru : Read u (.loan :: P) old := Read.cons_iff.mpr ⟨c, hc, hrc⟩
  have hwl := Value.actStored_write hs c'
  have hwu : Write u (.loan :: P) new (u.actSet c') := by
    have h := Write.append (Read.cons_iff.mpr ⟨c, hc, .base rfl rfl⟩) hwP hwl
    simpa using h
  exact ⟨hrK.append hru, Write.append hrK hwu hwK, hru, hwu, Write.append hrK hwl hwK⟩

/-- **One activated NORM is a `Reorg-Subtype`** keeping the structural invariants and the BC
    view. -/
theorem Env.ActNormStep.reorg {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : BC.LftCtx} {i : Nat}
    {Ω Ω' : Env}
    (hwf : Env.WellFormedAndLive D Δ Γ Ω) (hhw : Env.HiddenWf Γ Ω) (hacyc : Ω.BorrowDepAcyclic)
    (hcc : Ω.ClosedCycles) (h : Env.ActNormStep D Δ Γ i Ω Ω') :
    Reorg D Δ Γ Ω Γ Ω' ∧ Env.WellFormedAndLive D Δ Γ Ω' ∧ Ω'.BorrowDepAcyclic ∧
      Ω'.ClosedCycles ∧ Ω'.toBC = Ω.toBC ∧
      RetargetedBindings D Δ Γ Ω Ω.loanSet Ω.bindings Ω'.bindings ∧
      Ω'.hidden = Ω.hidden ∧ Ω'.anchors = Ω.anchors := by
  obtain ⟨x, root, out, Q, u, c, c', τ_s, P, ℓ, α₀, α, τ_p_0, τ_p, w, hget, hQ, hrK, hwK, hs,
    hc, hwfK, hP, hrc, hwP, -, hcwf, hre, -, rfl⟩ := h
  obtain ⟨hrAll, hwAll, -, -, -⟩ := Env.ActNormStep.readWrite hrK hwK hs hc hrc hwP
  have hD : D.WellFormed := hwf.declsWf
  set Γh := Env.hctx Γ Ω
  set ΑK := Value.alphaAt Γh ∅ root Q
  have hmem : (BC.Binder.named x, root) ∈ Ω.bindings := List.mem_of_getElem? hget
  have hl : Ω.lookup i = some root := by simp [Env.lookup, hget]
  have hrootRead : EnvRead Ω ⟨i, []⟩ root := .base hl (.base rfl rfl)
  have hwfRoot := hwf.bindingsWf _ hmem
  have halRoot : root.AllValidLifetimes Γh := hwf.allLive_read_hctx hrootRead
  have hHL : root.HiddenLive Γh := fun η hη =>
    (Env.hctx_live_mem_iff Γ Ω η).mpr (.inr (hrootRead.hidden_subset η hη))
  have hrf : EnvRead Ω ⟨i, Q ++ [.loan]⟩ c :=
    EnvRead.append (EnvRead.base (π := ⟨i, Q⟩) hl hrK) (Read.cons_iff.mpr ⟨c, hc, .base rfl rfl⟩)
  have hHLf : c.HiddenLive Γh := fun η hη =>
    (Env.hctx_live_mem_iff Γ Ω η).mpr (.inr (hrf.hidden_subset η hη))
  have hwff : c.WellFormed D Δ Γh ΑK := Value.actStored_wellFormed hs hc hwfK
  -- the content: LLBCα subtyping and well-formedness
  have hsubf : ∀ Λ', Ω.loanSet ⊆ Λ' → Subtype D Δ Γh ΑK Λ' c c' := fun Λ' hΛ' =>
    Subtype.write_spine hD P hP (fun h => by cases h) hwff hrc hwP
      (hrf.loanSet_subset.trans hΛ') fun _ _ =>
        .mutBorrow rfl rfl (BC.LftLe.deadLe (.emptyDead rfl)) (.reflOld rfl) (.refl rfl)
  have hnwf : (Value.mutBorrow ℓ α₀ none τ_p_0 τ_p w).WellFormed D Δ Γh
      (Value.alphaAt Γh ΑK c P) := by
    obtain ⟨-, h2⟩ := hcwf
    exact ⟨BC.LftLe.deadLe (.emptyDead rfl), h2⟩
  have hwff' : c'.WellFormed D Δ Γh ΑK :=
    hwP.wellFormed_strict hwff (hwff.subtype (hHL := hHLf) hD (hsubf _ subset_rfl)) hnwf
  have hwfK' : (u.actSet c').WellFormed D Δ Γh ΑK := Value.WellFormed.actSet hs hwfK hwff' hre
  -- the root
  have hto : (u.actSet c').toBC = u.toBC := Value.actStored_toBC hs c'
  have hs' : Subtype D Δ Γh ∅ Ω.loanSet root out :=
    Subtype.congr_of_toBC_eq hD Q hQ hrK hwK hto hwfRoot.to_allowDead (fun Λ' hΛ' =>
      Subtype.actSet hs hc hwfK (hsubf Λ' hΛ') hre) _ subset_rfl
  have hwfOut := hwK.wellFormed_strict hwfRoot (hwfRoot.subtype (hHL := hHL) hD hs') hwfK'
  have halOut := halRoot.write hwAll (by
    obtain ⟨h1, -, h3, h4, h5⟩ := halRoot.read hrAll
    exact ⟨h1, BC.LftValid_none, h3, h4, h5⟩)
  -- linkage
  have hrcE : EnvRead Ω ⟨i, Q ++ .loan :: P⟩ (.mutBorrow ℓ α₀ α τ_p_0 τ_p w) := .base hl hrAll
  have hmbOut : out.MutBorrowLinked D Δ Γh Ω :=
    hwAll.mutBorrowLinked (hwf.mutBorrowLinked_hctx_of_envRead hrootRead)
      (Value.mutBorrowLinked_norm (hwf.mutBorrowLinked_hctx_of_envRead hrcE))
  have hsbOut : out.SharedBorrowLinked D Δ Γh Ω :=
    hwAll.sharedBorrowLinked (hwf.sharedBorrowLinked_hctx_of_envRead hrootRead)
      (Value.sharedBorrowLinked_norm (hwf.sharedBorrowLinked_hctx_of_envRead hrcE))
  have hb := RetargetedBindings.updateNamed hwf hget rfl hs' halOut hwfOut hmbOut hsbOut
    (Value.ACKept.of_anchors (hwAll.anchors_of_anchors hrAll ⟨id, id⟩))
  have hwf' := hb.wellFormedAndLive_of_hidden_eq hD (hwf.mono_allowDead)
  have hvv := Env.VariantsValid.update_of_hiddenWf_m637 hwf'.allLive hhw hget hb.hidden_eq
    (hwK.toBC_congr hrK hto)
  exact ⟨Reorg.single (DirectReorg.subtype rfl (hb.envSubtype (Env.frames_update _ _ _).symm)
      hwf'.allLive hvv),
    hwf', hb.borrowDepAcyclic hD hwf.toWellFormed hwf'.toWellFormed hacyc,
    hcc.update_subtype hl hs', Env.toBC_update_of_toBC hl (hwK.toBC_congr hrK hto),
    hb, hb.hidden_eq, hb.anchors_eq⟩

/-- **Activated NORM in any frame, retarget data** (as `Env.RetargetFacts.normStepAtDepthF`,
    with the activated node as the content container): in the current frame the outer frames are
    untouched (`Env.OuterRevealedCovered.of_outFrames_hctx`); in an outer frame the walk reads the
    guarded hard-initial clause. -/
theorem Env.RetargetFacts.actNormStep {D : BC.DeclCtx} {Δ : TyVarCtx}
    {Γ : BC.LftCtx} {i : Nat} {Ω Ω' : Env} (hinv : Env.SimInvariantCore D Δ Γ Ω)
    (h : Env.ActNormStep D Δ Γ i Ω Ω') :
    Reorg D Δ Γ Ω Γ Ω' ∧ Env.RetargetFacts D Δ Γ Ω Ω' ∧ Ω'.toBC = Ω.toBC ∧
      Ω'.anchors = Ω.anchors := by
  have hwf : Env.WellFormedAndLive D Δ Γ Ω := by
    simpa only [Env.consAnonList_nil] using hinv.core.wellFormedAndLive
  obtain ⟨hr, -, -, -, hto, hb, hh, ha⟩ :=
    h.reorg hwf hinv.hiddenWf hinv.borrowDepAcyclic hinv.closedCycles
  obtain ⟨x, root, out, Q, u, c, c', τ_s, P, ℓ, α₀, α, τ_p_0, τ_p, w, hget, -, hrK, hwK, hs,
    hc, -, hP, hrc, hwP, hP37, -, -, -, rfl⟩ := h
  obtain ⟨hrAll, hwAll, hru, hwu, hwe⟩ := Env.ActNormStep.readWrite hrK hwK hs hc hrc hwP
  have hl : Ω.lookup i = some root := by simp [Env.lookup, hget]
  obtain ⟨hctK, hctK'⟩ := Value.actStored_contentContainer hs c'
  have hto' : out.toBC = root.toBC := Write.toBC_through hwe hrK hctK
  have hin' : out.initLfts = root.initLfts :=
    Write.initLfts_congr hwK hrK (by rw [Value.IsContentContainer.initLfts_eq hctK,
      Value.IsContentContainer.initLfts_eq hctK'])
  obtain ⟨⟨t, ht⟩⟩ := Value.walkTree_writeAt_spine
    (let ⟨⟨t₀, ht₀⟩⟩ := Value.walkTree_norm ℓ α₀ α τ_p_0 τ_p w; ⟨⟨t₀, ht₀.spineGood⟩⟩)
    P hP hrc hwP
  have horc : Env.OuterRevealedCovered D Δ Γ (Ω.update i out) := by
    by_cases hcur : i < Ω.curFrame.bindings.length
    · exact hinv.outerRevealedCovered.of_outFrames_hctx
        (fun p hp => by rwa [Env.outFrames_update_of_lt Ω i out hcur] at hp)
        (fun a => by rw [hh]) hb.hctx_eq
    refine Env.OuterRevealedCovered.walk hinv.outerRevealedCovered hwf hinv.hiddenWf hl hrK
      hctK hc hwe t (fun P' y hcr hy hff a ha' => ?_) (fun a => by rw [hh]) hb.hctx_eq
    rcases ht P' y hcr hy with h0 | ⟨S, hS⟩
    · rw [h0] at ha'
      exact absurd ha' (Finset.notMem_empty a)
    · exact hP37 (Nat.le_of_not_lt hcur) P' S y hS hy hff a ha'
  have hres : root.ResKept out := hwK.resKept_of fun r hr' => by
    obtain rfl := hr'.det hrK
    exact hwu.resKept_of fun r' hr'' x hx => by
      obtain rfl := hr''.det hru
      simpa [Value.resFalseLoans] using hx
  exact ⟨hr, Env.RetargetFacts.updateAny hinv.hiddenWf hget hb hh hto' hin' hres horc
    (fun _ => Value.AnchStep_m155I.mbView_m166A hrAll hwAll), hto, ha⟩

/-- **Activated NORM keeps the FKS-free part of `sim_inv` in any frame** (as
    `Env.NormStepAtDepthF.simInvariantCore_outer`). -/
theorem Env.ActNormStep.simInvariantCore_outer {D : BC.DeclCtx} {Δ : TyVarCtx}
    {Γ : BC.LftCtx} {i : Nat} {Ω Ω' : Env} (hinv : Env.SimInvariantCore D Δ Γ Ω)
    (h : Env.ActNormStep D Δ Γ i Ω Ω') :
    Reorg D Δ Γ Ω Γ Ω' ∧ Env.SimInvariantCore D Δ Γ Ω' ∧ Ω'.toBC = Ω.toBC ∧
      Ω'.hidden = Ω.hidden ∧ Ω'.anchors = Ω.anchors := by
  obtain ⟨hr, hf, hto, ha⟩ := Env.RetargetFacts.actNormStep hinv h
  exact ⟨hr, hf.simInvariantCore hinv, hto, hf.hidden, ha⟩

/-- The lifetimes of an activated node's stored type are in its BC view (its header). -/
theorem Value.actStored_lifetimes {u : Value} {τ : BC.Ty} (h : u.actStored = some τ) :
    τ.lifetimes ⊆ u.toBC.lifetimes := by
  cases u with
  | activatedResBorrow =>
      simp only [Value.actStored, Option.some.injEq] at h
      subst h
      intro a ha
      simp only [BC.Ty.lifetimes, Finset.mem_union] at ha ⊢
      simp only [Value.toBC, BC.Ty.lifetimes, Finset.mem_union]
      tauto
  | activatedResLoan =>
      simp only [Value.actStored, Option.some.injEq] at h
      subst h
      intro a ha
      simp only [BC.Ty.lifetimes, Finset.mem_union] at ha ⊢
      simp only [Value.toBC, BC.Ty.lifetimes, Finset.mem_union]
      tauto
  | _ => simp [Value.actStored] at h

/-- **`activated_region_visible`** (design v17 R24.3): the stored type of an activated reserved
    node at a visible path of a named binding has no hidden lifetime (`hidden_wf`: the node's
    header, which carries its stored types, is in the binding's BC view). So the region `b` of a
    borrow below it, read from that stored type, is not hidden. -/
theorem Env.activated_region_visible {Γ : BC.LftCtx} {Ω : Env} (hhw : Env.HiddenWf Γ Ω)
    {p : Nat} {x : String} {root u : Value} {Q : PathElems} {τ : BC.Ty}
    (hget : Ω.bindings[p]? = some (.named x, root)) (hrK : Read root Q u)
    (hvis : root.VisibleAlong Q) (hs : u.actStored = some τ) :
    Ω.hidden.toFinset ∩ τ.lifetimes = ∅ := by
  have h0 := hhw.2.2.1 x root (List.mem_of_getElem? hget)
  apply Finset.eq_empty_of_forall_notMem
  intro a ha
  obtain ⟨ha₁, ha₂⟩ := Finset.mem_inter.mp ha
  have ha₃ : a ∈ root.toBC.lifetimes :=
    hrK.toBC_lifetimes_subset hvis (Value.actStored_lifetimes hs ha₂)
  have : a ∈ Ω.hidden.toFinset ∩ root.toBC.lifetimes := Finset.mem_inter.mpr ⟨ha₁, ha₃⟩
  rw [h0] at this
  exact Finset.notMem_empty a this

/-- The region of a mutable borrow below that of a mutable borrow it is a trans-free subtype
    of: `&α mut ≤ &β mut` gives `LftGe α β`. -/
theorem BC.SubtypeTF.mutBorrow_lftLe {D : BC.DeclCtx} {Δ : BC.TyVarCtx} {Γ : BC.LftCtx}
    {Α : BC.LftSet} {α β : Option Lifetime} {τ_p τ_c τ'_p τ'_c : BC.Ty}
    (h : BC.SubtypeTF D Δ Γ Α (.mutBorrow α τ_p τ_c) (.mutBorrow β τ'_p τ'_c)) :
    BC.LftLe Γ β α := by
  cases h with
  | refl he =>
      simp only [BC.Ty.mutBorrow.injEq] at he
      have e := congrArg BC.LftVar.toFree? he.1
      simp only [BC.LftVar.monadLift_eq_ofOpt, BC.LftVar.toFree?_ofOpt] at e
      subst e
      exact .reflOld rfl
  | mutBorrow h0 h1 hge _ _ _ =>
      simp only [BC.Ty.mutBorrow.injEq] at h0 h1
      have e₀ := congrArg BC.LftVar.toFree? h0.1
      have e₁ := congrArg BC.LftVar.toFree? h1.1
      simp only [BC.LftVar.monadLift_eq_ofOpt, BC.LftVar.toFree?_ofOpt] at e₀ e₁
      subst e₀ e₁
      exact hge
  | mutBorrowDeadRight h1 hd _ _ _ =>
      simp only [BC.Ty.mutBorrow.injEq] at h1
      have e₁ := congrArg BC.LftVar.toFree? h1.1
      simp only [BC.LftVar.monadLift_eq_ofOpt, BC.LftVar.toFree?_ofOpt] at e₁
      subst e₁
      exact .deadLe hd
  | _ => simp_all

end BorrowCheck.LLBCA

end
