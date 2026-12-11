module

public import BorrowCheck.LLBCA.Proofs.Sim.Reorg.EndLifetimes.HideShr356

/-!
# SYNC-A: ActLOWER with an activated node as container (round m424A)

`reports/bc3-wI-m406.md` R5 (crate K6F: an activated reserved loan whose stored future is stale —
`'j` hidden after its raise — nested in the content of a second activated node, current frame, no
fold), as corrected by `reports/bc3-wC-m408.md` cp. 3–4 (crate K6F-B): the 9th kind of the exit
cascade, **SYNC-A** (`Env.ActLowerAStep_m424A`, m408C's `Env.ActLowerAStep_m408C` of
`Tests/M408CStepsScratch.lean`). In the named binding `i` of the CURRENT frame, the activated node
`u₀` read at `Q` along a folded spine holds, at a loan spine `S` of its content `c₀`, an activated
reserved loan `ARL(a, τ_p, τ_c, β, τ_f, c)`, which gets the future `τ'_f`:

* **existential** (m408C correction (i)): any `τ'_f` with the header raise
  `res_loan(…, τ_f) ≤ res_loan(…, τ'_f)` at the node's index (LLBCα Subtype-ActivatedReservedLoan),
  the content re-checking `toBC c ≤ mut_loan β τ'_f`, and `u₀`'s re-check of the new content against
  its stored type (Subtype-ActivatedReservedLoan / -Borrow at `u₀`, `Subtype.actSet`) — not "the
  image in `u₀`'s stored type" (at K6F-B the image has another `⊥`-skeleton);
* ActLOWER's `eraseLifetimes` clause was kept here until round m446B (SYNC-B,
  `reports/bc3-wC-m442.md`): it had ONE reader (the End kit's landing pair, now carried by the
  current-frame transport `updateCur_m350B`) and blocked crate K6F-NBI (a future whose re-choice
  puts a `⊥` above an invariant inner header), so it is DELETED;
* **current frame only**, with (CF) at the write position (correction (iii)).

The content is kept, `u₀`'s header (hence the BC view) is untouched. The written node has the
children of the overwritten one (`Value.SameFold.arlFuture`): every cascade consumer treats it as
`Value.HeaderChange`'s third alternative; its container is ActHIDE's (an activated node's content).
Proof-side; no rule or invariant changes.
-/

@[expose] public section

namespace BorrowCheck.LLBCA

/-- **SYNC-A** (round m424A; m408C's `Env.ActLowerAStep_m408C`): in the named binding `i` of the
    CURRENT frame, the activated node `u₀` read at `Q` along a folded spine holds, at a loan spine `S`
    of its content `c₀`, an activated reserved loan `ARL(a, τ_p, τ_c, β, τ_f, c)`, which gets the
    future `τ'_f` (existential: the header raise at the node's index, the content re-checking against
    it, `u₀`'s re-check of the new content), content kept; (CF) at the write position. Round m446B
    (SYNC-B): ActLOWER's erasure clause `τ'_f.eraseLifetimes = τ_f.eraseLifetimes` is deleted. -/
def Env.ActLowerAStep_m424A (D : BC.DeclCtx) (Δ : TyVarCtx) (Γ : BC.LftCtx) (i : Nat)
    (Ω Ω' : Env) : Prop :=
  ∃ (x : String) (root out : Value) (Q : PathElems) (u₀ c₀ c₀' : Value) (τ_s : BC.Ty)
    (S : PathElems) (a : Option Lifetime) (τ_p τ_c : BC.Ty) (β : Option Lifetime)
    (τ_f τ'_f : BC.Ty) (c : Value),
    Ω.bindings[i]? = some (.named x, root) ∧
    root.FoldedSpineAlong Q ∧ Read root Q u₀ ∧ Write root Q (u₀.actSet c₀') out ∧
    u₀.actStored = some τ_s ∧ u₀.childAt .loan = some c₀ ∧
    u₀.WellFormed D Δ (Env.hctx Γ Ω) (Value.alphaAt (Env.hctx Γ Ω) ∅ root Q) ∧
    c₀.LoanSpineAlong false S ∧
    Read c₀ S (.activatedResLoan a τ_p τ_c β τ_f c) ∧
    Write c₀ S (.activatedResLoan a τ_p τ_c β τ'_f c) c₀' ∧
    (Value.activatedResLoan a τ_p τ_c β τ_f c).WellFormed D Δ (Env.hctx Γ Ω)
      (Value.alphaAt (Env.hctx Γ Ω) (Value.alphaAt (Env.hctx Γ Ω) ∅ root Q) c₀ S) ∧
    BC.Subtype D Δ.toBC (Env.hctx Γ Ω)
      (Value.alphaAt (Env.hctx Γ Ω) (Value.alphaAt (Env.hctx Γ Ω) ∅ root Q) c₀ S)
      (.resLoan a τ_p τ_c β τ_f) (.resLoan a τ_p τ_c β τ'_f) ∧
    BC.Ty.WellFormed D Δ.toBC (.resLoan a τ_p τ_c β τ'_f) ∧
    τ'_f.ValidLifetimes (Env.hctx Γ Ω) ∧
    BC.Subtype D Δ.toBC (Env.hctx Γ Ω)
      (Value.alphaAt (Env.hctx Γ Ω) (Value.alphaAt (Env.hctx Γ Ω) ∅ root Q) c₀ S)
      c.toBC (.mutLoan β τ'_f) ∧
    BC.Subtype D Δ.toBC (Env.hctx Γ Ω) (Value.alphaAt (Env.hctx Γ Ω) ∅ root Q) c₀'.toBC τ_s ∧
    i < Ω.curFrame.bindings.length ∧ Env.CrossNonSubj_m230I Γ Ω ⟨i, Q ++ .loan :: S⟩ ∧
    Ω' = Ω.update i out

/-- The read and the write of a SYNC-A at its position. -/
theorem Env.ActLowerAStep_m424A.pos {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : BC.LftCtx}
    {i : Nat} {Ω Ω' : Env} (h : Env.ActLowerAStep_m424A D Δ Γ i Ω Ω') :
    ∃ (x : String) (root out : Value) (Q S : PathElems) (u₀ c₀ c₀' : Value) (τ_s : BC.Ty)
      (a : Option Lifetime) (τ_p τ_c : BC.Ty) (β : Option Lifetime) (τ_f τ'_f : BC.Ty)
      (c : Value),
      Ω.bindings[i]? = some (.named x, root) ∧ Read root Q u₀ ∧
      Write root Q (u₀.actSet c₀') out ∧ u₀.actStored = some τ_s ∧
      u₀.childAt .loan = some c₀ ∧ c₀.LoanSpineAlong false S ∧
      Read c₀ S (.activatedResLoan a τ_p τ_c β τ_f c) ∧
      Write c₀ S (.activatedResLoan a τ_p τ_c β τ'_f c) c₀' ∧
      Read root (Q ++ .loan :: S) (.activatedResLoan a τ_p τ_c β τ_f c) ∧
      Write root (Q ++ .loan :: S) (.activatedResLoan a τ_p τ_c β τ'_f c) out ∧
      Write u₀ (.loan :: S) (.activatedResLoan a τ_p τ_c β τ'_f c) (u₀.actSet c₀') ∧
      i < Ω.curFrame.bindings.length ∧
      Env.CrossNonSubj_m230I Γ Ω ⟨i, Q ++ .loan :: S⟩ ∧ Ω' = Ω.update i out := by
  obtain ⟨x, root, out, Q, u₀, c₀, c₀', τ_s, S, a, τ_p, τ_c, β, τ_f, τ'_f, c, hget, -, hrK, hwK,
    hs, hc, -, hS, hrc, hwP, -, -, -, -, -, -, hcur, hcf, rfl⟩ := h
  obtain ⟨hrAll, hwAll, -, hwu, -⟩ := Env.ActNormStep.readWrite hrK hwK hs hc hrc hwP
  exact ⟨x, root, out, Q, S, u₀, c₀, c₀', τ_s, a, τ_p, τ_c, β, τ_f, τ'_f, c, hget, hrK, hwK, hs,
    hc, hS, hrc, hwP, hrAll, hwAll, hwu, hcur, hcf, rfl⟩

/-- An activated reserved loan whose future changes has the children of the old one. -/
theorem Value.childAt_arlFuture_m424A (a : Option Lifetime) (τ_p τ_c : BC.Ty)
    (β : Option Lifetime) (τ_f τ'_f : BC.Ty) (c : Value) (e : PathElem) :
    (Value.activatedResLoan a τ_p τ_c β τ'_f c).childAt e =
      (Value.activatedResLoan a τ_p τ_c β τ_f c).childAt e := by
  cases e with | deref | loan | bot | var | cycle | field | ifThenElse => rfl

/-- **SYNC-A is a `Reorg-Subtype`** keeping the structural invariants and the BC view (m408C's
    `Env.ActLowerAStep_m408C.reorg`): the leaf Subtype-ActivatedReservedLoan (ActLOWER's), the
    loan-spine congruence, the container congruence with `u₀`'s re-check (ActHIDE's), the root by
    `Subtype.congr_of_toBC_eq`. -/
theorem Env.ActLowerAStep_m424A.reorg {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : BC.LftCtx} {i : Nat}
    {Ω Ω' : Env}
    (hwf : Env.WellFormedAndLive D Δ Γ Ω) (hhw : Env.HiddenWf Γ Ω) (hacyc : Ω.BorrowDepAcyclic)
    (hcc : Ω.ClosedCycles)
    (h : Env.ActLowerAStep_m424A D Δ Γ i Ω Ω') :
    Reorg D Δ Γ Ω Γ Ω' ∧ Env.WellFormedAndLive D Δ Γ Ω' ∧ Ω'.BorrowDepAcyclic ∧
      Ω'.ClosedCycles ∧ Ω'.toBC = Ω.toBC ∧
      RetargetedBindings D Δ Γ Ω Ω.loanSet Ω.bindings Ω'.bindings ∧
      Ω'.hidden = Ω.hidden ∧ Ω'.anchors = Ω.anchors := by
  obtain ⟨x, root, out, Q, u₀, c₀, c₀', τ_s, S, a, τ_p, τ_c, β, τ_f, τ'_f, c, hget, hQ, hrK, hwK,
    hs, hc, hwfK, hS, hrc, hwP, hcwf, hhdr, hwhdr, hvalf, hre, hre₀, -, -, rfl⟩ := h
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
  have hrf : EnvRead Ω ⟨i, Q ++ [.loan]⟩ c₀ :=
    EnvRead.append (EnvRead.base (π := ⟨i, Q⟩) hl hrK) (Read.cons_iff.mpr ⟨c₀, hc, .base rfl rfl⟩)
  have hHLf : c₀.HiddenLive Γh := fun η hη =>
    (Env.hctx_live_mem_iff Γ Ω η).mpr (.inr (hrf.hidden_subset η hη))
  have hwff : c₀.WellFormed D Δ Γh ΑK := Value.actStored_wellFormed hs hc hwfK
  -- the leaf: Subtype-ActivatedReservedLoan, content kept (ActLOWER's)
  obtain ⟨hdead, -, hwfc, -⟩ := hcwf
  have hleafSub : ∀ Λ'', Subtype D Δ Γh (Value.alphaAt Γh ΑK c₀ S) Λ''
      (.activatedResLoan a τ_p τ_c β τ_f c) (.activatedResLoan a τ_p τ_c β τ'_f c) :=
    fun _ => .activatedResLoan rfl rfl hhdr hdead (.refl rfl) hre
  have hleafWf : (Value.activatedResLoan a τ_p τ_c β τ'_f c).WellFormed D Δ Γh
      (Value.alphaAt Γh ΑK c₀ S) := ⟨hdead, hwhdr, hwfc, hre⟩
  -- the content of `u₀`
  have hsubf : ∀ Λ', Ω.loanSet ⊆ Λ' → Subtype D Δ Γh ΑK Λ' c₀ c₀' := fun Λ' hΛ' =>
    Subtype.write_spine hD S hS (fun h => by cases h) hwff hrc hwP
      (hrf.loanSet_subset.trans hΛ') fun Λ'' _ => hleafSub Λ''
  have hwff' : c₀'.WellFormed D Δ Γh ΑK :=
    hwP.wellFormed_strict hwff (hwff.subtype (hHL := hHLf) hD (hsubf _ subset_rfl)) hleafWf
  have hwfK' : (u₀.actSet c₀').WellFormed D Δ Γh ΑK := Value.WellFormed.actSet hs hwfK hwff' hre₀
  -- the root
  have hto : (u₀.actSet c₀').toBC = u₀.toBC := Value.actStored_toBC hs c₀'
  have hs' : Subtype D Δ Γh ∅ Ω.loanSet root out :=
    Subtype.congr_of_toBC_eq hD Q hQ hrK hwK hto hwfRoot.to_allowDead (fun Λ' hΛ' =>
      Subtype.actSet hs hc hwfK (hsubf Λ' hΛ') hre₀) _ subset_rfl
  have hwfOut := hwK.wellFormed_strict hwfRoot (hwfRoot.subtype (hHL := hHL) hD hs') hwfK'
  have halOut := halRoot.write hwAll (by
    obtain ⟨h1, h2, h3, h4, h5, -⟩ := halRoot.read hrAll
    exact ⟨h1, h2, h3, h4, h5, hvalf⟩)
  -- linkage
  have hrcE : EnvRead Ω ⟨i, Q ++ .loan :: S⟩ (.activatedResLoan a τ_p τ_c β τ_f c) :=
    .base hl hrAll
  have hch := Value.childAt_arlFuture_m424A a τ_p τ_c β τ_f τ'_f c
  have hmbOut : out.MutBorrowLinked D Δ Γh Ω :=
    hwAll.mutBorrowLinked (hwf.mutBorrowLinked_hctx_of_envRead hrootRead)
      (Value.mutBorrowLinked_sameChildren hch
        (fun _ _ _ _ _ _ h => by cases h) (hwf.mutBorrowLinked_hctx_of_envRead hrcE))
  have hsbOut : out.SharedBorrowLinked D Δ Γh Ω :=
    hwAll.sharedBorrowLinked (hwf.sharedBorrowLinked_hctx_of_envRead hrootRead)
      (Value.sharedBorrowLinked_sameChildren hch
        (fun _ _ _ _ _ h => by cases h) (hwf.sharedBorrowLinked_hctx_of_envRead hrcE))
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

/-- **SYNC-A, retarget data**: a current-frame update (`Env.RetargetFacts.updateCur`). -/
theorem Env.RetargetFacts.actLowerAStep_m424A {D : BC.DeclCtx} {Δ : TyVarCtx}
    {Γ : BC.LftCtx} {i : Nat} {Ω Ω' : Env} (hinv : Env.SimInvariantCore D Δ Γ Ω)
    (h : Env.ActLowerAStep_m424A D Δ Γ i Ω Ω') :
    Reorg D Δ Γ Ω Γ Ω' ∧ Env.RetargetFacts D Δ Γ Ω Ω' ∧ Ω'.toBC = Ω.toBC ∧
      Ω'.anchors = Ω.anchors := by
  have hwf : Env.WellFormedAndLive D Δ Γ Ω := by
    simpa only [Env.consAnonList_nil] using hinv.core.wellFormedAndLive
  obtain ⟨hr, -, -, -, hto, hb, hh, ha⟩ :=
    h.reorg hwf hinv.hiddenWf hinv.borrowDepAcyclic hinv.closedCycles
  obtain ⟨x, root, out, Q, u₀, c₀, c₀', τ_s, S, a, τ_p, τ_c, β, τ_f, τ'_f, c, hget, -, hrK, hwK,
    hs, hc, -, -, hrc, hwP, -, -, -, -, -, -, hcur, -, rfl⟩ := h
  obtain ⟨-, -, hru, hwu, hwe⟩ := Env.ActNormStep.readWrite hrK hwK hs hc hrc hwP
  obtain ⟨hctK, -⟩ := Value.actStored_contentContainer hs c₀'
  have hto' : out.toBC = root.toBC := Write.toBC_through hwe hrK hctK
  have hres : root.ResKept out := hwK.resKept_of fun r hr' => by
    obtain rfl := hr'.det hrK
    exact hwu.resKept_of fun r' hr'' x hx => by
      obtain rfl := hr''.det hru
      simpa [Value.resFalseLoans] using hx
  exact ⟨hr, Env.RetargetFacts.updateCur hinv.hiddenWf hinv.outerRevealedCovered hget hcur hb hh
    hto' hres, hto, ha⟩

/-- **SYNC-A keeps the FKS-free part of `sim_inv`** (as `Env.ActHideStep_m356B.simInvariantCore`). -/
theorem Env.ActLowerAStep_m424A.simInvariantCore {D : BC.DeclCtx} {Δ : TyVarCtx}
    {Γ : BC.LftCtx} {i : Nat} {Ω Ω' : Env} (hinv : Env.SimInvariantCore D Δ Γ Ω)
    (h : Env.ActLowerAStep_m424A D Δ Γ i Ω Ω') :
    Reorg D Δ Γ Ω Γ Ω' ∧ Env.SimInvariantCore D Δ Γ Ω' ∧ Ω'.toBC = Ω.toBC ∧
      Ω'.hidden = Ω.hidden ∧ Ω'.anchors = Ω.anchors := by
  obtain ⟨hr, hf, hto, ha⟩ := Env.RetargetFacts.actLowerAStep_m424A hinv h
  exact ⟨hr, hf.simInvariantCore hinv, hto, hf.hidden, ha⟩

end BorrowCheck.LLBCA

end
