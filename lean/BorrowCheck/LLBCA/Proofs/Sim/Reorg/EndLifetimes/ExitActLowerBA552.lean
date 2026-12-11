module

public import BorrowCheck.LLBCA.Proofs.Sim.Reorg.EndLifetimes.ExitActLowerB512
public import BorrowCheck.LLBCA.Proofs.Sim.Reorg.EndLifetimes.ExitSyncA424

/-!
# ActLOWER-BA: re-choosing the stored types of an activated reserved BORROW in activated content (round m552A)

`reports/bc3-wI-m548.md` (crate HG-A, round R-BA), as corrected by `reports/bc3-wC-m550.md` cp. 5
(crate HG-A′; C2 order, C4 both stored types, C5 any activated container): the exit twin of
ActLOWER-B (`Env.ActLowerBStep_m512A`, kind 14) whose container is an ACTIVATED node instead of a
fold field. In the named binding `i` of the CURRENT frame, the activated node `u₀` read at `Q`
along a folded spine holds, at a loan spine `S` of its content `c₀`, an activated reserved borrow
`ARB(a, τ_p, β, τ_f, c)`, whose stored types are re-chosen as `(τ'_p, τ'_f)`, its content kept:
LLBCα Subtype-ActivatedReservedBorrow at the node's index (the BC header subtyping, the content
Refl, the content's re-check against `&β mut (τ'_f | τ'_p)`), and `u₀`'s re-check of the new
content against its stored type (SYNC-A's container clause, `Env.ActLowerAStep_m424A`).

The step has SYNC-A's shape conjunct by conjunct (only the node differs), so every cascade
consumer is SYNC-A's case with kind 14's node lemmas (`Value.childAt_arbStored_m512A`,
`Value.arbStored_children_m512A`, `Value.SameFold.arbStored_m512A`, `Value.HeaderChange`'s 7th
alternative). Kind 14 and kind 15 are packaged as ONE cascade kind
(`Env.ActLowerBStepG_m552A`), so that the current-frame split sites read only `.cur_m552A`.
Proof-side; no rule or invariant changes.
-/

@[expose] public section

namespace BorrowCheck.LLBCA

/-- Proof-only (round m552A): **ActLOWER-BA** (the second arm of exit cascade kind 14,
    `Env.ActLowerBStepG_m552A`). In the named binding `i` of the CURRENT frame, the activated node
    `u₀` read at `Q` along a folded spine holds, at a loan spine `S` of its content `c₀`, the
    activated reserved borrow `ARB(a, τ_p, β, τ_f, c)`, whose stored types become `(τ'_p, τ'_f)`,
    content kept: the BC header subtyping at the node's index, the new header well formed and
    valid, the content re-checking against `&β mut (τ'_f | τ'_p)` there, `u₀`'s re-check of the new
    content against its stored type, and (CF) at the written position. -/
def Env.ActLowerBAStep_m552A (D : BC.DeclCtx) (Δ : TyVarCtx) (Γ : BC.LftCtx) (i : Nat)
    (Ω Ω' : Env) : Prop :=
  ∃ (x : String) (root out : Value) (Q : PathElems) (u₀ c₀ c₀' : Value) (τ_s : BC.Ty)
    (S : PathElems) (a β : Option Lifetime) (τ_p τ_f τ'_p τ'_f : BC.Ty) (c : Value),
    Ω.bindings[i]? = some (.named x, root) ∧
    root.FoldedSpineAlong Q ∧ Read root Q u₀ ∧ Write root Q (u₀.actSet c₀') out ∧
    u₀.actStored = some τ_s ∧ u₀.childAt .loan = some c₀ ∧
    u₀.WellFormed D Δ (Env.hctx Γ Ω) (Value.alphaAt (Env.hctx Γ Ω) ∅ root Q) ∧
    c₀.LoanSpineAlong false S ∧
    Read c₀ S (.activatedResBorrow a τ_p β τ_f c) ∧
    Write c₀ S (.activatedResBorrow a τ'_p β τ'_f c) c₀' ∧
    (Value.activatedResBorrow a τ_p β τ_f c).WellFormed D Δ (Env.hctx Γ Ω)
      (Value.alphaAt (Env.hctx Γ Ω) (Value.alphaAt (Env.hctx Γ Ω) ∅ root Q) c₀ S) ∧
    BC.Subtype D Δ.toBC (Env.hctx Γ Ω)
      (Value.alphaAt (Env.hctx Γ Ω) (Value.alphaAt (Env.hctx Γ Ω) ∅ root Q) c₀ S)
      (.resBorrow a τ_p β τ_f) (.resBorrow a τ'_p β τ'_f) ∧
    BC.Ty.WellFormed D Δ.toBC (.resBorrow a τ'_p β τ'_f) ∧
    (τ'_p.ValidLifetimes (Env.hctx Γ Ω) ∧ τ'_f.ValidLifetimes (Env.hctx Γ Ω)) ∧
    BC.Subtype D Δ.toBC (Env.hctx Γ Ω)
      (Value.alphaAt (Env.hctx Γ Ω) (Value.alphaAt (Env.hctx Γ Ω) ∅ root Q) c₀ S)
      c.toBC (.mutBorrow β τ'_f τ'_p) ∧
    BC.Subtype D Δ.toBC (Env.hctx Γ Ω) (Value.alphaAt (Env.hctx Γ Ω) ∅ root Q) c₀'.toBC τ_s ∧
    i < Ω.curFrame.bindings.length ∧ Env.CrossNonSubj_m230I Γ Ω ⟨i, Q ++ .loan :: S⟩ ∧
    Ω' = Ω.update i out

/-- Proof-only (round m552A): **exit cascade kind 14, generalized** — ActLOWER-B (the activated
    reserved borrow in a fold field, `Env.ActLowerBStep_m512A`) or ActLOWER-BA (in an activated
    node's content, `Env.ActLowerBAStep_m552A`). -/
def Env.ActLowerBStepG_m552A (D : BC.DeclCtx) (Δ : TyVarCtx) (Γ : BC.LftCtx) (i : Nat)
    (Ω Ω' : Env) : Prop :=
  Env.ActLowerBStep_m512A D Δ Γ i Ω Ω' ∨ Env.ActLowerBAStep_m552A D Δ Γ i Ω Ω'

/-- Both arms of the generalized kind 14 write the binding `i` of the CURRENT frame. -/
theorem Env.ActLowerBStepG_m552A.cur_m552A {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : BC.LftCtx}
    {i : Nat} {Ω Ω' : Env} (h : Env.ActLowerBStepG_m552A D Δ Γ i Ω Ω') :
    ∃ out, i < Ω.curFrame.bindings.length ∧ Ω' = Ω.update i out := by
  rcases h with h | h
  · obtain ⟨x, root, out, Q, T, n, αs, θ₀, τs, vs, ηs, ζ, φ, k, hk, P, a, β, τ_p, τ_f, τ'_p, τ'_f,
      c, f', -, hcur, -, -, -, -, -, -, -, -, -, -, -, -, -, rfl⟩ := h
    exact ⟨out, hcur, rfl⟩
  · obtain ⟨x, root, out, Q, u₀, c₀, c₀', τ_s, S, a, β, τ_p, τ_f, τ'_p, τ'_f, c, -, -, -, -, -, -,
      -, -, -, -, -, -, -, -, -, -, hcur, -, rfl⟩ := h
    exact ⟨out, hcur, rfl⟩

/-- The read and the write of an ActLOWER-BA at its position (SYNC-A's `.pos`). -/
theorem Env.ActLowerBAStep_m552A.pos {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : BC.LftCtx}
    {i : Nat} {Ω Ω' : Env} (h : Env.ActLowerBAStep_m552A D Δ Γ i Ω Ω') :
    ∃ (x : String) (root out : Value) (Q S : PathElems) (u₀ c₀ c₀' : Value) (τ_s : BC.Ty)
      (a β : Option Lifetime) (τ_p τ_f τ'_p τ'_f : BC.Ty) (c : Value),
      Ω.bindings[i]? = some (.named x, root) ∧ Read root Q u₀ ∧
      Write root Q (u₀.actSet c₀') out ∧ u₀.actStored = some τ_s ∧
      u₀.childAt .loan = some c₀ ∧ c₀.LoanSpineAlong false S ∧
      Read c₀ S (.activatedResBorrow a τ_p β τ_f c) ∧
      Write c₀ S (.activatedResBorrow a τ'_p β τ'_f c) c₀' ∧
      Read root (Q ++ .loan :: S) (.activatedResBorrow a τ_p β τ_f c) ∧
      Write root (Q ++ .loan :: S) (.activatedResBorrow a τ'_p β τ'_f c) out ∧
      Write u₀ (.loan :: S) (.activatedResBorrow a τ'_p β τ'_f c) (u₀.actSet c₀') ∧
      i < Ω.curFrame.bindings.length ∧
      Env.CrossNonSubj_m230I Γ Ω ⟨i, Q ++ .loan :: S⟩ ∧ Ω' = Ω.update i out := by
  obtain ⟨x, root, out, Q, u₀, c₀, c₀', τ_s, S, a, β, τ_p, τ_f, τ'_p, τ'_f, c, hget, -, hrK, hwK,
    hs, hc, -, hS, hrc, hwP, -, -, -, -, -, -, hcur, hcf, rfl⟩ := h
  obtain ⟨hrAll, hwAll, -, hwu, -⟩ := Env.ActNormStep.readWrite hrK hwK hs hc hrc hwP
  exact ⟨x, root, out, Q, S, u₀, c₀, c₀', τ_s, a, β, τ_p, τ_f, τ'_p, τ'_f, c, hget, hrK, hwK, hs,
    hc, hS, hrc, hwP, hrAll, hwAll, hwu, hcur, hcf, rfl⟩

/-- **ActLOWER-BA is a `Reorg-Subtype`** keeping the structural invariants and the BC view
    (SYNC-A's container, `Env.ActLowerAStep_m424A.reorg`, with the leaf
    Subtype-ActivatedReservedBorrow of `Env.ActLowerBStep_m512A`). -/
theorem Env.ActLowerBAStep_m552A.reorg {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : BC.LftCtx}
    {i : Nat} {Ω Ω' : Env}
    (hwf : Env.WellFormedAndLive D Δ Γ Ω) (hhw : Env.HiddenWf Γ Ω) (hacyc : Ω.BorrowDepAcyclic)
    (hcc : Ω.ClosedCycles)
    (h : Env.ActLowerBAStep_m552A D Δ Γ i Ω Ω') :
    Reorg D Δ Γ Ω Γ Ω' ∧ Env.WellFormedAndLive D Δ Γ Ω' ∧ Ω'.BorrowDepAcyclic ∧
      Ω'.ClosedCycles ∧ Ω'.toBC = Ω.toBC ∧
      RetargetedBindings D Δ Γ Ω Ω.loanSet Ω.bindings Ω'.bindings ∧
      Ω'.hidden = Ω.hidden ∧ Ω'.anchors = Ω.anchors := by
  obtain ⟨x, root, out, Q, u₀, c₀, c₀', τ_s, S, a, β, τ_p, τ_f, τ'_p, τ'_f, c, hget, hQ, hrK, hwK,
    hs, hc, hwfK, hS, hrc, hwP, hcwf, hhdr, hwhdr, ⟨hvalp, hvalf⟩, hre, hre₀, -, -, rfl⟩ := h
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
  -- the leaf: Subtype-ActivatedReservedBorrow, content kept (ActLOWER-B's)
  obtain ⟨-, hcwfc, -⟩ := hcwf
  have hleafSub : ∀ Λ'', Subtype D Δ Γh (Value.alphaAt Γh ΑK c₀ S) Λ''
      (.activatedResBorrow a τ_p β τ_f c) (.activatedResBorrow a τ'_p β τ'_f c) :=
    fun _ => .activatedResBorrow rfl rfl hhdr (.refl rfl) hre
  have hleafWf : (Value.activatedResBorrow a τ'_p β τ'_f c).WellFormed D Δ Γh
      (Value.alphaAt Γh ΑK c₀ S) := ⟨hwhdr, hcwfc, hre⟩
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
    obtain ⟨h1, h2, h3, -, -⟩ := halRoot.read hrAll
    exact ⟨h1, h2, h3, hvalp, hvalf⟩)
  -- linkage
  have hrcE : EnvRead Ω ⟨i, Q ++ .loan :: S⟩ (.activatedResBorrow a τ_p β τ_f c) :=
    .base hl hrAll
  have hch := Value.childAt_arbStored_m512A a β τ_p τ_f τ'_p τ'_f c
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

/-- **ActLOWER-BA, retarget data**: a current-frame update (`Env.RetargetFacts.updateCur`). -/
theorem Env.RetargetFacts.actLowerBAStep_m552A {D : BC.DeclCtx} {Δ : TyVarCtx}
    {Γ : BC.LftCtx} {i : Nat} {Ω Ω' : Env} (hinv : Env.SimInvariantCore D Δ Γ Ω)
    (h : Env.ActLowerBAStep_m552A D Δ Γ i Ω Ω') :
    Reorg D Δ Γ Ω Γ Ω' ∧ Env.RetargetFacts D Δ Γ Ω Ω' ∧ Ω'.toBC = Ω.toBC ∧
      Ω'.anchors = Ω.anchors := by
  have hwf : Env.WellFormedAndLive D Δ Γ Ω := by
    simpa only [Env.consAnonList_nil] using hinv.core.wellFormedAndLive
  obtain ⟨hr, -, -, -, hto, hb, hh, ha⟩ :=
    h.reorg hwf hinv.hiddenWf hinv.borrowDepAcyclic hinv.closedCycles
  obtain ⟨x, root, out, Q, u₀, c₀, c₀', τ_s, S, a, β, τ_p, τ_f, τ'_p, τ'_f, c, hget, -, hrK, hwK,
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

/-- **ActLOWER-BA keeps the FKS-free part of `sim_inv`** (as
    `Env.ActLowerAStep_m424A.simInvariantCore`). -/
theorem Env.ActLowerBAStep_m552A.simInvariantCore {D : BC.DeclCtx} {Δ : TyVarCtx}
    {Γ : BC.LftCtx} {i : Nat} {Ω Ω' : Env} (hinv : Env.SimInvariantCore D Δ Γ Ω)
    (h : Env.ActLowerBAStep_m552A D Δ Γ i Ω Ω') :
    Reorg D Δ Γ Ω Γ Ω' ∧ Env.SimInvariantCore D Δ Γ Ω' ∧ Ω'.toBC = Ω.toBC ∧
      Ω'.hidden = Ω.hidden ∧ Ω'.anchors = Ω.anchors := by
  obtain ⟨hr, hf, hto, ha⟩ := Env.RetargetFacts.actLowerBAStep_m552A hinv h
  exact ⟨hr, hf.simInvariantCore hinv, hto, hf.hidden, ha⟩

end BorrowCheck.LLBCA

end
