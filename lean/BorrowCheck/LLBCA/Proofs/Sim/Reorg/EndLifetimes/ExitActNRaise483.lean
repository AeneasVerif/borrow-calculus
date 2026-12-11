module

public import BorrowCheck.LLBCA.Proofs.Sim.Reorg.EndLifetimes.ExitActNUnfold477
public import BorrowCheck.LLBCA.Proofs.Sim.Reorg.FoldRelax

/-!
# ActNRAISE: re-choosing the header of a fold directly in an activated node's content (round m483A)

`reports/bc3-wA-m483.md` (the exit twin of round m481A's pass ActNRAISE `Env.PassActRelax_m481A`):
NRAISE-B's node (`Env.NestedRaiseStep_m334I`, the header re-choice of an unanchored fold, fields kept)
with the container of SYNC-A (`Env.ActLowerAStep_m424A`): in the named binding `i` of the CURRENT
frame, the activated node `u₀` read at `Q` along a folded spine holds, at a loan spine `S` of its
content `c₀`, an unanchored folded value `K = adt T n false (some (αs, θ)) τs vs ηs none φ`, whose
header arguments are re-chosen as `(αs', τs')` by P-RELAX's header data (`Env.RelaxHeaderData`, at
`K`'s LLBCα index; the leaf `Subtype.relaxFoldedHeaderData`), the new arguments valid; `u₀`'s content
re-checks against its stored type; (CF) at the written position.

The written node has the children of the overwritten one (`Value.childAt_adt_headerTy_m335A`) and is
`Value.SameFold` of it (the fold stays a fold): every cascade consumer treats it as
`Value.HeaderChange`'s second alternative (as NRAISE), with SYNC-A's activated container. No fake-loan
restriction is needed (unlike ActNUNFOLD, `Env.ActNestedUnfoldStep_m477A`): no new structural spine
is created. Proof-side; no rule or invariant changes.
-/

@[expose] public section

namespace BorrowCheck.LLBCA

/-- **ActNRAISE** (round m483A; exit cascade kind 13): in the named binding `i` of the CURRENT frame,
    the activated node `u₀` read at `Q` along a folded spine holds, at a loan spine `S` of its content
    `c₀`, the unanchored folded value `K = adt T n false (some (αs, θ)) τs vs ηs none φ`; its header
    arguments are re-chosen as `(αs', τs')` (P-RELAX's header data at `K`'s LLBCα index, the new
    arguments valid), fields kept; `u₀`'s content re-checks against its stored type; (CF) holds at
    the written position. -/
def Env.ActNestedRaiseStep_m483A (D : BC.DeclCtx) (Δ : TyVarCtx) (Γ : BC.LftCtx) (i : Nat)
    (Ω Ω' : Env) : Prop :=
  ∃ (x : String) (root out : Value) (Q : PathElems) (u₀ c₀ c₀' : Value) (τ_s : BC.Ty)
    (S : PathElems) (T : String) (n : Nat) (αs αs' : List (Option Lifetime)) (θ : BC.Ty)
    (τs τs' : List BC.Ty) (vs : List Value) (ηs : List Lifetime) (φ : Bool) (T_d : BC.TypeDecl),
    Ω.bindings[i]? = some (.named x, root) ∧
    root.FoldedSpineAlong Q ∧ Read root Q u₀ ∧ Write root Q (u₀.actSet c₀') out ∧
    u₀.actStored = some τ_s ∧ u₀.childAt .loan = some c₀ ∧
    u₀.WellFormed D Δ (Env.hctx Γ Ω) (Value.alphaAt (Env.hctx Γ Ω) ∅ root Q) ∧
    c₀.LoanSpineAlong false S ∧
    Read c₀ S (.adt T n false (some (αs, θ)) τs vs ηs none φ) ∧
    Write c₀ S (.adt T n false (some (αs', θ)) τs' vs ηs none φ) c₀' ∧
    D.HasTypeDecl T T_d ∧
    Env.RelaxHeaderData D Δ (Env.hctx Γ Ω)
      (Value.alphaAt (Env.hctx Γ Ω) (Value.alphaAt (Env.hctx Γ Ω) ∅ root Q) c₀ S)
      T T_d n αs αs' τs τs' ηs ∧
    (∀ a ∈ αs', BC.LftValid (Env.hctx Γ Ω) a) ∧ (∀ v ∈ τs', v.ValidLifetimes (Env.hctx Γ Ω)) ∧
    BC.Subtype D Δ.toBC (Env.hctx Γ Ω) (Value.alphaAt (Env.hctx Γ Ω) ∅ root Q) c₀'.toBC τ_s ∧
    i < Ω.curFrame.bindings.length ∧ Env.CrossNonSubj_m230I Γ Ω ⟨i, Q ++ .loan :: S⟩ ∧
    Ω' = Ω.update i out

/-- The read and the write of an ActNRAISE at its position. -/
theorem Env.ActNestedRaiseStep_m483A.pos {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : BC.LftCtx}
    {i : Nat} {Ω Ω' : Env} (h : Env.ActNestedRaiseStep_m483A D Δ Γ i Ω Ω') :
    ∃ (x : String) (root out : Value) (Q S : PathElems) (u₀ c₀ c₀' : Value) (τ_s : BC.Ty)
      (T : String) (n : Nat) (αs αs' : List (Option Lifetime)) (θ : BC.Ty) (τs τs' : List BC.Ty)
      (vs : List Value) (ηs : List Lifetime) (φ : Bool),
      Ω.bindings[i]? = some (.named x, root) ∧ Read root Q u₀ ∧
      Write root Q (u₀.actSet c₀') out ∧ u₀.actStored = some τ_s ∧
      u₀.childAt .loan = some c₀ ∧ c₀.LoanSpineAlong false S ∧
      Read c₀ S (.adt T n false (some (αs, θ)) τs vs ηs none φ) ∧
      Write c₀ S (.adt T n false (some (αs', θ)) τs' vs ηs none φ) c₀' ∧
      Read root (Q ++ .loan :: S) (.adt T n false (some (αs, θ)) τs vs ηs none φ) ∧
      Write root (Q ++ .loan :: S) (.adt T n false (some (αs', θ)) τs' vs ηs none φ) out ∧
      Write u₀ (.loan :: S) (.adt T n false (some (αs', θ)) τs' vs ηs none φ) (u₀.actSet c₀') ∧
      i < Ω.curFrame.bindings.length ∧
      Env.CrossNonSubj_m230I Γ Ω ⟨i, Q ++ .loan :: S⟩ ∧ Ω' = Ω.update i out := by
  obtain ⟨x, root, out, Q, u₀, c₀, c₀', τ_s, S, T, n, αs, αs', θ, τs, τs', vs, ηs, φ, T_d, hget, -,
    hrK, hwK, hs, hc, -, hS, hrc, hwP, -, -, -, -, -, hcur, hcf, rfl⟩ := h
  obtain ⟨hrAll, hwAll, -, hwu, -⟩ := Env.ActNormStep.readWrite hrK hwK hs hc hrc hwP
  exact ⟨x, root, out, Q, S, u₀, c₀, c₀', τ_s, T, n, αs, αs', θ, τs, τs', vs, ηs, φ, hget, hrK,
    hwK, hs, hc, hS, hrc, hwP, hrAll, hwAll, hwu, hcur, hcf, rfl⟩

/-- **ActNRAISE is a `Reorg-Subtype`** keeping the structural invariants and the BC view (SYNC-A's
    container, `Env.ActNestedUnfoldStep_m477A.reorg`, with P-RELAX's leaf
    `Subtype.relaxFoldedHeaderData`). -/
theorem Env.ActNestedRaiseStep_m483A.reorg {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : BC.LftCtx}
    {i : Nat} {Ω Ω' : Env}
    (hwf : Env.WellFormedAndLive D Δ Γ Ω) (hhw : Env.HiddenWf Γ Ω) (hacyc : Ω.BorrowDepAcyclic)
    (hcc : Ω.ClosedCycles)
    (h : Env.ActNestedRaiseStep_m483A D Δ Γ i Ω Ω') :
    Reorg D Δ Γ Ω Γ Ω' ∧ Env.WellFormedAndLive D Δ Γ Ω' ∧ Ω'.BorrowDepAcyclic ∧
      Ω'.ClosedCycles ∧ Ω'.toBC = Ω.toBC ∧
      RetargetedBindings D Δ Γ Ω Ω.loanSet Ω.bindings Ω'.bindings ∧
      Ω'.hidden = Ω.hidden ∧ Ω'.anchors = Ω.anchors := by
  obtain ⟨x, root, out, Q, u₀, c₀, c₀', τ_s, S, T, n, αs, αs', θ, τs, τs', vs, ηs, φ, T_d, hget,
    hQ, hrK, hwK, hs, hc, hwfK, hS, hrc, hwP, hT, hdata, hαval, hτval, hre₀, -, -, rfl⟩ := h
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
  have hleafWf₀ := Value.WellFormed.read_at_spine hrc hwff (Value.LoanSpineAlong.foldedSpine S hS)
  obtain ⟨hsubL, hleafWf⟩ := Subtype.relaxFoldedHeaderData hD hT hdata hleafWf₀
  have hsubf : ∀ Λ', Ω.loanSet ⊆ Λ' → Subtype D Δ Γh ΑK Λ' c₀ c₀' := fun Λ' hΛ' =>
    Subtype.write_spine hD S hS (fun h _ => by cases h) hwff hrc hwP
      (hrf.loanSet_subset.trans hΛ') fun Λ'' _ => hsubL Λ''
  have hwff' : c₀'.WellFormed D Δ Γh ΑK :=
    hwP.wellFormed_strict hwff (hwff.subtype (hHL := hHLf) hD (hsubf _ subset_rfl)) hleafWf
  have hwfK' : (u₀.actSet c₀').WellFormed D Δ Γh ΑK := Value.WellFormed.actSet hs hwfK hwff' hre₀
  have hto : (u₀.actSet c₀').toBC = u₀.toBC := Value.actStored_toBC hs c₀'
  have hs' : Subtype D Δ Γh ∅ Ω.loanSet root out :=
    Subtype.congr_of_toBC_eq hD Q hQ hrK hwK hto hwfRoot.to_allowDead (fun Λ' hΛ' =>
      Subtype.actSet hs hc hwfK (hsubf Λ' hΛ') hre₀) _ subset_rfl
  have hwfOut := hwK.wellFormed_strict hwfRoot (hwfRoot.subtype (hHL := hHL) hD hs') hwfK'
  have halOut := halRoot.write hwAll (by
    obtain ⟨-, -, h3, h4, h5⟩ := halRoot.read hrAll
    exact ⟨hαval, hτval, h3, h4, h5⟩)
  have hrcE : EnvRead Ω ⟨i, Q ++ .loan :: S⟩ (.adt T n false (some (αs, θ)) τs vs ηs none φ) :=
    .base hl hrAll
  have hmbOut : out.MutBorrowLinked D Δ Γh Ω :=
    hwAll.mutBorrowLinked (hwf.mutBorrowLinked_hctx_of_envRead hrootRead)
      (Value.mutBorrowLinked_headerTy_m335A (hwf.mutBorrowLinked_hctx_of_envRead hrcE))
  have hsbOut : out.SharedBorrowLinked D Δ Γh Ω :=
    hwAll.sharedBorrowLinked (hwf.sharedBorrowLinked_hctx_of_envRead hrootRead)
      (Value.sharedBorrowLinked_headerTy_m335A (hwf.sharedBorrowLinked_hctx_of_envRead hrcE))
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

/-- **ActNRAISE, retarget data**: a current-frame update (`Env.RetargetFacts.updateCur`). -/
theorem Env.RetargetFacts.actNestedRaiseStep_m483A {D : BC.DeclCtx} {Δ : TyVarCtx}
    {Γ : BC.LftCtx} {i : Nat} {Ω Ω' : Env} (hinv : Env.SimInvariantCore D Δ Γ Ω)
    (h : Env.ActNestedRaiseStep_m483A D Δ Γ i Ω Ω') :
    Reorg D Δ Γ Ω Γ Ω' ∧ Env.RetargetFacts D Δ Γ Ω Ω' ∧ Ω'.toBC = Ω.toBC ∧
      Ω'.anchors = Ω.anchors := by
  have hwf : Env.WellFormedAndLive D Δ Γ Ω := by
    simpa only [Env.consAnonList_nil] using hinv.core.wellFormedAndLive
  obtain ⟨hr, -, -, -, hto, hb, hh, ha⟩ :=
    h.reorg hwf hinv.hiddenWf hinv.borrowDepAcyclic hinv.closedCycles
  obtain ⟨x, root, out, Q, u₀, c₀, c₀', τ_s, S, T, n, αs, αs', θ, τs, τs', vs, ηs, φ, T_d, hget, -,
    hrK, hwK, hs, hc, -, -, hrc, hwP, -, -, -, -, -, hcur, -, rfl⟩ := h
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

/-- **ActNRAISE keeps the FKS-free part of `sim_inv`** (as
    `Env.ActLowerAStep_m424A.simInvariantCore`). -/
theorem Env.ActNestedRaiseStep_m483A.simInvariantCore {D : BC.DeclCtx} {Δ : TyVarCtx}
    {Γ : BC.LftCtx} {i : Nat} {Ω Ω' : Env} (hinv : Env.SimInvariantCore D Δ Γ Ω)
    (h : Env.ActNestedRaiseStep_m483A D Δ Γ i Ω Ω') :
    Reorg D Δ Γ Ω Γ Ω' ∧ Env.SimInvariantCore D Δ Γ Ω' ∧ Ω'.toBC = Ω.toBC ∧
      Ω'.hidden = Ω.hidden ∧ Ω'.anchors = Ω.anchors := by
  obtain ⟨hr, hf, hto, ha⟩ := Env.RetargetFacts.actNestedRaiseStep_m483A hinv h
  exact ⟨hr, hf.simInvariantCore hinv, hto, hf.hidden, ha⟩

end BorrowCheck.LLBCA

end
