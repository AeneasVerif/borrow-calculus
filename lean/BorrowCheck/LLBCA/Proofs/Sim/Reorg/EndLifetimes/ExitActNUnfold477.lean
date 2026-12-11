module

public import BorrowCheck.LLBCA.Proofs.Sim.Reorg.EndLifetimes.ExitSyncA424
public import BorrowCheck.LLBCA.Proofs.Sim.Reorg.EndLifetimes.ExitNUnfold468

/-!
# ActNUNFOLD: unfolding a nested fold in place inside an activated node's content (round m477A)

`reports/bc3-wA-m477.md` (the UNI-CHAIN through activated content of `reports/bc3-wI-m464.md` R7c /
`reports/bc3-wI-m470.md` R8d, as corrected by `reports/bc3-wC-m467.md`): m468A's NUNFOLD
(`Env.NestedUnfoldStep_m468A`, the unfolding of an existential-free nested fold at a loan spine of a
FOLD field) with the container of SYNC-A (`Env.ActLowerAStep_m424A`): in the named binding `i` of the
CURRENT frame, the activated node `u₀` read at `Q` along a folded spine holds, at a loan spine `S` of
its content `c₀`, an unanchored folded value `K` whose constructor has no existential (hidden list
`[]`), which is unfolded in place (`adt T n true none τs vs [] none false`, type arguments and fields
kept); `u₀`'s re-check of the new content against its stored type; (CF) at the write position.

The written node has the children of the overwritten one (`Value.childAt_adt_any_m468A`), the
container is an activated node's content (as SYNC-A's), the node relation is NUNFOLD's (m467C's
corrected CTR-SUB: the exact NUNFOLD shape). One restriction for the walk's cover and the
configurations of the End kit (`reports/bc3-wC-m467.md` cp. 1, item "CovRw"): no fake mutable loan is
read on the loan spine `S` (so `u₀` is no activated reserved loan whose content is, up to wrappers, a
fake mutable loan — `Value.ArlFml_m456A`'s container: unfolding a fold on a structural spine of such
a content would create cover subjects and configurations the step does not cover). Proof-side; no rule or
invariant changes.
-/

@[expose] public section

namespace BorrowCheck.LLBCA

/-- **ActNUNFOLD** (round m477A): in the named binding `i` of the CURRENT frame, the activated node
    `u₀` read at `Q` along a folded spine holds, at a loan spine `S` of its content `c₀`, the
    unanchored folded value `K = adt T n false (some h) τs vs [] none φ` whose constructor has no
    existential; `K` is unfolded in place, `u₀`'s content re-checks against its stored type, no fake
    mutable loan is read on the loan spine `S` (so `u₀` is no activated reserved loan holding one,
    even up to shared-loan / `ite` wrappers), and (CF) holds at the written position. -/
def Env.ActNestedUnfoldStep_m477A (D : BC.DeclCtx) (Δ : TyVarCtx) (Γ : BC.LftCtx) (i : Nat)
    (Ω Ω' : Env) : Prop :=
  ∃ (x : String) (root out : Value) (Q : PathElems) (u₀ c₀ c₀' : Value) (τ_s : BC.Ty)
    (S : PathElems) (T : String) (n : Nat) (h : AdtHeader) (τs : List BC.Ty) (vs : List Value)
    (φ : Bool) (T_d : BC.TypeDecl),
    Ω.bindings[i]? = some (.named x, root) ∧
    root.FoldedSpineAlong Q ∧ Read root Q u₀ ∧ Write root Q (u₀.actSet c₀') out ∧
    u₀.actStored = some τ_s ∧ u₀.childAt .loan = some c₀ ∧
    u₀.WellFormed D Δ (Env.hctx Γ Ω) (Value.alphaAt (Env.hctx Γ Ω) ∅ root Q) ∧
    c₀.LoanSpineAlong false S ∧
    Read c₀ S (.adt T n false (some h) τs vs [] none φ) ∧
    Write c₀ S (.adt T n true none τs vs [] none false) c₀' ∧
    D.HasTypeDecl T T_d ∧ T_d.ctorExists n = [] ∧
    BC.Subtype D Δ.toBC (Env.hctx Γ Ω) (Value.alphaAt (Env.hctx Γ Ω) ∅ root Q) c₀'.toBC τ_s ∧
    (∀ (S₁ S₂ : PathElems) (γ : Option Lifetime) (v : Value), S = S₁ ++ S₂ →
      ¬ Read c₀ S₁ (.fakeMutLoan γ v)) ∧
    i < Ω.curFrame.bindings.length ∧ Env.CrossNonSubj_m230I Γ Ω ⟨i, Q ++ .loan :: S⟩ ∧
    Ω' = Ω.update i out

/-- No fake mutable loan on the loan spine: the activated node is no activated reserved loan
    holding a fake mutable loan. -/
theorem Value.notArlFml_of_noFml_m477A {u₀ c₀ : Value} {S : PathElems}
    (hc : u₀.childAt .loan = some c₀)
    (hnfs : ∀ (S₁ S₂ : PathElems) (γ : Option Lifetime) (v : Value), S = S₁ ++ S₂ →
      ¬ Read c₀ S₁ (.fakeMutLoan γ v))
    (a : Option Lifetime) (τ_p τ_c : BC.Ty) (β : Option Lifetime) (τ_f : BC.Ty)
    (γ : Option Lifetime) (v : Value) :
    u₀ ≠ .activatedResLoan a τ_p τ_c β τ_f (.fakeMutLoan γ v) := by
  rintro rfl
  simp only [Value.childAt, Option.some.injEq] at hc
  subst hc
  exact hnfs [] S γ v rfl (.base rfl rfl)

/-- The read and the write of an ActNUNFOLD at its position. -/
theorem Env.ActNestedUnfoldStep_m477A.pos {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : BC.LftCtx}
    {i : Nat} {Ω Ω' : Env} (h : Env.ActNestedUnfoldStep_m477A D Δ Γ i Ω Ω') :
    ∃ (x : String) (root out : Value) (Q S : PathElems) (u₀ c₀ c₀' : Value) (τ_s : BC.Ty)
      (T : String) (n : Nat) (hd : AdtHeader) (τs : List BC.Ty) (vs : List Value) (φ : Bool),
      Ω.bindings[i]? = some (.named x, root) ∧ Read root Q u₀ ∧
      Write root Q (u₀.actSet c₀') out ∧ u₀.actStored = some τ_s ∧
      u₀.childAt .loan = some c₀ ∧ c₀.LoanSpineAlong false S ∧
      Read c₀ S (.adt T n false (some hd) τs vs [] none φ) ∧
      Write c₀ S (.adt T n true none τs vs [] none false) c₀' ∧
      Read root (Q ++ .loan :: S) (.adt T n false (some hd) τs vs [] none φ) ∧
      Write root (Q ++ .loan :: S) (.adt T n true none τs vs [] none false) out ∧
      Write u₀ (.loan :: S) (.adt T n true none τs vs [] none false) (u₀.actSet c₀') ∧
      (∀ (a : Option Lifetime) (τ_p τ_c : BC.Ty) (β : Option Lifetime) (τ_f : BC.Ty)
        (γ : Option Lifetime) (v : Value),
        u₀ ≠ .activatedResLoan a τ_p τ_c β τ_f (.fakeMutLoan γ v)) ∧
      (∀ (S₁ S₂ : PathElems) (γ : Option Lifetime) (v : Value), S = S₁ ++ S₂ →
        ¬ Read c₀ S₁ (.fakeMutLoan γ v)) ∧
      i < Ω.curFrame.bindings.length ∧
      Env.CrossNonSubj_m230I Γ Ω ⟨i, Q ++ .loan :: S⟩ ∧ Ω' = Ω.update i out := by
  obtain ⟨x, root, out, Q, u₀, c₀, c₀', τ_s, S, T, n, hd, τs, vs, φ, T_d, hget, -, hrK, hwK,
    hs, hc, -, hS, hrc, hwP, -, -, -, hnfs, hcur, hcf, rfl⟩ := h
  obtain ⟨hrAll, hwAll, -, hwu, -⟩ := Env.ActNormStep.readWrite hrK hwK hs hc hrc hwP
  exact ⟨x, root, out, Q, S, u₀, c₀, c₀', τ_s, T, n, hd, τs, vs, φ, hget, hrK, hwK, hs, hc, hS,
    hrc, hwP, hrAll, hwAll, hwu, Value.notArlFml_of_noFml_m477A hc hnfs, hnfs, hcur, hcf, rfl⟩

/-- **ActNUNFOLD is a `Reorg-Subtype`** keeping the structural invariants and the BC view (SYNC-A's
    container, `Env.ActLowerAStep_m424A.reorg`, with NUNFOLD's leaf `Subtype.nunfold_m464I` and the
    unfolded node well formed by `Value.WellFormed.unfoldNode`). -/
theorem Env.ActNestedUnfoldStep_m477A.reorg {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : BC.LftCtx}
    {i : Nat} {Ω Ω' : Env}
    (hwf : Env.WellFormedAndLive D Δ Γ Ω) (hhw : Env.HiddenWf Γ Ω) (hacyc : Ω.BorrowDepAcyclic)
    (hcc : Ω.ClosedCycles)
    (h : Env.ActNestedUnfoldStep_m477A D Δ Γ i Ω Ω') :
    Reorg D Δ Γ Ω Γ Ω' ∧ Env.WellFormedAndLive D Δ Γ Ω' ∧ Ω'.BorrowDepAcyclic ∧
      Ω'.ClosedCycles ∧ Ω'.toBC = Ω.toBC ∧
      RetargetedBindings D Δ Γ Ω Ω.loanSet Ω.bindings Ω'.bindings ∧
      Ω'.hidden = Ω.hidden ∧ Ω'.anchors = Ω.anchors := by
  obtain ⟨x, root, out, Q, u₀, c₀, c₀', τ_s, S, T, n, hd, τs, vs, φ, T_d, hget, hQ, hrK, hwK,
    hs, hc, hwfK, hS, hrc, hwP, hT, hex, hre₀, -, -, -, rfl⟩ := h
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
  obtain ⟨αs, θ⟩ := hd
  have hleafWf := Value.WellFormed.unfoldNode hD hleafWf₀
  have hsubf : ∀ Λ', Ω.loanSet ⊆ Λ' → Subtype D Δ Γh ΑK Λ' c₀ c₀' := fun Λ' hΛ' =>
    Subtype.write_spine hD S hS (fun h _ => by cases h) hwff hrc hwP
      (hrf.loanSet_subset.trans hΛ') fun _ _ => Subtype.nunfold_m464I hT hex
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
    obtain ⟨-, -, -, h4, h5⟩ := halRoot.read hrAll
    exact ⟨h4, h5⟩)
  -- linkage
  have hrcE : EnvRead Ω ⟨i, Q ++ .loan :: S⟩ (.adt T n false (some (αs, θ)) τs vs [] none φ) :=
    .base hl hrAll
  have hmbOut : out.MutBorrowLinked D Δ Γh Ω :=
    hwAll.mutBorrowLinked (hwf.mutBorrowLinked_hctx_of_envRead hrootRead)
      (Value.mutBorrowLinked_adt_any_m468A (hwf.mutBorrowLinked_hctx_of_envRead hrcE))
  have hsbOut : out.SharedBorrowLinked D Δ Γh Ω :=
    hwAll.sharedBorrowLinked (hwf.sharedBorrowLinked_hctx_of_envRead hrootRead)
      (Value.sharedBorrowLinked_adt_any_m468A (hwf.sharedBorrowLinked_hctx_of_envRead hrcE))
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

/-- **ActNUNFOLD, retarget data**: a current-frame update (`Env.RetargetFacts.updateCur`). -/
theorem Env.RetargetFacts.actNestedUnfoldStep_m477A {D : BC.DeclCtx} {Δ : TyVarCtx}
    {Γ : BC.LftCtx} {i : Nat} {Ω Ω' : Env} (hinv : Env.SimInvariantCore D Δ Γ Ω)
    (h : Env.ActNestedUnfoldStep_m477A D Δ Γ i Ω Ω') :
    Reorg D Δ Γ Ω Γ Ω' ∧ Env.RetargetFacts D Δ Γ Ω Ω' ∧ Ω'.toBC = Ω.toBC ∧
      Ω'.anchors = Ω.anchors := by
  have hwf : Env.WellFormedAndLive D Δ Γ Ω := by
    simpa only [Env.consAnonList_nil] using hinv.core.wellFormedAndLive
  obtain ⟨hr, -, -, -, hto, hb, hh, ha⟩ :=
    h.reorg hwf hinv.hiddenWf hinv.borrowDepAcyclic hinv.closedCycles
  obtain ⟨x, root, out, Q, u₀, c₀, c₀', τ_s, S, T, n, hd, τs, vs, φ, T_d, hget, -, hrK, hwK,
    hs, hc, -, -, hrc, hwP, -, -, -, -, hcur, -, rfl⟩ := h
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

/-- **ActNUNFOLD keeps the FKS-free part of `sim_inv`** (as
    `Env.ActLowerAStep_m424A.simInvariantCore`). -/
theorem Env.ActNestedUnfoldStep_m477A.simInvariantCore {D : BC.DeclCtx} {Δ : TyVarCtx}
    {Γ : BC.LftCtx} {i : Nat} {Ω Ω' : Env} (hinv : Env.SimInvariantCore D Δ Γ Ω)
    (h : Env.ActNestedUnfoldStep_m477A D Δ Γ i Ω Ω') :
    Reorg D Δ Γ Ω Γ Ω' ∧ Env.SimInvariantCore D Δ Γ Ω' ∧ Ω'.toBC = Ω.toBC ∧
      Ω'.hidden = Ω.hidden ∧ Ω'.anchors = Ω.anchors := by
  obtain ⟨hr, hf, hto, ha⟩ := Env.RetargetFacts.actNestedUnfoldStep_m477A hinv h
  exact ⟨hr, hf.simInvariantCore hinv, hto, hf.hidden, ha⟩

end BorrowCheck.LLBCA

end
