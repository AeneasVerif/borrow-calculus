module

public import BorrowCheck.LLBCA.Proofs.Sim.Reorg.EndLifetimes.Cleanup.RaiseDRProd396
public import BorrowCheck.LLBCA.Proofs.Sim.Call.Frame.OuterWalkEnv

/-!
# R-ARB: the RAISE-DR steps at an activated reserved borrow (round m428B)

Design `reports/bc3-wI-m422.md` cp. 3 (AR-RAISE), corrected by `reports/bc3-wC-m425.md` (C1 DR-ARB,
C2 AW-R, C4 the crossing fact of the RAISE-DR packaging). The RAISE-DR chain
(`Value.RaiseDR_m385I`, `Cleanup/PostWalk.lean`) passes activated reserved borrows (`arbLeaf`,
`arbStep`: the stored current raised, the content rewritten and re-checked against the RAISED
type) and its Dead-Right leaf may wrap any node holding an open borrow (`leafDR`, C1); the
RAISE-DR kind (`Env.PostWalkStepRD_m385I`) starts the chain at its anchor, a fold or an activated
reserved borrow keeping its BC view. This file proves the constructors of the three new shapes
from their leaf data:

* `Env.PostWalkStepRD_m385I.of_arbField_m428B` — AR-RAISE: an activated reserved borrow at a loan
  spine of a fold field has its stored current raised and a node of its content dead-wrapped
  (crates HG, HG2 of m422I);
* `Env.PostWalkStepRD_m385I.of_drField_m428B` — DR-ARB: a node (in practice a whole activated
  reserved borrow) at a loan spine of a fold field dead-wrapped (crate HG-F of m425C, where no
  AR-RAISE exists);
* `Env.PostWalkStepRD_m385I.of_arbNested_m428B` — AW-R: at an activated reserved borrow anchor
  (stored types kept), an inner activated reserved borrow of its content raised with a node of
  its content dead-wrapped (crate HG-N of m425C, no fold anywhere);

with their shared pieces `Env.deadWrapLeaf_m428B` (the Dead-Right leaf from BC data, any node),
`Value.RaiseDR_m385I.arbLeaf_of_m428B` (an `arbLeaf` from its data) and
`Value.WalkCrossTracked.of_notHidden_m428B` (the crossing fact when no crossed borrow has a hidden
initial lifetime, current frame). The regressions (HG, HG2, HG-F, HG-N have a RAISE-DR step at
their walk states) are kernel-checked in `Tests/M428BProdScratch.lean`.

Proof-side; no rule, invariant or definition of the simulation is changed.
-/

@[expose] public section

namespace BorrowCheck.LLBCA

variable {D : BC.DeclCtx}

/-- **The Dead-Right leaf of a node read in the environment, from its BC data** (the leaf of
    `Env.ExitWrapDRStepActC_m419I.of_nodeCur` and of the RAISE-DR producer, for any node `C`): `C`
    at a bottom-free path `W` of a named binding, well formed at `Α'`, its view forgettable at
    `Α'`, a dead target `&β' mut (τ'_p | τ'_c)` compatible with it: the LLBCα
    Subtype-MutableBorrow-Dead-Right leaf `C ≤ DMB(β', τ'_p, τ'_p, τ'_c, τ'_c, some C)` at every
    loan set, the dead borrow well formed at `Α'` and valid. -/
theorem Env.deadWrapLeaf_m428B {Δ : TyVarCtx} {Γ : BC.LftCtx} {Ω : Env}
    (hwf : Env.WellFormedAndLive D Δ Γ Ω) (hhw : Env.HiddenWf Γ Ω) {i : Nat} {x : String}
    {root : Value} (hget : Ω.bindings[i]? = some (.named x, root)) {W : PathElems} {C : Value}
    (hrW : Read root W C) (hbot : PathElem.bot ∉ W) {Α' : BC.LftSet}
    (hCwf : C.WellFormed D Δ (Env.hctx Γ Ω) Α') {β' : Option Lifetime} {τ'_p τ'_c : BC.Ty}
    (hfB : BC.Forgettable D Δ.toBC (Env.hctx Γ Ω) Α' false C.toBC)
    (hd : BC.LftDead (Env.hctx Γ Ω) β')
    (hcomp : BC.Compat D C.toBC (.mutBorrow β' τ'_p τ'_c))
    (hwT : (BC.Ty.mutBorrow β' τ'_p τ'_c).WellFormed D Δ.toBC)
    (hvT : (BC.Ty.mutBorrow β' τ'_p τ'_c).ValidLifetimes (Env.hctx Γ Ω)) :
    (∀ Λ, Subtype D Δ (Env.hctx Γ Ω) Α' Λ C (.deadMutBorrow β' τ'_p τ'_p τ'_c τ'_c (some C))) ∧
      (Value.deadMutBorrow β' τ'_p τ'_p τ'_c τ'_c (some C)).WellFormed D Δ (Env.hctx Γ Ω) Α' ∧
      (Value.deadMutBorrow β' τ'_p τ'_p τ'_c τ'_c (some C)).AllValidLifetimes (Env.hctx Γ Ω) := by
  have hD : D.WellFormed := hwf.declsWf
  have hmem : (BC.Binder.named x, root) ∈ Ω.bindings := List.mem_of_getElem? hget
  have hl : Ω.lookup i = some root := by simp [Env.lookup, hget]
  have hE : EnvRead Ω ⟨i, W⟩ C := .base hl hrW
  have halC : C.AllValidLifetimes (Env.hctx Γ Ω) :=
    (hwf.allLive_read_hctx (EnvRead.base (π := ⟨i, []⟩) hl (.base rfl rfl))).read hrW
  have hHL : C.HiddenLive (Env.hctx Γ Ω) := fun η hη =>
    (Env.hctx_live_mem_iff Γ Ω η).mpr (.inr (hE.hidden_subset η hη))
  have hanc : C.AnchorsDead (Env.hctx Γ Ω) := Read.anchorsDead_of_binding hhw hmem hrW hbot
  have hforg : Forgettable D Δ (Env.hctx Γ Ω) Α' false C :=
    Forgettable.of_toBC hD hCwf halC rfl hfB hHL hanc
  obtain ⟨hpc, hwp, hwc, -⟩ := BC.Ty.WellFormed.mutBorrow_iff.mp hwT
  obtain ⟨hβv, hτ'pv, hτ'cv⟩ := BC.Ty.ValidLifetimes_mutBorrow.mp hvT
  have hcompT : CompatType D C (.mutBorrow β' τ'_p τ'_c) := hcomp
  refine ⟨fun _ => .mutBorrowDeadRight rfl hd (.refl rfl) hforg hpc hcompT, ?_,
    ⟨BC.LftValidV_ofOpt.mp (by simpa only [BC.LftVar.monadLift_eq_ofOpt] using hβv), hτ'pv,
      hτ'pv, hτ'cv, hτ'cv, halC⟩⟩
  unfold Value.WellFormed
  exact ⟨hpc, hd, hwp, hwc, .reflOld rfl, .refl, hwc, hforg, hcompT, hCwf⟩

/-- **An AR-RAISE leaf from its data** (round m428B; m422I's `Value.RaiseArb_m422I`): the
    activated reserved borrow `u = ARB(a, τ_p, β, τ_f, c)`, well formed at `Α` with its content
    hidden-live, the node `C` at a loan spine `P` of `c` with a Dead-Right leaf (well formed,
    valid), the raise `τ_p ↦ τ_p'` (BC Subtype-ReservedBorrow at `Α`, the raised type well formed
    and valid), the new content re-checked against the RAISED stored type: the chain
    `arbLeaf` exists, writing the dead wrap at `P`. -/
theorem Value.RaiseDR_m385I.arbLeaf_of_m428B {Δ : TyVarCtx} {Γ : BC.LftCtx} {Α : BC.LftSet}
    (hD : D.WellFormed) {a β : Option Lifetime} {τ_p τ_p' τ_f : BC.Ty} {c C : Value}
    {P : PathElems} {β' : Option Lifetime} {τ'_p τ'_c : BC.Ty}
    (hwfu : (Value.activatedResBorrow a τ_p β τ_f c).WellFormed D Δ Γ Α)
    (hHLc : c.HiddenLive Γ)
    (hP : c.LoanSpineAlong false P) (hrC : Read c P C)
    (hraise : BC.Subtype D Δ.toBC Γ Α (.resBorrow a τ_p β τ_f) (.resBorrow a τ_p' β τ_f))
    (hcp' : BC.Compat D τ_p' τ_f) (hwp' : τ_p'.WellFormed D Δ.toBC)
    (hvτ' : τ_p'.ValidLifetimes Γ)
    (hleaf : ∀ Λ, Subtype D Δ Γ (Value.alphaAt Γ Α c P) Λ C
      (.deadMutBorrow β' τ'_p τ'_p τ'_c τ'_c (some C)))
    (hdwf : (Value.deadMutBorrow β' τ'_p τ'_p τ'_c τ'_c (some C)).WellFormed D Δ Γ
      (Value.alphaAt Γ Α c P))
    (hdval : (Value.deadMutBorrow β' τ'_p τ'_p τ'_c τ'_c (some C)).AllValidLifetimes Γ)
    (hm : C.HasOpenMb)
    (hre : ∀ c', Write c P (.deadMutBorrow β' τ'_p τ'_p τ'_c τ'_c (some C)) c' →
      BC.Subtype D Δ.toBC Γ Α c'.toBC (.mutBorrow β τ_f τ_p')) :
    ∃ c', Write c P (.deadMutBorrow β' τ'_p τ'_p τ'_c τ'_c (some C)) c' ∧
      Value.RaiseDR_m385I D Δ Γ Α (.activatedResBorrow a τ_p β τ_f c)
        (.activatedResBorrow a τ_p' β τ_f c') (.loan :: P) C := by
  obtain ⟨c', hwP⟩ := read_write_exists hrC (.deadMutBorrow β' τ'_p τ'_p τ'_c τ'_c (some C))
  have hwfu₀ := hwfu
  obtain ⟨hbw, hwfc, -⟩ := hwfu₀
  obtain ⟨-, -, hwf_f, hca, hcb⟩ := BC.Ty.WellFormed.resBorrow_iff.mp hbw
  have hwT' : (BC.Ty.resBorrow a τ_p' β τ_f).WellFormed D Δ.toBC :=
    BC.Ty.WellFormed.resBorrow_iff.mpr ⟨hcp', hwp', hwf_f, hca, hcb⟩
  have hwfc' : c.WellFormed D Δ Γ Α := by simpa only [Value.alphaAt] using hwfc
  have hsubc : ∀ Λ, c.loanSet ⊆ Λ → Subtype D Δ Γ Α Λ c c' := fun Λ hΛ =>
    Subtype.write_spine hD P hP (fun h => absurd h Bool.false_ne_true) hwfc' hrC hwP hΛ
      fun Λ' _ => hleaf Λ'
  have hwfcn : c'.WellFormed D Δ Γ Α :=
    hwP.wellFormed_strict hwfc' (hwfc'.subtype (hHL := hHLc) hD (hsubc _ subset_rfl)) hdwf
  exact ⟨c', hwP, .arbLeaf hraise hvτ' hwfu hP hrC hwP hleaf hdval ⟨hwT', hwfcn, hre c' hwP⟩ hm⟩

/-- **The walk gate at a current-frame binding selects hidden initial lifetimes only** (round
    m431B: `Env.WalkGate.cur_m136D` of `Cleanup/PostWalkKit.lean`, restated here so that this file
    is upstream of the walk's dispatch). -/
theorem Env.WalkGate.cur_m431B {Γ : BC.LftCtx} {Tr : Nat → Lifetime → Prop} {Ω : Env} {i : Nat}
    {root : Value} {Q : PathElems} {α₀ : Lifetime} {α : Option Lifetime}
    (hi : i < Ω.curFrame.bindings.length) (h : Env.WalkGate D Γ Tr Ω i root Q α₀ α) :
    α₀ ∈ Ω.hidden.toFinset \ Env.prot Γ Ω ∨ (α = none ∧ α₀ ∈ Ω.hidden) ∨
      (∃ a, α = some a ∧ a ∈ Ω.hidden.toFinset \ Env.prot Γ Ω) := by
  have hoff : ∀ d, Ω.curFrame.bindings.length ≤ Call.Env.outOffset (d + 1) Ω := fun d => by
    simp only [Call.Env.outOffset]
    omega
  rcases h with ⟨hge, -⟩ | ⟨d, hd, -⟩ | ⟨h, -⟩ | ⟨hge, -⟩ | h | ⟨a, hα, ha, -⟩
  · exact absurd hge (by omega)
  · exact absurd (le_trans (hoff d) hd) (by omega)
  · rcases h with h | ⟨ho, -⟩
    · exact .inl h
    · exact absurd ho (by simp only [Env.OutsideCurFrame]; omega)
  · exact absurd hge (by omega)
  · exact .inr (.inl h)
  · exact .inr (.inr ⟨a, hα, ha⟩)

/-- **The crossing fact at a current-frame binding when no crossed borrow has a hidden initial
    or view lifetime** (the walk gate selects only hidden initial/view lifetimes there,
    `Env.WalkGate.cur_m431B`). -/
theorem Value.WalkCrossTracked.of_notHidden_m428B {Δ : TyVarCtx} {Γ : BC.LftCtx}
    {Tr : Nat → Lifetime → Prop} {Ω : Env} {i : Nat} {root : Value} {Q : PathElems}
    {K K' : Value} {P : PathElems} (hcur : i < Ω.curFrame.bindings.length)
    (hnh : ∀ (P₁ P₂ : PathElems) (ℓ : LoanId) (α₀ : Lifetime) (α : Option Lifetime)
      (τ_p_0 τ_p : BC.Ty) (w : Value), P = P₁ ++ .deref :: P₂ →
      Read K P₁ (.mutBorrow ℓ α₀ α τ_p_0 τ_p w) →
      α₀ ∉ Ω.hidden ∧ ∀ a, α = some a → a ∉ Ω.hidden) :
    Value.WalkCrossTracked D Δ (Env.hctx Γ Ω) (Env.WalkGate D Γ Tr Ω i root Q) K K' P := by
  intro P₁ P₂ ℓ α₀ α τ_p_0 τ_p w w' hP h₁ _ hS
  have hnh' := hnh P₁ P₂ ℓ α₀ α τ_p_0 τ_p w hP h₁
  rcases Env.WalkGate.cur_m431B hcur hS with h | ⟨-, h⟩ | ⟨a, rfl, ha⟩
  · exact absurd (List.mem_toFinset.mp (Finset.mem_sdiff.mp h).1) hnh'.1
  · exact absurd h hnh'.1
  · exact absurd (List.mem_toFinset.mp (Finset.mem_sdiff.mp ha).1) (hnh'.2 a rfl)

/-- **AR-RAISE in a fold field** (round m428B; m422I cp. 3, crates HG / HG2): at a current-frame
    binding, the fold `K` at the folded spine `Q` (header kept) holds, at the loan spine `R` of its
    field `k`, an activated reserved borrow `u = ARB(a, τ_p, β, τ_f, c)`; the node `C` (holding an
    open mutable borrow) at the loan spine `P` of `c` has a Dead-Right image `&β' mut (τ'_p | τ'_c)`
    (`C`'s view forgettable, `β'` dead, compatible); the stored current is raised to `τ_p'`; the new
    content re-checks against the RAISED stored type and the new field against `K`'s field type;
    the crossing fact holds. Then a RAISE-DR step exists (`step` over `arbLeaf`). -/
theorem Env.PostWalkStepRD_m385I.of_arbField_m428B {Δ : TyVarCtx} {Γ : BC.LftCtx} {Ω : Env}
    {Tr : Nat → Lifetime → Prop} (hc : Env.SimInvariantCore D Δ Γ Ω) {i : Nat} {x : String}
    {root : Value} (hget : Ω.bindings[i]? = some (.named x, root))
    (hcur : i < Ω.curFrame.bindings.length) {Q : PathElems} {T : String} {n : Nat}
    {αs : List (Option Lifetime)} {θ₀ : BC.Ty} {τs : List BC.Ty} {vs : List Value}
    {ηs : List Lifetime} {ζ : Option Lifetime} {φ : Bool} {k : Nat} (hk : k < vs.length)
    {R P : PathElems} {a β : Option Lifetime} {τ_p τ_p' τ_f : BC.Ty} {c C : Value}
    {β' : Option Lifetime} {τ'_p τ'_c : BC.Ty}
    (hQ : root.FoldedSpineAlong Q)
    (hrK : Read root Q (.adt T n false (some (αs, θ₀)) τs vs ηs ζ φ))
    (hR : vs[k].LoanSpineAlong false R)
    (hru : Read vs[k] R (.activatedResBorrow a τ_p β τ_f c))
    (hP : c.LoanSpineAlong false P) (hrC : Read c P C)
    (hraise : BC.Subtype D Δ.toBC (Env.hctx Γ Ω)
      (Value.alphaAt (Env.hctx Γ Ω) (Value.alphaAt (Env.hctx Γ Ω) ∅ root Q) vs[k] R)
      (.resBorrow a τ_p β τ_f) (.resBorrow a τ_p' β τ_f))
    (hcp' : BC.Compat D τ_p' τ_f) (hwp' : τ_p'.WellFormed D Δ.toBC)
    (hvτ' : τ_p'.ValidLifetimes (Env.hctx Γ Ω))
    (hfB : BC.Forgettable D Δ.toBC (Env.hctx Γ Ω) (Value.alphaAt (Env.hctx Γ Ω)
      (Value.alphaAt (Env.hctx Γ Ω) (Value.alphaAt (Env.hctx Γ Ω) ∅ root Q) vs[k] R) c P)
      false C.toBC)
    (hd : BC.LftDead (Env.hctx Γ Ω) β') (hcomp : BC.Compat D C.toBC (.mutBorrow β' τ'_p τ'_c))
    (hwT : (BC.Ty.mutBorrow β' τ'_p τ'_c).WellFormed D Δ.toBC)
    (hvT : (BC.Ty.mutBorrow β' τ'_p τ'_c).ValidLifetimes (Env.hctx Γ Ω))
    (hm : C.HasOpenMb)
    (hre : ∀ c', Write c P (.deadMutBorrow β' τ'_p τ'_p τ'_c τ'_c (some C)) c' →
      BC.Subtype D Δ.toBC (Env.hctx Γ Ω)
        (Value.alphaAt (Env.hctx Γ Ω) (Value.alphaAt (Env.hctx Γ Ω) ∅ root Q) vs[k] R)
        c'.toBC (.mutBorrow β τ_f τ_p'))
    (hfld : ∀ c' f', Write c P (.deadMutBorrow β' τ'_p τ'_p τ'_c τ'_c (some C)) c' →
      Write vs[k] R (.activatedResBorrow a τ_p' β τ_f c') f' →
      ∀ T_d, D.HasTypeDecl T T_d →
      ∀ (hk' : k < (T_d.fieldTypesExists n αs τs (ηs.map some)).length),
        BC.Subtype D Δ.toBC ((Env.hctx Γ Ω).killOpt ζ) (Value.alphaAt (Env.hctx Γ Ω) ∅ root Q)
          f'.toBC (T_d.fieldTypesExists n αs τs (ηs.map some))[k])
    (hX : ∀ c' f', Write c P (.deadMutBorrow β' τ'_p τ'_p τ'_c τ'_c (some C)) c' →
      Write vs[k] R (.activatedResBorrow a τ_p' β τ_f c') f' →
      Value.WalkCrossTracked D Δ (Env.hctx Γ Ω) (Env.WalkGate D Γ Tr Ω i root Q)
        (.adt T n false (some (αs, θ₀)) τs vs ηs ζ φ)
        (.adt T n false (some (αs, θ₀)) τs (vs.set k f') ηs ζ φ) (.field k :: (R ++ .loan :: P))) :
    ∃ Ω', Env.PostWalkStepRD_m385I D Δ Γ Tr Ω Ω' := by
  have hwf : Env.WellFormedAndLive D Δ Γ Ω := by
    simpa only [Env.consAnonList_nil] using hc.core.wellFormedAndLive
  have hD : D.WellFormed := hwf.declsWf
  have hmem : (BC.Binder.named x, root) ∈ Ω.bindings := List.mem_of_getElem? hget
  have hl : Ω.lookup i = some root := by simp [Env.lookup, hget]
  have hwfK := Value.WellFormed.read_at_spine hrK (hwf.bindingsWf _ hmem) hQ
  have hwfk := (hwfK.foldedField hk).1
  have hRf := Value.LoanSpineAlong.foldedSpine R hR
  have hPf := Value.LoanSpineAlong.foldedSpine P hP
  have hwfu := Value.WellFormed.read_at_spine hru hwfk hRf
  have hwfu₀ := hwfu
  obtain ⟨-, hwfc, -⟩ := hwfu₀
  have hwfc' : c.WellFormed D Δ (Env.hctx Γ Ω)
      (Value.alphaAt (Env.hctx Γ Ω) (Value.alphaAt (Env.hctx Γ Ω) ∅ root Q) vs[k] R) := by
    simpa only [Value.alphaAt] using hwfc
  have hru' : Read root (Q ++ .field k :: R) (.activatedResBorrow a τ_p β τ_f c) :=
    hrK.append (.fieldAdt rfl (List.getElem?_eq_getElem hk) rfl hru)
  have hrc : Read root ((Q ++ .field k :: R) ++ [.loan]) c := hru'.append Read.arbLoan_m428B
  have hHLc : c.HiddenLive (Env.hctx Γ Ω) := fun η hη =>
    (Env.hctx_live_mem_iff Γ Ω η).mpr (.inr ((EnvRead.base (π := ⟨i, _⟩) hl hrc).hidden_subset η hη))
  have hrCr : Read root ((Q ++ .field k :: R) ++ .loan :: P) C :=
    hru'.append (Read.cons_iff.mpr ⟨c, rfl, hrC⟩)
  have hbot : PathElem.bot ∉ (Q ++ .field k :: R) ++ .loan :: P := by
    simp only [List.mem_append, List.mem_cons, reduceCtorEq, false_or, not_or]
    exact ⟨⟨hQ.var_bot_not_mem.2, hRf.var_bot_not_mem.2⟩, hPf.var_bot_not_mem.2⟩
  have hCwf := Value.WellFormed.read_at_spine hrC hwfc' hPf
  obtain ⟨hleaf, hdwf, hdval⟩ :=
    Env.deadWrapLeaf_m428B hwf hc.hiddenWf hget hrCr hbot hCwf hfB hd hcomp hwT hvT
  obtain ⟨c', hwP, hch⟩ := Value.RaiseDR_m385I.arbLeaf_of_m428B hD hwfu hHLc hP hrC hraise hcp'
    hwp' hvτ' hleaf hdwf hdval hm hre
  obtain ⟨f', hwR⟩ := read_write_exists hru (.activatedResBorrow a τ_p' β τ_f c')
  have hrf : EnvRead Ω ⟨i, Q ++ [.field k]⟩ vs[k] :=
    EnvRead.append (EnvRead.base (π := ⟨i, Q⟩) hl hrK)
      (Read.cons_iff.mpr ⟨vs[k], by simp [Value.childAt, hk], .base rfl rfl⟩)
  have hHLf : vs[k].HiddenLive (Env.hctx Γ Ω) := fun η hη =>
    (Env.hctx_live_mem_iff Γ Ω η).mpr (.inr (hrf.hidden_subset η hη))
  have hsubf : ∀ Λ', vs[k].loanSet ⊆ Λ' → Subtype D Δ (Env.hctx Γ Ω)
      (Value.alphaAt (Env.hctx Γ Ω) ∅ root Q) Λ' vs[k] f' := fun Λ' hΛ' =>
    Subtype.write_spine hD R hR (fun h => absurd h Bool.false_ne_true) hwfk hru hwR hΛ'
      fun Λ'' hΛ'' => hch.subtype hD Λ'' ((Read.loanSet_subset hru).trans (hΛ'.trans hΛ''))
  have hwff' : f'.WellFormed D Δ (Env.hctx Γ Ω) (Value.alphaAt (Env.hctx Γ Ω) ∅ root Q) :=
    hwR.wellFormed_strict hwfk (hwfk.subtype (hHL := hHLf) hD (hsubf _ subset_rfl)) hch.wf.2
  obtain ⟨-, hfield⟩ := hwfK.foldedField hk
  obtain ⟨hwfK', -⟩ := Value.WellFormed.replaceFoldedField (Λ := vs[k].loanSet) hwfK hk
    (fun T_d hT' hk'' => ⟨.trans (BC.Compat.symm
        (Subtype.weak_compat (hsubf _ subset_rfl) hD (hwfk.weak hD)).2)
        (hfield T_d hT' hk'').1, hfld c' f' hwP hwR T_d hT' hk''⟩) hwff' hsubf
  obtain ⟨out, hwK⟩ := read_write_exists hrK
    (.adt T n false (some (αs, θ₀)) τs (vs.set k f') ηs ζ φ)
  have halK : (Value.adt T n false (some (αs, θ₀)) τs vs ηs ζ φ).AllValidLifetimes
      (Env.hctx Γ Ω) :=
    (hwf.allLive_read_hctx (EnvRead.base (π := ⟨i, []⟩) hl (.base rfl rfl))).read hrK
  exact ⟨_, Env.PostWalkStepRD_m385I.of_field_m428B hk (hX c' f' hwP hwR) hget hQ hrK hwK hwfK
    hwfK' hR hru hch hwR halK.2.1 hcur⟩

/-- **DR-ARB at an anchor's field** (round m428B; C1 of `reports/bc3-wC-m425.md`, crate HG-F): at a
    current-frame binding, the fold `K` at the folded spine `Q` (header kept) holds, at the loan
    spine `P` of its field `k`, a node `C` holding an open mutable borrow (in practice a whole
    activated reserved borrow) with a Dead-Right image `&β' mut (τ'_p | τ'_c)`; the new field
    re-checks against `K`'s field type; the crossing fact holds. Then a RAISE-DR step exists
    (`leafDR` at the anchor, `τs' = τs`). -/
theorem Env.PostWalkStepRD_m385I.of_drField_m428B {Δ : TyVarCtx} {Γ : BC.LftCtx} {Ω : Env}
    {Tr : Nat → Lifetime → Prop} (hc : Env.SimInvariantCore D Δ Γ Ω) {i : Nat} {x : String}
    {root : Value} (hget : Ω.bindings[i]? = some (.named x, root))
    (hcur : i < Ω.curFrame.bindings.length) {Q : PathElems} {T : String} {n : Nat}
    {αs : List (Option Lifetime)} {θ₀ : BC.Ty} {τs : List BC.Ty} {vs : List Value}
    {ηs : List Lifetime} {ζ : Option Lifetime} {φ : Bool} {k : Nat} (hk : k < vs.length)
    {P : PathElems} {C : Value} {β' : Option Lifetime} {τ'_p τ'_c : BC.Ty}
    (hQ : root.FoldedSpineAlong Q)
    (hrK : Read root Q (.adt T n false (some (αs, θ₀)) τs vs ηs ζ φ))
    (hP : vs[k].LoanSpineAlong false P) (hrC : Read vs[k] P C)
    (hfB : BC.Forgettable D Δ.toBC (Env.hctx Γ Ω)
      (Value.alphaAt (Env.hctx Γ Ω) (Value.alphaAt (Env.hctx Γ Ω) ∅ root Q) vs[k] P) false C.toBC)
    (hd : BC.LftDead (Env.hctx Γ Ω) β') (hcomp : BC.Compat D C.toBC (.mutBorrow β' τ'_p τ'_c))
    (hwT : (BC.Ty.mutBorrow β' τ'_p τ'_c).WellFormed D Δ.toBC)
    (hvT : (BC.Ty.mutBorrow β' τ'_p τ'_c).ValidLifetimes (Env.hctx Γ Ω))
    (hm : C.HasOpenMb)
    (hfld : ∀ f', Write vs[k] P (.deadMutBorrow β' τ'_p τ'_p τ'_c τ'_c (some C)) f' →
      ∀ T_d, D.HasTypeDecl T T_d →
      ∀ (hk' : k < (T_d.fieldTypesExists n αs τs (ηs.map some)).length),
        BC.Subtype D Δ.toBC ((Env.hctx Γ Ω).killOpt ζ) (Value.alphaAt (Env.hctx Γ Ω) ∅ root Q)
          f'.toBC (T_d.fieldTypesExists n αs τs (ηs.map some))[k])
    (hX : ∀ f', Write vs[k] P (.deadMutBorrow β' τ'_p τ'_p τ'_c τ'_c (some C)) f' →
      Value.WalkCrossTracked D Δ (Env.hctx Γ Ω) (Env.WalkGate D Γ Tr Ω i root Q)
        (.adt T n false (some (αs, θ₀)) τs vs ηs ζ φ)
        (.adt T n false (some (αs, θ₀)) τs (vs.set k f') ηs ζ φ) (.field k :: P)) :
    ∃ Ω', Env.PostWalkStepRD_m385I D Δ Γ Tr Ω Ω' := by
  have hwf : Env.WellFormedAndLive D Δ Γ Ω := by
    simpa only [Env.consAnonList_nil] using hc.core.wellFormedAndLive
  have hD : D.WellFormed := hwf.declsWf
  have hmem : (BC.Binder.named x, root) ∈ Ω.bindings := List.mem_of_getElem? hget
  have hl : Ω.lookup i = some root := by simp [Env.lookup, hget]
  have hwfK := Value.WellFormed.read_at_spine hrK (hwf.bindingsWf _ hmem) hQ
  have hwfk := (hwfK.foldedField hk).1
  have hPf := Value.LoanSpineAlong.foldedSpine P hP
  have hrCr : Read root (Q ++ .field k :: P) C :=
    hrK.append (.fieldAdt rfl (List.getElem?_eq_getElem hk) rfl hrC)
  have hbot : PathElem.bot ∉ Q ++ .field k :: P := by
    simp only [List.mem_append, List.mem_cons, reduceCtorEq, false_or, not_or]
    exact ⟨hQ.var_bot_not_mem.2, hPf.var_bot_not_mem.2⟩
  have hCwf := Value.WellFormed.read_at_spine hrC hwfk hPf
  obtain ⟨hleaf, hdwf, hdval⟩ :=
    Env.deadWrapLeaf_m428B hwf hc.hiddenWf hget hrCr hbot hCwf hfB hd hcomp hwT hvT
  obtain ⟨f', hwP⟩ := read_write_exists hrC (.deadMutBorrow β' τ'_p τ'_p τ'_c τ'_c (some C))
  have hrf : EnvRead Ω ⟨i, Q ++ [.field k]⟩ vs[k] :=
    EnvRead.append (EnvRead.base (π := ⟨i, Q⟩) hl hrK)
      (Read.cons_iff.mpr ⟨vs[k], by simp [Value.childAt, hk], .base rfl rfl⟩)
  have hHLf : vs[k].HiddenLive (Env.hctx Γ Ω) := fun η hη =>
    (Env.hctx_live_mem_iff Γ Ω η).mpr (.inr (hrf.hidden_subset η hη))
  have hsubf : ∀ Λ', vs[k].loanSet ⊆ Λ' → Subtype D Δ (Env.hctx Γ Ω)
      (Value.alphaAt (Env.hctx Γ Ω) ∅ root Q) Λ' vs[k] f' := fun Λ' hΛ' =>
    Subtype.write_spine hD P hP (fun h => absurd h Bool.false_ne_true) hwfk hrC hwP hΛ'
      fun Λ'' _ => hleaf Λ''
  have hwff' : f'.WellFormed D Δ (Env.hctx Γ Ω) (Value.alphaAt (Env.hctx Γ Ω) ∅ root Q) :=
    hwP.wellFormed_strict hwfk (hwfk.subtype (hHL := hHLf) hD (hsubf _ subset_rfl)) hdwf
  obtain ⟨-, hfield⟩ := hwfK.foldedField hk
  obtain ⟨hwfK', -⟩ := Value.WellFormed.replaceFoldedField (Λ := vs[k].loanSet) hwfK hk
    (fun T_d hT' hk'' => ⟨.trans (BC.Compat.symm
        (Subtype.weak_compat (hsubf _ subset_rfl) hD (hwfk.weak hD)).2)
        (hfield T_d hT' hk'').1, hfld f' hwP T_d hT' hk''⟩) hwff' hsubf
  obtain ⟨out, hwK⟩ := read_write_exists hrK
    (.adt T n false (some (αs, θ₀)) τs (vs.set k f') ηs ζ φ)
  have halK : (Value.adt T n false (some (αs, θ₀)) τs vs ηs ζ φ).AllValidLifetimes
      (Env.hctx Γ Ω) :=
    (hwf.allLive_read_hctx (EnvRead.base (π := ⟨i, []⟩) hl (.base rfl rfl))).read hrK
  exact ⟨_, i, x, root, out, Q, _, _, _, C, hX f' hwP, hget, hQ, hrK, hwK,
    .leafDR hk .refl (fun _ _ _ => .refl) halK.2.1 hwfK hP hrC hwP hleaf hdval hwfK' hm,
    Value.toBC_fold_content _ vs _, rfl, hcur⟩

/-- **AW-R at an activated anchor** (round m428B; C2 of `reports/bc3-wC-m425.md`, crate HG-N): at a
    current-frame binding, the activated reserved borrow `q = ARB(a_q, τ_pq, β_q, τ_fq, c_q)` at the
    folded spine `Q` holds, at the loan spine `R` of its content, an activated reserved borrow
    `u = ARB(a, τ_p, β, τ_f, c)`; the node `C` at the loan spine `P` of `c` has a Dead-Right image;
    `u`'s stored current is raised to `τ_p'`, its new content re-checks against the RAISED type, and
    `q`'s new content re-checks against `q`'s UNCHANGED stored type; the crossing fact holds. Then a
    RAISE-DR step exists (`arbStep` at `q`, stored types kept, over `arbLeaf` at `u`). -/
theorem Env.PostWalkStepRD_m385I.of_arbNested_m428B {Δ : TyVarCtx} {Γ : BC.LftCtx} {Ω : Env}
    {Tr : Nat → Lifetime → Prop} (hc : Env.SimInvariantCore D Δ Γ Ω) {i : Nat} {x : String}
    {root : Value} (hget : Ω.bindings[i]? = some (.named x, root))
    (hcur : i < Ω.curFrame.bindings.length) {Q : PathElems}
    {a_q β_q : Option Lifetime} {τ_pq τ_fq : BC.Ty} {c_q : Value}
    {R P : PathElems} {a β : Option Lifetime} {τ_p τ_p' τ_f : BC.Ty} {c C : Value}
    {β' : Option Lifetime} {τ'_p τ'_c : BC.Ty}
    (hQ : root.FoldedSpineAlong Q)
    (hrK : Read root Q (.activatedResBorrow a_q τ_pq β_q τ_fq c_q))
    (hR : c_q.LoanSpineAlong false R)
    (hru : Read c_q R (.activatedResBorrow a τ_p β τ_f c))
    (hP : c.LoanSpineAlong false P) (hrC : Read c P C)
    (hraise : BC.Subtype D Δ.toBC (Env.hctx Γ Ω)
      (Value.alphaAt (Env.hctx Γ Ω) (Value.alphaAt (Env.hctx Γ Ω) ∅ root Q) c_q R)
      (.resBorrow a τ_p β τ_f) (.resBorrow a τ_p' β τ_f))
    (hcp' : BC.Compat D τ_p' τ_f) (hwp' : τ_p'.WellFormed D Δ.toBC)
    (hvτ' : τ_p'.ValidLifetimes (Env.hctx Γ Ω))
    (hfB : BC.Forgettable D Δ.toBC (Env.hctx Γ Ω) (Value.alphaAt (Env.hctx Γ Ω)
      (Value.alphaAt (Env.hctx Γ Ω) (Value.alphaAt (Env.hctx Γ Ω) ∅ root Q) c_q R) c P)
      false C.toBC)
    (hd : BC.LftDead (Env.hctx Γ Ω) β') (hcomp : BC.Compat D C.toBC (.mutBorrow β' τ'_p τ'_c))
    (hwT : (BC.Ty.mutBorrow β' τ'_p τ'_c).WellFormed D Δ.toBC)
    (hvT : (BC.Ty.mutBorrow β' τ'_p τ'_c).ValidLifetimes (Env.hctx Γ Ω))
    (hm : C.HasOpenMb)
    (hre : ∀ c', Write c P (.deadMutBorrow β' τ'_p τ'_p τ'_c τ'_c (some C)) c' →
      BC.Subtype D Δ.toBC (Env.hctx Γ Ω)
        (Value.alphaAt (Env.hctx Γ Ω) (Value.alphaAt (Env.hctx Γ Ω) ∅ root Q) c_q R)
        c'.toBC (.mutBorrow β τ_f τ_p'))
    (hreq : ∀ c' c_q', Write c P (.deadMutBorrow β' τ'_p τ'_p τ'_c τ'_c (some C)) c' →
      Write c_q R (.activatedResBorrow a τ_p' β τ_f c') c_q' →
      BC.Subtype D Δ.toBC (Env.hctx Γ Ω) (Value.alphaAt (Env.hctx Γ Ω) ∅ root Q)
        c_q'.toBC (.mutBorrow β_q τ_fq τ_pq))
    (hX : ∀ c' c_q', Write c P (.deadMutBorrow β' τ'_p τ'_p τ'_c τ'_c (some C)) c' →
      Write c_q R (.activatedResBorrow a τ_p' β τ_f c') c_q' →
      Value.WalkCrossTracked D Δ (Env.hctx Γ Ω) (Env.WalkGate D Γ Tr Ω i root Q)
        (.activatedResBorrow a_q τ_pq β_q τ_fq c_q) (.activatedResBorrow a_q τ_pq β_q τ_fq c_q')
        (.loan :: (R ++ .loan :: P))) :
    ∃ Ω', Env.PostWalkStepRD_m385I D Δ Γ Tr Ω Ω' := by
  have hwf : Env.WellFormedAndLive D Δ Γ Ω := by
    simpa only [Env.consAnonList_nil] using hc.core.wellFormedAndLive
  have hD : D.WellFormed := hwf.declsWf
  have hmem : (BC.Binder.named x, root) ∈ Ω.bindings := List.mem_of_getElem? hget
  have hl : Ω.lookup i = some root := by simp [Env.lookup, hget]
  have hwfq := Value.WellFormed.read_at_spine hrK (hwf.bindingsWf _ hmem) hQ
  have hwfq₀ := hwfq
  obtain ⟨hbwq, hwfcq, -⟩ := hwfq₀
  have hwfcq' : c_q.WellFormed D Δ (Env.hctx Γ Ω) (Value.alphaAt (Env.hctx Γ Ω) ∅ root Q) := by
    simpa only [Value.alphaAt] using hwfcq
  have hRf := Value.LoanSpineAlong.foldedSpine R hR
  have hPf := Value.LoanSpineAlong.foldedSpine P hP
  have hwfu := Value.WellFormed.read_at_spine hru hwfcq' hRf
  have hwfu₀ := hwfu
  obtain ⟨-, hwfc, -⟩ := hwfu₀
  have hwfc' : c.WellFormed D Δ (Env.hctx Γ Ω)
      (Value.alphaAt (Env.hctx Γ Ω) (Value.alphaAt (Env.hctx Γ Ω) ∅ root Q) c_q R) := by
    simpa only [Value.alphaAt] using hwfc
  have hrcq : Read root (Q ++ [.loan]) c_q := hrK.append Read.arbLoan_m428B
  have hru' : Read root ((Q ++ [.loan]) ++ R) (.activatedResBorrow a τ_p β τ_f c) :=
    hrcq.append hru
  have hrc : Read root (((Q ++ [.loan]) ++ R) ++ [.loan]) c := hru'.append Read.arbLoan_m428B
  have hHLcq : c_q.HiddenLive (Env.hctx Γ Ω) := fun η hη =>
    (Env.hctx_live_mem_iff Γ Ω η).mpr
      (.inr ((EnvRead.base (π := ⟨i, _⟩) hl hrcq).hidden_subset η hη))
  have hHLc : c.HiddenLive (Env.hctx Γ Ω) := fun η hη =>
    (Env.hctx_live_mem_iff Γ Ω η).mpr (.inr ((EnvRead.base (π := ⟨i, _⟩) hl hrc).hidden_subset η hη))
  have hrCr : Read root (((Q ++ [.loan]) ++ R) ++ .loan :: P) C :=
    hru'.append (Read.cons_iff.mpr ⟨c, rfl, hrC⟩)
  have hbot : PathElem.bot ∉ ((Q ++ [.loan]) ++ R) ++ .loan :: P := by
    simp only [List.mem_append, List.mem_cons, reduceCtorEq, false_or, not_or, List.not_mem_nil,
      or_false]
    exact ⟨⟨hQ.var_bot_not_mem.2, hRf.var_bot_not_mem.2⟩, hPf.var_bot_not_mem.2⟩
  have hCwf := Value.WellFormed.read_at_spine hrC hwfc' hPf
  obtain ⟨hleaf, hdwf, hdval⟩ :=
    Env.deadWrapLeaf_m428B hwf hc.hiddenWf hget hrCr hbot hCwf hfB hd hcomp hwT hvT
  obtain ⟨c', hwP, hch⟩ := Value.RaiseDR_m385I.arbLeaf_of_m428B hD hwfu hHLc hP hrC hraise hcp'
    hwp' hvτ' hleaf hdwf hdval hm hre
  obtain ⟨c_q', hwR⟩ := read_write_exists hru (.activatedResBorrow a τ_p' β τ_f c')
  have hsubq : ∀ Λ', c_q.loanSet ⊆ Λ' → Subtype D Δ (Env.hctx Γ Ω)
      (Value.alphaAt (Env.hctx Γ Ω) ∅ root Q) Λ' c_q c_q' := fun Λ' hΛ' =>
    Subtype.write_spine hD R hR (fun h => absurd h Bool.false_ne_true) hwfcq' hru hwR hΛ'
      fun Λ'' hΛ'' => hch.subtype hD Λ'' ((Read.loanSet_subset hru).trans (hΛ'.trans hΛ''))
  have hwfcq'' : c_q'.WellFormed D Δ (Env.hctx Γ Ω) (Value.alphaAt (Env.hctx Γ Ω) ∅ root Q) :=
    hwR.wellFormed_strict hwfcq' (hwfcq'.subtype (hHL := hHLcq) hD (hsubq _ subset_rfl))
      hch.wf.2
  have halq : (Value.activatedResBorrow a_q τ_pq β_q τ_fq c_q).AllValidLifetimes (Env.hctx Γ Ω) :=
    (hwf.allLive_read_hctx (EnvRead.base (π := ⟨i, []⟩) hl (.base rfl rfl))).read hrK
  obtain ⟨out, hwK⟩ := read_write_exists hrK (.activatedResBorrow a_q τ_pq β_q τ_fq c_q')
  exact ⟨_, i, x, root, out, Q, _, _, _, C, hX c' c_q' hwP hwR, hget, hQ, hrK, hwK,
    .arbStep .refl halq.2.2.2.1 hwfq hR hru hch hwR ⟨hbwq, hwfcq'', hreq c' c_q' hwP hwR⟩,
    by simp [Value.toBC], rfl, hcur⟩

end BorrowCheck.LLBCA

end
