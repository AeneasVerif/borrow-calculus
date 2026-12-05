module

public import BorrowCheck.LLBCA.Proofs.Sim.Reorg.FoldPassDrFold585
public import BorrowCheck.LLBCA.Proofs.Sim.Reorg.FoldPassR4b589
public import BorrowCheck.LLBCA.Proofs.Sim.Reorg.FoldPassCur326

/-!
# The fold pass's DR-RUN endgame, round E1: R4b-ARL, DR-RUN-J, zero-level wraps (round m593B)

`reports/bc3-wB-m593.md`; plan `reports/bc3-wI-m592.md` (investigator m592I, round E1).

* **R4b-ARL** (`Env.StaleALeft_m583`'s R4b: the stale node `u` an activated reserved loan reached
  from the judged node `N` along a box-free `SLPathFP` path). The index-freeness callback of
  `Env.actWrapIdxCore_m477A` is VACUOUS for an ARL whose loan lifetime `β = some b` is LIVE (its BC
  view `resLoan … (some b) τ_f` is forgettable outside an indirection at no index,
  `BC.resLoan_not_forg_out_m515I`): `M592I.arlIF`, `Env.r4bArlLive_m592I` (ported from m592I's
  kernel-checked scratch `w4/.../Tests/M592IArlScratch.lean`). `β = some b` with `b` dead is
  excluded by validity (`LftValid β`). Left: `β = none`, which IS reachable at the rule level
  (ReorgEnd-ActivatedReservedLoan rewrites `β` to `Γ.endLft β`): `fold_pass_r4bJ_m593B`.
* **DR-RUN-J** (`Env.DrChainJ_m593B`): a run of re-choices from the top container down, every level
  re-chosen by a supertype at EVERY index (an activated node at its component — kind 15 / kind 9,
  `fold_pass_drStepA_m576A` / `fold_pass_drStepF_m576A`; an unanchored fold at one covariant
  non-call header argument — RELAX-DEAD, `fold_pass_drRelaxA_m585` / `fold_pass_drRelaxF_m585`),
  each re-checked SEMANTICALLY by the level above (or the top container), ending in the `⊥`-wrap of
  ANY node `Z` below the last level, re-checked by the last re-chosen level (an activated (R)
  candidate, `fold_pass_actCandR_m481A`; a fold-field X6 wrap, `fold_pass_curBotWrap_m326A`). The
  judged target `tJ` of m592I's design (`⊥ τ_b`, a dead mutable borrow) and the leaf-generic BC
  layer (`ReplX.subAny`, `CongrX.replace2`) are what PROVES these premises at a state (crate R5-INV:
  one ACT level, `Z` = the hiding fold); the chain itself records only what the pass steps read, so
  it also covers the extension shapes whose premises are proved otherwise (multi-hop, call
  parameters, activation between levels, wraps through `RL(true)`).
* **Zero levels** (O7, J at `V`, J above `V`): an (R) candidate of an activated node on the path
  (`Env.ActCandROn_m593B`) or a fold-field X6 wrap (`Env.FoldCurBotWrap_m326A`) — crate O7-RES: the
  `⊥`-wrap of the stale ARB in the good container's content.

* The judged-above-`V` dispatch (m593B's `fold_pass_jAboveA_m593B`, `SLPathFP` segments, activated
  containers only) was superseded in round m596B by `Reorg/FoldPassJAbove596.lean` (RES-DESC-F
  through reservations, both containers, the struct `V` a NUNFOLD candidate) and removed here.

Every producer ends in `∃ Ω_n, FoldPassStep ∧ rlTrueCount = ∧ openMbCount <`.

Proof-only; no rule, invariant or top-level statement changed.
-/

@[expose] public section

namespace BorrowCheck.LLBCA
open BorrowCheck

/-! ### R4b-ARL: the live-loan ARL is a candidate (m592I, ported) -/

/-- **The vacuous index-freeness callback for a live-loan ARL** (investigator m592I): the BC view
    `resLoan … (some b) τ_f` of an activated reserved loan whose loan lifetime `b` is live is
    forgettable outside an indirection at no index (`BC.resLoan_not_forg_out_m515I`). -/
theorem M592I.arlIF {D : BC.DeclCtx} {Δ : TyVarCtx} {Γh : BC.LftCtx} (hD : D.WellFormed)
    {α : Option Lifetime} {τp τc τf : BC.Ty} {b : Lifetime} {v : Value} (hb : BC.LftLive Γh b) :
    (Value.activatedResLoan α τp τc (some b) τf v).toBC.WellFormed D Δ.toBC → ∀ Α'' : BC.LftSet,
      BC.Forgettable D Δ.toBC Γh Α'' false (Value.activatedResLoan α τp τc (some b) τf v).toBC →
      ∀ Α : BC.LftSet,
        BC.Forgettable D Δ.toBC Γh Α false (Value.activatedResLoan α τp τc (some b) τf v).toBC := by
  intro hw Α'' hf
  simp only [Value.toBC, BC.LftVar.monadLift_eq_ofOpt] at hw hf
  exact (BC.resLoan_not_forg_out_m515I hD hw (BC.LftLive.not_dead_m518B hb) hf).elim

variable {D : BC.DeclCtx} {Δ : TyVarCtx}

/-- **R4b's ARL with a live loan lifetime** (investigator m592I; m589A's leftover with
    `β = some b`, `b` live): the `⊥`-wrap of the ARL is an (R) candidate — m589A's ARB branch of
    `Env.r4bCandR_m589A` with the callback `M592I.arlIF`. -/
theorem Env.r4bArlLive_m592I {Γ : BC.LftCtx} {Ω : Env} (hwf : Env.WellFormedAndLive D Δ Γ Ω)
    (hhw : Env.HiddenWf Γ Ω) {i : Nat} {x : String} {root : Value} {Q R₁ R₂ U : PathElems}
    {u c N : Value} {τ_s : BC.Ty} {P₁ P₂ : BC.PathElems} {t : BC.Ty} {Α' : BC.LftSet}
    {α : Option Lifetime} {τp τc τf : BC.Ty} {b : Lifetime} {v : Value}
    (hget : Ω.bindings[i]? = some (.named x, root)) (hQ : root.FoldedSpineAlong Q)
    (hrK : Read root Q u) (hs : u.actStored = some τ_s) (hc : u.childAt .loan = some c)
    (hs₁ : c.SLPathFP R₁ P₁) (hrN : Read c R₁ N) (hs₂ : N.SLPathFP R₂ P₂)
    (hrX : Read N R₂ (.activatedResLoan α τp τc (some b) τf v))
    (hb : BC.LftLive (Env.hctx Γ Ω) b) (hd : BC.PathElem.deref ∉ P₂)
    (hj : BC.SubtypeTF.ArlPreJ D Δ.toBC (Env.hctx Γ Ω) Α' N.toBC t)
    (hsh : (∃ A, t = .bot A) ∨ ∃ β τ'_p τ'_c, t = .mutBorrow β τ'_p τ'_c ∨ t = .shrBorrow β τ'_p)
    (hreb : ∀ w' σ', BC.Ty.LoanReplaceFP c.toBC P₁ N.toBC w' σ' →
      BC.SubtypeTF D Δ.toBC (Env.hctx Γ Ω) Α' w' t →
      BC.SubtypeTF D Δ.toBC (Env.hctx Γ Ω) (Value.alphaAt (Env.hctx Γ Ω) ∅ root Q) σ' τ_s) :
    Env.ActHasCandRAt_m230I D Δ Γ Ω root Q u c ((R₁ ++ R₂) ++ U) := by
  have hD : D.WellFormed := hwf.declsWf
  have hmem : (BC.Binder.named x, root) ∈ Ω.bindings := List.mem_of_getElem? hget
  set Γh := Env.hctx Γ Ω
  have hwfu := Value.WellFormed.read_at_spine hrK (hwf.bindingsWf _ hmem) hQ
  have hwfc := Value.actStored_wellFormed hs hc hwfu
  have hfwf : c.toBC.WellFormed D Δ.toBC := (hwfc.weak hD).toBCWF
  have hwN : N.toBC.WellFormed D Δ.toBC := (hs₁.read_toBC hrN).wellFormed hfwf
  obtain ⟨hfN, hJ⟩ : BC.Forgettable D Δ.toBC Γh Α' false N.toBC ∧
      ∀ N', N'.WellFormed D Δ.toBC → BC.Forgettable D Δ.toBC Γh Α' false N' →
        BC.Compat D N.toBC N' → BC.SubtypeTF D Δ.toBC Γh Α' N' t := by
    rcases hj with ⟨A, rfl, hjb⟩ | ⟨ρ, τ', rfl, -⟩ | ⟨hdead, hfB, hcomp⟩
    · obtain ⟨hfBC, hcA, hwA⟩ := BC.SubtypeTF.bot_premises hD hwN hjb
      exact ⟨hfBC, fun N' _ hf' hc' => .bot rfl rfl hf' (hcA.trans hc') hwA⟩
    · exfalso
      rcases hsh with ⟨A, hA⟩ | ⟨β', τ'_p, τ'_c, hb' | hb'⟩
      · cases hA
      · cases hb'
      · cases hb'
    · exact ⟨hfB, fun N' _ hf' hc' =>
        BC.SubtypeTF.drLeaf_m410I (hcomp.wf_fwd hD hwN) hdead hcomp N' hf' hc'⟩
  obtain ⟨c', hcand⟩ := Env.actWrapIdxCore_m477A hwf hhw hget hQ hrK hs hc hs₁ hrN hs₂ hrX hd
    (M592I.arlIF hD hb) hfN hJ hreb
  exact ⟨R₁ ++ R₂, U, τ_s, _, _, c', by simp, hs, hcand⟩

/-- **R4b, with the live-loan ARL closed** (round m593B; `fold_pass_r4b_m589A` followed by
    `Env.r4bArlLive_m592I`): at the data of the R4b exit of `fold_pass_staleA_m583`, WRAP-BOX, the
    `⊥`-wrap of an ARB `u`, or the `⊥`-wrap of an ARL `u` with a LIVE loan lifetime is a pass step
    with `rl =`, `mb ↓`. An ARL with `β = some b`, `b` dead, is excluded by validity
    (`Value.AllValidLifetimes`: `LftValid β`). Left: `u` an ARL with `β = none` reached along a
    box-free path. -/
theorem fold_pass_r4bJ_m593B {Γ₀ : BC.LftCtx} {A : Lifetime → Prop} {Ω : Env}
    (hinv : Env.SimInvariant D Δ Γ₀ [] Ω) (hdvp : Env.DeadVisiblePinnedP A Ω) {π_b : Path}
    {x : String} {root : Value} {ℓ : LoanId} {α₀ : Lifetime} {α : Option Lifetime}
    {τ_p_0 τ_p : BC.Ty} {w : Value}
    (hcur : π_b.pos < Ω.curFrame.bindings.length)
    (hget : Ω.bindings[π_b.pos]? = some (.named x, root))
    (hrr : Read root π_b.projs (.mutBorrow ℓ α₀ α τ_p_0 τ_p w)) (hpa : root.PinAlong π_b.projs)
    {Q' R₁ R₂ S : PathElems} {u' c' N u : Value} {τ_s' τ_s : BC.Ty} {P₁ P₂ : BC.PathElems}
    {t : BC.Ty} {Β : BC.LftSet}
    (hπ : π_b.projs = Q' ++ .loan :: ((R₁ ++ R₂) ++ .loan :: S))
    (hQ' : root.FoldedSpineAlong Q') (hrK' : Read root Q' u') (hs' : u'.actStored = some τ_s')
    (hc' : u'.childAt .loan = some c') (hs₁ : c'.SLPathFP R₁ P₁) (hrN : Read c' R₁ N)
    (hs₂ : N.SLPathFP R₂ P₂) (hrX : Read N R₂ u) (hs : u.actStored = some τ_s)
    (hj : BC.SubtypeTF.ArlPreJ D Δ.toBC (Env.hctx Γ₀ Ω) Β N.toBC t)
    (hsh : (∃ A, t = .bot A) ∨ ∃ β τ'_p τ'_c, t = .mutBorrow β τ'_p τ'_c ∨ t = .shrBorrow β τ'_p)
    (hrb : ∀ w' σ', BC.Ty.LoanReplaceFP c'.toBC P₁ N.toBC w' σ' →
      BC.SubtypeTF D Δ.toBC (Env.hctx Γ₀ Ω) Β w' t →
      BC.SubtypeTF D Δ.toBC (Env.hctx Γ₀ Ω) (Value.alphaAt (Env.hctx Γ₀ Ω) ∅ root Q') σ' τ_s')
    (hno : ¬ ∃ (Rm R₃ : PathElems) (Pm : BC.PathElems) (ℓc : LoanId) (αc₀ : Lifetime)
      (αc : Option Lifetime) (τc_0 τc : BC.Ty) (wc : Value),
      R₂ ++ .loan :: S = Rm ++ R₃ ∧ N.SLPathFP Rm Pm ∧ Read N Rm (.mutBorrow ℓc αc₀ αc τc_0 τc wc)) :
    (∃ Ω', Env.FoldPassStep D Δ Γ₀ A Ω Ω' ∧ Ω'.rlTrueCount = Ω.rlTrueCount ∧
      Ω'.openMbCount < Ω.openMbCount) ∨
      ((∃ (α : Option Lifetime) (τp τc τf : BC.Ty) (v : Value),
        u = .activatedResLoan α τp τc none τf v) ∧ BC.PathElem.deref ∉ P₂) := by
  rcases fold_pass_r4b_m589A hinv hdvp hcur hget hrr hpa hπ hQ' hrK' hs' hc' hs₁ hrN hs₂ hrX hs hj
      hsh hrb hno with hstep | ⟨⟨αu, τpu, τcu, β, τfu, vu, rfl⟩, hd⟩
  · exact .inl hstep
  cases β with
  | none => exact .inr ⟨⟨αu, τpu, τcu, τfu, vu, rfl⟩, hd⟩
  | some b =>
      have hcons : Env.consAnonList [] Ω = Ω := by simp [Env.consAnonList]
      have hwf : Env.WellFormedAndLive D Δ Γ₀ Ω := hcons ▸ hinv.core.wellFormedAndLive
      have hhw : Env.HiddenWf Γ₀ Ω := hcons ▸ hinv.hiddenWf
      have hl : Ω.lookup π_b.pos = some root := by simp [Env.lookup, hget]
      have hrAll : Read root (Q' ++ .loan :: (R₁ ++ R₂))
          (.activatedResLoan αu τpu τcu (some b) τfu vu) :=
        hrK'.append (Read.cons_iff.mpr ⟨c', hc', hrN.append hrX⟩)
      have hval : (Value.activatedResLoan αu τpu τcu (some b) τfu vu).AllValidLifetimes
          (Env.hctx Γ₀ Ω) :=
        (hwf.allLive_read_hctx (EnvRead.base (π := ⟨π_b.pos, []⟩) hl (.base rfl rfl))).read hrAll
      obtain ⟨-, hβv, -⟩ := hval
      have hb : BC.LftLive (Env.hctx Γ₀ Ω) b := by
        rcases hβv with hβ | hβ
        · cases hβ
        · exact hβ
      have hcand := Env.r4bArlLive_m592I (U := .loan :: S) hwf hhw hget hQ' hrK' hs' hc' hs₁ hrN
        hs₂ hrX hb hd hj hsh hrb
      exact .inl (fold_pass_actCandR_m481A hinv hdvp hcur hget hrr hpa hπ hrK' hc' hcand)

/-! ### Zero levels: an (R) candidate on the path -/

/-- Proof-only (round m593B): **an activated (R) `⊥`-wrap candidate somewhere on the subject's
    path** — an activated node `u` read at `Q` on `π_b`, and an (R) candidate
    (`Env.ActHasCandRAt_m230I`) at a prefix of the rest of the path in its content. -/
def Env.ActCandROn_m593B (D : BC.DeclCtx) (Δ : TyVarCtx) (Γh : BC.LftCtx) (Ω : Env)
    (root : Value) (π_b : Path) : Prop :=
  ∃ (Q P' : PathElems) (u c : Value), π_b.projs = Q ++ .loan :: P' ∧ Read root Q u ∧
    u.childAt .loan = some c ∧ Env.ActHasCandRAt_m230I D Δ Γh Ω root Q u c P'

/-- **An activated (R) candidate on the path is a pass step** (`fold_pass_actCandR_m481A`). -/
theorem fold_pass_actCandROn_m593B {Γ₀ : BC.LftCtx} {A : Lifetime → Prop} {Ω : Env}
    (hinv : Env.SimInvariant D Δ Γ₀ [] Ω) (hdvp : Env.DeadVisiblePinnedP A Ω) {π_b : Path}
    {x : String} {root : Value} {ℓ : LoanId} {α₀ : Lifetime} {α : Option Lifetime}
    {τ_p_0 τ_p : BC.Ty} {w : Value}
    (hcur : π_b.pos < Ω.curFrame.bindings.length)
    (hget : Ω.bindings[π_b.pos]? = some (.named x, root))
    (hrr : Read root π_b.projs (.mutBorrow ℓ α₀ α τ_p_0 τ_p w)) (hpa : root.PinAlong π_b.projs)
    (hC : Env.ActCandROn_m593B D Δ Γ₀ Ω root π_b) :
    ∃ Ω', Env.FoldPassStep D Δ Γ₀ A Ω Ω' ∧ Ω'.rlTrueCount = Ω.rlTrueCount ∧
      Ω'.openMbCount < Ω.openMbCount := by
  obtain ⟨Q, P', u, c, hπ, hrK, hc, hcand⟩ := hC
  exact fold_pass_actCandR_m481A hinv hdvp hcur hget hrr hpa hπ hrK hc hcand

/-- **A fold-field X6 `⊥`-wrap on the path is a pass step** (`fold_pass_curBotWrap_m326A`, in the
    shape of the other producers). -/
theorem fold_pass_curBotWrapS_m593B {Γ₀ : BC.LftCtx} {A : Lifetime → Prop} {Ω : Env}
    (hinv : Env.SimInvariant D Δ Γ₀ [] Ω) (hdvp : Env.DeadVisiblePinnedP A Ω) {π_b : Path}
    {x : String} {root : Value} {ℓ : LoanId} {α₀ : Lifetime} {α : Option Lifetime}
    {τ_p_0 τ_p : BC.Ty} {w : Value}
    (hget : Ω.bindings[π_b.pos]? = some (.named x, root))
    (hrr : Read root π_b.projs (.mutBorrow ℓ α₀ α τ_p_0 τ_p w)) (hpa : root.PinAlong π_b.projs)
    (hC : Env.FoldCurBotWrap_m326A D Δ Γ₀ Ω root π_b) :
    ∃ Ω', Env.FoldPassStep D Δ Γ₀ A Ω Ω' ∧ Ω'.rlTrueCount = Ω.rlTrueCount ∧
      Ω'.openMbCount < Ω.openMbCount := by
  obtain ⟨Ω', hstep, hlt, hrl, -⟩ := fold_pass_curBotWrap_m326A (A := A) hinv hdvp hget hrr hpa hC
  exact ⟨Ω', hstep, hrl, hlt⟩

/-! ### RELAX-DEAD of a fold level with any accepted header re-choice -/

/-- **ActNRAISE of a fold in activated content with any accepted header re-choice** (round m593B; the
    generalisation of `fold_pass_drRelaxA_m585` from one covariant argument to P-RELAX's whole header
    data `Env.RelaxHeaderData` — several arguments, lifetime arguments, any variance the data accepts):
    the unanchored fold `K = T<αs, τs>{vs}` at the loan spine `SX` of the content `cC` of the
    activated container `C` (read at `QK`), the subject strictly below `K`, is re-headed to
    `T<αs', τs'>`; the container re-checks (`hacc`). A pass step keeping both counts; the post-state
    as in `fold_pass_drRelaxA_m585`. -/
theorem fold_pass_drRelaxAG_m593B {Γ₀ : BC.LftCtx} {A : Lifetime → Prop} {Ω : Env}
    (hinv : Env.SimInvariant D Δ Γ₀ [] Ω) (hdvp : Env.DeadVisiblePinnedP A Ω) {π_b : Path}
    {x : String} {root Mv : Value}
    (hcur : π_b.pos < Ω.curFrame.bindings.length)
    (hget : Ω.bindings[π_b.pos]? = some (.named x, root))
    (hrr : Read root π_b.projs Mv) (hpa : root.PinAlong π_b.projs)
    {QK SX R : PathElems} {C cC : Value} {τC : BC.Ty} {T : String} {n : Nat}
    {αs αs' : List (Option Lifetime)} {θ : BC.Ty} {τs τs' : List BC.Ty} {vs : List Value}
    {ηs : List Lifetime} {φ : Bool}
    (hπ : π_b.projs = (QK ++ .loan :: SX) ++ R) (hR : R ≠ [])
    (hrK : Read root QK C) (hsK : C.actStored = some τC) (hcK : C.childAt .loan = some cC)
    (hS : cC.LoanSpineAlong false SX)
    (hrX : Read cC SX (.adt T n false (some (αs, θ)) τs vs ηs none φ))
    (hdata : ∀ T_d, D.HasTypeDecl T T_d → Env.RelaxHeaderData D Δ (Env.hctx Γ₀ Ω)
      (Value.alphaAt (Env.hctx Γ₀ Ω) (Value.alphaAt (Env.hctx Γ₀ Ω) ∅ root QK) cC SX)
      T T_d n αs αs' τs τs' ηs)
    (hαv : ∀ a ∈ αs', BC.LftValid (Env.hctx Γ₀ Ω) a)
    (hτv : ∀ v ∈ τs', v.ValidLifetimes (Env.hctx Γ₀ Ω))
    (hacc : ∀ cC', Write cC SX (.adt T n false (some (αs', θ)) τs' vs ηs none φ) cC' →
      BC.Subtype D Δ.toBC (Env.hctx Γ₀ Ω) (Value.alphaAt (Env.hctx Γ₀ Ω) ∅ root QK) cC'.toBC τC) :
    ∃ out, Env.FoldPassStep D Δ Γ₀ A Ω (Ω.update π_b.pos out) ∧
      (Ω.update π_b.pos out).rlTrueCount = Ω.rlTrueCount ∧
      (Ω.update π_b.pos out).openMbCount = Ω.openMbCount ∧
      (Ω.update π_b.pos out).bindings[π_b.pos]? = some (.named x, out) ∧
      π_b.pos < (Ω.update π_b.pos out).curFrame.bindings.length ∧
      Read out π_b.projs Mv ∧ out.PinAlong π_b.projs ∧
      Read out (QK ++ .loan :: SX) (.adt T n false (some (αs', θ)) τs' vs ηs none φ) ∧
      Env.hctx Γ₀ (Ω.update π_b.pos out) = Env.hctx Γ₀ Ω ∧
      Value.alphaAt (Env.hctx Γ₀ Ω) ∅ out (QK ++ .loan :: SX) =
        Value.alphaAt (Env.hctx Γ₀ Ω) (Value.alphaAt (Env.hctx Γ₀ Ω) ∅ root QK) cC SX := by
  have hcons : Env.consAnonList [] Ω = Ω := by simp [Env.consAnonList]
  have hwf : Env.WellFormedAndLive D Δ Γ₀ Ω := hcons ▸ hinv.core.wellFormedAndLive
  have hmem : (BC.Binder.named x, root) ∈ Ω.bindings := List.mem_of_getElem? hget
  have hpa' : root.PinAlong ((QK ++ .loan :: SX) ++ R) := hπ ▸ hpa
  have hpN : root.PinAlong (QK ++ .loan :: SX) := Value.PinAlong.prefix hpa'
  have hpQ : root.PinAlong QK := Value.PinAlong.prefix (B := .loan :: SX) hpN
  have hQs : root.FoldedSpineAlong QK := Value.PinAlong.foldedSpine QK hpQ
  have hwfu := Value.WellFormed.read_at_spine hrK (hwf.bindingsWf _ hmem) hQs
  have hwfc := Value.actStored_wellFormed hsK hcK hwfu
  have hwfX := Value.WellFormed.read_at_spine hrX hwfc (Value.LoanSpineAlong.foldedSpine SX hS)
  obtain ⟨T_d, hT, -⟩ := hwfX
  obtain ⟨c', hwP⟩ := read_write_exists hrX (.adt T n false (some (αs', θ)) τs' vs ηs none φ)
  obtain ⟨out, hwK⟩ := read_write_exists hrK (C.actSet c')
  obtain ⟨hrAll, hwAll, -, -, -⟩ := Env.ActNormStep.readWrite hrK hwK hsK hcK hrX hwP
  have hstepR : Env.PassActRelax_m481A D Δ Γ₀ π_b.pos Ω (Ω.update π_b.pos out) :=
    ⟨x, root, out, QK, C, cC, c', τC, SX, T, n, αs, αs', θ, τs, τs', vs, ηs, φ, T_d, hget,
      hQs, hrK, hwK, hsK, hcK, hwfu, hS, hrX, hwP, hT, hdata T_d hT, hαv, hτv, hacc c' hwP, hcur,
      rfl⟩
  obtain ⟨hstep', hrl, hmb⟩ := fold_pass_actRelax_m481A (A := A) hinv hdvp hstepR
  have hget₁ : (Ω.update π_b.pos out).bindings[π_b.pos]? = some (.named x, out) := by
    rw [Env.bindings_update Ω π_b.pos out hget]
    exact List.getElem?_set_self (List.getElem?_eq_some_iff.mp hget).1
  have hK₁ : Env.hctx Γ₀ (Ω.update π_b.pos out) = Env.hctx Γ₀ Ω :=
    Env.hctx_congr (fun z => by rw [hstep'.2.2.2.2.1]) hstep'.2.2.2.2.2.1
  have hch : ∀ e, (Value.adt T n false (some (αs', θ)) τs' vs ηs none φ).childAt e =
      (Value.adt T n false (some (αs, θ)) τs vs ηs none φ).childAt e := fun e => by
    cases e with
    | deref | loan | bot | var | cycle | field | ifThenElse => rfl
  have hpch : ∀ e, (Value.adt T n false (some (αs', θ)) τs' vs ηs none φ).pinChildAt e =
      (Value.adt T n false (some (αs, θ)) τs vs ηs none φ).pinChildAt e := fun e => by
    cases e with
    | deref | loan | bot | var | cycle | field | ifThenElse => rfl
  have hpK : (Value.adt T n false (some (αs, θ)) τs vs ηs none φ).PinAlong R := hpa'.append_left hrAll
  have hpK' : (Value.adt T n false (some (αs', θ)) τs' vs ηs none φ).PinAlong R := by
    cases R with
    | nil => trivial
    | cons e T' =>
        obtain ⟨d, hd, hdp⟩ := Value.pinAlong_cons.mp hpK
        exact Value.pinAlong_cons.mpr ⟨d, (hpch e).trans hd, hdp⟩
  refine ⟨out, hstep', hrl, hmb, hget₁, ?_, ?_, ?_, hwAll.readback, hK₁,
    Value.alphaAt_actWrite_m571A hwK hsK hwP⟩
  · rw [Env.curFrame_bindings_length_update]
    exact hcur
  · rw [hπ]
    exact (Write.read_below_iff_m335A hrAll hwAll hch hR).mpr (hπ ▸ hrr)
  · rw [hπ]
    exact Value.PinAlong.append_read hpK' (Write.pinAlong hwAll hpN) hwAll.readback

/-- **P-RELAX at depth of a fold in a fold field with any accepted header re-choice** (round m593B;
    the generalisation of `fold_pass_drRelaxF_m585` to P-RELAX's whole header data): the
    unanchored fold `K = T<αs, τs>{vs}` at the loan spine `P` of the field `f₀` (`k₀`) of the
    unanchored fold read at `Q₀`, the subject strictly below `K`, is re-headed to `T<αs', τs'>`;
    the field re-checks (`hacc`). A pass step keeping both counts. -/
theorem fold_pass_drRelaxFG_m593B {Γ₀ : BC.LftCtx} {A : Lifetime → Prop} {Ω : Env}
    (hinv : Env.SimInvariant D Δ Γ₀ [] Ω) (hdvp : Env.DeadVisiblePinnedP A Ω) {π_b : Path}
    {x : String} {root Mv : Value}
    (hcur : π_b.pos < Ω.curFrame.bindings.length)
    (hget : Ω.bindings[π_b.pos]? = some (.named x, root))
    (hrr : Read root π_b.projs Mv) (hpa : root.PinAlong π_b.projs)
    {Q₀ P R : PathElems} {T₀ : String} {n₀ : Nat} {αs₀ : List (Option Lifetime)} {θ₀ : BC.Ty}
    {τs₀ : List BC.Ty} {vs₀ : List Value} {ηs₀ : List Lifetime} {φ₀ : Bool} {k₀ : Nat}
    {f₀ : Value} {T : String} {n : Nat} {αs αs' : List (Option Lifetime)} {θ : BC.Ty}
    {τs τs' : List BC.Ty} {vs : List Value} {ηs : List Lifetime} {φ : Bool}
    (hπ : π_b.projs = (Q₀ ++ .field k₀ :: P) ++ R) (hR : R ≠ [])
    (hrK₀ : Read root Q₀ (.adt T₀ n₀ false (some (αs₀, θ₀)) τs₀ vs₀ ηs₀ none φ₀))
    (hf₀ : vs₀[k₀]? = some f₀) (hP : f₀.LoanSpineAlong false P)
    (hrX : Read f₀ P (.adt T n false (some (αs, θ)) τs vs ηs none φ))
    (hdata : ∀ T_d, D.HasTypeDecl T T_d → Env.RelaxHeaderData D Δ (Env.hctx Γ₀ Ω)
      (Value.alphaAt (Env.hctx Γ₀ Ω) (Value.alphaAt (Env.hctx Γ₀ Ω) ∅ root Q₀) f₀ P)
      T T_d n αs αs' τs τs' ηs)
    (hαv : ∀ a ∈ αs', BC.LftValid (Env.hctx Γ₀ Ω) a)
    (hτv : ∀ v ∈ τs', v.ValidLifetimes (Env.hctx Γ₀ Ω))
    (hacc : ∀ f', Write f₀ P (.adt T n false (some (αs', θ)) τs' vs ηs none φ) f' →
      ∀ T_d₀, D.HasTypeDecl T₀ T_d₀ →
        ∀ (hk' : k₀ < (T_d₀.fieldTypesExists n₀ αs₀ τs₀ (ηs₀.map some)).length),
          BC.Subtype D Δ.toBC (Env.hctx Γ₀ Ω) (Value.alphaAt (Env.hctx Γ₀ Ω) ∅ root Q₀) f'.toBC
            (T_d₀.fieldTypesExists n₀ αs₀ τs₀ (ηs₀.map some))[k₀]) :
    ∃ out, Env.FoldPassStep D Δ Γ₀ A Ω (Ω.update π_b.pos out) ∧
      (Ω.update π_b.pos out).rlTrueCount = Ω.rlTrueCount ∧
      (Ω.update π_b.pos out).openMbCount = Ω.openMbCount ∧
      (Ω.update π_b.pos out).bindings[π_b.pos]? = some (.named x, out) ∧
      π_b.pos < (Ω.update π_b.pos out).curFrame.bindings.length ∧
      Read out π_b.projs Mv ∧ out.PinAlong π_b.projs ∧
      Read out (Q₀ ++ .field k₀ :: P) (.adt T n false (some (αs', θ)) τs' vs ηs none φ) ∧
      Env.hctx Γ₀ (Ω.update π_b.pos out) = Env.hctx Γ₀ Ω ∧
      Value.alphaAt (Env.hctx Γ₀ Ω) ∅ out (Q₀ ++ .field k₀ :: P) =
        Value.alphaAt (Env.hctx Γ₀ Ω) (Value.alphaAt (Env.hctx Γ₀ Ω) ∅ root Q₀) f₀ P := by
  obtain ⟨hk₀, rfl⟩ := List.getElem?_eq_some_iff.mp hf₀
  have hcons : Env.consAnonList [] Ω = Ω := by simp [Env.consAnonList]
  have hwf : Env.WellFormedAndLive D Δ Γ₀ Ω := hcons ▸ hinv.core.wellFormedAndLive
  have hD : D.WellFormed := hwf.declsWf
  have hmem : (BC.Binder.named x, root) ∈ Ω.bindings := List.mem_of_getElem? hget
  have hwfR := hwf.bindingsWf _ hmem
  have hpa' : root.PinAlong ((Q₀ ++ .field k₀ :: P) ++ R) := hπ ▸ hpa
  have hpN : root.PinAlong (Q₀ ++ .field k₀ :: P) := Value.PinAlong.prefix hpa'
  have hpQ : root.PinAlong Q₀ := Value.PinAlong.prefix (B := .field k₀ :: P) hpN
  have hspK₀ : root.FoldedSpineAlong Q₀ := Value.PinAlong.foldedSpine Q₀ hpQ
  have hrK : Read root (Q₀ ++ .field k₀ :: P) (.adt T n false (some (αs, θ)) τs vs ηs none φ) :=
    hrK₀.append (.fieldAdt rfl (List.getElem?_eq_getElem hk₀) rfl hrX)
  have hspK : root.FoldedSpineAlong (Q₀ ++ .field k₀ :: P) := Value.PinAlong.foldedSpine _ hpN
  have hwfK₀ := Value.WellFormed.read_at_spine hrK₀ hwfR hspK₀
  have hwfK := Value.WellFormed.read_at_spine hrK hwfR hspK
  set Γh := Env.hctx Γ₀ Ω with hΓh
  have hwfK' : (Value.adt T n false (some (αs, θ)) τs vs ηs none φ).WellFormed D Δ Γh
      (Value.alphaAt Γh (Value.alphaAt Γh ∅ root Q₀) vs₀[k₀] P) := by
    rw [Value.alphaAt_append hrK₀] at hwfK
    simpa only [Value.alphaAt, List.getElem?_eq_getElem hk₀] using hwfK
  have hwfK₂ := hwfK'
  obtain ⟨T_d, hT, -⟩ := hwfK₂
  have hkill : Γh.killOpt none = Γh := BC.LftCtx.kill_eq_of_dead (.emptyDead rfl)
  obtain ⟨f₀', hwP⟩ := read_write_exists hrX
    (.adt T n false (some (αs', θ)) τs' vs ηs none φ)
  obtain ⟨out, hwK⟩ := read_write_exists hrK₀
    (.adt T₀ n₀ false (some (αs₀, θ₀)) τs₀ (vs₀.set k₀ f₀') ηs₀ none φ₀)
  have hwAll : Write root (Q₀ ++ .field k₀ :: P)
      (.adt T n false (some (αs', θ)) τs' vs ηs none φ) out :=
    Write.append hrK₀ (.fieldAdt rfl (List.getElem?_eq_getElem hk₀) rfl rfl hwP) hwK
  have hrelax : Env.RelaxStepAtDepthF D Δ Γ₀ π_b.pos Ω (Ω.update π_b.pos out) := by
    refine ⟨x, root, out, Q₀, T₀, n₀, αs₀, θ₀, τs₀, vs₀, ηs₀, none, φ₀, k₀, hk₀, P, T, n, αs, αs',
      θ, τs, τs', vs, ηs, φ, T_d, f₀', hget, hspK₀, hrK₀, hwK, hwfK₀,
      hP, hrX, hwP, hT, hdata T_d hT, hαv, hτv,
      fun h => absurd h (Nat.not_le.mpr hcur), hwfK', ?_, rfl⟩
    intro T_d' hT' hk'
    rw [hkill]
    exact hacc f₀' hwP T_d' hT' hk'
  obtain ⟨hstep', hmb⟩ := fold_pass_leaf (A := A) hinv hdvp (hrelax.toLeaf hD) hcur
  have hrl := hrelax.rlTrueCount_eq
  have hget₁ : (Ω.update π_b.pos out).bindings[π_b.pos]? = some (.named x, out) := by
    rw [Env.bindings_update Ω π_b.pos out hget]
    exact List.getElem?_set_self (List.getElem?_eq_some_iff.mp hget).1
  have hK₁ : Env.hctx Γ₀ (Ω.update π_b.pos out) = Env.hctx Γ₀ Ω :=
    Env.hctx_congr (fun z => by rw [hstep'.2.2.2.2.1]) hstep'.2.2.2.2.2.1
  have hch : ∀ e, (Value.adt T n false (some (αs', θ)) τs' vs ηs none φ).childAt e =
      (Value.adt T n false (some (αs, θ)) τs vs ηs none φ).childAt e := fun e => by
    cases e with
    | deref | loan | bot | var | cycle | field | ifThenElse => rfl
  have hpch : ∀ e, (Value.adt T n false (some (αs', θ)) τs' vs ηs none φ).pinChildAt e =
      (Value.adt T n false (some (αs, θ)) τs vs ηs none φ).pinChildAt e := fun e => by
    cases e with
    | deref | loan | bot | var | cycle | field | ifThenElse => rfl
  have hpK : (Value.adt T n false (some (αs, θ)) τs vs ηs none φ).PinAlong R :=
    hpa'.append_left hrK
  have hpK' : (Value.adt T n false (some (αs', θ)) τs' vs ηs none φ).PinAlong R := by
    cases R with
    | nil => trivial
    | cons e T' =>
        obtain ⟨d, hd, hdp⟩ := Value.pinAlong_cons.mp hpK
        exact Value.pinAlong_cons.mpr ⟨d, (hpch e).trans hd, hdp⟩
  have hidx : Value.alphaAt Γh ∅ out (Q₀ ++ .field k₀ :: P) =
      Value.alphaAt Γh (Value.alphaAt Γh ∅ root Q₀) vs₀[k₀] P := by
    rw [Value.alphaAt_write_self hwAll, Value.alphaAt_append hrK₀]
    simp only [Value.alphaAt, List.getElem?_eq_getElem hk₀]
  refine ⟨out, hstep', hrl, hmb, hget₁, ?_, ?_, ?_, hwAll.readback, hK₁, hidx⟩
  · rw [Env.curFrame_bindings_length_update]
    exact hcur
  · rw [hπ]
    exact (Write.read_below_iff_m335A hrK hwAll hch hR).mpr (hπ ▸ hrr)
  · rw [hπ]
    exact Value.PinAlong.append_read hpK' (Write.pinAlong hwAll hpN) hwAll.readback

/-! ### DR-RUN-J: the chain -/

/-- Proof-only (round m593B; m592I's DR-RUN-J, cp. 3.2): **a run of re-choices ending in a
    `⊥`-wrap**, below a node `V` (index `Ι`, state-free), re-chosen to `V'`, the violator at `PV`
    below `V`. Every level is re-chosen by a supertype at EVERY index and is re-checked
    SEMANTICALLY by the (re-chosen) level above — the container's re-check of the top level is the
    datum's (`Env.DrRunDJA_m593B` / `Env.DrRunDJF_m593B`):
    * ACT (an activated reserved borrow / loan `X`, content `cX`): its component re-chosen to `τ'`
      (`∀ Α, comp ≤ τ'`, well formed, compatible, valid; `X' = X.setComp_m571A τ'`, stored type
      `σ'`):
      - `actLeaf`: the `⊥`-wrap of the node `Z` at the loan spine `PX` of `cX` (the violator at or
        below it) is re-checked by `σ'`, `Z` forgettable at its own index (an (R) candidate of
        `X'`);
      - `actNode`: the next level `Y` at the loan spine `SY` of `cX`, its re-choice `Y'` re-checked
        by `σ'`;
    * FOLD (an unanchored fold `K = T<αs, τs>{vs}`): its header re-chosen to `T<αs', τs'>` with
      P-RELAX's header data at the fold's index (`Env.RelaxHeaderData`: RELAX-DEAD at one
      covariant argument, several arguments, lifetime arguments), the new header valid:
      - `foldLeaf`: the `⊥`-wrap of `Z` at the loan spine `W` of the field `k` is re-checked by the
        RE-HEADED field type, `Z` forgettable at its own index (an X6 wrap of `K'`);
      - `foldNode`: the next level `Y` at the loan spine `P` of the field `k`, its re-choice `Y'`
        accepted by the re-headed field type. -/
inductive Env.DrChainJ_m593B (D : BC.DeclCtx) (Δ : TyVarCtx) (Γh : BC.LftCtx) :
    BC.LftSet → Value → Value → PathElems → Prop
  | actLeaf {Ι : BC.LftSet} {X cX Z : Value} {σX σ' τ' τ_b : BC.Ty} {PX R : PathElems} :
      X.actStored = some σX → X.childAt .loan = some cX →
      (∀ Α, BC.SubtypeTF D Δ.toBC Γh Α X.comp_m571A τ') → τ'.WellFormed D Δ.toBC →
      BC.Compat D X.comp_m571A τ' → τ'.ValidLifetimes Γh →
      (X.setComp_m571A τ').actStored = some σ' →
      cX.LoanSpineAlong false PX → Read cX PX Z →
      Forgettable D Δ Γh (Value.alphaAt Γh Ι cX PX) false Z → CompatType D Z τ_b →
      τ_b.WellFormed D Δ.toBC →
      (∀ c', Write cX PX (.bot (some Z) τ_b) c' → BC.Subtype D Δ.toBC Γh Ι c'.toBC σ') →
      Env.DrChainJ_m593B D Δ Γh Ι X (X.setComp_m571A τ') (.loan :: (PX ++ R))
  | actNode {Ι : BC.LftSet} {X cX Y Y' : Value} {σX σ' τ' : BC.Ty} {SY PY : PathElems} :
      X.actStored = some σX → X.childAt .loan = some cX →
      (∀ Α, BC.SubtypeTF D Δ.toBC Γh Α X.comp_m571A τ') → τ'.WellFormed D Δ.toBC →
      BC.Compat D X.comp_m571A τ' → τ'.ValidLifetimes Γh →
      (X.setComp_m571A τ').actStored = some σ' →
      cX.LoanSpineAlong false SY → Read cX SY Y →
      (∀ c', Write cX SY Y' c' → BC.Subtype D Δ.toBC Γh Ι c'.toBC σ') →
      Env.DrChainJ_m593B D Δ Γh (Value.alphaAt Γh Ι cX SY) Y Y' PY →
      Env.DrChainJ_m593B D Δ Γh Ι X (X.setComp_m571A τ') (.loan :: (SY ++ PY))
  | foldLeaf {Ι : BC.LftSet} {T : String} {n : Nat} {αs αs' : List (Option Lifetime)}
      {θ : BC.Ty} {τs τs' : List BC.Ty} {vs : List Value} {ηs : List Lifetime} {φ : Bool} {k : Nat}
      {τ_b : BC.Ty} {f Z : Value} {W R : PathElems} :
      (∀ T_d, D.HasTypeDecl T T_d → Env.RelaxHeaderData D Δ Γh Ι T T_d n αs αs' τs τs' ηs) →
      (∀ a ∈ αs', BC.LftValid Γh a) → (∀ v ∈ τs', v.ValidLifetimes Γh) →
      vs[k]? = some f → f.LoanSpineAlong false W → Read f W Z →
      Forgettable D Δ Γh (Value.alphaAt Γh Ι f W) false Z → CompatType D Z τ_b →
      τ_b.WellFormed D Δ.toBC →
      (∀ f', Write f W (.bot (some Z) τ_b) f' → ∀ T_d, D.HasTypeDecl T T_d →
        ∀ (hk' : k < (T_d.fieldTypesExists n αs' τs' (ηs.map some)).length),
          BC.Subtype D Δ.toBC Γh Ι f'.toBC
            (T_d.fieldTypesExists n αs' τs' (ηs.map some))[k]) →
      Env.DrChainJ_m593B D Δ Γh Ι (.adt T n false (some (αs, θ)) τs vs ηs none φ)
        (.adt T n false (some (αs', θ)) τs' vs ηs none φ) (.field k :: (W ++ R))
  | foldNode {Ι : BC.LftSet} {T : String} {n : Nat} {αs αs' : List (Option Lifetime)}
      {θ : BC.Ty} {τs τs' : List BC.Ty} {vs : List Value} {ηs : List Lifetime} {φ : Bool} {k : Nat}
      {f Y Y' : Value} {P PY : PathElems} :
      (∀ T_d, D.HasTypeDecl T T_d → Env.RelaxHeaderData D Δ Γh Ι T T_d n αs αs' τs τs' ηs) →
      (∀ a ∈ αs', BC.LftValid Γh a) → (∀ v ∈ τs', v.ValidLifetimes Γh) →
      vs[k]? = some f → f.LoanSpineAlong false P → Read f P Y →
      (∀ f', Write f P Y' f' → ∀ T_d, D.HasTypeDecl T T_d →
        ∀ (hk' : k < (T_d.fieldTypesExists n αs' τs' (ηs.map some)).length),
          BC.Subtype D Δ.toBC Γh Ι f'.toBC
            (T_d.fieldTypesExists n αs' τs' (ηs.map some))[k]) →
      Env.DrChainJ_m593B D Δ Γh (Value.alphaAt Γh Ι f P) Y Y' PY →
      Env.DrChainJ_m593B D Δ Γh Ι (.adt T n false (some (αs, θ)) τs vs ηs none φ)
        (.adt T n false (some (αs', θ)) τs' vs ηs none φ) (.field k :: (P ++ PY))

/-- **The re-choice of a DR-RUN-J level**: an ACT level (component re-chosen at every index) or a
    FOLD level (one covariant, non-call header argument raised at `∅`); the violator's path below it
    is not empty. -/
theorem Env.DrChainJ_m593B.level {Γh : BC.LftCtx} {Ι : BC.LftSet} {V V' : Value}
    {PV : PathElems} (h : Env.DrChainJ_m593B D Δ Γh Ι V V' PV) :
    PV ≠ [] ∧
    ((∃ (σX : BC.Ty) (cX : Value) (τ' : BC.Ty), V.actStored = some σX ∧
        V.childAt .loan = some cX ∧ (∀ Α, BC.SubtypeTF D Δ.toBC Γh Α V.comp_m571A τ') ∧
        τ'.WellFormed D Δ.toBC ∧ BC.Compat D V.comp_m571A τ' ∧ τ'.ValidLifetimes Γh ∧
        V' = V.setComp_m571A τ') ∨
      (∃ (T : String) (n : Nat) (αs αs' : List (Option Lifetime)) (θ : BC.Ty) (τs τs' : List BC.Ty)
          (vs : List Value) (ηs : List Lifetime) (φ : Bool),
        V = .adt T n false (some (αs, θ)) τs vs ηs none φ ∧
        V' = .adt T n false (some (αs', θ)) τs' vs ηs none φ ∧
        (∀ T_d, D.HasTypeDecl T T_d → Env.RelaxHeaderData D Δ Γh Ι T T_d n αs αs' τs τs' ηs) ∧
        (∀ a ∈ αs', BC.LftValid Γh a) ∧ (∀ v ∈ τs', v.ValidLifetimes Γh))) := by
  cases h with
  | actLeaf hs hc hsub hwf hcc hv =>
      exact ⟨List.cons_ne_nil _ _, .inl ⟨_, _, _, hs, hc, hsub, hwf, hcc, hv, rfl⟩⟩
  | actNode hs hc hsub hwf hcc hv =>
      exact ⟨List.cons_ne_nil _ _, .inl ⟨_, _, _, hs, hc, hsub, hwf, hcc, hv, rfl⟩⟩
  | foldLeaf hdata hαv hτv =>
      exact ⟨List.cons_ne_nil _ _, .inr ⟨_, _, _, _, _, _, _, _, _, _, rfl, rfl, hdata, hαv, hτv⟩⟩
  | foldNode hdata hαv hτv =>
      exact ⟨List.cons_ne_nil _ _, .inr ⟨_, _, _, _, _, _, _, _, _, _, rfl, rfl, hdata, hαv, hτv⟩⟩

/-! ### One DR-RUN-J level as a pass step -/

/-- **The re-choice of a DR-RUN-J level below an ACTIVATED container** (ACT:
    `fold_pass_drStepA_m576A`; FOLD: `fold_pass_drRelaxA_m585`): both counts kept; the post-state
    reads the re-chosen level. -/
theorem fold_pass_drChildAJ_m593B {Γ₀ : BC.LftCtx} {A : Lifetime → Prop} {Ω : Env}
    (hinv : Env.SimInvariant D Δ Γ₀ [] Ω) (hdvp : Env.DeadVisiblePinnedP A Ω) {π_b : Path}
    {x : String} {root Mv : Value}
    (hcur : π_b.pos < Ω.curFrame.bindings.length)
    (hget : Ω.bindings[π_b.pos]? = some (.named x, root))
    (hrr : Read root π_b.projs Mv) (hpa : root.PinAlong π_b.projs)
    {QC SV PV : PathElems} {C cC V V' : Value} {τC : BC.Ty} {Ι : BC.LftSet}
    (hch : Env.DrChainJ_m593B D Δ (Env.hctx Γ₀ Ω) Ι V V' PV)
    (hπ : π_b.projs = (QC ++ .loan :: SV) ++ PV)
    (hrC : Read root QC C) (hsC : C.actStored = some τC) (hcC : C.childAt .loan = some cC)
    (hS : cC.LoanSpineAlong false SV) (hrV : Read cC SV V)
    (hΙ : Value.alphaAt (Env.hctx Γ₀ Ω) (Value.alphaAt (Env.hctx Γ₀ Ω) ∅ root QC) cC SV = Ι)
    (hacc : ∀ cC', Write cC SV V' cC' →
      BC.Subtype D Δ.toBC (Env.hctx Γ₀ Ω) (Value.alphaAt (Env.hctx Γ₀ Ω) ∅ root QC) cC'.toBC τC) :
    ∃ out, Env.FoldPassStep D Δ Γ₀ A Ω (Ω.update π_b.pos out) ∧
      (Ω.update π_b.pos out).rlTrueCount = Ω.rlTrueCount ∧
      (Ω.update π_b.pos out).openMbCount = Ω.openMbCount ∧
      (Ω.update π_b.pos out).bindings[π_b.pos]? = some (.named x, out) ∧
      π_b.pos < (Ω.update π_b.pos out).curFrame.bindings.length ∧
      Read out π_b.projs Mv ∧ out.PinAlong π_b.projs ∧
      Read out (QC ++ .loan :: SV) V' ∧
      Env.hctx Γ₀ (Ω.update π_b.pos out) = Env.hctx Γ₀ Ω ∧
      Value.alphaAt (Env.hctx Γ₀ Ω) ∅ out (QC ++ .loan :: SV) =
        Value.alphaAt (Env.hctx Γ₀ Ω) (Value.alphaAt (Env.hctx Γ₀ Ω) ∅ root QC) cC SV := by
  obtain ⟨hne, ⟨σX, cX, τ', hsX, hcX, hsub, hτ'wf, hcc, hτ'v, rfl⟩ |
    ⟨T, n, αs, αs', θ, τs, τs', vs, ηs, φ, rfl, rfl, hdata, hαv, hτv⟩⟩ := hch.level
  · exact fold_pass_drStepA_m576A hinv hdvp hcur hget hrr hpa hπ hne hrC hsC hcC hS hrV hsX hcX
      hsub hτ'wf hcc hτ'v hacc
  · exact fold_pass_drRelaxAG_m593B hinv hdvp hcur hget hrr hpa hπ hne hrC hsC hcC hS hrV
      (hΙ ▸ hdata) hαv hτv hacc

/-- **The re-choice of a DR-RUN-J level below a FOLD-FIELD container** (ACT:
    `fold_pass_drStepF_m576A`; FOLD: `fold_pass_drRelaxF_m585`): both counts kept; the post-state
    reads the re-chosen level. -/
theorem fold_pass_drChildFJ_m593B {Γ₀ : BC.LftCtx} {A : Lifetime → Prop} {Ω : Env}
    (hinv : Env.SimInvariant D Δ Γ₀ [] Ω) (hdvp : Env.DeadVisiblePinnedP A Ω) {π_b : Path}
    {x : String} {root Mv : Value}
    (hcur : π_b.pos < Ω.curFrame.bindings.length)
    (hget : Ω.bindings[π_b.pos]? = some (.named x, root))
    (hrr : Read root π_b.projs Mv) (hpa : root.PinAlong π_b.projs)
    {Q₀ SV PV : PathElems} {T₀ : String} {n₀ : Nat} {αs₀ : List (Option Lifetime)} {θ₀ : BC.Ty}
    {τs₀ : List BC.Ty} {vs₀ : List Value} {ηs₀ : List Lifetime} {φ₀ : Bool} {k₀ : Nat}
    {f₀ V V' : Value} {Ι : BC.LftSet}
    (hch : Env.DrChainJ_m593B D Δ (Env.hctx Γ₀ Ω) Ι V V' PV)
    (hπ : π_b.projs = (Q₀ ++ .field k₀ :: SV) ++ PV)
    (hrK₀ : Read root Q₀ (.adt T₀ n₀ false (some (αs₀, θ₀)) τs₀ vs₀ ηs₀ none φ₀))
    (hf₀ : vs₀[k₀]? = some f₀) (hS : f₀.LoanSpineAlong false SV) (hrV : Read f₀ SV V)
    (hΙ : Value.alphaAt (Env.hctx Γ₀ Ω) (Value.alphaAt (Env.hctx Γ₀ Ω) ∅ root Q₀) f₀ SV = Ι)
    (hacc : ∀ f', Write f₀ SV V' f' → ∀ T_d₀, D.HasTypeDecl T₀ T_d₀ →
      ∀ (hk' : k₀ < (T_d₀.fieldTypesExists n₀ αs₀ τs₀ (ηs₀.map some)).length),
        BC.Subtype D Δ.toBC (Env.hctx Γ₀ Ω) (Value.alphaAt (Env.hctx Γ₀ Ω) ∅ root Q₀) f'.toBC
          (T_d₀.fieldTypesExists n₀ αs₀ τs₀ (ηs₀.map some))[k₀]) :
    ∃ out, Env.FoldPassStep D Δ Γ₀ A Ω (Ω.update π_b.pos out) ∧
      (Ω.update π_b.pos out).rlTrueCount = Ω.rlTrueCount ∧
      (Ω.update π_b.pos out).openMbCount = Ω.openMbCount ∧
      (Ω.update π_b.pos out).bindings[π_b.pos]? = some (.named x, out) ∧
      π_b.pos < (Ω.update π_b.pos out).curFrame.bindings.length ∧
      Read out π_b.projs Mv ∧ out.PinAlong π_b.projs ∧
      Read out (Q₀ ++ .field k₀ :: SV) V' ∧
      Env.hctx Γ₀ (Ω.update π_b.pos out) = Env.hctx Γ₀ Ω ∧
      Value.alphaAt (Env.hctx Γ₀ Ω) ∅ out (Q₀ ++ .field k₀ :: SV) =
        Value.alphaAt (Env.hctx Γ₀ Ω) (Value.alphaAt (Env.hctx Γ₀ Ω) ∅ root Q₀) f₀ SV := by
  obtain ⟨hne, ⟨σX, cX, τ', hsX, hcX, hsub, hτ'wf, hcc, hτ'v, rfl⟩ |
    ⟨T, n, αs, αs', θ, τs, τs', vs, ηs, φ, rfl, rfl, hdata, hαv, hτv⟩⟩ := hch.level
  · exact fold_pass_drStepF_m576A hinv hdvp hcur hget hrr hpa hπ hne hrK₀ hf₀ hS hrV hsX hcX
      hsub hτ'wf hcc hτ'v hacc
  · exact fold_pass_drRelaxFG_m593B hinv hdvp hcur hget hrr hpa hπ hne hrK₀ hf₀ hS hrV
      (hΙ ▸ hdata) hαv hτv hacc

/-! ### DR-RUN-J, run (post-step form) -/

/-- **DR-RUN-J below a re-chosen level** (round m593B; by induction on `Env.DrChainJ_m593B`, stated
    AFTER the level `V` has been re-chosen to `V'`, read at `QV`, index `Ι`):
    * `actLeaf`: the `⊥`-wrap of `Z` is an (R) candidate of `X'` (`fold_pass_actCandR_m481A`);
    * `actNode`: the next level is re-chosen in `X'`'s content (`fold_pass_drChildAJ_m593B`), then
      the chain below it;
    * `foldLeaf`: the `⊥`-wrap of `Z` in the re-headed fold's field is an X6 wrap
      (`fold_pass_curBotWrap_m326A`);
    * `foldNode`: the next level is re-chosen in the re-headed field (`fold_pass_drChildFJ_m593B`),
      then the chain below it. -/
theorem fold_pass_drAfterJ_m593B {Γ₀ : BC.LftCtx} {A : Lifetime → Prop} {π_b : Path}
    {ℓ : LoanId} {α₀ : Lifetime} {α : Option Lifetime} {τ_p_0 τ_p : BC.Ty} {w : Value}
    {Γh : BC.LftCtx} {Ι : BC.LftSet} {V V' : Value} {PV : PathElems}
    (hch : Env.DrChainJ_m593B D Δ Γh Ι V V' PV) :
    ∀ {Ω : Env} {x : String} {root : Value} {QV : PathElems},
      Env.SimInvariant D Δ Γ₀ [] Ω → Env.DeadVisiblePinnedP A Ω →
      π_b.pos < Ω.curFrame.bindings.length → Ω.bindings[π_b.pos]? = some (.named x, root) →
      Read root π_b.projs (.mutBorrow ℓ α₀ α τ_p_0 τ_p w) → root.PinAlong π_b.projs →
      Env.hctx Γ₀ Ω = Γh → π_b.projs = QV ++ PV →
      Read root QV V' → Value.alphaAt Γh ∅ root QV = Ι →
      ∃ Ω_n, Env.FoldPassStep D Δ Γ₀ A Ω Ω_n ∧ Ω_n.rlTrueCount = Ω.rlTrueCount ∧
        Ω_n.openMbCount < Ω.openMbCount := by
  induction hch with
  | @actLeaf Ι X cX Z σX σ' τ' τ_b PX R hs hc hsub hτ'wf hcc hτ'v hs' hls hrZ hforg hcomp hτb
      hacc =>
      intro Ω x root QX hinv hdvp hcur hget hrr hpa hΓh hπ hrX hαX
      subst hΓh
      have hc' := (Value.setComp_facts_m571A (τ' := τ') hs hc).2.1
      obtain ⟨c', hwc⟩ := read_write_exists hrZ (.bot (some Z) τ_b)
      have hcand : Env.ActHasCandRAt_m230I D Δ Γ₀ Ω root QX (X.setComp_m571A τ') cX (PX ++ R) :=
        ⟨PX, R, σ', Z, τ_b, c', rfl, hs', hls, hrZ, hwc, by rw [hαX]; exact hforg, hcomp, hτb,
          by rw [hαX]; exact hacc c' hwc⟩
      exact fold_pass_actCandR_m481A hinv hdvp hcur hget hrr hpa hπ hrX hc' hcand
  | @actNode Ι X cX Y Y' σX σ' τ' SY PY hs hc hsub hτ'wf hcc hτ'v hs' hls hrY hacc hch ih =>
      intro Ω x root QX hinv hdvp hcur hget hrr hpa hΓh hπ hrX hαX
      subst hΓh
      have hc' := (Value.setComp_facts_m571A (τ' := τ') hs hc).2.1
      have hπY : π_b.projs = (QX ++ .loan :: SY) ++ PY := by
        rw [hπ]
        simp
      obtain ⟨out, hstep, hrl, hmb, hget₁, hcur₁, hrr₁, hpa₁, hrY₁, hK₁, hαY⟩ :=
        fold_pass_drChildAJ_m593B hinv hdvp hcur hget hrr hpa hch hπY hrX hs' hc' hls hrY
          (by rw [hαX]) (by
          intro cC' hw
          rw [hαX]
          exact hacc cC' hw)
      obtain ⟨Ω_n, hstep₂, hrl₂, hmb₂⟩ := ih hstep.2.1 hstep.2.2.2.1 hcur₁ hget₁ hrr₁ hpa₁ hK₁ hπY
        hrY₁ (by rw [hαY, hαX])
      exact ⟨Ω_n, hstep.trans hstep₂, hrl₂.trans hrl, by omega⟩
  | @foldLeaf Ι T n αs αs' θ τs τs' vs ηs φ k τ_b f Z W R hdata hαv hτv hf hls hrZ hforg hcomp
      hτb hacc =>
      intro Ω x root QK hinv hdvp hcur hget hrr hpa hΓh hπ hrX hαX
      subst hΓh
      obtain ⟨f', hwf'⟩ := read_write_exists hrZ (.bot (some Z) τ_b)
      have hC : Env.FoldCurBotWrap_m326A D Δ Γ₀ Ω root π_b :=
        ⟨QK, W, R, k, T, n, αs', θ, τs', vs, ηs, φ, f, Z, τ_b, f', hcur, hπ, hrX, hf, hls, hrZ, hwf', hcomp, hτb, by rw [hαX]; exact hforg,
          fun T_d hT hk' => by rw [hαX]; exact hacc f' hwf' T_d hT hk'⟩
      exact fold_pass_curBotWrapS_m593B hinv hdvp hget hrr hpa hC
  | @foldNode Ι T n αs αs' θ τs τs' vs ηs φ k f Y Y' P PY hdata hαv hτv hf hls hrY hacc hch ih =>
      intro Ω x root QK hinv hdvp hcur hget hrr hpa hΓh hπ hrX hαX
      subst hΓh
      have hπY : π_b.projs = (QK ++ .field k :: P) ++ PY := by
        rw [hπ]
        simp
      obtain ⟨out, hstep, hrl, hmb, hget₁, hcur₁, hrr₁, hpa₁, hrY₁, hK₁, hαY⟩ :=
        fold_pass_drChildFJ_m593B hinv hdvp hcur hget hrr hpa hch hπY hrX hf hls hrY
          (by rw [hαX]) (fun f' hw T_d hT hk' => by
            rw [hαX]
            exact hacc f' hw T_d hT hk')
      obtain ⟨Ω_n, hstep₂, hrl₂, hmb₂⟩ := ih hstep.2.1 hstep.2.2.2.1 hcur₁ hget₁ hrr₁ hpa₁ hK₁ hπY
        hrY₁ (by rw [hαY, hαX])
      exact ⟨Ω_n, hstep.trans hstep₂, hrl₂.trans hrl, by omega⟩

/-! ### The top data, their producers, the run anywhere on the path -/

/-- Proof-only (round m593B): **the DR-RUN-J datum below an ACTIVATED container** — the container
    `u` read at `Q` (stored type `τ_s`, content `c`), the top level `V` at the loan spine `S` of
    `c`: a DR-RUN-J chain from `V` and the container's re-check of the re-chosen `V'`. No goodness of
    `u` is read. -/
def Env.DrRunDJA_m593B (D : BC.DeclCtx) (Δ : TyVarCtx) (Γ : BC.LftCtx) (Ω : Env) (root : Value)
    (Q : PathElems) (c : Value) (τ_s : BC.Ty) (S : PathElems) (V : Value) (PV : PathElems) :
    Prop :=
  ∃ V' : Value,
    Env.DrChainJ_m593B D Δ (Env.hctx Γ Ω)
      (Value.alphaAt (Env.hctx Γ Ω) (Value.alphaAt (Env.hctx Γ Ω) ∅ root Q) c S) V V' PV ∧
    ∀ c', Write c S V' c' →
      BC.Subtype D Δ.toBC (Env.hctx Γ Ω) (Value.alphaAt (Env.hctx Γ Ω) ∅ root Q) c'.toBC τ_s

/-- Proof-only (round m593B): **the DR-RUN-J datum below a FOLD-FIELD container** — the field `f`
    (`k`) of the unanchored fold read at `Q₀`, the top level `V` at the loan spine `S` of `f`: a
    DR-RUN-J chain from `V` and the field's re-check of `V'`. -/
def Env.DrRunDJF_m593B (D : BC.DeclCtx) (Δ : TyVarCtx) (Γ : BC.LftCtx) (Ω : Env) (root : Value)
    (Q₀ : PathElems) (T : String) (n : Nat) (αs : List (Option Lifetime)) (τs : List BC.Ty)
    (ηs : List Lifetime) (k : Nat) (f : Value) (S : PathElems) (V : Value) (PV : PathElems) :
    Prop :=
  ∃ V' : Value,
    Env.DrChainJ_m593B D Δ (Env.hctx Γ Ω)
      (Value.alphaAt (Env.hctx Γ Ω) (Value.alphaAt (Env.hctx Γ Ω) ∅ root Q₀) f S) V V' PV ∧
    ∀ f', Write f S V' f' → ∀ T_d, D.HasTypeDecl T T_d →
      ∀ (hk' : k < (T_d.fieldTypesExists n αs τs (ηs.map some)).length),
        BC.Subtype D Δ.toBC (Env.hctx Γ Ω) (Value.alphaAt (Env.hctx Γ Ω) ∅ root Q₀) f'.toBC
          (T_d.fieldTypesExists n αs τs (ηs.map some))[k]

/-- **DR-RUN-J below an activated container is a pass step** (`fold_pass_drChildAJ_m593B`, then
    `fold_pass_drAfterJ_m593B`): `rl =`, `mb ↓`. -/
theorem fold_pass_drRunAJ_m593B {Γ₀ : BC.LftCtx} {A : Lifetime → Prop} {Ω : Env}
    (hinv : Env.SimInvariant D Δ Γ₀ [] Ω) (hdvp : Env.DeadVisiblePinnedP A Ω) {π_b : Path}
    {x : String} {root : Value} {ℓ : LoanId} {α₀ : Lifetime} {α : Option Lifetime}
    {τ_p_0 τ_p : BC.Ty} {w : Value}
    (hcur : π_b.pos < Ω.curFrame.bindings.length)
    (hget : Ω.bindings[π_b.pos]? = some (.named x, root))
    (hrr : Read root π_b.projs (.mutBorrow ℓ α₀ α τ_p_0 τ_p w)) (hpa : root.PinAlong π_b.projs)
    {Q S PV : PathElems} {u c V : Value} {τ_s : BC.Ty}
    (hπ : π_b.projs = Q ++ .loan :: (S ++ PV)) (hrK : Read root Q u)
    (hs : u.actStored = some τ_s) (hc : u.childAt .loan = some c)
    (hS : c.LoanSpineAlong false S) (hrV : Read c S V)
    (hdat : Env.DrRunDJA_m593B D Δ Γ₀ Ω root Q c τ_s S V PV) :
    ∃ Ω_n, Env.FoldPassStep D Δ Γ₀ A Ω Ω_n ∧ Ω_n.rlTrueCount = Ω.rlTrueCount ∧
      Ω_n.openMbCount < Ω.openMbCount := by
  obtain ⟨V', hch, hacc⟩ := hdat
  have hπV : π_b.projs = (Q ++ .loan :: S) ++ PV := by
    rw [hπ]
    simp
  obtain ⟨out, hstep, hrl, hmb, hget₁, hcur₁, hrr₁, hpa₁, hrV₁, hK₁, hαV⟩ :=
    fold_pass_drChildAJ_m593B hinv hdvp hcur hget hrr hpa hch hπV hrK hs hc hS hrV rfl hacc
  obtain ⟨Ω_n, hstep₂, hrl₂, hmb₂⟩ :=
    fold_pass_drAfterJ_m593B (A := A) hch hstep.2.1 hstep.2.2.2.1 hcur₁ hget₁ hrr₁ hpa₁ hK₁ hπV
      hrV₁ hαV
  exact ⟨Ω_n, hstep.trans hstep₂, hrl₂.trans hrl, by omega⟩

/-- **DR-RUN-J below a fold-field container is a pass step** (`fold_pass_drChildFJ_m593B`, then
    `fold_pass_drAfterJ_m593B`): `rl =`, `mb ↓`. -/
theorem fold_pass_drRunFJ_m593B {Γ₀ : BC.LftCtx} {A : Lifetime → Prop} {Ω : Env}
    (hinv : Env.SimInvariant D Δ Γ₀ [] Ω) (hdvp : Env.DeadVisiblePinnedP A Ω) {π_b : Path}
    {x : String} {root : Value} {ℓ : LoanId} {α₀ : Lifetime} {α : Option Lifetime}
    {τ_p_0 τ_p : BC.Ty} {w : Value}
    (hcur : π_b.pos < Ω.curFrame.bindings.length)
    (hget : Ω.bindings[π_b.pos]? = some (.named x, root))
    (hrr : Read root π_b.projs (.mutBorrow ℓ α₀ α τ_p_0 τ_p w)) (hpa : root.PinAlong π_b.projs)
    {Q₀ S PV : PathElems} {T : String} {n : Nat} {αs : List (Option Lifetime)} {θ₀ : BC.Ty}
    {τs : List BC.Ty} {vs : List Value} {ηs : List Lifetime} {φ : Bool} {k : Nat} {f V : Value}
    (hπ : π_b.projs = Q₀ ++ .field k :: (S ++ PV))
    (hrK : Read root Q₀ (.adt T n false (some (αs, θ₀)) τs vs ηs none φ)) (hf : vs[k]? = some f)
    (hS : f.LoanSpineAlong false S) (hrV : Read f S V)
    (hdat : Env.DrRunDJF_m593B D Δ Γ₀ Ω root Q₀ T n αs τs ηs k f S V PV) :
    ∃ Ω_n, Env.FoldPassStep D Δ Γ₀ A Ω Ω_n ∧ Ω_n.rlTrueCount = Ω.rlTrueCount ∧
      Ω_n.openMbCount < Ω.openMbCount := by
  obtain ⟨V', hch, hacc⟩ := hdat
  have hπV : π_b.projs = (Q₀ ++ .field k :: S) ++ PV := by
    rw [hπ]
    simp
  obtain ⟨out, hstep, hrl, hmb, hget₁, hcur₁, hrr₁, hpa₁, hrV₁, hK₁, hαV⟩ :=
    fold_pass_drChildFJ_m593B hinv hdvp hcur hget hrr hpa hch hπV hrK hf hS hrV rfl hacc
  obtain ⟨Ω_n, hstep₂, hrl₂, hmb₂⟩ :=
    fold_pass_drAfterJ_m593B (A := A) hch hstep.2.1 hstep.2.2.2.1 hcur₁ hget₁ hrr₁ hpa₁ hK₁ hπV
      hrV₁ hαV
  exact ⟨Ω_n, hstep.trans hstep₂, hrl₂.trans hrl, by omega⟩

/-- Proof-only (round m593B): **a DR-RUN-J datum somewhere on the subject's path** — below an
    activated container read at a prefix of `π_b` (`Env.DrRunDJA_m593B`), or below the field of an
    unanchored fold read at a prefix of `π_b` (`Env.DrRunDJF_m593B`). -/
def Env.DrJOn_m593B (D : BC.DeclCtx) (Δ : TyVarCtx) (Γ : BC.LftCtx) (Ω : Env) (root : Value)
    (π_b : Path) : Prop :=
  (∃ (Q S PV : PathElems) (u c V : Value) (τ_s : BC.Ty), π_b.projs = Q ++ .loan :: (S ++ PV) ∧
    Read root Q u ∧ u.actStored = some τ_s ∧ u.childAt .loan = some c ∧
    c.LoanSpineAlong false S ∧ Read c S V ∧ Env.DrRunDJA_m593B D Δ Γ Ω root Q c τ_s S V PV) ∨
  (∃ (Q₀ S PV : PathElems) (T : String) (n : Nat) (αs : List (Option Lifetime)) (θ : BC.Ty)
      (τs : List BC.Ty) (vs : List Value) (ηs : List Lifetime) (φ : Bool) (k : Nat) (f V : Value),
    π_b.projs = Q₀ ++ .field k :: (S ++ PV) ∧
    Read root Q₀ (.adt T n false (some (αs, θ)) τs vs ηs none φ) ∧ vs[k]? = some f ∧
    f.LoanSpineAlong false S ∧ Read f S V ∧
    Env.DrRunDJF_m593B D Δ Γ Ω root Q₀ T n αs τs ηs k f S V PV)

/-- **A DR-RUN-J datum on the path is a pass step** (`fold_pass_drRunAJ_m593B` /
    `fold_pass_drRunFJ_m593B`). -/
theorem fold_pass_drJOn_m593B {Γ₀ : BC.LftCtx} {A : Lifetime → Prop} {Ω : Env}
    (hinv : Env.SimInvariant D Δ Γ₀ [] Ω) (hdvp : Env.DeadVisiblePinnedP A Ω) {π_b : Path}
    {x : String} {root : Value} {ℓ : LoanId} {α₀ : Lifetime} {α : Option Lifetime}
    {τ_p_0 τ_p : BC.Ty} {w : Value}
    (hcur : π_b.pos < Ω.curFrame.bindings.length)
    (hget : Ω.bindings[π_b.pos]? = some (.named x, root))
    (hrr : Read root π_b.projs (.mutBorrow ℓ α₀ α τ_p_0 τ_p w)) (hpa : root.PinAlong π_b.projs)
    (hJ : Env.DrJOn_m593B D Δ Γ₀ Ω root π_b) :
    ∃ Ω_n, Env.FoldPassStep D Δ Γ₀ A Ω Ω_n ∧ Ω_n.rlTrueCount = Ω.rlTrueCount ∧
      Ω_n.openMbCount < Ω.openMbCount := by
  rcases hJ with ⟨Q, S, PV, u, c, V, τ_s, hπ, hrK, hs, hc, hS, hrV, hdat⟩ |
    ⟨Q₀, S, PV, T, n, αs, θ, τs, vs, ηs, φ, k, f, V, hπ, hrK, hf, hS, hrV, hdat⟩
  · exact fold_pass_drRunAJ_m593B hinv hdvp hcur hget hrr hpa hπ hrK hs hc hS hrV hdat
  · exact fold_pass_drRunFJ_m593B hinv hdvp hcur hget hrr hpa hπ hrK hf hS hrV hdat

end BorrowCheck.LLBCA

end
