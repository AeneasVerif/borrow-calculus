module

public import BorrowCheck.LLBCA.Proofs.Sim.Reorg.FoldPassDrRun576
public import BorrowCheck.LLBCA.Proofs.Sim.Reorg.EndLifetimes.DrFold585
public import BorrowCheck.LLBCA.Proofs.Sim.Reorg.FoldPassFF509c
public import BorrowCheck.LLBCA.Proofs.Sim.Reorg.FoldDeadRight
public import BorrowCheck.LLBCA.Proofs.Sim.Reorg.FoldPassRetype
public import BorrowCheck.LLBCA.Proofs.Sim.Reorg.FoldRelax

/-!
# DR-RUN-P with FOLD and RESERVATION levels: the pass producers (round m587B, G2-pass)

`reports/bc3-wB-m587.md`; design `reports/bc3-wI-m585.md` (cp. 3.5, the pass column). The chain is
`Env.DrChainG_m585` (`EndLifetimes/DrFold585.lean`); the steps per level and container:
* ACT level in an activated container: `fold_pass_drStepA_m576A` (m578A; the re-choice of the
  component at a location, `BC.Ty.ReplL_m585.subAny`);
* ACT level in a fold-field container: `fold_pass_drStepF_m576A` (m578A);
* FOLD level in an activated container (RELAX-DEAD = ActNRAISE at argument `j`):
  `fold_pass_drRelaxA_m585` (`Env.PassActRelax_m481A`, `fold_pass_actRelax_m481A`);
* FOLD level in a fold-field container (RELAX-DEAD = P-RELAX at depth): `fold_pass_drRelaxF_m585`
  (`Env.RelaxStepAtDepthF`, `fold_pass_leaf`);
* terminals: the activated (R) `⊥`-wrap of `M` below an ACT level (`fold_pass_drTerm_m576A`) and
  DEAD-RIGHT-F of `M` below a FOLD level (`fold_pass_drTermF_m585`).
The containers' re-checks of the next level: below an ACT level, the two-sided rebuild
`BC.CongrL_m585.replace2` of the level's stored typing (both leaves `t_M`); below a FOLD level, the
chain's field acceptance; at the top, the datum (`Env.DrRunDGA_m585` / `Env.DrRunDGF_m585`). The
chain is run by `fold_pass_drAfterG_m585` (induction, post-step form) and started by
`fold_pass_drRunAG_m585` (activated container) / `fold_pass_drRunFG_m585` (fold-field container).
Every producer ends in `∃ Ω_n, FoldPassStep ∧ rlTrueCount = ∧ openMbCount <`.

Proof-only; no rule, invariant or top-level statement changed.
-/

@[expose] public section

namespace BorrowCheck.LLBCA
open BorrowCheck

/-! ### RELAX-DEAD's header data: one covariant argument raised -/

/-- **P-RELAX's header data for raising one covariant, non-call argument** (the first, index-free
    disjunct of `Env.RelaxHeaderData`: lifetimes and the other arguments by reflexivity). -/
theorem Env.relaxArgData_m585 {D : BC.DeclCtx} {Δ : TyVarCtx} {Γh : BC.LftCtx} {Α : BC.LftSet}
    {T : String} {T_d : BC.TypeDecl} {n : Nat} {αs : List (Option Lifetime)} {τs : List BC.Ty}
    {ηs : List Lifetime} {j : Nat} {τj τj' : BC.Ty} (hj : τs[j]? = some τj)
    (hcov : T_d.tyVarVariance j = .covariant) (hnc : T_d.varIsCall j = false)
    (hsub : BC.SubtypeTF D Δ.toBC Γh ∅ τj τj') (hc : BC.Compat D τj τj')
    (hwf : ∀ v ∈ τs, v.WellFormed D Δ.toBC) (hwf' : τj'.WellFormed D Δ.toBC) :
    Env.RelaxHeaderData D Δ Γh Α T T_d n αs αs τs (τs.set j τj') ηs := by
  obtain ⟨hjl, rfl⟩ := List.getElem?_eq_some_iff.mp hj
  refine .inl ⟨rfl, (List.length_set ..).symm, fun i hi => BC.LftComp.refl_self, fun k hk => ?_,
    fun k hk => ?_, fun v hv => ?_⟩
  · by_cases hkj : j = k
    · subst hkj
      simp only [List.getElem_set_self]
      unfold BC.TypeDecl.adtMode
      rw [hnc, hcov]
      exact .covariant hsub.toSubtype
    · simp only [List.getElem_set_ne hkj]
      exact BC.SubtypeMV.refl_self
  · by_cases hkj : j = k
    · subst hkj
      simpa only [List.getElem_set_self] using hc
    · simp only [List.getElem_set_ne hkj]
      exact .refl
  · rcases List.mem_or_eq_of_mem_set hv with hv | rfl
    · exact hwf v hv
    · exact hwf'

/-! ### RELAX-DEAD of a FOLD level: in activated content, in a fold field -/

/-- **RELAX-DEAD of a fold in activated content** (round m587B; ActNRAISE at one argument): the
    unanchored fold `K = T<αs, τs>{vs}` at the loan spine `SX` of the content `cC` of the activated
    container `C` (read at `QK`), the subject strictly below `K`, has its header argument `j`
    (covariant, non-call) raised to `τj'` (`τj ≤ τj'` at `∅`); the container re-checks (`hacc`). A
    pass step keeping both counts; the post-state keeps the subject's read and pin path, reads the
    re-headed fold, the context and `K`'s index. -/
theorem fold_pass_drRelaxA_m585 {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ₀ : BC.LftCtx}
    {A : Lifetime → Prop} {Ω : Env} (hinv : Env.SimInvariant D Δ Γ₀ [] Ω)
    (hdvp : Env.DeadVisiblePinnedP A Ω) {π_b : Path} {x : String} {root Mv : Value}
    (hcur : π_b.pos < Ω.curFrame.bindings.length)
    (hget : Ω.bindings[π_b.pos]? = some (.named x, root))
    (hrr : Read root π_b.projs Mv) (hpa : root.PinAlong π_b.projs)
    {QK SX R : PathElems} {C cC : Value} {τC : BC.Ty} {T : String} {n : Nat}
    {αs : List (Option Lifetime)} {θ : BC.Ty} {τs : List BC.Ty} {vs : List Value}
    {ηs : List Lifetime} {φ : Bool} {j : Nat} {τj τj' : BC.Ty}
    (hπ : π_b.projs = (QK ++ .loan :: SX) ++ R) (hR : R ≠ [])
    (hrK : Read root QK C) (hsK : C.actStored = some τC) (hcK : C.childAt .loan = some cC)
    (hS : cC.LoanSpineAlong false SX)
    (hrX : Read cC SX (.adt T n false (some (αs, θ)) τs vs ηs none φ))
    (hj : τs[j]? = some τj)
    (hcov : ∀ T_d, D.HasTypeDecl T T_d → T_d.tyVarVariance j = .covariant ∧ T_d.varIsCall j = false)
    (hsub : BC.SubtypeTF D Δ.toBC (Env.hctx Γ₀ Ω) ∅ τj τj') (hcc : BC.Compat D τj τj')
    (hτ'wf : τj'.WellFormed D Δ.toBC) (hτ'v : τj'.ValidLifetimes (Env.hctx Γ₀ Ω))
    (hacc : ∀ cC', Write cC SX (.adt T n false (some (αs, θ)) (τs.set j τj') vs ηs none φ) cC' →
      BC.Subtype D Δ.toBC (Env.hctx Γ₀ Ω) (Value.alphaAt (Env.hctx Γ₀ Ω) ∅ root QK) cC'.toBC τC) :
    ∃ out, Env.FoldPassStep D Δ Γ₀ A Ω (Ω.update π_b.pos out) ∧
      (Ω.update π_b.pos out).rlTrueCount = Ω.rlTrueCount ∧
      (Ω.update π_b.pos out).openMbCount = Ω.openMbCount ∧
      (Ω.update π_b.pos out).bindings[π_b.pos]? = some (.named x, out) ∧
      π_b.pos < (Ω.update π_b.pos out).curFrame.bindings.length ∧
      Read out π_b.projs Mv ∧ out.PinAlong π_b.projs ∧
      Read out (QK ++ .loan :: SX) (.adt T n false (some (αs, θ)) (τs.set j τj') vs ηs none φ) ∧
      Env.hctx Γ₀ (Ω.update π_b.pos out) = Env.hctx Γ₀ Ω ∧
      Value.alphaAt (Env.hctx Γ₀ Ω) ∅ out (QK ++ .loan :: SX) =
        Value.alphaAt (Env.hctx Γ₀ Ω) (Value.alphaAt (Env.hctx Γ₀ Ω) ∅ root QK) cC SX := by
  have hcons : Env.consAnonList [] Ω = Ω := by simp [Env.consAnonList]
  have hwf : Env.WellFormedAndLive D Δ Γ₀ Ω := hcons ▸ hinv.core.wellFormedAndLive
  have hmem : (BC.Binder.named x, root) ∈ Ω.bindings := List.mem_of_getElem? hget
  have hl : Ω.lookup π_b.pos = some root := by simp [Env.lookup, hget]
  have hpa' : root.PinAlong ((QK ++ .loan :: SX) ++ R) := hπ ▸ hpa
  have hpN : root.PinAlong (QK ++ .loan :: SX) := Value.PinAlong.prefix hpa'
  have hpQ : root.PinAlong QK := Value.PinAlong.prefix (B := .loan :: SX) hpN
  have hQs : root.FoldedSpineAlong QK := Value.PinAlong.foldedSpine QK hpQ
  have hwfu := Value.WellFormed.read_at_spine hrK (hwf.bindingsWf _ hmem) hQs
  have hwfc := Value.actStored_wellFormed hsK hcK hwfu
  have hwfX := Value.WellFormed.read_at_spine hrX hwfc (Value.LoanSpineAlong.foldedSpine SX hS)
  obtain ⟨T_d, hT, -, -, -, -, -, -, -, -, -, -, hτwf⟩ := hwfX
  obtain ⟨hc1, hc2⟩ := hcov T_d hT
  have hdata : Env.RelaxHeaderData D Δ (Env.hctx Γ₀ Ω)
      (Value.alphaAt (Env.hctx Γ₀ Ω) (Value.alphaAt (Env.hctx Γ₀ Ω) ∅ root QK) cC SX)
      T T_d n αs αs τs (τs.set j τj') ηs :=
    Env.relaxArgData_m585 hj hc1 hc2 hsub hcc hτwf hτ'wf
  obtain ⟨c', hwP⟩ := read_write_exists hrX (.adt T n false (some (αs, θ)) (τs.set j τj') vs ηs none φ)
  obtain ⟨out, hwK⟩ := read_write_exists hrK (C.actSet c')
  obtain ⟨hrAll, hwAll, -, -, -⟩ := Env.ActNormStep.readWrite hrK hwK hsK hcK hrX hwP
  have halK : (Value.adt T n false (some (αs, θ)) τs vs ηs none φ).AllValidLifetimes
      (Env.hctx Γ₀ Ω) :=
    (hwf.allLive_read_hctx (EnvRead.base (π := ⟨π_b.pos, []⟩) hl (.base rfl rfl))).read hrAll
  obtain ⟨hαval, hτval, -⟩ := halK
  have hτval' : ∀ v ∈ τs.set j τj', v.ValidLifetimes (Env.hctx Γ₀ Ω) := fun v hv => by
    rcases List.mem_or_eq_of_mem_set hv with hv | rfl
    · exact hτval v hv
    · exact hτ'v
  have hstepR : Env.PassActRelax_m481A D Δ Γ₀ π_b.pos Ω (Ω.update π_b.pos out) :=
    ⟨x, root, out, QK, C, cC, c', τC, SX, T, n, αs, αs, θ, τs, τs.set j τj', vs, ηs, φ, T_d, hget,
      hQs, hrK, hwK, hsK, hcK, hwfu, hS, hrX, hwP, hT, hdata, hαval, hτval', hacc c' hwP, hcur, rfl⟩
  obtain ⟨hstep', hrl, hmb⟩ := fold_pass_actRelax_m481A (A := A) hinv hdvp hstepR
  have hget₁ : (Ω.update π_b.pos out).bindings[π_b.pos]? = some (.named x, out) := by
    rw [Env.bindings_update Ω π_b.pos out hget]
    exact List.getElem?_set_self (List.getElem?_eq_some_iff.mp hget).1
  have hK₁ : Env.hctx Γ₀ (Ω.update π_b.pos out) = Env.hctx Γ₀ Ω :=
    Env.hctx_congr (fun z => by rw [hstep'.2.2.2.2.1]) hstep'.2.2.2.2.2.1
  have hch : ∀ e, (Value.adt T n false (some (αs, θ)) (τs.set j τj') vs ηs none φ).childAt e =
      (Value.adt T n false (some (αs, θ)) τs vs ηs none φ).childAt e := fun e => by
    cases e with
    | deref | loan | bot | var | cycle | field | ifThenElse => rfl
  have hpch : ∀ e, (Value.adt T n false (some (αs, θ)) (τs.set j τj') vs ηs none φ).pinChildAt e =
      (Value.adt T n false (some (αs, θ)) τs vs ηs none φ).pinChildAt e := fun e => by
    cases e with
    | deref | loan | bot | var | cycle | field | ifThenElse => rfl
  have hpK : (Value.adt T n false (some (αs, θ)) τs vs ηs none φ).PinAlong R := hpa'.append_left hrAll
  have hpK' : (Value.adt T n false (some (αs, θ)) (τs.set j τj') vs ηs none φ).PinAlong R := by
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

/-- **RELAX-DEAD of a fold in a fold field** (round m587B; P-RELAX at depth at one argument, the
    hpin-free variant of `Env.relaxOne_m576F`): the unanchored fold `K = T<αs, τs>{vs}` at the loan
    spine `P` of the field `f₀` (`k₀`) of the unanchored fold `K₀` read at `Q₀`, the subject strictly
    below `K`, has its header argument `j` (covariant, non-call) raised to `τj'`; `K₀`'s field
    re-checks (`hacc`). A pass step keeping both counts; the post-state as in
    `fold_pass_drRelaxA_m585`. -/
theorem fold_pass_drRelaxF_m585 {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ₀ : BC.LftCtx}
    {A : Lifetime → Prop} {Ω : Env} (hinv : Env.SimInvariant D Δ Γ₀ [] Ω)
    (hdvp : Env.DeadVisiblePinnedP A Ω) {π_b : Path} {x : String} {root Mv : Value}
    (hcur : π_b.pos < Ω.curFrame.bindings.length)
    (hget : Ω.bindings[π_b.pos]? = some (.named x, root))
    (hrr : Read root π_b.projs Mv) (hpa : root.PinAlong π_b.projs)
    {Q₀ P R : PathElems} {T₀ : String} {n₀ : Nat} {αs₀ : List (Option Lifetime)} {θ₀ : BC.Ty}
    {τs₀ : List BC.Ty} {vs₀ : List Value} {ηs₀ : List Lifetime} {φ₀ : Bool} {k₀ : Nat}
    {f₀ : Value} {T : String} {n : Nat} {αs : List (Option Lifetime)} {θ : BC.Ty}
    {τs : List BC.Ty} {vs : List Value} {ηs : List Lifetime} {φ : Bool} {j : Nat} {τj τj' : BC.Ty}
    (hπ : π_b.projs = (Q₀ ++ .field k₀ :: P) ++ R) (hR : R ≠ [])
    (hrK₀ : Read root Q₀ (.adt T₀ n₀ false (some (αs₀, θ₀)) τs₀ vs₀ ηs₀ none φ₀))
    (hf₀ : vs₀[k₀]? = some f₀) (hP : f₀.LoanSpineAlong false P)
    (hrX : Read f₀ P (.adt T n false (some (αs, θ)) τs vs ηs none φ))
    (hj : τs[j]? = some τj)
    (hcov : ∀ T_d, D.HasTypeDecl T T_d →
      T_d.tyVarVariance j = .covariant ∧ T_d.varIsCall j = false)
    (hsub : BC.SubtypeTF D Δ.toBC (Env.hctx Γ₀ Ω) ∅ τj τj') (hcc : BC.Compat D τj τj')
    (hτ'wf : τj'.WellFormed D Δ.toBC) (hτ'v : τj'.ValidLifetimes (Env.hctx Γ₀ Ω))
    (hacc : ∀ f', Write f₀ P (.adt T n false (some (αs, θ)) (τs.set j τj') vs ηs none φ) f' →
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
      Read out (Q₀ ++ .field k₀ :: P)
        (.adt T n false (some (αs, θ)) (τs.set j τj') vs ηs none φ) ∧
      Env.hctx Γ₀ (Ω.update π_b.pos out) = Env.hctx Γ₀ Ω ∧
      Value.alphaAt (Env.hctx Γ₀ Ω) ∅ out (Q₀ ++ .field k₀ :: P) =
        Value.alphaAt (Env.hctx Γ₀ Ω) (Value.alphaAt (Env.hctx Γ₀ Ω) ∅ root Q₀) f₀ P := by
  obtain ⟨hk₀, rfl⟩ := List.getElem?_eq_some_iff.mp hf₀
  have hcons : Env.consAnonList [] Ω = Ω := by simp [Env.consAnonList]
  have hwf : Env.WellFormedAndLive D Δ Γ₀ Ω := hcons ▸ hinv.core.wellFormedAndLive
  have hD : D.WellFormed := hwf.declsWf
  have hmem : (BC.Binder.named x, root) ∈ Ω.bindings := List.mem_of_getElem? hget
  have hl : Ω.lookup π_b.pos = some root := by simp [Env.lookup, hget]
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
  obtain ⟨T_d, hT, -, -, -, -, -, -, -, -, -, -, hτwf⟩ := hwfK₂
  obtain ⟨hc1, hc2⟩ := hcov T_d hT
  have hdata : Env.RelaxHeaderData D Δ Γh (Value.alphaAt Γh (Value.alphaAt Γh ∅ root Q₀) vs₀[k₀] P)
      T T_d n αs αs τs (τs.set j τj') ηs :=
    Env.relaxArgData_m585 hj hc1 hc2 hsub hcc hτwf hτ'wf
  have halK : (Value.adt T n false (some (αs, θ)) τs vs ηs none φ).AllValidLifetimes Γh :=
    (hwf.allLive_read_hctx (EnvRead.base (π := ⟨π_b.pos, []⟩) hl (.base rfl rfl))).read hrK
  obtain ⟨hαval, hτval, -⟩ := halK
  have hτval' : ∀ v ∈ τs.set j τj', v.ValidLifetimes Γh := fun v hv => by
    rcases List.mem_or_eq_of_mem_set hv with hv | rfl
    · exact hτval v hv
    · exact hτ'v
  have hkill : Γh.killOpt none = Γh := BC.LftCtx.kill_eq_of_dead (.emptyDead rfl)
  obtain ⟨f₀', hwP⟩ := read_write_exists hrX
    (.adt T n false (some (αs, θ)) (τs.set j τj') vs ηs none φ)
  obtain ⟨out, hwK⟩ := read_write_exists hrK₀
    (.adt T₀ n₀ false (some (αs₀, θ₀)) τs₀ (vs₀.set k₀ f₀') ηs₀ none φ₀)
  have hwAll : Write root (Q₀ ++ .field k₀ :: P)
      (.adt T n false (some (αs, θ)) (τs.set j τj') vs ηs none φ) out :=
    Write.append hrK₀ (.fieldAdt rfl (List.getElem?_eq_getElem hk₀) rfl rfl hwP) hwK
  have hrelax : Env.RelaxStepAtDepthF D Δ Γ₀ π_b.pos Ω (Ω.update π_b.pos out) := by
    refine ⟨x, root, out, Q₀, T₀, n₀, αs₀, θ₀, τs₀, vs₀, ηs₀, none, φ₀, k₀, hk₀, P, T, n, αs, αs,
      θ, τs, τs.set j τj', vs, ηs, φ, T_d, f₀', hget, hspK₀, hrK₀, hwK, hwfK₀,
      hP, hrX, hwP, hT, hdata, hαval, hτval',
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
  have hch : ∀ e, (Value.adt T n false (some (αs, θ)) (τs.set j τj') vs ηs none φ).childAt e =
      (Value.adt T n false (some (αs, θ)) τs vs ηs none φ).childAt e := fun e => by
    cases e with
    | deref | loan | bot | var | cycle | field | ifThenElse => rfl
  have hpch : ∀ e, (Value.adt T n false (some (αs, θ)) (τs.set j τj') vs ηs none φ).pinChildAt e =
      (Value.adt T n false (some (αs, θ)) τs vs ηs none φ).pinChildAt e := fun e => by
    cases e with
    | deref | loan | bot | var | cycle | field | ifThenElse => rfl
  have hpK : (Value.adt T n false (some (αs, θ)) τs vs ηs none φ).PinAlong R :=
    hpa'.append_left hrK
  have hpK' : (Value.adt T n false (some (αs, θ)) (τs.set j τj') vs ηs none φ).PinAlong R := by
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

/-! ### The terminal below a FOLD level: DEAD-RIGHT-F of `M` -/

/-- **DEAD-RIGHT-F of `M` below a re-headed fold** (round m587B; the terminal of a `foldLeaf`
    level, `Env.FoldDescDRCandO_m326A`'s step as `fold_pass_reRun_m484A`'s `doneP` runs it): the
    subject `M` at the `SLPathFP` path `Q` of the field `k` of the unanchored fold read at `QK`, the
    field type's descent target the DEAD image `t_M`, the rebuild, `M` forgettable and compatible —
    `M` becomes a dead mutable borrow: a pass step with `openMbCount ↓`, `rlTrueCount =`. -/
theorem fold_pass_drTermF_m585 {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ₀ : BC.LftCtx}
    {A : Lifetime → Prop} {Ω : Env} (hinv : Env.SimInvariant D Δ Γ₀ [] Ω)
    (hdvp : Env.DeadVisiblePinnedP A Ω) {π_b : Path} {x : String} {root : Value} {ℓ : LoanId}
    {α₀ a : Lifetime} {τ_p_0 τ_p : BC.Ty} {w : Value}
    (hcur : π_b.pos < Ω.curFrame.bindings.length)
    (hget : Ω.bindings[π_b.pos]? = some (.named x, root))
    (hpa : root.PinAlong π_b.projs)
    {QK Q : PathElems} {Q' : BC.PathElems} {T : String} {n : Nat} {αs : List (Option Lifetime)}
    {θ : BC.Ty} {τs : List BC.Ty} {vs : List Value} {ηs : List Lifetime} {φ : Bool} {k : Nat}
    {f : Value} {Α' : BC.LftSet} {r : Option Lifetime} {PM CM : BC.Ty}
    (hπ : π_b.projs = QK ++ .field k :: Q)
    (hrK : Read root QK (.adt T n false (some (αs, θ)) τs vs ηs none φ)) (hf : vs[k]? = some f)
    (hsQ : f.SLPathFP Q Q') (hrM : Read f Q (.mutBorrow ℓ α₀ (some a) τ_p_0 τ_p w))
    (hdat : ∀ T_d, D.HasTypeDecl T T_d →
      ∃ hk' : k < (T_d.fieldTypesExists n αs τs (ηs.map some)).length,
        BC.SubtypeTF.DescTgt_m186B D Δ.toBC (T_d.fieldTypesExists n αs τs (ηs.map some))[k]
          (.mutBorrow (BC.LftVar.ofOpt r) PM CM) ∧
        (∀ w' σ', BC.Ty.LoanReplaceFP f.toBC Q' (Value.mutBorrow ℓ α₀ (some a) τ_p_0 τ_p w).toBC
            w' σ' →
          BC.SubtypeTF D Δ.toBC (Env.hctx Γ₀ Ω) Α' w' (.mutBorrow (BC.LftVar.ofOpt r) PM CM) →
          BC.SubtypeTF D Δ.toBC (Env.hctx Γ₀ Ω) (Value.alphaAt (Env.hctx Γ₀ Ω) ∅ root QK) σ'
            (T_d.fieldTypesExists n αs τs (ηs.map some))[k]) ∧
        BC.Forgettable D Δ.toBC (Env.hctx Γ₀ Ω) Α' false
          (Value.mutBorrow ℓ α₀ (some a) τ_p_0 τ_p w).toBC ∧
        BC.Compat D (Value.mutBorrow ℓ α₀ (some a) τ_p_0 τ_p w).toBC
          (.mutBorrow (BC.LftVar.ofOpt r) PM CM))
    (hrdead : BC.LftDead (Env.hctx Γ₀ Ω) r) :
    ∃ Ω_n, Env.FoldPassStep D Δ Γ₀ A Ω Ω_n ∧ Ω_n.rlTrueCount = Ω.rlTrueCount ∧
      Ω_n.openMbCount < Ω.openMbCount := by
  have hcons : Env.consAnonList [] Ω = Ω := by simp [Env.consAnonList]
  have hwf : Env.WellFormedAndLive D Δ Γ₀ Ω := hcons ▸ hinv.core.wellFormedAndLive
  have hhw : Env.HiddenWf Γ₀ Ω := hcons ▸ hinv.hiddenWf
  have hmem : (BC.Binder.named x, root) ∈ Ω.bindings := List.mem_of_getElem? hget
  obtain ⟨hkv, rfl⟩ := List.getElem?_eq_some_iff.mp hf
  have hpa₀ := hpa
  rw [hπ] at hpa₀
  have hQs : root.FoldedSpineAlong QK :=
    Value.PinAlong.foldedSpine QK (Value.PinAlong.prefix_of_append QK hpa₀)
  have hwfK := Value.WellFormed.read_at_spine hrK (hwf.bindingsWf _ hmem) hQs
  obtain ⟨T_d, hT, -, -, -, -, -, -, -, -, -, -, -⟩ := hwfK
  obtain ⟨hk', htg, hreb, hfB, hcomp⟩ := hdat T_d hT
  obtain ⟨o, hdrs, -, -⟩ := Env.FoldDeadRightAt.of_descLeafG_m509B (β := r) (τ'_p := PM)
    (τ'_c := CM) hwf hhw hget hQs hrK hkv hsQ hrM hT hk'
    (by simpa only [BC.LftVar.monadLift_eq_ofOpt] using htg)
    (fun w' σ' hr hw => hreb w' σ'
      (by simpa only [Value.toBC, BC.LftVar.monadLift_eq_ofOpt] using hr)
      (by simpa only [BC.LftVar.monadLift_eq_ofOpt] using hw))
    hrdead (by simpa only [Value.toBC, BC.LftVar.monadLift_eq_ofOpt] using hfB)
    (by simpa only [Value.toBC, BC.LftVar.monadLift_eq_ofOpt] using hcomp)
  obtain ⟨hstep, hlt, hrl⟩ := fold_pass_deadRightF hinv hdvp (hdrs.toStep hcur)
    (Env.FoldDeadRightStep.fksViewHid_m119D (Env.SimInvariant.toEC_m90I hinv) (hdrs.toStep hcur))
  exact ⟨_, hstep, hrl, hlt⟩

/-! ### One level of the generalised chain, as a pass step -/

/-- **The re-choice of a chain level below an ACTIVATED container** (round m587B): the level `V`
    (ACT: `fold_pass_drStepA_m576A`; FOLD: `fold_pass_drRelaxA_m585`) at the loan spine `SV` of the
    content `cC` of the activated container `C` read at `QC`, re-chosen to `V'` by its chain (the
    replacement a supertype at every index: Dead-Right at the stale image, `t_M` DEAD); the
    container's re-check `hacc`. A pass step keeping both counts, the post-state reading `V'`. -/
theorem fold_pass_drChildA_m585 {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ₀ : BC.LftCtx}
    {A : Lifetime → Prop} {Ω : Env} (hinv : Env.SimInvariant D Δ Γ₀ [] Ω)
    (hdvp : Env.DeadVisiblePinnedP A Ω) {π_b : Path} {x : String} {root Mv : Value}
    (hcur : π_b.pos < Ω.curFrame.bindings.length)
    (hget : Ω.bindings[π_b.pos]? = some (.named x, root))
    (hrr : Read root π_b.projs Mv) (hpa : root.PinAlong π_b.projs)
    {r : Option Lifetime} {PM CM : BC.Ty}
    (hrdead : BC.LftDead (Env.hctx Γ₀ Ω) r)
    (htwf : (BC.Ty.mutBorrow (BC.LftVar.ofOpt r) PM CM).WellFormed D Δ.toBC)
    (htv : (BC.Ty.mutBorrow (BC.LftVar.ofOpt r) PM CM).ValidLifetimes (Env.hctx Γ₀ Ω))
    {QC SV PV : PathElems} {C cC V V' : Value} {τC : BC.Ty} {Ι : BC.LftSet} {LV : BC.PathElems}
    {hop : BC.Hop_m585} {uV : BC.Ty}
    (hch : Env.DrChainG_m585 D Δ (Env.hctx Γ₀ Ω) Mv r PM CM Ι V V' PV LV hop uV)
    (hπ : π_b.projs = (QC ++ .loan :: SV) ++ PV)
    (hrC : Read root QC C) (hsC : C.actStored = some τC) (hcC : C.childAt .loan = some cC)
    (hS : cC.LoanSpineAlong false SV) (hrV : Read cC SV V)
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
  have hcons : Env.consAnonList [] Ω = Ω := by simp [Env.consAnonList]
  have hwf : Env.WellFormedAndLive D Δ Γ₀ Ω := hcons ▸ hinv.core.wellFormedAndLive
  have hD : D.WellFormed := hwf.declsWf
  have hmem : (BC.Binder.named x, root) ∈ Ω.bindings := List.mem_of_getElem? hget
  have hl : Ω.lookup π_b.pos = some root := by simp [Env.lookup, hget]
  have hpQ : root.PinAlong QC := Value.PinAlong.prefix (B := .loan :: (SV ++ PV)) (by
    rw [hπ] at hpa
    simpa using hpa)
  have hwfu := Value.WellFormed.read_at_spine hrC (hwf.bindingsWf _ hmem)
    (Value.PinAlong.foldedSpine QC hpQ)
  have hwfV := Value.WellFormed.read_at_spine hrV (Value.actStored_wellFormed hsC hcC hwfu)
    (Value.LoanSpineAlong.foldedSpine SV hS)
  have hrAllV : Read root (QC ++ .loan :: SV) V := hrC.append (Read.cons_iff.mpr ⟨cC, hcC, hrV⟩)
  have halV : V.AllValidLifetimes (Env.hctx Γ₀ Ω) :=
    (hwf.allLive_read_hctx (EnvRead.base (π := ⟨π_b.pos, []⟩) hl (.base rfl rfl))).read hrAllV
  obtain ⟨⟨rV, τmp, τmc, rfl⟩, ⟨Α₁, hf⟩, hcomp, hcov, hsh⟩ := hch.shape
  have hPC : BC.Compat D PM CM := (BC.Ty.WellFormed.mutBorrow_iff.mp htwf).1
  rcases hsh with ⟨σV, cV, P₀, τ', PV₁, hsV, hcV, rfl, rfl, hrep, rfl⟩ |
    ⟨T, n, αs, θ, τs, vs, ηs, φ, j, τj, τj', Pa, k, PV₁, rfl, rfl, rfl, rfl, rfl, hj, hrep⟩
  · /- ACT: re-choose the component -/
    have hcompwf := (Value.comp_facts_m571A hsV hcV hwfV).1
    have huwf := hrep.read.wellFormed hcompwf
    have hstepAny : ∀ Α, BC.SubtypeTF D Δ.toBC (Env.hctx Γ₀ Ω) Α
        (.mutBorrow (BC.LftVar.ofOpt rV) τmp τmc) (.mutBorrow (BC.LftVar.ofOpt r) PM CM) :=
      fun Α => BC.SubtypeTF.drStep_m571A hrdead (BC.Forgettable.mbAny_m571A hD huwf hf Α false)
        hPC hcomp
    obtain ⟨hτ'wf, hcc⟩ := hrep.wf hcompwf htwf hcomp
    have hcompv := Value.comp_valid_m571A hsV halV
    exact fold_pass_drStepA_m576A hinv hdvp hcur hget hrr hpa hπ
      (List.cons_ne_nil _ _) hrC hsC hcC hS hrV hsV hcV (hrep.subAny hcompwf hcov htwf hcomp hstepAny)
      hτ'wf hcc (hrep.validLifetimes hcompv htv) hacc
  · /- FOLD: RELAX-DEAD at argument `j` -/
    have hwfV' := hwfV
    obtain ⟨T_d, hT, -, -, -, -, -, -, -, -, -, -, hτwf⟩ := hwfV'
    have hτjwf : τj.WellFormed D Δ.toBC := hτwf _ (List.mem_of_getElem? hj)
    have huwf := hrep.read.wellFormed hτjwf
    have hstepAny : ∀ Α, BC.SubtypeTF D Δ.toBC (Env.hctx Γ₀ Ω) Α
        (.mutBorrow (BC.LftVar.ofOpt rV) τmp τmc) (.mutBorrow (BC.LftVar.ofOpt r) PM CM) :=
      fun Α => BC.SubtypeTF.drStep_m571A hrdead (BC.Forgettable.mbAny_m571A hD huwf hf Α false)
        hPC hcomp
    obtain ⟨hτ'wf, hcc⟩ := hrep.wf hτjwf htwf hcomp
    obtain ⟨-, hτval, -⟩ := halV
    exact fold_pass_drRelaxA_m585 hinv hdvp hcur hget hrr hpa hπ
      (List.cons_ne_nil _ _) hrC hsC hcC hS hrV hj hcov (hrep.subAny hτjwf hstepAny ∅) hcc hτ'wf
      (hrep.validLifetimes (hτval _ (List.mem_of_getElem? hj)) htv) hacc

/-- **The re-choice of a chain level below a FOLD-FIELD container** (round m587B): the level `V`
    (ACT: `fold_pass_drStepF_m576A`; FOLD: `fold_pass_drRelaxF_m585`) at the loan spine `SV` of the
    field `f₀` (`k₀`) of the unanchored fold read at `Q₀`, re-chosen to `V'` by its chain; the field's
    re-check `hacc`. A pass step keeping both counts, the post-state reading `V'`. -/
theorem fold_pass_drChildF_m585 {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ₀ : BC.LftCtx}
    {A : Lifetime → Prop} {Ω : Env} (hinv : Env.SimInvariant D Δ Γ₀ [] Ω)
    (hdvp : Env.DeadVisiblePinnedP A Ω) {π_b : Path} {x : String} {root Mv : Value}
    (hcur : π_b.pos < Ω.curFrame.bindings.length)
    (hget : Ω.bindings[π_b.pos]? = some (.named x, root))
    (hrr : Read root π_b.projs Mv) (hpa : root.PinAlong π_b.projs)
    {r : Option Lifetime} {PM CM : BC.Ty}
    (hrdead : BC.LftDead (Env.hctx Γ₀ Ω) r)
    (htwf : (BC.Ty.mutBorrow (BC.LftVar.ofOpt r) PM CM).WellFormed D Δ.toBC)
    (htv : (BC.Ty.mutBorrow (BC.LftVar.ofOpt r) PM CM).ValidLifetimes (Env.hctx Γ₀ Ω))
    {Q₀ SV PV : PathElems} {T₀ : String} {n₀ : Nat} {αs₀ : List (Option Lifetime)} {θ₀ : BC.Ty}
    {τs₀ : List BC.Ty} {vs₀ : List Value} {ηs₀ : List Lifetime} {φ₀ : Bool} {k₀ : Nat}
    {f₀ V V' : Value} {Ι : BC.LftSet} {LV : BC.PathElems} {hop : BC.Hop_m585} {uV : BC.Ty}
    (hch : Env.DrChainG_m585 D Δ (Env.hctx Γ₀ Ω) Mv r PM CM Ι V V' PV LV hop uV)
    (hπ : π_b.projs = (Q₀ ++ .field k₀ :: SV) ++ PV)
    (hrK₀ : Read root Q₀ (.adt T₀ n₀ false (some (αs₀, θ₀)) τs₀ vs₀ ηs₀ none φ₀))
    (hf₀ : vs₀[k₀]? = some f₀) (hS : f₀.LoanSpineAlong false SV) (hrV : Read f₀ SV V)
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
  have hcons : Env.consAnonList [] Ω = Ω := by simp [Env.consAnonList]
  have hwf : Env.WellFormedAndLive D Δ Γ₀ Ω := hcons ▸ hinv.core.wellFormedAndLive
  have hD : D.WellFormed := hwf.declsWf
  have hmem : (BC.Binder.named x, root) ∈ Ω.bindings := List.mem_of_getElem? hget
  have hl : Ω.lookup π_b.pos = some root := by simp [Env.lookup, hget]
  have hpQ : root.PinAlong Q₀ := Value.PinAlong.prefix (B := .field k₀ :: (SV ++ PV)) (by
    rw [hπ] at hpa
    simpa using hpa)
  have hwfK := Value.WellFormed.read_at_spine hrK₀ (hwf.bindingsWf _ hmem)
    (Value.PinAlong.foldedSpine Q₀ hpQ)
  obtain ⟨hk₀, hfk⟩ := List.getElem?_eq_some_iff.mp hf₀
  obtain ⟨hwff, -⟩ := hwfK.foldedField hk₀
  rw [hfk] at hwff
  have hwfV := Value.WellFormed.read_at_spine hrV hwff (Value.LoanSpineAlong.foldedSpine SV hS)
  have hrAllV : Read root (Q₀ ++ .field k₀ :: SV) V := hrK₀.append (.fieldAdt rfl hf₀ rfl hrV)
  have halV : V.AllValidLifetimes (Env.hctx Γ₀ Ω) :=
    (hwf.allLive_read_hctx (EnvRead.base (π := ⟨π_b.pos, []⟩) hl (.base rfl rfl))).read hrAllV
  obtain ⟨⟨rV, τmp, τmc, rfl⟩, ⟨Α₁, hf⟩, hcomp, hcov, hsh⟩ := hch.shape
  have hPC : BC.Compat D PM CM := (BC.Ty.WellFormed.mutBorrow_iff.mp htwf).1
  rcases hsh with ⟨σV, cV, P₀, τ', PV₁, hsV, hcV, rfl, rfl, hrep, rfl⟩ |
    ⟨T, n, αs, θ, τs, vs, ηs, φ, j, τj, τj', Pa, k, PV₁, rfl, rfl, rfl, rfl, rfl, hj, hrep⟩
  · /- ACT: re-choose the component -/
    have hcompwf := (Value.comp_facts_m571A hsV hcV hwfV).1
    have huwf := hrep.read.wellFormed hcompwf
    have hstepAny : ∀ Α, BC.SubtypeTF D Δ.toBC (Env.hctx Γ₀ Ω) Α
        (.mutBorrow (BC.LftVar.ofOpt rV) τmp τmc) (.mutBorrow (BC.LftVar.ofOpt r) PM CM) :=
      fun Α => BC.SubtypeTF.drStep_m571A hrdead (BC.Forgettable.mbAny_m571A hD huwf hf Α false)
        hPC hcomp
    obtain ⟨hτ'wf, hcc⟩ := hrep.wf hcompwf htwf hcomp
    have hcompv := Value.comp_valid_m571A hsV halV
    exact fold_pass_drStepF_m576A hinv hdvp hcur hget hrr hpa hπ (List.cons_ne_nil _ _) hrK₀ hf₀
      hS hrV hsV hcV (hrep.subAny hcompwf hcov htwf hcomp hstepAny) hτ'wf hcc
      (hrep.validLifetimes hcompv htv) hacc
  · /- FOLD: RELAX-DEAD at argument `j` -/
    have hwfV' := hwfV
    obtain ⟨T_d, hT, -, -, -, -, -, -, -, -, -, -, hτwf⟩ := hwfV'
    have hτjwf : τj.WellFormed D Δ.toBC := hτwf _ (List.mem_of_getElem? hj)
    have huwf := hrep.read.wellFormed hτjwf
    have hstepAny : ∀ Α, BC.SubtypeTF D Δ.toBC (Env.hctx Γ₀ Ω) Α
        (.mutBorrow (BC.LftVar.ofOpt rV) τmp τmc) (.mutBorrow (BC.LftVar.ofOpt r) PM CM) :=
      fun Α => BC.SubtypeTF.drStep_m571A hrdead (BC.Forgettable.mbAny_m571A hD huwf hf Α false)
        hPC hcomp
    obtain ⟨hτ'wf, hcc⟩ := hrep.wf hτjwf htwf hcomp
    obtain ⟨-, hτval, -⟩ := halV
    exact fold_pass_drRelaxF_m585 hinv hdvp hcur hget hrr hpa hπ (List.cons_ne_nil _ _) hrK₀ hf₀
      hS hrV hj hcov (hrep.subAny hτjwf hstepAny ∅) hcc hτ'wf
      (hrep.validLifetimes (hτval _ (List.mem_of_getElem? hj)) htv) hacc

/-- The component of an activated node whose view is well formed is well formed. -/
theorem Value.comp_wf_of_toBC_m587 {D : BC.DeclCtx} {Δ : BC.TyVarCtx} {X : Value} {σ : BC.Ty}
    (hs : X.actStored = some σ) (hw : X.toBC.WellFormed D Δ) : X.comp_m571A.WellFormed D Δ := by
  cases X with
  | activatedResBorrow =>
      simp only [Value.toBC] at hw
      exact (BC.Ty.WellFormed.resBorrow_iff.mp hw).2.1
  | activatedResLoan =>
      simp only [Value.toBC] at hw
      exact (BC.Ty.WellFormed.resLoan_iff.mp hw).2.2.2.2.1
  | lit | var | mutLoan | mutBorrow | deadMutBorrow | cyclicMutLoan | cyclicMutBorrow
    | pinnedMutBorrow | virtualMutLoan | fakeMutLoan | shrLoan | shrBorrow | deadShrBorrow
    | resBorrow | cyclicResBorrow | resLoan | cyclicResLoan | tuple | variants | box | adt | bot | fnPtr
    | ifThenElse => simp [Value.actStored] at hs

/-! ### The generalised chain, run (post-step form) -/

/-- **DR-RUN-P with fold and reservation levels below a re-chosen level** (round m587B; by induction
    on `Env.DrChainG_m585`, stated AFTER the level `V` has been re-chosen to `V'`, read at `QV`):
    * `actLeaf`: the activated (R) `⊥`-wrap of `M` at `X'` (`fold_pass_drTerm_m576A`);
    * `actNode`: the next level `Y` in `X'`'s content is re-chosen (`fold_pass_drChildA_m585`), the
      container's re-check by the two-sided rebuild `BC.CongrL_m585.replace2` of `X`'s stored typing
      through `Y`'s view (both leaves `t_M`), then the chain below `Y`;
    * `foldLeaf`: DEAD-RIGHT-F of `M` in the re-headed field (`fold_pass_drTermF_m585`);
    * `foldNode`: the next level `Y` in the re-headed field is re-chosen
      (`fold_pass_drChildF_m585`, the chain's field acceptance), then the chain below `Y`.
    `t_M = &r mut (PM | CM)` is DEAD, well formed, valid. -/
theorem fold_pass_drAfterG_m585 {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ₀ : BC.LftCtx}
    {A : Lifetime → Prop} {π_b : Path} {ℓ : LoanId} {α₀ a : Lifetime} {τ_p_0 τ_p : BC.Ty}
    {w : Value} {Γh : BC.LftCtx} {r : Option Lifetime} {PM CM : BC.Ty}
    (hrdead : BC.LftDead Γh r)
    (htwf : (BC.Ty.mutBorrow (BC.LftVar.ofOpt r) PM CM).WellFormed D Δ.toBC)
    (htv : (BC.Ty.mutBorrow (BC.LftVar.ofOpt r) PM CM).ValidLifetimes Γh)
    {Ι : BC.LftSet} {V V' : Value} {PV : PathElems} {LV : BC.PathElems} {hop : BC.Hop_m585}
    {uV : BC.Ty}
    (hch : Env.DrChainG_m585 D Δ Γh (.mutBorrow ℓ α₀ (some a) τ_p_0 τ_p w) r PM CM Ι V V' PV LV
      hop uV) :
    ∀ {Ω : Env} {x : String} {root : Value} {QV : PathElems},
      Env.SimInvariant D Δ Γ₀ [] Ω → Env.DeadVisiblePinnedP A Ω →
      π_b.pos < Ω.curFrame.bindings.length → Ω.bindings[π_b.pos]? = some (.named x, root) →
      Read root π_b.projs (.mutBorrow ℓ α₀ (some a) τ_p_0 τ_p w) → root.PinAlong π_b.projs →
      Env.hctx Γ₀ Ω = Γh → π_b.projs = QV ++ PV →
      Read root QV V' → Value.alphaAt Γh ∅ root QV = Ι → V.toBC.WellFormed D Δ.toBC →
      ∃ Ω_n, Env.FoldPassStep D Δ Γ₀ A Ω Ω_n ∧ Ω_n.rlTrueCount = Ω.rlTrueCount ∧
        Ω_n.openMbCount < Ω.openMbCount := by
  induction hch with
  | @actLeaf Ι Β Α₁ X cX σX τ' PX P₀ rX τmp τmc hs hc hsP hcg hf hcomp hrep =>
      intro Ω x root QX hinv hdvp hcur hget hrr hpa hΓh hπ hrX hαX hVwf
      subst hΓh
      obtain ⟨σ', hs', hrepσ⟩ := Value.replX_stored_m571A hs hrep
      have huwf := hrep.read.wellFormed (Value.comp_wf_of_toBC_m587 hs hVwf)
      exact fold_pass_drTerm_m576A hinv hdvp hcur hget hrr hpa hπ hrX hs'
        (Value.setComp_facts_m571A hs hc).2.1 hαX hsP hcg hf huwf hrepσ hrdead htwf hcomp
  | @actNode Ι Β Α₁ X cX Y Y' σX τ' uY SY PY SY' P₀ LY hop rX τmp τmc hs hc hSY hrY heq hcg hf
      hcomp hrep hch ih =>
      intro Ω x root QX hinv hdvp hcur hget hrr hpa hΓh hπ hrX hαX hVwf
      subst hΓh
      have hcons : Env.consAnonList [] Ω = Ω := by simp [Env.consAnonList]
      have hwfL : Env.WellFormedAndLive D Δ Γ₀ Ω := hcons ▸ hinv.core.wellFormedAndLive
      have hD : D.WellFormed := hwfL.declsWf
      have hmem : (BC.Binder.named x, root) ∈ Ω.bindings := List.mem_of_getElem? hget
      obtain ⟨σ', hs', hrepσ⟩ := Value.replL_stored_m585 hs hrep
      have hc' := (Value.setComp_facts_m571A (τ' := τ') hs hc).2.1
      have hπY : π_b.projs = (QX ++ .loan :: SY) ++ PY := by
        rw [hπ]
        simp
      have hpQX : root.PinAlong QX := Value.PinAlong.prefix (B := .loan :: (SY ++ PY)) (hπ ▸ hpa)
      have hwfX' := Value.WellFormed.read_at_spine hrX (hwfL.bindingsWf _ hmem)
        (Value.PinAlong.foldedSpine QX hpQX)
      have hwfY := Value.WellFormed.read_at_spine hrY (Value.actStored_wellFormed hs' hc' hwfX')
        (Value.LoanSpineAlong.foldedSpine SY hSY.loanSpine)
      obtain ⟨-, -, hcompY, -, -⟩ := hch.shape
      obtain ⟨out, hstep, hrl, hmb, hget₁, hcur₁, hrr₁, hpa₁, hrY₁, hK₁, hαY⟩ :=
        fold_pass_drChildA_m585 hinv hdvp hcur hget hrr hpa hrdead htwf htv hch hπY hrX hs' hc'
          hSY.loanSpine hrY (by
            intro cC' hw
            rw [hαX]
            have hsrc := BC.Ty.ReplL_m585.append (hSY.write_toBC hrY hw) hch.view
            rw [← heq] at hsrc
            exact (hcg.replace2 hrepσ hsrc htwf htwf hcompY hcomp (.refl rfl)).toSubtype)
      obtain ⟨Ω_n, hstep₂, hrl₂, hmb₂⟩ := ih hstep.2.1 hstep.2.2.2.1 hcur₁ hget₁ hrr₁ hpa₁ hK₁ hπY
        hrY₁ (by rw [hαY, hαX]) ((hwfY.weak hD).toBCWF)
      exact ⟨Ω_n, hstep.trans hstep₂, hrl₂.trans hrl, by omega⟩
  | @foldLeaf Ι Α' Α₁ T n αs θ τs vs ηs φ j k τj τj' Pa rK τmp τmc f Q Q' hj hrep hcov hf hcomp
      hfk hsQ hrM hdat =>
      intro Ω x root QK hinv hdvp hcur hget hrr hpa hΓh hπ hrX hαX hVwf
      subst hΓh
      exact fold_pass_drTermF_m585 hinv hdvp hcur hget hpa hπ hrX hfk hsQ hrM
        (fun T_d hT => by
          rw [hαX]
          exact hdat T_d hT) hrdead
  | @foldNode Ι Α₁ T n αs θ τs vs ηs φ j k τj τj' uY Pa LY hopY rK τmp τmc f Y Y' P PY hj hrep
      hcov hf hcomp hfk hP hrY hacc hch ih =>
      intro Ω x root QK hinv hdvp hcur hget hrr hpa hΓh hπ hrX hαX hVwf
      subst hΓh
      have hcons : Env.consAnonList [] Ω = Ω := by simp [Env.consAnonList]
      have hwfL : Env.WellFormedAndLive D Δ Γ₀ Ω := hcons ▸ hinv.core.wellFormedAndLive
      have hD : D.WellFormed := hwfL.declsWf
      have hmem : (BC.Binder.named x, root) ∈ Ω.bindings := List.mem_of_getElem? hget
      have hπY : π_b.projs = (QK ++ .field k :: P) ++ PY := by
        rw [hπ]
        simp
      have hpQK : root.PinAlong QK := Value.PinAlong.prefix (B := .field k :: (P ++ PY)) (hπ ▸ hpa)
      have hwfK' := Value.WellFormed.read_at_spine hrX (hwfL.bindingsWf _ hmem)
        (Value.PinAlong.foldedSpine QK hpQK)
      obtain ⟨hkv, hfk'⟩ := List.getElem?_eq_some_iff.mp hfk
      obtain ⟨hwff, -⟩ := hwfK'.foldedField hkv
      rw [hfk'] at hwff
      have hwfY := Value.WellFormed.read_at_spine hrY hwff (Value.LoanSpineAlong.foldedSpine P hP)
      obtain ⟨out, hstep, hrl, hmb, hget₁, hcur₁, hrr₁, hpa₁, hrY₁, hK₁, hαY⟩ :=
        fold_pass_drChildF_m585 hinv hdvp hcur hget hrr hpa hrdead htwf htv hch hπY hrX hfk hP hrY
          (fun f' hw T_d hT hk' => by
            rw [hαX]
            exact hacc f' hw T_d hT hk')
      obtain ⟨Ω_n, hstep₂, hrl₂, hmb₂⟩ := ih hstep.2.1 hstep.2.2.2.1 hcur₁ hget₁ hrr₁ hpa₁ hK₁ hπY
        hrY₁ (by rw [hαY, hαX]) ((hwfY.weak hD).toBCWF)
      exact ⟨Ω_n, hstep.trans hstep₂, hrl₂.trans hrl, by omega⟩

/-! ### The dispatchers: a good activated container, a fold-field container -/

/-- **Generalised DR-RUN-P below a GOOD ACTIVATED container** (round m587B): the activated node `u`
    read at `Q` (stored type `τ_s` with no lifetime `NormBad` for the subject's view `a`), the top
    level `V` at the loan spine `S` of its content `c`, the subject `M` at `PV` below `V`: either the
    datum `Env.DrRunDGA_m585` holds — `V` is re-chosen (`fold_pass_drChildA_m585`), the chain below by
    `fold_pass_drAfterG_m585`, `t_M` DEAD by `u`'s goodness (`Env.drDead_m576A`) — a pass step with
    `openMbCount ↓`, `rlTrueCount =`; or it fails. -/
theorem fold_pass_drRunAG_m585 {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ₀ : BC.LftCtx}
    {A : Lifetime → Prop} {Ω : Env} (hinv : Env.SimInvariant D Δ Γ₀ [] Ω)
    (hdvp : Env.DeadVisiblePinnedP A Ω) {π_b : Path} {x : String} {root : Value} {ℓ : LoanId}
    {α₀ a : Lifetime} {τ_p_0 τ_p : BC.Ty} {w : Value}
    (hcur : π_b.pos < Ω.curFrame.bindings.length)
    (hget : Ω.bindings[π_b.pos]? = some (.named x, root))
    (hrr : Read root π_b.projs (.mutBorrow ℓ α₀ (some a) τ_p_0 τ_p w))
    (hpa : root.PinAlong π_b.projs)
    {Q S PV : PathElems} {u c V : Value} {τ_s : BC.Ty}
    (hπ : π_b.projs = Q ++ .loan :: (S ++ PV)) (hrK : Read root Q u)
    (hs : u.actStored = some τ_s) (hc : u.childAt .loan = some c)
    (hτok : ∀ y ∈ τ_s.lifetimes, ¬ BC.NormBad (Env.hctx Γ₀ Ω) a (some y))
    (hS : c.LoanSpineAlong false S) (hrV : Read c S V) :
    (∃ Ω_n, Env.FoldPassStep D Δ Γ₀ A Ω Ω_n ∧ Ω_n.rlTrueCount = Ω.rlTrueCount ∧
      Ω_n.openMbCount < Ω.openMbCount) ∨
      ¬ Env.DrRunDGA_m585 D Δ Γ₀ Ω root Q c τ_s S V PV (.mutBorrow ℓ α₀ (some a) τ_p_0 τ_p w) a := by
  by_cases hdat : Env.DrRunDGA_m585 D Δ Γ₀ Ω root Q c τ_s S V PV
      (.mutBorrow ℓ α₀ (some a) τ_p_0 τ_p w) a
  · refine .inl ?_
    obtain ⟨r, PM, CM, V', LV, hop, uV, hch, htwf, htv, htl, hle, hacc⟩ := hdat
    have hcons : Env.consAnonList [] Ω = Ω := by simp [Env.consAnonList]
    have hwfL : Env.WellFormedAndLive D Δ Γ₀ Ω := hcons ▸ hinv.core.wellFormedAndLive
    have hD : D.WellFormed := hwfL.declsWf
    have hmem : (BC.Binder.named x, root) ∈ Ω.bindings := List.mem_of_getElem? hget
    have hrdead : BC.LftDead (Env.hctx Γ₀ Ω) r := Env.drDead_m576A hτok htl hle
    have hπV : π_b.projs = (Q ++ .loan :: S) ++ PV := by
      rw [hπ]
      simp
    have hpQ : root.PinAlong Q := Value.PinAlong.prefix (B := .loan :: (S ++ PV)) (hπ ▸ hpa)
    have hwfu := Value.WellFormed.read_at_spine hrK (hwfL.bindingsWf _ hmem)
      (Value.PinAlong.foldedSpine Q hpQ)
    have hwfV := Value.WellFormed.read_at_spine hrV (Value.actStored_wellFormed hs hc hwfu)
      (Value.LoanSpineAlong.foldedSpine S hS)
    obtain ⟨out, hstep, hrl, hmb, hget₁, hcur₁, hrr₁, hpa₁, hrV₁, hK₁, hαV⟩ :=
      fold_pass_drChildA_m585 hinv hdvp hcur hget hrr hpa hrdead htwf htv hch hπV hrK hs hc hS hrV
        hacc
    obtain ⟨Ω_n, hstep₂, hrl₂, hmb₂⟩ :=
      fold_pass_drAfterG_m585 (A := A) hrdead htwf htv hch hstep.2.1 hstep.2.2.2.1 hcur₁ hget₁ hrr₁
        hpa₁ hK₁ hπV hrV₁ hαV ((hwfV.weak hD).toBCWF)
    exact ⟨Ω_n, hstep.trans hstep₂, hrl₂.trans hrl, by omega⟩
  · exact .inr hdat

/-- **Generalised DR-RUN-P below a FOLD-FIELD container** (round m587B; the twin of
    `fold_pass_drRunF_m576A` with the generalised chain): the field `f` (`k`) of the unanchored fold
    read at `Q₀`, whose field type has no lifetime `NormBad` for `a`, the top level `V` at the loan
    spine `S` of `f`: either `Env.DrRunDGF_m585` holds — a pass step with `openMbCount ↓`,
    `rlTrueCount =` — or it fails. -/
theorem fold_pass_drRunFG_m585 {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ₀ : BC.LftCtx}
    {A : Lifetime → Prop} {Ω : Env} (hinv : Env.SimInvariant D Δ Γ₀ [] Ω)
    (hdvp : Env.DeadVisiblePinnedP A Ω) {π_b : Path} {x : String} {root : Value} {ℓ : LoanId}
    {α₀ a : Lifetime} {τ_p_0 τ_p : BC.Ty} {w : Value}
    (hcur : π_b.pos < Ω.curFrame.bindings.length)
    (hget : Ω.bindings[π_b.pos]? = some (.named x, root))
    (hrr : Read root π_b.projs (.mutBorrow ℓ α₀ (some a) τ_p_0 τ_p w))
    (hpa : root.PinAlong π_b.projs)
    {Q₀ S PV : PathElems} {T : String} {n : Nat} {αs : List (Option Lifetime)} {θ₀ : BC.Ty}
    {τs : List BC.Ty} {vs : List Value} {ηs : List Lifetime} {φ : Bool} {k : Nat} {f V : Value}
    (hπ : π_b.projs = Q₀ ++ .field k :: (S ++ PV))
    (hrK : Read root Q₀ (.adt T n false (some (αs, θ₀)) τs vs ηs none φ)) (hf : vs[k]? = some f)
    (hS : f.LoanSpineAlong false S) (hrV : Read f S V)
    (hgood : ∀ T_d, D.HasTypeDecl T T_d →
      ∀ (hk' : k < (T_d.fieldTypesExists n αs τs (ηs.map some)).length),
        ∀ y ∈ (T_d.fieldTypesExists n αs τs (ηs.map some))[k].lifetimes,
          ¬ BC.NormBad (Env.hctx Γ₀ Ω) a (some y)) :
    (∃ Ω_n, Env.FoldPassStep D Δ Γ₀ A Ω Ω_n ∧ Ω_n.rlTrueCount = Ω.rlTrueCount ∧
      Ω_n.openMbCount < Ω.openMbCount) ∨
      ¬ Env.DrRunDGF_m585 D Δ Γ₀ Ω root Q₀ T n αs τs ηs k f S V PV
        (.mutBorrow ℓ α₀ (some a) τ_p_0 τ_p w) a := by
  by_cases hdat : Env.DrRunDGF_m585 D Δ Γ₀ Ω root Q₀ T n αs τs ηs k f S V PV
      (.mutBorrow ℓ α₀ (some a) τ_p_0 τ_p w) a
  · refine .inl ?_
    obtain ⟨r, PM, CM, V', LV, hop, uV, hch, htwf, htv, ⟨T_d, hk', hT, htl⟩, hle, hacc⟩ := hdat
    have hcons : Env.consAnonList [] Ω = Ω := by simp [Env.consAnonList]
    have hwfL : Env.WellFormedAndLive D Δ Γ₀ Ω := hcons ▸ hinv.core.wellFormedAndLive
    have hD : D.WellFormed := hwfL.declsWf
    have hmem : (BC.Binder.named x, root) ∈ Ω.bindings := List.mem_of_getElem? hget
    have hrdead : BC.LftDead (Env.hctx Γ₀ Ω) r := Env.drDead_m576A (hgood T_d hT hk') htl hle
    have hπV : π_b.projs = (Q₀ ++ .field k :: S) ++ PV := by
      rw [hπ]
      simp
    have hpQ : root.PinAlong Q₀ := Value.PinAlong.prefix (B := .field k :: (S ++ PV)) (hπ ▸ hpa)
    have hwfK := Value.WellFormed.read_at_spine hrK (hwfL.bindingsWf _ hmem)
      (Value.PinAlong.foldedSpine Q₀ hpQ)
    obtain ⟨hkv, hfk⟩ := List.getElem?_eq_some_iff.mp hf
    obtain ⟨hwff, -⟩ := hwfK.foldedField hkv
    rw [hfk] at hwff
    have hwfV := Value.WellFormed.read_at_spine hrV hwff (Value.LoanSpineAlong.foldedSpine S hS)
    obtain ⟨out, hstep, hrl, hmb, hget₁, hcur₁, hrr₁, hpa₁, hrV₁, hK₁, hαV⟩ :=
      fold_pass_drChildF_m585 hinv hdvp hcur hget hrr hpa hrdead htwf htv hch hπV hrK hf hS hrV hacc
    obtain ⟨Ω_n, hstep₂, hrl₂, hmb₂⟩ :=
      fold_pass_drAfterG_m585 (A := A) hrdead htwf htv hch hstep.2.1 hstep.2.2.2.1 hcur₁ hget₁ hrr₁
        hpa₁ hK₁ hπV hrV₁ hαV ((hwfV.weak hD).toBCWF)
    exact ⟨Ω_n, hstep.trans hstep₂, hrl₂.trans hrl, by omega⟩
  · exact .inr hdat

/-- **Generalised DR-RUN-P below an UNANCHORED fold-field container, from the fold's HEADER** (round
    m587B; the twin of `fold_pass_drRunFH_m576A`): in the pass's context `hideBase Γ γs`, the field
    type's NormBad-freeness derived from the header's (`Env.foldPass_fieldType_not_normBad`). -/
theorem fold_pass_drRunFHG_m585 {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : BC.LftCtx}
    {γs : List Lifetime} (hh : HideCtx Γ γs) {A : Lifetime → Prop} {Ω : Env}
    (hinv : Env.SimInvariant D Δ (hideBase Γ γs) [] Ω)
    (hγ_up : ∀ c ∈ Ω.upConstraints, c.longer ∉ γs)
    (hdvp : Env.DeadVisiblePinnedP A Ω)
    {π_b : Path} {x : String} {root : Value} {ℓ : LoanId} {α₀ a : Lifetime} {τ_p_0 τ_p : BC.Ty}
    {w : Value}
    (hAr : α₀ ∈ γs ∨ ∃ γ ∈ γs, Relation.TransGen
      (fun x y => (x, y) ∈ Ω.anchors ∧ (x ∈ Ω.hidden ∨ x ∈ γs)) γ α₀)
    (hnp : ¬ Ω.ProtAfterHide Γ γs α₀)
    (hcur : π_b.pos < Ω.curFrame.bindings.length)
    (hget : Ω.bindings[π_b.pos]? = some (.named x, root))
    (hrr : Read root π_b.projs (.mutBorrow ℓ α₀ (some a) τ_p_0 τ_p w))
    (hpa : root.PinAlong π_b.projs)
    {Q₀ S PV : PathElems} {T : String} {n : Nat} {αs : List (Option Lifetime)} {θ₀ : BC.Ty}
    {τs : List BC.Ty} {vs : List Value} {ηs : List Lifetime} {φ : Bool} {k : Nat} {f V : Value}
    (hπ : π_b.projs = Q₀ ++ .field k :: (S ++ PV))
    (hrK : Read root Q₀ (.adt T n false (some (αs, θ₀)) τs vs ηs none φ)) (hf : vs[k]? = some f)
    (hS : f.LoanSpineAlong false S) (hrV : Read f S V)
    (hK : ∀ y ∈ (Value.adt T n false (some (αs, θ₀)) τs vs ηs none φ).toBC.lifetimes,
      ¬ BC.NormBad (Env.hctx (hideBase Γ γs) Ω) a (some y)) :
    (∃ Ω_n, Env.FoldPassStep D Δ (hideBase Γ γs) A Ω Ω_n ∧ Ω_n.rlTrueCount = Ω.rlTrueCount ∧
      Ω_n.openMbCount < Ω.openMbCount) ∨
      ¬ Env.DrRunDGF_m585 D Δ (hideBase Γ γs) Ω root Q₀ T n αs τs ηs k f S V PV
        (.mutBorrow ℓ α₀ (some a) τ_p_0 τ_p w) a := by
  have hcons : Env.consAnonList [] Ω = Ω := by simp [Env.consAnonList]
  have hwf : Env.WellFormedAndLive D Δ (hideBase Γ γs) Ω := hcons ▸ hinv.core.wellFormedAndLive
  have hhw : Env.HiddenWf (hideBase Γ γs) Ω := hcons ▸ hinv.hiddenWf
  have hl : Ω.lookup π_b.pos = some root := by simp [Env.lookup, hget]
  have hfolds : (ηs, none) ∈ Ω.folds := EnvRead.mem_folds (π := ⟨π_b.pos, Q₀⟩) (.base hl hrK)
  have haα : BC.LftLe (Env.hctx (hideBase Γ γs) Ω) (some a) (some α₀) :=
    hwf.toWellFormed.view_le_init (.base hl hrr)
  exact fold_pass_drRunFG_m585 hinv hdvp hcur hget hrr hpa hπ hrK hf hS hrV
    fun _ _ hk' => Env.foldPass_fieldType_not_normBad hh hhw (hcons ▸ hinv.upWf) hγ_up hAr hnp haα
      hfolds hK hk'

end BorrowCheck.LLBCA

end
