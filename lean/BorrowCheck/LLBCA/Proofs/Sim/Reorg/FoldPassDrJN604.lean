module

public import BorrowCheck.LLBCA.Proofs.Sim.Reorg.FoldPassDrG2J597

/-!
# DR-RUN-J with NORM terminals (round m604A)

`reports/bc3-wA-m604.md`, item (1). Round m593B's semantic re-choice run `Env.DrChainJ_m593B` ends
only in a `⊥`-wrap of some node (activated (R) candidate / fold-field X6 wrap). Attacker m601C's
Cons-Adt step (`reports/bc3-wC-m601.md` cp. 5: re-choose a level's component `T<'a> ↦ T<∅>` at every
index, then NORM the subject) and DR-RUN-C's NORM leaves need a run whose terminal NORMS the subject
`Mv` instead: `Env.DrChainJN_m604A` is `Env.DrChainJ_m593B` (same ACT / FOLD re-choices, every level
re-checked SEMANTICALLY by the re-chosen level above) with two more leaves:

* `actNorm`: the content of the re-chosen activated level with `Mv` NORMED re-checks against the
  re-chosen stored type — ActNORM of `Mv` (`fold_pass_actNorm_m481A`);
* `foldNorm`: the field of the re-headed fold with `Mv` NORMED is accepted by the re-headed field
  type — NORM-F of `Mv` (`fold_pass_hideNormF_m584A`, trivial VGE).

The per-level re-choices are run by m597A's write-returning steps so that the subject's path stays
pinnable (`Env.pinnableWrite_m597A`), which the NORM terminals need. A run ends in `Env.DrG2Prog_m597A`
(`rl =` and `mb ↓`, or `M` normed, invisible, pinnable). `Env.DrChainJ_m593B` embeds
(`Env.DrChainJ_m593B.toJN_m604A`), so `Env.DrJNOn_m604A` supersedes `Env.DrJOn_m593B` in the pass
leftover.

Proof-only; no rule, invariant or top-level statement changed.
-/

@[expose] public section

namespace BorrowCheck.LLBCA
open BorrowCheck

/-! ### The chain -/

/-- Proof-only (round m604A): **a run of re-choices ending in a `⊥`-wrap or in the NORM of the
    subject `Mv`** — `Env.DrChainJ_m593B` (constructors `actLeaf`, `actNode`, `foldLeaf`,
    `foldNode`, verbatim) with the NORM leaves `actNorm` (the re-chosen activated level's content
    with `Mv` normed re-checks against its re-chosen stored type) and `foldNorm` (the re-headed fold's
    field with `Mv` normed is accepted by the re-headed field type). -/
inductive Env.DrChainJN_m604A (D : BC.DeclCtx) (Δ : TyVarCtx) (Γh : BC.LftCtx) (Mv : Value) :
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
      Env.DrChainJN_m604A D Δ Γh Mv Ι X (X.setComp_m571A τ') (.loan :: (PX ++ R))
  | actNorm {Ι : BC.LftSet} {X cX : Value} {σX σ' τ' : BC.Ty} {PX : PathElems} :
      X.actStored = some σX → X.childAt .loan = some cX →
      (∀ Α, BC.SubtypeTF D Δ.toBC Γh Α X.comp_m571A τ') → τ'.WellFormed D Δ.toBC →
      BC.Compat D X.comp_m571A τ' → τ'.ValidLifetimes Γh →
      (X.setComp_m571A τ').actStored = some σ' →
      cX.LoanSpineAlong false PX → Read cX PX Mv →
      (∀ c', Write cX PX Mv.normMB_m597A c' → BC.Subtype D Δ.toBC Γh Ι c'.toBC σ') →
      Env.DrChainJN_m604A D Δ Γh Mv Ι X (X.setComp_m571A τ') (.loan :: PX)
  | actNode {Ι : BC.LftSet} {X cX Y Y' : Value} {σX σ' τ' : BC.Ty} {SY PY : PathElems} :
      X.actStored = some σX → X.childAt .loan = some cX →
      (∀ Α, BC.SubtypeTF D Δ.toBC Γh Α X.comp_m571A τ') → τ'.WellFormed D Δ.toBC →
      BC.Compat D X.comp_m571A τ' → τ'.ValidLifetimes Γh →
      (X.setComp_m571A τ').actStored = some σ' →
      cX.LoanSpineAlong false SY → Read cX SY Y →
      (∀ c', Write cX SY Y' c' → BC.Subtype D Δ.toBC Γh Ι c'.toBC σ') →
      Env.DrChainJN_m604A D Δ Γh Mv (Value.alphaAt Γh Ι cX SY) Y Y' PY →
      Env.DrChainJN_m604A D Δ Γh Mv Ι X (X.setComp_m571A τ') (.loan :: (SY ++ PY))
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
      Env.DrChainJN_m604A D Δ Γh Mv Ι (.adt T n false (some (αs, θ)) τs vs ηs none φ)
        (.adt T n false (some (αs', θ)) τs' vs ηs none φ) (.field k :: (W ++ R))
  | foldNorm {Ι : BC.LftSet} {T : String} {n : Nat} {αs αs' : List (Option Lifetime)}
      {θ : BC.Ty} {τs τs' : List BC.Ty} {vs : List Value} {ηs : List Lifetime} {φ : Bool} {k : Nat}
      {f : Value} {W : PathElems} :
      (∀ T_d, D.HasTypeDecl T T_d → Env.RelaxHeaderData D Δ Γh Ι T T_d n αs αs' τs τs' ηs) →
      (∀ a ∈ αs', BC.LftValid Γh a) → (∀ v ∈ τs', v.ValidLifetimes Γh) →
      vs[k]? = some f → f.LoanSpineAlong false W → Read f W Mv →
      (∀ f', Write f W Mv.normMB_m597A f' → ∀ T_d, D.HasTypeDecl T T_d →
        ∀ (hk' : k < (T_d.fieldTypesExists n αs' τs' (ηs.map some)).length),
          BC.Subtype D Δ.toBC Γh Ι f'.toBC
            (T_d.fieldTypesExists n αs' τs' (ηs.map some))[k]) →
      Env.DrChainJN_m604A D Δ Γh Mv Ι (.adt T n false (some (αs, θ)) τs vs ηs none φ)
        (.adt T n false (some (αs', θ)) τs' vs ηs none φ) (.field k :: W)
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
      Env.DrChainJN_m604A D Δ Γh Mv (Value.alphaAt Γh Ι f P) Y Y' PY →
      Env.DrChainJN_m604A D Δ Γh Mv Ι (.adt T n false (some (αs, θ)) τs vs ηs none φ)
        (.adt T n false (some (αs', θ)) τs' vs ηs none φ) (.field k :: (P ++ PY))

/-- **Round m593B's DR-RUN-J chain is a DR-RUN-JN chain** (for any subject). -/
theorem Env.DrChainJ_m593B.toJN_m604A {D : BC.DeclCtx} {Δ : TyVarCtx} {Γh : BC.LftCtx}
    {Mv : Value} {Ι : BC.LftSet} {V V' : Value} {PV : PathElems}
    (h : Env.DrChainJ_m593B D Δ Γh Ι V V' PV) : Env.DrChainJN_m604A D Δ Γh Mv Ι V V' PV := by
  induction h with
  | actLeaf hs hc hsub hwf hcc hv hs' hls hrZ hforg hcomp hτb hacc =>
      exact .actLeaf hs hc hsub hwf hcc hv hs' hls hrZ hforg hcomp hτb hacc
  | actNode hs hc hsub hwf hcc hv hs' hls hrY hacc _ ih =>
      exact .actNode hs hc hsub hwf hcc hv hs' hls hrY hacc ih
  | foldLeaf hdata hαv hτv hf hls hrZ hforg hcomp hτb hacc =>
      exact .foldLeaf hdata hαv hτv hf hls hrZ hforg hcomp hτb hacc
  | foldNode hdata hαv hτv hf hls hrY hacc _ ih =>
      exact .foldNode hdata hαv hτv hf hls hrY hacc ih

/-- **The re-choice of a DR-RUN-JN level** (as `Env.DrChainJ_m593B.level`): an ACT level
    (component re-chosen at every index) or a FOLD level (P-RELAX's header data); the subject's path
    below it is not empty. -/
theorem Env.DrChainJN_m604A.level {D : BC.DeclCtx} {Δ : TyVarCtx} {Γh : BC.LftCtx} {Mv : Value}
    {Ι : BC.LftSet} {V V' : Value} {PV : PathElems}
    (h : Env.DrChainJN_m604A D Δ Γh Mv Ι V V' PV) :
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
  | actNorm hs hc hsub hwf hcc hv =>
      exact ⟨List.cons_ne_nil _ _, .inl ⟨_, _, _, hs, hc, hsub, hwf, hcc, hv, rfl⟩⟩
  | actNode hs hc hsub hwf hcc hv =>
      exact ⟨List.cons_ne_nil _ _, .inl ⟨_, _, _, hs, hc, hsub, hwf, hcc, hv, rfl⟩⟩
  | foldLeaf hdata hαv hτv =>
      exact ⟨List.cons_ne_nil _ _, .inr ⟨_, _, _, _, _, _, _, _, _, _, rfl, rfl, hdata, hαv, hτv⟩⟩
  | foldNorm hdata hαv hτv =>
      exact ⟨List.cons_ne_nil _ _, .inr ⟨_, _, _, _, _, _, _, _, _, _, rfl, rfl, hdata, hαv, hτv⟩⟩
  | foldNode hdata hαv hτv =>
      exact ⟨List.cons_ne_nil _ _, .inr ⟨_, _, _, _, _, _, _, _, _, _, rfl, rfl, hdata, hαv, hτv⟩⟩

/-! ### One level as a pass step, keeping the subject's path pinnable -/

/-- **The re-choice of a DR-RUN-JN level below an ACTIVATED container** (ACT:
    `fold_pass_drStepAW_m597A`; FOLD: `fold_pass_drRelaxAGW_m597A`): both counts kept, the
    post-state reads the re-chosen level, the subject's path kept pinnable
    (`Env.pinnableWrite_m597A`). -/
theorem fold_pass_drChildAJN_m604A {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ₀ : BC.LftCtx}
    {A : Lifetime → Prop} {Ω : Env} (hinv : Env.SimInvariant D Δ Γ₀ [] Ω)
    (hdvp : Env.DeadVisiblePinnedP A Ω) {π_b : Path} {x : String} {root Mv Mc : Value}
    {α₀ : Lifetime}
    (hcur : π_b.pos < Ω.curFrame.bindings.length)
    (hget : Ω.bindings[π_b.pos]? = some (.named x, root))
    (hrr : Read root π_b.projs Mv) (hpa : root.PinAlong π_b.projs)
    (hpin : Ω.PinnablePath α₀ π_b)
    {QC SV PV : PathElems} {C cC V V' : Value} {τC : BC.Ty} {Ι : BC.LftSet}
    (hch : Env.DrChainJN_m604A D Δ (Env.hctx Γ₀ Ω) Mc Ι V V' PV)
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
        Value.alphaAt (Env.hctx Γ₀ Ω) (Value.alphaAt (Env.hctx Γ₀ Ω) ∅ root QC) cC SV ∧
      (Ω.update π_b.pos out).PinnablePath α₀ π_b := by
  obtain ⟨hne, ⟨σX, cX, τ', hsX, hcX, hsub, hτ'wf, hcc, hτ'v, rfl⟩ |
    ⟨T, n, αs, αs', θ, τs, τs', vs, ηs, φ, rfl, rfl, hdata, hαv, hτv⟩⟩ := hch.level
  · obtain ⟨out, hstep, hrl, hmb, hget₁, hcur₁, hrr₁, hpa₁, hrV₁, hK₁, hαV, hrA, hwA⟩ :=
      fold_pass_drStepAW_m597A hinv hdvp hcur hget hrr hpa hπ hne hrC hsC hcC hS hrV hsX hcX
        hsub hτ'wf hcc hτ'v hacc
    exact ⟨out, hstep, hrl, hmb, hget₁, hcur₁, hrr₁, hpa₁, hrV₁, hK₁, hαV,
      Env.pinnableWrite_m597A hstep hget hπ hrA hwA (Value.setComp_facts_m571A hsX hcX).2.2.1
        (Value.setComp_pinBlocks_m597A hsX) hpin⟩
  · obtain ⟨out, hstep, hrl, hmb, hget₁, hcur₁, hrr₁, hpa₁, hrV₁, hK₁, hαV, hrA, hwA⟩ :=
      fold_pass_drRelaxAGW_m597A hinv hdvp hcur hget hrr hpa hπ hne hrC hsC hcC hS hrV
        (hΙ ▸ hdata) hαv hτv hacc
    exact ⟨out, hstep, hrl, hmb, hget₁, hcur₁, hrr₁, hpa₁, hrV₁, hK₁, hαV,
      Env.pinnableWrite_m597A hstep hget hπ hrA hwA Value.adtHeader_childAt_m597A
        Value.adtHeader_pinBlocks_m597A hpin⟩

/-- **The re-choice of a DR-RUN-JN level below a FOLD-FIELD container** (ACT:
    `fold_pass_drStepFW_m597A`; FOLD: `fold_pass_drRelaxFGW_m597A`), the subject's path kept
    pinnable. -/
theorem fold_pass_drChildFJN_m604A {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ₀ : BC.LftCtx}
    {A : Lifetime → Prop} {Ω : Env} (hinv : Env.SimInvariant D Δ Γ₀ [] Ω)
    (hdvp : Env.DeadVisiblePinnedP A Ω) {π_b : Path} {x : String} {root Mv Mc : Value}
    {α₀ : Lifetime}
    (hcur : π_b.pos < Ω.curFrame.bindings.length)
    (hget : Ω.bindings[π_b.pos]? = some (.named x, root))
    (hrr : Read root π_b.projs Mv) (hpa : root.PinAlong π_b.projs)
    (hpin : Ω.PinnablePath α₀ π_b)
    {Q₀ SV PV : PathElems} {T₀ : String} {n₀ : Nat} {αs₀ : List (Option Lifetime)} {θ₀ : BC.Ty}
    {τs₀ : List BC.Ty} {vs₀ : List Value} {ηs₀ : List Lifetime} {φ₀ : Bool} {k₀ : Nat}
    {f₀ V V' : Value} {Ι : BC.LftSet}
    (hch : Env.DrChainJN_m604A D Δ (Env.hctx Γ₀ Ω) Mc Ι V V' PV)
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
        Value.alphaAt (Env.hctx Γ₀ Ω) (Value.alphaAt (Env.hctx Γ₀ Ω) ∅ root Q₀) f₀ SV ∧
      (Ω.update π_b.pos out).PinnablePath α₀ π_b := by
  obtain ⟨hne, ⟨σX, cX, τ', hsX, hcX, hsub, hτ'wf, hcc, hτ'v, rfl⟩ |
    ⟨T, n, αs, αs', θ, τs, τs', vs, ηs, φ, rfl, rfl, hdata, hαv, hτv⟩⟩ := hch.level
  · obtain ⟨out, hstep, hrl, hmb, hget₁, hcur₁, hrr₁, hpa₁, hrV₁, hK₁, hαV, hrA, hwA⟩ :=
      fold_pass_drStepFW_m597A hinv hdvp hcur hget hrr hpa hπ hne hrK₀ hf₀ hS hrV hsX hcX
        hsub hτ'wf hcc hτ'v hacc
    exact ⟨out, hstep, hrl, hmb, hget₁, hcur₁, hrr₁, hpa₁, hrV₁, hK₁, hαV,
      Env.pinnableWrite_m597A hstep hget hπ hrA hwA (Value.setComp_facts_m571A hsX hcX).2.2.1
        (Value.setComp_pinBlocks_m597A hsX) hpin⟩
  · obtain ⟨out, hstep, hrl, hmb, hget₁, hcur₁, hrr₁, hpa₁, hrV₁, hK₁, hαV, hrA, hwA⟩ :=
      fold_pass_drRelaxFGW_m597A hinv hdvp hcur hget hrr hpa hπ hne hrK₀ hf₀ hS hrV
        (hΙ ▸ hdata) hαv hτv hacc
    exact ⟨out, hstep, hrl, hmb, hget₁, hcur₁, hrr₁, hpa₁, hrV₁, hK₁, hαV,
      Env.pinnableWrite_m597A hstep hget hπ hrA hwA Value.adtHeader_childAt_m597A
        Value.adtHeader_pinBlocks_m597A hpin⟩

/-! ### The run (post-step form) -/

/-- **DR-RUN-JN below a re-chosen level** (round m604A; by induction on `Env.DrChainJN_m604A`,
    stated AFTER the level `V` has been re-chosen to `V'`, read at `QV`, index `Ι`; the subject `Mv`
    read at `π_b`):
    * `actLeaf` / `foldLeaf`: the `⊥`-wrap (`fold_pass_actCandR_m481A` /
      `fold_pass_curBotWrapS_m593B`) — `mb ↓`;
    * `actNorm`: ActNORM of `Mv` (`fold_pass_actNorm_m481A`) — `Mv` normed, invisible, pinnable;
    * `foldNorm`: NORM-F of `Mv` (`fold_pass_hideNormF_m584A`, trivial VGE) — `Mv` normed;
    * `actNode` / `foldNode`: the next level re-chosen (`fold_pass_drChildAJN_m604A` /
      `fold_pass_drChildFJN_m604A`), then the chain below it. -/
theorem fold_pass_drAfterJN_m604A {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ₀ : BC.LftCtx}
    {A : Lifetime → Prop} {π_b : Path} {ℓ : LoanId} {α₀ : Lifetime} {α : Option Lifetime}
    {τ_p_0 τ_p : BC.Ty} {w : Value} {Γh : BC.LftCtx} {Ι : BC.LftSet} {V V' : Value}
    {PV : PathElems}
    (hch : Env.DrChainJN_m604A D Δ Γh (.mutBorrow ℓ α₀ α τ_p_0 τ_p w) Ι V V' PV) :
    ∀ {Ω : Env} {x : String} {root : Value} {QV : PathElems},
      Env.SimInvariant D Δ Γ₀ [] Ω → Env.DeadVisiblePinnedP A Ω →
      π_b.pos < Ω.curFrame.bindings.length → Ω.bindings[π_b.pos]? = some (.named x, root) →
      Read root π_b.projs (.mutBorrow ℓ α₀ α τ_p_0 τ_p w) → root.PinAlong π_b.projs →
      Ω.PinnablePath α₀ π_b →
      Env.hctx Γ₀ Ω = Γh → π_b.projs = QV ++ PV →
      Read root QV V' → Value.alphaAt Γh ∅ root QV = Ι →
      ∃ Ω_n, Env.FoldPassStep D Δ Γ₀ A Ω Ω_n ∧ Env.DrG2Prog_m597A Ω Ω_n π_b ℓ α₀ τ_p_0 := by
  induction hch with
  | @actLeaf Ι X cX Z σX σ' τ' τ_b PX R hs hc hsub hτ'wf hcc hτ'v hs' hls hrZ hforg hcomp hτb
      hacc =>
      intro Ω x root QX hinv hdvp hcur hget hrr hpa hpin hΓh hπ hrX hαX
      subst hΓh
      have hc' := (Value.setComp_facts_m571A (τ' := τ') hs hc).2.1
      obtain ⟨c', hwc⟩ := read_write_exists hrZ (.bot (some Z) τ_b)
      have hcand : Env.ActHasCandRAt_m230I D Δ Γ₀ Ω root QX (X.setComp_m571A τ') cX (PX ++ R) :=
        ⟨PX, R, σ', Z, τ_b, c', rfl, hs', hls, hrZ, hwc, by rw [hαX]; exact hforg, hcomp, hτb,
          by rw [hαX]; exact hacc c' hwc⟩
      obtain ⟨Ω_n, hstep, hrl, hmb⟩ :=
        fold_pass_actCandR_m481A hinv hdvp hcur hget hrr hpa hπ hrX hc' hcand
      exact ⟨Ω_n, hstep, hrl, .inl hmb⟩
  | @actNorm Ι X cX σX σ' τ' PX hs hc hsub hτ'wf hcc hτ'v hs' hls hrM hacc =>
      intro Ω x root QX hinv hdvp hcur hget hrr hpa hpin hΓh hπ hrX hαX
      subst hΓh
      have hc' := (Value.setComp_facts_m571A (τ' := τ') hs hc).2.1
      obtain ⟨c', hwP⟩ := read_write_exists hrM (Value.mutBorrow ℓ α₀ none τ_p_0 τ_p w)
      obtain ⟨Ω_n, hstep, hrl, hmb, hread, hnv, hpin'⟩ := fold_pass_actNorm_m481A hinv hdvp hcur
        hget hrr hpa hpin hπ hrX hc' ⟨σ', c', hs', hls, hwP, by
          rw [hαX]
          exact hacc c' hwP⟩
      exact ⟨Ω_n, hstep, hrl, .inr ⟨hmb, τ_p, w, hread, hnv, hpin'⟩⟩
  | @actNode Ι X cX Y Y' σX σ' τ' SY PY hs hc hsub hτ'wf hcc hτ'v hs' hls hrY hacc hch ih =>
      intro Ω x root QX hinv hdvp hcur hget hrr hpa hpin hΓh hπ hrX hαX
      subst hΓh
      have hc' := (Value.setComp_facts_m571A (τ' := τ') hs hc).2.1
      have hπY : π_b.projs = (QX ++ .loan :: SY) ++ PY := by
        rw [hπ]
        simp
      obtain ⟨out, hstep, hrl, hmb, hget₁, hcur₁, hrr₁, hpa₁, hrY₁, hK₁, hαY, hpin₁⟩ :=
        fold_pass_drChildAJN_m604A hinv hdvp hcur hget hrr hpa hpin hch hπY hrX hs' hc' hls hrY
          (by rw [hαX]) (by
          intro cC' hw
          rw [hαX]
          exact hacc cC' hw)
      obtain ⟨Ω_n, hstep₂, hprog⟩ := ih hstep.2.1 hstep.2.2.2.1 hcur₁ hget₁ hrr₁ hpa₁ hpin₁ hK₁
        hπY hrY₁ (by rw [hαY, hαX])
      exact ⟨Ω_n, hstep.trans hstep₂, hprog.pre hrl hmb⟩
  | @foldLeaf Ι T n αs αs' θ τs τs' vs ηs φ k τ_b f Z W R hdata hαv hτv hf hls hrZ hforg hcomp
      hτb hacc =>
      intro Ω x root QK hinv hdvp hcur hget hrr hpa hpin hΓh hπ hrX hαX
      subst hΓh
      obtain ⟨f', hwf'⟩ := read_write_exists hrZ (.bot (some Z) τ_b)
      have hC : Env.FoldCurBotWrap_m326A D Δ Γ₀ Ω root π_b :=
        ⟨QK, W, R, k, T, n, αs', θ, τs', vs, ηs, φ, f, Z, τ_b, f', hcur, hπ, hrX, hf, hls, hrZ,
          hwf', hcomp, hτb, by rw [hαX]; exact hforg,
          fun T_d hT hk' => by rw [hαX]; exact hacc f' hwf' T_d hT hk'⟩
      obtain ⟨Ω_n, hstep, hrl, hmb⟩ := fold_pass_curBotWrapS_m593B hinv hdvp hget hrr hpa hC
      exact ⟨Ω_n, hstep, hrl, .inl hmb⟩
  | @foldNorm Ι T n αs αs' θ τs τs' vs ηs φ k f W hdata hαv hτv hf hls hrM hacc =>
      intro Ω x root QK hinv hdvp hcur hget hrr hpa hpin hΓh hπ hrX hαX
      subst hΓh
      obtain ⟨hk, rfl⟩ := List.getElem?_eq_some_iff.mp hf
      have hkill : (Env.hctx Γ₀ Ω).killOpt none = Env.hctx Γ₀ Ω :=
        BC.LftCtx.kill_eq_of_dead (.emptyDead rfl)
      obtain ⟨f', hwP⟩ := read_write_exists hrM (Value.mutBorrow ℓ α₀ none τ_p_0 τ_p w)
      obtain ⟨Ω_n, hstep, hrl, hmb, hread, hnv, hpin'⟩ := fold_pass_hideNormF_m584A (w' := w) hinv
        hdvp hcur hget hrr hpa hpin hπ hrX hk hls .refl hwP (fun T_d hT hk' => by
          rw [hkill, hαX]
          exact hacc f' hwP T_d hT hk')
      exact ⟨Ω_n, hstep, hrl, .inr ⟨hmb, τ_p, w, hread, hnv, hpin'⟩⟩
  | @foldNode Ι T n αs αs' θ τs τs' vs ηs φ k f Y Y' P PY hdata hαv hτv hf hls hrY hacc hch ih =>
      intro Ω x root QK hinv hdvp hcur hget hrr hpa hpin hΓh hπ hrX hαX
      subst hΓh
      have hπY : π_b.projs = (QK ++ .field k :: P) ++ PY := by
        rw [hπ]
        simp
      obtain ⟨out, hstep, hrl, hmb, hget₁, hcur₁, hrr₁, hpa₁, hrY₁, hK₁, hαY, hpin₁⟩ :=
        fold_pass_drChildFJN_m604A hinv hdvp hcur hget hrr hpa hpin hch hπY hrX hf hls hrY
          (by rw [hαX]) (fun f' hw T_d hT hk' => by
            rw [hαX]
            exact hacc f' hw T_d hT hk')
      obtain ⟨Ω_n, hstep₂, hprog⟩ := ih hstep.2.1 hstep.2.2.2.1 hcur₁ hget₁ hrr₁ hpa₁ hpin₁ hK₁
        hπY hrY₁ (by rw [hαY, hαX])
      exact ⟨Ω_n, hstep.trans hstep₂, hprog.pre hrl hmb⟩

/-! ### The top data, the run anywhere on the path -/

/-- Proof-only (round m604A): **the DR-RUN-JN datum below an ACTIVATED container** (as
    `Env.DrRunDJA_m593B`, the chain with NORM leaves for the subject `Mv`). -/
def Env.DrRunDJNA_m604A (D : BC.DeclCtx) (Δ : TyVarCtx) (Γ : BC.LftCtx) (Ω : Env) (root : Value)
    (Q : PathElems) (c : Value) (τ_s : BC.Ty) (S : PathElems) (V : Value) (PV : PathElems)
    (Mv : Value) : Prop :=
  ∃ V' : Value,
    Env.DrChainJN_m604A D Δ (Env.hctx Γ Ω) Mv
      (Value.alphaAt (Env.hctx Γ Ω) (Value.alphaAt (Env.hctx Γ Ω) ∅ root Q) c S) V V' PV ∧
    ∀ c', Write c S V' c' →
      BC.Subtype D Δ.toBC (Env.hctx Γ Ω) (Value.alphaAt (Env.hctx Γ Ω) ∅ root Q) c'.toBC τ_s

/-- Proof-only (round m604A): **the DR-RUN-JN datum below a FOLD-FIELD container** (as
    `Env.DrRunDJF_m593B`). -/
def Env.DrRunDJNF_m604A (D : BC.DeclCtx) (Δ : TyVarCtx) (Γ : BC.LftCtx) (Ω : Env) (root : Value)
    (Q₀ : PathElems) (T : String) (n : Nat) (αs : List (Option Lifetime)) (τs : List BC.Ty)
    (ηs : List Lifetime) (k : Nat) (f : Value) (S : PathElems) (V : Value) (PV : PathElems)
    (Mv : Value) : Prop :=
  ∃ V' : Value,
    Env.DrChainJN_m604A D Δ (Env.hctx Γ Ω) Mv
      (Value.alphaAt (Env.hctx Γ Ω) (Value.alphaAt (Env.hctx Γ Ω) ∅ root Q₀) f S) V V' PV ∧
    ∀ f', Write f S V' f' → ∀ T_d, D.HasTypeDecl T T_d →
      ∀ (hk' : k < (T_d.fieldTypesExists n αs τs (ηs.map some)).length),
        BC.Subtype D Δ.toBC (Env.hctx Γ Ω) (Value.alphaAt (Env.hctx Γ Ω) ∅ root Q₀) f'.toBC
          (T_d.fieldTypesExists n αs τs (ηs.map some))[k]

/-- Proof-only (round m604A): **a DR-RUN-JN datum somewhere on the subject's path** (as
    `Env.DrJOn_m593B`). -/
def Env.DrJNOn_m604A (D : BC.DeclCtx) (Δ : TyVarCtx) (Γ : BC.LftCtx) (Ω : Env) (root : Value)
    (π_b : Path) (Mv : Value) : Prop :=
  (∃ (Q S PV : PathElems) (u c V : Value) (τ_s : BC.Ty), π_b.projs = Q ++ .loan :: (S ++ PV) ∧
    Read root Q u ∧ u.actStored = some τ_s ∧ u.childAt .loan = some c ∧
    c.LoanSpineAlong false S ∧ Read c S V ∧ Env.DrRunDJNA_m604A D Δ Γ Ω root Q c τ_s S V PV Mv) ∨
  (∃ (Q₀ S PV : PathElems) (T : String) (n : Nat) (αs : List (Option Lifetime)) (θ : BC.Ty)
      (τs : List BC.Ty) (vs : List Value) (ηs : List Lifetime) (φ : Bool) (k : Nat) (f V : Value),
    π_b.projs = Q₀ ++ .field k :: (S ++ PV) ∧
    Read root Q₀ (.adt T n false (some (αs, θ)) τs vs ηs none φ) ∧ vs[k]? = some f ∧
    f.LoanSpineAlong false S ∧ Read f S V ∧
    Env.DrRunDJNF_m604A D Δ Γ Ω root Q₀ T n αs τs ηs k f S V PV Mv)

/-- **Round m593B's DR-RUN-J datum on the path is a DR-RUN-JN datum** (`Env.DrChainJ_m593B.toJN_m604A`). -/
theorem Env.DrJOn_m593B.toJN_m604A {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : BC.LftCtx} {Ω : Env}
    {root : Value} {π_b : Path} {Mv : Value} (h : Env.DrJOn_m593B D Δ Γ Ω root π_b) :
    Env.DrJNOn_m604A D Δ Γ Ω root π_b Mv := by
  rcases h with ⟨Q, S, PV, u, c, V, τ_s, hπ, hrK, hs, hc, hS, hrV, V', hch, hacc⟩ |
    ⟨Q₀, S, PV, T, n, αs, θ, τs, vs, ηs, φ, k, f, V, hπ, hrK, hf, hS, hrV, V', hch, hacc⟩
  · exact .inl ⟨Q, S, PV, u, c, V, τ_s, hπ, hrK, hs, hc, hS, hrV, V', hch.toJN_m604A, hacc⟩
  · exact .inr ⟨Q₀, S, PV, T, n, αs, θ, τs, vs, ηs, φ, k, f, V, hπ, hrK, hf, hS, hrV, V',
      hch.toJN_m604A, hacc⟩

/-- **A DR-RUN-JN datum on the path is a pass step with `Env.PassProgress`'s body** (round m604A;
    the top level re-chosen by `fold_pass_drChildAJN_m604A` / `fold_pass_drChildFJN_m604A`, then
    `fold_pass_drAfterJN_m604A`): `rl =` and `mb ↓` (a `⊥`-wrap terminal) or the subject normed,
    invisible and pinnable (a NORM terminal). -/
theorem fold_pass_drJNOn_m604A {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ₀ : BC.LftCtx}
    {A : Lifetime → Prop} {Ω : Env} (hinv : Env.SimInvariant D Δ Γ₀ [] Ω)
    (hdvp : Env.DeadVisiblePinnedP A Ω) {π_b : Path} {x : String} {root : Value} {ℓ : LoanId}
    {α₀ : Lifetime} {α : Option Lifetime} {τ_p_0 τ_p : BC.Ty} {w : Value}
    (hcur : π_b.pos < Ω.curFrame.bindings.length)
    (hget : Ω.bindings[π_b.pos]? = some (.named x, root))
    (hrr : Read root π_b.projs (.mutBorrow ℓ α₀ α τ_p_0 τ_p w))
    (hpa : root.PinAlong π_b.projs) (hpin : Ω.PinnablePath α₀ π_b)
    (hJ : Env.DrJNOn_m604A D Δ Γ₀ Ω root π_b (.mutBorrow ℓ α₀ α τ_p_0 τ_p w)) :
    ∃ Ω_n, Env.FoldPassStep D Δ Γ₀ A Ω Ω_n ∧ Env.PassProgressB_m582A Ω Ω_n π_b ℓ α₀ τ_p_0 := by
  rcases hJ with ⟨Q, S, PV, u, c, V, τ_s, hπ, hrK, hs, hc, hS, hrV, V', hch, hacc⟩ |
    ⟨Q₀, S, PV, T, n, αs, θ, τs, vs, ηs, φ, k, f, V, hπ, hrK, hf, hS, hrV, V', hch, hacc⟩
  · have hπV : π_b.projs = (Q ++ .loan :: S) ++ PV := by
      rw [hπ]
      simp
    obtain ⟨out, hstep, hrl, hmb, hget₁, hcur₁, hrr₁, hpa₁, hrV₁, hK₁, hαV, hpin₁⟩ :=
      fold_pass_drChildAJN_m604A hinv hdvp hcur hget hrr hpa hpin hch hπV hrK hs hc hS hrV rfl
        hacc
    obtain ⟨Ω_n, hstep₂, hprog⟩ :=
      fold_pass_drAfterJN_m604A (A := A) hch hstep.2.1 hstep.2.2.2.1 hcur₁ hget₁ hrr₁ hpa₁ hpin₁
        hK₁ hπV hrV₁ hαV
    exact ⟨Ω_n, hstep.trans hstep₂, (hprog.pre hrl hmb).toB⟩
  · have hπV : π_b.projs = (Q₀ ++ .field k :: S) ++ PV := by
      rw [hπ]
      simp
    obtain ⟨out, hstep, hrl, hmb, hget₁, hcur₁, hrr₁, hpa₁, hrV₁, hK₁, hαV, hpin₁⟩ :=
      fold_pass_drChildFJN_m604A hinv hdvp hcur hget hrr hpa hpin hch hπV hrK hf hS hrV rfl hacc
    obtain ⟨Ω_n, hstep₂, hprog⟩ :=
      fold_pass_drAfterJN_m604A (A := A) hch hstep.2.1 hstep.2.2.2.1 hcur₁ hget₁ hrr₁ hpa₁ hpin₁
        hK₁ hπV hrV₁ hαV
    exact ⟨Ω_n, hstep.trans hstep₂, (hprog.pre hrl hmb).toB⟩

end BorrowCheck.LLBCA

end
