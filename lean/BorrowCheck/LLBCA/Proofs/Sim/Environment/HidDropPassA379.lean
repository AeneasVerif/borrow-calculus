module

public import BorrowCheck.LLBCA.Proofs.Sim.Environment.HidDropAct379

@[expose] public section

/-! # V1-R5 (plumbing): the call-time pass with V1's target (round m379B)

Proof-only. Round m349I's pass `Env.callRealizeAtI_m349I` (`HidDrop349.lean`) has the goal
`HiddenRealized ∧ PromiseRealized ∧ NoHidDropCur` (C2-FD: no FOLD drop of a hidden current-frame
subject out of activated content). V1's target is `Env.NoHidDropCurA_m363I` (no fold drop and no
ACTIVATED drop, activated content included; `HidDropA363.lean`). This file proves the pass with
V1's target from one cover hypothesis `hA` — at every state of the run, a site drop of a hidden
current-frame subject (`Value.FoldDropA_m363I` or `Value.ActDropA_m363I`) gives a strict step of
V1's 7-key — and states, separately, how R4 discharges its activated half:

* **`Env.callRealizeAtIA_m379B`**: round m349I's pass over V1's order with the goal
  `HiddenRealized ∧ PromiseRealized ∧ NoHidDropCurA` (`Env.passStrictA_m375B`; the hidden and the
  promise covers are round m111C's, lifted to the 7-key; the third cover is `hA`);
  its target implies C2-FD's (`Env.NoHidDropCurA_m363I.toV2`);
* `Env.ActDropCover_m379B` (a `def … : Prop`): the activated half of `hA`; **`Env.actDropCover_m379B`**:
  it follows from the five open shapes of `Env.actDropStep_m379B` at every activated site.

Nothing here changes a stored field, `Env.callRealize_m106I`'s statement, or a caller. -/

namespace BorrowCheck.LLBCA

open BorrowCheck.LLBCA.HidingShapes

variable {D : BC.DeclCtx}

/-- **The call-time pass with V1's target** (proved from the cover `hA` of the site drops): round
    m349I's pass (`Env.callRealizeAtI_m349I`: the keep theorem, the side invariant, the open parts
    `Env.FoldOpenAt_m113C` along the run) over V1's 7-component order, with the goal
    `HiddenRealized ∧ PromiseRealized ∧ NoHidDropCurA`. The third cover is `hA`: at every state of
    the run, a fold drop (possibly through activated content) or an activated drop of a hidden
    current-frame subject on the folded spine gives a strict step of V1's order. -/
theorem Env.callRealizeAtIA_m379B {Δ : TyVarCtx} {Γ : BC.LftCtx} {Ω₀ : Env} (I : Env → Prop)
    (hkeep : Env.RealStepKeeps_m76D D Δ Γ)
    (hI : ∀ Ω Ω', Env.SimInvariantEC_m68D D Δ Γ [] Ω → I Ω →
      Env.RealStepClass_m75D D Δ Γ Ω Ω' → I Ω') (h₀ : I Ω₀)
    (hO : ∀ Ω, Env.SimInvariantEC_m68D D Δ Γ [] Ω → I Ω → Env.RealRel_m68D Ω₀ Ω →
      Env.FoldOpenAt_m113C D Δ Γ Ω)
    (hA : ∀ Ω, Env.SimInvariantEC_m68D D Δ Γ [] Ω → I Ω → Env.RealRel_m68D Ω₀ Ω →
      ∀ (i : Nat) (x : String) (root : Value) (P : PathElems) (a : Lifetime) (u : Value),
        i < Ω.curFrame.bindings.length → Ω.bindings[i]? = some (.named x, root) →
        a ∈ Ω.hidden → root.FoldedSpineAlong P → u.LandNode_m62D a →
        (Value.FoldDropA_m363I D Δ (Env.hctx Γ Ω) (Env.hctx Γ Ω) root P u a ∨
          Value.ActDropA_m363I D Δ (Env.hctx Γ Ω) (Env.hctx Γ Ω) root P u a) →
        Env.StepLtA_m375B Env.foldedCnt_m81D Env.visShr_m81D D Δ Γ Ω)
    (hinv : Env.SimInvariantEC_m68D D Δ Γ [] Ω₀) :
    ∃ Ω', Reorg D Δ Γ Ω₀ Γ Ω' ∧ Env.SimInvariantEC_m68D D Δ Γ [] Ω' ∧ Env.RealRel_m68D Ω₀ Ω' ∧
      (Env.HiddenRealized_m65D D Ω' ∧ Env.PromiseRealized_m65D D Ω' ∧
        Env.NoHidDropCurA_m363I D Δ Γ Ω') ∧ I Ω' := by
  let J : Env → Prop := fun Ω =>
    Env.SimInvariantEC_m68D D Δ Γ [] Ω ∧ I Ω ∧ Env.RealRel_m68D Ω₀ Ω
  have hJs : ∀ Ω, J Ω → Env.RealState_m68D D Δ Γ Ω := fun Ω hJ => hJ.1.realState_m68D
  have hJst : ∀ Ω Ω', J Ω → Env.RealStepClass_m75D D Δ Γ Ω Ω' → J Ω' := by
    intro Ω Ω' hJ hst
    obtain ⟨-, hinv', hrel'⟩ := hkeep Ω Ω' hJ.1 hst
    exact ⟨hinv', hI Ω Ω' hJ.1 hJ.2.1 hst, hJ.2.2.trans hrel'⟩
  have hJO : ∀ Ω, J Ω → Env.FoldOpenAt_m113C D Δ Γ Ω := fun Ω hJ => hO Ω hJ.1 hJ.2.1 hJ.2.2
  have hPO : ∀ Ω, J Ω → ∀ (i : Nat) (F : Env.FoldSite_m73D D Ω i) (P : PathElems) (a : Lifetime)
      (u : Value), a ∈ Ω.hidden → F.root.FoldedSpineAlong P → ¬ F.root.InArlArbContent P →
      u.LandNode_m62D a → Env.PromOpenR_m111C D Δ Γ Env.lt6_m97D Ω i F P a u :=
    fun Ω hJ i F P a u ha hspP harl hun =>
      ⟨fun R R' N Rrest π t Αn Γw hst hN =>
        Env.foldResAll_m111C J hJs hJst hJO _ Ω i F P a u hJ ha hun hspP harl false R R' N
          Rrest π t Αn Γw le_rfl hst (.inl hN),
       fun R R' N Rrest π t Αn Γw hst hh =>
        Env.foldResAll_m111C J hJs hJst hJO _ Ω i F P a u hJ ha hun hspP harl false R R' N
          Rrest π t Αn Γw le_rfl hst (.inr ⟨rfl, hh⟩),
       (hJO Ω hJ).botRow (hJs Ω hJ) false F ha hspP harl hun⟩
  refine Env.passStrictA_m375B (μ₅ := Env.foldedCnt_m81D) (μ₆ := Env.visShr_m81D)
    (fun Ω => Env.HiddenRealized_m65D D Ω ∧ Env.PromiseRealized_m65D D Ω ∧
      Env.NoHidDropCurA_m363I D Δ Γ Ω) I hkeep hI ?_ Ω₀ hinv h₀ (Env.RealRel_m68D.refl Ω₀)
  intro Ω hinvΩ hi hrel hn
  have hJ : J Ω := ⟨hinvΩ, hi, hrel⟩
  have hs := hinvΩ.realState_m68D
  by_cases hh : Env.HiddenRealized_m65D D Ω
  · by_cases hp : Env.PromiseRealized_m65D D Ω
    · have hd : ¬ Env.NoHidDropCurA_m363I D Δ Γ Ω := fun hd => hn ⟨hh, hp, hd⟩
      have hex : ∃ (i : Nat) (x : String) (root : Value) (P : PathElems) (a : Lifetime)
          (u : Value), i < Ω.curFrame.bindings.length ∧ Ω.bindings[i]? = some (.named x, root) ∧
          a ∈ Ω.hidden ∧ root.FoldedSpineAlong P ∧ u.LandNode_m62D a ∧
          (Value.FoldDropA_m363I D Δ (Env.hctx Γ Ω) (Env.hctx Γ Ω) root P u a ∨
            Value.ActDropA_m363I D Δ (Env.hctx Γ Ω) (Env.hctx Γ Ω) root P u a) := by
        by_contra hno
        exact hd fun i x root P a u hi' hb ha hsp hun =>
          ⟨fun hdr => hno ⟨i, x, root, P, a, u, hi', hb, ha, hsp, hun, .inl hdr⟩,
           fun hdr => hno ⟨i, x, root, P, a, u, hi', hb, ha, hsp, hun, .inr hdr⟩⟩
      obtain ⟨i, x, root, P, a, u, hi', hb, ha, hsp, hun, hdr⟩ := hex
      exact hA Ω hinvΩ hi hrel i x root P a u hi' hb ha hsp hun hdr
    · exact Env.StepLtJ_m92C.toA_m375B
        (Env.promiseSelect_m111C Env.lt6_m97D.rowLt hs hp (hPO Ω hJ))
  · exact Env.StepLtJ_m92C.toA_m375B
      (Env.hiddenCoverL_m102D Env.lt6_m97D.rowLt hs (Env.openCongL_m111C J hJs hJst hJO hJ) hh)

/-- Proof-only (round m379B): **the activated half of the pass's cover `hA` at a state**: every
    activated drop of a hidden current-frame subject on the folded spine gives a strict step of
    V1's order. -/
def Env.ActDropCover_m379B (D : BC.DeclCtx) (Δ : TyVarCtx) (Γ : BC.LftCtx) (Ω : Env) : Prop :=
  ∀ (i : Nat) (x : String) (root : Value) (P : PathElems) (a : Lifetime) (u : Value),
    i < Ω.curFrame.bindings.length → Ω.bindings[i]? = some (.named x, root) →
    a ∈ Ω.hidden → root.FoldedSpineAlong P → u.LandNode_m62D a →
    Value.ActDropA_m363I D Δ (Env.hctx Γ Ω) (Env.hctx Γ Ω) root P u a →
    Env.StepLtA_m375B Env.foldedCnt_m81D Env.visShr_m81D D Δ Γ Ω

/-- Proof-only (round m379B): **the five open shapes at an activated site** (the hypothesis `hO`
    of `Env.actDropStep_m379B` at one binding and subject): the in-content `⊥` row, the Dead-Right
    mode meeting an activated node, a nested fold (G1a), a live reservation in content, a nested
    activated node (G1b). -/
def Env.ActOpen_m379B (D : BC.DeclCtx) (Δ : TyVarCtx) (Γ : BC.LftCtx) (Ω : Env)
    (hs : Env.RealState_m68D D Δ Γ Ω) (i : Nat) (x : String) (root : Value)
    (hb : Ω.bindings[i]? = some (.named x, root)) (hi : i < Ω.curFrame.bindings.length)
    (P : PathElems) (a : Lifetime) (u : Value) : Prop :=
  ∀ (Q₀ : PathElems) (N c : Value) (τt : BC.Ty) (hQ₀ : root.FoldedSpineAlong Q₀)
    (hrN : Read root Q₀ N) (hN : Value.ActSite_m363I N c τt),
    Env.ActBotRow_m379B D Δ Γ Ω i (Env.actDSite_m379B hs hi hb hQ₀ hrN hN) P a u ∧
    Env.ActDrActRow_m379B D Δ Γ Ω i (Env.actDSite_m379B hs hi hb hQ₀ hrN hN) P u ∧
    (∀ (R : PathElems) (R' : BC.PathElems) (M : Value) (Rrest : PathElems)
      (π : List HStep_m61D) (t : BC.Ty) (Αn : BC.LftSet) (Γw : BC.LftCtx),
      Env.DescIHLtG_m379B false false
        (Env.StepLtA_m375B Env.foldedCnt_m81D Env.visShr_m81D D Δ Γ Ω) D Δ Γ Ω i
        (Env.actDSite_m379B hs hi hb hQ₀ hrN hN) P a u Rrest →
      Env.DescStateG_m379B false false D Δ Γ Ω i (Env.actDSite_m379B hs hi hb hQ₀ hrN hN) P a u
        R R' M Rrest π t Αn Γw →
      (∃ (T : String) (n : Nat) (hd : Option AdtHeader) (τs : List BC.Ty) (vs : List Value)
        (ηs : List Lifetime) (φ : Bool), M = .adt T n false hd τs vs ηs none φ) →
      Env.StepLtA_m375B Env.foldedCnt_m81D Env.visShr_m81D D Δ Γ Ω) ∧
    (∀ (R : PathElems) (R' : BC.PathElems) (M : Value) (Rrest : PathElems)
      (π : List HStep_m61D) (t : BC.Ty) (Αn : BC.LftSet) (Γw : BC.LftCtx),
      Env.DescIHLtG_m379B false false
        (Env.StepLtA_m375B Env.foldedCnt_m81D Env.visShr_m81D D Δ Γ Ω) D Δ Γ Ω i
        (Env.actDSite_m379B hs hi hb hQ₀ hrN hN) P a u Rrest →
      Env.DescStateG_m379B false false D Δ Γ Ω i (Env.actDSite_m379B hs hi hb hQ₀ hrN hN) P a u
        R R' M Rrest π t Αn Γw → M.HoldsLiveRes →
      Env.StepLtA_m375B Env.foldedCnt_m81D Env.visShr_m81D D Δ Γ Ω) ∧
    (∀ (R : PathElems) (R' : BC.PathElems) (M : Value) (Rrest : PathElems)
      (π : List HStep_m61D) (t : BC.Ty) (Αn : BC.LftSet) (Γw : BC.LftCtx),
      Env.DescIHLtG_m379B false false
        (Env.StepLtA_m375B Env.foldedCnt_m81D Env.visShr_m81D D Δ Γ Ω) D Δ Γ Ω i
        (Env.actDSite_m379B hs hi hb hQ₀ hrN hN) P a u Rrest →
      (∀ t', sizeOf t' < sizeOf t → Env.DescIHG_m379B false false
        (Env.StepLtA_m375B Env.foldedCnt_m81D Env.visShr_m81D D Δ Γ Ω) D Δ Γ Ω i
        (Env.actDSite_m379B hs hi hb hQ₀ hrN hN) P a u Rrest t') →
      Env.DescStateG_m379B false false D Δ Γ Ω i (Env.actDSite_m379B hs hi hb hQ₀ hrN hN) P a u
        R R' M Rrest π t Αn Γw → M.IsActNode_m379B →
      Env.StepLtA_m375B Env.foldedCnt_m81D Env.visShr_m81D D Δ Γ Ω)

/-- **The activated half of the pass's cover from the five open shapes** (proved:
    `Env.actDropStep_m379B` at every binding and subject). -/
theorem Env.actDropCover_m379B {Δ : TyVarCtx} {Γ : BC.LftCtx} {Ω : Env}
    (hs : Env.RealState_m68D D Δ Γ Ω)
    (hO : ∀ (i : Nat) (x : String) (root : Value) (hb : Ω.bindings[i]? = some (.named x, root))
      (hi : i < Ω.curFrame.bindings.length) (P : PathElems) (a : Lifetime) (u : Value),
      a ∈ Ω.hidden → root.FoldedSpineAlong P → u.LandNode_m62D a →
      Env.ActOpen_m379B D Δ Γ Ω hs i x root hb hi P a u) :
    Env.ActDropCover_m379B D Δ Γ Ω :=
  fun i x root P a u hi hb ha hsp hun hdrop =>
    Env.actDropStep_m379B hs hb hi ha hsp hun hdrop (hO i x root hb hi P a u ha hsp hun)

end BorrowCheck.LLBCA

end
