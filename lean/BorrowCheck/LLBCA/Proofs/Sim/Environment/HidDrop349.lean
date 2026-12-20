module

public import BorrowCheck.LLBCA.Proofs.Sim.Environment.HidingShapesIdx119Pass
public import BorrowCheck.LLBCA.Proofs.Sim.Environment.HidingShapesOrderA375

@[expose] public section

/-! # C2-FD: the call-time pass realizes every fold drop of a hidden subject (rounds m352A H1 / H2)

Port of `Tests/M349IDropScratch.lean` §1, §2, §6 and the trigger (investigator m349I,
`reports/bc3-wI-m349.md` cp. 4–7; kernel-checked there, re-run on base425 by attacker m351C,
`reports/bc3-wC-m351.md`: ADOPT AS WRITTEN). Proof-only.

* **Target** `Env.NoHidDropCur_m349I`: no landing node of a hidden lifetime on a current-frame
  named binding's folded spine out of activated content has a fold drop on its path
  (`Value.FoldDrop_m70D`: the folded field's view reflects the hidden lifetime along the spine, the
  declared field type does not and passes a hiding shape there — `resAct` at a live header, `bot`,
  …). It is the E3 mechanism the former hidden half of the pass missed (its descent started from
  `¬ LandedAt`, and an E3 slot is "landed" by `BelowBotD`).
* **Cover** `Env.hidDropStep_m349I`: the EXISTING promise descent (the tail of
  `Env.promiseSelect_m111C` with the pair replaced by the subject): no new step class, relation or
  keep lemma. `Env.hidDropStepJ_m349I`: as a step of the pass.
* **What it gives**: `.syn` (every hidden current-frame landing subject is off spine, in activated
  content or chain-landed), `.hiddenRealized` (the old hidden half), `.entry` (the caller-side
  projection at a call: the current-frame half of the stored clause `Env.OuterNFSyn_m349I` at the
  callee's entry, round H3); the trigger `Env.noHidDropCur_trigger_m349I` (any header typing).
* **The pass** (round H2): `Env.passStrict_m349I` (since round m375B, V1-R2, the pass runs over
  V1's 7-component order instead: `Env.passStrictA_m375B`, `HidingShapesOrderA375.lean`),
  `Env.callRealizeAtI_m349I` (round m119D's pass,
  same hypotheses, goal `HiddenRealized ∧ PromiseRealized ∧ NoHidDropCur`), and its consumers'
  form `Env.CallRealizeECIN_m352A` (`Env.CallRealizeECI_m119D` with the extra output),
  `Env.callRealizeAtIN_m352A`, `Env.callRealizeN_m352A` (round m119D's `Env.callRealize_m119D`
  with the extra output), threaded to `Env.SimInvariant.callRealize_m106I`.

The stored clause's half that B8 reads is in `Call/Frame/OuterNFSyn349.lean` (lower in the import
graph). -/

namespace BorrowCheck.LLBCA

variable {D : BC.DeclCtx}

/-! ## The target and its cover (existing promise descent) -/

/-- Proof-only (m349I, C2-FD): **no fold drop of a hidden subject in the current frame**: no landing
    node `u` of a hidden lifetime `a`, on a current-frame named binding's folded spine out of
    activated content, has a fold drop on its path. -/
def Env.NoHidDropCur_m349I (D : BC.DeclCtx) (Δ : TyVarCtx) (Γ : BC.LftCtx) (Ω : Env) : Prop :=
  ∀ (i : Nat) (x : String) (root : Value) (P : PathElems) (a : Lifetime) (u : Value),
    i < Ω.curFrame.bindings.length → Ω.bindings[i]? = some (.named x, root) →
    a ∈ Ω.hidden → root.FoldedSpineAlong P → ¬ root.InArlArbContent P → u.LandNode_m62D a →
    ¬ Value.FoldDrop_m70D D Δ (Env.hctx Γ Ω) (Env.hctx Γ Ω) root P u a

/-- **The cover of C2-FD (proved from the existing promise descent)**: a fold drop of a hidden
    subject on a current-frame folded spine out of activated content gives a composite restricted
    step lowering `lt`, given the promise half's open parts at the state (what the proved pass
    supplies at every state of its run, `Env.callRealizeAtI_m119D`: `Env.foldResAll_m111C` and
    `FoldOpenAt_m113C.botRow`). Same proof as the tail of `Env.promiseSelect_m111C`. -/
theorem Env.hidDropStep_m349I {Δ : TyVarCtx} {Γ : BC.LftCtx} {Ω : Env}
    {lt : Env → Env → Prop} (hlt : Env.RowLt_m89A D Δ Γ lt) (hs : Env.RealState_m68D D Δ Γ Ω)
    (hO : ∀ (i : Nat) (F : Env.FoldSite_m73D D Ω i) (P : PathElems) (a : Lifetime) (u : Value),
      a ∈ Ω.hidden → F.root.FoldedSpineAlong P → ¬ F.root.InArlArbContent P →
      u.LandNode_m62D a → Env.PromOpenR_m111C D Δ Γ lt Ω i F P a u)
    {i : Nat} {x : String} {root : Value} {P : PathElems} {a : Lifetime} {u : Value}
    (hi : i < Ω.curFrame.bindings.length) (hb : Ω.bindings[i]? = some (.named x, root))
    (ha : a ∈ Ω.hidden) (hsp : root.FoldedSpineAlong P) (harl : ¬ root.InArlArbContent P)
    (hun : u.LandNode_m62D a)
    (hdrop : Value.FoldDrop_m70D D Δ (Env.hctx Γ Ω) (Env.hctx Γ Ω) root P u a) :
    Env.RealDecL_m89A D Δ Γ lt Ω := by
  obtain ⟨F, Rrest, π, Γw, hroot, hst⟩ := Env.descSeedC_m89A hs hb hi hsp hdrop
  subst hroot
  have hmem : (BC.Binder.named F.x, F.root) ∈ Ω.bindings := List.mem_of_getElem? F.hget
  have hrd : Read F.root P u := by
    obtain ⟨-, -, hP, hsp', -⟩ := hst
    rw [hP]
    exact F.hrK.append (.fieldAdt rfl (List.getElem?_eq_getElem F.hk) rfl hsp'.read_m73D)
  have hwfu := Value.WellFormed.read_at_spine hrd (hs.1.bindingsWf _ hmem) hsp
  exact Env.descendC_m89A hs F
    (Env.promOpenR_m111C hlt hs F ha hsp hun (hO i F _ a u ha hsp harl hun)) hsp harl hun
    (fun hnr => Value.endNode_m73D hwfu hun hnr) _ Rrest rfl _ F.τk rfl [] [] F.fld π (F.ΑD Δ Γ) Γw
    hst

/-- **…as a step of the pass at the order of round m92C** (the instance the pass uses). -/
theorem Env.hidDropStepJ_m349I {Δ : TyVarCtx} {Γ : BC.LftCtx} {Ω : Env}
    (hs : Env.RealState_m68D D Δ Γ Ω)
    (hO : ∀ (i : Nat) (F : Env.FoldSite_m73D D Ω i) (P : PathElems) (a : Lifetime) (u : Value),
      a ∈ Ω.hidden → F.root.FoldedSpineAlong P → ¬ F.root.InArlArbContent P →
      u.LandNode_m62D a → Env.PromOpenR_m111C D Δ Γ Env.lt6_m97D Ω i F P a u)
    (hn : ¬ Env.NoHidDropCur_m349I D Δ Γ Ω) :
    Env.StepJ_m92C Env.foldedCnt_m81D Env.visShr_m81D D Δ Γ Ω := by
  have hex : ∃ (i : Nat) (x : String) (root : Value) (P : PathElems) (a : Lifetime) (u : Value),
      i < Ω.curFrame.bindings.length ∧ Ω.bindings[i]? = some (.named x, root) ∧
      a ∈ Ω.hidden ∧ root.FoldedSpineAlong P ∧ ¬ root.InArlArbContent P ∧ u.LandNode_m62D a ∧
      Value.FoldDrop_m70D D Δ (Env.hctx Γ Ω) (Env.hctx Γ Ω) root P u a := by
    by_contra hno
    exact hn fun i x root P a u hi hb ha hsp harl hun hd =>
      hno ⟨i, x, root, P, a, u, hi, hb, ha, hsp, harl, hun, hd⟩
  obtain ⟨i, x, root, P, a, u, hi, hb, ha, hsp, harl, hun, hd⟩ := hex
  exact Env.StepLtJ_m92C.toStepJ
    (Env.hidDropStep_m349I Env.lt6_m97D.rowLt hs hO hi hb ha hsp harl hun hd)

/-! ## What the target gives: every hidden current-frame subject is landed syntactically -/

/-- **Under C2-FD every hidden landing subject of the current frame is off spine, in activated
    content, or chain-landed** — never landed by `BelowBotD` alone (the E3 mechanism). By (V)
    (`SpineTo_m62D.seesOrDropIn_m76D`): the root's own view reflects the lifetime (then the hiding
    chain lands it, `Env.seesHiddenLanded_m67D`) or a fold drop exists (excluded by the target). -/
theorem Env.NoHidDropCur_m349I.syn {Δ : TyVarCtx} {Γ : BC.LftCtx} {Ω : Env} {ad : Bool}
    (hwf : Env.WellFormed D Δ Γ Ω ad) (hhw : Env.HiddenWf Γ Ω) (hup : Env.UpWf Γ Ω)
    (h : Env.NoHidDropCur_m349I D Δ Γ Ω) {i : Nat} {x : String} {root : Value} {P : PathElems}
    {a : Lifetime} (hi : i < Ω.curFrame.bindings.length)
    (hb : Ω.bindings[i]? = some (.named x, root)) (hsub : root.LandSubjectAt P a)
    (ha : a ∈ Ω.hidden) :
    ¬ root.FoldedSpineAlong P ∨ root.InArlArbContent P ∨ root.InsideFoldedHidingChainAlong Ω P a := by
  by_cases hsp : root.FoldedSpineAlong P
  · by_cases harl : root.InArlArbContent P
    · exact .inr (.inl harl)
    · refine .inr (.inr ?_)
      have hmem : (BC.Binder.named x, root) ∈ Ω.bindings := List.mem_of_getElem? hb
      have hah : root.AnchorsHidden := hhw.2.2.2 _ root hmem
      obtain ⟨u, hr, hn⟩ := hsub.node_m62D
      obtain ⟨π, hπ⟩ := SpineTo_m62D.of_spine hr hsp harl hah
      rcases hπ.seesOrDropIn_m76D hwf.declsWf hn (hwf.bindingsWf _ hmem) hah (BC.Ctx.Le.refl _) with
        ⟨hs, -⟩ | hdrop
      · exact Env.seesHiddenLanded_m67D (D := D) hhw hup i x root u P π a hb hπ hn ha hs
      · exact absurd hdrop.toFoldDrop (h i x root P a u hi hb ha hsp harl hn)
  · exact .inl hsp

/-- **C2-FD gives the hidden half of the old goal**: `Env.HiddenRealized_m65D`. -/
theorem Env.NoHidDropCur_m349I.hiddenRealized {Δ : TyVarCtx} {Γ : BC.LftCtx} {Ω : Env} {ad : Bool}
    (hwf : Env.WellFormed D Δ Γ Ω ad) (hhw : Env.HiddenWf Γ Ω) (hup : Env.UpWf Γ Ω)
    (h : Env.NoHidDropCur_m349I D Δ Γ Ω) : Env.HiddenRealized_m65D D Ω :=
  fun i x root P a hb hsub hi ha => by
    rcases h.syn hwf hhw hup hi hb hsub ha with h1 | h3 | h4
    · exact .inl h1
    · exact .inr (.inr (.inl h3))
    · exact .inr (.inr (.inr h4))

/-- **The call-entry projection (caller side)**: under C2-FD, a caller current-frame landing
    subject of a lifetime NOT frozen in the callee's context `Γ.freeze` (= caller-live ∪
    caller-frozen) is hidden (validity: live or hidden), hence syntactically landed — the
    current-frame half of `Env.OuterNFSyn_m349I` at the callee's entry (the push moves these
    bindings below the new frame unchanged; round H3). -/
theorem Env.NoHidDropCur_m349I.entry {Δ : TyVarCtx} {Γ : BC.LftCtx} {Ω : Env} {ad : Bool}
    (hwf : Env.WellFormed D Δ Γ Ω ad) (hhw : Env.HiddenWf Γ Ω) (hup : Env.UpWf Γ Ω)
    (h : Env.NoHidDropCur_m349I D Δ Γ Ω) {i : Nat} {x : String} {root : Value} {P : PathElems}
    {a : Lifetime} (hi : i < Ω.curFrame.bindings.length)
    (hb : Ω.bindings[i]? = some (.named x, root)) (hsub : root.LandSubjectAt P a)
    (hlive : a ∈ Γ.live ∨ a ∈ Ω.hidden) (hnf : a ∉ Γ.freeze.frozen) :
    ¬ root.FoldedSpineAlong P ∨ root.InArlArbContent P ∨ root.InsideFoldedHidingChainAlong Ω P a := by
  have ha : a ∈ Ω.hidden := by
    rcases hlive with hl | hh
    · exact absurd (Finset.mem_union_left _ hl) (by simpa [BC.LftCtx.freeze] using hnf)
    · exact hh
  exact h.syn hwf hhw hup hi hb hsub ha

/-- **The C2-FD trigger, any shape** (A5: loan node + Dead-Right crossing, MutableLoan-Right- or
    RightForget-typed headers, …): a hidden landing subject of the current frame on the folded
    spine, out of activated content and not chain-landed makes `Env.NoHidDropCur_m349I` fail —
    whatever typed the header — so the pass steps there (`Env.hidDropStepJ_m349I` / the third cover
    of `Env.callRealizeAtI_m349I`). -/
theorem Env.noHidDropCur_trigger_m349I {Δ : TyVarCtx} {Γ : BC.LftCtx} {Ω : Env} {ad : Bool}
    (hwf : Env.WellFormed D Δ Γ Ω ad) (hhw : Env.HiddenWf Γ Ω) (hup : Env.UpWf Γ Ω)
    {i : Nat} {x : String}
    {root : Value} {P : PathElems} {a : Lifetime} (hi : i < Ω.curFrame.bindings.length)
    (hb : Ω.bindings[i]? = some (.named x, root)) (hsub : root.LandSubjectAt P a)
    (ha : a ∈ Ω.hidden) (hsp : root.FoldedSpineAlong P) (harl : ¬ root.InArlArbContent P)
    (hnc : ¬ root.InsideFoldedHidingChainAlong Ω P a) : ¬ Env.NoHidDropCur_m349I D Δ Γ Ω := by
  intro h
  rcases h.syn hwf hhw hup hi hb hsub ha with h1 | h3 | h4
  · exact h1 hsp
  · exact harl h3
  · exact hnc h4

/-! ## The call-time pass with the goal extended by `NoHidDropCur` (round H2) -/

/-- **The pass from a strict cover for ANY goal `G`** (round m119D's
    `Env.callRealizeECI_of_order_m119D` with the goal abstracted; same proof). -/
theorem Env.passStrict_m349I {μ₅ μ₆ : Env → Nat} {Δ : TyVarCtx} {Γ : BC.LftCtx} {Ω₀ : Env}
    (G I : Env → Prop) (hkeep : Env.RealStepKeeps_m76D D Δ Γ)
    (hI : ∀ Ω Ω', Env.SimInvariantEC_m68D D Δ Γ [] Ω → I Ω →
      Env.RealStepClass_m75D D Δ Γ Ω Ω' → I Ω')
    (hcov : ∀ Ω, Env.SimInvariantEC_m68D D Δ Γ [] Ω → I Ω → Env.RealRel_m68D Ω₀ Ω → ¬ G Ω →
      Env.StepLtJ_m92C μ₅ μ₆ D Δ Γ Ω) :
    ∀ Ω, Env.SimInvariantEC_m68D D Δ Γ [] Ω → I Ω → Env.RealRel_m68D Ω₀ Ω →
      ∃ Ω', Reorg D Δ Γ Ω Γ Ω' ∧ Env.SimInvariantEC_m68D D Δ Γ [] Ω' ∧
        Env.RealRel_m68D Ω₀ Ω' ∧ G Ω' ∧ I Ω' := by
  intro Ω
  induction Ω using (Env.realLtJ_m92C.wf μ₅ μ₆).induction with
  | _ Ω ih =>
      intro hinvΩ hi hrel
      by_cases hg : G Ω
      · exact ⟨Ω, .refl, hinvΩ, hrel, hg, hi⟩
      · obtain ⟨Ω₁, hst, hlt⟩ := hcov Ω hinvΩ hi hrel hg
        obtain ⟨hr, hinv₁, hrel₁, hi₁⟩ := hkeep.transGenI_m92C hI hst hinvΩ hi
        obtain ⟨Ω₂, hr₂, hinv₂, hrel₂, hg₂, hi₂⟩ := ih Ω₁ hlt hinv₁ hi₁ (hrel.trans hrel₁)
        exact ⟨Ω₂, hr.trans hr₂, hinv₂, hrel₂, hg₂, hi₂⟩

/-- **H2's pass (C2-FD)**: round m119D's `Env.callRealizeAtI_m119D` (same hypotheses: the keep
    theorem, the side invariant, the open parts `FoldOpenAt_m113C` along the run) with the goal
    `HiddenRealized ∧ PromiseRealized ∧ NoHidDropCur`: the third cover is `Env.hidDropStep_m349I`
    with the promise half's open parts built exactly as m119D builds them. Round m375B (V1-R2):
    termination over V1's 7-component order (`Env.passStrictA_m375B`, `openNodesA` last); each
    cover's strict step of round m92C's order is one of V1's (`Env.StepLtJ_m92C.toA_m375B`). -/
theorem Env.callRealizeAtI_m349I {Δ : TyVarCtx} {Γ : BC.LftCtx} {Ω₀ : Env} (I : Env → Prop)
    (hkeep : Env.RealStepKeeps_m76D D Δ Γ)
    (hI : ∀ Ω Ω', Env.SimInvariantEC_m68D D Δ Γ [] Ω → I Ω →
      Env.RealStepClass_m75D D Δ Γ Ω Ω' → I Ω') (h₀ : I Ω₀)
    (hO : ∀ Ω, Env.SimInvariantEC_m68D D Δ Γ [] Ω → I Ω → Env.RealRel_m68D Ω₀ Ω →
      Env.FoldOpenAt_m113C D Δ Γ Ω) (hinv : Env.SimInvariantEC_m68D D Δ Γ [] Ω₀) :
    ∃ Ω', Reorg D Δ Γ Ω₀ Γ Ω' ∧ Env.SimInvariantEC_m68D D Δ Γ [] Ω' ∧ Env.RealRel_m68D Ω₀ Ω' ∧
      (Env.HiddenRealized_m65D D Ω' ∧ Env.PromiseRealized_m65D D Ω' ∧
        Env.NoHidDropCur_m349I D Δ Γ Ω') ∧ I Ω' := by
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
      Env.NoHidDropCur_m349I D Δ Γ Ω) I hkeep hI ?_ Ω₀ hinv h₀ (Env.RealRel_m68D.refl Ω₀)
  intro Ω hinvΩ hi hrel hn
  have hJ : J Ω := ⟨hinvΩ, hi, hrel⟩
  have hs := hinvΩ.realState_m68D
  by_cases hh : Env.HiddenRealized_m65D D Ω
  · by_cases hp : Env.PromiseRealized_m65D D Ω
    · have hd : ¬ Env.NoHidDropCur_m349I D Δ Γ Ω := fun hd => hn ⟨hh, hp, hd⟩
      have hex : ∃ (i : Nat) (x : String) (root : Value) (P : PathElems) (a : Lifetime) (u : Value),
          i < Ω.curFrame.bindings.length ∧ Ω.bindings[i]? = some (.named x, root) ∧
          a ∈ Ω.hidden ∧ root.FoldedSpineAlong P ∧ ¬ root.InArlArbContent P ∧ u.LandNode_m62D a ∧
          Value.FoldDrop_m70D D Δ (Env.hctx Γ Ω) (Env.hctx Γ Ω) root P u a := by
        by_contra hno
        exact hd fun i x root P a u hi' hb ha hsp harl hun hdr =>
          hno ⟨i, x, root, P, a, u, hi', hb, ha, hsp, harl, hun, hdr⟩
      obtain ⟨i, x, root, P, a, u, hi', hb, ha, hsp, harl, hun, hdr⟩ := hex
      exact Env.StepLtJ_m92C.toA_m375B
        (Env.hidDropStep_m349I Env.lt6_m97D.rowLt hs (hPO Ω hJ) hi' hb ha hsp harl hun hdr)
    · exact Env.StepLtJ_m92C.toA_m375B
        (Env.promiseSelect_m111C Env.lt6_m97D.rowLt hs hp (hPO Ω hJ))
  · exact Env.StepLtJ_m92C.toA_m375B
      (Env.hiddenCoverL_m102D Env.lt6_m97D.rowLt hs (Env.openCongL_m111C J hJs hJst hJO hJ) hh)

/-- Proof-only (round m352A, H2): **`Env.CallRealizeECI_m119D` with the C2-FD target at the
    realized state** (`Env.NoHidDropCur_m349I`, the last conjunct). -/
def Env.CallRealizeECIN_m352A (D : BC.DeclCtx) (Δ : TyVarCtx) (Γ : BC.LftCtx) (I : Env → Prop)
    (Ω : Env) : Prop :=
  Env.SimInvariantEC_m68D D Δ Γ [] Ω →
  ∃ Ω', Reorg D Δ Γ Ω Γ Ω' ∧ Env.SimInvariantEC_m68D D Δ Γ [] Ω' ∧
    Env.HiddenRealized_m65D D Ω' ∧ Env.PromiseRealized_m65D D Ω' ∧
    Ω'.toBC = Ω.toBC ∧ Ω'.hidden = Ω.hidden ∧ Ω'.anchors = Ω.anchors ∧
    Ω'.outFrames = Ω.outFrames ∧
    (∀ L Φ : Nat → Finset Lifetime, Env.P3D D L Φ Ω → Env.P3D D L Φ Ω') ∧
    (∀ L Φ : Nat → Finset Lifetime, Env.TrackedUncrossableX D L Φ Ω →
      Env.TrackedUncrossableX D L Φ Ω') ∧
    I Ω' ∧ Env.NoHidDropCur_m349I D Δ Γ Ω'

/-- Forgetting the C2-FD target. -/
theorem Env.CallRealizeECIN_m352A.toECI {Δ : TyVarCtx} {Γ : BC.LftCtx} {I : Env → Prop}
    {Ω : Env} (h : Env.CallRealizeECIN_m352A D Δ Γ I Ω) : Env.CallRealizeECI_m119D D Δ Γ I Ω := by
  intro hinv
  obtain ⟨Ω', hr, hinv', hh, hp, hto, hhid, hanc, hout, hP3, hX, hi, -⟩ := h hinv
  exact ⟨Ω', hr, hinv', hh, hp, hto, hhid, hanc, hout, hP3, hX, hi⟩

/-- **The realization pass over the open parts in the consumers' form, with the C2-FD target**
    (round m352A, H2): `Env.callRealizeAtI_m349I` with its relation unpacked as in
    `Env.callRealizeECI_of_order_m119D` (P3D and P3-X across `Ω'.outFrames = Ω.outFrames`). -/
theorem Env.callRealizeAtIN_m352A {Δ : TyVarCtx} {Γ : BC.LftCtx} {Ω₀ : Env} (I : Env → Prop)
    (hkeep : Env.RealStepKeeps_m76D D Δ Γ)
    (hI : ∀ Ω Ω', Env.SimInvariantEC_m68D D Δ Γ [] Ω → I Ω →
      Env.RealStepClass_m75D D Δ Γ Ω Ω' → I Ω') (h₀ : I Ω₀)
    (hO : ∀ Ω, Env.SimInvariantEC_m68D D Δ Γ [] Ω → I Ω → Env.RealRel_m68D Ω₀ Ω →
      Env.FoldOpenAt_m113C D Δ Γ Ω) :
    Env.CallRealizeECIN_m352A D Δ Γ I Ω₀ := by
  intro hinv
  obtain ⟨Ω', hr, hinv', hrel, ⟨hh, hp, hnd⟩, hi'⟩ := Env.callRealizeAtI_m349I I hkeep hI h₀ hO hinv
  obtain ⟨hto, hhid, hanc, hout, -⟩ := hrel
  exact ⟨Ω', hr, hinv', hh, hp, hto, hhid, hanc, hout,
    fun _ _ hP3 => hP3.of_outFrames_eq hout
      (Env.ChainSubTuD.of_perm (fun a => by rw [hhid]) fun q => by rw [hanc]),
    fun _ _ hX => hX.of_outFrames_eq hout, hi', hnd⟩

/-- **The realization pass before a call with the C2-FD target** (round m352A, H2): round
    m119D's `Env.callRealize_m119D` (same hypotheses: the two pure-BC replay facts and
    `Env.FoldOpen_m116C`) returning `Env.NoHidDropCur_m349I` at the realized state too. -/
theorem Env.callRealizeN_m352A {Δ : TyVarCtx} {Γ : BC.LftCtx} {Ω₀ : Env}
    (hA : BC.ForgetReplayStruct_m101C D Δ.toBC) (hS : BC.CoreReplayWF_m91D D Δ.toBC)
    (hO : ∀ Ω, Env.SimInvariantEC_m68D D Δ Γ [] Ω → Env.RealRel_m68D Ω₀ Ω →
      Env.FoldOpen_m116C D Δ Γ Ω) :
    Env.CallRealizeECIN_m352A D Δ Γ (Env.VarBack_m119D Ω₀) Ω₀ :=
  Env.callRealizeAtIN_m352A (Env.VarBack_m119D Ω₀) Env.realStepKeeps_m76D_m119D
    (fun _ _ _ hi hst => hi.trans hst.varBack_m119D) (Env.VarBack_m119D.refl Ω₀)
    (fun Ω hinv _ hrel =>
      ((hO Ω hinv hrel).toM113C_m116C hinv.realState_m68D hA hS).toAt_m113C hinv.realState_m68D)

end BorrowCheck.LLBCA

end
