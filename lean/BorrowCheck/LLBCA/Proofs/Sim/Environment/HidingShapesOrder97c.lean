module

public import BorrowCheck.LLBCA.Proofs.Sim.Environment.HidingShapesOrder97b

@[expose] public section

/-! # The open field `fold` for both halves, and the realization pass on the single order
(round m97D, U4 + U5)

`reports/bc3-wD-m97.md`, plan U4 / U5 of `reports/bc3-wC-m92.md` (statements S4, S5).

* **S4** (`Env.foldFieldAll_m93`): at every promise-descent state (no `⊥` closure) whose node is
  a nested folded ADT, at every state of the run, a composite restricted step lowers round m92C's
  order `Env.lt6_m97D`. By strong induction on the rest of the subject's path, over all states:
  round m87D's dispatch (`Env.foldDispatch_m87D` at `c = false`: Subtype-Bot is the `⊥` row) at
  structures and at the other rules; Subtype-Adt at a fold that is not a structure is the header
  retarget (`Env.descTAJ_m97D`, order-neutral), after which the carried state
  (`Env.retargetCarry_m93`) starts the promise descent (`Env.descendC_m89A`) at the retargeted
  state with a strictly shorter rest of the path, its open case `fold` being the induction
  hypothesis; the composite step is lowering (`Env.RealDecL_m89A.afterNeutralJ_m97D`). The open
  parts at each state are the explicit structure `Env.FoldOpen_m97D` (`HideNt`, `res`, the
  index fact of the `⊥` row).
* The hidden half's `fold` (`Env.OpenCongL_m89A.fold`, a state carrying the `⊥` closure, an
  unlanded subject) and the promise half's `fold` (`Env.PromOpen_m89A.fold`) are both S4.
* **S5** (`Env.callRealize_m97D`): the realization pass before a call reaches
  `HiddenRealized ∧ PromiseRealized` (`Env.CallRealizeEC_m68D`), over the single order, with a
  side invariant `I` kept abstract (round m92C's `Env.callRealizeEC_of_order_m92C`) and every
  remaining open part an explicitly named hypothesis. -/

namespace BorrowCheck.LLBCA

open BorrowCheck.LLBCA.HidingShapes

variable {D : BC.DeclCtx}

/-! ## The open parts of the `fold` field at one state -/

/-- Proof-only (round m97D): **the open parts that the `fold` field still needs at a state**
    (not proved; each field is an explicit hypothesis of the pass, `Env.callRealize_m97D`):
    * `hideNt` — round m81D's residual obligation `Env.HideNt_m81D` (at a folded structure on a
      current-frame folded spine, its fields are typed at every index, or a step of the pass
      exists). Verdict: TRUE-argued; reduced (round m91D, `Env.hideNtWF_m91D`, since removed)
      to four named hypotheses:`BC.ForgetReplayAdt_m91D` (UNKNOWN at enums), `BC.CoreReplayWF_m91D`
      (TRUE-argued), `Env.StoredUnc_m91D` (corner c2, UNKNOWN), `Env.FoldTyUnc_m91D` (corner
      c3, UNKNOWN);
    * `res` — a live reservation on the path of a promise-descent state (no `⊥` closure) gives a
      step of the pass. Verdict: TRUE-argued (round m89A: the rows of round m78A's reservation
      mode, D-RES and the content descent; that mode is stated for the state with the `⊥`
      closure and `¬ LandedAt`, so a twin without them is owed);
    * `botIdx` — the index fact of the `⊥` row (`Env.BotIndex_m89A`). Verdict: TRUE on crates
      PAB2C / PDR / PNF (round m89A), UNKNOWN in general (the O1 shape of round m76D: below a
      visible shared loan typed at a longer lifetime, the derivation's index and the value's
      differ). -/
structure Env.FoldOpen_m97D (D : BC.DeclCtx) (Δ : TyVarCtx) (Γ : BC.LftCtx) (Ω : Env) :
    Prop where
  hideNt : Env.HideNt_m81D D Δ Γ Ω
  res : ∀ (i : Nat) (F : Env.FoldSite_m73D D Ω i) (P : PathElems) (a : Lifetime) (u : Value),
    a ∈ Ω.hidden → F.root.FoldedSpineAlong P → ¬ F.root.InArlArbContent P →
    u.LandNode_m62D a →
    ∀ (R : PathElems) (R' : BC.PathElems) (N : Value) (Rrest : PathElems)
      (π : List HStep_m61D) (t : BC.Ty) (Αn : BC.LftSet) (Γw : BC.LftCtx),
      Env.DescStateC_m89A false false D Δ Γ Ω i F P a u R R' N Rrest π t Αn Γw →
      N.HoldsLiveRes → Env.RealDecL_m89A D Δ Γ Env.lt6_m97D Ω
  botIdx : ∀ (i : Nat) (F : Env.FoldSite_m73D D Ω i) (P : PathElems) (a : Lifetime)
    (u : Value), a ∈ Ω.hidden → F.root.FoldedSpineAlong P → ¬ F.root.InArlArbContent P →
    u.LandNode_m62D a → Env.BotIndex_m89A D Δ Γ Ω i F P a u

/-- The rest of the path of a descent state is a suffix of the rest at its seed. -/
theorem Env.DescStateC_m89A.rrest_le_m97D {b c : Bool} {Δ : TyVarCtx} {Γ : BC.LftCtx} {Ω : Env}
    {i : Nat} {F : Env.FoldSite_m73D D Ω i} {P : PathElems} {a : Lifetime} {u : Value}
    {R : PathElems} {R' : BC.PathElems} {N : Value} {Rrest : PathElems} {π : List HStep_m61D}
    {t : BC.Ty} {Αn : BC.LftSet} {Γw : BC.LftCtx}
    (hst : Env.DescStateC_m89A b c D Δ Γ Ω i F P a u R R' N Rrest π t Αn Γw) {Rf : PathElems}
    (hP : P = F.Q₀ ++ .field F.k :: Rf) : Rrest.length ≤ Rf.length := by
  obtain ⟨-, -, hP', -⟩ := hst
  rw [hP] at hP'
  have he : Rf = R ++ Rrest := by simpa using hP'
  rw [he, List.length_append]
  omega

/-! ## S4 -/

/-- **S4 — the open field `fold` at every state of the run** (proved, round m97D, from the open
    parts `Env.FoldOpen_m97D` at every state satisfying an invariant `I` that gives
    `Env.RealState_m68D` and is kept by the restricted classes). At a promise-descent state
    (round m89A's `Env.DescStateC_m89A false false`) of a hidden subject whose path lies on the
    root's folded spine out of activated content, whose node is a nested folded ADT, a composite
    restricted step lowers the order `Env.lt6_m97D`. By strong induction on the rest of the
    path: structures by round m87D's dispatch (`Env.foldStructAt_m87D`); other folds by the
    dispatch with Subtype-Adt answered by the header retarget (order-neutral), the carried state
    (`Env.retargetCarry_m93`, strictly shorter rest) and the promise descent at the retargeted
    state, whose open case `fold` is the induction hypothesis. Replaces round m87D's residue
    `Env.RetargetNext_m87D` (deleted). -/
theorem Env.foldFieldAll_m93 {Δ : TyVarCtx} {Γ : BC.LftCtx} (I : Env → Prop)
    (hIs : ∀ Ω, I Ω → Env.RealState_m68D D Δ Γ Ω)
    (hIst : ∀ Ω Ω', I Ω → Env.RealStepClass_m75D D Δ Γ Ω Ω' → I Ω')
    (hO : ∀ Ω, I Ω → Env.FoldOpen_m97D D Δ Γ Ω) :
    ∀ (m : Nat) (Ω : Env) (i : Nat) (F : Env.FoldSite_m73D D Ω i) (P : PathElems)
      (a : Lifetime) (u : Value) (R : PathElems) (R' : BC.PathElems) (N : Value)
      (Rrest : PathElems) (π : List HStep_m61D) (t : BC.Ty) (Αn : BC.LftSet) (Γw : BC.LftCtx),
      I Ω → Rrest.length ≤ m → a ∈ Ω.hidden → u.LandNode_m62D a →
      F.root.FoldedSpineAlong P → ¬ F.root.InArlArbContent P →
      Env.DescStateC_m89A false false D Δ Γ Ω i F P a u R R' N Rrest π t Αn Γw →
      (∃ (T : String) (n : Nat) (hd : Option AdtHeader) (τs : List BC.Ty) (vs : List Value)
        (ηs : List Lifetime) (φ : Bool), N = .adt T n false hd τs vs ηs none φ) →
      Env.RealDecL_m89A D Δ Γ Env.lt6_m97D Ω := by
  intro m
  induction m using Nat.strong_induction_on with
  | _ m ihm =>
  intro Ω i F P a u R R' N Rrest π t Αn Γw hI hm ha hun hspP harl hst hN
  have hs := hIs Ω hI
  have hOΩ := hO Ω hI
  obtain ⟨T, n, hd, τs, vs, ηs, φ, rfl⟩ := hN
  obtain ⟨hpath, hread, -⟩ := id hst
  obtain ⟨hnwf, -⟩ := Env.nestedNode_wf_m75D hs F.hget F.hQ F.hrK F.hk hpath hread
  obtain ⟨T_d, hT, hcons, -⟩ := hnwf
  have hbi : false = false → Env.BotRowB_m111C false Env.lt6_m97D D Δ Γ Ω i F P a u :=
    fun _ => Env.BotIndexB_m102D.toRow_m111C Env.lt6_m97D.rowLt hs F hspP harl hun
      (hOΩ.botIdx i F P a u ha hspP harl hun)
  by_cases hstr : T_d.IsStruct_m87D
  · exact Env.foldStructAt_m87D hs hOΩ.hideNt.toAt_m113C F hspP harl hun hbi hst hT hstr
  obtain ⟨αs, θ, rfl⟩ : ∃ αs θ, hd = some (αs, θ) := by
    rcases hd with _ | ⟨αs, θ⟩
    · exact absurd (hcons.mpr rfl) (by simp)
    · exact ⟨αs, θ, rfl⟩
  refine Env.foldDispatch_m87D hs hOΩ.hideNt.toAt_m113C F hspP harl hun hbi
    ?_ _ t rfl R R' π Αn Γw hst
  intro R₁ R₁' π₁ Αn₁ Γw₁ αs' τs' T_d₂ hst₁ hT₂ hlenα hα hlenτ hτ hcall hw'
  /- the header retarget: an order-neutral step -/
  obtain ⟨Ω₂, hneu, hs₂, hrel₂, hcur₂, root', hget₂, hw⟩ :=
    Env.descTAJ_m97D hs F hst₁ hT₂ hlenα hα hlenτ hτ hcall hw'
  have hI₂ : I Ω₂ := hIst Ω Ω₂ hI hneu.1
  /- the carried state at the retargeted state -/
  obtain ⟨hsp₂, harl₂, F', Rf', π', Γk, hroot', hPf, hlen', hst'⟩ :=
    Env.retargetCarry_m93 hs F hst₁ hun hspP harl hs₂ hrel₂ hcur₂ hget₂ hw
  rw [← hroot'] at hsp₂ harl₂
  have ha₂ : a ∈ Ω₂.hidden := by
    rw [hrel₂.2.1]
    exact ha
  have hOΩ₂ := hO Ω₂ hI₂
  /- the promise descent at the retargeted state; its `fold` is the induction hypothesis -/
  have hPO : Env.PromOpen_m89A D Δ Γ Env.lt6_m97D Ω₂ i F' P a u :=
    ⟨fun R₃ R₃' N₃ Rrest₃ π₃ t₃ Αn₃ Γw₃ hst₃ hN₃ =>
      ihm Rf'.length (Nat.lt_of_lt_of_le hlen' hm) Ω₂ i F' P a u R₃ R₃' N₃ Rrest₃ π₃ t₃ Αn₃ Γw₃
        hI₂ (hst₃.rrest_le_m97D hPf) ha₂ hun hsp₂ harl₂ hst₃ hN₃,
     hOΩ₂.res i F' P a u ha₂ hsp₂ harl₂ hun,
     hOΩ₂.botIdx i F' P a u ha₂ hsp₂ harl₂ hun⟩
  have hmem : (BC.Binder.named F'.x, F'.root) ∈ Ω₂.bindings := List.mem_of_getElem? F'.hget
  have hrd : Read F'.root P u := by
    obtain ⟨-, -, -, hsp', -⟩ := hst'
    rw [hPf]
    exact F'.hrK.append (.fieldAdt rfl (List.getElem?_eq_getElem F'.hk) rfl hsp'.read_m73D)
  have hwfu := Value.WellFormed.read_at_spine hrd (hs₂.1.bindingsWf _ hmem) hsp₂
  have hdec : Env.RealDecL_m89A D Δ Γ Env.lt6_m97D Ω₂ :=
    Env.descendC_m89A hs₂ F' (Env.promOpen_m89A Env.lt6_m97D.rowLt hs₂ F' ha₂ hsp₂ harl₂ hun hPO)
      hsp₂ harl₂ hun (fun hnr => Value.endNode_m73D hwfu hun hnr) _ Rf' rfl _ F'.τk rfl [] []
      F'.fld π' (F'.ΑD Δ Γ) Γk hst'
  exact Env.RealDecL_m89A.afterNeutralJ_m97D hs (.single hneu) hdec

/-! ## The two `fold` fields from S4 -/

/-- **The promise half's open parts from S4** (proved): `Env.PromOpenAll_m89A` at the order, its
    field `fold` being S4, `res` and `botIdx` the open parts. -/
theorem Env.promOpenAll_m97D {Δ : TyVarCtx} {Γ : BC.LftCtx} (I : Env → Prop)
    (hIs : ∀ Ω, I Ω → Env.RealState_m68D D Δ Γ Ω)
    (hIst : ∀ Ω Ω', I Ω → Env.RealStepClass_m75D D Δ Γ Ω Ω' → I Ω')
    (hO : ∀ Ω, I Ω → Env.FoldOpen_m97D D Δ Γ Ω) {Ω : Env} (hI : I Ω) :
    Env.PromOpenAll_m89A D Δ Γ Env.lt6_m97D Ω :=
  fun i F P a u ha hsp harl hun =>
    ⟨fun R R' N Rrest π t Αn Γw hst hN =>
      Env.foldFieldAll_m93 I hIs hIst hO _ Ω i F P a u R R' N Rrest π t Αn Γw hI le_rfl ha hun
        hsp harl hst hN,
     (hO Ω hI).res i F P a u ha hsp harl hun,
     (hO Ω hI).botIdx i F P a u ha hsp harl hun⟩

/-- **The hidden half's open parts from S4** (proved): `Env.OpenCongL_m89A` at the order, its
    field `fold` being S4 after forgetting the `⊥` closure of the state (an unlanded subject's
    path lies on the root's folded spine, out of activated content), `act` and `content` the
    open parts. -/
theorem Env.openCongL_m97D {Δ : TyVarCtx} {Γ : BC.LftCtx} (I : Env → Prop)
    (hIs : ∀ Ω, I Ω → Env.RealState_m68D D Δ Γ Ω)
    (hIst : ∀ Ω Ω', I Ω → Env.RealStepClass_m75D D Δ Γ Ω Ω' → I Ω')
    (hO : ∀ Ω, I Ω → Env.FoldOpen_m97D D Δ Γ Ω) {Ω : Env} (hI : I Ω)
    (hact : ∀ (i : Nat) (F : Env.FoldSite_m73D D Ω i) (P : PathElems) (a : Lifetime) (u : Value),
      a ∈ Ω.hidden → ¬ F.root.LandedAt D Ω P a → u.LandNode_m62D a →
      ∀ (R : PathElems) (R' : BC.PathElems) (Rrest : PathElems) (π : List HStep_m61D)
        (t : BC.Ty) (Αn : BC.LftSet) (Γw : BC.LftCtx) (ℓ : LoanId) (α₀ : Lifetime)
        (α : Option Lifetime) (τ_p : BC.Ty) (v_c : Value) (vis : Bool) (β₀ : Lifetime)
        (β : Option Lifetime) (τ_f : BC.Ty) (τs_l : List BC.Ty) (e : BC.Ty),
        Env.ResState_m78A D Δ Γ Ω i F P a u R R' (.resLoan true ℓ α₀ α τ_p v_c vis β₀ β τ_f τs_l)
          Rrest π t Αn Γw →
        BC.Subtype D Δ.toBC (Env.hctx Γ Ω) (BC.LftSet.filterLe (Env.hctx Γ Ω) α Αn) v_c.toBC e →
        BC.Compat D v_c.toBC e →
        BC.Forgettable D Δ.toBC (Env.hctx Γ Ω) ∅ false (.mutBorrow none τ_p e) →
        BC.SubtypeTF D Δ.toBC (Env.hctx Γ Ω) Αn (.mutLoan β (latestFuture τ_f τs_l)) t →
        BC.LftSet.filterLe (Env.hctx Γ Ω) α Αn ≠ ∅ → Env.RealDecL_m89A D Δ Γ Env.lt6_m97D Ω)
    (hcontent : ∀ (i : Nat) (F : Env.FoldSite_m73D D Ω i) (P : PathElems) (a : Lifetime)
      (u : Value), a ∈ Ω.hidden → ¬ F.root.LandedAt D Ω P a → u.LandNode_m62D a →
      Env.ContentOpen_m82A D Δ Γ Ω i F P a u) :
    Env.OpenCongL_m89A D Δ Γ Env.lt6_m97D Ω :=
  ⟨fun i F P a u _ _ ha hla hun _ _ R R' N Rrest π t Αn Γw hst hN =>
    Env.foldFieldAll_m93 I hIs hIst hO _ Ω i F P a u R R' N Rrest π t Αn Γw hI le_rfl ha hun
      (Value.spine_of_unlanded_m89A hla).1 (Value.spine_of_unlanded_m89A hla).2
      (Env.DescStateC_m89A.forget_m89A (c := true) hst.toB_m82A) hN,
   hact, hcontent⟩

/-! ## S5 — the pass -/

/-- **S5 — the realization pass before a call on the single order** (proved, round m97D, from the
    named open parts below). Round m92C's `Env.callRealizeEC_of_order_m92C` at
    `Env.lt6_m97D`, with the cover from round m89A's two selections (`Env.hiddenCoverL_m89A`,
    `Env.promiseSelect_m89A`) at the instance `Env.lt6_m97D.rowLt`, whose `fold` fields are S4.
    The side invariant `I` is **abstract** (kept by the restricted classes, true at the start);
    it is not instantiated (round m88B refuted the view fact `Env.ViewFactMB_m84B` meant for it).
    `I := fun _ => True` is admissible.

    Open parts, each an explicit hypothesis, asked only at the EC states of the run related to
    the start and satisfying `I`:
    * `hkeep` — `Env.RealStepKeeps_m76D` (every restricted step keeps the EC `sim_inv` and the
      relation). Verdict: open (round m75D proved it for `rewriteK`, `dres`, `arl` up to
      `fks_view_all`; round m88B: `fks_view_all` is FALSE at a BC-reachable state, repair P
      proposed);
    * `hI`, `h₀` — the side invariant (trivial at `I := True`);
    * `hO` — `Env.FoldOpen_m97D`: `HideNt` (TRUE-argued; m91's four hypotheses: ForgetReplayAdt
      UNKNOWN at enums, CoreReplayWF TRUE-argued, StoredUnc c2 UNKNOWN, FoldTyUnc c3 UNKNOWN),
      `res` (TRUE-argued, a twin of round m78A's reservation mode without the `⊥` closure is
      owed), `botIdx` (`Env.BotIndex_m89A`: TRUE on the crates, UNKNOWN in general, O1 shape);
    * `hact` — the hidden half's `act` (round m78A's sub-case (i), Activate at a non-empty
      filtered index; TRUE-argued at crate R3, UNKNOWN in general);
    * `hcontent` — the open cases of the descent inside reserved content
      (`Env.ContentOpen_m82A`; its `bot` case needs the same index fact, round m89A).
    The step-keeping hypothesis is the only one asked of every step; nothing is asked to keep
    either half of the goal. -/
theorem Env.callRealize_m97D {Δ : TyVarCtx} {Γ : BC.LftCtx} {Ω₀ : Env} (I : Env → Prop)
    (hkeep : Env.RealStepKeeps_m76D D Δ Γ)
    (hI : ∀ Ω Ω', Env.SimInvariantEC_m68D D Δ Γ [] Ω → I Ω →
      Env.RealStepClass_m75D D Δ Γ Ω Ω' → I Ω') (h₀ : I Ω₀)
    (hO : ∀ Ω, Env.SimInvariantEC_m68D D Δ Γ [] Ω → I Ω → Env.RealRel_m68D Ω₀ Ω →
      Env.FoldOpen_m97D D Δ Γ Ω)
    (hact : ∀ Ω, Env.SimInvariantEC_m68D D Δ Γ [] Ω → I Ω → Env.RealRel_m68D Ω₀ Ω →
      ∀ (i : Nat) (F : Env.FoldSite_m73D D Ω i) (P : PathElems) (a : Lifetime) (u : Value),
      a ∈ Ω.hidden → ¬ F.root.LandedAt D Ω P a → u.LandNode_m62D a →
      ∀ (R : PathElems) (R' : BC.PathElems) (Rrest : PathElems) (π : List HStep_m61D)
        (t : BC.Ty) (Αn : BC.LftSet) (Γw : BC.LftCtx) (ℓ : LoanId) (α₀ : Lifetime)
        (α : Option Lifetime) (τ_p : BC.Ty) (v_c : Value) (vis : Bool) (β₀ : Lifetime)
        (β : Option Lifetime) (τ_f : BC.Ty) (τs_l : List BC.Ty) (e : BC.Ty),
        Env.ResState_m78A D Δ Γ Ω i F P a u R R' (.resLoan true ℓ α₀ α τ_p v_c vis β₀ β τ_f τs_l)
          Rrest π t Αn Γw →
        BC.Subtype D Δ.toBC (Env.hctx Γ Ω) (BC.LftSet.filterLe (Env.hctx Γ Ω) α Αn) v_c.toBC e →
        BC.Compat D v_c.toBC e →
        BC.Forgettable D Δ.toBC (Env.hctx Γ Ω) ∅ false (.mutBorrow none τ_p e) →
        BC.SubtypeTF D Δ.toBC (Env.hctx Γ Ω) Αn (.mutLoan β (latestFuture τ_f τs_l)) t →
        BC.LftSet.filterLe (Env.hctx Γ Ω) α Αn ≠ ∅ → Env.RealDecL_m89A D Δ Γ Env.lt6_m97D Ω)
    (hcontent : ∀ Ω, Env.SimInvariantEC_m68D D Δ Γ [] Ω → I Ω → Env.RealRel_m68D Ω₀ Ω →
      ∀ (i : Nat) (F : Env.FoldSite_m73D D Ω i) (P : PathElems) (a : Lifetime) (u : Value),
      a ∈ Ω.hidden → ¬ F.root.LandedAt D Ω P a → u.LandNode_m62D a →
      Env.ContentOpen_m82A D Δ Γ Ω i F P a u) :
    Env.CallRealizeEC_m68D D Δ Γ Ω₀ := by
  /- the invariant of S4: an EC state of the run satisfying `I` -/
  let J : Env → Prop := fun Ω =>
    Env.SimInvariantEC_m68D D Δ Γ [] Ω ∧ I Ω ∧ Env.RealRel_m68D Ω₀ Ω
  have hJs : ∀ Ω, J Ω → Env.RealState_m68D D Δ Γ Ω := fun Ω hJ => hJ.1.realState_m68D
  have hJst : ∀ Ω Ω', J Ω → Env.RealStepClass_m75D D Δ Γ Ω Ω' → J Ω' := by
    intro Ω Ω' hJ hst
    obtain ⟨-, hinv', hrel'⟩ := hkeep Ω Ω' hJ.1 hst
    exact ⟨hinv', hI Ω Ω' hJ.1 hJ.2.1 hst, hJ.2.2.trans hrel'⟩
  have hJO : ∀ Ω, J Ω → Env.FoldOpen_m97D D Δ Γ Ω := fun Ω hJ => hO Ω hJ.1 hJ.2.1 hJ.2.2
  refine Env.callRealizeEC_of_order_m92C (μ₅ := Env.foldedCnt_m81D) (μ₆ := Env.visShr_m81D) I
    hkeep hI ?_ h₀
  refine Env.jointCover_of_halves_m92C ?_ ?_
  · intro Ω hinv hi hrel hn
    have hJ : J Ω := ⟨hinv, hi, hrel⟩
    exact Env.StepLtJ_m92C.toStepJ (μ₅ := Env.foldedCnt_m81D) (μ₆ := Env.visShr_m81D)
      (Env.hiddenCoverL_m89A Env.lt6_m97D.rowLt hinv.realState_m68D
      (Env.openCongL_m97D J hJs hJst hJO hJ (hact Ω hinv hi hrel) (hcontent Ω hinv hi hrel)) hn)
  · intro Ω hinv hi hrel _ hn
    have hJ : J Ω := ⟨hinv, hi, hrel⟩
    exact Env.StepLtJ_m92C.toStepJ (μ₅ := Env.foldedCnt_m81D) (μ₆ := Env.visShr_m81D)
      (Env.promiseSelect_m89A Env.lt6_m97D.rowLt
      hinv.realState_m68D hn (Env.promOpenAll_m97D J hJs hJst hJO hJ))

end BorrowCheck.LLBCA

end
