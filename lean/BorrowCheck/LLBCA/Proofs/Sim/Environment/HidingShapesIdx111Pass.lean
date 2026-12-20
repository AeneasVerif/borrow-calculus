module

public import BorrowCheck.LLBCA.Proofs.Sim.Environment.HidingShapesIdx111Bot

@[expose] public section

/-! # The realization pass without the index fact of the `⊥` row (round m111C, B1)

Proof-only. `reports/bc3-wC-m111.md`. Round m104D's pass `Env.callRealize_m104D` asks, at every
state of the run, `Env.FoldOpen_m104D` = `hideNt`, `botIdx` (both kinds), `act` (both kinds).
`botIdx` (`Env.BotIndex_m89A`, `Env.BotIndexB_m102D`) is FALSE as stated (round m101C, crates
O1BOT / R-BOT). Here it is removed: every use of it was the `⊥` row at a descent state of kind
`(b, false)`, now the hook `Env.BotRowB_m111C`, which the `⊥` mode of `HidingShapesIdx111Bot.lean`
proves up to the narrower open case `Env.BotStructOpen_m111C` (a folded structure met by the `⊥`
mode).

* `Env.FoldOpen_m111C` = `hideNt`, `botStruct` (both kinds), `act` (both kinds);
* `Env.PromOpenR_m111C` / `Env.promOpenR_m111C`: round m89A's promise open parts with the `⊥`
  row as a hook instead of the index fact;
* `Env.foldResAll_m111C`: round m104D's joint induction over these;
* `Env.callRealize_m111C`: the pass. -/

namespace BorrowCheck.LLBCA

open BorrowCheck.LLBCA.HidingShapes

variable {D : BC.DeclCtx}

/-! ## The open parts at a state -/

/-- Proof-only (round m111C): **the open parts of the realization pass at a state** (round
    m104D's `Env.FoldOpen_m104D` with `botIdx` replaced by `botStruct`). Each is an explicit
    hypothesis of `Env.callRealize_m111C`, asked at every fold site and hidden subject whose path
    lies on the root's folded spine, out of activated content:
    * `hideNt` — round m81D's `Env.HideNt_m81D`. Verdict: TRUE-argued; reduced (round m91D) to
      four hypotheses of which round m101C found two FALSE as stated (c2 `Env.StoredUnc_m91D`,
      c3 `Env.FoldTyUnc_m91D`) with validated alternative realizations (rounds H2, H3 of
      `reports/bc3-wC-m109.md`: type-level hide, innermost-first unfold);
    * `botStruct` — `Env.BotStructOpen_m111C` at kind `b`: the `⊥` mode at a folded structure.
      Verdict: TRUE-argued (re-seed the promise descent at that fold with its own typing,
      `reports/bc3-wC-m109.md` cp. 6 (3a)); the rest of the `⊥` row (round m89A's `botIdx`,
      FALSE as stated) is proved (`Env.botRowB_m111C`);
    * `act` — Subtype-ReservedLoan-Activate at a non-empty filtered index, at a live reservation
      of either kind. Verdict: TRUE-argued at crates R3 / O1ACT (lengthen → hide → D-RES) and
      R-ACT (materialize → hide → D-RES, `Env.realMaterializeShr_step_m111C`); not proved (rounds
      A1, A2b). -/
structure Env.FoldOpen_m111C (D : BC.DeclCtx) (Δ : TyVarCtx) (Γ : BC.LftCtx) (Ω : Env) :
    Prop where
  hideNt : Env.HideNt_m81D D Δ Γ Ω
  botStruct : ∀ (b : Bool) (i : Nat) (F : Env.FoldSite_m73D D Ω i) (P : PathElems)
    (a : Lifetime) (u : Value), a ∈ Ω.hidden → F.root.FoldedSpineAlong P →
    ¬ F.root.InArlArbContent P → u.LandNode_m62D a →
    Env.BotStructOpen_m111C b Env.lt6_m97D D Δ Γ Ω i F P u
  act : ∀ (b : Bool) (i : Nat) (F : Env.FoldSite_m73D D Ω i) (P : PathElems) (a : Lifetime)
    (u : Value), a ∈ Ω.hidden → F.root.FoldedSpineAlong P → ¬ F.root.InArlArbContent P →
    u.LandNode_m62D a →
    Env.ActOpen_m102D b (Env.RealDecL_m89A D Δ Γ Env.lt6_m97D Ω) D Δ Γ Ω i F P a u

/-- **The `⊥` row of kind `b` at a state** (proved): the hook `Env.BotRowB_m111C` from the field
    `botStruct`, by the `⊥` mode (`Env.botRowB_m111C`). -/
theorem Env.FoldOpen_m111C.botRow {Δ : TyVarCtx} {Γ : BC.LftCtx} {Ω : Env}
    (h : Env.FoldOpen_m111C D Δ Γ Ω) (hs : Env.RealState_m68D D Δ Γ Ω) (b : Bool) {i : Nat}
    (F : Env.FoldSite_m73D D Ω i) {P : PathElems} {a : Lifetime} {u : Value}
    (ha : a ∈ Ω.hidden) (hspP : F.root.FoldedSpineAlong P) (harl : ¬ F.root.InArlArbContent P)
    (hun : u.LandNode_m62D a) : Env.BotRowB_m111C b Env.lt6_m97D D Δ Γ Ω i F P a u :=
  Env.botRowB_m111C Env.lt6_m97D.rowLt hs F hspP harl ha hun
    (h.botStruct b i F P a u ha hspP harl hun)

/-- Proof-only (round m113C): **the open parts in the form the consumers use** (round m111C's
    `Env.FoldOpen_m111C` with `hideNt` at the derivation's index only, `Env.HideNtAt_m113C`).
    The joint induction below and the generic pass `Env.callRealizeAt_m113C` are stated over
    it; round m111C's and round m113C's open parts both give it
    (`Env.FoldOpen_m111C.toAt_m113C`, `Env.FoldOpen_m113C.toAt_m113C`). -/
structure Env.FoldOpenAt_m113C (D : BC.DeclCtx) (Δ : TyVarCtx) (Γ : BC.LftCtx) (Ω : Env) :
    Prop where
  hideNt : Env.HideNtAt_m113C D Δ Γ Ω
  botStruct : ∀ (b : Bool) (i : Nat) (F : Env.FoldSite_m73D D Ω i) (P : PathElems)
    (a : Lifetime) (u : Value), a ∈ Ω.hidden → F.root.FoldedSpineAlong P →
    ¬ F.root.InArlArbContent P → u.LandNode_m62D a →
    Env.BotStructOpen_m111C b Env.lt6_m97D D Δ Γ Ω i F P u
  act : ∀ (b : Bool) (i : Nat) (F : Env.FoldSite_m73D D Ω i) (P : PathElems) (a : Lifetime)
    (u : Value), a ∈ Ω.hidden → F.root.FoldedSpineAlong P → ¬ F.root.InArlArbContent P →
    u.LandNode_m62D a →
    Env.ActOpen_m102D b (Env.RealDecL_m89A D Δ Γ Env.lt6_m97D Ω) D Δ Γ Ω i F P a u

/-- Round m111C's open parts in the consumers' form (proved). -/
theorem Env.FoldOpen_m111C.toAt_m113C {Δ : TyVarCtx} {Γ : BC.LftCtx} {Ω : Env}
    (h : Env.FoldOpen_m111C D Δ Γ Ω) : Env.FoldOpenAt_m113C D Δ Γ Ω :=
  ⟨h.hideNt.toAt_m113C, h.botStruct, h.act⟩

/-- **The `⊥` row of kind `b` at a state** (proved; as `Env.FoldOpen_m111C.botRow`). -/
theorem Env.FoldOpenAt_m113C.botRow {Δ : TyVarCtx} {Γ : BC.LftCtx} {Ω : Env}
    (h : Env.FoldOpenAt_m113C D Δ Γ Ω) (hs : Env.RealState_m68D D Δ Γ Ω) (b : Bool) {i : Nat}
    (F : Env.FoldSite_m73D D Ω i) {P : PathElems} {a : Lifetime} {u : Value}
    (ha : a ∈ Ω.hidden) (hspP : F.root.FoldedSpineAlong P) (harl : ¬ F.root.InArlArbContent P)
    (hun : u.LandNode_m62D a) : Env.BotRowB_m111C b Env.lt6_m97D D Δ Γ Ω i F P a u :=
  Env.botRowB_m111C Env.lt6_m97D.rowLt hs F hspP harl ha hun
    (h.botStruct b i F P a u ha hspP harl hun)

/-- Proof-only (round m392B): **the open parts at a state, guarded**: `Env.FoldOpenAt_m113C` with
    the subject's path out of activated content only under the guard `κ`. At `κ = True` it is
    round m113C's (`Env.FoldOpenAt_m113C.toK_m392B`); at `κ = False` it holds at every real state
    (`HidingShapesRowLtKA392.lean`: the three proofs never read the guard). -/
structure Env.FoldOpenAtK_m392B (κ : Prop) (D : BC.DeclCtx) (Δ : TyVarCtx) (Γ : BC.LftCtx)
    (Ω : Env) : Prop where
  hideNt : Env.HideNtAt_m113C D Δ Γ Ω
  botStruct : ∀ (b : Bool) (i : Nat) (F : Env.FoldSite_m73D D Ω i) (P : PathElems)
    (a : Lifetime) (u : Value), a ∈ Ω.hidden → F.root.FoldedSpineAlong P →
    (κ → ¬ F.root.InArlArbContent P) → u.LandNode_m62D a →
    Env.BotStructOpen_m111C b Env.lt6_m97D D Δ Γ Ω i F P u
  act : ∀ (b : Bool) (i : Nat) (F : Env.FoldSite_m73D D Ω i) (P : PathElems) (a : Lifetime)
    (u : Value), a ∈ Ω.hidden → F.root.FoldedSpineAlong P → (κ → ¬ F.root.InArlArbContent P) →
    u.LandNode_m62D a →
    Env.ActOpen_m102D b (Env.RealDecL_m89A D Δ Γ Env.lt6_m97D Ω) D Δ Γ Ω i F P a u

/-- Round m113C's open parts are the guarded ones at `κ = True`. -/
theorem Env.FoldOpenAt_m113C.toK_m392B {Δ : TyVarCtx} {Γ : BC.LftCtx} {Ω : Env}
    (h : Env.FoldOpenAt_m113C D Δ Γ Ω) : Env.FoldOpenAtK_m392B True D Δ Γ Ω :=
  ⟨h.hideNt, fun b i F P a u ha hsp harl hun => h.botStruct b i F P a u ha hsp (harl trivial) hun,
    fun b i F P a u ha hsp harl hun => h.act b i F P a u ha hsp (harl trivial) hun⟩

/-- **A `⊥` structure stop of a smaller order is one of a larger order.** -/
theorem Env.BotStructOpen_m111C.mono_m392B {b : Bool} {Δ : TyVarCtx} {Γ : BC.LftCtx} {Ω : Env}
    {i : Nat} {F : Env.FoldSite_m73D D Ω i} {P : PathElems} {u : Value}
    {lt lt' : Env → Env → Prop} (hm : ∀ {Ω Ω' : Env}, lt Ω' Ω → lt' Ω' Ω)
    (h : Env.BotStructOpen_m111C b lt D Δ Γ Ω i F P u) :
    Env.BotStructOpen_m111C b lt' D Δ Γ Ω i F P u :=
  fun V R R' Α' Rrest π T n hd τs vs ηs φ T_d h1 h2 h3 h4 h5 h6 =>
    (h V R R' Α' Rrest π T n hd τs vs ηs φ T_d h1 h2 h3 h4 h5 h6).mono_m392B hm

/-- **The reservation-mode activation case of a weaker goal.** -/
theorem Env.ActOpen_m102D.mono_m392B {b : Bool} {G G' : Prop} {Δ : TyVarCtx} {Γ : BC.LftCtx}
    {Ω : Env} {i : Nat} {F : Env.FoldSite_m73D D Ω i} {P : PathElems} {a : Lifetime} {u : Value}
    (hm : G → G') (h : Env.ActOpen_m102D b G D Δ Γ Ω i F P a u) :
    Env.ActOpen_m102D b G' D Δ Γ Ω i F P a u :=
  fun R R' Rrest π t Αn Γw ℓ α₀ α τ_p v_c vis β₀ β τ_f τs_l e h1 h2 h3 h4 h5 h6 =>
    hm (h R R' Rrest π t Αn Γw ℓ α₀ α τ_p v_c vis β₀ β τ_f τs_l e h1 h2 h3 h4 h5 h6)

/-- **The `⊥` row of kind `b` at a state, guarded** (proved; as `Env.FoldOpenAt_m113C.botRow`, at
    any order of the guarded interface). -/
theorem Env.FoldOpenAtK_m392B.botRow {κ : Prop} {Δ : TyVarCtx} {Γ : BC.LftCtx} {Ω : Env}
    {lt : Env → Env → Prop} (h : Env.FoldOpenAtK_m392B κ D Δ Γ Ω)
    (hlt : Env.RowLtK_m392B κ D Δ Γ lt) (hs : Env.RealState_m68D D Δ Γ Ω) (b : Bool) {i : Nat}
    (F : Env.FoldSite_m73D D Ω i) {P : PathElems} {a : Lifetime} {u : Value}
    (ha : a ∈ Ω.hidden) (hspP : F.root.FoldedSpineAlong P)
    (harl : κ → ¬ F.root.InArlArbContent P) (hun : u.LandNode_m62D a) :
    Env.BotRowB_m111C b lt D Δ Γ Ω i F P a u :=
  Env.botRowBK_m392B hlt.rowLt hs F hspP harl hlt.botA ha hun
    ((h.botStruct b i F P a u ha hspP harl hun).mono_m392B hlt.of6)

/-! ## The promise descent with the `⊥` row as a hook -/

/-- Proof-only (round m111C): **the open parts of the promise descent** (round m89A's
    `Env.PromOpen_m89A` with the `⊥` row `botRow` in place of the index fact `botIdx`). -/
structure Env.PromOpenR_m111C (D : BC.DeclCtx) (Δ : TyVarCtx) (Γ : BC.LftCtx)
    (lt : Env → Env → Prop) (Ω : Env) (i : Nat) (F : Env.FoldSite_m73D D Ω i) (P : PathElems)
    (a : Lifetime) (u : Value) : Prop where
  fold : ∀ (R : PathElems) (R' : BC.PathElems) (N : Value) (Rrest : PathElems)
    (π : List HStep_m61D) (t : BC.Ty) (Αn : BC.LftSet) (Γw : BC.LftCtx),
    Env.DescStateC_m89A false false D Δ Γ Ω i F P a u R R' N Rrest π t Αn Γw →
    (∃ (T : String) (n : Nat) (hd : Option AdtHeader) (τs : List BC.Ty) (vs : List Value)
      (ηs : List Lifetime) (φ : Bool), N = .adt T n false hd τs vs ηs none φ) →
    Env.RealDecL_m89A D Δ Γ lt Ω
  res : ∀ (R : PathElems) (R' : BC.PathElems) (N : Value) (Rrest : PathElems)
    (π : List HStep_m61D) (t : BC.Ty) (Αn : BC.LftSet) (Γw : BC.LftCtx),
    Env.DescStateC_m89A false false D Δ Γ Ω i F P a u R R' N Rrest π t Αn Γw → N.HoldsLiveRes →
    Env.RealDecL_m89A D Δ Γ lt Ω
  botRow : Env.BotRowB_m111C false lt D Δ Γ Ω i F P a u

/-- **The hooks and open cases of the promise descent** (round m89A's `Env.promOpen_m89A` with
    the `⊥` row as a hook). -/
theorem Env.promOpenR_m111C {Δ : TyVarCtx} {Γ : BC.LftCtx} {Ω : Env} {i : Nat}
    {lt : Env → Env → Prop} (hlt : Env.RowLt_m89A D Δ Γ lt) (hs : Env.RealState_m68D D Δ Γ Ω)
    (F : Env.FoldSite_m73D D Ω i) {P : PathElems} {a : Lifetime} {u : Value}
    (ha : a ∈ Ω.hidden) (hspP : F.root.FoldedSpineAlong P) (hun : u.LandNode_m62D a)
    (hO : Env.PromOpenR_m111C D Δ Γ lt Ω i F P a u) :
    Env.DescOpen_m89A false false (Env.RealDecL_m89A D Δ Γ lt Ω) D Δ Γ Ω i F P a u := by
  have hdr : Env.DRHook_m89A false (Env.RealDecL_m89A D Δ Γ lt Ω) D Δ Γ Ω i F :=
    fun _ _ _ _ _ _ _ _ _ _ _ _ hpath hread hβ hτw hτv hfB hcomp hreb =>
      Env.RowAt_m73D.decL_m89A hlt hs
        (Env.descRowDR0C_m89A (b := false) hs F hpath hread hβ hτw hτv hfB hcomp hreb)
  exact ⟨hdr,
    fun _ _ _ _ _ _ hpath hread _ hρ hkill hfN hreb hop =>
      Env.RowAt_m73D.decL_m89A hlt hs (Env.descRowWrap_m73D hs F hpath hread hρ hkill hfN hreb hop),
    hO.fold, hO.res, Env.vmlSelfC_m89A hs F hspP hun, Env.drOtherC_m89A hs F hdr ha hspP hun,
    fun _ => hO.botRow⟩

/-! ## The joint induction -/

/-- Round m392B: `Env.foldResAll_m111C` at any order of the guarded interface `Env.RowLtK_m392B κ`, the subject's path out of activated content only under `κ`. -/
theorem Env.foldResAllK_m392B {κ : Prop} {Δ : TyVarCtx} {Γ : BC.LftCtx} {lt : Env → Env → Prop}
    (hltK : Env.RowLtK_m392B κ D Δ Γ lt) (I : Env → Prop)
    (hIs : ∀ Ω, I Ω → Env.RealState_m68D D Δ Γ Ω)
    (hIst : ∀ Ω Ω', I Ω → Env.RealStepClass_m75D D Δ Γ Ω Ω' → I Ω')
    (hO : ∀ Ω, I Ω → Env.FoldOpenAtK_m392B κ D Δ Γ Ω) :
    ∀ (m : Nat) (Ω : Env) (i : Nat) (F : Env.FoldSite_m73D D Ω i) (P : PathElems)
      (a : Lifetime) (u : Value), I Ω → a ∈ Ω.hidden → u.LandNode_m62D a →
      F.root.FoldedSpineAlong P → (κ → ¬ F.root.InArlArbContent P) →
      ∀ (b : Bool) (R : PathElems) (R' : BC.PathElems) (N : Value) (Rrest : PathElems)
        (π : List HStep_m61D) (t : BC.Ty) (Αn : BC.LftSet) (Γw : BC.LftCtx),
        Rrest.length ≤ m →
        Env.DescStateC_m89A b false D Δ Γ Ω i F P a u R R' N Rrest π t Αn Γw →
        ((∃ (T : String) (n : Nat) (hd : Option AdtHeader) (τs : List BC.Ty) (vs : List Value)
          (ηs : List Lifetime) (φ : Bool), N = .adt T n false hd τs vs ηs none φ) ∨
          (b = false ∧ N.HoldsLiveRes)) →
        Env.RealDecL_m89A D Δ Γ lt Ω := by
  intro m
  induction m using Nat.strong_induction_on with
  | _ m ihm =>
  intro Ω i F P a u hI ha hun hspP harl b R R' N Rrest π t Αn Γw hm hst hN
  have hs := hIs Ω hI
  have hOΩ := hO Ω hI
  /- the promise descent at a fold site `F'` of a state `Ω'` whose every state has its rest
     below `m`: its `fold` and `res` are the induction hypothesis, its `⊥` row the `⊥` mode -/
  have hPO : ∀ (Ω' : Env) (F' : Env.FoldSite_m73D D Ω' i) (Rf : PathElems), I Ω' →
      a ∈ Ω'.hidden → F'.root.FoldedSpineAlong P → (κ → ¬ F'.root.InArlArbContent P) →
      P = F'.Q₀ ++ .field F'.k :: Rf → Rf.length < m →
      Env.PromOpenR_m111C D Δ Γ lt Ω' i F' P a u :=
    fun Ω' F' Rf hI' ha' hsp' harl' hPf hlt =>
      ⟨fun R₃ R₃' N₃ Rrest₃ π₃ t₃ Αn₃ Γw₃ hst₃ hN₃ =>
        ihm Rf.length hlt Ω' i F' P a u hI' ha' hun hsp' harl' false R₃ R₃' N₃ Rrest₃ π₃ t₃
          Αn₃ Γw₃ (hst₃.rrest_le_m97D hPf) hst₃ (.inl hN₃),
       fun R₃ R₃' N₃ Rrest₃ π₃ t₃ Αn₃ Γw₃ hst₃ hh₃ =>
        ihm Rf.length hlt Ω' i F' P a u hI' ha' hun hsp' harl' false R₃ R₃' N₃ Rrest₃ π₃ t₃
          Αn₃ Γw₃ (hst₃.rrest_le_m97D hPf) hst₃ (.inr ⟨rfl, hh₃⟩),
       (hO Ω' hI').botRow hltK (hIs Ω' hI') false F' ha' hsp' harl' hun⟩
  rcases hN with hN | ⟨rfl, hh⟩
  · /- a nested fold of either kind -/
    obtain ⟨T, n, hd, τs, vs, ηs, φ, rfl⟩ := hN
    obtain ⟨hpath, hread, -⟩ := id hst
    obtain ⟨hnwf, -⟩ :=
      Env.nestedNodeL_wf_m104D hs F.hget F.hQ F.hrK F.hk hpath.loanSpine hread
    obtain ⟨T_d, hT, hcons, -⟩ := hnwf
    have hbi : false = false → Env.BotRowB_m111C b lt D Δ Γ Ω i F P a u :=
      fun _ => hOΩ.botRow hltK hs b F ha hspP harl hun
    by_cases hstr : T_d.IsStruct_m87D
    · exact Env.foldStructAtK_m392B hs hOΩ.hideNt F hspP harl hltK hun hbi hst hT hstr
    obtain ⟨αs, θ, rfl⟩ : ∃ αs θ, hd = some (αs, θ) := by
      rcases hd with _ | ⟨αs, θ⟩
      · exact absurd (hcons.mpr rfl) (by simp)
      · exact ⟨αs, θ, rfl⟩
    refine Env.foldDispatchK_m392B hs hOΩ.hideNt F hspP harl hltK hun hbi ?_ _ t rfl R R' π Αn Γw hst
    intro R₁ R₁' π₁ Αn₁ Γw₁ αs' τs' T_d₂ hst₁ hT₂ hlenα hα hlenτ hτ hcall hw'
    /- the header retarget of kind `b`: an order-neutral step -/
    obtain ⟨Ω₂, hneu, hA7, hs₂, hrel₂, hcur₂, root', hget₂, hw⟩ :=
      Env.descTAJA_m392B hs F hst₁ hT₂ hlenα hα hlenτ hτ hcall hw'
    have hI₂ : I Ω₂ := hIst Ω Ω₂ hI hneu.1
    /- the carried state: kind `(false, false)`, strictly shorter rest -/
    obtain ⟨hsp₂, harl₂, F', Rf', π', Γk, hroot', hPf, hlen', hst'⟩ :=
      Env.retargetCarryK_m392B hs F hst₁ hun hspP harl hs₂ hrel₂ hcur₂ hget₂ hw
    rw [← hroot'] at hsp₂ harl₂
    have ha₂ : a ∈ Ω₂.hidden := by
      rw [hrel₂.2.1]
      exact ha
    have hdec : Env.RealDecL_m89A D Δ Γ lt Ω₂ :=
      Env.descendCK_m392B hs₂ F'
        (Env.promOpenR_m111C hltK.rowLt hs₂ F' ha₂ hsp₂ hun
          (hPO Ω₂ F' Rf' hI₂ ha₂ hsp₂ harl₂ hPf (Nat.lt_of_lt_of_le hlen' hm)))
        hsp₂ harl₂ (hltK.goalA Ω₂) hun (hst'.hend_m102D hs₂ hsp₂ hun) _ Rf' rfl _ F'.τk rfl [] [] F'.fld π'
        (F'.ΑD Δ Γ) Γk hst'
    exact hltK.neutral hs hneu hA7 hdec
  · /- a live reservation of kind `false`: the content's `fold` below its rest is the
       induction hypothesis at kind `true`; a deeper drop is a fresh promise descent -/
    refine Env.resFalseBK_m392B hs F (fun h => h.decL_m89A hltK.rowLt hs)
      (fun h => h.decL_m89A hltK.rowLt) ha hspP harl (hltK.goalA Ω) hun (hst.hend_m102D hs hspP hun)
      ((hOΩ.act false i F P a u ha hspP harl hun).mono_m392B (·.mono_m392B hltK.of6)) hst hh ?_ ?_
    · intro B hB
      exact ⟨fun R₃ R₃' N₃ Rrest₃ π₃ t₃ Αn₃ Γw₃ hle₃ hst₃ hN₃ =>
          ihm B (by omega) Ω i F P a u hI ha hun hspP harl true R₃ R₃' N₃ Rrest₃ π₃ t₃ Αn₃ Γw₃
            hle₃ hst₃ (.inl hN₃),
        hOΩ.botRow hltK hs true F ha hspP harl hun,
        (hOΩ.act true i F P a u ha hspP harl hun).mono_m392B (·.mono_m392B hltK.of6)⟩
    · intro Γw' Rc R₁ v_c hlt hrc hP' hdrop
      obtain ⟨Q₁, T, n, αs, θ₀, τs, vs, ηs, φ, j, hj, R₂, π₂, T_d, hj', Γk', Α', hR₁, hr₁, hsp₂,
        hT, hΓ, -, -, hse, hns, -, -⟩ := hdrop
      have hrK' : Read F.root (F.Q₀ ++ .field F.k :: (Rc ++ Q₁))
          (.adt T n false (some (αs, θ₀)) τs vs ηs none φ) :=
        F.hrK.append (.fieldAdt rfl (List.getElem?_eq_getElem F.hk) rfl (hrc.append hr₁))
      have hR' : P = (F.Q₀ ++ .field F.k :: (Rc ++ Q₁)) ++ .field j :: R₂ := by
        rw [hP', hR₁]
        simp
      obtain ⟨F', hroot', -, -, hst'⟩ := Env.descSeedAtC_m97D hs F.hget F.hcur hspP hj hj' hR'
        hrK' hsp₂ hT hΓ hse hns
      have hlt₂ : R₂.length < m := by
        have h1 : R₁.length = Q₁.length + 1 + R₂.length := by
          rw [hR₁]
          simp only [List.length_append, List.length_cons]
          omega
        omega
      have hsp' : F'.root.FoldedSpineAlong P := by
        rw [hroot']
        exact hspP
      have harl' : κ → ¬ F'.root.InArlArbContent P := by
        rw [hroot']
        exact harl
      have hPf : P = F'.Q₀ ++ .field F'.k :: R₂ := by
        obtain ⟨-, -, hP₂, -⟩ := hst'
        simpa using hP₂
      exact Env.descendCK_m392B hs F'
        (Env.promOpenR_m111C hltK.rowLt hs F' ha hsp' hun
          (hPO Ω F' R₂ hI ha hsp' harl' hPf hlt₂))
        hsp' harl' (hltK.goalA Ω) hun (hst'.hend_m102D hs hsp' hun) _ R₂ rfl _ F'.τk rfl [] [] F'.fld π₂
        (F'.ΑD Δ Γ) Γk' hst'

/-- **S4 of both kinds with `res`, without the index fact** (proved, round m111C; round m104D's
    `Env.foldResAll_m104D` with every `⊥` row taken by the `⊥` mode, `Env.botRowB_m111C`, from the
    field `botStruct`). Same statement as round m104D's, over `Env.FoldOpen_m111C`. -/
theorem Env.foldResAll_m111C {Δ : TyVarCtx} {Γ : BC.LftCtx} (I : Env → Prop)
    (hIs : ∀ Ω, I Ω → Env.RealState_m68D D Δ Γ Ω)
    (hIst : ∀ Ω Ω', I Ω → Env.RealStepClass_m75D D Δ Γ Ω Ω' → I Ω')
    (hO : ∀ Ω, I Ω → Env.FoldOpenAt_m113C D Δ Γ Ω) :
    ∀ (m : Nat) (Ω : Env) (i : Nat) (F : Env.FoldSite_m73D D Ω i) (P : PathElems)
      (a : Lifetime) (u : Value), I Ω → a ∈ Ω.hidden → u.LandNode_m62D a →
      F.root.FoldedSpineAlong P → ¬ F.root.InArlArbContent P →
      ∀ (b : Bool) (R : PathElems) (R' : BC.PathElems) (N : Value) (Rrest : PathElems)
        (π : List HStep_m61D) (t : BC.Ty) (Αn : BC.LftSet) (Γw : BC.LftCtx),
        Rrest.length ≤ m →
        Env.DescStateC_m89A b false D Δ Γ Ω i F P a u R R' N Rrest π t Αn Γw →
        ((∃ (T : String) (n : Nat) (hd : Option AdtHeader) (τs : List BC.Ty) (vs : List Value)
          (ηs : List Lifetime) (φ : Bool), N = .adt T n false hd τs vs ηs none φ) ∨
          (b = false ∧ N.HoldsLiveRes)) →
        Env.RealDecL_m89A D Δ Γ Env.lt6_m97D Ω := fun m Ω i F P a u hI ha hun hspP harl =>
  Env.foldResAllK_m392B Env.rowLtK6_m392B I hIs hIst (fun Ω hI => (hO Ω hI).toK_m392B) m Ω i F P a u
    hI ha hun hspP (fun _ => harl)

/-! ## The two halves -/

/-- **The promise selection with the `⊥` row as a hook** (round m89A's
    `Env.promiseSelect_m89A` over `Env.PromOpenR_m111C`). -/
theorem Env.promiseSelect_m111C {Δ : TyVarCtx} {Γ : BC.LftCtx} {Ω : Env}
    {lt : Env → Env → Prop} (hlt : Env.RowLt_m89A D Δ Γ lt) (hs : Env.RealState_m68D D Δ Γ Ω)
    (hn : ¬ Env.PromiseRealized_m65D D Ω)
    (hO : ∀ (i : Nat) (F : Env.FoldSite_m73D D Ω i) (P : PathElems) (a : Lifetime) (u : Value),
      a ∈ Ω.hidden → F.root.FoldedSpineAlong P → ¬ F.root.InArlArbContent P →
      u.LandNode_m62D a → Env.PromOpenR_m111C D Δ Γ lt Ω i F P a u) :
    Env.RealDecL_m89A D Δ Γ lt Ω := by
  obtain ⟨i, x, root, S, ℓ, α₀, α, τ_p_0, τ_p, w, X, a, hb, hrS, hi, -, hexp, hlX, ha, hnp⟩ :=
    Env.exists_unrealizedPair_m79C hn
  obtain ⟨-, hsp, harl, -, -, -, -, u, hun, hdrop⟩ :=
    Env.promiseUnrealized_m79C hs.1.toWellFormed hs.2.1 hs.2.2.2.2.2.2.2 hb hrS hexp hlX ha hnp
  obtain ⟨F, Rrest, π, Γw, hroot, hst⟩ := Env.descSeedC_m89A hs hb hi hsp hdrop
  subst hroot
  have hmem : (BC.Binder.named F.x, F.root) ∈ Ω.bindings := List.mem_of_getElem? F.hget
  have hrd : Read F.root (S ++ .deref :: X) u := by
    obtain ⟨-, -, hP, hsp', -⟩ := hst
    rw [hP]
    exact F.hrK.append (.fieldAdt rfl (List.getElem?_eq_getElem F.hk) rfl hsp'.read_m73D)
  have hwfu := Value.WellFormed.read_at_spine hrd (hs.1.bindingsWf _ hmem) hsp
  exact Env.descendC_m89A hs F
    (Env.promOpenR_m111C hlt hs F ha hsp hun (hO i F _ a u ha hsp harl hun)) hsp harl hun
    (fun hnr => Value.endNode_m73D hwfu hun hnr) _ Rrest rfl _ F.τk rfl [] [] F.fld π (F.ΑD Δ Γ) Γw
    hst

/-- **The hidden half's open parts from the state's** (round m102D's `Env.openCongL_m102D` over
    `Env.FoldOpen_m111C`): `fold` and the content's `fold` are `Env.foldResAll_m111C`, the
    content's `bot` the `⊥` mode of kind `true`, `act` fields of the state. -/
theorem Env.openCongL_m111C {Δ : TyVarCtx} {Γ : BC.LftCtx} (I : Env → Prop)
    (hIs : ∀ Ω, I Ω → Env.RealState_m68D D Δ Γ Ω)
    (hIst : ∀ Ω Ω', I Ω → Env.RealStepClass_m75D D Δ Γ Ω Ω' → I Ω')
    (hO : ∀ Ω, I Ω → Env.FoldOpenAt_m113C D Δ Γ Ω) {Ω : Env} (hI : I Ω) :
    Env.OpenCongL_m102D D Δ Γ Env.lt6_m97D Ω :=
  ⟨fun i F P a u _ _ ha hla hun _ _ R R' N Rrest π t Αn Γw hst hN =>
    Env.foldResAll_m111C I hIs hIst hO _ Ω i F P a u hI ha hun
      (Value.spine_of_unlanded_m89A hla).1 (Value.spine_of_unlanded_m89A hla).2 false R R' N
      Rrest π t Αn Γw le_rfl (Env.DescStateC_m89A.forget_m89A (c := true) hst.toB_m82A) (.inl hN),
   fun i F P a u ha hspP harl hun => (hO Ω hI).act false i F P a u ha hspP harl hun,
   fun i F P a u ha hspP harl hun =>
     ⟨fun R R' N Rrest π t Αn Γw hst hN =>
        Env.foldResAll_m111C I hIs hIst hO _ Ω i F P a u hI ha hun hspP harl true R R' N Rrest π
          t Αn Γw le_rfl hst (.inl hN),
      (hO Ω hI).botRow (hIs Ω hI) true F ha hspP harl hun,
      (hO Ω hI).act true i F P a u ha hspP harl hun⟩⟩

/-! ## The pass -/

/-- **The realization pass over the open parts in the consumers' form** (proved; round m113C
    factors round m111C's proof out of `Env.callRealize_m111C`, unchanged, over
    `Env.FoldOpenAt_m113C`; both `Env.callRealize_m111C` and `Env.callRealize_m113C` are
    instances). -/
theorem Env.callRealizeAt_m113C {Δ : TyVarCtx} {Γ : BC.LftCtx} {Ω₀ : Env} (I : Env → Prop)
    (hkeep : Env.RealStepKeeps_m76D D Δ Γ)
    (hI : ∀ Ω Ω', Env.SimInvariantEC_m68D D Δ Γ [] Ω → I Ω →
      Env.RealStepClass_m75D D Δ Γ Ω Ω' → I Ω') (h₀ : I Ω₀)
    (hO : ∀ Ω, Env.SimInvariantEC_m68D D Δ Γ [] Ω → I Ω → Env.RealRel_m68D Ω₀ Ω →
      Env.FoldOpenAt_m113C D Δ Γ Ω) :
    Env.CallRealizeEC_m68D D Δ Γ Ω₀ := by
  let J : Env → Prop := fun Ω =>
    Env.SimInvariantEC_m68D D Δ Γ [] Ω ∧ I Ω ∧ Env.RealRel_m68D Ω₀ Ω
  have hJs : ∀ Ω, J Ω → Env.RealState_m68D D Δ Γ Ω := fun Ω hJ => hJ.1.realState_m68D
  have hJst : ∀ Ω Ω', J Ω → Env.RealStepClass_m75D D Δ Γ Ω Ω' → J Ω' := by
    intro Ω Ω' hJ hst
    obtain ⟨-, hinv', hrel'⟩ := hkeep Ω Ω' hJ.1 hst
    exact ⟨hinv', hI Ω Ω' hJ.1 hJ.2.1 hst, hJ.2.2.trans hrel'⟩
  have hJO : ∀ Ω, J Ω → Env.FoldOpenAt_m113C D Δ Γ Ω := fun Ω hJ => hO Ω hJ.1 hJ.2.1 hJ.2.2
  refine Env.callRealizeEC_of_order_m92C (μ₅ := Env.foldedCnt_m81D) (μ₆ := Env.visShr_m81D) I
    hkeep hI ?_ h₀
  refine Env.jointCover_of_halves_m92C ?_ ?_
  · intro Ω hinv hi hrel hn
    have hJ : J Ω := ⟨hinv, hi, hrel⟩
    exact Env.StepLtJ_m92C.toStepJ (μ₅ := Env.foldedCnt_m81D) (μ₆ := Env.visShr_m81D)
      (Env.hiddenCoverL_m102D Env.lt6_m97D.rowLt hinv.realState_m68D
        (Env.openCongL_m111C J hJs hJst hJO hJ) hn)
  · intro Ω hinv hi hrel _ hn
    have hJ : J Ω := ⟨hinv, hi, hrel⟩
    have hs := hinv.realState_m68D
    exact Env.StepLtJ_m92C.toStepJ (μ₅ := Env.foldedCnt_m81D) (μ₆ := Env.visShr_m81D)
      (Env.promiseSelect_m111C Env.lt6_m97D.rowLt hs hn
        (fun i F P a u ha hspP harl hun =>
          ⟨fun R R' N Rrest π t Αn Γw hst hN =>
            Env.foldResAll_m111C J hJs hJst hJO _ Ω i F P a u hJ ha hun hspP harl false R R' N
              Rrest π t Αn Γw le_rfl hst (.inl hN),
           fun R R' N Rrest π t Αn Γw hst hh =>
            Env.foldResAll_m111C J hJs hJst hJO _ Ω i F P a u hJ ha hun hspP harl false R R' N
              Rrest π t Αn Γw le_rfl hst (.inr ⟨rfl, hh⟩),
           (hJO Ω hJ).botRow hs false F ha hspP harl hun⟩))

/-- **The realization pass before a call, without the index fact of the `⊥` row** (proved, round
    m111C, from the named open parts below; round m104D's `Env.callRealize_m104D` with `botIdx`
    replaced by the narrower `botStruct`). Round m92C's `Env.callRealizeEC_of_order_m92C` at
    `Env.lt6_m97D`; the hidden cover is `Env.hiddenCoverL_m102D` over `Env.openCongL_m111C`, the
    promise cover `Env.promiseSelect_m111C` with the promise open parts from
    `Env.foldResAll_m111C` and the `⊥` mode. The side invariant `I` is abstract
    (`I := fun _ => True` is admissible). The restricted classes `Env.RealStepClass_m75D` now
    include `rewriteAt` (round m111C, A2a: the materialization of a shared loan,
    `Env.realMaterializeShr_step_m111C`, is a legal step).

    Hypotheses, asked only at the EC states of the run related to the start and satisfying `I`:
    * `hkeep` — `Env.RealStepKeeps_m76D` (round m119D: a theorem,
      `Env.realStepKeeps_m76D_m119D`). Verdict before round m119D: open — proved for every
      class up to
      `fks_view_all` of the target (`Env.RealStepClass_m75D.keepsEC_m77B`, now also for
      `rewriteAt`); that conjunct is FALSE at BC-reachable states (rounds m88B, m93B) and is being
      replaced by F′ (rounds m99B, m103B, m107B); the materialization adds rider R1 of round
      m109C (TRUE-argued, not proved);
    * `hI`, `h₀` — the side invariant (trivial at `I := True`);
    * `hO` — `Env.FoldOpen_m111C` (verdicts in its docstring): `hideNt` (TRUE-argued),
      `botStruct` of both kinds (TRUE-argued; replaces `botIdx`, FALSE as stated), `act` of
      both kinds (TRUE-argued on the crates, not proved).
    No longer asked: round m104D's `botIdx` (the `⊥` row is the `⊥` mode, `Env.botRowB_m111C`).
    Superseded by round m113C's `Env.callRealize_m113C` (weaker `hideNt` / `botStruct`,
    `Env.FoldOpen_m111C.toM113C_m113C`). -/
theorem Env.callRealize_m111C {Δ : TyVarCtx} {Γ : BC.LftCtx} {Ω₀ : Env} (I : Env → Prop)
    (hkeep : Env.RealStepKeeps_m76D D Δ Γ)
    (hI : ∀ Ω Ω', Env.SimInvariantEC_m68D D Δ Γ [] Ω → I Ω →
      Env.RealStepClass_m75D D Δ Γ Ω Ω' → I Ω') (h₀ : I Ω₀)
    (hO : ∀ Ω, Env.SimInvariantEC_m68D D Δ Γ [] Ω → I Ω → Env.RealRel_m68D Ω₀ Ω →
      Env.FoldOpen_m111C D Δ Γ Ω) :
    Env.CallRealizeEC_m68D D Δ Γ Ω₀ :=
  Env.callRealizeAt_m113C I hkeep hI h₀
    (fun Ω hinv hi hrel => (hO Ω hinv hi hrel).toAt_m113C)

end BorrowCheck.LLBCA

end
