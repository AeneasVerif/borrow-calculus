module

public import BorrowCheck.LLBCA.Proofs.Sim.Environment.HidingShapesRes102b
public import BorrowCheck.LLBCA.Proofs.Sim.Environment.HidingShapesOrder97c
public import BorrowCheck.LLBCA.Proofs.Sim.Environment.HidingShapesRes102d

@[expose] public section

/-! # The realization pass with `res` closed (round m102D, task 4)

`reports/bc3-wD-m102.md`. Round m97D's pass `Env.callRealize_m97D` asked, at every state of the
run, `Env.FoldOpen_m97D` (`hideNt`, `res`, `botIdx`) and, for the hidden half, `act` and the
content cases `Env.ContentOpen_m82A` (`fold`, `res`, `bot` inside reserved content). Here:

* `res` (both descents, both kinds) is **closed**: the reservation mode of kind `b`
  (`Env.resDescendB_m102D`) with `congIn` closed by the content descent
  (`Env.resFalse_m102D`, `Env.contentDescent_m102D`); the deeper drops are re-seeded by the
  promise descent at the deeper fold site (`Env.foldResAll_m102D`, a joint strong induction with
  round m97D's S4) and by the hidden selection's own induction (`Env.selectInL_m102D`);
* the content case `bot` is the `⊥` row of kind `true` (`Env.descRowBotB_m102D`,
  `HidingShapesRes102d.lean`), up to the index fact of kind `true`;
* the open parts left at a state are the fields of **`Env.FoldOpen_m102D`**: `hideNt`, `botIdx`
  (both kinds), `act` (both kinds) and the content case `contentFold`;
* **`Env.callRealize_m102D`**: the pass from `hkeep`, the side invariant and
  `Env.FoldOpen_m102D` along the run. -/

namespace BorrowCheck.LLBCA

open BorrowCheck.LLBCA.HidingShapes

variable {D : BC.DeclCtx}

/-! ## The open parts at a state -/

/-- Proof-only (round m102D): **the open parts of the realization pass at a state** (each is an
    explicit hypothesis of `Env.callRealize_m102D`; asked at every fold site and hidden subject
    whose path lies on the root's folded spine, out of activated content):
    * `hideNt` — round m81D's `Env.HideNt_m81D`. Verdict: TRUE-argued; reduced (round m91D,
      `Env.hideNtWF_m91D`, since removed) to `BC.ForgetReplayAdt_m91D` (UNKNOWN at enums),
      `BC.CoreReplayWF_m91D` (TRUE-argued), `Env.StoredUnc_m91D` (corner c2, UNKNOWN),
      `Env.FoldTyUnc_m91D` (corner c3, UNKNOWN). Index question: investigator round m101C;
    * `botIdx` — the index fact of the `⊥` row at kind `b` (`Env.BotIndexB_m102D`; `b = false`:
      round m89A's `Env.BotIndex_m89A`; `b = true`: the `⊥` row inside reserved content, which
      closes the content case `bot`). Verdict: FALSE as stated (round m101C, crates O1BOT /
      R-BOT); TRUE on crates PAB2C / PDR / PNF (kind `false`). Round m111C's pass
      `Env.callRealize_m111C` does not ask it;
    * `act` — Subtype-ReservedLoan-Activate at a non-empty filtered index, at a live reservation
      of either kind (`b = false`: on the field's loan path; `b = true`: inside reserved content).
      Verdict: TRUE-argued at crate R3 (round m82A: the hides exist there; then D-RES), UNKNOWN in
      general (O1 shape: the hide needs the subsumption at the value's index, the derivation gives
      it at the target's). Index question: round m101C;
    * `contentFold` — a nested folded ADT inside reserved content (state of kind
      `(true, false)`). Verdict: TRUE, **proved** in round m104D from the other three fields
      (`Env.foldOpen102_of_m104D`, `HidingShapesFoldR104.lean`): the dispatch, the header
      retarget and the carried state are generic in the kind `b`, and `Env.HideNt_m81D` already
      covers structures inside reserved content (its spine crosses live reservations); the pass
      without this field is `Env.callRealize_m104D`.
    (Round m82A's content case `bot` is not a field: it is the `⊥` row of kind `true`,
    `Env.descRowBotB_m102D`, from `botIdx true`; see `Env.FoldOpen_m102D.content`.) -/
structure Env.FoldOpen_m102D (D : BC.DeclCtx) (Δ : TyVarCtx) (Γ : BC.LftCtx) (Ω : Env) :
    Prop where
  hideNt : Env.HideNt_m81D D Δ Γ Ω
  botIdx : ∀ (b : Bool) (i : Nat) (F : Env.FoldSite_m73D D Ω i) (P : PathElems) (a : Lifetime)
    (u : Value), a ∈ Ω.hidden → F.root.FoldedSpineAlong P → ¬ F.root.InArlArbContent P →
    u.LandNode_m62D a → Env.BotIndexB_m102D b D Δ Γ Ω i F P a u
  act : ∀ (b : Bool) (i : Nat) (F : Env.FoldSite_m73D D Ω i) (P : PathElems) (a : Lifetime)
    (u : Value), a ∈ Ω.hidden → F.root.FoldedSpineAlong P → ¬ F.root.InArlArbContent P →
    u.LandNode_m62D a →
    Env.ActOpen_m102D b (Env.RealDecL_m89A D Δ Γ Env.lt6_m97D Ω) D Δ Γ Ω i F P a u
  contentFold : ∀ (i : Nat) (F : Env.FoldSite_m73D D Ω i) (P : PathElems) (a : Lifetime)
    (u : Value), a ∈ Ω.hidden → F.root.FoldedSpineAlong P → ¬ F.root.InArlArbContent P →
    u.LandNode_m62D a →
    ∀ (R : PathElems) (R' : BC.PathElems) (N : Value) (Rrest : PathElems)
      (π : List HStep_m61D) (t : BC.Ty) (Αn : BC.LftSet) (Γw : BC.LftCtx),
      Env.DescStateC_m89A true false D Δ Γ Ω i F P a u R R' N Rrest π t Αn Γw →
      (∃ (T : String) (n : Nat) (hd : Option AdtHeader) (τs : List BC.Ty) (vs : List Value)
        (ηs : List Lifetime) (φ : Bool), N = .adt T n false hd τs vs ηs none φ) →
      Env.RealDecL_m89A D Δ Γ Env.lt6_m97D Ω

/-- The content's open parts from the open parts at the state (`bot`: the `⊥` row of kind
    `true`, `Env.descRowBotB_m102D`, from the index fact of kind `true`). -/
theorem Env.FoldOpen_m102D.content {Δ : TyVarCtx} {Γ : BC.LftCtx} {Ω : Env}
    (h : Env.FoldOpen_m102D D Δ Γ Ω) (hs : Env.RealState_m68D D Δ Γ Ω) {i : Nat} (F : Env.FoldSite_m73D D Ω i) {P : PathElems}
    {a : Lifetime} {u : Value} (ha : a ∈ Ω.hidden) (hspP : F.root.FoldedSpineAlong P)
    (harl : ¬ F.root.InArlArbContent P) (hun : u.LandNode_m62D a) :
    Env.ContentOpenL_m102D D Δ Γ Ω i F P a u (Env.RealDecL_m89A D Δ Γ Env.lt6_m97D Ω) :=
  ⟨h.contentFold i F P a u ha hspP harl hun,
    Env.descRowBotB_m102D Env.lt6_m97D.rowLt hs F hspP harl hun
      (h.botIdx true i F P a u ha hspP harl hun),
    h.act true i F P a u ha hspP harl hun⟩

/-- The end node of a descent state's subject (what `Env.descendC_m89A`'s `hend` asks). -/
theorem Env.DescStateC_m89A.hend_m102D {b c : Bool} {Δ : TyVarCtx} {Γ : BC.LftCtx} {Ω : Env}
    {i : Nat} (hs : Env.RealState_m68D D Δ Γ Ω) {F : Env.FoldSite_m73D D Ω i} {P : PathElems}
    {a : Lifetime} {u : Value} {R : PathElems} {R' : BC.PathElems} {N : Value}
    {Rrest : PathElems} {π : List HStep_m61D} {t : BC.Ty} {Αn : BC.LftSet} {Γw : BC.LftCtx}
    (hst : Env.DescStateC_m89A b c D Δ Γ Ω i F P a u R R' N Rrest π t Αn Γw)
    (hspP : F.root.FoldedSpineAlong P) (hun : u.LandNode_m62D a) :
    ¬ u.IsLiveRes → BC.LftDead (Env.hctx Γ Ω) (some a) ∨
      ∃ (b : Option Lifetime) (X : BC.Ty), u.toBC = .mutLoan (BC.LftVar.ofOpt b) X ∧
        BC.LftLe (Env.hctx Γ Ω) (some a) b := by
  have hmem : (BC.Binder.named F.x, F.root) ∈ Ω.bindings := List.mem_of_getElem? F.hget
  have hrd : Read F.root P u := by
    obtain ⟨-, hread, hP, hsp', -⟩ := hst
    rw [hP]
    exact F.hrK.append (.fieldAdt rfl (List.getElem?_eq_getElem F.hk) rfl
      (hread.append hsp'.read_m73D))
  have hwfu := Value.WellFormed.read_at_spine hrd (hs.1.bindingsWf _ hmem) hspP
  exact fun hnr => Value.endNode_m73D hwfu hun hnr

/-! ## S4 with `res`: the joint induction -/

/-- **S4 with `res`** (round m102D; round m97D's `Env.foldFieldAll_m93` extended to the field
    `res`): for any invariant `I` giving `Env.RealState_m68D` and kept by the restricted classes,
    with `Env.FoldOpen_m102D` at every `I`-state, every promise-descent state (kind
    `(false, false)`) of a hidden subject on the root's folded spine out of activated content
    whose node is a nested folded ADT **or holds a live reservation** gives a composite restricted
    step lowering `Env.lt6_m97D`. Strong induction on the rest of the path: the fold case is
    round m97D's proof (the retargeted state's `fold` and `res` are the induction hypothesis);
    the reservation case is `Env.resFalse_m102D`, whose deeper drops are re-seeded at the deeper
    fold site (`Env.descSeedAtC_m97D`, strictly shorter rest) and answered by the promise descent
    there, its `fold` and `res` being the induction hypothesis. -/
theorem Env.foldResAll_m102D {Δ : TyVarCtx} {Γ : BC.LftCtx} (I : Env → Prop)
    (hIs : ∀ Ω, I Ω → Env.RealState_m68D D Δ Γ Ω)
    (hIst : ∀ Ω Ω', I Ω → Env.RealStepClass_m75D D Δ Γ Ω Ω' → I Ω')
    (hO : ∀ Ω, I Ω → Env.FoldOpen_m102D D Δ Γ Ω) :
    ∀ (m : Nat) (Ω : Env) (i : Nat) (F : Env.FoldSite_m73D D Ω i) (P : PathElems)
      (a : Lifetime) (u : Value) (R : PathElems) (R' : BC.PathElems) (N : Value)
      (Rrest : PathElems) (π : List HStep_m61D) (t : BC.Ty) (Αn : BC.LftSet) (Γw : BC.LftCtx),
      I Ω → Rrest.length ≤ m → a ∈ Ω.hidden → u.LandNode_m62D a →
      F.root.FoldedSpineAlong P → ¬ F.root.InArlArbContent P →
      Env.DescStateC_m89A false false D Δ Γ Ω i F P a u R R' N Rrest π t Αn Γw →
      ((∃ (T : String) (n : Nat) (hd : Option AdtHeader) (τs : List BC.Ty) (vs : List Value)
        (ηs : List Lifetime) (φ : Bool), N = .adt T n false hd τs vs ηs none φ) ∨
        N.HoldsLiveRes) →
      Env.RealDecL_m89A D Δ Γ Env.lt6_m97D Ω := by
  intro m
  induction m using Nat.strong_induction_on with
  | _ m ihm =>
  intro Ω i F P a u R R' N Rrest π t Αn Γw hI hm ha hun hspP harl hst hN
  have hs := hIs Ω hI
  have hOΩ := hO Ω hI
  /- the promise descent at a fold site `F'` of a state `Ω'` whose every state has its rest
     below `m`: its `fold` and `res` are the induction hypothesis -/
  have hPO : ∀ (Ω' : Env) (F' : Env.FoldSite_m73D D Ω' i) (Rf : PathElems), I Ω' →
      a ∈ Ω'.hidden → F'.root.FoldedSpineAlong P → ¬ F'.root.InArlArbContent P →
      P = F'.Q₀ ++ .field F'.k :: Rf → Rf.length < m →
      Env.PromOpen_m89A D Δ Γ Env.lt6_m97D Ω' i F' P a u :=
    fun Ω' F' Rf hI' ha' hsp' harl' hPf hlt =>
      ⟨fun R₃ R₃' N₃ Rrest₃ π₃ t₃ Αn₃ Γw₃ hst₃ hN₃ =>
        ihm Rf.length hlt Ω' i F' P a u R₃ R₃' N₃ Rrest₃ π₃ t₃ Αn₃ Γw₃ hI'
          (hst₃.rrest_le_m97D hPf) ha' hun hsp' harl' hst₃ (.inl hN₃),
       fun R₃ R₃' N₃ Rrest₃ π₃ t₃ Αn₃ Γw₃ hst₃ hh₃ =>
        ihm Rf.length hlt Ω' i F' P a u R₃ R₃' N₃ Rrest₃ π₃ t₃ Αn₃ Γw₃ hI'
          (hst₃.rrest_le_m97D hPf) ha' hun hsp' harl' hst₃ (.inr hh₃),
       (hO Ω' hI').botIdx false i F' P a u ha' hsp' harl' hun⟩
  rcases hN with hN | hh
  · /- round m97D's S4 -/
    obtain ⟨T, n, hd, τs, vs, ηs, φ, rfl⟩ := hN
    obtain ⟨hpath, hread, -⟩ := id hst
    obtain ⟨hnwf, -⟩ := Env.nestedNode_wf_m75D hs F.hget F.hQ F.hrK F.hk hpath hread
    obtain ⟨T_d, hT, hcons, -⟩ := hnwf
    have hbi : false = false → Env.BotRowB_m111C false Env.lt6_m97D D Δ Γ Ω i F P a u :=
      fun _ => Env.BotIndexB_m102D.toRow_m111C Env.lt6_m97D.rowLt hs F hspP harl hun
        (hOΩ.botIdx false i F P a u ha hspP harl hun)
    by_cases hstr : T_d.IsStruct_m87D
    · exact Env.foldStructAt_m87D hs hOΩ.hideNt.toAt_m113C F hspP harl hun hbi hst hT hstr
    obtain ⟨αs, θ, rfl⟩ : ∃ αs θ, hd = some (αs, θ) := by
      rcases hd with _ | ⟨αs, θ⟩
      · exact absurd (hcons.mpr rfl) (by simp)
      · exact ⟨αs, θ, rfl⟩
    refine Env.foldDispatch_m87D hs hOΩ.hideNt.toAt_m113C F hspP harl hun hbi
      ?_ _ t rfl R R' π Αn Γw hst
    intro R₁ R₁' π₁ Αn₁ Γw₁ αs' τs' T_d₂ hst₁ hT₂ hlenα hα hlenτ hτ hcall hw'
    obtain ⟨Ω₂, hneu, hs₂, hrel₂, hcur₂, root', hget₂, hw⟩ :=
      Env.descTAJ_m97D hs F hst₁ hT₂ hlenα hα hlenτ hτ hcall hw'
    have hI₂ : I Ω₂ := hIst Ω Ω₂ hI hneu.1
    obtain ⟨hsp₂, harl₂, F', Rf', π', Γk, hroot', hPf, hlen', hst'⟩ :=
      Env.retargetCarry_m93 hs F hst₁ hun hspP harl hs₂ hrel₂ hcur₂ hget₂ hw
    rw [← hroot'] at hsp₂ harl₂
    have ha₂ : a ∈ Ω₂.hidden := by
      rw [hrel₂.2.1]
      exact ha
    have hdec : Env.RealDecL_m89A D Δ Γ Env.lt6_m97D Ω₂ :=
      Env.descendC_m89A hs₂ F'
        (Env.promOpen_m89A Env.lt6_m97D.rowLt hs₂ F' ha₂ hsp₂ harl₂ hun
          (hPO Ω₂ F' Rf' hI₂ ha₂ hsp₂ harl₂ hPf (Nat.lt_of_lt_of_le hlen' hm)))
        hsp₂ harl₂ hun (hst'.hend_m102D hs₂ hsp₂ hun) _ Rf' rfl _ F'.τk rfl [] [] F'.fld π'
        (F'.ΑD Δ Γ) Γk hst'
    exact Env.RealDecL_m89A.afterNeutralJ_m97D hs (.single hneu) hdec
  · /- the reservation mode with `congIn` closed; a deeper drop is a fresh promise descent -/
    refine Env.resFalse_m102D hs F (fun h => h.decL_m89A Env.lt6_m97D.rowLt hs)
      (fun h => h.decL_m89A Env.lt6_m97D.rowLt) ha hspP harl hun (hst.hend_m102D hs hspP hun)
      (hOΩ.content hs F ha hspP harl hun) (hOΩ.act false i F P a u ha hspP harl hun) hst hh ?_
    intro Γw' Rc R₁ v_c hlt hrc hP' hdrop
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
    have harl' : ¬ F'.root.InArlArbContent P := by
      rw [hroot']
      exact harl
    have hPf : P = F'.Q₀ ++ .field F'.k :: R₂ := by
      obtain ⟨-, -, hP₂, -⟩ := hst'
      simpa using hP₂
    exact Env.descendC_m89A hs F'
      (Env.promOpen_m89A Env.lt6_m97D.rowLt hs F' ha hsp' harl' hun
        (hPO Ω F' R₂ hI ha hsp' harl' hPf hlt₂))
      hsp' harl' hun (hst'.hend_m102D hs hsp' hun) _ R₂ rfl _ F'.τk rfl [] [] F'.fld π₂
      (F'.ΑD Δ Γ) Γk' hst'

/-- **Round m97D's open parts from round m102D's** (proved): `Env.FoldOpen_m97D` at every
    `I`-state, its field `res` being `Env.foldResAll_m102D`. -/
theorem Env.foldOpen97_of_m102D {Δ : TyVarCtx} {Γ : BC.LftCtx} (I : Env → Prop)
    (hIs : ∀ Ω, I Ω → Env.RealState_m68D D Δ Γ Ω)
    (hIst : ∀ Ω Ω', I Ω → Env.RealStepClass_m75D D Δ Γ Ω Ω' → I Ω')
    (hO : ∀ Ω, I Ω → Env.FoldOpen_m102D D Δ Γ Ω) {Ω : Env} (hI : I Ω) :
    Env.FoldOpen_m97D D Δ Γ Ω :=
  ⟨(hO Ω hI).hideNt,
    fun i F P a u ha hspP harl hun R R' N Rrest π t Αn Γw hst hh =>
      Env.foldResAll_m102D I hIs hIst hO _ Ω i F P a u R R' N Rrest π t Αn Γw hI le_rfl ha hun
        hspP harl hst (.inr hh),
    (hO Ω hI).botIdx false⟩

/-! ## The hidden half with `res` and the content's `res` closed -/

/-- Proof-only (round m102D): **the open parts of the hidden half for the measure `lt`** (round
    m89A's `Env.OpenCongL_m89A` with `res` and the content's `res` closed): `fold` (as there;
    S4 at round m92C's order), `act` of kind `false` and the content's open parts
    `Env.ContentOpenL_m102D` (both asked on the root's folded spine, out of activated content). -/
structure Env.OpenCongL_m102D (D : BC.DeclCtx) (Δ : TyVarCtx) (Γ : BC.LftCtx)
    (lt : Env → Env → Prop) (Ω : Env) : Prop where
  fold : ∀ (i : Nat) (F : Env.FoldSite_m73D D Ω i) (P : PathElems) (a : Lifetime) (u : Value)
    (Γk : BC.LftCtx) (Rf : PathElems),
    a ∈ Ω.hidden → ¬ F.root.LandedAt D Ω P a → u.LandNode_m62D a →
    P = F.Q₀ ++ .field F.k :: Rf → Value.NoDropBelow_m76D D Γk F.fld Rf u a →
    ∀ (R : PathElems) (R' : BC.PathElems) (N : Value) (Rrest : PathElems)
      (π : List HStep_m61D) (t : BC.Ty) (Αn : BC.LftSet) (Γw : BC.LftCtx),
      Env.DescState_m73D D Δ Γ Ω i F P a u R R' N Rrest π t Αn Γw →
      (∃ (T : String) (n : Nat) (hd : Option AdtHeader) (τs : List BC.Ty) (vs : List Value)
        (ηs : List Lifetime) (φ : Bool), N = .adt T n false hd τs vs ηs none φ) →
      Env.RealDecL_m89A D Δ Γ lt Ω
  act : ∀ (i : Nat) (F : Env.FoldSite_m73D D Ω i) (P : PathElems) (a : Lifetime) (u : Value),
    a ∈ Ω.hidden → F.root.FoldedSpineAlong P → ¬ F.root.InArlArbContent P →
    u.LandNode_m62D a → Env.ActOpen_m102D false (Env.RealDecL_m89A D Δ Γ lt Ω) D Δ Γ Ω i F P a u
  content : ∀ (i : Nat) (F : Env.FoldSite_m73D D Ω i) (P : PathElems) (a : Lifetime)
    (u : Value), a ∈ Ω.hidden → F.root.FoldedSpineAlong P → ¬ F.root.InArlArbContent P →
    u.LandNode_m62D a → Env.ContentOpenL_m102D D Δ Γ Ω i F P a u (Env.RealDecL_m89A D Δ Γ lt Ω)

/-- **The hidden selection with `res` closed** (round m89A's `Env.selectInL_m89A`; its `res` is
    now `Env.resFalse_m102D`, whose deeper drops are this selection's own re-seed `hdeep`). -/
theorem Env.selectInL_m102D {Δ : TyVarCtx} {Γ : BC.LftCtx} {Ω : Env} {lt : Env → Env → Prop}
    (hlt : Env.RowLt_m89A D Δ Γ lt) (hs : Env.RealState_m68D D Δ Γ Ω)
    (hO : Env.OpenCongL_m102D D Δ Γ lt Ω) {i : Nat} {x : String}
    {root : Value} {P : PathElems} {a : Lifetime} {u : Value}
    (hb : Ω.bindings[i]? = some (.named x, root))
    (ha : a ∈ Ω.hidden) (hla : ¬ root.LandedAt D Ω P a) (hun : u.LandNode_m62D a)
    (hsp : root.FoldedSpineAlong P) :
    ∀ (m : Nat) (F : Env.FoldSite_m73D D Ω i) (Rrest : PathElems) (π : List HStep_m61D)
      (Γk : BC.LftCtx), Rrest.length = m → F.root = root →
      Env.DescState_m73D D Δ Γ Ω i F P a u [] [] F.fld Rrest π F.τk (F.ΑD Δ Γ) Γk →
      Value.NoDropBelow_m76D D Γk F.fld Rrest u a → Env.RealDecL_m89A D Δ Γ lt Ω := by
  intro m
  induction m using Nat.strong_induction_on with
  | _ m ihm =>
  intro F Rrest π Γk hm hroot hst hnb
  subst hroot
  have hmem : (BC.Binder.named F.x, F.root) ∈ Ω.bindings := List.mem_of_getElem? F.hget
  have hP : P = F.Q₀ ++ .field F.k :: Rrest := by
    obtain ⟨-, -, hP, -⟩ := hst
    simpa using hP
  have hrd : Read F.root P u := by
    obtain ⟨-, -, -, hsp', -⟩ := hst
    rw [hP]
    exact F.hrK.append (.fieldAdt rfl (List.getElem?_eq_getElem F.hk) rfl hsp'.read_m73D)
  have hwfu := Value.WellFormed.read_at_spine hrd (hs.1.bindingsWf _ hmem) hsp
  have harl : ¬ F.root.InArlArbContent P := (Value.spine_of_unlanded_m89A hla).2
  by_contra hno
  have hdeep : ∀ (Γw : BC.LftCtx) (Rc R₁ : PathElems) (v_c : Value), Read F.fld Rc v_c →
      P = F.Q₀ ++ .field F.k :: (Rc ++ R₁) →
      Value.FoldDropIn_m76D D Δ (Env.hctx Γ Ω) Γw v_c R₁ u a → Env.RealDecL_m89A D Δ Γ lt Ω := by
    intro Γw Rc R₁ v_c hrc hP' hdrop
    obtain ⟨Q₁, T, n, αs, θ₀, τs, vs, ηs, φ, j, hj, R₂, π₂, T_d, hj', Γk', Α', hR₁, hr₁, hsp₂,
      hT, hΓ, -, -, hse, hns, -, hnb'⟩ := hdrop
    have hrK' : Read F.root (F.Q₀ ++ .field F.k :: (Rc ++ Q₁))
        (.adt T n false (some (αs, θ₀)) τs vs ηs none φ) :=
      F.hrK.append (.fieldAdt rfl (List.getElem?_eq_getElem F.hk) rfl (hrc.append hr₁))
    have hR' : P = (F.Q₀ ++ .field F.k :: (Rc ++ Q₁)) ++ .field j :: R₂ := by
      rw [hP', hR₁]
      simp
    obtain ⟨F', hroot', -, hst', hnb''⟩ := Env.descSeedAt_m82A hs F.hget F.hcur hla hsp hj hj' hR'
      hrK' hsp₂ hT hΓ hse hns hnb'
    have hlt' : R₂.length < m := by
      have h2 : Rrest = Rc ++ R₁ := by
        rw [hP] at hP'
        simpa using hP'
      rw [← hm, h2, hR₁]
      simp only [List.length_append, List.length_cons]
      omega
    exact ihm R₂.length hlt' F' R₂ π₂ Γk' rfl hroot' hst' hnb''
  have h73 : Env.DropOpen_m73D D Δ Γ Ω i F P a u :=
    ⟨fun R R' N Rr π' t Αn Γw' hst' hN =>
      (hno (hO.fold i F P a u Γk Rrest ha hla hun hP hnb R R' N Rr π' t Αn Γw' hst' hN)).elim,
     fun R R' N Rr π' t Αn Γw' hst' hh =>
      (hno (Env.resFalse_m102D (c := true) hs F (fun h => h.decL_m89A hlt hs)
        (fun h => h.decL_m89A hlt) ha hsp harl hun (fun hnr => Value.endNode_m73D hwfu hun hnr)
        (hO.content i F P a u ha hsp harl hun) (hO.act i F P a u ha hsp harl hun)
        hst'.toB_m82A hh (fun Γw Rc R₁ v_c _ => hdeep Γw Rc R₁ v_c))).elim,
     Env.vmlSelf_m74D hs F hla hun, Env.drOther_m74D hs F ha hla hun⟩
  exact hno (Env.RowAt_m73D.decL_m89A hlt hs (Env.descend_m73D hs F h73 hla hun
    (fun hnr => Value.endNode_m73D hwfu hun hnr) _ Rrest rfl _ F.τk rfl [] [] F.fld π (F.ΑD Δ Γ) Γk
    hst))

/-- **The hidden coverage with `res` closed** (round m89A's `Env.hiddenCoverL_m89A` over
    `Env.selectInL_m102D`). -/
theorem Env.hiddenCoverL_m102D {Δ : TyVarCtx} {Γ : BC.LftCtx} {Ω : Env} {lt : Env → Env → Prop}
    (hlt : Env.RowLt_m89A D Δ Γ lt) (hs : Env.RealState_m68D D Δ Γ Ω)
    (hO : Env.OpenCongL_m102D D Δ Γ lt Ω) (hn : ¬ Env.HiddenRealized_m65D D Ω) :
    Env.RealDecL_m89A D Δ Γ lt Ω := by
  have hex : ∃ (i : Nat) (x : String) (root : Value) (P : PathElems) (a : Lifetime),
      Ω.bindings[i]? = some (.named x, root) ∧ root.LandSubjectAt P a ∧
      i < Ω.curFrame.bindings.length ∧ a ∈ Ω.hidden ∧ ¬ root.LandedAt D Ω P a := by
    by_contra hno
    exact hn fun i x root P a hb hl hi ha => by
      by_contra hla
      exact hno ⟨i, x, root, P, a, hb, hl, hi, ha, hla⟩
  obtain ⟨i, x, root, P, a, hb, hl, hi, ha, hla⟩ := hex
  obtain ⟨hsp, u, hun, hdrop⟩ := Env.unrealized_innerDrop_m76D hs.1.toWellFormed hs.2.1
    hs.2.2.2.2.2.2.2 hb hl ha hla
  obtain ⟨F, Rrest, π, Γw, hroot, hst, hnb⟩ := Env.descSeedIn_m76D hs hb hi hla hsp hdrop
  exact Env.selectInL_m102D hlt hs hO hb ha hla hun hsp _ F Rrest π Γw rfl hroot hst hnb

/-- **The hidden half's open parts from the state's** (proved): `fold` is S4 (round m102D's
    joint induction, after forgetting the `⊥` closure), `act` and `content` are fields of
    `Env.FoldOpen_m102D`. -/
theorem Env.openCongL_m102D {Δ : TyVarCtx} {Γ : BC.LftCtx} (I : Env → Prop)
    (hIs : ∀ Ω, I Ω → Env.RealState_m68D D Δ Γ Ω)
    (hIst : ∀ Ω Ω', I Ω → Env.RealStepClass_m75D D Δ Γ Ω Ω' → I Ω')
    (hO : ∀ Ω, I Ω → Env.FoldOpen_m102D D Δ Γ Ω) {Ω : Env} (hI : I Ω) :
    Env.OpenCongL_m102D D Δ Γ Env.lt6_m97D Ω :=
  ⟨fun i F P a u _ _ ha hla hun _ _ R R' N Rrest π t Αn Γw hst hN =>
    Env.foldResAll_m102D I hIs hIst hO _ Ω i F P a u R R' N Rrest π t Αn Γw hI le_rfl ha hun
      (Value.spine_of_unlanded_m89A hla).1 (Value.spine_of_unlanded_m89A hla).2
      (Env.DescStateC_m89A.forget_m89A (c := true) hst.toB_m82A) (.inl hN),
   fun i F P a u ha hspP harl hun => (hO Ω hI).act false i F P a u ha hspP harl hun,
   fun i F P a u ha hspP harl hun =>
     (hO Ω hI).content (hIs Ω hI) (i := i) (P := P) (a := a) (u := u) F ha hspP harl hun⟩

/-! ## The pass -/

/-- **The realization pass before a call, with `res` closed** (proved, round m102D, from the
    named open parts below; round m97D's `Env.callRealize_m97D` with a reduced hypothesis list).
    Round m92C's `Env.callRealizeEC_of_order_m92C` at `Env.lt6_m97D`; the hidden cover is
    `Env.hiddenCoverL_m102D`, the promise cover round m89A's `Env.promiseSelect_m89A` with the
    promise open parts from `Env.foldOpen97_of_m102D` (their `res` is `Env.foldResAll_m102D`).
    The side invariant `I` is abstract (`I := fun _ => True` is admissible).

    Hypotheses, asked only at the EC states of the run related to the start and satisfying `I`:
    * `hkeep` — `Env.RealStepKeeps_m76D` (every restricted step keeps the EC `sim_inv` and the
      relation). Verdict: open — round m75D proved it for `rewriteK`, `dres`, `arl` up to
      `fks_view_all`; that conjunct is FALSE at BC-reachable states (rounds m88B, m93B) and its
      removal is under attack (round m99B);
    * `hI`, `h₀` — the side invariant (trivial at `I := True`);
    * `hO` — `Env.FoldOpen_m102D` (verdicts in its docstring): `hideNt` (TRUE-argued; m91D's four
      hypotheses), `botIdx` (TRUE on the crates, UNKNOWN in general), `act` of both kinds
      (TRUE-argued at crate R3, UNKNOWN in general), `contentFold` (TRUE-argued; S4's twins along
      `Value.SLPathR_m82A` missing). The first three are the index question (round m101C).
    Superseded by round m104D's `Env.callRealize_m104D` (no `contentFold`).
    No longer asked (closed in round m102D): round m97D's `res` (promise descent), round m78A's
    `congIn` and round m82A's content `res` (hidden half), round m82A's content `bot` (now the
    `⊥` row of kind `true` from `botIdx true`); round m97D's `hact` is the field `act` at kind
    `false`, its `hcontent` the fields `contentFold`, `botIdx true`, `act true`. -/
theorem Env.callRealize_m102D {Δ : TyVarCtx} {Γ : BC.LftCtx} {Ω₀ : Env} (I : Env → Prop)
    (hkeep : Env.RealStepKeeps_m76D D Δ Γ)
    (hI : ∀ Ω Ω', Env.SimInvariantEC_m68D D Δ Γ [] Ω → I Ω →
      Env.RealStepClass_m75D D Δ Γ Ω Ω' → I Ω') (h₀ : I Ω₀)
    (hO : ∀ Ω, Env.SimInvariantEC_m68D D Δ Γ [] Ω → I Ω → Env.RealRel_m68D Ω₀ Ω →
      Env.FoldOpen_m102D D Δ Γ Ω) :
    Env.CallRealizeEC_m68D D Δ Γ Ω₀ := by
  let J : Env → Prop := fun Ω =>
    Env.SimInvariantEC_m68D D Δ Γ [] Ω ∧ I Ω ∧ Env.RealRel_m68D Ω₀ Ω
  have hJs : ∀ Ω, J Ω → Env.RealState_m68D D Δ Γ Ω := fun Ω hJ => hJ.1.realState_m68D
  have hJst : ∀ Ω Ω', J Ω → Env.RealStepClass_m75D D Δ Γ Ω Ω' → J Ω' := by
    intro Ω Ω' hJ hst
    obtain ⟨-, hinv', hrel'⟩ := hkeep Ω Ω' hJ.1 hst
    exact ⟨hinv', hI Ω Ω' hJ.1 hJ.2.1 hst, hJ.2.2.trans hrel'⟩
  have hJO : ∀ Ω, J Ω → Env.FoldOpen_m102D D Δ Γ Ω := fun Ω hJ => hO Ω hJ.1 hJ.2.1 hJ.2.2
  refine Env.callRealizeEC_of_order_m92C (μ₅ := Env.foldedCnt_m81D) (μ₆ := Env.visShr_m81D) I
    hkeep hI ?_ h₀
  refine Env.jointCover_of_halves_m92C ?_ ?_
  · intro Ω hinv hi hrel hn
    have hJ : J Ω := ⟨hinv, hi, hrel⟩
    exact Env.StepLtJ_m92C.toStepJ (μ₅ := Env.foldedCnt_m81D) (μ₆ := Env.visShr_m81D)
      (Env.hiddenCoverL_m102D Env.lt6_m97D.rowLt hinv.realState_m68D
        (Env.openCongL_m102D J hJs hJst hJO hJ) hn)
  · intro Ω hinv hi hrel _ hn
    have hJ : J Ω := ⟨hinv, hi, hrel⟩
    exact Env.StepLtJ_m92C.toStepJ (μ₅ := Env.foldedCnt_m81D) (μ₆ := Env.visShr_m81D)
      (Env.promiseSelect_m89A Env.lt6_m97D.rowLt hinv.realState_m68D hn
        (Env.promOpenAll_m97D J hJs hJst (fun Ω' hJ' => Env.foldOpen97_of_m102D J hJs hJst hJO hJ')
          hJ))

end BorrowCheck.LLBCA

end
