module

public import BorrowCheck.LLBCA.Proofs.Sim.Environment.HidingShapesProm89

@[expose] public section

/-! # The promise descent, the `⊥` row from a descent state, and the joint pass (round m89A)

`reports/bc3-wA-m89.md`, round m79C's plan P1 + P2 (`reports/bc3-wC-m79.md` cp. 2.4, 5.3).

* **P1** `Env.descRowBot_m89A`: Subtype-Bot at a node of a promise-descent state (kind
  `(false, false)`: no `⊥` closure) gives the `⊥` row (`Env.botRowL_m89A`), given the
  forgettability of the node at **the value's index** (`Env.BotIndex_m89A`; the descent has it at
  the derivation's index — round m79C's risk (i), the O1 shape of round m76D). At the landing node
  itself Subtype-Bot is a contradiction (the loan, forgettable at `false`, would be dead).
* **P2** `Env.promiseSelect_m89A`: an unrealized promise pair (`Env.promiseUnrealized_m79C`: a fold
  drop on the root path, which lies on the folded spine out of activated content) seeds a promise
  descent (`Env.descSeedC_m89A`, no `¬ LandedAt` needed), run by `Env.descendC_m89A` with the
  rows of the interface `Env.RowLt_m89A` as hooks; open: `fold`, `res` (as for the hidden half)
  and the index fact. The hidden half over the same abstract measure
  (`Env.hiddenCoverL_m89A`: round m82A's selection with the goal `Env.RealDecL_m89A`) and the joint
  pass `Env.callRealizeEC_m89A`: `HiddenRealized ∧ PromiseRealized` from the open fields and the
  step-keeping obligation `Env.RealStepKeeps_m76D`. -/

namespace BorrowCheck.LLBCA

open BorrowCheck.LLBCA.HidingShapes

variable {D : BC.DeclCtx}

/-! ## P1: the `⊥` row from a descent state -/

/-- Proof-only (round m89A): **the index fact of the `⊥` row**: at every promise-descent state at
    a `⊥` target, the node's forgettability at the derivation's index `Αn` gives it at the
    value's index (`Value.alphaAt` from the fold's index along the loan path), which the `⊥` wrap's
    well-formedness asks. Verdict: TRUE on crates PAB2C / PDR / PNF (every index on their paths is
    `∅`, `Env.BotIndex_m89A.of_retarget` with `BC.LftSet.retarget_empty_m89A`; scratch
    `Tests/M89AIndexScratch.lean`); UNKNOWN in general: below a visible shared loan typed by
    Subtype-SharedLoan at a longer lifetime the derivation's index holds the longer lifetime and the
    value's index the shorter one (round m76D's O1 shape). Round m101C: **FALSE as stated** (crates
    O1BOT / R-BOT, `reports/bc3-wC-m101.md` cp. 3: a tuple whose sibling shared loan is covered by
    the derivation's index only). Round m111C: not asked by the pass `Env.callRealize_m111C`, whose
    `⊥` row is the `⊥` mode (`Env.botRowB_m111C`); kept for the older passes. -/
def Env.BotIndex_m89A (D : BC.DeclCtx) (Δ : TyVarCtx) (Γ : BC.LftCtx) (Ω : Env) (i : Nat)
    (F : Env.FoldSite_m73D D Ω i) (P : PathElems) (a : Lifetime) (u : Value) : Prop :=
  ∀ (R : PathElems) (R' : BC.PathElems) (N : Value) (Rrest : PathElems) (π : List HStep_m61D)
    (τ_b : BC.Ty) (Αn : BC.LftSet) (Γw : BC.LftCtx),
    Env.DescStateC_m89A false false D Δ Γ Ω i F P a u R R' N Rrest π (.bot τ_b) Αn Γw →
    BC.Forgettable D Δ.toBC (Env.hctx Γ Ω) Αn false N.toBC →
    BC.Forgettable D Δ.toBC (Env.hctx Γ Ω) (Value.alphaAt (Env.hctx Γ Ω) (F.ΑK Γ) F.fld R) false
      N.toBC

/-- The empty index retargets to any index. -/
theorem BC.LftSet.retarget_empty_m89A {Γ : BC.LftCtx} {Α' : BC.LftSet} :
    BC.LftSet.Retarget Γ ∅ Α' := by
  intro β hβ
  exact absurd hβ (Finset.notMem_empty β)

/-- **The index fact from a retarget** of the derivation's index to the value's. -/
theorem Env.BotIndex_m89A.of_retarget {Δ : TyVarCtx} {Γ : BC.LftCtx} {Ω : Env} {i : Nat}
    {F : Env.FoldSite_m73D D Ω i} {P : PathElems} {a : Lifetime} {u : Value}
    (h : ∀ (R : PathElems) (R' : BC.PathElems) (N : Value) (Rrest : PathElems)
      (π : List HStep_m61D) (τ_b : BC.Ty) (Αn : BC.LftSet) (Γw : BC.LftCtx),
      Env.DescStateC_m89A false false D Δ Γ Ω i F P a u R R' N Rrest π (.bot τ_b) Αn Γw →
      BC.LftSet.Retarget (Env.hctx Γ Ω) Αn (Value.alphaAt (Env.hctx Γ Ω) (F.ΑK Γ) F.fld R)) :
    Env.BotIndex_m89A D Δ Γ Ω i F P a u :=
  fun R R' N Rrest π τ_b Αn Γw hst hf => hf.retargetOr (.inr (h R R' N Rrest π τ_b Αn Γw hst))

/-- **The `⊥` row from a descent state** (round m79C's plan P1): Subtype-Bot at the node `N` of a
    promise-descent state (premises of `BC.SubtypeTF.bot`) gives a decrease of any measure of the
    interface: `N` is not the landing node (there the loan would be dead, so the target would
    reflect the subject), so it has a spine child and is no wrapper; the site is open (the path
    lies on the root's folded spine, out of activated content); the field re-checks with `N`'s
    view replaced by `⊥τ_b` through the descent's rebuild (reflexive leaf); the forgettability at
    the value's index is the index fact. -/
theorem Env.descRowBot_m89A {Δ : TyVarCtx} {Γ : BC.LftCtx} {Ω : Env} {i : Nat}
    {lt : Env → Env → Prop} (hlt : Env.RowLt_m89A D Δ Γ lt) (hs : Env.RealState_m68D D Δ Γ Ω)
    (F : Env.FoldSite_m73D D Ω i) {P : PathElems} {a : Lifetime} {u : Value}
    (hspP : F.root.FoldedSpineAlong P) (harl : ¬ F.root.InArlArbContent P)
    (hun : u.LandNode_m62D a) (hidx : Env.BotIndex_m89A D Δ Γ Ω i F P a u) :
    ∀ (R : PathElems) (R' : BC.PathElems) (N : Value) (Rrest : PathElems)
      (π : List HStep_m61D) (τ_b : BC.Ty) (Αn : BC.LftSet) (Γw : BC.LftCtx),
      Env.DescStateC_m89A false false D Δ Γ Ω i F P a u R R' N Rrest π (.bot τ_b) Αn Γw →
      ¬ N.HoldsLiveRes → BC.Forgettable D Δ.toBC (Env.hctx Γ Ω) Αn false N.toBC →
      BC.Compat D τ_b N.toBC → τ_b.WellFormed D Δ.toBC → Env.RealDecL_m89A D Δ Γ lt Ω := by
  intro R R' N Rrest π τ_b Αn Γw hst hnr hf hc hwb
  have hfv := hidx R R' N Rrest π τ_b Αn Γw hst hf
  obtain ⟨hpath, hread, hP, hsp, -, hreb, -, -, hle, -, hns, -⟩ := hst
  have hD : D.WellFormed := hs.1.declsWf
  have hmem : (BC.Binder.named F.x, F.root) ∈ Ω.bindings := List.mem_of_getElem? F.hget
  cases Rrest with
  | nil =>
      exfalso
      obtain ⟨rfl, rfl⟩ : N = u ∧ π = [] := by
        cases hsp
        exact ⟨rfl, rfl⟩
      have hrd : Read F.root P N := by
        rw [hP, List.append_nil]
        exact F.hrK.append (.fieldAdt rfl (List.getElem?_eq_getElem F.hk) rfl hread)
      have hwfu := Value.WellFormed.read_at_spine hrd (hs.1.bindingsWf _ hmem) hspP
      have hNwf : N.toBC.WellFormed D Δ.toBC :=
        (hpath.read_toBC hread).wellFormed (Env.field_toBC_wf_m69D hs.1 F.hget F.hQ F.hrK F.hk)
      rcases Value.endNode_m73D hwfu hun (fun h => hnr h.holds) with hdead | ⟨b, X, hu, hab⟩
      · exact hns ⟨Γw, _, .nil, hle.lftDead hdead⟩
      · rw [hu] at hf hNwf
        have hh := hf.forgetHead hD hNwf
        simp only [BC.ForgetHead, BC.LftVar.toFree?_ofOpt] at hh
        obtain ⟨hdb | hdb, -⟩ := hh
        · cases hdb
        · exact hns ⟨Γw, _, .nil, hle.lftDead (BC.LftDead.leDead hdb hab)⟩
  | cons e rest =>
      have hNw : ¬ N.IsWrapP_m79C := by
        intro hw
        cases hsp with
        | box | mutBorrow | tuple | variants | adt | fakeMutLoan | shrLoan | resLoan | ite =>
            simp [Value.IsWrapP_m79C] at hw
      have hsp' : F.root.FoldedSpineAlong ((F.Q₀ ++ .field F.k :: R) ++ e :: rest) := by
        rw [hP] at hspP
        simpa using hspP
      have harl' : ¬ F.root.InArlArbContent ((F.Q₀ ++ .field F.k :: R) ++ e :: rest) := by
        rw [hP] at harl
        simpa using harl
      exact Env.botRowL_m89A hlt hs F.hcur F.hget F.hQ F.hrK F.hk hpath hread hNw
        (Env.wrapSiteOpen_of_spine_m89A F.hget hsp' harl') hfv (BC.Compat.symm hc) hwb
        (fun σ' hr T_d' hT' hk'' => by
          cases F.hT.unique hT'
          exact (F.upTF_m490B (hreb _ σ' hr (.refl rfl))).toSubtype)
        (fun hff σ' hr T_d' hT' hk'' => by
          cases F.hT.unique hT'
          exact F.ff0_m490B hff (hreb _ σ' hr (.refl rfl)).toSubtype)

/-! ## P2: the promise descent -/

/-- **A fold drop seeds a promise descent** (round m89A; round m73D's `Env.descSeed_m73D` without
    the `⊥` closure, hence without `¬ LandedAt`: only the folded spine of the path is used). -/
theorem Env.descSeedC_m89A {Δ : TyVarCtx} {Γ : BC.LftCtx} {Ω : Env}
    (hs : Env.RealState_m68D D Δ Γ Ω) {i : Nat} {x : String} {root : Value} {P : PathElems}
    {a : Lifetime} {u : Value} (hb : Ω.bindings[i]? = some (.named x, root))
    (hi : i < Ω.curFrame.bindings.length) (hsp : root.FoldedSpineAlong P)
    (hdrop : Value.FoldDrop_m70D D Δ (Env.hctx Γ Ω) (Env.hctx Γ Ω) root P u a) :
    ∃ (F : Env.FoldSite_m73D D Ω i) (Rrest : PathElems) (π : List HStep_m61D)
      (Γw : BC.LftCtx), F.root = root ∧
      Env.DescStateC_m89A false false D Δ Γ Ω i F P a u [] [] F.fld Rrest π F.τk (F.ΑD Δ Γ) Γw := by
  obtain ⟨Q₀, T, n, αs, θ₀, τs, vs, ηs, φ, k, hk, R', π', T_d₀, hk'₀, Γk, Α', hR, hr, hsp',
    hT₀, hΓ, -, -, hse, hns, -⟩ := hdrop
  have hwf := hs.1
  have hD : D.WellFormed := hwf.declsWf
  have hmem : (BC.Binder.named x, root) ∈ Ω.bindings := List.mem_of_getElem? hb
  have hQ : root.FoldedSpineAlong Q₀ := Value.FoldedSpineAlong.prefix_m73D (hR ▸ hsp)
  have hwfK := Value.WellFormed.read_at_spine hr (hwf.bindingsWf _ hmem) hQ
  obtain ⟨T_d, hT, -, -, -, -, -, -, hlen, -, hty, hvs, -⟩ := hwfK
  cases hT₀.unique hT
  simp only [Bool.false_eq_true, if_false, Option.map_some, Option.getD_some] at hlen hty
  have hwfk := Values.WellFormed.get hvs k hk
  have hfwf : vs[k].toBC.WellFormed D Δ.toBC := (hwfk.weak hD).toBCWF
  /- round m490B: the seed is the chosen provider's typing, at `∅` when R10.3 holds -/
  have hsubBC : BC.Subtype D Δ.toBC (Env.hctx Γ Ω) (Env.foldIdx_m490B D Δ Γ Ω root Q₀)
      vs[k].toBC (T_d₀.fieldTypesExists n αs τs (ηs.map some))[k] :=
    Env.foldTyping_idx_m490B hs i x root Q₀ T n αs θ₀ τs vs ηs φ T_d₀ hb hQ hr hT₀ k hk hk'₀
  obtain ⟨hτw, hτv⟩ := Env.fieldNode_wf_valid_m69D hwf hb hQ hr hT hk'₀ .nil
  refine ⟨⟨x, root, Q₀, T, n, αs, θ₀, τs, vs, ηs, φ, k, T_d₀, hi, hb, hQ, hr, hk, hT, hk'₀⟩,
    R', π', Γk, rfl, .nil, .base rfl rfl, by simp [hR], hsp', hsubBC.toTransFree hD hfwf,
    fun w σ' hrep hw => ?_, hτw, hτv, hΓ, hse, hns, trivial⟩
  rw [hrep.nil_inv_m73D]
  exact hw

/-- Proof-only (round m89A): **the open parts of the promise descent** at a fold site and subject,
    for the goal "a decrease of `lt`":
    * `fold` — a nested folded ADT on the path (as the hidden half's `fold`; round m79C's P3: the
      continuation inside a retargeted fold carries the descent state; UNKNOWN). Round m97D: at
      round m92C's order it is proved (`Env.promOpenAll_m97D`, from S4 `Env.foldFieldAll_m93`
      and the open parts `Env.FoldOpen_m97D`);
    * `res` — a live reservation on the path (as the hidden half's `res`; round m78A's reservation
      mode is stated for the state with the `⊥` closure and `¬ LandedAt`, so it does not apply
      as is; TRUE-argued: the same rows, D-RES / the content descent);
    * `botIdx` — the index fact of the `⊥` row (`Env.BotIndex_m89A`). -/
structure Env.PromOpen_m89A (D : BC.DeclCtx) (Δ : TyVarCtx) (Γ : BC.LftCtx)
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
  botIdx : Env.BotIndex_m89A D Δ Γ Ω i F P a u

/-- Proof-only (round m89A): the open parts of the promise descent at every fold site and hidden
    subject whose path lies on the root's folded spine, out of activated content. -/
def Env.PromOpenAll_m89A (D : BC.DeclCtx) (Δ : TyVarCtx) (Γ : BC.LftCtx)
    (lt : Env → Env → Prop) (Ω : Env) : Prop :=
  ∀ (i : Nat) (F : Env.FoldSite_m73D D Ω i) (P : PathElems) (a : Lifetime) (u : Value),
    a ∈ Ω.hidden → F.root.FoldedSpineAlong P → ¬ F.root.InArlArbContent P → u.LandNode_m62D a →
    Env.PromOpen_m89A D Δ Γ lt Ω i F P a u

/-- **The hooks and open cases of the promise descent** (kind `(false, false)`, goal a decrease of
    `lt`): `dr` and `wrap` are the rows of the interface; `vmlSelf` is vacuous and `drOther` is
    proved (round m74D, made generic); `bot` is the `⊥` row (P1); `fold`, `res` and the index
    fact are the open parts. -/
theorem Env.promOpen_m89A {Δ : TyVarCtx} {Γ : BC.LftCtx} {Ω : Env} {i : Nat}
    {lt : Env → Env → Prop} (hlt : Env.RowLt_m89A D Δ Γ lt) (hs : Env.RealState_m68D D Δ Γ Ω)
    (F : Env.FoldSite_m73D D Ω i) {P : PathElems} {a : Lifetime} {u : Value}
    (ha : a ∈ Ω.hidden) (hspP : F.root.FoldedSpineAlong P) (harl : ¬ F.root.InArlArbContent P)
    (hun : u.LandNode_m62D a) (hO : Env.PromOpen_m89A D Δ Γ lt Ω i F P a u) :
    Env.DescOpen_m89A false false (Env.RealDecL_m89A D Δ Γ lt Ω) D Δ Γ Ω i F P a u := by
  have hdr : Env.DRHook_m89A false (Env.RealDecL_m89A D Δ Γ lt Ω) D Δ Γ Ω i F :=
    fun _ _ _ _ _ _ _ _ _ _ _ _ hpath hread hβ hτw hτv hfB hcomp hreb =>
      Env.RowAt_m73D.decL_m89A hlt hs
        (Env.descRowDR0C_m89A (b := false) hs F hpath hread hβ hτw hτv hfB hcomp hreb)
  exact ⟨hdr,
    fun _ _ _ _ _ _ hpath hread _ hρ hkill hfN hreb hop =>
      Env.RowAt_m73D.decL_m89A hlt hs (Env.descRowWrap_m73D hs F hpath hread hρ hkill hfN hreb hop),
    hO.fold, hO.res, Env.vmlSelfC_m89A hs F hspP hun, Env.drOtherC_m89A hs F hdr ha hspP hun,
    fun _ => Env.descRowBot_m89A hlt hs F hspP harl hun hO.botIdx⟩

/-- **The promise selection** (round m79C's plan P2, `PromiseSelect`): at a state with
    `Env.RealState_m68D` where `Env.PromiseRealized_m65D` fails, a composite restricted step lowers
    any measure of the interface, given the open parts of the promise descent. An unrealized pair
    has a fold drop on its root path, which lies on the folded spine out of activated content
    (`Env.promiseUnrealized_m79C`); the drop seeds a promise descent (`Env.descSeedC_m89A`), and the
    descent of kind `(false, false)` (`Env.descendC_m89A`) ends on a row. The hidden half is not
    used. -/
theorem Env.promiseSelect_m89A {Δ : TyVarCtx} {Γ : BC.LftCtx} {Ω : Env}
    {lt : Env → Env → Prop} (hlt : Env.RowLt_m89A D Δ Γ lt) (hs : Env.RealState_m68D D Δ Γ Ω)
    (hn : ¬ Env.PromiseRealized_m65D D Ω) (hO : Env.PromOpenAll_m89A D Δ Γ lt Ω) :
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
    (Env.promOpen_m89A hlt hs F ha hsp harl hun (hO i F _ a u ha hsp harl hun)) hsp harl hun
    (fun hnr => Value.endNode_m73D hwfu hun hnr) _ Rrest rfl _ F.τk rfl [] [] F.fld π (F.ΑD Δ Γ) Γw
    hst

end BorrowCheck.LLBCA

end
