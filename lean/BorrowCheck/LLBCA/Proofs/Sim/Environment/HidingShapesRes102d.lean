module

public import BorrowCheck.LLBCA.Proofs.Sim.Environment.HidingShapesProm89Sel

@[expose] public section

/-! # The `⊥` row of either kind (round m102D, task 2: `bot` inside reserved content)

`reports/bc3-wD-m102.md`. Round m79C's `⊥` wrap (`Env.botWrapAt_m79C`), its row over the measure
interface (`Env.botRowL_m89A`) and round m89A's `⊥` row from a promise-descent state
(`Env.descRowBot_m89A`) are stated at loan paths of kind `false` (`Value.SLPathFP`). The wrap
itself is a `Env.FoldFieldRewrite`, which takes a `Value.LoanSpineAlong` path (crossing live
reservations), and `Env.BotWrapAt_m79C` records only that; so the three are generic in the kind
`b` of round m82A with the same proofs (the rebuild along `BC.Ty.LoanReplaceB_m82A b`, the
write along `Value.SLPathB_m82A.write_toBC`). The index fact is asked at the kind
(`Env.BotIndexB_m102D b`; at `b = false` it is round m89A's `Env.BotIndex_m89A`). This closes the
content case `bot` (Subtype-Bot at a node inside reserved content) up to the index fact at kind
`true`. -/

namespace BorrowCheck.LLBCA

open BorrowCheck.LLBCA.HidingShapes

variable {D : BC.DeclCtx}

/-- **The located `⊥` wrap exists at a loan path of either kind** (round m79C's
    `Env.botWrapAt_m79C`, same proof; `b = true`: the path enters reserved content; round m493B:
    with the conditional R10.3 data, as there). -/
theorem Env.botWrapAtB_m102D {b : Bool} {Δ : TyVarCtx} {Γ : BC.LftCtx} {Ω : Env}
    (hs : Env.RealState_m68D D Δ Γ Ω)
    {i : Nat} {x : String} {root : Value} {Q₀ : PathElems} {T : String} {n : Nat}
    {αs : List (Option Lifetime)} {θ₀ : BC.Ty} {τs : List BC.Ty} {vs : List Value}
    {ηs : List Lifetime} {φ : Bool} {k : Nat} {Q : PathElems} {Q' : BC.PathElems}
    {N : Value} {A : BC.Ty}
    (hcur : i < Ω.curFrame.bindings.length) (hget : Ω.bindings[i]? = some (.named x, root))
    (hQ₀ : root.FoldedSpineAlong Q₀)
    (hrK : Read root Q₀ (.adt T n false (some (αs, θ₀)) τs vs ηs none φ)) (hk : k < vs.length)
    (hsQ : vs[k].SLPathB_m82A b Q Q') (hrN : Read vs[k] Q N) (hNw : ¬ N.IsWrapP_m79C)
    (hfB : BC.Forgettable D Δ.toBC (Env.hctx Γ Ω)
      (Value.alphaAt (Env.hctx Γ Ω) (Value.alphaAt (Env.hctx Γ Ω) ∅ root Q₀) vs[k] Q) false N.toBC)
    (hcomp : BC.Compat D N.toBC A) (hA : A.WellFormed D Δ.toBC)
    (hre : ∀ σ', BC.Ty.LoanReplaceB_m82A b vs[k].toBC Q' N.toBC (.bot A) σ' →
      ∀ T_d, D.HasTypeDecl T T_d →
        ∀ (hk' : k < (T_d.fieldTypesExists n αs τs (ηs.map some)).length),
          BC.Subtype D Δ.toBC (Env.hctx Γ Ω) (Value.alphaAt (Env.hctx Γ Ω) ∅ root Q₀) σ'
            (T_d.fieldTypesExists n αs τs (ηs.map some))[k]) :
    ∃ Ω', Env.BotWrapAt_m79C D Δ Γ Ω Ω' i (Q₀ ++ .field k :: Q) ∧ Reorg D Δ Γ Ω Γ Ω' ∧
      Env.RealState_m68D D Δ Γ Ω' ∧ Env.RealRel_m68D Ω Ω' ∧
      ((∀ σ', BC.Ty.LoanReplaceB_m82A b vs[k].toBC Q' N.toBC (.bot A) σ' →
        ∀ T_d, D.HasTypeDecl T T_d →
          ∀ (hk' : k < (T_d.fieldTypesExists n αs τs (ηs.map some)).length),
            BC.Subtype D Δ.toBC (Env.hctx Γ Ω) ∅ σ'
              (T_d.fieldTypesExists n αs τs (ηs.map some))[k]) →
        Env.FoldedFieldsAtEmpty D Δ Γ [] Ω → Env.StepFF_m490B D Δ Γ Ω Ω') := by
  have hwf := hs.1
  have hhw := hs.2.1
  have hD : D.WellFormed := hwf.declsWf
  have hmem : (BC.Binder.named x, root) ∈ Ω.bindings := List.mem_of_getElem? hget
  have hl : Ω.lookup i = some root := by simp [Env.lookup, hget]
  set Γh := Env.hctx Γ Ω
  have hwfK := Value.WellFormed.read_at_spine hrK (hwf.bindingsWf _ hmem) hQ₀
  have hKspine : (Value.adt T n false (some (αs, θ₀)) τs vs ηs none φ).FoldedSpineAlong
      (.field k :: Q) :=
    ⟨vs[k], List.getElem?_eq_getElem hk, Value.LoanSpineAlong.foldedSpine Q hsQ.loanSpine⟩
  have hnwf := Value.WellFormed.read_at_spine
    (Read.cons_iff.mpr ⟨vs[k], by simp [Value.childAt, hk], hrN⟩) hwfK hKspine
  simp only [Value.alphaAt, List.getElem?_eq_getElem hk] at hnwf
  have hrAll : Read root (Q₀ ++ .field k :: Q) N :=
    hrK.append (.fieldAdt rfl (List.getElem?_eq_getElem hk) rfl hrN)
  have hEN : EnvRead Ω ⟨i, Q₀ ++ .field k :: Q⟩ N := .base hl hrAll
  have halN : N.AllValidLifetimes Γh :=
    (hwf.allLive_read_hctx (EnvRead.base (π := ⟨i, []⟩) hl (.base rfl rfl))).read hrAll
  have hHLN : N.HiddenLive Γh := fun η hη =>
    (Env.hctx_live_mem_iff Γ Ω η).mpr (.inr (hEN.hidden_subset η hη))
  have hPf := Value.LoanSpineAlong.foldedSpine Q hsQ.loanSpine
  have hbot : PathElem.bot ∉ Q₀ ++ .field k :: Q := by
    simp only [List.mem_append, List.mem_cons, reduceCtorEq, false_or, not_or]
    exact ⟨hQ₀.var_bot_not_mem.2, hPf.var_bot_not_mem.2⟩
  have hancN : N.AnchorsDead Γh := Read.anchorsDead_of_binding hhw hmem hrAll hbot
  have hforg := Forgettable.of_toBC hD hnwf halN rfl hfB hHLN hancN
  have hcompT : CompatType D N A := by
    unfold CompatType
    exact hcomp
  have hxwf : (Value.bot (some N) A).WellFormed D Δ Γh
      (Value.alphaAt Γh (Value.alphaAt Γh ∅ root Q₀) vs[k] Q) := by
    unfold Value.WellFormed
    exact ⟨hforg, hcompT, hnwf, hA⟩
  have hxal : (Value.bot (some N) A).AllValidLifetimes Γh := by
    unfold Value.AllValidLifetimes
    exact halN
  obtain ⟨f', hwP⟩ := read_write_exists hrN (.bot (some N) A)
  obtain ⟨out, hwK⟩ := read_write_exists hrK
    (.adt T n false (some (αs, θ₀)) τs (vs.set k f') ηs none φ)
  have hrep := hsQ.write_toBC hrN hwP
  have hFR : Env.FoldFieldRewrite D Δ Γ N (.bot (some N) A) Ω (Ω.update i out) :=
    ⟨i, x, root, out, Q₀, T, n, αs, θ₀, τs, vs, ηs, φ, k, hk, Q, f', hcur, hget, hQ₀, hrK, hwK,
      hsQ.loanSpine, hrN, hwP, fun _ => .bot rfl rfl (.refl rfl) hforg hcompT, hxwf, hxal,
      hre _ (by simpa only [Value.toBC] using hrep), rfl⟩
  have hre' := hFR.reorg hwf hhw hs.2.2.1 hs.2.2.2.1 (fun hr => Value.read_botSome_m69D hr)
    fun {Γa} => ⟨fun _ => by simp [Value.AnchorsDead], fun h => by
      simpa [Value.AnchorsContained] using h⟩
  obtain ⟨hr, hs', hrel⟩ := hFR.realStep_m68D hs hre'
    fun r hr => by simpa [Value.resFalseLoans] using hr
  exact ⟨_, ⟨x, root, out, Q₀, T, n, αs, θ₀, τs, vs, ηs, φ, k, hk, Q, f', N, A, rfl, hget, hQ₀,
    hrK, hwK, hsQ.loanSpine, hrN, hwP, hNw, hFR, rfl⟩, hr, hs', hrel, fun h0 _ =>
    Env.stepFF_of_write_m493B hk hget hrK hsQ.loanSpine hrN
      (Write.append hrK (.fieldAdt rfl (List.getElem?_eq_getElem hk) rfl rfl hwP) hwK) rfl
      (fun hN => by simpa only [Value.FFAR] using hN) fun f'' hwP'' T_d hT hk' =>
        h0 _ (by simpa only [Value.toBC] using hsQ.write_toBC hrN hwP'') T_d hT hk'⟩

/-- Proof-only (round m102D): **the index fact of the `⊥` row at kind `b`** (round m89A's
    `Env.BotIndex_m89A` at states of kind `(b, false)`; at `b = false` it is that fact,
    `Env.BotIndex_m89A.toB_m102D`). At `b = true` the derivation's index inside reserved content
    is the filtered index of the reservation (`filterLe α Αn`, Subtype-ReservedLoan) and the
    value's index filters by the reservation's initial lifetime (`α₀`). Verdict: FALSE as stated
    (round m101C, crates O1BOT / R-BOT; replaced in round m111C by the `⊥` mode,
    `Env.botRowB_m111C`); TRUE where every index on the path is `∅`
    (`BC.LftSet.retarget_empty_m89A`); formerly UNKNOWN in general (the O1 shape of
    round m76D, and at `b = true` also a shortened reservation `α ≤ α₀`, which is the harmless
    direction: `filterLe α X ⊆ filterLe α₀ X`). -/
def Env.BotIndexB_m102D (b : Bool) (D : BC.DeclCtx) (Δ : TyVarCtx) (Γ : BC.LftCtx) (Ω : Env)
    (i : Nat) (F : Env.FoldSite_m73D D Ω i) (P : PathElems) (a : Lifetime) (u : Value) : Prop :=
  ∀ (R : PathElems) (R' : BC.PathElems) (N : Value) (Rrest : PathElems) (π : List HStep_m61D)
    (τ_b : BC.Ty) (Αn : BC.LftSet) (Γw : BC.LftCtx),
    Env.DescStateC_m89A b false D Δ Γ Ω i F P a u R R' N Rrest π (.bot τ_b) Αn Γw →
    BC.Forgettable D Δ.toBC (Env.hctx Γ Ω) Αn false N.toBC →
    BC.Forgettable D Δ.toBC (Env.hctx Γ Ω) (Value.alphaAt (Env.hctx Γ Ω) (F.ΑK Γ) F.fld R) false
      N.toBC

/-- Round m89A's index fact is the one of kind `false`. -/
theorem Env.BotIndex_m89A.toB_m102D {Δ : TyVarCtx} {Γ : BC.LftCtx} {Ω : Env} {i : Nat}
    {F : Env.FoldSite_m73D D Ω i} {P : PathElems} {a : Lifetime} {u : Value}
    (h : Env.BotIndex_m89A D Δ Γ Ω i F P a u) : Env.BotIndexB_m102D false D Δ Γ Ω i F P a u := h

/-- **The `⊥` row of either kind gives a decrease** (round m89A's `Env.botRowL_m89A`; round
    m493B: with the field's re-check at `∅` under R10.3, `hre0`, for the step's R10.3 data). -/
theorem Env.botRowLB_m102D {b : Bool} {Δ : TyVarCtx} {Γ : BC.LftCtx} {lt : Env → Env → Prop}
    (hlt : Env.RowLt_m89A D Δ Γ lt) {Ω : Env} (hs : Env.RealState_m68D D Δ Γ Ω)
    {i : Nat} {x : String} {root : Value} {Q₀ : PathElems} {T : String} {n : Nat}
    {αs : List (Option Lifetime)} {θ₀ : BC.Ty} {τs : List BC.Ty} {vs : List Value}
    {ηs : List Lifetime} {φ : Bool} {k : Nat} {Q : PathElems} {Q' : BC.PathElems}
    {N : Value} {A : BC.Ty}
    (hcur : i < Ω.curFrame.bindings.length) (hget : Ω.bindings[i]? = some (.named x, root))
    (hQ₀ : root.FoldedSpineAlong Q₀)
    (hrK : Read root Q₀ (.adt T n false (some (αs, θ₀)) τs vs ηs none φ)) (hk : k < vs.length)
    (hsQ : vs[k].SLPathB_m82A b Q Q') (hrN : Read vs[k] Q N) (hNw : ¬ N.IsWrapP_m79C)
    (hop : Env.WrapSiteOpen_m72D Ω i (Q₀ ++ .field k :: Q))
    (hfB : BC.Forgettable D Δ.toBC (Env.hctx Γ Ω)
      (Value.alphaAt (Env.hctx Γ Ω) (Value.alphaAt (Env.hctx Γ Ω) ∅ root Q₀) vs[k] Q) false N.toBC)
    (hcomp : BC.Compat D N.toBC A) (hA : A.WellFormed D Δ.toBC)
    (hre : ∀ σ', BC.Ty.LoanReplaceB_m82A b vs[k].toBC Q' N.toBC (.bot A) σ' →
      ∀ T_d, D.HasTypeDecl T T_d →
        ∀ (hk' : k < (T_d.fieldTypesExists n αs τs (ηs.map some)).length),
          BC.Subtype D Δ.toBC (Env.hctx Γ Ω) (Value.alphaAt (Env.hctx Γ Ω) ∅ root Q₀) σ'
            (T_d.fieldTypesExists n αs τs (ηs.map some))[k])
    (hre0 : Env.FoldedFieldsAtEmpty D Δ Γ [] Ω →
      ∀ σ', BC.Ty.LoanReplaceB_m82A b vs[k].toBC Q' N.toBC (.bot A) σ' →
        ∀ T_d, D.HasTypeDecl T T_d →
          ∀ (hk' : k < (T_d.fieldTypesExists n αs τs (ηs.map some)).length),
            BC.Subtype D Δ.toBC (Env.hctx Γ Ω) ∅ σ'
              (T_d.fieldTypesExists n αs τs (ηs.map some))[k]) :
    Env.RealDecL_m89A D Δ Γ lt Ω := by
  obtain ⟨Ω', hat, -, -, -, hFF⟩ := Env.botWrapAtB_m102D hs hcur hget hQ₀ hrK hk hsQ hrN hNw hfB
    hcomp hA hre
  have hl := hlt.bot hat hop
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, N₁, A₁, -, -, -, -, -, -, -, -, -,
    hFR, -⟩ := hat
  exact ⟨Ω', .single (.rewriteK (N := N₁) (u := .bot (some N₁) A₁) hFR
    (fun hr => Value.read_botSome_m69D hr)
    (fun {Γa} => ⟨fun _ => by simp [Value.AnchorsDead], fun h => by
      simpa [Value.AnchorsContained] using h⟩)
    (fun r hr => by simpa [Value.resFalseLoans] using hr) Value.MbFoldBack_m119D.botWrap_m119D
    (fun hff => hFF (hre0 hff) hff)), hl⟩

/-- **The `⊥` row from a descent state of kind `(b, false)`** (round m89A's
    `Env.descRowBot_m89A`, same proof): Subtype-Bot at a node of the path gives a decrease of any
    measure of the interface, given the index fact of kind `b`. At `b = true` this is the content
    case `bot` (`Env.ContentOpenL_m102D.bot`). -/
theorem Env.descRowBotB_m102D {b : Bool} {Δ : TyVarCtx} {Γ : BC.LftCtx} {Ω : Env} {i : Nat}
    {lt : Env → Env → Prop} (hlt : Env.RowLt_m89A D Δ Γ lt) (hs : Env.RealState_m68D D Δ Γ Ω)
    (F : Env.FoldSite_m73D D Ω i) {P : PathElems} {a : Lifetime} {u : Value}
    (hspP : F.root.FoldedSpineAlong P) (harl : ¬ F.root.InArlArbContent P)
    (hun : u.LandNode_m62D a) (hidx : Env.BotIndexB_m102D b D Δ Γ Ω i F P a u) :
    ∀ (R : PathElems) (R' : BC.PathElems) (N : Value) (Rrest : PathElems)
      (π : List HStep_m61D) (τ_b : BC.Ty) (Αn : BC.LftSet) (Γw : BC.LftCtx),
      Env.DescStateC_m89A b false D Δ Γ Ω i F P a u R R' N Rrest π (.bot τ_b) Αn Γw →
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
      exact Env.botRowLB_m102D hlt hs F.hcur F.hget F.hQ F.hrK F.hk hpath hread hNw
        (Env.wrapSiteOpen_of_spine_m89A F.hget hsp' harl') hfv (BC.Compat.symm hc) hwb
        (fun σ' hr T_d' hT' hk'' => by
          cases F.hT.unique hT'
          exact (F.upTF_m490B (hreb _ σ' hr (.refl rfl))).toSubtype)
        (fun hff σ' hr T_d' hT' hk'' => by
          cases F.hT.unique hT'
          exact F.ff0_m490B hff (hreb _ σ' hr (.refl rfl)).toSubtype)

/-- Proof-only (round m111C): **the `⊥` row of kind `b` as a hook**: Subtype-Bot at the node `N`
    of a descent state of kind `(b, false)` (the premises of `BC.SubtypeTF.bot`) gives a decrease
    of `lt`. Round m89A / m102D prove it from the index fact (`Env.BotIndexB_m102D.toRow_m111C`,
    FALSE as stated); round m111C proves it by the `⊥` mode (`Env.botRowB_m111C`,
    `HidingShapesIdx111Bot.lean`). The structure dispatch (`Env.foldDispatch_m87D`) takes the
    hook. -/
def Env.BotRowB_m111C (b : Bool) (lt : Env → Env → Prop) (D : BC.DeclCtx) (Δ : TyVarCtx)
    (Γ : BC.LftCtx) (Ω : Env) (i : Nat) (F : Env.FoldSite_m73D D Ω i) (P : PathElems)
    (a : Lifetime) (u : Value) : Prop :=
  ∀ (R : PathElems) (R' : BC.PathElems) (N : Value) (Rrest : PathElems)
    (π : List HStep_m61D) (τ_b : BC.Ty) (Αn : BC.LftSet) (Γw : BC.LftCtx),
    Env.DescStateC_m89A b false D Δ Γ Ω i F P a u R R' N Rrest π (.bot τ_b) Αn Γw →
    ¬ N.HoldsLiveRes → BC.Forgettable D Δ.toBC (Env.hctx Γ Ω) Αn false N.toBC →
    BC.Compat D τ_b N.toBC → τ_b.WellFormed D Δ.toBC → Env.RealDecL_m89A D Δ Γ lt Ω

/-- The hook from the index fact (round m102D's `Env.descRowBotB_m102D`). -/
theorem Env.BotIndexB_m102D.toRow_m111C {b : Bool} {Δ : TyVarCtx} {Γ : BC.LftCtx} {Ω : Env}
    {i : Nat} {lt : Env → Env → Prop} (hlt : Env.RowLt_m89A D Δ Γ lt)
    (hs : Env.RealState_m68D D Δ Γ Ω) (F : Env.FoldSite_m73D D Ω i) {P : PathElems}
    {a : Lifetime} {u : Value} (hspP : F.root.FoldedSpineAlong P)
    (harl : ¬ F.root.InArlArbContent P) (hun : u.LandNode_m62D a)
    (hidx : Env.BotIndexB_m102D b D Δ Γ Ω i F P a u) : Env.BotRowB_m111C b lt D Δ Γ Ω i F P a u :=
  Env.descRowBotB_m102D hlt hs F hspP harl hun hidx

end BorrowCheck.LLBCA

end
