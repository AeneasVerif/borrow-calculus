module

public import BorrowCheck.LLBCA.Proofs.Sim.Environment.HidDropPassA382
public import BorrowCheck.LLBCA.Proofs.Sim.Environment.HidingShapesIdx111Pass
public import BorrowCheck.LLBCA.Proofs.Sim.Environment.G1bRes389

@[expose] public section

/-! # V1's 7-key on the guarded fold-site pipeline; G1a discharged (round m392B)

Proof-only. `HidingShapesRowLtK392.lean` generalizes the fold-site pipeline by a guard `κ` on
`¬ InArlArbContent`. Here, at `κ = False`:

* `Env.FoldWrapVAtEC_m72D.realLtA_m392B`, `Env.BotWrapAt_m79C.realLtA_m392B`: the EC wrap and the
  `⊥` wrap lower V1's 7-key at ANY folded-spine position whose node is no wrapper of the 7th
  count (an activated reserved loan above included: round m379B's lift
  `Write.sig7Lt_of_actLt_m379B`, round m382B's `Write.sig7Lt_wrapBot_m382B`);
* `Env.rowLtKA_m392B`: V1's order satisfies the guarded interface at every `κ`;
* `Env.FoldOpenAtK_m392B.of_realState_m392B`: the open parts at every real state, unguarded
  (rounds m116C / m121D / m126D's proofs never read `¬ InArlArbContent`);
* **`Env.foldDropStepA_m392B`**: a fold drop (`Value.FoldDrop_m70D`: the rest below the fold field
  is a `SpineTo` path) of a hidden current-frame subject on the folded spine, IN OR OUT OF
  activated content, gives a strict step of V1's order — G1a (the fold inside activated
  content, `reports/bc3-wI-m363.md` cp. 2) by the existing fold rows;
* `Value.FoldDropA_m363I.split_m392B`: a `Value.FoldDropA_m363I` is such a fold drop, or its rest
  below the fold field enters activated content (`Value.FoldDropG1b_m392B`, G1b at a fold site);
* `Env.foldDropInA_m392B` / **`Env.callRealizeA7_m392B`**: round m389B's pass with `hAF` narrowed
  to G1b at a fold site. -/

namespace BorrowCheck.LLBCA

open BorrowCheck.LLBCA.HidingShapes

variable {D : BC.DeclCtx}

/-! ## The two wraps below a wrapper -/

/-- A node with no virtual loan and no `⊥(some _)` is no wrapper of the 7th count. -/
theorem Value.not_isWrapA_m392B {N : Value}
    (h : (∀ α₀ α v τ τs, N ≠ .virtualMutLoan α₀ α v τ τs) ∧ ∀ w A, N ≠ .bot (some w) A) :
    ¬ N.IsWrapA_m375B := by
  intro hw
  cases N with
  | virtualMutLoan α₀ α v τ τs => exact h.1 α₀ α v τ τs rfl
  | bot o A =>
      cases o with
      | some w => exact h.2 w A rfl
      | none => exact hw.elim
  | lit | var | tuple | variants | mutLoan | mutBorrow | deadMutBorrow | cyclicMutLoan | cyclicMutBorrow
  | pinnedMutBorrow | fakeMutLoan | shrLoan | shrBorrow | deadShrBorrow | resBorrow
  | activatedResBorrow | cyclicResBorrow | resLoan | cyclicResLoan | activatedResLoan | box | adt
  | fnPtr | ifThenElse => exact hw.elim

/-- **The located EC wrap at a V1 wrap site lowers V1's order** (proved): `N ↦ VML(…, N, …)` at
    `Q ++ .field k :: P` lowers `openMbCount` when `N` holds an open mutable borrow, else keeps the
    first six counts' order and lowers the 7th (`N` is no wrapper of it). -/
theorem Env.FoldWrapVAtEC_m72D.realLtA_m392B {Δ : TyVarCtx} {Γ : BC.LftCtx} {Ω Ω' : Env}
    {j : Nat} {π : PathElems} (h : Env.FoldWrapVAtEC_m72D (fun _ => True) D Δ Γ Ω Ω' j π)
    (hop : Env.WrapSiteA_m392B Ω j π) :
    Env.realLtA_m375B Env.foldedCnt_m81D Env.visShr_m81D Ω' Ω := by
  obtain ⟨x, root, out, Q, T, n, αs, θ₀, τs, vs, ηs, ζ, φ, k, hk, P, N, f', ρ, τ_N, rfl, -, hget,
    hQ, hrK, hwK, -, hP, hrN, hwP, -, -, -, -, -, -, -, -, rfl⟩ := h
  obtain ⟨x', root', hget', hN⟩ := hop
  rw [hget] at hget'
  cases hget'
  have hrAll : Read root (Q ++ .field k :: P) N :=
    hrK.append (.fieldAdt rfl (List.getElem?_eq_getElem hk) rfl hrN)
  have hwAll : Write root (Q ++ .field k :: P) (.virtualMutLoan ρ ρ N τ_N []) out :=
    Write.append hrK (.fieldAdt rfl (List.getElem?_eq_getElem hk) rfl rfl hwP) hwK
  have hspAll : root.FoldedSpineAlong (Q ++ .field k :: P) :=
    (Value.FoldedSpineAlong.append_iff_tuD hrK).mpr
      ⟨hQ, ⟨vs[k], List.getElem?_eq_getElem hk, hP.foldedSpine P⟩⟩
  have hnw := Value.not_isWrapA_m392B (hN N hrAll)
  have hlt : Value.ActLt_m379B (.virtualMutLoan ρ ρ N τ_N []) N := by
    by_cases h0 : N.openMbCount = 0
    · have hpos := Value.openNodesA_pos_m375B hnw
      refine .inr ⟨by simp [Value.openMbCount, h0], .inr ⟨by simp [Value.rlTrueCount],
        by simp [Value.openNodesP_m79C], by simp [Value.openNodes_m72D],
        .inr ⟨by simp [Value.foldedCnt_m81D], .inr ⟨by simp [Value.visShr_m81D], ?_⟩⟩⟩⟩
      simp only [Value.openNodesA_m363I]
      exact hpos
    · exact .inl (by simp only [Value.openMbCount]; omega)
  exact Env.realLtA_update_lt_m375B hget (hwAll.sig7Lt_of_actLt_m379B hrAll hspAll hlt)

/-- **The located `⊥` wrap at a V1 wrap site lowers V1's order** (proved, round m382B's refined
    lift: the node is no wrapper of round m79C's count nor of the 7th). -/
theorem Env.BotWrapAt_m79C.realLtA_m392B {Δ : TyVarCtx} {Γ : BC.LftCtx} {Ω Ω' : Env}
    {j : Nat} {π : PathElems} (h : Env.BotWrapAt_m79C D Δ Γ Ω Ω' j π)
    (hop : Env.WrapSiteA_m392B Ω j π) :
    Env.realLtA_m375B Env.foldedCnt_m81D Env.visShr_m81D Ω' Ω := by
  obtain ⟨x, root, out, Q, T, n, αs, θ₀, τs, vs, ηs, φ, k, hk, P, f', N, A, rfl, hget, hQ, hrK,
    hwK, hP, hrN, hwP, hNw, -, rfl⟩ := h
  obtain ⟨x', root', hget', hN⟩ := hop
  rw [hget] at hget'
  cases hget'
  have hrAll : Read root (Q ++ .field k :: P) N :=
    hrK.append (.fieldAdt rfl (List.getElem?_eq_getElem hk) rfl hrN)
  have hwAll : Write root (Q ++ .field k :: P) (.bot (some N) A) out :=
    Write.append hrK (.fieldAdt rfl (List.getElem?_eq_getElem hk) rfl rfl hwP) hwK
  have hspAll : root.FoldedSpineAlong (Q ++ .field k :: P) :=
    (Value.FoldedSpineAlong.append_iff_tuD hrK).mpr
      ⟨hQ, ⟨vs[k], List.getElem?_eq_getElem hk, hP.foldedSpine P⟩⟩
  exact Env.realLtA_update_lt_m375B hget (hwAll.sig7Lt_wrapBot_m382B hrAll hspAll
    (Value.openNodesP_pos_m79C hNw) (Value.openNodesA_pos_m375B (Value.not_isWrapA_m392B
      (hN N hrAll))))

/-! ## V1's order on the guarded interface -/

/-- **V1's order satisfies the guarded interface at every guard** (proved). -/
theorem Env.rowLtKA_m392B {κ : Prop} {Δ : TyVarCtx} {Γ : BC.LftCtx} :
    Env.RowLtK_m392B κ D Δ Γ (Env.realLtA_m375B Env.foldedCnt_m81D Env.visShr_m81D) where
  rowLt :=
    { wf := Env.realLtA_m375B.wf _ _
      openMb := fun h => Env.realLtJ_m92C.toA_m375B ((Env.lt6_m97D.rowLt (D := D) (Δ := Δ)
        (Γ := Γ)).openMb h)
      rlTrue := fun he h => Env.realLtJ_m92C.toA_m375B ((Env.lt6_m97D.rowLt (D := D) (Δ := Δ)
        (Γ := Γ)).rlTrue he h)
      wrapEC := fun h hop => Env.realLtJ_m92C.toA_m375B (Env.lt6_m97D.rowLt.wrapEC h hop)
      arl := fun h hop => Env.realLtJ_m92C.toA_m375B (Env.lt6_m97D.rowLt.arl h hop)
      bot := fun h hop => Env.realLtJ_m92C.toA_m375B (Env.lt6_m97D.rowLt.bot h hop) }
  of6 h := Env.realLtJ_m92C.toA_m375B h
  neutral hs hne h7 h := Env.StepLtA_m375B.afterNeutral hs (.single (hne.toA_m375B h7)) h
  wrapA := fun _ => fun h hop => h.realLtA_m392B hop
  botA := fun _ => fun h hop => h.realLtA_m392B hop

/-- **The open parts at every real state, at any guard** (proved; the proofs of rounds m116C /
    m121D / m126D never read the guard). -/
theorem Env.FoldOpenAtK_m392B.of_realState_m392B {κ : Prop} {Δ : TyVarCtx} {Γ : BC.LftCtx}
    {Ω : Env} (hs : Env.RealState_m68D D Δ Γ Ω) : Env.FoldOpenAtK_m392B κ D Δ Γ Ω :=
  have hA := BC.forgetReplayStruct_m117C hs.1.declsWf
  have hS := BC.coreReplayWF_m117C hs.1.declsWf
  ⟨((Env.hideNtUnc_m126D hs).toUncov_m116C hs hA hS).toAt_m113C hs,
    fun _ _ _ _ _ _ _ _ _ _ => ((Env.botStructUnc_m126D hs).toUncov_m116C hs hA hS).toOpen_m113C hs,
    fun _ _ F P a u _ _ _ _ =>
      (Env.actRes_of_contentKept_m121D Value.actLiftContentKept_m126D hs F P a u).toAct_m116C hs
        hA hS⟩

/-! ## G1a: a fold drop in activated content -/

/-- **A fold drop of a hidden current-frame subject on the folded spine, in or out of activated
    content, gives a strict step of V1's order** (proved): round m349I's `Env.hidDropStep_m349I`
    at the guard `κ = False`, V1's order, and the open parts of every real state. The fold may lie
    in an activated node's content (G1a); its rest below the fold field is a `SpineTo` path. -/
theorem Env.foldDropStepA_m392B {Δ : TyVarCtx} {Γ : BC.LftCtx} {Ω : Env}
    (hs : Env.RealState_m68D D Δ Γ Ω) {i : Nat} {x : String} {root : Value} {P : PathElems}
    {a : Lifetime} {u : Value}
    (hi : i < Ω.curFrame.bindings.length) (hb : Ω.bindings[i]? = some (.named x, root))
    (ha : a ∈ Ω.hidden) (hsp : root.FoldedSpineAlong P) (hun : u.LandNode_m62D a)
    (hdrop : Value.FoldDrop_m70D D Δ (Env.hctx Γ Ω) (Env.hctx Γ Ω) root P u a) :
    Env.StepLtA_m375B Env.foldedCnt_m81D Env.visShr_m81D D Δ Γ Ω := by
  have hlt : Env.RowLtK_m392B False D Δ Γ
      (Env.realLtA_m375B Env.foldedCnt_m81D Env.visShr_m81D) := Env.rowLtKA_m392B
  have hIst : ∀ Ω₁ Ω₂, Env.RealState_m68D D Δ Γ Ω₁ → Env.RealStepClass_m75D D Δ Γ Ω₁ Ω₂ →
      Env.RealState_m68D D Δ Γ Ω₂ := fun _ _ h hst => (hst.realStep h).2.1
  have hO : ∀ Ω₁, Env.RealState_m68D D Δ Γ Ω₁ → Env.FoldOpenAtK_m392B False D Δ Γ Ω₁ :=
    fun _ h => Env.FoldOpenAtK_m392B.of_realState_m392B h
  obtain ⟨F, Rrest, π, Γw, hroot, hst⟩ := Env.descSeedC_m89A hs hb hi hsp hdrop
  subst hroot
  have hmem : (BC.Binder.named F.x, F.root) ∈ Ω.bindings := List.mem_of_getElem? F.hget
  have hrd : Read F.root P u := by
    obtain ⟨-, -, hP, hsp', -⟩ := hst
    rw [hP]
    exact F.hrK.append (.fieldAdt rfl (List.getElem?_eq_getElem F.hk) rfl hsp'.read_m73D)
  have hwfu := Value.WellFormed.read_at_spine hrd (hs.1.bindingsWf _ hmem) hsp
  have harl : False → ¬ F.root.InArlArbContent P := fun h => h.elim
  have hPO : Env.PromOpenR_m111C D Δ Γ (Env.realLtA_m375B Env.foldedCnt_m81D Env.visShr_m81D)
      Ω i F P a u :=
    ⟨fun R R' N Rrest π t Αn Γw hst hN =>
      Env.foldResAllK_m392B hlt (Env.RealState_m68D D Δ Γ) (fun _ h => h) hIst hO _ Ω i F P a u
        hs ha hun hsp harl false R R' N Rrest π t Αn Γw le_rfl hst (.inl hN),
     fun R R' N Rrest π t Αn Γw hst hh =>
      Env.foldResAllK_m392B hlt (Env.RealState_m68D D Δ Γ) (fun _ h => h) hIst hO _ Ω i F P a u
        hs ha hun hsp harl false R R' N Rrest π t Αn Γw le_rfl hst (.inr ⟨rfl, hh⟩),
     (hO Ω hs).botRow hlt hs false F ha hsp harl hun⟩
  exact Env.descendCK_m392B hs F (Env.promOpenR_m111C hlt.rowLt hs F ha hsp hun hPO) hsp harl
    (hlt.goalA Ω) hun (fun hnr => Value.endNode_m73D hwfu hun hnr) _ Rrest rfl _ F.τk rfl [] []
    F.fld π (F.ΑD Δ Γ) Γw hst

/-! ## The fold half of `hAF` narrowed to G1b -/

/-- Proof-only (round m392B): **G1b at a fold site**: a `Value.FoldDropA_m363I` whose rest below
    the fold field enters activated content (the field reaches the subject THROUGH an activated
    node). -/
def Value.FoldDropG1b_m392B (D : BC.DeclCtx) (Δ : TyVarCtx) (Γ Γw : BC.LftCtx) (v : Value)
    (R : PathElems) (u : Value) (a : Lifetime) : Prop :=
  ∃ (Q₀ : PathElems) (T : String) (n : Nat) (αs : List (Option Lifetime)) (θ₀ : BC.Ty)
    (τs : List BC.Ty) (vs : List Value) (ηs : List Lifetime) (φ : Bool) (k : Nat)
    (hk : k < vs.length) (R' : PathElems) (π' : List HStep_m61D) (T_d : BC.TypeDecl)
    (hk' : k < (T_d.fieldTypesExists n αs τs (ηs.map some)).length) (Γk : BC.LftCtx)
    (Α' : BC.LftSet),
    R = Q₀ ++ .field k :: R' ∧
    Read v Q₀ (.adt T n false (some (αs, θ₀)) τs vs ηs none φ) ∧
    SpineToA_m363I vs[k] R' π' u ∧ D.HasTypeDecl T T_d ∧
    BC.Ctx.Le Γ Γk ∧ BC.Ctx.Le Γw Γk ∧
    BC.Subtype D Δ.toBC Γ Α' vs[k].toBC (T_d.fieldTypesExists n αs τs (ηs.map some))[k] ∧
    Sees_m61D D Γk vs[k].toBC π' (some a) ∧
    ¬ Sees_m61D D Γk (T_d.fieldTypesExists n αs τs (ηs.map some))[k] π' (some a) ∧
    HidAt_m61D D Γk (T_d.fieldTypesExists n αs τs (ηs.map some))[k] π' ∧
    vs[k].InArlArbContent R'

/-- **A fold drop through activated content is G1a or G1b** (proved): its rest below the fold
    field is a `SpineTo` path (round m70D's fold drop, whatever lies above the fold) unless it
    enters activated content. -/
theorem Value.FoldDropA_m363I.split_m392B {Δ : TyVarCtx} {Γ Γw : BC.LftCtx} {v u : Value}
    {R : PathElems} {a : Lifetime} (h : Value.FoldDropA_m363I D Δ Γ Γw v R u a) :
    Value.FoldDrop_m70D D Δ Γ Γw v R u a ∨ Value.FoldDropG1b_m392B D Δ Γ Γw v R u a := by
  obtain ⟨Q₀, T, n, αs, θ₀, τs, vs, ηs, φ, k, hk, R', π', T_d, hk', Γk, Α', hR, hr, hsp, hT,
    hΓ, hΓw, hty, hs, hns, hh⟩ := h
  by_cases hin : vs[k].InArlArbContent R'
  · exact .inr ⟨Q₀, T, n, αs, θ₀, τs, vs, ηs, φ, k, hk, R', π', T_d, hk', Γk, Α', hR, hr, hsp,
      hT, hΓ, hΓw, hty, hs, hns, hh, hin⟩
  · exact .inl ⟨Q₀, T, n, αs, θ₀, τs, vs, ηs, φ, k, hk, R', π', T_d, hk', Γk, Α', hR, hr,
      hsp.toSpine_m382B hin, hT, hΓ, hΓw, hty, hs, hns, hh⟩

/-- **`hAF` from its G1b half** (proved): a fold drop of a hidden current-frame subject whose path
    enters activated content gives a strict step of V1's order, given the G1b fold drops
    (`hG1b`): the G1a ones are `Env.foldDropStepA_m392B`. -/
theorem Env.foldDropInA_m392B {Δ : TyVarCtx} {Γ : BC.LftCtx}
    (hG1b : ∀ (Ω : Env), Env.RealState_m68D D Δ Γ Ω →
      ∀ (i : Nat) (x : String) (root : Value) (P : PathElems) (a : Lifetime) (u : Value),
        i < Ω.curFrame.bindings.length → Ω.bindings[i]? = some (.named x, root) →
        a ∈ Ω.hidden → root.FoldedSpineAlong P → root.InArlArbContent P → u.LandNode_m62D a →
        Value.FoldDropG1b_m392B D Δ (Env.hctx Γ Ω) (Env.hctx Γ Ω) root P u a →
        Env.StepLtA_m375B Env.foldedCnt_m81D Env.visShr_m81D D Δ Γ Ω) :
    ∀ (Ω : Env), Env.RealState_m68D D Δ Γ Ω →
      ∀ (i : Nat) (x : String) (root : Value) (P : PathElems) (a : Lifetime) (u : Value),
        i < Ω.curFrame.bindings.length → Ω.bindings[i]? = some (.named x, root) →
        a ∈ Ω.hidden → root.FoldedSpineAlong P → root.InArlArbContent P → u.LandNode_m62D a →
        Value.FoldDropA_m363I D Δ (Env.hctx Γ Ω) (Env.hctx Γ Ω) root P u a →
        Env.StepLtA_m375B Env.foldedCnt_m81D Env.visShr_m81D D Δ Γ Ω := by
  intro Ω hs i x root P a u hi hb ha hsp hin hun hdrop
  rcases hdrop.split_m392B with hd | hd
  · exact Env.foldDropStepA_m392B hs hi hb ha hsp hun hd
  · exact hG1b Ω hs i x root P a u hi hb ha hsp hin hun hd

/-- **The call-time pass with V1's target, G1a discharged** (proved): round m389B's
    `Env.callRealizeA6_m389B` with `hAF` narrowed to G1b at a fold site (`hG1b`: the rest below
    the fold field enters activated content). Remaining hypotheses: `hG1b`, `hR`. -/
theorem Env.callRealizeA7_m392B {Δ : TyVarCtx} {Γ : BC.LftCtx} {Ω₀ : Env}
    (hG1b : ∀ (Ω : Env), Env.RealState_m68D D Δ Γ Ω →
      ∀ (i : Nat) (x : String) (root : Value) (P : PathElems) (a : Lifetime) (u : Value),
        i < Ω.curFrame.bindings.length → Ω.bindings[i]? = some (.named x, root) →
        a ∈ Ω.hidden → root.FoldedSpineAlong P → root.InArlArbContent P → u.LandNode_m62D a →
        Value.FoldDropG1b_m392B D Δ (Env.hctx Γ Ω) (Env.hctx Γ Ω) root P u a →
        Env.StepLtA_m375B Env.foldedCnt_m81D Env.visShr_m81D D Δ Γ Ω)
    (hR : ∀ (m : Nat), Env.ActDropIH_m382B D Δ Γ m →
      ∀ (Ω : Env) (hs : Env.RealState_m68D D Δ Γ Ω) (i : Nat) (x : String) (root : Value)
        (hb : Ω.bindings[i]? = some (.named x, root)) (hi : i < Ω.curFrame.bindings.length)
        (Q₀ R' : PathElems) (a : Lifetime) (u : Value),
        a ∈ Ω.hidden → root.FoldedSpineAlong (Q₀ ++ .loan :: R') → u.LandNode_m62D a →
        R'.length ≤ m →
        ∀ (N c : Value) (τt : BC.Ty) (hQ₀ : root.FoldedSpineAlong Q₀)
          (hrN : Read root Q₀ N) (hN : Value.ActSite_m363I N c τt),
          Env.ActShapesR4_m382B D Δ Γ Ω i (Env.actDSite_m379B hs hi hb hQ₀ hrN hN)
            (Q₀ ++ .loan :: R') a u)
    (hinv : Env.SimInvariantEC_m68D D Δ Γ [] Ω₀) :
    ∃ Ω', Reorg D Δ Γ Ω₀ Γ Ω' ∧ Env.SimInvariantEC_m68D D Δ Γ [] Ω' ∧ Env.RealRel_m68D Ω₀ Ω' ∧
      (Env.HiddenRealized_m65D D Ω' ∧ Env.PromiseRealized_m65D D Ω' ∧
        Env.NoHidDropCurA_m363I D Δ Γ Ω') ∧
        (Env.VarBack_m119D Ω₀ Ω' ∧
          (Env.FoldedFieldsAtEmpty D Δ Γ [] Ω₀ → Env.FoldedFieldsAtEmpty D Δ Γ [] Ω')) :=
  Env.callRealizeA6_m389B (Env.foldDropInA_m392B hG1b) hR hinv

end BorrowCheck.LLBCA

end
