module

public import BorrowCheck.LLBCA.Proofs.Sim.Environment.SitePipeK394
public import BorrowCheck.LLBCA.Proofs.Sim.Environment.RbRealize

@[expose] public section

/-! # V1's `hG1b` closed: one induction over activated and fold drops (round m394B)

Proof-only. With the in-site machinery stated over a site kit (`SitePipeK394.lean`), the fold
drops and the activated drops are covered by ONE induction on the rest below the site
(investigator m363I's plan, `reports/bc3-wB-m392.md`'s final item (ii)):

* `Env.siteDescFalseK_m394B`: the descent of kind `(false, false)` at a kit site;
* `Env.foldSeedK_m394B`: a fold drop (`SpineToA` rest: through activated content or not) is a
  descent state of kind `(false, false)` at its fold site;
* **`Env.jointCover_m394B`**: for every `m`, every activated drop and every fold drop with a rest
  shorter than `m` gives a strict step of V1's order, at every real state (activated drops at
  `Env.actKit_m394B`, fold drops at `Env.foldKit_m394B`, the drops met inside a site value by
  the induction hypothesis);
* **`Env.g1bCover_m394B`**: round m392B's `hG1b` holds;
* **`Env.callRealizeA11_m394B`**: the call-time pass with V1's target and NO hypothesis beyond
  `Env.SimInvariantEC_m68D` at its start (`Env.callRealize_m106I`'s). -/

namespace BorrowCheck.LLBCA

open BorrowCheck.LLBCA.HidingShapes

variable {D : BC.DeclCtx}

/-! ## The descent of kind `(false, false)` at a kit site -/

/-- **The descent of kind `(false, false)` at a kit site** (proved): every descent state of kind
    `(false, false)` at a site with a kit (rest at most `B`) gives a strict step of V1's order,
    given the joint induction hypothesis at `m` (`ih`: activated drops, `ihF`: fold drops), the BC
    residues of G1b-INT (`hres5`), and the subject's path `S.Q ++ R'₀` with `R'₀` of length at most
    `m`. As `Env.actDescTrueK_m394B` (kind `true`), with the reservation mode's congruence answered
    by content entry and the descent of kind `(true, false)`. -/
theorem Env.siteDescFalseK_m394B {Δ : TyVarCtx} {Γ : BC.LftCtx} {Ω : Env}
    (hs : Env.RealState_m68D D Δ Γ Ω) {i : Nat} {S : Env.DSite_m379B D Δ Ω i}
    (K : Env.SiteKit_m394B D Δ Γ Ω i S)
    (hres5 : Env.G1bResidues_m382B D Δ.toBC)
    {m : Nat} (ih : Env.ActDropIH_m382B D Δ Γ m) (ihF : Env.FoldDropIH_m394B D Δ Γ m)
    {R'₀ : PathElems} {a : Lifetime} {u : Value} (ha : a ∈ Ω.hidden)
    (hspP : S.root.FoldedSpineAlong (S.Q ++ R'₀)) (hun : u.LandNode_m62D a)
    (hle0 : R'₀.length ≤ m) (hrdP : Read S.root (S.Q ++ R'₀) u) :
    ∀ (B mm : Nat) (Rrest : PathElems), Rrest.length = mm → mm ≤ B → ∀ (sz : Nat) (t : BC.Ty),
      sizeOf t = sz →
      Env.DescIHG_m379B false false
        (Env.StepLtA_m375B Env.foldedCnt_m81D Env.visShr_m81D D Δ Γ Ω) D Δ Γ Ω i
        S (S.Q ++ R'₀) a u Rrest t := by
  intro B
  have hD : D.WellFormed := hs.1.declsWf
  obtain ⟨hF, hG, hL, hFB, hLB⟩ := hres5
  set P := S.Q ++ R'₀
  have hm : ∀ R₂, P = S.Q ++ R₂ → R₂.length ≤ m := fun R₂ hR₂ => by
    rw [← List.append_cancel_left hR₂]
    exact hle0
  have hmem : (BC.Binder.named S.x, S.root) ∈ Ω.bindings := List.mem_of_getElem? S.hget
  have hwfu := Value.WellFormed.read_at_spine hrdP (hs.1.bindingsWf _ hmem) hspP
  /- the `⊥` row's stops, of kind `false` -/
  have hbsR : Env.ActBotStopOpen_m382B D Δ Γ Ω i S P a u false := by
    intro R R'' Nn Rrest π τ_b Αn Γw hst hnr hf R₂ Rrest₂ P₂ C π₂ hRr hs₂ hrC hd hspC hkind
    rcases hkind with ⟨α, τp, τc, β, τf, w, rfl⟩ | ⟨T, n, hdC, τs, vs, ηs, φ, rfl⟩ | hlive
    · exact Env.actBotStopArlK_m394B hs K hG ih ihF ha hspP hun hm hst hRr
        hs₂ hrC hd hspC
    · obtain ⟨hpath, hread, -⟩ := id hst
      have hpath' : S.fld.SLPathB_m82A false R R'' := hpath
      have hsC : S.fld.SLPathB_m82A false (R ++ R₂) (R'' ++ P₂) := hpath'.append_m73D hread hs₂
      obtain ⟨T_d, αs, θ, hT, rfl⟩ := Env.actFoldedNodeK_m394B K hsC.loanSpine
        (hread.append hrC)
      by_cases hstr : T_d.IsStruct_m87D
      · exact Env.actBotStopStructK_m394B hs K hst hs₂ hrC hd hT hstr
      · exact Env.actBotStopEnumK_m394B hs K hst hs₂ hrC hd
          (fun T_d' hT' => by cases hT'.unique hT; exact hstr)
    · obtain ⟨ℓ, α₀, α, τ_p, v_c, vis, β₀, β, τ_f, τs_l, rfl⟩ :
          ∃ ℓ α₀ α τ_p v_c vis β₀ β τ_f τs_l,
            C = .resLoan true ℓ α₀ α τ_p v_c vis β₀ β τ_f τs_l := by
        cases C with
        | resLoan res ℓ α₀ α τ_p v_c vis β₀ β τ_f τs_l =>
            cases res with
            | true => exact ⟨ℓ, α₀, α, τ_p, v_c, vis, β₀, β, τ_f, τs_l, rfl⟩
            | false => exact hlive.elim
        | _ => exact hlive.elim
      exact Env.actBotStopResK_m394B hs K hst hs₂ hrC hd
  have hbot : Env.ActBotRow_m379B D Δ Γ Ω i S P a u false :=
    Env.actBotRowOfK_m394B hs K ha hspP hun hbsR
  have hdrAct : Env.ActDrActRow_m379B D Δ Γ Ω i S P u false :=
    Env.actDrActRowOfK_m394B hs K
      (Env.actDrArlK_m394B hs K hG ih ihF ha hspP hun hm)
  have hk := Env.actHooksK_m394B hs K ha hspP hun hbot hdrAct
  have hnodeB := Env.actNodeBK_m394B (b := false) hs K hFB hLB ih ihF ha hspP
    hun hm
  refine Env.descendGI_m379B hs S hk B
    (fun R R'' M Rrest π t Αn Γw _ _ hst hM => ?_)
    (fun R R'' M Rrest π t Αn Γw _ _ hst hM => ?_)
    (fun R R'' M Rrest π t Αn Γw _ ihR ihT hst hM =>
      Env.actNodeG_m382B hD hk hun hdrAct
        (fun R₃ R₃' M₃ Rrest₃ π₃ t₃ Αn₃ Γw₃ ihR₃ ihT₃ hst₃ hcase => by
          rcases hcase with ⟨α, τp, τc, β, τf, w, rfl, hcg | hleft⟩ | hb'
          · obtain ⟨α', β', τ'p, τ'c, τ'f, ht, hα, hβ, hp, hc, hf, hwp⟩ := hcg
            exact Env.actNodeCongLK_m394B hs K hF ih ihF ha hspP hun hm hst₃
              ht hα hβ hp hc hf hwp
          · obtain ⟨e, hpc, hcf, hce, hce', hF', -, hwp, hroot⟩ := hleft
            exact Env.actNodeLeftLK_m394B hs K hL ih ihF ha hspP hun hm hst₃
              hpc hcf hce hce' hF' hroot hwp
          · exact hnodeB R₃ R₃' M₃ Rrest₃ π₃ t₃ Αn₃ Γw₃ ihR₃ ihT₃ hst₃ hb')
        ihR ihT hst hM)
    hun (fun hnr => Value.endNode_m73D hwfu hun hnr)
  · /- a nested fold -/
    obtain ⟨T, n, hdM, τs, vs, ηs, φ, rfl⟩ := hM
    obtain ⟨hpath, hread, -⟩ := id hst
    have hpath' : S.fld.SLPathB_m82A false R R'' := hpath
    obtain ⟨T_d, αs, θ, hT, rfl⟩ := Env.actFoldedNodeK_m394B K hpath'.loanSpine
      hread
    by_cases hstr : T_d.IsStruct_m87D
    · exact Env.actFoldStructK_m394B hs K hst hT hstr
    · exact Env.actFoldDispatchK_m394B hs K ih ihF ha hspP hun hm hbot hT hstr
        _ t rfl R R'' π Αn Γw hst
  · /- a node holding a live reservation: the reservation mode of kind `false`, its congruence
       answered by the descent inside reserved content -/
    refine Env.resDescendG_m394B hs
      (Env.actResRowsK_m394B hs K
        (fun R₂ R₂' R₁ π₁ t₂ Αn₂ Γw₂ ℓ α₀ α τ_p v_c vis β₀ β τ_f τs_l α' β' τ'_p τ'_c τ'_f hst₂
            _ hsp ht hge hle' hp hc hf hwp =>
          Env.actContentEntryK_m394B hs K id ih ihF ha hspP hun hm hst₂ hsp
            fun hse => Env.actDescTrueK_m394B hs K ⟨hF, hG, hL, hFB, hLB⟩ ih ihF ha hspP hun hle0
              hrdP R₁.length _ R₁ rfl le_rfl _ τ'_c rfl (R₂ ++ [.loan]) (R₂' ++ [.loan]) v_c π₁ _
              Γw₂ (Env.actContentStateG_m394B hst₂ hsp ht hge hle' hp hc hf hwp hse)))
      hun _ Rrest rfl le_rfl _ t rfl R R'' M π Αn Γw hst hM


/-! ## The fold-site seed -/

/-- **A fold drop is a descent state of kind `(false, false)` at its fold site** (round m89A's
    `Env.descSeedC_m89A` with a `SpineToA` rest: the fold's well-formedness gives the field's
    typing at the fold's index). -/
theorem Env.foldSeedK_m394B {Δ : TyVarCtx} {Γ : BC.LftCtx} {Ω : Env}
    (hs : Env.RealState_m68D D Δ Γ Ω) {i : Nat} {x : String} {root : Value} {Q₀ R' : PathElems}
    {k : Nat} {a : Lifetime} {u : Value} (hb : Ω.bindings[i]? = some (.named x, root))
    (hi : i < Ω.curFrame.bindings.length) (hsp : root.FoldedSpineAlong (Q₀ ++ .field k :: R'))
    (hdrop : Value.FoldDropAtK_m394B D Δ (Env.hctx Γ Ω) (Env.hctx Γ Ω) root Q₀ k R' u a) :
    ∃ (F : Env.FoldSite_m73D D Ω i) (π : List HStep_m61D) (Γw : BC.LftCtx),
      F.root = root ∧ F.Q₀ = Q₀ ∧ F.k = k ∧
      Env.DescStateG_m379B false false D Δ Γ Ω i (F.toDSite_m379B hs)
        ((F.Q₀ ++ [.field F.k]) ++ R') a u [] [] F.fld R' π F.τk (F.ΑD Δ Γ) Γw := by
  obtain ⟨T, n, αs, θ₀, τs, vs, ηs, φ, hk, π', T_d₀, hk'₀, Γk, Α', hr, hsp', hT₀, hΓ, -, -, hse,
    hns, -⟩ := hdrop
  have hwf := hs.1
  have hD : D.WellFormed := hwf.declsWf
  have hmem : (BC.Binder.named x, root) ∈ Ω.bindings := List.mem_of_getElem? hb
  have hQ : root.FoldedSpineAlong Q₀ := Value.FoldedSpineAlong.prefix_m73D hsp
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
    π', Γk, rfl, rfl, rfl, .nil, .base rfl rfl, by simp [Env.FoldSite_m73D.toDSite_m379B], hsp',
    hsubBC.toTransFree hD hfwf, fun w σ' hrep hw => ?_, hτw, hτv, hΓ, hse, hns, trivial⟩
  rw [hrep.nil_inv_m73D]
  exact hw

/-! ## The joint induction -/

/-- **Every activated drop and every fold drop is covered** (proved), by induction on the bound of
    the rest below the site: an activated drop of rest `R'` (`|R'| ≤ m`) is the descent of kind
    `(false, false)` at its activated site (`Env.actKit_m394B`), a fold drop of rest `R'` below its
    fold field the same descent at its fold site (`Env.foldKit_m394B`); every activated or fold
    drop met inside the site's value has a strictly shorter rest (the induction hypothesis). -/
theorem Env.jointCover_m394B {Δ : TyVarCtx} {Γ : BC.LftCtx} :
    ∀ m, Env.ActDropIH_m382B D Δ Γ m ∧ Env.FoldDropIH_m394B D Δ Γ m := by
  intro m
  induction m with
  | zero =>
      exact ⟨fun _ _ _ _ _ _ _ _ _ _ _ _ _ _ hlt => absurd hlt (Nat.not_lt_zero _),
        fun _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ hlt => absurd hlt (Nat.not_lt_zero _)⟩
  | succ m ih =>
      obtain ⟨ihA, ihF⟩ := ih
      refine ⟨fun Ω hs i x root Q₀ R' a u hi hb ha hsp hun hlt hdrop => ?_,
        fun Ω hs i x root Q₀ k R' a u hi hb ha hsp hun hlt hdrop => ?_⟩
      · /- an activated drop -/
        have hres5 := Env.g1bResidues_m389B (Δ := Δ.toBC) hs.1.declsWf
        obtain ⟨N, c, τt, hQ₀, hrN, hN, π, Γw, hst⟩ := Env.actSeedAt_m382B hs hb hi hsp hdrop
        have hPq : Q₀ ++ .loan :: R' = (Q₀ ++ [PathElem.loan]) ++ R' := by simp
        have hmem : (BC.Binder.named x, root) ∈ Ω.bindings := List.mem_of_getElem? hb
        have hrd : Read root (Q₀ ++ .loan :: R') u := by
          obtain ⟨-, -, hP, hsp', -⟩ := hst
          rw [hP]
          exact (Env.actDSite_m379B hs hi hb hQ₀ hrN hN).hrd.append hsp'.read_m379B
        rw [hPq] at hst hsp hrd
        exact Env.siteDescFalseK_m394B hs (Env.actKit_m394B hs hi hb hQ₀ hrN hN) hres5 ihA ihF ha
          hsp hun (Nat.lt_succ_iff.mp hlt) hrd R'.length _ R' rfl le_rfl _ τt rfl [] [] c π _ Γw
          hst
      · /- a fold drop -/
        have hres5 := Env.g1bResidues_m389B (Δ := Δ.toBC) hs.1.declsWf
        obtain ⟨F, π, Γw, rfl, rfl, rfl, hst⟩ := Env.foldSeedK_m394B hs hb hi hsp hdrop
        have hPq : F.Q₀ ++ .field F.k :: R' = (F.Q₀ ++ [PathElem.field F.k]) ++ R' := by simp
        have hrd : Read F.root ((F.Q₀ ++ [PathElem.field F.k]) ++ R') u := by
          obtain ⟨-, -, hP, hsp', -⟩ := hst
          rw [hP]
          exact (F.toDSite_m379B hs).hrd.append hsp'.read_m379B
        rw [hPq] at hsp
        exact Env.siteDescFalseK_m394B hs (Env.foldKit_m394B hs F) hres5 ihA ihF ha hsp hun
          (Nat.lt_succ_iff.mp hlt) hrd R'.length _ R' rfl le_rfl _ F.τk rfl [] [] F.fld π _ Γw hst

/-- **Round m392B's `hG1b` holds** (proved): a fold drop whose rest below the fold field enters
    activated content is a fold drop of `Env.jointCover_m394B`. -/
theorem Env.g1bCover_m394B {Δ : TyVarCtx} {Γ : BC.LftCtx} :
    ∀ (Ω : Env), Env.RealState_m68D D Δ Γ Ω →
      ∀ (i : Nat) (x : String) (root : Value) (P : PathElems) (a : Lifetime) (u : Value),
        i < Ω.curFrame.bindings.length → Ω.bindings[i]? = some (.named x, root) →
        a ∈ Ω.hidden → root.FoldedSpineAlong P → root.InArlArbContent P → u.LandNode_m62D a →
        Value.FoldDropG1b_m392B D Δ (Env.hctx Γ Ω) (Env.hctx Γ Ω) root P u a →
        Env.StepLtA_m375B Env.foldedCnt_m81D Env.visShr_m81D D Δ Γ Ω := by
  intro Ω hs i x root P a u hi hb ha hsp _ hun hd
  obtain ⟨Q₀, T, n, αs, θ₀, τs, vs, ηs, φ, k, hk, R', π', T_d, hk', Γk, Α', rfl, hr, hsp', hT,
    hΓ, hΓw, hty, hse, hns, hh, -⟩ := hd
  exact (Env.jointCover_m394B (R'.length + 1)).2 Ω hs i x root Q₀ k R' a u hi hb ha hsp hun
    (Nat.lt_succ_self _)
    ⟨T, n, αs, θ₀, τs, vs, ηs, φ, hk, π', T_d, hk', Γk, Α', hr, hsp', hT, hΓ, hΓw, hty, hse, hns,
      hh⟩

/-! ## The pass -/

/-- **The call-time pass with V1's target** (proved, no hypothesis beyond the invariant at its
    start): `Env.callRealizeAtIA_m382B` with `hAF` discharged by `Env.g1bCover_m394B`, `hAC`
    discharged by `Env.jointCover_m394B`, and side invariant carrying `Env.VarBack_m119D`, R10.3
    (`Env.FoldedFieldsAtEmpty`), and `Env.RbCallReady`. -/
theorem Env.callRealizeA11_m394B {Δ : TyVarCtx} {Γ : BC.LftCtx} {Ω₀ : Env}
    (hinv : Env.SimInvariantEC_m68D D Δ Γ [] Ω₀) :
    ∃ Ω', Reorg D Δ Γ Ω₀ Γ Ω' ∧ Env.SimInvariantEC_m68D D Δ Γ [] Ω' ∧ Env.RealRel_m68D Ω₀ Ω' ∧
      (Env.HiddenRealized_m65D D Ω' ∧ Env.PromiseRealized_m65D D Ω' ∧
        Env.NoHidDropCurA_m363I D Δ Γ Ω') ∧
        (Env.VarBack_m119D Ω₀ Ω' ∧
          (Env.FoldedFieldsAtEmpty D Δ Γ [] Ω₀ → Env.FoldedFieldsAtEmpty D Δ Γ [] Ω') ∧
          (Env.RbCallReady Ω₀ → Env.RbCallReady Ω')) :=
  Env.callRealizeAtIA_m382B
    (fun Ω => Env.VarBack_m119D Ω₀ Ω ∧
      (Env.FoldedFieldsAtEmpty D Δ Γ [] Ω₀ → Env.FoldedFieldsAtEmpty D Δ Γ [] Ω) ∧
      (Env.RbCallReady Ω₀ → Env.RbCallReady Ω))
    Env.realStepKeeps_m76D_m119D
    (fun Ω₁ Ω₂ hinv₁ hi hst =>
      ⟨hi.1.trans hst.varBack_m119D,
        fun h₀ => hst.ff_m490B hinv₁.realState_m68D (hi.2.1 h₀),
        fun h₀ => hst.rbCallReady hinv₁.realState_m68D (hi.2.2 h₀)⟩)
    ⟨Env.VarBack_m119D.refl Ω₀, id, id⟩
    (fun _ hinvΩ _ _ =>
      (((Env.FoldOpenNA_m121D.of_realState_m126D hinvΩ.realState_m68D).toM116C
        Value.actLiftContentKept_m126D hinvΩ.realState_m68D).toM113C_m116C hinvΩ.realState_m68D
        (BC.forgetReplayStruct_m117C hinvΩ.realState_m68D.1.declsWf)
        (BC.coreReplayWF_m117C hinvΩ.realState_m68D.1.declsWf)).toAt_m113C hinvΩ.realState_m68D)
    (fun Ω hinvΩ _ _ => Env.foldDropInA_m392B Env.g1bCover_m394B Ω hinvΩ.realState_m68D)
    (fun Ω hinvΩ _ _ i x root P a u hi hb ha hsp hun hd => by
      obtain ⟨Q₀, R', rfl, hat⟩ := hd.toAt_m382B
      exact (Env.jointCover_m394B (R'.length + 1)).1 Ω hinvΩ.realState_m68D i x root Q₀ R' a u
        hi hb ha hsp hun (Nat.lt_succ_self _) hat)
    hinv

/-- **The call-time pass with V1's target, from `Env.callRealize_m106I`'s hypothesis** (proved):
    `Env.callRealizeA11_m394B` at the EC form of the stored invariant. -/
theorem Env.SimInvariant.callRealizeA11_m394B {Δ : TyVarCtx} {Γ : BC.LftCtx} {Ω : Env}
    (h : Env.SimInvariant D Δ Γ [] Ω) :
    ∃ Ω', Reorg D Δ Γ Ω Γ Ω' ∧ Env.SimInvariantEC_m68D D Δ Γ [] Ω' ∧ Env.RealRel_m68D Ω Ω' ∧
      (Env.HiddenRealized_m65D D Ω' ∧ Env.PromiseRealized_m65D D Ω' ∧
        Env.NoHidDropCurA_m363I D Δ Γ Ω') ∧
        (Env.VarBack_m119D Ω Ω' ∧
          (Env.FoldedFieldsAtEmpty D Δ Γ [] Ω → Env.FoldedFieldsAtEmpty D Δ Γ [] Ω') ∧
          (Env.RbCallReady Ω → Env.RbCallReady Ω')) :=
  Env.callRealizeA11_m394B h.toEC_m90I

end BorrowCheck.LLBCA

end
