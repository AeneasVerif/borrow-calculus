module

public import BorrowCheck.LLBCA.Proofs.Sim.Environment.ActRes394

@[expose] public section

/-! # The descent inside reserved content at an activated site; V1's `hR6` (round m394B)

Proof-only. Round m394B's `Env.ActShapesR6_m394B` (`ActRes394.lean`) is round m102D's `congIn`
at an activated site: Subtype-ReservedLoan congruence at a live reservation `RL(true)` of the
content, the subject inside the reservation's content `v_c`. Round m102D's answer at a fold site
is content entry, then the descent of kind `(true, false)` inside the reserved content. Here, at
an activated site (round m394B made the activated rows and shapes of rounds m379B–m392B generic in
the kind `b`):

* `Env.actContentStateG_m394B`: the content of the reservation is a descent state of kind
  `(true, false)` when its view reflects the subject (round m102D's `Env.contentStateB_m102D` at a
  generic site);
* **`Env.actDescTrue_m394B`**: every descent state of kind `(true, false)` at an activated site
  gives a strict step of V1's order — round m379B's generic descent `Env.descendGI_m379B` at
  `b = true` with the activated hooks of kind `true` (`Env.actHooks_m379B`: the `⊥` row with all
  its stops, the Dead-Right mode meeting an activated node, WRAP-V, DEAD-RIGHT-F), the nested
  folds (`Env.actFoldStruct_m392B`, `Env.actFoldDispatch_m392B`), the nested activated nodes
  (`Env.actNodeG_m382B` with G1b-INT's three cases) and the reservation mode of kind `true`
  (`Env.resDescendG_m394B`), whose congruence re-enters the descent at a strictly shorter rest
  (the descent's own induction hypothesis), or meets a fold drop (`hAF`) or an activated drop
  (`ih`) strictly inside the reserved content;
* **`Env.actShapesR6_m394B`**: `Env.ActShapesR6_m394B` holds (the same content entry at kind
  `false`, the content state answered by `Env.actDescTrue_m394B`);
* **`Env.callRealizeA10_m394B`**: the call-time pass with V1's target from `hG1b` only. -/

namespace BorrowCheck.LLBCA

open BorrowCheck.LLBCA.HidingShapes

variable {D : BC.DeclCtx}

/-! ## The content state -/

/-- **The content of a live reservation is a descent state of kind `(true, false)`** (round
    m102D's `Env.contentStateB_m102D` at a generic site): Subtype-ReservedLoan congruence at a
    state of kind `(b, false)`, the content's view reflecting the subject. -/
theorem Env.actContentStateG_m394B {b : Bool} {Δ : TyVarCtx} {Γ : BC.LftCtx} {Ω : Env} {i : Nat}
    {S : Env.DSite_m379B D Δ Ω i} {P : PathElems} {a : Lifetime} {u : Value} {R : PathElems}
    {R' : BC.PathElems} {ℓ : LoanId} {α₀ β₀ : Lifetime} {α β : Option Lifetime}
    {τ_p τ_f : BC.Ty} {τs_l : List BC.Ty} {v_c : Value} {vis : Bool} {R₁ : PathElems}
    {π₁ : List HStep_m61D} {t : BC.Ty} {Αn : BC.LftSet} {Γw : BC.LftCtx}
    {α' β' : Option Lifetime} {τ'_p τ'_c τ'_f : BC.Ty}
    (hst : Env.DescStateG_m379B b false D Δ Γ Ω i S P a u R R'
      (.resLoan true ℓ α₀ α τ_p v_c vis β₀ β τ_f τs_l) (.loan :: R₁) (.res β :: π₁) t Αn Γw)
    (hsp : SpineToA_m363I v_c R₁ π₁ u) (ht : t = .resLoan α' τ'_p τ'_c β' τ'_f)
    (hge : BC.LftGe (Env.hctx Γ Ω) α α') (hle' : BC.LftLe (Env.hctx Γ Ω) β β')
    (hp : BC.SubtypeTF D Δ.toBC (Env.hctx Γ Ω) ∅ τ'_p τ_p)
    (hc : BC.SubtypeTF D Δ.toBC (Env.hctx Γ Ω) (BC.LftSet.filterLe (Env.hctx Γ Ω) α Αn)
      v_c.toBC τ'_c)
    (hf : BC.SubtypeTF D Δ.toBC (Env.hctx Γ Ω) Αn (latestFuture τ_f τs_l) τ'_f)
    (hwp : τ'_p.WellFormed D Δ.toBC) (hse : Sees_m61D D Γw v_c.toBC π₁ (some a)) :
    Env.DescStateG_m379B true false D Δ Γ Ω i S P a u (R ++ [.loan]) (R' ++ [.loan]) v_c R₁ π₁
      τ'_c (BC.LftSet.filterLe (Env.hctx Γ Ω) α Αn) Γw := by
  obtain ⟨hpath, hread, hP, -, -, hreb, htw, htv, hle, -, hns, -⟩ := hst
  subst ht
  obtain ⟨-, -, -, hwc, -, -, -⟩ := BC.Ty.WellFormed.resLoan_iff.mp htw
  obtain ⟨-, -, -, hcv, -⟩ := BC.Ty.ValidLifetimes_resLoan.mp htv
  refine ⟨Value.SLPathR_m82A.append hpath.toR hread (.resLoan .nil),
    hread.append (Read.cons_iff.mpr ⟨v_c, rfl, .base rfl rfl⟩), by rw [hP]; simp, hsp, hc,
    fun w σ' hr hw => ?_, hwc, hcv, hle, hse,
    fun ⟨Γe, τe, hwk, hd⟩ => hns ⟨Γe, τe,
      .resCur (BC.LftVar.monadLift_eq_ofOpt β') (hle.lftLe hle') hwk, hd⟩, trivial⟩
  obtain ⟨σ₁, hr₁, hr₂⟩ := BC.Ty.LoanReplaceR_m82A.split
    (Value.SLPathR_m82A.read_toBC hpath.toR hread) hr
  have hr₂' : BC.Ty.LoanReplaceB_m82A b S.fld.toBC R'
      (Value.resLoan true ℓ α₀ α τ_p v_c vis β₀ β τ_f τs_l).toBC σ₁ σ' := by
    cases b with
    | false => exact BC.Ty.LoanReplaceR_m82A.toFP (hpath.read_toBC hread) hr₂
    | true => exact hr₂
  simp only [Value.toBC] at hr₁
  cases hr₁ with
  | resCur hr₁' =>
      rw [hr₁'.nil_inv] at hr₂'
      exact hreb _ σ' hr₂' (.resLoan rfl rfl hge hle' hp hw hf hwp)

/-! ## Content entry at an activated site -/

/-- **Content entry at a live reservation of an activated site** (proved): at a congruence state of
    kind `(b, false)` (the subject inside the reservation's content `v_c`), the content's view
    reflects the subject (`hsee`: the content state of kind `(true, false)`), or a fold drop
    (`hfo`) or an activated drop at a site strictly inside the content (`ih`) drops it. -/
theorem Env.actContentEntry_m394B {b : Bool} {Δ : TyVarCtx} {Γ : BC.LftCtx} {Ω : Env}
    (hs : Env.RealState_m68D D Δ Γ Ω) {i : Nat} {x : String} {root Nd c : Value}
    {Q₀ : PathElems} {τt : BC.Ty} (hcur : i < Ω.curFrame.bindings.length)
    (hget : Ω.bindings[i]? = some (.named x, root)) (hQ₀ : root.FoldedSpineAlong Q₀)
    (hrNd : Read root Q₀ Nd) (hNd : Value.ActSite_m363I Nd c τt) {P : PathElems}
    {a : Lifetime} {u : Value} {m : Nat} {G : Prop}
    (hGs : Env.StepLtA_m375B Env.foldedCnt_m81D Env.visShr_m81D D Δ Γ Ω → G)
    (ih : Env.ActDropIH_m382B D Δ Γ m)
    (hfo : Value.FoldDropA_m363I D Δ (Env.hctx Γ Ω) (Env.hctx Γ Ω) root P u a →
      Env.StepLtA_m375B Env.foldedCnt_m81D Env.visShr_m81D D Δ Γ Ω)
    (ha : a ∈ Ω.hidden) (hspP : root.FoldedSpineAlong P) (hun : u.LandNode_m62D a)
    (hm : ∀ R', P = Q₀ ++ .loan :: R' → R'.length ≤ m)
    {R : PathElems} {R' : BC.PathElems} {ℓ : LoanId} {α₀ β₀ : Lifetime} {α β : Option Lifetime}
    {τ_p τ_f : BC.Ty} {τs_l : List BC.Ty} {v_c : Value} {vis : Bool} {R₁ : PathElems}
    {π₁ : List HStep_m61D} {t : BC.Ty} {Αn : BC.LftSet} {Γw : BC.LftCtx}
    (hst : Env.DescStateG_m379B b false D Δ Γ Ω i (Env.actDSite_m379B hs hcur hget hQ₀ hrNd hNd)
      P a u R R' (.resLoan true ℓ α₀ α τ_p v_c vis β₀ β τ_f τs_l) (.loan :: R₁) (.res β :: π₁) t
      Αn Γw)
    (hsp : SpineToA_m363I v_c R₁ π₁ u)
    (hsee : Sees_m61D D Γw v_c.toBC π₁ (some a) → G) : G := by
  have hD : D.WellFormed := hs.1.declsWf
  obtain ⟨hpath, hread, hP, -, -, -, -, -, hle, -, -, -⟩ := id hst
  have hpath' : c.SLPathB_m82A b R R' := hpath
  have hread' : Read c R (.resLoan true ℓ α₀ α τ_p v_c vis β₀ β τ_f τs_l) := hread
  obtain ⟨hnwf, -, -, -, hAH, -, -, hrC⟩ :=
    Env.actContentNode_m379B hs hget hQ₀ hrNd hNd hpath'.loanSpine hread'
  unfold Value.WellFormed at hnwf
  obtain ⟨-, -, -, hcwf, -⟩ := hnwf
  have hAHc : v_c.AnchorsHidden := by simpa [Value.AnchorsHidden] using hAH
  have hP' : P = (Q₀ ++ .loan :: R) ++ .loan :: R₁ := by
    rw [hP]
    simp [Env.actDSite_m379B]
  have hrw : Read root ((Q₀ ++ .loan :: R) ++ [.loan]) v_c :=
    hrC.append (Read.cons_iff.mpr ⟨v_c, rfl, .base rfl rfl⟩)
  rcases hsp.seesOrDropA hD hun hcwf hAHc hle with hse | hfd | had
  · exact hsee hse
  · refine hGs (hfo ?_)
    rw [hP']
    have h := (hfd.append_m382B hrw).weak hle
    simpa using h
  · obtain ⟨Q₁, R₂, hR₂, had'⟩ := had.toAt_m382B
    have hd := (had'.append_m382B hrw).weak_m382B hle
    subst hR₂
    have hlen : R₂.length < m := by
      have h1 := hm (R ++ .loan :: (Q₁ ++ .loan :: R₂)) (by rw [hP']; simp)
      simp only [List.length_append, List.length_cons] at h1
      omega
    refine hGs (ih Ω hs i x root _ R₂ a u hcur hget ha ?_ hun hlen hd)
    rw [hP'] at hspP
    simpa using hspP

/-! ## The descent of kind `(true, false)` at an activated site -/

/-- **The descent inside reserved content at an activated site** (proved): every descent state of
    kind `(true, false)` at the activated site (rest at most `B`) gives a strict step of V1's
    order, given the cover of every activated drop of a rest shorter than `m` (`ih`), the fold
    drops through activated content (`hAF`), the BC residues of G1b-INT (`hres5`, a theorem:
    `Env.g1bResidues_m389B`), and the subject's path `P = Q₀ ++ .loan :: R'` with `R'` of length at
    most `m`. -/
theorem Env.actDescTrue_m394B {Δ : TyVarCtx} {Γ : BC.LftCtx} {Ω : Env}
    (hs : Env.RealState_m68D D Δ Γ Ω) {i : Nat} {x : String} {root Nd c : Value}
    {Q₀ : PathElems} {τt : BC.Ty} (hcur : i < Ω.curFrame.bindings.length)
    (hget : Ω.bindings[i]? = some (.named x, root)) (hQ₀ : root.FoldedSpineAlong Q₀)
    (hrNd : Read root Q₀ Nd) (hNd : Value.ActSite_m363I Nd c τt)
    (hres5 : Env.G1bResidues_m382B D Δ.toBC)
    (hAF : ∀ (Ω' : Env), Env.RealState_m68D D Δ Γ Ω' →
      ∀ (i : Nat) (x : String) (root : Value) (P : PathElems) (a : Lifetime) (u : Value),
        i < Ω'.curFrame.bindings.length → Ω'.bindings[i]? = some (.named x, root) →
        a ∈ Ω'.hidden → root.FoldedSpineAlong P → root.InArlArbContent P → u.LandNode_m62D a →
        Value.FoldDropA_m363I D Δ (Env.hctx Γ Ω') (Env.hctx Γ Ω') root P u a →
        Env.StepLtA_m375B Env.foldedCnt_m81D Env.visShr_m81D D Δ Γ Ω')
    {m : Nat} (ih : Env.ActDropIH_m382B D Δ Γ m)
    {R'₀ : PathElems} {a : Lifetime} {u : Value} (ha : a ∈ Ω.hidden)
    (hspP : root.FoldedSpineAlong (Q₀ ++ .loan :: R'₀)) (hun : u.LandNode_m62D a)
    (hle0 : R'₀.length ≤ m) (hrdP : Read root (Q₀ ++ .loan :: R'₀) u) :
    ∀ (B mm : Nat) (Rrest : PathElems), Rrest.length = mm → mm ≤ B → ∀ (sz : Nat) (t : BC.Ty),
      sizeOf t = sz →
      Env.DescIHG_m379B true false
        (Env.StepLtA_m375B Env.foldedCnt_m81D Env.visShr_m81D D Δ Γ Ω) D Δ Γ Ω i
        (Env.actDSite_m379B hs hcur hget hQ₀ hrNd hNd) (Q₀ ++ .loan :: R'₀) a u Rrest t := by
  intro B
  have hD : D.WellFormed := hs.1.declsWf
  obtain ⟨hF, hG, hL, hFB, hLB⟩ := hres5
  set S := Env.actDSite_m379B hs hcur hget hQ₀ hrNd hNd
  set P := Q₀ ++ .loan :: R'₀
  have hfin : Value.InArlArbContent root P :=
    ⟨Q₀, R'₀, Nd, rfl, hrNd, by
      rcases hNd with ⟨α₁, τp₁, τc₁, β₁, τf₁, rfl, -⟩ | ⟨α₁, τp₁, β₁, τf₁, rfl, -⟩
      · exact .inr ⟨α₁, τp₁, τc₁, β₁, τf₁, c, rfl⟩
      · exact .inl ⟨α₁, τp₁, β₁, τf₁, c, rfl⟩⟩
  have hfo := hAF Ω hs i x root P a u hcur hget ha hspP hfin hun
  have hm : ∀ R₂, P = Q₀ ++ .loan :: R₂ → R₂.length ≤ m := fun R₂ hR₂ => by
    have h := List.append_cancel_left hR₂
    simp only [List.cons.injEq, true_and] at h
    rw [← h]
    exact hle0
  have hmem : (BC.Binder.named x, root) ∈ Ω.bindings := List.mem_of_getElem? hget
  have hwfu := Value.WellFormed.read_at_spine hrdP (hs.1.bindingsWf _ hmem) hspP
  /- the `⊥` row's stops, of kind `true` -/
  have hbsR : Env.ActBotStopOpen_m382B D Δ Γ Ω i S P a u true := by
    intro R R'' Nn Rrest π τ_b Αn Γw hst hnr hf R₂ Rrest₂ P₂ C π₂ hRr hs₂ hrC hd hspC hkind
    rcases hkind with ⟨α, τp, τc, β, τf, w, rfl⟩ | ⟨T, n, hdC, τs, vs, ηs, φ, rfl⟩ | hlive
    · exact Env.actBotStopArl_m382B hs hcur hget hQ₀ hrNd hNd hG ih hfo ha hspP hun hm hst hRr
        hs₂ hrC hd hspC
    · obtain ⟨hpath, hread, -⟩ := id hst
      have hpath' : c.SLPathB_m82A true R R'' := hpath
      have hsC : c.SLPathB_m82A true (R ++ R₂) (R'' ++ P₂) := hpath'.append_m73D hread hs₂
      obtain ⟨T_d, αs, θ, hT, rfl⟩ := Env.actFoldedNode_m392B hs hget hQ₀ hrNd hNd hsC.loanSpine
        (hread.append hrC)
      by_cases hstr : T_d.IsStruct_m87D
      · exact Env.actBotStopStruct_m392B hs hcur hget hQ₀ hrNd hNd hst hs₂ hrC hd hT hstr
      · exact Env.actBotStopEnum_m392B hs hcur hget hQ₀ hrNd hNd hst hs₂ hrC hd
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
      exact Env.actBotStopRes_m392B hs hcur hget hQ₀ hrNd hNd hst hs₂ hrC hd
  have hbot : Env.ActBotRow_m379B D Δ Γ Ω i S P a u true :=
    Env.actBotRowOf_m382B hs hcur hget hQ₀ hrNd hNd ha hspP hun hbsR
  have hdrAct : Env.ActDrActRow_m379B D Δ Γ Ω i S P u true :=
    Env.actDrActRowOf_m382B hs hcur hget hQ₀ hrNd hNd
      (Env.actDrArl_m382B hs hcur hget hQ₀ hrNd hNd hG ih hfo ha hspP hun hm)
  have hk := Env.actHooks_m379B hs hcur hget hQ₀ hrNd hNd ha hspP hun hbot hdrAct
  have hnodeB := Env.actNodeB_m382B (b := true) hs hcur hget hQ₀ hrNd hNd hFB hLB ih hfo ha hspP
    hun hm
  refine Env.descendGI_m379B hs S hk B
    (fun R R'' M Rrest π t Αn Γw _ _ hst hM => ?_)
    (fun R R'' M Rrest π t Αn Γw hB ihR hst hM => ?_)
    (fun R R'' M Rrest π t Αn Γw _ ihR ihT hst hM =>
      Env.actNodeG_m382B hD hk hun hdrAct
        (fun R₃ R₃' M₃ Rrest₃ π₃ t₃ Αn₃ Γw₃ ihR₃ ihT₃ hst₃ hcase => by
          rcases hcase with ⟨α, τp, τc, β, τf, w, rfl, hcg | hleft⟩ | hb'
          · obtain ⟨α', β', τ'p, τ'c, τ'f, ht, hα, hβ, hp, hc, hf, hwp⟩ := hcg
            exact Env.actNodeCongL_m382B hs hcur hget hQ₀ hrNd hNd hF ih hfo ha hspP hun hm hst₃
              ht hα hβ hp hc hf hwp
          · obtain ⟨e, hpc, hcf, hce, hce', hF', -, hwp, hroot⟩ := hleft
            exact Env.actNodeLeftL_m382B hs hcur hget hQ₀ hrNd hNd hL ih hfo ha hspP hun hm hst₃
              hpc hcf hce hce' hF' hroot hwp
          · exact hnodeB R₃ R₃' M₃ Rrest₃ π₃ t₃ Αn₃ Γw₃ ihR₃ ihT₃ hst₃ hb')
        ihR ihT hst hM)
    hun (fun hnr => Value.endNode_m73D hwfu hun hnr)
  · /- a nested fold -/
    obtain ⟨T, n, hdM, τs, vs, ηs, φ, rfl⟩ := hM
    obtain ⟨hpath, hread, -⟩ := id hst
    have hpath' : c.SLPathB_m82A true R R'' := hpath
    obtain ⟨T_d, αs, θ, hT, rfl⟩ := Env.actFoldedNode_m392B hs hget hQ₀ hrNd hNd hpath'.loanSpine
      hread
    by_cases hstr : T_d.IsStruct_m87D
    · exact Env.actFoldStruct_m392B hs hcur hget hQ₀ hrNd hNd hst hT hstr
    · exact Env.actFoldDispatch_m392B hs hcur hget hQ₀ hrNd hNd ih hAF ha hspP hun hm hbot hT hstr
        _ t rfl R R'' π Αn Γw hst
  · /- a node holding a live reservation: the reservation mode of kind `true` -/
    refine Env.resDescendG_m394B hs
      (Env.actResRows_m394B hs hcur hget hQ₀ hrNd hNd
        (fun R₂ R₂' R₁ π₁ t₂ Αn₂ Γw₂ ℓ α₀ α τ_p v_c vis β₀ β τ_f τs_l α' β' τ'_p τ'_c τ'_f hst₂
            hlt hsp ht hge hle' hp hc hf hwp =>
          Env.actContentEntry_m394B hs hcur hget hQ₀ hrNd hNd id ih hfo ha hspP hun hm hst₂ hsp
            fun hse => ihR R₁ hlt τ'_c (R₂ ++ [.loan]) (R₂' ++ [.loan]) v_c π₁ _ Γw₂
              (Env.actContentStateG_m394B hst₂ hsp ht hge hle' hp hc hf hwp hse)))
      hun _ Rrest rfl le_rfl _ t rfl R R'' M π Αn Γw hst hM

/-! ## `hR6` -/

/-- **The congruence at a live reservation of activated content** (proved; `Env.ActShapesR6_m394B`):
    content entry (`Env.actContentEntry_m394B`), the content state of kind `(true, false)` answered
    by the descent inside reserved content (`Env.actDescTrue_m394B`). -/
theorem Env.actShapesR6_m394B {Δ : TyVarCtx} {Γ : BC.LftCtx} {Ω : Env}
    (hs : Env.RealState_m68D D Δ Γ Ω) {i : Nat} {x : String} {root Nd c : Value}
    {Q₀ : PathElems} {τt : BC.Ty} (hcur : i < Ω.curFrame.bindings.length)
    (hget : Ω.bindings[i]? = some (.named x, root)) (hQ₀ : root.FoldedSpineAlong Q₀)
    (hrNd : Read root Q₀ Nd) (hNd : Value.ActSite_m363I Nd c τt)
    (hres5 : Env.G1bResidues_m382B D Δ.toBC)
    (hAF : ∀ (Ω' : Env), Env.RealState_m68D D Δ Γ Ω' →
      ∀ (i : Nat) (x : String) (root : Value) (P : PathElems) (a : Lifetime) (u : Value),
        i < Ω'.curFrame.bindings.length → Ω'.bindings[i]? = some (.named x, root) →
        a ∈ Ω'.hidden → root.FoldedSpineAlong P → root.InArlArbContent P → u.LandNode_m62D a →
        Value.FoldDropA_m363I D Δ (Env.hctx Γ Ω') (Env.hctx Γ Ω') root P u a →
        Env.StepLtA_m375B Env.foldedCnt_m81D Env.visShr_m81D D Δ Γ Ω')
    {m : Nat} (ih : Env.ActDropIH_m382B D Δ Γ m)
    {R'₀ : PathElems} {a : Lifetime} {u : Value} (ha : a ∈ Ω.hidden)
    (hspP : root.FoldedSpineAlong (Q₀ ++ .loan :: R'₀)) (hun : u.LandNode_m62D a)
    (hle0 : R'₀.length ≤ m) :
    Env.ActShapesR6_m394B D Δ Γ Ω i (Env.actDSite_m379B hs hcur hget hQ₀ hrNd hNd)
      (Q₀ ++ .loan :: R'₀) a u := by
  intro Rrest _ R₂ R₂' R₁ π₁ t₂ Αn₂ Γw₂ ℓ α₀ α τ_p v_c vis β₀ β τ_f τs_l α' β' τ'_p τ'_c τ'_f hst₂
    _ hsp ht hge hle' hp hc hf hwp
  have hfin : Value.InArlArbContent root (Q₀ ++ .loan :: R'₀) :=
    ⟨Q₀, R'₀, Nd, rfl, hrNd, by
      rcases hNd with ⟨α₁, τp₁, τc₁, β₁, τf₁, rfl, -⟩ | ⟨α₁, τp₁, β₁, τf₁, rfl, -⟩
      · exact .inr ⟨α₁, τp₁, τc₁, β₁, τf₁, c, rfl⟩
      · exact .inl ⟨α₁, τp₁, β₁, τf₁, c, rfl⟩⟩
  have hfo := hAF Ω hs i x root _ a u hcur hget ha hspP hfin hun
  have hm : ∀ R₃, Q₀ ++ .loan :: R'₀ = Q₀ ++ .loan :: R₃ → R₃.length ≤ m := fun R₃ hR₃ => by
    have h := List.append_cancel_left hR₃
    simp only [List.cons.injEq, true_and] at h
    rw [← h]
    exact hle0
  have hrdP : Read root (Q₀ ++ .loan :: R'₀) u := by
    obtain ⟨-, hread, hP, -⟩ := id hst₂
    rw [hP]
    exact (Env.actDSite_m379B hs hcur hget hQ₀ hrNd hNd).hrd.append
      (hread.append (Read.cons_iff.mpr ⟨v_c, rfl, hsp.read_m379B⟩))
  exact Env.actContentEntry_m394B hs hcur hget hQ₀ hrNd hNd id ih hfo ha hspP hun hm hst₂ hsp
    fun hse => Env.actDescTrue_m394B hs hcur hget hQ₀ hrNd hNd hres5 hAF ih ha hspP hun hle0 hrdP
      R₁.length _ R₁ rfl le_rfl _ τ'_c rfl (R₂ ++ [.loan]) (R₂' ++ [.loan]) v_c π₁ _ Γw₂
      (Env.actContentStateG_m394B hst₂ hsp ht hge hle' hp hc hf hwp hse)

/-! ## The pass -/

/-- **The call-time pass with V1's target, every activated site discharged** (proved): round
    m394B's `Env.callRealizeA9_m394B` with `hR6` discharged (`Env.actShapesR6_m394B`). Remaining
    hypothesis: `hG1b` (a fold drop whose rest below the fold field enters activated content). -/
theorem Env.callRealizeA10_m394B {Δ : TyVarCtx} {Γ : BC.LftCtx} {Ω₀ : Env}
    (hG1b : ∀ (Ω : Env), Env.RealState_m68D D Δ Γ Ω →
      ∀ (i : Nat) (x : String) (root : Value) (P : PathElems) (a : Lifetime) (u : Value),
        i < Ω.curFrame.bindings.length → Ω.bindings[i]? = some (.named x, root) →
        a ∈ Ω.hidden → root.FoldedSpineAlong P → root.InArlArbContent P → u.LandNode_m62D a →
        Value.FoldDropG1b_m392B D Δ (Env.hctx Γ Ω) (Env.hctx Γ Ω) root P u a →
        Env.StepLtA_m375B Env.foldedCnt_m81D Env.visShr_m81D D Δ Γ Ω)
    (hinv : Env.SimInvariantEC_m68D D Δ Γ [] Ω₀) :
    ∃ Ω', Reorg D Δ Γ Ω₀ Γ Ω' ∧ Env.SimInvariantEC_m68D D Δ Γ [] Ω' ∧ Env.RealRel_m68D Ω₀ Ω' ∧
      (Env.HiddenRealized_m65D D Ω' ∧ Env.PromiseRealized_m65D D Ω' ∧
        Env.NoHidDropCurA_m363I D Δ Γ Ω') ∧
        (Env.VarBack_m119D Ω₀ Ω' ∧
          (Env.FoldedFieldsAtEmpty D Δ Γ [] Ω₀ → Env.FoldedFieldsAtEmpty D Δ Γ [] Ω')) := by
  have hres5 := Env.g1bResidues_m389B (Δ := Δ.toBC) hinv.realState_m68D.1.declsWf
  exact Env.callRealizeA9_m394B hG1b
    (fun m ih Ω hs i x root hb hi Q₀ R' a u ha hsp hun hle N c τt hQ₀ hrN hN =>
      Env.actShapesR6_m394B hs hi hb hQ₀ hrN hN hres5 (Env.foldDropInA_m392B hG1b) ih ha hsp hun
        hle) hinv

end BorrowCheck.LLBCA

end
