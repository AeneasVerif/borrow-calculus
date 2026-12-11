module

public import BorrowCheck.LLBCA.Proofs.Sim.Environment.HidDropPassA382

@[expose] public section

/-! # V1-R4: G1b-INT's step S1 at an activated site (round m382B)

Proof-only. Round m375B proved G1b-INT's header retarget S1 at a FOLD field
(`Env.g1bIntRowCore_m375B`, a `rewriteAt` step). Here S1 is proved at an ACTIVATED site: an
activated reserved loan `C = ARL(α, τ_p, τ_c, β, τ_f, w)` at a loan-spine path of the content of
another activated node is retargeted to `ARL(α, τ_p, τ_c, β, τ''_f, w)`; the step is a REAL step of
class `toBCRewrite` (the outer content's view changes at `C`'s header, re-checked by the caller's
`hre`) and is NEUTRAL for V1's 7-key (`Value.sig7_hdr_m368I`).

* **`Env.actArlRetarget_m382B`**: S1 at an activated site. -/

namespace BorrowCheck.LLBCA

open BorrowCheck.LLBCA.HidingShapes

variable {D : BC.DeclCtx}

/-- **G1b-INT's step S1 at an activated site** (proved): at an activated site (node `Nd` read at
    the folded-spine path `Q₀` of a current-frame named binding, content `c`, target `τt`), an
    activated reserved loan `C = ARL(α, τ_p, τ_c, β, τ_f, w)` at the loan-spine path `R` of `c`,
    and an intermediate future `τ''_f` with G1b-INT's two node facts at `C`'s own index — (a)
    `τ_f ≤ τ''_f`, (c) `w.toBC ≤ mut_loan β τ''_f` —, well formed, compatible with `τ_f` and
    valid, and the outer content re-checked for the new header (`hre`): the retarget
    `C ↦ ARL(α, τ_p, τ_c, β, τ''_f, w)` is a REAL step of class `toBCRewrite` keeping V1's key. -/
theorem Env.actArlRetarget_m382B {Δ : TyVarCtx} {Γ : BC.LftCtx} {Ω : Env}
    (hs : Env.RealState_m68D D Δ Γ Ω) {i : Nat} {x : String} {root Nd c : Value}
    {Q₀ : PathElems} {τt : BC.Ty} (hcur : i < Ω.curFrame.bindings.length)
    (hget : Ω.bindings[i]? = some (.named x, root)) (hQ₀ : root.FoldedSpineAlong Q₀)
    (hrNd : Read root Q₀ Nd) (hNd : Value.ActSite_m363I Nd c τt)
    {R : PathElems} {α β : Option Lifetime} {τp τc τf τf'' : BC.Ty} {w : Value}
    (hP : c.LoanSpineAlong false R) (hrC : Read c R (.activatedResLoan α τp τc β τf w))
    (ha : BC.Subtype D Δ.toBC (Env.hctx Γ Ω)
      (Value.alphaAt (Env.hctx Γ Ω) (Value.alphaAt (Env.hctx Γ Ω) ∅ root Q₀) c R) τf τf'')
    (hcc : BC.Subtype D Δ.toBC (Env.hctx Γ Ω)
      (Value.alphaAt (Env.hctx Γ Ω) (Value.alphaAt (Env.hctx Γ Ω) ∅ root Q₀) c R) w.toBC
      (.mutLoan (BC.LftVar.ofOpt β) τf''))
    (hf''w : τf''.WellFormed D Δ.toBC) (hcomp : BC.Compat D τf τf'')
    (hf''v : τf''.ValidLifetimes (Env.hctx Γ Ω))
    (hre : ∀ c', Write c R (.activatedResLoan α τp τc β τf'' w) c' →
      BC.Subtype D Δ.toBC (Env.hctx Γ Ω) (Value.alphaAt (Env.hctx Γ Ω) ∅ root Q₀) c'.toBC τt) :
    ∃ out, Write root (Q₀ ++ .loan :: R) (.activatedResLoan α τp τc β τf'' w) out ∧
      Env.NeutralA_m375B Env.foldedCnt_m81D Env.visShr_m81D D Δ Γ Ω (Ω.update i out) := by
  set Γh := Env.hctx Γ Ω
  set ΑN := Value.alphaAt Γh (Value.alphaAt Γh ∅ root Q₀) c R
  obtain ⟨hnwf, halN, -, -, -, -, -, -⟩ := Env.actContentNode_m379B hs hget hQ₀ hrNd hNd hP hrC
  unfold Value.WellFormed at hnwf
  obtain ⟨hdead, hhdr, hwfc, -⟩ := hnwf
  obtain ⟨hpc, hpf, hpw, hcw, -, hαc, hβc⟩ := BC.Ty.WellFormed.resLoan_iff.mp hhdr
  have hu_wf : (Value.activatedResLoan α τp τc β τf'' w).WellFormed D Δ Γh ΑN := by
    unfold Value.WellFormed
    refine ⟨hdead, BC.Ty.WellFormed.resLoan_iff.mpr ⟨hpc, hpf.trans hcomp, hpw, hcw, hf''w, hαc,
      hβc⟩, hwfc, ?_⟩
    simpa only [HasType, BC.LftVar.monadLift_eq_ofOpt] using hcc
  have hu_al : (Value.activatedResLoan α τp τc β τf'' w).AllValidLifetimes Γh := by
    obtain ⟨hva, hvβ, hvc, hvp, hvcc, -⟩ := halN
    unfold Value.AllValidLifetimes
    exact ⟨hva, hvβ, hvc, hvp, hvcc, hf''v⟩
  have hleaf : Subtype D Δ Γh ΑN Ω.loanSet (.activatedResLoan α τp τc β τf w)
      (.activatedResLoan α τp τc β τf'' w) :=
    Subtype.g1bInt_leaf_m368I hdead ha hcc
  have hanc : ∀ {Γa : BC.LftCtx},
      ((Value.activatedResLoan α τp τc β τf w).AnchorsDead Γa →
        (Value.activatedResLoan α τp τc β τf'' w).AnchorsDead Γa) ∧
      ((Value.activatedResLoan α τp τc β τf w).AnchorsContained Γa →
        (Value.activatedResLoan α τp τc β τf'' w).AnchorsContained Γa) :=
    fun {Γa} => ⟨fun h => by simpa [Value.AnchorsDead] using h,
      fun h => by simpa [Value.AnchorsContained] using h⟩
  have hkept : (Value.activatedResLoan α τp τc β τf w).ResKept
      (.activatedResLoan α τp τc β τf'' w) :=
    fun r hr => by simpa [Value.resFalseLoans] using hr
  have hmb : Value.MbFoldBackLeK_m126D D Δ Γh (.activatedResLoan α τp τc β τf w)
      (.activatedResLoan α τp τc β τf'' w) := by
    refine (Value.MbFoldBack_m119D.same (fun e => ?_) (fun _ _ _ _ _ _ he => by cases he)
      (fun _ _ _ _ _ _ _ _ he => by cases he) (fun _ _ he => by cases he)).toK_m126D _
    cases e with
    | loan => rfl
    | var | deref | bot | cycle | field | ifThenElse => rfl
  obtain ⟨c', hwP⟩ := read_write_exists hrC (.activatedResLoan α τp τc β τf'' w)
  have hcR : c.FoldedSpineAlong R := hP.foldedSpine R
  have hrAll : Read root (Q₀ ++ .loan :: R) (.activatedResLoan α τp τc β τf w) := by
    obtain ⟨-, -, -, -, -, -, -, hrd⟩ := Env.actContentNode_m379B hs hget hQ₀ hrNd hNd hP hrC
    exact hrd
  have hspAll : root.FoldedSpineAlong (Q₀ ++ .loan :: R) := by
    obtain ⟨-, -, -, -, -, -, hsp, -⟩ := Env.actContentNode_m379B hs hget hQ₀ hrNd hNd hP hrC
    exact hsp
  rcases hNd with ⟨α₁, τp₁, τc₁, β₁, τf₁, rfl, rfl⟩ | ⟨α₁, τp₁, β₁, τf₁, rfl, rfl⟩
  · obtain ⟨out, hwA, hstep⟩ := Env.actContentRewrite_m363I hs.1 hcur hget hQ₀ hrNd hP hrC hwP
      hleaf hu_wf hu_al (by rw [BC.LftVar.monadLift_eq_ofOpt]; exact hre c' hwP)
    have hwAll : Write root (Q₀ ++ .loan :: R) (.activatedResLoan α τp τc β τf'' w) out :=
      Write.append hrNd (.activatedResLoan rfl rfl rfl hwP) hwA
    have hsig : out.sig7_m368I = root.sig7_m368I :=
      hwAll.sig7_eq_m375B hrAll hspAll (Value.sig7_hdr_m368I α β τp τc τf τf'' w)
    exact ⟨out, hwAll, .toBCRewrite hstep hanc hkept hmb
        (fun _ => Env.viewKeptFF_arl_m493B hget hrNd hwA hP hrC hwP
          (fun hN => by simpa only [Value.FFAR] using hN)),
      Env.keyA_update_m375B hget hsig⟩
  · obtain ⟨out, hwA, hstep⟩ := Env.actContentRewriteB_m375B hs.1 hcur hget hQ₀ hrNd hP hrC hwP
      hleaf hu_wf hu_al (by rw [BC.LftVar.monadLift_eq_ofOpt]; exact hre c' hwP)
    have hwAll : Write root (Q₀ ++ .loan :: R) (.activatedResLoan α τp τc β τf'' w) out :=
      Write.append hrNd (.activatedResBorrow rfl rfl rfl hwP) hwA
    have hsig : out.sig7_m368I = root.sig7_m368I :=
      hwAll.sig7_eq_m375B hrAll hspAll (Value.sig7_hdr_m368I α β τp τc τf τf'' w)
    exact ⟨out, hwAll, .toBCRewrite hstep hanc hkept hmb
        (fun _ => Env.viewKeptFF_arb_m493B hget hrNd hwA hP hrC hwP
          (fun hN => by simpa only [Value.FFAR] using hN)),
      Env.keyA_update_m375B hget hsig⟩

/-! ## An activated drop at a given site, and the descent from it -/

/-- Proof-only (round m382B): **an activated drop at the site `Q₀`, with the rest `R'`**
    (`Value.ActDropA_m363I` with its site and rest named). -/
def Value.ActDropAt_m382B (D : BC.DeclCtx) (Δ : TyVarCtx) (Γ Γw : BC.LftCtx) (v : Value)
    (Q₀ R' : PathElems) (u : Value) (a : Lifetime) : Prop :=
  ∃ (N c : Value) (τt : BC.Ty) (π' : List HStep_m61D) (Γk : BC.LftCtx) (Α' : BC.LftSet),
    Read v Q₀ N ∧ Value.ActSite_m363I N c τt ∧ SpineToA_m363I c R' π' u ∧ BC.Ctx.Le Γ Γk ∧
    BC.Ctx.Le Γw Γk ∧ BC.Subtype D Δ.toBC Γ Α' c.toBC τt ∧
    Sees_m61D D Γk c.toBC π' (some a) ∧ ¬ Sees_m61D D Γk τt π' (some a) ∧ HidAt_m61D D Γk τt π'

/-- An activated drop at a named site is an activated drop. -/
theorem Value.ActDropAt_m382B.toA {Δ : TyVarCtx} {Γ Γw : BC.LftCtx} {v u : Value}
    {Q₀ R' : PathElems} {a : Lifetime} (h : Value.ActDropAt_m382B D Δ Γ Γw v Q₀ R' u a) :
    Value.ActDropA_m363I D Δ Γ Γw v (Q₀ ++ .loan :: R') u a := by
  obtain ⟨N, c, τt, π', Γk, Α', h1, h2, h3, h4, h5, h6, h7, h8, h9⟩ := h
  exact ⟨Q₀, R', N, c, τt, π', Γk, Α', rfl, h1, h2, h3, h4, h5, h6, h7, h8, h9⟩

/-- An activated drop is an activated drop at some site. -/
theorem Value.ActDropA_m363I.toAt_m382B {Δ : TyVarCtx} {Γ Γw : BC.LftCtx} {v u : Value}
    {P : PathElems} {a : Lifetime} (h : Value.ActDropA_m363I D Δ Γ Γw v P u a) :
    ∃ Q₀ R', P = Q₀ ++ .loan :: R' ∧ Value.ActDropAt_m382B D Δ Γ Γw v Q₀ R' u a := by
  obtain ⟨Q₀, R', N, c, τt, π', Γk, Α', hR, h1, h2, h3, h4, h5, h6, h7, h8, h9⟩ := h
  exact ⟨Q₀, R', hR, N, c, τt, π', Γk, Α', h1, h2, h3, h4, h5, h6, h7, h8, h9⟩

/-- **The seed at a named site** (`Env.actSeed_m379B` keeping the site). -/
theorem Env.actSeedAt_m382B {Δ : TyVarCtx} {Γ : BC.LftCtx} {Ω : Env}
    (hs : Env.RealState_m68D D Δ Γ Ω) {i : Nat} {x : String} {root : Value} {Q₀ R' : PathElems}
    {a : Lifetime} {u : Value} (hb : Ω.bindings[i]? = some (.named x, root))
    (hi : i < Ω.curFrame.bindings.length) (hsp : root.FoldedSpineAlong (Q₀ ++ .loan :: R'))
    (hdrop : Value.ActDropAt_m382B D Δ (Env.hctx Γ Ω) (Env.hctx Γ Ω) root Q₀ R' u a) :
    ∃ (N c : Value) (τt : BC.Ty) (hQ₀ : root.FoldedSpineAlong Q₀)
      (hrN : Read root Q₀ N) (hN : Value.ActSite_m363I N c τt)
      (π : List HStep_m61D) (Γw : BC.LftCtx),
      Env.DescStateG_m379B false false D Δ Γ Ω i (Env.actDSite_m379B hs hi hb hQ₀ hrN hN)
        (Q₀ ++ .loan :: R') a u [] [] c R' π τt (Value.alphaAt (Env.hctx Γ Ω) ∅ root Q₀) Γw := by
  obtain ⟨N, c, τt, π', Γk, Α', hrN, hN, hsp', hΓ, -, -, hse, hns, -⟩ := hdrop
  have hD : D.WellFormed := hs.1.declsWf
  have hQ₀ : root.FoldedSpineAlong Q₀ := Value.FoldedSpineAlong.prefix_m73D hsp
  obtain ⟨hwf, hal⟩ := Env.actNode_wf_m379B hs hb hQ₀ hrN
  obtain ⟨hwfc, -, hty, htw, htv, -, -⟩ := hN.facts_m379B hwf hal
  have hcbc : c.toBC.WellFormed D Δ.toBC := hwfc.toBC.toWF hwfc.toBC_closed
  refine ⟨N, c, τt, hQ₀, hrN, hN, π', Γk, .nil, .base rfl rfl,
    by simp [Env.actDSite_m379B],
    hsp', hty.toTransFree hD hcbc, fun w σ' hrep hw => ?_, htw, htv, hΓ, hse, hns, trivial⟩
  rw [hrep.nil_inv_m73D]
  exact hw

/-- **The cover of an activated drop at a named site** (`Env.actDropStep_m382B` with the shapes
    asked only at that site). -/
theorem Env.actDropStepAt_m382B {Δ : TyVarCtx} {Γ : BC.LftCtx} {Ω : Env}
    (hs : Env.RealState_m68D D Δ Γ Ω) {i : Nat} {x : String} {root : Value} {Q₀ R' : PathElems}
    {a : Lifetime} {u : Value} (hb : Ω.bindings[i]? = some (.named x, root))
    (hi : i < Ω.curFrame.bindings.length) (ha : a ∈ Ω.hidden)
    (hsp : root.FoldedSpineAlong (Q₀ ++ .loan :: R')) (hun : u.LandNode_m62D a)
    (hdrop : Value.ActDropAt_m382B D Δ (Env.hctx Γ Ω) (Env.hctx Γ Ω) root Q₀ R' u a)
    (hO : ∀ (N c : Value) (τt : BC.Ty) (hQ₀ : root.FoldedSpineAlong Q₀)
      (hrN : Read root Q₀ N) (hN : Value.ActSite_m363I N c τt),
      Env.ActShapes_m382B D Δ Γ Ω i (Env.actDSite_m379B hs hi hb hQ₀ hrN hN)
        (Q₀ ++ .loan :: R') a u) :
    Env.StepLtA_m375B Env.foldedCnt_m81D Env.visShr_m81D D Δ Γ Ω := by
  obtain ⟨N, c, τt, hQ₀, hrN, hN, π, Γw, hst⟩ := Env.actSeedAt_m382B hs hb hi hsp hdrop
  obtain ⟨hbs, hdl, hfold, hres, hnode⟩ := hO N c τt hQ₀ hrN hN
  have hbot := Env.actBotRowOf_m382B hs hi hb hQ₀ hrN hN ha hsp hun hbs
  have hdrAct := Env.actDrActRowOf_m382B hs hi hb hQ₀ hrN hN hdl
  have hk := Env.actHooks_m379B hs hi hb hQ₀ hrN hN ha hsp hun hbot hdrAct
  have hmem : (BC.Binder.named x, root) ∈ Ω.bindings := List.mem_of_getElem? hb
  have hrd : Read root (Q₀ ++ .loan :: R') u := by
    obtain ⟨-, -, hP, hsp', -⟩ := hst
    rw [hP]
    exact (Env.actDSite_m379B hs hi hb hQ₀ hrN hN).hrd.append hsp'.read_m379B
  have hwfu := Value.WellFormed.read_at_spine hrd (hs.1.bindingsWf _ hmem) hsp
  exact Env.descendGI_m379B hs _ hk R'.length
    (fun R R' M Rr π' t Αn Γw' _ ih hst' hM => hfold R R' M Rr π' t Αn Γw' ih hst' hM)
    (fun R R' M Rr π' t Αn Γw' _ ih hst' hM => hres R R' M Rr π' t Αn Γw' ih hst' hM)
    (fun R R' M Rr π' t Αn Γw' _ ih ihT hst' hM =>
      Env.actNodeG_m382B hs.1.declsWf hk hun hdrAct hnode ih ihT hst' hM)
    hun (fun hnr => Value.endNode_m73D hwfu hun hnr) _ R' rfl le_rfl _ τt rfl [] [] c π
    (Value.alphaAt (Env.hctx Γ Ω) ∅ root Q₀) Γw hst

/-! ## The induction over the rest of an activated drop -/

/-- Proof-only (round m382B): **every activated drop with a rest shorter than `m` is covered**, at
    every real state: a strict step of V1's order. -/
def Env.ActDropIH_m382B (D : BC.DeclCtx) (Δ : TyVarCtx) (Γ : BC.LftCtx) (m : Nat) : Prop :=
  ∀ (Ω : Env), Env.RealState_m68D D Δ Γ Ω →
    ∀ (i : Nat) (x : String) (root : Value) (Q₀ R' : PathElems) (a : Lifetime) (u : Value),
      i < Ω.curFrame.bindings.length → Ω.bindings[i]? = some (.named x, root) →
      a ∈ Ω.hidden → root.FoldedSpineAlong (Q₀ ++ .loan :: R') → u.LandNode_m62D a →
      R'.length < m →
      Value.ActDropAt_m382B D Δ (Env.hctx Γ Ω) (Env.hctx Γ Ω) root Q₀ R' u a →
      Env.StepLtA_m375B Env.foldedCnt_m81D Env.visShr_m81D D Δ Γ Ω

/-- **The induction over the rest** (proved): if, for every `m`, the shapes hold at every
    activated site of a drop with a rest of length at most `m` given that every drop with a
    shorter rest is covered, then every activated drop is covered. -/
theorem Env.actDropRec_m382B {Δ : TyVarCtx} {Γ : BC.LftCtx}
    (hO : ∀ (m : Nat), Env.ActDropIH_m382B D Δ Γ m →
      ∀ (Ω : Env) (hs : Env.RealState_m68D D Δ Γ Ω) (i : Nat) (x : String) (root : Value)
        (hb : Ω.bindings[i]? = some (.named x, root)) (hi : i < Ω.curFrame.bindings.length)
        (Q₀ R' : PathElems) (a : Lifetime) (u : Value),
        a ∈ Ω.hidden → root.FoldedSpineAlong (Q₀ ++ .loan :: R') → u.LandNode_m62D a →
        R'.length ≤ m →
        ∀ (N c : Value) (τt : BC.Ty) (hQ₀ : root.FoldedSpineAlong Q₀)
          (hrN : Read root Q₀ N) (hN : Value.ActSite_m363I N c τt),
          Env.ActShapes_m382B D Δ Γ Ω i (Env.actDSite_m379B hs hi hb hQ₀ hrN hN)
            (Q₀ ++ .loan :: R') a u) :
    ∀ m, Env.ActDropIH_m382B D Δ Γ m := by
  intro m
  induction m with
  | zero => exact fun _ _ _ _ _ _ _ _ _ _ _ _ _ _ hlt => absurd hlt (Nat.not_lt_zero _)
  | succ m ih =>
      intro Ω hs i x root Q₀ R' a u hi hb ha hsp hun hlt hdrop
      exact Env.actDropStepAt_m382B hs hb hi ha hsp hun hdrop
        (hO m ih Ω hs i x root hb hi Q₀ R' a u ha hsp hun (Nat.lt_succ_iff.mp hlt))

/-! ## Drops below a prefix -/

/-- A fold drop below a read prefix. -/
theorem Value.FoldDropA_m363I.append_m382B {Δ : TyVarCtx} {Γ Γw : BC.LftCtx} {v w u : Value}
    {Q R : PathElems} {a : Lifetime} (hr : Read v Q w)
    (h : Value.FoldDropA_m363I D Δ Γ Γw w R u a) :
    Value.FoldDropA_m363I D Δ Γ Γw v (Q ++ R) u a := by
  obtain ⟨Q₀, T, n, αs, θ₀, τs, vs, ηs, φ, k, hk, R', π', T_d, hk', Γk, Α', hR, hr₀, hsp, hT,
    hΓ, hΓw, hty, hs, hns, hh⟩ := h
  exact ⟨Q ++ Q₀, T, n, αs, θ₀, τs, vs, ηs, φ, k, hk, R', π', T_d, hk', Γk, Α', by rw [hR]; simp,
    hr.append hr₀, hsp, hT, hΓ, hΓw, hty, hs, hns, hh⟩

/-- An activated drop at a named site, below a read prefix. -/
theorem Value.ActDropAt_m382B.append_m382B {Δ : TyVarCtx} {Γ Γw : BC.LftCtx} {v w u : Value}
    {Q Q₁ R₂ : PathElems} {a : Lifetime} (hr : Read v Q w)
    (h : Value.ActDropAt_m382B D Δ Γ Γw w Q₁ R₂ u a) :
    Value.ActDropAt_m382B D Δ Γ Γw v (Q ++ Q₁) R₂ u a := by
  obtain ⟨N, c, τt, π', Γk, Α', h1, h2, h3, h4, h5, h6, h7, h8, h9⟩ := h
  exact ⟨N, c, τt, π', Γk, Α', hr.append h1, h2, h3, h4, h5, h6, h7, h8, h9⟩

/-- An activated drop at a named site in a weaker walk context. -/
theorem Value.ActDropAt_m382B.weak_m382B {Δ : TyVarCtx} {Γ Γw Γw' : BC.LftCtx} {v u : Value}
    {Q₀ R' : PathElems} {a : Lifetime} (hle : BC.Ctx.Le Γw Γw')
    (h : Value.ActDropAt_m382B D Δ Γ Γw' v Q₀ R' u a) :
    Value.ActDropAt_m382B D Δ Γ Γw v Q₀ R' u a := by
  obtain ⟨N, c, τt, π', Γk, Α', h1, h2, h3, h4, h5, h6, h7, h8, h9⟩ := h
  exact ⟨N, c, τt, π', Γk, Α', h1, h2, h3, h4, hle.trans h5, h6, h7, h8, h9⟩

/-! ## G1b-INT at a nested activated reserved loan (the ReservedLoan congruence) -/

/-- Proof-only (round m382B): **G1b-INT's future-level dispatch** (BC level, round m368I's
    "remaining work for R4" item 1, stated): the future descent `τ_f ≤ τ'_f` at the descent's
    index `Αn`, the content `σw` of the activated reserved loan checked at the node's own index
    `ΑC` against `mut_loan β τ_f` and seeing the subject `a` along `π`, the descent's target
    `res_loan(α', τ'_p, τ'_c, β', τ'_f)` NOT seeing it: there is an intermediate future `τ''_f` with
    (a) `τ_f ≤ τ''_f` at `ΑC`, (b) `τ''_f ≤ τ'_f` at `Αn` (trans-free), well formed, compatible
    with `τ_f`, valid, and such that the new re-check target `mut_loan β τ''_f` does not see `a`
    along `π` and passes a hiding shape there. Verdict: TRUE-argued (m368I: the witnesses
    `τ_f[P₁ ++ P₂ ↦ ⊥ C]` / `τ_f[P₁ ↦ mut_loan ρ u₁]` / `τ_f[P₁ ↦ t]` at the three outcome forms of
    `SubtypeTF.fieldDesc_fwv`, with the `res_loan`-in-future and folded-ADT-in-future steps of the
    walk not done). -/
def Env.G1bFutureOpen_m382B (D : BC.DeclCtx) (Δ : BC.TyVarCtx) : Prop :=
  ∀ (Γ Γw : BC.LftCtx) (ΑC Αn : BC.LftSet) (α' β β' : Option Lifetime)
    (τ'p τ'c τf τ'f σw : BC.Ty) (π : List HStep_m61D) (a : Lifetime),
    σw.WellFormed D Δ → τf.WellFormed D Δ → τ'f.WellFormed D Δ → τ'f.ValidLifetimes Γ →
    BC.Ctx.Le Γ Γw →
    BC.Subtype D Δ Γ ΑC σw (.mutLoan (BC.LftVar.ofOpt β) τf) →
    BC.SubtypeTF D Δ Γ Αn τf τ'f → BC.LftLe Γ β β' →
    Sees_m61D D Γw σw π (some a) →
    ¬ Sees_m61D D Γw (.resLoan (BC.LftVar.ofOpt α') τ'p τ'c (BC.LftVar.ofOpt β') τ'f) π (some a) →
    ∃ τf'', BC.Subtype D Δ Γ ΑC τf τf'' ∧ BC.SubtypeTF D Δ Γ Αn τf'' τ'f ∧
      τf''.WellFormed D Δ ∧ BC.Compat D τf τf'' ∧ τf''.ValidLifetimes Γ ∧
      ¬ Sees_m61D D Γw (.mutLoan (BC.LftVar.ofOpt β) τf'') π (some a) ∧
      HidAt_m61D D Γw (.mutLoan (BC.LftVar.ofOpt β) τf'') π

/-- **G1b-INT at a nested activated reserved loan of an activated site** (proved, from the
    future-level dispatch `Env.G1bFutureOpen_m382B`, the cover of shorter activated drops `ih`, and
    the fold drops through activated content `hfoldIn`): at a state of the descent at an activated
    site whose node `M = ARL(α, τ_p, τ_c, β, τ_f, w)` is related to the target by
    Subtype-ReservedLoan. By round m363I's (V) at `M`'s content `w`: a fold drop inside `w`
    (`hfoldIn`), an activated drop inside `w` (a shorter rest: `ih`), or `w`'s view sees the
    subject — then S1 (`Env.actArlRetarget_m382B`: `τ_f ↦ τ''_f`, neutral; the outer content is
    re-checked through the descent's rebuild by Subtype-ReservedLoan at `τ''_f ≤ τ'_f`) makes `M`
    an activated drop of a shorter rest at the new state, covered by `ih` (S2). -/
theorem Env.actNodeCongL_m382B {b : Bool} {Δ : TyVarCtx} {Γ : BC.LftCtx} {Ω : Env}
    (hs : Env.RealState_m68D D Δ Γ Ω) {i : Nat} {x : String} {root Nd c : Value}
    {Q₀ : PathElems} {τt : BC.Ty} (hcur : i < Ω.curFrame.bindings.length)
    (hget : Ω.bindings[i]? = some (.named x, root)) (hQ₀ : root.FoldedSpineAlong Q₀)
    (hrNd : Read root Q₀ Nd) (hNd : Value.ActSite_m363I Nd c τt)
    {P : PathElems} {a : Lifetime} {u : Value} {m : Nat}
    (hF : Env.G1bFutureOpen_m382B D Δ.toBC) (ih : Env.ActDropIH_m382B D Δ Γ m)
    (hfoldIn : Value.FoldDropA_m363I D Δ (Env.hctx Γ Ω) (Env.hctx Γ Ω) root P u a →
      Env.StepLtA_m375B Env.foldedCnt_m81D Env.visShr_m81D D Δ Γ Ω)
    (ha : a ∈ Ω.hidden) (hspP : root.FoldedSpineAlong P) (hun : u.LandNode_m62D a)
    (hm : ∀ R', P = Q₀ ++ .loan :: R' → R'.length ≤ m)
    {R : PathElems} {R' : BC.PathElems} {Rrest : PathElems} {π : List HStep_m61D} {t : BC.Ty}
    {Αn : BC.LftSet} {Γw : BC.LftCtx} {α β : Option Lifetime} {τp τc τf : BC.Ty} {w : Value}
    {α' β' : Option Lifetime} {τ'p τ'c τ'f : BC.Ty}
    (hst : Env.DescStateG_m379B b false D Δ Γ Ω i (Env.actDSite_m379B hs hcur hget hQ₀ hrNd hNd)
      P a u R R' (.activatedResLoan α τp τc β τf w) Rrest π t Αn Γw)
    (ht : t = .resLoan α' τ'p τ'c β' τ'f) (hα : BC.LftGe (Env.hctx Γ Ω) α α')
    (hβ : BC.LftLe (Env.hctx Γ Ω) β β')
    (hp : BC.SubtypeTF D Δ.toBC (Env.hctx Γ Ω) ∅ τ'p τp)
    (hc : BC.SubtypeTF D Δ.toBC (Env.hctx Γ Ω) (BC.LftSet.filterLe (Env.hctx Γ Ω) α Αn) τc τ'c)
    (hf : BC.SubtypeTF D Δ.toBC (Env.hctx Γ Ω) Αn τf τ'f) (hwp : τ'p.WellFormed D Δ.toBC) :
    Env.StepLtA_m375B Env.foldedCnt_m81D Env.visShr_m81D D Δ Γ Ω := by
  have hD : D.WellFormed := hs.1.declsWf
  set Γh := Env.hctx Γ Ω
  set ΑC := Value.alphaAt Γh (Value.alphaAt Γh ∅ root Q₀) c R
  obtain ⟨hpath, hread, hP, hsp, -, hreb, htw, htv, hle, -, hns, -⟩ := hst
  rw [ht] at htw htv
  have h'fw : τ'f.WellFormed D Δ.toBC := (BC.Ty.WellFormed.resLoan_iff.mp htw).2.2.2.2.1
  have h'fv : τ'f.ValidLifetimes Γh := (BC.Ty.ValidLifetimes_resLoan.mp htv).2.2.2.2
  have hpath' : c.SLPathB_m82A b R R' := hpath
  cases hsp with
  | nil => exact hun.elim
  | @arl _ _ _ _ _ _ _ Rw _ hspw =>
  obtain ⟨hnwf, -, -, -, hAH, -, hspC, hrC⟩ :=
    Env.actContentNode_m379B hs hget hQ₀ hrNd hNd hpath'.loanSpine hread
  have hP' : P = (Q₀ ++ .loan :: R) ++ .loan :: Rw := by
    rw [hP]
    simp [Env.actDSite_m379B]
  have hlen : Rw.length < m := by
    have h1 := hm (R ++ .loan :: Rw) (by rw [hP']; simp)
    simp only [List.length_append, List.length_cons] at h1
    omega
  have hrw : Read root ((Q₀ ++ .loan :: R) ++ [.loan]) w :=
    hrC.append (Read.cons_iff.mpr ⟨w, by simp [Value.childAt], .base rfl rfl⟩)
  unfold Value.WellFormed at hnwf
  obtain ⟨hdead, hhdr, hwfw, hty⟩ := hnwf
  have hty' : BC.Subtype D Δ.toBC Γh ΑC w.toBC (.mutLoan (BC.LftVar.ofOpt β) τf) := by
    simpa only [HasType, BC.LftVar.monadLift_eq_ofOpt] using hty
  obtain ⟨-, -, -, -, hfw, -, -⟩ := BC.Ty.WellFormed.resLoan_iff.mp hhdr
  have hAHw : w.AnchorsHidden := by simpa [Value.AnchorsHidden] using hAH
  rcases hspw.seesOrDropA hD hun hwfw hAHw hle with hsew | hfd | had
  · /- the content sees the subject: S1 then S2 -/
    obtain ⟨τf'', h_a, h_b, hw'', hcomp'', hv'', hns'', hhid''⟩ :=
      hF Γh Γw ΑC Αn α' β β' τ'p τ'c τf τ'f w.toBC π a (hwfw.weak hD).toBCWF hfw h'fw h'fv hle
        hty' hf hβ hsew
        (by rw [ht] at hns; simpa only [BC.LftVar.monadLift_eq_ofOpt] using hns)
    have hcc : BC.Subtype D Δ.toBC Γh ΑC w.toBC (.mutLoan (BC.LftVar.ofOpt β) τf'') :=
      BC.SubtypeM.trans hty' (BC.SubtypeM.mutLoan (α := β) (β := β)
        (by rw [BC.LftVar.monadLift_eq_ofOpt]) (by rw [BC.LftVar.monadLift_eq_ofOpt]) BC.LftLe.refl
        h_a)
    have hre : ∀ c', Write c R (.activatedResLoan α τp τc β τf'' w) c' →
        BC.Subtype D Δ.toBC Γh (Value.alphaAt Γh ∅ root Q₀) c'.toBC τt := by
      intro c' hwP
      have hrep := hpath'.write_toBC hread hwP
      have hnode : BC.SubtypeTF D Δ.toBC Γh Αn
          (Value.activatedResLoan α τp τc β τf'' w).toBC t := by
        rw [ht]
        exact .resLoan (by simp only [Value.toBC]) rfl hα hβ hp hc h_b hwp
      exact (hreb _ _ hrep hnode).toSubtype
    obtain ⟨out, hwAll, hneu⟩ := Env.actArlRetarget_m382B hs hcur hget hQ₀ hrNd hNd
      hpath'.loanSpine hread h_a hcc hw'' hcomp'' hv'' hre
    obtain ⟨-, hs', hrel'⟩ := hneu.1.realStep hs
    have hctx' : Env.hctx Γ (Ω.update i out) = Γh :=
      Env.hctx_congr (fun z => by rw [hrel'.2.1]) (fun z => by rw [hrel'.2.2.1])
    have hb' : (Ω.update i out).bindings[i]? = some (.named x, out) := by
      rw [Env.bindings_update Ω i out hget]
      have hi : i < Ω.bindings.length := (List.getElem?_eq_some_iff.mp hget).1
      simp [hi]
    have hi' : i < (Ω.update i out).curFrame.bindings.length := by
      rw [Env.curFrame_bindings_length_update]
      exact hcur
    have hsp' : out.FoldedSpineAlong ((Q₀ ++ .loan :: R) ++ .loan :: Rw) :=
      Value.FoldedSpineAlong.sameChildren_m97D hwAll hrC
        (fun Y hY => by
          cases Y with
          | nil => trivial
          | cons e Y =>
              cases e with
              | loan => simpa [Value.FoldedSpineAlong] using hY
              | var | deref | bot | cycle | field | ifThenElse =>
                  simp [Value.FoldedSpineAlong] at hY)
        (hP' ▸ hspP)
    have hdrop' : Value.ActDropAt_m382B D Δ (Env.hctx Γ (Ω.update i out))
        (Env.hctx Γ (Ω.update i out)) out (Q₀ ++ .loan :: R) Rw u a := by
      rw [hctx']
      exact ⟨_, w, .mutLoan (BC.LftVar.ofOpt β) τf'', π, Γw, ΑC, hwAll.readback,
        .inl ⟨α, τp, τc, β, τf'', rfl, rfl⟩, hspw, hle, hle, hcc, hsew, hns'', hhid''⟩
    exact Env.StepLtA_m375B.afterNeutral hs (.single hneu)
      (ih _ hs' i x out (Q₀ ++ .loan :: R) Rw a u hi' hb' (by rw [hrel'.2.1]; exact ha) hsp' hun
        hlen hdrop')
  · /- a fold drop inside the content -/
    refine hfoldIn ?_
    rw [hP']
    have h := (hfd.append_m382B hrw).weak hle
    simpa using h
  · /- an activated drop inside the content: a shorter rest -/
    obtain ⟨Q₁, R₂, hR₂, had'⟩ := had.toAt_m382B
    have hd := (had'.append_m382B hrw).weak_m382B hle
    subst hR₂
    refine ih Ω hs i x root _ R₂ a u hcur hget ha ?_ hun ?_ hd
    · rw [hP'] at hspP
      simpa using hspP
    · simp only [List.length_append, List.length_cons] at hlen
      omega

/-! ## The cover of every activated drop, with G1b-INT at a nested ARL discharged -/

/-- Proof-only (round m382B): **the open rules at a nested activated node, the ARL congruence
    removed** (it is `Env.actNodeCongL_m382B`): Subtype-ReservedLoan-Left at an ARL,
    Subtype-ReservedBorrow / -ReservedBorrow-Left at an ARB. -/
def Env.ActNodeOpenR_m382B (G : Prop) (D : BC.DeclCtx) (Δ : TyVarCtx) (Γ : BC.LftCtx) (Ω : Env)
    (i : Nat) (S : Env.DSite_m379B D Δ Ω i) (P : PathElems) (a : Lifetime) (u : Value) (b : Bool := false) : Prop :=
  ∀ (R : PathElems) (R' : BC.PathElems) (M : Value) (Rrest : PathElems)
    (π : List HStep_m61D) (t : BC.Ty) (Αn : BC.LftSet) (Γw : BC.LftCtx),
    Env.DescIHLtG_m379B b false G D Δ Γ Ω i S P a u Rrest →
    (∀ t', sizeOf t' < sizeOf t → Env.DescIHG_m379B b false G D Δ Γ Ω i S P a u Rrest t') →
    Env.DescStateG_m379B b false D Δ Γ Ω i S P a u R R' M Rrest π t Αn Γw →
    ((∃ (α : Option Lifetime) (τp τc : BC.Ty) (β : Option Lifetime) (τf : BC.Ty) (w : Value),
        M = .activatedResLoan α τp τc β τf w ∧
        (∃ e : BC.Ty, BC.Compat D τp τc ∧ BC.Compat D τc τf ∧
          BC.Subtype D Δ.toBC (Env.hctx Γ Ω) (BC.LftSet.filterLe (Env.hctx Γ Ω) α Αn) τc e ∧
          BC.Compat D τc e ∧
          BC.Forgettable D Δ.toBC (Env.hctx Γ Ω) ∅ false (.mutBorrow none τp e) ∧
          BC.SubtypeTF D Δ.toBC (Env.hctx Γ Ω) Αn (.mutLoan (BC.LftVar.ofOpt β) τf) t ∧
          τp.WellFormed D Δ.toBC ∧ Env.LeftRootL_m389B D Δ.toBC (Env.hctx Γ Ω) Αn β τf t)) ∨
      (∃ (α : Option Lifetime) (τp : BC.Ty) (β : Option Lifetime) (τf : BC.Ty) (w : Value),
        M = .activatedResBorrow α τp β τf w ∧
        ((∃ (α' β' : Option Lifetime) (τ'p τ'f : BC.Ty),
            t = .resBorrow α' τ'p β' τ'f ∧ BC.LftLe (Env.hctx Γ Ω) α α' ∧
            BC.LftGe (Env.hctx Γ Ω) β β' ∧
            BC.SubtypeTF D Δ.toBC (Env.hctx Γ Ω) (BC.LftSet.filterLe (Env.hctx Γ Ω) β Αn) τp τ'p ∧
            BC.SubtypeTF D Δ.toBC (Env.hctx Γ Ω) ∅ τ'f τf ∧ τ'f.WellFormed D Δ.toBC) ∨
          (BC.LftDead (Env.hctx Γ Ω) α ∧
            BC.SubtypeTF D Δ.toBC (Env.hctx Γ Ω) Αn (.mutBorrow (BC.LftVar.ofOpt β) τf τp) t ∧
            Env.LeftRootB_m389B D Δ.toBC (Env.hctx Γ Ω) Αn β τf τp t)))) →
    G

/-- Proof-only (round m382B): **the open shapes at an activated site, G1b-INT at a nested ARL
    removed**: `Env.ActShapes_m382B` with `Env.ActNodeOpenR_m382B` in place of
    `Env.ActNodeOpen_m382B`. -/
def Env.ActShapesR_m382B (D : BC.DeclCtx) (Δ : TyVarCtx) (Γ : BC.LftCtx) (Ω : Env) (i : Nat)
    (S : Env.DSite_m379B D Δ Ω i) (P : PathElems) (a : Lifetime) (u : Value) : Prop :=
  Env.ActBotStopOpen_m382B D Δ Γ Ω i S P a u ∧ Env.ActDrArlOpen_m382B D Δ Γ Ω i S P u ∧
    (∀ (R : PathElems) (R' : BC.PathElems) (M : Value) (Rrest : PathElems)
      (π : List HStep_m61D) (t : BC.Ty) (Αn : BC.LftSet) (Γw : BC.LftCtx),
      Env.DescIHLtG_m379B false false
        (Env.StepLtA_m375B Env.foldedCnt_m81D Env.visShr_m81D D Δ Γ Ω) D Δ Γ Ω i S P a u Rrest →
      Env.DescStateG_m379B false false D Δ Γ Ω i S P a u R R' M Rrest π t Αn Γw →
      (∃ (T : String) (n : Nat) (hd : Option AdtHeader) (τs : List BC.Ty) (vs : List Value)
        (ηs : List Lifetime) (φ : Bool), M = .adt T n false hd τs vs ηs none φ) →
      Env.StepLtA_m375B Env.foldedCnt_m81D Env.visShr_m81D D Δ Γ Ω) ∧
    (∀ (R : PathElems) (R' : BC.PathElems) (M : Value) (Rrest : PathElems)
      (π : List HStep_m61D) (t : BC.Ty) (Αn : BC.LftSet) (Γw : BC.LftCtx),
      Env.DescIHLtG_m379B false false
        (Env.StepLtA_m375B Env.foldedCnt_m81D Env.visShr_m81D D Δ Γ Ω) D Δ Γ Ω i S P a u Rrest →
      Env.DescStateG_m379B false false D Δ Γ Ω i S P a u R R' M Rrest π t Αn Γw →
      M.HoldsLiveRes → Env.StepLtA_m375B Env.foldedCnt_m81D Env.visShr_m81D D Δ Γ Ω) ∧
    Env.ActNodeOpenR_m382B (Env.StepLtA_m375B Env.foldedCnt_m81D Env.visShr_m81D D Δ Γ Ω) D Δ Γ Ω
      i S P a u

/-- **Every activated drop is covered** (proved, by the induction over the rest,
    `Env.actDropRec_m382B`), from: G1b-INT's future-level dispatch (`hF`), the fold drops through
    activated content at every real state (`hfoldIn`), and the narrowed shapes at every activated
    site of a drop (`hR`, which may use the cover of every shorter drop). The ARL congruence of
    `Env.ActNodeOpen_m382B` is `Env.actNodeCongL_m382B`. -/
theorem Env.actDropAll_m382B {Δ : TyVarCtx} {Γ : BC.LftCtx}
    (hF : Env.G1bFutureOpen_m382B D Δ.toBC)
    (hfoldIn : ∀ (Ω : Env), Env.RealState_m68D D Δ Γ Ω →
      ∀ (i : Nat) (x : String) (root : Value) (P : PathElems) (a : Lifetime) (u : Value),
        i < Ω.curFrame.bindings.length → Ω.bindings[i]? = some (.named x, root) →
        a ∈ Ω.hidden → root.FoldedSpineAlong P → root.InArlArbContent P → u.LandNode_m62D a →
        Value.FoldDropA_m363I D Δ (Env.hctx Γ Ω) (Env.hctx Γ Ω) root P u a →
        Env.StepLtA_m375B Env.foldedCnt_m81D Env.visShr_m81D D Δ Γ Ω)
    (hR : ∀ (m : Nat), Env.ActDropIH_m382B D Δ Γ m →
      ∀ (Ω : Env) (hs : Env.RealState_m68D D Δ Γ Ω) (i : Nat) (x : String) (root : Value)
        (hb : Ω.bindings[i]? = some (.named x, root)) (hi : i < Ω.curFrame.bindings.length)
        (Q₀ R' : PathElems) (a : Lifetime) (u : Value),
        a ∈ Ω.hidden → root.FoldedSpineAlong (Q₀ ++ .loan :: R') → u.LandNode_m62D a →
        R'.length ≤ m →
        ∀ (N c : Value) (τt : BC.Ty) (hQ₀ : root.FoldedSpineAlong Q₀)
          (hrN : Read root Q₀ N) (hN : Value.ActSite_m363I N c τt),
          Env.ActShapesR_m382B D Δ Γ Ω i (Env.actDSite_m379B hs hi hb hQ₀ hrN hN)
            (Q₀ ++ .loan :: R') a u) :
    ∀ m, Env.ActDropIH_m382B D Δ Γ m := by
  refine Env.actDropRec_m382B fun m ih Ω hs i x root hb hi Q₀ R' a u ha hsp hun hle N c τt hQ₀
    hrN hN => ?_
  obtain ⟨hbs, hdl, hfold, hres, hnode⟩ := hR m ih Ω hs i x root hb hi Q₀ R' a u ha hsp hun hle
    N c τt hQ₀ hrN hN
  refine ⟨hbs, hdl, hfold, hres, fun R R'' M Rrest π t Αn Γw ihR ihT hst hcase => ?_⟩
  rcases hcase with ⟨α, τp, τc, β, τf, w, rfl, hcg | hleft⟩ | hb'
  · obtain ⟨α', β', τ'p, τ'c, τ'f, ht, hα, hβ, hp, hc, hf, hwp⟩ := hcg
    have hfin : Value.InArlArbContent root (Q₀ ++ .loan :: R') :=
      ⟨Q₀, R', N, rfl, hrN, by
        rcases hN with ⟨α₁, τp₁, τc₁, β₁, τf₁, rfl, -⟩ | ⟨α₁, τp₁, β₁, τf₁, rfl, -⟩
        · exact .inr ⟨α₁, τp₁, τc₁, β₁, τf₁, c, rfl⟩
        · exact .inl ⟨α₁, τp₁, β₁, τf₁, c, rfl⟩⟩
    exact Env.actNodeCongL_m382B hs hi hb hQ₀ hrN hN hF ih
      (hfoldIn Ω hs i x root _ a u hi hb ha hsp hfin hun) ha hsp hun
      (fun R₂ hR₂ => by
        have h := List.append_cancel_left hR₂
        simp only [List.cons.injEq, true_and] at h
        rw [← h]
        exact hle)
      hst ht hα hβ hp hc hf hwp
  · exact hnode R R'' _ Rrest π t Αn Γw ihR ihT hst (.inl ⟨α, τp, τc, β, τf, w, rfl, hleft⟩)
  · exact hnode R R'' M Rrest π t Αn Γw ihR ihT hst (.inr hb')

/-- **The activated half of the pass's cover** (proved from the hypotheses of
    `Env.actDropAll_m382B`), at every real state. -/
theorem Env.actDropCoverAll_m382B {Δ : TyVarCtx} {Γ : BC.LftCtx}
    (hF : Env.G1bFutureOpen_m382B D Δ.toBC)
    (hfoldIn : ∀ (Ω : Env), Env.RealState_m68D D Δ Γ Ω →
      ∀ (i : Nat) (x : String) (root : Value) (P : PathElems) (a : Lifetime) (u : Value),
        i < Ω.curFrame.bindings.length → Ω.bindings[i]? = some (.named x, root) →
        a ∈ Ω.hidden → root.FoldedSpineAlong P → root.InArlArbContent P → u.LandNode_m62D a →
        Value.FoldDropA_m363I D Δ (Env.hctx Γ Ω) (Env.hctx Γ Ω) root P u a →
        Env.StepLtA_m375B Env.foldedCnt_m81D Env.visShr_m81D D Δ Γ Ω)
    (hR : ∀ (m : Nat), Env.ActDropIH_m382B D Δ Γ m →
      ∀ (Ω : Env) (hs : Env.RealState_m68D D Δ Γ Ω) (i : Nat) (x : String) (root : Value)
        (hb : Ω.bindings[i]? = some (.named x, root)) (hi : i < Ω.curFrame.bindings.length)
        (Q₀ R' : PathElems) (a : Lifetime) (u : Value),
        a ∈ Ω.hidden → root.FoldedSpineAlong (Q₀ ++ .loan :: R') → u.LandNode_m62D a →
        R'.length ≤ m →
        ∀ (N c : Value) (τt : BC.Ty) (hQ₀ : root.FoldedSpineAlong Q₀)
          (hrN : Read root Q₀ N) (hN : Value.ActSite_m363I N c τt),
          Env.ActShapesR_m382B D Δ Γ Ω i (Env.actDSite_m379B hs hi hb hQ₀ hrN hN)
            (Q₀ ++ .loan :: R') a u)
    {Ω : Env} (hs : Env.RealState_m68D D Δ Γ Ω) : Env.ActDropCover_m379B D Δ Γ Ω := by
  intro i x root P a u hi hb ha hsp hun hdrop
  obtain ⟨Q₀, R', rfl, hd⟩ := hdrop.toAt_m382B
  exact Env.actDropAll_m382B hF hfoldIn hR (R'.length + 1) Ω hs i x root Q₀ R' a u hi hb ha hsp
    hun (Nat.lt_succ_self _) hd

/-- **The call-time pass with V1's target, G1b-INT at a nested ARL discharged** (proved from
    `hF`, `hAF`, `hR` only): `Env.callRealizeAtIA_m382B` at round m119D's side invariant, the
    open parts at every real state (as `Env.callRealizeA_m382B`), the activated half of the cover
    `Env.actDropCoverAll_m382B`. Left: `hF` (`Env.G1bFutureOpen_m382B`, BC level), `hAF` (the fold
    drops whose path enters activated content, at every real state), `hR` (the narrowed shapes
    `Env.ActShapesR_m382B`, given the cover of every shorter activated drop). -/
theorem Env.callRealizeA2_m382B {Δ : TyVarCtx} {Γ : BC.LftCtx} {Ω₀ : Env}
    (hF : Env.G1bFutureOpen_m382B D Δ.toBC)
    (hAF : ∀ (Ω : Env), Env.RealState_m68D D Δ Γ Ω →
      ∀ (i : Nat) (x : String) (root : Value) (P : PathElems) (a : Lifetime) (u : Value),
        i < Ω.curFrame.bindings.length → Ω.bindings[i]? = some (.named x, root) →
        a ∈ Ω.hidden → root.FoldedSpineAlong P → root.InArlArbContent P → u.LandNode_m62D a →
        Value.FoldDropA_m363I D Δ (Env.hctx Γ Ω) (Env.hctx Γ Ω) root P u a →
        Env.StepLtA_m375B Env.foldedCnt_m81D Env.visShr_m81D D Δ Γ Ω)
    (hR : ∀ (m : Nat), Env.ActDropIH_m382B D Δ Γ m →
      ∀ (Ω : Env) (hs : Env.RealState_m68D D Δ Γ Ω) (i : Nat) (x : String) (root : Value)
        (hb : Ω.bindings[i]? = some (.named x, root)) (hi : i < Ω.curFrame.bindings.length)
        (Q₀ R' : PathElems) (a : Lifetime) (u : Value),
        a ∈ Ω.hidden → root.FoldedSpineAlong (Q₀ ++ .loan :: R') → u.LandNode_m62D a →
        R'.length ≤ m →
        ∀ (N c : Value) (τt : BC.Ty) (hQ₀ : root.FoldedSpineAlong Q₀)
          (hrN : Read root Q₀ N) (hN : Value.ActSite_m363I N c τt),
          Env.ActShapesR_m382B D Δ Γ Ω i (Env.actDSite_m379B hs hi hb hQ₀ hrN hN)
            (Q₀ ++ .loan :: R') a u)
    (hinv : Env.SimInvariantEC_m68D D Δ Γ [] Ω₀) :
    ∃ Ω', Reorg D Δ Γ Ω₀ Γ Ω' ∧ Env.SimInvariantEC_m68D D Δ Γ [] Ω' ∧ Env.RealRel_m68D Ω₀ Ω' ∧
      (Env.HiddenRealized_m65D D Ω' ∧ Env.PromiseRealized_m65D D Ω' ∧
        Env.NoHidDropCurA_m363I D Δ Γ Ω') ∧
        (Env.VarBack_m119D Ω₀ Ω' ∧
          (Env.FoldedFieldsAtEmpty D Δ Γ [] Ω₀ → Env.FoldedFieldsAtEmpty D Δ Γ [] Ω')) :=
  Env.callRealizeAtIA_m382B
    (fun Ω => Env.VarBack_m119D Ω₀ Ω ∧
      (Env.FoldedFieldsAtEmpty D Δ Γ [] Ω₀ → Env.FoldedFieldsAtEmpty D Δ Γ [] Ω))
    Env.realStepKeeps_m76D_m119D Env.passSide_step_m493B ⟨Env.VarBack_m119D.refl Ω₀, id⟩
    (fun _ hinvΩ _ _ =>
      (((Env.FoldOpenNA_m121D.of_realState_m126D hinvΩ.realState_m68D).toM116C
        Value.actLiftContentKept_m126D hinvΩ.realState_m68D).toM113C_m116C hinvΩ.realState_m68D
        (BC.forgetReplayStruct_m117C hinvΩ.realState_m68D.1.declsWf)
        (BC.coreReplayWF_m117C hinvΩ.realState_m68D.1.declsWf)).toAt_m113C hinvΩ.realState_m68D)
    (fun Ω hinvΩ _ _ => hAF Ω hinvΩ.realState_m68D)
    (fun _ hinvΩ _ _ => Env.actDropCoverAll_m382B hF hAF hR hinvΩ.realState_m68D) hinv

/-! ## S1;S2 at a nested ARL, generically -/

/-- **S1;S2 at a nested activated reserved loan of an activated site** (proved; the scheme of
    `Env.actNodeCongL_m382B` with the retarget supplied): an ARL `C` at the loan-spine path `RC`
    of the site's content, the subject below its content `w` (`SpineToA w Rw π u`, the drop's
    rest `Rw` shorter than `m`). By (V) at `w`: a fold drop inside (`hfoldIn`), an activated drop
    inside (`ih`), or `w`'s view sees the subject — then the producer `hprod` gives a retarget
    `τ''_f` (G1b-INT's node facts, the outer re-check, and the new target hiding the subject), S1
    is `Env.actArlRetarget_m382B` and S2 the activated drop at `C` at the new state (`ih`). -/
theorem Env.actArlS1S2_m382B {Δ : TyVarCtx} {Γ : BC.LftCtx} {Ω : Env}
    (hs : Env.RealState_m68D D Δ Γ Ω) {i : Nat} {x : String} {root Nd c : Value}
    {Q₀ : PathElems} {τt : BC.Ty} (hcur : i < Ω.curFrame.bindings.length)
    (hget : Ω.bindings[i]? = some (.named x, root)) (hQ₀ : root.FoldedSpineAlong Q₀)
    (hrNd : Read root Q₀ Nd) (hNd : Value.ActSite_m363I Nd c τt)
    {P : PathElems} {a : Lifetime} {u : Value} {m : Nat} (ih : Env.ActDropIH_m382B D Δ Γ m)
    (hfoldIn : Value.FoldDropA_m363I D Δ (Env.hctx Γ Ω) (Env.hctx Γ Ω) root P u a →
      Env.StepLtA_m375B Env.foldedCnt_m81D Env.visShr_m81D D Δ Γ Ω)
    (ha : a ∈ Ω.hidden) (hspP : root.FoldedSpineAlong P) (hun : u.LandNode_m62D a)
    {RC Rw : PathElems} {π : List HStep_m61D} {α β : Option Lifetime} {τp τc τf : BC.Ty}
    {w : Value} (hP : c.LoanSpineAlong false RC)
    (hrC : Read c RC (.activatedResLoan α τp τc β τf w))
    (hspw : SpineToA_m363I w Rw π u) (hPeq : P = (Q₀ ++ .loan :: RC) ++ .loan :: Rw)
    (hlen : Rw.length < m)
    (hprod : Sees_m61D D (Env.hctx Γ Ω) w.toBC π (some a) →
      ∃ τf'', BC.Subtype D Δ.toBC (Env.hctx Γ Ω)
          (Value.alphaAt (Env.hctx Γ Ω) (Value.alphaAt (Env.hctx Γ Ω) ∅ root Q₀) c RC) τf τf'' ∧
        τf''.WellFormed D Δ.toBC ∧ BC.Compat D τf τf'' ∧ τf''.ValidLifetimes (Env.hctx Γ Ω) ∧
        ¬ Sees_m61D D (Env.hctx Γ Ω) (.mutLoan (BC.LftVar.ofOpt β) τf'') π (some a) ∧
        HidAt_m61D D (Env.hctx Γ Ω) (.mutLoan (BC.LftVar.ofOpt β) τf'') π ∧
        ∀ c', Write c RC (.activatedResLoan α τp τc β τf'' w) c' →
          BC.Subtype D Δ.toBC (Env.hctx Γ Ω) (Value.alphaAt (Env.hctx Γ Ω) ∅ root Q₀) c'.toBC τt) :
    Env.StepLtA_m375B Env.foldedCnt_m81D Env.visShr_m81D D Δ Γ Ω := by
  have hD : D.WellFormed := hs.1.declsWf
  set Γh := Env.hctx Γ Ω
  set ΑC := Value.alphaAt Γh (Value.alphaAt Γh ∅ root Q₀) c RC
  obtain ⟨hnwf, -, -, -, hAH, -, -, hrCr⟩ := Env.actContentNode_m379B hs hget hQ₀ hrNd hNd hP hrC
  have hrw : Read root ((Q₀ ++ .loan :: RC) ++ [.loan]) w :=
    hrCr.append (Read.cons_iff.mpr ⟨w, by simp [Value.childAt], .base rfl rfl⟩)
  unfold Value.WellFormed at hnwf
  obtain ⟨-, -, hwfw, hty⟩ := hnwf
  have hty' : BC.Subtype D Δ.toBC Γh ΑC w.toBC (.mutLoan (BC.LftVar.ofOpt β) τf) := by
    simpa only [HasType, BC.LftVar.monadLift_eq_ofOpt] using hty
  have hAHw : w.AnchorsHidden := by simpa [Value.AnchorsHidden] using hAH
  rcases hspw.seesOrDropA hD hun hwfw hAHw (BC.Ctx.Le.refl Γh) with hsew | hfd | had
  · obtain ⟨τf'', h_a, hw'', hcomp'', hv'', hns'', hhid'', hre⟩ := hprod hsew
    have hcc : BC.Subtype D Δ.toBC Γh ΑC w.toBC (.mutLoan (BC.LftVar.ofOpt β) τf'') :=
      BC.SubtypeM.trans hty' (BC.SubtypeM.mutLoan (α := β) (β := β)
        (by rw [BC.LftVar.monadLift_eq_ofOpt]) (by rw [BC.LftVar.monadLift_eq_ofOpt]) BC.LftLe.refl
        h_a)
    obtain ⟨out, hwAll, hneu⟩ := Env.actArlRetarget_m382B hs hcur hget hQ₀ hrNd hNd hP hrC h_a
      hcc hw'' hcomp'' hv'' hre
    obtain ⟨-, hs', hrel'⟩ := hneu.1.realStep hs
    have hctx' : Env.hctx Γ (Ω.update i out) = Γh :=
      Env.hctx_congr (fun z => by rw [hrel'.2.1]) (fun z => by rw [hrel'.2.2.1])
    have hb' : (Ω.update i out).bindings[i]? = some (.named x, out) := by
      rw [Env.bindings_update Ω i out hget]
      have hi : i < Ω.bindings.length := (List.getElem?_eq_some_iff.mp hget).1
      simp [hi]
    have hi' : i < (Ω.update i out).curFrame.bindings.length := by
      rw [Env.curFrame_bindings_length_update]
      exact hcur
    have hsp' : out.FoldedSpineAlong ((Q₀ ++ .loan :: RC) ++ .loan :: Rw) :=
      Value.FoldedSpineAlong.sameChildren_m97D hwAll hrCr
        (fun Y hY => by
          cases Y with
          | nil => trivial
          | cons e Y =>
              cases e with
              | loan => simpa [Value.FoldedSpineAlong] using hY
              | var | deref | bot | cycle | field | ifThenElse =>
                  simp [Value.FoldedSpineAlong] at hY)
        (hPeq ▸ hspP)
    have hdrop' : Value.ActDropAt_m382B D Δ (Env.hctx Γ (Ω.update i out))
        (Env.hctx Γ (Ω.update i out)) out (Q₀ ++ .loan :: RC) Rw u a := by
      rw [hctx']
      exact ⟨_, w, .mutLoan (BC.LftVar.ofOpt β) τf'', π, Γh, ΑC, hwAll.readback,
        .inl ⟨α, τp, τc, β, τf'', rfl, rfl⟩, hspw, BC.Ctx.Le.refl Γh, BC.Ctx.Le.refl Γh, hcc, hsew,
        hns'', hhid''⟩
    exact Env.StepLtA_m375B.afterNeutral hs (.single hneu)
      (ih _ hs' i x out (Q₀ ++ .loan :: RC) Rw a u hi' hb' (by rw [hrel'.2.1]; exact ha) hsp' hun
        hlen hdrop')
  · refine hfoldIn ?_
    rw [hPeq]
    simpa using hfd.append_m382B hrw
  · obtain ⟨Q₁, R₂, hR₂, had'⟩ := had.toAt_m382B
    have hd := had'.append_m382B hrw
    subst hR₂
    refine ih Ω hs i x root _ R₂ a u hcur hget ha ?_ hun ?_ hd
    · rw [hPeq] at hspP
      simpa using hspP
    · simp only [List.length_append, List.length_cons] at hlen
      omega

/-! ## G1b-INT at a nested ARL met by a forgettability outcome (the `⊥` row, the Dead-Right mode) -/

/-- Proof-only (round m382B): **G1b-INT's future retarget for a forgettability outcome** (BC
    level, stated): an ARL's future `τ_f`, forgettable at `inside = false` (so the ARL's target
    `β` is dead), its content `σw ≤ mut_loan β τ_f` at the node's index `ΑC` seeing the subject
    `a` along `π`: there is `τ''_f` with `τ_f ≤ τ''_f` at `ΑC`, forgettable wherever `τ_f` is, well
    formed, compatible, valid, and `mut_loan β τ''_f` not seeing `a` and hiding at `π`. Verdict:
    TRUE-argued (m368I's `⊥ C` witness at the first index-free node `C` of the subject's path in
    `τ_f`, `BC.g1bInt_forget_m368I`; the walk-to-path extraction, with its `res_loan` and folded-ADT
    steps, not done). -/
def Env.G1bForgetOpen_m382B (D : BC.DeclCtx) (Δ : BC.TyVarCtx) : Prop :=
  ∀ (Γ : BC.LftCtx) (ΑC Α'' : BC.LftSet) (β : Option Lifetime) (τf : BC.Ty)
    (π : List HStep_m61D) (a : Lifetime),
    τf.WellFormed D Δ → ¬ BC.LftDead Γ (some a) → BC.LftDead Γ β →
    BC.Forgettable D Δ Γ Α'' false τf →
    ∃ τf'', BC.Subtype D Δ Γ ΑC τf τf'' ∧ BC.Forgettable D Δ Γ Α'' false τf'' ∧
      τf''.WellFormed D Δ ∧ BC.Compat D τf τf'' ∧ τf''.ValidLifetimes Γ ∧
      ¬ Sees_m61D D Γ (.mutLoan (BC.LftVar.ofOpt β) τf'') π (some a) ∧
      HidAt_m61D D Γ (.mutLoan (BC.LftVar.ofOpt β) τf'') π

/-- The data of a nested ARL of an activated site's content: its stored content check at its own
    index, its future well formed and valid, its view well formed. -/
theorem Env.actArlNode_m382B {Δ : TyVarCtx} {Γ : BC.LftCtx} {Ω : Env}
    (hs : Env.RealState_m68D D Δ Γ Ω) {i : Nat} {x : String} {root Nd c : Value}
    {Q₀ : PathElems} {τt : BC.Ty} (hget : Ω.bindings[i]? = some (.named x, root))
    (hQ₀ : root.FoldedSpineAlong Q₀) (hrNd : Read root Q₀ Nd) (hNd : Value.ActSite_m363I Nd c τt)
    {RC : PathElems} {α β : Option Lifetime} {τp τc τf : BC.Ty} {w : Value}
    (hP : c.LoanSpineAlong false RC) (hrC : Read c RC (.activatedResLoan α τp τc β τf w)) :
    BC.Subtype D Δ.toBC (Env.hctx Γ Ω)
        (Value.alphaAt (Env.hctx Γ Ω) (Value.alphaAt (Env.hctx Γ Ω) ∅ root Q₀) c RC) w.toBC
        (.mutLoan (BC.LftVar.ofOpt β) τf) ∧
      τf.WellFormed D Δ.toBC ∧ τf.ValidLifetimes (Env.hctx Γ Ω) ∧
      (BC.Ty.resLoan α τp τc β τf).WellFormed D Δ.toBC := by
  obtain ⟨hnwf, halN, -, -, -, -, -, -⟩ := Env.actContentNode_m379B hs hget hQ₀ hrNd hNd hP hrC
  unfold Value.WellFormed at hnwf
  obtain ⟨-, hhdr, -, hty⟩ := hnwf
  obtain ⟨-, -, -, -, hfw, -, -⟩ := BC.Ty.WellFormed.resLoan_iff.mp hhdr
  obtain ⟨-, -, -, -, -, hfv⟩ := halN
  exact ⟨by simpa only [HasType, BC.LftVar.monadLift_eq_ofOpt] using hty, hfw, hfv, hhdr⟩

/-- The retargeted header is well formed and compatible with the old one. -/
theorem BC.resLoan_retarget_wf_m382B {Δ : BC.TyVarCtx} {α β : Option Lifetime}
    {τp τc τf τf'' : BC.Ty} (hw : (BC.Ty.resLoan α τp τc β τf).WellFormed D Δ)
    (hw'' : τf''.WellFormed D Δ) (hcomp : BC.Compat D τf τf'') :
    (BC.Ty.resLoan α τp τc β τf'').WellFormed D Δ ∧
      BC.Compat D (.resLoan α τp τc β τf) (.resLoan α τp τc β τf'') := by
  obtain ⟨hpc, hpf, hpw, hcw, -, hαc, hβc⟩ := BC.Ty.WellFormed.resLoan_iff.mp hw
  have hw' : (BC.Ty.resLoan α τp τc β τf'').WellFormed D Δ :=
    BC.Ty.WellFormed.resLoan_iff.mpr ⟨hpc, hpf.trans hcomp, hpw, hcw, hw'', hαc, hβc⟩
  exact ⟨hw', BC.Compat.ofShape hw hw' (by simp [BC.Ty.shape])⟩

/-- Round m389B: **forgettability along a loan path crossing no indirection, with its index**
    (round m382B's `Ty.LoanAtFP.forgettable_noDeref_m382B` and `Forgettable.replaceMono_m382B` in
    one): the node is forgettable at some index `Α'` (the flag kept), and every replacement of the
    node forgettable at that same `Α'` keeps the whole forgettable. -/
theorem BC.Forgettable.replaceMonoAt_m389B (hD : D.WellFormed) {Δ : BC.TyVarCtx} {Γ : BC.LftCtx} :
    ∀ {σ u : BC.Ty} {R : BC.PathElems}, BC.Ty.LoanAtFP σ R u → BC.PathElem.deref ∉ R →
      ∀ {Α : BC.LftSet} {ins : Bool}, σ.WellFormed D Δ → BC.Forgettable D Δ Γ Α ins σ →
      ∃ Α' : BC.LftSet, BC.Forgettable D Δ Γ Α' ins u ∧ ∀ w σ', BC.Ty.LoanReplaceFP σ R u w σ' →
        BC.Forgettable D Δ Γ Α' ins w → BC.Forgettable D Δ Γ Α ins σ' := by
  intro σ u R h
  induction h with
  | nil =>
      intro _ Α ins _ hF
      refine ⟨Α, hF, fun w σ' hr hw => ?_⟩
      cases hr
      exact hw
  | box _ _ => intro hd; exact absurd (List.mem_cons_self ..) hd
  | mutBorrow _ _ => intro hd; exact absurd (List.mem_cons_self ..) hd
  | @tuple τs i τ u P hget _ ih =>
      intro hd Α ins hwf hF
      have hh := hF.forgetHead hD hwf
      simp only [BC.ForgetHead] at hh
      have hmem : τ ∈ τs := List.mem_of_getElem? hget
      obtain ⟨Α', hfu, hcb⟩ := ih (fun h' => hd (List.mem_cons_of_mem _ h'))
        (BC.Ty.WellFormed.tuple_iff.mp hwf _ hmem) (hh _ hmem)
      refine ⟨Α', hfu, fun w σ' hr hw => ?_⟩
      cases hr with
      | @tuple _ _ τ₂ τ' _ _ _ hget' hr' =>
          rw [hget] at hget'
          cases hget'
          refine .tuple rfl fun j hj => ?_
          have hj' : j < τs.length := by simpa using hj
          by_cases hji : j = i
          · subst hji
            simp only [List.getElem_set_self]
            exact hcb w τ' hr' hw
          · simp only [List.getElem_set_ne (Ne.symm hji)]
            exact hh _ (List.getElem_mem hj')
  | @cons T n τs υs k υ u P hget _ ih =>
      intro hd Α ins hwf hF
      have hh := hF.forgetHead hD hwf
      simp only [BC.ForgetHead] at hh
      obtain ⟨-, ⟨T_d, hT, hlenτ, hn, hlenυ, -⟩, hυwf⟩ := BC.Ty.WellFormed.cons_iff.mp hwf
      have hmem : υ ∈ υs := List.mem_of_getElem? hget
      obtain ⟨Α', hfu, hcb⟩ := ih (fun h' => hd (List.mem_cons_of_mem _ h')) (hυwf _ hmem)
        (hh _ hmem)
      refine ⟨Α', hfu, fun w σ' hr hw => ?_⟩
      cases hr with
      | @cons _ _ _ _ _ υ₂ υ' _ _ _ hget' hr' =>
          rw [hget] at hget'
          cases hget'
          refine .cons rfl hT hlenτ hn (by simpa [BC.TypeDecl.length_fieldTypes] using hlenυ.symm)
            fun j hj => ?_
          have hj' : j < υs.length := by simpa using hj
          by_cases hjk : j = k
          · subst hjk
            simp only [List.getElem_set_self]
            exact hcb w υ' hr' hw
          · simp only [List.getElem_set_ne (Ne.symm hjk)]
            exact hh _ (List.getElem_mem hj')
  | @mutLoan α τ u P _ ih =>
      intro hd Α ins hwf hF
      have hh := hF.forgetHead hD hwf
      simp only [BC.ForgetHead] at hh
      have hc := BC.Ty.WellFormed.mutLoan_iff.mp hwf
      obtain ⟨Α', hfu, hcb⟩ := ih (fun h' => hd (List.mem_cons_of_mem _ h')) hc.1 hh.2.1
      refine ⟨Α', hfu, fun w σ' hr hw => ?_⟩
      cases hr with
      | @mutLoan _ _ τ' _ _ _ hr' =>
          exact .mutLoan (β := BC.LftVar.toFree? α) (τ := τ')
            (by simp only [BC.LftVar.monadLift_eq_ofOpt, BC.LftVar.ofOpt_toFree?_of_closed hc.2])
            (hcb w τ' hr' hw) hh.1
  | @shrLoan α τ u P _ ih =>
      intro hd Α ins hwf hF
      have hh := hF.forgetHead hD hwf
      simp only [BC.ForgetHead] at hh
      have hc := BC.Ty.WellFormed.shrLoan_iff.mp hwf
      obtain ⟨Α', hfu, hcb⟩ := ih (fun h' => hd (List.mem_cons_of_mem _ h')) hc.1 hh.2.1
      refine ⟨Α', hfu, fun w σ' hr hw => ?_⟩
      cases hr with
      | @shrLoan _ _ τ' _ _ _ hr' =>
          exact .shrLoan (β := BC.LftVar.toFree? α) (τ := τ')
            (by simp only [BC.LftVar.monadLift_eq_ofOpt, BC.LftVar.ofOpt_toFree?_of_closed hc.2])
            (by
              have e : Α ∪ {BC.LftVar.toFree? α} = insert (BC.LftVar.toFree? α) Α := by
                ext x; simp [or_comm]
              rw [e]; exact hcb w τ' hr' hw) hh.1
  | @ite0 s τ₀ τ₁ u P _ ih =>
      intro hd Α ins hwf hF
      have hh := hF.forgetHead hD hwf
      simp only [BC.ForgetHead] at hh
      obtain ⟨Α', hfu, hcb⟩ := ih (fun h' => hd (List.mem_cons_of_mem _ h'))
        (BC.Ty.WellFormed.ifThenElse_iff.mp hwf).2.1 hh.1
      refine ⟨Α', hfu, fun w σ' hr hw => ?_⟩
      cases hr with
      | @ite0 _ _ τ₀' _ _ _ _ hr' => exact .ifThenElse rfl (hcb w τ₀' hr' hw) hh.2
  | @ite1 s τ₀ τ₁ u P _ ih =>
      intro hd Α ins hwf hF
      have hh := hF.forgetHead hD hwf
      simp only [BC.ForgetHead] at hh
      obtain ⟨Α', hfu, hcb⟩ := ih (fun h' => hd (List.mem_cons_of_mem _ h'))
        (BC.Ty.WellFormed.ifThenElse_iff.mp hwf).2.2 hh.2
      refine ⟨Α', hfu, fun w σ' hr hw => ?_⟩
      cases hr with
      | @ite1 _ _ _ τ₁' _ _ _ hr' => exact .ifThenElse rfl hh.1 (hcb w τ₁' hr' hw)
  | @variants T τs V n υs k υ u P hl hget _ ih =>
      intro hd Α ins hwf hF
      have hh := hF.forgetHead hD hwf
      simp only [BC.ForgetHead] at hh
      have hkl := List.getElem?_eq_some_iff.mp hget
      have hwk := (BC.Ty.WellFormed.variants_inv hwf).2 _ _ hl _ hkl.1
      rw [hkl.2] at hwk
      obtain ⟨Α', hfu, hcb⟩ := ih
        (fun h' => hd (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ h'))) hwk
        (hh _ (BC.Variants.lookup_mem hl) _ (List.mem_of_getElem? hget))
      refine ⟨Α', hfu, fun w σ' hr hw => ?_⟩
      cases hr with
      | variants hl₀ hk₀ hr' =>
          rw [hl] at hl₀
          cases hl₀
          rw [hget] at hk₀
          cases hk₀
          exact BC.Forgettable.variants_setField_m639 hD hwf hl hF (hcb w _ hr' hw)

/-- Round m389B: **a reserved-loan type keeps its forgettability at one index and flag when its
    future does** (round m382B's `Forgettable.resLoanF_m382B` at a single index). -/
theorem BC.Forgettable.resLoanFAt_m389B (hD : D.WellFormed) {Δ : BC.TyVarCtx} {Γ : BC.LftCtx}
    {α β : Option Lifetime} {τp τc τf τf'' : BC.Ty} {Α : BC.LftSet} {ins : Bool}
    (hw : (BC.Ty.resLoan α τp τc β τf).WellFormed D Δ)
    (hfg : BC.Forgettable D Δ Γ Α ins τf → BC.Forgettable D Δ Γ Α ins τf'')
    (h : BC.Forgettable D Δ Γ Α ins (.resLoan α τp τc β τf)) :
    BC.Forgettable D Δ Γ Α ins (.resLoan α τp τc β τf'') := by
  have hh := h.forgetHead hD hw
  simp only [BC.ForgetHead, BC.LftVar.toFree?_bind_free] at hh
  obtain ⟨⟨hsub, hfc⟩, hside, hff, -⟩ := hh
  exact .resLoan rfl (.mutBorrow rfl hsub hfc) (.mutLoan rfl (hfg hff) hside)

/-- **The `⊥` row's ARL stop, by G1b-INT** (proved from `Env.G1bForgetOpen_m382B`, the cover of
    shorter activated drops and the fold drops through activated content): at a `⊥` state of the
    descent at an activated site (node `N`, forgettable at `false`), the first stop below `N` an
    ARL `C` (no indirection crossed, so `C`'s target is dead and its future forgettable at
    `false`): S1;S2 at `C` (`Env.actArlS1S2_m382B`), the outer content re-checked by the
    descent's rebuild at `N` fed `N`'s view with `C`'s header retargeted (still forgettable at
    `false`: `BC.Forgettable.replaceMono_m382B`, `BC.Forgettable.resLoanF_m382B`). -/
theorem Env.actBotStopArl_m382B {b : Bool} {Δ : TyVarCtx} {Γ : BC.LftCtx} {Ω : Env}
    (hs : Env.RealState_m68D D Δ Γ Ω) {i : Nat} {x : String} {root Nd c : Value}
    {Q₀ : PathElems} {τt : BC.Ty} (hcur : i < Ω.curFrame.bindings.length)
    (hget : Ω.bindings[i]? = some (.named x, root)) (hQ₀ : root.FoldedSpineAlong Q₀)
    (hrNd : Read root Q₀ Nd) (hNd : Value.ActSite_m363I Nd c τt)
    {P : PathElems} {a : Lifetime} {u : Value} {m : Nat}
    (hG : Env.G1bForgetOpen_m382B D Δ.toBC) (ih : Env.ActDropIH_m382B D Δ Γ m)
    (hfoldIn : Value.FoldDropA_m363I D Δ (Env.hctx Γ Ω) (Env.hctx Γ Ω) root P u a →
      Env.StepLtA_m375B Env.foldedCnt_m81D Env.visShr_m81D D Δ Γ Ω)
    (ha : a ∈ Ω.hidden) (hspP : root.FoldedSpineAlong P) (hun : u.LandNode_m62D a)
    (hm : ∀ R', P = Q₀ ++ .loan :: R' → R'.length ≤ m)
    {R : PathElems} {R' : BC.PathElems} {N : Value} {Rrest : PathElems} {π : List HStep_m61D}
    {τ_b : BC.Ty} {Αn : BC.LftSet} {Γw : BC.LftCtx}
    (hst : Env.DescStateG_m379B b false D Δ Γ Ω i (Env.actDSite_m379B hs hcur hget hQ₀ hrNd hNd)
      P a u R R' N Rrest π (.bot τ_b) Αn Γw)
    {R₂ Rrest₂ : PathElems} {P₂ : BC.PathElems} {π₂ : List HStep_m61D}
    {α β : Option Lifetime} {τp τc τf : BC.Ty} {w : Value}
    (hRr : Rrest = R₂ ++ Rrest₂) (hs₂ : N.SLPathFP R₂ P₂)
    (hrC : Read N R₂ (.activatedResLoan α τp τc β τf w)) (hd : BC.PathElem.deref ∉ P₂)
    (hspC : SpineToA_m363I (.activatedResLoan α τp τc β τf w) Rrest₂ π₂ u) :
    Env.StepLtA_m375B Env.foldedCnt_m81D Env.visShr_m81D D Δ Γ Ω := by
  have hD : D.WellFormed := hs.1.declsWf
  set Γh := Env.hctx Γ Ω
  obtain ⟨hpath, hread, hP, -, hsub, hreb, -, -, -, -, -, -⟩ := hst
  have hpath' : c.SLPathB_m82A b R R' := hpath
  cases hspC with
  | nil => exact hun.elim
  | @arl _ _ _ _ _ _ _ Rw _ hspw =>
  have hsC : c.SLPathB_m82A b (R ++ R₂) (R' ++ P₂) := hpath'.append_m73D hread hs₂
  have hrCf : Read c (R ++ R₂) (.activatedResLoan α τp τc β τf w) := hread.append hrC
  have hPeq : P = (Q₀ ++ .loan :: (R ++ R₂)) ++ .loan :: Rw := by
    rw [hP, hRr]
    simp [Env.actDSite_m379B]
  have hlen : Rw.length < m := by
    have h1 := hm (R ++ R₂ ++ .loan :: Rw) (by rw [hPeq]; simp)
    simp only [List.length_append, List.length_cons] at h1
    omega
  obtain ⟨-, hfw, -, hwC⟩ := Env.actArlNode_m382B hs hget hQ₀ hrNd hNd hsC.loanSpine hrCf
  have hLN := hpath'.read_toBC hread
  have hwN : N.toBC.WellFormed D Δ.toBC := hLN.wellFormed
    (Env.actDSite_m379B hs hcur hget hQ₀ hrNd hNd).hfwf
  obtain ⟨hfN, hcA, hAwf⟩ := BC.SubtypeTF.bot_premises hD hwN hsub
  have hLC := hs₂.read_toBC hrC
  obtain ⟨Α'', hfC, hcb⟩ := BC.Forgettable.replaceMonoAt_m389B hD hLC hd hwN hfN
  have hwC' : (Value.activatedResLoan α τp τc β τf w).toBC.WellFormed D Δ.toBC :=
    hLC.wellFormed hwN
  have hh := hfC.forgetHead hD hwC'
  simp only [Value.toBC, BC.ForgetHead, BC.LftVar.toFree?_bind_free] at hh
  obtain ⟨-, hside, hff, -⟩ := hh
  have hβd : BC.LftDead Γh β := by
    rcases hside with h | h
    · cases h
    · exact h
  refine Env.actArlS1S2_m382B hs hcur hget hQ₀ hrNd hNd ih hfoldIn ha hspP hun hsC.loanSpine hrCf
    hspw hPeq hlen fun hsew => ?_
  obtain ⟨τf'', h_a, hfg, hw'', hcomp'', hv'', hns'', hhid''⟩ :=
    hG Γh _ Α'' β τf π₂ a hfw (fun hdd => not_dead_hidden_m74D ha hdd) hβd hff
  obtain ⟨hwC'', hcC⟩ := BC.resLoan_retarget_wf_m382B hwC hw'' hcomp''
  refine ⟨τf'', h_a, hw'', hcomp'', hv'', hns'', hhid'', fun c' hwP => ?_⟩
  have hrep := hsC.write_toBC hrCf hwP
  obtain ⟨N', hrN', hrf'⟩ := BC.Ty.LoanReplaceB_m82A.split_m69D hLN hLC hrep
  have hfN' : BC.Forgettable D Δ.toBC Γh Αn false N' :=
    hcb _ _ hrN' (by
      simp only [Value.toBC] at hfC ⊢
      exact BC.Forgettable.resLoanFAt_m389B hD hwC (fun _ => hfg) hfC)
  obtain ⟨-, hcN'⟩ := BC.Ty.LoanReplaceFP.wf_m348A hrN' hwN
    (by simpa only [Value.toBC] using hwC'') (by simpa only [Value.toBC] using hcC)
  have hsub' : BC.SubtypeTF D Δ.toBC Γh Αn N' (.bot τ_b) :=
    .bot rfl rfl hfN' (hcA.trans hcN') hAwf
  exact (hreb N' c'.toBC hrf' hsub').toSubtype

/-- **The Dead-Right mode meeting an ARL, by G1b-INT** (proved from `Env.G1bForgetOpen_m382B`, the
    cover of shorter activated drops and the fold drops through activated content): the mode's
    node `V = ARL(…)` is forgettable at `false` (its target dead, its future forgettable at
    `false`); S1;S2 at `V`, the outer content re-checked by the mode's rebuild (the retargeted
    header is forgettable, well formed and of the same shape). -/
theorem Env.actDrArl_m382B {b : Bool} {Δ : TyVarCtx} {Γ : BC.LftCtx} {Ω : Env}
    (hs : Env.RealState_m68D D Δ Γ Ω) {i : Nat} {x : String} {root Nd c : Value}
    {Q₀ : PathElems} {τt : BC.Ty} (hcur : i < Ω.curFrame.bindings.length)
    (hget : Ω.bindings[i]? = some (.named x, root)) (hQ₀ : root.FoldedSpineAlong Q₀)
    (hrNd : Read root Q₀ Nd) (hNd : Value.ActSite_m363I Nd c τt)
    {P : PathElems} {a : Lifetime} {u : Value} {m : Nat}
    (hG : Env.G1bForgetOpen_m382B D Δ.toBC) (ih : Env.ActDropIH_m382B D Δ Γ m)
    (hfoldIn : Value.FoldDropA_m363I D Δ (Env.hctx Γ Ω) (Env.hctx Γ Ω) root P u a →
      Env.StepLtA_m375B Env.foldedCnt_m81D Env.visShr_m81D D Δ Γ Ω)
    (ha : a ∈ Ω.hidden) (hspP : root.FoldedSpineAlong P) (hun : u.LandNode_m62D a)
    (hm : ∀ R', P = Q₀ ++ .loan :: R' → R'.length ≤ m) :
    Env.ActDrArlOpen_m382B D Δ Γ Ω i (Env.actDSite_m379B hs hcur hget hQ₀ hrNd hNd) P u b := by
  intro t V R R' Α' Rrest π hV hsp hP hmode
  obtain ⟨α, τp, τc, β, τf, w, rfl⟩ := hV
  have hD : D.WellFormed := hs.1.declsWf
  set Γh := Env.hctx Γ Ω
  have hwV := hmode.wf
  obtain ⟨hpath, hread, -, hfV, -, hreb⟩ := hmode
  have hpath' : c.SLPathB_m82A b R R' := hpath
  cases hsp with
  | nil => exact hun.elim
  | @arl _ _ _ _ _ _ _ Rw _ hspw =>
  have hPeq : P = (Q₀ ++ .loan :: R) ++ .loan :: Rw := by
    rw [hP]
    simp [Env.actDSite_m379B]
  have hlen : Rw.length < m := by
    have h1 := hm (R ++ .loan :: Rw) (by rw [hPeq]; simp)
    simp only [List.length_append, List.length_cons] at h1
    omega
  obtain ⟨-, hfw, -, hwC⟩ := Env.actArlNode_m382B hs hget hQ₀ hrNd hNd hpath'.loanSpine hread
  have hh := hfV.forgetHead hD hwV
  simp only [Value.toBC, BC.ForgetHead, BC.LftVar.toFree?_bind_free] at hh
  obtain ⟨-, hside, hff, -⟩ := hh
  have hβd : BC.LftDead Γh β := by
    rcases hside with h | h
    · cases h
    · exact h
  refine Env.actArlS1S2_m382B hs hcur hget hQ₀ hrNd hNd ih hfoldIn ha hspP hun hpath'.loanSpine
    hread hspw hPeq hlen fun hsew => ?_
  obtain ⟨τf'', h_a, hfg, hw'', hcomp'', hv'', hns'', hhid''⟩ :=
    hG Γh _ Α' β τf π a hfw (fun hdd => not_dead_hidden_m74D ha hdd) hβd hff
  obtain ⟨hwC'', -⟩ := BC.resLoan_retarget_wf_m382B hwC hw'' hcomp''
  refine ⟨τf'', h_a, hw'', hcomp'', hv'', hns'', hhid'', fun c' hwP => ?_⟩
  have hrep := hpath'.write_toBC hread hwP
  have hfV'' := BC.Forgettable.resLoanFAt_m389B hD hwC (fun _ => hfg)
    (by simpa only [Value.toBC] using hfV)
  exact (hreb _ _ hrep (by simpa only [Value.toBC] using hfV'')
    (by simpa only [Value.toBC] using hwC'') (by simp [Value.toBC, BC.Ty.shape])).toSubtype

/-! ## The cover with G1b-INT at every nested ARL discharged -/

/-- Proof-only (round m382B): **the `⊥` row's open stops, the ARL stop removed** (it is
    `Env.actBotStopArl_m382B`): a folded ADT or a live reservation. -/
def Env.ActBotStopOpenR_m382B (D : BC.DeclCtx) (Δ : TyVarCtx) (Γ : BC.LftCtx) (Ω : Env) (i : Nat)
    (S : Env.DSite_m379B D Δ Ω i) (P : PathElems) (a : Lifetime) (u : Value) (b : Bool := false) : Prop :=
  ∀ (R : PathElems) (R' : BC.PathElems) (N : Value) (Rrest : PathElems)
    (π : List HStep_m61D) (τ_b : BC.Ty) (Αn : BC.LftSet) (Γw : BC.LftCtx),
    Env.DescStateG_m379B b false D Δ Γ Ω i S P a u R R' N Rrest π (.bot τ_b) Αn Γw →
    ¬ N.HoldsLiveRes → BC.Forgettable D Δ.toBC (Env.hctx Γ Ω) Αn false N.toBC →
    ∀ (R₂ Rrest₂ : PathElems) (P₂ : BC.PathElems) (C : Value) (π₂ : List HStep_m61D),
      Rrest = R₂ ++ Rrest₂ → N.SLPathFP R₂ P₂ → Read N R₂ C → BC.PathElem.deref ∉ P₂ →
      SpineToA_m363I C Rrest₂ π₂ u →
      ((∃ (T : String) (n : Nat) (hd : Option AdtHeader) (τs : List BC.Ty) (vs : List Value)
          (ηs : List Lifetime) (φ : Bool), C = .adt T n false hd τs vs ηs none φ) ∨
        C.IsLiveRes) →
      Env.StepLtA_m375B Env.foldedCnt_m81D Env.visShr_m81D D Δ Γ Ω

/-- Proof-only (round m382B): **the open shapes at an activated site, G1b-INT at every nested
    ARL removed**: the `⊥` row's folded-ADT and live-reservation stops, a nested fold (G1a), a
    live reservation in content, and the open rules of `Env.ActNodeOpenR_m382B`. -/
def Env.ActShapesR2_m382B (D : BC.DeclCtx) (Δ : TyVarCtx) (Γ : BC.LftCtx) (Ω : Env) (i : Nat)
    (S : Env.DSite_m379B D Δ Ω i) (P : PathElems) (a : Lifetime) (u : Value) : Prop :=
  Env.ActBotStopOpenR_m382B D Δ Γ Ω i S P a u ∧
    (∀ (R : PathElems) (R' : BC.PathElems) (M : Value) (Rrest : PathElems)
      (π : List HStep_m61D) (t : BC.Ty) (Αn : BC.LftSet) (Γw : BC.LftCtx),
      Env.DescIHLtG_m379B false false
        (Env.StepLtA_m375B Env.foldedCnt_m81D Env.visShr_m81D D Δ Γ Ω) D Δ Γ Ω i S P a u Rrest →
      Env.DescStateG_m379B false false D Δ Γ Ω i S P a u R R' M Rrest π t Αn Γw →
      (∃ (T : String) (n : Nat) (hd : Option AdtHeader) (τs : List BC.Ty) (vs : List Value)
        (ηs : List Lifetime) (φ : Bool), M = .adt T n false hd τs vs ηs none φ) →
      Env.StepLtA_m375B Env.foldedCnt_m81D Env.visShr_m81D D Δ Γ Ω) ∧
    (∀ (R : PathElems) (R' : BC.PathElems) (M : Value) (Rrest : PathElems)
      (π : List HStep_m61D) (t : BC.Ty) (Αn : BC.LftSet) (Γw : BC.LftCtx),
      Env.DescIHLtG_m379B false false
        (Env.StepLtA_m375B Env.foldedCnt_m81D Env.visShr_m81D D Δ Γ Ω) D Δ Γ Ω i S P a u Rrest →
      Env.DescStateG_m379B false false D Δ Γ Ω i S P a u R R' M Rrest π t Αn Γw →
      M.HoldsLiveRes → Env.StepLtA_m375B Env.foldedCnt_m81D Env.visShr_m81D D Δ Γ Ω) ∧
    Env.ActNodeOpenR_m382B (Env.StepLtA_m375B Env.foldedCnt_m81D Env.visShr_m81D D Δ Γ Ω) D Δ Γ Ω
      i S P a u

/-- **Every activated drop is covered, G1b-INT at every nested ARL discharged** (proved from the
    two BC-level G1b-INT residues `hF`, `hG`, the fold drops through activated content `hfoldIn`,
    and `Env.ActShapesR2_m382B` given the cover of shorter drops): the ARL stop of the `⊥` row is
    `Env.actBotStopArl_m382B`, the Dead-Right mode at an ARL `Env.actDrArl_m382B`, the ARL
    congruence `Env.actNodeCongL_m382B`. -/
theorem Env.actDropAll2_m382B {Δ : TyVarCtx} {Γ : BC.LftCtx}
    (hF : Env.G1bFutureOpen_m382B D Δ.toBC) (hG : Env.G1bForgetOpen_m382B D Δ.toBC)
    (hfoldIn : ∀ (Ω : Env), Env.RealState_m68D D Δ Γ Ω →
      ∀ (i : Nat) (x : String) (root : Value) (P : PathElems) (a : Lifetime) (u : Value),
        i < Ω.curFrame.bindings.length → Ω.bindings[i]? = some (.named x, root) →
        a ∈ Ω.hidden → root.FoldedSpineAlong P → root.InArlArbContent P → u.LandNode_m62D a →
        Value.FoldDropA_m363I D Δ (Env.hctx Γ Ω) (Env.hctx Γ Ω) root P u a →
        Env.StepLtA_m375B Env.foldedCnt_m81D Env.visShr_m81D D Δ Γ Ω)
    (hR : ∀ (m : Nat), Env.ActDropIH_m382B D Δ Γ m →
      ∀ (Ω : Env) (hs : Env.RealState_m68D D Δ Γ Ω) (i : Nat) (x : String) (root : Value)
        (hb : Ω.bindings[i]? = some (.named x, root)) (hi : i < Ω.curFrame.bindings.length)
        (Q₀ R' : PathElems) (a : Lifetime) (u : Value),
        a ∈ Ω.hidden → root.FoldedSpineAlong (Q₀ ++ .loan :: R') → u.LandNode_m62D a →
        R'.length ≤ m →
        ∀ (N c : Value) (τt : BC.Ty) (hQ₀ : root.FoldedSpineAlong Q₀)
          (hrN : Read root Q₀ N) (hN : Value.ActSite_m363I N c τt),
          Env.ActShapesR2_m382B D Δ Γ Ω i (Env.actDSite_m379B hs hi hb hQ₀ hrN hN)
            (Q₀ ++ .loan :: R') a u) :
    ∀ m, Env.ActDropIH_m382B D Δ Γ m := by
  refine Env.actDropAll_m382B hF hfoldIn fun m ih Ω hs i x root hb hi Q₀ R' a u ha hsp hun hle N c τt
    hQ₀ hrN hN => ?_
  obtain ⟨hbs, hfold, hres, hnode⟩ := hR m ih Ω hs i x root hb hi Q₀ R' a u ha hsp hun hle
    N c τt hQ₀ hrN hN
  have hfin : Value.InArlArbContent root (Q₀ ++ .loan :: R') :=
    ⟨Q₀, R', N, rfl, hrN, by
      rcases hN with ⟨α₁, τp₁, τc₁, β₁, τf₁, rfl, -⟩ | ⟨α₁, τp₁, β₁, τf₁, rfl, -⟩
      · exact .inr ⟨α₁, τp₁, τc₁, β₁, τf₁, c, rfl⟩
      · exact .inl ⟨α₁, τp₁, β₁, τf₁, c, rfl⟩⟩
  have hfo := hfoldIn Ω hs i x root _ a u hi hb ha hsp hfin hun
  have hm : ∀ R₂, Q₀ ++ .loan :: R' = Q₀ ++ .loan :: R₂ → R₂.length ≤ m := fun R₂ hR₂ => by
    have h := List.append_cancel_left hR₂
    simp only [List.cons.injEq, true_and] at h
    rw [← h]
    exact hle
  refine ⟨fun R R'' Nn Rrest π τ_b Αn Γw hst hnr hf R₂ Rrest₂ P₂ C π₂ hRr hs₂ hrC hd hspC
      hkind => ?_, Env.actDrArl_m382B hs hi hb hQ₀ hrN hN hG ih hfo ha hsp hun hm, hfold, hres,
    hnode⟩
  rcases hkind with ⟨α, τp, τc, β, τf, w, rfl⟩ | hk
  · exact Env.actBotStopArl_m382B hs hi hb hQ₀ hrN hN hG ih hfo ha hsp hun hm hst hRr hs₂ hrC hd hspC
  · exact hbs R R'' Nn Rrest π τ_b Αn Γw hst hnr hf R₂ Rrest₂ P₂ C π₂ hRr hs₂ hrC hd hspC hk

/-- **The call-time pass with V1's target, G1b-INT at every nested ARL discharged** (proved from
    `hF`, `hG`, `hAF`, `hR` only; `Env.callRealizeA2_m382B` over `Env.actDropAll2_m382B`). -/
theorem Env.callRealizeA3_m382B {Δ : TyVarCtx} {Γ : BC.LftCtx} {Ω₀ : Env}
    (hF : Env.G1bFutureOpen_m382B D Δ.toBC) (hG : Env.G1bForgetOpen_m382B D Δ.toBC)
    (hAF : ∀ (Ω : Env), Env.RealState_m68D D Δ Γ Ω →
      ∀ (i : Nat) (x : String) (root : Value) (P : PathElems) (a : Lifetime) (u : Value),
        i < Ω.curFrame.bindings.length → Ω.bindings[i]? = some (.named x, root) →
        a ∈ Ω.hidden → root.FoldedSpineAlong P → root.InArlArbContent P → u.LandNode_m62D a →
        Value.FoldDropA_m363I D Δ (Env.hctx Γ Ω) (Env.hctx Γ Ω) root P u a →
        Env.StepLtA_m375B Env.foldedCnt_m81D Env.visShr_m81D D Δ Γ Ω)
    (hR : ∀ (m : Nat), Env.ActDropIH_m382B D Δ Γ m →
      ∀ (Ω : Env) (hs : Env.RealState_m68D D Δ Γ Ω) (i : Nat) (x : String) (root : Value)
        (hb : Ω.bindings[i]? = some (.named x, root)) (hi : i < Ω.curFrame.bindings.length)
        (Q₀ R' : PathElems) (a : Lifetime) (u : Value),
        a ∈ Ω.hidden → root.FoldedSpineAlong (Q₀ ++ .loan :: R') → u.LandNode_m62D a →
        R'.length ≤ m →
        ∀ (N c : Value) (τt : BC.Ty) (hQ₀ : root.FoldedSpineAlong Q₀)
          (hrN : Read root Q₀ N) (hN : Value.ActSite_m363I N c τt),
          Env.ActShapesR2_m382B D Δ Γ Ω i (Env.actDSite_m379B hs hi hb hQ₀ hrN hN)
            (Q₀ ++ .loan :: R') a u)
    (hinv : Env.SimInvariantEC_m68D D Δ Γ [] Ω₀) :
    ∃ Ω', Reorg D Δ Γ Ω₀ Γ Ω' ∧ Env.SimInvariantEC_m68D D Δ Γ [] Ω' ∧ Env.RealRel_m68D Ω₀ Ω' ∧
      (Env.HiddenRealized_m65D D Ω' ∧ Env.PromiseRealized_m65D D Ω' ∧
        Env.NoHidDropCurA_m363I D Δ Γ Ω') ∧
        (Env.VarBack_m119D Ω₀ Ω' ∧
          (Env.FoldedFieldsAtEmpty D Δ Γ [] Ω₀ → Env.FoldedFieldsAtEmpty D Δ Γ [] Ω')) := by
  have hall := Env.actDropAll2_m382B hF hG hAF hR
  refine Env.callRealizeAtIA_m382B
    (fun Ω => Env.VarBack_m119D Ω₀ Ω ∧
      (Env.FoldedFieldsAtEmpty D Δ Γ [] Ω₀ → Env.FoldedFieldsAtEmpty D Δ Γ [] Ω))
    Env.realStepKeeps_m76D_m119D Env.passSide_step_m493B ⟨Env.VarBack_m119D.refl Ω₀, id⟩
    (fun _ hinvΩ _ _ =>
      (((Env.FoldOpenNA_m121D.of_realState_m126D hinvΩ.realState_m68D).toM116C
        Value.actLiftContentKept_m126D hinvΩ.realState_m68D).toM113C_m116C hinvΩ.realState_m68D
        (BC.forgetReplayStruct_m117C hinvΩ.realState_m68D.1.declsWf)
        (BC.coreReplayWF_m117C hinvΩ.realState_m68D.1.declsWf)).toAt_m113C hinvΩ.realState_m68D)
    (fun Ω hinvΩ _ _ => hAF Ω hinvΩ.realState_m68D) (fun Ω hinvΩ _ _ => ?_) hinv
  intro i x root P a u hi hb ha hsp hun hdrop
  obtain ⟨Q₀, R', rfl, hd⟩ := hdrop.toAt_m382B
  exact hall (R'.length + 1) Ω hinvΩ.realState_m68D i x root Q₀ R' a u hi hb ha hsp hun
    (Nat.lt_succ_self _) hd

/-! ## G1b-INT at a nested ARL met by the focused activation (Subtype-ReservedLoan-Left) -/

/-- Proof-only (round m382B): **G1b-INT's future retarget at the focused activation** (BC level,
    stated): the activation's judgement `mut_loan β τ_f ≤ t` (index `Αn`), the content `σw` of the
    ARL checked at `ΑC` against `mut_loan β τ_f` and seeing `a` along `π`, the target `t` not
    seeing it: some `τ''_f` with `τ_f ≤ τ''_f` at `ΑC`, `mut_loan β τ''_f ≤ t` (trans-free, `Αn`),
    well formed, compatible, valid, `mut_loan β τ''_f` not seeing `a` and hiding at `π`. Verdict:
    TRUE-argued (as `Env.G1bFutureOpen_m382B`: the descent of `mut_loan β τ_f ≤ t`, through its
    loan, along the subject's path). -/
def Env.G1bLeftOpen_m382B (D : BC.DeclCtx) (Δ : BC.TyVarCtx) : Prop :=
  ∀ (Γ : BC.LftCtx) (ΑC Αn : BC.LftSet) (β : Option Lifetime) (τf σw t : BC.Ty)
    (π : List HStep_m61D) (a : Lifetime),
    σw.WellFormed D Δ → τf.WellFormed D Δ → t.WellFormed D Δ → t.ValidLifetimes Γ →
    BC.Subtype D Δ Γ ΑC σw (.mutLoan (BC.LftVar.ofOpt β) τf) →
    Env.LeftRootL_m389B D Δ Γ Αn β τf t →
    Sees_m61D D Γ σw π (some a) → ¬ Sees_m61D D Γ t π (some a) →
    ∃ τf'', BC.Subtype D Δ Γ ΑC τf τf'' ∧
      BC.SubtypeTF D Δ Γ Αn (.mutLoan (BC.LftVar.ofOpt β) τf'') t ∧
      τf''.WellFormed D Δ ∧ BC.Compat D τf τf'' ∧ τf''.ValidLifetimes Γ ∧
      ¬ Sees_m61D D Γ (.mutLoan (BC.LftVar.ofOpt β) τf'') π (some a) ∧
      HidAt_m61D D Γ (.mutLoan (BC.LftVar.ofOpt β) τf'') π

/-- **G1b-INT at a nested ARL related by Subtype-ReservedLoan-Left** (proved from
    `Env.G1bLeftOpen_m382B`, the cover of shorter activated drops and the fold drops through
    activated content): S1;S2 at `M`, the outer content re-checked by the descent's rebuild
    through Subtype-ReservedLoan-Left at the retargeted future (same intermediate `e`). -/
theorem Env.actNodeLeftL_m382B {b : Bool} {Δ : TyVarCtx} {Γ : BC.LftCtx} {Ω : Env}
    (hs : Env.RealState_m68D D Δ Γ Ω) {i : Nat} {x : String} {root Nd c : Value}
    {Q₀ : PathElems} {τt : BC.Ty} (hcur : i < Ω.curFrame.bindings.length)
    (hget : Ω.bindings[i]? = some (.named x, root)) (hQ₀ : root.FoldedSpineAlong Q₀)
    (hrNd : Read root Q₀ Nd) (hNd : Value.ActSite_m363I Nd c τt)
    {P : PathElems} {a : Lifetime} {u : Value} {m : Nat}
    (hL : Env.G1bLeftOpen_m382B D Δ.toBC) (ih : Env.ActDropIH_m382B D Δ Γ m)
    (hfoldIn : Value.FoldDropA_m363I D Δ (Env.hctx Γ Ω) (Env.hctx Γ Ω) root P u a →
      Env.StepLtA_m375B Env.foldedCnt_m81D Env.visShr_m81D D Δ Γ Ω)
    (ha : a ∈ Ω.hidden) (hspP : root.FoldedSpineAlong P) (hun : u.LandNode_m62D a)
    (hm : ∀ R', P = Q₀ ++ .loan :: R' → R'.length ≤ m)
    {R : PathElems} {R' : BC.PathElems} {Rrest : PathElems} {π : List HStep_m61D} {t : BC.Ty}
    {Αn : BC.LftSet} {Γw : BC.LftCtx} {α β : Option Lifetime} {τp τc τf : BC.Ty} {w : Value}
    {e : BC.Ty}
    (hst : Env.DescStateG_m379B b false D Δ Γ Ω i (Env.actDSite_m379B hs hcur hget hQ₀ hrNd hNd)
      P a u R R' (.activatedResLoan α τp τc β τf w) Rrest π t Αn Γw)
    (hpc : BC.Compat D τp τc) (hcf : BC.Compat D τc τf)
    (hce : BC.Subtype D Δ.toBC (Env.hctx Γ Ω) (BC.LftSet.filterLe (Env.hctx Γ Ω) α Αn) τc e)
    (hce' : BC.Compat D τc e)
    (hF : BC.Forgettable D Δ.toBC (Env.hctx Γ Ω) ∅ false (.mutBorrow none τp e))
    (hroot : Env.LeftRootL_m389B D Δ.toBC (Env.hctx Γ Ω) Αn β τf t)
    (hwp : τp.WellFormed D Δ.toBC) :
    Env.StepLtA_m375B Env.foldedCnt_m81D Env.visShr_m81D D Δ Γ Ω := by
  set Γh := Env.hctx Γ Ω
  obtain ⟨hpath, hread, hP, hsp, -, hreb, htw, htv, hle, -, hns, -⟩ := hst
  have hpath' : c.SLPathB_m82A b R R' := hpath
  cases hsp with
  | nil => exact hun.elim
  | @arl _ _ _ _ _ _ _ Rw _ hspw =>
  have hPeq : P = (Q₀ ++ .loan :: R) ++ .loan :: Rw := by
    rw [hP]
    simp [Env.actDSite_m379B]
  have hlen : Rw.length < m := by
    have h1 := hm (R ++ .loan :: Rw) (by rw [hPeq]; simp)
    simp only [List.length_append, List.length_cons] at h1
    omega
  obtain ⟨hty', hfw, -, -⟩ := Env.actArlNode_m382B hs hget hQ₀ hrNd hNd hpath'.loanSpine hread
  obtain ⟨hnwf, -, -, -, -, -, -, -⟩ :=
    Env.actContentNode_m379B hs hget hQ₀ hrNd hNd hpath'.loanSpine hread
  unfold Value.WellFormed at hnwf
  obtain ⟨-, -, hwfw, -⟩ := hnwf
  refine Env.actArlS1S2_m382B hs hcur hget hQ₀ hrNd hNd ih hfoldIn ha hspP hun hpath'.loanSpine
    hread hspw hPeq hlen fun hsew => ?_
  obtain ⟨τf'', h_a, h_b, hw'', hcomp'', hv'', hns'', hhid''⟩ :=
    hL Γh _ Αn β τf w.toBC t π a (hwfw.weak hs.1.declsWf).toBCWF hfw htw htv hty' hroot hsew
      (fun h => hns (h.mono hle))
  refine ⟨τf'', h_a, hw'', hcomp'', hv'', hns'', hhid'', fun c' hwP => ?_⟩
  have hrep := hpath'.write_toBC hread hwP
  have hnode : BC.SubtypeTF D Δ.toBC Γh Αn (Value.activatedResLoan α τp τc β τf'' w).toBC t :=
    .resLoanLeft (α := α) (β := β) (by simp only [Value.toBC, BC.LftVar.monadLift_eq_ofOpt]) hpc
      (hcf.trans hcomp'')
      hce hce' hF
      (by simpa only [BC.LftVar.monadLift_eq_ofOpt] using h_b) hwp
  exact (hreb _ _ hrep hnode).toSubtype

/-! ## The cover with G1b-INT at every nested ARL discharged, every rule -/

/-- Proof-only (round m382B): **the open rules at a nested activated node, the ARL cases removed**
    (they are `Env.actNodeCongL_m382B`, `Env.actNodeLeftL_m382B`): an activated reserved borrow
    related by Subtype-ReservedBorrow (G1b-INT's ARB twin) or Subtype-ReservedBorrow-Left. -/
def Env.ActNodeOpenB_m382B (G : Prop) (D : BC.DeclCtx) (Δ : TyVarCtx) (Γ : BC.LftCtx) (Ω : Env)
    (i : Nat) (S : Env.DSite_m379B D Δ Ω i) (P : PathElems) (a : Lifetime) (u : Value) (b : Bool := false) : Prop :=
  ∀ (R : PathElems) (R' : BC.PathElems) (M : Value) (Rrest : PathElems)
    (π : List HStep_m61D) (t : BC.Ty) (Αn : BC.LftSet) (Γw : BC.LftCtx),
    Env.DescIHLtG_m379B b false G D Δ Γ Ω i S P a u Rrest →
    (∀ t', sizeOf t' < sizeOf t → Env.DescIHG_m379B b false G D Δ Γ Ω i S P a u Rrest t') →
    Env.DescStateG_m379B b false D Δ Γ Ω i S P a u R R' M Rrest π t Αn Γw →
    (∃ (α : Option Lifetime) (τp : BC.Ty) (β : Option Lifetime) (τf : BC.Ty) (w : Value),
      M = .activatedResBorrow α τp β τf w ∧
      ((∃ (α' β' : Option Lifetime) (τ'p τ'f : BC.Ty),
          t = .resBorrow α' τ'p β' τ'f ∧ BC.LftLe (Env.hctx Γ Ω) α α' ∧
          BC.LftGe (Env.hctx Γ Ω) β β' ∧
          BC.SubtypeTF D Δ.toBC (Env.hctx Γ Ω) (BC.LftSet.filterLe (Env.hctx Γ Ω) β Αn) τp τ'p ∧
          BC.SubtypeTF D Δ.toBC (Env.hctx Γ Ω) ∅ τ'f τf ∧ τ'f.WellFormed D Δ.toBC) ∨
        (BC.LftDead (Env.hctx Γ Ω) α ∧
          BC.SubtypeTF D Δ.toBC (Env.hctx Γ Ω) Αn (.mutBorrow (BC.LftVar.ofOpt β) τf τp) t ∧
          Env.LeftRootB_m389B D Δ.toBC (Env.hctx Γ Ω) Αn β τf τp t))) →
    G

/-- Proof-only (round m382B): **the open shapes at an activated site, every nested-ARL case
    removed**: the `⊥` row's folded-ADT and live-reservation stops, a nested fold (G1a), a live
    reservation in content, and the ARB rules of `Env.ActNodeOpenB_m382B`. -/
def Env.ActShapesR3_m382B (D : BC.DeclCtx) (Δ : TyVarCtx) (Γ : BC.LftCtx) (Ω : Env) (i : Nat)
    (S : Env.DSite_m379B D Δ Ω i) (P : PathElems) (a : Lifetime) (u : Value) : Prop :=
  Env.ActBotStopOpenR_m382B D Δ Γ Ω i S P a u ∧
    (∀ (R : PathElems) (R' : BC.PathElems) (M : Value) (Rrest : PathElems)
      (π : List HStep_m61D) (t : BC.Ty) (Αn : BC.LftSet) (Γw : BC.LftCtx),
      Env.DescIHLtG_m379B false false
        (Env.StepLtA_m375B Env.foldedCnt_m81D Env.visShr_m81D D Δ Γ Ω) D Δ Γ Ω i S P a u Rrest →
      Env.DescStateG_m379B false false D Δ Γ Ω i S P a u R R' M Rrest π t Αn Γw →
      (∃ (T : String) (n : Nat) (hd : Option AdtHeader) (τs : List BC.Ty) (vs : List Value)
        (ηs : List Lifetime) (φ : Bool), M = .adt T n false hd τs vs ηs none φ) →
      Env.StepLtA_m375B Env.foldedCnt_m81D Env.visShr_m81D D Δ Γ Ω) ∧
    (∀ (R : PathElems) (R' : BC.PathElems) (M : Value) (Rrest : PathElems)
      (π : List HStep_m61D) (t : BC.Ty) (Αn : BC.LftSet) (Γw : BC.LftCtx),
      Env.DescIHLtG_m379B false false
        (Env.StepLtA_m375B Env.foldedCnt_m81D Env.visShr_m81D D Δ Γ Ω) D Δ Γ Ω i S P a u Rrest →
      Env.DescStateG_m379B false false D Δ Γ Ω i S P a u R R' M Rrest π t Αn Γw →
      M.HoldsLiveRes → Env.StepLtA_m375B Env.foldedCnt_m81D Env.visShr_m81D D Δ Γ Ω) ∧
    Env.ActNodeOpenB_m382B (Env.StepLtA_m375B Env.foldedCnt_m81D Env.visShr_m81D D Δ Γ Ω) D Δ Γ Ω
      i S P a u

/-- **Every activated drop is covered, every nested-ARL case discharged** (proved from the three
    BC-level G1b-INT residues, the fold drops through activated content, and
    `Env.ActShapesR3_m382B` given the cover of shorter drops). -/
theorem Env.actDropAll3_m382B {Δ : TyVarCtx} {Γ : BC.LftCtx}
    (hF : Env.G1bFutureOpen_m382B D Δ.toBC) (hG : Env.G1bForgetOpen_m382B D Δ.toBC)
    (hL : Env.G1bLeftOpen_m382B D Δ.toBC)
    (hfoldIn : ∀ (Ω : Env), Env.RealState_m68D D Δ Γ Ω →
      ∀ (i : Nat) (x : String) (root : Value) (P : PathElems) (a : Lifetime) (u : Value),
        i < Ω.curFrame.bindings.length → Ω.bindings[i]? = some (.named x, root) →
        a ∈ Ω.hidden → root.FoldedSpineAlong P → root.InArlArbContent P → u.LandNode_m62D a →
        Value.FoldDropA_m363I D Δ (Env.hctx Γ Ω) (Env.hctx Γ Ω) root P u a →
        Env.StepLtA_m375B Env.foldedCnt_m81D Env.visShr_m81D D Δ Γ Ω)
    (hR : ∀ (m : Nat), Env.ActDropIH_m382B D Δ Γ m →
      ∀ (Ω : Env) (hs : Env.RealState_m68D D Δ Γ Ω) (i : Nat) (x : String) (root : Value)
        (hb : Ω.bindings[i]? = some (.named x, root)) (hi : i < Ω.curFrame.bindings.length)
        (Q₀ R' : PathElems) (a : Lifetime) (u : Value),
        a ∈ Ω.hidden → root.FoldedSpineAlong (Q₀ ++ .loan :: R') → u.LandNode_m62D a →
        R'.length ≤ m →
        ∀ (N c : Value) (τt : BC.Ty) (hQ₀ : root.FoldedSpineAlong Q₀)
          (hrN : Read root Q₀ N) (hN : Value.ActSite_m363I N c τt),
          Env.ActShapesR3_m382B D Δ Γ Ω i (Env.actDSite_m379B hs hi hb hQ₀ hrN hN)
            (Q₀ ++ .loan :: R') a u) :
    ∀ m, Env.ActDropIH_m382B D Δ Γ m := by
  refine Env.actDropAll2_m382B hF hG hfoldIn fun m ih Ω hs i x root hb hi Q₀ R' a u ha hsp hun hle
    N c τt hQ₀ hrN hN => ?_
  obtain ⟨hbs, hfold, hres, hnode⟩ := hR m ih Ω hs i x root hb hi Q₀ R' a u ha hsp hun hle
    N c τt hQ₀ hrN hN
  have hfin : Value.InArlArbContent root (Q₀ ++ .loan :: R') :=
    ⟨Q₀, R', N, rfl, hrN, by
      rcases hN with ⟨α₁, τp₁, τc₁, β₁, τf₁, rfl, -⟩ | ⟨α₁, τp₁, β₁, τf₁, rfl, -⟩
      · exact .inr ⟨α₁, τp₁, τc₁, β₁, τf₁, c, rfl⟩
      · exact .inl ⟨α₁, τp₁, β₁, τf₁, c, rfl⟩⟩
  have hfo := hfoldIn Ω hs i x root _ a u hi hb ha hsp hfin hun
  have hm : ∀ R₂, Q₀ ++ .loan :: R' = Q₀ ++ .loan :: R₂ → R₂.length ≤ m := fun R₂ hR₂ => by
    have h := List.append_cancel_left hR₂
    simp only [List.cons.injEq, true_and] at h
    rw [← h]
    exact hle
  refine ⟨hbs, hfold, hres, fun R R'' M Rrest π t Αn Γw ihR ihT hst hcase => ?_⟩
  rcases hcase with ⟨α, τp, τc, β, τf, w, rfl, e, hpc, hcf, hce, hce', hF', -, hwp, hroot⟩ | hb'
  · exact Env.actNodeLeftL_m382B hs hi hb hQ₀ hrN hN hL ih hfo ha hsp hun hm hst hpc hcf hce hce'
      hF' hroot hwp
  · exact hnode R R'' M Rrest π t Αn Γw ihR ihT hst hb'

/-- **The call-time pass with V1's target, every nested-ARL case discharged** (proved from `hF`,
    `hG`, `hL`, `hAF`, `hR` only). -/
theorem Env.callRealizeA4_m382B {Δ : TyVarCtx} {Γ : BC.LftCtx} {Ω₀ : Env}
    (hF : Env.G1bFutureOpen_m382B D Δ.toBC) (hG : Env.G1bForgetOpen_m382B D Δ.toBC)
    (hL : Env.G1bLeftOpen_m382B D Δ.toBC)
    (hAF : ∀ (Ω : Env), Env.RealState_m68D D Δ Γ Ω →
      ∀ (i : Nat) (x : String) (root : Value) (P : PathElems) (a : Lifetime) (u : Value),
        i < Ω.curFrame.bindings.length → Ω.bindings[i]? = some (.named x, root) →
        a ∈ Ω.hidden → root.FoldedSpineAlong P → root.InArlArbContent P → u.LandNode_m62D a →
        Value.FoldDropA_m363I D Δ (Env.hctx Γ Ω) (Env.hctx Γ Ω) root P u a →
        Env.StepLtA_m375B Env.foldedCnt_m81D Env.visShr_m81D D Δ Γ Ω)
    (hR : ∀ (m : Nat), Env.ActDropIH_m382B D Δ Γ m →
      ∀ (Ω : Env) (hs : Env.RealState_m68D D Δ Γ Ω) (i : Nat) (x : String) (root : Value)
        (hb : Ω.bindings[i]? = some (.named x, root)) (hi : i < Ω.curFrame.bindings.length)
        (Q₀ R' : PathElems) (a : Lifetime) (u : Value),
        a ∈ Ω.hidden → root.FoldedSpineAlong (Q₀ ++ .loan :: R') → u.LandNode_m62D a →
        R'.length ≤ m →
        ∀ (N c : Value) (τt : BC.Ty) (hQ₀ : root.FoldedSpineAlong Q₀)
          (hrN : Read root Q₀ N) (hN : Value.ActSite_m363I N c τt),
          Env.ActShapesR3_m382B D Δ Γ Ω i (Env.actDSite_m379B hs hi hb hQ₀ hrN hN)
            (Q₀ ++ .loan :: R') a u)
    (hinv : Env.SimInvariantEC_m68D D Δ Γ [] Ω₀) :
    ∃ Ω', Reorg D Δ Γ Ω₀ Γ Ω' ∧ Env.SimInvariantEC_m68D D Δ Γ [] Ω' ∧ Env.RealRel_m68D Ω₀ Ω' ∧
      (Env.HiddenRealized_m65D D Ω' ∧ Env.PromiseRealized_m65D D Ω' ∧
        Env.NoHidDropCurA_m363I D Δ Γ Ω') ∧
        (Env.VarBack_m119D Ω₀ Ω' ∧
          (Env.FoldedFieldsAtEmpty D Δ Γ [] Ω₀ → Env.FoldedFieldsAtEmpty D Δ Γ [] Ω')) := by
  have hall := Env.actDropAll3_m382B hF hG hL hAF hR
  refine Env.callRealizeAtIA_m382B
    (fun Ω => Env.VarBack_m119D Ω₀ Ω ∧
      (Env.FoldedFieldsAtEmpty D Δ Γ [] Ω₀ → Env.FoldedFieldsAtEmpty D Δ Γ [] Ω))
    Env.realStepKeeps_m76D_m119D Env.passSide_step_m493B ⟨Env.VarBack_m119D.refl Ω₀, id⟩
    (fun _ hinvΩ _ _ =>
      (((Env.FoldOpenNA_m121D.of_realState_m126D hinvΩ.realState_m68D).toM116C
        Value.actLiftContentKept_m126D hinvΩ.realState_m68D).toM113C_m116C hinvΩ.realState_m68D
        (BC.forgetReplayStruct_m117C hinvΩ.realState_m68D.1.declsWf)
        (BC.coreReplayWF_m117C hinvΩ.realState_m68D.1.declsWf)).toAt_m113C hinvΩ.realState_m68D)
    (fun Ω hinvΩ _ _ => hAF Ω hinvΩ.realState_m68D) (fun Ω hinvΩ _ _ => ?_) hinv
  intro i x root P a u hi hb ha hsp hun hdrop
  obtain ⟨Q₀, R', rfl, hd⟩ := hdrop.toAt_m382B
  exact hall (R'.length + 1) Ω hinvΩ.realState_m68D i x root Q₀ R' a u hi hb ha hsp hun
    (Nat.lt_succ_self _) hd

/-! ## G1b-INT's ARB twin: S1 and S1;S2 at a nested activated reserved borrow -/

/-- **G1b-INT's step S1 at a nested activated reserved borrow** (proved; the ARB twin of
    `Env.actArlRetarget_m382B`): an ARB `C = ARB(α, τ_p, β, τ_f, w)` at the loan-spine path `R` of
    an activated site's content retargeted to `ARB(α, τ''_p, β, τ_f, w)` — its CURRENT, which the
    walk enters — with (a) `τ_p ≤ τ''_p` at `filterLe β ΑC` and (c) `w.toBC ≤ &β mut (τ_f | τ''_p)` at
    `C`'s own index `ΑC`: a REAL step of class `toBCRewrite`, neutral for V1's 7-key
    (`Value.sig7_hdrB_m375B`). -/
theorem Env.actArbRetarget_m382B {Δ : TyVarCtx} {Γ : BC.LftCtx} {Ω : Env}
    (hs : Env.RealState_m68D D Δ Γ Ω) {i : Nat} {x : String} {root Nd c : Value}
    {Q₀ : PathElems} {τt : BC.Ty} (hcur : i < Ω.curFrame.bindings.length)
    (hget : Ω.bindings[i]? = some (.named x, root)) (hQ₀ : root.FoldedSpineAlong Q₀)
    (hrNd : Read root Q₀ Nd) (hNd : Value.ActSite_m363I Nd c τt)
    {R : PathElems} {α β : Option Lifetime} {τp τf τp'' : BC.Ty} {w : Value}
    (hP : c.LoanSpineAlong false R) (hrC : Read c R (.activatedResBorrow α τp β τf w))
    (ha : BC.Subtype D Δ.toBC (Env.hctx Γ Ω) (BC.LftSet.filterLe (Env.hctx Γ Ω) β
      (Value.alphaAt (Env.hctx Γ Ω) (Value.alphaAt (Env.hctx Γ Ω) ∅ root Q₀) c R)) τp τp'')
    (hcc : BC.Subtype D Δ.toBC (Env.hctx Γ Ω)
      (Value.alphaAt (Env.hctx Γ Ω) (Value.alphaAt (Env.hctx Γ Ω) ∅ root Q₀) c R) w.toBC
      (.mutBorrow (BC.LftVar.ofOpt β) τf τp''))
    (hp''w : τp''.WellFormed D Δ.toBC) (hcomp : BC.Compat D τp τp'')
    (hp''v : τp''.ValidLifetimes (Env.hctx Γ Ω))
    (hre : ∀ c', Write c R (.activatedResBorrow α τp'' β τf w) c' →
      BC.Subtype D Δ.toBC (Env.hctx Γ Ω) (Value.alphaAt (Env.hctx Γ Ω) ∅ root Q₀) c'.toBC τt) :
    ∃ out, Write root (Q₀ ++ .loan :: R) (.activatedResBorrow α τp'' β τf w) out ∧
      Env.NeutralA_m375B Env.foldedCnt_m81D Env.visShr_m81D D Δ Γ Ω (Ω.update i out) := by
  set Γh := Env.hctx Γ Ω
  set ΑN := Value.alphaAt Γh (Value.alphaAt Γh ∅ root Q₀) c R
  obtain ⟨hnwf, halN, -, -, -, -, hspAll, hrAll⟩ :=
    Env.actContentNode_m379B hs hget hQ₀ hrNd hNd hP hrC
  unfold Value.WellFormed at hnwf
  obtain ⟨hhdr, hwfc, -⟩ := hnwf
  obtain ⟨hpf, -, hwf', hαc, hβc⟩ := BC.Ty.WellFormed.resBorrow_iff.mp hhdr
  have hu_wf : (Value.activatedResBorrow α τp'' β τf w).WellFormed D Δ Γh ΑN := by
    unfold Value.WellFormed
    refine ⟨BC.Ty.WellFormed.resBorrow_iff.mpr ⟨hcomp.symm.trans hpf, hp''w, hwf', hαc, hβc⟩,
      hwfc, ?_⟩
    simpa only [HasType, BC.LftVar.monadLift_eq_ofOpt] using hcc
  have hu_al : (Value.activatedResBorrow α τp'' β τf w).AllValidLifetimes Γh := by
    obtain ⟨hva, hvβ, hvc, -, hvf⟩ := halN
    unfold Value.AllValidLifetimes
    exact ⟨hva, hvβ, hvc, hp''v, hvf⟩
  have hleaf : Subtype D Δ Γh ΑN Ω.loanSet (.activatedResBorrow α τp β τf w)
      (.activatedResBorrow α τp'' β τf w) := by
    refine .activatedResBorrow rfl rfl ?_ (.refl rfl) ?_
    · exact BC.SubtypeM.resBorrow rfl rfl BC.LftLe.refl BC.LftLe.refl ha .refl
    · simpa only [BC.LftVar.monadLift_eq_ofOpt] using hcc
  have hanc : ∀ {Γa : BC.LftCtx},
      ((Value.activatedResBorrow α τp β τf w).AnchorsDead Γa →
        (Value.activatedResBorrow α τp'' β τf w).AnchorsDead Γa) ∧
      ((Value.activatedResBorrow α τp β τf w).AnchorsContained Γa →
        (Value.activatedResBorrow α τp'' β τf w).AnchorsContained Γa) :=
    fun {Γa} => ⟨fun h => by simpa [Value.AnchorsDead] using h,
      fun h => by simpa [Value.AnchorsContained] using h⟩
  have hkept : (Value.activatedResBorrow α τp β τf w).ResKept
      (.activatedResBorrow α τp'' β τf w) :=
    fun r hr => by simpa [Value.resFalseLoans] using hr
  have hmb : Value.MbFoldBackLeK_m126D D Δ Γh (.activatedResBorrow α τp β τf w)
      (.activatedResBorrow α τp'' β τf w) := by
    refine (Value.MbFoldBack_m119D.same (fun e => ?_) (fun _ _ _ _ _ _ he => by cases he)
      (fun _ _ _ _ _ _ _ _ he => by cases he) (fun _ _ he => by cases he)).toK_m126D _
    cases e with
    | loan => rfl
    | var | deref | bot | cycle | field | ifThenElse => rfl
  obtain ⟨c', hwP⟩ := read_write_exists hrC (.activatedResBorrow α τp'' β τf w)
  rcases hNd with ⟨α₁, τp₁, τc₁, β₁, τf₁, rfl, rfl⟩ | ⟨α₁, τp₁, β₁, τf₁, rfl, rfl⟩
  · obtain ⟨out, hwA, hstep⟩ := Env.actContentRewrite_m363I hs.1 hcur hget hQ₀ hrNd hP hrC hwP
      hleaf hu_wf hu_al (by rw [BC.LftVar.monadLift_eq_ofOpt]; exact hre c' hwP)
    have hwAll : Write root (Q₀ ++ .loan :: R) (.activatedResBorrow α τp'' β τf w) out :=
      Write.append hrNd (.activatedResLoan rfl rfl rfl hwP) hwA
    have hsig : out.sig7_m368I = root.sig7_m368I :=
      hwAll.sig7_eq_m375B hrAll hspAll (Value.sig7_hdrB_m375B α α β β τp τp'' τf τf w)
    exact ⟨out, hwAll, .toBCRewrite hstep hanc hkept hmb
        (fun _ => Env.viewKeptFF_arl_m493B hget hrNd hwA hP hrC hwP
          (fun hN => by simpa only [Value.FFAR] using hN)),
      Env.keyA_update_m375B hget hsig⟩
  · obtain ⟨out, hwA, hstep⟩ := Env.actContentRewriteB_m375B hs.1 hcur hget hQ₀ hrNd hP hrC hwP
      hleaf hu_wf hu_al (by rw [BC.LftVar.monadLift_eq_ofOpt]; exact hre c' hwP)
    have hwAll : Write root (Q₀ ++ .loan :: R) (.activatedResBorrow α τp'' β τf w) out :=
      Write.append hrNd (.activatedResBorrow rfl rfl rfl hwP) hwA
    have hsig : out.sig7_m368I = root.sig7_m368I :=
      hwAll.sig7_eq_m375B hrAll hspAll (Value.sig7_hdrB_m375B α α β β τp τp'' τf τf w)
    exact ⟨out, hwAll, .toBCRewrite hstep hanc hkept hmb
        (fun _ => Env.viewKeptFF_arb_m493B hget hrNd hwA hP hrC hwP
          (fun hN => by simpa only [Value.FFAR] using hN)),
      Env.keyA_update_m375B hget hsig⟩


/-- **S1;S2 at a nested activated reserved borrow of an activated site** (proved; the ARB twin of
    `Env.actArlS1S2_m382B`, the retarget on the ARB's current). -/
theorem Env.actArbS1S2_m382B {Δ : TyVarCtx} {Γ : BC.LftCtx} {Ω : Env}
    (hs : Env.RealState_m68D D Δ Γ Ω) {i : Nat} {x : String} {root Nd c : Value}
    {Q₀ : PathElems} {τt : BC.Ty} (hcur : i < Ω.curFrame.bindings.length)
    (hget : Ω.bindings[i]? = some (.named x, root)) (hQ₀ : root.FoldedSpineAlong Q₀)
    (hrNd : Read root Q₀ Nd) (hNd : Value.ActSite_m363I Nd c τt)
    {P : PathElems} {a : Lifetime} {u : Value} {m : Nat} (ih : Env.ActDropIH_m382B D Δ Γ m)
    (hfoldIn : Value.FoldDropA_m363I D Δ (Env.hctx Γ Ω) (Env.hctx Γ Ω) root P u a →
      Env.StepLtA_m375B Env.foldedCnt_m81D Env.visShr_m81D D Δ Γ Ω)
    (ha : a ∈ Ω.hidden) (hspP : root.FoldedSpineAlong P) (hun : u.LandNode_m62D a)
    {RC Rw : PathElems} {π : List HStep_m61D} {α β : Option Lifetime} {τp τf : BC.Ty}
    {w : Value} (hP : c.LoanSpineAlong false RC)
    (hrC : Read c RC (.activatedResBorrow α τp β τf w))
    (hspw : SpineToA_m363I w Rw π u) (hPeq : P = (Q₀ ++ .loan :: RC) ++ .loan :: Rw)
    (hlen : Rw.length < m)
    (hprod : Sees_m61D D (Env.hctx Γ Ω) w.toBC π (some a) →
      ∃ τp'', BC.Subtype D Δ.toBC (Env.hctx Γ Ω) (BC.LftSet.filterLe (Env.hctx Γ Ω) β
          (Value.alphaAt (Env.hctx Γ Ω) (Value.alphaAt (Env.hctx Γ Ω) ∅ root Q₀) c RC)) τp τp'' ∧
        τp''.WellFormed D Δ.toBC ∧ BC.Compat D τp τp'' ∧ τp''.ValidLifetimes (Env.hctx Γ Ω) ∧
        ¬ Sees_m61D D (Env.hctx Γ Ω) (.mutBorrow (BC.LftVar.ofOpt β) τf τp'') π (some a) ∧
        HidAt_m61D D (Env.hctx Γ Ω) (.mutBorrow (BC.LftVar.ofOpt β) τf τp'') π ∧
        ∀ c', Write c RC (.activatedResBorrow α τp'' β τf w) c' →
          BC.Subtype D Δ.toBC (Env.hctx Γ Ω) (Value.alphaAt (Env.hctx Γ Ω) ∅ root Q₀) c'.toBC τt) :
    Env.StepLtA_m375B Env.foldedCnt_m81D Env.visShr_m81D D Δ Γ Ω := by
  have hD : D.WellFormed := hs.1.declsWf
  set Γh := Env.hctx Γ Ω
  set ΑC := Value.alphaAt Γh (Value.alphaAt Γh ∅ root Q₀) c RC
  obtain ⟨hnwf, -, -, -, hAH, -, -, hrCr⟩ := Env.actContentNode_m379B hs hget hQ₀ hrNd hNd hP hrC
  have hrw : Read root ((Q₀ ++ .loan :: RC) ++ [.loan]) w :=
    hrCr.append (Read.cons_iff.mpr ⟨w, by simp [Value.childAt], .base rfl rfl⟩)
  unfold Value.WellFormed at hnwf
  obtain ⟨-, hwfw, hty⟩ := hnwf
  have hty' : BC.Subtype D Δ.toBC Γh ΑC w.toBC (.mutBorrow (BC.LftVar.ofOpt β) τf τp) := by
    simpa only [HasType, BC.LftVar.monadLift_eq_ofOpt] using hty
  have hAHw : w.AnchorsHidden := by simpa [Value.AnchorsHidden] using hAH
  rcases hspw.seesOrDropA hD hun hwfw hAHw (BC.Ctx.Le.refl Γh) with hsew | hfd | had
  · obtain ⟨τp'', h_a, hw'', hcomp'', hv'', hns'', hhid'', hre⟩ := hprod hsew
    have hcc : BC.Subtype D Δ.toBC Γh ΑC w.toBC (.mutBorrow (BC.LftVar.ofOpt β) τf τp'') :=
      BC.SubtypeM.trans hty' (BC.SubtypeM.mutBorrow (α := β) (β := β)
        (by rw [BC.LftVar.monadLift_eq_ofOpt]) (by rw [BC.LftVar.monadLift_eq_ofOpt]) BC.LftLe.refl
        .refl h_a)
    obtain ⟨out, hwAll, hneu⟩ := Env.actArbRetarget_m382B hs hcur hget hQ₀ hrNd hNd hP hrC h_a
      hcc hw'' hcomp'' hv'' hre
    obtain ⟨-, hs', hrel'⟩ := hneu.1.realStep hs
    have hctx' : Env.hctx Γ (Ω.update i out) = Γh :=
      Env.hctx_congr (fun z => by rw [hrel'.2.1]) (fun z => by rw [hrel'.2.2.1])
    have hb' : (Ω.update i out).bindings[i]? = some (.named x, out) := by
      rw [Env.bindings_update Ω i out hget]
      have hi : i < Ω.bindings.length := (List.getElem?_eq_some_iff.mp hget).1
      simp [hi]
    have hi' : i < (Ω.update i out).curFrame.bindings.length := by
      rw [Env.curFrame_bindings_length_update]
      exact hcur
    have hsp' : out.FoldedSpineAlong ((Q₀ ++ .loan :: RC) ++ .loan :: Rw) :=
      Value.FoldedSpineAlong.sameChildren_m97D hwAll hrCr
        (fun Y hY => by
          cases Y with
          | nil => trivial
          | cons e Y =>
              cases e with
              | loan => simpa [Value.FoldedSpineAlong] using hY
              | var | deref | bot | cycle | field | ifThenElse =>
                  simp [Value.FoldedSpineAlong] at hY)
        (hPeq ▸ hspP)
    have hdrop' : Value.ActDropAt_m382B D Δ (Env.hctx Γ (Ω.update i out))
        (Env.hctx Γ (Ω.update i out)) out (Q₀ ++ .loan :: RC) Rw u a := by
      rw [hctx']
      exact ⟨_, w, .mutBorrow (BC.LftVar.ofOpt β) τf τp'', π, Γh, ΑC, hwAll.readback,
        .inr ⟨α, τp'', β, τf, rfl, rfl⟩, hspw, BC.Ctx.Le.refl Γh, BC.Ctx.Le.refl Γh, hcc, hsew,
        hns'', hhid''⟩
    exact Env.StepLtA_m375B.afterNeutral hs (.single hneu)
      (ih _ hs' i x out (Q₀ ++ .loan :: RC) Rw a u hi' hb' (by rw [hrel'.2.1]; exact ha) hsp' hun
        hlen hdrop')
  · refine hfoldIn ?_
    rw [hPeq]
    simpa using hfd.append_m382B hrw
  · obtain ⟨Q₁, R₂, hR₂, had'⟩ := had.toAt_m382B
    have hd := had'.append_m382B hrw
    subst hR₂
    refine ih Ω hs i x root _ R₂ a u hcur hget ha ?_ hun ?_ hd
    · rw [hPeq] at hspP
      simpa using hspP
    · simp only [List.length_append, List.length_cons] at hlen
      omega


/-- The data of a nested ARB of an activated site's content: its stored content check at its own
    index, its current well formed and valid. -/
theorem Env.actArbNode_m382B {Δ : TyVarCtx} {Γ : BC.LftCtx} {Ω : Env}
    (hs : Env.RealState_m68D D Δ Γ Ω) {i : Nat} {x : String} {root Nd c : Value}
    {Q₀ : PathElems} {τt : BC.Ty} (hget : Ω.bindings[i]? = some (.named x, root))
    (hQ₀ : root.FoldedSpineAlong Q₀) (hrNd : Read root Q₀ Nd) (hNd : Value.ActSite_m363I Nd c τt)
    {RC : PathElems} {α β : Option Lifetime} {τp τf : BC.Ty} {w : Value}
    (hP : c.LoanSpineAlong false RC) (hrC : Read c RC (.activatedResBorrow α τp β τf w)) :
    BC.Subtype D Δ.toBC (Env.hctx Γ Ω)
        (Value.alphaAt (Env.hctx Γ Ω) (Value.alphaAt (Env.hctx Γ Ω) ∅ root Q₀) c RC) w.toBC
        (.mutBorrow (BC.LftVar.ofOpt β) τf τp) ∧
      τp.WellFormed D Δ.toBC ∧ τp.ValidLifetimes (Env.hctx Γ Ω) := by
  obtain ⟨hnwf, halN, -, -, -, -, -, -⟩ := Env.actContentNode_m379B hs hget hQ₀ hrNd hNd hP hrC
  unfold Value.WellFormed at hnwf
  obtain ⟨hhdr, -, hty⟩ := hnwf
  obtain ⟨-, hwp, -, -, -⟩ := BC.Ty.WellFormed.resBorrow_iff.mp hhdr
  obtain ⟨-, -, -, hvp, -⟩ := halN
  exact ⟨by simpa only [HasType, BC.LftVar.monadLift_eq_ofOpt] using hty, hwp, hvp⟩

/-- Proof-only (round m382B): **G1b-INT's ARB twin, the current-level dispatch** (BC level,
    stated): the ReservedBorrow congruence's `τ_p ≤ τ'_p` at `filterLe β Αn`, the ARB's content
    `σw ≤ &β mut (τ_f | τ_p)` at `ΑC` seeing `a` along `π`, the target `res(α', τ'_p, β', τ'_f)`
    not seeing it: some `τ''_p` with `τ_p ≤ τ''_p` at `filterLe β ΑC`, `τ''_p ≤ τ'_p`
    (trans-free, `filterLe β Αn`), well formed, compatible, valid, `&β mut (τ_f | τ''_p)` not seeing
    `a` and hiding at `π`. Verdict: TRUE-argued (m368I's "ARB twin": `τ_p` compared at
    `filterLe β`). -/
def Env.G1bFutureBOpen_m382B (D : BC.DeclCtx) (Δ : BC.TyVarCtx) : Prop :=
  ∀ (Γ : BC.LftCtx) (ΑC Αn : BC.LftSet) (α' β β' : Option Lifetime) (τf τp τ'p τ'f σw : BC.Ty)
    (π : List HStep_m61D) (a : Lifetime),
    σw.WellFormed D Δ → τp.WellFormed D Δ → τ'p.WellFormed D Δ → τ'p.ValidLifetimes Γ →
    BC.Subtype D Δ Γ ΑC σw (.mutBorrow (BC.LftVar.ofOpt β) τf τp) →
    BC.SubtypeTF D Δ Γ (BC.LftSet.filterLe Γ β Αn) τp τ'p →
    Sees_m61D D Γ σw π (some a) →
    ¬ Sees_m61D D Γ (.resBorrow (BC.LftVar.ofOpt α') τ'p (BC.LftVar.ofOpt β') τ'f) π (some a) →
    ∃ τp'', BC.Subtype D Δ Γ (BC.LftSet.filterLe Γ β ΑC) τp τp'' ∧
      BC.SubtypeTF D Δ Γ (BC.LftSet.filterLe Γ β Αn) τp'' τ'p ∧
      τp''.WellFormed D Δ ∧ BC.Compat D τp τp'' ∧ τp''.ValidLifetimes Γ ∧
      ¬ Sees_m61D D Γ (.mutBorrow (BC.LftVar.ofOpt β) τf τp'') π (some a) ∧
      HidAt_m61D D Γ (.mutBorrow (BC.LftVar.ofOpt β) τf τp'') π

/-- Proof-only (round m382B): **the ARB twin at Subtype-ReservedBorrow-Left** (BC level, stated):
    the left rule's `&β mut (τ_f | τ_p) ≤ t` at `Αn`, the content seeing `a`, `t` not: some
    `τ''_p` with `τ_p ≤ τ''_p` at `filterLe β ΑC`, `&β mut (τ_f | τ''_p) ≤ t` (trans-free, `Αn`),
    well formed, compatible, valid, the new target not seeing `a` and hiding at `π`. Verdict:
    TRUE-argued (as `Env.G1bFutureBOpen_m382B`). -/
def Env.G1bLeftBOpen_m382B (D : BC.DeclCtx) (Δ : BC.TyVarCtx) : Prop :=
  ∀ (Γ : BC.LftCtx) (ΑC Αn : BC.LftSet) (β : Option Lifetime) (τf τp σw t : BC.Ty)
    (π : List HStep_m61D) (a : Lifetime),
    σw.WellFormed D Δ → τp.WellFormed D Δ → t.WellFormed D Δ → t.ValidLifetimes Γ →
    BC.Subtype D Δ Γ ΑC σw (.mutBorrow (BC.LftVar.ofOpt β) τf τp) →
    Env.LeftRootB_m389B D Δ Γ Αn β τf τp t →
    Sees_m61D D Γ σw π (some a) → ¬ Sees_m61D D Γ t π (some a) →
    ∃ τp'', BC.Subtype D Δ Γ (BC.LftSet.filterLe Γ β ΑC) τp τp'' ∧
      BC.SubtypeTF D Δ Γ Αn (.mutBorrow (BC.LftVar.ofOpt β) τf τp'') t ∧
      τp''.WellFormed D Δ ∧ BC.Compat D τp τp'' ∧ τp''.ValidLifetimes Γ ∧
      ¬ Sees_m61D D Γ (.mutBorrow (BC.LftVar.ofOpt β) τf τp'') π (some a) ∧
      HidAt_m61D D Γ (.mutBorrow (BC.LftVar.ofOpt β) τf τp'') π

/-- **The open rules at a nested ARB, by G1b-INT's ARB twin** (proved from the two ARB residues,
    the cover of shorter drops and the fold drops through activated content): Subtype-
    ReservedBorrow and -ReservedBorrow-Left at a nested ARB are S1;S2 (`Env.actArbS1S2_m382B`),
    the outer content re-checked by the descent's rebuild through the same rule at the
    retargeted current. -/
theorem Env.actNodeB_m382B {b : Bool} {Δ : TyVarCtx} {Γ : BC.LftCtx} {Ω : Env}
    (hs : Env.RealState_m68D D Δ Γ Ω) {i : Nat} {x : String} {root Nd c : Value}
    {Q₀ : PathElems} {τt : BC.Ty} (hcur : i < Ω.curFrame.bindings.length)
    (hget : Ω.bindings[i]? = some (.named x, root)) (hQ₀ : root.FoldedSpineAlong Q₀)
    (hrNd : Read root Q₀ Nd) (hNd : Value.ActSite_m363I Nd c τt)
    {P : PathElems} {a : Lifetime} {u : Value} {m : Nat}
    (hFB : Env.G1bFutureBOpen_m382B D Δ.toBC) (hLB : Env.G1bLeftBOpen_m382B D Δ.toBC)
    (ih : Env.ActDropIH_m382B D Δ Γ m)
    (hfoldIn : Value.FoldDropA_m363I D Δ (Env.hctx Γ Ω) (Env.hctx Γ Ω) root P u a →
      Env.StepLtA_m375B Env.foldedCnt_m81D Env.visShr_m81D D Δ Γ Ω)
    (ha : a ∈ Ω.hidden) (hspP : root.FoldedSpineAlong P) (hun : u.LandNode_m62D a)
    (hm : ∀ R', P = Q₀ ++ .loan :: R' → R'.length ≤ m) :
    Env.ActNodeOpenB_m382B (Env.StepLtA_m375B Env.foldedCnt_m81D Env.visShr_m81D D Δ Γ Ω) D Δ Γ Ω
      i (Env.actDSite_m379B hs hcur hget hQ₀ hrNd hNd) P a u b := by
  intro R R' M Rrest π t Αn Γw _ _ hst hcase
  obtain ⟨α, τp, β, τf, w, rfl, hrule⟩ := hcase
  set Γh := Env.hctx Γ Ω
  obtain ⟨hpath, hread, hP, hsp, -, hreb, htw, htv, hle, -, hns, -⟩ := hst
  have hpath' : c.SLPathB_m82A b R R' := hpath
  cases hsp with
  | nil => exact hun.elim
  | @arb _ _ _ _ _ _ Rw _ hspw =>
  have hPeq : P = (Q₀ ++ .loan :: R) ++ .loan :: Rw := by
    rw [hP]
    simp [Env.actDSite_m379B]
  have hlen : Rw.length < m := by
    have h1 := hm (R ++ .loan :: Rw) (by rw [hPeq]; simp)
    simp only [List.length_append, List.length_cons] at h1
    omega
  obtain ⟨hty', hpw, -⟩ := Env.actArbNode_m382B hs hget hQ₀ hrNd hNd hpath'.loanSpine hread
  obtain ⟨hnwf, -, -, -, -, -, -, -⟩ :=
    Env.actContentNode_m379B hs hget hQ₀ hrNd hNd hpath'.loanSpine hread
  unfold Value.WellFormed at hnwf
  obtain ⟨-, hwfw, -⟩ := hnwf
  have hσw : w.toBC.WellFormed D Δ.toBC := (hwfw.weak hs.1.declsWf).toBCWF
  refine Env.actArbS1S2_m382B hs hcur hget hQ₀ hrNd hNd ih hfoldIn ha hspP hun hpath'.loanSpine
    hread hspw hPeq hlen fun hsew => ?_
  rcases hrule with ⟨α', β', τ'p, τ'f, ht, hα, hβ, hp, hf, hwf⟩ | ⟨hd, -, hroot⟩
  · rw [ht] at htw htv
    obtain ⟨τp'', h_a, h_b, hw'', hcomp'', hv'', hns'', hhid''⟩ :=
      hFB Γh _ Αn α' β β' τf τp τ'p τ'f w.toBC π a hσw hpw
        (BC.Ty.WellFormed.resBorrow_iff.mp htw).2.1 (BC.Ty.ValidLifetimes_resBorrow.mp htv).2.2.1
        hty' hp hsew
        (fun h => hns (by
          rw [ht]
          simpa only [BC.LftVar.monadLift_eq_ofOpt] using h.mono hle))
    refine ⟨τp'', h_a, hw'', hcomp'', hv'', hns'', hhid'', fun c' hwP => ?_⟩
    have hrep := hpath'.write_toBC hread hwP
    have hnode : BC.SubtypeTF D Δ.toBC Γh Αn (Value.activatedResBorrow α τp'' β τf w).toBC t := by
      rw [ht]
      exact .resBorrow (by simp only [Value.toBC]) rfl hα hβ h_b hf hwf
    exact (hreb _ _ hrep hnode).toSubtype
  · obtain ⟨τp'', h_a, h_b, hw'', hcomp'', hv'', hns'', hhid''⟩ :=
      hLB Γh _ Αn β τf τp w.toBC t π a hσw hpw htw htv hty' hroot hsew (fun h => hns (h.mono hle))
    refine ⟨τp'', h_a, hw'', hcomp'', hv'', hns'', hhid'', fun c' hwP => ?_⟩
    have hrep := hpath'.write_toBC hread hwP
    have hnode : BC.SubtypeTF D Δ.toBC Γh Αn (Value.activatedResBorrow α τp'' β τf w).toBC t :=
      .resBorrowLeft (α := α) (β := β) (τ_p := τp'') (τ_f := τf)
        (by simp only [Value.toBC, BC.LftVar.monadLift_eq_ofOpt]) hd
        (by simpa only [BC.LftVar.monadLift_eq_ofOpt] using h_b)
    exact (hreb _ _ hrep hnode).toSubtype

/-! ## The cover with G1b-INT and its ARB twin discharged at every nested activated node -/

/-- Proof-only (round m382B): **the open shapes at an activated site, every nested activated node
    discharged**: the `⊥` row's folded-ADT and live-reservation stops, a nested fold (G1a), a live
    reservation in content. -/
def Env.ActShapesR4_m382B (D : BC.DeclCtx) (Δ : TyVarCtx) (Γ : BC.LftCtx) (Ω : Env) (i : Nat)
    (S : Env.DSite_m379B D Δ Ω i) (P : PathElems) (a : Lifetime) (u : Value) : Prop :=
  Env.ActBotStopOpenR_m382B D Δ Γ Ω i S P a u ∧
    (∀ (R : PathElems) (R' : BC.PathElems) (M : Value) (Rrest : PathElems)
      (π : List HStep_m61D) (t : BC.Ty) (Αn : BC.LftSet) (Γw : BC.LftCtx),
      Env.DescIHLtG_m379B false false
        (Env.StepLtA_m375B Env.foldedCnt_m81D Env.visShr_m81D D Δ Γ Ω) D Δ Γ Ω i S P a u Rrest →
      Env.DescStateG_m379B false false D Δ Γ Ω i S P a u R R' M Rrest π t Αn Γw →
      (∃ (T : String) (n : Nat) (hd : Option AdtHeader) (τs : List BC.Ty) (vs : List Value)
        (ηs : List Lifetime) (φ : Bool), M = .adt T n false hd τs vs ηs none φ) →
      Env.StepLtA_m375B Env.foldedCnt_m81D Env.visShr_m81D D Δ Γ Ω) ∧
    (∀ (R : PathElems) (R' : BC.PathElems) (M : Value) (Rrest : PathElems)
      (π : List HStep_m61D) (t : BC.Ty) (Αn : BC.LftSet) (Γw : BC.LftCtx),
      Env.DescIHLtG_m379B false false
        (Env.StepLtA_m375B Env.foldedCnt_m81D Env.visShr_m81D D Δ Γ Ω) D Δ Γ Ω i S P a u Rrest →
      Env.DescStateG_m379B false false D Δ Γ Ω i S P a u R R' M Rrest π t Αn Γw →
      M.HoldsLiveRes → Env.StepLtA_m375B Env.foldedCnt_m81D Env.visShr_m81D D Δ Γ Ω)

/-- Proof-only (round m382B): **the five BC-level residues of G1b-INT** (`Env.G1bFutureOpen_m382B`,
    `Env.G1bForgetOpen_m382B`, `Env.G1bLeftOpen_m382B`, `Env.G1bFutureBOpen_m382B`,
    `Env.G1bLeftBOpen_m382B`). -/
def Env.G1bResidues_m382B (D : BC.DeclCtx) (Δ : BC.TyVarCtx) : Prop :=
  Env.G1bFutureOpen_m382B D Δ ∧ Env.G1bForgetOpen_m382B D Δ ∧ Env.G1bLeftOpen_m382B D Δ ∧
    Env.G1bFutureBOpen_m382B D Δ ∧ Env.G1bLeftBOpen_m382B D Δ

/-- **Every activated drop is covered, every nested activated node discharged** (proved from the
    BC-level residues of G1b-INT, the fold drops through activated content, and
    `Env.ActShapesR4_m382B` given the cover of shorter drops). -/
theorem Env.actDropAll4_m382B {Δ : TyVarCtx} {Γ : BC.LftCtx}
    (hres5 : Env.G1bResidues_m382B D Δ.toBC)
    (hfoldIn : ∀ (Ω : Env), Env.RealState_m68D D Δ Γ Ω →
      ∀ (i : Nat) (x : String) (root : Value) (P : PathElems) (a : Lifetime) (u : Value),
        i < Ω.curFrame.bindings.length → Ω.bindings[i]? = some (.named x, root) →
        a ∈ Ω.hidden → root.FoldedSpineAlong P → root.InArlArbContent P → u.LandNode_m62D a →
        Value.FoldDropA_m363I D Δ (Env.hctx Γ Ω) (Env.hctx Γ Ω) root P u a →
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
            (Q₀ ++ .loan :: R') a u) :
    ∀ m, Env.ActDropIH_m382B D Δ Γ m := by
  obtain ⟨hF, hG, hL, hFB, hLB⟩ := hres5
  refine Env.actDropAll3_m382B hF hG hL hfoldIn fun m ih Ω hs i x root hb hi Q₀ R' a u ha hsp hun
    hle N c τt hQ₀ hrN hN => ?_
  obtain ⟨hbs, hfold, hres⟩ := hR m ih Ω hs i x root hb hi Q₀ R' a u ha hsp hun hle N c τt hQ₀
    hrN hN
  have hfin : Value.InArlArbContent root (Q₀ ++ .loan :: R') :=
    ⟨Q₀, R', N, rfl, hrN, by
      rcases hN with ⟨α₁, τp₁, τc₁, β₁, τf₁, rfl, -⟩ | ⟨α₁, τp₁, β₁, τf₁, rfl, -⟩
      · exact .inr ⟨α₁, τp₁, τc₁, β₁, τf₁, c, rfl⟩
      · exact .inl ⟨α₁, τp₁, β₁, τf₁, c, rfl⟩⟩
  have hm : ∀ R₂, Q₀ ++ .loan :: R' = Q₀ ++ .loan :: R₂ → R₂.length ≤ m := fun R₂ hR₂ => by
    have h := List.append_cancel_left hR₂
    simp only [List.cons.injEq, true_and] at h
    rw [← h]
    exact hle
  exact ⟨hbs, hfold, hres, Env.actNodeB_m382B hs hi hb hQ₀ hrN hN hFB hLB ih
    (hfoldIn Ω hs i x root _ a u hi hb ha hsp hfin hun) ha hsp hun hm⟩

/-- **The call-time pass with V1's target, every nested activated node discharged** (proved from
    the BC-level residues of G1b-INT `hres5`, the fold drops through activated content `hAF`, and
    the three remaining in-content shapes `hR` — the `⊥` row's folded-ADT and live-reservation
    stops, a nested fold, a live reservation —, given the cover of shorter drops). -/
theorem Env.callRealizeA5_m382B {Δ : TyVarCtx} {Γ : BC.LftCtx} {Ω₀ : Env}
    (hres5 : Env.G1bResidues_m382B D Δ.toBC)
    (hAF : ∀ (Ω : Env), Env.RealState_m68D D Δ Γ Ω →
      ∀ (i : Nat) (x : String) (root : Value) (P : PathElems) (a : Lifetime) (u : Value),
        i < Ω.curFrame.bindings.length → Ω.bindings[i]? = some (.named x, root) →
        a ∈ Ω.hidden → root.FoldedSpineAlong P → root.InArlArbContent P → u.LandNode_m62D a →
        Value.FoldDropA_m363I D Δ (Env.hctx Γ Ω) (Env.hctx Γ Ω) root P u a →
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
          (Env.FoldedFieldsAtEmpty D Δ Γ [] Ω₀ → Env.FoldedFieldsAtEmpty D Δ Γ [] Ω')) := by
  have hall := Env.actDropAll4_m382B hres5 hAF hR
  refine Env.callRealizeAtIA_m382B
    (fun Ω => Env.VarBack_m119D Ω₀ Ω ∧
      (Env.FoldedFieldsAtEmpty D Δ Γ [] Ω₀ → Env.FoldedFieldsAtEmpty D Δ Γ [] Ω))
    Env.realStepKeeps_m76D_m119D Env.passSide_step_m493B ⟨Env.VarBack_m119D.refl Ω₀, id⟩
    (fun _ hinvΩ _ _ =>
      (((Env.FoldOpenNA_m121D.of_realState_m126D hinvΩ.realState_m68D).toM116C
        Value.actLiftContentKept_m126D hinvΩ.realState_m68D).toM113C_m116C hinvΩ.realState_m68D
        (BC.forgetReplayStruct_m117C hinvΩ.realState_m68D.1.declsWf)
        (BC.coreReplayWF_m117C hinvΩ.realState_m68D.1.declsWf)).toAt_m113C hinvΩ.realState_m68D)
    (fun Ω hinvΩ _ _ => hAF Ω hinvΩ.realState_m68D) (fun Ω hinvΩ _ _ => ?_) hinv
  intro i x root P a u hi hb ha hsp hun hdrop
  obtain ⟨Q₀, R', rfl, hd⟩ := hdrop.toAt_m382B
  exact hall (R'.length + 1) Ω hinvΩ.realState_m68D i x root Q₀ R' a u hi hb ha hsp hun
    (Nat.lt_succ_self _) hd

end BorrowCheck.LLBCA

end
