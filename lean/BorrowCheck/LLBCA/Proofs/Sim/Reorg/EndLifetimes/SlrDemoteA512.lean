module

public import BorrowCheck.LLBCA.Proofs.Sim.Reorg.EndLifetimes.SlrDemote453
public import BorrowCheck.LLBCA.Proofs.Sim.Reorg.EndLifetimes.SlrStepA512
public import BorrowCheck.LLBCA.Proofs.Sim.Reorg.EndLifetimes.SlrFactsW561

/-!
# SLR-DEMOTE inside activated content: the step's facts and its existence (round m512A)

`reports/bc3-wA-m512.md`. The Reorg-Subtype of `Env.ExitWrapVStepSlrA_m512A` (m453B's leaf
`Subtype.slrDemote_m453B` at `Ω.loanSet`, lifted along the content's loan spine by
`Subtype.write_spine_at_m109C`, through the activated node by `Subtype.actSet` with the new content's
re-check, and along the folded spine by `Subtype.congr_of_toBC_eq_at_m109C` — the route of the walk's
AWc, `Env.ExitWrapDRStepActC_m419I.reorg`), the preservation facts (the twin of
`Env.ExitWrapVStepSlr_m453B.facts`: every write-level carry of m453B is generic in the position; the
pin premises by `Env.EndPinPremises.containerWrite`), the facts of either arm
(`Env.ExitWrapVStepSlrG_m512A.facts`), and the step from its data (`Env.ExitWrapVStepSlrA_m512A.exists_m512A`).
-/

@[expose] public section

namespace BorrowCheck.LLBCA

/-- **SLR-DEMOTE in activated content is a `Reorg-Subtype`** keeping the structural invariants and
    the BC view. -/
theorem Env.ExitWrapVStepSlrA_m512A.reorg {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : BC.LftCtx}
    {Ω Ω' : Env} (hwf : Env.WellFormedAndLive D Δ Γ Ω) (hhw : Env.HiddenWf Γ Ω)
    (hacyc : Ω.BorrowDepAcyclic) (hcc : Ω.ClosedCycles) (h : Env.ExitWrapVStepSlrA_m512A D Δ Γ Ω Ω') :
    Reorg D Δ Γ Ω Γ Ω' ∧ Env.WellFormedAndLive D Δ Γ Ω' ∧ Ω'.BorrowDepAcyclic ∧
      Ω'.ClosedCycles ∧ Ω'.toBC = Ω.toBC ∧
      RetargetedBindings D Δ Γ Ω Ω.loanSet Ω.bindings Ω'.bindings ∧
      Ω'.hidden = Ω.hidden ∧ Ω'.anchors = Ω.anchors := by
  obtain ⟨i, x, root, out, Q, u₀, c, c', τ_s, P, ℓn, ℓ, a₀, b₀, a, b, γ, τ_p, τ_f, τs_f, v_c,
    v'_c, vis, hget, -, hQ, hrK, hwK, hs, hc, hwfK, hP, hrN, hwP, hfr, hfr', -, hcs, hseq, hfg,
    hsub, hvis, hxwf, hxal, hanc, hre, -, rfl⟩ := h
  obtain ⟨hrAll, hwAll, -, -, -⟩ := Env.ActNormStep.readWrite hrK hwK hs hc hrN hwP
  have hD : D.WellFormed := hwf.declsWf
  set Γh := Env.hctx Γ Ω
  set ΑK := Value.alphaAt Γh ∅ root Q
  have hmem : (BC.Binder.named x, root) ∈ Ω.bindings := List.mem_of_getElem? hget
  have hl : Ω.lookup i = some root := by simp [Env.lookup, hget]
  have hrootRead : EnvRead Ω ⟨i, []⟩ root := .base hl (.base rfl rfl)
  have hwfRoot := hwf.bindingsWf _ hmem
  have halRoot : root.AllValidLifetimes Γh := hwf.allLive_read_hctx hrootRead
  have hHL : root.HiddenLive Γh := fun η hη =>
    (Env.hctx_live_mem_iff Γ Ω η).mpr (.inr (hrootRead.hidden_subset η hη))
  have hrf : EnvRead Ω ⟨i, Q ++ [.loan]⟩ c :=
    EnvRead.append (EnvRead.base (π := ⟨i, Q⟩) hl hrK) (Read.cons_iff.mpr ⟨c, hc, .base rfl rfl⟩)
  have hHLf : c.HiddenLive Γh := fun η hη =>
    (Env.hctx_live_mem_iff Γ Ω η).mpr (.inr (hrf.hidden_subset η hη))
  have hwff : c.WellFormed D Δ Γh ΑK := Value.actStored_wellFormed hs hc hwfK
  have hleaf := Subtype.slrDemote_m453B hfr hfr' hcs hseq hfg hsub hvis
  have hsubf : Subtype D Δ Γh ΑK Ω.loanSet c c' :=
    Subtype.write_spine_at_m109C hD P hP (fun h => by cases h) hwff hrN hwP hrf.loanSet_subset hleaf
  have hwff' : c'.WellFormed D Δ Γh ΑK :=
    hwP.wellFormed_strict hwff (hwff.subtype (hHL := hHLf) hD hsubf) hxwf
  have hwfK' : (u₀.actSet c').WellFormed D Δ Γh ΑK := Value.WellFormed.actSet hs hwfK hwff' hre
  have hto : (u₀.actSet c').toBC = u₀.toBC := Value.actStored_toBC hs c'
  have hs' : Subtype D Δ Γh ∅ Ω.loanSet root out :=
    Subtype.congr_of_toBC_eq_at_m109C hD Q hQ hrK hwK hto hwfRoot.to_allowDead
      hrootRead.loanSet_subset (Subtype.actSet hs hc hwfK hsubf hre)
  have hwfOut := hwK.wellFormed_strict hwfRoot (hwfRoot.subtype (hHL := hHL) hD hs') hwfK'
  have halOut := halRoot.write hwAll hxal
  obtain ⟨hmbOut, hsbOut⟩ := hs'.linked (hwf.mutBorrowLinked_hctx_of_envRead hrootRead)
    (hwf.sharedBorrowLinked_hctx_of_envRead hrootRead)
  have hbot : PathElem.bot ∉ Q ++ .loan :: P := by
    simp only [List.mem_append, List.mem_cons, reduceCtorEq, false_or, not_or]
    exact ⟨hQ.var_bot_not_mem.2, (Value.LoanSpineAlong.foldedSpine P hP).var_bot_not_mem.2⟩
  have hAD : ∀ Γa : BC.LftCtx,
      (Value.resLoan true ℓ a₀ a τ_p v_c vis b₀ b τ_f τs_f).AnchorsDead Γa := fun _ =>
    Read.anchorsDead_of_binding hhw hmem hrAll hbot
  have hb := RetargetedBindings.updateNamed hwf hget rfl hs' halOut hwfOut hmbOut hsbOut
    (Value.ACKept.of_anchors (hwAll.anchors_of_anchors hrAll (hanc hAD)))
  have hwf' := hb.wellFormedAndLive_of_hidden_eq hD (hwf.mono_allowDead)
  have hvv := Env.VariantsValid.update_of_hiddenWf_m637 hwf'.allLive hhw hget hb.hidden_eq
    (hwK.toBC_congr hrK hto)
  exact ⟨Reorg.single (DirectReorg.subtype rfl (hb.envSubtype (Env.frames_update _ _ _).symm)
      hwf'.allLive hvv),
    hwf', hb.borrowDepAcyclic hD hwf.toWellFormed hwf'.toWellFormed hacyc,
    hcc.update_subtype hl hs', Env.toBC_update_of_toBC hl (hwK.toBC_congr hrK hto),
    hb, hb.hidden_eq, hb.anchors_eq⟩

/-- **SLR-DEMOTE in activated content keeps `sim_inv` with pins pending and the End-exit carries**
    (the twin of `Env.ExitWrapVStepSlr_m453B.facts`: the write-level carries are m453B's, at the
    position `Q ++ loan :: P`; the pin premises by `Env.EndPinPremises.containerWrite`). -/
theorem Env.ExitWrapVStepSlrA_m512A.facts {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : BC.LftCtx}
    {Ω Ω' : Env} (hinv : Env.SimInvariantPending D Δ Γ Ω) (hpre : Env.EndPinPremises D Δ Γ Ω)
    (h : Env.ExitWrapVStepSlrA_m512A D Δ Γ Ω Ω') :
    Reorg D Δ Γ Ω Γ Ω' ∧ Env.SimInvariantPending D Δ Γ Ω' ∧ Env.EndPinPremises D Δ Γ Ω' ∧
      Ω'.toBC = Ω.toBC ∧ Call.FrameTransport Ω.outFrames Ω'.outFrames ∧
      Ω'.hidden = Ω.hidden ∧ Ω'.anchors = Ω.anchors ∧
      (∀ {ρ : Path} {name : String} {w : Value},
        EnvRead Ω' ρ (.var name w) → ∃ ρ', EnvRead Ω ρ' (.var name w)) ∧
      (Env.ExitKit D Δ Γ Ω → Env.ExitKit D Δ Γ Ω') ∧
      (∀ S, Env.ArlDeadRegionProtOn S Γ Ω → Env.ArlDeadRegionProtOn S Γ Ω') ∧
      (∀ L Φ : Nat → Finset Lifetime, (∀ k a, a ∈ L k → a ∈ Γ.frozen) →
        Call.Env.KillCarry D Δ L Φ Γ Ω Γ Ω') ∧
      ∀ L Φ : Nat → Finset Lifetime,
        Env.TrackedUncrossable D L Φ Ω → Env.TrackedUncrossable D L Φ Ω' := by
  have hwf : Env.WellFormedAndLive D Δ Γ Ω := by
    simpa only [Env.consAnonList_nil] using hinv.core.wellFormedAndLive
  have hhw : Env.HiddenWf Γ Ω := hinv.hiddenWf
  obtain ⟨hr, -, -, -, hto, hb, hh, ha⟩ :=
    h.reorg hwf hhw hinv.borrowDepAcyclic hinv.closedCycles
  obtain ⟨i, x, root, out, Q, u₀, c, c', τ_s, P, ℓn, ℓ, a₀, b₀, a, b, γ, τ_p, τ_f, τs_f, v_c,
    v'_c, vis, hget, hi, hQ, hrK, hwK, hs, hc, -, hP, hrN, hwP, -, -, hhs, -, -, -, -, -, -, -,
    hanc, -, hcf, rfl⟩ := h
  obtain ⟨hrAll, hwAll, -, -, -⟩ := Env.ActNormStep.readWrite hrK hwK hs hc hrN hwP
  have hl : Ω.lookup i = some root := by simp [Env.lookup, hget]
  have hmem : (BC.Binder.named x, root) ∈ Ω.bindings := List.mem_of_getElem? hget
  have hto' : out.toBC = root.toBC := hwK.toBC_congr hrK (Value.actStored_toBC hs c')
  have hPf : c.FoldedSpineAlong P := Value.LoanSpineAlong.foldedSpine P hP
  have hres : root.ResKept out := Write.resKept_of_kept hwAll hrAll fun r hr' => by
    simp only [Value.resFalseLoans, Bool.false_eq_true, ↓reduceIte, List.nil_append,
      List.singleton_append, List.mem_cons] at hr' ⊢
    exact .inr (hhs.resKept r hr')
  have hcore := (Env.RetargetFacts.updateCur hhw hinv.outerRevealedCovered hget hi hb hh hto'
    hres).simInvariantCore hinv.toCore
  have hout : (Ω.update i out).outFrames = Ω.outFrames := Env.outFrames_update_of_lt Ω i out hi
  have hEr : EnvRead Ω ⟨i, Q ++ .loan :: P⟩ (.resLoan true ℓ a₀ a τ_p v_c vis b₀ b τ_f τs_f) :=
    .base hl hrAll
  have hew : EnvWrite Ω ⟨i, Q ++ .loan :: P⟩
      (.shrLoan true ℓn γ (.resLoan false ℓ a₀ none τ_p v'_c vis b₀ b τ_f τs_f))
      (Ω.update i out) := .base hl hwAll rfl
  have hK : Env.hctx Γ (Ω.update i out) = Env.hctx Γ Ω :=
    Env.hctx_congr (fun z => by rw [hh]) fun q => by rw [ha]
  have hP' : Env.prot Γ (Ω.update i out) = Env.prot Γ Ω :=
    Env.prot_congr_perm rfl fun q => by rw [ha]
  have hvar : PathElem.var ∉ Q ++ .loan :: P := by
    simp only [List.mem_append, List.mem_cons, reduceCtorEq, false_or, not_or]
    exact ⟨hQ.var_bot_not_mem.1, hPf.var_bot_not_mem.1⟩
  have hbot : PathElem.bot ∉ Q ++ .loan :: P := by
    simp only [List.mem_append, List.mem_cons, reduceCtorEq, false_or, not_or]
    exact ⟨hQ.var_bot_not_mem.2, hPf.var_bot_not_mem.2⟩
  have hADu : ∀ Γa : BC.LftCtx, (Value.resLoan true ℓ a₀ a τ_p v_c vis b₀ b τ_f τs_f).AnchorsDead Γa :=
    fun _ => Read.anchorsDead_of_binding hhw hmem hrAll hbot
  have hAD : ∀ Γa : BC.LftCtx,
      (Value.shrLoan true ℓn γ (.resLoan false ℓ a₀ none τ_p v'_c vis b₀ b τ_f τs_f)).AnchorsDead
        Γa := fun Γa => (hanc hADu (Γa := Γa)).1 (hADu Γa)
  /- FKS v2 across the write: every crossed borrow is classified by (CF) -/
  have hnvπ : ¬ Ω.VisiblePath ⟨i, Q ++ .loan :: P⟩ := by
    rintro ⟨x', v, hv, hvis⟩
    change Ω.bindings[i]? = _ at hv
    rw [hget] at hv
    obtain ⟨-, rfl⟩ := Prod.mk.inj (Option.some.inj hv)
    exact Value.notVisible_act_m437A hrK hs _ _ hvis
  have hcross : ∀ (q : Path) (P₂ : PathElems) (ℓ' : LoanId) (α₀' : Lifetime)
      (α' : Option Lifetime) (τ0 τp : BC.Ty) (w w' : Value),
      EnvRead Ω q (.mutBorrow ℓ' α₀' α' τ0 τp w) →
      (⟨i, Q ++ .loan :: P⟩ : Path) = q ++ (PathElem.deref :: P₂) →
      Write w P₂ (.shrLoan true ℓn γ (.resLoan false ℓ a₀ none τ_p v'_c vis b₀ b τ_f τs_f)) w' →
        w'.toBC = w.toBC ∨ (¬ Env.FksSubject Γ Ω q α₀' ∧
          (¬ Ω.OutsideCurFrame q ∨ Value.CrossTransfer D Δ (Env.hctx Γ Ω) w w' τp)) ∨
        (¬ Ω.OutsideCurFrame q ∧ Ω.InsideFoldedHidingChain q α₀') := by
    intro q P₂ ℓ' α₀' α' τ0 τp w w' hxq hq _
    have hqcur : ¬ Ω.OutsideCurFrame q := by
      unfold Env.OutsideCurFrame
      rw [show q.pos = i from (congrArg Path.pos hq).symm]
      omega
    rcases hcf.cross_m350B hq (List.cons_ne_nil _ _) hxq hqcur with ⟨h₁, h₂⟩ | hic
    · exact .inr (.inl ⟨h₁, .inl h₂⟩)
    · exact .inr (.inr ⟨hqcur, hic⟩)
  have hres₁ := hinv.frozenKillSteps2.real.slrWrite_m453B hhs hEr hew hh ha hnvπ hcross
  have hKv : ∀ e, (u₀.actSet c').visibleChildAt e = none := fun e => by
    cases u₀ with
    | activatedResBorrow => simp [Value.actSet, Value.visibleChildAt]
    | activatedResLoan => simp [Value.actSet, Value.visibleChildAt]
    | _ => simp [Value.actStored] at hs
  refine ⟨hr, hcore.toPending hres₁.1.v1 (.ofReal hres₁),
    hpre.containerWrite hget hrK hwK (Value.actStored_toBC hs c') hKv hh ha,
    Env.toBC_update_of_toBC hl hto', Call.FrameTransport.of_outFrames_eq hout, hh, ha,
    fun hx => EnvWrite.slr_var_back_m453B hhs hEr hew hvar hx,
    fun hk => (Env.ExitKitRest.slrWrite_m453B ⟨hk.pmbAnchorsHidden, hk.phiFoldExists⟩ hhs hEr hew
      hK hAD).toExitKit,
    fun S hS => hS.of_write2_m453B hEr hew Value.slr_pin_m453B
      (fun _ _ _ _ _ _ he => by cases he) (fun _ _ _ _ _ _ he => by cases he) hK hh hP',
    fun L Φ _ => Call.Env.KillCarry.of_outFrames_eq hout (fun a h => by rwa [hh] at h)
      (fun p hp => by rwa [ha])
      (Env.hctx_up_of_sub (Finset.Subset.refl _) (fun a ha' => .inl (by rwa [hh]))
        (fun _ _ hl hnh => ⟨hl, fun h' => hnh (by rwa [hh] at h')⟩)),
    fun L Φ hP3 => hP3.update_cur_m453B hget hi⟩

/-- **SLR-DEMOTE (either container) keeps `sim_inv` with pins pending and the End-exit carries.** -/
theorem Env.ExitWrapVStepSlrG_m512A.facts {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : BC.LftCtx}
    {Ω Ω' : Env} (hinv : Env.SimInvariantPending D Δ Γ Ω) (hpre : Env.EndPinPremises D Δ Γ Ω)
    (h : Env.ExitWrapVStepSlrG_m512A D Δ Γ Ω Ω') :
    Reorg D Δ Γ Ω Γ Ω' ∧ Env.SimInvariantPending D Δ Γ Ω' ∧ Env.EndPinPremises D Δ Γ Ω' ∧
      Ω'.toBC = Ω.toBC ∧ Call.FrameTransport Ω.outFrames Ω'.outFrames ∧
      Ω'.hidden = Ω.hidden ∧ Ω'.anchors = Ω.anchors ∧
      (∀ {ρ : Path} {name : String} {w : Value},
        EnvRead Ω' ρ (.var name w) → ∃ ρ', EnvRead Ω ρ' (.var name w)) ∧
      (Env.ExitKit D Δ Γ Ω → Env.ExitKit D Δ Γ Ω') ∧
      (∀ S, Env.ArlDeadRegionProtOn S Γ Ω → Env.ArlDeadRegionProtOn S Γ Ω') ∧
      (∀ L Φ : Nat → Finset Lifetime, (∀ k a, a ∈ L k → a ∈ Γ.frozen) →
        Call.Env.KillCarry D Δ L Φ Γ Ω Γ Ω') ∧
      ∀ L Φ : Nat → Finset Lifetime,
        Env.TrackedUncrossable D L Φ Ω → Env.TrackedUncrossable D L Φ Ω' := by
  rcases h with h | h | h
  · exact h.facts hinv hpre
  · exact h.facts hinv hpre
  · exact h.facts hinv hpre

/-- **SLR-DEMOTE in activated content exists from its data** (the twin of `Env.slrData_m453B` /
    `Env.ExitWrapVStepSlr_m453B.exists_m453B`): in a current-frame binding, an activated reserved node
    `u₀` at a folded spine `Q`, a live reservation at a loan spine `P` of its content `c`, a valid `γ`,
    covered hides of the current at the enlarged filtered index, the hidden current forgettable inside
    and below the promise at `∅`, the new content re-checked against `u₀`'s stored type, and (CF) at
    the position. -/
theorem Env.ExitWrapVStepSlrA_m512A.exists_m512A {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : BC.LftCtx}
    {Ω : Env} (hwf : Env.WellFormedAndLive D Δ Γ Ω) {i : Nat} {x : String} {root : Value}
    {Q : PathElems} {u₀ c : Value} {τ_s : BC.Ty} {P : PathElems} {ℓ : LoanId} {a₀ b₀ : Lifetime}
    {a b γ : Option Lifetime} {τ_p τ_f : BC.Ty} {τs_f : List BC.Ty} {v_c v'_c : Value}
    {vis : Bool}
    (hget : Ω.bindings[i]? = some (.named x, root)) (hi : i < Ω.curFrame.bindings.length)
    (hQ : root.FoldedSpineAlong Q) (hrK : Read root Q u₀) (hs : u₀.actStored = some τ_s)
    (hc : u₀.childAt .loan = some c) (hP : c.LoanSpineAlong false P)
    (hrN : Read c P (.resLoan true ℓ a₀ a τ_p v_c vis b₀ b τ_f τs_f))
    (hγ : BC.LftValid (Env.hctx Γ Ω) γ)
    (hhs : Value.HidesCov_m453B (Env.hctx Γ Ω) (BC.LftSet.filterLe (Env.hctx Γ Ω) (some a₀)
      (insert γ (Value.alphaAt (Env.hctx Γ Ω) (Value.alphaAt (Env.hctx Γ Ω) ∅ root Q) c P)))
      v_c v'_c)
    (hfg : Forgettable D Δ (Env.hctx Γ Ω) ∅ true v'_c)
    (hsub : BC.Subtype D Δ.toBC (Env.hctx Γ Ω) ∅ v'_c.toBC τ_p)
    (hre : ∀ (ℓn : LoanId) (c' : Value),
      Write c P (.shrLoan true ℓn γ (.resLoan false ℓ a₀ none τ_p v'_c vis b₀ b τ_f τs_f)) c' →
      BC.Subtype D Δ.toBC (Env.hctx Γ Ω) (Value.alphaAt (Env.hctx Γ Ω) ∅ root Q) c'.toBC τ_s)
    (hcf : Env.CrossNonSubj_m230I Γ Ω ⟨i, Q ++ .loan :: P⟩) :
    ∃ out, Env.ExitWrapVStepSlrA_m512A D Δ Γ Ω (Ω.update i out) := by
  have hD : D.WellFormed := hwf.declsWf
  set Γh := Env.hctx Γ Ω
  set ΑN := Value.alphaAt Γh (Value.alphaAt Γh ∅ root Q) c P
  have hmem : (BC.Binder.named x, root) ∈ Ω.bindings := List.mem_of_getElem? hget
  have hl : Ω.lookup i = some root := by simp [Env.lookup, hget]
  have hwfK := Value.WellFormed.read_at_spine hrK (hwf.bindingsWf _ hmem) hQ
  have hwff := Value.actStored_wellFormed hs hc hwfK
  have hwfu := Value.WellFormed.read_at_spine hrN hwff (Value.LoanSpineAlong.foldedSpine P hP)
  have hrc₀ : Read c P (.resLoan true ℓ a₀ a τ_p v_c vis b₀ b τ_f τs_f) := hrN
  have hrAll : Read root (Q ++ .loan :: P) (.resLoan true ℓ a₀ a τ_p v_c vis b₀ b τ_f τs_f) :=
    hrK.append (Read.cons_iff.mpr ⟨c, hc, hrc₀⟩)
  have hEr : EnvRead Ω ⟨i, Q ++ .loan :: P⟩ (.resLoan true ℓ a₀ a τ_p v_c vis b₀ b τ_f τs_f) :=
    .base hl hrAll
  have hrc : EnvRead Ω ⟨i, (Q ++ .loan :: P) ++ [.loan]⟩ v_c :=
    EnvRead.append hEr (Read.cons_iff.mpr ⟨v_c, rfl, .base rfl rfl⟩)
  have hHLc : v_c.HiddenLive Γh := fun η hη =>
    (Env.hctx_live_mem_iff Γ Ω η).mpr (.inr (hrc.hidden_subset η hη))
  obtain ⟨h1, h2, h3, hvc, -, hcp, hseq, -, hvis, h10, h11, h12⟩ := hwfu
  have hsubF : BC.LftSet.filterLe Γh (some a₀) ΑN ⊆
      BC.LftSet.filterLe Γh (some a₀) (insert γ ΑN) := fun β hβ => by
    rw [BC.LftSet.mem_filterLe] at hβ ⊢
    obtain ⟨h₁, h₂, γ'', hγ'', h₃⟩ := hβ
    exact ⟨h₁, h₂, γ'', Finset.mem_insert_of_mem hγ'', h₃⟩
  obtain ⟨hwf'c, -, -, hsc⟩ := hhs.facts hD (hvc.mono_alpha hsubF) hHLc
  obtain ⟨ℓn, hℓn⟩ := exists_freshLoanSet
    (Ω.loanSet ∪ (Value.resLoan true ℓ a₀ a τ_p v_c vis b₀ b τ_f τs_f).loanSet)
  have hfr : ℓn ∉ Ω.loanSet := fun h => hℓn (Finset.mem_union_left _ h)
  have hfr' : ℓn ∉ (Value.resLoan true ℓ a₀ a τ_p v_c vis b₀ b τ_f τs_f).loanSet := fun h =>
    hℓn (Finset.mem_union_right _ h)
  have hcΛ : v_c.loanSet ⊆ insert ℓ (insert ℓn Ω.loanSet) := fun ℓ' h =>
    Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (hrc.loanSet_subset h))
  have hseq' : subtypeSequence D Δ Γh (insert γ ΑN) τ_f τs_f :=
    hseq.relax_alpha fun β hβ => ⟨β, Finset.mem_insert_of_mem hβ, BC.LftLe.refl⟩
  obtain ⟨c', hwP⟩ := read_write_exists hrN
    (.shrLoan true ℓn γ (.resLoan false ℓ a₀ none τ_p v'_c vis b₀ b τ_f τs_f))
  obtain ⟨out, hwK⟩ := read_write_exists hrK (u₀.actSet c')
  have hal : (Value.resLoan true ℓ a₀ a τ_p v_c vis b₀ b τ_f τs_f).AllValidLifetimes Γh :=
    (hwf.allLive_read_hctx (EnvRead.base (π := ⟨i, []⟩) hl (.base rfl rfl))).read hrAll
  have hhs' := hhs.toHides
  have halc' : v'_c.AllValidLifetimes Γh := by
    obtain ⟨-, -, -, -, halc, -⟩ := hal
    exact hhs'.allValid_m453B halc
  refine ⟨out, i, x, root, out, Q, u₀, c, c', τ_s, P, ℓn, ℓ, a₀, b₀, a, b, γ, τ_p, τ_f, τs_f,
    v_c, v'_c, vis, hget, hi, hQ, hrK, hwK, hs, hc, hwfK, hP, hrN, hwP, hfr, hfr', hhs',
    hsc _ hcΛ, hseq', hfg, hsub, hvis, ?_, ?_, ?_, hre ℓn c' hwP, hcf, rfl⟩
  · -- the new node's well-formedness at the node's index
    refine ⟨fun h => absurd h (by decide), ?_⟩
    simp only [if_true]
    exact ⟨.deadLe (.emptyDead rfl), h2, h3, hwf'c,
      BC.Subtype.toCompat_target hD hsub h10, hcp, hseq',
      fun _ => ⟨.emptyDead rfl, hsub, hfg⟩, hvis, h10, h11, h12⟩
  · obtain ⟨ha₀, -, hb₀, hb, -, hτp, hτf, hτs⟩ := hal
    exact ⟨hγ, ha₀, .inl rfl, hb₀, hb, halc', hτp, hτf, hτs⟩
  · intro _ Γa
    have hAD : ∀ (Γb : BC.LftCtx) {c c' : Value}, Value.Hides_m453B c c' →
        (c.AnchorsDead Γb → c'.AnchorsDead Γb) ∧ (c.AnchorsContained Γb → c'.AnchorsContained Γb) := by
      intro Γb c c' hcc
      induction hcc with
      | refl => exact ⟨id, id⟩
      | tail _ h₁ ih =>
          obtain ⟨S, ℓ', β, w, -, -, hr', hw'⟩ := h₁
          have := hw'.anchors_of_anchors (Γa := Γb) hr' fun {Γa'} => ⟨id, id⟩
          exact ⟨fun h => this.1 (ih.1 h), fun h => this.2 (ih.2 h)⟩
    exact ⟨fun h => (hAD Γa hhs').1 h, fun h => ⟨(hAD _ hhs').1 h.1, (hAD Γa hhs').2 h.2⟩⟩

/-- **The hidden current's LLBCα forgettability from its BC forgettability** (round m512A): the
    current is well formed at the reservation's current index, so its covered hides are well formed
    at the enlarged filtered index (`Value.HidesCov_m453B.facts`), valid, with live hidden lifetimes
    and dead anchors (the binding's), hence `Forgettable.of_toBC_inside_folds` (the forgettability
    index `∅` is inert inside an indirection). -/
theorem Env.slrA_forg_m512A {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : BC.LftCtx}
    {Ω : Env} (hwf : Env.WellFormedAndLive D Δ Γ Ω) (hhw : Env.HiddenWf Γ Ω) {i : Nat} {x : String}
    {root : Value} {Q : PathElems} {u₀ c : Value} {τ_s : BC.Ty} {P : PathElems} {ℓ : LoanId}
    {a₀ b₀ : Lifetime} {a b γ : Option Lifetime} {τ_p τ_f : BC.Ty} {τs_f : List BC.Ty}
    {v_c v'_c : Value} {vis : Bool}
    (hget : Ω.bindings[i]? = some (.named x, root))
    (hQ : root.FoldedSpineAlong Q) (hrK : Read root Q u₀) (hs : u₀.actStored = some τ_s)
    (hc : u₀.childAt .loan = some c) (hP : c.LoanSpineAlong false P)
    (hrN : Read c P (.resLoan true ℓ a₀ a τ_p v_c vis b₀ b τ_f τs_f))
    (hhs : Value.HidesCov_m453B (Env.hctx Γ Ω) (BC.LftSet.filterLe (Env.hctx Γ Ω) (some a₀)
      (insert γ (Value.alphaAt (Env.hctx Γ Ω) (Value.alphaAt (Env.hctx Γ Ω) ∅ root Q) c P)))
      v_c v'_c)
    (hfg : BC.Forgettable D Δ.toBC (Env.hctx Γ Ω) ∅ true v'_c.toBC) :
    Forgettable D Δ (Env.hctx Γ Ω) ∅ true v'_c := by
  have hD : D.WellFormed := hwf.declsWf
  set Γh := Env.hctx Γ Ω
  set ΑN := Value.alphaAt Γh (Value.alphaAt Γh ∅ root Q) c P
  have hmem : (BC.Binder.named x, root) ∈ Ω.bindings := List.mem_of_getElem? hget
  have hl : Ω.lookup i = some root := by simp [Env.lookup, hget]
  have hwfK := Value.WellFormed.read_at_spine hrK (hwf.bindingsWf _ hmem) hQ
  have hwff := Value.actStored_wellFormed hs hc hwfK
  have hwfu := Value.WellFormed.read_at_spine hrN hwff (Value.LoanSpineAlong.foldedSpine P hP)
  have hrvc : Read root (Q ++ .loan :: (P ++ [.loan])) v_c :=
    hrK.append (Read.cons_iff.mpr ⟨c, hc, hrN.append (Read.cons_iff.mpr ⟨v_c, rfl, .base rfl rfl⟩)⟩)
  have hrc : EnvRead Ω ⟨i, Q ++ .loan :: (P ++ [.loan])⟩ v_c := .base hl hrvc
  have hHLc : v_c.HiddenLive Γh := fun η hη =>
    (Env.hctx_live_mem_iff Γ Ω η).mpr (.inr (hrc.hidden_subset η hη))
  have hPf : c.FoldedSpineAlong P := Value.LoanSpineAlong.foldedSpine P hP
  have hbot : PathElem.bot ∉ Q ++ .loan :: (P ++ [.loan]) := by
    simp only [List.mem_append, List.mem_cons, reduceCtorEq, false_or, not_or]
    exact ⟨hQ.var_bot_not_mem.2, hPf.var_bot_not_mem.2, List.not_mem_nil⟩
  have hADc : ∀ Γb : BC.LftCtx, v_c.AnchorsDead Γb := fun _ =>
    Read.anchorsDead_of_binding hhw hmem hrvc hbot
  obtain ⟨-, -, -, hvc, -⟩ := hwfu
  have hsubF : BC.LftSet.filterLe Γh (some a₀) ΑN ⊆
      BC.LftSet.filterLe Γh (some a₀) (insert γ ΑN) := fun β hβ => by
    rw [BC.LftSet.mem_filterLe] at hβ ⊢
    obtain ⟨h₁, h₂, γ'', hγ'', h₃⟩ := hβ
    exact ⟨h₁, h₂, γ'', Finset.mem_insert_of_mem hγ'', h₃⟩
  obtain ⟨hwf'c, hHL'c, -, -⟩ := hhs.facts hD (hvc.mono_alpha hsubF) hHLc
  have hal : (Value.resLoan true ℓ a₀ a τ_p v_c vis b₀ b τ_f τs_f).AllValidLifetimes Γh :=
    (hwf.allLive_read_hctx (EnvRead.base (π := ⟨i, []⟩) hl (.base rfl rfl))).read
      (hrK.append (Read.cons_iff.mpr ⟨c, hc, hrN⟩))
  have hhs' := hhs.toHides
  have halc' : v'_c.AllValidLifetimes Γh := by
    obtain ⟨-, -, -, -, halc, -⟩ := hal
    exact hhs'.allValid_m453B halc
  have hAD' : v'_c.AnchorsDead Γh := by
    have hkeep : ∀ {c₁ c₂ : Value}, Value.Hides_m453B c₁ c₂ → c₁.AnchorsDead Γh →
        c₂.AnchorsDead Γh := by
      intro c₁ c₂ hcc
      induction hcc with
      | refl => exact id
      | tail _ h₁ ih =>
          obtain ⟨S, ℓ', β, w, -, -, hr', hw'⟩ := h₁
          have := hw'.anchors_of_anchors (Γa := Γh) hr' fun {Γa'} => ⟨id, id⟩
          exact fun h => this.1 (ih h)
    exact hkeep hhs' (hADc Γh)
  exact Forgettable.of_toBC_inside_folds hD hwf'c halc' rfl hfg hHL'c
    (Value.FoldsOk.of_anchorsDead hAD' hHL'c)

end BorrowCheck.LLBCA

end
