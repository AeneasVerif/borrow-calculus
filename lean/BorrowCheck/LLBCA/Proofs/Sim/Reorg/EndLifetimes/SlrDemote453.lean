module

public import BorrowCheck.LLBCA.Proofs.Sim.Reorg.EndLifetimes.SlrStep453
public import BorrowCheck.LLBCA.Proofs.Sim.Reorg.EndLifetimes.Cleanup.SubtypeAtLoanSet

/-!
# SLR-DEMOTE: the step's facts (round m453B)

`reports/bc3-wB-m453.md`. The Reorg-Subtype (`Env.ExitWrapVStepSlr_m453B.reorg`, m448I's scratch
`Env.FoldSLRDemoteStep_m448I.reorg` with the hides), the measure (`rlTrueCount` drops), and the
preservation facts of the walk's terminal outcome (`Env.ExitWrapVStepSlr_m453B.facts`, the twin of
`Env.ExitWrapVStepFld_m350B.facts`).
-/

@[expose] public section

namespace BorrowCheck.LLBCA

/-! ### The Reorg-Subtype and the measure -/

/-- **The SLR-DEMOTE leaf** (round m448I, `Tests/M448ISLRScratch.lean`): Subtype-SharedLoan-Right
    (visible, fresh `ℓn`, lifetime `γ`) above Subtype-ReservedLoan with `res' = false` (`α' = ∅`),
    the current rewritten at the filter of the ENLARGED index `insert γ Α`. -/
theorem Subtype.slrDemote_m453B {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : BC.LftCtx} {Α : BC.LftSet}
    {Λ : Finset LoanId} {ℓn ℓ : LoanId} {a₀ b₀ : Lifetime} {a b γ : Option Lifetime}
    {τ_p τ_f : BC.Ty} {τs : List BC.Ty} {v_c v'_c : Value} {vis : Bool}
    (hn : ℓn ∉ Λ) (hn' : ℓn ∉ (Value.resLoan true ℓ a₀ a τ_p v_c vis b₀ b τ_f τs).loanSet)
    (hc : Subtype D Δ Γ (BC.LftSet.filterLe Γ (some a₀) (insert γ Α)) (insert ℓ (insert ℓn Λ))
      v_c v'_c)
    (hseq : subtypeSequence D Δ Γ (insert γ Α) τ_f τs)
    (hfg : Forgettable D Δ Γ ∅ true v'_c) (hsub : BC.Subtype D Δ.toBC Γ ∅ v'_c.toBC τ_p)
    (hvis : vis = false → BC.LftDead Γ b) :
    Subtype D Δ Γ Α Λ (.resLoan true ℓ a₀ a τ_p v_c vis b₀ b τ_f τs)
      (.shrLoan true ℓn γ (.resLoan false ℓ a₀ none τ_p v'_c vis b₀ b τ_f τs)) := by
  refine .shrLoanRight rfl rfl hn hn' (fun h => by cases h) ?_
  simp only [if_true]
  exact .resLoan rfl rfl (.deadLe (.emptyDead rfl)) .refl BC.SubtypeM.refl hc (List.prefix_refl _)
    hseq (fun _ => .emptyDead rfl) (fun _ => hfg) (fun _ => hsub) hvis

/-- **SLR-DEMOTE is a `Reorg-Subtype`** keeping the structural invariants and the BC view
    (`Env.foldFieldRewrite_reorg_at_m109C` with the SLR-DEMOTE leaf at `Ω.loanSet`). -/
theorem Env.ExitWrapVStepSlr_m453B.reorg {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : BC.LftCtx}
    {Ω Ω' : Env} (hwf : Env.WellFormedAndLive D Δ Γ Ω) (hhw : Env.HiddenWf Γ Ω)
    (hacyc : Ω.BorrowDepAcyclic) (hcc : Ω.ClosedCycles) (h : Env.ExitWrapVStepSlr_m453B D Δ Γ Ω Ω') :
    Reorg D Δ Γ Ω Γ Ω' ∧ Env.WellFormedAndLive D Δ Γ Ω' ∧ Ω'.BorrowDepAcyclic ∧
      Ω'.ClosedCycles ∧ Ω'.toBC = Ω.toBC ∧
      RetargetedBindings D Δ Γ Ω Ω.loanSet Ω.bindings Ω'.bindings ∧
      Ω'.hidden = Ω.hidden ∧ Ω'.anchors = Ω.anchors := by
  obtain ⟨i, x, root, out, Q, T, n, αs, θ₀, τs, vs, ηs, ζ, φ, k, hk, P, ℓn, ℓ, a₀, b₀, a, b, γ,
    τ_p, τ_f, τs_f, v_c, v'_c, vis, f', hget, -, hQ, hrK, hwK, hwfK, hP, hrN, hwP, hfr, hfr', -, hc,
    hseq, hfg, hsub, hvis, hxwf, hxal, hanc, hre, -, rfl⟩ := h
  exact Env.foldFieldRewrite_reorg_at_m109C hwf hhw hacyc hcc hk hget hQ hrK hwK hwfK hP hrN hwP
    (Subtype.slrDemote_m453B hfr hfr' hc hseq hfg hsub hvis) hxwf hxal hanc hre

/-- **SLR-DEMOTE keeps `sim_inv` with pins pending and the End-exit carries** (the twin of
    `Env.ExitWrapVStepFld_m350B.facts`; current frame): the Reorg-Subtype step
    (`Env.ExitWrapVStepSlr_m453B.reorg`), the FKS-free core (`Env.RetargetFacts.updateCur`, the
    settled loans kept by the hides), FKS v2 across the write (`Env.FrozenKillStepsHeld2.slrWrite_m453B`,
    every crossed borrow classified by (CF)), the pin premises (`Env.EndPinPremises.foldedWrite`), the
    variable payloads (`EnvWrite.slr_var_back_m453B`), the kit (`Env.ExitKitRest.slrWrite_m453B`),
    `Env.ArlDeadRegionProtOn` (`of_write2_m453B`), the outer frames untouched (frame transport, kill
    carry, P3). -/
theorem Env.ExitWrapVStepSlr_m453B.facts {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : BC.LftCtx}
    {Ω Ω' : Env} (hinv : Env.SimInvariantPending D Δ Γ Ω) (hpre : Env.EndPinPremises D Δ Γ Ω)
    (h : Env.ExitWrapVStepSlr_m453B D Δ Γ Ω Ω') :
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
  obtain ⟨i, x, root, out, Q, T, n, αs, θ₀, τs, vs, ηs, ζ, φ, k, hk, P, ℓn, ℓ, a₀, b₀, a, b, γ,
    τ_p, τ_f, τs_f, v_c, v'_c, vis, f', hget, hi, hQ, hrK, hwK, -, hP, hrN, hwP, -, -, hhs, -,
    -, -, -, -, -, -, hanc, -, hcf, rfl⟩ := h
  have hl : Ω.lookup i = some root := by simp [Env.lookup, hget]
  have hmem : (BC.Binder.named x, root) ∈ Ω.bindings := List.mem_of_getElem? hget
  have hget' : vs[k]? = some vs[k] := List.getElem?_eq_getElem hk
  have hrAll : Read root (Q ++ .field k :: P) (.resLoan true ℓ a₀ a τ_p v_c vis b₀ b τ_f τs_f) :=
    hrK.append (.fieldAdt rfl hget' rfl hrN)
  have hwAll : Write root (Q ++ .field k :: P)
      (.shrLoan true ℓn γ (.resLoan false ℓ a₀ none τ_p v'_c vis b₀ b τ_f τs_f)) out :=
    Write.append hrK (.fieldAdt rfl hget' rfl rfl hwP) hwK
  have hto' : out.toBC = root.toBC := hwK.toBC_congr hrK (Value.toBC_wrapFoldedField k _)
  have hPf : vs[k].FoldedSpineAlong P := Value.LoanSpineAlong.foldedSpine P hP
  have hres : root.ResKept out := Write.resKept_of_kept hwAll hrAll fun r hr' => by
    simp only [Value.resFalseLoans, Bool.false_eq_true, ↓reduceIte, List.nil_append,
      List.singleton_append, List.mem_cons] at hr' ⊢
    exact .inr (hhs.resKept r hr')
  have hcore := (Env.RetargetFacts.updateCur hhw hinv.outerRevealedCovered hget hi hb hh hto'
    hres).simInvariantCore hinv.toCore
  have hout : (Ω.update i out).outFrames = Ω.outFrames := Env.outFrames_update_of_lt Ω i out hi
  have hEr : EnvRead Ω ⟨i, Q ++ .field k :: P⟩ (.resLoan true ℓ a₀ a τ_p v_c vis b₀ b τ_f τs_f) :=
    .base hl hrAll
  have hew : EnvWrite Ω ⟨i, Q ++ .field k :: P⟩
      (.shrLoan true ℓn γ (.resLoan false ℓ a₀ none τ_p v'_c vis b₀ b τ_f τs_f))
      (Ω.update i out) := .base hl hwAll rfl
  have hK : Env.hctx Γ (Ω.update i out) = Env.hctx Γ Ω :=
    Env.hctx_congr (fun z => by rw [hh]) fun q => by rw [ha]
  have hP' : Env.prot Γ (Ω.update i out) = Env.prot Γ Ω :=
    Env.prot_congr_perm rfl fun q => by rw [ha]
  have hvar : PathElem.var ∉ Q ++ .field k :: P := by
    simp only [List.mem_append, List.mem_cons, not_or]
    exact ⟨hQ.var_not_mem, by simp, hPf.var_not_mem⟩
  have hbot : PathElem.bot ∉ Q ++ .field k :: P := by
    simp only [List.mem_append, List.mem_cons, not_or]
    exact ⟨hQ.bot_not_mem', by simp, hPf.bot_not_mem'⟩
  have hADu : ∀ Γa : BC.LftCtx, (Value.resLoan true ℓ a₀ a τ_p v_c vis b₀ b τ_f τs_f).AnchorsDead Γa :=
    fun _ => Read.anchorsDead_of_binding hhw hmem hrAll hbot
  have hAD : ∀ Γa : BC.LftCtx,
      (Value.shrLoan true ℓn γ (.resLoan false ℓ a₀ none τ_p v'_c vis b₀ b τ_f τs_f)).AnchorsDead
        Γa := fun Γa => (hanc hADu (Γa := Γa)).1 (hADu Γa)
  /- FKS v2 across the write: every crossed borrow is classified by (CF) -/
  have hnvπ : ¬ Ω.VisiblePath ⟨i, Q ++ .field k :: P⟩ := by
    rintro ⟨x', v, hv, hvis⟩
    change Ω.bindings[i]? = _ at hv
    rw [hget] at hv
    obtain ⟨-, rfl⟩ := Prod.mk.inj (Option.some.inj hv)
    change root.VisibleAlong (Q ++ .field k :: P) at hvis
    have hu := ((Read.visibleAlong_append hrK _).mp hvis).2
    simp [Value.VisibleAlong] at hu
  have hcross : ∀ (q : Path) (P₂ : PathElems) (ℓ' : LoanId) (α₀' : Lifetime)
      (α' : Option Lifetime) (τ0 τp : BC.Ty) (w w' : Value),
      EnvRead Ω q (.mutBorrow ℓ' α₀' α' τ0 τp w) →
      (⟨i, Q ++ .field k :: P⟩ : Path) = q ++ (PathElem.deref :: P₂) →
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
  refine ⟨hr, hcore.toPending hres₁.1.v1 (.ofReal hres₁), hpre.foldedWrite hget hrK hwK hh ha,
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

/-! ### Existence (round m453B, R3): the step from its data -/

/-- Proof-only (round m453B): **one covered hide of SLR-DEMOTE's current**: `Value.HideOne_m453B`
    whose hidden loan's lifetime is covered by a live member of the index at its position (the
    index of the current at the enlarged filtered set `ΑC`). -/
def Value.HideCov_m453B (Γh : BC.LftCtx) (ΑC : BC.LftSet) (c c' : Value) : Prop :=
  ∃ (S : PathElems) (ℓ : LoanId) (β : Option Lifetime) (w : Value),
    c.LoanSpineAlong false S ∧
    (∀ (S₁ S₂ : PathElems) (ℓ' : LoanId) (α₀ : Lifetime) (α : Option Lifetime)
      (τ_p_0 τ_p : BC.Ty) (u : Value), S = S₁ ++ .deref :: S₂ →
        ¬ Read c S₁ (.mutBorrow ℓ' α₀ α τ_p_0 τ_p u)) ∧
    Read c S (.shrLoan true ℓ β w) ∧ Write c S (.shrLoan false ℓ β w) c' ∧
    ∃ γ' ∈ Value.alphaAt Γh ΑC c S, BC.LftLe Γh β γ' ∧ ¬ BC.LftDead Γh γ'

/-- Proof-only (round m453B): **the covered hides** (a finite sequence). -/
abbrev Value.HidesCov_m453B (Γh : BC.LftCtx) (ΑC : BC.LftSet) : Value → Value → Prop :=
  Relation.ReflTransGen (Value.HideCov_m453B Γh ΑC)

/-- The covered hides are hides. -/
theorem Value.HidesCov_m453B.toHides {Γh : BC.LftCtx} {ΑC : BC.LftSet} {c c' : Value}
    (h : Value.HidesCov_m453B Γh ΑC c c') : Value.Hides_m453B c c' := by
  induction h with
  | refl => exact .refl
  | tail _ h₁ ih =>
      obtain ⟨S, ℓ, β, w, hS, hnm, hr, hw, -⟩ := h₁
      exact ih.tail ⟨S, ℓ, β, w, hS, hnm, hr, hw⟩

/-- The hides keep the validity of the lifetimes. -/
theorem Value.Hides_m453B.allValid_m453B {Γh : BC.LftCtx} {c c' : Value}
    (h : Value.Hides_m453B c c') (hal : c.AllValidLifetimes Γh) : c'.AllValidLifetimes Γh := by
  induction h with
  | refl => exact hal
  | tail _ h₁ ih =>
      obtain ⟨S, ℓ', β, w, -, -, hr', hw'⟩ := h₁
      exact ih.write hw' (by simpa only [Value.AllValidLifetimes] using ih.read hr')

/-- **The covered hides keep well-formedness at the index, the hidden lifetimes and the loans, and
    are an LLBCα subtyping** (one Subtype-SharedLoan with `vis' = false` per hide, below the loan
    spine's congruences, `Subtype.write_spine`; composed by `Subtype.trans`). -/
theorem Value.HidesCov_m453B.facts {D : BC.DeclCtx} {Δ : TyVarCtx} {Γh : BC.LftCtx}
    {ΑC : BC.LftSet} {ad : Bool} (hD : D.WellFormed) {c c' : Value}
    (h : Value.HidesCov_m453B Γh ΑC c c') (hwf : c.WellFormed D Δ Γh ΑC ad)
    (hHL : c.HiddenLive Γh) :
    c'.WellFormed D Δ Γh ΑC ad ∧ c'.HiddenLive Γh ∧ c'.loans = c.loans ∧
      ∀ Λ, c.loanSet ⊆ Λ → Subtype D Δ Γh ΑC Λ c c' := by
  induction h with
  | refl => exact ⟨hwf, hHL, rfl, fun _ _ => .refl rfl⟩
  | @tail c₁ c₂ _ h₁ ih =>
      obtain ⟨hwf₁, hHL₁, hl₁, hs₁⟩ := ih
      obtain ⟨S, ℓ, β, w, hS, -, hr, hw, γ', hγ', hle, hlive⟩ := h₁
      have hwf₂ := Write.hideSubsumed_wellFormed hD hr hw hwf₁ ⟨γ', hγ', hle, hlive⟩ hHL₁
      have hh : _ := Write.hidden_eq hw fun r hr' => by
        obtain rfl := Read.det hr hr'
        simp only [Value.hidden]
      have hl : _ := Write.loans_eq hw fun r hr' => by
        obtain rfl := Read.det hr hr'
        simp only [Value.loans]
      refine ⟨hwf₂, fun η hη => hHL₁ η (hh ▸ hη), hl.trans hl₁, fun Λ hΛ => ?_⟩
      have hΛ₁ : c₁.loanSet ⊆ Λ := by
        unfold Value.loanSet
        rw [hl₁]
        exact hΛ
      refine Subtype.trans (hs₁ Λ hΛ) (Subtype.write_spine hD S hS (fun h => by cases h) hwf₁ hr hw
        hΛ₁ fun _ _ => .shrLoan rfl rfl BC.LftLe.refl (fun _ => .inr ⟨γ', hγ', hle⟩) (.refl rfl))
        (Finset.union_subset subset_rfl hΛ)

/-- **The data of SLR-DEMOTE** (round m453B, R3; shared with the fold pass, `Reorg/FoldPassSlr453.lean`): in a current-frame binding, a live
    reservation at a loan spine of a folded field, a live lifetime `γ` below its loan lifetime, covered
    hides of the current at the enlarged filtered index, the hidden current forgettable inside and
    below the promise at `∅`, the new field re-checked, and (CF) at the position: the step
    `Env.ExitWrapVStepSlr_m453B` exists (a fresh loan identifier, the subtyping of the current by
    `Value.HidesCov_m453B.facts`, the future sequence relaxed to the enlarged index, the new node's
    well-formedness, validity and anchors). -/
theorem Env.slrData_m453B {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : BC.LftCtx}
    {Ω : Env} (hwf : Env.WellFormedAndLive D Δ Γ Ω) {i : Nat} {x : String} {root : Value}
    {Q : PathElems} {T : String} {n : Nat} {αs : List (Option Lifetime)} {θ₀ : BC.Ty}
    {τs : List BC.Ty} {vs : List Value} {ηs : List Lifetime} {ζ : Option Lifetime} {φ : Bool}
    {k : Nat} (hk : k < vs.length) {P : PathElems} {ℓ : LoanId} {a₀ b₀ : Lifetime}
    {a b γ : Option Lifetime} {τ_p τ_f : BC.Ty} {τs_f : List BC.Ty} {v_c v'_c : Value}
    {vis : Bool}
    (hget : Ω.bindings[i]? = some (.named x, root))
    (hQ : root.FoldedSpineAlong Q)
    (hrK : Read root Q (.adt T n false (some (αs, θ₀)) τs vs ηs ζ φ))
    (hP : vs[k].LoanSpineAlong false P)
    (hrN : Read vs[k] P (.resLoan true ℓ a₀ a τ_p v_c vis b₀ b τ_f τs_f))
    (hγ : BC.LftValid (Env.hctx Γ Ω) γ)
    (hhs : Value.HidesCov_m453B (Env.hctx Γ Ω) (BC.LftSet.filterLe (Env.hctx Γ Ω) (some a₀)
      (insert γ (Value.alphaAt (Env.hctx Γ Ω) (Value.alphaAt (Env.hctx Γ Ω) ∅ root Q) vs[k] P)))
      v_c v'_c)
    (hfg : Forgettable D Δ (Env.hctx Γ Ω) ∅ true v'_c)
    (hsub : BC.Subtype D Δ.toBC (Env.hctx Γ Ω) ∅ v'_c.toBC τ_p)
    (hre : ∀ (ℓn : LoanId) (f' : Value),
      Write vs[k] P (.shrLoan true ℓn γ (.resLoan false ℓ a₀ none τ_p v'_c vis b₀ b τ_f τs_f)) f' →
      ∀ T_d, D.HasTypeDecl T T_d →
        ∀ (hk' : k < (T_d.fieldTypesExists n αs τs (ηs.map some)).length),
          BC.Subtype D Δ.toBC ((Env.hctx Γ Ω).killOpt ζ) (Value.alphaAt (Env.hctx Γ Ω) ∅ root Q)
            f'.toBC (T_d.fieldTypesExists n αs τs (ηs.map some))[k]) :
    ∃ (ℓn : LoanId) (f' out : Value),
      Write root Q (.adt T n false (some (αs, θ₀)) τs (vs.set k f') ηs ζ φ) out ∧
      (Value.adt T n false (some (αs, θ₀)) τs vs ηs ζ φ).WellFormed D Δ (Env.hctx Γ Ω)
        (Value.alphaAt (Env.hctx Γ Ω) ∅ root Q) ∧
      Write vs[k] P (.shrLoan true ℓn γ (.resLoan false ℓ a₀ none τ_p v'_c vis b₀ b τ_f τs_f)) f' ∧
      ℓn ∉ Ω.loanSet ∧ ℓn ∉ (Value.resLoan true ℓ a₀ a τ_p v_c vis b₀ b τ_f τs_f).loanSet ∧ Value.Hides_m453B v_c v'_c ∧
      Subtype D Δ (Env.hctx Γ Ω) (BC.LftSet.filterLe (Env.hctx Γ Ω) (some a₀)
        (insert γ (Value.alphaAt (Env.hctx Γ Ω) (Value.alphaAt (Env.hctx Γ Ω) ∅ root Q) vs[k] P))) (insert ℓ (insert ℓn Ω.loanSet)) v_c v'_c ∧
      subtypeSequence D Δ (Env.hctx Γ Ω) (insert γ (Value.alphaAt (Env.hctx Γ Ω) (Value.alphaAt (Env.hctx Γ Ω) ∅ root Q) vs[k] P)) τ_f τs_f ∧
      (vis = false → BC.LftDead (Env.hctx Γ Ω) b) ∧
      (Value.shrLoan true ℓn γ (.resLoan false ℓ a₀ none τ_p v'_c vis b₀ b τ_f τs_f)).WellFormed D Δ (Env.hctx Γ Ω) (Value.alphaAt (Env.hctx Γ Ω) (Value.alphaAt (Env.hctx Γ Ω) ∅ root Q) vs[k] P) ∧
      (Value.shrLoan true ℓn γ (.resLoan false ℓ a₀ none τ_p v'_c vis b₀ b τ_f τs_f)).AllValidLifetimes (Env.hctx Γ Ω) ∧
      ((∀ Γa : BC.LftCtx, (Value.resLoan true ℓ a₀ a τ_p v_c vis b₀ b τ_f τs_f).AnchorsDead Γa) → ∀ {Γa : BC.LftCtx},
        ((Value.resLoan true ℓ a₀ a τ_p v_c vis b₀ b τ_f τs_f).AnchorsDead Γa → (Value.shrLoan true ℓn γ (.resLoan false ℓ a₀ none τ_p v'_c vis b₀ b τ_f τs_f)).AnchorsDead Γa) ∧
        ((Value.resLoan true ℓ a₀ a τ_p v_c vis b₀ b τ_f τs_f).AnchorsContained Γa → (Value.shrLoan true ℓn γ (.resLoan false ℓ a₀ none τ_p v'_c vis b₀ b τ_f τs_f)).AnchorsContained Γa)) ∧
      (∀ T_d, D.HasTypeDecl T T_d →
        ∀ (hk' : k < (T_d.fieldTypesExists n αs τs (ηs.map some)).length),
          BC.Subtype D Δ.toBC ((Env.hctx Γ Ω).killOpt ζ) (Value.alphaAt (Env.hctx Γ Ω) ∅ root Q)
            f'.toBC (T_d.fieldTypesExists n αs τs (ηs.map some))[k]) := by
  have hD : D.WellFormed := hwf.declsWf
  set Γh := Env.hctx Γ Ω
  set ΑN := Value.alphaAt Γh (Value.alphaAt Γh ∅ root Q) vs[k] P
  have hmem : (BC.Binder.named x, root) ∈ Ω.bindings := List.mem_of_getElem? hget
  have hl : Ω.lookup i = some root := by simp [Env.lookup, hget]
  have hwfK := Value.WellFormed.read_at_spine hrK (hwf.bindingsWf _ hmem) hQ
  obtain ⟨hwff, -⟩ := hwfK.foldedField hk
  have hwfu := Value.WellFormed.read_at_spine hrN hwff (Value.LoanSpineAlong.foldedSpine P hP)
  have hget' : vs[k]? = some vs[k] := List.getElem?_eq_getElem hk
  have hrAll : Read root (Q ++ .field k :: P) (.resLoan true ℓ a₀ a τ_p v_c vis b₀ b τ_f τs_f) :=
    hrK.append (.fieldAdt rfl hget' rfl hrN)
  have hEr : EnvRead Ω ⟨i, Q ++ .field k :: P⟩ (.resLoan true ℓ a₀ a τ_p v_c vis b₀ b τ_f τs_f) :=
    .base hl hrAll
  have hrc : EnvRead Ω ⟨i, (Q ++ .field k :: P) ++ [.loan]⟩ v_c :=
    EnvRead.append hEr (Read.cons_iff.mpr ⟨v_c, rfl, .base rfl rfl⟩)
  have hHLc : v_c.HiddenLive Γh := fun η hη =>
    (Env.hctx_live_mem_iff Γ Ω η).mpr (.inr (hrc.hidden_subset η hη))
  obtain ⟨h1, h2, h3, hvc, -, hcp, hseq, -, hvis, h10, h11, h12⟩ := hwfu
  have hsubF : BC.LftSet.filterLe Γh (some a₀) ΑN ⊆
      BC.LftSet.filterLe Γh (some a₀) (insert γ ΑN) := fun β hβ => by
    rw [BC.LftSet.mem_filterLe] at hβ ⊢
    obtain ⟨h₁, h₂, γ'', hγ'', h₃⟩ := hβ
    exact ⟨h₁, h₂, γ'', Finset.mem_insert_of_mem hγ'', h₃⟩
  obtain ⟨hwf'c, -, hloans, hsc⟩ := hhs.facts hD (hvc.mono_alpha hsubF) hHLc
  obtain ⟨ℓn, hℓn⟩ := exists_freshLoanSet
    (Ω.loanSet ∪ (Value.resLoan true ℓ a₀ a τ_p v_c vis b₀ b τ_f τs_f).loanSet)
  have hfr : ℓn ∉ Ω.loanSet := fun h => hℓn (Finset.mem_union_left _ h)
  have hfr' : ℓn ∉ (Value.resLoan true ℓ a₀ a τ_p v_c vis b₀ b τ_f τs_f).loanSet := fun h =>
    hℓn (Finset.mem_union_right _ h)
  have hcΛ : v_c.loanSet ⊆ insert ℓ (insert ℓn Ω.loanSet) := fun ℓ' h =>
    Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (hrc.loanSet_subset h))
  have hseq' : subtypeSequence D Δ Γh (insert γ ΑN) τ_f τs_f :=
    hseq.relax_alpha fun β hβ => ⟨β, Finset.mem_insert_of_mem hβ, BC.LftLe.refl⟩
  obtain ⟨f', hwP⟩ := read_write_exists hrN
    (.shrLoan true ℓn γ (.resLoan false ℓ a₀ none τ_p v'_c vis b₀ b τ_f τs_f))
  obtain ⟨out, hwK⟩ := read_write_exists hrK
    (.adt T n false (some (αs, θ₀)) τs (vs.set k f') ηs ζ φ)
  have hal : (Value.resLoan true ℓ a₀ a τ_p v_c vis b₀ b τ_f τs_f).AllValidLifetimes Γh :=
    (hwf.allLive_read_hctx (EnvRead.base (π := ⟨i, []⟩) hl (.base rfl rfl))).read hrAll
  have hhs' := hhs.toHides
  have halc' : v'_c.AllValidLifetimes Γh := by
    obtain ⟨-, -, -, -, halc, -⟩ := hal
    exact hhs'.allValid_m453B halc
  refine ⟨ℓn, f', out, hwK, hwfK, hwP, hfr, hfr', hhs', hsc _ hcΛ, hseq', hvis, ?_, ?_, ?_,
    hre ℓn f' hwP⟩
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

/-- **SLR-DEMOTE exists from its data** (round m453B, R3): `Env.slrData_m453B`, with (CF) at the write
    position. -/
theorem Env.ExitWrapVStepSlr_m453B.exists_m453B {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : BC.LftCtx}
    {Ω : Env} (hwf : Env.WellFormedAndLive D Δ Γ Ω) {i : Nat} {x : String} {root : Value}
    {Q : PathElems} {T : String} {n : Nat} {αs : List (Option Lifetime)} {θ₀ : BC.Ty}
    {τs : List BC.Ty} {vs : List Value} {ηs : List Lifetime} {ζ : Option Lifetime} {φ : Bool}
    {k : Nat} (hk : k < vs.length) {P : PathElems} {ℓ : LoanId} {a₀ b₀ : Lifetime}
    {a b γ : Option Lifetime} {τ_p τ_f : BC.Ty} {τs_f : List BC.Ty} {v_c v'_c : Value}
    {vis : Bool}
    (hget : Ω.bindings[i]? = some (.named x, root)) (hi : i < Ω.curFrame.bindings.length)
    (hQ : root.FoldedSpineAlong Q)
    (hrK : Read root Q (.adt T n false (some (αs, θ₀)) τs vs ηs ζ φ))
    (hP : vs[k].LoanSpineAlong false P)
    (hrN : Read vs[k] P (.resLoan true ℓ a₀ a τ_p v_c vis b₀ b τ_f τs_f))
    (hγ : BC.LftValid (Env.hctx Γ Ω) γ)
    (hhs : Value.HidesCov_m453B (Env.hctx Γ Ω) (BC.LftSet.filterLe (Env.hctx Γ Ω) (some a₀)
      (insert γ (Value.alphaAt (Env.hctx Γ Ω) (Value.alphaAt (Env.hctx Γ Ω) ∅ root Q) vs[k] P)))
      v_c v'_c)
    (hfg : Forgettable D Δ (Env.hctx Γ Ω) ∅ true v'_c)
    (hsub : BC.Subtype D Δ.toBC (Env.hctx Γ Ω) ∅ v'_c.toBC τ_p)
    (hre : ∀ (ℓn : LoanId) (f' : Value),
      Write vs[k] P (.shrLoan true ℓn γ (.resLoan false ℓ a₀ none τ_p v'_c vis b₀ b τ_f τs_f)) f' →
      ∀ T_d, D.HasTypeDecl T T_d →
        ∀ (hk' : k < (T_d.fieldTypesExists n αs τs (ηs.map some)).length),
          BC.Subtype D Δ.toBC ((Env.hctx Γ Ω).killOpt ζ) (Value.alphaAt (Env.hctx Γ Ω) ∅ root Q)
            f'.toBC (T_d.fieldTypesExists n αs τs (ηs.map some))[k])
    (hcf : Env.CrossNonSubj_m230I Γ Ω ⟨i, Q ++ .field k :: P⟩) :
    ∃ out, Env.ExitWrapVStepSlr_m453B D Δ Γ Ω (Ω.update i out) := by
  obtain ⟨ℓn, f', out, hwK, hwfK, hwP, hfr, hfr', hhs', hsc, hseq', hvis, hX, hXal, hanc, hre'⟩ :=
    Env.slrData_m453B hwf hk hget hQ hrK hP hrN hγ hhs hfg hsub hre
  exact ⟨out, i, x, root, out, Q, T, n, αs, θ₀, τs, vs, ηs, ζ, φ, k, hk, P, ℓn, ℓ, a₀, b₀, a, b,
    γ, τ_p, τ_f, τs_f, v_c, v'_c, vis, f', hget, hi, hQ, hrK, hwK, hwfK, hP, hrN, hwP, hfr, hfr',
    hhs', hsc, hseq', hfg, hsub, hvis, hX, hXal, hanc, hre', hcf, rfl⟩

end BorrowCheck.LLBCA

end
