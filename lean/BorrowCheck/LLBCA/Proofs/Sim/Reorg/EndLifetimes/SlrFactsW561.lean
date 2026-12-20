module

public import BorrowCheck.LLBCA.Proofs.Sim.Reorg.EndLifetimes.SlrDemote453
public import BorrowCheck.LLBCA.Proofs.Sim.Reorg.EndLifetimes.SlrStepA512
public import BorrowCheck.LLBCA.Proofs.Sim.Reorg.EndLifetimes.Cleanup.ActLeaf458

/-!
# SLR-W at the End exit: the step's facts (round m561A)

`reports/bc3-wA-m561.md`. The preservation facts of SLR-W (`Env.ExitWrapVStepSlrW_m561A`,
`Env.ExitWrapVStepSlrWA_m561A`, `SlrStepW561.lean`), the twins of m453B's / m512A's
`Env.ExitWrapVStepSlr_m453B.facts` / `Env.ExitWrapVStepSlrA_m512A.facts` for the SLR-W leaf
`shrWrap L (RL(false){v'_c})` with an ACT-LIFT content (`Value.LeafRel_m531A`). The leaf is the
walk-side ACT-LIFT's (`Value.ActLeaf_m452I`'s fourth leaf, `Value.slrW_actLeaf_m561A`), so the
content-reading carries are the walk's API (`Cleanup/ActLeaf458.lean`): the unreserved loans
(`Write.resKept_actLeaf_m458B`), the anchors (`.acKept`), the End-exit kit
(`Env.ExitKitRest.actLeafWrite_m458B`), the folds hiding a lifetime below the leaf
(`EnvWrite.insideFoldedHiding_insertSlrW_m507A`). NEW here: the position-keeping read-back of a
mutable borrow of the written environment (`EnvWrite.insertSlrW_back_m561A`, the content's typings
transferred: m531A's first disjunct of `EnvWrite.insertActLeaf_back_m458B` with the position shape
kept), the positions strictly below the leaf (not inside a folded value not hiding a lifetime, not
revealable), FKS v2 across the write (`Env.FrozenKillStepsHeld2.slrWriteW_m561A`, the twin of
`Env.FrozenKillStepsHeld2.slrWrite_m453B` with the content transfer), the variable payloads, the
facts of either arm, and the facts of SLR-DEMOTE's third arm `Env.ExitWrapVStepSlrG_m512A`.
Proof-side; no rule or invariant changes.
-/

@[expose] public section

namespace BorrowCheck.LLBCA

variable {D : BC.DeclCtx}

/-! ### The leaf -/

/-- **The SLR-W leaf is the walk-side ACT-LIFT leaf** (`Value.ActLeaf_m452I`'s fourth leaf). -/
theorem Value.slrW_actLeaf_m561A {Δ : TyVarCtx} {Γh : BC.LftCtx}
    {L : List (LoanId × Option Lifetime)} {ℓ : LoanId} {a₀ b₀ : Lifetime} {a b : Option Lifetime}
    {τ_p τ_f : BC.Ty} {τs_f : List BC.Ty} {v_c v'_c : Value} {vis : Bool}
    (hh : Value.LeafRel_m531A D Δ Γh v_c v'_c) :
    Value.ActLeaf_m452I D Δ Γh
      (Value.shrWrap_m117C L (.resLoan false ℓ a₀ none τ_p v'_c true b₀ b τ_f τs_f))
      (.resLoan true ℓ a₀ a τ_p v_c vis b₀ b τ_f τs_f) :=
  .inr (.inr (.inr ⟨L, ℓ, a₀, a, τ_p, v_c, v'_c, vis, b₀, b, τ_f, τs_f, rfl, rfl, hh⟩))

/-- **A mutable borrow of the environment written with the SLR-W leaf, back in the source** (the
    SLR-W case of `EnvWrite.insertActLeaf_back_m458B`, the position shape kept): strictly below the
    leaf it is, below the wraps and the settled loan, a mutable borrow of the reservation's current
    with the same header whose content typings transfer; elsewhere it is the source's, possibly with
    the leaf written below it. -/
theorem EnvWrite.insertSlrW_back_m561A {Δ : TyVarCtx} {Γh : BC.LftCtx} {E E' : Env} {π : Path}
    {L : List (LoanId × Option Lifetime)} {ℓ : LoanId} {a₀ b₀ : Lifetime} {a b : Option Lifetime}
    {τ_p τ_f : BC.Ty} {τs_f : List BC.Ty} {v_c v'_c : Value} {vis : Bool}
    (hh : Value.LeafRel_m531A D Δ Γh v_c v'_c)
    (hr : EnvRead E π (.resLoan true ℓ a₀ a τ_p v_c vis b₀ b τ_f τs_f))
    (hw : EnvWrite E π
      (Value.shrWrap_m117C L (.resLoan false ℓ a₀ none τ_p v'_c true b₀ b τ_f τs_f)) E')
    {q : Path} {ℓ' : LoanId} {α₀ : Lifetime} {α : Option Lifetime} {τ_p_0 τ_p' : BC.Ty}
    {w' : Value} (hx : EnvRead E' q (.mutBorrow ℓ' α₀ α τ_p_0 τ_p' w')) :
    (∃ R', q = π ++ (List.replicate L.length PathElem.loan ++ PathElem.loan :: R') ∧ ∃ w₀,
      EnvRead E (π ++ (PathElem.loan :: R')) (.mutBorrow ℓ' α₀ α τ_p_0 τ_p' w₀) ∧
      ∀ (o : Option Lifetime) (τ : BC.Ty), (HasType D Δ Γh ∅ w₀ τ → HasType D Δ Γh ∅ w' τ) ∧
        (HasType D Δ (Γh.killOpt o) ∅ w₀ τ → HasType D Δ (Γh.killOpt o) ∅ w' τ)) ∨
    ((∀ (e : PathElem) (S : PathElems), q ≠ π ++ (e :: S)) ∧
      ∃ w, EnvRead E q (.mutBorrow ℓ' α₀ α τ_p_0 τ_p' w) ∧
      (w' = w ∨ ∃ P₂, π = q ++ (PathElem.deref :: P₂) ∧
        Write w P₂ (Value.shrWrap_m117C L (.resLoan false ℓ a₀ none τ_p v'_c true b₀ b τ_f τs_f))
          w')) := by
  rcases EnvWrite.read_cases hw hx with ⟨hd, hrE⟩ | ⟨S, rfl, hS⟩ |
    ⟨S, hπ, hne, old, hold, hwo⟩
  · refine .inr ⟨fun e S hq => hd.1 ?_, w', hrE, .inl rfl⟩
    subst hq
    exact ⟨rfl, List.prefix_append _ _⟩
  · rcases Value.slrW_readR_m531A hS with ⟨_, _, _, he⟩ | he | ⟨R', rfl, hy⟩
    · cases he
    · cases he
    · obtain ⟨w₀, hw₀, htr⟩ := hh.mb R' ℓ' α₀ α τ_p_0 τ_p' w' hy
      refine .inl ⟨R', rfl, w₀, ?_, htr⟩
      obtain ⟨p, P⟩ := π
      exact EnvRead.append hr (Read.cons_iff.mpr ⟨v_c, rfl, hw₀⟩)
  · subst hπ
    refine .inr ⟨fun e S' hq => ?_, ?_⟩
    · have := congrArg (fun π : Path => π.projs.length) hq
      change q.projs.length = (q.projs ++ S ++ e :: S').length at this
      simp only [List.length_append, List.length_cons] at this
      omega
    · cases S with
      | nil => exact absurd rfl hne
      | cons e S =>
          cases hwo with
          | derefMutBorrow hv hp hout hw' =>
              cases hv
              cases hout
              simp only [List.cons.injEq] at hp
              obtain ⟨rfl, rfl⟩ := hp
              exact ⟨_, hold, .inr ⟨S, rfl, hw'⟩⟩
          | base hp _ => cases hp
          | var | derefBox | cyclicMutBorrow | pinnedMutBorrow | virtualMutLoan | fakeMutLoan
          | bot | deadMutBorrow | deadShrBorrow | shrLoan | activatedResBorrow | resLoan
          | activatedResLoan | cyclicResLoan | fieldTuple | fieldAdt | fieldVariants
          | ifThenElse => simp_all

/-- Strictly below the settled loan of the SLR-W leaf no path is visible up to folded values. -/
theorem Value.slrW_notVisUpToFolded_m561A {ℓ : LoanId} {a₀ b₀ : Lifetime} {b : Option Lifetime}
    {τ_p τ_f : BC.Ty} {τs_f : List BC.Ty} {v'_c : Value} :
    ∀ (L : List (LoanId × Option Lifetime)) (R' : PathElems),
      ¬ (Value.shrWrap_m117C L (.resLoan false ℓ a₀ none τ_p v'_c true b₀ b τ_f τs_f)).VisibleAlongUpToFolded
        (List.replicate L.length PathElem.loan ++ PathElem.loan :: R')
  | [], R', h => by
      obtain ⟨c, hc, -⟩ := Value.visibleAlongUpToFolded_cons.mp h
      simp only [Value.shrWrap_m117C] at hc
      rw [Value.upToFoldedChildAt_resLoanFalse_m453B] at hc
      cases hc
  | (ℓn, γ) :: L, R', h => by
      simp only [List.length_cons, List.replicate_succ, List.cons_append] at h
      obtain ⟨c, hc, hcR⟩ := Value.visibleAlongUpToFolded_cons.mp h
      simp only [Value.shrWrap_m117C, Value.upToFoldedChildAt, Option.some.injEq] at hc
      subst hc
      exact Value.slrW_notVisUpToFolded_m561A L R' hcR

/-- Strictly below the settled loan of an SLR-W leaf written at `π`, no position is inside a folded
    value not hiding a lifetime. -/
theorem EnvWrite.not_insideFoldedNotHiding_slrW_m561A {E E' : Env} {π : Path}
    {L : List (LoanId × Option Lifetime)} {ℓ : LoanId} {a₀ b₀ : Lifetime} {b : Option Lifetime}
    {τ_p τ_f : BC.Ty} {τs_f : List BC.Ty} {v'_c : Value}
    (hw : EnvWrite E π
      (Value.shrWrap_m117C L (.resLoan false ℓ a₀ none τ_p v'_c true b₀ b τ_f τs_f)) E')
    (R' : PathElems) (a : Lifetime) :
    ¬ E'.InsideFoldedNotHiding (π ++ (List.replicate L.length PathElem.loan ++ PathElem.loan :: R'))
      a := by
  intro hi
  obtain ⟨x, v, hv, hvis⟩ := hi.visiblePathUpToFolded
  obtain ⟨hl, hrd⟩ := hw.read_written
  change E'.bindings[π.pos]? = _ at hv
  have hl' : E'.lookup π.pos = some v := by simp [Env.lookup, hv]
  obtain rfl := Option.some.inj (hl'.symm.trans hl)
  change v.VisibleAlongUpToFolded
    (π.projs ++ (List.replicate L.length PathElem.loan ++ PathElem.loan :: R')) at hvis
  exact Value.slrW_notVisUpToFolded_m561A L R'
    ((Read.visibleAlongUpToFolded_append hrd _).mp hvis).2

/-- Strictly below the settled loan of an SLR-W leaf no position is revealable. -/
theorem Env.not_revealablePath_below_slrW_m561A {E : Env} {π : Path}
    {L : List (LoanId × Option Lifetime)} {ℓ : LoanId} {a₀ b₀ : Lifetime} {b : Option Lifetime}
    {τ_p τ_f : BC.Ty} {τs_f : List BC.Ty} {v'_c : Value}
    (hr : EnvRead E π
      (Value.shrWrap_m117C L (.resLoan false ℓ a₀ none τ_p v'_c true b₀ b τ_f τs_f)))
    (R' : PathElems) :
    ¬ E.RevealablePath (π ++ (List.replicate L.length PathElem.loan ++ PathElem.loan :: R')) := by
  rintro ⟨x, v, hv, hrv⟩
  obtain ⟨hl, hrd⟩ := hr
  change E.bindings[π.pos]? = _ at hv
  have hl' : E.lookup π.pos = some v := by simp [Env.lookup, hv]
  obtain rfl := Option.some.inj (hl'.symm.trans hl)
  have h0 : Read (Value.shrWrap_m117C L (.resLoan false ℓ a₀ none τ_p v'_c true b₀ b τ_f τs_f))
      (List.replicate L.length PathElem.loan ++ [])
      (.resLoan false ℓ a₀ none τ_p v'_c true b₀ b τ_f τs_f) :=
    Read.shrWrap_m507A L (.base rfl rfl)
  have hrN : Read v (π.projs ++ List.replicate L.length PathElem.loan)
      (.resLoan false ℓ a₀ none τ_p v'_c true b₀ b τ_f τs_f) :=
    hrd.append (by simpa only [List.append_nil] using h0)
  have hrv' : v.RevealableAlong ((π.projs ++ List.replicate L.length PathElem.loan) ++
      PathElem.loan :: R') := by
    change v.RevealableAlong (π.projs ++ (List.replicate L.length PathElem.loan ++
      PathElem.loan :: R')) at hrv
    simpa only [List.append_assoc] using hrv
  obtain ⟨c', hc'⟩ := Value.RevealableAlong.child_of_read hrv' hrN
  rw [Value.revealableChildAt_of_ne (fun _ _ _ _ _ he => by cases he),
    Value.upToFoldedChildAt_resLoanFalse_m453B] at hc'
  cases hc'

/-! ### FKS v2 and the variable payloads across the write -/

private theorem Env.fksHasType_of_toBC_m561A {Δ : TyVarCtx} {Γ₀ : BC.LftCtx}
    {v v₀ : Value} {τ : BC.Ty} (he : v.toBC = v₀.toBC) (ht : HasType D Δ Γ₀ ∅ v₀ τ) :
    HasType D Δ Γ₀ ∅ v τ := by
  unfold HasType at ht ⊢
  rw [he]
  exact ht

/-- **`frozen_kill_steps` v2 across an SLR-W write** (the twin of
    `Env.FrozenKillStepsHeld2.slrWrite_m453B`): the borrows below the leaf are borrows of the
    reservation's current whose content typings transfer (`EnvWrite.insertSlrW_back_m561A`; their
    position is invisible, not revealable and inside no folded value not hiding a lifetime, and
    their folded ancestors hiding a lifetime are kept, `EnvWrite.insideFoldedHiding_insertSlrW_m507A`);
    the others are at a kept position, with the same content or, for a borrow crossed by `π`, as
    `hcross` says. -/
theorem Env.FrozenKillStepsHeld2.slrWriteW_m561A {Δ : TyVarCtx} {Γ : BC.LftCtx}
    {Ω Ω' : Env} {π : Path} {L : List (LoanId × Option Lifetime)} {ℓ : LoanId} {a₀ b₀ : Lifetime}
    {a b : Option Lifetime} {τ_p τ_f : BC.Ty} {τs_f : List BC.Ty} {v_c v'_c : Value} {vis : Bool}
    (hf : Env.FrozenKillStepsHeld2 D Δ Γ 0 Ω)
    (hh : Value.LeafRel_m531A D Δ (Env.hctx Γ Ω) v_c v'_c)
    (hr : EnvRead Ω π (.resLoan true ℓ a₀ a τ_p v_c vis b₀ b τ_f τs_f))
    (hw : EnvWrite Ω π
      (Value.shrWrap_m117C L (.resLoan false ℓ a₀ none τ_p v'_c true b₀ b τ_f τs_f)) Ω')
    (hhid : Ω'.hidden = Ω.hidden) (hanc : Ω'.anchors = Ω.anchors)
    (hnvπ : ¬ Ω.VisiblePath π)
    (hcross : ∀ (q : Path) (P₂ : PathElems) (ℓ' : LoanId) (α₀ : Lifetime) (α : Option Lifetime)
      (τ_p_0 τ_p' : BC.Ty) (w w' : Value), EnvRead Ω q (.mutBorrow ℓ' α₀ α τ_p_0 τ_p' w) →
      π = q ++ (PathElem.deref :: P₂) →
      Write w P₂ (Value.shrWrap_m117C L (.resLoan false ℓ a₀ none τ_p v'_c true b₀ b τ_f τs_f)) w' →
        w'.toBC = w.toBC ∨ (¬ Env.FksSubject Γ Ω q α₀ ∧
          (¬ Ω.OutsideCurFrame q ∨ Value.CrossTransfer D Δ (Env.hctx Γ Ω) w w' τ_p')) ∨
        (¬ Ω.OutsideCurFrame q ∧ Ω.InsideFoldedHidingChain q α₀)) :
    Env.FrozenKillStepsHeld2 D Δ Γ 0 Ω' := by
  obtain ⟨hlen, hP', hch⟩ := Call.wrapAt_envFacts (Γ := Γ) hw hhid hanc
  have hu : Ω'.upConstraints = Ω.upConstraints := by
    obtain ⟨-, -, rfl⟩ := hw
    rfl
  have hK : Env.hctx Γ Ω' = Env.hctx Γ Ω :=
    Env.hctx_congr (fun x => by rw [hhid]) (fun q => by rw [hanc]) hu
  have hM := hf.main
  have hO := hf.outer
  have hnvb : ∀ T : PathElems, ¬ Ω.VisiblePath (π ++ T) := by
    rintro T ⟨x, v, hv, hvis⟩
    apply hnvπ
    refine ⟨x, v, hv, ?_⟩
    obtain ⟨hl, hrd⟩ := hr
    have hl' : Ω.lookup π.pos = some v := by
      change Ω.bindings[π.pos]? = _ at hv
      simp [Env.lookup, hv]
    obtain rfl := Option.some.inj (hl'.symm.trans hl)
    change v.VisibleAlong (π.projs ++ T) at hvis
    exact ((Read.visibleAlong_append hrd _).mp hvis).1
  have hout' : ∀ q, Ω'.OutsideCurFrame q → Ω.OutsideCurFrame q := fun q h => by
    unfold Env.OutsideCurFrame at h ⊢
    rw [← hlen]
    exact h
  refine .of_parts (fun q ℓ' α₀ α τ0 τp w hx hnv hc hhc => ?_)
    (fun q ℓ' α₀ a' τ0 τp w ⟨hx, hnv, ho, hh', hha', hfz⟩ => ?_)
  · rcases EnvWrite.insertSlrW_back_m561A hh hr hw hx with ⟨R', rfl, w₀, hx₀, htr⟩ |
      ⟨hq, w₀, hx₀, hw₀⟩
    · have hc₀ := Env.wrapAt_subject (q' := π ++ (PathElem.loan :: R')) hhid hP' hlen rfl hc
      have hhc₀ : ¬ Ω.InsideFoldedHidingChain (π ++ (PathElem.loan :: R')) α₀ := fun hi =>
        hhc (Env.InsideFoldedHidingChain.transport (fun η hη => (hch α₀) ▸ hη)
          (fun β hβ => EnvWrite.insideFoldedHiding_insertSlrW_m507A hh hr hw hβ) hi)
      obtain ⟨h₁, h₂⟩ := hM _ ℓ' α₀ α τ0 τp w₀ hx₀ (hnvb _) hc₀ hhc₀
      rw [hK]
      refine ⟨fun hlp => (htr none τp).1 (h₁ (hlp.imp_right fun hl' => ?_)),
        fun hα => (htr (some α₀) τp).2 (h₂ hα)⟩
      exfalso
      rcases hl' with hi | hi | ⟨-, hr' | hr'⟩
      · exact EnvWrite.not_insideFoldedNotHiding_slrW_m561A hw R' α₀ hi
      · exact Env.not_insideFoldedNotHidingHeld_zero hi
      · exact Env.not_revealablePath_below_slrW_m561A hw.read_written R' hr'
      · exact Env.not_revealablePathHeld_zero hr'
    · obtain ⟨hpi, hph, hpn, hpr⟩ := Env.posKept_of_write hw q hq
      have hc₀ : Env.FksSubject Γ Ω q α₀ := Env.wrapAt_subject hhid hP' hlen rfl hc
      have hhc₀ : ¬ Ω.InsideFoldedHidingChain q α₀ := fun hi =>
        hhc (Env.InsideFoldedHidingChain.transport (fun η hη => (hch α₀) ▸ hη) hph hi)
      obtain ⟨h₁, h₂⟩ := hM q ℓ' α₀ α τ0 τp w₀ hx₀ (hpi hnv) hc₀ hhc₀
      have he : w.toBC = w₀.toBC := by
        rcases hw₀ with rfl | ⟨P₂, hπ, hwr⟩
        · rfl
        · rcases hcross q P₂ ℓ' α₀ α τ0 τp w₀ w hx₀ hπ hwr with he | ⟨hns, -⟩ | ⟨-, hic⟩
          · exact he
          · exact absurd hc₀ hns
          · exact absurd hic hhc₀
      rw [hK]
      refine ⟨fun hlp => Env.fksHasType_of_toBC_m561A he (h₁ (hlp.imp_right fun hl' => ?_)),
        fun hα => Env.fksHasType_of_toBC_m561A he (h₂ hα)⟩
      rcases hl' with hl' | hl' | ⟨hh'', hl' | hl'⟩
      · exact .inl (hpn α₀ hl')
      · exact absurd hl' Env.not_insideFoldedNotHidingHeld_zero
      · exact .inr (.inr ⟨by rwa [hhid] at hh'', .inl (hpr hl')⟩)
      · exact absurd hl' Env.not_revealablePathHeld_zero
  · rcases EnvWrite.insertSlrW_back_m561A hh hr hw hx with ⟨R', rfl, w₀, hx₀, htr⟩ |
      ⟨hq, w₀, hx₀, hw₀⟩
    · rw [hK]
      exact (htr (some a') τp).2
        (hO _ ℓ' α₀ a' τ0 τp w₀
          ⟨hx₀, hnvb _, hout' _ ho, by rwa [hhid] at hh', by rwa [hhid] at hha', hfz⟩)
    · obtain ⟨hpi, -, -, -⟩ := Env.posKept_of_write hw q hq
      have hO₀ := hO q ℓ' α₀ a' τ0 τp w₀
        ⟨hx₀, hpi hnv, hout' q ho, by rwa [hhid] at hh', by rwa [hhid] at hha', hfz⟩
      rw [hK]
      rcases hw₀ with rfl | ⟨P₂, hπ, hwr⟩
      · exact hO₀
      · rcases hcross q P₂ ℓ' α₀ (some a') τ0 τp w₀ w hx₀ hπ hwr with he | ⟨-, hcur | htr⟩ |
          ⟨hcur, -⟩
        · exact Env.fksHasType_of_toBC_m561A he hO₀
        · exact absurd (hout' q ho) hcur
        · exact htr _ (BC.Ctx.Le.kill_self _ _) hO₀
        · exact absurd (hout' q ho) hcur

/-- **The variable payloads across an SLR-W write**: those below the leaf are payloads of the
    overwritten reservation's current (the content relation keeps them), the others are kept, and no
    payload lies above the write position (no `var` on its path). -/
theorem EnvWrite.slrW_var_back_m561A {Δ : TyVarCtx} {Γh : BC.LftCtx} {E E' : Env} {π : Path}
    {L : List (LoanId × Option Lifetime)} {ℓ : LoanId} {a₀ b₀ : Lifetime} {a b : Option Lifetime}
    {τ_p τ_f : BC.Ty} {τs_f : List BC.Ty} {v_c v'_c : Value} {vis : Bool}
    (hh : Value.LeafRel_m531A D Δ Γh v_c v'_c)
    (hr : EnvRead E π (.resLoan true ℓ a₀ a τ_p v_c vis b₀ b τ_f τs_f))
    (hw : EnvWrite E π
      (Value.shrWrap_m117C L (.resLoan false ℓ a₀ none τ_p v'_c true b₀ b τ_f τs_f)) E')
    (hvar : PathElem.var ∉ π.projs) {ρ : Path} {name : String} {w : Value}
    (hx : EnvRead E' ρ (.var name w)) : ∃ ρ', EnvRead E ρ' (.var name w) := by
  rcases hw.read_cases hx with ⟨-, hx₀⟩ | ⟨S, rfl, hn⟩ | ⟨S, hS, hSne, u', -, hwu⟩
  · exact ⟨_, hx₀⟩
  · rcases Value.slrW_readR_m531A hn with ⟨_, _, _, he⟩ | he | ⟨R', -, hy⟩
    · cases he
    · cases he
    · obtain ⟨p, P⟩ := π
      have hrc : Read (Value.resLoan true ℓ a₀ a τ_p v_c vis b₀ b τ_f τs_f) (PathElem.loan :: R')
          (.var name w) := Read.cons_iff.mpr ⟨v_c, rfl, hh.var R' name w hy⟩
      exact ⟨_, EnvRead.append hr hrc⟩
  · exfalso
    cases S with
    | nil => exact hSne rfl
    | cons e S =>
        have he := Write.var_head hwu
        subst he
        apply hvar
        have hp := congrArg Path.projs hS
        simp only [Path.append_projs] at hp
        rw [hp]
        simp

/-! ### The facts -/

/-- **The content-generic facts of an SLR-W write** (either container): from the Reorg-Subtype's
    retargeted bindings, `sim_inv` with pins pending but the pin premises (the FKS-free core by
    `Env.RetargetFacts.updateCur`, the unreserved loans kept by the leaf; FKS v2 by
    `Env.FrozenKillStepsHeld2.slrWriteW_m561A`, every crossed borrow classified by (CF)), the
    variable payloads, the End-exit kit (`Env.ExitKitRest.actLeafWrite_m458B`),
    `Env.ArlDeadRegionProtOn` (`of_write2_m453B` with `Value.slrW_pin_m561A`), the outer frames
    untouched (frame transport, kill carry, P3). -/
theorem Env.SlrWriteW_m561A.factsCore {Δ : TyVarCtx} {Γ : BC.LftCtx} {Ω Ω' : Env}
    (hinv : Env.SimInvariantPending D Δ Γ Ω) (h : Env.SlrWriteW_m561A D Δ Γ Ω Ω')
    (hb : RetargetedBindings D Δ Γ Ω Ω.loanSet Ω.bindings Ω'.bindings)
    (hh : Ω'.hidden = Ω.hidden) (ha : Ω'.anchors = Ω.anchors) :
    Env.SimInvariantPending D Δ Γ Ω' ∧ Ω'.toBC = Ω.toBC ∧
      Call.FrameTransport Ω.outFrames Ω'.outFrames ∧
      (∀ {ρ : Path} {name : String} {w : Value},
        EnvRead Ω' ρ (.var name w) → ∃ ρ', EnvRead Ω ρ' (.var name w)) ∧
      (Env.ExitKit D Δ Γ Ω → Env.ExitKit D Δ Γ Ω') ∧
      (∀ S, Env.ArlDeadRegionProtOn S Γ Ω → Env.ArlDeadRegionProtOn S Γ Ω') ∧
      (∀ L Φ : Nat → Finset Lifetime, (∀ k a, a ∈ L k → a ∈ Γ.frozen) →
        Call.Env.KillCarry D Δ L Φ Γ Ω Γ Ω') ∧
      ∀ L Φ : Nat → Finset Lifetime,
        Env.TrackedUncrossable D L Φ Ω → Env.TrackedUncrossable D L Φ Ω' := by
  have hhw : Env.HiddenWf Γ Ω := hinv.hiddenWf
  obtain ⟨i, x, root, out, W, L, ℓ, a₀, b₀, a, b, τ_p, τ_f, τs_f, v_c, v'_c, vis, hget, hi,
    hrAll, hwAll, hto', hhs, -, hcf, hvar, -, -, hnvW, rfl⟩ := h
  have hl : Ω.lookup i = some root := by simp [Env.lookup, hget]
  have hdw := Value.slrW_actLeaf_m561A (L := L) (ℓ := ℓ) (a₀ := a₀) (b₀ := b₀) (a := a) (b := b)
    (τ_p := τ_p) (τ_f := τ_f) (τs_f := τs_f) (vis := vis) hhs
  have hres : root.ResKept out := Write.resKept_actLeaf_m458B hdw hwAll hrAll
  have hcore := (Env.RetargetFacts.updateCur hhw hinv.outerRevealedCovered hget hi hb hh hto'
    hres).simInvariantCore hinv.toCore
  have hout : (Ω.update i out).outFrames = Ω.outFrames := Env.outFrames_update_of_lt Ω i out hi
  have hEr : EnvRead Ω ⟨i, W⟩ (.resLoan true ℓ a₀ a τ_p v_c vis b₀ b τ_f τs_f) := .base hl hrAll
  have hew : EnvWrite Ω ⟨i, W⟩
      (Value.shrWrap_m117C L (.resLoan false ℓ a₀ none τ_p v'_c true b₀ b τ_f τs_f))
      (Ω.update i out) := .base hl hwAll rfl
  have hK : Env.hctx Γ (Ω.update i out) = Env.hctx Γ Ω :=
    Env.hctx_congr (fun z => by rw [hh]) fun q => by rw [ha]
  have hP' : Env.prot Γ (Ω.update i out) = Env.prot Γ Ω :=
    Env.prot_congr_perm rfl fun q => by rw [ha]
  /- FKS v2 across the write: every crossed borrow is classified by (CF) -/
  have hnvπ : ¬ Ω.VisiblePath ⟨i, W⟩ := by
    rintro ⟨x', v, hv, hvis⟩
    change Ω.bindings[i]? = _ at hv
    rw [hget] at hv
    obtain ⟨-, rfl⟩ := Prod.mk.inj (Option.some.inj hv)
    exact hnvW hvis
  have hcross : ∀ (q : Path) (P₂ : PathElems) (ℓ' : LoanId) (α₀' : Lifetime)
      (α' : Option Lifetime) (τ0 τp : BC.Ty) (w w' : Value),
      EnvRead Ω q (.mutBorrow ℓ' α₀' α' τ0 τp w) →
      (⟨i, W⟩ : Path) = q ++ (PathElem.deref :: P₂) →
      Write w P₂ (Value.shrWrap_m117C L (.resLoan false ℓ a₀ none τ_p v'_c true b₀ b τ_f τs_f)) w' →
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
  have hres₁ := hinv.frozenKillSteps2.real.slrWriteW_m561A hhs hEr hew hh ha hnvπ hcross
  refine ⟨hcore.toPending hres₁.1.v1 (.ofReal hres₁), Env.toBC_update_of_toBC hl hto',
    Call.FrameTransport.of_outFrames_eq hout,
    fun hx => EnvWrite.slrW_var_back_m561A hhs hEr hew hvar hx,
    fun hk => (Env.ExitKitRest.actLeafWrite_m458B ⟨hk.pmbAnchorsHidden, hk.phiFoldExists⟩ hdw hEr
      hew).toExitKit,
    fun S hS => hS.of_write2_m453B hEr hew (Value.slrW_pin_m561A L)
      (Value.slrW_ne_mutBorrow_m561A (L := L)) (Value.slrW_ne_arl_m561A (L := L)) hK hh hP',
    fun L Φ _ => Call.Env.KillCarry.of_outFrames_eq hout (fun a h => by rwa [hh] at h)
      (fun p hp => by rwa [ha])
      (Env.hctx_up_of_sub (Finset.Subset.refl _) (fun a ha' => .inl (by rwa [hh]))
        (fun _ _ hl hnh => ⟨hl, fun h' => hnh (by rwa [hh] at h')⟩)),
    fun L Φ hP3 => hP3.update_cur_m453B hget hi⟩

/-- **SLR-W in a fold field is a `Reorg-Subtype`** keeping the structural invariants and the BC view
    (`Env.foldFieldRewrite_reorg_at_m109C` with the recorded leaf at `Ω.loanSet`; the anchors by the
    content relation, `Value.ActLeaf_m452I.acKept`). -/
theorem Env.ExitWrapVStepSlrW_m561A.reorg {Δ : TyVarCtx} {Γ : BC.LftCtx}
    {Ω Ω' : Env} (hwf : Env.WellFormedAndLive D Δ Γ Ω) (hhw : Env.HiddenWf Γ Ω)
    (hacyc : Ω.BorrowDepAcyclic) (hcc : Ω.ClosedCycles) (h : Env.ExitWrapVStepSlrW_m561A D Δ Γ Ω Ω') :
    Reorg D Δ Γ Ω Γ Ω' ∧ Env.WellFormedAndLive D Δ Γ Ω' ∧ Ω'.BorrowDepAcyclic ∧
      Ω'.ClosedCycles ∧ Ω'.toBC = Ω.toBC ∧
      RetargetedBindings D Δ Γ Ω Ω.loanSet Ω.bindings Ω'.bindings ∧
      Ω'.hidden = Ω.hidden ∧ Ω'.anchors = Ω.anchors := by
  obtain ⟨i, x, root, out, Q, T, n, αs, θ₀, τs, vs, ηs, ζ, φ, k, hk, P, L, ℓ, a₀, b₀, a, b,
    τ_p, τ_f, τs_f, v_c, v'_c, vis, f', hget, -, hQ, hrK, hwK, hwfK, hP, hrN, hwP, hhs, -, hleaf,
    hxwf, hxal, hre, -, rfl⟩ := h
  have hac : (Value.resLoan true ℓ a₀ a τ_p v_c vis b₀ b τ_f τs_f).ACKept
      (Value.shrWrap_m117C L (.resLoan false ℓ a₀ none τ_p v'_c true b₀ b τ_f τs_f)) :=
    (Value.slrW_actLeaf_m561A (L := L) (ℓ := ℓ) (a₀ := a₀) (b₀ := b₀) (a := a) (b := b)
      (τ_p := τ_p) (τ_f := τ_f) (τs_f := τs_f) (vis := vis) hhs).acKept
  exact Env.foldFieldRewrite_reorg_at_m109C hwf hhw hacyc hcc hk hget hQ hrK hwK hwfK hP hrN hwP
    hleaf hxwf hxal (fun hall {Γa} => ⟨fun hd => (hac hd).1, fun hc => (hac (hall Γa)).2 hc⟩) hre

/-- **SLR-W in activated content is a `Reorg-Subtype`** (m512A's route,
    `Env.ExitWrapVStepSlrA_m512A.reorg`, with the recorded leaf). -/
theorem Env.ExitWrapVStepSlrWA_m561A.reorg {Δ : TyVarCtx} {Γ : BC.LftCtx}
    {Ω Ω' : Env} (hwf : Env.WellFormedAndLive D Δ Γ Ω) (hhw : Env.HiddenWf Γ Ω)
    (hacyc : Ω.BorrowDepAcyclic) (hcc : Ω.ClosedCycles)
    (h : Env.ExitWrapVStepSlrWA_m561A D Δ Γ Ω Ω') :
    Reorg D Δ Γ Ω Γ Ω' ∧ Env.WellFormedAndLive D Δ Γ Ω' ∧ Ω'.BorrowDepAcyclic ∧
      Ω'.ClosedCycles ∧ Ω'.toBC = Ω.toBC ∧
      RetargetedBindings D Δ Γ Ω Ω.loanSet Ω.bindings Ω'.bindings ∧
      Ω'.hidden = Ω.hidden ∧ Ω'.anchors = Ω.anchors := by
  obtain ⟨i, x, root, out, Q, u₀, c, c', τ_s, P, L, ℓ, a₀, b₀, a, b, τ_p, τ_f, τs_f, v_c,
    v'_c, vis, hget, -, hQ, hrK, hwK, hs, hc, hwfK, hP, hrN, hwP, hhs, -, hleaf, hxwf, hxal, hre,
    -, rfl⟩ := h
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
  have hac : (Value.resLoan true ℓ a₀ a τ_p v_c vis b₀ b τ_f τs_f).ACKept
      (Value.shrWrap_m117C L (.resLoan false ℓ a₀ none τ_p v'_c true b₀ b τ_f τs_f)) :=
    (Value.slrW_actLeaf_m561A (L := L) (ℓ := ℓ) (a₀ := a₀) (b₀ := b₀) (a := a) (b := b)
      (τ_p := τ_p) (τ_f := τ_f) (τs_f := τs_f) (vis := vis) hhs).acKept
  have hb := RetargetedBindings.updateNamed hwf hget rfl hs' halOut hwfOut hmbOut hsbOut
    (Value.ACKept.of_anchors (hwAll.anchors_of_anchors hrAll fun {Γa} =>
      ⟨fun hd => (hac hd).1, fun hc => (hac (Γa := Γa) (by
        have hbot : PathElem.bot ∉ Q ++ .loan :: P := by
          simp only [List.mem_append, List.mem_cons, reduceCtorEq, false_or, not_or]
          exact ⟨hQ.var_bot_not_mem.2, (Value.LoanSpineAlong.foldedSpine P hP).var_bot_not_mem.2⟩
        exact Read.anchorsDead_of_binding hhw hmem hrAll hbot)).2 hc⟩))
  have hwf' := hb.wellFormedAndLive_of_hidden_eq hD (hwf.mono_allowDead)
  have hvv := Env.VariantsValid.update_of_hiddenWf_m637 hwf'.allLive hhw hget hb.hidden_eq
    (hwK.toBC_congr hrK hto)
  exact ⟨Reorg.single (DirectReorg.subtype rfl (hb.envSubtype (Env.frames_update _ _ _).symm)
      hwf'.allLive hvv),
    hwf', hb.borrowDepAcyclic hD hwf.toWellFormed hwf'.toWellFormed hacyc,
    hcc.update_subtype hl hs', Env.toBC_update_of_toBC hl (hwK.toBC_congr hrK hto),
    hb, hb.hidden_eq, hb.anchors_eq⟩

/-- **SLR-W in a fold field keeps `sim_inv` with pins pending and the End-exit carries** (the twin of
    `Env.ExitWrapVStepSlr_m453B.facts`). -/
theorem Env.ExitWrapVStepSlrW_m561A.facts {Δ : TyVarCtx} {Γ : BC.LftCtx}
    {Ω Ω' : Env} (hinv : Env.SimInvariantPending D Δ Γ Ω) (hpre : Env.EndPinPremises D Δ Γ Ω)
    (h : Env.ExitWrapVStepSlrW_m561A D Δ Γ Ω Ω') :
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
  obtain ⟨hr, -, -, -, -, hb, hh, ha⟩ :=
    h.reorg hwf hinv.hiddenWf hinv.borrowDepAcyclic hinv.closedCycles
  obtain ⟨hinv', hto, hft, hvar, hk, hS, hkc, hP3⟩ := h.writeW.factsCore hinv hb hh ha
  obtain ⟨i, x, root, out, Q, T, n, αs, θ₀, τs, vs, ηs, ζ, φ, k, hk', P, L, ℓ, a₀, b₀, a, b,
    τ_p, τ_f, τs_f, v_c, v'_c, vis, f', hget, -, -, hrK, hwK, -, -, -, -, -, -, -, -, -, -, -,
    rfl⟩ := h
  exact ⟨hr, hinv', hpre.foldedWrite hget hrK hwK hh ha, hto, hft, hh, ha, hvar, hk, hS, hkc, hP3⟩

/-- **SLR-W in activated content keeps `sim_inv` with pins pending and the End-exit carries** (the
    twin of `Env.ExitWrapVStepSlrA_m512A.facts`; the pin premises by
    `Env.EndPinPremises.containerWrite`). -/
theorem Env.ExitWrapVStepSlrWA_m561A.facts {Δ : TyVarCtx} {Γ : BC.LftCtx}
    {Ω Ω' : Env} (hinv : Env.SimInvariantPending D Δ Γ Ω) (hpre : Env.EndPinPremises D Δ Γ Ω)
    (h : Env.ExitWrapVStepSlrWA_m561A D Δ Γ Ω Ω') :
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
  obtain ⟨hr, -, -, -, -, hb, hh, ha⟩ :=
    h.reorg hwf hinv.hiddenWf hinv.borrowDepAcyclic hinv.closedCycles
  obtain ⟨hinv', hto, hft, hvar, hk, hS, hkc, hP3⟩ := h.writeW.factsCore hinv hb hh ha
  obtain ⟨i, x, root, out, Q, u₀, c, c', τ_s, P, L, ℓ, a₀, b₀, a, b, τ_p, τ_f, τs_f, v_c,
    v'_c, vis, hget, -, -, hrK, hwK, hs, -, -, -, -, -, -, -, -, -, -, -, -, rfl⟩ := h
  have hKv : ∀ e, (u₀.actSet c').visibleChildAt e = none := fun e => by
    cases u₀ with
    | activatedResBorrow => simp [Value.actSet, Value.visibleChildAt]
    | activatedResLoan => simp [Value.actSet, Value.visibleChildAt]
    | _ => simp [Value.actStored] at hs
  exact ⟨hr, hinv', hpre.containerWrite hget hrK hwK (Value.actStored_toBC hs c') hKv hh ha, hto,
    hft, hh, ha, hvar, hk, hS, hkc, hP3⟩

/-- **SLR-W (either container) keeps `sim_inv` with pins pending and the End-exit carries.** -/
theorem Env.ExitWrapVStepSlrWG_m561A.facts {Δ : TyVarCtx} {Γ : BC.LftCtx}
    {Ω Ω' : Env} (hinv : Env.SimInvariantPending D Δ Γ Ω) (hpre : Env.EndPinPremises D Δ Γ Ω)
    (h : Env.ExitWrapVStepSlrWG_m561A D Δ Γ Ω Ω') :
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
  rcases h with h | h
  · exact h.facts hinv hpre
  · exact h.facts hinv hpre

end BorrowCheck.LLBCA

end
