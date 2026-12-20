module

public import BorrowCheck.LLBCA.Proofs.Sim.Reorg.FoldPassRCGen608
public import BorrowCheck.LLBCA.Proofs.Sim.Reorg.EndLifetimes.Cleanup.SubtypeAtLoanSet
public import BorrowCheck.LLBCA.Proofs.RetargetComplete

/-!
# The retarget cascade, generic part (rounds m606I / m608B; split in round m627B)

Proof-only. The part of `FoldPassRC606.lean` that does not depend on the fold pass's cascade kit
(RC-SPLIT, `reports/bc3-wB-m627.md`): it sits BELOW `ExitLive`, so the exit's RC-X producer can be
moved below `ExitLive` once the generic part of `Cleanup/WalkRC614.lean` is. The exact realization
(`RC608.realize`), the RC steps at an activated container / a fold field
(`fold_pass_rcStepA_m608`, `fold_pass_rcStepF_m608`, `rc_step`), the forward tracking and counts
(`RC608.Subtype.fwd` lives in `FoldPassRCGen608`), `frontier`, `opaque_cases`, the pinnability
lemmas, `Cont`, `Prog`. `FoldPassRC606.lean` keeps `goodBelow_none` and `rc_cascade` (which read
`BC.NormBad` / the pass's field-type lemmas, above `ExitLive`). Names unchanged.
-/

@[expose] public section

namespace BorrowCheck.LLBCA

namespace RC608

mutual
theorem adtCount_strictView : ∀ (v : Value), v.strictView.adtCount = v.adtCount
  | .tuple vs => by
      simp only [Value.strictView, Value.adtCount]
      exact adtCount_strictViews vs
  | .adt _ _ _ _ _ vs _ _ _ => by
      simp only [Value.strictView, Value.adtCount]
      rw [adtCount_strictViews vs]
  | .variants _ _ _ vs _ => by
      simp only [Value.strictView, Value.adtCount]
      rw [adtCount_strictViews vs]
  | .mutBorrow _ _ _ _ _ v => by
      simp only [Value.strictView, Value.adtCount]
      exact adtCount_strictView v
  | .virtualMutLoan _ _ v _ _ => by
      simp only [Value.strictView, Value.adtCount]
      exact adtCount_strictView v
  | .fakeMutLoan _ v => by
      simp only [Value.strictView, Value.adtCount]
      exact adtCount_strictView v
  | .shrLoan false _ none v => by
      simp only [Value.strictView, Value.adtCount]
      exact adtCount_strictView v
  | .shrLoan false _ (some _) v => by
      simp only [Value.strictView, Value.adtCount]
      exact adtCount_strictView v
  | .shrLoan true _ _ v => by
      simp only [Value.strictView, Value.adtCount]
      exact adtCount_strictView v
  | .resLoan _ _ _ _ _ v _ _ _ _ _ => by
      simp only [Value.strictView, Value.adtCount]
      exact adtCount_strictView v
  | .activatedResLoan _ _ _ _ _ v => by
      simp only [Value.strictView, Value.adtCount]
      exact adtCount_strictView v
  | .activatedResBorrow _ _ _ _ v => by
      simp only [Value.strictView, Value.adtCount]
      exact adtCount_strictView v
  | .box v => by
      simp only [Value.strictView, Value.adtCount]
      exact adtCount_strictView v
  | .bot (some v) _ => by
      simp only [Value.strictView, Value.adtCount]
      exact adtCount_strictView v
  | .deadMutBorrow _ _ _ _ _ (some v) => by
      simp only [Value.strictView, Value.adtCount]
      exact adtCount_strictView v
  | .deadShrBorrow _ _ _ (some v) => by
      simp only [Value.strictView, Value.adtCount]
      exact adtCount_strictView v
  | .ifThenElse _ _ v _ _ => by
      simp only [Value.strictView, Value.adtCount]
      exact adtCount_strictView v
  | .lit .. | .var .. | .mutLoan .. | .cyclicMutLoan .. | .cyclicMutBorrow .. | .pinnedMutBorrow ..
  | .shrBorrow .. | .resBorrow .. | .cyclicResLoan .. | .cyclicResBorrow .. | .fnPtr ..
  | .bot none _ | .deadMutBorrow _ _ _ _ _ none | .deadShrBorrow _ _ _ none => by
      simp only [Value.strictView]

theorem adtCount_strictViews : ∀ (vs : List Value),
    Values.adtCount (Values.strictView vs) = Values.adtCount vs
  | [] => rfl
  | v :: vs => by
      simp only [Values.strictView, Values.adtCount]
      rw [adtCount_strictView v, adtCount_strictViews vs]
end

/-- **The exact realization with the transport's keep-facts and the ADT count** (round m608B;
    `BC.Subtype.retargetValueResFfk` with `Value.FFKept`'s ADT bound, through the strict-view
    cleanup). -/
theorem realize {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : BC.LftCtx} {Α : BC.LftSet} {Ω : Env}
    {Λ : Finset LoanId} {v : Value} {τ' : BC.Ty} (hD : D.WellFormed)
    (hsub : BC.Subtype D Δ.toBC Γ Α v.toBC τ') (hal : v.AllValidLifetimes Γ)
    (hwt : v.WellFormed D Δ Γ Α) (hmutb : v.MutBorrowLinked D Δ Γ Ω)
    (hshared : v.SharedBorrowLinked D Δ Γ Ω) (hΛ : v.loanSet ⊆ Λ)
    (hvalid : BC.Ty.ValidLifetimes Γ τ') (hHL : v.HiddenLive Γ) (hAD : v.AnchorsDead Γ) :
    ∃ t, Subtype D Δ Γ Α Λ v t ∧ t.toBC = τ' ∧ t.AllValidLifetimes Γ ∧ t.WellFormed D Δ Γ Α ∧
      t.MutBorrowLinked D Δ Γ Ω ∧ t.SharedBorrowLinked D Δ Γ Ω ∧ v.ResKept t ∧ v.ACKept t ∧
      t.adtCount ≤ v.adtCount := by
  obtain ⟨w, hs, he, hw, hl, -, hkept⟩ := (transportSubtypeBackwardCoreHKeptF (Γh := Γ) hD hΛ hwt
    (Value.AllValidLifetimesH.of_valid hal) (fun _ h => h) rfl hvalid hsub hHL hAD).1
  have hl' : w.AllValidLifetimes Γ := hl.valid
  have hislands := hs.strictIslands hwt.strictIslands
  obtain ⟨hstrict, hcleanup⟩ := w.strictify hD hw hl' hislands
  have hcombined : Subtype D Δ Γ Α Λ v w.strictView := .transRule hs (hcleanup (Λ ∪ v.loanSet))
  obtain ⟨hmb, hsb⟩ := hcombined.linked hmutb hshared
  refine ⟨w.strictView, hcombined, w.strictView_toBC.trans he, Value.strictView_allLive hl',
    hstrict, hmb, hsb, Value.ResKept.trans hkept.2.1 w.resKept_strictView,
    Value.ACKept.trans hkept.2.2.1 w.acKept_strictView, ?_⟩
  rw [adtCount_strictView]
  exact hkept.2.2.2.2.1.1

/-- Companion to `RC608.realize` also exposing `v.ViewKept Γ t`. -/
theorem realize_vk {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : BC.LftCtx} {Α : BC.LftSet} {Ω : Env}
    {Λ : Finset LoanId} {v : Value} {τ' : BC.Ty} (hD : D.WellFormed)
    (hsub : BC.Subtype D Δ.toBC Γ Α v.toBC τ') (hal : v.AllValidLifetimes Γ)
    (hwt : v.WellFormed D Δ Γ Α) (hmutb : v.MutBorrowLinked D Δ Γ Ω)
    (hshared : v.SharedBorrowLinked D Δ Γ Ω) (hΛ : v.loanSet ⊆ Λ)
    (hvalid : BC.Ty.ValidLifetimes Γ τ') (hHL : v.HiddenLive Γ) (hAD : v.AnchorsDead Γ) :
    ∃ t, Subtype D Δ Γ Α Λ v t ∧ t.toBC = τ' ∧ t.AllValidLifetimes Γ ∧ t.WellFormed D Δ Γ Α ∧
      t.MutBorrowLinked D Δ Γ Ω ∧ t.SharedBorrowLinked D Δ Γ Ω ∧ v.ResKept t ∧ v.ACKept t ∧
      t.adtCount ≤ v.adtCount ∧ v.ViewKept Γ t := by
  obtain ⟨w, hs, he, hw, hl, -, hkept⟩ := (transportSubtypeBackwardCoreHKeptF (Γh := Γ) hD hΛ hwt
    (Value.AllValidLifetimesH.of_valid hal) (fun _ h => h) rfl hvalid hsub hHL hAD).1
  have hl' : w.AllValidLifetimes Γ := hl.valid
  have hislands := hs.strictIslands hwt.strictIslands
  obtain ⟨hstrict, hcleanup⟩ := w.strictify hD hw hl' hislands
  have hcombined : Subtype D Δ Γ Α Λ v w.strictView := .transRule hs (hcleanup (Λ ∪ v.loanSet))
  obtain ⟨hmb, hsb⟩ := hcombined.linked hmutb hshared
  refine ⟨w.strictView, hcombined, w.strictView_toBC.trans he, Value.strictView_allLive hl',
    hstrict, hmb, hsb, Value.ResKept.trans hkept.2.1 w.resKept_strictView,
    Value.ACKept.trans hkept.2.2.1 w.acKept_strictView, ?_,
    hkept.2.2.2.2.2.trans (fun hvl => (hs.pinOriginW (fun _ => False) hvl).1)
      (w.viewKept_strictView Γ)⟩
  rw [adtCount_strictView]
  exact hkept.2.2.2.2.1.1

theorem write_insideFoldedHidingAlong_above {root out c' : Value} {Pw R : PathElems}
    {a : Lifetime} (hw : Write root Pw c' out) (hh : root.InsideFoldedHidingAlong Pw a) :
    out.InsideFoldedHidingAlong (Pw ++ R) a := by
  obtain ⟨Q_f, e_f, S_f, T, n, αs, τs, vs, ηs, ζ, φ, hPw, hr_f, hη⟩ := hh
  subst hPw
  obtain ⟨u_f, u'_f, hr_u, hw_u, hw_out⟩ := Write.split hw
  cases Read.det hr_u hr_f
  cases hw_u with
  | base h _ => cases h
  | var hv _ => cases hv
  | derefBox hv _ => cases hv
  | derefMutBorrow hv _ => cases hv
  | cyclicMutBorrow hv _ => cases hv
  | pinnedMutBorrow hv _ => cases hv
  | virtualMutLoan hv _ => cases hv
  | fakeMutLoan hv _ => cases hv
  | bot hv _ => cases hv
  | deadMutBorrow hv _ => cases hv
  | deadShrBorrow hv _ => cases hv
  | shrLoan hv _ => cases hv
  | activatedResBorrow hv _ => cases hv
  | resLoan hv _ => cases hv
  | activatedResLoan hv _ => cases hv
  | cyclicResLoan hv _ => cases hv
  | fieldTuple hv _ => cases hv
  | fieldVariants hv _ => cases hv
  | ifThenElse hv _ => cases hv
  | fieldAdt hv _ _ hout _ =>
      cases hv
      exact ⟨Q_f, e_f, S_f ++ R, T, n, αs, τs, _, ηs, ζ, φ, by simp,
        hout ▸ hw_out.readback, hη⟩

private theorem rc_fksView_curPin2V {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ₀ : BC.LftCtx} {Ω : Env}
    {i : Nat} {x : String} {root out u u' c c' : Value} {Q : PathElems} {e : PathElem}
    (hinv : Env.SimInvariant D Δ Γ₀ [] Ω)
    (hcur : i < Ω.curFrame.bindings.length)
    (hget : Ω.bindings[i]? = some (.named x, root))
    (hb : RetargetedBindings D Δ Γ₀ Ω Ω.loanSet Ω.bindings (Ω.update i out).bindings)
    (hresB : BindingsResKept Ω.bindings (Ω.update i out).bindings)
    (hrK : Read root Q u) (hwK : Write root Q u' out) (htoU : u'.toBC = u.toBC)
    (hnvC : ∀ R, ¬ root.VisibleAlong (Q ++ e :: R))
    (hU_ne_mb : ∀ ℓ α₀ α τ_p_0 τ_p w, u ≠ .mutBorrow ℓ α₀ α τ_p_0 τ_p w)
    (hrAll : Read root (Q ++ [e]) c) (hwAll : Write root (Q ++ [e]) c' out)
    (hvlC : c.VmlLive (Env.hctx Γ₀ Ω))
    (hvkc : c.ViewKept (Env.hctx Γ₀ Ω) c')
    (hcont_hid : ∀ y ∈ c'.toBC.lifetimes, y ∈ Ω.hidden → root.InsideFoldedHidingAlong (Q ++ [e]) y) :
    Env.FksViewHidUnprot_m112D D Δ Γ₀ (Ω.update i out) ∧
      Env.CurHiddenPinned2V Γ₀ (Ω.update i out) := by
  have hcons : Env.consAnonList [] Ω = Ω := Env.consAnonList_nil Ω
  have hwal : Env.WellFormedAndLive D Δ Γ₀ Ω := hcons ▸ hinv.core.wellFormedAndLive
  have hD : D.WellFormed := hwal.declsWf
  have hhw : Env.HiddenWf Γ₀ Ω := hcons ▸ hinv.hiddenWf
  have hp2₀ : Ω.HiddenPinned2 Γ₀ := hcons ▸ hinv.hiddenPinned2.real
  have hp2V₀ : Env.CurHiddenPinned2V Γ₀ Ω := hcons ▸ hinv.curHiddenPinned2V
  have hfv : Env.FksViewHidUnprot_m112D D Δ Γ₀ Ω := hcons ▸ hinv.fksViewHidUnprot
  have hW : Env.hctx Γ₀ (Ω.update i out) = Env.hctx Γ₀ Ω := hb.hctx_eq rfl
  have hA : (Ω.update i out).anchors = Ω.anchors := hb.anchors_eq
  have hPeq : Env.prot Γ₀ Ω = Env.prot Γ₀ (Ω.update i out) :=
    Env.prot_congr_perm rfl fun p => by rw [hA]
  have hlen : (Ω.update i out).curFrame.bindings.length = Ω.curFrame.bindings.length :=
    Env.curFrame_bindings_length_update Ω i out
  have hrest : ∀ j, j ≠ i → (Ω.update i out).bindings[j]? = Ω.bindings[j]? := fun j hj => by
    rw [Env.bindings_update Ω i out hget]
    exact List.getElem?_set_ne (Ne.symm hj)
  have hfc := hb.forgetContextKillSteps' hD hinv.toNoP3 rfl
  have hrev := Write.reverse_tuD hwAll hrAll
  have hrevK := Write.reverse_tuD hwK hrK
  have hl : Ω.lookup i = some root := by simp [Env.lookup, hget]
  have hewAll : EnvWrite Ω ⟨i, Q ++ [e]⟩ c' (Ω.update i out) := .base hl hwAll rfl
  have haboveH : ∀ (R₀ R : PathElems) (b : Lifetime),
      (∀ b', c.InsideFoldedHidingAlong R₀ b' → c'.InsideFoldedHidingAlong R b') →
      root.InsideFoldedHidingAlong ((Q ++ [e]) ++ R₀) b →
      out.InsideFoldedHidingAlong ((Q ++ [e]) ++ R) b := by
    intro R₀ R b hH ⟨Q_f, e_f, S_f, T, n, αs, τs, vs, ηs, ζ, φ, hEq, hr_f, hη⟩
    rcases List.append_eq_append_iff.mp hEq with ⟨Q', hQ', hR₀⟩ | ⟨S', hS', hR₀⟩
    · have hr_c : Read c Q' (.adt T n false αs τs vs ηs ζ φ) :=
        Read.down_m18 hrAll (hQ' ▸ hr_f)
      obtain ⟨Qc, ec, Sc, Tc, nc, αsc, τsc, vsc, ηsc, ζc, φc, hRc, hrc', hηc⟩ :=
        hH b ⟨Q', e_f, S_f, T, n, αs, τs, vs, ηs, ζ, φ, hR₀, hr_c, hη⟩
      exact ⟨(Q ++ [e]) ++ Qc, ec, Sc, Tc, nc, αsc, τsc, vsc, ηsc, ζc, φc, by simp [hRc],
        hwAll.readback.append hrc', hηc⟩
    · cases S' with
      | nil =>
          simp only [List.append_nil] at hS'
          subst hS'
          cases Read.det hr_f hrAll
          obtain ⟨Qc, ec, Sc, Tc, nc, αsc, τsc, vsc, ηsc, ζc, φc, hRc, hrc', hηc⟩ :=
            hH b ⟨[], e_f, S_f, T, n, αs, τs, vs, ηs, ζ, φ, by simpa using hR₀.symm,
              .base rfl rfl, hη⟩
          exact ⟨(Q ++ [e]) ++ Qc, ec, Sc, Tc, nc, αsc, τsc, vsc, ηsc, ζc, φc, by simp [hRc],
            hwAll.readback.append hrc', hηc⟩
      | cons e₁ S₁ =>
          have hQf : root.InsideFoldedHidingAlong (Q ++ [e]) b :=
            ⟨Q_f, e₁, S₁, T, n, αs, τs, vs, ηs, ζ, φ, hS', hr_f, hη⟩
          exact write_insideFoldedHidingAlong_above hwAll hQf
  have htoAbove : ∀ {P' : PathElems} {ℓ : LoanId} {α₀ a : Lifetime} {τ_p_0 τ_p : BC.Ty}
      {w₀ w' : Value},
      ¬ (Q ++ [e]) <+: P' →
      Read root P' (.mutBorrow ℓ α₀ (some a) τ_p_0 τ_p w₀) →
      Read out P' (.mutBorrow ℓ α₀ (some a) τ_p_0 τ_p w') →
      w₀.toBC = w'.toBC := by
    intro P' ℓ α₀ a τ_p_0 τ_p w₀ w' hpre hr₀ hr'
    obtain ⟨n', hrn', hn'⟩ := Write.read_not_below_tuD hrev hr' hpre
    cases Read.det hrn' hr₀
    rcases hn' with heq | ⟨Z, hPZ, hZne, _⟩
    · cases heq
      rfl
    · rcases List.append_eq_append_iff.mp hPZ.symm with ⟨S, hQ, -⟩ | ⟨S', hP', hZ⟩
      · obtain ⟨m, m', hrm, hwm, hwout⟩ := Write.split (hQ ▸ hwK)
        cases Read.det hrm hr₀
        cases Read.det hwout.readback hr'
        have hru : Read (.mutBorrow ℓ α₀ (some a) τ_p_0 τ_p w₀) S u :=
          Read.down_m18 hr₀ (hQ ▸ hrK)
        have hbc := hwm.toBC_congr hru htoU
        simp only [Value.toBC, BC.Ty.mutBorrow.injEq] at hbc
        exact hbc.2.2.symm
      · cases S' with
        | nil =>
            simp only [List.append_nil] at hP'
            subst hP'
            exact (hU_ne_mb ℓ α₀ (some a) τ_p_0 τ_p w₀ (Read.det hrK hr₀)).elim
        | cons e₁ S₁ =>
            cases S₁ with
            | nil =>
                simp only [List.cons_append, List.nil_append, List.cons.injEq] at hZ
                exact (hZne hZ.2.symm).elim
            | cons e₂ S₂ =>
                simp at hZ
  constructor
  · intro π' ℓ α₀ a τ_p_0 τ_p w' hr hnv hne hnp
    obtain ⟨pos, P'⟩ := π'
    obtain ⟨b, v', htgt, hrd⟩ : ∃ b v', (Ω.update i out).bindings[pos]? = some (b, v') ∧
        Read v' P' (.mutBorrow ℓ α₀ (some a) τ_p_0 τ_p w') := by
      cases hr with
      | base hl' hrd =>
          obtain ⟨⟨b, v'⟩, htgt, hv⟩ := Option.map_eq_some_iff.mp hl'
          simp only at hv
          subst hv
          exact ⟨b, v', htgt, hrd⟩
    obtain ⟨⟨b₀, v⟩, hsrc, hb₀, -, hsub, -⟩ :=
      List.Forall₂.exists_of_getElem?_right hb.forall₂ htgt
    simp only at hb₀
    subst hb₀
    have hvl : v.VmlLive (Env.hctx Γ₀ Ω) :=
      VmlLive.of_allValidLifetimes (hwal.allLive _ (List.mem_of_getElem? hsrc))
    have hsubj : α₀ ∈ (Ω.update i out).hidden.toFinset \ Env.prot Γ₀ (Ω.update i out) ∨
        ∃ a', (some a : Option Lifetime) = some a' ∧
          a' ∈ (Ω.update i out).hidden.toFinset \ Env.prot Γ₀ (Ω.update i out) := by
      rcases hnp with ⟨hh, h1, -⟩ | ⟨h1, h2, -⟩
      · exact .inl (Finset.mem_sdiff.mpr ⟨hh, h1⟩)
      · exact .inr ⟨a, rfl, Finset.mem_sdiff.mpr ⟨h1, h2⟩⟩
    have hforget : (b₀ = .anon ∨ v'.ForgetBlockedAlong P' ∨
        ∃ (Q₁ : PathElems) (e₁ : PathElem) (R₁ : PathElems) (u₁ : Value) (r : LoanId),
          P' = Q₁ ++ e₁ :: R₁ ∧ Read v' Q₁ u₁ ∧ u₁.resLoanFlag = some (r, false)) →
        HasType D Δ ((Env.hctx Γ₀ (Ω.update i out)).killOpt (some a)) ∅ w' τ_p := by
      intro hctx
      rw [hW]
      exact hfc pos b₀ v' htgt P' ℓ α₀ (some a) τ_p_0 τ_p w' hrd hsubj hctx
    have hkeptNonVis : ∀ (P : PathElems) (w : Value),
        Read v P (.mutBorrow ℓ α₀ (some a) τ_p_0 τ_p w) →
        (b₀ = .anon ∨ ¬ v.VisibleAlong P) →
        w.toBC = w'.toBC → (∀ b, v.InsideFoldedHidingAlong P b → v'.InsideFoldedHidingAlong P' b) →
        HasType D Δ ((Env.hctx Γ₀ (Ω.update i out)).killOpt (some a)) ∅ w' τ_p := by
      intro P w hrP hvis hwP hH
      have hread : EnvRead Ω ⟨pos, P⟩ (.mutBorrow ℓ α₀ (some a) τ_p_0 τ_p w) :=
        .base (by simp [Env.lookup, hsrc]) hrP
      have hnvis : ¬ Ω.VisiblePath ⟨pos, P⟩ := by
        rintro ⟨x', u₁, hu, hvu⟩
        change Ω.bindings[pos]? = _ at hu
        rw [hsrc] at hu
        cases hu
        rcases hvis with hn | hn
        · cases hn
        · exact hn hvu
      have hT : ∀ β, Ω.InsideFoldedHiding ⟨pos, P⟩ β →
          (Ω.update i out).InsideFoldedHiding ⟨pos, P'⟩ β := by
        intro β hi
        obtain ⟨b₁, u₁, hu, hiu⟩ := Env.insideFoldedHiding_iff_along.mp hi
        change Ω.bindings[pos]? = _ at hu
        rw [hsrc] at hu
        cases hu
        exact Env.insideFoldedHiding_iff_along.mpr ⟨b₀, v', htgt, hH β hiu⟩
      have hexBack : ∀ {y : Lifetime}, ¬ (Ω.update i out).InsideFoldedHidingChain ⟨pos, P'⟩ y →
          ¬ Ω.InsideFoldedHidingChain ⟨pos, P⟩ y := by
        intro y hex hi
        refine hex ?_
        rcases Env.InsideFoldedHidingChain.iff_exists.mp hi with hi | ⟨η, hη, hi⟩
        · exact Env.InsideFoldedHidingChain.iff_exists.mpr (.inl (hT y hi))
        · have hi' := hT η hi
          have hηh : η ∈ (Ω.update i out).hidden := by
            obtain ⟨π_f, e₁, S₁, T, n, αs, τs, υs, ηs, ζ, φ, -, -, hr₁, hm⟩ := hi'
            exact EnvRead.hidden_subset hr₁ η (by simp [Value.hidden, hm])
          exact Env.InsideFoldedHidingChain.iff_exists.mpr (.inr ⟨η,
            Env.chain_of_hidden (fun p hp => by rw [hA]; exact hp)
              (fun _ _ h _ => Env.mem_hidden_of_mem_anchors (by rw [hA]; exact h)) hη hηh, hi'⟩)
      have hnpΩ : (α₀ ∈ Ω.hidden.toFinset ∧ α₀ ∉ Env.prot Γ₀ Ω ∧
            ¬ Ω.InsideFoldedHidingChain ⟨pos, P⟩ α₀) ∨
          (a ∈ Ω.hidden.toFinset ∧ a ∉ Env.prot Γ₀ Ω ∧
            ¬ Ω.InsideFoldedHidingChain ⟨pos, P⟩ a) :=
        hnp.imp
          (fun ⟨hh, hnp', hex⟩ => ⟨by rw [← hb.hidden_eq]; exact hh, by rwa [hPeq], hexBack hex⟩)
          (fun ⟨hh, hnp', hex⟩ => ⟨by rw [← hb.hidden_eq]; exact hh, by rwa [hPeq], hexBack hex⟩)
      have hk := hfv ⟨pos, P⟩ ℓ α₀ a τ_p_0 τ_p w hread hnvis hne hnpΩ
      rw [hW]
      unfold HasType at hk ⊢
      rwa [hwP] at hk
    rcases hnp with ⟨hh, hnpα, hex⟩ | ⟨hah, hnpa, hex⟩
    · have hα₀ : α₀ ∈ Ω.hidden := by
        rw [← hb.hidden_eq]
        exact List.mem_toFinset.mp hh
      have hsrcPin : ∀ (x' : String) (P : PathElems) (α₁ : Option Lifetime) (τ₁ : BC.Ty)
          (w : Value), Ω.bindings[pos]? = some (.named x', v) →
          Read v P (.mutBorrow ℓ α₀ α₁ τ_p_0 τ₁ w) →
          v.PinnableAlong (fun η => η = α₀ ∨ η ∈ Ω.chain α₀) P → False :=
        fun x' P α₁ τ₁ w hx hrP hpP =>
          hnpα (hPeq ▸ hp2₀ ⟨pos, P⟩ ℓ α₀ α₁ τ_p_0 τ₁ w
            (.base (by simp [Env.lookup, hx]) hrP) ⟨x', v, hx, hpP⟩ hα₀)
      have hkeptAt : ∀ (P : PathElems) (w : Value),
          Read v P (.mutBorrow ℓ α₀ (some a) τ_p_0 τ_p w) →
          w.toBC = w'.toBC → (∀ b, v.InsideFoldedHidingAlong P b → v'.InsideFoldedHidingAlong P' b) →
          HasType D Δ ((Env.hctx Γ₀ (Ω.update i out)).killOpt (some a)) ∅ w' τ_p := by
        intro P w hrP hwP hH
        by_cases hvis : b₀ = .anon ∨ ¬ v.VisibleAlong P
        · exact hkeptNonVis P w hrP hvis hwP hH
        · simp only [not_or, not_not] at hvis
          obtain ⟨hnamed, hva⟩ := hvis
          cases b₀ with
          | anon => exact absurd rfl hnamed
          | named x' =>
              exact (hsrcPin x' P (some a) τ_p w hsrc hrP (hva.pinnableAlong
                (UnfoldedClean.of_wellFormed hD (hwal.mono_allowDead.bindingsWf _
                  (List.mem_of_getElem? hsrc))))).elim
      have hc : Ω.chain α₀ = (Ω.update i out).chain α₀ :=
        Env.chain_congr hb.hidden_eq.symm hb.anchors_eq.symm α₀
      rcases hsub.mbOrigin (fun η => η = α₀ ∨ η ∈ (Ω.update i out).chain α₀) hvl P'
          ⟨ℓ, α₀, some a, τ_p_0, τ_p, w'.toBC⟩ w' hrd rfl with
        ⟨P, w, hrP, hwP, hH, -, -⟩ | ⟨P, α₁, τ₁, w, hrP, hpP, hrl⟩ | hfb | ⟨a', ha', hh'⟩
      · exact hkeptAt P w hrP hwP hH
      · cases b₀ with
        | anon => exact hforget (.inl rfl)
        | named x' =>
            by_cases hRL : ∃ (P₁ : PathElems) (e₁ : PathElem) (P₂ : PathElems) (u₁ : Value)
                (r : LoanId), P = P₁ ++ e₁ :: P₂ ∧ Read v P₁ u₁ ∧ u₁.resLoanFlag = some (r, false)
            · obtain ⟨P₁, e₁, P₂, u₁, r, hP, hu₁, hf⟩ := hRL
              have hid : u₁.resLoanId = some r := by
                cases u₁ with
                | resLoan res =>
                    simp only [Value.resLoanFlag, Option.some.injEq, Prod.mk.injEq] at hf
                    simp [Value.resLoanId, hf.1]
                | _ => simp [Value.resLoanFlag] at hf
              obtain ⟨Q₁, e', Q₂, u'', hQ₁, hu', hr'⟩ := hrl r ⟨P₁, e₁, P₂, u₁, hP, hu₁, hid⟩
              obtain ⟨res', hf'⟩ := Value.resLoanFlag_of_resLoanId hr'
              cases res' with
              | false => exact hforget (.inr (.inr ⟨Q₁, e', Q₂, u'', r, hQ₁, hu', hf'⟩))
              | true =>
                  exact (hb.keep_of_resKept hinv.toNoP3 hresB pos _ v v' hsrc htgt r P₁ Q₁ u₁ u''
                    hu₁ hf hu' hf').elim
            · refine (hsrcPin x' P α₁ τ₁ w hsrc hrP fun P₁ e₁ P₂ u₁ hP hu₁ hblk => ?_).elim
              rw [hc] at hblk
              by_cases hid : u₁.resLoanId = none
              · exact hpP P₁ e₁ P₂ u₁ hP hu₁ ⟨hblk, hid⟩
              · obtain ⟨r, hr⟩ := Option.ne_none_iff_exists'.mp hid
                exact hRL ⟨P₁, e₁, P₂, u₁, r, hP, hu₁, Value.resLoanFlag_of_pinBlocks hr hblk⟩
      · exact hforget (.inr (.inl hfb))
      · refine absurd (Env.InsideFoldedHidingChain.iff_exists.mpr ?_) hex
        rcases ha' with rfl | hη
        · exact .inl (Env.insideFoldedHiding_iff_along.mpr ⟨b₀, v', htgt, hh'⟩)
        · exact .inr ⟨a', hη, Env.insideFoldedHiding_iff_along.mpr ⟨b₀, v', htgt, hh'⟩⟩
    · have haΩ : a ∈ Ω.hidden := by
        rw [← hb.hidden_eq]
        exact List.mem_toFinset.mp hah
      by_cases hpos : pos = i
      · subst hpos
        obtain rfl : root = v := by
          rw [hget] at hsrc
          exact (Prod.mk.inj (Option.some.inj hsrc)).2
        obtain rfl : out = v' := by
          rw [Env.bindings_update Ω pos out hget,
            List.getElem?_set_self (List.getElem?_eq_some_iff.mp hget).1] at htgt
          exact (Prod.mk.inj (Option.some.inj htgt)).2
        obtain rfl : b₀ = .named x := by
          rw [hget] at hsrc
          exact (Prod.mk.inj (Option.some.inj hsrc)).1.symm
        by_cases hpre : (Q ++ [e]) <+: P'
        · obtain ⟨R, rfl⟩ := hpre
          have hrR : Read c' R (.mutBorrow ℓ α₀ (some a) τ_p_0 τ_p w') :=
            Read.down_m18 hwAll.readback hrd
          rcases hvkc hvlC R ℓ α₀ a τ_p_0 τ_p w' hrR with
            ⟨R₀, w₀, hrR₀, hw₀, hH₀, -, -, -⟩ | hfb | hrf | ho
          · refine hkeptNonVis ((Q ++ [e]) ++ R₀) w₀ (hrAll.append hrR₀) (.inr ?_) hw₀
              (fun b => haboveH R₀ R b hH₀)
            simpa using hnvC R₀
          · obtain ⟨Q₁, e₁, R₁, u₁, hR, hu₁, hblk⟩ := hfb
            exact hforget (.inr (.inl ⟨(Q ++ [e]) ++ Q₁, e₁, R₁, u₁, by simp [hR],
              hwAll.readback.append hu₁, hblk⟩))
          · obtain ⟨Q₁, e₁, R₁, u₁, r, hR, hu₁, hf⟩ := hrf
            exact hforget (.inr (.inr ⟨(Q ++ [e]) ++ Q₁, e₁, R₁, u₁, r, by simp [hR],
              hwAll.readback.append hu₁, hf⟩))
          · have ha_mem : a ∈ c'.toBC.lifetimes := Value.InOpenBC.mem_toBC hrR ho
            have hhi := write_insideFoldedHidingAlong_above (R := R) hwAll (hcont_hid a ha_mem haΩ)
            exact absurd (Env.InsideFoldedHidingChain.iff_exists.mpr
              (.inl (Env.insideFoldedHiding_iff_along.mpr ⟨.named x, out, htgt, hhi⟩))) hex
        · obtain ⟨n', hrn', hn'⟩ := Write.read_not_below_tuD hrev hrd hpre
          obtain ⟨w₀, rfl⟩ : ∃ w₀, n' = .mutBorrow ℓ α₀ (some a) τ_p_0 τ_p w₀ := by
            rcases hn' with rfl | ⟨Z, -, hZ, hwZ⟩
            · exact ⟨w', rfl⟩
            · exact Write.mutBorrow_fwd_tuD hwZ hZ
          have hnq : ∀ (e₁ : PathElem) (S₁ : PathElems),
              (⟨pos, P'⟩ : Path) ≠ (⟨pos, Q ++ [e]⟩ : Path) ++ (e₁ :: S₁) := by
            intro e₁ S₁ heq
            exact hpre ⟨e₁ :: S₁, (congrArg Path.projs heq).symm⟩
          have hnv₀ : ¬ root.VisibleAlong P' := fun hv₀ =>
            hnv ((hewAll.visiblePath_iff ⟨pos, P'⟩ hnq).mpr ⟨x, root, hget, hv₀⟩)
          have hH₀ : ∀ b, root.InsideFoldedHidingAlong P' b → out.InsideFoldedHidingAlong P' b := by
            intro b hb'
            have hi := (hewAll.insideFoldedHiding_iff ⟨pos, P'⟩ hnq).mpr
              (Env.insideFoldedHiding_iff_along.mpr ⟨.named x, root, hget, hb'⟩)
            obtain ⟨b₁, u₁, hu₁, hiu⟩ := Env.insideFoldedHiding_iff_along.mp hi
            change (Ω.update pos out).bindings[pos]? = _ at hu₁
            rw [htgt] at hu₁
            cases hu₁
            exact hiu
          exact hkeptNonVis P' w₀ hrn' (.inr hnv₀) (htoAbove hpre hrn' hrd) hH₀
      · rw [hrest pos hpos, hsrc] at htgt
        obtain ⟨-, rfl⟩ := Prod.mk.inj (Option.some.inj htgt)
        have hnv₀ : b₀ = .anon ∨ ¬ v.VisibleAlong P' := by
          cases b₀ with
          | anon => exact .inl rfl
          | named x' =>
              refine .inr fun hv₀ => hnv ⟨x', v, ?_, hv₀⟩
              change (Ω.update i out).bindings[pos]? = some (.named x', v)
              rw [hrest pos hpos, hsrc]
        exact hkeptNonVis P' w' hrd hnv₀ rfl fun _ h => h
  · refine hp2V₀.transport ?_ (fun a ha => hb.hidden_eq ▸ ha)
      (Env.prot_congr rfl hb.hidden_eq.symm hb.anchors_eq.symm).subset
    rintro ⟨pos, P'⟩ ℓ α₀ a τ_p_0 τ_p w' hr hnotcur ⟨x', root', hb', hal'⟩ ha'
    have haΩ : a ∈ Ω.hidden := hb.hidden_eq ▸ ha'
    have hrd : Read root' P' (.mutBorrow ℓ α₀ (some a) τ_p_0 τ_p w') := by
      cases hr with
      | base hl' hrd =>
          have hlk : (Ω.update i out).lookup pos = some root' := by simp [Env.lookup, hb']
          rw [Option.some.inj (hl'.symm.trans hlk)] at hrd
          exact hrd
    obtain ⟨⟨b₀, v⟩, hsb, hb₀, -, hsub, -⟩ :=
      List.Forall₂.exists_of_getElem?_right hb.forall₂ hb'
    simp only at hb₀
    subst hb₀
    have hvl : v.VmlLive (Env.hctx Γ₀ Ω) :=
      VmlLive.of_allValidLifetimes (hwal.allLive _ (List.mem_of_getElem? hsb))
    have hc : Ω.chain a = (Ω.update i out).chain a :=
      Env.chain_congr hb.hidden_eq.symm hb.anchors_eq.symm a
    obtain ⟨P₁, w₁, hrP₁⟩ : ∃ P₁ w₁, Read v P₁ (.mutBorrow ℓ α₀ (some a) τ_p_0 τ_p w₁) := by
      by_cases hpos : pos = i
      · subst hpos
        have hroot : v = root := by
          rw [hget] at hsb
          exact (Prod.mk.inj (Option.some.inj hsb)).2.symm
        have hout' : root' = out := by
          rw [Env.bindings_update Ω pos out hget,
            List.getElem?_set_self (List.getElem?_eq_some_iff.mp hget).1] at hb'
          exact (Prod.mk.inj (Option.some.inj hb')).2.symm
        subst hroot hout'
        by_cases hpre : (Q ++ [e]) <+: P'
        · obtain ⟨R, rfl⟩ := hpre
          have hrR : Read c' R (.mutBorrow ℓ α₀ (some a) τ_p_0 τ_p w') :=
            Read.down_m18 hwAll.readback hrd
          rcases hvkc hvlC R ℓ α₀ a τ_p_0 τ_p w' hrR with
            ⟨R₀, w₀, hrR₀, -, -, -, -, -⟩ | hfb | hrf | ho
          · exact ⟨(Q ++ [e]) ++ R₀, w₀, hrAll.append hrR₀⟩
          · obtain ⟨Q₁, e₁, R₁, u₁, hR, hu₁, hblk⟩ := hfb
            exfalso
            refine hal' ((Q ++ [e]) ++ Q₁) e₁ R₁ u₁ (by simp [hR]) (hwAll.readback.append hu₁) ?_
            cases u₁ with
            | bot o _ => cases o with | none => simp [Value.IsForgetBlocker] at hblk | some _ => trivial
            | deadMutBorrow _ _ _ _ _ o => cases o with | none => simp [Value.IsForgetBlocker] at hblk | some _ => trivial
            | deadShrBorrow _ _ _ o => cases o with | none => simp [Value.IsForgetBlocker] at hblk | some _ => trivial
            | virtualMutLoan | cyclicResLoan => trivial
            | _ => simp [Value.IsForgetBlocker] at hblk
          · obtain ⟨Q₁, e₁, R₁, u₁, r, hR, hu₁, hf⟩ := hrf
            exfalso
            refine hal' ((Q ++ [e]) ++ Q₁) e₁ R₁ u₁ (by simp [hR]) (hwAll.readback.append hu₁) ?_
            cases u₁ with
            | resLoan res =>
                simp only [Value.resLoanFlag, Option.some.injEq, Prod.mk.injEq] at hf
                obtain ⟨-, rfl⟩ := hf
                trivial
            | _ => simp [Value.resLoanFlag] at hf
          · exfalso
            have ha_mem : a ∈ c'.toBC.lifetimes := Value.InOpenBC.mem_toBC hrR ho
            obtain ⟨Q_f, e_f, S_f, T, n, αs, τs, vs, ηs, ζ, φ, hEq, hr_f, hη⟩ :=
              write_insideFoldedHidingAlong_above (R := R) hwAll (hcont_hid a ha_mem haΩ)
            exact hal' Q_f e_f S_f _ hEq hr_f ⟨a, hη, .inl rfl⟩
        · obtain ⟨n', hrn', hn'⟩ := Write.read_not_below_tuD hrev hrd hpre
          rcases hn' with rfl | ⟨Z, -, hZ, hwZ⟩
          · exact ⟨P', w', hrn'⟩
          · obtain ⟨w₁, rfl⟩ := Write.mutBorrow_fwd_tuD hwZ hZ
            exact ⟨P', w₁, hrn'⟩
      · rw [hrest pos hpos, hsb] at hb'
        obtain ⟨-, rfl⟩ := Prod.mk.inj (Option.some.inj hb')
        exact ⟨P', w', hrd⟩
    obtain ⟨P₂, α₁, τ₁, w₂, hrP₂, hpP₂, hrl⟩ :=
      (hsub.pinOriginW (fun η => η = a ∨ η ∈ (Ω.update i out).chain a) hvl).2
        P' ℓ α₀ (some a) τ_p_0 τ_p w' hrd
        (fun Q₁ e₁ Q₂ u₁ hP hu₁ hblk => hal' Q₁ e₁ Q₂ u₁ hP hu₁ hblk.1)
    have hkeep := hb.keep_of_resKept hinv.toNoP3 hresB pos _ v root' hsb hb'
    have hpin₂ : Ω.PinnablePath a ⟨pos, P₂⟩ := by
      refine ⟨x', v, hsb, fun Q₁ e₁ Q₂ u₁ hP hu₁ hblk => ?_⟩
      rw [hc] at hblk
      by_cases hid : u₁.resLoanId = none
      · exact hpP₂ Q₁ e₁ Q₂ u₁ hP hu₁ ⟨hblk, hid⟩
      · obtain ⟨r, hr⟩ := Option.ne_none_iff_exists'.mp hid
        obtain ⟨R₁, e', R₂, u'', hR, hu', hr'⟩ := hrl r ⟨Q₁, e₁, Q₂, u₁, hP, hu₁, hr⟩
        exact hkeep r Q₁ R₁ u₁ u'' hu₁ (Value.resLoanFlag_of_pinBlocks hr hblk) hu'
          (Value.resLoanFlag_of_not_pinBlocks hr' (hal' R₁ e' R₂ u'' hR hu'))
    have hr₁ : EnvRead Ω ⟨pos, P₁⟩ (.mutBorrow ℓ α₀ (some a) τ_p_0 τ_p w₁) :=
      .base (by simp [Env.lookup, hsb]) hrP₁
    have hr₂ : EnvRead Ω ⟨pos, P₂⟩ (.mutBorrow ℓ α₀ α₁ τ_p_0 τ₁ w₂) :=
      .base (by simp [Env.lookup, hsb]) hrP₂
    have hpath := hwal.toWellFormed.borrowUnique hr₁ hr₂ rfl rfl
    have hPeq : P₁ = P₂ := (congrArg Path.projs hpath).symm
    subst hPeq
    have hcur₀ : ¬ Ω.OutsideCurFrame ⟨pos, P₁⟩ := by
      intro hout
      apply hnotcur
      unfold Env.OutsideCurFrame at hout ⊢
      rwa [hlen]
    cases EnvRead.det hr₁ hr₂
    exact ⟨⟨pos, P₁⟩, ℓ, α₀, τ_p_0, τ_p, w₁, hr₁, hcur₀, hpin₂⟩

/-- Positional loan uniqueness of a value read in a well-formed environment. -/
theorem LoanUniqueIn.of_envRead {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : BC.LftCtx} {Ω : Env}
    {ad : Bool} (hwf : Env.WellFormed D Δ Γ Ω ad) {π : Path} {v : Value} (hr : EnvRead Ω π v) :
    LoanUniqueIn v := fun hP hP' hu hu' => by
  have h := hwf.loanUnique (hr.append hP) (hr.append hP') hu hu'
  simpa using h.symm

/-- The content of an activated node is typed at the node's stored type. -/
theorem actStored_hasType {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : BC.LftCtx} {Α : BC.LftSet}
    {ad : Bool} {u c : Value} {τ : BC.Ty} (h : u.actStored = some τ)
    (hc : u.childAt .loan = some c) (hwf : u.WellFormed D Δ Γ Α ad) :
    BC.Subtype D Δ.toBC Γ Α c.toBC τ := by
  cases u with
  | activatedResBorrow =>
      simp only [Value.childAt, Option.some.injEq] at hc
      subst hc
      simp only [Value.actStored, Option.some.injEq] at h
      subst h
      exact hwf.2.2
  | activatedResLoan =>
      simp only [Value.childAt, Option.some.injEq] at hc
      subst hc
      simp only [Value.actStored, Option.some.injEq] at h
      subst h
      exact hwf.2.2.2
  | _ => simp [Value.actStored] at h

/-- The stored type of a valid activated node is valid. -/
theorem actStored_valid {Γ : BC.LftCtx} {u : Value} {τ : BC.Ty} (h : u.actStored = some τ)
    (hal : u.AllValidLifetimes Γ) : BC.Ty.ValidLifetimes Γ τ := by
  cases u with
  | activatedResBorrow =>
      simp only [Value.actStored, Option.some.injEq] at h
      subst h
      obtain ⟨-, hβ, -, hvp, hvf⟩ := hal
      simp only [BC.Ty.ValidLifetimes_mutBorrow, BC.LftVar.monadLift_eq_ofOpt, BC.LftValidV_ofOpt]
      exact ⟨hβ, hvf, hvp⟩
  | activatedResLoan =>
      simp only [Value.actStored, Option.some.injEq] at h
      subst h
      obtain ⟨-, hβ, -, -, -, hvf⟩ := hal
      simp only [BC.Ty.ValidLifetimes_mutLoan, BC.LftVar.monadLift_eq_ofOpt, BC.LftValidV_ofOpt]
      exact ⟨hβ, hvf⟩
  | _ => simp [Value.actStored] at h

/-- The content of an activated node is a folded-spine step of it. -/
theorem actStored_spine {u c : Value} {τ : BC.Ty} (h : u.actStored = some τ)
    (hc : u.childAt .loan = some c) : u.FoldedSpineAlong [.loan] := by
  cases u with
  | activatedResBorrow =>
      simp only [Value.childAt, Option.some.injEq] at hc
      subst hc
      trivial
  | activatedResLoan =>
      simp only [Value.childAt, Option.some.injEq] at hc
      subst hc
      trivial
  | _ => simp [Value.actStored] at h

private theorem sum_map_set_m608 {f : BC.Binder × Value → Nat} :
    ∀ {l : List (BC.Binder × Value)} {i : Nat} {x y : BC.Binder × Value}, l[i]? = some y →
      ((l.set i x).map f).sum + f y = (l.map f).sum + f x
  | [], _, _, _, h => by simp at h
  | a :: l, 0, x, y, h => by
      simp only [List.getElem?_cons_zero, Option.some.injEq] at h
      subst h
      simp only [List.set_cons_zero, List.map_cons, List.sum_cons]
      omega
  | a :: l, i + 1, x, y, h => by
      simp only [List.getElem?_cons_succ] at h
      have ih := sum_map_set_m608 (f := f) (x := x) h
      simp only [List.set_cons_succ, List.map_cons, List.sum_cons]
      omega

/-- The open mutable borrows of a one-binding update. -/
theorem openMbCount_update_add {Ω : Env} {i : Nat} {b : BC.Binder} {root out : Value}
    (hget : Ω.bindings[i]? = some (b, root)) :
    (Ω.update i out).openMbCount + root.openMbCount = Ω.openMbCount + out.openMbCount := by
  unfold Env.openMbCount
  rw [Env.bindings_update Ω i out hget]
  exact sum_map_set_m608 (f := fun q => q.2.openMbCount) hget

/-- `Value.actSet_ne_mutBorrow_m152A` (`FoldPassActWrap.lean`, above `ExitLive`), restated here so
    the RC step stays below `ExitLive` (round m627B, RC-SPLIT). -/
theorem actSet_ne_mutBorrow_m627B {u c' : Value} {τ : BC.Ty} (hs : u.actStored = some τ)
    (ℓ : LoanId) (α₀ : Lifetime) (α : Option Lifetime) (τ_p_0 τ_p : BC.Ty) (w : Value) :
    u.actSet c' ≠ .mutBorrow ℓ α₀ α τ_p_0 τ_p w := by
  cases u with
  | activatedResBorrow => simp [Value.actSet]
  | activatedResLoan => simp [Value.actSet]
  | _ => simp [Value.actStored] at hs

/-- **RC-STEP at an activated container** (round m608B): in the current-frame binding `i`, the
    content `c` of the activated node `u` read at a pin path `Q` is re-realized EXACTLY against `u`'s
    stored type (`RC608.realize`), `u ↦ u.actSet c'`; a pass step keeping the BC view, with the
    realization's facts and the counts of the write. -/
theorem fold_pass_rcStepA_m608 {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ₀ : BC.LftCtx}
    {A : Lifetime → Prop} {Ω : Env} (hinv : Env.SimInvariant D Δ Γ₀ [] Ω)
    (hdvp : Env.DeadVisiblePinnedP A Ω) {i : Nat} {x : String} {root u c : Value}
    {Q : PathElems} {τ_s : BC.Ty}
    (hcur : i < Ω.curFrame.bindings.length) (hget : Ω.bindings[i]? = some (.named x, root))
    (hpQ : root.PinAlong Q) (hrK : Read root Q u) (hs : u.actStored = some τ_s)
    (hc : u.childAt .loan = some c)
    (hcont_hid : ∀ y ∈ τ_s.lifetimes, y ∈ Ω.hidden → root.InsideFoldedHidingAlong (Q ++ [.loan]) y) :
    ∃ c' out, Write root (Q ++ [.loan]) c' out ∧ Read out Q (u.actSet c') ∧
      Env.FoldPassStep D Δ Γ₀ A Ω (Ω.update i out) ∧
      (Ω.update i out).bindings[i]? = some (.named x, out) ∧ c'.toBC = τ_s ∧
      Subtype D Δ (Env.hctx Γ₀ Ω) (Value.alphaAt (Env.hctx Γ₀ Ω) ∅ root Q) Ω.loanSet c c' ∧
      c.VmlLive (Env.hctx Γ₀ Ω) ∧ c'.adtCount ≤ c.adtCount ∧ c.ResKept c' ∧
      LoanUniqueIn c ∧ LoanUniqueIn c' ∧
      (Ω.update i out).rlTrueCount + c.rlTrueCount = Ω.rlTrueCount + c'.rlTrueCount ∧
      (Ω.update i out).openMbCount + c.openMbCount = Ω.openMbCount + c'.openMbCount := by
  have hcons : Env.consAnonList [] Ω = Ω := by simp [Env.consAnonList]
  have hwf : Env.WellFormedAndLive D Δ Γ₀ Ω := hcons ▸ hinv.core.wellFormedAndLive
  have hhw : Env.HiddenWf Γ₀ Ω := hcons ▸ hinv.hiddenWf
  have hD : D.WellFormed := hwf.declsWf
  have hmem : (BC.Binder.named x, root) ∈ Ω.bindings := List.mem_of_getElem? hget
  have hl : Ω.lookup i = some root := by simp [Env.lookup, hget]
  have hQ : root.FoldedSpineAlong Q := Value.PinAlong.foldedSpine Q hpQ
  set Γh := Env.hctx Γ₀ Ω
  set ΑK := Value.alphaAt Γh ∅ root Q
  have hwfRoot := hwf.bindingsWf _ hmem
  have hwfK : u.WellFormed D Δ Γh ΑK := Value.WellFormed.read_at_spine hrK hwfRoot hQ
  have hwfc : c.WellFormed D Δ Γh ΑK := Value.actStored_wellFormed hs hc hwfK
  have hty : BC.Subtype D Δ.toBC Γh ΑK c.toBC τ_s := actStored_hasType hs hc hwfK
  have hrootRead : EnvRead Ω ⟨i, []⟩ root := .base hl (.base rfl rfl)
  have hrAll : Read root (Q ++ [.loan]) c := hrK.append (Read.cons_iff.mpr ⟨c, hc, .base rfl rfl⟩)
  have hrc : EnvRead Ω ⟨i, Q ++ [.loan]⟩ c := .base hl hrAll
  have halc : c.AllValidLifetimes Γh := hwf.allLive_read_hctx hrc
  have halu : u.AllValidLifetimes Γh := hwf.allLive_read_hctx (EnvRead.base (π := ⟨i, Q⟩) hl hrK)
  have hHLc : c.HiddenLive Γh := fun η hη =>
    (Env.hctx_live_mem_iff Γ₀ Ω η).mpr (.inr (hrc.hidden_subset η hη))
  have hsp : root.FoldedSpineAlong (Q ++ [.loan]) :=
    (Value.FoldedSpineAlong.append_iff_tuD hrK).mpr ⟨hQ, actStored_spine hs hc⟩
  have hbot : PathElem.bot ∉ Q ++ [.loan] := hsp.var_bot_not_mem.2
  have hADany : ∀ Γa : BC.LftCtx, c.AnchorsDead Γa := fun _ =>
    Read.anchorsDead_of_binding hhw hmem hrAll hbot
  obtain ⟨c', hsc, hto', halc', hwfc', -, -, hres, hac, hadt, hvkc⟩ := realize_vk (Ω := Ω) (Λ := Ω.loanSet)
    hD hty halc hwfc (hwf.mutBorrowLinked_hctx_of_envRead hrc)
    (hwf.sharedBorrowLinked_hctx_of_envRead hrc) hrc.loanSet_subset (actStored_valid hs halu)
    hHLc (hADany Γh)
  obtain ⟨out, hwK⟩ := read_write_exists hrK (u.actSet c')
  have hwAll : Write root (Q ++ [.loan]) c' out := Write.append hrK (Value.actStored_write hs c') hwK
  have hre : BC.Subtype D Δ.toBC Γh ΑK c'.toBC τ_s := by
    rw [hto']
    exact .reflOld rfl
  have hwfK' : (u.actSet c').WellFormed D Δ Γh ΑK := Value.WellFormed.actSet hs hwfK hwfc' hre
  have hto : (u.actSet c').toBC = u.toBC := Value.actStored_toBC hs c'
  have hsK : Subtype D Δ Γh ΑK Ω.loanSet u (u.actSet c') := Subtype.actSet hs hc hwfK hsc hre
  have hs' : Subtype D Δ Γh ∅ Ω.loanSet root out :=
    Subtype.congr_of_toBC_eq_at_m109C hD Q hQ hrK hwK hto hwfRoot.to_allowDead
      hrootRead.loanSet_subset hsK
  have hHL : root.HiddenLive Γh := fun η hη =>
    (Env.hctx_live_mem_iff Γ₀ Ω η).mpr (.inr (hrootRead.hidden_subset η hη))
  have hwfOut := hwK.wellFormed_strict hwfRoot (hwfRoot.subtype (hHL := hHL) hD hs') hwfK'
  have halRoot : root.AllValidLifetimes Γh := hwf.allLive_read_hctx hrootRead
  have halOut := halRoot.write hwAll halc'
  obtain ⟨hmbOut, hsbOut⟩ := hs'.linked (hwf.mutBorrowLinked_hctx_of_envRead hrootRead)
    (hwf.sharedBorrowLinked_hctx_of_envRead hrootRead)
  have hb := RetargetedBindings.updateNamed hwf hget rfl hs' halOut hwfOut hmbOut hsbOut
    (Value.ACKept.of_anchors (hwAll.anchors_of_anchors hrAll
      ⟨fun h => (hac h).1, fun h => (hac (hADany _)).2 h⟩))
  have hwf' := hb.wellFormedAndLive_of_hidden_eq hD (hwf.mono_allowDead)
  have hvv := Env.VariantsValid.update_of_hiddenWf_m637 hwf'.allLive hhw hget hb.hidden_eq
    (hwK.toBC_congr hrK hto)
  have hreorg : Reorg D Δ Γ₀ Ω Γ₀ (Ω.update i out) :=
    Reorg.single (DirectReorg.subtype rfl (hb.envSubtype (Env.frames_update _ _ _).symm)
      hwf'.allLive hvv)
  have hto'' : out.toBC = root.toBC := hwK.toBC_congr hrK hto
  have htoE : (Ω.update i out).toBC = Ω.toBC := Env.toBC_update_of_toBC hl hto''
  have hhid : (Ω.update i out).hidden = Ω.hidden := hb.hidden_eq
  have hancEq : (Ω.update i out).anchors = Ω.anchors := hb.anchors_eq
  have hresR : root.ResKept out := hwAll.resKept_of fun r hr' => by
    obtain rfl := hr'.det hrAll
    exact hres
  have hf := Env.RetargetFacts.updateCur hhw hinv.outerRevealedCovered hget hcur hb hhid hto''
    hresR
  have hresB := BindingsResKept.update hget hresR
  have hvl : c.VmlLive Γh := VmlLive.of_allValidLifetimes halc
  obtain ⟨hfvh', hpin2V'⟩ := rc_fksView_curPin2V hinv hcur hget hb hresB hrK hwK hto
    (fun R hvis => by
      have hu := ((Read.visibleAlong_append hrK _).mp hvis).2
      obtain ⟨d, hd, -⟩ := Value.visibleAlong_cons.mp hu
      obtain ⟨hctK, -⟩ := Value.actStored_contentContainer hs c'
      rw [hctK.visibleChildAt_none] at hd
      cases hd)
    (fun ℓ α₀ α τ_p_0 τ_p w he => by subst he; simp [Value.actStored] at hs)
    hrAll hwAll hvl hvkc (by rw [hto']; exact hcont_hid)
  have hinv' : Env.SimInvariant D Δ Γ₀ [] (Ω.update i out) :=
    hf.simInvariantCur_m144A hinv (Env.update_rest hget out) hcur
      (hfvf := fun _ => by simpa only [Env.consAnonList_nil] using hfvh')
      (hpin2V := hpin2V')
  obtain ⟨-, hctK'⟩ := Value.actStored_contentContainer hs c'
  have hewQ : EnvWrite Ω ⟨i, Q⟩ (u.actSet c') (Ω.update i out) := .base hl hwK rfl
  have hdvp' := hdvp.write_noVisibleBelow hewQ (fun e S hv => by
      obtain ⟨d, hd, -⟩ := Value.visibleAlong_cons.mp hv
      rw [hctK'.visibleChildAt_none] at hd
      cases hd)
    (fun ℓ α₀ τ_p_0 τ_p v_c => actSet_ne_mutBorrow_m627B hs ℓ α₀ none τ_p_0 τ_p v_c)
  have hnvR : ¬ root.VisibleAlong (Q ++ [.loan]) := fun hvis => by
    have hu := ((Read.visibleAlong_append hrK _).mp hvis).2
    obtain ⟨d, hd, -⟩ := Value.visibleAlong_cons.mp hu
    obtain ⟨hctK, -⟩ := Value.actStored_contentContainer hs c'
    rw [hctK.visibleChildAt_none] at hd
    cases hd
  have hfr : Call.Env.FoldPassFramed Ω (Ω.update i out) :=
    Call.Env.FoldPassFramed.of_write hget hrAll hwAll (fun _ => hnvR) hsp.var_bot_not_mem.1
      (fun Q' name w h => (Subtype.origin hsc hvl).1 Q' name w h)
  have hout : (Ω.update i out).outFrames = Ω.outFrames :=
    Env.outFrames_update_of_lt Ω i out hcur
  have h0 : Env.FoldPassStep0 D Δ Γ₀ A Ω (Ω.update i out) :=
    ⟨hreorg, hinv', htoE, hdvp', hhid, fun q => by rw [hancEq], hfr⟩
  have hl' : (Ω.update i out).lookup i = some out := Env.lookup_update_self hl
  have hget' : (Ω.update i out).bindings[i]? = some (.named x, out) := by
    rw [Env.bindings_update Ω i out hget]
    simp [(List.getElem?_eq_some_iff.mp hget).1]
  have hrl := EnvWrite.rlTrueCount_add (π := ⟨i, Q ++ [.loan]⟩) (.base hl hrAll)
    (.base hl hwAll rfl)
  have hmbW := hwAll.openMbCount_add hrAll hbot hsp.noVml
  have hmbE := openMbCount_update_add (out := out) hget
  refine ⟨c', out, hwAll, hwK.readback,
    ⟨hreorg, hinv', htoE, hdvp', hhid, fun q => by rw [hancEq], hfr,
      fun _ _ _ hL _ _ _ =>
        (Env.FoldPassCarry.of_outFrames_eq hout hhid (fun q => by rw [hancEq])).toX hL,
      .single_move h0 (.cur hout), Env.ffOrBS_m533B hinv'⟩,
    hget', hto', hsc, hvl, hadt, hres, LoanUniqueIn.of_envRead hwf.toWellFormed hrc,
    LoanUniqueIn.of_envRead hwf'.toWellFormed (EnvRead.base (π := ⟨i, Q ++ [.loan]⟩) hl'
      hwAll.readback), hrl, by omega⟩

/-- **RC-STEP at a fold-field container** (round m608B): in the current-frame binding `i`, the field
    `k` of the unanchored fold `K` read at a pin path `Q` is re-realized EXACTLY against its declared
    field type (`RC608.realize`), `K ↦ K[k ↦ f']`; a pass step keeping the BC view, with the
    realization's facts and the counts of the write. -/
theorem fold_pass_rcStepF_m608 {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ₀ : BC.LftCtx}
    {A : Lifetime → Prop} {Ω : Env} (hinv : Env.SimInvariant D Δ Γ₀ [] Ω)
    (hdvp : Env.DeadVisiblePinnedP A Ω) {i : Nat} {x : String} {root : Value}
    {Q : PathElems} {T : String} {n : Nat} {αs : List (Option Lifetime)} {θ₀ : BC.Ty}
    {τs : List BC.Ty} {vs : List Value} {ηs : List Lifetime} {φ : Bool} {k : Nat}
    {T_d : BC.TypeDecl}
    (hcur : i < Ω.curFrame.bindings.length) (hget : Ω.bindings[i]? = some (.named x, root))
    (hpQ : root.PinAlong Q) (hrK : Read root Q (.adt T n false (some (αs, θ₀)) τs vs ηs none φ))
    (hk : k < vs.length) (hT : D.HasTypeDecl T T_d)
    (hk' : k < (T_d.fieldTypesExists n αs τs (ηs.map some)).length)
    (hcont_hid : ∀ y ∈ (T_d.fieldTypesExists n αs τs (ηs.map some))[k].lifetimes,
      y ∈ Ω.hidden → root.InsideFoldedHidingAlong (Q ++ [.field k]) y) :
    ∃ f' out, Write root (Q ++ [.field k]) f' out ∧
      Read out Q (.adt T n false (some (αs, θ₀)) τs (vs.set k f') ηs none φ) ∧
      Env.FoldPassStep D Δ Γ₀ A Ω (Ω.update i out) ∧
      (Ω.update i out).bindings[i]? = some (.named x, out) ∧
      f'.toBC = (T_d.fieldTypesExists n αs τs (ηs.map some))[k] ∧
      Subtype D Δ (Env.hctx Γ₀ Ω) (Value.alphaAt (Env.hctx Γ₀ Ω) ∅ root Q) Ω.loanSet vs[k] f' ∧
      vs[k].VmlLive (Env.hctx Γ₀ Ω) ∧ f'.adtCount ≤ vs[k].adtCount ∧ vs[k].ResKept f' ∧
      LoanUniqueIn vs[k] ∧ LoanUniqueIn f' ∧
      (Ω.update i out).rlTrueCount + vs[k].rlTrueCount = Ω.rlTrueCount + f'.rlTrueCount ∧
      (Ω.update i out).openMbCount + vs[k].openMbCount = Ω.openMbCount + f'.openMbCount := by
  have hcons : Env.consAnonList [] Ω = Ω := by simp [Env.consAnonList]
  have hwf : Env.WellFormedAndLive D Δ Γ₀ Ω := hcons ▸ hinv.core.wellFormedAndLive
  have hhw : Env.HiddenWf Γ₀ Ω := hcons ▸ hinv.hiddenWf
  have hD : D.WellFormed := hwf.declsWf
  have hmem : (BC.Binder.named x, root) ∈ Ω.bindings := List.mem_of_getElem? hget
  have hl : Ω.lookup i = some root := by simp [Env.lookup, hget]
  have hQ : root.FoldedSpineAlong Q := Value.PinAlong.foldedSpine Q hpQ
  set Γh := Env.hctx Γ₀ Ω
  set ΑK := Value.alphaAt Γh ∅ root Q
  set K := Value.adt T n false (some (αs, θ₀)) τs vs ηs none φ
  set τf := (T_d.fieldTypesExists n αs τs (ηs.map some))[k]
  have hwfRoot := hwf.bindingsWf _ hmem
  have hwfK : K.WellFormed D Δ Γh ΑK := Value.WellFormed.read_at_spine hrK hwfRoot hQ
  obtain ⟨hwff, hfield⟩ := hwfK.foldedField hk
  have hty : BC.Subtype D Δ.toBC Γh ΑK vs[k].toBC τf := (hfield T_d hT hk').2
  have hrootRead : EnvRead Ω ⟨i, []⟩ root := .base hl (.base rfl rfl)
  have hrAll : Read root (Q ++ [.field k]) vs[k] :=
    hrK.append (Read.cons_iff.mpr ⟨vs[k], by simp [K, Value.childAt, hk], .base rfl rfl⟩)
  have hrf : EnvRead Ω ⟨i, Q ++ [.field k]⟩ vs[k] := .base hl hrAll
  have hKRead : EnvRead Ω ⟨i, Q⟩ K := .base hl hrK
  have half : vs[k].AllValidLifetimes Γh := hwf.allLive_read_hctx hrf
  have halK : K.AllValidLifetimes Γh := hwf.allLive_read_hctx hKRead
  have hvτ : BC.Ty.ValidLifetimes Γh τf := by
    obtain ⟨ha₁, ha₂, -, -, -⟩ := halK
    refine BC.TypeDecl.fieldTypesExists_allLive ha₁ (BC.Tys.allValidLifetimes_iff.mpr ha₂) n
      (fun γ hγ => ?_) (List.getElem_mem hk')
    obtain ⟨η, hη, rfl⟩ := List.mem_map.mp hγ
    exact BC.LftValid_some.mpr ((Env.hctx_live_mem_iff Γ₀ Ω η).mpr
      (.inr (hKRead.hidden_subset η (by simp [K, Value.hidden, hη]))))
  have hHLf : vs[k].HiddenLive Γh := fun η hη =>
    (Env.hctx_live_mem_iff Γ₀ Ω η).mpr (.inr (hrf.hidden_subset η hη))
  have hspQ : root.FoldedSpineAlong (Q ++ [.field k]) :=
    (Value.FoldedSpineAlong.append_iff_tuD hrK).mpr ⟨hQ, by
      simp only [K, Value.FoldedSpineAlong]
      exact ⟨vs[k], List.getElem?_eq_getElem hk, trivial⟩⟩
  have hbot : PathElem.bot ∉ Q ++ [.field k] := hspQ.var_bot_not_mem.2
  have hADany : ∀ Γa : BC.LftCtx, vs[k].AnchorsDead Γa := fun _ =>
    Read.anchorsDead_of_binding hhw hmem hrAll hbot
  obtain ⟨f', hsf, hto', half', hwff', -, -, hres, hac, hadt, hvkf⟩ := realize_vk (Ω := Ω)
    (Λ := Ω.loanSet) hD hty half hwff (hwf.mutBorrowLinked_hctx_of_envRead hrf)
    (hwf.sharedBorrowLinked_hctx_of_envRead hrf) hrf.loanSet_subset hvτ hHLf (hADany Γh)
  set K' := Value.adt T n false (some (αs, θ₀)) τs (vs.set k f') ηs none φ
  obtain ⟨out, hwK⟩ := read_write_exists hrK K'
  have hwAll : Write root (Q ++ [.field k]) f' out := Write.append hrK
    (Write.fieldAdt rfl (List.getElem?_eq_getElem hk) rfl rfl (.base rfl rfl)) hwK
  have hfty : ∀ T_d', D.HasTypeDecl T T_d' →
      ∀ (hk'' : k < (T_d'.fieldTypesExists n αs τs (ηs.map some)).length),
        BC.Compat D f'.toBC (T_d'.fieldTypesExists n αs τs (ηs.map some))[k] ∧
        BC.Subtype D Δ.toBC (Γh.killOpt none) ΑK f'.toBC
          (T_d'.fieldTypesExists n αs τs (ηs.map some))[k] := by
    intro T_d' hT' hk''
    obtain rfl := hT.unique hT'
    refine ⟨?_, ?_⟩
    · rw [hto']
      exact BC.Compat.reflOld rfl
    · rw [hto']
      exact .reflOld rfl
  obtain ⟨hwfK', hsK⟩ := Value.WellFormed.replaceFoldedField_at_m109C hwfK hk hfty hwff'
    hKRead.loanSet_subset hsf
  have hto : K'.toBC = K.toBC := Value.toBC_wrapFoldedField k _
  have hs' : Subtype D Δ Γh ∅ Ω.loanSet root out :=
    Subtype.congr_of_toBC_eq_at_m109C hD Q hQ hrK hwK hto hwfRoot.to_allowDead
      hrootRead.loanSet_subset hsK
  have hHL : root.HiddenLive Γh := fun η hη =>
    (Env.hctx_live_mem_iff Γ₀ Ω η).mpr (.inr (hrootRead.hidden_subset η hη))
  have hwfOut := hwK.wellFormed_strict hwfRoot (hwfRoot.subtype (hHL := hHL) hD hs') hwfK'
  have halRoot : root.AllValidLifetimes Γh := hwf.allLive_read_hctx hrootRead
  have halOut := halRoot.write hwAll half'
  obtain ⟨hmbOut, hsbOut⟩ := hs'.linked (hwf.mutBorrowLinked_hctx_of_envRead hrootRead)
    (hwf.sharedBorrowLinked_hctx_of_envRead hrootRead)
  have hb := RetargetedBindings.updateNamed hwf hget rfl hs' halOut hwfOut hmbOut hsbOut
    (Value.ACKept.of_anchors (hwAll.anchors_of_anchors hrAll
      ⟨fun h => (hac h).1, fun h => (hac (hADany _)).2 h⟩))
  have hwf' := hb.wellFormedAndLive_of_hidden_eq hD (hwf.mono_allowDead)
  have hvv := Env.VariantsValid.update_of_hiddenWf_m637 hwf'.allLive hhw hget hb.hidden_eq
    (hwK.toBC_congr hrK hto)
  have hreorg : Reorg D Δ Γ₀ Ω Γ₀ (Ω.update i out) :=
    Reorg.single (DirectReorg.subtype rfl (hb.envSubtype (Env.frames_update _ _ _).symm)
      hwf'.allLive hvv)
  have hto'' : out.toBC = root.toBC := hwK.toBC_congr hrK hto
  have htoE : (Ω.update i out).toBC = Ω.toBC := Env.toBC_update_of_toBC hl hto''
  have hhid : (Ω.update i out).hidden = Ω.hidden := hb.hidden_eq
  have hancEq : (Ω.update i out).anchors = Ω.anchors := hb.anchors_eq
  have hresR : root.ResKept out := hwAll.resKept_of fun r hr' => by
    obtain rfl := hr'.det hrAll
    exact hres
  have hf := Env.RetargetFacts.updateCur hhw hinv.outerRevealedCovered hget hcur hb hhid hto''
    hresR
  have hresB := BindingsResKept.update hget hresR
  have hvl : vs[k].VmlLive Γh := VmlLive.of_allValidLifetimes half
  obtain ⟨hfvh', hpin2V'⟩ := rc_fksView_curPin2V hinv hcur hget hb hresB hrK hwK hto
    (fun R hvis => by
      have hu := ((Read.visibleAlong_append hrK _).mp hvis).2
      obtain ⟨d, hd, -⟩ := Value.visibleAlong_cons.mp hu
      simp [K, Value.visibleChildAt] at hd)
    (fun _ _ _ _ _ _ he => by simp [K] at he)
    hrAll hwAll hvl hvkf (by rw [hto']; exact hcont_hid)
  have hinv' : Env.SimInvariant D Δ Γ₀ [] (Ω.update i out) :=
    hf.simInvariantCur_m144A hinv (Env.update_rest hget out) hcur
      (hfvf := fun _ => by simpa only [Env.consAnonList_nil] using hfvh')
      (hpin2V := hpin2V')
  have hewQ : EnvWrite Ω ⟨i, Q⟩ K' (Ω.update i out) := .base hl hwK rfl
  have hdvp' := hdvp.write_noVisibleBelow hewQ (fun e S hv => by
      obtain ⟨d, hd, -⟩ := Value.visibleAlong_cons.mp hv
      simp [K', Value.visibleChildAt] at hd)
    (fun _ _ _ _ _ h => by simp [K'] at h)
  have hnvR : ¬ root.VisibleAlong (Q ++ [.field k]) := fun hvis => by
    have hu := ((Read.visibleAlong_append hrK _).mp hvis).2
    obtain ⟨d, hd, -⟩ := Value.visibleAlong_cons.mp hu
    simp [K, Value.visibleChildAt] at hd
  have hfr : Call.Env.FoldPassFramed Ω (Ω.update i out) :=
    Call.Env.FoldPassFramed.of_write hget hrAll hwAll (fun _ => hnvR) hspQ.var_bot_not_mem.1
      (fun Q' name w h => (Subtype.origin hsf hvl).1 Q' name w h)
  have hout : (Ω.update i out).outFrames = Ω.outFrames :=
    Env.outFrames_update_of_lt Ω i out hcur
  have h0 : Env.FoldPassStep0 D Δ Γ₀ A Ω (Ω.update i out) :=
    ⟨hreorg, hinv', htoE, hdvp', hhid, fun q => by rw [hancEq], hfr⟩
  have hl' : (Ω.update i out).lookup i = some out := Env.lookup_update_self hl
  have hget' : (Ω.update i out).bindings[i]? = some (.named x, out) := by
    rw [Env.bindings_update Ω i out hget]
    simp [(List.getElem?_eq_some_iff.mp hget).1]
  have hrl := EnvWrite.rlTrueCount_add (π := ⟨i, Q ++ [.field k]⟩) (.base hl hrAll)
    (.base hl hwAll rfl)
  have hmbW := hwAll.openMbCount_add hrAll hbot hspQ.noVml
  have hmbE := openMbCount_update_add (out := out) hget
  refine ⟨f', out, hwAll, hwK.readback,
    ⟨hreorg, hinv', htoE, hdvp', hhid, fun q => by rw [hancEq], hfr,
      fun _ _ _ hL _ _ _ =>
        (Env.FoldPassCarry.of_outFrames_eq hout hhid (fun q => by rw [hancEq])).toX hL,
      .single_move h0 (.cur hout), Env.ffOrBS_m533B hinv'⟩,
    hget', hto', hsf, hvl, hadt, hres, LoanUniqueIn.of_envRead hwf.toWellFormed hrf,
    LoanUniqueIn.of_envRead hwf'.toWellFormed (EnvRead.base (π := ⟨i, Q ++ [.field k]⟩) hl'
      hwAll.readback), hrl, by omega⟩

theorem sizeOf_opt_pos {α : Type} [SizeOf α] (o : Option α) : 1 ≤ sizeOf o := by
  cases o with
  | none => simp
  | some a => simp

theorem Values.adtCount_le_of_mem :
    ∀ {vs : List Value} {i : Nat} {c : Value}, vs[i]? = some c →
      c.adtCount ≤ Values.adtCount vs
  | [], _, _, h => by simp at h
  | v :: vs, 0, c, h => by
      simp only [List.getElem?_cons_zero, Option.some.injEq] at h
      subst h
      simp only [Values.adtCount]
      omega
  | v :: vs, i + 1, c, h => by
      simp only [List.getElem?_cons_succ] at h
      have := Values.adtCount_le_of_mem h
      simp only [Values.adtCount]
      omega

/-- A child has no more ADT nodes; strictly fewer below an ADT node. -/
theorem adtCount_child_lt {v c : Value} {e : PathElem} (hc : v.childAt e = some c) :
    c.adtCount ≤ v.adtCount ∧ (∀ T n cons hdr τs vs ηs ζ φ,
      v = .adt T n cons hdr τs vs ηs ζ φ → c.adtCount < v.adtCount) := by
  cases v with
  | tuple vs =>
      cases e with
      | field i =>
          simp only [Value.childAt] at hc
          exact ⟨by simpa only [Value.adtCount] using Values.adtCount_le_of_mem hc,
            fun _ _ _ _ _ _ _ _ _ h => by cases h⟩
      | _ => simp [Value.childAt] at hc
  | adt _ _ _ _ _ vs =>
      cases e with
      | field i =>
          simp only [Value.childAt] at hc
          have := Values.adtCount_le_of_mem hc
          exact ⟨by simp only [Value.adtCount]; omega,
            fun _ _ _ _ _ _ _ _ _ _ => by simp only [Value.adtCount]; omega⟩
      | _ => simp [Value.childAt] at hc
  | variants _ _ _ vs _ =>
      cases e with
      | field i =>
          simp only [Value.childAt] at hc
          have := Values.adtCount_le_of_mem hc
          exact ⟨by simp only [Value.adtCount]; omega, fun _ _ _ _ _ _ _ _ _ h => by cases h⟩
      | _ => simp [Value.childAt] at hc
  | var | box | mutBorrow | pinnedMutBorrow | cyclicMutBorrow | virtualMutLoan | fakeMutLoan
  | resLoan | activatedResLoan | activatedResBorrow | cyclicResLoan | shrLoan | ifThenElse =>
      obtain ⟨rfl, -⟩ := childAt_sole rfl hc
      exact ⟨by simp only [Value.adtCount, le_refl], fun _ _ _ _ _ _ _ _ _ h => by cases h⟩
  | bot w | deadMutBorrow _ _ _ _ _ w | deadShrBorrow _ _ _ w =>
      cases w with
      | none => simp [Value.childAt] at hc
      | some =>
          obtain ⟨rfl, -⟩ := childAt_sole rfl hc
          exact ⟨by simp only [Value.adtCount, le_refl], fun _ _ _ _ _ _ _ _ _ h => by cases h⟩
  | lit | mutLoan | cyclicMutLoan | shrBorrow | resBorrow | cyclicResBorrow | fnPtr =>
      simp [Value.childAt] at hc

theorem adtCount_child_le {v c : Value} {e : PathElem} (hc : v.childAt e = some c) :
    c.adtCount ≤ v.adtCount := (adtCount_child_lt hc).1

/-! ### The first opaque node of a pin path -/

/-- One BC-visible step does not grow the BC view. -/
theorem sizeOf_toBC_visibleChild {v d : Value} {e : PathElem} (h : v.visibleChildAt e = some d) :
    sizeOf d.toBC ≤ sizeOf v.toBC := by
  cases v with
  | tuple vs =>
      cases e with
      | field i =>
          simp only [Value.visibleChildAt] at h
          have hm : d.toBC ∈ vs.map Value.toBC := List.mem_map.mpr ⟨d, List.mem_of_getElem? h, rfl⟩
          have := List.sizeOf_lt_of_mem hm
          simp only [Value.toBC, BC.Ty.tuple.sizeOf_spec]
          omega
      | _ => simp [Value.visibleChildAt] at h
  | adt _ _ cons _ _ vs =>
      cases cons with
      | true =>
          cases e with
          | field i =>
              simp only [Value.visibleChildAt] at h
              have hm : d.toBC ∈ vs.map Value.toBC :=
                List.mem_map.mpr ⟨d, List.mem_of_getElem? h, rfl⟩
              have := List.sizeOf_lt_of_mem hm
              simp only [Value.toBC, BC.Ty.cons.sizeOf_spec]
              omega
          | _ => simp [Value.visibleChildAt] at h
      | false => simp [Value.visibleChildAt] at h
  | variants T n τs vs V =>
      cases e with
      | field i =>
          simp only [Value.visibleChildAt] at h
          split at h
          · rename_i hn
            have hm : d.toBC ∈ vs.map Value.toBC :=
              List.mem_map.mpr ⟨d, List.mem_of_getElem? h, rfl⟩
            have h1 := List.sizeOf_lt_of_mem hm
            have h2 := List.sizeOf_lt_of_mem (List.mem_set hn (some (vs.map Value.toBC)))
            simp only [Option.some.sizeOf_spec] at h2
            simp only [Value.toBC, BC.Ty.variants.sizeOf_spec]
            omega
          · cases h
      | _ => simp [Value.visibleChildAt] at h
  | mutBorrow =>
      cases e with
      | deref =>
          simp only [Value.visibleChildAt, Option.some.injEq] at h
          subst h
          simp only [Value.toBC, BC.Ty.mutBorrow.sizeOf_spec]
          omega
      | _ => simp [Value.visibleChildAt] at h
  | fakeMutLoan =>
      cases e with
      | loan =>
          simp only [Value.visibleChildAt, Option.some.injEq] at h
          subst h
          simp only [Value.toBC, BC.Ty.mutLoan.sizeOf_spec]
          omega
      | _ => simp [Value.visibleChildAt] at h
  | shrLoan vis =>
      cases e with
      | loan =>
          simp only [Value.visibleChildAt, Option.some.injEq] at h
          subst h
          cases vis with
          | true =>
              simp only [Value.toBC, BC.Ty.shrLoan.sizeOf_spec]
              omega
          | false => simp only [Value.toBC, le_refl]
      | _ => simp [Value.visibleChildAt] at h
  | resLoan res =>
      cases res with
      | true =>
          cases e with
          | loan =>
              simp only [Value.visibleChildAt, Option.some.injEq] at h
              subst h
              simp only [Value.toBC, BC.Ty.resLoan.sizeOf_spec]
              omega
          | _ => simp [Value.visibleChildAt] at h
      | false => simp [Value.visibleChildAt] at h
  | box =>
      cases e with
      | deref =>
          simp only [Value.visibleChildAt, Option.some.injEq] at h
          subst h
          simp only [Value.toBC, BC.Ty.box.sizeOf_spec]
          omega
      | _ => simp [Value.visibleChildAt] at h
  | ifThenElse s b =>
      cases e with
      | ifThenElse =>
          simp only [Value.visibleChildAt, Option.some.injEq] at h
          subst h
          cases b with
          | true =>
              simp only [Value.toBC, ite_true, BC.Ty.ifThenElse.sizeOf_spec]
              omega
          | false =>
              simp only [Value.toBC, Bool.false_eq_true, ite_false, BC.Ty.ifThenElse.sizeOf_spec]
              omega
      | _ => simp [Value.visibleChildAt] at h
  | lit | var | mutLoan | deadMutBorrow | cyclicMutLoan | cyclicMutBorrow | pinnedMutBorrow
  | virtualMutLoan | shrBorrow | deadShrBorrow | resBorrow | activatedResBorrow
  | cyclicResBorrow | activatedResLoan | cyclicResLoan | bot | fnPtr =>
      simp [Value.visibleChildAt] at h

/-- The BC view of a value read along a visible path is no larger than the root's. -/
theorem sizeOf_toBC_le_of_visible {v u : Value} {P : PathElems} (h : Read v P u)
    (hv : v.VisibleAlong P) : sizeOf u.toBC ≤ sizeOf v.toBC := by
  induction P generalizing v with
  | nil =>
      cases Read.det h (.base rfl rfl)
      exact Nat.le_refl _
  | cons e P ih =>
      obtain ⟨c, hc, hcr⟩ := Read.cons_iff.mp h
      obtain ⟨c', hc', hv'⟩ := Value.visibleAlong_cons.mp hv
      rw [Value.visibleChildAt_childAt hc'] at hc
      cases hc
      exact Nat.le_trans (ih hcr hv') (sizeOf_toBC_visibleChild hc')

/-- **The first opaque node of a pin path**: a pin path is BC-visible, or it enters, after a
    BC-visible prefix, a child that is not BC-visible (an activated node's content, a folded
    field). -/
theorem frontier {u : Value} : ∀ {P : PathElems} {v : Value}, Read v P u → v.PinAlong P →
    v.VisibleAlong P ∨ ∃ (P₁ : PathElems) (e : PathElem) (P₂ : PathElems) (F d : Value),
      P = P₁ ++ e :: P₂ ∧ v.VisibleAlong P₁ ∧ Read v P₁ F ∧ F.pinChildAt e = some d ∧
      F.visibleChildAt e = none ∧ Read d P₂ u ∧ d.PinAlong P₂
  | [], _, _, _ => .inl (Value.visibleAlong_nil _)
  | e :: R, v, hr, hpa => by
      obtain ⟨c, hpc, hpR⟩ := Value.pinAlong_cons.mp hpa
      obtain ⟨c₁, hc₁, hrR⟩ := Read.cons_iff.mp hr
      rw [Value.pinChildAt_childAt hpc] at hc₁
      cases hc₁
      cases hvc : v.visibleChildAt e with
      | none =>
          exact .inr ⟨[], e, R, v, c, rfl, Value.visibleAlong_nil _, .base rfl rfl, hpc, hvc,
            hrR, hpR⟩
      | some c' =>
          have hc' : c' = c := by
            have := Value.visibleChildAt_pinChildAt hvc
            rw [hpc] at this
            exact (Option.some.inj this).symm
          subst hc'
          rcases frontier hrR hpR with hvis | ⟨P₁, e₁, P₂, F, d, rfl, hv₁, hr₁, hp₁, hn₁, hd, hpd⟩
          · exact .inl (Value.visibleAlong_cons.mpr ⟨c', hvc, hvis⟩)
          · exact .inr ⟨e :: P₁, e₁, P₂, F, d, rfl, Value.visibleAlong_cons.mpr ⟨c', hvc, hv₁⟩,
              Read.cons_iff.mpr ⟨c', Value.pinChildAt_childAt hpc, hr₁⟩, hp₁, hn₁, hd, hpd⟩

/-- A pin child that is not BC-visible: an activated node's content or a folded field. -/
theorem opaque_cases {F d : Value} {e : PathElem} (hp : F.pinChildAt e = some d)
    (hn : F.visibleChildAt e = none)
    (hg : ∀ T n τs vs V, F = .variants T n τs vs V → n < V.length) :
    (∃ τ, F.actStored = some τ ∧ e = .loan ∧ F.childAt .loan = some d) ∨
    ∃ (T : String) (n : Nat) (hdr : Option AdtHeader) (τs : List BC.Ty) (vs : List Value)
      (ηs : List Lifetime) (ζ : Option Lifetime) (φ : Bool) (k : Nat),
      F = .adt T n false hdr τs vs ηs ζ φ ∧ e = .field k ∧ vs[k]? = some d := by
  cases F with
  | activatedResBorrow =>
      cases e with
      | loan => exact .inl ⟨_, rfl, rfl, Value.pinChildAt_childAt hp⟩
      | _ => simp [Value.pinChildAt] at hp
  | activatedResLoan =>
      cases e with
      | loan => exact .inl ⟨_, rfl, rfl, Value.pinChildAt_childAt hp⟩
      | _ => simp [Value.pinChildAt] at hp
  | adt T n cons hdr τs vs ηs ζ φ =>
      cases e with
      | field k =>
          cases cons with
          | false => exact .inr ⟨T, n, hdr, τs, vs, ηs, ζ, φ, k, rfl, rfl, hp⟩
          | true =>
              simp only [Value.pinChildAt] at hp
              simp [Value.visibleChildAt, hp] at hn
      | _ => simp [Value.pinChildAt] at hp
  | tuple =>
      cases e with
      | field k =>
          simp only [Value.pinChildAt] at hp
          simp [Value.visibleChildAt, hp] at hn
      | _ => simp [Value.pinChildAt] at hp
  | mutBorrow | box =>
      cases e with
      | deref => simp [Value.visibleChildAt] at hn
      | _ => simp [Value.pinChildAt] at hp
  | fakeMutLoan | shrLoan =>
      cases e with
      | loan => simp [Value.visibleChildAt] at hn
      | _ => simp [Value.pinChildAt] at hp
  | resLoan res =>
      cases res with
      | true =>
          cases e with
          | loan => simp [Value.visibleChildAt] at hn
          | _ => simp [Value.pinChildAt] at hp
      | false => simp [Value.pinChildAt] at hp
  | ifThenElse =>
      cases e with
      | ifThenElse => simp [Value.visibleChildAt] at hn
      | _ => simp [Value.pinChildAt] at hp
  | variants T n τs vs V =>
      have hn' := hg T n τs vs V rfl
      cases e with
      | field k =>
          simp only [Value.pinChildAt] at hp
          simp [Value.visibleChildAt, hp, hn'] at hn
      | _ => simp [Value.pinChildAt] at hp
  | lit | var | mutLoan | deadMutBorrow | cyclicMutLoan | cyclicMutBorrow | pinnedMutBorrow
  | virtualMutLoan | shrBorrow | deadShrBorrow | resBorrow | cyclicResBorrow | cyclicResLoan
  | bot | fnPtr => simp [Value.pinChildAt] at hp

/-- A component is smaller than the activated node's BC view. -/
theorem actStored_size {u : Value} {τ : BC.Ty} (h : u.actStored = some τ) :
    sizeOf τ < sizeOf u.toBC := by
  cases u with
  | activatedResBorrow α τ_p β τ_f =>
      simp only [Value.actStored, Option.some.injEq] at h
      subst h
      simp only [Value.toBC, BC.Ty.mutBorrow.sizeOf_spec, BC.Ty.resBorrow.sizeOf_spec]
      have := sizeOf_opt_pos (α >>= fun x => pure (BC.LftVar.free x) : Option BC.LftVar)
      omega
  | activatedResLoan α τ_p τ_c β τ_f =>
      simp only [Value.actStored, Option.some.injEq] at h
      subst h
      simp only [Value.toBC, BC.Ty.mutLoan.sizeOf_spec, BC.Ty.resLoan.sizeOf_spec]
      have := sizeOf_opt_pos (α >>= fun x => pure (BC.LftVar.free x) : Option BC.LftVar)
      omega
  | _ => simp [Value.actStored] at h

/-- The ADT nodes of a value read in a value are among the root's. -/
theorem adtCount_read_le {v u : Value} : ∀ {P : PathElems}, Read v P u → u.adtCount ≤ v.adtCount
  | [], hr => by
      cases Read.det hr (.base rfl rfl)
      exact Nat.le_refl _
  | e :: R, hr => by
      obtain ⟨c, hc, hcr⟩ := Read.cons_iff.mp hr
      exact Nat.le_trans (adtCount_read_le hcr) (adtCount_child_le hc)

/-! ### Pinnable paths -/

theorem pinnable_prefix {H : Lifetime → Prop} {v : Value} {W R : PathElems}
    (h : v.PinnableAlong H (W ++ R)) : v.PinnableAlong H W :=
  fun P₁ e P₂ w hW hr => h P₁ e (P₂ ++ R) w (by rw [hW]; simp) hr

theorem pinnable_suffix {H : Lifetime → Prop} {v x : Value} {W R : PathElems}
    (h : v.PinnableAlong H (W ++ R)) (hx : Read v W x) : x.PinnableAlong H R :=
  fun P₁ e P₂ w hR hr => h (W ++ P₁) e P₂ w (by rw [hR]; simp) (hx.append hr)

theorem pinnable_append {H : Lifetime → Prop} {v x : Value} {W R : PathElems}
    (hW : v.PinnableAlong H W) (hx : Read v W x) (hR : x.PinnableAlong H R) :
    v.PinnableAlong H (W ++ R) := by
  intro P₁ e P₂ w hP hr
  rcases List.append_eq_append_iff.mp hP with ⟨a', rfl, hR'⟩ | ⟨c', rfl, hc'⟩
  · obtain ⟨y, hy, hyw⟩ := hr.split
    cases Read.det hy hx
    exact hR a' e P₂ w hR' hyw
  · cases c' with
    | nil =>
        simp only [List.nil_append] at hc'
        rw [List.append_nil] at hx
        cases Read.det hr hx
        exact hR [] e P₂ _ (by rw [hc']; rfl) (.base rfl rfl)
    | cons e' c'' =>
        simp only [List.cons_append, List.cons.injEq] at hc'
        obtain ⟨rfl, -⟩ := hc'
        exact hW P₁ e c'' w rfl hr

/-- A weakly pinnable path entering no unreserved reserved loan is pinnable. -/
theorem pinnable_of_pinW {H : Lifetime → Prop} {v : Value} {P : PathElems} (hp : v.PinW H P)
    (hrl : ∀ P₁ e P₂ u r, P = P₁ ++ e :: P₂ → Read v P₁ u → u.resLoanFlag ≠ some (r, false)) :
    v.PinnableAlong H P := by
  intro P₁ e P₂ u hP hu hb
  cases hid : u.resLoanId with
  | none => exact hp P₁ e P₂ u hP hu ⟨hb, hid⟩
  | some r => exact hrl P₁ e P₂ u r hP hu (Value.resLoanFlag_of_pinBlocks hid hb)

theorem pinW_of_pinnable {H : Lifetime → Prop} {v : Value} {P : PathElems}
    (hp : v.PinnableAlong H P) : v.PinW H P :=
  fun P₁ e P₂ u hP hu hb => hp P₁ e P₂ u hP hu hb.1

/-- A path entering a node whose child at the next step is not BC-visible is not visible. -/
theorem not_visible_of_opaque {v X : Value} {Q R : PathElems} {e : PathElem}
    (hr : Read v Q X) (hn : X.visibleChildAt e = none) : ¬ v.VisibleAlong (Q ++ e :: R) := by
  intro hvis
  have hu := ((Read.visibleAlong_append hr _).mp hvis).2
  obtain ⟨d, hd, -⟩ := Value.visibleAlong_cons.mp hu
  rw [hn] at hd
  cases hd

/-! ### The cascade -/

/-- Proof-only (round m608B): **a container of the retarget cascade** — the activated node read at
    `Q` (component: its stored type), or the field `k` of an unanchored headed fold read at `Q`
    (component: the declared field type). -/
def Cont (D : BC.DeclCtx) (root : Value) (Q : PathElems) (e : PathElem) (c : Value)
    (κ : BC.Ty) : Prop :=
  (∃ X, Read root Q X ∧ X.actStored = some κ ∧ e = .loan ∧ X.childAt .loan = some c) ∨
  (∃ (T : String) (n : Nat) (αs : List (Option Lifetime)) (θ : BC.Ty) (τs : List BC.Ty)
      (vs : List Value) (ηs : List Lifetime) (φ : Bool) (k : Nat) (T_d : BC.TypeDecl),
    Read root Q (.adt T n false (some (αs, θ)) τs vs ηs none φ) ∧ e = .field k ∧
    vs[k]? = some c ∧ D.HasTypeDecl T T_d ∧
    ∃ hk' : k < (T_d.fieldTypesExists n αs τs (ηs.map some)).length,
      κ = (T_d.fieldTypesExists n αs τs (ηs.map some))[k])

theorem Cont.read {D : BC.DeclCtx} {root c : Value} {Q : PathElems} {e : PathElem} {κ : BC.Ty}
    (h : Cont D root Q e c κ) : Read root (Q ++ [e]) c := by
  rcases h with ⟨X, hrX, -, rfl, hc⟩ | ⟨T, n, αs, θ, τs, vs, ηs, φ, k, T_d, hrK, rfl, hck, -⟩
  · exact hrX.append (Read.cons_iff.mpr ⟨c, hc, .base rfl rfl⟩)
  · exact hrK.append (Read.cons_iff.mpr ⟨c, by simpa [Value.childAt] using hck, .base rfl rfl⟩)

/-- Proof-only (round m608B): **the progress of the cascade** — fewer `RL(true)`; as many and fewer
    open mutable borrows; or as many or fewer of both and the subject dead (`none` view) at an
    invisible pinnable path (then PIN). -/
def Prog (Ω Ω' : Env) (ℓ : LoanId) (α₀ t : Lifetime) (τ_p_0 : BC.Ty) : Prop :=
  Ω'.rlTrueCount < Ω.rlTrueCount ∨
  (Ω'.rlTrueCount = Ω.rlTrueCount ∧ Ω'.openMbCount < Ω.openMbCount) ∨
  (Ω'.rlTrueCount ≤ Ω.rlTrueCount ∧ Ω'.openMbCount ≤ Ω.openMbCount ∧
    ∃ (π' : Path) (x' : String) (root' : Value) (τ' : BC.Ty) (w' : Value),
      π'.pos < Ω'.curFrame.bindings.length ∧
      Ω'.bindings[π'.pos]? = some (.named x', root') ∧
      Read root' π'.projs (.mutBorrow ℓ α₀ none τ_p_0 τ' w') ∧
      root'.PinAlong π'.projs ∧
      ¬ Ω'.VisiblePath π' ∧ Ω'.PinnablePath t π')

theorem Prog.of_le {Ω Ω₁ Ω₂ : Env} {ℓ : LoanId} {α₀ t : Lifetime} {τ_p_0 : BC.Ty}
    (hrl : Ω₁.rlTrueCount ≤ Ω.rlTrueCount) (hmb : Ω₁.openMbCount ≤ Ω.openMbCount)
    (h : Prog Ω₁ Ω₂ ℓ α₀ t τ_p_0) : Prog Ω Ω₂ ℓ α₀ t τ_p_0 := by
  rcases h with h | ⟨h1, h2⟩ | ⟨h1, h2, h3⟩
  · exact .inl (by omega)
  · by_cases hlt : Ω₁.rlTrueCount < Ω.rlTrueCount
    · exact .inl (by omega)
    · exact .inr (.inl ⟨by omega, by omega⟩)
  · exact .inr (.inr ⟨by omega, by omega, h3⟩)

/-- **RC-STEP at a cascade container** (either kind). -/
theorem rc_step {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ₀ : BC.LftCtx} {A : Lifetime → Prop}
    {Ω : Env} (hinv : Env.SimInvariant D Δ Γ₀ [] Ω) (hdvp : Env.DeadVisiblePinnedP A Ω)
    {i : Nat} {x : String} {root c : Value} {Q : PathElems} {e : PathElem} {κ : BC.Ty}
    (hcur : i < Ω.curFrame.bindings.length) (hget : Ω.bindings[i]? = some (.named x, root))
    (hpQ : root.PinAlong Q) (hcont : Cont D root Q e c κ)
    (hcont_hid : ∀ y ∈ κ.lifetimes, y ∈ Ω.hidden → root.InsideFoldedHidingAlong (Q ++ [e]) y) :
    ∃ c' out X', Write root (Q ++ [e]) c' out ∧ Read out Q X' ∧ X'.visibleChildAt e = none ∧
      X'.childAt e = some c' ∧ Env.FoldPassStep D Δ Γ₀ A Ω (Ω.update i out) ∧
      (Ω.update i out).bindings[i]? = some (.named x, out) ∧ c'.toBC = κ ∧
      Subtype D Δ (Env.hctx Γ₀ Ω) (Value.alphaAt (Env.hctx Γ₀ Ω) ∅ root Q) Ω.loanSet c c' ∧
      c.VmlLive (Env.hctx Γ₀ Ω) ∧ c'.adtCount ≤ c.adtCount ∧ c.ResKept c' ∧
      LoanUniqueIn c ∧ LoanUniqueIn c' ∧
      (Ω.update i out).rlTrueCount + c.rlTrueCount = Ω.rlTrueCount + c'.rlTrueCount ∧
      (Ω.update i out).openMbCount + c.openMbCount = Ω.openMbCount + c'.openMbCount := by
  rcases hcont with ⟨X, hrX, hs, rfl, hc⟩ | ⟨T, n, αs, θ, τs, vs, ηs, φ, k, T_d, hrK, rfl, hck, hT,
    hk', rfl⟩
  · obtain ⟨c', out, hw, hr, hst, hg, hex, hsub, hv, ha, hre, hu, hu', hrl, hmb⟩ :=
      fold_pass_rcStepA_m608 (A := A) hinv hdvp hcur hget hpQ hrX hs hc hcont_hid
    obtain ⟨hctK, hctK'⟩ := Value.actStored_contentContainer hs c'
    have hcl : (X.actSet c').childAt .loan = some c' := by
      obtain ⟨d, hd, hdr⟩ := Read.cons_iff.mp (Value.actStored_write hs c').readback
      cases Read.det hdr (.base rfl rfl)
      exact hd
    exact ⟨c', out, X.actSet c', hw, hr, hctK'.visibleChildAt_none .loan, hcl, hst, hg, hex, hsub, hv,
      ha, hre, hu, hu', hrl, hmb⟩
  · obtain ⟨hkv, hck'⟩ := List.getElem?_eq_some_iff.mp hck
    subst hck'
    obtain ⟨f', out, hw, hr, hst, hg, hex, hsub, hv, ha, hre, hu, hu', hrl, hmb⟩ :=
      fold_pass_rcStepF_m608 (A := A) hinv hdvp hcur hget hpQ hrK hkv hT hk' hcont_hid
    exact ⟨f', out, _, hw, hr, by simp [Value.visibleChildAt],
      by simp [Value.childAt, hkv], hst, hg, hex, hsub, hv, ha, hre, hu, hu', hrl, hmb⟩

end RC608

end BorrowCheck.LLBCA

end
