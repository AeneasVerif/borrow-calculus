module

public import BorrowCheck.LLBCA.Proofs.Sim.Reorg.EndLifetimes.OuterRevealedSteps
public import BorrowCheck.LLBCA.Proofs.Sim.Reorg.EndLifetimes.Finish
public import BorrowCheck.LLBCA.Proofs.Sim.Reorg.EndLifetimes.Core.FksExit
public import BorrowCheck.LLBCA.Proofs.Sim.Reorg.EndLifetimes.Cleanup.DropHidden
public import BorrowCheck.LLBCA.Proofs.Sim.Reorg.EndLifetimes.Core.EndAnchors
public import BorrowCheck.LLBCA.Proofs.WfCtxP3
import all BorrowCheck.LLBCA.Proofs.Sim.Reorg.EndLifetimes.Finish

/-!
# `outer_revealed_covered` at the exit of `Reorg-EndLifetimes`

Proof-only. The closing End (`Env.EndLifetimes`) relates the bindings node by node
(`Value.EndLifetimes`): it keeps the shape, the visible children, the forgettability sources,
the hard initial lifetimes and the typed containers, and turns the dead lifetimes of the BC views
into `∅`, which keeps forgettability (`BC.Forgettable.endLifetimesCtx_image`). The drop of the
hidden shared loans at `∅` (`Env.dropDeadHidden`) removes nodes whose BC view is that of their
content, shortening the paths below them.
-/

@[expose] public section

namespace BorrowCheck.LLBCA

open private Value.EndLifetimes.childAt Value.EndLifetimes.read Value.noLifetimeFor_read
  from BorrowCheck.LLBCA.Proofs.Sim.Reorg.EndLifetimes.Finish

section
variable {Rel : Value → Value → Prop}

/-- **`outer_revealed_covered` along a node relation, with forgettability transported**: as
    `Env.OuterRevealedCovered.of_rel`, the covers of the target being given by the
    forgettability of the related covers of the source (`hcov`). -/
theorem Env.OuterRevealedCovered.of_relF {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : BC.LftCtx}
    {Ω Ω' : Env} (h : Env.OuterRevealedCovered D Δ Γ Ω)
    (hhid : ∀ a, a ∈ Ω'.hidden ↔ a ∈ Ω.hidden)
    (hchild : ∀ {v v' : Value} {e : PathElem} {c' : Value}, Rel v v' → v'.childAt e = some c' →
      ∃ c, v.childAt e = some c ∧ Rel c c')
    (hchild' : ∀ {v v' : Value} {e : PathElem} {c : Value}, Rel v v' → v.childAt e = some c →
      ∃ c', v'.childAt e = some c' ∧ Rel c c')
    (hvc : ∀ {v v' : Value} {e : PathElem} {c' : Value}, Rel v v' →
      v'.visibleChildAt e = some c' → ∃ c, v.visibleChildAt e = some c)
    (hfs : ∀ {v v' : Value} {e : PathElem}, Rel v v' → v'.forgetSourceAt e = none →
      v.forgetSourceAt e = none)
    (hhard : ∀ {v v' : Value}, Rel v v' → v'.hardInitLfts ⊆ v.hardInitLfts)
    (hmb : ∀ {v v' : Value}, Rel v v' → ∀ ℓ α₀ α τ_p_0 τ_p w,
      v = .mutBorrow ℓ α₀ α τ_p_0 τ_p w → v'.hardInitLfts = ∅)
    (hcont : ∀ {v v' : Value}, Rel v v' → v'.IsContentContainer → v.IsContentContainer)
    (hroots : ∀ x r', (BC.Binder.named x, r') ∈ Ω'.outFrames.bindings →
      ∃ r, (BC.Binder.named x, r) ∈ Ω.outFrames.bindings ∧ Rel r r' ∧
        ∀ R w w', Read r R w → Read r' R w' → Rel w w' → ∀ Α inside,
          BC.Forgettable D Δ.toBC (Env.hctx Γ Ω) Α inside w.toBC →
          ∃ Α' inside', BC.Forgettable D Δ.toBC (Env.hctx Γ Ω') Α' inside' w'.toBC) :
    Env.OuterRevealedCovered D Δ Γ Ω' := by
  intro x r' Q₀ e R y' c' u' hmem hvis hy' hct' hyc' hu' hfree hmb' ⟨a, ha, hfz, hh⟩
  obtain ⟨r, hmem₀, hrel, hcov⟩ := hroots x r' hmem
  obtain ⟨y, hy, hyrel⟩ := Value.rel_read_back hchild hrel hy'
  obtain ⟨c, hyc, hcrel⟩ := hchild hyrel hyc'
  obtain ⟨u, hu, hurel⟩ := Value.rel_read_back hchild hcrel hu'
  have hfree₀ := Value.rel_forgetFreeAlong_back hchild' hfs hrel hfree
  have hmbu : ∀ ℓ α₀ α τ_p_0 τ_p w, u ≠ .mutBorrow ℓ α₀ α τ_p_0 τ_p w := by
    intro ℓ α₀ α τ_p_0 τ_p w hu'
    rw [hmb hurel ℓ α₀ α τ_p_0 τ_p w hu'] at ha
    simp at ha
  obtain ⟨R₁, R₂, w, hR, hw, Α, inside, hf⟩ := h x r Q₀ e R y c u hmem₀
    (Value.rel_visibleAlong_back hchild hvc hrel hvis) hy (hcont hyrel hct') hyc hu hfree₀ hmbu
    ⟨a, hhard hurel ha, hfz, fun h' => hh ((hhid a).mpr h')⟩
  obtain ⟨w', hw', hww⟩ := Value.rel_read_fwd hchild' hcrel hw
  have hrw : Read r (Q₀ ++ e :: R₁) w := hy.append (Read.cons_iff.mpr ⟨c, hyc, hw⟩)
  have hrw' : Read r' (Q₀ ++ e :: R₁) w' := hy'.append (Read.cons_iff.mpr ⟨c', hyc', hw'⟩)
  obtain ⟨Α', inside', hf'⟩ := hcov _ w w' hrw hrw' hww Α inside hf
  exact ⟨R₁, R₂, w', hR, hw', Α', inside', hf'⟩

end

theorem Value.EndLifetimes.forgetSourceAt_none_back {D : BC.DeclCtx} {Ξ : BC.LftCtx}
    {v v' : Value} (h : v.EndLifetimes D Ξ v') {e : PathElem}
    (hf : v'.forgetSourceAt e = none) : v.forgetSourceAt e = none := by
  cases h with
  | @resLoan _ _ _ _ res =>
      subst_vars
      cases res with
      | false | true =>
          cases e with
          | deref | loan | bot | var | cycle | field | ifThenElse => simp_all [Value.forgetSourceAt]
  | botSome | deadMutBorrowSome | deadShrBorrowSome =>
      subst_vars
      cases e with
      | deref | loan | bot | var | cycle | field | ifThenElse => simp_all [Value.forgetSourceAt]
  | lit | var | mutLoan | cyclicMutLoan | fakeMutLoan | shrLoan | shrBorrow | deadShrBorrowNone
    | resBorrow | activatedResBorrow | cyclicResBorrow | activatedResLoan | cyclicResLoan | box
    | botNone | tuple | mutBorrow | deadMutBorrowNone | cyclicMutBorrow | pinnedMutBorrow
    | virtualMutLoan | adt | cons | fnPtr | ifThenElse | variants =>
      subst_vars; cases e with | deref | loan | bot | var | cycle | field | ifThenElse => simp_all [Value.forgetSourceAt]

theorem Value.EndLifetimes.hardInitLfts_eq {D : BC.DeclCtx} {Ξ : BC.LftCtx}
    {v v' : Value} (h : v.EndLifetimes D Ξ v') : v'.hardInitLfts = v.hardInitLfts := by
  cases h with
  | lit | var | mutLoan | cyclicMutLoan | fakeMutLoan | shrLoan | shrBorrow | deadShrBorrowNone
    | deadShrBorrowSome | resBorrow | activatedResBorrow | cyclicResBorrow | resLoan
    | activatedResLoan | cyclicResLoan | box | botNone | botSome | tuple | mutBorrow
    | deadMutBorrowNone | deadMutBorrowSome | cyclicMutBorrow | pinnedMutBorrow | virtualMutLoan
    | adt | cons | fnPtr | ifThenElse | variants =>
    subst_vars
    simp [Value.hardInitLfts]

theorem Value.EndLifetimes.isContentContainer_back {D : BC.DeclCtx} {Ξ : BC.LftCtx}
    {v v' : Value} (h : v.EndLifetimes D Ξ v') (hc : v'.IsContentContainer) :
    v.IsContentContainer := by
  cases h with
  | lit | var | mutLoan | cyclicMutLoan | fakeMutLoan | shrLoan | shrBorrow | deadShrBorrowNone
    | deadShrBorrowSome | resBorrow | activatedResBorrow | cyclicResBorrow | resLoan
    | activatedResLoan | cyclicResLoan | box | botNone | botSome | tuple | mutBorrow
    | deadMutBorrowNone | deadMutBorrowSome | cyclicMutBorrow | pinnedMutBorrow | virtualMutLoan
    | adt | cons | fnPtr | ifThenElse | variants =>
    subst_vars
    simp_all [Value.IsContentContainer]

theorem forall₂_exists_of_mem_right {α β : Type*} {R : α → β → Prop} :
    ∀ {l₁ : List α} {l₂ : List β}, List.Forall₂ R l₁ l₂ → ∀ {b}, b ∈ l₂ → ∃ a ∈ l₁, R a b
  | _, _, .nil, _, hb => absurd hb (List.not_mem_nil)
  | _, _, .cons hab hrest, _, hb => by
      rcases List.mem_cons.mp hb with rfl | hb
      · exact ⟨_, List.mem_cons_self .., hab⟩
      · obtain ⟨a, ha, hr⟩ := forall₂_exists_of_mem_right hrest hb
        exact ⟨a, List.mem_cons_of_mem _ ha, hr⟩

/-- **The closing End keeps `outer_revealed_covered`**: along `Value.EndLifetimes`, the covers'
    BC views end their dead lifetimes (`BC.Forgettable.endLifetimesCtx_image`). -/
theorem Env.OuterRevealedCovered.endLifetimes {D : BC.DeclCtx} {Δ : TyVarCtx} {Γk : BC.LftCtx}
    {Ω Ω' : Env} (h : Env.OuterRevealedCovered D Δ Γk Ω) (hwf : Env.WellFormed D Δ Γk Ω true)
    (hnone : Ω.noLifetimeFor Γk) (hend : Env.EndLifetimes D Γk Ω Ω') :
    Env.OuterRevealedCovered D Δ Γk Ω' := by
  have hD : D.WellFormed := hwf.declsWf
  have hhid : Ω'.hidden = Ω.hidden := Env.EndLifetimes.hidden_eq hend
  have hW : Env.hctx Γk Ω' = Env.hctx Γk Ω := id hend.hctx_eq
  have hrel : Env.EndRel D (Env.hctx Γk Ω) Ω Ω' :=
    ⟨(Env.EndLifetimes.iff_hctx.mp hend).1, (Env.EndLifetimes.iff_hctx.mp hend).2.1⟩
  refine h.of_relF (Rel := Value.EndLifetimes D (Env.hctx Γk Ω))
    (fun a => by rw [hhid]) (fun hr hc => hr.childAt_right hc) (fun hr hc => hr.childAt hc)
    (fun {v v' e c'} hr hc => ?_) (fun hr hf => hr.forgetSourceAt_none_back hf)
    (fun hr => (hr.hardInitLfts_eq).le) (fun hr ℓ α₀ α τ_p_0 τ_p w hv => ?_)
    (fun hr hc => hr.isContentContainer_back hc) ?_
  · have := hr.visibleChildAt e
    rw [hc] at this
    cases hv : v.visibleChildAt e with
    | none => rw [hv] at this; cases this
    | some c => exact ⟨c, rfl⟩
  · rw [hr.hardInitLfts_eq, hv]
    rfl
  · intro x r' hmem
    obtain ⟨⟨b, r⟩, hmem₀, hb, hrel⟩ := forall₂_exists_of_mem_right hrel.outFrames.2 hmem
    simp only at hb
    subst hb
    refine ⟨r, hmem₀, hrel, fun R w w' hw hw' hww Α inside hf => ?_⟩
    have hmemΩ := Env.mem_bindings_of_mem_outFrames hmem₀
    have hwfw := (hwf.bindingsWf _ hmemΩ).read hw
    obtain ⟨Αw, hwfw⟩ := hwfw
    have hnw : w.noLifetimeFor (Env.hctx Γk Ω) := Value.noLifetimeFor_read
      (Value.noLifetimeFor.hctx_iff_hctx.mp (hnone _ hmemΩ)) hw
    refine ⟨Α.image ((Env.hctx Γk Ω).endLft), inside, ?_⟩
    rw [hW]
    exact BC.Forgettable.endLifetimesCtx_image hD (BC.EndCtx.refl _) hf
      (hwfw.toBC.toWF hwfw.toBC_closed) (hww.toBC_clean hnw)

theorem Value.dropDeadHidden_forgetSourceAt_back {v : Value}
    (hv : ∀ ℓ w, v ≠ .shrLoan false ℓ none w) {e : PathElem}
    (h : v.dropDeadHidden.forgetSourceAt e = none) : v.forgetSourceAt e = none := by
  cases v with
  | shrLoan vis ℓ α w =>
      cases e with | deref | loan | bot | var | cycle | field | ifThenElse => rfl
  | resLoan res =>
      cases res with
      | false | true =>
          cases e with
          | deref | loan | bot | var | cycle | field | ifThenElse =>
            simp_all [Value.dropDeadHidden, Value.forgetSourceAt]
  | bot o =>
      cases o with
      | none | some =>
          cases e with
          | deref | loan | bot | var | cycle | field | ifThenElse =>
            simp_all [Value.dropDeadHidden, Value.forgetSourceAt]
  | deadMutBorrow _ _ _ _ _ o | deadShrBorrow _ _ _ o =>
      cases o with
      | none | some =>
          cases e with
          | deref | loan | bot | var | cycle | field | ifThenElse =>
            simp_all [Value.dropDeadHidden, Value.forgetSourceAt]
  | lit | var | tuple | mutLoan | mutBorrow | cyclicMutLoan | cyclicMutBorrow
    | pinnedMutBorrow | virtualMutLoan | fakeMutLoan | shrBorrow | resBorrow
    | activatedResBorrow | cyclicResBorrow | activatedResLoan | cyclicResLoan | box | adt
    | fnPtr | ifThenElse | variants =>
      cases e with
      | deref | loan | bot | var | cycle | field | ifThenElse =>
        simp_all [Value.dropDeadHidden, Value.forgetSourceAt]

theorem Value.dropDeadHidden_hardInitLfts {v : Value} (hv : ∀ ℓ w, v ≠ .shrLoan false ℓ none w) :
    v.dropDeadHidden.hardInitLfts = v.hardInitLfts := by
  cases v with
  | shrLoan vis ℓ α w =>
      cases vis with
      | false =>
        cases α with
        | none => exact absurd rfl (hv ℓ w)
        | some => simp [Value.dropDeadHidden, Value.hardInitLfts]
      | true => cases α with | none | some => simp [Value.dropDeadHidden, Value.hardInitLfts]
  | bot o =>
      cases o with | none | some => simp [Value.dropDeadHidden, Value.hardInitLfts]
  | lit | var | tuple | mutLoan | mutBorrow | deadMutBorrow | cyclicMutLoan | cyclicMutBorrow
    | pinnedMutBorrow | virtualMutLoan | fakeMutLoan | shrBorrow | deadShrBorrow | resBorrow
    | activatedResBorrow | cyclicResBorrow | resLoan | activatedResLoan | cyclicResLoan | box
    | adt | fnPtr | ifThenElse | variants =>
      simp [Value.dropDeadHidden, Value.hardInitLfts]

theorem Value.dropDeadHidden_isContentContainer_back {v : Value}
    (hv : ∀ ℓ w, v ≠ .shrLoan false ℓ none w) (h : v.dropDeadHidden.IsContentContainer) :
    v.IsContentContainer := by
  cases v with
  | shrLoan vis ℓ α w =>
      cases vis with
      | false =>
        cases α with
        | none => exact absurd rfl (hv ℓ w)
        | some => simp_all [Value.dropDeadHidden, Value.IsContentContainer]
      | true =>
          cases α with | none | some => simp_all [Value.dropDeadHidden, Value.IsContentContainer]
  | bot o =>
      cases o with | none | some => simp_all [Value.dropDeadHidden, Value.IsContentContainer]
  | adt T n cons =>
      cases cons with | false | true => simp_all [Value.dropDeadHidden, Value.IsContentContainer]
  | lit | var | tuple | mutLoan | mutBorrow | deadMutBorrow | cyclicMutLoan | cyclicMutBorrow
    | pinnedMutBorrow | virtualMutLoan | fakeMutLoan | shrBorrow | deadShrBorrow | resBorrow
    | activatedResBorrow | cyclicResBorrow | resLoan | activatedResLoan | cyclicResLoan | box
    | fnPtr | ifThenElse | variants =>
      simp_all [Value.dropDeadHidden, Value.IsContentContainer]

/-- Back along a drop correspondence, a path crossing no forgettability source in the target
    crosses none in the source. -/
theorem DropCorr.forgetFreeAlong_back {v t : Value} {Q' Q : PathElems} (h : DropCorr v t Q' Q)
    (hf : t.ForgetFreeAlong Q) : v.ForgetFreeAlong Q' := by
  induction h with
  | nil => trivial
  | same => exact hf
  | erase _ ih => exact ⟨rfl, fun c hc => by cases hc; exact ih hf⟩
  | step hv hc hd _ ih =>
      refine ⟨Value.dropDeadHidden_forgetSourceAt_back hv hf.1, fun c' hc' => ?_⟩
      rw [hc] at hc'
      cases hc'
      exact ih (hf.2 _ hd)

/-- Forward along a drop correspondence, a node at a prefix of the source path has an image with
    the same BC view at a prefix of the target path. -/
theorem DropCorr.read_prefix_fwd {v t : Value} {Q' Q : PathElems} (h : DropCorr v t Q' Q) :
    ∀ {A B : PathElems} {w : Value}, Q' = A ++ B → Read v A w →
      ∃ A' B' w', Q = A' ++ B' ∧ Read t A' w' ∧ w'.toBC = w.toBC := by
  induction h with
  | @nil v =>
      intro A B w hAB hw
      obtain ⟨rfl, -⟩ := List.append_eq_nil_iff.mp hAB.symm
      obtain rfl : w = v := Read.det hw (.base rfl rfl)
      exact ⟨[], [], _, rfl, .base rfl rfl, Value.toBC_dropDeadHidden _⟩
  | @same v Q =>
      intro A B w hAB hw
      exact ⟨A, B, w, hAB, hw, rfl⟩
  | @erase ℓ w₀ Q' Q _ ih =>
      intro A B w hAB hw
      cases A with
      | nil =>
          obtain rfl : w = _ := Read.det hw (.base rfl rfl)
          exact ⟨[], Q, _, rfl, .base rfl rfl, by
            simp [Value.toBC, Value.toBC_dropDeadHidden]⟩
      | cons e A =>
          simp only [List.cons_append, List.cons.injEq] at hAB
          obtain ⟨rfl, rfl⟩ := hAB
          obtain ⟨c, hc, hcw⟩ := Read.cons_iff.mp hw
          cases hc
          exact ih rfl hcw
  | @step v c d e Q' Q _ hc hd _ ih =>
      intro A B w hAB hw
      cases A with
      | nil =>
          obtain rfl : w = v := Read.det hw (.base rfl rfl)
          exact ⟨[], e :: Q, _, rfl, .base rfl rfl, Value.toBC_dropDeadHidden _⟩
      | cons e' A =>
          simp only [List.cons_append, List.cons.injEq] at hAB
          obtain ⟨rfl, rfl⟩ := hAB
          obtain ⟨c', hc', hcw⟩ := Read.cons_iff.mp hw
          obtain rfl : c' = c := Option.some.inj (hc'.symm.trans hc)
          obtain ⟨A', B', w', hQ, hw', hto⟩ := ih rfl hcw
          exact ⟨e :: A', B', w', by simp [hQ], Read.cons_iff.mpr ⟨d, hd, hw'⟩, hto⟩

/-- **The closing drop of the hidden shared loans at `∅` keeps `outer_revealed_covered`**: a read
    of the dropped environment is one of the source along a corresponding path
    (`Read.dropDeadHidden_corr`), which keeps visibility, forgettability sources, the typed
    containers and the hard initial lifetimes, and the covers keep their BC views. -/
theorem Env.OuterRevealedCovered.dropDeadHidden {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : BC.LftCtx}
    {Ω : Env} (h : Env.OuterRevealedCovered D Δ Γ Ω) :
    Env.OuterRevealedCovered D Δ Γ Ω.dropDeadHidden := by
  intro x r' Q₀ e R y' c' u' hmem hvis hy' hct hyc hu hfree hmb ⟨a, ha, hfz, hh⟩
  rw [Env.hidden_dropDeadHidden] at hh
  simp only [Env.hctx_dropDeadHidden]
  obtain ⟨j, hj, hgj⟩ := Env.mem_outFrames_bindings_iff.mp hmem
  have hget : ∃ r, Ω.bindings[j]? = some (BC.Binder.named x, r) ∧ r' = r.dropDeadHidden := by
    simp only [Env.bindings_dropDeadHidden, List.getElem?_map] at hgj
    obtain ⟨⟨b, r⟩, hbr, hp⟩ := Option.map_eq_some_iff.mp hgj
    simp only [Prod.mk.injEq] at hp
    obtain ⟨rfl, rfl⟩ := hp
    exact ⟨r, hbr, rfl⟩
  obtain ⟨r, hbr, rfl⟩ := hget
  have hmem₀ : (BC.Binder.named x, r) ∈ Ω.outFrames.bindings := by
    refine Env.mem_outFrames_bindings_iff.mpr ⟨j, ?_, hbr⟩
    simpa [Env.curFrame_bindings_dropDeadHidden] using hj
  -- the container
  obtain ⟨Q₀₀, y, hy, hcorrY, hyy⟩ := Read.dropDeadHidden_corr Q₀ hy'
  have hvis₀ : r.VisibleAlong Q₀₀ := hcorrY.visibleAlong_iff.mpr hvis
  have hfreeY : r.ForgetFreeAlong Q₀₀ := hcorrY.forgetFreeAlong_back hfree.of_append
  -- the node, below the child `c'` of `y'`
  obtain ⟨c, hyc₀, R₀, u, hu₀, hcorrU, hct₀, hcov⟩ : ∃ c, y.childAt e = some c ∧
      ∃ R₀ u, Read c R₀ u ∧ c.ForgetFreeAlong R₀ ∧ y.IsContentContainer ∧
        ((u' = u ∨ (u' = u.dropDeadHidden ∧ ∀ ℓ w, u ≠ .shrLoan false ℓ none w)) ∧
        ∀ R₁ R₂ w, R₀ = R₁ ++ R₂ → Read c R₁ w →
          ∃ R₁' R₂' w', R = R₁' ++ R₂' ∧ Read c' R₁' w' ∧ w'.toBC = w.toBC) := by
    have hfc : c'.ForgetFreeAlong R :=
      (Value.forgetFreeAlong_append_read hfree hy').2 c' hyc
    have hsame : y = y' → ∃ c, y.childAt e = some c ∧
        ∃ R₀ u, Read c R₀ u ∧ c.ForgetFreeAlong R₀ ∧ y.IsContentContainer ∧
          ((u' = u ∨ (u' = u.dropDeadHidden ∧ ∀ ℓ w, u ≠ .shrLoan false ℓ none w)) ∧
          ∀ R₁ R₂ w, R₀ = R₁ ++ R₂ → Read c R₁ w →
            ∃ R₁' R₂' w', R = R₁' ++ R₂' ∧ Read c' R₁' w' ∧ w'.toBC = w.toBC) := by
      rintro rfl
      exact ⟨c', hyc, R, u', hu, hfc, hct, .inl rfl,
        fun R₁ R₂ w hR hw => ⟨R₁, R₂, w, hR, hw, rfl⟩⟩
    rcases hyy with hyy | ⟨hyy, hnd⟩
    · exact hsame hyy.symm
    · rcases Value.dropDeadHidden_childAt_cases hnd with hdy | hch
      · exact hsame (hdy.symm.trans hyy.symm)
      · rw [hyy] at hyc hct
        obtain ⟨c, hcy, rfl⟩ := hch e c' hyc
        obtain ⟨R₀, u, hu₀, hcorr, huu⟩ := Read.dropDeadHidden_corr R hu
        exact ⟨c, hcy, R₀, u, hu₀, hcorr.forgetFreeAlong_back hfc,
          Value.dropDeadHidden_isContentContainer_back hnd hct, huu.imp_right id,
          fun R₁ R₂ w hR hw => hcorr.read_prefix_fwd hR hw⟩
  have hfsY : y.forgetSourceAt e = none := by
    cases y with
    | adt T n cons =>
        cases e with | deref | loan | bot | var | cycle | field | ifThenElse => rfl
    | pinnedMutBorrow | cyclicMutBorrow | activatedResLoan | activatedResBorrow =>
        cases e with | deref | loan | bot | var | cycle | field | ifThenElse => rfl
    | _ => simp [Value.IsContentContainer] at hct₀
  have hfree₀ : r.ForgetFreeAlong (Q₀₀ ++ e :: R₀) := by
    refine hfreeY.append fun w hw => ?_
    obtain rfl : w = y := Read.det hw hy
    exact ⟨hfsY, fun c₁ hc₁ => by rw [hyc₀] at hc₁; cases hc₁; exact hcorrU⟩
  have hmbu : ∀ ℓ α₀ α τ_p_0 τ_p w, u ≠ .mutBorrow ℓ α₀ α τ_p_0 τ_p w := by
    rintro ℓ α₀ α τ_p_0 τ_p w rfl
    rcases hcov.1 with rfl | ⟨rfl, -⟩
    · exact hmb _ _ _ _ _ _ rfl
    · exact hmb ℓ α₀ α τ_p_0 τ_p w.dropDeadHidden (by simp [Value.dropDeadHidden])
  have hau : a ∈ u.hardInitLfts := by
    rcases hcov.1 with rfl | ⟨rfl, hnd⟩
    · exact ha
    · rwa [Value.dropDeadHidden_hardInitLfts hnd] at ha
  obtain ⟨R₁, R₂, w, hR, hw, Α, inside, hf⟩ := h x r Q₀₀ e R₀ y c u hmem₀ hvis₀ hy hct₀ hyc₀
    hu₀ hfree₀ hmbu ⟨a, hau, hfz, hh⟩
  obtain ⟨R₁', R₂', w', hR', hw', hto⟩ := hcov.2 R₁ R₂ w hR hw
  exact ⟨R₁', R₂', w', hR', hw', Α, inside, hto ▸ hf⟩

end BorrowCheck.LLBCA

end
