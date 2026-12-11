module

public import BorrowCheck.LLBCA.Proofs.Sim.Call.Frame.RevealPayload
public import BorrowCheck.LLBCA.Proofs.Sim.Reorg.EndLifetimes.OuterRevealedExit
import all BorrowCheck.LLBCA.Proofs.Sim.Reorg.EndLifetimes.Finish

/-!
# The carried covers across the closing End of a callee's lifetime-ending phase

`Env.RevealPayload` across the metadata End (`Env.EndRel`) and the drop of the hidden shared loans
at `∅`, at any depth: the proofs of `Env.OuterRevealedCovered.endLifetimes` and
`Env.OuterRevealedCovered.dropDeadHidden`, with the tracked lifetimes given by a set. Proof-only.
-/

@[expose] public section

namespace BorrowCheck.LLBCA.Call

open private Value.EndLifetimes.childAt Value.EndLifetimes.read Value.noLifetimeFor_read
  from BorrowCheck.LLBCA.Proofs.Sim.Reorg.EndLifetimes.Finish

section
variable {Rel : Value → Value → Prop}

/-- **The carried covers along a node relation, with forgettability transported**
    (`Env.OuterRevealedCovered.of_relF`). -/
theorem Env.RevealPayload.of_relF {D : BC.DeclCtx} {Δ : TyVarCtx} {G G' : BC.LftCtx}
    {F : Finset Lifetime} {Ω Ω' : Env} (h : Env.RevealPayload D Δ G F Ω)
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
          BC.Forgettable D Δ.toBC G Α inside w.toBC →
          ∃ Α' inside', BC.Forgettable D Δ.toBC G' Α' inside' w'.toBC) :
    Env.RevealPayload D Δ G' F Ω' := by
  intro x r' Q₀ e R y' c' u' hmem hvis hy' hct' hyc' hu' hfree hmb' ⟨a, ha, haF⟩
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
    ⟨a, hhard hurel ha, haF⟩
  obtain ⟨w', hw', hww⟩ := Value.rel_read_fwd hchild' hcrel hw
  have hrw : Read r (Q₀ ++ e :: R₁) w := hy.append (Read.cons_iff.mpr ⟨c, hyc, hw⟩)
  have hrw' : Read r' (Q₀ ++ e :: R₁) w' := hy'.append (Read.cons_iff.mpr ⟨c', hyc', hw'⟩)
  obtain ⟨Α', inside', hf'⟩ := hcov _ w w' hrw hrw' hww Α inside hf
  exact ⟨R₁, R₂, w', hR, hw', Α', inside', hf'⟩

end

/-- **The carried covers across the metadata End** (`Env.OuterRevealedCovered.endLifetimes`):
    along `Value.EndLifetimes`, the covers' BC views end their dead lifetimes. -/
theorem Env.RevealPayload.endRel {D : BC.DeclCtx} {Δ : TyVarCtx} {G Γe : BC.LftCtx}
    {F : Finset Lifetime} {Ω Ω' : Env} {allowDead : Bool} (hD : D.WellFormed)
    (h : Env.RevealPayload D Δ G F Ω) (hrel : Env.EndRel D Γe Ω Ω')
    (hwf : ∀ p ∈ Ω.bindings, p.2.WellFormed D Δ Γe ∅ allowDead)
    (hnone : ∀ p ∈ Ω.bindings, p.2.noLifetimeFor Γe)
    (hG : BC.Ctx.Le G Γe) (hG' : BC.Ctx.Le Γe G) :
    Env.RevealPayload D Δ G F Ω' := by
  refine h.of_relF (Rel := Value.EndLifetimes D Γe)
    (fun hr hc => hr.childAt_right hc) (fun hr hc => hr.childAt hc)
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
    obtain ⟨Αw, hwfw⟩ := (hwf _ hmemΩ).read hw
    have hnw : w.noLifetimeFor Γe := Value.noLifetimeFor_read (hnone _ hmemΩ) hw
    exact ⟨Α.image Γe.endLft, inside, (BC.Forgettable.endLifetimesCtx_image hD (BC.EndCtx.refl _)
      (hf.mono hG) (hwfw.toBC.toWF hwfw.toBC_closed) (hww.toBC_clean hnw)).mono hG'⟩

/-- **The carried covers across the drop of the hidden shared loans at `∅`**
    (`Env.OuterRevealedCovered.dropDeadHidden`). -/
theorem Env.RevealPayload.dropDeadHidden {D : BC.DeclCtx} {Δ : TyVarCtx} {G : BC.LftCtx}
    {F : Finset Lifetime} {Ω : Env} (h : Env.RevealPayload D Δ G F Ω) :
    Env.RevealPayload D Δ G F Ω.dropDeadHidden := by
  intro x r' Q₀ e R y' c' u' hmem hvis hy' hct hyc hu hfree hmb ⟨a, ha, haF⟩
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
  obtain ⟨Q₀₀, y, hy, hcorrY, hyy⟩ := Read.dropDeadHidden_corr Q₀ hy'
  have hvis₀ : r.VisibleAlong Q₀₀ := hcorrY.visibleAlong_iff.mpr hvis
  have hfreeY : r.ForgetFreeAlong Q₀₀ := hcorrY.forgetFreeAlong_back hfree.of_append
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
    | adt T n cons => cases e with | deref | loan | cycle | bot | var | field | ifThenElse => rfl
    | pinnedMutBorrow | cyclicMutBorrow | activatedResLoan | activatedResBorrow => cases e with | deref | loan | cycle | bot | var | field | ifThenElse => rfl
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
    hu₀ hfree₀ hmbu ⟨a, hau, haF⟩
  obtain ⟨R₁', R₂', w', hR', hw', hto⟩ := hcov.2 R₁ R₂ w hR hw
  exact ⟨R₁', R₂', w', hR', hw', Α, inside, hto ▸ hf⟩

end BorrowCheck.LLBCA.Call

end
