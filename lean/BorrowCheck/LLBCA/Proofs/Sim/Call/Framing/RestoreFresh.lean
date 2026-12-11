module

public import BorrowCheck.LLBCA.Proofs.Sim.Call.Framing.LayoutRestoreRevealed
public import BorrowCheck.LLBCA.Proofs.Sim.Paths.WriteReadCases
public import BorrowCheck.LLBCA.Proofs.Sim.Environment.OuterRevealedEnd

/-!
# The container facts of a tracked lifetime across the layout restore

The depth-0 carry of a callee body gives, for the caller's frame, the kill-steps of the mutable
borrows and the covers of the other nodes whose (hard) initial lifetime is tracked, below the typed
containers at visible paths. Restoring the caller's layout before the return
(`Env.restoreCallerLayout`) changes the stored BC types outside the typed containers
(`Value.eraseTypes`), then removes the hidden empty shared wrappers (`Value.strictView`): both keep
these facts, the containers' contents being kept verbatim by the first, and their BC views by the
second. Proof-only.
-/

@[expose] public section

namespace BorrowCheck.LLBCA

/-- Proof-only: below a typed container at a visible path of `root`, every mutable borrow whose
    initial lifetime is in `F` has its kill-step in `G`. -/
def Value.ContainerKillSteps (D : BC.DeclCtx) (Δ : TyVarCtx) (G : BC.LftCtx)
    (F : Finset Lifetime) (root : Value) : Prop :=
  ∀ (Q₀ : PathElems) (e : PathElem) (R : PathElems) (y c : Value) (ℓ : LoanId) (α₀ : Lifetime)
    (α : Option Lifetime) (τ_p_0 τ_p : BC.Ty) (w : Value),
    root.VisibleAlong Q₀ → Read root Q₀ y → y.IsContentContainer → y.childAt e = some c →
    Read c R (.mutBorrow ℓ α₀ α τ_p_0 τ_p w) → α₀ ∈ F →
    HasType D Δ (G.killOpt (some α₀)) ∅ w τ_p

/-- Proof-only: below a typed container at a visible path of `root`, every node other than a
    mutable borrow, read along a path crossing no forgettability source, with a hard initial
    lifetime in `F`, has a forgettable ancestor-or-self below the container, in `G`
    (`Env.RevealPayload` at one root). -/
def Value.RevealedCoveredF (D : BC.DeclCtx) (Δ : TyVarCtx) (G : BC.LftCtx)
    (F : Finset Lifetime) (root : Value) : Prop :=
  ∀ (Q₀ : PathElems) (e : PathElem) (R : PathElems) (y c u : Value),
    root.VisibleAlong Q₀ → Read root Q₀ y → y.IsContentContainer → y.childAt e = some c →
    Read c R u → root.ForgetFreeAlong (Q₀ ++ e :: R) →
    (∀ ℓ α₀ α τ_p_0 τ_p w, u ≠ .mutBorrow ℓ α₀ α τ_p_0 τ_p w) →
    (∃ a ∈ u.hardInitLfts, a ∈ F) →
    ∃ R₁ R₂ w, R = R₁ ++ R₂ ∧ Read c R₁ w ∧
      ∃ Α inside, BC.Forgettable D Δ.toBC G Α inside w.toBC

/-- Proof-only: the two container facts of the tracked lifetimes `F` at one root. -/
def Value.FreshCovered (D : BC.DeclCtx) (Δ : TyVarCtx) (G : BC.LftCtx) (F : Finset Lifetime)
    (root : Value) : Prop :=
  root.ContainerKillSteps D Δ G F ∧ root.RevealedCoveredF D Δ G F

theorem Value.FreshCovered.mono {D : BC.DeclCtx} {Δ : TyVarCtx} {G G' : BC.LftCtx}
    {F : Finset Lifetime} {root : Value} (h : root.FreshCovered D Δ G F) (hle : BC.Ctx.Le G G') :
    root.FreshCovered D Δ G' F := by
  refine ⟨fun Q₀ e R y c ℓ α₀ α τ_p_0 τ_p w hv hy hct hyc hr hF => ?_, fun Q₀ e R y c u hv hy hct
    hyc hu hfree hmb hob => ?_⟩
  · exact HasType.mono (hle.kill (some α₀)) (h.1 Q₀ e R y c ℓ α₀ α τ_p_0 τ_p w hv hy hct hyc hr hF)
  · obtain ⟨R₁, R₂, w, hR, hw, Α, inside, hf⟩ := h.2 Q₀ e R y c u hv hy hct hyc hu hfree hmb hob
    exact ⟨R₁, R₂, w, hR, hw, Α, inside, hf.mono hle⟩

/-- **The container facts across a change of the stored types** outside the typed containers
    (`Value.eraseTypes`). -/
theorem Value.FreshCovered.of_eraseTypes {D : BC.DeclCtx} {Δ : TyVarCtx} {G : BC.LftCtx}
    {F : Finset Lifetime} {r r' : Value} (h : r.FreshCovered D Δ G F)
    (he : r.eraseTypes = r'.eraseTypes) : r'.FreshCovered D Δ G F := by
  let Rel : Value → Value → Prop := fun v v' => v.eraseTypes = v'.eraseTypes
  have hchild : ∀ {v v' : Value} {e : PathElem} {c' : Value}, Rel v v' →
      v'.childAt e = some c' → ∃ c, v.childAt e = some c ∧ Rel c c' :=
    fun hr hc => Value.eraseTypes_childAt hr hc
  have hchild' : ∀ {v v' : Value} {e : PathElem} {c : Value}, Rel v v' →
      v.childAt e = some c → ∃ c', v'.childAt e = some c' ∧ Rel c c' := by
    intro v v' e c hr hc
    obtain ⟨c', hc', hr'⟩ := Value.eraseTypes_childAt hr.symm hc
    exact ⟨c', hc', hr'.symm⟩
  have hvc : ∀ {v v' : Value} {e : PathElem} {c' : Value}, Rel v v' →
      v'.visibleChildAt e = some c' → ∃ c, v.visibleChildAt e = some c := by
    intro v v' e c' hr hc'
    have hs : (v.visibleChildAt e).isSome := by
      rw [← Value.eraseTypes_visibleChildAt_isSome, hr, Value.eraseTypes_visibleChildAt_isSome,
        hc']
      rfl
    exact Option.isSome_iff_exists.mp hs
  have hfs : ∀ {v v' : Value} {e : PathElem}, Rel v v' → v'.forgetSourceAt e = none →
      v.forgetSourceAt e = none := by
    intro v v' e hr hf
    rw [← Value.eraseTypes_forgetSourceAt_none, hr, Value.eraseTypes_forgetSourceAt_none]
    exact hf
  /- the container read in `r'` is one of `r`, with the same children -/
  have hcont : ∀ {Q₀ : PathElems} {e : PathElem} {y' c' : Value}, r'.VisibleAlong Q₀ →
      Read r' Q₀ y' → y'.IsContentContainer → y'.childAt e = some c' →
      ∃ y, r.VisibleAlong Q₀ ∧ Read r Q₀ y ∧ y.IsContentContainer ∧ y.childAt e = some c' := by
    intro Q₀ e y' c' hvis hy' hct' hyc'
    obtain ⟨y, hy, hyy⟩ := Value.rel_read_back hchild he hy'
    have hct : y.IsContentContainer := by
      rw [← Value.isContentContainer_eraseTypes, hyy, Value.isContentContainer_eraseTypes]
      exact hct'
    refine ⟨y, Value.rel_visibleAlong_back hchild hvc he hvis, hy, hct, ?_⟩
    rw [← Value.childAt_eraseTypes_container hct, hyy, Value.childAt_eraseTypes_container hct',
      hyc']
  refine ⟨fun Q₀ e R y' c' ℓ α₀ α τ_p_0 τ_p w hvis hy' hct' hyc' hr hF => ?_,
    fun Q₀ e R y' c' u' hvis hy' hct' hyc' hu' hfree' hmb' hob => ?_⟩
  · obtain ⟨y, hvis₀, hy, hct, hyc⟩ := hcont hvis hy' hct' hyc'
    exact h.1 Q₀ e R y c' ℓ α₀ α τ_p_0 τ_p w hvis₀ hy hct hyc hr hF
  · obtain ⟨y, hvis₀, hy, hct, hyc⟩ := hcont hvis hy' hct' hyc'
    exact h.2 Q₀ e R y c' u' hvis₀ hy hct hyc hu'
      (Value.rel_forgetFreeAlong_back hchild' hfs he hfree') hmb' hob

/-- **The container facts across `Value.strictView`.** -/
theorem Value.FreshCovered.strictView {D : BC.DeclCtx} {Δ : TyVarCtx} {G : BC.LftCtx}
    {F : Finset Lifetime} {r : Value} (h : r.FreshCovered D Δ G F) :
    r.strictView.FreshCovered D Δ G F := by
  refine ⟨?_, ?_⟩
  · intro Q₀' e R' y' c' ℓ α₀ α τ_p_0 τ_p w' hvis' hy' hct' hyc' hr' hF
    obtain ⟨Q₀, y, hy, hnode_y, hvisQ, -, -⟩ := Value.strictView_backRead Q₀' r y' hy'
    obtain ⟨hct, cy, hyc, hcc⟩ : y.IsContentContainer ∧
        ∃ cy, y.childAt e = some cy ∧ (c' = cy ∨ c' = cy.strictView) := by
      rcases hnode_y with rfl | ⟨rfl, hns⟩
      · exact ⟨hct', c', hyc', .inl rfl⟩
      · refine ⟨(Value.strictView_isContentContainer hns).mp hct', ?_⟩
        rcases Value.childAt_strictView hyc' with ⟨cy, hcy, hc⟩ | ⟨ℓ, x, hx, -⟩
        · exact ⟨cy, hcy, hc.symm⟩
        · exact absurd ⟨ℓ, x, hx⟩ hns
    rcases hcc with rfl | rfl
    · exact h.1 Q₀ e R' y c' ℓ α₀ α τ_p_0 τ_p w' (hvisQ hvis') hy hct hyc hr' hF
    · obtain ⟨R, u, hu, hnode, -, -, -⟩ := Value.strictView_backRead R' cy _ hr'
      rcases hnode with rfl | ⟨hu', hns⟩
      · exact h.1 Q₀ e R y cy ℓ α₀ α τ_p_0 τ_p w' (hvisQ hvis') hy hct hyc hu hF
      · cases u with
        | mutBorrow ℓ₀ a₀ a τ₀ τ w₀ =>
            rw [Value.strictView_mutBorrow rfl] at hu'
            injection hu' with h₁ h₂ h₃ h₄ h₅ h₆
            subst h₁ h₂ h₃ h₄ h₅ h₆
            have hk := h.1 Q₀ e R y cy ℓ α₀ α τ_p_0 τ_p w₀ (hvisQ hvis') hy hct hyc hu hF
            unfold HasType at hk ⊢
            rwa [Value.strictView_toBC]
        | shrLoan vis ℓ₀ a c₀ =>
            cases vis with
            | false | true =>
                cases a with
                | none | some => simp_all [Value.Stripped, Value.strictView]
        | bot o τ => cases o with | none | some => simp [Value.strictView] at hu'
        | deadMutBorrow _ _ _ _ _ o | deadShrBorrow _ _ _ o =>
            cases o with | none | some => simp [Value.strictView] at hu'
        | _ => simp [Value.strictView] at hu'
  · exact (show r.RevealedCoveredF D Δ G F from h.2) |> fun h₂ => by
      intro Q₀' e R' y' c' u' hvis' hy' hct' hyc' hu' hfree' hmb' ⟨a, ha, haF⟩
      obtain ⟨Q₀, y, hy, hnode_y, hvisQ, hffQ, -⟩ := Value.strictView_backRead Q₀' r y' hy'
      have hffQ₀ : r.ForgetFreeAlong Q₀ := hffQ hfree'.of_append
      have hffy' : y'.ForgetFreeAlong (e :: R') := Value.forgetFreeAlong_append_read hfree' hy'
      obtain ⟨hct, hfs, cy, hyc, hcc⟩ : y.IsContentContainer ∧ y.forgetSourceAt e = none ∧
          ∃ cy, y.childAt e = some cy ∧ (c' = cy ∨ c' = cy.strictView) := by
        rcases hnode_y with rfl | ⟨rfl, hns⟩
        · exact ⟨hct', hffy'.1, c', hyc', .inl rfl⟩
        · refine ⟨(Value.strictView_isContentContainer hns).mp hct',
            Value.strictView_forgetSourceAt hns hffy'.1, ?_⟩
          rcases Value.childAt_strictView hyc' with ⟨cy, hcy, hc⟩ | ⟨ℓ, x, hx, -⟩
          · exact ⟨cy, hcy, hc.symm⟩
          · exact absurd ⟨ℓ, x, hx⟩ hns
      have hffc' : c'.ForgetFreeAlong R' := hffy'.2 c' hyc'
      have hfree : ∀ R, cy.ForgetFreeAlong R → r.ForgetFreeAlong (Q₀ ++ e :: R) := by
        intro R hR
        refine hffQ₀.append fun w hw => ?_
        obtain rfl : w = y := Read.det hw hy
        refine ⟨hfs, fun x hx => ?_⟩
        obtain rfl : x = cy := Option.some.inj (hx.symm.trans hyc)
        exact hR
      rcases hcc with rfl | rfl
      · exact h₂ Q₀ e R' y c' u' (hvisQ hvis') hy hct hyc hu' (hfree R' hffc') hmb'
          ⟨a, ha, haF⟩
      · obtain ⟨R, u, hu, hnode, -, hff_u, hcov⟩ := Value.strictView_backRead R' cy u' hu'
        have hhard : u'.hardInitLfts = u.hardInitLfts := by
          rcases hnode with rfl | ⟨rfl, hns⟩
          · rfl
          · exact Value.strictView_hardInitLfts hns
        have hmb : ∀ ℓ α₀ α τ_p_0 τ_p w, u ≠ .mutBorrow ℓ α₀ α τ_p_0 τ_p w := by
          rcases hnode with rfl | ⟨rfl, -⟩
          · exact hmb'
          · exact fun ℓ α₀ α τ_p_0 τ_p w hu₀ => hmb' _ _ _ _ _ _ (Value.strictView_mutBorrow hu₀)
        obtain ⟨R₁, R₂, w, hR, hw, Α, inside, hf⟩ := h₂ Q₀ e R y cy u (hvisQ hvis') hy hct hyc hu
          (hfree R (hff_u hffc')) hmb ⟨a, hhard ▸ ha, haF⟩
        obtain ⟨R₁', R₂', w', hR', hw', hww⟩ := hcov R₁ R₂ w hR hw
        exact ⟨R₁', R₂', w', hR', hw', Α, inside, hww ▸ hf⟩

/-- A path visible all along crosses no forgettability source. -/
theorem Value.VisibleAlong.forgetFreeAlong : ∀ {P : PathElems} {v : Value},
    v.VisibleAlong P → v.ForgetFreeAlong P
  | [], _, _ => trivial
  | e :: P, v, h => by
      obtain ⟨c, hc, hP⟩ := Value.visibleAlong_cons.mp h
      refine ⟨?_, fun c' hc' => ?_⟩
      · cases v with
        | bot o τ | deadMutBorrow _ _ _ _ τ o | deadShrBorrow _ _ τ o => cases o with | none | some => cases e with | deref | loan | cycle | bot | var | field | ifThenElse => simp_all [Value.visibleChildAt]
        | resLoan res =>
            cases res with
            | false | true =>
                cases e with
                | deref | loan | cycle | bot | var | field | ifThenElse =>
                    simp_all [Value.visibleChildAt, Value.forgetSourceAt]
        | lit | var | tuple | variants | mutLoan | mutBorrow | cyclicMutLoan
        | cyclicMutBorrow | pinnedMutBorrow | virtualMutLoan | fakeMutLoan | shrLoan
        | shrBorrow | resBorrow | activatedResBorrow | cyclicResBorrow
        | activatedResLoan | cyclicResLoan | box | adt | fnPtr | ifThenElse => cases e with | deref | loan | cycle | bot | var | field | ifThenElse => simp_all [Value.visibleChildAt, Value.forgetSourceAt]
      · obtain rfl : c' = c :=
          Option.some.inj (hc'.symm.trans (Value.childAt_of_visibleChildAt hc))
        exact Value.VisibleAlong.forgetFreeAlong hP

/-- A visible path entering a node at a child enters it at a child `toBC` converts. -/
theorem Value.VisibleAlong.visibleChildAt_of_read' {v y : Value} :
    ∀ {Q : PathElems} {e : PathElem} {R : PathElems}, v.VisibleAlong (Q ++ e :: R) →
      Read v Q y → ∃ c, y.visibleChildAt e = some c
  | [], e, R, hv, hr => by
      obtain rfl : y = v := Read.det hr (.base rfl rfl)
      obtain ⟨c, hc, -⟩ := Value.visibleAlong_cons.mp hv
      exact ⟨c, hc⟩
  | e' :: Q, e, R, hv, hr => by
      obtain ⟨c, hc, hv'⟩ := Value.visibleAlong_cons.mp hv
      obtain ⟨c', hc', hr'⟩ := Read.cons_iff.mp hr
      obtain rfl : c' = c :=
        Option.some.inj (hc'.symm.trans (Value.childAt_of_visibleChildAt hc))
      exact Value.VisibleAlong.visibleChildAt_of_read' hv' hr'

/-- A typed container is no forgettability source. -/
theorem Value.IsContentContainer.forgetSourceAt {y : Value} (hy : y.IsContentContainer)
    (e : PathElem) : y.forgetSourceAt e = none := by
  cases y with
  | adt => cases e with | deref | loan | cycle | bot | var | field | ifThenElse => rfl
  | pinnedMutBorrow | cyclicMutBorrow | activatedResLoan | activatedResBorrow => cases e with | deref | loan | cycle | bot | var | field | ifThenElse => rfl
  | _ => exact absurd hy (by simp [Value.IsContentContainer])

/-- **The container facts beside a visible write.** Writing at a path `P` visible in `u_c` leaves,
    for a typed container at a visible path of the result and a child `toBC` does not convert,
    with the node below off `P`, the container facts of `u_c`: a visible write path never enters
    the content of a typed container. -/
theorem Value.FreshCovered.write_beside {D : BC.DeclCtx} {Δ : TyVarCtx} {G : BC.LftCtx}
    {F : Finset Lifetime} {u_c v u' : Value} {P : PathElems} (h : u_c.FreshCovered D Δ G F)
    (hvisP : u_c.VisibleAlong P) (hw : Write u_c P v u') {Q₀ R : PathElems} {e : PathElem}
    {y d : Value} (hQ : u'.VisibleAlong Q₀) (hy : Read u' Q₀ y) (hct : y.IsContentContainer)
    (hyd : y.childAt e = some d) (hn : ¬ P <+: Q₀ ++ e :: R) :
    (∀ ℓ α₀ α τ_p_0 τ_p w, Read d R (.mutBorrow ℓ α₀ α τ_p_0 τ_p w) → α₀ ∈ F →
      HasType D Δ (G.killOpt (some α₀)) ∅ w τ_p) ∧
    (∀ u, Read d R u → u'.ForgetFreeAlong (Q₀ ++ e :: R) →
      (∀ ℓ α₀ α τ_p_0 τ_p w, u ≠ .mutBorrow ℓ α₀ α τ_p_0 τ_p w) →
      (∃ a ∈ u.hardInitLfts, a ∈ F) →
      ∃ R₁ R₂ w, R = R₁ ++ R₂ ∧ Read d R₁ w ∧
        ∃ Α inside, BC.Forgettable D Δ.toBC G Α inside w.toBC) := by
  have hQ₀ : u_c.VisibleAlong Q₀ := (hw.visibleAlong_iff Q₀ fun e' S hS =>
    hn ⟨e' :: S ++ e :: R, by rw [hS]; simp⟩).mp hQ
  obtain ⟨y₀, hy₀, hct₀, hyd₀⟩ : ∃ y₀, Read u_c Q₀ y₀ ∧ y₀.IsContentContainer ∧
      y₀.childAt e = some d := by
    rcases hw.read_cases hy with ⟨-, hs⟩ | ⟨S, hS, -⟩ | ⟨S, hPS, hne, old, hold, hwo⟩
    · exact ⟨y, hs, hct, hyd⟩
    · exact absurd ⟨S ++ e :: R, by rw [hS]; simp⟩ hn
    · obtain ⟨e', S', rfl⟩ := List.exists_cons_of_ne_nil hne
      have hold_ct : old.IsContentContainer := (hwo.isContentContainer_cons).mp hct
      by_cases hee : e' = e
      · subst hee
        obtain ⟨c, hc⟩ := Value.VisibleAlong.visibleChildAt_of_read' (hPS ▸ hvisP) hold
        rw [hold_ct.visibleChildAt] at hc
        cases hc
      · have hdis : PathElems.Disjoint (e' :: S') [e] := by
          refine ⟨fun ⟨t, ht⟩ => hee ?_, fun ⟨t, ht⟩ => hee ?_⟩
          · simp only [List.cons_append, List.cons.injEq] at ht
            exact ht.1
          · simp only [List.cons_append, List.cons.injEq] at ht
            exact ht.1.symm
        have hr := (hwo.read_disjoint_value hdis).mp (Read.cons_iff.mpr ⟨d, hyd, .base rfl rfl⟩)
        obtain ⟨d', hd', hdr⟩ := Read.cons_iff.mp hr
        obtain rfl : d' = d := Read.det (.base rfl rfl) hdr
        exact ⟨old, hold, hold_ct, hd'⟩
  refine ⟨fun ℓ α₀ α τ_p_0 τ_p w hr hF =>
    h.1 Q₀ e R y₀ d ℓ α₀ α τ_p_0 τ_p w hQ₀ hy₀ hct₀ hyd₀ hr hF,
    fun u hu hfree hmb hob => h.2 Q₀ e R y₀ d u hQ₀ hy₀ hct₀ hyd₀ hu ?_ hmb hob⟩
  have hdR : d.ForgetFreeAlong R := (Value.forgetFreeAlong_append_read hfree hy).2 d hyd
  refine hQ₀.forgetFreeAlong.append fun w hw' => ?_
  obtain rfl : w = y₀ := Read.det hw' hy₀
  refine ⟨hct₀.forgetSourceAt e, fun x hx => ?_⟩
  obtain rfl : x = d := Option.some.inj (hx.symm.trans hyd₀)
  exact hdR

end BorrowCheck.LLBCA

end
