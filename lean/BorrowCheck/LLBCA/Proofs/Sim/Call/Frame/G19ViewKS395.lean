module

public import BorrowCheck.LLBCA.Proofs.Sim.Call.Frame.CallerFresh

/-!
# The view kill-steps of the caller's frame across a call (round m395A, T6 for E1)

`reports/bc3-wA-m395.md`. The body of a call carries, at depth `0` (the caller's frames during the
callee), the view-tracked outer kill-steps (`Env.KillStepsCarryVT`, the kill-step at the view of a
borrow whose view is tracked) and the reach-tracked ones (`Env.RCarry_m297A`, the kill-step at a
hidden view of a borrow whose initial lifetime is reached from the tracked set). Read at the named
bindings of the caller's frame, below the typed containers at visible paths, they are the
container facts `Value.ContainerViewKS_m395A`; across the restore of the caller's layout
(`Value.eraseTypes`, `Value.strictView`) and the visible output store they are kept, as the
container facts of `Value.FreshCovered`. At a call made in `Γ` from `Ω`, the tracked sets are the
lifetimes fresh at the call (`CallerViewKS_m395A`), which the CallPtr's `End {γ}` reads at
`F = {γ}` (E1, `ReorgEnd.G19Entry_m388A`). Proof-only.
-/

@[expose] public section

namespace BorrowCheck.LLBCA

/-- Proof-only (round m395A): below a typed container at a visible path of `root`, every mutable
    borrow with a view `a` and an initial lifetime `α₀` such that `P α₀ a` has its kill-step at its
    view in `G`. -/
def Value.ContainerViewKS_m395A (D : BC.DeclCtx) (Δ : TyVarCtx) (G : BC.LftCtx)
    (P : Lifetime → Lifetime → Prop) (root : Value) : Prop :=
  ∀ (Q₀ : PathElems) (e : PathElem) (R : PathElems) (y c : Value) (ℓ : LoanId) (α₀ a : Lifetime)
    (τ_p_0 τ_p : BC.Ty) (w : Value),
    root.VisibleAlong Q₀ → Read root Q₀ y → y.IsContentContainer → y.childAt e = some c →
    Read c R (.mutBorrow ℓ α₀ (some a) τ_p_0 τ_p w) → P α₀ a →
    HasType D Δ (G.killOpt (some a)) ∅ w τ_p

/-- Fewer subjects and a weaker typing context keep the container facts. -/
theorem Value.ContainerViewKS_m395A.mono {D : BC.DeclCtx} {Δ : TyVarCtx} {G G' : BC.LftCtx}
    {P P' : Lifetime → Lifetime → Prop} {root : Value} (h : root.ContainerViewKS_m395A D Δ G P)
    (hP : ∀ α₀ a, P' α₀ a → P α₀ a) (hle : BC.Ctx.Le G G') :
    root.ContainerViewKS_m395A D Δ G' P' :=
  fun Q₀ e R y c ℓ α₀ a τ_p_0 τ_p w hv hy hct hyc hr hP' =>
    HasType.mono (hle.kill (some a)) (h Q₀ e R y c ℓ α₀ a τ_p_0 τ_p w hv hy hct hyc hr (hP α₀ a hP'))

/-- **The container facts across a change of the stored types** outside the typed containers
    (`Value.eraseTypes`; the proof of `Value.FreshCovered.of_eraseTypes`). -/
theorem Value.ContainerViewKS_m395A.of_eraseTypes {D : BC.DeclCtx} {Δ : TyVarCtx}
    {G : BC.LftCtx} {P : Lifetime → Lifetime → Prop} {r r' : Value}
    (h : r.ContainerViewKS_m395A D Δ G P) (he : r.eraseTypes = r'.eraseTypes) :
    r'.ContainerViewKS_m395A D Δ G P := by
  let Rel : Value → Value → Prop := fun v v' => v.eraseTypes = v'.eraseTypes
  have hchild : ∀ {v v' : Value} {e : PathElem} {c' : Value}, Rel v v' →
      v'.childAt e = some c' → ∃ c, v.childAt e = some c ∧ Rel c c' :=
    fun hr hc => Value.eraseTypes_childAt hr hc
  have hvc : ∀ {v v' : Value} {e : PathElem} {c' : Value}, Rel v v' →
      v'.visibleChildAt e = some c' → ∃ c, v.visibleChildAt e = some c := by
    intro v v' e c' hr hc'
    have hs : (v.visibleChildAt e).isSome := by
      rw [← Value.eraseTypes_visibleChildAt_isSome, hr, Value.eraseTypes_visibleChildAt_isSome,
        hc']
      rfl
    exact Option.isSome_iff_exists.mp hs
  intro Q₀ e R y' c' ℓ α₀ a τ_p_0 τ_p w hvis hy' hct' hyc' hr hP
  obtain ⟨y, hy, hyy⟩ := Value.rel_read_back hchild he hy'
  have hct : y.IsContentContainer := by
    rw [← Value.isContentContainer_eraseTypes, hyy, Value.isContentContainer_eraseTypes]
    exact hct'
  have hyc : y.childAt e = some c' := by
    rw [← Value.childAt_eraseTypes_container hct, hyy, Value.childAt_eraseTypes_container hct',
      hyc']
  exact h Q₀ e R y c' ℓ α₀ a τ_p_0 τ_p w (Value.rel_visibleAlong_back hchild hvc he hvis) hy hct
    hyc hr hP

/-- **The container facts across `Value.strictView`** (the proof of
    `Value.FreshCovered.strictView`, first half). -/
theorem Value.ContainerViewKS_m395A.strictView {D : BC.DeclCtx} {Δ : TyVarCtx} {G : BC.LftCtx}
    {P : Lifetime → Lifetime → Prop} {r : Value} (h : r.ContainerViewKS_m395A D Δ G P) :
    r.strictView.ContainerViewKS_m395A D Δ G P := by
  intro Q₀' e R' y' c' ℓ α₀ a τ_p_0 τ_p w' hvis' hy' hct' hyc' hr' hP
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
  · exact h Q₀ e R' y c' ℓ α₀ a τ_p_0 τ_p w' (hvisQ hvis') hy hct hyc hr' hP
  · obtain ⟨R, u, hu, hnode, -, -, -⟩ := Value.strictView_backRead R' cy _ hr'
    rcases hnode with rfl | ⟨hu', hns⟩
    · exact h Q₀ e R y cy ℓ α₀ a τ_p_0 τ_p w' (hvisQ hvis') hy hct hyc hu hP
    · cases u with
      | mutBorrow ℓ₀ a₀ a' τ₀ τ w₀ =>
          rw [Value.strictView_mutBorrow rfl] at hu'
          injection hu' with h₁ h₂ h₃ h₄ h₅ h₆
          subst h₁ h₂ h₃ h₄ h₅ h₆
          have hk := h Q₀ e R y cy ℓ α₀ a τ_p_0 τ_p w₀ (hvisQ hvis') hy hct hyc hu hP
          unfold HasType at hk ⊢
          rwa [Value.strictView_toBC]
      | shrLoan vis ℓ₀ a' c₀ =>
          cases vis with
          | false | true =>
              cases a' with
              | none | some => simp_all [Value.Stripped, Value.strictView]
      | bot o τ => cases o with | none | some => simp [Value.strictView] at hu'
      | deadMutBorrow _ _ _ _ _ o | deadShrBorrow _ _ _ o =>
          cases o with | none | some => simp [Value.strictView] at hu'
      | _ => simp [Value.strictView] at hu'

/-- **The container facts beside a visible write** (the argument of
    `Value.FreshCovered.write_beside`): writing at a path `P` visible in `u_c` leaves, for a typed
    container at a visible path of the result and a child below it off `P`, the container facts
    of `u_c`. -/
theorem Value.ContainerViewKS_m395A.write_beside {D : BC.DeclCtx} {Δ : TyVarCtx}
    {G : BC.LftCtx} {P : Lifetime → Lifetime → Prop} {u_c v u' : Value} {Pw : PathElems}
    (h : u_c.ContainerViewKS_m395A D Δ G P) (hvisP : u_c.VisibleAlong Pw)
    (hw : Write u_c Pw v u') {Q₀ R : PathElems} {e : PathElem} {y d : Value}
    (hQ : u'.VisibleAlong Q₀) (hy : Read u' Q₀ y) (hct : y.IsContentContainer)
    (hyd : y.childAt e = some d) (hn : ¬ Pw <+: Q₀ ++ e :: R) :
    ∀ ℓ α₀ a τ_p_0 τ_p w, Read d R (.mutBorrow ℓ α₀ (some a) τ_p_0 τ_p w) → P α₀ a →
      HasType D Δ (G.killOpt (some a)) ∅ w τ_p := by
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
  exact fun ℓ α₀ a τ_p_0 τ_p w hr hP => h Q₀ e R y₀ d ℓ α₀ a τ_p_0 τ_p w hQ₀ hy₀ hct₀ hyd₀ hr hP

end BorrowCheck.LLBCA

namespace BorrowCheck.LLBCA.Call

/-- **The outer-view kill-steps at a named binding of the frames below** (round m395A, the twin of
    `Env.CallerKillSteps.containerKillSteps`): a borrow below a typed container at a visible path
    of a binding outside the current frame is not at a visible path. -/
theorem Env.CallerKillStepsV.containerViewKS_m395A {D : BC.DeclCtx} {Δ : TyVarCtx}
    {P : Lifetime → Lifetime → Prop} {Θ : BC.LftCtx} {Ω : Env}
    (h : Env.CallerKillStepsV D Δ P Θ Ω) {x : String} {root : Value}
    (hmem : (BC.Binder.named x, root) ∈ Ω.outFrames.bindings) :
    root.ContainerViewKS_m395A D Δ Θ P := by
  intro Q₀ e R y c ℓ α₀ a τ_p_0 τ_p w hvis hy hct hyc hr hP
  obtain ⟨i, hi, hget⟩ := Env.exists_pos_of_mem_outFrames hmem
  have hlook : Ω.lookup i = some root := by simp [Env.lookup, hget]
  have hread : EnvRead Ω ⟨i, Q₀ ++ e :: R⟩ (.mutBorrow ℓ α₀ (some a) τ_p_0 τ_p w) :=
    .base hlook (hy.append (Read.cons_iff.mpr ⟨c, hyc, hr⟩))
  have hnv : ¬ Ω.VisiblePath ⟨i, Q₀ ++ e :: R⟩ := by
    rintro ⟨x', v, hget', hvis'⟩
    rw [hget] at hget'
    cases hget'
    obtain ⟨c', hc'⟩ := Value.VisibleAlong.visibleChildAt_of_read' hvis' hy
    rw [hct.visibleChildAt] at hc'
    cases hc'
  exact h _ ℓ α₀ a τ_p_0 τ_p w hread hnv hi hP

/-- Proof-only (round m395A): **the view kill-steps carried at a named binding `u` of the caller's
    frame after a call made in `Γ` from `Ω`**: for every set `F` of the caller's live, non-frozen
    lifetimes fresh at the call (`Env.FreshAtCall_m304A`) from which no anchor pair of `Ω` starts,
    every mutable borrow of `u` below a typed container at a visible path whose view is in `F`, or
    is hidden while its initial lifetime is reached from `F`, has its kill-step at its view in the
    caller's context after the call. -/
def CallerViewKS_m395A (D : BC.DeclCtx) (Δ : TyVarCtx) (Γ : BC.LftCtx) (Ω : Env)
    (Γ' : BC.LftCtx) (Ω' : Env) (u : Value) : Prop :=
  ∀ F : Finset Lifetime, F ⊆ Γ.live → Disjoint F Γ.frozen →
    (∀ a ∈ F, Env.FreshAtCall_m304A a Ω) → (∀ p ∈ Ω.anchors, p.1 ∉ F) →
    u.ContainerViewKS_m395A D Δ (Env.hctx Γ' Ω')
      (fun _ a => a ∈ F ∨ a ∈ Ω'.reach F)

end BorrowCheck.LLBCA.Call

end
