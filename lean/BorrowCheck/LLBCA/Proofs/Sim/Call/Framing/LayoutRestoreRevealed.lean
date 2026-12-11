module

public import BorrowCheck.LLBCA.Proofs.Sim.Call.Framing.LayoutRestoreValue
public import BorrowCheck.LLBCA.Proofs.Sim.Environment.OuterRevealedTransport

/-!
# `outer_revealed_covered` across the restore of a caller's layout

`Value.restoreLayout` rewrites a binding `v` of the caller's frame into a value `w` with the
erasure of `v` (`Value.relayout`, `Value.relayout_strict`): `w` differs from `v` in its stored BC
types only, and only outside the typed containers, whose contents it keeps. This keeps
`outer_revealed_covered` of the binding: the erasure keeps every node and the contents of the
typed containers. The transport across `Value.strictView` (which removes the hidden empty shared
wrappers, which BC does not see) is kept for other users. Proof-only.
-/

@[expose] public section

namespace BorrowCheck.LLBCA

/-- `outer_revealed_covered` at one root: below a typed container at a visible path of `root`, a
    node other than a mutable borrow, along a path crossing no forgettability source, with a hard
    initial lifetime neither frozen nor in `X`, has a forgettable ancestor-or-self below the
    container, forgettable in `Ξ` (`Env.OuterRevealedCovered`, for `X` the hidden lifetimes and `Ξ`
    the context `Env.hctx Γ Ω`). -/
def Value.RevealedCovered (D : BC.DeclCtx) (Δ : TyVarCtx) (Γ Ξ : BC.LftCtx) (X : List Lifetime)
    (root : Value) : Prop :=
  ∀ (Q₀ : PathElems) (e : PathElem) (R : PathElems) (y c u : Value),
    root.VisibleAlong Q₀ → Read root Q₀ y → y.IsContentContainer → y.childAt e = some c →
    Read c R u → root.ForgetFreeAlong (Q₀ ++ e :: R) →
    (∀ ℓ α₀ α τ_p_0 τ_p w, u ≠ .mutBorrow ℓ α₀ α τ_p_0 τ_p w) →
    (∃ a ∈ u.hardInitLfts, a ∉ Γ.frozen ∧ a ∉ X) →
    ∃ R₁ R₂ w, R = R₁ ++ R₂ ∧ Read c R₁ w ∧
      ∃ Α inside, BC.Forgettable D Δ.toBC Ξ Α inside w.toBC

/-- `outer_revealed_covered` is `Value.RevealedCovered` at every named outer root. -/
theorem Env.OuterRevealedCovered.revealedCovered {D : BC.DeclCtx} {Δ : TyVarCtx}
    {Γ : BC.LftCtx} {Ω : Env} (h : Env.OuterRevealedCovered D Δ Γ Ω) {x : String} {root : Value}
    (hmem : (BC.Binder.named x, root) ∈ Ω.outFrames.bindings) :
    root.RevealedCovered D Δ Γ (Env.hctx Γ Ω) Ω.hidden :=
  fun Q₀ e R y c u => h x root Q₀ e R y c u hmem

theorem Env.OuterRevealedCovered.of_revealedCovered {D : BC.DeclCtx} {Δ : TyVarCtx}
    {Γ : BC.LftCtx} {Ω : Env}
    (h : ∀ x root, (BC.Binder.named x, root) ∈ Ω.outFrames.bindings →
      root.RevealedCovered D Δ Γ (Env.hctx Γ Ω) Ω.hidden) :
    Env.OuterRevealedCovered D Δ Γ Ω :=
  fun x root Q₀ e R y c u hmem => h x root hmem Q₀ e R y c u

/-! ### The erasure -/

theorem Value.eraseTypes_visibleChildAt_isSome (v : Value) (e : PathElem) :
    (v.eraseTypes.visibleChildAt e).isSome = (v.visibleChildAt e).isSome := by
  cases v with
  | adt T n cons => cases cons with | false | true => cases e with | deref | loan | cycle | bot | var | field | ifThenElse => simp [Value.eraseTypes, Value.visibleChildAt,
      Values.eraseTypes_eq_map]
  | resLoan res => cases res with | false | true => cases e with | deref | loan | cycle | bot | var | field | ifThenElse => simp [Value.eraseTypes, Value.visibleChildAt]
  | tuple => cases e with | deref | loan | cycle | bot | var | field | ifThenElse => simp [Value.eraseTypes, Value.visibleChildAt, Values.eraseTypes_eq_map]
  | variants T n τs vs V =>
      cases e with
      | field i =>
          by_cases hn : n < V.length
          · simp [Value.eraseTypes, Value.visibleChildAt, Values.eraseTypes_eq_map, hn]
          · simp [Value.eraseTypes, Value.visibleChildAt, Values.eraseTypes_eq_map, hn]
      | deref | loan | cycle | bot | var | ifThenElse =>
          simp [Value.eraseTypes, Value.visibleChildAt, Values.eraseTypes_eq_map]
  | bot o => cases o with | none | some => cases e with | deref | loan | cycle | bot | var | field | ifThenElse => simp [Value.eraseTypes, Value.visibleChildAt]
  | deadMutBorrow _ _ _ _ _ o | deadShrBorrow _ _ _ o =>
      cases o with
      | none | some =>
          cases e with | deref | loan | cycle | bot | var | field | ifThenElse => simp [Value.eraseTypes, Value.visibleChildAt]
  | lit | var | mutLoan | mutBorrow | cyclicMutLoan | cyclicMutBorrow | pinnedMutBorrow
    | virtualMutLoan | fakeMutLoan | shrLoan | shrBorrow | resBorrow | activatedResBorrow
    | cyclicResBorrow | activatedResLoan | cyclicResLoan | box | fnPtr | ifThenElse => cases e with | deref | loan | cycle | bot | var | field | ifThenElse => simp [Value.eraseTypes, Value.visibleChildAt]

theorem Value.eraseTypes_forgetSourceAt_none (v : Value) (e : PathElem) :
    v.eraseTypes.forgetSourceAt e = none ↔ v.forgetSourceAt e = none := by
  cases v with
  | adt T n cons => cases cons with | false | true => cases e with | deref | loan | cycle | bot | var | field | ifThenElse => simp [Value.eraseTypes, Value.forgetSourceAt]
  | resLoan res => cases res with | false | true => cases e with | deref | loan | cycle | bot | var | field | ifThenElse => simp [Value.eraseTypes, Value.forgetSourceAt]
  | bot o => cases o with | none | some => cases e with | deref | loan | cycle | bot | var | field | ifThenElse => simp [Value.eraseTypes, Value.forgetSourceAt]
  | deadMutBorrow _ _ _ _ _ o | deadShrBorrow _ _ _ o =>
      cases o with
      | none | some =>
          cases e with | deref | loan | cycle | bot | var | field | ifThenElse => simp [Value.eraseTypes, Value.forgetSourceAt]
  | lit | var | tuple | mutLoan | mutBorrow | cyclicMutLoan | cyclicMutBorrow | pinnedMutBorrow
    | virtualMutLoan | fakeMutLoan | shrLoan | shrBorrow | resBorrow | activatedResBorrow
    | cyclicResBorrow | activatedResLoan | cyclicResLoan | box | fnPtr | ifThenElse | variants =>
      cases e with
      | deref | loan | cycle | bot | var | field | ifThenElse =>
          simp [Value.eraseTypes, Value.forgetSourceAt]

theorem Value.eraseTypes_hardInitLfts (v : Value) : v.eraseTypes.hardInitLfts = v.hardInitLfts := by
  cases v with
  | adt T n cons => cases cons with | false | true => simp [Value.eraseTypes, Value.hardInitLfts]
  | bot o => cases o with | none | some => simp [Value.eraseTypes, Value.hardInitLfts]
  | deadMutBorrow _ _ _ _ _ o | deadShrBorrow _ _ _ o =>
      cases o with
      | none | some =>
          simp [Value.eraseTypes, Value.hardInitLfts]
  | lit | var | tuple | mutLoan | mutBorrow | cyclicMutLoan | cyclicMutBorrow | pinnedMutBorrow
    | virtualMutLoan | fakeMutLoan | shrLoan | shrBorrow | resBorrow | activatedResBorrow
    | cyclicResBorrow | resLoan | activatedResLoan | cyclicResLoan | box | fnPtr | ifThenElse
    | variants => simp [Value.eraseTypes, Value.hardInitLfts]

/-- Values with the same erasure have related children. -/
theorem Value.eraseTypes_childAt {v v' : Value} (h : v.eraseTypes = v'.eraseTypes)
    {e : PathElem} {c' : Value} (hc' : v'.childAt e = some c') :
    ∃ c, v.childAt e = some c ∧ c.eraseTypes = c'.eraseTypes := by
  by_cases hvar : ∃ n x, v' = .var n x
  · obtain ⟨n, x, rfl⟩ := hvar
    have hv : v = .var n x := Value.eraseTypes_eq_var (by simpa [Value.eraseTypes] using h)
    subst hv
    exact ⟨c', hc', rfl⟩
  simp only [not_exists] at hvar
  have hvar₀ : ∀ n x, v ≠ .var n x := by
    rintro n x rfl
    exact hvar n x (Value.eraseTypes_eq_var (by simpa [Value.eraseTypes] using h.symm))
  by_cases hct : v'.IsContentContainer
  · have hct₀ : v.IsContentContainer := by
      rw [← Value.isContentContainer_eraseTypes, h, Value.isContentContainer_eraseTypes]
      exact hct
    refine ⟨c', ?_, rfl⟩
    rw [← Value.childAt_eraseTypes_container hct₀, h, Value.childAt_eraseTypes_container hct, hc']
  · have hct₀ : ¬ v.IsContentContainer := by
      rw [← Value.isContentContainer_eraseTypes, h, Value.isContentContainer_eraseTypes]
      exact hct
    have hcv : v.eraseTypes.childAt e = some c'.eraseTypes := by
      rw [h, Value.childAt_eraseTypes hvar hct, hc']
      rfl
    rw [Value.childAt_eraseTypes hvar₀ hct₀] at hcv
    obtain ⟨c, hc, hce⟩ := Option.map_eq_some_iff.mp hcv
    exact ⟨c, hc, hce⟩

/-- **`Value.RevealedCovered` across a change of the stored types** outside the typed
    containers (`Value.eraseTypes`). -/
theorem Value.RevealedCovered.of_eraseTypes {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : BC.LftCtx}
    {Ξ : BC.LftCtx} {X : List Lifetime} {r r' : Value} (h : r.RevealedCovered D Δ Γ Ξ X)
    (he : r.eraseTypes = r'.eraseTypes) : r'.RevealedCovered D Δ Γ Ξ X := by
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
  intro Q₀ e R y' c' u' hvis hy' hct' hyc' hu' hfree' hmb' ⟨a, ha, hfz, hh⟩
  obtain ⟨y, hy, hyy⟩ := Value.rel_read_back hchild he hy'
  have hct : y.IsContentContainer := by
    rw [← Value.isContentContainer_eraseTypes, hyy, Value.isContentContainer_eraseTypes]
    exact hct'
  have hyc : y.childAt e = some c' := by
    rw [← Value.childAt_eraseTypes_container hct, hyy, Value.childAt_eraseTypes_container hct',
      hyc']
  have hfree := Value.rel_forgetFreeAlong_back hchild' hfs he hfree'
  exact h Q₀ e R y c' u' (Value.rel_visibleAlong_back hchild hvc he hvis) hy hct hyc hu' hfree
    hmb' ⟨a, ha, hfz, hh⟩

/-! ### Removing the hidden empty shared wrappers -/

/-- A hidden empty shared wrapper, which `Value.strictView` removes. -/
def Value.Stripped (v : Value) : Prop := ∃ ℓ c, v = .shrLoan false ℓ none c

theorem Value.strictView_unwrap (c : Value) :
    ∃ k c₀, Read c (List.replicate k .loan) c₀ ∧ c₀.strictView = c.strictView ∧
      ¬ c₀.Stripped ∧ c.VisibleAlong (List.replicate k .loan) ∧
      c.ForgetFreeAlong (List.replicate k .loan) ∧
      ∀ j w, j ≤ k → Read c (List.replicate j .loan) w → w.toBC = c.toBC := by
  induction hsize : sizeOf c using Nat.strong_induction_on generalizing c with
  | h n ih =>
      by_cases hs : c.Stripped
      · obtain ⟨ℓ, d, rfl⟩ := hs
        obtain ⟨k, c₀, hr, hsv, hns, hvis, hff, htoBC⟩ :=
          ih (sizeOf d) (by simp at hsize; omega) d rfl
        refine ⟨k + 1, c₀, ?_, by simpa [Value.strictView] using hsv, hns, ?_, ?_, ?_⟩
        · rw [List.replicate_succ]
          exact Read.cons_iff.mpr ⟨d, rfl, hr⟩
        · rw [List.replicate_succ]
          exact Value.visibleAlong_cons.mpr ⟨d, rfl, hvis⟩
        · rw [List.replicate_succ]
          refine ⟨rfl, fun x hx => ?_⟩
          simp only [Value.childAt, Option.some.injEq] at hx
          subst hx
          exact hff
        · intro j w hj hw
          cases j with
          | zero =>
              obtain rfl : w = _ := Read.det hw (.base rfl rfl)
              rfl
          | succ j =>
              rw [List.replicate_succ] at hw
              obtain ⟨x, hx, hxw⟩ := Read.cons_iff.mp hw
              simp only [Value.childAt, Option.some.injEq] at hx
              subst hx
              rw [htoBC j w (by omega) hxw]
              simp [Value.toBC]
      · refine ⟨0, c, .base rfl rfl, rfl, hs, Value.visibleAlong_nil c, trivial, ?_⟩
        intro j w hj hw
        obtain rfl : j = 0 := by omega
        obtain rfl : w = c := Read.det hw (.base rfl rfl)
        rfl

theorem Value.strictView_hardInitLfts {v : Value} (hv : ¬ v.Stripped) :
    v.strictView.hardInitLfts = v.hardInitLfts := by
  cases v with
  | shrLoan vis ℓ α c => cases vis with | false | true => cases α with | none | some => simp_all [Value.Stripped, Value.strictView,
      Value.hardInitLfts]
  | bot o => cases o with | none | some => simp [Value.strictView, Value.hardInitLfts]
  | deadMutBorrow _ _ _ _ _ o | deadShrBorrow _ _ _ o =>
      cases o with
      | none | some =>
          simp [Value.strictView, Value.hardInitLfts]
  | lit | var | tuple | mutLoan | mutBorrow | cyclicMutLoan | cyclicMutBorrow | pinnedMutBorrow
    | virtualMutLoan | fakeMutLoan | shrBorrow | resBorrow | activatedResBorrow | cyclicResBorrow
    | resLoan | activatedResLoan | cyclicResLoan | box | adt | fnPtr | ifThenElse | variants =>
      simp [Value.strictView, Value.hardInitLfts]

theorem Value.strictView_isContentContainer {v : Value} (hv : ¬ v.Stripped) :
    v.strictView.IsContentContainer ↔ v.IsContentContainer := by
  cases v with
  | shrLoan vis ℓ α c => cases vis with | false | true => cases α with | none | some => simp_all [Value.Stripped, Value.strictView,
      Value.IsContentContainer]
  | adt T n cons => cases cons with | false | true => simp [Value.strictView, Value.IsContentContainer]
  | bot o => cases o with | none | some => simp [Value.strictView, Value.IsContentContainer]
  | deadMutBorrow _ _ _ _ _ o | deadShrBorrow _ _ _ o =>
      cases o with
      | none | some =>
          simp [Value.strictView, Value.IsContentContainer]
  | lit | var | tuple | mutLoan | mutBorrow | cyclicMutLoan | cyclicMutBorrow | pinnedMutBorrow
    | virtualMutLoan | fakeMutLoan | shrBorrow | resBorrow | activatedResBorrow | cyclicResBorrow
    | resLoan | activatedResLoan | cyclicResLoan | box | fnPtr | ifThenElse | variants =>
      simp [Value.strictView, Value.IsContentContainer]

theorem Value.strictView_forgetSourceAt {v : Value} (hv : ¬ v.Stripped) {e : PathElem}
    (h : v.strictView.forgetSourceAt e = none) : v.forgetSourceAt e = none := by
  cases v with
  | shrLoan vis ℓ α c => cases vis with | false | true => cases α with | none | some => cases e with | deref | loan | cycle | bot | var | field | ifThenElse => simp_all [Value.Stripped,
      Value.strictView, Value.forgetSourceAt]
  | resLoan res => cases res with | false | true => cases e with | deref | loan | cycle | bot | var | field | ifThenElse => simp_all [Value.strictView, Value.forgetSourceAt]
  | bot o => cases o with | none | some => cases e with | deref | loan | cycle | bot | var | field | ifThenElse => simp_all [Value.strictView, Value.forgetSourceAt]
  | deadMutBorrow _ _ _ _ _ o | deadShrBorrow _ _ _ o =>
      cases o with
      | none | some =>
          cases e with | deref | loan | cycle | bot | var | field | ifThenElse => simp_all [Value.strictView, Value.forgetSourceAt]
  | lit | var | tuple | mutLoan | mutBorrow | cyclicMutLoan | cyclicMutBorrow | pinnedMutBorrow
    | virtualMutLoan | fakeMutLoan | shrBorrow | resBorrow | activatedResBorrow | cyclicResBorrow
    | activatedResLoan | cyclicResLoan | box | adt | fnPtr | ifThenElse | variants =>
      cases e with
      | deref | loan | cycle | bot | var | field | ifThenElse =>
          simp_all [Value.strictView, Value.forgetSourceAt]

theorem Value.strictView_visibleChildAt {v d' : Value} (hv : ¬ v.Stripped) {e : PathElem}
    (h : v.strictView.visibleChildAt e = some d') : ∃ d, v.visibleChildAt e = some d := by
  cases v with
  | shrLoan vis ℓ α c => cases vis with | false | true => cases α with | none | some => cases e with | deref | loan | cycle | bot | var | field | ifThenElse => simp_all [Value.Stripped,
      Value.strictView, Value.visibleChildAt]
  | resLoan res => cases res with | false | true => cases e with | deref | loan | cycle | bot | var | field | ifThenElse => simp_all [Value.strictView, Value.visibleChildAt]
  | adt T n cons =>
      cases cons with
      | false =>
          cases e with
          | deref | loan | cycle | bot | var | field | ifThenElse =>
              simp_all [Value.strictView, Value.visibleChildAt, Values.strictView_eq_map]
      | true =>
          cases e with
          | field =>
              simp_all [Value.strictView, Value.visibleChildAt, Values.strictView_eq_map]
              obtain ⟨a, ha, -⟩ := h
              exact ⟨a, ha⟩
          | deref | loan | cycle | bot | var | ifThenElse =>
              simp_all [Value.strictView, Value.visibleChildAt, Values.strictView_eq_map]
  | tuple =>
      cases e with
      | field =>
          simp_all [Value.strictView, Value.visibleChildAt, Values.strictView_eq_map]
          obtain ⟨a, ha, -⟩ := h
          exact ⟨a, ha⟩
      | deref | loan | cycle | bot | var | ifThenElse =>
          simp_all [Value.strictView, Value.visibleChildAt, Values.strictView_eq_map]
  | variants T n τs vs V =>
      cases e with
      | field i =>
          by_cases hn : n < V.length
          · simp only [Value.strictView, Value.visibleChildAt, Values.strictView_eq_map, hn,
              if_true, List.getElem?_map, Option.map_eq_some_iff] at h
            obtain ⟨a, ha, -⟩ := h
            exact ⟨a, by simp [Value.visibleChildAt, hn, ha]⟩
          · simp [Value.strictView, Value.visibleChildAt, Values.strictView_eq_map, hn] at h
      | deref | loan | cycle | bot | var | ifThenElse =>
          simp_all [Value.strictView, Value.visibleChildAt, Values.strictView_eq_map]
  | bot o => cases o with | none | some => cases e with | deref | loan | cycle | bot | var | field | ifThenElse => simp_all [Value.strictView, Value.visibleChildAt]
  | deadMutBorrow _ _ _ _ _ o | deadShrBorrow _ _ _ o =>
      cases o with
      | none | some =>
          cases e with | deref | loan | cycle | bot | var | field | ifThenElse => simp_all [Value.strictView, Value.visibleChildAt]
  | lit | var | mutLoan | mutBorrow | cyclicMutLoan | cyclicMutBorrow | pinnedMutBorrow
    | virtualMutLoan | fakeMutLoan | shrBorrow | resBorrow | activatedResBorrow | cyclicResBorrow
    | activatedResLoan | cyclicResLoan | box | fnPtr | ifThenElse => cases e with | deref | loan | cycle | bot | var | field | ifThenElse => simp_all [Value.strictView, Value.visibleChildAt]

theorem Value.strictView_mutBorrow {u : Value} {ℓ : LoanId} {α₀ : Lifetime}
    {α : Option Lifetime} {τ_p_0 τ_p : BC.Ty} {w : Value}
    (h : u = .mutBorrow ℓ α₀ α τ_p_0 τ_p w) : u.strictView = .mutBorrow ℓ α₀ α τ_p_0 τ_p w.strictView := by
  subst h
  rfl

/-- Reading `replicate k .loan ++ e :: S` splits at the end of the wrappers. -/
private theorem Read.replicate_cons {c c₀ w : Value} {k : Nat} {e : PathElem} {S : PathElems}
    (h₀ : Read c (List.replicate k .loan) c₀) (h : Read c (List.replicate k .loan ++ e :: S) w) :
    ∃ d, c₀.childAt e = some d ∧ Read d S w := by
  obtain ⟨x, hx, hxw⟩ := h.split
  obtain rfl : x = c₀ := Read.det hx h₀
  exact Read.cons_iff.mp hxw

/-- A prefix of the wrappers is itself a run of wrappers. -/
private theorem prefix_replicate {R₁ a' : PathElems} {k : Nat}
    (h : List.replicate k PathElem.loan = R₁ ++ a') :
    ∃ j, j ≤ k ∧ R₁ = List.replicate j .loan := by
  have h' := h.symm
  rw [List.append_eq_replicate_iff] at h'
  exact ⟨R₁.length, by omega, h'.2.1⟩

/-- **Back through `Value.strictView`**: a node read in `c.strictView` is, or is the strict view
    of, a node other than a hidden empty shared wrapper read in `c`; the visibility and the absence
    of forgettability sources of the path go back, and every ancestor-or-self of the source node
    has an image, at a prefix of the target path, with the same BC view. -/
theorem Value.strictView_backRead :
    ∀ (R' : PathElems) (c u' : Value), Read c.strictView R' u' →
      ∃ R u, Read c R u ∧ (u' = u ∨ (u' = u.strictView ∧ ¬ u.Stripped)) ∧
        (c.strictView.VisibleAlong R' → c.VisibleAlong R) ∧
        (c.strictView.ForgetFreeAlong R' → c.ForgetFreeAlong R) ∧
        ∀ R₁ R₂ w, R = R₁ ++ R₂ → Read c R₁ w →
          ∃ R₁' R₂' w', R' = R₁' ++ R₂' ∧ Read c.strictView R₁' w' ∧ w'.toBC = w.toBC
  | [], c, u', hu' => by
      obtain rfl : u' = c.strictView := Read.det hu' (.base rfl rfl)
      obtain ⟨k, c₀, hr, hsv, hns, hvis, hff, htoBC⟩ := Value.strictView_unwrap c
      refine ⟨_, c₀, hr, .inr ⟨hsv.symm, hns⟩, fun _ => hvis, fun _ => hff, ?_⟩
      intro R₁ R₂ w hR hw
      obtain ⟨j, hj, rfl⟩ := prefix_replicate hR
      exact ⟨[], [], c.strictView, rfl, .base rfl rfl, by
        rw [Value.strictView_toBC, htoBC j w hj hw]⟩
  | e :: R'', c, u', hu' => by
      obtain ⟨k, c₀, hr, hsv, hns, hvis, hff, htoBC⟩ := Value.strictView_unwrap c
      rw [← hsv] at hu'
      obtain ⟨d', hd', hd'u⟩ := Read.cons_iff.mp hu'
      rcases Value.childAt_strictView hd' with ⟨d, hd, hdd⟩ | ⟨ℓ, x, hx, -⟩
      swap
      · exact absurd ⟨ℓ, x, hx⟩ hns
      -- the prefix covers at or above `c₀`
      have hcovTop : ∀ R₁ w, (∃ j, j ≤ k ∧ R₁ = List.replicate j .loan) → Read c R₁ w →
          ∃ R₁' R₂' w', e :: R'' = R₁' ++ R₂' ∧ Read c.strictView R₁' w' ∧ w'.toBC = w.toBC := by
        rintro R₁ w ⟨j, hj, rfl⟩ hw
        exact ⟨[], e :: R'', c.strictView, rfl, .base rfl rfl, by
          rw [Value.strictView_toBC, htoBC j w hj hw]⟩
      have hvisd : ∀ {x : Value}, c.strictView.VisibleAlong (e :: R'') →
          c₀.strictView.childAt e = some x → x.VisibleAlong R'' ∧ c₀.visibleChildAt e = some d := by
        intro x hv hx
        rw [← hsv] at hv
        obtain ⟨y, hy, hyv⟩ := Value.visibleAlong_cons.mp hv
        obtain rfl : y = x :=
          Option.some.inj ((Value.childAt_of_visibleChildAt hy).symm.trans hx)
        obtain ⟨z, hz⟩ := Value.strictView_visibleChildAt hns hy
        obtain rfl : z = d := Option.some.inj ((Value.childAt_of_visibleChildAt hz).symm.trans hd)
        exact ⟨hyv, hz⟩
      have hffd : ∀ {x : Value}, c.strictView.ForgetFreeAlong (e :: R'') →
          c₀.strictView.childAt e = some x → x.ForgetFreeAlong R'' ∧ c₀.forgetSourceAt e = none := by
        intro x hf hx
        rw [← hsv] at hf
        exact ⟨hf.2 x hx, Value.strictView_forgetSourceAt hns hf.1⟩
      have hffc : ∀ (S : PathElems), d.ForgetFreeAlong S → c₀.forgetSourceAt e = none →
          c.ForgetFreeAlong (List.replicate k .loan ++ e :: S) := by
        intro S hS hfs
        refine hff.append fun w hw => ?_
        obtain rfl : w = c₀ := Read.det hw hr
        refine ⟨hfs, fun x hx => ?_⟩
        obtain rfl : x = d := Option.some.inj (hx.symm.trans hd)
        exact hS
      have hvisc : ∀ (S : PathElems), d.VisibleAlong S → c₀.visibleChildAt e = some d →
          c.VisibleAlong (List.replicate k .loan ++ e :: S) :=
        fun S hS hv => hvis.append hr (Value.visibleAlong_cons.mpr ⟨d, hv, hS⟩)
      rcases hdd with rfl | rfl
      · obtain ⟨R_d, u, hRd, hnode, hvis_d, hff_d, hcov_d⟩ := Value.strictView_backRead R'' d u' hd'u
        refine ⟨List.replicate k .loan ++ e :: R_d, u,
          hr.append (Read.cons_iff.mpr ⟨d, hd, hRd⟩), hnode,
          fun hv => ?_, fun hf => ?_, ?_⟩
        · obtain ⟨h₁, h₂⟩ := hvisd hv hd'
          exact hvisc R_d (hvis_d h₁) h₂
        · obtain ⟨h₁, h₂⟩ := hffd hf hd'
          exact hffc R_d (hff_d h₁) h₂
        · intro R₁ R₂ w hR hw
          rcases List.append_eq_append_iff.mp hR with ⟨a', hR₁, hc'⟩ | ⟨c', hRa, -⟩
          swap
          · exact hcovTop R₁ w (prefix_replicate hRa) hw
          · cases a' with
            | nil => exact hcovTop R₁ w ⟨k, le_rfl, by simpa using hR₁⟩ hw
            | cons e₁ c'' =>
                simp only [List.cons_append, List.cons.injEq] at hc'
                obtain ⟨rfl, hR₂⟩ := hc'
                subst hR₁
                obtain ⟨x, hx, hxw⟩ := Read.replicate_cons hr hw
                obtain rfl : x = d := Option.some.inj (hx.symm.trans hd)
                obtain ⟨R₁', R₂', w', hR'', hw', hww⟩ := hcov_d c'' R₂ w hR₂ hxw
                refine ⟨e :: R₁', R₂', w', by rw [hR'']; rfl, ?_, hww⟩
                rw [← hsv]
                exact Read.cons_iff.mpr ⟨_, hd', hw'⟩
      · refine ⟨List.replicate k .loan ++ e :: R'', u',
          hr.append (Read.cons_iff.mpr ⟨d', hd, hd'u⟩), .inl rfl, fun hv => ?_, fun hf => ?_, ?_⟩
        · obtain ⟨h₁, h₂⟩ := hvisd hv hd'
          exact hvisc R'' h₁ h₂
        · obtain ⟨h₁, h₂⟩ := hffd hf hd'
          exact hffc R'' h₁ h₂
        · intro R₁ R₂ w hR hw
          rcases List.append_eq_append_iff.mp hR with ⟨a', hR₁, hc'⟩ | ⟨c', hRa, -⟩
          swap
          · exact hcovTop R₁ w (prefix_replicate hRa) hw
          · cases a' with
            | nil => exact hcovTop R₁ w ⟨k, le_rfl, by simpa using hR₁⟩ hw
            | cons e₁ c'' =>
                simp only [List.cons_append, List.cons.injEq] at hc'
                obtain ⟨rfl, hR₂⟩ := hc'
                subst hR₁
                obtain ⟨x, hx, hxw⟩ := Read.replicate_cons hr hw
                obtain rfl : x = d' := Option.some.inj (hx.symm.trans hd)
                refine ⟨e :: c'', R₂, w, by rw [hR₂]; rfl, ?_, rfl⟩
                rw [← hsv]
                exact Read.cons_iff.mpr ⟨_, hd', hxw⟩

/-- A node related to `u'` by `Value.strictView` has its hard initial lifetimes and is a mutable
    borrow only if `u'` is. -/
private theorem node_facts {u u' : Value} (h : u' = u ∨ (u' = u.strictView ∧ ¬ u.Stripped))
    (hmb' : ∀ ℓ α₀ α τ_p_0 τ_p w, u' ≠ .mutBorrow ℓ α₀ α τ_p_0 τ_p w) :
    u'.hardInitLfts = u.hardInitLfts ∧ ∀ ℓ α₀ α τ_p_0 τ_p w, u ≠ .mutBorrow ℓ α₀ α τ_p_0 τ_p w := by
  rcases h with rfl | ⟨rfl, hns⟩
  · exact ⟨rfl, hmb'⟩
  · exact ⟨Value.strictView_hardInitLfts hns, fun ℓ α₀ α τ_p_0 τ_p w hu =>
      hmb' _ _ _ _ _ _ (Value.strictView_mutBorrow hu)⟩

/-- **`Value.RevealedCovered` across `Value.strictView`.** -/
theorem Value.RevealedCovered.strictView {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : BC.LftCtx}
    {Ξ : BC.LftCtx} {X : List Lifetime} {r : Value} (h : r.RevealedCovered D Δ Γ Ξ X) :
    r.strictView.RevealedCovered D Δ Γ Ξ X := by
  intro Q₀' e R' y' c' u' hvis' hy' hct' hyc' hu' hfree' hmb' ⟨a, ha, hfz, hh⟩
  obtain ⟨Q₀, y, hy, hnode_y, hvisQ, hffQ, -⟩ := Value.strictView_backRead Q₀' r y' hy'
  have hffQ₀ : r.ForgetFreeAlong Q₀ := hffQ hfree'.of_append
  have hffy' : y'.ForgetFreeAlong (e :: R') := Value.forgetFreeAlong_append_read hfree' hy'
  -- the container and its child in the source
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
  · exact h Q₀ e R' y c' u' (hvisQ hvis') hy hct hyc hu' (hfree R' hffc') hmb' ⟨a, ha, hfz, hh⟩
  · obtain ⟨R, u, hu, hnode, -, hff_u, hcov⟩ := Value.strictView_backRead R' cy u' hu'
    obtain ⟨hhard, hmb⟩ := node_facts hnode hmb'
    obtain ⟨R₁, R₂, w, hR, hw, Α, inside, hf⟩ := h Q₀ e R y cy u (hvisQ hvis') hy hct hyc hu
      (hfree R (hff_u hffc')) hmb ⟨a, hhard ▸ ha, hfz, hh⟩
    obtain ⟨R₁', R₂', w', hR', hw', hww⟩ := hcov R₁ R₂ w hR hw
    exact ⟨R₁', R₂', w', hR', hw', Α, inside, hww ▸ hf⟩

end BorrowCheck.LLBCA

end
