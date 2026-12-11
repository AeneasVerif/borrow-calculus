module

public import BorrowCheck.LLBCA.Proofs.Sim.Call.Framing.LayoutRestoreValue
public import BorrowCheck.LLBCA.Proofs.Sim.Reorg.FoldFieldsEraseTypes
public import BorrowCheck.LLBCA.Proofs.Sim.Environment.PinnedTransport
public import BorrowCheck.LLBCA.Proofs.Sim.Environment.OuterAnchStored

/-!
# `outer_anchor` across the layout restoration (round m166A)

At a return, `Env.restoreCallerLayout` rewrites every outer root `v` into `w` or `w.strictView`,
where `w` has the erasure of `v` (`KeptBinding`): the stored types change outside the typed
containers, whose contents are kept. The peeled per-root form of `outer_anchor`
(`Value.AnchStoredP_m155I`) is blind to both: the strict view is the identity on the peeled root
(`Value.peelW_strictView_m155I`, m155I), the peel commutes with the erasure
(`Value.peelW_eraseTypes_m166A`), and the per-root form only reads node kinds, lifetimes and the
contents of anchors, which the erasure keeps (`Value.AnchStored_m151D.of_eraseTypes_m166A`).
So the layout restoration is a per-root step (`Value.AnchStep_m155I.layout_m166A`).
-/

@[expose] public section

namespace BorrowCheck.LLBCA

mutual
/-- **The strict view is the identity on the peeled root** (m155I, `Tests/M155IPeelScratch.lean`). -/
theorem Value.peelW_strictView_m155I :
    ∀ v : Value, v.strictView.peelW_m155I = v.peelW_m155I
  | .lit .. | .fnPtr .. | .resBorrow .. | .cyclicResBorrow .. | .var _ _
  | .mutLoan .. | .pinnedMutBorrow .. | .deadMutBorrow _ _ _ _ _ none | .cyclicMutLoan ..
  | .cyclicMutBorrow .. | .shrBorrow .. | .deadShrBorrow _ _ _ none | .bot none _
  | .cyclicResLoan .. => by
      simp only [Value.strictView]
  | .resLoan _ _ _ _ _ c _ _ _ _ _ | .activatedResLoan _ _ _ _ _ c
  | .activatedResBorrow _ _ _ _ c | .virtualMutLoan _ _ c _ _ | .mutBorrow _ _ _ _ _ c
  | .fakeMutLoan _ c | .shrLoan false _ none c | .shrLoan false _ (some _) c
  | .shrLoan true _ _ c | .box c | .ifThenElse _ _ c _ _
  | .bot (some c) _ | .deadMutBorrow _ _ _ _ _ (some c) | .deadShrBorrow _ _ _ (some c) => by
      simp only [Value.strictView, Value.peelW_m155I, Value.peelW_strictView_m155I c]
  | .tuple vs | .adt _ _ _ _ _ vs _ _ _ | .variants _ _ _ vs _ => by
      simp only [Value.strictView, Value.peelW_m155I, Values.peelW_strictView_m155I vs]

theorem Values.peelW_strictView_m155I :
    ∀ vs : List Value, Values.peelW_m155I (Values.strictView vs) = Values.peelW_m155I vs
  | [] => rfl
  | v :: vs => by
      simp only [Values.strictView, Values.peelW_m155I, Value.peelW_strictView_m155I v,
        Values.peelW_strictView_m155I vs]
end

mutual
/-- **The peel commutes with the erasure of the stored types.** -/
theorem Value.peelW_eraseTypes_m166A :
    ∀ v : Value, v.eraseTypes.peelW_m155I = v.peelW_m155I.eraseTypes
  | .lit .. | .fnPtr .. | .resBorrow .. | .cyclicResBorrow .. | .mutLoan ..
  | .deadMutBorrow _ _ _ _ _ none | .cyclicMutLoan .. | .shrBorrow .. | .deadShrBorrow _ _ _ none
  | .bot none _ | .var _ _ | .pinnedMutBorrow .. | .cyclicMutBorrow .. | .activatedResLoan ..
  | .activatedResBorrow .. => by
      simp only [Value.eraseTypes, Value.peelW_m155I]
  | .resLoan _ _ _ _ _ c _ _ _ _ _ | .virtualMutLoan _ _ c _ _ | .mutBorrow _ _ _ _ _ c
  | .fakeMutLoan _ c | .shrLoan _ _ _ c | .box c | .ifThenElse _ _ c _ _
  | .cyclicResLoan _ _ _ _ _ _ _ c
  | .bot (some c) _ | .deadMutBorrow _ _ _ _ _ (some c) | .deadShrBorrow _ _ _ (some c) => by
      simp only [Value.eraseTypes, Value.peelW_m155I, Value.peelW_eraseTypes_m166A c]
  | .tuple vs | .variants _ _ _ vs _ => by
      simp only [Value.eraseTypes, Value.peelW_m155I, Values.peelW_eraseTypes_m166A vs]
  | .adt _ _ cons _ _ vs _ _ _ => by
      cases cons with
      | false => simp only [Value.eraseTypes, Value.peelW_m155I]
      | true => simp only [Value.eraseTypes, Value.peelW_m155I, Values.peelW_eraseTypes_m166A vs]

theorem Values.peelW_eraseTypes_m166A :
    ∀ vs : List Value,
      Values.peelW_m155I (Values.eraseTypes vs) = Values.eraseTypes (Values.peelW_m155I vs)
  | [] => rfl
  | v :: vs => by
      simp only [Values.eraseTypes, Values.peelW_m155I, Value.peelW_eraseTypes_m166A v,
        Values.peelW_eraseTypes_m166A vs]
end

/-- The visible children of the erasure are the erasures of the visible children. -/
theorem Value.visibleChildAt_eraseTypes_m166A (v : Value) (e : PathElem) :
    v.eraseTypes.visibleChildAt e = (v.visibleChildAt e).map Value.eraseTypes := by
  cases v with
  | adt T n cons =>
      cases cons with
      | false | true =>
          cases e with
          | deref | loan | cycle | bot | var | field | ifThenElse =>
              simp [Value.eraseTypes, Value.visibleChildAt, Values.eraseTypes_eq_map]
  | resLoan res =>
      cases res with
      | false | true =>
          cases e with
          | deref | loan | cycle | bot | var | field | ifThenElse =>
              simp [Value.eraseTypes, Value.visibleChildAt]
  | tuple =>
      cases e with
      | deref | loan | cycle | bot | var | field | ifThenElse =>
          simp [Value.eraseTypes, Value.visibleChildAt, Values.eraseTypes_eq_map]
  | variants T n τs vs V =>
      cases e with
      | field i =>
          by_cases hn : n < V.length
          · simp [Value.eraseTypes, Value.visibleChildAt, Values.eraseTypes_eq_map, hn]
          · simp [Value.eraseTypes, Value.visibleChildAt, hn]
      | deref | loan | cycle | bot | var | ifThenElse =>
          simp [Value.eraseTypes, Value.visibleChildAt]
  | bot o =>
      cases o with
      | none | some =>
          cases e with
          | deref | loan | cycle | bot | var | field | ifThenElse =>
              simp [Value.eraseTypes, Value.visibleChildAt]
  | deadMutBorrow _ _ _ _ _ o | deadShrBorrow _ _ _ o =>
      cases o with
      | none | some =>
          cases e with
          | deref | loan | cycle | bot | var | field | ifThenElse =>
              simp [Value.eraseTypes, Value.visibleChildAt]
  | lit | var | mutLoan | mutBorrow | cyclicMutLoan | cyclicMutBorrow | pinnedMutBorrow
    | virtualMutLoan | fakeMutLoan | shrLoan | shrBorrow | resBorrow | activatedResBorrow
    | cyclicResBorrow | activatedResLoan | cyclicResLoan | box | fnPtr | ifThenElse =>
      cases e with
      | deref | loan | cycle | bot | var | field | ifThenElse =>
          simp [Value.eraseTypes, Value.visibleChildAt]

/-- **Visibility across the erasure**: two values with the same erasure have the same visible
    paths. -/
theorem Value.VisibleAlong.of_eraseTypes_m166A : ∀ {P : PathElems} {v w : Value},
    w.eraseTypes = v.eraseTypes → w.VisibleAlong P → v.VisibleAlong P
  | [], v, _, _, _ => Value.visibleAlong_nil v
  | e :: P, v, w, h, hw => by
      obtain ⟨c', hc', hP⟩ := Value.visibleAlong_cons.mp hw
      have hv : (v.visibleChildAt e).map Value.eraseTypes = some c'.eraseTypes := by
        rw [← Value.visibleChildAt_eraseTypes_m166A, ← h, Value.visibleChildAt_eraseTypes_m166A,
          hc']
        rfl
      obtain ⟨c, hc, hce⟩ := Option.map_eq_some_iff.mp hv
      exact Value.visibleAlong_cons.mpr ⟨c, hc, Value.VisibleAlong.of_eraseTypes_m166A hce.symm hP⟩

/-- The values with the erasure of an activated reserved loan are activated reserved loans with
    the same lifetimes and the same child (the erasure keeps the contents of the typed
    containers). -/
theorem Value.eq_arl_of_eraseTypes_m166A {u : Value} {a β : Option Lifetime}
    {τ_p τ_c τ_f : BC.Ty} {c : Value}
    (h : u.eraseTypes = (Value.activatedResLoan a τ_p τ_c β τ_f c).eraseTypes) :
    ∃ τ_p₀ τ_c₀ τ_f₀, u = .activatedResLoan a τ_p₀ τ_c₀ β τ_f₀ c := by
  cases u with
  | activatedResLoan a₀ τ_p₀ τ_c₀ β₀ τ_f₀ c₀ =>
      simp only [Value.eraseTypes, Value.activatedResLoan.injEq] at h
      obtain ⟨rfl, -, -, rfl, -, rfl⟩ := h
      exact ⟨τ_p₀, τ_c₀, τ_f₀, rfl⟩
  | adt _ _ cons =>
      cases cons with
      | false | true => simp [Value.eraseTypes] at h
  | bot o =>
      cases o with
      | none | some => simp [Value.eraseTypes] at h
  | deadMutBorrow _ _ _ _ _ o =>
      cases o with
      | none | some => simp [Value.eraseTypes] at h
  | deadShrBorrow _ _ _ o =>
      cases o with
      | none | some => simp [Value.eraseTypes] at h
  | _ => simp [Value.eraseTypes] at h

/-- **The per-root form of `outer_anchor` across the erasure**: it reads the visible paths, the
    anchors' lifetimes and children, and the contents of the anchors, which the erasure keeps. -/
theorem Value.AnchStored_m151D.of_eraseTypes_m166A {G : Finset Lifetime} {x y : Value}
    (h : x.AnchStored_m151D G) (he : y.eraseTypes = x.eraseTypes) : y.AnchStored_m151D G := by
  have hrd : ∀ {Q : PathElems} {a : Option Lifetime} {τ_p₁ τ_c₁ : BC.Ty} {β : Option Lifetime}
      {τ_f : BC.Ty} {c : Value}, y.VisibleAlong Q →
      Read y Q (.activatedResLoan a τ_p₁ τ_c₁ β τ_f c) →
      x.VisibleAlong Q ∧ ∃ τ_p₀ τ_c₀ τ_f₀, Read x Q (.activatedResLoan a τ_p₀ τ_c₀ β τ_f₀ c) := by
    intro Q a τ_p₁ τ_c₁ β τ_f c hvis hr
    refine ⟨Value.VisibleAlong.of_eraseTypes_m166A he hvis, ?_⟩
    obtain ⟨u, hu, hrel⟩ := Value.read_of_eraseTypes (.inr he.symm) hr
    rcases hrel with rfl | hrel
    · exact ⟨τ_p₁, τ_c₁, τ_f, hu⟩
    · obtain ⟨τ_p₀, τ_c₀, τ_f₀, rfl⟩ := Value.eq_arl_of_eraseTypes_m166A hrel
      exact ⟨τ_p₀, τ_c₀, τ_f₀, hu⟩
  refine ⟨fun Q a τ_p₁ τ_c₁ β τ_f c hvis hr => ?_,
    fun Q a τ_p₁ τ_c₁ β τ_f γ v R ℓ α₀ α τ_p_0 τ_p w hvis hr hR hm => ?_⟩
  · obtain ⟨hvis', τ_p₀, τ_c₀, τ_f₀, hr'⟩ := hrd hvis hr
    exact h.child Q a τ_p₀ τ_c₀ β τ_f₀ c hvis' hr'
  · obtain ⟨hvis', τ_p₀, τ_c₀, τ_f₀, hr'⟩ := hrd hvis hr
    exact h.mb Q a τ_p₀ τ_c₀ β τ_f₀ γ v R ℓ α₀ α τ_p_0 τ_p w hvis' hr' hR hm

/-- **The layout restoration is a per-root step of `outer_anchor`**: `r` is `w` or its strict
    view, with `w` of the erasure of `v` (`KeptBinding`). -/
theorem Value.AnchStep_m155I.layout_m166A {v w r : Value} (hew : w.eraseTypes = v.eraseTypes)
    (hr : r = w ∨ r = w.strictView) : v.AnchStep_m155I r := by
  rintro G - h
  have hw : w.AnchStoredP_m155I G := by
    unfold Value.AnchStoredP_m155I at h ⊢
    refine h.of_eraseTypes_m166A ?_
    rw [← Value.peelW_eraseTypes_m166A, ← Value.peelW_eraseTypes_m166A, hew]
  rcases hr with rfl | rfl
  · exact hw
  · unfold Value.AnchStoredP_m155I at hw ⊢
    rwa [Value.peelW_strictView_m155I]

end BorrowCheck.LLBCA

end
