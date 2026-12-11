module

public import BorrowCheck.LLBCA.Proofs.Typing.InvisibleBorrows

@[expose] public section

/-!
  The borrows BC sees inside the content of an activated reserved borrow of the target of a
  retargeting come from the source: kept from a position of the source BC does not see, or with
  an initial lifetime of the source (`Subtype-ActivatedReservedBorrow-Right` wraps a value BC
  saw).
  This is item (B) of `RetargetedBindings.residualKillStepsOn` (`reports/bc3-r15w3-retarget.md`,
  Round 16b; `reports/bc3-r17w3-region.md`).
-/

namespace BorrowCheck.LLBCA

/-- Every mutable borrow at a position BC sees in the content of an activated reserved borrow of
    `v'` is kept from a position of `v` BC does not see, or is a borrow of `v` of the same
    initial lifetime among the initial lifetimes of `v` (those `hidden_pinned` reads). -/
def Value.ArbContentsKept (v v' : Value) : Prop :=
  ∀ (Q' R : PathElems) (α β : Option Lifetime) (τ_p τ_f : BC.Ty) (c' w' : Value)
    (s : MutBorrowSig),
    Read v' Q' (.activatedResBorrow α τ_p β τ_f c') → c'.VisibleAlong R →
    Read c' R (.mutBorrow s.ℓ s.α₀ s.α s.τ_p_0 s.τ_p w') → w'.toBC = s.τ_c →
    v.KeptBorrowAt v' (Q' ++ .loan :: R) s false ∨
      s.α₀ ∈ v.initLfts

namespace ArbContentsKept

open InvisibleBorrowsAt

/-- The content of an activated reserved borrow is at positions BC does not see. -/
theorem invis {v c : Value} {Q R : PathElems} {α β : Option Lifetime} {τ_p τ_f : BC.Ty}
    (h : Read v Q (.activatedResBorrow α τ_p β τ_f c)) : ¬ v.VisibleAlong (Q ++ .loan :: R) := by
  intro hv
  exact invis_hidden (v := .activatedResBorrow α τ_p β τ_f c) rfl
    ((h.visibleAlong_append (.loan :: R)).mp hv).2

private theorem visibleAlongUpToFolded_split {v u : Value} {Q P : PathElems}
    (h : Read v Q u) (hv : v.VisibleAlongUpToFolded (Q ++ P)) : u.VisibleAlongUpToFolded P := by
  induction Q generalizing v with
  | nil =>
      obtain rfl := h.det (.base rfl rfl)
      exact hv
  | cons e Q ih =>
      obtain ⟨d, hd, hr⟩ := Read.cons_iff.mp h
      apply ih hr
      cases v with
      | tuple vs =>
          cases e with
          | field i =>
              obtain ⟨d', hd', hv'⟩ := hv
              simp only [Value.childAt] at hd
              rw [hd] at hd'
              cases hd'
              exact hv'
          | var | deref | loan | cycle | bot | ifThenElse => simp [Value.childAt] at hd
      | adt T n φ αs τs vs ηs ζ ψ =>
          cases e with
          | field i =>
              obtain ⟨d', hd', hv'⟩ := hv
              simp only [Value.childAt] at hd
              rw [hd] at hd'
              cases hd'
              exact hv'
          | var | deref | loan | cycle | bot | ifThenElse => simp [Value.childAt] at hd
      | variants T n τs vs V =>
          cases e with
          | field i =>
              obtain ⟨d', hd', hv'⟩ := hv
              simp only [Value.childAt] at hd
              rw [hd] at hd'
              cases hd'
              exact hv'
          | var | deref | loan | cycle | bot | ifThenElse => simp [Value.childAt] at hd
      | mutBorrow | box =>
          cases e with
          | deref =>
              simp only [Value.childAt, Option.some.injEq] at hd
              subst hd
              exact hv
          | var | field | loan | cycle | bot | ifThenElse => simp [Value.childAt] at hd
      | fakeMutLoan | shrLoan =>
          cases e with
          | loan =>
              simp only [Value.childAt, Option.some.injEq] at hd
              subst hd
              exact hv
          | var | field | deref | cycle | bot | ifThenElse => simp [Value.childAt] at hd
      | resLoan res =>
          cases res with
          | true =>
              cases e with
              | loan =>
                  simp only [Value.childAt, Option.some.injEq] at hd
                  subst hd
                  exact hv
              | var | field | deref | cycle | bot | ifThenElse => simp [Value.childAt] at hd
          | false =>
              cases e with
              | loan => simp [Value.VisibleAlongUpToFolded] at hv
              | var | field | deref | cycle | bot | ifThenElse => simp [Value.childAt] at hd
      | ifThenElse =>
          cases e with
          | ifThenElse =>
              simp only [Value.childAt, Option.some.injEq] at hd
              subst hd
              exact hv
          | var | field | deref | loan | cycle | bot => simp [Value.childAt] at hd
      | lit | var | mutLoan | deadMutBorrow | cyclicMutLoan | cyclicMutBorrow | pinnedMutBorrow
      | virtualMutLoan | shrBorrow | deadShrBorrow | resBorrow | activatedResBorrow
      | cyclicResBorrow | activatedResLoan | cyclicResLoan | bot | fnPtr =>
          cases e with
          | var | field | deref | loan | cycle | bot | ifThenElse =>
              simp [Value.VisibleAlongUpToFolded] at hv

/-- No folded value reached by a path BC sees encloses the content of an activated reserved
    borrow: such positions are not subject to the live-form clause of `frozen_kill_steps`. -/
theorem not_notHiding {v c : Value} {Q R : PathElems} {α β : Option Lifetime}
    {τ_p τ_f : BC.Ty} {α₀ : Lifetime} (h : Read v Q (.activatedResBorrow α τ_p β τ_f c)) :
    ¬ v.InsideFoldedNotHidingAlong (Q ++ .loan :: R) α₀ := by
  rintro ⟨Q₁, k, S, Tau, n, αs, τs, υs, ηs, ζ, φ, υ, hP, hvQ, hr, -, hυ, hvS⟩
  rcases List.append_eq_append_iff.mp hP with ⟨a', rfl, ha'⟩ | ⟨c', rfl, hc'⟩
  · cases a' with
    | nil => cases ha'
    | cons e a'' =>
        obtain ⟨rfl, -⟩ := List.cons.inj ha'
        have := visibleAlongUpToFolded_split h hvQ
        simp [Value.VisibleAlongUpToFolded] at this
  · cases c' with
    | nil => cases hc'
    | cons e c'' =>
        obtain ⟨rfl, rfl⟩ := List.cons.inj hc'
        obtain ⟨u, hu, hru⟩ := Read.split h
        obtain rfl := hu.det hr
        obtain ⟨d, hd, hrd⟩ := Read.cons_iff.mp hru
        simp only [Value.childAt] at hd
        rw [hd] at hυ
        cases hυ
        exact invis hrd hvS

theorem refl (v : Value) : v.ArbContentsKept v := by
  intro Q' R α β τ_p τ_f c' w' s hQ _ hr hw
  exact .inl ⟨Q' ++ .loan :: R, w', hQ.append (Read.cons_iff.mpr ⟨c', rfl, hr⟩), invis hQ, hw,
    fun _ h => h, fun h => absurd h Bool.false_ne_true⟩

/-- A target with no activated reserved borrow. -/
theorem of_noArb {v v' : Value}
    (h : ∀ Q' α β τ_p τ_f c', ¬ Read v' Q' (.activatedResBorrow α τ_p β τ_f c')) :
    v.ArbContentsKept v' :=
  fun Q' _ α β τ_p τ_f c' _ _ hQ => absurd hQ (h Q' α β τ_p τ_f c')

/-- The borrows of the activated reserved borrows below a child of the target. -/
def Below (v v' : Value) (E' : PathElem) (c' : Value) : Prop :=
  ∀ (Q' R : PathElems) (α β : Option Lifetime) (τ_p τ_f : BC.Ty) (d' w' : Value)
    (s : MutBorrowSig),
    Read c' Q' (.activatedResBorrow α τ_p β τ_f d') → d'.VisibleAlong R →
    Read d' R (.mutBorrow s.ℓ s.α₀ s.α s.τ_p_0 s.τ_p w') → w'.toBC = s.τ_c →
    v.KeptBorrowAt v' (E' :: (Q' ++ .loan :: R)) s false ∨
      s.α₀ ∈ v.initLfts

/-- A target that is not an activated reserved borrow: its activated reserved borrows are below
    its children. -/
theorem of_children {v v' : Value}
    (hroot : ∀ α β τ_p τ_f d', v' ≠ .activatedResBorrow α τ_p β τ_f d')
    (hch : ∀ e c', v'.childAt e = some c' → Below v v' e c') : v.ArbContentsKept v' := by
  intro Q' R α β τ_p τ_f c' w' s hQ hR hr hw
  cases Q' with
  | nil =>
      obtain rfl := hQ.det (.base rfl rfl)
      exact absurd rfl (hroot α β τ_p τ_f c')
  | cons e Q'' =>
      obtain ⟨d, hd, hrd⟩ := Read.cons_iff.mp hQ
      exact hch e d hd Q'' R α β τ_p τ_f c' w' s hrd hR hr hw

/-- The activated reserved borrows below a child of the target, from a child of the source. -/
theorem lift {v v' c c' : Value} {E E' : PathElem} (hc : v.childAt E = some c)
    (hc' : v'.childAt E' = some c') (hnf : NotFolded v) (hinit : c.initLfts ⊆ v.initLfts)
    (h : c.ArbContentsKept c') : Below v v' E' c' := by
  intro Q' R α β τ_p τ_f d' w' s hQ hR hr hw
  rcases h Q' R α β τ_p τ_f d' w' s hQ hR hr hw with hk | hv
  · exact .inl (kept_lift hc hc' (fun _ hf => absurd hf (not_foldedHiding hnf))
      (fun h => absurd h Bool.false_ne_true) hk)
  · exact .inr (hinit hv)

/-- The activated reserved borrows below a child the source and the target share. -/
theorem same {v v' c : Value} {E : PathElem} (hc : v.childAt E = some c)
    (hc' : v'.childAt E = some c) (hnf : NotFolded v) : Below v v' E c := by
  intro Q' R α β τ_p τ_f d' w' s hQ _ hr hw
  exact .inl (kept_lift hc hc' (fun _ hf => absurd hf (not_foldedHiding hnf))
    (fun h => absurd h Bool.false_ne_true)
    ⟨Q' ++ .loan :: R, w', hQ.append (Read.cons_iff.mpr ⟨d', rfl, hr⟩), invis hQ, hw, fun _ h => h,
      fun h => absurd h Bool.false_ne_true⟩)

/-- The activated reserved borrows below a child the target wraps around a value the source
    steps to. -/
theorem wrap {v v' c' : Value} {E' : PathElem} (hc' : v'.childAt E' = some c')
    (hnf' : NotFolded v') (h : v.ArbContentsKept c') : Below v v' E' c' := by
  intro Q' R α β τ_p τ_f d' w' s hQ hR hr hw
  rcases h Q' R α β τ_p τ_f d' w' s hQ hR hr hw with hk | hv
  · exact .inl (kept_wrap hc' hnf' hk)
  · exact .inr hv

/-- The source unwrapped: the target steps from a child of the source. -/
theorem unwrap {v c v' : Value} {E : PathElem} (hc : v.childAt E = some c) (hnf : NotFolded v)
    (hinit : c.initLfts ⊆ v.initLfts) (h : c.ArbContentsKept v') : v.ArbContentsKept v' := by
  intro Q' R α β τ_p τ_f d' w' s hQ hR hr hw
  rcases h Q' R α β τ_p τ_f d' w' s hQ hR hr hw with hk | hv
  · exact .inl (kept_unwrap hc hnf (fun h => absurd h Bool.false_ne_true) hk)
  · exact .inr (hinit hv)

/-- A target activated reserved borrow: the borrows BC sees in its content are given, those of
    the activated reserved borrows below it come from its content. -/
theorem of_arb {v v' c' : Value} {α β : Option Lifetime} {τ_p τ_f : BC.Ty}
    (hv' : v' = .activatedResBorrow α τ_p β τ_f c')
    (hin : ∀ R w' (s : MutBorrowSig), c'.VisibleAlong R →
      Read c' R (.mutBorrow s.ℓ s.α₀ s.α s.τ_p_0 s.τ_p w') → w'.toBC = s.τ_c →
      v.KeptBorrowAt v' (.loan :: R) s false ∨
        s.α₀ ∈ v.initLfts)
    (hbelow : Below v v' .loan c') : v.ArbContentsKept v' := by
  subst hv'
  intro Q' R α₁ β₁ τ_p₁ τ_f₁ d' w' s hQ hR hr hw
  cases Q' with
  | nil =>
      obtain ⟨rfl, rfl, rfl, rfl, rfl⟩ : α₁ = α ∧ τ_p₁ = τ_p ∧ β₁ = β ∧ τ_f₁ = τ_f ∧ d' = c' := by
        have := hQ.det (.base rfl rfl)
        simp only [Value.activatedResBorrow.injEq] at this
        exact this
      exact hin R w' s hR hr hw
  | cons e Q'' =>
      obtain ⟨d, hd, hrd⟩ := Read.cons_iff.mp hQ
      cases e with
      | loan =>
          simp only [Value.childAt, Option.some.injEq] at hd
          subst hd
          exact hbelow Q'' R α₁ β₁ τ_p₁ τ_f₁ d' w' s hrd hR hr hw
      | var | field | deref | cycle | bot | ifThenElse => simp [Value.childAt] at hd

/-- `Subtype-ActivatedReservedBorrow-Right`: the target wraps the source. -/
theorem arbRight (v : Value) (α β : Option Lifetime) (τ_p τ_f : BC.Ty) :
    v.ArbContentsKept (.activatedResBorrow α τ_p β τ_f v) :=
  of_arb rfl (fun _ _ _ hR hr _ => .inr (hr.mutBorrow_initLft hR))
    (wrap rfl (fun _ _ _ _ _ _ _ _ h => by cases h) (refl v))

/-- `Subtype-ActivatedReservedBorrow` with an unchanged content. -/
theorem arbSame {α β α' β' : Option Lifetime} {τ_p τ_f τ'_p τ'_f : BC.Ty} (c : Value) :
    (Value.activatedResBorrow α τ_p β τ_f c).ArbContentsKept
      (.activatedResBorrow α' τ'_p β' τ'_f c) :=
  of_arb rfl (fun R w' _ _ hr hw => .inl ⟨.loan :: R, w', Read.cons_iff.mpr ⟨c, rfl, hr⟩,
      invis_hidden rfl, hw, fun _ hH => by
        rcases (hiding_cons (v := .activatedResBorrow α τ_p β τ_f c) (e := .loan) rfl).mp hH
          with hf | hf
        · exact absurd hf (not_foldedHiding fun _ _ _ _ _ _ _ _ h => by cases h)
        · exact (hiding_cons (v := .activatedResBorrow α' τ'_p β' τ'_f c) (e := .loan) rfl).mpr
            (.inr hf),
      fun h => absurd h Bool.false_ne_true⟩)
    (same (E := .loan) rfl rfl (fun _ _ _ _ _ _ _ _ h => by cases h))

end ArbContentsKept

end BorrowCheck.LLBCA

end
