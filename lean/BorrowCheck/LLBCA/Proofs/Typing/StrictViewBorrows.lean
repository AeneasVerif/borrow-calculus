module

public import BorrowCheck.LLBCA.Proofs.Typing.Strictify
public import BorrowCheck.LLBCA.Proofs.Sim.Environment.PinnedTransport

@[expose] public section

/-!
  `Value.strictView` (the cleanup of `Value.strictify`, used by `BC.Subtype.retargetValue` for a
  strict source) moves no mutable borrow: every mutable borrow of the strict view is a mutable
  borrow of the source with the same loan, initial and current lifetimes, promises, and the same
  BC view of its content, at a position of the same visibility. This is the `Value.strictify`
  half of the "invisible positions untouched" fact behind `RetargetedBindings.residualKillStepsOn`
  (`reports/bc3-r10w1-frames.md`, Round 12).
-/

namespace BorrowCheck.LLBCA

private theorem strictView_map (vs : List Value) :
    Values.strictView vs = vs.map Value.strictView := by
  induction vs with
  | nil => rfl
  | cons v vs ih => simp only [Values.strictView, List.map_cons, ih]

/-- The children of a strict view are those of the source, each either cleaned up or kept, and
    so are the children BC sees. -/
theorem Value.strictView_children (v : Value)
    (hv : ∀ ℓ u, v ≠ .shrLoan false ℓ none u) :
    ∃ f : Value → Value, (∀ c, f c = c.strictView ∨ f c = c) ∧
      (∀ e, v.strictView.childAt e = (v.childAt e).map f) ∧
      (∀ e, v.strictView.visibleChildAt e = (v.visibleChildAt e).map f) := by
  cases v with
  | shrLoan vis ℓ α u =>
      cases vis with
      | true =>
          refine ⟨Value.strictView, fun c => .inl rfl, fun e => ?_, fun e => ?_⟩
          · cases e with
        | var | deref | loan | cycle | bot | field | ifThenElse => simp [Value.strictView, Value.childAt]
          · cases e with
        | var | deref | loan | cycle | bot | field | ifThenElse => simp [Value.strictView, Value.visibleChildAt]
      | false =>
          cases α with
          | none => exact absurd rfl (hv ℓ u)
          | some a =>
              refine ⟨Value.strictView, fun c => .inl rfl, fun e => ?_, fun e => ?_⟩
              · cases e with
        | var | deref | loan | cycle | bot | field | ifThenElse => simp [Value.strictView, Value.childAt]
              · cases e with
        | var | deref | loan | cycle | bot | field | ifThenElse => simp [Value.strictView, Value.visibleChildAt]
  | tuple vs =>
      refine ⟨Value.strictView, fun c => .inl rfl, fun e => ?_, fun e => ?_⟩
      · cases e with
        | var | deref | loan | cycle | bot | field | ifThenElse => simp [Value.strictView, Value.childAt, strictView_map]
      · cases e with
        | var | deref | loan | cycle | bot | field | ifThenElse => simp [Value.strictView, Value.visibleChildAt, strictView_map]
  | adt T n cons αs ts vs ηs ζ φ =>
      refine ⟨Value.strictView, fun c => .inl rfl, fun e => ?_, fun e => ?_⟩
      · cases e with
        | var | deref | loan | cycle | bot | field | ifThenElse => simp [Value.strictView, Value.childAt, strictView_map]
      · cases cons <;> cases e with
        | var | deref | loan | cycle | bot | field | ifThenElse => simp [Value.strictView, Value.visibleChildAt, strictView_map]
  | variants T n τs vs V =>
      refine ⟨Value.strictView, fun c => .inl rfl, fun e => ?_, fun e => ?_⟩
      · cases e with
        | var | deref | loan | cycle | bot | field | ifThenElse => simp [Value.strictView, Value.childAt, strictView_map]
      · cases e with
        | field i =>
            simp only [Value.strictView, Value.visibleChildAt, strictView_map]
            split
            · simp
            · rfl
        | var | deref | loan | cycle | bot | ifThenElse =>
            simp [Value.strictView, Value.visibleChildAt]
  | resLoan res ℓ α₀ α p u vis β₀ β f ts =>
      refine ⟨Value.strictView, fun c => .inl rfl, fun e => ?_, fun e => ?_⟩
      · cases e with
        | var | deref | loan | cycle | bot | field | ifThenElse => simp [Value.strictView, Value.childAt]
      · cases res <;> cases e with
        | var | deref | loan | cycle | bot | field | ifThenElse => simp [Value.strictView, Value.visibleChildAt]
  | mutBorrow | virtualMutLoan | fakeMutLoan | activatedResLoan | activatedResBorrow | box
  | ifThenElse =>
      refine ⟨Value.strictView, fun c => .inl rfl, fun e => ?_, fun e => ?_⟩
      · cases e with
        | var | deref | loan | cycle | bot | field | ifThenElse => simp [Value.strictView, Value.childAt]
      · cases e with
        | var | deref | loan | cycle | bot | field | ifThenElse => simp [Value.strictView, Value.visibleChildAt]
  | bot o τ =>
      cases o with
      | none =>
          refine ⟨id, fun c => .inr rfl, fun e => ?_, fun e => ?_⟩
          · cases e with
        | var | deref | loan | cycle | bot | field | ifThenElse => simp [Value.strictView, Value.childAt]
          · cases e with
        | var | deref | loan | cycle | bot | field | ifThenElse => simp [Value.strictView, Value.visibleChildAt]
      | some u =>
          refine ⟨Value.strictView, fun c => .inl rfl, fun e => ?_, fun e => ?_⟩
          · cases e with
        | var | deref | loan | cycle | bot | field | ifThenElse => simp [Value.strictView, Value.childAt]
          · cases e with
        | var | deref | loan | cycle | bot | field | ifThenElse => simp [Value.strictView, Value.visibleChildAt]
  | deadMutBorrow _ _ _ _ _ o =>
      cases o with
      | none =>
          refine ⟨id, fun c => .inr rfl, fun e => ?_, fun e => ?_⟩
          · cases e with
        | var | deref | loan | cycle | bot | field | ifThenElse => simp [Value.strictView, Value.childAt]
          · cases e with
        | var | deref | loan | cycle | bot | field | ifThenElse => simp [Value.strictView, Value.visibleChildAt]
      | some u =>
          refine ⟨Value.strictView, fun c => .inl rfl, fun e => ?_, fun e => ?_⟩
          · cases e with
        | var | deref | loan | cycle | bot | field | ifThenElse => simp [Value.strictView, Value.childAt]
          · cases e with
        | var | deref | loan | cycle | bot | field | ifThenElse => simp [Value.strictView, Value.visibleChildAt]
  | deadShrBorrow _ _ _ o =>
      cases o with
      | none =>
          refine ⟨id, fun c => .inr rfl, fun e => ?_, fun e => ?_⟩
          · cases e with
        | var | deref | loan | cycle | bot | field | ifThenElse => simp [Value.strictView, Value.childAt]
          · cases e with
        | var | deref | loan | cycle | bot | field | ifThenElse => simp [Value.strictView, Value.visibleChildAt]
      | some u =>
          refine ⟨Value.strictView, fun c => .inl rfl, fun e => ?_, fun e => ?_⟩
          · cases e with
        | var | deref | loan | cycle | bot | field | ifThenElse => simp [Value.strictView, Value.childAt]
          · cases e with
        | var | deref | loan | cycle | bot | field | ifThenElse => simp [Value.strictView, Value.visibleChildAt]
  | lit | var | mutLoan | cyclicMutLoan | cyclicMutBorrow | pinnedMutBorrow
  | shrBorrow | resBorrow | cyclicResLoan | cyclicResBorrow | fnPtr =>
      refine ⟨id, fun c => .inr rfl, fun e => ?_, fun e => ?_⟩
      · cases e with
        | var | deref | loan | cycle | bot | field | ifThenElse => simp [Value.strictView, Value.childAt]
      · cases e with
        | var | deref | loan | cycle | bot | field | ifThenElse => simp [Value.strictView, Value.visibleChildAt]

/-- **The strict view moves no mutable borrow.** A mutable borrow read in `v.strictView` is a
    mutable borrow of `v`, with the same loan, initial and current lifetimes and promises and a
    content of the same BC view, read at a position of the same visibility. -/
theorem Value.strictView_mutBorrow_back {v : Value} {P : PathElems} {ℓ : LoanId}
    {α₀ : Lifetime} {α : Option Lifetime} {τ_p_0 τ_p : BC.Ty} {w' : Value}
    (h : Read v.strictView P (.mutBorrow ℓ α₀ α τ_p_0 τ_p w')) :
    ∃ Q w, Read v Q (.mutBorrow ℓ α₀ α τ_p_0 τ_p w) ∧ w'.toBC = w.toBC ∧
      (v.strictView.VisibleAlong P ↔ v.VisibleAlong Q) := by
  induction hsize : sizeOf v using Nat.strong_induction_on generalizing v P with
  | h n ih =>
      subst hsize
      by_cases hsl : ∃ ℓ' u, v = .shrLoan false ℓ' none u
      · obtain ⟨ℓ', u, rfl⟩ := hsl
        have hu : Read u.strictView P (.mutBorrow ℓ α₀ α τ_p_0 τ_p w') := by
          simpa only [Value.strictView] using h
        obtain ⟨Q, w, hr, hto, hvis⟩ := ih (sizeOf u) (by simp) hu rfl
        refine ⟨.loan :: Q, w, Read.cons_iff.mpr ⟨u, rfl, hr⟩, hto, ?_⟩
        simp only [Value.strictView]
        rw [hvis, Value.visibleAlong_cons]
        simp [Value.visibleChildAt]
      · have hv : ∀ ℓ' u, v ≠ .shrLoan false ℓ' none u := fun ℓ' u he => hsl ⟨ℓ', u, he⟩
        obtain ⟨f, hf, hch, hvch⟩ := Value.strictView_children v hv
        cases P with
        | nil =>
            have he := h.det (.base rfl rfl)
            refine ⟨[], ?_⟩
            cases v with
            | mutBorrow ℓ₁ a₁ b₁ p₁ q₁ c =>
                simp only [Value.strictView, Value.mutBorrow.injEq] at he
                obtain ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩ := he
                exact ⟨c, .base rfl rfl, Value.strictView_toBC c,
                  ⟨fun _ => Value.visibleAlong_nil _, fun _ => Value.visibleAlong_nil _⟩⟩
            | shrLoan vis ℓ₁ a u =>
                cases vis with
                | true => simp [Value.strictView] at he
                | false =>
                    cases a with
                    | none => exact absurd rfl (hv ℓ₁ u)
                    | some a => simp [Value.strictView] at he
            | bot o τ =>
                cases o with
                | none => simp [Value.strictView] at he
                | some u => simp [Value.strictView] at he
            | deadMutBorrow _ _ _ _ _ o | deadShrBorrow _ _ _ o =>
                cases o with
                | none => simp [Value.strictView] at he
                | some u => simp [Value.strictView] at he
            | lit | var | tuple | mutLoan | cyclicMutLoan | cyclicMutBorrow
            | pinnedMutBorrow | virtualMutLoan | fakeMutLoan | shrBorrow
            | resBorrow | activatedResBorrow | cyclicResBorrow | resLoan | activatedResLoan
            | cyclicResLoan | box | adt | fnPtr | ifThenElse | variants =>
                simp [Value.strictView] at he
        | cons e P =>
            obtain ⟨c', hc', hr⟩ := Read.cons_iff.mp h
            rw [hch e] at hc'
            obtain ⟨c, hc, rfl⟩ := Option.map_eq_some_iff.mp hc'
            have hlt := Value.sizeOf_childAt hc
            have hvisc : v.strictView.VisibleAlong (e :: P) ↔
                ∃ d, v.visibleChildAt e = some d ∧ (f d).VisibleAlong P := by
              rw [Value.visibleAlong_cons, hvch e]
              constructor
              · rintro ⟨d', hd', hdv⟩
                obtain ⟨d, hd, rfl⟩ := Option.map_eq_some_iff.mp hd'
                exact ⟨d, hd, hdv⟩
              · rintro ⟨d, hd, hdv⟩
                exact ⟨f d, by rw [hd]; rfl, hdv⟩
            have hchild : ∀ {d}, v.visibleChildAt e = some d → d = c := fun hd =>
              Option.some.inj ((Value.childAt_of_visibleChildAt hd).symm.trans hc)
            rcases hf c with hfc | hfc
            · rw [hfc] at hr
              obtain ⟨Q, w, hrQ, hto, hvis⟩ := ih (sizeOf c) hlt hr rfl
              refine ⟨e :: Q, w, Read.cons_iff.mpr ⟨c, hc, hrQ⟩, hto, ?_⟩
              rw [hvisc, Value.visibleAlong_cons]
              constructor
              · rintro ⟨d, hd, hdv⟩
                obtain rfl := hchild hd
                rw [hfc] at hdv
                exact ⟨d, hd, hvis.mp hdv⟩
              · rintro ⟨d, hd, hdv⟩
                obtain rfl := hchild hd
                exact ⟨d, hd, by rw [hfc]; exact hvis.mpr hdv⟩
            · rw [hfc] at hr
              refine ⟨e :: P, w', Read.cons_iff.mpr ⟨c, hc, hr⟩, rfl, ?_⟩
              rw [hvisc, Value.visibleAlong_cons]
              constructor
              · rintro ⟨d, hd, hdv⟩
                obtain rfl := hchild hd
                rw [hfc] at hdv
                exact ⟨d, hd, hdv⟩
              · rintro ⟨d, hd, hdv⟩
                obtain rfl := hchild hd
                exact ⟨d, hd, by rw [hfc]; exact hdv⟩

end BorrowCheck.LLBCA

end
