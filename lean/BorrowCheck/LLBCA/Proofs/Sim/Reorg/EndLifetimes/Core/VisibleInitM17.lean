module

public import BorrowCheck.LLBCA.Proofs.Sim.Environment.PinnedTransport

/-!
# The initial lifetimes of the visible mutable borrows (round m17)

A mutable borrow read at a visible position of a value has its initial lifetime in the value's
`initLfts` (`Value.VisibleAlong.initLfts_mb_m17`): `initLfts` collects exactly the initial
lifetimes along the visible children. With `hidden_pinned` this says that, at a simulation state, a
visible mutable borrow of a named binding never has a hidden unprotected initial lifetime (the
entry of Route K's visibility-filtered carry, gap G1, `reports/bc3-atk-g1g2-m16.md` §2).
Proof-only.
-/

@[expose] public section

namespace BorrowCheck.LLBCA

theorem Values.initLfts_of_getElem_m17 {a : Lifetime} :
    ∀ {vs : List Value} {i : Nat} {c : Value}, vs[i]? = some c → a ∈ c.initLfts →
      a ∈ Values.initLfts vs
  | [], _, _, h, _ => by simp at h
  | v :: vs, 0, c, h, ha => by
      simp only [List.getElem?_cons_zero, Option.some.injEq] at h
      subst h
      simp only [Values.initLfts, Finset.mem_union]
      exact .inl ha
  | v :: vs, i + 1, c, h, ha => by
      simp only [List.getElem?_cons_succ] at h
      simp only [Values.initLfts, Finset.mem_union]
      exact .inr (Values.initLfts_of_getElem_m17 h ha)

/-- A visible child's initial lifetimes are its parent's. -/
theorem Value.initLfts_of_visibleChildAt_m17 {v c : Value} {e : PathElem} {a : Lifetime}
    (h : v.visibleChildAt e = some c) (ha : a ∈ c.initLfts) : a ∈ v.initLfts := by
  cases v with
  | tuple vs =>
      cases e with
      | field i =>
          simp only [Value.visibleChildAt] at h
          simp only [Value.initLfts]
          exact Values.initLfts_of_getElem_m17 h ha
      | var | deref | loan | cycle | bot | ifThenElse => simp [Value.visibleChildAt] at h
  | variants T n τs vs V =>
      cases e with
      | field i =>
          by_cases hn : n < V.length
          · simp only [Value.visibleChildAt, hn, ↓reduceIte] at h
            simp only [Value.initLfts, hn, ↓reduceIte]
            exact Values.initLfts_of_getElem_m17 h ha
          · simp [Value.visibleChildAt, hn] at h
      | var | deref | loan | cycle | bot | ifThenElse => simp [Value.visibleChildAt] at h
  | mutBorrow =>
      cases e with
      | deref =>
          simp only [Value.visibleChildAt, Option.some.injEq] at h
          subst h
          simp only [Value.initLfts, Finset.mem_union]
          exact .inr ha
      | var | field | loan | cycle | bot | ifThenElse => simp [Value.visibleChildAt] at h
  | fakeMutLoan =>
      cases e with
      | loan =>
          simp only [Value.visibleChildAt, Option.some.injEq] at h
          subst h
          simpa only [Value.initLfts] using ha
      | var | field | deref | cycle | bot | ifThenElse => simp [Value.visibleChildAt] at h
  | shrLoan =>
      cases e with
      | loan =>
          simp only [Value.visibleChildAt, Option.some.injEq] at h
          subst h
          simpa only [Value.initLfts] using ha
      | var | field | deref | cycle | bot | ifThenElse => simp [Value.visibleChildAt] at h
  | resLoan res =>
      cases res with
      | true =>
          cases e with
          | loan =>
              simp only [Value.visibleChildAt, Option.some.injEq] at h
              subst h
              simp only [Value.initLfts, ↓reduceIte, Finset.mem_union]
              exact .inr ha
          | var | field | deref | cycle | bot | ifThenElse => simp [Value.visibleChildAt] at h
      | false => simp [Value.visibleChildAt] at h
  | box =>
      cases e with
      | deref =>
          simp only [Value.visibleChildAt, Option.some.injEq] at h
          subst h
          simpa only [Value.initLfts] using ha
      | var | field | loan | cycle | bot | ifThenElse => simp [Value.visibleChildAt] at h
  | adt T n cons =>
      cases cons with
      | true =>
          cases e with
          | field i =>
              simp only [Value.visibleChildAt] at h
              simp only [Value.initLfts]
              exact Values.initLfts_of_getElem_m17 h ha
          | var | deref | loan | cycle | bot | ifThenElse => simp [Value.visibleChildAt] at h
      | false => simp [Value.visibleChildAt] at h
  | ifThenElse =>
      cases e with
      | ifThenElse =>
          simp only [Value.visibleChildAt, Option.some.injEq] at h
          subst h
          simpa only [Value.initLfts] using ha
      | var | field | deref | loan | cycle | bot => simp [Value.visibleChildAt] at h
  | lit | var | mutLoan | deadMutBorrow | cyclicMutLoan | cyclicMutBorrow | pinnedMutBorrow
    | virtualMutLoan | shrBorrow | deadShrBorrow | resBorrow | activatedResBorrow
    | cyclicResBorrow | activatedResLoan | cyclicResLoan | bot | fnPtr =>
      cases e with
      | var | field | deref | loan | cycle | bot | ifThenElse => simp [Value.visibleChildAt] at h

/-- **A visible mutable borrow's initial lifetime is an initial lifetime of the value** (m17). -/
theorem Value.VisibleAlong.initLfts_mb_m17 :
    ∀ {P : PathElems} {v : Value}, v.VisibleAlong P → ∀ {ℓ : LoanId} {α₀ : Lifetime}
      {α : Option Lifetime} {τ_p_0 τ_p : BC.Ty} {w : Value},
      Read v P (.mutBorrow ℓ α₀ α τ_p_0 τ_p w) → α₀ ∈ v.initLfts
  | [], v, _, ℓ, α₀, α, τ_p_0, τ_p, w, hr => by
      cases Read.det hr (.base rfl rfl)
      simp [Value.initLfts]
  | e :: P, v, hv, ℓ, α₀, α, τ_p_0, τ_p, w, hr => by
      obtain ⟨c, hc, hcv⟩ := Value.visibleAlong_cons.mp hv
      obtain ⟨d, hd, hdr⟩ := Read.cons_iff.mp hr
      have hcd : d = c := Option.some.inj (hd.symm.trans (Value.childAt_of_visibleChildAt hc))
      subst hcd
      exact Value.initLfts_of_visibleChildAt_m17 hc (Value.VisibleAlong.initLfts_mb_m17 hcv hdr)

end BorrowCheck.LLBCA

end
