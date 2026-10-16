module

public import BorrowCheck.LLBCA.Proofs.Typing.CoherentReservedCurrent
public import BorrowCheck.LLBCA.Proofs.Sim.Refinement.Constructors.SourceConstructorInversion

@[expose] public section

namespace BorrowCheck.BC

theorem Value.sourceDepth_zero_iff (v : Value) :
    v.sourceDepth = some 0 ↔ v.ConstructorHead := by
  cases v with
  | symbolic | ifThenElse =>
      simp only [Value.sourceDepth, Value.ConstructorHead, Value.ObservationHead, reduceCtorEq]
  | lit | var | tuple | box | adt | cons | bot | fnPtr =>
      simp only [Value.sourceDepth, Value.ConstructorHead, Value.ObservationHead, reduceCtorEq]
  | mutBorrow a p c | shrBorrow a c =>
      cases a with
      | none => simp only [Value.sourceDepth, Value.ConstructorHead, Value.ObservationHead, reduceCtorEq]
      | some => simp only [Value.sourceDepth, Value.ConstructorHead, Value.ObservationHead]
  | mutLoan a c =>
      cases a with
      | none => exact c.sourceDepth_zero_iff
      | some => simp only [Value.sourceDepth, Value.ConstructorHead, Value.ObservationHead, reduceCtorEq]
  | shrLoan a c => exact c.sourceDepth_zero_iff
  | resBorrow a p b f =>
      cases b with
      | none => simp only [Value.sourceDepth, Value.ConstructorHead, Value.ObservationHead, reduceCtorEq]
      | some => simp only [Value.sourceDepth, Value.ConstructorHead]
  | resLoan a p c b f =>
      cases b with
      | none => exact f.sourceDepth_zero_iff
      | some b =>
          cases a with
          | none => simp only [Value.sourceDepth, Value.ConstructorHead, Value.ObservationHead, reduceCtorEq]
          | some a =>
              cases hc : c.sourceDepth with
              | none => simp [Value.sourceDepth, Value.ConstructorHead, Value.ObservationHead, hc]
              | some n => simp [Value.sourceDepth, Value.ConstructorHead, Value.ObservationHead, hc]
termination_by sizeOf v


theorem Value.sourceDepth_succ
    {Γ : LftCtx} {v : Value} {n : Nat}
    (hl : v.AllValidLifetimes Γ) (hd : v.sourceDepth = some (n + 1)) :
    ∃ a p c b f, InitialLoanPath Γ v (.resLoan (some a) p c (some b) f) ∧
      c.sourceDepth = some n ∧ (Value.resLoan (some a) p c (some b) f).AllValidLifetimes Γ := by
  cases v with
  | symbolic | ifThenElse => simp [Value.sourceDepth] at hd
  | mutLoan a c =>
      cases a with
      | some a => simp only [Value.sourceDepth, reduceCtorEq] at hd
      | none =>
        -- TODO(port): proof not yet ported to the open-binders rules (function-pointer binders opened at fresh lifetimes).
        sorry
  | shrLoan a c =>
    -- TODO(port): proof not yet ported to the open-binders rules (function-pointer binders opened at fresh lifetimes).
    sorry
  | resLoan a p c b f =>
      cases b with
      | none =>
        -- TODO(port): proof not yet ported to the open-binders rules (function-pointer binders opened at fresh lifetimes).
        sorry
      | some b =>
          cases a with
          | none => simp only [Value.sourceDepth, reduceCtorEq] at hd
          | some a =>
              simp only [Value.sourceDepth] at hd
              obtain ⟨k, hk, hkn⟩ := Option.map_eq_some_iff.mp hd
              have he : k = n := by omega
              subst k
              exact ⟨a, p, c, b, f, .refl rfl, hk, hl⟩
  | mutBorrow a p c | shrBorrow a c =>
      cases a with
      | none => simp only [Value.sourceDepth, reduceCtorEq] at hd
      | some => simp [Value.sourceDepth] at hd
  | resBorrow a p b f =>
      cases b with
      | none => simp only [Value.sourceDepth, reduceCtorEq] at hd
      | some => simp [Value.sourceDepth] at hd
  | lit | var | tuple | box | adt | cons | bot | fnPtr => simp [Value.sourceDepth] at hd
termination_by sizeOf v

/-- The target's lifetimes are valid: a bound lifetime at the root of its
    reserved loan would not be valid at depth `[]`, and the coherence argument
    below needs a live (hence free) reservation lifetime. -/
theorem SharedSubtype.sourceDepth
    {D : DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx} {source target : Value} {n : Nat}
    (hD : D.WellFormed) (hw : source.WellFormedL D Δ)
    (hls : source.AllValidLifetimes Γ) (hlt : target.AllValidLifetimes Γ)
    (hco : AccessCoherent D Δ Γ source)
    (hs : SharedSubtype D Δ Γ source target) (hd : target.sourceDepth = some n) :
    source.sourceDepth = some n := by
  induction n generalizing source target with
  | zero =>
      exact (source.sourceDepth_zero_iff).mpr
        (hs.constructor_head hls hlt ((target.sourceDepth_zero_iff).mp hd))
  | succ n ih =>
    -- TODO(port): proof not yet ported to the open-binders rules (function-pointer binders opened at fresh lifetimes).
    sorry

theorem SourceConstructorRefines.sourceDepth_of_ne
    {D : DeclCtx} {Γ : LftCtx} {old new : Value}
    (h : SourceConstructorRefines D Γ old new) (hne : new ≠ old) :
    ∃ n, old.sourceDepth = some n := by
  induction h using SourceConstructorRefines.shapeRec with
  | legacy h => exact ⟨0, (Value.sourceDepth_zero_iff _).mpr (h.head_of_ne hne)⟩
  | resLoanCurrent ha hb h ih =>
      obtain ⟨n, hn⟩ := ih (fun he => hne (by cases he; rfl))
      exact ⟨n + 1, by simp only [Value.sourceDepth, hn, Option.map_some, Nat.succ_eq_add_one]⟩
  | box | mutBorrow | shrBorrow | tuple_at | cons_at | resBorrowCurrent => exact ⟨0, rfl⟩
  | mutLoan h ih | shrLoan h ih | resLoanFuture h ih =>
      exact ih (fun he => hne (by cases he; rfl))
  | @trans old middle new h₀ h₁ ih₀ ih₁ =>
      by_cases he : middle = old
      · subst middle
        exact ih₁ hne
      · exact ih₀ he

end BorrowCheck.BC

end
