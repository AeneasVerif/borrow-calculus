/-
  Symbolic expansion and the simulation invariant (doc/Proofs/llbca.typ,
  Eval-Switch-Symbolic). Expansion keeps every path and every loan and borrow
  identifier, so the structural parts of the invariant are transported along
  the identity on paths; the typing parts are assembled in `ExpandWellFormed`.
-/
module

public import BorrowCheck.LLBCA.Proofs.Sim.Switch.SimpIfsInvariant
public import BorrowCheck.LLBCA.Proofs.Expand

@[expose] public section

namespace BorrowCheck.LLBCA

open BorrowCheck.BC (LftCtx)

/-! ### Inversion of expanded values -/

/-- Inversion of an expanded mutable loan. -/
theorem Value.expand_eq_mutLoan {s : SymbolId} {c : Bool} {y : Value}
    {vis : Bool} {ℓ : LoanId} {α₀ α : Lifetime} {τ_f : BC.Value} {τs : List BC.Value}
    (h : y.expand s c = .mutLoan vis ℓ α₀ α τ_f τs) :
    ∃ τ_f₀ τs₀, y = .mutLoan vis ℓ α₀ α τ_f₀ τs₀ := by
  cases y with
  | mutLoan vis' ℓ' α₀' α' f ts =>
      cases vis' with
      | false =>
          simp only [Value.expand, Value.mutLoan.injEq] at h
          obtain ⟨rfl, rfl, rfl, rfl, -, -⟩ := h
          exact ⟨f, ts, rfl⟩
      | true =>
          simp only [Value.expand, Value.mutLoan.injEq] at h
          obtain ⟨rfl, rfl, rfl, rfl, -, -⟩ := h
          exact ⟨f, ts, rfl⟩
  | lit q l =>
      rcases q with _ | ⟨t, vis'⟩
      · simp only [Value.expand, reduceCtorEq] at h
      · cases vis' with
        | false => simp only [Value.expand, reduceCtorEq] at h
        | true =>
            simp only [Value.expand] at h
            split at h
            · simp only [reduceCtorEq] at h
            · simp only [reduceCtorEq] at h
  | cyclicMutLoan b' =>
      cases b' with
      | false | true => simp only [Value.expand, reduceCtorEq] at h
  | cyclicResLoan b' =>
      cases b' with
      | false | true => simp only [Value.expand, reduceCtorEq] at h
  | mutBorrow ℓ' a₀' a' =>
      cases a' with
      | none | some => simp only [Value.expand, reduceCtorEq] at h
  | deadMutBorrow a' =>
      cases a' with
      | none | some => simp only [Value.expand, reduceCtorEq] at h
  | cyclicMutBorrow ℓ' a' =>
      cases a' with
      | none | some => simp only [Value.expand, reduceCtorEq] at h
  | cyclicResBorrow ℓ' b₀' a' =>
      cases a' with
      | none | some => simp only [Value.expand, reduceCtorEq] at h
  | resBorrow r' ℓ' a₀' a' p' ts' b₀' b' =>
      cases r' with
      | true => simp only [Value.expand, reduceCtorEq] at h
      | false =>
          cases b' with
          | none | some => simp only [Value.expand, reduceCtorEq] at h
  | resLoan r' ℓ' a₀' a' p' w' vis' =>
      cases r' with
      | true => simp only [Value.expand, reduceCtorEq] at h
      | false =>
          cases vis' with
          | false | true => simp only [Value.expand, reduceCtorEq] at h
  | adt T' n' cons' =>
      cases cons' with
      | false | true => simp only [Value.expand, reduceCtorEq] at h
  | var | tuple | virtualMutLoan | fakeMutLoan | shrLoan | shrBorrow | deadShrBorrow
  | activatedResBorrow | activatedResLoan | box | bot | ifThenElse =>
      simp only [Value.expand, reduceCtorEq] at h

/-- Inversion of an expanded mutable borrow. -/
theorem Value.expand_eq_mutBorrow {s : SymbolId} {c : Bool} {y : Value}
    {ℓ : LoanId} {α₀ : Lifetime} {α : Option Lifetime} {τ_p : BC.Value} {v : Value}
    (h : y.expand s c = .mutBorrow ℓ α₀ α τ_p v) :
    ∃ v₀, y = .mutBorrow ℓ α₀ α τ_p v₀ := by
  cases y with
  | mutBorrow ℓ' α₀' α' p w =>
      cases α' with
      | none =>
          simp only [Value.expand, Value.mutBorrow.injEq] at h
          obtain ⟨rfl, rfl, rfl, rfl, -⟩ := h
          exact ⟨w, rfl⟩
      | some α' =>
          simp only [Value.expand, Value.mutBorrow.injEq] at h
          obtain ⟨rfl, rfl, rfl, rfl, -⟩ := h
          exact ⟨w, rfl⟩
  | lit q l =>
      rcases q with _ | ⟨t, vis'⟩
      · simp only [Value.expand, reduceCtorEq] at h
      · cases vis' with
        | false => simp only [Value.expand, reduceCtorEq] at h
        | true =>
            simp only [Value.expand] at h
            split at h
            · simp only [reduceCtorEq] at h
            · simp only [reduceCtorEq] at h
  | mutLoan b' =>
      cases b' with
      | false | true => simp only [Value.expand, reduceCtorEq] at h
  | cyclicMutLoan b' =>
      cases b' with
      | false | true => simp only [Value.expand, reduceCtorEq] at h
  | cyclicResLoan b' =>
      cases b' with
      | false | true => simp only [Value.expand, reduceCtorEq] at h
  | deadMutBorrow a' =>
      cases a' with
      | none | some => simp only [Value.expand, reduceCtorEq] at h
  | cyclicMutBorrow ℓ' a' =>
      cases a' with
      | none | some => simp only [Value.expand, reduceCtorEq] at h
  | cyclicResBorrow ℓ' b₀' a' =>
      cases a' with
      | none | some => simp only [Value.expand, reduceCtorEq] at h
  | resBorrow r' ℓ' a₀' a' p' ts' b₀' b' =>
      cases r' with
      | true => simp only [Value.expand, reduceCtorEq] at h
      | false =>
          cases b' with
          | none | some => simp only [Value.expand, reduceCtorEq] at h
  | resLoan r' ℓ' a₀' a' p' w' vis' =>
      cases r' with
      | true => simp only [Value.expand, reduceCtorEq] at h
      | false =>
          cases vis' with
          | false | true => simp only [Value.expand, reduceCtorEq] at h
  | adt T' n' cons' =>
      cases cons' with
      | false | true => simp only [Value.expand, reduceCtorEq] at h
  | var | tuple | virtualMutLoan | fakeMutLoan | shrLoan | shrBorrow | deadShrBorrow
  | activatedResBorrow | activatedResLoan | box | bot | ifThenElse =>
      simp only [Value.expand, reduceCtorEq] at h

/-- Inversion of an expanded reserved borrow. -/
theorem Value.expand_eq_resBorrow {s : SymbolId} {c : Bool} {y : Value}
    {res : Bool} {ℓ : LoanId} {α₀ α β₀ : Lifetime} {β : Option Lifetime}
    {τ_p τ_f : BC.Value} {τs : List BC.Value}
    (h : y.expand s c = .resBorrow res ℓ α₀ α τ_p τs β₀ β τ_f) :
    ∃ τ_p₀ τs₀, y = .resBorrow res ℓ α₀ α τ_p₀ τs₀ β₀ β τ_f := by
  cases y with
  | resBorrow res' ℓ' α₀' α' p ts β₀' β' f =>
      cases res' with
      | false =>
          cases β' with
          | none =>
              simp only [Value.expand, Value.resBorrow.injEq] at h
              obtain ⟨rfl, rfl, rfl, rfl, -, -, rfl, rfl, rfl⟩ := h
              exact ⟨p, ts, rfl⟩
          | some β' =>
              simp only [Value.expand, Value.resBorrow.injEq] at h
              obtain ⟨rfl, rfl, rfl, rfl, -, -, rfl, rfl, rfl⟩ := h
              exact ⟨p, ts, rfl⟩
      | true =>
          simp only [Value.expand, Value.resBorrow.injEq] at h
          obtain ⟨rfl, rfl, rfl, rfl, -, -, rfl, rfl, rfl⟩ := h
          exact ⟨p, ts, rfl⟩
  | lit q l =>
      rcases q with _ | ⟨t, vis'⟩
      · simp only [Value.expand, reduceCtorEq] at h
      · cases vis' with
        | false => simp only [Value.expand, reduceCtorEq] at h
        | true =>
            simp only [Value.expand] at h
            split at h
            · simp only [reduceCtorEq] at h
            · simp only [reduceCtorEq] at h
  | mutLoan b' =>
      cases b' with
      | false | true => simp only [Value.expand, reduceCtorEq] at h
  | cyclicMutLoan b' =>
      cases b' with
      | false | true => simp only [Value.expand, reduceCtorEq] at h
  | cyclicResLoan b' =>
      cases b' with
      | false | true => simp only [Value.expand, reduceCtorEq] at h
  | mutBorrow ℓ' a₀' a' =>
      cases a' with
      | none | some => simp only [Value.expand, reduceCtorEq] at h
  | deadMutBorrow a' =>
      cases a' with
      | none | some => simp only [Value.expand, reduceCtorEq] at h
  | cyclicMutBorrow ℓ' a' =>
      cases a' with
      | none | some => simp only [Value.expand, reduceCtorEq] at h
  | cyclicResBorrow ℓ' b₀' a' =>
      cases a' with
      | none | some => simp only [Value.expand, reduceCtorEq] at h
  | resLoan r' ℓ' a₀' a' p' w' vis' =>
      cases r' with
      | true => simp only [Value.expand, reduceCtorEq] at h
      | false =>
          cases vis' with
          | false | true => simp only [Value.expand, reduceCtorEq] at h
  | adt T' n' cons' =>
      cases cons' with
      | false | true => simp only [Value.expand, reduceCtorEq] at h
  | var | tuple | virtualMutLoan | fakeMutLoan | shrLoan | shrBorrow | deadShrBorrow
  | activatedResBorrow | activatedResLoan | box | bot | ifThenElse =>
      simp only [Value.expand, reduceCtorEq] at h

/-- Inversion of an expanded reserved loan. -/
theorem Value.expand_eq_resLoan {s : SymbolId} {c : Bool} {y : Value}
    {res : Bool} {ℓ : LoanId} {α₀ : Lifetime} {α : Option Lifetime} {τ_p : BC.Value}
    {v_c : Value} {vis : Bool} {β₀ : Lifetime} {β : Option Lifetime} {τ_f : BC.Value}
    {τs : List BC.Value}
    (h : y.expand s c = .resLoan res ℓ α₀ α τ_p v_c vis β₀ β τ_f τs) :
    ∃ v₀ τ_f₀ τs₀, y = .resLoan res ℓ α₀ α τ_p v₀ vis β₀ β τ_f₀ τs₀ := by
  cases y with
  | resLoan res' ℓ' α₀' α' p w vis' β₀' β' f ts =>
      cases res' with
      | true =>
          simp only [Value.expand, Value.resLoan.injEq] at h
          obtain ⟨rfl, rfl, rfl, rfl, rfl, -, rfl, rfl, rfl, -, -⟩ := h
          exact ⟨w, f, ts, rfl⟩
      | false =>
          cases vis' with
          | true =>
              simp only [Value.expand, Value.resLoan.injEq] at h
              obtain ⟨rfl, rfl, rfl, rfl, rfl, -, rfl, rfl, rfl, -, -⟩ := h
              exact ⟨w, f, ts, rfl⟩
          | false =>
              simp only [Value.expand, Value.resLoan.injEq] at h
              obtain ⟨rfl, rfl, rfl, rfl, rfl, -, rfl, rfl, rfl, -, -⟩ := h
              exact ⟨w, f, ts, rfl⟩
  | lit q l =>
      rcases q with _ | ⟨t, vis'⟩
      · simp only [Value.expand, reduceCtorEq] at h
      · cases vis' with
        | false => simp only [Value.expand, reduceCtorEq] at h
        | true =>
            simp only [Value.expand] at h
            split at h
            · simp only [reduceCtorEq] at h
            · simp only [reduceCtorEq] at h
  | mutLoan b' =>
      cases b' with
      | false | true => simp only [Value.expand, reduceCtorEq] at h
  | cyclicMutLoan b' =>
      cases b' with
      | false | true => simp only [Value.expand, reduceCtorEq] at h
  | cyclicResLoan b' =>
      cases b' with
      | false | true => simp only [Value.expand, reduceCtorEq] at h
  | mutBorrow ℓ' a₀' a' =>
      cases a' with
      | none | some => simp only [Value.expand, reduceCtorEq] at h
  | deadMutBorrow a' =>
      cases a' with
      | none | some => simp only [Value.expand, reduceCtorEq] at h
  | cyclicMutBorrow ℓ' a' =>
      cases a' with
      | none | some => simp only [Value.expand, reduceCtorEq] at h
  | cyclicResBorrow ℓ' b₀' a' =>
      cases a' with
      | none | some => simp only [Value.expand, reduceCtorEq] at h
  | resBorrow r' ℓ' a₀' a' p' ts' b₀' b' =>
      cases r' with
      | true => simp only [Value.expand, reduceCtorEq] at h
      | false =>
          cases b' with
          | none | some => simp only [Value.expand, reduceCtorEq] at h
  | adt T' n' cons' =>
      cases cons' with
      | false | true => simp only [Value.expand, reduceCtorEq] at h
  | var | tuple | virtualMutLoan | fakeMutLoan | shrLoan | shrBorrow | deadShrBorrow
  | activatedResBorrow | activatedResLoan | box | bot | ifThenElse =>
      simp only [Value.expand, reduceCtorEq] at h

/-- Inversion of an expanded cyclic mutable loan. -/
theorem Value.expand_eq_cyclicMutLoan {s : SymbolId} {c : Bool} {y : Value}
    {vis : Bool} {ℓ : LoanId} {α : Option Lifetime} {τ_f : BC.Value} {τs : List BC.Value}
    (h : y.expand s c = .cyclicMutLoan vis ℓ α τ_f τs) :
    ∃ τ_f₀ τs₀, y = .cyclicMutLoan vis ℓ α τ_f₀ τs₀ := by
  cases y with
  | cyclicMutLoan vis' ℓ' α' f ts =>
      cases vis' with
      | false =>
          simp only [Value.expand, Value.cyclicMutLoan.injEq] at h
          obtain ⟨rfl, rfl, rfl, -, -⟩ := h
          exact ⟨f, ts, rfl⟩
      | true =>
          simp only [Value.expand, Value.cyclicMutLoan.injEq] at h
          obtain ⟨rfl, rfl, rfl, -, -⟩ := h
          exact ⟨f, ts, rfl⟩
  | lit q l =>
      rcases q with _ | ⟨t, vis'⟩
      · simp only [Value.expand, reduceCtorEq] at h
      · cases vis' with
        | false => simp only [Value.expand, reduceCtorEq] at h
        | true =>
            simp only [Value.expand] at h
            split at h
            · simp only [reduceCtorEq] at h
            · simp only [reduceCtorEq] at h
  | mutLoan b' =>
      cases b' with
      | false | true => simp only [Value.expand, reduceCtorEq] at h
  | cyclicResLoan b' =>
      cases b' with
      | false | true => simp only [Value.expand, reduceCtorEq] at h
  | mutBorrow ℓ' a₀' a' =>
      cases a' with
      | none | some => simp only [Value.expand, reduceCtorEq] at h
  | deadMutBorrow a' =>
      cases a' with
      | none | some => simp only [Value.expand, reduceCtorEq] at h
  | cyclicMutBorrow ℓ' a' =>
      cases a' with
      | none | some => simp only [Value.expand, reduceCtorEq] at h
  | cyclicResBorrow ℓ' b₀' a' =>
      cases a' with
      | none | some => simp only [Value.expand, reduceCtorEq] at h
  | resBorrow r' ℓ' a₀' a' p' ts' b₀' b' =>
      cases r' with
      | true => simp only [Value.expand, reduceCtorEq] at h
      | false =>
          cases b' with
          | none | some => simp only [Value.expand, reduceCtorEq] at h
  | resLoan r' ℓ' a₀' a' p' w' vis' =>
      cases r' with
      | true => simp only [Value.expand, reduceCtorEq] at h
      | false =>
          cases vis' with
          | false | true => simp only [Value.expand, reduceCtorEq] at h
  | adt T' n' cons' =>
      cases cons' with
      | false | true => simp only [Value.expand, reduceCtorEq] at h
  | var | tuple | virtualMutLoan | fakeMutLoan | shrLoan | shrBorrow | deadShrBorrow
  | activatedResBorrow | activatedResLoan | box | bot | ifThenElse =>
      simp only [Value.expand, reduceCtorEq] at h

/-- Inversion of an expanded cyclic reserved borrow. -/
theorem Value.expand_eq_cyclicResBorrow {s : SymbolId} {c : Bool} {y : Value}
    {ℓ : LoanId} {β₀ : Lifetime} {β : Option Lifetime} {τ_f τ_p : BC.Value}
    {τs : List BC.Value}
    (h : y.expand s c = .cyclicResBorrow ℓ β₀ β τ_f τ_p τs) :
    ∃ τ_p₀ τs₀, y = .cyclicResBorrow ℓ β₀ β τ_f τ_p₀ τs₀ := by
  cases y with
  | cyclicResBorrow ℓ' β₀' β' f p ts =>
      cases β' with
      | none =>
          simp only [Value.expand, Value.cyclicResBorrow.injEq] at h
          obtain ⟨rfl, rfl, rfl, rfl, -, -⟩ := h
          exact ⟨p, ts, rfl⟩
      | some β' =>
          simp only [Value.expand, Value.cyclicResBorrow.injEq] at h
          obtain ⟨rfl, rfl, rfl, rfl, -, -⟩ := h
          exact ⟨p, ts, rfl⟩
  | lit q l =>
      rcases q with _ | ⟨t, vis'⟩
      · simp only [Value.expand, reduceCtorEq] at h
      · cases vis' with
        | false => simp only [Value.expand, reduceCtorEq] at h
        | true =>
            simp only [Value.expand] at h
            split at h
            · simp only [reduceCtorEq] at h
            · simp only [reduceCtorEq] at h
  | mutLoan b' =>
      cases b' with
      | false | true => simp only [Value.expand, reduceCtorEq] at h
  | cyclicMutLoan b' =>
      cases b' with
      | false | true => simp only [Value.expand, reduceCtorEq] at h
  | cyclicResLoan b' =>
      cases b' with
      | false | true => simp only [Value.expand, reduceCtorEq] at h
  | mutBorrow ℓ' a₀' a' =>
      cases a' with
      | none | some => simp only [Value.expand, reduceCtorEq] at h
  | deadMutBorrow a' =>
      cases a' with
      | none | some => simp only [Value.expand, reduceCtorEq] at h
  | cyclicMutBorrow ℓ' a' =>
      cases a' with
      | none | some => simp only [Value.expand, reduceCtorEq] at h
  | resBorrow r' ℓ' a₀' a' p' ts' b₀' b' =>
      cases r' with
      | true => simp only [Value.expand, reduceCtorEq] at h
      | false =>
          cases b' with
          | none | some => simp only [Value.expand, reduceCtorEq] at h
  | resLoan r' ℓ' a₀' a' p' w' vis' =>
      cases r' with
      | true => simp only [Value.expand, reduceCtorEq] at h
      | false =>
          cases vis' with
          | false | true => simp only [Value.expand, reduceCtorEq] at h
  | adt T' n' cons' =>
      cases cons' with
      | false | true => simp only [Value.expand, reduceCtorEq] at h
  | var | tuple | virtualMutLoan | fakeMutLoan | shrLoan | shrBorrow | deadShrBorrow
  | activatedResBorrow | activatedResLoan | box | bot | ifThenElse =>
      simp only [Value.expand, reduceCtorEq] at h

/-- An expanded value which is an annotated literal comes from a literal annotated
    by the same symbol, with the same concrete value. -/
theorem Value.expand_eq_lit_some {s : SymbolId} {c : Bool} {y : Value}
    {s' : SymbolId} {vis : Bool} {l : Literal}
    (h : y.expand s c = .lit (some (s', vis)) l) :
    ∃ vis₀ l₀, y = .lit (some (s', vis₀)) l₀ ∧ l₀.lit = l.lit := by
  cases y with
  | lit q l' =>
      rcases q with _ | ⟨t, vis'⟩
      · simp only [Value.expand, Value.lit.injEq, reduceCtorEq, false_and] at h
      · cases vis' with
        | false =>
            simp only [Value.expand, Value.lit.injEq, Option.some.injEq, Prod.mk.injEq] at h
            obtain ⟨⟨rfl, rfl⟩, rfl⟩ := h
            exact ⟨_, _, rfl, rfl⟩
        | true =>
            simp only [Value.expand] at h
            split at h
            · simp only [Value.lit.injEq, Option.some.injEq, Prod.mk.injEq] at h
              obtain ⟨⟨rfl, rfl⟩, rfl⟩ := h
              exact ⟨_, _, rfl, rfl⟩
            · simp only [Value.lit.injEq, Option.some.injEq, Prod.mk.injEq] at h
              obtain ⟨⟨rfl, rfl⟩, rfl⟩ := h
              exact ⟨_, _, rfl, rfl⟩
  | mutLoan b' =>
      cases b' with
      | false | true => simp only [Value.expand, reduceCtorEq] at h
  | cyclicMutLoan b' =>
      cases b' with
      | false | true => simp only [Value.expand, reduceCtorEq] at h
  | cyclicResLoan b' =>
      cases b' with
      | false | true => simp only [Value.expand, reduceCtorEq] at h
  | mutBorrow ℓ' a₀' a' =>
      cases a' with
      | none | some => simp only [Value.expand, reduceCtorEq] at h
  | deadMutBorrow a' =>
      cases a' with
      | none | some => simp only [Value.expand, reduceCtorEq] at h
  | cyclicMutBorrow ℓ' a' =>
      cases a' with
      | none | some => simp only [Value.expand, reduceCtorEq] at h
  | cyclicResBorrow ℓ' b₀' a' =>
      cases a' with
      | none | some => simp only [Value.expand, reduceCtorEq] at h
  | resBorrow r' ℓ' a₀' a' p' ts' b₀' b' =>
      cases r' with
      | true => simp only [Value.expand, reduceCtorEq] at h
      | false =>
          cases b' with
          | none | some => simp only [Value.expand, reduceCtorEq] at h
  | resLoan r' ℓ' a₀' a' p' w' vis' =>
      cases r' with
      | true => simp only [Value.expand, reduceCtorEq] at h
      | false =>
          cases vis' with
          | false | true => simp only [Value.expand, reduceCtorEq] at h
  | adt T' n' cons' =>
      cases cons' with
      | false | true => simp only [Value.expand, reduceCtorEq] at h
  | var | tuple | virtualMutLoan | fakeMutLoan | shrLoan | shrBorrow | deadShrBorrow
  | activatedResBorrow | activatedResLoan | box | bot | ifThenElse =>
      simp only [Value.expand, reduceCtorEq] at h

/-- Inversion of an expanded cyclic mutable borrow: its retained value is kept. -/
theorem Value.expand_eq_cyclicMutBorrow {s : SymbolId} {c : Bool} {y : Value}
    {ℓ : LoanId} {β : Option Lifetime} {τ_p τ_c : BC.Value} {v : Value}
    (h : y.expand s c = .cyclicMutBorrow ℓ β τ_p τ_c v) :
    ∃ τ_c₀, y = .cyclicMutBorrow ℓ β τ_p τ_c₀ v := by
  cases y with
  | cyclicMutBorrow ℓ' β' p c' w =>
      cases β' with
      | none =>
          simp only [Value.expand, Value.cyclicMutBorrow.injEq] at h
          obtain ⟨rfl, rfl, rfl, -, rfl⟩ := h
          exact ⟨c', rfl⟩
      | some β' =>
          simp only [Value.expand, Value.cyclicMutBorrow.injEq] at h
          obtain ⟨rfl, rfl, rfl, -, rfl⟩ := h
          exact ⟨c', rfl⟩
  | lit q l =>
      rcases q with _ | ⟨t, vis'⟩
      · simp only [Value.expand, reduceCtorEq] at h
      · cases vis' with
        | false => simp only [Value.expand, reduceCtorEq] at h
        | true =>
            simp only [Value.expand] at h
            split at h
            · simp only [reduceCtorEq] at h
            · simp only [reduceCtorEq] at h
  | mutLoan b' =>
      cases b' with
      | false | true => simp only [Value.expand, reduceCtorEq] at h
  | cyclicMutLoan b' =>
      cases b' with
      | false | true => simp only [Value.expand, reduceCtorEq] at h
  | cyclicResLoan b' =>
      cases b' with
      | false | true => simp only [Value.expand, reduceCtorEq] at h
  | mutBorrow ℓ' a₀' a' =>
      cases a' with
      | none | some => simp only [Value.expand, reduceCtorEq] at h
  | deadMutBorrow a' =>
      cases a' with
      | none | some => simp only [Value.expand, reduceCtorEq] at h
  | cyclicResBorrow ℓ' b₀' a' =>
      cases a' with
      | none | some => simp only [Value.expand, reduceCtorEq] at h
  | resBorrow r' ℓ' a₀' a' p' ts' b₀' b' =>
      cases r' with
      | true => simp only [Value.expand, reduceCtorEq] at h
      | false =>
          cases b' with
          | none | some => simp only [Value.expand, reduceCtorEq] at h
  | resLoan r' ℓ' a₀' a' p' w' vis' =>
      cases r' with
      | true => simp only [Value.expand, reduceCtorEq] at h
      | false =>
          cases vis' with
          | false | true => simp only [Value.expand, reduceCtorEq] at h
  | adt T' n' cons' =>
      cases cons' with
      | false | true => simp only [Value.expand, reduceCtorEq] at h
  | var | tuple | virtualMutLoan | fakeMutLoan | shrLoan | shrBorrow | deadShrBorrow
  | activatedResBorrow | activatedResLoan | box | bot | ifThenElse =>
      simp only [Value.expand, reduceCtorEq] at h

/-- Inversion of an expanded cyclic reserved loan: its retained value is kept. -/
theorem Value.expand_eq_cyclicResLoan {s : SymbolId} {c : Bool} {y : Value}
    {vis : Bool} {ℓ : LoanId} {β₀ β : Lifetime} {τ_f : BC.Value} {τs : List BC.Value}
    {v : Value}
    (h : y.expand s c = .cyclicResLoan vis ℓ β₀ β τ_f τs v) :
    ∃ τ_f₀ τs₀, y = .cyclicResLoan vis ℓ β₀ β τ_f₀ τs₀ v := by
  cases y with
  | cyclicResLoan vis' ℓ' β₀' β' f ts w =>
      cases vis' with
      | false =>
          simp only [Value.expand, Value.cyclicResLoan.injEq] at h
          obtain ⟨rfl, rfl, rfl, rfl, -, -, rfl⟩ := h
          exact ⟨f, ts, rfl⟩
      | true =>
          simp only [Value.expand, Value.cyclicResLoan.injEq] at h
          obtain ⟨rfl, rfl, rfl, rfl, -, -, rfl⟩ := h
          exact ⟨f, ts, rfl⟩
  | lit q l =>
      rcases q with _ | ⟨t, vis'⟩
      · simp only [Value.expand, reduceCtorEq] at h
      · cases vis' with
        | false => simp only [Value.expand, reduceCtorEq] at h
        | true =>
            simp only [Value.expand] at h
            split at h
            · simp only [reduceCtorEq] at h
            · simp only [reduceCtorEq] at h
  | mutLoan b' =>
      cases b' with
      | false | true => simp only [Value.expand, reduceCtorEq] at h
  | cyclicMutLoan b' =>
      cases b' with
      | false | true => simp only [Value.expand, reduceCtorEq] at h
  | mutBorrow ℓ' a₀' a' =>
      cases a' with
      | none | some => simp only [Value.expand, reduceCtorEq] at h
  | deadMutBorrow a' =>
      cases a' with
      | none | some => simp only [Value.expand, reduceCtorEq] at h
  | cyclicMutBorrow ℓ' a' =>
      cases a' with
      | none | some => simp only [Value.expand, reduceCtorEq] at h
  | cyclicResBorrow ℓ' b₀' a' =>
      cases a' with
      | none | some => simp only [Value.expand, reduceCtorEq] at h
  | resBorrow r' ℓ' a₀' a' p' ts' b₀' b' =>
      cases r' with
      | true => simp only [Value.expand, reduceCtorEq] at h
      | false =>
          cases b' with
          | none | some => simp only [Value.expand, reduceCtorEq] at h
  | resLoan r' ℓ' a₀' a' p' w' vis' =>
      cases r' with
      | true => simp only [Value.expand, reduceCtorEq] at h
      | false =>
          cases vis' with
          | false | true => simp only [Value.expand, reduceCtorEq] at h
  | adt T' n' cons' =>
      cases cons' with
      | false | true => simp only [Value.expand, reduceCtorEq] at h
  | var | tuple | virtualMutLoan | fakeMutLoan | shrLoan | shrBorrow | deadShrBorrow
  | activatedResBorrow | activatedResLoan | box | bot | ifThenElse =>
      simp only [Value.expand, reduceCtorEq] at h

/-! ### Identifiers are kept by expansion -/

theorem Value.loanId_expand (s : SymbolId) (c : Bool) (y : Value) :
    (y.expand s c).loanId = y.loanId := by
  cases y with
  | lit q l =>
      rcases q with _ | ⟨t, vis'⟩
      · simp only [Value.expand, Value.loanId]
      · cases vis' with
        | false => simp only [Value.expand, Value.loanId]
        | true =>
            simp only [Value.expand]
            split
            · simp only [Value.loanId]
            · simp only [Value.loanId]
  | mutLoan b' =>
      cases b' with
      | false | true => simp only [Value.expand, Value.loanId]
  | cyclicMutLoan b' =>
      cases b' with
      | false | true => simp only [Value.expand, Value.loanId]
  | cyclicResLoan b' =>
      cases b' with
      | false | true => simp only [Value.expand, Value.loanId]
  | mutBorrow ℓ' a₀' a' =>
      cases a' with
      | none | some => simp only [Value.expand, Value.loanId]
  | deadMutBorrow a' =>
      cases a' with
      | none | some => simp only [Value.expand, Value.loanId]
  | cyclicMutBorrow ℓ' a' =>
      cases a' with
      | none | some => simp only [Value.expand, Value.loanId]
  | cyclicResBorrow ℓ' b₀' a' =>
      cases a' with
      | none | some => simp only [Value.expand, Value.loanId]
  | resBorrow r' ℓ' a₀' a' p' ts' b₀' b' =>
      cases r' with
      | true => simp only [Value.expand, Value.loanId]
      | false =>
          cases b' with
          | none | some => simp only [Value.expand, Value.loanId]
  | resLoan r' ℓ' a₀' a' p' w' vis' =>
      cases r' with
      | true => simp only [Value.expand, Value.loanId]
      | false =>
          cases vis' with
          | false | true => simp only [Value.expand, Value.loanId]
  | adt T' n' cons' =>
      cases cons' with
      | false | true => simp only [Value.expand, Value.loanId]
  | var | tuple | virtualMutLoan | fakeMutLoan | shrLoan | shrBorrow | deadShrBorrow
  | activatedResBorrow | activatedResLoan | box | bot | ifThenElse =>
      simp only [Value.expand, Value.loanId]

theorem Value.mutBorrowId_expand (s : SymbolId) (c : Bool) (y : Value) :
    (y.expand s c).mutBorrowId = y.mutBorrowId := by
  cases y with
  | lit q l =>
      rcases q with _ | ⟨t, vis'⟩
      · simp only [Value.expand, Value.mutBorrowId]
      · cases vis' with
        | false => simp only [Value.expand, Value.mutBorrowId]
        | true =>
            simp only [Value.expand]
            split
            · simp only [Value.mutBorrowId]
            · simp only [Value.mutBorrowId]
  | mutLoan b' =>
      cases b' with
      | false | true => simp only [Value.expand, Value.mutBorrowId]
  | cyclicMutLoan b' =>
      cases b' with
      | false | true => simp only [Value.expand, Value.mutBorrowId]
  | cyclicResLoan b' =>
      cases b' with
      | false | true => simp only [Value.expand, Value.mutBorrowId]
  | mutBorrow ℓ' a₀' a' =>
      cases a' with
      | none | some => simp only [Value.expand, Value.mutBorrowId]
  | deadMutBorrow a' =>
      cases a' with
      | none | some => simp only [Value.expand, Value.mutBorrowId]
  | cyclicMutBorrow ℓ' a' =>
      cases a' with
      | none | some => simp only [Value.expand, Value.mutBorrowId]
  | cyclicResBorrow ℓ' b₀' a' =>
      cases a' with
      | none | some => simp only [Value.expand, Value.mutBorrowId]
  | resBorrow r' ℓ' a₀' a' p' ts' b₀' b' =>
      cases r' with
      | true => simp only [Value.expand, Value.mutBorrowId]
      | false =>
          cases b' with
          | none | some => simp only [Value.expand, Value.mutBorrowId]
  | resLoan r' ℓ' a₀' a' p' w' vis' =>
      cases r' with
      | true => simp only [Value.expand, Value.mutBorrowId]
      | false =>
          cases vis' with
          | false | true => simp only [Value.expand, Value.mutBorrowId]
  | adt T' n' cons' =>
      cases cons' with
      | false | true => simp only [Value.expand, Value.mutBorrowId]
  | var | tuple | virtualMutLoan | fakeMutLoan | shrLoan | shrBorrow | deadShrBorrow
  | activatedResBorrow | activatedResLoan | box | bot | ifThenElse =>
      simp only [Value.expand, Value.mutBorrowId]

theorem Value.toMutOrCyclicLoan_expand (s : SymbolId) (c : Bool) (y : Value) :
    (y.expand s c).toMutOrCyclicLoan = y.toMutOrCyclicLoan := by
  cases y with
  | lit q l =>
      rcases q with _ | ⟨t, vis'⟩
      · simp only [Value.expand, Value.toMutOrCyclicLoan]
      · cases vis' with
        | false => simp only [Value.expand, Value.toMutOrCyclicLoan]
        | true =>
            simp only [Value.expand]
            split
            · simp only [Value.toMutOrCyclicLoan]
            · simp only [Value.toMutOrCyclicLoan]
  | mutLoan b' =>
      cases b' with
      | false | true => simp only [Value.expand, Value.toMutOrCyclicLoan]
  | cyclicMutLoan b' =>
      cases b' with
      | false | true => simp only [Value.expand, Value.toMutOrCyclicLoan]
  | cyclicResLoan b' =>
      cases b' with
      | false | true => simp only [Value.expand, Value.toMutOrCyclicLoan]
  | mutBorrow ℓ' a₀' a' =>
      cases a' with
      | none | some => simp only [Value.expand, Value.toMutOrCyclicLoan]
  | deadMutBorrow a' =>
      cases a' with
      | none | some => simp only [Value.expand, Value.toMutOrCyclicLoan]
  | cyclicMutBorrow ℓ' a' =>
      cases a' with
      | none | some => simp only [Value.expand, Value.toMutOrCyclicLoan]
  | cyclicResBorrow ℓ' b₀' a' =>
      cases a' with
      | none | some => simp only [Value.expand, Value.toMutOrCyclicLoan]
  | resBorrow r' ℓ' a₀' a' p' ts' b₀' b' =>
      cases r' with
      | true => simp only [Value.expand, Value.toMutOrCyclicLoan]
      | false =>
          cases b' with
          | none | some => simp only [Value.expand, Value.toMutOrCyclicLoan]
  | resLoan r' ℓ' a₀' a' p' w' vis' =>
      cases r' with
      | true => simp only [Value.expand, Value.toMutOrCyclicLoan]
      | false =>
          cases vis' with
          | false | true => simp only [Value.expand, Value.toMutOrCyclicLoan]
  | adt T' n' cons' =>
      cases cons' with
      | false | true => simp only [Value.expand, Value.toMutOrCyclicLoan]
  | var | tuple | virtualMutLoan | fakeMutLoan | shrLoan | shrBorrow | deadShrBorrow
  | activatedResBorrow | activatedResLoan | box | bot | ifThenElse =>
      simp only [Value.expand, Value.toMutOrCyclicLoan]

theorem Value.toBorrowCurrent_expand (s : SymbolId) (c : Bool) (y : Value) :
    (y.expand s c).toBorrowCurrent =
      y.toBorrowCurrent.map (fun p => (p.1, p.2.expand s c)) ∨
    (y.expand s c).toBorrowCurrent = y.toBorrowCurrent := by
  cases y with
  | mutBorrow ℓ α₀ α p v =>
      cases α with
      | none =>
          right
          simp only [Value.expand]
      | some α =>
          left
          simp only [Value.expand]
          rfl
  | resLoan res ℓ α₀ α p v vis β₀ β f ts =>
      cases res with
      | true =>
          left
          simp only [Value.expand]
          rfl
      | false =>
          right
          cases vis with
          | true => simp only [Value.expand]
          | false =>
              simp only [Value.expand]
              rfl
  | cyclicMutBorrow ℓ β p c' v =>
      right
      cases β with
      | none => simp only [Value.expand]
      | some β =>
          simp only [Value.expand]
          rfl
  | cyclicResLoan vis ℓ β₀ β f ts v =>
      right
      cases vis with
      | true => simp only [Value.expand]
      | false =>
          simp only [Value.expand]
          rfl
  | lit q l =>
      right
      rcases q with _ | ⟨t, vis'⟩
      · simp only [Value.expand]
      · cases vis' with
        | false => simp only [Value.expand]
        | true =>
            simp only [Value.expand]
            split
            · simp only [Value.toBorrowCurrent, Value.toMutOrCyclicBorrow]
            · simp only [Value.toBorrowCurrent, Value.toMutOrCyclicBorrow]
  | mutLoan b' =>
      cases b' with
      | false | true => exact Or.inr (by
          simp only [Value.expand, Value.toBorrowCurrent, Value.toMutOrCyclicBorrow])
  | cyclicMutLoan b' =>
      cases b' with
      | false | true => exact Or.inr (by
          simp only [Value.expand, Value.toBorrowCurrent, Value.toMutOrCyclicBorrow])
  | deadMutBorrow a' =>
      cases a' with
      | none | some => exact Or.inr (by
          simp only [Value.expand, Value.toBorrowCurrent, Value.toMutOrCyclicBorrow])
  | cyclicResBorrow ℓ' b₀' a' =>
      cases a' with
      | none | some => exact Or.inr (by
          simp only [Value.expand, Value.toBorrowCurrent, Value.toMutOrCyclicBorrow])
  | resBorrow r' ℓ' a₀' a' p' ts' b₀' b' =>
      cases r' with
      | true => exact Or.inr (by
          simp only [Value.expand, Value.toBorrowCurrent, Value.toMutOrCyclicBorrow])
      | false =>
          cases b' with
          | none | some => exact Or.inr (by
              simp only [Value.expand, Value.toBorrowCurrent, Value.toMutOrCyclicBorrow])
  | adt T' n' cons' =>
      cases cons' with
      | false | true => exact Or.inr (by
          simp only [Value.expand, Value.toBorrowCurrent, Value.toMutOrCyclicBorrow])
  | var | tuple | virtualMutLoan | fakeMutLoan | shrLoan | shrBorrow | deadShrBorrow
  | activatedResBorrow | activatedResLoan | box | bot | ifThenElse =>
      exact Or.inr (by simp only [Value.expand, Value.toBorrowCurrent, Value.toMutOrCyclicBorrow])

/-- Expansion keeps a mutable borrow a mutable borrow. -/
theorem Value.expand_mutBorrow_shape (s : SymbolId) (c : Bool) (ℓ : LoanId) (α₀ : Lifetime)
    (α : Option Lifetime) (τ_p : BC.Value) (v : Value) :
    ∃ v', (Value.mutBorrow ℓ α₀ α τ_p v).expand s c = .mutBorrow ℓ α₀ α τ_p v' := by
  cases α with
  | none => exact ⟨v, by simp only [Value.expand]⟩
  | some α => exact ⟨v.expand s c, by simp only [Value.expand]⟩

/-- Expansion keeps a cyclic mutable borrow and its retained value. -/
theorem Value.expand_cyclicMutBorrow_shape (s : SymbolId) (c : Bool) (ℓ : LoanId)
    (β : Option Lifetime) (τ_p τ_c : BC.Value) (v : Value) :
    ∃ τ_c', (Value.cyclicMutBorrow ℓ β τ_p τ_c v).expand s c =
      .cyclicMutBorrow ℓ β τ_p τ_c' v := by
  cases β with
  | none => exact ⟨τ_c, by simp only [Value.expand]⟩
  | some β => exact ⟨τ_c.expand s c, by simp only [Value.expand]⟩

/-! ### Live values whose expansion keeps their BC annotations

A hidden mutable loan, a mutable view of a reserved borrow, and a reserved loan
seen as its future all require a dead lifetime that the live part of the
invariant forbids, so expansion does not change their annotations. -/

theorem Value.expand_mutLoan_live {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx}
    {Α : BC.LftSet} {allowDead : Bool} {vis : Bool} {ℓ : LoanId} {α₀ α : Lifetime}
    {τ_f : BC.Value} {τs : List BC.Value}
    (hw : (Value.mutLoan vis ℓ α₀ α τ_f τs).WellFormed D Δ Γ Α allowDead)
    (hl : (Value.mutLoan vis ℓ α₀ α τ_f τs).AllValidLifetimes Γ) (s : SymbolId) (c : Bool) :
    (Value.mutLoan vis ℓ α₀ α τ_f τs).expand s c = .mutLoan vis ℓ α₀ α τ_f τs := by
  cases vis with
  | true => simp only [Value.expand]
  | false =>
      simp only [Value.WellFormed] at hw
      simp only [Value.AllValidLifetimes] at hl
      exact absurd hl.2.1 (hw.2.1 trivial).not_live

theorem Value.expand_resBorrow_live {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx}
    {Α : BC.LftSet} {allowDead : Bool} {res : Bool} {ℓ : LoanId} {α₀ α β₀ : Lifetime}
    {β : Option Lifetime} {τ_p τ_f : BC.Value} {τs : List BC.Value}
    (hw : (Value.resBorrow res ℓ α₀ α τ_p τs β₀ β τ_f).WellFormed D Δ Γ Α allowDead)
    (hl : (Value.resBorrow res ℓ α₀ α τ_p τs β₀ β τ_f).AllValidLifetimes Γ)
    (s : SymbolId) (c : Bool) :
    (Value.resBorrow res ℓ α₀ α τ_p τs β₀ β τ_f).expand s c =
      .resBorrow res ℓ α₀ α τ_p τs β₀ β τ_f := by
  cases res with
  | true => simp only [Value.expand]
  | false =>
      simp only [Value.WellFormed] at hw
      simp only [Value.AllValidLifetimes] at hl
      exact absurd hl.2.1 (hw.2.2.2.1 trivial).not_live

theorem Value.expand_resLoan_live {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx}
    {Α : BC.LftSet} {allowDead : Bool} {res : Bool} {ℓ : LoanId} {α₀ : Lifetime}
    {α : Option Lifetime} {τ_p : BC.Value} {v : Value} {vis : Bool} {β₀ : Lifetime}
    {β : Option Lifetime} {τ_f : BC.Value} {τs : List BC.Value}
    (hw : (Value.resLoan res ℓ α₀ α τ_p v vis β₀ β τ_f τs).WellFormed D Δ Γ Α allowDead)
    (hl : (Value.resLoan res ℓ α₀ α τ_p v vis β₀ β τ_f τs).AllValidLifetimes Γ)
    (s : SymbolId) (c : Bool) :
    ∃ v', (Value.resLoan res ℓ α₀ α τ_p v vis β₀ β τ_f τs).expand s c =
      .resLoan res ℓ α₀ α τ_p v' vis β₀ β τ_f τs := by
  cases res with
  | true =>
      simp only [Value.expand]
      exact ⟨_, rfl⟩
  | false =>
      cases vis with
      | true =>
          simp only [Value.expand]
          exact ⟨_, rfl⟩
      | false =>
          simp only [Value.WellFormed] at hw
          simp only [Value.AllValidLifetimes] at hl
          exact absurd hl.2.2.1
            (BC.LftDead.leDead (hw.2.2.2.2.2.2.2.2.1 trivial) hw.2.1).not_live

theorem Value.expand_cyclicResLoan_live {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx}
    {Α : BC.LftSet} {allowDead : Bool} {vis : Bool} {ℓ : LoanId} {β₀ β : Lifetime}
    {τ_f : BC.Value} {τs : List BC.Value} {v : Value}
    (hw : (Value.cyclicResLoan vis ℓ β₀ β τ_f τs v).WellFormed D Δ Γ Α allowDead)
    (hl : (Value.cyclicResLoan vis ℓ β₀ β τ_f τs v).AllValidLifetimes Γ)
    (s : SymbolId) (c : Bool) :
    (Value.cyclicResLoan vis ℓ β₀ β τ_f τs v).expand s c =
      .cyclicResLoan vis ℓ β₀ β τ_f τs v := by
  cases vis with
  | true => simp only [Value.expand]
  | false =>
      simp only [Value.WellFormed] at hw
      simp only [Value.AllValidLifetimes] at hl
      exact absurd hl.2.1 (hw.2.1 trivial).not_live

theorem Env.WellFormedAndLive.read_wellFormed {D : BC.DeclCtx} {Δ : TyVarCtx}
    {Γ : LftCtx} {Ω : Env} (h : Env.WellFormedAndLive D Δ Γ Ω) {π : Path} {v : Value}
    (hr : EnvRead Ω π v) : v.WellFormed D Δ Γ (Ω.alphaAt π) true :=
  Env.wellFormed_read_at h.bindingsWf hr

theorem Env.WellFormedAndLive.read_live {D : BC.DeclCtx} {Δ : TyVarCtx}
    {Γ : LftCtx} {Ω : Env} (h : Env.WellFormedAndLive D Δ Γ Ω) {π : Path} {v : Value}
    (hr : EnvRead Ω π v) : v.AllValidLifetimes Γ := by
  cases hr with
  | base hl hr =>
      obtain ⟨b, hb⟩ := Env.mem_bindings_of_lookup hl
      exact (h.allLive _ hb).read hr

/-! ### Cycles and borrow dependencies -/

theorem Env.ClosedCycles.expand {Ω : Env} (h : Ω.ClosedCycles) (s : SymbolId) (c : Bool) :
    (Ω.expand s c).ClosedCycles := by
  refine ⟨?_, ?_⟩
  · intro π_l vis ℓ α τ_f τs hr
    obtain ⟨y, hry, hx⟩ := EnvRead.of_expand hr
    obtain ⟨τ_f₀, τs₀, rfl⟩ : ∃ τ_f₀ τs₀, y = .cyclicMutLoan vis ℓ α τ_f₀ τs₀ := by
      rcases hx with hx | rfl
      · exact Value.expand_eq_cyclicMutLoan hx.symm
      · exact ⟨τ_f, τs, rfl⟩
    obtain ⟨π_b, β, τ_p, τ_c, v_c, hrb, hp⟩ := h.1 hry
    obtain ⟨x, hrx, hxe⟩ := EnvRead.expand (s := s) (c := c) hrb
    rcases hxe with rfl | rfl
    · obtain ⟨τ_c', he⟩ := Value.expand_cyclicMutBorrow_shape s c ℓ β τ_p τ_c v_c
      rw [he] at hrx
      exact ⟨π_b, β, τ_p, τ_c', v_c, hrx, hp⟩
    · exact ⟨π_b, β, τ_p, τ_c, v_c, hrx, hp⟩
  · intro π_b ℓ β₀ β_b τ_b τ_p τs hr
    obtain ⟨y, hry, hx⟩ := EnvRead.of_expand hr
    obtain ⟨τ_p₀, τs₀, rfl⟩ : ∃ τ_p₀ τs₀, y = .cyclicResBorrow ℓ β₀ β_b τ_b τ_p₀ τs₀ := by
      rcases hx with hx | rfl
      · exact Value.expand_eq_cyclicResBorrow hx.symm
      · exact ⟨τ_p, τs, rfl⟩
    obtain ⟨π_l, vis, β, τ_f, τs', v_c, hrl, hp⟩ := h.2 hry
    obtain ⟨x, hrx, hxe⟩ := EnvRead.expand (s := s) (c := c) hrl
    rcases hxe with rfl | rfl
    · cases vis with
      | true =>
          refine ⟨π_l, true, β, τ_f, τs', v_c, ?_, hp⟩
          simpa only [Value.expand] using hrx
      | false =>
          refine ⟨π_l, false, β, τ_f.expand s c, τs'.map (BC.Value.expand s c),
            v_c, ?_, hp⟩
          simpa only [Value.expand] using hrx
    · exact ⟨π_l, vis, β, τ_f, τs', v_c, hrx, hp⟩

/-- Every expanded dependency edge is an original edge of the same weight. -/
theorem DirectBorrowDep.of_expand {s : SymbolId} {c : Bool} {Ω : Env}
    {ℓ ℓ' : LoanId} {n : Nat} (h : DirectBorrowDep (Ω.expand s c) ℓ ℓ' n) :
    DirectBorrowDep Ω ℓ ℓ' n := by
  cases h with
  | borrow hr hb hrd hid hn =>
      obtain ⟨y, hry, hx⟩ := EnvRead.of_expand hr
      rcases hx with rfl | rfl
      · rcases Value.toBorrowCurrent_expand s c y with hc | hc
        · rw [hc] at hb
          obtain ⟨⟨ℓ₀, w⟩, hb₀, he⟩ := Option.map_eq_some_iff.mp hb
          simp only [Prod.mk.injEq] at he
          obtain ⟨rfl, rfl⟩ := he
          obtain ⟨y', hry', hx'⟩ := Read.of_expand hrd
          refine .borrow hry hb₀ hry' ?_ hn
          rcases hx' with rfl | rfl
          · rwa [Value.mutBorrowId_expand] at hid
          · exact hid
        · rw [hc] at hb
          exact .borrow hry hb hrd hid hn
      · exact .borrow hry hb hrd hid hn
  | loan hr hb hrd hid hn =>
      obtain ⟨y, hry, hx⟩ := EnvRead.of_expand hr
      rcases hx with rfl | rfl
      · rcases Value.toBorrowCurrent_expand s c y with hc | hc
        · rw [hc] at hb
          obtain ⟨⟨ℓ₀, w⟩, hb₀, he⟩ := Option.map_eq_some_iff.mp hb
          simp only [Prod.mk.injEq] at he
          obtain ⟨rfl, rfl⟩ := he
          obtain ⟨y', hry', hx'⟩ := Read.of_expand hrd
          refine .loan hry hb₀ hry' ?_ hn
          rcases hx' with rfl | rfl
          · rwa [Value.toMutOrCyclicLoan_expand] at hid
          · exact hid
        · rw [hc] at hb
          exact .loan hry hb hrd hid hn
      · exact .loan hry hb hrd hid hn

theorem BorrowDep.of_expand {s : SymbolId} {c : Bool} {Ω : Env}
    {ℓ ℓ' : LoanId} {n : Nat} (h : BorrowDep (Ω.expand s c) ℓ ℓ' n) :
    BorrowDep Ω ℓ ℓ' n := by
  induction h with
  | single h => exact .single h.of_expand
  | trans hn _ _ ih₀ ih₁ => exact .trans hn ih₀ ih₁

/-! ### The simulation invariant -/

/-- The identifiers of the value read in an expanded environment are those of
    the value read in the original environment at the same path. -/
theorem EnvRead.of_expand_ids {s : SymbolId} {c : Bool} {Ω : Env} {π : Path} {x : Value}
    (hr : EnvRead (Ω.expand s c) π x) :
    ∃ y, EnvRead Ω π y ∧ y.loanId = x.loanId ∧ y.mutBorrowId = x.mutBorrowId := by
  obtain ⟨y, hry, hx⟩ := EnvRead.of_expand hr
  rcases hx with rfl | rfl
  · exact ⟨_, hry, (Value.loanId_expand s c _).symm, (Value.mutBorrowId_expand s c _).symm⟩
  · exact ⟨_, hry, rfl, rfl⟩

/-- An annotated literal read in an expanded environment comes from a literal
    annotated by the same symbol, with the same concrete value. -/
theorem EnvRead.of_expand_lit {s : SymbolId} {c : Bool} {Ω : Env} {π : Path}
    {s' : SymbolId} {vis : Bool} {l : Literal}
    (hr : EnvRead (Ω.expand s c) π (.lit (some (s', vis)) l)) :
    ∃ vis₀ l₀, EnvRead Ω π (.lit (some (s', vis₀)) l₀) ∧ l₀.lit = l.lit := by
  obtain ⟨y, hry, hx⟩ := EnvRead.of_expand hr
  rcases hx with hx | rfl
  · obtain ⟨vis₀, l₀, rfl, hl⟩ := Value.expand_eq_lit_some hx.symm
    exact ⟨vis₀, l₀, hry, hl⟩
  · exact ⟨vis, l, hry, rfl⟩

/-- Below a child that expansion does not visit, the expanded environment reads
    exactly what the original one does. -/
theorem EnvRead.expand_eq_under {s : SymbolId} {c : Bool} {Ω : Env} {π_b π_l : Path}
    {w y x : Value} {e : PathElem} (hw : EnvRead Ω π_b w)
    (hhid : (w.expand s c).childAt e = w.childAt e)
    (hp : Path.IsPrefix (π_b ++ [e]) π_l)
    (hy : EnvRead Ω π_l y) (hx : EnvRead (Ω.expand s c) π_l x) : x = y := by
  obtain ⟨hpos, R, hR⟩ := hp
  cases π_b with
  | mk pos₀ projs₀ =>
      cases π_l with
      | mk pos projs =>
          change pos₀ = pos at hpos
          change (projs₀ ++ [e]) ++ R = projs at hR
          subst hpos
          subst hR
          have hsplit : (projs₀ ++ [e]) ++ R = projs₀ ++ (e :: R) := by
            simp only [List.append_assoc, List.cons_append, List.nil_append]
          rw [hsplit] at hx hy
          obtain ⟨w', hw', hr'⟩ := EnvRead.split hx
          obtain ⟨w₀, hw₀, hr₀⟩ := EnvRead.split hy
          have hw₀w : w₀ = w := EnvRead.det hw₀ hw
          subst hw₀w
          obtain ⟨w'', hw'', hrel⟩ := EnvRead.of_expand hw'
          have hw''w : w'' = w₀ := EnvRead.det hw'' hw
          subst hw''w
          have hchild : w'.childAt e = w''.childAt e := by
            rcases hrel with rfl | rfl
            · exact hhid
            · rfl
          obtain ⟨u, hu, hux⟩ := Read.cons_iff.mp hr'
          rw [hchild] at hu
          exact (Read.cons_iff.mpr ⟨u, hu, hux⟩).det hr₀

/-- A conditional read in an expanded environment comes from a conditional with
    the same guard and selected branch. -/
theorem EnvRead.of_expand_ite {s : SymbolId} {c : Bool} {Ω : Env} {π : Path}
    {s' : SymbolId} {b : Bool} {w : Value} {τ : BC.Value}
    (hr : EnvRead (Ω.expand s c) π (.ifThenElse s' b w τ)) :
    ∃ w₀ τ₀, EnvRead Ω π (.ifThenElse s' b w₀ τ₀) := by
  obtain ⟨y, hry, hx⟩ := EnvRead.of_expand hr
  rcases hx with hx | rfl
  · obtain ⟨w₀, τ₀, rfl⟩ := Value.expand_eq_ifThenElse hx.symm
    exact ⟨w₀, τ₀, hry⟩
  · exact ⟨w, τ, hry⟩

end BorrowCheck.LLBCA

end
