/-
  Symbolic expansion and the simulation invariant (doc/Proofs/llbca.typ,
  Eval-Switch-Symbolic). Expansion keeps every path and every loan and borrow
  identifier, so the structural parts of the invariant are transported along
  the identity on paths; its typing parts are blocked, see
  `Env.SimInvariant.expand`.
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
  | resBorrow b' =>
      cases b' with
      | false | true => simp only [Value.expand, reduceCtorEq] at h
  | cyclicResLoan b' =>
      cases b' with
      | false | true => simp only [Value.expand, reduceCtorEq] at h
  | resLoan r' ℓ' a₀' a' p' w' vis' =>
      cases r' with
      | true => simp only [Value.expand, reduceCtorEq] at h
      | false =>
          cases vis' with
          | false | true => simp only [Value.expand, reduceCtorEq] at h
  | adt T' n' cons' =>
      cases cons' with
      | false | true => simp only [Value.expand, reduceCtorEq] at h
  | var | tuple | mutBorrow | deadMutBorrow | cyclicMutBorrow | virtualMutLoan
  | fakeMutLoan | shrLoan | shrBorrow | deadShrBorrow | activatedResBorrow
  | cyclicResBorrow | activatedResLoan | box | bot | ifThenElse =>
      simp only [Value.expand, reduceCtorEq] at h

/-- Inversion of an expanded mutable borrow. -/
theorem Value.expand_eq_mutBorrow {s : SymbolId} {c : Bool} {y : Value}
    {ℓ : LoanId} {α₀ : Lifetime} {α : Option Lifetime} {τ_p : BC.Value} {v : Value}
    (h : y.expand s c = .mutBorrow ℓ α₀ α τ_p v) :
    ∃ v₀, y = .mutBorrow ℓ α₀ α τ_p v₀ := by
  cases y with
  | mutBorrow ℓ' α₀' α' p w =>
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
  | resBorrow b' =>
      cases b' with
      | false | true => simp only [Value.expand, reduceCtorEq] at h
  | cyclicResLoan b' =>
      cases b' with
      | false | true => simp only [Value.expand, reduceCtorEq] at h
  | resLoan r' ℓ' a₀' a' p' w' vis' =>
      cases r' with
      | true => simp only [Value.expand, reduceCtorEq] at h
      | false =>
          cases vis' with
          | false | true => simp only [Value.expand, reduceCtorEq] at h
  | adt T' n' cons' =>
      cases cons' with
      | false | true => simp only [Value.expand, reduceCtorEq] at h
  | var | tuple | deadMutBorrow | cyclicMutBorrow | virtualMutLoan | fakeMutLoan | shrLoan
  | shrBorrow | deadShrBorrow | activatedResBorrow | cyclicResBorrow | activatedResLoan
  | box | bot | ifThenElse =>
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
  | resLoan r' ℓ' a₀' a' p' w' vis' =>
      cases r' with
      | true => simp only [Value.expand, reduceCtorEq] at h
      | false =>
          cases vis' with
          | false | true => simp only [Value.expand, reduceCtorEq] at h
  | adt T' n' cons' =>
      cases cons' with
      | false | true => simp only [Value.expand, reduceCtorEq] at h
  | var | tuple | mutBorrow | deadMutBorrow | cyclicMutBorrow | virtualMutLoan
  | fakeMutLoan | shrLoan | shrBorrow | deadShrBorrow | activatedResBorrow
  | cyclicResBorrow | activatedResLoan | box | bot | ifThenElse =>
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
  | resBorrow b' =>
      cases b' with
      | false | true => simp only [Value.expand, reduceCtorEq] at h
  | cyclicResLoan b' =>
      cases b' with
      | false | true => simp only [Value.expand, reduceCtorEq] at h
  | adt T' n' cons' =>
      cases cons' with
      | false | true => simp only [Value.expand, reduceCtorEq] at h
  | var | tuple | mutBorrow | deadMutBorrow | cyclicMutBorrow | virtualMutLoan
  | fakeMutLoan | shrLoan | shrBorrow | deadShrBorrow | activatedResBorrow
  | cyclicResBorrow | activatedResLoan | box | bot | ifThenElse =>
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
  | resBorrow b' =>
      cases b' with
      | false | true => simp only [Value.expand, reduceCtorEq] at h
  | cyclicResLoan b' =>
      cases b' with
      | false | true => simp only [Value.expand, reduceCtorEq] at h
  | resLoan r' ℓ' a₀' a' p' w' vis' =>
      cases r' with
      | true => simp only [Value.expand, reduceCtorEq] at h
      | false =>
          cases vis' with
          | false | true => simp only [Value.expand, reduceCtorEq] at h
  | adt T' n' cons' =>
      cases cons' with
      | false | true => simp only [Value.expand, reduceCtorEq] at h
  | var | tuple | mutBorrow | deadMutBorrow | cyclicMutBorrow | virtualMutLoan
  | fakeMutLoan | shrLoan | shrBorrow | deadShrBorrow | activatedResBorrow
  | cyclicResBorrow | activatedResLoan | box | bot | ifThenElse =>
      simp only [Value.expand, reduceCtorEq] at h

/-- Inversion of an expanded cyclic reserved borrow. -/
theorem Value.expand_eq_cyclicResBorrow {s : SymbolId} {c : Bool} {y : Value}
    {ℓ : LoanId} {β₀ : Lifetime} {β : Option Lifetime} {τ_f τ_p : BC.Value}
    {τs : List BC.Value}
    (h : y.expand s c = .cyclicResBorrow ℓ β₀ β τ_f τ_p τs) :
    ∃ τ_p₀ τs₀, y = .cyclicResBorrow ℓ β₀ β τ_f τ_p₀ τs₀ := by
  cases y with
  | cyclicResBorrow ℓ' β₀' β' f p ts =>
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
  | resBorrow b' =>
      cases b' with
      | false | true => simp only [Value.expand, reduceCtorEq] at h
  | cyclicResLoan b' =>
      cases b' with
      | false | true => simp only [Value.expand, reduceCtorEq] at h
  | resLoan r' ℓ' a₀' a' p' w' vis' =>
      cases r' with
      | true => simp only [Value.expand, reduceCtorEq] at h
      | false =>
          cases vis' with
          | false | true => simp only [Value.expand, reduceCtorEq] at h
  | adt T' n' cons' =>
      cases cons' with
      | false | true => simp only [Value.expand, reduceCtorEq] at h
  | var | tuple | mutBorrow | deadMutBorrow | cyclicMutBorrow | virtualMutLoan
  | fakeMutLoan | shrLoan | shrBorrow | deadShrBorrow | activatedResBorrow
  | activatedResLoan | box | bot | ifThenElse =>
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
  | resBorrow b' =>
      cases b' with
      | false | true => simp only [Value.expand, reduceCtorEq] at h
  | cyclicResLoan b' =>
      cases b' with
      | false | true => simp only [Value.expand, reduceCtorEq] at h
  | resLoan r' ℓ' a₀' a' p' w' vis' =>
      cases r' with
      | true => simp only [Value.expand, reduceCtorEq] at h
      | false =>
          cases vis' with
          | false | true => simp only [Value.expand, reduceCtorEq] at h
  | adt T' n' cons' =>
      cases cons' with
      | false | true => simp only [Value.expand, reduceCtorEq] at h
  | var | tuple | mutBorrow | deadMutBorrow | cyclicMutBorrow | virtualMutLoan
  | fakeMutLoan | shrLoan | shrBorrow | deadShrBorrow | activatedResBorrow
  | cyclicResBorrow | activatedResLoan | box | bot | ifThenElse =>
      simp only [Value.expand, reduceCtorEq] at h

/-- Inversion of an expanded cyclic mutable borrow: its retained value is kept. -/
theorem Value.expand_eq_cyclicMutBorrow {s : SymbolId} {c : Bool} {y : Value}
    {ℓ : LoanId} {β : Option Lifetime} {τ_p τ_c : BC.Value} {v : Value}
    (h : y.expand s c = .cyclicMutBorrow ℓ β τ_p τ_c v) :
    ∃ τ_c₀, y = .cyclicMutBorrow ℓ β τ_p τ_c₀ v := by
  cases y with
  | cyclicMutBorrow ℓ' β' p c' w =>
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
  | resBorrow b' =>
      cases b' with
      | false | true => simp only [Value.expand, reduceCtorEq] at h
  | cyclicResLoan b' =>
      cases b' with
      | false | true => simp only [Value.expand, reduceCtorEq] at h
  | resLoan r' ℓ' a₀' a' p' w' vis' =>
      cases r' with
      | true => simp only [Value.expand, reduceCtorEq] at h
      | false =>
          cases vis' with
          | false | true => simp only [Value.expand, reduceCtorEq] at h
  | adt T' n' cons' =>
      cases cons' with
      | false | true => simp only [Value.expand, reduceCtorEq] at h
  | var | tuple | mutBorrow | deadMutBorrow | virtualMutLoan | fakeMutLoan | shrLoan
  | shrBorrow | deadShrBorrow | activatedResBorrow | cyclicResBorrow | activatedResLoan
  | box | bot | ifThenElse =>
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
  | resBorrow b' =>
      cases b' with
      | false | true => simp only [Value.expand, reduceCtorEq] at h
  | resLoan r' ℓ' a₀' a' p' w' vis' =>
      cases r' with
      | true => simp only [Value.expand, reduceCtorEq] at h
      | false =>
          cases vis' with
          | false | true => simp only [Value.expand, reduceCtorEq] at h
  | adt T' n' cons' =>
      cases cons' with
      | false | true => simp only [Value.expand, reduceCtorEq] at h
  | var | tuple | mutBorrow | deadMutBorrow | cyclicMutBorrow | virtualMutLoan
  | fakeMutLoan | shrLoan | shrBorrow | deadShrBorrow | activatedResBorrow
  | cyclicResBorrow | activatedResLoan | box | bot | ifThenElse =>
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
  | resBorrow b' =>
      cases b' with
      | false | true => simp only [Value.expand, Value.loanId]
  | cyclicResLoan b' =>
      cases b' with
      | false | true => simp only [Value.expand, Value.loanId]
  | resLoan r' ℓ' a₀' a' p' w' vis' =>
      cases r' with
      | true => simp only [Value.expand, Value.loanId]
      | false =>
          cases vis' with
          | false | true => simp only [Value.expand, Value.loanId]
  | adt T' n' cons' =>
      cases cons' with
      | false | true => simp only [Value.expand, Value.loanId]
  | var | tuple | mutBorrow | deadMutBorrow | cyclicMutBorrow | virtualMutLoan
  | fakeMutLoan | shrLoan | shrBorrow | deadShrBorrow | activatedResBorrow
  | cyclicResBorrow | activatedResLoan | box | bot | ifThenElse =>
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
  | resBorrow b' =>
      cases b' with
      | false | true => simp only [Value.expand, Value.mutBorrowId]
  | cyclicResLoan b' =>
      cases b' with
      | false | true => simp only [Value.expand, Value.mutBorrowId]
  | resLoan r' ℓ' a₀' a' p' w' vis' =>
      cases r' with
      | true => simp only [Value.expand, Value.mutBorrowId]
      | false =>
          cases vis' with
          | false | true => simp only [Value.expand, Value.mutBorrowId]
  | adt T' n' cons' =>
      cases cons' with
      | false | true => simp only [Value.expand, Value.mutBorrowId]
  | var | tuple | mutBorrow | deadMutBorrow | cyclicMutBorrow | virtualMutLoan
  | fakeMutLoan | shrLoan | shrBorrow | deadShrBorrow | activatedResBorrow
  | cyclicResBorrow | activatedResLoan | box | bot | ifThenElse =>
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
  | resBorrow b' =>
      cases b' with
      | false | true => simp only [Value.expand, Value.toMutOrCyclicLoan]
  | cyclicResLoan b' =>
      cases b' with
      | false | true => simp only [Value.expand, Value.toMutOrCyclicLoan]
  | resLoan r' ℓ' a₀' a' p' w' vis' =>
      cases r' with
      | true => simp only [Value.expand, Value.toMutOrCyclicLoan]
      | false =>
          cases vis' with
          | false | true => simp only [Value.expand, Value.toMutOrCyclicLoan]
  | adt T' n' cons' =>
      cases cons' with
      | false | true => simp only [Value.expand, Value.toMutOrCyclicLoan]
  | var | tuple | mutBorrow | deadMutBorrow | cyclicMutBorrow | virtualMutLoan
  | fakeMutLoan | shrLoan | shrBorrow | deadShrBorrow | activatedResBorrow
  | cyclicResBorrow | activatedResLoan | box | bot | ifThenElse =>
      simp only [Value.expand, Value.toMutOrCyclicLoan]

theorem Value.toBorrowCurrent_expand (s : SymbolId) (c : Bool) (y : Value) :
    (y.expand s c).toBorrowCurrent =
      y.toBorrowCurrent.map (fun p => (p.1, p.2.expand s c)) ∨
    (y.expand s c).toBorrowCurrent = y.toBorrowCurrent := by
  cases y with
  | mutBorrow ℓ α₀ α p v =>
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
  | resBorrow b' =>
      cases b' with
      | false | true => exact Or.inr (by
          simp only [Value.expand, Value.toBorrowCurrent, Value.toMutOrCyclicBorrow])
  | adt T' n' cons' =>
      cases cons' with
      | false | true => exact Or.inr (by
          simp only [Value.expand, Value.toBorrowCurrent, Value.toMutOrCyclicBorrow])
  | var | tuple | deadMutBorrow | virtualMutLoan | fakeMutLoan | shrLoan | shrBorrow
  | deadShrBorrow | activatedResBorrow | cyclicResBorrow | activatedResLoan | box | bot
  | ifThenElse =>
      exact Or.inr (by simp only [Value.expand, Value.toBorrowCurrent, Value.toMutOrCyclicBorrow])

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
    · refine ⟨π_b, β, τ_p, τ_c.expand s c, v_c, ?_, hp⟩
      simpa only [Value.expand] using hrx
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

/-- **Expansion preserves environment well-formedness and liveness**, except for
    the typing obligations marked `TODO(symbolic-switch-expand-invariant)`.
    Expansion keeps every path, every loan and borrow identifier, the annotated
    literals it does not expand, and the conditionals; the live part of the
    invariant guarantees that the BC annotations linking mutable and reserved
    loans to their borrows are unchanged. -/
theorem Env.WellFormedAndLive.expand {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx}
    {Ω : Env} (hwal : Env.WellFormedAndLive D Δ Γ Ω) (hcc : Ω.ClosedCycles)
    (s : SymbolId) (c : Bool) :
    Env.WellFormedAndLive D Δ Γ (Ω.expand s c) where
  declsWf := hwal.declsWf
  tyVarsWf := hwal.tyVarsWf
  bindingsWf := by
    /- TODO(symbolic-switch-expand-invariant): `Value.WellFormed` of the expanded
       named current-frame bindings. Two obstacles (see `Env.SimInvariant.expand`):
       (a) a cyclic mutable borrow's current type `τ_c` is expanded but its
       retained value is not, while `Value.WellFormed` requires
       `HasType v τ_c` (counterexample A); (b) the current and initial views of
       a shared borrow are both expanded, and `BC.SharedSubtype τ₀ τ` survives
       only if every `symbolic s τ_lit` they contain admits `c`
       (`Subtype-Symbolic-Elim` to `lit (val (bool ¬c))` does not); this holds in
       reachable states through `sbToSl` and tag agreement, but is not proved. -/
    sorry
  mlToMb := by
    intro π_l vis ℓ α_l₀ α_l τ_f τs hr
    obtain ⟨y, hry, hx⟩ := EnvRead.of_expand hr
    obtain ⟨τ_f₀, τs₀, rfl⟩ : ∃ τ_f₀ τs₀, y = .mutLoan vis ℓ α_l₀ α_l τ_f₀ τs₀ := by
      rcases hx with hx | rfl
      · exact Value.expand_eq_mutLoan hx.symm
      · exact ⟨τ_f, τs, rfl⟩
    have hself := Value.expand_mutLoan_live (hwal.read_wellFormed hry)
      (hwal.read_live hry) s c
    have heq : Value.mutLoan vis ℓ α_l₀ α_l τ_f τs = .mutLoan vis ℓ α_l₀ α_l τ_f₀ τs₀ := by
      rcases hx with hx | hx
      · rw [hx, hself]
      · exact hx
    simp only [Value.mutLoan.injEq, true_and] at heq
    obtain ⟨rfl, rfl⟩ := heq
    obtain ⟨π_b, α_b₀, α_b, τ_p, v_cur, hrb, hrel⟩ := hwal.mlToMb hry
    obtain ⟨x, hrx, hxe⟩ := EnvRead.expand (s := s) (c := c) hrb
    rcases hxe with rfl | rfl
    · refine ⟨π_b, α_b₀, α_b, τ_p, v_cur.expand s c, ?_, hrel⟩
      simpa only [Value.expand] using hrx
    · exact ⟨π_b, α_b₀, α_b, τ_p, v_cur, hrx, hrel⟩
  mbToMl := by
    intro π_b ℓ α_b₀ α_b τ_p v_cur hr
    obtain ⟨y, hry, hx⟩ := EnvRead.of_expand hr
    obtain ⟨v₀, rfl⟩ : ∃ v₀, y = .mutBorrow ℓ α_b₀ α_b τ_p v₀ := by
      rcases hx with hx | rfl
      · exact Value.expand_eq_mutBorrow hx.symm
      · exact ⟨v_cur, rfl⟩
    obtain ⟨π_l, vis, α_l₀, α_l, τ_f, τs, hrl, hrel⟩ := hwal.mbToMl hry
    obtain ⟨x, hrx, hxe⟩ := EnvRead.expand (s := s) (c := c) hrl
    have hself := Value.expand_mutLoan_live (hwal.read_wellFormed hrl)
      (hwal.read_live hrl) s c
    have hx' : x = .mutLoan vis ℓ α_l₀ α_l τ_f τs := by
      rcases hxe with hxe | hxe
      · rw [hxe, hself]
      · exact hxe
    subst hx'
    exact ⟨π_l, vis, α_l₀, α_l, τ_f, τs, hrx, hrel⟩
  cmlToCmb := by
    intro π_l vis ℓ α τ_f τs hr
    obtain ⟨y, hry, hx⟩ := EnvRead.of_expand hr
    obtain ⟨τ_f₀, τs₀, rfl⟩ : ∃ τ_f₀ τs₀, y = .cyclicMutLoan vis ℓ α τ_f₀ τs₀ := by
      rcases hx with hx | rfl
      · exact Value.expand_eq_cyclicMutLoan hx.symm
      · exact ⟨τ_f, τs, rfl⟩
    obtain ⟨π_c, β_c, τ_pc, τ_cc, v_cc, hrc, hpc⟩ := hcc.1 hry
    have hsame := EnvRead.expand_eq_under hrc (by simp only [Value.expand]; rfl) hpc hry hr
    simp only [Value.cyclicMutLoan.injEq, true_and] at hsame
    obtain ⟨rfl, rfl⟩ := hsame
    obtain ⟨π_b, β, τ_p, τ_c, v_c, hrb, hty⟩ := hwal.cmlToCmb hry
    obtain ⟨x, hrx, hxe⟩ := EnvRead.expand (s := s) (c := c) hrb
    rcases hxe with rfl | rfl
    · refine ⟨π_b, β, τ_p, τ_c.expand s c, v_c, ?_, hty⟩
      simpa only [Value.expand] using hrx
    · exact ⟨π_b, β, τ_p, τ_c, v_c, hrx, hty⟩
  cmbToCml := by
    intro π_b ℓ β τ_p τ_c v_c hr
    obtain ⟨y, hry, hx⟩ := EnvRead.of_expand hr
    obtain ⟨τ_c₀, rfl⟩ : ∃ τ_c₀, y = .cyclicMutBorrow ℓ β τ_p τ_c₀ v_c := by
      rcases hx with hx | rfl
      · exact Value.expand_eq_cyclicMutBorrow hx.symm
      · exact ⟨τ_c, rfl⟩
    obtain ⟨π_l, vis, α, τ_f, τs, hrl, hty⟩ := hwal.cmbToCml hry
    obtain ⟨π_c, β_c, τ_pc, τ_cc, v_cc, hrc, hpc⟩ := hcc.1 hrl
    obtain ⟨x, hrx, -⟩ := EnvRead.expand (s := s) (c := c) hrl
    have hsame := EnvRead.expand_eq_under hrc (by simp only [Value.expand]; rfl) hpc hrl hrx
    subst hsame
    exact ⟨π_l, vis, α, τ_f, τs, hrx, hty⟩
  rlToRb := by
    intro π_l res vis ℓ α₀ β₀ β_l α_l τ_p_l τ_f_l τ_s_l v_c hr
    obtain ⟨y, hry, hx⟩ := EnvRead.of_expand hr
    obtain ⟨v₀, τ_f₀, τs₀, rfl⟩ : ∃ v₀ τ_f₀ τs₀,
        y = .resLoan res ℓ α₀ α_l τ_p_l v₀ vis β₀ β_l τ_f₀ τs₀ := by
      rcases hx with hx | rfl
      · exact Value.expand_eq_resLoan hx.symm
      · exact ⟨v_c, τ_f_l, τ_s_l, rfl⟩
    obtain ⟨v', hself⟩ := Value.expand_resLoan_live (hwal.read_wellFormed hry)
      (hwal.read_live hry) s c
    have heq : τ_f_l = τ_f₀ ∧ τ_s_l = τs₀ := by
      rcases hx with hx | hx
      · rw [hself] at hx
        simp only [Value.resLoan.injEq] at hx
        exact ⟨hx.2.2.2.2.2.2.2.2.2.1, hx.2.2.2.2.2.2.2.2.2.2⟩
      · simp only [Value.resLoan.injEq] at hx
        exact ⟨hx.2.2.2.2.2.2.2.2.2.1, hx.2.2.2.2.2.2.2.2.2.2⟩
    obtain ⟨rfl, rfl⟩ := heq
    obtain ⟨π_b, res_b, α_b, β_b, τ_p_b, τ_f_b, τ_s_b, hrb, hp, hf⟩ := hwal.rlToRb hry
    obtain ⟨x, hrx, hxe⟩ := EnvRead.expand (s := s) (c := c) hrb
    have hselfb := Value.expand_resBorrow_live (hwal.read_wellFormed hrb)
      (hwal.read_live hrb) s c
    have hx' : x = .resBorrow res_b ℓ α₀ α_b τ_p_b τ_s_b β₀ β_b τ_f_b := by
      rcases hxe with hxe | hxe
      · rw [hxe, hselfb]
      · exact hxe
    subst hx'
    exact ⟨π_b, res_b, α_b, β_b, τ_p_b, τ_f_b, τ_s_b, hrx, hp, hf⟩
  rbToRl := by
    intro π_b res_b ℓ α₀ α_b β₀ β_b τ_p_b τ_f_b τ_s_b hr
    obtain ⟨y, hry, hx⟩ := EnvRead.of_expand hr
    obtain ⟨τ_p₀, τs₀, rfl⟩ : ∃ τ_p₀ τs₀,
        y = .resBorrow res_b ℓ α₀ α_b τ_p₀ τs₀ β₀ β_b τ_f_b := by
      rcases hx with hx | rfl
      · exact Value.expand_eq_resBorrow hx.symm
      · exact ⟨τ_p_b, τ_s_b, rfl⟩
    have hself := Value.expand_resBorrow_live (hwal.read_wellFormed hry)
      (hwal.read_live hry) s c
    have heq : τ_p_b = τ_p₀ ∧ τ_s_b = τs₀ := by
      rcases hx with hx | hx
      · rw [hself] at hx
        simp only [Value.resBorrow.injEq] at hx
        exact ⟨hx.2.2.2.2.1, hx.2.2.2.2.2.1⟩
      · simp only [Value.resBorrow.injEq] at hx
        exact ⟨hx.2.2.2.2.1, hx.2.2.2.2.2.1⟩
    obtain ⟨rfl, rfl⟩ := heq
    obtain ⟨π_l, res, vis, α_l, β_l, τ_p_l, τ_f_l, τ_s_l, v_c, hrl, hp, hf⟩ :=
      hwal.rbToRl hry
    obtain ⟨x, hrx, hxe⟩ := EnvRead.expand (s := s) (c := c) hrl
    obtain ⟨v', hselfl⟩ := Value.expand_resLoan_live (hwal.read_wellFormed hrl)
      (hwal.read_live hrl) s c
    rcases hxe with rfl | rfl
    · rw [hselfl] at hrx
      exact ⟨π_l, res, vis, α_l, β_l, τ_p_l, τ_f_l, τ_s_l, v', hrx, hp, hf⟩
    · exact ⟨π_l, res, vis, α_l, β_l, τ_p_l, τ_f_l, τ_s_l, v_c, hrx, hp, hf⟩
  crlToCrb := by
    intro π_l vis ℓ β₀ β_l τ_f_l τ_s_l v_c hr
    obtain ⟨y, hry, hx⟩ := EnvRead.of_expand hr
    obtain ⟨τ_f₀, τs₀, rfl⟩ : ∃ τ_f₀ τs₀,
        y = .cyclicResLoan vis ℓ β₀ β_l τ_f₀ τs₀ v_c := by
      rcases hx with hx | rfl
      · exact Value.expand_eq_cyclicResLoan hx.symm
      · exact ⟨τ_f_l, τ_s_l, rfl⟩
    have hself := Value.expand_cyclicResLoan_live (hwal.read_wellFormed hry)
      (hwal.read_live hry) s c
    have heq : τ_f_l = τ_f₀ ∧ τ_s_l = τs₀ := by
      rcases hx with hx | hx
      · rw [hself] at hx
        simp only [Value.cyclicResLoan.injEq] at hx
        exact ⟨hx.2.2.2.2.1, hx.2.2.2.2.2.1⟩
      · simp only [Value.cyclicResLoan.injEq] at hx
        exact ⟨hx.2.2.2.2.1, hx.2.2.2.2.2.1⟩
    obtain ⟨rfl, rfl⟩ := heq
    obtain ⟨π_b, β_b, τ_f_b, τ_p, τ_s_b, hrb, hty, hsub⟩ := hwal.crlToCrb hry
    obtain ⟨π_c, vis_c, β_c, τ_fc, τs_c, v_cc, hrc, hpc⟩ := hcc.2 hrb
    obtain ⟨x, hrx, -⟩ := EnvRead.expand (s := s) (c := c) hrb
    have hhid := Value.expand_cyclicResLoan_live (hwal.read_wellFormed hrc)
      (hwal.read_live hrc) s c
    have hsame := EnvRead.expand_eq_under hrc (by rw [hhid]) hpc hrb hrx
    subst hsame
    exact ⟨π_b, β_b, τ_f_b, τ_p, τ_s_b, hrx, hty, hsub⟩
  crbToCrl := by
    intro π_b ℓ β₀ β_b τ_f_b τ_p τ_s_b hr
    obtain ⟨y, hry, hx⟩ := EnvRead.of_expand hr
    obtain ⟨τ_p₀, τs₀, rfl⟩ : ∃ τ_p₀ τs₀,
        y = .cyclicResBorrow ℓ β₀ β_b τ_f_b τ_p₀ τs₀ := by
      rcases hx with hx | rfl
      · exact Value.expand_eq_cyclicResBorrow hx.symm
      · exact ⟨τ_p, τ_s_b, rfl⟩
    obtain ⟨π_c, vis_c, β_c, τ_fc, τs_c, v_cc, hrc, hpc⟩ := hcc.2 hry
    have hhid := Value.expand_cyclicResLoan_live (hwal.read_wellFormed hrc)
      (hwal.read_live hrc) s c
    have hsame := EnvRead.expand_eq_under hrc (by rw [hhid]) hpc hry hr
    simp only [Value.cyclicResBorrow.injEq, true_and] at hsame
    obtain ⟨rfl, rfl⟩ := hsame
    obtain ⟨π_l, vis, β_l, τ_f_l, τ_s_l, v_c, hrl, hty, hsub⟩ := hwal.crbToCrl hry
    obtain ⟨x, hrx, hxe⟩ := EnvRead.expand (s := s) (c := c) hrl
    have hself := Value.expand_cyclicResLoan_live (hwal.read_wellFormed hrl)
      (hwal.read_live hrl) s c
    have hx' : x = .cyclicResLoan vis ℓ β₀ β_l τ_f_l τ_s_l v_c := by
      rcases hxe with hxe | hxe
      · rw [hxe, hself]
      · exact hxe
    subst hx'
    exact ⟨π_l, vis, β_l, τ_f_l, τ_s_l, v_c, hrx, hty, hsub⟩
  loanUnique := by
    intro π π' ℓ v v' hr hr' hid hid'
    obtain ⟨y, hry, hy, -⟩ := EnvRead.of_expand_ids hr
    obtain ⟨y', hry', hy', -⟩ := EnvRead.of_expand_ids hr'
    exact hwal.loanUnique hry hry' (hy.trans hid) (hy'.trans hid')
  borrowUnique := by
    intro π π' ℓ v v' hr hr' hid hid'
    obtain ⟨y, hry, -, hy⟩ := EnvRead.of_expand_ids hr
    obtain ⟨y', hry', -, hy'⟩ := EnvRead.of_expand_ids hr'
    exact hwal.borrowUnique hry hry' (hy.trans hid) (hy'.trans hid')
  sbToSl := by
    /- TODO(symbolic-switch-expand-invariant): not proved (no counterexample
       known). The shared loan and the place evaluation are transported by paths,
       but either side may be expanded independently (a shared borrow in the
       current frame, its loan in an outer frame or an anonymous binding, or
       conversely), so this needs `SharedSubtypeVT` transport in both mixed
       directions: an unexpanded `(s, true)` literal against an expanded view
       `lit (val (bool c))` (`SharedSubtype-Symbolic-Elim`, using tag agreement),
       and a hidden-tag literal `(s, false)` against an unexpanded view
       `symbolic s τ_lit` (`SharedSubtype-SymbolicSubtype` accepts any
       visibility), plus `PlaceEval` transport and the consistency of the views
       described for `bindingsWf`. -/
    sorry
  symbolicAgreement := by
    intro π π' s' vis vis' l l' hr hr'
    obtain ⟨vis₀, l₀, hr₀, hl₀⟩ := EnvRead.of_expand_lit hr
    obtain ⟨vis₀', l₀', hr₀', hl₀'⟩ := EnvRead.of_expand_lit hr'
    rw [← hl₀, ← hl₀']
    exact hwal.symbolicAgreement hr₀ hr₀'
  symbolicConditionalAgreement := by
    intro π π' s' l vis b v τ hr hr'
    obtain ⟨w₀, τ₀, hr₀⟩ := EnvRead.of_expand_ite hr'
    obtain ⟨vis₀, l₀, hl, hl₀⟩ := EnvRead.of_expand_lit hr
    rw [← hl₀]
    exact hwal.symbolicConditionalAgreement hl hr₀
  conditionalAgreement := by
    intro π π' s' b b' v v' τ τ' hr hr'
    obtain ⟨w₀, τ₀, hr₀⟩ := EnvRead.of_expand_ite hr
    obtain ⟨w₀', τ₀', hr₀'⟩ := EnvRead.of_expand_ite hr'
    exact hwal.conditionalAgreement hr₀ hr₀'
  allLive := by
    intro p hp
    obtain ⟨q, hq, -, hpq⟩ := Env.mem_bindings_expand hp
    rcases hpq with hpq | hpq
    · rw [hpq]
      exact Value.AllValidLifetimes.expand s c q.2 (hwal.allLive q hq)
    · rw [hpq]
      exact hwal.allLive q hq

/-- **Expansion preserves the simulation invariant**, except for the obligations
    marked `TODO(symbolic-switch-expand-invariant)` in
    `Env.WellFormedAndLive.expand` (`bindingsWf`, `sbToSl`).

    Counterexample A (to `bindingsWf`, needs an owner decision on `Value.expand`
    or on `Value.WellFormed`): `Value.expand` expands the current type `τ_c` of
    a cyclic mutable borrow but not its retained value `v`, while
    `Value.WellFormed` of `CMB ℓ β τ_p τ_c v` requires `HasType v τ_c`. Take a
    named current-frame binding `y ↦ CMB ℓ none τ_c τ_c v` whose retained value
    `v` contains `lit (some (s, true)) ⟨false, bool c⟩` where `τ_c` has
    `symbolic s bool` (the cycle being closed through a recursive ADT, so that
    the matching cyclic loan lies inside `v`), next to the switched place.
    After expansion `τ_c` has `lit (val (bool c))` there, and
    `symbolic s bool ≤ lit (val (bool c))` has no derivation. (A dead mutable
    borrow `DMB α τ_p τ_c (some v)` is not affected: `α` is dead, so
    `Subtype-MutableBorrow-Dead-Right` still types `v`.) -/
theorem Env.SimInvariant.expand {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx}
    {Ω : Env} (hinv : Env.SimInvariant D Δ Γ [] Ω) (s : SymbolId) (c : Bool) :
    Env.SimInvariant D Δ Γ [] (Ω.expand s c) := by
  have hwal : Env.WellFormedAndLive D Δ Γ Ω := by
    simpa only [Env.consAnonList_nil] using hinv.core.wellFormedAndLive
  have hcc : Ω.ClosedCycles := by
    simpa only [Env.consAnonList_nil] using hinv.closedCycles
  refine ⟨⟨?_, ?_, ?_⟩, ?_, ?_⟩
  · rw [Env.consAnonList_nil]
    exact hwal.expand hcc s c
  · intro b v hp hb
    subst hb
    exact hinv.core.anonDroppable (Env.mem_bindings_expand_anon hp) rfl
  · intro p hp
    rw [Env.expand_outFrames] at hp
    exact hinv.core.outerFrozen p hp
  · have h := hinv.closedCycles
    rw [Env.consAnonList_nil] at h ⊢
    exact h.expand s c
  · have h : (Env.consAnonList [] Ω).BorrowDepAcyclic := hinv.borrowDepAcyclic
    rw [Env.consAnonList_nil] at h ⊢
    unfold Env.BorrowDepAcyclic
    intro ℓ n hd
    exact h hd.of_expand

end BorrowCheck.LLBCA

end
