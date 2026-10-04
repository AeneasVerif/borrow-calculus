/-
  BorrowCheck.LLBCA.Proofs.Sim.Environment.SymbolFactsExtend — environment
  well-formedness under a guard-preserving extension of the symbol facts.
-/
module

public import BorrowCheck.LLBCA.Proofs.SymbolFactsExtend
public import BorrowCheck.LLBCA.Proofs.Sim.Rvalue.SharedAccessHelpers

@[expose] public section

namespace BorrowCheck.LLBCA

open BorrowCheck.BC (LftCtx)

/-- Environment well-formedness moves to symbol facts `S'` that keep every
    guard `S` knows, once `S'` is shown to cover the environment's physical
    symbolic tags and conditional guards. -/
theorem Env.WellFormedAndLive.extendFacts {D : BC.DeclCtx} {Δ : TyVarCtx}
    {Γ : LftCtx} {S S' : SymbolFacts} {Ω : Env} {allowDead : Bool}
    (hwf : Env.WellFormedAndLive D Δ Γ S Ω allowDead)
    (hext : ∀ s b, S.guard s = some b → S'.guard s = some b)
    (hsym : ∀ {π : Path} {s : SymbolId} {vis : Bool} {v_lit : Literal},
      EnvRead Ω π (.lit (some (s, vis)) v_lit) → S'.lookup s = some v_lit.lit)
    (hguard : ∀ {π : Path} {s : SymbolId} {b : Bool} {v : Value} {τ : BC.Value},
      EnvRead Ω π (.ifThenElse s b v τ) → S'.lookup s = some (.bool b)) :
    Env.WellFormedAndLive D Δ Γ S' Ω allowDead :=
  { hwf with
    bindingsWf := fun p hp => (hwf.bindingsWf p hp).extendFacts hwf.declsWf hext
    sbToSl := by
      intro π_b ℓ P α₀ τ₀ α τ hr
      obtain ⟨π_l, π', vis, β, v_l, v', hEl, hle, hpe, hsub⟩ := hwf.sbToSl hr
      obtain ⟨ρ', hread'⟩ := hpe.envRead_output
        (hEl.append (Read.shrLoan rfl rfl (Read.base rfl rfl)))
      obtain ⟨Α, hwfv⟩ := hwf.wellFormed_of_envRead hread'
      exact ⟨π_l, π', vis, β, v_l, v', hEl, hle, hpe,
        hsub.extendFacts hwf.declsWf hext hwfv⟩
    symbolFacts := hsym
    guardFacts := hguard }

/-- A fresh insertion keeps environment well-formedness once the inserted fact
    is the only new physical tag. -/
theorem Env.WellFormedAndLive.insertFresh {D : BC.DeclCtx} {Δ : TyVarCtx}
    {Γ : LftCtx} {S : SymbolFacts} {Ω : Env} {allowDead : Bool}
    {t : SymbolId} {l : BC.Literal.Val}
    (hwf : Env.WellFormedAndLive D Δ Γ S Ω allowDead) (ht : t ∉ S.dom) :
    Env.WellFormedAndLive D Δ Γ (S.insert t l) Ω allowDead :=
  hwf.extendFacts (fun _ _ h => SymbolFacts.guard_insert_of_not_mem ht h)
    (fun h => SymbolFacts.lookup_insert_of_not_mem ht (hwf.symbolFacts h))
    (fun h => SymbolFacts.lookup_insert_of_not_mem ht (hwf.guardFacts h))

end BorrowCheck.LLBCA

end
