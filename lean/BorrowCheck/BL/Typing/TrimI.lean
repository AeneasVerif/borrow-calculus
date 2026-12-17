module

public import BorrowCheck.BL.Typing.Invariants

@[expose] public noncomputable section

/-! BC's borrow check of a function with the names of the returned environments those of the declaration: the form
    the soundness proof consumes. The clause is free, by trimming the outcomes (`Inv.evalBlock_names`). -/

namespace BorrowCheck.BC

open BorrowCheck.BL.Inv

/-- `FunDecl.BorrowChecks` with the names of the returned environments those of the declaration. -/
def FunDecl.BorrowChecksNamed (D : DeclCtx) (f_d : FunDecl) (hwf : f_d.WellFormed D) : Prop :=
  ∃ Out : Set Outcome,
    EvalBlock D f_d.tyVarCtx (f_d.lftCtx hwf.validLftCtx) f_d.env f_d.body Out ∧
    ∀ o ∈ Out,
      ∃ Γ' Ω',
        o = .state .«return» Γ' Ω' ∧
        (∀ x τ, (x, τ) ∈ f_d.inputs ++ f_d.locals → ∃ τ', Ω'.lookupVar x = some (.bot τ')) ∧
        (∃ τ_out, Ω'.lookupVar outVar = some τ_out ∧ Subtype D f_d.tyVarCtx Γ' ∅ τ_out f_d.output) ∧
        Γ'.Le (f_d.lftCtx hwf.validLftCtx) ∧ Ω'.bindings.map Prod.fst = f_d.env.bindings.map Prod.fst

/-- The names clause of `BorrowChecksNamed` is free. -/
theorem FunDecl.BorrowChecks.named {D : DeclCtx} {f_d : FunDecl} {hwf : f_d.WellFormed D}
    (h : f_d.BorrowChecks D hwf) : f_d.BorrowChecksNamed D hwf := by
  obtain ⟨Out, hb, ho⟩ := h
  obtain ⟨Out', hsub, hb', hn⟩ := evalBlock_names hb
  refine ⟨Out', hb', fun o hmem => ?_⟩
  obtain ⟨Γ', Ω', rfl, h₁, h₂, h₃⟩ := ho o (hsub hmem)
  exact ⟨Γ', Ω', rfl, h₁, h₂, h₃, hn _ _ _ hmem⟩

theorem DeclCtx.BorrowChecks.named {D : DeclCtx} (h : D.BorrowChecks) :
    ∃ hD : D.WellFormed, ∀ f f_d (hf : D.HasFunDecl f f_d), f_d.BorrowChecksNamed D (hD.funDecl hf) :=
  let ⟨hD, hf⟩ := h
  ⟨hD, fun f f_d hfd => (hf f f_d hfd).named⟩

end BorrowCheck.BC
