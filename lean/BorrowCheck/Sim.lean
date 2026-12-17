module

public import BorrowCheck.BL.Typing.FragOfBCI
public import BorrowCheck.PL.EvalProgram
public import BorrowCheck.PL.Proofs.Fuel
public import BorrowCheck.PL.Proofs.Determinism

@[expose] public section

namespace BorrowCheck.Sim

/-! # Borrow-checked programs do not go wrong

`doc/PL.typ`, § Program evaluation, theorem *borrow-checked programs do not go
wrong*: if the declarations of `𝒟` are well-formed and borrow-check, then every
program `f(v)`, with `f` of type `fn(u32) -> u32`, run from the empty state
has an outcome at every fuel, and either runs out of fuel at every fuel, or
reaches, from some fuel on, a unique outcome, which is an abort or a `u32`
value.

The evaluation at every fuel is `BL.AdequacyI.program_eval`
(`BL/Typing/FragOfBCI.lean`): the Borrow Logic's semantic typing of BC and its
adequacy. Fuel monotonicity (`PL/Proofs/Fuel.lean`) and determinism
(`PL/Proofs/Determinism.lean`) make the outcome unique from some fuel on. -/

/-- **Borrow-checked programs do not go wrong**: they always have an outcome,
    and either loop, or explicitly abort, or evaluate to a value. -/
theorem program_does_not_go_wrong {D : BC.DeclCtx} {f : String} {f_d : BC.FunDecl}
    {x_input : String} (hD : D.WellFormed)
    (hbchk : D.BorrowChecks)
    (hf : D.HasFunDecl f f_d) (hlft : f_d.lifetimes = []) (hty : f_d.typeVars = [])
    (hin : f_d.inputs = [(x_input, .lit (.int .u32))]) (hout : f_d.output = .lit (.int .u32))
    (v : UInt32) :
    (∀ n, ∃ o_p, PL.EvalProgram D n f v o_p) ∧
    ((∀ n o_p, PL.EvalProgram D n f v o_p → o_p = .outOfFuel) ∨
      ∃ n o_p, (o_p = .abort ∨ ∃ v', o_p = .value v') ∧
        ∀ n' ≥ n, ∀ o'_p, PL.EvalProgram D n' f v o'_p → o'_p = o_p) := by
  refine ⟨fun n => ?_, ?_⟩
  · exact BL.AdequacyI.program_eval hD hbchk hf hlft hty hin hout v n
  · by_cases hloop : ∀ n o_p, PL.EvalProgram D n f v o_p → o_p = .outOfFuel
    · exact Or.inl hloop
    · right
      simp only [not_forall] at hloop
      obtain ⟨n, o_p, he, hne⟩ := hloop
      refine ⟨n, o_p, ?_, fun n' hn' o'_p he' =>
        PL.EvalProgram.deterministic (PL.EvalProgram.fuel_mono hn' hne he) he'⟩
      cases o_p with
      | outOfFuel => exact absurd rfl hne
      | abort => exact Or.inl rfl
      | value v' => exact Or.inr ⟨v', rfl⟩

/-- info: 'BorrowCheck.Sim.program_does_not_go_wrong' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms program_does_not_go_wrong

end BorrowCheck.Sim
