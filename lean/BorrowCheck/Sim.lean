module

public import BorrowCheck.Sim.Wrapper
public import BorrowCheck.Sim.Extract
public import BorrowCheck.PL.Proofs.Fuel

@[expose] public section

namespace BorrowCheck.Sim

/-! # Borrow-checked programs do not go wrong

`doc/PL.typ`, § Program evaluation, theorem *borrow-checked programs do not go
wrong*: if the declarations of `𝒟` are well-formed and borrow-check, then every
program `f(v)`, with `f` of type `fn(u32) -> u32`, run from the empty state
either runs out of fuel at every fuel, or reaches, from some fuel on, the same
outcome, which is an abort or a `u32` value.

The proof relates the program to the call `x := f(v)` from a one-binding
environment (`Sim/WrapperDefs.lean`), for which the statement simulations
BC → LLBCα → LLBC → PL give a PL evaluation at every fuel
(`Sim/Wrapper.lean`). Erasing the outer binding turns that evaluation into a
program evaluation (`Sim/Extract.lean`), and fuel monotonicity
(`PL/Proofs/Fuel.lean`) stabilizes its outcome. -/

/-- **Progress**: at every fuel, the program evaluates to some outcome. -/
theorem program_progress {D : BC.DeclCtx} {f : String} {f_d : BC.FunDecl}
    {x_input : String} (hD : D.WellFormed)
    (hbchk : D.BorrowChecks)
    (hf : D.HasFunDecl f f_d) (hlft : f_d.lifetimes = []) (hty : f_d.typeVars = [])
    (hin : f_d.inputs = [(x_input, .lit (.int .u32))]) (hout : f_d.output = .lit (.int .u32))
    (v : UInt32) (n : Nat) :
    ∃ o_p, PL.EvalProgram D n f v o_p := by
  obtain ⟨o_l, he, ho⟩ := wrapper_pl_eval hD hbchk hf hlft hty hin hout v (n + 1)
  exact program_of_wrapper hf hlft hty hin hout he ho

/-- **Borrow-checked programs do not go wrong**: they loop, explicitly abort,
    or evaluate to a value. -/
theorem program_does_not_go_wrong {D : BC.DeclCtx} {f : String} {f_d : BC.FunDecl}
    {x_input : String} (hD : D.WellFormed)
    (hbchk : D.BorrowChecks)
    (hf : D.HasFunDecl f f_d) (hlft : f_d.lifetimes = []) (hty : f_d.typeVars = [])
    (hin : f_d.inputs = [(x_input, .lit (.int .u32))]) (hout : f_d.output = .lit (.int .u32))
    (v : UInt32) :
    (∀ n, PL.EvalProgram D n f v .outOfFuel) ∨
      ∃ n o_p, (∀ n' ≥ n, PL.EvalProgram D n' f v o_p) ∧
        (o_p = .abort ∨ ∃ v', o_p = .value v') := by
  by_cases hloop : ∀ n, PL.EvalProgram D n f v .outOfFuel
  · exact Or.inl hloop
  · right
    obtain ⟨n, hn⟩ := not_forall.mp hloop
    obtain ⟨o_p, he⟩ := program_progress hD hbchk hf hlft hty hin hout v n
    have hne : o_p ≠ .outOfFuel := by
      rintro rfl
      exact hn he
    refine ⟨n, o_p, fun n' hn' => PL.EvalProgram.fuel_mono hn' hne he, ?_⟩
    cases o_p with
    | outOfFuel => exact absurd rfl hne
    | abort => exact Or.inl rfl
    | value v' => exact Or.inr ⟨v', rfl⟩

end BorrowCheck.Sim

end
