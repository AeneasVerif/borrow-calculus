/-
  BorrowCheck.LLBCA.ToBC — Conversion from LLBC^α values to BC types
-/
module

public import BorrowCheck.LLBCA.Env
public import BorrowCheck.DocGen.Attr

@[expose] public section

namespace BorrowCheck.LLBCA

/-- Total conversion of an LLBC^α value to its BC type.
    A constructor flag without an index yields the folded ADT. This case is
    excluded by value well-formedness, not by the conversion function. -/
@[equations "Conversion from LLBCα values to BC types",
  typst "tobc" [false] false]
def Value.toBC : Value → BC.Value
  | .lit lv => lv.toType
  | .var name _ => .var name
  | .tuple vs => .tuple (vs.map Value.toBC)
  | .mutLoan true _ _ α τ_f τs => .mutLoan α (latestFuture τ_f τs)
  | .mutLoan false _ _ _ τ_f τs => latestFuture τ_f τs
  | .mutBorrow _ _ α τ_p v_c => .mutBorrow α τ_p v_c.toBC
  | .deadMutBorrow α τ_p τ_c _ => .mutBorrow α τ_p τ_c
  | .cyclicMutLoan true _ α τ_f τs => .mutLoan α (latestFuture τ_f τs)
  | .cyclicMutLoan false _ _ τ_f τs => latestFuture τ_f τs
  | .cyclicMutBorrow _ β τ_p τ_c _ => .mutBorrow β τ_p τ_c
  | .virtualMutLoan _ α _ τ_f τs => .mutLoan (some α) (latestFuture τ_f τs)
  | .fakeMutLoan α v => .mutLoan α v.toBC
  | .shrLoan true _ α v => .shrLoan α v.toBC
  | .shrLoan false _ _ v => v.toBC
  | .shrBorrow _ _ _ _ α τ => .shrBorrow α τ
  | .deadShrBorrow α τ _ => .shrBorrow α τ
  | .box v => .box v.toBC
  | .adt Τ (some n) true αs τs vs =>
      .cons Τ n αs τs (vs.map Value.toBC)
  | .adt Τ _ false αs τs _ => .adt Τ αs τs
  | .adt Τ none true αs τs _ => .adt Τ αs τs
  | .bot _ τ => .bot τ

/-- Convert a binding list: anonymous bindings are discarded and named values are converted. -/
def bindingsToBC (bindings : List (Binder × Value)) : List (String × BC.Value) :=
  bindings.filterMap fun (b, v) =>
    match b with
    | .named x => some (x, v.toBC)
    | .anon => none

/-- Exact conversion of an LLBC^α environment: the bindings of the *current
    frame* only, so BC never sees anything beyond the first `Frame`.
    Only named bindings are represented.

    See `doc/Proofs/llbca.typ` (§ Conversion from LLBC^α to BC). -/
@[typst "tobc" [false] false]
def Env.toBC (Ω : Env) : BC.Env :=
  ⟨bindingsToBC Ω.curFrame.bindings⟩

end BorrowCheck.LLBCA

end
