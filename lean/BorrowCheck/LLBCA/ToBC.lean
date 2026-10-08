/-
  BorrowCheck.LLBCA.ToBC — Conversion from LLBC^α values to BC types
-/
module

public import BorrowCheck.LLBCA.Env
public import BorrowCheck.DocGen.Attr

@[expose] public section

namespace BorrowCheck.LLBCA

/-- The literal type exposed by its transparency annotation. -/
@[equations "Conversion from LLBCα literals to BC literal types",
  typst "tobc" [false] false]
def Literal.toBC : Literal → BC.Literal.Ty
  | ⟨true, lit⟩ => .val lit
  | ⟨false, lit⟩ => lit.ty

-- The pinned views are named, though unused, so the generated table matches the reference.
set_option linter.unusedVariables false in
/-- Total conversion of an LLBC^α value to its BC type. -/
@[equations "Conversion from LLBCα values to BC types",
  typst "tobc" [false] false]
def Value.toBC : Value → BC.Value
  | .lit none lv => .lit lv.toBC
  | .lit (some (_, false)) lv => .lit lv.toBC
  | .lit (some (s, true)) lv => .symbolic s lv.toBC
  | .var name _ => .var name
  | .tuple vs => .tuple (vs.map Value.toBC)
  | .mutLoan true _ _ α τ_f τs => .mutLoan α (latestFuture τ_f τs)
  | .mutLoan false _ _ _ τ_f τs => latestFuture τ_f τs
  | .mutBorrow _ _ α τ_p_0 τ_p v_c => .mutBorrow α τ_p v_c.toBC
  | .deadMutBorrow α τ_p τ_c _ => .mutBorrow α τ_p τ_c
  | .cyclicMutLoan true _ _ α τ_f τs => .mutLoan α (latestFuture τ_f τs)
  | .cyclicMutLoan false _ _ _ τ_f τs => latestFuture τ_f τs
  | .cyclicMutBorrow _ _ β τ_p τ_c _ => .mutBorrow β τ_p τ_c
  | .virtualMutLoan _ α _ τ_f τs => .mutLoan (some α) (latestFuture τ_f τs)
  | .fakeMutLoan α v => .mutLoan α v.toBC
  | .shrLoan true _ α v => .shrLoan α v.toBC
  | .shrLoan false _ _ v => v.toBC
  | .shrBorrow _ _ _ α τ => .shrBorrow α τ
  | .deadShrBorrow α τ _ => .shrBorrow α τ
  | .resBorrow true _ _ α τ_p τs _ β τ_f_0 τ_f =>
      .resBorrow (some α) (latestFuture τ_p τs) β τ_f
  | .resBorrow false _ _ _ τ_p τs _ β τ_f_0 τ_f =>
      .mutBorrow β τ_f (latestFuture τ_p τs)
  | .activatedResBorrow α τ_p β τ_f _ => .resBorrow α τ_p β τ_f
  | .cyclicResBorrow _ _ _ β τ_f_0 τ_f τ_p τs => .mutBorrow β τ_f (latestFuture τ_p τs)
  | .resLoan true _ _ α τ_p v_c _ _ β τ_f τs =>
      .resLoan α τ_p v_c.toBC β (latestFuture τ_f τs)
  | .resLoan false _ _ _ _ _ true _ β τ_f τs =>
      .mutLoan β (latestFuture τ_f τs)
  | .resLoan false _ _ _ _ _ false _ _ τ_f τs =>
      latestFuture τ_f τs
  | .activatedResLoan α τ_p τ_c β τ_f _ => .resLoan α τ_p τ_c β τ_f
  | .cyclicResLoan true _ _ _ β τ_f τs _ => .mutLoan (some β) (latestFuture τ_f τs)
  | .cyclicResLoan false _ _ _ _ τ_f τs _ => latestFuture τ_f τs
  | .box v => .box v.toBC
  | .adt Τ n true _ τs vs =>
      .cons Τ n τs (vs.map Value.toBC)
  | .adt Τ _ false (some αs) τs _ => .adt Τ αs τs
  | .adt Τ _ false none τs _ => .adt Τ [] τs
  | .bot _ τ => .bot τ
  | .ifThenElse s b v τ =>
      if b then .ifThenElse s v.toBC τ else .ifThenElse s τ v.toBC

/-- Convert using the symbolic namespace chosen by the simulation. -/
@[typst "tobcWithSymbols" [true, false] false]
def Value.toBCWithSymbols (σ : SymbolId → SymbolId) (v : Value) : BC.Value :=
  v.toBC.substSymbols σ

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

@[typst "tobcWithSymbols" [true, false] false]
def Env.toBCWithSymbols (σ : SymbolId → SymbolId) (Ω : Env) : BC.Env :=
  Ω.toBC.substSymbols σ

end BorrowCheck.LLBCA

end
