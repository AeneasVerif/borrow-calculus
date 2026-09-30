import BorrowCheck.DocGen.ToTypst
import BorrowCheck.PL.Env

open Lean Elab Command BorrowCheck.DocGen

run_cmd liftTermElabM do
  let cases ← #[
    (← `(∀ x : Nat, x ∈ ([1, 2] : List Nat) → x ≠ 0)),
    (← `(∀ n : Option Nat, n ∈ ([none] : List (Option Nat)) → True)),
    (← `(∀ x : Nat, x + 1 ∈ ([1, 2] : List Nat) → x ≠ 0)),
    (← `(∀ x : Nat, x + 1 ∉ ([1, 2] : List Nat))),
    (← `(∀ x : Nat, x + 1 < 3 → x ≠ 0)),
    (← `(([1, 2] : List Nat).zip [3, 4])),
    (← `(([1, 2] : List Nat).map (fun x => x + 1))),
    (← `(∀ (Ω : BorrowCheck.PL.Env) (bid : BorrowCheck.PL.BlockId) (x : String),
      BorrowCheck.PL.EnvElem.binding x bid ∉ Ω)),
    (← `(False))
  ].mapM fun stx => Term.elabTerm stx none
  let expected := #[
    "forall x in [1, 2], x != 0",
    "forall n^? in [emptyset], #lltrue",
    "forall x, (x + 1) in [1, 2] arrow.r.double x != 0",
    "forall x, (x + 1) in.not [1, 2]",
    "forall x, (x + 1) < 3 arrow.r.double x != 0",
    "#kw(\"zip\")\\([1, 2], [3, 4]\\)",
    "#kw(\"map\")\\((x |-> x + 1), [1, 2]\\)",
    "forall Omega, forall \"bid\", forall x, (#ebinding($x$, $\"bid\"$)) in.not Omega",
    "#llfalse"
  ]
  for (e, want) in cases.zip expected do
    let (actual, warnings) ← (ppTypst (← instantiateMVars e)).run #[]
    unless warnings.isEmpty do
      throwError "unmapped constants: {warnings}"
    unless actual = want do
      throwError "expected {want}, got {actual}"
