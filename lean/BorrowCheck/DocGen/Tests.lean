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
    (← `(∀ (Ω : BorrowCheck.PL.Env) (id_block : BorrowCheck.PL.BlockId) (x : String),
      BorrowCheck.PL.EnvElem.binding x id_block ∉ Ω)),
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
    "forall Omega, forall \"id\"_(\"block\"), forall x, (#ebinding($x$, $\"id\"_(\"block\")$)) in.not Omega",
    "#llfalse"
  ]
  for (e, want) in cases.zip expected do
    let (actual, warnings) ← (ppTypst (← instantiateMVars e)).run #[]
    unless warnings.isEmpty do
      throwError "unmapped constants: {warnings}"
    unless actual = want do
      throwError "expected {want}, got {actual}"

run_cmd liftTermElabM do
  let e ← Term.elabTerm
    (← `((∃ n : Nat, n = 0) ∨ True ∨ (False ∨ True))) none
  let (parts, warnings) ← (ppDisjuncts (← instantiateMVars e)).run #[]
  unless warnings.isEmpty do
    throwError "unmapped constants: {warnings}"
  unless parts == #["(exists n, n = 0)", "#lltrue", "#llfalse", "#lltrue"] do
    throwError "unexpected disjuncts: {parts}"
  let actual := formatEquationRow "P" (String.intercalate " or " parts.toList) 1
  let expected := "& P ::= \\\n  & quad (exists n, n = 0) \\\n" ++
    "  & quad or #lltrue \\\n  & quad or #llfalse \\\n  & quad or #lltrue"
  unless actual == expected do
    throwError "expected {expected}, got {actual}"

@[typst "testDisjunction" [true, true, true, true] false]
private def disjunctionEquation (P Q R S : Prop) : Prop :=
  P ∨ Q ∨ R ∨ S

run_cmd liftTermElabM do
  let (actual, warnings) ← (renderEquationBlock
    { decl := ``disjunctionEquation, title := "Disjunction" }).run #[]
  unless warnings.isEmpty do
    throwError "unmapped constants: {warnings}"
  unless actual.contains "#testDisjunction($P$, $Q$, $R$, $S$) &::= P or Q or R or S" do
    throwError "missing equation left-hand side or disjuncts: {actual}"
  let some eqns ← Meta.getEqnsFor? ``disjunctionEquation
    | throwError "missing disjunction equation"
  let (wrapped, warnings) ← (renderEquationRow ``disjunctionEquation eqns[0]! 1).run #[]
  unless warnings.isEmpty do
    throwError "unmapped constants: {warnings}"
  let expected := "& #testDisjunction($P$, $Q$, $R$, $S$) ::= \\\n" ++
    "  & quad P \\\n  & quad or Q \\\n  & quad or R \\\n  & quad or S"
  unless wrapped == expected do
    throwError "expected {expected}, got {wrapped}"
