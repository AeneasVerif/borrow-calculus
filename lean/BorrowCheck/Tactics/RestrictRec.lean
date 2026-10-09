module

public import Lean

public meta section

/-!
# Restricted recursors for mutual inductive judgements

`derive_restricted_rec R' from R keeping [i, …] (fprefixing [j, …])?` adds the theorem
`R'`: the recursor `R` of a mutual block of `Prop` judgements in which every
motive whose (1-based) index is not listed in `keeping` is instantiated with
`True`. The minor premises of the constructors of the dropped judgements are
discharged, the induction hypotheses about the dropped judgements are removed
from the remaining minor premises, and the kept motives are renamed
`motive_1, motive_2, …` in order. The minor premises concluding in a motive
listed in `fprefixing` are renamed `fName` for a constructor `name`, to keep their
names distinct from the other constructors of the block.

Proofs about one judgement of a large mutual block then keep the shape of
the recursor of the smaller block they were written for.
-/

namespace BorrowCheck.Tactics

open Lean Elab Command Meta

private def capitalize (s : String) : String :=
  match s.toList with
  | [] => s
  | c :: cs => String.ofList (c.toUpper :: cs)

/-- The index of the motive at the head of the conclusion of a minor premise. -/
private def conclusionMotive (motives : Array Expr) (ty : Expr) : MetaM (Option Nat) :=
  forallTelescope ty fun _ concl => do
    let head := concl.getAppFn
    return motives.findIdx? (· == head)

/-- A hypothesis is trivial when it is `True` under binders: an induction
    hypothesis about a dropped judgement. -/
private def isTrivialHyp (ty : Expr) : MetaM Bool :=
  forallTelescope ty fun _ concl => return concl.isConstOf ``True

def deriveRestrictedRec (newName recName : Name) (keep : List Nat) (fprefix : List Nat) :
    MetaM Unit := do
  let info ← getConstInfoRec recName
  let us := info.levelParams.map mkLevelParam
  forallTelescope info.type fun xs body => do
    let np := info.numParams
    let nm := info.numMotives
    let nminors := info.numMinors
    let params := xs[0:np].toArray
    let motives := xs[np:np + nm].toArray
    let minors := xs[np + nm:np + nm + nminors].toArray
    let rest := xs[np + nm + nminors:].toArray
    -- instantiate the dropped motives with `True`
    let mut motiveVals : Array Expr := #[]
    let mut droppedFVars : Array Expr := #[]
    let mut droppedVals : Array Expr := #[]
    for i in [0:nm] do
      let m := motives[i]!
      if keep.contains (i + 1) then
        motiveVals := motiveVals.push m
      else
        let v ← forallTelescope (← inferType m) fun ys _ =>
          mkLambdaFVars ys (mkConst ``True)
        motiveVals := motiveVals.push v
        droppedFVars := droppedFVars.push m
        droppedVals := droppedVals.push v
    let subst (e : Expr) : MetaM Expr := do
      Core.betaReduce (e.replaceFVars droppedFVars droppedVals)
    -- rename the kept motives
    let mut lctx ← getLCtx
    let mut k := 1
    for i in [0:nm] do
      if keep.contains (i + 1) then
        lctx := lctx.setUserName motives[i]!.fvarId! (Name.mkSimple s!"motive_{k}")
        k := k + 1
    withLCtx lctx (← getLocalInstances) do
      -- classify the minor premises
      let mut newMinorDecls : Array (Name × BinderInfo × Expr) := #[]
      let mut kinds : Array (Option Nat) := #[]  -- `some j`: kept, `j`-th new minor
      for mi in minors do
        let decl ← mi.fvarId!.getDecl
        let ty ← subst decl.type
        let some j ← conclusionMotive motives decl.type
          | throwError "unexpected minor premise {decl.userName}"
        if keep.contains (j + 1) then
          let newTy ← forallTelescope ty fun ys concl => do
            let ys' ← ys.filterM fun y => return !(← isTrivialHyp (← inferType y))
            mkForallFVars ys' concl
          let base := decl.userName.eraseMacroScopes.toString
          let name :=
            if fprefix.contains (j + 1) then Name.mkSimple ("f" ++ capitalize base)
            else Name.mkSimple base
          kinds := kinds.push (some newMinorDecls.size)
          newMinorDecls := newMinorDecls.push (name, decl.binderInfo, newTy)
        else
          kinds := kinds.push none
      withLocalDecls (newMinorDecls.map fun (n, bi, t) => (n, bi, fun _ => pure t))
          fun newMinors => do
        let mut minorVals : Array Expr := #[]
        for idx in [0:minors.size] do
          let ty ← subst (← minors[idx]!.fvarId!.getDecl).type
          match kinds[idx]! with
          | none =>
              minorVals := minorVals.push (← forallTelescope ty fun ys _ =>
                mkLambdaFVars ys (mkConst ``True.intro))
          | some j =>
              minorVals := minorVals.push (← forallTelescope ty fun ys _ => do
                let ys' ← ys.filterM fun y => return !(← isTrivialHyp (← inferType y))
                mkLambdaFVars ys (mkAppN newMinors[j]! ys'))
        let value := mkAppN (mkConst recName us) (params ++ motiveVals ++ minorVals ++ rest)
        let keptMotives := (List.range nm).filter (fun i => keep.contains (i + 1))
          |>.map (fun i => motives[i]!) |>.toArray
        let binders := params ++ keptMotives ++ newMinors ++ rest
        let type ← mkForallFVars binders body
        let value ← mkLambdaFVars binders value
        let type ← instantiateMVars type
        let value ← instantiateMVars value
        addDecl (.thmDecl { name := newName, levelParams := info.levelParams, type, value })

syntax (name := deriveRestrictedRecCmd) "derive_restricted_rec " ident " from " ident
  " keeping " "[" num,* "]" (" fprefixing " "[" num,* "]")? : command

@[command_elab deriveRestrictedRecCmd]
def elabDeriveRestrictedRec : CommandElab := fun stx => do
  let ns ← getCurrNamespace
  let newName := ns ++ stx[1].getId
  let recName ← liftCoreM <| realizeGlobalConstNoOverload stx[3]
  let nums (s : Syntax) : List Nat :=
    s.getSepArgs.toList.filterMap (·.isNatLit?)
  let kept := nums stx[6]
  let renamed := if stx[8].isNone then [] else nums stx[8][2]
  liftTermElabM <| deriveRestrictedRec newName recName kept renamed

end BorrowCheck.Tactics

end
