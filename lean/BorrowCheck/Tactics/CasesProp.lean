module

public import Lean

public meta section

/-!
# The minor premises of a recursor, as a proposition

`derive_cases_prop C from R (omitting [i, …])?` adds the reducible definition

    C params motives (Goal : Prop) : Prop := ∀ minors, Goal

where `params`, `motives` and `minors` are the parameters, motives and minor
premises of the recursor `R` of a block of `Prop` judgements, except the
minor premises whose (1-based) positions are listed in `omitting`. A derived
induction principle can then take "the minor premises of `R` for the motives
`M`" as `C params M (conclusion)`, without restating every constructor case:
its users supply the cases positionally, exactly as for `R` itself.
-/

namespace BorrowCheck.Tactics

open Lean Elab Command Meta

/-- The numbers of parameters, motives and minor premises of a recursor, or of a
    theorem shaped like one (its motives are the binders named `motive_i`, its minor
    premises the binders after them concluding in a motive). -/
private def recShape (recName : Name) (xs : Array Expr) : MetaM (Nat × Nat × Nat) := do
  match (← getEnv).find? recName with
  | some (.recInfo info) => return (info.numParams, info.numMotives, info.numMinors)
  | _ =>
    let names ← xs.mapM fun x => return (← x.fvarId!.getDecl).userName.toString
    let isMotive (n : String) := n.startsWith "motive_"
    let np := (names.findIdx? isMotive).getD 0
    let mut nm := 0
    while np + nm < xs.size && isMotive names[np + nm]! do nm := nm + 1
    let motives := xs[np:np + nm].toArray
    let mut nmin := 0
    while np + nm + nmin < xs.size && (← forallTelescope (← inferType xs[np + nm + nmin]!)
        fun _ c => return motives.contains c.getAppFn) do
      nmin := nmin + 1
    return (np, nm, nmin)

def deriveCasesProp (newName recName : Name) (omitted : List Nat) : MetaM Unit := do
  let info ← getConstInfo recName
  forallTelescope info.type fun xs _ => do
    let (np, nm, nmin) ← recShape recName xs
    let params := xs[0:np].toArray
    let motives := xs[np:np + nm].toArray
    let allMinors := xs[np + nm:np + nm + nmin].toArray
    let minors := (List.range allMinors.size).filter (fun i => !omitted.contains (i + 1))
      |>.map (fun i => allMinors[i]!) |>.toArray
    withLocalDeclD `Goal (mkSort Level.zero) fun goal => do
      let body ← mkForallFVars minors goal
      let binders := params ++ motives
      let value ← withNewBinderInfos (binders.map fun x => (x.fvarId!, .default)) do
        mkLambdaFVars (binders ++ #[goal]) body
      let type ← inferType value
      let value ← instantiateMVars value
      let type ← instantiateMVars type
      addDecl (forceExpose := true) (.defnDecl {
        name := newName, levelParams := info.levelParams, type, value,
        hints := .abbrev, safety := .safe })
      setReducibleAttribute newName

syntax (name := deriveCasesPropCmd) "derive_cases_prop " ident " from " ident
  (" omitting " "[" num,* "]")? : command

@[command_elab deriveCasesPropCmd]
def elabDeriveCasesProp : CommandElab := fun stx => do
  let ns ← getCurrNamespace
  let newName := ns ++ stx[1].getId
  let recName ← liftCoreM <| realizeGlobalConstNoOverload stx[3]
  let omitted := if stx[4].isNone then [] else
    stx[4][2].getSepArgs.toList.filterMap (·.isNatLit?)
  liftTermElabM <| deriveCasesProp newName recName omitted

end BorrowCheck.Tactics

end
