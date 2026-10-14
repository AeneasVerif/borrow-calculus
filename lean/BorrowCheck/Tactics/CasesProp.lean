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

def deriveCasesProp (newName recName : Name) (omitted : List Nat) : MetaM Unit := do
  let info ← getConstInfoRec recName
  forallTelescope info.type fun xs _ => do
    let np := info.numParams
    let nm := info.numMotives
    let params := xs[0:np].toArray
    let motives := xs[np:np + nm].toArray
    let allMinors := xs[np + nm:np + nm + info.numMinors].toArray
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
