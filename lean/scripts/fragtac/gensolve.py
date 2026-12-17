import re
s=open('BorrowCheck/BC/Tactics/Solve.lean').read()
i=s.index('namespace BorrowCheck.BC.Tactics'); j=s.rindex('end BorrowCheck.BC.Tactics')
t=s[i+len('namespace BorrowCheck.BC.Tactics'):j]
# drop the bc_decide elab
a=t.index('elab "bc_decide" : tactic'); b=t.index('\n\n',a)
# find the end of the bc_decide block: next top-level decl after it
m=re.search(r'\n(?=(/--|def |partial def |theorem |elab |syntax |initialize |private ))', t[a+10:])
t=t[:a]+t[a+10+m.start():]
t=re.sub(r'/-- `decide \+kernel`\..*?-/\s*\n','',t,count=1,flags=re.S)
t=t.replace('elab "bc_solve" : tactic','elab "bcf_solve" : tactic')
t=t.replace('``EvalOp.tuple, ``EvalOp.cons, ``Compat.consAdt]','``EvalOp.tuple, ``EvalOp.cons, ``Compat.consAdt,\n   ``EvalOpF.tuple, ``EvalOpF.cons]')
t=t.replace("(``EvalOp, [``evalOp_tuple_nil, ``evalOp_tuple_cons, ``evalOp_cons'])]","(``EvalOp, [``evalOp_tuple_nil, ``evalOp_tuple_cons, ``evalOp_cons']),\n   (``EvalOpF, [``evalOpF_tuple_nil, ``evalOpF_tuple_cons, ``evalOpF_cons'])]")
t=t.replace("(``EvalOpF, [``evalOpF_tuple_nil, ``evalOpF_tuple_cons, ``evalOpF_cons'])]","(``EvalOpF, [``evalOpF_tuple_nil, ``evalOpF_tuple_cons, ``evalOpF_cons'])]",1)
t=t.replace('def lateCtors : List Name := [``Ty.PlaceProj.base]','def lateCtors : List Name := [``Ty.PlaceProj.base, ``Ty.PlaceProjF.base]')
t=t.replace("""  if tyA.isAppOfArity ``Ty.allLifetimes 2 then
    let v ← whnfD (← instantiateMVars tyA.appArg!)""","""  if tyA.isAppOfArity ``Ty.allLifetimes 2 then
    if (← instantiateMVars tyA.appArg!).isAppOf ``Ty.open then
      let s ← saveState
      try
        let g₀ ← g.replaceTargetDefEq tyA
        setGoals [g₀]
        evalTactic (← `(tactic| simp only [List.map_nil, Ty.openLft_nil]))
        match ← getUnsolvedGoals with
        | [] => return
        | [g'] =>
          solve g' (depth - 1)
          return
        | _ => throwError "bc_solve: open"
      catch _ => s.restore
  if tyA.isAppOfArity ``Ty.allLifetimes 2 then
    let v ← whnfD (← instantiateMVars tyA.appArg!)""",1)
hdr='''import Lean
import BorrowCheck.BL.Typing.FragTac.WP
import BorrowCheck.BC.Tactics.Solve

set_option linter.unusedVariables false

/-! BC's generic solver (`BorrowCheck.BC.Tactics.Solve`) copied for the fragment: the operands of tuples and
    constructors by derived rules, `PlaceProjF-Base` tried last. `bcf_solve`. -/

/-- `Ty-Plain-Adt` with the lifetime arguments as written and the declared types reachable from `T` as a list. -/
theorem BorrowCheck.BC.Ty.PlainTy.adt_lft (L : List String) {D : BorrowCheck.BC.DeclCtx} {Γ : BorrowCheck.BC.LftCtx}
    {T : String} {T_d : BorrowCheck.BC.TypeDecl} {αs : List (Option BorrowCheck.BC.LftVar)} {τs : List BorrowCheck.BC.Ty}
    (hT : D.HasTypeDecl T T_d) (hv : T_d.typeVars.length = τs.length) (hl : T_d.lifetimes.length ≤ αs.length)
    (hD : D.PlainOn (· ∈ L)) (hTL : T ∈ L) (hα : ∀ α ∈ αs, ∃ β, α = some (.free β) ∧ BorrowCheck.BC.LftLive Γ β)
    (hτ : ∀ τ ∈ τs, BorrowCheck.BC.Ty.PlainTy D Γ τ) : BorrowCheck.BC.Ty.PlainTy D Γ (.adt T αs τs) := by
  obtain ⟨αs₀, rfl, h₀⟩ : ∃ αs₀ : List (Option BorrowCheck.BC.Lifetime), αs = αs₀.map BorrowCheck.BC.LftVar.ofOpt ∧
      ∀ α ∈ αs₀, ∃ β, α = some β ∧ BorrowCheck.BC.LftLive Γ β := by
    clear hl
    induction αs with
    | nil => exact ⟨[], rfl, by simp⟩
    | cons a αs ih =>
      obtain ⟨β, rfl, hβ⟩ := hα a (by simp)
      obtain ⟨αs₀, he, h₀⟩ := ih (fun α h => hα α (List.mem_cons_of_mem _ h))
      refine ⟨some β :: αs₀, by simp [he, BorrowCheck.BC.LftVar.ofOpt], ?_⟩
      simp only [List.mem_cons, forall_eq_or_imp]
      exact ⟨⟨β, rfl, hβ⟩, h₀⟩
  exact .adt hT hv (by simpa using hl) ⟨_, hD, hTL⟩ h₀ hτ

/-- `PlainOn` at a list, declaration by declaration. -/
theorem BorrowCheck.BC.DeclCtx.plainOn_of_list {D : BorrowCheck.BC.DeclCtx} {L : List String}
    (h : ∀ T_d ∈ D.types, T_d.name ∈ L → ∀ c ∈ T_d.constructors, ∀ υ ∈ c.types,
      υ.PlainField T_d ∧ ∀ x ∈ υ.adtNames, x ∈ L) : D.PlainOn (· ∈ L) := by
  intro T hT T_d hf n υ hυ
  have hm := List.mem_of_find?_eq_some hf
  have hn : T_d.name = T := by simpa using List.find?_some hf
  simp only [BorrowCheck.BC.TypeDecl.ctor] at hυ
  cases hc : T_d.constructors[n]? with
  | none => simp [hc, BorrowCheck.BC.Constructor.types] at hυ
  | some c =>
    simp only [hc, Option.getD_some] at hυ
    exact h T_d hm (hn ▸ hT) c (List.mem_of_getElem? hc) υ hυ

namespace BorrowCheck.BC.Tactics.Frag

open Lean Meta Elab Tactic
open BorrowCheck.BC

/-- The names of the declared types a field unfolds, read off its syntax (no descent under a shared reference). -/
partial def adtNamesE (e : Expr) : Array String :=
  let e := e.consumeMData
  if e.isAppOf ``Ty.shrBorrow then #[] else
  let rest := e.getAppArgs.foldl (fun a x => a ++ adtNamesE x) #[]
  if e.isAppOfArity ``Ty.adt 3 then
    match (e.getArg! 0).consumeMData with
    | .lit (.strVal s) => #[s] ++ rest
    | _ => rest
  else rest

/-- The declared types of `D` reachable from `T` through fields, by the syntax of the declarations. -/
def plainReach (D : Expr) (T : String) : MetaM (List String) := do
  let mut decls : Array (String × Array String) := #[]
  let mut l ← whnf (mkApp (mkConst ``DeclCtx.types) D)
  for _ in [0:10000] do
    match l.getAppFnArgs with
    | (``List.cons, #[_, d, tl]) =>
      if let .lit (.strVal s) := (← whnf (mkApp (mkConst ``TypeDecl.name) d)).consumeMData then
        let cs ← instantiateMVars (← whnf (mkApp (mkConst ``TypeDecl.constructors) d))
        decls := decls.push (s, adtNamesE cs)
      l ← whnf tl
    | _ => break
  let mut seen : Array String := #[T]
  let mut todo : List String := [T]
  for _ in [0:10000] do
    match todo with
    | [] => break
    | x :: rest =>
      todo := rest
      for (y, ns) in decls do
        if y == x then
          for n in ns do
            unless seen.contains n do
              seen := seen.push n
              todo := todo ++ [n]
        break
  return seen.toList
'''
t=t.replace('let cacheable := !decl.isAnonymous','let cacheable := false && !decl.isAnonymous')

t=t.replace("  -- judgements: their constructors\n", """  -- `Ty.PlainTy` at a declared type: the declared types reachable from it
  if ty'.isAppOfArity ``Ty.PlainTy 3 then
    let τ ← whnfR (← instantiateMVars (ty'.getArg! 2))
    if τ.isAppOfArity ``Ty.adt 3 then
      if let .lit (.strVal t) := (← instantiateMVars (τ.getArg! 0)).consumeMData then
        let L ← plainReach (← instantiateMVars (ty'.getArg! 0)) t
        let s ← saveState
        try
          let gs ← g.apply (mkApp (← mkConstWithFreshMVarLevels ``Ty.PlainTy.adt_lft) (toExpr L))
          solveAll (← orderGoals gs) (depth - 1)
          return
        catch _ => s.restore
  -- `PlainOn` at a list: declaration by declaration
  if ty'.isAppOf ``DeclCtx.PlainOn then
    if ← closesWith g (evalTactic (← `(tactic| (
        apply BorrowCheck.BC.DeclCtx.plainOn_of_list
        simp [BorrowCheck.BC.Constructor.types, forall_and, BorrowCheck.BC.Ty.PlainField,
          BorrowCheck.BC.TypeDecl.lftIdx, BorrowCheck.BC.Ty.adtNames, BorrowCheck.BC.Ty.adtNamesL])))) then
      return
  -- the global premises on the declarations (`FirmDecls`, `PlainDecls`): field by field
  if ty'.isAppOf ``DeclCtx.FirmDecls || ty'.isAppOf ``DeclCtx.PlainDecls then
    if ← closesWith g (evalTactic (← `(tactic| (
        intro T T_d h n υ hυ
        have hm := List.mem_of_find?_eq_some h
        have hc : υ ∈ T_d.constructors.flatMap BorrowCheck.BC.Constructor.types := by
          simp only [BorrowCheck.BC.TypeDecl.ctor] at hυ
          cases hn : T_d.constructors[n]? with
          | none => simp [hn, BorrowCheck.BC.Constructor.types] at hυ
          | some c => rw [hn] at hυ; exact List.mem_flatMap.2 ⟨c, List.mem_of_getElem? hn, hυ⟩
        clear hυ h n
        revert υ
        revert hm
        revert T_d
        simp [BorrowCheck.BC.Constructor.types, forall_and, forall_eq', BorrowCheck.BC.Ty.FirmField,
          BorrowCheck.BC.Ty.PlainField,
          BorrowCheck.BC.TypeDecl.lftIdx])))) then
      return
  -- judgements: their constructors
""",1)

t=t.replace("    -- an implication or a quantifier: introduce it\n", """    -- `MatchShrOk`'s side condition: the declared type matched has a constructor
    if (ty'.find? (·.isConstOf ``TypeDecl.constructors)).isSome then
      if ← closesWith g (evalTactic (← `(tactic| (
          intro T αs τs T_d he hT
          cases he
          simp [BorrowCheck.BC.DeclCtx.HasTypeDecl] at hT
          subst hT
          simp)))) then
        return
    -- an implication or a quantifier: introduce it
""",1)
open('BorrowCheck/BL/Typing/FragTac/Solve.lean','w').write(hdr+t+'\nend BorrowCheck.BC.Tactics.Frag\n')
