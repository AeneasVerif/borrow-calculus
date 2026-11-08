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

With `specializing c` (a constructor `c` of an enumeration `T`), every kept motive
with an index of type `T` is specialised to that index being `c`: the new motive
drops that index, the old motive is the new one at `c` and `True` at the other
constructors of `T`. Each minor premise with a binder of type `T` is instantiated
at `c`; induction hypotheses at another constructor of `T` are removed, and the
minor premises with a hypothesis `c = c'` for another constructor `c'` (or `c ≠ c`)
are discharged; hypotheses `c ≠ c'` and `c = c' → P` are removed. Indices are
compared up to weak head normalisation; an induction hypothesis at an index that
does not reduce to a constructor keeps the old motive, i.e. a case analysis on the
index. When the major premise has an index of type `T`, the new recursor concludes
for that index being `c`.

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

/-- An equation `c = c` between a constant and itself (a specialised index). -/
private def isReflConstEq (ty : Expr) : Bool :=
  match ty.eq? with
  | some (_, a, b) => a.isConst && a == b
  | none => false

/-- Two distinct constructors (constants). -/
private def isDistinctCtors (a b : Expr) : MetaM Bool := do
  let env ← getEnv
  match a.constName?, b.constName? with
  | some x, some y => return x != y && env.isConstructor x && env.isConstructor y
  | _, _ => return false

/-- `c ≠ c'` between two distinct constructors, or `c = c' → P`: a hypothesis that holds
    once the index is specialised. -/
private def isSpecTrivial (ty : Expr) : MetaM Bool := do
  if ty.isAppOfArity ``Ne 3 then
    return ← isDistinctCtors ty.appFn!.appArg! ty.appArg!
  if ty.isArrow then
    match ty.bindingDomain!.eq? with
    | some (_, a, b) => return ← isDistinctCtors a b
    | none => return false
  return false

/-- A proof of a hypothesis recognised by `isSpecTrivial`. -/
private def specTrivialProof (ty : Expr) : MetaM Expr := do
  let (dom, concl) ← if ty.isAppOfArity ``Ne 3 then
      pure (← mkEq ty.appFn!.appArg! ty.appArg!, mkConst ``False)
    else pure (ty.bindingDomain!, ty.bindingBody!)
  withLocalDeclD `h dom fun h => do mkLambdaFVars #[h] (← mkNoConfusion concl h)

/-- `c ≠ c` for a constant `c`: a hypothesis that makes a specialised case vacuous. -/
private def isAbsurdNe (ty : Expr) : Bool :=
  ty.isAppOfArity ``Ne 3 && ty.appFn!.appArg!.isConst && ty.appFn!.appArg! == ty.appArg!

/-- A hypothesis is trivial when it is `True` under binders (an induction
    hypothesis about a dropped judgement), or holds once the index is specialised. -/
private def isTrivialHyp (ty : Expr) : MetaM Bool := do
  if isReflConstEq ty then return true
  if ← isSpecTrivial ty then return true
  forallTelescope ty fun _ concl => return concl.isConstOf ``True

/-- The position of the first binder of type `T` in a telescope. -/
private def specPos (T : Name) (ys : Array Expr) : MetaM (Option Nat) := do
  for i in [0:ys.size] do
    if (← inferType ys[i]!).isConstOf T then return some i
  return none

/-- `∀ ys, b` with the binder `ys[p]` instantiated with `c` (and removed). -/
private def instBinder (ys : Array Expr) (p : Nat) (c b : Expr) : MetaM Expr := do
  let tail ← mkForallFVars ys[p + 1:].toArray b
  mkForallFVars ys[:p].toArray (tail.replaceFVar ys[p]! c)

/-- A hypothesis `c = c'` between two distinct constructors of `T`. -/
private def isAbsurdEq (T : Name) (ctors : List Name) (ty : Expr) : Bool :=
  match ty.eq? with
  | some (t, a, b) =>
      t.isConstOf T && ctors.any a.isConstOf && ctors.any b.isConstOf &&
        a.constName? != b.constName?
  | none => false

/-- `isTrivialHyp` up to weak head normalisation of the conclusion. -/
private def isTrivialHypWhnf (ty : Expr) : MetaM Bool := do
  if isReflConstEq ty then return true
  if ← isSpecTrivial ty then return true
  forallTelescope ty fun _ concl => return (← whnf concl).isConstOf ``True

/-- A specialised case is vacuous when it has a hypothesis `c = c'` (distinct
    constructors) or `c ≠ c`. -/
private def isVacuousHyp (T : Name) (ctors : List Name) (ty : Expr) : Bool :=
  isAbsurdEq T ctors ty || isAbsurdNe ty

/-- Discharge a vacuous case. -/
private def dischargeVacuous (T : Name) (ctors : List Name) (ys : Array Expr) (concl : Expr) :
    MetaM Expr := do
  if let some h ← ys.findM? fun y => return isAbsurdEq T ctors (← inferType y) then
    return ← mkNoConfusion concl h
  let some h ← ys.findM? fun y => return isAbsurdNe (← inferType y)
    | throwError "no absurd hypothesis"
  let hty ← inferType h
  mkFalseElim concl (mkApp h (← mkEqRefl hty.appArg!))

/-- A folding pattern for an abbreviation `A xs := H as`: the head `H`, and for each
    argument of `H` either the index of the variable of `xs` it is, or a closed term. -/
private structure FoldPat where
  abbr : Name
  nvars : Nat
  head : Name
  args : Array (Sum Nat Expr)

private def mkFoldPat (A : Name) : MetaM FoldPat := do
  let info ← getConstInfoDefn A
  lambdaTelescope info.value fun xs body => do
    let some H := body.getAppFn.constName? | throwError "{A}: unexpected body"
    let args ← body.getAppArgs.mapM fun a => do
      match xs.idxOf? a with
      | some j => pure (Sum.inl j)
      | none =>
          if a.hasAnyFVar (xs.contains <| .fvar ·) then throwError "{A}: unsupported body"
          pure (Sum.inr a)
    return { abbr := A, nvars := xs.size, head := H, args }

/-- Replace the instances of the bodies of the abbreviations by the abbreviations. -/
private partial def foldAbbrevs (pats : Array FoldPat) (e : Expr) : Expr :=
  e.replace fun t => Id.run do
    for pat in pats do
      if t.getAppFn.isConstOf pat.head && t.getAppNumArgs == pat.args.size then
        let targs := t.getAppArgs
        let mut vals : Array (Option Expr) := Array.replicate pat.nvars none
        let mut ok := true
        for i in [0:pat.args.size] do
          match pat.args[i]?.getD (Sum.inr (mkConst ``True)) with
          | Sum.inl j =>
              match vals[j]! with
              | none => vals := vals.set! j (some targs[i]!)
              | some v => if v != targs[i]! then ok := false
          | Sum.inr c => if c != targs[i]! then ok := false
        if ok && vals.all Option.isSome then
          return some (mkAppN (mkConst pat.abbr) (vals.map fun v => foldAbbrevs pats v.get!))
    return none

/-- The data of a recursor used by the derivations: its level parameters, its type,
    and its numbers of parameters, motives and minor premises. A theorem shaped like
    a recursor (e.g. a recursor stated with former constructor shapes) is accepted
    too: its counts are those of the recursor of its namespace. -/
private structure RecLike where
  levelParams : List Name
  type : Expr
  numParams : Nat
  numMotives : Nat
  numMinors : Nat

private def getRecLike (recName : Name) : MetaM RecLike := do
  match (← getEnv).find? recName with
  | some (.recInfo info) =>
      return ⟨info.levelParams, info.type, info.numParams, info.numMotives, info.numMinors⟩
  | some ci =>
      let base ← getConstInfoRec (recName.getPrefix ++ `rec)
      return ⟨ci.levelParams, ci.type, base.numParams, base.numMotives, base.numMinors⟩
  | none => throwError "unknown constant {recName}"

def deriveRestrictedRec (newName recName : Name) (keep : List Nat) (fprefix : List Nat)
    (spec : Option Name := none) (folds : List Name := []) : MetaM Unit := do
  let pats ← folds.toArray.mapM mkFoldPat
  let info ← getRecLike recName
  let us := info.levelParams.map mkLevelParam
  -- the specialised index: its type `T`, its value `c` and the constructors of `T`
  let (T, cName, ctors) ← match spec with
    | none => pure (Name.anonymous, Name.anonymous, [])
    | some c => do
        let some (.ctorInfo ci) := (← getEnv).find? c | throwError "{c} is not a constructor"
        let some (.inductInfo ii) := (← getEnv).find? ci.induct | throwError "bad inductive"
        pure (ci.induct, c, ii.ctors)
  let cExpr := mkConst cName
  forallTelescope info.type fun xs body => do
    let np := info.numParams
    let nm := info.numMotives
    let nminors := info.numMinors
    let params := xs[0:np].toArray
    let motives := xs[np:np + nm].toArray
    let minors := xs[np + nm:np + nm + nminors].toArray
    let rest := xs[np + nm + nminors:].toArray
    -- the position of the specialised index of each motive
    let mut motivePos : Array (Option Nat) := #[]
    for i in [0:nm] do
      let p ← if spec.isNone || !keep.contains (i + 1) then pure none else
        forallTelescope (← inferType motives[i]!) fun ys _ => specPos T ys
      motivePos := motivePos.push p
    -- the types of the new motives
    let mut newMotiveDecls : Array (Name × BinderInfo × Expr) := #[]
    let mut k := 1
    for i in [0:nm] do
      if keep.contains (i + 1) then
        let mty ← inferType motives[i]!
        let ty ← match motivePos[i]! with
          | none => pure mty
          | some p => forallTelescope mty fun ys b => instBinder ys p cExpr b
        newMotiveDecls := newMotiveDecls.push
          (Name.mkSimple s!"motive_{k}", BinderInfo.default, ty)
        k := k + 1
    withLocalDecls (newMotiveDecls.map fun (n, bi, t) => (n, bi, fun _ => pure t))
        fun newMotives => do
    -- the values of the old motives, and the index of the new motive of each kept one
    let mut motiveVals : Array Expr := #[]
    let mut newIdx : Array (Option Nat) := #[]
    let mut j := 0
    for i in [0:nm] do
      let mty ← inferType motives[i]!
      if keep.contains (i + 1) then
        newIdx := newIdx.push (some j)
        let M := newMotives[j]!
        let v ← match motivePos[i]! with
          | none => pure M
          | some p => forallTelescope mty fun ys _ => do
              let major := ys[ys.size - 1]!
              let majTy ← inferType major
              let x := ys[p]!
              let cmotive ← mkLambdaFVars #[x] (← mkArrow majTy (mkSort Level.zero))
              let mut alts : Array Expr := #[]
              for d in ctors do
                let dExpr := mkConst d
                let majTyD := majTy.replaceFVar x dExpr
                let alt ← withLocalDeclD `h majTyD fun h => do
                  if d == cName then
                    let args := (ys[:p].toArray ++ ys[p + 1:ys.size - 1].toArray).push h
                    mkLambdaFVars #[h] (mkAppN M args)
                  else mkLambdaFVars #[h] (mkConst ``True)
                alts := alts.push alt
              let cases := mkAppN (mkConst (T ++ `casesOn) [Level.one])
                ((#[cmotive, x] ++ alts).push major)
              mkLambdaFVars ys cases
        motiveVals := motiveVals.push v
        j := j + 1
      else
        newIdx := newIdx.push none
        motiveVals := motiveVals.push (← forallTelescope mty fun ys _ =>
          mkLambdaFVars ys (mkConst ``True))
    -- the values substituted in the old minor premises (for the proof term)
    let subst (e : Expr) : MetaM Expr := do
      Core.betaReduce (e.replaceFVars motives motiveVals)
    -- the clean types of the new minor premises: motive applications rewritten
    -- an index that does not reduce to a constructor (e.g. `adt_mode(T_d, j, m)`) keeps
    -- the old motive, read off the new one by case analysis on the index
    let rw (e : Expr) : MetaM Expr := Meta.transform e (post := fun t => do
      let f := t.getAppFn
      match motives.idxOf? f with
      | none => return .continue
      | some i =>
        let args := t.getAppArgs
        if args.isEmpty then return .continue
        match newIdx[i]! with
        | none => return .done (mkConst ``True)
        | some jj => match motivePos[i]! with
          | none => return .done (mkAppN newMotives[jj]! args)
          | some p =>
            let a ← whnf args[p]!
            if a.isConstOf cName then
              return .done (mkAppN newMotives[jj]! (args[:p].toArray ++ args[p + 1:].toArray))
            else if ctors.any a.isConstOf then return .done (mkConst ``True)
            else return .done (← Core.betaReduce (mkAppN motiveVals[i]! args)))
    -- classify the minor premises
    let mut newMinorDecls : Array (Name × BinderInfo × Expr) := #[]
    -- `none`: dropped motive; `some (pos?, j?)`: position of the specialised binder,
    -- index of the new minor premise (`none` when vacuous)
    let mut kinds : Array (Option (Option Nat × Option Nat)) := #[]
    for mi in minors do
      let decl ← mi.fvarId!.getDecl
      let some jm ← conclusionMotive motives decl.type
        | throwError "unexpected minor premise {decl.userName}"
      if keep.contains (jm + 1) then
        let (pos, ty) ← forallTelescope decl.type fun ys concl => do
          let pos ← if spec.isSome then specPos T ys else pure none
          match pos with
          | none => return (none, ← rw (← mkForallFVars ys concl))
          | some p => return (some p, ← rw (← instBinder ys p cExpr concl))
        let vacuous ← forallTelescope ty fun ys _ =>
          ys.anyM fun y => return isVacuousHyp T ctors (← inferType y)
        if vacuous then
          kinds := kinds.push (some (pos, none))
        else
          let newTy ← forallTelescope ty fun ys concl => do
            let ys' ← ys.filterM fun y => return !(← isTrivialHyp (← inferType y))
            -- the removed equations `c = c` are instantiated with `rfl`
            let mut eqs : Array Expr := #[]
            let mut refls : Array Expr := #[]
            for y in ys do
              let yty ← inferType y
              if isReflConstEq yty then
                eqs := eqs.push y
                refls := refls.push (← mkEqRefl (yty.appFn!.appArg!))
              else if ← isSpecTrivial yty then
                eqs := eqs.push y
                refls := refls.push (← specTrivialProof yty)
            return (← mkForallFVars ys' (concl.replaceFVars eqs refls)).replaceFVars eqs refls
          let base := decl.userName.eraseMacroScopes.toString
          let name :=
            if fprefix.contains (jm + 1) then Name.mkSimple ("f" ++ capitalize base)
            else Name.mkSimple base
          kinds := kinds.push (some (pos, some newMinorDecls.size))
          newMinorDecls := newMinorDecls.push (name, decl.binderInfo, newTy)
      else
        kinds := kinds.push none
    withLocalDecls (newMinorDecls.map fun (n, bi, t) => (n, bi, fun _ => pure t))
        fun newMinors => do
      -- apply the new minor premise `j` to the non-trivial hypotheses among `ys`
      let applyMinor (j : Option Nat) (ys : Array Expr) (concl : Expr) : MetaM Expr := do
        match j with
        | some j =>
            let ys' ← ys.filterM fun y => return !(← isTrivialHypWhnf (← inferType y))
            return mkAppN newMinors[j]! ys'
        | none => dischargeVacuous T ctors ys concl
      let mut minorVals : Array Expr := #[]
      for idx in [0:minors.size] do
        let ty ← subst (← minors[idx]!.fvarId!.getDecl).type
        match kinds[idx]! with
        | none =>
            minorVals := minorVals.push (← forallTelescope ty fun ys _ =>
              mkLambdaFVars ys (mkConst ``True.intro))
        | some (none, j) =>
            minorVals := minorVals.push (← forallTelescope ty fun ys concl => do
              mkLambdaFVars ys (← applyMinor j ys concl))
        | some (some p, j) =>
            minorVals := minorVals.push (← forallTelescope ty fun ys concl => do
              let x := ys[p]!
              -- `F x := ∀ ys[p+1:], concl`
              let F ← mkForallFVars ys[p + 1:].toArray concl
              let cmotive ← mkLambdaFVars #[x] F
              let mut alts : Array Expr := #[]
              for d in ctors do
                let alt ← forallTelescope (F.replaceFVar x (mkConst d)) fun zs concl => do
                  if d == cName then
                    mkLambdaFVars zs (← applyMinor j (ys[:p].toArray ++ zs) concl)
                  else mkLambdaFVars zs (mkConst ``True.intro)
                alts := alts.push alt
              let cases := mkAppN (mkConst (T ++ `casesOn) [Level.zero]) (#[cmotive, x] ++ alts)
              mkLambdaFVars ys[:p + 1].toArray cases)
      let finish (restBinders restArgs : Array Expr) (newBody : Expr) : MetaM Unit := do
        let value := mkAppN (mkConst recName us) (params ++ motiveVals ++ minorVals ++ restArgs)
        let binders := params ++ newMotives ++ newMinors ++ restBinders
        let type ← mkForallFVars binders newBody
        let value ← mkLambdaFVars binders value
        let type := foldAbbrevs pats (← instantiateMVars type)
        let value ← instantiateMVars value
        addDecl (.thmDecl { name := newName, levelParams := info.levelParams, type, value })
      -- the indices and the major premise
      let some jm ← conclusionMotive motives body | throwError "unexpected recursor body"
      match motivePos[jm]! with
      | none => finish rest rest (← rw body)
      | some p =>
          let x := rest[p]!
          let major := rest[rest.size - 1]!
          let majTyC := (← inferType major).replaceFVar x cExpr
          withLocalDeclD (← major.fvarId!.getUserName) majTyC fun major' => do
            let mid := rest[p + 1:rest.size - 1].toArray
            let binders := (rest[:p].toArray ++ mid).push major'
            let args := (rest[:p].toArray.push cExpr ++ mid).push major'
            finish binders args (mkAppN newMotives[newIdx[jm]!.get!]! binders)

syntax (name := deriveRestrictedRecCmd) "derive_restricted_rec " ident " from " ident
  " keeping " "[" num,* "]" (" fprefixing " "[" num,* "]")? (" specializing " ident)?
  (" folding " "[" ident,* "]")? : command

@[command_elab deriveRestrictedRecCmd]
def elabDeriveRestrictedRec : CommandElab := fun stx => do
  let ns ← getCurrNamespace
  let newName := ns ++ stx[1].getId
  let recName ← liftCoreM <| realizeGlobalConstNoOverload stx[3]
  let nums (s : Syntax) : List Nat :=
    s.getSepArgs.toList.filterMap (·.isNatLit?)
  let kept := nums stx[6]
  let renamed := if stx[8].isNone then [] else nums stx[8][2]
  let spec ← if stx[9].isNone then pure none else
    some <$> liftCoreM (realizeGlobalConstNoOverload stx[9][1])
  let folds ← if stx[10].isNone then pure [] else
    stx[10][2].getSepArgs.toList.mapM fun i => liftCoreM (realizeGlobalConstNoOverload i)
  liftTermElabM <| deriveRestrictedRec newName recName kept renamed spec folds

/-- `derive_split_rec R' from R splitting T [c₁ "p₁", …] (fprefixing [j, …])? (folding [A, …])?`:
    the recursor `R` of a mutual block in which every motive with an index of the
    enumeration `T` is split into one motive per constructor `cᵢ` of `T` (in the given
    order, the index removed), and every minor premise with a binder of type `T` is split
    into one minor premise per constructor (named with the prefix `pᵢ`; the copies with a
    hypothesis `cᵢ = c'` are dropped, and equations `cᵢ = cᵢ` are removed). The motives are
    renamed `motive_1, motive_2, …` in the order: the split motives for `c₁`, …, the split
    motives for `cₙ`, the other motives. The conclusion is the one of `R`, with the old
    motive read off the new ones by case analysis on the index. -/
def deriveSplitRec (newName recName : Name) (fprefix : List Nat) (T : Name)
    (order : List (Name × String)) (folds : List Name) : MetaM Unit := do
  let pats ← folds.toArray.mapM mkFoldPat
  let info ← getRecLike recName
  let us := info.levelParams.map mkLevelParam
  let some (.inductInfo ii) := (← getEnv).find? T | throwError "{T} is not an inductive"
  let ctors := ii.ctors
  forallTelescope info.type fun xs body => do
    let np := info.numParams
    let nm := info.numMotives
    let params := xs[0:np].toArray
    let motives := xs[np:np + nm].toArray
    let minors := xs[np + nm:np + nm + info.numMinors].toArray
    let rest := xs[np + nm + info.numMinors:].toArray
    let mut motivePos : Array (Option Nat) := #[]
    for i in [0:nm] do
      motivePos := motivePos.push (← forallTelescope (← inferType motives[i]!) fun ys _ =>
        specPos T ys)
    -- new motives: (old index, constructor)
    let mut entries : Array (Nat × Option Name) := #[]
    for (c, _) in order do
      for i in [0:nm] do
        if motivePos[i]!.isSome then entries := entries.push (i, some c)
    for i in [0:nm] do
      if motivePos[i]!.isNone then entries := entries.push (i, none)
    let mut decls : Array (Name × BinderInfo × Expr) := #[]
    let mut k := 1
    for (i, c?) in entries do
      let mty ← inferType motives[i]!
      let ty ← match c?, motivePos[i]! with
        | some c, some p => forallTelescope mty fun ys b => instBinder ys p (mkConst c) b
        | _, _ => pure mty
      decls := decls.push (Name.mkSimple s!"motive_{k}", BinderInfo.default, ty)
      k := k + 1
    withLocalDecls (decls.map fun (n, bi, t) => (n, bi, fun _ => pure t)) fun newMotives => do
    let idxOf (i : Nat) (c? : Option Name) : Nat :=
      (entries.findIdx? (· == (i, c?))).getD 0
    let mut motiveVals : Array Expr := #[]
    for i in [0:nm] do
      let mty ← inferType motives[i]!
      match motivePos[i]! with
      | none => motiveVals := motiveVals.push newMotives[idxOf i none]!
      | some p =>
        motiveVals := motiveVals.push (← forallTelescope mty fun ys _ => do
          let major := ys[ys.size - 1]!
          let majTy ← inferType major
          let x := ys[p]!
          let cmotive ← mkLambdaFVars #[x] (← mkArrow majTy (mkSort Level.zero))
          let mut alts : Array Expr := #[]
          for d in ctors do
            let alt ← withLocalDeclD `h (majTy.replaceFVar x (mkConst d)) fun h => do
              let args := (ys[:p].toArray ++ ys[p + 1:ys.size - 1].toArray).push h
              mkLambdaFVars #[h] (mkAppN newMotives[idxOf i (some d)]! args)
            alts := alts.push alt
          mkLambdaFVars ys (mkAppN (mkConst (T ++ `casesOn) [Level.one])
            ((#[cmotive, x] ++ alts).push major)))
    let subst (e : Expr) : MetaM Expr := Core.betaReduce (e.replaceFVars motives motiveVals)
    let rw (e : Expr) : MetaM Expr := Meta.transform e (post := fun t => do
      match motives.idxOf? t.getAppFn with
      | none => return .continue
      | some i =>
        let args := t.getAppArgs
        if args.isEmpty then return .continue
        match motivePos[i]! with
        | none => return .done (mkAppN newMotives[idxOf i none]! args)
        | some p => match (← whnf args[p]!).constName? with
          | some d => return .done (mkAppN newMotives[idxOf i (some d)]!
              (args[:p].toArray ++ args[p + 1:].toArray))
          | none => return .done (← Core.betaReduce (mkAppN motiveVals[i]! args)))
    let cleanTy (ty : Expr) : MetaM Expr := forallTelescope ty fun ys concl => do
      let ys' ← ys.filterM fun y => return !(← isTrivialHyp (← inferType y))
      let mut eqs : Array Expr := #[]
      let mut refls : Array Expr := #[]
      for y in ys do
        let yty ← inferType y
        if isReflConstEq yty then
          eqs := eqs.push y
          refls := refls.push (← mkEqRefl (yty.appFn!.appArg!))
        else if ← isSpecTrivial yty then
          eqs := eqs.push y
          refls := refls.push (← specTrivialProof yty)
      return (← mkForallFVars ys' (concl.replaceFVars eqs refls)).replaceFVars eqs refls
    -- minors: position of the `T` binder
    let mut minorPos : Array (Option Nat) := #[]
    for mi in minors do
      minorPos := minorPos.push (← forallTelescope (← mi.fvarId!.getDecl).type fun ys _ =>
        specPos T ys)
    let mut newMinorDecls : Array (Name × BinderInfo × Expr) := #[]
    -- `(minor index, constructor)` ↦ index of the new minor premise
    let mut table : Array ((Nat × Option Name) × Nat) := #[]
    for (c, pfx) in order do
      for idx in [0:minors.size] do
        let some p := minorPos[idx]! | continue
        let decl ← minors[idx]!.fvarId!.getDecl
        let ty ← forallTelescope decl.type fun ys concl => do
          rw (← instBinder ys p (mkConst c) concl)
        let vacuous ← forallTelescope ty fun ys _ =>
          ys.anyM fun y => return isVacuousHyp T ctors (← inferType y)
        if vacuous then continue
        let base := decl.userName.eraseMacroScopes.toString
        let name := if pfx == "" then Name.mkSimple base else Name.mkSimple (pfx ++ capitalize base)
        table := table.push ((idx, some c), newMinorDecls.size)
        newMinorDecls := newMinorDecls.push (name, decl.binderInfo, ← cleanTy ty)
    for idx in [0:minors.size] do
      if minorPos[idx]!.isSome then continue
      let decl ← minors[idx]!.fvarId!.getDecl
      let some jm ← conclusionMotive motives decl.type | throwError "unexpected minor premise"
      let base := decl.userName.eraseMacroScopes.toString
      let name := if fprefix.contains (jm + 1) then Name.mkSimple ("f" ++ capitalize base)
        else Name.mkSimple base
      table := table.push ((idx, none), newMinorDecls.size)
      newMinorDecls := newMinorDecls.push (name, decl.binderInfo, ← cleanTy (← rw decl.type))
    withLocalDecls (newMinorDecls.map fun (n, bi, t) => (n, bi, fun _ => pure t))
        fun newMinors => do
      let lookup (key : Nat × Option Name) : Option Nat :=
        (table.find? (·.1 == key)).map (·.2)
      let applyMinor (j : Option Nat) (ys : Array Expr) (concl : Expr) : MetaM Expr := do
        match j with
        | some j =>
            let ys' ← ys.filterM fun y => return !(← isTrivialHypWhnf (← inferType y))
            return mkAppN newMinors[j]! ys'
        | none => dischargeVacuous T ctors ys concl
      let mut minorVals : Array Expr := #[]
      for idx in [0:minors.size] do
        let ty ← subst (← minors[idx]!.fvarId!.getDecl).type
        match minorPos[idx]! with
        | none =>
            minorVals := minorVals.push (← forallTelescope ty fun ys concl => do
              mkLambdaFVars ys (← applyMinor (lookup (idx, none)) ys concl))
        | some p =>
            minorVals := minorVals.push (← forallTelescope ty fun ys concl => do
              let x := ys[p]!
              let F ← mkForallFVars ys[p + 1:].toArray concl
              let cmotive ← mkLambdaFVars #[x] F
              let mut alts : Array Expr := #[]
              for d in ctors do
                let alt ← forallTelescope (F.replaceFVar x (mkConst d)) fun zs concl => do
                  mkLambdaFVars zs (← applyMinor (lookup (idx, some d)) (ys[:p].toArray ++ zs)
                      concl)
                alts := alts.push alt
              let cases := mkAppN (mkConst (T ++ `casesOn) [Level.zero]) (#[cmotive, x] ++ alts)
              mkLambdaFVars ys[:p + 1].toArray cases)
      let value := mkAppN (mkConst recName us) (params ++ motiveVals ++ minorVals ++ rest)
      let binders := params ++ newMotives ++ newMinors ++ rest
      let type ← mkForallFVars binders (← subst body)
      let value ← mkLambdaFVars binders value
      let type := foldAbbrevs pats (← instantiateMVars type)
      let value ← instantiateMVars value
      addDecl (.thmDecl { name := newName, levelParams := info.levelParams, type, value })

syntax (name := deriveSplitRecCmd) "derive_split_rec " ident " from " ident
  " splitting " ident " [" (ident str),* "]" (" fprefixing " "[" num,* "]")?
  (" folding " "[" ident,* "]")? : command

@[command_elab deriveSplitRecCmd]
def elabDeriveSplitRec : CommandElab := fun stx => do
  let ns ← getCurrNamespace
  let newName := ns ++ stx[1].getId
  let recName ← liftCoreM <| realizeGlobalConstNoOverload stx[3]
  let T ← liftCoreM <| realizeGlobalConstNoOverload stx[5]
  let mut order : List (Name × String) := []
  for e in stx[7].getSepArgs do
    let c ← liftCoreM <| realizeGlobalConstNoOverload e[0]
    order := order ++ [(c, e[1].isStrLit?.getD "")]
  let fpre := if stx[9].isNone then [] else
    stx[9][2].getSepArgs.toList.filterMap (·.isNatLit?)
  let folds ← if stx[10].isNone then pure [] else
    stx[10][2].getSepArgs.toList.mapM fun i => liftCoreM (realizeGlobalConstNoOverload i)
  liftTermElabM <| deriveSplitRec newName recName fpre T order folds

/-- `derive_unfolded T' from T unfolding [N, …]` adds the theorem `T'`, proved by `T`,
    whose statement is the statement of `T` with the definitions of the namespaces
    `N, …` (relative to the current namespace) unfolded (`deltaExpand`). Lets a theorem with very large hypotheses be stated through
    small definitions, each elaborated separately, and used with its hypotheses
    spelled out. -/
syntax (name := deriveUnfoldedCmd) "derive_unfolded " ident " from " ident
  " unfolding " "[" ident,* "]" : command

@[command_elab deriveUnfoldedCmd]
def elabDeriveUnfolded : CommandElab := fun stx => do
  let ns ← getCurrNamespace
  let newName := ns ++ stx[1].getId
  let src ← liftCoreM <| realizeGlobalConstNoOverload stx[3]
  let prefixes := stx[6].getSepArgs.toList.map fun i => ns ++ i.getId
  liftTermElabM do
    let ci ← getConstInfo src
    let type ← Meta.deltaExpand ci.type (fun n => prefixes.any (·.isPrefixOf n))
    let value := mkConst src (ci.levelParams.map mkLevelParam)
    addDecl (.thmDecl { name := newName, levelParams := ci.levelParams, type, value })

end BorrowCheck.Tactics

end
