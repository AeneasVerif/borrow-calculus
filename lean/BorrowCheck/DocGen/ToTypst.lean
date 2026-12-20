import BorrowCheck.DocGen.Attr
import Lean
-- `Set.ofPred` (the set-builder `{x | p x}`) is matched by name below; the
-- statement rules build their outcome sets with it.
import Mathlib.Data.Set.Basic

/-!
# Rendering annotated judgements to typst

Walks every declaration marked with `@[rules ...]` and emits a typst `#figure`.
Inductive judgements use their constructors. Recursive proposition-valued definitions
use their equation theorems: matches/conditionals branch into separate rules,
existential/let binders are opened as rule variables, and conjunctions become premises.
Premises of the exact shape `variable = expr` are substituted away before rendering.
-/

open Lean Lean.Meta

namespace BorrowCheck.DocGen

/-- Monad for rendering: `MetaM` plus a set of unmapped constant names (warnings). -/
abbrev TypstM := StateRefT (Array Name) MetaM

/-- Record a constant we did not know how to render. -/
def warnUnmapped (n : Name) : TypstM Unit :=
  modify fun s => if s.contains n then s else s.push n

/-- Capitalize the first character of a string. -/
def capitalize (s : String) : String :=
  match s.toList with
  | []      => ""
  | c :: cs => c.toUpper.toString ++ String.ofList cs

/-- The typst symbol name for a Greek/script unicode letter, if any. -/
def greekName? (c : Char) : Option String :=
  match c with
  | 'Γ' => some "Gamma" | 'Ω' => some "Omega" | 'Δ' => some "Delta"
  | 'Σ' => some "Sigma" | 'Π' => some "Pi"    | 'α' => some "alpha"
  | 'β' => some "beta"  | 'γ' => some "gamma" | 'δ' => some "delta"
  | 'τ' => some "tau"   | 'σ' => some "sigma" | 'ρ' => some "rho"
  | 'λ' => some "lambda"| 'μ' => some "mu"    | 'ν' => some "nu"
  | 'ω' => some "omega" | 'ℓ' => some "ell"   | 'ε' => some "epsilon"
  | 'υ' => some "upsilon" | 'κ' => some "kappa" | 'ι' => some "iota"
  | 'η' => some "eta"   | 'ζ' => some "zeta"  | 'φ' => some "phi"
  | _   => none

/-- Convert a unicode subscript digit to the corresponding ascii digit. -/
def subDigit? (c : Char) : Option Char :=
  "₀₁₂₃₄₅₆₇₈₉".toList.idxOf? c |>.map (fun i => Char.ofNat ('0'.toNat + i))

/-- Ascii identifiers that are typst math symbols and should be emitted bare (unquoted)
    so typst renders the corresponding glyph (e.g. the binder `Pi` → the symbol Π). -/
def typstSymbolNames : List String :=
  ["Alpha", "Beta", "Pi", "Gamma", "Omega", "Delta", "Sigma", "Lambda", "Phi", "Psi", "Theta",
   "alpha", "beta", "gamma", "delta", "tau", "sigma", "rho", "lambda", "mu", "nu",
   "omega", "pi", "phi", "psi", "theta", "epsilon", "upsilon", "kappa", "iota", "eta", "zeta"]

/-- Render a run of characters to typst math: Greek letters become their symbol names,
    ascii-letter runs of length ≥ 2 are quoted (typst errors on bare multi-letter idents)
    unless they name a typst symbol; single letters / primes / digits are emitted verbatim. -/
partial def renderRun (cs : List Char) : String :=
  let rec go (cs : List Char) (buf : String) (acc : String) : String :=
    let flush :=
      if buf.isEmpty then acc
      else if buf.length == 1 || typstSymbolNames.contains buf then acc ++ buf
      else acc ++ "\"" ++ buf ++ "\""
    match cs with
    | [] => flush
    | c :: rest =>
      match greekName? c with
      | some g =>
        -- A Greek symbol only needs a trailing space before another letter/Greek symbol
        -- (to avoid token merging). Before primes, subscripts, digits, etc. the space
        -- would push the decoration away from the symbol, so we omit it.
        let sep := match rest with
          | c' :: _ => if c'.isAlpha || (greekName? c').isSome then " " else ""
          | [] => ""
        go rest "" (flush ++ g ++ sep)
      | none =>
        -- Digits continue a letter run: typst also reads `u32` as one identifier.
        if c.isAlpha || (c.isDigit && !buf.isEmpty) then go rest (buf.push c) acc
        else go rest "" (flush ++ c.toString)
  (go cs "" "").trimAsciiEnd.toString

#guard renderRun "u32".toList = "\"u32\""

private def translateNameAux (n : Name) (sharedSubscript : Bool) : String := Id.run do
  let cs := (n.eraseMacroScopes.toString (escape := false)).toList
  if let some i := cs.idxOf? '_' then
    let base := cs.take i
    let sub := cs.drop (i + 1)
    let unprimedBase := base.filter (· != '\'')
    if sharedSubscript && sub == ['s'] &&
        (unprimedBase == ['α'] || unprimedBase == ['τ']) then
      return s!"{renderRun base}_(\"&\")"
    -- Inner underscores separate subscript parts: `τ_f_b_0` renders as `tau_(f,b,0)`.
    let subParts := ((String.ofList sub).splitOn "_").map (renderRun ·.toList)
    return s!"{renderRun base}_({",".intercalate subParts})"
  let subChars := (cs.reverse.takeWhile (fun c => (subDigit? c).isSome)).reverse
  if !subChars.isEmpty then
    let base := cs.take (cs.length - subChars.length)
    let subAscii := String.ofList (subChars.map (fun c => (subDigit? c).get!))
    return s!"{renderRun base}_({subAscii})"
  return renderRun cs

/-- Translate a Lean binder name, preserving the established shared-view shorthand. -/
def translateName (n : Name) : String :=
  translateNameAux n true

#guard translateNameAux (.mkSimple "τ_s") false = "tau_(s)"
#guard translateName (.mkSimple "τ_s") = "tau_(\"&\")"
#guard translateNameAux (.mkSimple "τ'_s") false = "tau'_(s)"
#guard translateName (.mkSimple "τ_p_0") = "tau_(p,0)"
#guard translateName (.mkSimple "τ_f_0") = "tau_(f,0)"
#guard translateName (.mkSimple "τ'_p_0") = "tau'_(p,0)"
#guard translateName (.mkSimple "τ_f_b_0") = "tau_(f,b,0)"
#guard translateName (.mkSimple "τ_f_b") = "tau_(f,b)"
#guard translateName (.mkSimple "τ_s_l") = "tau_(s,l)"
#guard translateName (.mkSimple "τ_seq") = "tau_(\"seq\")"

/-- The explicit-argument subset of `args`, according to the binder info of `fn`. -/
def explicitArgs (fn : Name) (args : Array Expr) : MetaM (Array Expr) := do
  let info ← getConstInfo fn
  forallTelescopeReducing info.type fun params _ => do
    let mut out := #[]
    for i in [0:args.size] do
      if i < params.size then
        let decl ← params[i]!.fvarId!.getDecl
        if decl.binderInfo.isExplicit then
          out := out.push args[i]!
      else
        out := out.push args[i]!
    return out

/-- For each explicit argument of `fn`, whether it is an optional parameter
    (`(x : T := d)`) instantiated with its closed default `d`. The reference
    leaves such arguments implicit, so they are not rendered. -/
def defaultedExplicitArgs (fn : Name) (args : Array Expr) : MetaM (Array Bool) := do
  let info ← getConstInfo fn
  forallTelescopeReducing info.type fun params _ => do
    let mut out := #[]
    for i in [0:args.size] do
      if i < params.size then
        let decl ← params[i]!.fvarId!.getDecl
        if decl.binderInfo.isExplicit then
          let arg := (← instantiateMVars args[i]!).cleanupAnnotations
          let isDefault := match decl.type.getOptParamDefault? with
            | some d => !d.hasFVar && !d.hasMVar && arg == d
            | none => false
          out := out.push isDefault
      else
        out := out.push false
    return out

def explicitBinderNames (decl : Name) : MetaM (Array Name) := do
  let info ← getConstInfo decl
  forallTelescopeReducing info.type fun params _ => do
    let mut names := #[]
    for param in params do
      let ldecl ← param.fvarId!.getDecl
      if ldecl.binderInfo.isExplicit then
        names := names.push ldecl.userName
    return names

/-- If `e` is a fully literal list `a :: b :: … :: []`, return its elements; otherwise `none`
    (e.g. `a :: tail` where `tail` is a variable). Used to render literal lists as `[a, b, …]`. -/
partial def litListElems? (e : Expr) : Option (Array Expr) :=
  let (fn, args) := e.getAppFnArgs
  if fn == ``List.nil then
    some #[]
  else if fn == ``List.cons && args.size == 3 then
    (litListElems? args[2]!).map (fun rest => #[args[1]!] ++ rest)
  else
    none

/-- Whether `e` renders as reference notation — either through a `@[typst]`
    mapping or through one of the built-in indexing renderings — rather than
    through the generic structure-projection fallback. -/
def rendersAsNotation (e : Expr) : MetaM Bool := do
  match e.getAppFn.constName? with
  | some n =>
    if n == ``GetElem?.getElem? || n == ``GetElem.getElem then
      return true
    return (typstEntry? (← getEnv) n).isSome
  | none => return false

/-- The body of a definition under its parameters. -/
private def lambdaBody : Expr → Expr
  | .lam _ _ body _ => lambdaBody body
  | body => body

/-- If `e` is an instance of the body of a `@[typstFold]` abbreviation, the
    corresponding application of the abbreviation (the first registered one). -/
def foldAbbrev? (e : Expr) : MetaM (Option Expr) := do
  let env ← getEnv
  let some fn := e.getAppFn.constName? | return none
  for abbr in typstFoldExt.getState env do
    let some value := (env.find? abbr).bind (·.value?) | continue
    unless (lambdaBody value).getAppFn.constName? == some fn do continue
    let folded? ← withoutModifyingState do
      let c ← mkConstWithFreshMVarLevels abbr
      let (xs, _, _) ← forallMetaTelescope (← inferType c)
      let lhs := mkAppN c xs
      let some rhs ← unfoldDefinition? lhs | return none
      let rhs ← whnfCore rhs
      unless ← withReducible (isDefEq rhs e) do return none
      let lhs ← instantiateMVars lhs
      return if lhs.hasExprMVar then none else some lhs
    if folded?.isSome then
      return folded?
  return none

mutual

/-- Does `e` need parentheses when used as an ungrouped argument? -/
partial def needsParens (e : Expr) : MetaM Bool := do
  let (fn, args) := e.getAppFnArgs
  if fn == ``List.nil || fn.isAnonymous then
    return false
  if fn == ``List.cons then
    return (litListElems? e).isNone
  if fn == ``HAppend.hAppend || fn == ``HAdd.hAdd || fn == ``Bool.not then
    return true
  if let some folded ← foldAbbrev? e then
    return ← needsParens folded
  match typstEntry? (← getEnv) fn with
  | some entry =>
      return entry.parenthesize && !(← explicitArgs fn args).isEmpty
  | none   => return false

/-- Render the explicit data arguments of a mapped declaration. Proof arguments
    are omitted; grouping metadata retains the original explicit-argument indices. -/
partial def mappedArgs
    (entry : TypstEntry) (fn : Name) (args : Array Expr) :
    TypstM (Array String) := do
  let expl ← explicitArgs fn args
  let defaulted ← defaultedExplicitArgs fn args
  let mut renderedArgs := #[]
  for i in [:expl.size] do
    let arg := expl[i]!
    if (← isProof arg) || defaulted[i]?.getD false then
      continue
    let (argFn, argArgs) := arg.getAppFnArgs
    let optionalAdtLifetimes := entry.name == "avadt" && i == 3
    let explicitOptionalArgument :=
      (entry.name == "avdmb" && i == 5) ||
      (entry.name == "avdsb" && i == 3) ||
      (entry.name == "avbot" && i == 0) ||
      (entry.name == "avlit" && i == 0) ||
      optionalAdtLifetimes ||
      (entry.name == "prawcyclicrepr" && i > 0)
    let rendered ← if explicitOptionalArgument && argFn == ``Option.some then
      let someArg := s!"#psome(${← ppArg argArgs[1]!}$)"
      pure (if optionalAdtLifetimes then s!"({someArg})" else someArg)
    else if explicitOptionalArgument && argFn == ``Option.none then
      pure "#pnone"
    else if entry.argGrouped[i]?.getD false then
      ppTypst arg
    else
      ppArg arg
    renderedArgs := renderedArgs.push s!"${rendered}$"
  return renderedArgs

/-- Render `e` as typst math content (without surrounding `$`). -/
partial def ppTypst (e : Expr) : TypstM String := do
  let e := e.cleanupAnnotations
  match e with
  | .fvar fid =>
    let decl ← fid.getDecl
    let ty ← whnf (← inferType e)
    let uname := decl.userName.eraseMacroScopes.toString
    let base := if uname.endsWith "?" then (uname.dropEnd 1).toString else uname
    let listTy ← whnf (if ty.isAppOf ``Option then ty.getAppArgs[0]! else ty)
    if listTy.isAppOf ``List then
      if (← whnf listTy.getAppArgs[0]!).isAppOf ``Option then
        let itemName :=
          if base.endsWith "s'" then (base.dropEnd 2).toString ++ "'"
          else if base.endsWith "s" then (base.dropEnd 1).toString
          else base
        let vector := s!"#ov(${translateName (Name.mkSimple itemName)}^?$)"
        return if ty.isAppOf ``Option then s!"{vector}^?" else vector
    if ty.isAppOf ``Option then
      let tagTy ← whnf ty.getAppArgs[0]!
      if tagTy.isAppOf ``Prod then
        let symbolTy ← whnf tagTy.getAppArgs[0]!
        if symbolTy.isConstOf `BorrowCheck.BC.SymbolicId &&
            tagTy.getAppArgs[1]!.isConstOf ``Bool then
          return translateName decl.userName
      -- Optional values carry a `?` decoration in the reference. A binder that
      -- is *already* spelled with a trailing `?` (such as `n?`) must not gain a
      -- second one: strip it and let the decoration supply it.
      return s!"{translateName (Name.mkSimple base)}^?"
    return translateNameAux decl.userName (!ty.isAppOf ``List)
  | .lit (.natVal n) => return toString n
  | .lit (.strVal s) => return s
  | .lam .. =>
    return ← lambdaTelescope e fun xs body => do
      let names ← xs.mapM fun x => do
        return translateName (← x.fvarId!.getDecl).userName
      return s!"({String.intercalate ", " names.toList} |-> {← ppTypst body})"
  | _ =>
    if e.isConstOf ``Bool.true then
      return "#lltrue"
    if e.isConstOf ``Bool.false then
      return "#llfalse"
    -- A trivially satisfied clause. Rule rendering drops `True` premises, but a
    -- defining equation may have it as its whole right-hand side, which the
    -- reference spells out as the keyword.
    if e.isConstOf ``True then
      return "#lltrue"
    if e.isConstOf ``False then
      return "#llfalse"
    -- A non-dependent `∀` is an implication: render it with an arrow rather
    -- than as a quantifier over an anonymous binder.
    if e.isArrow then
      return s!"{← ppTypst e.bindingDomain!} arrow.r.double {← ppTypst e.bindingBody!}"
    if e.isForall then
      -- `∀ x (hx : x < n), P` and `∀ x (hx : x ∈ s), P` have idiomatic renderings
      let bounded? ← forallBoundedTelescope e (some 2) fun xs body => do
        if xs.size == 2 then
          let constraintTy ← inferType xs[1]!
          let (constraintFn, constraintArgs) := constraintTy.getAppFnArgs
          let name ← ppTypst xs[0]!
          if constraintFn == ``LT.lt &&
              constraintArgs[constraintArgs.size - 2]! == xs[0]! then
            let upper := constraintArgs[constraintArgs.size - 1]!
            return some s!"forall {name} < {← ppTypst upper}, {← ppTypst body}"
          if constraintFn == ``Membership.mem &&
              constraintArgs[constraintArgs.size - 1]! == xs[0]! then
            let collection := constraintArgs[constraintArgs.size - 2]!
            return some s!"forall {name} in {← ppTypst collection}, {← ppTypst body}"
          -- `∀ x (hx : x ∉ s), P`: the negated membership binder is spelled the
          -- same way in the reference, with `∉` under the quantifier.
          if constraintFn == ``Not && constraintArgs.size == 1 then
            let (innerFn, innerArgs) := constraintArgs[0]!.getAppFnArgs
            if innerFn == ``Membership.mem &&
                innerArgs[innerArgs.size - 1]! == xs[0]! then
              let collection := innerArgs[innerArgs.size - 2]!
              return some
                s!"forall {name} in.not {← ppTypst collection}, {← ppTypst body}"
        return none
      if let some rendered := bounded? then
        return rendered
      /- Otherwise peel a *single* binder and recurse. Taking the whole
         telescope at once would swallow the non-dependent binders further along
         and print them as anonymous quantifiers (`∀ n a a a, …`), silently
         dropping the hypotheses they stand for; recursing lets each of those be
         picked up by the `isArrow` case above and rendered as an implication. -/
      return ← forallBoundedTelescope e (some 1) fun xs body => do
        let name ← ppTypst xs[0]!
        return s!"forall {name}, {← ppTypst body}"
    let appFn := e.getAppFn
    if let .fvar _ := appFn then
      let fnName ← ppTypst appFn
      -- proof arguments (`cont o ho`) are left implicit, as in the reference
      let dataArgs ← e.getAppArgs.filterM fun a => do return !(← isProof a)
      let renderedArgs ← dataArgs.mapM ppArg
      return s!"{fnName} \\({String.intercalate ", " renderedArgs.toList}\\)"
    let (fn, args) := e.getAppFnArgs
    if fn == `BorrowCheck.LLBCA.Literal.mk then
      return s!"({← ppTypst args[0]!}, {← ppArg args[1]!})"
    -- Structural list syntax
    if fn == ``List.nil then
      return "#nil"
    if fn == ``List.cons then
      -- Fully literal list `a :: b :: … :: []` renders as `[a, b, …]`; a `a :: tail` with a
      -- non-literal tail renders with cons syntax `a :: tail`.
      match litListElems? e with
      | some elems =>
        let parts ← elems.mapM ppArg
        return s!"[{String.intercalate ", " parts.toList}]"
      | none =>
        let hd ← ppArg args[1]!
        let tl ← ppArg args[2]!
        return s!"{hd} :: {tl}"
    -- List append `a ++ b` (place-projection concatenation): infix `plus.double`, as in the
    -- hand-written reference (`pi pconcat [*]`).
    if fn == ``HAppend.hAppend then
      let a ← ppArg args[args.size - 2]!
      let b ← ppArg args[args.size - 1]!
      return s!"{a} plus.double {b}"
    -- Arithmetic `a + b`
    if fn == ``HAdd.hAdd then
      let a ← ppArg args[args.size - 2]!
      let b ← ppArg args[args.size - 1]!
      return s!"{a} + {b}"
    -- Boolean negation `!b`
    if fn == ``Bool.not then
      return s!"not {← ppArg args[args.size - 1]!}"
    if fn == ``Function.Injective then
      let σ ← ppArg args[args.size - 1]!
      return s!"{σ} : #kw(\"Lifetime\") arrow #kw(\"Lifetime\") quad \
        #kw(\"injective\") thin {σ}"
    -- Tuples `(a, b, …)` (right-nested `Prod.mk` flattened)
    if fn == ``Prod.mk then
      let a ← ppTypst args[2]!
      let b ← ppTypst args[3]!
      let inner := if b.startsWith "(" && b.endsWith ")" then b.drop 1 |>.dropEnd 1 else b
      return s!"({a}, {inner})"
    -- `if c then a else b` occurring inside a term (the reference spells the
    -- conditional out the same way, e.g. in `ReorgEnd-MutableBorrow-Kill`).
    if fn == ``ite && args.size ≥ 5 then
      let cond ← ppTypst args[args.size - 4]!
      let yes ← ppArg args[args.size - 2]!
      let no ← ppArg args[args.size - 1]!
      return s!"#kw(\"if\") thin {cond} thin #kw(\"then\") thin {yes} \
        thin #kw(\"else\") thin {no}"
    -- Options are normally implicit in judgements: `some a` renders as `a`
    -- and `none` as `∅`. LLBCα constructors with explicit optional values are
    -- handled by `mappedArgs`.
    if fn == ``Option.some then
      return (← ppTypst args[1]!)
    /- The operator groups `⊙_arith`, `⊙_cmp`, `⊙_bit` and `⊙_shift` are
       sub-grammars of the binary operators `⊙` in the reference: their
       injections are implicit. -/
    if fn == `BorrowCheck.BC.BinOp.arith || fn == `BorrowCheck.BC.BinOp.cmp ||
        fn == `BorrowCheck.BC.BinOp.bit || fn == `BorrowCheck.BC.BinOp.shift then
      return (← ppTypst args[0]!)
    -- The PL entry point keeps its `u32` values as `UInt32`s; their injection
    -- into the bit vectors of integer literals is implicit in the reference.
    if fn == ``UInt32.toBitVec then
      return (← ppTypst args[args.size - 1]!)
    -- Free lifetimes are injected into lifetime variables (free or bound) by
    -- coercions that the reference leaves implicit.
    if fn == `BorrowCheck.BC.LftVar.free || fn == `BorrowCheck.BC.LftVar.ofOpt ||
        fn == `BorrowCheck.BC.LftVar.bound then
      return (← ppTypst args[args.size - 1]!)
    -- A constructor field coerces to its type (`T_d.C_n.fields[k]` denotes both).
    if fn == `BorrowCheck.BC.Field.type then
      return (← ppTypst args[args.size - 1]!)
    -- The coercion of an optional free lifetime (or of a list of them) into the
    -- lifetimes of a type is elaborated as a monadic lift
    -- `do let a ← x; pure (LftVar.free a)`, which is equally implicit.
    if fn == ``Bind.bind && args.size == 6 then
      if let .lam _ _ body _ := args[5]! then
        if body.getAppFn.isConstOf ``Pure.pure &&
            (body.find? (fun e => e.isConstOf `BorrowCheck.BC.LftVar.free ||
              e.isConstOf `BorrowCheck.BC.LftVar.ofOpt)).isSome then
          return (← ppTypst args[4]!)
    -- The coercion of a constraint between optional free lifetimes into the
    -- constraints of a type (`LftOptConstraint.toVar`) is implicit.
    if fn == `BorrowCheck.BC.LftOptConstraint.toVar && args.size == 1 then
      return (← ppTypst args[0]!)
    -- The coercion of a finite set into a set is implicit.
    if fn == `SetLike.coe then
      return (← ppTypst args[args.size - 1]!)
    -- `⋃ (x) (hx : x ∈ s), t`: an indexed union, `⋃_(x ∈ s) t` (`⋃_x t` when
    -- the index is not bounded by a membership).
    if fn == `Set.iUnion && args.size == 3 && args[2]!.isLambda then
      return ← lambdaBoundedTelescope args[2]! 1 fun xs body => do
        let name ← ppTypst xs[0]!
        let (bfn, bargs) := body.getAppFnArgs
        if bfn == `Set.iUnion && bargs.size == 3 && bargs[2]!.isLambda then
          let (mfn, margs) := bargs[1]!.getAppFnArgs
          if mfn == ``Membership.mem && margs[margs.size - 1]! == xs[0]! then
            return ← lambdaBoundedTelescope bargs[2]! 1 fun _ inner => do
              return s!"union.big_({name} in {← ppTypst margs[margs.size - 2]!}) \
                {← ppArg inner}"
        return s!"union.big_({name}) {← ppArg body}"
    -- Set literals `{a, b, c}`: chains of insertions ending with a singleton.
    if fn == ``Insert.insert then
      let rec elems (e : Expr) (acc : Array Expr) : Option (Array Expr) :=
        let (f, as) := e.getAppFnArgs
        if f == ``Insert.insert && as.size ≥ 2 then
          elems as[as.size - 1]! (acc.push as[as.size - 2]!)
        else if f == ``Singleton.singleton && as.size ≥ 1 then
          some (acc.push as[as.size - 1]!)
        else none
      if let some es := elems e #[] then
        let parts ← es.mapM ppTypst
        return "{" ++ String.intercalate ", " parts.toList ++ "}"
    if fn == ``Option.none then
      return "emptyset"
    -- The empty finite set: a typeclass projection with no operands, so it must
    -- be mapped before the generic structure-projection case below turns it
    -- into `instance.emptyCollection`.
    if fn == ``EmptyCollection.emptyCollection then
      return "emptyset"
    if fn == ``Membership.mem then
      -- `Membership.mem coll elem`  (collection first in current Lean)
      return s!"{← ppArg args[args.size - 1]!} in {← ppArg args[args.size - 2]!}"
    -- Order comparisons are typeclass projections, so they must be rendered
    -- infix before the generic structure-projection fallback below.
    if fn == ``LT.lt then
      return s!"{← ppArg args[args.size - 2]!} < {← ppArg args[args.size - 1]!}"
    if fn == ``LE.le then
      -- On finite sets and sets, `≤` is inclusion.
      if args.size ≥ 1 && (args[0]!.isAppOf `Finset || args[0]!.isAppOf ``Set) then
        return s!"{← ppArg args[args.size - 2]!} subset.eq {← ppArg args[args.size - 1]!}"
      return s!"{← ppArg args[args.size - 2]!} <= {← ppArg args[args.size - 1]!}"
    -- List operations exposed by tuple rules.
    if fn == ``List.length then
      return s!"{← ppArg args[args.size - 1]!}.#kw(\"length\")"
    if fn == ``GetElem.getElem then
      return s!"{← ppArg args[args.size - 3]!}_({← ppArg args[args.size - 2]!})"
    if fn == ``GetElem?.getElem? then
      return s!"{← ppArg args[args.size - 2]!}_({← ppArg args[args.size - 1]!})"
    if fn == ``List.set then
      return s!"#kw(\"set\")\\({← ppArg args[args.size - 3]!}, \
        {← ppArg args[args.size - 2]!}, {← ppArg args[args.size - 1]!}\\)"
    if fn == ``List.take then
      return s!"#kw(\"take\")\\({← ppArg args[args.size - 1]!}, \
        {← ppArg args[args.size - 2]!}\\)"
    if fn == ``List.drop then
      return s!"#kw(\"drop\")\\({← ppArg args[args.size - 1]!}, \
        {← ppArg args[args.size - 2]!}\\)"
    if fn == ``List.Nodup then
      return s!"#kw(\"nodup\")\\({← ppArg args[args.size - 1]!}\\)"
    if fn == ``List.reverse then
      return s!"#kw(\"reverse\")\\({← ppArg args[args.size - 1]!}\\)"
    if fn == ``List.zip then
      return s!"#kw(\"zip\")\\({← ppArg args[args.size - 2]!}, \
        {← ppArg args[args.size - 1]!}\\)"
    if fn == ``List.range then
      return s!"#kw(\"range\")\\({← ppArg args[args.size - 1]!}\\)"
    if fn == ``List.map then
      -- `map some ᾱ` injects concrete lifetimes into optional ones; as for
      -- `Option.some` above, that coercion is invisible in the judgements.
      let f := args[args.size - 2]!
      if f.getAppFn.isConstOf ``Option.some || f.getAppFn.isConstOf `BorrowCheck.BC.LftVar.free ||
          f.getAppFn.isConstOf `BorrowCheck.BC.LftVar.ofOpt ||
          f.getAppFn.isConstOf `BorrowCheck.BC.LftOptConstraint.toVar then
        return ← ppArg args[args.size - 1]!
      -- `ρ · υ⃗`: the renaming of a vector of values is written pointwise.
      if f.isAppOfArity `BorrowCheck.LLBCA.Value.rename 1 then
        return s!"#prename(${← ppTypst f.appArg!}$, ${← ppTypst args[args.size - 1]!}$)"
      return s!"#kw(\"map\")\\({← ppArg f}, {← ppArg args[args.size - 1]!}\\)"
    if fn == ``OfNat.ofNat then
      return ← ppTypst args[1]!
    if fn.toString == "BorrowCheck.LLBCA.Env.consAnonList" then
      return s!"#kw(\"consAnonList\")\\({← ppArg args[args.size - 2]!}, \
        {← ppArg args[args.size - 1]!}\\)"
    if fn == ``List.IsPrefix then
      let expl ← explicitArgs fn args
      return s!"#pprefix(${← ppArg expl[0]!}$, ${← ppArg expl[1]!}$)"
    -- Typeclass operations such as Finset union/insert are structure projections, but their
    -- mapped macros must receive the operation operands rather than render as `instance.field`.
    if fn == ``Union.union then
      let expl ← explicitArgs fn args
      return s!"#fsetunion(${← ppArg expl[0]!}$, ${← ppArg expl[1]!}$)"
    if fn == ``Insert.insert then
      let expl ← explicitArgs fn args
      return s!"#fsetinsert(${← ppArg expl[0]!}$, ${← ppArg expl[1]!}$)"
    -- The other finite-set operations of the folding rules, written inline in the
    -- reference.
    if fn == ``Inter.inter then
      let expl ← explicitArgs fn args
      -- A union operand is parenthesized: `H ∩ (A ∪ B) = ∅`.
      let operand (e : Expr) : TypstM String := do
        let r ← ppArg e
        return if e.isAppOf ``Union.union then s!"({r})" else r
      return s!"{← operand expl[0]!} inter {← operand expl[1]!}"
    if fn == ``HasSubset.Subset then
      let expl ← explicitArgs fn args
      return s!"{← ppArg expl[0]!} subset.eq {← ppArg expl[1]!}"
    -- `{γ⃗}`: the set of the elements of a list.
    if fn == `List.toFinset then
      return "{" ++ (← ppTypst args[args.size - 1]!) ++ "}"
    -- `A ∖ B` on finite sets, written `A without B` in the reference.
    if fn == ``SDiff.sdiff then
      let expl ← explicitArgs fn args
      return s!"({← ppArg expl[0]!} without {← ppArg expl[1]!})"
    -- A named binder `x` of an environment is written as the variable itself.
    if fn == `BorrowCheck.BC.Binder.named then
      return (← ppTypst args[args.size - 1]!)
    /- `{c | ζ^? = ζ, η ∈ η⃗}`: a comprehension over an optional value and a list,
       elaborated as `ζ^?.toList.flatMap (fun ζ => η⃗.map (fun η => c))`. -/
    if fn == ``List.flatMap && args.size ≥ 4 && args[args.size - 2]!.isLambda then
      let l := args[args.size - 1]!
      return ← lambdaBoundedTelescope args[args.size - 2]! 1 fun xs body => do
        let x ← ppTypst xs[0]!
        let src ← if l.isAppOf ``Option.toList then
            pure s!"{← ppTypst l.appArg!} = {x}"
          else pure s!"{x} in {← ppTypst l}"
        if body.isAppOf ``List.map && body.appFn!.appArg!.isLambda then
          let inner := body.appFn!.appArg!
          let ys := body.appArg!
          return ← lambdaBoundedTelescope inner 1 fun zs c => do
            let z ← ppTypst zs[0]!
            return "{" ++ (← ppTypst c) ++ " | " ++ src ++ ", " ++ z ++ " in " ++
              (← ppTypst ys) ++ "}"
        return "union.big_(" ++ src ++ ") " ++ (← ppArg body)
    -- The concatenation `γ⃗_0 ++ … ++ γ⃗_(n-1)` of a list of lists.
    if fn == `List.flatten then
      return s!"#kw(\"flatten\")\\({← ppArg args[args.size - 1]!}\\)"
    -- `{f x | x ∈ s}`
    if fn == `Finset.image && args.size ≥ 5 && args[3]!.isLambda then
      let s ← ppTypst args[4]!
      return ← lambdaBoundedTelescope args[3]! 1 fun xs body => do
        let name ← ppTypst xs[0]!
        return "{" ++ (← ppTypst body) ++ " | " ++ name ++ " in " ++ s ++ "}"
    -- `{x ∈ s | p x}`
    if fn == `Finset.filter && args.size ≥ 4 && args[1]!.isLambda then
      let s ← ppTypst args[3]!
      return ← lambdaBoundedTelescope args[1]! 1 fun xs body => do
        let name ← ppTypst xs[0]!
        return "{" ++ name ++ " in " ++ s ++ " | " ++ (← ppTypst body) ++ "}"
    -- LLBCα `Env.mk es _` renders its element list `es` (matching `llbcEnv`).
    if fn == `BorrowCheck.LLBCA.Env.mk && args.size ≥ 1 then
      return ← ppTypst args[0]!
    -- Singleton sets `{x}`: another typeclass projection, which the generic
    -- structure-projection case below would otherwise turn into
    -- `instance.singleton`. The outcome sets of the statement rules are built
    -- from these.
    if fn == ``Singleton.singleton then
      let expl ← explicitArgs fn args
      return s!"#fsetsingleton(${← ppArg expl[0]!}$)"
    -- Set-builder `{x | p x}`: open the predicate's binder and render the body.
    if fn == ``Set.ofPred && args.size ≥ 2 && args[args.size - 1]!.isLambda then
      return ← lambdaBoundedTelescope args[args.size - 1]! 1 fun xs body => do
        let name ← ppTypst xs[0]!
        return "{" ++ name ++ " | " ++ (← ppTypst body) ++ "}"
    -- Explicit notation takes precedence over the generic `s.field` display.
    if let some pinfo := (← getEnv).getProjectionFnInfo? fn then
      if let some entry := typstEntry? (← getEnv) fn then
        let parts ← mappedArgs entry fn args
        return s!"#{entry.name}({String.intercalate ", " parts.toList})"
      if pinfo.numParams < args.size then
        let structArg := args[pinfo.numParams]!
        return s!"{← ppArg structArg}.{renderRun fn.getString!.toList}"
    -- Equality / disequality / connectives
    if fn == ``Eq then
      let lhs := args[1]!
      let rhs := args[2]!
      if rhs.isConstOf ``Bool.true then
        return (← ppTypst lhs)
      if rhs.isConstOf ``Bool.false then
        return s!"not ({← ppTypst lhs})"
      /- `some` is normally invisible: the reference writes lookup notation such
         as `Ω[x] = τ`, not `Ω[x] = some τ`. That only reads correctly when the
         left-hand side is itself reference notation (a `@[typst]` mapping or an
         indexing). A bare structure projection such as `𝒟[Τ].move` is
         `Option`-valued in the reference too, so there the `some` must stay
         (the moveability clause). -/
      let (rhsFn, rhsArgs) := rhs.getAppFnArgs
      if rhsFn == ``Option.some && !(← rendersAsNotation lhs) then
        return s!"{← ppTypst lhs} = #psome(${← ppTypst rhsArgs[1]!}$)"
      if rhsFn == ``Option.none && !(← rendersAsNotation lhs) then
        let listTy ← whnf rhsArgs[0]!
        if listTy.isAppOf ``Prod then
          let symbolTy ← whnf listTy.getAppArgs[0]!
          if symbolTy.isConstOf `BorrowCheck.BC.SymbolicId &&
              listTy.getAppArgs[1]!.isConstOf ``Bool then
            return s!"{← ppTypst lhs} = #pnone"
        if listTy.isAppOf ``List then
          if (← whnf listTy.getAppArgs[0]!).isAppOf ``Option then
            return s!"{← ppTypst lhs} = #pnone"
      return s!"{← ppTypst lhs} = {← ppTypst rhs}"
    if fn == ``Ne then
      return s!"{← ppTypst args[1]!} != {← ppTypst args[2]!}"
    if fn == ``Or then
      return s!"{← ppGrouped args[0]!} or {← ppGrouped args[1]!}"
    /- A conjunction *inside* a premise is a genuine `and`. Premise separation
       is done before rendering (`classifyBinders` for constructors,
       `expandRuleRhs` for equation definitions), so a surviving `∧` must not be
       printed as the premise separator `quad`. -/
    if fn == ``And then
      return s!"{← ppGrouped args[0]!} and {← ppGrouped args[1]!}"
    if fn == ``Not then
      match args[0]!.eq? with
      | some (_, a, b) => return s!"{← ppTypst a} != {← ppTypst b}"
      | none =>
        let (innerFn, innerArgs) := args[0]!.getAppFnArgs
        if innerFn == ``Membership.mem then
          return s!"{← ppArg innerArgs[innerArgs.size - 1]!} in.not \
            {← ppArg innerArgs[innerArgs.size - 2]!}"
        return s!"not ({← ppTypst args[0]!})"
    if fn == ``Exists then
      -- `∃ x, body`: open the binder(s) and render as `exists x, body`.
      if args.size ≥ 2 then
        return ← Lean.Meta.lambdaTelescope args[1]! fun xs body => do
          let names ← xs.mapM ppTypst
          return s!"exists {String.intercalate " " names.toList}, {← ppTypst body}"
    -- A bare conversion function is passed to `List.map` in its equations.
    if fn == `BorrowCheck.LLBCA.Value.toBC && args.isEmpty then
      return "#kw(\"toBC\")"
    -- A set of variants is written `T⟨τs⟩.{ov(V^?)}`: the macro receives the
    -- element of the set (`V^?`) rather than the whole list `ov(V^?)`. Adding the
    -- variant `n` (`V.set n (some υs)`) gives the explicit set `{ov(V^?), C_n υs}`.
    if fn == `BorrowCheck.BC.Ty.variants && args.size == 3 then
      let adt ← ppArg args[0]!
      let tys ← ppArg args[1]!
      let elemOf (s : String) : Option String :=
        if s.startsWith "#ov(" && s.endsWith ")" then
          some ((s.drop 4).dropEnd 1).toString
        else none
      let (vsFn, vsArgs) := args[2]!.getAppFnArgs
      if vsFn == ``List.set && vsArgs.size ≥ 3 then
        let (vFn, vArgs) := vsArgs[vsArgs.size - 1]!.getAppFnArgs
        if let some elem := elemOf (← ppTypst vsArgs[vsArgs.size - 3]!) then
          if vFn == ``Option.some && vArgs.size == 2 then
            let n ← ppArg vsArgs[vsArgs.size - 2]!
            return s!"#tvariantsset(${adt}$, ${tys}$, $#ov({elem}), \
              C_({n}) {← ppArg vArgs[1]!}$)"
      if let some elem := elemOf (← ppTypst args[2]!) then
        return s!"#tvariants(${adt}$, ${tys}$, {elem})"
    -- Mapped constant application
    if !fn.isAnonymous then
      if let some folded ← foldAbbrev? e then
        return ← ppTypst folded
      match typstEntry? (← getEnv) fn with
      | some entry =>
        let expl ← explicitArgs fn args
        if expl.isEmpty then
          return s!"#{entry.name}"
        let parts ← mappedArgs entry fn args
        return s!"#{entry.name}({String.intercalate ", " parts.toList})"
      | none =>
        warnUnmapped fn
        return s!"?{fn}?"
    warnUnmapped fn
    return "?"

/-- Render `e` as an argument (parenthesizing compound mapped applications). -/
partial def ppArg (e : Expr) : TypstM String := do
  let s ← ppTypst e
  if (← needsParens e) then return s!"({s})" else return s

/-- Group quantifiers, implications, and disjunctions used as connective operands
    so that their scope is unambiguous. -/
partial def ppGrouped (e : Expr) : TypstM String := do
  let e := e.cleanupAnnotations
  let s ← ppTypst e
  let (fn, _) := e.getAppFnArgs
  if e.isForall || fn == ``Exists || fn == ``Or then return s!"({s})" else return s

end

run_meta do
  let neg := mkApp (mkConst ``Bool.not) (mkConst ``Bool.true)
  unless (← needsParens neg) do
    throwError "Boolean negation must be grouped in an ungrouped argument"


/-- Split a telescope into value binders and Prop-typed premise binders. -/
def classifyBinders (xs : Array Expr) : MetaM (Array FVarId × Array Expr) := do
  let mut vars : Array FVarId := #[]
  let mut premises : Array Expr := #[]
  for x in xs do
    let ty ← inferType x
    if (← isProp ty) then
      premises := premises.push ty
    else
      vars := vars.push x.fvarId!
  return (vars, premises)

/-- The variable `x` of a coercion artefact `e = ↑x` (`↑` the coercion
    `List.map LftOptConstraint.toVar` of constraints between optional free
    lifetimes, which the reference leaves implicit). -/
def coercedVar? (e : Expr) : Option FVarId :=
  let (fn, args) := e.getAppFnArgs
  if fn == ``List.map && args.size == 4 &&
      args[2]!.isConstOf `BorrowCheck.BC.LftOptConstraint.toVar then
    match args[3]! with
    | .fvar fid => some fid
    | _ => none
  else none

/-- Run the substitution pass: eliminate premises of the shape `var = expr`,
    substituting into subsequent premises and the conclusion. Returns the
    surviving premises and the substituted conclusion. The variables of `keep`
    (the substitutions `σ = …`, which the reference introduces as such) are not
    eliminated. A coercion artefact `e = ↑x` eliminates `x`, replaced by `e`;
    with `onlyCoercions`, only the coercion artefacts are eliminated. -/
def substitutePass (vars : Array FVarId) (premises : Array Expr) (concl : Expr)
    (keep : Array FVarId := #[]) (onlyCoercions : Bool := false) :
    Array Expr × Expr := Id.run do
  let mut froms : Array Expr := #[]
  let mut tos : Array Expr := #[]
  let mut kept : Array Expr := #[]
  for p0 in premises do
    let mut p := p0
    for _ in [:froms.size + 1] do
      p := p.replaceFVars froms tos
    match p.eq? with
    | some (_, lhs, rhs) =>
      match lhs with
      | .fvar fid =>
        if vars.contains fid && !keep.contains fid && !onlyCoercions then
          froms := froms.push lhs
          tos := tos.push rhs
        else
          kept := kept.push p
      | _ =>
        match coercedVar? rhs with
        | some fid =>
          if vars.contains fid then
            froms := froms.push (.fvar fid)
            tos := tos.push lhs
          else
            kept := kept.push p
        | none => kept := kept.push p
    | none => kept := kept.push p
  let mut concl' := concl
  for _ in [:froms.size + 1] do
    concl' := concl'.replaceFVars froms tos
  let kept' := kept.map fun p0 =>
    Id.run do
      let mut p := p0
      for _ in [:froms.size + 1] do
        p := p.replaceFVars froms tos
      return p
  return (kept', concl')

/-- The rule variables which are substitutions (`BC.Subst`): their defining
    premises `σ = …` are kept (`substitutePass`). -/
def substVars (vars : Array FVarId) : MetaM (Array FVarId) :=
  vars.filterM fun v => do
    return (← whnfR (← v.getType)).isConstOf `BorrowCheck.BC.Subst

/-- Drop characters up to and including the first `)`. -/
private partial def dropClose : List Char → List Char
  | [] => []
  | c :: rest => if c == ')' then rest else dropClose rest

private partial def estWidthGo : List Char → Nat
  | [] => 0
  | c :: rest =>
    if c == '_' || c == '^' then
      -- a sub/superscript group renders small: count it as ~1 and skip its content
      match rest with
      | '(' :: rest2 => 1 + estWidthGo (dropClose rest2)
      | _ => 1 + estWidthGo (rest.dropWhile fun d => d.isAlphanum || d == '\'' || d == '"')
    else if c.isAlpha then
      -- a letter run is a macro/symbol name rendering ~1-2 glyphs
      2 + estWidthGo (rest.dropWhile Char.isAlpha)
    else if c.isDigit then
      1 + estWidthGo (rest.dropWhile Char.isDigit)
    else if "$#\\ ,(){}.\"'".toList.contains c then
      estWidthGo rest
    else
      1 + estWidthGo rest

private def hasSecondMacroArg (s : String) : Bool := Id.run do
  let mut depth : Nat := 0
  for c in s.toList do
    if c == '(' then
      depth := depth + 1
    else if c == ')' then
      if depth == 0 then
        return false
      depth := depth - 1
    else if c == ',' && depth == 0 then
      return true
  return false

/-- Rough estimate of the rendered width (in glyph units) of a typst-math string. Counts
    letter runs (macro/symbol names) as ~2, sub/superscript groups as ~1, and visible
    operators as 1; ignores markup punctuation, parentheses, and dots.
    Text-labelled predicate macros need their full label width rather than the
    two glyphs charged for a mathematical symbol. -/
def estWidth (s : String) : Nat :=
  let textMacros := [
    ("#pissharedloan(", "is_shared_loan"),
    ("#pisfakemutloan(", "is_fake_mutable_loan"),
    ("#pstrongendable(", "strong_endable"),
    ("#pexpand(", "expand"),
    ("#symbof(", "symbols"),
    ("#phasdeadborrow(", "has_dead_borrow"),
    ("#pfreshv(", "fresh"),
    ("#plftvalid(", "lft_valid"),
    ("#pnolft(", "no_lifetime_for"),
    ("#pmoveable(", "moveable"),
    ("#pendable(", "endable"),
    ("#pfnvars(", "fn_vars"),
    ("#jfnvars(", "fn_vars"),
    ("#ptyvars(", "type_vars"),
    ("#pshare(", "share"),
    ("#padtmode(", "adt_mode"),
    ("#psharedcore(", "sharedCore"),
    ("#pwfvariance(", "wf_variance"),
    ("#vreverse(", "reverse"),
    ("#vcompose(", "compose"),
    ("#epopframe(", "popFrame"),
    ("#llbcLayout(", "layout"),
    ("#llbcHasLayout(", "layout"),
    ("#llbcCompatible(", "layout"),
    ("#llbcValuesCompatible(", "layoutlayout"),
    ("#plIsPointerOf(", "is_pointer_of"),
    ("#llbcCopy(", "copy"),
    ("#llbcMoveable(", "moveable"),
    ("#poverwritable(", "overwritable"),
    ("#loansOf(", "loans_of"),
    ("#llbcNoSharedBorrow(", "no_shared_borrow_for"),
    ("#llbcConsAnonList(", "consAnonList"),
    ("#jtollbc(", "toLLBC"),
    ("#llbcCallInit(", "init"),
    ("#denvcall(", "init_stack"),
    ("#llbcDisjoint(", "disjoint")]
  let literalLabels := ((s.splitOn "#avlit(").drop 1).filter hasSecondMacroArg
  textMacros.foldl (fun width (macroName, label) =>
    width + (s.splitOn macroName).length.pred * (label.length - 2))
    (estWidthGo s.toList + literalLabels.length * ("Literal".length - 2))

#guard estWidth "#llbcMoveable($Omega$, $v$)" =
  estWidth "#opaque($Omega$, $v$)" + 6
#guard estWidth "#llbcValuesCompatible($D$, $v$, $w$)" =
  estWidth "#opaque($D$, $v$, $w$)" + 10
#guard estWidth "#epopframe($Omega$)" = estWidth "#opaque($Omega$)" + 6
#guard estWidth "#pexpand($s$, $b$, $Omega$)" =
  estWidth "#opaque($s$, $b$, $Omega$)" + 4
#guard estWidth "#symbof($Omega$)" = estWidth "#opaque($Omega$)" + 5
#guard estWidth "#denvcall($f_d$, $sigma$, $vs$)" =
  estWidth "#opaque($f_d$, $sigma$, $vs$)" + 8

/-- Break only at top-level logical separators, preserving their order and scope. -/
private def splitRhs (s : String) : Array String := Id.run do
  let markers :=
    [(" thin #kw(\"then\") thin ", "#kw(\"then\") "),
     (" thin #kw(\"else\") thin ", "#kw(\"else\") "),
     (" and ", "and "),
     (" or ", "or "),
     (" arrow.r.double ", "arrow.r.double ")]
  let cs := s.toList
  let mut segments : Array String := #[]
  let mut current : List Char := []
  let mut depth : Nat := 0
  let mut i := 0
  while i < cs.length do
    let c := cs[i]!
    if c == '(' || c == '[' then
      depth := depth + 1
    else if c == ')' || c == ']' then
      depth := depth - 1
    let mut cut := false
    if depth == 0 then
      for (sep, opener) in markers do
        if !cut && (s.drop i).startsWith sep then
          segments := segments.push (String.ofList current.reverse)
          current := opener.toList.reverse
          i := i + sep.length
          cut := true
    if !cut then
      current := c :: current
      i := i + 1
  segments := segments.push (String.ofList current.reverse)
  return segments.filter (fun seg => seg.any (· != ' '))

/-- Greedily pack rendered premises into lines within `budget`, joining premises on a
    line with `quad`. A long structured premise stays one aligned cell, rather
    than being presented as independent premises. -/
def wrapPremises (prems : Array String) (budget : Nat) : Array String := Id.run do
  if prems.isEmpty then return #[]
  let mut lines : Array String := #[]
  let mut cur := ""
  let mut curW := 0
  for p in prems do
    let w := estWidth p
    let segments := splitRhs p
    if w > budget && segments.size > 1 then
      if !cur.isEmpty then
        lines := lines.push cur
        cur := ""
        curW := 0
      let continued := segments.toList.tail.map (fun seg => s!"  & quad {seg}")
      lines := lines.push
        (s!"& {segments[0]!} \\\n" ++ String.intercalate " \\\n" continued)
      continue
    if cur.isEmpty then
      cur := p; curW := w
    else if p.contains "#lend" then
      lines := lines.push cur
      cur := p
      curW := w
    else if curW + w + 2 > budget then
      lines := lines.push cur; cur := p; curW := w
    else
      cur := cur ++ " quad " ++ p; curW := curW + w + 2
  if !cur.isEmpty then
    lines := lines.push cur
  return lines

structure RuleBody where
  wide : Bool
  compact : Bool
  premiseSlot : String
  conclSlot : String

def renderRuleBody (premises : Array Expr) (concl : Expr)
    (preserveEqualities : Bool := false) : TypstM RuleBody := do
  let premiseContents ← premises.mapM fun premise => do
    if preserveEqualities then
      if let some (ty, lhs, rhs) := premise.eq? then
        if ty.isConstOf ``Bool &&
            (rhs.isAppOf ``Bool.and || rhs.isAppOf ``Bool.or) then
          return s!"{← ppTypst lhs} = ({← ppTypst rhs})"
    ppTypst premise
  let conclContent ← ppTypst concl
  let halfBudget := 32
  let fullBudget := 66
  let adjustedWidth (content : String) :=
    estWidth content + if content.contains "#lend" then 40 else 0
  let wide := adjustedWidth conclContent > halfBudget
    || premiseContents.any (fun p => adjustedWidth p > halfBudget)
  let compact := adjustedWidth conclContent > fullBudget
    || premiseContents.any (fun p => adjustedWidth p > fullBudget)
  let budget := if wide then fullBudget else halfBudget
  let lines := wrapPremises premiseContents budget
  let premiseSlot :=
    if lines.isEmpty then "$$"
    else if lines.size == 1 then s!"${lines[0]!}$"
    else
      let items := String.intercalate ", " (lines.toList.map (fun l => s!"${l}$"))
      s!"grid(columns: 1, align: center, row-gutter: 0.5em, {items})"
  return { wide, compact, premiseSlot, conclSlot := s!"${conclContent}$" }

def renderRuleTree (ruleName : String) (body : RuleBody) : Bool × String :=
  let tree :=
    s!"$ #nrule(\n      name: [{ruleName}],\n      {body.premiseSlot},\n      {body.conclSlot},\n    ) $"
  (body.wide, if body.compact then s!"text(size: 8pt, {tree})" else tree)

/-- Render one constructor into a `#nrule(...)` tree, returning whether it is "wide"
    (should occupy a full-width standalone cell) along with the tree source.
    `ruleName` is the fully-formed rule label. -/
def renderCtor (ruleName : String) (ctor : Name) : TypstM (Bool × String) := do
  let info ← getConstInfo ctor
  forallTelescopeReducing info.type fun xs concl => do
    let (vars, premises) ← classifyBinders xs
    let preserveEqualities := keepEqualities (← getEnv) ctor
    let keep ← substVars vars
    let (premises, concl) :=
      if preserveEqualities then
        substitutePass vars premises concl keep (onlyCoercions := true)
      else
        substitutePass vars premises concl keep
    return renderRuleTree ruleName (← renderRuleBody premises concl preserveEqualities)

/-- Choose which form of a leaf premise to render. `whnf` is needed to expose
    `∧`, `∃`, `ite` and `Decidable.rec` structure, but it also unfolds notations
    such as `x ∈ s` (a `Set` membership) into a bare application of the set
    itself, whose head is not a constant and therefore renders as `?`. When
    reduction destroys a renderable head, keep the unreduced form. -/
def leaf (original reduced : Expr) : Expr :=
  if reduced.getAppFn.isConst || !original.getAppFn.isConst then reduced else original

mutual

partial def expandRuleRhs
    (vars : Array FVarId) (premises : Array Expr)
    (concl rhs : Expr) : TypstM (Array RuleBody) := do
  let rhs₀ := rhs
  let rhs ← whnf rhs
  let (fn, args) := rhs.getAppFnArgs
  if fn == ``True then
    let (premises, concl) := substitutePass vars premises concl (← substVars vars)
    return #[← renderRuleBody premises concl]
  if fn == ``And && args.size == 2 then
    return ← expandRuleRhsCont vars premises concl args[0]! fun vars premises =>
      expandRuleRhs vars premises concl args[1]!
  if fn == ``Exists && args.size ≥ 2 then
    return ← lambdaTelescope args[1]! fun xs body =>
      expandRuleRhs (vars ++ xs.map (·.fvarId!)) premises concl body
  if fn == ``ite && args.size ≥ 5 then
    let cond := args[args.size - 4]!
    let yes ← expandRuleRhs vars (premises.push cond) concl args[args.size - 2]!
    let noCond := mkApp (mkConst ``Not) cond
    let no ← expandRuleRhs vars (premises.push noCond) concl args[args.size - 1]!
    return yes ++ no
  if fn == ``Decidable.rec && args.size == 5 then
    let yes ← lambdaTelescope args[3]! fun xs body => do
      let (_, branchPremises) ← classifyBinders xs
      expandRuleRhs (vars ++ xs.map (·.fvarId!))
        (premises ++ branchPremises) concl body
    let no ← lambdaTelescope args[2]! fun xs body => do
      let (_, branchPremises) ← classifyBinders xs
      expandRuleRhs (vars ++ xs.map (·.fvarId!))
        (premises ++ branchPremises) concl body
    return yes ++ no
  let (premises, concl) :=
    substitutePass vars (premises.push (leaf rhs₀ rhs)) concl (← substVars vars)
  return #[← renderRuleBody premises concl]

partial def expandRuleRhsCont
    (vars : Array FVarId) (premises : Array Expr)
    (concl rhs : Expr)
    (k : Array FVarId → Array Expr → TypstM (Array RuleBody)) :
    TypstM (Array RuleBody) := do
  let rhs₀ := rhs
  let rhs ← whnf rhs
  let (fn, args) := rhs.getAppFnArgs
  if fn == ``True then return ← k vars premises
  if fn == ``And && args.size == 2 then
    return ← expandRuleRhsCont vars premises concl args[0]! fun vars premises =>
      expandRuleRhsCont vars premises concl args[1]! k
  if fn == ``Exists && args.size ≥ 2 then
    return ← lambdaTelescope args[1]! fun xs body =>
      expandRuleRhsCont (vars ++ xs.map (·.fvarId!)) premises concl body k
  if fn == ``ite && args.size ≥ 5 then
    let cond := args[args.size - 4]!
    let yes ← expandRuleRhsCont vars (premises.push cond) concl
      args[args.size - 2]! k
    let noCond := mkApp (mkConst ``Not) cond
    let no ← expandRuleRhsCont vars (premises.push noCond) concl
      args[args.size - 1]! k
    return yes ++ no
  if fn == ``Decidable.rec && args.size == 5 then
    let yes ← lambdaTelescope args[3]! fun xs body => do
      let (_, branchPremises) ← classifyBinders xs
      expandRuleRhsCont (vars ++ xs.map (·.fvarId!))
        (premises ++ branchPremises) concl body k
    let no ← lambdaTelescope args[2]! fun xs body => do
      let (_, branchPremises) ← classifyBinders xs
      expandRuleRhsCont (vars ++ xs.map (·.fvarId!))
        (premises ++ branchPremises) concl body k
    return yes ++ no
  return ← k vars (premises.push (leaf rhs₀ rhs))

end

def renderEquation (decl eqn : Name) : TypstM (Array RuleBody) := do
  let info ← getConstInfo eqn
  let sourceNames ← explicitBinderNames decl
  forallTelescopeReducing info.type fun xs eq => do
    let (vars, premises) ← classifyBinders xs
    match eq.eq? with
    | some (_, lhs, rhs) =>
      let (_, lhsArgs) := lhs.getAppFnArgs
      let explicit ← explicitArgs decl lhsArgs
      let mut lctx ← getLCtx
      for i in [0:min sourceNames.size explicit.size] do
        if let .fvar fid := explicit[i]! then
          let name := sourceNames[i]!
          if !name.isAnonymous then
            lctx := lctx.setUserName fid name
      withLCtx lctx (← getLocalInstances) do
        expandRuleRhs vars premises lhs rhs
    | none => throwError s!"equation theorem '{eqn}' does not conclude with equality"

/-- The ordered `(constructor, ruleName)` list for `ind`, using `@[docRule ...]` overrides
    (in registration order) if any, else declaration order named `Prefix-Capitalized`. -/
def specsFor (ind : Name) («prefix» : String) : MetaM (Array (Name × String)) := do
  let info ← getConstInfo ind
  let .inductInfo iv := info
    | throwError s!"{ind} is not an inductive"
  let env ← getEnv
  let mergedDecls := (rulesExtExt.getState env).map (·.ext)
  let overrides := (docRuleExt.getState env).filter
    (fun entry => entry.ctor.getPrefix == ind &&
      !mergedDecls.contains entry.ctor)
  if overrides.isEmpty then
    return iv.ctors.toArray.map (fun c => (c, s!"{«prefix»}-{capitalize c.getString!}"))
  else
    let ctorIndex (ctor : Name) : Nat :=
      iv.ctors.idxOf ctor
    let regular := overrides.filter (fun e => iv.ctors.contains e.ctor)
    let extras := overrides.filter (fun e => !iv.ctors.contains e.ctor)
    let mut ordered := regular.toList
    for extra in extras do
      let targets := iv.ctors.filter (fun ctor =>
        extra.ctor.getString!.startsWith ctor.getString!)
      let target? : Option Name := targets.foldl (fun best ctor =>
        match best with
        | none => some ctor
        | some previous =>
          if previous.getString!.length < ctor.getString!.length then
            some ctor
          else
            some previous) none
      let some target := target?
        | throwError s!"docRule override '{extra.ctor}' is neither a constructor \
            of '{ind}' nor a presentation theorem named after one"
      let targetIndex := ctorIndex target
      let (before, after) := ordered.span
        (fun entry => ctorIndex entry.ctor ≤ targetIndex)
      ordered := before ++ [extra] ++ after
    return ordered.toArray.map
      (fun e => (e.ctor, s!"{«prefix»}-{e.name}"))

def renderDefinition (entry : RulesEntry) : TypstM (Array (Bool × String)) := do
  let some eqns ← getEqnsFor? entry.ind
    | throwError s!"'{entry.ind}' is neither an inductive nor an equation definition"
  let mut bodies : Array RuleBody := #[]
  for eqn in eqns do
    bodies := bodies ++ (← renderEquation entry.ind eqn)
  let overrides := (docRuleExt.getState (← getEnv)).filter (·.ctor == entry.ind)
  if !overrides.isEmpty && overrides.size != bodies.size then
    throwError s!"'{entry.ind}' has {bodies.size} rendered equation branches but \
      {overrides.size} @[docRule] names"
  let selectedBodies ←
    if overrides.any (·.sourceIndex.isSome) then
      if overrides.any (·.sourceIndex.isNone) then
        throwError s!"'{entry.ind}' mixes indexed and unindexed @[docRule] entries"
      let indices := overrides.map (·.sourceIndex.get!)
      for index in [:bodies.size] do
        if (indices.filter (· == index)).size != 1 then
          throwError s!"indexed @[docRule] entries for '{entry.ind}' must form \
            a permutation of branches 0 through {bodies.size - 1}; branch \
            {index} occurs {(indices.filter (· == index)).size} times"
      overrides.mapM fun override => do
        let index := override.sourceIndex.get!
        let some body := bodies[index]?
          | throwError s!"'{entry.ind}' has no rendered equation branch {index}"
        pure body
    else
      pure bodies
  let names :=
    if overrides.isEmpty then
      Array.range bodies.size |>.map fun i => s!"{entry.«prefix»}-{i + 1}"
    else
      overrides.map fun e => s!"{entry.«prefix»}-{e.name}"
  return selectedBodies.mapIdx fun i body => renderRuleTree names[i]! body

/-- Render a whole `@[rules ...]` judgement into a `#figure`. Rules from inductives merged
    via `@[rules_ext ...]` are prepended. Recursive definitions use equation branches.
    Narrow rules are packed two-per-row; wide rules occupy their own full-width row.
    A rule marked `@[docFigure "Caption"]` starts a further figure, so one judgement
    may render as several consecutive figures. -/
def renderJudgement (entry : RulesEntry) : TypstM String := do
  let merges := (rulesExtExt.getState (← getEnv)).filter
    (fun m => m.target == entry.ind)
  /- A merged rule may start a figure (`@[docFigure]` on its constructor). -/
  let renderMerge (merge : RulesExtEntry) :
      TypstM (Array (Option String × Bool × String)) := do
    let mergeInfo ← getConstInfo merge.ext
    let env ← getEnv
    match mergeInfo with
    | .inductInfo _ =>
      let specs ← specsFor merge.ext merge.«prefix»
      specs.mapM (fun (c, n) => do
        let (wide, tree) ← renderCtor n c
        pure (docFigure? env c, wide, tree))
    | .thmInfo _ =>
      let overrides := (docRuleExt.getState env).filter
        (·.ctor == merge.ext)
      let some override := overrides[0]?
        | throwError s!"presentation theorem '{merge.ext}' merged by rules_ext \
            carries no @[docRule] name"
      let (wide, tree) ← renderCtor s!"{merge.«prefix»}-{override.name}" merge.ext
      pure #[(docFigure? env merge.ext, wide, tree)]
    | _ =>
      let rules ← renderDefinition {
        ind := merge.ext
        title := ""
        «prefix» := merge.«prefix»
      }
      pure (rules.map fun (wide, tree) => (none, wide, tree))
  let info ← getConstInfo entry.ind
  let env ← getEnv
  /- Each rendered rule carries the caption of the figure it starts, if any
     (`@[docFigure]`). -/
  let base : Array (Option String × Bool × String) ← match info with
    | .inductInfo _ =>
      let baseSpecs ← specsFor entry.ind entry.«prefix»
      baseSpecs.mapM (fun (c, n) => do
        let (wide, tree) ← renderCtor n c
        pure (docFigure? env c, wide, tree))
    | _ => do
      let rules ← renderDefinition entry
      pure (rules.map fun (wide, tree) => (none, wide, tree))
  let mut rendered := base
  for merge in merges do
    let added ← renderMerge merge
    let position := min merge.position rendered.size
    rendered := (rendered.toList.take position ++ added.toList ++
      rendered.toList.drop position).toArray
  let mkGrid (cells : Array String) : String :=
    let body := String.intercalate ",\n" (cells.toList.map (fun c => s!"    {c}"))
    s!"  #grid(\n    columns: 2,\n    column-gutter: 1.5em,\n    row-gutter: 1.5em,\n{body},\n  )"
  let mkFigure (caption : String) (rules : Array (Bool × String)) : String := Id.run do
    let mut segments : Array String := #[]
    let mut narrow : Array String := #[]
    for (wide, tree) in rules do
      if wide then
        if !narrow.isEmpty then
          segments := segments.push (mkGrid narrow)
          narrow := #[]
        segments := segments.push s!"  #align(center, {tree})"
      else
        narrow := narrow.push tree
    if !narrow.isEmpty then
      segments := segments.push (mkGrid narrow)
    let content := String.intercalate "\n  #v(1.4em)\n" segments.toList
    return s!"#figure(\n[\n{content}\n],\n  caption: [{caption}],\n)"
  let mut figures : Array String := #[]
  let mut caption := entry.title
  let mut current : Array (Bool × String) := #[]
  for (start?, wide, tree) in rendered do
    if let some next := start? then
      figures := figures.push (mkFigure caption current)
      caption := next
      current := #[]
    current := current.push (wide, tree)
  figures := figures.push (mkFigure caption current)
  return String.intercalate "\n\n#v(2em)\n\n" figures.toList

/-- Wide equations put continuations below the whole left-hand side, not in a
    right-hand column whose offset itself consumes most of the page. -/
def formatEquationRow (lhs rhs : String) (budget : Nat) : String :=
  if estWidth lhs + estWidth rhs ≤ budget then
    s!"{lhs} &::= {rhs}"
  else
    let continued := (splitRhs rhs).toList.map (fun seg => s!"  & quad {seg}")
    s!"& {lhs} ::= \\\n" ++ String.intercalate " \\\n" continued

/-- Flatten disjunctions for line wrapping, keeping quantified operands grouped. -/
partial def ppDisjuncts (e : Expr) : TypstM (Array String) := do
  let e := e.cleanupAnnotations
  if e.isAppOfArity ``Or 2 then
    let args := e.getAppArgs
    return (← ppDisjuncts args[0]!) ++ (← ppDisjuncts args[1]!)
  return #[← ppGrouped e]

/-- Render one equation of a definition as an aligned `lhs &::= rhs` row.

    Unlike `renderEquation`, which turns each branch into an inference rule, this
    keeps the branch in the shape the reference uses for a defining equation. A
    branch's right-hand side is rendered whole, conditionals included: `ppTypst`
    already spells `ite` out as `if … then … else …`, exactly as the reference
    writes it. A row too wide for the page is broken at its top-level structure
    and continued on indented lines. -/
def renderEquationRow (decl eqn : Name) (budget : Nat) : TypstM String := do
  let info ← getConstInfo eqn
  let sourceNames ← explicitBinderNames decl
  forallTelescopeReducing info.type fun _ eq => do
    match eq.eq? with
    | some (_, lhs, rhs) =>
      let (_, lhsArgs) := lhs.getAppFnArgs
      let explicit ← explicitArgs decl lhsArgs
      let mut lctx ← getLCtx
      for i in [0:min sourceNames.size explicit.size] do
        if let .fvar fid := explicit[i]! then
          let name := sourceNames[i]!
          if !name.isAnonymous then
            lctx := lctx.setUserName fid name
      withLCtx lctx (← getLocalInstances) do
        let l ← ppTypst lhs
        let r ← if rhs.isAppOf ``Or then
          pure (String.intercalate " or " (← ppDisjuncts rhs).toList)
        else ppTypst rhs
        return formatEquationRow l r budget
    | none =>
      throwError s!"equation theorem '{eqn}' does not conclude with equality"

/-- Each defining branch has its own alignment scope, so a long left-hand side
    cannot displace every other equation's right-hand side. -/
def renderEquationBlock (entry : EquationsEntry) : TypstM String := do
  let some eqns ← getEqnsFor? entry.decl
    | throwError s!"'{entry.decl}' has no equations to render"
  let mut rows : Array String := #[]
  for eqn in eqns do
    rows := rows.push (← renderEquationRow entry.decl eqn 60)
  let body := String.intercalate ",\n" (rows.toList.map (fun row => s!"    $ {row} $"))
  return "#figure(\n[\n  #grid(columns: 1, align: left, row-gutter: 0.6em,\n" ++
    s!"{body},\n  )\n],\n  caption: [{entry.title}],\n)"

/-- Render the ordered judgements and definitions of each section.
    Each name carries a `@[rules ...]` or `@[equations ...]` annotation. -/
def renderBody (sections : List (String × List Name)) : TypstM String := do
  let entries := rulesExt.getState (← getEnv)
  let equations := equationsExt.getState (← getEnv)
  let mut sectionStrs : Array String := #[]
  for (secTitle, names) in sections do
    let mut figs : Array String := #[]
    for nm in names do
      match entries.find? (·.ind == nm) with
      | some entry => figs := figs.push (← renderJudgement entry)
      | none =>
        match equations.find? (·.decl == nm) with
        | some entry => figs := figs.push (← renderEquationBlock entry)
        | none =>
          throwError s!"documentSections references '{nm}', which has no \
            @[rules ...] or @[equations ...] annotation"
    let secBody := String.intercalate "\n\n#v(2em)\n\n" figs.toList
    sectionStrs := sectionStrs.push s!"= {secTitle}\n\n{secBody}"
  return String.intercalate "\n\n#pagebreak()\n\n" sectionStrs.toList

/-- Check that `@[docRule]` registration is exhaustive per inductive.

    A partially registered inductive is a silent divergence channel: `specsFor` emits
    *exactly* the registered constructors, so an unregistered constructor never reaches
    the generated document and the reference/generated-document diff cannot see it.
    This check turns that into a generation-time failure: if **any** constructor of an
    inductive carries `@[docRule]`, then **every** constructor of that inductive must.

    Registrations attached to a presentation theorem named after a constructor (the
    `extras` of `specsFor`) count for the constructor they are named after. -/
def checkDocRuleExhaustive : MetaM Unit := do
  let env ← getEnv
  let entries := docRuleExt.getState env
  /- Inductives with at least one registered constructor, paired with the set of
     constructor names that registration covers. -/
  let mut covered : Std.HashMap Name (Array Name) := {}
  for entry in entries do
    let ind := entry.ctor.getPrefix
    let some (.inductInfo iv) := env.find? ind | continue
    let ctor? : Option Name :=
      if iv.ctors.contains entry.ctor then
        some entry.ctor
      else
        /- A presentation theorem `Ind.ctorSomething` stands in for `Ind.ctor`. -/
        (iv.ctors.filter (fun c => entry.ctor.getString!.startsWith c.getString!)).foldl
          (fun best c =>
            match best with
            | none => some c
            | some previous =>
              if previous.getString!.length < c.getString!.length then some c else best)
          none
    let some ctor := ctor? | continue
    covered := covered.insert ind ((covered.getD ind #[]).push ctor)
  let mut failures : Array String := #[]
  for (ind, ctors) in covered.toArray.qsort (fun a b => a.1.lt b.1) do
    let some (.inductInfo iv) := env.find? ind | continue
    let missing := iv.ctors.filter (fun c => !ctors.contains c)
    if !missing.isEmpty then
      let names := String.intercalate ", " (missing.map (·.getString!))
      failures := failures.push
        s!"  {ind}: {missing.length} of {iv.ctors.length} constructor(s) \
           unregistered: {names}"
  unless failures.isEmpty do
    throwError s!"@[docRule] registration is not exhaustive.\n\
      Every constructor of an inductive with any @[docRule]-registered constructor must \
      itself be registered, otherwise it is silently dropped from the generated \
      document.\n{String.intercalate "\n" failures.toList}"

/-- Render the annotated inductives named by `sections` into a complete typst document,
    grouped into the given typst sections and emitted in the given order. -/
def renderDocument (sections : List (String × List Name)) : MetaM (String × Array Name) := do
  checkDocRuleExhaustive
  let (body, warnings) ← (renderBody sections).run #[]
  let header :=
    "#import \"../../doc/helpers.typ\": *\n\
     #import \"dctx-shim.typ\": *\n\
     #set page(paper: \"a4\", margin: 1.2cm)\n\
     #set figure(gap: 1.5em)\n\
     #set heading(numbering: \"1.\")\n\
     #show figure: set block(breakable: true)\n"
  return (header ++ "\n" ++ body ++ "\n", warnings)

end BorrowCheck.DocGen
