module

public import Lean


public meta section

/-!
# Attributes driving typst document generation

This module defines the attributes used to auto-generate Typst figures from the
Lean mechanization:

* `@[rules "Figure title", "Prefix"]` marks an inductive proposition or recursive
  proposition-valued definition that should be turned into a typst `#figure`.
  Inductive constructors and recursive equation branches become rules.

* `@[equations "Figure title"]` marks a recursive definition that the reference
  presents as a block of `::=` equations instead of as inference rules.

* `@[typst "name" [argGrouped…] parenthesize]` maps a Lean declaration (an
  inductive judgement, a data constructor, or a helper definition) to the
  Typst function/macro that renders it and records grouping metadata.

* `@[rules_ext Target "Prefix"]` merges an auxiliary judgement into another
  generated figure.

* `@[docRule "Name"]` controls constructor display names and ordering.

* `@[docFigure "Caption"]` starts a separate figure at a rule of a judgement.

* `@[typstFold]` renders instances of an abbreviation's body through the
  abbreviation's `@[typst]` macro.

Env extensions and `registerBuiltinAttribute` cannot be defined and used in the same
module, so this infrastructure lives here and is imported by the definition files.
-/

open Lean

namespace BorrowCheck.DocGen

/-- A judgement marked for figure generation. -/
structure RulesEntry where
  /-- The name of the annotated judgement declaration. -/
  ind : Name
  /-- The figure title (typst `caption`). -/
  title : String
  /-- The prefix prepended to each constructor's rule name. -/
  «prefix» : String
  deriving Inhabited, Repr

/-- Extension collecting all `@[rules ...]`-annotated inductives, in registration order. -/
initialize rulesExt : SimplePersistentEnvExtension RulesEntry (Array RulesEntry) ←
  registerSimplePersistentEnvExtension {
    addEntryFn := Array.push
    addImportedFn := fun as => as.foldl Array.append #[]
  }

/-- A definition marked for equation-block generation. -/
structure EquationsEntry where
  /-- The name of the annotated definition. -/
  decl : Name
  /-- The figure title (typst `caption`). -/
  title : String
  deriving Inhabited, Repr

/-- Extension collecting all `@[equations ...]`-annotated definitions, in
    registration order. -/
initialize equationsExt :
    SimplePersistentEnvExtension EquationsEntry (Array EquationsEntry) ←
  registerSimplePersistentEnvExtension {
    addEntryFn := Array.push
    addImportedFn := fun as => as.foldl Array.append #[]
  }

/-- Typst rendering metadata for a mapped Lean declaration. -/
structure TypstEntry where
  /-- The mapped Lean declaration. -/
  decl : Name
  /-- The Typst macro name. -/
  name : String
  /-- For each explicit argument, whether the receiving macro already groups it.
      Proof arguments are omitted from output but retain their metadata indices. -/
  argGrouped : Array Bool := #[]
  /-- Whether this application needs grouping when nested in an ungrouped argument. -/
  parenthesize : Bool := true
  deriving Inhabited, Repr

/-- Extension mapping Lean declarations to their Typst rendering metadata. -/
initialize typstExt : SimplePersistentEnvExtension TypstEntry (Array TypstEntry) ←
  registerSimplePersistentEnvExtension {
    addEntryFn := Array.push
    addImportedFn := fun as => as.foldl Array.append #[]
  }

/-- A merge directive: the `ext` inductive's rules should be emitted (with prefix
    `prefix`) at the front of the figure produced for the inductive `target`. -/
structure RulesExtEntry where
  /-- The inductive contributing extra rules. -/
  ext : Name
  /-- The target figure's inductive (e.g. `BorrowCheck.BC.Ty.Read`). -/
  target : Name
  /-- The rule-name prefix to use for the merged rules. -/
  «prefix» : String
  /-- The insertion position in the target figure. -/
  position : Nat := 0
  deriving Inhabited, Repr

/-- Extension collecting figure-merge directives, in registration order. -/
initialize rulesExtExt : SimplePersistentEnvExtension RulesExtEntry (Array RulesExtEntry) ←
  registerSimplePersistentEnvExtension {
    addEntryFn := Array.push
    addImportedFn := fun as => as.foldl Array.append #[]
  }

/-- A per-constructor display-name override for the generated rule. -/
structure DocRuleEntry where
  /-- The constructor this override applies to. -/
  ctor : Name
  /-- The rule-name suffix (the figure prefix is prepended with a `-`). -/
  name : String
  /-- Optional source branch index for equation-defined judgements. -/
  sourceIndex : Option Nat := none
  deriving Inhabited, Repr

/-- Extension collecting per-constructor rule-name overrides, in registration order.
    When a `@[rules ...]` inductive has any overridden constructors, the generator emits
    exactly those constructors, in this registration order, using these names. -/
initialize docRuleExt : SimplePersistentEnvExtension DocRuleEntry (Array DocRuleEntry) ←
  registerSimplePersistentEnvExtension {
    addEntryFn := Array.push
    addImportedFn := fun as => as.foldl Array.append #[]
  }

/-- Whether a name is an equation-compiler auxiliary rather than the declaration
    the user wrote.

    An attribute on a recursive definition is applied to the compiler's
    companions as well as to the definition itself. Those companions do not
    share its interface: a well-founded recursion may produce a `_unary`
    companion that packs arguments together and exposes fewer explicit
    arguments. Only the user-facing declaration is
    ever rendered, so the companions are ignored. -/
private def isEqnCompilerAux : Name → Bool
  | .str _ s => s.startsWith "_"
  | _ => false

/-- `@[rules "Figure title", "Prefix"]` on a proposition-valued judgement. -/
syntax (name := rulesAttr) "rules" str "," str : attr

initialize registerBuiltinAttribute {
  name := `rulesAttr
  descr := "mark a judgement for typst figure generation"
  add := fun decl stx _ => do
    if isEqnCompilerAux decl then
      return
    let title := stx[1].isStrLit?.getD ""
    let «prefix» := stx[3].isStrLit?.getD ""
    modifyEnv (rulesExt.addEntry · { ind := decl, title, «prefix» })
}

/-- `@[equations "Figure title"]` on a recursive definition that the reference
    presents as a block of `::=` equations rather than as inference rules. -/
syntax (name := equationsAttr) "equations" str : attr

initialize registerBuiltinAttribute {
  name := `equationsAttr
  descr := "mark a definition for typst equation-block generation"
  add := fun decl stx _ => do
    if isEqnCompilerAux decl then
      return
    let title := stx[1].isStrLit?.getD ""
    modifyEnv (equationsExt.addEntry · { decl, title })
}

/-- Parse a boolean identifier used in Typst rendering metadata. -/
private def parseBool (stx : Syntax) : AttrM Bool := do
  if stx.isIdent then
    let id := stx.getId
    if id == `true then return true
    if id == `false then return false
  throwErrorAt stx "expected `true` or `false`"

/-- Collect boolean identifiers below an optional syntax node. -/
private partial def collectBools (stx : Syntax) : AttrM (Array Bool) := do
  if stx.isIdent then
    return #[← parseBool stx]
  let mut result := #[]
  for arg in stx.getArgs do
    result := result ++ (← collectBools arg)
  return result

/-- Collect numeric literals below an optional syntax node. -/
private partial def collectNats (stx : Syntax) : Array Nat :=
  if let some value := stx.isNatLit? then
    #[value]
  else
    stx.getArgs.foldl (fun result arg =>
      result ++ collectNats arg) #[]

/-- Count explicit binders in a declaration type. -/
private partial def explicitArity : Expr → Nat
  | .forallE _ _ body binderInfo =>
      (if binderInfo.isExplicit then 1 else 0) + explicitArity body
  | .letE _ _ _ body _ => explicitArity body
  | _ => 0

/-- `@[typst "name" [argGrouped…] parenthesize]` maps a declaration to a
    Typst macro and controls grouping. Both metadata arguments are optional:
    argument flags default to `false`, and `parenthesize` defaults to `true`. -/
syntax (name := typstAttr)
  "typst" str ("[" ident,* "]")? (ident)? : attr

initialize registerBuiltinAttribute {
  name := `typstAttr
  descr := "map a Lean declaration to a Typst macro with grouping metadata"
  add := fun decl stx _ => do
    if isEqnCompilerAux decl then
      return
    let name := stx[1].isStrLit?.getD ""
    let argGrouped ← collectBools stx[2]
    let parenthesizeFlags ← collectBools stx[3]
    if parenthesizeFlags.size > 1 then
      throwErrorAt stx[3] "expected at most one outer parenthesization flag"
    let some info := (← getEnv).constants.find? decl
      | throwErrorAt stx "unknown declaration '{decl}'"
    let arity := explicitArity info.type
    if argGrouped.size > arity then
      throwErrorAt stx[2]
        "received {argGrouped.size} argument grouping flags, but '{decl}' has \
          only {arity} explicit arguments"
    let parenthesize := parenthesizeFlags[0]?.getD true
    modifyEnv (typstExt.addEntry · {
      decl, name, argGrouped, parenthesize
    })
}

/-- Resolve the name `n` written in the namespace `ns`, as Lean resolves identifiers. -/
private partial def resolveIn (env : Environment) (ns n : Name) : Name :=
  if env.contains (ns ++ n) then ns ++ n
  else match ns with
    | .anonymous => n
    | _ => resolveIn env ns.getPrefix n

/-- `@[rules_ext Target "Prefix" position]` merges this judgement's rules
    into the target figure. The position defaults to zero. -/
syntax (name := rulesExtAttr) "rules_ext" ident str (num)? : attr

initialize registerBuiltinAttribute {
  name := `rulesExtAttr
  descr := "merge this inductive's rules into another inductive's figure"
  add := fun decl stx _ => do
    let target := resolveIn (← getEnv) decl.getPrefix stx[1].getId
    let «prefix» := stx[2].isStrLit?.getD ""
    let position := (collectNats stx)[0]?.getD 0
    modifyEnv (rulesExtExt.addEntry · {
      ext := decl, target, «prefix», position
    })
}

/-- Declarations whose equality premises should remain visible in generated rules. -/
initialize keepEqualitiesExt :
    SimplePersistentEnvExtension Name (Array Name) ←
  registerSimplePersistentEnvExtension {
    addEntryFn := Array.push
    addImportedFn := fun as => as.foldl Array.append #[]
  }

/-- `@[docRule "Rule-Name-Suffix" sourceIndex]` overrides a generated rule
    name. Equation definitions may provide the source branch index explicitly. -/
syntax (name := docRuleAttr) "docRule" str (num)? : attr

initialize registerBuiltinAttribute {
  name := `docRuleAttr
  descr := "override the generated rule name for an inductive constructor"
  add := fun decl stx _ => do
    let name := stx[1].isStrLit?.getD ""
    let sourceIndex := (collectNats stx)[0]?
    modifyEnv (docRuleExt.addEntry · { ctor := decl, name, sourceIndex })
}

/-- `@[docKeepEqualities]` keeps equality premises visible instead of using
    them as generator substitutions. -/
syntax (name := docKeepEqualitiesAttr) "docKeepEqualities" : attr

initialize registerBuiltinAttribute {
  name := `docKeepEqualitiesAttr
  descr := "preserve equality premises in generated Typst rules"
  add := fun decl _ _ =>
    modifyEnv (keepEqualitiesExt.addEntry · decl)
}

/-- Abbreviations through which instances of their bodies are rendered. -/
initialize typstFoldExt :
    SimplePersistentEnvExtension Name (Array Name) ←
  registerSimplePersistentEnvExtension {
    addEntryFn := Array.push
    addImportedFn := fun as => as.foldl Array.append #[]
  }

/-- `@[typstFold]` on a `@[typst]`-mapped abbreviation `def A xs := B args`:
    an application of `B` that is an instance of the body (for instance a
    premise stated with the definition because `A` cannot be used inside the
    mutual block defining `B`) is rendered as the corresponding application
    of `A`. -/
syntax (name := typstFoldAttr) "typstFold" : attr

initialize registerBuiltinAttribute {
  name := `typstFoldAttr
  descr := "render instances of this abbreviation's body through the abbreviation"
  add := fun decl _ _ =>
    modifyEnv (typstFoldExt.addEntry · decl)
}

/-- Rules (constructors) that start a new figure, with the figure caption. -/
initialize docFigureExt :
    SimplePersistentEnvExtension (Name × String) (Array (Name × String)) ←
  registerSimplePersistentEnvExtension {
    addEntryFn := Array.push
    addImportedFn := fun as => as.foldl Array.append #[]
  }

/-- `@[docFigure "Caption"]` on a constructor of a `@[rules ...]` judgement: its
    rule and the following ones (in `@[docRule]` order) are emitted in a separate
    figure with the given caption, after the judgement's main figure. -/
syntax (name := docFigureAttr) "docFigure" str : attr

initialize registerBuiltinAttribute {
  name := `docFigureAttr
  descr := "start a new generated figure at this rule"
  add := fun decl stx _ =>
    modifyEnv (docFigureExt.addEntry · (decl, stx[1].isStrLit?.getD ""))
}

/-- The caption of the figure started by the rule `decl`, if any. -/
def docFigure? (env : Environment) (decl : Name) : Option String :=
  ((docFigureExt.getState env).find? (·.1 == decl)).map (·.2)

/-- Look up the Typst rendering metadata mapped to `decl`, if any. -/
def typstEntry? (env : Environment) (decl : Name) : Option TypstEntry :=
  (typstExt.getState env).find? (·.decl == decl)

/-- Look up the Typst macro name mapped to `decl`, if any. -/
def typstName? (env : Environment) (decl : Name) : Option String :=
  (typstEntry? env decl).map (·.name)

/-- Whether equality premises should remain visible for this declaration. -/
def keepEqualities (env : Environment) (decl : Name) : Bool :=
  (keepEqualitiesExt.getState env).contains decl

end BorrowCheck.DocGen

end
