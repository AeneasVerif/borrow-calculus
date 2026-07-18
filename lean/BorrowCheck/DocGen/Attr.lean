import Lean

/-!
# Attributes driving typst document generation

This module defines two attributes used to auto-generate typst figures from the
Lean mechanization:

* `@[rules "Figure title", "Prefix"]` marks an inductive proposition (a judgement)
  that should be turned into a typst `#figure`. Every constructor becomes a rule
  whose name is `Prefix-<Ctor>` (with the constructor name's first letter capitalized).

* `@[typst "name"]` maps a Lean declaration (an inductive judgement, a data
  constructor, or a helper definition) to the name of the typst function/macro that
  renders it.

Env extensions and `registerBuiltinAttribute` cannot be defined and used in the same
module, so this infrastructure lives here and is imported by the definition files.
-/

open Lean

namespace BorrowCheck.DocGen

/-- A judgement marked for figure generation. -/
structure RulesEntry where
  /-- The name of the annotated inductive. -/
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

/-- Extension mapping Lean declarations to their typst macro name. -/
initialize typstExt : SimplePersistentEnvExtension (Name × String) (Array (Name × String)) ←
  registerSimplePersistentEnvExtension {
    addEntryFn := Array.push
    addImportedFn := fun as => as.foldl Array.append #[]
  }

/-- A merge directive: the `ext` inductive's rules should be emitted (with prefix
    `prefix`) at the front of the figure produced for the inductive whose final name
    component is `targetLast`. -/
structure RulesExtEntry where
  /-- The inductive contributing extra rules. -/
  ext : Name
  /-- The final name component of the target figure's inductive (e.g. `Read`). -/
  targetLast : Name
  /-- The rule-name prefix to use for the merged rules. -/
  «prefix» : String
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
  deriving Inhabited, Repr

/-- Extension collecting per-constructor rule-name overrides, in registration order.
    When a `@[rules ...]` inductive has any overridden constructors, the generator emits
    exactly those constructors, in this registration order, using these names. -/
initialize docRuleExt : SimplePersistentEnvExtension DocRuleEntry (Array DocRuleEntry) ←
  registerSimplePersistentEnvExtension {
    addEntryFn := Array.push
    addImportedFn := fun as => as.foldl Array.append #[]
  }

/-- `@[rules "Figure title", "Prefix"]` on an inductive proposition. -/
syntax (name := rulesAttr) "rules" str "," str : attr

initialize registerBuiltinAttribute {
  name := `rulesAttr
  descr := "mark an inductive judgement for typst figure generation"
  add := fun decl stx _ => do
    let title := stx[1].isStrLit?.getD ""
    let «prefix» := stx[3].isStrLit?.getD ""
    modifyEnv (rulesExt.addEntry · { ind := decl, title, «prefix» })
}

/-- `@[typst "name"]` maps a declaration to a typst macro name. -/
syntax (name := typstAttr) "typst" str : attr

initialize registerBuiltinAttribute {
  name := `typstAttr
  descr := "map a Lean declaration to a typst macro name"
  add := fun decl stx _ => do
    let name := stx[1].isStrLit?.getD ""
    modifyEnv (typstExt.addEntry · (decl, name))
}

/-- `@[rules_ext Target "Prefix"]` merges this inductive's rules (named with `Prefix`)
    into the figure generated for the inductive `Target`, as a prefix. -/
syntax (name := rulesExtAttr) "rules_ext" ident str : attr

initialize registerBuiltinAttribute {
  name := `rulesExtAttr
  descr := "merge this inductive's rules into another inductive's figure"
  add := fun decl stx _ => do
    let targetLast := stx[1].getId
    let «prefix» := stx[2].isStrLit?.getD ""
    modifyEnv (rulesExtExt.addEntry · { ext := decl, targetLast, «prefix» })
}

/-- `@[docRule "Rule-Name-Suffix"]` overrides a constructor's generated rule name and,
    collectively, the order in which the enclosing figure's rules are emitted. -/
syntax (name := docRuleAttr) "docRule" str : attr

initialize registerBuiltinAttribute {
  name := `docRuleAttr
  descr := "override the generated rule name for an inductive constructor"
  add := fun decl stx _ => do
    let name := stx[1].isStrLit?.getD ""
    modifyEnv (docRuleExt.addEntry · { ctor := decl, name })
}

/-- Look up the typst macro name mapped to `decl`, if any. -/
def typstName? (env : Environment) (decl : Name) : Option String :=
  (typstExt.getState env).findSome? (fun (n, s) => if n == decl then some s else none)

end BorrowCheck.DocGen
