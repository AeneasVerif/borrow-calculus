---
name: mechanizing-in-lean
description: Style conventions for mechanizing borrow calculus judgements in Lean 4
---

# Mechanizing in Lean — Style Conventions

## Inductive Judgements
When defining inductive judgements (Props) in Lean, **avoid dependently typed indices**. Instead, use parameters with equality premises.

Apply this convention to all inductive judgements: compatibility, access, read, write, subtyping, lifetime judgements, etc. across BC, LLBC, and LLBC^α.

### Bad (dependent indices)
```lean
inductive Compat : Value → Value → Prop where
  | lit :
      Compat (.lit l) (.lit l)
```

### Good (parameters + equality premises)
```lean
inductive Compat (v₀ v₁ : Value) : Prop where
  | lit :
      v₀ = .lit l →
      v₁ = .lit l →
      Compat v₀ v₁
```

This avoids dependent elimination issues in Lean 4 and makes case analysis simpler.

## Variable names

Pay attention to follow the reference closely when naming variables.

If the reference uses a Greek symbol (e.g., `Omega`), you should use the same.

If the reference uses a superscript or a subscript (e.g., `$tau_c$`), you should use one.
If it doesn't, you should not. The subscript must also match exactly: if the reference uses
`$tau_c$` Or `$tau_"c"$`, use `τ_c` in the Lean mechanization, not `τ_cur` (the subscript
should match).

Pay attention to the position of ticks (i.e., the ' symbol): it is better to put it before
the subscript (this is valid for the Lean and the typst): `$tau'_c$` rather than
`$tau_c'$` (otherwise the tick is added to the subscript, not to the `tau`).
