---
name: mechanizing-in-lean
description: Style conventions for mechanizing borrow calculus judgements in Lean 4
---

# Mechanizing in Lean — Style Conventions

When defining inductive judgements (Props) in Lean, **avoid dependently typed indices**. Instead, use parameters with equality premises.

Apply this convention to all inductive judgements: compatibility, access, read, write, subtyping, lifetime judgements, etc. across BC, LLBC, and LLBC^α.

## Bad (dependent indices)
```lean
inductive Compat : Value → Value → Prop where
  | lit :
      Compat (.lit l) (.lit l)
```

## Good (parameters + equality premises)
```lean
inductive Compat (v₀ v₁ : Value) : Prop where
  | lit :
      v₀ = .lit l →
      v₁ = .lit l →
      Compat v₀ v₁
```

This avoids dependent elimination issues in Lean 4 and makes case analysis simpler.