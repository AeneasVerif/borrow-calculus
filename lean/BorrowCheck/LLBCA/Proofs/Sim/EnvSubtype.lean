/-
  BorrowCheck.LLBCA.Proofs.Sim.EnvSubtype — Subtyping between an LLBC^α and a BC environment.

  `Γ ⊢ Ω_llbca ≤ Ω_bc` compares the two environments binding-by-binding, in order:
  - an anonymous LLBC^α binding `_ ↦ v` (BC has no anonymous bindings) requires `Γ ⊢ v ≤ ⊥`,
    i.e. `v` is droppable;
  - a named LLBC^α binding `x ↦ v` and BC binding `x ↦ τ` require `Γ ⊢ v ≤ τ`.
  The environments therefore have different lengths (the LLBC^α side has extra anonymous
  bindings).
-/
import BorrowCheck.LLBCA.Typing
import BorrowCheck.BC.Env

namespace BorrowCheck.LLBCA

open BorrowCheck.BC (LftCtx)

/-- Binding-list subtyping between LLBC^α bindings and BC bindings. -/
inductive BindingsSubtype (Γ : LftCtx) :
    List (TypedBinder × Value) → List (String × BC.Value) → Prop where
  /-- Empty environments. -/
  | nil : ∀ {bl : List (TypedBinder × Value)} {br : List (String × BC.Value)},
      bl = [] → br = [] → BindingsSubtype Γ bl br
  /-- An anonymous LLBC^α binding is consumed on the left only; `v` must be droppable. -/
  | anon : ∀ {bl br} {b : TypedBinder} {v : Value} {rest : List (TypedBinder × Value)}
      {τ : BC.Value},
      bl = (b, v) :: rest →
      b.binder = .anon →
      HasType Γ v (.bot τ) →
      BindingsSubtype Γ rest br →
      BindingsSubtype Γ bl br
  /-- A named LLBC^α binding `x ↦ v` matches a BC binding `x ↦ τ` with `Γ ⊢ v ≤ τ`. -/
  | named : ∀ {bl br} {b : TypedBinder} {x : String} {v : Value} {τ : BC.Value}
      {rest : List (TypedBinder × Value)} {restBC : List (String × BC.Value)},
      bl = (b, v) :: rest →
      br = (x, τ) :: restBC →
      b.binder = .named x →
      HasType Γ v τ →
      BindingsSubtype Γ rest restBC →
      BindingsSubtype Γ bl br

/-- `Γ ⊢ Ω_llbca ≤ Ω_bc`: subtyping between an LLBC^α environment and a BC environment. -/
def EnvSubtype (Γ : LftCtx) (Ωl : Env) (Ωr : BC.Env) : Prop :=
  BindingsSubtype Γ Ωl.bindings Ωr.bindings

end BorrowCheck.LLBCA
