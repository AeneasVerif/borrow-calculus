module

public import BorrowCheck.BC.TypeVariable
public import BorrowCheck.BC.Substitution
public import BorrowCheck.BC.Reorganization

@[expose] public section

namespace BorrowCheck.LLBCA

structure TyVarCtx where
  types : String → Option BC.Value
  constraints : Set BC.TyVarConstraint

@[typst "tyvarempty"]
def TyVarCtx.empty : TyVarCtx := ⟨fun _ => none, ∅⟩

@[typst "tyvarcontains" [true, true]]
def TyVarCtx.Contains (Δ : TyVarCtx) (name : String) : Prop :=
  ∃ τ, Δ.types name = some τ

@[typst "tobc" [false] false]
def TyVarCtx.toBC (Δ : TyVarCtx) : BC.TyVarCtx :=
  { names := { name | Δ.Contains name }
    constraints := Δ.constraints }

@[typst "jtycopy" [true, true]]
abbrev TyVarCopy (Δ : TyVarCtx) (name : String) : Prop :=
  BC.TyVarCopy Δ.toBC name

@[typst "jtymove" [true, true]]
abbrev TyVarMove (Δ : TyVarCtx) (name : String) : Prop :=
  BC.TyVarMove Δ.toBC name

@[typst "jtyforget" [true, true]]
abbrev TyVarForget (Δ : TyVarCtx) (name : String) : Prop :=
  BC.TyVarForget Δ.toBC name

@[typst "jtycallable" [true, true]]
abbrev TyVarCallable (Δ : TyVarCtx) (name : String) : Prop :=
  BC.TyVarCallable Δ.toBC name

/-- `σ_Δ`: the finite type substitution instantiating every type variable
    `a ∈ Δ` by `Δ[a]`; missing variables and all lifetimes are unchanged. -/
@[typst "llbcTyVarSubst" [true] false]
def TyVarCtx.layoutSubst (Δ : TyVarCtx) : BC.Subst where
  lft := id
  ty a := (Δ.types a).getD (.var a)

/-- `collapse_{Γ,γ}(τ) ::= {∅ ↦ γ}({β ↦ ∅ | Γ ⊢ dead(β)}(τ))`
    (`doc/Proofs/llbca.typ`, `Eval-CallPtr-Body-Return`): `τ` in
    which every lifetime dead in `Γ`, `∅` included, is replaced by `γ`. As in
    `EndValue-FnPtr`, neither substitution is applied inside the layout annotations
    (the type of a bottom, the type arguments of a constructor application). -/
@[typst "pcollapse" [true, true, true] false]
noncomputable def Value.collapse (Γ : BC.LftCtx) (γ : BC.Lifetime) (τ : BC.Value) : BC.Value :=
  (τ.endDeadLifetimes Γ).mapOptLifetimesNoLayout (fun α => some (BC.Lifetime.substEmpty γ α))

end BorrowCheck.LLBCA

end
