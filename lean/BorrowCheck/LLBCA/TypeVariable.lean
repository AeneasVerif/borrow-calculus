module

public import BorrowCheck.BC.TypeVariable
public import BorrowCheck.BC.Substitution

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

/-- An endpoint of a function-pointer constraint of a `γ`-instance: the endpoint
    `β` is `α`, or `α` is `∅` and `β` is `γ` (`doc/Proofs/llbca.typ`,
    `Eval-CallPtr-Body-Return`). -/
def EmptyInstLft (γ : BC.Lifetime) (α β : Option BC.LftVar) : Prop :=
  β = α ∨ (α = none ∧ β = some (.free γ))

mutual
/-- `τ' ∈ {∅ ↦ γ}^?(τ)`: `τ'` is a `γ`-instance of `τ` (`doc/Proofs/llbca.typ`,
    `Eval-CallPtr-Body-Return`). Every occurrence of `∅` in `τ` is replaced
    with `γ`, except that an endpoint `∅` of a constraint of a function-pointer
    type may also be kept; the layout annotations (the type of a bottom, the
    type arguments of a constructor application) are only equal up to
    lifetimes. Bound lifetimes are unchanged. -/
@[typst "pemptyinst" [true, true, true] false]
def EmptyInst (γ : BC.Lifetime) : BC.Value → BC.Value → Prop
  | .lit l, .lit l' => l' = l
  | .var a, .var a' => a' = a
  | .tuple τs, .tuple τs' => EmptyInsts γ τs τs'
  | .mutBorrow α τ_p τ_c, .mutBorrow α' τ_p' τ_c' =>
      α' = BC.LftVar.mapFree (fun α => some (BC.Lifetime.substEmpty γ α)) α ∧
        EmptyInst γ τ_p τ_p' ∧ EmptyInst γ τ_c τ_c'
  | .shrBorrow α τ, .shrBorrow α' τ' =>
      α' = BC.LftVar.mapFree (fun α => some (BC.Lifetime.substEmpty γ α)) α ∧
        EmptyInst γ τ τ'
  | .mutLoan α τ, .mutLoan α' τ' =>
      α' = BC.LftVar.mapFree (fun α => some (BC.Lifetime.substEmpty γ α)) α ∧
        EmptyInst γ τ τ'
  | .shrLoan α τ, .shrLoan α' τ' =>
      α' = BC.LftVar.mapFree (fun α => some (BC.Lifetime.substEmpty γ α)) α ∧
        EmptyInst γ τ τ'
  | .resBorrow α τ_p β τ_f, .resBorrow α' τ_p' β' τ_f' =>
      α' = BC.LftVar.mapFree (fun α => some (BC.Lifetime.substEmpty γ α)) α ∧
        β' = BC.LftVar.mapFree (fun α => some (BC.Lifetime.substEmpty γ α)) β ∧
        EmptyInst γ τ_p τ_p' ∧ EmptyInst γ τ_f τ_f'
  | .resLoan α τ_p τ_c β τ_f, .resLoan α' τ_p' τ_c' β' τ_f' =>
      α' = BC.LftVar.mapFree (fun α => some (BC.Lifetime.substEmpty γ α)) α ∧
        β' = BC.LftVar.mapFree (fun α => some (BC.Lifetime.substEmpty γ α)) β ∧
        EmptyInst γ τ_p τ_p' ∧ EmptyInst γ τ_c τ_c' ∧ EmptyInst γ τ_f τ_f'
  | .box τ, .box τ' => EmptyInst γ τ τ'
  | .adt T αs τs, .adt T' αs' τs' =>
      T' = T ∧ αs' = αs.map (BC.LftVar.mapFree (fun α => some (BC.Lifetime.substEmpty γ α))) ∧
        EmptyInsts γ τs τs'
  | .cons T n τs υs, .cons T' n' τs' υs' =>
      T' = T ∧ n' = n ∧ τs'.map BC.Value.eraseLifetimes = τs.map BC.Value.eraseLifetimes ∧
        EmptyInsts γ υs υs'
  | .bot τ, .bot τ' => τ'.eraseLifetimes = τ.eraseLifetimes
  | .fnPtr n C τs τ, .fnPtr n' C' τs' τ' =>
      n' = n ∧
        List.Forall₂ (fun c c' => EmptyInstLft γ c.shorter c'.shorter ∧
          EmptyInstLft γ c.longer c'.longer) C C' ∧
        EmptyInsts γ τs τs' ∧ EmptyInst γ τ τ'
  | .symbolic s l, .symbolic s' l' => s' = s ∧ l' = l
  | .ifThenElse s τ₀ τ₁, .ifThenElse s' τ₀' τ₁' =>
      s' = s ∧ EmptyInst γ τ₀ τ₀' ∧ EmptyInst γ τ₁ τ₁'
  | _, _ => False

/-- `EmptyInst` pointwise on lists of the same length. -/
def EmptyInsts (γ : BC.Lifetime) : List BC.Value → List BC.Value → Prop
  | [], [] => True
  | τ :: τs, τ' :: τs' => EmptyInst γ τ τ' ∧ EmptyInsts γ τs τs'
  | _, _ => False
end

end BorrowCheck.LLBCA

end
