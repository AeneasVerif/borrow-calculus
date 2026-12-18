module

public import BorrowCheck.BC.Env
public import BorrowCheck.BC.EvalStatement

/-!
# Symbolic value expansion as a function

The reference defines `expand(s, b, τ)` (`doc/BC/14-statements.typ`, symbolic
value expansion) as a function; the definition layer mechanizes it as a relation
(`Ty.Expand`, which opens the binder of a function pointer with fresh
lifetimes). The structural function below is an expansion of the values whose
lifetimes are free outside binders (`Ty.Expand.expandFn`, in
`BorrowCheck.BC.Proofs.ExpandGraph`): the proofs reason about the function. The
other expansions only differ from it in their layout annotations, where closing the
binder may capture lifetimes (`BorrowCheck.BC.Proofs.ExpandAnnotations`).
-/

@[expose] public section

namespace BorrowCheck.BC

/-- `expand(s, b, τ)` computed structurally (the binder of a function pointer is
    traversed without being opened). -/
def Ty.expandFn (s : SymbolicId) (b : Bool) : Ty → Ty
  | .lit τ => .lit τ
  | .var a => .var a
  | .tuple τs => .tuple (τs.map (expandFn s b))
  | .mutBorrow α τ_p τ_c => .mutBorrow α (expandFn s b τ_p) (expandFn s b τ_c)
  | .shrBorrow α τ => .shrBorrow α (expandFn s b τ)
  | .mutLoan α τ => .mutLoan α (expandFn s b τ)
  | .shrLoan α τ => .shrLoan α (expandFn s b τ)
  | .resBorrow α τ_p β τ_f => .resBorrow α (expandFn s b τ_p) β (expandFn s b τ_f)
  | .resLoan α τ_p τ_c β τ_f =>
      .resLoan α (expandFn s b τ_p) (expandFn s b τ_c) β (expandFn s b τ_f)
  | .box τ => .box (expandFn s b τ)
  | .adt T αs τs => .adt T αs (τs.map (expandFn s b))
  | .cons T n τs υs => .cons T n τs (υs.map (expandFn s b))
  | .bot τ => .bot τ
  | .fnPtr n C τs τ => .fnPtr n C (τs.map (expandFn s b)) (expandFn s b τ)
  | .symbolic s' τ => .symbolic s' τ
  | .ifThenElse s' τ₀ τ₁ =>
      if s = s' then
        if b then expandFn s b τ₀ else expandFn s b τ₁
      else
        .ifThenElse s' (expandFn s b τ₀) (expandFn s b τ₁)
  | .variants T τs V =>
      .variants T τs (V.map fun υs? => match _ : υs? with
        | none => none
        | some υs => some (υs.map (expandFn s b)))

theorem Ty.expandFn_variants (s : SymbolicId) (b : Bool) (T : String) (τs : List Ty)
    (V : List (Option (List Ty))) :
    Ty.expandFn s b (.variants T τs V) =
      .variants T τs (V.map (Option.map (List.map (Ty.expandFn s b)))) := by
  simp only [Ty.expandFn, Ty.variants.injEq, true_and]
  congr 1
  funext υs?
  cases υs? <;> rfl

/-- `expand(s, b, Ω)` computed structurally (`Ty.expandFn`). -/
def Env.expandFn (s : SymbolicId) (b : Bool) (Ω : Env) : Env :=
  ⟨Ω.bindings.map fun (x, τ) => (x, τ.expandFn s b)⟩

end BorrowCheck.BC

end
