module

public import BorrowCheck.LLBCA.Env
public import BorrowCheck.BC.Proofs.ExpandFn

/-!
# LLBCα symbolic value expansion as a function

The definition layer mechanizes `expand(s, b, v)` (`doc/Proofs/llbca.typ`,
§ Statement evaluation) as a relation (`Value.Expand`, `Env.Expand`). The
structural function below is one of its expansions (`Value.Expand.expandFn`, in
`BorrowCheck.LLBCA.Proofs.ExpandGraph`), which the proofs reason about; the other
expansions only differ from it in the layout annotations of their BC types.
-/

@[expose] public section

namespace BorrowCheck.LLBCA

/-- `expand(s, b, v)` computed structurally; the BC types are expanded with
    `BC.Ty.expandFn`. -/
def Value.expandFn (s : SymbolicId) (b : Bool) : Value → Value
  | .lit q v_lit => .lit q v_lit
  | .var a v => .var a (expandFn s b v)
  | .tuple vs => .tuple (vs.map (expandFn s b))
  | .mutLoan vis ℓ α₀ α τ_f τs =>
      .mutLoan vis ℓ α₀ α (τ_f.expandFn s b) (τs.map (BC.Ty.expandFn s b))
  | .mutBorrow ℓ α₀ α τ_p_0 τ_p v =>
      .mutBorrow ℓ α₀ α (τ_p_0.expandFn s b) (τ_p.expandFn s b) (expandFn s b v)
  | .deadMutBorrow α τ_p_0 τ_p τ_c_0 τ_c none =>
      .deadMutBorrow α (τ_p_0.expandFn s b) (τ_p.expandFn s b) (τ_c_0.expandFn s b)
        (τ_c.expandFn s b) none
  | .deadMutBorrow α τ_p_0 τ_p τ_c_0 τ_c (some v) =>
      .deadMutBorrow α (τ_p_0.expandFn s b) (τ_p.expandFn s b) (τ_c_0.expandFn s b)
        (τ_c.expandFn s b) (some (expandFn s b v))
  | .cyclicMutLoan vis ℓ Α_c α τ_f τs =>
      .cyclicMutLoan vis ℓ Α_c α (τ_f.expandFn s b) (τs.map (BC.Ty.expandFn s b))
  | .cyclicMutBorrow ℓ Α_c α τ_p_0 τ_p τ_c_0 τ_c v =>
      .cyclicMutBorrow ℓ Α_c α (τ_p_0.expandFn s b) (τ_p.expandFn s b) (τ_c_0.expandFn s b)
        (τ_c.expandFn s b) (expandFn s b v)
  | .pinnedMutBorrow ℓ α₀ β_c τ_p_0 τ_p τ_c v =>
      .pinnedMutBorrow ℓ α₀ β_c (τ_p_0.expandFn s b) (τ_p.expandFn s b) (τ_c.expandFn s b)
        (expandFn s b v)
  | .virtualMutLoan α₀ α v τ_f τs =>
      .virtualMutLoan α₀ α (expandFn s b v) (τ_f.expandFn s b)
        (τs.map (BC.Ty.expandFn s b))
  | .fakeMutLoan α v => .fakeMutLoan α (expandFn s b v)
  | .shrLoan vis ℓ α v => .shrLoan vis ℓ α (expandFn s b v)
  | .shrBorrow ℓ α₀ τ₀ α τ =>
      .shrBorrow ℓ α₀ (τ₀.expandFn s b) α (τ.expandFn s b)
  | .deadShrBorrow α τ₀ τ none => .deadShrBorrow α (τ₀.expandFn s b) (τ.expandFn s b) none
  | .deadShrBorrow α τ₀ τ (some v) =>
      .deadShrBorrow α (τ₀.expandFn s b) (τ.expandFn s b) (some (expandFn s b v))
  | .resBorrow res ℓ α₀ α τ_p τs β₀ β τ_f_0 τ_f =>
      .resBorrow res ℓ α₀ α (τ_p.expandFn s b) (τs.map (BC.Ty.expandFn s b))
        β₀ β (τ_f_0.expandFn s b) (τ_f.expandFn s b)
  | .activatedResBorrow α τ_p β τ_f v =>
      .activatedResBorrow α (τ_p.expandFn s b) β (τ_f.expandFn s b) (expandFn s b v)
  | .cyclicResBorrow ℓ Α_c β₀ β τ_f_0 τ_f τ_p τs =>
      .cyclicResBorrow ℓ Α_c β₀ β (τ_f_0.expandFn s b) (τ_f.expandFn s b) (τ_p.expandFn s b)
        (τs.map (BC.Ty.expandFn s b))
  | .resLoan res ℓ α₀ α τ_p v vis β₀ β τ_f τs =>
      .resLoan res ℓ α₀ α (τ_p.expandFn s b) (expandFn s b v)
        vis β₀ β (τ_f.expandFn s b) (τs.map (BC.Ty.expandFn s b))
  | .activatedResLoan α τ_p τ_c β τ_f v =>
      .activatedResLoan α (τ_p.expandFn s b) (τ_c.expandFn s b) β
        (τ_f.expandFn s b) (expandFn s b v)
  | .cyclicResLoan vis ℓ Α_c β₀ β τ_f τs v =>
      .cyclicResLoan vis ℓ Α_c β₀ β (τ_f.expandFn s b) (τs.map (BC.Ty.expandFn s b))
        (expandFn s b v)
  | .box v => .box (expandFn s b v)
  | .adt T n cons αs τs vs ηs ζ φ =>
      .adt T n cons (if cons then αs else αs.map fun (αs, θ₀) => (αs, θ₀.expandFn s b))
        (if cons then τs else τs.map (BC.Ty.expandFn s b))
        (vs.map (expandFn s b)) ηs ζ φ
  | .variants T n τs vs V =>
      .variants T n τs (vs.map (expandFn s b))
        (V.map (Option.map (List.map (BC.Ty.expandFn s b))))
  | .bot none τ => .bot none τ
  | .bot (some v) τ => .bot (some (expandFn s b v)) τ
  | .fnPtr f τs τ_fn τ_fn_0 =>
      .fnPtr f τs (τ_fn.expandFn s b) (τ_fn_0.expandFn s b)
  | .ifThenElse s' b' v τ_i_0 τ =>
      if s = s' then expandFn s b v
      else .ifThenElse s' b' (expandFn s b v) (τ_i_0.expandFn s b) (τ.expandFn s b)

/-- `expand(s, b, Ω)` computed structurally (`Value.expandFn`); the frames are
    kept. -/
def Env.expandFn (s : SymbolicId) (b : Bool) (Ω : Env) : Env :=
  ⟨Ω.elems.map fun
    | .binding binder v => .binding binder (v.expandFn s b)
    | .frame => .frame, Ω.upConstraints⟩

end BorrowCheck.LLBCA

end
