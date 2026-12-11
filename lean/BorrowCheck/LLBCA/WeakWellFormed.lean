module

public import BorrowCheck.LLBCA.Compatibility
public import BorrowCheck.BC.WellFormed
public import BorrowCheck.BC.EvalRvalue

@[expose] public section

namespace BorrowCheck.LLBCA

mutual

/-- Recursive annotation well-formedness and compatibility of all stored views,
    without the stronger typing, forgetting, or lifetime obligations. -/
def Value.WeakWellFormed (D : BC.DeclCtx) (Δ : TyVarCtx) (v : Value) : Prop :=
  match v with
  | .lit _ _ => True
  | .var name v =>
      ∃ τ, Δ.types name = some τ ∧
        BC.Ty.WellFormed D Δ.toBC τ ∧
        CompatType D v τ ∧ v.WeakWellFormed D Δ
  | .tuple vs => Values.WeakWellFormed D Δ vs
  | .mutLoan _ _ _ _ τ_f τs =>
      BC.Ty.WellFormed D Δ.toBC τ_f ∧
      ∀ τ ∈ τs, BC.Ty.WellFormed D Δ.toBC τ ∧ BC.Compat D τ_f τ
  | .mutBorrow _ _ _ τ_p_0 τ_p v =>
      CompatType D v τ_p ∧ v.WeakWellFormed D Δ ∧
      BC.Ty.WellFormed D Δ.toBC τ_p ∧
      BC.Compat D τ_p τ_p_0 ∧ BC.Ty.WellFormed D Δ.toBC τ_p_0
  | .deadMutBorrow _ τ_p_0 τ_p τ_c_0 τ_c none =>
      BC.Compat D τ_p τ_c ∧
      BC.Ty.WellFormed D Δ.toBC τ_p ∧ BC.Ty.WellFormed D Δ.toBC τ_c ∧
      BC.Compat D τ_p τ_p_0 ∧ BC.Ty.WellFormed D Δ.toBC τ_p_0 ∧
      BC.Compat D τ_c_0 τ_c ∧ BC.Ty.WellFormed D Δ.toBC τ_c_0
  | .deadMutBorrow α τ_p_0 τ_p τ_c_0 τ_c (some v) =>
      BC.Compat D τ_p τ_c ∧
      BC.Ty.WellFormed D Δ.toBC τ_p ∧ BC.Ty.WellFormed D Δ.toBC τ_c ∧
      BC.Compat D τ_p τ_p_0 ∧ BC.Ty.WellFormed D Δ.toBC τ_p_0 ∧
      BC.Compat D τ_c_0 τ_c ∧ BC.Ty.WellFormed D Δ.toBC τ_c_0 ∧
      CompatType D v (.mutBorrow α τ_p τ_c) ∧ v.WeakWellFormed D Δ
  | .cyclicMutLoan _ _ _ _ τ_f τs =>
      BC.Ty.WellFormed D Δ.toBC τ_f ∧
      ∀ τ ∈ τs, BC.Ty.WellFormed D Δ.toBC τ ∧ BC.Compat D τ_f τ
  | .cyclicMutBorrow _ _ _ τ_p_0 τ_p τ_c_0 τ_c v_c =>
      BC.Compat D τ_p τ_c ∧ CompatType D v_c τ_c ∧
      v_c.WeakWellFormed D Δ ∧
      BC.Ty.WellFormed D Δ.toBC τ_p ∧ BC.Ty.WellFormed D Δ.toBC τ_c ∧
      BC.Compat D τ_p τ_p_0 ∧ BC.Ty.WellFormed D Δ.toBC τ_p_0 ∧
      BC.Compat D τ_c_0 τ_c ∧ BC.Ty.WellFormed D Δ.toBC τ_c_0
  | .pinnedMutBorrow _ _ _ τ_p_0 τ_p τ_c v_c =>
      BC.Compat D τ_p τ_c ∧ CompatType D v_c τ_c ∧
      v_c.WeakWellFormed D Δ ∧
      BC.Ty.WellFormed D Δ.toBC τ_p ∧ BC.Ty.WellFormed D Δ.toBC τ_c ∧
      BC.Compat D τ_p τ_p_0 ∧ BC.Ty.WellFormed D Δ.toBC τ_p_0
  | .virtualMutLoan _ _ v τ_f τs =>
      v.WeakWellFormed D Δ ∧ CompatType D v τ_f ∧
      BC.Ty.WellFormed D Δ.toBC τ_f ∧
      ∀ τ ∈ τs, BC.Ty.WellFormed D Δ.toBC τ ∧ BC.Compat D τ_f τ
  | .fakeMutLoan _ v => v.WeakWellFormed D Δ
  | .shrLoan _ _ _ v => v.WeakWellFormed D Δ
  | .shrBorrow _ _ τ₀ _ τ =>
      BC.Compat D τ₀ τ ∧
      BC.Ty.WellFormed D Δ.toBC τ₀ ∧ BC.Ty.WellFormed D Δ.toBC τ
  | .deadShrBorrow _ τ₀ τ none =>
      BC.Ty.WellFormed D Δ.toBC τ ∧
      BC.Compat D τ₀ τ ∧ BC.Ty.WellFormed D Δ.toBC τ₀
  | .deadShrBorrow α τ₀ τ (some v) =>
      BC.Ty.WellFormed D Δ.toBC τ ∧
      BC.Compat D τ₀ τ ∧ BC.Ty.WellFormed D Δ.toBC τ₀ ∧
      CompatType D v (.shrBorrow α τ) ∧ v.WeakWellFormed D Δ
  | .resBorrow _ _ _ _ τ_p τs _ _ τ_f_0 τ_f =>
      BC.Compat D τ_p τ_f ∧
      BC.Ty.WellFormed D Δ.toBC τ_p ∧
      BC.Ty.WellFormed D Δ.toBC τ_f ∧
      BC.Compat D τ_f τ_f_0 ∧ BC.Ty.WellFormed D Δ.toBC τ_f_0 ∧
      ∀ τ ∈ τs, BC.Ty.WellFormed D Δ.toBC τ ∧ BC.Compat D τ_p τ
  | .activatedResBorrow α τ_p β τ_f v_b =>
      BC.Ty.WellFormed D Δ.toBC (.resBorrow α τ_p β τ_f) ∧
      v_b.WeakWellFormed D Δ ∧ CompatType D v_b (.mutBorrow β τ_f τ_p)
  | .cyclicResBorrow _ _ _ _ τ_f_0 τ_f τ_p τs =>
      BC.Compat D τ_f τ_p ∧
      BC.Ty.WellFormed D Δ.toBC τ_f ∧
      BC.Compat D τ_f τ_f_0 ∧ BC.Ty.WellFormed D Δ.toBC τ_f_0 ∧
      BC.Ty.WellFormed D Δ.toBC τ_p ∧
      ∀ τ ∈ τs, BC.Ty.WellFormed D Δ.toBC τ ∧ BC.Compat D τ_p τ
  | .resLoan _ _ _ _ τ_p v_c _ _ _ τ_f τs =>
      v_c.WeakWellFormed D Δ ∧ CompatType D v_c τ_p ∧
      BC.Compat D τ_p τ_f ∧
      BC.Ty.WellFormed D Δ.toBC τ_p ∧
      BC.Ty.WellFormed D Δ.toBC τ_f ∧
      ∀ τ ∈ τs, BC.Ty.WellFormed D Δ.toBC τ ∧ BC.Compat D τ_f τ
  | .activatedResLoan α τ_p τ_c β τ_f v_l =>
      BC.Ty.WellFormed D Δ.toBC (.resLoan α τ_p τ_c β τ_f) ∧
      v_l.WeakWellFormed D Δ ∧ CompatType D v_l (.mutLoan β τ_f)
  | .cyclicResLoan _ _ _ _ _ τ_f τs v_c =>
      v_c.WeakWellFormed D Δ ∧
      BC.Ty.WellFormed D Δ.toBC τ_f ∧
      ∀ τ ∈ τs, BC.Ty.WellFormed D Δ.toBC τ ∧ BC.Compat D τ_f τ
  | .box v => v.WeakWellFormed D Δ
  | .adt T n cons αs? τs vs ηs ζ φ =>
      (∃ T_d, D.HasTypeDecl T T_d ∧
        (cons = true ↔ αs? = none) ∧
        (∀ αs θ₀, αs? = some (αs, θ₀) → αs.length = T_d.lifetimes.length ∧
          (∃ (αs₀ : List (Option Lifetime)) (τs₀ : List BC.Ty),
            θ₀ = .adt T (αs₀.map BC.LftVar.ofOpt) τs₀ ∧
            αs₀.length = T_d.lifetimes.length ∧ τs₀.length = T_d.typeVars.length) ∧
          BC.Ty.WellFormed D Δ.toBC θ₀ ∧
          BC.Compat D θ₀ (.adt T (αs.map BC.LftVar.ofOpt) τs)) ∧
        τs.length = T_d.typeVars.length ∧
        n < T_d.constructors.length ∧
        (cons = true → ηs = [] ∧ ζ = none ∧ φ = false) ∧
          let αs := (αs?.map Prod.fst).getD (List.replicate T_d.lifetimes.length none)
          ∀ τf, T_d.fieldTypes n αs τs = τf →
            vs.length = τf.length ∧
            ∀ k (hk : k < vs.length) (hk' : k < τf.length),
              CompatType D vs[k] τf[k]) ∧
      Values.WeakWellFormed D Δ vs ∧
      ∀ τ ∈ τs, BC.Ty.WellFormed D Δ.toBC τ
  /- A set of variants: the actual constructor is not among the other variants,
     the set of the other variants completed with the actual constructor at its
     declared field types is a well-formed BC type (which gives the arity and
     layout of the other variants), and the fields have the declared layout. -/
  | .variants T n τs vs V =>
      BC.Variants.lookup V n = none ∧
      (∃ T_d, D.HasTypeDecl T T_d ∧
        n < T_d.constructors.length ∧
        BC.Ty.WellFormed D Δ.toBC
          (.variants T τs (V.set n (some (T_d.fieldTypes n T_d.emptyLftArgs τs)))) ∧
        ∀ τf, T_d.fieldTypes n T_d.emptyLftArgs τs = τf →
          vs.length = τf.length ∧
          ∀ k (hk : k < vs.length) (hk' : k < τf.length),
            CompatType D vs[k] τf[k]) ∧
      Values.WeakWellFormed D Δ vs
  | .bot none τ => BC.Ty.WellFormed D Δ.toBC τ
  | .bot (some v) τ =>
      CompatType D v τ ∧ v.WeakWellFormed D Δ ∧
      BC.Ty.WellFormed D Δ.toBC τ
  | .ifThenElse _ _ v τ_i_0 τ =>
      v.WeakWellFormed D Δ ∧ BC.Ty.WellFormed D Δ.toBC τ ∧ CompatType D v τ ∧
      BC.Compat D τ_i_0 τ ∧ BC.Ty.WellFormed D Δ.toBC τ_i_0
  | .fnPtr f τs τ_fn τ_fn_0 =>
      (∀ τ ∈ τs, BC.Ty.WellFormed D Δ.toBC τ) ∧ BC.Ty.WellFormed D Δ.toBC τ_fn ∧
      -- the signature at some lifetime arguments is layout-compatible with the
      -- visible type
      ∃ f_d, D.HasFunDecl f f_d ∧
        (∃ (βs : List BC.Lifetime) (κs : List (Option BC.Lifetime)),
          -- the vector `κs` instantiates every lifetime parameter of `f`
          κs.length = f_d.lifetimes.length ∧
          BC.Compat D (f_d.sig βs κs τs) τ_fn) ∧
        -- the type instantiation has the proper length
        τs.length = f_d.typeVars.length ∧
        -- the pinned initial visible type has the layout of the visible type
        BC.Compat D τ_fn_0 τ_fn ∧ BC.Ty.WellFormed D Δ.toBC τ_fn_0

def Values.WeakWellFormed (D : BC.DeclCtx) (Δ : TyVarCtx) (vs : List Value) : Prop :=
  match vs with
  | [] => True
  | v :: vs => v.WeakWellFormed D Δ ∧ Values.WeakWellFormed D Δ vs

end

end BorrowCheck.LLBCA

end
