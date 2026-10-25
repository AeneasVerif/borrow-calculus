/-
  BorrowCheck.LLBCA.Hidden — Well-formedness of the hidden lifetimes

  See `doc/Proofs/llbca.typ` (§ Lifetime contexts): the hidden lifetimes of an
  LLBC^α lifetime context and the hidden lists of the ADT values of an
  environment, `hidden_wf(Γ, Ω)`, the validity of the hidden constraints,
  `hidden_constraints_valid(Γ, Ω)`, and the replacement of hidden lists,
  `Ω ≈_hidden Ω'`.
-/
module

public import BorrowCheck.LLBCA.Path
public import BorrowCheck.LLBCA.ToBC
public import BorrowCheck.DocGen.Attr

@[expose] public section

namespace BorrowCheck.LLBCA

/-! ### Replacing hidden lists -/

/-- `v` with the hidden list of every ADT value replaced by `[]`. -/
def Value.clearHidden : Value → Value
  | .lit q l => .lit q l
  | .var a v => .var a v.clearHidden
  | .tuple vs => .tuple (vs.map Value.clearHidden)
  | .mutLoan vis ℓ α₀ α τ_f τs => .mutLoan vis ℓ α₀ α τ_f τs
  | .mutBorrow ℓ α₀ α τ_p_0 τ_p v => .mutBorrow ℓ α₀ α τ_p_0 τ_p v.clearHidden
  | .deadMutBorrow α τ_p_0 τ_p τ_c_0 τ_c => .deadMutBorrow α τ_p_0 τ_p τ_c_0 τ_c
  | .cyclicMutLoan vis ℓ Α_c α τ_f τs => .cyclicMutLoan vis ℓ Α_c α τ_f τs
  | .cyclicMutBorrow ℓ Α_c β τ_p_0 τ_p τ_c_0 τ_c v =>
      .cyclicMutBorrow ℓ Α_c β τ_p_0 τ_p τ_c_0 τ_c v.clearHidden
  | .virtualMutLoan α₀ α v τ_f τs => .virtualMutLoan α₀ α v.clearHidden τ_f τs
  | .fakeMutLoan α v => .fakeMutLoan α v.clearHidden
  | .shrLoan vis ℓ α v => .shrLoan vis ℓ α v.clearHidden
  | .shrBorrow ℓ α₀ τ₀ α τ => .shrBorrow ℓ α₀ τ₀ α τ
  | .deadShrBorrow α τ₀ τ => .deadShrBorrow α τ₀ τ
  | .resBorrow res ℓ α₀ α τ_p τs β₀ β τ_f_0 τ_f => .resBorrow res ℓ α₀ α τ_p τs β₀ β τ_f_0 τ_f
  | .activatedResBorrow α τ_p β τ_f v_b => .activatedResBorrow α τ_p β τ_f v_b.clearHidden
  | .cyclicResBorrow ℓ Α_c β₀ β τ_f_0 τ_f τ_p τs => .cyclicResBorrow ℓ Α_c β₀ β τ_f_0 τ_f τ_p τs
  | .resLoan res ℓ α₀ α τ_p v_c vis β₀ β τ_f τs =>
      .resLoan res ℓ α₀ α τ_p v_c.clearHidden vis β₀ β τ_f τs
  | .activatedResLoan α τ_p τ_c β τ_f v_l => .activatedResLoan α τ_p τ_c β τ_f v_l.clearHidden
  | .cyclicResLoan vis ℓ Α_c β₀ β τ_f τs v_c =>
      .cyclicResLoan vis ℓ Α_c β₀ β τ_f τs v_c.clearHidden
  | .box v => .box v.clearHidden
  | .adt T n cons αs? τs vs _ => .adt T n cons αs? τs (vs.map Value.clearHidden) []
  | .bot none τ => .bot none τ
  | .bot (some v) τ => .bot (some v.clearHidden) τ
  | .fnPtr f τs τ_fn τ_fn_0 => .fnPtr f τs τ_fn τ_fn_0
  | .ifThenElse s b v τ_i_0 τ => .ifThenElse s b v.clearHidden τ_i_0 τ

/-- `Ω ≈_hidden Ω'`: `Ω'` is `Ω` where the hidden lists of some ADT values have been
    replaced, that is, the two environments coincide once every hidden list is
    cleared. -/
@[typst "jrehide" [true, true] false]
def Env.Rehide (Ω Ω' : Env) : Prop :=
  List.Forall₂
    (fun e e' =>
      (e = .frame ∧ e' = .frame) ∨
      ∃ b v v', e = .binding b v ∧ e' = .binding b v' ∧ v.clearHidden = v'.clearHidden)
    Ω.elems Ω'.elems

/-! ### Well-formed hidden lifetimes -/

/-- `hidden_wf(𝒟, Γ, Ω)`: the hidden lifetimes are well formed in `Γ` and `Ω`
    (`doc/Proofs/llbca.typ`, § Lifetime contexts):
    - every ADT value of `Ω` has a declared type, and its hidden list either
      instantiates the existential lifetimes of its constructor, or is empty and the
      value is an unfolded constructor application (`cons`);
    - the lifetimes of the hidden lists are pairwise distinct (within a list and
      between lists), and `hidden(Ω) ⊆ Γ.hidden`;
    - for every named binding `x ↦ w` of `Ω`, in every frame,
      `lifetimes_nl(toBC(w)) ∩ Γ.hidden = ∅`.

    The ADT values of `Ω` are the values read at some path of `Ω`; two lists are
    distinct when they are read at distinct paths. -/
@[typst "phiddenwf" [true, true, true] false]
def HiddenWf (D : BC.DeclCtx) (Γ : LftCtx) (Ω : Env) : Prop :=
  (∀ π T n cons αs? τs vs ηs, EnvRead Ω π (.adt T n cons αs? τs vs ηs) →
    ∃ T_d, D.HasTypeDecl T T_d ∧
      (ηs.length = (T_d.ctorExists n).length ∨ (ηs = [] ∧ cons = true))) ∧
  ((∀ π T n cons αs? τs vs ηs, EnvRead Ω π (.adt T n cons αs? τs vs ηs) → ηs.Nodup) ∧
    (∀ π π' T T' n n' cons cons' αs? αs'? τs τs' vs vs' ηs ηs',
      EnvRead Ω π (.adt T n cons αs? τs vs ηs) →
      EnvRead Ω π' (.adt T' n' cons' αs'? τs' vs' ηs') →
      π ≠ π' → Disjoint ηs.toFinset ηs'.toFinset) ∧
    Ω.hiddenOf ⊆ Γ.hidden) ∧
  (∀ x w, (.named x, w) ∈ Ω.bindings → w.toBC.lifetimes ∩ Γ.hidden = ∅)

/-- `hidden_constraints_valid(Γ, Ω)`: every hidden constraint `λ ≤ η` of `Γ` is
    justified by a shared loan `ρ` of `Ω` with `Γ ⊢ λ ≤ ρ`, below which lies (at
    the projections `P`) an ADT value whose hidden list contains `η`, `λ` being
    below the initial lifetime of every mutable borrow dereferenced by `P` and of
    every reserved loan entered by `P` (`doc/Proofs/llbca.typ`, § Lifetime
    contexts). -/
@[typst "phcvalid" [true, true] false]
def HiddenConstraintsValid (Γ : LftCtx) (Ω : Env) : Prop :=
  ∀ c ∈ Γ.hconstraints,
    ∃ (π_l : Path) (vis : Bool) (ℓ : LoanId) (ρ : Option Lifetime) (v_l : Value)
      (P : PathElems) (v : Value),
      EnvRead Ω π_l (.shrLoan vis ℓ ρ v_l) ∧ BC.LftLe Γ (some c.shorter) ρ ∧
      Read v_l P v ∧
      (∃ T n cons αs? τs vs ηs, v = .adt T n cons αs? τs vs ηs ∧ c.longer ∈ ηs) ∧
      (∀ P₁ P₂ ℓ' α₀ α τ_p_0 τ_p v_c, P = P₁ ++ PathElem.deref :: P₂ →
        Read v_l P₁ (.mutBorrow ℓ' α₀ α τ_p_0 τ_p v_c) →
        BC.LftLe Γ (some c.shorter) (some α₀)) ∧
      (∀ P₁ P₂ res ℓ' α₀ α τ_p v_c vis' β₀ β τ_f τs, P = P₁ ++ PathElem.loan :: P₂ →
        Read v_l P₁ (.resLoan res ℓ' α₀ α τ_p v_c vis' β₀ β τ_f τs) →
        BC.LftLe Γ (some c.shorter) (some α₀))

end BorrowCheck.LLBCA

end
