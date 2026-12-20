module

public import BorrowCheck.LLBCA.Env
public import BorrowCheck.BC.Proofs.FullLifetimes
public import BorrowCheck.BC.Substitution
public import BorrowCheck.LLBCA.Proofs.RenSubst

@[expose] public section

/-!
# Lifetimes of LLBCα values including layout annotations (proof-only)

The LLBCα counterpart of `BC.Ty.fullLifetimes`: every lifetime occurring in an
LLBCα value, including the ones of its layout annotations and of every embedded BC
type (with `BC.Ty.fullLifetimes`). See `BC.Proofs.FullLifetimes`.
-/

namespace BorrowCheck.LLBCA

/-- Every lifetime of a folded header, `θ₀` included (with its layout annotations).
    Proof-only. -/
def headerAllLifetimes : Option AdtHeader → Finset Lifetime
  | none => ∅
  | some (αs, θ₀) => (αs.flatMap Option.toList).toFinset ∪ θ₀.fullLifetimes

/-- Every lifetime occurring in an LLBCα value, *including* the lifetimes of its
    layout annotations. Proof-only. -/
def Value.fullLifetimes : Value → Finset Lifetime
  | .lit _ _ => ∅
  | .var _ v => v.fullLifetimes
  | .tuple vs => vs.foldl (fun acc v => acc ∪ v.fullLifetimes) ∅
  | .mutLoan _ _ α₀ α τ_f τs =>
      {α₀, α} ∪ τ_f.fullLifetimes ∪
        τs.foldl (fun acc τ => acc ∪ τ.fullLifetimes) ∅
  | .mutBorrow _ α₀ α τ_p_0 τ_p v =>
      {α₀} ∪ optionalLifetimeSet α ∪ τ_p_0.fullLifetimes ∪ τ_p.fullLifetimes ∪ v.fullLifetimes
  | .deadMutBorrow α τ_p_0 τ_p τ_c_0 τ_c none =>
      optionalLifetimeSet α ∪ τ_p_0.fullLifetimes ∪ τ_p.fullLifetimes ∪
        τ_c_0.fullLifetimes ∪ τ_c.fullLifetimes
  | .deadMutBorrow α τ_p_0 τ_p τ_c_0 τ_c (some v) =>
      optionalLifetimeSet α ∪ τ_p_0.fullLifetimes ∪ τ_p.fullLifetimes ∪
        τ_c_0.fullLifetimes ∪ τ_c.fullLifetimes ∪ v.fullLifetimes
  | .cyclicMutLoan _ _ Α_c α τ_f τs =>
      lftSetLifetimes Α_c ∪ optionalLifetimeSet α ∪ τ_f.fullLifetimes ∪
        τs.foldl (fun acc τ => acc ∪ τ.fullLifetimes) ∅
  | .cyclicMutBorrow _ Α_c β τ_p_0 τ_p τ_c_0 τ_c v =>
      lftSetLifetimes Α_c ∪ optionalLifetimeSet β ∪ τ_p_0.fullLifetimes ∪ τ_p.fullLifetimes ∪
        τ_c_0.fullLifetimes ∪ τ_c.fullLifetimes ∪ v.fullLifetimes
  | .pinnedMutBorrow _ α₀ β τ_p_0 τ_p τ_c v =>
      {α₀} ∪ optionalLifetimeSet β ∪ τ_p_0.fullLifetimes ∪ τ_p.fullLifetimes ∪
        τ_c.fullLifetimes ∪ v.fullLifetimes
  | .virtualMutLoan α₀ α v τ_f τs =>
      {α₀, α} ∪ v.fullLifetimes ∪ τ_f.fullLifetimes ∪
        τs.foldl (fun acc τ => acc ∪ τ.fullLifetimes) ∅
  | .fakeMutLoan α v => optionalLifetimeSet α ∪ v.fullLifetimes
  | .shrLoan _ _ α v => optionalLifetimeSet α ∪ v.fullLifetimes
  | .shrBorrow _ α₀ τ₀ α τ =>
      {α₀} ∪ τ₀.fullLifetimes ∪ optionalLifetimeSet α ∪ τ.fullLifetimes
  | .adt _ _ _ αs? τs vs ηs ζ _ =>
      headerAllLifetimes αs? ∪
        τs.foldl (fun acc τ => acc ∪ τ.fullLifetimes) ∅ ∪
        ηs.toFinset ∪ optionalLifetimeSet ζ ∪
        vs.foldl (fun acc v => acc ∪ v.fullLifetimes) ∅
  | .variants T _ τs vs V =>
      (BC.Ty.variants T τs V).fullLifetimes ∪ vs.foldl (fun acc v => acc ∪ v.fullLifetimes) ∅
  | .deadShrBorrow α τ₀ τ none => optionalLifetimeSet α ∪ τ₀.fullLifetimes ∪ τ.fullLifetimes
  | .deadShrBorrow α τ₀ τ (some v) =>
      optionalLifetimeSet α ∪ τ₀.fullLifetimes ∪ τ.fullLifetimes ∪ v.fullLifetimes
  | .resBorrow _ _ α₀ α τ_p τs β₀ β τ_f_0 τ_f =>
      {α₀, α, β₀} ∪ optionalLifetimeSet β ∪ τ_p.fullLifetimes ∪
        τ_f_0.fullLifetimes ∪ τ_f.fullLifetimes ∪ τs.foldl (fun acc τ => acc ∪ τ.fullLifetimes) ∅
  | .activatedResBorrow α τ_p β τ_f v_b =>
      optionalLifetimeSet α ∪ optionalLifetimeSet β ∪
        τ_p.fullLifetimes ∪ τ_f.fullLifetimes ∪ v_b.fullLifetimes
  | .cyclicResBorrow _ Α_c β₀ β τ_f_0 τ_f τ_p τs =>
      lftSetLifetimes Α_c ∪ {β₀} ∪ optionalLifetimeSet β ∪ τ_f_0.fullLifetimes ∪ τ_f.fullLifetimes ∪ τ_p.fullLifetimes ∪
        τs.foldl (fun acc τ => acc ∪ τ.fullLifetimes) ∅
  | .resLoan _ _ α₀ α τ_p v_c _ β₀ β τ_f τs =>
      {α₀, β₀} ∪ optionalLifetimeSet α ∪ optionalLifetimeSet β ∪ τ_p.fullLifetimes ∪
        v_c.fullLifetimes ∪ τ_f.fullLifetimes ∪
        τs.foldl (fun acc τ => acc ∪ τ.fullLifetimes) ∅
  | .activatedResLoan α τ_p τ_c β τ_f v_l =>
      optionalLifetimeSet α ∪ optionalLifetimeSet β ∪
        τ_p.fullLifetimes ∪ τ_c.fullLifetimes ∪ τ_f.fullLifetimes ∪ v_l.fullLifetimes
  | .cyclicResLoan _ _ Α_c β₀ β τ_f τs v_c =>
      lftSetLifetimes Α_c ∪ {β₀, β} ∪ τ_f.fullLifetimes ∪ v_c.fullLifetimes ∪
        τs.foldl (fun acc τ => acc ∪ τ.fullLifetimes) ∅
  | .box v => v.fullLifetimes
  | .bot none τ => τ.fullLifetimes
  | .bot (some v) τ => τ.fullLifetimes ∪ v.fullLifetimes
  | .fnPtr _ τs τ_fn τ_fn_0 =>
      τs.foldl (fun acc τ => acc ∪ τ.fullLifetimes) ∅ ∪ τ_fn.fullLifetimes ∪
        τ_fn_0.fullLifetimes
  | .ifThenElse _ _ v τ_i_0 τ => v.fullLifetimes ∪ τ_i_0.fullLifetimes ∪ τ.fullLifetimes

/-- Every lifetime occurring in the bound values and upward constraints of an environment,
    including the lifetimes of their layout annotations. Proof-only. -/
def Env.fullLifetimeSet (Ω : Env) : Finset Lifetime :=
  Ω.bindings.foldl (fun acc bv => acc ∪ bv.2.fullLifetimes) ∅ ∪
    Ω.upConstraints.biUnion (fun c => {c.shorter, c.longer})

/-- The off-signature images of the instantiation `σ` of a call avoid the full
    lifetimes of the type arguments `τs` and of the environment `Ω`. This is the
    freshness of `SubstFresh` extended to the layout annotations; the simulation
    chooses `σ` (`Call.exists_freshSubst_full`), so it can make it hold. Proof-only. -/
def SubstFreshFull (σ : BC.RenSubst) (f_d : BC.FunDecl) (τs : List BC.Ty) (Ω : Env) :
    Prop :=
  ∀ β, β ∉ f_d.lifetimes →
    (∀ τ ∈ τs, σ.applyLft β ∉ τ.fullLifetimes) ∧ σ.applyLft β ∉ Ω.fullLifetimeSet

end BorrowCheck.LLBCA
