module

public import BorrowCheck.BC.Env
public import BorrowCheck.BC.Proofs.Binders

@[expose] public section

/-!
# Lifetimes including layout annotations (proof-only)

`Value.lifetimes` (the reference's `lifetimes(τ)`) ignores layout annotations:
bottom annotations and the type arguments of unfolded constructors. The
syntactic operations on types (renamings, declaration instantiation, opening and
closing binders), however, rewrite the lifetimes inside annotations too. The
lemmas stating that such an operation is the identity, or only depends on the
lifetimes of `τ`, therefore need a support set which also covers the
annotations: `Value.fullLifetimes`. This is a proof-layer helper, it does not
occur in any rule.

## Lifetimes of the layout annotations in the proofs

The rules choose their fresh lifetimes (`Fresh n β⃗ (… ∪ lifetimes(τ))`, `γ ∉ …`)
and state the well-formedness of declarations (`TypeDecl.Consistent`,
`FunDecl.WellFormed`), the freshness of the instantiation of a call
(`SubstFresh`) and the function-pointer clauses of the LLBCα well-formedness
invariant (signature, forget and `γ` clauses) with `lifetimes(τ)`, which does not
cover the layout annotations.
A fresh lifetime may therefore occur in the layout annotations of the type it is
fresh for, and an unbound lifetime may occur in the layout annotations of a
declared type. The proofs handle this as follows. Where a proof chooses fresh
lifetimes itself, it takes them fresh for `Value.fullLifetimes`. The judgements
which ignore the layout annotations altogether (`valid`, `live`,
`no_lifetime_for`, `wf_variance`) are handled through `Value.eraseLayout`
(`BC.Proofs.EraseLayout`). The instantiation `σ` of a
call is chosen by the simulation, which takes it fresh for the layout annotations
too (`LLBCA.SubstFreshFull`, `LLBCA.Call.exists_freshSubst_full`). An instantiated
declared field may carry `∅` in its layout annotations: it is compared through its
layout-equivalent variants (`TypeDecl.fieldTypes_mapOpt_subtype`, in the closed world
of well-formed types) or filled (`BC.Proofs.FillEmpty`). An expansion chosen by
`Expand-FnPtr` may capture lifetimes of the layout annotations, so it only agrees with
the structural expansion up to layout equivalence (`BC.Proofs.ExpandAnnotations`).
-/

namespace BorrowCheck.BC

/-- Every free lifetime occurring in a BC type, *including* the lifetimes of its
    layout annotations (bottom annotations and the type arguments of unfolded
    constructors). Proof-only: see the module documentation. -/
def Value.fullLifetimes : Value → Finset Lifetime
  | .lit _ => ∅
  | .var _ => ∅
  | .tuple τs => τs.foldl (fun acc τ => acc ∪ τ.fullLifetimes) ∅
  | .mutBorrow α τ_p τ_c =>
      LftVar.freeLifetimes α ∪ τ_p.fullLifetimes ∪ τ_c.fullLifetimes
  | .shrBorrow α τ => LftVar.freeLifetimes α ∪ τ.fullLifetimes
  | .mutLoan α τ => LftVar.freeLifetimes α ∪ τ.fullLifetimes
  | .shrLoan α τ => LftVar.freeLifetimes α ∪ τ.fullLifetimes
  | .resBorrow α τ_p β τ_f =>
      LftVar.freeLifetimes α ∪ τ_p.fullLifetimes ∪ LftVar.freeLifetimes β ∪ τ_f.fullLifetimes
  | .resLoan α τ_p τ_c β τ_f =>
      LftVar.freeLifetimes α ∪ τ_p.fullLifetimes ∪ τ_c.fullLifetimes ∪
        LftVar.freeLifetimes β ∪ τ_f.fullLifetimes
  | .box τ => τ.fullLifetimes
  | .adt _ αs τs =>
      (αs.flatMap (fun α => (LftVar.toFree? α).toList)).toFinset ∪
        τs.foldl (fun acc τ => acc ∪ τ.fullLifetimes) ∅
  | .cons _ _ τs υs =>
      τs.foldl (fun acc τ => acc ∪ τ.fullLifetimes) ∅ ∪
        υs.foldl (fun acc υ => acc ∪ υ.fullLifetimes) ∅
  | .bot τ => τ.fullLifetimes
  | .fnPtr _ C τs τ =>
      LftVarConstraint.lifetimes C ∪
        τs.foldl (fun acc τ => acc ∪ τ.fullLifetimes) ∅ ∪ τ.fullLifetimes
  | .symbolic _ _ => ∅
  | .ifThenElse _ τ₀ τ₁ => τ₀.fullLifetimes ∪ τ₁.fullLifetimes

/-- The full lifetimes of a list of types. Proof-only. -/
def Values.fullLifetimes (τs : List Value) : Finset Lifetime :=
  τs.foldl (fun acc τ => acc ∪ τ.fullLifetimes) ∅

/-- Membership in a `foldl`-shaped union. -/
theorem Values.mem_foldl_union_iff {f : Value → Finset Lifetime} {α : Lifetime}
    {τs : List Value} {acc : Finset Lifetime} :
    α ∈ τs.foldl (fun acc τ => acc ∪ f τ) acc ↔ α ∈ acc ∨ ∃ τ ∈ τs, α ∈ f τ := by
  induction τs generalizing acc with
  | nil => simp
  | cons τ τs ih =>
      simp only [List.foldl_cons, ih, Finset.mem_union, List.mem_cons]
      constructor
      · rintro ((h | h) | ⟨v, hv, hα⟩)
        · exact Or.inl h
        · exact Or.inr ⟨τ, Or.inl rfl, h⟩
        · exact Or.inr ⟨v, Or.inr hv, hα⟩
      · rintro (h | ⟨v, hv | hv, hα⟩)
        · exact Or.inl (Or.inl h)
        · subst hv; exact Or.inl (Or.inr hα)
        · exact Or.inr ⟨v, hv, hα⟩

/-- Membership in a `foldl`-shaped union of `Value.fullLifetimes`. -/
theorem Values.mem_foldl_fullLifetimes_iff {α : Lifetime} {τs : List Value}
    {acc : Finset Lifetime} :
    α ∈ τs.foldl (fun acc τ => acc ∪ τ.fullLifetimes) acc ↔
      α ∈ acc ∨ ∃ τ ∈ τs, α ∈ τ.fullLifetimes :=
  Values.mem_foldl_union_iff

/-- Every full lifetime of an element of a list is in the `foldl`-shaped union. -/
theorem Values.mem_foldl_fullLifetimes {α : Lifetime} {τs : List Value}
    {acc : Finset Lifetime} {τ : Value} (hmem : τ ∈ τs) (h : α ∈ τ.fullLifetimes) :
    α ∈ τs.foldl (fun acc τ => acc ∪ τ.fullLifetimes) acc :=
  Values.mem_foldl_union_iff.mpr (Or.inr ⟨τ, hmem, h⟩)

/-- The lifetimes of a type are among its full lifetimes. -/
theorem Value.lifetimes_subset_fullLifetimes : ∀ τ : Value, τ.lifetimes ⊆ τ.fullLifetimes := by
  have hlist : ∀ τs : List Value, (∀ τ ∈ τs, τ.lifetimes ⊆ τ.fullLifetimes) →
      τs.foldl (fun acc (τ : Value) => acc ∪ τ.lifetimes) ∅ ⊆
        τs.foldl (fun acc (τ : Value) => acc ∪ τ.fullLifetimes) ∅ := by
    intro τs ih x hx
    obtain hx | ⟨τ, hτ, hx⟩ := Values.mem_foldl_union_iff.mp hx
    · simp at hx
    · exact Values.mem_foldl_fullLifetimes hτ (ih τ hτ hx)
  intro τ
  induction τ using Value.induct with
  | lit | var | symbolic => simp [Value.lifetimes]
  | bot => simp [Value.lifetimes]
  | tuple τs ih =>
      simp only [Value.lifetimes, Value.fullLifetimes]
      exact hlist τs ih
  | mutBorrow α p c ihp ihc =>
      simp only [Value.lifetimes, Value.fullLifetimes]
      exact Finset.union_subset_union (Finset.union_subset_union subset_rfl ihp) ihc
  | shrBorrow α τ ih | mutLoan α τ ih | shrLoan α τ ih =>
      simp only [Value.lifetimes, Value.fullLifetimes]
      exact Finset.union_subset_union subset_rfl ih
  | resBorrow α p β f ihp ihf =>
      simp only [Value.lifetimes, Value.fullLifetimes]
      exact Finset.union_subset_union
        (Finset.union_subset_union (Finset.union_subset_union subset_rfl ihp) subset_rfl) ihf
  | resLoan α p c β f ihp ihc ihf =>
      simp only [Value.lifetimes, Value.fullLifetimes]
      exact Finset.union_subset_union (Finset.union_subset_union
        (Finset.union_subset_union (Finset.union_subset_union subset_rfl ihp) ihc)
        subset_rfl) ihf
  | box τ ih =>
      simp only [Value.lifetimes, Value.fullLifetimes]
      exact ih
  | adt T αs τs ih =>
      simp only [Value.lifetimes, Value.fullLifetimes]
      exact Finset.union_subset_union subset_rfl (hlist τs ih)
  | cons T n τs υs ihτ ihυ =>
      simp only [Value.lifetimes, Value.fullLifetimes]
      exact (hlist υs ihυ).trans Finset.subset_union_right
  | fnPtr n C τs τ ihs ih =>
      simp only [Value.lifetimes, Value.fullLifetimes]
      exact Finset.union_subset_union (Finset.union_subset_union subset_rfl (hlist τs ihs)) ih
  | ifThenElse s τ₀ τ₁ ih₀ ih₁ =>
      simp only [Value.lifetimes, Value.fullLifetimes]
      exact Finset.union_subset_union ih₀ ih₁

/-- The full lifetimes of the components of a function pointer are full lifetimes
    of the pointer. -/
theorem Value.fullLifetimes_fnPtr_components {n : Nat} {C : List LftVarConstraint}
    {τs : List Value} {τ : Value} :
    (∀ x ∈ LftVarConstraint.lifetimes C, x ∈ (Value.fnPtr n C τs τ).fullLifetimes) ∧
      (∀ τ' ∈ τs, ∀ x ∈ τ'.fullLifetimes, x ∈ (Value.fnPtr n C τs τ).fullLifetimes) ∧
      (∀ x ∈ τ.fullLifetimes, x ∈ (Value.fnPtr n C τs τ).fullLifetimes) := by
  simp only [Value.fullLifetimes, Finset.mem_union]
  exact ⟨fun x hx => Or.inl (Or.inl hx),
    fun τ' hτ' x hx => Or.inl (Or.inr (Values.mem_foldl_fullLifetimes hτ' hx)),
    fun x hx => Or.inr hx⟩

/-- `lifetimes` is below `fullLifetimes`, in the unions avoided by fresh choices. -/
theorem Value.union_lifetimes_subset_fullLifetimes (A : Finset Lifetime) (v w : Value) :
    A ∪ v.lifetimes ∪ w.lifetimes ⊆ A ∪ v.fullLifetimes ∪ w.fullLifetimes :=
  Finset.union_subset_union
    (Finset.union_subset_union subset_rfl (Value.lifetimes_subset_fullLifetimes v))
    (Value.lifetimes_subset_fullLifetimes w)

/-- Avoiding the full lifetimes avoids the lifetimes. -/
theorem Value.not_mem_union_lifetimes_of_full {x : Lifetime} {A : Finset Lifetime} {v w : Value}
    (h : x ∉ A ∪ v.fullLifetimes ∪ w.fullLifetimes) : x ∉ A ∪ v.lifetimes ∪ w.lifetimes :=
  fun hm => h (Value.union_lifetimes_subset_fullLifetimes A v w hm)

/-- `lifetimes(τ⃗)` is below the full lifetimes of `τ⃗`. -/
theorem Values.lifetimes_subset_fullLifetimes (τs : List Value) :
    Values.lifetimes τs ⊆ Values.fullLifetimes τs := by
  intro x hx
  obtain hx | ⟨τ, hτ, hx⟩ := Values.mem_foldl_union_iff.mp hx
  · simp at hx
  · exact Values.mem_foldl_fullLifetimes hτ (Value.lifetimes_subset_fullLifetimes τ hx)

end BorrowCheck.BC
