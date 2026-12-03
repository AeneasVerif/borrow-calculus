module

public import BorrowCheck.BC.Env
public import BorrowCheck.BC.Proofs.Binders

@[expose] public section

/-!
# Lifetimes including layout annotations (proof-only)

`Ty.lifetimes` (the reference's `lifetimes(τ)`) ignores layout annotations:
bottom annotations and the type arguments of unfolded constructors. The
syntactic operations on types (renamings, declaration instantiation, opening and
closing binders), however, rewrite the lifetimes inside annotations too. The
lemmas stating that such an operation is the identity, or only depends on the
lifetimes of `τ`, therefore need a support set which also covers the
annotations: `Ty.fullLifetimes`. This is a proof-layer helper, it does not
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
lifetimes itself, it takes them fresh for `Ty.fullLifetimes`. The judgements
which ignore the layout annotations altogether (`valid`, `live`,
`no_lifetime_for`, `wf_variance`) are handled through `Ty.eraseLayout`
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
def Ty.fullLifetimes : Ty → Finset Lifetime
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
  | .variants _ τs V =>
      τs.foldl (fun acc τ => acc ∪ τ.fullLifetimes) ∅ ∪
        V.foldl (fun acc υs? => acc ∪ match _ : υs? with
          | none => ∅
          | some υs => υs.foldl (fun acc υ => acc ∪ υ.fullLifetimes) ∅) ∅

/-- The full lifetimes of a list of types. Proof-only. -/
def Tys.fullLifetimes (τs : List Ty) : Finset Lifetime :=
  τs.foldl (fun acc τ => acc ∪ τ.fullLifetimes) ∅

/-- Membership in a `foldl`-shaped union. -/
theorem Tys.mem_foldl_union_iff {f : Ty → Finset Lifetime} {α : Lifetime}
    {τs : List Ty} {acc : Finset Lifetime} :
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

/-- Membership in a `foldl`-shaped union of `Ty.fullLifetimes`. -/
theorem Tys.mem_foldl_fullLifetimes_iff {α : Lifetime} {τs : List Ty}
    {acc : Finset Lifetime} :
    α ∈ τs.foldl (fun acc τ => acc ∪ τ.fullLifetimes) acc ↔
      α ∈ acc ∨ ∃ τ ∈ τs, α ∈ τ.fullLifetimes :=
  Tys.mem_foldl_union_iff

/-- Every full lifetime of an element of a list is in the `foldl`-shaped union. -/
theorem Tys.mem_foldl_fullLifetimes {α : Lifetime} {τs : List Ty}
    {acc : Finset Lifetime} {τ : Ty} (hmem : τ ∈ τs) (h : α ∈ τ.fullLifetimes) :
    α ∈ τs.foldl (fun acc τ => acc ∪ τ.fullLifetimes) acc :=
  Tys.mem_foldl_union_iff.mpr (Or.inr ⟨τ, hmem, h⟩)

theorem Ty.fullLifetimes_variants (T : String) (τs : List Ty) (V : List (Option (List Ty))) :
    (Ty.variants T τs V).fullLifetimes =
      τs.foldl (fun acc τ => acc ∪ τ.fullLifetimes) ∅ ∪
        Variants.unionMap (fun υs => υs.foldl (fun acc υ => acc ∪ υ.fullLifetimes) ∅) V := by
  simp only [Ty.fullLifetimes, Variants.unionMap]
  congr 2
  funext acc υs?
  cases υs? <;> rfl

theorem Ty.mem_fullLifetimes_variants {T : String} {τs : List Ty}
    {V : List (Option (List Ty))} {α : Lifetime} :
    α ∈ (Ty.variants T τs V).fullLifetimes ↔
      α ∈ τs.foldl (fun acc τ => acc ∪ τ.fullLifetimes) ∅ ∨
        ∃ υs, some υs ∈ V ∧ ∃ υ ∈ υs, α ∈ υ.fullLifetimes := by
  simp only [Ty.fullLifetimes, Finset.mem_union]
  rw [Variants.mem_foldl_union Ty.fullLifetimes _ (fun υs? => by cases υs? <;> rfl)]
  simp

/-- The lifetimes of a type are among its full lifetimes. -/
theorem Ty.lifetimes_subset_fullLifetimes : ∀ τ : Ty, τ.lifetimes ⊆ τ.fullLifetimes := by
  have hlist : ∀ τs : List Ty, (∀ τ ∈ τs, τ.lifetimes ⊆ τ.fullLifetimes) →
      τs.foldl (fun acc (τ : Ty) => acc ∪ τ.lifetimes) ∅ ⊆
        τs.foldl (fun acc (τ : Ty) => acc ∪ τ.fullLifetimes) ∅ := by
    intro τs ih x hx
    obtain hx | ⟨τ, hτ, hx⟩ := Tys.mem_foldl_union_iff.mp hx
    · simp at hx
    · exact Tys.mem_foldl_fullLifetimes hτ (ih τ hτ hx)
  intro τ
  induction τ using Ty.induct with
  | lit | var | symbolic => simp [Ty.lifetimes]
  | bot => simp [Ty.lifetimes]
  | tuple τs ih =>
      simp only [Ty.lifetimes, Ty.fullLifetimes]
      exact hlist τs ih
  | mutBorrow α p c ihp ihc =>
      simp only [Ty.lifetimes, Ty.fullLifetimes]
      exact Finset.union_subset_union (Finset.union_subset_union subset_rfl ihp) ihc
  | shrBorrow α τ ih | mutLoan α τ ih | shrLoan α τ ih =>
      simp only [Ty.lifetimes, Ty.fullLifetimes]
      exact Finset.union_subset_union subset_rfl ih
  | resBorrow α p β f ihp ihf =>
      simp only [Ty.lifetimes, Ty.fullLifetimes]
      exact Finset.union_subset_union
        (Finset.union_subset_union (Finset.union_subset_union subset_rfl ihp) subset_rfl) ihf
  | resLoan α p c β f ihp ihc ihf =>
      simp only [Ty.lifetimes, Ty.fullLifetimes]
      exact Finset.union_subset_union (Finset.union_subset_union
        (Finset.union_subset_union (Finset.union_subset_union subset_rfl ihp) ihc)
        subset_rfl) ihf
  | box τ ih =>
      simp only [Ty.lifetimes, Ty.fullLifetimes]
      exact ih
  | adt T αs τs ih =>
      simp only [Ty.lifetimes, Ty.fullLifetimes]
      exact Finset.union_subset_union subset_rfl (hlist τs ih)
  | cons T n τs υs ihτ ihυ =>
      simp only [Ty.lifetimes, Ty.fullLifetimes]
      exact (hlist υs ihυ).trans Finset.subset_union_right
  | fnPtr n C τs τ ihs ih =>
      simp only [Ty.lifetimes, Ty.fullLifetimes]
      exact Finset.union_subset_union (Finset.union_subset_union subset_rfl (hlist τs ihs)) ih
  | ifThenElse s τ₀ τ₁ ih₀ ih₁ =>
      simp only [Ty.lifetimes, Ty.fullLifetimes]
      exact Finset.union_subset_union ih₀ ih₁
  | variants T τs V _ ihV =>
      intro x hx
      obtain ⟨υs, hυs, υ, hυ, hx⟩ := Ty.mem_lifetimes_variants.mp hx
      exact Ty.mem_fullLifetimes_variants.mpr (Or.inr ⟨υs, hυs, υ, hυ, ihV υs hυs υ hυ hx⟩)

/-- The full lifetimes of the components of a function pointer are full lifetimes
    of the pointer. -/
theorem Ty.fullLifetimes_fnPtr_components {n : Nat} {C : List LftVarConstraint}
    {τs : List Ty} {τ : Ty} :
    (∀ x ∈ LftVarConstraint.lifetimes C, x ∈ (Ty.fnPtr n C τs τ).fullLifetimes) ∧
      (∀ τ' ∈ τs, ∀ x ∈ τ'.fullLifetimes, x ∈ (Ty.fnPtr n C τs τ).fullLifetimes) ∧
      (∀ x ∈ τ.fullLifetimes, x ∈ (Ty.fnPtr n C τs τ).fullLifetimes) := by
  simp only [Ty.fullLifetimes, Finset.mem_union]
  exact ⟨fun x hx => Or.inl (Or.inl hx),
    fun τ' hτ' x hx => Or.inl (Or.inr (Tys.mem_foldl_fullLifetimes hτ' hx)),
    fun x hx => Or.inr hx⟩

/-- `lifetimes` is below `fullLifetimes`, in the unions avoided by fresh choices. -/
theorem Ty.union_lifetimes_subset_fullLifetimes (A : Finset Lifetime) (v w : Ty) :
    A ∪ v.lifetimes ∪ w.lifetimes ⊆ A ∪ v.fullLifetimes ∪ w.fullLifetimes :=
  Finset.union_subset_union
    (Finset.union_subset_union subset_rfl (Ty.lifetimes_subset_fullLifetimes v))
    (Ty.lifetimes_subset_fullLifetimes w)

/-- Avoiding the full lifetimes avoids the lifetimes. -/
theorem Ty.not_mem_union_lifetimes_of_full {x : Lifetime} {A : Finset Lifetime} {v w : Ty}
    (h : x ∉ A ∪ v.fullLifetimes ∪ w.fullLifetimes) : x ∉ A ∪ v.lifetimes ∪ w.lifetimes :=
  fun hm => h (Ty.union_lifetimes_subset_fullLifetimes A v w hm)

/-- `lifetimes(τ⃗)` is below the full lifetimes of `τ⃗`. -/
theorem Tys.lifetimes_subset_fullLifetimes (τs : List Ty) :
    Tys.lifetimes τs ⊆ Tys.fullLifetimes τs := by
  intro x hx
  obtain hx | ⟨τ, hτ, hx⟩ := Tys.mem_foldl_union_iff.mp hx
  · simp at hx
  · exact Tys.mem_foldl_fullLifetimes hτ (Ty.lifetimes_subset_fullLifetimes τ hx)

end BorrowCheck.BC
