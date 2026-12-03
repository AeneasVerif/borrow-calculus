module

public import BorrowCheck.BC.Proofs.Rename

@[expose] public section

/-!
# Erasing the layout annotations (proof-only)

`Ty.eraseLayout` erases the layout annotations of a type (the type carried by a
bottom and the type arguments of a constructor application). The predicates
which ignore the layout annotations only depend on the erasure, and a renaming
fixing the lifetimes of a type (`Ty.lifetimes`, which ignores the layout
annotations) fixes its erasure.
-/

namespace BorrowCheck.BC

/-- `τ` with the layout annotations erased: the type carried by a bottom and the
    type arguments of a constructor application. Proof-only. -/
def Ty.eraseLayout : Ty → Ty
  | .lit l => .lit l
  | .var a => .var a
  | .tuple τs => .tuple (τs.map Ty.eraseLayout)
  | .mutBorrow α τ_p τ_c => .mutBorrow α τ_p.eraseLayout τ_c.eraseLayout
  | .shrBorrow α τ => .shrBorrow α τ.eraseLayout
  | .mutLoan α τ => .mutLoan α τ.eraseLayout
  | .shrLoan α τ => .shrLoan α τ.eraseLayout
  | .resBorrow α τ_p β τ_f => .resBorrow α τ_p.eraseLayout β τ_f.eraseLayout
  | .resLoan α τ_p τ_c β τ_f =>
      .resLoan α τ_p.eraseLayout τ_c.eraseLayout β τ_f.eraseLayout
  | .box τ => .box τ.eraseLayout
  | .adt T αs τs => .adt T αs (τs.map Ty.eraseLayout)
  | .cons T n _ υs => .cons T n [] (υs.map Ty.eraseLayout)
  | .bot _ => .bot (.tuple [])
  | .fnPtr n C τs τ => .fnPtr n C (τs.map Ty.eraseLayout) τ.eraseLayout
  | .symbolic s l => .symbolic s l
  | .ifThenElse s τ₀ τ₁ => .ifThenElse s τ₀.eraseLayout τ₁.eraseLayout
  | .variants T _ V => .variants T [] (V.map fun υs? => match _ : υs? with
      | none => none
      | some υs => some (υs.map Ty.eraseLayout))

theorem Ty.eraseLayout_variants (T : String) (τs : List Ty) (V : List (Option (List Ty))) :
    (Ty.variants T τs V).eraseLayout =
      .variants T [] (V.map (Option.map (List.map Ty.eraseLayout))) := by
  simp only [Ty.eraseLayout, Ty.variants.injEq, true_and]
  congr 1
  funext υs?
  cases υs? <;> rfl

/-- Erasing the layout annotations commutes with opening. -/
theorem Ty.eraseLayout_openLft (a : List (Option Lifetime)) (τ : Ty) :
    ∀ k, (τ.open a k).eraseLayout = τ.eraseLayout.open a k := by
  have hlist : ∀ (τs : List Ty), (∀ τ ∈ τs, ∀ k,
      (τ.open a k).eraseLayout = τ.eraseLayout.open a k) →
      ∀ k, (τs.map (Ty.open a k)).map Ty.eraseLayout =
        (τs.map Ty.eraseLayout).map (Ty.open a k) := by
    intro τs ih k
    simp only [List.map_map]
    exact List.map_congr_left fun τ hτ => ih τ hτ k
  induction τ using Ty.induct with
  | lit | var | symbolic => intro k; simp only [Ty.open, Ty.eraseLayout]
  | tuple τs ih => intro k; simp only [Ty.open, Ty.eraseLayout, hlist τs ih k]
  | mutBorrow α p c ihp ihc =>
      intro k; simp only [Ty.open, Ty.eraseLayout, ihp k, ihc k]
  | shrBorrow α τ ih => intro k; simp only [Ty.open, Ty.eraseLayout, ih k]
  | mutLoan α τ ih => intro k; simp only [Ty.open, Ty.eraseLayout, ih k]
  | shrLoan α τ ih => intro k; simp only [Ty.open, Ty.eraseLayout, ih k]
  | resLoan α p c β f ihp ihc ihf =>
      intro k; simp only [Ty.open, Ty.eraseLayout, ihp k, ihc k, ihf k]
  | resBorrow α p β f ihp ihf =>
      intro k; simp only [Ty.open, Ty.eraseLayout, ihp k, ihf k]
  | box τ ih => intro k; simp only [Ty.open, Ty.eraseLayout, ih k]
  | bot τ _ => intro k; simp only [Ty.open, Ty.eraseLayout, List.map_nil]
  | adt T αs τs ih => intro k; simp only [Ty.open, Ty.eraseLayout, hlist τs ih k]
  | cons T n τs υs _ ihυ =>
      intro k; simp only [Ty.open, Ty.eraseLayout, hlist υs ihυ k, List.map_nil]
  | fnPtr n C τs τ ihs ih =>
      intro k; simp only [Ty.open, Ty.eraseLayout, hlist τs ihs (k + 1), ih (k + 1)]
  | ifThenElse s τ₀ τ₁ ih₀ ih₁ =>
      intro k; simp only [Ty.open, Ty.eraseLayout, ih₀ k, ih₁ k]
  | variants T τs V _ ihV =>
      intro k
      simp only [Ty.open_variants, Ty.eraseLayout_variants, List.map_nil]
      rw [Variants.map_optMap_comm fun υs hυs => hlist υs (ihV υs hυs) k]

/-- Erasing the layout annotations commutes with closing. -/
theorem Ty.eraseLayout_closeLft (βs : List Lifetime) (τ : Ty) :
    ∀ k, (τ.close βs k).eraseLayout = τ.eraseLayout.close βs k := by
  have hlist : ∀ (τs : List Ty), (∀ τ ∈ τs, ∀ k,
      (τ.close βs k).eraseLayout = τ.eraseLayout.close βs k) →
      ∀ k, (τs.map (Ty.close βs k)).map Ty.eraseLayout =
        (τs.map Ty.eraseLayout).map (Ty.close βs k) := by
    intro τs ih k
    simp only [List.map_map]
    exact List.map_congr_left fun τ hτ => ih τ hτ k
  induction τ using Ty.induct with
  | lit | var | symbolic => intro k; simp only [Ty.close, Ty.eraseLayout]
  | tuple τs ih => intro k; simp only [Ty.close, Ty.eraseLayout, hlist τs ih k]
  | mutBorrow α p c ihp ihc =>
      intro k; simp only [Ty.close, Ty.eraseLayout, ihp k, ihc k]
  | shrBorrow α τ ih => intro k; simp only [Ty.close, Ty.eraseLayout, ih k]
  | mutLoan α τ ih => intro k; simp only [Ty.close, Ty.eraseLayout, ih k]
  | shrLoan α τ ih => intro k; simp only [Ty.close, Ty.eraseLayout, ih k]
  | resLoan α p c β f ihp ihc ihf =>
      intro k; simp only [Ty.close, Ty.eraseLayout, ihp k, ihc k, ihf k]
  | resBorrow α p β f ihp ihf =>
      intro k; simp only [Ty.close, Ty.eraseLayout, ihp k, ihf k]
  | box τ ih => intro k; simp only [Ty.close, Ty.eraseLayout, ih k]
  | bot τ _ => intro k; simp only [Ty.close, Ty.eraseLayout, List.map_nil]
  | adt T αs τs ih => intro k; simp only [Ty.close, Ty.eraseLayout, hlist τs ih k]
  | cons T n τs υs _ ihυ =>
      intro k; simp only [Ty.close, Ty.eraseLayout, hlist υs ihυ k, List.map_nil]
  | fnPtr n C τs τ ihs ih =>
      intro k; simp only [Ty.close, Ty.eraseLayout, hlist τs ihs (k + 1), ih (k + 1)]
  | ifThenElse s τ₀ τ₁ ih₀ ih₁ =>
      intro k; simp only [Ty.close, Ty.eraseLayout, ih₀ k, ih₁ k]
  | variants T τs V _ ihV =>
      intro k
      simp only [Ty.close_variants, Ty.eraseLayout_variants, List.map_nil]
      rw [Variants.map_optMap_comm fun υs hυs => hlist υs (ihV υs hυs) k]

/-- The lifetimes of the erased value are lifetimes of the value. -/
theorem Ty.lifetimes_eraseLayout (τ : Ty) :
    ∀ x ∈ τ.eraseLayout.lifetimes, x ∈ τ.lifetimes := by
  have hlist : ∀ (τs : List Ty), (∀ τ ∈ τs, ∀ x ∈ τ.eraseLayout.lifetimes,
      x ∈ τ.lifetimes) → ∀ x ∈ (τs.map Ty.eraseLayout).foldl
        (fun acc τ => acc ∪ τ.lifetimes) ∅,
        x ∈ τs.foldl (fun acc τ => acc ∪ τ.lifetimes) ∅ := by
    intro τs ih x hx
    obtain ⟨τ, hτ, hxτ⟩ := (Tys.mem_foldl_lifetimes_iff.mp hx).resolve_left
      (Finset.notMem_empty x)
    obtain ⟨τ₀, hτ₀, rfl⟩ := List.mem_map.mp hτ
    exact Tys.mem_foldl_lifetimes hτ₀ (ih τ₀ hτ₀ x hxτ)
  induction τ using Ty.induct with
  | lit | var | symbolic => intro x hx; simp [Ty.eraseLayout, Ty.lifetimes] at hx
  | tuple τs ih =>
      intro x hx; simp only [Ty.eraseLayout, Ty.lifetimes] at hx ⊢
      exact hlist τs ih x hx
  | mutBorrow α p c ihp ihc =>
      intro x hx; simp only [Ty.eraseLayout, Ty.lifetimes, Finset.mem_union] at hx ⊢
      rcases hx with (hx | hx) | hx
      · exact Or.inl (Or.inl hx)
      · exact Or.inl (Or.inr (ihp x hx))
      · exact Or.inr (ihc x hx)
  | shrBorrow α τ ih =>
      intro x hx; simp only [Ty.eraseLayout, Ty.lifetimes, Finset.mem_union] at hx ⊢
      exact hx.imp id (ih x)
  | mutLoan α τ ih =>
      intro x hx; simp only [Ty.eraseLayout, Ty.lifetimes, Finset.mem_union] at hx ⊢
      exact hx.imp id (ih x)
  | shrLoan α τ ih =>
      intro x hx; simp only [Ty.eraseLayout, Ty.lifetimes, Finset.mem_union] at hx ⊢
      exact hx.imp id (ih x)
  | resLoan α p c β f ihp ihc ihf =>
      intro x hx; simp only [Ty.eraseLayout, Ty.lifetimes, Finset.mem_union] at hx ⊢
      rcases hx with (((hx | hx) | hx) | hx) | hx
      · exact Or.inl (Or.inl (Or.inl (Or.inl hx)))
      · exact Or.inl (Or.inl (Or.inl (Or.inr (ihp x hx))))
      · exact Or.inl (Or.inl (Or.inr (ihc x hx)))
      · exact Or.inl (Or.inr hx)
      · exact Or.inr (ihf x hx)
  | resBorrow α p β f ihp ihf =>
      intro x hx; simp only [Ty.eraseLayout, Ty.lifetimes, Finset.mem_union] at hx ⊢
      rcases hx with ((hx | hx) | hx) | hx
      · exact Or.inl (Or.inl (Or.inl hx))
      · exact Or.inl (Or.inl (Or.inr (ihp x hx)))
      · exact Or.inl (Or.inr hx)
      · exact Or.inr (ihf x hx)
  | box τ ih =>
      intro x hx; simp only [Ty.eraseLayout, Ty.lifetimes] at hx ⊢
      exact ih x hx
  | bot τ _ => intro x hx; simp [Ty.eraseLayout, Ty.lifetimes] at hx
  | adt T αs τs ih =>
      intro x hx; simp only [Ty.eraseLayout, Ty.lifetimes, Finset.mem_union] at hx ⊢
      exact hx.imp id (hlist τs ih x)
  | cons T n τs υs _ ihυ =>
      intro x hx
      simp only [Ty.eraseLayout, Ty.lifetimes] at hx ⊢
      exact hlist υs ihυ x hx
  | fnPtr n C τs τ ihs ih =>
      intro x hx; simp only [Ty.eraseLayout, Ty.lifetimes, Finset.mem_union] at hx ⊢
      rcases hx with (hx | hx) | hx
      · exact Or.inl (Or.inl hx)
      · exact Or.inl (Or.inr (hlist τs ihs x hx))
      · exact Or.inr (ih x hx)
  | ifThenElse s τ₀ τ₁ ih₀ ih₁ =>
      intro x hx; simp only [Ty.eraseLayout, Ty.lifetimes, Finset.mem_union] at hx ⊢
      exact hx.imp (ih₀ x) (ih₁ x)
  | variants T τs V _ ihV =>
      intro x hx
      rw [Ty.eraseLayout_variants, Ty.mem_lifetimes_variants] at hx
      obtain ⟨_, hυs', _, hυ', hx⟩ := hx
      obtain ⟨υs, hυs, rfl⟩ := Variants.some_mem_map_optMap.mp hυs'
      obtain ⟨υ, hυ, rfl⟩ := List.mem_map.mp hυ'
      exact Ty.mem_lifetimes_variants.mpr ⟨υs, hυs, υ, hυ, ihV υs hυs υ hυ x hx⟩


/-- Erasing the layout annotations preserves the lifetimes, which ignore them. -/
theorem Ty.lifetimes_eraseLayout_eq (τ : Ty) : τ.eraseLayout.lifetimes = τ.lifetimes := by
  have hlist : ∀ τs : List Ty, (∀ τ ∈ τs, τ.eraseLayout.lifetimes = τ.lifetimes) →
      ∀ acc, (τs.map Ty.eraseLayout).foldl (fun acc τ => acc ∪ τ.lifetimes) acc =
        τs.foldl (fun acc τ => acc ∪ τ.lifetimes) acc := by
    intro τs ih
    induction τs with
    | nil => intro acc; rfl
    | cons τ τs ihs =>
        intro acc
        simp only [List.map_cons, List.foldl_cons, ih τ List.mem_cons_self]
        exact ihs (fun τ' h => ih τ' (List.mem_cons_of_mem _ h)) _
  induction τ using Ty.induct with
  | lit | var | symbolic => simp only [Ty.eraseLayout, Ty.lifetimes]
  | bot => simp only [Ty.eraseLayout, Ty.lifetimes]
  | tuple τs ih => simp only [Ty.eraseLayout, Ty.lifetimes, hlist τs ih]
  | mutBorrow α p c ihp ihc => simp only [Ty.eraseLayout, Ty.lifetimes, ihp, ihc]
  | shrBorrow α τ ih => simp only [Ty.eraseLayout, Ty.lifetimes, ih]
  | mutLoan α τ ih => simp only [Ty.eraseLayout, Ty.lifetimes, ih]
  | shrLoan α τ ih => simp only [Ty.eraseLayout, Ty.lifetimes, ih]
  | resLoan α p c β f ihp ihc ihf =>
      simp only [Ty.eraseLayout, Ty.lifetimes, ihp, ihc, ihf]
  | resBorrow α p β f ihp ihf => simp only [Ty.eraseLayout, Ty.lifetimes, ihp, ihf]
  | box τ ih => simp only [Ty.eraseLayout, Ty.lifetimes, ih]
  | adt T αs τs ih => simp only [Ty.eraseLayout, Ty.lifetimes, hlist τs ih]
  | cons T n τs υs _ ihυ => simp only [Ty.eraseLayout, Ty.lifetimes, hlist υs ihυ]
  | fnPtr n C τs τ ihs ih => simp only [Ty.eraseLayout, Ty.lifetimes, hlist τs ihs, ih]
  | ifThenElse s τ₀ τ₁ ih₀ ih₁ => simp only [Ty.eraseLayout, Ty.lifetimes, ih₀, ih₁]
  | variants T τs V _ ihV =>
      rw [Ty.eraseLayout_variants, Ty.lifetimes_variants, Ty.lifetimes_variants,
        Variants.unionMap_map_optMap]
      exact Variants.unionMap_congr fun υs hυs => hlist υs (ihV υs hυs) ∅

/-- Two values with the same erasure have the same lifetimes. -/
theorem Ty.lifetimes_eq_of_eraseLayout_eq {v w : Ty}
    (h : w.eraseLayout = v.eraseLayout) : w.lifetimes = v.lifetimes := by
  rw [← Ty.lifetimes_eraseLayout_eq w, h, Ty.lifetimes_eraseLayout_eq]

/-- Erasing the layout annotations commutes with renaming the free lifetimes. -/
theorem Ty.eraseLayout_substLifetimes (ρ : Lifetime → Lifetime) (τ : Ty) :
    (τ.substLifetimes ρ).eraseLayout = τ.eraseLayout.substLifetimes ρ := by
  have hlist : ∀ τs : List Ty,
      (∀ τ ∈ τs, (τ.substLifetimes ρ).eraseLayout = τ.eraseLayout.substLifetimes ρ) →
      (τs.map (Ty.substLifetimes ρ)).map Ty.eraseLayout =
        (τs.map Ty.eraseLayout).map (Ty.substLifetimes ρ) := by
    intro τs ih
    simp only [List.map_map]
    exact List.map_congr_left fun τ hτ => ih τ hτ
  induction τ using Ty.induct with
  | lit | var | symbolic => simp only [Ty.eraseLayout, Ty.substLifetimes]
  | bot => simp only [Ty.eraseLayout, Ty.substLifetimes, List.map_nil]
  | tuple τs ih => simp only [Ty.eraseLayout, Ty.substLifetimes, hlist τs ih]
  | mutBorrow α p c ihp ihc => simp only [Ty.eraseLayout, Ty.substLifetimes, ihp, ihc]
  | shrBorrow α τ ih => simp only [Ty.eraseLayout, Ty.substLifetimes, ih]
  | mutLoan α τ ih => simp only [Ty.eraseLayout, Ty.substLifetimes, ih]
  | shrLoan α τ ih => simp only [Ty.eraseLayout, Ty.substLifetimes, ih]
  | resLoan α p c β f ihp ihc ihf =>
      simp only [Ty.eraseLayout, Ty.substLifetimes, ihp, ihc, ihf]
  | resBorrow α p β f ihp ihf => simp only [Ty.eraseLayout, Ty.substLifetimes, ihp, ihf]
  | box τ ih => simp only [Ty.eraseLayout, Ty.substLifetimes, ih]
  | adt T αs τs ih => simp only [Ty.eraseLayout, Ty.substLifetimes, hlist τs ih]
  | cons T n τs υs _ ihυ =>
      simp only [Ty.eraseLayout, Ty.substLifetimes, hlist υs ihυ, List.map_nil]
  | fnPtr n C τs τ ihs ih =>
      simp only [Ty.eraseLayout, Ty.substLifetimes, hlist τs ihs, ih]
  | ifThenElse s τ₀ τ₁ ih₀ ih₁ =>
      simp only [Ty.eraseLayout, Ty.substLifetimes, ih₀, ih₁]
  | variants T τs V _ ihV =>
      simp only [Ty.eraseLayout_variants, Ty.substLifetimes_variants, List.map_nil]
      rw [Variants.map_optMap_comm fun υs hυs => hlist υs (ihV υs hυs)]

/-- The erasure carries no lifetime in layout annotations. -/
theorem Ty.fullLifetimes_eraseLayout (τ : Ty) :
    ∀ x ∈ τ.eraseLayout.fullLifetimes, x ∈ τ.lifetimes := by
  have hlist : ∀ τs : List Ty, (∀ τ ∈ τs, ∀ x ∈ τ.eraseLayout.fullLifetimes,
      x ∈ τ.lifetimes) → ∀ x ∈ (τs.map Ty.eraseLayout).foldl
        (fun acc τ => acc ∪ τ.fullLifetimes) ∅,
        x ∈ τs.foldl (fun acc τ => acc ∪ τ.lifetimes) ∅ := by
    intro τs ih x hx
    obtain hx | ⟨τ, hτ, hxτ⟩ := Tys.mem_foldl_union_iff.mp hx
    · simp at hx
    · obtain ⟨τ₀, hτ₀, rfl⟩ := List.mem_map.mp hτ
      exact Tys.mem_foldl_lifetimes hτ₀ (ih τ₀ hτ₀ x hxτ)
  induction τ using Ty.induct with
  | lit | var | symbolic => intro x hx; simp [Ty.eraseLayout, Ty.fullLifetimes] at hx
  | bot =>
      intro x hx
      simp [Ty.eraseLayout, Ty.fullLifetimes] at hx
  | tuple τs ih =>
      intro x hx; simp only [Ty.eraseLayout, Ty.fullLifetimes, Ty.lifetimes] at hx ⊢
      exact hlist τs ih x hx
  | mutBorrow α p c ihp ihc =>
      intro x hx
      simp only [Ty.eraseLayout, Ty.fullLifetimes, Ty.lifetimes,
        Finset.mem_union] at hx ⊢
      rcases hx with (hx | hx) | hx
      · exact Or.inl (Or.inl hx)
      · exact Or.inl (Or.inr (ihp x hx))
      · exact Or.inr (ihc x hx)
  | shrBorrow α τ ih =>
      intro x hx
      simp only [Ty.eraseLayout, Ty.fullLifetimes, Ty.lifetimes,
        Finset.mem_union] at hx ⊢
      exact hx.imp id (ih x)
  | mutLoan α τ ih =>
      intro x hx
      simp only [Ty.eraseLayout, Ty.fullLifetimes, Ty.lifetimes,
        Finset.mem_union] at hx ⊢
      exact hx.imp id (ih x)
  | shrLoan α τ ih =>
      intro x hx
      simp only [Ty.eraseLayout, Ty.fullLifetimes, Ty.lifetimes,
        Finset.mem_union] at hx ⊢
      exact hx.imp id (ih x)
  | resLoan α p c β f ihp ihc ihf =>
      intro x hx
      simp only [Ty.eraseLayout, Ty.fullLifetimes, Ty.lifetimes,
        Finset.mem_union] at hx ⊢
      rcases hx with (((hx | hx) | hx) | hx) | hx
      · exact Or.inl (Or.inl (Or.inl (Or.inl hx)))
      · exact Or.inl (Or.inl (Or.inl (Or.inr (ihp x hx))))
      · exact Or.inl (Or.inl (Or.inr (ihc x hx)))
      · exact Or.inl (Or.inr hx)
      · exact Or.inr (ihf x hx)
  | resBorrow α p β f ihp ihf =>
      intro x hx
      simp only [Ty.eraseLayout, Ty.fullLifetimes, Ty.lifetimes,
        Finset.mem_union] at hx ⊢
      rcases hx with ((hx | hx) | hx) | hx
      · exact Or.inl (Or.inl (Or.inl hx))
      · exact Or.inl (Or.inl (Or.inr (ihp x hx)))
      · exact Or.inl (Or.inr hx)
      · exact Or.inr (ihf x hx)
  | box τ ih =>
      intro x hx; simp only [Ty.eraseLayout, Ty.fullLifetimes, Ty.lifetimes] at hx ⊢
      exact ih x hx
  | adt T αs τs ih =>
      intro x hx
      simp only [Ty.eraseLayout, Ty.fullLifetimes, Ty.lifetimes,
        Finset.mem_union] at hx ⊢
      exact hx.imp id (hlist τs ih x)
  | cons T n τs υs _ ihυ =>
      intro x hx
      simp only [Ty.eraseLayout, Ty.fullLifetimes, Ty.lifetimes, List.foldl_nil,
        Finset.mem_union] at hx ⊢
      rcases hx with hx | hx
      · simp at hx
      · exact hlist υs ihυ x hx
  | fnPtr n C τs τ ihs ih =>
      intro x hx
      simp only [Ty.eraseLayout, Ty.fullLifetimes, Ty.lifetimes,
        Finset.mem_union] at hx ⊢
      rcases hx with (hx | hx) | hx
      · exact Or.inl (Or.inl hx)
      · exact Or.inl (Or.inr (hlist τs ihs x hx))
      · exact Or.inr (ih x hx)
  | ifThenElse s τ₀ τ₁ ih₀ ih₁ =>
      intro x hx
      simp only [Ty.eraseLayout, Ty.fullLifetimes, Ty.lifetimes,
        Finset.mem_union] at hx ⊢
      exact hx.imp (ih₀ x) (ih₁ x)
  | variants T τs V _ ihV =>
      intro x hx
      rw [Ty.eraseLayout_variants, Ty.mem_fullLifetimes_variants] at hx
      rcases hx with hx | ⟨_, hυs', _, hυ', hx⟩
      · simp at hx
      · obtain ⟨υs, hυs, rfl⟩ := Variants.some_mem_map_optMap.mp hυs'
        obtain ⟨υ, hυ, rfl⟩ := List.mem_map.mp hυ'
        exact Ty.mem_lifetimes_variants.mpr ⟨υs, hυs, υ, hυ, ihV υs hυs υ hυ x hx⟩

/-- A renaming fixing the lifetimes of a value fixes its erasure (the lifetimes
    of its layout annotations may move). -/
theorem Ty.eraseLayout_substLifetimes_eq_self {ρ : Lifetime → Lifetime} {τ : Ty}
    (h : ∀ x ∈ τ.lifetimes, ρ x = x) : (τ.substLifetimes ρ).eraseLayout = τ.eraseLayout := by
  rw [Ty.eraseLayout_substLifetimes]
  exact Ty.substLifetimes_eq_self fun x hx => h x (Ty.fullLifetimes_eraseLayout τ x hx)

/-- Pointwise equality of two lists with the same image. -/
theorem List.apply_getElem_eq_of_map_eq {α β : Type*} {f : α → β} {xs ys : List α}
    (h : xs.map f = ys.map f) (i : Nat) (hi : i < xs.length) (hi' : i < ys.length) :
    f xs[i] = f ys[i] := by
  have := congrArg (fun l => l[i]?) h
  simpa [List.getElem?_map, List.getElem?_eq_getElem hi, List.getElem?_eq_getElem hi'] using this


/-- The opening of the erasure of a value only depends on the erasure. -/
theorem Ty.eraseLayout_openBody_congr {x y : Ty} (βs : List (Option Lifetime))
    (h : x.eraseLayout = y.eraseLayout) :
    (x.open βs).eraseLayout = (y.open βs).eraseLayout := by
  rw [Ty.eraseLayout_openLft, Ty.eraseLayout_openLft, h]

/-! ### Inverting an equality of erasures -/

theorem Ty.eraseLayout_eq_lit {w : Ty} {l : Literal.Ty}
    (h : w.eraseLayout = (Ty.lit l).eraseLayout) : w = .lit l := by
  cases w with
  | lit l' => simpa only [Ty.eraseLayout] using h
  | _ => simp only [Ty.eraseLayout, reduceCtorEq] at h

theorem Ty.eraseLayout_eq_var {w : Ty} {a : String}
    (h : w.eraseLayout = (Ty.var a).eraseLayout) : w = .var a := by
  cases w with
  | var a' => simpa only [Ty.eraseLayout] using h
  | _ => simp only [Ty.eraseLayout, reduceCtorEq] at h

theorem Ty.eraseLayout_eq_symbolic {w : Ty} {s : SymbolicId} {l : Literal.Ty}
    (h : w.eraseLayout = (Ty.symbolic s l).eraseLayout) : w = .symbolic s l := by
  cases w with
  | symbolic s' l' => simpa only [Ty.eraseLayout] using h
  | _ => simp only [Ty.eraseLayout, reduceCtorEq] at h

theorem Ty.eraseLayout_eq_tuple {w : Ty} {τs : List Ty}
    (h : w.eraseLayout = (Ty.tuple τs).eraseLayout) :
    ∃ ws, w = .tuple ws ∧ ws.map Ty.eraseLayout = τs.map Ty.eraseLayout := by
  cases w with
  | tuple ws => exact ⟨ws, rfl, by simpa only [Ty.eraseLayout, Ty.tuple.injEq] using h⟩
  | _ => simp only [Ty.eraseLayout, reduceCtorEq] at h

theorem Ty.eraseLayout_eq_mutBorrow {w : Ty} {α : Option LftVar} {p c : Ty}
    (h : w.eraseLayout = (Ty.mutBorrow α p c).eraseLayout) :
    ∃ p' c', w = .mutBorrow α p' c' ∧ p'.eraseLayout = p.eraseLayout ∧
      c'.eraseLayout = c.eraseLayout := by
  cases w with
  | mutBorrow α' p' c' =>
      simp only [Ty.eraseLayout, Ty.mutBorrow.injEq] at h
      obtain ⟨rfl, hp, hc⟩ := h
      exact ⟨p', c', rfl, hp, hc⟩
  | _ => simp only [Ty.eraseLayout, reduceCtorEq] at h

theorem Ty.eraseLayout_eq_shrBorrow {w : Ty} {α : Option LftVar} {τ : Ty}
    (h : w.eraseLayout = (Ty.shrBorrow α τ).eraseLayout) :
    ∃ τ', w = .shrBorrow α τ' ∧ τ'.eraseLayout = τ.eraseLayout := by
  cases w with
  | shrBorrow α' τ' =>
      simp only [Ty.eraseLayout, Ty.shrBorrow.injEq] at h
      obtain ⟨rfl, hτ⟩ := h
      exact ⟨τ', rfl, hτ⟩
  | _ => simp only [Ty.eraseLayout, reduceCtorEq] at h

theorem Ty.eraseLayout_eq_mutLoan {w : Ty} {α : Option LftVar} {τ : Ty}
    (h : w.eraseLayout = (Ty.mutLoan α τ).eraseLayout) :
    ∃ τ', w = .mutLoan α τ' ∧ τ'.eraseLayout = τ.eraseLayout := by
  cases w with
  | mutLoan α' τ' =>
      simp only [Ty.eraseLayout, Ty.mutLoan.injEq] at h
      obtain ⟨rfl, hτ⟩ := h
      exact ⟨τ', rfl, hτ⟩
  | _ => simp only [Ty.eraseLayout, reduceCtorEq] at h

theorem Ty.eraseLayout_eq_shrLoan {w : Ty} {α : Option LftVar} {τ : Ty}
    (h : w.eraseLayout = (Ty.shrLoan α τ).eraseLayout) :
    ∃ τ', w = .shrLoan α τ' ∧ τ'.eraseLayout = τ.eraseLayout := by
  cases w with
  | shrLoan α' τ' =>
      simp only [Ty.eraseLayout, Ty.shrLoan.injEq] at h
      obtain ⟨rfl, hτ⟩ := h
      exact ⟨τ', rfl, hτ⟩
  | _ => simp only [Ty.eraseLayout, reduceCtorEq] at h

theorem Ty.eraseLayout_eq_box {w : Ty} {τ : Ty}
    (h : w.eraseLayout = (Ty.box τ).eraseLayout) :
    ∃ τ', w = .box τ' ∧ τ'.eraseLayout = τ.eraseLayout := by
  cases w with
  | box τ' =>
      simp only [Ty.eraseLayout, Ty.box.injEq] at h
      exact ⟨τ', rfl, h⟩
  | _ => simp only [Ty.eraseLayout, reduceCtorEq] at h

theorem Ty.eraseLayout_eq_resBorrow {w : Ty} {α β : Option LftVar} {p f : Ty}
    (h : w.eraseLayout = (Ty.resBorrow α p β f).eraseLayout) :
    ∃ p' f', w = .resBorrow α p' β f' ∧ p'.eraseLayout = p.eraseLayout ∧
      f'.eraseLayout = f.eraseLayout := by
  cases w with
  | resBorrow α' p' β' f' =>
      simp only [Ty.eraseLayout, Ty.resBorrow.injEq] at h
      obtain ⟨rfl, hp, rfl, hf⟩ := h
      exact ⟨p', f', rfl, hp, hf⟩
  | _ => simp only [Ty.eraseLayout, reduceCtorEq] at h

theorem Ty.eraseLayout_eq_resLoan {w : Ty} {α β : Option LftVar} {p c f : Ty}
    (h : w.eraseLayout = (Ty.resLoan α p c β f).eraseLayout) :
    ∃ p' c' f', w = .resLoan α p' c' β f' ∧ p'.eraseLayout = p.eraseLayout ∧
      c'.eraseLayout = c.eraseLayout ∧ f'.eraseLayout = f.eraseLayout := by
  cases w with
  | resLoan α' p' c' β' f' =>
      simp only [Ty.eraseLayout, Ty.resLoan.injEq] at h
      obtain ⟨rfl, hp, hc, rfl, hf⟩ := h
      exact ⟨p', c', f', rfl, hp, hc, hf⟩
  | _ => simp only [Ty.eraseLayout, reduceCtorEq] at h

theorem Ty.eraseLayout_eq_adt {w : Ty} {T : String} {αs : List (Option LftVar)}
    {τs : List Ty} (h : w.eraseLayout = (Ty.adt T αs τs).eraseLayout) :
    ∃ ws, w = .adt T αs ws ∧ ws.map Ty.eraseLayout = τs.map Ty.eraseLayout := by
  cases w with
  | adt T' αs' ws =>
      simp only [Ty.eraseLayout, Ty.adt.injEq] at h
      obtain ⟨rfl, rfl, hw⟩ := h
      exact ⟨ws, rfl, hw⟩
  | _ => simp only [Ty.eraseLayout, reduceCtorEq] at h

theorem Ty.eraseLayout_eq_cons {w : Ty} {T : String} {n : Nat} {τs υs : List Ty}
    (h : w.eraseLayout = (Ty.cons T n τs υs).eraseLayout) :
    ∃ τs' υs', w = .cons T n τs' υs' ∧
      υs'.map Ty.eraseLayout = υs.map Ty.eraseLayout := by
  cases w with
  | cons T' n' τs' υs' =>
      simp only [Ty.eraseLayout, Ty.cons.injEq] at h
      obtain ⟨rfl, rfl, -, hυ⟩ := h
      exact ⟨τs', υs', rfl, hυ⟩
  | _ => simp only [Ty.eraseLayout, reduceCtorEq] at h

theorem Ty.eraseLayout_eq_bot {w : Ty} {τ : Ty}
    (h : w.eraseLayout = (Ty.bot τ).eraseLayout) : ∃ τ', w = .bot τ' := by
  cases w with
  | bot τ' => exact ⟨τ', rfl⟩
  | _ => simp only [Ty.eraseLayout, reduceCtorEq] at h

theorem Ty.eraseLayout_eq_fnPtr {w : Ty} {n : Nat} {C : List LftVarConstraint}
    {τs : List Ty} {τ : Ty} (h : w.eraseLayout = (Ty.fnPtr n C τs τ).eraseLayout) :
    ∃ τs' τ', w = .fnPtr n C τs' τ' ∧ τs'.map Ty.eraseLayout = τs.map Ty.eraseLayout ∧
      τ'.eraseLayout = τ.eraseLayout := by
  cases w with
  | fnPtr n' C' τs' τ' =>
      simp only [Ty.eraseLayout, Ty.fnPtr.injEq] at h
      obtain ⟨rfl, rfl, hs, hτ⟩ := h
      exact ⟨τs', τ', rfl, hs, hτ⟩
  | _ => simp only [Ty.eraseLayout, reduceCtorEq] at h

theorem Ty.eraseLayout_eq_ifThenElse {w : Ty} {s : SymbolicId} {τ₀ τ₁ : Ty}
    (h : w.eraseLayout = (Ty.ifThenElse s τ₀ τ₁).eraseLayout) :
    ∃ τ₀' τ₁', w = .ifThenElse s τ₀' τ₁' ∧ τ₀'.eraseLayout = τ₀.eraseLayout ∧
      τ₁'.eraseLayout = τ₁.eraseLayout := by
  cases w with
  | ifThenElse s' τ₀' τ₁' =>
      simp only [Ty.eraseLayout, Ty.ifThenElse.injEq] at h
      obtain ⟨rfl, h₀, h₁⟩ := h
      exact ⟨τ₀', τ₁', rfl, h₀, h₁⟩
  | _ => simp only [Ty.eraseLayout, reduceCtorEq] at h

theorem Ty.eraseLayout_eq_variants {w : Ty} {T : String} {τs : List Ty}
    {V : List (Option (List Ty))} (h : w.eraseLayout = (Ty.variants T τs V).eraseLayout) :
    ∃ τs' V', w = .variants T τs' V' ∧
      V'.map (Option.map (List.map Ty.eraseLayout)) =
        V.map (Option.map (List.map Ty.eraseLayout)) := by
  cases w with
  | variants T' τs' V' =>
      simp only [Ty.eraseLayout_variants, Ty.variants.injEq] at h
      obtain ⟨rfl, -, hV⟩ := h
      exact ⟨τs', V', rfl, hV⟩
  | _ => simp only [Ty.eraseLayout, Ty.eraseLayout_variants, reduceCtorEq] at h

/-- Two lists with the same erasures have the same length. -/
theorem List.length_eq_of_map_eraseLayout {xs ys : List Ty}
    (h : xs.map Ty.eraseLayout = ys.map Ty.eraseLayout) : xs.length = ys.length := by
  simpa using congrArg List.length h

end BorrowCheck.BC
