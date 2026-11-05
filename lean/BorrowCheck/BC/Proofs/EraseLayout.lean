module

public import BorrowCheck.BC.Proofs.Rename

@[expose] public section

/-!
# Erasing the layout annotations (proof-only)

`Value.eraseLayout` erases the layout annotations of a type (the type carried by a
bottom and the type arguments of a constructor application). The predicates
which ignore the layout annotations only depend on the erasure, and a renaming
fixing the lifetimes of a type (`Value.lifetimes`, which ignores the layout
annotations) fixes its erasure.
-/

namespace BorrowCheck.BC

/-- `τ` with the layout annotations erased: the type carried by a bottom and the
    type arguments of a constructor application. Proof-only. -/
def Value.eraseLayout : Value → Value
  | .lit l => .lit l
  | .var a => .var a
  | .tuple τs => .tuple (τs.map Value.eraseLayout)
  | .mutBorrow α τ_p τ_c => .mutBorrow α τ_p.eraseLayout τ_c.eraseLayout
  | .shrBorrow α τ => .shrBorrow α τ.eraseLayout
  | .mutLoan α τ => .mutLoan α τ.eraseLayout
  | .shrLoan α τ => .shrLoan α τ.eraseLayout
  | .resBorrow α τ_p β τ_f => .resBorrow α τ_p.eraseLayout β τ_f.eraseLayout
  | .resLoan α τ_p τ_c β τ_f =>
      .resLoan α τ_p.eraseLayout τ_c.eraseLayout β τ_f.eraseLayout
  | .box τ => .box τ.eraseLayout
  | .adt T αs τs => .adt T αs (τs.map Value.eraseLayout)
  | .cons T n _ υs => .cons T n [] (υs.map Value.eraseLayout)
  | .bot _ => .bot (.tuple [])
  | .fnPtr n C τs τ => .fnPtr n C (τs.map Value.eraseLayout) τ.eraseLayout
  | .symbolic s l => .symbolic s l
  | .ifThenElse s τ₀ τ₁ => .ifThenElse s τ₀.eraseLayout τ₁.eraseLayout

/-- Erasing the layout annotations commutes with opening. -/
theorem Value.eraseLayout_openLft (a : List (Option Lifetime)) (τ : Value) :
    ∀ k, (τ.openLft k a).eraseLayout = τ.eraseLayout.openLft k a := by
  have hlist : ∀ (τs : List Value), (∀ τ ∈ τs, ∀ k,
      (τ.openLft k a).eraseLayout = τ.eraseLayout.openLft k a) →
      ∀ k, (τs.map (Value.openLft k a)).map Value.eraseLayout =
        (τs.map Value.eraseLayout).map (Value.openLft k a) := by
    intro τs ih k
    simp only [List.map_map]
    exact List.map_congr_left fun τ hτ => ih τ hτ k
  induction τ using Value.induct with
  | lit | var | symbolic => intro k; simp only [Value.openLft, Value.eraseLayout]
  | tuple τs ih => intro k; simp only [Value.openLft, Value.eraseLayout, hlist τs ih k]
  | mutBorrow α p c ihp ihc =>
      intro k; simp only [Value.openLft, Value.eraseLayout, ihp k, ihc k]
  | shrBorrow α τ ih => intro k; simp only [Value.openLft, Value.eraseLayout, ih k]
  | mutLoan α τ ih => intro k; simp only [Value.openLft, Value.eraseLayout, ih k]
  | shrLoan α τ ih => intro k; simp only [Value.openLft, Value.eraseLayout, ih k]
  | resLoan α p c β f ihp ihc ihf =>
      intro k; simp only [Value.openLft, Value.eraseLayout, ihp k, ihc k, ihf k]
  | resBorrow α p β f ihp ihf =>
      intro k; simp only [Value.openLft, Value.eraseLayout, ihp k, ihf k]
  | box τ ih => intro k; simp only [Value.openLft, Value.eraseLayout, ih k]
  | bot τ _ => intro k; simp only [Value.openLft, Value.eraseLayout, List.map_nil]
  | adt T αs τs ih => intro k; simp only [Value.openLft, Value.eraseLayout, hlist τs ih k]
  | cons T n τs υs _ ihυ =>
      intro k; simp only [Value.openLft, Value.eraseLayout, hlist υs ihυ k, List.map_nil]
  | fnPtr n C τs τ ihs ih =>
      intro k; simp only [Value.openLft, Value.eraseLayout, hlist τs ihs (k + 1), ih (k + 1)]
  | ifThenElse s τ₀ τ₁ ih₀ ih₁ =>
      intro k; simp only [Value.openLft, Value.eraseLayout, ih₀ k, ih₁ k]

/-- Erasing the layout annotations commutes with closing. -/
theorem Value.eraseLayout_closeLft (βs : List Lifetime) (τ : Value) :
    ∀ k, (τ.closeLft k βs).eraseLayout = τ.eraseLayout.closeLft k βs := by
  have hlist : ∀ (τs : List Value), (∀ τ ∈ τs, ∀ k,
      (τ.closeLft k βs).eraseLayout = τ.eraseLayout.closeLft k βs) →
      ∀ k, (τs.map (Value.closeLft k βs)).map Value.eraseLayout =
        (τs.map Value.eraseLayout).map (Value.closeLft k βs) := by
    intro τs ih k
    simp only [List.map_map]
    exact List.map_congr_left fun τ hτ => ih τ hτ k
  induction τ using Value.induct with
  | lit | var | symbolic => intro k; simp only [Value.closeLft, Value.eraseLayout]
  | tuple τs ih => intro k; simp only [Value.closeLft, Value.eraseLayout, hlist τs ih k]
  | mutBorrow α p c ihp ihc =>
      intro k; simp only [Value.closeLft, Value.eraseLayout, ihp k, ihc k]
  | shrBorrow α τ ih => intro k; simp only [Value.closeLft, Value.eraseLayout, ih k]
  | mutLoan α τ ih => intro k; simp only [Value.closeLft, Value.eraseLayout, ih k]
  | shrLoan α τ ih => intro k; simp only [Value.closeLft, Value.eraseLayout, ih k]
  | resLoan α p c β f ihp ihc ihf =>
      intro k; simp only [Value.closeLft, Value.eraseLayout, ihp k, ihc k, ihf k]
  | resBorrow α p β f ihp ihf =>
      intro k; simp only [Value.closeLft, Value.eraseLayout, ihp k, ihf k]
  | box τ ih => intro k; simp only [Value.closeLft, Value.eraseLayout, ih k]
  | bot τ _ => intro k; simp only [Value.closeLft, Value.eraseLayout, List.map_nil]
  | adt T αs τs ih => intro k; simp only [Value.closeLft, Value.eraseLayout, hlist τs ih k]
  | cons T n τs υs _ ihυ =>
      intro k; simp only [Value.closeLft, Value.eraseLayout, hlist υs ihυ k, List.map_nil]
  | fnPtr n C τs τ ihs ih =>
      intro k; simp only [Value.closeLft, Value.eraseLayout, hlist τs ihs (k + 1), ih (k + 1)]
  | ifThenElse s τ₀ τ₁ ih₀ ih₁ =>
      intro k; simp only [Value.closeLft, Value.eraseLayout, ih₀ k, ih₁ k]

/-- The lifetimes of the erased value are lifetimes of the value. -/
theorem Value.lifetimes_eraseLayout (τ : Value) :
    ∀ x ∈ τ.eraseLayout.lifetimes, x ∈ τ.lifetimes := by
  have hlist : ∀ (τs : List Value), (∀ τ ∈ τs, ∀ x ∈ τ.eraseLayout.lifetimes,
      x ∈ τ.lifetimes) → ∀ x ∈ (τs.map Value.eraseLayout).foldl
        (fun acc τ => acc ∪ τ.lifetimes) ∅,
        x ∈ τs.foldl (fun acc τ => acc ∪ τ.lifetimes) ∅ := by
    intro τs ih x hx
    obtain ⟨τ, hτ, hxτ⟩ := (Values.mem_foldl_lifetimes_iff.mp hx).resolve_left
      (Finset.notMem_empty x)
    obtain ⟨τ₀, hτ₀, rfl⟩ := List.mem_map.mp hτ
    exact Values.mem_foldl_lifetimes hτ₀ (ih τ₀ hτ₀ x hxτ)
  induction τ using Value.induct with
  | lit | var | symbolic => intro x hx; simp [Value.eraseLayout, Value.lifetimes] at hx
  | tuple τs ih =>
      intro x hx; simp only [Value.eraseLayout, Value.lifetimes] at hx ⊢
      exact hlist τs ih x hx
  | mutBorrow α p c ihp ihc =>
      intro x hx; simp only [Value.eraseLayout, Value.lifetimes, Finset.mem_union] at hx ⊢
      rcases hx with (hx | hx) | hx
      · exact Or.inl (Or.inl hx)
      · exact Or.inl (Or.inr (ihp x hx))
      · exact Or.inr (ihc x hx)
  | shrBorrow α τ ih =>
      intro x hx; simp only [Value.eraseLayout, Value.lifetimes, Finset.mem_union] at hx ⊢
      exact hx.imp id (ih x)
  | mutLoan α τ ih =>
      intro x hx; simp only [Value.eraseLayout, Value.lifetimes, Finset.mem_union] at hx ⊢
      exact hx.imp id (ih x)
  | shrLoan α τ ih =>
      intro x hx; simp only [Value.eraseLayout, Value.lifetimes, Finset.mem_union] at hx ⊢
      exact hx.imp id (ih x)
  | resLoan α p c β f ihp ihc ihf =>
      intro x hx; simp only [Value.eraseLayout, Value.lifetimes, Finset.mem_union] at hx ⊢
      rcases hx with (((hx | hx) | hx) | hx) | hx
      · exact Or.inl (Or.inl (Or.inl (Or.inl hx)))
      · exact Or.inl (Or.inl (Or.inl (Or.inr (ihp x hx))))
      · exact Or.inl (Or.inl (Or.inr (ihc x hx)))
      · exact Or.inl (Or.inr hx)
      · exact Or.inr (ihf x hx)
  | resBorrow α p β f ihp ihf =>
      intro x hx; simp only [Value.eraseLayout, Value.lifetimes, Finset.mem_union] at hx ⊢
      rcases hx with ((hx | hx) | hx) | hx
      · exact Or.inl (Or.inl (Or.inl hx))
      · exact Or.inl (Or.inl (Or.inr (ihp x hx)))
      · exact Or.inl (Or.inr hx)
      · exact Or.inr (ihf x hx)
  | box τ ih =>
      intro x hx; simp only [Value.eraseLayout, Value.lifetimes] at hx ⊢
      exact ih x hx
  | bot τ _ => intro x hx; simp [Value.eraseLayout, Value.lifetimes] at hx
  | adt T αs τs ih =>
      intro x hx; simp only [Value.eraseLayout, Value.lifetimes, Finset.mem_union] at hx ⊢
      exact hx.imp id (hlist τs ih x)
  | cons T n τs υs _ ihυ =>
      intro x hx
      simp only [Value.eraseLayout, Value.lifetimes] at hx ⊢
      exact hlist υs ihυ x hx
  | fnPtr n C τs τ ihs ih =>
      intro x hx; simp only [Value.eraseLayout, Value.lifetimes, Finset.mem_union] at hx ⊢
      rcases hx with (hx | hx) | hx
      · exact Or.inl (Or.inl hx)
      · exact Or.inl (Or.inr (hlist τs ihs x hx))
      · exact Or.inr (ih x hx)
  | ifThenElse s τ₀ τ₁ ih₀ ih₁ =>
      intro x hx; simp only [Value.eraseLayout, Value.lifetimes, Finset.mem_union] at hx ⊢
      exact hx.imp (ih₀ x) (ih₁ x)


/-- Erasing the layout annotations preserves the lifetimes, which ignore them. -/
theorem Value.lifetimes_eraseLayout_eq (τ : Value) : τ.eraseLayout.lifetimes = τ.lifetimes := by
  have hlist : ∀ τs : List Value, (∀ τ ∈ τs, τ.eraseLayout.lifetimes = τ.lifetimes) →
      ∀ acc, (τs.map Value.eraseLayout).foldl (fun acc τ => acc ∪ τ.lifetimes) acc =
        τs.foldl (fun acc τ => acc ∪ τ.lifetimes) acc := by
    intro τs ih
    induction τs with
    | nil => intro acc; rfl
    | cons τ τs ihs =>
        intro acc
        simp only [List.map_cons, List.foldl_cons, ih τ List.mem_cons_self]
        exact ihs (fun τ' h => ih τ' (List.mem_cons_of_mem _ h)) _
  induction τ using Value.induct with
  | lit | var | symbolic => simp only [Value.eraseLayout, Value.lifetimes]
  | bot => simp only [Value.eraseLayout, Value.lifetimes]
  | tuple τs ih => simp only [Value.eraseLayout, Value.lifetimes, hlist τs ih]
  | mutBorrow α p c ihp ihc => simp only [Value.eraseLayout, Value.lifetimes, ihp, ihc]
  | shrBorrow α τ ih => simp only [Value.eraseLayout, Value.lifetimes, ih]
  | mutLoan α τ ih => simp only [Value.eraseLayout, Value.lifetimes, ih]
  | shrLoan α τ ih => simp only [Value.eraseLayout, Value.lifetimes, ih]
  | resLoan α p c β f ihp ihc ihf =>
      simp only [Value.eraseLayout, Value.lifetimes, ihp, ihc, ihf]
  | resBorrow α p β f ihp ihf => simp only [Value.eraseLayout, Value.lifetimes, ihp, ihf]
  | box τ ih => simp only [Value.eraseLayout, Value.lifetimes, ih]
  | adt T αs τs ih => simp only [Value.eraseLayout, Value.lifetimes, hlist τs ih]
  | cons T n τs υs _ ihυ => simp only [Value.eraseLayout, Value.lifetimes, hlist υs ihυ]
  | fnPtr n C τs τ ihs ih => simp only [Value.eraseLayout, Value.lifetimes, hlist τs ihs, ih]
  | ifThenElse s τ₀ τ₁ ih₀ ih₁ => simp only [Value.eraseLayout, Value.lifetimes, ih₀, ih₁]

/-- Two values with the same erasure have the same lifetimes. -/
theorem Value.lifetimes_eq_of_eraseLayout_eq {v w : Value}
    (h : w.eraseLayout = v.eraseLayout) : w.lifetimes = v.lifetimes := by
  rw [← Value.lifetimes_eraseLayout_eq w, h, Value.lifetimes_eraseLayout_eq]

/-- Erasing the layout annotations commutes with renaming the free lifetimes. -/
theorem Value.eraseLayout_substLifetimes (ρ : Lifetime → Lifetime) (τ : Value) :
    (τ.substLifetimes ρ).eraseLayout = τ.eraseLayout.substLifetimes ρ := by
  have hlist : ∀ τs : List Value,
      (∀ τ ∈ τs, (τ.substLifetimes ρ).eraseLayout = τ.eraseLayout.substLifetimes ρ) →
      (τs.map (Value.substLifetimes ρ)).map Value.eraseLayout =
        (τs.map Value.eraseLayout).map (Value.substLifetimes ρ) := by
    intro τs ih
    simp only [List.map_map]
    exact List.map_congr_left fun τ hτ => ih τ hτ
  induction τ using Value.induct with
  | lit | var | symbolic => simp only [Value.eraseLayout, Value.substLifetimes]
  | bot => simp only [Value.eraseLayout, Value.substLifetimes, List.map_nil]
  | tuple τs ih => simp only [Value.eraseLayout, Value.substLifetimes, hlist τs ih]
  | mutBorrow α p c ihp ihc => simp only [Value.eraseLayout, Value.substLifetimes, ihp, ihc]
  | shrBorrow α τ ih => simp only [Value.eraseLayout, Value.substLifetimes, ih]
  | mutLoan α τ ih => simp only [Value.eraseLayout, Value.substLifetimes, ih]
  | shrLoan α τ ih => simp only [Value.eraseLayout, Value.substLifetimes, ih]
  | resLoan α p c β f ihp ihc ihf =>
      simp only [Value.eraseLayout, Value.substLifetimes, ihp, ihc, ihf]
  | resBorrow α p β f ihp ihf => simp only [Value.eraseLayout, Value.substLifetimes, ihp, ihf]
  | box τ ih => simp only [Value.eraseLayout, Value.substLifetimes, ih]
  | adt T αs τs ih => simp only [Value.eraseLayout, Value.substLifetimes, hlist τs ih]
  | cons T n τs υs _ ihυ =>
      simp only [Value.eraseLayout, Value.substLifetimes, hlist υs ihυ, List.map_nil]
  | fnPtr n C τs τ ihs ih =>
      simp only [Value.eraseLayout, Value.substLifetimes, hlist τs ihs, ih]
  | ifThenElse s τ₀ τ₁ ih₀ ih₁ =>
      simp only [Value.eraseLayout, Value.substLifetimes, ih₀, ih₁]

/-- The erasure carries no lifetime in layout annotations. -/
theorem Value.fullLifetimes_eraseLayout (τ : Value) :
    ∀ x ∈ τ.eraseLayout.fullLifetimes, x ∈ τ.lifetimes := by
  have hlist : ∀ τs : List Value, (∀ τ ∈ τs, ∀ x ∈ τ.eraseLayout.fullLifetimes,
      x ∈ τ.lifetimes) → ∀ x ∈ (τs.map Value.eraseLayout).foldl
        (fun acc τ => acc ∪ τ.fullLifetimes) ∅,
        x ∈ τs.foldl (fun acc τ => acc ∪ τ.lifetimes) ∅ := by
    intro τs ih x hx
    obtain hx | ⟨τ, hτ, hxτ⟩ := Values.mem_foldl_union_iff.mp hx
    · simp at hx
    · obtain ⟨τ₀, hτ₀, rfl⟩ := List.mem_map.mp hτ
      exact Values.mem_foldl_lifetimes hτ₀ (ih τ₀ hτ₀ x hxτ)
  induction τ using Value.induct with
  | lit | var | symbolic => intro x hx; simp [Value.eraseLayout, Value.fullLifetimes] at hx
  | bot =>
      intro x hx
      simp [Value.eraseLayout, Value.fullLifetimes] at hx
  | tuple τs ih =>
      intro x hx; simp only [Value.eraseLayout, Value.fullLifetimes, Value.lifetimes] at hx ⊢
      exact hlist τs ih x hx
  | mutBorrow α p c ihp ihc =>
      intro x hx
      simp only [Value.eraseLayout, Value.fullLifetimes, Value.lifetimes,
        Finset.mem_union] at hx ⊢
      rcases hx with (hx | hx) | hx
      · exact Or.inl (Or.inl hx)
      · exact Or.inl (Or.inr (ihp x hx))
      · exact Or.inr (ihc x hx)
  | shrBorrow α τ ih =>
      intro x hx
      simp only [Value.eraseLayout, Value.fullLifetimes, Value.lifetimes,
        Finset.mem_union] at hx ⊢
      exact hx.imp id (ih x)
  | mutLoan α τ ih =>
      intro x hx
      simp only [Value.eraseLayout, Value.fullLifetimes, Value.lifetimes,
        Finset.mem_union] at hx ⊢
      exact hx.imp id (ih x)
  | shrLoan α τ ih =>
      intro x hx
      simp only [Value.eraseLayout, Value.fullLifetimes, Value.lifetimes,
        Finset.mem_union] at hx ⊢
      exact hx.imp id (ih x)
  | resLoan α p c β f ihp ihc ihf =>
      intro x hx
      simp only [Value.eraseLayout, Value.fullLifetimes, Value.lifetimes,
        Finset.mem_union] at hx ⊢
      rcases hx with (((hx | hx) | hx) | hx) | hx
      · exact Or.inl (Or.inl (Or.inl (Or.inl hx)))
      · exact Or.inl (Or.inl (Or.inl (Or.inr (ihp x hx))))
      · exact Or.inl (Or.inl (Or.inr (ihc x hx)))
      · exact Or.inl (Or.inr hx)
      · exact Or.inr (ihf x hx)
  | resBorrow α p β f ihp ihf =>
      intro x hx
      simp only [Value.eraseLayout, Value.fullLifetimes, Value.lifetimes,
        Finset.mem_union] at hx ⊢
      rcases hx with ((hx | hx) | hx) | hx
      · exact Or.inl (Or.inl (Or.inl hx))
      · exact Or.inl (Or.inl (Or.inr (ihp x hx)))
      · exact Or.inl (Or.inr hx)
      · exact Or.inr (ihf x hx)
  | box τ ih =>
      intro x hx; simp only [Value.eraseLayout, Value.fullLifetimes, Value.lifetimes] at hx ⊢
      exact ih x hx
  | adt T αs τs ih =>
      intro x hx
      simp only [Value.eraseLayout, Value.fullLifetimes, Value.lifetimes,
        Finset.mem_union] at hx ⊢
      exact hx.imp id (hlist τs ih x)
  | cons T n τs υs _ ihυ =>
      intro x hx
      simp only [Value.eraseLayout, Value.fullLifetimes, Value.lifetimes, List.foldl_nil,
        Finset.mem_union] at hx ⊢
      rcases hx with hx | hx
      · simp at hx
      · exact hlist υs ihυ x hx
  | fnPtr n C τs τ ihs ih =>
      intro x hx
      simp only [Value.eraseLayout, Value.fullLifetimes, Value.lifetimes,
        Finset.mem_union] at hx ⊢
      rcases hx with (hx | hx) | hx
      · exact Or.inl (Or.inl hx)
      · exact Or.inl (Or.inr (hlist τs ihs x hx))
      · exact Or.inr (ih x hx)
  | ifThenElse s τ₀ τ₁ ih₀ ih₁ =>
      intro x hx
      simp only [Value.eraseLayout, Value.fullLifetimes, Value.lifetimes,
        Finset.mem_union] at hx ⊢
      exact hx.imp (ih₀ x) (ih₁ x)

/-- A renaming fixing the lifetimes of a value fixes its erasure (the lifetimes
    of its layout annotations may move). -/
theorem Value.eraseLayout_substLifetimes_eq_self {ρ : Lifetime → Lifetime} {τ : Value}
    (h : ∀ x ∈ τ.lifetimes, ρ x = x) : (τ.substLifetimes ρ).eraseLayout = τ.eraseLayout := by
  rw [Value.eraseLayout_substLifetimes]
  exact Value.substLifetimes_eq_self fun x hx => h x (Value.fullLifetimes_eraseLayout τ x hx)

/-- Pointwise equality of two lists with the same image. -/
theorem List.apply_getElem_eq_of_map_eq {α β : Type*} {f : α → β} {xs ys : List α}
    (h : xs.map f = ys.map f) (i : Nat) (hi : i < xs.length) (hi' : i < ys.length) :
    f xs[i] = f ys[i] := by
  have := congrArg (fun l => l[i]?) h
  simpa [List.getElem?_map, List.getElem?_eq_getElem hi, List.getElem?_eq_getElem hi'] using this


/-- The opening of the erasure of a value only depends on the erasure. -/
theorem Value.eraseLayout_openBody_congr {x y : Value} (βs : List (Option Lifetime))
    (h : x.eraseLayout = y.eraseLayout) :
    (x.openBody βs).eraseLayout = (y.openBody βs).eraseLayout := by
  rw [Value.openBody, Value.openBody, Value.eraseLayout_openLft, Value.eraseLayout_openLft, h]

/-! ### Inverting an equality of erasures -/

theorem Value.eraseLayout_eq_lit {w : Value} {l : Literal.Ty}
    (h : w.eraseLayout = (Value.lit l).eraseLayout) : w = .lit l := by
  cases w with
  | lit l' => simpa only [Value.eraseLayout] using h
  | _ => simp only [Value.eraseLayout, reduceCtorEq] at h

theorem Value.eraseLayout_eq_var {w : Value} {a : String}
    (h : w.eraseLayout = (Value.var a).eraseLayout) : w = .var a := by
  cases w with
  | var a' => simpa only [Value.eraseLayout] using h
  | _ => simp only [Value.eraseLayout, reduceCtorEq] at h

theorem Value.eraseLayout_eq_symbolic {w : Value} {s : SymbolId} {l : Literal.Ty}
    (h : w.eraseLayout = (Value.symbolic s l).eraseLayout) : w = .symbolic s l := by
  cases w with
  | symbolic s' l' => simpa only [Value.eraseLayout] using h
  | _ => simp only [Value.eraseLayout, reduceCtorEq] at h

theorem Value.eraseLayout_eq_tuple {w : Value} {τs : List Value}
    (h : w.eraseLayout = (Value.tuple τs).eraseLayout) :
    ∃ ws, w = .tuple ws ∧ ws.map Value.eraseLayout = τs.map Value.eraseLayout := by
  cases w with
  | tuple ws => exact ⟨ws, rfl, by simpa only [Value.eraseLayout, Value.tuple.injEq] using h⟩
  | _ => simp only [Value.eraseLayout, reduceCtorEq] at h

theorem Value.eraseLayout_eq_mutBorrow {w : Value} {α : Option LftVar} {p c : Value}
    (h : w.eraseLayout = (Value.mutBorrow α p c).eraseLayout) :
    ∃ p' c', w = .mutBorrow α p' c' ∧ p'.eraseLayout = p.eraseLayout ∧
      c'.eraseLayout = c.eraseLayout := by
  cases w with
  | mutBorrow α' p' c' =>
      simp only [Value.eraseLayout, Value.mutBorrow.injEq] at h
      obtain ⟨rfl, hp, hc⟩ := h
      exact ⟨p', c', rfl, hp, hc⟩
  | _ => simp only [Value.eraseLayout, reduceCtorEq] at h

theorem Value.eraseLayout_eq_shrBorrow {w : Value} {α : Option LftVar} {τ : Value}
    (h : w.eraseLayout = (Value.shrBorrow α τ).eraseLayout) :
    ∃ τ', w = .shrBorrow α τ' ∧ τ'.eraseLayout = τ.eraseLayout := by
  cases w with
  | shrBorrow α' τ' =>
      simp only [Value.eraseLayout, Value.shrBorrow.injEq] at h
      obtain ⟨rfl, hτ⟩ := h
      exact ⟨τ', rfl, hτ⟩
  | _ => simp only [Value.eraseLayout, reduceCtorEq] at h

theorem Value.eraseLayout_eq_mutLoan {w : Value} {α : Option LftVar} {τ : Value}
    (h : w.eraseLayout = (Value.mutLoan α τ).eraseLayout) :
    ∃ τ', w = .mutLoan α τ' ∧ τ'.eraseLayout = τ.eraseLayout := by
  cases w with
  | mutLoan α' τ' =>
      simp only [Value.eraseLayout, Value.mutLoan.injEq] at h
      obtain ⟨rfl, hτ⟩ := h
      exact ⟨τ', rfl, hτ⟩
  | _ => simp only [Value.eraseLayout, reduceCtorEq] at h

theorem Value.eraseLayout_eq_shrLoan {w : Value} {α : Option LftVar} {τ : Value}
    (h : w.eraseLayout = (Value.shrLoan α τ).eraseLayout) :
    ∃ τ', w = .shrLoan α τ' ∧ τ'.eraseLayout = τ.eraseLayout := by
  cases w with
  | shrLoan α' τ' =>
      simp only [Value.eraseLayout, Value.shrLoan.injEq] at h
      obtain ⟨rfl, hτ⟩ := h
      exact ⟨τ', rfl, hτ⟩
  | _ => simp only [Value.eraseLayout, reduceCtorEq] at h

theorem Value.eraseLayout_eq_box {w : Value} {τ : Value}
    (h : w.eraseLayout = (Value.box τ).eraseLayout) :
    ∃ τ', w = .box τ' ∧ τ'.eraseLayout = τ.eraseLayout := by
  cases w with
  | box τ' =>
      simp only [Value.eraseLayout, Value.box.injEq] at h
      exact ⟨τ', rfl, h⟩
  | _ => simp only [Value.eraseLayout, reduceCtorEq] at h

theorem Value.eraseLayout_eq_resBorrow {w : Value} {α β : Option LftVar} {p f : Value}
    (h : w.eraseLayout = (Value.resBorrow α p β f).eraseLayout) :
    ∃ p' f', w = .resBorrow α p' β f' ∧ p'.eraseLayout = p.eraseLayout ∧
      f'.eraseLayout = f.eraseLayout := by
  cases w with
  | resBorrow α' p' β' f' =>
      simp only [Value.eraseLayout, Value.resBorrow.injEq] at h
      obtain ⟨rfl, hp, rfl, hf⟩ := h
      exact ⟨p', f', rfl, hp, hf⟩
  | _ => simp only [Value.eraseLayout, reduceCtorEq] at h

theorem Value.eraseLayout_eq_resLoan {w : Value} {α β : Option LftVar} {p c f : Value}
    (h : w.eraseLayout = (Value.resLoan α p c β f).eraseLayout) :
    ∃ p' c' f', w = .resLoan α p' c' β f' ∧ p'.eraseLayout = p.eraseLayout ∧
      c'.eraseLayout = c.eraseLayout ∧ f'.eraseLayout = f.eraseLayout := by
  cases w with
  | resLoan α' p' c' β' f' =>
      simp only [Value.eraseLayout, Value.resLoan.injEq] at h
      obtain ⟨rfl, hp, hc, rfl, hf⟩ := h
      exact ⟨p', c', f', rfl, hp, hc, hf⟩
  | _ => simp only [Value.eraseLayout, reduceCtorEq] at h

theorem Value.eraseLayout_eq_adt {w : Value} {T : String} {αs : List (Option LftVar)}
    {τs : List Value} (h : w.eraseLayout = (Value.adt T αs τs).eraseLayout) :
    ∃ ws, w = .adt T αs ws ∧ ws.map Value.eraseLayout = τs.map Value.eraseLayout := by
  cases w with
  | adt T' αs' ws =>
      simp only [Value.eraseLayout, Value.adt.injEq] at h
      obtain ⟨rfl, rfl, hw⟩ := h
      exact ⟨ws, rfl, hw⟩
  | _ => simp only [Value.eraseLayout, reduceCtorEq] at h

theorem Value.eraseLayout_eq_cons {w : Value} {T : String} {n : Nat} {τs υs : List Value}
    (h : w.eraseLayout = (Value.cons T n τs υs).eraseLayout) :
    ∃ τs' υs', w = .cons T n τs' υs' ∧
      υs'.map Value.eraseLayout = υs.map Value.eraseLayout := by
  cases w with
  | cons T' n' τs' υs' =>
      simp only [Value.eraseLayout, Value.cons.injEq] at h
      obtain ⟨rfl, rfl, -, hυ⟩ := h
      exact ⟨τs', υs', rfl, hυ⟩
  | _ => simp only [Value.eraseLayout, reduceCtorEq] at h

theorem Value.eraseLayout_eq_bot {w : Value} {τ : Value}
    (h : w.eraseLayout = (Value.bot τ).eraseLayout) : ∃ τ', w = .bot τ' := by
  cases w with
  | bot τ' => exact ⟨τ', rfl⟩
  | _ => simp only [Value.eraseLayout, reduceCtorEq] at h

theorem Value.eraseLayout_eq_fnPtr {w : Value} {n : Nat} {C : List LftVarConstraint}
    {τs : List Value} {τ : Value} (h : w.eraseLayout = (Value.fnPtr n C τs τ).eraseLayout) :
    ∃ τs' τ', w = .fnPtr n C τs' τ' ∧ τs'.map Value.eraseLayout = τs.map Value.eraseLayout ∧
      τ'.eraseLayout = τ.eraseLayout := by
  cases w with
  | fnPtr n' C' τs' τ' =>
      simp only [Value.eraseLayout, Value.fnPtr.injEq] at h
      obtain ⟨rfl, rfl, hs, hτ⟩ := h
      exact ⟨τs', τ', rfl, hs, hτ⟩
  | _ => simp only [Value.eraseLayout, reduceCtorEq] at h

theorem Value.eraseLayout_eq_ifThenElse {w : Value} {s : SymbolId} {τ₀ τ₁ : Value}
    (h : w.eraseLayout = (Value.ifThenElse s τ₀ τ₁).eraseLayout) :
    ∃ τ₀' τ₁', w = .ifThenElse s τ₀' τ₁' ∧ τ₀'.eraseLayout = τ₀.eraseLayout ∧
      τ₁'.eraseLayout = τ₁.eraseLayout := by
  cases w with
  | ifThenElse s' τ₀' τ₁' =>
      simp only [Value.eraseLayout, Value.ifThenElse.injEq] at h
      obtain ⟨rfl, h₀, h₁⟩ := h
      exact ⟨τ₀', τ₁', rfl, h₀, h₁⟩
  | _ => simp only [Value.eraseLayout, reduceCtorEq] at h

/-- Two lists with the same erasures have the same length. -/
theorem List.length_eq_of_map_eraseLayout {xs ys : List Value}
    (h : xs.map Value.eraseLayout = ys.map Value.eraseLayout) : xs.length = ys.length := by
  simpa using congrArg List.length h

end BorrowCheck.BC
