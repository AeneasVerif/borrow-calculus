/-
  BorrowCheck.BC.Proofs.LayoutAvoid — moving lifetimes out of layout annotations

  A lifetime of `Z` that does not occur in `lifetimes_nl(τ)` can only occur in the
  layout annotations of `τ` (bottom annotations and the type arguments of constructor
  applications). Sending the lifetimes of `Z` to `∅` gives a layout-equivalent type
  `τ̂` avoiding `Z` everywhere (`Value.exists_layoutAvoid`). Subtyping, shared subtyping
  and forgettability then weaken along `Ctx.LeExcept Z` for types avoiding `Z` only in
  `lifetimes_nl` (`subtypeBlock_leExcept_layout`): go to the layout-equivalent types
  by Subtype-Trans in both contexts (`Value.LayoutEquivalent.subtypeRecCS`, valid in any
  context), and apply `subtypeBlock_leExcept` between them, as `Subtype.keep` does.
-/
module

public import BorrowCheck.BC.Proofs.FnPtrInst
public import BorrowCheck.BC.Proofs.HR.LayoutRename
public import BorrowCheck.BC.Proofs.WeakenExcept

@[expose] public section

namespace BorrowCheck.BC

/-- A lifetime map which never reaches `x` removes `x` from a type, layout annotations
    included. -/
theorem Value.not_mem_allLifetimes_mapOpt_of_ne {g : Option Lifetime → Option Lifetime}
    {x : Lifetime} (hg : ∀ o, g o ≠ some x) (τ : Value) :
    x ∉ (τ.mapOptLifetimes g).allLifetimes := by
  have hv : ∀ a : Option LftVar, x ∉ LftVar.freeLifetimes (LftVar.mapFree g a) := by
    intro a hm
    rcases a with _ | (b | b)
    · simp only [LftVar.mapFree] at hm
      cases hgo : g none with
      | none =>
          rw [hgo] at hm
          simp [LftVar.ofOpt, LftVar.freeLifetimes, LftVar.toFree?] at hm
      | some y =>
          rw [hgo] at hm
          simp [LftVar.ofOpt, LftVar.freeLifetimes, LftVar.toFree?] at hm
          subst hm
          exact hg none hgo
    · simp only [LftVar.mapFree] at hm
      cases hgo : g (some b) with
      | none =>
          rw [hgo] at hm
          simp [LftVar.ofOpt, LftVar.freeLifetimes, LftVar.toFree?] at hm
      | some y =>
          rw [hgo] at hm
          simp [LftVar.ofOpt, LftVar.freeLifetimes, LftVar.toFree?] at hm
          subst hm
          exact hg _ hgo
    · simp [LftVar.mapFree, LftVar.freeLifetimes, LftVar.toFree?] at hm
  have hC : ∀ C : List LftVarConstraint,
      x ∉ LftVarConstraint.lifetimes (LftVarConstraint.mapFree g C) := by
    intro C hm
    obtain ⟨c, hc, hm⟩ := LftVarConstraint.mem_lifetimes_iff.mp hm
    simp only [LftVarConstraint.mapFree, List.mem_map] at hc
    obtain ⟨c₀, -, rfl⟩ := hc
    rcases hm with hm | hm
    · exact hv c₀.shorter hm
    · exact hv c₀.longer hm
  have hlist : ∀ (τs : List Value), (∀ τ ∈ τs, x ∉ (τ.mapOptLifetimes g).allLifetimes) →
      x ∉ (τs.map (Value.mapOptLifetimes g)).foldl
        (fun acc τ => acc ∪ τ.allLifetimes) ∅ := by
    intro τs ih hx
    obtain ⟨τ, hτ, hxτ⟩ := (Values.mem_foldl_allLifetimes_iff.mp hx).resolve_left
      (Finset.notMem_empty x)
    obtain ⟨τ₀, hτ₀, rfl⟩ := List.mem_map.mp hτ
    exact ih τ₀ hτ₀ hxτ
  induction τ using Value.induct with
  | lit | var | symbolic => simp [Value.mapOptLifetimes, Value.allLifetimes]
  | tuple τs ih =>
      simp only [Value.mapOptLifetimes, Value.allLifetimes]
      exact hlist τs ih
  | mutBorrow α p c ihp ihc =>
      simp only [Value.mapOptLifetimes, Value.allLifetimes, Finset.mem_union, not_or]
      exact ⟨⟨hv α, ihp⟩, ihc⟩
  | shrBorrow α τ ih =>
      simp only [Value.mapOptLifetimes, Value.allLifetimes, Finset.mem_union, not_or]
      exact ⟨hv α, ih⟩
  | mutLoan α τ ih =>
      simp only [Value.mapOptLifetimes, Value.allLifetimes, Finset.mem_union, not_or]
      exact ⟨hv α, ih⟩
  | shrLoan α τ ih =>
      simp only [Value.mapOptLifetimes, Value.allLifetimes, Finset.mem_union, not_or]
      exact ⟨hv α, ih⟩
  | resLoan α p c β f ihp ihc ihf =>
      simp only [Value.mapOptLifetimes, Value.allLifetimes, Finset.mem_union, not_or]
      exact ⟨⟨⟨⟨hv α, ihp⟩, ihc⟩, hv β⟩, ihf⟩
  | resBorrow α p β f ihp ihf =>
      simp only [Value.mapOptLifetimes, Value.allLifetimes, Finset.mem_union, not_or]
      exact ⟨⟨⟨hv α, ihp⟩, hv β⟩, ihf⟩
  | box τ ih =>
      simp only [Value.mapOptLifetimes, Value.allLifetimes]
      exact ih
  | bot τ ih =>
      simp only [Value.mapOptLifetimes, Value.allLifetimes]
      exact ih
  | adt T αs τs ih =>
      simp only [Value.mapOptLifetimes, Value.allLifetimes, Finset.mem_union, not_or]
      refine ⟨fun hm => ?_, hlist τs ih⟩
      simp only [List.mem_toFinset, List.mem_flatMap, List.mem_map] at hm
      obtain ⟨_, ⟨a, -, rfl⟩, hm⟩ := hm
      exact hv a (by simpa [LftVar.freeLifetimes] using hm)
  | cons T n τs υs ihτ ihυ =>
      simp only [Value.mapOptLifetimes, Value.allLifetimes, Finset.mem_union, not_or]
      exact ⟨hlist τs ihτ, hlist υs ihυ⟩
  | fnPtr n C τs τ ihs ih =>
      simp only [Value.mapOptLifetimes, Value.allLifetimes, Finset.mem_union, not_or]
      exact ⟨⟨hC C, hlist τs ihs⟩, ih⟩
  | ifThenElse s τ₀ τ₁ ih₀ ih₁ =>
      simp only [Value.mapOptLifetimes, Value.allLifetimes, Finset.mem_union, not_or]
      exact ⟨ih₀, ih₁⟩

/-- Proof-only: the lifetime map sending the lifetimes of `Z` to `∅`. -/
def dropLftsIn (Z : Finset Lifetime) : Option Lifetime → Option Lifetime
  | none => none
  | some a => if a ∈ Z then none else some a

theorem dropLftsIn_ne {Z : Finset Lifetime} {z : Lifetime} (hz : z ∈ Z) (o : Option Lifetime) :
    dropLftsIn Z o ≠ some z := by
  intro h
  rcases o with _ | a
  · cases h
  · simp only [dropLftsIn] at h
    split_ifs at h with ha
    cases h
    exact ha hz

/-- **Layout avoidance**: a type avoiding `Z` in `lifetimes_nl` is layout-equivalent to a
    type avoiding `Z` in all its lifetimes, layout annotations included. -/
theorem Value.exists_layoutAvoid {D : DeclCtx} (hD : D.WellFormed) {Δ : TyVarCtx}
    (Z : Finset Lifetime) {τ : Value} (hw : τ.WellFormedL D Δ) (hc : τ.Closed)
    (hZ : ∀ z ∈ Z, z ∉ τ.lifetimes) :
    ∃ τ', Value.LayoutEquivalent D τ τ' ∧ τ'.WellFormedL D Δ ∧ τ'.Closed ∧
      ∀ z ∈ Z, z ∉ τ'.allLifetimes := by
  refine ⟨τ.mapOptLifetimes (dropLftsIn Z), ?_, ?_, Value.LC_mapOptLifetimes _ τ hc,
    fun z hz => Value.not_mem_allLifetimes_mapOpt_of_ne (dropLftsIn_ne hz) τ⟩
  · refine Value.layoutEquivalent_mapOptLifetimes hD rfl τ hw hc fun x hx => ?_
    have hxZ : x ∉ Z := fun h => hZ x h hx
    simp [dropLftsIn, hxZ]
  · exact (Compat.wellFormedL_iff hD (Value.compat_mapOptLifetimesRec hD (dropLftsIn Z) hw hc
      (Value.LC_mapOptLifetimes _ τ hc))).mp hw

/-- **Weakening except on `Z` for types avoiding `Z` in `lifetimes_nl`.** Subtyping,
    shared subtyping and forgettability are transported along `Ctx.LeExcept Z Γ Γ'` when
    the judged types avoid `Z` outside their layout annotations. -/
theorem subtypeBlock_leExcept_layout {D : DeclCtx} (hD : D.WellFormed) {Δ : TyVarCtx}
    {Z : Finset Lifetime} {Γ Γ' : LftCtx}
    (hle : Ctx.LeExcept Z Γ Γ') (hZ : ∀ z ∈ Z, z ∉ Γ.live) :
    (∀ {v₀ v₁ : Value}, SharedSubtype D Δ Γ v₀ v₁ → v₀.WellFormedL D Δ → v₀.Closed →
      v₁.Closed → (∀ z ∈ Z, z ∉ v₀.lifetimes) → (∀ z ∈ Z, z ∉ v₁.lifetimes) →
      SharedSubtype D Δ Γ' v₀ v₁) ∧
    (∀ {Α : LftSet} {v₀ v₁ : Value}, Subtype D Δ Γ Α v₀ v₁ → v₀.WellFormedL D Δ →
      v₀.Closed → v₁.Closed → (∀ z ∈ Z, z ∉ v₀.lifetimes) → (∀ z ∈ Z, z ∉ v₁.lifetimes) →
      (∀ z ∈ Z, z ∉ Α.lifetimes) → Subtype D Δ Γ' Α v₀ v₁) ∧
    (∀ {Α : LftSet} {inside : Bool} {v : Value}, Forgettable D Δ Γ Α inside v →
      v.WellFormedL D Δ → v.Closed → (∀ z ∈ Z, z ∉ v.lifetimes) →
      (∀ z ∈ Z, z ∉ Α.lifetimes) → Forgettable D Δ Γ' Α inside v) := by
  refine ⟨fun {v₀ v₁} h hw₀ hc₀ hc₁ hz₀ hz₁ => ?_,
    fun {Α v₀ v₁} h hw₀ hc₀ hc₁ hz₀ hz₁ hΑ => ?_, fun {Α inside v} h hw hc hz hΑ => ?_⟩
  · have hw₁ : v₁.WellFormedL D Δ := (h.wellFormedL_iff hD).mp hw₀
    obtain ⟨w₀, he₀, hw₀', hc₀', hz₀'⟩ := Value.exists_layoutAvoid hD Z hw₀ hc₀ hz₀
    obtain ⟨w₁, he₁, hw₁', hc₁', hz₁'⟩ := Value.exists_layoutAvoid hD Z hw₁ hc₁ hz₁
    have hΓ : SharedSubtype D Δ Γ w₀ w₁ :=
      .transRule (he₀.subtypeRecCS hD .shared Δ Γ ∅ hc₀ hc₀' hw₀ hw₀').2
        (.transRule h (he₁.subtypeRecCS hD .shared Δ Γ ∅ hc₁ hc₁' hw₁ hw₁').1)
    have hΓ' := subtypeBlock_leExcept.1 hΓ Γ' Z hle hZ hz₀' hz₁'
    exact .transRule (he₀.subtypeRecCS hD .shared Δ Γ' ∅ hc₀ hc₀' hw₀ hw₀').1
      (.transRule hΓ' (he₁.subtypeRecCS hD .shared Δ Γ' ∅ hc₁ hc₁' hw₁ hw₁').2)
  · have hw₁ : v₁.WellFormedL D Δ := (h.wellFormedL_iff hD).mp hw₀
    obtain ⟨w₀, he₀, hw₀', hc₀', hz₀'⟩ := Value.exists_layoutAvoid hD Z hw₀ hc₀ hz₀
    obtain ⟨w₁, he₁, hw₁', hc₁', hz₁'⟩ := Value.exists_layoutAvoid hD Z hw₁ hc₁ hz₁
    have hΓ : Subtype D Δ Γ Α w₀ w₁ :=
      .transRule (he₀.subtypeRecCS hD .regular Δ Γ Α hc₀ hc₀' hw₀ hw₀').2
        (.transRule h (he₁.subtypeRecCS hD .regular Δ Γ Α hc₁ hc₁' hw₁ hw₁').1)
    have hΓ' := subtypeBlock_leExcept.2.1 hΓ Γ' Z hle hZ hz₀' hz₁' hΑ
    exact .transRule (he₀.subtypeRecCS hD .regular Δ Γ' Α hc₀ hc₀' hw₀ hw₀').1
      (.transRule hΓ' (he₁.subtypeRecCS hD .regular Δ Γ' Α hc₁ hc₁' hw₁ hw₁').2)
  · obtain ⟨w, he, hw', hc', hz'⟩ := Value.exists_layoutAvoid hD Z hw hc hz
    have hΓ : Forgettable D Δ Γ Α inside w :=
      Forgettable.of_subtypeRecCS (he.subtypeRecCS hD .regular Δ Γ Α hc hc' hw hw').2 h
    have hΓ' := subtypeBlock_leExcept.2.2 hΓ Γ' Z hle hZ hz' hΑ
    exact Forgettable.of_subtypeRecCS (he.subtypeRecCS hD .regular Δ Γ' Α hc hc' hw hw').1 hΓ'

end BorrowCheck.BC

end
