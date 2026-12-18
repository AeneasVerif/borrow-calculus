/-
  BorrowCheck.BC.Proofs.FnPtrInst — infrastructure for the function-pointer rules with
  instantiated source binders (`Subtype-FnPtr`, `SharedSubtype-FnPtr`): the lifetimes
  of replaced and opened components, the live lifetimes of the opened premise context
  (`Γ'' = Γ' ∪ {β⃗, open(β⃗, C')}` kills nothing), and the re-choice of the fresh `δ`
  of `Γ''' = Γ''.freshBelow δ` along a collapse morphism. Proof-only.
-/
module

public import BorrowCheck.BC.Proofs.LftMorph
public import BorrowCheck.BC.Proofs.Basic

@[expose] public section

open scoped Classical

namespace BorrowCheck.BC

/-- **The lifetimes of an opened body** are those of the body and the opening
    lifetimes. -/
theorem Ty.mem_lifetimes_openBody {βs : List Lifetime} {τ : Ty} {x : Lifetime}
    (h : x ∈ (τ.open (βs.map some)).lifetimes) : x ∈ τ.lifetimes ∨ x ∈ βs := by
  by_contra hn
  simp only [not_or] at hn
  obtain ⟨ys, hlen, -, hys⟩ := Lifetime.exists_fresh_list
    ((τ.open (βs.map some)).lifetimes ∪ τ.lifetimes ∪ βs.toFinset ∪ {x}) 1
  obtain ⟨y, rfl⟩ : ∃ y, ys = [y] := by
    match ys, hlen with
    | [y], _ => exact ⟨y, rfl⟩
  have hy := hys y (List.mem_singleton_self y)
  simp only [Finset.mem_union, List.mem_toFinset, Finset.mem_singleton, not_or] at hy
  obtain ⟨⟨⟨hyo, hyτ⟩, hyβ⟩, hyx⟩ := hy
  let σ : Lifetime → Lifetime := Equiv.swap x y
  have hfix : ∀ z, z ≠ x → z ≠ y → σ z = z := fun z hzx hzy => Equiv.swap_apply_of_ne_of_ne hzx hzy
  -- `σ` fixes `τ` up to its layout annotations, which `lifetimes` ignores
  have hτ : (τ.substLifetimes σ).eraseLayout = τ.eraseLayout :=
    Ty.eraseLayout_substLifetimes_eq_self fun z hz =>
      hfix z (fun he => hn.1 (he ▸ hz)) (fun he => hyτ (he ▸ hz))
  have hβ : βs.map σ = βs := by
    conv_rhs => rw [← List.map_id βs]
    exact List.map_congr_left fun z hz =>
      hfix z (fun he => hn.2 (he ▸ hz)) (fun he => hyβ (he ▸ hz))
  have heq : ((τ.open (βs.map some)).substLifetimes σ).lifetimes =
      (τ.open (βs.map some)).lifetimes := by
    rw [Ty.substLifetimes_openBody, hβ]
    exact Ty.lifetimes_eq_of_eraseLayout_eq (Ty.eraseLayout_openBody_congr _ hτ)
  have hmem : y ∈ (τ.open (βs.map some)).lifetimes := by
    rw [← heq, Ty.lifetimes_substLifetimes]
    exact Finset.mem_image.mpr ⟨x, h, Equiv.swap_apply_left x y⟩
  exact hyo hmem

/-- **The lifetimes of an opened body** are those of the body and the opening
    lifetimes. -/
theorem Ty.mem_fullLifetimes_openBody {βs : List Lifetime} {τ : Ty} {x : Lifetime}
    (h : x ∈ (τ.open (βs.map some)).fullLifetimes) : x ∈ τ.fullLifetimes ∨ x ∈ βs := by
  by_contra hn
  simp only [not_or] at hn
  obtain ⟨ys, hlen, -, hys⟩ := Lifetime.exists_fresh_list
    ((τ.open (βs.map some)).fullLifetimes ∪ τ.fullLifetimes ∪ βs.toFinset ∪ {x}) 1
  obtain ⟨y, rfl⟩ : ∃ y, ys = [y] := by
    match ys, hlen with
    | [y], _ => exact ⟨y, rfl⟩
  have hy := hys y (List.mem_singleton_self y)
  simp only [Finset.mem_union, List.mem_toFinset, Finset.mem_singleton, not_or] at hy
  obtain ⟨⟨⟨hyo, hyτ⟩, hyβ⟩, hyx⟩ := hy
  let σ : Lifetime → Lifetime := Equiv.swap x y
  have hfix : ∀ z, z ≠ x → z ≠ y → σ z = z := fun z hzx hzy => Equiv.swap_apply_of_ne_of_ne hzx hzy
  have hτ : τ.substLifetimes σ = τ := Ty.substLifetimes_eq_self fun z hz =>
    hfix z (fun he => hn.1 (he ▸ hz)) (fun he => hyτ (he ▸ hz))
  have hβ : βs.map σ = βs := by
    conv_rhs => rw [← List.map_id βs]
    exact List.map_congr_left fun z hz =>
      hfix z (fun he => hn.2 (he ▸ hz)) (fun he => hyβ (he ▸ hz))
  have heq : (τ.open (βs.map some)).substLifetimes σ = τ.open (βs.map some) := by
    rw [Ty.substLifetimes_openBody, hτ, hβ]
  have hmem : y ∈ (τ.open (βs.map some)).fullLifetimes := by
    rw [← heq, Ty.fullLifetimes_substLifetimes]
    exact Finset.mem_image.mpr ⟨x, h, Equiv.swap_apply_left x y⟩
  exact hyo hmem


/-! ### The lifetimes of a type after the replacement of the dead lifetimes -/

/-- A lifetime `x` reached by a lifetime map only from `x` itself does not occur
    after the map when it does not occur before (layout annotations included).
    (BC copy of `LLBCA.not_mem_lifetimes_mapOpt`.) -/
theorem Ty.not_mem_lifetimes_mapOpt {g : Option Lifetime → Option Lifetime}
    {x : Lifetime} (hg : ∀ o, g o = some x → o = some x) (τ : Ty)
    (h : x ∉ τ.lifetimes) : x ∉ (τ.mapOptLifetimes g).lifetimes := by
  have hv : ∀ a : Option LftVar, x ∉ LftVar.freeLifetimes a →
      x ∉ LftVar.freeLifetimes (LftVar.mapFree g a) := by
    intro a ha hm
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
          cases hg none hgo
    · simp only [LftVar.mapFree] at hm
      cases hgo : g (some b) with
      | none =>
          rw [hgo] at hm
          simp [LftVar.ofOpt, LftVar.freeLifetimes, LftVar.toFree?] at hm
      | some y =>
          rw [hgo] at hm
          simp [LftVar.ofOpt, LftVar.freeLifetimes, LftVar.toFree?] at hm
          subst hm
          have := hg _ hgo
          simp only [Option.some.injEq] at this
          subst this
          exact ha (by simp [LftVar.freeLifetimes, LftVar.toFree?])
    · simp [LftVar.mapFree, LftVar.freeLifetimes, LftVar.toFree?] at hm
  have hC : ∀ C : List LftVarConstraint, x ∉ LftVarConstraint.lifetimes C →
      x ∉ LftVarConstraint.lifetimes (LftVarConstraint.mapFree g C) := by
    intro C hC hm
    obtain ⟨c, hc, hm⟩ := LftVarConstraint.mem_lifetimes_iff.mp hm
    simp only [LftVarConstraint.mapFree, List.mem_map] at hc
    obtain ⟨c₀, hc₀, rfl⟩ := hc
    rcases hm with hm | hm
    · exact hv c₀.shorter (fun h' => hC (LftVarConstraint.mem_lifetimes_iff.mpr
        ⟨c₀, hc₀, Or.inl h'⟩)) hm
    · exact hv c₀.longer (fun h' => hC (LftVarConstraint.mem_lifetimes_iff.mpr
        ⟨c₀, hc₀, Or.inr h'⟩)) hm
  have hlist : ∀ (τs : List Ty), (∀ τ ∈ τs, x ∉ τ.lifetimes →
      x ∉ (τ.mapOptLifetimes g).lifetimes) →
      x ∉ τs.foldl (fun acc τ => acc ∪ τ.lifetimes) ∅ →
      x ∉ (τs.map (Ty.mapOptLifetimes g)).foldl
        (fun acc τ => acc ∪ τ.lifetimes) ∅ := by
    intro τs ih h hx
    obtain ⟨τ, hτ, hxτ⟩ := (Tys.mem_foldl_lifetimes_iff.mp hx).resolve_left
      (Finset.notMem_empty x)
    obtain ⟨τ₀, hτ₀, rfl⟩ := List.mem_map.mp hτ
    exact ih τ₀ hτ₀ (fun h' => h (Tys.mem_foldl_lifetimes_iff.mpr
      (Or.inr ⟨τ₀, hτ₀, h'⟩))) hxτ
  induction τ using Ty.induct with
  | lit | var | symbolic => simp [Ty.mapOptLifetimes, Ty.lifetimes]
  | tuple τs ih =>
      simp only [Ty.mapOptLifetimes, Ty.lifetimes] at h ⊢; exact hlist τs ih h
  | mutBorrow α p c ihp ihc =>
      simp only [Ty.mapOptLifetimes, Ty.lifetimes, Finset.mem_union,
        not_or] at h ⊢
      exact ⟨⟨hv α h.1.1, ihp h.1.2⟩, ihc h.2⟩
  | shrBorrow α τ ih =>
      simp only [Ty.mapOptLifetimes, Ty.lifetimes, Finset.mem_union,
        not_or] at h ⊢
      exact ⟨hv α h.1, ih h.2⟩
  | mutLoan α τ ih =>
      simp only [Ty.mapOptLifetimes, Ty.lifetimes, Finset.mem_union,
        not_or] at h ⊢
      exact ⟨hv α h.1, ih h.2⟩
  | shrLoan α τ ih =>
      simp only [Ty.mapOptLifetimes, Ty.lifetimes, Finset.mem_union,
        not_or] at h ⊢
      exact ⟨hv α h.1, ih h.2⟩
  | resLoan α p c β f ihp ihc ihf =>
      simp only [Ty.mapOptLifetimes, Ty.lifetimes, Finset.mem_union,
        not_or] at h ⊢
      exact ⟨⟨⟨⟨hv α h.1.1.1.1, ihp h.1.1.1.2⟩, ihc h.1.1.2⟩, hv β h.1.2⟩, ihf h.2⟩
  | resBorrow α p β f ihp ihf =>
      simp only [Ty.mapOptLifetimes, Ty.lifetimes, Finset.mem_union,
        not_or] at h ⊢
      exact ⟨⟨⟨hv α h.1.1.1, ihp h.1.1.2⟩, hv β h.1.2⟩, ihf h.2⟩
  | box τ ih =>
      simp only [Ty.mapOptLifetimes, Ty.lifetimes] at h ⊢; exact ih h
  | bot τ ih =>
      simp only [Ty.mapOptLifetimes, Ty.lifetimes] at h ⊢; exact Finset.notMem_empty x
  | adt T αs τs ih =>
      simp only [Ty.mapOptLifetimes, Ty.lifetimes, Finset.mem_union,
        not_or] at h ⊢
      refine ⟨fun hm => ?_, hlist τs ih h.2⟩
      simp only [List.mem_toFinset, List.mem_flatMap, List.mem_map] at hm
      obtain ⟨_, ⟨a, ha, rfl⟩, hm⟩ := hm
      refine hv a (fun h' => h.1 ?_) (by simpa [LftVar.freeLifetimes] using hm)
      simp only [List.mem_toFinset, List.mem_flatMap]
      exact ⟨a, ha, by simpa [LftVar.freeLifetimes] using h'⟩
  | cons T n τs υs ihτ ihυ =>
      simp only [Ty.mapOptLifetimes, Ty.lifetimes] at h ⊢
      exact hlist υs ihυ h
  | fnPtr n C τs τ ihs ih =>
      simp only [Ty.mapOptLifetimes, Ty.lifetimes, Finset.mem_union,
        not_or] at h ⊢
      exact ⟨⟨hC C h.1.1, hlist τs ihs h.1.2⟩, ih h.2⟩
  | ifThenElse s τ₀ τ₁ ih₀ ih₁ =>
      simp only [Ty.mapOptLifetimes, Ty.lifetimes, Finset.mem_union,
        not_or] at h ⊢
      exact ⟨ih₀ h.1, ih₁ h.2⟩
  | variants T τs V _ ihV =>
      rw [Ty.mapOptLifetimes_variants, Ty.mem_lifetimes_variants]
      rintro ⟨_, hυs', _, hυ', hx⟩
      obtain ⟨υs, hυs, rfl⟩ := Variants.some_mem_map_optMap.mp hυs'
      obtain ⟨υ, hυ, rfl⟩ := List.mem_map.mp hυ'
      exact ihV υs hυs υ hυ (fun h' => h (Ty.mem_lifetimes_variants.mpr ⟨υs, hυs, υ, hυ, h'⟩)) hx

/-- A lifetime `x` reached by a lifetime map only from `x` itself does not occur
    after the map when it does not occur before (layout annotations included).
    (BC copy of `LLBCA.not_mem_fullLifetimes_mapOpt`.) -/
theorem Ty.not_mem_fullLifetimes_mapOpt {g : Option Lifetime → Option Lifetime}
    {x : Lifetime} (hg : ∀ o, g o = some x → o = some x) (τ : Ty)
    (h : x ∉ τ.fullLifetimes) : x ∉ (τ.mapOptLifetimes g).fullLifetimes := by
  have hv : ∀ a : Option LftVar, x ∉ LftVar.freeLifetimes a →
      x ∉ LftVar.freeLifetimes (LftVar.mapFree g a) := by
    intro a ha hm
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
          cases hg none hgo
    · simp only [LftVar.mapFree] at hm
      cases hgo : g (some b) with
      | none =>
          rw [hgo] at hm
          simp [LftVar.ofOpt, LftVar.freeLifetimes, LftVar.toFree?] at hm
      | some y =>
          rw [hgo] at hm
          simp [LftVar.ofOpt, LftVar.freeLifetimes, LftVar.toFree?] at hm
          subst hm
          have := hg _ hgo
          simp only [Option.some.injEq] at this
          subst this
          exact ha (by simp [LftVar.freeLifetimes, LftVar.toFree?])
    · simp [LftVar.mapFree, LftVar.freeLifetimes, LftVar.toFree?] at hm
  have hC : ∀ C : List LftVarConstraint, x ∉ LftVarConstraint.lifetimes C →
      x ∉ LftVarConstraint.lifetimes (LftVarConstraint.mapFree g C) := by
    intro C hC hm
    obtain ⟨c, hc, hm⟩ := LftVarConstraint.mem_lifetimes_iff.mp hm
    simp only [LftVarConstraint.mapFree, List.mem_map] at hc
    obtain ⟨c₀, hc₀, rfl⟩ := hc
    rcases hm with hm | hm
    · exact hv c₀.shorter (fun h' => hC (LftVarConstraint.mem_lifetimes_iff.mpr
        ⟨c₀, hc₀, Or.inl h'⟩)) hm
    · exact hv c₀.longer (fun h' => hC (LftVarConstraint.mem_lifetimes_iff.mpr
        ⟨c₀, hc₀, Or.inr h'⟩)) hm
  have hlist : ∀ (τs : List Ty), (∀ τ ∈ τs, x ∉ τ.fullLifetimes →
      x ∉ (τ.mapOptLifetimes g).fullLifetimes) →
      x ∉ τs.foldl (fun acc τ => acc ∪ τ.fullLifetimes) ∅ →
      x ∉ (τs.map (Ty.mapOptLifetimes g)).foldl
        (fun acc τ => acc ∪ τ.fullLifetimes) ∅ := by
    intro τs ih h hx
    obtain ⟨τ, hτ, hxτ⟩ := (Tys.mem_foldl_fullLifetimes_iff.mp hx).resolve_left
      (Finset.notMem_empty x)
    obtain ⟨τ₀, hτ₀, rfl⟩ := List.mem_map.mp hτ
    exact ih τ₀ hτ₀ (fun h' => h (Tys.mem_foldl_fullLifetimes_iff.mpr
      (Or.inr ⟨τ₀, hτ₀, h'⟩))) hxτ
  induction τ using Ty.induct with
  | lit | var | symbolic => simp [Ty.mapOptLifetimes, Ty.fullLifetimes]
  | tuple τs ih =>
      simp only [Ty.mapOptLifetimes, Ty.fullLifetimes] at h ⊢; exact hlist τs ih h
  | mutBorrow α p c ihp ihc =>
      simp only [Ty.mapOptLifetimes, Ty.fullLifetimes, Finset.mem_union,
        not_or] at h ⊢
      exact ⟨⟨hv α h.1.1, ihp h.1.2⟩, ihc h.2⟩
  | shrBorrow α τ ih =>
      simp only [Ty.mapOptLifetimes, Ty.fullLifetimes, Finset.mem_union,
        not_or] at h ⊢
      exact ⟨hv α h.1, ih h.2⟩
  | mutLoan α τ ih =>
      simp only [Ty.mapOptLifetimes, Ty.fullLifetimes, Finset.mem_union,
        not_or] at h ⊢
      exact ⟨hv α h.1, ih h.2⟩
  | shrLoan α τ ih =>
      simp only [Ty.mapOptLifetimes, Ty.fullLifetimes, Finset.mem_union,
        not_or] at h ⊢
      exact ⟨hv α h.1, ih h.2⟩
  | resLoan α p c β f ihp ihc ihf =>
      simp only [Ty.mapOptLifetimes, Ty.fullLifetimes, Finset.mem_union,
        not_or] at h ⊢
      exact ⟨⟨⟨⟨hv α h.1.1.1.1, ihp h.1.1.1.2⟩, ihc h.1.1.2⟩, hv β h.1.2⟩, ihf h.2⟩
  | resBorrow α p β f ihp ihf =>
      simp only [Ty.mapOptLifetimes, Ty.fullLifetimes, Finset.mem_union,
        not_or] at h ⊢
      exact ⟨⟨⟨hv α h.1.1.1, ihp h.1.1.2⟩, hv β h.1.2⟩, ihf h.2⟩
  | box τ ih =>
      simp only [Ty.mapOptLifetimes, Ty.fullLifetimes] at h ⊢; exact ih h
  | bot τ ih =>
      simp only [Ty.mapOptLifetimes, Ty.fullLifetimes] at h ⊢; exact ih h
  | adt T αs τs ih =>
      simp only [Ty.mapOptLifetimes, Ty.fullLifetimes, Finset.mem_union,
        not_or] at h ⊢
      refine ⟨fun hm => ?_, hlist τs ih h.2⟩
      simp only [List.mem_toFinset, List.mem_flatMap, List.mem_map] at hm
      obtain ⟨_, ⟨a, ha, rfl⟩, hm⟩ := hm
      refine hv a (fun h' => h.1 ?_) (by simpa [LftVar.freeLifetimes] using hm)
      simp only [List.mem_toFinset, List.mem_flatMap]
      exact ⟨a, ha, by simpa [LftVar.freeLifetimes] using h'⟩
  | cons T n τs υs ihτ ihυ =>
      simp only [Ty.mapOptLifetimes, Ty.fullLifetimes, Finset.mem_union,
        not_or] at h ⊢
      exact ⟨hlist τs ihτ h.1, hlist υs ihυ h.2⟩
  | fnPtr n C τs τ ihs ih =>
      simp only [Ty.mapOptLifetimes, Ty.fullLifetimes, Finset.mem_union,
        not_or] at h ⊢
      exact ⟨⟨hC C h.1.1, hlist τs ihs h.1.2⟩, ih h.2⟩
  | ifThenElse s τ₀ τ₁ ih₀ ih₁ =>
      simp only [Ty.mapOptLifetimes, Ty.fullLifetimes, Finset.mem_union,
        not_or] at h ⊢
      exact ⟨ih₀ h.1, ih₁ h.2⟩
  | variants T τs V ihτ ihV =>
      rw [Ty.mem_fullLifetimes_variants] at h
      rw [Ty.mapOptLifetimes_variants, Ty.mem_fullLifetimes_variants]
      rintro (hx | ⟨_, hυs', _, hυ', hx⟩)
      · exact hlist τs ihτ (fun h' => h (Or.inl h')) hx
      · obtain ⟨υs, hυs, rfl⟩ := Variants.some_mem_map_optMap.mp hυs'
        obtain ⟨υ, hυ, rfl⟩ := List.mem_map.mp hυ'
        exact ihV υs hυs υ hυ (fun h' => h (Or.inr ⟨υs, hυs, υ, hυ, h'⟩)) hx

/-- A lifetime `x` reached by no argument of a lifetime map does not occur after the map
    (layout annotations included). -/
theorem Ty.not_mem_fullLifetimes_mapOpt_of_ne {g : Option Lifetime → Option Lifetime}
    {x : Lifetime} (hg : ∀ o, g o ≠ some x) (τ : Ty) :
    x ∉ (τ.mapOptLifetimes g).fullLifetimes := by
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
  have hlist : ∀ (τs : List Ty), (∀ τ ∈ τs, x ∉ (τ.mapOptLifetimes g).fullLifetimes) →
      x ∉ (τs.map (Ty.mapOptLifetimes g)).foldl
        (fun acc τ => acc ∪ τ.fullLifetimes) ∅ := by
    intro τs ih hx
    obtain ⟨τ, hτ, hxτ⟩ := (Tys.mem_foldl_fullLifetimes_iff.mp hx).resolve_left
      (Finset.notMem_empty x)
    obtain ⟨τ₀, hτ₀, rfl⟩ := List.mem_map.mp hτ
    exact ih τ₀ hτ₀ hxτ
  induction τ using Ty.induct with
  | lit | var | symbolic => simp [Ty.mapOptLifetimes, Ty.fullLifetimes]
  | tuple τs ih =>
      simp only [Ty.mapOptLifetimes, Ty.fullLifetimes]; exact hlist τs ih
  | mutBorrow α p c ihp ihc =>
      simp only [Ty.mapOptLifetimes, Ty.fullLifetimes, Finset.mem_union, not_or]
      exact ⟨⟨hv α, ihp⟩, ihc⟩
  | shrBorrow α τ ih =>
      simp only [Ty.mapOptLifetimes, Ty.fullLifetimes, Finset.mem_union, not_or]
      exact ⟨hv α, ih⟩
  | mutLoan α τ ih =>
      simp only [Ty.mapOptLifetimes, Ty.fullLifetimes, Finset.mem_union, not_or]
      exact ⟨hv α, ih⟩
  | shrLoan α τ ih =>
      simp only [Ty.mapOptLifetimes, Ty.fullLifetimes, Finset.mem_union, not_or]
      exact ⟨hv α, ih⟩
  | resLoan α p c β f ihp ihc ihf =>
      simp only [Ty.mapOptLifetimes, Ty.fullLifetimes, Finset.mem_union, not_or]
      exact ⟨⟨⟨⟨hv α, ihp⟩, ihc⟩, hv β⟩, ihf⟩
  | resBorrow α p β f ihp ihf =>
      simp only [Ty.mapOptLifetimes, Ty.fullLifetimes, Finset.mem_union, not_or]
      exact ⟨⟨⟨hv α, ihp⟩, hv β⟩, ihf⟩
  | box τ ih =>
      simp only [Ty.mapOptLifetimes, Ty.fullLifetimes]; exact ih
  | bot τ ih =>
      simp only [Ty.mapOptLifetimes, Ty.fullLifetimes]; exact ih
  | adt T αs τs ih =>
      simp only [Ty.mapOptLifetimes, Ty.fullLifetimes, Finset.mem_union, not_or]
      refine ⟨fun hm => ?_, hlist τs ih⟩
      simp only [List.mem_toFinset, List.mem_flatMap, List.mem_map] at hm
      obtain ⟨_, ⟨a, -, rfl⟩, hm⟩ := hm
      exact hv a (by simpa [LftVar.freeLifetimes] using hm)
  | cons T n τs υs ihτ ihυ =>
      simp only [Ty.mapOptLifetimes, Ty.fullLifetimes, Finset.mem_union, not_or]
      exact ⟨hlist τs ihτ, hlist υs ihυ⟩
  | fnPtr n C τs τ ihs ih =>
      simp only [Ty.mapOptLifetimes, Ty.fullLifetimes, Finset.mem_union, not_or]
      exact ⟨⟨hC C, hlist τs ihs⟩, ih⟩
  | ifThenElse s τ₀ τ₁ ih₀ ih₁ =>
      simp only [Ty.mapOptLifetimes, Ty.fullLifetimes, Finset.mem_union, not_or]
      exact ⟨ih₀, ih₁⟩
  | variants T τs V ihτ ihV =>
      rw [Ty.mapOptLifetimes_variants, Ty.mem_fullLifetimes_variants]
      rintro (hx | ⟨_, hυs', _, hυ', hx⟩)
      · exact hlist τs ihτ hx
      · obtain ⟨υs, hυs, rfl⟩ := Variants.some_mem_map_optMap.mp hυs'
        obtain ⟨υ, hυ, rfl⟩ := List.mem_map.mp hυ'
        exact ihV υs hυs υ hυ hx

/-- `replace_dead(Γ, γ, ·)` only reaches a lifetime other than `γ` from itself. -/
theorem LftCtx.substDead_eq_some {Γ : LftCtx} {γ x : Lifetime} {o : Option Lifetime}
    (h : Γ.replaceDead γ o = some x) (hx : x ≠ γ) : o = some x := by
  unfold LftCtx.replaceDead at h
  split_ifs at h with hd
  · exact absurd (Option.some.inj h).symm hx
  · exact h

/-- The replacement of the dead lifetimes only adds `γ`. -/
theorem Ty.lifetimes_mapOpt_substDead_subset (Γ : LftCtx) (γ : Lifetime) (v : Ty) :
    (v.mapOptLifetimes (Γ.replaceDead γ)).lifetimes ⊆ insert γ v.lifetimes := by
  intro x hx
  by_cases hxγ : x = γ
  · exact Finset.mem_insert.mpr (Or.inl hxγ)
  · refine Finset.mem_insert_of_mem (by_contra fun h => ?_)
    exact Ty.not_mem_lifetimes_mapOpt (fun _ ho => LftCtx.substDead_eq_some ho hxγ) v h hx

/-- The replacement of the dead lifetimes only adds `γ`. -/
theorem Ty.fullLifetimes_mapOpt_substDead_subset (Γ : LftCtx) (γ : Lifetime) (v : Ty) :
    (v.mapOptLifetimes (Γ.replaceDead γ)).fullLifetimes ⊆ insert γ v.fullLifetimes := by
  intro x hx
  by_cases hxγ : x = γ
  · exact Finset.mem_insert.mpr (Or.inl hxγ)
  · refine Finset.mem_insert_of_mem (by_contra fun h => ?_)
    exact Ty.not_mem_fullLifetimes_mapOpt (fun _ ho => LftCtx.substDead_eq_some ho hxγ) v h hx



/-- **After `replace_dead(Γ, γ, ·)`, every lifetime is `γ` or live in `Γ`**, layout
    annotations included. -/
theorem Ty.mem_fullLifetimes_mapOpt_substDead {Γ : LftCtx} {γ : Lifetime} {v : Ty}
    {x : Lifetime} (hx : x ∈ (v.mapOptLifetimes (Γ.replaceDead γ)).fullLifetimes) :
    x = γ ∨ x ∈ Γ.live := by
  by_contra hn
  simp only [not_or] at hn
  refine Ty.not_mem_fullLifetimes_mapOpt_of_ne (fun o ho => ?_) v hx
  rw [LftCtx.substDead_eq_some ho hn.1] at ho
  unfold LftCtx.replaceDead at ho
  rw [ite_eq_left (LftDead.dead rfl hn.2)] at ho
  exact hn.1 (Option.some.inj ho).symm

/-! ### The opened premise context kills nothing -/

/-- The live lifetimes of `Γ ∪ {β⃗, C}` are live lifetimes of `Γ` or opened ones. -/
theorem LftCtx.mem_extend_live {Γ : LftCtx} {βs : List Lifetime} {C : List LftOptConstraint}
    {x : Lifetime} (h : x ∈ (Γ.extend βs C).live) : x ∈ Γ.live ∨ x ∈ βs := by
  rw [LftCtx.extend_eq_killSet] at h
  exact LftCtx.mem_extendPre_live.mp (Finset.mem_filter.mp h).1

/-- **An extension by constraints with live longer endpoints kills nothing**: a
    lifetime of `Γ` or one of the opened `β⃗` stays live in `Γ ∪ {β⃗, C}` when the
    longer endpoint of every constraint of `C` is such a lifetime. -/
theorem LftCtx.mem_extend_live_of_longer {Γ : LftCtx} {βs : List Lifetime}
    {C : List LftOptConstraint}
    (hC : ∀ c ∈ C, ∃ y, c.longer = some y ∧ (y ∈ Γ.live ∨ y ∈ βs)) {x : Lifetime}
    (hx : x ∈ Γ.live ∨ x ∈ βs) : x ∈ (Γ.extend βs C).live := by
  rw [LftCtx.extend_eq_killSet]
  simp only [LftCtx.kill, Finset.mem_filter]
  refine ⟨LftCtx.mem_extendPre_live.mpr hx, ?_⟩
  rintro ⟨α, hα, -⟩
  obtain ⟨-, c, hc, -, hd⟩ := LftCtx.mem_extendKilled.mp hα
  obtain ⟨y, hy, hyl⟩ := hC c hc
  rw [hy] at hd
  exact LftDead.some_iff.mp hd (LftCtx.mem_extendPre_live.mpr hyl)

/-- The longer endpoint of a constraint of a replaced pointer, opened at `β⃗` and
    closed, is `γ`, a live lifetime of `Γ`, or one of the `β⃗`. -/
theorem LftVarConstraint.openFree_mapFree_substDead_longer {Γ : LftCtx} {γ : Lifetime}
    {βs : List Lifetime} {C : List LftVarConstraint}
    (hcl : LftVarConstraint.Closed (LftVarConstraint.open (βs.map some) 0
      (LftVarConstraint.mapFree (Γ.replaceDead γ) C)))
    {c : LftOptConstraint} (hc : c ∈ LftVarConstraint.openFree (βs.map some)
      (LftVarConstraint.mapFree (Γ.replaceDead γ) C)) :
    ∃ y, c.longer = some y ∧ (y ∈ (Γ.freshBelow γ).live ∨ y ∈ βs) := by
  have key : ∀ a : Option LftVar,
      LftVar.ClosedIn [] ((LftVar.mapFree (Γ.replaceDead γ) a).bind
        (LftVar.open (βs.map some) 0)) →
      ∃ y, LftVar.toFree? ((LftVar.mapFree (Γ.replaceDead γ) a).bind
        (LftVar.open (βs.map some) 0)) = some y ∧
        (y ∈ (Γ.freshBelow γ).live ∨ y ∈ βs) := by
    intro a ha
    have hfree : ∀ o : Option Lifetime, ∃ y, Γ.replaceDead γ o = some y ∧
        y ∈ (Γ.freshBelow γ).live := by
      intro o
      by_cases hd : LftDead Γ o
      · exact ⟨γ, by rw [LftCtx.replaceDead, ite_eq_left hd], Finset.mem_insert_self _ _⟩
      · rcases o with _ | x
        · exact absurd (.emptyDead rfl) hd
        · refine ⟨x, by rw [LftCtx.replaceDead, ite_eq_right hd], Finset.mem_insert_of_mem ?_⟩
          by_contra hn
          exact hd (.dead rfl hn)
    rcases a with _ | (x | ⟨d, i⟩)
    · obtain ⟨y, hy, hyl⟩ := hfree none
      refine ⟨y, ?_, Or.inl hyl⟩
      simp [LftVar.mapFree, hy, LftVar.ofOpt, LftVar.open, LftVar.toFree?]
    · obtain ⟨y, hy, hyl⟩ := hfree (some x)
      refine ⟨y, ?_, Or.inl hyl⟩
      simp [LftVar.mapFree, hy, LftVar.ofOpt, LftVar.open, LftVar.toFree?]
    · simp only [LftVar.mapFree, Option.bind_some, LftVar.open] at ha ⊢
      split at ha
      · rename_i hd
        split at ha
        · rename_i β hβ
          simp only [List.getElem?_map] at hβ
          obtain ⟨b, hb, rfl⟩ := Option.map_eq_some_iff.mp hβ
          refine ⟨b, ?_, Or.inr (List.mem_of_getElem? hb)⟩
          simp [hd, LftVar.ofOpt, LftVar.toFree?]
        · simp [LftVar.ClosedIn] at ha
      · simp [LftVar.ClosedIn] at ha
  simp only [LftVarConstraint.openFree, List.mem_map] at hc
  obtain ⟨c₁, hc₁, rfl⟩ := hc
  have hcl₁ := (hcl c₁ hc₁).2
  simp only [LftVarConstraint.open, LftVarConstraint.mapFree,
    List.map_map, List.mem_map, Function.comp_apply] at hc₁
  obtain ⟨c₀, -, rfl⟩ := hc₁
  exact key c₀.longer hcl₁

/-- **The opened premise context of a function-pointer rule kills nothing**: the live
    lifetimes of `Γ' = Γ.freshBelow γ` and the opened `β⃗` are live in
    `Γ'' = Γ' ∪ {β⃗, open(β⃗, C')}`. -/
theorem LftCtx.mem_extend_replaced_live {Γ : LftCtx} {γ : Lifetime} {βs : List Lifetime}
    {C : List LftVarConstraint}
    (hcl : LftVarConstraint.Closed (LftVarConstraint.open (βs.map some) 0
      (LftVarConstraint.mapFree (Γ.replaceDead γ) C))) {x : Lifetime}
    (hx : x ∈ (Γ.freshBelow γ).live ∨ x ∈ βs) :
    x ∈ ((Γ.freshBelow γ).extend βs (LftVarConstraint.openFree (βs.map some)
      (LftVarConstraint.mapFree (Γ.replaceDead γ) C))).live :=
  LftCtx.mem_extend_live_of_longer
    (fun _ hc => LftVarConstraint.openFree_mapFree_substDead_longer hcl hc) hx

/-! ### Moved from `HR/CallPtrInst.lean` -/

/-- The lifetimes of a context are live in it (its frozen lifetimes and the ends of its
    constraints are). -/
theorem LftCtx.mem_live_of_mem_lifetimes {Ξ : LftCtx} {x : Lifetime} (h : x ∈ Ξ.lifetimes) :
    x ∈ Ξ.live := by
  simp only [LftCtx.lifetimes, Finset.mem_union] at h
  rcases h with h | h
  · exact h
  · exact Ξ.frozenLive h

/-- `γ` is below every live lifetime of `Γ.freshBelow γ`. -/
theorem LftCtx.freshBelow_le_live (Γ : LftCtx) (γ : Lifetime) {l : Lifetime}
    (hl : l ∈ (Γ.freshBelow γ).live) : LftLe (Γ.freshBelow γ) (some γ) (some l) := by
  rcases Finset.mem_insert.mp hl with rfl | hl
  · exact .refl
  · exact .assum (Finset.mem_union_right _ (Finset.mem_image.mpr ⟨l, hl, rfl⟩))

/-! ### Instantiating a list of lifetimes -/

/-- `{β⃗ ↦ α⃗}` on lifetimes (the identity outside `β⃗`). Proof-only. -/
noncomputable def Lifetime.instList (βs αs : List Lifetime) (x : Lifetime) : Lifetime :=
  if x ∈ βs then (αs[βs.idxOf x]?).getD x else x

theorem Lifetime.instList_of_not_mem {βs αs : List Lifetime} {x : Lifetime} (hx : x ∉ βs) :
    Lifetime.instList βs αs x = x := by
  simp [Lifetime.instList, hx]

theorem Lifetime.instList_map {βs αs : List Lifetime} (hnd : βs.Nodup)
    (hlen : βs.length = αs.length) : βs.map (Lifetime.instList βs αs) = αs := by
  apply List.ext_getElem (by simp [hlen])
  intro i h₁ h₂
  simp only [List.getElem_map, Lifetime.instList, List.getElem_mem, ite_true,
    hnd.idxOf_getElem, List.getElem?_eq_getElem h₂, Option.getD_some]

theorem Lifetime.instList_mem {βs αs : List Lifetime} (hlen : βs.length = αs.length)
    {x : Lifetime} (hx : x ∈ βs) : Lifetime.instList βs αs x ∈ αs := by
  have hi : βs.idxOf x < αs.length := hlen ▸ List.idxOf_lt_length_of_mem hx
  simp only [Lifetime.instList, hx, ite_true, List.getElem?_eq_getElem hi, Option.getD_some]
  exact List.getElem_mem hi

/-! ### Morphisms out of opened and extended contexts -/

open Classical in
/-- **Instantiating an opened binder.** A map sending the stored constraints of `Γ` to
    orderings of `Ξ'`, its dead lifetimes outside `β⃗` to dead ones, and under which `Ξ'`
    satisfies the opened constraints `E`, is a morphism out of `Γ ∪ {β⃗, E}`: the
    constraints `E` add orderings that `Ξ'` satisfies, and a lifetime killed by a
    constraint with a dead longer end is mapped below a dead lifetime. -/
theorem LftMorph.extend_inst {c : Option Lifetime → Option Lifetime} {Γ Ξ' : LftCtx}
    {βs : List Lifetime} {E : List LftOptConstraint}
    (hle : ∀ k ∈ Γ.constraints, LftLe Ξ' (c (some k.shorter)) (c (some k.longer)))
    (hdead : ∀ x, x ∉ Γ.live → x ∉ βs → LftDead Ξ' (c (some x)))
    (hnone : c Option.none = Option.none)
    (hcofin : ∃ S : Finset Lifetime, ∀ x, x ∉ S → LftMorph.FreshFor c x)
    (hsat : Ξ'.SatisfiesList (E.map (optMap c))) :
    LftMorph c (Γ.extend βs E) Ξ' := by
  have hsat' : ∀ e ∈ E, LftLe Ξ' (c e.shorter) (c e.longer) :=
    fun e he => hsat (optMap c e) (List.mem_map_of_mem he)
  have hm : LftMorph c (Γ.extendPre βs E) Ξ' := by
    refine ⟨fun k hk => ?_, fun x hx => ?_, hnone, hcofin⟩
    · obtain ⟨u, v⟩ := k
      rcases LftCtx.mem_extendPre_constraints hk with hk | ⟨⟨e, he, hu, hv⟩, -⟩
      · exact hle _ hk
      · have h := hsat' e he
        rw [hu, hv] at h
        exact h
    · have hx' : x ∉ Γ.live ∧ x ∉ βs := by
        rw [LftLive, LftCtx.mem_extendPre_live, not_or] at hx
        exact hx
      exact hdead x hx'.1 hx'.2
  rw [LftCtx.extend_eq_killSet]
  refine hm.killSet (fun k hk => ?_)
  obtain ⟨-, e, he, hs, hd⟩ := LftCtx.mem_extendKilled.mp hk
  have h := hsat' e he
  rw [hs] at h
  exact LftDead.leDead (hm.lftDead hd) h

/-- **Opening a fresh lifetime below the live ones, mapped to a given lifetime.** A
    morphism `σ` out of `Ξ` extends to `Ξ.freshBelow g`, sending `g` (fresh for `Ξ`) to a
    lifetime `γ` below the images of the live lifetimes of `Ξ`. -/
theorem LftMorph.freshBelow_update {σ : Lifetime → Lifetime} {Ξ Ξ' : LftCtx} {g γ : Lifetime}
    (h : LftMorph (Option.map σ) Ξ Ξ') (hg : g ∉ Ξ.lifetimes)
    (hbelow : ∀ l ∈ Ξ.live, LftLe Ξ' (some γ) (some (σ l))) :
    LftMorph (Option.map (Function.update σ g γ)) (Ξ.freshBelow g) Ξ' := by
  have hgl : g ∉ Ξ.live := fun hl => hg (by
    simp only [LftCtx.lifetimes, Finset.mem_union]; exact Or.inl hl)
  have hgc : ∀ k ∈ Ξ.constraints, k.shorter ≠ g ∧ k.longer ≠ g := by
    intro k hk
    have hv := Ξ.liveValid k hk
    exact ⟨fun he => hgl (he ▸ hv.1), fun he => hgl (he ▸ hv.2)⟩
  have hupd : ∀ x, x ≠ g → Function.update σ g γ x = σ x :=
    fun x hx => Function.update_of_ne hx _ _
  refine ⟨fun k hk => ?_, fun x hx => ?_, rfl, ?_⟩
  · rcases Finset.mem_union.mp hk with hk | hk
    · simp only [Option.map_some, hupd _ (hgc k hk).1, hupd _ (hgc k hk).2]
      simpa only [Option.map_some] using h.le k hk
    · obtain ⟨l, hl, rfl⟩ := Finset.mem_image.mp hk
      have hlg : l ≠ g := fun he => hgl (he ▸ hl)
      simp only [Option.map_some, Function.update_self, hupd _ hlg]
      exact hbelow l hl
  · have hxg : x ≠ g := fun he => hx (he ▸ Finset.mem_insert_self _ _)
    have hxΞ : ¬ LftLive Ξ x := fun hl => hx (Finset.mem_insert_of_mem hl)
    simpa only [Option.map_some, hupd _ hxg] using h.dead x hxΞ
  · obtain ⟨S, hS⟩ := h.cofin
    refine ⟨insert g (insert γ S), fun x hx => ?_⟩
    simp only [Finset.mem_insert, not_or] at hx
    obtain ⟨hxg, hxγ, hxS⟩ := hx
    refine ⟨?_, fun a ha => ?_⟩
    · simpa only [Option.map_some, hupd _ hxg] using (hS x hxS).1
    · rcases a with _ | a
      · simp at ha
      · by_cases hag : a = g
        · subst hag
          simp only [Option.map_some, Function.update_self, Option.some.injEq] at ha
          exact absurd ha.symm hxγ
        · simp only [Option.map_some, hupd _ hag] at ha
          exact (hS x hxS).2 (some a) (by simpa only [Option.map_some] using ha)

/-! ### Re-choosing the fresh `δ` along a collapse morphism -/

namespace LftMorph

/-- **Re-choosing `δ`.** A collapse morphism `σ₁` from `Ξ` to `Ξ'` sending the live
    lifetimes of `Ξ` to live lifetimes of `Ξ'` extends, for any `δ` fresh for `Ξ` and
    a `δ'` fresh for `Ξ'` and for the avoided set `Y`, to the morphism
    `σ₁ ∘ (δ δ')` from `Ξ.freshBelow δ` to `Ξ'.freshBelow δ'`, which again sends live
    lifetimes to live lifetimes. -/
theorem freshBelow_rechoose {σ₁ : Lifetime → Lifetime} {Ξ Ξ' : LftCtx}
    (h : LftMorph (Option.map σ₁) Ξ Ξ') (hlive : ∀ x ∈ Ξ.live, σ₁ x ∈ Ξ'.live)
    {δ : Lifetime} (hδ : δ ∉ Ξ.lifetimes) (Y : Finset Lifetime) :
    ∃ δ' : Lifetime, δ' ∉ Ξ'.lifetimes ∪ Y ∧ δ' ≠ δ ∧ δ' ∉ Ξ.lifetimes ∧
      LftMorph (Option.map (σ₁ ∘ Equiv.swap δ δ')) (Ξ.freshBelow δ) (Ξ'.freshBelow δ') ∧
      (∀ x ∈ (Ξ.freshBelow δ).live, σ₁ (Equiv.swap δ δ' x) ∈ (Ξ'.freshBelow δ').live) := by
  have hlv : ∀ (Θ : LftCtx) x, x ∈ Θ.live → x ∈ Θ.lifetimes := fun Θ x hx => by
    simp only [LftCtx.lifetimes, Finset.mem_union]; exact Or.inl hx
  obtain ⟨S, hS⟩ := h.cofin
  obtain ⟨δ', hδ'⟩ := Infinite.exists_notMem_finset (Ξ'.lifetimes ∪ Y ∪ Ξ.lifetimes ∪ S ∪ {δ})
  simp only [Finset.mem_union, Finset.mem_singleton, not_or] at hδ'
  obtain ⟨⟨⟨⟨hδ'Ξ', hδ'Y⟩, hδ'Ξ⟩, hδ'S⟩, hne⟩ := hδ'
  have hfix : ∀ x ∈ Ξ.lifetimes, Equiv.swap δ δ' x = x := fun x hx =>
    Equiv.swap_apply_of_ne_of_ne (fun he => hδ (he ▸ hx)) (fun he => hδ'Ξ (he ▸ hx))
  have m1 := ofPerm (Equiv.swap δ δ') (S := {δ, δ'})
    (fun x hx => by
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hx
      exact Equiv.swap_apply_of_ne_of_ne hx.1 hx.2) (Ξ.freshBelow δ)
  rw [LftCtx.freshBelow_substLifetimesR, LftCtx.substLifetimes_eq_self _ hfix,
    Equiv.swap_apply_left] at m1
  have hF : FreshFor (Option.map σ₁) δ' := hS δ' hδ'S
  have hσδ' : σ₁ δ' = δ' := by simpa only [Option.map_some, Option.some.injEq] using hF.1
  have m2 := h.freshBelow hF (fun hm => hδ'Ξ (hlv Ξ δ' hm)) (fun hm => hδ'Ξ' (hlv Ξ' δ' hm))
  have hN : nestMap (Option.map σ₁) Ξ Ξ' δ' = Option.map σ₁ := by
    funext a
    by_cases hd : LftDead Ξ a
    · exact nestMap_dead hd
    · rcases a with _ | x
      · exact absurd (.emptyDead rfl) hd
      · have hx : x ∈ Ξ.live := by by_contra hn; exact hd (.dead rfl hn)
        rw [nestMap, ite_eq_right hd, LftCtx.replaceDead, ite_eq_right]
        intro hd'
        rw [Option.map_some] at hd'
        exact LftDead.some_iff.mp hd' (hlive x hx)
  rw [hN] at m2
  have m := m1.comp m2
  rw [Option.map_comp_map] at m
  refine ⟨δ', by simp only [Finset.mem_union, not_or]; exact ⟨hδ'Ξ', hδ'Y⟩, hne, hδ'Ξ, m,
    fun x hx => ?_⟩
  rcases Finset.mem_insert.mp hx with rfl | hx
  · rw [Equiv.swap_apply_left, hσδ']
    exact Finset.mem_insert_self _ _
  · rw [hfix x (hlv Ξ x hx)]
    exact Finset.mem_insert_of_mem (hlive x hx)

end LftMorph

end BorrowCheck.BC

end
