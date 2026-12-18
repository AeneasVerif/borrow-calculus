/-
  BorrowCheck.BC.Proofs.ReplaceDeadLifetimes — the lifetimes of a lifetime image,
  and of the `replace_dead` instance of a type (`Ty.replaceDead`), as used by the
  function-pointer invariant (*) and `Eval-CallPtr-Body-*` (LLBCα change G-3).
-/
module

public import BorrowCheck.BC.Proofs.LftMapTransport
public import BorrowCheck.BC.Proofs.SubstDead
public import BorrowCheck.BC.Proofs.Equivariance
public import BorrowCheck.BC.Proofs.LifetimeMaps
public import BorrowCheck.BC.Proofs.OpenClose
public import BorrowCheck.BC.Proofs.RelocatedDefs

@[expose] public section

namespace BorrowCheck.BC

open BorrowCheck.BC (LftVar)

/-- Erasing the lifetimes of a lifetime image. -/
theorem eraseLifetimes_mapOpt (f : Option BC.Lifetime → Option BC.Lifetime) (τ : BC.Ty) :
    (τ.mapOptLifetimes f).eraseLifetimes = τ.eraseLifetimes := by
  simp only [BC.Ty.eraseLifetimes, BC.Ty.mapOptLifetimes_comp]


/-! ### The `replace_dead` instance of a type argument -/

/-- A lifetime fixed by a lifetime map still occurs after the map. -/
theorem mem_lifetimes_mapOpt_of_fix {g : Option BC.Lifetime → Option BC.Lifetime}
    {x : BC.Lifetime} (hg : g (some x) = some x) (τ : BC.Ty)
    (h : x ∈ τ.lifetimes) : x ∈ (τ.mapOptLifetimes g).lifetimes := by
  have hv : ∀ a : Option BC.LftVar, x ∈ BC.LftVar.freeLifetimes a →
      x ∈ BC.LftVar.freeLifetimes (BC.LftVar.mapFree g a) := by
    intro a ha
    rcases a with _ | (b | b)
    · simp [BC.LftVar.freeLifetimes, BC.LftVar.toFree?] at ha
    · have hb : x = b := by
        simpa [BC.LftVar.freeLifetimes, BC.LftVar.toFree?] using ha
      subst hb
      simp [BC.LftVar.mapFree, hg, BC.LftVar.ofOpt, BC.LftVar.freeLifetimes,
        BC.LftVar.toFree?]
    · simp [BC.LftVar.freeLifetimes, BC.LftVar.toFree?] at ha
  have hC : ∀ C : List BC.LftVarConstraint, x ∈ BC.LftVarConstraint.lifetimes C →
      x ∈ BC.LftVarConstraint.lifetimes (BC.LftVarConstraint.mapFree g C) := by
    intro C hm
    obtain ⟨c, hc, hm⟩ := BC.LftVarConstraint.mem_lifetimes_iff.mp hm
    refine BC.LftVarConstraint.mem_lifetimes_iff.mpr
      ⟨⟨BC.LftVar.mapFree g c.shorter, BC.LftVar.mapFree g c.longer⟩, ?_, ?_⟩
    · simp only [BC.LftVarConstraint.mapFree, List.mem_map]
      exact ⟨c, hc, rfl⟩
    · rcases hm with hm | hm
      · exact Or.inl (hv _ hm)
      · exact Or.inr (hv _ hm)
  have hlist : ∀ (τs : List BC.Ty), (∀ τ ∈ τs, x ∈ τ.lifetimes →
      x ∈ (τ.mapOptLifetimes g).lifetimes) →
      x ∈ τs.foldl (fun acc τ => acc ∪ τ.lifetimes) ∅ →
      x ∈ (τs.map (BC.Ty.mapOptLifetimes g)).foldl
        (fun acc τ => acc ∪ τ.lifetimes) ∅ := by
    intro τs ih hx
    obtain ⟨τ, hτ, hxτ⟩ := (BC.Tys.mem_foldl_lifetimes_iff.mp hx).resolve_left
      (Finset.notMem_empty x)
    exact BC.Tys.mem_foldl_lifetimes_iff.mpr
      (Or.inr ⟨_, List.mem_map_of_mem hτ, ih τ hτ hxτ⟩)
  induction τ using BC.Ty.induct with
  | lit | var | symbolic => simp [BC.Ty.lifetimes] at h
  | tuple τs ih =>
      simp only [BC.Ty.mapOptLifetimes, BC.Ty.lifetimes] at h ⊢; exact hlist τs ih h
  | mutBorrow α p c ihp ihc =>
      simp only [BC.Ty.mapOptLifetimes, BC.Ty.lifetimes, Finset.mem_union] at h ⊢
      rcases h with (h | h) | h
      · exact Or.inl (Or.inl (hv α h))
      · exact Or.inl (Or.inr (ihp h))
      · exact Or.inr (ihc h)
  | shrBorrow α τ ih =>
      simp only [BC.Ty.mapOptLifetimes, BC.Ty.lifetimes, Finset.mem_union] at h ⊢
      rcases h with h | h
      · exact Or.inl (hv α h)
      · exact Or.inr (ih h)
  | mutLoan α τ ih =>
      simp only [BC.Ty.mapOptLifetimes, BC.Ty.lifetimes, Finset.mem_union] at h ⊢
      rcases h with h | h
      · exact Or.inl (hv α h)
      · exact Or.inr (ih h)
  | shrLoan α τ ih =>
      simp only [BC.Ty.mapOptLifetimes, BC.Ty.lifetimes, Finset.mem_union] at h ⊢
      rcases h with h | h
      · exact Or.inl (hv α h)
      · exact Or.inr (ih h)
  | resLoan α p c β f ihp ihc ihf =>
      simp only [BC.Ty.mapOptLifetimes, BC.Ty.lifetimes, Finset.mem_union] at h ⊢
      rcases h with ((((h | h) | h) | h) | h)
      · exact Or.inl (Or.inl (Or.inl (Or.inl (hv α h))))
      · exact Or.inl (Or.inl (Or.inl (Or.inr (ihp h))))
      · exact Or.inl (Or.inl (Or.inr (ihc h)))
      · exact Or.inl (Or.inr (hv β h))
      · exact Or.inr (ihf h)
  | resBorrow α p β f ihp ihf =>
      simp only [BC.Ty.mapOptLifetimes, BC.Ty.lifetimes, Finset.mem_union] at h ⊢
      rcases h with (((h | h) | h) | h)
      · exact Or.inl (Or.inl (Or.inl (hv α h)))
      · exact Or.inl (Or.inl (Or.inr (ihp h)))
      · exact Or.inl (Or.inr (hv β h))
      · exact Or.inr (ihf h)
  | box τ ih =>
      simp only [BC.Ty.mapOptLifetimes, BC.Ty.lifetimes] at h ⊢; exact ih h
  | bot τ ih =>
      simp only [BC.Ty.lifetimes] at h; exact absurd h (Finset.notMem_empty x)
  | adt T αs τs ih =>
      simp only [BC.Ty.mapOptLifetimes, BC.Ty.lifetimes, Finset.mem_union] at h ⊢
      rcases h with h | h
      · left
        simp only [List.mem_toFinset, List.mem_flatMap, List.mem_map] at h ⊢
        obtain ⟨a, ha, hm⟩ := h
        have hm' := hv a (by simpa [BC.LftVar.freeLifetimes] using hm)
        refine ⟨_, ⟨a, ha, rfl⟩, ?_⟩
        simpa [BC.LftVar.freeLifetimes] using hm'
      · exact Or.inr (hlist τs ih h)
  | cons T n τs υs ihτ ihυ =>
      simp only [BC.Ty.mapOptLifetimes, BC.Ty.lifetimes] at h ⊢
      exact hlist υs ihυ h
  | fnPtr n C τs τ ihs ih =>
      simp only [BC.Ty.mapOptLifetimes, BC.Ty.lifetimes, Finset.mem_union] at h ⊢
      rcases h with (h | h) | h
      · exact Or.inl (Or.inl (hC C h))
      · exact Or.inl (Or.inr (hlist τs ihs h))
      · exact Or.inr (ih h)
  | ifThenElse s τ₀ τ₁ ih₀ ih₁ =>
      simp only [BC.Ty.mapOptLifetimes, BC.Ty.lifetimes, Finset.mem_union] at h ⊢
      rcases h with h | h
      · exact Or.inl (ih₀ h)
      · exact Or.inr (ih₁ h)
  | variants T τs V _ ihV =>
      rw [BC.Ty.mem_lifetimes_variants] at h
      rw [BC.Ty.mapOptLifetimes_variants, BC.Ty.mem_lifetimes_variants]
      obtain ⟨υs, hm, υ, hυ, hx⟩ := h
      exact ⟨υs.map (BC.Ty.mapOptLifetimes g), Variants.some_mem_map_optMap.mpr ⟨υs, hm, rfl⟩,
        _, List.mem_map_of_mem hυ, ihV υs hm υ hυ hx⟩

/-- A lifetime fixed by a lifetime map still occurs after the map. -/
theorem mem_fullLifetimes_mapOpt_of_fix {g : Option BC.Lifetime → Option BC.Lifetime}
    {x : BC.Lifetime} (hg : g (some x) = some x) (τ : BC.Ty)
    (h : x ∈ τ.fullLifetimes) : x ∈ (τ.mapOptLifetimes g).fullLifetimes := by
  have hv : ∀ a : Option BC.LftVar, x ∈ BC.LftVar.freeLifetimes a →
      x ∈ BC.LftVar.freeLifetimes (BC.LftVar.mapFree g a) := by
    intro a ha
    rcases a with _ | (b | b)
    · simp [BC.LftVar.freeLifetimes, BC.LftVar.toFree?] at ha
    · have hb : x = b := by
        simpa [BC.LftVar.freeLifetimes, BC.LftVar.toFree?] using ha
      subst hb
      simp [BC.LftVar.mapFree, hg, BC.LftVar.ofOpt, BC.LftVar.freeLifetimes,
        BC.LftVar.toFree?]
    · simp [BC.LftVar.freeLifetimes, BC.LftVar.toFree?] at ha
  have hC : ∀ C : List BC.LftVarConstraint, x ∈ BC.LftVarConstraint.lifetimes C →
      x ∈ BC.LftVarConstraint.lifetimes (BC.LftVarConstraint.mapFree g C) := by
    intro C hm
    obtain ⟨c, hc, hm⟩ := BC.LftVarConstraint.mem_lifetimes_iff.mp hm
    refine BC.LftVarConstraint.mem_lifetimes_iff.mpr
      ⟨⟨BC.LftVar.mapFree g c.shorter, BC.LftVar.mapFree g c.longer⟩, ?_, ?_⟩
    · simp only [BC.LftVarConstraint.mapFree, List.mem_map]
      exact ⟨c, hc, rfl⟩
    · rcases hm with hm | hm
      · exact Or.inl (hv _ hm)
      · exact Or.inr (hv _ hm)
  have hlist : ∀ (τs : List BC.Ty), (∀ τ ∈ τs, x ∈ τ.fullLifetimes →
      x ∈ (τ.mapOptLifetimes g).fullLifetimes) →
      x ∈ τs.foldl (fun acc τ => acc ∪ τ.fullLifetimes) ∅ →
      x ∈ (τs.map (BC.Ty.mapOptLifetimes g)).foldl
        (fun acc τ => acc ∪ τ.fullLifetimes) ∅ := by
    intro τs ih hx
    obtain ⟨τ, hτ, hxτ⟩ := (BC.Tys.mem_foldl_fullLifetimes_iff.mp hx).resolve_left
      (Finset.notMem_empty x)
    exact BC.Tys.mem_foldl_fullLifetimes_iff.mpr
      (Or.inr ⟨_, List.mem_map_of_mem hτ, ih τ hτ hxτ⟩)
  induction τ using BC.Ty.induct with
  | lit | var | symbolic => simp [BC.Ty.fullLifetimes] at h
  | tuple τs ih =>
      simp only [BC.Ty.mapOptLifetimes, BC.Ty.fullLifetimes] at h ⊢; exact hlist τs ih h
  | mutBorrow α p c ihp ihc =>
      simp only [BC.Ty.mapOptLifetimes, BC.Ty.fullLifetimes, Finset.mem_union] at h ⊢
      rcases h with (h | h) | h
      · exact Or.inl (Or.inl (hv α h))
      · exact Or.inl (Or.inr (ihp h))
      · exact Or.inr (ihc h)
  | shrBorrow α τ ih =>
      simp only [BC.Ty.mapOptLifetimes, BC.Ty.fullLifetimes, Finset.mem_union] at h ⊢
      rcases h with h | h
      · exact Or.inl (hv α h)
      · exact Or.inr (ih h)
  | mutLoan α τ ih =>
      simp only [BC.Ty.mapOptLifetimes, BC.Ty.fullLifetimes, Finset.mem_union] at h ⊢
      rcases h with h | h
      · exact Or.inl (hv α h)
      · exact Or.inr (ih h)
  | shrLoan α τ ih =>
      simp only [BC.Ty.mapOptLifetimes, BC.Ty.fullLifetimes, Finset.mem_union] at h ⊢
      rcases h with h | h
      · exact Or.inl (hv α h)
      · exact Or.inr (ih h)
  | resLoan α p c β f ihp ihc ihf =>
      simp only [BC.Ty.mapOptLifetimes, BC.Ty.fullLifetimes, Finset.mem_union] at h ⊢
      rcases h with ((((h | h) | h) | h) | h)
      · exact Or.inl (Or.inl (Or.inl (Or.inl (hv α h))))
      · exact Or.inl (Or.inl (Or.inl (Or.inr (ihp h))))
      · exact Or.inl (Or.inl (Or.inr (ihc h)))
      · exact Or.inl (Or.inr (hv β h))
      · exact Or.inr (ihf h)
  | resBorrow α p β f ihp ihf =>
      simp only [BC.Ty.mapOptLifetimes, BC.Ty.fullLifetimes, Finset.mem_union] at h ⊢
      rcases h with (((h | h) | h) | h)
      · exact Or.inl (Or.inl (Or.inl (hv α h)))
      · exact Or.inl (Or.inl (Or.inr (ihp h)))
      · exact Or.inl (Or.inr (hv β h))
      · exact Or.inr (ihf h)
  | box τ ih =>
      simp only [BC.Ty.mapOptLifetimes, BC.Ty.fullLifetimes] at h ⊢; exact ih h
  | bot τ ih =>
      simp only [BC.Ty.mapOptLifetimes, BC.Ty.fullLifetimes] at h ⊢; exact ih h
  | adt T αs τs ih =>
      simp only [BC.Ty.mapOptLifetimes, BC.Ty.fullLifetimes, Finset.mem_union] at h ⊢
      rcases h with h | h
      · left
        simp only [List.mem_toFinset, List.mem_flatMap, List.mem_map] at h ⊢
        obtain ⟨a, ha, hm⟩ := h
        have hm' := hv a (by simpa [BC.LftVar.freeLifetimes] using hm)
        refine ⟨_, ⟨a, ha, rfl⟩, ?_⟩
        simpa [BC.LftVar.freeLifetimes] using hm'
      · exact Or.inr (hlist τs ih h)
  | cons T n τs υs ihτ ihυ =>
      simp only [BC.Ty.mapOptLifetimes, BC.Ty.fullLifetimes, Finset.mem_union] at h ⊢
      rcases h with h | h
      · exact Or.inl (hlist τs ihτ h)
      · exact Or.inr (hlist υs ihυ h)
  | fnPtr n C τs τ ihs ih =>
      simp only [BC.Ty.mapOptLifetimes, BC.Ty.fullLifetimes, Finset.mem_union] at h ⊢
      rcases h with (h | h) | h
      · exact Or.inl (Or.inl (hC C h))
      · exact Or.inl (Or.inr (hlist τs ihs h))
      · exact Or.inr (ih h)
  | ifThenElse s τ₀ τ₁ ih₀ ih₁ =>
      simp only [BC.Ty.mapOptLifetimes, BC.Ty.fullLifetimes, Finset.mem_union] at h ⊢
      rcases h with h | h
      · exact Or.inl (ih₀ h)
      · exact Or.inr (ih₁ h)
  | variants T τs V ihτ ihV =>
      rw [BC.Ty.mem_fullLifetimes_variants] at h
      rw [BC.Ty.mapOptLifetimes_variants, BC.Ty.mem_fullLifetimes_variants]
      rcases h with h | ⟨υs, hm, υ, hυ, hx⟩
      · exact Or.inl (hlist τs ihτ h)
      · exact Or.inr ⟨υs.map (BC.Ty.mapOptLifetimes g),
          Variants.some_mem_map_optMap.mpr ⟨υs, hm, rfl⟩, _, List.mem_map_of_mem hυ,
          ihV υs hm υ hυ hx⟩

/-- A lifetime occurring after a lifetime map is the image of `∅` or of a lifetime of
    the type. -/
theorem lifetimes_mapOpt_preimage {g : Option BC.Lifetime → Option BC.Lifetime}
    {x : BC.Lifetime} (τ : BC.Ty) (h : x ∈ (τ.mapOptLifetimes g).lifetimes) :
    g none = some x ∨ ∃ y ∈ τ.lifetimes, g (some y) = some x := by
  let P : Finset BC.Lifetime → Prop := fun S => g none = some x ∨ ∃ y ∈ S, g (some y) = some x
  have hmono : ∀ {S S' : Finset BC.Lifetime}, S ⊆ S' → P S → P S' := by
    intro S S' hS hP
    rcases hP with hP | ⟨y, hy, hgy⟩
    · exact Or.inl hP
    · exact Or.inr ⟨y, hS hy, hgy⟩
  have hv : ∀ a : Option BC.LftVar, x ∈ BC.LftVar.freeLifetimes (BC.LftVar.mapFree g a) →
      P (BC.LftVar.freeLifetimes a) := by
    intro a hm
    rcases a with _ | (b | b)
    · simp only [BC.LftVar.mapFree] at hm
      cases hgo : g none with
      | none =>
          rw [hgo] at hm
          simp [BC.LftVar.ofOpt, BC.LftVar.freeLifetimes, BC.LftVar.toFree?] at hm
      | some y =>
          rw [hgo] at hm
          simp [BC.LftVar.ofOpt, BC.LftVar.freeLifetimes, BC.LftVar.toFree?] at hm
          subst hm
          exact Or.inl hgo
    · simp only [BC.LftVar.mapFree] at hm
      cases hgo : g (some b) with
      | none =>
          rw [hgo] at hm
          simp [BC.LftVar.ofOpt, BC.LftVar.freeLifetimes, BC.LftVar.toFree?] at hm
      | some y =>
          rw [hgo] at hm
          simp [BC.LftVar.ofOpt, BC.LftVar.freeLifetimes, BC.LftVar.toFree?] at hm
          subst hm
          exact Or.inr ⟨b, by simp [BC.LftVar.freeLifetimes, BC.LftVar.toFree?], hgo⟩
    · simp [BC.LftVar.mapFree, BC.LftVar.freeLifetimes, BC.LftVar.toFree?] at hm
  have hC : ∀ C : List BC.LftVarConstraint,
      x ∈ BC.LftVarConstraint.lifetimes (BC.LftVarConstraint.mapFree g C) →
      P (BC.LftVarConstraint.lifetimes C) := by
    intro C hm
    obtain ⟨c, hc, hm⟩ := BC.LftVarConstraint.mem_lifetimes_iff.mp hm
    simp only [BC.LftVarConstraint.mapFree, List.mem_map] at hc
    obtain ⟨c₀, hc₀, rfl⟩ := hc
    rcases hm with hm | hm
    · exact hmono (fun y hy => BC.LftVarConstraint.mem_lifetimes_iff.mpr ⟨c₀, hc₀, Or.inl hy⟩)
        (hv c₀.shorter hm)
    · exact hmono (fun y hy => BC.LftVarConstraint.mem_lifetimes_iff.mpr ⟨c₀, hc₀, Or.inr hy⟩)
        (hv c₀.longer hm)
  have hlist : ∀ (τs : List BC.Ty), (∀ τ ∈ τs,
      x ∈ (τ.mapOptLifetimes g).lifetimes → P τ.lifetimes) →
      x ∈ (τs.map (BC.Ty.mapOptLifetimes g)).foldl (fun acc τ => acc ∪ τ.lifetimes) ∅ →
      P (τs.foldl (fun acc τ => acc ∪ τ.lifetimes) ∅) := by
    intro τs ih hx
    obtain ⟨τ, hτ, hxτ⟩ := (BC.Tys.mem_foldl_lifetimes_iff.mp hx).resolve_left
      (Finset.notMem_empty x)
    obtain ⟨τ₀, hτ₀, rfl⟩ := List.mem_map.mp hτ
    exact hmono (fun y hy => BC.Tys.mem_foldl_lifetimes_iff.mpr (Or.inr ⟨τ₀, hτ₀, hy⟩))
      (ih τ₀ hτ₀ hxτ)
  have key : ∀ τ : BC.Ty, x ∈ (τ.mapOptLifetimes g).lifetimes → P τ.lifetimes := by
    intro τ
    induction τ using BC.Ty.induct with
    | lit | var | symbolic => intro h; simp [BC.Ty.mapOptLifetimes, BC.Ty.lifetimes] at h
    | tuple τs ih =>
        intro h
        simp only [BC.Ty.mapOptLifetimes, BC.Ty.lifetimes] at h ⊢
        exact hlist τs ih h
    | mutBorrow α p c ihp ihc =>
        intro h
        simp only [BC.Ty.mapOptLifetimes, BC.Ty.lifetimes, Finset.mem_union] at h
        rcases h with (h | h) | h
        · exact hmono (fun y hy => by simp [BC.Ty.lifetimes, hy]) (hv α h)
        · exact hmono (fun y hy => by simp [BC.Ty.lifetimes, hy]) (ihp h)
        · exact hmono (fun y hy => by simp [BC.Ty.lifetimes, hy]) (ihc h)
    | shrBorrow α τ ih =>
        intro h
        simp only [BC.Ty.mapOptLifetimes, BC.Ty.lifetimes, Finset.mem_union] at h
        rcases h with h | h
        · exact hmono (fun y hy => by simp [BC.Ty.lifetimes, hy]) (hv α h)
        · exact hmono (fun y hy => by simp [BC.Ty.lifetimes, hy]) (ih h)
    | mutLoan α τ ih =>
        intro h
        simp only [BC.Ty.mapOptLifetimes, BC.Ty.lifetimes, Finset.mem_union] at h
        rcases h with h | h
        · exact hmono (fun y hy => by simp [BC.Ty.lifetimes, hy]) (hv α h)
        · exact hmono (fun y hy => by simp [BC.Ty.lifetimes, hy]) (ih h)
    | shrLoan α τ ih =>
        intro h
        simp only [BC.Ty.mapOptLifetimes, BC.Ty.lifetimes, Finset.mem_union] at h
        rcases h with h | h
        · exact hmono (fun y hy => by simp [BC.Ty.lifetimes, hy]) (hv α h)
        · exact hmono (fun y hy => by simp [BC.Ty.lifetimes, hy]) (ih h)
    | resLoan α p c β f ihp ihc ihf =>
        intro h
        simp only [BC.Ty.mapOptLifetimes, BC.Ty.lifetimes, Finset.mem_union] at h
        rcases h with ((((h | h) | h) | h) | h)
        · exact hmono (fun y hy => by simp [BC.Ty.lifetimes, hy]) (hv α h)
        · exact hmono (fun y hy => by simp [BC.Ty.lifetimes, hy]) (ihp h)
        · exact hmono (fun y hy => by simp [BC.Ty.lifetimes, hy]) (ihc h)
        · exact hmono (fun y hy => by simp [BC.Ty.lifetimes, hy]) (hv β h)
        · exact hmono (fun y hy => by simp [BC.Ty.lifetimes, hy]) (ihf h)
    | resBorrow α p β f ihp ihf =>
        intro h
        simp only [BC.Ty.mapOptLifetimes, BC.Ty.lifetimes, Finset.mem_union] at h
        rcases h with (((h | h) | h) | h)
        · exact hmono (fun y hy => by simp [BC.Ty.lifetimes, hy]) (hv α h)
        · exact hmono (fun y hy => by simp [BC.Ty.lifetimes, hy]) (ihp h)
        · exact hmono (fun y hy => by simp [BC.Ty.lifetimes, hy]) (hv β h)
        · exact hmono (fun y hy => by simp [BC.Ty.lifetimes, hy]) (ihf h)
    | box τ ih =>
        intro h
        simp only [BC.Ty.mapOptLifetimes, BC.Ty.lifetimes] at h ⊢
        exact ih h
    | bot τ ih =>
        intro h
        simp only [BC.Ty.mapOptLifetimes, BC.Ty.lifetimes] at h
        exact absurd h (Finset.notMem_empty x)
    | adt T αs τs ih =>
        intro h
        simp only [BC.Ty.mapOptLifetimes, BC.Ty.lifetimes, Finset.mem_union] at h
        rcases h with h | h
        · simp only [List.mem_toFinset, List.mem_flatMap, List.mem_map] at h
          obtain ⟨_, ⟨a, ha, rfl⟩, hm⟩ := h
          refine hmono (fun y hy => ?_) (hv a (by simpa [BC.LftVar.freeLifetimes] using hm))
          simp only [BC.Ty.lifetimes, Finset.mem_union, List.mem_toFinset,
            List.mem_flatMap]
          exact Or.inl ⟨a, ha, by simpa [BC.LftVar.freeLifetimes] using hy⟩
        · exact hmono (fun y hy => by simp [BC.Ty.lifetimes, hy]) (hlist τs ih h)
    | cons T n τs υs ihτ ihυ =>
        intro h
        simp only [BC.Ty.mapOptLifetimes, BC.Ty.lifetimes] at h
        exact hmono (fun y hy => by simp [BC.Ty.lifetimes, hy]) (hlist υs ihυ h)
    | fnPtr n C τs τ ihs ih =>
        intro h
        simp only [BC.Ty.mapOptLifetimes, BC.Ty.lifetimes, Finset.mem_union] at h
        rcases h with (h | h) | h
        · exact hmono (fun y hy => by simp [BC.Ty.lifetimes, hy]) (hC C h)
        · exact hmono (fun y hy => by simp [BC.Ty.lifetimes, hy]) (hlist τs ihs h)
        · exact hmono (fun y hy => by simp [BC.Ty.lifetimes, hy]) (ih h)
    | ifThenElse s τ₀ τ₁ ih₀ ih₁ =>
        intro h
        simp only [BC.Ty.mapOptLifetimes, BC.Ty.lifetimes, Finset.mem_union] at h
        rcases h with h | h
        · exact hmono (fun y hy => by simp [BC.Ty.lifetimes, hy]) (ih₀ h)
        · exact hmono (fun y hy => by simp [BC.Ty.lifetimes, hy]) (ih₁ h)
    | variants T τs V _ ihV =>
        intro h
        rw [BC.Ty.mapOptLifetimes_variants, BC.Ty.mem_lifetimes_variants] at h
        obtain ⟨υs', hm', υ', hυ', hx⟩ := h
        obtain ⟨υs, hm, rfl⟩ := Variants.some_mem_map_optMap.mp hm'
        obtain ⟨υ, hυ, rfl⟩ := List.mem_map.mp hυ'
        exact hmono (fun y hy => BC.Ty.mem_lifetimes_variants.mpr ⟨υs, hm, υ, hυ, hy⟩)
          (ihV υs hm υ hυ hx)
  exact key τ h

/-- The lifetimes of `replace_dead(E, γ, τ)` are `γ` and the lifetimes of `τ` which are
    not dead in `E`. -/
theorem lifetimes_replaceDead {E : BC.LftCtx} {γ x : BC.Lifetime} {τ : BC.Ty}
    (h : x ∈ (BC.Ty.replaceDead E γ τ).lifetimes) :
    x = γ ∨ (x ∈ τ.lifetimes ∧ ¬ BC.LftDead E (some x)) := by
  rcases lifetimes_mapOpt_preimage τ h with h | ⟨y, hy, hgy⟩
  · simp only [BC.LftCtx.replaceDead, ite_eq_left (BC.LftDead.emptyDead rfl), Option.some.injEq] at h
    exact Or.inl h.symm
  · by_cases hd : BC.LftDead E (some y)
    · simp only [BC.LftCtx.replaceDead, ite_eq_left hd, Option.some.injEq] at hgy
      exact Or.inl hgy.symm
    · simp only [BC.LftCtx.replaceDead, ite_eq_right hd, Option.some.injEq] at hgy
      subst hgy
      exact Or.inr ⟨hy, hd⟩

/-- A lifetime of `τ` which is not dead in `E` occurs in `replace_dead(E, γ, τ)`. -/
theorem mem_lifetimes_replaceDead {E : BC.LftCtx} {γ x : BC.Lifetime} {τ : BC.Ty}
    (hx : x ∈ τ.lifetimes) (hd : ¬ BC.LftDead E (some x)) :
    x ∈ (BC.Ty.replaceDead E γ τ).lifetimes :=
  mem_lifetimes_mapOpt_of_fix (by simp [BC.LftCtx.replaceDead, hd]) τ hx

/-- **`replace_dead` along a lifetime map.** The image by `m` of
    `replace_dead(E, γ₀, u)` is `replace_dead(E', γ, u)` when `m` sends `γ₀` to `γ` and
    agrees with the replacement on the lifetimes of `u`. -/
theorem replaceDead_mapOpt_eq {E E' : BC.LftCtx} {γ₀ γ : BC.Lifetime}
    {m : Option BC.Lifetime → Option BC.Lifetime} (u : BC.Ty)
    (hγ₀ : m (some γ₀) = some γ)
    (hu : ∀ x ∈ u.fullLifetimes, m (E.replaceDead γ₀ (some x)) = E'.replaceDead γ (some x)) :
    (BC.Ty.replaceDead E γ₀ u).mapOptLifetimes m = BC.Ty.replaceDead E' γ u := by
  simp only [BC.Ty.replaceDead]
  rw [BC.Ty.mapOptLifetimes_comp]
  refine BC.Ty.mapOptLifetimes_congr ?_ u hu
  simp only [BC.LftCtx.replaceDead, ite_eq_left (BC.LftDead.emptyDead rfl), hγ₀]

/-- Ending in `K` before replacing the dead lifetimes of `Ξ` changes nothing when
    every lifetime dead in `K` is dead in `Ξ`. -/
theorem replaceDead_endDead_of {K Ξ : BC.LftCtx} {γ : BC.Lifetime}
    (h : ∀ a, BC.LftDead K a → BC.LftDead Ξ a) (u : BC.Ty) :
    BC.Ty.replaceDead Ξ γ (u.endDeadLifetimes K) = BC.Ty.replaceDead Ξ γ u := by
  have hc : ∀ α : Option BC.Lifetime, (fun α => α) (Ξ.replaceDead γ α) =
      Ξ.replaceDead γ ((fun α => if BC.LftDead K α then none else α) α) := by
    intro α
    by_cases hd : BC.LftDead K α
    · simp only [ite_eq_left hd, BC.LftCtx.replaceDead, ite_eq_left (BC.LftDead.emptyDead rfl), ite_eq_left (h α hd)]
    · simp only [ite_eq_right hd]
  have key := BC.Ty.mapOptLifetimesNoLayout_mapOpt
    (g₁ := fun α => if BC.LftDead K α then none else α) (g₂ := fun α => α)
    (h := Ξ.replaceDead γ) hc u
  rw [BC.Ty.mapOptLifetimesNoLayout_id] at key
  simp only [BC.Ty.replaceDead, BC.Ty.endDeadLifetimes]
  exact key.symm

end BorrowCheck.BC

end
