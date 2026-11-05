/-
  BorrowCheck.BC.Proofs.OpenMap — opening a function-pointer binder at arbitrary
  lifetimes is mapping its opening at distinct fresh lifetimes; well-formedness is
  closedness together with its lifetime-insensitive part, and is preserved by any
  renaming of the free lifetimes. Proof-only.
-/
module

public import BorrowCheck.BC.Proofs.Equivariance

@[expose] public section

namespace BorrowCheck.BC

/-- A map of the optional lifetimes agreeing with `g` outside `ηs` and sending the
    distinct `ηs` to `βs`. -/
theorem Lifetime.exists_mapOpt_list_of_nodup {ηs βs : List Lifetime} (hnd : ηs.Nodup)
    (hlen : ηs.length = βs.length) (g : Option Lifetime → Option Lifetime) :
    ∃ g' : Option Lifetime → Option Lifetime, g' none = g none ∧
      (∀ x, x ∉ ηs → g' (some x) = g (some x)) ∧ (ηs.map some).map g' = βs.map some := by
  classical
  refine ⟨fun α => match α with
      | none => g none
      | some x => if h : x ∈ ηs then
          some (βs[ηs.idxOf x]'(by rw [← hlen]; exact List.idxOf_lt_length_iff.mpr h))
        else g (some x),
    rfl, fun x hx => by simp only [hx, dite_false], ?_⟩
  apply List.ext_getElem (by simp [hlen])
  intro i h₁ h₂
  simp only [List.getElem_map, dif_pos (List.getElem_mem _)]
  congr 1
  have hi : i < ηs.length := by simpa using h₁
  simp only [hnd.idxOf_getElem i hi]

/-- Opening a mapped function-pointer component at arbitrary lifetimes is mapping
    its opening at lifetimes `ηs` not occurring in it. -/
theorem Value.mapOpt_openBody_of_not_mem {g g' : Option Lifetime → Option Lifetime}
    {ηs βs : List Lifetime} (h0 : g' none = g none)
    (hg' : ∀ x, x ∉ ηs → g' (some x) = g (some x))
    (hmap : (ηs.map some).map g' = βs.map some)
    {x : Value} (hx : ∀ a ∈ x.fullLifetimes, a ∉ ηs) :
    (x.mapOptLifetimes g).openBody (βs.map some) =
      (x.openBody (ηs.map some)).mapOptLifetimes g' := by
  rw [Value.openBody, Value.openBody, Value.mapOptLifetimes_openLft, hmap,
    Value.mapOptLifetimes_congr h0 x (fun a ha => hg' a (hx a ha))]

/-- Mapping the optional lifetimes by the identity. -/
theorem Value.mapOptLifetimes_id' (x : Value) : x.mapOptLifetimes (fun a => a) = x := by
  have := Value.substLifetimes_eq_mapOpt id x
  rw [Value.substLifetimes_id, Option.map_id] at this
  exact this.symm

/-- A lifetime of a type whose image under a map of the free lifetimes is free
    (or `∅`) is itself free (or `∅`). -/
theorem LftVar.exists_ofOpt_of_mapFree {g : Option Lifetime → Option Lifetime}
    {α : Option LftVar} {a : Option Lifetime} (h : LftVar.mapFree g α = LftVar.ofOpt a) :
    ∃ b : Option Lifetime, α = LftVar.ofOpt b := by
  match α, h with
  | none, _ => exact ⟨none, rfl⟩
  | some (.free b), _ => exact ⟨some b, rfl⟩
  | some (.bound b), h =>
      rcases a with _ | a
      · simp [LftVar.mapFree, LftVar.ofOpt] at h
      · simp [LftVar.mapFree, LftVar.ofOpt] at h

/-- `LftVar.exists_ofOpt_of_mapFree` for lists. -/
theorem LftVar.exists_map_ofOpt_of_map_mapFree {g : Option Lifetime → Option Lifetime} :
    ∀ {αs : List (Option LftVar)} {αs₀ : List (Option Lifetime)},
      αs.map (LftVar.mapFree g) = αs₀.map LftVar.ofOpt →
      ∃ αs₁ : List (Option Lifetime), αs = αs₁.map LftVar.ofOpt
  | [], _, _ => ⟨[], rfl⟩
  | α :: αs, αs₀, h => by
      cases αs₀ with
      | nil => simp at h
      | cons a αs₀ =>
          simp only [List.map_cons, List.cons.injEq] at h
          obtain ⟨b, rfl⟩ := LftVar.exists_ofOpt_of_mapFree h.1
          obtain ⟨αs₁, rfl⟩ := LftVar.exists_map_ofOpt_of_map_mapFree h.2
          exact ⟨b :: αs₁, rfl⟩

/-- Opening a mapped binder at arbitrary lifetimes is mapping its opening at
    distinct lifetimes `ηs` not occurring in it. -/
theorem Value.openBody_eq_mapOpt_of_fresh {x : Value} {ηs βs : List Lifetime}
    (hnd : ηs.Nodup) (hlen : ηs.length = βs.length) (hx : ∀ a ∈ x.fullLifetimes, a ∉ ηs)
    (g : Option Lifetime → Option Lifetime) :
    ∃ g' : Option Lifetime → Option Lifetime,
      (x.mapOptLifetimes g).openBody (βs.map some) =
        (x.openBody (ηs.map some)).mapOptLifetimes g' := by
  obtain ⟨g', h0, hg', hmap⟩ := Lifetime.exists_mapOpt_list_of_nodup hnd hlen g
  exact ⟨g', Value.mapOpt_openBody_of_not_mem h0 hg' hmap hx⟩

/-- Opening a binder at arbitrary lifetimes is mapping its opening at distinct
    lifetimes `ηs` not occurring in it. -/
theorem Value.openBody_eq_mapOpt_of_fresh' {x : Value} {ηs βs : List Lifetime}
    (hnd : ηs.Nodup) (hlen : ηs.length = βs.length) (hx : ∀ a ∈ x.fullLifetimes, a ∉ ηs) :
    ∃ g' : Option Lifetime → Option Lifetime,
      x.openBody (βs.map some) = (x.openBody (ηs.map some)).mapOptLifetimes g' := by
  obtain ⟨g', h⟩ := Value.openBody_eq_mapOpt_of_fresh hnd hlen hx (fun a => a)
  rw [Value.mapOptLifetimes_id'] at h
  exact ⟨g', h⟩

/-- Well-formedness is closedness together with its lifetime-insensitive part. -/
theorem Value.WellFormed.iff_closed_L {D : DeclCtx} {Δ : TyVarCtx} {τ : Value} :
    τ.WellFormed D Δ ↔ τ.Closed ∧ τ.WellFormedL D Δ :=
  ⟨fun h => ⟨h.closed _, h.toL⟩, fun h => h.2.toWF h.1⟩

/-- Renaming the free lifetimes (along any map) preserves well-formedness. -/
theorem Value.WellFormed.substLifetimes (σ : Lifetime → Lifetime) {D : DeclCtx} {Δ : TyVarCtx}
    {τ : Value} (h : τ.WellFormed D Δ) : (τ.substLifetimes σ).WellFormed D Δ :=
  (h.toLayout.substLifetimes σ).toWF

end BorrowCheck.BC

end
