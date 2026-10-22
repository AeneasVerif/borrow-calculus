/-
  BorrowCheck.BC.Proofs.CallableShape — `callable` (`Value.Callable`)
  ignores lifetimes: it is preserved by any map of the optional free lifetimes and
  by any change of the lifetime context (`reports/gamma-callable.md`, § 4).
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
    {x : Value} (hx : ∀ a ∈ x.allLifetimes, a ∉ ηs) :
    (x.mapOptLifetimes g).openBody (βs.map some) =
      (x.openBody (ηs.map some)).mapOptLifetimes g' := by
  rw [Value.openBody, Value.openBody, Value.mapOptLifetimes_openLft, hmap,
    Value.mapOptLifetimes_congr h0 x (fun a ha => hg' a (hx a ha))]

/-- **`callable` ignores lifetimes**: it is preserved by any map of the
    optional free lifetimes. -/
theorem Value.Callable.mapOpt {D : DeclCtx} {Δ : TyVarCtx} {τ : Value}
    (h : τ.Callable D Δ) :
    ∀ (g : Option Lifetime → Option Lifetime),
      (τ.mapOptLifetimes g).Callable D Δ := by
  induction h with
  | lit he =>
    subst he
    intro g
    simp only [Value.mapOptLifetimes]
    exact .lit rfl
  | var he hv =>
    subst he
    intro g
    simp only [Value.mapOptLifetimes]
    exact .var rfl hv
  | tuple he _ ih =>
    subst he
    intro g
    simp only [Value.mapOptLifetimes]
    exact .tuple rfl (fun i hi => by
      simpa only [List.getElem_map] using ih i (by simpa using hi) g)
  | @mutBorrow v α τ_p τ_c he _ _ ihp ihc =>
    subst he
    intro g
    have he' : (Value.mutBorrow (LftVar.ofOpt α) τ_p τ_c).mapOptLifetimes g =
        .mutBorrow (LftVar.ofOpt (g α)) (τ_p.mapOptLifetimes g) (τ_c.mapOptLifetimes g) := by
      simp only [Value.mapOptLifetimes, LftVar.mapFree_ofOpt]
    exact .mutBorrow (by simpa only [LftVar.monadLift_eq_ofOpt] using he') (ihp g) (ihc g)
  | @shrBorrow v α τ he _ ih =>
    subst he
    intro g
    have he' : (Value.shrBorrow (LftVar.ofOpt α) τ).mapOptLifetimes g =
        .shrBorrow (LftVar.ofOpt (g α)) (τ.mapOptLifetimes g) := by
      simp only [Value.mapOptLifetimes, LftVar.mapFree_ofOpt]
    exact .shrBorrow (by simpa only [LftVar.monadLift_eq_ofOpt] using he') (ih g)
  | box he _ ih =>
    subst he
    intro g
    simp only [Value.mapOptLifetimes]
    exact .box rfl (ih g)
  | @adt v T T_d αs τs he hd hc _ ih =>
    subst he
    intro g
    have he' : (Value.adt T (αs.map LftVar.ofOpt) τs).mapOptLifetimes g =
        .adt T ((αs.map g).map LftVar.ofOpt) (τs.map (Value.mapOptLifetimes g)) := by
      simp only [Value.mapOptLifetimes, List.map_map, Function.comp_def, LftVar.mapFree_ofOpt]
    refine .adt he' hd hc (fun j hj => ?_)
    have hj' : j < τs.length := by simpa using hj
    simpa only [List.getElem_map] using ih j hj' g
  | cons he _ ih =>
    subst he
    intro g
    simp only [Value.mapOptLifetimes]
    exact .cons rfl (fun k hk => by
      simpa only [List.getElem_map] using ih k (by simpa using hk) g)
  | @fnPtr v n C τs τ βs he hfr _ _ ihs ih =>
    subst he
    intro g
    obtain ⟨βs', hfr'⟩ :=
      Fresh.exists ((Value.fnPtr n C τs τ).mapOptLifetimes g).allLifetimes n
    obtain ⟨g', h0, hg', hmap⟩ :=
      Lifetime.exists_mapOpt_list_of_nodup hfr.2.1 (hfr.1.trans hfr'.1.symm) g
    have hnot : ∀ a ∈ (Value.fnPtr n C τs τ).allLifetimes, a ∉ βs :=
      fun a ha hβ => hfr.not_mem hβ ha
    have hcomp : ∀ x ∈ τs, ∀ a ∈ x.allLifetimes, a ∈ (Value.fnPtr n C τs τ).allLifetimes := by
      intro x hx a ha
      simp only [Value.allLifetimes, Finset.mem_union]
      exact Or.inl (Or.inr (Values.mem_foldl_allLifetimes hx ha))
    have hret : ∀ a ∈ τ.allLifetimes, a ∈ (Value.fnPtr n C τs τ).allLifetimes := by
      intro a ha
      simp only [Value.allLifetimes, Finset.mem_union]
      exact Or.inr ha
    simp only [Value.mapOptLifetimes] at hfr' ⊢
    refine .fnPtr (βs := βs') rfl hfr' (fun k hk => ?_) ?_
    · have hk' : k < τs.length := by simpa using hk
      simp only [List.getElem_map]
      rw [Value.mapOpt_openBody_of_not_mem h0 hg' hmap
        (fun a ha => hnot a (hcomp _ (List.getElem_mem hk') a ha))]
      exact ihs k hk' g'
    · rw [Value.mapOpt_openBody_of_not_mem h0 hg' hmap (fun a ha => hnot a (hret a ha))]
      exact ih g'

/-- `callable` is preserved by renaming the free lifetimes along any map. -/
theorem Value.Callable.substLifetimesMap {D : DeclCtx} {Δ : TyVarCtx}
    {τ : Value} (h : τ.Callable D Δ) (σ : Lifetime → Lifetime) :
    (τ.substLifetimes σ).Callable D Δ := by
  rw [Value.substLifetimes_eq_mapOpt]
  exact h.mapOpt _

/-- The `callable` premise of Subtype-Adt / SharedSubtype-Adt, with the two
    argument lists swapped. -/
theorem Value.Callable.adtArgs_symm {D : DeclCtx} {Δ : TyVarCtx}
    {T_d : TypeDecl} {τs τs' : List Value} (hlenτ : τs.length = τs'.length)
    (h : ∀ j (hj : j < τs.length), T_d.callable[j]? = some true →
      τs[j].Callable D Δ ∧ τs'[j].Callable D Δ) :
    ∀ j (hj : j < τs'.length), T_d.callable[j]? = some true →
      τs'[j].Callable D Δ ∧ τs[j].Callable D Δ :=
  fun j hj hcj => (h j (hlenτ ▸ hj) hcj).symm

/-- Mapping the optional lifetimes by the identity. -/
theorem Value.mapOptLifetimes_id' (x : Value) : x.mapOptLifetimes (fun a => a) = x := by
  have := Value.substLifetimes_eq_mapOpt id x
  rw [Value.substLifetimes_id, Option.map_id] at this
  exact this.symm

/-- The opened components of a `callable` function pointer are
    `callable`, at every choice of opening lifetimes and in every context. -/
theorem Value.Callable.fnPtr_open {D : DeclCtx} {Δ : TyVarCtx}
    {C : List LftVarConstraint} {τs : List Value} {τ : Value}
    (h : (Value.fnPtr n C τs τ).Callable D Δ) {βs : List Lifetime}
    (hβ : βs.length = n) :
    (∀ k (hk : k < τs.length), (τs[k].openBody (βs.map some)).Callable D Δ) ∧
      (τ.openBody (βs.map some)).Callable D Δ := by
  cases h with
  | @fnPtr _ n₀ C₀ τs₀ τ₀ βs₀ he hfr hs ht =>
    simp only [Value.fnPtr.injEq] at he
    obtain ⟨h1, h2, h3, h4⟩ := he
    subst n₀ C₀ τs₀ τ₀
    obtain ⟨g', h0, hg', hmap⟩ :=
      Lifetime.exists_mapOpt_list_of_nodup hfr.2.1 (hfr.1.trans hβ.symm) (fun a => a)
    have hnot : ∀ a ∈ (Value.fnPtr n C τs τ).allLifetimes, a ∉ βs₀ :=
      fun a ha hβ₀ => hfr.not_mem hβ₀ ha
    have key : ∀ x : Value, (∀ a ∈ x.allLifetimes, a ∈ (Value.fnPtr n C τs τ).allLifetimes) →
        x.openBody (βs.map some) = (x.openBody (βs₀.map some)).mapOptLifetimes g' := by
      intro x hx
      have := Value.mapOpt_openBody_of_not_mem (g := fun a => a) h0 hg' hmap
        (fun a ha => hnot a (hx a ha))
      rwa [Value.mapOptLifetimes_id'] at this
    refine ⟨fun k hk => ?_, ?_⟩
    · rw [key τs[k] (fun a ha => by
        simp only [Value.allLifetimes, Finset.mem_union]
        exact Or.inl (Or.inr (Values.mem_foldl_allLifetimes (List.getElem_mem hk) ha)))]
      exact Value.Callable.mapOpt (hs k hk) g'
    · rw [key τ (fun a ha => by
        simp only [Value.allLifetimes, Finset.mem_union]
        exact Or.inr ha)]
      exact Value.Callable.mapOpt ht g'
  | lit he => cases he
  | var he => cases he
  | tuple he => cases he
  | mutBorrow he => cases he
  | shrBorrow he => cases he
  | box he => cases he
  | adt he => cases he
  | cons he => cases he

/-- A function pointer whose opened components are `callable` at every
    choice of opening lifetimes is `callable`. -/
theorem Value.Callable.fnPtr_of_open {D : DeclCtx} {Δ : TyVarCtx} {n : Nat}
    {C : List LftVarConstraint} {τs : List Value} {τ : Value}
    (h : ∀ βs : List Lifetime, βs.length = n →
      (∀ k (hk : k < τs.length), (τs[k].openBody (βs.map some)).Callable D Δ) ∧
        (τ.openBody (βs.map some)).Callable D Δ) :
    (Value.fnPtr n C τs τ).Callable D Δ := by
  obtain ⟨βs, hfr⟩ := Fresh.exists (Value.fnPtr n C τs τ).allLifetimes n
  obtain ⟨hs, ht⟩ := h βs hfr.1
  exact .fnPtr rfl hfr hs ht

end BorrowCheck.BC

end
