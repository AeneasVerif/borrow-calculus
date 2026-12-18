module

public import BorrowCheck.BC.Subtyping
public import BorrowCheck.BC.Proofs.SubstDeclSyntax

@[expose] public section

/-!
# The replacement of the dead lifetimes (`replace_dead(Γ, γ, ·)`, `Ty.replaceDead`)

Basic facts about `LftCtx.substDead` and its homomorphic extension to types
(`Ty.mapOptLifetimes`), used by the function-pointer rules of subtyping
(`SubtypeM.fnPtr`, `SubtypeM.fnPtr`).
-/

namespace BorrowCheck.BC

/-! ### Lifetime maps (moved from `OpenClose`, `LftMapTransport`) -/

/-- Mapping the free part of a lifetime without bound part. -/
@[simp] theorem LftVar.mapFree_ofOpt (g : Option Lifetime → Option Lifetime) (a : Option Lifetime) :
    LftVar.mapFree g (LftVar.ofOpt a) = LftVar.ofOpt (g a) := by
  rcases a with _ | a
  · rfl
  · rfl

/-- Mapping the free part of a lifetime twice composes the maps. -/
@[simp] theorem LftVar.mapFree_mapFree (g₁ g₂ : Option Lifetime → Option Lifetime)
    (α : Option LftVar) :
    LftVar.mapFree g₂ (LftVar.mapFree g₁ α) = LftVar.mapFree (g₂ ∘ g₁) α := by
  rcases α with _ | (a | b)
  · exact LftVar.mapFree_ofOpt g₂ _
  · exact LftVar.mapFree_ofOpt g₂ _
  · rfl

/-- Maps on the free lifetimes of constraints compose. -/
theorem LftVarConstraint.mapFree_comp (g₁ g₂ : Option Lifetime → Option Lifetime)
    (C : List LftVarConstraint) :
    LftVarConstraint.mapFree g₂ (LftVarConstraint.mapFree g₁ C) =
      LftVarConstraint.mapFree (fun α => g₂ (g₁ α)) C := by
  simp only [LftVarConstraint.mapFree, List.map_map, Function.comp_def, LftVar.mapFree_mapFree]

/-- Lifetime maps compose. -/
theorem Ty.mapOptLifetimes_comp (g₁ g₂ : Option Lifetime → Option Lifetime) :
    ∀ τ : Ty, (τ.mapOptLifetimes g₁).mapOptLifetimes g₂ =
      τ.mapOptLifetimes (fun α => g₂ (g₁ α)) := by
  intro τ
  induction τ using Ty.induct with
  | lit | var | symbolic => simp only [Ty.mapOptLifetimes]
  | tuple τs ih =>
      simp only [Ty.mapOptLifetimes, List.map_map]
      exact congrArg _ (List.map_congr_left ih)
  | mutBorrow α τ_p τ_c ihp ihc => simp only [Ty.mapOptLifetimes, LftVar.mapFree_mapFree,
      Function.comp_def, ihp, ihc]
  | shrBorrow α τ ih | mutLoan α τ ih | shrLoan α τ ih =>
      simp only [Ty.mapOptLifetimes, LftVar.mapFree_mapFree, Function.comp_def, ih]
  | box τ ih | bot τ ih => simp only [Ty.mapOptLifetimes, ih]
  | resLoan α p c β f ihp ihc ihf => simp only [Ty.mapOptLifetimes, LftVar.mapFree_mapFree,
      Function.comp_def, ihp, ihc, ihf]
  | resBorrow α p β f ihp ihf => simp only [Ty.mapOptLifetimes, LftVar.mapFree_mapFree, Function.comp_def, ihp, ihf]
  | adt T αs τs ih =>
      simp only [Ty.mapOptLifetimes, List.map_map, Function.comp_def, LftVar.mapFree_mapFree]
      rw [List.map_congr_left ih]
  | cons T n τs υs ihτ ihυ =>
      simp only [Ty.mapOptLifetimes, List.map_map, Function.comp_def]
      rw [List.map_congr_left ihτ, List.map_congr_left ihυ]
  | fnPtr n C τs τ ihs ih =>
      simp only [Ty.mapOptLifetimes, List.map_map, Function.comp_def, ih,
        LftVarConstraint.mapFree_comp]
      rw [List.map_congr_left ihs]
  | ifThenElse s τ₀ τ₁ ih₀ ih₁ => simp only [Ty.mapOptLifetimes, ih₀, ih₁]
  | variants T τs V ihτ ihV =>
      simp only [Ty.mapOptLifetimes_variants]
      rw [Variants.map_optMap_map]
      congr 1
      · simp only [List.map_map, Function.comp_def]
        exact List.map_congr_left ihτ
      · exact Variants.map_optMap_congr fun υs hυs => List.map_congr_left (ihV υs hυs)

/-- Mapping the free part of a lifetime by the option lift of a renaming is
    renaming it. -/
@[simp] theorem LftVar.mapFree_map (σ : Lifetime → Lifetime) (α : Option LftVar) :
    LftVar.mapFree (Option.map σ) α = α.map (LftVar.rename σ) := by
  rcases α with _ | (a | b)
  · rfl
  · rfl
  · rfl

/-- A lifetime renaming is the lifetime map of its option lift. -/
theorem Ty.substLifetimes_eq_mapOpt (σ : Lifetime → Lifetime) :
    ∀ τ : Ty, τ.substLifetimes σ = τ.mapOptLifetimes (Option.map σ) := by
  intro τ
  induction τ using Ty.induct with
  | lit => simp only [Ty.substLifetimes, Ty.mapOptLifetimes]
  | var => simp only [Ty.substLifetimes, Ty.mapOptLifetimes]
  | tuple τs ih =>
      simp only [Ty.substLifetimes, Ty.mapOptLifetimes]
      rw [List.map_congr_left ih]
  | mutBorrow α p c ihp ihc =>
      simp only [Ty.substLifetimes, Ty.mapOptLifetimes, ihp, ihc, LftVar.mapFree_map]
  | shrBorrow α τ ih =>
      simp only [Ty.substLifetimes, Ty.mapOptLifetimes, ih, LftVar.mapFree_map]
  | mutLoan α τ ih =>
      simp only [Ty.substLifetimes, Ty.mapOptLifetimes, ih, LftVar.mapFree_map]
  | shrLoan α τ ih =>
      simp only [Ty.substLifetimes, Ty.mapOptLifetimes, ih, LftVar.mapFree_map]
  | resLoan α p c β f ihp ihc ihf =>
      simp only [Ty.substLifetimes, Ty.mapOptLifetimes, ihp, ihc, ihf, LftVar.mapFree_map]
  | resBorrow α p β f ihp ihf =>
      simp only [Ty.substLifetimes, Ty.mapOptLifetimes, ihp, ihf, LftVar.mapFree_map]
  | box τ ih => simp only [Ty.substLifetimes, Ty.mapOptLifetimes, ih]
  | adt T αs τs ih =>
      simp only [Ty.substLifetimes, Ty.mapOptLifetimes]
      rw [show LftVar.mapFree (Option.map σ) = Option.map (LftVar.rename σ) from
        funext (LftVar.mapFree_map σ), List.map_congr_left ih]
  | cons T n τs υs iht ihυ =>
      simp only [Ty.substLifetimes, Ty.mapOptLifetimes]
      rw [List.map_congr_left iht, List.map_congr_left ihυ]
  | bot τ ih => simp only [Ty.substLifetimes, Ty.mapOptLifetimes, ih]
  | fnPtr n C τs τ ihs ih =>
      simp only [Ty.substLifetimes, Ty.mapOptLifetimes, ih, LftVarConstraint.mapFree,
        LftVar.mapFree_map]
      rw [List.map_congr_left ihs]
  | symbolic => simp only [Ty.substLifetimes, Ty.mapOptLifetimes]
  | ifThenElse s τ₀ τ₁ ih₀ ih₁ =>
      simp only [Ty.substLifetimes, Ty.mapOptLifetimes, ih₀, ih₁]
  | variants T τs V ihτ ihV =>
      simp only [Ty.substLifetimes_variants, Ty.mapOptLifetimes_variants]
      rw [List.map_congr_left ihτ,
        Variants.map_optMap_congr fun υs hυs => List.map_congr_left (ihV υs hυs)]


/-- Inverting a lifetime map whose result is a function pointer. -/
theorem Ty.mapOptLifetimes_eq_fnPtr {g : Option Lifetime → Option Lifetime} {v : Ty}
    {n : Nat} {C : List LftVarConstraint} {τs : List Ty} {τ : Ty}
    (h : v.mapOptLifetimes g = .fnPtr n C τs τ) :
    ∃ C₀ τs₀ τ₀, v = .fnPtr n C₀ τs₀ τ₀ ∧ LftVarConstraint.mapFree g C₀ = C ∧
      τs₀.map (Ty.mapOptLifetimes g) = τs ∧ τ₀.mapOptLifetimes g = τ := by
  cases v with
  | fnPtr n₀ C₀ τs₀ τ₀ =>
    simp only [Ty.mapOptLifetimes, Ty.fnPtr.injEq] at h
    obtain ⟨rfl, hC, hτs, hτ⟩ := h
    exact ⟨C₀, τs₀, τ₀, rfl, hC, hτs, hτ⟩
  | _ => simp [Ty.mapOptLifetimes] at h

/-- The source of a lifetime map onto a function pointer is a function pointer. -/
theorem Ty.eq_fnPtr_of_mapOptLifetimes {g : Option Lifetime → Option Lifetime} {v : Ty}
    {n : Nat} {C : List LftVarConstraint} {τs : List Ty} {τ : Ty}
    (h : v.mapOptLifetimes g = .fnPtr n C τs τ) :
    ∃ C₀ τs₀ τ₀, v = .fnPtr n C₀ τs₀ τ₀ := by
  obtain ⟨C₀, τs₀, τ₀, hv, -⟩ := Ty.mapOptLifetimes_eq_fnPtr h
  exact ⟨C₀, τs₀, τ₀, hv⟩

/-! ### Local closure under lifetime maps (moved from `LftMapTransport`) -/

/-- Mapping the free part of an optional lifetime keeps it locally closed. -/
theorem LftVar.LC_mapFree (g : Option Lifetime → Option Lifetime) {A : List Nat} :
    ∀ {α : Option LftVar}, LftVar.ClosedIn A α → LftVar.ClosedIn A (LftVar.mapFree g α)
  | none, _ => LftVar.LC_ofOpt A (g none)
  | some (.free α), _ => LftVar.LC_ofOpt A (g (some α))
  | some (.bound _), h => h

/-- Lifetime maps keep a type locally closed: they leave bound lifetimes
    unchanged. -/
theorem Ty.LC_mapOptLifetimes (g : Option Lifetime → Option Lifetime) :
    ∀ (τ : Ty) {A : List Nat}, τ.ClosedIn A → (τ.mapOptLifetimes g).ClosedIn A := by
  intro τ
  induction τ using Ty.induct with
  | lit _ => intro A h; simpa only [Ty.mapOptLifetimes] using h
  | var _ => intro A h; simpa only [Ty.mapOptLifetimes] using h
  | tuple τs ih =>
      intro A h
      simp only [Ty.ClosedIn, Ty.mapOptLifetimes, Tys.LC_iff, List.mem_map] at h ⊢
      rintro _ ⟨τ, hτ, rfl⟩
      exact ih τ hτ (h τ hτ)
  | mutBorrow _ _ _ ihp ihc =>
      intro A h
      simp only [Ty.ClosedIn, Ty.mapOptLifetimes] at h ⊢
      exact ⟨LftVar.LC_mapFree g h.1, ihp h.2.1, ihc h.2.2⟩
  | shrBorrow _ _ ih =>
      intro A h
      simp only [Ty.ClosedIn, Ty.mapOptLifetimes] at h ⊢
      exact ⟨LftVar.LC_mapFree g h.1, ih h.2⟩
  | mutLoan _ _ ih =>
      intro A h
      simp only [Ty.ClosedIn, Ty.mapOptLifetimes] at h ⊢
      exact ⟨LftVar.LC_mapFree g h.1, ih h.2⟩
  | shrLoan _ _ ih =>
      intro A h
      simp only [Ty.ClosedIn, Ty.mapOptLifetimes] at h ⊢
      exact ⟨LftVar.LC_mapFree g h.1, ih h.2⟩
  | resLoan _ _ _ _ _ ihp ihc ihf =>
      intro A h
      simp only [Ty.ClosedIn, Ty.mapOptLifetimes] at h ⊢
      exact ⟨LftVar.LC_mapFree g h.1, ihp h.2.1, ihc h.2.2.1, LftVar.LC_mapFree g h.2.2.2.1,
        ihf h.2.2.2.2⟩
  | resBorrow _ _ _ _ ihp ihf =>
      intro A h
      simp only [Ty.ClosedIn, Ty.mapOptLifetimes] at h ⊢
      exact ⟨LftVar.LC_mapFree g h.1, ihp h.2.1, LftVar.LC_mapFree g h.2.2.1, ihf h.2.2.2⟩
  | box _ ih =>
      intro A h
      simp only [Ty.ClosedIn, Ty.mapOptLifetimes] at h ⊢
      exact ih h
  | adt _ αs τs ih =>
      intro A h
      simp only [Ty.ClosedIn, Ty.mapOptLifetimes, Tys.LC_iff, List.mem_map] at h ⊢
      refine ⟨?_, ?_⟩
      · rintro _ ⟨α, hα, rfl⟩
        exact LftVar.LC_mapFree g (h.1 α hα)
      · rintro _ ⟨τ, hτ, rfl⟩
        exact ih τ hτ (h.2 τ hτ)
  | cons _ _ τs υs ihτ ihυ =>
      intro A h
      simp only [Ty.ClosedIn, Ty.mapOptLifetimes, Tys.LC_iff, List.mem_map] at h ⊢
      refine ⟨?_, ?_⟩
      · rintro _ ⟨τ, hτ, rfl⟩
        exact ihτ τ hτ (h.1 τ hτ)
      · rintro _ ⟨υ, hυ, rfl⟩
        exact ihυ υ hυ (h.2 υ hυ)
  | bot _ ih =>
      intro A h
      simp only [Ty.ClosedIn, Ty.mapOptLifetimes] at h ⊢
      exact ih h
  | fnPtr _ C τs τ ihs ih =>
      intro A h
      simp only [Ty.ClosedIn, Ty.mapOptLifetimes, LftVarConstraint.mapFree, Tys.LC_iff,
        List.mem_map] at h ⊢
      refine ⟨?_, ?_, ih h.2.2⟩
      · rintro _ ⟨c, hc, rfl⟩
        exact ⟨LftVar.LC_mapFree g (h.1 c hc).1, LftVar.LC_mapFree g (h.1 c hc).2⟩
      · rintro _ ⟨τ', hτ', rfl⟩
        exact ihs τ' hτ' (h.2.1 τ' hτ')
  | symbolic _ _ => intro A h; simpa only [Ty.mapOptLifetimes] using h
  | ifThenElse _ _ _ ih₀ ih₁ =>
      intro A h
      simp only [Ty.ClosedIn, Ty.mapOptLifetimes] at h ⊢
      exact ⟨ih₀ h.1, ih₁ h.2⟩
  | variants _ τs V ihτ ihV =>
      intro A h
      simp only [Ty.ClosedIn, Ty.mapOptLifetimes_variants, Tys.LC_iff, Variants.LC_iff] at h ⊢
      rw [Variants.forall_mem_map_optMap]
      refine ⟨?_, fun υs hυs υ hυ => ihV υs hυs υ hυ (h.2 υs hυs υ hυ)⟩
      simp only [List.mem_map]
      rintro _ ⟨τ, hτ, rfl⟩
      exact ihτ τ hτ (h.1 τ hτ)

/-- Converse of `LftVar.LC_mapFree`: free and absent lifetimes are always
    locally closed, and bound ones are left unchanged by the map. -/
theorem LftVar.LC_of_mapFree (g : Option Lifetime → Option Lifetime) {A : List Nat}
    {α : Option LftVar} (h : LftVar.ClosedIn A (LftVar.mapFree g α)) : LftVar.ClosedIn A α := by
  rcases α with _ | (a | b)
  · trivial
  · trivial
  · exact h

/-- Converse of `Ty.LC_mapOptLifetimes`. -/
theorem Ty.LC_of_mapOptLifetimes (g : Option Lifetime → Option Lifetime) :
    ∀ (τ : Ty) {A : List Nat}, (τ.mapOptLifetimes g).ClosedIn A → τ.ClosedIn A := by
  intro τ
  induction τ using Ty.induct with
  | lit _ => intro A h; simpa only [Ty.mapOptLifetimes] using h
  | var _ => intro A h; simpa only [Ty.mapOptLifetimes] using h
  | tuple τs ih =>
      intro A h
      simp only [Ty.ClosedIn, Ty.mapOptLifetimes, Tys.LC_iff, List.mem_map] at h ⊢
      intro τ hτ
      exact ih τ hτ (h _ ⟨τ, hτ, rfl⟩)
  | mutBorrow _ _ _ ihp ihc =>
      intro A h
      simp only [Ty.ClosedIn, Ty.mapOptLifetimes] at h ⊢
      exact ⟨LftVar.LC_of_mapFree g h.1, ihp h.2.1, ihc h.2.2⟩
  | shrBorrow _ _ ih =>
      intro A h
      simp only [Ty.ClosedIn, Ty.mapOptLifetimes] at h ⊢
      exact ⟨LftVar.LC_of_mapFree g h.1, ih h.2⟩
  | mutLoan _ _ ih =>
      intro A h
      simp only [Ty.ClosedIn, Ty.mapOptLifetimes] at h ⊢
      exact ⟨LftVar.LC_of_mapFree g h.1, ih h.2⟩
  | shrLoan _ _ ih =>
      intro A h
      simp only [Ty.ClosedIn, Ty.mapOptLifetimes] at h ⊢
      exact ⟨LftVar.LC_of_mapFree g h.1, ih h.2⟩
  | resLoan _ _ _ _ _ ihp ihc ihf =>
      intro A h
      simp only [Ty.ClosedIn, Ty.mapOptLifetimes] at h ⊢
      exact ⟨LftVar.LC_of_mapFree g h.1, ihp h.2.1, ihc h.2.2.1,
        LftVar.LC_of_mapFree g h.2.2.2.1, ihf h.2.2.2.2⟩
  | resBorrow _ _ _ _ ihp ihf =>
      intro A h
      simp only [Ty.ClosedIn, Ty.mapOptLifetimes] at h ⊢
      exact ⟨LftVar.LC_of_mapFree g h.1, ihp h.2.1, LftVar.LC_of_mapFree g h.2.2.1,
        ihf h.2.2.2⟩
  | box _ ih =>
      intro A h
      simp only [Ty.ClosedIn, Ty.mapOptLifetimes] at h ⊢
      exact ih h
  | adt _ αs τs ih =>
      intro A h
      simp only [Ty.ClosedIn, Ty.mapOptLifetimes, Tys.LC_iff, List.mem_map] at h ⊢
      refine ⟨fun α hα => LftVar.LC_of_mapFree g (h.1 _ ⟨α, hα, rfl⟩), ?_⟩
      intro τ hτ
      exact ih τ hτ (h.2 _ ⟨τ, hτ, rfl⟩)
  | cons _ _ τs υs ihτ ihυ =>
      intro A h
      simp only [Ty.ClosedIn, Ty.mapOptLifetimes, Tys.LC_iff, List.mem_map] at h ⊢
      refine ⟨fun τ hτ => ihτ τ hτ (h.1 _ ⟨τ, hτ, rfl⟩), ?_⟩
      intro υ hυ
      exact ihυ υ hυ (h.2 _ ⟨υ, hυ, rfl⟩)
  | bot _ ih =>
      intro A h
      simp only [Ty.ClosedIn, Ty.mapOptLifetimes] at h ⊢
      exact ih h
  | fnPtr _ C τs τ ihs ih =>
      intro A h
      simp only [Ty.ClosedIn, Ty.mapOptLifetimes, LftVarConstraint.mapFree, Tys.LC_iff,
        List.mem_map] at h ⊢
      refine ⟨?_, fun τ' hτ' => ihs τ' hτ' (h.2.1 _ ⟨τ', hτ', rfl⟩), ih h.2.2⟩
      intro c hc
      have hc' := h.1 _ ⟨c, hc, rfl⟩
      exact ⟨LftVar.LC_of_mapFree g hc'.1, LftVar.LC_of_mapFree g hc'.2⟩
  | symbolic _ _ => intro A h; simpa only [Ty.mapOptLifetimes] using h
  | ifThenElse _ _ _ ih₀ ih₁ =>
      intro A h
      simp only [Ty.ClosedIn, Ty.mapOptLifetimes] at h ⊢
      exact ⟨ih₀ h.1, ih₁ h.2⟩
  | variants _ τs V ihτ ihV =>
      intro A h
      simp only [Ty.ClosedIn, Ty.mapOptLifetimes_variants, Tys.LC_iff, Variants.LC_iff] at h ⊢
      rw [Variants.forall_mem_map_optMap] at h
      refine ⟨fun τ hτ => ihτ τ hτ (h.1 _ (List.mem_map_of_mem hτ)), ?_⟩
      intro υs hυs υ hυ
      exact ihV υs hυs υ hυ (h.2 υs hυs υ hυ)

/-- Lifetime maps neither create nor remove bound lifetimes. -/
theorem Ty.closedIn_mapOptLifetimes_iff (g : Option Lifetime → Option Lifetime) (τ : Ty)
    {A : List Nat} : (τ.mapOptLifetimes g).ClosedIn A ↔ τ.ClosedIn A :=
  ⟨Ty.LC_of_mapOptLifetimes g τ, Ty.LC_mapOptLifetimes g τ⟩

end BorrowCheck.BC
