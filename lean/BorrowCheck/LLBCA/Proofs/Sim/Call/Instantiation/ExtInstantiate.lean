/-
  BorrowCheck.LLBCA.Proofs.Sim.Call.Instantiation.ExtInstantiate — extended subtyping commutes
  with the instantiation of the type variables of a callee.

  A derivation of `𝒟, Δ_d, Γ, Α, m ⊢^∃_μ τ ≤ τ'` maps to one of
  `𝒟, Δ, Γ, Α, m ⊢^∃_μ τ[ty] ≤ τ'[ty]` in the same extended context, for closed types `ty`
  whose lifetimes are not forbidden in `Γ`; outside the `fnptr` mode, the types of the
  forgettable variables must be (plainly) forgettable in a context whose constraints `Γ`
  entails (`LLBCA.ExtForgettable.ofPlain`). The lifetimes are untouched, so every lifetime
  premise carries over; the field types of constructors commute exactly with the
  instantiation (`fieldTypes_subst`). ExtSubtype-FnPtr re-chooses its fresh lifetimes away from
  the lifetimes of `ty`: the premises are instantiated with `replace_dead(Γ, γ, ty)`, the rule
  is applied to `τ[ty']` for a renaming `ty'` of `ty` moving its lifetimes away from the
  context, and the renaming is undone by a collapse (`LLBCA.ExtSubtype.collapses`).
  Proof-only.
-/
module

public import BorrowCheck.LLBCA.Proofs.Sim.Call.Instantiation.TotalSubstitution
public import BorrowCheck.LLBCA.Proofs.ExtSubtyping.OfPlain
public import BorrowCheck.LLBCA.Proofs.ExtSubtyping.Symbols

@[expose] public section

open scoped Classical

namespace BorrowCheck.BC

variable {μ : LLBCA.ExtMode}

/-! ### Instantiating the type variables only -/

theorem optLftVar_map_rename_id (α : Option LftVar) : α.map (LftVar.rename id) = α := by
  rw [LftVar.rename_id_fun, Option.map_id, id]

theorem optLftVars_map_rename_id (αs : List (Option LftVar)) :
    αs.map (fun α => α.map (LftVar.rename id)) = αs := by
  simp only [optLftVar_map_rename_id, List.map_id']

theorem lftVarConstraints_map_rename_id (C : List LftVarConstraint) :
    C.map (fun c => (⟨c.shorter.map (LftVar.rename id), c.longer.map (LftVar.rename id)⟩ :
      LftVarConstraint)) = C := by
  simp only [optLftVar_map_rename_id, List.map_id']

/-- A union over a list is bounded elementwise. -/
theorem foldl_union_bound {f : Value → Value} {g g' : Value → Finset Lifetime}
    {h : Value → Finset String} {T : String → Finset Lifetime} (τs : List Value)
    (ih : ∀ τ ∈ τs, ∀ x ∈ g' (f τ), x ∈ g τ ∨ ∃ a ∈ h τ, x ∈ T a) :
    ∀ x ∈ (τs.map f).foldl (fun acc τ => acc ∪ g' τ) ∅,
      x ∈ τs.foldl (fun acc τ => acc ∪ g τ) ∅ ∨
        ∃ a ∈ τs.foldl (fun acc τ => acc ∪ h τ) ∅, x ∈ T a := by
  intro x hx
  obtain hx | ⟨v, hv, hx⟩ := (mem_foldl_union g' (τs.map f) ∅ x).mp hx
  · exact absurd hx (Finset.notMem_empty x)
  · obtain ⟨w, hw, rfl⟩ := List.mem_map.mp hv
    rcases ih w hw x hx with hx | ⟨a, ha, hx⟩
    · exact Or.inl ((mem_foldl_union g τs ∅ x).mpr (Or.inr ⟨w, hw, hx⟩))
    · exact Or.inr ⟨a, (mem_foldl_union h τs ∅ a).mpr (Or.inr ⟨w, hw, ha⟩), hx⟩

/-- The lifetimes of an instantiated type, outside the layout annotations, are lifetimes of
    the type or of the instantiation of one of its variables. -/
theorem Value.lifetimes_substTy {ty : String → Value} (hcl : ∀ a, (ty a).ClosedIn [])
    (τ : Value) : ∀ x ∈ (τ.subst ⟨id, ty⟩).lifetimes,
      x ∈ τ.lifetimes ∨ ∃ a ∈ τ.typeVars, x ∈ (ty a).lifetimes := by
  have hsh : (⟨id, ty⟩ : Subst).shift = ⟨id, ty⟩ := Subst.shift_eq_of_LC hcl
  induction τ using Value.induct with
  | lit => intro x hx; simp [Value.subst, Value.lifetimes] at hx
  | symbolic => intro x hx; simp [Value.subst, Value.lifetimes] at hx
  | var a =>
      intro x hx
      exact Or.inr ⟨a, by simp [Value.typeVars], by simpa only [Value.subst] using hx⟩
  | bot τ _ => intro x hx; simp [Value.subst, Value.lifetimes] at hx
  | box τ ih =>
      intro x hx
      simp only [Value.subst, Value.lifetimes, Value.typeVars] at hx ⊢
      exact ih x hx
  | mutBorrow α p c ihp ihc =>
      intro x hx
      simp only [Value.subst, Value.lifetimes, Value.typeVars, optLftVar_map_rename_id,
        Finset.mem_union] at hx ⊢
      rcases hx with (hx | hx) | hx
      · exact Or.inl (Or.inl (Or.inl hx))
      · rcases ihp x hx with hx | ⟨a, ha, hx⟩
        · exact Or.inl (Or.inl (Or.inr hx))
        · exact Or.inr ⟨a, Or.inl ha, hx⟩
      · rcases ihc x hx with hx | ⟨a, ha, hx⟩
        · exact Or.inl (Or.inr hx)
        · exact Or.inr ⟨a, Or.inr ha, hx⟩
  | shrBorrow α τ ih =>
      intro x hx
      simp only [Value.subst, Value.lifetimes, Value.typeVars, optLftVar_map_rename_id,
        Finset.mem_union] at hx ⊢
      rcases hx with hx | hx
      · exact Or.inl (Or.inl hx)
      · rcases ih x hx with hx | h
        · exact Or.inl (Or.inr hx)
        · exact Or.inr h
  | mutLoan α τ ih =>
      intro x hx
      simp only [Value.subst, Value.lifetimes, Value.typeVars, optLftVar_map_rename_id,
        Finset.mem_union] at hx ⊢
      rcases hx with hx | hx
      · exact Or.inl (Or.inl hx)
      · rcases ih x hx with hx | h
        · exact Or.inl (Or.inr hx)
        · exact Or.inr h
  | shrLoan α τ ih =>
      intro x hx
      simp only [Value.subst, Value.lifetimes, Value.typeVars, optLftVar_map_rename_id,
        Finset.mem_union] at hx ⊢
      rcases hx with hx | hx
      · exact Or.inl (Or.inl hx)
      · rcases ih x hx with hx | h
        · exact Or.inl (Or.inr hx)
        · exact Or.inr h
  | resBorrow α p β f ihp ihf =>
      intro x hx
      simp only [Value.subst, Value.lifetimes, Value.typeVars, optLftVar_map_rename_id,
        Finset.mem_union] at hx ⊢
      rcases hx with ((hx | hx) | hx) | hx
      · exact Or.inl (Or.inl (Or.inl (Or.inl hx)))
      · rcases ihp x hx with hx | ⟨a, ha, hx⟩
        · exact Or.inl (Or.inl (Or.inl (Or.inr hx)))
        · exact Or.inr ⟨a, Or.inl ha, hx⟩
      · exact Or.inl (Or.inl (Or.inr hx))
      · rcases ihf x hx with hx | ⟨a, ha, hx⟩
        · exact Or.inl (Or.inr hx)
        · exact Or.inr ⟨a, Or.inr ha, hx⟩
  | resLoan α p c β f ihp ihc ihf =>
      intro x hx
      simp only [Value.subst, Value.lifetimes, Value.typeVars, optLftVar_map_rename_id,
        Finset.mem_union] at hx ⊢
      rcases hx with (((hx | hx) | hx) | hx) | hx
      · exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl hx))))
      · rcases ihp x hx with hx | ⟨a, ha, hx⟩
        · exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hx))))
        · exact Or.inr ⟨a, Or.inl (Or.inl ha), hx⟩
      · rcases ihc x hx with hx | ⟨a, ha, hx⟩
        · exact Or.inl (Or.inl (Or.inl (Or.inr hx)))
        · exact Or.inr ⟨a, Or.inl (Or.inr ha), hx⟩
      · exact Or.inl (Or.inl (Or.inr hx))
      · rcases ihf x hx with hx | ⟨a, ha, hx⟩
        · exact Or.inl (Or.inr hx)
        · exact Or.inr ⟨a, Or.inr ha, hx⟩
  | tuple τs ih =>
      intro x hx
      simp only [Value.subst, Value.lifetimes, Value.typeVars] at hx ⊢
      exact foldl_union_bound τs ih x hx
  | adt T αs τs ih =>
      intro x hx
      simp only [Value.subst, Value.lifetimes, Value.typeVars, optLftVars_map_rename_id,
        Finset.mem_union] at hx ⊢
      rcases hx with hx | hx
      · exact Or.inl (Or.inl hx)
      · rcases foldl_union_bound τs ih x hx with hx | h
        · exact Or.inl (Or.inr hx)
        · exact Or.inr h
  | cons T n τs υs _ ihυ =>
      intro x hx
      simp only [Value.subst, Value.lifetimes, Value.typeVars, Finset.mem_union] at hx ⊢
      rcases foldl_union_bound υs ihυ x hx with hx | ⟨a, ha, hx⟩
      · exact Or.inl hx
      · exact Or.inr ⟨a, Or.inr ha, hx⟩
  | fnPtr n C τs τ ihs ih =>
      intro x hx
      simp only [Value.subst, hsh, Value.lifetimes, Value.typeVars,
        lftVarConstraints_map_rename_id, Finset.mem_union] at hx ⊢
      rcases hx with (hx | hx) | hx
      · exact Or.inl (Or.inl (Or.inl hx))
      · rcases foldl_union_bound τs ihs x hx with hx | ⟨a, ha, hx⟩
        · exact Or.inl (Or.inl (Or.inr hx))
        · exact Or.inr ⟨a, Or.inl ha, hx⟩
      · rcases ih x hx with hx | ⟨a, ha, hx⟩
        · exact Or.inl (Or.inr hx)
        · exact Or.inr ⟨a, Or.inr ha, hx⟩
  | ifThenElse s τ₀ τ₁ ih₀ ih₁ =>
      intro x hx
      simp only [Value.subst, Value.lifetimes, Value.typeVars, Finset.mem_union] at hx ⊢
      rcases hx with hx | hx
      · rcases ih₀ x hx with hx | ⟨a, ha, hx⟩
        · exact Or.inl (Or.inl hx)
        · exact Or.inr ⟨a, Or.inl ha, hx⟩
      · rcases ih₁ x hx with hx | ⟨a, ha, hx⟩
        · exact Or.inl (Or.inr hx)
        · exact Or.inr ⟨a, Or.inr ha, hx⟩

/-- The lifetimes of an instantiated type, layout annotations included, are lifetimes of the
    type or of the instantiation of one of its variables. -/
theorem Value.allLifetimes_substTy {ty : String → Value} (hcl : ∀ a, (ty a).ClosedIn [])
    (τ : Value) : ∀ x ∈ (τ.subst ⟨id, ty⟩).allLifetimes,
      x ∈ τ.allLifetimes ∨ ∃ a ∈ τ.typeVars, x ∈ (ty a).allLifetimes := by
  have hsh : (⟨id, ty⟩ : Subst).shift = ⟨id, ty⟩ := Subst.shift_eq_of_LC hcl
  induction τ using Value.induct with
  | lit => intro x hx; simp [Value.subst, Value.allLifetimes] at hx
  | symbolic => intro x hx; simp [Value.subst, Value.allLifetimes] at hx
  | var a =>
      intro x hx
      exact Or.inr ⟨a, by simp [Value.typeVars], by simpa only [Value.subst] using hx⟩
  | bot τ ih =>
      intro x hx
      simp only [Value.subst, Value.allLifetimes, Value.typeVars] at hx ⊢
      exact ih x hx
  | box τ ih =>
      intro x hx
      simp only [Value.subst, Value.allLifetimes, Value.typeVars] at hx ⊢
      exact ih x hx
  | mutBorrow α p c ihp ihc =>
      intro x hx
      simp only [Value.subst, Value.allLifetimes, Value.typeVars, optLftVar_map_rename_id,
        Finset.mem_union] at hx ⊢
      rcases hx with (hx | hx) | hx
      · exact Or.inl (Or.inl (Or.inl hx))
      · rcases ihp x hx with hx | ⟨a, ha, hx⟩
        · exact Or.inl (Or.inl (Or.inr hx))
        · exact Or.inr ⟨a, Or.inl ha, hx⟩
      · rcases ihc x hx with hx | ⟨a, ha, hx⟩
        · exact Or.inl (Or.inr hx)
        · exact Or.inr ⟨a, Or.inr ha, hx⟩
  | shrBorrow α τ ih =>
      intro x hx
      simp only [Value.subst, Value.allLifetimes, Value.typeVars, optLftVar_map_rename_id,
        Finset.mem_union] at hx ⊢
      rcases hx with hx | hx
      · exact Or.inl (Or.inl hx)
      · rcases ih x hx with hx | h
        · exact Or.inl (Or.inr hx)
        · exact Or.inr h
  | mutLoan α τ ih =>
      intro x hx
      simp only [Value.subst, Value.allLifetimes, Value.typeVars, optLftVar_map_rename_id,
        Finset.mem_union] at hx ⊢
      rcases hx with hx | hx
      · exact Or.inl (Or.inl hx)
      · rcases ih x hx with hx | h
        · exact Or.inl (Or.inr hx)
        · exact Or.inr h
  | shrLoan α τ ih =>
      intro x hx
      simp only [Value.subst, Value.allLifetimes, Value.typeVars, optLftVar_map_rename_id,
        Finset.mem_union] at hx ⊢
      rcases hx with hx | hx
      · exact Or.inl (Or.inl hx)
      · rcases ih x hx with hx | h
        · exact Or.inl (Or.inr hx)
        · exact Or.inr h
  | resBorrow α p β f ihp ihf =>
      intro x hx
      simp only [Value.subst, Value.allLifetimes, Value.typeVars, optLftVar_map_rename_id,
        Finset.mem_union] at hx ⊢
      rcases hx with ((hx | hx) | hx) | hx
      · exact Or.inl (Or.inl (Or.inl (Or.inl hx)))
      · rcases ihp x hx with hx | ⟨a, ha, hx⟩
        · exact Or.inl (Or.inl (Or.inl (Or.inr hx)))
        · exact Or.inr ⟨a, Or.inl ha, hx⟩
      · exact Or.inl (Or.inl (Or.inr hx))
      · rcases ihf x hx with hx | ⟨a, ha, hx⟩
        · exact Or.inl (Or.inr hx)
        · exact Or.inr ⟨a, Or.inr ha, hx⟩
  | resLoan α p c β f ihp ihc ihf =>
      intro x hx
      simp only [Value.subst, Value.allLifetimes, Value.typeVars, optLftVar_map_rename_id,
        Finset.mem_union] at hx ⊢
      rcases hx with (((hx | hx) | hx) | hx) | hx
      · exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl hx))))
      · rcases ihp x hx with hx | ⟨a, ha, hx⟩
        · exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hx))))
        · exact Or.inr ⟨a, Or.inl (Or.inl ha), hx⟩
      · rcases ihc x hx with hx | ⟨a, ha, hx⟩
        · exact Or.inl (Or.inl (Or.inl (Or.inr hx)))
        · exact Or.inr ⟨a, Or.inl (Or.inr ha), hx⟩
      · exact Or.inl (Or.inl (Or.inr hx))
      · rcases ihf x hx with hx | ⟨a, ha, hx⟩
        · exact Or.inl (Or.inr hx)
        · exact Or.inr ⟨a, Or.inr ha, hx⟩
  | tuple τs ih =>
      intro x hx
      simp only [Value.subst, Value.allLifetimes, Value.typeVars] at hx ⊢
      exact foldl_union_bound τs ih x hx
  | adt T αs τs ih =>
      intro x hx
      simp only [Value.subst, Value.allLifetimes, Value.typeVars, optLftVars_map_rename_id,
        Finset.mem_union] at hx ⊢
      rcases hx with hx | hx
      · exact Or.inl (Or.inl hx)
      · rcases foldl_union_bound τs ih x hx with hx | h
        · exact Or.inl (Or.inr hx)
        · exact Or.inr h
  | cons T n τs υs ihτ ihυ =>
      intro x hx
      simp only [Value.subst, Value.allLifetimes, Value.typeVars, Finset.mem_union] at hx ⊢
      rcases hx with hx | hx
      · rcases foldl_union_bound τs ihτ x hx with hx | ⟨a, ha, hx⟩
        · exact Or.inl (Or.inl hx)
        · exact Or.inr ⟨a, Or.inl ha, hx⟩
      · rcases foldl_union_bound υs ihυ x hx with hx | ⟨a, ha, hx⟩
        · exact Or.inl (Or.inr hx)
        · exact Or.inr ⟨a, Or.inr ha, hx⟩
  | fnPtr n C τs τ ihs ih =>
      intro x hx
      simp only [Value.subst, hsh, Value.allLifetimes, Value.typeVars,
        lftVarConstraints_map_rename_id, Finset.mem_union] at hx ⊢
      rcases hx with (hx | hx) | hx
      · exact Or.inl (Or.inl (Or.inl hx))
      · rcases foldl_union_bound τs ihs x hx with hx | ⟨a, ha, hx⟩
        · exact Or.inl (Or.inl (Or.inr hx))
        · exact Or.inr ⟨a, Or.inl ha, hx⟩
      · rcases ih x hx with hx | ⟨a, ha, hx⟩
        · exact Or.inl (Or.inr hx)
        · exact Or.inr ⟨a, Or.inr ha, hx⟩
  | ifThenElse s τ₀ τ₁ ih₀ ih₁ =>
      intro x hx
      simp only [Value.subst, Value.allLifetimes, Value.typeVars, Finset.mem_union] at hx ⊢
      rcases hx with hx | hx
      · rcases ih₀ x hx with hx | ⟨a, ha, hx⟩
        · exact Or.inl (Or.inl hx)
        · exact Or.inr ⟨a, Or.inl ha, hx⟩
      · rcases ih₁ x hx with hx | ⟨a, ha, hx⟩
        · exact Or.inl (Or.inr hx)
        · exact Or.inr ⟨a, Or.inr ha, hx⟩

/-- A lifetime map commutes with the instantiation of closed types. -/
theorem Value.mapOptLifetimes_substTy {ty : String → Value} (hcl : ∀ a, (ty a).ClosedIn [])
    (g : Option Lifetime → Option Lifetime) (τ : Value) :
    (τ.subst ⟨id, ty⟩).mapOptLifetimes g =
      (τ.mapOptLifetimes g).subst ⟨id, fun a => (ty a).mapOptLifetimes g⟩ := by
  have hsh : (⟨id, ty⟩ : Subst).shift = ⟨id, ty⟩ := Subst.shift_eq_of_LC hcl
  have hsh' : (⟨id, fun a => (ty a).mapOptLifetimes g⟩ : Subst).shift =
      ⟨id, fun a => (ty a).mapOptLifetimes g⟩ :=
    Subst.shift_eq_of_LC fun a => Value.LC_mapOptLifetimes g (ty a) (hcl a)
  induction τ using Value.induct with
  | lit => simp only [Value.subst, Value.mapOptLifetimes]
  | symbolic => simp only [Value.subst, Value.mapOptLifetimes]
  | var a => simp only [Value.subst, Value.mapOptLifetimes]
  | bot τ ih => simp only [Value.subst, Value.mapOptLifetimes, ih]
  | box τ ih => simp only [Value.subst, Value.mapOptLifetimes, ih]
  | mutBorrow α p c ihp ihc =>
      simp only [Value.subst, Value.mapOptLifetimes, optLftVar_map_rename_id, ihp, ihc]
  | shrBorrow α τ ih =>
      simp only [Value.subst, Value.mapOptLifetimes, optLftVar_map_rename_id, ih]
  | mutLoan α τ ih =>
      simp only [Value.subst, Value.mapOptLifetimes, optLftVar_map_rename_id, ih]
  | shrLoan α τ ih =>
      simp only [Value.subst, Value.mapOptLifetimes, optLftVar_map_rename_id, ih]
  | resBorrow α p β f ihp ihf =>
      simp only [Value.subst, Value.mapOptLifetimes, optLftVar_map_rename_id, ihp, ihf]
  | resLoan α p c β f ihp ihc ihf =>
      simp only [Value.subst, Value.mapOptLifetimes, optLftVar_map_rename_id, ihp, ihc, ihf]
  | tuple τs ih =>
      simp only [Value.subst, Value.mapOptLifetimes, List.map_map]
      congr 1
      exact List.map_congr_left fun τ hτ => ih τ hτ
  | adt T αs τs ih =>
      simp only [Value.subst, Value.mapOptLifetimes, List.map_map]
      congr 1
      · simp only [optLftVar_map_rename_id, Function.comp_def]
      · exact List.map_congr_left fun τ hτ => ih τ hτ
  | cons T n τs υs ihτ ihυ =>
      simp only [Value.subst, Value.mapOptLifetimes, List.map_map]
      congr 1
      · exact List.map_congr_left fun τ hτ => ihτ τ hτ
      · exact List.map_congr_left fun τ hτ => ihυ τ hτ
  | fnPtr n C τs τ ihs ih =>
      simp only [Value.subst, hsh, hsh', Value.mapOptLifetimes, List.map_map,
        lftVarConstraints_map_rename_id, ih]
      congr 1
      exact List.map_congr_left fun τ hτ => ihs τ hτ
  | ifThenElse s τ₀ τ₁ ih₀ ih₁ =>
      simp only [Value.subst, Value.mapOptLifetimes, ih₀, ih₁]

/-- A lifetime renaming commutes with the instantiation of closed types. -/
theorem Value.substLifetimes_substTy {ty : String → Value} (hcl : ∀ a, (ty a).ClosedIn [])
    (f : Lifetime → Lifetime) (τ : Value) :
    (τ.subst ⟨id, ty⟩).substLifetimes f =
      (τ.substLifetimes f).subst ⟨id, fun a => (ty a).substLifetimes f⟩ := by
  simp only [Value.substLifetimes_eq_mapOpt]
  exact Value.mapOptLifetimes_substTy hcl _ τ

/-! ### The hypotheses of the instantiation along the context operations of the rules -/

theorem Ctx.Le.self_extendNil (Ξ : LftCtx) (C : List LftOptConstraint) :
    Ctx.Le Ξ (Ξ.extend [] C) := by
  have he : Ξ.extend [] [] = Ξ := by
    cases Ξ
    simp [LftCtx.extend, LftCtx.killSet]
  have h := Ctx.Le.addLives_extend Ξ [] C
  rw [LftCtx.addLives, he] at h
  exact h

/-- The live lifetimes of `Γ.exists` are unconstrained in `Γ`. Proof-only. -/
def ExtLftCtx.Uncon (Γ : ExtLftCtx) : Prop :=
  ∀ x ∈ Γ.exists, LftLive Γ.ctx x → Γ.ctx.Unconstrained x

namespace ExtLftCtx

theorem exists_subset_forbidden (Γ : ExtLftCtx) : Γ.exists ⊆ Γ.forbidden :=
  Finset.subset_union_left

theorem Uncon.of_exists_empty {Γ : ExtLftCtx} (h : Γ.exists = ∅) : Γ.Uncon := by
  intro x hx
  rw [h] at hx
  exact absurd hx (Finset.notMem_empty x)

theorem Uncon.mono {Γ Γ' : ExtLftCtx} (h : Γ.Uncon) (hctx : Γ'.ctx = Γ.ctx)
    (hE : Γ'.exists ⊆ Γ.exists) : Γ'.Uncon := by
  intro x hx hl
  rw [hctx] at hl ⊢
  exact h x (hE hx) hl

theorem Uncon.toSeal {Γ : ExtLftCtx} : Γ.seal.Uncon :=
  .of_exists_empty (by simp [ExtLftCtx.seal, ExtLftCtx.exists])

theorem Uncon.sealIfDead {Γ : ExtLftCtx} (h : Γ.Uncon) (μ : LLBCA.ExtMode)
    (α β : Option Lifetime) : (μ.sealIfDead Γ α β).Uncon := by
  cases μ with
  | permissive => exact h
  | strict =>
    simp only [LLBCA.ExtMode.sealIfDead, ExtLftCtx.sealIfDead]
    by_cases hd : α = none ∨ β = none
    · rw [if_pos hd]; exact Uncon.toSeal
    · rw [if_neg hd]; exact h

theorem Uncon.kill {Γ : ExtLftCtx} (h : Γ.Uncon) {α : Option Lifetime}
    (hα : Γ.NotForbidden α) : (Γ.kill α).Uncon := by
  intro x hx hl
  have hx' : x ∈ Γ.exists := by
    simp only [ExtLftCtx.kill, ExtLftCtx.exists, Finset.mem_union, Finset.mem_inter] at hx ⊢
    rcases hx with ⟨hx, -⟩ | ⟨hx, -⟩
    · exact Or.inl hx
    · exact Or.inr hx
  have hne : α ≠ some x := fun he => hα x he (Γ.exists_subset_forbidden hx')
  exact (h x hx' (ExtMorph.live_of_kill hl)).kill hne

theorem Uncon.forgetKill {Γ : ExtLftCtx} (h : Γ.Uncon) {β : Option Lifetime}
    (hβ : Γ.NotForbidden β) :
    (⟨(Γ.kill β).ctx, (Γ.kill β).hide, ∅, Γ.consumed ∪ Γ.reveal⟩ : ExtLftCtx).Uncon :=
  (h.kill hβ).mono rfl (by
    intro x hx
    simp only [ExtLftCtx.exists, Finset.union_empty] at hx
    exact Finset.mem_union_left _ hx)

theorem Uncon.split_child {Γ : ExtLftCtx} (h : Γ.Uncon) {Γs : List ExtLftCtx}
    (hs : Γ.Split Γs) (k : Nat) (hk : k < Γs.length) : Γs[k].Uncon :=
  h.mono (hs.1 ⟨k, hk⟩) (ExtMorph.Split.exists_sub hs k hk)

theorem Uncon.withHide {Γ : ExtLftCtx} (h : Γ.Uncon) {X : Finset Lifetime}
    (hX : X ⊆ Γ.hide) : (Γ.withHide X).Uncon :=
  h.mono rfl (Finset.union_subset_union hX Finset.Subset.rfl)

theorem Uncon.withReveal {Γ : ExtLftCtx} (h : Γ.Uncon) {X : Finset Lifetime}
    (hX : X ⊆ Γ.reveal) : (Γ.withReveal X).Uncon :=
  h.mono rfl (Finset.union_subset_union Finset.Subset.rfl hX)

theorem Uncon.extendC {Γ : ExtLftCtx} (h : Γ.Uncon) {C : List LftOptConstraint}
    (hC : ∀ c ∈ C, Γ.NotForbidden c.shorter) : (Γ.extendC C).Uncon := by
  intro x hx hl
  have hx' : x ∈ Γ.exists := by
    simp only [ExtLftCtx.extendC, ExtLftCtx.extend, ExtLftCtx.exists, Finset.mem_union,
      Finset.mem_inter] at hx ⊢
    rcases hx with ⟨hx, -⟩ | ⟨hx, -⟩
    · exact Or.inl hx
    · exact Or.inr hx
  refine (h x hx' (ExtMorph.live_of_extendNil hl)).extendNil fun c hc he => ?_
  exact hC c hc x he (Γ.exists_subset_forbidden hx')

end ExtLftCtx

/-- The context `Γ` entails the constraints of `Ξ` and forbids none of its live lifetimes.
    Proof-only. -/
def ExtLftCtx.Embeds (Γ : ExtLftCtx) (Ξ : LftCtx) : Prop :=
  (∀ c ∈ Ξ.constraints, LftLe Γ.ctx (some c.shorter) (some c.longer)) ∧
    ∀ x ∈ Ξ.live, x ∉ Γ.forbidden

/-- The hypotheses of the instantiation `ty` in the context `Γ`: the types are closed, their
    lifetimes are not forbidden, `Γ` is tidy and its live existential lifetimes are
    unconstrained. Proof-only. -/
structure InstOk (ty : String → Value) (Γ : ExtLftCtx) : Prop where
  closed : ∀ a, (ty a).ClosedIn []
  nf : ∀ a, ∀ x ∈ (ty a).allLifetimes, x ∉ Γ.forbidden
  tidy : Γ.Tidy
  uncon : Γ.Uncon

/-- The types of the forgettable variables of `Δ_d` are forgettable in a context embedded in
    `Γ`. Proof-only. -/
def ForgetOk (D : DeclCtx) (Δ_d Δ : TyVarCtx) (ty : String → Value) (Γ : ExtLftCtx) : Prop :=
  ∀ a, TyVarForget Δ_d a → ∃ Ξ : LftCtx, Forgettable D Δ Ξ ∅ false (ty a) ∧
    (ty a).WellFormedV D Δ ∧ (ty a).lifetimes ⊆ Ξ.live ∧ Γ.Embeds Ξ

namespace ForgetOk

variable {D : DeclCtx} {Δ_d Δ : TyVarCtx} {ty : String → Value} {Γ Γ' : ExtLftCtx}

theorem mono (h : ForgetOk D Δ_d Δ ty Γ) (hle : Ctx.Le Γ.ctx Γ'.ctx)
    (hF : Γ'.forbidden ⊆ Γ.forbidden) : ForgetOk D Δ_d Δ ty Γ' := by
  intro a ha
  obtain ⟨Ξ, hf, hw, hl, hc, hn⟩ := h a ha
  exact ⟨Ξ, hf, hw, hl, fun c hc' => hle.lftLe (hc c hc'), fun x hx hm => hn x hx (hF hm)⟩

end ForgetOk

namespace InstOk

variable {ty : String → Value} {Γ : ExtLftCtx}

theorem mono_forbidden {Γ' : ExtLftCtx} (h : InstOk ty Γ) (hF : Γ'.forbidden ⊆ Γ.forbidden)
    (ht : Γ'.Tidy) (hU : Γ'.Uncon) : InstOk ty Γ' :=
  ⟨h.closed, fun a x hx hm => h.nf a x hx (hF hm), ht, hU⟩

theorem toSeal (h : InstOk ty Γ) : InstOk ty Γ.seal :=
  h.mono_forbidden (by rw [ExtLftCtx.seal_forbidden]) h.tidy.toSeal ExtLftCtx.Uncon.toSeal

theorem sealIfDead_forbidden (μ : LLBCA.ExtMode) (α β : Option Lifetime) :
    (μ.sealIfDead Γ α β).forbidden = Γ.forbidden := by
  cases μ with
  | permissive => rfl
  | strict =>
    simp only [LLBCA.ExtMode.sealIfDead, ExtLftCtx.sealIfDead]
    by_cases hd : α = none ∨ β = none
    · rw [if_pos hd, ExtLftCtx.seal_forbidden]
    · rw [if_neg hd]

theorem sealIfDead_ctx (μ : LLBCA.ExtMode) (α β : Option Lifetime) :
    (μ.sealIfDead Γ α β).ctx = Γ.ctx := by
  cases μ with
  | permissive => rfl
  | strict =>
    simp only [LLBCA.ExtMode.sealIfDead, ExtLftCtx.sealIfDead]
    by_cases hd : α = none ∨ β = none
    · rw [if_pos hd]; rfl
    · rw [if_neg hd]

theorem sealIfDead (h : InstOk ty Γ) (μ : LLBCA.ExtMode) (α β : Option Lifetime) :
    InstOk ty (μ.sealIfDead Γ α β) :=
  h.mono_forbidden (by rw [sealIfDead_forbidden]) (h.tidy.sealIfDead μ α β)
    (h.uncon.sealIfDead μ α β)

theorem kill_forbidden (α : Option Lifetime) : (Γ.kill α).forbidden ⊆ Γ.forbidden := by
  intro x hx
  simp only [ExtLftCtx.kill, ExtLftCtx.forbidden, ExtLftCtx.exists, Finset.mem_union,
    Finset.mem_inter] at hx ⊢
  tauto

theorem kill (h : InstOk ty Γ) {α : Option Lifetime} (hα : Γ.NotForbidden α) :
    InstOk ty (Γ.kill α) :=
  h.mono_forbidden (kill_forbidden α) (h.tidy.kill α) (h.uncon.kill hα)

theorem sealKill (h : InstOk ty Γ) (α : Option Lifetime) : InstOk ty (Γ.seal.kill α) :=
  h.toSeal.mono_forbidden (kill_forbidden α) (h.tidy.toSeal.kill α)
    (.of_exists_empty (by simp [ExtLftCtx.kill, ExtLftCtx.seal, ExtLftCtx.exists]))

theorem forgetKill_forbidden (β : Option Lifetime) :
    (⟨(Γ.kill β).ctx, (Γ.kill β).hide, ∅, Γ.consumed ∪ Γ.reveal⟩ : ExtLftCtx).forbidden ⊆
      Γ.forbidden := by
  intro x hx
  simp only [ExtLftCtx.kill, ExtLftCtx.forbidden, ExtLftCtx.exists, Finset.mem_union,
    Finset.mem_inter, Finset.union_empty] at hx ⊢
  tauto

theorem forgetKill (h : InstOk ty Γ) {β : Option Lifetime} (hβ : Γ.NotForbidden β) :
    InstOk ty ⟨(Γ.kill β).ctx, (Γ.kill β).hide, ∅, Γ.consumed ∪ Γ.reveal⟩ :=
  h.mono_forbidden (forgetKill_forbidden β) (h.tidy.forgetKill β) (h.uncon.forgetKill hβ)

theorem split_child (h : InstOk ty Γ) {Γs : List ExtLftCtx} (hs : Γ.Split Γs) (k : Nat)
    (hk : k < Γs.length) : InstOk ty Γs[k] :=
  h.mono_forbidden (ExtLftCtx.Split.forbidden_sub hs k hk) (h.tidy.split_child hs k hk)
    (h.uncon.split_child hs k hk)

theorem withHide (h : InstOk ty Γ) {X : Finset Lifetime} (hX : X ⊆ Γ.hide) :
    InstOk ty (Γ.withHide X) :=
  h.mono_forbidden (by
      intro x hx
      simp only [ExtLftCtx.withHide, ExtLftCtx.forbidden, ExtLftCtx.exists,
        Finset.mem_union] at hx ⊢
      rcases hx with (hx | hx) | hx
      · exact Or.inl (Or.inl (hX hx))
      · exact Or.inl (Or.inr hx)
      · exact Or.inr hx)
    (h.tidy.withHide hX) (h.uncon.withHide hX)

theorem withReveal (h : InstOk ty Γ) {X : Finset Lifetime} (hX : X ⊆ Γ.reveal) :
    InstOk ty (Γ.withReveal X) :=
  h.mono_forbidden (by
      intro x hx
      simp only [ExtLftCtx.withReveal, ExtLftCtx.forbidden, ExtLftCtx.exists,
        Finset.mem_union] at hx ⊢
      rcases hx with (hx | hx) | hx
      · exact Or.inl (Or.inl hx)
      · exact Or.inl (Or.inr (hX hx))
      · exact Or.inr hx)
    (h.tidy.withReveal hX) (h.uncon.withReveal hX)

theorem extendC_forbidden (C : List LftOptConstraint) :
    (Γ.extendC C).forbidden ⊆ Γ.forbidden := by
  intro x hx
  simp only [ExtLftCtx.extendC, ExtLftCtx.extend, ExtLftCtx.forbidden, ExtLftCtx.exists,
    Finset.mem_union, Finset.mem_inter] at hx ⊢
  tauto

theorem extendC (h : InstOk ty Γ) {C : List LftOptConstraint}
    (hC : ∀ c ∈ C, Γ.NotForbidden c.shorter) : InstOk ty (Γ.extendC C) :=
  h.mono_forbidden (extendC_forbidden C) (h.tidy.extendC C) (h.uncon.extendC hC)

end InstOk

namespace ForgetOk

variable {D : DeclCtx} {Δ_d Δ : TyVarCtx} {ty : String → Value} {Γ : ExtLftCtx}

theorem toSeal (h : ForgetOk D Δ_d Δ ty Γ) : ForgetOk D Δ_d Δ ty Γ.seal :=
  h.mono (Ctx.Le.refl _) (by rw [ExtLftCtx.seal_forbidden])

theorem sealIfDead (h : ForgetOk D Δ_d Δ ty Γ) (μ : LLBCA.ExtMode) (α β : Option Lifetime) :
    ForgetOk D Δ_d Δ ty (μ.sealIfDead Γ α β) :=
  h.mono (by rw [InstOk.sealIfDead_ctx]; exact Ctx.Le.refl _)
    (by rw [InstOk.sealIfDead_forbidden])

theorem kill (h : ForgetOk D Δ_d Δ ty Γ) (α : Option Lifetime) :
    ForgetOk D Δ_d Δ ty (Γ.kill α) :=
  h.mono (Ctx.Le.kill_self Γ.ctx α) (InstOk.kill_forbidden α)

theorem sealKill (h : ForgetOk D Δ_d Δ ty Γ) (α : Option Lifetime) :
    ForgetOk D Δ_d Δ ty (Γ.seal.kill α) :=
  h.toSeal.mono (Ctx.Le.kill_self Γ.ctx α) (InstOk.kill_forbidden α)

theorem forgetKill (h : ForgetOk D Δ_d Δ ty Γ) (β : Option Lifetime) :
    ForgetOk D Δ_d Δ ty ⟨(Γ.kill β).ctx, (Γ.kill β).hide, ∅, Γ.consumed ∪ Γ.reveal⟩ :=
  h.mono (Ctx.Le.kill_self Γ.ctx β) (InstOk.forgetKill_forbidden β)

theorem split_child (h : ForgetOk D Δ_d Δ ty Γ) {Γs : List ExtLftCtx} (hs : Γ.Split Γs)
    (k : Nat) (hk : k < Γs.length) : ForgetOk D Δ_d Δ ty Γs[k] :=
  h.mono (by
      have hctx : Γs[k].ctx = Γ.ctx := hs.1 ⟨k, hk⟩
      rw [hctx]; exact Ctx.Le.refl _) (ExtLftCtx.Split.forbidden_sub hs k hk)

theorem withHide (h : ForgetOk D Δ_d Δ ty Γ) {X : Finset Lifetime} (hX : X ⊆ Γ.hide) :
    ForgetOk D Δ_d Δ ty (Γ.withHide X) :=
  h.mono (Ctx.Le.refl _) (by
    intro x hx
    simp only [ExtLftCtx.withHide, ExtLftCtx.forbidden, ExtLftCtx.exists,
      Finset.mem_union] at hx ⊢
    rcases hx with (hx | hx) | hx
    · exact Or.inl (Or.inl (hX hx))
    · exact Or.inl (Or.inr hx)
    · exact Or.inr hx)

theorem withReveal (h : ForgetOk D Δ_d Δ ty Γ) {X : Finset Lifetime} (hX : X ⊆ Γ.reveal) :
    ForgetOk D Δ_d Δ ty (Γ.withReveal X) :=
  h.mono (Ctx.Le.refl _) (by
    intro x hx
    simp only [ExtLftCtx.withReveal, ExtLftCtx.forbidden, ExtLftCtx.exists,
      Finset.mem_union] at hx ⊢
    rcases hx with (hx | hx) | hx
    · exact Or.inl (Or.inl hx)
    · exact Or.inl (Or.inr (hX hx))
    · exact Or.inr hx)

theorem extendC (h : ForgetOk D Δ_d Δ ty Γ) (C : List LftOptConstraint) :
    ForgetOk D Δ_d Δ ty (Γ.extendC C) :=
  h.mono (Ctx.Le.self_extendNil Γ.ctx C) (InstOk.extendC_forbidden C)

end ForgetOk

/-- Instantiating closed types whose lifetimes are not forbidden keeps `no_forbidden`. -/
theorem ExtLftCtx.NoForbidden.substTy {Γ : ExtLftCtx} {ty : String → Value} {τ : Value}
    (hI : InstOk ty Γ) (h : Γ.NoForbidden τ) : Γ.NoForbidden (τ.subst ⟨id, ty⟩) := by
  unfold ExtLftCtx.NoForbidden at h ⊢
  refine Finset.eq_empty_of_forall_notMem fun x hx => ?_
  obtain ⟨hx₁, hx₂⟩ := Finset.mem_inter.mp hx
  rcases Value.lifetimes_substTy hI.closed τ x hx₁ with hx₁ | ⟨a, -, hx₁⟩
  · exact Finset.eq_empty_iff_forall_notMem.mp h x (Finset.mem_inter.mpr ⟨hx₁, hx₂⟩)
  · exact hI.nf a x (Value.lifetimes_subset_allLifetimes _ hx₁) hx₂

theorem SubtypeMode.ne_fnptr_of_share {m : SubtypeMode} (h : m.share ≠ .fnptr) :
    m ≠ .fnptr := by
  rintro rfl
  exact h (by simp [SubtypeMode.share])

theorem TypeDecl.ne_fnptr_of_adtMode {T_d : TypeDecl} {j : Nat} {m : SubtypeMode}
    (h : T_d.adtMode j m ≠ .fnptr) : m ≠ .fnptr := by
  rintro rfl
  exact h (by simp [TypeDecl.adtMode])

/-! ### The statements -/

/-- The instantiation of an extended subtyping derivation. Proof-only. -/
def _root_.BorrowCheck.LLBCA.ExtSubtype.SubstTys (μ : LLBCA.ExtMode) (D : DeclCtx)
    (Δ_d Δ : TyVarCtx) (Γ : ExtLftCtx) (Α : LftSet) (m : SubtypeMode) (τ τ' : Value) : Prop :=
  ∀ ⦃ty : String → Value⦄, InstOk ty Γ → (m ≠ .fnptr → ForgetOk D Δ_d Δ ty Γ) →
    τ.WellFormedV D Δ_d → τ'.WellFormedV D Δ_d →
    LLBCA.ExtSubtype μ D Δ Γ Α m (τ.subst ⟨id, ty⟩) (τ'.subst ⟨id, ty⟩)

/-- The instantiation of a variance-indexed derivation. Proof-only. -/
def _root_.BorrowCheck.LLBCA.ExtSubtypeV.SubstTys (μ : LLBCA.ExtMode) (D : DeclCtx)
    (Δ_d Δ : TyVarCtx) (Γ : ExtLftCtx) (m : SubtypeMode) (p : Variance) (τ τ' : Value) :
    Prop :=
  ∀ ⦃ty : String → Value⦄, InstOk ty Γ → (m ≠ .fnptr → ForgetOk D Δ_d Δ ty Γ) →
    τ.WellFormedV D Δ_d → τ'.WellFormedV D Δ_d →
    LLBCA.ExtSubtypeV μ D Δ Γ m p (τ.subst ⟨id, ty⟩) (τ'.subst ⟨id, ty⟩)

/-- The instantiation of an extended forgettability derivation. Proof-only. -/
def _root_.BorrowCheck.LLBCA.ExtForgettable.SubstTys (μ : LLBCA.ExtMode) (D : DeclCtx)
    (Δ_d Δ : TyVarCtx) (Γ : ExtLftCtx) (α : Option Lifetime) (Α : LftSet) (inside : Bool)
    (τ : Value) : Prop :=
  ∀ ⦃ty : String → Value⦄, InstOk ty Γ → ForgetOk D Δ_d Δ ty Γ → Γ.NotForbidden α →
    τ.WellFormedV D Δ_d →
    LLBCA.ExtForgettable μ D Δ Γ α Α inside (τ.subst ⟨id, ty⟩)

/-! ### ExtSubtype-FnPtr -/

theorem _root_.BorrowCheck.LLBCA.ExtSubtype.substTy_fnPtr {D : DeclCtx} (hD : D.WellFormed)
    {Δ_d Δ : TyVarCtx} {Γ Γ₁ Γ₂ Γ₃ : ExtLftCtx} {Α : LftSet} {m : SubtypeMode}
    {τ_fn τ'_fn : Value} {γ δ : Lifetime}
    {n n' : Nat} {C C' : List LftVarConstraint} {τs τs' : List Value} {τ τ' : Value}
    {βs ιs : List Lifetime}
    (hnf₀ : Γ.NoForbidden τ_fn) (hnf₁ : Γ.NoForbidden τ'_fn)
    (hγ : γ ∉ Γ.lifetimes ∪ τ_fn.allLifetimes ∪ τ'_fn.allLifetimes)
    (hΓ₁ : Γ₁ = Γ.seal.freshBelow γ)
    (hv₀ : Value.replaceDead Γ.ctx γ τ_fn = .fnPtr n C τs τ)
    (hv₁ : Value.replaceDead Γ.ctx γ τ'_fn = .fnPtr n' C' τs' τ')
    (hlen : τs.length = τs'.length)
    (hfr : Fresh n' βs (Γ₁.lifetimes ∪ τ_fn.allLifetimes ∪ τ'_fn.allLifetimes))
    (hC' : LftVarConstraint.Closed (LftVarConstraint.openBody (βs.map some) C'))
    (hΓ₂ : Γ₂ = Γ₁.extend βs (LftVarConstraint.openFree (βs.map some) C'))
    (hδ : δ ∉ Γ₂.lifetimes ∪ τ_fn.allLifetimes ∪ τ'_fn.allLifetimes)
    (hΓ₃ : Γ₃ = Γ₂.freshBelow δ) (hιlen : ιs.length = n)
    (hιlive : ∀ ι ∈ ιs, LftLive Γ₃.ctx ι)
    (hC : LftVarConstraint.Closed (LftVarConstraint.openBody (ιs.map some) C))
    (hsat : Γ₃.ctx.SatisfiesList (LftVarConstraint.openFree (ιs.map some) C))
    (ihargs : ∀ k (hk : k < τs.length), LLBCA.ExtSubtype.SubstTys μ D Δ_d Δ Γ₃ ∅ .fnptr
      (τs'[k].openBody (βs.map some)) (τs[k].openBody (ιs.map some)))
    (ihret : LLBCA.ExtSubtype.SubstTys μ D Δ_d Δ Γ₃ ∅ .fnptr (τ.openBody (ιs.map some))
      (τ'.openBody (βs.map some))) :
    LLBCA.ExtSubtype.SubstTys μ D Δ_d Δ Γ Α m τ_fn τ'_fn := by
  intro ty hI _ hw₀ hw₁
  subst hΓ₁ hΓ₂ hΓ₃
  -- the opened components are well formed
  have hrw : ∀ {v : Value}, v.WellFormedV D Δ_d →
      (Value.replaceDead Γ.ctx γ v).WellFormedV D Δ_d := fun hv =>
    ⟨Value.LC_mapOptLifetimes _ _ hv.closed,
      (Value.WellFormedL.mapOptLifetimes_iff hD _ _ hv.closed).mpr hv.toL⟩
  have hf₀ := hrw hw₀
  have hf₁ := hrw hw₁
  rw [hv₀] at hf₀
  rw [hv₁] at hf₁
  have hc₀ := hf₀.closed
  have hc₁ := hf₁.closed
  simp only [Value.Closed, Value.ClosedIn, Values.LC_iff] at hc₀ hc₁
  have hlι : (ιs.map some).length = n := by simpa using hιlen
  have hlβ : (βs.map some).length = n' := by simpa using hfr.1
  have ho₀ := Value.WellFormedL.fnPtr_open hD hf₀.toL hf₀.closed (ιs.map some) hlι
  have ho₁ := Value.WellFormedL.fnPtr_open hD hf₁.toL hf₁.closed (βs.map some) hlβ
  -- the lifetimes of the context
  have hliveL : ∀ (Ξ : LftCtx) x, x ∈ Ξ.live → x ∈ Ξ.lifetimes := fun Ξ x hx => by
    simp only [LftCtx.lifetimes, Finset.mem_union]; exact Or.inl (Or.inl hx)
  have hLlive : ∀ (Ξ : LftCtx) x, x ∈ Ξ.lifetimes → x ∈ Ξ.live := by
    intro Ξ x hx
    simp only [LftCtx.lifetimes, LftConstraint.lifetimes, Finset.mem_union,
      Finset.mem_image] at hx
    rcases hx with (hx | hx) | ⟨c, hc, rfl⟩ | ⟨c, hc, rfl⟩
    · exact hx
    · exact Ξ.frozenLive hx
    · exact (Ξ.liveValid c hc).1
    · exact (Ξ.liveValid c hc).2
  have hFL : ∀ x ∈ Γ.forbidden, x ∈ Γ.lifetimes := by
    intro x hx
    simp only [ExtLftCtx.forbidden, Finset.mem_union] at hx
    rcases hx with hx | hx
    · exact hI.tidy.lifetimes x hx
    · exact Finset.mem_union_right _ hx
  have hΓ₁L : ∀ x ∈ Γ.lifetimes, x ∈ (Γ.seal.freshBelow γ).lifetimes := by
    intro x hx
    rcases Finset.mem_union.mp hx with hx | hx
    · refine Finset.mem_union_left _ (hliveL _ x ?_)
      exact Finset.mem_insert_of_mem (hLlive _ x hx)
    · exact Finset.mem_union_right _ (Finset.mem_union_right _ hx)
  have hΓ₂L : ∀ x ∈ Γ.lifetimes, x ∈ ((Γ.seal.freshBelow γ).extend βs
      (LftVarConstraint.openFree (βs.map some) C')).lifetimes := by
    have hlive₂ : ∀ x ∈ Γ.ctx.live, x ∈ ((Γ.ctx.freshBelow γ).extend βs
        (LftVarConstraint.openFree (βs.map some) C')).live := by
      obtain ⟨C₁, τs₁, τ₁, hτ₁⟩ := Value.eq_fnPtr_of_mapOptLifetimes hv₁
      rw [hτ₁] at hv₁
      simp only [Value.replaceDead, Value.mapOptLifetimes, Value.fnPtr.injEq] at hv₁
      obtain ⟨-, hC₁, -, -⟩ := hv₁
      subst hC₁
      intro x hx
      exact LftCtx.mem_extend_replaced_live hC' (Or.inl (Finset.mem_insert_of_mem hx))
    intro x hx
    rcases Finset.mem_union.mp hx with hx | hx
    · exact Finset.mem_union_left _ (hliveL _ x (hlive₂ x (hLlive _ x hx)))
    · exact Finset.mem_union_right _ (Finset.mem_union_right _ hx)
  -- the lifetimes of the instantiated variables moved away from the fresh choices
  set A := τ_fn.typeVars ∪ τ'_fn.typeVars with hA
  set X := Γ.lifetimes ∪ τ_fn.allLifetimes ∪ τ'_fn.allLifetimes with hX
  set W := A.biUnion (fun a => (ty a).allLifetimes) with hW
  set K := W \ X with hK
  obtain ⟨Ks, hKslen, hKsnd, hKs⟩ := Lifetime.exists_fresh_list
    (X ∪ W ∪ insert γ (insert δ βs.toFinset)) K.card
  have hKsX : ∀ x ∈ Ks, x ∉ X ∧ x ≠ γ ∧ x ≠ δ ∧ x ∉ βs := by
    intro x hx
    have h := hKs x hx
    simp only [Finset.mem_union, Finset.mem_insert, List.mem_toFinset, not_or] at h
    exact ⟨h.1.1, h.2.1, h.2.2.1, h.2.2.2⟩
  have hKf : Fresh K.card K.toList X := Fresh.of_forall (Finset.length_toList K)
    (Finset.nodup_toList K) fun x hx hxX => (Finset.mem_sdiff.mp (Finset.mem_toList.mp hx)).2 hxX
  have hKsf : Fresh K.card Ks X := Fresh.of_forall hKslen hKsnd fun x hx => (hKsX x hx).1
  obtain ⟨ρ, hρmap, hρX, S, hS⟩ := Fresh.exists_perm_supp hKf hKsf
  have hρK : ∀ x ∈ K, ρ x ∈ Ks := fun x hx => by
    rw [← hρmap]; exact List.mem_map_of_mem (Finset.mem_toList.mpr hx)
  let ty'' : String → Value := fun a => if a ∈ A then (ty a).substLifetimes ρ else ty a
  have hty''A : ∀ a ∈ A, ∀ x ∈ (ty'' a).allLifetimes,
      (x ∈ X ∧ x ∈ (ty a).allLifetimes) ∨ x ∈ Ks := by
    intro a ha x hx
    simp only [ty'', if_pos ha, Value.allLifetimes_substLifetimes, Finset.mem_image] at hx
    obtain ⟨y, hy, rfl⟩ := hx
    by_cases hyX : y ∈ X
    · rw [hρX y hyX]; exact Or.inl ⟨hyX, hy⟩
    · exact Or.inr (hρK y (Finset.mem_sdiff.mpr ⟨Finset.mem_biUnion.mpr ⟨a, ha, hy⟩, hyX⟩))
  have hcl'' : ∀ a, (ty'' a).ClosedIn [] := by
    intro a
    by_cases ha : a ∈ A
    · simp only [ty'', if_pos ha, Value.substLifetimes_eq_mapOpt]
      exact Value.LC_mapOptLifetimes _ _ (hI.closed a)
    · simp only [ty'', if_neg ha]
      exact hI.closed a
  have hΓX : ∀ x ∈ Γ.lifetimes, x ∈ X := fun x hx =>
    Finset.mem_union_left _ (Finset.mem_union_left _ hx)
  have hnf'' : ∀ a, ∀ x ∈ (ty'' a).allLifetimes, x ∉ Γ.forbidden := by
    intro a x hx hxF
    by_cases ha : a ∈ A
    · rcases hty''A a ha x hx with ⟨-, hx⟩ | hx
      · exact hI.nf a x hx hxF
      · exact (hKsX x hx).1 (hΓX x (hFL x hxF))
    · simp only [ty'', if_neg ha] at hx
      exact hI.nf a x hx hxF
  have hI'' : InstOk ty'' Γ := ⟨hcl'', hnf'', hI.tidy, hI.uncon⟩
  -- the instantiated premises, with `replace_dead(Γ, γ, ty'')`
  let ty₃ : String → Value := fun a => Value.replaceDead Γ.ctx γ (ty'' a)
  have hcl₃ : ∀ a, (ty₃ a).ClosedIn [] := fun a => Value.LC_mapOptLifetimes _ _ (hcl'' a)
  have hγF : γ ∉ Γ.forbidden := fun hm =>
    hγ (Finset.mem_union_left _ (Finset.mem_union_left _ (hFL γ hm)))
  have hI₃ : InstOk ty₃ (((Γ.seal.freshBelow γ).extend βs
      (LftVarConstraint.openFree (βs.map some) C')).freshBelow δ) := by
    refine ⟨hcl₃, fun a x hx hxF => ?_,
      .of_empty (by simp [ExtLftCtx.freshBelow, ExtLftCtx.extend, ExtLftCtx.seal])
        (by simp [ExtLftCtx.freshBelow, ExtLftCtx.extend, ExtLftCtx.seal]),
      .of_exists_empty (by simp [ExtLftCtx.freshBelow, ExtLftCtx.extend, ExtLftCtx.seal,
        ExtLftCtx.exists])⟩
    have hF₃ : x ∈ Γ.forbidden := by
      simpa [ExtLftCtx.forbidden, ExtLftCtx.exists, ExtLftCtx.freshBelow, ExtLftCtx.extend,
        ExtLftCtx.seal] using hxF
    rcases Finset.mem_insert.mp (Value.allLifetimes_mapOpt_substDead_subset Γ.ctx γ (ty'' a) hx)
      with rfl | hx
    · exact hγF hF₃
    · exact hnf'' a x hx hF₃
  have hopen : ∀ (v : Value) (bs : List Lifetime),
      (v.openBody (bs.map some)).subst ⟨id, ty₃⟩ =
        (v.subst ⟨id, ty₃⟩).openBody (bs.map some) := by
    intro v bs
    simpa only [Value.openBody, Option.map_id, List.map_id] using
      Value.subst_openLft (σ := ⟨id, ty₃⟩) hcl₃ (bs.map some) v 0
  have hargs : ∀ k (hk : k < (τs.map (Value.subst ⟨id, ty₃⟩)).length),
      LLBCA.ExtSubtype μ D Δ (((Γ.seal.freshBelow γ).extend βs
        (LftVarConstraint.openFree (βs.map some) C')).freshBelow δ) ∅ .fnptr
        (((τs'.map (Value.subst ⟨id, ty₃⟩))[k]'(by simp only [List.length_map] at hk ⊢; omega)).openBody (βs.map some))
        (((τs.map (Value.subst ⟨id, ty₃⟩))[k]).openBody (ιs.map some)) := by
    intro k hk
    have hk' : k < τs.length := by simpa using hk
    have hk₁ : k < τs'.length := hlen ▸ hk'
    have h := ihargs k hk' hI₃ (fun h => absurd rfl h)
      ((ho₁.2.1 _ (List.getElem_mem hk₁)).toV
        (Value.LC_openBody hlβ (hc₁.2.1 _ (List.getElem_mem hk₁))))
      ((ho₀.2.1 _ (List.getElem_mem hk')).toV
        (Value.LC_openBody hlι (hc₀.2.1 _ (List.getElem_mem hk'))))
    rw [hopen, hopen] at h
    simpa only [List.getElem_map] using h
  have hret : LLBCA.ExtSubtype μ D Δ (((Γ.seal.freshBelow γ).extend βs
        (LftVarConstraint.openFree (βs.map some) C')).freshBelow δ) ∅ .fnptr
        ((τ.subst ⟨id, ty₃⟩).openBody (ιs.map some))
        ((τ'.subst ⟨id, ty₃⟩).openBody (βs.map some)) := by
    have h := ihret hI₃ (fun h => absurd rfl h)
      (ho₀.2.2.toV (Value.LC_openBody hlι hc₀.2.2))
      (ho₁.2.2.toV (Value.LC_openBody hlβ hc₁.2.2))
    rw [hopen, hopen] at h
    exact h
  -- the function pointers instantiated by `ty''`
  have hrd : ∀ {v : Value} {n₀ : Nat} {C₀ : List LftVarConstraint} {τs₀ : List Value}
      {τ₀ : Value}, Value.replaceDead Γ.ctx γ v = .fnPtr n₀ C₀ τs₀ τ₀ →
      Value.replaceDead Γ.ctx γ (v.subst ⟨id, ty''⟩) =
        .fnPtr n₀ C₀ (τs₀.map (Value.subst ⟨id, ty₃⟩)) (τ₀.subst ⟨id, ty₃⟩) := by
    intro v n₀ C₀ τs₀ τ₀ hv
    unfold Value.replaceDead at hv ⊢
    rw [Value.mapOptLifetimes_substTy hcl'', hv]
    simp only [Value.subst, Subst.shift_eq_of_LC
      (σ := ⟨id, fun a => (ty'' a).mapOptLifetimes (Γ.ctx.substDead γ)⟩) hcl₃,
      lftVarConstraints_map_rename_id]
    rfl
  have hXs : ∀ v, v = τ_fn ∨ v = τ'_fn → ∀ x ∈ (v.subst ⟨id, ty''⟩).allLifetimes,
      x ∈ X ∨ x ∈ Ks := by
    intro v hv x hx
    rcases Value.allLifetimes_substTy hcl'' v x hx with hx' | ⟨a, ha, hx'⟩
    · refine Or.inl ?_
      rcases hv with rfl | rfl
      · exact Finset.mem_union_left _ (Finset.mem_union_right _ hx')
      · exact Finset.mem_union_right _ hx'
    · have haA : a ∈ A := by
        rcases hv with rfl | rfl
        · exact Finset.mem_union_left _ ha
        · exact Finset.mem_union_right _ ha
      rcases hty''A a haA x hx' with ⟨hx'', -⟩ | hx''
      · exact Or.inl hx''
      · exact Or.inr hx''
  have hXs' : ∀ x ∈ (τ_fn.subst ⟨id, ty''⟩).allLifetimes ∪
      (τ'_fn.subst ⟨id, ty''⟩).allLifetimes, x ∈ X ∨ x ∈ Ks := by
    intro x hx
    rcases Finset.mem_union.mp hx with hx | hx
    · exact hXs _ (Or.inl rfl) x hx
    · exact hXs _ (Or.inr rfl) x hx
  have hγ'' : γ ∉ Γ.lifetimes ∪ (τ_fn.subst ⟨id, ty''⟩).allLifetimes ∪
      (τ'_fn.subst ⟨id, ty''⟩).allLifetimes := by
    intro hm
    rw [Finset.union_assoc] at hm
    rcases Finset.mem_union.mp hm with hm | hm
    · exact hγ (Finset.mem_union_left _ (Finset.mem_union_left _ hm))
    · rcases hXs' γ hm with hm | hm
      · exact hγ hm
      · exact (hKsX γ hm).2.1 rfl
  have hfr'' : Fresh n' βs ((Γ.seal.freshBelow γ).lifetimes ∪
      (τ_fn.subst ⟨id, ty''⟩).allLifetimes ∪ (τ'_fn.subst ⟨id, ty''⟩).allLifetimes) := by
    refine Fresh.of_forall hfr.1 hfr.2.1 fun β hβ hm => ?_
    rw [Finset.union_assoc] at hm
    rcases Finset.mem_union.mp hm with hm | hm
    · exact hfr.not_mem hβ (Finset.mem_union_left _ (Finset.mem_union_left _ hm))
    · rcases hXs' β hm with hm | hm
      · rcases Finset.mem_union.mp hm with hm | hm
        · rcases Finset.mem_union.mp hm with hm | hm
          · exact hfr.not_mem hβ (Finset.mem_union_left _ (Finset.mem_union_left _ (hΓ₁L β hm)))
          · exact hfr.not_mem hβ (Finset.mem_union_left _ (Finset.mem_union_right _ hm))
        · exact hfr.not_mem hβ (Finset.mem_union_right _ hm)
      · exact (hKsX β hm).2.2.2 hβ
  have hδ'' : δ ∉ ((Γ.seal.freshBelow γ).extend βs
      (LftVarConstraint.openFree (βs.map some) C')).lifetimes ∪
      (τ_fn.subst ⟨id, ty''⟩).allLifetimes ∪ (τ'_fn.subst ⟨id, ty''⟩).allLifetimes := by
    intro hm
    rw [Finset.union_assoc] at hm
    rcases Finset.mem_union.mp hm with hm | hm
    · exact hδ (Finset.mem_union_left _ (Finset.mem_union_left _ hm))
    · rcases hXs' δ hm with hm | hm
      · rcases Finset.mem_union.mp hm with hm | hm
        · rcases Finset.mem_union.mp hm with hm | hm
          · exact hδ (Finset.mem_union_left _ (Finset.mem_union_left _ (hΓ₂L δ hm)))
          · exact hδ (Finset.mem_union_left _ (Finset.mem_union_right _ hm))
        · exact hδ (Finset.mem_union_right _ hm)
      · exact (hKsX δ hm).2.2.1 rfl
  have hmid : LLBCA.ExtSubtype μ D Δ Γ Α m (τ_fn.subst ⟨id, ty''⟩) (τ'_fn.subst ⟨id, ty''⟩) :=
    .fnPtr (hnf₀.substTy hI'') (hnf₁.substTy hI'') hγ'' rfl (hrd hv₀) (hrd hv₁)
      (by simpa using hlen) hfr'' hC' rfl hδ'' rfl hιlen hιlive hC hsat hargs hret
  -- undo the renaming of the instantiated variables
  have hρs : ∀ x ∈ X, ρ.symm x = x := fun x hx => by
    rw [Equiv.symm_apply_eq]; exact (hρX x hx).symm
  have hρin : ∀ x, ρ.symm x ∈ X → ρ.symm x = x := by
    intro x hx
    have h := hρX _ hx
    rw [Equiv.apply_symm_apply] at h
    exact h.symm
  have hliveX : ∀ x ∈ Γ.ctx.live, x ∈ X := fun x hx =>
    hΓX x (Finset.mem_union_left _ (hliveL _ x hx))
  have hm : LftMorph (Option.map ρ.symm) Γ.ctx Γ.ctx := by
    refine ⟨fun k hk => ?_, fun x hx => ?_, rfl, ⟨S, fun x hx => ⟨?_, fun a ha => ?_⟩⟩⟩
    · simp only [Option.map_some, hρs _ (hliveX _ (Γ.ctx.liveValid k hk).1),
        hρs _ (hliveX _ (Γ.ctx.liveValid k hk).2)]
      exact .assum hk
    · simp only [Option.map_some]
      exact .mem fun hl => hx (by rw [← hρin x (hliveX _ hl)]; exact hl)
    · have hx' : ρ.symm x = x := by rw [Equiv.symm_apply_eq]; exact (hS x hx).symm
      simp only [Option.map_some, hx']
    · rcases a with _ | b
      · cases ha
      · simp only [Option.map_some, Option.some.injEq] at ha
        rw [(Equiv.symm_apply_eq ρ).mp ha, hS x hx]
  have hM : ExtMorph ρ.symm Γ Γ := by
    have hEX : ∀ x ∈ Γ.exists, x ∈ X := fun x hx => hΓX x (hI.tidy.lifetimes x hx)
    refine ⟨hm, fun x hx => ?_, fun x hx => Or.inl ?_, fun x hx => Or.inl ?_,
      fun x hx => ?_, fun x hx => ?_, fun x _ y _ h => ρ.symm.injective h,
      fun x hx hl => ?_, hI.tidy.lifetimes⟩
    · rw [← hρin x (hΓX _ (Finset.mem_union_right _ hx))]; exact hx
    · rw [← hρin x (hEX _ (Finset.mem_union_left _ hx))]; exact hx
    · rw [← hρin x (hEX _ (Finset.mem_union_right _ hx))]; exact hx
    · rw [hρs x (hEX _ (Finset.mem_union_left _ hx))]; exact hx
    · rw [hρs x (hEX _ (Finset.mem_union_right _ hx))]; exact hx
    · rw [hρs x (hEX _ hx)]; exact hI.uncon x hx hl
  have hAlpha : ExtMorph.AlphaRel ρ.symm Γ.ctx Α Α := by
    intro β hβ
    rcases β with _ | b
    · exact Or.inr hβ
    · by_cases hb : ρ.symm b = b
      · exact Or.inr (by simpa only [Option.map_some, hb] using hβ)
      · refine Or.inl ?_
        simp only [Option.map_some]
        exact .mem fun hl => hb (hρin b (hliveX _ hl))
  have hcol := hmid.collapses hM hAlpha
  have hback : ∀ v, v = τ_fn ∨ v = τ'_fn →
      (v.subst ⟨id, ty''⟩).substLifetimes ρ.symm = v.subst ⟨id, ty⟩ := by
    intro v hv
    have hvX : ∀ x ∈ v.allLifetimes, x ∈ X := by
      intro x hx
      rcases hv with rfl | rfl
      · exact Finset.mem_union_left _ (Finset.mem_union_right _ hx)
      · exact Finset.mem_union_right _ hx
    have hvA : ∀ a ∈ v.typeVars, a ∈ A := by
      intro a ha
      rcases hv with rfl | rfl
      · exact Finset.mem_union_left _ ha
      · exact Finset.mem_union_right _ ha
    rw [Value.substLifetimes_substTy hcl'' ρ.symm v,
      Value.substLifetimes_eq_self fun x hx => hρs x (hvX x hx)]
    refine LLBCA.Call.subst_congr_ty (σ := ⟨id, fun a => (ty'' a).substLifetimes ρ.symm⟩)
      (σ' := ⟨id, ty⟩) rfl fun a ha => ?_
    show (ty'' a).substLifetimes ρ.symm = ty a
    simp only [ty'', if_pos (hvA a ha), Value.substLifetimes_comp]
    rw [show (⇑ρ.symm ∘ ⇑ρ) = id from funext ρ.symm_apply_apply, Value.substLifetimes_id]
  rw [hback τ_fn (Or.inl rfl), hback τ'_fn (Or.inr rfl)] at hcol
  exact hcol

/-! ### The instantiation -/

/-- The component of a well-formed closed value is well formed and closed. -/
local macro "wfc " h:term : tactic =>
  `(tactic| exact Value.WellFormedL.toV $h (by lcv_close))

/-- The literal types carry no type variable. -/
theorem Literal.Val.toType_substTy (lit : Literal.Val) (ty : String → Value) :
    lit.toType.subst ⟨id, ty⟩ = lit.toType := by
  unfold Literal.Val.toType
  simp only [Value.subst]

theorem Value.WellFormedV.lit {D : DeclCtx} {Δ : TyVarCtx} (l : Literal.Ty) :
    (Value.lit l).WellFormedV D Δ :=
  ⟨by simp [Value.Closed, Value.ClosedIn], by rw [Value.WellFormedL.lit_iff]; trivial⟩

open ExtLftCtx

mutual

/-- **Extended subtyping commutes with the instantiation of the type variables.** -/
theorem _root_.BorrowCheck.LLBCA.ExtSubtype.substTy {D : DeclCtx} (hD : D.WellFormed)
    {Δ_d Δ : TyVarCtx} {Γ : ExtLftCtx} {Α : LftSet} {m : SubtypeMode} {τ τ' : Value}
    (h : LLBCA.ExtSubtype μ D Δ_d Γ Α m τ τ') :
    LLBCA.ExtSubtype.SubstTys μ D Δ_d Δ Γ Α m τ τ' := by
  match h with
  | .refl h₀ h₁ hnf =>
      intro ty hI _ _ _
      subst h₀ h₁
      exact .refl rfl rfl (hnf.substTy hI)
  | .literalValue h₀ h₁ =>
      intro ty _ _ _ _
      subst h₀ h₁
      rw [Literal.Val.toType_substTy]
      exact .literalValue (by simp only [Value.subst]) rfl
  | .transRule h₀ h₁ =>
      have ih_h₀ := h₀.substTy (Δ := Δ) hD
      have ih_h₁ := h₁.substTy (Δ := Δ) hD
      intro ty hI hF hw₁ hw₂
      have hwm := h₀.wellFormedV_fwd hD hw₁
      exact .transRule (ih_h₀ hI.toSeal (fun hm => (hF hm).toSeal) hw₁ hwm)
        (ih_h₁ hI.toSeal (fun hm => (hF hm).toSeal) hwm hw₂)
  | .mutBorrow h₀ h₁ hle hnf hp hc =>
      have ih_hp := hp.substTy (Δ := Δ) hD
      have ih_hc := hc.substTy (Δ := Δ) hD
      intro ty hI hF hw₁ hw₂
      subst h₀ h₁
      simp only [Value.subst, optLftVar_map_rename_id]
      have hc₁ := hw₁.closed
      have hc₂ := hw₂.closed
      have hl₁ := Value.WellFormedL.mutBorrow_iff.mp hw₁.toL
      have hl₂ := Value.WellFormedL.mutBorrow_iff.mp hw₂.toL
      exact .mutBorrow rfl rfl hle hnf
        (ih_hp hI.toSeal (fun hm => (hF hm).toSeal) (by wfc hl₂.2.1) (by wfc hl₁.2.1))
        (ih_hc (hI.sealIfDead _ _ _) (fun hm => (hF hm).sealIfDead _ _ _) (by wfc hl₁.2.2)
          (by wfc hl₂.2.2))
  | .shrBorrow h₀ h₁ hle hnf hs =>
      have ih_hs := hs.substTy (Δ := Δ) hD
      intro ty hI hF hw₁ hw₂
      subst h₀ h₁
      simp only [Value.subst, optLftVar_map_rename_id]
      have hc₁ := hw₁.closed
      have hc₂ := hw₂.closed
      exact .shrBorrow rfl rfl hle hnf (ih_hs hI.toSeal
        (fun hm => (hF (SubtypeMode.ne_fnptr_of_share hm)).toSeal)
        (by wfc Value.WellFormedL.shrBorrow_iff.mp hw₁.toL)
        (by wfc Value.WellFormedL.shrBorrow_iff.mp hw₂.toL))
  | .mutLoan h₀ h₁ hle hnf hs =>
      have ih_hs := hs.substTy (Δ := Δ) hD
      intro ty hI hF hw₁ hw₂
      subst h₀ h₁
      simp only [Value.subst, optLftVar_map_rename_id]
      have hc₁ := hw₁.closed
      have hc₂ := hw₂.closed
      exact .mutLoan rfl rfl hle hnf (ih_hs hI.toSeal (fun hm => (hF hm).toSeal)
        (by wfc Value.WellFormedL.mutLoan_iff.mp hw₁.toL)
        (by wfc Value.WellFormedL.mutLoan_iff.mp hw₂.toL))
  | .resBorrow h₀ h₁ ha hb hnf hp hf =>
      have ih_hp := hp.substTy (Δ := Δ) hD
      have ih_hf := hf.substTy (Δ := Δ) hD
      intro ty hI hF hw₁ hw₂
      subst h₀ h₁
      simp only [Value.subst, optLftVar_map_rename_id]
      have hc₁ := hw₁.closed
      have hc₂ := hw₂.closed
      have hl₁ := Value.WellFormedL.resBorrow_iff.mp hw₁.toL
      have hl₂ := Value.WellFormedL.resBorrow_iff.mp hw₂.toL
      exact .resBorrow rfl rfl ha hb hnf
        (ih_hp hI.toSeal (fun hm => (hF hm).toSeal) (by wfc hl₁.2.1) (by wfc hl₂.2.1))
        (ih_hf hI.toSeal (fun hm => (hF hm).toSeal) (by wfc hl₂.2.2) (by wfc hl₁.2.2))
  | .resBorrowActivate h₀ h₁ hm hd hnf =>
      intro ty _ _ _ _
      subst h₀ h₁
      simp only [Value.subst, optLftVar_map_rename_id]
      exact .resBorrowActivate rfl rfl hm hd hnf
  | .resBorrowRight h₀ h₁ hnf =>
      intro ty _ _ _ _
      subst h₀ h₁
      simp only [Value.subst, optLftVar_map_rename_id]
      exact .resBorrowRight rfl rfl hnf
  | .resLoan h₀ h₁ ha hb hnf hp hc hf =>
      have ih_hp := hp.substTy (Δ := Δ) hD
      have ih_hc := hc.substTy (Δ := Δ) hD
      have ih_hf := hf.substTy (Δ := Δ) hD
      intro ty hI hF hw₁ hw₂
      subst h₀ h₁
      simp only [Value.subst, optLftVar_map_rename_id]
      have hc₁ := hw₁.closed
      have hc₂ := hw₂.closed
      have hl₁ := Value.WellFormedL.resLoan_iff.mp hw₁.toL
      have hl₂ := Value.WellFormedL.resLoan_iff.mp hw₂.toL
      exact .resLoan rfl rfl ha hb hnf
        (ih_hp hI.toSeal (fun hm => (hF hm).toSeal) (by wfc hl₂.2.2.1) (by wfc hl₁.2.2.1))
        (ih_hc (hI.sealIfDead _ _ _) (fun hm => (hF hm).sealIfDead _ _ _)
          (by wfc hl₁.2.2.2.1) (by wfc hl₂.2.2.2.1))
        (ih_hf hI.toSeal (fun hm => (hF hm).toSeal) (by wfc hl₁.2.2.2.2)
          (by wfc hl₂.2.2.2.2))
  | .resLoanActivate h₀ h₁ hm hd hle hnf hcf hfg hf =>
      have ih_hfg := hfg.substTy (Δ := Δ) hD
      have ih_hf := hf.substTy (Δ := Δ) hD
      intro ty hI hF hw₁ hw₂
      subst h₀ h₁
      simp only [Value.subst, optLftVar_map_rename_id]
      have hc₁ := hw₁.closed
      have hc₂ := hw₂.closed
      have hl₁ := Value.WellFormedL.resLoan_iff.mp hw₁.toL
      have hwc : _ := Value.WellFormedL.toV hl₁.2.2.2.1 (by lcv_close)
      have hwf : _ := Value.WellFormedL.toV hl₁.2.2.2.2 (by lcv_close)
      have hfg' := ih_hfg hI (hF hm) (fun _ h => by cases h)
        (by wfc Value.WellFormedL.mutBorrow_iff.mpr ⟨hl₁.1, hl₁.2.2.1, hl₁.2.2.2.1⟩)
      simp only [Value.subst, optLftVar_map_rename_id] at hfg'
      exact .resLoanActivate rfl rfl hm hd hle hnf
        (LLBCA.Call.compat_subst_of_closed (σ := ⟨id, ty⟩) hD hI.closed hwc.arityOk hcf) hfg'
        (ih_hf hI.toSeal (fun hm => (hF hm).toSeal) hwf
          (by wfc Value.WellFormedL.mutLoan_iff.mp hw₂.toL))
  | .resLoanDeadRight h₀ h₁ hm hd hnf hnp hnc hpc hcf =>
      intro ty hI _ _ hw₂
      subst h₀ h₁
      simp only [Value.subst, optLftVar_map_rename_id]
      have hc₂ := hw₂.closed
      have hl₂ := Value.WellFormedL.resLoan_iff.mp hw₂.toL
      have hwp : _ := Value.WellFormedL.toV hl₂.2.2.1 (by lcv_close)
      have hwc : _ := Value.WellFormedL.toV hl₂.2.2.2.1 (by lcv_close)
      exact .resLoanDeadRight rfl rfl hm hd hnf (hnp.substTy hI) (hnc.substTy hI)
        (LLBCA.Call.compat_subst_of_closed (σ := ⟨id, ty⟩) hD hI.closed hwp.arityOk hpc)
        (LLBCA.Call.compat_subst_of_closed (σ := ⟨id, ty⟩) hD hI.closed hwc.arityOk hcf)
  | .shrLoan h₀ h₁ hle hnf hs =>
      have ih_hs := hs.substTy (Δ := Δ) hD
      intro ty hI hF hw₁ hw₂
      subst h₀ h₁
      simp only [Value.subst, optLftVar_map_rename_id]
      have hc₁ := hw₁.closed
      have hc₂ := hw₂.closed
      exact .shrLoan rfl rfl hle hnf (ih_hs hI.toSeal (fun hm => (hF hm).toSeal)
        (by wfc Value.WellFormedL.shrLoan_iff.mp hw₁.toL)
        (by wfc Value.WellFormedL.shrLoan_iff.mp hw₂.toL))
  | .shrLoanSubsumed h₀ h₁ hm hβ hle hnf hs =>
      have ih_hs := hs.substTy (Δ := Δ) hD
      intro ty hI hF hw₁ hw₂
      subst h₀ h₁
      simp only [Value.subst, optLftVar_map_rename_id]
      have hc₁ := hw₁.closed
      exact .shrLoanSubsumed rfl rfl hm hβ hle hnf (ih_hs hI.toSeal (fun hm => (hF hm).toSeal)
        (by wfc Value.WellFormedL.shrLoan_iff.mp hw₁.toL) hw₂)
  | .box h₀ h₁ hs =>
      have ih_hs := hs.substTy (Δ := Δ) hD
      intro ty hI hF hw₁ hw₂
      subst h₀ h₁
      simp only [Value.subst]
      have hc₁ := hw₁.closed
      have hc₂ := hw₂.closed
      exact .box rfl rfl (ih_hs hI hF
        (by wfc Value.WellFormedL.box_iff.mp hw₁.toL)
        (by wfc Value.WellFormedL.box_iff.mp hw₂.toL))
  | .bot h₀ h₁ hf hc hm =>
      have ih_hf := hf.substTy (Δ := Δ) hD
      intro ty hI hF hw₁ _
      subst h₀ h₁
      simp only [Value.subst]
      have hc' := (LLBCA.Call.compat_subst_of_closed (σ := ⟨id, ty⟩) hD hI.closed hw₁.arityOk hc.symm).symm
      by_cases hfn : m = .fnptr
      · obtain ⟨τ'', rfl⟩ := hm hfn
        simp only [Value.subst] at hc' ⊢
        exact .bot rfl rfl (.bot rfl) hc' fun _ => ⟨τ''.subst ⟨id, ty⟩, rfl⟩
      · refine .bot rfl rfl (ih_hf hI (hF hfn) (fun _ h => by cases h) hw₁) hc'
          fun h => absurd h hfn
  | .mutLoanDeadLeft h₀ h₁ hm hd hs =>
      have ih_hs := hs.substTy (Δ := Δ) hD
      intro ty hI hF hw₁ hw₂
      subst h₀ h₁
      simp only [Value.subst, optLftVar_map_rename_id]
      have hc₁ := hw₁.closed
      exact .mutLoanDeadLeft rfl rfl hm hd (ih_hs hI hF
        (by wfc Value.WellFormedL.mutLoan_iff.mp hw₁.toL) hw₂)
  | .shrLoanDeadLeft h₀ h₁ hm hd hs =>
      have ih_hs := hs.substTy (Δ := Δ) hD
      intro ty hI hF hw₁ hw₂
      subst h₀ h₁
      simp only [Value.subst, optLftVar_map_rename_id]
      have hc₁ := hw₁.closed
      exact .shrLoanDeadLeft rfl rfl hm hd (ih_hs hI.toSeal (fun hm => (hF hm).toSeal)
        (by wfc Value.WellFormedL.shrLoan_iff.mp hw₁.toL) hw₂)
  | .mutLoanRight h₀ h₁ hm hnf hs hf =>
      have ih_hs := hs.substTy (Δ := Δ) hD
      have ih_hf := hf.substTy (Δ := Δ) hD
      intro ty hI hF hw₁ hw₂
      subst h₀ h₁
      simp only [Value.subst, optLftVar_map_rename_id]
      have hc₂ := hw₂.closed
      exact .mutLoanRight rfl rfl hm hnf (ih_hs (hI.sealKill _) (fun hm => (hF hm).sealKill _)
        hw₁ (by wfc Value.WellFormedL.mutLoan_iff.mp hw₂.toL))
        (ih_hf hI (hF hm) (fun _ h => by cases h) hw₁)
  | .mutLoanSame h₀ h₁ hnf hs =>
      have ih_hs := hs.substTy (Δ := Δ) hD
      intro ty hI hF hw₁ hw₂
      subst h₀ h₁
      simp only [Value.subst, optLftVar_map_rename_id]
      have hc₂ := hw₂.closed
      exact .mutLoanSame rfl rfl hnf (ih_hs hI.toSeal (fun hm => (hF hm).toSeal) hw₁
        (by wfc Value.WellFormedL.mutLoan_iff.mp hw₂.toL))
  | .shrLoanRight h₀ h₁ hnf hs =>
      have ih_hs := hs.substTy (Δ := Δ) hD
      intro ty hI hF hw₁ hw₂
      subst h₀ h₁
      simp only [Value.subst, optLftVar_map_rename_id]
      have hc₂ := hw₂.closed
      exact .shrLoanRight rfl rfl hnf (ih_hs hI.toSeal (fun hm => (hF hm).toSeal) hw₁
        (by wfc Value.WellFormedL.shrLoan_iff.mp hw₂.toL))
  | .tuple h₀ h₁ hlen hsplit hlenΓ hall =>
      have ih_hall := fun x0 x1 => (hall x0 x1).substTy (Δ := Δ) hD
      intro ty hI hF hw₁ hw₂
      subst h₀ h₁
      simp only [Value.subst]
      have hc₁ := hw₁.closed
      have hc₂ := hw₂.closed
      have hl₁ := Value.WellFormedL.tuple_iff.mp hw₁.toL
      have hl₂ := Value.WellFormedL.tuple_iff.mp hw₂.toL
      refine .tuple rfl rfl (by simpa using hlen) hsplit (by simpa using hlenΓ) fun i hi => ?_
      have hi' := hi
      rw [List.length_map] at hi'
      simp only [List.getElem_map]
      exact (ih_hall i hi') (hI.split_child hsplit i (by omega))
        (fun hm => (hF hm).split_child hsplit i (by omega))
        ((hl₁ _ (List.getElem_mem hi')).toV (by lcv_close))
        ((hl₂ _ (List.getElem_mem (hlen ▸ hi'))).toV (by lcv_close))
  | .adt h₀ h₁ hd hlenα hlenτ hα hnfα hnfτ hτ =>
      have ih_hτ := fun x0 x1 => (hτ x0 x1).substTy (Δ := Δ) hD
      intro ty hI hF hw₁ hw₂
      subst h₀ h₁
      simp only [Value.subst, optLftVar_map_rename_id, List.map_id']
      have hc₁ := hw₁.closed
      have hc₂ := hw₂.closed
      have hl₁ := (Value.WellFormedL.adt_iff.mp hw₁.toL).2
      have hl₂ := (Value.WellFormedL.adt_iff.mp hw₂.toL).2
      refine .adt rfl rfl hd hlenα (by simpa using hlenτ) hα hnfα (fun j hj => ?_)
        fun j hj => ?_
      · have hj' := hj
        rw [List.length_map] at hj'
        simp only [List.getElem_map]
        exact ⟨(hnfτ j hj').1.substTy hI, (hnfτ j hj').2.substTy hI⟩
      · have hj' := hj
        rw [List.length_map] at hj'
        simp only [List.getElem_map]
        exact (ih_hτ j hj') hI.toSeal
          (fun hm => (hF (TypeDecl.ne_fnptr_of_adtMode hm)).toSeal)
          ((hl₁ _ (List.getElem_mem hj')).toV (by lcv_close))
          ((hl₂ _ (List.getElem_mem (hlenτ ▸ hj'))).toV (by lcv_close))
  | .cons h₀ h₁ hlenτ hct hlenυ hsplit hlenΓ hall =>
      have ih_hall := fun x0 x1 => (hall x0 x1).substTy (Δ := Δ) hD
      intro ty hI hF hw₁ hw₂
      subst h₀ h₁
      simp only [Value.subst]
      have hc₁ := hw₁.closed
      have hc₂ := hw₂.closed
      have hl₁ := Value.WellFormedL.cons_iff.mp hw₁.toL
      have hl₂ := Value.WellFormedL.cons_iff.mp hw₂.toL
      refine .cons rfl rfl (by simpa using hlenτ) (fun j hj => ?_) (by simpa using hlenυ)
        hsplit (by simpa using hlenΓ) fun k hk => ?_
      · have hj' := hj
        rw [List.length_map] at hj'
        simp only [List.getElem_map]
        exact LLBCA.Call.compat_subst_of_closed (σ := ⟨id, ty⟩) hD hI.closed
          (Value.WellFormedL.arityOk (hl₁.1 _ (List.getElem_mem hj'))) (hct j hj')
      · have hk' := hk
        rw [List.length_map] at hk'
        simp only [List.getElem_map]
        exact (ih_hall k hk') (hI.split_child hsplit k (by omega))
          (fun hm => (hF hm).split_child hsplit k (by omega))
          ((hl₁.2.2 _ (List.getElem_mem hk')).toV (by lcv_close))
          ((hl₂.2.2 _ (List.getElem_mem (hlenυ ▸ hk'))).toV (by lcv_close))
  | @LLBCA.ExtSubtype.consAdt _ _ _ _ _ _ _ _ _ T_d n αs' τs τs' υs _ γs _ h₀ h₁ hd hlenα hlenτ
      hct hn hγlen hγ hnd hnα hnτ hτf hlenυ hsplit hlenΓ hall =>
      have ih_hall := fun x0 x1 x2 => (hall x0 x1 x2).substTy (Δ := Δ) hD
      intro ty hI hF hw₁ hw₂
      subst h₀ h₁ hτf
      simp only [Value.subst, optLftVar_map_rename_id, List.map_id']
      have hc₁ := hw₁.closed
      have hc₂ := hw₂.closed
      have hl₁ := Value.WellFormedL.cons_iff.mp hw₁.toL
      obtain ⟨⟨T_d', hd', -, hlenτ'⟩, hl₂⟩ := Value.WellFormedL.adt_iff.mp hw₂.toL
      obtain rfl := hd.unique hd'
      have hfs := LLBCA.Call.fieldTypes_subst (σ := ⟨id, ty⟩) (n := n) (αs := αs')
        (τs := τs') (γs := γs.map some) hD hd hlenτ'.le
      have hfs' : T_d.fieldTypes n αs' (τs'.map (Value.subst ⟨id, ty⟩)) (γs.map some) =
          (T_d.fieldTypes n αs' τs' (γs.map some)).map (Value.subst ⟨id, ty⟩) := by
        simpa only [Option.map_id, List.map_id, List.map_nil] using hfs.symm
      have hI' := hI.withHide (X := Γ.hide \ γs.toFinset) Finset.sdiff_subset
      refine .consAdt rfl rfl hd hlenα (by simpa using hlenτ) (fun j hj => ?_) hn hγlen hγ hnd
        hnα (fun j hj => ?_) hfs' (by simpa using hlenυ) hsplit
        (by simpa using hlenΓ) fun k hk hk' => ?_
      · have hj' := hj
        rw [List.length_map] at hj'
        simp only [List.getElem_map]
        exact LLBCA.Call.compat_subst_of_closed (σ := ⟨id, ty⟩) hD hI.closed
          (Value.WellFormedL.arityOk (hl₁.1 _ (List.getElem_mem hj'))) (hct j hj')
      · have hj' := hj
        rw [List.length_map] at hj'
        simp only [List.getElem_map]
        exact (hnτ j hj').substTy hI
      · have hk₁ : k < υs.length := by simpa using hk
        have hkf : k < (T_d.fieldTypes n αs' τs' (γs.map some)).length := by
          simpa only [List.length_map] using hk'
        have wk := (TypeDecl.fieldTypes_substSymbols_ext hD hd hn hw₂ id k hkf).2.1
        have hih := (ih_hall k hk₁ hkf) (hI'.split_child hsplit k (by omega))
          (fun hm => ((hF hm).withHide Finset.sdiff_subset).split_child hsplit k (by omega))
          ((hl₁.2.2 _ (List.getElem_mem hk₁)).toV (by lcv_close)) wk
        simp only [List.getElem_map]
        exact hih
  | @LLBCA.ExtSubtype.adtStruct _ _ _ _ _ _ _ _ _ T_d αs τs τs' υs _ γs _ h₀ h₁ hd hlenα hn1
      hlenτ hct hγlen hγ hnd hnα hnτ hτf hlenυ hsplit hlenΓ hall =>
      have ih_hall := fun x0 x1 x2 => (hall x0 x1 x2).substTy (Δ := Δ) hD
      intro ty hI hF hw₁ hw₂
      subst h₀ h₁ hτf
      simp only [Value.subst, optLftVar_map_rename_id, List.map_id']
      have hc₁ := hw₁.closed
      have hc₂ := hw₂.closed
      obtain ⟨⟨T_d', hd', -, hlenτ'⟩, hl₁⟩ := Value.WellFormedL.adt_iff.mp hw₁.toL
      obtain rfl := hd.unique hd'
      have hl₂ := Value.WellFormedL.cons_iff.mp hw₂.toL
      have hn : 0 < T_d.constructors.length := by omega
      have hfs := LLBCA.Call.fieldTypes_subst (σ := ⟨id, ty⟩) (n := 0) (αs := αs)
        (τs := τs) (γs := γs.map some) hD hd hlenτ'.le
      have hfs' : T_d.fieldTypes 0 αs (τs.map (Value.subst ⟨id, ty⟩)) (γs.map some) =
          (T_d.fieldTypes 0 αs τs (γs.map some)).map (Value.subst ⟨id, ty⟩) := by
        simpa only [Option.map_id, List.map_id, List.map_nil] using hfs.symm
      have hI' := hI.withReveal (X := Γ.reveal \ γs.toFinset) Finset.sdiff_subset
      refine .adtStruct rfl rfl hd hlenα hn1 (by simpa using hlenτ) (fun j hj => ?_) hγlen hγ
        hnd hnα (fun j hj => ?_) hfs' (by simpa using hlenυ) hsplit
        (by simpa using hlenΓ) fun k hk hk' => ?_
      · have hj' := hj
        rw [List.length_map] at hj'
        simp only [List.getElem_map]
        exact LLBCA.Call.compat_subst_of_closed (σ := ⟨id, ty⟩) hD hI.closed
          (Value.WellFormedL.arityOk (hl₁ _ (List.getElem_mem hj'))) (hct j hj')
      · have hj' := hj
        rw [List.length_map] at hj'
        simp only [List.getElem_map]
        exact (hnτ j hj').substTy hI
      · have hk₁ : k < υs.length := by simpa using hk
        have hkf : k < (T_d.fieldTypes 0 αs τs (γs.map some)).length := by
          simpa only [List.length_map] using hk'
        have wk := (TypeDecl.fieldTypes_substSymbols_ext hD hd hn hw₁ id k hkf).2.1
        have hih := (ih_hall k hk₁ hkf) (hI'.split_child hsplit k (by omega))
          (fun hm => ((hF hm).withReveal Finset.sdiff_subset).split_child hsplit k (by omega))
          wk ((hl₂.2.2 _ (List.getElem_mem hk₁)).toV (by lcv_close))
        simp only [List.getElem_map]
        exact hih
  | .fnPtr hnf₀ hnf₁ hγ hΓ₁ hv₀ hv₁ hlen hfr hC' hΓ₂ hδ hΓ₃ hιlen hιlive hC hsat hargs hret =>
      exact LLBCA.ExtSubtype.substTy_fnPtr hD hnf₀ hnf₁ hγ hΓ₁ hv₀ hv₁ hlen hfr hC' hΓ₂ hδ hΓ₃
        hιlen hιlive hC hsat (fun k hk => (hargs k hk).substTy (Δ := Δ) hD)
        (hret.substTy (Δ := Δ) hD)
  | .symbolicElim h₀ h₁ hm =>
      intro ty _ _ _ _
      subst h₀ h₁
      simp only [Value.subst]
      exact .symbolicElim rfl rfl hm
  | .symbolicSubtype h₀ h₁ hm hs =>
      have ih_hs := hs.substTy (Δ := Δ) hD
      intro ty hI hF _ _
      subst h₀ h₁
      simp only [Value.subst]
      have h' := ih_hs hI hF (Value.WellFormedV.lit _) (Value.WellFormedV.lit _)
      simp only [Value.subst] at h'
      exact .symbolicSubtype rfl rfl hm h'
  | .ifThenElse h₀ h₁ hs₀ hs₁ =>
      have ih_hs₀ := hs₀.substTy (Δ := Δ) hD
      have ih_hs₁ := hs₁.substTy (Δ := Δ) hD
      intro ty hI hF hw₁ hw₂
      subst h₀ h₁
      simp only [Value.subst]
      have hc₁ := hw₁.closed
      have hc₂ := hw₂.closed
      have hl₁ := Value.WellFormedL.ifThenElse_iff.mp hw₁.toL
      have hl₂ := Value.WellFormedL.ifThenElse_iff.mp hw₂.toL
      exact .ifThenElse rfl rfl
        (ih_hs₀ hI hF (by wfc hl₁.2.1) (by wfc hl₂.2.1))
        (ih_hs₁ hI hF (by wfc hl₁.2.2) (by wfc hl₂.2.2))
  | .sharedShrLoanLeft hm h₀ h₁ hs =>
      have ih_hs := hs.substTy (Δ := Δ) hD
      intro ty hI hF hw₁ hw₂
      subst h₀ h₁
      simp only [Value.subst, optLftVar_map_rename_id]
      have hc₁ := hw₁.closed
      exact .sharedShrLoanLeft hm rfl rfl (ih_hs hI.toSeal
        (fun hm' => (hF (by rw [hm]; exact hm')).toSeal)
        (by wfc Value.WellFormedL.shrLoan_iff.mp hw₁.toL) hw₂)
  | .sharedBot hm h₀ h₁ hc =>
      intro ty hI _ hw₁ _
      subst h₀ h₁
      simp only [Value.subst]
      exact .sharedBot hm rfl rfl (LLBCA.Call.compat_subst_of_closed (σ := ⟨id, ty⟩) hD hI.closed hw₁.arityOk hc)
  | .sharedMutLoanRight hm h₀ h₁ hnf hs =>
      have ih_hs := hs.substTy (Δ := Δ) hD
      intro ty hI hF hw₁ hw₂
      subst h₀ h₁
      simp only [Value.subst, optLftVar_map_rename_id]
      have hc₂ := hw₂.closed
      exact .sharedMutLoanRight hm rfl rfl hnf (ih_hs (hI.sealKill _)
        (fun hm' => (hF (by rw [hm]; exact hm')).sealKill _) hw₁
        (by wfc Value.WellFormedL.mutLoan_iff.mp hw₂.toL))
  | .sharedResLoan hm h₀ h₁ ha hb hnf hpc hc hf =>
      have ih_hc := hc.substTy (Δ := Δ) hD
      have ih_hf := hf.substTy (Δ := Δ) hD
      intro ty hI hF hw₁ hw₂
      subst h₀ h₁
      simp only [Value.subst, optLftVar_map_rename_id]
      have hc₁ := hw₁.closed
      have hc₂ := hw₂.closed
      have hl₁ := Value.WellFormedL.resLoan_iff.mp hw₁.toL
      have hl₂ := Value.WellFormedL.resLoan_iff.mp hw₂.toL
      have hwp₁ : _ := Value.WellFormedL.toV hl₁.2.2.1 (by lcv_close)
      have hF' : SubtypeMode.shared ≠ .fnptr → ForgetOk D Δ_d Δ ty Γ :=
        fun hm' => hF (by rw [hm]; exact hm')
      exact .sharedResLoan hm rfl rfl ha hb hnf
        (LLBCA.Call.compat_subst_of_closed (σ := ⟨id, ty⟩) hD hI.closed hwp₁.arityOk hpc)
        (ih_hc (hI.sealIfDead _ _ _) (fun hm' => (hF' hm').sealIfDead _ _ _)
          (by wfc hl₁.2.2.2.1) (by wfc hl₂.2.2.2.1))
        (ih_hf hI.toSeal (fun hm' => (hF' hm').toSeal) (by wfc hl₁.2.2.2.2)
          (by wfc hl₂.2.2.2.2))
  | .sharedResLoanActivate hm h₀ h₁ hd hnf hpc hcf =>
      intro ty hI _ hw₁ _
      subst h₀ h₁
      simp only [Value.subst, optLftVar_map_rename_id]
      have hc₁ := hw₁.closed
      have hl₁ := Value.WellFormedL.resLoan_iff.mp hw₁.toL
      have hwp : _ := Value.WellFormedL.toV hl₁.2.2.1 (by lcv_close)
      have hwc : _ := Value.WellFormedL.toV hl₁.2.2.2.1 (by lcv_close)
      exact .sharedResLoanActivate hm rfl rfl hd hnf
        (LLBCA.Call.compat_subst_of_closed (σ := ⟨id, ty⟩) hD hI.closed hwp.arityOk hpc)
        (LLBCA.Call.compat_subst_of_closed (σ := ⟨id, ty⟩) hD hI.closed hwc.arityOk hcf)

/-- `LLBCA.ExtSubtype.substTy` for the variance-indexed judgement. -/
theorem _root_.BorrowCheck.LLBCA.ExtSubtypeV.substTy {D : DeclCtx} (hD : D.WellFormed)
    {Δ_d Δ : TyVarCtx} {Γ : ExtLftCtx} {m : SubtypeMode} {p : Variance} {τ τ' : Value}
    (h : LLBCA.ExtSubtypeV μ D Δ_d Γ m p τ τ') :
    LLBCA.ExtSubtypeV.SubstTys μ D Δ_d Δ Γ m p τ τ' := by
  match h with
  | .covariant hs =>
      have ih_hs := hs.substTy (Δ := Δ) hD
      intro ty hI hF hw₁ hw₂
      exact .covariant (ih_hs hI hF hw₁ hw₂)
  | .contravariant hs =>
      have ih_hs := hs.substTy (Δ := Δ) hD
      intro ty hI hF hw₁ hw₂
      exact .contravariant (ih_hs hI hF hw₂ hw₁)
  | .invariant hs hs' =>
      have ih_hs := hs.substTy (Δ := Δ) hD
      have ih_hs' := hs'.substTy (Δ := Δ) hD
      intro ty hI hF hw₁ hw₂
      exact .invariant (ih_hs hI hF hw₁ hw₂) (ih_hs' hI hF hw₂ hw₁)

/-- `LLBCA.ExtSubtype.substTy` for extended forgettability. -/
theorem _root_.BorrowCheck.LLBCA.ExtForgettable.substTy {D : DeclCtx} (hD : D.WellFormed)
    {Δ_d Δ : TyVarCtx} {Γ : ExtLftCtx} {α : Option Lifetime} {Α : LftSet} {inside : Bool}
    {τ : Value} (h : LLBCA.ExtForgettable μ D Δ_d Γ α Α inside τ) :
    LLBCA.ExtForgettable.SubstTys μ D Δ_d Δ Γ α Α inside τ := by
  match h with
  | .subtype hs h₁ h₂ =>
      have ih_h₁ := h₁.substTy (Δ := Δ) hD
      have ih_h₂ := h₂.substTy (Δ := Δ) hD
      intro ty hI hF hα hw
      have hw' := h₁.wellFormedV_fwd hD hw
      exact .subtype hs (ih_h₁ (hI.split_child hs 0 (by simp))
          (fun _ => hF.split_child hs 0 (by simp)) hw hw')
        (ih_h₂ (hI.split_child hs 1 (by simp)) (hF.split_child hs 1 (by simp))
          (hα.mono (ExtLftCtx.Split.forbidden_sub hs 1 (by simp))) hw')
  | .var h₀ hv =>
      intro ty hI hF hα _
      subst h₀
      simp only [Value.subst]
      obtain ⟨Ξ, hf, hw, hl, hc, hn⟩ := hF _ hv
      exact LLBCA.ExtForgettable.ofPlain hD hf hw hl hc hn hα hI.tidy
  | .box h₀ hf =>
      have ih_hf := hf.substTy (Δ := Δ) hD
      intro ty hI hF hα hw
      subst h₀
      simp only [Value.subst]
      have hc := hw.closed
      exact .box rfl (ih_hf hI hF hα (by wfc Value.WellFormedL.box_iff.mp hw.toL))
  | .lit h₀ =>
      intro ty _ _ _ _
      subst h₀
      simp only [Value.subst]
      exact .lit rfl
  | .shrBorrow h₀ hnf =>
      intro ty hI _ _ _
      subst h₀
      simp only [Value.subst, optLftVar_map_rename_id]
      exact .shrBorrow rfl
        (by simpa only [Value.subst, optLftVar_map_rename_id] using hnf.substTy hI)
  | .bot h₀ =>
      intro ty _ _ _ _
      subst h₀
      simp only [Value.subst]
      exact .bot rfl
  | .fnPtr h₀ hnf =>
      intro ty hI _ _ _
      subst h₀
      have hnf' := hnf.substTy hI
      simp only [Value.subst, Subst.shift_eq_of_LC (σ := ⟨id, ty⟩) hI.closed,
        lftVarConstraints_map_rename_id] at hnf' ⊢
      exact .fnPtr rfl hnf'
  | .tuple h₀ hs hlenΓ hall =>
      have ih_hall := fun x0 x1 => (hall x0 x1).substTy (Δ := Δ) hD
      intro ty hI hF hα hw
      subst h₀
      simp only [Value.subst]
      have hc := hw.closed
      have hl := Value.WellFormedL.tuple_iff.mp hw.toL
      refine .tuple rfl hs (by simpa using hlenΓ) fun i hi => ?_
      have hi' := hi
      rw [List.length_map] at hi'
      simp only [List.getElem_map]
      exact (ih_hall i hi') (hI.split_child hs i (by omega)) (hF.split_child hs i (by omega))
        (hα.mono (ExtLftCtx.Split.forbidden_sub hs i (by omega)))
        ((hl _ (List.getElem_mem hi')).toV (by lcv_close))
  | .mutLoan h₀ hnfβ hf hcond =>
      have ih_hf := hf.substTy (Δ := Δ) hD
      intro ty hI hF hα hw
      subst h₀
      simp only [Value.subst, optLftVar_map_rename_id]
      have hc := hw.closed
      exact .mutLoan rfl hnfβ (ih_hf hI.toSeal hF.toSeal
        (hα.mono (by rw [ExtLftCtx.seal_forbidden]))
        (by wfc Value.WellFormedL.mutLoan_iff.mp hw.toL)) hcond
  | .shrLoan h₀ hnfβ hf hcond =>
      have ih_hf := hf.substTy (Δ := Δ) hD
      intro ty hI hF hα hw
      subst h₀
      simp only [Value.subst, optLftVar_map_rename_id]
      have hc := hw.closed
      exact .shrLoan rfl hnfβ (ih_hf hI.toSeal hF.toSeal
        (hα.mono (by rw [ExtLftCtx.seal_forbidden]))
        (by wfc Value.WellFormedL.shrLoan_iff.mp hw.toL)) hcond
  | @LLBCA.ExtForgettable.mutBorrow _ _ _ _ _ _ _ _ β τ_p τ_c h₀ hnfβ hnfp hks hf =>
      have ih_hks := hks.substTy (Δ := Δ) hD
      have ih_hf := hf.substTy (Δ := Δ) hD
      intro ty hI hF _ hw
      subst h₀
      simp only [Value.subst, optLftVar_map_rename_id]
      have hc := hw.closed
      have hl := Value.WellFormedL.mutBorrow_iff.mp hw.toL
      exact .mutBorrow rfl hnfβ (hnfp.substTy hI)
        (ih_hks ((hI.forgetKill hnfβ).sealIfDead μ β β)
          (fun _ => (hF.forgetKill β).sealIfDead μ β β) (by wfc hl.2.2) (by wfc hl.2.1))
        (ih_hf (hI.sealIfDead μ β β) (hF.sealIfDead μ β β)
          (hnfβ.mono (by rw [InstOk.sealIfDead_forbidden])) (by wfc hl.2.2))
  | .resBorrow h₀ hf =>
      have ih_hf := hf.substTy (Δ := Δ) hD
      intro ty hI hF hα hw
      subst h₀
      simp only [Value.subst, optLftVar_map_rename_id]
      have hc := hw.closed
      have hl := Value.WellFormedL.resBorrow_iff.mp hw.toL
      have hf' := ih_hf hI hF hα
        (by wfc Value.WellFormedL.mutBorrow_iff.mpr ⟨hl.1.symm, hl.2.2, hl.2.1⟩)
      simp only [Value.subst, optLftVar_map_rename_id] at hf'
      exact .resBorrow rfl hf'
  | .resLoan h₀ hmb hml =>
      have ih_hmb := hmb.substTy (Δ := Δ) hD
      have ih_hml := hml.substTy (Δ := Δ) hD
      intro ty hI hF hα hw
      subst h₀
      simp only [Value.subst, optLftVar_map_rename_id]
      have hc := hw.closed
      have hl := Value.WellFormedL.resLoan_iff.mp hw.toL
      have hmb' := ih_hmb hI hF hα
        (by wfc Value.WellFormedL.mutBorrow_iff.mpr ⟨hl.1, hl.2.2.1, hl.2.2.2.1⟩)
      have hml' := ih_hml hI hF hα (by wfc Value.WellFormedL.mutLoan_iff.mpr hl.2.2.2.2)
      simp only [Value.subst, optLftVar_map_rename_id] at hmb' hml'
      exact .resLoan rfl hmb' hml'
  | .adt h₀ hd hlenα hlenτ hnfα hnfτ hadt hforg =>
      have ih_hforg := fun x0 x1 x2 => (hforg x0 x1 x2).substTy (Δ := Δ) hD
      intro ty hI hF _ hw
      subst h₀
      simp only [Value.subst, optLftVar_map_rename_id, List.map_id']
      have hc := hw.closed
      have hl := (Value.WellFormedL.adt_iff.mp hw.toL).2
      refine .adt rfl hd hlenα (by simpa using hlenτ) hnfα (fun j hj => ?_) hadt
        fun j hj hfj => ?_
      · have hj' := hj
        rw [List.length_map] at hj'
        simp only [List.getElem_map]
        exact (hnfτ j hj').substTy hI
      · have hj' := hj
        rw [List.length_map] at hj'
        simp only [List.getElem_map]
        exact (ih_hforg j hj' hfj) hI.toSeal hF.toSeal (fun _ h => by cases h)
          ((hl _ (List.getElem_mem hj')).toV (by lcv_close))
  | .cons h₀ hd hlenτ hn hlenυ hs hlenΓ hall =>
      have ih_hall := fun x0 x1 => (hall x0 x1).substTy (Δ := Δ) hD
      intro ty hI hF hα hw
      subst h₀
      simp only [Value.subst]
      have hc := hw.closed
      have hl := Value.WellFormedL.cons_iff.mp hw.toL
      refine .cons rfl hd (by simpa using hlenτ) hn (by simpa using hlenυ) hs
        (by simpa using hlenΓ) fun k hk => ?_
      have hk' := hk
      rw [List.length_map] at hk'
      simp only [List.getElem_map]
      exact (ih_hall k hk') (hI.split_child hs k (by omega)) (hF.split_child hs k (by omega))
        (hα.mono (ExtLftCtx.Split.forbidden_sub hs k (by omega)))
        ((hl.2.2 _ (List.getElem_mem hk')).toV (by lcv_close))
  | @LLBCA.ExtForgettable.consExists _ _ _ _ _ _ _ _ _ _ _ _ _ _ γs _ h₀ hd hlenτ hn hlenυ hγlen
      hγ hnd hΓ' hs hlenΓ hall =>
      have ih_hall := fun x0 x1 => (hall x0 x1).substTy (Δ := Δ) hD
      intro ty hI hF hα hw
      subst h₀ hΓ'
      simp only [Value.subst]
      have hc := hw.closed
      have hl := Value.WellFormedL.cons_iff.mp hw.toL
      have hαH : (Γ.withHide (Γ.hide \ γs.toFinset)).NotForbidden α := by
        refine hα.mono fun x hx => ?_
        simp only [ExtLftCtx.withHide, ExtLftCtx.forbidden, ExtLftCtx.exists,
          Finset.mem_union, Finset.mem_sdiff] at hx ⊢
        tauto
      have hCα : ∀ c ∈ LftOptConstraint.leEach α γs,
          (Γ.withHide (Γ.hide \ γs.toFinset)).NotForbidden c.shorter := by
        intro c hc'
        simp only [LftOptConstraint.leEach, List.mem_map] at hc'
        obtain ⟨_, -, rfl⟩ := hc'
        exact hαH
      have hI' := (hI.withHide Finset.sdiff_subset).extendC hCα
      have hF' := (hF.withHide (X := Γ.hide \ γs.toFinset) Finset.sdiff_subset).extendC
        (LftOptConstraint.leEach α γs)
      refine .consExists rfl hd (by simpa using hlenτ) hn (by simpa using hlenυ) hγlen hγ hnd rfl
        hs (by simpa using hlenΓ) fun k hk => ?_
      have hk' := hk
      rw [List.length_map] at hk'
      simp only [List.getElem_map]
      exact (ih_hall k hk') (hI'.split_child hs k (by omega)) (hF'.split_child hs k (by omega))
        ((hαH.mono (InstOk.extendC_forbidden _)).mono
          (ExtLftCtx.Split.forbidden_sub hs k (by omega)))
        ((hl.2.2 _ (List.getElem_mem hk')).toV (by lcv_close))
  | @LLBCA.ExtForgettable.struct _ _ _ _ _ _ _ _ _ T_d αs' τs _ _ h₀ hd hlenα hlenτ hn1 hex hnfα
      hnfτ hτf hs hlenΓ hall =>
      have ih_hall := fun x0 x1 x2 => (hall x0 x1 x2).substTy (Δ := Δ) hD
      intro ty hI hF hα hw
      subst h₀ hτf
      simp only [Value.subst, optLftVar_map_rename_id, List.map_id']
      have hn : 0 < T_d.constructors.length := by omega
      have hfs := LLBCA.Call.fieldTypes_subst (σ := ⟨id, ty⟩) (n := 0) (αs := αs')
        (τs := τs) (γs := []) hD hd hlenτ.le
      have hfs' : T_d.fieldTypes 0 αs' (τs.map (Value.subst ⟨id, ty⟩)) [] =
          (T_d.fieldTypes 0 αs' τs []).map (Value.subst ⟨id, ty⟩) := by
        simpa only [Option.map_id, List.map_id, List.map_nil] using hfs.symm
      refine .struct rfl hd hlenα (by simpa using hlenτ) hn1 hex hnfα (fun j hj => ?_) hfs'
        hs hlenΓ fun k hk hk' => ?_
      · have hj' := hj
        rw [List.length_map] at hj'
        simp only [List.getElem_map]
        exact (hnfτ j hj').substTy hI
      · have hkf : k < (T_d.fieldTypes 0 αs' τs []).length := by
          simpa only [List.length_map] using hk'
        have wk := (TypeDecl.fieldTypes_substSymbols_ext hD hd hn hw id k hkf).2.1
        simp only [List.getElem_map]
        exact (ih_hall k hk hkf) (hI.split_child hs k hk) (hF.split_child hs k hk)
          (hα.mono (ExtLftCtx.Split.forbidden_sub hs k hk)) wk
  | .symbolic h₀ =>
      intro ty _ _ _ _
      subst h₀
      simp only [Value.subst]
      exact .symbolic rfl
  | .ifThenElse h₀ h₁ h₂ =>
      have ih_h₁ := h₁.substTy (Δ := Δ) hD
      have ih_h₂ := h₂.substTy (Δ := Δ) hD
      intro ty hI hF hα hw
      subst h₀
      simp only [Value.subst]
      have hc := hw.closed
      have hl := Value.WellFormedL.ifThenElse_iff.mp hw.toL
      exact .ifThenElse rfl (ih_h₁ hI hF hα (by wfc hl.2.1)) (ih_h₂ hI hF hα (by wfc hl.2.2))

end

/-! ### Environments -/

/-- **Extended environment subtyping commutes with the instantiation of the type
    variables**, between environments of well-formed bindings. -/
theorem ExtEnvSubtype.substTy {D : DeclCtx} (hD : D.WellFormed) {Δ_d Δ : TyVarCtx}
    {ty : String → Value} :
    ∀ {Γ : ExtLftCtx} {Ω Ω' : Env}, InstOk ty Γ → ForgetOk D Δ_d Δ ty Γ →
      ExtEnvSubtype D Δ_d Γ Ω Ω' →
      (∀ p ∈ Ω.bindings, p.2.WellFormedV D Δ_d) → (∀ p ∈ Ω'.bindings, p.2.WellFormedV D Δ_d) →
      ExtEnvSubtype D Δ Γ ⟨Ω.bindings.map (fun p => (p.1, p.2.subst ⟨id, ty⟩))⟩
        ⟨Ω'.bindings.map (fun p => (p.1, p.2.subst ⟨id, ty⟩))⟩
  | _, ⟨[]⟩, ⟨[]⟩, _, _, _, _, _ => by
      simp only [List.map_nil]
      unfold ExtEnvSubtype
      trivial
  | Γ, ⟨(x, τ) :: Ω⟩, ⟨(x', τ') :: Ω'⟩, hI, hF, h, hw, hw' => by
      unfold ExtEnvSubtype at h
      obtain ⟨hx, Γ₁, Γ₂, hsp, hs, hrest⟩ := h
      have ih := ExtEnvSubtype.substTy hD (Γ := Γ₂) (Ω := ⟨Ω⟩) (Ω' := ⟨Ω'⟩)
        (hI.split_child hsp 1 (by simp)) (hF.split_child hsp 1 (by simp)) hrest
        (fun p hp => hw p (List.mem_cons_of_mem _ hp))
        (fun p hp => hw' p (List.mem_cons_of_mem _ hp))
      simp only [List.map_cons] at ih ⊢
      unfold ExtEnvSubtype
      exact ⟨hx, Γ₁, Γ₂, hsp, (hs.toStrict.substTy (Δ := Δ) hD (hI.split_child hsp 0 (by simp))
        (fun _ => hF.split_child hsp 0 (by simp)) (hw _ List.mem_cons_self)
        (hw' _ List.mem_cons_self)).toBC, ih⟩
  | _, ⟨[]⟩, ⟨_ :: _⟩, _, _, h, _, _ => by simp [ExtEnvSubtype] at h
  | _, ⟨_ :: _⟩, ⟨[]⟩, _, _, h, _, _ => by simp [ExtEnvSubtype] at h

/-- **Extended environment subtyping is preserved by a morphism of extended contexts.** -/
theorem ExtEnvSubtype.collapses {D : DeclCtx} {Δ : TyVarCtx} {σ : Lifetime → Lifetime} :
    ∀ {Γ Γ' : ExtLftCtx} {Ω Ω' : Env}, ExtMorph σ Γ Γ' → ExtEnvSubtype D Δ Γ Ω Ω' →
      ExtEnvSubtype D Δ Γ' (Ω.substLifetimes σ) (Ω'.substLifetimes σ)
  | _, _, ⟨[]⟩, ⟨[]⟩, _, _ => by
      simp only [Env.substLifetimes, List.map_nil]
      unfold ExtEnvSubtype
      trivial
  | Γ, Γ', ⟨(x, τ) :: Ω⟩, ⟨(x', τ') :: Ω'⟩, hM, h => by
      unfold ExtEnvSubtype at h
      obtain ⟨hx, Γ₁, Γ₂, hsp, hs, hrest⟩ := h
      have hsp' := hM.split hsp
      simp only [List.map_cons, List.map_nil] at hsp'
      have hM₁ := hM.split_child hsp 0 (by simp)
      have hM₂ := hM.split_child hsp 1 (by simp)
      simp only [List.getElem_cons_zero, List.getElem_cons_succ] at hM₁ hM₂
      have ih := ExtEnvSubtype.collapses (Ω := ⟨Ω⟩) (Ω' := ⟨Ω'⟩) hM₂ hrest
      simp only [Env.substLifetimes, List.map_cons] at ih ⊢
      unfold ExtEnvSubtype
      exact ⟨hx, _, _, hsp', (hs.toStrict.collapses hM₁ (ExtMorph.alphaRel_empty _ _)).toBC, ih⟩
  | _, _, ⟨[]⟩, ⟨_ :: _⟩, _, h => by simp [ExtEnvSubtype] at h
  | _, _, ⟨_ :: _⟩, ⟨[]⟩, _, h => by simp [ExtEnvSubtype] at h

end BorrowCheck.BC

end
