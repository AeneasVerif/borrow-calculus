/-
  BorrowCheck.BC.Proofs.Ghost.LftRenMorphism — transporting (shared) subtyping
  along a lifetime renaming that is an *order morphism* of lifetime contexts.

  `Subtype.substLifetimes_of_morphism` generalizes the permutation transport
  `subtypeBlock_substLifetimes` to an arbitrary (possibly non-injective)
  renaming `ρ : Lifetime → Lifetime`, provided `ρ` maps the stored constraints of
  the source context `Ξ` to valid orderings of the target context `Γ`, and the
  lifetimes which are not live in `Ξ` to dead lifetimes of `Γ`
  (`LftRenMorphism ρ Ξ Γ`). The types must be well formed: the renaming is
  expressed as the instantiation of a declaration binding the relevant
  lifetimes (`lftDecl`), through `Subtype.substDecl`.

  This is the substitution step of F-inst (`Ghost/FnPtrInst.lean`): the premises
  of `Subtype-FnPtr`, opened at fresh lifetimes `β⃗`, are instantiated at the
  live lifetimes `α⃗` of a call by the renaming `β⃗ ↦ α⃗`.
-/
module

public import BorrowCheck.BC.Proofs.LftMapTransport
public import BorrowCheck.BC.Proofs.Equivariance
public import BorrowCheck.BC.Proofs.WeakenExcept

@[expose] public section

namespace BorrowCheck.BC

/-- `ρ` is an order morphism from `Ξ` to `Γ`: it maps every stored constraint of
    `Ξ` to a valid ordering of `Γ`, and every lifetime which is not live in `Ξ` to
    a dead lifetime of `Γ`. Proof-only. -/
structure LftRenMorphism (ρ : Lifetime → Lifetime) (Ξ Γ : LftCtx) : Prop where
  le : ∀ c ∈ Ξ.constraints, LftLe Γ (some (ρ c.shorter)) (some (ρ c.longer))
  dead : ∀ x, ¬ LftLive Ξ x → LftDead Γ (some (ρ x))

namespace LftRenMorphism

variable {ρ : Lifetime → Lifetime} {Ξ Γ : LftCtx}

/-- A morphism maps the dead lifetimes of `Ξ` to dead lifetimes of `Γ`. -/
theorem lftDead (hm : LftRenMorphism ρ Ξ Γ) {a : Option Lifetime} (h : LftDead Ξ a) :
    LftDead Γ (a.map ρ) := by
  cases h with
  | mem hn => exact hm.dead _ hn
  | empty => exact .empty

/-- A morphism maps the valid orderings of `Ξ` to valid orderings of `Γ`. -/
theorem lftLe (hm : LftRenMorphism ρ Ξ Γ) {a b : Option Lifetime} (h : LftLe Ξ a b) :
    LftLe Γ (a.map ρ) (b.map ρ) := by
  induction h with
  | refl he => exact .refl (congrArg _ he)
  | assum hc => exact hm.le _ hc
  | trans _ _ ih₁ ih₂ => exact .trans ih₁ ih₂
  | deadLe hd => exact .deadLe (hm.lftDead hd)

/-- A morphism maps the satisfied constraints of `Ξ` to satisfied constraints of
    `Γ`. -/
theorem satisfiesList (hm : LftRenMorphism ρ Ξ Γ) {C : List LftOptConstraint}
    (h : Ξ.SatisfiesList C) : Γ.SatisfiesList (LftOptConstraint.substLifetimes ρ C) := by
  intro c hc
  obtain ⟨c₀, hc₀, rfl⟩ := List.mem_map.mp hc
  exact hm.lftLe (h c₀ hc₀)

/-- A weakening of the target keeps a morphism. -/
theorem mono (hm : LftRenMorphism ρ Ξ Γ) {Γ' : LftCtx} (hle : Ctx.Le Γ Γ') :
    LftRenMorphism ρ Ξ Γ' :=
  ⟨fun c hc => hle.lftLe (hm.le c hc), fun x hx => hle.lftDead (hm.dead x hx)⟩

/-- The declaration instantiation expressing `ρ` on the lifetimes `F` is a
    substitution simulation from `Ξ` to `Γ`, as soon as `F` contains the live
    lifetimes of `Ξ`. -/
theorem lftSubstOk (hm : LftRenMorphism ρ Ξ Γ) {F : Finset Lifetime} (hF : Ξ.live ⊆ F) :
    LftSubstOk (lftDecl F) (F.toList.map (fun β => some (ρ β))) Ξ Γ := by
  have hdead : ∀ {α : Option Lifetime}, LftDead Ξ α →
      LftDead Γ (α.bind ((lftDecl F).lftArg (F.toList.map (fun β => some (ρ β))))) := by
    intro α hα
    cases hα with
    | empty => exact .empty
    | @mem a hn =>
        show LftDead Γ ((lftDecl F).lftArg _ a)
        by_cases ha : a ∈ F
        · rw [lftDecl_lftArg ha]
          exact hm.dead a hn
        · rw [lftDecl_lftArg_none ha]
          exact .empty
  refine ⟨?_, hdead⟩
  intro α β hl
  induction hl with
  | refl he =>
      exact .refl (congrArg (·.bind ((lftDecl F).lftArg (F.toList.map (fun β => some (ρ β))))) he)
  | @assum a b hcon =>
      show LftLe Γ ((lftDecl F).lftArg _ a) ((lftDecl F).lftArg _ b)
      rw [lftDecl_lftArg (hF (Ξ.liveValid ⟨a, b⟩ hcon).1),
        lftDecl_lftArg (hF (Ξ.liveValid ⟨a, b⟩ hcon).2)]
      exact hm.le _ hcon
  | trans _ _ ih₁ ih₂ => exact .trans ih₁ ih₂
  | deadLe hd => exact .deadLe (hdead hd)

end LftRenMorphism

/-- On a type whose lifetimes are in `F`, instantiating `lftDecl F` at the
    images of `F` along `ρ` is the renaming along `ρ`. -/
theorem Value.substDecl_lftDecl_eq_substLifetimes {F : Finset Lifetime}
    (ρ : Lifetime → Lifetime) {τ : Value} (hτ : τ.allLifetimes ⊆ F) :
    τ.substDecl (lftDecl F) ((F.toList.map (fun β => some (ρ β))).map LftVar.ofOpt) [] =
      τ.substLifetimes ρ := by
  let αs : List (Option Lifetime) := F.toList.map (fun β => some (ρ β))
  have hαs : (αs.map LftVar.ofOpt).map (·.map (LftVar.shift 0)) = αs.map LftVar.ofOpt :=
    LftVar.map_map_ofOpt_shift 0 αs
  have hval : ∀ o : Option Lifetime,
      (lftDecl F).substLftVar (αs.map LftVar.ofOpt) (LftVar.ofOpt o) =
        LftVar.ofOpt (o.bind ((lftDecl F).lftArg αs)) := by
    intro o
    cases o with
    | none => rfl
    | some a =>
        simp only [LftVar.ofOpt, Option.map_some, TypeDecl.substLftVar, Option.bind_some]
        exact (TypeDecl.lftArg_map rfl).symm
  have hk : ∀ x, (lftDecl F).substLftVar (αs.map LftVar.ofOpt) (LftVar.mapFree (fun a => a) x) =
      LftVar.mapFree (fun o => o.bind ((lftDecl F).lftArg αs)) x := by
    intro x
    rcases x with _ | (a | b)
    · exact hval none
    · exact hval (some a)
    · rfl
  have h := mapOptLifetimes_substDecl hαs hk τ
  rw [Value.mapOptLifetimes_id] at h
  rw [h, Value.substLifetimes_eq_mapOpt]
  refine Value.mapOptLifetimes_congr (f := fun o => o.bind ((lftDecl F).lftArg αs))
    (g := Option.map ρ) rfl τ fun x hx => ?_
  simp only [Option.bind_some, Option.map_some]
  exact lftDecl_lftArg (hτ hx)

theorem LftSet.image_lftDecl {F : Finset Lifetime} (ρ : Lifetime → Lifetime) {Α : LftSet}
    (hΑ : LftSet.lifetimes Α ⊆ F) :
    Α.image (·.bind ((lftDecl F).lftArg (F.toList.map (fun β => some (ρ β))))) =
      Α.image (Option.map ρ) := by
  apply Finset.image_congr
  intro γ hγ
  cases γ with
  | none => rfl
  | some a =>
      exact lftDecl_lftArg (hΑ (Finset.mem_biUnion.mpr ⟨some a, hγ, by simp⟩))

/-- **Subtyping along a lifetime morphism.** A subtyping derivation between well
    formed types in `Ξ` is transported to `Γ` by a renaming `ρ` of the lifetimes
    which is an order morphism from `Ξ` to `Γ` (`LftRenMorphism`): the index set
    is renamed as well. Unlike `subtypeBlock_substLifetimes`, `ρ` need not be
    injective. -/
theorem Subtype.substLifetimes_of_morphism {D : DeclCtx} (hD : D.WellFormed) {Δ : TyVarCtx}
    {Ξ Γ : LftCtx} {ρ : Lifetime → Lifetime} (hm : LftRenMorphism ρ Ξ Γ)
    {Α : LftSet} {v w : Value} (hv : v.WellFormed D Δ) (h : Subtype D Δ Ξ Α v w) :
    Subtype D Δ Γ (Α.image (Option.map ρ)) (v.substLifetimes ρ) (w.substLifetimes ρ) := by
  have hw := (h.wellFormed_iff hD).mp hv
  let F := Ξ.live ∪ v.allLifetimes ∪ w.allLifetimes ∪ LftSet.lifetimes Α
  have hΞ : Ξ.live ⊆ F := fun x hx => by simp [F, hx]
  have hvF : v.allLifetimes ⊆ F := fun x hx => by simp [F, hx]
  have hwF : w.allLifetimes ⊆ F := fun x hx => by simp [F, hx]
  have hΑF : LftSet.lifetimes Α ⊆ F := fun x hx => by simp [F, hx]
  have hok : SubstOk D Δ Δ (lftDecl F) (F.toList.map (fun β => some (ρ β))) [] Ξ Γ :=
    ⟨hm.lftSubstOk hΞ, fun a hfa => by rw [lftDecl_tyArg]; exact .var rfl hfa,
      by simp [lftDecl], fun v hv => by simp at hv⟩
  have hs := Subtype.substDecl hD h Γ hok hv hw
  rwa [Value.substDecl_lftDecl_eq_substLifetimes ρ hvF,
    Value.substDecl_lftDecl_eq_substLifetimes ρ hwF, LftSet.image_lftDecl ρ hΑF] at hs

/-- `Subtype.substLifetimes_of_morphism` at the empty index. -/
theorem Subtype.substLifetimes_of_morphism_empty {D : DeclCtx} (hD : D.WellFormed)
    {Δ : TyVarCtx} {Ξ Γ : LftCtx} {ρ : Lifetime → Lifetime} (hm : LftRenMorphism ρ Ξ Γ)
    {v w : Value} (hv : v.WellFormed D Δ) (h : Subtype D Δ Ξ ∅ v w) :
    Subtype D Δ Γ ∅ (v.substLifetimes ρ) (w.substLifetimes ρ) := by
  have hs := Subtype.substLifetimes_of_morphism hD hm hv h
  rwa [Finset.image_empty] at hs

/-- **Shared subtyping along a lifetime morphism** (see
    `Subtype.substLifetimes_of_morphism`). -/
theorem SharedSubtype.substLifetimes_of_morphism {D : DeclCtx} (hD : D.WellFormed)
    {Δ : TyVarCtx} {Ξ Γ : LftCtx} {ρ : Lifetime → Lifetime} (hm : LftRenMorphism ρ Ξ Γ)
    {v w : Value} (hv : v.WellFormed D Δ) (h : SharedSubtype D Δ Ξ v w) :
    SharedSubtype D Δ Γ (v.substLifetimes ρ) (w.substLifetimes ρ) := by
  have hw := (h.wellFormed_iff hD).mp hv
  let F := Ξ.live ∪ v.allLifetimes ∪ w.allLifetimes
  have hΞ : Ξ.live ⊆ F := fun x hx => by simp [F, hx]
  have hvF : v.allLifetimes ⊆ F := fun x hx => by simp [F, hx]
  have hwF : w.allLifetimes ⊆ F := fun x hx => by simp [F, hx]
  have hok : SubstOk D Δ Δ (lftDecl F) (F.toList.map (fun β => some (ρ β))) [] Ξ Γ :=
    ⟨hm.lftSubstOk hΞ, fun a hfa => by rw [lftDecl_tyArg]; exact .var rfl hfa,
      by simp [lftDecl], fun v hv => by simp at hv⟩
  have hs := SharedSubtype.substDecl hD h Γ hok hv hw
  rwa [Value.substDecl_lftDecl_eq_substLifetimes ρ hvF,
    Value.substDecl_lftDecl_eq_substLifetimes ρ hwF] at hs

end BorrowCheck.BC

end
