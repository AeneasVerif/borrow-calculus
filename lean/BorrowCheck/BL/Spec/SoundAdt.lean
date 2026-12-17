module

public import BorrowCheck.BL.Spec.SoundPort
public import BorrowCheck.BL.Spec.NomUnfold

@[expose] public section

set_option linter.unusedSectionVars false
set_option linter.concreteInstances false

/-! The fields of the `adt` family that need one unfolding of the nominal node: `consAdt`, `adtStruct`,
    `ForgettableLaws.struct`. Exact given an invariant: `D` well formed, the unfolding reads `D`'s declarations
    (`AdtsDecls D`). -/

namespace BorrowCheck.BL.Sound

open BorrowCheck.BC BorrowCheck.BL.FromBC Share
open Worlds (dead)

variable [Adts] {A : Type}

section Generic
variable {W K B : Type} [Worlds W A] [Leaf K B] [LeafLe W K] {w : W} {σs τs : List (Share A K B)} {t : B}

theorem con_leR_variant {n : Nat} {alts : List (Nat × List (Share A K B))} (ha : (n, τs) ∈ alts)
    (h : List.Forall₂ (fun σ τ => w ⊩ σ ≤ʳ τ) σs τs) : w ⊩ .con t n σs ≤ʳ .variant t alts := by
  refine leR_iff.2 fun _ hv => .inr ?_
  cases alts with
  | nil => simp at ha
  | cons x xs =>
    simp only [Share.hdR, Head.MatchS, List.mem_singleton, forall_eq, true_and]
    exact ⟨_, ha, rfl, forall₂_imp_mem h fun _ _ _ _ g => leR_mono g hv⟩

end Generic

variable {W : Type} [Worlds W A] {ι : Interp A} {w : W} {D : DeclCtx} {Δ : TyVarCtx}

theorem mem_instAlts {T_d : TypeDecl} {αs : List (Option Lifetime)} {τs : List Ty} {n : Nat}
    (hn : n < T_d.constructors.length) :
    (n, (T_d.ctor n).types.map fun υ => shareIn ι (υ.subst (T_d.substParams αs τs))) ∈ instAlts ι T_d αs τs := by
  unfold instAlts
  refine List.mem_iff_getElem.2 ⟨n, by simpa using hn, ?_⟩
  simp [List.getElem_mapIdx, TypeDecl.ctor, List.getElem?_eq_getElem hn]

theorem instAlts_struct {T_d : TypeDecl} {αs : List (Option Lifetime)} {τs : List Ty}
    (h1 : T_d.constructors.length = 1) :
    instAlts ι T_d αs τs = [(0, (T_d.ctor 0).types.map fun υ => shareIn ι (υ.subst (T_d.substParams αs τs)))] := by
  unfold instAlts
  obtain ⟨C, hC⟩ : ∃ C, T_d.constructors = [C] := List.length_eq_one_iff.1 h1
  simp [hC, TypeDecl.ctor]

theorem shapes_ofI {τs τs' : List Ty} (hlen : τs.length = τs'.length) {P : Nat → Prop}
    (hc : ∀ j (hj : j < τs.length), Compat D τs[j] τs'[j]) : τs.map ι.shapeOf = τs'.map ι.shapeOf := by
  have hs := shapes_eq hlen fun j hj => (hc j hj).toShape
  have := congrArg (List.map (shapeSubst ι.args.shp)) hs
  simp only [List.map_map] at this
  exact this

theorem forall₂_fields {υs : List Ty} {fs : List Field} {R : Share A BCLeaf Shape → Share A BCLeaf Shape → Prop}
    {g : Ty → Share A BCLeaf Shape} (hlen : υs.length = fs.length)
    (h : ∀ k (hk : k < υs.length), R (shareIn ι υs[k]) (g fs[k].type)) :
    List.Forall₂ R (υs.map (shareIn ι)) ((fs.map Field.type).map g) :=
  forall₂_of_getElem (by simpa using hlen) fun i h₁ h₂ => by simpa using h i (by simpa using h₁)

theorem forall₂_fields' {υs : List Ty} {fs : List Field} {R : Share A BCLeaf Shape → Share A BCLeaf Shape → Prop}
    {g : Ty → Share A BCLeaf Shape} (hlen : υs.length = fs.length)
    (h : ∀ k (hk : k < υs.length), R (g fs[k].type) (shareIn ι υs[k])) :
    List.Forall₂ R ((fs.map Field.type).map g) (υs.map (shareIn ι)) :=
  forall₂_of_getElem (by simpa using hlen.symm) fun i h₁ h₂ => by simpa using h i (by simpa using h₂)

end BorrowCheck.BL.Sound
