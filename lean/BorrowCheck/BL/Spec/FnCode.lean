module

public import BorrowCheck.BL.Spec.Nominal
public import BorrowCheck.BC.Subtyping
public import BorrowCheck.BC.WellFormed
public import BorrowCheck.BC.Proofs.SubstDead
public import BorrowCheck.BC.Moveable
public import BorrowCheck.BC.Copy

@[expose] public section

set_option linter.unusedSectionVars false
set_option linter.concreteInstances false

/-! Function pointers in BC: the code of a pointer type (its skeleton and its slots), the worlds that model a
    lifetime context, and the servers of a pointer type. -/

namespace BorrowCheck.BC

/-- A type variable occurs in a layout. -/
inductive Shape.Mentions (a : String) : Shape → Prop
  | var : Shape.Mentions a (.var a)
  | tuple {ss : List Shape} {s : Shape} : s ∈ ss → Shape.Mentions a s → Shape.Mentions a (.tuple ss)
  | mutBorrowP {p c : Shape} : Shape.Mentions a p → Shape.Mentions a (.mutBorrow p c)
  | mutBorrowC {p c : Shape} : Shape.Mentions a c → Shape.Mentions a (.mutBorrow p c)
  | shrBorrow {s : Shape} : Shape.Mentions a s → Shape.Mentions a (.shrBorrow s)
  | box {s : Shape} : Shape.Mentions a s → Shape.Mentions a (.box s)
  | adt {T : String} {ss : List Shape} {s : Shape} : s ∈ ss → Shape.Mentions a s → Shape.Mentions a (.adt T ss)
  | fnPtrArg {ss : List Shape} {r s : Shape} : s ∈ ss → Shape.Mentions a s → Shape.Mentions a (.fnPtr ss r)
  | fnPtrRet {ss : List Shape} {r : Shape} : Shape.Mentions a r → Shape.Mentions a (.fnPtr ss r)

/-- A layout without type variable. -/
def Shape.Closed (s : Shape) : Prop := ∀ a, ¬ s.Mentions a

theorem Ty.skel_mapOptLifetimes (g : Option Lifetime → Option Lifetime) (τ : Ty) :
    (τ.mapOptLifetimes g).skel = τ.skel := by
  simp only [Ty.skel, Ty.mapOptLifetimes_comp]

theorem LftVarConstraint.slots_mapFree (g : Option Lifetime → Option Lifetime) (C : List LftVarConstraint) :
    LftVarConstraint.slots (LftVarConstraint.mapFree g C) = (LftVarConstraint.slots C).map g := by
  simp only [LftVarConstraint.slots, LftVarConstraint.mapFree, List.flatMap_map, List.map_flatMap, List.map_append,
    LftVar.slot_mapFree]

theorem Ty.slots_mapOptLifetimes (g : Option Lifetime → Option Lifetime) :
    ∀ τ : Ty, (τ.mapOptLifetimes g).slots = τ.slots.map g := by
  intro τ
  induction τ using Ty.induct with
  | lit | var | symbolic => simp [Ty.mapOptLifetimes, Ty.slots]
  | tuple τs ih =>
    simp only [Ty.mapOptLifetimes, Ty.slots, Tys.slots_eq, List.flatMap_map, List.map_flatMap]
    exact List.flatMap_congr fun τ h => ih τ h
  | mutBorrow α τ_p τ_c ihp ihc => simp [Ty.mapOptLifetimes, Ty.slots, LftVar.slot_mapFree, ihp, ihc]
  | shrBorrow α τ ih | mutLoan α τ ih | shrLoan α τ ih =>
    simp [Ty.mapOptLifetimes, Ty.slots, LftVar.slot_mapFree, ih]
  | box τ ih => simp [Ty.mapOptLifetimes, Ty.slots, ih]
  | bot τ _ => simp [Ty.mapOptLifetimes, Ty.slots]
  | resLoan α p c β f ihp ihc ihf => simp [Ty.mapOptLifetimes, Ty.slots, LftVar.slot_mapFree, ihp, ihc, ihf]
  | resBorrow α p β f ihp ihf => simp [Ty.mapOptLifetimes, Ty.slots, LftVar.slot_mapFree, ihp, ihf]
  | adt T αs τs ih =>
    simp only [Ty.mapOptLifetimes, Ty.slots, Tys.slots_eq, List.flatMap_map, List.map_flatMap, List.map_append,
      LftVar.slot_mapFree]
    rw [List.flatMap_congr fun τ h => ih τ h]
  | cons T n τs υs _ ihυ =>
    simp only [Ty.mapOptLifetimes, Ty.slots, Tys.slots_eq, List.flatMap_map, List.map_flatMap]
    rw [List.flatMap_congr fun τ h => ihυ τ h]
  | fnPtr n C τs τ ihs ih =>
    simp only [Ty.mapOptLifetimes, Ty.slots, Tys.slots_eq, List.flatMap_map, List.map_flatMap, List.map_append,
      LftVarConstraint.slots_mapFree, ih]
    rw [List.flatMap_congr fun τ h => ihs τ h]
  | ifThenElse s τ₀ τ₁ ih₀ ih₁ => simp [Ty.mapOptLifetimes, Ty.slots, ih₀, ih₁]
  | variants T τs V _ ihV =>
    rw [Ty.mapOptLifetimes_variants]
    simp only [Ty.slots, Variants.slots_eq, List.flatMap_map, List.map_flatMap]
    refine List.flatMap_congr fun υs? hmem => ?_
    cases υs? with
    | none => rfl
    | some υs =>
        simp only [Option.map_some, Option.getD_some, List.flatMap_map]
        exact List.flatMap_congr fun υ hυ => ihV υs hmem υ hυ

end BorrowCheck.BC

namespace BorrowCheck.BL.FromBC

open BorrowCheck.BC

section Models
variable {W : Type*} {A : Type} [Worlds W A]

/-- `w` models `Γ` through `ρ`: what `Γ` says of its lifetimes is true of their atoms, now and in
every future. -/
structure Models (ρ : Option Lifetime → A) (Γ : LftCtx) (w : W) : Prop where
  le : ∀ {α β}, LftLe Γ α β → ∀ v, w ≤ v → Worlds.dead v (ρ β) → Worlds.dead v (ρ α)
  dead : ∀ {α}, LftDead Γ α → Worlds.dead w (ρ α)

variable {ρ : Option Lifetime → A} {Γ : LftCtx} {w v : W}

theorem Models.future (h : Models ρ Γ w) (hv : w ≤ v) : Models ρ Γ v :=
  ⟨fun hl u hu => h.le hl u (hv.trans hu), fun hd => Worlds.dead_mono hv (h.dead hd)⟩

end Models

/-- `σ` is a signature of `g` at the type arguments `τs`: its declared signature, some lifetimes bound (none of
    them in `τs`), the others given. -/
def IsSig (D : DeclCtx) (g : String) (τs : List Ty) (σ : Ty) : Prop :=
  ∃ f_d βs κs, D.HasFunDecl g f_d ∧ τs.length = f_d.typeVars.length ∧ βs.Nodup ∧
    (∀ β ∈ βs, ∀ τ ∈ τs, β ∉ τ.fullLifetimes) ∧ κs.length = f_d.lifetimes.length ∧ σ = f_d.sig βs κs τs

/-- The γ-clause of BC's forget premise on a type argument `τ` behind a pointer with `n` binders and constraints `C`:
    forgettable in `Γ` extended by the opened constraints, below a fresh `γ`, its dead lifetimes read as `γ`. -/
def GClause (D : DeclCtx) (Δ : TyVarCtx) (Γ : LftCtx) (n : Nat) (C : List LftVarConstraint) (τ : Ty) : Prop :=
  ∃ βs γ, γ ∉ Γ.lifetimes ∪ (τ.fullLifetimes ∪ LftVarConstraint.lifetimes C) ∧
    Fresh n βs (Γ.lifetimes ∪ {γ} ∪ (τ.fullLifetimes ∪ LftVarConstraint.lifetimes C)) ∧
    Forgettable D Δ ((Γ.extend βs (LftVarConstraint.openFree (βs.map some) C)).freshBelow γ) ∅ false
      (Ty.replaceDead (Γ.extend βs (LftVarConstraint.openFree (βs.map some) C)) γ τ)

/-- BC's premises of `Rv-FnPtr` on the type arguments `τs` of `g` in `Γ`, the clause `forget` as its γ-clause at the
    signature `σ`. -/
def SigArgs (D : DeclCtx) (Δ : TyVarCtx) (Γ : LftCtx) (g : String) (τs : List Ty) (σ : Ty) : Prop :=
  ∀ f_d, D.HasFunDecl g f_d → ∀ j (hj : j < τs.length), τs[j].WellFormed D Δ ∧ τs[j].symbolicIds = ∅ ∧
    (f_d.varIsMove j = true → τs[j].Moveable D Δ ∧ none ∉ τs[j].slots) ∧
    (f_d.varIsCopy j = true → Copyable D Δ τs[j]) ∧
    (f_d.varIsForget j = true → ∀ n C ts t, σ = .fnPtr n C ts t → GClause D Δ Γ n C τs[j])

section Serves
variable {W : Type*} {A : Type} [Worlds W A]

/-- `g` at the type arguments `τs` serves `τ`, read through `ρ` at `w`. -/
def Serves (D : DeclCtx) (Δ : TyVarCtx) (w : W) (g : String) (τs : List Ty) (ρ : Option Lifetime → A) (τ : Ty) :
    Prop :=
  ∃ σ Γ, IsSig D g τs σ ∧ Models ρ Γ w ∧ SigArgs D Δ Γ g τs σ ∧ SubtypeM D Δ Γ ∅ .fnptr σ τ

theorem Serves.mono {D : DeclCtx} {Δ : TyVarCtx} {w v : W} {g : String} {τs : List Ty} {ρ : Option Lifetime → A}
    {τ : Ty} (h : Serves D Δ w g τs ρ τ) (hv : w ≤ v) : Serves D Δ v g τs ρ τ :=
  let ⟨σ, Γ, hs, hm, ha, hd⟩ := h
  ⟨σ, Γ, hs, hm.future hv, ha, hd⟩

/-- `τ` reads the pointer node of code `sk` and shape `sh`: no conditional outside its annotations, its code
    (annotation contents dropped) is `sk` and its shape is `sh`. -/
def _root_.BorrowCheck.BC.Ty.ReadsCode (τ sk : Ty) (sh : Shape) : Prop :=
  τ.resolveIte (fun _ _ => default) = τ ∧ (τ.resolve fun _ _ => default).skel = sk ∧ τ.shape = sh

/-- The servers in BC: the function item `g` at type arguments of shapes `shs` serves the pointer node of code `sk`
    and shape `sh` at the slot atoms `as` when a reading `τ` of the node, through atoms equal to `as` in every future,
    is served in BC by `g` at a reading `τv` of its arguments. -/
def servesBC [Adts] (v : W) : BCLeaf → List A → BCLeaf → List A → Prop
  | .item g shs, asw, .ty sk sh, as => asw = [] ∧ Adts.decls.WellFormed ∧
      ∃ (τv : List Ty) (τ : Ty) (ρ : Option Lifetime → A), τv.map Ty.shape = shs ∧
        τ.WellFormed Adts.decls TyVarCtx.empty ∧ τ.ReadsCode sk sh ∧ AtomsEq v (τ.slots.map ρ) as ∧
        Serves Adts.decls TyVarCtx.empty v g τv ρ τ
  | _, _, _, _ => False

variable [Adts]

theorem servesBC_iff {v : W} {kw k : BCLeaf} {asw as : List A} :
    servesBC v kw asw k as ↔ ∃ g shs sk sh, kw = .item g shs ∧ k = .ty sk sh ∧ asw = [] ∧ Adts.decls.WellFormed ∧
      ∃ (τv : List Ty) (τ : Ty) (ρ : Option Lifetime → A), τv.map Ty.shape = shs ∧
        τ.WellFormed Adts.decls TyVarCtx.empty ∧ τ.ReadsCode sk sh ∧ AtomsEq v (τ.slots.map ρ) as ∧
        Serves Adts.decls TyVarCtx.empty v g τv ρ τ := by
  rcases kw with _ | _ | ⟨g, shs⟩ | _ <;> rcases k with _ | _ | _ | ⟨sk, sh⟩ <;>
    first
      | exact ⟨fun h => ⟨_, _, _, _, rfl, rfl, h⟩, fun ⟨_, _, _, _, e₁, e₂, h⟩ => by cases e₁; cases e₂; exact h⟩
      | simp [servesBC]

theorem servesBC_mono {w v : W} {kw k : BCLeaf} {asw as : List A} (hv : w ≤ v) (h : servesBC w kw asw k as) :
    servesBC v kw asw k as := by
  obtain ⟨g, shs, sk, sh, rfl, rfl, rfl, hD, τv, τ, ρ, h1, hw, hs, he, hS⟩ := servesBC_iff.1 h
  exact servesBC_iff.2 ⟨g, shs, sk, sh, rfl, rfl, rfl, hD, τv, τ, ρ, h1, hw, hs, he.mono hv, hS.mono hv⟩

theorem servesBC_atoms {v : W} {kw k : BCLeaf} {asw asw₁ as as₁ : List A} (hw : AtomsEq v asw asw₁)
    (ha : AtomsEq v as as₁) (h : servesBC v kw asw k as) : servesBC v kw asw₁ k as₁ := by
  obtain ⟨g, shs, sk, sh, rfl, rfl, rfl, hD, τv, τ, ρ, h1, hwf, hs, he, hS⟩ := servesBC_iff.1 h
  cases hw
  exact servesBC_iff.2 ⟨g, shs, sk, sh, rfl, rfl, rfl, hD, τv, τ, ρ, h1, hwf, hs, he.trans ha, hS⟩

end Serves

end BorrowCheck.BL.FromBC

