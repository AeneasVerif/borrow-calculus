module

public import BorrowCheck.BC.Proofs.SubstDecl
public import BorrowCheck.BC.Proofs.Shapes
public import BorrowCheck.BC.Proofs.Declarations

/-! The syntactic well-formedness the Borrow Logic reads off a BC type (`Ty.Formed`), total on BC's
    well-formed types, and its closure under the operations on types. -/

@[expose] public section

namespace BorrowCheck.BC

/-- The two branches of every conditional, the content and the final type of every reserved loan, have one shape; every declared type has its declared number
    of lifetime and of type arguments. Structural everywhere else, under `⊥` and function-pointer binders included. -/
inductive Ty.Formed (D : DeclCtx) : Ty → Prop
  | lit (l : Literal.Ty) : Ty.Formed D (.lit l)
  | var (a : String) : Ty.Formed D (.var a)
  | symbolic (s : SymbolicId) (l : Literal.Ty) : Ty.Formed D (.symbolic s l)
  | ifThenElse (s : SymbolicId) {τ₀ τ₁ : Ty} : Ty.Formed D τ₀ → Ty.Formed D τ₁ → τ₀.shape = τ₁.shape →
      Ty.Formed D (.ifThenElse s τ₀ τ₁)
  | bot {τ : Ty} : Ty.Formed D τ → Ty.Formed D (.bot τ)
  | tuple {τs : List Ty} : (∀ τ ∈ τs, Ty.Formed D τ) → Ty.Formed D (.tuple τs)
  | adt {T : String} {αs : List (Option LftVar)} {τs : List Ty} :
      (∀ T_d, D.HasTypeDecl T T_d → T_d.lifetimes.length = αs.length ∧ T_d.typeVars.length = τs.length) → (∀ τ ∈ τs, Ty.Formed D τ) →
      Ty.Formed D (.adt T αs τs)
  | cons {T : String} {n : Nat} {τs υs : List Ty} : (∀ τ ∈ τs, Ty.Formed D τ) → (∀ υ ∈ υs, Ty.Formed D υ) →
      Ty.Formed D (.cons T n τs υs)
  | box {τ : Ty} : Ty.Formed D τ → Ty.Formed D (.box τ)
  | mutLoan (α : Option LftVar) {τ : Ty} : Ty.Formed D τ → Ty.Formed D (.mutLoan α τ)
  | shrLoan (α : Option LftVar) {τ : Ty} : Ty.Formed D τ → Ty.Formed D (.shrLoan α τ)
  | shrBorrow (α : Option LftVar) {τ : Ty} : Ty.Formed D τ → Ty.Formed D (.shrBorrow α τ)
  | mutBorrow (α : Option LftVar) {τ_p τ_c : Ty} : Ty.Formed D τ_p → Ty.Formed D τ_c →
      Ty.Formed D (.mutBorrow α τ_p τ_c)
  | resBorrow (α β : Option LftVar) {τ_p τ_f : Ty} : Ty.Formed D τ_p → Ty.Formed D τ_f →
      Ty.Formed D (.resBorrow α τ_p β τ_f)
  | resLoan (α β : Option LftVar) {τ_p τ_c τ_f : Ty} : Ty.Formed D τ_p → Ty.Formed D τ_c → Ty.Formed D τ_f →
      τ_c.shape = τ_f.shape → Ty.Formed D (.resLoan α τ_p τ_c β τ_f)
  | fnPtr {n : Nat} {C : List LftVarConstraint} {τs : List Ty} {τ : Ty} :
      (∀ τ' ∈ τs, Ty.Formed D τ') → Ty.Formed D τ → Ty.Formed D (.fnPtr n C τs τ)
  | variants {T : String} {τs : List Ty} {V : List (Option (List Ty))} :
      (∀ τ ∈ τs, Ty.Formed D τ) → (∀ υs, some υs ∈ V → ∀ υ ∈ υs, Ty.Formed D υ) →
      Ty.Formed D (.variants T τs V)

/-- Every type of the environment is formed. -/
def Env.Formed (D : DeclCtx) (Ω : Env) : Prop := ∀ x τ, (x, τ) ∈ Ω.bindings → τ.Formed D

variable {D : DeclCtx}

namespace Ty.Formed

@[simp] theorem lit_iff (l : Literal.Ty) : (Ty.lit l).Formed D ↔ True := ⟨fun _ => trivial, fun _ => .lit l⟩
@[simp] theorem var_iff (a : String) : (Ty.var a).Formed D ↔ True := ⟨fun _ => trivial, fun _ => .var a⟩
@[simp] theorem symbolic_iff (s : SymbolicId) (l : Literal.Ty) : (Ty.symbolic s l).Formed D ↔ True :=
  ⟨fun _ => trivial, fun _ => .symbolic s l⟩
@[simp] theorem ifThenElse_iff (s : SymbolicId) (τ₀ τ₁ : Ty) :
    (Ty.ifThenElse s τ₀ τ₁).Formed D ↔ τ₀.Formed D ∧ τ₁.Formed D ∧ τ₀.shape = τ₁.shape :=
  ⟨fun h => by cases h; exact ⟨‹_›, ‹_›, ‹_›⟩, fun h => .ifThenElse s h.1 h.2.1 h.2.2⟩
@[simp] theorem bot_iff (τ : Ty) : (Ty.bot τ).Formed D ↔ τ.Formed D :=
  ⟨fun h => by cases h; assumption, .bot⟩
@[simp] theorem tuple_iff (τs : List Ty) : (Ty.tuple τs).Formed D ↔ ∀ τ ∈ τs, τ.Formed D :=
  ⟨fun h => by cases h; assumption, .tuple⟩
@[simp] theorem adt_iff (T : String) (αs : List (Option LftVar)) (τs : List Ty) :
    (Ty.adt T αs τs).Formed D ↔
      (∀ T_d, D.HasTypeDecl T T_d → T_d.lifetimes.length = αs.length ∧ T_d.typeVars.length = τs.length) ∧ ∀ τ ∈ τs, τ.Formed D :=
  ⟨fun h => by cases h; exact ⟨‹_›, ‹_›⟩, fun h => .adt h.1 h.2⟩
@[simp] theorem cons_iff (T : String) (n : Nat) (τs υs : List Ty) :
    (Ty.cons T n τs υs).Formed D ↔ (∀ τ ∈ τs, τ.Formed D) ∧ ∀ υ ∈ υs, υ.Formed D :=
  ⟨fun h => by cases h; exact ⟨‹_›, ‹_›⟩, fun h => .cons h.1 h.2⟩
@[simp] theorem box_iff (τ : Ty) : (Ty.box τ).Formed D ↔ τ.Formed D :=
  ⟨fun h => by cases h; assumption, .box⟩
@[simp] theorem mutLoan_iff (α : Option LftVar) (τ : Ty) : (Ty.mutLoan α τ).Formed D ↔ τ.Formed D :=
  ⟨fun h => by cases h; assumption, .mutLoan α⟩
@[simp] theorem shrLoan_iff (α : Option LftVar) (τ : Ty) : (Ty.shrLoan α τ).Formed D ↔ τ.Formed D :=
  ⟨fun h => by cases h; assumption, .shrLoan α⟩
@[simp] theorem shrBorrow_iff (α : Option LftVar) (τ : Ty) : (Ty.shrBorrow α τ).Formed D ↔ τ.Formed D :=
  ⟨fun h => by cases h; assumption, .shrBorrow α⟩
@[simp] theorem mutBorrow_iff (α : Option LftVar) (τ_p τ_c : Ty) :
    (Ty.mutBorrow α τ_p τ_c).Formed D ↔ τ_p.Formed D ∧ τ_c.Formed D :=
  ⟨fun h => by cases h; exact ⟨‹_›, ‹_›⟩, fun h => .mutBorrow α h.1 h.2⟩
@[simp] theorem resBorrow_iff (α β : Option LftVar) (τ_p τ_f : Ty) :
    (Ty.resBorrow α τ_p β τ_f).Formed D ↔ τ_p.Formed D ∧ τ_f.Formed D :=
  ⟨fun h => by cases h; exact ⟨‹_›, ‹_›⟩, fun h => .resBorrow α β h.1 h.2⟩
@[simp] theorem resLoan_iff (α β : Option LftVar) (τ_p τ_c τ_f : Ty) :
    (Ty.resLoan α τ_p τ_c β τ_f).Formed D ↔ τ_p.Formed D ∧ τ_c.Formed D ∧ τ_f.Formed D ∧ τ_c.shape = τ_f.shape :=
  ⟨fun h => by cases h; exact ⟨‹_›, ‹_›, ‹_›, ‹_›⟩, fun h => .resLoan α β h.1 h.2.1 h.2.2.1 h.2.2.2⟩
@[simp] theorem fnPtr_iff (n : Nat) (C : List LftVarConstraint) (τs : List Ty) (τ : Ty) :
    (Ty.fnPtr n C τs τ).Formed D ↔ (∀ τ' ∈ τs, τ'.Formed D) ∧ τ.Formed D :=
  ⟨fun h => by cases h; exact ⟨‹_›, ‹_›⟩, fun h => .fnPtr h.1 h.2⟩
@[simp] theorem variants_iff (T : String) (τs : List Ty) (V : List (Option (List Ty))) :
    (Ty.variants T τs V).Formed D ↔
      (∀ τ ∈ τs, τ.Formed D) ∧ ∀ υs, some υs ∈ V → ∀ υ ∈ υs, υ.Formed D :=
  ⟨fun h => by cases h; exact ⟨‹_›, ‹_›⟩, fun h => .variants h.1 h.2⟩

theorem forall_variants_map_iff {P Q : Ty → Prop} {f : Ty → Ty} {V : List (Option (List Ty))}
    (ih : ∀ υs, some υs ∈ V → ∀ υ ∈ υs, P (f υ) ↔ Q υ) :
    (∀ υs, some υs ∈ V.map (Option.map (List.map f)) → ∀ υ ∈ υs, P υ) ↔
      ∀ υs, some υs ∈ V → ∀ υ ∈ υs, Q υ := by
  rw [Variants.forall_mem_map_optMap]
  exact ⟨fun h υs hυs υ hυ => (ih υs hυs υ hυ).mp (h υs hυs υ hυ),
    fun h υs hυs υ hυ => (ih υs hυs υ hυ).mpr (h υs hυs υ hυ)⟩

theorem forall_variants_map_of {P Q : Ty → Prop} {f : Ty → Ty} {V : List (Option (List Ty))}
    (ih : ∀ υs, some υs ∈ V → ∀ υ ∈ υs, Q υ → P (f υ))
    (h : ∀ υs, some υs ∈ V → ∀ υ ∈ υs, Q υ) :
    ∀ υs, some υs ∈ V.map (Option.map (List.map f)) → ∀ υ ∈ υs, P υ :=
  Variants.forall_mem_map_optMap.mpr fun υs hυs υ hυ => ih υs hυs υ hυ (h υs hυs υ hυ)

theorem forall_map_iff {P Q : Ty → Prop} {f : Ty → Ty} {τs : List Ty} (ih : ∀ τ ∈ τs, P (f τ) ↔ Q τ) :
    (∀ x ∈ τs.map f, P x) ↔ ∀ τ ∈ τs, Q τ := by
  simp only [List.forall_mem_map]; exact forall₂_congr ih

theorem forall_map_of {P Q : Ty → Prop} {f : Ty → Ty} {τs : List Ty} (ih : ∀ τ ∈ τs, Q τ → P (f τ))
    (h : ∀ τ ∈ τs, Q τ) : ∀ x ∈ τs.map f, P x := by
  simp only [List.forall_mem_map]; exact fun τ hτ => ih τ hτ (h τ hτ)

theorem forall_getElem_iff {τs τs' : List Ty} (hlen : τs.length = τs'.length)
    (h : ∀ i (hi : i < τs.length), τs[i].Formed D ↔ (τs'[i]'(hlen ▸ hi)).Formed D) :
    (∀ τ ∈ τs, τ.Formed D) ↔ ∀ τ ∈ τs', τ.Formed D := by
  constructor
  · intro ha w hw
    obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hw
    exact (h i (by omega)).mp (ha _ (List.getElem_mem _))
  · intro ha w hw
    obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hw
    exact (h i hi).mpr (ha _ (List.getElem_mem _))

theorem shiftLft (τ : Ty) : ∀ c, τ.Formed D → (τ.shiftLft c).Formed D := by
  induction τ using Ty.induct with
  | lit | var | symbolic => intros; simp [Ty.shiftLft]
  | mutBorrow _ _ _ ihp ihc => intro c h; simp_all [Ty.shiftLft]
  | mutLoan _ _ ih | shrLoan _ _ ih | shrBorrow _ _ ih | box _ ih | bot _ ih =>
    intro c h; simp_all [Ty.shiftLft]
  | resBorrow _ _ _ _ ihp ihf => intro c h; simp_all [Ty.shiftLft]
  | resLoan _ _ _ _ _ ihp ihc ihf => intro c h; simp_all [Ty.shiftLft, Ty.shape_shiftLft]
  | ifThenElse _ _ _ ih₀ ih₁ => intro c h; simp_all [Ty.shiftLft, Ty.shape_shiftLft]
  | tuple τs ih =>
    intro c h; simp only [Ty.shiftLft, tuple_iff] at h ⊢
    exact forall_map_of (fun τ hτ => ih τ hτ c) h
  | adt T αs τs ih =>
    intro c h; simp only [Ty.shiftLft, adt_iff, List.length_map] at h ⊢
    exact ⟨h.1, forall_map_of (fun τ hτ => ih τ hτ c) h.2⟩
  | cons T n τs υs ihτ ihυ =>
    intro c h; simp only [Ty.shiftLft, cons_iff] at h ⊢
    exact ⟨forall_map_of (fun τ hτ => ihτ τ hτ c) h.1, forall_map_of (fun τ hτ => ihυ τ hτ c) h.2⟩
  | fnPtr n C τs τ ihs ih =>
    intro c h; simp only [Ty.shiftLft, fnPtr_iff] at h ⊢
    exact ⟨forall_map_of (fun τ hτ => ihs τ hτ _) h.1, ih _ h.2⟩
  | variants T τs V ihτ ihV =>
    intro c h; rw [Ty.shiftLft_variants, variants_iff]; rw [variants_iff] at h
    exact ⟨forall_map_of (fun τ hτ => ihτ τ hτ c) h.1,
      forall_variants_map_of (fun υs hυs υ hυ => ihV υs hυs υ hυ c) h.2⟩

end Ty.Formed

open Ty.Formed in
theorem Ty.Formed.open_iff (βs : List (Option Lifetime)) (k : Nat) (τ : Ty) :
    (τ.open βs k).Formed D ↔ τ.Formed D := by
  induction τ using Ty.induct generalizing k with
  | lit | var | symbolic => simp [Ty.open]
  | mutBorrow _ _ _ ihp ihc => simp [Ty.open, ihp, ihc]
  | mutLoan _ _ ih | shrLoan _ _ ih | shrBorrow _ _ ih | box _ ih | bot _ ih => simp [Ty.open, ih]
  | resBorrow _ _ _ _ ihp ihf => simp [Ty.open, ihp, ihf]
  | resLoan _ _ _ _ _ ihp ihc ihf => simp [Ty.open, ihp, ihc, ihf, Ty.shape_openLft]
  | ifThenElse _ _ _ ih₀ ih₁ => simp [Ty.open, ih₀, ih₁, Ty.shape_openLft]
  | tuple τs ih => simp only [Ty.open, tuple_iff]; exact forall_map_iff (fun τ hτ => ih τ hτ k)
  | adt T αs τs ih =>
    simp only [Ty.open, adt_iff, List.length_map]; exact and_congr Iff.rfl (forall_map_iff (fun τ hτ => ih τ hτ k))
  | cons T n τs υs ihτ ihυ =>
    simp only [Ty.open, cons_iff]
    exact and_congr (forall_map_iff (fun τ hτ => ihτ τ hτ k)) (forall_map_iff (fun τ hτ => ihυ τ hτ k))
  | fnPtr n C τs τ ihs ih =>
    simp only [Ty.open, fnPtr_iff]; exact and_congr (forall_map_iff (fun τ hτ => ihs τ hτ _)) (ih _)
  | variants T τs V ihτ ihV =>
    rw [Ty.open_variants, variants_iff, variants_iff]
    exact and_congr (forall_map_iff (fun τ hτ => ihτ τ hτ k))
      (forall_variants_map_iff (fun υs hυs υ hυ => ihV υs hυs υ hυ k))

open Ty.Formed in
theorem Ty.Formed.close_iff (βs : List Lifetime) (k : Nat) (τ : Ty) :
    (τ.close βs k).Formed D ↔ τ.Formed D := by
  induction τ using Ty.induct generalizing k with
  | lit | var | symbolic => simp [Ty.close]
  | mutBorrow _ _ _ ihp ihc => simp [Ty.close, ihp, ihc]
  | mutLoan _ _ ih | shrLoan _ _ ih | shrBorrow _ _ ih | box _ ih | bot _ ih => simp [Ty.close, ih]
  | resBorrow _ _ _ _ ihp ihf => simp [Ty.close, ihp, ihf]
  | resLoan _ _ _ _ _ ihp ihc ihf => simp [Ty.close, ihp, ihc, ihf, Ty.shape_closeLft]
  | ifThenElse _ _ _ ih₀ ih₁ => simp [Ty.close, ih₀, ih₁, Ty.shape_closeLft]
  | tuple τs ih => simp only [Ty.close, tuple_iff]; exact forall_map_iff (fun τ hτ => ih τ hτ k)
  | adt T αs τs ih =>
    simp only [Ty.close, adt_iff, List.length_map]; exact and_congr Iff.rfl (forall_map_iff (fun τ hτ => ih τ hτ k))
  | cons T n τs υs ihτ ihυ =>
    simp only [Ty.close, cons_iff]
    exact and_congr (forall_map_iff (fun τ hτ => ihτ τ hτ k)) (forall_map_iff (fun τ hτ => ihυ τ hτ k))
  | fnPtr n C τs τ ihs ih =>
    simp only [Ty.close, fnPtr_iff]; exact and_congr (forall_map_iff (fun τ hτ => ihs τ hτ _)) (ih _)
  | variants T τs V ihτ ihV =>
    rw [Ty.close_variants, variants_iff, variants_iff]
    exact and_congr (forall_map_iff (fun τ hτ => ihτ τ hτ k))
      (forall_variants_map_iff (fun υs hυs υ hυ => ihV υs hυs υ hυ k))

open Ty.Formed in
theorem Ty.Formed.mapOptLifetimes_iff (g : Option Lifetime → Option Lifetime) (τ : Ty) :
    (τ.mapOptLifetimes g).Formed D ↔ τ.Formed D := by
  induction τ using Ty.induct with
  | lit | var | symbolic => simp [Ty.mapOptLifetimes]
  | mutBorrow _ _ _ ihp ihc => simp [Ty.mapOptLifetimes, ihp, ihc]
  | mutLoan _ _ ih | shrLoan _ _ ih | shrBorrow _ _ ih | box _ ih | bot _ ih => simp [Ty.mapOptLifetimes, ih]
  | resBorrow _ _ _ _ ihp ihf => simp [Ty.mapOptLifetimes, ihp, ihf]
  | resLoan _ _ _ _ _ ihp ihc ihf => simp [Ty.mapOptLifetimes, ihp, ihc, ihf, Ty.shape_mapOptLifetimes]
  | ifThenElse _ _ _ ih₀ ih₁ => simp [Ty.mapOptLifetimes, ih₀, ih₁, Ty.shape_mapOptLifetimes]
  | tuple τs ih => simp only [Ty.mapOptLifetimes, tuple_iff]; exact forall_map_iff ih
  | adt T αs τs ih =>
    simp only [Ty.mapOptLifetimes, adt_iff, List.length_map]; exact and_congr Iff.rfl (forall_map_iff ih)
  | cons T n τs υs ihτ ihυ =>
    simp only [Ty.mapOptLifetimes, cons_iff]; exact and_congr (forall_map_iff ihτ) (forall_map_iff ihυ)
  | fnPtr n C τs τ ihs ih =>
    simp only [Ty.mapOptLifetimes, fnPtr_iff]; exact and_congr (forall_map_iff ihs) ih
  | variants T τs V ihτ ihV =>
    rw [Ty.mapOptLifetimes_variants, variants_iff, variants_iff]
    exact and_congr (forall_map_iff ihτ) (forall_variants_map_iff ihV)

private theorem Ty.shape_substLifetimes' (f : Lifetime → Lifetime) (τ : Ty) :
    (τ.substLifetimes f).shape = τ.shape := by
  induction τ using Ty.induct with
  | lit | var | symbolic => simp [Ty.substLifetimes]
  | mutBorrow _ _ _ ihp ihc => simp [Ty.substLifetimes, Ty.shape, ihp, ihc]
  | mutLoan _ _ ih | shrLoan _ _ ih | bot _ ih | shrBorrow _ _ ih | box _ ih =>
    simp [Ty.substLifetimes, Ty.shape, ih]
  | resBorrow _ _ _ _ ihp ihf => simp [Ty.substLifetimes, Ty.shape, ihp, ihf]
  | resLoan _ _ _ _ _ _ ih _ => simp [Ty.substLifetimes, Ty.shape, ih]
  | ifThenElse _ _ _ ih _ => simp [Ty.substLifetimes, Ty.shape, ih]
  | tuple τs ih =>
    simp only [Ty.substLifetimes, Ty.shape, List.map_map, Shape.tuple.injEq]
    exact List.map_congr_left fun τ hτ => ih τ hτ
  | adt _ _ τs ih | cons _ _ τs _ ih _ =>
    simp only [Ty.substLifetimes, Ty.shape, List.map_map, Shape.adt.injEq, true_and]
    exact List.map_congr_left fun τ hτ => ih τ hτ
  | variants _ τs _ ih _ =>
    rw [Ty.substLifetimes_variants]
    simp only [Ty.shape, List.map_map, Shape.adt.injEq, true_and]
    exact List.map_congr_left fun τ hτ => ih τ hτ
  | fnPtr _ _ τs τ ihs ih =>
    simp only [Ty.substLifetimes, Ty.shape, List.map_map, Shape.fnPtr.injEq, ih, and_true]
    exact List.map_congr_left fun τ hτ => ihs τ hτ

open Ty.Formed in
theorem Ty.Formed.substLifetimes_iff (σ : Lifetime → Lifetime) (τ : Ty) :
    (τ.substLifetimes σ).Formed D ↔ τ.Formed D := by
  induction τ using Ty.induct with
  | lit | var | symbolic => simp [Ty.substLifetimes]
  | mutBorrow _ _ _ ihp ihc => simp [Ty.substLifetimes, ihp, ihc]
  | mutLoan _ _ ih | shrLoan _ _ ih | shrBorrow _ _ ih | box _ ih | bot _ ih => simp [Ty.substLifetimes, ih]
  | resBorrow _ _ _ _ ihp ihf => simp [Ty.substLifetimes, ihp, ihf]
  | resLoan _ _ _ _ _ ihp ihc ihf => simp [Ty.substLifetimes, ihp, ihc, ihf, Ty.shape_substLifetimes']
  | ifThenElse _ _ _ ih₀ ih₁ => simp [Ty.substLifetimes, ih₀, ih₁, Ty.shape_substLifetimes']
  | tuple τs ih => simp only [Ty.substLifetimes, tuple_iff]; exact forall_map_iff ih
  | adt T αs τs ih =>
    simp only [Ty.substLifetimes, adt_iff, List.length_map]; exact and_congr Iff.rfl (forall_map_iff ih)
  | cons T n τs υs ihτ ihυ =>
    simp only [Ty.substLifetimes, cons_iff]; exact and_congr (forall_map_iff ihτ) (forall_map_iff ihυ)
  | fnPtr n C τs τ ihs ih =>
    simp only [Ty.substLifetimes, fnPtr_iff]; exact and_congr (forall_map_iff ihs) ih
  | variants T τs V ihτ ihV =>
    rw [Ty.substLifetimes_variants, variants_iff, variants_iff]
    exact and_congr (forall_map_iff ihτ) (forall_variants_map_iff ihV)

mutual
private def Shape.substF (f : String → Shape) : Shape → Shape
  | .var a => f a
  | .tuple ss => .tuple (Shape.substFs f ss)
  | .mutBorrow p c => .mutBorrow (Shape.substF f p) (Shape.substF f c)
  | .shrBorrow s => .shrBorrow (Shape.substF f s)
  | .box s => .box (Shape.substF f s)
  | .adt T ss => .adt T (Shape.substFs f ss)
  | .fnPtr ss s => .fnPtr (Shape.substFs f ss) (Shape.substF f s)
  | .lit l => .lit l

private def Shape.substFs (f : String → Shape) : List Shape → List Shape
  | [] => []
  | s :: ss => Shape.substF f s :: Shape.substFs f ss
end

private theorem Shape.substFs_eq (f : String → Shape) : ∀ ss : List Shape, Shape.substFs f ss = ss.map (Shape.substF f)
  | [] => rfl
  | s :: ss => by simp [Shape.substFs, Shape.substFs_eq f ss]

private theorem Ty.shape_subst' (τ : Ty) : ∀ σ : Subst,
    (τ.subst σ).shape = Shape.substF (fun a => (σ.tyVars a).shape) τ.shape := by
  induction τ using Ty.induct with
  | lit | symbolic => intro σ; simp [Ty.subst, Ty.shape, Shape.substF]
  | var a => intro σ; simp [Ty.subst, Ty.shape, Shape.substF]
  | mutBorrow _ _ _ ihp ihc => intro σ; simp [Ty.subst, Ty.shape, Shape.substF, ihp, ihc]
  | mutLoan _ _ ih | shrLoan _ _ ih | bot _ ih => intro σ; simp [Ty.subst, Ty.shape, ih]
  | shrBorrow _ _ ih | box _ ih => intro σ; simp [Ty.subst, Ty.shape, Shape.substF, ih]
  | resBorrow _ _ _ _ ihp ihf => intro σ; simp [Ty.subst, Ty.shape, Shape.substF, ihp, ihf]
  | resLoan _ _ _ _ _ _ ih _ => intro σ; simp [Ty.subst, Ty.shape, ih]
  | ifThenElse _ _ _ ih _ => intro σ; simp [Ty.subst, Ty.shape, ih]
  | tuple τs ih =>
    intro σ; simp only [Ty.subst, Ty.shape, Shape.substF, Shape.substFs_eq, List.map_map, Shape.tuple.injEq]
    exact List.map_congr_left fun τ hτ => ih τ hτ σ
  | adt T _ τs ih =>
    intro σ; simp only [Ty.subst, Ty.shape, Shape.substF, Shape.substFs_eq, List.map_map, Shape.adt.injEq, true_and]
    exact List.map_congr_left fun τ hτ => ih τ hτ σ
  | cons T _ τs _ ih _ =>
    intro σ; simp only [Ty.subst, Ty.shape, Shape.substF, Shape.substFs_eq, List.map_map, Shape.adt.injEq, true_and]
    exact List.map_congr_left fun τ hτ => ih τ hτ σ
  | variants T τs _ ih _ =>
    intro σ; rw [Ty.subst_variants]
    simp only [Ty.shape, Shape.substF, Shape.substFs_eq, List.map_map, Shape.adt.injEq, true_and]
    exact List.map_congr_left fun τ hτ => ih τ hτ σ
  | fnPtr _ _ τs τ ihs ih =>
    intro σ
    have e : (fun a => (σ.shift.tyVars a).shape) = fun a => (σ.tyVars a).shape := by
      funext a; simp [Subst.shift, Ty.shape_shiftLft]
    simp only [Ty.subst, Ty.shape, Shape.substF, Shape.substFs_eq, List.map_map, Shape.fnPtr.injEq, ih, e, and_true]
    exact List.map_congr_left fun τ hτ => by simp only [Function.comp_apply, ihs τ hτ, e]

open Ty.Formed in
theorem Ty.Formed.subst {σ : Subst} {τ : Ty} (h : τ.Formed D) (hσ : ∀ a, (σ.tyVars a).Formed D) :
    (τ.subst σ).Formed D := by
  induction τ using Ty.induct generalizing σ with
  | lit | symbolic => simp [Ty.subst]
  | var a => simpa [Ty.subst] using hσ a
  | mutBorrow _ _ _ ihp ihc => simp only [Ty.subst, mutBorrow_iff] at h ⊢; exact ⟨ihp h.1 hσ, ihc h.2 hσ⟩
  | mutLoan _ _ ih | shrLoan _ _ ih | shrBorrow _ _ ih =>
    simp only [Ty.subst, mutLoan_iff, shrLoan_iff, shrBorrow_iff] at h ⊢; exact ih h hσ
  | box _ ih | bot _ ih => simp only [Ty.subst, box_iff, bot_iff] at h ⊢; exact ih h hσ
  | resBorrow _ _ _ _ ihp ihf => simp only [Ty.subst, resBorrow_iff] at h ⊢; exact ⟨ihp h.1 hσ, ihf h.2 hσ⟩
  | resLoan _ _ _ _ _ ihp ihc ihf =>
    simp only [Ty.subst, resLoan_iff] at h ⊢
    exact ⟨ihp h.1 hσ, ihc h.2.1 hσ, ihf h.2.2.1 hσ, by rw [Ty.shape_subst', Ty.shape_subst', h.2.2.2]⟩
  | ifThenElse _ _ _ ih₀ ih₁ =>
    simp only [Ty.subst, ifThenElse_iff] at h ⊢
    exact ⟨ih₀ h.1 hσ, ih₁ h.2.1 hσ, by rw [Ty.shape_subst', Ty.shape_subst', h.2.2]⟩
  | tuple τs ih =>
    simp only [Ty.subst, tuple_iff] at h ⊢; exact forall_map_of (fun τ hτ hf => ih τ hτ hf hσ) h
  | adt T αs τs ih =>
    simp only [Ty.subst, adt_iff, List.length_map] at h ⊢
    exact ⟨h.1, forall_map_of (fun τ hτ hf => ih τ hτ hf hσ) h.2⟩
  | cons T n τs υs ihτ ihυ =>
    simp only [Ty.subst, cons_iff] at h ⊢
    exact ⟨forall_map_of (fun τ hτ hf => ihτ τ hτ hf hσ) h.1, forall_map_of (fun τ hτ hf => ihυ τ hτ hf hσ) h.2⟩
  | fnPtr n C τs τ ihs ih =>
    have hσ' : ∀ a, (σ.shift.tyVars a).Formed D := fun a => Ty.Formed.shiftLft _ 0 (hσ a)
    simp only [Ty.subst, fnPtr_iff] at h ⊢
    exact ⟨forall_map_of (fun τ hτ hf => ihs τ hτ hf hσ') h.1, ih h.2 hσ'⟩
  | variants T τs V ihτ ihV =>
    rw [Ty.subst_variants, variants_iff]; rw [variants_iff] at h
    exact ⟨forall_map_of (fun τ hτ hf => ihτ τ hτ hf hσ) h.1,
      forall_variants_map_of (fun υs hυs υ hυ hf => ihV υs hυs υ hυ hf hσ) h.2⟩

theorem TypeDecl.substParams_formed {T_d : TypeDecl} {αs : List (Option Lifetime)} {τs : List Ty}
    (h : ∀ τ ∈ τs, τ.Formed D) : ∀ a, ((T_d.substParams αs τs).tyVars a).Formed D := by
  intro a
  simp only [TypeDecl.substParams, Subst.ofParams]
  split
  · rename_i j _
    cases hj : τs[j]? with
    | none => exact .var a
    | some τ' => exact h τ' (List.mem_of_getElem? hj)
  · exact .var a

open Ty.Formed in
theorem Ty.WellFormed.formed {Δ : TyVarCtx} {τ : Ty} (h : τ.WellFormed D Δ) : τ.Formed D := by
  induction h with
  | lit hv | var hv _ | symbolic hv => subst hv; simp
  | tuple hv _ ih => subst hv; exact (Ty.Formed.tuple_iff _).mpr ih
  | adt hv hT hlenα hlen _ ih =>
    subst hv; simp only [Ty.Formed.adt_iff, List.length_map]
    exact ⟨fun T_d' hT' => (hT.unique hT') ▸ ⟨hlenα, hlen⟩, ih⟩
  | cons hv _ _ _ _ _ _ _ ihτ ihυ => subst hv; exact (Ty.Formed.cons_iff ..).mpr ⟨ihτ, ihυ⟩
  | box hv _ ih | shrBorrow hv _ ih | mutLoan hv _ ih | shrLoan hv _ ih | bot hv _ ih => subst hv; simpa using ih
  | mutBorrow hv _ _ _ ihp ihc => subst hv; exact (Ty.Formed.mutBorrow_iff ..).mpr ⟨ihp, ihc⟩
  | resBorrow hv _ _ _ ihp ihf => subst hv; exact (Ty.Formed.resBorrow_iff ..).mpr ⟨ihp, ihf⟩
  | resLoan hv h₁ h₂ _ _ _ ihp ihc ihf =>
    subst hv; exact (Ty.Formed.resLoan_iff ..).mpr ⟨ihp, ihc, ihf, h₁.toShape.symm.trans h₂.toShape⟩
  | ifThenElse hv hc _ _ ih₀ ih₁ => subst hv; exact (Ty.Formed.ifThenElse_iff ..).mpr ⟨ih₀, ih₁, hc.toShape⟩
  | fnPtr hv _ _ _ _ ihs ih =>
    subst hv
    exact (Ty.Formed.fnPtr_iff ..).mpr
      ⟨fun w hw => (Ty.Formed.open_iff _ 0 _).mp (ihs w hw), (Ty.Formed.open_iff _ 0 _).mp ih⟩
  | variants hv _ _ _ _ _ _ _ _ ihτ ihυ =>
    subst hv
    refine (Ty.Formed.variants_iff ..).mpr ⟨fun w hw => ?_, fun υs hυs υ hυ => ?_⟩
    · obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.mp hw
      exact ihτ j hj
    · obtain ⟨n, hn⟩ := Variants.exists_lookup_of_mem hυs
      obtain ⟨k, hk, rfl⟩ := List.mem_iff_getElem.mp hυ
      exact ihυ n υs hn k hk

theorem DeclCtx.WellFormed.ctor_formed (hD : D.WellFormed) {T : String} {T_d : TypeDecl} (hT : D.HasTypeDecl T T_d)
    (n : Nat) : ∀ υ ∈ (T_d.ctor n).types, υ.Formed D :=
  fun _ hυ => Ty.WellFormed.formed (hD.ctor_wellFormed hT n hυ)

open Ty.Formed in
theorem Compat.formed_iff (hD : D.WellFormed) {τ τ' : Ty} (h : Compat D τ τ') : τ.Formed D ↔ τ'.Formed D := by
  induction h with
  | refl h => subst h; rfl
  | symm _ ih => exact ih.symm
  | trans _ _ ih₀ ih₁ => exact ih₀.trans ih₁
  | tuple he₀ he₁ hlen _ ih =>
    subst he₀ he₁; simp only [Ty.Formed.tuple_iff]; exact forall_getElem_iff hlen ih
  | literalValue he₀ he₁ => subst he₀ he₁; simp [Literal.Val.toType]
  | mutBorrow he₀ he₁ _ _ ih₁ ih₂ => subst he₀ he₁; simp only [Ty.Formed.mutBorrow_iff, ih₁, ih₂]
  | shrBorrow he₀ he₁ _ ih => subst he₀ he₁; simp only [Ty.Formed.shrBorrow_iff, ih]
  | box he₀ he₁ _ ih => subst he₀ he₁; simp only [Ty.Formed.box_iff, ih]
  | mutLoan he₀ _ ih => subst he₀; simp only [Ty.Formed.mutLoan_iff, ih]
  | shrLoan he₀ _ ih => subst he₀; simp only [Ty.Formed.shrLoan_iff, ih]
  | bot he₀ _ ih => subst he₀; simp only [Ty.Formed.bot_iff, ih]
  | resBorrow he₀ _ ih => subst he₀; rw [Ty.Formed.resBorrow_iff, ← ih, Ty.Formed.mutBorrow_iff, and_comm]
  | resLoan he₀ _ h₂ _ ih₁ ih₂ ih₃ =>
    subst he₀; rw [Ty.Formed.resLoan_iff, ← ih₃]
    exact ⟨fun h => h.2.1, fun h => ⟨ih₁.mpr h, h, ih₂.mp h, h₂.toShape⟩⟩
  | adt he₀ he₁ hlenα hlen _ ih =>
    subst he₀ he₁; simp only [Ty.Formed.adt_iff, List.length_map, hlenα, hlen]
    exact and_congr Iff.rfl (forall_getElem_iff hlen ih)
  | consAdt he₀ he₁ hT hα hlenτ _ _ hf hlenυ _ ihτ ihυ _ =>
    subst he₀ he₁ hf
    simp only [Ty.Formed.cons_iff, Ty.Formed.adt_iff, List.length_map]
    have hτ := forall_getElem_iff hlenτ ihτ
    constructor
    · rintro ⟨h1, _⟩; exact ⟨fun T_d' hT' => (hT.unique hT') ▸ ⟨by omega, by omega⟩, hτ.mp h1⟩
    · rintro ⟨_, h2⟩
      refine ⟨hτ.mpr h2, (forall_getElem_iff hlenυ ihυ).mpr ?_⟩
      intro υ hυ
      simp only [TypeDecl.fieldTypes, List.mem_map] at hυ
      obtain ⟨w, hw, rfl⟩ := hυ
      exact Ty.Formed.subst (hD.ctor_formed hT _ w hw) (TypeDecl.substParams_formed h2)
  | fnPtr he₀ he₁ _ _ hlen _ _ _ _ ihs ih =>
    subst he₀ he₁; simp only [Ty.Formed.fnPtr_iff]
    exact and_congr (forall_getElem_iff hlen (fun i hi => by simpa only [Ty.Formed.open_iff] using ihs i hi))
      (by simpa only [Ty.Formed.open_iff] using ih)
  | symbolic he₀ _ ih => subst he₀; simp only [Ty.Formed.symbolic_iff, ← ih, Ty.Formed.lit_iff]
  | ifThenElse he₀ h₀ h₁ ih₀ ih₁ =>
    subst he₀; rw [Ty.Formed.ifThenElse_iff, ← ih₀]
    exact ⟨fun h => h.1, fun h => ⟨h, ih₁.mpr (ih₀.mp h), h₀.toShape.trans h₁.toShape.symm⟩⟩
  | variantsAdt he₀ he₁ hT hα hlenτ _ _ _ hσ hlenυ _ ihτ ihυ =>
    subst he₀ he₁ hσ
    simp only [Ty.Formed.variants_iff, Ty.Formed.adt_iff, List.length_map]
    have hτ := forall_getElem_iff hlenτ ihτ
    constructor
    · rintro ⟨h1, _⟩
      exact ⟨fun T_d' hT' => (hT.unique hT') ▸ ⟨by omega, by omega⟩, hτ.mp h1⟩
    · rintro ⟨_, h2⟩
      refine ⟨hτ.mpr h2, fun υs hυs υ hυ => ?_⟩
      obtain ⟨n, hn⟩ := Variants.exists_lookup_of_mem hυs
      obtain ⟨k, hk, rfl⟩ := List.mem_iff_getElem.mp hυ
      have hk' := hlenυ n υs hn ▸ hk
      exact (ihυ n υs hn k hk hk').mpr
        (Ty.Formed.subst (hD.ctor_formed hT n _ (List.mem_map_of_mem (List.getElem_mem hk')))
          (TypeDecl.substParams_formed h2))

/-- The constructor a match writes is formed when the ADT matched is. -/
theorem Ty.Formed.matchCons (hD : D.WellFormed) {T : String} {T_d : TypeDecl} (hT : D.HasTypeDecl T T_d) {k : Nat}
    {αs : List (Option Lifetime)} {τs : List Ty} (h : (Ty.adt T (αs.map LftVar.ofOpt) τs).Formed D) :
    (Ty.cons T k τs ((T_d.ctor k).types.map (Ty.subst (T_d.substParams αs τs)))).Formed D := by
  rw [Ty.Formed.adt_iff] at h
  refine (Ty.Formed.cons_iff ..).mpr ⟨h.2, ?_⟩
  simp only [List.forall_mem_map]
  exact fun w hw => Ty.Formed.subst (hD.ctor_formed hT k w hw) (TypeDecl.substParams_formed h.2)

end BorrowCheck.BC
