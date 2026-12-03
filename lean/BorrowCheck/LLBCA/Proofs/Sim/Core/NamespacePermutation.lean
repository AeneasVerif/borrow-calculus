module

public import BorrowCheck.BC.Proofs.AllValid
public import BorrowCheck.LLBCA.Proofs.Symbols
public import BorrowCheck.BC.Proofs.Binders
public import BorrowCheck.BC.Proofs.HR.LCv
public import BorrowCheck.BC.Proofs.SymbolsSubtyping
public import Mathlib.Logic.Equiv.Fintype

@[expose] public section

namespace BorrowCheck.LLBCA

/-- Extend a namespace on the finite physical support that a caller must retain. -/
theorem exists_namespace_permutation {ν : SymbolicId → SymbolicId}
    (hinj : Function.Injective ν) (S : Finset SymbolicId) :
    ∃ η : Equiv.Perm SymbolicId, ∀ s ∈ S, η s = ν s := by
  classical
  obtain ⟨η, hη⟩ := Equiv.Perm.exists_extending_pair
    (fun s : {s // s ∈ S} => (s : SymbolicId))
    (fun s : {s // s ∈ S} => ν s)
    Subtype.val_injective (hinj.comp Subtype.val_injective)
  exact ⟨η, fun s hs => hη ⟨s, hs⟩⟩

theorem substSymbolicIds_perm_symm (η : Equiv.Perm SymbolicId) (τ : BC.Ty) :
    (τ.substSymbolicIds η.symm).substSymbolicIds η = τ := by
  rw [BC.Ty.substSymbolicIds_comp]
  have h : (η : SymbolicId → SymbolicId) ∘ η.symm = id :=
    funext η.apply_symm_apply
  rw [h, BC.Ty.substSymbolicIds_id]

theorem env_substSymbolicIds_perm_symm (η : Equiv.Perm SymbolicId) (Ω : BC.Env) :
    (Ω.substSymbolicIds η.symm).substSymbolicIds η = Ω := by
  rw [BC.Env.substSymbolicIds_comp]
  have h : (η : SymbolicId → SymbolicId) ∘ η.symm = id :=
    funext η.apply_symm_apply
  rw [h, BC.Env.substSymbolicIds_id]

theorem toBCWithSymbolicIds_perm_pullback (η : Equiv.Perm SymbolicId) (Ω : Env) :
    (Ω.toBCWithSymbolicIds η).substSymbolicIds η.symm = Ω.toBC := by
  rw [Env.toBCWithSymbolicIds, BC.Env.substSymbolicIds_comp]
  have h : (η.symm : SymbolicId → SymbolicId) ∘ η = id :=
    funext η.symm_apply_apply
  rw [h, BC.Env.substSymbolicIds_id]

private theorem foldl_lifetimes_map {f : BC.Ty → BC.Ty} :
    ∀ {τs : List BC.Ty}, (∀ τ ∈ τs, (f τ).lifetimes = τ.lifetimes) →
      ∀ acc, (τs.map f).foldl (fun acc τ => acc ∪ τ.lifetimes) acc =
        τs.foldl (fun acc τ => acc ∪ τ.lifetimes) acc
  | [], _, _ => rfl
  | τ :: τs, h, acc => by
      simp only [List.map_cons, List.foldl_cons, h τ List.mem_cons_self]
      exact foldl_lifetimes_map (fun τ' h' => h τ' (List.mem_cons_of_mem _ h')) _

/-- Renaming the symbolic ids does not change the lifetimes of a type. -/
private theorem lifetimes_substSymbolicIds (ρ : SymbolicId → SymbolicId) (τ : BC.Ty) :
    (τ.substSymbolicIds ρ).lifetimes = τ.lifetimes := by
  induction τ using BC.Ty.induct with
  | lit | var | symbolic | bot => simp only [BC.Ty.substSymbolicIds, BC.Ty.lifetimes]
  | tuple τs ih =>
      simp only [BC.Ty.substSymbolicIds, BC.Ty.lifetimes]
      exact foldl_lifetimes_map ih _
  | mutBorrow α p c ihp ihc =>
      simp only [BC.Ty.substSymbolicIds, BC.Ty.lifetimes, ihp, ihc]
  | shrBorrow α τ ih => simp only [BC.Ty.substSymbolicIds, BC.Ty.lifetimes, ih]
  | mutLoan α τ ih => simp only [BC.Ty.substSymbolicIds, BC.Ty.lifetimes, ih]
  | shrLoan α τ ih => simp only [BC.Ty.substSymbolicIds, BC.Ty.lifetimes, ih]
  | resLoan α p c β f ihp ihc ihf =>
      simp only [BC.Ty.substSymbolicIds, BC.Ty.lifetimes, ihp, ihc, ihf]
  | resBorrow α p β f ihp ihf =>
      simp only [BC.Ty.substSymbolicIds, BC.Ty.lifetimes, ihp, ihf]
  | box τ ih => simp only [BC.Ty.substSymbolicIds, BC.Ty.lifetimes, ih]
  | adt T αs τs ih =>
      simp only [BC.Ty.substSymbolicIds, BC.Ty.lifetimes, foldl_lifetimes_map ih]
  | cons T n τs υs _ ihυ =>
      simp only [BC.Ty.substSymbolicIds, BC.Ty.lifetimes, foldl_lifetimes_map ihυ]
  | fnPtr n C τs τ ihs ih =>
      simp only [BC.Ty.substSymbolicIds, BC.Ty.lifetimes, foldl_lifetimes_map ihs, ih]
  | ifThenElse s τ₀ τ₁ ih₀ ih₁ =>
      simp only [BC.Ty.substSymbolicIds, BC.Ty.lifetimes, ih₀, ih₁]
  | variants T τs V _ ihV =>
      rw [BC.Ty.substSymbolicIds_variants, BC.Ty.lifetimes_variants, BC.Ty.lifetimes_variants,
        BC.Variants.unionMap_map_optMap]
      exact BC.Variants.unionMap_congr fun υs hυs =>
        foldl_lifetimes_map (fun υ hυ => ihV υs hυs υ hυ) _

/-- Renaming the symbolic ids does not change the validity of the lifetimes of a
    type. -/
theorem allValidLifetimes_substSymbolicIds (ρ : SymbolicId → SymbolicId)
    (Γ : BC.LftCtx) (τ : BC.Ty) :
    (τ.substSymbolicIds ρ).ValidLifetimes Γ ↔ τ.ValidLifetimes Γ := by
  revert Γ
  induction τ using BC.Ty.induct_open with
  | lit | var | symbolic | bot =>
      intro Γ
      simp only [BC.Ty.substSymbolicIds, BC.Ty.ValidLifetimes_lit,
          BC.Ty.ValidLifetimes_var, BC.Ty.ValidLifetimes_bot,
          BC.Ty.ValidLifetimes_symbolic]
  | tuple τs ih =>
      intro Γ
      simp only [BC.Ty.substSymbolicIds, BC.Ty.ValidLifetimes_tuple, List.forall_mem_map]
      exact forall₂_congr fun τ hτ => ih τ hτ Γ
  | mutBorrow α p c ihp ihc =>
      intro Γ
      simp only [BC.Ty.substSymbolicIds, BC.Ty.ValidLifetimes_mutBorrow, ihp Γ, ihc Γ]
  | shrBorrow α τ ih =>
      intro Γ
      simp only [BC.Ty.substSymbolicIds, BC.Ty.ValidLifetimes_shrBorrow, ih Γ]
  | mutLoan α τ ih =>
      intro Γ
      simp only [BC.Ty.substSymbolicIds, BC.Ty.ValidLifetimes_mutLoan, ih Γ]
  | shrLoan α τ ih =>
      intro Γ
      simp only [BC.Ty.substSymbolicIds, BC.Ty.ValidLifetimes_shrLoan, ih Γ]
  | resLoan α p c β f ihp ihc ihf =>
      intro Γ
      simp only [BC.Ty.substSymbolicIds, BC.Ty.ValidLifetimes_resLoan, ihp Γ, ihc Γ, ihf Γ]
  | resBorrow α p β f ihp ihf =>
      intro Γ
      simp only [BC.Ty.substSymbolicIds, BC.Ty.ValidLifetimes_resBorrow, ihp Γ, ihf Γ]
  | box τ ih =>
      intro Γ
      simp only [BC.Ty.substSymbolicIds, BC.Ty.ValidLifetimes_box, ih Γ]
  | adt T αs τs ih =>
      intro Γ
      simp only [BC.Ty.substSymbolicIds, BC.Ty.ValidLifetimes_adt, List.forall_mem_map]
      exact and_congr_right fun _ => forall₂_congr fun τ hτ => ih τ hτ Γ
  | cons T n τs υs _ ihυ =>
      intro Γ
      simp only [BC.Ty.substSymbolicIds, BC.Ty.ValidLifetimes_cons, List.forall_mem_map]
      exact forall₂_congr fun υ hυ => ihυ υ hυ Γ
  | fnPtr n C τs τ ihs ih _ =>
      intro Γ
      simp only [BC.Ty.substSymbolicIds, BC.Ty.ValidLifetimes_fnPtr, List.forall_mem_map]
      exact and_congr_right fun _ =>
        and_congr (forall₂_congr fun τ' hτ' => ihs τ' hτ' Γ) (ih Γ)
  | ifThenElse s τ₀ τ₁ ih₀ ih₁ =>
      intro Γ
      simp only [BC.Ty.substSymbolicIds, BC.Ty.ValidLifetimes_ifThenElse, ih₀ Γ, ih₁ Γ]
  | variants T τs V _ ihV =>
      intro Γ
      rw [BC.Ty.substSymbolicIds_variants, BC.Ty.ValidLifetimes_variants,
        BC.Ty.ValidLifetimes_variants, BC.Variants.forall_mem_map_optMap]
      exact forall₂_congr fun υs hυs => forall₂_congr fun υ hυ => ihV υs hυs υ hυ Γ

/-- Renaming the symbolic ids does not change the liveness of the lifetimes of a
    type. -/
theorem allLiveLifetimes_substSymbolicIds (ρ : SymbolicId → SymbolicId)
    (Γ : BC.LftCtx) (τ : BC.Ty) :
    (τ.substSymbolicIds ρ).LiveLifetimes Γ ↔ τ.LiveLifetimes Γ := by
  revert Γ
  induction τ using BC.Ty.induct_open with
  | lit | var | symbolic | bot =>
      intro Γ
      simp only [BC.Ty.substSymbolicIds, BC.Ty.LiveLifetimes_lit,
          BC.Ty.LiveLifetimes_var, BC.Ty.LiveLifetimes_bot,
          BC.Ty.LiveLifetimes_symbolic]
  | tuple τs ih =>
      intro Γ
      simp only [BC.Ty.substSymbolicIds, BC.Ty.LiveLifetimes_tuple, List.forall_mem_map]
      exact forall₂_congr fun τ hτ => ih τ hτ Γ
  | mutBorrow α p c ihp ihc =>
      intro Γ
      simp only [BC.Ty.substSymbolicIds, BC.Ty.LiveLifetimes_mutBorrow, ihp Γ, ihc Γ]
  | shrBorrow α τ ih =>
      intro Γ
      simp only [BC.Ty.substSymbolicIds, BC.Ty.LiveLifetimes_shrBorrow, ih Γ]
  | mutLoan α τ ih =>
      intro Γ
      simp only [BC.Ty.substSymbolicIds, BC.Ty.LiveLifetimes_mutLoan, ih Γ]
  | shrLoan α τ ih =>
      intro Γ
      simp only [BC.Ty.substSymbolicIds, BC.Ty.LiveLifetimes_shrLoan, ih Γ]
  | resLoan α p c β f ihp ihc ihf =>
      intro Γ
      simp only [BC.Ty.substSymbolicIds, BC.Ty.LiveLifetimes_resLoan, ihp Γ, ihc Γ, ihf Γ]
  | resBorrow α p β f ihp ihf =>
      intro Γ
      simp only [BC.Ty.substSymbolicIds, BC.Ty.LiveLifetimes_resBorrow, ihp Γ, ihf Γ]
  | box τ ih =>
      intro Γ
      simp only [BC.Ty.substSymbolicIds, BC.Ty.LiveLifetimes_box, ih Γ]
  | adt T αs τs ih =>
      intro Γ
      simp only [BC.Ty.substSymbolicIds, BC.Ty.LiveLifetimes_adt, List.forall_mem_map]
      exact and_congr_right fun _ => forall₂_congr fun τ hτ => ih τ hτ Γ
  | cons T n τs υs _ ihυ =>
      intro Γ
      simp only [BC.Ty.substSymbolicIds, BC.Ty.LiveLifetimes_cons, List.forall_mem_map]
      exact forall₂_congr fun υ hυ => ihυ υ hυ Γ
  | fnPtr n C τs τ ihs ih _ =>
      intro Γ
      simp only [BC.Ty.substSymbolicIds, BC.Ty.LiveLifetimes_fnPtr, List.forall_mem_map]
      exact and_congr_right fun _ =>
        and_congr (forall₂_congr fun τ' hτ' => ihs τ' hτ' Γ) (ih Γ)
  | ifThenElse s τ₀ τ₁ ih₀ ih₁ =>
      intro Γ
      simp only [BC.Ty.substSymbolicIds, BC.Ty.LiveLifetimes_ifThenElse, ih₀ Γ, ih₁ Γ]
  | variants T τs V _ ihV =>
      intro Γ
      rw [BC.Ty.substSymbolicIds_variants, BC.Ty.LiveLifetimes_variants,
        BC.Ty.LiveLifetimes_variants, BC.Variants.forall_mem_map_optMap]
      exact forall₂_congr fun υs hυs => forall₂_congr fun υ hυ => ihV υs hυs υ hυ Γ

end BorrowCheck.LLBCA
