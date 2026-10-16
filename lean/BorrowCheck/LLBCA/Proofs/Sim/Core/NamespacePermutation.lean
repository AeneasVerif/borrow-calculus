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
theorem exists_namespace_permutation {ν : SymbolId → SymbolId}
    (hinj : Function.Injective ν) (S : Finset SymbolId) :
    ∃ η : Equiv.Perm SymbolId, ∀ s ∈ S, η s = ν s := by
  classical
  obtain ⟨η, hη⟩ := Equiv.Perm.exists_extending_pair
    (fun s : {s // s ∈ S} => (s : SymbolId))
    (fun s : {s // s ∈ S} => ν s)
    Subtype.val_injective (hinj.comp Subtype.val_injective)
  exact ⟨η, fun s hs => hη ⟨s, hs⟩⟩

theorem substSymbols_perm_symm (η : Equiv.Perm SymbolId) (τ : BC.Value) :
    (τ.substSymbols η.symm).substSymbols η = τ := by
  rw [BC.Value.substSymbols_comp]
  have h : (η : SymbolId → SymbolId) ∘ η.symm = id :=
    funext η.apply_symm_apply
  rw [h, BC.Value.substSymbols_id]

theorem env_substSymbols_perm_symm (η : Equiv.Perm SymbolId) (Ω : BC.Env) :
    (Ω.substSymbols η.symm).substSymbols η = Ω := by
  rw [BC.Env.substSymbols_comp]
  have h : (η : SymbolId → SymbolId) ∘ η.symm = id :=
    funext η.apply_symm_apply
  rw [h, BC.Env.substSymbols_id]

theorem toBCWithSymbols_perm_pullback (η : Equiv.Perm SymbolId) (Ω : Env) :
    (Ω.toBCWithSymbols η).substSymbols η.symm = Ω.toBC := by
  rw [Env.toBCWithSymbols, BC.Env.substSymbols_comp]
  have h : (η.symm : SymbolId → SymbolId) ∘ η = id :=
    funext η.symm_apply_apply
  rw [h, BC.Env.substSymbols_id]

private theorem foldl_allLifetimes_map {f : BC.Value → BC.Value} :
    ∀ {τs : List BC.Value}, (∀ τ ∈ τs, (f τ).allLifetimes = τ.allLifetimes) →
      ∀ acc, (τs.map f).foldl (fun acc τ => acc ∪ τ.allLifetimes) acc =
        τs.foldl (fun acc τ => acc ∪ τ.allLifetimes) acc
  | [], _, _ => rfl
  | τ :: τs, h, acc => by
      simp only [List.map_cons, List.foldl_cons, h τ List.mem_cons_self]
      exact foldl_allLifetimes_map (fun τ' h' => h τ' (List.mem_cons_of_mem _ h')) _

/-- Renaming the symbols does not change the lifetimes of a type. -/
private theorem allLifetimes_substSymbols (ρ : SymbolId → SymbolId) (τ : BC.Value) :
    (τ.substSymbols ρ).allLifetimes = τ.allLifetimes := by
  induction τ using BC.Value.induct with
  | lit | var | symbolic | bot => simp only [BC.Value.substSymbols, BC.Value.allLifetimes]
  | tuple τs ih =>
      simp only [BC.Value.substSymbols, BC.Value.allLifetimes]
      exact foldl_allLifetimes_map ih _
  | mutBorrow α p c ihp ihc =>
      simp only [BC.Value.substSymbols, BC.Value.allLifetimes, ihp, ihc]
  | shrBorrow α τ ih => simp only [BC.Value.substSymbols, BC.Value.allLifetimes, ih]
  | mutLoan α τ ih => simp only [BC.Value.substSymbols, BC.Value.allLifetimes, ih]
  | shrLoan α τ ih => simp only [BC.Value.substSymbols, BC.Value.allLifetimes, ih]
  | resLoan α p c β f ihp ihc ihf =>
      simp only [BC.Value.substSymbols, BC.Value.allLifetimes, ihp, ihc, ihf]
  | resBorrow α p β f ihp ihf =>
      simp only [BC.Value.substSymbols, BC.Value.allLifetimes, ihp, ihf]
  | box τ ih => simp only [BC.Value.substSymbols, BC.Value.allLifetimes, ih]
  | adt T αs τs ih =>
      simp only [BC.Value.substSymbols, BC.Value.allLifetimes, foldl_allLifetimes_map ih]
  | cons T n τs υs _ ihυ =>
      simp only [BC.Value.substSymbols, BC.Value.allLifetimes, foldl_allLifetimes_map ihυ]
  | fnPtr n C τs τ ihs ih =>
      simp only [BC.Value.substSymbols, BC.Value.allLifetimes, foldl_allLifetimes_map ihs, ih]
  | ifThenElse s τ₀ τ₁ ih₀ ih₁ =>
      simp only [BC.Value.substSymbols, BC.Value.allLifetimes, ih₀, ih₁]

/-- Renaming the symbols does not change the validity of the lifetimes of a
    type. -/
theorem allValidLifetimes_substSymbols (ρ : SymbolId → SymbolId)
    (Γ : BC.LftCtx) (τ : BC.Value) :
    (τ.substSymbols ρ).AllValidLifetimes Γ ↔ τ.AllValidLifetimes Γ := by
  revert Γ
  induction τ using BC.Value.induct_open with
  | lit | var | symbolic | bot =>
      intro Γ
      simp only [BC.Value.substSymbols, BC.Value.AllValidLifetimes_lit,
          BC.Value.AllValidLifetimes_var, BC.Value.AllValidLifetimes_bot,
          BC.Value.AllValidLifetimes_symbolic]
  | tuple τs ih =>
      intro Γ
      simp only [BC.Value.substSymbols, BC.Value.AllValidLifetimes_tuple, List.forall_mem_map]
      exact forall₂_congr fun τ hτ => ih τ hτ Γ
  | mutBorrow α p c ihp ihc =>
      intro Γ
      simp only [BC.Value.substSymbols, BC.Value.AllValidLifetimes_mutBorrow, ihp Γ, ihc Γ]
  | shrBorrow α τ ih =>
      intro Γ
      simp only [BC.Value.substSymbols, BC.Value.AllValidLifetimes_shrBorrow, ih Γ]
  | mutLoan α τ ih =>
      intro Γ
      simp only [BC.Value.substSymbols, BC.Value.AllValidLifetimes_mutLoan, ih Γ]
  | shrLoan α τ ih =>
      intro Γ
      simp only [BC.Value.substSymbols, BC.Value.AllValidLifetimes_shrLoan, ih Γ]
  | resLoan α p c β f ihp ihc ihf =>
      intro Γ
      simp only [BC.Value.substSymbols, BC.Value.AllValidLifetimes_resLoan, ihp Γ, ihc Γ, ihf Γ]
  | resBorrow α p β f ihp ihf =>
      intro Γ
      simp only [BC.Value.substSymbols, BC.Value.AllValidLifetimes_resBorrow, ihp Γ, ihf Γ]
  | box τ ih =>
      intro Γ
      simp only [BC.Value.substSymbols, BC.Value.AllValidLifetimes_box, ih Γ]
  | adt T αs τs ih =>
      intro Γ
      simp only [BC.Value.substSymbols, BC.Value.AllValidLifetimes_adt, List.forall_mem_map]
      exact and_congr_right fun _ => forall₂_congr fun τ hτ => ih τ hτ Γ
  | cons T n τs υs _ ihυ =>
      intro Γ
      simp only [BC.Value.substSymbols, BC.Value.AllValidLifetimes_cons, List.forall_mem_map]
      exact forall₂_congr fun υ hυ => ihυ υ hυ Γ
  | fnPtr n C τs τ _ _ ihopen =>
      intro Γ
      have hl : (BC.Value.fnPtr n C (τs.map (BC.Value.substSymbols ρ))
          (τ.substSymbols ρ)).allLifetimes = (BC.Value.fnPtr n C τs τ).allLifetimes := by
        have h := allLifetimes_substSymbols ρ (.fnPtr n C τs τ)
        simpa only [BC.Value.substSymbols] using h
      simp only [BC.Value.substSymbols]
      rw [BC.Value.AllValidLifetimes_fnPtr, BC.Value.AllValidLifetimes_fnPtr, hl]
      refine exists_congr fun βs => and_congr_right fun _ => and_congr_right fun _ => ?_
      simp only [List.forall_mem_map, ← BC.Value.substSymbols_openBody]
      exact and_congr (forall₂_congr fun τ' hτ' => (ihopen 0 (βs.map some)).1 τ' hτ' _)
        ((ihopen 0 (βs.map some)).2 _)
  | ifThenElse s τ₀ τ₁ ih₀ ih₁ =>
      intro Γ
      simp only [BC.Value.substSymbols, BC.Value.AllValidLifetimes_ifThenElse, ih₀ Γ, ih₁ Γ]

end BorrowCheck.LLBCA
