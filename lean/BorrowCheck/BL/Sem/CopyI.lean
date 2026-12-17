module

public import BorrowCheck.BL.Sem.PlainLoc
public import BorrowCheck.BL.Spec.SoundMove
public import BorrowCheck.BL.Spec.NomVariance

@[expose] public noncomputable section

/-! The alternatives of a declared type's unfolding, and the type argument a copy clause selects. -/

set_option linter.unusedSectionVars false

namespace BorrowCheck.BL.RawI

open Iris Iris.BI Timed IslandsI
open BorrowCheck.BC (Shape Copy)
open BorrowCheck.BC FromBC

variable {D : DeclCtx} {Δ : TyVarCtx} {τ τ' : Ty}

variable [Adts] {ι : Interp CAtom}

open Sound (unfold_adt getD_lt)

theorem mem_declAlts {U_d : TypeDecl} {ss : List Shape} {sks : List Ty} {a₀ : CAtom} {ats : List CAtom}
    {σs : List (Share CAtom BCLeaf Shape)} {a : Nat × List (Share CAtom BCLeaf Shape)} {σ : Share CAtom BCLeaf Shape}
    (ha : a ∈ declAlts U_d ss sks a₀ ats σs) (hσ : σ ∈ a.2) :
    ∃ n < U_d.constructors.length, ∃ υ ∈ (U_d.ctor n).types,
      σ = shareR (declLft U_d a₀ (declLfts sks ats)) (declShp U_d ss) (declCk U_d sks) (declCa U_d sks ats)
        (declTy U_d ss σs) (fun _ _ => default) υ := by
  unfold declAlts at ha
  obtain ⟨n, hn, rfl⟩ := List.mem_iff_getElem.1 ha
  have hn' : n < U_d.constructors.length := by simpa using hn
  have hc : U_d.constructors[n] = U_d.ctor n := by simp [TypeDecl.ctor, List.getElem?_eq_getElem hn']
  simp only [List.getElem_mapIdx, hc, List.mem_map] at hσ
  obtain ⟨υ, hυ, rfl⟩ := hσ
  exact ⟨n, hn', υ, hυ, rfl⟩

theorem declTy_copy (hD : D.WellFormed) {U : String} {U_d : TypeDecl} {C : List Bool} (hU : D.HasTypeDecl U U_d)
    (hC : U_d.copy = some C) {a : String} (ha : TyVarCopy U_d.tyVarCtxCopy a) :
    ∃ j, ∃ hj : j < U_d.typeVars.length, C[j]? = some true ∧ ∀ (ss : List Shape) (σs : List (Share CAtom BCLeaf Shape))
      (hl : U_d.typeVars.length ≤ σs.length), declTy U_d ss σs a = σs[j]'(lt_of_lt_of_le hj hl) := by
  simp only [TyVarCopy, TypeDecl.tyVarCtxCopy, TypeDecl.tyVarCtx, Set.mem_union, Set.mem_ofPred_eq] at ha
  rcases ha with ⟨i, hi, -, e⟩ | ⟨i, hi, C', hC', hCi, e⟩
  · cases e
  · rw [hC] at hC'; cases hC'
    obtain rfl : a = U_d.typeVars[i].name := by injection e
    have hnd := (hD.consistent hU).2.2.2.2.1
    have hidx : U_d.tyIdx U_d.typeVars[i].name = some i := by
      unfold TypeDecl.tyIdx
      rw [List.findIdx?_eq_some_iff_getElem]
      refine ⟨by simpa using hi, by simp, fun k hk => ?_⟩
      have hk' : k < U_d.typeVars.length := lt_trans hk hi
      have hne : U_d.typeVars[k].name ≠ U_d.typeVars[i].name := fun h =>
        absurd ((List.Nodup.getElem_inj_iff hnd (i := k) (j := i) (hi := by simpa using hk')
          (hj := by simpa using hi)).1 (by simpa using h)) (Nat.ne_of_lt hk)
      simpa using hne
    exact ⟨i, hi, hCi, fun ss σs hl => by simp only [declTy, hidx]; exact getD_lt _ _⟩

end BorrowCheck.BL.RawI
