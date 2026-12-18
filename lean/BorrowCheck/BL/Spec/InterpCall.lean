module

public import BorrowCheck.BL.Spec.InterpSubst
public import BorrowCheck.BC.FunDeclWellFormed

@[expose] public section

set_option linter.unusedSectionVars false
set_option linter.concreteInstances false

/-! The interpretation of a callee: the naming of `ι.subst σ` at a call, the shapes of declared types, the atoms
    of a type argument. The relabelling itself is `shareIn_subst_wf` (`NomUnfold`). -/

namespace BorrowCheck.BL

open BorrowCheck.BC (Shape)
open BorrowCheck.BC FromBC

variable [Adts] {A : Type} {ι : Interp A}

/-! ### The substitution of a call -/

section Call

variable {f_d : FunDecl} {αs : List Lifetime} {τs : List Ty}

/-- The lifetime that instantiates a lifetime parameter of `f_d`. -/
def callAct (f_d : FunDecl) (αs : List Lifetime) (α : Lifetime) : Lifetime :=
  match f_d.lifetimes.findIdx? (fun β => decide (β = α)) with
  | some i => αs[i]?.getD α
  | none => α

theorem callSubst_lftVars (hα : αs.length = f_d.lifetimes.length) (α : Lifetime) :
    (f_d.substParams (αs.map some) τs).lftVars α =
      if α ∈ f_d.lifetimes then some (callAct f_d αs α) else none := by
  simp only [FunDecl.substParams, Subst.ofParams, callAct]
  cases hi : f_d.lifetimes.findIdx? (fun β => decide (β = α)) with
  | none =>
    have : α ∉ f_d.lifetimes := fun hm => by
      have := List.findIdx?_eq_none_iff.1 hi α hm
      simp at this
    simp [this]
  | some i =>
    obtain ⟨hil, hie, -⟩ := List.findIdx?_eq_some_iff_getElem.1 hi
    have hm : α ∈ f_d.lifetimes := by simp at hie; exact hie ▸ List.getElem_mem hil
    have hia : i < αs.length := hα ▸ hil
    simp [hm, List.getElem?_eq_getElem hia]

/-- The naming of `ι.subst σ` at a call: a lifetime parameter names the atom of its actual, every other name
    the atom of `∅`. -/
theorem subst_call_lft (hα : αs.length = f_d.lifetimes.length) (α : Lifetime) :
    (ι.subst (f_d.substParams (αs.map some) τs)).lft (some α) =
      if α ∈ f_d.lifetimes then ι.lft (some (callAct f_d αs α)) else ι.lft none := by
  rw [Interp.subst_lft, Option.bind_some, callSubst_lftVars hα]
  split_ifs <;> rfl

theorem callSubst_tyVars_map {αs' : List (Option Lifetime)} {αs : List (Option Lifetime)} (g : Ty → Ty)
    (hlen : τs.length = f_d.typeVars.length) {a : String} (ha : a ∈ f_d.typeVars) :
    (f_d.substParams αs' (τs.map g)).tyVars a = g ((f_d.substParams αs τs).tyVars a) := by
  obtain ⟨j, hj⟩ : ∃ j, f_d.typeVars.findIdx? (fun b => decide (b = a)) = some j :=
    Option.isSome_iff_exists.1 (by rw [List.findIdx?_isSome]; exact List.any_eq_true.2 ⟨a, ha, by simp⟩)
  have hjl : j < τs.length := hlen ▸ (List.findIdx?_eq_some_iff_getElem.1 hj).1
  simp only [FunDecl.substParams, Subst.ofParams, hj, List.getElem?_map, List.getElem?_eq_getElem hjl,
    Option.map_some, Option.getD_some]

theorem callSubst_tyVars_mem {αs : List (Option Lifetime)} (hlen : τs.length = f_d.typeVars.length) {a : String}
    (ha : a ∈ f_d.typeVars) : (f_d.substParams αs τs).tyVars a ∈ τs := by
  obtain ⟨j, hj⟩ : ∃ j, f_d.typeVars.findIdx? (fun b => decide (b = a)) = some j :=
    Option.isSome_iff_exists.1 (by rw [List.findIdx?_isSome]; exact List.any_eq_true.2 ⟨a, ha, by simp⟩)
  have hjl : j < τs.length := hlen ▸ (List.findIdx?_eq_some_iff_getElem.1 hj).1
  simp only [FunDecl.substParams, Subst.ofParams, hj, List.getElem?_eq_getElem hjl, Option.getD_some]
  exact List.getElem_mem hjl

theorem callSubst_tyVars_not {αs : List (Option Lifetime)} {a : String} (ha : a ∉ f_d.typeVars) :
    (f_d.substParams αs τs).tyVars a = .var a := by
  have : f_d.typeVars.findIdx? (fun b => decide (b = a)) = none :=
    List.findIdx?_eq_none_iff.2 fun b hb => by simpa using fun e : b = a => ha (e ▸ hb)
  simp [FunDecl.substParams, Subst.ofParams, this]

theorem callSubst_tyVars_get {αs : List (Option Lifetime)} (hnd : f_d.typeVars.Nodup)
    (hlen : τs.length = f_d.typeVars.length) {i : Nat} (hi : i < f_d.typeVars.length) :
    (f_d.substParams αs τs).tyVars f_d.typeVars[i] = τs[i]'(hlen ▸ hi) := by
  have hj : f_d.typeVars.findIdx? (fun b => decide (b = f_d.typeVars[i])) = some i :=
    List.findIdx?_eq_some_iff_getElem.2 ⟨hi, by simp, fun j hj => by
      simpa using fun e => absurd ((List.Nodup.getElem_inj_iff hnd).1 e) (Nat.ne_of_lt hj)⟩
  simp [FunDecl.substParams, Subst.ofParams, hj, List.getElem?_eq_getElem (hlen ▸ hi : i < τs.length)]

theorem tyVarMove_idx {a : String} (h : TyVarMove f_d.tyVarCtx a) :
    ∃ i, ∃ hi : i < f_d.typeVars.length, f_d.varIsMove i = true ∧ a = f_d.typeVars[i] := by
  simp only [TyVarMove, FunDecl.tyVarCtx, Set.mem_ofPred_eq] at h
  rcases h with ⟨i, hi, hm, he⟩ | ⟨_, _, _, he⟩ | ⟨_, _, _, he⟩
  · exact ⟨i, hi, hm, (TyVarConstraint.mk.inj he).1⟩
  · exact absurd (TyVarConstraint.mk.inj he).2 (by decide)
  · exact absurd (TyVarConstraint.mk.inj he).2 (by decide)

theorem tyVarForget_idx {a : String} (h : TyVarForget f_d.tyVarCtx a) :
    ∃ i, ∃ hi : i < f_d.typeVars.length, f_d.varIsForget i = true ∧ a = f_d.typeVars[i] := by
  simp only [TyVarForget, FunDecl.tyVarCtx, Set.mem_ofPred_eq] at h
  rcases h with ⟨_, _, _, he⟩ | ⟨_, _, _, he⟩ | ⟨i, hi, hm, he⟩
  · exact absurd (TyVarConstraint.mk.inj he).2 (by decide)
  · exact absurd (TyVarConstraint.mk.inj he).2 (by decide)
  · exact ⟨i, hi, hm, (TyVarConstraint.mk.inj he).1⟩

end Call

/-! ### The atoms of a type argument -/

theorem over_atom {Γ : LftCtx} {P : A → Prop} (hP : ∀ α ∈ Γ.live, P (ι.lft (some α))) (α : Option Lifetime)
    (h : (match (do let a ← α; pure (LftVar.free a) : Option LftVar) with
      | some (.bound _) => True
      | α' => LftLiveOpt Γ (LftVar.toFree? α'))) :
    P (ι.lft (LftVar.toFree? (do let a ← α; pure (LftVar.free a)))) := by
  rcases α with _ | a
  · exact (h : LftLiveOpt Γ none).elim
  · exact hP a h

end BorrowCheck.BL
