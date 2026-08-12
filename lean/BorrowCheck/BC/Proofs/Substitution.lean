import BorrowCheck.BC.DeclWellFormed
import BorrowCheck.BC.Proofs.Subtyping

/-!
# Substitution lemmas for declared field types

`TypeDecl.WellFormed` states its conditions about the *declared* field types, which live
under the declaration's own contexts `T_d.tyVarCtx` and `T_d.lftCtx`. Every use of those
conditions is about an *instantiated* field type `subst(σ, τ)` under the ambient contexts
`Δ` and `Γ`. The lemmas here bridge the two: a declared property transfers to the
instantiation as soon as the type arguments themselves have the property that the
declaration's context ascribes to the corresponding binder.

This is the ingredient the ADT cases of the LLBCα ↔ BC transport proofs were missing.
-/

namespace BorrowCheck.BC

/-- If a type variable is `move` in a declaration's own type-variable context then it is
one of the declaration's binders, and we can name its index. -/
theorem TyVarMove.tyVarCtx_index {T_d : TypeDecl} {a : String}
    (h : TyVarMove T_d.tyVarCtx a) :
    ∃ i, ∃ _ : i < T_d.typeVars.length, (T_d.typeVars[i]).name = a := by
  simp only [TyVarMove, TypeDecl.tyVarCtx, Set.mem_setOf_eq] at h
  rcases h with ⟨i, hi, C, _, _, heq⟩ | ⟨i, hi, C, inside, _, _, heq⟩
  · exact ⟨i, hi, by injection heq with h1 _; exact h1.symm⟩
  · exact ⟨i, hi, by injection heq with h1 _; exact h1.symm⟩

/-- `findIdx?` on the declaration's binder names succeeds whenever some binder carries the
name we are looking for. -/
theorem TypeDecl.findIdx?_isSome_of_mem {T_d : TypeDecl} {a : String}
    {i : Nat} (hi : i < T_d.typeVars.length) (hname : (T_d.typeVars[i]).name = a) :
    ∃ j, ∃ _ : j < T_d.typeVars.length,
      T_d.typeVars.findIdx? (fun b => b.name = a) = some j ∧
        (T_d.typeVars[j]).name = a := by
  have hfind : (T_d.typeVars.findIdx? (fun b => b.name = a)).isSome := by
    rw [List.findIdx?_isSome, List.any_eq_true]
    exact ⟨T_d.typeVars[i], List.getElem_mem hi, by simpa using hname⟩
  obtain ⟨j, hj⟩ := Option.isSome_iff_exists.mp hfind
  obtain ⟨hjlt, hjname, _⟩ := List.findIdx?_eq_some_iff_getElem.mp hj
  exact ⟨j, hjlt, hj, by simpa using hjname⟩

mutual
/-- Moveability transfers from a declared field type to its instantiation, provided every
type argument selected as `move` by the declaration is itself moveable.

This is the substitution counterpart of `TypeDecl.WfMoveable`, whose conclusion is stated
under `T_d.tyVarCtx`. -/
theorem Value.isMoveable_substDecl {D : DeclCtx} {Δ : TyVarCtx} {T_d : TypeDecl}
    {αs : List (Option Lifetime)} {τs : List Value}
    (hlen : τs.length = T_d.typeVars.length)
    (hargs : ∀ j (hj : j < T_d.typeVars.length),
      TyVarMove T_d.tyVarCtx (T_d.typeVars[j]).name →
      ∀ (hj' : j < τs.length), τs[j].isMoveable D Δ) :
    ∀ τ : Value, τ.isMoveable D T_d.tyVarCtx →
      (τ.substDecl T_d αs τs).isMoveable D Δ
  | .lit _, _ => by simp only [Value.substDecl, Value.isMoveable]
  | .var a, h => by
      simp only [Value.isMoveable] at h
      obtain ⟨i, hi, hname⟩ := TyVarMove.tyVarCtx_index h
      obtain ⟨j, hj, hfind, hjname⟩ := TypeDecl.findIdx?_isSome_of_mem hi hname
      have hjτ : j < τs.length := by omega
      simp only [Value.substDecl, TypeDecl.tyArg, hfind,
        List.getElem?_eq_getElem hjτ, Option.getD_some]
      exact hargs j hj (hjname ▸ h) hjτ
  | .tuple vs, h => by
      simp only [Value.substDecl, Value.isMoveable]
      exact Values.isMoveable_substDecl hlen hargs vs h
  | .mutBorrow .., _ => by simp only [Value.substDecl, Value.isMoveable]
  | .shrBorrow .., _ => by simp only [Value.substDecl, Value.isMoveable]
  | .box _, _ => by simp only [Value.substDecl, Value.isMoveable]
  -- A loan is moveable only for the empty lifetime, which substitution preserves.
  | .mutLoan α τ, h => by
      simp only [Value.isMoveable] at h
      obtain ⟨rfl, hτ⟩ := h
      simp only [Value.substDecl, Value.isMoveable, Option.bind_none]
      exact ⟨trivial, Value.isMoveable_substDecl hlen hargs τ hτ⟩
  | .shrLoan α τ, h => by
      simp only [Value.isMoveable] at h
      obtain ⟨rfl, hτ⟩ := h
      simp only [Value.substDecl, Value.isMoveable, Option.bind_none]
      exact ⟨trivial, Value.isMoveable_substDecl hlen hargs τ hτ⟩
  | .adt U βs υs, h => by
      simp only [Value.isMoveable] at h
      obtain ⟨U_d, C, hlookup, hmove, hsel⟩ := h
      simp only [Value.substDecl, Value.isMoveable]
      exact ⟨U_d, C, hlookup, hmove,
        Values.isMoveableSel_substDecl hlen hargs υs C hsel⟩
  | .cons U n βs υs ws, h => by
      simp only [Value.isMoveable] at h
      simp only [Value.substDecl, Value.isMoveable]
      exact Values.isMoveable_substDecl hlen hargs ws h
  | .bot _, _ => by simp only [Value.substDecl, Value.isMoveable]

theorem Values.isMoveable_substDecl {D : DeclCtx} {Δ : TyVarCtx} {T_d : TypeDecl}
    {αs : List (Option Lifetime)} {τs : List Value}
    (hlen : τs.length = T_d.typeVars.length)
    (hargs : ∀ j (hj : j < T_d.typeVars.length),
      TyVarMove T_d.tyVarCtx (T_d.typeVars[j]).name →
      ∀ (hj' : j < τs.length), τs[j].isMoveable D Δ) :
    ∀ vs : List Value, Values.isMoveable D T_d.tyVarCtx vs →
      Values.isMoveable D Δ (vs.map (Value.substDecl T_d αs τs))
  | [], _ => trivial
  | v :: vs, h =>
      ⟨Value.isMoveable_substDecl hlen hargs v h.1,
        Values.isMoveable_substDecl hlen hargs vs h.2⟩

theorem Values.isMoveableSel_substDecl {D : DeclCtx} {Δ : TyVarCtx} {T_d : TypeDecl}
    {αs : List (Option Lifetime)} {τs : List Value}
    (hlen : τs.length = T_d.typeVars.length)
    (hargs : ∀ j (hj : j < T_d.typeVars.length),
      TyVarMove T_d.tyVarCtx (T_d.typeVars[j]).name →
      ∀ (hj' : j < τs.length), τs[j].isMoveable D Δ) :
    ∀ (vs : List Value) (C : List Bool),
      Values.isMoveableSel D T_d.tyVarCtx vs C →
      Values.isMoveableSel D Δ (vs.map (Value.substDecl T_d αs τs)) C
  | [], _, _ => trivial
  | _ :: _, [], _ => trivial
  | v :: vs, _ :: bs, h =>
      ⟨fun hb => Value.isMoveable_substDecl hlen hargs v (h.1 hb),
        Values.isMoveableSel_substDecl hlen hargs vs bs h.2⟩
end

end BorrowCheck.BC
