/-
  BorrowCheck.BC.Proofs.EndableSubst — instantiated declared types.

  Forget constraints select the arguments required by non-pending ADT
  endability, and instantiating a declared type keeps its lifetimes valid.
-/
module

public import BorrowCheck.BC.Proofs.Reorganization
public import BorrowCheck.BC.Proofs.Substitution
public import BorrowCheck.BC.Proofs.CompatClosed

@[expose] public section

namespace BorrowCheck.BC

/-- The Forget-selected endability premise of `Endable-Adt`, read at a named
    type variable. -/
theorem Value.Endable.tyArg {D : DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx}
    {T_d : TypeDecl} {τs : List Value}
    (hnd : (T_d.typeVars.map TyVarBinder.name).Nodup)
    (hlenτ : T_d.typeVars.length = τs.length)
    (h : ∀ j (hj : j < τs.length), T_d.forgetClause j = true → Value.Endable D Δ Γ τs[j])
    {a : String} (ha : TyVarForget T_d.tyVarCtx a) :
    Value.Endable D Δ Γ ((T_d.tyArg τs a).getD (.var a)) := by
  simp only [TyVarForget, TypeDecl.tyVarCtx, Set.mem_ofPred_eq] at ha
  obtain ⟨i, hi, hvar, heq⟩ := ha
  simp only [TyVarConstraint.mk.injEq, and_true] at heq
  subst a
  rw [TypeDecl.tyArg_getElem hnd hi,
    List.getElem?_eq_getElem (by omega), Option.getD_some]
  exact h i (by omega) hvar

/-! ### Shifting bound lifetimes -/

/-- The arities `A'` are `A` with one binder inserted at depth `c`. -/
def ShiftArities (c : Nat) (A A' : List Nat) : Prop :=
  ∀ d, A[d]? = A'[if c ≤ d then d + 1 else d]?

theorem ShiftArities.cons {c n : Nat} {A A' : List Nat}
    (hA : ShiftArities c A A') : ShiftArities (c + 1) (n :: A) (n :: A') := by
  intro d
  match d with
  | 0 => simp
  | d + 1 =>
      have hd := hA d
      by_cases hc : c ≤ d
      · simp only [hc, if_true] at hd
        simp only [Nat.add_le_add_iff_right, hc, if_true, List.getElem?_cons_succ, hd]
      · simp only [hc, if_false] at hd
        simp only [Nat.add_le_add_iff_right, hc, if_false, List.getElem?_cons_succ, hd]

theorem ShiftArities.zero (m : Nat) (A : List Nat) :
    ShiftArities 0 A (m :: A) := by
  intro d
  simp

theorem ShiftArities.nil (c : Nat) : ShiftArities c [] [] := by
  intro d
  simp


/-! ### Validity of instantiated declared types -/

/-- An instantiated optional free lifetime is valid when the arguments are. -/
theorem TypeDecl.liveOpt_bind_lftArg {Γ : LftCtx} {T_d : TypeDecl}
    {αs : List (Option Lifetime)} (hαs : ∀ α ∈ αs, LftLiveOpt Γ α) (x : Option Lifetime) :
    LftLiveOpt Γ (x.bind (T_d.lftArg αs)) := by
  rcases x with _ | a
  · exact LftLiveOpt_none
  · rcases TypeDecl.lftArg_eq_none_or_mem (T_d := T_d) (αs := αs) (α := a) with h | h
    · simp only [Option.bind_some, h]
      exact LftLiveOpt_none
    · exact hαs _ h

/-- **Instantiation keeps lifetimes valid.** The lifetimes of an instantiated type come
    from the lifetime arguments and the type arguments, valid in `Γ`. -/
theorem Value.substDecl_allValid {Γ : LftCtx} {T_d : TypeDecl} (f : Value)
    {αs : List (Option Lifetime)} {τs : List Value} (hαs : ∀ α ∈ αs, LftLiveOpt Γ α)
    (hτs : Values.AllValidLifetimes Γ τs) :
    (f.substDecl T_d (αs.map LftVar.ofOpt) τs).AllValidLifetimes Γ := by
  rw [Value.allValidLifetimes_iff_lifetimes]
  intro b hb
  rcases Value.mem_substDecl_lifetimes f hb with h | ⟨v, hv, hbv⟩
  · obtain ⟨a, ha, he⟩ := List.mem_map.mp h
    rcases a with _ | a
    · cases he
    · simp only [LftVar.ofOpt, Option.map_some, Option.some.injEq, LftVar.free.injEq] at he
      subst he
      exact LftLiveOpt_some.mp (hαs _ ha)
  · exact Value.lifetimes_allLive (hτs v hv) b hbv

/-- The fields of a well-formed declaration are locally closed. -/
theorem TypeDecl.ctor_fields_LC {D : DeclCtx} (hD : D.WellFormed)
    {T : String} {T_d : TypeDecl} (hd : D.HasTypeDecl T T_d) (n : Nat)
    {f : Value} (hf : f ∈ (T_d.ctor n).types) : f.ClosedIn [] := by
  have hctor : T_d.ctor n ∈ T_d.constructors := by
    simp only [TypeDecl.ctor] at hf ⊢
    cases hn : T_d.constructors[n]? with
    | none => rw [hn] at hf; simp at hf
    | some Ctor => simpa using List.mem_of_getElem? hn
  obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hf
  exact ((hD.typeDecl hd).2.1.types hctor i hi).closed

/-- A locally closed declared type has valid lifetimes in the context whose live
    lifetimes are its own. -/
theorem Value.allValid_own (f : Value) :
    f.AllValidLifetimes
      { live := f.lifetimes, frozen := ∅, constraints := ∅,
        frozenLive := by simp, liveValid := by simp } :=
  Value.allLive_of_lifetimes f (fun _ ha => ha)

/-- **Every instantiated field type of a live folded ADT is live.**

    A declared field type mentions only the declaration's own binders, so after
    substitution it can only mention lifetimes coming from the ADT's lifetime
    arguments or from its type arguments -- all of which are live. -/
theorem TypeDecl.fieldTypes_allLive {Γ : LftCtx} {T_d : TypeDecl}
    {αs : List (Option Lifetime)} {τs : List Value}
    (hαs : ∀ α ∈ αs, LftLiveOpt Γ α) (hτs : Values.AllValidLifetimes Γ τs)
    (n : Nat) {τ : Value} (hτ : τ ∈ T_d.fieldTypes n αs τs) :
    Value.AllValidLifetimes Γ τ := by
  rw [TypeDecl.fieldTypes_eq_substDecl] at hτ
  obtain ⟨f, -, rfl⟩ := List.mem_map.mp hτ
  exact Value.substDecl_allValid f hαs hτs

end BorrowCheck.BC

end
