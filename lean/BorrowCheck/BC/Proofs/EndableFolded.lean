module

public import BorrowCheck.BC.Proofs.BotRegion
public import BorrowCheck.BC.Proofs.ForgetDescend
public import BorrowCheck.BC.Proofs.EndableSubst
public import BorrowCheck.BC.Proofs.EndableInv
public import BorrowCheck.BC.Proofs.Tactics.Lemmas

/-!
# `endable` reaches the dead borrows of folded field headers (proof lemma)

`reports/bc3-inv-crate-ph.md` §2, §2.1 item 1. The folded twin of LLBCα's
`Value.endable_deadMutBorrow`: a BC type `T<α⃗, τ⃗>` that is endable in `Γ` gives, for every
mutable-borrow type `&β mut (P | C)` read along a structural path (`Value.StructAt`) of one of
its instantiated field types, with `β` dead in `Γ`, the give-back obligation `Γ ⊢ C ≤ P`:
* if a direct lifetime argument is dead (Endable-Adt-Pending), the whole type is forgettable, so
  is every instantiated field type (`ForgetHead`), and the kill-step of Forgettable-MutableBorrow
  is read at the borrow (`Forgettable.forgetAt_kill`);
* otherwise (Endable-Adt), the borrow lies either inside a type argument, whose type variable is
  reached by a structural path of a declared field, hence marked `Forget` by the well-formed
  forgettability conditions (Forgettable-Var), so that the argument is endable and Endable's
  mutable-borrow clause is read along the rest of the path (`Value.Endable.structAt_dead`); or it
  is a mutable borrow of the declared field type itself, single-state (`P = C`) unless the
  declaration writes a two-state borrow there (`TypeDecl.TwoStateAt`, left to the caller).

No BC rule is changed.
-/

@[expose] public section

namespace BorrowCheck.BC

/-- A structural path with no step reads its source. -/
theorem Value.StructAt.nil_inv {τ m : Value} (h : Value.StructAt τ [] m) : m = τ := by
  generalize hR : ([] : PathElems) = R at h
  cases h with
  | nil => rfl
  | box _ => cases hR
  | tuple _ _ => cases hR
  | cons _ _ => cases hR
  | mutBorrow _ => cases hR

/-- **Endable reaches a dead mutable borrow along a structural path**: Endable-Box, -Tuple,
    -Cons and the unconditional recursion of Endable-MutableBorrow into the current type carry
    endability down the path, and Endable-MutableBorrow's dead clause gives `C ≤ P`. -/
theorem Value.Endable.structAt_dead {D : DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx} :
    ∀ {τ R m}, Value.StructAt τ R m → ∀ {β : Option Lifetime} {P C : Value},
      m = .mutBorrow (LftVar.ofOpt β) P C → τ.Endable D Δ Γ → LftDead Γ β →
      Subtype D Δ Γ ∅ C P := by
  intro τ R m h
  induction h with
  | nil =>
      intro β P C hm hend hβ
      subst hm
      exact (Value.Endable_mutBorrow.mp hend).1 hβ
  | box _ ih =>
      intro β P C hm hend hβ
      exact ih hm (Value.Endable_box.mp hend) hβ
  | tuple hget _ ih =>
      intro β P C hm hend hβ
      exact ih hm (Value.Endable_tuple.mp hend _ (List.mem_of_getElem? hget)) hβ
  | cons hget _ ih =>
      intro β P C hm hend hβ
      exact ih hm (Value.Endable_cons.mp hend _ (List.mem_of_getElem? hget)) hβ
  | mutBorrow _ ih =>
      intro β P C hm hend hβ
      cases hend with
      | mutBorrow heq _ hc =>
          injection heq with _ _ h3
          subst h3
          exact ih hm hc hβ
      | _ => cases ‹_ = _›

/-- **A structural path of an instantiated declared type** either enters a type argument (the
    declared type reads a type variable `a` along a prefix, the rest of the path is read in the
    argument of `a`), or reads the instantiation of a node of the declared type that is no type
    variable. -/
theorem Value.StructAt.substDecl_inv {T_d : TypeDecl} {L : List (Option LftVar)}
    {τs : List Value} {m : Value} :
    ∀ {R : PathElems} {f : Value}, Value.StructAt (f.substDecl T_d L τs) R m →
      (∃ R₁ R₂ a, R = R₁ ++ R₂ ∧ Value.StructAt f R₁ (.var a) ∧
        Value.StructAt ((T_d.tyArg τs a).getD (.var a)) R₂ m) ∨
      (∃ m_d, Value.StructAt f R m_d ∧ (∀ a, m_d ≠ .var a) ∧ m = m_d.substDecl T_d L τs) := by
  intro R
  induction R with
  | nil =>
      intro f h
      obtain rfl := h.nil_inv
      by_cases hv : ∃ a, f = .var a
      · obtain ⟨a, rfl⟩ := hv
        exact .inl ⟨[], [], a, rfl, .nil, by simp only [Value.substDecl]; exact .nil⟩
      · exact .inr ⟨f, .nil, fun a ha => hv ⟨a, ha⟩, rfl⟩
  | cons e R ih =>
      intro f h
      cases f with
      | var a =>
          simp only [Value.substDecl] at h
          exact .inl ⟨[], e :: R, a, rfl, .nil, h⟩
      | box g =>
          simp only [Value.substDecl] at h
          cases h with
          | box h' =>
              rcases ih h' with ⟨R₁, R₂, a, rfl, h₁, h₂⟩ | ⟨m_d, h₁, hv, hm⟩
              · exact .inl ⟨.deref :: R₁, R₂, a, rfl, .box h₁, h₂⟩
              · exact .inr ⟨m_d, .box h₁, hv, hm⟩
      | tuple gs =>
          simp only [Value.substDecl] at h
          cases h with
          | @tuple _ i τ _ _ hget h' =>
              rw [List.getElem?_map] at hget
              obtain ⟨g, hg, rfl⟩ := Option.map_eq_some_iff.mp hget
              rcases ih h' with ⟨R₁, R₂, a, rfl, h₁, h₂⟩ | ⟨m_d, h₁, hv, hm⟩
              · exact .inl ⟨.field i :: R₁, R₂, a, rfl, .tuple hg h₁, h₂⟩
              · exact .inr ⟨m_d, .tuple hg h₁, hv, hm⟩
      | cons U n υs ws =>
          simp only [Value.substDecl] at h
          cases h with
          | @cons _ _ _ _ k υ _ _ hget h' =>
              rw [List.getElem?_map] at hget
              obtain ⟨g, hg, rfl⟩ := Option.map_eq_some_iff.mp hget
              rcases ih h' with ⟨R₁, R₂, a, rfl, h₁, h₂⟩ | ⟨m_d, h₁, hv, hm⟩
              · exact .inl ⟨.field k :: R₁, R₂, a, rfl, .cons hg h₁, h₂⟩
              · exact .inr ⟨m_d, .cons hg h₁, hv, hm⟩
      | mutBorrow α p c =>
          simp only [Value.substDecl] at h
          cases h with
          | mutBorrow h' =>
              rcases ih h' with ⟨R₁, R₂, a, rfl, h₁, h₂⟩ | ⟨m_d, h₁, hv, hm⟩
              · exact .inl ⟨.deref :: R₁, R₂, a, rfl, .mutBorrow h₁, h₂⟩
              · exact .inr ⟨m_d, .mutBorrow h₁, hv, hm⟩
      | lit _ => simp only [Value.substDecl] at h; cases h
      | shrBorrow _ _ => simp only [Value.substDecl] at h; cases h
      | mutLoan _ _ => simp only [Value.substDecl] at h; cases h
      | shrLoan _ _ => simp only [Value.substDecl] at h; cases h
      | resBorrow _ _ _ _ => simp only [Value.substDecl] at h; cases h
      | resLoan _ _ _ _ _ => simp only [Value.substDecl] at h; cases h
      | adt _ _ _ => simp only [Value.substDecl] at h; cases h
      | bot _ => simp only [Value.substDecl] at h; cases h
      | fnPtr _ _ _ _ => simp only [Value.substDecl] at h; cases h
      | symbolic _ _ => simp only [Value.substDecl] at h; cases h
      | ifThenElse _ _ _ => simp only [Value.substDecl] at h; cases h

/-- The declared field `k` of the constructor `n` of `T_d` reads, along the structural path `R`,
    a two-state mutable borrow `&β mut (p | c)` with `p ≠ c`. The only case of the folded twin
    (`Value.Endable.adt_fieldHeader`) that is not derived from `endable`. -/
def TypeDecl.TwoStateAt (T_d : TypeDecl) (n k : Nat) (R : PathElems) : Prop :=
  ∃ f β p c, (T_d.ctor n).types[k]? = some f ∧ Value.StructAt f R (.mutBorrow β p c) ∧ p ≠ c

/-- A structural path reads a type whose lifetimes are lifetimes of its source. -/
theorem Value.StructAt.lifetimes_subset : ∀ {τ R m}, Value.StructAt τ R m →
    m.lifetimes ⊆ τ.lifetimes := by
  intro τ R m h
  induction h with
  | nil => exact Finset.Subset.refl _
  | box _ ih => simpa only [Value.lifetimes] using ih
  | @tuple τs i τ u P hget _ ih =>
      refine ih.trans fun x hx => ?_
      simp only [Value.lifetimes]
      exact (mem_foldl_union _ _ _ _).mpr (.inr ⟨τ, List.mem_of_getElem? hget, hx⟩)
  | @cons T n τs υs k υ u P hget _ ih =>
      refine ih.trans fun x hx => ?_
      simp only [Value.lifetimes]
      exact (mem_foldl_union _ _ _ _).mpr (.inr ⟨υ, List.mem_of_getElem? hget, hx⟩)
  | mutBorrow _ ih =>
      refine ih.trans fun x hx => ?_
      simp only [Value.lifetimes, Finset.mem_union]
      exact .inr hx

/-- **The folded twin of `Value.endable_deadMutBorrow`** (`reports/bc3-inv-crate-ph.md` §2.1
    item 1): in an endable ADT type, a mutable-borrow type `&β mut (P | C)` with `β` dead, read
    along a structural path of one of its instantiated field types (any constructor, any
    instantiation of its existential lifetimes), is single-state (`C = P`); or lies in a type
    argument `τs[j]` and has `C ≤ P`; or is a two-state borrow of the declaration itself
    (`TypeDecl.TwoStateAt`). See the module docstring. -/
theorem Value.Endable.adt_fieldHeader {D : DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx}
    (hD : D.WellFormed) {T : String} {T_d : TypeDecl} {αs : List (Option Lifetime)}
    {τs : List Value} {n : Nat} {γs : List (Option Lifetime)} {k : Nat} {τf : Value}
    {R : PathElems} {β : Option Lifetime} {P C : Value}
    (hwf : (Value.adt T (αs.map LftVar.ofOpt) τs).WellFormed D Δ)
    (hend : (Value.adt T (αs.map LftVar.ofOpt) τs).Endable D Δ Γ)
    (hd : D.HasTypeDecl T T_d)
    (hτf : (T_d.fieldTypes n αs τs γs)[k]? = some τf)
    (hS : Value.StructAt τf R (.mutBorrow (LftVar.ofOpt β) P C)) (hβ : LftDead Γ β) :
    C = P ∨
      (Subtype D Δ Γ ∅ C P ∧ ∃ j, ∃ hj : j < τs.length,
        C.lifetimes ⊆ τs[j].lifetimes ∧ P.lifetimes ⊆ τs[j].lifetimes) ∨
      T_d.TwoStateAt n k R := by
  obtain ⟨T_d', hd', hcase⟩ := Value.Endable_adt.mp hend
  obtain rfl := hd.unique hd'
  obtain ⟨⟨T_d'', hd'', -, hlenτ⟩, -, -⟩ := Value.WellFormed.adt_iff.mp hwf
  obtain rfl := hd.unique hd''
  have hk : k < (T_d.fieldTypes n αs τs γs).length := (List.getElem?_eq_some_iff.mp hτf).1
  have hτfeq : (T_d.fieldTypes n αs τs γs)[k] = τf := (List.getElem?_eq_some_iff.mp hτf).2
  have hcons := (hD.typeDecl hd).1
  have hτf' := hτf
  simp only [TypeDecl.fieldTypes, List.getElem?_map] at hτf'
  obtain ⟨f, hf, hfτ⟩ := Option.map_eq_some_iff.mp hτf'
  have hn : n < T_d.constructors.length := by
    by_contra hn
    simp [TypeDecl.ctor, List.getElem?_eq_none (show T_d.constructors.length ≤ n by omega),
      Constructor.types] at hf
  have hctor : T_d.ctor n ∈ T_d.constructors := by
    simp only [TypeDecl.ctor, List.getElem?_eq_getElem hn, Option.getD_some]
    exact List.getElem_mem hn
  have hfmem : f ∈ (T_d.ctor n).types := List.mem_of_getElem? hf
  have hfw : f.WellFormed D T_d.tyVarCtx := by
    obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hfmem
    exact (hD.wellFormedCtors hd).types hctor i hi
  rw [← hfτ] at hS
  rcases Value.StructAt.substDecl_inv hS with ⟨R₁, R₂, a, rfl, hfa, hta⟩ | ⟨m_d, hfm, hv, hm⟩
  · have hdecl : Forgettable D T_d.tyVarCtx (T_d.ctorLftCtx n hcons) ∅ false f :=
      (hD.typeDecl hd).forgettable hn hfmem
    obtain ⟨Α', ins, hva⟩ := Forgettable.descend hD hfa.forgetAt hfw hdecl
    have hha := hva.forgetHead hD (hfa.wellFormed hfw)
    simp only [ForgetHead] at hha
    have hha' := hha
    simp only [TyVarForget, TypeDecl.tyVarCtx, Set.mem_ofPred_eq] at hha'
    obtain ⟨j, hj, hvj, heq⟩ := hha'
    simp only [TyVarConstraint.mk.injEq, and_true] at heq
    have hjτ : j < τs.length := by omega
    have harg : (T_d.tyArg τs a).getD (.var a) = τs[j] := by
      subst heq
      rw [TypeDecl.tyArg_getElem hcons.typeVars_nodup hj, List.getElem?_eq_getElem hjτ,
        Option.getD_some]
    have hta' : Value.StructAt τs[j] R₂ (.mutBorrow (LftVar.ofOpt β) P C) := by
      rw [← harg]
      exact hta
    have hlts := hta'.lifetimes_subset
    have hsubs : C.lifetimes ⊆ τs[j].lifetimes ∧ P.lifetimes ⊆ τs[j].lifetimes := by
      refine ⟨fun x hx => hlts ?_, fun x hx => hlts ?_⟩
      · simp only [Value.lifetimes, Finset.mem_union]
        exact .inr hx
      · simp only [Value.lifetimes, Finset.mem_union]
        exact .inl (.inr hx)
    refine .inr (.inl ⟨?_, j, hjτ, hsubs⟩)
    by_cases hp : AdtLftPending Γ αs
    · rw [if_pos hp] at hcase
      have hh := hcase.forgetHead hD hwf
      simp only [ForgetHead, List.map_map, Function.comp_def, LftVar.toFree?_ofOpt,
        List.map_id'] at hh
      have hfg : Forgettable D Δ Γ ∅ false τf :=
        hh T_d hd n γs τf (List.mem_of_getElem? hτf)
      have hwτ : τf.WellFormed D Δ := hτfeq ▸ TypeDecl.fieldTypes_wellFormed hD hd hwf k hk
      rw [← hfτ] at hfg hwτ
      have hkill := Forgettable.forgetAt_kill hD hS.forgetAt rfl hwτ hfg
      rw [LftVar.toFree?_ofOpt, LftCtx.kill_eq_of_dead hβ] at hkill
      exact hkill
    · rw [if_neg hp] at hcase
      have hea := Value.Endable.tyArg hcons.typeVars_nodup hlenτ hcase hha
      exact Value.Endable.structAt_dead hta rfl hea hβ
  · cases m_d with
    | mutBorrow β_d p c =>
        simp only [Value.substDecl, Value.mutBorrow.injEq] at hm
        obtain ⟨-, rfl, rfl⟩ := hm
        by_cases hpc : p = c
        · subst hpc
          exact .inl rfl
        · exact .inr (.inr ⟨f, β_d, p, c, hf, hfm, hpc⟩)
    | var a => exact absurd rfl (hv a)
    | _ => simp only [Value.substDecl, reduceCtorEq] at hm
