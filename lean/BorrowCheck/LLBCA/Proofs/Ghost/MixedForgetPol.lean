/-
  BorrowCheck.LLBCA.Proofs.Ghost.MixedForgetPol — the mixed forgettability of the instantiated
  fields of an ADT at every polarity (`doc/Proofs/llbca.typ`, (P-fields-forget), RC-16, RC-17).

  * `GuardedTyVar.of_substDecl`: a variable guarded in an instantiated declared type is guarded
    in the instantiating ADT (the guarded positions of a nested declaration propagate through
    `GuardedTyVar-Adt-Guarded`).
  * `TypeDecl.declTy_forgettable`: BC's instantiation of the declaration-level forgettability of
    any declared type of `T_d` (not only a field), at a use site satisfying `Forgettable-Adt`.
  * `TypeDecl.fieldTypes_forgettableMixedPol`: the instantiated fields of an ADT whose
    `ForgettableMixed-Adt` premises hold at `ε` are forgettable at `ε`. The declaration's
    forgettability is instantiated node by node: the structural nodes at `ε`, a forget-marked
    parameter by its argument at `ε`, and a declared borrow (whose give-back is an arbitrary
    derivation of the declaration) or a guarded nested ADT argument, which only mention guarded
    parameters (RC-17), by BC's own instantiation in `Γ` at the arguments mixed with a forgettable
    filler (`forgetMix`) and (P-mono).
-/
module

public import BorrowCheck.LLBCA.Proofs.Ghost.MixedForget
public import BorrowCheck.LLBCA.Proofs.Ghost.MixedAdtFieldsPm
public import BorrowCheck.LLBCA.Proofs.Ghost.MixedMonoPos

@[expose] public section

namespace BorrowCheck.LLBCA

/-! ### Guarded variables of shifted and instantiated types -/

/-- Shifting the bound lifetimes of a type does not change its guarded variables. -/
theorem GuardedTyVar.of_shiftLft {D : BC.DeclCtx} {b : Bool} {v : BC.Value} {a : String}
    (h : GuardedTyVar D b v a) : ∀ {c : Nat} {τ : BC.Value}, τ.shiftLft c = v →
      GuardedTyVar D b τ a := by
  induction h with
  | var hb he =>
      intro c τ hτ; subst he
      cases τ with
      | var x => simp only [BC.Value.shiftLft, BC.Value.var.injEq] at hτ; exact .var hb (by rw [hτ])
      | _ => simp [BC.Value.shiftLft] at hτ
  | box he _ ih =>
      intro c τ hτ; subst he
      cases τ with
      | box τ₀ =>
          simp only [BC.Value.shiftLft, BC.Value.box.injEq] at hτ
          exact .box rfl (ih hτ)
      | _ => simp [BC.Value.shiftLft] at hτ
  | tuple he hi _ ih =>
      intro c τ hτ; subst he
      cases τ with
      | tuple vs =>
          simp only [BC.Value.shiftLft, BC.Value.tuple.injEq] at hτ
          subst hτ
          simp only [List.length_map] at hi
          exact .tuple rfl hi (ih (List.getElem_map ..).symm)
      | _ => simp [BC.Value.shiftLft] at hτ
  | mutBorrowPromise he hne _ ih =>
      intro c τ hτ; subst he
      cases τ with
      | mutBorrow κ p q =>
          simp only [BC.Value.shiftLft, BC.Value.mutBorrow.injEq] at hτ
          exact .mutBorrowPromise rfl (by rintro rfl; exact hne (hτ.2.1.symm.trans hτ.2.2))
            (ih hτ.2.1)
      | _ => simp [BC.Value.shiftLft] at hτ
  | mutBorrowCurrent he hne _ ih =>
      intro c τ hτ; subst he
      cases τ with
      | mutBorrow κ p q =>
          simp only [BC.Value.shiftLft, BC.Value.mutBorrow.injEq] at hτ
          exact .mutBorrowCurrent rfl (by rintro rfl; exact hne (hτ.2.1.symm.trans hτ.2.2))
            (ih hτ.2.2)
      | _ => simp [BC.Value.shiftLft] at hτ
  | mutBorrowRefl he _ ih =>
      intro c τ hτ; subst he
      cases τ with
      | mutBorrow κ p q =>
          simp only [BC.Value.shiftLft, BC.Value.mutBorrow.injEq] at hτ
          exact (ih hτ.2.2).mutBorrow_of_current
      | _ => simp [BC.Value.shiftLft] at hτ
  | shrBorrow he _ ih =>
      intro c τ hτ; subst he
      cases τ with
      | shrBorrow κ p =>
          simp only [BC.Value.shiftLft, BC.Value.shrBorrow.injEq] at hτ
          exact .shrBorrow rfl (ih hτ.2)
      | _ => simp [BC.Value.shiftLft] at hτ
  | mutLoan he _ ih =>
      intro c τ hτ; subst he
      cases τ with
      | mutLoan κ p =>
          simp only [BC.Value.shiftLft, BC.Value.mutLoan.injEq] at hτ
          exact .mutLoan rfl (ih hτ.2)
      | _ => simp [BC.Value.shiftLft] at hτ
  | shrLoan he _ ih =>
      intro c τ hτ; subst he
      cases τ with
      | shrLoan κ p =>
          simp only [BC.Value.shiftLft, BC.Value.shrLoan.injEq] at hτ
          exact .shrLoan rfl (ih hτ.2)
      | _ => simp [BC.Value.shiftLft] at hτ
  | resBorrowPromise he hne _ ih =>
      intro c τ hτ; subst he
      cases τ with
      | resBorrow κ p κ' f =>
          simp only [BC.Value.shiftLft, BC.Value.resBorrow.injEq] at hτ
          exact .resBorrowPromise rfl (by rintro rfl; exact hne (hτ.2.1.symm.trans hτ.2.2.2))
            (ih hτ.2.1)
      | _ => simp [BC.Value.shiftLft] at hτ
  | resBorrowFuture he hne _ ih =>
      intro c τ hτ; subst he
      cases τ with
      | resBorrow κ p κ' f =>
          simp only [BC.Value.shiftLft, BC.Value.resBorrow.injEq] at hτ
          exact .resBorrowFuture rfl (by rintro rfl; exact hne (hτ.2.1.symm.trans hτ.2.2.2))
            (ih hτ.2.2.2)
      | _ => simp [BC.Value.shiftLft] at hτ
  | resBorrowRefl he _ ih =>
      intro c τ hτ; subst he
      cases τ with
      | resBorrow κ p κ' f =>
          simp only [BC.Value.shiftLft, BC.Value.resBorrow.injEq] at hτ
          exact (ih hτ.2.2.2).resBorrow_of_future
      | _ => simp [BC.Value.shiftLft] at hτ
  | resLoanPromise he hne _ ih =>
      intro c τ hτ; subst he
      cases τ with
      | resLoan κ p q κ' f =>
          simp only [BC.Value.shiftLft, BC.Value.resLoan.injEq] at hτ
          exact .resLoanPromise rfl (by rintro rfl; exact hne (hτ.2.1.symm.trans hτ.2.2.1))
            (ih hτ.2.1)
      | _ => simp [BC.Value.shiftLft] at hτ
  | resLoanCurrent he hne _ ih =>
      intro c τ hτ; subst he
      cases τ with
      | resLoan κ p q κ' f =>
          simp only [BC.Value.shiftLft, BC.Value.resLoan.injEq] at hτ
          exact .resLoanCurrent rfl (by rintro rfl; exact hne (hτ.2.1.symm.trans hτ.2.2.1))
            (ih hτ.2.2.1)
      | _ => simp [BC.Value.shiftLft] at hτ
  | resLoanRefl he _ ih =>
      intro c τ hτ; subst he
      cases τ with
      | resLoan κ p q κ' f =>
          simp only [BC.Value.shiftLft, BC.Value.resLoan.injEq] at hτ
          exact (ih hτ.2.2.1).resLoan_of_current
      | _ => simp [BC.Value.shiftLft] at hτ
  | resLoanFuture he _ ih =>
      intro c τ hτ; subst he
      cases τ with
      | resLoan κ p q κ' f =>
          simp only [BC.Value.shiftLft, BC.Value.resLoan.injEq] at hτ
          exact .resLoanFuture rfl (ih hτ.2.2.2.2)
      | _ => simp [BC.Value.shiftLft] at hτ
  | adtArg he hj _ ih =>
      intro c τ hτ; subst he
      cases τ with
      | adt U κs vs =>
          simp only [BC.Value.shiftLft, BC.Value.adt.injEq] at hτ
          obtain ⟨rfl, -, rfl⟩ := hτ
          simp only [List.length_map] at hj
          exact .adtArg rfl hj (ih (List.getElem_map ..).symm)
      | _ => simp [BC.Value.shiftLft] at hτ
  | adtGuarded he hj hd hC hφ hj' hg _ _ ih =>
      intro c τ hτ; subst he
      cases τ with
      | adt U κs vs =>
          simp only [BC.Value.shiftLft, BC.Value.adt.injEq] at hτ
          obtain ⟨rfl, -, rfl⟩ := hτ
          simp only [List.length_map] at hj
          exact .adtGuarded rfl hj hd hC hφ hj' hg (ih (List.getElem_map ..).symm)
      | _ => simp [BC.Value.shiftLft] at hτ
  | consArg he hj _ ih =>
      intro c τ hτ; subst he
      cases τ with
      | cons U n vs ws =>
          simp only [BC.Value.shiftLft, BC.Value.cons.injEq] at hτ
          obtain ⟨rfl, rfl, rfl, rfl⟩ := hτ
          simp only [List.length_map] at hj
          exact .consArg rfl hj (ih (List.getElem_map ..).symm)
      | _ => simp [BC.Value.shiftLft] at hτ
  | cons he hk _ ih =>
      intro c τ hτ; subst he
      cases τ with
      | cons U n vs ws =>
          simp only [BC.Value.shiftLft, BC.Value.cons.injEq] at hτ
          obtain ⟨rfl, rfl, rfl, rfl⟩ := hτ
          simp only [List.length_map] at hk
          exact .cons rfl hk (ih (List.getElem_map ..).symm)
      | _ => simp [BC.Value.shiftLft] at hτ
  | bot he _ ih =>
      intro c τ hτ; subst he
      cases τ with
      | bot p =>
          simp only [BC.Value.shiftLft, BC.Value.bot.injEq] at hτ
          exact .bot rfl (ih hτ)
      | _ => simp [BC.Value.shiftLft] at hτ
  | ifThenElseThen he _ ih =>
      intro c τ hτ; subst he
      cases τ with
      | ifThenElse s p q =>
          simp only [BC.Value.shiftLft, BC.Value.ifThenElse.injEq] at hτ
          exact .ifThenElseThen rfl (ih hτ.2.1)
      | _ => simp [BC.Value.shiftLft] at hτ
  | ifThenElseElse he _ ih =>
      intro c τ hτ; subst he
      cases τ with
      | ifThenElse s p q =>
          simp only [BC.Value.shiftLft, BC.Value.ifThenElse.injEq] at hτ
          exact .ifThenElseElse rfl (ih hτ.2.2)
      | _ => simp [BC.Value.shiftLft] at hτ
  | fnPtrParam he hk _ ih =>
      intro c τ hτ; subst he
      cases τ with
      | fnPtr n C vs o =>
          simp only [BC.Value.shiftLft, BC.Value.fnPtr.injEq] at hτ
          obtain ⟨rfl, -, rfl, rfl⟩ := hτ
          simp only [List.length_map] at hk
          exact .fnPtrParam rfl hk (ih (List.getElem_map ..).symm)
      | _ => simp [BC.Value.shiftLft] at hτ
  | fnPtrOut he _ ih =>
      intro c τ hτ; subst he
      cases τ with
      | fnPtr n C vs o =>
          simp only [BC.Value.shiftLft, BC.Value.fnPtr.injEq] at hτ
          exact .fnPtrOut rfl (ih hτ.2.2.2)
      | _ => simp [BC.Value.shiftLft] at hτ

private theorem mem_foldl_typeVars {a : String} {τs : List BC.Value} {acc : Finset String} :
    a ∈ τs.foldl (fun acc τ => acc ∪ τ.typeVars) acc ↔
      a ∈ acc ∨ ∃ τ ∈ τs, a ∈ τ.typeVars := by
  induction τs generalizing acc with
  | nil => simp
  | cons τ τs ih =>
      simp only [List.foldl_cons, ih, Finset.mem_union, List.mem_cons]
      constructor
      · rintro ((h | h) | ⟨v, hv, ha⟩)
        · exact Or.inl h
        · exact Or.inr ⟨τ, Or.inl rfl, h⟩
        · exact Or.inr ⟨v, Or.inr hv, ha⟩
      · rintro (h | ⟨v, hv | hv, ha⟩)
        · exact Or.inl (Or.inl h)
        · subst hv; exact Or.inl (Or.inr ha)
        · exact Or.inr ⟨v, hv, ha⟩

private theorem typeVars_sub_getElem {S : Finset String} {τs : List BC.Value} {acc : Finset String}
    (h : τs.foldl (fun acc τ => acc ∪ τ.typeVars) acc ⊆ S) {i : Nat} (hi : i < τs.length) :
    τs[i].typeVars ⊆ S :=
  fun _ ha => h (mem_foldl_typeVars.mpr (Or.inr ⟨τs[i], List.getElem_mem hi, ha⟩))

/-- The conclusion of `GuardedTyVar.of_substDecl`: the variable comes from the `j`-th argument,
    at an unguarded position (`b = false`, the argument guards it itself) or at a guarded one. -/
def GuardedFromArg (D : BC.DeclCtx) (U_d : BC.TypeDecl) (σs : List BC.Value)
    (hσ : U_d.typeVars.length ≤ σs.length) (b : Bool) (ψ : BC.Value) (a : String) : Prop :=
  ∃ j, ∃ hj : j < U_d.typeVars.length,
    (b = false ∧ GuardedTyVar D false (σs[j]'(Nat.lt_of_lt_of_le hj hσ)) a) ∨
    (GuardedTyVar D true (σs[j]'(Nat.lt_of_lt_of_le hj hσ)) a ∧
      GuardedTyVar D b ψ (U_d.typeVars[j]).name)

private theorem guardedFromArg_var {D : BC.DeclCtx} {U_d : BC.TypeDecl}
    (hnd : (U_d.typeVars.map BC.TyVarBinder.name).Nodup) {Y : String}
    {κs : List (Option BC.LftVar)} {σs : List BC.Value}
    (hY : (BC.Value.var Y).typeVars ⊆ U_d.boundTypeVars) (hσ : U_d.typeVars.length ≤ σs.length)
    {b : Bool} {v : BC.Value} {a : String} (he : (BC.Value.var Y).substDecl U_d κs σs = v)
    (h : GuardedTyVar D b v a) : GuardedFromArg D U_d σs hσ b (.var Y) a := by
  have hYm : Y ∈ U_d.boundTypeVars := hY (by simp [BC.Value.typeVars])
  simp only [BC.TypeDecl.boundTypeVars, List.mem_toFinset, List.mem_map] at hYm
  obtain ⟨y, hy, rfl⟩ := hYm
  obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hy
  have hj' : j < σs.length := Nat.lt_of_lt_of_le hj hσ
  simp only [BC.Value.substDecl, BC.TypeDecl.tyArg_getElem hnd hj,
    List.getElem?_eq_getElem hj', Option.getD_some] at he
  subst he
  refine ⟨j, hj, ?_⟩
  cases b with
  | false => exact .inl ⟨rfl, h⟩
  | true => exact .inr ⟨h, .var rfl rfl⟩

/-- **A variable guarded in an instantiated declared type comes from an argument** (RC-15,
    RC-17): at an unguarded position its argument guards it, at a guarded one the declared type
    guards the parameter. -/
theorem GuardedTyVar.of_substDecl {D : BC.DeclCtx} {U_d : BC.TypeDecl}
    (hnd : (U_d.typeVars.map BC.TyVarBinder.name).Nodup) {b : Bool} {v : BC.Value} {a : String}
    (h : GuardedTyVar D b v a) :
    ∀ {ψ : BC.Value} {κs : List (Option BC.LftVar)} {σs : List BC.Value},
      ψ.typeVars ⊆ U_d.boundTypeVars → ∀ (hσ : U_d.typeVars.length ≤ σs.length),
      ψ.substDecl U_d κs σs = v → GuardedFromArg D U_d σs hσ b ψ a := by
  induction h with
  | var hb he =>
      intro ψ κs σs hψ hσ hs; subst he
      cases ψ with
      | var Y => exact guardedFromArg_var hnd hψ hσ hs (.var hb rfl)
      | _ => simp [BC.Value.substDecl] at hs
  | box he h₀ ih =>
      intro ψ κs σs hψ hσ hs; subst he
      cases ψ with
      | var Y => exact guardedFromArg_var hnd hψ hσ hs (.box rfl h₀)
      | box ψ₀ =>
          simp only [BC.Value.substDecl, BC.Value.box.injEq] at hs
          obtain ⟨j, hj, h' | ⟨h₁, h₂⟩⟩ := ih (by simpa [BC.Value.typeVars] using hψ) hσ hs
          · exact ⟨j, hj, .inl h'⟩
          · exact ⟨j, hj, .inr ⟨h₁, .box rfl h₂⟩⟩
      | _ => simp [BC.Value.substDecl] at hs
  | tuple he hi h₀ ih =>
      intro ψ κs σs hψ hσ hs; subst he
      cases ψ with
      | var Y => exact guardedFromArg_var hnd hψ hσ hs (.tuple rfl hi h₀)
      | tuple ψs =>
          simp only [BC.Value.substDecl, BC.Value.tuple.injEq] at hs
          subst hs
          simp only [List.length_map] at hi
          obtain ⟨j, hj, h' | ⟨h₁, h₂⟩⟩ := ih
            (typeVars_sub_getElem (by simpa [BC.Value.typeVars] using hψ) hi) hσ
            (List.getElem_map ..).symm
          · exact ⟨j, hj, .inl h'⟩
          · exact ⟨j, hj, .inr ⟨h₁, .tuple rfl hi h₂⟩⟩
      | _ => simp [BC.Value.substDecl] at hs
  | mutBorrowPromise he hne h₀ ih =>
      intro ψ κs σs hψ hσ hs; subst he
      cases ψ with
      | var Y => exact guardedFromArg_var hnd hψ hσ hs (.mutBorrowPromise rfl hne h₀)
      | mutBorrow κ p q =>
          simp only [BC.Value.substDecl, BC.Value.mutBorrow.injEq] at hs
          obtain ⟨j, hj, ⟨hf, -⟩ | ⟨h₁, h₂⟩⟩ := ih
            (fun x hx => hψ (by simp [BC.Value.typeVars, hx])) hσ hs.2.1
          · cases hf
          · exact ⟨j, hj, .inr ⟨h₁, .mutBorrowPromise rfl
              (by rintro rfl; exact hne (hs.2.1.symm.trans hs.2.2)) h₂⟩⟩
      | _ => simp [BC.Value.substDecl] at hs
  | mutBorrowCurrent he hne h₀ ih =>
      intro ψ κs σs hψ hσ hs; subst he
      cases ψ with
      | var Y => exact guardedFromArg_var hnd hψ hσ hs (.mutBorrowCurrent rfl hne h₀)
      | mutBorrow κ p q =>
          simp only [BC.Value.substDecl, BC.Value.mutBorrow.injEq] at hs
          obtain ⟨j, hj, ⟨hf, -⟩ | ⟨h₁, h₂⟩⟩ := ih
            (fun x hx => hψ (by simp [BC.Value.typeVars, hx])) hσ hs.2.2
          · cases hf
          · exact ⟨j, hj, .inr ⟨h₁, .mutBorrowCurrent rfl
              (by rintro rfl; exact hne (hs.2.1.symm.trans hs.2.2)) h₂⟩⟩
      | _ => simp [BC.Value.substDecl] at hs
  | mutBorrowRefl he h₀ ih =>
      intro ψ κs σs hψ hσ hs; subst he
      cases ψ with
      | var Y => exact guardedFromArg_var hnd hψ hσ hs (.mutBorrowRefl rfl h₀)
      | mutBorrow κ p q =>
          simp only [BC.Value.substDecl, BC.Value.mutBorrow.injEq] at hs
          obtain ⟨j, hj, h' | ⟨h₁, h₂⟩⟩ := ih
            (fun x hx => hψ (by simp [BC.Value.typeVars, hx])) hσ hs.2.2
          · exact ⟨j, hj, .inl h'⟩
          · exact ⟨j, hj, .inr ⟨h₁, h₂.mutBorrow_of_current⟩⟩
      | _ => simp [BC.Value.substDecl] at hs
  | shrBorrow he h₀ ih =>
      intro ψ κs σs hψ hσ hs; subst he
      cases ψ with
      | var Y => exact guardedFromArg_var hnd hψ hσ hs (.shrBorrow rfl h₀)
      | shrBorrow κ p =>
          simp only [BC.Value.substDecl, BC.Value.shrBorrow.injEq] at hs
          obtain ⟨j, hj, h' | ⟨h₁, h₂⟩⟩ := ih (by simpa [BC.Value.typeVars] using hψ) hσ hs.2
          · exact ⟨j, hj, .inl h'⟩
          · exact ⟨j, hj, .inr ⟨h₁, .shrBorrow rfl h₂⟩⟩
      | _ => simp [BC.Value.substDecl] at hs
  | mutLoan he h₀ ih =>
      intro ψ κs σs hψ hσ hs; subst he
      cases ψ with
      | var Y => exact guardedFromArg_var hnd hψ hσ hs (.mutLoan rfl h₀)
      | mutLoan κ p =>
          simp only [BC.Value.substDecl, BC.Value.mutLoan.injEq] at hs
          obtain ⟨j, hj, h' | ⟨h₁, h₂⟩⟩ := ih (by simpa [BC.Value.typeVars] using hψ) hσ hs.2
          · exact ⟨j, hj, .inl h'⟩
          · exact ⟨j, hj, .inr ⟨h₁, .mutLoan rfl h₂⟩⟩
      | _ => simp [BC.Value.substDecl] at hs
  | shrLoan he h₀ ih =>
      intro ψ κs σs hψ hσ hs; subst he
      cases ψ with
      | var Y => exact guardedFromArg_var hnd hψ hσ hs (.shrLoan rfl h₀)
      | shrLoan κ p =>
          simp only [BC.Value.substDecl, BC.Value.shrLoan.injEq] at hs
          obtain ⟨j, hj, h' | ⟨h₁, h₂⟩⟩ := ih (by simpa [BC.Value.typeVars] using hψ) hσ hs.2
          · exact ⟨j, hj, .inl h'⟩
          · exact ⟨j, hj, .inr ⟨h₁, .shrLoan rfl h₂⟩⟩
      | _ => simp [BC.Value.substDecl] at hs
  | resBorrowPromise he hne h₀ ih =>
      intro ψ κs σs hψ hσ hs; subst he
      cases ψ with
      | var Y => exact guardedFromArg_var hnd hψ hσ hs (.resBorrowPromise rfl hne h₀)
      | resBorrow κ p κ' f =>
          simp only [BC.Value.substDecl, BC.Value.resBorrow.injEq] at hs
          obtain ⟨j, hj, ⟨hf, -⟩ | ⟨h₁, h₂⟩⟩ := ih
            (fun x hx => hψ (by simp [BC.Value.typeVars, hx])) hσ hs.2.1
          · cases hf
          · exact ⟨j, hj, .inr ⟨h₁, .resBorrowPromise rfl
              (by rintro rfl; exact hne (hs.2.1.symm.trans hs.2.2.2)) h₂⟩⟩
      | _ => simp [BC.Value.substDecl] at hs
  | resBorrowFuture he hne h₀ ih =>
      intro ψ κs σs hψ hσ hs; subst he
      cases ψ with
      | var Y => exact guardedFromArg_var hnd hψ hσ hs (.resBorrowFuture rfl hne h₀)
      | resBorrow κ p κ' f =>
          simp only [BC.Value.substDecl, BC.Value.resBorrow.injEq] at hs
          obtain ⟨j, hj, ⟨hf, -⟩ | ⟨h₁, h₂⟩⟩ := ih
            (fun x hx => hψ (by simp [BC.Value.typeVars, hx])) hσ hs.2.2.2
          · cases hf
          · exact ⟨j, hj, .inr ⟨h₁, .resBorrowFuture rfl
              (by rintro rfl; exact hne (hs.2.1.symm.trans hs.2.2.2)) h₂⟩⟩
      | _ => simp [BC.Value.substDecl] at hs
  | resBorrowRefl he h₀ ih =>
      intro ψ κs σs hψ hσ hs; subst he
      cases ψ with
      | var Y => exact guardedFromArg_var hnd hψ hσ hs (.resBorrowRefl rfl h₀)
      | resBorrow κ p κ' f =>
          simp only [BC.Value.substDecl, BC.Value.resBorrow.injEq] at hs
          obtain ⟨j, hj, h' | ⟨h₁, h₂⟩⟩ := ih
            (fun x hx => hψ (by simp [BC.Value.typeVars, hx])) hσ hs.2.2.2
          · exact ⟨j, hj, .inl h'⟩
          · exact ⟨j, hj, .inr ⟨h₁, h₂.resBorrow_of_future⟩⟩
      | _ => simp [BC.Value.substDecl] at hs
  | resLoanPromise he hne h₀ ih =>
      intro ψ κs σs hψ hσ hs; subst he
      cases ψ with
      | var Y => exact guardedFromArg_var hnd hψ hσ hs (.resLoanPromise rfl hne h₀)
      | resLoan κ p q κ' f =>
          simp only [BC.Value.substDecl, BC.Value.resLoan.injEq] at hs
          obtain ⟨j, hj, ⟨hf, -⟩ | ⟨h₁, h₂⟩⟩ := ih
            (fun x hx => hψ (by simp [BC.Value.typeVars, hx])) hσ hs.2.1
          · cases hf
          · exact ⟨j, hj, .inr ⟨h₁, .resLoanPromise rfl
              (by rintro rfl; exact hne (hs.2.1.symm.trans hs.2.2.1)) h₂⟩⟩
      | _ => simp [BC.Value.substDecl] at hs
  | resLoanCurrent he hne h₀ ih =>
      intro ψ κs σs hψ hσ hs; subst he
      cases ψ with
      | var Y => exact guardedFromArg_var hnd hψ hσ hs (.resLoanCurrent rfl hne h₀)
      | resLoan κ p q κ' f =>
          simp only [BC.Value.substDecl, BC.Value.resLoan.injEq] at hs
          obtain ⟨j, hj, ⟨hf, -⟩ | ⟨h₁, h₂⟩⟩ := ih
            (fun x hx => hψ (by simp [BC.Value.typeVars, hx])) hσ hs.2.2.1
          · cases hf
          · exact ⟨j, hj, .inr ⟨h₁, .resLoanCurrent rfl
              (by rintro rfl; exact hne (hs.2.1.symm.trans hs.2.2.1)) h₂⟩⟩
      | _ => simp [BC.Value.substDecl] at hs
  | resLoanRefl he h₀ ih =>
      intro ψ κs σs hψ hσ hs; subst he
      cases ψ with
      | var Y => exact guardedFromArg_var hnd hψ hσ hs (.resLoanRefl rfl h₀)
      | resLoan κ p q κ' f =>
          simp only [BC.Value.substDecl, BC.Value.resLoan.injEq] at hs
          obtain ⟨j, hj, h' | ⟨h₁, h₂⟩⟩ := ih
            (fun x hx => hψ (by simp [BC.Value.typeVars, hx])) hσ hs.2.2.1
          · exact ⟨j, hj, .inl h'⟩
          · exact ⟨j, hj, .inr ⟨h₁, h₂.resLoan_of_current⟩⟩
      | _ => simp [BC.Value.substDecl] at hs
  | resLoanFuture he h₀ ih =>
      intro ψ κs σs hψ hσ hs; subst he
      cases ψ with
      | var Y => exact guardedFromArg_var hnd hψ hσ hs (.resLoanFuture rfl h₀)
      | resLoan κ p q κ' f =>
          simp only [BC.Value.substDecl, BC.Value.resLoan.injEq] at hs
          obtain ⟨j, hj, h' | ⟨h₁, h₂⟩⟩ := ih
            (fun x hx => hψ (by simp [BC.Value.typeVars, hx])) hσ hs.2.2.2.2
          · exact ⟨j, hj, .inl h'⟩
          · exact ⟨j, hj, .inr ⟨h₁, .resLoanFuture rfl h₂⟩⟩
      | _ => simp [BC.Value.substDecl] at hs
  | adtArg he hi h₀ ih =>
      intro ψ κs σs hψ hσ hs; subst he
      cases ψ with
      | var Y => exact guardedFromArg_var hnd hψ hσ hs (.adtArg rfl hi h₀)
      | adt U cs ψs =>
          simp only [BC.Value.substDecl, BC.Value.adt.injEq] at hs
          obtain ⟨rfl, -, rfl⟩ := hs
          simp only [List.length_map] at hi
          obtain ⟨j, hj, h' | ⟨h₁, h₂⟩⟩ := ih
            (typeVars_sub_getElem (by simpa [BC.Value.typeVars] using hψ) hi) hσ
            (List.getElem_map ..).symm
          · exact ⟨j, hj, .inl h'⟩
          · exact ⟨j, hj, .inr ⟨h₁, .adtArg rfl hi h₂⟩⟩
      | _ => simp [BC.Value.substDecl] at hs
  | adtGuarded he hi hd hC hφ hi' hg h₀ _ ih =>
      intro ψ κs σs hψ hσ hs; subst he
      cases ψ with
      | var Y => exact guardedFromArg_var hnd hψ hσ hs (.adtGuarded rfl hi hd hC hφ hi' hg h₀)
      | adt U cs ψs =>
          simp only [BC.Value.substDecl, BC.Value.adt.injEq] at hs
          obtain ⟨rfl, -, rfl⟩ := hs
          simp only [List.length_map] at hi
          obtain ⟨j, hj, ⟨hf, -⟩ | ⟨h₁, h₂⟩⟩ := ih
            (typeVars_sub_getElem (by simpa [BC.Value.typeVars] using hψ) hi) hσ
            (List.getElem_map ..).symm
          · cases hf
          · exact ⟨j, hj, .inr ⟨h₁, .adtGuarded rfl hi hd hC hφ hi' hg h₂⟩⟩
      | _ => simp [BC.Value.substDecl] at hs
  | consArg he hi h₀ ih =>
      intro ψ κs σs hψ hσ hs; subst he
      cases ψ with
      | var Y => exact guardedFromArg_var hnd hψ hσ hs (.consArg rfl hi h₀)
      | cons U n ψs ws =>
          simp only [BC.Value.substDecl, BC.Value.cons.injEq] at hs
          obtain ⟨rfl, rfl, rfl, rfl⟩ := hs
          simp only [List.length_map] at hi
          obtain ⟨j, hj, h' | ⟨h₁, h₂⟩⟩ := ih
            (typeVars_sub_getElem (fun x hx => hψ (by
              simp only [BC.Value.typeVars, Finset.mem_union]; exact .inl hx)) hi) hσ
            (List.getElem_map ..).symm
          · exact ⟨j, hj, .inl h'⟩
          · exact ⟨j, hj, .inr ⟨h₁, .consArg rfl hi h₂⟩⟩
      | _ => simp [BC.Value.substDecl] at hs
  | cons he hk h₀ ih =>
      intro ψ κs σs hψ hσ hs; subst he
      cases ψ with
      | var Y => exact guardedFromArg_var hnd hψ hσ hs (.cons rfl hk h₀)
      | cons U n ψs ws =>
          simp only [BC.Value.substDecl, BC.Value.cons.injEq] at hs
          obtain ⟨rfl, rfl, rfl, rfl⟩ := hs
          simp only [List.length_map] at hk
          obtain ⟨j, hj, h' | ⟨h₁, h₂⟩⟩ := ih
            (typeVars_sub_getElem (fun x hx => hψ (by
              simp only [BC.Value.typeVars, Finset.mem_union]; exact .inr hx)) hk) hσ
            (List.getElem_map ..).symm
          · exact ⟨j, hj, .inl h'⟩
          · exact ⟨j, hj, .inr ⟨h₁, .cons rfl hk h₂⟩⟩
      | _ => simp [BC.Value.substDecl] at hs
  | bot he h₀ ih =>
      intro ψ κs σs hψ hσ hs; subst he
      cases ψ with
      | var Y => exact guardedFromArg_var hnd hψ hσ hs (.bot rfl h₀)
      | bot p =>
          simp only [BC.Value.substDecl, BC.Value.bot.injEq] at hs
          obtain ⟨j, hj, h' | ⟨h₁, h₂⟩⟩ := ih (by simpa [BC.Value.typeVars] using hψ) hσ hs
          · exact ⟨j, hj, .inl h'⟩
          · exact ⟨j, hj, .inr ⟨h₁, .bot rfl h₂⟩⟩
      | _ => simp [BC.Value.substDecl] at hs
  | ifThenElseThen he h₀ ih =>
      intro ψ κs σs hψ hσ hs; subst he
      cases ψ with
      | var Y => exact guardedFromArg_var hnd hψ hσ hs (.ifThenElseThen rfl h₀)
      | ifThenElse s p q =>
          simp only [BC.Value.substDecl, BC.Value.ifThenElse.injEq] at hs
          obtain ⟨j, hj, h' | ⟨h₁, h₂⟩⟩ := ih
            (fun x hx => hψ (by simp [BC.Value.typeVars, hx])) hσ hs.2.1
          · exact ⟨j, hj, .inl h'⟩
          · exact ⟨j, hj, .inr ⟨h₁, .ifThenElseThen rfl h₂⟩⟩
      | _ => simp [BC.Value.substDecl] at hs
  | ifThenElseElse he h₀ ih =>
      intro ψ κs σs hψ hσ hs; subst he
      cases ψ with
      | var Y => exact guardedFromArg_var hnd hψ hσ hs (.ifThenElseElse rfl h₀)
      | ifThenElse s p q =>
          simp only [BC.Value.substDecl, BC.Value.ifThenElse.injEq] at hs
          obtain ⟨j, hj, h' | ⟨h₁, h₂⟩⟩ := ih
            (fun x hx => hψ (by simp [BC.Value.typeVars, hx])) hσ hs.2.2
          · exact ⟨j, hj, .inl h'⟩
          · exact ⟨j, hj, .inr ⟨h₁, .ifThenElseElse rfl h₂⟩⟩
      | _ => simp [BC.Value.substDecl] at hs
  | fnPtrParam he hk h₀ ih =>
      intro ψ κs σs hψ hσ hs; subst he
      cases ψ with
      | var Y => exact guardedFromArg_var hnd hψ hσ hs (.fnPtrParam rfl hk h₀)
      | fnPtr n C ψs o =>
          simp only [BC.Value.substDecl, BC.Value.fnPtr.injEq] at hs
          obtain ⟨rfl, -, rfl, rfl⟩ := hs
          simp only [List.length_map] at hk
          have hσ' : U_d.typeVars.length ≤ (σs.map (BC.Value.shiftLft 0)).length := by
            simpa using hσ
          obtain ⟨j, hj, ⟨hf, -⟩ | ⟨h₁, h₂⟩⟩ := ih (σs := σs.map (BC.Value.shiftLft 0))
            (typeVars_sub_getElem (fun x hx => hψ (by
              simp only [BC.Value.typeVars, Finset.mem_union]; exact .inl hx)) hk) hσ'
            (List.getElem_map ..).symm
          · cases hf
          · simp only [List.getElem_map] at h₁
            exact ⟨j, hj, .inr ⟨h₁.of_shiftLft rfl, .fnPtrParam rfl hk h₂⟩⟩
      | _ => simp [BC.Value.substDecl] at hs
  | fnPtrOut he h₀ ih =>
      intro ψ κs σs hψ hσ hs; subst he
      cases ψ with
      | var Y => exact guardedFromArg_var hnd hψ hσ hs (.fnPtrOut rfl h₀)
      | fnPtr n C ψs o =>
          simp only [BC.Value.substDecl, BC.Value.fnPtr.injEq] at hs
          have hσ' : U_d.typeVars.length ≤ (σs.map (BC.Value.shiftLft 0)).length := by
            simpa using hσ
          obtain ⟨j, hj, ⟨hf, -⟩ | ⟨h₁, h₂⟩⟩ := ih (σs := σs.map (BC.Value.shiftLft 0))
            (fun x hx => hψ (by simp only [BC.Value.typeVars, Finset.mem_union]; exact .inr hx))
            hσ' hs.2.2.2
          · cases hf
          · simp only [List.getElem_map] at h₁
            exact ⟨j, hj, .inr ⟨h₁.of_shiftLft rfl, .fnPtrOut rfl h₂⟩⟩
      | _ => simp [BC.Value.substDecl] at hs

/-- Inversion of `guarded_tyvar` at a mutable borrow: both components are guarded positions
    (RC-17; with equal endpoints, RC-17b, read at the flag of the borrow, hence at `true`). -/
theorem GuardedTyVar.mutBorrow_inv {D : BC.DeclCtx} {b : Bool} {κ : Option BC.LftVar}
    {p c : BC.Value} {a : String} (h : GuardedTyVar D b (.mutBorrow κ p c) a) :
    GuardedTyVar D true p a ∨ GuardedTyVar D true c a := by
  cases h with
  | mutBorrowPromise he _ h => cases he; exact .inl h
  | mutBorrowCurrent he _ h => cases he; exact .inr h
  | mutBorrowRefl he h => cases he; exact .inr h.flag_true
  | _ => contradiction

/-- A guarded variable of a mutable borrow with different endpoints is guarded at any flag. -/
theorem GuardedTyVar.mutBorrow_any {D : BC.DeclCtx} {b b' : Bool} {κ : Option BC.LftVar}
    {p c : BC.Value} {a : String} (hne : p ≠ c) (h : GuardedTyVar D b (.mutBorrow κ p c) a) :
    GuardedTyVar D b' (.mutBorrow κ p c) a :=
  h.mutBorrow_inv.elim (fun h => .mutBorrowPromise rfl hne h)
    (fun h => .mutBorrowCurrent rfl hne h)

/-- A guarded variable of a reserved borrow with different endpoints is guarded at any flag. -/
theorem GuardedTyVar.resBorrow_any {D : BC.DeclCtx} {b b' : Bool} {κ κ' : Option BC.LftVar}
    {p f : BC.Value} {a : String} (hne : p ≠ f) (h : GuardedTyVar D b (.resBorrow κ p κ' f) a) :
    GuardedTyVar D b' (.resBorrow κ p κ' f) a := by
  cases h with
  | resBorrowPromise he _ h => cases he; exact .resBorrowPromise rfl hne h
  | resBorrowFuture he _ h => cases he; exact .resBorrowFuture rfl hne h
  | resBorrowRefl he _ => cases he; exact absurd rfl hne
  | _ => contradiction

/-- Inversion of `guarded_tyvar` at a mutable loan. -/
theorem GuardedTyVar.mutLoan_inv {D : BC.DeclCtx} {b : Bool} {κ : Option BC.LftVar}
    {τ : BC.Value} {a : String} (h : GuardedTyVar D b (.mutLoan κ τ) a) : GuardedTyVar D b τ a := by
  cases h with
  | mutLoan he h => cases he; exact h
  | _ => contradiction

/-- Inversion of `guarded_tyvar` at a mutable borrow with equal endpoints (RC-17b). -/
theorem GuardedTyVar.mutBorrow_refl_inv {D : BC.DeclCtx} {b : Bool} {κ : Option BC.LftVar}
    {τ : BC.Value} {a : String} (h : GuardedTyVar D b (.mutBorrow κ τ τ) a) :
    GuardedTyVar D b τ a := by
  cases h with
  | mutBorrowPromise he hne _ => cases he; exact absurd rfl hne
  | mutBorrowCurrent he hne _ => cases he; exact absurd rfl hne
  | mutBorrowRefl he h => cases he; exact h
  | _ => contradiction

/-- A variable guarded in the mutable-borrow component `&κ mut (τ_f | τ_p)` of a reserved borrow
    is guarded in the reserved borrow. -/
theorem GuardedTyVar.resBorrow_of_mutBorrow {D : BC.DeclCtx} {b : Bool}
    {κ κ' : Option BC.LftVar} {τ_p τ_f : BC.Value} {a : String}
    (h : GuardedTyVar D b (.mutBorrow κ τ_f τ_p) a) :
    GuardedTyVar D b (.resBorrow κ' τ_p κ τ_f) a := by
  cases h with
  | mutBorrowPromise he hne h => cases he; exact .resBorrowFuture rfl (Ne.symm hne) h
  | mutBorrowCurrent he hne h => cases he; exact .resBorrowPromise rfl (Ne.symm hne) h
  | mutBorrowRefl he h => cases he; exact .resBorrowRefl rfl h
  | _ => contradiction

/-- A variable guarded in the mutable-borrow component `&κ mut (τ_p | τ_c)` of a reserved loan
    is guarded in the reserved loan. -/
theorem GuardedTyVar.resLoan_of_mutBorrow {D : BC.DeclCtx} {b : Bool}
    {κ κ' : Option BC.LftVar} {τ_p τ_c τ_f : BC.Value} {a : String}
    (h : GuardedTyVar D b (.mutBorrow κ τ_p τ_c) a) :
    GuardedTyVar D b (.resLoan κ τ_p τ_c κ' τ_f) a := by
  cases h with
  | mutBorrowPromise he hne h => cases he; exact .resLoanPromise rfl hne h
  | mutBorrowCurrent he hne h => cases he; exact .resLoanCurrent rfl hne h
  | mutBorrowRefl he h => cases he; exact .resLoanRefl rfl h
  | _ => contradiction

/-- **A variable guarded in an instantiated field of an ADT is guarded in the ADT.** -/
theorem GuardedTyVar.of_fieldTypes {D : BC.DeclCtx} (hD : D.WellFormed) {U : String}
    {U_d : BC.TypeDecl} (hd : D.HasTypeDecl U U_d) {βs : List (Option BC.Lifetime)}
    {υs : List BC.Value} (hυ : U_d.typeVars.length ≤ υs.length) {n k : Nat}
    (hk : k < (U_d.fieldTypes n βs υs).length) {b : Bool} {a : String}
    (h : GuardedTyVar D b ((U_d.fieldTypes n βs υs)[k]) a) :
    GuardedTyVar D b (.adt U (βs.map BC.LftVar.ofOpt) υs) a := by
  have hkf : k < (U_d.ctor n).fields.length := by simpa [BC.TypeDecl.fieldTypes] using hk
  have hφ : (U_d.ctor n).fields[k] ∈ (U_d.ctor n).fields := List.getElem_mem hkf
  have hctor : U_d.ctor n ∈ U_d.constructors := by
    have hkf' := hkf
    simp only [BC.TypeDecl.ctor] at hkf' ⊢
    cases hn : U_d.constructors[n]? with
    | none => simp [hn] at hkf'
    | some C => simpa using List.mem_of_getElem? hn
  have htv : ((U_d.ctor n).fields[k]).typeVars ⊆ U_d.boundTypeVars :=
    ((hD.1 U U_d hd).1.1 (U_d.ctor n) hctor _ hφ).2
  have hnd := (hD.1 U U_d hd).1.2.2.2.2.1
  have hs : ((U_d.ctor n).fields[k]).substDecl U_d (βs.map BC.LftVar.ofOpt) υs =
      (U_d.fieldTypes n βs υs)[k] := by
    simp [BC.TypeDecl.fieldTypes]
  obtain ⟨j, hj, ⟨rfl, h'⟩ | ⟨h₁, h₂⟩⟩ := h.of_substDecl hnd htv hυ hs
  · exact .adtArg rfl (Nat.lt_of_lt_of_le hj hυ) h'
  · cases b with
    | true => exact .adtArg rfl (Nat.lt_of_lt_of_le hj hυ) h₁
    | false => exact .adtGuarded rfl (Nat.lt_of_lt_of_le hj hυ) hd hctor hφ hj h₂ h₁

/-! ### `inside` at every polarity -/

/-- A mixed forgettability outside an indirection holds inside one, at every polarity. -/
theorem ForgettableMixed.inside_true_pol {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx}
    {G : Finset BC.Lifetime} {ε : Polarity} {Α : BC.LftSet} {τ : BC.Value}
    (h : ForgettableMixed D Δ Γ G ε Α false τ) : ForgettableMixed D Δ Γ G ε Α true τ := by
  refine @ForgettableMixed.rec D Δ
    (motive_1 := fun _ _ _ _ _ _ _ => True)
    (motive_2 := fun _ _ _ _ _ _ _ => True)
    (motive_3 := fun Γ G ε Α inside τ _ => inside = false → ForgettableMixed D Δ Γ G ε Α true τ)
    ?refl ?transRule ?literalValue ?mutBorrow ?shrBorrow ?mutLoan ?resBorrow ?resBorrowActivate
    ?resBorrowRight ?resLoan ?resLoanActivate ?resLoanDeadRight ?shrLoan ?shrLoanSubsumed ?box
    ?bot ?mutLoanDeadLeft ?shrLoanDeadLeft ?mutLoanRight ?mutLoanSame ?shrLoanRight ?tuple ?adt
    ?cons ?consAdt ?adtStruct ?fnPtr ?fnPtrPos ?fnPtrLink ?fnPtrNegKill ?fnPtrNegLocal
    ?symbolicElim ?symbolicSubtype ?ifThenElse ?covariant
    ?contravariant ?invariant ?fVar ?fBox ?fLit ?fShrBorrow ?fBot ?fFnPtr ?fTuple ?fMutLoan
    ?fShrLoan ?fMutBorrow ?fResBorrow ?fResLoan ?fAdt ?fCons ?fStruct ?fSymbolic ?fIfThenElse
    _ _ _ _ _ _ h rfl
  case refl => intros; trivial
  case transRule => intros; trivial
  case literalValue => intros; trivial
  case mutBorrow => intros; trivial
  case shrBorrow => intros; trivial
  case mutLoan => intros; trivial
  case resBorrow => intros; trivial
  case resBorrowActivate => intros; trivial
  case resBorrowRight => intros; trivial
  case resLoan => intros; trivial
  case resLoanActivate => intros; trivial
  case resLoanDeadRight => intros; trivial
  case shrLoan => intros; trivial
  case shrLoanSubsumed => intros; trivial
  case box => intros; trivial
  case bot => intros; trivial
  case mutLoanDeadLeft => intros; trivial
  case shrLoanDeadLeft => intros; trivial
  case mutLoanRight => intros; trivial
  case mutLoanSame => intros; trivial
  case shrLoanRight => intros; trivial
  case tuple => intros; trivial
  case adt => intros; trivial
  case cons => intros; trivial
  case consAdt => intros; trivial
  case adtStruct => intros; trivial
  case fnPtr => intros; trivial
  case fnPtrPos => intros; trivial
  case fnPtrLink => intros; trivial
  case fnPtrNegKill => intros; trivial
  case fnPtrNegLocal => intros; trivial
  case symbolicElim => intros; trivial
  case symbolicSubtype => intros; trivial
  case ifThenElse => intros; trivial
  case covariant => intros; trivial
  case contravariant => intros; trivial
  case invariant => intros; trivial
  case fVar => intros; rename_i hv hc _; exact .var hv hc
  case fBox => intros; rename_i hv hinner _ _; exact .box hv hinner
  case fLit => intros; rename_i hv _; exact .lit hv
  case fShrBorrow => intros; rename_i hv _; exact .shrBorrow hv
  case fBot => intros; rename_i hv _; exact .bot hv
  case fFnPtr => intros; rename_i hv _; exact .fnPtr hv
  case fTuple =>
    intros; rename_i hv _ ih hins; exact .tuple hv (fun i hi => ih i hi hins)
  case fMutLoan =>
    intros; rename_i hv _ _ ih hins; exact .mutLoan hv (ih hins) (Or.inl rfl)
  case fShrLoan =>
    intros; rename_i hv _ _ ih hins; exact .shrLoan hv (ih hins) (Or.inl rfl)
  case fMutBorrow =>
    intros; rename_i hv hsub hinner _ _ _; exact .mutBorrow hv hsub hinner
  case fResBorrow =>
    intros; rename_i hv _ ih hins; exact .resBorrow hv (ih hins)
  case fResLoan =>
    intros; rename_i hv _ _ ihc ihf hins
    exact .resLoan hv (ihc hins) (ihf hins)
  case fAdt =>
    intros; rename_i hv hd hlenα hlenτ hlft hfields hbc _ _
    exact .adt hv hd hlenα hlenτ hlft hfields hbc
  case fCons =>
    intros; rename_i hv hd hlenτ hn hlenυ _ ih hins
    exact .cons hv hd hlenτ hn hlenυ (fun k hk => ih k hk hins)
  case fStruct =>
    intros; rename_i hv hd hlenα hlenτ hone hτf _ ih hins
    exact .struct hv hd hlenα hlenτ hone hτf (fun k hk => ih k hk hins)
  case fSymbolic => intros; rename_i hv _; exact .symbolic hv
  case fIfThenElse =>
    intros; rename_i hv _ _ ih₀ ih₁ hins; exact .ifThenElse hv (ih₀ hins) (ih₁ hins)

/-- A mixed forgettability outside an indirection holds at any `inside`, at every polarity. -/
theorem ForgettableMixed.change_indices_pol {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx}
    {G : Finset BC.Lifetime} {ε : Polarity} {Α : BC.LftSet} {inside : Bool} {τ : BC.Value}
    (h : ForgettableMixed D Δ Γ G ε Α false τ) : ForgettableMixed D Δ Γ G ε Α inside τ := by
  cases inside with
  | false => exact h
  | true => exact h.inside_true_pol

end BorrowCheck.LLBCA

namespace BorrowCheck.BC

open BorrowCheck.LLBCA (ForgettableMixed GuardedTyVar Guarded guardMix guardMix_length
  guardMix_getElem_pos guardMix_getElem_neg guardMix_mem substDecl_congr_guarded guardTyArg_congr)

/-! ### BC's instantiation of a declared type, at the guarded arguments -/

/-- **BC's instantiation of the declaration-level forgettability of any declared type** of
    `T_d` (the BC `TypeDecl.fieldTypes_forgettableLC`, for a declared type which need not be a
    field): instantiated at the witness of `AdtLftForgettable`, then pulled back along the
    lifetime-only header. -/
theorem TypeDecl.declTy_forgettable {D : DeclCtx} (hD : D.WellFormed)
    {Δ : TyVarCtx} {Γ : LftCtx} {T : String} {T_d : TypeDecl}
    {αs : List (Option Lifetime)} {τs : List Value}
    (hd : D.HasTypeDecl T T_d)
    (hlen : τs.length = T_d.typeVars.length)
    (hargs : ∀ v ∈ τs, v.WellFormedL D Δ)
    (hτlc : ∀ v ∈ τs, v.ClosedIn [])
    (hlft : AdtLftForgettable D Γ T αs)
    (hvars : ∀ j (hj : j < τs.length),
      T_d.forget[j]? = some true → Forgettable D Δ Γ ∅ false τs[j])
    {ins : Bool} {w : Value} {p : Variance} (hp : Variance.covariant ≤ p)
    (hw : WfDeclTy D false p T_d w)
    (hdecl : Forgettable D T_d.tyVarCtx (T_d.lftCtx (hD.1 T T_d hd).1) ∅ ins w) :
    Forgettable D Δ Γ ∅ ins (w.substDecl T_d (αs.map LftVar.ofOpt) τs) := by
  obtain ⟨T_dl, hdl, αs', hlenα, hcompα, hcons⟩ := hlft
  rw [hdl.unique hd] at hcompα hcons
  refine (Forgettable.substDeclTrans (Δ := Δ) hD
    (SubstHdrT.ofLft (τs := τs)
      ⟨hD, hlen.symm, hlen.symm, hargs, hargs, rfl,
        fun v hv => hτlc v hv, fun v hv => hτlc v hv⟩
      (TypeDecl.lftArg_bridge (hD.1 T T_d hd).1.2.2.2.1 hlenα hcompα))
    (Γ₀ := Γ) (Α₀ := ∅) (ins₀ := ins) (g₀ := w.substDecl T_d (αs'.map LftVar.ofOpt) τs) ?_
    (Ctx.Le.refl Γ) hw).1 hp rfl
  have hfw : w.WellFormed D T_d.tyVarCtx :=
    Value.WellFormed.names_mono (Δ := T_d.boundTyVarCtx) (Δ' := T_d.tyVarCtx)
      (fun _ h => h) _ hw.wf
  refine Forgettable.substDecl_empty (Δ := Δ) hD hdecl Γ
    ⟨LftSubstOk.of_entailed hcons, ?_, le_of_eq hlen.symm,
      fun v hv => (hargs v hv).toWF (hτlc v hv)⟩ hfw
  intro a hb
  simp only [TyVarForget, TypeDecl.tyVarCtx, Set.mem_ofPred_eq] at hb
  rcases hb with ⟨i, hi, _, _, _, heq⟩ | ⟨i, hi, hvi, heq⟩
  · exact absurd heq (by simp)
  · injection heq with hname hcap
    subst hname
    have hiρ : i < τs.length := by omega
    rw [TypeDecl.tyArg_getElem (hD.1 T T_d hd).1.2.2.2.2.1 hi,
      List.getElem?_eq_getElem hiρ, Option.getD_some]
    exact hvars i hiρ hvi

/-- The arguments of an ADT with a forgettable filler `()` at its unguarded parameters: every
    forget-marked argument is BC-forgettable as soon as the guarded ones are (RC-16b). -/
noncomputable def forgetMix (D : DeclCtx) (T_d : TypeDecl) (τs : List Value) : List Value :=
  guardMix D T_d τs (List.replicate τs.length (.tuple []))

theorem forgetMix_length {D : DeclCtx} {T_d : TypeDecl} {τs : List Value} :
    (forgetMix D T_d τs).length = τs.length :=
  guardMix_length

theorem forgetMix_mem {D : DeclCtx} {T_d : TypeDecl} {τs : List Value} {v : Value}
    (hv : v ∈ forgetMix D T_d τs) : v ∈ τs ∨ v = .tuple [] := by
  rcases guardMix_mem (by simp) hv with h | h
  · exact .inl h
  · exact .inr (List.eq_of_mem_replicate h)

/-- A declared type whose guarded variables (at any flag) are guarded parameters has the same
    instance at the arguments and at `forgetMix`. -/
theorem substDecl_forgetMix {D : DeclCtx} {T_d : TypeDecl} {τs : List Value}
    (hlen : τs.length = T_d.typeVars.length) {κs : List (Option LftVar)} {w : Value}
    (hg : ∀ a, GuardedTyVar D true w a → ∀ j (hj : j < T_d.typeVars.length),
      (T_d.typeVars[j]).name = a → Guarded D T_d j) :
    w.substDecl T_d κs τs = w.substDecl T_d κs (forgetMix D T_d τs) :=
  substDecl_congr_guarded _ w (Nat.lt_succ_self _) fun a ha =>
    guardTyArg_congr fun j hj hname =>
      (guardMix_getElem_pos (by omega) (hg a ha j hj hname)).symm

/-- The forget-marked arguments of `forgetMix` are BC-forgettable. -/
theorem forgetMix_forget {D : DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx} {T_d : TypeDecl}
    {τs : List Value}
    (hbc : ∀ j (hj : j < τs.length), T_d.forget[j]? = some true → Guarded D T_d j →
      Forgettable D Δ Γ ∅ false τs[j]) :
    ∀ j (hj : j < (forgetMix D T_d τs).length), T_d.forget[j]? = some true →
      Forgettable D Δ Γ ∅ false (forgetMix D T_d τs)[j] := by
  intro j hj hf
  have hj' : j < τs.length := by rwa [forgetMix_length] at hj
  by_cases hg : Guarded D T_d j
  · have h := guardMix_getElem_pos (ρs := List.replicate τs.length (.tuple [])) hj' hg
    change (forgetMix D T_d τs)[j]? = _ at h
    rw [List.getElem?_eq_getElem hj, List.getElem?_eq_getElem hj'] at h
    rw [Option.some.inj h]
    exact hbc j hj' hf hg
  · have h := guardMix_getElem_neg (ρs := List.replicate τs.length (.tuple []))
      (by simp) hj' hg
    change (forgetMix D T_d τs)[j]? = _ at h
    rw [List.getElem?_eq_getElem hj, List.getElem?_replicate_of_lt hj'] at h
    rw [Option.some.inj h]
    exact .tuple rfl (fun i hi => absurd hi (by simp))

/-! ### Lifetimes of a declared type, at the actual arguments -/

private theorem LftComp.substDeclOk {T_d : TypeDecl} {αs : List (Option Lifetime)}
    {Γ_d Γ : LftCtx} (h : LftSubstOk T_d αs Γ_d Γ) {var : Variance}
    {α β : Option Lifetime} (hc : LftComp Γ_d var α β) :
    LftComp Γ var (α.bind (T_d.lftArg αs)) (β.bind (T_d.lftArg αs)) := by
  cases var with
  | covariant => exact h.1 hc
  | contravariant => exact h.1 hc
  | invariant => exact ⟨h.1 hc.1, h.1 hc.2⟩

private theorem lftArg_none_of_not_bound {L : Type} {T_d : TypeDecl}
    {αs : List (Option L)} {x : Lifetime}
    (hx : x ∉ T_d.boundLifetimes) :
    T_d.lftArg αs x = none := by
  cases hfind : T_d.lifetimes.findIdx? (fun b => b.name = x) with
  | none => simp [TypeDecl.lftArg, hfind]
  | some i =>
      exfalso
      obtain ⟨hilt, hname, _⟩ := List.findIdx?_eq_some_iff_getElem.mp hfind
      refine hx ?_
      simp only [TypeDecl.boundLifetimes, List.mem_toFinset, List.mem_map]
      exact ⟨_, List.getElem_mem hilt, by simpa using hname⟩

/-- A lifetime dead in the context of a declaration is `∅`, whatever the arguments. -/
theorem LftDead.of_lftCtx {T_d : TypeDecl} {hc : T_d.Consistent}
    {αs : List (Option Lifetime)} {Γ : LftCtx} {β : Option Lifetime}
    (h : LftDead (T_d.lftCtx hc) β) : LftDead Γ (β.bind (T_d.lftArg αs)) := by
  cases h with
  | @mem x hlive =>
      have hx : x ∉ T_d.boundLifetimes := hlive
      simp only [Option.bind_some, lftArg_none_of_not_bound (αs := αs) hx]
      exact LftDead.empty
  | empty => exact LftDead.empty

private theorem Variance.le_self_compose {p q : Variance} (hp : Variance.covariant ≤ p) :
    q ≤ p.compose q := by
  cases p with
  | covariant => exact Variance.le_refl
  | contravariant => exact absurd hp (by simp [LE.le, Variance.Le])
  | invariant => exact Variance.le_invariant

/-- **`adt_lft_forgettable` of a declared ADT type, at the actual arguments of the enclosing
    declaration** (whose own `adt_lft_forgettable` holds): the declaration-level witness,
    instantiated at the enclosing witness, is a witness. -/
theorem AdtLftForgettable.of_declTy {D : DeclCtx} (hD : D.WellFormed) {T : String}
    {T_d : TypeDecl} (hd : D.HasTypeDecl T T_d) {Γ : LftCtx} {αs : List (Option Lifetime)}
    (hlft : AdtLftForgettable D Γ T αs) {U : String} {U_d : TypeDecl}
    (hdU : D.HasTypeDecl U U_d) {cs : List (Option Lifetime)} {p : Variance}
    (hp : Variance.covariant ≤ p)
    (hcs : ∀ i (hi : i < cs.length), ∃ l, ∃ hl : l < T_d.lifetimes.length,
      cs[i] = some (T_d.lifetimes[l]).name ∧
        p.compose (U_d.lftVariance i) ≤ (T_d.lifetimes[l]).variance)
    (h : AdtLftForgettable D (T_d.lftCtx (hD.1 T T_d hd).1) U cs) :
    AdtLftForgettable D Γ U (cs.map (·.bind (T_d.lftArg αs))) := by
  obtain ⟨T_dl, hdl, αs', hlenα, hcompα, hcons⟩ := hlft
  rw [hdl.unique hd] at hcompα hcons
  have hsub : LftSubstOk T_d αs' (T_d.lftCtx (hD.1 T T_d hd).1) Γ :=
    LftSubstOk.of_entailed hcons
  have hbr := TypeDecl.lftArg_bridge (hD.1 T T_d hd).1.2.2.2.1 hlenα hcompα
  obtain ⟨U_d', hdU', cs', hlenc, hcompU, hconsU⟩ := h
  obtain rfl := hdU'.unique hdU
  refine ⟨U_d', hdU', cs'.map (·.bind (T_d.lftArg αs')), by simpa using hlenc,
    fun i hi => ?_, fun c hc => ?_⟩
  · simp only [List.length_map] at hi
    simp only [List.getElem_map]
    obtain ⟨l, hl, hcl, hle⟩ := hcs i hi
    refine LftComp.trans ?_ (LftComp.substDeclOk hsub (hcompU i hi))
    rw [hcl, Option.bind_some, Option.bind_some]
    exact LftComp.of_le (Variance.le_trans (Variance.le_self_compose hp) hle) (hbr l hl)
  · have hle := hsub.1 (hconsU c hc)
    simpa only [TypeDecl.lftArg_map (f := (·.bind (T_d.lftArg αs'))) rfl] using hle

/-- The mutable borrow `&β mut (τ_f | τ_p)` of a declared reserved borrow is a declared type. -/
theorem WfDeclTy.resBorrow_componentPol {D : DeclCtx} {p : Variance} {T_d : TypeDecl}
    {α β : Option LftVar} {gp gf : Value}
    (h : WfDeclTy D false p T_d (.resBorrow α gp β gf)) :
    WfDeclTy D false p T_d (.mutBorrow β gf gp) := by
  obtain ⟨hv, hw, hne, hsc⟩ := h
  rw [Value.WellFormed.resBorrow_iff] at hw
  simp only [Value.noEmptyLifetime] at hne
  obtain ⟨a, rfl⟩ := LftVar.closed_iff_exists_ofOpt.mp hw.2.2.2.1
  obtain ⟨b, rfl⟩ := LftVar.closed_iff_exists_ofOpt.mp hw.2.2.2.2
  rw [← LftVar.monadLift_eq_ofOpt a, ← LftVar.monadLift_eq_ofOpt b] at hv
  cases hv with
  | resBorrow he hα hβ hp hf =>
      injection he with ha hp' hb hf'
      rw [LftVar.monadLift_inj] at ha hb
      subst ha hb hp' hf'
      exact ⟨by rw [← LftVar.monadLift_eq_ofOpt]; exact .mutBorrow rfl hβ hf hp,
        Value.WellFormed.mutBorrow_iff.mpr ⟨hw.1.symm, hw.2.2.1, hw.2.1, hw.2.2.2.2⟩,
        by simp only [Value.noEmptyLifetime]; exact ⟨hne.2.1, hne.2.2.2, hne.2.2.1⟩,
        fun x hx => hsc x (by simp only [Value.allLifetimes, Finset.mem_union] at hx ⊢; tauto)⟩
  | _ => simp only [reduceCtorEq] at *

/-- The components of a declared reserved loan. -/
theorem WfDeclTy.resLoan_parts {D : DeclCtx} {p : Variance} {T_d : TypeDecl}
    {α β : Option LftVar} {gp gc gf : Value}
    (h : WfDeclTy D false p T_d (.resLoan α gp gc β gf)) :
    WfDeclTy D false p T_d (.mutBorrow α gp gc) ∧ WfDeclTy D false p T_d (.mutLoan β gf) := by
  obtain ⟨hv, hw, hne, hsc⟩ := h
  rw [Value.WellFormed.resLoan_iff] at hw
  simp only [Value.noEmptyLifetime] at hne
  obtain ⟨a, rfl⟩ := LftVar.closed_iff_exists_ofOpt.mp hw.2.2.2.2.2.1
  obtain ⟨b, rfl⟩ := LftVar.closed_iff_exists_ofOpt.mp hw.2.2.2.2.2.2
  rw [← LftVar.monadLift_eq_ofOpt a, ← LftVar.monadLift_eq_ofOpt b] at hv
  cases hv with
  | resLoan he hα hβ hp hc hf =>
      injection he with ha hp' hc' hb hf'
      rw [LftVar.monadLift_inj] at ha hb
      subst ha hb hp' hc' hf'
      refine ⟨⟨by rw [← LftVar.monadLift_eq_ofOpt]; exact .mutBorrow rfl hα (hp rfl) hc,
          Value.WellFormed.mutBorrow_iff.mpr
            ⟨hw.1, hw.2.2.1, hw.2.2.2.1, hw.2.2.2.2.2.1⟩,
          by simp only [Value.noEmptyLifetime]; exact ⟨hne.1, hne.2.2.1, hne.2.2.2.1⟩,
          fun x hx => hsc x (by simp only [Value.allLifetimes, Finset.mem_union] at hx ⊢; tauto)⟩,
        ⟨by rw [← LftVar.monadLift_eq_ofOpt]; exact .mutLoan rfl hβ hf,
          Value.WellFormed.mutLoan_iff.mpr ⟨hw.2.2.2.2.1, hw.2.2.2.2.2.2⟩,
          by simp only [Value.noEmptyLifetime]; exact ⟨hne.2.1, hne.2.2.2.2⟩,
          fun x hx => hsc x (by simp only [Value.allLifetimes, Finset.mem_union] at hx ⊢; tauto)⟩⟩
  | _ => simp only [reduceCtorEq] at *

/-- No declared type is a conditional. -/
private theorem WfDeclTy.not_ifThenElse {D : DeclCtx} {p : Variance} {T_d : TypeDecl}
    {s : SymbolId} {a b : Value} : ¬ WfDeclTy D false p T_d (.ifThenElse s a b) := by
  intro h
  cases h.variance with
  | var _ heq => cases heq
  | lit heq => cases heq
  | tuple heq => cases heq
  | mutBorrow heq => cases heq
  | shrBorrow heq => cases heq
  | mutLoan heq => cases heq
  | resBorrow heq => cases heq
  | resLoan heq => cases heq
  | shrLoanRegular heq => cases heq
  | box heq => cases heq
  | adt heq => cases heq
  | cons heq => cases heq
  | fnPtr heq => cases heq
  | bot heq => cases heq

/-! ### (P-fields-forget) -/

set_option maxHeartbeats 1600000 in
/-- **Instantiating the declaration's forgettability at every polarity** (P-fields-forget):
    under the premises of `ForgettableMixed-Adt` at `ε ≠ ∘` (the forget-marked arguments
    forgettable at `ε`, the guarded ones also in `Γ` by BC's forgettability), every declared
    type of `T_d` reached by the declaration's forgettability outside its give-backs, whose
    guarded variables are guarded parameters, instantiates to a type forgettable at `ε`. A
    declared borrow (RC-17) and a guarded nested argument are instantiated by BC in `Γ`
    (`TypeDecl.declTy_forgettable` at `forgetMix`) and (P-mono). -/
theorem ForgettableMixed.substDeclPol {D : DeclCtx} (hD : D.WellFormed)
    {Δ : LLBCA.TyVarCtx} {Γ : LLBCA.LftCtx} {G : Finset Lifetime} {ε : LLBCA.Polarity}
    {T : String} {T_d : TypeDecl} (hd : D.HasTypeDecl T T_d)
    {αs : List (Option Lifetime)} {τs : List Value}
    (hlen : τs.length = T_d.typeVars.length)
    (hargs : ∀ v ∈ τs, v.WellFormedL D Δ.toBC)
    (hτlc : ∀ v ∈ τs, v.ClosedIn [])
    (hlft : AdtLftForgettable D Γ.toLftCtx T αs)
    (hvars : ∀ j (hj : j < τs.length),
      T_d.forget[j]? = some true → ForgettableMixed D Δ Γ G ε ∅ false τs[j])
    (hbc : ∀ j (hj : j < τs.length), T_d.forget[j]? = some true → Guarded D T_d j →
      Forgettable D Δ.toBC Γ.toLftCtx ∅ false τs[j])
    {ins : Bool} {w : Value}
    (d : Forgettable D T_d.tyVarCtx (T_d.lftCtx (hD.1 T T_d hd).1) ∅ ins w) :
    ∀ {p : Variance}, Variance.covariant ≤ p → WfDeclTy D false p T_d w → GuardCtx D T_d w →
      ForgettableMixed D Δ Γ G ε ∅ ins (w.substDecl T_d (αs.map LftVar.ofOpt) τs) := by
  have hnd := (hD.1 T T_d hd).1.2.2.2.2.1
  have hmixlen : (forgetMix D T_d τs).length = T_d.typeVars.length := by
    rw [forgetMix_length]; exact hlen
  have hmixargs : ∀ v ∈ forgetMix D T_d τs, v.WellFormedL D Δ.toBC := by
    intro v hv
    rcases forgetMix_mem hv with h | rfl
    · exact hargs v h
    · exact Value.WellFormedL.tuple_iff.mpr (by simp)
  have hmixlc : ∀ v ∈ forgetMix D T_d τs, v.ClosedIn [] := by
    intro v hv
    rcases forgetMix_mem hv with h | rfl
    · exact hτlc v h
    · simp [Value.ClosedIn, Values.LC_iff]
  have hmixf := forgetMix_forget (Δ := Δ.toBC) (Γ := Γ.toLftCtx) (T_d := T_d) hbc
  /- A declared type whose guarded variables are guarded parameters is forgettable at `ε` as soon
     as it is by the declaration: BC's instantiation at `forgetMix`, then (P-mono). -/
  have hBC : ∀ {ins' : Bool} {w' : Value} {p' : Variance}, Variance.covariant ≤ p' →
      WfDeclTy D false p' T_d w' →
      (∀ a, GuardedTyVar D true w' a → ∀ j (hj : j < T_d.typeVars.length),
        (T_d.typeVars[j]).name = a → Guarded D T_d j) →
      Forgettable D T_d.tyVarCtx (T_d.lftCtx (hD.1 T T_d hd).1) ∅ ins' w' →
      Forgettable D Δ.toBC Γ.toLftCtx ∅ ins' (w'.substDecl T_d (αs.map LftVar.ofOpt) τs) := by
    intro ins' w' p' hp' hw' hg' hd'
    rw [substDecl_forgetMix hlen hg']
    exact TypeDecl.declTy_forgettable hD hd hmixlen hmixargs hmixlc hlft hmixf hp' hw' hd'
  intro p₀
  refine Forgettable.recSub
    (motive_1 := fun _ _ _ _ _ => True)
    (motive_2 := fun _ _ _ _ _ => True)
    (motive_3 := fun Γ' Α ins w _ => Γ' = T_d.lftCtx (hD.1 T T_d hd).1 → Α = ∅ →
      ∀ {p : Variance}, Variance.covariant ≤ p → WfDeclTy D false p T_d w → GuardCtx D T_d w →
        ForgettableMixed D Δ Γ G ε ∅ ins (w.substDecl T_d (αs.map LftVar.ofOpt) τs))
    ?refl ?transRule ?literalValue ?mutBorrow ?shrBorrow ?mutLoan ?shrLoan
    ?resBorrow ?resBorrowActivate ?resBorrowRight
    ?resLoan ?resLoanActivate ?resLoanDeadRight ?shrLoanSubsumed
    ?box ?tuple ?bot
    ?mutLoanDeadLeft ?shrLoanDeadLeft
    ?mutLoanRight ?mutLoanSame ?shrLoanRight ?adt ?cons ?consAdt ?adtStruct ?fnPtr
    ?symbolicElim ?symbolicSubtype ?ifThenElse
    ?covariant ?contravariant ?invariant
    ?fvar ?fbox ?ftuple ?flit ?fmutBorrow ?fshrBorrow
    ?fmutLoan ?fshrLoan ?fresBorrow ?fresLoan ?fadt ?fcons ?fstruct ?fbot ?ffnPtr
    ?fsymbolic ?fifThenElse d rfl rfl (p := p₀)
  case refl => intros; trivial
  case transRule => intros; trivial
  case literalValue => intros; trivial
  case mutBorrow => intros; trivial
  case shrBorrow => intros; trivial
  case mutLoan => intros; trivial
  case shrLoan => intros; trivial
  case resBorrow => intros; trivial
  case resBorrowActivate => intros; trivial
  case resBorrowRight => intros; trivial
  case resLoan => intros; trivial
  case resLoanActivate => intros; trivial
  case resLoanDeadRight => intros; trivial
  case shrLoanSubsumed => intros; trivial
  case box => intros; trivial
  case tuple => intros; trivial
  case bot => intros; trivial
  case mutLoanDeadLeft => intros; trivial
  case shrLoanDeadLeft => intros; trivial
  case mutLoanRight => intros; trivial
  case mutLoanSame => intros; trivial
  case shrLoanRight => intros; trivial
  case adt => intros; trivial
  case cons => intros; trivial
  case consAdt => intros; trivial
  case adtStruct => intros; trivial
  case fnPtr => intros; trivial
  case symbolicElim => intros; trivial
  case symbolicSubtype => intros; trivial
  case ifThenElse => intros; trivial
  case covariant => intros; trivial
  case contravariant => intros; trivial
  case invariant => intros; trivial
  case fvar =>
    intro Γ' Α ins' v nm hv htv hΓ' hΑ p hp hw hg
    subst hv
    simp only [Value.substDecl]
    simp only [TyVarForget, TypeDecl.tyVarCtx, Set.mem_ofPred_eq] at htv
    rcases htv with ⟨i, hi, _, _, _, heq⟩ | ⟨i, hi, hvi, heq⟩
    · exact absurd heq (by simp)
    · injection heq with hname hcap
      subst hname
      have hiρ : i < τs.length := by omega
      rw [TypeDecl.tyArg_getElem hnd hi, List.getElem?_eq_getElem hiρ, Option.getD_some]
      exact (hvars i hiρ hvi).change_indices_pol
  case fbox =>
    intro Γ' Α ins' v τ hv _ ih hΓ' hΑ p hp hw hg
    subst hv
    simp only [Value.substDecl]
    exact .box rfl (ih hΓ' hΑ hp hw.box_inv (fun a h => hg a (.box rfl h)))
  case ftuple =>
    intro Γ' Α ins' v vs hv _ ih hΓ' hΑ p hp hw hg
    subst hv
    simp only [Value.substDecl]
    refine .tuple rfl (fun i hi => ?_)
    simp only [List.length_map] at hi
    simp only [List.getElem_map]
    exact ih i hi hΓ' hΑ hp (hw.tuple_inv i hi) (fun a h => hg a (.tuple rfl hi h))
  case flit =>
    intro Γ' Α ins' v l hv hΓ' hΑ p hp hw hg
    subst hv
    simp only [Value.substDecl]
    exact .lit rfl
  case fmutBorrow =>
    intro Γ' Α ins' v β τp τc hv hsub hfc _ ihc hΓ' hΑ p hp hw hg
    subst hv
    by_cases hpc : τp = τc
    · -- RC-17b: equal endpoints, the give-back is `SubtypeMixed-Refl` at `ε`
      subst hpc
      obtain ⟨-, -, -, -, hwc⟩ := hw.mutBorrow_inv
      have ih' := ihc hΓ' rfl hp hwc (fun a h => hg a h.mutBorrow_of_current)
      simp only [Value.substDecl, TypeDecl.substLftVar_bind]
      exact .mutBorrow rfl (.refl rfl) ih'
    · subst hΓ' hΑ
      exact ForgettableMixed.of_bc_le_any
        (hBC hp hw (fun a h j hj hname => hg a (h.mutBorrow_any hpc) j hj hname)
          (.mutBorrow rfl hsub hfc)) (Ctx.Le.refl _)
  case fshrBorrow =>
    intro Γ' Α ins' v β τ hv hΓ' hΑ p hp hw hg
    subst hv
    simp only [Value.substDecl, TypeDecl.substLftVar_bind]
    exact .shrBorrow rfl
  case fmutLoan =>
    intro Γ' Α ins' v β τ hv _ hcond ih hΓ' hΑ p hp hw hg
    subst hv
    obtain ⟨-, -, -, -, hw₀⟩ := hw.mutLoan_inv
    have ih' := ih hΓ' hΑ hp hw₀ (fun a h => hg a (.mutLoan rfl h))
    subst hΓ'
    simp only [Value.substDecl, TypeDecl.substLftVar_bind]
    exact .mutLoan rfl ih' (hcond.imp id LftDead.of_lftCtx)
  case fshrLoan =>
    intro Γ' Α ins' v β τ hv _ hcond ih hΓ' hΑ p hp hw hg
    subst hv
    obtain ⟨-, -, -, -, hw₀⟩ := hw.shrLoanRegular_inv
    have ih' := ih hΓ' hΑ hp hw₀ (fun a h => hg a (.shrLoan rfl h))
    subst hΓ' hΑ
    simp only [Value.substDecl, TypeDecl.substLftVar_bind]
    refine .shrLoan rfl ih' ?_
    rcases hcond with h | h | ⟨γ, hγ, _⟩
    · exact .inl h
    · exact .inr (.inl (LftDead.of_lftCtx h))
    · exact absurd hγ (Finset.notMem_empty _)
  case fresBorrow =>
    intro Γ' Α ins' v α β τp τf hv hm ihm hΓ' hΑ p hp hw hg
    subst hv
    by_cases hpf : τp = τf
    · -- RC-17b: equal endpoints, through the mutable borrow `&β mut (τf | τp)`
      subst hpf
      have ih' := ihm hΓ' hΑ hp (WfDeclTy.resBorrow_componentPol hw)
        (fun a h => hg a h.mutBorrow_refl_inv.resBorrow_of_promise)
      simp only [Value.substDecl, TypeDecl.substLftVar_bind] at ih' ⊢
      exact .resBorrow rfl ih'
    · subst hΓ' hΑ
      exact ForgettableMixed.of_bc_le_any
        (hBC hp hw (fun a h j hj hname => hg a (h.resBorrow_any hpf) j hj hname)
          (.resBorrow rfl hm)) (Ctx.Le.refl _)
  case fresLoan =>
    intro Γ' Α ins' v α β τp τc τf hv hm hl ihm ihl hΓ' hΑ p hp hw hg
    subst hv
    obtain ⟨hwm, hwl⟩ := WfDeclTy.resLoan_parts hw
    have hl' := ihl hΓ' hΑ hp hwl (fun a h => hg a (.resLoanFuture rfl h.mutLoan_inv))
    subst hΓ' hΑ
    have hm' : ForgettableMixed D Δ Γ G ε ∅ ins'
        ((Value.mutBorrow α τp τc).substDecl T_d (αs.map LftVar.ofOpt) τs) := by
      by_cases hpc : τp = τc
      · -- RC-17b: equal endpoints, through the mutable borrow `&α mut (τc | τc)`
        subst hpc
        exact ihm rfl rfl hp hwm (fun a h => hg a h.mutBorrow_refl_inv.resLoan_of_current)
      · exact ForgettableMixed.of_bc_le_any
          (hBC hp hwm (fun a h j hj hname => hg a (h.mutBorrow_inv.elim
            (fun h => .resLoanPromise rfl hpc h) (fun h => .resLoanCurrent rfl hpc h)) j hj hname)
            hm)
          (Ctx.Le.refl _)
    simp only [Value.substDecl, TypeDecl.substLftVar_bind] at hm' hl' ⊢
    exact .resLoan rfl hm' hl'
  case fadt =>
    intro Γ' Α ins' v U U_d cs gs hv hdU hlenα hlenτ hlftU hargsU ih hΓ' hΑ p hp hw hg
    subst hv hΓ' hΑ
    obtain ⟨-, hcs, -, hwg⟩ := hw.adt_inv hdU
    have hcs' : ∀ i (hi : i < cs.length), ∃ l, ∃ hl : l < T_d.lifetimes.length,
        cs[i] = some (T_d.lifetimes[l]).name ∧
          p.compose (U_d.lftVariance i) ≤ (T_d.lifetimes[l]).variance := by
      intro i hi
      obtain ⟨l, hl, heq, hle⟩ := hcs i (by simpa using hi)
      refine ⟨l, hl, LftVar.ofOpt_inj.mp ?_, hle⟩
      simpa only [List.getElem_map, LftVar.monadLift_eq_ofOpt] using heq
    have hpU : ∀ j (hj : j < gs.length), U_d.forget[j]? = some true →
        Variance.covariant ≤ p.compose (U_d.tyVarVariance j) := by
      intro j hj hf
      have hjU : j < U_d.typeVars.length := by omega
      have hnc := (hD.1 U U_d hdU).2.2.2.2.2.2 j hjU hf
      rw [TypeDecl.tyVarVariance_getElem hjU]
      cases p with
      | covariant =>
          cases hq : (U_d.typeVars[j]).variance with
          | covariant => exact Variance.le_refl
          | contravariant => exact absurd hq hnc
          | invariant => exact Variance.le_invariant
      | contravariant => exact absurd hp (by simp [LE.le, Variance.Le])
      | invariant => exact Variance.le_invariant
    simp only [Value.substDecl, TypeDecl.map_substLftVar_ofOpt]
    refine .adt rfl hdU (by simpa only [List.length_map] using hlenα)
      (by simpa only [List.length_map] using hlenτ) ?_ (fun j hj hf => ?_)
      (fun j hj _ hf hgU => ?_)
    · exact AdtLftForgettable.of_declTy hD hd hlft hdU hp hcs' hlftU
    · simp only [List.length_map] at hj
      simp only [List.getElem_map]
      exact ih j hj hf rfl rfl (hpU j hj hf) (hwg j hj) (fun a h => hg a (.adtArg rfl hj h))
    · simp only [List.length_map] at hj
      simp only [List.getElem_map]
      obtain ⟨C, hC, φ, hφ, hjU, hgφ⟩ := hgU
      exact hBC (hpU j hj hf) (hwg j hj)
        (fun a h j' hj' hname => hg a (.adtGuarded rfl hj hdU hC hφ hjU hgφ h) j' hj' hname)
        (hargsU j hj hf)
  case fcons =>
    intro Γ' Α ins' v U U_d n gs ws hv hdU hlenτ hn hlenυ _ ih hΓ' hΑ p hp hw hg
    subst hv
    have hwc := hw.cons_inv
    simp only [Value.substDecl]
    refine .cons rfl hdU (by simpa only [List.length_map] using hlenτ) hn
      (by simpa only [List.length_map] using hlenυ) (fun k hk => ?_)
    simp only [List.length_map] at hk
    simp only [List.getElem_map]
    exact ih k hk hΓ' hΑ hp (hwc.2 k hk) (fun a h => hg a (.cons rfl hk h))
  case fstruct =>
    intro Γ' Α ins' v U U_d cs gs τf hv hdU hlenα hlenτ hone hτf _ ih hΓ' hΑ p hp hw hg
    subst hv hτf
    simp only [Value.substDecl, TypeDecl.map_substLftVar_ofOpt]
    refine .struct rfl hdU (by simpa only [List.length_map] using hlenα)
      (by simpa only [List.length_map] using hlenτ) hone
      (TypeDecl.fieldTypes_substDecl hD hdU (le_of_eq hlenτ)).symm (fun k hk => ?_)
    simp only [List.length_map] at hk
    simp only [List.getElem_map]
    exact ih k hk hΓ' hΑ hp (WfDeclTy.fieldType_false hD hdU hw hk)
      (fun a h => hg a (LLBCA.GuardedTyVar.of_fieldTypes hD hdU (le_of_eq hlenτ) hk h))
  case fbot =>
    intro Γ' Α ins' v τ hv hΓ' hΑ p hp hw hg
    subst hv
    simp only [Value.substDecl]
    exact .bot rfl
  case ffnPtr =>
    intro Γ' Α ins' v n C vs τ hv hΓ' hΑ p hp hw hg
    subst hv
    simp only [Value.substDecl]
    exact .fnPtr rfl
  case fsymbolic =>
    intro Γ' Α ins' v s l hv hΓ' hΑ p hp hw hg
    subst hv
    simp only [Value.substDecl]
    exact .symbolic rfl
  case fifThenElse =>
    intro Γ' Α ins' v τ₀ τ₁ s hv _ _ _ _ hΓ' hΑ p hp hw hg
    subst hv
    exact absurd hw WfDeclTy.not_ifThenElse

/-- **(P-fields-forget)**: the instantiated fields of an ADT whose `ForgettableMixed-Adt`
    premises hold at `ε ≠ ∘` (`hbc` is the RC-16b premise, read at such an `ε`) are forgettable
    at `ε` outside an indirection. -/
theorem TypeDecl.fieldTypes_forgettableMixedPol {D : DeclCtx} (hD : D.WellFormed)
    {Δ : LLBCA.TyVarCtx} {Γ : LLBCA.LftCtx} {G : Finset Lifetime} {ε : LLBCA.Polarity}
    {T : String} {T_d : TypeDecl} {αs : List (Option Lifetime)} {τs : List Value}
    (hd : D.HasTypeDecl T T_d)
    (hlen : τs.length = T_d.typeVars.length)
    (hargs : ∀ v ∈ τs, v.WellFormedL D Δ.toBC)
    (hτlc : ∀ v ∈ τs, v.ClosedIn [])
    (hlft : AdtLftForgettable D Γ.toLftCtx T αs)
    (hvars : ∀ j (hj : j < τs.length),
      T_d.forget[j]? = some true → ForgettableMixed D Δ Γ G ε ∅ false τs[j])
    (hbc : ∀ j (hj : j < τs.length), T_d.forget[j]? = some true → Guarded D T_d j →
      Forgettable D Δ.toBC Γ.toLftCtx ∅ false τs[j])
    (n : Nat) {τ : Value} (hτ : τ ∈ T_d.fieldTypes n αs τs) :
    ForgettableMixed D Δ Γ G ε ∅ false τ := by
  obtain ⟨f, hf, rfl⟩ := List.mem_map.mp hτ
  have hctor : T_d.ctor n ∈ T_d.constructors := by
    simp only [TypeDecl.ctor] at hf ⊢
    cases hn : T_d.constructors[n]? with
    | none => rw [hn] at hf; simp at hf
    | some Ctor => simpa using List.mem_of_getElem? hn
  have hdecl : Forgettable D T_d.tyVarCtx (T_d.lftCtx (hD.1 T T_d hd).1) ∅ false f :=
    (hD.1 T T_d hd).2.2.2.2.2.1 _ hctor f hf
  have hwf : WfDeclTy D false .covariant T_d f :=
    ⟨hD.ctor_wfVariance hd n hf, hD.ctor_wellFormed hd n hf, hD.ctor_noEmptyLifetime hd n hf,
      hD.ctor_lftScoped hd n hf⟩
  exact ForgettableMixed.substDeclPol hD hd hlen hargs hτlc hlft hvars hbc hdecl Variance.le_refl
    hwf (fun a h j hj hname => ⟨T_d.ctor n, hctor, f, hf, hj, hname ▸ h⟩)

end BorrowCheck.BC

end
