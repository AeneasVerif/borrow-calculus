/-
  BorrowCheck.BC.Proofs.StrongEnd.SubstDecl — instantiation commutes with
  lifetime ending.

  Part of the strong-ending development (see `StrongEnd/Transport.lean`).
-/
module

public import BorrowCheck.BC.Proofs.Reorganization

@[expose] public section

namespace BorrowCheck.BC

/-! ### Instantiation commutes with lifetime ending

`endLftArgs` is the pointwise `endLifetime`, and `TypeDecl.lftArg` is a total
lookup whose default is the empty lifetime, which `endLifetime` fixes. So
instantiating a declared type and *then* ending `Alpha` gives exactly the same
result as ending the arguments first — which is what `End-Adt`/`End-Cons` do. -/

private theorem TypeDecl.lftArg_endLftArgs {T_d : TypeDecl} {Alpha : Finset Lifetime}
    {αs : List (Option Lifetime)} {α : Lifetime} :
    endLifetime Alpha (T_d.lftArg αs α) =
      T_d.lftArg (endLftArgs Alpha αs) α :=
  TypeDecl.lftArg_map (f := endLifetime Alpha) (by simp [endLifetime, LftMem])

/-- Entailment of an ADT's declared lifetime constraints survives ending a
    group of lifetimes. -/
theorem AdtLftForgettable.endLifetimes {D : DeclCtx} {Γ Γ' : LftCtx}
    {Alpha : Finset Lifetime} {T : String} {αs : List (Option Lifetime)}
    (h : AdtLftForgettable D Γ T αs) (hctx : EndCtx Γ Γ' Alpha) :
    AdtLftForgettable D Γ' T (endLftArgs Alpha αs) := by
  obtain ⟨T_d, hd, αs', _, hcomp, hcons⟩ := h
  refine ⟨T_d, hd, endLftArgs Alpha αs',
    by simpa only [endLftArgs_eq_map, List.length_map],
    fun i hi => ?_, fun c hc => ?_⟩
  · simp only [endLftArgs_eq_map, List.getElem_map]
    simp only [endLftArgs_eq_map, List.length_map] at hi
    exact hctx.lftComp (hcomp i hi)
  · simpa only [← TypeDecl.lftArg_endLftArgs] using hctx.lftLe (hcons c hc)

/-- Instantiating a *declared* type commutes with ending `Alpha`: the lifetime
    arguments are ended pointwise and the type arguments are ended by the
    hypothesis. -/
private theorem Value.substDecl_endLifetimes {Δ : TyVarCtx} {T_d : TypeDecl}
    {Alpha : Finset Lifetime}
    {αs : List (Option Lifetime)} {τs τs' : List Value}
    (hok : SubstWfOk D T_d Δ τs τs')
    (hlen : τs.length = τs'.length)
    (hends : ∀ j (hj : j < τs.length),
      Value.EndLifetimes D Alpha τs[j] (τs'[j]'(by omega))) :
    ∀ τ : Value, τ.WellFormed D T_d.boundTyVarCtx →
      Value.EndLifetimes D Alpha (τ.substDecl T_d αs τs)
        (τ.substDecl T_d (endLftArgs Alpha αs) τs') := by
  have hopt : ∀ {a : Option Lifetime},
      a.bind (T_d.lftArg (endLftArgs Alpha αs)) =
        endLifetime Alpha (a.bind (T_d.lftArg αs)) := by
    intro a
    cases a with
    | none => simp [endLifetime, LftMem]
    | some β => exact TypeDecl.lftArg_endLftArgs.symm
  have hlist : ∀ vs : List Value,
      (∀ v ∈ vs, v.WellFormed D T_d.boundTyVarCtx →
        Value.EndLifetimes D Alpha (v.substDecl T_d αs τs)
        (v.substDecl T_d (endLftArgs Alpha αs) τs')) →
      (∀ v ∈ vs, v.WellFormed D T_d.boundTyVarCtx) →
      (∀ i (hi : i < (vs.map (Value.substDecl T_d αs τs)).length),
        Value.EndLifetimes D Alpha (vs.map (Value.substDecl T_d αs τs))[i]
          ((vs.map (Value.substDecl T_d (endLftArgs Alpha αs) τs'))[i]'(by
            simpa using hi))) := by
    intro vs ih hwf i hi
    simp only [List.getElem_map]
    exact ih _ (List.getElem_mem (by simpa using hi))
      (hwf _ (List.getElem_mem (by simpa using hi)))
  have hτ : τs.map Value.shape = τs'.map Value.shape := by
    refine List.ext_getElem (by simpa using hlen) ?_
    intro j hj _
    simp only [List.getElem_map]
    exact (hends j (by simpa using hj)).shape.symm
  refine Value.induct ?cLit ?cVar ?cTuple ?cMutBorrow ?cShrBorrow ?cMutLoan
    ?cShrLoan ?cBox ?cAdt ?cCons ?cBot
  case cLit =>
      intro _ _
      simp only [Value.substDecl]
      exact .lit rfl rfl
  case cBot =>
      -- `End-Bottom` accepts any compatible annotation, and the two
      -- instantiations of a well-formed declared type are compatible
      intro τ_b _ hwf
      simp only [Value.substDecl]
      exact .bot rfl rfl (Value.compat_substDecl hok
        (Value.WellFormed.bot_iff.mp hwf)
        (Value.WellFormed.arityOk (Value.WellFormed.bot_iff.mp hwf)))
  case cVar =>
      intro a _
      simp only [Value.substDecl, TypeDecl.tyArg]
      split
      · rename_i j _
        by_cases hj : j < τs.length
        · rw [List.getElem?_eq_getElem hj,
            List.getElem?_eq_getElem (show j < τs'.length by omega)]
          exact hends j hj
        · have hge : τs.length ≤ j := by omega
          rw [List.getElem?_eq_none hge,
            List.getElem?_eq_none (show τs'.length ≤ j by omega)]
          exact .var rfl rfl
      · exact .var rfl rfl
  case cTuple =>
      intro vs ih hwf
      simp only [Value.substDecl]
      exact .tuple rfl rfl (by simp)
        (hlist vs ih (Value.WellFormed.tuple_iff.mp hwf))
  case cMutBorrow =>
      intro a τ_p τ_c ihp ihc hwf
      have hw := Value.WellFormed.mutBorrow_iff.mp hwf
      simp only [Value.substDecl]
      rw [hopt]
      by_cases hmem : LftMem (a.bind (T_d.lftArg αs)) Alpha
      · exact .mutBorrowDead rfl (by rw [endLifetime, if_pos hmem]) hmem
          (ihp hw.2.1) (ihc hw.2.2)
      · exact .mutBorrowLive rfl (by rw [endLifetime, if_neg hmem]) hmem
          (ihp hw.2.1) (ihc hw.2.2)
  case cShrBorrow =>
      intro a τ ih hwf
      have hw := Value.WellFormed.shrBorrow_iff.mp hwf
      simp only [Value.substDecl]
      rw [hopt]
      by_cases hmem : LftMem (a.bind (T_d.lftArg αs)) Alpha
      · exact .shrBorrowDead rfl (by rw [endLifetime, if_pos hmem]) hmem (ih hw)
      · exact .shrBorrowLive rfl (by rw [endLifetime, if_neg hmem]) hmem (ih hw)
  case cMutLoan =>
      intro a τ ih hwf
      have hw := Value.WellFormed.mutLoan_iff.mp hwf
      simp only [Value.substDecl]
      rw [hopt]
      by_cases hmem : LftMem (a.bind (T_d.lftArg αs)) Alpha
      · exact .mutLoanDead rfl (by rw [endLifetime, if_pos hmem]) hmem (ih hw)
      · exact .mutLoanLive rfl (by rw [endLifetime, if_neg hmem]) hmem (ih hw)
  case cShrLoan =>
      intro a τ ih hwf
      have hw := Value.WellFormed.shrLoan_iff.mp hwf
      simp only [Value.substDecl]
      rw [hopt]
      by_cases hmem : LftMem (a.bind (T_d.lftArg αs)) Alpha
      · exact .shrLoanDead rfl (by rw [endLifetime, if_pos hmem]) hmem (ih hw)
      · exact .shrLoanLive rfl (by rw [endLifetime, if_neg hmem]) hmem (ih hw)
  case cBox =>
      intro τ ih hwf
      simp only [Value.substDecl]
      exact .box rfl rfl (ih (Value.WellFormed.box_iff.mp hwf))
  case cAdt =>
      intro T as vs ih hwf
      simp only [Value.substDecl]
      refine .adt rfl ?_ (by simp)
        (hlist vs ih (Value.WellFormed.adt_iff.mp hwf).2)
      simp only [endLftArgs, List.map_map, Value.adt.injEq, true_and,
        and_true]
      apply List.map_congr_left
      intro a _
      simpa only [Function.comp_apply, endLifetime, endLftArgs] using hopt
  case cCons =>
      intro T n as vs υs ihτ ihυ hwf
      have hw := Value.WellFormed.cons_iff.mp hwf
      simp only [Value.substDecl]
      refine .cons rfl ?_ (by simp)
        (hlist vs ihτ (Value.WellFormed.adt_iff.mp hw.1).2) (by simp)
        (hlist υs ihυ hw.2.2)
      simp only [endLftArgs, List.map_map, Value.cons.injEq, true_and,
        and_true]
      apply List.map_congr_left
      intro a _
      simpa only [Function.comp_apply, endLifetime, endLftArgs] using hopt

/-- The instantiated field types of a constructor commute with lifetime
    ending. -/
theorem TypeDecl.fieldTypes_endLifetimes {Δ : TyVarCtx} {T_d : TypeDecl}
    {Alpha : Finset Lifetime} {n : Nat}
    {αs : List (Option Lifetime)} {τs τs' τf : List Value}
    (hctors : T_d.WellFormedCtors D) (hok : SubstWfOk D T_d Δ τs τs')
    (hlen : τs.length = τs'.length)
    (hends : ∀ j (hj : j < τs.length),
      Value.EndLifetimes D Alpha τs[j] (τs'[j]'(by omega)))
    (h : T_d.fieldTypes n αs τs = τf) :
    ∃ _hlenf : τf.length = (T_d.fieldTypes n (endLftArgs Alpha αs) τs').length,
      ∀ k (hk : k < τf.length),
        Value.EndLifetimes D Alpha τf[k]
          ((T_d.fieldTypes n (endLftArgs Alpha αs) τs')[k]'(by omega)) := by
  subst h
  simp only [TypeDecl.fieldTypes]
  refine ⟨by simp, fun k hk => ?_⟩
  have hk' : k < (T_d.ctor n).fields.length := by simpa using hk
  have hmemC : T_d.ctor n ∈ T_d.constructors := by
    simp only [TypeDecl.ctor] at hk' ⊢
    cases hn : T_d.constructors[n]? with
    | none => rw [hn] at hk'; simp at hk'
    | some C => simpa using List.mem_of_getElem? hn
  simp only [List.getElem_map]
  exact Value.substDecl_endLifetimes hok hlen hends _ (hctors _ hmemC k hk')

end BorrowCheck.BC

end
