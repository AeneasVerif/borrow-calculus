/-
  BorrowCheck.BC.Proofs.StrongEnd.SubstDecl — instantiation commutes with
  lifetime ending.

  Part of the strong-ending development (see `StrongEnd/Transport.lean`).
-/
import BorrowCheck.BC.Proofs.Reorganization

namespace BorrowCheck.BC

/-! ### Instantiation commutes with lifetime ending

`endLftArgs` is the pointwise `endLifetime`, and `TypeDecl.lftArg` is a total
lookup whose default is the empty lifetime, which `endLifetime` fixes.  So
instantiating a declared type and *then* ending `Alpha` gives exactly the same
result as ending the arguments first — which is what `End-Adt`/`End-Cons` do. -/

theorem TypeDecl.lftArg_endLftArgs {T_d : TypeDecl} {Alpha : Finset Lifetime}
    {αs : List (Option Lifetime)} {α : Lifetime} :
    endLifetime Alpha (T_d.lftArg αs α) =
      T_d.lftArg (endLftArgs Alpha αs) α :=
  TypeDecl.lftArg_map (f := endLifetime Alpha) (by simp [endLifetime, LftMem])

/-- Entailment of an ADT's declared lifetime constraints survives ending a
    group of lifetimes. -/
theorem AdtLftEntailed.endLifetimes {D : DeclCtx} {Γ Γ' : LftCtx}
    {Alpha : Finset Lifetime} {T : String} {αs : List (Option Lifetime)}
    (h : AdtLftEntailed D Γ T αs) (hctx : EndCtx Γ Γ' Alpha) :
    AdtLftEntailed D Γ' T (endLftArgs Alpha αs) := by
  obtain ⟨αs', hlen, hcomp, hcons⟩ := h
  refine ⟨endLftArgs Alpha αs', by simpa only [endLftArgs_eq_map, List.length_map],
    fun i hi => ?_, fun c hc => ?_⟩
  · simp only [endLftArgs_eq_map, List.getElem_map]
    simp only [endLftArgs_eq_map, List.length_map] at hi
    exact hctx.lftComp (hcomp i hi)
  · simpa only [← TypeDecl.lftArg_endLftArgs] using hctx.lftLe (hcons c hc)

/-- Instantiating a *declared* type commutes with ending `Alpha`: the lifetime
    arguments are ended pointwise and the type arguments are ended by the
    hypothesis. -/
theorem Value.substDecl_endLifetimes {T_d : TypeDecl} {Alpha : Finset Lifetime}
    {αs : List (Option Lifetime)} {τs τs' : List Value}
    (hlen : τs.length = τs'.length)
    (hends : ∀ j (hj : j < τs.length),
      Value.EndLifetimes D Alpha τs[j] (τs'[j]'(by omega))) :
    ∀ τ : Value, Value.EndLifetimes D Alpha (τ.substDecl T_d αs τs)
      (τ.substDecl T_d (endLftArgs Alpha αs) τs') := by
  have hopt : ∀ {a : Option Lifetime},
      a.bind (T_d.lftArg (endLftArgs Alpha αs)) =
        endLifetime Alpha (a.bind (T_d.lftArg αs)) := by
    intro a
    cases a with
    | none => simp [endLifetime, LftMem]
    | some β => exact TypeDecl.lftArg_endLftArgs.symm
  have hlist : ∀ vs : List Value,
      (∀ v ∈ vs, Value.EndLifetimes D Alpha (v.substDecl T_d αs τs)
        (v.substDecl T_d (endLftArgs Alpha αs) τs')) →
      (∀ i (hi : i < (vs.map (Value.substDecl T_d αs τs)).length),
        Value.EndLifetimes D Alpha (vs.map (Value.substDecl T_d αs τs))[i]
          ((vs.map (Value.substDecl T_d (endLftArgs Alpha αs) τs'))[i]'(by
            simpa using hi))) := by
    intro vs ih i hi
    simp only [List.getElem_map]
    exact ih _ (List.getElem_mem (by simpa using hi))
  have hτ : τs.map Value.shape = τs'.map Value.shape := by
    refine List.ext_getElem (by simpa using hlen) ?_
    intro j hj _
    simp only [List.getElem_map]
    exact (hends j (by simpa using hj)).shape.symm
  refine Value.induct ?cLit ?cVar ?cTuple ?cMutBorrow ?cShrBorrow ?cMutLoan
    ?cShrLoan ?cBox ?cAdt ?cCons ?cBot
  case cLit =>
      intro _
      simp only [Value.substDecl]
      exact .lit rfl rfl
  case cBot =>
      -- `End-Bottom` accepts any compatible annotation, and instantiation only
      -- renames lifetimes, so both annotations have the same shape
      intro τ_b _
      simp only [Value.substDecl]
      exact .bot rfl rfl (Compat.ofShape (Value.shape_substDecl hτ τ_b))
  case cVar =>
      intro a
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
      intro vs ih
      simp only [Value.substDecl]
      exact .tuple rfl rfl (by simp)
        (hlist vs ih)
  case cMutBorrow =>
      intro a τ_p τ_c ihp ihc
      simp only [Value.substDecl]
      rw [hopt]
      by_cases hmem : LftMem (a.bind (T_d.lftArg αs)) Alpha
      · exact .mutBorrowDead rfl (by rw [endLifetime, if_pos hmem]) hmem
          ihp ihc
      · exact .mutBorrowLive rfl (by rw [endLifetime, if_neg hmem]) hmem
          ihp ihc
  case cShrBorrow =>
      intro a τ ih
      simp only [Value.substDecl]
      rw [hopt]
      by_cases hmem : LftMem (a.bind (T_d.lftArg αs)) Alpha
      · exact .shrBorrowDead rfl (by rw [endLifetime, if_pos hmem]) hmem ih
      · exact .shrBorrowLive rfl (by rw [endLifetime, if_neg hmem]) hmem ih
  case cMutLoan =>
      intro a τ ih
      simp only [Value.substDecl]
      rw [hopt]
      by_cases hmem : LftMem (a.bind (T_d.lftArg αs)) Alpha
      · exact .mutLoanDead rfl (by rw [endLifetime, if_pos hmem]) hmem ih
      · exact .mutLoanLive rfl (by rw [endLifetime, if_neg hmem]) hmem ih
  case cShrLoan =>
      intro a τ ih
      simp only [Value.substDecl]
      rw [hopt]
      by_cases hmem : LftMem (a.bind (T_d.lftArg αs)) Alpha
      · exact .shrLoanDead rfl (by rw [endLifetime, if_pos hmem]) hmem ih
      · exact .shrLoanLive rfl (by rw [endLifetime, if_neg hmem]) hmem ih
  case cBox =>
      intro τ ih
      simp only [Value.substDecl]
      exact .box rfl rfl ih
  case cAdt =>
      intro T as vs ih
      simp only [Value.substDecl]
      refine .adt rfl ?_ (by simp)
        (hlist vs ih)
      simp only [endLftArgs, List.map_map, Value.adt.injEq, true_and,
        and_true]
      apply List.map_congr_left
      intro a _
      simpa only [Function.comp_apply, endLifetime, endLftArgs] using hopt
  case cCons =>
      intro T n as vs υs ihτ ihυ
      simp only [Value.substDecl]
      refine .cons rfl ?_ (by simp)
        (hlist vs ihτ) (by simp)
        (hlist υs ihυ)
      simp only [endLftArgs, List.map_map, Value.cons.injEq, true_and,
        and_true]
      apply List.map_congr_left
      intro a _
      simpa only [Function.comp_apply, endLifetime, endLftArgs] using hopt

/-- The instantiated field types of a constructor commute with lifetime
    ending. -/
theorem TypeDecl.fieldTypes_endLifetimes {T_d : TypeDecl}
    {Alpha : Finset Lifetime} {n : Nat}
    {αs : List (Option Lifetime)} {τs τs' τf : List Value}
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
  simp only [List.getElem_map]
  exact Value.substDecl_endLifetimes hlen hends _

end BorrowCheck.BC
