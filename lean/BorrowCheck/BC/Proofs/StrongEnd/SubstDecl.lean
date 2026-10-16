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

`endLftArgs` is the pointwise `LftCtx.endLft`, and `TypeDecl.lftArg` is a total
lookup whose default is the empty lifetime, which `LftCtx.endLft` fixes. So
ending an instantiated declared type can reach the instantiation of the ended
arguments. Constructor layout arguments are compared
by compatibility rather than semantically ended. -/

private theorem TypeDecl.lftArg_endLftArgs {T_d : TypeDecl} {Γ : LftCtx}
    {αs : List (Option Lifetime)} {α : Lifetime} :
    LftCtx.endLft Γ (T_d.lftArg αs α) =
      T_d.lftArg (endLftArgs Γ αs) α :=
  TypeDecl.lftArg_map (f := LftCtx.endLft Γ) (LftCtx.endLft_none Γ)

/-- Instantiating an optional free lifetime at the ended arguments ends the
    instantiated lifetime. -/
private theorem TypeDecl.bind_lftArg_endLftArgs {T_d : TypeDecl} {Γ : LftCtx}
    {αs : List (Option Lifetime)} (b : Option Lifetime) :
    b.bind (T_d.lftArg (endLftArgs Γ αs)) = LftCtx.endLft Γ (b.bind (T_d.lftArg αs)) := by
  rcases b with _ | x
  · simp only [Option.bind_none, LftCtx.endLft_none]
  · exact TypeDecl.lftArg_endLftArgs.symm

/-- Entailment of an ADT's declared lifetime constraints survives normalization. -/
theorem AdtLftForgettable.endLifetimes {D : DeclCtx} {Γ Γ' : LftCtx}
    {Ξ : LftCtx} {T : String} {αs : List (Option Lifetime)}
    (h : AdtLftForgettable D Γ T αs) (hctx : EndCtx Γ Γ' Ξ) :
    AdtLftForgettable D Γ' T (endLftArgs Ξ αs) := by
  obtain ⟨T_d, hd, αs', _, hcomp, hcons⟩ := h
  refine ⟨T_d, hd, endLftArgs Ξ αs',
    by simpa only [endLftArgs_eq_map, List.length_map],
    fun i hi => ?_, fun c hc => ?_⟩
  · simp only [endLftArgs_eq_map, List.getElem_map]
    simp only [endLftArgs_eq_map, List.length_map] at hi
    exact hctx.lftComp (hcomp i hi)
  · rw [← TypeDecl.lftArg_endLftArgs, ← TypeDecl.lftArg_endLftArgs]
    exact hctx.lftLe (hcons c hc)

/-- Instantiating a declared type commutes with normalization in `Γ`, for every
    instantiation (`αs`, `τs`) and every ending `τs'` of the type arguments. The
    motive only needs the recursive part of well-formedness and closedness (the
    lifetimes the ending rules inspect are free), so it applies to the
    components of function pointers. -/
private theorem Value.substDecl_endLifetimesRec {T_d : TypeDecl} {Γ : LftCtx} :
    ∀ τ : Value, τ.WellFormedL D T_d.boundTyVarCtx → τ.Closed →
      ∀ {Δ : TyVarCtx} {αs : List (Option Lifetime)} {τs τs' : List Value},
        SubstWfOk D T_d Δ τs τs' → (hlen : τs.length = τs'.length) →
        (∀ j (hj : j < τs.length), Value.EndLifetimes D Γ τs[j] (τs'[j]'(by omega))) →
        Value.EndLifetimes D Γ (τ.substDecl T_d (αs.map LftVar.ofOpt) τs)
          (τ.substDecl T_d ((endLftArgs Γ αs).map LftVar.ofOpt) τs') := by
  have hlist : ∀ vs : List Value,
      (∀ v ∈ vs, v.WellFormedL D T_d.boundTyVarCtx → v.Closed →
        ∀ {Δ : TyVarCtx} {αs : List (Option Lifetime)} {τs τs' : List Value},
          SubstWfOk D T_d Δ τs τs' → (hlen : τs.length = τs'.length) →
          (∀ j (hj : j < τs.length), Value.EndLifetimes D Γ τs[j] (τs'[j]'(by omega))) →
          Value.EndLifetimes D Γ (v.substDecl T_d (αs.map LftVar.ofOpt) τs)
            (v.substDecl T_d ((endLftArgs Γ αs).map LftVar.ofOpt) τs')) →
      (∀ v ∈ vs, v.WellFormedL D T_d.boundTyVarCtx) → (∀ v ∈ vs, v.Closed) →
      ∀ {Δ : TyVarCtx} {αs : List (Option Lifetime)} {τs τs' : List Value},
        SubstWfOk D T_d Δ τs τs' → (hlen : τs.length = τs'.length) →
        (∀ j (hj : j < τs.length), Value.EndLifetimes D Γ τs[j] (τs'[j]'(by omega))) →
        ∀ i (hi : i < (vs.map (Value.substDecl T_d (αs.map LftVar.ofOpt) τs)).length),
          Value.EndLifetimes D Γ (vs.map (Value.substDecl T_d (αs.map LftVar.ofOpt) τs))[i]
            ((vs.map (Value.substDecl T_d ((endLftArgs Γ αs).map LftVar.ofOpt) τs'))[i]'(by
              simpa using hi)) := by
    intro vs ih hwf hcl Δ αs τs τs' hok hlen hends i hi
    simp only [List.getElem_map]
    exact ih _ (List.getElem_mem (by simpa using hi))
      (hwf _ (List.getElem_mem (by simpa using hi)))
      (hcl _ (List.getElem_mem (by simpa using hi))) hok hlen hends
  have hargsCl : ∀ (αs : List (Option Lifetime)), ∀ α ∈ αs.map LftVar.ofOpt,
      LftVar.ClosedIn [] α := fun _ _ hα => LftVar.closed_of_mem_map_ofOpt hα
  have hcompat : ∀ {Δ : TyVarCtx} {αs αs' : List (Option Lifetime)} {τs τs' : List Value},
      SubstWfOk D T_d Δ τs τs' → ∀ {τ : Value}, τ.WellFormedL D T_d.boundTyVarCtx → τ.Closed →
        Compat D (τ.substDecl T_d (αs.map LftVar.ofOpt) τs)
          (τ.substDecl T_d (αs'.map LftVar.ofOpt) τs') :=
    fun {_ αs αs' τs τs'} hok τ hw hc => Compat.ofShapeRec
      (Value.WellFormedL.substDecl hok.decls _ _ _ hok.len hok.args hw hw.arityOk)
      (Value.WellFormedL.substDecl hok.decls _ _ _ hok.len' hok.args' hw hw.arityOk)
      (Value.LC_substDecl τ [] _ _ hc (hargsCl αs) (Values.LC_iff.mpr hok.closed))
      (Value.LC_substDecl τ [] _ _ hc (hargsCl αs') (Values.LC_iff.mpr hok.closed'))
      (Value.shape_substDecl hok.shape _)
  have hfree : ∀ {a : Option LftVar}, LftVar.ClosedIn [] a → ∃ b, a = LftVar.ofOpt b :=
    fun h => LftVar.closed_iff_exists_ofOpt.mp h
  refine Value.induct ?cLit ?cVar ?cTuple ?cMutBorrow ?cShrBorrow ?cMutLoan
    ?cShrLoan ?cResLoan ?cResBorrow ?cBox ?cAdt ?cCons ?cBot ?cFnPtr ?cSymbolic ?cIfThenElse
  case cSymbolic =>
      intro s l _ _ Δ αs τs τs' _ _ _
      simp only [Value.substDecl]
      exact .symbolic rfl rfl
  case cIfThenElse =>
      intro s τ₀ τ₁ ih₀ ih₁ hw hc Δ αs τs τs' hok hlen hends
      rw [Value.WellFormedL.ifThenElse_iff] at hw
      simp only [Value.Closed, Value.ClosedIn] at hc
      simp only [Value.substDecl]
      exact .ifThenElse rfl rfl (ih₀ hw.2.1 hc.1 hok hlen hends) (ih₁ hw.2.2 hc.2 hok hlen hends)
  case cResLoan =>
      intro a _ _ b _ ihp ihc ihf hwf hc Δ αs τs τs' hok hlen hends
      have hw := Value.WellFormedL.resLoan_iff.mp hwf
      simp only [Value.Closed, Value.ClosedIn] at hc
      obtain ⟨a', rfl⟩ := hfree hc.1
      obtain ⟨b', rfl⟩ := hfree hc.2.2.2.1
      simp only [Value.substDecl, ← LftVar.monadLift_eq_ofOpt, TypeDecl.substLftVar_bind,
        TypeDecl.bind_lftArg_endLftArgs]
      exact .resLoan rfl rfl rfl rfl
        (ihp hw.2.2.1 hc.2.1 hok hlen hends) (ihc hw.2.2.2.1 hc.2.2.1 hok hlen hends)
        (ihf hw.2.2.2.2 hc.2.2.2.2 hok hlen hends)
  case cResBorrow =>
      intro a _ b _ ihp ihf hwf hc Δ αs τs τs' hok hlen hends
      have hw := Value.WellFormedL.resBorrow_iff.mp hwf
      simp only [Value.Closed, Value.ClosedIn] at hc
      obtain ⟨a', rfl⟩ := hfree hc.1
      obtain ⟨b', rfl⟩ := hfree hc.2.2.1
      simp only [Value.substDecl, ← LftVar.monadLift_eq_ofOpt, TypeDecl.substLftVar_bind,
        TypeDecl.bind_lftArg_endLftArgs]
      exact .resBorrow rfl rfl rfl rfl (ihp hw.2.1 hc.2.1 hok hlen hends)
        (ihf hw.2.2 hc.2.2.2 hok hlen hends)
  case cLit =>
      intro _ _ _ Δ αs τs τs' _ _ _
      simp only [Value.substDecl]
      exact .lit rfl rfl
  case cBot =>
      -- `End-Bottom` accepts any compatible annotation, and the two
      -- instantiations of a well-formed closed declared type are compatible
      intro τ_b _ hwf hc Δ αs τs τs' hok _ _
      simp only [Value.Closed, Value.ClosedIn] at hc
      simp only [Value.substDecl]
      exact .bot rfl rfl (hcompat hok (Value.WellFormedL.bot_iff.mp hwf) hc)
  case cVar =>
      intro a _ _ Δ αs τs τs' _ hlen hends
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
      intro vs ih hwf hc Δ αs τs τs' hok hlen hends
      simp only [Value.Closed, Value.ClosedIn] at hc
      simp only [Value.substDecl]
      exact .tuple rfl rfl (by simp)
        (hlist vs ih (Value.WellFormedL.tuple_iff.mp hwf) (Values.LC_iff.mp hc) hok hlen hends)
  case cFnPtr =>
    -- TODO(port): proof not yet ported to the open-binders rules (function-pointer binders opened at fresh lifetimes).
    sorry
  case cMutBorrow =>
      intro a τ_p τ_c ihp ihc hwf hc Δ αs τs τs' hok hlen hends
      have hw := Value.WellFormedL.mutBorrow_iff.mp hwf
      simp only [Value.Closed, Value.ClosedIn] at hc
      obtain ⟨a', rfl⟩ := hfree hc.1
      simp only [Value.substDecl, TypeDecl.substLftVar_ofOpt, TypeDecl.bind_lftArg_endLftArgs]
      by_cases hmem : LftDead Γ (a'.bind (T_d.lftArg αs))
      · rw [LftCtx.endLft, if_pos hmem]
        exact .mutBorrowDead (by rw [← LftVar.monadLift_eq_ofOpt]) rfl hmem
          (ihp hw.2.1 hc.2.1 hok hlen hends) (ihc hw.2.2 hc.2.2 hok hlen hends)
      · rw [LftCtx.endLft, if_neg hmem, ← LftVar.monadLift_eq_ofOpt]
        exact .mutBorrowLive rfl rfl
          ((LftLiveOpt.of_not_dead hmem).liveNonempty_of_not_dead hmem)
          (ihp hw.2.1 hc.2.1 hok hlen hends) (ihc hw.2.2 hc.2.2 hok hlen hends)
  case cShrBorrow =>
      intro a τ ih hwf hc Δ αs τs τs' hok hlen hends
      have hw := Value.WellFormedL.shrBorrow_iff.mp hwf
      simp only [Value.Closed, Value.ClosedIn] at hc
      obtain ⟨a', rfl⟩ := hfree hc.1
      simp only [Value.substDecl, TypeDecl.substLftVar_ofOpt, TypeDecl.bind_lftArg_endLftArgs]
      by_cases hmem : LftDead Γ (a'.bind (T_d.lftArg αs))
      · rw [LftCtx.endLft, if_pos hmem]
        exact .shrBorrowDead (by rw [← LftVar.monadLift_eq_ofOpt]) rfl hmem
          (ih hw hc.2 hok hlen hends)
      · rw [LftCtx.endLft, if_neg hmem, ← LftVar.monadLift_eq_ofOpt]
        exact .shrBorrowLive rfl rfl
          ((LftLiveOpt.of_not_dead hmem).liveNonempty_of_not_dead hmem)
          (ih hw hc.2 hok hlen hends)
  case cMutLoan =>
      intro a τ ih hwf hc Δ αs τs τs' hok hlen hends
      have hw := Value.WellFormedL.mutLoan_iff.mp hwf
      simp only [Value.Closed, Value.ClosedIn] at hc
      obtain ⟨a', rfl⟩ := hfree hc.1
      simp only [Value.substDecl, TypeDecl.substLftVar_ofOpt, TypeDecl.bind_lftArg_endLftArgs]
      by_cases hmem : LftDead Γ (a'.bind (T_d.lftArg αs))
      · rw [LftCtx.endLft, if_pos hmem]
        exact .mutLoanDead (by rw [← LftVar.monadLift_eq_ofOpt]) rfl hmem
          (ih hw hc.2 hok hlen hends)
      · rw [LftCtx.endLft, if_neg hmem, ← LftVar.monadLift_eq_ofOpt]
        exact .mutLoanLive rfl rfl
          ((LftLiveOpt.of_not_dead hmem).liveNonempty_of_not_dead hmem)
          (ih hw hc.2 hok hlen hends)
  case cShrLoan =>
      intro a τ ih hwf hc Δ αs τs τs' hok hlen hends
      have hw := Value.WellFormedL.shrLoan_iff.mp hwf
      simp only [Value.Closed, Value.ClosedIn] at hc
      obtain ⟨a', rfl⟩ := hfree hc.1
      simp only [Value.substDecl, TypeDecl.substLftVar_ofOpt, TypeDecl.bind_lftArg_endLftArgs]
      by_cases hmem : LftDead Γ (a'.bind (T_d.lftArg αs))
      · rw [LftCtx.endLft, if_pos hmem]
        exact .shrLoanDead (by rw [← LftVar.monadLift_eq_ofOpt]) rfl hmem
          (ih hw hc.2 hok hlen hends)
      · rw [LftCtx.endLft, if_neg hmem, ← LftVar.monadLift_eq_ofOpt]
        exact .shrLoanLive rfl rfl
          ((LftLiveOpt.of_not_dead hmem).liveNonempty_of_not_dead hmem)
          (ih hw hc.2 hok hlen hends)
  case cBox =>
      intro τ ih hwf hc Δ αs τs τs' hok hlen hends
      simp only [Value.Closed, Value.ClosedIn] at hc
      simp only [Value.substDecl]
      exact .box rfl rfl (ih (Value.WellFormedL.box_iff.mp hwf) hc hok hlen hends)
  case cAdt =>
      intro U βs fs ih hwf hc Δ αs τs τs' hok hlen hends
      have hw := (Value.WellFormedL.adt_iff.mp hwf).2
      simp only [Value.Closed, Value.ClosedIn] at hc
      have hβs := LftVar.map_ofOpt_toFree?_of_closed hc.1
      rw [← hβs]
      simp only [Value.substDecl, TypeDecl.map_substLftVar_ofOpt]
      refine .adt rfl rfl (by simp) (fun i hi => ?_) (by simp)
        (hlist fs ih hw (Values.LC_iff.mp hc.2) hok hlen hends)
      simp only [List.getElem_map]
      exact TypeDecl.bind_lftArg_endLftArgs _
  case cCons =>
      intro T n vs υs ihτ ihυ hwf hc Δ αs τs τs' hok hlen hends
      have hw := Value.WellFormedL.cons_iff.mp hwf
      simp only [Value.Closed, Value.ClosedIn] at hc
      simp only [Value.substDecl]
      refine .cons rfl rfl (by simp) ?_ (by simp)
        (hlist υs ihυ hw.2.2 (Values.LC_iff.mp hc.2) hok hlen hends)
      intro j hj
      simp only [List.length_map] at hj
      simp only [List.getElem_map]
      exact hcompat hok (hw.1 _ (List.getElem_mem hj))
        (Values.LC_iff.mp hc.1 _ (List.getElem_mem hj))

/-- Instantiating a *declared* type commutes with normalization in `Γ`: the lifetime
    arguments are ended pointwise and the type arguments are ended by the
    hypothesis. -/
private theorem Value.substDecl_endLifetimes {Δ : TyVarCtx} {T_d : TypeDecl}
    {Γ : LftCtx}
    {αs : List (Option Lifetime)} {τs τs' : List Value}
    (hok : SubstWfOk D T_d Δ τs τs')
    (hlen : τs.length = τs'.length)
    (hends : ∀ j (hj : j < τs.length),
      Value.EndLifetimes D Γ τs[j] (τs'[j]'(by omega))) :
    ∀ τ : Value, τ.WellFormed D T_d.boundTyVarCtx →
      Value.EndLifetimes D Γ (τ.substDecl T_d (αs.map LftVar.ofOpt) τs)
        (τ.substDecl T_d ((endLftArgs Γ αs).map LftVar.ofOpt) τs') :=
  fun τ hw => Value.substDecl_endLifetimesRec τ hw.toL hw.closed hok hlen hends

/-- The instantiated field types of a constructor commute with lifetime
    ending. -/
theorem TypeDecl.fieldTypes_endLifetimes {Δ : TyVarCtx} {T_d : TypeDecl}
    {Γ : LftCtx} {n : Nat}
    {αs : List (Option Lifetime)} {τs τs' τf : List Value}
    (hctors : T_d.WellFormedCtors D) (hok : SubstWfOk D T_d Δ τs τs')
    (hlen : τs.length = τs'.length)
    (hends : ∀ j (hj : j < τs.length),
      Value.EndLifetimes D Γ τs[j] (τs'[j]'(by omega)))
    (h : T_d.fieldTypes n αs τs = τf) :
    ∃ _hlenf : τf.length = (T_d.fieldTypes n (endLftArgs Γ αs) τs').length,
      ∀ k (hk : k < τf.length),
        Value.EndLifetimes D Γ τf[k]
          ((T_d.fieldTypes n (endLftArgs Γ αs) τs')[k]'(by omega)) := by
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
