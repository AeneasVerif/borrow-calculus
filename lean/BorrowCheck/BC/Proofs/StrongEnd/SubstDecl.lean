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
    {αs : List (Option LftVar)} {α : Lifetime} :
    LftCtx.endLft Γ (T_d.lftArg αs α) =
      T_d.lftArg (endLftArgs Γ αs) α :=
  TypeDecl.lftArg_map (f := LftCtx.endLft Γ) (LftCtx.endLft_none Γ)

private theorem TypeDecl.substLftVar_endLftArgs {T_d : TypeDecl} {Γ : LftCtx}
    {αs : List (Option LftVar)} (a : Option LftVar) :
    T_d.substLftVar (endLftArgs Γ αs) a = LftCtx.endLft Γ (T_d.substLftVar αs a) := by
  match a with
  | none => simp only [TypeDecl.substLftVar, LftCtx.endLft_none]
  | some (.bound b) => simp only [TypeDecl.substLftVar, LftCtx.endLft_bound]
  | some (.free α) =>
      simp only [TypeDecl.substLftVar]
      exact TypeDecl.lftArg_endLftArgs.symm

/-- Entailment of an ADT's declared lifetime constraints survives normalization. -/
theorem AdtLftForgettable.endLifetimes {D : DeclCtx} {Γ Γ' : LftCtx}
    {Ξ : LftCtx} {T : String} {αs : List (Option LftVar)}
    (h : AdtLftForgettable D Γ T αs) (hctx : EndCtx Γ Γ' Ξ) :
    AdtLftForgettable D Γ' T (endLftArgs Ξ αs) := by
  obtain ⟨T_d, hd, αs', _, hcomp, hcons⟩ := h
  refine ⟨T_d, hd, endLftArgs Ξ αs',
    by simpa only [endLftArgs_eq_map, List.length_map],
    fun i hi => ?_, fun c hc => ?_⟩
  · simp only [endLftArgs_eq_map, List.getElem_map]
    simp only [endLftArgs_eq_map, List.length_map] at hi
    exact hctx.lftComp (hcomp i hi)
  · simpa only [← TypeDecl.lftArg_endLftArgs] using hctx.lftLe (hcons c hc)

/-- A bound lifetime is never dead, and shifting bound lifetimes commutes with
    replacing a dead lifetime by `∅`. -/
private theorem ite_dead_map_shift (Γ : LftCtx) (c : Nat) (α : Option LftVar) :
    (if LftDead Γ (α.map (LftVar.shift c)) then none else α.map (LftVar.shift c)) =
      (if LftDead Γ α then none else α).map (LftVar.shift c) := by
  rcases α with _ | (a | ⟨d, i⟩)
  · simp [LftDead.empty]
  · by_cases hd : LftDead Γ (some (LftVar.free a))
    · simp [hd, LftVar.shift]
    · simp [hd, LftVar.shift]
  · have hnd : ∀ b : BoundLft, ¬ LftDead Γ (some (LftVar.bound b)) := fun b hd => by
      cases hd
    have hs : ∃ b : BoundLft, LftVar.shift c (LftVar.bound ⟨d, i⟩) = LftVar.bound b := by
      by_cases hc : c ≤ d
      · exact ⟨⟨d + 1, i⟩, by simp [LftVar.shift, hc]⟩
      · exact ⟨⟨d, i⟩, by simp [LftVar.shift, hc]⟩
    obtain ⟨b, hb⟩ := hs
    simp only [Option.map_some, hb, if_neg (hnd _)]

private theorem lftDead_map_shift {Γ : LftCtx} (c : Nat) {α : Option LftVar} :
    LftDead Γ (α.map (LftVar.shift c)) ↔ LftDead Γ α := by
  rcases α with _ | (a | ⟨d, i⟩)
  · exact Iff.rfl
  · exact Iff.rfl
  · simp only [Option.map_some, LftVar.shift]
    constructor
    · intro hd
      split at hd
      · cases hd
      · cases hd
    · intro hd
      cases hd


/-- `SubstWfOk` survives shifting both argument lists. -/
private theorem SubstWfOk.shiftLft' {T_d : TypeDecl} {Δ : TyVarCtx} {τs τs' : List Value}
    (hok : SubstWfOk D T_d Δ τs τs') (c : Nat) :
    SubstWfOk D T_d Δ (τs.map (Value.shiftLft c)) (τs'.map (Value.shiftLft c)) := by
  refine ⟨hok.decls, by simpa using hok.len, by simpa using hok.len', ?_, ?_, ?_⟩
  · intro v hv
    obtain ⟨u, hu, rfl⟩ := List.mem_map.mp hv
    exact Value.WellFormedL.shiftLft hok.decls u c (hok.args u hu)
  · intro v hv
    obtain ⟨u, hu, rfl⟩ := List.mem_map.mp hv
    exact Value.WellFormedL.shiftLft hok.decls u c (hok.args' u hu)
  · simp only [List.map_map, Function.comp_def, Value.shape_shiftLft]
    simpa only [List.map_map, Function.comp_def] using hok.shape

/-- Ending lifetime arguments commutes with shifting them under a binder. -/
private theorem endLftArgs_map_shift (Γ : LftCtx) (αs : List (Option LftVar)) :
    endLftArgs Γ (αs.map (·.map (LftVar.shift 0))) =
      (endLftArgs Γ αs).map (·.map (LftVar.shift 0)) := by
  simp only [endLftArgs, List.map_map]
  refine List.map_congr_left (fun α _ => ?_)
  exact ite_dead_map_shift Γ 0 α

/-- Instantiating a declared type commutes with normalization in `Γ`, for every
    instantiation (`αs`, `τs`) and every ending `τs'` of the type arguments. The
    motive only needs the recursive part of well-formedness, so it applies to the
    components of function pointers, which are instantiated at shifted arguments. -/
private theorem Value.substDecl_endLifetimesRec {T_d : TypeDecl} {Γ : LftCtx} :
    ∀ τ : Value, τ.WellFormedL D T_d.boundTyVarCtx →
      ∀ {Δ : TyVarCtx} {αs : List (Option LftVar)} {τs τs' : List Value},
        SubstWfOk D T_d Δ τs τs' → (hlen : τs.length = τs'.length) →
        (∀ j (hj : j < τs.length), Value.EndLifetimes D Γ τs[j] (τs'[j]'(by omega))) →
        Value.EndLifetimes D Γ (τ.substDecl T_d αs τs)
          (τ.substDecl T_d (endLftArgs Γ αs) τs') := by
  have hopt : ∀ {αs : List (Option LftVar)} {a : Option LftVar},
      T_d.substLftVar (endLftArgs Γ αs) a = LftCtx.endLft Γ (T_d.substLftVar αs a) :=
    fun {_ a} => TypeDecl.substLftVar_endLftArgs a
  have hlist : ∀ vs : List Value,
      (∀ v ∈ vs, v.WellFormedL D T_d.boundTyVarCtx →
        ∀ {Δ : TyVarCtx} {αs : List (Option LftVar)} {τs τs' : List Value},
          SubstWfOk D T_d Δ τs τs' → (hlen : τs.length = τs'.length) →
          (∀ j (hj : j < τs.length), Value.EndLifetimes D Γ τs[j] (τs'[j]'(by omega))) →
          Value.EndLifetimes D Γ (v.substDecl T_d αs τs)
            (v.substDecl T_d (endLftArgs Γ αs) τs')) →
      (∀ v ∈ vs, v.WellFormedL D T_d.boundTyVarCtx) →
      ∀ {Δ : TyVarCtx} {αs : List (Option LftVar)} {τs τs' : List Value},
        SubstWfOk D T_d Δ τs τs' → (hlen : τs.length = τs'.length) →
        (∀ j (hj : j < τs.length), Value.EndLifetimes D Γ τs[j] (τs'[j]'(by omega))) →
        ∀ i (hi : i < (vs.map (Value.substDecl T_d αs τs)).length),
          Value.EndLifetimes D Γ (vs.map (Value.substDecl T_d αs τs))[i]
            ((vs.map (Value.substDecl T_d (endLftArgs Γ αs) τs'))[i]'(by
              simpa using hi)) := by
    intro vs ih hwf Δ αs τs τs' hok hlen hends i hi
    simp only [List.getElem_map]
    exact ih _ (List.getElem_mem (by simpa using hi))
      (hwf _ (List.getElem_mem (by simpa using hi))) hok hlen hends
  have hcompat : ∀ {Δ : TyVarCtx} {αs αs' : List (Option LftVar)} {τs τs' : List Value},
      SubstWfOk D T_d Δ τs τs' → ∀ {τ : Value}, τ.WellFormedL D T_d.boundTyVarCtx →
        Compat D (τ.substDecl T_d αs τs) (τ.substDecl T_d αs' τs') :=
    fun hok _ hw => Compat.ofShapeRec
      (Value.WellFormedL.substDecl hok.decls _ _ _ hok.len hok.args hw hw.arityOk)
      (Value.WellFormedL.substDecl hok.decls _ _ _ hok.len' hok.args' hw hw.arityOk)
      (Value.shape_substDecl hok.shape _)
  refine Value.induct ?cLit ?cVar ?cTuple ?cMutBorrow ?cShrBorrow ?cMutLoan
    ?cShrLoan ?cResLoan ?cResBorrow ?cBox ?cAdt ?cCons ?cBot ?cFnPtr ?cSymbolic ?cIfThenElse
  case cSymbolic =>
      intro s l _ Δ αs τs τs' _ _ _
      simp only [Value.substDecl]
      exact .symbolic rfl rfl
  case cIfThenElse =>
      intro s τ₀ τ₁ ih₀ ih₁ hw Δ αs τs τs' hok hlen hends
      rw [Value.WellFormedL.ifThenElse_iff] at hw
      simp only [Value.substDecl]
      exact .ifThenElse rfl rfl (ih₀ hw.2.1 hok hlen hends) (ih₁ hw.2.2 hok hlen hends)
  case cResLoan =>
      intro _ _ _ _ _ ihp ihc ihf hwf Δ αs τs τs' hok hlen hends
      have hw := Value.WellFormedL.resLoan_iff.mp hwf
      simp only [Value.substDecl]
      exact .resLoan rfl rfl hopt hopt
        (ihp hw.2.2.1 hok hlen hends) (ihc hw.2.2.2.1 hok hlen hends)
        (ihf hw.2.2.2.2 hok hlen hends)
  case cResBorrow =>
      intro _ _ _ _ ihp ihf hwf Δ αs τs τs' hok hlen hends
      have hw := Value.WellFormedL.resBorrow_iff.mp hwf
      simp only [Value.substDecl]
      exact .resBorrow rfl rfl hopt hopt (ihp hw.2.1 hok hlen hends)
        (ihf hw.2.2 hok hlen hends)
  case cLit =>
      intro _ _ Δ αs τs τs' _ _ _
      simp only [Value.substDecl]
      exact .lit rfl rfl
  case cBot =>
      -- `End-Bottom` accepts any compatible annotation, and the two
      -- instantiations of a well-formed declared type are compatible
      intro τ_b _ hwf Δ αs τs τs' hok _ _
      simp only [Value.substDecl]
      exact .bot rfl rfl (hcompat hok (Value.WellFormedL.bot_iff.mp hwf))
  case cVar =>
      intro a _ Δ αs τs τs' _ hlen hends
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
      intro vs ih hwf Δ αs τs τs' hok hlen hends
      simp only [Value.substDecl]
      exact .tuple rfl rfl (by simp)
        (hlist vs ih (Value.WellFormedL.tuple_iff.mp hwf) hok hlen hends)
  case cFnPtr =>
    -- TODO(port): proof not yet ported to the open-binders rules (function-pointer binders opened at fresh lifetimes).
    sorry
  case cMutBorrow =>
      intro a τ_p τ_c ihp ihc hwf Δ αs τs τs' hok hlen hends
      have hw := Value.WellFormedL.mutBorrow_iff.mp hwf
      simp only [Value.substDecl]
      rw [hopt]
      by_cases hmem : LftDead Γ (T_d.substLftVar αs a)
      · exact .mutBorrowDead rfl (by rw [LftCtx.endLft, if_pos hmem]) hmem
          (ihp hw.2.1 hok hlen hends) (ihc hw.2.2 hok hlen hends)
      · -- TODO(port): proof not yet ported to the open-binders rules (function-pointer binders opened at fresh lifetimes).
        sorry
  case cShrBorrow =>
      intro a τ ih hwf Δ αs τs τs' hok hlen hends
      have hw := Value.WellFormedL.shrBorrow_iff.mp hwf
      simp only [Value.substDecl]
      rw [hopt]
      by_cases hmem : LftDead Γ (T_d.substLftVar αs a)
      · exact .shrBorrowDead rfl (by rw [LftCtx.endLft, if_pos hmem]) hmem (ih hw hok hlen hends)
      · -- TODO(port): proof not yet ported to the open-binders rules (function-pointer binders opened at fresh lifetimes).
        sorry
  case cMutLoan =>
      intro a τ ih hwf Δ αs τs τs' hok hlen hends
      have hw := Value.WellFormedL.mutLoan_iff.mp hwf
      simp only [Value.substDecl]
      rw [hopt]
      by_cases hmem : LftDead Γ (T_d.substLftVar αs a)
      · exact .mutLoanDead rfl (by rw [LftCtx.endLft, if_pos hmem]) hmem (ih hw hok hlen hends)
      · -- TODO(port): proof not yet ported to the open-binders rules (function-pointer binders opened at fresh lifetimes).
        sorry
  case cShrLoan =>
      intro a τ ih hwf Δ αs τs τs' hok hlen hends
      have hw := Value.WellFormedL.shrLoan_iff.mp hwf
      simp only [Value.substDecl]
      rw [hopt]
      by_cases hmem : LftDead Γ (T_d.substLftVar αs a)
      · exact .shrLoanDead rfl (by rw [LftCtx.endLft, if_pos hmem]) hmem (ih hw hok hlen hends)
      · -- TODO(port): proof not yet ported to the open-binders rules (function-pointer binders opened at fresh lifetimes).
        sorry
  case cBox =>
      intro τ ih hwf Δ αs τs τs' hok hlen hends
      simp only [Value.substDecl]
      exact .box rfl rfl (ih (Value.WellFormedL.box_iff.mp hwf) hok hlen hends)
  case cAdt =>
    -- TODO(port): proof not yet ported to the open-binders rules (function-pointer binders opened at fresh lifetimes).
    sorry
  case cCons =>
      intro T n vs υs ihτ ihυ hwf Δ αs τs τs' hok hlen hends
      have hw := Value.WellFormedL.cons_iff.mp hwf
      simp only [Value.substDecl]
      refine .cons rfl rfl (by simp) ?_ (by simp) (hlist υs ihυ hw.2.2 hok hlen hends)
      intro j hj
      simp only [List.length_map] at hj
      simp only [List.getElem_map]
      exact hcompat hok (hw.1 _ (List.getElem_mem hj))

/-- Instantiating a *declared* type commutes with normalization in `Γ`: the lifetime
    arguments are ended pointwise and the type arguments are ended by the
    hypothesis. -/
private theorem Value.substDecl_endLifetimes {Δ : TyVarCtx} {T_d : TypeDecl}
    {Γ : LftCtx}
    {αs : List (Option LftVar)} {τs τs' : List Value}
    (hok : SubstWfOk D T_d Δ τs τs')
    (hlen : τs.length = τs'.length)
    (hends : ∀ j (hj : j < τs.length),
      Value.EndLifetimes D Γ τs[j] (τs'[j]'(by omega))) :
    ∀ τ : Value, τ.WellFormed D T_d.boundTyVarCtx →
      Value.EndLifetimes D Γ (τ.substDecl T_d αs τs)
        (τ.substDecl T_d (endLftArgs Γ αs) τs') :=
  fun τ hw => Value.substDecl_endLifetimesRec τ hw.toL hok hlen hends

/-- The instantiated field types of a constructor commute with lifetime
    ending. -/
theorem TypeDecl.fieldTypes_endLifetimes {Δ : TyVarCtx} {T_d : TypeDecl}
    {Γ : LftCtx} {n : Nat}
    {αs : List (Option LftVar)} {τs τs' τf : List Value}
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
