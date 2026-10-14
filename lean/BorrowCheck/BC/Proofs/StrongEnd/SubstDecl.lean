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
ending an instantiated declared type can reach the instantiation of the ended
arguments. Constructor layout arguments are compared
by compatibility rather than semantically ended. -/

private theorem TypeDecl.lftArg_endLftArgs {T_d : TypeDecl} {Γ : LftCtx}
    {αs : List (Option LftVar)} {α : Lifetime} :
    endLifetime Γ (T_d.lftArg αs α) =
      T_d.lftArg (endLftArgs Γ αs) α :=
  TypeDecl.lftArg_map (f := endLifetime Γ) (endLifetime_none Γ)

private theorem TypeDecl.substLftVar_endLftArgs {T_d : TypeDecl} {Γ : LftCtx}
    {αs : List (Option LftVar)} (a : Option LftVar) :
    T_d.substLftVar (endLftArgs Γ αs) a = endLifetime Γ (T_d.substLftVar αs a) := by
  match a with
  | none => simp only [TypeDecl.substLftVar, endLifetime_none]
  | some (.bound b) => simp only [TypeDecl.substLftVar, endLifetime_bound]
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

/-- Ending lifetimes commutes with shifting the bound lifetimes. -/
private theorem Value.EndLifetimes.shiftLft (hD : D.WellFormed) {Γ : LftCtx}
    {τ τ' : Value} (h : τ.EndLifetimes D Γ τ') :
    ∀ c, (τ.shiftLft c).EndLifetimes D Γ (τ'.shiftLft c) := by
  induction h with
  | lit h h' => intro c; subst h h'; simp only [Value.shiftLft]; exact .lit rfl rfl
  | var h h' => intro c; subst h h'; simp only [Value.shiftLft]; exact .var rfl rfl
  | symbolic h h' => intro c; subst h h'; simp only [Value.shiftLft]; exact .symbolic rfl rfl
  | tuple h h' hlen _ ih =>
      intro c
      subst h h'
      simp only [Value.shiftLft]
      exact .tuple rfl rfl (by simp [hlen]) (fun i hi => by
        simp only [List.getElem_map]
        exact ih i (by simpa using hi) c)
  | @adt _ _ _ _ _ τs' h h' hlen _ ih =>
      intro c
      subst h h'
      simp only [Value.shiftLft]
      refine .adt (τs' := τs'.map (Value.shiftLft c)) rfl ?_ (by simp [hlen]) (fun i hi => by
        simp only [List.getElem_map]
        exact ih i (by simpa using hi) c)
      simp only [endLftArgs, List.map_map, Value.adt.injEq, true_and, and_true]
      refine List.map_congr_left (fun α _ => ?_)
      exact (ite_dead_map_shift Γ c α).symm
  | cons h h' hlenτ hc hlenυ _ ih =>
      intro c
      subst h h'
      simp only [Value.shiftLft]
      exact .cons rfl rfl (by simp [hlenτ])
        (fun j hj => by
          simp only [List.getElem_map]
          exact Compat.shiftLft hD (hc j (by simpa using hj)) c)
        (by simp [hlenυ])
        (fun k hk => by
          simp only [List.getElem_map]
          exact ih k (by simpa using hk) c)
  | mutBorrowDead h h' hd _ _ ihp ihc =>
      intro c
      subst h h'
      simp only [Value.shiftLft]
      exact .mutBorrowDead rfl rfl ((lftDead_map_shift c).mpr hd) (ihp c) (ihc c)
  | mutBorrowLive h h' hd _ _ ihp ihc =>
      intro c
      subst h h'
      simp only [Value.shiftLft]
      exact .mutBorrowLive rfl rfl (fun h => hd ((lftDead_map_shift c).mp h)) (ihp c) (ihc c)
  | shrBorrowDead h h' hd _ ih =>
      intro c
      subst h h'
      simp only [Value.shiftLft]
      exact .shrBorrowDead rfl rfl ((lftDead_map_shift c).mpr hd) (ih c)
  | shrBorrowLive h h' hd _ ih =>
      intro c
      subst h h'
      simp only [Value.shiftLft]
      exact .shrBorrowLive rfl rfl (fun h => hd ((lftDead_map_shift c).mp h)) (ih c)
  | mutLoanDead h h' hd _ ih =>
      intro c
      subst h h'
      simp only [Value.shiftLft]
      exact .mutLoanDead rfl rfl ((lftDead_map_shift c).mpr hd) (ih c)
  | mutLoanLive h h' hd _ ih =>
      intro c
      subst h h'
      simp only [Value.shiftLft]
      exact .mutLoanLive rfl rfl (fun h => hd ((lftDead_map_shift c).mp h)) (ih c)
  | shrLoanDead h h' hd _ ih =>
      intro c
      subst h h'
      simp only [Value.shiftLft]
      exact .shrLoanDead rfl rfl ((lftDead_map_shift c).mpr hd) (ih c)
  | shrLoanLive h h' hd _ ih =>
      intro c
      subst h h'
      simp only [Value.shiftLft]
      exact .shrLoanLive rfl rfl (fun h => hd ((lftDead_map_shift c).mp h)) (ih c)
  | resBorrow h h' hα hβ _ _ ihp ihf =>
      intro c
      subst h h' hα hβ
      simp only [Value.shiftLft]
      exact .resBorrow rfl rfl (ite_dead_map_shift Γ c _).symm (ite_dead_map_shift Γ c _).symm
        (ihp c) (ihf c)
  | resLoan h h' hα hβ _ _ _ ihp ihc ihf =>
      intro c
      subst h h' hα hβ
      simp only [Value.shiftLft]
      exact .resLoan rfl rfl (ite_dead_map_shift Γ c _).symm (ite_dead_map_shift Γ c _).symm
        (ihp c) (ihc c) (ihf c)
  | box h h' _ ih =>
      intro c
      subst h h'
      simp only [Value.shiftLft]
      exact .box rfl rfl (ih c)
  | bot h h' hc =>
      intro c
      subst h h'
      simp only [Value.shiftLft]
      exact .bot rfl rfl (Compat.shiftLft hD hc c)
  | @fnPtr _ _ _ _ _ _ _ τs' h h' hlen _ _ ihs ih =>
      intro c
      subst h h'
      simp only [Value.shiftLft]
      refine .fnPtr (τs' := τs'.map (Value.shiftLft (c + 1))) rfl ?_ (by simp [hlen]) (fun k hk => by
        simp only [List.getElem_map]
        exact ihs k (by simpa using hk) (c + 1)) (ih (c + 1))
      simp only [endConstraints, LftVarConstraint.shift, List.map_map,
        Value.fnPtr.injEq, true_and, and_true]
      refine List.map_congr_left (fun γ _ => ?_)
      simp only [Function.comp_apply, ite_dead_map_shift]
  | ifThenElse h h' _ _ ih₀ ih₁ =>
      intro c
      subst h h'
      simp only [Value.shiftLft]
      exact .ifThenElse rfl rfl (ih₀ c) (ih₁ c)

/-- `SubstWfOk` survives shifting both argument lists. -/
private theorem SubstWfOk.shiftLft' {T_d : TypeDecl} {Δ : TyVarCtx} {τs τs' : List Value}
    (hok : SubstWfOk D T_d Δ τs τs') (c : Nat) :
    SubstWfOk D T_d Δ (τs.map (Value.shiftLft c)) (τs'.map (Value.shiftLft c)) := by
  refine ⟨hok.decls, by simpa using hok.len, by simpa using hok.len', ?_, ?_, ?_⟩
  · intro v hv
    obtain ⟨u, hu, rfl⟩ := List.mem_map.mp hv
    exact Value.WellFormedRec.shiftLft hok.decls u c (hok.args u hu)
  · intro v hv
    obtain ⟨u, hu, rfl⟩ := List.mem_map.mp hv
    exact Value.WellFormedRec.shiftLft hok.decls u c (hok.args' u hu)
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
    ∀ τ : Value, τ.WellFormedRec D T_d.boundTyVarCtx →
      ∀ {Δ : TyVarCtx} {αs : List (Option LftVar)} {τs τs' : List Value},
        SubstWfOk D T_d Δ τs τs' → (hlen : τs.length = τs'.length) →
        (∀ j (hj : j < τs.length), Value.EndLifetimes D Γ τs[j] (τs'[j]'(by omega))) →
        Value.EndLifetimes D Γ (τ.substDecl T_d αs τs)
          (τ.substDecl T_d (endLftArgs Γ αs) τs') := by
  have hopt : ∀ {αs : List (Option LftVar)} {a : Option LftVar},
      T_d.substLftVar (endLftArgs Γ αs) a = endLifetime Γ (T_d.substLftVar αs a) :=
    fun {_ a} => TypeDecl.substLftVar_endLftArgs a
  have hlist : ∀ vs : List Value,
      (∀ v ∈ vs, v.WellFormedRec D T_d.boundTyVarCtx →
        ∀ {Δ : TyVarCtx} {αs : List (Option LftVar)} {τs τs' : List Value},
          SubstWfOk D T_d Δ τs τs' → (hlen : τs.length = τs'.length) →
          (∀ j (hj : j < τs.length), Value.EndLifetimes D Γ τs[j] (τs'[j]'(by omega))) →
          Value.EndLifetimes D Γ (v.substDecl T_d αs τs)
            (v.substDecl T_d (endLftArgs Γ αs) τs')) →
      (∀ v ∈ vs, v.WellFormedRec D T_d.boundTyVarCtx) →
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
      SubstWfOk D T_d Δ τs τs' → ∀ {τ : Value}, τ.WellFormedRec D T_d.boundTyVarCtx →
        Compat D (τ.substDecl T_d αs τs) (τ.substDecl T_d αs' τs') :=
    fun hok _ hw => Compat.ofShapeRec
      (Value.WellFormedRec.substDecl hok.decls _ _ _ hok.len hok.args hw hw.arityOk)
      (Value.WellFormedRec.substDecl hok.decls _ _ _ hok.len' hok.args' hw hw.arityOk)
      (Value.shape_substDecl hok.shape _)
  refine Value.induct ?cLit ?cVar ?cTuple ?cMutBorrow ?cShrBorrow ?cMutLoan
    ?cShrLoan ?cResLoan ?cResBorrow ?cBox ?cAdt ?cCons ?cBot ?cFnPtr ?cSymbolic ?cIfThenElse
  case cSymbolic =>
      intro s l _ Δ αs τs τs' _ _ _
      simp only [Value.substDecl]
      exact .symbolic rfl rfl
  case cIfThenElse =>
      intro s τ₀ τ₁ ih₀ ih₁ hw Δ αs τs τs' hok hlen hends
      rw [Value.WellFormedRec.ifThenElse_iff] at hw
      simp only [Value.substDecl]
      exact .ifThenElse rfl rfl (ih₀ hw.2.1 hok hlen hends) (ih₁ hw.2.2 hok hlen hends)
  case cResLoan =>
      intro _ _ _ _ _ ihp ihc ihf hwf Δ αs τs τs' hok hlen hends
      have hw := Value.WellFormedRec.resLoan_iff.mp hwf
      simp only [Value.substDecl]
      exact .resLoan rfl rfl hopt hopt
        (ihp hw.2.2.1 hok hlen hends) (ihc hw.2.2.2.1 hok hlen hends)
        (ihf hw.2.2.2.2 hok hlen hends)
  case cResBorrow =>
      intro _ _ _ _ ihp ihf hwf Δ αs τs τs' hok hlen hends
      have hw := Value.WellFormedRec.resBorrow_iff.mp hwf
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
      exact .bot rfl rfl (hcompat hok (Value.WellFormedRec.bot_iff.mp hwf))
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
        (hlist vs ih (Value.WellFormedRec.tuple_iff.mp hwf) hok hlen hends)
  case cFnPtr =>
      intro n C vs τ ihs ih hwf Δ αs τs τs' hok hlen hends
      have hw := Value.WellFormedRec.fnPtr_iff.mp hwf
      have hok' := hok.shiftLft' 0
      have hlen' : (τs.map (Value.shiftLft 0)).length = (τs'.map (Value.shiftLft 0)).length := by
        simp [hlen]
      have hends' : ∀ j (hj : j < (τs.map (Value.shiftLft 0)).length),
          Value.EndLifetimes D Γ (τs.map (Value.shiftLft 0))[j]
            ((τs'.map (Value.shiftLft 0))[j]'(by omega)) := by
        intro j hj
        simp only [List.getElem_map]
        exact (hends j (by simpa using hj)).shiftLft hok.decls 0
      simp only [Value.substDecl]
      rw [← endLftArgs_map_shift]
      refine .fnPtr rfl ?_ (by simp) (hlist vs ihs hw.1 hok' hlen' hends')
        (ih hw.2 hok' hlen' hends')
      simp only [Value.fnPtr.injEq, true_and, and_true,
        endConstraints, TypeDecl.substConstraints, List.map_map]
      refine List.map_congr_left (fun c _ => ?_)
      simp only [Function.comp_apply, hopt, endLifetime]
  case cMutBorrow =>
      intro a τ_p τ_c ihp ihc hwf Δ αs τs τs' hok hlen hends
      have hw := Value.WellFormedRec.mutBorrow_iff.mp hwf
      simp only [Value.substDecl]
      rw [hopt]
      by_cases hmem : LftDead Γ (T_d.substLftVar αs a)
      · exact .mutBorrowDead rfl (by rw [endLifetime, if_pos hmem]) hmem
          (ihp hw.2.1 hok hlen hends) (ihc hw.2.2 hok hlen hends)
      · exact .mutBorrowLive rfl (by rw [endLifetime, if_neg hmem]) hmem
          (ihp hw.2.1 hok hlen hends) (ihc hw.2.2 hok hlen hends)
  case cShrBorrow =>
      intro a τ ih hwf Δ αs τs τs' hok hlen hends
      have hw := Value.WellFormedRec.shrBorrow_iff.mp hwf
      simp only [Value.substDecl]
      rw [hopt]
      by_cases hmem : LftDead Γ (T_d.substLftVar αs a)
      · exact .shrBorrowDead rfl (by rw [endLifetime, if_pos hmem]) hmem (ih hw hok hlen hends)
      · exact .shrBorrowLive rfl (by rw [endLifetime, if_neg hmem]) hmem (ih hw hok hlen hends)
  case cMutLoan =>
      intro a τ ih hwf Δ αs τs τs' hok hlen hends
      have hw := Value.WellFormedRec.mutLoan_iff.mp hwf
      simp only [Value.substDecl]
      rw [hopt]
      by_cases hmem : LftDead Γ (T_d.substLftVar αs a)
      · exact .mutLoanDead rfl (by rw [endLifetime, if_pos hmem]) hmem (ih hw hok hlen hends)
      · exact .mutLoanLive rfl (by rw [endLifetime, if_neg hmem]) hmem (ih hw hok hlen hends)
  case cShrLoan =>
      intro a τ ih hwf Δ αs τs τs' hok hlen hends
      have hw := Value.WellFormedRec.shrLoan_iff.mp hwf
      simp only [Value.substDecl]
      rw [hopt]
      by_cases hmem : LftDead Γ (T_d.substLftVar αs a)
      · exact .shrLoanDead rfl (by rw [endLifetime, if_pos hmem]) hmem (ih hw hok hlen hends)
      · exact .shrLoanLive rfl (by rw [endLifetime, if_neg hmem]) hmem (ih hw hok hlen hends)
  case cBox =>
      intro τ ih hwf Δ αs τs τs' hok hlen hends
      simp only [Value.substDecl]
      exact .box rfl rfl (ih (Value.WellFormedRec.box_iff.mp hwf) hok hlen hends)
  case cAdt =>
      intro T as vs ih hwf Δ αs τs τs' hok hlen hends
      simp only [Value.substDecl]
      refine .adt rfl ?_ (by simp)
        (hlist vs ih (Value.WellFormedRec.adt_iff.mp hwf).2 hok hlen hends)
      simp only [endLftArgs, List.map_map, Value.adt.injEq, true_and,
        and_true]
      apply List.map_congr_left
      intro a _
      simpa only [Function.comp_apply, endLifetime, endLftArgs] using hopt
  case cCons =>
      intro T n vs υs ihτ ihυ hwf Δ αs τs τs' hok hlen hends
      have hw := Value.WellFormedRec.cons_iff.mp hwf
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
  fun τ hw => Value.substDecl_endLifetimesRec τ hw.2 hok hlen hends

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
