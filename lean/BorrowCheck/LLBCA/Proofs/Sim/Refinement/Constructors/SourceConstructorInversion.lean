module

public import BorrowCheck.LLBCA.Proofs.Sim.Refinement.Constructors.SourceConstructorRefines
public import BorrowCheck.LLBCA.Proofs.Sim.Refinement.Constructors.ConstructorObservation

@[expose] public section

namespace BorrowCheck.BC

def Ty.CurrentRefinementOpaque : Ty → Prop
  | .lit _ | .var _ | .bot _ | .fnPtr .. | .mutBorrow none _ _ | .shrBorrow none _
  | .mutLoan (some _) _ | .resLoan none _ _ (some _) _ | .resBorrow _ _ none _ => True
  | _ => False

private theorem Ty.CurrentRefinementOpaque.not_head {v : Ty}
    (h : v.CurrentRefinementOpaque) : ¬ v.ConstructorHead := by
  cases v with
  | symbolic | ifThenElse => cases h
  | lit | var | bot | fnPtr => simp only [Ty.ConstructorHead, Ty.ObservationHead, not_false_eq_true]
  | mutBorrow a p c =>
      cases a with
      | none => simp only [Ty.ConstructorHead, Ty.ObservationHead, not_false_eq_true]
      | some => cases h
  | shrBorrow a c =>
      cases a with
      | none => simp only [Ty.ConstructorHead, Ty.ObservationHead, not_false_eq_true]
      | some => cases h
  | mutLoan a c =>
      cases a with
      | none => cases h
      | some => simp only [Ty.ConstructorHead, Ty.ObservationHead, not_false_eq_true]
  | resLoan a p c b f =>
      cases a with
      | some => cases h
      | none =>
          cases b with
          | none => cases h
          | some => simp only [Ty.ConstructorHead, Ty.ObservationHead, not_false_eq_true]
  | resBorrow a p b f =>
      cases b with
      | none => simp only [Ty.ConstructorHead, Ty.ObservationHead, not_false_eq_true]
      | some => cases h
  | tuple | box | shrLoan | adt | variants | cons => cases h

theorem SourceConstructorRefines.eq_of_opaque
    {D : DeclCtx} {Γ : LftCtx} {old new : Ty}
    (h : SourceConstructorRefines D Γ old new) (ho : old.CurrentRefinementOpaque) : new = old := by
  induction h using SourceConstructorRefines.shapeRec with
  | legacy h => exact h.eq_of_not_head ho.not_head
  | resLoanCurrent | box | mutBorrow | shrBorrow | mutLoan | shrLoan
  | tuple_at | cons_at | resBorrowCurrent => cases ho
  | @resLoanFuture a p c old new h ih =>
      cases a with
      | none => cases ho
      | some => cases ho
  | trans h₀ h₁ ih₀ ih₁ =>
      have he := ih₀ ho
      subst he
      exact ih₁ ho

theorem SourceConstructorRefines.resLoan_some_inv
    {D : DeclCtx} {Γ : LftCtx} {a : Option LftVar} {b : LftVar}
    {p c f target : Ty}
    (h : SourceConstructorRefines D Γ (.resLoan a p c (some b) f) target) :
    ∃ current, target = .resLoan a p current (some b) f ∧ SourceConstructorRefines D Γ c current := by
  generalize he : Ty.resLoan a p c (some b) f = source at h
  induction h using SourceConstructorRefines.shapeRec generalizing a p c b f with
  | legacy h =>
      subst he
      have heq := h.eq_of_not_head (by simp only [Ty.ConstructorHead, Ty.ObservationHead, not_false_eq_true])
      exact ⟨c, heq, .refl c⟩
  | resLoanCurrent ha hb h ih =>
      cases he
      exact ⟨_, rfl, h⟩
  | trans h₀ h₁ ih₀ ih₁ =>
      obtain ⟨middle, hm, hc₀⟩ := ih₀ he
      obtain ⟨current, hn, hc₁⟩ := ih₁ hm.symm
      exact ⟨current, hn, .trans hc₀ hc₁⟩
  | box | mutBorrow | shrBorrow | mutLoan | shrLoan | tuple_at | cons_at
  | resLoanFuture | resBorrowCurrent => cases he

theorem SourceConstructorRefines.box_inv
    {D : DeclCtx} {Γ : LftCtx} {old target : Ty}
    (h : SourceConstructorRefines D Γ (.box old) target) :
    ∃ new, target = .box new ∧ SourceConstructorRefines D Γ old new := by
  generalize he : Ty.box old = source at h
  induction h using SourceConstructorRefines.shapeRec generalizing old with
  | legacy h hres =>
      subst he
      rename_i new
      cases new with
      | symbolic | ifThenElse => simp only [ConstructorRefines, reduceCtorEq] at h
      | box c =>
          rw [ConstructorRefines] at h
          simp only [ResStable] at hres
          exact ⟨c, rfl, .legacy h hres⟩
      | lit | var | tuple | mutBorrow | shrBorrow | mutLoan | shrLoan | resLoan | resBorrow
      | adt | variants | cons | bot | fnPtr => simp only [ConstructorRefines, reduceCtorEq] at h
  | box h ih =>
      cases he
      exact ⟨_, rfl, h⟩
  | trans h₀ h₁ ih₀ ih₁ =>
      obtain ⟨middle, hm, hc₀⟩ := ih₀ he
      obtain ⟨new, hn, hc₁⟩ := ih₁ hm.symm
      exact ⟨new, hn, .trans hc₀ hc₁⟩
  | resLoanCurrent | mutBorrow | shrBorrow | mutLoan | shrLoan | tuple_at | cons_at
  | resLoanFuture | resBorrowCurrent => cases he

theorem SourceConstructorRefines.shrBorrow_inv
    {D : DeclCtx} {Γ : LftCtx} {a : Lifetime} {old target : Ty}
    (h : SourceConstructorRefines D Γ (.shrBorrow (some a) old) target) :
    ∃ new, target = .shrBorrow (some a) new ∧ SourceConstructorRefines D Γ old new := by
  generalize he : Ty.shrBorrow (some a) old = source at h
  induction h using SourceConstructorRefines.shapeRec generalizing a old with
  | legacy h hres =>
      subst he
      rename_i new
      cases new with
      | symbolic | ifThenElse => simp only [ConstructorRefines, reduceCtorEq] at h
      | shrBorrow b c =>
          cases b with
          | none => simp only [ConstructorRefines] at h; cases h
          | some b =>
              rw [ConstructorRefines] at h
              simp only [ResStable] at hres
              obtain ⟨rfl, hc⟩ := h
              exact ⟨_, rfl, .legacy hc hres⟩
      | lit | var | tuple | mutBorrow | mutLoan | shrLoan | resLoan | resBorrow
      | box | adt | variants | cons | bot | fnPtr => simp only [ConstructorRefines, reduceCtorEq]
                                                       at h
  | shrBorrow h ih =>
      cases he
      exact ⟨_, rfl, h⟩
  | trans h₀ h₁ ih₀ ih₁ =>
      obtain ⟨middle, hm, hc₀⟩ := ih₀ he
      obtain ⟨new, hn, hc₁⟩ := ih₁ hm.symm
      exact ⟨new, hn, .trans hc₀ hc₁⟩
  | resLoanCurrent | box | mutBorrow | mutLoan | shrLoan | tuple_at | cons_at
  | resLoanFuture | resBorrowCurrent => cases he

theorem SourceConstructorRefines.mutLoan_none_inv
    {D : DeclCtx} {Γ : LftCtx} {old target : Ty}
    (h : SourceConstructorRefines D Γ (.mutLoan none old) target) :
    ∃ new, target = .mutLoan none new ∧ SourceConstructorRefines D Γ old new := by
  generalize he : Ty.mutLoan none old = source at h
  induction h using SourceConstructorRefines.shapeRec generalizing old with
  | legacy h hres =>
      subst he
      rename_i new
      cases new with
      | symbolic | ifThenElse => simp only [ConstructorRefines, reduceCtorEq] at h
      | mutLoan a c =>
          cases a with
          | none =>
              rw [ConstructorRefines] at h
              simp only [ResStable] at hres
              exact ⟨_, rfl, .legacy h hres⟩
          | some a => simp only [ConstructorRefines] at h; cases h
      | lit | var | tuple | mutBorrow | shrBorrow | shrLoan | resLoan | resBorrow
      | box | adt | variants | cons | bot | fnPtr => simp only [ConstructorRefines, reduceCtorEq]
                                                       at h
  | mutLoan h ih =>
      cases he
      exact ⟨_, rfl, h⟩
  | trans h₀ h₁ ih₀ ih₁ =>
      obtain ⟨middle, hm, hc₀⟩ := ih₀ he
      obtain ⟨new, hn, hc₁⟩ := ih₁ hm.symm
      exact ⟨new, hn, .trans hc₀ hc₁⟩
  | resLoanCurrent | box | mutBorrow | shrBorrow | shrLoan | tuple_at | cons_at
  | resLoanFuture | resBorrowCurrent => cases he

theorem SourceConstructorRefines.shrLoan_inv
    {D : DeclCtx} {Γ : LftCtx} {a : Option LftVar} {old target : Ty}
    (h : SourceConstructorRefines D Γ (.shrLoan a old) target) :
    ∃ new, target = .shrLoan a new ∧ SourceConstructorRefines D Γ old new := by
  generalize he : Ty.shrLoan a old = source at h
  induction h using SourceConstructorRefines.shapeRec generalizing a old with
  | legacy h hres =>
      subst he
      rename_i new
      cases new with
      | symbolic | ifThenElse => simp only [ConstructorRefines, reduceCtorEq] at h
      | shrLoan b c =>
          rw [ConstructorRefines] at h
          simp only [ResStable] at hres
          obtain ⟨rfl, hc⟩ := h
          exact ⟨_, rfl, .legacy hc hres⟩
      | lit | var | tuple | mutBorrow | shrBorrow | mutLoan | resLoan | resBorrow
      | box | adt | variants | cons | bot | fnPtr => simp only [ConstructorRefines, reduceCtorEq]
                                                       at h
  | shrLoan h ih =>
      cases he
      exact ⟨_, rfl, h⟩
  | trans h₀ h₁ ih₀ ih₁ =>
      obtain ⟨middle, hm, hc₀⟩ := ih₀ he
      obtain ⟨new, hn, hc₁⟩ := ih₁ hm.symm
      exact ⟨new, hn, .trans hc₀ hc₁⟩
  | resLoanCurrent | box | mutBorrow | shrBorrow | mutLoan | tuple_at | cons_at
  | resLoanFuture | resBorrowCurrent => cases he

theorem SourceConstructorRefines.resLoan_none_inv
    {D : DeclCtx} {Γ : LftCtx} {a : Option LftVar} {p c old target : Ty}
    (h : SourceConstructorRefines D Γ (.resLoan a p c none old) target) :
    ∃ new, target = .resLoan a p c none new ∧ SourceConstructorRefines D Γ old new := by
  generalize he : Ty.resLoan a p c none old = source at h
  induction h using SourceConstructorRefines.shapeRec generalizing a p c old with
  | legacy h hres =>
      subst he
      rename_i new
      cases new with
      | symbolic | ifThenElse => simp only [ConstructorRefines, reduceCtorEq] at h
      | resLoan a' p' c' b' f' =>
          cases b' with
          | some b' => simp only [ConstructorRefines] at h; cases h
          | none =>
              rw [ConstructorRefines] at h
              simp only [ResStable] at hres
              obtain ⟨rfl, rfl, rfl, hc⟩ := h
              exact ⟨_, rfl, .legacy hc hres⟩
      | lit | var | tuple | mutBorrow | shrBorrow | mutLoan | shrLoan | resBorrow
      | box | adt | variants | cons | bot | fnPtr => simp only [ConstructorRefines, reduceCtorEq]
                                                       at h
  | resLoanFuture h ih =>
      cases he
      exact ⟨_, rfl, h⟩
  | trans h₀ h₁ ih₀ ih₁ =>
      obtain ⟨middle, hm, hc₀⟩ := ih₀ he
      obtain ⟨new, hn, hc₁⟩ := ih₁ hm.symm
      exact ⟨new, hn, .trans hc₀ hc₁⟩
  | resLoanCurrent | box | mutBorrow | shrBorrow | mutLoan | shrLoan | tuple_at | cons_at
  | resBorrowCurrent => cases he

theorem SourceConstructorRefines.resBorrow_some_inv
    {D : DeclCtx} {Γ : LftCtx} {a : Option LftVar} {b : LftVar} {f old target : Ty}
    (h : SourceConstructorRefines D Γ (.resBorrow a old (some b) f) target) :
    ∃ new, target = .resBorrow a new (some b) f ∧ SourceConstructorRefines D Γ old new := by
  generalize he : Ty.resBorrow a old (some b) f = source at h
  induction h using SourceConstructorRefines.shapeRec generalizing a b f old with
  | legacy h hres =>
      subst he
      rename_i new
      cases new with
      | symbolic | ifThenElse => simp only [ConstructorRefines, reduceCtorEq] at h
      | resBorrow a' p' b' f' =>
          cases b' with
          | none => simp only [ConstructorRefines] at h; cases h
          | some b' =>
              rw [ConstructorRefines] at h
              simp only [ResStable] at hres
              obtain ⟨rfl, rfl, rfl, hc⟩ := h
              exact ⟨_, rfl, .legacy hc hres.2⟩
      | lit | var | tuple | mutBorrow | shrBorrow | mutLoan | shrLoan | resLoan
      | box | adt | variants | cons | bot | fnPtr => simp only [ConstructorRefines, reduceCtorEq]
                                                       at h
  | resBorrowCurrent h ih =>
      cases he
      exact ⟨_, rfl, h⟩
  | trans h₀ h₁ ih₀ ih₁ =>
      obtain ⟨middle, hm, hc₀⟩ := ih₀ he
      obtain ⟨new, hn, hc₁⟩ := ih₁ hm.symm
      exact ⟨new, hn, .trans hc₀ hc₁⟩
  | resLoanCurrent | box | mutBorrow | shrBorrow | mutLoan | shrLoan | tuple_at | cons_at
  | resLoanFuture => cases he

theorem SourceConstructorRefines.tuple_inv
    {D : DeclCtx} {Γ : LftCtx} {old : List Ty} {target : Ty}
    (h : SourceConstructorRefines D Γ (.tuple old) target) :
    ∃ new, target = .tuple new ∧ old.length = new.length ∧
      ∀ i (hi : i < old.length) (hi' : i < new.length), SourceConstructorRefines D Γ old[i] new[i] := by
  generalize he : Ty.tuple old = source at h
  induction h using SourceConstructorRefines.shapeRec generalizing old with
  | legacy h hres =>
      subst he
      rename_i new
      cases new with
      | symbolic | ifThenElse => simp only [ConstructorRefines, reduceCtorEq] at h
      | tuple ns =>
          rw [ConstructorRefines] at h
          simp only [ResStable] at hres
          exact ⟨ns, rfl, h.1, fun i hi hi' => .legacy (h.2 i hi' hi) (hres i hi' hi)⟩
      | lit | var | box | mutBorrow | shrBorrow | mutLoan | shrLoan | resLoan | resBorrow
      | adt | variants | cons | bot | fnPtr => simp only [ConstructorRefines, reduceCtorEq] at h
  | @tuple_at vs i new hi h ih =>
      cases he
      refine ⟨_, rfl, by simp, ?_⟩
      intro j hj hj'
      by_cases hij : i = j
      · subst j
        simpa only [List.getElem_set_self] using h
      · simp only [List.getElem_set, if_neg hij]
        exact .refl _
  | trans h₀ h₁ ih₀ ih₁ =>
      obtain ⟨middle, hm, hlen₀, hc₀⟩ := ih₀ he
      obtain ⟨new, hn, hlen₁, hc₁⟩ := ih₁ hm.symm
      refine ⟨new, hn, hlen₀.trans hlen₁, ?_⟩
      intro i hi hi'
      have him : i < middle.length := by omega
      exact .trans (hc₀ i hi him) (hc₁ i him hi')
  | resLoanCurrent | box | mutBorrow | shrBorrow | mutLoan | shrLoan | cons_at
  | resLoanFuture | resBorrowCurrent => cases he

theorem SourceConstructorRefines.cons_inv
    {D : DeclCtx} {Γ : LftCtx} {T : String} {n : Nat} {args old : List Ty} {target : Ty}
    (h : SourceConstructorRefines D Γ (.cons T n args old) target) :
    ∃ new, target = .cons T n args new ∧ old.length = new.length ∧
      ∀ i (hi : i < old.length) (hi' : i < new.length), SourceConstructorRefines D Γ old[i] new[i] := by
  generalize he : Ty.cons T n args old = source at h
  induction h using SourceConstructorRefines.shapeRec generalizing T n args old with
  | legacy h hres =>
      subst he
      rename_i new
      cases new with
      | symbolic | ifThenElse => simp only [ConstructorRefines, reduceCtorEq] at h
      | cons U m as ns =>
          rw [ConstructorRefines] at h
          simp only [ResStable] at hres
          obtain ⟨rfl, rfl, rfl, hlen, hs⟩ := h
          exact ⟨ns, rfl, hlen, fun i hi hi' => .legacy (hs i hi' hi) (hres i hi' hi)⟩
      | lit | var | box | tuple | mutBorrow | shrBorrow | mutLoan | shrLoan | resLoan | resBorrow
      | adt | variants | bot | fnPtr => simp only [ConstructorRefines, reduceCtorEq] at h
  | @cons_at T n args vs i new hi h ih =>
      cases he
      refine ⟨_, rfl, by simp, ?_⟩
      intro j hj hj'
      by_cases hij : i = j
      · subst j
        simpa only [List.getElem_set_self] using h
      · simp only [List.getElem_set, if_neg hij]
        exact .refl _
  | trans h₀ h₁ ih₀ ih₁ =>
      obtain ⟨middle, hm, hlen₀, hc₀⟩ := ih₀ he
      obtain ⟨new, hn, hlen₁, hc₁⟩ := ih₁ hm.symm
      refine ⟨new, hn, hlen₀.trans hlen₁, ?_⟩
      intro i hi hi'
      have him : i < middle.length := by omega
      exact .trans (hc₀ i hi him) (hc₁ i him hi')
  | resLoanCurrent | box | mutBorrow | shrBorrow | mutLoan | shrLoan | tuple_at
  | resLoanFuture | resBorrowCurrent => cases he

theorem SourceConstructorRefines.adt_inv
    {D : DeclCtx} {Γ : LftCtx} {T : String} {as : List (Option LftVar)}
    {args : List Ty} {target : Ty}
    (h : SourceConstructorRefines D Γ (.adt T as args) target) :
    target = .adt T as args ∨ ∃ n fields Td, target = .cons T n args fields ∧
      D.HasTypeDecl T Td ∧ n < Td.constructors.length ∧ Td.ctorExists n = [] ∧
      (Td.fieldTypes n (as.map LftVar.toFree?) args).length = fields.length ∧
      ∀ i (hi : i < (Td.fieldTypes n (as.map LftVar.toFree?) args).length) (hi' : i < fields.length),
        SourceConstructorRefines D Γ (Td.fieldTypes n (as.map LftVar.toFree?) args)[i] fields[i] := by
  generalize he : Ty.adt T as args = source at h
  induction h using SourceConstructorRefines.shapeRec generalizing T as args with
  | legacy h hres =>
      subst he
      rename_i new
      cases new with
      | symbolic | ifThenElse => simp only [ConstructorRefines, reduceCtorEq] at h
      | cons U n ts fields =>
          rw [ConstructorRefines] at h
          simp only [ResStable] at hres
          obtain ⟨rfl, rfl, Td, hT, hc, hex, hlen, hs⟩ := h
          exact .inr ⟨n, fields, Td, rfl, hT, hc, hex, hlen,
            fun i hi hi' => .legacy (hs i hi' hi) (hres Td hT i hi' hi)⟩
      | lit | var | box | tuple | mutBorrow | shrBorrow | mutLoan | shrLoan | resLoan | resBorrow
      | adt | variants | bot | fnPtr =>
          exact .inl (by simpa only [ConstructorRefines] using h)
  | trans h₀ h₁ ih₀ ih₁ =>
      rcases ih₀ he with hm | ⟨n, fields, Td, hm, hT, hc, hex, hlen, hs⟩
      · subst hm
        exact ih₁ he
      · subst hm
        obtain ⟨new, hn, hlen', hs'⟩ := h₁.cons_inv
        refine .inr ⟨n, new, Td, hn, hT, hc, hex, hlen.trans hlen', ?_⟩
        intro i hi hi'
        have him : i < fields.length := by omega
        exact .trans (hs i hi him) (hs' i him hi')
  | resLoanCurrent | box | mutBorrow | shrBorrow | mutLoan | shrLoan | tuple_at | cons_at
  | resLoanFuture | resBorrowCurrent => cases he

/-- A set of variants is either kept or refined to the view of one of its present
    constructors, its fields refining pointwise. -/
theorem SourceConstructorRefines.variants_inv
    {D : DeclCtx} {Γ : LftCtx} {T : String} {args : List Ty} {V : List (Option (List Ty))}
    {target : Ty} (h : SourceConstructorRefines D Γ (.variants T args V) target) :
    target = .variants T args V ∨ ∃ n σs fields, target = .cons T n args fields ∧
      Variants.lookup V n = some σs ∧ σs.length = fields.length ∧
      ∀ i (hi : i < σs.length) (hi' : i < fields.length),
        SourceConstructorRefines D Γ σs[i] fields[i] := by
  generalize he : Ty.variants T args V = source at h
  induction h using SourceConstructorRefines.shapeRec generalizing T args V with
  | legacy h hres =>
      subst he
      rename_i new
      cases new with
      | symbolic | ifThenElse => simp only [ConstructorRefines, reduceCtorEq] at h
      | cons U n ts fields =>
          rw [ConstructorRefines] at h
          simp only [ResStable] at hres
          obtain ⟨rfl, rfl, σs, hσ, hlen, hs⟩ := h
          exact .inr ⟨n, σs, fields, rfl, hσ, hlen,
            fun i hi hi' => .legacy (hs i hi' hi) (hres σs hσ i hi' hi)⟩
      | lit | var | box | tuple | mutBorrow | shrBorrow | mutLoan | shrLoan | resLoan | resBorrow
      | adt | variants | bot | fnPtr =>
          exact .inl (by simpa only [ConstructorRefines] using h)
  | trans h₀ h₁ ih₀ ih₁ =>
      rcases ih₀ he with hm | ⟨n, σs, fields, hm, hσ, hlen, hs⟩
      · subst hm
        exact ih₁ he
      · subst hm
        obtain ⟨new, hn, hlen', hs'⟩ := h₁.cons_inv
        refine .inr ⟨n, σs, new, hn, hσ, hlen.trans hlen', ?_⟩
        intro i hi hi'
        have him : i < fields.length := by omega
        exact .trans (hs i hi him) (hs' i him hi')
  | resLoanCurrent | box | mutBorrow | shrBorrow | mutLoan | shrLoan | tuple_at | cons_at
  | resLoanFuture | resBorrowCurrent => cases he

end BorrowCheck.BC

end
