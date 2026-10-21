module

public import BorrowCheck.LLBCA.Proofs.Sim.Refinement.ObservationImage
public import BorrowCheck.Tactics.PolarityCirc
public import BorrowCheck.LLBCA.Proofs.Sim.Paths.BCUnfold

public import BorrowCheck.BC.Proofs.HR.LCv
@[expose] public section

namespace BorrowCheck.BC


/-- Constructor-sensitive shared observation heads, including reserved future
    and borrow views but excluding opaque ended borrows. -/
def Value.ConstructorHead : Value → Prop
  | .mutLoan none τ | .shrLoan _ τ => τ.ConstructorHead
  | .resLoan _ _ _ none τ => τ.ConstructorHead
  | .resBorrow _ _ (some _) _ => True
  | τ => τ.ObservationHead

private theorem Value.ConstructorHead.resLoan_inner {α β : Option LftVar} {p c f : Value}
    (h : (Value.resLoan α p c β f).ConstructorHead) :
    (Value.mutLoan β f).ConstructorHead := by
  cases β with
  | none => exact h
  | some => exact h

private theorem Value.ConstructorHead.resBorrow_inner {α β : Option LftVar} {p f : Value}
    (h : (Value.resBorrow α p β f).ConstructorHead) :
    (Value.mutBorrow β f p).ConstructorHead := by
  cases β with
  | none => exact h
  | some => exact h

theorem ConstructorRefines.eq_of_not_head
    {D : DeclCtx} {old new : Value} (h : ConstructorRefines D old new)
    (hn : ¬ old.ConstructorHead) : new = old := by
  unfold ConstructorRefines at h
  split at h
  case h_1 | h_2 | h_3 | h_6 | h_7 | h_8 =>
      simp only [Value.ConstructorHead, Value.ObservationHead, not_true_eq_false] at hn
  case h_4 =>
      have he := h.eq_of_not_head hn
      cases he
      rfl
  case h_5 =>
      obtain ⟨rfl, h⟩ := h
      have he := h.eq_of_not_head hn
      cases he
      rfl
  case h_9 =>
      obtain ⟨rfl, rfl, rfl, h⟩ := h
      have he := h.eq_of_not_head hn
      cases he
      rfl
  case h_10 =>
      simp only [Value.ConstructorHead, not_true_eq_false] at hn
  case h_11 => exact h
termination_by sizeOf new
decreasing_by
  all_goals
    remove_invImage_assumptions
    subst_vars
    simp_wf <;> omega

theorem ConstructorRefines.head_of_ne
    {D : DeclCtx} {old new : Value} (h : ConstructorRefines D old new)
    (hne : new ≠ old) : old.ConstructorHead := by
  by_contra hn
  exact hne (h.eq_of_not_head hn)

private theorem toFree?_none : LftVar.toFree? none = none := rfl

private theorem Value.constructorHead_of_observed
    {Γ : LftCtx} {v : Value} (hl : v.AllValidLifetimes Γ)
    (hh : LLBCA.sharedAdtHead Γ v = true ∨
      ∃ kind α vs, accessFields kind Γ v = some (α, vs)) : v.ConstructorHead := by
  classical
  cases v with
  | box | tuple | adt | cons => trivial
  | mutBorrow α p c =>
      cases α with
      | some => trivial
      | none =>
          rcases hh with hh | ⟨kind, β, vs, hh⟩
          · cases hh
          · simp only [accessFields, toFree?_none, LftDead.empty, ↓reduceIte, ite_self, reduceCtorEq] at hh
  | shrBorrow α c =>
      cases α with
      | some => trivial
      | none =>
          rcases hh with hh | ⟨kind, β, vs, hh⟩
          · cases hh
          · simp only [accessFields, toFree?_none, LftDead.empty, ↓reduceIte, ite_self, reduceCtorEq] at hh
  | mutLoan α c =>
      cases α with
      | none =>
          apply Value.constructorHead_of_observed hl.unfoldStep.2
          simpa only [LLBCA.sharedAdtHead, toFree?_none, LftDead.empty, decide_true,
            Bool.true_and, accessFields, toFree?_none, LftDead.empty, ↓reduceIte] using hh
      | some α =>
          have hd : ¬ LftDead Γ (LftVar.toFree? (some α)) :=
            LftLiveOptV.not_dead_toFree hl.unfoldStep.1 (by simp)
          rcases hh with hh | ⟨kind, β, vs, hh⟩
          · simp only [LLBCA.sharedAdtHead, decide_eq_false hd, Bool.false_and,
              Bool.false_eq_true] at hh
          · simp only [accessFields, if_neg hd, reduceCtorEq] at hh
  | shrLoan α c =>
      apply Value.constructorHead_of_observed (v := c) hl.unfoldStep.2
      simpa only [LLBCA.sharedAdtHead, accessFields] using hh
  | resLoan α p c β f =>
      cases β with
      | none =>
          apply Value.constructorHead_of_observed (v := f) hl.unfoldStep.2.2.2.2
          simpa only [LLBCA.sharedAdtHead, toFree?_none, LftDead.empty, decide_true,
            Bool.true_and, accessFields, toFree?_none, LftDead.empty, ↓reduceIte] using hh
      | some β =>
          have hd : ¬ LftDead Γ (LftVar.toFree? (some β)) :=
            LftLiveOptV.not_dead_toFree hl.unfoldStep.2.1 (by simp)
          rcases hh with hh | ⟨kind, γ, vs, hh⟩
          · simp only [LLBCA.sharedAdtHead, decide_eq_false hd, Bool.false_and,
              Bool.false_eq_true] at hh
          · simp only [accessFields, if_neg hd, reduceCtorEq] at hh
  | resBorrow α p β f =>
      cases β with
      | some => trivial
      | none =>
          rcases hh with hh | ⟨kind, γ, vs, hh⟩
          · cases hh
          · simp only [accessFields, toFree?_none, LftDead.empty, ↓reduceIte, ite_self, reduceCtorEq] at hh
  | lit | var | bot | symbolic | ifThenElse | fnPtr =>
      rcases hh with hh | ⟨kind, β, vs, hh⟩
      · cases hh
      · cases hh
termination_by sizeOf v

private theorem Value.constructorHead_observed
    {Γ : LftCtx} {v : Value} (hl : v.AllValidLifetimes Γ)
    (hh : v.ConstructorHead) :
    LLBCA.sharedAdtHead Γ v = true ∨
      ∃ kind α vs, accessFields kind Γ v = some (α, vs) := by
  classical
  cases v with
  | mutLoan α c =>
      cases α with
      | none =>
          simpa only [LLBCA.sharedAdtHead, toFree?_none, LftDead.empty, decide_true,
            Bool.true_and, accessFields, toFree?_none, LftDead.empty, ↓reduceIte] using
            Value.constructorHead_observed hl.unfoldStep.2 hh
      | some => exact hh.elim
  | shrLoan α c =>
      simpa only [LLBCA.sharedAdtHead, accessFields] using
        Value.constructorHead_observed hl.unfoldStep.2 hh
  | resLoan α p c β f =>
      cases β with
      | none =>
          simpa only [LLBCA.sharedAdtHead, toFree?_none, LftDead.empty, decide_true,
            Bool.true_and, accessFields, toFree?_none, LftDead.empty, ↓reduceIte] using
            Value.constructorHead_observed (v := f) hl.unfoldStep.2.2.2.2 hh
      | some => exact hh.elim
  | resBorrow α p β f =>
      cases β with
      | none => exact hh.elim
      | some β =>
          have hd : ¬ LftDead Γ (LftVar.toFree? (some β)) :=
            LftLiveOptV.not_dead_toFree hl.unfoldStep.2.1 (by simp)
          exact .inr ⟨2, LftVar.toFree? (some β), [p],
            by simp only [accessFields, ↓reduceIte, if_neg hd]⟩
  | lit | var | tuple | mutBorrow | shrBorrow | box | adt | cons | bot | symbolic | ifThenElse | fnPtr =>
      exact (SharedSubtype.refl (D := .empty) (Δ := .empty) rfl).observed_head hh hl
termination_by sizeOf v

private theorem SharedSubtype.constructor_observed
    {D : DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx} {source target : Value}
    (h : SharedSubtype D Δ Γ source target)
    (hl : target.AllValidLifetimes Γ) (hh : target.ConstructorHead) :
    LLBCA.sharedAdtHead Γ source = true ∨
      ∃ kind α vs, accessFields kind Γ source = some (α, vs) := by
  rcases target.constructorHead_observed hl hh with ht | ⟨kind, β, bs, ht⟩
  · exact Or.inl (LLBCA.sharedAdtHead_back h ht)
  · obtain ⟨α, as, ha, _, _⟩ := h.preserves_accessFields kind β bs ht
    exact Or.inr ⟨kind, α, as, ha⟩

theorem SharedSubtype.constructor_mutLoan_dead
    {D : DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx} {source target : Value}
    (h : SharedSubtype D Δ Γ source target) :
    ∀ {α : Option LftVar} {inner : Value}, source = .mutLoan α inner →
      target.AllValidLifetimes Γ → target.ConstructorHead →
      LftDead Γ (LftVar.toFree? α) := by
  intro α inner hs hl hh
  subst source
  classical
  by_contra hd
  rcases h.constructor_observed hl hh with ho | ⟨kind, β, vs, ho⟩
  · simp only [LLBCA.sharedAdtHead, decide_eq_false hd, Bool.false_and,
      Bool.false_eq_true] at ho
  · simp only [accessFields, if_neg hd, reduceCtorEq] at ho

theorem SharedSubtype.constructor_resLoan_dead
    {D : DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx} {source target : Value}
    (h : SharedSubtype D Δ Γ source target)
    {α β : Option LftVar} {p c f : Value}
    (hs : source = .resLoan α p c β f)
    (hl : target.AllValidLifetimes Γ) (hh : target.ConstructorHead) :
    LftDead Γ (LftVar.toFree? β) := by
  subst source
  classical
  by_contra hd
  rcases h.constructor_observed hl hh with ho | ⟨kind, γ, vs, ho⟩
  · simp only [LLBCA.sharedAdtHead, decide_eq_false hd, Bool.false_and,
      Bool.false_eq_true] at ho
  · simp only [accessFields, if_neg hd, reduceCtorEq] at ho

theorem SharedSubtype.constructor_head
    {D : DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx} {source target : Value}
    (h : SharedSubtype D Δ Γ source target)
    (hsl : source.AllValidLifetimes Γ)
    (htl : target.AllValidLifetimes Γ) (hh : target.ConstructorHead) :
    source.ConstructorHead :=
  Value.constructorHead_of_observed hsl (h.constructor_observed htl hh)

end BorrowCheck.BC

namespace BorrowCheck.LLBCA

/-- Backwards definedness of `BC.accessFields` along `⊢_G ≤ˢ` (the existence half of
    `BC.SharedSubtype.preserves_accessFields`); the fields are read in the skeleton `Γ`. -/
private theorem SharedSubtypeMixed.accessFields_back
    {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx} {G : Finset Lifetime} {v w : BC.Value}
    (h : SharedSubtypeMixed D Δ Γ G .circ v w) :
    ∀ kind β bs, BC.accessFields kind Γ w = some (β, bs) →
      ∃ α as, BC.accessFields kind Γ v = some (α, as) := by
  classical
  refine @SharedSubtypeMixed.rec D Δ
    (motive_1 := fun Γ _ ε v w _ => ε = .circ → ∀ kind β bs, BC.accessFields kind Γ w = some (β, bs) →
      ∃ α as, BC.accessFields kind Γ v = some (α, as))
    (motive_2 := fun _ _ _ _ _ _ _ => True)
    ?refl ?transRule ?literalValue ?mutBorrow ?shrBorrow ?mutLoan ?shrLoan ?resBorrow
    ?resBorrowActivate ?resBorrowRight ?resLoan ?resLoanActivate ?resLoanDeadRight ?box ?bot
    ?mutLoanDeadLeft ?shrLoanLeft ?mutLoanRight ?shrLoanRight ?tuple ?adt ?cons ?consAdt
    ?adtStruct ?fnPtr ?fnPtrPos ?fnPtrLink ?fnPtrNegKill ?fnPtrNegLocal ?symbolicElim ?symbolicSubtype ?ifThenElse ?covariant ?contravariant
    ?invariant _ _ _ _ _ h rfl
  case fnPtrPos | fnPtrLink | fnPtrNegKill | fnPtrNegLocal => pn_circ_absurd
  case refl =>
      pn_circ_intros; rename_i Γ G v w he kind β bs hk
      subst he
      exact ⟨β, bs, hk⟩
  case transRule =>
      pn_circ_intros; rename_i Γ G v u w h₀ h₁ ih₀ ih₁ kind β bs hk
      obtain ⟨γ, cs, hc⟩ := ih₁ kind β bs hk
      exact ih₀ kind γ cs hc
  case literalValue =>
      pn_circ_intros; rename_i Γ G v₀ v₁ lit hv hw kind β bs hk
      simp [hw, BC.Literal.Val.toType, BC.accessFields] at hk
  case symbolicElim | symbolicSubtype | ifThenElse | bot | adt | cons =>
      intros
      subst_vars
      rename_i hk
      simp [BC.accessFields] at hk
  case consAdt =>
      pn_circ_intros; rename_i Γ G v w T T_d n αs' τs τs' υs τf he₀ he₁ hd hnα hnτ hcompat hn hf hlen hs ih
        kind β bs hk
      subst he₁
      simp [BC.accessFields] at hk
  case adtStruct =>
      pn_circ_intros; rename_i Γ G v w T T_d αs τs τs' υs τf he₀ he₁ hd hnα hone hnτ hcompat hf hlen hs ih
        kind β bs hk
      subst he₁
      simp [BC.accessFields] at hk
  case fnPtr =>
      pn_circ_intros
      subst_vars
      rename_i hk _
      simp only [BC.accessFields, reduceCtorEq] at hk
  case resLoan =>
      pn_circ_intros; rename_i Γ G v w α α' β β' p p' c c' f f' hv hw ha hb hp hc hf ihc ihf kind γ bs hk
      subst hv; subst hw
      by_cases hd : BC.LftDead Γ β'
      · have hd₀ := BC.LftDead.leDead hd hb
        simp only [BC.accessFields, if_pos hd, BC.LftVar.toFree?_monadLift] at hk
        simpa only [BC.accessFields, if_pos hd₀, BC.LftVar.toFree?_monadLift] using
          ihf kind γ bs hk
      · simp only [BC.accessFields, if_neg hd, BC.LftVar.toFree?_monadLift, reduceCtorEq] at hk
  case resBorrow =>
      pn_circ_intros; rename_i Γ G v w α α' β β' p p' f f' hv hw ha hb hp hf ih ihf kind γ bs hk
      subst hv; subst hw
      by_cases hk2 : kind = 2
      · subst kind
        by_cases hd : BC.LftDead Γ β'
        · simp only [BC.accessFields, ↓reduceIte, if_pos hd, BC.LftVar.toFree?_monadLift,
            reduceCtorEq] at hk
        · have hd₀ : ¬ BC.LftDead Γ β := fun h => hd (BC.LftDead.leDead h hb)
          simp only [BC.accessFields, ↓reduceIte, if_neg hd₀, BC.LftVar.toFree?_monadLift]
          exact ⟨_, _, rfl⟩
      · simp only [BC.accessFields, if_neg hk2, reduceCtorEq] at hk
  case resLoanActivate | resLoanDeadRight | resBorrowActivate | resBorrowRight =>
      intros
      subst_vars
      rename_i hk
      exact ⟨_, _, hk⟩
  case mutBorrow =>
      pn_circ_intros; rename_i Γ G v w α β p p' a b he₀ he₁ hl hp hs ihp ih kind γ bs hk
      subst he₀; subst he₁
      by_cases hk2 : kind = 2
      · subst kind
        by_cases hd : BC.LftDead Γ β
        · simp only [BC.accessFields, ↓reduceIte, if_pos hd, BC.LftVar.toFree?_monadLift,
            reduceCtorEq] at hk
        · have hdα : ¬ BC.LftDead Γ α := fun h => hd (BC.LftDead.leDead h hl)
          simp only [BC.accessFields, ↓reduceIte, if_neg hdα, BC.LftVar.toFree?_monadLift]
          exact ⟨_, _, rfl⟩
      · simp only [BC.accessFields, if_neg hk2, reduceCtorEq] at hk
  case shrBorrow =>
      pn_circ_intros; rename_i Γ G v w α β a b he₀ he₁ hl hs ih kind γ bs hk
      subst he₀; subst he₁
      by_cases hk3 : kind = 3
      · subst kind
        by_cases hd : BC.LftDead Γ β
        · simp only [BC.accessFields, ↓reduceIte, if_pos hd, BC.LftVar.toFree?_monadLift,
            reduceCtorEq] at hk
        · have hdα : ¬ BC.LftDead Γ α := fun h => hd (BC.LftDead.leDead h hl)
          simp only [BC.accessFields, ↓reduceIte, if_neg hdα, BC.LftVar.toFree?_monadLift]
          exact ⟨_, _, rfl⟩
      · simp only [BC.accessFields, if_neg hk3, reduceCtorEq] at hk
  case mutLoan =>
      pn_circ_intros; rename_i Γ G v w α β a b he₀ he₁ hl hs ih kind γ bs hk
      subst he₀; subst he₁
      by_cases hd : BC.LftDead Γ β
      · have hdα := BC.LftDead.leDead hd hl
        simp only [BC.accessFields, if_pos hd, BC.LftVar.toFree?_monadLift] at hk
        simpa only [BC.accessFields, if_pos hdα, BC.LftVar.toFree?_monadLift] using ih kind γ bs hk
      · simp only [BC.accessFields, if_neg hd, BC.LftVar.toFree?_monadLift, reduceCtorEq] at hk
  case shrLoan =>
      pn_circ_intros; rename_i Γ G v w α β a b he₀ he₁ hs ih kind γ bs hk
      subst he₀; subst he₁
      simp only [BC.accessFields] at hk ⊢
      exact ih kind γ bs hk
  case box =>
      pn_circ_intros; rename_i Γ G v w a b he₀ he₁ hs ih kind γ bs hk
      subst he₀; subst he₁
      by_cases hk0 : kind = 0
      · simp only [BC.accessFields, if_pos hk0]
        exact ⟨_, _, rfl⟩
      · simp only [BC.accessFields, if_neg hk0, reduceCtorEq] at hk
  case tuple =>
      pn_circ_intros; rename_i Γ G v w as bs he₀ he₁ hn hs ih kind γ cs hk
      subst he₀; subst he₁
      by_cases hk1 : kind = 1
      · simp only [BC.accessFields, if_pos hk1]
        exact ⟨_, _, rfl⟩
      · simp only [BC.accessFields, if_neg hk1, reduceCtorEq] at hk
  case mutLoanDeadLeft =>
      pn_circ_intros; rename_i Γ G v w α a b he₀ he₁ hd hs ih kind γ bs hk
      subst he₀; subst he₁
      simpa only [BC.accessFields, if_pos hd, BC.LftVar.toFree?_monadLift] using ih kind γ bs hk
  case shrLoanLeft =>
      pn_circ_intros; rename_i Γ G v w α a b he₀ he₁ hs ih kind γ bs hk
      subst he₀; subst he₁
      simpa only [BC.accessFields] using ih kind γ bs hk
  case mutLoanRight =>
      pn_circ_intros; rename_i Γ G v w α a b he₀ he₁ hs ih kind γ bs hk
      subst he₀; subst he₁
      by_cases hd : BC.LftDead Γ α
      · simp only [BC.accessFields, if_pos hd, BC.LftVar.toFree?_monadLift] at hk
        have he := LftCtx.kill_eq_of_dead hd
        rw [he] at ih
        exact ih kind γ bs hk
      · simp only [BC.accessFields, if_neg hd, BC.LftVar.toFree?_monadLift, reduceCtorEq] at hk
  case shrLoanRight =>
      pn_circ_intros; rename_i Γ G v w α a b he₀ he₁ hs ih kind γ bs hk
      subst he₀; subst he₁
      simp only [BC.accessFields] at hk
      exact ih kind γ bs hk
  case covariant => pn_circ_intros; trivial
  case contravariant => pn_circ_intros; trivial
  case invariant => pn_circ_intros; trivial

private theorem SharedSubtypeMixed.constructor_observed
    {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx} {G : Finset Lifetime} {source target : BC.Value}
    (h : SharedSubtypeMixed D Δ Γ G .circ source target)
    (hl : target.AllValidLifetimes Γ) (hh : target.ConstructorHead) :
    sharedAdtHead Γ source = true ∨
      ∃ kind α vs, BC.accessFields kind Γ source = some (α, vs) := by
  rcases target.constructorHead_observed hl hh with ht | ⟨kind, β, bs, ht⟩
  · exact Or.inl (sharedAdtHead_backM h ht)
  · obtain ⟨α, as, ha⟩ := h.accessFields_back kind β bs ht
    exact Or.inr ⟨kind, α, as, ha⟩

/-- `BC.SharedSubtype.constructor_mutLoan_dead` under `⊢_G ≤ˢ`. -/
theorem SharedSubtypeMixed.constructor_mutLoan_dead
    {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx} {G : Finset Lifetime} {source target : BC.Value}
    (h : SharedSubtypeMixed D Δ Γ G .circ source target) :
    ∀ {α : Option BC.LftVar} {inner : BC.Value}, source = .mutLoan α inner →
      target.AllValidLifetimes Γ → target.ConstructorHead →
      BC.LftDead Γ (BC.LftVar.toFree? α) := by
  intro α inner hs hl hh
  subst source
  classical
  by_contra hd
  rcases h.constructor_observed hl hh with ho | ⟨kind, β, vs, ho⟩
  · simp only [sharedAdtHead, decide_eq_false hd, Bool.false_and,
      Bool.false_eq_true] at ho
  · simp only [BC.accessFields, if_neg hd, reduceCtorEq] at ho

/-- `BC.SharedSubtype.constructor_resLoan_dead` under `⊢_G ≤ˢ`. -/
theorem SharedSubtypeMixed.constructor_resLoan_dead
    {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx} {G : Finset Lifetime} {source target : BC.Value}
    (h : SharedSubtypeMixed D Δ Γ G .circ source target)
    {α β : Option BC.LftVar} {p c f : BC.Value}
    (hs : source = .resLoan α p c β f)
    (hl : target.AllValidLifetimes Γ) (hh : target.ConstructorHead) :
    BC.LftDead Γ (BC.LftVar.toFree? β) := by
  subst source
  classical
  by_contra hd
  rcases h.constructor_observed hl hh with ho | ⟨kind, γ, vs, ho⟩
  · simp only [sharedAdtHead, decide_eq_false hd, Bool.false_and,
      Bool.false_eq_true] at ho
  · simp only [BC.accessFields, if_neg hd, reduceCtorEq] at ho

/-- `BC.SharedSubtype.constructor_head` under `⊢_G ≤ˢ`. -/
theorem SharedSubtypeMixed.constructor_head
    {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx} {G : Finset Lifetime} {source target : BC.Value}
    (h : SharedSubtypeMixed D Δ Γ G .circ source target)
    (hsl : source.AllValidLifetimes Γ)
    (htl : target.AllValidLifetimes Γ) (hh : target.ConstructorHead) :
    source.ConstructorHead :=
  BC.Value.constructorHead_of_observed hsl (h.constructor_observed htl hh)

theorem SharedSubtypeVTP.constructor_child
    {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ_b Γ : LLBCA.LftCtx} {v : Value} {τ : BC.Value}
    (h : SharedSubtypeVTP Γ_b D Δ Γ v τ) :
    ∀ {Α : BC.LftSet} {allow : Bool} {e : PathElem} {child : Value},
      v.preparationChild = some (e, child) →
      v.WellFormed D Δ Γ Α allow → v.AllValidLifetimes Γ →
      τ.AllValidLifetimes Γ → τ.ConstructorHead →
      SharedSubtypeVTP Γ_b D Δ Γ child τ := by
  induction h with
  | symbolicElim hv | symbolicSubtype hv | ifThenElseTrue hv | ifThenElseFalse hv =>
      intro Α allow e child hdesc hw hvl htl hh
      subst hv
      simp only [Value.preparationChild, reduceCtorEq] at hdesc
  | virtualMutLoanSkip hv hs ih | fakeMutLoanSkip hv hs ih
  | botEnter hv hs ih | shrLoanLeft hv hs ih =>
      intro Α allow e child hdesc hw hvl htl hh
      subst_vars
      simp only [Value.preparationChild, Option.some.injEq, Prod.mk.injEq] at hdesc
      obtain ⟨rfl, rfl⟩ := hdesc
      exact hs
  | deadMutBorrow hv ht hge hc hs =>
      intro Α allow e child hdesc hw hvl htl hh
      subst_vars
      rename_i α β promise promise' current current' cached
      simp only [Value.preparationChild, reduceCtorEq] at hdesc
  | deadShrBorrow hv ht hge hs =>
      intro Α allow e child hdesc hw hvl htl hh
      subst_vars
      rename_i α β current current' cached
      simp only [Value.preparationChild, reduceCtorEq] at hdesc
  | virtualMutLoan hv hle hm hs =>
      intro Α allow e child hdesc hw hvl htl hh
      subst_vars
      have hd := hs.pkill.constructor_mutLoan_dead rfl htl hh
      rw [BC.LftVar.toFree?_monadLift] at hd
      exact (not_dead_of_live_le hvl.1 hle hd).elim
  | fakeMutLoan hv ht hle hs ih =>
      intro Α allow e child hdesc hw hvl htl hh
      subst_vars
      rename_i α β original inner
      cases β with
      | some β => simp only [BC.LftVar.monadLift_eq_ofOpt, BC.LftVar.ofOpt_some, BC.Value.ConstructorHead,
          BC.Value.ObservationHead] at hh
      | none =>
          simp only [Value.preparationChild, Option.some.injEq, Prod.mk.injEq] at hdesc
          obtain ⟨rfl, rfl⟩ := hdesc
          exact .mutLoanRight rfl (by rw [LLBCA.LftCtx.kill_none]; exact hs)
  | shrLoan hv ht hs ih =>
      intro Α allow e child hdesc hw hvl htl hh
      subst_vars
      simp only [Value.preparationChild, Option.some.injEq, Prod.mk.injEq] at hdesc
      obtain ⟨rfl, rfl⟩ := hdesc
      exact .shrLoanRight rfl hs
  | mutLoanRight ht hs ih =>
      intro Α allow e child hdesc hw hvl htl hh
      cases ht
      rename_i α inner
      cases α with
      | none =>
          simp only [LLBCA.LftCtx.kill_none] at ih
          exact .mutLoanRight rfl (by
            rw [LLBCA.LftCtx.kill_none]; exact ih hdesc hw hvl htl.unfoldStep.2 hh)
      | some α => simp only [BC.LftVar.monadLift_eq_ofOpt, BC.LftVar.ofOpt_some, BC.Value.ConstructorHead,
          BC.Value.ObservationHead] at hh
  | shrLoanRight ht hs ih =>
      intro Α allow e child hdesc hw hvl htl hh
      cases ht
      exact .shrLoanRight rfl (ih hdesc hw hvl htl.unfoldStep.2 hh)
  | resLoanDeadRight ht hd hpc hcf hs ih =>
      intro Α allow e child hdesc hw hvl htl hh
      cases ht
      exact .resLoanDeadRight rfl hd hpc hcf
        (ih hdesc hw hvl (BC.Value.AllValidLifetimes.ofUnfoldStep ⟨htl.unfoldStep.2.1, htl.unfoldStep.2.2.2.2⟩) hh.resLoan_inner)
  | resBorrowRight ht hs ih =>
      intro Α allow e child hdesc hw hvl htl hh
      cases ht
      exact .resBorrowRight rfl
        (ih hdesc hw hvl (BC.Value.AllValidLifetimes.ofUnfoldStep ⟨htl.unfoldStep.2.1, htl.unfoldStep.2.2.2, htl.unfoldStep.2.2.1⟩) hh.resBorrow_inner)
  | botBot hv ht hc | bot ht hc =>
      intro Α allow e child hdesc hw hvl htl hh
      cases ht
      simp only [BC.Value.ConstructorHead,
          BC.Value.ObservationHead] at hh
  | lit hv ht | var hv ht hx | tuple hv ht hlen hs ih
  | mutBorrow hv ht hge hc hs ih | cyclicMutBorrow hv ht hge hc hs
  | shrBorrow hv ht hge hs | mutLoan hv hle hm hs | cyclicMutLoan hv hm hs
  | box hv ht hs ih | adt hv ht hd hα hlenτ hc hi hf hlen hs ih
  | cons hv ht hlenτ hc hlen hs ih | fnPtr hv =>
      intro Α allow e child hdesc hw hvl htl hh
      subst_vars
      simp only [Value.preparationChild, reduceCtorEq] at hdesc
  | resLoan hv hge hle hc hs hm hb ih
  | resBorrow hv hle hge hm hc hs
  | cyclicResLoan hv hle hm hs
  | cyclicResBorrow hv ht hge hm hc hs
  | activatedResLoan hv ht hd hc hs hp ih
  | activatedResBorrow hv ht hs ih
  | activatedResLoanSkip hv hs ih
  | activatedResBorrowSkip hv hs ih =>
      intro Α allow e child hdesc hw hvl htl hh
      cases hv
      simp only [Value.preparationChild, reduceCtorEq] at hdesc

theorem SharedSubtypeVTP.cml_constructor_base
    {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ_b Γ : LLBCA.LftCtx} {v : Value} {τ : BC.Value}
    (h : SharedSubtypeVTP Γ_b D Δ Γ v τ) :
    ∀ {vis : Bool} {ℓ : LoanId} {Α_c : BC.LftSet} {α : Option Lifetime} {future : BC.Value}
      {suffix : List BC.Value} {Α : BC.LftSet} {allow : Bool},
      v = .cyclicMutLoan vis ℓ Α_c α future suffix →
      v.WellFormed D Δ Γ Α allow → D.WellFormed →
      τ.AllValidLifetimes Γ → τ.ConstructorHead →
      SharedSubtypeGhost D Δ Γ future τ := by
  induction h with
  | symbolicElim hv | symbolicSubtype hv | ifThenElseTrue hv | ifThenElseFalse hv =>
      intro vis ℓ Α_c α future suffix Α allow he hw hD hl hh
      cases hv
      cases he
  | cyclicMutLoan hv hm hs =>
      intro vis ℓ Α_c α future suffix Α allow he hw hD hl hh
      cases hv
      cases he
      have hb := (hw.2.2.1.mem_subtype hm).toSharedRec hD hw.2.2.2.1.toL
      refine SharedSubtypeMixed.transRule ?_ hs.pkill
      exact .mutLoanRight rfl rfl
        (hb.mono (BC.Ctx.Le.kill_self _ _) ((BC.Ctx.Le.kill_self _ _).killSet _))
  | mutLoanRight ht hs ih =>
      intro vis ℓ Α_c α future suffix Α allow he hw hD hl hh
      cases ht
      rename_i β inner
      cases β with
      | none =>
          simp only [LLBCA.LftCtx.kill_none] at ih
          refine .mutLoanRight rfl rfl ?_
          rw [LLBCA.LftCtx.kill_none]
          exact ih he hw hD hl.unfoldStep.2 hh
      | some β => exact hh.elim
  | shrLoanRight ht hs ih =>
      intro vis ℓ Α_c α future suffix Α allow he hw hD hl hh
      cases ht
      exact .shrLoanRight rfl rfl (ih he hw hD hl.unfoldStep.2 hh)
  | resLoanDeadRight ht hd hpc hcf hs ih =>
      intro vis ℓ Α_c α future suffix Α allow he hw hD hl hh
      cases ht
      exact .transRule (ih he hw hD (BC.Value.AllValidLifetimes.ofUnfoldStep ⟨hl.unfoldStep.2.1, hl.unfoldStep.2.2.2.2⟩) hh.resLoan_inner)
        (.resLoanDeadRight rfl rfl hd hpc hcf)
  | resBorrowRight ht hs ih =>
      intro vis ℓ Α_c α future suffix Α allow he hw hD hl hh
      cases ht
      exact .transRule (ih he hw hD (BC.Value.AllValidLifetimes.ofUnfoldStep ⟨hl.unfoldStep.2.1, hl.unfoldStep.2.2.2, hl.unfoldStep.2.2.1⟩) hh.resBorrow_inner)
        (.transRule (.resBorrowRight rfl rfl)
          (.resBorrow rfl rfl (.deadLe .empty) (.refl rfl) (.refl rfl) (.refl rfl)))
  | bot ht hc =>
      intro vis ℓ Α_c α future suffix Α allow he hw hD hl hh
      cases ht
      exact hh.elim
  | lit hv ht | var hv ht hx | tuple hv ht hlen hs ih
  | mutBorrow hv ht hge hc hs ih | cyclicMutBorrow hv ht hge hc hs
  | deadMutBorrow hv ht hge hc hs
  | shrBorrow hv ht hge hs | deadShrBorrow hv ht hge hs
  | mutLoan hv hle hm hs | virtualMutLoan hv hle hm hs
  | fakeMutLoan hv ht hle hs ih | virtualMutLoanSkip hv hs ih | fakeMutLoanSkip hv hs ih
  | shrLoan hv ht hs ih | box hv ht hs ih | botBot hv ht hc | botEnter hv hs ih
  | adt hv ht hd hα hlenτ hc hi hf hlen hs ih
  | cons hv ht hlenτ hc hlen hs ih | shrLoanLeft hv hs ih | fnPtr hv =>
      intro vis ℓ Α_c α future suffix Α allow he hw hD hl hh
      cases hv
      cases he
  | resLoan hv hge hle hc hs hm hb ih
  | resBorrow hv hle hge hm hc hs
  | cyclicResLoan hv hle hm hs
  | cyclicResBorrow hv ht hge hm hc hs
  | activatedResLoan hv ht hd hc hs hp ih
  | activatedResBorrow hv ht hs ih
  | activatedResLoanSkip hv hs ih
  | activatedResBorrowSkip hv hs ih =>
      intro vis ℓ Α_c α future suffix Α allow he hw hD hl hh
      cases hv
      cases he

/-- `SharedSubtypeVTP.cml_constructor_base` at `±Γ` (RC-18), for a view protected in its reading
    context. -/
theorem SharedSubtypeVTP.cml_constructor_base_pm
    {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ_b Γ : LLBCA.LftCtx} {v : Value} {τ : BC.Value}
    (h : SharedSubtypeVTP Γ_b D Δ Γ v τ) :
    ∀ {vis : Bool} {ℓ : LoanId} {Α_c : BC.LftSet} {α : Option Lifetime} {future : BC.Value}
      {suffix : List BC.Value} {Α : BC.LftSet} {allow : Bool},
      v = .cyclicMutLoan vis ℓ Α_c α future suffix →
      v.WellFormed D Δ Γ Α allow → D.WellFormed →
      τ.AllValidLifetimes Γ → τ.ConstructorHead → Γ_b = Γ →
      SharedSubtypeGhostPol D Δ Γ (.pm Γ) future τ := by
  induction h with
  | symbolicElim hv | symbolicSubtype hv | ifThenElseTrue hv | ifThenElseFalse hv =>
      intro vis ℓ Α_c α future suffix Α allow he hw hD hl hh hΓb
      cases hv
      cases he
  | cyclicMutLoan hv hm hs =>
      intro vis ℓ Α_c α future suffix Α allow he hw hD hl hh hΓb
      cases hv
      cases he
      subst hΓb
      have hb := (hw.2.2.1.mem_subtypePm hm).toSharedRecPol hD hw.2.2.2.1.toL
      refine SharedSubtypeMixed.transRule ?_ hs
      exact .mutLoanRight rfl rfl (hb.kill_mono_pm _)
  | mutLoanRight ht hs ih =>
      intro vis ℓ Α_c α future suffix Α allow he hw hD hl hh hΓb
      cases ht
      rename_i β inner
      cases β with
      | none =>
          simp only [LLBCA.LftCtx.kill_none] at ih
          refine .mutLoanRight rfl rfl ?_
          rw [LLBCA.LftCtx.kill_none]
          exact ih he hw hD hl.unfoldStep.2 hh hΓb
      | some β => exact hh.elim
  | shrLoanRight ht hs ih =>
      intro vis ℓ Α_c α future suffix Α allow he hw hD hl hh hΓb
      cases ht
      exact .shrLoanRight rfl rfl (ih he hw hD hl.unfoldStep.2 hh hΓb)
  | resLoanDeadRight ht hd hpc hcf hs ih =>
      intro vis ℓ Α_c α future suffix Α allow he hw hD hl hh hΓb
      cases ht
      exact .transRule (ih he hw hD (BC.Value.AllValidLifetimes.ofUnfoldStep ⟨hl.unfoldStep.2.1, hl.unfoldStep.2.2.2.2⟩) hh.resLoan_inner hΓb)
        (.resLoanDeadRight rfl rfl hd hpc hcf)
  | resBorrowRight ht hs ih =>
      intro vis ℓ Α_c α future suffix Α allow he hw hD hl hh hΓb
      cases ht
      exact .transRule (ih he hw hD (BC.Value.AllValidLifetimes.ofUnfoldStep ⟨hl.unfoldStep.2.1, hl.unfoldStep.2.2.2, hl.unfoldStep.2.2.1⟩) hh.resBorrow_inner hΓb)
        (.transRule (.resBorrowRight rfl rfl)
          (.resBorrow rfl rfl (.deadLe .empty) (.refl rfl) (.refl rfl) (.refl rfl)))
  | bot ht hc =>
      intro vis ℓ Α_c α future suffix Α allow he hw hD hl hh hΓb
      cases ht
      exact hh.elim
  | lit hv ht | var hv ht hx | tuple hv ht hlen hs ih
  | mutBorrow hv ht hge hc hs ih | cyclicMutBorrow hv ht hge hc hs
  | deadMutBorrow hv ht hge hc hs
  | shrBorrow hv ht hge hs | deadShrBorrow hv ht hge hs
  | mutLoan hv hle hm hs | virtualMutLoan hv hle hm hs
  | fakeMutLoan hv ht hle hs ih | virtualMutLoanSkip hv hs ih | fakeMutLoanSkip hv hs ih
  | shrLoan hv ht hs ih | box hv ht hs ih | botBot hv ht hc | botEnter hv hs ih
  | adt hv ht hd hα hlenτ hc hi hf hlen hs ih
  | cons hv ht hlenτ hc hlen hs ih | shrLoanLeft hv hs ih | fnPtr hv =>
      intro vis ℓ Α_c α future suffix Α allow he hw hD hl hh hΓb
      cases hv
      cases he
  | resLoan hv hge hle hc hs hm hb ih
  | resBorrow hv hle hge hm hc hs
  | cyclicResLoan hv hle hm hs
  | cyclicResBorrow hv ht hge hm hc hs
  | activatedResLoan hv ht hd hc hs hp ih
  | activatedResBorrow hv ht hs ih
  | activatedResLoanSkip hv hs ih
  | activatedResBorrowSkip hv hs ih =>
      intro vis ℓ Α_c α future suffix Α allow he hw hD hl hh hΓb
      cases hv
      cases he

def Value.reservedViewBase : Value → Option BC.Value
  | .resBorrow _ _ α₀ _ p _ β₀ _ f₀ _ => some (.resBorrow (some α₀) p (some β₀) f₀)
  | .cyclicResBorrow _ _ β₀ _ f₀ _ p _ => some (.mutBorrow (some β₀) f₀ p)
  | _ => none

theorem SharedSubtypeVTP.reservedViewBase {D : BC.DeclCtx} {Δ : TyVarCtx}
    {Γ_b Γ : LLBCA.LftCtx}
    {v : Value} {τ : BC.Value} (he : v.reservedViewBase = some τ) :
    SharedSubtypeVTP Γ_b D Δ Γ v τ := by
  cases v with
  | ifThenElse => cases he
  | resBorrow =>
      cases Option.some.inj he
      exact .resBorrow rfl (.refl rfl) (.refl rfl) (List.mem_cons_self) (.refl rfl) (.refl rfl)
  | cyclicResBorrow =>
      cases Option.some.inj he
      exact .cyclicResBorrow rfl rfl (.refl rfl) (List.mem_cons_self) (.refl rfl) (.refl rfl)
  | lit | var | tuple | box | mutBorrow | cyclicMutBorrow | deadMutBorrow | shrBorrow
  | deadShrBorrow | mutLoan | virtualMutLoan | fakeMutLoan | shrLoan | cyclicMutLoan
  | resLoan | cyclicResLoan | activatedResLoan | activatedResBorrow | adt | bot | fnPtr => cases he

theorem SharedSubtypeVTP.reserved_constructor_base
    {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ_b Γ : LLBCA.LftCtx} {v : Value} {τ : BC.Value}
    (h : SharedSubtypeVTP Γ_b D Δ Γ v τ) :
    ∀ {base : BC.Value} {Α : BC.LftSet} {allow : Bool},
      v.reservedViewBase = some base → v.WellFormed D Δ Γ Α allow →
      D.WellFormed → τ.AllValidLifetimes Γ → τ.ConstructorHead →
      SharedSubtypeGhost D Δ Γ base τ := by
  induction h with
  | symbolicElim hv | symbolicSubtype hv | ifThenElseTrue hv | ifThenElseFalse hv =>
      intro base Α allow he hw hD hl hh
      subst hv
      cases he
  | resBorrow hv hα hβ hm hf hs =>
      intro base Α allow he hw hD hl hh
      subst hv
      cases Option.some.inj he
      have hp := (hw.2.2.2.2.1.mem_subtype hm).toSharedRec hD hw.2.2.2.2.2.2.2.1.toL
      exact .transRule (.resBorrow rfl rfl hα hβ hp hf.pkill) hs.pkill
  | cyclicResBorrow hv ht hβ hm hf hs =>
      intro base Α allow he hw hD hl hh
      subst hv; subst ht
      cases Option.some.inj he
      have hp := (hw.2.2.2.2.1.mem_subtype hm).toSharedRec hD hw.2.2.2.2.2.2.1.toL
      exact .mutBorrow rfl rfl hβ hf.pkill (.transRule hp hs.pkill)
  | mutLoanRight ht hs ih =>
      intro base Α allow he hw hD hl hh
      cases ht
      rename_i β inner
      cases β with
      | none =>
          simp only [LLBCA.LftCtx.kill_none] at ih
          refine .mutLoanRight rfl rfl ?_
          rw [LLBCA.LftCtx.kill_none]
          exact ih he hw hD hl.unfoldStep.2 hh
      | some β => exact hh.elim
  | shrLoanRight ht hs ih =>
      intro base Α allow he hw hD hl hh
      cases ht
      exact .shrLoanRight rfl rfl (ih he hw hD hl.unfoldStep.2 hh)
  | resLoanDeadRight ht hd hpc hcf hs ih =>
      intro base Α allow he hw hD hl hh
      cases ht
      exact .transRule (ih he hw hD (BC.Value.AllValidLifetimes.ofUnfoldStep ⟨hl.unfoldStep.2.1, hl.unfoldStep.2.2.2.2⟩) hh.resLoan_inner)
        (.resLoanDeadRight rfl rfl hd hpc hcf)
  | resBorrowRight ht hs ih =>
      intro base Α allow he hw hD hl hh
      cases ht
      exact .transRule (ih he hw hD (BC.Value.AllValidLifetimes.ofUnfoldStep ⟨hl.unfoldStep.2.1, hl.unfoldStep.2.2.2, hl.unfoldStep.2.2.1⟩) hh.resBorrow_inner)
        (.transRule (.resBorrowRight rfl rfl)
          (.resBorrow rfl rfl (.deadLe .empty) (.refl rfl) (.refl rfl) (.refl rfl)))
  | bot ht hc =>
      intro base Α allow he hw hD hl hh
      cases ht
      exact hh.elim
  | lit hv ht | var hv ht hx | tuple hv ht hlen hs ih
  | mutBorrow hv ht hge hc hs ih | cyclicMutBorrow hv ht hge hc hs
  | deadMutBorrow hv ht hge hc hs
  | shrBorrow hv ht hge hs | deadShrBorrow hv ht hge hs
  | mutLoan hv hle hm hs | virtualMutLoan hv hle hm hs | cyclicMutLoan hv hm hs
  | fakeMutLoan hv ht hle hs ih | virtualMutLoanSkip hv hs ih | fakeMutLoanSkip hv hs ih
  | shrLoan hv ht hs ih | box hv ht hs ih | botBot hv ht hc | botEnter hv hs ih
  | adt hv ht hd hα hlenτ hc hi hf hlen hs ih
  | cons hv ht hlenτ hc hlen hs ih | shrLoanLeft hv hs ih
  | resLoan hv hge hle hc hs hm hb ih | cyclicResLoan hv hle hm hs
  | activatedResLoan hv ht hd hc hs hp ih | activatedResBorrow hv ht hs ih
  | activatedResLoanSkip hv hs ih | activatedResBorrowSkip hv hs ih | fnPtr hv =>
      intro base Α allow he hw hD hl hh
      subst hv
      cases he

/-- `SharedSubtypeVTP.reserved_constructor_base` at `±Γ` (RC-18c: the promise premise of the
    reserved-borrow views is read at `±Γ_b`). -/
theorem SharedSubtypeVTP.reserved_constructor_base_pm
    {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ_b Γ : LLBCA.LftCtx} {v : Value} {τ : BC.Value}
    (h : SharedSubtypeVTP Γ_b D Δ Γ v τ) :
    ∀ {base : BC.Value} {Α : BC.LftSet} {allow : Bool},
      v.reservedViewBase = some base → v.WellFormed D Δ Γ Α allow →
      D.WellFormed → τ.AllValidLifetimes Γ → τ.ConstructorHead → Γ_b = Γ →
      SharedSubtypeGhostPol D Δ Γ (.pm Γ) base τ := by
  induction h with
  | symbolicElim hv | symbolicSubtype hv | ifThenElseTrue hv | ifThenElseFalse hv =>
      intro base Α allow he hw hD hl hh hΓb
      subst hv
      cases he
  | resBorrow hv hα hβ hm hf hs =>
      intro base Α allow he hw hD hl hh hΓb
      subst hv hΓb
      cases Option.some.inj he
      have hp := (hw.2.2.2.2.1.mem_subtypePm hm).toSharedRecPol hD hw.2.2.2.2.2.2.2.1.toL
      exact .transRule (.resBorrow rfl rfl hα hβ hp hf) hs
  | cyclicResBorrow hv ht hβ hm hf hs =>
      intro base Α allow he hw hD hl hh hΓb
      subst hv ht hΓb
      cases Option.some.inj he
      have hp := (hw.2.2.2.2.1.mem_subtypePm hm).toSharedRecPol hD hw.2.2.2.2.2.2.1.toL
      exact .mutBorrow rfl rfl hβ hf (.transRule hp hs)
  | mutLoanRight ht hs ih =>
      intro base Α allow he hw hD hl hh hΓb
      cases ht
      rename_i β inner
      cases β with
      | none =>
          simp only [LLBCA.LftCtx.kill_none] at ih
          refine .mutLoanRight rfl rfl ?_
          rw [LLBCA.LftCtx.kill_none]
          exact ih he hw hD hl.unfoldStep.2 hh hΓb
      | some β => exact hh.elim
  | shrLoanRight ht hs ih =>
      intro base Α allow he hw hD hl hh hΓb
      cases ht
      exact .shrLoanRight rfl rfl (ih he hw hD hl.unfoldStep.2 hh hΓb)
  | resLoanDeadRight ht hd hpc hcf hs ih =>
      intro base Α allow he hw hD hl hh hΓb
      cases ht
      exact .transRule (ih he hw hD (BC.Value.AllValidLifetimes.ofUnfoldStep ⟨hl.unfoldStep.2.1, hl.unfoldStep.2.2.2.2⟩) hh.resLoan_inner hΓb)
        (.resLoanDeadRight rfl rfl hd hpc hcf)
  | resBorrowRight ht hs ih =>
      intro base Α allow he hw hD hl hh hΓb
      cases ht
      exact .transRule (ih he hw hD (BC.Value.AllValidLifetimes.ofUnfoldStep ⟨hl.unfoldStep.2.1, hl.unfoldStep.2.2.2, hl.unfoldStep.2.2.1⟩) hh.resBorrow_inner hΓb)
        (.transRule (.resBorrowRight rfl rfl)
          (.resBorrow rfl rfl (.deadLe .empty) (.refl rfl) (.refl rfl) (.refl rfl)))
  | bot ht hc =>
      intro base Α allow he hw hD hl hh hΓb
      cases ht
      exact hh.elim
  | lit hv ht | var hv ht hx | tuple hv ht hlen hs ih
  | mutBorrow hv ht hge hc hs ih | cyclicMutBorrow hv ht hge hc hs
  | deadMutBorrow hv ht hge hc hs
  | shrBorrow hv ht hge hs | deadShrBorrow hv ht hge hs
  | mutLoan hv hle hm hs | virtualMutLoan hv hle hm hs | cyclicMutLoan hv hm hs
  | fakeMutLoan hv ht hle hs ih | virtualMutLoanSkip hv hs ih | fakeMutLoanSkip hv hs ih
  | shrLoan hv ht hs ih | box hv ht hs ih | botBot hv ht hc | botEnter hv hs ih
  | adt hv ht hd hα hlenτ hc hi hf hlen hs ih
  | cons hv ht hlenτ hc hlen hs ih | shrLoanLeft hv hs ih
  | resLoan hv hge hle hc hs hm hb ih | cyclicResLoan hv hle hm hs
  | activatedResLoan hv ht hd hc hs hp ih | activatedResBorrow hv ht hs ih
  | activatedResLoanSkip hv hs ih | activatedResBorrowSkip hv hs ih | fnPtr hv =>
      intro base Α allow he hw hD hl hh hΓb
      subst hv
      cases he

private def Value.reservedEntryChild : Value → Option Value
  | .resLoan _ _ _ _ _ child _ _ _ _ _
  | .activatedResLoan _ _ _ _ _ child
  | .activatedResBorrow _ _ _ _ child => some child
  | _ => none

private theorem SharedSubtypeVTP.constructor_reserved_child
    {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ_b Γ : LLBCA.LftCtx} {v : Value} {τ : BC.Value}
    (h : SharedSubtypeVTP Γ_b D Δ Γ v τ) :
    ∀ {child : Value}, v.reservedEntryChild = some child →
      v.AllValidLifetimes Γ → τ.AllValidLifetimes Γ → τ.ConstructorHead →
      τ.WellFormedL D Δ.toBC →
      SharedSubtypeVTP Γ_b D Δ Γ child τ := by
  induction h with
  | symbolicElim hv | symbolicSubtype hv | ifThenElseTrue hv | ifThenElseFalse hv =>
      intro child he hvl htl hh htw
      subst hv
      cases he
  | resLoan hv hge hle hc hs hm hb ih =>
      intro child he hvl htl hh htw
      cases hv
      have hd := hb.pkill.constructor_resLoan_dead rfl htl hh
      rw [BC.LftVar.toFree?_monadLift] at hd
      exact (not_dead_of_live_le hvl.2.2.1 hle hd).elim
  | activatedResLoanSkip hv hs ih | activatedResBorrowSkip hv hs ih =>
      intro child he hvl htl hh htw
      cases hv
      cases Option.some.inj he
      exact hs
  | mutLoanRight ht hs ih =>
      intro child he hvl htl hh htw
      cases ht
      rename_i α inner
      cases α with
      | none => exact .mutLoanRight rfl (ih he hvl htl.unfoldStep.2 hh
          (BC.Value.WellFormedL.mutLoan_iff.mp htw))
      | some => exact hh.elim
  | shrLoanRight ht hs ih =>
      intro child he hvl htl hh htw
      cases ht
      exact .shrLoanRight rfl (ih he hvl htl.unfoldStep.2 hh (BC.Value.WellFormedL.shrLoan_iff.mp htw))
  | activatedResLoan hv ht hd hc hs hp ih =>
      intro child he hvl htl hh htw
      cases hv
      cases Option.some.inj he
      cases ht
      simp only [BC.Value.WellFormedL] at htw
      exact .resLoanDeadRight rfl hd htw.1 (htw.1.symm.trans htw.2.1) hp
  | activatedResBorrow hv ht hs ih =>
      intro child he hvl htl hh htw
      cases hv
      cases Option.some.inj he
      exact .resBorrowRight ht hs
  | resLoanDeadRight ht hd hpc hcf hs ih =>
      intro child he hvl htl hh htw
      cases ht
      simp only [BC.Value.WellFormedL] at htw
      exact .resLoanDeadRight rfl hd hpc hcf
        (ih he hvl (BC.Value.AllValidLifetimes.ofUnfoldStep ⟨htl.unfoldStep.2.1, htl.unfoldStep.2.2.2.2⟩) hh.resLoan_inner
          (BC.Value.WellFormedL.mutLoan_iff.mpr htw.2.2.2.2))
  | resBorrowRight ht hs ih =>
      intro child he hvl htl hh htw
      cases ht
      simp only [BC.Value.WellFormedL] at htw
      exact .resBorrowRight rfl
        (ih he hvl (BC.Value.AllValidLifetimes.ofUnfoldStep ⟨htl.unfoldStep.2.1, htl.unfoldStep.2.2.2, htl.unfoldStep.2.2.1⟩) hh.resBorrow_inner
          (BC.Value.WellFormedL.mutBorrow_iff.mpr ⟨htw.1.symm, htw.2.2, htw.2.1⟩))
  | bot ht hc =>
      intro child he hvl htl hh htw
      cases ht
      exact hh.elim
  | lit hv ht | var hv ht hx | tuple hv ht hlen hs ih
  | mutBorrow hv ht hge hc hs ih | cyclicMutBorrow hv ht hge hc hs
  | deadMutBorrow hv ht hge hc hs
  | shrBorrow hv ht hge hs | deadShrBorrow hv ht hge hs
  | mutLoan hv hle hm hs | virtualMutLoan hv hle hm hs | cyclicMutLoan hv hm hs
  | fakeMutLoan hv ht hle hs ih | virtualMutLoanSkip hv hs ih | fakeMutLoanSkip hv hs ih
  | shrLoan hv ht hs ih | box hv ht hs ih | botBot hv ht hc | botEnter hv hs ih
  | adt hv ht hd hα hlenτ hc hi hf hlen hs ih
  | cons hv ht hlenτ hc hlen hs ih | shrLoanLeft hv hs ih
  | resBorrow hv hle hge hm hc hs | cyclicResLoan hv hle hm hs
  | cyclicResBorrow hv ht hge hm hc hs | fnPtr hv =>
      intro child he hvl htl hh htw
      cases hv
      cases he

private theorem SharedSubtypeVTP.conditional_constructor_child
    {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ_b Γ : LLBCA.LftCtx} {v : Value} {τ : BC.Value}
    (h : SharedSubtypeVTP Γ_b D Δ Γ v τ) :
    ∀ {s b child pin other}, v = .ifThenElse s b child pin other →
      τ.AllValidLifetimes Γ → τ.ConstructorHead →
      SharedSubtypeVTP Γ_b D Δ Γ child τ := by
  induction h with
  | ifThenElseTrue hv ht hc ho ih | ifThenElseFalse hv ht ho hc ih =>
      intro s b child pin other he hl hh
      cases ht
      exact hh.elim
  | mutLoanRight ht hs ih =>
      intro s b child pin other he hl hh
      cases ht
      rename_i α inner
      cases α with
      | none => exact .mutLoanRight rfl (ih he hl.unfoldStep.2 hh)
      | some α => exact hh.elim
  | shrLoanRight ht hs ih =>
      intro s b child pin other he hl hh
      cases ht
      exact .shrLoanRight rfl (ih he hl.unfoldStep.2 hh)
  | resLoanDeadRight ht hd hpc hcf hs ih =>
      intro s b child pin other he hl hh
      cases ht
      exact .resLoanDeadRight rfl hd hpc hcf
        (ih he (BC.Value.AllValidLifetimes.ofUnfoldStep ⟨hl.unfoldStep.2.1, hl.unfoldStep.2.2.2.2⟩) hh.resLoan_inner)
  | resBorrowRight ht hs ih =>
      intro s b child pin other he hl hh
      cases ht
      exact .resBorrowRight rfl
        (ih he (BC.Value.AllValidLifetimes.ofUnfoldStep ⟨hl.unfoldStep.2.1, hl.unfoldStep.2.2.2, hl.unfoldStep.2.2.1⟩) hh.resBorrow_inner)
  | bot ht hc =>
      intro s b child pin other he hl hh
      cases ht
      exact hh.elim
  | lit hv | var hv | tuple hv | box hv | adt hv | cons hv
  | mutBorrow hv | cyclicMutBorrow hv | deadMutBorrow hv
  | shrBorrow hv | deadShrBorrow hv
  | mutLoan hv | virtualMutLoan hv | cyclicMutLoan hv | fakeMutLoan hv
  | virtualMutLoanSkip hv | fakeMutLoanSkip hv | shrLoan hv | shrLoanLeft hv
  | resLoan hv | resBorrow hv | cyclicResLoan hv | cyclicResBorrow hv
  | activatedResLoan hv | activatedResBorrow hv | activatedResLoanSkip hv
  | activatedResBorrowSkip hv | botBot hv | botEnter hv | symbolicElim hv
  | symbolicSubtype hv | fnPtr hv =>
      intro s b child pin other he hl hh
      cases hv
      cases he

/-- Constructor-sensitive shared observations move forward along an actual
    transparent continuation. This does not claim arbitrary shared-view
    determinism or a reverse image bound. -/
theorem PlaceEval.constructor_observation_forward
    {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : LLBCA.LftCtx} {Ω : Env}
    {pre π : Path} {v out : Value} {P : Projs} {k : Capa} {τ : BC.Value}
    (hwf : Env.WellFormedAndLive D Δ Γ Ω)
    (hp : PlaceEval Γ Ω pre v P k out π) (hP : P = [])
    (hr : EnvRead Ω pre v) (hs : SharedSubtypeVT D Δ Γ v τ)
    (htl : τ.AllValidLifetimes Γ) (hh : τ.ConstructorHead) :
    SharedSubtypeVT D Δ Γ out τ := by
  induction hp with
  | ifThenElse hv hp ih =>
      cases hv
      exact ih hP (hr.append (.ifThenElse rfl rfl (.base rfl rfl)))
        (hs.conditional_constructor_child rfl htl hh)
  | base hQ hv => cases hv; exact hs
  | derefBox hv hQ hp ih | derefMutBorrow hv hQ hk hp ih
  | derefMutBorrowDerefCapa hv hQ hk hle hp ih
  | fieldTuple hv hi hQ hp ih | fieldAdt hv hi hQ hp ih
  | cyclicResBorrow hv hQ hk hl hp ih =>
      cases hP
      cases hQ
  | derefShrBorrow hv hl hk hp ih => cases hP
  | enterSharedLoan hv hk hp ih =>
      cases hv
      exact ih hP (hr.append (Read.shrLoan rfl rfl (.base rfl rfl)))
        (hs.constructor_child rfl (Env.wellFormed_read_at hwf.bindingsWf hr)
          (hwf.allLive_of_envRead hr) htl hh)
  | enterVirtualMutLoan hv hk hp ih =>
      cases hv
      exact ih hP (hr.append (Read.virtualMutLoan rfl rfl (.base rfl rfl)))
        (hs.constructor_child rfl (Env.wellFormed_read_at hwf.bindingsWf hr)
          (hwf.allLive_of_envRead hr) htl hh)
  | enterFakeMutLoan hv hp ih =>
      cases hv
      exact ih hP (hr.append (Read.fakeMutLoan rfl rfl (.base rfl rfl)))
        (hs.constructor_child rfl (Env.wellFormed_read_at hwf.bindingsWf hr)
          (hwf.allLive_of_envRead hr) htl hh)
  | enterVirtualBottom hv hp ih =>
      cases hv
      exact ih hP (hr.append (Read.bot rfl rfl (.base rfl rfl)))
        (hs.constructor_child rfl (Env.wellFormed_read_at hwf.bindingsWf hr)
          (hwf.allLive_of_envRead hr) htl hh)
  | enterReservedLoan hv hk hp ih =>
      cases hv
      exact ih hP (hr.append (Read.resLoan rfl rfl (.base rfl rfl)))
        (hs.constructor_reserved_child rfl (hwf.allLive_of_envRead hr) htl hh
          (hs.wellFormed hwf.declsWf (Env.wellFormed_read_at hwf.bindingsWf hr)))
  | enterActivatedResLoan hv hp ih =>
      cases hv
      exact ih hP (hr.append (Read.activatedResLoan rfl rfl (.base rfl rfl)))
        (hs.constructor_reserved_child rfl (hwf.allLive_of_envRead hr) htl hh
          (hs.wellFormed hwf.declsWf (Env.wellFormed_read_at hwf.bindingsWf hr)))
  | enterActivatedResBorrow hv hp ih =>
      cases hv
      exact ih hP (hr.append (Read.activatedResBorrow rfl rfl (.base rfl rfl)))
        (hs.constructor_reserved_child rfl (hwf.allLive_of_envRead hr) htl hh
          (hs.wellFormed hwf.declsWf (Env.wellFormed_read_at hwf.bindingsWf hr)))
  | cyclicMutLoan hv hb hp ih =>
      cases hv
      have hbase := hs.cml_constructor_base_pm rfl
        (Env.wellFormed_read_at hwf.bindingsWf hr) hwf.declsWf htl hh rfl
      have hrchild := hb.append (Read.cyclicMutBorrow rfl rfl (.base rfl rfl))
      have hcw := Env.wellFormed_read_at hwf.bindingsWf hrchild
      have himage := hwf.toWellFormed.cml_payload_view hwf.declsWf hr hb (List.mem_cons_self)
      have hbound := SharedSubtypeMixed.transRule himage hbase
      exact ih hP hrchild ((hwf.sharedSubtype_refl hrchild rfl).transGhost hwf.declsWf hcw
        hbound)

end BorrowCheck.LLBCA

namespace BorrowCheck.BC

private def accessReady (kind : Nat) (Γ : LftCtx) : Value → Prop
  | .box _ => kind = 0
  | .tuple _ => kind = 1
  | .mutBorrow α _ _ => kind = 2 ∧ ¬ LftDead Γ (LftVar.toFree? α)
  | .shrBorrow α _ => kind = 3 ∧ ¬ LftDead Γ (LftVar.toFree? α)
  | .mutLoan α v => LftDead Γ (LftVar.toFree? α) ∧ accessReady kind Γ v
  | .shrLoan _ v => accessReady kind Γ v
  | .resLoan _ _ _ β f => LftDead Γ (LftVar.toFree? β) ∧ accessReady kind Γ f
  | .resBorrow α _ β _ => kind = 2 ∧ LftDead Γ (LftVar.toFree? α) ∧ ¬ LftDead Γ (LftVar.toFree? β)
  | _ => False

private theorem SharedSubtype.accessReady_back
    {D : DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx} {v w : Value}
    (h : SharedSubtype D Δ Γ v w) (kind : Nat) :
    accessReady kind Γ w → accessReady kind Γ v := by
  apply SharedSubtype.recShared (t := h)
    (motive_1 := fun Γ v w _ => accessReady kind Γ w → accessReady kind Γ v)
    (motive_2 := fun _ _ _ _ _ => True)
  case fnPtr =>
    intros; subst_vars
    simp_all only [accessReady]
  case literalValue =>
    intros; subst_vars
    simp_all only [Literal.Val.toType, accessReady]
  case symbolicElim | symbolicSubtype | ifThenElse =>
    intros; subst_vars
    simp_all only [accessReady]
  case refl => intro Γ v w he hh; simpa only [he] using hh
  case transRule => intro Γ v u w h₀ h₁ ih₀ ih₁ hh; exact ih₀ (ih₁ hh)
  case resLoan =>
      intros; rename_i hv hw _ hβ _ _ _ _ ihf hh
      subst hv; subst hw
      simp only [accessReady, LftVar.toFree?_monadLift] at hh ⊢
      exact ⟨.leDead hh.1 hβ, ihf hh.2⟩
  case resLoanActivate | resLoanDeadRight =>
      intros; subst_vars; assumption
  case resBorrow =>
      intros; rename_i hv hw hα hβ _ _ _ _ hh
      subst hv; subst hw
      simp only [accessReady, LftVar.toFree?_monadLift] at hh ⊢
      exact ⟨hh.1, .leDead hh.2.1 hα, fun hd => hh.2.2 (.leDead hd hβ)⟩
  case resBorrowActivate =>
      intros; rename_i hv hw hd hh
      subst hv; subst hw
      simp only [accessReady, LftVar.toFree?_monadLift] at hh ⊢
      exact ⟨hh.1, hd, hh.2⟩
  case resBorrowRight =>
      intros; rename_i hv hw hh
      subst hv; subst hw
      simp only [accessReady, LftVar.toFree?_monadLift] at hh ⊢
      exact ⟨hh.1, hh.2.2⟩
  case mutBorrow =>
      intros; rename_i hv hw hl _ _ _ _ hh
      subst hv; subst hw
      simp only [accessReady, LftVar.toFree?_monadLift] at hh ⊢
      exact ⟨hh.1, fun hd => hh.2 (.leDead hd hl)⟩
  case shrBorrow =>
      intros; rename_i hv hw hl _ _ hh
      subst hv; subst hw
      simp only [accessReady, LftVar.toFree?_monadLift] at hh ⊢
      exact ⟨hh.1, fun hd => hh.2 (.leDead hd hl)⟩
  case box =>
      intros; rename_i hv hw _ _ hh
      subst hv; subst hw
      exact hh
  case tuple =>
      intros; rename_i hv hw _ _ _ hh
      subst hv; subst hw
      exact hh
  case bot =>
      intros; rename_i hw _ hh
      subst hw
      exact hh.elim
  case mutLoan =>
      intros; rename_i hv hw hl _ ih hh
      subst hv; subst hw
      simp only [accessReady, LftVar.toFree?_monadLift] at hh ⊢
      exact ⟨.leDead hh.1 hl, ih hh.2⟩
  case shrLoan =>
      intros; rename_i hv hw _ ih hh
      subst hv; subst hw
      exact ih hh
  case mutLoanDeadLeft =>
      intros; rename_i hv hw hd _ ih hh
      subst hv; subst hw
      simp only [accessReady, LftVar.toFree?_monadLift] at hh ⊢
      exact ⟨hd, ih hh⟩
  case shrLoanLeft =>
      intros; rename_i hv hw _ ih hh
      subst hv; subst hw
      exact ih hh
  case mutLoanRight =>
      intros; rename_i hv hw _ ih hh
      subst hv; subst hw
      simp only [accessReady, LftVar.toFree?_monadLift] at hh ⊢
      have he := LftCtx.kill_eq_of_dead hh.1
      have hb := ih (by simpa only [he] using hh.2)
      simpa only [he] using hb
  case shrLoanRight =>
      intros; rename_i hv hw _ ih hh
      subst hv; subst hw
      exact ih hh
  case adt | cons | consAdt | adtStruct =>
      intros; subst_vars
      simp_all only [accessReady]
  case covariant => intros; trivial
  case contravariant => intros; trivial
  case invariant => intros; trivial

def accessHead : Value → Value
  | .mutLoan _ v | .shrLoan _ v => accessHead v
  | .resLoan _ _ _ _ f => accessHead f
  | .resBorrow _ p β f => .mutBorrow β f p
  | v => v

private theorem accessHead_subtype
    {D : DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx} {kind : Nat} {v : Value}
    (hw : v.WellFormedL D Δ) (hcl : v.LCv []) (hr : accessReady kind Γ v) :
    SharedSubtype D Δ Γ v (accessHead v) := by
  cases v with
  | mutLoan α v =>
      obtain ⟨a, rfl⟩ := LftVar.exists_monadLift_of_closed hcl.1
      simp only [accessReady, LftVar.toFree?_monadLift] at hr
      exact .mutLoanDeadLeft rfl rfl hr.1
        (accessHead_subtype (Value.WellFormedL.mutLoan_iff.mp hw) hcl.2 hr.2)
  | shrLoan α v =>
      obtain ⟨a, rfl⟩ := LftVar.exists_monadLift_of_closed hcl.1
      exact .shrLoanLeft rfl rfl
        (accessHead_subtype (Value.WellFormedL.shrLoan_iff.mp hw) hcl.2 hr)
  | resLoan α p c β f =>
      obtain ⟨a, rfl⟩ := LftVar.exists_monadLift_of_closed hcl.1
      obtain ⟨b, rfl⟩ := LftVar.exists_monadLift_of_closed hcl.2.2.2.1
      simp only [accessReady, LftVar.toFree?_monadLift] at hr
      have hw := Value.WellFormedL.resLoan_iff.mp hw
      exact .transRule
        (.resLoan (α' := none) rfl rfl (.deadLe .empty) (.refl rfl) (.refl rfl) (.refl rfl)
          (.refl rfl))
        (.transRule (.resLoanActivate rfl rfl .empty hw.1 (hw.1.symm.trans hw.2.1))
          (.mutLoanDeadLeft rfl rfl hr.1 (accessHead_subtype hw.2.2.2.2 hcl.2.2.2.2 hr.2)))
  | resBorrow α p β f =>
      obtain ⟨a, rfl⟩ := LftVar.exists_monadLift_of_closed hcl.1
      obtain ⟨b, rfl⟩ := LftVar.exists_monadLift_of_closed hcl.2.2.1
      simp only [accessReady, LftVar.toFree?_monadLift] at hr
      exact .resBorrowActivate rfl rfl hr.2.1
  | lit | var | tuple | mutBorrow | shrBorrow | box | adt | cons | bot
  | symbolic | ifThenElse | fnPtr => exact .refl rfl
termination_by sizeOf v
decreasing_by
  all_goals
    remove_invImage_assumptions
    subst_vars
    simp_wf
    omega

private theorem accessHead_fields {Γ : LftCtx} {v : Value} {kind : Nat}
    (hr : accessReady kind Γ v) :
    ∀ k, accessFields k Γ (accessHead v) = accessFields k Γ v := by
  classical
  cases v with
  | mutLoan α v =>
      intro k
      simpa only [accessHead, accessFields, if_pos hr.1] using accessHead_fields hr.2 k
  | shrLoan α v =>
      intro k
      exact accessHead_fields (v := v) hr k
  | resLoan α p c β f =>
      intro k
      simpa only [accessHead, accessFields, if_pos hr.1] using accessHead_fields hr.2 k
  | resBorrow α p β f =>
      intro k
      simp only [accessHead, accessFields]
  | lit | var | tuple | mutBorrow | shrBorrow | box | adt | cons | bot
  | symbolic | ifThenElse | fnPtr => intro k; rfl
termination_by sizeOf v
decreasing_by
  all_goals
    remove_invImage_assumptions
    subst_vars
    simp_wf
    omega

private theorem accessHead_promiseField {Γ : LftCtx} {v : Value} {kind : Nat}
    (hr : accessReady kind Γ v) :
    promiseField Γ (accessHead v) = promiseField Γ v := by
  classical
  cases v with
  | mutLoan α v =>
      simpa only [accessHead, promiseField, if_pos hr.1] using accessHead_promiseField hr.2
  | shrLoan α v =>
      exact accessHead_promiseField (v := v) hr
  | resLoan α p c β f =>
      simpa only [accessHead, promiseField, if_pos hr.1] using accessHead_promiseField hr.2
  | resBorrow α p β f =>
      simp only [accessHead, promiseField]
  | lit | var | tuple | mutBorrow | shrBorrow | box | adt | cons | bot
  | symbolic | ifThenElse | fnPtr => rfl
termination_by sizeOf v

private def AccessHeadForm (Γ : LftCtx) (kind : Nat) (v : Value) : Prop :=
  match kind with
  | 0 => ∃ c, v = .box c
  | 1 => ∃ fs, v = .tuple fs
  | 2 => ∃ (α : Lifetime) (p c : Value), v = .mutBorrow (some (.free α)) p c ∧ ¬ LftDead Γ (some α)
  | 3 => ∃ (α : Lifetime) (c : Value), v = .shrBorrow (some (.free α)) c ∧ ¬ LftDead Γ (some α)
  | _ => False

private theorem accessHead_form {Γ : LftCtx} {v : Value} {kind : Nat}
    (hr : accessReady kind Γ v) : AccessHeadForm Γ kind (accessHead v) := by
  cases v with
  | box c => cases hr; exact ⟨c, rfl⟩
  | tuple fs => cases hr; exact ⟨fs, rfl⟩
  | mutBorrow α p c =>
      obtain ⟨rfl, hd⟩ := hr
      cases α with
      | none => exact (hd .empty).elim
      | some α =>
          cases α with
          | free a => exact ⟨a, p, c, rfl, hd⟩
          | bound b => exact (hd .empty).elim
  | shrBorrow α c =>
      obtain ⟨rfl, hd⟩ := hr
      cases α with
      | none => exact (hd .empty).elim
      | some α =>
          cases α with
          | free a => exact ⟨a, c, rfl, hd⟩
          | bound b => exact (hd .empty).elim
  | resBorrow α p β f =>
      obtain ⟨rfl, _, hd⟩ := hr
      cases β with
      | none => exact (hd .empty).elim
      | some β =>
          cases β with
          | free b => exact ⟨b, f, p, rfl, hd⟩
          | bound b => exact (hd .empty).elim
  | mutLoan α c => exact accessHead_form (v := c) hr.2
  | shrLoan α c => exact accessHead_form (v := c) hr
  | resLoan α p c β f => exact accessHead_form (v := f) hr.2
  | lit | var | adt | cons | bot | symbolic | ifThenElse | fnPtr => exact hr.elim
termination_by sizeOf v
decreasing_by
  all_goals
    remove_invImage_assumptions
    subst_vars
    simp_wf
    omega

private theorem SharedSubtype.accessFields_compare
    {D : DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx} {source target : Value}
    {kind : Nat} {α β : Option Lifetime} {fs gs : List Value}
    (h : SharedSubtype D Δ Γ source target)
    (hs : accessFields kind Γ source = some (α, fs))
    (ht : accessFields kind Γ target = some (β, gs)) :
    LftGe Γ α β ∧ List.Forall₂ (SharedSubtype D Δ Γ) fs gs := by
  obtain ⟨α', fs', he, hge, hfields⟩ := h.preserves_accessFields kind β gs ht
  have heq := Option.some.inj (hs.symm.trans he)
  cases heq
  exact ⟨hge, hfields⟩

theorem SharedSubtype.box_source_viewRec
    {D : DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx} {source target : Value}
    (hw : source.WellFormedL D Δ) (hcl : source.LCv [])
    (h : SharedSubtype D Δ Γ source (.box target)) :
    ∃ c, accessHead source = .box c ∧ SharedSubtype D Δ Γ source (.box c) ∧
      SharedSubtype D Δ Γ c target := by
  have hr := h.accessReady_back 0 rfl
  obtain ⟨c, he⟩ := accessHead_form hr
  have ha : accessFields 0 Γ source = some (none, [c]) := by
    rw [← accessHead_fields hr 0, he]
    rfl
  have hs := (h.accessFields_compare ha rfl).2
  exact ⟨c, he, he ▸ accessHead_subtype hw hcl hr, hs.get (i := 0) (by simp) (by simp)⟩

theorem SharedSubtype.box_source_view
    {D : DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx} {source target : Value}
    (hw : source.WellFormed D Δ) (h : SharedSubtype D Δ Γ source (.box target)) :
    ∃ c, accessHead source = .box c ∧ SharedSubtype D Δ Γ source (.box c) ∧
      SharedSubtype D Δ Γ c target :=
  h.box_source_viewRec hw.toL (Value.ClosedIn.toLCvIn source [] (hw.closed))

theorem SharedSubtype.tuple_source_viewRec
    {D : DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx} {source : Value} {target : List Value}
    (hw : source.WellFormedL D Δ) (hcl : source.LCv [])
    (h : SharedSubtype D Δ Γ source (.tuple target)) :
    ∃ fs, accessHead source = .tuple fs ∧ SharedSubtype D Δ Γ source (.tuple fs) ∧
      List.Forall₂ (SharedSubtype D Δ Γ) fs target := by
  have hr := h.accessReady_back 1 rfl
  obtain ⟨fs, he⟩ := accessHead_form hr
  have ha : accessFields 1 Γ source = some (none, fs) := by
    rw [← accessHead_fields hr 1, he]
    rfl
  exact ⟨fs, he, he ▸ accessHead_subtype hw hcl hr, (h.accessFields_compare ha rfl).2⟩

theorem SharedSubtype.tuple_source_view
    {D : DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx} {source : Value} {target : List Value}
    (hw : source.WellFormed D Δ) (h : SharedSubtype D Δ Γ source (.tuple target)) :
    ∃ fs, accessHead source = .tuple fs ∧ SharedSubtype D Δ Γ source (.tuple fs) ∧
      List.Forall₂ (SharedSubtype D Δ Γ) fs target :=
  h.tuple_source_viewRec hw.toL (Value.ClosedIn.toLCvIn source [] (hw.closed))

theorem SharedSubtype.mutBorrow_source_viewRec
    {D : DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx} {source promise target : Value} {β : Lifetime}
    (hw : source.WellFormedL D Δ) (hcl : source.LCv []) (hl : LftLive Γ β)
    (h : SharedSubtype D Δ Γ source (.mutBorrow (some (.free β)) promise target)) :
    ∃ (α : Lifetime) (p c : Value), accessHead source = .mutBorrow (some (.free α)) p c ∧
      SharedSubtype D Δ Γ source (.mutBorrow (some (.free α)) p c) ∧
      LftGe Γ (some α) (some β) ∧ SharedSubtype D Δ Γ promise p ∧
      SharedSubtype D Δ Γ c target := by
  classical
  have hdβ : ¬ LftDead Γ (some β) := LftLiveOpt.not_dead hl
  have hr := h.accessReady_back 2 ⟨rfl, hdβ⟩
  obtain ⟨α, p, c, he, hdα⟩ := accessHead_form hr
  have hn : SharedSubtype D Δ Γ source (.mutBorrow (some (.free α)) p c) :=
    he ▸ accessHead_subtype hw hcl hr
  have ha : accessFields 2 Γ source = some (some α, [c]) := by
    rw [← accessHead_fields hr 2, he]
    simp only [accessFields, ↓reduceIte, LftVar.toFree?, hdα, ↓reduceIte]
  have hb : accessFields 2 Γ (.mutBorrow (some (.free β)) promise target) =
      some (some β, [target]) := by
    simp only [accessFields, ↓reduceIte, LftVar.toFree?, hdβ, ↓reduceIte]
  obtain ⟨hge, hfields⟩ := h.accessFields_compare ha hb
  obtain ⟨p₀, hp₀, hpromise⟩ := h.preserves_promiseField promise
    (by simp only [promiseField, LftVar.toFree?, hdβ, ↓reduceIte])
  rw [← accessHead_promiseField hr, he] at hp₀
  simp only [promiseField, LftVar.toFree?, hdα, ↓reduceIte, Option.some.injEq] at hp₀
  subst hp₀
  exact ⟨α, p, c, he, hn, hge, hpromise, hfields.get (i := 0) (by simp) (by simp)⟩

theorem SharedSubtype.mutBorrow_source_view
    {D : DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx} {source promise target : Value} {β : Lifetime}
    (hw : source.WellFormed D Δ) (hl : LftLive Γ β)
    (h : SharedSubtype D Δ Γ source (.mutBorrow (some (.free β)) promise target)) :
    ∃ (α : Lifetime) (p c : Value), accessHead source = .mutBorrow (some (.free α)) p c ∧
      SharedSubtype D Δ Γ source (.mutBorrow (some (.free α)) p c) ∧
      LftGe Γ (some α) (some β) ∧ SharedSubtype D Δ Γ promise p ∧
      SharedSubtype D Δ Γ c target :=
  h.mutBorrow_source_viewRec hw.toL (Value.ClosedIn.toLCvIn source [] (hw.closed)) hl

theorem SharedSubtype.shrBorrow_source_viewRec
    {D : DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx} {source target : Value} {β : Lifetime}
    (hw : source.WellFormedL D Δ) (hcl : source.LCv []) (hl : LftLive Γ β)
    (h : SharedSubtype D Δ Γ source (.shrBorrow (some (.free β)) target)) :
    ∃ (α : Lifetime) (c : Value), accessHead source = .shrBorrow (some (.free α)) c ∧
      SharedSubtype D Δ Γ source (.shrBorrow (some (.free α)) c) ∧
      LftGe Γ (some α) (some β) ∧ SharedSubtype D Δ Γ c target := by
  have hdβ : ¬ LftDead Γ (some β) := LftLiveOpt.not_dead hl
  have hr := h.accessReady_back 3 ⟨rfl, hdβ⟩
  obtain ⟨α, c, he, hdα⟩ := accessHead_form hr
  have ha : accessFields 3 Γ source = some (some α, [c]) := by
    rw [← accessHead_fields hr 3, he]
    simp only [accessFields, ↓reduceIte, LftVar.toFree?, hdα, ↓reduceIte]
  have hb : accessFields 3 Γ (.shrBorrow (some (.free β)) target) =
      some (some β, [target]) := by
    simp only [accessFields, ↓reduceIte, LftVar.toFree?, hdβ, ↓reduceIte]
  obtain ⟨hge, hfields⟩ := h.accessFields_compare ha hb
  exact ⟨α, c, he, he ▸ accessHead_subtype hw hcl hr, hge,
    hfields.get (i := 0) (by simp) (by simp)⟩

theorem SharedSubtype.shrBorrow_source_view
    {D : DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx} {source target : Value} {β : Lifetime}
    (hw : source.WellFormed D Δ) (hl : LftLive Γ β)
    (h : SharedSubtype D Δ Γ source (.shrBorrow (some (.free β)) target)) :
    ∃ (α : Lifetime) (c : Value), accessHead source = .shrBorrow (some (.free α)) c ∧
      SharedSubtype D Δ Γ source (.shrBorrow (some (.free α)) c) ∧
      LftGe Γ (some α) (some β) ∧ SharedSubtype D Δ Γ c target :=
  h.shrBorrow_source_viewRec hw.toL (Value.ClosedIn.toLCvIn source [] (hw.closed)) hl

theorem Value.accessHead_LC {A : List Nat} {v : Value}
    (h : v.ClosedIn A) : (accessHead v).ClosedIn A := by
  cases v with
  | mutLoan α c | shrLoan α c => exact accessHead_LC (v := c) h.2
  | resLoan α p c β f => exact accessHead_LC (v := f) h.2.2.2.2
  | resBorrow α p β f => exact ⟨h.2.2.1, h.2.2.2, h.2.1⟩
  | lit | var | tuple | mutBorrow | shrBorrow | box | adt | cons | bot
  | symbolic | ifThenElse | fnPtr => exact h
termination_by sizeOf v
decreasing_by
  all_goals
    remove_invImage_assumptions
    decreasing_tactic

/-- `Value.accessHead_LC` outside the layout annotations. -/
theorem Value.accessHead_LCv {A : List Nat} {v : Value}
    (h : v.LCv A) : (accessHead v).LCv A := by
  cases v with
  | mutLoan α c | shrLoan α c => exact accessHead_LCv (v := c) h.2
  | resLoan α p c β f => exact accessHead_LCv (v := f) h.2.2.2.2
  | resBorrow α p β f => exact ⟨h.2.2.1, h.2.2.2, h.2.1⟩
  | lit | var | tuple | mutBorrow | shrBorrow | box | adt | cons | bot
  | symbolic | ifThenElse | fnPtr => exact h
termination_by sizeOf v
decreasing_by
  all_goals
    remove_invImage_assumptions
    decreasing_tactic

theorem Value.accessHead_allLive {Γ : LftCtx} {v : Value}
    (h : v.AllValidLifetimes Γ) : (accessHead v).AllValidLifetimes Γ := by
  cases v with
  | mutLoan α c | shrLoan α c => exact accessHead_allLive (v := c) h.unfoldStep.2
  | resLoan α p c β f => exact accessHead_allLive (v := f) h.unfoldStep.2.2.2.2
  | resBorrow α p β f => exact (BC.Value.AllValidLifetimes.ofUnfoldStep ⟨h.unfoldStep.2.1, h.unfoldStep.2.2.2, h.unfoldStep.2.2.1⟩)
  | lit | var | tuple | mutBorrow | shrBorrow | box | adt | cons | bot
  | symbolic | ifThenElse | fnPtr => exact h
termination_by sizeOf v
decreasing_by
  all_goals
    remove_invImage_assumptions
    decreasing_tactic

theorem Value.accessHead_size_le (v : Value) : sizeOf (accessHead v) ≤ sizeOf v := by
  cases v with
  | mutLoan α c | shrLoan α c =>
      have hi := Value.accessHead_size_le c
      simp only [accessHead] at *
      simp at ⊢
      omega
  | resLoan α p c β f =>
      have hi := Value.accessHead_size_le f
      simp only [accessHead] at *
      simp at ⊢
      omega
  | resBorrow α p β f =>
      simp only [accessHead]
      simp
      omega
  | lit | var | tuple | mutBorrow | shrBorrow | box | adt | cons | bot | symbolic | ifThenElse | fnPtr =>
      exact Nat.le_refl _
termination_by sizeOf v
decreasing_by
  all_goals
    remove_invImage_assumptions
    decreasing_tactic

theorem Value.accessHead_size_lt_resLoan {α β : Option LftVar} {p c f : Value} :
    sizeOf (accessHead (.resLoan α p c β f)) < sizeOf (Value.resLoan α p c β f) := by
  have hi := Value.accessHead_size_le f
  simp only [accessHead]
  simp at ⊢
  omega

private theorem constructorHead_ready {Γ : LftCtx} {v : Value}
    (hl : v.AllValidLifetimes Γ) (hh : v.ObservationHead) :
    LLBCA.sharedAdtHead Γ v = true ∨ ∃ kind, accessReady kind Γ v := by
  cases v with
  | box => exact .inr ⟨0, rfl⟩
  | tuple => exact .inr ⟨1, rfl⟩
  | mutBorrow α p c =>
      cases α with
      | none => exact hh.elim
      | some α => exact .inr ⟨2, rfl, LftLiveOptV.not_dead_toFree hl.unfoldStep.1 (by simp)⟩
  | shrBorrow α c =>
      cases α with
      | none => exact hh.elim
      | some α => exact .inr ⟨3, rfl, LftLiveOptV.not_dead_toFree hl.unfoldStep.1 (by simp)⟩
  | adt | cons => exact .inl rfl
  | lit | var | resBorrow | resLoan | mutLoan | shrLoan | bot | symbolic | ifThenElse | fnPtr => exact hh.elim

theorem SharedSubtype.constructor_resBorrow_dead
    {D : DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx}
    {α β : Option LftVar} {p f target : Value}
    (h : SharedSubtype D Δ Γ (.resBorrow α p β f) target)
    (hl : target.AllValidLifetimes Γ) (hh : target.ObservationHead) :
    LftDead Γ (LftVar.toFree? α) := by
  rcases constructorHead_ready hl hh with ha | ⟨kind, hr⟩
  · have hn := LLBCA.sharedAdtHead_back h ha
    cases hn
  · exact (h.accessReady_back kind hr).2.1

end BorrowCheck.BC

namespace BorrowCheck.LLBCA

/-- `accessReady` is reflected backwards along `⊢_G ≤ˢ` (the mixed `accessReady_back`). -/
private theorem SharedSubtypeMixed.accessReady_back
    {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx} {G : Finset Lifetime} {v w : BC.Value}
    (h : SharedSubtypeMixed D Δ Γ G .circ v w) (kind : Nat) :
    BC.accessReady kind Γ w → BC.accessReady kind Γ v := by
  refine @SharedSubtypeMixed.rec D Δ
    (motive_1 := fun Γ _ ε v w _ => ε = .circ → BC.accessReady kind Γ w → BC.accessReady kind Γ v)
    (motive_2 := fun _ _ _ _ _ _ _ => True)
    ?refl ?transRule ?literalValue ?mutBorrow ?shrBorrow ?mutLoan ?shrLoan ?resBorrow
    ?resBorrowActivate ?resBorrowRight ?resLoan ?resLoanActivate ?resLoanDeadRight ?box ?bot
    ?mutLoanDeadLeft ?shrLoanLeft ?mutLoanRight ?shrLoanRight ?tuple ?adt ?cons ?consAdt
    ?adtStruct ?fnPtr ?fnPtrPos ?fnPtrLink ?fnPtrNegKill ?fnPtrNegLocal ?symbolicElim ?symbolicSubtype ?ifThenElse ?covariant ?contravariant
    ?invariant _ _ _ _ _ h rfl
  case fnPtrPos | fnPtrLink | fnPtrNegKill | fnPtrNegLocal => pn_circ_absurd
  case fnPtr =>
    pn_circ_intros; subst_vars
    simp_all only [BC.accessReady]
  case literalValue =>
    pn_circ_intros; subst_vars
    simp_all only [BC.Literal.Val.toType, BC.accessReady]
  case symbolicElim | symbolicSubtype | ifThenElse =>
    intros; subst_vars
    simp_all only [BC.accessReady]
  case refl => pn_circ_intros; rename_i Γ G v w he hh; simpa only [he] using hh
  case transRule => pn_circ_intros; rename_i Γ G v u w h₀ h₁ ih₀ ih₁ hh; exact ih₀ (ih₁ hh)
  case resLoan =>
      pn_circ_intros; rename_i hv hw _ hβ _ _ _ _ ihf hh
      subst hv; subst hw
      simp only [BC.accessReady, BC.LftVar.toFree?_monadLift] at hh ⊢
      exact ⟨.leDead hh.1 hβ, ihf hh.2⟩
  case resLoanActivate | resLoanDeadRight =>
      intros; subst_vars; assumption
  case resBorrow =>
      pn_circ_intros; rename_i hv hw hα hβ _ _ _ _ hh
      subst hv; subst hw
      simp only [BC.accessReady, BC.LftVar.toFree?_monadLift] at hh ⊢
      exact ⟨hh.1, .leDead hh.2.1 hα, fun hd => hh.2.2 (.leDead hd hβ)⟩
  case resBorrowActivate =>
      pn_circ_intros; rename_i hv hw hd hh
      subst hv; subst hw
      simp only [BC.accessReady, BC.LftVar.toFree?_monadLift] at hh ⊢
      exact ⟨hh.1, hd, hh.2⟩
  case resBorrowRight =>
      pn_circ_intros; rename_i hv hw hh
      subst hv; subst hw
      simp only [BC.accessReady, BC.LftVar.toFree?_monadLift] at hh ⊢
      exact ⟨hh.1, hh.2.2⟩
  case mutBorrow =>
      pn_circ_intros; rename_i hv hw hl _ _ _ _ hh
      subst hv; subst hw
      simp only [BC.accessReady, BC.LftVar.toFree?_monadLift] at hh ⊢
      exact ⟨hh.1, fun hd => hh.2 (.leDead hd hl)⟩
  case shrBorrow =>
      pn_circ_intros; rename_i hv hw hl _ _ hh
      subst hv; subst hw
      simp only [BC.accessReady, BC.LftVar.toFree?_monadLift] at hh ⊢
      exact ⟨hh.1, fun hd => hh.2 (.leDead hd hl)⟩
  case box =>
      pn_circ_intros; rename_i hv hw _ _ hh
      subst hv; subst hw
      exact hh
  case tuple =>
      pn_circ_intros; rename_i hv hw _ _ _ hh
      subst hv; subst hw
      exact hh
  case bot =>
      pn_circ_intros; rename_i hw _ hh
      subst hw
      exact hh.elim
  case mutLoan =>
      pn_circ_intros; rename_i hv hw hl _ ih hh
      subst hv; subst hw
      simp only [BC.accessReady, BC.LftVar.toFree?_monadLift] at hh ⊢
      exact ⟨.leDead hh.1 hl, ih hh.2⟩
  case shrLoan =>
      pn_circ_intros; rename_i hv hw _ ih hh
      subst hv; subst hw
      exact ih hh
  case mutLoanDeadLeft =>
      pn_circ_intros; rename_i hv hw hd _ ih hh
      subst hv; subst hw
      simp only [BC.accessReady, BC.LftVar.toFree?_monadLift] at hh ⊢
      exact ⟨hd, ih hh⟩
  case shrLoanLeft =>
      pn_circ_intros; rename_i hv hw _ ih hh
      subst hv; subst hw
      exact ih hh
  case mutLoanRight =>
      pn_circ_intros; rename_i hv hw _ ih hh
      subst hv; subst hw
      simp only [BC.accessReady, BC.LftVar.toFree?_monadLift] at hh ⊢
      have he := LftCtx.kill_eq_of_dead hh.1
      have hb := ih (by simpa only [he] using hh.2)
      simpa only [he] using hb
  case shrLoanRight =>
      pn_circ_intros; rename_i hv hw _ ih hh
      subst hv; subst hw
      exact ih hh
  case adt | cons | consAdt | adtStruct =>
      intros; subst_vars
      simp_all only [BC.accessReady]
  case covariant => pn_circ_intros; trivial
  case contravariant => pn_circ_intros; trivial
  case invariant => pn_circ_intros; trivial

/-- `BC.SharedSubtype.constructor_resBorrow_dead` under `⊢_G ≤ˢ`. -/
theorem SharedSubtypeMixed.constructor_resBorrow_dead
    {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx} {G : Finset Lifetime}
    {α β : Option BC.LftVar} {p f target : BC.Value}
    (h : SharedSubtypeMixed D Δ Γ G .circ (.resBorrow α p β f) target)
    (hl : target.AllValidLifetimes Γ) (hh : target.ObservationHead) :
    BC.LftDead Γ (BC.LftVar.toFree? α) := by
  rcases BC.constructorHead_ready hl hh with ha | ⟨kind, hr⟩
  · have hn := sharedAdtHead_backM h ha
    cases hn
  · exact (h.accessReady_back kind hr).2.1

private def activatedChild : Value → Option Value
  | .activatedResLoan _ _ _ _ _ v | .activatedResBorrow _ _ _ _ v => some v
  | _ => none

private theorem SharedSubtypeVTP.activated_child
    {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ_b Γ : LLBCA.LftCtx} {v : Value} {τ : BC.Value}
    (h : SharedSubtypeVTP Γ_b D Δ Γ v τ) :
    ∀ {child}, activatedChild v = some child →
      τ.AllValidLifetimes Γ → τ.ConstructorHead → τ.WellFormedL D Δ.toBC →
      SharedSubtypeVTP Γ_b D Δ Γ child τ := by
  induction h with
  | symbolicElim hv | symbolicSubtype hv | ifThenElseTrue hv | ifThenElseFalse hv =>
      intro child he hl hh htw
      subst hv
      cases he
  | activatedResLoanSkip hv hs ih | activatedResBorrowSkip hv hs ih =>
      intro child he hl hh htw
      subst hv
      simp only [activatedChild, Option.some.injEq] at he
      subst child
      exact hs
  | activatedResLoan hv ht hd hp hc hs ih =>
      intro child he hl hh htw
      subst hv
      cases Option.some.inj he
      cases ht
      simp only [BC.Value.WellFormedL] at htw
      exact .resLoanDeadRight rfl hd htw.1 (htw.1.symm.trans htw.2.1) hs
  | activatedResBorrow hv ht hs ih =>
      intro child he hl hh htw
      subst hv
      cases Option.some.inj he
      exact .resBorrowRight ht hs
  | resLoanDeadRight ht hd hpc hcf hs ih =>
      intro child he hl hh htw
      cases ht
      simp only [BC.Value.WellFormedL] at htw
      exact .resLoanDeadRight rfl hd hpc hcf
        (ih he (BC.Value.AllValidLifetimes.ofUnfoldStep ⟨hl.unfoldStep.2.1, hl.unfoldStep.2.2.2.2⟩) hh.resLoan_inner
          (BC.Value.WellFormedL.mutLoan_iff.mpr htw.2.2.2.2))
  | resBorrowRight ht hs ih =>
      intro child he hl hh htw
      cases ht
      simp only [BC.Value.WellFormedL] at htw
      exact .resBorrowRight rfl
        (ih he (BC.Value.AllValidLifetimes.ofUnfoldStep ⟨hl.unfoldStep.2.1, hl.unfoldStep.2.2.2, hl.unfoldStep.2.2.1⟩) hh.resBorrow_inner
          (BC.Value.WellFormedL.mutBorrow_iff.mpr ⟨htw.1.symm, htw.2.2, htw.2.1⟩))
  | mutLoanRight ht hs ih =>
      intro child he hl hh htw
      cases ht
      rename_i α current
      cases α with
      | none => exact .mutLoanRight rfl (ih he hl.unfoldStep.2 hh (BC.Value.WellFormedL.mutLoan_iff.mp htw))
      | some α => exact hh.elim
  | shrLoanRight ht hs ih =>
      intro child he hl hh htw
      cases ht
      exact .shrLoanRight rfl (ih he hl.unfoldStep.2 hh (BC.Value.WellFormedL.shrLoan_iff.mp htw))
  | bot ht hc =>
      intro child he hl hh htw
      cases ht
      exact hh.elim
  | lit hv ht | var hv ht hx | tuple hv ht hlen hs ih
  | mutBorrow hv ht hge hc hs ih | cyclicMutBorrow hv ht hge hc hs
  | shrBorrow hv ht hge hs | mutLoan hv hle hm hs | cyclicMutLoan hv hm hs
  | deadMutBorrow hv ht hge hc hs | deadShrBorrow hv ht hge hs
  | virtualMutLoan hv hle hm hs | fakeMutLoan hv ht hle hs ih
  | virtualMutLoanSkip hv hs ih | fakeMutLoanSkip hv hs ih
  | shrLoan hv ht hs ih | shrLoanLeft hv hs ih
  | box hv ht hs ih | botBot hv ht hc | botEnter hv hs ih
  | adt hv ht hd hα hlenτ hc hi hf hlen hs ih | cons hv ht hlenτ hc hlen hs ih
  | resLoan hv hge hle hc hs hm hb ih | resBorrow hv hle hge hm hc hs
  | cyclicResLoan hv hle hm hs | cyclicResBorrow hv ht hge hm hc hs | fnPtr hv =>
      intro child he hl hh htw
      subst hv
      simp only [activatedChild, reduceCtorEq] at he

theorem SharedSubtypeVTP.activatedResLoan_constructor
    {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ_b Γ : LLBCA.LftCtx}
    {α β : Option Lifetime} {p c f target : BC.Value} {v : Value}
    (h : SharedSubtypeVTP Γ_b D Δ Γ (.activatedResLoan α p c β f v) target)
    (hl : target.AllValidLifetimes Γ) (hh : target.ConstructorHead)
    (htw : target.WellFormedL D Δ.toBC) :
    SharedSubtypeVTP Γ_b D Δ Γ v target :=
  h.activated_child rfl hl hh htw

theorem SharedSubtypeVTP.activatedResBorrow_constructor
    {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ_b Γ : LLBCA.LftCtx}
    {α β : Option Lifetime} {p f target : BC.Value} {v : Value}
    (h : SharedSubtypeVTP Γ_b D Δ Γ (.activatedResBorrow α p β f v) target)
    (hl : target.AllValidLifetimes Γ) (hh : target.ConstructorHead)
    (htw : target.WellFormedL D Δ.toBC) :
    SharedSubtypeVTP Γ_b D Δ Γ v target :=
  h.activated_child rfl hl hh htw

/-! ### Source views along `⊢_G ≤ˢ`

The mixed ports of `BC.SharedSubtype.preserves_accessFields`, `preserves_promiseField` and the
source views `box/tuple/mutBorrow/shrBorrow_source_viewRec`: the fields are read in the lifetime
skeleton `Γ`, the field comparisons are mixed at the same `G`. -/

abbrev AccessFieldsBelowM (D : BC.DeclCtx) (Δ : TyVarCtx) (Γ : LftCtx) (G : Finset Lifetime) (ε : Polarity)
    (xs ys : Option (Option Lifetime × List BC.Value)) : Prop :=
  ∀ β bs, ys = some (β, bs) →
    ∃ α as, xs = some (α, as) ∧ BC.LftGe Γ α β ∧
      List.Forall₂ (SharedSubtypeMixed D Δ Γ G ε) as bs

private theorem sharedListM_reflO {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx}
    {G : Finset Lifetime} {ε : Polarity} (xs : List BC.Value) :
    List.Forall₂ (SharedSubtypeMixed D Δ Γ G ε) xs xs := by
  induction xs with
  | nil => exact .nil
  | cons x xs ih => exact .cons (.refl rfl) ih

private theorem sharedListM_transO {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx}
    {G : Finset Lifetime} {ε : Polarity} {xs ys zs : List BC.Value}
    (h : List.Forall₂ (SharedSubtypeMixed D Δ Γ G ε) xs ys)
    (h' : List.Forall₂ (SharedSubtypeMixed D Δ Γ G ε) ys zs) :
    List.Forall₂ (SharedSubtypeMixed D Δ Γ G ε) xs zs := by
  induction h generalizing zs with
  | nil => cases h'; exact .nil
  | cons hxy _ ih =>
      cases h' with
      | cons hyz hrest => exact .cons (.transRule hxy hyz) (ih hrest)

private theorem sharedListM_of_getO {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx}
    {G : Finset Lifetime} {ε : Polarity} {xs ys : List BC.Value} (hlen : xs.length = ys.length)
    (h : ∀ i (hi : i < xs.length), SharedSubtypeMixed D Δ Γ G ε xs[i] (ys[i]'(hlen ▸ hi))) :
    List.Forall₂ (SharedSubtypeMixed D Δ Γ G ε) xs ys := by
  induction xs generalizing ys with
  | nil => cases ys with
    | nil => exact .nil
    | cons => simp at hlen
  | cons x xs ih =>
      cases ys with
      | nil => simp at hlen
      | cons y ys =>
          refine .cons (h 0 (by simp)) (ih (by simpa using hlen) ?_)
          intro i hi
          exact h (i + 1) (by simp; omega)

private theorem accessFieldsBelowM_none {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx}
    {G : Finset Lifetime} {ε : Polarity} {xs ys : Option (Option Lifetime × List BC.Value)} (he : ys = none) :
    AccessFieldsBelowM D Δ Γ G ε xs ys := by
  intro β bs hb
  rw [he] at hb
  cases hb

private theorem accessFieldsBelowM_refl {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx}
    {G : Finset Lifetime} {ε : Polarity} (xs : Option (Option Lifetime × List BC.Value)) :
    AccessFieldsBelowM D Δ Γ G ε xs xs := by
  intro β bs hb
  exact ⟨β, bs, hb, .refl rfl, sharedListM_reflO bs⟩

private theorem accessFieldsBelowM_some {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx}
    {G : Finset Lifetime} {ε : Polarity} {α β : Option Lifetime} {as bs : List BC.Value}
    (hl : BC.LftGe Γ α β) (hs : List.Forall₂ (SharedSubtypeMixed D Δ Γ G ε) as bs) :
    AccessFieldsBelowM D Δ Γ G ε (some (α, as)) (some (β, bs)) := by
  intro γ cs hc
  cases Option.some.inj hc
  exact ⟨α, as, rfl, hl, hs⟩

private theorem accessFieldsBelowM_trans {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx}
    {G : Finset Lifetime} {ε : Polarity} {xs ys zs : Option (Option Lifetime × List BC.Value)}
    (h : AccessFieldsBelowM D Δ Γ G ε xs ys) (h' : AccessFieldsBelowM D Δ Γ G ε ys zs) :
    AccessFieldsBelowM D Δ Γ G ε xs zs := by
  intro γ cs hc
  obtain ⟨β, bs, hb, hbc, hbs⟩ := h' γ cs hc
  obtain ⟨α, as, ha, hab, has⟩ := h β bs hb
  exact ⟨α, as, ha, BC.LftLe.trans hbc hab, sharedListM_transO has hbs⟩

/-- `BC.SharedSubtype.preserves_accessFields` under `⊢_G ≤ˢ`. -/
theorem SharedSubtypeMixed.preserves_accessFields
    {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx} {G : Finset Lifetime} {ε : Polarity} {v w : BC.Value}
    (h : SharedSubtypeMixed D Δ Γ G ε v w) :
    ∀ kind, AccessFieldsBelowM D Δ Γ G ε (BC.accessFields kind Γ v) (BC.accessFields kind Γ w) := by
  classical
  refine @SharedSubtypeMixed.rec D Δ
    (motive_1 := fun Γ G ε v w _ => 
      ∀ kind, AccessFieldsBelowM D Δ Γ G ε (BC.accessFields kind Γ v) (BC.accessFields kind Γ w))
    (motive_2 := fun _ _ _ _ _ _ _ => True)
    ?refl ?transRule ?literalValue ?mutBorrow ?shrBorrow ?mutLoan ?shrLoan ?resBorrow
    ?resBorrowActivate ?resBorrowRight ?resLoan ?resLoanActivate ?resLoanDeadRight ?box ?bot
    ?mutLoanDeadLeft ?shrLoanLeft ?mutLoanRight ?shrLoanRight ?tuple ?adt ?cons ?consAdt
    ?adtStruct ?fnPtr ?fnPtrPos ?fnPtrLink ?fnPtrNegKill ?fnPtrNegLocal ?symbolicElim ?symbolicSubtype ?ifThenElse ?covariant ?contravariant
    ?invariant _ _ _ _ _ h
  case literalValue =>
      intros; rename_i Γ G ε v₀ v₁ lit hv hw kind
      exact accessFieldsBelowM_none (by simp [hw, BC.Literal.Val.toType, BC.accessFields])
  case symbolicElim | symbolicSubtype | ifThenElse | bot | adt | cons | consAdt | adtStruct =>
      intros
      subst_vars
      exact accessFieldsBelowM_none (by simp only [BC.accessFields])
  case fnPtr | fnPtrPos | fnPtrLink | fnPtrNegKill | fnPtrNegLocal =>
      intros
      subst_vars
      exact accessFieldsBelowM_none (by simp only [BC.accessFields])
  case resLoan =>
      intros; rename_i Γ G ε v w α α' β β' p p' c c' f f' hv hw ha hb hp hc hf ihc ihf kind
      subst hv; subst hw
      by_cases hd : BC.LftDead Γ β'
      · have hd₀ := BC.LftDead.leDead hd hb
        simpa only [BC.accessFields, if_pos hd, if_pos hd₀, BC.LftVar.toFree?_monadLift] using
          ihf kind
      · exact accessFieldsBelowM_none
          (by simp only [BC.accessFields, if_neg hd, BC.LftVar.toFree?_monadLift])
  case resBorrow =>
      intros; rename_i Γ G ε v w α α' β β' p p' f f' hv hw ha hb hp hf ih ihf kind
      subst hv; subst hw
      by_cases hk : kind = 2
      · subst kind
        by_cases hd : BC.LftDead Γ β'
        · exact accessFieldsBelowM_none
            (by simp only [BC.accessFields, ↓reduceIte, if_pos hd, BC.LftVar.toFree?_monadLift])
        · have hd₀ : ¬ BC.LftDead Γ β := fun h => hd (BC.LftDead.leDead h hb)
          simpa only [BC.accessFields, ↓reduceIte, if_neg hd, if_neg hd₀,
            BC.LftVar.toFree?_monadLift] using accessFieldsBelowM_some hb (.cons hp .nil)
      · exact accessFieldsBelowM_none
          (by simp only [BC.accessFields, if_neg hk, BC.LftVar.toFree?_monadLift])
  case resLoanActivate | resLoanDeadRight | resBorrowActivate | resBorrowRight =>
      intros
      subst_vars
      exact accessFieldsBelowM_refl _
  case refl =>
      intros; rename_i Γ G ε v w he kind
      subst he
      exact accessFieldsBelowM_refl _
  case transRule =>
      intros; rename_i Γ G ε v u w h₀ h₁ ih₀ ih₁ kind
      exact accessFieldsBelowM_trans (ih₀ kind) (ih₁ kind)
  case mutBorrow =>
      intros; rename_i Γ G ε v w α β p p' a b he₀ he₁ hl hp hs ihp ih kind
      subst he₀; subst he₁
      by_cases hk : kind = 2
      · subst kind
        by_cases hd : BC.LftDead Γ β
        · exact accessFieldsBelowM_none
            (by simp only [BC.accessFields, ↓reduceIte, if_pos hd, BC.LftVar.toFree?_monadLift])
        · have hdα : ¬ BC.LftDead Γ α := fun h => hd (BC.LftDead.leDead h hl)
          simpa only [BC.accessFields, ↓reduceIte, if_neg hd, if_neg hdα,
            BC.LftVar.toFree?_monadLift] using
            accessFieldsBelowM_some hl (List.Forall₂.cons hs .nil)
      · exact accessFieldsBelowM_none
          (by simp only [BC.accessFields, if_neg hk, BC.LftVar.toFree?_monadLift])
  case shrBorrow =>
      intros; rename_i Γ G ε v w α β a b he₀ he₁ hl hs ih kind
      subst he₀; subst he₁
      by_cases hk : kind = 3
      · subst kind
        by_cases hd : BC.LftDead Γ β
        · exact accessFieldsBelowM_none
            (by simp only [BC.accessFields, ↓reduceIte, if_pos hd, BC.LftVar.toFree?_monadLift])
        · have hdα : ¬ BC.LftDead Γ α := fun h => hd (BC.LftDead.leDead h hl)
          simpa only [BC.accessFields, ↓reduceIte, if_neg hd, if_neg hdα,
            BC.LftVar.toFree?_monadLift] using
            accessFieldsBelowM_some hl (List.Forall₂.cons hs .nil)
      · exact accessFieldsBelowM_none
          (by simp only [BC.accessFields, if_neg hk, BC.LftVar.toFree?_monadLift])
  case mutLoan =>
      intros; rename_i Γ G ε v w α β a b he₀ he₁ hl hs ih kind
      subst he₀; subst he₁
      by_cases hd : BC.LftDead Γ β
      · have hdα := BC.LftDead.leDead hd hl
        simpa only [BC.accessFields, if_pos hd, if_pos hdα, BC.LftVar.toFree?_monadLift] using
          ih kind
      · exact accessFieldsBelowM_none
          (by simp only [BC.accessFields, if_neg hd, BC.LftVar.toFree?_monadLift])
  case shrLoan =>
      intros; rename_i Γ G ε v w α β a b he₀ he₁ hs ih kind
      simpa only [he₀, he₁, BC.accessFields, BC.LftVar.toFree?_monadLift] using ih kind
  case box =>
      intros; rename_i Γ G ε v w a b he₀ he₁ hs ih kind
      subst he₀; subst he₁
      by_cases hk : kind = 0
      · simpa only [BC.accessFields, if_pos hk, BC.LftVar.toFree?_monadLift] using
          accessFieldsBelowM_some (α := none) (β := none) (BC.LftLe.refl rfl)
            (List.Forall₂.cons hs .nil)
      · exact accessFieldsBelowM_none (by simp only [BC.accessFields, if_neg hk])
  case tuple =>
      intros; rename_i Γ G ε v w as bs he₀ he₁ hn hs ih kind
      subst he₀; subst he₁
      by_cases hk : kind = 1
      · simpa only [BC.accessFields, if_pos hk, BC.LftVar.toFree?_monadLift] using
          accessFieldsBelowM_some (α := none) (β := none) (BC.LftLe.refl rfl)
            (sharedListM_of_getO hn hs)
      · exact accessFieldsBelowM_none (by simp only [BC.accessFields, if_neg hk])
  case mutLoanDeadLeft =>
      intros; rename_i Γ G ε v w α a b he₀ he₁ hd hs ih kind
      simpa only [he₀, he₁, BC.accessFields, if_pos hd, BC.LftVar.toFree?_monadLift] using ih kind
  case shrLoanLeft =>
      intros; rename_i Γ G ε v w α a b he₀ he₁ hs ih kind
      simpa only [he₀, he₁, BC.accessFields, BC.LftVar.toFree?_monadLift] using ih kind
  case mutLoanRight =>
      intros; rename_i Γ G ε v w α a b he₀ he₁ hs ih kind
      subst he₀; subst he₁
      by_cases hd : BC.LftDead Γ α
      · have he := LftCtx.kill_eq_of_dead hd
        rw [he] at ih
        simpa only [BC.accessFields, if_pos hd, BC.LftVar.toFree?_monadLift] using ih kind
      · exact accessFieldsBelowM_none
          (by simp only [BC.accessFields, if_neg hd, BC.LftVar.toFree?_monadLift])
  case shrLoanRight =>
      intros; rename_i Γ G ε v w α a b he₀ he₁ hs ih kind
      simpa only [he₀, he₁, BC.accessFields, BC.LftVar.toFree?_monadLift] using ih kind
  case covariant => intros; trivial
  case contravariant => intros; trivial
  case invariant => intros; trivial

/-- Promise slots are related contravariantly along `⊢_G ≤ˢ`. -/
abbrev PromiseFieldBelowM (D : BC.DeclCtx) (Δ : TyVarCtx) (Γ : LftCtx) (G : Finset Lifetime) (ε : Polarity)
    (xs ys : Option BC.Value) : Prop :=
  ∀ q, ys = some q → ∃ p, xs = some p ∧ SharedSubtypeMixed D Δ Γ G ε q p

private theorem promiseFieldBelowM_none {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx}
    {G : Finset Lifetime} {ε : Polarity} {xs ys : Option BC.Value} (he : ys = none) :
    PromiseFieldBelowM D Δ Γ G ε xs ys := by
  intro q hq
  rw [he] at hq
  cases hq

private theorem promiseFieldBelowM_refl {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx}
    {G : Finset Lifetime} {ε : Polarity} (xs : Option BC.Value) : PromiseFieldBelowM D Δ Γ G ε xs xs := by
  intro q hq
  exact ⟨q, hq, .refl rfl⟩

/-- `BC.SharedSubtype.preserves_promiseField` under `⊢_G ≤ˢ`. -/
theorem SharedSubtypeMixed.preserves_promiseField
    {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx} {G : Finset Lifetime} {ε : Polarity} {v w : BC.Value}
    (h : SharedSubtypeMixed D Δ Γ G ε v w) :
    PromiseFieldBelowM D Δ Γ G ε (BC.promiseField Γ v) (BC.promiseField Γ w) := by
  classical
  refine @SharedSubtypeMixed.rec D Δ
    (motive_1 := fun Γ G ε v w _ => 
      PromiseFieldBelowM D Δ Γ G ε (BC.promiseField Γ v) (BC.promiseField Γ w))
    (motive_2 := fun _ _ _ _ _ _ _ => True)
    ?refl ?transRule ?literalValue ?mutBorrow ?shrBorrow ?mutLoan ?shrLoan ?resBorrow
    ?resBorrowActivate ?resBorrowRight ?resLoan ?resLoanActivate ?resLoanDeadRight ?box ?bot
    ?mutLoanDeadLeft ?shrLoanLeft ?mutLoanRight ?shrLoanRight ?tuple ?adt ?cons ?consAdt
    ?adtStruct ?fnPtr ?fnPtrPos ?fnPtrLink ?fnPtrNegKill ?fnPtrNegLocal ?symbolicElim ?symbolicSubtype ?ifThenElse ?covariant ?contravariant
    ?invariant _ _ _ _ _ h
  case literalValue =>
      intros; rename_i Γ G ε v₀ v₁ lit hv hw
      exact promiseFieldBelowM_none (by simp [hw, BC.Literal.Val.toType, BC.promiseField])
  case symbolicElim | symbolicSubtype | ifThenElse | bot | adt | cons | consAdt | adtStruct
      | box | tuple | shrBorrow =>
      intros
      subst_vars
      exact promiseFieldBelowM_none (by simp only [BC.promiseField])
  case fnPtr | fnPtrPos | fnPtrLink | fnPtrNegKill | fnPtrNegLocal =>
      intros
      subst_vars
      exact promiseFieldBelowM_none (by simp only [BC.promiseField])
  case resLoan =>
      intros; rename_i Γ G ε v w α α' β β' p p' c c' f f' hv hw ha hb hp hc hf ihc ihf
      subst hv; subst hw
      by_cases hd : BC.LftDead Γ β'
      · have hd₀ := BC.LftDead.leDead hd hb
        simpa only [BC.promiseField, BC.LftVar.toFree?_monadLift, if_pos hd, if_pos hd₀] using ihf
      · exact promiseFieldBelowM_none
          (by simp only [BC.promiseField, BC.LftVar.toFree?_monadLift, if_neg hd])
  case resBorrow =>
      intros; rename_i Γ G ε v w α α' β β' p p' f f' hv hw ha hb hp hf ih ihf
      subst hv; subst hw
      by_cases hd : BC.LftDead Γ β'
      · exact promiseFieldBelowM_none
          (by simp only [BC.promiseField, BC.LftVar.toFree?_monadLift, if_pos hd])
      · have hd₀ : ¬ BC.LftDead Γ β := fun h => hd (BC.LftDead.leDead h hb)
        intro q hq
        simp only [BC.promiseField, BC.LftVar.toFree?_monadLift, if_neg hd,
          Option.some.injEq] at hq
        subst hq
        exact ⟨f, by simp only [BC.promiseField, BC.LftVar.toFree?_monadLift, if_neg hd₀], hf⟩
  case resLoanActivate | resLoanDeadRight | resBorrowActivate | resBorrowRight =>
      intros
      subst_vars
      exact promiseFieldBelowM_refl _
  case refl =>
      intros; rename_i Γ G ε v w he
      subst he
      exact promiseFieldBelowM_refl _
  case transRule =>
      intros; intro r hr; rename_i Γ G v u w h₀ h₁ ih₀ ih₁
      obtain ⟨q, hq, hrq⟩ := ih₁ r hr
      obtain ⟨p, hp, hqp⟩ := ih₀ q hq
      exact ⟨p, hp, .transRule hrq hqp⟩
  case mutBorrow =>
      intros; rename_i Γ G ε v w α β p p' a b he₀ he₁ hl hp hs ihp ih
      subst he₀; subst he₁
      by_cases hd : BC.LftDead Γ β
      · exact promiseFieldBelowM_none
          (by simp only [BC.promiseField, BC.LftVar.toFree?_monadLift, if_pos hd])
      · have hdα : ¬ BC.LftDead Γ α := fun h => hd (BC.LftDead.leDead h hl)
        intro q hq
        simp only [BC.promiseField, BC.LftVar.toFree?_monadLift, if_neg hd,
          Option.some.injEq] at hq
        subst hq
        exact ⟨p, by simp only [BC.promiseField, BC.LftVar.toFree?_monadLift, if_neg hdα], hp⟩
  case mutLoan =>
      intros; rename_i Γ G ε v w α β a b he₀ he₁ hl hs ih
      subst he₀; subst he₁
      by_cases hd : BC.LftDead Γ β
      · have hdα := BC.LftDead.leDead hd hl
        simpa only [BC.promiseField, BC.LftVar.toFree?_monadLift, if_pos hd, if_pos hdα] using ih
      · exact promiseFieldBelowM_none
          (by simp only [BC.promiseField, BC.LftVar.toFree?_monadLift, if_neg hd])
  case shrLoan =>
      intros; rename_i Γ G ε v w α β a b he₀ he₁ hs ih
      simpa only [he₀, he₁, BC.promiseField] using ih
  case mutLoanDeadLeft =>
      intros; rename_i Γ G ε v w α a b he₀ he₁ hd hs ih
      simpa only [he₀, he₁, BC.promiseField, BC.LftVar.toFree?_monadLift, if_pos hd] using ih
  case shrLoanLeft =>
      intros; rename_i Γ G ε v w α a b he₀ he₁ hs ih
      simpa only [he₀, he₁, BC.promiseField] using ih
  case mutLoanRight =>
      intros; rename_i Γ G ε v w α a b he₀ he₁ hs ih
      subst he₀; subst he₁
      by_cases hd : BC.LftDead Γ α
      · have he := LftCtx.kill_eq_of_dead hd
        rw [he] at ih
        simpa only [BC.promiseField, BC.LftVar.toFree?_monadLift, if_pos hd] using ih
      · exact promiseFieldBelowM_none
          (by simp only [BC.promiseField, BC.LftVar.toFree?_monadLift, if_neg hd])
  case shrLoanRight =>
      intros; rename_i Γ G ε v w α a b he₀ he₁ hs ih
      simpa only [he₀, he₁, BC.promiseField] using ih
  case covariant => intros; trivial
  case contravariant => intros; trivial
  case invariant => intros; trivial

private theorem SharedSubtypeMixed.accessFields_compare
    {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx} {G : Finset Lifetime} {ε : Polarity} {source target : BC.Value}
    {kind : Nat} {α β : Option Lifetime} {fs gs : List BC.Value}
    (h : SharedSubtypeMixed D Δ Γ G ε source target)
    (hs : BC.accessFields kind Γ source = some (α, fs))
    (ht : BC.accessFields kind Γ target = some (β, gs)) :
    BC.LftGe Γ α β ∧ List.Forall₂ (SharedSubtypeMixed D Δ Γ G ε) fs gs := by
  obtain ⟨α', fs', he, hge, hfields⟩ := h.preserves_accessFields kind β gs ht
  have heq := Option.some.inj (hs.symm.trans he)
  cases heq
  exact ⟨hge, hfields⟩

/-- `BC.SharedSubtype.box_source` under `⊢_G ≤ˢ`. -/
theorem SharedSubtypeMixed.box_source
    {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx} {G : Finset Lifetime} {ε : Polarity} {source target : BC.Value}
    (hmut : ∀ α v, source ≠ .mutLoan α v) (hshared : ∀ α v, source ≠ .shrLoan α v)
    (hreserved : ∀ α p current β f, source ≠ .resLoan α p current β f)
    (h : SharedSubtypeMixed D Δ Γ G ε source (.box target)) :
    ∃ inner, source = .box inner ∧ SharedSubtypeMixed D Δ Γ G ε inner target := by
  obtain ⟨α, as, ha, _, hs⟩ := h.preserves_accessFields 0 none [target] rfl
  cases source with
  | symbolic | ifThenElse => simp [BC.accessFields] at ha
  | box v =>
      simp only [BC.accessFields, ↓reduceIte, Option.some.injEq, Prod.mk.injEq] at ha
      rcases ha with ⟨rfl, rfl⟩
      exact ⟨v, rfl, hs.get (i := 0) (by simp) (by simp)⟩
  | mutLoan α v => exact (hmut _ _ rfl).elim
  | shrLoan α v => exact (hshared _ _ rfl).elim
  | resLoan α p current β f => exact (hreserved α p current β f rfl).elim
  | lit | var | tuple | mutBorrow | shrBorrow | resBorrow | adt | cons | bot | fnPtr =>
      simp [BC.accessFields] at ha

/-- `BC.SharedSubtype.shrBorrow_source` under `⊢_G ≤ˢ`. -/
theorem SharedSubtypeMixed.shrBorrow_source
    {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx} {G : Finset Lifetime} {ε : Polarity}
    {source target : BC.Value} {β : Lifetime}
    (hdβ : ¬ BC.LftDead Γ (some β))
    (hmut : ∀ α v, source ≠ .mutLoan α v) (hshared : ∀ α v, source ≠ .shrLoan α v)
    (hreserved : ∀ α p current β f, source ≠ .resLoan α p current β f)
    (h : SharedSubtypeMixed D Δ Γ G ε source (.shrBorrow (some (.free β)) target)) :
    ∃ α : Lifetime, ∃ inner, source = .shrBorrow (some (.free α)) inner ∧
      BC.LftGe Γ (some α) (some β) ∧ SharedSubtypeMixed D Δ Γ G ε inner target := by
  classical
  obtain ⟨γ, as, ha, hge, hs⟩ := h.preserves_accessFields 3 (some β) [target]
    (by simp only [BC.accessFields, ↓reduceIte, BC.LftVar.toFree?, hdβ])
  cases source with
  | symbolic | ifThenElse => simp [BC.accessFields] at ha
  | shrBorrow α inner =>
      by_cases hd : BC.LftDead Γ (BC.LftVar.toFree? α)
      · simp only [BC.accessFields, ↓reduceIte, if_pos hd, reduceCtorEq] at ha
      · simp only [BC.accessFields, ↓reduceIte, if_neg hd, Option.some.injEq,
          Prod.mk.injEq] at ha
        rcases ha with ⟨rfl, rfl⟩
        rcases α with _ | ⟨a⟩ | b
        · exact (hd .empty).elim
        · exact ⟨a, inner, rfl, hge, hs.get (i := 0) (by simp) (by simp)⟩
        · exact (hd .empty).elim
  | mutLoan α v => exact (hmut _ _ rfl).elim
  | shrLoan α v => exact (hshared _ _ rfl).elim
  | resLoan α p current β f => exact (hreserved α p current β f rfl).elim
  | lit | var | tuple | box | mutBorrow | resBorrow | adt | cons | bot | fnPtr =>
      simp [BC.accessFields] at ha

/-- `BC.SharedSubtype.tuple_source` under `⊢_G ≤ˢ`. -/
theorem SharedSubtypeMixed.tuple_source
    {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx} {G : Finset Lifetime} {ε : Polarity}
    {source : BC.Value} {types : List BC.Value}
    (hmut : ∀ α v, source ≠ .mutLoan α v) (hshared : ∀ α v, source ≠ .shrLoan α v)
    (hreserved : ∀ α p current β f, source ≠ .resLoan α p current β f)
    (h : SharedSubtypeMixed D Δ Γ G ε source (.tuple types)) :
    ∃ fields, source = .tuple fields ∧ ∃ hlen : fields.length = types.length,
      ∀ i (hi : i < fields.length), SharedSubtypeMixed D Δ Γ G ε fields[i] types[i] := by
  obtain ⟨α, as, ha, _, hs⟩ := h.preserves_accessFields 1 none types rfl
  cases source with
  | symbolic | ifThenElse => simp [BC.accessFields] at ha
  | tuple vs =>
      simp only [BC.accessFields, ↓reduceIte, Option.some.injEq, Prod.mk.injEq] at ha
      rcases ha with ⟨rfl, rfl⟩
      exact ⟨vs, rfl, hs.length_eq,
        fun i hi => hs.get hi (by simpa only [hs.length_eq] using hi)⟩
  | mutLoan α v => exact (hmut _ _ rfl).elim
  | shrLoan α v => exact (hshared _ _ rfl).elim
  | resLoan α p current β f => exact (hreserved α p current β f rfl).elim
  | lit | var | box | mutBorrow | shrBorrow | resBorrow | adt | cons | bot | fnPtr =>
      simp [BC.accessFields] at ha

/-- `BC.SharedSubtype.box_source_viewRec` under `⊢_G ≤ˢ`. -/
theorem SharedSubtypeMixed.box_source_viewRec
    {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx} {G : Finset Lifetime} {ε : Polarity} {source target : BC.Value}
    (hw : source.WellFormedL D Δ.toBC) (hcl : source.LCv [])
    (h : SharedSubtypeMixed D Δ Γ G ε source (.box target))
    (hεp : ∀ Γ_b, ε ≠ .pos Γ_b := by intro _ h; nomatch h) :
    ∃ c, BC.accessHead source = .box c ∧ SharedSubtypeMixed D Δ Γ G ε source (.box c) ∧
      SharedSubtypeMixed D Δ Γ G ε c target := by
  have hr := h.pkill.accessReady_back 0 rfl
  obtain ⟨c, he⟩ := BC.accessHead_form hr
  have ha : BC.accessFields 0 Γ source = some (none, [c]) := by
    rw [← BC.accessHead_fields hr 0, he]
    rfl
  have hs := (h.accessFields_compare ha rfl).2
  exact ⟨c, he, SharedSubtypeMixed.of_bc_le_pol hεp (hK := BC.Ctx.Le.refl _) (he ▸ BC.accessHead_subtype hw hcl hr),
    hs.get (i := 0) (by simp) (by simp)⟩

/-- `BC.SharedSubtype.tuple_source_viewRec` under `⊢_G ≤ˢ`. -/
theorem SharedSubtypeMixed.tuple_source_viewRec
    {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx} {G : Finset Lifetime} {ε : Polarity} {source : BC.Value}
    {target : List BC.Value}
    (hw : source.WellFormedL D Δ.toBC) (hcl : source.LCv [])
    (h : SharedSubtypeMixed D Δ Γ G ε source (.tuple target))
    (hεp : ∀ Γ_b, ε ≠ .pos Γ_b := by intro _ h; nomatch h) :
    ∃ fs, BC.accessHead source = .tuple fs ∧ SharedSubtypeMixed D Δ Γ G ε source (.tuple fs) ∧
      List.Forall₂ (SharedSubtypeMixed D Δ Γ G ε) fs target := by
  have hr := h.pkill.accessReady_back 1 rfl
  obtain ⟨fs, he⟩ := BC.accessHead_form hr
  have ha : BC.accessFields 1 Γ source = some (none, fs) := by
    rw [← BC.accessHead_fields hr 1, he]
    rfl
  exact ⟨fs, he, SharedSubtypeMixed.of_bc_le_pol hεp (hK := BC.Ctx.Le.refl _) (he ▸ BC.accessHead_subtype hw hcl hr),
    (h.accessFields_compare ha rfl).2⟩

/-- `BC.SharedSubtype.mutBorrow_source_viewRec` under `⊢_G ≤ˢ`. -/
theorem SharedSubtypeMixed.mutBorrow_source_viewRec
    {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx} {G : Finset Lifetime} {ε : Polarity}
    {source promise target : BC.Value} {β : Lifetime}
    (hw : source.WellFormedL D Δ.toBC) (hcl : source.LCv []) (hl : BC.LftLive Γ β)
    (h : SharedSubtypeMixed D Δ Γ G ε source (.mutBorrow (some (.free β)) promise target))
    (hεp : ∀ Γ_b, ε ≠ .pos Γ_b := by intro _ h; nomatch h) :
    ∃ (α : Lifetime) (p c : BC.Value),
      BC.accessHead source = .mutBorrow (some (.free α)) p c ∧
      SharedSubtypeMixed D Δ Γ G ε source (.mutBorrow (some (.free α)) p c) ∧
      BC.LftGe Γ (some α) (some β) ∧ SharedSubtypeMixed D Δ Γ G ε promise p ∧
      SharedSubtypeMixed D Δ Γ G ε c target := by
  classical
  have hdβ : ¬ BC.LftDead Γ (some β) := BC.LftLiveOpt.not_dead hl
  have hr := h.pkill.accessReady_back 2 ⟨rfl, hdβ⟩
  obtain ⟨α, p, c, he, hdα⟩ := BC.accessHead_form hr
  have hn : SharedSubtypeMixed D Δ Γ G ε source (.mutBorrow (some (.free α)) p c) :=
    SharedSubtypeMixed.of_bc_le_pol hεp (hK := BC.Ctx.Le.refl _) (he ▸ BC.accessHead_subtype hw hcl hr)
  have ha : BC.accessFields 2 Γ source = some (some α, [c]) := by
    rw [← BC.accessHead_fields hr 2, he]
    simp only [BC.accessFields, ↓reduceIte, BC.LftVar.toFree?, hdα, ↓reduceIte]
  have hb : BC.accessFields 2 Γ (.mutBorrow (some (.free β)) promise target) =
      some (some β, [target]) := by
    simp only [BC.accessFields, ↓reduceIte, BC.LftVar.toFree?, hdβ, ↓reduceIte]
  obtain ⟨hge, hfields⟩ := h.accessFields_compare ha hb
  obtain ⟨p₀, hp₀, hpromise⟩ := h.preserves_promiseField promise
    (by simp only [BC.promiseField, BC.LftVar.toFree?, hdβ, ↓reduceIte])
  rw [← BC.accessHead_promiseField hr, he] at hp₀
  simp only [BC.promiseField, BC.LftVar.toFree?, hdα, ↓reduceIte, Option.some.injEq] at hp₀
  subst hp₀
  exact ⟨α, p, c, he, hn, hge, hpromise, hfields.get (i := 0) (by simp) (by simp)⟩

/-- `BC.SharedSubtype.shrBorrow_source_viewRec` under `⊢_G ≤ˢ`. -/
theorem SharedSubtypeMixed.shrBorrow_source_viewRec
    {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx} {G : Finset Lifetime} {ε : Polarity}
    {source target : BC.Value} {β : Lifetime}
    (hw : source.WellFormedL D Δ.toBC) (hcl : source.LCv []) (hl : BC.LftLive Γ β)
    (h : SharedSubtypeMixed D Δ Γ G ε source (.shrBorrow (some (.free β)) target))
    (hεp : ∀ Γ_b, ε ≠ .pos Γ_b := by intro _ h; nomatch h) :
    ∃ (α : Lifetime) (c : BC.Value), BC.accessHead source = .shrBorrow (some (.free α)) c ∧
      SharedSubtypeMixed D Δ Γ G ε source (.shrBorrow (some (.free α)) c) ∧
      BC.LftGe Γ (some α) (some β) ∧ SharedSubtypeMixed D Δ Γ G ε c target := by
  have hdβ : ¬ BC.LftDead Γ (some β) := BC.LftLiveOpt.not_dead hl
  have hr := h.pkill.accessReady_back 3 ⟨rfl, hdβ⟩
  obtain ⟨α, c, he, hdα⟩ := BC.accessHead_form hr
  have ha : BC.accessFields 3 Γ source = some (some α, [c]) := by
    rw [← BC.accessHead_fields hr 3, he]
    simp only [BC.accessFields, ↓reduceIte, BC.LftVar.toFree?, hdα, ↓reduceIte]
  have hb : BC.accessFields 3 Γ (.shrBorrow (some (.free β)) target) =
      some (some β, [target]) := by
    simp only [BC.accessFields, ↓reduceIte, BC.LftVar.toFree?, hdβ, ↓reduceIte]
  obtain ⟨hge, hfields⟩ := h.accessFields_compare ha hb
  exact ⟨α, c, he, SharedSubtypeMixed.of_bc_le_pol hεp (hK := BC.Ctx.Le.refl _) (he ▸ BC.accessHead_subtype hw hcl hr), hge,
    hfields.get (i := 0) (by simp) (by simp)⟩

/-! ### Observation images along `⊢_G ≤ˢ`

The mixed ports of `BC.SharedSubtype.observed_head`, `observation_source` and
`Value.preparationChild_image` (`Refinement/ObservationImage`). -/

/-- `BC.SharedSubtype.observed_head` under `⊢_G ≤ˢ`. -/
theorem SharedSubtypeMixed.observed_head
    {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx} {G : Finset Lifetime} {ε : Polarity} {source target : BC.Value}
    (ho : target.ObservationHead) (hl : target.AllValidLifetimes Γ)
    (h : SharedSubtypeMixed D Δ Γ G ε source target) :
    sharedAdtHead Γ source = true ∨
      ∃ kind α vs, BC.accessFields kind Γ source = some (α, vs) := by
  rcases BC.SharedSubtype.observed_head (D := D) (Δ := Δ.toBC) ho hl (.refl rfl) with
    ht | ⟨kind, β, bs, ht⟩
  · exact Or.inl (sharedAdtHead_backM h ht)
  · obtain ⟨α, as, ha, _, _⟩ := h.preserves_accessFields kind β bs ht
    exact Or.inr ⟨kind, α, as, ha⟩

/-- `BC.SharedSubtype.observation_source` under `⊢_G ≤ˢ`. -/
theorem SharedSubtypeMixed.observation_source
    {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx} {G : Finset Lifetime} {ε : Polarity} {source target : BC.Value}
    (ho : target.ObservationHead)
    (hl : target.AllValidLifetimes Γ) (h : SharedSubtypeMixed D Δ Γ G ε source target) :
    match source with
    | .mutLoan α _ => BC.LftDead Γ (BC.LftVar.toFree? α)
    | .mutBorrow α _ _ | .shrBorrow α _ => ¬ BC.LftDead Γ (BC.LftVar.toFree? α)
    | .bot _ => False
    | _ => True := by
  classical
  have hv := h.observed_head ho hl
  cases source with
  | mutLoan α σ =>
      by_contra hn
      rcases hv with hv | ⟨kind, β, bs, hv⟩
      · simp only [sharedAdtHead, decide_eq_false hn, Bool.false_and,
          Bool.false_eq_true] at hv
      · simp only [BC.accessFields, if_neg hn, reduceCtorEq] at hv
  | mutBorrow α p τ =>
      intro hd
      rcases hv with hv | ⟨kind, β, bs, hv⟩
      · cases hv
      · simp only [BC.accessFields, if_pos hd, ite_self, reduceCtorEq] at hv
  | shrBorrow α τ =>
      intro hd
      rcases hv with hv | ⟨kind, β, bs, hv⟩
      · cases hv
      · simp only [BC.accessFields, if_pos hd, ite_self, reduceCtorEq] at hv
  | bot τ =>
      rcases hv with hv | ⟨kind, β, bs, hv⟩
      · cases hv
      · cases hv
  | lit | var | box | tuple | adt | cons | shrLoan | resLoan | resBorrow | symbolic | ifThenElse
  | fnPtr => trivial

private theorem obs_deadM {Γ : BC.LftCtx} {α : Option BC.LftVar} {a : Option Lifetime}
    (he : BC.LftVar.toFree? α = a) (h : BC.LftDead Γ (BC.LftVar.toFree? α)) : BC.LftDead Γ a :=
  he ▸ h

/-- `Value.preparationChild_image` under `⊢_ghost ≤ˢ`. -/
theorem Value.preparationChild_imageM
    {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : LLBCA.LftCtx}
    {Α : BC.LftSet} {allow : Bool} {bases : SnapTable}
    {v child : Value} {e : PathElem} {τ : BC.Value} {ε : Polarity}
    (hw : v.WellFormed D Δ Γ Α allow) (hv : v.AllValidLifetimes Γ)
    (ho : τ.ObservationHead) (hl : τ.AllValidLifetimes Γ)
    (hr : v.preparationChild = some (e, child))
    (hs : SharedSubtypeGhostPol D Δ Γ ε v.toBC τ) :
    SharedSubtypeGhostPol D Δ Γ ε child.toBC τ ∧
      (∀ η, SharedSubtypeGhostPol D Δ Γ ε
          (child.cyclicSnapshot bases true (Value.alphaAt bases.ctx Α v [e])).toBC η →
        SharedSubtypeGhostPol D Δ Γ ε (v.cyclicSnapshot bases true Α).toBC η) := by
  unfold Value.preparationChild at hr
  split at hr
  case h_1 =>
      cases hr
      rename_i vis ℓ α
      cases vis with
      | false =>
          refine ⟨?_, ?_⟩
          · simpa only [Value.toBC] using hs
          · intro η hη
            simpa only [Value.cyclicSnapshot, Value.toBC, Value.alphaAt] using hη
      | true =>
          have hi : SharedSubtypeGhostPol D Δ Γ ε child.toBC (.shrLoan α child.toBC) :=
            .shrLoanRight rfl rfl (.refl rfl)
          have hc := SharedSubtypeMixed.transRule hi
            (by simpa only [Value.toBC] using hs)
          refine ⟨hc, ?_⟩
          intro η hη
          simp only [Value.alphaAt, ↓reduceIte] at hη
          simp only [Value.cyclicSnapshot, Value.toBC, ↓reduceIte]
          exact .shrLoanLeft rfl rfl hη
  case h_2 =>
      cases hr
      simp only [Value.toBC] at hs
      have hd := obs_deadM (BC.LftVar.toFree?_monadLift _) (hs.pkill.observation_source ho hl)
      have hc := SharedSubtypeMixed.transRule (.mutLoanRight rfl rfl (.refl rfl)) hs
      refine ⟨hc, ?_⟩
      intro η hη
      simp only [Value.cyclicSnapshot, Value.toBC]
      exact .mutLoanDeadLeft rfl rfl hd hη
  case h_3 =>
      cases hr
      simp only [Value.toBC] at hs
      have hd := obs_deadM rfl (hs.pkill.observation_source ho hl)
      exact (hd.not_live hv.2.1).elim
  case h_4 =>
      cases hr
      simp only [Value.toBC] at hs
      exact (hs.pkill.observation_source ho hl).elim
  case h_5 => cases hr

/-- `BC.SharedSubtype.mutBorrow_promise` under `⊢_G ≤ˢ`. -/
theorem SharedSubtypeMixed.mutBorrow_promise
    {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx} {G : Finset Lifetime} {ε : Polarity}
    {α : Option BC.LftVar} {β : BC.LftVar}
    {p q σ τ : BC.Value} (hβ : ¬ BC.LftDead Γ (BC.LftVar.toFree? (some β)))
    (h : SharedSubtypeMixed D Δ Γ G ε (.mutBorrow α p σ) (.mutBorrow (some β) q τ)) :
    SharedSubtypeMixed D Δ Γ G ε q p := by
  classical
  obtain ⟨p', hp', hqp⟩ := h.preserves_promiseField q
    (by simp only [BC.promiseField, if_neg hβ])
  by_cases hα : BC.LftDead Γ (BC.LftVar.toFree? α)
  · simp only [BC.promiseField, if_pos hα, reduceCtorEq] at hp'
  · simp only [BC.promiseField, if_neg hα, Option.some.injEq] at hp'
    subst hp'
    exact hqp

/-- `BC.SharedSubtype.mutBorrow_source` under `⊢_G ≤ˢ`. -/
theorem SharedSubtypeMixed.mutBorrow_source
    {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx} {G : Finset Lifetime} {ε : Polarity}
    {source promise target : BC.Value} {β : Lifetime}
    (hdβ : ¬ BC.LftDead Γ (some β))
    (hmut : ∀ α v, source ≠ .mutLoan α v) (hshared : ∀ α v, source ≠ .shrLoan α v)
    (hreservedLoan : ∀ α p current β f, source ≠ .resLoan α p current β f)
    (hreservedBorrow : ∀ α p β f, source ≠ .resBorrow α p β f)
    (h : SharedSubtypeMixed D Δ Γ G ε source (.mutBorrow (some (.free β)) promise target)) :
    ∃ α : Lifetime, ∃ p inner, source = .mutBorrow (some (.free α)) p inner ∧
      BC.LftGe Γ (some α) (some β) ∧ SharedSubtypeMixed D Δ Γ G ε promise p ∧
      SharedSubtypeMixed D Δ Γ G ε inner target := by
  classical
  obtain ⟨γ, as, ha, hge, hs⟩ := h.preserves_accessFields 2 (some β) [target]
    (by simp only [BC.accessFields, ↓reduceIte, BC.LftVar.toFree?, hdβ])
  cases source with
  | symbolic | ifThenElse => simp [BC.accessFields] at ha
  | mutBorrow α p inner =>
      by_cases hd : BC.LftDead Γ (BC.LftVar.toFree? α)
      · simp only [BC.accessFields, ↓reduceIte, if_pos hd, reduceCtorEq] at ha
      · simp only [BC.accessFields, ↓reduceIte, if_neg hd, Option.some.injEq,
          Prod.mk.injEq] at ha
        rcases ha with ⟨rfl, rfl⟩
        have hc := h.mutBorrow_promise hdβ
        rcases α with _ | ⟨a⟩ | b
        · exact (hd .empty).elim
        · exact ⟨a, p, inner, rfl, hge, hc, hs.get (i := 0) (by simp) (by simp)⟩
        · exact (hd .empty).elim
  | mutLoan α v => exact (hmut _ _ rfl).elim
  | shrLoan α v => exact (hshared _ _ rfl).elim
  | resLoan α p current β f => exact (hreservedLoan α p current β f rfl).elim
  | resBorrow α p β f => exact (hreservedBorrow α p β f rfl).elim
  | lit | var | tuple | box | shrBorrow | adt | cons | bot | fnPtr =>
      simp [BC.accessFields] at ha

/-- `BC.SharedSubtype.structural_componentsRec` under `⊢_G ≤ˢ`. -/
theorem SharedSubtypeMixed.structural_componentsRec
    {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx} {G : Finset Lifetime} {ε : Polarity} {source target : BC.Value}
    (hD : D.WellFormed) (hw : source.WellFormedL D Δ.toBC) (hcl : source.Closed)
    (hl : target.AllValidLifetimes Γ)
    (h : SharedSubtypeMixed D Δ Γ G ε source target)
    (hεp : ∀ Γ_b, ε ≠ .pos Γ_b := by intro _ h; nomatch h) :
    match source, target with
    | .box σ, .box τ => SharedSubtypeMixed D Δ Γ G ε σ τ
    | .mutBorrow α p σ, .mutBorrow (some β) q τ =>
        BC.LftGe Γ (BC.LftVar.toFree? α) (BC.LftVar.toFree? (some β)) ∧ BC.Compat D p q ∧
          SharedSubtypeMixed D Δ Γ G ε σ τ
    | .shrBorrow α σ, .shrBorrow (some β) τ =>
        BC.LftGe Γ (BC.LftVar.toFree? α) (BC.LftVar.toFree? (some β)) ∧
          SharedSubtypeMixed D Δ Γ G ε σ τ
    | .tuple vs, .tuple ws =>
        ∃ hlen : vs.length = ws.length,
          ∀ i (hi : i < vs.length), SharedSubtypeMixed D Δ Γ G ε vs[i] ws[i]
    | .cons T n τs vs, .cons U m σs ws =>
        U = T ∧ m = n ∧
          ∃ hlenτ : τs.length = σs.length,
          (∀ j (hj : j < τs.length), BC.Compat D τs[j] σs[j]) ∧
          ∃ hlen : vs.length = ws.length,
            ∀ i (hi : i < vs.length), SharedSubtypeMixed D Δ Γ G ε vs[i] ws[i]
    | _, _ => True := by
  classical
  split
  case h_1 σ τ hw hcl hl h =>
      obtain ⟨α, as, ha, _, hs⟩ := h.preserves_accessFields 0 none [τ] rfl
      simp only [BC.accessFields, ↓reduceIte, Option.some.injEq, Prod.mk.injEq] at ha
      rcases ha with ⟨rfl, rfl⟩
      exact hs.get (i := 0) (by simp) (by simp)
  case h_2 α p σ β q τ hw hcl hl h =>
      have hdβ : ¬ BC.LftDead Γ (BC.LftVar.toFree? (some β)) :=
        BC.LftLiveOptV.not_dead_toFree hl.unfoldStep.1 (by simp)
      have hdα := h.observation_source (by trivial) hl
      obtain ⟨γ, as, ha, hge, hs⟩ := h.preserves_accessFields 2 (BC.LftVar.toFree? (some β)) [τ]
        (by simp only [BC.accessFields, ↓reduceIte, if_neg hdβ])
      simp only [BC.accessFields, ↓reduceIte, if_neg hdα, Option.some.injEq,
        Prod.mk.injEq] at ha
      rcases ha with ⟨rfl, rfl⟩
      have h0 := h.pkill
      have hw' := (h0.wellFormedL_iff hD).mp hw
      have hqp := (h.mutBorrow_promise hdβ).pkill
      exact ⟨hge, (hqp.toCompatRec hD (BC.Value.WellFormedL.mutBorrow_iff.mp hw').2.1).symm,
        hs.get (i := 0) (by simp) (by simp)⟩
  case h_3 α σ β τ hw hcl hl h =>
      have hdβ : ¬ BC.LftDead Γ (BC.LftVar.toFree? (some β)) :=
        BC.LftLiveOptV.not_dead_toFree hl.unfoldStep.1 (by simp)
      have hdα := h.observation_source (by trivial) hl
      obtain ⟨γ, as, ha, hge, hs⟩ := h.preserves_accessFields 3 (BC.LftVar.toFree? (some β)) [τ]
        (by simp only [BC.accessFields, ↓reduceIte, if_neg hdβ])
      simp only [BC.accessFields, ↓reduceIte, if_neg hdα, Option.some.injEq,
        Prod.mk.injEq] at ha
      rcases ha with ⟨rfl, rfl⟩
      exact ⟨hge, hs.get (i := 0) (by simp) (by simp)⟩
  case h_4 vs ws hw hcl hl h =>
      obtain ⟨α, as, ha, _, hs⟩ := h.preserves_accessFields 1 none ws rfl
      simp only [BC.accessFields, ↓reduceIte, Option.some.injEq, Prod.mk.injEq] at ha
      rcases ha with ⟨rfl, rfl⟩
      exact ⟨hs.length_eq, fun i hi => hs.get hi (by simpa only [hs.length_eq] using hi)⟩
  case h_5 T n τs vs U m σs ws hw hcl hl h =>
      obtain ⟨hT, hn, hargs, hfields⟩ := h.cons_components hD hw hcl hεp
      exact ⟨hT.symm, hn.symm, hargs.length_eq,
        fun j hj => hargs.get hj (by simpa only [hargs.length_eq] using hj),
        hfields.length_eq,
        fun i hi => hfields.get hi (by simpa only [hfields.length_eq] using hi)⟩
  case h_6 => trivial

/-- `Value.no_opaque_observation` under `⊢_ghost ≤ˢ`. -/
theorem Value.no_opaque_observationM
    {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : LLBCA.LftCtx}
    {Α : BC.LftSet} {allow : Bool} {v : Value} {τ : BC.Value}
    (hw : v.WellFormed D Δ Γ Α allow) (hv : v.AllValidLifetimes Γ)
    (ho : τ.ObservationHead) (hl : τ.AllValidLifetimes Γ)
    (hs : SharedSubtypeGhost D Δ Γ v.toBC τ) :
    match v with
    | .mutLoan .. | .virtualMutLoan .. | .cyclicMutBorrow ..
      | .deadMutBorrow .. | .deadShrBorrow .. | .bot ..
      | .resLoan .. | .resBorrow .. | .cyclicResLoan .. => False
    | _ => True := by
  cases v with
  | ifThenElse => trivial
  | activatedResLoan | activatedResBorrow | cyclicResBorrow => trivial
  | resLoan res ℓ a₀ α p current vis b₀ β f ts =>
      cases res with
      | false =>
          cases vis with
          | false => exact ((hw.2.2.2.2.2.2.2.2.1 rfl).leDead hw.2.1).not_live hv.2.2.1
          | true =>
              simp only [Value.toBC] at hs
              exact ((obs_deadM (by simp) (hs.observation_source ho hl)).leDead hw.2.1).not_live hv.2.2.1
      | true =>
          simp only [Value.toBC] at hs
          have hh := hs.observed_head ho hl
          have hd : ¬ BC.LftDead Γ β := fun hd => (hd.leDead hw.2.1).not_live hv.2.2.1
          rcases hh with hh | ⟨kind, a, values, hh⟩
          · simp only [sharedAdtHead, BC.LftVar.toFree?_monadLift, decide_eq_false hd,
              Bool.false_and, Bool.false_eq_true] at hh
          · simp only [BC.accessFields, BC.LftVar.toFree?_monadLift, if_neg hd, reduceCtorEq] at hh
  | resBorrow res_b ℓ a₀ α p ts b₀ β f =>
      cases res_b with
      | false => exact (hw.2.2.2.1 rfl).not_live hv.2.1
      | true =>
          simp only [Value.toBC] at hs
          have hh := SharedReservedRoot.resBorrow
            (current := BC.Value.tuple []) (fun hd => hd.not_live hv.2.1)
            hs
          cases τ with
          | mutBorrow α p c | shrBorrow α c =>
              cases α with
              | none => cases ho
              | some a => exact BC.LftLiveOptV.not_dead_toFree hl.unfoldStep.1 (by simp) hh
          | box | tuple | adt | cons => exact hh
          | lit | var | mutLoan | shrLoan | bot | resLoan | resBorrow | symbolic | ifThenElse | fnPtr => cases ho
  | cyclicResLoan vis ℓ Α_c b₀ β f ts current =>
      cases vis with
      | false => exact (hw.2.1 rfl).not_live hv.2.1
      | true =>
          simp only [Value.toBC] at hs
          exact (obs_deadM rfl (hs.observation_source ho hl)).not_live hv.2.1
  | lit l | var x c | tuple cs | box c | mutBorrow ℓ α₀ α p c
  | shrBorrow ℓ α₀ τ₀ α τ | cyclicMutLoan vis ℓ Α_c α τ_f τs
  | fakeMutLoan α c | shrLoan vis ℓ α c | adt T n cons αs τs cs | fnPtr => trivial
  | mutLoan vis ℓ α₀ α τ_f τs =>
      cases vis with
      | false => exact (hw.2.1 rfl).not_live hv.2.1
      | true =>
          simp only [Value.toBC] at hs
          exact (obs_deadM rfl (hs.observation_source ho hl)).not_live hv.2.1
  | virtualMutLoan α₀ α c τ_f τs =>
      simp only [Value.toBC] at hs
      exact (obs_deadM rfl (hs.observation_source ho hl)).not_live hv.2.1
  | cyclicMutBorrow ℓ Α_c α τ_p_0 p τ_c_0 c inner =>
      simp only [Value.toBC] at hs
      exact (hs.observation_source ho hl) (by simpa using hw.2.1)
  | deadMutBorrow α τ_p_0 p τ_c_0 c =>
      simp only [Value.toBC] at hs
      exact (hs.observation_source ho hl) (by simpa using hw.2.1)
  | deadShrBorrow α τ₀ τ =>
      simp only [Value.toBC] at hs
      exact (hs.observation_source ho hl) (by simpa using hw.1)
  | bot inner τ =>
      simp only [Value.toBC] at hs
      exact hs.observation_source ho hl

end BorrowCheck.LLBCA

end
