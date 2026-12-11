module

public import BorrowCheck.LLBCA.Proofs.Sim.Paths.Place
public import BorrowCheck.LLBCA.Proofs.Sim.Refinement.Cyclic.CyclicViewsEnv

@[expose] public section

namespace BorrowCheck.LLBCA

/-- A physical, BC-visible spine. Pending currents are visible only in a
    visible RL; retained cyclic payloads and opaque wrappers are excluded. -/
def VisibleViewSpine (Γ : BC.LftCtx) : Value → PathElems → Value → Prop
  | source, [], leaf => source = leaf
  | .box c, .deref :: P, leaf => VisibleViewSpine Γ c P leaf
  | .mutBorrow _ _ _ _ _ c, .deref :: P, leaf => VisibleViewSpine Γ c P leaf
  | .shrLoan _ _ _ c, .loan :: P, leaf => VisibleViewSpine Γ c P leaf
  | .fakeMutLoan a c, .loan :: P, leaf => BC.LftDead Γ a ∧ VisibleViewSpine Γ c P leaf
  | .resLoan true _ _ _ _ c _ _ _ _ _, .loan :: P, leaf => VisibleViewSpine Γ c P leaf
  | .tuple vs, .field i :: P, leaf => ∃ hi : i < vs.length, VisibleViewSpine Γ vs[i] P leaf
  | .adt _ _ true _ _ vs _ _ _, .field i :: P, leaf => ∃ hi : i < vs.length, VisibleViewSpine Γ vs[i] P leaf
  | _, _, _ => False

theorem VisibleViewSpine.toWriteRead
    {Γ : BC.LftCtx} {v w : Value} {P : PathElems} (h : VisibleViewSpine Γ v P w) :
    WriteRead v P w := by
  induction P generalizing v with
  | nil => exact .base rfl h.symm
  | cons e P ih =>
      cases v with
      | box c =>
          cases e with
          | deref => exact .derefBox rfl rfl (ih h)
          | var | loan | cycle | bot | field | ifThenElse => cases h
      | mutBorrow ℓ a₀ a p c =>
          cases e with
          | deref => exact .derefMutBorrow rfl rfl (ih h)
          | var | loan | cycle | bot | field | ifThenElse => cases h
      | shrLoan vis ℓ a c =>
          cases e with
          | loan => exact .shrLoan rfl rfl (ih h)
          | var | deref | cycle | bot | field | ifThenElse => cases h
      | fakeMutLoan a c =>
          cases e with
          | loan => exact .fakeMutLoan rfl rfl (ih h.2)
          | var | deref | cycle | bot | field | ifThenElse => cases h
      | resLoan res ℓ a₀ a p c vis b₀ b f ts =>
          cases res with
          | false =>
              cases e with
              | var | deref | loan | cycle | bot | field | ifThenElse => cases h
          | true =>
              cases e with
              | loan => exact .resLoan rfl rfl (ih h)
              | var | deref | cycle | bot | field | ifThenElse => cases h
      | tuple vs =>
          cases e with
          | field i =>
              obtain ⟨hi, h⟩ := h
              exact .fieldTuple rfl (List.getElem?_eq_getElem hi) rfl (ih h)
          | var | deref | loan | cycle | bot | ifThenElse => cases h
      | adt T n cons as args vs =>
          cases cons with
          | false =>
              cases e with
              | var | deref | loan | cycle | bot | field | ifThenElse => cases h
          | true =>
              cases e with
              | field i =>
                  obtain ⟨hi, h⟩ := h
                  exact .fieldAdt rfl (List.getElem?_eq_getElem hi) rfl (ih h)
              | var | deref | loan | cycle | bot | ifThenElse => cases h
      | lit | var | mutLoan | deadMutBorrow | cyclicMutLoan | cyclicMutBorrow | pinnedMutBorrow
      | virtualMutLoan | shrBorrow | deadShrBorrow | bot | resBorrow
      | activatedResLoan | activatedResBorrow | cyclicResLoan | cyclicResBorrow
      | ifThenElse | fnPtr | variants =>
          cases e with
          | var | deref | loan | cycle | bot | field | ifThenElse => cases h

theorem VisibleViewSpine.read
    {Γ : BC.LftCtx} {v w : Value} {P : PathElems} (h : VisibleViewSpine Γ v P w) :
    Read v P w := h.toWriteRead.toRead

theorem WriteRead.cycleFree
    {v w : Value} {P : PathElems} (h : WriteRead v P w) :
    v.CycleFreePath P := by
  induction h with
  | base hp hv => subst hp; trivial
  | ifThenElse hv hp h ih =>
      subst hv
      subst hp
      refine ⟨trivial, ?_⟩
      intro c he
      simp only [Value.childAt, Option.some.injEq] at he
      subst c
      exact ih
  | derefBox hv hp h ih | derefMutBorrow hv hp h ih | shrLoan hv hp h ih
  | fakeMutLoan hv hp h ih | resLoan hv hp h ih | activatedResLoan hv hp h ih
  | activatedResBorrow hv hp h ih | virtualBottom hv hp h ih
  | deadMutBorrow hv hp h ih | deadShrBorrow hv hp h ih =>
      subst hv; subst hp
      refine ⟨trivial, ?_⟩
      intro c he
      simp only [Value.childAt, Option.some.injEq] at he
      subst c
      exact ih
  | fieldTuple hv hget hp h ih | fieldAdt hv hget hp h ih | fieldVariants hv hget hp h ih =>
      subst hv; subst hp
      refine ⟨trivial, ?_⟩
      intro c he
      simp only [Value.childAt] at he
      have heq := Option.some.inj (he.symm.trans hget)
      subst c
      exact ih

theorem VisibleViewSpine.cycleFree
    {Γ : BC.LftCtx} {v w : Value} {P : PathElems} (h : VisibleViewSpine Γ v P w) :
    v.CycleFreePath P := h.toWriteRead.cycleFree

end BorrowCheck.LLBCA

end
