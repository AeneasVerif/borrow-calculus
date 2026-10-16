module

public import BorrowCheck.LLBCA.Proofs.Sim.Refinement.Constructors.OrdinaryObservation
public import BorrowCheck.LLBCA.Proofs.Sim.Refinement.Constructors.SourceConstructorPullback

@[expose] public section

namespace BorrowCheck.BC


theorem SourceConstructorRefines.reverse_subtype
    {D : DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx} {Α : LftSet} {old new : Value}
    (hD : D.WellFormed) (hw : old.WellFormed D Δ) (hl : old.AllValidLifetimes Γ)
    (h : SourceConstructorRefines D Γ old new) (hs : SharedSubtype D Δ Γ old new)
    (hg : ConstructorRefines D old new ∨ AccessCoherent D Δ Γ old) :
    Subtype D Δ Γ Α old new := by
  classical
  by_cases he : new = old
  · exact .refl he.symm
  have hnw := h.wellFormed hD hw
  cases old with
  | symbolic | ifThenElse =>
      obtain ⟨n, hn⟩ := h.sourceDepth_of_ne he
      simp only [Value.sourceDepth, reduceCtorEq] at hn
  | lit | var | bot | fnPtr => exact (he (h.eq_of_opaque trivial)).elim
  | box c =>
    -- TODO(port): proof not yet ported to the open-binders rules (function-pointer binders opened at fresh lifetimes).
    sorry
  | mutBorrow a p c =>
      cases a with
      | none => exact (he (h.eq_of_opaque trivial)).elim
      | some a =>
        -- TODO(port): proof not yet ported to the open-binders rules (function-pointer binders opened at fresh lifetimes).
        sorry
  | shrBorrow a c =>
      cases a with
      | none => exact (he (h.eq_of_opaque trivial)).elim
      | some a =>
        -- TODO(port): proof not yet ported to the open-binders rules (function-pointer binders opened at fresh lifetimes).
        sorry
  | mutLoan a c =>
      cases a with
      | some a => exact (he (h.eq_of_opaque trivial)).elim
      | none =>
        -- TODO(port): proof not yet ported to the open-binders rules (function-pointer binders opened at fresh lifetimes).
        sorry
  | shrLoan a c =>
    -- TODO(port): proof not yet ported to the open-binders rules (function-pointer binders opened at fresh lifetimes).
    sorry
  | resLoan a p c b f =>
      cases b with
      | some b =>
          cases a with
          | none => exact (he (h.eq_of_opaque trivial)).elim
          | some a =>
              obtain ⟨a, rfl⟩ :=
                LftVar.free_of_LC_nil (Value.WellFormed.resLoan_iff.mp hw).2.2.2.2.2.1
              obtain ⟨b, rfl⟩ :=
                LftVar.free_of_LC_nil (Value.WellFormed.resLoan_iff.mp hw).2.2.2.2.2.2
              obtain ⟨d, rfl, hc⟩ := h.resLoan_some_inv
              rcases hg with hg | hg
              · exact (he (hg.eq_of_not_head (by
                  simp only [Value.ConstructorHead, Value.ObservationHead, not_false_eq_true]))).elim
              · -- TODO(port): proof not yet ported to the open-binders rules (function-pointer binders opened at fresh lifetimes).
                sorry
      | none =>
        -- TODO(port): proof not yet ported to the open-binders rules (function-pointer binders opened at fresh lifetimes).
        sorry
  | resBorrow a p b f =>
      cases b with
      | none => exact (he (h.eq_of_opaque trivial)).elim
      | some b =>
        -- TODO(port): proof not yet ported to the open-binders rules (function-pointer binders opened at fresh lifetimes).
        sorry
  | tuple vs =>
    -- TODO(port): proof not yet ported to the open-binders rules (function-pointer binders opened at fresh lifetimes).
    sorry
  | cons T n args vs =>
    -- TODO(port): proof not yet ported to the open-binders rules (function-pointer binders opened at fresh lifetimes).
    sorry
  | adt T as args =>
      rcases h.adt_inv with heq | ⟨n, fields, Td, heq, hT, hn, hlen, hfields⟩
      · exact (he heq).elim
      · -- TODO(port): proof not yet ported to the open-binders rules (function-pointer binders opened at fresh lifetimes).
        sorry
termination_by sizeOf new
decreasing_by
  all_goals
    remove_invImage_assumptions
    subst_vars
    simp_wf <;> first
    | omega
    | have hsize := List.sizeOf_lt_of_mem (List.getElem_mem hi')
      omega

end BorrowCheck.BC

end
