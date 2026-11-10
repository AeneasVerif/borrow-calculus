module

public import BorrowCheck.LLBCA.Reorganization
public import BorrowCheck.BC.Proofs.EndSource

@[expose] public section

namespace BorrowCheck.LLBCA

variable {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : BC.LftCtx}

/-! # `endable_source` across the phase (proof lemmas, v17.4 §R4.4)

LLBCα's `EndableSource Α τ` is BC's `EndSrc τ` (`BC/Proofs/EndSource.lean`), which does not depend
on `Α`, or a subtype of an instantiated forgettable type. Hence `EndableSource` itself does not
depend on `Α` (`EndableSource.change_alpha`), which settles the `Α` bookkeeping of §R4.4 for a loan
moved to a new position. It is closed downward under subtyping, and descends into loan contents;
its `EndSrc` part descends into box contents, tuple components and mutable-borrow currents
(`EndableSource.descend`). -/

theorem EndableSource.of_endSrc {Α : BC.LftSet} {τ : BC.Value}
    (h : BC.EndSrc D Δ.toBC Γ τ) : EndableSource D Δ Γ Α τ :=
  .inl (h.at Α)

/-- The two forms of an endable source. -/
theorem EndableSource.endSrc_or_inst {Α : BC.LftSet} {τ : BC.Value}
    (h : EndableSource D Δ Γ Α τ) :
    BC.EndSrc D Δ.toBC Γ τ ∨
      ∃ Α' τ', BC.Subtype D Δ.toBC Γ Α' τ τ' ∧ InstForgettable D Δ Γ τ' := by
  rcases h with ⟨τ', hsub, hτ'⟩ | hi
  · exact .inl ⟨Α, τ', hsub, hτ'⟩
  · exact .inr hi

/-- **`endable_source` does not depend on the enclosing shared-loan index.** -/
theorem EndableSource.change_alpha {Α Α' : BC.LftSet} {τ : BC.Value}
    (h : EndableSource D Δ Γ Α τ) : EndableSource D Δ Γ Α' τ := by
  rcases h.endSrc_or_inst with hs | hi
  · exact .of_endSrc hs
  · exact .inr hi

/-- `endable_source` is closed downward under subtyping. -/
theorem EndableSource.of_subtype {Α Α₁ : BC.LftSet} {σ τ : BC.Value}
    (hsub : BC.Subtype D Δ.toBC Γ Α₁ σ τ) (h : EndableSource D Δ Γ Α τ) :
    EndableSource D Δ Γ Α σ := by
  rcases h.endSrc_or_inst with hs | ⟨Α', τ', h', hi⟩
  · exact .of_endSrc (hs.of_subtype hsub)
  · exact .inr ⟨Α₁ ∪ Α', τ', (hsub.mono_alpha Finset.subset_union_left).trans
      (h'.mono_alpha Finset.subset_union_right), hi⟩

/-- **`EndableSource.mutLoan_content`** (v17.4 §R4.4). The loan's lifetime need not be dead: the
    content is below the loan (`Subtype-MutableLoan-Right`). -/
theorem EndableSource.mutLoan_content {Α : BC.LftSet} {γ : Option Lifetime} {τ : BC.Value}
    (h : EndableSource D Δ Γ Α (.mutLoan γ τ)) : EndableSource D Δ Γ Α τ :=
  h.of_subtype (Α₁ := ∅) (.mutLoanRight rfl rfl (.refl rfl))

/-- The content of a shared loan, at any index (`Subtype-SharedLoan-Right`). -/
theorem EndableSource.shrLoan_content {Α Α' : BC.LftSet} {γ : Option Lifetime} {τ : BC.Value}
    (h : EndableSource D Δ Γ Α (.shrLoan γ τ)) : EndableSource D Δ Γ Α' τ :=
  (h.of_subtype (Α₁ := ∅) (.shrLoanRight rfl rfl (.refl rfl))).change_alpha

/-- **`EndableSource.descend`** (v17.4 §R4.4), for the `EndSrc` form: along box contents, tuple
    components, mutable-borrow currents and loan contents, at any index. -/
theorem EndableSource.descend {Α : BC.LftSet} {τ τ₀ : BC.Value} (hD : D.WellFormed)
    (hp : Relation.ReflTransGen BC.Value.SrcChild τ τ₀) (hw : τ.WellFormed D Δ.toBC)
    (h : BC.EndSrc D Δ.toBC Γ τ) : EndableSource D Δ Γ Α τ₀ :=
  .of_endSrc (h.descend hD hp hw)

end BorrowCheck.LLBCA

end
