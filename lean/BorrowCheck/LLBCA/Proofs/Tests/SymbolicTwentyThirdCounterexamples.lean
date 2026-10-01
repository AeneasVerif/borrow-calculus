module

public import BorrowCheck.BC.Substitution
public import BorrowCheck.BC.Reorganization

@[expose] public section

namespace BorrowCheck.LLBCA.SymbolicTwentyThirdCounterexamples

/-- This refutes unrestricted helper commutation, not the complete body theorem
    with its primitive transport premises. The source variable is symbol-free. -/
theorem type_substitution_expand_not_commute :
    ∃ (σ : BC.Subst) (v : BC.Value) (s : BC.SymbolId) (b : Bool),
      v.symbols = ∅ ∧
      (v.expandSymb s b).subst σ ≠ (v.subst σ).expandSymb s b := by
  refine ⟨⟨id, fun _ => .ifThenElse ⟨0⟩ (.lit .bool) (.lit .bool)⟩,
    .var "T", ⟨0⟩, true, ?_, ?_⟩
  · simp only [BC.Value.symbols]
  · simp [BC.Value.expandSymb, BC.Value.subst]

/-- A known root flag can restore a conditional erased by expansion, without
    any equality between the expanded and unexpanded environments. -/
theorem root_conditional_reconstruction :
    BC.Reorg .empty .empty .empty
      ⟨[("flag", .lit (.val (.bool true))), ("payload", .lit .bool)]⟩ .empty
      ⟨[("flag", .lit (.val (.bool true))),
        ("payload", .ifThenElse ⟨0⟩ (.lit .bool) (.lit .bool))]⟩ := by
  let middle : BC.Env :=
    ⟨[("flag", .symbolic ⟨0⟩ (.val (.bool true))), ("payload", .lit .bool)]⟩
  let guarded : BC.Env :=
    ⟨[("flag", .symbolic ⟨0⟩ (.val (.bool true))),
      ("payload", .ifThenElse ⟨0⟩ (.lit .bool) (.lit .bool))]⟩
  have hfresh : BC.DirectReorg .empty .empty .empty
      ⟨[("flag", .lit (.val (.bool true))), ("payload", .lit .bool)]⟩ .empty middle :=
    .freshSymbolic (s := ⟨0⟩) (p := ⟨"flag", []⟩) (π := ⟨0, []⟩)
      (by simp [BC.Env.symbols, BC.Value.symbols])
      (.base rfl rfl (.base rfl rfl rfl) rfl)
      (.base rfl (.base rfl rfl) rfl) rfl
  have hguard : BC.DirectReorg .empty .empty .empty middle .empty guarded :=
    .addIfThenElseTrue
      (p := ⟨"flag", []⟩) (π := ⟨0, []⟩)
      (p' := ⟨"payload", []⟩) (π' := ⟨1, []⟩)
      (.base rfl rfl (.base rfl rfl rfl) rfl)
      (.base rfl rfl (.base rfl rfl rfl) rfl)
      (.refl rfl) trivial (by simp only [BC.Value.WellFormed])
      (.base rfl (.base rfl rfl) rfl) rfl
  have hrestore : BC.DirectReorg .empty .empty .empty guarded .empty
      ⟨[("flag", .lit (.val (.bool true))),
        ("payload", .ifThenElse ⟨0⟩ (.lit .bool) (.lit .bool))]⟩ := by
    refine .subtype rfl (.cons ⟨rfl, .symbolicElim rfl rfl⟩
      (.cons ⟨rfl, .refl rfl⟩ .nil)) ?_
    intro p hp
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl
    · trivial
    · exact ⟨trivial, trivial⟩
  apply Relation.ReflTransGen.trans (b := (BC.LftCtx.empty, middle))
  · exact .single hfresh
  · apply Relation.ReflTransGen.trans (b := (BC.LftCtx.empty, guarded))
    · exact .single hguard
    · exact .single hrestore

/-- The successful root reconstruction cannot simply descend through an
    immutable shared reference: the insertion rule requires mutable access. -/
theorem no_mut_access_through_shared_borrow
    {Γ : BC.LftCtx} {α : Option BC.Lifetime} {v out : BC.Value}
    {P : List BC.Proj} {Pi : BC.PathElems} :
    ¬ BC.Access Γ (.shrBorrow α v) (.deref :: P) .mut out Pi := by
  intro h
  cases h with
  | base hp => cases hp
  | derefSharedBorrow hv hp hPi hcap hi =>
      rcases hcap with hm | ⟨β, hm, hl⟩
      · cases hm
      · cases hm
  | derefBox hv | derefMutBorrow hv | enterMutableLoan hv
  | enterSharedLoan hv | enterReservedLoan hv | fieldTuple hv | fieldCons hv => cases hv

/-- Promise metadata can be restored by contravariance even though there is
    no mutable source-place projection into it. -/
theorem promise_conditional_reconstruction
    (D : BC.DeclCtx) (Δ : BC.TyVarCtx) (Γ : BC.LftCtx)
    (α : Option BC.Lifetime) (symbol : BC.SymbolId) :
    BC.Subtype D Δ Γ ∅ (.mutBorrow α (.lit .bool) (.lit .bool))
      (.mutBorrow α (.ifThenElse symbol (.lit .bool) (.lit .bool)) (.lit .bool)) :=
  .mutBorrow rfl rfl (.refl rfl)
    (.ifThenElseElim rfl (.refl rfl) (.refl rfl)) (.refl rfl)

/-- Expanding substitution images also changes static call arguments.
    This only rejects the unchanged-code shortcut, not the original theorem. -/
theorem branch_dependent_substitution_changes_code :
    ∃ (σ : BC.Subst) (stmt : BC.Statement),
      stmt.subst σ ≠ stmt.subst
        ⟨σ.lft, fun a => (σ.ty a).expandSymb ⟨0⟩ true⟩ := by
  refine ⟨⟨id, fun _ => .ifThenElse ⟨0⟩ (.lit .bool) (.lit .bool)⟩,
    .call ⟨"out", []⟩ "f" [] [.var "T"] [], ?_⟩
  simp [BC.Statement.subst, BC.Value.subst, BC.Value.expandSymb]

end BorrowCheck.LLBCA.SymbolicTwentyThirdCounterexamples
