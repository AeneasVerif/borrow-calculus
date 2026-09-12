module

public import BorrowCheck.LLBCA.Proofs.Sim.Call.Fresh
public import BorrowCheck.LLBCA.Proofs.ToBC

@[expose] public section

namespace BorrowCheck.LLBCA.Call.Held

def boxedLoan (α : Lifetime) : Value :=
  .box (.shrLoan true ⟨0⟩ (some α) (.lit (.bool false)))

def borrower (α : Lifetime) : Value :=
  .shrBorrow ⟨0⟩ [] α (.lit .bool) (some α) (.lit .bool)

def source (α : Lifetime) : Env :=
  ⟨[.binding (.named "x") (boxedLoan α),
    .binding (.named "y") (borrower α)]⟩

def afterMove (α : Lifetime) (τ : BC.Value) : Env :=
  ⟨[.binding (.named "x") (.bot none τ),
    .binding (.named "y") (borrower α)]⟩

theorem move_box (D : BC.DeclCtx) (Δ : TyVarCtx) (Γ : BC.LftCtx) (α : Lifetime) :
    EvalOp D Δ Γ (source α) (.move ⟨"x", []⟩) (boxedLoan α)
      (afterMove α (boxedLoan α).toBC) := by
  exact .move rfl (.base rfl rfl (.base rfl rfl)) (.box rfl)
    (ToBC.total (by simp [boxedLoan, Value.ConsIndexed]))
    (.refl rfl) (.base rfl (.base rfl rfl) rfl)

theorem bc_move_box (D : BC.DeclCtx) (Δ : BC.TyVarCtx) (Γ : BC.LftCtx) (α : Lifetime) :
    BC.EvalOp D Δ Γ (source α).toBC (.move ⟨"x", []⟩) (boxedLoan α).toBC
      (afterMove α (boxedLoan α).toBC).toBC := by
  simp only [source, afterMove, Env.toBC, Env.curFrame, Env.bindings, bindingsToBC,
    List.takeWhile_cons, List.takeWhile_nil, List.filterMap_cons, List.filterMap_nil,
    ↓reduceIte, Value.toBC]
  exact .move rfl (.base rfl rfl (.base rfl rfl rfl) rfl)
    (by simp [boxedLoan, Value.toBC, BC.Value.isMoveable])
    (.base rfl (.base rfl rfl) rfl)

theorem bc_copy (D : BC.DeclCtx) (Δ : BC.TyVarCtx) (Γ : BC.LftCtx)
    (α : Lifetime) (τ : BC.Value) :
    BC.EvalOp D Δ Γ (afterMove α τ).toBC (.copy ⟨"y", [.deref]⟩)
      (.lit .bool) (afterMove α τ).toBC := by
  have himage : (afterMove α τ).toBC =
      ⟨[("x", .bot τ), ("y", .shrBorrow (some α) (.lit .bool))]⟩ := by
    simp [afterMove, borrower, Env.toBC, Env.curFrame, Env.bindings,
      bindingsToBC, Value.toBC]
  rw [himage]
  exact .copy rfl
    (.base rfl rfl
      (.derefSharedBorrow rfl rfl rfl (Or.inl rfl) (.base rfl rfl rfl)) rfl)
    (.lit rfl rfl) rfl

private theorem read_afterMove {α : Lifetime} {τ : BC.Value} {π : Path} {v : Value}
    (h : EnvRead (afterMove α τ) π v) :
    v = .bot none τ ∨ v = borrower α := by
  cases h with
  | @base root hlook hread =>
      have hroot : root = .bot none τ ∨ root = borrower α := by
        cases hpos : π.pos with
        | zero => exact Or.inl (by simpa [Env.lookup, Env.bindings, afterMove, hpos] using hlook.symm)
        | succ i =>
            cases i with
            | zero => exact Or.inr (by simpa [Env.lookup, Env.bindings, afterMove, hpos] using hlook.symm)
            | succ i => simp [Env.lookup, Env.bindings, afterMove, hpos] at hlook
      rcases hroot with rfl | rfl
      · cases hread with
        | base hP hv => exact Or.inl hv
        | var | derefBox | derefMutBorrow | deadMutBorrow | deadShrBorrow
        | cyclicMutBorrow | virtualMutLoan | fakeMutLoan | shrLoan | fieldTuple
        | fieldAdt => simp_all only [reduceCtorEq]
        | bot heq hp hr => cases heq
      · unfold borrower at hread
        cases hread with
        | base hP hv => exact Or.inr hv
        | var | derefBox | derefMutBorrow | deadMutBorrow | deadShrBorrow
        | cyclicMutBorrow | virtualMutLoan | fakeMutLoan | shrLoan | fieldTuple
        | fieldAdt | bot => simp_all only [reduceCtorEq]

theorem no_bare_copy (D : BC.DeclCtx) (Δ : TyVarCtx) (Γ : BC.LftCtx)
    (α : Lifetime) (τ : BC.Value) :
    ¬ ∃ v Ω', EvalOp D Δ Γ (afterMove α τ) (.copy ⟨"y", [.deref]⟩) v Ω' := by
  rintro ⟨v, Ω', heval⟩
  cases heval with
  | move | lit | tuple | cons => simp_all only [reduceCtorEq]
  | copy heq hp hc hs ho =>
      cases heq
      cases hp with
      | @base i root hfind hlook hplace =>
          have hi : i = 1 := by
            change some 1 = some i at hfind
            exact Option.some.inj hfind.symm
          subst i
          have hroot : root = borrower α := by
            simpa [afterMove, Env.lookup, Env.bindings] using hlook.symm
          rw [hroot] at hplace
          unfold borrower at hplace
          cases hplace with
          | derefShrBorrow heq hloan hproj hc hp =>
              have h := read_afterMove hloan
              simp [borrower] at h
          | base | derefBox | derefMutBorrow | derefMutBorrowDerefCapa
          | enterDeadMutBorrow | enterDeadShrBorrow
          | enterSharedLoan | enterVirtualMutLoan | enterFakeMutLoan | cyclicMutLoan
          | enterVirtualBottom | fieldTuple | fieldAdt => simp_all only [reduceCtorEq]

theorem move_result {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : BC.LftCtx}
    {α : Lifetime} {v : Value} {Ω' : Env}
    (h : EvalOp D Δ Γ (source α) (.move ⟨"x", []⟩) v Ω') :
    ∃ τ, Ω' = afterMove α τ := by
  cases h with
  | copy | lit | tuple | cons => simp_all only [reduceCtorEq]
  | move heq hp hm ht hc hw =>
      cases heq
      cases hp with
      | @base i root hfind hlook hplace =>
          have hi : i = 0 := by
            change some 0 = some i at hfind
            exact Option.some.inj hfind.symm
          subst i
          have hroot : root = boxedLoan α := by
            simpa [source, Env.lookup, Env.bindings] using hlook.symm
          rw [hroot] at hplace
          unfold boxedLoan at hplace
          cases hplace with
          | base hP hv =>
              cases hw with
              | base hlook hwrite heq =>
                  cases hwrite with
                  | base hP hv => exact ⟨_, by rw [heq, hv]; rfl⟩
                  | var | derefBox | derefMutBorrow | deadMutBorrow | deadShrBorrow
                  | cyclicMutBorrow | virtualMutLoan | fakeMutLoan | shrLoan
                  | fieldTuple | fieldAdt | bot => simp_all only [reduceCtorEq]
          | derefBox | derefMutBorrow | derefMutBorrowDerefCapa
          | enterDeadMutBorrow | enterDeadShrBorrow | enterSharedLoan
          | enterVirtualMutLoan | enterFakeMutLoan | cyclicMutLoan
          | enterVirtualBottom | fieldTuple | fieldAdt => simp_all only [reduceCtorEq]

theorem no_bare_chain (D : BC.DeclCtx) (Δ : TyVarCtx) (Γ : BC.LftCtx)
    (α : Lifetime) :
    ¬ ∃ v₁ Ω₁ v₂ Ω₂,
      EvalOp D Δ Γ (source α) (.move ⟨"x", []⟩) v₁ Ω₁ ∧
      EvalOp D Δ Γ Ω₁ (.copy ⟨"y", [.deref]⟩) v₂ Ω₂ := by
  rintro ⟨v₁, Ω₁, v₂, Ω₂, hmove, hcopy⟩
  obtain ⟨τ, rfl⟩ := move_result hmove
  exact no_bare_copy D Δ Γ α τ ⟨v₂, Ω₂, hcopy⟩

/-- A held earlier argument can be essential to the next operand's place lookup.
    Full source invariant and acyclicity are proved separately in HeldInvariant;
    HeldCounterexample packages the sequence into an actual CALL. -/
theorem held_copy (D : BC.DeclCtx) (Δ : TyVarCtx) (Γ : BC.LftCtx)
    (α : Lifetime) (τ : BC.Value) :
    EvalOp D Δ Γ (Env.consAnonList [boxedLoan α] (afterMove α τ))
      (.copy ⟨"y", [.deref]⟩) (.lit (.bool false))
      (Env.consAnonList [boxedLoan α] (afterMove α τ)) := by
  refine .copy (π := ⟨0, [.deref, .loan]⟩) rfl ?_
    (.lit rfl rfl) (.refl rfl) rfl
  refine .base (i := 2) rfl rfl ?_
  refine .derefShrBorrow (π' := ⟨0, [.deref]⟩) (vis := true) (β := some α)
    rfl ?_ rfl (Or.inl rfl)
    (.base rfl rfl)
  exact .base rfl (.derefBox rfl rfl (.base rfl rfl))

/-- At the third operand, the earlier loan is behind the second result. -/
theorem held_copy_after_literal (D : BC.DeclCtx) (Δ : TyVarCtx) (Γ : BC.LftCtx)
    (α : Lifetime) (τ : BC.Value) (b : Bool) :
    EvalOp D Δ Γ
      (Env.consAnonList [.lit (.bool b), boxedLoan α] (afterMove α τ))
      (.copy ⟨"y", [.deref]⟩) (.lit (.bool false))
      (Env.consAnonList [.lit (.bool b), boxedLoan α] (afterMove α τ)) := by
  refine .copy (π := ⟨1, [.deref, .loan]⟩) rfl ?_
    (.lit rfl rfl) (.refl rfl) rfl
  refine .base (i := 3) rfl rfl ?_
  refine .derefShrBorrow (π' := ⟨1, [.deref]⟩) (vis := true) (β := some α)
    rfl ?_ rfl (Or.inl rfl) (.base rfl rfl)
  exact .base rfl (.derefBox rfl rfl (.base rfl rfl))

end BorrowCheck.LLBCA.Call.Held

end
