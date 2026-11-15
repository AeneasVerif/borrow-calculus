/-
  BorrowCheck.LLBCA.Proofs.ExtSubtyping.Mode — the strict mode of the LLBCα moded extended
  subtyping (`LLBCA/ExtSubtyping.lean`) is BC's extended subtyping. Proof-only.
-/
module

public import BorrowCheck.LLBCA.ExtSubtyping

@[expose] public section

namespace BorrowCheck.BC

/-! ### `seal_if_dead_μ` -/

theorem ExtLftCtx.sealIfDead_eq_or (Γ : ExtLftCtx) (α β : Option Lifetime) :
    Γ.sealIfDead α β = Γ ∨ Γ.sealIfDead α β = Γ.seal := by
  unfold ExtLftCtx.sealIfDead
  by_cases h : α = none ∨ β = none
  · exact Or.inr (if_pos h)
  · exact Or.inl (if_neg h)

/-- `seal_if_dead_μ(Γ, α^?, β^?)` is `Γ` or `seal(Γ)`. -/
theorem _root_.BorrowCheck.LLBCA.ExtMode.sealIfDead_eq_or
    (μ : LLBCA.ExtMode) (Γ : ExtLftCtx) (α β : Option Lifetime) :
    μ.sealIfDead Γ α β = Γ ∨ μ.sealIfDead Γ α β = Γ.seal := by
  cases μ with
  | strict => exact Γ.sealIfDead_eq_or α β
  | permissive => exact Or.inl rfl

theorem _root_.BorrowCheck.LLBCA.ExtMode.sealIfDead_ctx
    (μ : LLBCA.ExtMode) (Γ : ExtLftCtx) (α β : Option Lifetime) :
    (μ.sealIfDead Γ α β).ctx = Γ.ctx := by
  rcases μ.sealIfDead_eq_or Γ α β with h | h
  · rw [h]
  · rw [h]; rfl

theorem _root_.BorrowCheck.LLBCA.ExtMode.sealIfDead_forbidden
    (μ : LLBCA.ExtMode) (Γ : ExtLftCtx) (α β : Option Lifetime) :
    (μ.sealIfDead Γ α β).forbidden = Γ.forbidden := by
  rcases μ.sealIfDead_eq_or Γ α β with h | h
  · rw [h]
  · rw [h]
    simp [ExtLftCtx.seal, ExtLftCtx.forbidden, ExtLftCtx.exists]

theorem _root_.BorrowCheck.LLBCA.ExtMode.sealIfDead_hide
    {μ : LLBCA.ExtMode} {Γ : ExtLftCtx} {α β : Option Lifetime}
    (h : Γ.hide = ∅) : (μ.sealIfDead Γ α β).hide = ∅ := by
  rcases μ.sealIfDead_eq_or Γ α β with he | he
  · rw [he, h]
  · rw [he]; rfl

theorem _root_.BorrowCheck.LLBCA.ExtMode.sealIfDead_reveal
    {μ : LLBCA.ExtMode} {Γ : ExtLftCtx} {α β : Option Lifetime}
    (h : Γ.reveal = ∅) : (μ.sealIfDead Γ α β).reveal = ∅ := by
  rcases μ.sealIfDead_eq_or Γ α β with he | he
  · rw [he, h]
  · rw [he]; rfl

/-- In a context that neither hides nor reveals, `seal_if_dead_μ` changes nothing. -/
theorem _root_.BorrowCheck.LLBCA.ExtMode.sealIfDead_of_sealed
    {μ : LLBCA.ExtMode} {Γ : ExtLftCtx} {α β : Option Lifetime}
    (hH : Γ.hide = ∅) (hR : Γ.reveal = ∅) : μ.sealIfDead Γ α β = Γ := by
  rcases μ.sealIfDead_eq_or Γ α β with he | he
  · exact he
  · rw [he]
    obtain ⟨Ξ, H, R, Y⟩ := Γ
    simp only at hH hR
    subst hH hR
    simp [ExtLftCtx.seal, ExtLftCtx.forbidden, ExtLftCtx.exists]

/-! ### From BC's judgements to the strict mode -/

mutual

/-- `ExtSubtype` is the strict mode `LLBCA.ExtSubtype .strict`. -/
theorem ExtSubtype.toStrict {D : DeclCtx} {Δ : TyVarCtx} {Γ : ExtLftCtx} {Α : LftSet}
    {m : SubtypeMode} {τ τ' : Value}
    (h : ExtSubtype D Δ Γ Α m τ τ') :
    LLBCA.ExtSubtype .strict D Δ Γ Α m τ τ' := by
  match h with
  | .refl h0 h1 h2 => exact .refl h0 h1 h2
  | .literalValue h0 h1 => exact .literalValue h0 h1
  | .transRule h0 h1 => exact .transRule h0.toStrict h1.toStrict
  | .mutBorrow h0 h1 h2 h3 h4 h5 => exact .mutBorrow h0 h1 h2 h3 h4.toStrict h5.toStrict
  | .shrBorrow h0 h1 h2 h3 h4 => exact .shrBorrow h0 h1 h2 h3 h4.toStrict
  | .mutLoan h0 h1 h2 h3 h4 => exact .mutLoan h0 h1 h2 h3 h4.toStrict
  | .resBorrow h0 h1 h2 h3 h4 h5 h6 => exact .resBorrow h0 h1 h2 h3 h4 h5.toStrict h6.toStrict
  | .resBorrowActivate h0 h1 h2 h3 h4 => exact .resBorrowActivate h0 h1 h2 h3 h4
  | .resBorrowRight h0 h1 h2 => exact .resBorrowRight h0 h1 h2
  | .resLoan h0 h1 h2 h3 h4 h5 h6 h7 =>
      exact .resLoan h0 h1 h2 h3 h4 h5.toStrict h6.toStrict h7.toStrict
  | .resLoanActivate h0 h1 h2 h3 h4 h5 h6 h7 h8 =>
      exact .resLoanActivate h0 h1 h2 h3 h4 h5 h6 h7.toStrict h8.toStrict
  | .resLoanDeadRight h0 h1 h2 h3 h4 h5 h6 h7 h8 =>
      exact .resLoanDeadRight h0 h1 h2 h3 h4 h5 h6 h7 h8
  | .shrLoan h0 h1 h2 h3 h4 => exact .shrLoan h0 h1 h2 h3 h4.toStrict
  | .shrLoanSubsumed h0 h1 h2 h3 h4 h5 h6 => exact .shrLoanSubsumed h0 h1 h2 h3 h4 h5 h6.toStrict
  | .box h0 h1 h2 => exact .box h0 h1 h2.toStrict
  | .bot h0 h1 h2 h3 h4 => exact .bot h0 h1 h2.toStrict h3 h4
  | .mutLoanDeadLeft h0 h1 h2 h3 h4 => exact .mutLoanDeadLeft h0 h1 h2 h3 h4.toStrict
  | .shrLoanDeadLeft h0 h1 h2 h3 h4 => exact .shrLoanDeadLeft h0 h1 h2 h3 h4.toStrict
  | .mutLoanRight h0 h1 h2 h3 h4 h5 => exact .mutLoanRight h0 h1 h2 h3 h4.toStrict h5.toStrict
  | .mutLoanSame h0 h1 h2 h3 => exact .mutLoanSame h0 h1 h2 h3.toStrict
  | .shrLoanRight h0 h1 h2 h3 => exact .shrLoanRight h0 h1 h2 h3.toStrict
  | .tuple h0 h1 h2 h3 h4 h5 => exact .tuple h0 h1 h2 h3 h4 (fun x0 x1 => (h5 x0 x1).toStrict)
  | .adt h0 h1 h2 h3 h4 h5 h6 h7 h8 =>
      exact .adt h0 h1 h2 h3 h4 h5 h6 h7 (fun x0 x1 => (h8 x0 x1).toStrict)
  | .cons h0 h1 h2 h3 h4 h5 h6 h7 =>
      exact .cons h0 h1 h2 h3 h4 h5 h6 (fun x0 x1 => (h7 x0 x1).toStrict)
  | .consAdt h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 h13 h14 h15 h16 =>
      exact .consAdt h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 h13 h14 h15 (fun x0 x1 x2 => (h16
        x0 x1 x2).toStrict)
  | .adtStruct h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 h13 h14 h15 h16 =>
      exact .adtStruct h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 h13 h14 h15 (fun x0 x1 x2 =>
        (h16 x0 x1 x2).toStrict)
  | .fnPtr h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 h13 h14 h15 h16 h17 =>
      exact .fnPtr h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 h13 h14 h15 (fun x0 x1 => (h16 x0
        x1).toStrict) h17.toStrict
  | .symbolicElim h0 h1 h2 => exact .symbolicElim h0 h1 h2
  | .symbolicSubtype h0 h1 h2 h3 => exact .symbolicSubtype h0 h1 h2 h3.toStrict
  | .ifThenElse h0 h1 h2 h3 => exact .ifThenElse h0 h1 h2.toStrict h3.toStrict
  | .sharedShrLoanLeft h0 h1 h2 h3 => exact .sharedShrLoanLeft h0 h1 h2 h3.toStrict
  | .sharedBot h0 h1 h2 h3 => exact .sharedBot h0 h1 h2 h3
  | .sharedMutLoanRight h0 h1 h2 h3 h4 => exact .sharedMutLoanRight h0 h1 h2 h3 h4.toStrict
  | .sharedResLoan h0 h1 h2 h3 h4 h5 h6 h7 h8 =>
      exact .sharedResLoan h0 h1 h2 h3 h4 h5 h6 h7.toStrict h8.toStrict
  | .sharedResLoanActivate h0 h1 h2 h3 h4 h5 h6 => exact .sharedResLoanActivate h0 h1 h2 h3 h4 h5 h6

/-- `ExtSubtypeV` is the strict mode `LLBCA.ExtSubtypeV .strict`. -/
theorem ExtSubtypeV.toStrict {D : DeclCtx} {Δ : TyVarCtx} {Γ : ExtLftCtx} {m : SubtypeMode}
    {p : Variance} {τ τ' : Value}
    (h : ExtSubtypeV D Δ Γ m p τ τ') :
    LLBCA.ExtSubtypeV .strict D Δ Γ m p τ τ' := by
  match h with
  | .covariant h0 => exact .covariant h0.toStrict
  | .contravariant h0 => exact .contravariant h0.toStrict
  | .invariant h0 h1 => exact .invariant h0.toStrict h1.toStrict

/-- `ExtForgettable` is the strict mode `LLBCA.ExtForgettable .strict`. -/
theorem ExtForgettable.toStrict {D : DeclCtx} {Δ : TyVarCtx} {Γ : ExtLftCtx} {α : Option Lifetime}
    {Α : LftSet} {inside : Bool} {τ : Value}
    (h : ExtForgettable D Δ Γ α Α inside τ) :
    LLBCA.ExtForgettable .strict D Δ Γ α Α inside τ := by
  match h with
  | .subtype h0 h1 h2 => exact .subtype h0 h1.toStrict h2.toStrict
  | .var h0 h1 => exact .var h0 h1
  | .box h0 h1 => exact .box h0 h1.toStrict
  | .lit h0 => exact .lit h0
  | .shrBorrow h0 h1 => exact .shrBorrow h0 h1
  | .bot h0 => exact .bot h0
  | .fnPtr h0 h1 => exact .fnPtr h0 h1
  | .tuple h0 h1 h2 h3 => exact .tuple h0 h1 h2 (fun x0 x1 => (h3 x0 x1).toStrict)
  | .mutLoan h0 h1 h2 h3 => exact .mutLoan h0 h1 h2.toStrict h3
  | .shrLoan h0 h1 h2 h3 => exact .shrLoan h0 h1 h2.toStrict h3
  | .mutBorrow h0 h1 h2 h3 h4 => exact .mutBorrow h0 h1 h2 h3.toStrict h4.toStrict
  | .resBorrow h0 h1 => exact .resBorrow h0 h1.toStrict
  | .resLoan h0 h1 h2 => exact .resLoan h0 h1.toStrict h2.toStrict
  | .adt h0 h1 h2 h3 h4 h5 h6 h7 =>
      exact .adt h0 h1 h2 h3 h4 h5 h6 (fun x0 x1 x2 => (h7 x0 x1 x2).toStrict)
  | .cons h0 h1 h2 h3 h4 h5 h6 h7 =>
      exact .cons h0 h1 h2 h3 h4 h5 h6 (fun x0 x1 => (h7 x0 x1).toStrict)
  | .consExists h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 =>
      exact .consExists h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 (fun x0 x1 => (h11 x0 x1).toStrict)
  | .struct h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 =>
      exact .struct h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 (fun x0 x1 x2 => (h11 x0 x1 x2).toStrict)
  | .symbolic h0 => exact .symbolic h0
  | .ifThenElse h0 h1 h2 => exact .ifThenElse h0 h1.toStrict h2.toStrict

end

/-! ### From the strict mode to BC's judgements -/

mutual

/-- The strict mode `LLBCA.ExtSubtype .strict` is `ExtSubtype`. -/
theorem _root_.BorrowCheck.LLBCA.ExtSubtype.toBC
    {D : DeclCtx} {Δ : TyVarCtx} {Γ : ExtLftCtx} {Α : LftSet}
    {m : SubtypeMode} {τ τ' : Value}
    (h : LLBCA.ExtSubtype .strict D Δ Γ Α m τ τ') :
    ExtSubtype D Δ Γ Α m τ τ' := by
  match h with
  | .refl h0 h1 h2 => exact .refl h0 h1 h2
  | .literalValue h0 h1 => exact .literalValue h0 h1
  | .transRule h0 h1 => exact .transRule h0.toBC h1.toBC
  | .mutBorrow h0 h1 h2 h3 h4 h5 => exact .mutBorrow h0 h1 h2 h3 h4.toBC h5.toBC
  | .shrBorrow h0 h1 h2 h3 h4 => exact .shrBorrow h0 h1 h2 h3 h4.toBC
  | .mutLoan h0 h1 h2 h3 h4 => exact .mutLoan h0 h1 h2 h3 h4.toBC
  | .resBorrow h0 h1 h2 h3 h4 h5 h6 => exact .resBorrow h0 h1 h2 h3 h4 h5.toBC h6.toBC
  | .resBorrowActivate h0 h1 h2 h3 h4 => exact .resBorrowActivate h0 h1 h2 h3 h4
  | .resBorrowRight h0 h1 h2 => exact .resBorrowRight h0 h1 h2
  | .resLoan h0 h1 h2 h3 h4 h5 h6 h7 => exact .resLoan h0 h1 h2 h3 h4 h5.toBC h6.toBC h7.toBC
  | .resLoanActivate h0 h1 h2 h3 h4 h5 h6 h7 h8 =>
      exact .resLoanActivate h0 h1 h2 h3 h4 h5 h6 h7.toBC h8.toBC
  | .resLoanDeadRight h0 h1 h2 h3 h4 h5 h6 h7 h8 =>
      exact .resLoanDeadRight h0 h1 h2 h3 h4 h5 h6 h7 h8
  | .shrLoan h0 h1 h2 h3 h4 => exact .shrLoan h0 h1 h2 h3 h4.toBC
  | .shrLoanSubsumed h0 h1 h2 h3 h4 h5 h6 => exact .shrLoanSubsumed h0 h1 h2 h3 h4 h5 h6.toBC
  | .box h0 h1 h2 => exact .box h0 h1 h2.toBC
  | .bot h0 h1 h2 h3 h4 => exact .bot h0 h1 h2.toBC h3 h4
  | .mutLoanDeadLeft h0 h1 h2 h3 h4 => exact .mutLoanDeadLeft h0 h1 h2 h3 h4.toBC
  | .shrLoanDeadLeft h0 h1 h2 h3 h4 => exact .shrLoanDeadLeft h0 h1 h2 h3 h4.toBC
  | .mutLoanRight h0 h1 h2 h3 h4 h5 => exact .mutLoanRight h0 h1 h2 h3 h4.toBC h5.toBC
  | .mutLoanSame h0 h1 h2 h3 => exact .mutLoanSame h0 h1 h2 h3.toBC
  | .shrLoanRight h0 h1 h2 h3 => exact .shrLoanRight h0 h1 h2 h3.toBC
  | .tuple h0 h1 h2 h3 h4 h5 => exact .tuple h0 h1 h2 h3 h4 (fun x0 x1 => (h5 x0 x1).toBC)
  | .adt h0 h1 h2 h3 h4 h5 h6 h7 h8 =>
      exact .adt h0 h1 h2 h3 h4 h5 h6 h7 (fun x0 x1 => (h8 x0 x1).toBC)
  | .cons h0 h1 h2 h3 h4 h5 h6 h7 => exact .cons h0 h1 h2 h3 h4 h5 h6 (fun x0 x1 => (h7 x0 x1).toBC)
  | .consAdt h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 h13 h14 h15 h16 =>
      exact .consAdt h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 h13 h14 h15 (fun x0 x1 x2 => (h16
        x0 x1 x2).toBC)
  | .adtStruct h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 h13 h14 h15 h16 =>
      exact .adtStruct h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 h13 h14 h15 (fun x0 x1 x2 =>
        (h16 x0 x1 x2).toBC)
  | .fnPtr h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 h13 h14 h15 h16 h17 =>
      exact .fnPtr h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 h13 h14 h15 (fun x0 x1 => (h16 x0
        x1).toBC) h17.toBC
  | .symbolicElim h0 h1 h2 => exact .symbolicElim h0 h1 h2
  | .symbolicSubtype h0 h1 h2 h3 => exact .symbolicSubtype h0 h1 h2 h3.toBC
  | .ifThenElse h0 h1 h2 h3 => exact .ifThenElse h0 h1 h2.toBC h3.toBC
  | .sharedShrLoanLeft h0 h1 h2 h3 => exact .sharedShrLoanLeft h0 h1 h2 h3.toBC
  | .sharedBot h0 h1 h2 h3 => exact .sharedBot h0 h1 h2 h3
  | .sharedMutLoanRight h0 h1 h2 h3 h4 => exact .sharedMutLoanRight h0 h1 h2 h3 h4.toBC
  | .sharedResLoan h0 h1 h2 h3 h4 h5 h6 h7 h8 =>
      exact .sharedResLoan h0 h1 h2 h3 h4 h5 h6 h7.toBC h8.toBC
  | .sharedResLoanActivate h0 h1 h2 h3 h4 h5 h6 => exact .sharedResLoanActivate h0 h1 h2 h3 h4 h5 h6

/-- The strict mode `LLBCA.ExtSubtypeV .strict` is `ExtSubtypeV`. -/
theorem _root_.BorrowCheck.LLBCA.ExtSubtypeV.toBC
    {D : DeclCtx} {Δ : TyVarCtx} {Γ : ExtLftCtx} {m : SubtypeMode}
    {p : Variance} {τ τ' : Value}
    (h : LLBCA.ExtSubtypeV .strict D Δ Γ m p τ τ') :
    ExtSubtypeV D Δ Γ m p τ τ' := by
  match h with
  | .covariant h0 => exact .covariant h0.toBC
  | .contravariant h0 => exact .contravariant h0.toBC
  | .invariant h0 h1 => exact .invariant h0.toBC h1.toBC

/-- The strict mode `LLBCA.ExtForgettable .strict` is `ExtForgettable`. -/
theorem _root_.BorrowCheck.LLBCA.ExtForgettable.toBC
    {D : DeclCtx} {Δ : TyVarCtx} {Γ : ExtLftCtx} {α : Option Lifetime}
    {Α : LftSet} {inside : Bool} {τ : Value}
    (h : LLBCA.ExtForgettable .strict D Δ Γ α Α inside τ) :
    ExtForgettable D Δ Γ α Α inside τ := by
  match h with
  | .subtype h0 h1 h2 => exact .subtype h0 h1.toBC h2.toBC
  | .var h0 h1 => exact .var h0 h1
  | .box h0 h1 => exact .box h0 h1.toBC
  | .lit h0 => exact .lit h0
  | .shrBorrow h0 h1 => exact .shrBorrow h0 h1
  | .bot h0 => exact .bot h0
  | .fnPtr h0 h1 => exact .fnPtr h0 h1
  | .tuple h0 h1 h2 h3 => exact .tuple h0 h1 h2 (fun x0 x1 => (h3 x0 x1).toBC)
  | .mutLoan h0 h1 h2 h3 => exact .mutLoan h0 h1 h2.toBC h3
  | .shrLoan h0 h1 h2 h3 => exact .shrLoan h0 h1 h2.toBC h3
  | .mutBorrow h0 h1 h2 h3 h4 => exact .mutBorrow h0 h1 h2 h3.toBC h4.toBC
  | .resBorrow h0 h1 => exact .resBorrow h0 h1.toBC
  | .resLoan h0 h1 h2 => exact .resLoan h0 h1.toBC h2.toBC
  | .adt h0 h1 h2 h3 h4 h5 h6 h7 =>
      exact .adt h0 h1 h2 h3 h4 h5 h6 (fun x0 x1 x2 => (h7 x0 x1 x2).toBC)
  | .cons h0 h1 h2 h3 h4 h5 h6 h7 => exact .cons h0 h1 h2 h3 h4 h5 h6 (fun x0 x1 => (h7 x0 x1).toBC)
  | .consExists h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 =>
      exact .consExists h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 (fun x0 x1 => (h11 x0 x1).toBC)
  | .struct h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 =>
      exact .struct h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 (fun x0 x1 x2 => (h11 x0 x1 x2).toBC)
  | .symbolic h0 => exact .symbolic h0
  | .ifThenElse h0 h1 h2 => exact .ifThenElse h0 h1.toBC h2.toBC

end

theorem _root_.BorrowCheck.LLBCA.ExtSubtype.strict_iff
    {D : DeclCtx} {Δ : TyVarCtx} {Γ : ExtLftCtx} {Α : LftSet}
    {m : SubtypeMode} {τ τ' : Value} :
    LLBCA.ExtSubtype .strict D Δ Γ Α m τ τ' ↔ ExtSubtype D Δ Γ Α m τ τ' :=
  ⟨LLBCA.ExtSubtype.toBC, ExtSubtype.toStrict⟩

theorem _root_.BorrowCheck.LLBCA.ExtSubtypeV.strict_iff {D : DeclCtx} {Δ : TyVarCtx} {Γ : ExtLftCtx}
    {m : SubtypeMode} {p : Variance} {τ τ' : Value} :
    LLBCA.ExtSubtypeV .strict D Δ Γ m p τ τ' ↔ ExtSubtypeV D Δ Γ m p τ τ' :=
  ⟨LLBCA.ExtSubtypeV.toBC, ExtSubtypeV.toStrict⟩

theorem _root_.BorrowCheck.LLBCA.ExtForgettable.strict_iff
    {D : DeclCtx} {Δ : TyVarCtx} {Γ : ExtLftCtx}
    {α : Option Lifetime} {Α : LftSet} {inside : Bool} {τ : Value} :
    LLBCA.ExtForgettable .strict D Δ Γ α Α inside τ ↔ ExtForgettable D Δ Γ α Α inside τ :=
  ⟨LLBCA.ExtForgettable.toBC, ExtForgettable.toStrict⟩

end BorrowCheck.BC

end
