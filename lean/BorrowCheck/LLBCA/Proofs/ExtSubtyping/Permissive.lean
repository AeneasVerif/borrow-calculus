/-
  BorrowCheck.LLBCA.Proofs.ExtSubtyping.Permissive — every derivation of the LLBCα moded
  extended subtyping (`LLBCA/ExtSubtyping.lean`) is permissive; in particular the strict
  mode, BC's judgement (`ExtSubtyping/Mode.lean`), is included in the permissive one.
  Proof-only.
-/
module

public import BorrowCheck.LLBCA.Proofs.ExtSubtyping.Collapse

@[expose] public section

namespace BorrowCheck.BC

/-! ### Unsealing -/

/-- The identity maps `seal(Γ)` into `Γ`. -/
theorem ExtMorph.unseal (Γ : ExtLftCtx) : ExtMorph id Γ.seal Γ := by
  have hm : LftMorph (Option.map id) Γ.seal.ctx Γ.ctx := by
    rw [Option.map_id]; exact LftMorph.of_ctxLe (Ctx.Le.refl Γ.ctx)
  refine ⟨hm, fun x hx => ?_, fun x hx => ?_, fun x hx => ?_, fun x hx => ?_,
    fun x hx => ?_, fun x hx => ?_, fun x hx => ?_, fun x hx => ?_⟩
  · simp only [ExtLftCtx.seal, ExtLftCtx.forbidden, ExtLftCtx.exists, Finset.mem_union]
    exact Or.inr hx
  · simp only [ExtLftCtx.seal, ExtLftCtx.forbidden, ExtLftCtx.exists, Finset.mem_union]
    exact Or.inr (Or.inl (Or.inl hx))
  · simp only [ExtLftCtx.seal, ExtLftCtx.forbidden, ExtLftCtx.exists, Finset.mem_union]
    exact Or.inr (Or.inl (Or.inr hx))
  · exact absurd hx (Finset.notMem_empty _)
  · exact absurd hx (Finset.notMem_empty _)
  · simp [ExtLftCtx.seal, ExtLftCtx.exists] at hx
  · simp [ExtLftCtx.seal, ExtLftCtx.exists] at hx
  · simp [ExtLftCtx.seal, ExtLftCtx.exists] at hx

variable {μ : LLBCA.ExtMode}

/-- A derivation in `seal(Γ)` is a derivation in `Γ`. -/
theorem _root_.BorrowCheck.LLBCA.ExtSubtype.unseal
    {D : DeclCtx} {Δ : TyVarCtx} {Γ : ExtLftCtx} {Α : LftSet}
    {m : SubtypeMode} {τ τ' : Value} (h : LLBCA.ExtSubtype μ D Δ Γ.seal Α m τ τ') :
    LLBCA.ExtSubtype μ D Δ Γ Α m τ τ' := by
  have h' := h.collapses (ExtMorph.unseal Γ) (Α' := Α)
    fun β hβ => Or.inr (by rw [Option.map_id]; exact hβ)
  rwa [Value.substLifetimes_id, Value.substLifetimes_id] at h'

/-- `LLBCA.ExtSubtype.unseal` for extended forgettability. -/
theorem _root_.BorrowCheck.LLBCA.ExtForgettable.unseal {D : DeclCtx} {Δ : TyVarCtx} {Γ : ExtLftCtx}
    {α : Option Lifetime} {Α : LftSet} {inside : Bool} {τ : Value} (hα : Γ.NotForbidden α)
    (h : LLBCA.ExtForgettable μ D Δ Γ.seal α Α inside τ) : LLBCA.ExtForgettable μ D Δ Γ α Α inside
        τ := by
  have hα' : Γ.seal.NotForbidden α := hα.mono fun x hx => by rwa [ExtLftCtx.seal_forbidden] at hx
  have h' := h.collapses hα' (ExtMorph.unseal Γ) (Α' := Α)
    fun β hβ => Or.inr (by rw [Option.map_id]; exact hβ)
  rwa [Value.substLifetimes_id, Option.map_id, id] at h'

/-- A derivation in `seal_if_dead_μ'(Γ, α^?, β^?)` is a derivation in `Γ`. -/
theorem _root_.BorrowCheck.LLBCA.ExtSubtype.ofSealIfDead
    {μ' : LLBCA.ExtMode} {D : DeclCtx} {Δ : TyVarCtx} {Γ : ExtLftCtx}
    {α β : Option Lifetime} {Α : LftSet} {m : SubtypeMode} {τ τ' : Value}
    (h : LLBCA.ExtSubtype μ D Δ (μ'.sealIfDead Γ α β) Α m τ τ') : LLBCA.ExtSubtype μ D Δ Γ Α m τ
        τ' := by
  rcases μ'.sealIfDead_eq_or Γ α β with he | he
  · rw [he] at h; exact h
  · rw [he] at h; exact h.unseal

/-- `LLBCA.ExtSubtype.ofSealIfDead` for extended forgettability. -/
theorem _root_.BorrowCheck.LLBCA.ExtForgettable.ofSealIfDead
    {μ' : LLBCA.ExtMode} {D : DeclCtx} {Δ : TyVarCtx}
    {Γ : ExtLftCtx} {α β γ : Option Lifetime} {Α : LftSet} {inside : Bool} {τ : Value}
    (hγ : Γ.NotForbidden γ) (h : LLBCA.ExtForgettable μ D Δ (μ'.sealIfDead Γ α β) γ Α inside τ) :
    LLBCA.ExtForgettable μ D Δ Γ γ Α inside τ := by
  rcases μ'.sealIfDead_eq_or Γ α β with he | he
  · rw [he] at h; exact h
  · rw [he] at h; exact h.unseal hγ

/-! ### Every derivation is permissive -/

mutual

/-- Every derivation of `LLBCA.ExtSubtype μ` is permissive. -/
theorem _root_.BorrowCheck.LLBCA.ExtSubtype.toPermissive
    {μ : LLBCA.ExtMode} {D : DeclCtx} {Δ : TyVarCtx} {Γ : ExtLftCtx} {Α : LftSet}
    {m : SubtypeMode} {τ τ' : Value}
    (h : LLBCA.ExtSubtype μ D Δ Γ Α m τ τ') :
    LLBCA.ExtSubtype .permissive D Δ Γ Α m τ τ' := by
  match h with
  | .refl h0 h1 h2 => exact .refl h0 h1 h2
  | .literalValue h0 h1 => exact .literalValue h0 h1
  | .transRule h0 h1 => exact .transRule h0.toPermissive h1.toPermissive
  | .mutBorrow h0 h1 h2 h3 h4 h5 =>
      exact .mutBorrow h0 h1 h2 h3 h4.toPermissive (LLBCA.ExtSubtype.ofSealIfDead h5.toPermissive)
  | .shrBorrow h0 h1 h2 h3 h4 => exact .shrBorrow h0 h1 h2 h3 h4.toPermissive
  | .mutLoan h0 h1 h2 h3 h4 => exact .mutLoan h0 h1 h2 h3 h4.toPermissive
  | .resBorrow h0 h1 h2 h3 h4 h5 h6 =>
      exact .resBorrow h0 h1 h2 h3 h4 h5.toPermissive h6.toPermissive
  | .resBorrowActivate h0 h1 h2 h3 h4 => exact .resBorrowActivate h0 h1 h2 h3 h4
  | .resBorrowRight h0 h1 h2 => exact .resBorrowRight h0 h1 h2
  | .resLoan h0 h1 h2 h3 h4 h5 h6 h7 =>
      exact .resLoan h0 h1 h2 h3 h4 h5.toPermissive (LLBCA.ExtSubtype.ofSealIfDead h6.toPermissive)
        h7.toPermissive
  | .resLoanActivate h0 h1 h2 h3 h4 h5 h6 h7 h8 =>
      exact .resLoanActivate h0 h1 h2 h3 h4 h5 h6 h7.toPermissive h8.toPermissive
  | .resLoanDeadRight h0 h1 h2 h3 h4 h5 h6 h7 h8 =>
      exact .resLoanDeadRight h0 h1 h2 h3 h4 h5 h6 h7 h8
  | .shrLoan h0 h1 h2 h3 h4 => exact .shrLoan h0 h1 h2 h3 h4.toPermissive
  | .shrLoanSubsumed h0 h1 h2 h3 h4 h5 h6 =>
      exact .shrLoanSubsumed h0 h1 h2 h3 h4 h5 h6.toPermissive
  | .box h0 h1 h2 => exact .box h0 h1 h2.toPermissive
  | .bot h0 h1 h2 h3 h4 => exact .bot h0 h1 h2.toPermissive h3 h4
  | .mutLoanDeadLeft h0 h1 h2 h3 h4 => exact .mutLoanDeadLeft h0 h1 h2 h3 h4.toPermissive
  | .shrLoanDeadLeft h0 h1 h2 h3 h4 => exact .shrLoanDeadLeft h0 h1 h2 h3 h4.toPermissive
  | .mutLoanRight h0 h1 h2 h3 h4 h5 =>
      exact .mutLoanRight h0 h1 h2 h3 h4.toPermissive h5.toPermissive
  | .mutLoanSame h0 h1 h2 h3 => exact .mutLoanSame h0 h1 h2 h3.toPermissive
  | .shrLoanRight h0 h1 h2 h3 => exact .shrLoanRight h0 h1 h2 h3.toPermissive
  | .tuple h0 h1 h2 h3 h4 h5 => exact .tuple h0 h1 h2 h3 h4 (fun x0 x1 => (h5 x0 x1).toPermissive)
  | .adt h0 h1 h2 h3 h4 h5 h6 h7 h8 =>
      exact .adt h0 h1 h2 h3 h4 h5 h6 h7 (fun x0 x1 => (h8 x0 x1).toPermissive)
  | .cons h0 h1 h2 h3 h4 h5 h6 h7 =>
      exact .cons h0 h1 h2 h3 h4 h5 h6 (fun x0 x1 => (h7 x0 x1).toPermissive)
  | .consAdt h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 h13 h14 h15 h16 =>
      exact .consAdt h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 h13 h14 h15 (fun x0 x1 x2 => (h16
        x0 x1 x2).toPermissive)
  | .adtStruct h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 h13 h14 h15 h16 =>
      exact .adtStruct h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 h13 h14 h15 (fun x0 x1 x2 =>
        (h16 x0 x1 x2).toPermissive)
  | .fnPtr h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 h13 h14 h15 h16 h17 =>
      exact .fnPtr h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 h13 h14 h15 (fun x0 x1 => (h16 x0
        x1).toPermissive) h17.toPermissive
  | .symbolicElim h0 h1 h2 => exact .symbolicElim h0 h1 h2
  | .symbolicSubtype h0 h1 h2 h3 => exact .symbolicSubtype h0 h1 h2 h3.toPermissive
  | .ifThenElse h0 h1 h2 h3 => exact .ifThenElse h0 h1 h2.toPermissive h3.toPermissive
  | .sharedShrLoanLeft h0 h1 h2 h3 => exact .sharedShrLoanLeft h0 h1 h2 h3.toPermissive
  | .sharedBot h0 h1 h2 h3 => exact .sharedBot h0 h1 h2 h3
  | .sharedMutLoanRight h0 h1 h2 h3 h4 => exact .sharedMutLoanRight h0 h1 h2 h3 h4.toPermissive
  | .sharedResLoan h0 h1 h2 h3 h4 h5 h6 h7 h8 =>
      exact .sharedResLoan h0 h1 h2 h3 h4 h5 h6 (LLBCA.ExtSubtype.ofSealIfDead h7.toPermissive)
        h8.toPermissive
  | .sharedResLoanActivate h0 h1 h2 h3 h4 h5 h6 => exact .sharedResLoanActivate h0 h1 h2 h3 h4 h5 h6

/-- Every derivation of `LLBCA.ExtSubtypeV μ` is permissive. -/
theorem _root_.BorrowCheck.LLBCA.ExtSubtypeV.toPermissive
    {μ : LLBCA.ExtMode} {D : DeclCtx} {Δ : TyVarCtx} {Γ : ExtLftCtx} {m : SubtypeMode}
    {p : Variance} {τ τ' : Value}
    (h : LLBCA.ExtSubtypeV μ D Δ Γ m p τ τ') :
    LLBCA.ExtSubtypeV .permissive D Δ Γ m p τ τ' := by
  match h with
  | .covariant h0 => exact .covariant h0.toPermissive
  | .contravariant h0 => exact .contravariant h0.toPermissive
  | .invariant h0 h1 => exact .invariant h0.toPermissive h1.toPermissive

/-- Every derivation of `LLBCA.ExtForgettable μ` is permissive. -/
theorem _root_.BorrowCheck.LLBCA.ExtForgettable.toPermissive
    {μ : LLBCA.ExtMode} {D : DeclCtx} {Δ : TyVarCtx} {Γ : ExtLftCtx} {α : Option Lifetime}
    {Α : LftSet} {inside : Bool} {τ : Value}
    (h : LLBCA.ExtForgettable μ D Δ Γ α Α inside τ) :
    LLBCA.ExtForgettable .permissive D Δ Γ α Α inside τ := by
  match h with
  | .subtype h0 h1 h2 => exact .subtype h0 h1.toPermissive h2.toPermissive
  | .var h0 h1 => exact .var h0 h1
  | .box h0 h1 => exact .box h0 h1.toPermissive
  | .lit h0 => exact .lit h0
  | .shrBorrow h0 h1 => exact .shrBorrow h0 h1
  | .bot h0 => exact .bot h0
  | .fnPtr h0 h1 => exact .fnPtr h0 h1
  | .tuple h0 h1 h2 h3 => exact .tuple h0 h1 h2 (fun x0 x1 => (h3 x0 x1).toPermissive)
  | .mutLoan h0 h1 h2 h3 => exact .mutLoan h0 h1 h2.toPermissive h3
  | .shrLoan h0 h1 h2 h3 => exact .shrLoan h0 h1 h2.toPermissive h3
  | .mutBorrow h0 h1 h2 h3 h4 =>
      exact .mutBorrow h0 h1 h2 (LLBCA.ExtSubtype.ofSealIfDead h3.toPermissive)
        (LLBCA.ExtForgettable.ofSealIfDead h1 h4.toPermissive)
  | .resBorrow h0 h1 => exact .resBorrow h0 h1.toPermissive
  | .resLoan h0 h1 h2 => exact .resLoan h0 h1.toPermissive h2.toPermissive
  | .adt h0 h1 h2 h3 h4 h5 h6 h7 =>
      exact .adt h0 h1 h2 h3 h4 h5 h6 (fun x0 x1 x2 => (h7 x0 x1 x2).toPermissive)
  | .cons h0 h1 h2 h3 h4 h5 h6 h7 =>
      exact .cons h0 h1 h2 h3 h4 h5 h6 (fun x0 x1 => (h7 x0 x1).toPermissive)
  | .consExists h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 =>
      exact .consExists h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 (fun x0 x1 => (h11 x0 x1).toPermissive)
  | .struct h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 =>
      exact .struct h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 (fun x0 x1 x2 => (h11 x0 x1
        x2).toPermissive)
  | .symbolic h0 => exact .symbolic h0
  | .ifThenElse h0 h1 h2 => exact .ifThenElse h0 h1.toPermissive h2.toPermissive

end


/-- The strict mode, BC's extended subtyping, is included in the permissive mode. -/
theorem ExtSubtype.toPermissive {D : DeclCtx} {Δ : TyVarCtx} {Γ : ExtLftCtx} {Α : LftSet}
    {m : SubtypeMode} {τ τ' : Value} (h : ExtSubtype D Δ Γ Α m τ τ') :
    LLBCA.ExtSubtype .permissive D Δ Γ Α m τ τ' :=
  h.toStrict.toPermissive

/-- The strict mode of extended forgettability is included in the permissive mode. -/
theorem ExtForgettable.toPermissive {D : DeclCtx} {Δ : TyVarCtx} {Γ : ExtLftCtx}
    {α : Option Lifetime} {Α : LftSet} {inside : Bool} {τ : Value}
    (h : ExtForgettable D Δ Γ α Α inside τ) : LLBCA.ExtForgettable .permissive D Δ Γ α Α inside τ :=
  h.toStrict.toPermissive

end BorrowCheck.BC

end
