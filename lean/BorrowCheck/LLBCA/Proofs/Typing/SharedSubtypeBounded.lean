/-
  BorrowCheck.LLBCA.Proofs.Typing.SharedSubtypeBounded — a bounded copy of the LLBCα shared
  subtyping judgement (Lean-only proof device).

  `SharedSubtypeVTB U` is `SharedSubtypeVT` in which every SharedSubtype-Lower node, from
  `shared-exists(ρ)` to a shorter mode, requires `Γ ⊢ ρ ≤ u` for every bound `u ∈ U`, and in which
  crossing a mutable borrow (SharedSubtype-MutableBorrow-Exists) or a reserved loan
  (SharedSubtype-ReservedLoan-Exists) of initial lifetime `α₀` adds `α₀` to the bounds. The
  content lifetime `μ` of a SharedSubtype-ReservedLoan-Exists node, and the longer mode
  `shared-exists(μ)` of a pinned step (`PinB`), are bounded by `U` as well. For the
  view of the content of a shared loan, `U` holds the lifetime of a shared loan above it and the
  initial lifetimes of the mutable borrows and reserved loans crossed in between: the hidden
  constraints a Lower node relies on are then admissible as in `hidden_constraints_valid`, so the
  saturation of the hidden constraints provides them (`Value.SatBelowBound.toSatBelowModes`).
  Every bounded view is a view (`SharedSubtypeVTB.toVT`), and every strict view is bounded
  (`SharedSubtypeVT.toVTB_strict`). Proof-only.
-/
module

public import BorrowCheck.LLBCA.Proofs.Typing.SharedSubtypeMono
public import BorrowCheck.LLBCA.Proofs.Typing.SatBelowMode
public import BorrowCheck.LLBCA.Proofs.Typing.SharedSubtypeBoundedDef
public import BorrowCheck.LLBCA.Proofs.Typing.PinAlias

@[expose] public section

namespace BorrowCheck.LLBCA

open BorrowCheck.BC (LftDead LftGe LftLe)

/-- A bounded pinned relation is a pinned relation. -/
theorem PinB.toPin {U : List (Option Lifetime)} {D : BC.DeclCtx} {Δ : TyVarCtx}
    {Γ : BC.ExtLftCtx} {Α : BC.LftSet} {m : BC.ExtSubtypeMode} {a b : BC.Value}
    (h : PinB U D Δ Γ Α m a b) : Pin D Δ Γ Α m a b :=
  Pin.iff.2 (Pin.AliasRel.mapMode h fun _ m' _ _ hm hX => ⟨m', by
    rcases hm with hm | ⟨ρ, μ, h1, h2, h3, -⟩
    case inl => exact Or.inl hm
    case inr => exact Or.inr ⟨ρ, μ, h1, h2, h3⟩, hX⟩)

/-- Weakening the bounds of a bounded pinned relation. -/
theorem PinB.weaken {U₁ U₂ : List (Option Lifetime)} {D : BC.DeclCtx} {Δ : TyVarCtx}
    {Γ : BC.ExtLftCtx} {Α : BC.LftSet} {m : BC.ExtSubtypeMode} {a b : BC.Value}
    (hU : U₂ ⊆ U₁) (h : PinB U₁ D Δ Γ Α m a b) : PinB U₂ D Δ Γ Α m a b :=
  Pin.AliasRel.mapMode h fun _ m' _ _ hm hX => ⟨m', by
    rcases hm with hm | ⟨ρ, μ, h1, h2, h3, h4⟩
    case inl => exact Or.inl hm
    case inr => exact Or.inr ⟨ρ, μ, h1, h2, h3, fun u hu => h4 u (hU hu)⟩, hX⟩

/-- Outside `shared-exists`, a pinned relation is bounded by any bounds. -/
theorem Pin.toPinB_of_ne {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : BC.ExtLftCtx} {Α : BC.LftSet}
    {m : BC.ExtSubtypeMode} {a b : BC.Value} (hne : ∀ ρ, m ≠ .sharedExists ρ)
    (h : Pin D Δ Γ Α m a b) (U : List (Option Lifetime)) : PinB U D Δ Γ Α m a b :=
  Pin.AliasRel.mapMode (Pin.iff.1 h) fun _ m' _ _ hm hX =>
    ⟨m', Or.inl (Pin.StepMode.eq_of_ne hne hm), hX⟩

/-- A bounded pinned relation of one step in the mode of the relation, binding nothing. -/
theorem PinB.of_ext {U : List (Option Lifetime)} {D : BC.DeclCtx} {Δ : TyVarCtx}
    {Γ : BC.ExtLftCtx} {Α : BC.LftSet} {m : BC.ExtSubtypeMode} {a b : BC.Value}
    (h : BC.ExtSubtype D Δ.toBC Γ Α m a b) : PinB U D Δ Γ Α m a b :=
  Pin.AliasRel.single (X := ∅) (Or.inl rfl) ((Chain.empty_ctx Γ).symm ▸ h)

/-- The bounded mode condition is stable under the renamings fixing the live lifetimes. -/
theorem PinB.StepMode.stable (U : List (Option Lifetime)) (Γ₀ : BC.LftCtx)
    (m : BC.ExtSubtypeMode) : Pin.ModeStable Γ₀ (PinB.StepMode U (.ext Γ₀) m) := by
  intro ρ hρ m' hm
  have hdead : ∀ o : Option Lifetime, o.map ρ ≠ o → LftDead Γ₀ o := by
    intro o ho
    rcases o with _ | x
    · exact absurd rfl ho
    · exact .mem fun hl => ho (by simp only [Option.map_some, hρ x hl])
  have hdead' : ∀ o : Option Lifetime, o.map ρ ≠ o → LftDead Γ₀ (o.map ρ) := by
    intro o ho
    rcases o with _ | x
    · exact absurd rfl ho
    · refine .mem fun hl => ho ?_
      have h1 := hρ _ hl
      simp only [Option.map_some, Option.some.injEq]
      exact ρ.injective h1
  rcases hm with rfl | ⟨r, μ, rfl, rfl, hrμ, hμU⟩
  · cases m' with
    | regular => exact Or.inl rfl
    | fnptr => exact Or.inl rfl
    | sharedStrict => exact Or.inl rfl
    | sharedExists r =>
      by_cases hr : r.map ρ = r
      · left
        simp only [BC.ExtSubtypeMode.substLifetimes, hr]
      · exact Or.inr ⟨r, r.map ρ, rfl, rfl, .deadLe (hdead r hr),
          fun _ _ => .deadLe (hdead' r hr)⟩
  · by_cases hμ : μ.map ρ = μ
    · exact Or.inr ⟨r, μ, rfl, by simp only [BC.ExtSubtypeMode.substLifetimes, hμ], hrμ, hμU⟩
    · exact Or.inr ⟨r, μ.map ρ, rfl, rfl,
        .deadLe (Pin.dead_of_le_dead hrμ (hdead μ hμ)), fun _ _ => .deadLe (hdead' μ hμ)⟩

/-- Appending a step binding nothing to a bounded pinned relation (`Pin.AliasRel.snoc`). -/
theorem PinB.snoc (hD : D.WellFormed) {U : List (Option Lifetime)} {Δ : TyVarCtx}
    {Γ₀ : BC.LftCtx} {m : BC.ExtSubtypeMode} {a b c : BC.Value}
    (hwb : BC.Value.WellFormed D Δ.toBC b)
    (h : PinB U D Δ (.ext Γ₀) ∅ m a b) (h' : BC.ExtSubtype D Δ.toBC (.ext Γ₀) ∅ m b c) :
    PinB U D Δ (.ext Γ₀) ∅ m a c :=
  Pin.AliasRel.snoc hD (PinB.StepMode.stable U Γ₀ m) (Or.inl rfl) hwb h h'

/-- A bounded pinned relation in `shared-exists(ρ)` with `ρ` bounded by `U` is one in every
    shorter mode `shared-exists(ρ')`: its steps become longer steps. -/
theorem PinB.lower {U : List (Option Lifetime)} {D : BC.DeclCtx} {Δ : TyVarCtx}
    {Γ : BC.ExtLftCtx} {Α : BC.LftSet} {ρ ρ' : Option Lifetime} {a b : BC.Value}
    (hle : LftLe Γ.ctx ρ' ρ) (hU : ∀ u ∈ U, LftLe Γ.ctx ρ u)
    (h : PinB U D Δ Γ Α (.sharedExists ρ) a b) : PinB U D Δ Γ Α (.sharedExists ρ') a b :=
  Pin.AliasRel.mapMode h fun _ m' _ _ hm hX => ⟨m', by
    rcases hm with hm | ⟨ρ₀, μ, h1, h2, h3, h4⟩
    case inl => exact Or.inr ⟨ρ', ρ, rfl, hm, hle, hU⟩
    case inr =>
      cases h1
      exact Or.inr ⟨ρ', μ, rfl, h2, BC.LftLe.trans hle h3, h4⟩, hX⟩

/-- A bounded pinned relation in `shared-strict` is one in every shared mode. -/
theorem PinB.strict_to_shared {U : List (Option Lifetime)} {D : BC.DeclCtx} {Δ : TyVarCtx}
    {Γ : BC.ExtLftCtx} {Α : BC.LftSet} {m : BC.ExtSubtypeMode} {a b : BC.Value}
    (hm : m.IsShared) (h : PinB U D Δ Γ Α .sharedStrict a b) : PinB U D Δ Γ Α m a b :=
  Pin.AliasRel.mapMode h fun _ m' _ _ hm' hX => by
    rcases hm' with rfl | ⟨_, _, h, _⟩
    case inl => exact ⟨m, Or.inl rfl, BC.ExtSubtype.strict_to_shared hm hX⟩
    case inr => cases h

/-- A bounded view is a view. -/
theorem SharedSubtypeVTB.toVT {U : List (Option Lifetime)} {D : BC.DeclCtx} {Δ : TyVarCtx}
    {Γ : LftCtx} {m : BC.ExtSubtypeMode} {v : Value} {τ : BC.Value}
    (h : SharedSubtypeVTB D Δ U Γ m v τ) : SharedSubtypeVT D Δ Γ m v τ := by
  induction h with
  | lit h0 h1 h2 =>
      exact .lit h0 h1 h2
  | var h0 h1 h2 =>
      exact .var h0 h1 h2
  | mutBorrow h0 h1 h2 h3 h4 ih4 =>
      exact .mutBorrow h0 h1 h2 h3 ih4
  | mutBorrowExists h0 h1 h2 h3 h4 h5 h6 h7 ih6 =>
      exact .mutBorrowExists h0 h1 h2 h3 h4 h5 ih6 h7
  | cyclicMutBorrow h0 h1 h2 h3 h4 =>
      exact .cyclicMutBorrow h0 h1 h2 h3 h4
  | cyclicMutBorrowExists h0 h1 h2 h3 h4 h5 =>
      exact .cyclicMutBorrowExists h0 h1 h2 h3 h4 h5.toPin
  | deadMutBorrow h0 h1 h2 h3 h4 =>
      exact .deadMutBorrow h0 h1 h2 h3 h4
  | deadMutBorrowExists h0 h1 h2 h3 h4 h5 =>
      exact .deadMutBorrowExists h0 h1 h2 h3 h4 h5.toPin
  | shrBorrow h0 h1 h2 h3 =>
      exact .shrBorrow h0 h1 h2 h3
  | deadShrBorrow h0 h1 h2 h3 =>
      exact .deadShrBorrow h0 h1 h2 h3
  | mutLoan h0 h1 h2 h3 =>
      exact .mutLoan h0 h1 h2 h3
  | mutLoanExists h0 h1 h2 h3 h4 =>
      exact .mutLoanExists h0 h1 h2 h3 h4
  | virtualMutLoan h0 h1 h2 h3 =>
      exact .virtualMutLoan h0 h1 h2 h3
  | virtualMutLoanExists h0 h1 h2 h3 h4 =>
      exact .virtualMutLoanExists h0 h1 h2 h3 h4
  | cyclicMutLoan h0 h1 h2 =>
      exact .cyclicMutLoan h0 h1 h2
  | fakeMutLoan h0 h1 h2 h3 ih3 =>
      exact .fakeMutLoan h0 h1 h2 ih3
  | fakeMutLoanExists h0 h1 h2 h3 h4 ih4 =>
      exact .fakeMutLoanExists h0 h1 h2 h3 ih4
  | virtualMutLoanSkip h0 h1 ih1 =>
      exact .virtualMutLoanSkip h0 ih1
  | fakeMutLoanSkip h0 h1 ih1 =>
      exact .fakeMutLoanSkip h0 ih1
  | shrLoan h0 h1 h2 ih2 =>
      exact .shrLoan h0 h1 ih2
  | resBorrow h0 h1 h2 h3 h4 h5 =>
      exact .resBorrow h0 h1 h2 h3 h4 h5
  | resBorrowExists h0 h1 h2 h3 h4 h5 h6 =>
      exact .resBorrowExists h0 h1 h2 h3 h4 h5 h6
  | cyclicResBorrow h0 h1 h2 h3 h4 h5 =>
      exact .cyclicResBorrow h0 h1 h2 h3 h4 h5
  | cyclicResBorrowExists h0 h1 h2 h3 h4 h5 h6 =>
      exact .cyclicResBorrowExists h0 h1 h2 h3 h4 h5 h6.toPin
  | activatedResBorrow h0 h1 h2 ih2 =>
      exact .activatedResBorrow h0 h1 ih2
  | activatedResBorrowSkip h0 h1 ih1 =>
      exact .activatedResBorrowSkip h0 ih1
  | resBorrowRight h0 h1 ih1 =>
      exact .resBorrowRight h0 ih1
  | resLoan h0 h1 h2 h3 h4 h5 h6 ih4 =>
      exact .resLoan h0 h1 h2 h3 ih4 h5 h6
  | resLoanExists h0 h1 h2 _ h3 h4 h5 h6 h7 h8 ih6 =>
      exact .resLoanExists h0 h1 h2 h3 h4 h5 ih6 h7 h8
  | cyclicResLoan h0 h1 h2 h3 =>
      exact .cyclicResLoan h0 h1 h2 h3
  | cyclicResLoanExists h0 h1 h2 h3 h4 =>
      exact .cyclicResLoanExists h0 h1 h2 h3 h4
  | activatedResLoan h0 h1 h2 h3 h4 h5 ih5 =>
      exact .activatedResLoan h0 h1 h2 h3 h4 ih5
  | activatedResLoanSkip h0 h1 ih1 =>
      exact .activatedResLoanSkip h0 ih1
  | ghost h0 h1 ih1 =>
      exact .ghost h0 ih1
  | resLoanDeadRight h0 h1 h2 h3 h4 ih4 =>
      exact .resLoanDeadRight h0 h1 h2 h3 ih4
  | box h0 h1 h2 ih2 =>
      exact .box h0 h1 ih2
  | tuple h0 h1 h2 h3 ih3 =>
      exact .tuple h0 h1 h2 ih3
  | fnPtr h0 h1 h2 =>
      exact .fnPtr h0 h1 h2
  | botBot h0 h1 h2 =>
      exact .botBot h0 h1 h2
  | botEnter h0 h1 ih1 =>
      exact .botEnter h0 ih1
  | bot h0 h1 =>
      exact .bot h0 h1
  | shrLoanLeft h0 h1 ih1 =>
      exact .shrLoanLeft h0 ih1
  | mutLoanRight h0 h1 ih1 =>
      exact .mutLoanRight h0 ih1
  | shrLoanRight h0 h1 ih1 =>
      exact .shrLoanRight h0 ih1
  | mutLoanRightExists h0 h1 h2 h3 ih2 =>
      exact .mutLoanRightExists h0 h1 ih2 h3
  | resBorrowRightExists h0 h1 h2 h3 ih2 =>
      exact .resBorrowRightExists h0 h1 ih2 h3
  | lower h0 h1 _ h2 ih2 =>
      exact .lower h0 h1 ih2
  | adt h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 ih11 =>
      exact .adt h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 ih11
  | adtView h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 ih10 =>
      exact .adtView h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 ih10
  | cons h0 h1 h2 h3 h4 h5 ih5 =>
      exact .cons h0 h1 h2 h3 h4 ih5
  | symbolicElim h0 h1 h2 ih2 =>
      exact .symbolicElim h0 h1 ih2
  | symbolicSubtype h0 h1 h2 ih2 =>
      exact .symbolicSubtype h0 h1 ih2
  | ifThenElseTrue h0 h1 h2 h3 ih2 =>
      exact .ifThenElseTrue h0 h1 ih2 h3.toPin
  | ifThenElseFalse h0 h1 h2 h3 ih3 =>
      exact .ifThenElseFalse h0 h1 h2.toPin ih3

/-- A strict view is bounded by any bounds (no SharedSubtype-Lower node occurs in
    `shared-strict`). -/
theorem SharedSubtypeVT.toVTB_strict {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx}
    {m : BC.ExtSubtypeMode} {v : Value} {τ : BC.Value} (h : SharedSubtypeVT D Δ Γ m v τ) :
    m = .sharedStrict → ∀ U, SharedSubtypeVTB D Δ U Γ m v τ := by
  induction h with
  | lit h0 h1 h2 =>
      intro hm U
      exact .lit h0 h1 h2
  | var h0 h1 h2 =>
      intro hm U
      exact .var h0 h1 h2
  | mutBorrow h0 h1 h2 h3 h4 ih4 =>
      intro hm U
      exact .mutBorrow h0 h1 h2 h3 (ih4 (by subst hm; rfl) U)
  | mutBorrowExists h0 h1 h2 h3 h4 h5 h6 h7 ih6 =>
      intro hm _
      cases h2.symm.trans hm
  | cyclicMutBorrow h0 h1 h2 h3 h4 =>
      intro hm U
      exact .cyclicMutBorrow h0 h1 h2 h3 h4
  | cyclicMutBorrowExists h0 h1 h2 h3 h4 h5 =>
      intro hm _
      cases h2.symm.trans hm
  | deadMutBorrow h0 h1 h2 h3 h4 =>
      intro hm U
      exact .deadMutBorrow h0 h1 h2 h3 h4
  | deadMutBorrowExists h0 h1 h2 h3 h4 h5 =>
      intro hm _
      cases h2.symm.trans hm
  | shrBorrow h0 h1 h2 h3 =>
      intro hm U
      exact .shrBorrow h0 h1 h2 h3
  | deadShrBorrow h0 h1 h2 h3 =>
      intro hm U
      exact .deadShrBorrow h0 h1 h2 h3
  | mutLoan h0 h1 h2 h3 =>
      intro hm U
      exact .mutLoan h0 h1 h2 h3
  | mutLoanExists h0 h1 h2 h3 h4 =>
      intro hm _
      cases h1.symm.trans hm
  | virtualMutLoan h0 h1 h2 h3 =>
      intro hm U
      exact .virtualMutLoan h0 h1 h2 h3
  | virtualMutLoanExists h0 h1 h2 h3 h4 =>
      intro hm _
      cases h1.symm.trans hm
  | cyclicMutLoan h0 h1 h2 =>
      intro hm U
      exact .cyclicMutLoan h0 h1 h2
  | fakeMutLoan h0 h1 h2 h3 ih3 =>
      intro hm U
      exact .fakeMutLoan h0 h1 h2 (ih3 (by subst hm; rfl) U)
  | fakeMutLoanExists h0 h1 h2 h3 h4 ih4 =>
      intro hm _
      cases h2.symm.trans hm
  | virtualMutLoanSkip h0 h1 ih1 =>
      intro hm U
      exact .virtualMutLoanSkip h0 (ih1 (by subst hm; rfl) U)
  | fakeMutLoanSkip h0 h1 ih1 =>
      intro hm U
      exact .fakeMutLoanSkip h0 (ih1 (by subst hm; rfl) U)
  | shrLoan h0 h1 h2 ih2 =>
      intro hm U
      exact .shrLoan h0 h1 (ih2 (by subst hm; rfl) U)
  | resBorrow h0 h1 h2 h3 h4 h5 =>
      intro hm U
      exact .resBorrow h0 h1 h2 h3 h4 h5
  | resBorrowExists h0 h1 h2 h3 h4 h5 h6 =>
      intro hm _
      cases h1.symm.trans hm
  | cyclicResBorrow h0 h1 h2 h3 h4 h5 =>
      intro hm U
      exact .cyclicResBorrow h0 h1 h2 h3 h4 h5
  | cyclicResBorrowExists h0 h1 h2 h3 h4 h5 h6 =>
      intro hm _
      cases h2.symm.trans hm
  | activatedResBorrow h0 h1 h2 ih2 =>
      intro hm U
      exact .activatedResBorrow h0 h1 (ih2 (by subst hm; rfl) U)
  | activatedResBorrowSkip h0 h1 ih1 =>
      intro hm U
      exact .activatedResBorrowSkip h0 (ih1 (by subst hm; rfl) U)
  | resBorrowRight h0 h1 ih1 =>
      intro hm U
      exact .resBorrowRight h0 (ih1 (by subst hm; rfl) U)
  | resLoan h0 h1 h2 h3 h4 h5 h6 ih4 =>
      intro hm U
      exact .resLoan h0 h1 h2 h3 (ih4 (by subst hm; rfl) U) h5 h6
  | resLoanExists h0 h1 h2 h3 h4 h5 h6 h7 h8 ih6 =>
      intro hm _
      cases h1.symm.trans hm
  | cyclicResLoan h0 h1 h2 h3 =>
      intro hm U
      exact .cyclicResLoan h0 h1 h2 h3
  | cyclicResLoanExists h0 h1 h2 h3 h4 =>
      intro hm _
      cases h1.symm.trans hm
  | activatedResLoan h0 h1 h2 h3 h4 h5 ih5 =>
      intro hm U
      exact .activatedResLoan h0 h1 h2 h3 h4 (ih5 (by subst hm; rfl) U)
  | activatedResLoanSkip h0 h1 ih1 =>
      intro hm U
      exact .activatedResLoanSkip h0 (ih1 (by subst hm; rfl) U)
  | ghost h0 h1 ih1 =>
      intro hm U
      exact .ghost h0 (ih1 (by subst hm; rfl) U)
  | resLoanDeadRight h0 h1 h2 h3 h4 ih4 =>
      intro hm U
      exact .resLoanDeadRight h0 h1 h2 h3 (ih4 (by subst hm; rfl) U)
  | box h0 h1 h2 ih2 =>
      intro hm U
      exact .box h0 h1 (ih2 (by subst hm; rfl) U)
  | tuple h0 h1 h2 h3 ih3 =>
      intro hm U
      exact .tuple h0 h1 h2 (fun x0 x1 => ih3 x0 x1 (by subst hm; rfl) U)
  | fnPtr h0 h1 h2 =>
      intro hm U
      exact .fnPtr h0 h1 h2
  | botBot h0 h1 h2 =>
      intro hm U
      exact .botBot h0 h1 h2
  | botEnter h0 h1 ih1 =>
      intro hm U
      exact .botEnter h0 (ih1 (by subst hm; rfl) U)
  | bot h0 h1 =>
      intro hm U
      exact .bot h0 h1
  | shrLoanLeft h0 h1 ih1 =>
      intro hm U
      exact .shrLoanLeft h0 (ih1 (by subst hm; rfl) U)
  | mutLoanRight h0 h1 ih1 =>
      intro hm U
      exact .mutLoanRight h0 (ih1 (by subst hm; rfl) U)
  | shrLoanRight h0 h1 ih1 =>
      intro hm U
      exact .shrLoanRight h0 (ih1 (by subst hm; rfl) U)
  | mutLoanRightExists h0 h1 h2 h3 ih2 =>
      intro hm _
      cases h1.symm.trans hm
  | resBorrowRightExists h0 h1 h2 h3 ih2 =>
      intro hm _
      cases h1.symm.trans hm
  | lower h0 h1 h2 ih2 =>
      intro hm _
      cases h0.symm.trans hm
  | adt h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 ih11 =>
      intro hm U
      exact .adt h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 (fun x0 x1 x2 => ih11 x0 x1 x2 (by subst hm; rfl) U)
  | adtView h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 ih10 =>
      intro hm _
      cases h2.symm.trans hm
  | cons h0 h1 h2 h3 h4 h5 ih5 =>
      intro hm U
      exact .cons h0 h1 h2 h3 h4 (fun x0 x1 => ih5 x0 x1 (by subst hm; rfl) U)
  | symbolicElim h0 h1 h2 ih2 =>
      intro hm U
      exact .symbolicElim h0 h1 (ih2 (by subst hm; rfl) U)
  | symbolicSubtype h0 h1 h2 ih2 =>
      intro hm U
      exact .symbolicSubtype h0 h1 (ih2 (by subst hm; rfl) U)
  | ifThenElseTrue h0 h1 h2 h3 ih2 =>
      intro hm U
      exact .ifThenElseTrue h0 h1 (ih2 (by subst hm; rfl) U)
        (h3.toPinB_of_ne (fun _ h => by subst hm; cases h) U)
  | ifThenElseFalse h0 h1 h2 h3 ih3 =>
      intro hm U
      exact .ifThenElseFalse h0 h1 (h2.toPinB_of_ne (fun _ h => by subst hm; cases h) U)
        (ih3 (by subst hm; rfl) U)

/-- Fewer bounds: a view bounded by `U₁` is bounded by every `U₂ ⊆ U₁`. -/
theorem SharedSubtypeVTB.weaken {U₁ : List (Option Lifetime)} {D : BC.DeclCtx} {Δ : TyVarCtx}
    {Γ : LftCtx} {m : BC.ExtSubtypeMode} {v : Value} {τ : BC.Value}
    (h : SharedSubtypeVTB D Δ U₁ Γ m v τ) :
    ∀ U₂ : List (Option Lifetime), U₂ ⊆ U₁ → SharedSubtypeVTB D Δ U₂ Γ m v τ := by
  induction h with
  | lit h0 h1 h2 =>
      intro U₂ hU
      exact .lit h0 h1 h2
  | var h0 h1 h2 =>
      intro U₂ hU
      exact .var h0 h1 h2
  | mutBorrow h0 h1 h2 h3 h4 ih4 =>
      intro U₂ hU
      exact .mutBorrow h0 h1 h2 h3 (ih4 U₂ hU)
  | mutBorrowExists h0 h1 h2 h3 h4 h5 h6 h7 ih6 =>
      intro U₂ hU
      exact .mutBorrowExists h0 h1 h2 h3 h4 h5 (ih6 (_ :: U₂) (List.cons_subset_cons _ hU)) h7
  | cyclicMutBorrow h0 h1 h2 h3 h4 =>
      intro U₂ hU
      exact .cyclicMutBorrow h0 h1 h2 h3 h4
  | cyclicMutBorrowExists h0 h1 h2 h3 h4 h5 =>
      intro U₂ hU
      exact .cyclicMutBorrowExists h0 h1 h2 h3 h4 (h5.weaken hU)
  | deadMutBorrow h0 h1 h2 h3 h4 =>
      intro U₂ hU
      exact .deadMutBorrow h0 h1 h2 h3 h4
  | deadMutBorrowExists h0 h1 h2 h3 h4 h5 =>
      intro U₂ hU
      exact .deadMutBorrowExists h0 h1 h2 h3 h4 (h5.weaken hU)
  | shrBorrow h0 h1 h2 h3 =>
      intro U₂ hU
      exact .shrBorrow h0 h1 h2 h3
  | deadShrBorrow h0 h1 h2 h3 =>
      intro U₂ hU
      exact .deadShrBorrow h0 h1 h2 h3
  | mutLoan h0 h1 h2 h3 =>
      intro U₂ hU
      exact .mutLoan h0 h1 h2 h3
  | mutLoanExists h0 h1 h2 h3 h4 =>
      intro U₂ hU
      exact .mutLoanExists h0 h1 h2 h3 h4
  | virtualMutLoan h0 h1 h2 h3 =>
      intro U₂ hU
      exact .virtualMutLoan h0 h1 h2 h3
  | virtualMutLoanExists h0 h1 h2 h3 h4 =>
      intro U₂ hU
      exact .virtualMutLoanExists h0 h1 h2 h3 h4
  | cyclicMutLoan h0 h1 h2 =>
      intro U₂ hU
      exact .cyclicMutLoan h0 h1 h2
  | fakeMutLoan h0 h1 h2 h3 ih3 =>
      intro U₂ hU
      exact .fakeMutLoan h0 h1 h2 (ih3 U₂ hU)
  | fakeMutLoanExists h0 h1 h2 h3 h4 ih4 =>
      intro U₂ hU
      exact .fakeMutLoanExists h0 h1 h2 h3 (ih4 U₂ hU)
  | virtualMutLoanSkip h0 h1 ih1 =>
      intro U₂ hU
      exact .virtualMutLoanSkip h0 (ih1 U₂ hU)
  | fakeMutLoanSkip h0 h1 ih1 =>
      intro U₂ hU
      exact .fakeMutLoanSkip h0 (ih1 U₂ hU)
  | shrLoan h0 h1 h2 ih2 =>
      intro U₂ hU
      exact .shrLoan h0 h1 (ih2 U₂ hU)
  | resBorrow h0 h1 h2 h3 h4 h5 =>
      intro U₂ hU
      exact .resBorrow h0 h1 h2 h3 h4 h5
  | resBorrowExists h0 h1 h2 h3 h4 h5 h6 =>
      intro U₂ hU
      exact .resBorrowExists h0 h1 h2 h3 h4 h5 h6
  | cyclicResBorrow h0 h1 h2 h3 h4 h5 =>
      intro U₂ hU
      exact .cyclicResBorrow h0 h1 h2 h3 h4 h5
  | cyclicResBorrowExists h0 h1 h2 h3 h4 h5 h6 =>
      intro U₂ hU
      exact .cyclicResBorrowExists h0 h1 h2 h3 h4 h5 (h6.weaken hU)
  | activatedResBorrow h0 h1 h2 ih2 =>
      intro U₂ hU
      exact .activatedResBorrow h0 h1 (ih2 U₂ hU)
  | activatedResBorrowSkip h0 h1 ih1 =>
      intro U₂ hU
      exact .activatedResBorrowSkip h0 (ih1 U₂ hU)
  | resBorrowRight h0 h1 ih1 =>
      intro U₂ hU
      exact .resBorrowRight h0 (ih1 U₂ hU)
  | resLoan h0 h1 h2 h3 h4 h5 h6 ih4 =>
      intro U₂ hU
      exact .resLoan h0 h1 h2 h3 (ih4 U₂ hU) h5 h6
  | resLoanExists h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 ih7 =>
      intro U₂ hU
      exact .resLoanExists h0 h1 h2 (fun u hu => h3 u (hU hu)) h4 h5 h6
        (ih7 (_ :: U₂) (List.cons_subset_cons _ hU)) h8 h9
  | cyclicResLoan h0 h1 h2 h3 =>
      intro U₂ hU
      exact .cyclicResLoan h0 h1 h2 h3
  | cyclicResLoanExists h0 h1 h2 h3 h4 =>
      intro U₂ hU
      exact .cyclicResLoanExists h0 h1 h2 h3 h4
  | activatedResLoan h0 h1 h2 h3 h4 h5 ih5 =>
      intro U₂ hU
      exact .activatedResLoan h0 h1 h2 h3 h4 (ih5 U₂ hU)
  | activatedResLoanSkip h0 h1 ih1 =>
      intro U₂ hU
      exact .activatedResLoanSkip h0 (ih1 U₂ hU)
  | ghost h0 h1 ih1 =>
      intro U₂ hU
      exact .ghost h0 (ih1 U₂ hU)
  | resLoanDeadRight h0 h1 h2 h3 h4 ih4 =>
      intro U₂ hU
      exact .resLoanDeadRight h0 h1 h2 h3 (ih4 U₂ hU)
  | box h0 h1 h2 ih2 =>
      intro U₂ hU
      exact .box h0 h1 (ih2 U₂ hU)
  | tuple h0 h1 h2 h3 ih3 =>
      intro U₂ hU
      exact .tuple h0 h1 h2 (fun x0 x1 => ih3 x0 x1 U₂ hU)
  | fnPtr h0 h1 h2 =>
      intro U₂ hU
      exact .fnPtr h0 h1 h2
  | botBot h0 h1 h2 =>
      intro U₂ hU
      exact .botBot h0 h1 h2
  | botEnter h0 h1 ih1 =>
      intro U₂ hU
      exact .botEnter h0 (ih1 U₂ hU)
  | bot h0 h1 =>
      intro U₂ hU
      exact .bot h0 h1
  | shrLoanLeft h0 h1 ih1 =>
      intro U₂ hU
      exact .shrLoanLeft h0 (ih1 U₂ hU)
  | mutLoanRight h0 h1 ih1 =>
      intro U₂ hU
      exact .mutLoanRight h0 (ih1 U₂ hU)
  | shrLoanRight h0 h1 ih1 =>
      intro U₂ hU
      exact .shrLoanRight h0 (ih1 U₂ hU)
  | mutLoanRightExists h0 h1 h2 h3 ih2 =>
      intro U₂ hU
      exact .mutLoanRightExists h0 h1 (ih2 U₂ hU) h3
  | resBorrowRightExists h0 h1 h2 h3 ih2 =>
      intro U₂ hU
      exact .resBorrowRightExists h0 h1 (ih2 U₂ hU) h3
  | lower h0 h1 h2 h3 ih3 =>
      intro U₂ hU
      exact .lower h0 h1 (fun u hu => h2 u (hU hu)) (ih3 U₂ hU)
  | adt h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 ih11 =>
      intro U₂ hU
      exact .adt h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 (fun x0 x1 x2 => ih11 x0 x1 x2 U₂ hU)
  | adtView h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 ih10 =>
      intro U₂ hU
      exact .adtView h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 (fun x0 x1 x2 => ih10 x0 x1 x2 U₂ hU)
  | cons h0 h1 h2 h3 h4 h5 ih5 =>
      intro U₂ hU
      exact .cons h0 h1 h2 h3 h4 (fun x0 x1 => ih5 x0 x1 U₂ hU)
  | symbolicElim h0 h1 h2 ih2 =>
      intro U₂ hU
      exact .symbolicElim h0 h1 (ih2 U₂ hU)
  | symbolicSubtype h0 h1 h2 ih2 =>
      intro U₂ hU
      exact .symbolicSubtype h0 h1 (ih2 U₂ hU)
  | ifThenElseTrue h0 h1 h2 h3 ih2 =>
      intro U₂ hU
      exact .ifThenElseTrue h0 h1 (ih2 U₂ hU) (h3.weaken hU)
  | ifThenElseFalse h0 h1 h2 h3 ih3 =>
      intro U₂ hU
      exact .ifThenElseFalse h0 h1 (h2.weaken hU) (ih3 U₂ hU)

/-- Lean-only: every lifetime below all the bounds of `U₁` is below all the bounds of `U₂`
    in `Γ`. Proof-only. -/
def BoundsLe (Γ : BC.LftCtx) (U₁ U₂ : List (Option Lifetime)) : Prop :=
  ∀ ρ : Option Lifetime, (∀ u ∈ U₁, LftLe Γ ρ u) → ∀ u ∈ U₂, LftLe Γ ρ u

theorem BoundsLe.cons {Γ : BC.LftCtx} {U₁ U₂ : List (Option Lifetime)} {a : Option Lifetime}
    (h : BoundsLe Γ U₁ U₂) : BoundsLe Γ (a :: U₁) (a :: U₂) := by
  intro ρ hρ u hu
  rcases List.mem_cons.mp hu with rfl | hu
  case inl => exact hρ _ List.mem_cons_self
  case inr => exact h ρ (fun u' hu' => hρ u' (List.mem_cons_of_mem _ hu')) u hu

theorem BoundsLe.of_subset {Γ : BC.LftCtx} {U₁ U₂ : List (Option Lifetime)} (h : U₂ ⊆ U₁) :
    BoundsLe Γ U₁ U₂ :=
  fun _ hρ u hu => hρ u (h hu)

/-- One more bound, above one of the bounds. -/
theorem BoundsLe.addBound {Γ : BC.LftCtx} {U : List (Option Lifetime)} {x u₀ : Option Lifetime}
    (hu₀ : u₀ ∈ U) (hx : LftLe Γ u₀ x) : BoundsLe Γ U (x :: U) := by
  intro ρ hρ u hu
  rcases List.mem_cons.mp hu with rfl | hu
  case inl => exact (hρ u₀ hu₀).trans hx
  case inr => exact hρ u hu

/-- A lifetime below all the bounds is below one more bound above one of them. -/
theorem lftLe_bounds_cons {Γ : BC.LftCtx} {U : List (Option Lifetime)} {a x u₀ : Option Lifetime}
    (h : ∀ u ∈ U, LftLe Γ a u) (hu₀ : u₀ ∈ U) (hx : LftLe Γ u₀ x) : ∀ u ∈ x :: U, LftLe Γ a u :=
  fun u hu => (List.mem_cons.mp hu).elim (fun he => he ▸ (h u₀ hu₀).trans hx) (h u)

/-- Changing the bounds of a bounded pinned relation to bounds above which nothing new lies. -/
theorem PinB.mapBounds {U₁ U₂ : List (Option Lifetime)} {D : BC.DeclCtx} {Δ : TyVarCtx}
    {Γ : BC.ExtLftCtx} {Α : BC.LftSet} {m : BC.ExtSubtypeMode} {a b : BC.Value}
    (hU : BoundsLe Γ.ctx U₁ U₂) (h : PinB U₁ D Δ Γ Α m a b) : PinB U₂ D Δ Γ Α m a b :=
  Pin.AliasRel.mapMode h fun _ m' _ _ hm hX => ⟨m', by
    rcases hm with hm | ⟨ρ, μ, h1, h2, h3, h4⟩
    case inl => exact Or.inl hm
    case inr => exact Or.inr ⟨ρ, μ, h1, h2, h3, hU _ h4⟩, hX⟩

/-- **Changing the bounds** of a bounded view to bounds such that every lifetime below all the
    old bounds is below all the new ones (e.g. fewer bounds, or one more bound above an old
    one). -/
theorem SharedSubtypeVTB.mapBounds {U₁ : List (Option Lifetime)} {D : BC.DeclCtx}
    {Δ : TyVarCtx} {Γ : LftCtx} {m : BC.ExtSubtypeMode} {v : Value} {τ : BC.Value}
    (h : SharedSubtypeVTB D Δ U₁ Γ m v τ) :
    ∀ U₂ : List (Option Lifetime), BoundsLe Γ U₁ U₂ → SharedSubtypeVTB D Δ U₂ Γ m v τ := by
  induction h with
  | lit h0 h1 h2 =>
      intro U₂ hU
      exact .lit h0 h1 h2
  | var h0 h1 h2 =>
      intro U₂ hU
      exact .var h0 h1 h2
  | mutBorrow h0 h1 h2 h3 h4 ih4 =>
      intro U₂ hU
      exact .mutBorrow h0 h1 h2 h3 (ih4 U₂ hU)
  | mutBorrowExists h0 h1 h2 h3 h4 h5 h6 h7 ih6 =>
      intro U₂ hU
      exact .mutBorrowExists h0 h1 h2 h3 h4 h5 (ih6 (_ :: U₂) (BoundsLe.cons hU)) h7
  | cyclicMutBorrow h0 h1 h2 h3 h4 =>
      intro U₂ hU
      exact .cyclicMutBorrow h0 h1 h2 h3 h4
  | cyclicMutBorrowExists h0 h1 h2 h3 h4 h5 =>
      intro U₂ hU
      exact .cyclicMutBorrowExists h0 h1 h2 h3 h4 (h5.mapBounds hU)
  | deadMutBorrow h0 h1 h2 h3 h4 =>
      intro U₂ hU
      exact .deadMutBorrow h0 h1 h2 h3 h4
  | deadMutBorrowExists h0 h1 h2 h3 h4 h5 =>
      intro U₂ hU
      exact .deadMutBorrowExists h0 h1 h2 h3 h4 (h5.mapBounds hU)
  | shrBorrow h0 h1 h2 h3 =>
      intro U₂ hU
      exact .shrBorrow h0 h1 h2 h3
  | deadShrBorrow h0 h1 h2 h3 =>
      intro U₂ hU
      exact .deadShrBorrow h0 h1 h2 h3
  | mutLoan h0 h1 h2 h3 =>
      intro U₂ hU
      exact .mutLoan h0 h1 h2 h3
  | mutLoanExists h0 h1 h2 h3 h4 =>
      intro U₂ hU
      exact .mutLoanExists h0 h1 h2 h3 h4
  | virtualMutLoan h0 h1 h2 h3 =>
      intro U₂ hU
      exact .virtualMutLoan h0 h1 h2 h3
  | virtualMutLoanExists h0 h1 h2 h3 h4 =>
      intro U₂ hU
      exact .virtualMutLoanExists h0 h1 h2 h3 h4
  | cyclicMutLoan h0 h1 h2 =>
      intro U₂ hU
      exact .cyclicMutLoan h0 h1 h2
  | fakeMutLoan h0 h1 h2 h3 ih3 =>
      intro U₂ hU
      exact .fakeMutLoan h0 h1 h2 (ih3 U₂ hU)
  | fakeMutLoanExists h0 h1 h2 h3 h4 ih4 =>
      intro U₂ hU
      exact .fakeMutLoanExists h0 h1 h2 h3 (ih4 U₂ hU)
  | virtualMutLoanSkip h0 h1 ih1 =>
      intro U₂ hU
      exact .virtualMutLoanSkip h0 (ih1 U₂ hU)
  | fakeMutLoanSkip h0 h1 ih1 =>
      intro U₂ hU
      exact .fakeMutLoanSkip h0 (ih1 U₂ hU)
  | shrLoan h0 h1 h2 ih2 =>
      intro U₂ hU
      exact .shrLoan h0 h1 (ih2 U₂ hU)
  | resBorrow h0 h1 h2 h3 h4 h5 =>
      intro U₂ hU
      exact .resBorrow h0 h1 h2 h3 h4 h5
  | resBorrowExists h0 h1 h2 h3 h4 h5 h6 =>
      intro U₂ hU
      exact .resBorrowExists h0 h1 h2 h3 h4 h5 h6
  | cyclicResBorrow h0 h1 h2 h3 h4 h5 =>
      intro U₂ hU
      exact .cyclicResBorrow h0 h1 h2 h3 h4 h5
  | cyclicResBorrowExists h0 h1 h2 h3 h4 h5 h6 =>
      intro U₂ hU
      exact .cyclicResBorrowExists h0 h1 h2 h3 h4 h5 (h6.mapBounds hU)
  | activatedResBorrow h0 h1 h2 ih2 =>
      intro U₂ hU
      exact .activatedResBorrow h0 h1 (ih2 U₂ hU)
  | activatedResBorrowSkip h0 h1 ih1 =>
      intro U₂ hU
      exact .activatedResBorrowSkip h0 (ih1 U₂ hU)
  | resBorrowRight h0 h1 ih1 =>
      intro U₂ hU
      exact .resBorrowRight h0 (ih1 U₂ hU)
  | resLoan h0 h1 h2 h3 h4 h5 h6 ih4 =>
      intro U₂ hU
      exact .resLoan h0 h1 h2 h3 (ih4 U₂ hU) h5 h6
  | resLoanExists h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 ih7 =>
      intro U₂ hU
      exact .resLoanExists h0 h1 h2 (hU _ h3) h4 h5 h6
        (ih7 (_ :: U₂) (BoundsLe.cons hU)) h8 h9
  | cyclicResLoan h0 h1 h2 h3 =>
      intro U₂ hU
      exact .cyclicResLoan h0 h1 h2 h3
  | cyclicResLoanExists h0 h1 h2 h3 h4 =>
      intro U₂ hU
      exact .cyclicResLoanExists h0 h1 h2 h3 h4
  | activatedResLoan h0 h1 h2 h3 h4 h5 ih5 =>
      intro U₂ hU
      exact .activatedResLoan h0 h1 h2 h3 h4 (ih5 U₂ hU)
  | activatedResLoanSkip h0 h1 ih1 =>
      intro U₂ hU
      exact .activatedResLoanSkip h0 (ih1 U₂ hU)
  | ghost h0 h1 ih1 =>
      intro U₂ hU
      exact .ghost h0 (ih1 U₂ hU)
  | resLoanDeadRight h0 h1 h2 h3 h4 ih4 =>
      intro U₂ hU
      exact .resLoanDeadRight h0 h1 h2 h3 (ih4 U₂ hU)
  | box h0 h1 h2 ih2 =>
      intro U₂ hU
      exact .box h0 h1 (ih2 U₂ hU)
  | tuple h0 h1 h2 h3 ih3 =>
      intro U₂ hU
      exact .tuple h0 h1 h2 (fun x0 x1 => ih3 x0 x1 U₂ hU)
  | fnPtr h0 h1 h2 =>
      intro U₂ hU
      exact .fnPtr h0 h1 h2
  | botBot h0 h1 h2 =>
      intro U₂ hU
      exact .botBot h0 h1 h2
  | botEnter h0 h1 ih1 =>
      intro U₂ hU
      exact .botEnter h0 (ih1 U₂ hU)
  | bot h0 h1 =>
      intro U₂ hU
      exact .bot h0 h1
  | shrLoanLeft h0 h1 ih1 =>
      intro U₂ hU
      exact .shrLoanLeft h0 (ih1 U₂ hU)
  | mutLoanRight h0 h1 ih1 =>
      intro U₂ hU
      exact .mutLoanRight h0 (h1.toVT.toVTB_strict rfl U₂)
  | shrLoanRight h0 h1 ih1 =>
      intro U₂ hU
      exact .shrLoanRight h0 (ih1 U₂ hU)
  | mutLoanRightExists h0 h1 h2 h3 ih2 =>
      intro U₂ hU
      exact .mutLoanRightExists h0 h1 (ih2 U₂ hU) h3
  | resBorrowRightExists h0 h1 h2 h3 ih2 =>
      intro U₂ hU
      exact .resBorrowRightExists h0 h1 (ih2 U₂ hU) h3
  | lower h0 h1 h2 h3 ih3 =>
      intro U₂ hU
      exact .lower h0 h1 (hU _ h2) (ih3 U₂ hU)
  | adt h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 ih11 =>
      intro U₂ hU
      exact .adt h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 (fun x0 x1 x2 => ih11 x0 x1 x2 U₂ hU)
  | adtView h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 ih10 =>
      intro U₂ hU
      exact .adtView h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 (fun x0 x1 x2 => ih10 x0 x1 x2 U₂ hU)
  | cons h0 h1 h2 h3 h4 h5 ih5 =>
      intro U₂ hU
      exact .cons h0 h1 h2 h3 h4 (fun x0 x1 => ih5 x0 x1 U₂ hU)
  | symbolicElim h0 h1 h2 ih2 =>
      intro U₂ hU
      exact .symbolicElim h0 h1 (ih2 U₂ hU)
  | symbolicSubtype h0 h1 h2 ih2 =>
      intro U₂ hU
      exact .symbolicSubtype h0 h1 (ih2 U₂ hU)
  | ifThenElseTrue h0 h1 h2 h3 ih2 =>
      intro U₂ hU
      exact .ifThenElseTrue h0 h1 (ih2 U₂ hU) (h3.mapBounds hU)
  | ifThenElseFalse h0 h1 h2 h3 ih3 =>
      intro U₂ hU
      exact .ifThenElseFalse h0 h1 (h2.mapBounds hU) (ih3 U₂ hU)

/-- **Saturation at the bounds gives the recorded constraints at every bounded mode**, in
    particular at every SharedSubtype-Lower node of a view bounded by `U`. -/
theorem Value.SatBelowBound.toSatBelowModes {Γ' : LftCtx} {H : Finset Lifetime}
    {U : List (Option Lifetime)} {v : Value} (h : Value.SatBelowBound Γ' H U v) :
    Value.SatBelowModes Γ' H U v := by
  intro ρ hρ _
  refine Value.SatBelow.toSatBelowMode ?_
  intro α₀ ρ' hm hρ' hle
  have hα : ρ = some α₀ := by
    injection hm
  subst hα
  exact h ρ' hρ' (fun u hu => hle.trans (hρ u hu))

/-- The recorded constraints at a mode lifetime bounded by `U`. -/
theorem Value.SatBelowModes.at {Γ' : LftCtx} {H : Finset Lifetime}
    {U : List (Option Lifetime)} {v : Value} {ρ : Option Lifetime}
    (h : Value.SatBelowModes Γ' H U v) (hρ : ∀ u ∈ U, BC.LftLe Γ' ρ u)
    (hH : ∀ r, ρ = some r → r ∉ H) : Value.SatBelowMode Γ' H (.sharedExists ρ) v :=
  h ρ hρ hH

/-- Fewer bounds. -/
theorem Value.SatBelowModes.weaken {Γ' : LftCtx} {H : Finset Lifetime}
    {U₁ U₂ : List (Option Lifetime)} {v : Value} (h : Value.SatBelowModes Γ' H U₁ v)
    (hU : U₁ ⊆ U₂) : Value.SatBelowModes Γ' H U₂ v :=
  fun ρ hρ hH => h ρ (fun u hu => hρ u (hU hu)) hH

/-- A component whose recorded constraints are among those of `v`. -/
theorem Value.SatBelowModes.sub {Γ' : LftCtx} {H : Finset Lifetime}
    {U : List (Option Lifetime)} {v w : Value}
    (hsub : ∀ «λ» : Lifetime,
      Value.sharedHiddenConstraints Γ' (.sharedExists (some «λ»)) w ⊆
        Value.sharedHiddenConstraints Γ' (.sharedExists (some «λ»)) v)
    (h : Value.SatBelowModes Γ' H U v) : Value.SatBelowModes Γ' H U w :=
  fun ρ hρ hH => (h ρ hρ hH).sub hsub

/-- The content of a mutable borrow of initial lifetime `α₀`, with `α₀` added to the bounds
    (SharedSubtype-MutableBorrow-Exists). -/
theorem Value.SatBelowModes.crossMutBorrow {Γ' : LftCtx} {H : Finset Lifetime}
    {U : List (Option Lifetime)} {ℓ : LoanId} {α₀ : Lifetime} {α : Option Lifetime}
    {τ_p_0 τ_p : BC.Value} {v_c : Value}
    (h : Value.SatBelowModes Γ' H U (.mutBorrow ℓ α₀ α τ_p_0 τ_p v_c)) :
    Value.SatBelowModes Γ' H (some α₀ :: U) v_c := by
  intro ρ hρ hH
  have hα : BC.LftLe Γ' ρ (some α₀) := hρ _ List.mem_cons_self
  have h' := Value.SatBelowMode.crossMutBorrow rfl (BC.LftLe.refl rfl)
    (h ρ (fun u hu => hρ u (List.mem_cons_of_mem _ hu)) hH)
  simpa only [BC.ExtSubtypeMode.cross, if_pos hα] using h'

/-- The content of a reserved loan of initial lifetime `α₀`, with `α₀` added to the bounds
    (SharedSubtype-ReservedLoan-Exists). -/
theorem Value.SatBelowModes.crossResLoan {Γ' : LftCtx} {H : Finset Lifetime}
    {U : List (Option Lifetime)} {res vis : Bool} {ℓ : LoanId} {α₀ β₀ : Lifetime}
    {α β : Option Lifetime} {τ_p τ_f : BC.Value} {τs : List BC.Value} {v_c : Value}
    (h : Value.SatBelowModes Γ' H U (.resLoan res ℓ α₀ α τ_p v_c vis β₀ β τ_f τs)) :
    Value.SatBelowModes Γ' H (some α₀ :: U) v_c := by
  intro ρ hρ hH
  have hα : BC.LftLe Γ' ρ (some α₀) := hρ _ List.mem_cons_self
  have h' := Value.SatBelowMode.crossResLoan rfl (BC.LftLe.refl rfl)
    (h ρ (fun u hu => hρ u (List.mem_cons_of_mem _ hu)) hH)
  simpa only [BC.ExtSubtypeMode.cross, if_pos hα] using h'

/-- **The contents of the shared loans of a saturated environment satisfy the hypothesis of the
    bounded view transports**, bounded by the loan's lifetime. -/
theorem Env.LoansHiddenSat.satBelowModes {Γ : LftCtx} {Ω : Env}
    (h : Env.LoansHiddenSat Γ Ω) {π_l : Path} {vis : Bool} {ℓ : LoanId}
    {ρ_ℓ : Option Lifetime} {v_l : Value}
    (hl : EnvRead Ω π_l (.shrLoan vis ℓ ρ_ℓ v_l)) :
    Value.SatBelowModes Γ Γ.hidden [ρ_ℓ] v_l := by
  intro ρ hρ hH
  cases ρ with
  | none =>
      intro ρ' hm
      cases hm
  | some r =>
      exact h.satBelowMode hl (hρ ρ_ℓ List.mem_cons_self) (hH r rfl)

end BorrowCheck.LLBCA

end
