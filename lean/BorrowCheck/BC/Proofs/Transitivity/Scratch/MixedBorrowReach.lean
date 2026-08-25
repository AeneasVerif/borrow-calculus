/-
  Scratch.MixedBorrowReach — is the MIXED gate/congruence invariant element
  `base(invariant (mutBorrowDeadRight)(mutBorrow-congruence))` REACHABLE?

  ⭐⭐⭐ laneQuant's decisive check for block 1's second half (`ViewedOfNoBlock`).

  Additive, `Scratch/` only.  No `sorry`, no `axiom`, no `native_decide`.
  ⛔ No shipped file edited.  ⛔ No off-limits `Scratch/` module edited — this is a
  NEW module owned by laneQuant, and it only CONSUMES `SubtypeTReachable`
  (read-only) and mirrors the `BotReach.lean` template one-for-one.

  ## The question

  `ViewedOfNoBlock` (block 1's second half) claims every `NoBlock` chain is fully
  viewed.  Its one residual `sorry` is the `base`@invariant element.  The concrete
  counter-shape is `base(invariant (mutBorrowDeadRight)(mutBorrow-congruence))`,
  which laneQuant measured to be `¬ HasElemViewQ` (ADDENDUM 9):
    • `descMutBorrow?`'s invariant arm needs `h₀` a mutBorrow *congruence*
      (`Step/Loans.lean:1186`); `h₀ = mutBorrowDeadRight` ⇒ `none`;
    • `IsInvGated` has NO mutBorrow clause (`GlobalCoverage.lean:1228`), and its
      only gate clause needs a gate at BOTH invariant halves — `h₁` (a plain
      congruence) is not a gate.
  So IF this element is reachable, `ViewedOfNoBlock` is KNOWN-FALSE.

  ## The verdict: ⛔ REACHABLE — by the exact `BotReach` route

  The reachability template `BotReach.lean` (laneH1/laneQuant, axiom-clean) reaches
  an INVARIANT `base` element by:
    1. `tyVarVariance` defaults to `.invariant` at `DeclCtx.empty`
       (`Declarations.lean:171`), so
    2. every `Reachable.adtArg` descent from a covariant `entry` chain lands at
       INVARIANT (`Variance.compose .covariant .invariant = .invariant`), and
    3. `Gen.baseAdtArgs` hands the parent's type-argument premise through unchanged
       (`Step/Adt.lean:1075`).
  `BotReach` instantiates the premise with the invariant bot element.  This module
  instantiates it with the MIXED mutBorrow element instead — which is *legal at any
  `Γ`* because both borrow lifetimes are `none`, and:
    • `LftDead Γ none = LftDead.empty` (dead in EVERY context), discharging
      `mutBorrowDeadRight`'s deadness premise;
    • `LftGe Γ none none = LftLe.refl rfl`, discharging the congruence's lifetime
      premise;
    • the content `P` is compared to itself, so every `SubtypeT`/`Compat` premise is
      `refl`.
  ⚠ Crucially, `Gen.isRefl?` on `base(invariant h₀ h₁)` returns `none` unless `h₀`
  or `h₁` is *literally* a `.refl` constructor (`Normalise.lean:486`); neither
  `mutBorrowDeadRight` nor the congruence is, so the element is `NoRefl` even though
  its endpoints coincide.  a = b is not reflexivity here.
-/
import BorrowCheck.BC.Proofs.Transitivity.SubtypeTReachable
import BorrowCheck.BC.Proofs.Transitivity.Scratch.GlobalCoverage
import BorrowCheck.BC.Proofs.Transitivity.Scratch.Block1Split

namespace BorrowCheck.BC
namespace MixedBorrowReach

variable {Δ : TyVarCtx} {Γ : LftCtx}

/-- The empty declaration context — every lookup returns `TypeDecl.default`, whose
    every type parameter is invariant. -/
abbrev E : DeclCtx := DeclCtx.empty

/-! ## §1 — at `DeclCtx.empty` every type parameter is INVARIANT (as in `BotReach`) -/

theorem tyVarVariance_empty (T : String) (j : Nat) :
    (E.lookup T).tyVarVariance j = .invariant := rfl

theorem adtArg_variance_empty (T : String) (j : Nat) :
    Variance.compose .covariant ((E.lookup T).tyVarVariance j) = .invariant := rfl

/-! ## §2 — the mixed invariant element, as a closed `SubtypeVT` -/

/-- ⭐ **The mixed gate/congruence invariant element**, at content `P`.

    `h₀ = mutBorrowDeadRight` (a genuine forget-gate: `asForgetGate?` fires on it)
    and `h₁ = mutBorrow`-congruence (NOT a gate).  Both endpoints are the dead
    mutBorrow `mutBorrow none P P`; the two halves are *not* `.refl`, so the
    element is normal, non-reflexive, flip-free.  This is exactly the shape whose
    `HasElemViewQ` obligation `ViewedOfNoBlock` cannot close. -/
def mixedVT (P : Value) :
    SubtypeVT E Δ Γ .invariant (.mutBorrow none P P) (.mutBorrow none P P) :=
  SubtypeVT.invariant
    (SubtypeT.mutBorrowDeadRight (α := none) (τ_p := P) (τ_c := P)
      rfl
      LftDead.empty
      (ForgettableT.mutBorrowEndable rfl (SubtypeT.refl rfl))
      (Compat.refl rfl)
      (Compat.refl rfl))
    (SubtypeT.mutBorrow (α := none) (β := none) (τ_p := P) (τ'_p := P)
      (τ_c := P) (τ'_c := P)
      rfl rfl
      (LftLe.refl rfl)
      (SubtypeT.refl rfl)
      (SubtypeT.refl rfl))

/-- **A covariant `Subtype-Adt` element carrying the mixed premise** as its one
    type argument.  Mirrors `BotReach.parentAdt`. -/
def parentAdt (T : String) (P : Value) :
    SubtypeT E Δ Γ (.adt T [] [.mutBorrow none P P]) (.adt T [] [.mutBorrow none P P]) :=
  SubtypeT.adt (T := T) (αs := []) (αs' := [])
    (τs := [.mutBorrow none P P]) (τs' := [.mutBorrow none P P])
    rfl rfl rfl (fun i hi => absurd hi (Nat.not_lt_zero i)) rfl
    (fun j hj => by
      have hj0 : j = 0 := Nat.lt_one_iff.mp hj
      subst hj0
      exact mixedVT (Δ := Δ) (Γ := Γ) P)

/-- **The compose entry chain** — `.cons (.base h₀) (.single (.base h₁))`, both
    covariant `base` elements, exactly as `Reachable.entry` demands. -/
def entryChain (T : String) (P : Value) :
    GenChain E Δ Γ .covariant
      (.adt T [] [.mutBorrow none P P]) (.adt T [] [.mutBorrow none P P]) :=
  .cons (Gen.base (SubtypeVT.covariant (parentAdt (Δ := Δ) (Γ := Γ) T P)))
    (.single (Gen.base (SubtypeVT.covariant (parentAdt (Δ := Δ) (Γ := Γ) T P))))

/-- ✅ …and it is reachable, by the entry constructor itself. -/
theorem entryChain_reachable (T : String) (P : Value) :
    (entryChain (Δ := Δ) (Γ := Γ) T P).Reachable :=
  GenChain.Reachable.entry _ _

/-! ## §3 — ⛔ the verdict -/

/-- ⛔⛔ **The mixed invariant chain is REACHABLE.**  Whatever `asAdtArg?` returns
    on the reachable entry chain, its `args j` is a reachable chain, and by §1 that
    chain's polarity is `.invariant`. -/
theorem reachable_invariant_of_adtArg (T : String) (P : Value)
    (ar) (ha : ar ∈ (entryChain (Δ := Δ) (Γ := Γ) T P).asAdtArg?)
    (j : Nat) (hj : j < ar.2.2.1.length) (hj' : j < ar.2.2.2.2.1.length) :
    GenChain.Reachable (ar.2.2.2.2.2.2.2.args j hj hj') :=
  GenChain.Reachable.adtArg _ (entryChain_reachable T P) ar ha j hj hj'

/-- ✅ **The descent fires** — `asAdtArg?` is `some` on the entry chain, by `rfl`. -/
theorem entryChain_asAdtArg?_isSome (T : String) (P : Value) :
    (entryChain (Δ := Δ) (Γ := Γ) T P).asAdtArg?.isSome = true := rfl

/-- ⛔⛔⛔ **THE VERDICT: an INVARIANT chain is REACHABLE.**  Existential form. -/
theorem exists_reachable_invariant_chain (T : String) (P : Value) :
    ∃ (a b : Value) (c : GenChain E Δ Γ .invariant a b), c.Reachable := by
  have hs := entryChain_asAdtArg?_isSome (Δ := Δ) (Γ := Γ) T P
  refine ⟨_, _, _, reachable_invariant_of_adtArg T P
    (((entryChain (Δ := Δ) (Γ := Γ) T P).asAdtArg?).get hs)
    (Option.get_mem hs) 0 ?_ ?_⟩ <;> exact Nat.zero_lt_one

/-- ✅✅ **…and the element it reaches is EXACTLY the mixed gate/congruence one.**
    By `rfl`, so the identification is definitional. -/
theorem reached_chain_is_the_mixed_chain (T : String) (P : Value)
    (hs : (entryChain (Δ := Δ) (Γ := Γ) T P).asAdtArg?.isSome = true) :
    (((entryChain (Δ := Δ) (Γ := Γ) T P).asAdtArg?).get hs).2.2.2.2.2.2.2.args 0
        Nat.zero_lt_one Nat.zero_lt_one
      = .cons (Gen.base (mixedVT (Δ := Δ) (Γ := Γ) P))
          (.single (Gen.base (mixedVT (Δ := Δ) (Γ := Γ) P))) := rfl

/-! ## §4 — ⛔ the reached element is `¬ HasElemViewQ`, and the chain is `NoBlock`

  These are the two facts that turn "reachable" into "`ViewedOfNoBlock` is
  KNOWN-FALSE", by the same standard laneH1 used for §A's `NoBlockOfNotAllBlk`
  (reachability + the offending element carrying the bad property).  Everything
  below is machine-checked on the SAME concrete term the descent reaches. -/

/-- The reached chain, named. -/
abbrev reachedChain (P : Value) :
    GenChain E Δ Γ .invariant (.mutBorrow none P P) (.mutBorrow none P P) :=
  .cons (Gen.base (mixedVT (Δ := Δ) (Γ := Γ) P))
    (.single (Gen.base (mixedVT (Δ := Δ) (Γ := Γ) P)))

/-- The head element is normal (its `isRefl?` is `none`) — even though its two
    endpoints coincide, because neither half is a `.refl` constructor. -/
theorem mixed_head_isRefl_none (P : Value) :
    (Gen.base (mixedVT (Δ := Δ) (Γ := Γ) P)).isRefl? = none := rfl

/-- ⛔ **The head element fails all fifteen shipped element views.**  Same tactic
    as `BotReach.reached_head_not_hasElemView`: every reader reduces to `none` on
    the concrete derivation, so every `isSome` disjunct is `Bool.noConfusion`. -/
theorem mixed_head_not_hasElemView (P : Value)
    (hnr : (Gen.base (mixedVT (Δ := Δ) (Γ := Γ) P)).isRefl? = none) :
    ¬ Gen.HasElemView (Gen.base (mixedVT (Δ := Δ) (Γ := Γ) P)) hnr := by
  intro h
  simp only [Gen.HasElemView] at h
  rcases h with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h <;>
    exact Bool.noConfusion h

/-- The invariant split's second (congruence) half reads no forget-gate. -/
theorem half2_gate_none (P : Value) (hp : Variance.invariant = Variance.invariant) :
    (InvSplit.Gen.halvesS (Gen.base (mixedVT (Δ := Δ) (Γ := Γ) P)) hp).2.asForgetGate?
      = none := rfl

theorem half1_mlF_none (P : Value) (hp : Variance.invariant = Variance.invariant) :
    (InvSplit.Gen.halvesS (Gen.base (mixedVT (Δ := Δ) (Γ := Γ) P)) hp).1.asMutLoanF?
      = none := rfl
theorem half1_mlSL_none (P : Value) (hp : Variance.invariant = Variance.invariant) :
    (InvSplit.Gen.halvesS (Gen.base (mixedVT (Δ := Δ) (Γ := Γ) P)) hp).1.asMutLoanSameLast?
      = none := rfl
theorem half1_mlRL_none (P : Value) (hp : Variance.invariant = Variance.invariant) :
    (InvSplit.Gen.halvesS (Gen.base (mixedVT (Δ := Δ) (Γ := Γ) P)) hp).1.asMutLoanRightLast?
      = none := rfl
theorem half1_mlDLF_none (P : Value) (hp : Variance.invariant = Variance.invariant) :
    (InvSplit.Gen.halvesS (Gen.base (mixedVT (Δ := Δ) (Γ := Γ) P)) hp).1.asMutLoanDeadLeftFirst?
      = none := rfl
theorem half1_slF_none (P : Value) (hp : Variance.invariant = Variance.invariant) :
    (InvSplit.Gen.halvesS (Gen.base (mixedVT (Δ := Δ) (Γ := Γ) P)) hp).1.asShrLoanF?
      = none := rfl
theorem half1_slRL_none (P : Value) (hp : Variance.invariant = Variance.invariant) :
    (InvSplit.Gen.halvesS (Gen.base (mixedVT (Δ := Δ) (Γ := Γ) P)) hp).1.asShrLoanRightLast?
      = none := rfl
theorem half1_slDLF_none (P : Value) (hp : Variance.invariant = Variance.invariant) :
    (InvSplit.Gen.halvesS (Gen.base (mixedVT (Δ := Δ) (Γ := Γ) P)) hp).1.asShrLoanDeadLeftFirst?
      = none := rfl

/-- ⛔ **The head element is NOT invariant-gated.**  Its first half (the
    `mutBorrowDeadRight`) IS a gate, but its second half (the `mutBorrow`
    congruence) is not — so clauses 1–2 decline; both halves are `mutBorrow`, not
    loans, so clauses 3–4 decline.  This is the mixed-position gate that arm 17's
    both-sided-gate reader misses (ADDENDUM 8). -/
theorem mixed_head_not_isInvGated (P : Value) :
    ¬ Gen.IsInvGated (Gen.base (mixedVT (Δ := Δ) (Γ := Γ) P)) := by
  simp only [Gen.IsInvGated, half2_gate_none, half1_mlF_none, half1_mlSL_none,
    half1_mlRL_none, half1_mlDLF_none, half1_slF_none, half1_slRL_none,
    half1_slDLF_none, Option.isSome_none, Bool.false_eq_true, and_false,
    false_and, and_self, exists_const, or_self, not_false_eq_true]

/-- ⛔⛔ **The head element fails the WIDENED view too** — neither the fifteen
    shipped views nor the invariant-gate marker reads it.  This is the obligation
    `ViewedOfNoBlock` cannot discharge. -/
theorem mixed_head_not_hasElemViewQ (P : Value)
    (hnr : (Gen.base (mixedVT (Δ := Δ) (Γ := Γ) P)).isRefl? = none) :
    ¬ Gen.HasElemViewQ (Gen.base (mixedVT (Δ := Δ) (Γ := Γ) P)) hnr := by
  rintro (h | h)
  · exact mixed_head_not_hasElemView P hnr h
  · exact mixed_head_not_isInvGated P h

/-- ✅ **The reached chain satisfies `NoBlock`** — its elements are `.base`, not
    `subst`@`.mutBorrow` blocks, so `IsSubstMutBorrowBlock` is `False` on each. -/
theorem reachedChain_noBlock (P : Value) :
    (reachedChain (Δ := Δ) (Γ := Γ) P).NoBlock :=
  ⟨not_false, not_false⟩

/-- ⛔⛔⛔ **…yet the reached chain is NOT fully viewed** — its head fails
    `HasElemViewQ`, so `AllElemViewQ` (hence `blockView`) is false on it.

    Together with `Reachable` (§3) and `NoBlock` (above), this is the KNOWN-FALSE
    certificate for `ViewedOfNoBlock : ∀ s, s.w.1.NoBlock → blockView s`: the
    reached chain is a `NoBlock`, `¬ AllElemViewQ`, REACHABLE chain. -/
theorem reachedChain_not_allElemViewQ (P : Value)
    (hnr : (reachedChain (Δ := Δ) (Γ := Γ) P).NoRefl) :
    ¬ (reachedChain (Δ := Δ) (Γ := Γ) P).AllElemViewQ hnr := by
  intro h
  exact mixed_head_not_hasElemViewQ P hnr.1 h.1

end MixedBorrowReach
end BorrowCheck.BC

section Audit
#print axioms BorrowCheck.BC.MixedBorrowReach.tyVarVariance_empty
#print axioms BorrowCheck.BC.MixedBorrowReach.adtArg_variance_empty
#print axioms BorrowCheck.BC.MixedBorrowReach.mixedVT
#print axioms BorrowCheck.BC.MixedBorrowReach.parentAdt
#print axioms BorrowCheck.BC.MixedBorrowReach.entryChain
#print axioms BorrowCheck.BC.MixedBorrowReach.entryChain_reachable
#print axioms BorrowCheck.BC.MixedBorrowReach.reachable_invariant_of_adtArg
#print axioms BorrowCheck.BC.MixedBorrowReach.entryChain_asAdtArg?_isSome
#print axioms BorrowCheck.BC.MixedBorrowReach.exists_reachable_invariant_chain
#print axioms BorrowCheck.BC.MixedBorrowReach.reached_chain_is_the_mixed_chain
#print axioms BorrowCheck.BC.MixedBorrowReach.mixed_head_not_hasElemView
#print axioms BorrowCheck.BC.MixedBorrowReach.mixed_head_not_isInvGated
#print axioms BorrowCheck.BC.MixedBorrowReach.mixed_head_not_hasElemViewQ
#print axioms BorrowCheck.BC.MixedBorrowReach.reachedChain_noBlock
#print axioms BorrowCheck.BC.MixedBorrowReach.reachedChain_not_allElemViewQ
end Audit
