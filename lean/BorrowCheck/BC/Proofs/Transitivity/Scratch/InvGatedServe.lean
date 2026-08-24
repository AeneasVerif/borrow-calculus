import BorrowCheck.BC.Proofs.Transitivity.Scratch.GlobalCoverage
import BorrowCheck.BC.Proofs.Transitivity.Scratch.InvMutLoanRightReach
import BorrowCheck.BC.Proofs.Transitivity.Scratch.PairMovesBridge

/-!
  BorrowCheck.BC.Proofs.Transitivity.Scratch.InvGatedServe —
  ⛔⛔⛔ **`Assembly.InvGatedResidual` (`Hinvgate`) is FALSE AS STATED, and adding
  the spine's `hev` does not repair it.**  laneH4.

  Additive, `Scratch/` only.  No `sorry`, no `axiom`, no `native_decide`.
  ⛔ No file owned by another lane is edited by this module.

  ## The two witnesses

  | | head element | tail element (holds the marker) | head readable? |
  |---|---|---|---|
  | `ceChain`  | invariant `⊥`-gate / `mutLoanRight` (`headVt`)      | `BotReach.invBotVT` (both halves `Subtype-Bot`)               | ⛔ no  |
  | `ceChain2` | invariant `Subtype-SharedBorrow` comparison (`shrHeadVt`) | `shrGateVt` (both halves `Subtype-SharedBorrow-Dead-Right`) | ✅ yes |

  Both are `Reachable`, `Fresh`, `Normal`, `NoRefl`, `FlipFree` (hence their own
  normal form), and satisfy `GenChain.HoldsInvGated`; on both, `composeForgetGateInv`
  and `composeMutLoanRightInv` answer `none` for **every** `rec`.  `ceChain2`
  additionally satisfies `GenChain.AllElemViewQ`, which is what kills the obvious
  repair.

  ## Why

  `GenChain.HoldsInvGated` is an EXISTENTIAL over chain positions ("*some*
  element is invariant-gated").  Both claimant arms read
  `GenChain.forgetGateBack? … c.reverse.covHalf` for their `b→a` half, and
  `GenChain.forgetGateBack?` demands the gate at the chain's **last** element —
  which, after `GenChain.reverse`, is the chain's **HEAD**.  A marker witnessed in
  the tail therefore gives the arms nothing.

  ⚠⚠ And the producer really does emit that shape: `Assembly.viewFiresAQ`'s
  comparison-head branch ends with `Or.inr (holdsInvGated_cons_of_tail g t hvt)`.
  The head-keyed `headIsInvGated` design was abandoned *because* it could not
  survive that step — so the marker was weakened to fit the producer and thereby
  stopped implying anything the consumers can use.

  See `reports/report-laneH4-invgate.md`.
-/

namespace BorrowCheck.BC
namespace InvGatedServe

open BotReach InvMutLoanRightReach

variable {Δ : TyVarCtx} {Γ : LftCtx}

/-- The counterexample's HEAD element.  Invariant, `base`, endpoints
    `&mut(⊥ Y) ↔ ⊥ Y`:

    * its `a→b` half is `Subtype-Bot` — a forget gate (irrelevant here);
    * its `b→a` half is `Subtype-MutableLoan-Right` — **not** a forget gate.

    Both halves are literally the two halves of `InvMutLoanRightReach.invMLRvt`,
    swapped. -/
def headVt (Y : Value) :
    SubtypeVT E Δ Γ .invariant (.mutLoan none (.bot Y)) (.bot Y) :=
  SubtypeVT.invariant
    (SubtypeT.bot (v₀ := .mutLoan none (.bot Y)) (v₁ := .bot Y) rfl rfl
      (ForgettableT.mutLoan rfl (ForgettableT.bot rfl) (Or.inr LftDead.empty))
      (Compat.symm (Compat.mutLoan rfl (Compat.bot rfl (Compat.refl rfl)))))
    (SubtypeT.mutLoanRight (v₀ := .bot Y) (v₁ := .mutLoan none (.bot Y))
      rfl rfl (SubtypeT.refl rfl) (ForgettableT.bot rfl))

/-- The counterexample chain: a NON-gated invariant head followed by
    `BotReach.invBotVT`, which IS invariant-gated (both halves `Subtype-Bot`). -/
def ceChain (Y : Value) :
    GenChain E Δ Γ .invariant (.mutLoan none (.bot Y)) (.bot Y) :=
  .cons (Gen.base (headVt (Δ := Δ) (Γ := Γ) Y))
    (.single (Gen.base (invBotVT (Δ := Δ) (Γ := Γ) Y)))

theorem ceChain_holdsInvGated (Y : Value) :
    (ceChain (Δ := Δ) (Γ := Γ) Y).HoldsInvGated :=
  Or.inr (Or.inl ⟨rfl, rfl, rfl⟩)

theorem ceChain_head_not_invGated (Y : Value) :
    ¬ Gen.IsInvGated (Gen.base (headVt (Δ := Δ) (Γ := Γ) Y)) := by
  rintro (⟨hp, h1, h2⟩ | ⟨hp, h1, h2⟩ | ⟨hp, h1, h2⟩ | ⟨hp, h1, h2⟩)
  · exact Bool.noConfusion h2
  · exact Bool.noConfusion h2
  · rcases h1 with h | h | h | h <;> exact Bool.noConfusion h
  · rcases h1 with h | h | h <;> exact Bool.noConfusion h

/-- ⛔ The `b→a` half of the whole chain does NOT end in a forget gate: the last
    element of `(ceChain Y).reverse.covHalf` is the head's `b→a` half, which is
    `Subtype-MutableLoan-Right`. -/
theorem ceChain_reverse_covHalf_forgetGateBack_none (Y : Value)
    (hD : E.WellFormed) (gc : FrozenGC E Δ)
    (hwb : Value.WellFormed E Δ (.bot Y)) :
    GenChain.forgetGateBack? (Γ := Γ) hD gc (ceChain (Δ := Δ) (Γ := Γ) Y).reverse.covHalf
      hwb = none := by
  rfl

/-! ### The chain is `Normal`, `NoRefl`, `FlipFree`, so it is its own normal form -/

theorem ceChain_normal (Y : Value) : (ceChain (Δ := Δ) (Γ := Γ) Y).Normal := ⟨rfl, rfl⟩

theorem ceChain_noRefl (Y : Value) : (ceChain (Δ := Δ) (Γ := Γ) Y).NoRefl := ⟨rfl, rfl⟩

theorem ceChain_flipFree (Y : Value) : (ceChain (Δ := Δ) (Γ := Γ) Y).FlipFree :=
  ⟨rfl, rfl⟩

/-! ### `Fresh` — the chain holds no unfolding node at all, so INV-F is vacuous -/

theorem ceChain_nodes (Y : Value) : (ceChain (Δ := Δ) (Γ := Γ) Y).nodes = [] := by
  simp [ceChain, GenChain.nodes, Gen.nodes, SubtypeVT.nodes, SubtypeVT.skel,
    SubtypeT.skel, ForgettableT.skel, headVt, invBotVT, DerivSkel.nodes,
    SubTag.isUnfold]

theorem ceChain_fresh (Y : Value) : (ceChain (Δ := Δ) (Γ := Γ) Y).Fresh := by
  simp only [GenChain.Fresh, GenChain.stamps, ceChain_nodes, DerivSkel.stamps,
    List.map_nil, List.nodup_nil]

/-! ### `Reachable` — the same `adtArg` descent `InvMutLoanRightReach` uses -/

/-- The first parent: a covariant `Subtype-Adt` whose single (invariant) type
    argument premise is `headVt`. -/
def ceParent0 (T : String) (Y : Value) :
    SubtypeT E Δ Γ (.adt T [] [.mutLoan none (.bot Y)]) (.adt T [] [.bot Y]) :=
  SubtypeT.adt (T := T) (αs := []) (αs' := [])
    (τs := [.mutLoan none (.bot Y)]) (τs' := [.bot Y])
    rfl rfl rfl (fun i hi => absurd hi (Nat.not_lt_zero i)) rfl
    (fun j hj => by
      have hj0 : j = 0 := Nat.lt_one_iff.mp hj
      subst hj0
      exact headVt (Δ := Δ) (Γ := Γ) Y)

/-- The compose entry chain: two covariant `base` elements, exactly the shape
    `GenChain.Reachable.entry` produces. -/
def ceEntry (T : String) (Y : Value) :
    GenChain E Δ Γ .covariant (.adt T [] [.mutLoan none (.bot Y)])
      (.adt T [] [.bot Y]) :=
  .cons (Gen.base (SubtypeVT.covariant (ceParent0 (Δ := Δ) (Γ := Γ) T Y)))
    (.single (Gen.base (SubtypeVT.covariant (parentAdt (Δ := Δ) (Γ := Γ) T Y))))

theorem ceEntry_reachable (T : String) (Y : Value) :
    (ceEntry (Δ := Δ) (Γ := Γ) T Y).Reachable :=
  GenChain.Reachable.entry _ _

theorem ceEntry_asAdtArg?_isSome (T : String) (Y : Value) :
    (ceEntry (Δ := Δ) (Γ := Γ) T Y).asAdtArg?.isSome = true := rfl

/-- ✅ The chain the `adtArg` descent reaches is EXACTLY `ceChain`, by `rfl`. -/
theorem ce_reached_chain (T : String) (Y : Value)
    (hs : (ceEntry (Δ := Δ) (Γ := Γ) T Y).asAdtArg?.isSome = true) :
    (((ceEntry (Δ := Δ) (Γ := Γ) T Y).asAdtArg?).get hs).2.2.2.2.2.2.2.args 0
        Nat.zero_lt_one Nat.zero_lt_one
      = ceChain (Δ := Δ) (Γ := Γ) Y := rfl

/-- ⛔⛔ **REACHABLE.** -/
theorem ceChain_reachable (Y : Value) : (ceChain (Δ := Δ) (Γ := Γ) Y).Reachable := by
  have hs := ceEntry_asAdtArg?_isSome (Δ := Δ) (Γ := Γ) "T" Y
  have hr := GenChain.Reachable.adtArg _ (ceEntry_reachable (Δ := Δ) (Γ := Γ) "T" Y)
    (((ceEntry (Δ := Δ) (Γ := Γ) "T" Y).asAdtArg?).get hs)
    (Option.get_mem hs) 0 Nat.zero_lt_one Nat.zero_lt_one
  rwa [ce_reached_chain (Δ := Δ) (Γ := Γ) "T" Y hs] at hr

/-- The identity normalisation witness. -/
noncomputable def ceW (Y : Value) : Normalised (ceChain (Δ := Δ) (Γ := Γ) Y) :=
  PairMovesBridge.Normalised.self _ (ceChain_normal Y) (ceChain_noRefl Y)
    (ceChain_flipFree Y)

theorem ceW_val (Y : Value) : (ceW (Δ := Δ) (Γ := Γ) Y).1 = ceChain Y := rfl

/-- ⛔ **ARM 17 DECLINES** — for EVERY normalisation witness whose normal form is
    the chain itself, and for EVERY `rec`. -/
theorem ce_composeForgetGateInv_none (Y : Value) (hD : E.WellFormed)
    (hwa : Value.WellFormed E Δ (.mutLoan none (.bot Y)))
    (hwb : Value.WellFormed E Δ (.bot Y))
    (w : Normalised (ceChain (Δ := Δ) (Γ := Γ) Y)) (hw : w.1 = ceChain Y)
    (rec : ComposeRec E Δ ((ceChain (Δ := Δ) (Γ := Γ) Y).comp₁,
      (ceChain (Δ := Δ) (Γ := Γ) Y).decl, (ceChain (Δ := Δ) (Γ := Γ) Y).mass)) :
    composeForgetGateInv hD hwa hwb (ceChain (Δ := Δ) (Γ := Γ) Y) w rec = none := by
  simp only [composeForgetGateInv, hw]
  cases GenChain.forgetGateBack? hD
      { X := ((ceChain Y).comp₁, (ceChain Y).decl, (ceChain Y).mass),
        gcRec := fun {Γ'} {p'} {a' b'} => rec } (ceChain Y).covHalf hwa <;> rfl

/-- ⛔ **ARM 18 DECLINES** — likewise. -/
theorem ce_composeMutLoanRightInv_none (Y : Value) (hD : E.WellFormed)
    (hwa : Value.WellFormed E Δ (.mutLoan none (.bot Y)))
    (hwb : Value.WellFormed E Δ (.bot Y))
    (hr : (ceChain (Δ := Δ) (Γ := Γ) Y).Reachable)
    (hf : (ceChain (Δ := Δ) (Γ := Γ) Y).Fresh)
    (w : Normalised (ceChain (Δ := Δ) (Γ := Γ) Y)) (hw : w.1 = ceChain Y)
    (rec : ComposeRec E Δ ((ceChain (Δ := Δ) (Γ := Γ) Y).comp₁,
      (ceChain (Δ := Δ) (Γ := Γ) Y).decl, (ceChain (Δ := Δ) (Γ := Γ) Y).mass)) :
    composeMutLoanRightInv hD hwa hwb (ceChain (Δ := Δ) (Γ := Γ) Y) hr hf w rec
      = none := by
  simp only [composeMutLoanRightInv, hw]
  rfl

/-! ## ⛔⛔⛔ THE VERDICT

`Assembly.InvGatedResidual` is restated here because `Scratch/Assembly.lean` is
DOWNSTREAM of this module and its `abbrev` cannot be named from here.  The text
below is a byte-for-byte copy of that `abbrev`'s body. -/

/-- The body of `Assembly.InvGatedResidual D Δ Γ p hD`, restated. -/
abbrev InvGatedResidualStmt (D : DeclCtx) (Δ : TyVarCtx) (Γ : LftCtx) (p : Variance)
    (hD : D.WellFormed) : Prop :=
  ∀ {a b : Value} (hwa : a.WellFormed D Δ) (hwb : b.WellFormed D Δ)
    (c : GenChain D Δ Γ p a b) (hr : c.Reachable) (hf : c.Fresh)
    (w : Normalised c) (rec : ComposeRec D Δ (c.comp₁, c.decl, c.mass)),
    w.1.HoldsInvGated →
    (composeForgetGateInv hD hwa hwb c w rec).isSome = true ∨
    (composeMutLoanRightInv hD hwa hwb c hr hf w rec).isSome = true

/-- ⛔⛔⛔ **`InvGatedResidual` IS FALSE AS STATED.**

    `ceChain Y` satisfies **every** hypothesis of the residual — `Reachable`
    (`ceChain_reachable`), `Fresh` (`ceChain_fresh`), a `Normalised` witness with
    `w.1 = c` (`ceW`, `ceW_val`), both endpoint well-formedness obligations, and
    `HoldsInvGated` (`ceChain_holdsInvGated`) — and **both** claimant arms answer
    `none` (`ce_composeForgetGateInv_none`, `ce_composeMutLoanRightInv_none`),
    for every `rec`.

    ⭐ **The cause.**  `HoldsInvGated` is an EXISTENTIAL over chain positions,
    but both arms read `GenChain.forgetGateBack? … c.reverse.covHalf`, which
    demands the forget gate at the last element of the *reversed* chain — i.e. at
    the chain's **HEAD**.  `ceChain`'s marker sits in its TAIL and its head's
    `b→a` half is `Subtype-MutableLoan-Right`, which
    `ForgetBack.SubtypeVT.asForgetGate?` declines.

    ⚠ `rec` is a hypothesis rather than a constructed term: `ComposeRec` is
    *total* (it returns a `SubtypeVT`, not an `Option`), so it cannot be
    inhabited without assuming composition.  This costs the refutation nothing —
    `globalCoverageA` applies `Hinvgate` to the `rec` it already holds, and
    `DeclineSpec` §1 records that no arm's decline can depend on `rec` at all. -/
theorem invGatedResidualStmt_false (hD : E.WellFormed) (Y : Value)
    (hY : Value.WellFormed E Δ Y)
    (rec : ComposeRec E Δ ((ceChain (Δ := Δ) (Γ := Γ) Y).comp₁,
      (ceChain (Δ := Δ) (Γ := Γ) Y).decl, (ceChain (Δ := Δ) (Γ := Γ) Y).mass))
    (H : InvGatedResidualStmt E Δ Γ .invariant hD) : False := by
  have hwa : Value.WellFormed E Δ (.mutLoan none (.bot Y)) := by
    simp only [Value.WellFormed]; exact hY
  have hwb : Value.WellFormed E Δ (.bot Y) := by
    simp only [Value.WellFormed]; exact hY
  rcases H hwa hwb (ceChain (Δ := Δ) (Γ := Γ) Y) (ceChain_reachable Y) (ceChain_fresh Y)
      (ceW Y) rec (ceChain_holdsInvGated Y) with h | h
  · rw [ce_composeForgetGateInv_none Y hD hwa hwb (ceW Y) (ceW_val Y) rec] at h
    exact Bool.noConfusion h
  · rw [ce_composeMutLoanRightInv_none Y hD hwa hwb (ceChain_reachable Y)
      (ceChain_fresh Y) (ceW Y) (ceW_val Y) rec] at h
    exact Bool.noConfusion h

/-! ## Would `hev` rescue the residual?  — the head's readability -/

theorem ceChain_head_isRefl_none (Y : Value) :
    (Gen.base (headVt (Δ := Δ) (Γ := Γ) Y)).isRefl? = none := rfl

/-- ⭐ **The counterexample's head is read by NONE of the fifteen shipped element
    views** — so it is not a `Gen.HasElemView`, and (with
    `ceChain_head_not_invGated`) not a `Gen.HasElemViewQ` either. -/
theorem ceChain_head_not_hasElemView (Y : Value)
    (hnr : (Gen.base (headVt (Δ := Δ) (Γ := Γ) Y)).isRefl? = none) :
    ¬ Gen.HasElemView (Gen.base (headVt (Δ := Δ) (Γ := Γ) Y)) hnr := by
  intro h
  simp only [Gen.HasElemView] at h
  rcases h with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h <;>
    exact Bool.noConfusion h

/-- ⭐⭐ **The counterexample is EXCLUDED by `AllElemViewQ`.**  So adding the
    spine's `hev` to `InvGatedResidual` would rule this witness out — that is the
    cheapest candidate repair. -/
theorem ceChain_not_allElemViewQ (Y : Value)
    (hnr : (ceChain (Δ := Δ) (Γ := Γ) Y).NoRefl) :
    ¬ (ceChain (Δ := Δ) (Γ := Γ) Y).AllElemViewQ hnr := by
  intro h
  rcases h.1 with hv | hv
  · exact ceChain_head_not_hasElemView Y hnr.1 hv
  · exact ceChain_head_not_invGated Y hv

/-! ## §2 — ⛔⛔ THE SECOND COUNTEREXAMPLE: `hev` does NOT rescue it

The first witness is excluded by `AllElemViewQ`, so the obvious repair is to
hand `InvGatedResidual` the spine's `hev`.  This section tests that repair with a
witness whose head IS read by a shipped element view (`asShrBorrowB?`, disjunct
7 of `Gen.HasElemView`). -/

/-- The gate element of the `shrBorrow` family: an invariant element BOTH of
    whose halves are `Subtype-SharedBorrow-Dead-Right`.

    ⚠ `InvPolarityProbe.invShrBorrowDeadRight` left
    `ForgettableT … (.shrBorrow α τ)` as an unbuilt hypothesis `hfs`; it is in
    fact free — `ForgettableT.shrBorrow` has no premises. -/
def shrGateVt (Z : Value) :
    SubtypeVT E Δ Γ .invariant (.shrBorrow none Z) (.shrBorrow none Z) :=
  SubtypeVT.invariant
    (SubtypeT.shrBorrowDeadRight (v₀ := .shrBorrow none Z)
      (v₁ := .shrBorrow none Z) rfl LftDead.empty (ForgettableT.shrBorrow rfl)
      (Compat.refl rfl))
    (SubtypeT.shrBorrowDeadRight (v₀ := .shrBorrow none Z)
      (v₁ := .shrBorrow none Z) rfl LftDead.empty (ForgettableT.shrBorrow rfl)
      (Compat.refl rfl))

/-- The head of the second counterexample: an invariant `Subtype-SharedBorrow`
    **comparison** (both halves), endpoints `&Z ↔ &Z`.  Neither half is a forget
    gate, and (unlike `headVt`) it IS read by a shipped element view. -/
def shrHeadVt (Z : Value) :
    SubtypeVT E Δ Γ .invariant (.shrBorrow none Z) (.shrBorrow none Z) :=
  SubtypeVT.invariant
    (SubtypeT.shrBorrow (v₀ := .shrBorrow none Z) (v₁ := .shrBorrow none Z)
      rfl rfl (LftLe.refl rfl) (SharedSubtype.refl rfl))
    (SubtypeT.shrBorrow (v₀ := .shrBorrow none Z) (v₁ := .shrBorrow none Z)
      rfl rfl (LftLe.refl rfl) (SharedSubtype.refl rfl))

/-- The second counterexample chain. -/
def ceChain2 (Z : Value) :
    GenChain E Δ Γ .invariant (.shrBorrow none Z) (.shrBorrow none Z) :=
  .cons (Gen.base (shrHeadVt (Δ := Δ) (Γ := Γ) Z))
    (.single (Gen.base (shrGateVt (Δ := Δ) (Γ := Γ) Z)))

theorem ceChain2_holdsInvGated (Z : Value) :
    (ceChain2 (Δ := Δ) (Γ := Γ) Z).HoldsInvGated :=
  Or.inr (Or.inl ⟨rfl, rfl, rfl⟩)

/-- ⭐ **The head IS read by a shipped element view** — disjunct 7,
    `asShrBorrowB?`. -/
theorem ceChain2_head_hasElemView (Z : Value)
    (hnr : (Gen.base (shrHeadVt (Δ := Δ) (Γ := Γ) Z)).isRefl? = none) :
    Gen.HasElemView (Gen.base (shrHeadVt (Δ := Δ) (Γ := Γ) Z)) hnr :=
  Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))))

theorem ceChain2_normal (Z : Value) : (ceChain2 (Δ := Δ) (Γ := Γ) Z).Normal := ⟨rfl, rfl⟩

theorem ceChain2_noRefl (Z : Value) : (ceChain2 (Δ := Δ) (Γ := Γ) Z).NoRefl := ⟨rfl, rfl⟩

theorem ceChain2_flipFree (Z : Value) : (ceChain2 (Δ := Δ) (Γ := Γ) Z).FlipFree :=
  ⟨rfl, rfl⟩

/-- ⭐⭐ **The second witness satisfies the spine's `hev`**: its head is read by
    `asShrBorrowB?` and its tail element is the invariant-halves marker. -/
theorem ceChain2_allElemViewQ (Z : Value)
    (hnr : (ceChain2 (Δ := Δ) (Γ := Γ) Z).NoRefl) :
    (ceChain2 (Δ := Δ) (Γ := Γ) Z).AllElemViewQ hnr :=
  ⟨Or.inl (ceChain2_head_hasElemView Z hnr.1), Or.inr (Or.inl ⟨rfl, rfl, rfl⟩)⟩

theorem ceChain2_nodes (Z : Value) : (ceChain2 (Δ := Δ) (Γ := Γ) Z).nodes = [] := by
  simp [ceChain2, GenChain.nodes, Gen.nodes, SubtypeVT.nodes, SubtypeVT.skel,
    SubtypeT.skel, ForgettableT.skel, shrHeadVt, shrGateVt, DerivSkel.nodes,
    SubTag.isUnfold]

theorem ceChain2_fresh (Z : Value) : (ceChain2 (Δ := Δ) (Γ := Γ) Z).Fresh := by
  simp only [GenChain.Fresh, GenChain.stamps, ceChain2_nodes, DerivSkel.stamps,
    List.map_nil, List.nodup_nil]

/-- The first parent of the second entry chain. -/
def ceParent2 (T : String) (Z : Value) :
    SubtypeT E Δ Γ (.adt T [] [.shrBorrow none Z]) (.adt T [] [.shrBorrow none Z]) :=
  SubtypeT.adt (T := T) (αs := []) (αs' := [])
    (τs := [.shrBorrow none Z]) (τs' := [.shrBorrow none Z])
    rfl rfl rfl (fun i hi => absurd hi (Nat.not_lt_zero i)) rfl
    (fun j hj => by
      have hj0 : j = 0 := Nat.lt_one_iff.mp hj
      subst hj0
      exact shrHeadVt (Δ := Δ) (Γ := Γ) Z)

/-- The second parent of the second entry chain. -/
def ceParent2' (T : String) (Z : Value) :
    SubtypeT E Δ Γ (.adt T [] [.shrBorrow none Z]) (.adt T [] [.shrBorrow none Z]) :=
  SubtypeT.adt (T := T) (αs := []) (αs' := [])
    (τs := [.shrBorrow none Z]) (τs' := [.shrBorrow none Z])
    rfl rfl rfl (fun i hi => absurd hi (Nat.not_lt_zero i)) rfl
    (fun j hj => by
      have hj0 : j = 0 := Nat.lt_one_iff.mp hj
      subst hj0
      exact shrGateVt (Δ := Δ) (Γ := Γ) Z)

def ceEntry2 (T : String) (Z : Value) :
    GenChain E Δ Γ .covariant (.adt T [] [.shrBorrow none Z])
      (.adt T [] [.shrBorrow none Z]) :=
  .cons (Gen.base (SubtypeVT.covariant (ceParent2 (Δ := Δ) (Γ := Γ) T Z)))
    (.single (Gen.base (SubtypeVT.covariant (ceParent2' (Δ := Δ) (Γ := Γ) T Z))))

theorem ceEntry2_asAdtArg?_isSome (T : String) (Z : Value) :
    (ceEntry2 (Δ := Δ) (Γ := Γ) T Z).asAdtArg?.isSome = true := rfl

theorem ce2_reached_chain (T : String) (Z : Value)
    (hs : (ceEntry2 (Δ := Δ) (Γ := Γ) T Z).asAdtArg?.isSome = true) :
    (((ceEntry2 (Δ := Δ) (Γ := Γ) T Z).asAdtArg?).get hs).2.2.2.2.2.2.2.args 0
        Nat.zero_lt_one Nat.zero_lt_one
      = ceChain2 (Δ := Δ) (Γ := Γ) Z := rfl

theorem ceChain2_reachable (Z : Value) : (ceChain2 (Δ := Δ) (Γ := Γ) Z).Reachable := by
  have hs := ceEntry2_asAdtArg?_isSome (Δ := Δ) (Γ := Γ) "T" Z
  have hr := GenChain.Reachable.adtArg _
    (GenChain.Reachable.entry (D := E) (Δ := Δ) _ _)
    (((ceEntry2 (Δ := Δ) (Γ := Γ) "T" Z).asAdtArg?).get hs)
    (Option.get_mem hs) 0 Nat.zero_lt_one Nat.zero_lt_one
  rwa [ce2_reached_chain (Δ := Δ) (Γ := Γ) "T" Z hs] at hr

noncomputable def ceW2 (Z : Value) : Normalised (ceChain2 (Δ := Δ) (Γ := Γ) Z) :=
  PairMovesBridge.Normalised.self _ (ceChain2_normal Z) (ceChain2_noRefl Z)
    (ceChain2_flipFree Z)

theorem ceW2_val (Z : Value) : (ceW2 (Δ := Δ) (Γ := Γ) Z).1 = ceChain2 Z := rfl

/-- ⛔ The `b→a` half again fails to end in a gate: the head's `b→a` half is a
    `Subtype-SharedBorrow` **comparison**. -/
theorem ceChain2_reverse_covHalf_forgetGateBack_none (Z : Value)
    (hD : E.WellFormed) (gc : FrozenGC E Δ)
    (hwb : Value.WellFormed E Δ (.shrBorrow none Z)) :
    GenChain.forgetGateBack? (Γ := Γ) hD gc
      (ceChain2 (Δ := Δ) (Γ := Γ) Z).reverse.covHalf hwb = none := by
  rfl

theorem ce2_composeForgetGateInv_none (Z : Value) (hD : E.WellFormed)
    (hwa hwb : Value.WellFormed E Δ (.shrBorrow none Z))
    (w : Normalised (ceChain2 (Δ := Δ) (Γ := Γ) Z)) (hw : w.1 = ceChain2 Z)
    (rec : ComposeRec E Δ ((ceChain2 (Δ := Δ) (Γ := Γ) Z).comp₁,
      (ceChain2 (Δ := Δ) (Γ := Γ) Z).decl, (ceChain2 (Δ := Δ) (Γ := Γ) Z).mass)) :
    composeForgetGateInv hD hwa hwb (ceChain2 (Δ := Δ) (Γ := Γ) Z) w rec = none := by
  simp only [composeForgetGateInv, hw]
  cases GenChain.forgetGateBack? hD
      { X := ((ceChain2 Z).comp₁, (ceChain2 Z).decl, (ceChain2 Z).mass),
        gcRec := fun {Γ'} {p'} {a' b'} => rec } (ceChain2 Z).covHalf hwa <;> rfl

theorem ce2_composeMutLoanRightInv_none (Z : Value) (hD : E.WellFormed)
    (hwa hwb : Value.WellFormed E Δ (.shrBorrow none Z))
    (hr : (ceChain2 (Δ := Δ) (Γ := Γ) Z).Reachable)
    (hf : (ceChain2 (Δ := Δ) (Γ := Γ) Z).Fresh)
    (w : Normalised (ceChain2 (Δ := Δ) (Γ := Γ) Z)) (hw : w.1 = ceChain2 Z)
    (rec : ComposeRec E Δ ((ceChain2 (Δ := Δ) (Γ := Γ) Z).comp₁,
      (ceChain2 (Δ := Δ) (Γ := Γ) Z).decl, (ceChain2 (Δ := Δ) (Γ := Γ) Z).mass)) :
    composeMutLoanRightInv hD hwa hwb (ceChain2 (Δ := Δ) (Γ := Γ) Z) hr hf w rec
      = none := by
  simp only [composeMutLoanRightInv, hw]
  rfl

/-- The residual STRENGTHENED with the spine's element-view hypothesis — the
    obvious candidate repair, since `globalCoverageA` holds `hev` already. -/
abbrev InvGatedResidualStmtQ (D : DeclCtx) (Δ : TyVarCtx) (Γ : LftCtx)
    (p : Variance) (hD : D.WellFormed) : Prop :=
  ∀ {a b : Value} (hwa : a.WellFormed D Δ) (hwb : b.WellFormed D Δ)
    (c : GenChain D Δ Γ p a b) (hr : c.Reachable) (hf : c.Fresh)
    (w : Normalised c) (rec : ComposeRec D Δ (c.comp₁, c.decl, c.mass)),
    w.1.AllElemViewQ w.2.2.2.1 → w.1.HoldsInvGated →
    (composeForgetGateInv hD hwa hwb c w rec).isSome = true ∨
    (composeMutLoanRightInv hD hwa hwb c hr hf w rec).isSome = true

/-- ⛔⛔⛔ **THE STRENGTHENED RESIDUAL IS FALSE TOO.**  Adding `hev` does NOT
    rescue `Hinvgate`: `ceChain2` satisfies `AllElemViewQ` (`ceChain2_allElemViewQ`)
    as well as every other hypothesis, and both arms still decline. -/
theorem invGatedResidualStmtQ_false (hD : E.WellFormed) (Z : Value)
    (hZ : Value.WellFormed E Δ Z)
    (rec : ComposeRec E Δ ((ceChain2 (Δ := Δ) (Γ := Γ) Z).comp₁,
      (ceChain2 (Δ := Δ) (Γ := Γ) Z).decl, (ceChain2 (Δ := Δ) (Γ := Γ) Z).mass))
    (H : InvGatedResidualStmtQ E Δ Γ .invariant hD) : False := by
  have hwb : Value.WellFormed E Δ (.shrBorrow none Z) := by
    simp only [Value.WellFormed]; exact hZ
  rcases H hwb hwb (ceChain2 (Δ := Δ) (Γ := Γ) Z) (ceChain2_reachable Z)
      (ceChain2_fresh Z) (ceW2 Z) rec
      (ceChain2_allElemViewQ Z (ceW2 Z).2.2.2.1) (ceChain2_holdsInvGated Z) with h | h
  · rw [ce2_composeForgetGateInv_none Z hD hwb hwb (ceW2 Z) (ceW2_val Z) rec] at h
    exact Bool.noConfusion h
  · rw [ce2_composeMutLoanRightInv_none Z hD hwb hwb (ceChain2_reachable Z)
      (ceChain2_fresh Z) (ceW2 Z) (ceW2_val Z) rec] at h
    exact Bool.noConfusion h

/-! ### Is the second witness routed to `Hinvgate` by the producer? -/

/-- ⛔ The gate element is read by NO shipped element view, so
    `viewFires_singleQ` sends the tail to `HoldsInvGated`, and
    `viewFiresAQ`'s comparison-head branch then hands the marker up unchanged
    (`holdsInvGated_cons_of_tail`).  ⇒ inside `globalCoverageA`, `ceChain2` lands
    in the `Hinvgate` branch, which cannot serve it. -/
theorem ceChain2_gate_not_hasElemView (Z : Value)
    (hnr : (Gen.base (shrGateVt (Δ := Δ) (Γ := Γ) Z)).isRefl? = none) :
    ¬ Gen.HasElemView (Gen.base (shrGateVt (Δ := Δ) (Γ := Γ) Z)) hnr := by
  intro h
  simp only [Gen.HasElemView] at h
  rcases h with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h <;>
    exact Bool.noConfusion h

/-- ⚠ **The shared-borrow arm does NOT rescue the chain either.**  Recorded
    because it is the only arm whose view fires on the chain's HEAD. -/
theorem ce2_composeShrBorrow_none (Z : Value) (hD : E.WellFormed)
    (hwa : Value.WellFormed E Δ (.shrBorrow none Z))
    (w : Normalised (ceChain2 (Δ := Δ) (Γ := Γ) Z)) (hw : w.1 = ceChain2 Z) :
    composeShrBorrow hD hwa (ceChain2 (Δ := Δ) (Γ := Γ) Z) w = none := by
  simp only [composeShrBorrow, hw]
  rfl

/-! ## §3 — the POSITIVE boundary: the residual IS true on one-element chains

The failure is entirely in the `cons` step.  On a `single` chain first = last, so
`HoldsInvGated` is end-keyed by accident and both demands are met by the one
element.  Proved here for `Gen.base` elements — the only shape
`Gen.IsInvGated` can fire on directly (`InvSplit.Gen.halvesS` sends `subst`,
`declSub` to non-`base` `Gen`s, on which `Gen.asForgetGate?` is `none`). -/

/-- ✅ **The `single` case of the residual, clause 1** — `composeForgetGateInv`
    fires.  Both `GenChain.forgetGateBack?` calls reduce to the element's own
    `asForgetGate?`, and `GenChain.covHalf`'s `.base` arm agrees with
    `InvSplit.Gen.halvesS` on a `base` element definitionally. -/
theorem single_base_composeForgetGateInv_isSome {D : DeclCtx} {Δ' : TyVarCtx}
    {Γ' : LftCtx} {a b : Value} (hD : D.WellFormed)
    (hwa : a.WellFormed D Δ') (hwb : b.WellFormed D Δ')
    (h : SubtypeVT D Δ' Γ' .invariant a b)
    (w : Normalised (GenChain.single (Gen.base h)))
    (hw : w.1 = GenChain.single (Gen.base h))
    (rec : ComposeRec D Δ' ((GenChain.single (Gen.base h)).comp₁,
      (GenChain.single (Gen.base h)).decl, (GenChain.single (Gen.base h)).mass))
    (h1 : (InvSplit.Gen.halvesS (Gen.base h) rfl).1.asForgetGate?.isSome = true)
    (h2 : (InvSplit.Gen.halvesS (Gen.base h) rfl).2.asForgetGate?.isSome = true) :
    (composeForgetGateInv hD hwa hwb (GenChain.single (Gen.base h)) w rec).isSome
      = true := by
  cases h with
  | invariant h₀ h₁ =>
      simp only [InvSplit.Gen.halvesS, Gen.asForgetGate?, SubtypeVT.out_inv] at h1 h2
      simp only [composeForgetGateInv, hw]
      have e1 : GenChain.forgetGateBack? hD
          { X := ((GenChain.single (Gen.base (SubtypeVT.invariant h₀ h₁))).comp₁,
              (GenChain.single (Gen.base (SubtypeVT.invariant h₀ h₁))).decl,
              (GenChain.single (Gen.base (SubtypeVT.invariant h₀ h₁))).mass),
            gcRec := fun {Γ'} {p'} {a' b'} => rec }
          (GenChain.single (Gen.base (SubtypeVT.invariant h₀ h₁))).covHalf hwa
          = (SubtypeVT.covariant h₀).asForgetGate? := rfl
      have e2 : GenChain.forgetGateBack? hD
          { X := ((GenChain.single (Gen.base (SubtypeVT.invariant h₀ h₁))).comp₁,
              (GenChain.single (Gen.base (SubtypeVT.invariant h₀ h₁))).decl,
              (GenChain.single (Gen.base (SubtypeVT.invariant h₀ h₁))).mass),
            gcRec := fun {Γ'} {p'} {a' b'} => rec }
          (GenChain.single (Gen.base (SubtypeVT.invariant h₀ h₁))).reverse.covHalf hwb
          = (SubtypeVT.covariant h₁).asForgetGate? := rfl
      rw [e1, e2]
      cases hg1 : (SubtypeVT.covariant h₀).asForgetGate? with
      | none => rw [hg1] at h1; exact absurd h1 (by simp)
      | some v =>
          cases hg2 : (SubtypeVT.covariant h₁).asForgetGate? with
          | none => rw [hg2] at h2; exact absurd h2 (by simp)
          | some v' => rfl

end InvGatedServe
end BorrowCheck.BC

section Audit
/-! ⭐ **EVERY declaration in this module is printed DIRECTLY**, not merely
    as a dependency of a headline theorem — the difference between
    *"no `sorryAx` reached me"* and *"no declaration here uses one"*.
    Regenerate the list with:
    `grep -E '^(noncomputable )?(theorem|def|abbrev) ' InvGatedServe.lean`. -/
#print axioms BorrowCheck.BC.InvGatedServe.headVt
#print axioms BorrowCheck.BC.InvGatedServe.ceChain
#print axioms BorrowCheck.BC.InvGatedServe.ceChain_holdsInvGated
#print axioms BorrowCheck.BC.InvGatedServe.ceChain_head_not_invGated
#print axioms BorrowCheck.BC.InvGatedServe.ceChain_reverse_covHalf_forgetGateBack_none
#print axioms BorrowCheck.BC.InvGatedServe.ceChain_normal
#print axioms BorrowCheck.BC.InvGatedServe.ceChain_noRefl
#print axioms BorrowCheck.BC.InvGatedServe.ceChain_flipFree
#print axioms BorrowCheck.BC.InvGatedServe.ceChain_nodes
#print axioms BorrowCheck.BC.InvGatedServe.ceChain_fresh
#print axioms BorrowCheck.BC.InvGatedServe.ceParent0
#print axioms BorrowCheck.BC.InvGatedServe.ceEntry
#print axioms BorrowCheck.BC.InvGatedServe.ceEntry_reachable
#print axioms BorrowCheck.BC.InvGatedServe.ceEntry_asAdtArg?_isSome
#print axioms BorrowCheck.BC.InvGatedServe.ce_reached_chain
#print axioms BorrowCheck.BC.InvGatedServe.ceChain_reachable
#print axioms BorrowCheck.BC.InvGatedServe.ceW
#print axioms BorrowCheck.BC.InvGatedServe.ceW_val
#print axioms BorrowCheck.BC.InvGatedServe.ce_composeForgetGateInv_none
#print axioms BorrowCheck.BC.InvGatedServe.ce_composeMutLoanRightInv_none
#print axioms BorrowCheck.BC.InvGatedServe.InvGatedResidualStmt
#print axioms BorrowCheck.BC.InvGatedServe.invGatedResidualStmt_false
#print axioms BorrowCheck.BC.InvGatedServe.ceChain_head_isRefl_none
#print axioms BorrowCheck.BC.InvGatedServe.ceChain_head_not_hasElemView
#print axioms BorrowCheck.BC.InvGatedServe.ceChain_not_allElemViewQ
#print axioms BorrowCheck.BC.InvGatedServe.shrGateVt
#print axioms BorrowCheck.BC.InvGatedServe.shrHeadVt
#print axioms BorrowCheck.BC.InvGatedServe.ceChain2
#print axioms BorrowCheck.BC.InvGatedServe.ceChain2_holdsInvGated
#print axioms BorrowCheck.BC.InvGatedServe.ceChain2_head_hasElemView
#print axioms BorrowCheck.BC.InvGatedServe.ceChain2_normal
#print axioms BorrowCheck.BC.InvGatedServe.ceChain2_noRefl
#print axioms BorrowCheck.BC.InvGatedServe.ceChain2_flipFree
#print axioms BorrowCheck.BC.InvGatedServe.ceChain2_allElemViewQ
#print axioms BorrowCheck.BC.InvGatedServe.ceChain2_nodes
#print axioms BorrowCheck.BC.InvGatedServe.ceChain2_fresh
#print axioms BorrowCheck.BC.InvGatedServe.ceParent2
#print axioms BorrowCheck.BC.InvGatedServe.ceParent2'
#print axioms BorrowCheck.BC.InvGatedServe.ceEntry2
#print axioms BorrowCheck.BC.InvGatedServe.ceEntry2_asAdtArg?_isSome
#print axioms BorrowCheck.BC.InvGatedServe.ce2_reached_chain
#print axioms BorrowCheck.BC.InvGatedServe.ceChain2_reachable
#print axioms BorrowCheck.BC.InvGatedServe.ceW2
#print axioms BorrowCheck.BC.InvGatedServe.ceW2_val
#print axioms BorrowCheck.BC.InvGatedServe.ceChain2_reverse_covHalf_forgetGateBack_none
#print axioms BorrowCheck.BC.InvGatedServe.ce2_composeForgetGateInv_none
#print axioms BorrowCheck.BC.InvGatedServe.ce2_composeMutLoanRightInv_none
#print axioms BorrowCheck.BC.InvGatedServe.InvGatedResidualStmtQ
#print axioms BorrowCheck.BC.InvGatedServe.invGatedResidualStmtQ_false
#print axioms BorrowCheck.BC.InvGatedServe.ceChain2_gate_not_hasElemView
#print axioms BorrowCheck.BC.InvGatedServe.ce2_composeShrBorrow_none
#print axioms BorrowCheck.BC.InvGatedServe.single_base_composeForgetGateInv_isSome
end Audit
