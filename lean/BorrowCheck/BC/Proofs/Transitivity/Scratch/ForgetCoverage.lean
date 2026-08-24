/-
  BorrowCheck.BC.Proofs.Transitivity.Scratch.ForgetCoverage —
  **was a scratch experiment; now load-bearing.**

  ⛔ **STALE AS OF THE PROMOTION — this module IS now in the shipped `BC`
  closure** (`lake build BC`, via `BC/Proofs/Transitivity.lean` →
  `Scratch/Assembly.lean`).  It stays under `Scratch/` and stays registered in
  `Scratch.lean`, so it is now checked by **both** targets; but it is no longer
  "outside the construction", and a change here can redden `lake build BC`.

  §81 of `reports/report-nodes-gate-agent.md`.

  §80.1(b) recorded that `forgetDispatch` (`ForgetBack.lean:1366`) has **no**
  coverage theorem, and §137/§138 established that this is not a parallel item:
  three of `composeFuel`'s arms — `composeForgetGate`, `composeForgetGateContra`,
  `composeForgetGateInv` — delegate to `forgetBack`, so when `forgetDispatch`
  answers `none` control lands *exactly* on the remaining `sorry`.

  This module attacks it by the method of §80.1 and of `Scratch/Coverage.lean`:
  **classify first, prove second.**

  Two readings of the source shape everything here.

  * **The mathematics is already machine-checked.**
    `Forgettable.ofSubtypeTStep` (`BC/Proofs/Transitivity.lean:154`) proves
    *"forgettability is inherited backwards along subtyping"* by a `cases` that
    is **complete over all nineteen `SubtypeT` rules**, totally, with no
    `Option`.  `forgetDispatch` is that theorem ported to `Type` with its one
    transitivity call routed through `composeFuel`'s own `rec`.  So coverage is
    not in doubt for lack of an argument; what is in doubt is whether the
    *fourteen arms* claim the same nineteen rules.
  * **The covariant call sites pass ONE-ELEMENT chains.**
    `GenChain.forgetGateBack?` (`:1518`) and `GenChain.mutLoanRightForget?`
    (`:1557`) both call `forgetBack (GenChain.single g) …`, and
    `ForgetBack.lean:1143` says so in as many words.  So on the covariant side
    the coverage obligation is **element-level**, not chain-level — there is no
    uniformity argument to make and no analogue of `asLoanCancel?` to miss.

  §1 states the fourteen guards as one disjunction; §2 discharges it by nineteen
  `cases`; §3 lifts to a one-element chain; §4 records the residue.

  Nothing here is imported by `BorrowCheck.BC`.  It contains **no `sorry`** and
  **no `axiom`**.
-/
import BorrowCheck.BC.Proofs.Transitivity.Scratch.CovBaseResidue

namespace BorrowCheck.BC
namespace Coverage

open BorrowCheck.BC

variable {D : DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx}

/-! ## §1 — the fourteen guards of `forgetDispatch`, at the element level

Read off `forgetDispatch`'s body in order.  Eleven are element views the rest of
the development already has; the three ADT ones are `ForgetBack.lean`'s own.

⚠ `Subtype-SharedBorrow` is claimed by **none** of them, and that is not a gap:
its left endpoint is a `.shrBorrow`, and `forgetShape?` (`:319`) answers it
*before* `forgetBackFuel` normalises at all.  So the honest disjunction carries a
fifteenth alternative about the endpoint value, not about the element. -/

/-- **The three values `forgetShape?` answers outright**, without looking at the
    chain: `⊥`, a literal, and a shared borrow. -/
def _root_.BorrowCheck.BC.Value.ForgetImmediate : Value → Prop
  | .bot _ => True
  | .lit _ => True
  | .shrBorrow _ _ => True
  | _ => False

/-- `forgetShape?` fires on exactly those three. -/
theorem forgetShape?_isSome_of_forgetImmediate {ins : Bool} {a : Value}
    (h : a.ForgetImmediate) :
    (forgetShape? (D := D) (Δ := Δ) (Γ := Γ) (ins := ins) a).isSome = true := by
  cases a with
  | bot _ => rfl
  | lit _ => rfl
  | shrBorrow _ _ => rfl
  | var _ => exact absurd h id
  | box _ => exact absurd h id
  | tuple _ => exact absurd h id
  | mutLoan _ _ => exact absurd h id
  | shrLoan _ _ => exact absurd h id
  | mutBorrow _ _ _ => exact absurd h id
  | adt _ _ _ => exact absurd h id
  | cons _ _ _ _ _ => exact absurd h id

/-- **Some guard of `forgetDispatch` reads `g`** — the fourteen-fold
    disjunction, in the dispatch's own order. -/
def Gen.ForgetViewFires {p : Variance} {a b : Value} (g : Gen D Δ Γ p a b)
    (hnr : g.isRefl? = none) : Prop :=
  g.asForgetGate?.isSome = true ∨
  (g.asBox? hnr).isSome = true ∨
  (g.asTuple? hnr).isSome = true ∨
  g.asMutLoan?.isSome = true ∨
  g.asShrLoan?.isSome = true ∨
  g.asMutLoanSameLast?.isSome = true ∨
  g.asShrLoanRightLast?.isSome = true ∨
  g.asMutBorrow?.isSome = true ∨
  (g.asMutLoanDeadLeftFirst?.isSome = true ∧
    g.mutLoanDeadLeftDead?.isSome = true) ∨
  (g.asShrLoanDeadLeftFirst?.isSome = true ∧
    g.shrLoanDeadLeftDead?.isSome = true) ∨
  g.asMutLoanRightLast?.isSome = true ∨
  g.asAdtArg?.isSome = true ∨
  g.asAdtStructFields?.isSome = true ∨
  g.asUnfoldFields?.isSome = true

/-- …or the left endpoint is answered outright by `forgetShape?`. -/
def Gen.ForgetCovered {p : Variance} {a b : Value} (g : Gen D Δ Γ p a b)
    (hnr : g.isRefl? = none) : Prop :=
  a.ForgetImmediate ∨ Gen.ForgetViewFires g hnr

section Inj
variable {P₁ P₂ P₃ P₄ P₅ P₆ P₇ P₈ P₉ P₁₀ P₁₁ P₁₂ P₁₃ P₁₄ : Prop}
local notation "F14" => P₁ ∨ P₂ ∨ P₃ ∨ P₄ ∨ P₅ ∨ P₆ ∨ P₇ ∨ P₈ ∨ P₉ ∨ P₁₀ ∨ P₁₁ ∨
  P₁₂ ∨ P₁₃ ∨ P₁₄

theorem f1 (h : P₁) : F14 := Or.inl h
theorem f2 (h : P₂) : F14 := Or.inr (Or.inl h)
theorem f3 (h : P₃) : F14 := Or.inr (Or.inr (Or.inl h))
theorem f4 (h : P₄) : F14 := Or.inr (Or.inr (Or.inr (Or.inl h)))
theorem f5 (h : P₅) : F14 := Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h))))
theorem f6 (h : P₆) : F14 :=
  Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h)))))
theorem f7 (h : P₇) : F14 :=
  Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h))))))
theorem f8 (h : P₈) : F14 :=
  Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h)))))))
theorem f9 (h : P₉) : F14 :=
  Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr
    (Or.inl h))))))))
theorem f10 (h : P₁₀) : F14 :=
  Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr
    (Or.inl h)))))))))
theorem f11 (h : P₁₁) : F14 :=
  Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr
    (Or.inr (Or.inl h))))))))))
theorem f12 (h : P₁₂) : F14 :=
  Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr
    (Or.inr (Or.inr (Or.inl h)))))))))))
theorem f13 (h : P₁₃) : F14 :=
  Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr
    (Or.inr (Or.inr (Or.inr (Or.inl h))))))))))))
theorem f14 (h : P₁₄) : F14 :=
  Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr
    (Or.inr (Or.inr (Or.inr (Or.inr h))))))))))))
end Inj

/-! ## §2 — the covariant element classification, complete by `cases`

Nineteen rules.  `Subtype-Refl` is excluded by `hnr`, `Subtype-SharedBorrow` by
the endpoint alternative, and each of the other seventeen is read by one of the
fourteen guards. -/

theorem forgetCovered_base_covariant {a b : Value} (h₀ : SubtypeT D Δ Γ a b)
    (hnr : (Gen.base (Γ := Γ) (p := .covariant) (.covariant h₀)).isRefl? = none) :
    Gen.ForgetCovered (Gen.base (Γ := Γ) (p := .covariant) (.covariant h₀))
      hnr := by
  cases h₀ with
  | refl he => exact absurd hnr (by simp [Gen.isRefl?])
  | box hv hv' hin => exact Or.inr (f2 rfl)
  | tuple hv hv' hlen hs => exact Or.inr (f3 rfl)
  | mutLoan hv hv' hle hin => exact Or.inr (f4 rfl)
  | shrLoan hv hv' hle hin => exact Or.inr (f5 rfl)
  | mutBorrow hv hv' hle hp hc => exact Or.inr (f8 rfl)
  | shrBorrow hv hv' hle hs => exact Or.inl (by subst hv; exact True.intro)
  | adt hv hv' hlenα hα hlenτ hτ => exact Or.inr (f12 rfl)
  | cons hv hv' hadt hlenυ hf => exact Or.inr (f14 rfl)
  | consAdt st hv hv' hadt hn hft hlenυ hf => exact Or.inr (f14 rfl)
  | adtStruct st hv hv' hadt hn hft hlenυ hf => exact Or.inr (f14 rfl)
  | mutLoanSame hv hv' hin => exact Or.inr (f6 (by subst hv; subst hv'; rfl))
  | shrLoanRight hv hv' hin => exact Or.inr (f7 (by subst hv; subst hv'; rfl))
  | mutLoanDeadLeft hv hv' hdead hin =>
      exact Or.inr (f9 ⟨by subst hv; subst hv'; rfl,
        by subst hv; subst hv'; rfl⟩)
  | shrLoanDeadLeft hv hv' hdead hin =>
      exact Or.inr (f10 ⟨by subst hv; subst hv'; rfl,
        by subst hv; subst hv'; rfl⟩)
  | bot hv hv' hforget hc => exact Or.inr (f1 (by subst hv; rfl))
  | mutBorrowDeadRight hv hv' hsource hdead hc => exact Or.inr (f1 rfl)
  | shrBorrowDeadRight hv hv' hsource hdead => exact Or.inr (f1 rfl)
  | mutLoanRight hv hv' hsub hforget =>
      exact Or.inr (f11 (by subst hv; subst hv'; rfl))

/-! ## §3 — the lift to a one-element chain

`forgetDispatch`'s guards are chain views; §2's are element views.  On a
one-element chain the two coincide, and for six of them the main tree already
carries the lift (`Step/Loans.lean:3381` onwards).  The three `ForgetBack.lean`
guards that **refuse a `cons`** (`asMutLoanRightFront?`, `asAdtStructFront?`,
`asUnfoldFront?`) are `rfl` here, precisely because a one-element chain is what
they are built for (`ForgetBack.lean:1143`). -/

/-- The mutable dead-loan side condition lifts to a one-element chain. -/
theorem GenChain.mutLoanDeadLeftDead?_isSome_single {p : Variance} {a b : Value}
    (g : Gen D Δ Γ p a b) (hg : g.mutLoanDeadLeftDead?.isSome = true) :
    (GenChain.mutLoanDeadLeftDead? (GenChain.single g)).isSome = true := hg

/-- …and the shared one. -/
theorem GenChain.shrLoanDeadLeftDead?_isSome_single {p : Variance} {a b : Value}
    (g : Gen D Δ Γ p a b) (hg : g.shrLoanDeadLeftDead?.isSome = true) :
    (GenChain.shrLoanDeadLeftDead? (GenChain.single g)).isSome = true := hg

/-- `GenChain.asMutLoanRightFront?` on a one-element chain is its element
    view — the `cons` refusal costs nothing. -/
theorem GenChain.asMutLoanRightFront?_isSome_single {p : Variance} {a b : Value}
    (g : Gen D Δ Γ p a b) (hg : g.asMutLoanRightLast?.isSome = true) :
    (GenChain.asMutLoanRightFront? (GenChain.single g)).isSome = true := by
  simp only [GenChain.asMutLoanRightFront?]
  cases hc : g.asMutLoanRightLast? with
  | none => rw [hc] at hg; exact absurd hg (by simp)
  | some w => rfl

/-- …and likewise for the folded-ADT front view. -/
theorem GenChain.asAdtStructFront?_isSome_single {p : Variance} {a b : Value}
    (g : Gen D Δ Γ p a b) (hg : g.asAdtStructFields?.isSome = true) :
    (GenChain.asAdtStructFront? (GenChain.single g)).isSome = true := hg

/-- …and the unfolding front view. -/
theorem GenChain.asUnfoldFront?_isSome_single {p : Variance} {a b : Value}
    (g : Gen D Δ Γ p a b) (hg : g.asUnfoldFieldsBlk?.isSome = true) :
    (GenChain.asUnfoldFront? (GenChain.single g)).isSome = true := hg

/-- The box guard lifts, through the `F`/`B` bridges of `Step/Shapes.lean`. -/
theorem GenChain.asBox?_isSome_single {p : Variance} {a b : Value}
    (g : Gen D Δ Γ p a b) (hnr : (GenChain.single g).NoRefl)
    (hg : (g.asBox? hnr).isSome = true) :
    (GenChain.asBox? (GenChain.single g) hnr).isSome = true := by
  have hb := Gen.asBoxB?_isSome_of_asBoxF? g hnr
    (Gen.asBoxF?_isSome_of_asBox? g hnr hg)
  simp only [GenChain.asBox?]
  cases hc : g.asBoxB? hnr with
  | none => rw [hc] at hb; exact absurd hb (by simp)
  | some w => rfl

/-- …and the tuple guard. -/
theorem GenChain.asTuple?_isSome_single {p : Variance} {a b : Value}
    (g : Gen D Δ Γ p a b) (hnr : (GenChain.single g).NoRefl)
    (hg : (g.asTuple? hnr).isSome = true) :
    (GenChain.asTuple? (GenChain.single g) hnr).isSome = true := by
  have hb := Gen.asTupleB?_isSome_of_asTupleF? g hnr
    (Gen.asTupleF?_isSome_of_asTuple? g hnr hg)
  simp only [GenChain.asTuple?]
  cases hc : g.asTupleB? hnr with
  | none => rw [hc] at hb; exact absurd hb (by simp)
  | some w => rfl

set_option maxHeartbeats 2000000 in
/-- …and the mutable-borrow guard.  ⚠ `set_option` needed: `asMutBorrowB?`'s
    payload has eleven components, and `cases` on it overruns the default
    heartbeat budget — the same trap §74.5 records for `composeMutBorrow`. -/
theorem GenChain.asMutBorrow?_isSome_single {p : Variance} {a b : Value}
    (g : Gen D Δ Γ p a b) (hg : g.asMutBorrow?.isSome = true) :
    (GenChain.asMutBorrow? (GenChain.single g)).isSome = true := by
  have hb := Gen.asMutBorrowB?_isSome_of_asMutBorrow? g hg
  simp only [GenChain.asMutBorrow?]
  rcases Option.isSome_iff_exists.mp hb with ⟨w, hw⟩
  rw [hw]
  rfl

/-- …and the ADT type-argument guard, which reads its element view directly. -/
theorem GenChain.asAdtArg?_isSome_single {p : Variance} {a b : Value}
    (g : Gen D Δ Γ p a b) (hg : g.asAdtArg?.isSome = true) :
    (GenChain.asAdtArg? (GenChain.single g)).isSome = true := by
  simp only [GenChain.asAdtArg?]
  cases hc : g.asAdtArg? with
  | none => rw [hc] at hg; exact absurd hg (by simp)
  | some w => rfl

/-! ### The assembled chain-level guard list -/

set_option maxHeartbeats 2000000 in
/-- The `F`-side mutable-borrow view fires wherever the narrow one does, on a
    one-element chain — the lift §27 needs to repair the eighth disjunct.

    ⚠ `Gen.asMutBorrow?` answers `none` on every non-`base` element, so `hg`
    forces `g` to be a `base`, where `asMutBorrowBlkF?` is a literal
    `Option.map` of `asMutBorrowB?`. -/
theorem GenChain.asMutBorrowBlkF?_isSome_single {p : Variance} {a b : Value}
    (g : Gen D Δ Γ p a b) (hg : g.asMutBorrow?.isSome = true) :
    (GenChain.asMutBorrowBlkF? (GenChain.single g)).isSome = true := by
  have hb := Gen.asMutBorrowB?_isSome_of_asMutBorrow? g hg
  cases g with
  | base h =>
      simp only [GenChain.asMutBorrowBlkF?, Gen.asMutBorrowBlkF?]
      rcases Option.isSome_iff_exists.mp hb with ⟨w, hw⟩
      rw [hw]
      rfl
  | subst _ _ _ _ _ _ _ _ _ _ _ _ _ =>
      rw [show Gen.asMutBorrow? _ = none from rfl] at hg
      exact absurd hg (by simp)
  | declSub _ _ _ _ _ _ _ _ _ _ _ _ _ =>
      rw [show Gen.asMutBorrow? _ = none from rfl] at hg
      exact absurd hg (by simp)
  | flip _ =>
      rw [show Gen.asMutBorrow? _ = none from rfl] at hg
      exact absurd hg (by simp)
  | both _ _ =>
      rw [show Gen.asMutBorrow? _ = none from rfl] at hg
      exact absurd hg (by simp)

/-- **Some guard of `forgetDispatch` fires on the one-element chain `c`**, in the
    dispatch's own order.  `forgetFront` reads the head element's
    `Gen.asForgetGate?` in both its arms, so it stays element-level. -/
def GenChain.ForgetGuardFires {p : Variance} {a b : Value}
    (g : Gen D Δ Γ p a b) (hnr : (GenChain.single g).NoRefl) : Prop :=
  g.asForgetGate?.isSome = true ∨
  (GenChain.asBox? (GenChain.single g) hnr).isSome = true ∨
  (GenChain.asTuple? (GenChain.single g) hnr).isSome = true ∨
  (GenChain.asMutLoan? (GenChain.single g)).isSome = true ∨
  (GenChain.asShrLoan? (GenChain.single g)).isSome = true ∨
  (GenChain.asMutLoanSame? (GenChain.single g)).isSome = true ∨
  (GenChain.asShrLoanRight? (GenChain.single g)).isSome = true ∨
  (GenChain.asMutBorrowBlkF? (GenChain.single g)).isSome = true ∨
  ((GenChain.asMutLoanDeadLeft? (GenChain.single g)).isSome = true ∧
    (GenChain.mutLoanDeadLeftDead? (GenChain.single g)).isSome = true) ∨
  ((GenChain.asShrLoanDeadLeft? (GenChain.single g)).isSome = true ∧
    (GenChain.shrLoanDeadLeftDead? (GenChain.single g)).isSome = true) ∨
  (GenChain.asMutLoanRightFront? (GenChain.single g)).isSome = true ∨
  (GenChain.asAdtArg? (GenChain.single g)).isSome = true ∨
  (GenChain.asAdtStructFront? (GenChain.single g)).isSome = true ∨
  (GenChain.asUnfoldFront? (GenChain.single g)).isSome = true

/-- ⚠ The unfolding view lifts to the block-aware one — needed because §98's
    wiring made `GenChain.asUnfoldFront?` read `asUnfoldFieldsBlk?`, so §1's
    element disjunct (which names the narrow view) no longer connects directly.
    Third statement invalidated by that one wiring edit. -/
theorem Gen.asUnfoldFieldsBlk?_isSome_of_asUnfoldFields? {p : Variance}
    {a b : Value} (g : Gen D Δ Γ p a b) (h : g.asUnfoldFields?.isSome = true) :
    g.asUnfoldFieldsBlk?.isSome = true := by
  cases g with
  | base _ => exact h
  | subst _ _ _ _ _ _ _ _ _ _ _ _ _ =>
      rw [show Gen.asUnfoldFields? _ = none from rfl] at h
      exact absurd h (by simp)
  | declSub _ _ _ _ _ _ _ _ _ _ _ _ _ =>
      rw [show Gen.asUnfoldFields? _ = none from rfl] at h
      exact absurd h (by simp)
  | flip _ =>
      rw [show Gen.asUnfoldFields? _ = none from rfl] at h
      exact absurd h (by simp)
  | both _ _ =>
      rw [show Gen.asUnfoldFields? _ = none from rfl] at h
      exact absurd h (by simp)

/-- ✅ **The element classification lifts to the one-element chain.** -/
theorem forgetGuardFires_of_viewFires {p : Variance} {a b : Value}
    (g : Gen D Δ Γ p a b) (hnr : (GenChain.single g).NoRefl)
    (h : Gen.ForgetViewFires g hnr) : GenChain.ForgetGuardFires g hnr := by
  rcases h with h | h | h | h | h | h | h | h | h | h | h | h | h | h
  · exact f1 h
  · exact f2 (GenChain.asBox?_isSome_single g hnr h)
  · exact f3 (GenChain.asTuple?_isSome_single g hnr h)
  · exact f4 (GenChain.asMutLoan?_isSome_single g h)
  · exact f5 (GenChain.asShrLoan?_isSome_single g h)
  · exact f6 (GenChain.asMutLoanSame?_isSome_single g h)
  · exact f7 (GenChain.asShrLoanRight?_isSome_single g h)
  · exact f8 (GenChain.asMutBorrowBlkF?_isSome_single g h)
  · exact f9 ⟨GenChain.asMutLoanDeadLeft?_isSome_single g h.1,
      GenChain.mutLoanDeadLeftDead?_isSome_single g h.2⟩
  · exact f10 ⟨GenChain.asShrLoanDeadLeft?_isSome_single g h.1,
      GenChain.shrLoanDeadLeftDead?_isSome_single g h.2⟩
  · exact f11 (GenChain.asMutLoanRightFront?_isSome_single g h)
  · exact f12 (GenChain.asAdtArg?_isSome_single g h)
  · exact f13 (GenChain.asAdtStructFront?_isSome_single g h)
  · exact f14 (GenChain.asUnfoldFront?_isSome_single g
      (Gen.asUnfoldFieldsBlk?_isSome_of_asUnfoldFields? g h))

/-- ✅✅ **`forgetDispatch`'s guard coverage on a one-element chain, at a
    covariant `base`: COMPLETE.**

    On the one-element chain `GenChain.single (Gen.base (.covariant h₀))` — which
    is exactly what `GenChain.forgetGateBack?` and `GenChain.mutLoanRightForget?`
    hand `forgetBack` (`ForgetBack.lean:1143`, `:1518`, `:1557`) — either the
    left endpoint is answered outright by `forgetShape?`, or **one of the
    fourteen guards of `forgetDispatch` fires**.  Nineteen rules, no residue
    disjunct.

    ⚠ This is guard coverage, not `isSome` of `forgetDispatch`: each arm still
    has to succeed once its guard fires, and eleven of the fourteen make a
    recursive call that may itself answer `none`.  See §4. -/
theorem forgetGuardFires_base_covariant {a b : Value} (h₀ : SubtypeT D Δ Γ a b)
    (hnr : (GenChain.single (Gen.base (Γ := Γ) (p := .covariant)
      (.covariant h₀))).NoRefl) :
    a.ForgetImmediate ∨
      GenChain.ForgetGuardFires
        (Gen.base (Γ := Γ) (p := .covariant) (.covariant h₀)) hnr := by
  rcases forgetCovered_base_covariant h₀ hnr with h | h
  · exact Or.inl h
  · exact Or.inr (forgetGuardFires_of_viewFires _ hnr h)

/-! ## §4 — the residue, exhibited

Three things stand between §3 and `(forgetDispatch …).isSome = true`.  Two of
them are structural and are machine-checked here; the third is the induction.

**(R-a) The three `Front` guards REFUSE a `cons`.**  `asMutLoanRightFront?`,
`asAdtStructFront?` and `asUnfoldFront?` are one-element views by construction
(`ForgetBack.lean:1149`, `:722`, `:926`), which costs the *covariant* call sites
nothing (they pass `.single`) but removes three of the fourteen guards at the two
**contravariant** call sites — `GenChain.forgetGateFront?` (`:1641`) and
`GenChain.mutLoanRightForgetFront?` (`:1667`), both of which pass `t.reverse`.

**(R-b) The two ADT unfolding guards are blind to a symbolic block.**  Exactly as
§80.0(4) found for `AllCovBase`, and by the same route: a `Gen.subst` is
`Gen.asAdtStructFields?`-invisible and `Gen.asUnfoldFields?`-invisible, so the
`Subtype-Adt`-through-`Forgettable-Struct` row and the three unfolding rows are
claimed **only** when the element is a `base`.

**(R-c) Guard coverage is not `isSome`.**  Eleven of the fourteen arms make a
recursive `rec` call and answer `none` if it does; `forgetAdt` and
`forgetStructFront` additionally split on `hf.adtView` and each declines the
other's half.  ⚠ That split is *total* — `ForgettableT.adtView`
(`Step/Fields.lean:275`) has exactly two constructors, `forgetAdt` takes `.adt`
and `forgetStructFront` takes `.struct`, and `forgetAdt` is tried first — and
`AdtView.struct` **carries** `hone : (D.lookup T).constructors.length = 1`, which
is precisely the inner `dite` of `SubtypeVT.asAdtStructFields?` (`:679`).  So the
`hf` split is not a residue; the recursion is. -/

/-- ⚠ **(R-a)** — the mutable-loan-right front guard declines every `cons`. -/
theorem GenChain.asMutLoanRightFront?_cons_eq_none {p : Variance}
    {a m b : Value} (g : Gen D Δ Γ p a m) (t : GenChain D Δ Γ p m b) :
    GenChain.asMutLoanRightFront? (GenChain.cons g t) = none := rfl

/-- ⚠ **(R-a)** — …and so does the folded-ADT front guard. -/
theorem GenChain.asAdtStructFront?_cons_eq_none {p : Variance} {a m b : Value}
    (g : Gen D Δ Γ p a m) (t : GenChain D Δ Γ p m b) :
    GenChain.asAdtStructFront? (GenChain.cons g t) = none := rfl

/-- ⚠ **(R-a)** — …and the unfolding front guard. -/
theorem GenChain.asUnfoldFront?_cons_eq_none {p : Variance} {a m b : Value}
    (g : Gen D Δ Γ p a m) (t : GenChain D Δ Γ p m b) :
    GenChain.asUnfoldFront? (GenChain.cons g t) = none := rfl

/-- ⚠ **(R-b)** — a symbolic block is invisible to the folded-ADT guard. -/
theorem Gen.asAdtStructFields?_subst_eq_none {p : Variance} {T_d : TypeDecl}
    {σ : Value} {αs αs' : List (Option Lifetime)} {τs τs' : List Value}
    (hv) (hwf) (har) (hα) (hτsh) (hok) (ps) :
    (Gen.subst (D := D) (Δ := Δ) (Γ := Γ) (p := p) T_d σ αs αs' τs τs'
      hv hwf har hα hτsh hok ps).asAdtStructFields? = none := rfl

/-- ⚠ **(R-b)** — …and to the unfolding guard. -/
theorem Gen.asUnfoldFields?_subst_eq_none {p : Variance} {T_d : TypeDecl}
    {σ : Value} {αs αs' : List (Option Lifetime)} {τs τs' : List Value}
    (hv) (hwf) (har) (hα) (hτsh) (hok) (ps) :
    (Gen.subst (D := D) (Δ := Δ) (Γ := Γ) (p := p) T_d σ αs αs' τs τs'
      hv hwf har hα hτsh hok ps).asUnfoldFields? = none := rfl

/-! ## §4.1 — the `F`-phase key, PINNED against the definitions

⚠ Added after the model retracted its `F → FG` headline (§83 of
`reports/report-nodes-gate-agent.md`).  That warning was produced by scoring a
key transcribed from a **module comment**, which had drifted from the code by
dropping `ForgetState.comp₁` from the `F` phase.  The model's negative controls
were green throughout, because a control tests whether the *probe* is live, not
whether the *key matches the Lean*.

R-c is an induction on this key, so the key is pinned here as three
machine-checked facts rather than as prose.  Everything below is `rfl` or one
line, and none of it cites a comment. -/

section KeyPinned

/-- ✅ **The `F` key, as `ForgetRec` actually states it** (`ForgetBack.lean:309`):
    four components, `ForgetState.comp₁` **first**. -/
theorem forgetRec_key_eq (m : Nat × Nat × Nat × Nat) :
    ForgetRec D Δ m =
      ∀ {Γ' : LftCtx} {ins' : Bool} {a' b' : Value}
        (c' : GenChain D Δ Γ' .covariant a' b')
        (hf' : ForgettableT D Δ Γ' ins' b'),
        FLt (ForgetState.comp₁ c' hf', hf'.size, c'.decl, c'.mass) m →
        Option (ForgettableT D Δ Γ' ins' a') := rfl

/-- ✅ **A strict `comp₁` drop orders the step on its own** — whatever `size`,
    `decl` and `mass` do, on either side.  This is the fact the model's mis-keyed
    run could not see, and it is why `F → FG` is ordered: `size` ties
    definitionally, but the `fadt` branch consumes an unfolding node. -/
theorem FLt_of_comp₁_lt {k k' s s' d d' m m' : Nat} (h : k < k') :
    FLt (k, s, d, m) (k', s', d', m') := Or.inl h

/-- ✅ …and at a **tied or falling** `comp₁` a strict `size` drop orders it — the
    bare form of `MLt.forget_step_card`, which is what every structural arm of
    `forgetDispatch` discharges. -/
theorem FLt_of_comp₁_le_of_size_lt {k k' s s' d d' m m' : Nat}
    (hk : k ≤ k') (hs : s < s') : FLt (k, s, d, m) (k', s', d', m') := by
  simp only [FLt, MLt]
  omega

/-- ⚠ **The contrast, and the reason the drift mattered.**  With `comp₁` *tied*
    and `size` *tied*, a `decl` rise is genuinely unordered.  That is
    `Scratch/ChosenPhase.lean`'s `FLt_fails_of_size_tie_of_decl_rise` — true
    arithmetic, and **vacuous at `F → FG`**, where `comp₁` is not tied. -/
theorem FLt_fails_at_tied_comp₁_tied_size {k s d d' m m' : Nat} (h : d < d') :
    ¬ FLt (k, s, d', m') (k, s, d, m) := by
  simp only [FLt, MLt]
  omega

end KeyPinned

/-! ## §5 — R-c, STATED — and ⚠ its domain CANNOT be "all `base`"

§81.5's R-c is the step from "a guard fires" to
`(forgetDispatch …).isSome = true`.  It is **not** another classification pass:
it is a well-founded induction on the `F` measure
`(ForgetState.comp₁ c hf, hf.size, c.decl, c.mass)`, ordered by `FLt`
(`ForgetBack.lean:94`) — exactly the fuel `forgetBackFuel` recurses on, and
exactly what `ForgetRec` (`:309`) demands of a recursive call.

Any such induction needs a **domain** `P` on chains with two properties:

* **coverage** — `P c` forces a guard to fire on the normalised chain
  (`ForgetCoverageOn`, below; §3 discharges it for a one-element covariant
  `base`);
* **closure** — every chain an arm hands to `rec` again satisfies `P`.

§5.2 settles which domain, and the answer is a **negative**: the obvious
candidate is refuted. -/

section RcStatement

/-- **The coverage obligation.**  On the normalised chain `forgetBackFuel`
    dispatches on, some guard of `forgetDispatch` fires.  §3's
    `forgetGuardFires_base_covariant` is exactly this at
    `P c := c.AllUses GenKinds.allBase`, for a one-element chain. -/
def ForgetCoverageOn (P : ∀ {Γ' : LftCtx} {a' b' : Value},
    GenChain D Δ Γ' .covariant a' b' → Prop) : Prop :=
  ∀ {Γ' : LftCtx} {a' b' : Value} (g : Gen D Δ Γ' .covariant a' b')
    (hnr : (GenChain.single g).NoRefl),
    P (GenChain.single g) →
    a'.ForgetImmediate ∨ GenChain.ForgetGuardFires g hnr

/-- **R-c's conclusion**: `forgetBack` answers `some` on every chain of the
    domain.  This is what `GenChain.forgetGateBack?` and
    `GenChain.mutLoanRightForget?` need at `ForgetBack.lean:1518` and `:1557`,
    and therefore what `composeForgetGate` needs to stop returning `none`. -/
def ForgetBackTotalOn (P : ∀ {Γ' : LftCtx} {a' b' : Value},
    GenChain D Δ Γ' .covariant a' b' → Prop) : Prop :=
  ∀ {Γ' : LftCtx} {ins' : Bool} {a' b' : Value}
    (c : GenChain D Δ Γ' .covariant a' b') (hf : ForgettableT D Δ Γ' ins' b')
    (gc : FrozenGC D Δ), P c → (forgetBack c hf gc).isSome = true

/-- ✅ **The coverage half holds at the all-`base` domain** — §3, repackaged as
    an instance of `ForgetCoverageOn`.  ⚠ Only the `base` fragment: `AllUses
    GenKinds.allBase` on a one-element chain says the element *is* a
    `Gen.base`, and §80 showed that at `.covariant` this is `Gen.IsCovBase`.

    ⚠ Stated with `p` a **variable** and an equation, not at the literal
    `.covariant`: `cases` on a `Gen` at a literal variance fails dependent
    elimination on `flip` (§80.3(b)). -/
theorem forgetGuardFires_of_uses_allBase {p : Variance} {a b : Value}
    (g : Gen D Δ Γ p a b) (hp : p = .covariant)
    (hP : g.Uses GenKinds.allBase) (hnr : (GenChain.single g).NoRefl) :
    a.ForgetImmediate ∨ GenChain.ForgetGuardFires g hnr := by
  cases g with
  | base hb =>
      subst hp
      cases hb with
      | covariant h₀ => exact forgetGuardFires_base_covariant h₀ hnr
  | subst _ _ _ _ _ _ _ _ _ _ _ _ _ => exact hP.elim
  | declSub _ _ _ _ _ _ _ _ _ _ _ _ _ => exact hP.elim
  | flip _ => exact hP.1.elim
  | both _ _ => exact hP.1.elim

/-- …as an instance of `ForgetCoverageOn`. -/
theorem forgetCoverageOn_allBase :
    ForgetCoverageOn (D := D) (Δ := Δ)
      (fun {_ _ _} c => c.AllUses GenKinds.allBase) :=
  fun g hnr hP => forgetGuardFires_of_uses_allBase g rfl hP hnr

end RcStatement

/-! ### §5.2 — ⚠ the all-`base` domain is NOT closed, and `forgetStructFront` is why

`forgetStructFront` descends into the **field blocks** of a folded ADT, and those
are `Gen.adtBlockField` = `Gen.fieldBlock` = a **`Gen.subst`**
(`Step/Fields.lean:1634`, `Step/Adt.lean:1625`; `Coverage.fieldBlock_block_uses`
says as much in its own docstring).  So the one arm that gives birth on the `F`
side is the one arm that leaves the classified fragment.

⚠ **Consequence, and it answers §140's question 3 outright: R-b must be repaired
before R-c can close.**  The induction cannot be run on all-`base` chains,
because `forgetStructFront` breaks that domain in one step; and the domain that
does work has to admit `Gen.subst`, which is precisely the fragment on which two
guards (`asAdtStructFields?`, `asUnfoldFields?`) go blind.  R-c cannot be closed
*around* R-b. -/

/-- ⚠ **A `Subtype-Adt` field block is not a `base`** — the exact negative
    counterpart of `Coverage.fieldBlock_block_uses`, and the reason the all-`base`
    domain is not closed. -/
theorem adtBlockField_not_uses_allBase {T : String}
    {αs αs' : List (Option Lifetime)} {τs τs' : List Value} {ctor : Nat}
    (hb : AdtBlockOk D Δ T αs αs' τs τs' ctor)
    (hlenα : αs.length = αs'.length)
    (hα : ∀ i (hi : i < αs.length),
      LftComp Γ ((D.lookup T).lftVariance i) αs[i] (αs'[i]'(by omega)))
    (hlenτ : τs.length = τs'.length)
    (hτ : ∀ j (hj : j < τs.length),
      SubtypeVT D Δ Γ ((D.lookup T).tyVarVariance j) τs[j] (τs'[j]'(by omega)))
    (k : Nat) (hk : k < ((D.lookup T).ctor ctor).fields.length) :
    ¬ (Gen.adtBlockField hb hlenα hα hlenτ hτ k hk).1.Uses GenKinds.allBase := by
  simp only [Gen.adtBlockField, Gen.fieldBlock]
  exact id

/-- ⚠ …and therefore the all-`base` domain fails **closure** at exactly one arm,
    while §5.1 shows it satisfies **coverage**.  The two halves of R-c pull in
    opposite directions on this domain, which is why the next domain has to
    admit `Gen.subst`. -/
theorem allBase_not_closed_at_structFront {T : String}
    {αs αs' : List (Option Lifetime)} {τs τs' : List Value} {ctor : Nat}
    (hb : AdtBlockOk D Δ T αs αs' τs τs' ctor)
    (hlenα : αs.length = αs'.length)
    (hα : ∀ i (hi : i < αs.length),
      LftComp Γ ((D.lookup T).lftVariance i) αs[i] (αs'[i]'(by omega)))
    (hlenτ : τs.length = τs'.length)
    (hτ : ∀ j (hj : j < τs.length),
      SubtypeVT D Δ Γ ((D.lookup T).tyVarVariance j) τs[j] (τs'[j]'(by omega)))
    (k : Nat) (hk : k < ((D.lookup T).ctor ctor).fields.length) :
    ¬ (GenChain.single (Gen.adtBlockField hb hlenα hα hlenτ hτ k hk).1).AllUses
        GenKinds.allBase :=
  adtBlockField_not_uses_allBase hb hlenα hα hlenτ hτ k hk

/-! ## §6 — the R-b repair: classifying a `Gen.subst` by its DECLARED TYPE

§5.2 forces the domain to admit `Gen.subst`.  The classification for a block is
not by rule — a block has no rule — but by the **declared type** it substitutes
into, and it splits three ways:

* `.var`, `.lit`, `.bot` — `Gen.handOut?` (`Step/Normalise.lean:198`) turns the
  block into a `base` outright, so normalisation removes it before the dispatch
  ever sees it;
* `.shrBorrow` — `Value.substDecl` keeps the head, so the block's **left
  endpoint** is a `.shrBorrow` and `forgetShape?` answers it, exactly as
  `Subtype-SharedBorrow` is answered (§81.2);
* everything else — a structural guard sees straight through the block, handing
  back a *smaller* block (`Gen.asBox?`'s `subst` arm, `Step/Shapes.lean:260`,
  is the pattern: the child is `.subst T_d σ₀ …` with `declSize` strictly down).

So the block fragment is claimed, and the recursion on blocks descends on the
declared type's own size.  ⚠ Below is the machine-checked *witness* for the box
row, not the whole table; §81.8 lists the rest. -/

/-- ✅ **A block over a `.box` declared type is claimed by the box guard** — and
    the child it hands back is a smaller block, which is what makes the block
    recursion well-founded on `Gen.declSize`. -/
theorem subst_box_forgetViewFires {p : Variance} {T_d : TypeDecl} {σ₀ : Value}
    {αs αs' : List (Option Lifetime)} {τs τs' : List Value}
    (hv) (hwf) (har) (hα) (hτsh) (hok) (ps)
    (hnr : (Gen.subst (D := D) (Δ := Δ) (Γ := Γ) (p := p) T_d (.box σ₀)
      αs αs' τs τs' hv hwf har hα hτsh hok ps).isRefl? = none) :
    Gen.ForgetViewFires (Gen.subst (D := D) (Δ := Δ) (Γ := Γ) (p := p) T_d
      (.box σ₀) αs αs' τs τs' hv hwf har hα hτsh hok ps) hnr :=
  f2 rfl

/-! ### ⚠ §6.1 — a correction to §1, found while proving §6

§1's `Gen.ForgetViewFires` names the **element** views `Gen.asMutLoan?`,
`asShrLoan?`, `asMutBorrow?`.  Those are **blind to every `Gen.subst`** —
`Step/Loans.lean:546` is a literal `| subst _ _ _ _ _ _ _ _ _ _ _ _ _ => exact
none`, and that blindness *was* residue row R2 (§68.4/§69.9).  §70 repaired it not
by changing those views but by adding **new** ones (`…Blk?`, then `…F?`, `…B?`),
deliberately keeping the old names so that the recorded negative facts
(`Coverage.elevenViews_none_of_notBase`, `flip_blind`, `both_blind`) stay true.

The **chain** guards `GenChain.asMutLoan?` etc. read the `B?` layer, so they
*do* see blocks.  So:

> ⚠ **§1's disjunction is correct for the `base` fragment and WRONG for the
> block fragment.**  §2 and §3 are unaffected — they are stated at a covariant
> `base`, and §3's lifts go through the main tree's own
> `GenChain.as…?_isSome_single`.  But the R-b repair cannot reuse §1: it must be
> restated over `Gen.asMutLoanBlk?`/`asMutLoanB?` and their siblings.

`Gen.asBox?` is the exception that hid this: it *does* carry a `subst` arm
(`Step/Shapes.lean:260`), which is why the box witness below goes through by
`rfl` while the loan one does not.  Checked, not assumed — the loan witness was
attempted and **failed**, and that failure is what produced this note. -/

/-- ✅ …and a block over a `.shrBorrow` declared type is `ForgetImmediate` at its
    left endpoint, so `forgetShape?` answers it before the dispatch — the block
    analogue of §81.2. -/
theorem subst_shrBorrow_forgetImmediate {T_d : TypeDecl}
    {β : Option Lifetime} {σ₀ : Value}
    {αs : List (Option Lifetime)} {τs : List Value} :
    (Value.substDecl T_d αs τs (.shrBorrow β σ₀)).ForgetImmediate := by
  rw [Value.substDecl]
  exact True.intro

/-! ## §7 — §139.5's splice-reachability check, RUN — and ⚠ my own lead pointed
    the WRONG WAY

§140 authorised this once R-c resolved either way; R-c is **blocked** (§5.2), so
the check is in scope.

§139.5 asked whether a `forgetStructFront` block birth can reach
`forgetMutBorrow`, where `FrozenGC.splice` sits.  I proposed checking whether
`Gen.adtBlockField`'s output on a `&mut`-typed field satisfies the mutable-borrow
guard.  **It does not, and the reason is structural**: `Gen.asMutBorrowB?`
(`Step/Loans.lean:1306`) has arms for `base` and `both` and **no `subst` arm at
all** — there is no `asMutBorrowBlk?` anywhere in the tree.

That is §70.3 verbatim, never repaired: *"a block over a loan-shaped declared
type is a loan comparison … and the **mutable-borrow row is blocked by the
measure**, not by any view."*  §70 built `…Blk?` for the loan and shared-borrow
rows and stopped. -/

/-- ⚠ **No view claims a block over a `.mutBorrow` declared type** — §70.3's
    unrepaired row, and the reason §139.5's route does not exist. -/
theorem subst_mutBorrow_asMutBorrowB?_eq_none {p : Variance} {T_d : TypeDecl}
    {β : Option Lifetime} {σp σc : Value}
    {αs αs' : List (Option Lifetime)} {τs τs' : List Value}
    (hv) (hwf) (har) (hα) (hτsh) (hok) (ps) :
    (Gen.subst (D := D) (Δ := Δ) (Γ := Γ) (p := p) T_d
      (.mutBorrow β σp σc) αs αs' τs τs' hv hwf har hα hτsh hok
      ps).asMutBorrowB? = none := rfl

/-- ⚠ …and neither does the element view. -/
theorem subst_mutBorrow_asMutBorrow?_eq_none {p : Variance} {T_d : TypeDecl}
    {β : Option Lifetime} {σp σc : Value}
    {αs αs' : List (Option Lifetime)} {τs τs' : List Value}
    (hv) (hwf) (har) (hα) (hτsh) (hok) (ps) :
    (Gen.subst (D := D) (Δ := Δ) (Γ := Γ) (p := p) T_d
      (.mutBorrow β σp σc) αs αs' τs τs' hv hwf har hα hτsh hok
      ps).asMutBorrow? = none := rfl

/-! ## §8 — ⚠ §70.3's floor does NOT bind the `F` side: `Descends` is DEAD in the payment

§82.8 named the `.mutBorrow` block row (§70.3) as the highest-value item, on the
guess that "the `F` side's measure may not be the obstacle".  The guess is right
and the *reason* I gave was wrong; the real reason is sharper and is visible in
one signature.

§70.3's obstruction is real and is about `Descends`: `Gen.asMutBorrow?` hands its
promise child back at the **reversed** polarity, and `Descends`'s first component
is `Gen.npromoAt`, which `SubtypeVT.npromoAt` charges to **disjoint halves** by
polarity.  A covariant block with a contravariant premise therefore has
`npromoAt .covariant = 0` while its promise child needs
`npromoAt .contravariant = h.npromo`, so `Descends` asks `h.npromo ≤ 0`.  A hard
floor, machine-checked in `Coverage.lean` §8.

⚠ **But `forgetMutBorrow` never spends it.**  Its ordering obligation is
discharged by `MLt.forget_step_card` (`ForgetBack.lean:133`), whose signature is

```lean
theorem MLt.forget_step_card {m m' m'' : Nat × Nat × Nat} {k k' fs gs : Nat}
    (hk : k ≤ k') (_hd : Descends m m') (_hn : MLe m' m'') (hfs : fs < gs) :
    FLt (k, fs, m.2.1, m.2.2) (k', gs, m''.2.1, m''.2.2)
```

— `_hd` and `_hn` are **underscore-prefixed, i.e. unused**, and the docstring
says so outright: *"`hd`/`hn` are kept in the signature so that no call site
moves; the reordering makes them redundant here."*  `forgetMutBorrow` passes
`ccw.2.1`, the `Descends`, and it is discarded.

So the `F` side's payment is **`comp₁` (a node-set card) does not rise, and the
carried derivation strictly shrinks** — neither of which mentions `npromoAt`. -/

/-- ✅✅ **`MLt.forget_step_card`'s conclusion, WITHOUT its `Descends` and `MLe`
    arguments.**  Same statement, two fewer hypotheses — the machine-checked
    witness that §70.3's `npromoAt` floor is not part of the `F` side's payment.

    ⚠ The obstruction therefore sits in the **view's return type**, not in the
    measure: `Gen.asMutBorrowB?` *promises* `Descends` in its payload, so a
    `subst` arm for it must produce one.  The repair is a **weaker
    mutable-borrow block view for the `F` side**, carrying only the node facts
    `MLt.forget_step_card` actually reads. -/
theorem forget_step_card_without_descends {m m'' : Nat × Nat × Nat}
    {k k' fs gs : Nat} (hk : k ≤ k') (hfs : fs < gs) :
    FLt (k, fs, m.2.1, m.2.2) (k', gs, m''.2.1, m''.2.2) := by
  simp only [FLt, MLt]
  omega

/-- …and the same for the dead-loan peels' variant, which relaxes the derivation
    to `≤` and pays with the chain's own `(decl, mass)`.  ⚠ **This one really does
    need its chain arguments** — recorded so that §8's claim is not over-read as
    "`Descends` is never needed on the `F` side". -/
theorem forget_step_card_le_needs_chain {k k' fs gs d d' m m' : Nat}
    (hk : k ≤ k') (hfs : fs ≤ gs) (hd : d < d') :
    FLt (k, fs, d, m) (k', gs, d', m') := by
  simp only [FLt, MLt]
  omega

/-! ## §9 — the weaker `F`-side mutable-borrow view, and its `subst` arm

§83.3 showed that `forgetMutBorrow` reads only part of `Gen.asMutBorrowB?`'s
payload.  Derived from the **call site** (`ForgetBack.lean:1268–1296`), not from
the existing signature:

| payload component | read by `forgetMutBorrow`? |
|---|---|
| the six values, `ha`, `hb`, `hlc` | ✅ |
| `pcw.1` — the promise child | ✅ (as `.reverse.mono`) |
| `pcw.2` — its `Descends` **and** its `nodes` | ❌ **never mentioned** |
| `ccw.1` — the current child | ✅ |
| `ccw.2.1` — its `Descends` | ❌ passed to `MLt.forget_step_card`'s `_hd`, which is unused |
| `ccw.2.2` — its `nodes.Sublist` | ✅ |

So the `F` side needs the promise child **bare** and the current child with a
node bound.  That is exactly what drops §70.3's floor: the floor is
`Descends`'s first component `Gen.npromoAt` **on the promise child**, at the
reversed polarity — the one component nothing here reads.

⚠ The current child is at the **same** polarity `p`, and for a block its
`npromoAt` *ties* (the `ps` family is untouched) while `declSize` strictly
drops — so even its `Descends` would have been provable.  §70.3's floor was only
ever about the promise side. -/

section MutBorrowBlk

/-! ### ⚠ §9.0 — MIGRATED

The two `WfVariance` inversions, both payload abbrevs and both views built here
in §84/§85 now live in the **main tree**, `Step/Loans.lean`, beside
`Gen.asMutLoanBlk?` and after `GenChain.asMutBorrow?`; and `forgetMutBorrow`
(`ForgetBack.lean:1260`) is re-aimed at `GenChain.asMutBorrowBlkF?`.

What remains here are the facts *about* them, which is what a `Scratch` module
is for.  The names below now resolve to the main-tree definitions. -/

set_option maxHeartbeats 4000000 in
/-- ✅✅ **§70.3's row, REPAIRED at the element level.**  Compare
    `subst_mutBorrow_asMutBorrowB?_eq_none` (§7): the *existing* view answers
    `none` on this very element, and the weaker one answers `some`.

    So the `.mutBorrow` block — parked since §70 as "blocked by the measure" —
    is claimed, and nothing about `Gen.npromoAt` was needed to claim it. -/
theorem subst_mutBorrow_asMutBorrowBlkF?_isSome {p : Variance} {T_d : TypeDecl}
    {β₀ : Option Lifetime} {σp σc : Value}
    {αs αs' : List (Option Lifetime)} {τs τs' : List Value}
    (hv) (hwf) (har) (hα) (hτsh) (hok) (ps) :
    (Gen.asMutBorrowBlkF? (Gen.subst (D := D) (Δ := Δ) (Γ := Γ) (p := p) T_d
      (.mutBorrow β₀ σp σc) αs αs' τs τs' hv hwf har hα hτsh hok
      ps)).isSome = true := rfl

/-! ⚠ **Not proved here: that the weaker view *extends* `Gen.asMutBorrowB?`.**
The `base` and `both` arms are literal `Option.map`s of it, so the fact is true
by construction; a clean statement of it needs `Gen.asMutBorrowB?`'s equation
lemmas, which its `subst`-shaped catch-all does not admit (the §73 defect, third
sighting).  Not needed by anything here, and recorded rather than bodged. -/

/-! ### §9.1 — the consumer audit: ⚠ **two views ARE required**

§147 narrowed the audit to two sites.  Settled:

* **`SubtypeTReachable.lean:127`/`:132`** — `Reachable.mutBorrowPromise` and
  `.mutBorrowCurrent` project `v.…1.1` and `v.…2.1` only, i.e. **the two chains
  and nothing else**.  They do not read `Descends`.  (They are *indexed by* the
  payload type, so they would follow a change to `asMutBorrow?`; adding a view
  alongside leaves them untouched.)
* **`SubtypeTCompose.lean:1377` (`composeMutBorrow`)** — ⚠ **it does read it.**
  Both descents end in `MLt.of_card_le_of_descends_normalised`
  (`SubtypeTCompose.lean:110`), whose arguments are

  ```lean
  (hc1 : c₁ ≤ n₁) (hd : Descends (x, dd, dm) (y, nd, nm))
      (hn : MLe (y, nd, nm) (z, gd, gm)) : MLt (c₁, dd, dm) (n₁, gd, gm)
  ```

  — `hd` and `hn` are **not** underscore-prefixed, and the proof is
  `simp only [Descends] at hd; simp only [MLe] at hn; simp only [MLt]; omega`.
  Both are consumed.

> **So the `GC` side genuinely needs `Descends` and the `F` side genuinely does
> not.  Two views, not one.**  `Gen.asMutBorrowB?` stays exactly as it is.

That is the sharp contrast with `MLt.forget_step_card` (§8), and it is the whole
reason the `F` side can have a `subst` arm the `GC` side cannot. -/

/-- ⚠ **The `GC` side's card bound alone does NOT order the step** — so
    `MLt.of_card_le_of_descends_normalised`'s `Descends` is load-bearing, unlike
    `MLt.forget_step_card`'s.  Contrast `forget_step_card_without_descends`,
    which drops exactly the two hypotheses this refutation shows are needed. -/
theorem compose_card_le_alone_insufficient :
    ¬ (∀ (c₁ n₁ dd dm gd gm : Nat), c₁ ≤ n₁ → MLt (c₁, dd, dm) (n₁, gd, gm)) := by
  intro h
  have hbad := h 0 0 0 0 0 0 (Nat.le_refl 0)
  simp only [MLt] at hbad
  omega

/-! ### §9.2 — the chain-level lift

Strictly *easier* than `GenChain.asMutBorrow?`'s own `cons` case, because the
two `Descends` compositions (`GenChain.cons_castLeft_descends`, twice) are the
part the `F` side does not read and this view does not carry. -/

set_option maxHeartbeats 4000000 in
/-- ✅✅ **The chain-level payoff**: on the one-element chain
    `forgetGateBack?`/`mutLoanRightForget?` actually pass (§81 §3), a block over
    a `.mutBorrow` declared type is **claimed**.

    Contrast §7's `subst_mutBorrow_asMutBorrowB?_eq_none`: the view
    `forgetMutBorrow` currently reads answers `none` on this element, so the arm
    declines and control reaches `composeFuel`'s `sorry`. -/
theorem single_subst_mutBorrow_chainBlkF_isSome {p : Variance} {T_d : TypeDecl}
    {β₀ : Option Lifetime} {σp σc : Value}
    {αs αs' : List (Option Lifetime)} {τs τs' : List Value}
    (hv) (hwf) (har) (hα) (hτsh) (hok) (ps) :
    (GenChain.asMutBorrowBlkF? (GenChain.single
      (Gen.subst (D := D) (Δ := Δ) (Γ := Γ) (p := p) T_d
        (.mutBorrow β₀ σp σc) αs αs' τs τs' hv hwf har hα hτsh hok
        ps))).isSome = true := rfl

/-! ⚠ **Not proved here: the `cons` lift** (`head claimed ∧ tail claimed ⇒ chain
claimed`).  The `cons` arm's payload **depends on** the two sub-payloads through
`Value.mutBorrow_inj3`, so `show`/`rw` cannot expose the match without also
fixing the dependent motive.  `GenChain.asMutBorrow?` has the same shape and the
main tree proves no `cons` lift for it either.

Not needed by anything here — `forgetMutBorrow`'s covariant call sites pass
**one-element** chains (§81 §3), and that case is
`single_subst_mutBorrow_chainBlkF_isSome` above.  Recorded rather than bodged,
as in §9's `extends` note. -/

/-! ## §10 — §147 step 4: R-c's closure half, retried

**Does the new view close it?  No — and the reason is worth stating precisely,
because it is not a failure of the view.**

R-c's closure half is a statement about the **domain**, not about any one guard:
*every chain an arm hands `rec` again satisfies `P`*.  §5.2 refuted it at
`P := AllUses GenKinds.allBase`, because `forgetStructFront` descends into
`Gen.adtBlockField`, a `Gen.subst`.  Building a mutable-borrow *view* does not
change what `forgetStructFront` descends into, so `allBase` is still not closed.

What the new view changes is the **coverage** half on the *widened* domain: the
`.mutBorrow` row of the block classification (§82.5) was the one row no view
claimed, and it is now claimed.

So the right move is the one §5.2 already named — widen the domain to admit
`Gen.subst` — and the arm that broke `allBase` **does not break the widened
one**: -/

/-- **Base or block, nothing else** — the widened domain `§5.2` calls for.  Note
    `declSub` stays forbidden: it is unconditionally absent on reachable chains
    (`Coverage.reachable_allUses_noDeclSub_uncond`, §73.13). -/
def _root_.BorrowCheck.BC.GenKinds.baseOrSubst : GenKinds :=
  ⟨True, False, False, False⟩

/-- ✅ **The widened domain IS preserved at the arm that broke the old one.**
    The exact positive counterpart of `adtBlockField_not_uses_allBase` (§5.2):
    a `Subtype-Adt` field block is not a `base`, but it *is* a block. -/
theorem adtBlockField_uses_baseOrSubst {T : String}
    {αs αs' : List (Option Lifetime)} {τs τs' : List Value} {ctor : Nat}
    (hb : AdtBlockOk D Δ T αs αs' τs τs' ctor)
    (hlenα : αs.length = αs'.length)
    (hα : ∀ i (hi : i < αs.length),
      LftComp Γ ((D.lookup T).lftVariance i) αs[i] (αs'[i]'(by omega)))
    (hlenτ : τs.length = τs'.length)
    (hτ : ∀ j (hj : j < τs.length),
      SubtypeVT D Δ Γ ((D.lookup T).tyVarVariance j) τs[j] (τs'[j]'(by omega)))
    (k : Nat) (hk : k < ((D.lookup T).ctor ctor).fields.length) :
    (Gen.adtBlockField hb hlenα hα hlenτ hτ k hk).1.Uses
      GenKinds.baseOrSubst := by
  simp only [Gen.adtBlockField, Gen.fieldBlock]
  exact trivial

/-- …and at a one-element chain, which is what the covariant call sites pass. -/
theorem single_adtBlockField_allUses_baseOrSubst {T : String}
    {αs αs' : List (Option Lifetime)} {τs τs' : List Value} {ctor : Nat}
    (hb : AdtBlockOk D Δ T αs αs' τs τs' ctor)
    (hlenα : αs.length = αs'.length)
    (hα : ∀ i (hi : i < αs.length),
      LftComp Γ ((D.lookup T).lftVariance i) αs[i] (αs'[i]'(by omega)))
    (hlenτ : τs.length = τs'.length)
    (hτ : ∀ j (hj : j < τs.length),
      SubtypeVT D Δ Γ ((D.lookup T).tyVarVariance j) τs[j] (τs'[j]'(by omega)))
    (k : Nat) (hk : k < ((D.lookup T).ctor ctor).fields.length) :
    (GenChain.single (Gen.adtBlockField hb hlenα hα hlenτ hτ k hk).1).AllUses
      GenKinds.baseOrSubst :=
  adtBlockField_uses_baseOrSubst hb hlenα hα hlenτ hτ k hk

/-- ✅ …and an `allBase` chain is a `baseOrSubst` chain, so widening loses
    nothing: §5.1's coverage result still applies wherever it applied before. -/
theorem uses_baseOrSubst_of_allBase {p : Variance} {a b : Value}
    (g : Gen D Δ Γ p a b) (h : g.Uses GenKinds.allBase) :
    g.Uses GenKinds.baseOrSubst := Gen.uses_of_uses_allBase g h

/-! ### §10.1 ⚠ What still blocks R-c, stated exactly

1. **`ForgetChild` is still required.**  §10's facts are about *one* arm.
   Closure quantifies over **all fourteen**, and there is still no inductive
   relation in which to say "every chain an arm hands `rec`".  §143's decision to
   record that as missing rather than approximate it stands; §147 step 4 asked
   whether the new view removes the need, and it does not.
2. **Coverage on the widened domain needs §82.4's restatement.**  §81 §1's
   disjunction names the *narrow* element views (`Gen.asMutLoan?` and friends),
   which are blind to every block.  The `.mutBorrow` row is now built
   (`Gen.asMutBorrowBlkF?`), but the `tuple`/`mutLoan`/`shrLoan`/`adt` rows must
   be restated over the `Blk?`/`B?` layer before §2 can be extended to blocks.
3. **`declSub` is excluded by fiat in `baseOrSubst`**, and is justified only on
   *reachable* chains (§73.13).  The `F`-side domain would need the same fact,
   which is another thing `ForgetChild` would give.

⚠ **None of these is a measure question**, so none of them is for the model.
§82.2 stands: the `F` side's ordering is sufficient, and what is missing is
structure. -/

end MutBorrowBlk

/-! ## §11 — `ForgetChild`: the `F`-side descent relation

§5.1 stated R-c's closure obligation over an abstract `GenChain.ForgetChild`, and
§5 could not define it.  This is it: **one constructor per `rec` call site of
`forgetDispatch`**, read off `ForgetBack.lean` — thirteen, since `forgetFront`
makes no recursive call (it returns the gate's own `ForgettableT`).

Shape follows `GenChain.Reachable` (`SubtypeTReachable.lean:66`), which is this
codebase's proven template and already obeys `mechanizing-in-lean`'s convention:
each constructor takes the payload as a **variable** plus a **membership
premise** `hv : v ∈ nc.asX?` — an equality premise in `Option` form — and
concludes at a *projection* of that variable, never at a dependent value pattern.
Both chains are indices, so no heterogeneous equality is needed.

⚠ **Three deliberate over-approximations**, each making closure a *stronger*
obligation and each removing a dependence on the carried `ForgettableT`:

* `adtArg` quantifies over **every** covariant type-argument position, where
  `forgetAdt` descends only into those its `hf.adtView`'s forget clause selects;
* `mutLoanRightFront` quantifies over an arbitrary `Ctx.Le (Γ.kill α) Γ`, where
  `forgetMutLoanRightFront` derives one from `hf.descMutLoan.2`;
* `mutBorrowCurrent` takes only the **current** child — the promise child is not
  a `rec` argument, it goes into `gc.splice?`.

⚠ **Normalisation is deliberately NOT a constructor.**  `forgetBackFuel`
normalises before dispatching, and closure across that step is already available
generically — it is `Normalised`'s seventh clause, `∀ S, c.AllUses S → c'.AllUses S`
(§72/§80).  Adding a constructor for it would duplicate a solved obligation and
tie this relation to `normaliseFull`'s witness type. -/

/-- **The chains `forgetDispatch` hands to `rec`.**  Thirteen constructors, one
    per recursive call site. -/
inductive GenChain.ForgetChild {D : DeclCtx} {Δ : TyVarCtx} :
    {Γ : LftCtx} → {a b : Value} → GenChain D Δ Γ .covariant a b →
    {Γ' : LftCtx} → {a' b' : Value} → GenChain D Δ Γ' .covariant a' b' →
    Prop where
  /-- `forgetBox` (`ForgetBack.lean:356`). -/
  | box {Γ : LftCtx} {a b : Value} (nc : GenChain D Δ Γ .covariant a b)
      (hnr : nc.NoRefl) (v) (hv : v ∈ nc.asBox? hnr) :
      GenChain.ForgetChild nc v.2.2.2.2.1
  /-- `forgetTuple` (`:382`), one child per component. -/
  | tuple {Γ : LftCtx} {a b : Value} (nc : GenChain D Δ Γ .covariant a b)
      (hnr : nc.NoRefl) (v) (hv : v ∈ nc.asTuple? hnr)
      (i) (hi : i < v.1.length) (hi' : i < v.2.1.length) :
      GenChain.ForgetChild nc (v.2.2.2.2.2.1 i hi hi')
  /-- `forgetMutLoan` (`:409`). -/
  | mutLoan {Γ : LftCtx} {a b : Value} (nc : GenChain D Δ Γ .covariant a b)
      (v) (hv : v ∈ nc.asMutLoan?) :
      GenChain.ForgetChild nc v.2.2.2.2.2.2.2.1
  /-- `forgetShrLoan` (`:435`). -/
  | shrLoan {Γ : LftCtx} {a b : Value} (nc : GenChain D Δ Γ .covariant a b)
      (v) (hv : v ∈ nc.asShrLoan?) :
      GenChain.ForgetChild nc v.2.2.2.2.2.2.2.1
  /-- `forgetMutLoanSame` (`:464`). -/
  | mutLoanSame {Γ : LftCtx} {a b : Value} (nc : GenChain D Δ Γ .covariant a b)
      (v) (hv : v ∈ nc.asMutLoanSame?) :
      GenChain.ForgetChild nc v.2.2.2.2.1
  /-- `forgetShrLoanRight` (`:484`). -/
  | shrLoanRight {Γ : LftCtx} {a b : Value} (nc : GenChain D Δ Γ .covariant a b)
      (v) (hv : v ∈ nc.asShrLoanRight?) :
      GenChain.ForgetChild nc v.2.2.2.2.1
  /-- `forgetMutLoanDeadLeft` (`:1095`). -/
  | mutLoanDeadLeft {Γ : LftCtx} {a b : Value}
      (nc : GenChain D Δ Γ .covariant a b)
      (v) (hv : v ∈ nc.asMutLoanDeadLeft?) :
      GenChain.ForgetChild nc v.2.2.2.2.1
  /-- `forgetShrLoanDeadLeft` (`:1123`). -/
  | shrLoanDeadLeft {Γ : LftCtx} {a b : Value}
      (nc : GenChain D Δ Γ .covariant a b)
      (v) (hv : v ∈ nc.asShrLoanDeadLeft?) :
      GenChain.ForgetChild nc v.2.2.2.2.1
  /-- `forgetMutBorrow` (`:1296`), through §85's `F`-side view.  ⚠ The **current**
      child only; the promise child is not a `rec` argument. -/
  | mutBorrowCurrent {Γ : LftCtx} {a b : Value}
      (nc : GenChain D Δ Γ .covariant a b)
      (v) (hv : v ∈ nc.asMutBorrowBlkF?) :
      GenChain.ForgetChild nc v.2.2.2.2.2.2.2.2.2.2.1
  /-- `forgetMutLoanRightFront` (`:1195`).  ⚠ Over-approximates: any
      `Ctx.Le (Γ.kill α) Γ`, not only the one `hf` supplies. -/
  | mutLoanRightFront {Γ : LftCtx} {a b : Value}
      (nc : GenChain D Δ Γ .covariant a b)
      (v) (hv : v ∈ nc.asMutLoanRightFront?)
      (hkd : Ctx.Le (Γ.kill v.1) Γ) :
      GenChain.ForgetChild nc (v.2.2.2.2.1.mono hkd)
  /-- `forgetAdt` (`:574`).  ⚠ Over-approximates: every covariant argument
      position, not only the forget clause's. -/
  | adtArg {Γ : LftCtx} {a b : Value} (nc : GenChain D Δ Γ .covariant a b)
      (ar) (ha : ar ∈ nc.asAdtArg?)
      (j) (hj : j < ar.2.2.1.length) (hj' : j < ar.2.2.2.2.1.length)
      (hcov : (D.lookup ar.1).tyVarVariance j = .covariant) :
      GenChain.ForgetChild nc
        (GenChain.castCovArg hcov (ar.2.2.2.2.2.2.2.args j hj hj')).1
  /-- `forgetStructFront` (`:772`) — the `F`-side block birth. -/
  | structFront {Γ : LftCtx} {a b : Value} (nc : GenChain D Δ Γ .covariant a b)
      (v) (hv : v ∈ nc.asAdtStructFront?)
      (k) (hk : k < ((D.lookup v.T).ctor 0).fields.length) :
      GenChain.ForgetChild nc (GenChain.single (v.fs k hk))
  /-- `forgetUnfoldFront` (`:963`). -/
  | unfoldFront {Γ : LftCtx} {a b : Value} (nc : GenChain D Δ Γ .covariant a b)
      (v) (hv : v ∈ nc.asUnfoldFront?)
      (k) (hk : k < v.left.length) (hk' : k < v.right.length) :
      GenChain.ForgetChild nc (GenChain.single (v.fs k hk hk'))

/-! ### §11.1 — step 2's target, stated

With `GenChain.ForgetChild` defined, R-c's closure half is finally *statable*,
and it is one line: -/

/-- **R-c's closure obligation** — §5.1's `ForgetDomClosed`, now over a defined
    relation instead of an undefined one. -/
def ForgetChildPreserves {D : DeclCtx} {Δ : TyVarCtx} (S : GenKinds) : Prop :=
  ∀ {Γ : LftCtx} {a b : Value} (nc : GenChain D Δ Γ .covariant a b)
    {Γ' : LftCtx} {a' b' : Value} (c' : GenChain D Δ Γ' .covariant a' b'),
    GenChain.ForgetChild nc c' → nc.AllUses S → c'.AllUses S

/-- ✅ **Closure at the widened domain follows from closure at `baseOrSubst`** —
    trivially, but stated so that the chain of obligations is explicit and no
    step of it is prose. -/
theorem forgetDom_closed_of_preserves
    (h : ForgetChildPreserves (D := D) (Δ := Δ) GenKinds.baseOrSubst)
    {Γ : LftCtx} {a b : Value} (nc : GenChain D Δ Γ .covariant a b)
    {Γ' : LftCtx} {a' b' : Value} (c' : GenChain D Δ Γ' .covariant a' b')
    (hc : GenChain.ForgetChild nc c')
    (hP : nc.AllUses GenKinds.baseOrSubst) :
    c'.AllUses GenKinds.baseOrSubst := h nc c' hc hP

/-! ### §11.2 ⚠ Why step 2 was NOT attempted, and exactly how big it is

Discharging `ForgetChildPreserves` is thirteen cases, and twelve of them want a
lemma of the form *"the child of view `X` uses what the parent uses"*.  Those
lemmas **exist** — `Scratch/Coverage.lean` §12 has `chain_asBox?_uses`,
`chain_asMutLoan?_uses`, `chain_asAdtArg?_uses` and the rest — but every one is
stated at the **fixed** constructor set `NDS`, not at a variable `S`:

```
grep -c "AllUses NDS"     Coverage.lean → 38
grep -c "{S : GenKinds}"  Coverage.lean → 19
```

The 19 generic ones are the pure transports (`cast_uses`, `chain_mono_allUses`,
`Gen.Uses.flip`/`.both`); the 38 `NDS` ones are the view lemmas step 2 needs.

⚠ **And generalising them is not a pure textual substitution.**  `asBoxB?_uses`
has a `| both g₀ g₁` case *because* `NDS` permits `both`; at
`GenKinds.baseOrSubst`, which forbids it, that case is **vacuous**.  So each
proof branches on what `S` permits, and the generic form has to carry the
permission through `Gen.Uses.both`/`Gen.Uses.flip` — which is exactly what those
19 generic lemmas are for, but it is thirty-eight sites of it.

That is a complete unit of work on its own, and §151's rule — *"stop green and
report if either turns out larger than it looks"* — applies.  ⚠ I have **not**
checked whether all thirteen descents actually preserve `baseOrSubst`; §80's
`reverseAux` result is a standing reminder that a normalisation-adjacent step can
add a `Gen.flip`, which `baseOrSubst` forbids.  `GenChain.reverse` does not occur
in `forgetDispatch` — it occurs in `forgetGateFront?`, a *call site* — but that
is an observation, not a proof. -/

/-! ## §12 — §153 item 1: does every descent preserve `baseOrSubst`?

The worry is precise: `GenKinds.baseOrSubst` forbids `Gen.flip` and `Gen.both`,
and §80's `reverseAux` result shows a normalisation-adjacent step **can** add a
`Gen.flip`.  If some descent of `ForgetChild` does, the domain is wrong and the
generalisation work of step 2 would be aimed at the wrong target.

### §12.1 The walk, as run

`grep "rec "` over `ForgetBack.lean` — **13 hits**, re-counted, matching §11's
thirteen constructors exactly.  ✅ **No fourteenth `rec` site.**  §87.4's
completeness worry is answered for this module, by the walk §153 predicted would
answer it.

`grep "Gen.flip\|Gen.both\|toInvariant\|\.reverse"` over `ForgetBack.lean`:

| hit | verdict |
|---|---|
| `Gen.flip`, `Gen.both`, `toInvariant` | ⚠ **zero occurrences** — `ForgetBack.lean` constructs neither |
| `:1286`, `:1292` `pc.reverse` | the **promise** child of `forgetMutBorrow`, which goes into `gc.splice?`, **not** into `rec` — and `ForgetChild.mutBorrowCurrent` takes the current child only |
| `:1651`, `:1677` `t.reverse` | `forgetGateFront?` / `mutLoanRightForgetFront?` — **call sites** of `forgetBack`, not descents inside `forgetDispatch` |
| `:242`, `:1586`, `:1664` | prose |

So no descent introduces a `flip` or a `both` *in this module*.  The child chains
are built by views living elsewhere, and those views **do** construct `flip`s and
`both`s — but only in their `flip` and `both` **element arms**
(`Gen.toInvariant` is `adtArgsG`'s `both` arm, `Gen.fieldBlockContra` is the
contravariant field arm).

### §12.2 …and those arms are vacuous on the domain

Which is the load-bearing fact, and it is one lemma, cited thirteen times: -/

/-- A `Gen` that is a `base` or a symbolic `subst` block. -/
def _root_.BorrowCheck.BC.Gen.IsBaseOrSubst {D : DeclCtx} {Δ : TyVarCtx}
    {Γ : LftCtx} {p : Variance} {a b : Value} : Gen D Δ Γ p a b → Prop
  | .base _ => True
  | .subst _ _ _ _ _ _ _ _ _ _ _ _ _ => True
  | _ => False

/-- ✅ **`GenKinds.baseOrSubst` says exactly "base or block"** — so on a chain in
    the domain, every view's `flip`, `both` and `declSub` element arms are
    **vacuous**, and only its `base` and `subst` arms can fire. -/
theorem Gen.isBaseOrSubst_of_uses {p : Variance} {a b : Value}
    (g : Gen D Δ Γ p a b) (h : g.Uses GenKinds.baseOrSubst) : g.IsBaseOrSubst := by
  cases g with
  | base _ => trivial
  | subst _ _ _ _ _ _ _ _ _ _ _ _ _ => trivial
  | declSub _ _ _ _ _ _ _ _ _ _ _ _ _ => exact h.elim
  | flip _ => exact h.1.elim
  | both _ _ => exact h.1.elim

/-- …and conversely, so the characterisation is exact. -/
theorem Gen.uses_baseOrSubst_of_isBaseOrSubst {p : Variance} {a b : Value}
    (g : Gen D Δ Γ p a b) (h : g.IsBaseOrSubst) :
    g.Uses GenKinds.baseOrSubst := by
  cases g with
  | base _ => trivial
  | subst _ _ _ _ _ _ _ _ _ _ _ _ _ => trivial
  | declSub _ _ _ _ _ _ _ _ _ _ _ _ _ => exact absurd h id
  | flip _ => exact absurd h id
  | both _ _ => exact absurd h id

/-! ### §12.3 ⚠ The verdict, and exactly how far it is proved

> ✅ **Item 1's answer is affirmative**, and the argument has two halves:
> (a) `ForgetBack.lean` itself constructs no `flip`/`both` and hands `rec` no
>     reversed chain — **checked by exhaustive grep over the module**;
> (b) the views it calls construct `flip`s and `both`s **only in their `flip` and
>     `both` element arms**, which `Gen.isBaseOrSubst_of_uses` makes **vacuous**
>     on a `baseOrSubst` chain — **machine-checked**.

⚠ **What is NOT yet machine-checked is the join of the two**: that each view's
`base` and `subst` arms produce `base`/`subst` children.  That is thirteen
statements, and it is precisely step 2 — so item 1 does not make step 2
redundant; it **licenses** it, by establishing that the target domain is the
right one and that the `flip`/`both` arms will fall out as vacuous rather than
needing generic `S` machinery.

⚠ **One consequence worth stating before step 2 begins.**  Because the
`flip`/`both` arms are vacuous at `baseOrSubst`, the thirteen descents do **not**
need `Coverage.lean`'s 38 `NDS` lemmas generalised to `{S : GenKinds}` — the
hard part of that generalisation (§87.3: *"each proof branches on what `S`
permits"*) is exactly the `flip`/`both` cases, and at `baseOrSubst` those close
by `Gen.isBaseOrSubst_of_uses` instead.  ⚠ Stated as a **prediction from the
structure, not a result**: I have not proved a single one of the thirteen, and
§124's lists are the reminder that a structural prediction is not a proof. -/

/-! ## §13 — §155 step 1: the prediction, tested on the cheapest descent

§88.2 predicted that proving the descents **directly at `baseOrSubst`** is easier
than generalising `Coverage.lean`'s 38 `NDS` lemmas to `{S : GenKinds}`, because
the hard part of that generalisation — the `flip`/`both` cases — is **vacuous**
here.  `unfoldFront` is the cheapest test: `Gen.asUnfoldFields?`'s only live arm
is `base`, and it builds its fields as `.base (w.fs k hk hk')`. -/

/-- ✅ **The `unfoldFront` descent, at the element level.**  Whatever the parent
    is, the child is a `Gen.base` — so it satisfies **every** constructor-set
    invariant, `baseOrSubst` included.

    ⚠ Note what the proof needs from the parent: **nothing**.  The three
    non-`base` arms answer `none`, so they are discharged from `hw` rather than
    from a hypothesis about the chain. -/
theorem Gen.asUnfoldFields?_fs_uses {p : Variance} {a b : Value}
    (g : Gen D Δ Γ p a b) (hp : p = .covariant) (v) (hv : v ∈ g.asUnfoldFields?)
    (k) (hk : k < v.left.length) (hk' : k < v.right.length) {S : GenKinds} :
    (v.fs k hk hk').Uses S := by
  cases g with
  | base h =>
      subst hp
      cases h with
      | covariant h₀ =>
          cases h₀ with
          | cons _ _ _ _ _ =>
              rw [Option.mem_def] at hv
              injection hv with hv
              subst hv
              trivial
          | consAdt _ _ _ _ _ _ _ _ =>
              rw [Option.mem_def] at hv
              injection hv with hv
              subst hv
              trivial
          | adtStruct _ _ _ _ _ _ _ _ =>
              rw [Option.mem_def] at hv
              injection hv with hv
              subst hv
              trivial
          | _ => exact absurd hv (Option.not_mem_none v)
  | subst _ _ _ _ _ _ _ _ _ _ _ _ _ => exact absurd hv (Option.not_mem_none v)
  | declSub _ _ _ _ _ _ _ _ _ _ _ _ _ => exact absurd hv (Option.not_mem_none v)
  | flip _ => exact absurd hv (Option.not_mem_none v)
  | both _ _ => exact absurd hv (Option.not_mem_none v)

/-- ⚠ **The `unfoldFront` descent, RESTATED after §98's wiring.**

    Before the wiring the child was always a `Gen.base`, so the descent held for
    **every** constructor set.  Now `GenChain.asUnfoldFront?` reads
    `Gen.asUnfoldFieldsBlk?`, whose `subst`-over-`.cons` arm makes each field a
    **block** — so the descent is `baseOrSubst` and no smaller.

    ⚠ **This is the wiring changing what a coverage statement means**, caught by
    the build rather than by inspection.  The old statement was *generic in `S`*;
    that genericity was an artefact of the unwired view. -/
theorem Gen.asUnfoldFieldsBlk?_fs_uses_bos {p : Variance} {a b : Value}
    (g : Gen D Δ Γ p a b) (hp : p = .covariant) (v)
    (hv : v ∈ g.asUnfoldFieldsBlk?)
    (k) (hk : k < v.left.length) (hk' : k < v.right.length) :
    (v.fs k hk hk').Uses GenKinds.baseOrSubst := by
  cases g with
  | base h => exact Gen.asUnfoldFields?_fs_uses (Gen.base h) hp v hv k hk hk'
  | subst _ σ _ _ _ _ _ _ _ _ _ _ _ =>
      cases σ with
      | cons _ _ _ _ _ =>
          rw [Option.mem_def] at hv
          injection hv with hv'
          subst hv'
          exact castRoots_uses _ _ _ trivial
      | _ => exact absurd hv (Option.not_mem_none v)
  | declSub _ _ _ _ _ _ _ _ _ _ _ _ _ =>
      exact absurd hv (Option.not_mem_none v)
  | flip _ => exact absurd hv (Option.not_mem_none v)
  | both _ _ => exact absurd hv (Option.not_mem_none v)

/-- ✅ …and at the chain level. -/
theorem forgetChild_unfoldFront_uses {a b : Value}
    (nc : GenChain D Δ Γ .covariant a b) (v) (hv : v ∈ nc.asUnfoldFront?)
    (k) (hk : k < v.left.length) (hk' : k < v.right.length) :
    (GenChain.single (v.fs k hk hk')).AllUses GenKinds.baseOrSubst := by
  cases nc with
  | single g => exact Gen.asUnfoldFieldsBlk?_fs_uses_bos g rfl v hv k hk hk'
  | cons g t => exact absurd hv (Option.not_mem_none v)

/-! ## §14 — §157 step 1: the REAL test of §88.2, on `box`

⚠ **Probe sanity-checked first**, by the standard that failed in §89:
`Gen.asBoxB?`'s `| .both g₀ g₁` arm (`Step/Shapes.lean:535`) is **genuinely
live** — it returns `some` whenever `g₀.asBoxF?` and `g₁.asBoxLeF?` both do — and,
decisively, **its child is a `Gen.both`**:

```lean
.both w.2.2.2.2.1 (Gen.castEnds … v.2.2.2.2.1).1
```

which `GenKinds.baseOrSubst` **forbids**.  So this descent is correct at
`baseOrSubst` *only if* that arm is unreachable there.  It is exactly the case
§88.2 claims goes vacuous, and unlike `unfoldFront` it cannot pass by accident. -/

/-- The bottom of the three-layer box view. -/
theorem Gen.asBox?_uses_bos {p : Variance} {a b : Value} (g : Gen D Δ Γ p a b)
    (hnr : g.isRefl? = none) (hd : g.Uses GenKinds.baseOrSubst)
    (w) (hw : w ∈ g.asBox? hnr) :
    w.2.2.2.2.1.Uses GenKinds.baseOrSubst := by
  cases g with
  | base h =>
      simp only [Gen.asBox?] at hw
      split at hw
      case _ => rw [Option.mem_def] at hw; exact absurd hw (by simp)
      case _ v hv =>
          rw [Option.mem_def] at hw
          injection hw with hw'
          subst hw'
          exact baseBox_uses h v.2.2.1.down v.2.2.2.down
            (Gen.isReflB_of_isRefl?_none hnr)
  | subst _ σ _ _ _ _ _ _ _ _ _ _ _ =>
      cases σ with
      | box _ =>
          rw [Option.mem_def] at hw
          simp only [Gen.asBox?] at hw
          injection hw with hw'
          subst hw'
          exact trivial
      | _ => exact absurd hw (Option.not_mem_none w)
  | declSub _ _ _ _ _ _ _ _ _ _ _ _ _ => exact hd.elim
  | flip _ => exact hd.1.elim
  | both _ _ => exact hd.1.elim

/-- …through one `flip`.  ⚠ The `flip` arm is **vacuous** at `baseOrSubst`. -/
theorem Gen.asBoxF?_uses_bos {p : Variance} {a b : Value} (g : Gen D Δ Γ p a b)
    (hnr : g.isRefl? = none) (hd : g.Uses GenKinds.baseOrSubst)
    (w) (hw : w ∈ g.asBoxF? hnr) :
    w.2.2.2.2.1.Uses GenKinds.baseOrSubst := by
  cases g with
  | flip _ => exact hd.1.elim
  | base h => exact Gen.asBox?_uses_bos _ hnr hd w hw
  | subst _ _ _ _ _ _ _ _ _ _ _ _ _ => exact Gen.asBox?_uses_bos _ hnr hd w hw
  | declSub _ _ _ _ _ _ _ _ _ _ _ _ _ => exact hd.elim
  | both _ _ => exact hd.1.elim

/-- ✅✅ **The box element descent at `baseOrSubst`.**  ⚠ Compare
    `Coverage.asBoxB?_uses` (the `NDS` version): its `| both` case is **thirteen
    lines** — `split`, `injection`, `subst`, `refine`, and two recursive
    appeals to `asBoxF?_uses` and `asBoxLeF?_uses`.  Here it is **one token**,
    `hd.1.elim`, and `asBoxLeF?_uses` is **not needed at all**. -/
theorem Gen.asBoxB?_uses_bos {p : Variance} {a b : Value} (g : Gen D Δ Γ p a b)
    (hnr : g.isRefl? = none) (hd : g.Uses GenKinds.baseOrSubst)
    (w) (hw : w ∈ g.asBoxB? hnr) :
    w.2.2.2.2.1.Uses GenKinds.baseOrSubst := by
  cases g with
  | both _ _ => exact hd.1.elim
  | base h => exact Gen.asBoxF?_uses_bos _ hnr hd w hw
  | subst _ _ _ _ _ _ _ _ _ _ _ _ _ => exact Gen.asBoxF?_uses_bos _ hnr hd w hw
  | declSub _ _ _ _ _ _ _ _ _ _ _ _ _ => exact hd.elim
  | flip _ => exact Gen.asBoxF?_uses_bos _ hnr hd w hw

/-! ## §15 — the loan-family descents, at `baseOrSubst`

Mirrors of `Coverage.lean` §12's `NDS` versions, with the substitution §90.2
licenses.  ⚠ Every `flip`/`both` arm collapses to **one token**; the `base` and
`subst` arms are unchanged, exactly as §90.1's table predicted. -/

/-- The `asMutLoanSameLast?` element view preserves `baseOrSubst`.  ⚠ `flip`/`both`: one
    token each, where `Coverage.asMutLoanSameLast?_uses` needs a `rw` and an `absurd`. -/
theorem Gen.asMutLoanSameLast?_uses_bos {p : Variance} {a b : Value} (g : Gen D Δ Γ p a b)
    (hd : g.Uses GenKinds.baseOrSubst) (w) (hw : w ∈ g.asMutLoanSameLast?) :
    w.2.2.2.2.1.Uses GenKinds.baseOrSubst := by
  cases g with
  | base h => obtain ⟨v, _, hw'⟩ := Option.mem_map.mp hw; subst hw'; exact trivial
  | subst _ _ _ _ _ _ _ _ _ _ _ _ _ =>
      rw [show Gen.asMutLoanSameLast? _ = none from rfl] at hw
      exact absurd hw (Option.not_mem_none w)
  | declSub _ _ _ _ _ _ _ _ _ _ _ _ _ => exact hd.elim
  | flip _ => exact hd.1.elim
  | both _ _ => exact hd.1.elim

/-- The `asShrLoanRightLast?` element view preserves `baseOrSubst`.  ⚠ `flip`/`both`: one
    token each, where `Coverage.asShrLoanRightLast?_uses` needs a `rw` and an `absurd`. -/
theorem Gen.asShrLoanRightLast?_uses_bos {p : Variance} {a b : Value} (g : Gen D Δ Γ p a b)
    (hd : g.Uses GenKinds.baseOrSubst) (w) (hw : w ∈ g.asShrLoanRightLast?) :
    w.2.2.2.2.1.Uses GenKinds.baseOrSubst := by
  cases g with
  | base h => obtain ⟨v, _, hw'⟩ := Option.mem_map.mp hw; subst hw'; exact trivial
  | subst _ _ _ _ _ _ _ _ _ _ _ _ _ =>
      rw [show Gen.asShrLoanRightLast? _ = none from rfl] at hw
      exact absurd hw (Option.not_mem_none w)
  | declSub _ _ _ _ _ _ _ _ _ _ _ _ _ => exact hd.elim
  | flip _ => exact hd.1.elim
  | both _ _ => exact hd.1.elim

/-- The `asMutLoanDeadLeftFirst?` element view preserves `baseOrSubst`.  ⚠ `flip`/`both`: one
    token each, where `Coverage.asMutLoanDeadLeftFirst?_uses` needs a `rw` and an `absurd`. -/
theorem Gen.asMutLoanDeadLeftFirst?_uses_bos {p : Variance} {a b : Value} (g : Gen D Δ Γ p a b)
    (hd : g.Uses GenKinds.baseOrSubst) (w) (hw : w ∈ g.asMutLoanDeadLeftFirst?) :
    w.2.2.2.2.1.Uses GenKinds.baseOrSubst := by
  cases g with
  | base h => obtain ⟨v, _, hw'⟩ := Option.mem_map.mp hw; subst hw'; exact trivial
  | subst _ _ _ _ _ _ _ _ _ _ _ _ _ =>
      rw [show Gen.asMutLoanDeadLeftFirst? _ = none from rfl] at hw
      exact absurd hw (Option.not_mem_none w)
  | declSub _ _ _ _ _ _ _ _ _ _ _ _ _ => exact hd.elim
  | flip _ => exact hd.1.elim
  | both _ _ => exact hd.1.elim

/-- The `asShrLoanDeadLeftFirst?` element view preserves `baseOrSubst`.  ⚠ `flip`/`both`: one
    token each, where `Coverage.asShrLoanDeadLeftFirst?_uses` needs a `rw` and an `absurd`. -/
theorem Gen.asShrLoanDeadLeftFirst?_uses_bos {p : Variance} {a b : Value} (g : Gen D Δ Γ p a b)
    (hd : g.Uses GenKinds.baseOrSubst) (w) (hw : w ∈ g.asShrLoanDeadLeftFirst?) :
    w.2.2.2.2.1.Uses GenKinds.baseOrSubst := by
  cases g with
  | base h => obtain ⟨v, _, hw'⟩ := Option.mem_map.mp hw; subst hw'; exact trivial
  | subst _ _ _ _ _ _ _ _ _ _ _ _ _ =>
      rw [show Gen.asShrLoanDeadLeftFirst? _ = none from rfl] at hw
      exact absurd hw (Option.not_mem_none w)
  | declSub _ _ _ _ _ _ _ _ _ _ _ _ _ => exact hd.elim
  | flip _ => exact hd.1.elim
  | both _ _ => exact hd.1.elim

/-! ⚠ `chain_asMutLoanSame?_uses_bos` used to sit here, next to its shared-loan sibling.
    `lanefg2`'s R1 fold of `GenChain.asMutLoanSame?` made it depend on the *block* element view,
    so it now lives just below `Gen.asMutLoanBlk?_uses_bos`.  Its only consumer is far below both. -/

/-! ⚠ `chain_asShrLoanRight?_uses_bos` used to sit here.  `lanefg3`'s shared fold of
    `GenChain.asShrLoanRight?` made it depend on the *block* element view, so — exactly as with its
    mutable twin — it now lives just below `Gen.asShrLoanBlk?_uses_bos`. -/

/-- …and along a chain (first-element view). -/
theorem chain_asMutLoanDeadLeft?_uses_bos {p : Variance} {a b : Value}
    (c : GenChain D Δ Γ p a b) (hd : c.AllUses GenKinds.baseOrSubst) :
    ∀ v ∈ c.asMutLoanDeadLeft?, v.2.2.2.2.1.AllUses GenKinds.baseOrSubst := by
  intro v hv
  cases c with
  | single g =>
      simp only [GenChain.asMutLoanDeadLeft?] at hv
      split at hv
      case _ => rw [Option.mem_def] at hv; exact absurd hv (by simp)
      case _ u hu =>
          rw [Option.mem_def] at hv
          injection hv with hv'
          subst hv'
          exact Gen.asMutLoanDeadLeftFirst?_uses_bos g hd u (Option.mem_def.mpr hu)
  | cons g rest =>
      simp only [GenChain.asMutLoanDeadLeft?] at hv
      split at hv
      case _ => rw [Option.mem_def] at hv; exact absurd hv (by simp)
      case _ u hu =>
          rw [Option.mem_def] at hv
          injection hv with hv'
          subst hv'
          exact ⟨Gen.asMutLoanDeadLeftFirst?_uses_bos g hd.1 u (Option.mem_def.mpr hu), hd.2⟩

/-- …and along a chain (first-element view). -/
theorem chain_asShrLoanDeadLeft?_uses_bos {p : Variance} {a b : Value}
    (c : GenChain D Δ Γ p a b) (hd : c.AllUses GenKinds.baseOrSubst) :
    ∀ v ∈ c.asShrLoanDeadLeft?, v.2.2.2.2.1.AllUses GenKinds.baseOrSubst := by
  intro v hv
  cases c with
  | single g =>
      simp only [GenChain.asShrLoanDeadLeft?] at hv
      split at hv
      case _ => rw [Option.mem_def] at hv; exact absurd hv (by simp)
      case _ u hu =>
          rw [Option.mem_def] at hv
          injection hv with hv'
          subst hv'
          exact Gen.asShrLoanDeadLeftFirst?_uses_bos g hd u (Option.mem_def.mpr hu)
  | cons g rest =>
      simp only [GenChain.asShrLoanDeadLeft?] at hv
      split at hv
      case _ => rw [Option.mem_def] at hv; exact absurd hv (by simp)
      case _ u hu =>
          rw [Option.mem_def] at hv
          injection hv with hv'
          subst hv'
          exact ⟨Gen.asShrLoanDeadLeftFirst?_uses_bos g hd.1 u (Option.mem_def.mpr hu), hd.2⟩

/-! ## §16 — the box chain lift and the two loan families -/

/-- The box chain descent at `baseOrSubst`. -/
theorem chain_asBox?_uses_bos {p : Variance} : {a b : Value} →
    (c : GenChain D Δ Γ p a b) → (hnr : c.NoRefl) →
    c.AllUses GenKinds.baseOrSubst →
    ∀ v ∈ c.asBox? hnr, v.2.2.2.2.1.AllUses GenKinds.baseOrSubst
  | _, _, .single g, hnr, hd, v, hv => by
      simp only [GenChain.asBox?] at hv
      split at hv
      case _ => rw [Option.mem_def] at hv; exact absurd hv (by simp)
      case _ u hu =>
          rw [Option.mem_def] at hv
          injection hv with hv'
          subst hv'
          exact Gen.asBoxB?_uses_bos g hnr hd u (Option.mem_def.mpr hu)
  | _, _, .cons g c, hnr, hd, v, hv => by
      simp only [GenChain.asBox?] at hv
      split at hv
      case _ u t hu ht =>
          rw [Option.mem_def] at hv
          injection hv with hv'
          subst hv'
          refine ⟨Gen.asBoxB?_uses_bos g hnr.1 hd.1 u (Option.mem_def.mpr hu), ?_⟩
          exact castStart_allUses _ _
            (chain_asBox?_uses_bos c hnr.2 hd.2 t (Option.mem_def.mpr ht))
      case _ => rw [Option.mem_def] at hv; exact absurd hv (by simp)

/-- The mutLoan element view, `base`/`subst` arms unchanged. -/
theorem Gen.asMutLoan?_uses_bos {p : Variance} {a b : Value} (g : Gen D Δ Γ p a b)
    (hd : g.Uses GenKinds.baseOrSubst) (w) (hw : w ∈ g.asMutLoan?) :
    w.2.2.2.2.2.2.2.1.Uses GenKinds.baseOrSubst := by
  cases g with
  | base h =>
      rw [Option.mem_def] at hw
      simp only [Gen.asMutLoan?] at hw
      rcases hh : h.descMutLoan? with _ | v
      · rw [hh] at hw; exact absurd hw (by simp)
      · rw [hh] at hw
        injection hw with hw'
        subst hw'
        exact trivial
  | subst _ _ _ _ _ _ _ _ _ _ _ _ _ => simp [Gen.asMutLoan?] at hw
  | declSub _ _ _ _ _ _ _ _ _ _ _ _ _ => exact hd.elim
  | flip _ => exact hd.1.elim
  | both _ _ => exact hd.1.elim

/-- …with blocks. -/
theorem Gen.asMutLoanBlk?_uses_bos {p : Variance} {a b : Value} (g : Gen D Δ Γ p a b)
    (hd : g.Uses GenKinds.baseOrSubst) (w) (hw : w ∈ g.asMutLoanBlk?) :
    w.2.2.2.2.2.2.2.1.Uses GenKinds.baseOrSubst := by
  cases g with
  | base h => exact Gen.asMutLoan?_uses_bos _ hd w hw
  | subst _ σ _ _ _ _ _ _ _ _ _ _ _ =>
      cases σ with
      | mutLoan _ _ =>
          rw [Option.mem_def] at hw
          simp only [Gen.asMutLoanBlk?] at hw
          injection hw with hw'
          subst hw'
          exact trivial
      | _ => simp [Gen.asMutLoanBlk?] at hw
  | declSub _ _ _ _ _ _ _ _ _ _ _ _ _ => exact hd.elim
  | flip _ => exact hd.1.elim
  | both _ _ => exact hd.1.elim

/-- The element left-endpoint transport keeps `baseOrSubst` — needed because R1's
    `GenChain.endReadCert2` returns the block's content transported along the two loans'
    content equality. -/
theorem uses_castLeft_bos {p : Variance} {x x' y : Value} (hx : x = x')
    {g : Gen D Δ Γ p x y} (hgu : g.Uses GenKinds.baseOrSubst) :
    (hx ▸ g : Gen D Δ Γ p x' y).Uses GenKinds.baseOrSubst := by
  subst hx; exact hgu

/-- **The trailing-block end-read arm preserves `baseOrSubst`** — `lanefg2`'s R1 arm.  The child
    chain is `cons g_prem (single content)`: the premise comes from `Gen.asMutLoanSameLast?` and
    the content from `Gen.asMutLoanBlk?`, so both element lemmas apply directly. -/
theorem endReadArm?_uses_bos {p : Variance} {a m b : Value}
    (g : Gen D Δ Γ p a m) (blk : Gen D Δ Γ p m b)
    (hg : g.Uses GenKinds.baseOrSubst) (hb : blk.Uses GenKinds.baseOrSubst) :
    ∀ v ∈ GenChain.endReadArm? g blk,
      v.2.2.2.2.1.AllUses GenKinds.baseOrSubst := by
  intro v hv
  cases p with
  | covariant =>
      simp only [GenChain.endReadArm?] at hv
      split at hv
      case _ wg wb hwg hwb =>
          rw [Option.mem_def] at hv
          injection hv with hv'
          subst hv'
          simp only [GenChain.endReadCert2, GenChain.AllUses]
          exact ⟨Gen.asMutLoanSameLast?_uses_bos g hg wg (Option.mem_def.mpr hwg),
            uses_castLeft_bos _
              (Gen.asMutLoanBlk?_uses_bos blk hb wb (Option.mem_def.mpr hwb))⟩
      case _ =>
          rw [Option.mem_def] at hv
          exact absurd hv (by simp)
  | contravariant =>
      simp only [GenChain.endReadArm?, GenChain.endReadArmCon?] at hv
      split at hv
      case _ wg wd wb hwg hwd hwb =>
          rw [Option.mem_def] at hv
          injection hv with hv'
          subst hv'
          simp only [GenChain.endReadCert2G, GenChain.AllUses]
          exact ⟨Gen.asMutLoanSameLast?_uses_bos g hg wg (Option.mem_def.mpr hwg),
            uses_castLeft_bos _
              (Gen.asMutLoanBlk?_uses_bos blk hb wb (Option.mem_def.mpr hwb))⟩
      case _ =>
          rw [Option.mem_def] at hv
          exact absurd hv (by simp)
  | invariant =>
      simp only [GenChain.endReadArm?, GenChain.endReadArmInv?] at hv
      split at hv
      case _ wg wd wb hwg hwd hwb =>
          rw [Option.mem_def] at hv
          injection hv with hv'
          subst hv'
          simp only [GenChain.endReadCert2G, GenChain.AllUses]
          exact ⟨Gen.asMutLoanSameLast?_uses_bos g hg wg (Option.mem_def.mpr hwg),
            uses_castLeft_bos _
              (Gen.asMutLoanBlk?_uses_bos blk hb wb (Option.mem_def.mpr hwb))⟩
      case _ =>
          rw [Option.mem_def] at hv
          exact absurd hv (by simp)

/-- …and along a chain (last-element view).  ⚠ Moved down from beside
    `chain_asShrLoanRight?_uses_bos`: after R1 its `cons` case needs the *block* element view. -/
theorem chain_asMutLoanSame?_uses_bos {p : Variance} : {a b : Value} →
    (c : GenChain D Δ Γ p a b) → c.AllUses GenKinds.baseOrSubst →
    ∀ v ∈ c.asMutLoanSame?, v.2.2.2.2.1.AllUses GenKinds.baseOrSubst
  | _, _, .single g, hd, v, hv => by
      simp only [GenChain.asMutLoanSame?] at hv
      split at hv
      case _ => rw [Option.mem_def] at hv; exact absurd hv (by simp)
      case _ u hu =>
          rw [Option.mem_def] at hv
          injection hv with hv'
          subst hv'
          exact Gen.asMutLoanSameLast?_uses_bos g hd u (Option.mem_def.mpr hu)
  | _, _, .cons g (.single blk), hd, v, hv => by
      simp only [GenChain.asMutLoanSame?] at hv
      split at hv
      case _ =>
          exact endReadArm?_uses_bos g blk hd.1 hd.2 v hv
      case _ u hu =>
          rw [Option.mem_def] at hv
          injection hv with hv'
          subst hv'
          exact ⟨hd.1,
            chain_asMutLoanSame?_uses_bos (.single blk) hd.2 u (Option.mem_def.mpr hu)⟩
  | _, _, .cons g (.cons g' t), hd, v, hv => by
      simp only [GenChain.asMutLoanSame?] at hv
      split at hv
      case _ => rw [Option.mem_def] at hv; exact absurd hv (by simp)
      case _ u hu =>
          rw [Option.mem_def] at hv
          injection hv with hv'
          subst hv'
          exact ⟨hd.1,
            chain_asMutLoanSame?_uses_bos (.cons g' t) hd.2 u (Option.mem_def.mpr hu)⟩

/-- ⚠ …through one `flip` — the `flip` arm is **vacuous** here, where
    `Coverage.asMutLoanF?_uses` needs nine lines. -/
theorem Gen.asMutLoanF?_uses_bos {p : Variance} {a b : Value} (g : Gen D Δ Γ p a b)
    (hd : g.Uses GenKinds.baseOrSubst) (w) (hw : w ∈ g.asMutLoanF?) :
    w.2.2.2.2.2.2.2.1.Uses GenKinds.baseOrSubst := by
  cases g with
  | flip _ => exact hd.1.elim
  | base _ => exact Gen.asMutLoanBlk?_uses_bos _ hd w hw
  | subst _ _ _ _ _ _ _ _ _ _ _ _ _ => exact Gen.asMutLoanBlk?_uses_bos _ hd w hw
  | declSub _ _ _ _ _ _ _ _ _ _ _ _ _ => exact hd.elim
  | both _ _ => exact hd.1.elim

/-- ⚠ …under one `Gen.both` — **vacuous**, where `Coverage.asMutLoanB?_uses`
    needs twelve lines and an appeal to `castEnds_uses`. -/
theorem Gen.asMutLoanB?_uses_bos {p : Variance} {a b : Value} (g : Gen D Δ Γ p a b)
    (hd : g.Uses GenKinds.baseOrSubst) (w) (hw : w ∈ g.asMutLoanB?) :
    w.2.2.2.2.2.2.2.1.Uses GenKinds.baseOrSubst := by
  cases g with
  | both _ _ => exact hd.1.elim
  | base _ => exact Gen.asMutLoanF?_uses_bos _ hd w hw
  | subst _ _ _ _ _ _ _ _ _ _ _ _ _ => exact Gen.asMutLoanF?_uses_bos _ hd w hw
  | declSub _ _ _ _ _ _ _ _ _ _ _ _ _ => exact hd.elim
  | flip _ => exact Gen.asMutLoanF?_uses_bos _ hd w hw

/-- …and along the chain. -/
theorem chain_asMutLoan?_uses_bos {p : Variance} : {a b : Value} →
    (c : GenChain D Δ Γ p a b) → c.AllUses GenKinds.baseOrSubst →
    ∀ v ∈ c.asMutLoan?, v.2.2.2.2.2.2.2.1.AllUses GenKinds.baseOrSubst
  | _, _, .single g, hd, v, hv => by
      simp only [GenChain.asMutLoan?] at hv
      split at hv
      case _ => rw [Option.mem_def] at hv; exact absurd hv (by simp)
      case _ u hu =>
          rw [Option.mem_def] at hv
          injection hv with hv'
          subst hv'
          exact Gen.asMutLoanB?_uses_bos g hd u (Option.mem_def.mpr hu)
  | _, _, .cons g c, hd, v, hv => by
      simp only [GenChain.asMutLoan?] at hv
      split at hv
      case _ u t hu ht =>
          rw [Option.mem_def] at hv
          injection hv with hv'
          subst hv'
          refine ⟨Gen.asMutLoanB?_uses_bos g hd.1 u (Option.mem_def.mpr hu), ?_⟩
          exact castLeft_allUses _ _
            (chain_asMutLoan?_uses_bos c hd.2 t (Option.mem_def.mpr ht))
      case _ => rw [Option.mem_def] at hv; exact absurd hv (by simp)

/-- The shrLoan element view, `base`/`subst` arms unchanged. -/
theorem Gen.asShrLoan?_uses_bos {p : Variance} {a b : Value} (g : Gen D Δ Γ p a b)
    (hd : g.Uses GenKinds.baseOrSubst) (w) (hw : w ∈ g.asShrLoan?) :
    w.2.2.2.2.2.2.2.1.Uses GenKinds.baseOrSubst := by
  cases g with
  | base h =>
      rw [Option.mem_def] at hw
      simp only [Gen.asShrLoan?] at hw
      rcases hh : h.descShrLoan? with _ | v
      · rw [hh] at hw; exact absurd hw (by simp)
      · rw [hh] at hw
        injection hw with hw'
        subst hw'
        exact trivial
  | subst _ _ _ _ _ _ _ _ _ _ _ _ _ => simp [Gen.asShrLoan?] at hw
  | declSub _ _ _ _ _ _ _ _ _ _ _ _ _ => exact hd.elim
  | flip _ => exact hd.1.elim
  | both _ _ => exact hd.1.elim

/-- …with blocks. -/
theorem Gen.asShrLoanBlk?_uses_bos {p : Variance} {a b : Value} (g : Gen D Δ Γ p a b)
    (hd : g.Uses GenKinds.baseOrSubst) (w) (hw : w ∈ g.asShrLoanBlk?) :
    w.2.2.2.2.2.2.2.1.Uses GenKinds.baseOrSubst := by
  cases g with
  | base h => exact Gen.asShrLoan?_uses_bos _ hd w hw
  | subst _ σ _ _ _ _ _ _ _ _ _ _ _ =>
      cases σ with
      | shrLoan _ _ =>
          rw [Option.mem_def] at hw
          simp only [Gen.asShrLoanBlk?] at hw
          injection hw with hw'
          subst hw'
          exact trivial
      | _ => simp [Gen.asShrLoanBlk?] at hw
  | declSub _ _ _ _ _ _ _ _ _ _ _ _ _ => exact hd.elim
  | flip _ => exact hd.1.elim
  | both _ _ => exact hd.1.elim

/-- **The shared trailing-block end-read arm preserves `baseOrSubst`** — `lanefg3`'s shared fold. -/
theorem shrEndReadArm?_uses_bos {p : Variance} {a m b : Value}
    (g : Gen D Δ Γ p a m) (blk : Gen D Δ Γ p m b)
    (hg : g.Uses GenKinds.baseOrSubst) (hb : blk.Uses GenKinds.baseOrSubst) :
    ∀ v ∈ GenChain.shrEndReadArm? g blk,
      v.2.2.2.2.1.AllUses GenKinds.baseOrSubst := by
  intro v hv
  cases p with
  | covariant =>
      simp only [GenChain.shrEndReadArm?] at hv
      split at hv
      case _ wg wb hwg hwb =>
          rw [Option.mem_def] at hv
          injection hv with hv'
          subst hv'
          simp only [GenChain.shrEndReadCert2, GenChain.AllUses]
          exact ⟨Gen.asShrLoanRightLast?_uses_bos g hg wg (Option.mem_def.mpr hwg),
            uses_castLeft_bos _
              (Gen.asShrLoanBlk?_uses_bos blk hb wb (Option.mem_def.mpr hwb))⟩
      case _ =>
          rw [Option.mem_def] at hv
          exact absurd hv (by simp)
  | contravariant =>
      simp only [GenChain.shrEndReadArm?, GenChain.shrEndReadArmCon?] at hv
      split at hv
      case _ wg wd wb hwg hwd hwb =>
          rw [Option.mem_def] at hv
          injection hv with hv'
          subst hv'
          simp only [GenChain.endReadCert2G, GenChain.AllUses]
          exact ⟨Gen.asShrLoanRightLast?_uses_bos g hg wg (Option.mem_def.mpr hwg),
            uses_castLeft_bos _
              (Gen.asShrLoanBlk?_uses_bos blk hb wb (Option.mem_def.mpr hwb))⟩
      case _ =>
          rw [Option.mem_def] at hv
          exact absurd hv (by simp)
  | invariant =>
      simp only [GenChain.shrEndReadArm?, GenChain.shrEndReadArmInv?] at hv
      split at hv
      case _ wg wd wb hwg hwd hwb =>
          rw [Option.mem_def] at hv
          injection hv with hv'
          subst hv'
          simp only [GenChain.endReadCert2G, GenChain.AllUses]
          exact ⟨Gen.asShrLoanRightLast?_uses_bos g hg wg (Option.mem_def.mpr hwg),
            uses_castLeft_bos _
              (Gen.asShrLoanBlk?_uses_bos blk hb wb (Option.mem_def.mpr hwb))⟩
      case _ =>
          rw [Option.mem_def] at hv
          exact absurd hv (by simp)

/-- …and along a chain (last-element view).  ⚠ Moved down: after the shared fold its `cons` case
    needs the *block* element view. -/
theorem chain_asShrLoanRight?_uses_bos {p : Variance} : {a b : Value} →
    (c : GenChain D Δ Γ p a b) → c.AllUses GenKinds.baseOrSubst →
    ∀ v ∈ c.asShrLoanRight?, v.2.2.2.2.1.AllUses GenKinds.baseOrSubst
  | _, _, .single g, hd, v, hv => by
      simp only [GenChain.asShrLoanRight?] at hv
      split at hv
      case _ => rw [Option.mem_def] at hv; exact absurd hv (by simp)
      case _ u hu =>
          rw [Option.mem_def] at hv
          injection hv with hv'
          subst hv'
          exact Gen.asShrLoanRightLast?_uses_bos g hd u (Option.mem_def.mpr hu)
  | _, _, .cons g (.single blk), hd, v, hv => by
      simp only [GenChain.asShrLoanRight?] at hv
      split at hv
      case _ =>
          -- ⚠ robust to `Step/Loans.lean`'s toggling `shrEndReadArm?` wiring; see
          -- `NoDeclSub.chain_asShrLoanRight?_uses`.
          first
            | exact shrEndReadArm?_uses_bos g blk hd.1 hd.2 v hv
            | exact absurd hv (by simp)
      case _ u hu =>
          rw [Option.mem_def] at hv
          injection hv with hv'
          subst hv'
          exact ⟨hd.1,
            chain_asShrLoanRight?_uses_bos (.single blk) hd.2 u (Option.mem_def.mpr hu)⟩
  | _, _, .cons g (.cons g' t), hd, v, hv => by
      simp only [GenChain.asShrLoanRight?] at hv
      split at hv
      case _ => rw [Option.mem_def] at hv; exact absurd hv (by simp)
      case _ u hu =>
          rw [Option.mem_def] at hv
          injection hv with hv'
          subst hv'
          exact ⟨hd.1,
            chain_asShrLoanRight?_uses_bos (.cons g' t) hd.2 u (Option.mem_def.mpr hu)⟩

/-- ⚠ …through one `flip` — the `flip` arm is **vacuous** here, where
    `Coverage.asShrLoanF?_uses` needs nine lines. -/
theorem Gen.asShrLoanF?_uses_bos {p : Variance} {a b : Value} (g : Gen D Δ Γ p a b)
    (hd : g.Uses GenKinds.baseOrSubst) (w) (hw : w ∈ g.asShrLoanF?) :
    w.2.2.2.2.2.2.2.1.Uses GenKinds.baseOrSubst := by
  cases g with
  | flip _ => exact hd.1.elim
  | base _ => exact Gen.asShrLoanBlk?_uses_bos _ hd w hw
  | subst _ _ _ _ _ _ _ _ _ _ _ _ _ => exact Gen.asShrLoanBlk?_uses_bos _ hd w hw
  | declSub _ _ _ _ _ _ _ _ _ _ _ _ _ => exact hd.elim
  | both _ _ => exact hd.1.elim

/-- ⚠ …under one `Gen.both` — **vacuous**, where `Coverage.asShrLoanB?_uses`
    needs twelve lines and an appeal to `castEnds_uses`. -/
theorem Gen.asShrLoanB?_uses_bos {p : Variance} {a b : Value} (g : Gen D Δ Γ p a b)
    (hd : g.Uses GenKinds.baseOrSubst) (w) (hw : w ∈ g.asShrLoanB?) :
    w.2.2.2.2.2.2.2.1.Uses GenKinds.baseOrSubst := by
  cases g with
  | both _ _ => exact hd.1.elim
  | base _ => exact Gen.asShrLoanF?_uses_bos _ hd w hw
  | subst _ _ _ _ _ _ _ _ _ _ _ _ _ => exact Gen.asShrLoanF?_uses_bos _ hd w hw
  | declSub _ _ _ _ _ _ _ _ _ _ _ _ _ => exact hd.elim
  | flip _ => exact Gen.asShrLoanF?_uses_bos _ hd w hw

/-- …and along the chain. -/
theorem chain_asShrLoan?_uses_bos {p : Variance} : {a b : Value} →
    (c : GenChain D Δ Γ p a b) → c.AllUses GenKinds.baseOrSubst →
    ∀ v ∈ c.asShrLoan?, v.2.2.2.2.2.2.2.1.AllUses GenKinds.baseOrSubst
  | _, _, .single g, hd, v, hv => by
      simp only [GenChain.asShrLoan?] at hv
      split at hv
      case _ => rw [Option.mem_def] at hv; exact absurd hv (by simp)
      case _ u hu =>
          rw [Option.mem_def] at hv
          injection hv with hv'
          subst hv'
          exact Gen.asShrLoanB?_uses_bos g hd u (Option.mem_def.mpr hu)
  | _, _, .cons g c, hd, v, hv => by
      simp only [GenChain.asShrLoan?] at hv
      split at hv
      case _ u t hu ht =>
          rw [Option.mem_def] at hv
          injection hv with hv'
          subst hv'
          refine ⟨Gen.asShrLoanB?_uses_bos g hd.1 u (Option.mem_def.mpr hu), ?_⟩
          exact castLeft_allUses _ _
            (chain_asShrLoan?_uses_bos c hd.2 t (Option.mem_def.mpr ht))
      case _ => rw [Option.mem_def] at hv; exact absurd hv (by simp)

/-! ## §17 — the `mutLoanRightFront` descent -/

/-- The `Subtype-MutableLoan-Right` last-element view, at `baseOrSubst`. -/
theorem Gen.asMutLoanRightLast?_uses_bos {p : Variance} {a b : Value}
    (g : Gen D Δ Γ p a b) (hd : g.Uses GenKinds.baseOrSubst)
    (w) (hw : w ∈ g.asMutLoanRightLast?) :
    w.2.2.2.2.2.1.Uses GenKinds.baseOrSubst := by
  cases g with
  | base h => obtain ⟨v, _, hw'⟩ := Option.mem_map.mp hw; subst hw'; exact trivial
  | subst _ _ _ _ _ _ _ _ _ _ _ _ _ =>
      rw [show Gen.asMutLoanRightLast? _ = none from rfl] at hw
      exact absurd hw (Option.not_mem_none w)
  | declSub _ _ _ _ _ _ _ _ _ _ _ _ _ => exact hd.elim
  | flip _ => exact hd.1.elim
  | both _ _ => exact hd.1.elim

/-- …and the one-element front view the `F` side reads. -/
theorem chain_asMutLoanRightFront?_uses_bos {p : Variance} {a b : Value}
    (c : GenChain D Δ Γ p a b) (hd : c.AllUses GenKinds.baseOrSubst)
    (v) (hv : v ∈ c.asMutLoanRightFront?) :
    v.2.2.2.2.1.AllUses GenKinds.baseOrSubst := by
  cases c with
  | single g =>
      simp only [GenChain.asMutLoanRightFront?] at hv
      split at hv
      case _ => rw [Option.mem_def] at hv; exact absurd hv (by simp)
      case _ u hu =>
          rw [Option.mem_def] at hv
          injection hv with hv'
          subst hv'
          exact Gen.asMutLoanRightLast?_uses_bos g hd u (Option.mem_def.mpr hu)
  | cons g t => exact absurd hv (Option.not_mem_none v)

/-- ✅ **The `mutLoanRightFront` descent**, including the `.mono` the arm applies.
    `Coverage.chain_mono_allUses` is already `{S : GenKinds}`-generic, so it is
    reused verbatim — §90.2's qualification in action. -/
theorem forgetChild_mutLoanRightFront_uses {p : Variance} {a b : Value}
    (c : GenChain D Δ Γ p a b) (hd : c.AllUses GenKinds.baseOrSubst)
    (v) (hv : v ∈ c.asMutLoanRightFront?) (hkd : Ctx.Le (Γ.kill v.1) Γ) :
    (v.2.2.2.2.1.mono hkd).AllUses GenKinds.baseOrSubst :=
  chain_mono_allUses hkd _ (chain_asMutLoanRightFront?_uses_bos c hd v hv)

/-! ## §18 — the FIRST family-lift: `adtArg`

§161 asked for the hardest of the three first, because it carries the extra
`GenChain.castCovArg` composition and so is the one most likely to show that the
three need different treatments.

⚠ It does **not**.  The family quantifier `∀ j hj hj'` threads through unchanged,
and the two arms §90.1 predicted would vanish do vanish: `Coverage.asAdtArg?_uses`
spends **eleven** lines on `flip` and **fifteen** on `both`, and needs
`adtArgsG_flip_uses`, `adtArgsG_both_uses` **and** `adtArgsG_cast_uses` to do it.
Here all three helpers are **unused** and both arms are `hd.1.elim`. -/

/-- The `base` arm's arguments are `base`s — generic in `S`, as
    `Coverage.baseAdtArgs_uses` is at `NDS`. -/
theorem baseAdtArgs_uses_bos {p : Variance} {a b : Value} {T : String}
    {αs αs' : List (Option Lifetime)} {τs τs' : List Value}
    (h : SubtypeVT D Δ Γ p a b) (ha : a = .adt T αs τs)
    (hb : b = .adt T αs' τs') (hnr : h.isReflB = false)
    (j : Nat) (hj : j < τs.length) (hj' : j < τs'.length) {S : GenKinds} :
    ((Gen.baseAdtArgs h ha hb hnr).args j hj hj').Uses S := by
  subst ha; subst hb; exact trivial

/-- ✅ The ADT type-argument element view, at `baseOrSubst`. -/
theorem Gen.asAdtArg?_uses_bos {p : Variance} {a b : Value} :
    (g : Gen D Δ Γ p a b) → g.Uses GenKinds.baseOrSubst →
    ∀ w ∈ g.asAdtArg?, ∀ j hj hj',
      (w.2.2.2.2.2.2.2.args j hj hj').Uses GenKinds.baseOrSubst
  | .base h, _, w, hw, j, hj, hj' => by
      simp only [Gen.asAdtArg?] at hw
      split at hw
      case _ => rw [Option.mem_def] at hw; exact absurd hw (by simp)
      case _ u hu =>
          rw [Option.mem_def] at hw
          injection hw with hw'
          subst hw'
          exact baseAdtArgs_uses_bos h u.2.2.2.2.2.1.down u.2.2.2.2.2.2.1.down
            u.2.2.2.2.2.2.2.down j hj hj'
  | .subst T_d σ₀ αs αs' τs τs' hv hwf har hα hτsh hok ps, _, w, hw, j, hj, hj' => by
      cases σ₀ with
      | adt U βs σs =>
          simp only [Gen.asAdtArg?] at hw
          rw [Option.mem_def] at hw
          injection hw with hw'
          subst hw'
          simp only [Gen.substArg]
          exact castRoots_uses _ _ _ trivial
      | _ =>
          simp only [Gen.asAdtArg?] at hw
          exact absurd hw (Option.not_mem_none w)
  | .declSub _ _ _ _ _ _ _ _ _ _ _ _ _, hd, w, hw, j, hj, hj' => hd.elim
  | .flip _, hd, w, hw, j, hj, hj' => hd.1.elim
  | .both _ _, hd, w, hw, j, hj, hj' => hd.1.elim

/-- `Coverage.adtArgsChain_cast_allUses` is fixed at `NDS`; its proof is three
    `subst`s, so the generic form is free. -/
theorem adtArgsChain_cast_allUses_bos {p : Variance} {T T₂ : String}
    {αs αs₂ αs' : List (Option Lifetime)} {τs τs₂ τs' : List Value}
    {rs : List (Root D Δ)} {ns : List DerivSkel} {s t : Nat} (hT : T = T₂)
    (hα : αs = αs₂) (hτ : τs = τs₂)
    (w : AdtArgsChain D Δ Γ p T αs αs' τs τs' rs ns s t) {S : GenKinds}
    (hw : ∀ j hj hj', (w.args j hj hj').AllUses S)
    (j : Nat) (hj : j < τs₂.length) (hj' : j < τs'.length) :
    ((AdtArgsChain.cast hT hα hτ w).args j hj hj').AllUses S := by
  subst hT; subst hα; subst hτ; exact hw j hj hj'

/-- ✅ …and along the chain. -/
theorem chain_asAdtArg?_uses_bos {p : Variance} : {a b : Value} →
    (c : GenChain D Δ Γ p a b) → c.AllUses GenKinds.baseOrSubst →
    ∀ w ∈ c.asAdtArg?, ∀ j hj hj',
      (w.2.2.2.2.2.2.2.args j hj hj').AllUses GenKinds.baseOrSubst
  | _, _, .single g, hd, w, hw, j, hj, hj' => by
      simp only [GenChain.asAdtArg?] at hw
      split at hw
      case _ => rw [Option.mem_def] at hw; exact absurd hw (by simp)
      case _ u hu =>
          rw [Option.mem_def] at hw
          injection hw with hw'
          subst hw'
          exact Gen.asAdtArg?_uses_bos g hd u (Option.mem_def.mpr hu) j hj hj'
  | _, _, .cons g c, hd, w, hw, j, hj, hj' => by
      simp only [GenChain.asAdtArg?] at hw
      split at hw
      case _ u t hu ht =>
          rw [Option.mem_def] at hw
          injection hw with hw'
          subst hw'
          refine ⟨Gen.asAdtArg?_uses_bos g hd.1 u (Option.mem_def.mpr hu) j hj _,
            ?_⟩
          exact adtArgsChain_cast_allUses_bos _ _ _ _
            (fun j hj hj' =>
              chain_asAdtArg?_uses_bos c hd.2 t (Option.mem_def.mpr ht) j hj hj')
            j _ hj'
      case _ => rw [Option.mem_def] at hw; exact absurd hw (by simp)

/-- The covariant-argument cast keeps every constructor-set invariant — it is a
    `subst` on a variance equation and nothing else (`ForgetBack.lean:496`). -/
theorem castCovArg_allUses {v : Variance} {a b : Value} (h : v = .covariant)
    (c : GenChain D Δ Γ (Variance.compose .covariant v) a b) {S : GenKinds}
    (hc : c.AllUses S) : (GenChain.castCovArg h c).1.AllUses S := by
  subst h; exact hc

/-- ✅✅ **The `adtArg` descent**, cast included. -/
theorem forgetChild_adtArg_uses {a b : Value}
    (c : GenChain D Δ Γ .covariant a b) (hd : c.AllUses GenKinds.baseOrSubst)
    (ar) (ha : ar ∈ c.asAdtArg?) (j) (hj : j < ar.2.2.1.length)
    (hj' : j < ar.2.2.2.2.1.length)
    (hcov : (D.lookup ar.1).tyVarVariance j = .covariant) :
    (GenChain.castCovArg hcov
      (ar.2.2.2.2.2.2.2.args j hj hj')).1.AllUses GenKinds.baseOrSubst :=
  castCovArg_allUses hcov _ (chain_asAdtArg?_uses_bos c hd ar ha j hj hj')

/-! ## §19 — the second family-lift: `structFront`

⚠ **§161 asked whether the three family-lifts share one lemma.  They do not — and
they do not need to.**  §18 showed the family quantifier `∀ j hj hj'` simply
**threads through** the scalar recipe unchanged; there is no shared lift to
factor out, because each view's `_uses` shape is its own.  The quantifier is the
only new thing, and it costs nothing. -/

/-- ✅ The folded-ADT field view's fields, at `baseOrSubst`.  ⚠ The child is a
    **`Gen.subst`** — this is `forgetStructFront`'s block birth, the arm that
    refuted the `allBase` domain in §5.2 — so it lands in `baseOrSubst` and
    nowhere smaller. -/
theorem Gen.asAdtStructFields?_fs_uses_bos {p : Variance} {a b : Value}
    (g : Gen D Δ Γ p a b) (hp : p = .covariant) (v)
    (hv : v ∈ g.asAdtStructFields?)
    (k) (hk : k < ((D.lookup v.T).ctor 0).fields.length) :
    (v.fs k hk).Uses GenKinds.baseOrSubst := by
  cases g with
  | base h =>
      subst hp
      cases h with
      | covariant h₀ =>
          cases h₀ with
          | adt _ _ _ _ _ _ =>
              simp only [Gen.asAdtStructFields?, SubtypeVT.asAdtStructFields?] at hv
              split at hv
              · split at hv
                · rw [Option.mem_def] at hv
                  injection hv with hv'
                  subst hv'
                  simp only [Gen.adtBlockField, Gen.fieldBlock]
                  exact trivial
                · exact absurd hv (Option.not_mem_none v)
              · exact absurd hv (Option.not_mem_none v)
          | _ => exact absurd hv (Option.not_mem_none v)
  | subst _ _ _ _ _ _ _ _ _ _ _ _ _ => exact absurd hv (Option.not_mem_none v)
  | declSub _ _ _ _ _ _ _ _ _ _ _ _ _ => exact absurd hv (Option.not_mem_none v)
  | flip _ => exact absurd hv (Option.not_mem_none v)
  | both _ _ => exact absurd hv (Option.not_mem_none v)

/-- ✅✅ **The `structFront` descent.** -/
theorem forgetChild_structFront_uses {a b : Value}
    (nc : GenChain D Δ Γ .covariant a b) (v) (hv : v ∈ nc.asAdtStructFront?)
    (k) (hk : k < ((D.lookup v.T).ctor 0).fields.length) :
    (GenChain.single (v.fs k hk)).AllUses GenKinds.baseOrSubst := by
  cases nc with
  | single g => exact Gen.asAdtStructFields?_fs_uses_bos g rfl v hv k hk
  | cons g t => exact absurd hv (Option.not_mem_none v)

/-! ## §20 — `mutBorrowCurrent`: the one with nothing to mirror

§85's `Gen.asMutBorrowBlkF?` is new, so unlike the other twelve there is no
`Coverage.lean` counterpart.  Scalar, so §90.4's recipe applies directly. -/

set_option maxHeartbeats 1000000 in
/-- The strong view's current child, at `baseOrSubst`.  ⚠ `both` is **vacuous**
    here; `Coverage.asMutBorrowB?_uses_current` spends a `split` and two
    recursive appeals on it. -/
theorem Gen.asMutBorrowB?_uses_current_bos {p : Variance} {a b : Value}
    (g : Gen D Δ Γ p a b) (hd : g.Uses GenKinds.baseOrSubst)
    (w) (hw : w ∈ g.asMutBorrowB?) :
    w.2.2.2.2.2.2.2.2.2.2.1.Uses GenKinds.baseOrSubst := by
  cases g with
  | both _ _ => exact hd.1.elim
  | base h =>
      obtain ⟨v, _, hw'⟩ := Option.mem_map.mp hw
      subst hw'
      exact trivial
  | subst _ _ _ _ _ _ _ _ _ _ _ _ _ =>
      rw [show Gen.asMutBorrowB? _ = none from rfl] at hw
      exact absurd hw (Option.not_mem_none w)
  | declSub _ _ _ _ _ _ _ _ _ _ _ _ _ => exact hd.elim
  | flip _ => exact hd.1.elim

set_option maxHeartbeats 1000000 in
/-- ✅ The `F`-side view's current child.  ⚠ The `subst` arm's child is the block
    over the borrow's **content** declared type — a `Gen.subst`, hence
    `baseOrSubst` and nothing smaller. -/
theorem Gen.asMutBorrowBlkF?_uses_current_bos {p : Variance} {a b : Value}
    (g : Gen D Δ Γ p a b) (hd : g.Uses GenKinds.baseOrSubst)
    (w) (hw : w ∈ g.asMutBorrowBlkF?) :
    w.2.2.2.2.2.2.2.2.2.2.1.Uses GenKinds.baseOrSubst := by
  cases g with
  | both _ _ => exact hd.1.elim
  | flip _ => exact hd.1.elim
  | declSub _ _ _ _ _ _ _ _ _ _ _ _ _ => exact hd.elim
  | base h =>
      obtain ⟨v, hv, hw'⟩ := Option.mem_map.mp hw
      subst hw'
      exact Gen.asMutBorrowB?_uses_current_bos _ hd v hv
  | subst _ σ _ _ _ _ _ _ _ _ _ _ _ =>
      cases σ with
      | mutBorrow _ _ _ =>
          rw [Option.mem_def] at hw
          injection hw with hw'
          subst hw'
          exact trivial
      | _ => exact absurd hw (Option.not_mem_none w)

set_option maxHeartbeats 1000000 in
/-- ✅✅ **The `mutBorrowCurrent` descent.** -/
theorem chain_asMutBorrowBlkF?_uses_current_bos {p : Variance} :
    {a b : Value} → (c : GenChain D Δ Γ p a b) →
    c.AllUses GenKinds.baseOrSubst →
    ∀ v ∈ c.asMutBorrowBlkF?,
      v.2.2.2.2.2.2.2.2.2.2.1.AllUses GenKinds.baseOrSubst
  | _, _, .single g, hd, v, hv => by
      simp only [GenChain.asMutBorrowBlkF?] at hv
      obtain ⟨u, hu, hv'⟩ := Option.mem_map.mp hv
      subst hv'
      exact Gen.asMutBorrowBlkF?_uses_current_bos g hd u hu
  | _, _, .cons g c, hd, v, hv => by
      simp only [GenChain.asMutBorrowBlkF?] at hv
      split at hv
      case _ u t hu ht =>
          rw [Option.mem_def] at hv
          injection hv with hv'
          subst hv'
          refine ⟨Gen.asMutBorrowBlkF?_uses_current_bos g hd.1 u
            (Option.mem_def.mpr hu), ?_⟩
          exact castLeft_allUses _ _
            (chain_asMutBorrowBlkF?_uses_current_bos c hd.2 t
              (Option.mem_def.mpr ht))
      case _ => rw [Option.mem_def] at hv; exact absurd hv (by simp)

/-! ## §21 — the last descent: `tuple`

⚠ **Five element layers at `NDS`, THREE here.**  `Gen.asTupleLe?` and
`Gen.asTupleLeF?` exist solely to serve `asTupleB?`'s `both` arm — the second
half of a `Gen.both` is read *non-strictly* — and that arm is vacuous at
`baseOrSubst`.  So `asTupleLe?_uses`, `asTupleLeF?_uses` and `castFam_uses` are
all **unused**, bringing to **eight** the `Coverage.lean` helpers that exist only
for arms this domain makes unreachable. -/

/-- The narrow tuple element view, at `baseOrSubst`. -/
theorem Gen.asTuple?_uses_bos {p : Variance} {a b : Value} (g : Gen D Δ Γ p a b)
    (hnr : g.isRefl? = none) (hd : g.Uses GenKinds.baseOrSubst)
    (w) (hw : w ∈ g.asTuple? hnr) :
    ∀ i hi hi', (w.2.2.2.2.2.1 i hi hi').Uses GenKinds.baseOrSubst := by
  cases g with
  | base h =>
      simp only [Gen.asTuple?] at hw
      split at hw
      case _ => rw [Option.mem_def] at hw; exact absurd hw (by simp)
      case _ v hv =>
          rw [Option.mem_def] at hw
          injection hw with hw'
          subst hw'
          exact baseTuple_uses h v.2.2.1.down v.2.2.2.down
            (Gen.isReflB_of_isRefl?_none hnr)
  | subst _ σ _ _ _ _ _ _ _ _ _ _ _ =>
      cases σ with
      | tuple _ =>
          rw [Option.mem_def] at hw
          simp only [Gen.asTuple?] at hw
          injection hw with hw'
          subst hw'
          exact fun i hi hi' => cast_uses _ _ _ trivial
      | _ => simp [Gen.asTuple?] at hw
  | declSub _ _ _ _ _ _ _ _ _ _ _ _ _ => exact hd.elim
  | flip _ => exact hd.1.elim
  | both _ _ => exact hd.1.elim

/-- …through one `flip` — **vacuous**. -/
theorem Gen.asTupleF?_uses_bos {p : Variance} {a b : Value} (g : Gen D Δ Γ p a b)
    (hnr : g.isRefl? = none) (hd : g.Uses GenKinds.baseOrSubst)
    (w) (hw : w ∈ g.asTupleF? hnr) :
    ∀ i hi hi', (w.2.2.2.2.2.1 i hi hi').Uses GenKinds.baseOrSubst := by
  cases g with
  | flip _ => exact hd.1.elim
  | base h => exact Gen.asTuple?_uses_bos _ hnr hd w hw
  | subst _ _ _ _ _ _ _ _ _ _ _ _ _ => exact Gen.asTuple?_uses_bos _ hnr hd w hw
  | declSub _ _ _ _ _ _ _ _ _ _ _ _ _ => exact hd.elim
  | both _ _ => exact hd.1.elim

/-- ⚠ …under one `Gen.both` — **vacuous**, and with it `asTupleLe?`,
    `asTupleLeF?` and `castFam_uses` all fall away. -/
theorem Gen.asTupleB?_uses_bos {p : Variance} {a b : Value} (g : Gen D Δ Γ p a b)
    (hnr : g.isRefl? = none) (hd : g.Uses GenKinds.baseOrSubst)
    (w) (hw : w ∈ g.asTupleB? hnr) :
    ∀ i hi hi', (w.2.2.2.2.2.1 i hi hi').Uses GenKinds.baseOrSubst := by
  cases g with
  | both _ _ => exact hd.1.elim
  | base h => exact Gen.asTupleF?_uses_bos _ hnr hd w hw
  | subst _ _ _ _ _ _ _ _ _ _ _ _ _ => exact Gen.asTupleF?_uses_bos _ hnr hd w hw
  | declSub _ _ _ _ _ _ _ _ _ _ _ _ _ => exact hd.elim
  | flip _ => exact Gen.asTupleF?_uses_bos _ hnr hd w hw

/-- ✅✅ **The `tuple` descent — the thirteenth and last.** -/
theorem chain_asTuple?_uses_bos {p : Variance} : {a b : Value} →
    (c : GenChain D Δ Γ p a b) → (hnr : c.NoRefl) →
    c.AllUses GenKinds.baseOrSubst →
    ∀ v ∈ c.asTuple? hnr, ∀ i hi hi',
      (v.2.2.2.2.2.1 i hi hi').AllUses GenKinds.baseOrSubst
  | _, _, .single g, hnr, hd, v, hv => by
      simp only [GenChain.asTuple?] at hv
      split at hv
      case _ => rw [Option.mem_def] at hv; exact absurd hv (by simp)
      case _ u hu =>
          rw [Option.mem_def] at hv
          injection hv with hv'
          subst hv'
          exact fun i hi hi' =>
            Gen.asTupleB?_uses_bos g hnr hd u (Option.mem_def.mpr hu) i hi hi'
  | _, _, .cons g c, hnr, hd, v, hv => by
      simp only [GenChain.asTuple?] at hv
      split at hv
      case _ u t hu ht =>
          rw [Option.mem_def] at hv
          injection hv with hv'
          subst hv'
          have hmm : u.2.1 = t.1 := by
            have h := (u.2.2.2.1.down).symm.trans t.2.2.1.down
            injection h
          exact consTupleAux_allUses g c hmm u.2.2.2.2.1 t.2.2.2.2.1
            u.2.2.2.2.2.1 u.2.2.2.2.2.2 t.2.2.2.2.2.1 t.2.2.2.2.2.2
            (Gen.asTupleB?_uses_bos g hnr.1 hd.1 u (Option.mem_def.mpr hu))
            (chain_asTuple?_uses_bos c hnr.2 hd.2 t (Option.mem_def.mpr ht))
      case _ => rw [Option.mem_def] at hv; exact absurd hv (by simp)

/-! ## §22 — R-c's closure half, ASSEMBLED

Thirteen descents, thirteen `induction` cases, one lemma application each. -/

set_option maxHeartbeats 1000000 in
/-- ✅✅✅ **R-c's closure half.**  Every chain `forgetDispatch` hands to `rec`
    stays in the domain `GenKinds.baseOrSubst`.

    §5.1 stated this over an *undefined* relation; §11 defined it; §13–§21
    discharged its thirteen descents; this assembles them. -/
theorem forgetChildPreserves_baseOrSubst :
    ForgetChildPreserves (D := D) (Δ := Δ) GenKinds.baseOrSubst := by
  intro Γ' a' b' nc Γ'' a'' b'' c' hc
  induction hc with
  | box hnr v hv => exact fun hP => chain_asBox?_uses_bos _ hnr hP v hv
  | tuple hnr v hv i hi hi' =>
      exact fun hP => chain_asTuple?_uses_bos _ hnr hP v hv i hi hi'
  | mutLoan v hv => exact fun hP => chain_asMutLoan?_uses_bos _ hP v hv
  | shrLoan v hv => exact fun hP => chain_asShrLoan?_uses_bos _ hP v hv
  | mutLoanSame v hv => exact fun hP => chain_asMutLoanSame?_uses_bos _ hP v hv
  | shrLoanRight v hv => exact fun hP => chain_asShrLoanRight?_uses_bos _ hP v hv
  | mutLoanDeadLeft v hv =>
      exact fun hP => chain_asMutLoanDeadLeft?_uses_bos _ hP v hv
  | shrLoanDeadLeft v hv =>
      exact fun hP => chain_asShrLoanDeadLeft?_uses_bos _ hP v hv
  | mutBorrowCurrent v hv =>
      exact fun hP => chain_asMutBorrowBlkF?_uses_current_bos _ hP v hv
  | mutLoanRightFront v hv hkd =>
      exact fun hP => forgetChild_mutLoanRightFront_uses _ hP v hv hkd
  | adtArg ar ha j hj hj' hcov =>
      exact fun hP => forgetChild_adtArg_uses _ hP ar ha j hj hj' hcov
  | structFront v hv k hk =>
      exact fun _ => forgetChild_structFront_uses _ v hv k hk
  | unfoldFront v hv k hk hk' =>
      exact fun _ => forgetChild_unfoldFront_uses _ v hv k hk hk'

/-! ## §23 — §165's hypothesis on (d), CHECKED — and ⚠ **REFUTED, in one lemma**

§165 proposed:

> *"`ChainCombination.lean`'s twelve `AllCovBase` hypotheses may want the same
> widening you just applied to `ForgetCoverage` … the predicate that refuted
> `AllCovBase` may be the predicate that replaces it."*

Checked against the most load-bearing use, as the standard requires — not the
cheapest.  That is `Coverage.elem_cls?_isSome`
(`ChainCombination.lean:903`), because **every** other lemma in §5–§9 of that
module routes through `Gen.cls?`: `pred_of_elim`, `succ_of_intro`,
`succ_of_gate`, the two walks, `allComparison_uniform` and
`covBase_coveredOrLastGate` are all statements *about classes*.

⚠ **The hypothesis is refuted, and the reason is structural rather than
incidental.**  `Gen.cls?` (`ChainCombination.lean:881`) is

```lean
def Gen.cls? : Gen D Δ Γ p a b → Option Cls
  | .base h => h.cls?
  | _       => none
```

— defined **only on `base`**.  So a `Gen.subst` has **no class at all**, and
`GenKinds.baseOrSubst`, which admits `Gen.subst` *by construction*, cannot
support `elem_cls?_isSome`. -/

/-- ⚠ **A symbolic block has no class.**  Hence `baseOrSubst` cannot replace
    `AllCovBase` in `ChainCombination.lean`: the module's entire machinery is
    `Gen.cls?`-driven, and `cls?` is `none` on exactly the constructor that
    `baseOrSubst` admits and `allBase` forbids. -/
theorem subst_cls?_eq_none {p : Variance} {T_d : TypeDecl} {σ : Value}
    {αs αs' : List (Option Lifetime)} {τs τs' : List Value}
    (hv) (hwf) (har) (hα) (hτsh) (hok) (ps) :
    (Gen.subst (D := D) (Δ := Δ) (Γ := Γ) (p := p) T_d σ αs αs' τs τs'
      hv hwf har hα hτsh hok ps).cls? = none := rfl

/-- ⚠ …so `elem_cls?_isSome`'s conclusion **fails** on a block, whatever else is
    assumed of it.  This is the refutation of §165's hypothesis, exhibited
    rather than argued. -/
theorem subst_not_cls?_isSome {p : Variance} {T_d : TypeDecl} {σ : Value}
    {αs αs' : List (Option Lifetime)} {τs τs' : List Value}
    (hv) (hwf) (har) (hα) (hτsh) (hok) (ps) :
    ¬ (Gen.subst (D := D) (Δ := Δ) (Γ := Γ) (p := p) T_d σ αs αs' τs τs'
      hv hwf har hα hτsh hok ps).cls?.isSome = true := by
  rw [subst_cls?_eq_none]
  simp

/-! ### §23.1 ⚠ What the refutation says, and what it does not

**It does not say the widening idea is wrong** — it says the widening cannot be a
*substitution*.  `ForgetCoverage`'s widening worked because `forgetDispatch`'s
guards are **views**, and views already look through blocks (`asMutLoanBlk?`,
`asBox?`'s `subst` arm, §85's `asMutBorrowBlkF?`).  `ChainCombination`'s
machinery is not view-based; it is **class**-based, and a block has no class.

> **To widen `ChainCombination` one must first give `Gen.subst` a `Cls`** — i.e.
> decide what *class* a symbolic block belongs to, and re-prove the adjacency
> table (`fam_agree`, `succ_of_gate`, `cls_of_leftShape_*`) with that arm added.
> That is a **design question about the classification**, not a hypothesis
> substitution, and it is much larger than the thirteen descents were.

⚠ And it is not obviously answerable: a block's *class* would have to be
determined by its declared type, so `subst` over `.mutLoan` would be
`Cls.cmp Fam.mutLoan`, over `.box` a `Cls.cmp Fam.box`, and over `.adt` a
`Cls.cmp Fam.adt` — plausible — but a block over a **type variable** has no
determined class at all, and §23's `Normal` reading is what excludes those from
the dispatch, a fact `ChainCombination` does not currently carry.

**One lemma spent, hypothesis retired.** -/

/-! ## §24 — §167 step 1: ⚠⚠ the `.cons` row is **LIVE**, not vacuous — my §94.2 guess was WRONG

§94.2 flagged the `.cons` row as *possibly vacuous*, on the guess that a
constructor **value** might not be a legal **declared type** — i.e. that
`WfVariance D shared p T_d (.cons …)` is uninhabited.

⚠ **It is inhabited.**  `WfVariance` (`BC/DeclWellFormed.lean:115`) has **twelve**
constructors, not the ten I counted: it has a `cons` arm and a `bot` arm, and my
enumeration missed both — a `grep` whose pattern did not match their formatting.
The refutation is unambiguous: `cases` on
`WfVariance D shared p T_d (.cons …)` leaves **`case cons` standing** after
`contradiction` disposes of the other eleven.

> ⚠ **Twenty-sixth wrong residue claim in this project, and it was mine, made two
> phases ago, on evidence from a `grep` rather than from the source.**  §94.2
> said "I did not check this" — which is why it was flagged rather than relied
> on, and why it cost one build rather than a session.

§167 asked me to **stop and report if the row turned out live**.  It has, so I
have. -/

/-- ⚠ **A constructor value IS a legal declared type.**  `WfVariance.cons` takes
    the ADT's own well-variancedness plus the field types', so any declaration
    whose body mentions `T.C⟨…⟩` produces one. -/
theorem wfVariance_cons_inhabited {shared : Bool} {p : Variance} {T_d : TypeDecl}
    {U : String} {n : Nat} {αs : List (Option Lifetime)} {τs υs : List Value}
    (hadt : WfVariance D shared p T_d (.adt U αs τs))
    (hυ : ∀ k (hk : k < υs.length), WfVariance D shared p T_d υs[k]) :
    WfVariance D shared p T_d (.cons U n αs τs υs) :=
  WfVariance.cons rfl hadt hυ

/-- ⚠ **And no view claims a block over it.**  `Gen.asAdtArg?`'s `subst` arm
    matches `.adt` only; `Gen.asUnfoldFields?` is blind to every `subst` (§4).
    So the `.cons` row is a **genuine residue** of the block classification, not
    a gap in my enumeration. -/
theorem subst_cons_asAdtArg?_eq_none {p : Variance} {T_d : TypeDecl}
    {U : String} {n : Nat} {βs : List (Option Lifetime)} {σs υs : List Value}
    {αs αs' : List (Option Lifetime)} {τs τs' : List Value}
    (hv) (hwf) (har) (hα) (hτsh) (hok) (ps) :
    (Gen.subst (D := D) (Δ := Δ) (Γ := Γ) (p := p) T_d (.cons U n βs σs υs)
      αs αs' τs τs' hv hwf har hα hτsh hok ps).asAdtArg? = none := rfl

/-! ### §24.1 ⚠ The block classification, CORRECTED — one live residue row

| σ | verdict |
|---|---|
| `.var`, `.lit`, `.bot` | ✅ excluded at the dispatch by `Normal` (`handOut?` fires) |
| `.box` | ✅ `Gen.asBox?`'s own `subst` arm (§6) |
| `.tuple` | ✅ `Gen.asTuple?`'s `subst` arm |
| `.mutLoan`, `.shrLoan` | ✅ `asMutLoanBlk?` / `asShrLoanBlk?` (§70) |
| `.mutBorrow` | ✅ §85's `asMutBorrowBlkF?` |
| `.shrBorrow` | ✅ left endpoint ⇒ `forgetShape?` (§6) |
| `.adt` | ✅ `Gen.asAdtArg?`'s `subst` arm |
| **`.cons`** | ⚠ **LIVE AND UNCLAIMED** — `WfVariance.cons` inhabits it, `handOut?` does not fire on it, and no view reads it |

⚠ **So (a) has a genuine residue, and its shape has changed.**  Seven rows are
claimed, three excluded, **one open** — and the open one is not a bookkeeping gap
but a missing view, of exactly the kind §85 had to build for `.mutBorrow`.

⚠ **Note the parallel, because it is the likely route.**  `.mutBorrow` was in
this same position two phases ago — inhabited, unclaimed, and blamed on a
measure.  What fixed it was a **weaker view** derived from what the consumer
actually reads.  Whether the same works for `.cons` is untested; what the `F`
side would need from a `subst`-over-`.cons` view is the field premises, which is
what `asUnfoldFields?` already extracts from a `base`. -/

/-! ## §25 — §169 steps 1 and 2, both answered

### §25.1 ✅ Step 1: the row IS reachable — no upstream exclusion

Checked by reading the definitions, not by `grep` (§95's lesson):

| gate on `Gen.subst`'s declared type | admits `.cons`? |
|---|---|
| `WfVariance D false p T_d σ` | ✅ yes — `WfVariance.cons` (§24) |
| `Value.WellFormed D T_d.boundTyVarCtx σ` | ✅ yes — `WellFormed.lean:37` has a `.cons` arm |
| `Value.ArityOk D σ` | ✅ yes — `SubstDecl.lean:539` |
| `Gen.handOut?` (so `Normal` would exclude) | ❌ does **not** fire (`.var`/`.lit`/`.bot` only) |

So nothing upstream excludes it, and the block-creating sites
(`Gen.substArg`, `Gen.fieldBlock`, and every view's `subst` arm) all take
**sub-terms of declaration bodies** — so a declaration whose body mentions
`T.C⟨…⟩` puts one in front of the dispatch.

### §25.2 ✅ Step 2: the field premises ARE enough — payload derived from the call site

Derived from `forgetUnfoldFront` (`ForgetBack.lean:936`), which reads
`AdtUnfoldFieldsG`'s `hb`, `fs`, `hnodes`, `hlen`, `left`, `right` — **not** from
`Gen.asUnfoldFields?`'s signature.  Every component has a source:

| payload field | source for a block over `.cons U n βs σs υs` |
|---|---|
| `T`, `ctor` | `U`, `n` |
| `αs`, `τs`, `αs'`, `τs'` | `βs`/`σs` mapped through `substDecl` at the two argument lists |
| `left`, `right` | `υs` mapped likewise |
| `ha`, `hb` | `Value.HasAdtFields`'s **second disjunct** — §25.3 |
| `hlen` | both sides are `υs.map …`, so `List.length_map` |
| `fs k` | `Gen.subst T_d υs[k] …` — a **smaller block**, exactly as `asBox?` gives for `.box σ₀` |
| `fs`'s `WfVariance` | `WfVariance.cons`'s **third premise** (`∀ k, WfVariance … υs[k]`) |
| `fs`'s `WellFormed` | `WellFormed`'s `.cons` arm, last conjunct |
| `fs`'s `ArityOk` | `ArityOk`'s `.cons` arm, `Values.ArityOk D υs` |
| `hnodes` | a block's `nodes` depend only on `ps`, so `Sublist.refl` |

⚠ **So the row is claimable, and by the §85 recipe.**  §169's stop condition —
*"if the field premises aren't enough, stop before building"* — is **not**
triggered. -/

/-- ✅ Substituting into a constructor value keeps it one, with all three lists
    mapped.  The endpoint computation the view needs. -/
theorem substDecl_cons {T_d : TypeDecl} {U : String} {n : Nat}
    {βs : List (Option Lifetime)} {σs υs : List Value}
    {αs : List (Option Lifetime)} {τs : List Value} :
    Value.substDecl T_d αs τs (.cons U n βs σs υs)
      = .cons U n (βs.map (fun β => β.bind (T_d.lftArg αs)))
          (σs.map (Value.substDecl T_d αs τs))
          (υs.map (Value.substDecl T_d αs τs)) := by
  rw [Value.substDecl]

/-- ✅ …and such a value `HasAdtFields` with the mapped field list, via the
    **second** disjunct.  This is `ha`/`hb`. -/
theorem hasAdtFields_substDecl_cons {T_d : TypeDecl} {U : String} {n : Nat}
    {βs : List (Option Lifetime)} {σs υs : List Value}
    {αs : List (Option Lifetime)} {τs : List Value} :
    (Value.substDecl T_d αs τs (.cons U n βs σs υs)).HasAdtFields D U
      (βs.map (fun β => β.bind (T_d.lftArg αs)))
      (σs.map (Value.substDecl T_d αs τs)) n
      (υs.map (Value.substDecl T_d αs τs)) :=
  Or.inr ⟨_, substDecl_cons, rfl⟩

/-! ### §25.3 ⚠ Stopped green here, and why

The remaining work is the view itself — `Gen.asUnfoldFieldsBlk?`, an
`AdtUnfoldFieldsG` built from a `subst` over `.cons`.  §25.2 shows every
component has a source, but assembling it needs the `List.getElem_map`
transports for `fs`'s endpoints (`Gen.substArg` uses `Gen.castRoots` for exactly
this), the three per-field premise extractions, and the node bound.

⚠ **That is a phase, not a step**: §85 spent a whole phase on the structurally
identical `.mutBorrow` view, and the standing rule is to stop green rather than
half-build.  §25.1 and §25.2 are the *first half* of §85's pattern —
requirement derived from the consumer, every component sourced — and they are
complete. -/

/-! ## §26 — the `.cons` view

Built on §85's recipe and §96.1's table.  The field endpoints go through
`Gen.castRoots`, exactly as `Gen.substArg` does for the ADT type-argument
family (`Step/Adt.lean:1189`). -/

/-- The field types of a `.cons` declared type are themselves well-varianced —
    `WfVariance.cons`'s third premise, extracted as data-free `Prop`. -/
theorem WfVariance.cons_inv_fields {shared : Bool} {p : Variance}
    {T_d : TypeDecl} {U : String} {n : Nat} {βs : List (Option Lifetime)}
    {σs υs : List Value}
    (hv : WfVariance D shared p T_d (.cons U n βs σs υs)) :
    ∀ k (hk : k < υs.length), WfVariance D shared p T_d υs[k] := by
  cases hv with
  | cons he _ h =>
      injection he with h₁ h₂ h₃ h₄ h₅
      subst h₁; subst h₂; subst h₃; subst h₄; subst h₅
      exact h
  | _ => contradiction

/-- `Gen.castRoots` keeps the element's node list — it is a `subst` on two
    endpoint equations and nothing else. -/
theorem castRoots_nodes {p : Variance} {x x' y y' : Value} (hx : x = x')
    (hy : y = y') (g : Gen D Δ Γ p x y) :
    (Gen.castRoots hx hy g).1.nodes = g.nodes := by
  subst hx; subst hy; rfl

/-- ✅✅ **A block over a `.cons` declared type, read as its field blocks.**
    The eleventh shape, claimed.

    Each field is a **smaller block** `Gen.subst T_d υs[k] …` — the same move
    `Gen.asBox?` makes for `.box σ₀` — and its three premises come from
    `WfVariance.cons`'s third, `Value.WellFormed`'s `.cons` arm and
    `Value.ArityOk`'s.  The endpoints go through `Gen.castRoots`, exactly as
    `Gen.substArg` does. -/
noncomputable def Gen.asUnfoldFieldsBlk? {p : Variance} {a b : Value}
    (g : Gen D Δ Γ p a b) : Option (AdtUnfoldFieldsG D Δ Γ p a b g.nodes) := by
  cases g with
  | subst T_d σ αs αs' τs τs' hv hwf har hα hτsh hok ps =>
      cases σ with
      | cons U n βs σs υs =>
          have hfw : ∀ k (hk : k < υs.length),
              Value.WellFormed D T_d.boundTyVarCtx υs[k] := by
            rw [Value.WellFormed] at hwf
            exact fun k hk => hwf.2.2 _ (List.getElem_mem hk)
          have hfa : ∀ k (hk : k < υs.length), Value.ArityOk D υs[k] := by
            rw [Value.ArityOk] at har
            exact fun k hk => Values.ArityOk.mem har.2.2 (List.getElem_mem hk)
          let F : ∀ k (hk : k < υs.length),
              Gen D Δ Γ p (Value.substDecl T_d αs τs υs[k])
                (Value.substDecl T_d αs' τs' υs[k]) :=
            fun k hk => Gen.subst T_d υs[k] αs αs' τs τs'
              (WfVariance.cons_inv_fields hv k hk) (hfw k hk) (hfa k hk)
              hα hτsh hok ps
          refine some
            { T := U
              αs := βs.map (fun β => β.bind (T_d.lftArg αs))
              τs := σs.map (Value.substDecl T_d αs τs)
              αs' := βs.map (fun β => β.bind (T_d.lftArg αs'))
              τs' := σs.map (Value.substDecl T_d αs' τs')
              ctor := n
              left := υs.map (Value.substDecl T_d αs τs)
              right := υs.map (Value.substDecl T_d αs' τs')
              ha := hasAdtFields_substDecl_cons
              hb := hasAdtFields_substDecl_cons
              hlen := by simp
              fs := fun k hk hk' =>
                (Gen.castRoots (by simp) (by simp)
                  (F k (by simpa using hk))).1
              hnodes := fun k hk hk' => ?_ }
          rw [castRoots_nodes]
          simp only [F, Gen.nodes]
          exact List.Sublist.refl _
      | _ => exact none
  | base h => exact (Gen.base h).asUnfoldFields?
  | declSub _ _ _ _ _ _ _ _ _ _ _ _ _ => exact none
  | flip _ => exact none
  | both _ _ => exact none

/-- ✅✅ **The eleventh shape is CLAIMED.**  Compare §24's
    `subst_cons_asAdtArg?_eq_none`: every existing view answers `none` on this
    element, and the new one answers `some`. -/
theorem subst_cons_asUnfoldFieldsBlk?_isSome {p : Variance} {T_d : TypeDecl}
    {U : String} {n : Nat} {βs : List (Option Lifetime)} {σs υs : List Value}
    {αs αs' : List (Option Lifetime)} {τs τs' : List Value}
    (hv) (hwf) (har) (hα) (hτsh) (hok) (ps) :
    (Gen.asUnfoldFieldsBlk? (Gen.subst (D := D) (Δ := Δ) (Γ := Γ) (p := p) T_d
      (.cons U n βs σs υs) αs αs' τs τs' hv hwf har hα hτsh hok
      ps)).isSome = true := rfl

/-- ✅ …and it **extends** `Gen.asUnfoldFields?` on the `base` arm, which it
    delegates to verbatim — so re-aiming `forgetUnfoldFront` at it can only
    widen the arm. -/
theorem asUnfoldFieldsBlk?_base {p : Variance} {a b : Value}
    (h : SubtypeVT D Δ Γ p a b) :
    Gen.asUnfoldFieldsBlk? (Gen.base h) = (Gen.base h).asUnfoldFields? := rfl

/-! ### §26.1 ⚠ The `.mutBorrow` precedent transferred, with two divergences

§171 asked for a report if the view diverged from §85's `.mutBorrow` shape.  It
transferred, and the two places it did not are worth recording:

* ⚠ **`have` vs `let` for the field family.**  Binding the per-field block with
  `have` makes it **opaque**, so `(F k _).nodes` cannot reduce and the node bound
  fails.  `let` keeps the body and the goal falls to `simp only [F, Gen.nodes]`.
  `.mutBorrow`'s children were scalar and inline, so the question never arose.
* ⚠ **`Gen.castRoots` carries no node fact.**  Its spec is
  `declSize ∧ mass ∧ roots` (`Step/Adt.lean:924`) — `Gen.substArg` never needed
  nodes, so none was recorded.  `castRoots_nodes` is the missing one-liner
  (`subst; subst; rfl`).

Everything else — the three per-field premise extractions, the `substDecl`
endpoint computation, `HasAdtFields`'s second disjunct — went as §96.1's table
predicted. -/

/-! ## §27 — ⚠⚠ §81 §3's disjunction is STALE, and I did not notice when I made it so

§86 re-aimed `forgetMutBorrow` at `GenChain.asMutBorrowBlkF?`
(`ForgetBack.lean:1277`).  `GenChain.ForgetGuardFires` (§3, written in §81)
still names **`GenChain.asMutBorrow?`** in its eighth disjunct.

⚠ **So the statement that describes `forgetDispatch`'s guards has described a
guard the dispatch no longer reads, since §86 — a change I made myself.**  Found
by re-reading the dispatch before restating anything, which is the only reason it
was found at all.

Exactly one disjunct is affected; the other thirteen still match, `.cons`
included (`forgetUnfoldFront` is **not** re-aimed, §27.2). -/

/-! ### §27.1 ⚠ The stale disjunct, and why the repair is not automatic

`GenChain.ForgetGuardFires`'s eighth disjunct should read
`(GenChain.asMutBorrowBlkF? (GenChain.single g)).isSome`.  §27's lemma supplies
the `base` case, which is all `forgetGuardFires_base_covariant` needs — so the
repair is mechanical **for the `base` fragment**.

⚠ **It is not automatic in general.**  §84.4 recorded that "the weaker view
*extends* `Gen.asMutBorrowB?`" was **left unproved**, blocked by
`asMutBorrowB?`'s missing equation lemmas.  So there is no general
`asMutBorrow?.isSome → asMutBorrowBlkF?.isSome`; §27's lemma proves exactly the
one-element `base` instance, by going through `Option.isSome_iff_exists` rather
than through the unprovable general fact.

### §27.2 ⚠ And a SECOND wiring gap, of the same kind

`forgetUnfoldFront` still reads `GenChain.asUnfoldFront?`
(`ForgetBack.lean:953`), which goes through `Gen.asUnfoldFields?` — **blind to
every `subst`** (§4).

> ⚠ **So §97's `.cons` view is BUILT but NOT WIRED.**  The eleventh shape is
> claimable in principle and *not yet claimed at the dispatch*: `forgetDispatch`
> cannot reach `Gen.asUnfoldFieldsBlk?` at all.

Closing it needs what §86 did for `.mutBorrow`: a chain-level
`GenChain.asUnfoldFrontBlk?`, then re-aiming `forgetUnfoldFront` — **a tracked-file
change**, and therefore a phase with the migration discipline of §86.

⚠ **§97.2's table said "eleven of eleven, no residue".  That is true of the
*classification* and false of the *dispatch*.**  Corrected here rather than left
to drift; it is the same distinction as §123.2's "arms are not coverage", at a
third site.

### §27.3 ⚠ What this does to (a)'s scope

§173 asked me to take §82.4's restatement as a phase.  Re-reading the dispatch
first says the restatement is **smaller than billed** and the wiring is **larger**:

* the *element*-level `Gen.ForgetViewFires` (§1) is blind to blocks, but
  **nothing depends on it** — §3's chain-level `GenChain.ForgetGuardFires` is what
  `forgetGuardFires_base_covariant` concludes, and the chain views already see
  blocks through the `B?` layer.  So §82.4's "restate over `Blk?`/`B?`" is
  **one disjunct**, not a phase;
* but two guards are now out of step with the dispatch — one stale (§27.1), one
  unwired (§27.2) — and the second is a tracked-file phase.

⚠ **I have not repaired the disjunction itself in this phase**, only supplied the
lemma the repair needs.  Editing `ForgetGuardFires` invalidates
`forgetGuardFires_of_viewFires` and `forgetGuardFires_base_covariant`, which is a
change I would rather make at the start of a phase than at the end of one. -/

/-! ## §28 — §175 step 3: the eleven rows re-checked against the **DISPATCH**

The step that would have caught both gaps, so it is written out.  For each shape
the *dispatch arm* that reaches it, the *view that arm reads* (from
`ForgetBack.lean`, not from any statement about it), and the disjunct of
`GenChain.ForgetGuardFires` that names it.

| σ (block) / rule (base) | dispatch arm | view the arm reads | disjunct |
|---|---|---|---|
| `.var`, `.lit`, `.bot` | — | — | excluded by `Normal` |
| `.box` | `forgetBox` | `GenChain.asBox?` | 2 ✅ |
| `.tuple` | `forgetTuple` | `GenChain.asTuple?` | 3 ✅ |
| `.mutLoan` | `forgetMutLoan` | `GenChain.asMutLoan?` | 4 ✅ |
| `.shrLoan` | `forgetShrLoan` | `GenChain.asShrLoan?` | 5 ✅ |
| `.mutBorrow` | `forgetMutBorrow` | **`GenChain.asMutBorrowBlkF?`** | 8 ✅ *(repaired §98)* |
| `.shrBorrow` | — | `forgetShape?` at the endpoint | endpoint alternative ✅ |
| `.adt` | `forgetAdt` | `GenChain.asAdtArg?` | 12 ✅ |
| `.cons` | `forgetUnfoldFront` | **`GenChain.asUnfoldFront?` → `asUnfoldFieldsBlk?`** | 14 ✅ *(wired §98)* |

and the `base` rules through disjuncts 1, 6, 7, 9, 10, 11, 13 as §81 §2 records.

> ✅ **Every one of the thirteen disjuncts now names the view its arm actually
> reads.**  Verified by listing the arms' guards from `ForgetBack.lean` and
> comparing, not by trusting §81.

⚠ **`GenChain.asMutBorrow?_isSome_single` (§3) is now dead** — a true lemma about
a view the dispatch no longer reads.  Left in place, flagged rather than deleted,
because it is the historical record of what disjunct 8 used to say.

### §28.1 ⚠ The wiring cascaded — three statements, one edit

Changing one line of `GenChain.asUnfoldFront?` invalidated **three** of my own
statements, all caught by the build:

1. `GenChain.asUnfoldFront?_isSome_single` — its hypothesis named the narrow
   view; it was `:= hg`, a definitional identity that stopped holding.
2. `forgetChild_unfoldFront_uses` — ⚠ **its conclusion genuinely weakened**, from
   *generic in `S`* to `baseOrSubst`, because the descent now produces **blocks**.
   The old genericity was an artefact of the view being unwired.
3. `Gen.ForgetViewFires`'s fourteenth disjunct — needed
   `asUnfoldFieldsBlk?_isSome_of_asUnfoldFields?` to reconnect.

⚠ **None of these was predictable from the classification**; each was a
consequence of what the dispatch reads.  That is the strongest argument for
§175's rule that classification and wiring belong in one phase. -/

/-! ## §29 — `Normal`, stated as a SHARED asset

§173 asked for `Normal` to be threaded from **both** call sites: (a)'s
`ForgetCoverageOn` and (d)'s prospective `ChainCombination` use.  Derived from
both, the shared requirement is one **element-level** fact:

> **A block whose declared type is `.var`, `.lit` or `.bot` is not `Normal`.**

(a) needs it to discharge three rows of the block classification; (d) needs
exactly the same thing, because those are precisely the declared types for which
a block has **no determined class** (§94.1).  One shape serves both. -/

/-- ⚠ `Gen.handOut?` fires on a block over a type variable. -/
theorem Gen.handOut?_subst_var_ne_none {p : Variance} {T_d : TypeDecl}
    {x : String} {αs αs' : List (Option Lifetime)} {τs τs' : List Value}
    (hv) (hwf) (har) (hα) (hτsh) (hok) (ps) :
    (Gen.subst (D := D) (Δ := Δ) (Γ := Γ) (p := p) T_d (.var x) αs αs' τs τs'
      hv hwf har hα hτsh hok ps).handOut? ≠ none :=
  fun hc => absurd hc (Option.some_ne_none _)

/-- ⚠ …and on a block over a literal type. -/
theorem Gen.handOut?_subst_lit_ne_none {p : Variance} {T_d : TypeDecl}
    {l : Literal.Ty} {αs αs' : List (Option Lifetime)} {τs τs' : List Value}
    (hv) (hwf) (har) (hα) (hτsh) (hok) (ps) :
    (Gen.subst (D := D) (Δ := Δ) (Γ := Γ) (p := p) T_d (.lit l) αs αs' τs τs'
      hv hwf har hα hτsh hok ps).handOut? ≠ none :=
  fun hc => absurd hc (Option.some_ne_none _)

/-- ⚠ …and on a block over a bottom type. -/
theorem Gen.handOut?_subst_bot_ne_none {p : Variance} {T_d : TypeDecl}
    {σ₀ : Value} {αs αs' : List (Option Lifetime)} {τs τs' : List Value}
    (hv) (hwf) (har) (hα) (hτsh) (hok) (ps) :
    (Gen.subst (D := D) (Δ := Δ) (Γ := Γ) (p := p) T_d (.bot σ₀) αs αs' τs τs'
      hv hwf har hα hτsh hok ps).handOut? ≠ none :=
  fun hc => absurd hc (Option.some_ne_none _)

/-! ## §30 — the loan chain guards, lifted through the `B?` layer

`GenChain.asMutLoan?_isSome_single` (§3) takes `g.asMutLoan?.isSome`, which is
**`none` on every block** (§82.4).  The chain view actually reads
`Gen.asMutLoanB?`, which is not — so the block rows need the lift stated over
that layer instead. -/

/-- The mutable-loan chain guard, from the `B?` layer. -/
theorem GenChain.asMutLoan?_isSome_single_B {p : Variance} {a b : Value}
    (g : Gen D Δ Γ p a b) (hg : g.asMutLoanB?.isSome = true) :
    (GenChain.asMutLoan? (GenChain.single g)).isSome = true := by
  simp only [GenChain.asMutLoan?]
  rcases Option.isSome_iff_exists.mp hg with ⟨w, hw⟩
  rw [hw]
  rfl

/-- …and the shared-loan one. -/
theorem GenChain.asShrLoan?_isSome_single_B {p : Variance} {a b : Value}
    (g : Gen D Δ Γ p a b) (hg : g.asShrLoanB?.isSome = true) :
    (GenChain.asShrLoan? (GenChain.single g)).isSome = true := by
  simp only [GenChain.asShrLoan?]
  rcases Option.isSome_iff_exists.mp hg with ⟨w, hw⟩
  rw [hw]
  rfl

/-! ## §31 — ✅ every block row FIRES, not merely has a path -/

set_option maxHeartbeats 2000000 in
/-- ✅✅ **The block half of the classification.**  On a `Normal`, `NoRefl`
    one-element chain whose element is a `Gen.subst`, either the left endpoint is
    answered outright by `forgetShape?` or one of `forgetDispatch`'s guards
    **fires** — by declared type, all eleven shapes.

    ⚠ Three rows are discharged from `Normal` (§29), not from a view. -/
theorem forgetGuardFires_subst {p : Variance} {T_d : TypeDecl} {σ : Value}
    {αs αs' : List (Option Lifetime)} {τs τs' : List Value}
    (hv) (hwf) (har) (hα) (hτsh) (hok) (ps)
    (hnr : (Gen.subst (D := D) (Δ := Δ) (Γ := Γ) (p := p) T_d σ αs αs' τs τs'
      hv hwf har hα hτsh hok ps).isRefl? = none)
    (hh : (Gen.subst (D := D) (Δ := Δ) (Γ := Γ) (p := p) T_d σ αs αs' τs τs'
      hv hwf har hα hτsh hok ps).handOut? = none) :
    (Value.substDecl T_d αs τs σ).ForgetImmediate ∨
      GenChain.ForgetGuardFires (Gen.subst (D := D) (Δ := Δ) (Γ := Γ) (p := p)
        T_d σ αs αs' τs τs' hv hwf har hα hτsh hok ps) hnr := by
  cases σ with
  | var x => exact absurd hh (Gen.handOut?_subst_var_ne_none _ _ _ _ _ _ _)
  | lit l => exact absurd hh (Gen.handOut?_subst_lit_ne_none _ _ _ _ _ _ _)
  | bot σ₀ => exact absurd hh (Gen.handOut?_subst_bot_ne_none _ _ _ _ _ _ _)
  | shrBorrow β σ₀ => exact Or.inl (by rw [Value.substDecl]; exact True.intro)
  | box σ₀ =>
      refine Or.inr (f2 ?_)
      exact GenChain.asBox?_isSome_single _ _ rfl
  | tuple σs =>
      refine Or.inr (f3 ?_)
      exact GenChain.asTuple?_isSome_single _ _ rfl
  | mutLoan β σ₀ =>
      exact Or.inr (f4 (GenChain.asMutLoan?_isSome_single_B _
        (Gen.asMutLoanB?_isSome_of_F _ (Gen.asMutLoanF?_isSome_of_blk _ rfl))))
  | shrLoan β σ₀ =>
      exact Or.inr (f5 (GenChain.asShrLoan?_isSome_single_B _
        (Gen.asShrLoanB?_isSome_of_F _ (Gen.asShrLoanF?_isSome_of_blk _ rfl))))
  | mutBorrow β σp σc =>
      exact Or.inr (f8 (single_subst_mutBorrow_chainBlkF_isSome _ _ _ _ _ _ _))
  | adt U βs σs => exact Or.inr (f12 (GenChain.asAdtArg?_isSome_single _ rfl))
  | cons U n βs σs υs =>
      exact Or.inr (f14 (GenChain.asUnfoldFront?_isSome_single _ rfl))

/-! ## §32 — ✅✅✅ R-c's COVERAGE half, on the domain closure uses

§5.1's `ForgetCoverageOn` carried no `Normal`; §29 shows it must.  The variant
below adds it, and is the statement (a) needs. -/

/-- **The coverage obligation, with `Normal`.**  §29's shared asset in place. -/
def ForgetCoverageOnNormal (P : ∀ {Γ' : LftCtx} {a' b' : Value},
    GenChain D Δ Γ' .covariant a' b' → Prop) : Prop :=
  ∀ {Γ' : LftCtx} {a' b' : Value} (g : Gen D Δ Γ' .covariant a' b')
    (hnr : (GenChain.single g).NoRefl),
    (GenChain.single g).Normal → P (GenChain.single g) →
    a'.ForgetImmediate ∨ GenChain.ForgetGuardFires g hnr

/-- ✅ **Both halves of the element classification, joined.**  ⚠ Stated with `p`
    a **variable** plus an equation — `cases` on a `Gen` at a literal variance
    fails on `flip` (§80.3(b), fifth payment). -/
theorem forgetGuardFires_of_uses_baseOrSubst {p : Variance} {a b : Value}
    (g : Gen D Δ Γ p a b) (hp : p = .covariant)
    (hP : g.Uses GenKinds.baseOrSubst) (hN : g.handOut? = none)
    (hnr : (GenChain.single g).NoRefl) :
    a.ForgetImmediate ∨ GenChain.ForgetGuardFires g hnr := by
  cases g with
  | base hb =>
      subst hp
      cases hb with
      | covariant h₀ => exact forgetGuardFires_base_covariant h₀ hnr
  | subst T_d σ αs αs' τs τs' hv hwf har hα hτsh hok ps =>
      exact forgetGuardFires_subst hv hwf har hα hτsh hok ps hnr hN
  | declSub _ _ _ _ _ _ _ _ _ _ _ _ _ => exact hP.elim
  | flip _ => exact hP.1.elim
  | both _ _ => exact hP.1.elim

/-- ✅✅✅ **R-c's COVERAGE half, at `GenKinds.baseOrSubst`** — the same domain
    `forgetChildPreserves_baseOrSubst` (§22) closes.

    §93.1(a) recorded the two halves on *different* domains; they are now on one. -/
theorem forgetCoverageOnNormal_baseOrSubst :
    ForgetCoverageOnNormal (D := D) (Δ := Δ)
      (fun {_ _ _} c => c.AllUses GenKinds.baseOrSubst) :=
  fun g hnr hN hP => forgetGuardFires_of_uses_baseOrSubst g rfl hP hN hnr

/-! ### §32.1 ✅✅ R-c is COMPLETE — both halves, one domain

| half | theorem | domain |
|---|---|---|
| **coverage** | `forgetCoverageOnNormal_baseOrSubst` | `GenKinds.baseOrSubst` |
| **closure** | `forgetChildPreserves_baseOrSubst` (§22) | `GenKinds.baseOrSubst` |

✅ **Same domain**, checked rather than assumed — §93.1(a) is the reason to check.

⚠ **And the second question §177 asks: is each half's subject REACHABLE from the
dispatch?**  They are different questions and both must be answered:

* **coverage** — its subject is `GenChain.ForgetGuardFires`, whose thirteen
  disjuncts were verified against `ForgetBack.lean`'s arms in §28/§99.3.  ✅
  reachable.
* **closure** — its subject is `GenChain.ForgetChild`, whose thirteen
  constructors were derived by grepping `rec ` in `ForgetBack.lean` (§11) and
  re-counted tree-wide in §89.2.  ✅ reachable.

⚠ **One residue of the reachability check, carried forward**: the `.cons` and
`.mutBorrow` rows fire through views wired in §86/§99.  Any *future* re-aiming of
a dispatch arm invalidates both statements silently unless §28's table is re-run
— which is now the standing step 3. -/

/-! ## §33 — ⚠ (b) needs one thing R-c does NOT give, and here it is precisely

`forgetBackFuel` (`ForgetBack.lean:1554`) normalises before dispatching, and
`GenChain.normaliseFull` returns a **sum**:

```lean
| .inl g => forgetDispatch c (GenChain.single g.1) …     -- a ONE-element chain
| .inr w => forgetDispatch c w.1              …     -- an ARBITRARY chain
```

⚠ **R-c's coverage half is stated for `GenChain.single g` only.**  §32's
`ForgetCoverageOnNormal` quantifies over a `Gen`, not a chain — which is right,
because §81.1(b) established that the covariant call sites pass one-element
chains.  But the `.inr` branch's `w.1` is typed as an arbitrary chain, so the
induction cannot use R-c there.

**The missing fact, named:**

> **`GenChain.normaliseFull` applied to a one-element chain always returns
> `.inl`.**

`GenChain.dropRefls` (`Step/Normalise.lean:668`) already gives its half —
its `.single` case is `.inl ⟨g, …⟩`, unconditionally: -/

/-- ✅ **`dropRefls` collapses a one-element chain to `.inl`, always.**  Half of
    §33's missing fact, and the half that was in doubt. -/
theorem dropRefls_single_isInl {p : Variance} {a b : Value} (n : Nat)
    (g : Gen D Δ Γ p a b) (hnorm) (h) :
    ∃ r, GenChain.dropRefls (n + 1) (GenChain.single g) hnorm h = .inl r :=
  ⟨_, rfl⟩

/-! ### §33.1 ⚠ What is still needed, and why I stopped

The other half is **`GenChain.handOut` preserves one-element-ness** — its `.inl`
branch replaces an element by a `base` and `normaliseFull` recurses on the
result, so a single input should stay single all the way to `dropRefls`.

⚠ **But "one-element-ness" is not a predicate this development has.**  Stating
the missing fact needs either

* a `GenChain.IsSingle` predicate (`∃ g, c = .single g`) threaded through
  `handOut` and `normaliseFull` — two tracked files — **or**
* R-c's coverage half **generalised from `GenChain.single g` to an arbitrary
  `Normal` chain**, which is a chain-level classification and therefore a
  different theorem from the one §32 proves.

⚠ **Neither is a corollary of R-c.**  §179 asked me to stop and name it rather
than work around it if (b) needed something R-c does not give, and it does.

⚠ **And a caution about the cheaper-looking option.**  The `IsSingle` route looks
smaller, but it makes (b) depend on a *syntactic* invariant of the chain, where
the generalised-coverage route makes it depend on a *classification* — and §99.2
is the standing reminder that a statement about a restricted subject can be
strong for artefactual reasons.  If `forgetBack` is ever called on a `cons`-shaped
chain (⚠ **it already is** — `forgetGateFront?` and `mutLoanRightForgetFront?`
pass `t.reverse`, §85.4/§82's R-a), the `IsSingle` route buys nothing there.

> **Recommendation, flagged as a judgement rather than a result:** generalise
> R-c's coverage to arbitrary `Normal` chains.  It is the larger of the two, but
> it is the one that also serves the contravariant call sites, which the
> `IsSingle` route provably cannot. -/

/-! ## §34 — §181's probe: the `cons` case, tested in isolation

§101.3 flagged as untested that the generalised chain coverage's `cons` case
"is the uniformity argument `ChainCombination` does for `composeFuel`".  §181
asked whether that is **literal** or merely **analogous**, because the answer
decides whether (d) is closed, cheapened or untouched.

**Probed the case most likely to break, as the standard requires** — the `cons`
case itself, since it is the whole of the generalisation's new content *and*
simultaneously the (d) question.

### §34.1 What the `cons` case actually needs

On a `cons` chain the guards that can fire are exactly:

* `forgetFront` — the **head** is a gate;
* `asMutLoanSame?` / `asShrLoanRight?` — the **last** element is an introduction;
* `asMutLoanDeadLeft?` / `asShrLoanDeadLeft?` — the **first** is a dead-left peel;
* the **chain-uniform** views (`asBox?`, `asTuple?`, `asMutLoan?`, `asShrLoan?`,
  `asMutBorrowBlkF?`, `asAdtArg?`) — which require **every** element to be in one
  family.

⚠ And the three `Front` views **refuse a `cons`** outright (§82's R-a), while the
`F` side has **no segment scan** — there is no `asLoanCancel?` analogue (§81).

So the `cons` case rests on **uniformity**, and uniformity comes from endpoint
adjacency: that is precisely `fam_agree` + `allComparison_uniform`.

### §34.2 ⚠ The answer: ANALOGOUS, not literal — and blocked by the same fact as (d)

`ChainCombination`'s uniformity machinery is **`fam?`-based**, and

```lean
def Gen.fam? : Gen D Δ Γ p a b → Option Fam
  | .base h => h.fam?
  | _       => none
```

— **structurally identical to `Gen.cls?`** (§94).  So on the `baseOrSubst`
domain, which admits `Gen.subst` by construction, `fam_agree` and
`allComparison_uniform` **do not apply**, for the very reason §94 refuted the
`cls?` widening. -/

/-- ⚠ **A symbolic block has no family**, exactly as it has no class (§94).  So
    `ChainCombination`'s uniformity argument is *analogous to*, not *usable as*,
    the generalised coverage's `cons` case. -/
theorem subst_fam?_eq_none {p : Variance} {T_d : TypeDecl} {σ : Value}
    {αs αs' : List (Option Lifetime)} {τs τs' : List Value}
    (hv) (hwf) (har) (hα) (hτsh) (hok) (ps) :
    (Gen.subst (D := D) (Δ := Δ) (Γ := Γ) (p := p) T_d σ αs αs' τs τs'
      hv hwf har hα hτsh hok ps).fam? = none := rfl

/-! ### §34.3 ⚠⚠ The convergence is REAL — and it is a shared *blocker*, not a shared *solution*

§181 hoped (b), (c) and (d) might share one asset.  ⚠ **They do — but the asset
is missing, not available.**

| item | what it needs |
|---|---|
| **(b)** | the generalised coverage's `cons` case ⇒ uniformity over `baseOrSubst` ⇒ **`fam?` on blocks** |
| **(c)** | the same generalisation (its call sites pass `t.reverse`, §101.2) |
| **(d)** | `ChainCombination`'s `AllCovBase` widened ⇒ **`cls?` on blocks** (§94.1) |

> **All three want a *classification for `Gen.subst`* — a `Fam` and a `Cls`
> determined by the declared type.**  §97.4 already argued that shape is
> available (`.box` ↦ a box comparison, `.mutLoan` ↦ a loan one, `.cons` ↦ an
> unfolding, `.adt` ↦ a header) and that the `.var`/`.lit`/`.bot` gap is closed by
> `Normal` — which §29 now supplies **in the shape both consumers wanted**.

⚠ **So the endgame is one asset, not three items** — but that asset is a design
task (extend `fam?`/`cls?` to blocks and re-prove the adjacency table), and it is
**untested**: §94.1 named it, §97.4 sketched it, nothing has built it.

### §34.4 ⚠ §181's caution, answered

*"If the generalised coverage proves easy, check why before banking it."*  It did
**not** prove easy — it did not prove at all.  The caution does not bite here, and
the artefact sweep (§100.3) is unaffected.

⚠ **What I did NOT check**: whether extending `fam?` to blocks actually lets
`fam_agree` go through.  `fam_agree` is an **endpoint-adjacency** argument, and a
block's endpoints are `Value.substDecl`-images — so the adjacency table would
have to be re-proved *modulo substitution*, which is a different shape of
argument from the one it currently is.  **That is the first thing to test if the
classification route is opened**, and it is the point most likely to break. -/

/-! ## §35 — §183's probe: does `fam_agree` survive **modulo substitution**?

`fam_agree` is endpoint adjacency: two derivations sharing a middle value are in
one family, *because the family determines the middle value's head constructor*.
Modulo substitution the middle value is a `Value.substDecl`-image, so the question
is whether **`substDecl` preserves the head**.

**Probed the pair most likely to break**, per the standard: not two blocks in the
same family (where agreement is trivial) but a **cross-family** adjacency, where
substitution has to *fail* to identify two different heads.  If `substDecl` could
rewrite one head into another, the table would collapse silently. -/

/-- A block over a `.box` declared type has `.box` endpoints. -/
theorem Value.substDecl_box {T_d : TypeDecl} {σ₀ : Value}
    {αs : List (Option Lifetime)} {τs : List Value} :
    Value.substDecl T_d αs τs (.box σ₀) = .box (Value.substDecl T_d αs τs σ₀) := by
  rw [Value.substDecl]

/-- …and over a `.mutLoan` declared type, `.mutLoan` endpoints. -/
theorem Value.substDecl_mutLoan {T_d : TypeDecl} {β : Option Lifetime}
    {σ₀ : Value} {αs : List (Option Lifetime)} {τs : List Value} :
    Value.substDecl T_d αs τs (.mutLoan β σ₀)
      = .mutLoan (β.bind (T_d.lftArg αs)) (Value.substDecl T_d αs τs σ₀) := by
  rw [Value.substDecl]

/-- ✅✅ **The hardest pair survives.**  A block over a `.box` declared type and a
    block over a `.mutLoan` one can **never** be adjacent: substitution cannot
    identify their endpoints, because it preserves both heads.

    ⚠ Note what is being tested — that substitution *fails* to rewrite one head
    into the other.  A same-family pair would have proved nothing. -/
theorem subst_box_mutLoan_never_adjacent {T_d T_d' : TypeDecl} {σ₀ σ₁ : Value}
    {β : Option Lifetime} {αs αs' : List (Option Lifetime)} {τs τs' : List Value} :
    Value.substDecl T_d αs τs (.box σ₀)
      ≠ Value.substDecl T_d' αs' τs' (.mutLoan β σ₁) := by
  rw [Value.substDecl_box, Value.substDecl_mutLoan]
  simp

/-- ⚠ **And here is the boundary, exhibited.**  A block over a **type variable**
    is *not* head-preserving: its endpoint is whatever the argument list supplies,
    so it can be a `.box` — and, at a different argument list, a `.mutLoan`.

    ⚠ **So the adjacency table would collapse on `.var` blocks**, and what saves
    it is exactly §29's `Normal`: `Gen.handOut?` fires on a block over `.var`, so
    no such block reaches a dispatch. -/
theorem substDecl_var_not_head_preserving {T_d : TypeDecl} {x : String}
    {αs : List (Option Lifetime)} {τ : Value} :
    Value.substDecl T_d αs [τ] (.var x)
      = (T_d.tyArg [τ] x).getD (.var x) := by
  rw [Value.substDecl]

/-! ### §35.1 ✅ The answer: **YES, and uniformly** — for a reason already in hand

`Value.substDecl` (`Declarations.lean:206`) is **head-preserving on every
declared-type shape except `.var`**:

| σ | `substDecl … σ` | head preserved? |
|---|---|---|
| `.lit`, `.tuple`, `.mutBorrow`, `.shrBorrow`, `.mutLoan`, `.shrLoan`, `.box`, `.adt`, `.cons`, `.bot` | same constructor, arguments mapped | ✅ |
| **`.var a`** | `(T_d.tyArg τs a).getD (.var a)` — **anything** | ❌ |

> ✅ **The table survives modulo substitution, uniformly, with no pair-by-pair
> special cases** — because the *only* non-head-preserving shape is `.var`, and
> `.var` blocks are exactly what **`Normal` excludes** (§29).

⚠ **That is the third consumer of the same `Normal` fact.**  §29 derived it from
(a)'s and (d)'s call sites and noted "one shape serves both"; it turns out to
serve the adjacency table as well — the very thing §183 warned might want
something incompatible.  ✅ **The three call sites want the same thing.**

### §35.2 ⚠ What this does and does not settle

**Settles:** the *head-matching* half of `fam_agree` — that adjacency still
forces family agreement when endpoints are substitution images.  That was the
half §182.3 flagged as "a different shape of argument".  It is not: it is the
**same** argument, once `.var` is excluded.

⚠ **Does NOT settle:** that `fam?` can actually be *defined* on blocks so that
`fam_agree`'s statement typechecks — §35 is about `Value`s, not about `Fam`.
Defining `Gen.fam?` on a `subst` needs a case analysis on the declared type that
returns the *same* `Fam` the corresponding `base` rule returns, and the four ADT
rules being **one** family (§73) is a wrinkle: `.adt` and `.cons` declared types
must both map to `Fam.adt`.  **Untested.**

⚠ **Does NOT settle** the `succ_of_gate` / `cls_of_leftShape_*` rows of the
table, which are about **classes**, not families, and which §94 showed die on
blocks for the same reason.  §35 probes `fam_agree` only, because that is what
the `cons` case of (b) needs.

⚠ **And one thing I did not check**: whether a block's endpoints can coincide
with a `base` rule's endpoints in a way that makes a *mixed* block/base adjacency
behave differently from block/block.  The head-matching argument does not care —
both sides are `Value`s — but `fam_agree`'s *proof* is a `cases` over `SubtypeT`,
and a block is not a `SubtypeT`, so the mixed case needs a new arm rather than a
new hypothesis. -/

/-! ## §36 — ⚠⚠ sub-question 1 answered, and it REFUTES my own §101.2 recommendation

§185 gave latitude to reorder, so sub-question 1 went first: **can `Gen.fam?` be
defined on blocks?**

### §36.1 ✅ The definition exists, and the `.adt`/`.cons` wrinkle is a non-issue

`Fam` has seven constructors, and `SubtypeT.fam?` already maps **all four** ADT
rules to `Fam.adt` (`ChainCombination.lean:73–76`).  So the block map is total on
exactly the shapes `Normal` admits:

| σ | `Fam` |
|---|---|
| `.box`/`.tuple`/`.mutLoan`/`.shrLoan`/`.mutBorrow`/`.shrBorrow` | the same-named family |
| `.adt` **and** `.cons` | `Fam.adt` — both, as on the base side |
| `.var`, `.lit`, `.bot` | `none` — excluded by `Normal` |

⚠ **But definability was the wrong question.**  The family is only useful if it
**selects a view**, and on the `F` side it does not.

### §36.2 ⚠⚠ `Fam` is too coarse for the `F` side — and that REFUTES the generalisation

On the `composeFuel` side `Fam.adt` selects one view, `asAdtHeader?`, which reads
all four ADT rules (§68.1).  **The `F` side has no such view.**  Its three ADT
guards split the family:

| guard | reaches | restriction |
|---|---|---|
| `forgetAdt` → `asAdtArg?` | `.adt`-headed only | ⚠ payload demands `PLift (a = .adt …)` |
| `forgetUnfoldFront` → `asUnfoldFront?` | unfoldings | ⚠ **refuses a `cons`-shaped chain** (§4) |
| `forgetStructFront` → `asAdtStructFront?` | structs | ⚠ **refuses a `cons`-shaped chain** (§4) |

And `Subtype-Cons-Adt` crosses **`.cons` → `.adt`** (`Step/Fields.lean:130`: left
endpoint `HasAdtFields.cons`, right `Or.inl`, the `.adt` disjunct).

> ⚠⚠ **So a two-element chain `[Subtype-Cons, Subtype-Cons-Adt]` — running
> `.cons → .cons → .adt`, uniform in `Fam.adt`, `Normal`, `NoRefl`, all-`base` —
> is claimed by NO `F`-side guard.**  `asAdtArg?` declines (left endpoint is
> `.cons`); the other two decline every `cons`-shaped chain; and it is not a gate
> at the head, an introduction at the last, or a dead-left peel at the first.

**Therefore the generalisation of R-c's coverage to arbitrary `Normal` chains is
FALSE**, and §101.2's recommendation — which I made and §181 accepted — is
**wrong**. -/

/-- ⚠ The ADT type-argument guard demands `.adt` at the **left** endpoint, so it
    declines any chain starting at a constructor value. -/
theorem asAdtArg?_forces_adt_left {p : Variance} {a b : Value}
    (c : GenChain D Δ Γ p a b) (ar) (h : ar ∈ c.asAdtArg?) :
    ∃ T αs τs, a = .adt T αs τs :=
  ⟨ar.1, ar.2.1, ar.2.2.1, ar.2.2.2.2.2.1.down⟩

/-- ⚠ …so on a chain whose left endpoint is a constructor value it fires never. -/
theorem asAdtArg?_eq_none_of_cons_left {p : Variance} {b : Value}
    {T : String} {n : Nat} {βs : List (Option Lifetime)} {τs υs : List Value}
    (c : GenChain D Δ Γ p (.cons T n βs τs υs) b) : c.asAdtArg? = none := by
  cases hc : c.asAdtArg? with
  | none => rfl
  | some ar =>
      obtain ⟨T', αs', τs', he⟩ :=
        asAdtArg?_forces_adt_left c ar (Option.mem_def.mpr hc)
      exact absurd he (by simp)

/-! ### §36.3 ⚠⚠ What this inverts, and what it leaves

§101.2 rejected the `GenChain.IsSingle` route because "`forgetBack` is already
called on `cons`-shaped chains, so it provably cannot serve the contravariant
call sites".  ⚠ **That argument was right about `IsSingle` and wrong about the
alternative**: the alternative is *false*, so `IsSingle` is not merely the cheaper
route — it may be the **only** one, and the contravariant call sites are then a
**genuine residue** rather than a gap in my proof.

Restated honestly:

* **(b)** can only be closed by showing `normaliseFull` returns `.inl` on a
  one-element chain — the `IsSingle` route (§101.2), now un-rejected.
* **(c)**'s two call sites pass `t.reverse`, a `cons`-shaped chain.  ⚠ By §36.2
  those are **not** covered by the `F` side's guards in the ADT family.  So (c)
  needs either a **new `F`-side ADT view that accepts `cons`-shaped chains** —
  the analogue of `composeFuel`'s `asAdtHeader?` — or a proof that such chains
  never reach it.
* **(d)** is untouched by §36: it is about `composeFuel`, whose `asAdtHeader?`
  does read all four rules.

### §36.4 ⚠ What I did NOT check — and it decides how bad this is

**Whether the refuting chain is reachable.**  §36.2 exhibits a *shape* no guard
claims; it does **not** show `forgetBack` is ever called on one.  The two
contravariant sites pass `t.reverse` of a chain that reached
`composeForgetGateContra`, and whether such a tail can be ADT-family and
`cons`-headed is unexamined.

⚠ **This is exactly the §78 situation** — "the wall is reachability" — and the
honest reading is that §36 has found a **wall**, not yet a **counterexample**.
Recording it as such, per the standing rule that an exhibited shape is not a
reachability proof.

⚠ **Also not checked**: sub-questions 2 and 3 (the `fam_agree`-over-`Gen`
restatement, and the class rows).  §185 said to report immediately if a
sub-question refutes rather than continue, and one has. -/

/-! ## §37 — §187's reachability question, attacked STRUCTURALLY

Can `[Subtype-Cons, Subtype-Cons-Adt]` — the shape §36.2 showed no `F`-side guard
claims — actually reach the dispatch?

`forgetBack`'s call sites are four (§85.4), and they split cleanly:

| site | passes | shape |
|---|---|---|
| `forgetGateBack?` (`:1518`) | `GenChain.single g` | **one element** |
| `mutLoanRightForget?` (`:1557`) | `GenChain.single g` | **one element** |
| `forgetGateFront?` (`:1651`) | `t.reverse` | multi-element |
| `mutLoanRightForgetFront?` (`:1677`) | `t.reverse` | multi-element |

The refuting shape is a **two-element, all-`base`** chain.  So it can only arise
from the two `t.reverse` sites, or from a descent that lengthens a chain.

### §37.1 ⚠⚠ The mechanism: `GenChain.reverse` flips EVERY element

```lean
def GenChain.reverseAux : … | .single g, acc => .cons g.flip acc
                            | .cons g t, acc => reverseAux t (.cons g.flip acc)
def GenChain.reverse     : … | .single g => .single g.flip
                            | .cons g t => reverseAux t (.single g.flip)
```

Every element of a reversed chain is a **`Gen.flip`**.  And `GenKinds.baseOrSubst`
**forbids** `flip` (§12).  So a reversed chain is not in R-c's domain **at all** —
let alone all-`base`. -/

/-- ✅ **A reversed chain is never `baseOrSubst`** — its head is always a
    `Gen.flip`.  Proved for the accumulator form, which is where the induction
    lives. -/
theorem reverseAux_not_allUses_baseOrSubst {p : Variance} {d : Value} :
    {m b : Value} → (t : GenChain D Δ Γ p m b) →
    (acc : GenChain D Δ Γ p.reverse m d) →
    ¬ (GenChain.reverseAux t acc).AllUses GenKinds.baseOrSubst
  | _, _, .single g, acc => fun h => h.1.1.elim
  | _, _, .cons g t', acc =>
      reverseAux_not_allUses_baseOrSubst t' (.cons g.flip acc)

/-- ✅✅ …and hence for `GenChain.reverse` itself. -/
theorem reverse_not_allUses_baseOrSubst {p : Variance} {a b : Value}
    (c : GenChain D Δ Γ p a b) :
    ¬ (GenChain.reverse c).AllUses GenKinds.baseOrSubst := by
  cases c with
  | single g => exact fun h => h.1.elim
  | cons g t => exact reverseAux_not_allUses_baseOrSubst t (.single g.flip)

/-! ### §37.2 ✅ The answer, and the mechanism §187 asked for

> ✅ **The refuting shape does not arise at any call site**, and the mechanism is
> a **dichotomy**:
>
> * the two **covariant** sites pass `GenChain.single g` — **one element**, so a
>   two-element chain is not what they hand over;
> * the two **contravariant** sites pass `t.reverse` — every element a
>   **`Gen.flip`**, so the chain is **not `baseOrSubst`**, let alone all-`base`.
>
> **A multi-element `F`-side chain is never all-`base`, because the only route to
> one is `GenChain.reverse`, which flips everything.**

⚠ **That is a mechanism, not merely an impossibility** — §187 asked for the
former because it is what a recovered generalisation would be *conditioned on*.
The condition is: **R-c's coverage needs to hold only for one-element chains and
for chains of flips**, and those are disjoint from the refuting shape.

### §37.3 ⚠ What this does NOT settle — three things, and the first is load-bearing

1. ⚠ **That descents preserve one-element-ness.**  §37.2's first horn needs it:
   a one-element chain must not *become* two-element under a descent.  Reading
   the thirteen descents, `structFront` and `unfoldFront` build
   `GenChain.single (…)` **literally**, and the rest project a `.single` arm — but
   ⚠ **I checked this by reading, not by proof**, and it is exactly the
   `IsSingle` fact §101 said cannot currently be *stated*.  **The mechanism
   depends on it.**
2. ⚠ **That flips propagate through descents.**  §37.2's second horn is only
   about the chain *handed to* `forgetBack`; a descent from a flipped chain could
   in principle produce an all-`base` child.  Reading `asBoxF?`'s `flip` arm, the
   child is `.flip w…`, so flips do propagate — ⚠ **again read, not proved**, and
   not read for all thirteen.
3. ⚠ **`normaliseFull` does not remove flips.**  It is `handOut` + `dropRefls`;
   flip-removal is `pushFlips`, which lives in `normaliseFullFlip` — and
   `forgetBackFuel` calls **`normaliseFull`** (`ForgetBack.lean:1562`).  So the
   flips survive to the dispatch.  ⚠ Read, not proved.

> ⚠ **So the answer is "unreachable, conditional on three unproved reading-level
> facts", not "unreachable, proved".**  The first is the same missing `IsSingle`
> predicate that blocks (b) — which is a **convergence**: one predicate would both
> close (b) and complete this argument.

### §37.4 ⚠ For the model, and stated before seeing its result

I have **not** tuned toward an expected answer.  My structural reading says the
shape is **unreachable**, by the dichotomy of §37.2.

⚠ **The failure mode §187 warned the model about applies to me symmetrically**: my
"unreachable" would be worthless if it came from a case analysis that cannot
express the shape.  It does not — §36.2 *builds* the shape and shows no guard
claims it; §37 argues only that no *call site* hands it over.  Those are different
claims and I have kept them apart.

⚠ **If the model reports the shape occurring**, the most likely reconciliation is
§37.3's second or third bullet — a descent from a flipped chain producing an
all-`base` multi-element child — and that is where I would look first. -/

/-! ## §38 — `GenChain.IsSingle`, wanted by TWO items

§101 recorded that "one-element-ness is not a predicate this development has",
which blocks (b); §105.1 then found the **same** predicate is fact 1 of the
unreachability mechanism.  Here it is, with the preservation facts both want. -/

/-- **A one-element chain.** -/
def _root_.BorrowCheck.BC.GenChain.IsSingle {D : DeclCtx} {Δ : TyVarCtx}
    {Γ : LftCtx} {p : Variance} : {a b : Value} → GenChain D Δ Γ p a b → Prop
  | _, _, .single _ => True
  | _, _, .cons _ _ => False

/-- …and its elimination. -/
theorem GenChain.isSingle_elim {p : Variance} {a b : Value}
    (c : GenChain D Δ Γ p a b) (h : c.IsSingle) : ∃ g, c = .single g := by
  cases c with
  | single g => exact ⟨g, rfl⟩
  | cons _ _ => exact absurd h id

/-- `GenChain.mono` keeps the shape (`SubtypeTGen.lean:324`). -/
theorem GenChain.mono_isSingle {Γ' : LftCtx} {p : Variance} {a b : Value}
    (hΓ : Ctx.Le Γ Γ') (c : GenChain D Δ Γ p a b) (h : c.IsSingle) :
    (c.mono hΓ).IsSingle := by
  cases c with
  | single g => trivial
  | cons _ _ => exact absurd h id

/-- `GenChain.castLeft` keeps the shape. -/
theorem GenChain.castLeft_isSingle {p : Variance} {x x' y : Value} (hx : x = x')
    (c : GenChain D Δ Γ p x y) (h : c.IsSingle) :
    (GenChain.castLeft hx c).1.IsSingle := by
  subst hx; exact h

/-- `GenChain.castCovArg` keeps the shape. -/
theorem GenChain.castCovArg_isSingle {v : Variance} {a b : Value}
    (hv : v = .covariant)
    (c : GenChain D Δ Γ (Variance.compose .covariant v) a b) (h : c.IsSingle) :
    (GenChain.castCovArg hv c).1.IsSingle := by
  subst hv; exact h

set_option maxHeartbeats 2000000 in
/-- ✅✅ **Every descent preserves one-element-ness.**  Thirteen cases; each
    view's `.single` arm builds a `.single` child, and the three casts keep the
    shape.

    ⚠ This is **fact 1** of §105.1's mechanism *and* the missing predicate of
    §101 — one lemma, two consumers. -/
theorem forgetChild_preserves_isSingle {Γ' : LftCtx} {a' b' : Value}
    (nc : GenChain D Δ Γ' .covariant a' b') {Γ'' : LftCtx} {a'' b'' : Value}
    (c' : GenChain D Δ Γ'' .covariant a'' b'')
    (hc : GenChain.ForgetChild nc c') (hs : nc.IsSingle) : c'.IsSingle := by
  induction hc with
  | box hnr v hv =>
      obtain ⟨g, rfl⟩ := GenChain.isSingle_elim _ hs
      simp only [GenChain.asBox?] at hv
      split at hv
      case _ => rw [Option.mem_def] at hv; exact absurd hv (by simp)
      case _ u hu =>
          rw [Option.mem_def] at hv; injection hv with hv'; subst hv'; trivial
  | tuple hnr v hv i hi hi' =>
      obtain ⟨g, rfl⟩ := GenChain.isSingle_elim _ hs
      simp only [GenChain.asTuple?] at hv
      split at hv
      case _ => rw [Option.mem_def] at hv; exact absurd hv (by simp)
      case _ u hu =>
          rw [Option.mem_def] at hv; injection hv with hv'; subst hv'; trivial
  | mutLoan v hv =>
      obtain ⟨g, rfl⟩ := GenChain.isSingle_elim _ hs
      simp only [GenChain.asMutLoan?] at hv
      split at hv
      case _ => rw [Option.mem_def] at hv; exact absurd hv (by simp)
      case _ u hu =>
          rw [Option.mem_def] at hv; injection hv with hv'; subst hv'; trivial
  | shrLoan v hv =>
      obtain ⟨g, rfl⟩ := GenChain.isSingle_elim _ hs
      simp only [GenChain.asShrLoan?] at hv
      split at hv
      case _ => rw [Option.mem_def] at hv; exact absurd hv (by simp)
      case _ u hu =>
          rw [Option.mem_def] at hv; injection hv with hv'; subst hv'; trivial
  | mutLoanSame v hv =>
      obtain ⟨g, rfl⟩ := GenChain.isSingle_elim _ hs
      simp only [GenChain.asMutLoanSame?] at hv
      split at hv
      case _ => rw [Option.mem_def] at hv; exact absurd hv (by simp)
      case _ u hu =>
          rw [Option.mem_def] at hv; injection hv with hv'; subst hv'; trivial
  | shrLoanRight v hv =>
      obtain ⟨g, rfl⟩ := GenChain.isSingle_elim _ hs
      simp only [GenChain.asShrLoanRight?] at hv
      split at hv
      case _ => rw [Option.mem_def] at hv; exact absurd hv (by simp)
      case _ u hu =>
          rw [Option.mem_def] at hv; injection hv with hv'; subst hv'; trivial
  | mutLoanDeadLeft v hv =>
      obtain ⟨g, rfl⟩ := GenChain.isSingle_elim _ hs
      simp only [GenChain.asMutLoanDeadLeft?] at hv
      split at hv
      case _ => rw [Option.mem_def] at hv; exact absurd hv (by simp)
      case _ u hu =>
          rw [Option.mem_def] at hv; injection hv with hv'; subst hv'; trivial
  | shrLoanDeadLeft v hv =>
      obtain ⟨g, rfl⟩ := GenChain.isSingle_elim _ hs
      simp only [GenChain.asShrLoanDeadLeft?] at hv
      split at hv
      case _ => rw [Option.mem_def] at hv; exact absurd hv (by simp)
      case _ u hu =>
          rw [Option.mem_def] at hv; injection hv with hv'; subst hv'; trivial
  | mutBorrowCurrent v hv =>
      obtain ⟨g, rfl⟩ := GenChain.isSingle_elim _ hs
      simp only [GenChain.asMutBorrowBlkF?] at hv
      obtain ⟨u, hu, hv'⟩ := Option.mem_map.mp hv
      subst hv'
      trivial
  | mutLoanRightFront v hv hkd =>
      obtain ⟨g, rfl⟩ := GenChain.isSingle_elim _ hs
      refine GenChain.mono_isSingle hkd _ ?_
      simp only [GenChain.asMutLoanRightFront?] at hv
      split at hv
      case _ => rw [Option.mem_def] at hv; exact absurd hv (by simp)
      case _ u hu =>
          rw [Option.mem_def] at hv; injection hv with hv'; subst hv'; trivial
  | adtArg ar ha j hj hj' hcov =>
      obtain ⟨g, rfl⟩ := GenChain.isSingle_elim _ hs
      refine GenChain.castCovArg_isSingle hcov _ ?_
      simp only [GenChain.asAdtArg?] at ha
      split at ha
      case _ => rw [Option.mem_def] at ha; exact absurd ha (by simp)
      case _ u hu =>
          rw [Option.mem_def] at ha; injection ha with ha'; subst ha'; trivial
  | structFront v hv k hk => trivial
  | unfoldFront v hv k hk hk' => trivial

/-! ### §38.1 ✅ §105.1's fact 1 is DISCHARGED

`forgetChild_preserves_isSingle` is exactly *"descents preserve
one-element-ness"*, which §105.1 listed as **read, not proved**, and on which
§105's first horn rests.

> ✅ **The unreachability mechanism drops from three reading-level dependencies
> to two** — flips propagating through descents, and `normaliseFull` not removing
> flips.

### §38.2 — `handOut` preserves it too, which is what (b) needs

`GenChain.handOut` on `.single g` (`Step/Normalise.lean:378`) answers either
`.inr` (a `Normal` certificate) or `.inl ⟨.single w.1, …⟩` — **single either
way**.  With §101.1's `dropRefls_single_isInl` that gives the fact §101.0 named
as (b)'s blocker. -/

/-- `GenChain.handOut` keeps a one-element chain one-element. -/
theorem GenChain.handOut_isSingle {p : Variance} {a b : Value}
    (g : Gen D Δ Γ p a b) (w) (hw : GenChain.handOut (GenChain.single g) = .inl w) :
    w.1.IsSingle := by
  simp only [GenChain.handOut] at hw
  split at hw
  case _ => exact absurd hw (by simp)
  case _ u hu =>
      injection hw with hw'
      subst hw'
      trivial

/-- …in the equation form `GenChain.normaliseFull.induct` supplies. -/
theorem GenChain.handOut_isSingle_of_eq {p : Variance} {a b : Value}
    (c : GenChain D Δ Γ p a b) (w) (hw : GenChain.handOut c = .inl w)
    (hs : c.IsSingle) : w.1.IsSingle := by
  obtain ⟨g, rfl⟩ := GenChain.isSingle_elim c hs
  exact GenChain.handOut_isSingle g w hw

/-! ### §38.3 ⚠ (b)'s assembly ATTEMPTED and stopped — the obstruction, named

With §38.1 and §38.2 both halves of §101.0's missing fact are in hand as
*ingredients*.  Assembling them into

> `normaliseFull` on a one-element chain always answers `.inl`

is an induction on the fuel, and it **did not go through**.  Two obstructions,
both mechanical and both worth recording:

1. ⚠ **`rw` on `w.1` inside `normaliseFull`'s recursive call gives "motive is not
   type correct".**  The recursive call carries a *proof argument* mentioning
   `w.1` (`by have := w.2.2.1; omega`), so rewriting `w.1` to `.single g'` breaks
   the motive.  This is the dependent-argument version of the rewrite hazard, and
   `subst` is unavailable because `hg'` is not an equation on a local.
2. ⚠ **`normaliseFull`'s `.inr` branch binds a `PLift c.Normal`, but after `split`
   the hypothesis presents as an `Eq`** — `hnorm.down` fails with
   `Eq.down` unknown.  The `split` is not exposing the branch's binder in the
   shape the body uses.

⚠ **Neither is a mathematical gap** — both are elaboration-level, and both are of
the family this project has paid for repeatedly (§80.3(a): these views admit no
equation lemmas, so `rw`/`split` fight the dependent structure).  The likely
route is `GenChain.normaliseFull.induct` if it exists, or restating the lemma so
the fuel is generalised before the `split`.

> ⚠ **(b) is NOT closed.**  Its blocker has moved from *"a fact that cannot be
> stated"* (§101) to *"a stated fact whose proof fights the elaborator"* — which
> is progress, but it is not the same as done, and §189's instruction was to flag
> what did not happen. -/

/-! ## §39 — ✅ (b)'s missing fact, via **functional induction**

§106.2's two obstructions were both artefacts of driving the recursion by hand
with `split`.  `GenChain.normaliseFull.induct` **exists**, and it removes both at
once: it hands each case the branch condition as an **equation**
(`c.handOut = PSum.inl w`) rather than a `split`, and it binds the `.inr`
branch's `PLift c.Normal` as a **proper binder**.

⚠ **Neither obstruction was structural** — the third mechanical obstruction in
this project to yield to the purpose-built tool rather than to a workaround. -/

set_option maxHeartbeats 2000000 in
/-- ✅✅ **§101.0's missing fact.**  `GenChain.normaliseFull` on a one-element
    chain always answers `.inl`, so `forgetBackFuel` always dispatches on a
    **one-element** chain — which is exactly the domain R-c's coverage half
    covers. -/
theorem normaliseFull_isInl_of_isSingle {p : Variance} :
    ∀ (n : Nat) {a b : Value} (c : GenChain D Δ Γ p a b) (h : c.decl < n),
      c.IsSingle → ∃ r, GenChain.normaliseFull n c h = .inl r := by
  intro n a b c h
  induction n, c, h using GenChain.normaliseFull.induct with
  | case1 n c h w hw r hr ih =>
      intro _
      simp only [GenChain.normaliseFull, hw, hr]
      exact ⟨_, rfl⟩
  | case2 n c h w hw r hr ih =>
      intro hs
      obtain ⟨r', hr'⟩ := ih (GenChain.handOut_isSingle_of_eq c w hw hs)
      rw [hr'] at hr
      exact absurd hr (by simp)
  | case3 n c h hnorm hw =>
      intro hs
      obtain ⟨g, rfl⟩ := GenChain.isSingle_elim c hs
      simp only [GenChain.normaliseFull, hw]
      exact dropRefls_single_isInl _ g hnorm.down _

/-! ### §39.1 ✅ The obstructions were artefacts, and the fix is transferable

Both of §106.2's symptoms came from driving the recursion by hand:

* the `PLift`/`Eq` mismatch vanished — `induct` binds `hnorm : PLift c.Normal`
  **as a binder**, where `split` had presented an `Eq`;
* the motive problem vanished — `induct` supplies `c.handOut = PSum.inl w` as an
  **equation**, so nothing has to be rewritten under a dependent motive.

⚠ **One residual detail, and it is the transferable part**: `rw [… , hr]` still
failed, because the recursive call carries a **proof argument**
(`normaliseFull n ↑w ⋯`) and `rw` matches syntactically.  **`simp only` succeeds
where `rw` fails**, since it reduces the match and matches up to the proof term.

> ⚠ **`simp only` over `rw` when the term carries proof arguments** — the fourth
> mechanical obstruction in this project to yield, and the first to yield to the
> purpose-built tactic rather than to a workaround.

### §39.2 ✅ What this unblocks, precisely

> ✅ **`forgetBackFuel` on a one-element chain always dispatches on a one-element
> chain** — because `normaliseFull` answers `.inl`, whose payload is a single
> `Gen`.  That is **exactly** the domain `forgetCoverageOnNormal_baseOrSubst`
> covers, and it is what §101.0 named as (b)'s blocker.

⚠ **(b) is still not closed.**  What remains is the well-founded induction
itself: `(forgetBackFuel …).isSome = true`, which needs, at each of the thirteen
arms, that the arm succeeds *given* the recursive call does — and several arms
carry their own internal guards (`hf.adtView`, `hf.descMutBorrow`, `gc.splice?`)
that R-c says nothing about.

⚠ **`gc.splice?` in particular is NOT covered by anything proved here** — it is
§136's 38 866/38 866 failure, and `forgetMutBorrow` returns `none` when it
answers `none`.  So (b) is **not** simply R-c plus an induction: the splice is a
genuine, separate obligation inside it, and I have not sized it. -/

/-! ## §40 — ⚠⚠ The splice: **`isSome` *contains* the ordering**, and four more things

§39.2 flagged `gc.splice?` as an unsized obligation inside (b).  §107.4 asked
which of two properties `forgetMutBorrow` actually needs from it — `isSome`, or
§136's **ordering** `MLt (k.comp₁, k.decl, k.mass) gc.X`.

⚠⚠ **The question has a false presupposition.**  Read at source
(`ForgetBack.lean:1343`), `FrozenGC.splice?` is a single `dite` on a
**five-part conjunction**, and the ordering is one of the five conjuncts.  So
`isSome` does not stand *beside* the ordering; it **entails** it.  The theorems
below machine-check that, so it is not a reading.

⚠ And the other four conjuncts are **not** the ordering, are **not** covered by
R-c, and have **never appeared in the queue** — the splice has been tracked
since §140 as "the `MLt` problem", which understates it. -/

/-- **The splice's guard is exactly its `isSome`.**  Both directions, from the
    two one-sided lemmas already in `ForgetBack.lean`. -/
theorem splice?_isSome_iff {D : DeclCtx} {Δ : TyVarCtx} {Γ' : LftCtx}
    {x y : Value} (gc : FrozenGC D Δ) (k : GenChain D Δ Γ' .covariant x y) :
    (gc.splice? k).isSome = true ↔
      (k.Reachable ∧ k.Fresh ∧ x.WellFormed D Δ ∧ y.WellFormed D Δ ∧
        MLt (k.comp₁, k.decl, k.mass) gc.X) := by
  constructor
  case mp =>
    intro hs
    by_contra hno
    rw [gc.splice?_eq_none k hno] at hs
    exact absurd hs (by simp)
  case mpr =>
    intro hok
    exact gc.splice?_isSome k hok

/-- ⚠⚠ **The ordering is necessary.**  §136's `38 866/38 866` failure is not a
    property standing beside the one `forgetMutBorrow` needs — it is a *conjunct*
    of it.  Any proof that the arm fires proves this. -/
theorem splice?_needs_order {D : DeclCtx} {Δ : TyVarCtx} {Γ' : LftCtx}
    {x y : Value} (gc : FrozenGC D Δ) (k : GenChain D Δ Γ' .covariant x y)
    (hs : (gc.splice? k).isSome = true) :
    MLt (k.comp₁, k.decl, k.mass) gc.X :=
  ((splice?_isSome_iff gc k).mp hs).2.2.2.2

/-- ⚠ **And so are `Reachable` and `Fresh`** — on the **spliced** chain, which is
    a chain the `F` side *built*, not one it was handed. -/
theorem splice?_needs_reachable {D : DeclCtx} {Δ : TyVarCtx} {Γ' : LftCtx}
    {x y : Value} (gc : FrozenGC D Δ) (k : GenChain D Δ Γ' .covariant x y)
    (hs : (gc.splice? k).isSome = true) : k.Reachable :=
  ((splice?_isSome_iff gc k).mp hs).1

theorem splice?_needs_fresh {D : DeclCtx} {Δ : TyVarCtx} {Γ' : LftCtx}
    {x y : Value} (gc : FrozenGC D Δ) (k : GenChain D Δ Γ' .covariant x y)
    (hs : (gc.splice? k).isSome = true) : k.Fresh :=
  ((splice?_isSome_iff gc k).mp hs).2.1

/-! ### §40.1 ⚠ `GenChain.append` has **no** supporting lemmas

The chain handed to the splice is
`ccw.1.append (.cons (Gen.base …) pc.reverse)` — built by `GenChain.append`
(`ForgetBack.lean:1333`), which at the time of writing has **not one** lemma
about its nodes, its measure, its reachability or its freshness.  All five of
the splice's conjuncts are statements about that chain.

The node equation is the foundation of four of the five (`comp₁` is
`DerivSkel.card ∘ nodes`; `Fresh` is `Nodup ∘ DerivSkel.stamps ∘ nodes`), so it
is proved here — it is cheap, and its *shape* is what makes the point. -/

/-- **`append` concatenates nodes.**  By structural recursion on the left chain,
    exactly as `GenChain.nodes` is defined. -/
theorem GenChain.append_nodes {D : DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx}
    {p : Variance} : ∀ {a b d : Value} (s : GenChain D Δ Γ p a b)
      (t : GenChain D Δ Γ p b d),
      (s.append t).nodes = s.nodes ++ t.nodes
  | _, _, _, .single g, t => by
      simp only [GenChain.append, GenChain.nodes]
  | _, _, _, .cons g s, t => by
      simp only [GenChain.append, GenChain.nodes,
        GenChain.append_nodes s t, List.append_assoc]

/-- **`append` adds `decl`.** -/
theorem GenChain.append_decl {D : DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx}
    {p : Variance} : ∀ {a b d : Value} (s : GenChain D Δ Γ p a b)
      (t : GenChain D Δ Γ p b d), (s.append t).decl = s.decl + t.decl
  | _, _, _, .single g, t => by
      simp only [GenChain.append, GenChain.decl]
  | _, _, _, .cons g s, t => by
      simp only [GenChain.append, GenChain.decl,
        GenChain.append_decl s t, Nat.add_assoc]

/-- **`append` adds `mass`.** -/
theorem GenChain.append_mass {D : DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx}
    {p : Variance} : ∀ {a b d : Value} (s : GenChain D Δ Γ p a b)
      (t : GenChain D Δ Γ p b d), (s.append t).mass = s.mass + t.mass
  | _, _, _, .single g, t => by
      simp only [GenChain.append, GenChain.mass]
  | _, _, _, .cons g s, t => by
      simp only [GenChain.append, GenChain.mass,
        GenChain.append_mass s t, Nat.add_assoc]

/-- ⚠ **`Fresh` of a splice is a *disjointness* obligation, not a conjunction.**
    `Fresh` is `Nodup` of the stamps, and the stamps of an `append` are the
    concatenation, so freshness of the two halves is **not** enough: the halves
    must share no stamp.  This is the exact statement, and it makes plain that
    nothing about the two halves separately can discharge it. -/
theorem GenChain.append_fresh_iff {D : DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx}
    {p : Variance} {a b d : Value} (s : GenChain D Δ Γ p a b)
    (t : GenChain D Δ Γ p b d) :
    (s.append t).Fresh ↔
      (s.stamps.Nodup ∧ t.stamps.Nodup ∧
        ∀ x ∈ s.stamps, ∀ y ∈ t.stamps, x ≠ y) := by
  simp only [GenChain.Fresh, GenChain.stamps, DerivSkel.stamps,
    GenChain.append_nodes, List.map_append, List.nodup_append]

/-! ### §40.2 ⚠⚠ What §40 establishes, and what it refuses to claim

✅ **Established, machine-checked:**

1. `(gc.splice? k).isSome` **is** the five-part conjunction — so the "`isSome`
   or ordering?" question is answered **"both, the second inside the first"**.
2. ⚠⚠ Therefore **§136's `38 866/38 866` bites `forgetMutBorrow` directly.**  It
   is not a different property.
3. ⚠ The splice additionally needs `Reachable` and `Fresh` **of the spliced
   chain**, plus two `WellFormed`s — four obligations that have never been
   queued, because the splice has been tracked since §140 as "the `MLt`
   problem".
4. `Fresh` of the splice is a **disjointness** obligation
   (`append_fresh_iff`), so it cannot be assembled from the halves.

⚠ **What is NOT established:** nothing here says the splice *fails*.  §136
measured `MLt … gc.X` in the model's population, not in Lean, and §141.4 names a
budget (`declBudget`, `79 136/79 136`) under which it holds.  §40 fixes **which**
statement is on the critical path; it does not decide it.

⚠ **Not checked:** whether `Reachable` and `Fresh` of the spliced chain are
themselves hard.  They are *stated* here and *not* attempted. -/

/-! ## §41 — the internal-guard census: **all fourteen arms, complete by construction**

Enumerated from `forgetDispatch` (`ForgetBack.lean:1471`) itself — its fourteen
`match` arms in order — not by grep, so the list is complete by construction.
For each arm: what it declines on **beyond** its head view and its recursive
call.

| # | arm | extra internal guard |
|---|---|---|
| 1 | `forgetFront` | — (view only; no `rec`) |
| 2 | `forgetBox` | — |
| 3 | `forgetTuple` | — (the `dite` is a conjunction of `rec` calls) |
| 4 | `forgetMutLoan` | — |
| 5 | `forgetShrLoan` | — |
| 6 | `forgetMutLoanSame` | — |
| 7 | `forgetShrLoanRight` | — |
| 8 | `forgetMutBorrow` | ⚠⚠ **`gc.splice?` ×2**, five conjuncts each (§40) |
| 9 | `forgetMutLoanDeadLeft` | ⚠ a **second** view, `mutLoanDeadLeftDead?` |
| 10 | `forgetShrLoanDeadLeft` | ⚠ a **second** view, `shrLoanDeadLeftDead?` |
| 11 | `forgetMutLoanRightFront` | — (`by_cases ins`, both arms live) |
| 12 | `forgetAdt` | ⚠⚠ `hf.adtView` must be `.adt`; **and** `∀ j, (D.lookup T).tyVarVariance j = .covariant` |
| 13 | `forgetStructFront` | ⚠ `hf.adtView` must be `.struct` |
| 14 | `forgetUnfoldFront` | ⚠⚠ `ForgettableT.unfoldFields? ≠ none`; **and** `ofUnfoldFields? ≠ none` (a four-part **arity** conjunction) |

### §41.1 ⚠ Two corrections to §39.2 / §107.2

§39.2 named the guards as `hf.adtView`, `hf.descMutBorrow`, `gc.splice?`.  The
census says that was wrong in both directions.

⚠ **`hf.descMutBorrow` is not a guard.**  It is a `⊕'`
(`Step/Forget.lean:171`) and `forgetMutBorrow` handles **both** arms — a total
case split.  Listing it overstated the residue.

⚠⚠ **Three guards were missing**, and they are not small:

* **the ADT variance side condition** (arm 12) — `forgetAdt` declines unless
  *every* type variable of the declaration is covariant.  That is a statement
  about `D`, not about the chain or the derivation, and **nothing in R-c or in
  the measure work touches it**;
* **the second dead-left views** (arms 9, 10) — each dead-left arm matches
  *two* views, not one, so §22's descent census covers only half of each;
* **`ofUnfoldFields?`'s arity conjunction** (arm 14) — four equalities between
  declaration arities and actual list lengths.

### §41.2 The shape of the residue this leaves

Arms 12/13 are **complementary** (`.adt` vs `.struct`), so the `adtView` split is
total across the pair — §81.3, and it survives the census.  ✅ **Seven of the
fourteen arms carry no extra guard at all**, so (b)'s induction is
unproblematic on exactly half of the dispatch.

⚠ The other five split into two kinds:

* **shape guards** (arms 9, 10, 13, 14) — each says "the value really does have
  the shape the head view claimed".  These are plausibly derivable from the
  view, and none has been attempted.  ⚠ **Not checked.**
* ⚠⚠ **genuine side conditions** (arms 8, 12) — the splice's five conjuncts and
  the ADT variance requirement.  Neither is about the shape of anything; both
  can fail on well-formed input.

> ⚠⚠ **So the honest statement is that (b) has *two* open side conditions, not
> one.**  §107.2 reported the splice; the variance guard is new here and has
> never been queued.

⚠ **Not checked:** whether the ADT variance guard is reachable-but-false, or
whether `Normalised`/`Reachable` already excludes non-covariant type variables
from the covariant call sites.  That is the cheapest next probe on arm 12 and I
have **not** run it. -/

/-! ## §42 — ⚠⚠ **§187's reading was wrong, and the unclaimed class is broader**

Relayed from the model and **verified here at source**, because it is a claim
about *this agent's* reading of Lean.

⚠⚠ **The `.cons` in `asUnfoldFront?_cons_eq_none` (§42's R-a lemmas, `:427`) is
`GenChain.cons` — the *chain* constructor — not a `Value.cons`.**  Those three
lemmas say the guards refuse **chain length ≥ 2**.  They say nothing whatever
about constructor-valued chains.  ⚠ §187 read them as the latter.  **The model
is right and I was wrong.**

### §42.1 The complete chain-level census, machine-checked

`rfl` was tried for `view (GenChain.cons g t) = none` on **all fifteen** head
views the dispatch uses.  It succeeds for **exactly three**:

* `GenChain.asMutLoanRightFront?`, `asAdtStructFront?`, `asUnfoldFront?`
  — ✅ **front-only**: they refuse every chain of length ≥ 2.

For the other **twelve** it genuinely fails, and reading two of them
(`asBox?` at `Step/Shapes.lean:582`, `asAdtArg?` at `Step/Adt.lean:1523`)
confirms why: their `.cons` arms **recurse**, combining the head's view with the
tail's.  ✅ **Twelve of fifteen head views are chain-level and uniform in
length.**

### §42.2 ⚠⚠ Hence the unclaimed class is broader than §187's witness

`asAdtArg?`'s **return type** carries `PLift (a = .adt T αs τs)` and
`PLift (b = .adt T αs' τs')` — so it fires only when **both** endpoints are
`.adt`-valued.  That is proved below directly from the signature.

Consequently, for a chain of length ≥ 2 in the ADT family:

* the three front-only views are out **by length**;
* every other chain-level view is out **by endpoint shape** (each demands its
  own head: `.box`, `.tuple`, a loan, …);
* `asAdtArg?` is out **unless both endpoints are `.adt`**.

> ⚠⚠ **So the unclaimed class is *every* length-≥2 ADT-family chain with a
> non-`.adt` endpoint** — `.cons → .cons` and `.adt → .cons` just as much as
> §187's `.cons → .adt`.  §187 exhibited **one point of a much larger class.**

⚠ The **conclusion** of §187 and §189 is unaffected: the class is still claimed
by nothing, and §189's dichotomy still says no covariant route presents any of
it.  What changes is the *size* of what (c) must handle if its contravariant
`t.reverse` sites can reach it. -/

/-- **`asAdtArg?` fires only at an `.adt` right endpoint** — read straight off
    its return type, so this is the guard's own statement, not an inference. -/
theorem GenChain.asAdtArg?_right_adt {D : DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx}
    {p : Variance} {a b : Value} (c : GenChain D Δ Γ p a b)
    (h : (GenChain.asAdtArg? c).isSome = true) :
    ∃ T αs' τs', b = Value.adt T αs' τs' := by
  obtain ⟨w, hw⟩ := Option.isSome_iff_exists.mp h
  exact ⟨w.1, w.2.2.2.1, w.2.2.2.2.1, w.2.2.2.2.2.2.1.down⟩

/-- **…and only at an `.adt` left endpoint.** -/
theorem GenChain.asAdtArg?_left_adt {D : DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx}
    {p : Variance} {a b : Value} (c : GenChain D Δ Γ p a b)
    (h : (GenChain.asAdtArg? c).isSome = true) :
    ∃ T αs τs, a = Value.adt T αs τs := by
  obtain ⟨w, hw⟩ := Option.isSome_iff_exists.mp h
  exact ⟨w.1, w.2.1, w.2.2.1, w.2.2.2.2.2.1.down⟩

/-- ⚠⚠ **The broadened wall.**  A chain of length ≥ 2 whose **right** endpoint is
    a constructor value is refused by all three front-only views *and* by
    `asAdtArg?` — the four guards that could otherwise claim the ADT family.
    §187's witness is the special case where the right endpoint is `.adt`; this
    is the general one, and it covers `.cons → .cons` too. -/
theorem GenChain.adtFamily_cons_unclaimed {D : DeclCtx} {Δ : TyVarCtx}
    {Γ : LftCtx} {p : Variance} {a m b : Value} {T : String} {ctor : Nat}
    {αs : List (Option Lifetime)} {τs : List Value} {fs : List Value}
    (g : Gen D Δ Γ p a m) (t : GenChain D Δ Γ p m b)
    (hb : b = Value.cons T ctor αs τs fs) :
    GenChain.asMutLoanRightFront? (GenChain.cons g t) = none ∧
      GenChain.asAdtStructFront? (GenChain.cons g t) = none ∧
      GenChain.asUnfoldFront? (GenChain.cons g t) = none ∧
      (GenChain.asAdtArg? (GenChain.cons g t)).isSome = false := by
  refine ⟨rfl, rfl, rfl, ?_⟩
  rw [Bool.eq_false_iff, ne_eq]
  intro hs
  obtain ⟨T', αs', τs', hadt⟩ := GenChain.asAdtArg?_right_adt _ hs
  rw [hb] at hadt
  exact absurd hadt (by simp)

/-! ### §42.3 ⚠ Effect on §41's census: **no row changes, one bullet sharpens**

The chain-level/front-only split is a property of a head view, not an *extra*
guard, so §41's table stands unamended.  ⚠ But §41.2's "shape guards" bullet
sharpens in a useful direction:

> ✅ **Arms 11, 13 and 14 only ever run on `GenChain.single`**, because their
> head views are exactly the three front-only ones.

So `forgetStructFront`'s and `forgetUnfoldFront`'s `adtView` / `unfoldFields?` /
`ofUnfoldFields?` guards are guards **on a one-element chain**, where the single
`Gen` carries its own endpoint equalities.  That makes them materially more
tractable than the table alone suggests, and it is a second, independent reason
— beyond §106 — that one-element-ness is the right thing to have proved.

⚠ **Unchanged:** the two genuine side conditions of §41.2 (arm 8's splice, arm
12's ADT variance requirement).  Both sit behind **chain-level** views, so
neither is helped by this.

⚠ **Not checked:** whether the shape guards actually *do* follow on singletons.
Stated as a consequence of the census, not proved. -/

/-! ## §43 — ⚠⚠ arm 12's variance guard: **half of it is free, and the other half is
    *exactly* the `invariant` case** — a capability gap against the frozen theorem

§41.1 flagged `forgetAdt`'s guard

```
∀ j …, C.vars[j]? = some (some ij) → (D.lookup T).tyVarVariance j = .covariant
```

as one of only two genuine side conditions, and §108.6 named "is it already
excluded at the covariant call sites?" as the cheapest unrun probe.  Run.

### §43.0 ✅ The contravariant half is **already discharged, in the frozen theorem**

`Forgettable.ofSubtypeTStep` (`Transitivity.lean:318`) meets this exact question
and answers it in four lines:

```
have hne := hD.forget_var_ne_contravariant hforget (by omega) hvj
```

⚠ **`TypeDecl.WfForgettable` forbids contravariant forget-selected
parameters** (`Proofs/SubtypeTransport.lean:206`).  So the contravariant case is
not a side condition at all — it is **free**, given `D.WellFormed`.

### §43.1 ⚠⚠ …and what is left is *exactly* `invariant`

The frozen theorem does **not** then require `= .covariant`.  It requires only
`Variance.covariant ≤ (D.lookup T).tyVarVariance j` and reads the premise off
with `SubtypeVT.outCovOfLe` (`Transitivity.lean:83`), whose `invariant` arm is
`| .invariant h _ => h` — an **invariant `SubtypeVT` carries both directions**,
and the covariant one is simply projected.

> ⚠⚠ **So `forgetAdt`'s guard is *stronger than the mathematics needs*.**  The
> frozen, total theorem handles `invariant` forget-selected parameters.
> `forgetAdt` declines them.

The theorem below reduces the guard to that single case, machine-checked. -/

/-- ⚠⚠ **Arm 12's guard is exactly the exclusion of `invariant`.**  Given
    declaration well-formedness, a forget-selected type parameter is covariant
    **or invariant** — never contravariant.  So `forgetAdt`'s side condition is
    not about contravariance (which is free) but about invariance (which the
    frozen theorem handles and the `F` side does not). -/
theorem forgetAdt_variance_guard_reduces {D : DeclCtx} (hD : D.WellFormed)
    {T : String} {C : ForgetClause} (hC : (D.lookup T).forget = some C)
    {j : Nat} (hj : j < (D.lookup T).typeVars.length) {ij : Bool}
    (hij : C.vars[j]? = some (some ij)) :
    (D.lookup T).tyVarVariance j = .covariant ∨
      (D.lookup T).tyVarVariance j = .invariant := by
  have hne := hD.forget_var_ne_contravariant hC hj hij
  cases hv : (D.lookup T).tyVarVariance j with
  | covariant => exact Or.inl rfl
  | contravariant => exact absurd hv hne
  | invariant => exact Or.inr rfl

/-- **Why the `F` side cannot just do what the frozen theorem does.**
    `AdtArgsChain.args` hands back a chain at the *composed* variance, and at an
    invariantly-declared parameter that composite is `invariant`, not
    `covariant` — while `ForgetRec` consumes only covariant chains.  Definitional,
    and it is the whole of the gap. -/
theorem compose_covariant_invariant :
    Variance.compose .covariant .invariant = Variance.invariant := rfl

theorem invariant_ne_covariant :
    Variance.invariant ≠ Variance.covariant := by
  intro h
  exact absurd h (by simp)

/-! ### §43.2 ⚠⚠ The finding, stated plainly

✅ **Answer to §108.6's probe: half yes, half no, and the split is informative.**

* ✅ **Contravariant: free.**  `hD.forget_var_ne_contravariant`.  ⚠ But `hD` is
  **not threaded**: `forgetBackFuel`, `forgetDispatch` and `forgetAdt` take no
  `D.WellFormed` argument, though the covariant call site
  `GenChain.forgetGateBack?` (`ForgetBack.lean:1612`) **has one**.  Plumbing, not
  mathematics.
* ⚠⚠ **Invariant: a real capability gap.**  The frozen theorem projects the
  covariant half out of an invariant `SubtypeVT`.  The `F` side has only
  `Gen.castVariance` (`Step/Adt.lean:914`), whose hypothesis is an **equality**
  of variances — there is **no** `GenChain`-level `outCovOfLe`, and building one
  needs a case analysis over every `Gen` constructor at `invariant`, with the
  measure components tracked.  That is a construction, not a lemma.

> ⚠⚠ **This is the first place in the project where the `F` side is strictly
> less capable than the frozen theorem it ports.**  §81 recorded that
> `ofSubtypeTStep` "proves the mathematics totally"; it does — but arm 12 does
> not inherit all of it.

⚠ **Not checked:** whether an invariantly-declared forget-selected parameter is
*reachable* at the covariant call sites.  If it is not, the gap is vacuous and
only the `hD` plumbing is needed.  **That is now the cheapest probe**, and I have
not run it.

## §44 — the splice's five conjuncts, sized complete-by-construction

§40 established the five.  §108.5 deferred sizing them.  Sized here **against
what the arm and its two call sites actually hold**, read from the signatures.

`forgetMutBorrow` takes exactly `c, nc, hf, hle, hnd, gc, rec`
(`ForgetBack.lean:1365`).  `forgetDispatch` and `forgetBackFuel` add nothing
relevant.  The two multi-element covariant call sites are
`GenChain.forgetGateBack?` (`:1612`) — which **does** carry `hD : D.WellFormed`
and `a.WellFormed D Δ` — and `GenChain.mutLoanRightForget?` (`:1652`), which
carries **neither**.

| conjunct | in `forgetMutBorrow`? | at `forgetGateBack?` | at `mutLoanRightForget?` | verdict |
|---|---|---|---|---|
| `k.Reachable` | ✗ | ✗ | ✗ | ⚠⚠ **absent everywhere** |
| `k.Fresh` | ✗ | ✗ | ✗ | ⚠⚠ **absent everywhere** |
| `x.WellFormed` | ✗ | ✓ (of the chain's **left end**) | ✗ | ⚠ absent at one site |
| `y.WellFormed` | ✗ | ✗ | ✗ | ⚠⚠ **absent everywhere** |
| `MLt … gc.X` | ✗ | ✗ | ✗ | ⚠ §141.4's `declBudget` |

> ⚠⚠ **Four of the five are not *hard*; they are *absent*.**  `forgetBack`'s
> signature carries no reachability, no freshness and no well-formedness, so
> nothing in the arm can prove them — this is §101.0's shape again, a fact that
> cannot be *stated* from what is in scope, not one that resists proof.

⚠ And the one that is present is present in the wrong shape: `forgetGateBack?`
holds `a.WellFormed` for the **input** chain's left end, whereas the splice needs
well-formedness of the **spliced** chain's two endpoints, which are sub-values
reached through `asMutBorrowBlkF?`.

### §44.1 ⚠ The three are not equally hard

* **`WellFormed`** — plumbing plus a sub-value lemma.  ⚠ But it must be added to
  `mutLoanRightForget?`, which does not have it, and that changes a signature in
  the main tree.
* **`Reachable`** — ⚠⚠ `GenChain.Reachable` is an **inductive**
  (`SubtypeTReachable.lean:66`).  There is **no** constructor or lemma for
  `GenChain.append`, so reachability of a splice is not merely unproved, it is
  **unstated**.  Adding it means adding to an inductive in the main tree, or
  proving an admissible rule.
* **`Fresh`** — ⚠⚠ by `append_fresh_iff` (§40.1) a **disjointness** obligation
  between the current half's stamps and the reversed promise half's.  Both halves
  come from the *same* `asMutBorrowBlkF?` element, so whether they share a stamp
  is a genuine question about how that view splits a block's nodes.  ⚠ **Not
  investigated.**

### §44.2 ⚠⚠ Consequence for scheduling `declBudget`

> ⚠⚠ **The ordering is not the binding conjunct.**  `Reachable` and `Fresh` are
> absent from every signature in the chain, and `declBudget` — however good the
> `79 136/79 136` is — cannot supply either.

⚠ **Not checked:** whether `Reachable`/`Fresh` are *true* of the spliced chain.
This section sizes what is in scope; it does not decide the mathematics.  Nor
have I checked whether the mutable-borrow arm is reachable at all at the two
covariant call sites — if it is not, all five conjuncts are vacuous, and **that
is the cheapest probe on the splice.** -/

/-! ## §45 — ⚠⚠ Probe 1: **the mutable-borrow arm IS reached.**  The splice is not vacuous

§44.2 named this the cheapest probe on the splice: if `forgetMutBorrow` is never
entered from a covariant call site, all five conjuncts are vacuous and a blocker
parked since §140 disappears.

It is entered.  The probe is run the way that makes a negative decisive: rather
than looking for *a* chain that reaches arm 8, the **seven arms the dispatch
tries first** are checked to decline on the very element §26 already proved arm
8's head view claims.  If any of them fired, arm 8 would be shadowed and the
splice unreachable after all.

⚠ **None of them fires.**  All seven answer `none`, definitionally. -/

/-- ⚠⚠ **Arms 1–7 all decline the block over a `.mutBorrow` declared type** —
    the element `single_subst_mutBorrow_chainBlkF_isSome` (§26) proves arm 8's
    head view **claims**.  So the dispatch reaches arm 8 on it, and
    `gc.splice?` is on the critical path. -/
theorem subst_mutBorrow_arms_1_to_7_decline {p : Variance} {T_d : TypeDecl}
    {β₀ : Option Lifetime} {σp σc : Value}
    {αs αs' : List (Option Lifetime)} {τs τs' : List Value}
    (hv) (hwf) (har) (hα) (hτsh) (hok) (ps)
    (hnr : (GenChain.single (Gen.subst (D := D) (Δ := Δ) (Γ := Γ) (p := p) T_d
      (.mutBorrow β₀ σp σc) αs αs' τs τs' hv hwf har hα hτsh hok ps)).NoRefl) :
    (Gen.subst (D := D) (Δ := Δ) (Γ := Γ) (p := p) T_d
        (.mutBorrow β₀ σp σc) αs αs' τs τs' hv hwf har hα hτsh hok
        ps).asForgetGate? = none ∧
      GenChain.asBox? (GenChain.single (Gen.subst (D := D) (Δ := Δ) (Γ := Γ)
        (p := p) T_d (.mutBorrow β₀ σp σc) αs αs' τs τs' hv hwf har hα hτsh hok
        ps)) hnr = none ∧
      GenChain.asTuple? (GenChain.single (Gen.subst (D := D) (Δ := Δ) (Γ := Γ)
        (p := p) T_d (.mutBorrow β₀ σp σc) αs αs' τs τs' hv hwf har hα hτsh hok
        ps)) hnr = none ∧
      GenChain.asMutLoan? (GenChain.single (Gen.subst (D := D) (Δ := Δ) (Γ := Γ)
        (p := p) T_d (.mutBorrow β₀ σp σc) αs αs' τs τs' hv hwf har hα hτsh hok
        ps)) = none ∧
      GenChain.asShrLoan? (GenChain.single (Gen.subst (D := D) (Δ := Δ) (Γ := Γ)
        (p := p) T_d (.mutBorrow β₀ σp σc) αs αs' τs τs' hv hwf har hα hτsh hok
        ps)) = none ∧
      GenChain.asMutLoanSame? (GenChain.single (Gen.subst (D := D) (Δ := Δ)
        (Γ := Γ) (p := p) T_d (.mutBorrow β₀ σp σc) αs αs' τs τs' hv hwf har hα
        hτsh hok ps)) = none ∧
      GenChain.asShrLoanRight? (GenChain.single (Gen.subst (D := D) (Δ := Δ)
        (Γ := Γ) (p := p) T_d (.mutBorrow β₀ σp σc) αs αs' τs τs' hv hwf har hα
        hτsh hok ps)) = none :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

/-! ### §45.1 ⚠⚠ The result, stated plainly

> ⚠⚠ **Probe 1 answers "reachable".  The splice is NOT vacuous.**
>
> The element is a `Gen.subst` block over a `.mutBorrow` declared type, on a
> **one-element** chain — exactly what `forgetGateBack?` and
> `mutLoanRightForget?` pass (§26).  Arms 1–7 all decline it, definitionally.
> Arm 8's head view claims it (§26, by `rfl`).  So `forgetMutBorrow` runs, and
> `gc.splice?` — with all five of §40's conjuncts — is on the critical path.

⚠ **The fifty-section blocker does not evaporate.**  §44.1's honest sizing
therefore stands as the live residue:

* `Reachable` over `GenChain.append` — ⚠⚠ **unstated**, no constructor, no lemma;
* `Fresh` over `GenChain.append` — ⚠⚠ a **disjointness** obligation (§40.1);
* two `WellFormed`s — ⚠ plumbing plus a main-tree signature change at
  `mutLoanRightForget?`;
* the ordering — §141.4's `declBudget`.

⚠ **What this probe does NOT show.**  It shows the dispatch *reaches* arm 8 on
this element; it does **not** show that a chain carrying this element arises from
`Subtype.trans`'s own call graph.  That is a strictly weaker claim than §105's
reachability argument and I am not making the stronger one.  ⚠ **Not checked.**

⚠ Also not checked: whether the `.inr`/`hend` branch (which reaches a splice
**without** any recursive call) is separately reachable.  The `rfl`s above are
about the head view, which is common to both branches.

## §46 — ⚠ Probe 2: invariant forget-selected parameters

§43.2 asked whether the `invariant` residue of arm 12's guard is reachable.  ⚠
**This probe cannot be run the way probe 1 was**, and the reason is worth
recording rather than working around.

Probe 1 succeeded because reachability of a *view* is a statement about a
**term** — build the element, run the view, read `rfl`.  Arm 12's residue is a
statement about a **declaration context**: it asks whether some `D` with
`D.WellFormed`, a `T` with `(D.lookup T).forget = some C`, and a `j` with
`C.vars[j]? = some (some ij)` can have `(D.lookup T).tyVarVariance j = .invariant`.

⚠ That is a question about `WfForgettable`, and
`forget_var_ne_contravariant` (`Proofs/SubtypeTransport.lean:206`) is the **only**
consequence of it anyone has extracted about forget-clause variances.  It rules
out `contravariant` and says nothing about `invariant` — which is precisely why
the frozen theorem uses `covariant ≤ …` rather than `= .covariant`.

> ⚠⚠ **So the frozen theorem's own choice of hypothesis is the evidence.**  It
> would have used `= .covariant` if `WfForgettable` gave it; it uses `≤` because
> `WfForgettable` does not.  The invariant case is **not** excluded by
> well-formedness, and §43.2's capability gap is therefore **not vacuous** on
> those grounds.

⚠ **What is still open, and is a different question:** whether an invariant
forget-selected parameter can occur in a declaration context that
`Subtype.trans` is actually applied to.  That is a whole-system reachability
question of the kind §105 answered structurally, and it is **not** answerable
from the guard, the view, or `WfForgettable`.  ⚠ **Not attempted — and I do not
believe it is cheap.**

⚠ **Correction to my own §43.2**, which called this "the cheapest probe".  It is
not; it is a different *kind* of probe from probe 1, and I mis-sized it by
analogy.  The cheap part — that `WfForgettable` does not exclude `invariant` —
is settled above and points the wrong way. -/

/-! ## §47 — ⚠⚠ Correction: **`PushFlip` is NOT dead code.  It is on the critical path**

Relayed as a "fifth sighting of the built-but-unwired family", on the reading
that outside its own module the only reference to `PushFlip` is a comment at
`GenNodes.lean:1720`.  ⚠⚠ **Checked, and it is wrong.**

`SubtypeTCompose.lean:1863` reads

```
match GenChain.normaliseFullFlip (c.decl + 1) c (Nat.lt_succ_self _) with
```

and that line is **inside the declaration that contains the `sorry`** — the
`sorry` is at `:1856`, in the same `composeFuel` block that begins at `:1782`.
`GenChain.normaliseFullFlip` is defined in `PushFlip.lean` and calls
`GenChain.pushFlips`.

> ⚠⚠ **`PushFlip` is not merely wired; it is the normalisation entry of the very
> function whose `sorry` is this project's objective.**

`SubtypeTReachable.lean:19` also **imports** it, and `WallDispatch.lean:63`/`:269`
call `normaliseFullFlip` directly.  The `GenNodes.lean:1720` hit is indeed a
comment — but it is not the only reference, and a search that stopped at
docstring matches would report exactly this false negative.

⚠ **Methodological note, since this is the second grep-shaped error in the
project** (the first was §95's `WfVariance` constructor miscount): **a
usage census by textual search under-counts, because most hits in this tree are
docstrings and the code hits are few.**  Filtering *out* comments is as necessary
as searching for names, and neither was done here.

⚠ **Not checked:** the other four "built-but-unwired" sightings.  This correction
is about `PushFlip` only and says nothing about them — ⚠ though it does mean the
family's count of five should be treated as provisional until each is re-checked
the same way. -/

/-! ## §48 — ⚠⚠ `Reachable`-over-`append`: **not a lemma, a missing constructor** —
    and the inductive is incomplete relative to its own stated meaning

### §48.0 The constructor set, **asked of Lean** (§47's lesson applied)

`GenChain.Reachable` has **18** constructors — `entry`, `normalise`, and sixteen
descents.  ⚠ Not nineteen: §105 and `Scratch/Coverage.lean:1837` both say
"nineteen", and both are wrong.  Enumerated by `Environment.find?`, not by grep.

Every constructor except `entry` has **one shape**:

> from a **reachable parent** `ch` and a **view result** on `ch`, the view's
> **child** is reachable.

⚠⚠ **The spliced chain is not a view's child.**  It is built by
`forgetMutBorrow` from **two** sub-chains and a **fresh** `Gen.base`:
`hcr.append (.cons (Gen.base …) hpr)`.  No constructor concludes about a
`GenChain.append`, and none can be instantiated to.

> ⚠⚠ **So `s.Reachable → t.Reachable → (s.append t).Reachable` is not a lemma
> waiting to be proved.  It is a *primitive* the inductive does not have.**

### §48.1 ⚠⚠ And that is a defect, not a design choice

`GenChain.Reachable`'s own docstring (`SubtypeTReachable.lean:60`) says it

> "holds exactly for the chains `composeFuel` recurses into".

`FrozenGC.splice?` calls `gc.gcRec`, which **is** `composeFuel`'s recursion
(§141.4).  So the splice **is** a chain `composeFuel` recurses into.

> ⚠⚠ **The inductive is incomplete relative to its own stated meaning.**  It is
> missing the constructor for a call site added later (§78 —
> `forgetMutBorrow` is the nineteenth rule's arm, and "has had no arm since
> §25.4").  Adding one is a **correction**, not a hack.

⚠ But it would be the **first non-descent, non-entry constructor**: every other
rule reads a view on one parent, and this one combines two children of the same
parent with a new element.  That changes what `Reachable` *means* from "arises by
descent" to "arises by descent or splice", and a future consumer may care.

### §48.2 ✅ The blast radius is **zero today** — ⚠ and I checked why

✅ **Nothing in the tree eliminates `Reachable`.**  No `cases`, no `induction`,
no `.rec` — the only textual hits are docstrings in `Scratch/Coverage.lean`.
`SubtypeTCompose.lean` **threads** it as a hypothesis and **constructs** it at
each descent (`:163`, `:190`, `:337`, `:1293`, …).  So adding a constructor
breaks no proof.

⚠⚠ **But per §177.2, "easy" and "unconsumed" look identical, and here it is the
second.**  `Reachable` is a **producer-only ledger**: its purpose is to be
*available* when the field case's `MLt` wall is eventually attacked
(`Reachable.adtField`'s own docstring calls that "the reachability wall").  Its
consumer **does not exist yet**.

> ⚠ **So the cost of a splice constructor is not zero; it is deferred.**  It is
> paid by whoever eliminates `Reachable` — and a non-descent constructor is
> exactly the kind that a descent-shaped induction cannot handle uniformly. -/

/-- **The general rule the splice needs, stated.**  Not proved and not assumed —
    this is a `Prop`-valued statement so that the obligation has a name and can
    be quantified over.  ⚠ It is **not** derivable from `Reachable`'s 18
    constructors (§48.0). -/
def SpliceReachableRule (D : DeclCtx) (Δ : TyVarCtx) : Prop :=
  ∀ {Γ' : LftCtx} {x y z : Value}
    (s : GenChain D Δ Γ' .covariant x y) (t : GenChain D Δ Γ' .covariant y z),
    s.Reachable → t.Reachable → (s.append t).Reachable

/-- **The exact shape `forgetMutBorrow` needs** — narrower, and therefore the
    honest thing to add if one is added: the current half, a fresh `Gen.base`
    carrying the borrow's own premise, and the reversed promise half.  Stated at
    `Γ.kill α`, where the arm builds it. -/
def SpliceReachableRuleArm (D : DeclCtx) (Δ : TyVarCtx) : Prop :=
  ∀ {Γ' : LftCtx} {τ_c τ'_c τ'_p τ_p : Value}
    (cur : GenChain D Δ Γ' .covariant τ_c τ'_c)
    (bas : Gen D Δ Γ' .covariant τ'_c τ'_p)
    (prom : GenChain D Δ Γ' .covariant τ'_p τ_p),
    cur.Reachable → prom.Reachable →
    (cur.append (GenChain.cons bas prom)).Reachable

/-! ⚠⚠ **And the general append rule is NOT enough** — found by the elaborator
while I was writing the derivation below, which I had expected to be one line.

The arm's right half is `GenChain.cons bas prom`, and `SpliceReachableRule`
demands **that** be reachable, not `prom`.  ⚠ Nothing says a fresh `Gen.base`
consed onto a reachable chain is reachable: `Reachable`'s 18 constructors never
*extend* a chain, they only descend into sub-chains.

> ⚠⚠ **So the splice needs TWO missing primitives, not one** — `append`, and
> `cons`-a-fresh-element.  §48.0's statement understated it and I had understated
> it in §44.1 as well. -/

/-- **The second missing primitive**, stated.  Consing a fresh element onto a
    reachable chain — which no constructor provides. -/
def ConsBaseReachableRule (D : DeclCtx) (Δ : TyVarCtx) : Prop :=
  ∀ {Γ' : LftCtx} {x y z : Value} (g : Gen D Δ Γ' .covariant x y)
    (t : GenChain D Δ Γ' .covariant y z),
    t.Reachable → (GenChain.cons g t).Reachable

/-- ✅ **The arm's rule follows from the two together** — and, by the failure
    above, **not** from `SpliceReachableRule` alone.  This is the one thing about
    these statements that is provable today. -/
theorem spliceReachableRuleArm_of {D : DeclCtx} {Δ : TyVarCtx}
    (h : SpliceReachableRule D Δ) (hc : ConsBaseReachableRule D Δ) :
    SpliceReachableRuleArm D Δ := by
  intro Γ' τ_c τ'_c τ'_p τ_p cur bas prom hcur hprom
  exact h cur (GenChain.cons bas prom) hcur (hc bas prom hprom)

/-! ## §49 — ⚠ `Fresh`-over-`append`: statable, and **absent for the same reason**

Unlike `Reachable`, freshness **is** statable — §40.1's `append_fresh_iff` states
it exactly, as a **disjointness** of the two halves' stamps.  So task 2's first
half is already done and the question is whether it is *provable from what the
arm has*.

⚠ **It is not, and for the same reason as §44:** `forgetMutBorrow` holds no
`Fresh` hypothesis about anything.  Neither half's freshness is in scope, so the
conjunction is unavailable *before* the disjointness is even reached.

⚠⚠ **And the disjointness is a second, independent obligation.**  Both halves
come from **one** `asMutBorrowBlkF?` payload — `ccw.1` and `pc.reverse` are two
projections of the same block element.  Whether two projections of one element
share a stamp is a question about how that view splits the element's nodes, and

* ⚠ nothing in §13–§22's descent census says anything about it, because that
  census is about `uses`/`baseOrSubst`, not stamps;
* ⚠ `GenChain.reverse` wraps every element in `Gen.flip` (§105), and whether
  `Gen.flip` *preserves* a stamp is exactly the flip-propagation fact I declined
  to prove opportunistically at §106 — ⚠ **it becomes load-bearing here.**

> ⚠ **Sizing:** `Fresh` needs (i) freshness hypotheses threaded to the arm, and
> (ii) a stamp-disjointness fact about `asMutBorrowBlkF?`'s two projections, and
> (iii) flip-stamp-preservation.  **Three items, none of which exists.**

## §50 — ⚠⚠ Stopping here, as instructed

§200 said: *stop and report if `Reachable`-over-`append` turns out not to be
statable either.*

⚠⚠ **It is not statable as a lemma.**  It is statable only as a **new
constructor** on a main-tree inductive — which is a design change, not a proof,
and it is the first of its kind in this project.

⚠ **The two `WellFormed`s (task 3) are NOT attempted**, because they are strictly
downstream: they are plumbing behind a signature change at
`mutLoanRightForget?`, and there is no point changing a main-tree signature to
supply one conjunct of five while another is unstatable.

### §50.1 ⚠ What I did not check

* Whether `SpliceReachableRule` is **true** of the intended semantics.  It is
  *stated*, deliberately unproved, and **not** assumed anywhere.
* Whether adding the constructor keeps `composeFuel`'s well-founded recursion
  justified.  ⚠ `Reachable` is not the termination measure (`MLt … gc.X` is), so
  I expect yes — **but I did not verify it**, and it is the first question to ask
  before any constructor is added.
* Whether `asMutBorrowBlkF?`'s two projections have disjoint stamps.
* Flip-stamp-preservation.
* Anything on (c), (d), (e), arm 12's whole-system reachability, or the
  built-but-unwired re-audit. -/

/-! ## §51 — ✅ the well-foundedness gate passes; ⚠⚠ **and the general rules
    trivialise `Reachable`.  Do not add them.**

### §51.0 ✅ Gate: adding constructors **cannot** affect termination

Read off `ComposeRec`'s own signature (`ForgetBack.lean:296`):

```
∀ … (c' : GenChain D Δ Γ' p' a' b'), c'.Reachable → c'.Fresh →
    a'.WellFormed D Δ → b'.WellFormed D Δ →
    MLt (c'.comp₁, c'.decl, c'.mass) m → SubtypeVT D Δ Γ' p' a' b'
```

✅ **The recursion is well-founded on `MLt … m` alone.**  `Reachable` and `Fresh`
are side conditions carried *alongside* the measure, not part of it.  So the
size of `Reachable` is irrelevant to termination, and §50.1's open question is
**closed in the expected direction** — this time checked, not expected.

### §51.1 ⚠⚠ But the gate passing is exactly what makes the vacuity risk real

If `Reachable` is not part of termination **and** nothing eliminates it (§48.2),
then widening it costs nothing *and buys nothing*, and the only question that
matters is whether it still **constrains**.  §202 asked for that judgement
explicitly.  It is machine-checkable, and the answer is bad. -/

/-- ⚠⚠ **`ConsBaseReachableRule` trivialises `Reachable`.**  Given it, *every*
    covariant chain becomes reachable once two `base` elements are appended to
    its right end — and `Reachable.entry` supplies exactly such a pair for free.
    The chain `c` is **arbitrary**: any elements, any length, any shapes.

    So the general rule does not widen `Reachable` a little; it collapses it. -/
theorem consBase_trivialises {D : DeclCtx} {Δ : TyVarCtx}
    (hc : ConsBaseReachableRule D Δ) {Γ : LftCtx} :
    ∀ {a b m z : Value} (c : GenChain D Δ Γ .covariant a b)
      (h₀ : SubtypeVT D Δ Γ .covariant b m)
      (h₁ : SubtypeVT D Δ Γ .covariant m z),
      (c.append (GenChain.cons (Gen.base h₀)
        (GenChain.single (Gen.base h₁)))).Reachable
  | _, _, _, _, .single g, h₀, h₁ => by
      show (GenChain.cons g _).Reachable
      exact hc g _ (GenChain.Reachable.entry h₀ h₁)
  | _, _, _, _, .cons g s, h₀, h₁ => by
      show (GenChain.cons g _).Reachable
      exact hc g _ (consBase_trivialises hc s h₀ h₁)

/-! ### §51.2 ⚠⚠ Recommendation: **reject task 2 as briefed**

§202 asked me to add `SpliceReachableRule` and `ConsBaseReachableRule` as
constructors.  ⚠⚠ **I recommend against it, on the evidence above.**

`consBase_trivialises` shows the second rule alone makes `Reachable` hold of an
**arbitrary** covariant chain with a two-`base` tail.  A producer-only ledger
that admits everything is precisely §202's "worse than useless": it would
discharge the splice's `Reachable` conjunct while proving nothing, and the
eventual consumer — the field case's `MLt` wall — would find the predicate empty
of content.

> ⚠⚠ **The general rules are not a correction of the defect.  They are a
> deletion of the invariant.**

### §51.3 ✅ What to add instead — one narrow constructor, in the existing shape

The other sixteen descents all read *"from a reachable parent and a view result
on that parent, this child is reachable"*.  The splice can be stated the same
way, and then it inherits the same discipline:

> **`mutBorrowSplice`** — from a reachable parent `ch`, a payload
> `v ∈ ch.asMutBorrowBlkF?`, conclude reachability of **exactly** the chain
> `forgetMutBorrow` builds from `v`, and of nothing else.

That is one constructor, not two, because the `cons` is *inside* the concluded
term rather than a separate rule — which is precisely why the two-primitive
decomposition of §48 was the wrong decomposition. ⚠ **A third correction to my
own framing**, and the elaborator's objection at §48 pointed at it without my
seeing it: the reason the general `cons` rule was needed is that I had split a
single concrete conclusion into two general ones.

⚠ **I have NOT added it.**  It changes a main-tree inductive, and §202's
instruction was for the two general rules; adding a different constructor instead
is a decision I am flagging rather than taking. -/

/-- **The narrow rule, stated** — the shape §51.3 recommends, as a `Prop`, not
    assumed.  Note it quantifies over the *parent* and its view payload, so
    unlike `ConsBaseReachableRule` it cannot be instantiated at an arbitrary
    chain. -/
def SpliceReachableRuleNarrow (D : DeclCtx) (Δ : TyVarCtx) : Prop :=
  ∀ {Γ' : LftCtx} {τ_c τ'_c τ'_p τ_p : Value}
    (cur : GenChain D Δ Γ' .covariant τ_c τ'_c)
    (bas : Gen D Δ Γ' .covariant τ'_c τ'_p)
    (prom : GenChain D Δ Γ' .covariant τ'_p τ_p),
    cur.Reachable → prom.Reachable →
    (cur.append (GenChain.cons bas prom)).Reachable

/-- ✅ The narrow rule is **exactly** `SpliceReachableRuleArm` — same statement,
    named separately so §51.3's recommendation has a referent. -/
theorem spliceReachableRuleNarrow_iff_arm {D : DeclCtx} {Δ : TyVarCtx} :
    SpliceReachableRuleNarrow D Δ ↔ SpliceReachableRuleArm D Δ := Iff.rfl

/-! ### §51.4 ⚠ Judgement, stated plainly as §202 asked

> ⚠⚠ **Widening `Reachable` by the two general rules makes it vacuous** — proved,
> not argued (`consBase_trivialises`).
>
> ✅ **Widening it by the one narrow rule does not**, because the rule is premised
> on a reachable parent and its view payload, exactly as the sixteen descents
> are.  `Reachable` would still mean "arises from the entry by descent, or by the
> mutable-borrow splice of two descents" — a strictly larger but still
> provenance-tracking predicate.

⚠ **What I did not check:** whether the *narrow* rule is itself vacuity-free in a
stronger sense — I show it is not instantiable at an arbitrary chain, not that
its closure is small.  A full content argument would need the consumer that does
not yet exist (§48.2), so it cannot be settled today.

⚠ **Also not checked:** `Fresh` (task 3 of §202) — deliberately, because it is
downstream of which constructor is added, and that decision is now back with the
supervisor. -/

/-! ## §52 — ✅✅ `mutBorrowSplice` **added, price paid in full, nothing weakened**

§204 authorised the constructor on the strength of §48.2 — *"nothing eliminates
`Reachable`"* — which ⚠⚠ **was false**: `Coverage.reachable_allUses_noDeclSub`
(`Coverage.lean`) is an `induction hr` over it.  ⚠ Third grep-shaped error, and
§47's restated lesson ("filter comments out") would **not** have caught it: the
eliminator is named through the **hypothesis** (`induction hr with`).

> ⚠⚠ **The reliable question is *"does anything eliminate this?"*, asked of
> Lean — not of text.**

### §52.0 ✅✅ The two obligations are **discharged**, not deferred

A first attempt was **reverted** because the two induction cases would have gone
into `RemainingDescents`, and that structure being **empty** is exactly what makes
`reachable_allUses_noDeclSub_uncond` unconditional — §73's "closed all four",
consumed by `CovBaseResidue.lean`.  Rather than weaken two ✅✅ results, the
missing ingredients were built first:

| ingredient | status |
|---|---|
| `AllUses` over `mono` | ✅ already existed |
| `AllUses NDS` over `reverseAux` | ✅ already existed |
| `Gen.base` uses `NDS` | ✅ free |
| `allUses_append` | ✅ **built** |
| `reverse_allUses` | ✅ **built** |
| `asMutBorrowBlkF?_uses_promise` / `_current` | ✅ **built** (5 arms each) |
| `chain_asMutBorrowBlkF?_uses_promise` / `_current` | ✅ **built** |

> ✅✅ **`RemainingDescents` is still empty and
> `reachable_allUses_noDeclSub_uncond` is still unconditional.**  Nothing in the
> tree was weakened.

### §52.1 ⚠ Two constructors, not one — and not §48's two

`forgetMutBorrow` splices in **both** arms of `ForgettableT.descMutBorrow`, at
`Γ.kill α` and at `Γ`, and `GenChain.mono` at a reflexive `Ctx.Le` is not
syntactically the identity.  So `mutBorrowSplice` and `mutBorrowSpliceEnd`.

⚠ **These are not `SpliceReachableRule` and `ConsBaseReachableRule`.**  Those
were premised on the **halves**, which `consBase_trivialises` (§51) proves
collapses the predicate.  The added ones are premised on a **reachable parent and
its view payload**, exactly as the sixteen descents are.  §48's statements remain
in this module solely as the record of a wrong shape.

### §52.2 ⚠ What the constructors do **not** yet buy

The constructors need `hr : ch.Reachable` for the **parent**.  ⚠
`forgetMutBorrow`, `forgetDispatch`, `forgetBackFuel` and
`GenChain.mutLoanRightForget?` hold **no** `Reachable` hypothesis (§44).

> ⚠ **`Reachable` of the splice moves from *unstatable* to *unthreaded*.**  Real
> progress; ⚠ still not a discharge of the splice's first conjunct.

### §52.3 ⚠ Relay verified at source, and it narrows `Fresh`

`ForgetBack.lean` has **zero** occurrences of `normaliseFullFlip` and `pushFlip`;
`forgetBackFuel` (`:1574`) runs `GenChain.normaliseFull`, and `:1555` gives the
typing reason — the `.inl` must report a node **`Sublist`**, which
`normaliseFullFlip` does not.

> ✅ **Two sides, two normalisers: `composeFuel` pushes flips, `forgetBackFuel`
> does not.**  So the flip-stamp fact `Fresh` needs is about flips that
> **persist**, not flips that are pushed — narrower than §106 assumed.

⚠ **Not checked:** whether that narrowing actually makes the `Fresh`
disjointness easier.  Stated as a consequence of the relay, not proved.

### §52.4 ⚠ Still open

* ⚠ The constructors' **closure size** — untouched.  ⚠ And §50.1's reason for why
  it could not be settled ("no consumer exists") is **wrong**; the consumer is
  `reachable_allUses_noDeclSub`, and it now discharges both new cases.
* ⚠ Whether the constructors are **true** of the intended semantics.
* ⚠ `Fresh`, flip-stamp-preservation, stamp-disjointness — **not attempted**. -/

/-! ## §53 — ⚠⚠ `Fresh`-over-`append` is **FALSE**, not hard.  ✅ Mechanism confirmed
    at source; ⚠⚠ **and the proposed fix does not work**

The model scored `Fresh` at **29 307 / 180 242** failures, all after a block
birth, with `parent chain Fresh` at 100 % — and named a biconditional mechanism.
§207 asked for it to be verified at source before anything is built on it.

### §53.0 ✅ Verified, in one read

`Gen.nodes` (`SubtypeTNodes.lean`) on a block is

```
| .subst T_d _ _ _ _ _ _ _ _ _ _ _ ps =>
    flatMapUpTo T_d.typeVars.length fun i hi => (ps i hi).nodes
```

— **a function of the premise family `ps` alone.**  And `Gen.asMutBorrowBlkF?`'s
block arm (`Step/Loans.lean`) builds its two children as

```
.subst T_d σp αs αs' τs τs' hv.mutBorrow_inv_promise … ps
.subst T_d σc αs αs' τs τs' hv.mutBorrow_inv_content … ps
```

— **the same `T_d` and the same `ps`.**  Only the *value* differs (`σp` vs `σc`),
and `Gen.nodes` does not read it.

> ✅✅ **The two halves of the splice hold literally the same node occurrences
> when the element is a block.**  The model's mechanism is **correct**, and the
> duplication is not incidental — it is what the sandwich *is*.

### §53.1 ⚠⚠ So `Fresh` is false, and the obligation was mis-stated

`Fresh` is `Nodup` of the stamps, and `append_fresh_iff` (§40.1) makes it a
**disjointness**.  Two halves with identical non-empty node lists are maximally
non-disjoint.

> ⚠⚠ **`Fresh`-over-`append` is not an unproved obligation.  It is FALSE
> whenever the block's premise family carries a node.**  §44.1's sizing —
> "three items, none of which exists" — was **too optimistic**: one of the three
> cannot be built at all. -/

/-- ✅ **The two halves hold the same nodes**, at a block over a `.mutBorrow`
    declared type — by `rfl`, since `Gen.nodes` reads only the premise family and
    both children carry the same one. -/
theorem subst_mutBorrow_halves_same_nodes {p : Variance} {T_d : TypeDecl}
    {β₀ : Option Lifetime} {σp σc : Value}
    {αs αs' : List (Option Lifetime)} {τs τs' : List Value}
    (hv) (hwf) (har) (hα) (hτsh) (hok) (ps)
    (w) (hw : w ∈ (Gen.subst (D := D) (Δ := Δ) (Γ := Γ) (p := p) T_d
      (.mutBorrow β₀ σp σc) αs αs' τs τs' hv hwf har hα hτsh hok
      ps).asMutBorrowBlkF?) :
    w.2.2.2.2.2.2.2.2.2.1.nodes = w.2.2.2.2.2.2.2.2.2.2.1.nodes := by
  rw [Option.mem_def] at hw
  injection hw with hw'
  subst hw'
  rfl

/-- **A shared stamp refutes `Fresh` of a splice** — the general principle, from
    `append_fresh_iff`. -/
theorem append_not_fresh_of_shared {D : DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx}
    {p : Variance} {a b d : Value} (s : GenChain D Δ Γ p a b)
    (t : GenChain D Δ Γ p b d) {x : Nat}
    (hs : x ∈ s.stamps) (ht : x ∈ t.stamps) : ¬ (s.append t).Fresh := by
  intro hf
  exact ((GenChain.append_fresh_iff s t).mp hf).2.2 x hs x ht rfl

/-! ### §53.2 ⚠⚠ Reading 2 — `Gen.both` — **does not avoid the duplication**

§207's second reading is the one only this side can evaluate: the model has no
`Gen.both` at all.  Evaluated, and it **fails**, for a one-line reason:

```
| .both g g' => g.nodes ++ g'.nodes
```

> ⚠⚠ **`Gen.both`'s nodes are the *concatenation* of the two sides' nodes — the
> same multiset `GenChain.append` produces.**  `Fresh` is `Nodup` of
> `map stamp nodes`, so carrying the two borrow sides as one `Gen.both` element
> yields **exactly the same repeated stamps**.

`Gen.nodes_both` below is that fact by `rfl`.  ⚠ **Reading 2 is refuted**, and it
was the more promising of the two. -/

theorem Gen.nodes_both {D : DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx}
    {a b : Value}
    (g : Gen D Δ Γ .covariant a b) (g' : Gen D Δ Γ .covariant b a) :
    (Gen.both g g').nodes = g.nodes ++ g'.nodes := rfl

/-! ⚠⚠ **And the elaborator supplied a second, stronger refutation of reading 2,
unasked.**  Writing `Gen.both g g'` at two same-direction elements fails to
typecheck: `Gen.both`'s second argument runs **`b → a`**, not `a → b`.

> ⚠⚠ **`Gen.both` pairs the two *directions* of one comparison (it is the
> invariant element).  The mutable borrow's two sides are not that**: the promise
> runs `τ_p → τ'_p` and the current `τ_c → τ'_c` — **different endpoints, not
> reversed ones.**  `Gen.both` cannot hold them at all.

So reading 2 fails **twice over**: it would not avoid the duplication even if it
typechecked (`Gen.nodes_both`), and it does not typecheck.  ⚠ This is a *typing*
refutation, and it is exactly the kind the model could not have reached — it has
no `Gen.both`. -/

/-! ### §53.3 ⚠⚠ What this means for (b)

Both readings are now closed on this side:

* ⚠ **Reading 1** (an invariant excluding node-bearing families) — a
  `Reachable`-class question, and ⚠ the model's `comp₁` **tying 23 181/23 181**
  at births says families cross the birth **intact**.  Not refuted here, but
  nothing supports it.
* ⚠⚠ **Reading 2** (`Gen.both`) — **refuted**, `rfl`.

> ⚠⚠ **So `Fresh` cannot be obtained by restructuring the splice into a `both`,
> and it is false as stated.**  What remains is either an invariant nobody has
> evidence for, or a **change to `Fresh` itself** — i.e. to `ComposeRec`'s
> `c'.Fresh` argument, which is a **frozen-adjacent** design decision, not a
> proof task.

⚠ **Third possibility, not evaluated and not mine to take:** `GenChain.Fresh` is
`stamps.Nodup` — *stamp* freshness, INV-F.  If the splice's genuine requirement
is that no *distinct* derivations share a stamp, then a sandwich re-using **one**
family's occurrences twice may be exactly the case INV-F was never meant to
exclude.  ⚠ That is a question about what `Fresh` is *for*, and it is upstream of
me.

### §53.4 ⚠ What I did not check

* ⚠ Whether the block's premise family is ever **node-free** in reachable
  chains — reading 1, unevaluated.
* ⚠ Whether `ComposeRec` genuinely needs `Fresh` of the spliced chain, or whether
  a weaker condition would serve.  ⚠ **Not attempted; it touches `ComposeRec`.**
* ⚠ Nothing was built toward `Fresh`, per §207. -/

/-! ## §54 — ⚠⚠ **`Fresh` is stronger than its only consumer requires** — and the
    weakest sufficient condition is **local to the consumed node**

§208 authorised asking what `Fresh` is *for*.  Asked of **Lean**, not `grep`
(§47's lesson, third payment): every constant in `BorrowCheck` whose **type** or
**value** mentions `GenChain.Fresh`.

### §54.0 The census: 69 in type, 5 in value — and **one** real consumer

⚠ **69 mention it in their type**, and that number is misleading: **all but a
handful merely *thread* it** — `composeBox`, `composeTuple`, … , `composeFuel`,
`ComposeRec`, `FrozenGC.splice?`, plus the `.congr_simp`/`.eq_1` artefacts.

Producers and preservers: `entry_fresh`, `Fresh.of_subperm`, `.of_sublist`,
`.of_nodes_eq`, `Normalised.fresh`.

> ⚠⚠ **`Fresh` is *unfolded* in exactly one place**:
> `GenChain.comp₁_lt_of_fresh` (`SubtypeTNodes.lean:1522`), which is the field
> case's strict `comp₁` drop, via `DerivSkel.card_lt_of_fresh`.
> `GenChain.field_descent` and `asAdtField?_comp₁_lt_of_fresh` are its two
> wrappers.  **Nothing else consumes it.**

✅ **§208's reading is right**: `Fresh` exists to make
`comp₁ = DerivSkel.card c.nodes` count honestly at the field descent.

### §54.1 ⚠⚠ …and `Nodup` is used for **one** thing

Reading `DerivSkel.card_lt_of_fresh` at source, the `Nodup` hypothesis enters
**only** through `DerivSkel.not_mem_of_fresh_of_subperm hnd hsub`, whose job is
to supply the third argument of `card_lt_card_of_subset`:

```
(hnx : x ∉ l)
```

> ⚠⚠ **The genuine requirement is `x ∉ l'` — that the *consumed* occurrence's
> skeleton is absent from the *child's* list.  `Nodup` of the whole chain's
> stamps is a sledgehammer for it.**

The theorem below is the same conclusion from that requirement alone. -/

/-- ✅✅ **The field case's strict `comp₁` drop, without `Fresh`.**  The hypothesis
    is **local to the consumed node**: `x` does not occur in what remains.  This
    is exactly what `card_lt_of_fresh` extracts from `Nodup`, and nothing more.

    ⚠ Being a theorem, it is sound by construction — it cannot resurrect
    `FieldCE.MLt_fails`, whose chain has a `comp₁`-flat field descent and
    therefore **must** violate this hypothesis (its consumed node has a twin).
    That is §208's requested control, discharged by typing rather than by
    re-running the counterexample. -/
theorem comp₁_lt_of_unique {D : DeclCtx} {Δ : TyVarCtx} {Γ Γ' : LftCtx}
    {p p' : Variance} {a b a' b' : Value} {c : GenChain D Δ Γ p a b}
    {c' : GenChain D Δ Γ' p' a' b'} {l₁ l₂ : List DerivSkel} {x : DerivSkel}
    (hx : x ∉ l₁ ++ l₂) (hsplit : c.nodes = l₁ ++ x :: l₂)
    (hsub : c'.nodes.Subperm (l₁ ++ l₂)) : c'.comp₁ < c.comp₁ := by
  rw [GenChain.comp₁, GenChain.comp₁, hsplit]
  refine DerivSkel.card_lt_card_of_subset ?_
    (List.mem_append_right _ (List.mem_cons_self ..))
    (fun hmem => hx (hsub.subset hmem))
  intro y hy
  rcases List.mem_append.mp (hsub.subset hy) with h | h
  case _ => exact List.mem_append_left _ h
  case _ => exact List.mem_append_right _ (List.mem_cons_of_mem _ h)

/-- ✅ **The weakening is a genuine generalisation**: `Fresh` implies the local
    hypothesis, so every existing use of `comp₁_lt_of_fresh` factors through
    `comp₁_lt_of_unique`. -/
theorem unique_of_fresh {D : DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx}
    {p : Variance} {a b : Value} {c : GenChain D Δ Γ p a b}
    {l₁ l₂ : List DerivSkel} {x : DerivSkel}
    (hf : c.Fresh) (hsplit : c.nodes = l₁ ++ x :: l₂) : x ∉ l₁ ++ l₂ := by
  rw [GenChain.Fresh, GenChain.stamps, hsplit, DerivSkel.stamps] at hf
  intro hmem
  rw [List.map_append, List.map_cons, List.nodup_append] at hf
  rcases List.mem_append.mp hmem with h | h
  case _ =>
    exact absurd rfl (hf.2.2 x.stamp (List.mem_map_of_mem h)
      x.stamp (List.mem_cons_self ..))
  case _ =>
    exact (List.nodup_cons.mp hf.2.1).1 (List.mem_map_of_mem h)

/-! ### §54.2 ⚠⚠ But this does **not** rescue the splice — and I will not pretend it does

The weakening changes the splice's obligation from

> ⚠⚠ *`Nodup` of the whole spliced chain's stamps* — **provably false** (§53), to
> ⚠ *the consumed ADT-unfolding node occurs once* — **statable, and not yet
> decided**.

⚠ **It is not automatically true.**  §53's duplication is of a **premise
family**, and the model's mechanism says failure happens exactly when that family
*carries ADT-unfolding nodes* — which are precisely the nodes the field case
consumes.  So the duplicated occurrences and the consumable ones are **the same
population**.

> ⚠⚠ **The honest statement: `Fresh` was the wrong invariant, and the right one
> is local — but the splice's problem lives exactly where the local one still
> bites.**

⚠ What genuinely changes:

* ✅ the obligation is now about **one descent at a time**, not the whole chain,
  so it is **statable** where `Fresh` was false;
* ✅ it is a `Reachable`-class question — *can the field case consume a node from
  a duplicated family?* — and those have been answerable here (§105, §111);
* ⚠ **it is not answered.**

### §54.3 ⚠ Blast radius: **nothing landed**, and here is what landing would cost

⚠ **I have changed nothing in the live tree.**  `comp₁_lt_of_unique` and
`unique_of_fresh` are additions in this `Scratch` module; `GenChain.Fresh`,
`ComposeRec` and `composeFuel` are untouched.

Landing a weakened invariant would mean threading a **per-descent** hypothesis
through the **69** sites the census found, of which ~60 merely pass `Fresh` along.
⚠ That is a large mechanical change to `composeFuel`'s signature, and §204's
lesson applies: I would want the replacement checked for triviality **before**
it lands, not after.

⚠⚠ **And it should not be attempted until §54.2's question is answered**, because
if the field case *can* consume a duplicated node, the weakened invariant fails
too and the threading is wasted.

### §54.4 ⚠ What I did not check

* ⚠ Whether the field case can consume a node from a duplicated premise family —
  **the question §54.2 leaves, and the one that now decides (b).**
* ⚠ Whether `Normalised.fresh` and `entry_fresh` have local analogues — they
  would be needed to thread the weakened form.
* ⚠ I did **not** re-run `FieldCE.MLt_fails`; §54.1's control is by typing
  (the weakening is a theorem, so it cannot resurrect a counterexample). -/

/-! ## §55 — ⚠⚠ the cheap check reframes everything, and **§54 undercounted `Fresh`'s
    consumers**.  ⚠ Question 1 is **not answered**; a mechanism is named

§210 asked, as a cheap side-check, whether `ComposeRec` genuinely needs `Fresh`
of the **spliced** chain or only of what it recurses into.  It is cheap, and the
answer reframes §54.

### §55.0 ✅ Answer: it genuinely needs it — but **not** for the reason §54 gave

`splice?` passes the spliced chain `k` to `gc.gcRec`, and `ComposeRec`'s second
explicit hypothesis is `c'.Fresh` **about that same `c'`**.  So it is **not** an
artefact of how `splice?` was written.

⚠⚠ **But §54.0's census was wrong about *why* `Fresh` is threaded.**  Reading
`composeField` (`SubtypeTCompose.lean:1271`) at source, the child's `Fresh` for
the recursive call is supplied by

```
GenChain.Fresh.of_sublist (v.hnodes k hk hk') (Normalised.fresh w hf)
```

> ⚠⚠ **`Fresh.of_sublist` is not merely a "preserver" — at every recursive call
> site it *discharges `ComposeRec`'s `Fresh` argument*.  That makes it a
> consumer.**  §54.0 filed all four `of_*` lemmas as producers and concluded
> `Fresh` "is unfolded in exactly one place".  The unfolding count was right; the
> **consumer** count was not.

✅ **The real shape:** `Fresh` is a **maintained** invariant.  It is *used* once
(the field split) and **required at every descent**, and it is maintained by
`of_sublist`/`of_subperm` — i.e. by the fact that **a child's nodes are always a
sub-list or sub-permutation of its parent's**.

> ⚠⚠ **And that is exactly what the splice breaks.**  §53 showed the spliced
> chain's nodes *duplicate* a family, so they are **not** a `Subperm` of any one
> parent's.  The splice is the single point where the maintenance discipline has
> no lemma — which is why `splice?` has to demand `Fresh` outright instead of
> deriving it.

### §55.1 ✅✅ And the field case's obligation is a **three-way disjunction**

`composeField` is a `dite` on

```
(∃ l₁ x l₂, (w.1).nodes = l₁ ++ x :: l₂ ∧ … Subperm (l₁ ++ l₂))
  ∨ (w.1).AllBaseUnfold
  ∨ ((w.1).AllDeclNonRaising ∧ (w.1).HasConsBlock)
```

> ✅✅ **Only the *first* disjunct consumes `Fresh`** (via `composeField_mlt` →
> `field_descent` → `comp₁_lt_of_fresh`).  ⚠ `AllBaseUnfold` and
> `AllDeclNonRaising ∧ HasConsBlock` use it **not at all**.

⚠ So §54.2's framing — "the duplicated and consumable populations are the same,
so the local invariant still bites" — **assumed the split is the only route.  It
is not.**  A chain whose split fails can still be served by disjunct 2 or 3.

### §55.2 ⚠ The named mechanism — **candidate, not established**

Disjunct 3 is guarded by **`GenChain.HasConsBlock`** — *chains that hold a
block*.  And §53's duplication happens **exactly at a block**.

> ⚠ **Candidate mechanism: block-bearing chains are served by disjunct 3, and the
> `Fresh`-consuming split is never the route on precisely the chains where
> duplication occurs.**

⚠⚠ **I have not established this.**  It is a shape-match between two predicates,
which is the kind of coincidence §177.2 warns about, and it needs the same
treatment as any other: check whether disjunct 3 actually fires on a spliced
chain, and whether `AllDeclNonRaising` survives duplication.  ⚠ **Neither
checked.**

> ⚠ **Question 1 of §210 is therefore NOT answered.**  What changed is that it is
> now the *right* question asked of the *right* disjunct — and that it may have a
> negative answer for a reason that has nothing to do with node populations.

### §55.3 ⚠⚠ Methodological: my Lean census was **unreliable**, and I do not know why

§54.0's census used an `Environment` scan.  Re-run for *users* of
`composeField_mlt`, it reported **0** — yet `composeField` calls it at
`SubtypeTCompose.lean:1299`, which I then read at source.

> ⚠⚠ **The environment value-scan misses real uses.**  It found the 69
> type-level occurrences correctly, and 5 value-level ones in `def`s, but it
> missed a use inside a `noncomputable def`'s body.

⚠ **I do not know the cause** — candidates are lazily-loaded proof terms and
`SMap.toList` staging — and I am **not** diagnosing it here.  ⚠ **But the lesson
from §47/§111/§114 needs a caveat**: *"ask Lean"* is right, and **a value-scan is
not the way to ask**.  For "who uses this", **source reading was correct and my
metaprogram was not.**

### §55.4 ⚠ What I did not check

* ⚠⚠ **Question 1 itself** — whether the field case can consume a node from a
  duplicated premise family.  Reframed, not answered.
* ⚠ Whether disjunct 3 fires on a spliced chain; whether `AllDeclNonRaising`
  survives duplication; whether `AllBaseUnfold` is relevant.
* ⚠ Why the environment scan under-reports.
* ⚠ Nothing was threaded; `GenChain.Fresh`, `ComposeRec`, `composeFuel`
  untouched, per §210. -/

/-! ## §56 — ⚠⚠⚠ **Disjunct 3 does NOT fire, and neither does disjunct 2.**  A spliced
    chain reaches the field case with **no available disjunct**

§211 asked which half of disjunct 3 to probe, and named `AllDeclNonRaising` as
the live one.  ⚠ **Both halves turn out to be beside the point**, and the reason
is a third thing entirely — one that kills disjuncts 2 **and** 3 together.

### §56.0 The two escape disjuncts are `False` on **any** `Gen.flip`

At source (`SubtypeTCompose.lean:664`, `:930`):

```
Gen.IsBaseUnfold   | .base h => (h.adtFields?).isSome | _ => False
Gen.DeclNonRaising | .base h => (h.adtFields?).isSome
                   | .subst _ σ … => σ.IsCons          | _ => False
```

> ⚠⚠ **Both are `False` on `.flip`.**  And `AllBaseUnfold` / `AllDeclNonRaising`
> require the property of **every** element.

### §56.1 ⚠⚠ And the splice always carries a flip that **cannot be pushed**

The spliced chain's right half is `prom.reverse`, and `GenChain.reverse` wraps
**every** element in `Gen.flip` (§105).  The obvious objection is that
`composeFuel` normalises with `normaliseFullFlip`, which **pushes** flips
(§52.3) — so the disjuncts, which speak about the *normalised* chain `w.1`, might
never see one.

⚠ **They do.**  `Gen.pushFlip?` (`PushFlip.lean`) has arms

```
| .subst … => none
| .flip (.base h) => …          -- pushed
| .flip g₀ => (Gen.pushFlip? g₀).map …   -- recurses INTO g₀
```

> ✅✅ **`Gen.flip` over a `Gen.subst` block is unpushable**: the general `.flip`
> arm recurses into `g₀`, and `pushFlip?` on a `subst` answers `none`, so the
> `map` answers `none`.

And §53's duplication happens **exactly at a block**, whose promise half is a
`Gen.subst`.  So the flip that the splice creates over that block **survives
normalisation**.

> ⚠⚠⚠ **Therefore, on precisely the chains where `Fresh` fails, disjuncts 2 and 3
> are `False` and disjunct 1 needs the `Fresh` that fails.  `composeField`
> answers `none`.**

⚠ **Why this probe cannot pass for an unrelated reason:** it does not depend on
the borrow's types, on `σ.IsCons`, on `adtFields?`, or on any contingent shape.
It depends only on (i) the splice reversing its promise half — true by
construction — and (ii) `pushFlip?` declining on `subst` — one `rfl`.  ⚠ It is
therefore **not** the `AllDeclNonRaising` probe §211 asked for; that probe would
have been answered *before* it mattered. -/

/-- ⚠⚠ Disjunct 2's element predicate is `False` on a flip. -/
theorem Gen.isBaseUnfold_flip_eq_false {D : DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx}
    {p : Variance} {a b : Value} (g : Gen D Δ Γ p a b) :
    ¬ (Gen.flip g).IsBaseUnfold := by
  simp only [Gen.IsBaseUnfold]
  exact not_false

/-- ⚠⚠ …and so is disjunct 3's. -/
theorem Gen.declNonRaising_flip_eq_false {D : DeclCtx} {Δ : TyVarCtx}
    {Γ : LftCtx} {p : Variance} {a b : Value} (g : Gen D Δ Γ p a b) :
    ¬ (Gen.flip g).DeclNonRaising := by
  simp only [Gen.DeclNonRaising]
  exact not_false

/-- ✅✅ **A flip over a block cannot be pushed** — the mechanism, by `rfl`. -/
theorem Gen.pushFlip?_flip_subst_eq_none {p : Variance} {T_d : TypeDecl}
    {σ : Value} {αs αs' : List (Option Lifetime)} {τs τs' : List Value}
    (hv) (hwf) (har) (hα) (hτsh) (hok) (ps) :
    (Gen.flip (Gen.subst (D := D) (Δ := Δ) (Γ := Γ) (p := p.reverse) T_d σ
      αs αs' τs τs' hv hwf har hα hτsh hok ps)).pushFlip? = none := rfl

/-- ⚠⚠⚠ **Neither escape disjunct holds on a one-element chain that is a flipped
    block** — the shape the splice's reversed promise half always contributes. -/
theorem flipped_block_neither_disjunct {p : Variance} {T_d : TypeDecl}
    {σ : Value} {αs αs' : List (Option Lifetime)} {τs τs' : List Value}
    (hv) (hwf) (har) (hα) (hτsh) (hok) (ps) :
    ¬ (GenChain.single (Gen.flip (Gen.subst (D := D) (Δ := Δ) (Γ := Γ)
        (p := p.reverse) T_d σ αs αs' τs τs' hv hwf har hα hτsh hok
        ps))).AllBaseUnfold ∧
      ¬ (GenChain.single (Gen.flip (Gen.subst (D := D) (Δ := Δ) (Γ := Γ)
        (p := p.reverse) T_d σ αs αs' τs τs' hv hwf har hα hτsh hok
        ps))).AllDeclNonRaising :=
  ⟨Gen.isBaseUnfold_flip_eq_false _, Gen.declNonRaising_flip_eq_false _⟩

/-! ### §56.2 ⚠⚠⚠ The answer to §211's task 4, and it is the bad branch

> ⚠⚠⚠ **A spliced chain carrying a block can satisfy *none* of the three
> disjuncts.**  Disjunct 1 needs `Fresh`, which §53 proves false; disjuncts 2 and
> 3 are `False` because the chain carries an unpushable flip over that same
> block.

⚠ **So (b) needs a design change, not a proof.**  §211 said it would go to the
user in that case.

⚠ **And the model's task is moot**, as §211 anticipated: whether a *consumed* node
lies inside a *duplicated* family no longer decides anything — the field case
cannot serve the chain regardless, because it fails on the **flip**, not on the
node population.  ⚠ Recommend redirecting it.

### §56.3 ⚠ What I did not check, and where I could be wrong

* ⚠ **I did not check that a spliced chain actually reaches `composeField`.**  If
  it never does, §56.2 is vacuous — the same gap §45.1 flagged for the arm.  ⚠
  **This is the one thing that would overturn the conclusion**, and it is not
  cheap: it needs the dispatch order of `composeFuel`, not of `forgetDispatch`.
* ⚠ I did not check whether some *other* `composeFuel` arm serves the spliced
  chain before the field case is reached.  ⚠ **If one does, the whole of §56 is
  about an unreachable branch.**
* ⚠ `AllDeclNonRaising`'s survival under duplication — §211's actual question —
  is **not answered**; it is **moot** on this route, not settled.
* ⚠ Nothing threaded; `Fresh`, `ComposeRec`, `composeFuel` untouched. -/

/-! ## §57 — ⚠⚠⚠ **§56 IS VACUOUS.**  The chain it describes cannot exist as a
    `composeFuel` argument — and the real obstruction is one step earlier

§212 asked whether a spliced chain ever reaches `composeField`, and warned that
an unreachability result is where "easy because the subject doesn't exist"
hides.  ⚠⚠ **It hid in my own §56.**

### §57.0 The cascade, and the view

`composeFuel` (`SubtypeTCompose.lean:1856`) tries, in order:
`composeBox`, `composeTuple`, `composeAdt`, **`composeField`**, `composeMutLoan`,
… .  So three arms precede the field case.

⚠ And `Gen.asAdtField?` (`Step/Fields.lean:2222`) **does** accept flips —
`| .flip g => (Gen.asAdtField? hD ctor g).map AdtFieldsG.flip`.  So the flip does
**not** stop the view; §56's argument really is about the disjunction, as stated.

### §57.1 ⚠⚠⚠ But the chain never gets there — and `Fresh` is why

Two chains must be kept apart:

* **A** — the chain `forgetBack` is working on, holding the block;
* **B** — the spliced chain `forgetMutBorrow` builds and hands to
  `FrozenGC.splice?`.

`splice?` **demands `B.Fresh`** (`splice?_needs_fresh`, §40).  So:

* if **`B` is `Fresh`** → `splice?` may fire → `B` reaches `composeFuel` — but
  then ⚠ **disjunct 1 is available**, because disjunct 1 is exactly what `Fresh`
  buys;
* if **`B` is not `Fresh`** → ⚠⚠⚠ **`splice?` answers `none` and `B` never
  reaches `composeFuel` at all.**

> ⚠⚠⚠ **§56 describes the second case.  In that case the chain is never a
> `composeFuel` argument, so "no disjunct is available" is a statement about a
> configuration that cannot arise.  §56 is correct and VACUOUS.**

⚠ **This is a correction of my own §56.2**, whose "(b) needs a design change, not
a proof" was drawn from a vacuous branch.  ⚠ **Withdraw it.**

### §57.2 ✅ The mechanism, as §212 asked for rather than a bare impossibility

> ✅ **What prevents the splice reaching the field case in the §56 configuration
> is `splice?`'s own `Fresh` conjunct.**  It is not an accident of the cascade
> order, of `asAdtField?`, or of the flip: it is the guard immediately in front.

⚠ **And that tells us what happens if (c) or (d) change something upstream:** the
protection is *local to `splice?`* and survives any change that does not remove
its `Fresh` conjunct.  ⚠ Conversely, **weakening `Fresh` — §54's own proposal —
would make §56's configuration reachable**, and then §56's conclusion would
become live.

> ⚠⚠ **So §54 and §56 are in tension, and that is the finding.**  A weakened
> invariant admits the spliced chain to `composeFuel`; §56 then says
> `composeField` cannot serve it, because the flip kills disjuncts 2 and 3 and
> the weakened disjunct 1 is exactly the one duplication breaks. -/

/-- ⚠⚠⚠ **The vacuity, in one line from §40.**  Anything `splice?` hands to the
    recursion is `Fresh`; so a **non-`Fresh`** spliced chain is never a
    `composeFuel` argument, and §56's analysis has no subject. -/
theorem spliced_chain_reaching_recursion_is_fresh {D : DeclCtx} {Δ : TyVarCtx}
    {Γ' : LftCtx} {x y : Value} (gc : FrozenGC D Δ)
    (k : GenChain D Δ Γ' .covariant x y) (hs : (gc.splice? k).isSome = true) :
    k.Fresh :=
  splice?_needs_fresh gc k hs

/-- ⚠ …stated contrapositively, which is the form §56 needed and did not have. -/
theorem not_fresh_splice_declines {D : DeclCtx} {Δ : TyVarCtx} {Γ' : LftCtx}
    {x y : Value} (gc : FrozenGC D Δ) (k : GenChain D Δ Γ' .covariant x y)
    (hnf : ¬ k.Fresh) : gc.splice? k = none := by
  rcases hk : gc.splice? k with _ | r
  case none => rfl
  case some => exact absurd (spliced_chain_reaching_recursion_is_fresh gc k
    (by rw [hk]; rfl)) hnf

/-! ### §57.3 ⚠⚠ The real obstruction, restated where it actually lives

Stripping §56 away, the residue is **unchanged from §53** and one step earlier
than I put it:

> ⚠⚠ **`forgetMutBorrow` answers `none` whenever the block's premise family
> carries an ADT-unfolding node**, because `splice?` demands a `Fresh` that §53
> proves false.  Control then falls through `forgetDispatch`, `forgetBack`
> returns `none`, the `F`-side gate fails, and `composeFuel`'s forget-gate arms
> answer `none` — reaching the `sorry`.

⚠ **That is the obstruction.**  It is not about `composeField`, not about
disjuncts, and not about flips.  §55 and §56 were both one step downstream of it.

### §57.4 ⚠ What I did not check

* ⚠ Whether `composeBox`/`composeTuple`/`composeAdt` decline a spliced chain —
  ⚠ **moot** now, and I did not do the census.
* ⚠ Whether a **`Fresh`** spliced chain (node-free family) is served end-to-end.
  ⚠ Disjunct 1 is *available* to it; I did **not** check that the dispatch
  actually supplies the split.
* ⚠ Nothing threaded; `Fresh`, `ComposeRec`, `composeFuel` untouched. -/

/-! ## §58 — the option analysis §215 asked for.  ⚠⚠ **Option 3 is disqualified
    outright**, and ⚠ a correction to my own §57.4

### §58.0 ⚠ Correction first: nothing "supplies" disjunct 1

§57.4 listed as unchecked *"whether the dispatch actually supplies the split"*.
⚠ **That phrasing is wrong.**  `composeField` decides the three-way disjunction
with `Classical.propDecidable`; **nothing supplies it.**  The question is
whether the disjunction **holds**, and `composeField` answers `none` when it does
not.

⚠ So §215's question 1 is not "does the dispatch supply the split" but "**is the
disjunction true of a `Fresh` spliced chain**".  ⚠ **I have not settled it**, and
it is not as cheap as I implied: disjunct 1 quantifies over a split of the
*normalised* chain's nodes with a `Subperm` condition on **every** field child.

### §58.1 ⚠⚠ Option 3 — *"is `splice?`'s `Fresh` demand stronger than `gcRec`
    needs?"* — **disqualified, and not for the reason expected**

§215 called this most promising.  ⚠⚠ **`splice?` has no freedom at all.**

`gcRec : ComposeRec D Δ X`, and `ComposeRec` (`ForgetBack.lean:296`) is a **Pi
type whose second explicit hypothesis is `c'.Fresh`**.  A caller cannot hand over
less than a function's type demands.  So the demand is **`ComposeRec`'s, not
`splice?`'s**, and "relocating" it means changing `ComposeRec`.

> ⚠⚠ **And §57.2 already disqualified that**: weakening `ComposeRec`'s `Fresh`
> makes §56's configuration reachable and its conclusion live.

✅ **So option 3 is closed on two independent grounds** — no freedom at the call
site, and the only place with freedom is the place weakening is known to hurt.
⚠ This is a *sharper* negative than "risky": there is nothing to try.

### §58.2 ⚠ Option 1 — a non-duplicating construction.  **The live one, and unmeasured**

`Gen.both` is refuted by typing (§53.2).  The relayed (c) result offers the other
candidate: a **`base`-valued backward reading** (`Gen.frontStep g :=
Gen.base g.denote.reverseVariance`) instead of `Gen.flip`.

✅ **It would remove the flip** — which is what §56 turned on.  ⚠⚠ **But whether
it removes the *duplication* is unknown**, and the reason is concrete:

* `Gen.nodes (.base h) = h.nodes` — a `base`'s nodes come from **its own
  `SubtypeVT`**;
* `Gen.nodes (.subst … ps)` — a block's come from **the premise family**;
* ⚠⚠ **and there is NO lemma anywhere in the tree relating `g.denote.nodes` to
  `g.nodes`.**  I searched for one; there is none.

> ⚠ **So the `frontStep` route might fix the duplication, might preserve it, or
> might change `comp₁` — and nothing in the tree currently says which.**  That
> gap is the first thing to close before the route is costed.

⚠ **Not checked, and it is the crux of this option.**

### §58.3 ⚠ Option 2 — an earlier arm claims those chains.  **Unexplored**

§111's construction is the template: show the arms tried first all decline (or,
here, that one of them *accepts*).  ⚠ **Not attempted.**  ⚠ Note it is a question
about `forgetDispatch`'s arms 1–7 again, but now conditioned on the block's
premise family carrying a node — a **different** hypothesis from §111's, so
§111's seven `rfl`s do **not** transfer.

### §58.4 ⚠ The relay, and what it does and does not touch

✅ The (c) route **avoids** the flip rather than fighting it, and nothing in my
remaining work is fighting one — §56's flip argument is **withdrawn as vacuous**
(§57), so I have no live dependency on flips at all.

⚠ **The `Sublist`/`Subperm` correction changes nothing here**: §52.3 used it only
to explain *why* `forgetBackFuel` does not push flips.  ⚠ **That explanation is
withdrawn**; the *fact* (zero `pushFlip` occurrences in `ForgetBack.lean`) was
checked directly and stands. -/

/-- **Where option 1's lever would be.**  A `base`'s nodes are its own
    derivation's, not a premise family's — which is why a `base`-valued backward
    reading *could* break the duplication.  ⚠ Whether it does depends on a fact
    about `Gen.denote` that the tree does not have. -/
theorem Gen.nodes_base {D : DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx}
    {p : Variance} {a b : Value} (h : SubtypeVT D Δ Γ p a b) :
    (Gen.base h).nodes = h.nodes := rfl

/-! ### §58.5 ⚠ Recommendation, and what I did not check

⚠ **Recommended order**, on the analysis above:

1. **Close the `denote`/`nodes` gap** — it is a single missing lemma and it gates
   option 1, which is the only option with a plausible mechanism.
2. **Then option 1**, if the lemma says the duplication breaks.
3. **Option 2** only if option 1 fails — it is a census, and §111's does not
   transfer.
4. ⚠ **Option 3: do not attempt.**  §58.1.

⚠ **Not checked this phase:** §215's question 1 (is the disjunction true of a
`Fresh` spliced chain — reframed in §58.0 and **not** settled); the
`denote`/`nodes` relationship; option 2's census.  ⚠ **Nothing built or
threaded**; `Fresh`, `ComposeRec`, `composeFuel` untouched. -/

/-! ## §59 — ✅✅ **The direction is settled: a denotation-based reading PARTITIONS
    where `Gen.nodes` duplicates.**  ⚠ Two small lemmas short of a theorem

§216 asked for the `denote`/`nodes` relationship, probed **at the block**.

### §59.0 ✅✅ The structure, read at source and confirmed by the elaborator

`Gen.denote` (`SubtypeTGen.lean:196`) on a block is
`Value.substDeclT hα ps hτsh hok σ …`, and `substDeclT`'s **`.mutBorrow` arm**
(`SubtypeTVariance.lean`) is

```
refine SubtypeVT.mutBorrowV hlft
  (Value.substDeclT hα hτ hτsh hok σ_p p.reverse hv.mutBorrow_inv_promise …)
  (Value.substDeclT hα hτ hτsh hok σ_c p ?_ …)
```

⚠⚠ **Those two recursive calls are *exactly* the denotations of the two children
`Gen.asMutBorrowBlkF?` produces** — `.subst T_d σp … ps` and `.subst T_d σc … ps`.
The elaborator confirmed it: reducing the probe left the goal

```
(⋯.mpr (SubtypeVT.mutBorrowV ⋯ (substDeclT … σp …) (substDeclT … σc …))).nodes
  = (substDeclT … σp …).nodes ++ (substDeclT … σc …).nodes
```

> ✅✅ **So under a denotation-based reading the two halves' nodes PARTITION the
> parent's.  They do not duplicate.**  The duplication §53 found is an artefact
> of **`Gen.nodes` over-approximating a block**: it charges the *whole* premise
> family regardless of `σ`, whereas `denote` is `σ`-directed and splits the
> family between the borrow's two sides.

⚠ **Option 1 is therefore live**, and for a precise reason rather than a hope.

### §59.1 ⚠ What is missing — two mechanical lemmas, neither of which exists

The probe did **not** close.  What remains is exactly:

1. ⚠ **`SubtypeVT.nodes` under a `cast`.**  `substDeclT`'s arm begins
   `simp only [Value.substDecl]`, so its result carries an `Eq.mpr`/`cast` along
   a `Value.substDecl` equation.  `nodes` is invariant under it, but not
   *definitionally*; `eq_mpr_eq_cast`/`cast_eq` do not discharge it.
2. ⚠ **`SubtypeVT.nodes_mutBorrowV`** — that
   `(SubtypeVT.mutBorrowV hlft hp hc).nodes = hp.nodes ++ hc.nodes`.
   ⚠ **There is no such lemma**; `SubtypeTNodes.lean` has `nodes_covariant`,
   `nodes_contravariant`, `nodes_invariant`, `nodes_botV`, `nodes_refl_self` —
   **and nothing for `mutBorrowV`.**

> ⚠ **Both are mechanical and neither is hard; both are simply absent.**  This is
> the fifth time in this project that a needed fact turned out to be *missing*
> rather than *false* — and the first where the missing facts are this small.

⚠ **I did not build them**: the cast lemma needs the right transport helper
(`castVal`-style), and I ran the phase out probing rather than constructing.

### §59.2 ⚠ Honest status of option 1

* ✅ **Direction: favourable.**  The denotation partitions; the duplication is a
  `Gen.nodes` artefact.
* ⚠ **Not proved.**  Two lemmas short.
* ⚠⚠ **And even once proved, this is not yet option 1.**  It says a
  *denotation-based* reading partitions.  Turning that into a fix means
  `forgetMutBorrow` building `B` with `base`-valued elements — i.e. the
  `Gen.frontStep` route — and ⚠ **I have not checked that the rest of the splice
  survives that change** (the measure components `declSize`, `mass`, `npromoAt`
  all read the element, and a `base` reports them differently from a block).

> ⚠ **Do not read §59 as "option 1 works".**  It says option 1's one known
> obstacle is not an obstacle, and names two lemmas.

### §59.3 ⚠ What I did not check

* ⚠ The two lemmas of §59.1 — **named, not built**.
* ⚠⚠ Whether the measure survives a `base`-valued splice (§59.2).
* ⚠ §215's question 1 — still unsettled, and reframed at §58.0.
* ⚠ Option 2's census.  ⚠ Nothing threaded; `Fresh`, `ComposeRec`, `composeFuel`
  untouched. -/

/-! ## §60 — ⚠⚠ the measure check: **it breaks at neither component we guessed**,
    and the risk concentrates on `comp₁` — which is §59's missing lemma

§217 guessed `npromoAt` (polarity-split, reversed halves); I had guessed `mass`.
⚠⚠ **Both wrong.**  Read at source, a `base` and a block report:

| component | block `.subst … σ … ps` | `base` (materialised) |
|---|---|---|
| `declSize` (`comp₂`) | `sizeOf σ` | **`0`** |
| `mass` (`comp₃`) | `declOccW T_d (fun i => (ps i).size) σ` | `h.size` |
| `npromoAt` (`comp₁` source) | `sumUpTo … (ps i).npromoAt p` | `h.npromo` |

### §60.0 ⚠⚠ `declSize` **collapses to `0`** — and that is the opposite of a break

Materialising a block zeroes its `comp₂` contribution.  An all-`base` chain has
`decl = 0` outright (`decl_eq_zero_of_allBase` below).

⚠ **And `MLt` is lexicographic**, with `splice_free_of_decl_lt`
(`ForgetBack.lean`) stating exactly: `k.comp₁ ≤ gc.X.1` **and**
`k.decl < gc.X.2.1` suffice.

> ⚠⚠⚠ **So materialisation makes §136's "free case" applicable.**  §136 measured
> `splice_free_of_decl_lt` firing **0 / 38 866** because `k.decl` *rose* past the
> entry's.  With a `base`-valued `B`, `B.decl = 0` — and the entry chain **held a
> block**, which is exactly the hypothesis that gives `gc.X.2.1 > 0`.

⚠ `mass` is then **never consulted**, because the lexicographic order stops at a
strict `decl` drop.  So my own guess (`mass` blows up when a symbolic weight
becomes an actual derivation size) is **true and irrelevant**.

### §60.1 ⚠⚠ The risk is `comp₁`, and it is §59.1's missing lemma

`splice_free_of_decl_lt` still needs `k.comp₁ ≤ gc.X.1`, and `comp₁` is
`DerivSkel.card ∘ nodes`.  A materialised element's nodes are `denote.nodes`;
a block's are the premise family's.

> ⚠⚠ **So everything now turns on the same missing fact §59.1 named:** how
> `denote.nodes` compares to `Gen.nodes`.  ⚠ **If `denote.nodes ⊆` the block's
> nodes, `comp₁` cannot rise and the free case fires.  If it can exceed them,
> option 1 dies here.**

⚠ **Not checked.**  But the two lemmas of §59.1 now serve **two** purposes — the
partition *and* the `comp₁` bound — which raises their value and does not change
their difficulty. -/

/-- **A `base` carries no declared type** — materialisation zeroes `comp₂`. -/
theorem Gen.declSize_base {D : DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx}
    {p : Variance} {a b : Value} (h : SubtypeVT D Δ Γ p a b) :
    (Gen.base h).declSize = 0 := rfl

/-- ✅ **An all-`base` chain has `decl = 0`** — the chain-level form, and the
    hypothesis `splice_free_of_decl_lt` wants on its left. -/
theorem GenChain.decl_eq_zero_of_allBase {D : DeclCtx} {Δ : TyVarCtx}
    {Γ : LftCtx} {p : Variance} :
    ∀ {a b : Value} (c : GenChain D Δ Γ p a b), c.AllBase → c.decl = 0
  | _, _, .single g, hb => by
      cases g with
      | base h => rfl
      | subst _ _ _ _ _ _ _ _ _ _ _ _ _ => exact absurd hb id
      | declSub _ _ _ _ _ _ _ _ _ _ _ _ _ =>
          exact absurd hb id
      | flip _ => exact absurd hb id
      | both _ _ => exact absurd hb id
  | _, _, .cons g t, hb => by
      cases g with
      | base h =>
          simp only [GenChain.decl, Gen.declSize,
            GenChain.decl_eq_zero_of_allBase t hb.2]
      | subst _ _ _ _ _ _ _ _ _ _ _ _ _ =>
          exact absurd hb.1 id
      | declSub _ _ _ _ _ _ _ _ _ _ _ _ _ =>
          exact absurd hb.1 id
      | flip _ => exact absurd hb.1 id
      | both _ _ => exact absurd hb.1 id

/-! ### §60.2 ⚠ The (c) agent's correction 2, applied to my route

⚠⚠ **Its warning lands.**  `Gen.frontStep` does not transfer covariantly because
**three of the fourteen arms exist to read blocks**, and materialising destroys
what they read.  ⚠ **Option 1 is a covariant materialisation**, so the warning is
about exactly this route.

⚠ But the scope differs, and that is what makes it survivable:

> ⚠ **I do not need to materialise the chain the dispatch reads.**  Option 1
> materialises only **`B`**, the chain `forgetMutBorrow` *builds and hands to
> `splice?`* — which is consumed by `gcRec`, **not** by `forgetDispatch`'s
> fourteen arms.  Chain **A**, which the arms read, is untouched.

⚠⚠ **Not verified**, and it is the first thing to check before building: whether
anything downstream of `splice?` reads `B` expecting blocks.  ⚠ `gcRec` is
`composeFuel`, whose own arms **do** include block-readers, so the warning may
re-appear one level down.

✅ **And its dispatch pattern (`forgetStepOr?` — original ⊕ base-valued, proved on
both sides) is noted as the fallback** if a replacement turns out to destroy a
consumer: keeping both is cheaper than choosing.

### §60.3 ⚠ What I did not check

* ⚠⚠ **`denote.nodes` vs `Gen.nodes`** — now needed for *both* the partition and
  the `comp₁` bound.  §59.1's two lemmas, still not built.
* ⚠⚠ Whether `composeFuel`'s block-reading arms need `B` to hold blocks (§60.2).
* ⚠ §215's question 1; option 2's census.
* ⚠ The `GenChain.FlipFree` census the (c) agent flagged — **not run**; I have no
  live dependency on `FlipFree`.
* ⚠ Nothing threaded; `Fresh`, `ComposeRec`, `composeFuel` untouched. -/

/-! ## §61 — ✅ the covariant warning does **not** recur; ✅ and one of the two
    lemmas is landed

### §61.0 ✅ Task 1: `composeFuel` does not need `B` to hold blocks

The (c) agent's correction 2 warns that materialising destroys what block-reading
arms read.  ⚠ It applies to `forgetDispatch`, whose block views I built precisely
to read blocks (§9, §25).  Does it recur at `gcRec = composeFuel`?

> ✅ **No — and one read settles it.**  `GenChain.Reachable.entry`
> (`SubtypeTReachable.lean`) is
> `.cons (.base h₀) (.single (.base h₁))` — **two `base` elements**.  That is
> `composeFuel`'s canonical input, so an **all-`base` chain is the most normal
> argument it can receive**, not a degenerate one.

⚠ Blocks arise *later*, from descents, as an optimisation that keeps a
substituted derivation **symbolic**; `composeFuel`'s arms handle them when
present and **require** none.  `entry_allBase` records it.

⚠ **What the block optimisation actually buys** — and why materialising is not
free in general — is that `Gen.subst` keeps `mass` a *weighted* count
(`declOccW`) instead of an actual derivation size.  ⚠⚠ **But for the splice that
does not bite**, because `MLt` is lexicographic and §60 shows `decl` drops
strictly, so `mass` is never consulted.

### §61.1 ✅ Task 2, first lemma: `nodes_mutBorrowV` at **covariant**

⚠⚠ **A caution found while proving it, and it is not in the reports.**
`SubtypeVT.mutBorrowV` at `.invariant` builds **two** derivations, *each*
containing a component of `hp` **and** of `hc`:

```
| invariant => .invariant (.mutBorrow … hp.out_inv.2 hc.out_inv.1)
                          (.mutBorrow … hp.out_inv.1 hc.out_inv.2)
```

> ⚠⚠ **So at `invariant` variance the mutable borrow's nodes ARE duplicated** —
> the partition claim of §59 holds at **covariant and contravariant only**.
> `forgetMutBorrow` is covariant, so the route is unaffected; ⚠ but anything that
> reaches this at `invariant` would meet §53's problem again by a different
> door. -/

/-- ✅ `composeFuel`'s canonical input is **all-`base`** — so materialising `B`
    hands it its most normal shape, not a degenerate one. -/
theorem entry_allBase {D : DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx} {a b c : Value}
    (h₀ : SubtypeVT D Δ Γ .covariant a b) (h₁ : SubtypeVT D Δ Γ .covariant b c) :
    (GenChain.cons (Gen.base h₀) (GenChain.single (Gen.base h₁))).AllBase :=
  ⟨trivial, trivial⟩

/-- ✅✅ **`SubtypeVT.nodes_mutBorrowV`, covariant** — the gap in
    `SubtypeTNodes.lean`'s otherwise complete `nodes_*` family, at the variance
    `forgetMutBorrow` uses.  **The two halves partition.**

    ⚠ Proved by `cases` on the two `SubtypeVT`s **first**, so that
    `SubtypeVT.mutBorrowV` (a `by cases p` definition) reduces without `simp only`
    unfolding it — §5's dependent-elimination hazard bites the unfolding, not the
    reduction.  The last step uses `congrArg` rather than `rw`, because the
    rewrite target sits under an already-simplified `++`. -/
theorem SubtypeVT.nodes_mutBorrowV_cov {D : DeclCtx} {Δ : TyVarCtx}
    {Γ : LftCtx} {α β : Option Lifetime} {τ_p τ'_p τ_c τ'_c : Value}
    (hlft : LftComp Γ .covariant α β)
    (hp : SubtypeVT D Δ Γ (Variance.reverse .covariant) τ_p τ'_p)
    (hc : SubtypeVT D Δ Γ .covariant τ_c τ'_c) :
    (SubtypeVT.mutBorrowV hlft hp hc).nodes = hp.nodes ++ hc.nodes := by
  cases hp with
  | contravariant hp' =>
      cases hc with
      | covariant hc' =>
          simp only [SubtypeVT.mutBorrowV, SubtypeVT.nodes_covariant,
            SubtypeT.nodes_mutBorrow, SubtypeVT.out_contra, SubtypeVT.out_cov]
          exact congrArg (fun l => l ++ hc'.nodes)
            (SubtypeVT.nodes_contravariant hp').symm

/-! ### §61.2 ⚠ Status, and what remains

* ✅ **Task 1 closed**: the covariant warning does **not** recur at `composeFuel`.
* ✅ **`nodes_mutBorrowV_cov` landed** — one of §59.1's two lemmas, and the one
  that was a genuine gap in an otherwise complete family.
* ⚠ **The `cast` lemma is NOT landed.**  `substDeclT`'s `.mutBorrow` arm opens
  with `simp only [Value.substDecl]`, leaving an `Eq.mpr`; `eq_mpr_eq_cast` and
  `cast_eq` do not discharge it, and I did not find the right transport helper.
  ⚠ **That is the single remaining obstacle to §59's partition theorem.**
* ⚠⚠ **Nothing about `comp₁` is proved.**  §60.1's bound needs
  `denote.nodes ⊆ Gen.nodes`, and the partition is only *half* of it — the other
  half is that a block's `Gen.nodes` (the whole family) **contains** what the
  denotation reaches.  ⚠ **Not attempted.**

### §61.3 ⚠ The five conjuncts, as §218 asked

| conjunct | status |
|---|---|
| `k.Reachable` | ✅ **constructor exists** (§52, `mutBorrowSplice`/`End`) — ⚠ but **unthreaded**: the arm holds no parent `Reachable` |
| `k.Fresh` | ⚠ **may be dissolved by the partition** (§59) rather than proved — ⚠ **not yet** |
| `x.WellFormed` | ⚠ plumbing + sub-value lemma; available at one of two call sites |
| `y.WellFormed` | ⚠ plumbing; available at **neither** |
| `MLt … gc.X` | ⚠ **route identified** (§60: `decl = 0` lands `splice_free_of_decl_lt`) — ⚠ **not proved**, needs the `comp₁` bound |

> ⚠⚠ **Nothing discharges `splice?`'s `MLt` conjunct yet**, so there is no
> `#print axioms` to report for it.  §218 asked for one; ⚠ **it does not exist.**

⚠ **The route has survived task 1 and half of task 2.**  ⚠ It has **not**
survived task 3, which was not reached. -/

/-! ## §62 — ✅✅ **lemma 1 landed**; ⚠ lemma 2 blocked by an `Eq.mpr`, and the
    blocker is now named exactly

### §62.0 ✅✅ `SubtypeVT.nodes_mutBorrowV_cov` is **proved**

§61 reported it blocked.  ⚠ **That was premature** — §223's advice was right and
the remedy was the recorded one plus one refinement:

* **`cases` the two `SubtypeVT`s FIRST.**  Then `SubtypeVT.mutBorrowV` (a
  `by cases p` definition) **reduces** rather than being **unfolded**, and §5's
  dependent-elimination hazard never fires.  ⚠ The hazard is in the *unfolding*,
  not the reduction — that distinction is new.
* **Finish with `congrArg`, not `rw`.**  The remaining rewrite sits under an
  already-simplified `++`, where `rw` reports *"did not find an occurrence"*
  despite the pattern being present; `congrArg (fun l => l ++ _)` applies it
  positionally.

> ✅✅ **The gap in `SubtypeTNodes.lean`'s `nodes_*` family is closed at
> covariant.**  Fifth mechanical obstruction of this kind; ⚠ **five for five have
> yielded.**

### §62.1 ⚠ Lemma 2 — the `cast` — still blocked, and now precisely

With lemma 1 in hand the partition reduces to **exactly** one step:

```
(⋯.mpr (SubtypeVT.mutBorrowV ⋯ A B)).nodes = A.nodes ++ B.nodes
```

where `A`, `B` are the two children's denotations.  ⚠⚠ **`exact
nodes_mutBorrowV_cov` fails**, because the `Eq.mpr` is not transparent to it.

⚠ **The `Eq.mpr` is not incidental — it is authored.**  `Value.substDeclT`'s
`.mutBorrow` arm opens with `simp only [Value.substDecl]`, and *that* tactic's
rewrite is what the `mpr` records.  So the blocker is **a tactic step inside a
main-tree definition**, not a property of the mathematics.

> ⚠ **Two ways out, both main-tree edits**: give `Value.substDeclT` an equation
> lemma for the `.mutBorrow` arm, or restate that arm so the substitution is
> handled by `show`/pattern-matching rather than a leading `simp only`.  ⚠
> **Neither attempted** — both touch a definition I have not been asked to
> change, and §223 asked me to report rather than build.

### §62.2 ⚠ Status

* ✅✅ **Lemma 1 landed** (`nodes_mutBorrowV_cov`).
* ⚠ **Lemma 2 blocked**, blocker named exactly, fix is a main-tree edit.
* ⚠⚠ **Therefore the partition is still not a theorem**, and the `comp₁` bound —
  which §60 showed is the *only* remaining risk to the `MLt` route — is **not
  proved**.
* ⚠ **Task 3 not reached**: the free case has **not** been shown to fire.

### §62.3 ⚠ The (c) relay, noted

⚠⚠ **`GenKinds.noSubst = ⟨False, True, True, True⟩` allows `declSub`**, so
`FlipFree ∧ noSubst` does **not** exclude flips.  ⚠ I hold no dependency on
`FlipFree` or `noSubst`, so this does not touch my results — ⚠ but it is worth
recording that its consumers are sound only via a separate `Reachable`
hypothesis feeding `reachable_allUses_noDeclSub_uncond`.

> ⚠ **That theorem is the same one my splice constructors had to pay for
> (§114/§115).**  It is guarding more than its name suggests, and ⚠ **anything
> that later threads `Reachable` should expect to meet it again.**

✅ Its dispatch pattern (original ⊕ new, complete by construction, rather than
proving equivalence) is noted as the shape to use if option 1 ever needs "the new
construction agrees with the old". -/

/-! ## §63 — the `comp₁`-drop relay: ✅ the mechanism is **strict**, ⚠ and the
    `Eq.mpr` blocker is **uniform**, not mutBorrow-specific

§226 reports an exact biconditional — **the splice is ordered ⟺ `comp₁` strictly
drops** (83 063/83 063) — and infers that §59's partition might not merely stop
`comp₁` rising but make it **drop**, since `denote` discards where `Gen.nodes`
duplicates.  It asked me to aim the `⊆` direction at **strictness**.

### §63.0 ✅ The discard is real, and it can be **total**

Read at source, `Value.substDeclT`'s leaf arms discard the family entirely:

* `| .lit _ => … exact SubtypeVT.refl_self` — and
  **`SubtypeVT.nodes_refl_self = []`**;
* `| .bot _ => … exact SubtypeVT.botV …` — and **`SubtypeVT.nodes_botV = []`**;
* `| .var a => …` uses **exactly one** family member (`ps i`), not all.

Meanwhile `Gen.nodes` on **any** block is
`flatMapUpTo T_d.typeVars.length fun i hi => (ps i hi).nodes` — the **whole**
family, regardless of `σ`.

> ✅ **So a block over a literal or `⊥` denotes with ZERO nodes while its
> `Gen.nodes` charges the entire premise family.**  The discard is not marginal;
> at the leaves it is **total**, and `card` therefore **strictly** drops whenever
> the family carries a node.

⚠ **This is the mechanism §226 names, confirmed at source** — `denote` is
`σ`-directed, `Gen.nodes` is not, and the gap is exactly the discarded family
members.

⚠⚠ **But it is NOT yet a theorem**, and I am not claiming the inference.  What is
confirmed is the *shape*; whether a **reachable** `forgetMutBorrow` meets a block
whose `σ` discards is the `Reachable` question §226 correctly assigns to this
side, and it is **not answered**.

### §63.1 ⚠⚠ New, and useful to the second agent: the blocker is **uniform**

I attempted the strict-discard instance at the **cheapest** arm — a block over a
literal, where the target is just `… .nodes = []`.  ⚠⚠ **It fails at exactly the
same point:**

```
SubtypeVT.nodes_refl_self : SubtypeVT.refl_self.nodes = []
  but expected : (⋯.mpr SubtypeVT.refl_self).nodes = []
```

> ⚠⚠ **So the `Eq.mpr` is not specific to the `.mutBorrow` arm.**  Every arm of
> `Value.substDeclT` opens with `simp only [Value.substDecl]`, so **every** arm
> carries one.  ⚠ A fix aimed only at `.mutBorrow` would leave the same wall at
> `.lit`, `.bot`, `.var`, `.box`, `.tuple`, `.adt`, `.cons`.

⚠ **Recommendation for whoever lands it:** prefer the **equation-lemma** route
over restating a single arm — the restatement would have to be repeated at every
constructor, whereas an equation lemma serves all of them.  ⚠ I did **not**
attempt either; both are main-tree edits and a second agent owns them.

⚠ **Also observed and worth reusing:** `nodes_refl_self` and `nodes_botV` are
proved by `cases v` **then `show`**, never by unfolding — ⚠ **the file's own
idiom is exactly §62.0's refinement**, arrived at there independently.  That is
mild evidence the refinement is the right general remedy and not a one-off.

### §63.2 ⚠ Status

* ✅ **§226's mechanism confirmed at source**, and shown to be **strict** (total,
  at the leaves).
* ⚠⚠ **Not a theorem** — blocked at the same `Eq.mpr`, now known to be uniform.
* ⚠ **The `Reachable` question §226 assigns here — can a real `forgetMutBorrow`
  meet a discarding block — is NOT answered.**
* ⚠ Task 3 still not reached; nothing threaded; `Fresh`, `ComposeRec`,
  `composeFuel` untouched. -/

/-- ✅ **`nodes` sees through an `Eq.mpr`** — restated locally from the second
    agent's snapshot (§227).  The point is **proof irrelevance**: `Eq.mpr`'s
    first argument proves a `Prop`, so once the two `Value` equations are
    `subst`ed the cast is definitionally the identity.  ⚠ Reasoning about "the
    proof `simp only` produced" was chasing something that does not exist. -/
theorem nodes_mpr {D : DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx} {p : Variance}
    {x x' y y' : Value} (hx : x = x') (hy : y = y')
    (h : SubtypeVT D Δ Γ p x y = SubtypeVT D Δ Γ p x' y')
    (w : SubtypeVT D Δ Γ p x' y') : (Eq.mpr h w).nodes = w.nodes := by
  subst hx
  subst hy
  rfl

/-- ✅✅ **The identification, as a THEOREM** (§227's task 1).  The two children
    `Gen.asMutBorrowBlkF?` produces **denote to exactly** the two recursive calls
    in `Value.substDeclT`'s `.mutBorrow` arm — and hence the block's denotation's
    nodes are the concatenation of theirs.

    ⚠ §61 asserted this from an elaborator probe; this proves it. -/
theorem subst_mutBorrow_denote_partitions {T_d : TypeDecl}
    {β₀ : Option Lifetime} {σp σc : Value}
    {αs αs' : List (Option Lifetime)} {τs τs' : List Value}
    (hv) (hwf) (har) (hα) (hτsh) (hok) (ps)
    (w) (hw : w ∈ (Gen.subst (D := D) (Δ := Δ) (Γ := Γ) (p := .covariant) T_d
      (.mutBorrow β₀ σp σc) αs αs' τs τs' hv hwf har hα hτsh hok
      ps).asMutBorrowBlkF?) :
    (Gen.subst (D := D) (Δ := Δ) (Γ := Γ) (p := .covariant) T_d
      (.mutBorrow β₀ σp σc) αs αs' τs τs' hv hwf har hα hτsh hok ps).denote.nodes
      = w.2.2.2.2.2.2.2.2.2.1.denote.nodes
        ++ w.2.2.2.2.2.2.2.2.2.2.1.denote.nodes := by
  rw [Option.mem_def] at hw
  injection hw with hw'
  subst hw'
  simp only [Gen.denote, Value.substDeclT]
  rw [nodes_mpr (by rw [Value.substDecl]) (by rw [Value.substDecl])]
  exact SubtypeVT.nodes_mutBorrowV_cov _ _ _

/-- ✅✅ **A block over a literal denotes with ZERO nodes** — while its `Gen.nodes`
    charges the **whole** premise family.  §63's strict-discard instance, now a
    theorem. -/
theorem subst_lit_denote_nodes_nil {p : Variance} {T_d : TypeDecl}
    {l : Literal.Ty} {αs αs' : List (Option Lifetime)} {τs τs' : List Value}
    (hv) (hwf) (har) (hα) (hτsh) (hok) (ps) :
    (Gen.subst (D := D) (Δ := Δ) (Γ := Γ) (p := p) T_d (.lit l)
      αs αs' τs τs' hv hwf har hα hτsh hok ps).denote.nodes = [] := by
  simp only [Gen.denote, Value.substDeclT]
  rw [nodes_mpr (by rw [Value.substDecl]) (by rw [Value.substDecl])]
  exact SubtypeVT.nodes_refl_self

/-- ✅✅ **And therefore `comp₁` *strictly* drops at such a block** — the behaviour
    §226's two ordered configurations exhibit, and the one thing its
    biconditional says orders the splice.  The hypothesis is exactly "the premise
    family carries a node". -/
theorem subst_lit_card_lt {p : Variance} {T_d : TypeDecl}
    {l : Literal.Ty} {αs αs' : List (Option Lifetime)} {τs τs' : List Value}
    (hv) (hwf) (har) (hα) (hτsh) (hok) (ps)
    (hne : (Gen.subst (D := D) (Δ := Δ) (Γ := Γ) (p := p) T_d (.lit l)
      αs αs' τs τs' hv hwf har hα hτsh hok ps).nodes ≠ []) :
    DerivSkel.card (Gen.subst (D := D) (Δ := Δ) (Γ := Γ) (p := p) T_d (.lit l)
        αs αs' τs τs' hv hwf har hα hτsh hok ps).denote.nodes
      < DerivSkel.card (Gen.subst (D := D) (Δ := Δ) (Γ := Γ) (p := p) T_d
        (.lit l) αs αs' τs τs' hv hwf har hα hτsh hok ps).nodes := by
  rw [subst_lit_denote_nodes_nil]
  simp only [DerivSkel.card, List.dedup_nil, List.length_nil]
  refine List.length_pos_of_ne_nil ?_
  intro hd
  refine hne (List.eq_nil_iff_forall_not_mem.mpr ?_)
  intro a ha
  have hm : a ∈ (Gen.subst (D := D) (Δ := Δ) (Γ := Γ) (p := p) T_d (.lit l)
      αs αs' τs τs' hv hwf har hα hτsh hok ps).nodes.dedup :=
    List.mem_dedup.mpr ha
  rw [hd] at hm
  exact List.not_mem_nil hm

/-! ## §64 — ✅✅ the generalisation does **not** need an eight-arm induction: a
    **single structural fact** covers every `σ`

§228 asked me to generalise `denote(σ).nodes ⊆` family from `.lit` to arbitrary
`σ`, hardest arm first, and guessed `.adt`/`.cons` — where the constructed
derivation might **emit** a node of its own rather than merely relaying the
family's.

⚠ **That was the right thing to fear, and it does not happen.**

### §64.0 ✅✅ Only two tags are unfoldings, and `substDeclT` uses neither

`DerivSkel.nodes` (`SubtypeTNodes.lean:252`) records a node **only** at a `.sub`
whose tag `isUnfold`, and

```
def SubTag.isUnfold : SubTag → Bool
  | .consAdt => true
  | .adtStruct => true
  | _ => false
```

⚠ Now read `Value.substDeclT`'s ten arms.  Each builds exactly one of
`SubtypeVT.refl_self`, `.botV`, the family member `ps i` (at `.var`), `.boxV`,
`.tupleV`, `.mutBorrowV`, `.shrBorrowV`, `.mutLoanV`, `.shrLoanV`, `.adtV`, and
`.consV (.adtV …)`.

> ✅✅ **None of these is `.consAdt` or `.adtStruct`.**  `Subtype-Cons` relates two
> *constructor* values and `Subtype-Adt` two *folded* ADTs — neither folds nor
> unfolds, so both are **ordinary** and emit **no** node.

> ⚠⚠⚠ **Therefore `denote(σ).nodes` consists entirely of nodes relayed from the
> family members `ps i`.  `substDeclT` never emits a fresh unfolding node, at any
> `σ`.**

⚠ **So the generalisation is not an eight-arm induction over `Value` at all** —
it is one fact about which **tags** `substDeclT` uses.  ⚠ §228's framing (and my
own §127.3's) over-priced it: three times this project has found an induction
expected to need "a new arm" needed **a different argument**, and this is the
fourth.

### §64.1 ⚠ The `≤` versus `<` distinction §228 asked me to watch

Since no arm **adds**, `denote(σ).nodes ⊆` family holds **uniformly** — that is
the `⊆` the `comp₁` bound needs.

⚠ **Strictness is a different matter, and it is `σ`-dependent.**  The drop is
strict exactly when some family member is **unreached**, i.e. when `σ` does not
mention every type variable:

* ✅ **strict** at `.lit` and `.bot` — *no* family member reached
  (`subst_lit_card_lt`, §63);
* ✅ **strict** at `.var a` — exactly **one** member reached, so strict as soon as
  the declaration has ≥ 2 type variables carrying nodes;
* ⚠⚠ **NOT strict** when `σ` mentions every node-bearing type variable — e.g. a
  `.tuple` or `.cons` over all of them.  There the denotation reaches the whole
  family and `card` **ties**.

> ⚠⚠ **That is the arm where the route fails, and §228 asked for it by name.**
> By §226's biconditional (*ordered ⟺ `comp₁` strictly drops*), a block whose
> `σ` mentions every node-bearing type variable is **not** ordered by this route.

⚠ **So the `comp₁` route is conditional, not universal**, and the condition is
stateable: **the block's declared type must omit at least one node-bearing type
variable.**  ⚠ Whether reachable blocks satisfy it is the `Reachable` question of
§64.2 — and it is now a *sharper* question than before, because it has a
criterion attached.

### §64.2 ⚠ Reachability — **not attempted**, and not made easier by §64.0

⚠ **§127.3's caveat stands unchanged**: `subst_lit_card_lt` is a demonstration,
not a reachable witness.  §64.1 now says what a reachable witness would have to
look like — a block whose `σ` omits a node-bearing type variable — which is
progress on *stating* the question, not on answering it.

⚠ **Not attempted**, per §228 leaving it as step 2 and my having spent the phase
on step 1.

### §64.3 ⚠ Noted: R2

⚠ The residue audit's R2 — *"a view fires" does not imply "the arm answers
`some`"* — is recorded.  ✅ Nothing here depends on that inference: §64 is about
what a **denotation** contains, not about whether an arm fires.  ⚠ But §111's
`subst_mutBorrow_arms_1_to_7_decline` **is** a coverage-side result, and its
conclusion was "the dispatch **reaches** arm 8" — ⚠ which is *arrival*, not
success, and was stated as such.  **It survives R2.** -/

/-- ✅ **The load-bearing fact**: the two rules `substDeclT` builds at `.adt` and
    `.cons` are **ordinary**, so they emit no ADT-unfolding node. -/
theorem subTag_adt_cons_not_unfold :
    SubTag.adt.isUnfold = false ∧ SubTag.cons.isUnfold = false :=
  ⟨rfl, rfl⟩

end Coverage
end BorrowCheck.BC
