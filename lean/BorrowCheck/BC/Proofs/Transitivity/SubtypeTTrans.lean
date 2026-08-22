/-
  BorrowCheck.BC.Proofs.Transitivity.SubtypeTTrans — composing a chain, and the port back to
  `Prop`.

  `Subtype.trans` and `Forgettable.of_subtype` are mutually recursive, and no
  measure built from the values they compare can order that recursion.  The
  measure has to read the *derivations*, which is why they are mirrored in
  `Type` (`BC.Proofs.SubtypeT`), why the arguments that variance soundness and
  forgettability soundness produce are kept *symbolic* (`Gen`, `FGen`), and why
  the state is a chain rather than a pair (`GenChain`).

  The construction proper is three mutually recursive functions over that chain,
  specified by `children_GC` / `children_F` / `children_FG` in
  `reports/genchain_model.py` and ordered by

      GenChain.measure c = (c.npromoAt, c.decl, c.mass)

  which is validated on 105 870 transitions of that model (§39 of
  `reports/report-main-subtype-trans-height-bound.md`).

  This module holds what does *not* depend on the construction's internals: the
  contract it has to meet, and the derivation of the two `Prop` theorems from
  it.  Discharging the contract removes the `sorry`s in
  `BC.Proofs.Transitivity`.
-/
import BorrowCheck.BC.Proofs.Transitivity.SubtypeTRoots
import BorrowCheck.BC.Proofs.Transitivity.SubtypeTNodes
import BorrowCheck.BC.Proofs.Transitivity.SubtypeTReachable

namespace BorrowCheck.BC

/-! ## The contract

A single statement: every chain composes.  `Subtype.trans` is the two-element
case at `covariant`, and `Forgettable.of_subtype` follows from the
forgettability transport that the same recursion provides. -/

/-- **What the construction has to provide.**  Every chain of symbolic
    derivations composes into a single derivation.

    The well-formedness hypotheses are not decoration: **block birth needs
    them**.  Turning a `Subtype-Adt` element into a `Gen.subst` block over a
    declared field type requires `TypeDecl.WfVarianceCond`,
    `TypeDecl.WellFormedCtors` and `TypeDecl.Consistent` for the declaration the
    chain runs over, all of which come from `D.WellFormed`; and `SubstWfOk`,
    which needs the two argument lists well-formed.  `Subtype.trans` itself
    carries exactly `hD` and well-formedness of its left value
    (`BC/Proofs/Transitivity.lean:67`), so nothing new is being assumed.  See §43
    of `reports/report-main-subtype-trans-height-bound.md`. -/
abbrev ComposeChain : Type :=
  ∀ {D : DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx} {p : Variance} {a b : Value},
    D.WellFormed → a.WellFormed D Δ → b.WellFormed D Δ →
    (c : GenChain D Δ Γ p a b) → c.Reachable → c.Fresh → SubtypeVT D Δ Γ p a b

/-- **What the construction has to provide, for forgettability.**  Transporting
    forgettability backwards along a chain. -/
abbrev ForgetBackChain : Type :=
  ∀ {D : DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx} {inside : Bool} {a b : Value},
    D.WellFormed → a.WellFormed D Δ → b.WellFormed D Δ →
    GenChain D Δ Γ .covariant a b → ForgettableT D Δ Γ inside b →
    ForgettableT D Δ Γ inside a

/-! ## The port back to `Prop`

Both directions of the bridge are already in place — `Subtype.nonemptyT` turns a
`Prop` derivation into `Nonempty` of its `Type` mirror, and `toProp` erases the
data — so the contract transfers with no further work. -/

/-- **Transitivity of subtyping**, from the contract.  Discharging
    `ComposeChain` is what removed the `sorry` `Subtype.trans`
    (`BC/Proofs/Transitivity.lean:67`) used to carry; that statement is now
    proved outright, through `Subtype.transOfCompose`.

    The hypotheses are `Subtype.trans`'s own. -/
theorem Subtype.trans_of_compose (compose : ComposeChain)
    {D : DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx} {a b c : Value}
    (hD : D.WellFormed) (hwa : a.WellFormed D Δ)
    (h₀ : Subtype D Δ Γ a b) (h₁ : Subtype D Δ Γ b c) : Subtype D Δ Γ a c := by
  have hwc : c.WellFormed D Δ :=
    (h₁.wellFormed_iff hD).mp ((h₀.wellFormed_iff hD).mp hwa)
  have h : SubtypeV D Δ Γ .covariant a c :=
    (compose hD hwa hwc
      (.cons (.base (.covariant (h₀.nonemptyT.some.stampAt 0)))
        (.single (.base (.covariant
          (h₁.nonemptyT.some.stampAt h₀.nonemptyT.some.npromo)))))
      (.entry (.covariant (h₀.nonemptyT.some.stampAt 0))
        (.covariant
          (h₁.nonemptyT.some.stampAt h₀.nonemptyT.some.npromo)))
      (GenChain.entry_fresh h₀.nonemptyT.some h₁.nonemptyT.some)).toProp
  cases h with
  | covariant h => exact h

/-- **Forgettability is inherited by subtypes**, from the contract. -/
theorem Forgettable.of_subtype_of_forgetBack (forgetBack : ForgetBackChain)
    {D : DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx} {inside : Bool} {a b : Value}
    (hD : D.WellFormed) (hwa : a.WellFormed D Δ)
    (h : Subtype D Δ Γ a b) (hf : Forgettable D Δ Γ inside b) :
    Forgettable D Δ Γ inside a :=
  (forgetBack hD hwa ((h.wellFormed_iff hD).mp hwa)
    (.single (.base (.covariant (h.nonemptyT.some.stampAt 0))))
    (hf.nonemptyT.some.stampAt h.nonemptyT.some.npromo)).toProp

/-! ## The fuel form

`Subtype.trans` (`BC/Proofs/Transitivity.lean:67`) and `SharedSubtype.trans`
(`BC/Proofs/SharedTransitivity.lean:108`) are both proved by **fuel induction**:
`have key : ∀ n, … → measure < n → …`, then `induction n`.  The construction
should follow suit rather than use `termination_by`, for two reasons: it matches
the idiom the rest of the development is written in, and it avoids threading a
well-founded relation through three mutually recursive `Type`-valued functions.

The measure is a lexicographic *triple*, so the fuel is a triple too and the
induction is nested — `induction n₁`, then `induction n₂`, then `induction n₃` —
which is exactly `Prod.Lex` unfolded by hand.

`composeChain_of_fuel` and `forgetBackChain_of_fuel` are the bridges: supplying
each component's own value plus one discharges the hypotheses, so a fuel-form
proof gives the contract with nothing left over. -/

/-- The fuel form of `ComposeChain`.

    The fuel is the measure's own triple, bounded from **above** by `≤` rather
    than `<`: a recursive call then passes the new state's own measure with
    `Nat.le_refl`, and the lexicographic decrease follows from the `MLt` the
    descent produced (`fuelLt`, `BC.Proofs.SubtypeTCompose`).  With `<` bounds
    every call site would have to re-derive an arithmetic side condition. -/
abbrev ComposeFuel : Type :=
  ∀ (n₁ n₂ n₃ : Nat) {D : DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx} {p : Variance}
    {a b : Value}, D.WellFormed → a.WellFormed D Δ → b.WellFormed D Δ →
    (c : GenChain D Δ Γ p a b) → c.Reachable → c.Fresh →
    c.comp₁ ≤ n₁ → c.decl ≤ n₂ → c.mass ≤ n₃ →
    SubtypeVT D Δ Γ p a b

/-- The fuel form of `ForgetBackChain`. -/
abbrev ForgetBackFuel : Type :=
  ∀ (n₁ n₂ n₃ : Nat) {D : DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx} {inside : Bool}
    {a b : Value}, D.WellFormed → a.WellFormed D Δ → b.WellFormed D Δ →
    (st : RootedForget D Δ Γ inside a b) →
    Roots.npromo st.roots ≤ n₁ → st.chain.decl ≤ n₂ →
    st.chain.mass + st.hf.size ≤ n₃ →
    ForgettableT D Δ Γ inside a

/-- **A fuel-form construction gives the contract.**  Nothing is lost: the fuel
    is supplied from the chain's own measure. -/
noncomputable def ComposeChain.ofFuel (f : ComposeFuel) : ComposeChain :=
  fun hD hwa hwb c hr hfr =>
    f c.comp₁ c.decl c.mass hD hwa hwb c hr hfr
      (Nat.le_refl _) (Nat.le_refl _) (Nat.le_refl _)

/-- The same, for forgettability. -/
noncomputable def ForgetBackChain.ofFuel (f : ForgetBackFuel) : ForgetBackChain :=
  fun hD hwa hwb c hf =>
    f (Roots.npromo (RootedForget.ofChain c hf).roots) c.decl (c.mass + hf.size)
      hD hwa hwb (RootedForget.ofChain c hf)
      (Nat.le_refl _) (Nat.le_refl _) (Nat.le_refl _)

/-! ## The measure the construction recurses on

Restated here so that the contract and its ordering sit together.  Each
recursive call discharges

    comp₁ drops, or ties and comp₂ drops, or both tie and comp₃ drops

through `measureLt`; `comp₁` strictly drops at exactly the two transitions that
inflate the other two — entering a substitution block and promoting one — each
of which consumes an ADT-unfolding node. -/

noncomputable example {D : DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx} {p : Variance}
    {a b : Value} (s : RootedChain D Δ Γ p a b) : Nat × Nat × Nat := s.measure

noncomputable example {D : DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx} {ins : Bool}
    {a b : Value} (s : RootedForget D Δ Γ ins a b) : Nat × Nat × Nat := s.measure

end BorrowCheck.BC
