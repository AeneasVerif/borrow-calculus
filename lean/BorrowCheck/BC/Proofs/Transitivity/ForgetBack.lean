/-
  BorrowCheck.BC.Proofs.Transitivity.ForgetBack — transporting forgettability
  backwards along a chain.

  Four subtyping rules carry a **forgettability** premise rather than a subtyping
  one — `Subtype-Bot`, `Subtype-MutableLoan-Right`, and the two `…-Dead-Right`
  rules — so composing a chain that ends in one of them needs a `ForgettableT`
  at the chain's *left* end, given one at its right end.  That transport is
  `forgetBack`, specified by `children_F` in `reports/genchain_model.py` and
  ordered by the `F` case of `measure_pol`,

      ForgetState.measure c hf = (ForgetState.comp₁ c hf, c.decl, c.mass + hf.size)

  whose first component is the **card of the node set** the state can still
  reach — the chain's nodes together with the carried derivation's — and whose
  third is the chain's mass plus the derivation's size.  Written in fuel form,
  exactly as `composeFuel` is.

  **It is `Option`-valued.**  Only the shapes below are handled; anything else
  answers `none`, and the compose case that asked falls back to its own `none`.
  That keeps every increment total — no `sorry` is introduced by a shape that is
  not yet covered — and each shape added strictly shrinks `composeFuel`'s
  fallback.  Handled here: the three shapes that are forgettable outright
  (`⊥`, a literal, a shared borrow), reflexivity, boxes, tuples, and structural
  mutable/shared loans.  Mutable **borrows** are   not: `Forgettable-MutableBorrow`
  carries a subtyping derivation between the borrow's promise and current, so it
  needs the `F → GC` half of the mutual recursion (§25.4).  Folded ADTs are
  handled **through `Forgettable-Adt` only** (`forgetAdt`, §43.2/§55.9 route 1),
  at covariantly-declared selected type arguments; `Forgettable-Struct` is
  declined, because concluding forgettability of a folded ADT through its
  *fields* needs the field machinery and the third, `FG` function.
-/
import BorrowCheck.BC.Proofs.SubstDecl
import BorrowCheck.BC.Proofs.Transitivity.Step.Normalise
import BorrowCheck.BC.Proofs.Transitivity.Step.Shapes
import BorrowCheck.BC.Proofs.Transitivity.Step.Forget
import BorrowCheck.BC.Proofs.Transitivity.Step.Loans
import BorrowCheck.BC.Proofs.Transitivity.SubtypeTReachable
import BorrowCheck.BC.Proofs.Transitivity.GenNodes

namespace BorrowCheck.BC

/-! ## Ordering the forget-back recursion

The same fuel discipline `composeFuel` uses, on the `F` state's measure.  Since
the stamped-measure migration reached this side, the first component is
`ForgetState.comp₁` — the *card* of the ADT-unfolding node set the state can
still reach — and the third is the chain's mass plus the derivation's size; the
second is the chain's alone (a `ForgettableT` carries no declared type).

The migration is what §110.2 of
`reports/report-main-subtype-trans-height-bound.md` identified as `forgetAdt`'s
ceiling: the old first component was `npromoAt + hf.npromo`, a **sum**, and
`BC.Proofs.SubtypeTWitness.comp₁_rises` proves in Lean that the ADT-argument
descent can raise it.  A *set* does not rise, because every descent reports its
nodes as a `Sublist` (or, at the ADT type arguments, a `Subperm`) of the
parent's. -/

/-- **The decrease a forget-back recursive call has to exhibit.**  The mirror of
    `fuelLt` (`BC.Proofs.SubtypeTCompose`), stated here because this module
    precedes it. -/
theorem forgetFuelLt {d₁ d₂ d₃ c₁ c₂ c₃ n₁ n₂ n₃ : Nat}
    (h : MLt (d₁, d₂, d₃) (c₁, c₂, c₃))
    (h₁ : c₁ ≤ n₁) (h₂ : c₂ ≤ n₂) (h₃ : c₃ ≤ n₃) :
    Prod.Lex (· < ·) (Prod.Lex (· < ·) (· < ·)) (d₁, d₂, d₃) (n₁, n₂, n₃) := by
  refine measureLt ?_
  simp only [MLt] at h
  omega

/-- **The decrease a structural forget descent exhibits.**  The chain half is the
    ordinary `Descends`-then-renormalise composition (`Descends.trans_MLe`); the
    forgettability half contributes a `≤` to the first component and a strict
    `<` to the third.  One `omega`: if the first components tie then the chain's
    own `comp₂`/`comp₃` drop carries the step, and if `comp₂` ties too then the
    derivation's strict size drop does. -/
theorem MLt.forget_step {m m' m'' : Nat × Nat × Nat} {fn fs gn gs : Nat}
    (hd : Descends m m') (hn : MLe m' m'') (hfn : fn ≤ gn) (hfs : fs < gs) :
    MLt (m.1 + fn, m.2.1, m.2.2 + fs) (m''.1 + gn, m''.2.1, m''.2.2 + gs) := by
  simp only [Descends] at hd
  simp only [MLe] at hn
  simp only [MLt]
  omega

/-- **The decrease a structural forget descent exhibits, on the migrated
    measure.**  The `F` analogue of `MLt.of_card_le_of_descends_normalised`: the
    first component is now a *card*, bounded by `hk` and read off the state's
    whole node set rather than assembled from the two halves' charges, so this
    lemma discards the first components of `hd` and `hn` entirely.  The
    `comp₂`/`comp₃` strictness is unchanged — the chain descends and then
    renormalises, and the carried derivation strictly shrinks. -/
theorem MLt.forget_step_card {m m' m'' : Nat × Nat × Nat} {k k' fs gs : Nat}
    (hk : k ≤ k') (hd : Descends m m') (hn : MLe m' m'') (hfs : fs < gs) :
    MLt (k, m.2.1, m.2.2 + fs) (k', m''.2.1, m''.2.2 + gs) := by
  simp only [Descends] at hd
  simp only [MLe] at hn
  simp only [MLt]
  omega

/-! ## Compatibility along a chain

`Subtype-Bot` asks for `Compat D τ_b a` where the derivation that produced the
`⊥` only supplies it at the chain's *mid*.  Compatibility is an equivalence and
subtyping between well-formed values is one (`Subtype.wellFormed_compat`), so it
composes along the chain with no recursion into `compose`. -/

/-- **A chain is a compatibility.**  Needs the left value's well-formedness, and
    pushes it along the chain through `Subtype.wellFormed_compat`'s `iff`. -/
theorem GenChain.compat {D : DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx}
    (hD : D.WellFormed) : {a b : Value} → (c : GenChain D Δ Γ .covariant a b) →
    a.WellFormed D Δ → Compat D a b
  | _, _, .single g, hwa =>
      (Subtype.wellFormed_compat hD g.denote.out_cov.toProp).2 hwa
  | _, _, .cons g t, hwa =>
      Compat.trans ((Subtype.wellFormed_compat hD g.denote.out_cov.toProp).2 hwa)
        (GenChain.compat hD t
          ((Subtype.wellFormed_compat hD g.denote.out_cov.toProp).1.mp hwa))

/-! ## The recursive call, as a parameter

Exactly `ComposeRec`'s discipline: each case is its own declaration taking the
recursion as an argument, so it elaborates independently and contributes one
`decreasing_by` goal. -/

/-- **The forget-back recursive call, as a parameter.** -/
abbrev ForgetRec (D : DeclCtx) (Δ : TyVarCtx) (m : Nat × Nat × Nat) : Type :=
  ∀ {Γ' : LftCtx} {ins' : Bool} {a' b' : Value}
    (c' : GenChain D Δ Γ' .covariant a' b') (hf' : ForgettableT D Δ Γ' ins' b'),
    MLt (ForgetState.comp₁ c' hf', c'.decl, c'.mass + hf'.size) m →
    Option (ForgettableT D Δ Γ' ins' a')

/-- **The shapes that are forgettable outright**, whatever the chain says: `⊥`
    (`Forgettable-Bot`), a literal (`Forgettable-Literal`) and a shared borrow
    (`Forgettable-SharedBorrow`) have no premise at all.  These are the base
    cases of the transport — every other shape has to descend. -/
def forgetShape? {D : DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx} {ins : Bool} :
    (a : Value) → Option (ForgettableT D Δ Γ ins a)
  | .bot _ => some (.bot rfl)
  | .lit _ => some (.lit rfl)
  | .shrBorrow _ _ => some (.shrBorrow rfl)
  | _ => none

/-- **The box case.**  The whole chain descends into the box contents
    (`GenChain.asBox?`) and the carried derivation descends with it
    (`ForgettableT.descBox`); `Forgettable-Box` puts the answer back.

    Both halves of the state report a `Sublist` on their nodes, so the migrated
    first component does not rise; the strict drop is the derivation's size, in
    the third. -/
noncomputable def forgetBox {D : DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx}
    {ins : Bool} {a b : Value} (c : GenChain D Δ Γ .covariant a b)
    (nc : GenChain D Δ Γ .covariant a b) (hnr : nc.NoRefl)
    (hf : ForgettableT D Δ Γ ins b) (hle : MLe nc.measure c.measure)
    (hnd : nc.nodes.Sublist c.nodes)
    (rec : ForgetRec D Δ (ForgetState.comp₁ c hf, c.decl, c.mass + hf.size)) :
    Option (ForgettableT D Δ Γ ins a) :=
  match hbox : GenChain.asBox? nc hnr with
  | none => none
  | some v => by
      have hnv := GenChain.asBox?_nodes_subset nc hnr v (Option.mem_def.mpr hbox)
      obtain ⟨τ, τ', ⟨ha⟩, ⟨hb⟩, c', hdesc, _⟩ := v
      subst hb
      exact match rec c' hf.descBox.1
          (MLt.forget_step_card
            (ForgetState.comp₁_le (hnv.trans hnd).subperm
              hf.descBox.2.2.2.subperm)
            hdesc hle hf.descBox.2.2.1) with
        | none => none
        | some r => some (.box ha r)

/-- **The tuple case**, one recursive call per component.  The answer exists only
    if *every* component's transport succeeds, so the components are collected
    through a classical `dite` on `Option.isSome` rather than a `mapM`. -/
noncomputable def forgetTuple {D : DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx}
    {ins : Bool} {a b : Value} (c : GenChain D Δ Γ .covariant a b)
    (nc : GenChain D Δ Γ .covariant a b) (hnr : nc.NoRefl)
    (hf : ForgettableT D Δ Γ ins b) (hle : MLe nc.measure c.measure)
    (hnd : nc.nodes.Sublist c.nodes)
    (rec : ForgetRec D Δ (ForgetState.comp₁ c hf, c.decl, c.mass + hf.size)) :
    Option (ForgettableT D Δ Γ ins a) :=
  match htup : GenChain.asTuple? nc hnr with
  | none => none
  | some v => by
      have hnv := GenChain.asTuple?_nodes_subset nc hnr v (Option.mem_def.mpr htup)
      obtain ⟨σs, σs', ⟨ha⟩, ⟨hb⟩, hlen, cs, hcs⟩ := v
      subst hb
      exact @dite _
        (∀ i (hi : i < σs.length),
          (rec (cs i hi (by omega)) (hf.descTuple.1 i (by omega))
            (MLt.forget_step_card
              (ForgetState.comp₁_le ((hnv i hi (hlen ▸ hi)).trans hnd).subperm
                (hf.descTuple.2 i (by omega)).2.2.subperm)
              (hcs i hi (by omega)).1 hle
              (hf.descTuple.2 i (by omega)).2.1)).isSome = true)
        (Classical.propDecidable _)
        (fun hall => some (.tuple ha (fun i hi => Option.get _ (hall i hi))))
        (fun _ => none)

/-- **The structural mutable-loan case.**  `Forgettable-MutableLoan` needs the
    loan's own lifetime dead (or the `inside` flag set); the derivation supplies
    that at the chain's *right* loan and `Subtype-MutableLoan`'s `LftLe` moves it
    to the left one by `Lft-Le-Dead`. -/
noncomputable def forgetMutLoan {D : DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx}
    {ins : Bool} {a b : Value} (c : GenChain D Δ Γ .covariant a b)
    (nc : GenChain D Δ Γ .covariant a b)
    (hf : ForgettableT D Δ Γ ins b) (hle : MLe nc.measure c.measure)
    (hnd : nc.nodes.Sublist c.nodes)
    (rec : ForgetRec D Δ (ForgetState.comp₁ c hf, c.decl, c.mass + hf.size)) :
    Option (ForgettableT D Δ Γ ins a) :=
  match GenChain.asMutLoan? nc with
  | none => none
  | some v => by
      obtain ⟨α, τ, β, τ', ⟨ha⟩, ⟨hb⟩, ⟨hlc⟩, c', hdesc, hnv⟩ := v
      subst hb
      have hle' : LftLe Γ α β := hlc
      exact match rec c' hf.descMutLoan.1.1
          (MLt.forget_step_card
            (ForgetState.comp₁_le (hnv.trans hnd).subperm
              hf.descMutLoan.1.2.2.2.subperm)
            hdesc hle hf.descMutLoan.1.2.2.1) with
        | none => none
        | some r =>
            some (.mutLoan ha r
              (hf.descMutLoan.2.down.imp_right fun hd =>
                LftDead.leDead hd hle'))

/-- **The structural shared-loan case.**  The exact mirror of `forgetMutLoan`
    over `Subtype-SharedLoan` / `Forgettable-SharedLoan`. -/
noncomputable def forgetShrLoan {D : DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx}
    {ins : Bool} {a b : Value} (c : GenChain D Δ Γ .covariant a b)
    (nc : GenChain D Δ Γ .covariant a b)
    (hf : ForgettableT D Δ Γ ins b) (hle : MLe nc.measure c.measure)
    (hnd : nc.nodes.Sublist c.nodes)
    (rec : ForgetRec D Δ (ForgetState.comp₁ c hf, c.decl, c.mass + hf.size)) :
    Option (ForgettableT D Δ Γ ins a) :=
  match GenChain.asShrLoan? nc with
  | none => none
  | some v => by
      obtain ⟨α, τ, β, τ', ⟨ha⟩, ⟨hb⟩, ⟨hlc⟩, c', hdesc, hnv⟩ := v
      subst hb
      have hle' : LftLe Γ α β := hlc
      exact match rec c' hf.descShrLoan.1.1
          (MLt.forget_step_card
            (ForgetState.comp₁_le (hnv.trans hnd).subperm
              hf.descShrLoan.1.2.2.2.subperm)
            hdesc hle hf.descShrLoan.1.2.2.1) with
        | none => none
        | some r =>
            some (.shrLoan ha r
              (hf.descShrLoan.2.down.imp_right fun hd =>
                LftDead.leDead hd hle'))

/-- **The mutable-loan-introduction case (`Subtype-MutableLoan-Same`).**  The
    chain's last element puts a loan on the right that the left end does not
    have, so the content chain already runs from the chain's own left end: the
    carried derivation drops its loan layer (`ForgettableT.descMutLoan`) and the
    recursive answer *is* the answer.  Unlike the dead-left peels, no `LftDead`
    side condition arises — the loan being removed is on the **right**. -/
noncomputable def forgetMutLoanSame {D : DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx}
    {ins : Bool} {a b : Value} (c : GenChain D Δ Γ .covariant a b)
    (nc : GenChain D Δ Γ .covariant a b)
    (hf : ForgettableT D Δ Γ ins b) (hle : MLe nc.measure c.measure)
    (hnd : nc.nodes.Sublist c.nodes)
    (rec : ForgetRec D Δ (ForgetState.comp₁ c hf, c.decl, c.mass + hf.size)) :
    Option (ForgettableT D Δ Γ ins a) :=
  match GenChain.asMutLoanSame? nc with
  | none => none
  | some v => by
      obtain ⟨α, τ', build, ⟨hb⟩, c', hdesc, hnv⟩ := v
      subst hb
      exact rec c' hf.descMutLoan.1.1
        (MLt.forget_step_card
          (ForgetState.comp₁_le (hnv.trans hnd).subperm
            hf.descMutLoan.1.2.2.2.subperm)
          hdesc hle hf.descMutLoan.1.2.2.1)

/-- **The shared-loan-introduction case (`Subtype-SharedLoan-Right`).**  The
    exact mirror of `forgetMutLoanSame`. -/
noncomputable def forgetShrLoanRight {D : DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx}
    {ins : Bool} {a b : Value} (c : GenChain D Δ Γ .covariant a b)
    (nc : GenChain D Δ Γ .covariant a b)
    (hf : ForgettableT D Δ Γ ins b) (hle : MLe nc.measure c.measure)
    (hnd : nc.nodes.Sublist c.nodes)
    (rec : ForgetRec D Δ (ForgetState.comp₁ c hf, c.decl, c.mass + hf.size)) :
    Option (ForgettableT D Δ Γ ins a) :=
  match GenChain.asShrLoanRight? nc with
  | none => none
  | some v => by
      obtain ⟨α, τ', build, ⟨hb⟩, c', hdesc, hnv⟩ := v
      subst hb
      exact rec c' hf.descShrLoan.1.1
        (MLt.forget_step_card
          (ForgetState.comp₁_le (hnv.trans hnd).subperm
            hf.descShrLoan.1.2.2.2.subperm)
          hdesc hle hf.descShrLoan.1.2.2.1)

/-- Reading a type-argument chain at `covariant` when the declaration's own
    variance *is* `covariant`.  The hypothesis is stated in the composed form
    `AdtArgsChain.args` produces, so the reported components are literally the
    ones the view's `hdesc` speaks about; after the `subst` the two chains are
    the same term, so every component — including **`npromoAt`**, which
    `Gen.castVariance` deliberately omits — is `rfl`. -/
def GenChain.castCovArg {D : DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx}
    {v : Variance} {a b : Value} (h : v = .covariant)
    (c : GenChain D Δ Γ (Variance.compose .covariant v) a b) :
    { c' : GenChain D Δ Γ .covariant a b //
      c'.npromoAt = c.npromoAt ∧ c'.decl = c.decl ∧ c'.mass = c.mass } := by
  subst h; exact ⟨c, rfl, rfl, rfl⟩

/-- The cast keeps the chain's node list, so a node bound transports across it.
    This is what lets the migrated `F` measure read `forgetAdt`'s argument
    descent: `AdtArgsChain.hnodes` is stated about the chain at the *declared*
    variance, and the recursion takes the covariant one. -/
theorem GenChain.castCovArg_nodes_subperm {D : DeclCtx} {Δ : TyVarCtx}
    {Γ : LftCtx} {v : Variance} {a b : Value} {l : List DerivSkel}
    (h : v = .covariant)
    (c : GenChain D Δ Γ (Variance.compose .covariant v) a b)
    (hs : c.nodes.Subperm l) : (GenChain.castCovArg h c).1.nodes.Subperm l := by
  subst h; exact hs

/-- **The folded-ADT case, through `Forgettable-Adt`** (§43.2/§43.3, §55.9
    route 1).

    Both ends are folded ADTs of the same declaration, so `GenChain.asAdtArg?` —
    `composeAdt`'s own view — hands back one chain per type argument together
    with the composed lifetime comparisons, and `ForgettableT.adtView` inverts
    the right end.  Of its two constructors only `adt` is served: `Forgettable-
    Struct` concludes forgettability of a folded ADT through the *fields*, which
    is the field machinery and the §78 wall, so it is declined and the chain
    falls through.

    The two premises that do not come from the recursion are already in the tree:
    the lifetime one transports by `AdtLftForgettable.ofComp` against `ac.hα`,
    and the clause, the `inside` implication and the two arities are carried
    verbatim (only the arities are re-indexed, by `ac.hlenα`/`ac.hlenτ`).

    ⚠ **One guard**, `Classical.propDecidable`, at selected indices only: the
    **declared variance must be `covariant`**.  `asAdtArg?` hands the argument
    chain back at the *declared* variance and `ForgetRec` takes a covariant one;
    at an **invariant** selected index the only converter is `GenChain.covHalf`,
    which routes through `Gen.denote` and is therefore not measure preserving
    (§55.9).  `TypeDecl.WfForgettable`'s second conjunct already excludes
    `contravariant`, so what this guard really excludes is the invariant index —
    §55.9's route 1 exactly.

    §110.2's **second** guard is gone.  It asked the argument chain not to raise
    `npromoAt`, because the `F` measure's first component *was* `npromoAt` and
    `BC.Proofs.SubtypeTWitness.comp₁_rises` proves in Lean that the descent into
    a *substitution block* raises it.  With the first component migrated to
    `ForgetState.comp₁` — a node **set** — the descent pays nothing:
    `AdtArgsChain.hnodes` reports the argument chain's nodes as a `Subperm` of
    the parent's, whatever the elements are.  This is the payoff of the
    migration, and it removes the last restriction that made `forgetAdt` decline
    a chain holding a block. -/
noncomputable def forgetAdt {D : DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx}
    {ins : Bool} {a b : Value} (c : GenChain D Δ Γ .covariant a b)
    (nc : GenChain D Δ Γ .covariant a b)
    (hf : ForgettableT D Δ Γ ins b) (hle : MLe nc.measure c.measure)
    (hnd : nc.nodes.Sublist c.nodes)
    (rec : ForgetRec D Δ (ForgetState.comp₁ c hf, c.decl, c.mass + hf.size)) :
    Option (ForgettableT D Δ Γ ins a) :=
  match GenChain.asAdtArg? nc with
  | none => none
  | some ar => by
      obtain ⟨T, αs, τs, αs', τs', hA, hB, ac⟩ := ar
      have ha := hA.down
      have hb := hB.down
      subst ha; subst hb
      exact match hf.adtView with
        | .struct _ _ _ _ _ _ _ _ _ => none
        | .adt C hlenα hlenτ hC hins hlft qs hn hsz hqnd =>
            @dite _
              (∀ j (hj : j < τs.length) (hj' : j < τs'.length) (ij : Bool),
                C.vars[j]? = some (some ij) →
                (D.lookup T).tyVarVariance j = .covariant)
              (Classical.propDecidable _)
              (fun hG =>
                @dite _
                  (∀ j (hj : j < τs.length) (hj' : j < τs'.length) (ij : Bool)
                    (hij : C.vars[j]? = some (some ij)),
                    (rec (GenChain.castCovArg (hG j hj hj' ij hij)
                        (ac.args j hj hj')).1
                      (qs j hj' ij hij)
                      (MLt.forget_step_card
                        (m := (nc.npromoAt,
                          (GenChain.castCovArg (hG j hj hj' ij hij)
                            (ac.args j hj hj')).1.decl,
                          (GenChain.castCovArg (hG j hj hj' ij hij)
                            (ac.args j hj hj')).1.mass))
                        (m' := nc.measure) (m'' := c.measure)
                        (ForgetState.comp₁_le
                          ((GenChain.castCovArg_nodes_subperm
                            (hG j hj hj' ij hij) (ac.args j hj hj')
                            (ac.hnodes j hj hj')).trans hnd.subperm)
                          (hqnd j hj' ij hij).subperm)
                        (by
                          have hcast := (GenChain.castCovArg
                            (hG j hj hj' ij hij) (ac.args j hj hj')).2
                          have hd := ac.hdesc j hj hj'
                          simp only [Descends, GenChain.measure] at hd ⊢
                          omega)
                        hle (hsz j hj' ij hij))).isSome = true)
                  (Classical.propDecidable _)
                  (fun hall =>
                    some (ForgettableT.adt (v := Value.adt T αs τs) rfl
                      (hlenα.trans ac.hlenα.symm)
                      (hlenτ.trans ac.hlenτ.symm) hC hins
                      (AdtLftForgettable.ofComp ac.hlenα
                        (fun i hi => ac.hα i hi (ac.hlenα ▸ hi)) hlft)
                      (fun j hj ij hij =>
                        Option.get _ (hall j hj (ac.hlenτ ▸ hj) ij hij))))
                  (fun _ => none))
              (fun _ => none)

/-- **The dispatch**, shared by the two branches of normalisation: try each
    structural descent in turn. -/
noncomputable def forgetDispatch {D : DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx}
    {ins : Bool} {a b : Value} (c : GenChain D Δ Γ .covariant a b)
    (nc : GenChain D Δ Γ .covariant a b) (hnr : nc.NoRefl)
    (hf : ForgettableT D Δ Γ ins b) (hle : MLe nc.measure c.measure)
    (hnd : nc.nodes.Sublist c.nodes)
    (rec : ForgetRec D Δ (ForgetState.comp₁ c hf, c.decl, c.mass + hf.size)) :
    Option (ForgettableT D Δ Γ ins a) :=
  match forgetBox c nc hnr hf hle hnd rec with
  | some r => some r
  | none =>
  match forgetTuple c nc hnr hf hle hnd rec with
  | some r => some r
  | none =>
  match forgetMutLoan c nc hf hle hnd rec with
  | some r => some r
  | none =>
  match forgetShrLoan c nc hf hle hnd rec with
  | some r => some r
  | none =>
  match forgetMutLoanSame c nc hf hle hnd rec with
  | some r => some r
  | none =>
  match forgetShrLoanRight c nc hf hle hnd rec with
  | some r => some r
  | none => forgetAdt c nc hf hle hnd rec

set_option linter.unusedVariables false in
/-- **Transporting forgettability backwards along a chain**, in fuel form.

    Normalise, then dispatch.  Unlike `composeFuel`, the single-element branch of
    `GenChain.normaliseFull` is *not* a base case — a one-element chain still has
    to be descended — so both branches run the same dispatch; that is why
    `normaliseFull`'s `.inl` reports an `MLe` **and a node `Sublist`** on the
    singleton chain rather than a bare `npromoAt` bound.  A reflexivity element
    *is* a base case: the two ends coincide and the derivation transports by
    `▸`.

    The fuel is the state's migrated measure: `ForgetState.comp₁`, the card of
    the node set the chain and the carried derivation hold between them, then the
    chain's declared types, then the chain's mass plus the derivation's size. -/
noncomputable def forgetBackFuel (n₁ n₂ n₃ : Nat) {D : DeclCtx} {Δ : TyVarCtx}
    {Γ : LftCtx} {ins : Bool} {a b : Value}
    (c : GenChain D Δ Γ .covariant a b) (hf : ForgettableT D Δ Γ ins b)
    (h₁ : ForgetState.comp₁ c hf ≤ n₁) (h₂ : c.decl ≤ n₂)
    (h₃ : c.mass + hf.size ≤ n₃) :
    Option (ForgettableT D Δ Γ ins a) :=
  match forgetShape? (D := D) (Δ := Δ) (Γ := Γ) (ins := ins) a with
  | some r => some r
  | none =>
      match GenChain.normaliseFull (c.decl + 1) c (Nat.lt_succ_self _) with
      | .inl g =>
          match hg : g.1.isRefl? with
          | some hab => some (hab.down ▸ hf)
          | none =>
              forgetDispatch c (GenChain.single g.1) hg hf g.2.1 g.2.2
                (fun c' hf' hlt =>
                  forgetBackFuel (ForgetState.comp₁ c' hf') c'.decl
                    (c'.mass + hf'.size) c' hf'
                    (Nat.le_refl _) (Nat.le_refl _) (Nat.le_refl _))
      | .inr w =>
          forgetDispatch c w.1 w.2.2.2.1 hf w.2.1 w.2.2.2.2.2
            (fun c' hf' hlt =>
              forgetBackFuel (ForgetState.comp₁ c' hf') c'.decl
                (c'.mass + hf'.size) c' hf'
                (Nat.le_refl _) (Nat.le_refl _) (Nat.le_refl _))
termination_by (n₁, n₂, n₃)
decreasing_by
  · exact forgetFuelLt hlt h₁ h₂ h₃
  · exact forgetFuelLt hlt h₁ h₂ h₃

/-- **Transporting forgettability backwards along a chain.**  The fuel is the
    state's own measure, so nothing is lost. -/
noncomputable def forgetBack {D : DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx}
    {ins : Bool} {a b : Value} (c : GenChain D Δ Γ .covariant a b)
    (hf : ForgettableT D Δ Γ ins b) : Option (ForgettableT D Δ Γ ins a) :=
  forgetBackFuel (ForgetState.comp₁ c hf) c.decl (c.mass + hf.size) c hf
    (Nat.le_refl _) (Nat.le_refl _) (Nat.le_refl _)

/-! ## The forget-back-gated rules, as one view

Three rules have a **bare forgettability premise** about their own left value,
plus compatibility side conditions and no subtyping premise at all:

* `Subtype-Bot` — `ForgettableT false v₀`, `Compat D τ_b v₀`;
* `Subtype-MutableBorrow-Dead-Right` — `ForgettableT false v₀`, `Compat D τ_p τ_c`,
  `Compat D v₀ (mutBorrow α τ_p τ_c)`;
* `Subtype-SharedBorrow-Dead-Right` — `ForgettableT false v₀`,
  `Compat D v₀ (shrBorrow α τ)`.

They are therefore *the same case*: read the last element, transport its
`ForgettableT` back to the chain's left end, and re-apply the rule there.  The
re-application is a **builder closure** (§40.1) taking the forgettability at the
new left end and a compatibility between the two left ends — which is all the
three rules' side conditions need, `Compat` being an equivalence.

(`Subtype-MutableLoan-Right`, the fourth gated rule, is **not** of this shape: it
also carries a subtyping premise at the *killed* context, so it needs the `GC`
recursion as well and is still in the fallback.) -/

/-- **A single derivation, viewed as a forget-back-gated rule.**  `none` on every
    other rule, and at every variance but `covariant` — at the others the same
    right end reads as a *left* end of the reversed derivation, a disjoint
    analysis.

    The builder takes forgettability at a new left value `x` together with
    `Compat D x a`, and rebuilds the rule with `x` as its left end. -/
def SubtypeVT.asForgetGate? {D : DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx}
    {p : Variance} {a b : Value} (h : SubtypeVT D Δ Γ p a b) :
    Option ((({x : Value} → ForgettableT D Δ Γ false x → Compat D x a →
        SubtypeVT D Δ Γ p x b)) ×' ForgettableT D Δ Γ false a) := by
  cases h with
  | covariant h₀ =>
      cases h₀ with
      | bot hv hv' hfb hc =>
          subst hv
          exact some ⟨fun {_} hfx hcx =>
            .covariant (.bot rfl hv' hfx (Compat.trans hc (Compat.symm hcx))),
            hfb⟩
      | mutBorrowDeadRight hv' hdead hfb hpc hc =>
          exact some ⟨fun {_} hfx hcx =>
            .covariant (.mutBorrowDeadRight hv' hdead hfx hpc
              (Compat.trans hcx hc)),
            hfb⟩
      | shrBorrowDeadRight hv' hdead hfb hc =>
          exact some ⟨fun {_} hfx hcx =>
            .covariant (.shrBorrowDeadRight hv' hdead hfx (Compat.trans hcx hc)),
            hfb⟩
      | _ => exact none
  | contravariant _ => exact none
  | invariant _ _ => exact none

/-- **The last element of a chain, viewed as a forget-back-gated rule.**  Only a
    `base` element can be one: the block elements compare *declared* types, which
    all three rules' right ends refute.

    ⚠ Kept **variance-polymorphic**: `cases` on a `Gen` at a fixed variance fails
    on the `flip` constructor (dependent elimination cannot solve
    `Variance.covariant = p.reverse`).  The covariant restriction lives one level
    down, in `SubtypeVT.asForgetGate?`. -/
noncomputable def Gen.asForgetGate? {D : DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx}
    {p : Variance} {a b : Value} (g : Gen D Δ Γ p a b) :
    Option ((({x : Value} → ForgettableT D Δ Γ false x → Compat D x a →
        SubtypeVT D Δ Γ p x b)) ×' ForgettableT D Δ Γ false a) := by
  cases g with
  | base h => exact h.asForgetGate?
  | subst _ _ _ _ _ _ _ _ _ _ _ _ _ => exact none
  | declSub _ _ _ _ _ _ _ _ _ _ _ _ _ => exact none
  | flip _ => exact none
  | both _ _ => exact none

/-- **The whole chain ends in a forget-back-gated rule.**  Walks to the last
    element, then transports back **one element at a time** — which is what
    avoids needing an empty chain when the gated element is the only one.  Each
    step moves the forgettability by `forgetBack` and re-aims the builder's
    compatibility argument through `GenChain.compat` on that one element. -/
noncomputable def GenChain.forgetGateBack? {D : DeclCtx} {Δ : TyVarCtx}
    {Γ : LftCtx} (hD : D.WellFormed) :
    {a b : Value} → (c : GenChain D Δ Γ .covariant a b) → a.WellFormed D Δ →
    Option ((({x : Value} → ForgettableT D Δ Γ false x → Compat D x a →
        SubtypeVT D Δ Γ .covariant x b)) ×' ForgettableT D Δ Γ false a)
  | _, _, .single g, _ => g.asForgetGate?
  | _, _, .cons g t, hwa =>
      match GenChain.forgetGateBack? hD t
          ((Subtype.wellFormed_compat hD g.denote.out_cov.toProp).1.mp hwa) with
      | none => none
      | some v =>
          match forgetBack (GenChain.single g) v.2 with
          | none => none
          | some hfa =>
              some ⟨fun {_} hfx hcx =>
                v.1 hfx (Compat.trans hcx
                  (GenChain.compat hD (GenChain.single g) hwa)),
                hfa⟩

/-! ## The fourth gated rule's forgettability half

`Subtype-MutableLoan-Right` is **not** of the `asForgetGate?` shape (§42.1): it
carries a subtyping premise at `Γ.kill α` as well, and that premise's `GC` child
is built by `GenChain.asMutLoanRight?` (`MutLoanRight.lean`), which has to
precede `GenChain.Reachable` and therefore cannot call `forgetBack`.  So the
rule's *other* premise — the `ForgettableT` at the last element's left end — is
transported here, by a second walk over the same chain.

There is no builder to re-aim: `GenChain.asMutLoanRight?` already carries one,
and the two halves meet only in `composeMutLoanRight`. -/

/-- **Transporting `Subtype-MutableLoan-Right`'s forgettability premise back to
    the chain's left end.**  `none` when the last element is not the rule, or
    when `forgetBack` cannot cross some front element. -/
noncomputable def GenChain.mutLoanRightForget? {D : DeclCtx} {Δ : TyVarCtx}
    {Γ : LftCtx} : {a b : Value} → (c : GenChain D Δ Γ .covariant a b) →
    Option (ForgettableT D Δ Γ true a)
  | _, _, .single g =>
      match g.asMutLoanRightLast? with
      | none => none
      | some w => some w.2.2.2.2.1
  | _, _, .cons g t =>
      match GenChain.mutLoanRightForget? t with
      | none => none
      | some hfm => forgetBack (GenChain.single g) hfm

/-! ## The gated rules at `contravariant` — the FIRST element, and a reversed chain

At `contravariant` a chain `a → b` denotes `SubtypeT D Δ Γ b a`, whose **right**
end is `a` — the chain's *left* endpoint.  So the rule that concludes the
composite is the one the chain's **first** element applies, not its last, and the
three bare-forgettability rules have to be read there instead.  §42.5 item 3
called this "a different (and disjoint) analysis"; it is, but it is the *mirror*
analysis, and once the chain is read backwards nothing else changes:

* the element view `SubtypeVT.asForgetGateFirst?` is `asForgetGate?` with the two
  endpoints swapped and `.covariant` replaced by `.contravariant` — same three
  rules, same builder closure, same `Compat` algebra;
* the transport runs from the *first* element's right end `m` to the chain's
  right end `b`, i.e. **along the tail read backwards** — `t.reverse` is a
  `covariant` chain `b → m`, exactly what `forgetBack` and `GenChain.compat`
  take.  So the covariant `F` machinery is reused verbatim, with no
  contravariant copy of `forgetBackFuel`.

⚠ Because the gate sits at the chain's *head*, `GenChain.forgetGateFront?` is
**not recursive**: it matches the head and makes one `forgetBack` call on the
whole tail.  `GenChain.forgetGateBack?` recurses only because it has to *find*
the last element. -/

/-- **A single derivation, viewed as a forget-back-gated rule at
    `contravariant`.**  The mirror of `SubtypeVT.asForgetGate?`: the rule's
    forgettable value is the element's **right** end, and the builder replaces it
    by a new value `x`, keeping the element's left end `a` fixed. -/
def SubtypeVT.asForgetGateFirst? {D : DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx}
    {p : Variance} {a b : Value} (h : SubtypeVT D Δ Γ p a b) :
    Option ((({x : Value} → ForgettableT D Δ Γ false x → Compat D x b →
        SubtypeVT D Δ Γ p a x)) ×' ForgettableT D Δ Γ false b) := by
  cases h with
  | covariant _ => exact none
  | contravariant h₀ =>
      cases h₀ with
      | bot hv hv' hfb hc =>
          subst hv
          exact some ⟨fun {_} hfx hcx =>
            .contravariant (.bot rfl hv' hfx (Compat.trans hc (Compat.symm hcx))),
            hfb⟩
      | mutBorrowDeadRight hv' hdead hfb hpc hc =>
          exact some ⟨fun {_} hfx hcx =>
            .contravariant (.mutBorrowDeadRight hv' hdead hfx hpc
              (Compat.trans hcx hc)),
            hfb⟩
      | shrBorrowDeadRight hv' hdead hfb hc =>
          exact some ⟨fun {_} hfx hcx =>
            .contravariant (.shrBorrowDeadRight hv' hdead hfx
              (Compat.trans hcx hc)),
            hfb⟩
      | _ => exact none
  | invariant _ _ => exact none

/-- **The first element of a chain, viewed as a forget-back-gated rule.**  Only a
    `base` element can be one.  Variance-polymorphic (§41.6). -/
noncomputable def Gen.asForgetGateFirst? {D : DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx}
    {p : Variance} {a b : Value} (g : Gen D Δ Γ p a b) :
    Option ((({x : Value} → ForgettableT D Δ Γ false x → Compat D x b →
        SubtypeVT D Δ Γ p a x)) ×' ForgettableT D Δ Γ false b) := by
  cases g with
  | base h => exact h.asForgetGateFirst?
  | subst _ _ _ _ _ _ _ _ _ _ _ _ _ => exact none
  | declSub _ _ _ _ _ _ _ _ _ _ _ _ _ => exact none
  | flip _ => exact none
  | both _ _ => exact none

/-- **The whole contravariant chain begins with a forget-back-gated rule.**  One
    head match, then one `forgetBack` over the reversed tail. -/
noncomputable def GenChain.forgetGateFront? {D : DeclCtx} {Δ : TyVarCtx}
    {Γ : LftCtx} (hD : D.WellFormed) :
    {a b : Value} → (c : GenChain D Δ Γ .contravariant a b) → b.WellFormed D Δ →
    Option ((({x : Value} → ForgettableT D Δ Γ false x → Compat D x b →
        SubtypeVT D Δ Γ .contravariant a x)) ×' ForgettableT D Δ Γ false b)
  | _, _, .single g, _ => g.asForgetGateFirst?
  | _, _, .cons g t, hwb =>
      match g.asForgetGateFirst? with
      | none => none
      | some v =>
          match forgetBack t.reverse v.2 with
          | none => none
          | some hfb =>
              some ⟨fun {_} hfx hcx =>
                v.1 hfx (Compat.trans hcx (GenChain.compat hD t.reverse hwb)),
                hfb⟩

end BorrowCheck.BC
