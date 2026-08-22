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
  handled through `Forgettable-Adt` (`forgetAdt`, §43.2/§55.9 route 1), at
  covariantly-declared selected type arguments.

  ⚠ **This paragraph used to add "`Forgettable-Struct` is declined"; that is
  stale and has been corrected.**  §75.5's `forgetStructFront` serves the
  `Forgettable-Struct` reading on a one-element chain, and §75.7's
  `ForgettableT.unfoldFields?` serves it again at its `.struct` case; both are
  reached from `forgetDispatch`.  What remains declined is the **`.adt` case of
  `ForgettableT.unfoldFields?`** — see §75.7 below — and that is one restriction,
  not two.
-/
import BorrowCheck.BC.Proofs.SubstDecl
import BorrowCheck.BC.Proofs.Transitivity.Step.Normalise
import BorrowCheck.BC.Proofs.Transitivity.Step.Shapes
import BorrowCheck.BC.Proofs.Transitivity.Step.Forget
import BorrowCheck.BC.Proofs.Transitivity.Step.Loans
import BorrowCheck.BC.Proofs.Transitivity.Step.Fields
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
`BC.Proofs.SubtypeTWitness.npromoAt_rises` proves in Lean that the ADT-argument
descent can raise it.  A *set* does not rise, because every descent reports its
nodes as a `Sublist` (or, at the ADT type arguments, a `Subperm`) of the
parent's. -/

/-! ### §75 — the `F` measure reads `ForgettableT.size` in its own component

Until §75 the `F` measure was `(ForgetState.comp₁ c hf, c.decl, c.mass + hf.size)`
— the carried derivation's size buried in the **third** component, added to the
chain's mass, where any rise in `c.decl` outranks it.  That is what made the
folded-ADT field route unorderable: §75.2 machine-checks that at a `Subtype-Adt`
element carrying a `Forgettable-Struct` derivation **neither half holds an
ADT-unfolding node** (`DerivSkel.nodes` gives a node to `.sub` at an unfolding
tag and to nothing else, and a `ForgettableT` skeleton is `.forg`), so
`ForgetState.comp₁` can only *tie* there — while any route into a declared field
type is a `Gen.subst` block, whose `declSize` is a positive `sizeOf σ`.  §67.4
proposed to buy that step with an **output `nodes` bound** on `composeFuel`;
§75.1/§75.3 refute the proposal at its premise (there is no node to spend) and
supply the successor, which needs no bound at all.

The successor is this reordering.  `ForgettableT.size` gets a component of its
own, **ahead of `GenChain.decl`**:

    (ForgetState.comp₁ c hf, hf.size, c.decl, c.mass)

`ForgetState.comp₁` stays first, so the eventual `F → GC` splice
(`Forgettable-MutableBorrow`, §25.4) keeps the handle it needs.  Every arm that
hands down a *child* of the carried derivation — nine of the eleven — already
proves `hf'.size < hf.size`; it was `MLt.forget_step_card`'s last argument, and
it is now the whole payment, so the child chain's `decl` and `mass` are free.
The two dead-loan peels hand the same derivation down and pay, as before, with
the chain's own `Descends` composed with normalisation's `MLe` — both already
lexicographic on `(decl, mass)`, one component later.

⚠ The two step lemmas keep their **names and hypotheses**, so no call site
moves; only their conclusions change. -/

/-- **The `F` state's order.**  Lexicographic on the four components; the tail
    three are compared by `MLt`, so `Descends`/`MLe` apply to them unchanged. -/
def FLt (m m' : Nat × Nat × Nat × Nat) : Prop :=
  m.1 < m'.1 ∨ (m.1 = m'.1 ∧ MLt m.2 m'.2)

/-- **The decrease a forget-back recursive call has to exhibit.**  The mirror of
    `fuelLt` (`BC.Proofs.SubtypeTCompose`), stated here because this module
    precedes it. -/
theorem forgetFuelLt {d₁ d₂ d₃ d₄ c₁ c₂ c₃ c₄ n₁ n₂ n₃ n₄ : Nat}
    (h : FLt (d₁, d₂, d₃, d₄) (c₁, c₂, c₃, c₄))
    (h₁ : c₁ ≤ n₁) (h₂ : c₂ ≤ n₂) (h₃ : c₃ ≤ n₃) (h₄ : c₄ ≤ n₄) :
    Prod.Lex (· < ·) (Prod.Lex (· < ·) (Prod.Lex (· < ·) (· < ·)))
      (d₁, d₂, d₃, d₄) (n₁, n₂, n₃, n₄) := by
  simp only [FLt, MLt] at h
  rcases Nat.lt_or_ge d₁ n₁ with hlt | hge
  · exact Prod.Lex.left _ _ hlt
  · have hd : d₁ = n₁ := by omega
    subst hd
    exact Prod.Lex.right _ (measureLt (by omega))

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

/-- **The decrease a structural forget descent exhibits, on the reordered
    measure (§75.3).**  The node set does not rise (`hk`) and the carried
    derivation **strictly shrinks** (`hfs`) — and that is now the whole payment:
    the chain's `decl` and `mass` are free, which is exactly what lets a
    `Gen.subst` block be born on this side.  `hd`/`hn` are kept in the signature
    so that no call site moves; the reordering makes them redundant here, and
    `MLt.forget_step_card_le` is where they still do the work. -/
theorem MLt.forget_step_card {m m' m'' : Nat × Nat × Nat} {k k' fs gs : Nat}
    (hk : k ≤ k') (_hd : Descends m m') (_hn : MLe m' m'') (hfs : fs < gs) :
    FLt (k, fs, m.2.1, m.2.2) (k', gs, m''.2.1, m''.2.2) := by
  simp only [FLt, MLt]
  omega

/-- **The same decrease, without the two arguments `forget_step_card` ignores.**
    §85: `_hd` and `_hn` are unused there, so a caller that has no `Descends` to
    offer — which is every caller reading the `F`-side views of §85 — can order
    its step from the node bound and the derivation's strict shrink alone.  All
    four components are explicit `Nat`s so that nothing is left to unify. -/
theorem MLt.forget_step_card_nodes {k k' fs gs d d' m m' : Nat}
    (hk : k ≤ k') (hfs : fs < gs) : FLt (k, fs, d, m) (k', gs, d', m') := by
  simp only [FLt, MLt]
  omega

/-- **The decrease a forget descent that leaves the carried derivation alone
    exhibits.**  `MLt.forget_step_card` with `<` on the derivation's size relaxed
    to `≤`: the two dead-loan peels (`Subtype-MutableLoan-Dead-Left`,
    `-SharedLoan-Dead-Left`) hand the *same* `ForgettableT` down — the loan being
    removed is on the **left**, so nothing about the right end changes — and the
    whole strictness comes from the chain's own `Descends`, which the reordering
    reads one component later. -/
theorem MLt.forget_step_card_le {m m' m'' : Nat × Nat × Nat} {k k' fs gs : Nat}
    (hk : k ≤ k') (hd : Descends m m') (hn : MLe m' m'') (hfs : fs ≤ gs) :
    FLt (k, fs, m.2.1, m.2.2) (k', gs, m''.2.1, m''.2.2) := by
  simp only [Descends] at hd
  simp only [MLe] at hn
  simp only [FLt, MLt]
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

/-! ## §78 — the PHASE GRADING, and the `GC` recursion frozen at gate entry

`Subtype-MutableBorrow` is the one forgettability rule whose premise is a
**subtyping** derivation (`ForgettableT.mutBorrow`, `SubtypeT.lean:244`), so
carrying it backwards needs the `GC` recursion — the `F → GC` splice of §25.4.
Until §78 that was thought to require a `mutual` block between `forgetBackFuel`
and `composeFuel`, and §76.3 recorded a three-way conflict about where
`ForgettableT.size` may sit in a measure the two phases *share*.

§77.4's resolution is a **grading**: the two phases do not share slots at all.

    Ψ(GC c)        = (c.comp₁, c.decl, c.mass, 1, 0,       0,      0     )
    Ψ(F X (c,hf))  = (X₁,      X₂,     X₃,     0, hf.size, c.decl, c.mass)

with `X` the `GC` triple **frozen** when the `F` phase is entered.  §76.3's two
refutations are refutations of comparisons that the grading never performs.

⚠ **And in this construction the grading needs no `mutual` block.**  Because
`X` is frozen, the whole `F` recursion runs at a *constant* prefix, so its
termination is exactly the four-component one it already had — untouched.  The
grading is realised by threading the frozen triple together with the `GC`
recursive call itself, in precisely the higher-order style `ComposeRec` already
uses.  Concretely:

* `GC → F` is **free**: `forgetBack` is not a recursive call of `composeFuel`,
  it is an ordinary call taking `composeFuel`'s own `rec` as an argument, so it
  contributes no `decreasing_by` goal at all — which is the grading's
  `gateStep_free`;
* `F → F` is unchanged, so `forgetStructFront`'s block birth and the other
  eleven arms keep their existing payments — the grading's `blockBirth`,
  `shrink` and `peel`;
* `F → GC`, the splice, must exhibit `MLt (k.comp₁, k.decl, k.mass) X` for the
  chain `k` it hands back — the grading's `splice_iff`, and the whole residue.

`ComposeRec` is stated **here** rather than in `SubtypeTCompose` (where it used
to live) only so that `forgetBack` can name it; its definition is unchanged, so
every use site downstream is byte-identical. -/

/-- **The `GC` recursive call, as a parameter.**  A case may call it on any state
    whose measure is `MLt`-below the one it was given; the fuel arithmetic is
    `composeFuel`'s business and no case sees it. -/
abbrev ComposeRec (D : DeclCtx) (Δ : TyVarCtx) (m : Nat × Nat × Nat) : Type :=
  ∀ {Γ' : LftCtx} {p' : Variance} {a' b' : Value}
    (c' : GenChain D Δ Γ' p' a' b'), c'.Reachable → c'.Fresh → a'.WellFormed D Δ →
    b'.WellFormed D Δ → MLt (c'.comp₁, c'.decl, c'.mass) m →
    SubtypeVT D Δ Γ' p' a' b'

/-- **The `GC` phase, frozen at the moment the `F` phase is entered** — `X` and
    the recursion that may be called strictly below it.  This is the grading's
    `X`, carried unchanged through every `F → F` step, and the only thing the
    `F → GC` splice may spend. -/
structure FrozenGC (D : DeclCtx) (Δ : TyVarCtx) : Type where
  /-- The `GC` triple at gate entry — `(c.comp₁, c.decl, c.mass)`. -/
  X : Nat × Nat × Nat
  /-- The `GC` recursion, callable strictly below `X`. -/
  gcRec : ComposeRec D Δ X

/-! ## The recursive call, as a parameter

Exactly `ComposeRec`'s discipline: each case is its own declaration taking the
recursion as an argument, so it elaborates independently and contributes one
`decreasing_by` goal. -/

/-- **The forget-back recursive call, as a parameter.** -/
abbrev ForgetRec (D : DeclCtx) (Δ : TyVarCtx) (m : Nat × Nat × Nat × Nat) : Type :=
  ∀ {Γ' : LftCtx} {ins' : Bool} {a' b' : Value}
    (c' : GenChain D Δ Γ' .covariant a' b') (hf' : ForgettableT D Δ Γ' ins' b'),
    FLt (ForgetState.comp₁ c' hf', hf'.size, c'.decl, c'.mass) m →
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
    (rec : ForgetRec D Δ (ForgetState.comp₁ c hf, hf.size, c.decl, c.mass)) :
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
    (rec : ForgetRec D Δ (ForgetState.comp₁ c hf, hf.size, c.decl, c.mass)) :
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
    (rec : ForgetRec D Δ (ForgetState.comp₁ c hf, hf.size, c.decl, c.mass)) :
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
    (rec : ForgetRec D Δ (ForgetState.comp₁ c hf, hf.size, c.decl, c.mass)) :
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
    (rec : ForgetRec D Δ (ForgetState.comp₁ c hf, hf.size, c.decl, c.mass)) :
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
    (rec : ForgetRec D Δ (ForgetState.comp₁ c hf, hf.size, c.decl, c.mass)) :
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
    `BC.Proofs.SubtypeTWitness.npromoAt_rises` proves in Lean that the descent into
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
    (rec : ForgetRec D Δ (ForgetState.comp₁ c hf, hf.size, c.decl, c.mass)) :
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

/-! ## §75.5 — The folded-ADT case through `Forgettable-Struct`

`forgetAdt` above declines the `Forgettable-Struct` reading, and §55.9/§67 record
why: concluding forgettability of a folded ADT through its *fields* means
crossing the ADT header at a declared **field type**, which the `Prop`-level
`Forgettable.substDeclTrans` does — but only against a `SubstHdrT`, whose
`ofPositional` producer is a `Subtype.trans` call at an **arbitrary** derivation
(§67.1).  That is the circularity, and §67.4 proposed to break it with an output
`nodes` bound on `composeFuel`.

⚠ §75.1–§75.3 refute that proposal and replace it.  There is no `SubstHdrT` here
at all: a `Subtype-Adt` element's type-argument premise family is *exactly* what
a **substitution block** over the `k`-th declared field type needs, and
`Gen.adtBlockField` (`Step/Fields.lean`, §60) already builds it — the same block
`composeField` gives birth to on the `GC` side.  So the header is crossed by the
ordinary block machinery, and the recursion is an ordinary `forgetBack` call.

What blocked *that* route until §75 was the measure, not the mathematics: block
birth raises `GenChain.decl` from `0` to `sizeOf σ`, and `ForgetState.comp₁`
provably cannot pay for it — neither `Subtype-Adt` nor `Forgettable-Struct` holds
an ADT-unfolding node (`Scratch/StructArmNodes.lean` §1–§3).  With
`ForgettableT.size` reading ahead of `decl` (§75.3) the arm pays with the carried
derivation instead: `ForgettableT.AdtView.struct`'s field premises are its own
children, so `hsz` is a strict drop and the block's declared type is free.

⚠ **Restricted to a one-element chain**, exactly as `forgetMutLoanRightFront` is
(§65.3): a block needs a *single* `SubtypeVT` premise per type argument, and a
multi-element chain would first have to compose its argument chains — which is
`composeFuel`, i.e. the circularity again.  One element is the shape
`GenChain.forgetGateBack?` and `GenChain.mutLoanRightForget?` actually call
`forgetBack` on, so the restriction costs row 4 nothing.

Two guards, both `Classical.propDecidable`: `AdtBlockOk` — which since §63 is
endpoint well-formedness plus an in-range constructor index and nothing else —
and the single-constructor condition `Forgettable-Struct` concludes under. -/

/-- **The decrease block birth on the `F` side exhibits** (§75.5).  The state's
    node set does not rise and the carried derivation strictly shrinks; the
    chain's declared types and its mass are unconstrained, which is the whole
    point of the §75.3 reordering. -/
theorem FLt.of_card_le_of_size_lt {k k' s s' d d' m m' : Nat}
    (hk : k ≤ k') (hs : s < s') : FLt (k, s, d, m) (k', s', d', m') := by
  simp only [FLt, MLt]
  omega

/-- Moving a forgettability derivation along an equation between its values,
    keeping its size and its nodes — the `ForgettableT` analogue of
    `GenChain.castStart`.  Needed because a declared field type instantiated at
    an argument list is the corresponding member of `TypeDecl.fieldTypes` only up
    to `TypeDecl.fieldTypes_getElem`, and a bare `▸` would lose both measures. -/
def ForgettableT.castVal {D : DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx} {ins : Bool}
    {v w : Value} (h : v = w) (hf : ForgettableT D Δ Γ ins v) :
    { hf' : ForgettableT D Δ Γ ins w //
      hf'.size = hf.size ∧ hf'.nodes = hf.nodes } := by
  subst h; exact ⟨hf, rfl, rfl⟩

/-- **The field blocks a folded-ADT comparison gives birth to**, packaged for the
    `F` side: the two endpoints' arguments, the blocks themselves, the arities
    `Forgettable-Struct` states, and the node bound the `F` measure reads. -/
structure AdtStructFieldsG (D : DeclCtx) (Δ : TyVarCtx) (Γ : LftCtx)
    (a b : Value) (ns : List DerivSkel) : Type where
  T : String
  αs : List (Option Lifetime)
  τs : List Value
  αs' : List (Option Lifetime)
  τs' : List Value
  ha : a = .adt T αs τs
  hb : b = .adt T αs' τs'
  hlenα : (D.lookup T).lifetimes.length = αs.length
  hlenτ : (D.lookup T).typeVars.length = τs.length
  hone : (D.lookup T).constructors.length = 1
  fs : ∀ k (hk : k < ((D.lookup T).ctor 0).fields.length),
    Gen D Δ Γ .covariant
      ((((D.lookup T).ctor 0).fields[k]).substDecl (D.lookup T) αs τs)
      ((((D.lookup T).ctor 0).fields[k]).substDecl (D.lookup T) αs' τs')
  hnodes : ∀ k (hk : k < ((D.lookup T).ctor 0).fields.length),
    (fs k hk).nodes.Sublist ns

/-- **Reading a `Subtype-Adt` derivation as a family of field blocks.**  `none`
    on every other rule, at every variance but `covariant`, and whenever the two
    side conditions cannot be certified. -/
noncomputable def SubtypeVT.asAdtStructFields? {D : DeclCtx} {Δ : TyVarCtx}
    {Γ : LftCtx} {p : Variance} {a b : Value} (h : SubtypeVT D Δ Γ p a b) :
    Option (AdtStructFieldsG D Δ Γ a b h.nodes) := by
  cases h with
  | covariant h₀ =>
      cases h₀ with
      | @adt _ _ _ T αs αs' τs τs' hv hv' hlenα hα hlenτ hτ =>
          exact @dite _ (AdtBlockOk D Δ T αs αs' τs τs' 0)
            (Classical.propDecidable _)
            (fun hbk =>
              @dite _ ((D.lookup T).constructors.length = 1)
                (Classical.propDecidable _)
                (fun hone => some
                  { T := T, αs := αs, τs := τs, αs' := αs', τs' := τs'
                    ha := hv, hb := hv'
                    hlenα := hbk.lenα, hlenτ := hbk.lenτ, hone := hone
                    fs := fun k hk =>
                      (Gen.adtBlockField hbk hlenα hα hlenτ hτ k hk).1
                    hnodes := fun k hk => by
                      rw [(Gen.adtBlockField hbk hlenα hα hlenτ hτ k hk).2.2.2,
                        SubtypeVT.nodes_covariant,
                        SubtypeT.nodes_adt hv hv' hlenα hα hlenτ hτ] })
                (fun _ => none))
            (fun _ => none)
      | _ => exact none
  | contravariant _ => exact none
  | invariant _ _ => exact none

/-- The element-level reading.  Kept **variance-polymorphic** for the reason
    `Gen.asForgetGate?` is: `cases` on a `Gen` at a fixed variance fails on
    `flip`. -/
noncomputable def Gen.asAdtStructFields? {D : DeclCtx} {Δ : TyVarCtx}
    {Γ : LftCtx} {p : Variance} {a b : Value} (g : Gen D Δ Γ p a b) :
    Option (AdtStructFieldsG D Δ Γ a b g.nodes) := by
  cases g with
  | base h => exact h.asAdtStructFields?
  | subst _ _ _ _ _ _ _ _ _ _ _ _ _ => exact none
  | declSub _ _ _ _ _ _ _ _ _ _ _ _ _ => exact none
  | flip _ => exact none
  | both _ _ => exact none

/-- A **one-element** chain whose element is a folded-ADT comparison, read as its
    field blocks.  Refuses a `cons`, for the reason in §75.5. -/
noncomputable def GenChain.asAdtStructFront? {D : DeclCtx} {Δ : TyVarCtx}
    {Γ : LftCtx} {p : Variance} {a b : Value} (c : GenChain D Δ Γ p a b) :
    Option (AdtStructFieldsG D Δ Γ a b c.nodes) :=
  match c with
  | .single g => g.asAdtStructFields?
  | .cons _ _ => none

/-- **The folded-ADT case, through `Forgettable-Struct`** (§75.5).

    Give birth to the field blocks and transport each field's forgettability back
    across its own block.  The carried derivation strictly shrinks at every
    field, which under the §75.3 measure is the whole payment — so the blocks'
    declared types cost nothing. -/
noncomputable def forgetStructFront {D : DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx}
    {ins : Bool} {a b : Value} (c : GenChain D Δ Γ .covariant a b)
    (nc : GenChain D Δ Γ .covariant a b)
    (hf : ForgettableT D Δ Γ ins b) (hle : MLe nc.measure c.measure)
    (hnd : nc.nodes.Sublist c.nodes)
    (rec : ForgetRec D Δ (ForgetState.comp₁ c hf, hf.size, c.decl, c.mass)) :
    Option (ForgettableT D Δ Γ ins a) :=
  match GenChain.asAdtStructFront? nc with
  | none => none
  | some v => by
      obtain ⟨T, αs, τs, αs', τs', ha, hb, hlenα, hlenτ, hone, fs, hnodes⟩ := v
      subst ha
      subst hb
      exact match hf.adtView with
        | .adt _ _ _ _ _ _ _ _ _ _ => none
        | .struct τf _ _ _ hft fsf _ hsz hndF => by
            subst hft
            exact
              (let F : ∀ k (hk : k < ((D.lookup T).ctor 0).fields.length),
                  Option (ForgettableT D Δ Γ ins
                    ((((D.lookup T).ctor 0).fields[k]).substDecl
                      (D.lookup T) αs τs)) := fun k hk =>
                let hk' : k < ((D.lookup T).fieldTypes 0 αs' τs').length := by
                  simpa only [TypeDecl.fieldTypes, List.length_map] using hk
                let w := ForgettableT.castVal
                  (TypeDecl.fieldTypes_getElem (D.lookup T) 0 αs' τs' k hk)
                  (fsf k hk')
                rec (GenChain.single (fs k hk)) w.1
                  (FLt.of_card_le_of_size_lt
                    (ForgetState.comp₁_le
                      (((hnodes k hk).trans hnd).subperm)
                      (by
                        rw [w.2.2]
                        exact (hndF k hk').subperm))
                    (by rw [w.2.1]; exact hsz k hk'))
              @dite _ (∀ k (hk : k < ((D.lookup T).ctor 0).fields.length),
                  (F k hk).isSome = true)
                (Classical.propDecidable _)
                (fun hall => some
                  (ForgettableT.struct (v := Value.adt T αs τs) rfl
                    hlenα hlenτ hone rfl
                    (fun k hk => by
                      have hk₀ : k < ((D.lookup T).ctor 0).fields.length := by
                        simpa only [TypeDecl.fieldTypes,
                          List.length_map] using hk
                      exact (ForgettableT.castVal
                        (TypeDecl.fieldTypes_getElem
                          (D.lookup T) 0 αs τs k hk₀).symm
                        (Option.get _ (hall k hk₀))).1)))
                (fun _ => none))

/-! ## §75.7 — The three ADT *unfolding* rules

`Subtype-Cons`, `Subtype-Cons-Adt` and `Subtype-Adt-Struct` all state their
fields as premises, and `SubtypeT.adtFields?` (`Step/Fields.lean`) already reads
all three as one view.  On the `F` side the transport is then the plainest
possible descent: take the target's field forgettabilities, push each back across
the corresponding field premise, and re-assemble at the source.  Nothing is
composed, no block is born, and no `Subtype.trans` is called — this is exactly
what `Forgettable.ofSubtypeTStep`'s `cons` / `consAdt` / `adtStruct` cases do
(`Proofs/Transitivity.lean`), which are pure `ih`.

Two halves, each a total function of the shape data plus one classical guard:
`ForgettableT.unfoldFields?` inverts the target, `ForgettableT.ofUnfoldFields?`
builds the source.  Both read `Value.HasAdtFields`, which is the view's own
statement of what the two endpoints present.

⚠ **`Subtype-Cons-Adt` under a `Forgettable-Adt` target is declined.**  There the
target's fields are forgettable only through `TypeDecl.fieldTypes_forgettable`,
whose derivation is unbounded in the inputs — that is what `FGen` (`SubtypeTGen`)
exists for and it needs the third, `FG` function.  The `Forgettable-Struct`
target is served. -/

/-- **Inverting the target of an unfolding comparison.**  The value presents
    `right` as its fields; produce a forgettability for each, strictly smaller
    than the one carried. -/
noncomputable def ForgettableT.unfoldFields? {D : DeclCtx} {Δ : TyVarCtx}
    {Γ : LftCtx} {ins : Bool} {b : Value} {T : String}
    {αs' : List (Option Lifetime)} {τs' : List Value} {ctor : Nat}
    {right : List Value} (hb : b.HasAdtFields D T αs' τs' ctor right)
    (hf : ForgettableT D Δ Γ ins b) :
    Option { hs : ∀ k (hk : k < right.length), ForgettableT D Δ Γ ins right[k] //
      ∀ k (hk : k < right.length),
        (hs k hk).size < hf.size ∧ (hs k hk).nodes.Sublist hf.nodes } :=
  @dite _ (b = .cons T ctor αs' τs' right) (Classical.propDecidable _)
    (fun hcons => by
      subst hcons
      exact some ⟨fun k hk => hf.descCons.1 k hk,
        fun k hk => ⟨(hf.descCons.2 k hk).2.1, (hf.descCons.2 k hk).2.2⟩⟩)
    (fun _ =>
      @dite _ (b = .adt T αs' τs' ∧ ctor = 0) (Classical.propDecidable _)
        (fun hadt => by
          obtain ⟨hbeq, hc0⟩ := hadt
          subst hc0
          subst hbeq
          have hright : right = (D.lookup T).fieldTypes 0 αs' τs' := by
            rcases hb with ⟨_, h⟩ | ⟨υs, h, _⟩
            · exact h
            · exact absurd h (by simp)
          subst hright
          exact match hf.adtView with
            | .adt _ _ _ _ _ _ _ _ _ _ => none
            | .struct _ _ _ _ hft fsf _ hsz hndF => by
                subst hft
                exact some ⟨fsf, fun k hk => ⟨hsz k hk, hndF k hk⟩⟩)
        (fun _ => none))

/-- **Building the source of an unfolding comparison.**  The mirror: the value
    presents `left` as its fields, and each is forgettable, so the value is —
    by `Forgettable-Cons` when it is a constructor and by `Forgettable-Struct`
    when it is a folded ADT with a single constructor.  The arities the two rules
    state are the classical guard. -/
noncomputable def ForgettableT.ofUnfoldFields? {D : DeclCtx} {Δ : TyVarCtx}
    {Γ : LftCtx} {ins : Bool} {a : Value} {T : String}
    {αs : List (Option Lifetime)} {τs : List Value} {ctor : Nat}
    {left : List Value} (ha : a.HasAdtFields D T αs τs ctor left)
    (hs : ∀ k (hk : k < left.length), ForgettableT D Δ Γ ins left[k]) :
    Option (ForgettableT D Δ Γ ins a) :=
  @dite _ (a = .cons T ctor αs τs left) (Classical.propDecidable _)
    (fun hcons =>
      @dite _ ((D.lookup T).lifetimes.length = αs.length ∧
          (D.lookup T).typeVars.length = τs.length ∧
          ctor < (D.lookup T).constructors.length ∧
          left.length = ((D.lookup T).ctor ctor).fields.length)
        (Classical.propDecidable _)
        (fun hg =>
          some (ForgettableT.cons hcons hg.1 hg.2.1 hg.2.2.1 hg.2.2.2 hs))
        (fun _ => none))
    (fun _ =>
      @dite _ (a = .adt T αs τs ∧ ctor = 0 ∧
          (D.lookup T).lifetimes.length = αs.length ∧
          (D.lookup T).typeVars.length = τs.length ∧
          (D.lookup T).constructors.length = 1)
        (Classical.propDecidable _)
        (fun hg => by
          obtain ⟨hadt, hc0, hlα, hlτ, hone⟩ := hg
          subst hc0
          have hleft : left = (D.lookup T).fieldTypes 0 αs τs := by
            rcases ha with ⟨_, h⟩ | ⟨υs, h, _⟩
            · exact h
            · rw [hadt] at h; exact absurd h (by simp)
          subst hleft
          exact some (ForgettableT.struct hadt hlα hlτ hone rfl hs))
        (fun _ => none))

/-- **The field premises of an unfolding element**, packaged for the `F` side.
    Only the node bound is carried: under the §75.3 measure the chain's mass is
    free, so `AdtFieldsT`'s `hsize` and `hnpromo` are not needed here. -/
structure AdtUnfoldFieldsG (D : DeclCtx) (Δ : TyVarCtx) (Γ : LftCtx)
    (p : Variance) (a b : Value) (ns : List DerivSkel) : Type where
  T : String
  αs : List (Option Lifetime)
  τs : List Value
  αs' : List (Option Lifetime)
  τs' : List Value
  ctor : Nat
  left : List Value
  right : List Value
  ha : a.HasAdtFields D T αs τs ctor left
  hb : b.HasAdtFields D T αs' τs' ctor right
  hlen : left.length = right.length
  fs : ∀ k (hk : k < left.length) (hk' : k < right.length),
    Gen D Δ Γ p left[k] right[k]
  hnodes : ∀ k (hk : k < left.length) (hk' : k < right.length),
    (fs k hk hk').nodes.Sublist ns

/-- The element-level reading, variance-polymorphic for `Gen.asForgetGate?`'s
    reason. -/
noncomputable def Gen.asUnfoldFields? {D : DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx}
    {p : Variance} {a b : Value} (g : Gen D Δ Γ p a b) :
    Option (AdtUnfoldFieldsG D Δ Γ p a b g.nodes) := by
  cases g with
  | base h =>
      exact match hw : h.adtFields? with
        | none => none
        | some w => some
            { T := w.T, αs := w.αs, τs := w.τs, αs' := w.αs', τs' := w.τs',
              ctor := w.ctor, left := w.left, right := w.right,
              ha := w.ha, hb := w.hb, hlen := w.hlen,
              fs := fun k hk hk' => .base (w.fs k hk hk')
              hnodes := fun k hk hk' => by
                simp only [Gen.nodes]
                exact SubtypeVT.adtFields?_nodes_subset h w
                  (Option.mem_def.mpr hw) k hk hk' }
  | subst _ _ _ _ _ _ _ _ _ _ _ _ _ => exact none
  | declSub _ _ _ _ _ _ _ _ _ _ _ _ _ => exact none
  | flip _ => exact none
  | both _ _ => exact none

/-! ### §97 — the same, for a **block** over a `.cons` declared type

`Gen.asUnfoldFields?` is blind to every `Gen.subst`, so a block over a
constructor-valued declared type was read by nothing (§95).  The row is real:
`WfVariance` has a `cons` arm, so a declaration body may mention `T.C⟨…⟩`.

The reading is the one `Gen.asBox?` makes for `.box σ₀`: the block's **fields**
are themselves blocks, over the field types.  Its three premises come from
`WfVariance.cons`'s third, `Value.WellFormed`'s `.cons` arm and
`Value.ArityOk`'s; the endpoints go through `Gen.castRoots`, as `Gen.substArg`
does. -/

/-- The field types of a `.cons` declared type are themselves well-varianced. -/
theorem WfVariance.cons_inv_fields {D : DeclCtx} {shared : Bool} {p : Variance}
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

/-- Substituting into a constructor value keeps it one, with all three lists
    mapped. -/
theorem Value.substDecl_cons {T_d : TypeDecl} {U : String} {n : Nat}
    {βs : List (Option Lifetime)} {σs υs : List Value}
    {αs : List (Option Lifetime)} {τs : List Value} :
    Value.substDecl T_d αs τs (.cons U n βs σs υs)
      = .cons U n (βs.map (fun β => β.bind (T_d.lftArg αs)))
          (σs.map (Value.substDecl T_d αs τs))
          (υs.map (Value.substDecl T_d αs τs)) := by
  rw [Value.substDecl]

/-- …and such a value `HasAdtFields` with the mapped field list, via the second
    disjunct. -/
theorem Value.hasAdtFields_substDecl_cons {D : DeclCtx} {T_d : TypeDecl}
    {U : String} {n : Nat} {βs : List (Option Lifetime)} {σs υs : List Value}
    {αs : List (Option Lifetime)} {τs : List Value} :
    (Value.substDecl T_d αs τs (.cons U n βs σs υs)).HasAdtFields D U
      (βs.map (fun β => β.bind (T_d.lftArg αs)))
      (σs.map (Value.substDecl T_d αs τs)) n
      (υs.map (Value.substDecl T_d αs τs)) :=
  Or.inr ⟨_, Value.substDecl_cons, rfl⟩

/-- **The element-level reading, blocks included.**  Agrees with
    `Gen.asUnfoldFields?` on `base` — it delegates verbatim — and additionally
    reads a `subst` over a `.cons` declared type. -/
noncomputable def Gen.asUnfoldFieldsBlk? {D : DeclCtx} {Δ : TyVarCtx}
    {Γ : LftCtx} {p : Variance} {a b : Value} (g : Gen D Δ Γ p a b) :
    Option (AdtUnfoldFieldsG D Δ Γ p a b g.nodes) := by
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
              ha := Value.hasAdtFields_substDecl_cons
              hb := Value.hasAdtFields_substDecl_cons
              hlen := by simp
              fs := fun k hk hk' =>
                (Gen.castRoots (by simp) (by simp)
                  (F k (by simpa using hk))).1
              hnodes := fun k hk hk' => ?_ }
          rw [Gen.castRoots_nodes]
          simp only [F, Gen.nodes]
          exact List.Sublist.refl _
      | _ => exact none
  | base h => exact (Gen.base h).asUnfoldFields?
  | declSub _ _ _ _ _ _ _ _ _ _ _ _ _ => exact none
  | flip _ => exact none
  | both _ _ => exact none

/-- A **one-element** chain whose element is an ADT unfolding, read as its field
    premises. -/
noncomputable def GenChain.asUnfoldFront? {D : DeclCtx} {Δ : TyVarCtx}
    {Γ : LftCtx} {p : Variance} {a b : Value} (c : GenChain D Δ Γ p a b) :
    Option (AdtUnfoldFieldsG D Δ Γ p a b c.nodes) :=
  match c with
  | .single g => g.asUnfoldFieldsBlk?
  | .cons _ _ => none

/-- **The three ADT unfolding rules** (§75.7).  Descend into the field premises
    on both sides at once; the carried derivation strictly shrinks at every
    field, which is the whole payment. -/
noncomputable def forgetUnfoldFront {D : DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx}
    {ins : Bool} {a b : Value} (c : GenChain D Δ Γ .covariant a b)
    (nc : GenChain D Δ Γ .covariant a b)
    (hf : ForgettableT D Δ Γ ins b) (_hle : MLe nc.measure c.measure)
    (hnd : nc.nodes.Sublist c.nodes)
    (rec : ForgetRec D Δ (ForgetState.comp₁ c hf, hf.size, c.decl, c.mass)) :
    Option (ForgettableT D Δ Γ ins a) :=
  match GenChain.asUnfoldFront? nc with
  | none => none
  | some v => by
      obtain ⟨T, αs, τs, αs', τs', ctor, left, right, ha, hb, hlen, fs,
        hnodes⟩ := v
      exact match ForgettableT.unfoldFields? hb hf with
        | none => none
        | some u =>
            (let F : ∀ k (hk : k < left.length),
                Option (ForgettableT D Δ Γ ins left[k]) := fun k hk =>
              rec (GenChain.single (fs k hk (hlen ▸ hk))) (u.1 k (hlen ▸ hk))
                (FLt.of_card_le_of_size_lt
                  (ForgetState.comp₁_le
                    ((hnodes k hk (hlen ▸ hk)).trans hnd).subperm
                    (u.2 k (hlen ▸ hk)).2.subperm)
                  (u.2 k (hlen ▸ hk)).1)
            @dite _ (∀ k (hk : k < left.length), (F k hk).isSome = true)
              (Classical.propDecidable _)
              (fun hall =>
                ForgettableT.ofUnfoldFields? ha
                  (fun k hk => Option.get _ (hall k hk)))
              (fun _ => none))

/-! ## §65.2 — The dead-loan peels: reading the `LftDead` premise

`Subtype-MutableLoan-Dead-Left` and `-SharedLoan-Dead-Left` take a loan off the
chain's **left** end at a *dead* lifetime.  `GenChain.asMutLoanDeadLeft?` /
`asShrLoanDeadLeft?` (`Step/Loans.lean`) already head-match them and hand back the
content chain with its `Descends` and node `Sublist`, but their result type does
**not** carry the rules' `LftDead` premise — deliberately, because at
`contravariant` the very same view reads a `Subtype-MutableLoan-Same`, which has
no such premise, and at `invariant` it reads both rules at once.

`Forgettable-MutableLoan` needs it.  So it is read by a second, *covariant-only*
view over the same element, stated as an implication out of the left endpoint's
shape so that the two views' existential witnesses never have to be matched up:
whatever `α` the structural view produces, this one supplies `LftDead Γ α` for
it. -/

/-- **The `LftDead` premise of `Subtype-MutableLoan-Dead-Left`**, at the element
    `descMutLoanDeadLeft?` reads.  `none` at every other rule and at every
    variance but `covariant`. -/
def SubtypeVT.mutLoanDeadLeftDead? {D : DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx}
    {p : Variance} {a b : Value} (h : SubtypeVT D Δ Γ p a b) :
    Option (PLift (∀ (β : Option Lifetime) (τ : Value),
      a = .mutLoan β τ → LftDead Γ β)) := by
  cases h with
  | covariant h₀ =>
      cases h₀ with
      | mutLoanDeadLeft hv _ hdead _ =>
          exact some ⟨fun _ _ he => by
            rw [hv] at he
            injection he with hβ _
            exact hβ ▸ hdead⟩
      | _ => exact none
  | contravariant _ => exact none
  | invariant _ _ => exact none

/-- The mirror, for `Subtype-SharedLoan-Dead-Left`. -/
def SubtypeVT.shrLoanDeadLeftDead? {D : DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx}
    {p : Variance} {a b : Value} (h : SubtypeVT D Δ Γ p a b) :
    Option (PLift (∀ (β : Option Lifetime) (τ : Value),
      a = .shrLoan β τ → LftDead Γ β)) := by
  cases h with
  | covariant h₀ =>
      cases h₀ with
      | shrLoanDeadLeft hv _ hdead _ =>
          exact some ⟨fun _ _ he => by
            rw [hv] at he
            injection he with hβ _
            exact hβ ▸ hdead⟩
      | _ => exact none
  | contravariant _ => exact none
  | invariant _ _ => exact none

/-- The same, at an element.  Variance-polymorphic (§41.6). -/
noncomputable def Gen.mutLoanDeadLeftDead? {D : DeclCtx} {Δ : TyVarCtx}
    {Γ : LftCtx} {p : Variance} {a b : Value} (g : Gen D Δ Γ p a b) :
    Option (PLift (∀ (β : Option Lifetime) (τ : Value),
      a = .mutLoan β τ → LftDead Γ β)) := by
  cases g with
  | base h => exact h.mutLoanDeadLeftDead?
  | subst _ _ _ _ _ _ _ _ _ _ _ _ _ => exact none
  | declSub _ _ _ _ _ _ _ _ _ _ _ _ _ => exact none
  | flip _ => exact none
  | both _ _ => exact none

/-- The same, at an element, for shared loans. -/
noncomputable def Gen.shrLoanDeadLeftDead? {D : DeclCtx} {Δ : TyVarCtx}
    {Γ : LftCtx} {p : Variance} {a b : Value} (g : Gen D Δ Γ p a b) :
    Option (PLift (∀ (β : Option Lifetime) (τ : Value),
      a = .shrLoan β τ → LftDead Γ β)) := by
  cases g with
  | base h => exact h.shrLoanDeadLeftDead?
  | subst _ _ _ _ _ _ _ _ _ _ _ _ _ => exact none
  | declSub _ _ _ _ _ _ _ _ _ _ _ _ _ => exact none
  | flip _ => exact none
  | both _ _ => exact none

/-- The same, at a chain — a head match, exactly as `asMutLoanDeadLeft?` is. -/
noncomputable def GenChain.mutLoanDeadLeftDead? {D : DeclCtx} {Δ : TyVarCtx}
    {Γ : LftCtx} {p : Variance} {a b : Value} (c : GenChain D Δ Γ p a b) :
    Option (PLift (∀ (β : Option Lifetime) (τ : Value),
      a = .mutLoan β τ → LftDead Γ β)) :=
  match c with
  | .single g => g.mutLoanDeadLeftDead?
  | .cons g _ => g.mutLoanDeadLeftDead?

/-- The same, at a chain, for shared loans. -/
noncomputable def GenChain.shrLoanDeadLeftDead? {D : DeclCtx} {Δ : TyVarCtx}
    {Γ : LftCtx} {p : Variance} {a b : Value} (c : GenChain D Δ Γ p a b) :
    Option (PLift (∀ (β : Option Lifetime) (τ : Value),
      a = .shrLoan β τ → LftDead Γ β)) :=
  match c with
  | .single g => g.shrLoanDeadLeftDead?
  | .cons g _ => g.shrLoanDeadLeftDead?

/-- **The dead mutable-loan peel (§65.2).**  The chain's first element removes a
    loan at a dead lifetime from the left endpoint; the content chain runs from
    the loan's contents to the chain's right end, and the carried derivation is
    handed down **unchanged** — the loan being peeled is on the left, so nothing
    about the right end moves.  `Forgettable-MutableLoan` puts the loan back, and
    `loanAllowed_of_dead` discharges its side condition from the rule's own
    `LftDead`.

    Because `hf` does not shrink, the whole strictness is the chain's:
    `MLt.forget_step_card_le`. -/
noncomputable def forgetMutLoanDeadLeft {D : DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx}
    {ins : Bool} {a b : Value} (c : GenChain D Δ Γ .covariant a b)
    (nc : GenChain D Δ Γ .covariant a b)
    (hf : ForgettableT D Δ Γ ins b) (hle : MLe nc.measure c.measure)
    (hnd : nc.nodes.Sublist c.nodes)
    (rec : ForgetRec D Δ (ForgetState.comp₁ c hf, hf.size, c.decl, c.mass)) :
    Option (ForgettableT D Δ Γ ins a) :=
  match GenChain.mutLoanDeadLeftDead? nc with
  | none => none
  | some hdead =>
      match GenChain.asMutLoanDeadLeft? nc with
      | none => none
      | some v => by
          obtain ⟨α, τ, _, ⟨ha⟩, c', hdesc, hnv⟩ := v
          subst ha
          exact match rec c' hf
              (MLt.forget_step_card_le
                (ForgetState.comp₁_le (hnv.trans hnd).subperm
                  (List.Subperm.refl _))
                hdesc hle (Nat.le_refl _)) with
            | none => none
            | some r =>
                some (.mutLoan rfl r
                  (loanAllowed_of_dead ins (hdead.down α τ rfl)))

/-- **The dead shared-loan peel (§65.2).**  The exact mirror of
    `forgetMutLoanDeadLeft` over `Subtype-SharedLoan-Dead-Left` /
    `Forgettable-SharedLoan`. -/
noncomputable def forgetShrLoanDeadLeft {D : DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx}
    {ins : Bool} {a b : Value} (c : GenChain D Δ Γ .covariant a b)
    (nc : GenChain D Δ Γ .covariant a b)
    (hf : ForgettableT D Δ Γ ins b) (hle : MLe nc.measure c.measure)
    (hnd : nc.nodes.Sublist c.nodes)
    (rec : ForgetRec D Δ (ForgetState.comp₁ c hf, hf.size, c.decl, c.mass)) :
    Option (ForgettableT D Δ Γ ins a) :=
  match GenChain.shrLoanDeadLeftDead? nc with
  | none => none
  | some hdead =>
      match GenChain.asShrLoanDeadLeft? nc with
      | none => none
      | some v => by
          obtain ⟨α, τ, _, ⟨ha⟩, c', hdesc, hnv⟩ := v
          subst ha
          exact match rec c' hf
              (MLt.forget_step_card_le
                (ForgetState.comp₁_le (hnv.trans hnd).subperm
                  (List.Subperm.refl _))
                hdesc hle (Nat.le_refl _)) with
            | none => none
            | some r =>
                some (.shrLoan rfl r
                  (loanAllowed_of_dead ins (hdead.down α τ rfl)))

/-! ## §65.3 — `Subtype-MutableLoan-Right` at the chain's FRONT

The fourth gated rule introduces a loan on its *right* end, so as a **front**
element it makes the chain's left endpoint the rule's own forgettable value: the
premise `ForgettableT D Δ Γ true a` that `Gen.asMutLoanRightLast?` already
returns is exactly what the transport is asked for — when the flag asked for is
`true`.

At `inside = false` the rule's own premise is too weak, and `ofSubtypeTStep`
(`Proofs/Transitivity.lean:270`) takes the other branch: the carried
forgettability of `&mut^α τ'` at `false` forces `LftDead Γ α`
(`Forgettable-MutableLoan`'s side condition), and `Ctx.Le.kill_dead` brings the
rule's own comparison premise back from `Γ.kill α` to `Γ`, where the recursion
takes it against the loan's *contents* forgettability.

⚠ **Restricted to a one-element chain.**  With a tail present the carried
derivation sits at the chain's right end, not at `&mut^α τ'`, so the two halves
would have to be sequenced — first transport `hf` back along the tail, then take
the element step — and the intermediate derivation the first call returns carries
**no size bound**, so the second call cannot be ordered.  §65.5 records this.
One element is the shape `GenChain.forgetGateBack?` and
`GenChain.mutLoanRightForget?` actually call `forgetBack` on, so the restriction
costs nothing there. -/

/-- **A one-element chain whose element introduces a mutable loan on the right.**
    `Gen.asMutLoanRightLast?` at the head, refusing a `cons`. -/
noncomputable def GenChain.asMutLoanRightFront? {D : DeclCtx} {Δ : TyVarCtx}
    {Γ : LftCtx} {p : Variance} {a b : Value} (c : GenChain D Δ Γ p a b) :
    Option ((α : Option Lifetime) ×' (τ' : Value) ×'
      PLift (b = .mutLoan α τ') ×' ForgettableT D Δ Γ true a ×'
      { c' : GenChain D Δ (Γ.kill α) p a τ' //
        Descends c'.measure c.measure ∧ c'.nodes.Sublist c.nodes }) :=
  match c with
  | .single g =>
      match g.asMutLoanRightLast? with
      | none => none
      | some w =>
          some ⟨w.1, w.2.1, w.2.2.2.1, w.2.2.2.2.1, .single w.2.2.2.2.2.1,
            w.2.2.2.2.2.2.1, w.2.2.2.2.2.2.2⟩
  | .cons _ _ => none

/-- **The `Subtype-MutableLoan-Right` front case (§65.3).** -/
noncomputable def forgetMutLoanRightFront {D : DeclCtx} {Δ : TyVarCtx}
    {Γ : LftCtx} {ins : Bool} {a b : Value} (c : GenChain D Δ Γ .covariant a b)
    (nc : GenChain D Δ Γ .covariant a b)
    (hf : ForgettableT D Δ Γ ins b) (hle : MLe nc.measure c.measure)
    (hnd : nc.nodes.Sublist c.nodes)
    (rec : ForgetRec D Δ (ForgetState.comp₁ c hf, hf.size, c.decl, c.mass)) :
    Option (ForgettableT D Δ Γ ins a) :=
  match GenChain.asMutLoanRightFront? nc with
  | none => none
  | some v => by
      obtain ⟨α, τ', ⟨hb⟩, hsrc, c', hdesc, hnv⟩ := v
      subst hb
      by_cases hins : ins = true
      · exact some (hsrc.mono_inside (fun _ => hins))
      · have hdead : LftDead Γ α := (hf.descMutLoan.2.down).resolve_left hins
        have hkd : Ctx.Le (Γ.kill α) Γ := Ctx.Le.kill_dead hdead
        have hdesc' : Descends (c'.mono hkd).measure nc.measure := by
          rw [GenChain.measure_mono]; exact hdesc
        have hnv' : (c'.mono hkd).nodes.Subperm c.nodes := by
          rw [GenChain.nodes_mono]; exact (hnv.trans hnd).subperm
        exact match rec (c'.mono hkd) hf.descMutLoan.1.1
            (MLt.forget_step_card
              (ForgetState.comp₁_le hnv' hf.descMutLoan.1.2.2.2.subperm)
              hdesc' hle hf.descMutLoan.1.2.2.1) with
          | none => none
          | some r => some r

/-! ## §78 — `Subtype-MutableBorrow`, the `F → GC` splice

The nineteenth rule, and the one that has had no arm since §25.4.
`Forgettable-MutableBorrow`'s first premise is a **subtyping** derivation
`SubtypeT D Δ (Γ.kill β) τ_c τ_p`, so transporting it backwards along a chain of
mutable borrows means *composing* three derivations —

    τ_c  ≤  τ'_c        the chain's current half, at `Γ`
    τ'_c ≤  τ'_p        the carried derivation's own premise, at `Γ.kill β`
    τ'_p ≤  τ_p         the chain's promise half, read backwards, at `Γ`

— all first weakened to `Γ.kill α` (`Ctx.Le.kill_self` for the two chain halves,
`Ctx.Le.kill_le` for the middle, which is what `LftComp Γ .covariant α β` is
*for*).  `Forgettable.ofSubtypeTStep` (`Proofs/Transitivity.lean:180`) performs
exactly this composition at a single element, and it is allowed to call
`Subtype.trans` because it is defined *after* it.  Here the composition is the
three-piece chain and the call is `gc.gcRec` — the `GC` recursion frozen at gate
entry.

⚠ **This is the only `F → GC` edge, and it is the only place the grading is not
free** (§77.5).  The splice must exhibit `MLt (k.comp₁, k.decl, k.mass) gc.X`
for the composed chain `k`, together with the ordinary `Reachable`/`Fresh`/
well-formedness side conditions `ComposeRec` asks of every caller.  None of
those is derivable from the `F` state alone, so the arm **decides them
classically and answers `none` when they fail** — precisely the `Option`
discipline every other arm in this file already follows, and the reason adding
it can take no coverage away.

`k.decl = 0` whenever the three pieces are `base` elements, so the inequality is
`MLt (k.comp₁, 0, k.mass) gc.X` and is discharged outright as soon as the chain
that entered the gate held a block (`gc.X.2.1 > 0`) and `k.comp₁ ≤ gc.X.1`.
That free case is `forgetMutBorrow_fires_of_decl_pos` below. -/

/-! `GenChain.append` lives in `SubtypeTGen.lean` (§114.6): the
`GenChain.Reachable.mutBorrowSplice` constructor names it, and `Reachable` is
upstream of this file. -/

/-- **The splice itself.**  Hands a composed chain back to the frozen `GC`
    recursion, `none` unless the chain meets every side condition `ComposeRec`
    asks of a caller — including the grading's `MLt … gc.X`, which is the whole
    residue of §77.5. -/
noncomputable def FrozenGC.splice? {D : DeclCtx} {Δ : TyVarCtx} {Γ' : LftCtx}
    {x y : Value} (gc : FrozenGC D Δ) (k : GenChain D Δ Γ' .covariant x y) :
    Option (SubtypeT D Δ Γ' x y) :=
  @dite _
    (k.Reachable ∧ k.Fresh ∧ x.WellFormed D Δ ∧ y.WellFormed D Δ ∧
      MLt (k.comp₁, k.decl, k.mass) gc.X)
    (Classical.propDecidable _)
    (fun hok =>
      some (gc.gcRec k hok.1 hok.2.1 hok.2.2.1 hok.2.2.2.1 hok.2.2.2.2).out_cov)
    (fun _ => none)

/-- **The mutable-borrow case — the `F → GC` splice.**  `none` when the chain is
    not a chain of structural mutable borrows, when the current half's transport
    fails, or when the spliced chain does not meet `ComposeRec`'s side
    conditions (§78).

    Both readings of the carried derivation are served:
    `Forgettable-MutableBorrow-Endable` needs no forgettability of the current
    type and so makes **no** recursive `forgetBack` call at all, while
    `Forgettable-MutableBorrow` descends the current half exactly as `forgetBox`
    does — the derivation's own strict size drop, `ForgetState.comp₁` bounded by
    the two `Sublist`s. -/
noncomputable def forgetMutBorrow {D : DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx}
    {ins : Bool} {a b : Value} (c : GenChain D Δ Γ .covariant a b)
    (nc : GenChain D Δ Γ .covariant a b)
    (hf : ForgettableT D Δ Γ ins b) (hle : MLe nc.measure c.measure)
    (hnd : nc.nodes.Sublist c.nodes) (gc : FrozenGC D Δ)
    (rec : ForgetRec D Δ (ForgetState.comp₁ c hf, hf.size, c.decl, c.mass)) :
    Option (ForgettableT D Δ Γ ins a) :=
  match GenChain.asMutBorrowBlkF? nc with
  | none => none
  | some v => by
      obtain ⟨α, τ_p, τ_c, β, τ'_p, τ'_c, ⟨ha⟩, ⟨hb⟩, ⟨hlc⟩, pc, ccw⟩ := v
      subst hb
      have hkα : Ctx.Le Γ (Γ.kill α) := Ctx.Le.kill_self Γ α
      have hkβ : Ctx.Le (Γ.kill β) (Γ.kill α) :=
        Ctx.Le.kill_le (show LftLe Γ β α from hlc)
      have hpr : GenChain D Δ (Γ.kill α) .covariant τ'_p τ_p :=
        (pc.reverse).mono hkα
      have hcr : GenChain D Δ (Γ.kill α) .covariant τ_c τ'_c := ccw.1.mono hkα
      exact match hf.descMutBorrow with
        | .inr hend =>
            match gc.splice?
                (ccw.1.append (.cons (Gen.base (.covariant hend.1))
                  pc.reverse)) with
            | none => none
            | some hsub => some (ForgettableT.mutBorrowEndable ha hsub)
        | .inl hmb =>
            match rec ccw.1 hmb.2.1
                (MLt.forget_step_card_nodes
                  (ForgetState.comp₁_le (ccw.2.trans hnd).subperm
                    hmb.2.2.2.2.subperm)
                  hmb.2.2.2.1) with
            | none => none
            | some hcur =>
                match gc.splice?
                    (hcr.append (.cons (Gen.base (.covariant (hmb.1.1.mono hkβ)))
                      hpr)) with
                | none => none
                | some hsub => some (ForgettableT.mutBorrow ha hsub hcur)

/-! ### §78.2 — the splice's free case, and that the arm is not vacuous

§77.5 identifies the whole residue of the grading as one inequality,
`MLt (k.comp₁, k.decl, k.mass) gc.X`, and names its free case: the spliced chain
is `MLt`-below the frozen entry triple **outright** as soon as the entry chain
held a block, i.e. as soon as `gc.X.2.1` — the entry chain's `GenChain.decl` —
strictly exceeds the spliced chain's own.  That is not a hypothesis about the
`F` phase at all; it is a statement about the chain that entered the gate, and
it is arithmetic once `comp₁` is bounded. -/

/-- **The splice's free case.**  `MLt` is lexicographic, so a `comp₁` bound plus
    a strict `decl` drop is the whole inequality — no `mass` comparison, and
    hence nothing about how far `forgetStructFront` grew the `F` chain.  When
    the three spliced pieces are `Gen.base` elements the left `decl` is `0`, and
    the hypothesis is exactly "the chain that entered the gate held a block". -/
theorem FrozenGC.splice_free_of_decl_lt {D : DeclCtx} {Δ : TyVarCtx}
    {Γ' : LftCtx} {x y : Value} (gc : FrozenGC D Δ)
    (k : GenChain D Δ Γ' .covariant x y) (hc : k.comp₁ ≤ gc.X.1)
    (hd : k.decl < gc.X.2.1) : MLt (k.comp₁, k.decl, k.mass) gc.X := by
  simp only [MLt]
  omega

/-- **The splice fires exactly when its side conditions hold** — so the arm is
    not vacuous, and the classical guard hides nothing. -/
theorem FrozenGC.splice?_isSome {D : DeclCtx} {Δ : TyVarCtx} {Γ' : LftCtx}
    {x y : Value} (gc : FrozenGC D Δ) (k : GenChain D Δ Γ' .covariant x y)
    (hok : k.Reachable ∧ k.Fresh ∧ x.WellFormed D Δ ∧ y.WellFormed D Δ ∧
      MLt (k.comp₁, k.decl, k.mass) gc.X) : (gc.splice? k).isSome = true := by
  simp only [FrozenGC.splice?]
  rw [dif_pos hok]
  rfl

/-- …and declines exactly when they fail. -/
theorem FrozenGC.splice?_eq_none {D : DeclCtx} {Δ : TyVarCtx} {Γ' : LftCtx}
    {x y : Value} (gc : FrozenGC D Δ) (k : GenChain D Δ Γ' .covariant x y)
    (hno : ¬ (k.Reachable ∧ k.Fresh ∧ x.WellFormed D Δ ∧ y.WellFormed D Δ ∧
      MLt (k.comp₁, k.decl, k.mass) gc.X)) : gc.splice? k = none := by
  simp only [FrozenGC.splice?]
  rw [dif_neg hno]

/-- **The front-gate case (§65.1).**  The chain's **first** element is itself one
    of the three bare-forgettability rules — `Subtype-Bot`,
    `-MutableBorrow-Dead-Right` or `-SharedBorrow-Dead-Right`.

    Those rules state their premise about their *own* left value, which is the
    **chain's** left value, so the answer the transport is looking for is already
    in the chain: `Gen.asForgetGate?` reads it off the head and nothing has to be
    crossed at all.  The carried derivation `hf` is not consulted, there is no
    recursive call, and therefore no measure obligation — this is the one arm
    that is free.

    The premise is stated at `inside = false`, the strongest flag, so
    `ForgettableT.mono_inside` weakens it to whatever flag was asked for. -/
noncomputable def forgetFront {D : DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx}
    {ins : Bool} {a b : Value} :
    GenChain D Δ Γ .covariant a b → Option (ForgettableT D Δ Γ ins a)
  | .single g =>
      match g.asForgetGate? with
      | none => none
      | some v => some (v.2.mono_inside (by simp))
  | .cons g _ =>
      match g.asForgetGate? with
      | none => none
      | some v => some (v.2.mono_inside (by simp))

/-- **The dispatch**, shared by the two branches of normalisation: try each
    structural descent in turn. -/
noncomputable def forgetDispatch {D : DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx}
    {ins : Bool} {a b : Value} (c : GenChain D Δ Γ .covariant a b)
    (nc : GenChain D Δ Γ .covariant a b) (hnr : nc.NoRefl)
    (hf : ForgettableT D Δ Γ ins b) (hle : MLe nc.measure c.measure)
    (hnd : nc.nodes.Sublist c.nodes) (gc : FrozenGC D Δ)
    (rec : ForgetRec D Δ (ForgetState.comp₁ c hf, hf.size, c.decl, c.mass)) :
    Option (ForgettableT D Δ Γ ins a) :=
  match forgetFront (ins := ins) nc with
  | some r => some r
  | none =>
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
  | none =>
  match forgetMutBorrow c nc hf hle hnd gc rec with
  | some r => some r
  | none =>
  match forgetMutLoanDeadLeft c nc hf hle hnd rec with
  | some r => some r
  | none =>
  match forgetShrLoanDeadLeft c nc hf hle hnd rec with
  | some r => some r
  | none =>
  match forgetMutLoanRightFront c nc hf hle hnd rec with
  | some r => some r
  | none =>
  match forgetAdt c nc hf hle hnd rec with
  | some r => some r
  | none =>
  match forgetStructFront c nc hf hle hnd rec with
  | some r => some r
  | none => forgetUnfoldFront c nc hf hle hnd rec

/-! ### §65.10 — the front-gate arm fires, machine-checked

Two `isSome` facts, in the shape §64.3 used for row 3: the arm sees the shape,
and the dispatch it sits in front of sees it too.  Both hold for **any** tail —
the front gate is a head match, so nothing about the rest of the chain, and
nothing about the carried derivation, can take it away. -/

/-- **The front-gate arm fires on any chain whose head is a gated rule.** -/
theorem forgetFront_isSome_of_head {D : DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx}
    {ins : Bool} {a m b : Value} (g : Gen D Δ Γ .covariant a m)
    (t : GenChain D Δ Γ .covariant m b) (hg : g.asForgetGate?.isSome = true) :
    (forgetFront (ins := ins) (GenChain.cons g t)).isSome = true := by
  simp only [forgetFront]
  cases hc : g.asForgetGate? with
  | none => rw [hc] at hg; exact absurd hg (by simp)
  | some _ => rfl

/-- …and so does the dispatch, since the arm is tried first. -/
theorem forgetDispatch_isSome_of_front {D : DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx}
    {ins : Bool} {a b : Value} (c : GenChain D Δ Γ .covariant a b)
    (nc : GenChain D Δ Γ .covariant a b) (hnr : nc.NoRefl)
    (hf : ForgettableT D Δ Γ ins b) (hle : MLe nc.measure c.measure)
    (hnd : nc.nodes.Sublist c.nodes) (gc : FrozenGC D Δ)
    (rec : ForgetRec D Δ (ForgetState.comp₁ c hf, hf.size, c.decl, c.mass))
    (hfr : (forgetFront (ins := ins) nc).isSome = true) :
    (forgetDispatch c nc hnr hf hle hnd gc rec).isSome = true := by
  simp only [forgetDispatch]
  cases hc : forgetFront (ins := ins) nc with
  | none => rw [hc] at hfr; exact absurd hfr (by simp)
  | some _ => rfl

set_option linter.unusedVariables false in
/-- **Transporting forgettability backwards along a chain**, in fuel form.

    Normalise, then dispatch.  Unlike `composeFuel`, the single-element branch of
    `GenChain.normaliseFull` is *not* a base case — a one-element chain still has
    to be descended — so both branches run the same dispatch; that is why
    `normaliseFull`'s `.inl` reports an `MLe` **and a node `Sublist`** on the
    singleton chain rather than a bare `npromoAt` bound.  A reflexivity element
    *is* a base case: the two ends coincide and the derivation transports by
    `▸`.

    The fuel is the state's measure, reordered as §75.3 specifies:
    `ForgetState.comp₁`, the card of the node set the chain and the carried
    derivation hold between them; then the **carried derivation's size**; then
    the chain's declared types and its mass. -/
noncomputable def forgetBackFuel (n₁ n₂ n₃ n₄ : Nat) {D : DeclCtx} {Δ : TyVarCtx}
    {Γ : LftCtx} {ins : Bool} {a b : Value}
    (c : GenChain D Δ Γ .covariant a b) (hf : ForgettableT D Δ Γ ins b)
    (gc : FrozenGC D Δ)
    (h₁ : ForgetState.comp₁ c hf ≤ n₁) (h₂ : hf.size ≤ n₂) (h₃ : c.decl ≤ n₃)
    (h₄ : c.mass ≤ n₄) :
    Option (ForgettableT D Δ Γ ins a) :=
  match forgetShape? (D := D) (Δ := Δ) (Γ := Γ) (ins := ins) a with
  | some r => some r
  | none =>
      match GenChain.normaliseFull (c.decl + 1) c (Nat.lt_succ_self _) with
      | .inl g =>
          match hg : g.1.isRefl? with
          | some hab => some (hab.down ▸ hf)
          | none =>
              forgetDispatch c (GenChain.single g.1) hg hf g.2.1 g.2.2 gc
                (fun c' hf' hlt =>
                  forgetBackFuel (ForgetState.comp₁ c' hf') hf'.size c'.decl
                    c'.mass c' hf' gc
                    (Nat.le_refl _) (Nat.le_refl _) (Nat.le_refl _)
                    (Nat.le_refl _))
      | .inr w =>
          forgetDispatch c w.1 w.2.2.2.1 hf w.2.1 w.2.2.2.2.2.1 gc
            (fun c' hf' hlt =>
              forgetBackFuel (ForgetState.comp₁ c' hf') hf'.size c'.decl
                c'.mass c' hf' gc
                (Nat.le_refl _) (Nat.le_refl _) (Nat.le_refl _)
                (Nat.le_refl _))
termination_by (n₁, n₂, n₃, n₄)
decreasing_by
  · exact forgetFuelLt hlt h₁ h₂ h₃ h₄
  · exact forgetFuelLt hlt h₁ h₂ h₃ h₄

/-- **Transporting forgettability backwards along a chain.**  The fuel is the
    state's own measure, so nothing is lost. -/
noncomputable def forgetBack {D : DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx}
    {ins : Bool} {a b : Value} (c : GenChain D Δ Γ .covariant a b)
    (hf : ForgettableT D Δ Γ ins b) (gc : FrozenGC D Δ) :
    Option (ForgettableT D Δ Γ ins a) :=
  forgetBackFuel (ForgetState.comp₁ c hf) hf.size c.decl c.mass c hf gc
    (Nat.le_refl _) (Nat.le_refl _) (Nat.le_refl _) (Nat.le_refl _)


/-- **The whole chain ends in a forget-back-gated rule.**  Walks to the last
    element, then transports back **one element at a time** — which is what
    avoids needing an empty chain when the gated element is the only one.  Each
    step moves the forgettability by `forgetBack` and re-aims the builder's
    compatibility argument through `GenChain.compat` on that one element. -/
noncomputable def GenChain.forgetGateBack? {D : DeclCtx} {Δ : TyVarCtx}
    {Γ : LftCtx} (hD : D.WellFormed) (gc : FrozenGC D Δ) :
    {a b : Value} → (c : GenChain D Δ Γ .covariant a b) → a.WellFormed D Δ →
    Option ((({x : Value} → ForgettableT D Δ Γ false x → Compat D x a →
        SubtypeVT D Δ Γ .covariant x b)) ×' ForgettableT D Δ Γ false a)
  | _, _, .single g, _ => g.asForgetGate?
  | _, _, .cons g t, hwa =>
      match GenChain.forgetGateBack? hD gc t
          ((Subtype.wellFormed_compat hD g.denote.out_cov.toProp).1.mp hwa) with
      | none => none
      | some v =>
          match forgetBack (GenChain.single g) v.2 gc with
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
    the chain's left end.**  `none` when no element is the rule, or when
    `forgetBack` cannot cross some front element.

    ⚠ Since §64 this matches `GenChain.asMutLoanRight?`'s second alternative
    (row 3): if the tail holds no gate but the **head** is one, the premise is
    already at the chain's left end and there is nothing to cross — the elements
    *after* the gate are irrelevant to forgettability, so the trailing
    `Subtype-MutableLoan` comparisons the row-3 view absorbs cost nothing here. -/
noncomputable def GenChain.mutLoanRightForget? {D : DeclCtx} {Δ : TyVarCtx}
    {Γ : LftCtx} (gc : FrozenGC D Δ) :
    {a b : Value} → (c : GenChain D Δ Γ .covariant a b) →
    Option (ForgettableT D Δ Γ true a)
  | _, _, .single g =>
      match g.asMutLoanRightLast? with
      | none => none
      | some w => some w.2.2.2.2.1
  | _, _, .cons g t =>
      match GenChain.mutLoanRightForget? gc t with
      | some hfm => forgetBack (GenChain.single g) hfm gc
      | none =>
          match g.asMutLoanRightLast? with
          | none => none
          | some w => some w.2.2.2.2.1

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
    {Γ : LftCtx} (hD : D.WellFormed) (gc : FrozenGC D Δ) :
    {a b : Value} → (c : GenChain D Δ Γ .contravariant a b) → b.WellFormed D Δ →
    Option ((({x : Value} → ForgettableT D Δ Γ false x → Compat D x b →
        SubtypeVT D Δ Γ .contravariant a x)) ×' ForgettableT D Δ Γ false b)
  | _, _, .single g, _ => g.asForgetGateFirst?
  | _, _, .cons g t, hwb =>
      match g.asForgetGateFirst? with
      | none => none
      | some v =>
          match forgetBack t.reverse v.2 gc with
          | none => none
          | some hfb =>
              some ⟨fun {_} hfx hcx =>
                v.1 hfx (Compat.trans hcx (GenChain.compat hD t.reverse hwb)),
                hfb⟩

/-- **The contravariant chain begins with `Subtype-MutableLoan-Right`: its
    forgettability premise, moved to the chain's right end** (§69.6, residue R1).

    Exactly `GenChain.forgetGateFront?`'s shape, and for exactly the same reason:
    the rule's `ForgettableT` premise sits at the *head element's* right end `m`,
    and the composite needs it at the chain's right end `b`.  The tail runs
    `m → b` at `contravariant`, so `t.reverse` is the covariant chain `b → m`
    that `forgetBack` takes.  **Not recursive** — the gate is at the head. -/
noncomputable def GenChain.mutLoanRightForgetFront? {D : DeclCtx} {Δ : TyVarCtx}
    {Γ : LftCtx} (gc : FrozenGC D Δ) :
    {a b : Value} → (c : GenChain D Δ Γ .contravariant a b) →
    Option (ForgettableT D Δ Γ true b)
  | _, _, .single g =>
      match g.asMutLoanRightFirst? with
      | none => none
      | some w => some w.2.2.2.2.1
  | _, _, .cons g t =>
      match g.asMutLoanRightFirst? with
      | none => GenChain.mutLoanRightForgetFront? gc t
      | some w => forgetBack t.reverse w.2.2.2.2.1 gc

/-! ## §64 — Row 2, part two: **a `Subtype-Bot` contributes no obstruction**

§63.10.3(2) listed "`Subtype-Bot` … at a loan shape" as newly identified and
unanalysed, with the note *"no view reads it"*.  ⚠ **Retracted.**
`SubtypeVT.asForgetGate?`'s **first** case is `Subtype-Bot`, so a chain whose
last element is `Subtype-Bot` is exactly what `composeForgetGate` handles.

`Step/Loans.lean` supplies the other half: `SubtypeT.botSucc_of_bot_left`
enumerates the seven rules that admit a `⊥` left endpoint.  Composing the two
gives the row-2 result below — **every** element that may follow a
`Subtype-Bot`, once `Subtype-Refl` is removed by `NoRefl`, is read by one of
four element views.

Two of those four (`asMutLoanSameLast?`, `asShrLoanRightLast?`) lift over `cons`
**unconditionally**, so if such an element is *last* the whole chain is covered
with no side condition whatever.  The other two (`asForgetGate?`,
`asMutLoanRightLast?`) lift only as far as `forgetBack` will carry them across
the front — which is row 4, and **not a new obstruction**.

So row 2 does not add an obstruction of its own: it collapses into row 4. -/

/-- A `Subtype-Refl` element is recognised as one. -/
theorem Gen.isRefl?_refl {D : DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx}
    {a τ : Value} (he : a = τ) :
    (Gen.base (D := D) (Δ := Δ) (Γ := Γ) (p := .covariant)
      (.covariant (.refl he))).isRefl? = some ⟨he⟩ := rfl

/-- **`Subtype-Bot` IS a forget-back gate.**  ⚠ Not `rfl`: `asForgetGate?`
    `subst`s `hv`. -/
theorem Gen.asForgetGate?_isSome_bot {D : DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx}
    {a b τ τ_b : Value} (hv : a = τ) (hv' : b = .bot τ_b)
    (hf : ForgettableT D Δ Γ false τ) (hc : Compat D τ_b τ) :
    (Gen.asForgetGate? (Gen.base (Γ := Γ) (p := .covariant)
      (.covariant (.bot hv hv' hf hc)))).isSome = true := by
  subst hv; rfl

/-- **`Subtype-MutableBorrow-Dead-Right` is one too.** -/
theorem Gen.asForgetGate?_isSome_mutBorrowDeadRight {D : DeclCtx}
    {Δ : TyVarCtx} {Γ : LftCtx} {a b : Value} {α : Option Lifetime}
    {τ_p τ_c : Value} (hv' : b = .mutBorrow α τ_p τ_c) (hd : LftDead Γ α)
    (hf : ForgettableT D Δ Γ false a) (hpc : Compat D τ_p τ_c)
    (hc : Compat D a (.mutBorrow α τ_p τ_c)) :
    (Gen.asForgetGate? (Gen.base (Γ := Γ) (p := .covariant)
      (.covariant (.mutBorrowDeadRight hv' hd hf hpc hc)))).isSome = true := rfl

/-- **…and `Subtype-SharedBorrow-Dead-Right`.** -/
theorem Gen.asForgetGate?_isSome_shrBorrowDeadRight {D : DeclCtx}
    {Δ : TyVarCtx} {Γ : LftCtx} {a b : Value} {α : Option Lifetime} {τ : Value}
    (hv' : b = .shrBorrow α τ) (hd : LftDead Γ α)
    (hf : ForgettableT D Δ Γ false a) (hc : Compat D a (.shrBorrow α τ)) :
    (Gen.asForgetGate? (Gen.base (Γ := Γ) (p := .covariant)
      (.covariant (.shrBorrowDeadRight hv' hd hf hc)))).isSome = true := rfl

/-- **Row 2, the element half.**  A non-reflexivity element that may follow a
    `Subtype-Bot` is read by one of the four end-reading views: it is a
    forget-back gate, the gated loan introduction, or one of the two ungated
    loan introductions.

    Nothing here is a *new* obstruction: `asMutLoanSameLast?` and
    `asShrLoanRightLast?` lift to the chain unconditionally
    (`GenChain.asMutLoanSame?_isSome_cons`, `…asShrLoanRight?_isSome_cons`),
    and the remaining two are the row-4 `forgetBack` question. -/
theorem Gen.botSucc_view {D : DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx}
    {p : Variance} {a b : Value} (g : Gen D Δ Γ p a b) (hg : g.BotSucc)
    (hnr : g.isRefl? = none) :
    g.asForgetGate?.isSome = true ∨ g.asMutLoanRightLast?.isSome = true ∨
      g.asMutLoanSameLast?.isSome = true ∨
      g.asShrLoanRightLast?.isSome = true := by
  cases g with
  | subst _ _ _ _ _ _ _ _ _ _ _ _ _ => exact False.elim hg
  | declSub _ _ _ _ _ _ _ _ _ _ _ _ _ => exact False.elim hg
  | flip _ => exact False.elim hg
  | both _ _ => exact False.elim hg
  | base hg₀ =>
      cases hg₀ with
      | contravariant _ => exact False.elim hg
      | invariant _ _ => exact False.elim hg
      | covariant g₁ =>
          cases g₁ with
          | refl he =>
              rw [Gen.isRefl?_refl he] at hnr
              exact absurd hnr (by simp)
          | bot hv hv' hf hc =>
              exact Or.inl (Gen.asForgetGate?_isSome_bot hv hv' hf hc)
          | mutBorrowDeadRight hv' hd hf hpc hc =>
              exact Or.inl
                (Gen.asForgetGate?_isSome_mutBorrowDeadRight hv' hd hf hpc hc)
          | shrBorrowDeadRight hv' hd hf hc =>
              exact Or.inl
                (Gen.asForgetGate?_isSome_shrBorrowDeadRight hv' hd hf hc)
          | mutLoanRight hv hv' hsub hfrg =>
              exact Or.inr (Or.inl
                (Gen.asMutLoanRightLast?_isSome_mutLoanRight hv hv' hsub hfrg))
          | mutLoanSame hv hv' hin =>
              exact Or.inr (Or.inr (Or.inl
                (Gen.asMutLoanSameLast?_isSome_mutLoanSame hv hv' hin)))
          | shrLoanRight hv hv' hin =>
              exact Or.inr (Or.inr (Or.inr
                (Gen.asShrLoanRightLast?_isSome_shrLoanRight hv hv' hin)))
          | _ => exact False.elim hg

/-! ## §64 — Row 3, the coverage evidence

`GenChain.asMutLoanRight?`'s new alternative and `mutLoanRightForget?`'s new
fallback are *shown* to fire on the smallest instance of the row-3 shape — a
`Subtype-MutableLoan-Right` immediately followed by a `Subtype-MutableLoan`
comparison — rather than asserted to.  This is the shape §63.10.3(3) named as the
residue, and `composeMutLoanRight` needs **both** halves, so both are checked. -/

/-- **The gate followed by a comparison is seen by the `GC` half.** -/
theorem GenChain.asMutLoanRight?_isSome_gateThenCompare {D : DeclCtx}
    {Δ : TyVarCtx} {Γ : LftCtx} {a τ' τ'' : Value} {α β : Option Lifetime}
    (hsub : SubtypeT D Δ (Γ.kill α) a τ') (hfrg : ForgettableT D Δ Γ true a)
    (hle : LftLe Γ α β) (hin : SubtypeT D Δ Γ τ' τ'') :
    (GenChain.asMutLoanRight? (D := D) (Δ := Δ) (Γ := Γ) (p := .covariant)
      (.cons (Gen.base (.covariant
          (SubtypeT.mutLoanRight (v₀ := a) (v₁ := .mutLoan α τ') rfl rfl hsub
            hfrg)))
        (.single (Gen.base (.covariant
          (SubtypeT.mutLoan (v₀ := .mutLoan α τ') (v₁ := .mutLoan β τ'') rfl rfl
            hle hin)))))).isSome = true := rfl

/-- **…and by the forgettability half.**  The gate is the chain's *first*
    element, so `forgetBack` has nothing to cross — which is exactly why the row
    closes without touching row 4. -/
theorem GenChain.mutLoanRightForget?_isSome_gateThenCompare {D : DeclCtx}
    {Δ : TyVarCtx} {Γ : LftCtx} {a τ' τ'' : Value} {α β : Option Lifetime}
    (hsub : SubtypeT D Δ (Γ.kill α) a τ') (hfrg : ForgettableT D Δ Γ true a)
    (hle : LftLe Γ α β) (hin : SubtypeT D Δ Γ τ' τ'') (gc : FrozenGC D Δ) :
    (GenChain.mutLoanRightForget? (D := D) (Δ := Δ) (Γ := Γ) gc
      (.cons (Gen.base (.covariant
          (SubtypeT.mutLoanRight (v₀ := a) (v₁ := .mutLoan α τ') rfl rfl hsub
            hfrg)))
        (.single (Gen.base (.covariant
          (SubtypeT.mutLoan (v₀ := .mutLoan α τ') (v₁ := .mutLoan β τ'') rfl rfl
            hle hin)))))).isSome = true := rfl

/-- **The row-3 shape was genuinely in the fallback.**  Every *other* chain view
    declines it: the structural chain view rejects the gate, and the introduction
    and elimination views read the wrong end.  The segment scan has no rewrite
    for the pair either — `SubtypeT.pairRewrite?` pairs
    `Subtype-MutableLoan-Right` only with `-Dead-Left` (§62.2 row 4), so
    `Gen.pairStep?` declines.  Same discipline as `Scratch/LoanGap.lean`'s
    `the_gap`.

    ⚠ `GenChain.asLoanCancel?` itself is *not* stated here: it also consults
    `Gen.pairContract?`, whose guard is a classical `dite` on `D.WellFormed`, so
    it does not reduce without that hypothesis.  `Gen.pairStep? = none` is the
    substantive half — `pairContract?` only ever fires on the two borrow-mirror
    pairs (§63.3), neither of which is this one. -/
theorem GenChain.gateThenCompare_was_uncovered {D : DeclCtx} {Δ : TyVarCtx}
    {Γ : LftCtx} {a τ' τ'' : Value} {α β : Option Lifetime}
    (hsub : SubtypeT D Δ (Γ.kill α) a τ') (hfrg : ForgettableT D Δ Γ true a)
    (hle : LftLe Γ α β) (hin : SubtypeT D Δ Γ τ' τ'') :
    letI g : Gen D Δ Γ .covariant a (.mutLoan α τ') :=
      Gen.base (.covariant
        (SubtypeT.mutLoanRight (v₀ := a) (v₁ := .mutLoan α τ') rfl rfl hsub
          hfrg))
    letI h : Gen D Δ Γ .covariant (.mutLoan α τ') (.mutLoan β τ'') :=
      Gen.base (.covariant
        (SubtypeT.mutLoan (v₀ := .mutLoan α τ') (v₁ := .mutLoan β τ'') rfl rfl
          hle hin))
    (GenChain.cons g (GenChain.single h)).asMutLoan? = none ∧
      (GenChain.cons g (GenChain.single h)).asMutLoanSame? = none ∧
      (GenChain.cons g (GenChain.single h)).asMutLoanDeadLeft? = none ∧
      g.pairStep? h = none :=
  ⟨rfl, rfl, rfl, rfl⟩

end BorrowCheck.BC
