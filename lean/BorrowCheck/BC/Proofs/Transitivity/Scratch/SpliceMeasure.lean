/-
  BorrowCheck.BC.Proofs.Transitivity.Scratch.SpliceMeasure —
  **a scratch experiment, not part of the construction.**

  §76 of `reports/report-nodes-gate-agent.md`.  §75.9 states what
  `Subtype-MutableBorrow` — the last rule of the nineteen with no `forgetBack`
  arm — is missing, as:

  > So `Subtype-MutableBorrow` needs an **output bound on `forgetBack`** … the
  > exact mirror of the input/output problem §67 diagnosed on the `GC` side.

  This module tests that statement, and it is **under-stated in two independent
  ways**.

  **(1) An output `nodes` bound is not enough; an output `size` bound is needed
  too.**  §75.9 diagnoses the failing edge as `GC → F` and locates it in the
  *first* component (`comp₁` cannot drop).  That is right as far as it goes, but
  it is not where the step dies.  Under the measure §75.5 actually landed —

      Ψ(F (c, hf)) = (ForgetState.comp₁ c hf, hf.size, c.decl, c.mass)

  — the `GC` state has to supply a **second** component too, and whatever it
  supplies has to dominate `hf.size` for the gate premise the walk hands down.
  §2 below shows that with the obvious padding (`0`, i.e. "a `GC` state carries
  no forgettability derivation") the step is `FLt`-**false** as soon as `comp₁`
  ties — and §1 shows `hf.size` is *never* `0`, so the failure is unconditional
  on the derivation and depends only on the node tie, which §3 exhibits.

  **(2) The obstruction is a three-way conflict over one measure position, and
  §75 itself created the third side of it.**  Putting the two refutations
  together:

  * `Scratch/StructArmNodes.lean` §3 (`MLt_fails_of_tie`, §75.2): with
    `ForgettableT.size` **below** `GenChain.decl` — the pre-§75 reading — the
    `F`-side block birth that `forgetStructFront` performs is `MLt`-false.
  * §2/§4 here: with `ForgettableT.size` **above** `GenChain.decl` — the §75.3
    reading — the `GC → F` gate step is `FLt`-false.

  So `ForgettableT.size` has to sit above `GenChain.decl` and below it.  §5
  states the exact way out, as a single named obligation `ForgetOutputBound`, and
  §6 **proves the reduction**: granting that obligation, the gate step is ordered
  by the *pre-§75* three-component measure.  That turns row 4's last rule from
  "needs an output bound" into one precisely-stated lemma about `forgetBack`
  plus one decision about which measure the `F` side runs on.

  ⚠ `ForgetOutputBound` is **not** proved here, and nothing here claims it.  Its
  `size` half is the hard half: `forgetStructFront` recurses on a `Gen.subst`
  block whose mass is the declared field type's occurrence weight, not the
  chain's, so the naive bound `hf'.size ≤ c.mass + hf.size` is exactly the
  statement that has to be checked and is *not* checked here.

  No `sorry`, no `axiom`, no `all_goals`, no `<;>`.
-/
import BorrowCheck.BC.Proofs.Transitivity.ForgetBack

namespace BorrowCheck.BC
namespace SpliceMeasure

variable {D : DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx}

/-! ## §1 — a `ForgettableT` is never of size zero

Every one of the twelve rules charges itself `1`, so the second component of the
§75.3 measure is **strictly positive** at every `F` state.  That is what makes
§2's refutation unconditional: a `GC` state padded with `0` there can never be
above an `F` state, however small the derivation it hands down. -/

theorem ForgettableT.size_pos {ins : Bool} {v : Value}
    (hf : ForgettableT D Δ Γ ins v) : 0 < hf.size := by
  cases hf with
  | var _ _ _ => simp only [ForgettableT.size]; omega
  | box _ _ => simp only [ForgettableT.size]; omega
  | tuple _ _ => simp only [ForgettableT.size]; omega
  | lit _ => simp only [ForgettableT.size]; omega
  | mutBorrow _ _ _ => simp only [ForgettableT.size]; omega
  | mutBorrowEndable _ _ => simp only [ForgettableT.size]; omega
  | shrBorrow _ => simp only [ForgettableT.size]; omega
  | mutLoan _ _ _ => simp only [ForgettableT.size]; omega
  | shrLoan _ _ _ => simp only [ForgettableT.size]; omega
  | adt _ _ _ _ _ _ _ => simp only [ForgettableT.size]; omega
  | cons _ _ _ _ _ _ => simp only [ForgettableT.size]; omega
  | struct _ _ _ _ _ _ => simp only [ForgettableT.size]; omega
  | bot _ => simp only [ForgettableT.size]; omega

/-! ## §2 — the `GC → F` step is `FLt`-false once `comp₁` ties

The mirror of `StructArmNodes.MLt_fails_of_tie`, one component earlier.  A `GC`
state holds no forgettability derivation, so the only honest padding of
`GenChain.measure` into the four components `FLt` compares is `0` in the slot
§75.3 gave to `ForgettableT.size`.  Then the step needs `comp₁` to drop
**strictly**, and §75.2 already machine-checks that it cannot at the arm that
matters. -/

/-- **The refutation, arithmetically.**  A component that rises from `0` cannot
    be paid for by anything later in the order. -/
theorem FLt_fails_of_size_rise {k s d d' m m' : Nat} (hs : 0 < s) :
    ¬ FLt (k, s, d, m) (k, 0, d', m') := by
  simp only [FLt, MLt]
  omega

/-- **…and it is unconditional on the derivation.**  Combining §1: *every* `F`
    state whose `comp₁` ties with the `GC` state that spawned it is unordered
    against it, whatever the two chains' `decl` and `mass` are. -/
theorem gateStep_FLt_false {ins : Bool} {a b : Value}
    (c : GenChain D Δ Γ .covariant a b) (hf : ForgettableT D Δ Γ ins b)
    {d' m' : Nat} :
    ¬ FLt (ForgetState.comp₁ c hf, hf.size, c.decl, c.mass)
        (ForgetState.comp₁ c hf, 0, d', m') :=
  FLt_fails_of_size_rise (ForgettableT.size_pos hf)

/-! ## §3 — and the tie is real: `comp₁` does tie at a gate

`GenChain.forgetGateBack?` walks to the chain's last element, reads its
forgettability premise there, and hands `forgetBack` the chain's **head** as a
one-element chain.  Both halves of the resulting `F` state are therefore inside
the `GC` state's own node list, so `ForgetState.comp₁` is bounded by the chain's
`comp₁` — and on a chain that holds no ADT-unfolding node at all the bound is an
**equation**.  That is not an exotic configuration: it is every chain of loans,
borrows, boxes and tuples, i.e. exactly the chains in front of a gate that row 4
is about. -/

/-- **The bound**: neither half of the `F` state the gate walk builds can leave
    the `GC` state's node list. -/
theorem gateStep_comp₁_le {ins : Bool} {a m b : Value}
    (g : Gen D Δ Γ .covariant a m) (t : GenChain D Δ Γ .covariant m b)
    (hf : ForgettableT D Δ Γ ins m)
    (hd : hf.nodes.Subperm (GenChain.cons g t).nodes) :
    ForgetState.comp₁ (GenChain.single g) hf ≤ (GenChain.cons g t).comp₁ := by
  refine DerivSkel.card_le_card_of_subset ?_
  intro x hx
  simp only [ForgetState.nodes, GenChain.nodes] at hx
  rcases List.mem_append.mp hx with hx' | hx'
  · simp only [GenChain.nodes]
    exact List.mem_append_left _ hx'
  · exact hd.subset hx'

/-- **The tie, exhibited.**  On a nodeless chain the bound above is an equation,
    so §2 applies verbatim and the gate step is unordered. -/
theorem gateStep_comp₁_ties {ins : Bool} {a m b : Value}
    (g : Gen D Δ Γ .covariant a m) (t : GenChain D Δ Γ .covariant m b)
    (hf : ForgettableT D Δ Γ ins m)
    (hc : (GenChain.cons g t).nodes = []) (hn : hf.nodes = []) :
    ForgetState.comp₁ (GenChain.single g) hf = (GenChain.cons g t).comp₁ := by
  have hg : (GenChain.single g).nodes = [] := by
    have h0 : g.nodes ++ t.nodes = [] := hc
    simp only [List.append_eq_nil_iff] at h0
    show g.nodes = []
    exact h0.1
  simp only [ForgetState.comp₁, ForgetState.nodes, GenChain.comp₁, hg, hn, hc,
    List.nil_append]

/-! ## §4 — the conflict, stated

`StructArmNodes.MLt_fails_of_tie` (§75.2) and `FLt_fails_of_size_rise` (§2) are
the same shape one component apart, and together they say that no *fixed*
position for `ForgettableT.size` serves both transitions:

| transition | needs `hf.size` … | because |
|---|---|---|
| `F → F` at `forgetStructFront` (§75.6) | **above** `GenChain.decl` | block birth raises `decl` from `0` to `sizeOf σ` while `comp₁` ties (§75.2) |
| `GC → F` at a gate (`forgetGateBack?`) | **below** `GenChain.decl` | the `GC` side has nothing to put in that slot, and `comp₁` ties (§3) |

The way out is *not* a different position: it is to stop the `GC` side having to
name the derivation at all, by paying the gate step out of `mass` — which is
where the pre-§75 measure paid it, and which needs `hf.size` to be *added to*
`c.mass` rather than ranked against `c.decl`. -/

/-- **The pre-§75 reading orders the gate step**, given the mass payment.  This
    is the positive half: with `ForgettableT.size` summed into `mass`, the `GC`
    state needs no second component of its own, so §2's obstruction disappears
    and what is left is an ordinary `MLt` on three components. -/
theorem gateStep_MLt_old {ins : Bool} {a m b : Value}
    (g : Gen D Δ Γ .covariant a m) (t : GenChain D Δ Γ .covariant m b)
    (hf : ForgettableT D Δ Γ ins m)
    (hk : ForgetState.comp₁ (GenChain.single g) hf ≤ (GenChain.cons g t).comp₁)
    (hd : (GenChain.single g).decl ≤ (GenChain.cons g t).decl)
    (hm : (GenChain.single g).mass + hf.size < (GenChain.cons g t).mass) :
    MLt (ForgetState.comp₁ (GenChain.single g) hf,
          (GenChain.single g).decl, (GenChain.single g).mass + hf.size)
        ((GenChain.cons g t).comp₁, (GenChain.cons g t).decl,
          (GenChain.cons g t).mass) :=
  MLt.of_lt₃ hk hd hm

/-- The chain half of `gateStep_MLt_old`'s `hm` is free: dropping the last
    element cannot raise the mass. -/
theorem gateStep_mass_head {p : Variance} {a m b : Value}
    (g : Gen D Δ Γ p a m) (t : GenChain D Δ Γ p m b) :
    (GenChain.single g).mass ≤ (GenChain.cons g t).mass := by
  simp only [GenChain.mass]
  omega

/-! ## §5 — the obligation, named

What `gateStep_MLt_old`'s `hm` needs, and the *only* thing it needs, is a bound
on the size of what `forgetBack` **returns** — because
`GenChain.forgetGateBack?` walks the chain feeding each call the previous call's
output (`ForgetBack.lean`, the `.cons` arm), so after the first step the
derivation handed down is no longer a premise of the chain.

⚠ Note the shape: two conjuncts, and §75.9 names only the first.  The `nodes`
half is what keeps `comp₁` from rising; the `size` half is what pays `hm`.  The
first is plausible by inspection — every arm builds its result from the input's
components — and the second is **not**, because `forgetStructFront` recurses on a
`Gen.subst` block whose mass is the *declared* field type's occurrence weight.
-/

/-- **The output bound `Subtype-MutableBorrow` needs**, as one proposition.
    Stated over `forgetBack` itself so that it can be discharged (or refuted) by
    functional induction on `forgetBackFuel` without touching any signature. -/
def ForgetOutputBound : Prop :=
  ∀ {D : DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx} {ins : Bool} {a b : Value}
    (c : GenChain D Δ Γ .covariant a b) (hf : ForgettableT D Δ Γ ins b)
    (hf' : ForgettableT D Δ Γ ins a) (gc : FrozenGC D Δ),
    forgetBack c hf gc = some hf' →
      hf'.nodes.Subperm (ForgetState.nodes c hf) ∧ hf'.size ≤ c.mass + hf.size

/-! ## §6 — the reduction, proved

Granting `ForgetOutputBound`, the gate walk's step is ordered by the three
component measure: the `nodes` half bounds `comp₁`, and the `size` half turns
`gateStep_MLt_old`'s `hm` into a statement about the chain alone. -/

/-- **The reduction.**  One step of `GenChain.forgetGateBack?`'s walk, ordered —
    conditionally on the named obligation, and on the step's own chain
    arithmetic (`hmass`), which is the ordinary "the element we just crossed had
    positive mass". -/
theorem gateStep_ordered_of_bound (H : ForgetOutputBound)
    {ins : Bool} {a m m' b : Value}
    (g : Gen D Δ Γ .covariant a m) (t : GenChain D Δ Γ .covariant m b)
    (c₀ : GenChain D Δ Γ .covariant m m') (hf₀ : ForgettableT D Δ Γ ins m')
    (hf : ForgettableT D Δ Γ ins m)
    (gc : FrozenGC D Δ) (hstep : forgetBack c₀ hf₀ gc = some hf)
    (hnd : (ForgetState.nodes c₀ hf₀).Subperm (GenChain.cons g t).nodes)
    (hd : (GenChain.single g).decl ≤ (GenChain.cons g t).decl)
    (hmass : (GenChain.single g).mass + (c₀.mass + hf₀.size)
      < (GenChain.cons g t).mass) :
    MLt (ForgetState.comp₁ (GenChain.single g) hf,
          (GenChain.single g).decl, (GenChain.single g).mass + hf.size)
        ((GenChain.cons g t).comp₁, (GenChain.cons g t).decl,
          (GenChain.cons g t).mass) := by
  have hb := H c₀ hf₀ hf gc hstep
  refine gateStep_MLt_old g t hf (gateStep_comp₁_le g t hf (hb.1.trans hnd)) hd ?_
  have := hb.2
  omega

/-! ## §7 — target 2: `Subtype-Cons-Adt` under `Forgettable-Adt`

The brief says:

> §43 established that `Forgettable-Adt` descends through **type arguments**,
> needing no `FGen` — check whether that finding applies here before building
> `FGen` machinery.

⚠ **It does not apply, and §43.4 already says so.**  §43's finding is about
building `ForgettableT ins (.adt T αs τs)` — a *folded* source, where
`Forgettable-Adt` is available on **both** sides and its premises (type
arguments) line up with `Subtype-Adt`'s premises (type arguments).  At
`Subtype-Cons-Adt` the source is a **constructor value** `.cons T n αs τs υs`,
and `Forgettable-Cons` is the only rule of the twelve that concludes at one; its
premises are the value's **fields**.  So the type-argument route is unavailable
at the *source*, whatever the target offers, and §43.4 lists this exact case as
one of the two that force `FGen`.

But the reason §75.7 gives — "the target's fields are forgettable only through
`TypeDecl.fieldTypes_forgettable`, whose derivation is unbounded in the inputs —
that is what `FGen` exists for" — is **half right, and the half it gets wrong
matters**.  The bridge from a `Forgettable-Adt` target to `Type`-valued
forgettability of the declared field types **already exists**, and §7.1 builds
it in six lines out of `TypeDecl.fieldTypes_forgettable` and
`Forgettable.nonemptyT`.

> ⚠ **So the arm can be *built*.  What it cannot be is *ordered*.**  What `FGen`
> is needed for is not the construction — `Classical.choice` supplies that — but
> the **accounting**: a derivation obtained from `Nonempty.some` carries no
> `size` bound and no `nodes` bound, so neither the first nor the second
> component of the `F` measure can be discharged at the recursive call.

That is the same obstruction as target 1 (§5), in a second disguise: an
**unbounded `ForgettableT` entering the `F` state**.  In target 1 it arrives as
`forgetBack`'s own output along `GenChain.forgetGateBack?`'s walk; here it
arrives out of `Classical.choice`.  Both are one statement short of the same
fix, and neither is short of a construction. -/

/-- **§7.1 — the bridge, reified.**  `TypeDecl.fieldTypes_forgettable`'s
    conclusion, in `Type`.  Takes exactly `Forgettable-Adt`'s own premises (this
    is `ForgettableT.AdtView.adt`'s payload verbatim), and hands back
    forgettability of any instantiated declared field type — which is precisely
    what `Forgettable-Cons` needs at a `Subtype-Cons-Adt` source.

    ⚠ **Note what is absent from the type**: no `size` bound, no `nodes` bound.
    That absence *is* §75.7's obstruction, correctly located. -/
noncomputable def fieldTypesT_forgettable (hD : D.WellFormed) {T : String}
    {C : ForgetClause} {αs : List (Option Lifetime)} {τs : List Value}
    (hmem : D.Mem T) (hC : (D.lookup T).forget = some C)
    (hlen : τs.length = (D.lookup T).typeVars.length)
    (hargs : ∀ v ∈ τs, v.WellFormed D Δ)
    (hlft : AdtLftForgettable D Γ T αs)
    (qs : ∀ j (hj : j < τs.length) (ij : Bool),
      C.vars[j]? = some (some ij) → ForgettableT D Δ Γ ij τs[j])
    (n : Nat) {τ : Value} (hτ : τ ∈ (D.lookup T).fieldTypes n αs τs) :
    ForgettableT D Δ Γ C.inside τ :=
  (TypeDecl.fieldTypes_forgettable hD hmem hC hlen hargs hlft
    (fun j hj ij hij => (qs j hj ij hij).toProp) n hτ).nonemptyT.some

/-- **§7.2 — and it applies to a real `Forgettable-Adt` derivation.**  Reading a
    carried `ForgettableT` at a folded ADT through `ForgettableT.adtView` and
    feeding §7.1 its `.adt` payload: the `Subtype-Cons-Adt` arm's whole missing
    ingredient, `Option`-valued only because the view's other constructor is
    `Forgettable-Struct` (which `forgetUnfoldFront` already serves, §75.7). -/
noncomputable def adtTargetFieldsT (hD : D.WellFormed) {ins : Bool} {T : String}
    {αs : List (Option Lifetime)} {τs : List Value}
    (hmem : D.Mem T) (hargs : ∀ v ∈ τs, v.WellFormed D Δ)
    (hf : ForgettableT D Δ Γ ins (.adt T αs τs)) (n : Nat) :
    Option ((τ : Value) → τ ∈ (D.lookup T).fieldTypes n αs τs →
      ForgettableT D Δ Γ ins τ) :=
  match hf.adtView with
  | .adt _ _ hlenτ hC hins hlft qs _ _ _ =>
      some (fun _ hτ =>
        (fieldTypesT_forgettable hD hmem hC hlenτ.symm hargs hlft qs n hτ).mono_inside
          hins)
  | .struct _ _ _ _ _ _ _ _ _ => none

end SpliceMeasure
end BorrowCheck.BC