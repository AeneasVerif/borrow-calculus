/-
  BorrowCheck.BC.Proofs.Transitivity.SubtypeTMeasure — the termination measure of
  `Subtype.trans`.

  The measure is the lexicographic triple

      comp₁  the number of ADT-unfolding nodes (`Subtype-Adt-Struct`,
             `Subtype-Cons-Adt`) in the derivations the state can still reach;
      comp₂  the sizes of the declared types its symbolic elements carry;
      comp₃  the total size of its real derivations, plus the premise mass
             charged once per occurrence of a type variable.

  `comp₁` never increases: every derivation of every recursive call is a
  sub-derivation of one the caller already held, and the symbolic elements
  (`Gen.subst`, `Gen.declSub`, `FGen.subst`) keep their justifications in `Prop`.
  It strictly decreases at the only two transitions that inflate `comp₂` and
  `comp₃` — entering a substitution block and promoting one through an inner
  declaration — because each consumes an ADT-unfolding node.  `comp₃` orders the
  ordinary structural descents.

  ## Heights are the wrong measure, sizes are right

  `Forgettable-MutableBorrow` composed with `Subtype-MutableBorrow` needs
  `σ_c ≤ τ_c ≤ τ_p ≤ σ_p`, and iterating that turns a chain of length `n` into
  one of length `2n+1` — which looks like a doubling.  It is not: the promise and
  the current premises of one `Subtype-MutableBorrow` node are **disjoint
  subtrees**, so their sizes sum to less than the node they came from
  (`SubtypeT.size_mutBorrow_split`).  Measured by size the chain *shrinks*.

  ## ⚠ `comp₁` is a set, and it is **not defined in this module**

  `comp₁` is the size of the **union** of the node sets, not a sum: a state can
  hold a derivation together with one of its own sub-derivations — handing out a
  premise while the block that owns it survives — and a sum charges it twice.
  §21 of `reports/report-main-subtype-trans-height-bound.md` proves that no sum
  over (premise charge, own charge) can work, whichever way the premise charge is
  defined; §22 and §28.2 explain why the set does.

  ⚠ **That set is encoded, and it lives elsewhere.**  `GenChain.comp₁`
  (`SubtypeTNodes.lean`) is `DerivSkel.card c.nodes`, the number of *distinct*
  ADT-unfolding nodes a chain holds, and it — not anything defined here — is the
  first component of the key the recursion is ordered by (`ComposeRec`,
  `ForgetBack.lean`).  The pairwise-disjoint-roots representation §30 of the
  report proposed was **abandoned**: see "Refuted candidates" at the end of this
  file, and `SubtypeTRoots.lean` for what was built of it.

  What this module provides is everything below that: `size` and `npromo` with
  their `mono` lemmas, the splitting lemmas, the strict decreases at the two ADT
  rules, the per-element counts `Gen.npromo` / `FGen.npromo`, and the orders
  `MLt` / `MLe` / `Descends` that every step is stated in.

  ⚠ `GenChain.measure` **is not the recursion key** — see its own docstring.

  ⚠ `MeasureState`, the older refuted charge-transfer measure, has been
  **removed** (see "Refuted candidates" below); no declaration of that name
  survives.
-/
import BorrowCheck.BC.Proofs.Transitivity.SubtypeTGen

namespace BorrowCheck.BC

/-! ## Sizes of derivations

The number of rule applications, as opposed to `SubtypeT.height`.  Indexed
premises (tuples, ADT arguments, constructor fields) contribute the sum over
their index range, so that *every* premise is counted exactly once — which is
what makes disjoint premises' sizes add up to less than their parent's. -/

mutual

/-- The number of rule applications of a `SubtypeT` derivation. -/
def SubtypeT.size {D : DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx} {a b : Value} :
    SubtypeT D Δ Γ a b → Nat
  | .refl _ => 1
  | .mutBorrow _ _ _ hp hc => 1 + hp.size + hc.size
  | .shrBorrow _ _ _ _ => 1
  | .mutLoan _ _ _ h => 1 + h.size
  | .shrLoan _ _ _ h => 1 + h.size
  | .box _ _ h => 1 + h.size
  | .tuple (τs := τs) _ _ _ hs => 1 + sumUpTo τs.length fun i hi => (hs i hi).size
  | .bot _ _ hf _ => 1 + hf.size
  | .mutBorrowDeadRight _ _ hf _ _ => 1 + hf.size
  | .shrBorrowDeadRight _ _ hf _ => 1 + hf.size
  | .mutLoanDeadLeft _ _ _ h => 1 + h.size
  | .shrLoanDeadLeft _ _ _ h => 1 + h.size
  | .mutLoanRight _ _ h hf => 1 + h.size + hf.size
  | .mutLoanSame _ _ h => 1 + h.size
  | .shrLoanRight _ _ h => 1 + h.size
  | .adt (τs := τs) _ _ _ _ _ hτ => 1 + sumUpTo τs.length fun j hj => (hτ j hj).size
  | .cons (υs := υs) _ _ hadt _ hf =>
      1 + hadt.size + sumUpTo υs.length fun k hk => (hf k hk).size
  | .consAdt (υs := υs) _ _ _ hadt _ _ _ hf =>
      1 + hadt.size + sumUpTo υs.length fun k hk => (hf k hk).size
  | .adtStruct (τf := τf) _ _ _ _ hadt _ _ hf =>
      1 + hadt.size + sumUpTo τf.length fun k hk => (hf k hk).size

/-- The number of rule applications of a `SubtypeVT` derivation. -/
def SubtypeVT.size {D : DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx} {p : Variance}
    {a b : Value} : SubtypeVT D Δ Γ p a b → Nat
  | .covariant h => 1 + h.size
  | .contravariant h => 1 + h.size
  | .invariant h h' => 1 + h.size + h'.size

/-- The number of rule applications of a `ForgettableT` derivation. -/
def ForgettableT.size {D : DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx} {inside : Bool}
    {v : Value} : ForgettableT D Δ Γ inside v → Nat
  | .var _ _ _ => 1
  | .box _ hf => 1 + hf.size
  | .tuple (τs := τs) _ hs => 1 + sumUpTo τs.length fun i hi => (hs i hi).size
  | .lit _ => 1
  | .mutBorrow _ hsub hf => 1 + hsub.size + hf.size
  | .mutBorrowEndable _ hsub => 1 + hsub.size
  | .shrBorrow _ => 1
  | .mutLoan _ hf _ => 1 + hf.size
  | .shrLoan _ hf _ => 1 + hf.size
  | .adt (τs := τs) (C := C) _ _ _ _ _ _ hs =>
      1 + sumUpTo τs.length fun j hj =>
        match hc : C.vars[j]? with
        | some (some inside_j) => (hs j hj inside_j hc).size
        | _ => 0
  | .cons (υs := υs) _ _ _ _ _ hs => 1 + sumUpTo υs.length fun k hk => (hs k hk).size
  | .struct (τf := τf) _ _ _ _ _ hs => 1 + sumUpTo τf.length fun k hk => (hs k hk).size
  | .bot _ => 1

end

/-! ## ADT-unfolding nodes

`Subtype-Adt-Struct` and `Subtype-Cons-Adt` are the only rules that can turn a
real derivation into a *substitution block*: they are where a comparison between
ADT values becomes a comparison between declared field types at two
instantiations.  Counting them is the first component of the termination
measure.

Nothing the construction does creates one.  Every derivation of every recursive
call is a sub-derivation of one the caller already held — including the premises
of a block, which are the type-argument premises of the `Subtype-Adt` node that
created it — and the two symbolic elements (`Gen.declSub`, `FGen.subst`) carry
their justifications in `Prop`, so they contribute nothing.  Entering a block and
promoting one each *consume* such a node, and those are exactly the two
transitions that inflate everything else.

⚠ `npromo` summed over a state's derivations is only an upper bound for the
measure: a state may hold a derivation together with one of its own
sub-derivations — handing out a premise while the block that owns it survives —
and then the sum charges it twice.  The measure is the size of the *union* of the
node sets; see §21 and §22 of
`reports/report-main-subtype-trans-height-bound.md`. -/

mutual

/-- The number of `Subtype-Adt-Struct` and `Subtype-Cons-Adt` nodes. -/
def SubtypeT.npromo {D : DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx} {a b : Value} :
    SubtypeT D Δ Γ a b → Nat
  | .refl _ => 0
  | .mutBorrow _ _ _ hp hc => hp.npromo + hc.npromo
  | .shrBorrow _ _ _ _ => 0
  | .mutLoan _ _ _ h => h.npromo
  | .shrLoan _ _ _ h => h.npromo
  | .box _ _ h => h.npromo
  | .tuple (τs := τs) _ _ _ hs => sumUpTo τs.length fun i hi => (hs i hi).npromo
  | .bot _ _ hf _ => hf.npromo
  | .mutBorrowDeadRight _ _ hf _ _ => hf.npromo
  | .shrBorrowDeadRight _ _ hf _ => hf.npromo
  | .mutLoanDeadLeft _ _ _ h => h.npromo
  | .shrLoanDeadLeft _ _ _ h => h.npromo
  | .mutLoanRight _ _ h hf => h.npromo + hf.npromo
  | .mutLoanSame _ _ h => h.npromo
  | .shrLoanRight _ _ h => h.npromo
  | .adt (τs := τs) _ _ _ _ _ hτ => sumUpTo τs.length fun j hj => (hτ j hj).npromo
  | .cons (υs := υs) _ _ hadt _ hf =>
      hadt.npromo + sumUpTo υs.length fun k hk => (hf k hk).npromo
  | .consAdt (υs := υs) _ _ _ hadt _ _ _ hf =>
      1 + hadt.npromo + sumUpTo υs.length fun k hk => (hf k hk).npromo
  | .adtStruct (τf := τf) _ _ _ _ hadt _ _ hf =>
      1 + hadt.npromo + sumUpTo τf.length fun k hk => (hf k hk).npromo

/-- The number of ADT-unfolding nodes of a `SubtypeVT` derivation. -/
def SubtypeVT.npromo {D : DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx} {p : Variance}
    {a b : Value} : SubtypeVT D Δ Γ p a b → Nat
  | .covariant h => h.npromo
  | .contravariant h => h.npromo
  | .invariant h h' => h.npromo + h'.npromo

/-- The number of ADT-unfolding nodes of a `ForgettableT` derivation.

    A forgettability derivation carries subtyping derivations at its mutable
    borrows, so it can contain them. -/
def ForgettableT.npromo {D : DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx} {inside : Bool}
    {v : Value} : ForgettableT D Δ Γ inside v → Nat
  | .var _ _ _ => 0
  | .box _ hf => hf.npromo
  | .tuple (τs := τs) _ hs => sumUpTo τs.length fun i hi => (hs i hi).npromo
  | .lit _ => 0
  | .mutBorrow _ hsub hf => hsub.npromo + hf.npromo
  | .mutBorrowEndable _ hsub => hsub.npromo
  | .shrBorrow _ => 0
  | .mutLoan _ hf _ => hf.npromo
  | .shrLoan _ hf _ => hf.npromo
  | .adt (τs := τs) (C := C) _ _ _ _ _ _ hs =>
      sumUpTo τs.length fun j hj =>
        match hc : C.vars[j]? with
        | some (some inside_j) => (hs j hj inside_j hc).npromo
        | _ => 0
  | .cons (υs := υs) _ _ _ _ _ hs => sumUpTo υs.length fun k hk => (hs k hk).npromo
  | .struct (τf := τf) _ _ _ _ _ hs => sumUpTo τf.length fun k hk => (hs k hk).npromo
  | .bot _ => 0

end

/-! ## The birth stamp: the entry stamping

`SubtypeT.consAdt` and `.adtStruct` carry a `Nat` — the node's **birth stamp**
(`SubtypeT.lean:169`, `:181`).  It is copied by `mono` and by every extraction,
and is never recomputed; the only place it is *written* is here, once, on the
way into the construction.

`stampAt h n` hands out consecutive numbers from `n`, in the order
`SubtypeT.nodes` collects nodes: a node first, then its premises left to right,
with indexed premise families in `listUpTo` order (index `len - 1` down to `0`).
So a derivation stamped from `n` occupies exactly the block
`[n, n + h.npromo)`, and two derivations stamped from `0` and from
`h₀.npromo` occupy **disjoint** blocks — which is what separates the two
occurrences the machine-checked counterexample collides
(`Scratch/FieldCounterexample.lean`, §6).

`Subtype.nonemptyT` is deliberately **not** changed: it writes `0` everywhere,
and the stamping is applied to its output.  See
`Scratch/StampedFreshness.lean` §3, which established that a separate
re-stamping function suffices. -/

/-- `sumAbove N f i`: the sum of `f j` over the indices `j` with `i < j < N` —
    i.e. over the premises that precede index `i` in `listUpTo` order, which is
    the order `DerivSkel.nodes` collects a family in. -/
def sumAbove : (N : Nat) → ((j : Nat) → j < N → Nat) → Nat → Nat
  | 0, _, _ => 0
  | N + 1, f, i =>
      if i < N then
        f N (Nat.lt_succ_self N)
          + sumAbove N (fun j hj => f j (Nat.lt_succ_of_lt hj)) i
      else 0

mutual

/-- **The entry stamping for `SubtypeT`.**  Writes consecutive birth stamps from
    `n` onto the ADT-unfolding nodes, in `nodes` order.  Every other constructor
    is rebuilt verbatim. -/
def SubtypeT.stampAt {D : DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx} {a b : Value} :
    SubtypeT D Δ Γ a b → Nat → SubtypeT D Δ Γ a b
  | .refl he, _ => .refl he
  | .mutBorrow h₀ h₁ hle hp hc, n =>
      .mutBorrow h₀ h₁ hle (hp.stampAt n) (hc.stampAt (n + hp.npromo))
  | .shrBorrow h₀ h₁ hle hs, _ => .shrBorrow h₀ h₁ hle hs
  | .mutLoan h₀ h₁ hle h, n => .mutLoan h₀ h₁ hle (h.stampAt n)
  | .shrLoan h₀ h₁ hle h, n => .shrLoan h₀ h₁ hle (h.stampAt n)
  | .box h₀ h₁ h, n => .box h₀ h₁ (h.stampAt n)
  | .tuple (τs := τs) h₀ h₁ hlen hs, n =>
      .tuple h₀ h₁ hlen fun i hi =>
        (hs i hi).stampAt
          (n + sumAbove τs.length (fun j hj => (hs j hj).npromo) i)
  | .bot h₀ h₁ hf hc, n => .bot h₀ h₁ (hf.stampAt n) hc
  | .mutBorrowDeadRight h₁ hdead hf hpc hc, n =>
      .mutBorrowDeadRight h₁ hdead (hf.stampAt n) hpc hc
  | .shrBorrowDeadRight h₁ hdead hf hc, n =>
      .shrBorrowDeadRight h₁ hdead (hf.stampAt n) hc
  | .mutLoanDeadLeft h₀ h₁ hdead h, n =>
      .mutLoanDeadLeft h₀ h₁ hdead (h.stampAt n)
  | .shrLoanDeadLeft h₀ h₁ hdead h, n =>
      .shrLoanDeadLeft h₀ h₁ hdead (h.stampAt n)
  | .mutLoanRight h₀ h₁ h hf, n =>
      .mutLoanRight h₀ h₁ (h.stampAt n) (hf.stampAt (n + h.npromo))
  | .mutLoanSame h₀ h₁ h, n => .mutLoanSame h₀ h₁ (h.stampAt n)
  | .shrLoanRight h₀ h₁ h, n => .shrLoanRight h₀ h₁ (h.stampAt n)
  | .adt (τs := τs) h₀ h₁ hlenα hα hlenτ hτ, n =>
      .adt h₀ h₁ hlenα hα hlenτ fun j hj =>
        (hτ j hj).stampAt
          (n + sumAbove τs.length (fun i hi => (hτ i hi).npromo) j)
  | .cons (υs := υs) h₀ h₁ hadt hlenυ hf, n =>
      .cons h₀ h₁ (hadt.stampAt n) hlenυ fun k hk =>
        (hf k hk).stampAt
          (n + hadt.npromo
            + sumAbove υs.length (fun j hj => (hf j hj).npromo) k)
  | .consAdt (υs := υs) _ h₀ h₁ hadt hn hft hlenυ hf, n =>
      .consAdt n h₀ h₁ (hadt.stampAt (n + 1)) hn hft hlenυ fun k hk =>
        (hf k hk).stampAt
          (n + 1 + hadt.npromo
            + sumAbove υs.length (fun j hj => (hf j hj).npromo) k)
  | .adtStruct (τf := τf) _ h₀ h₁ hone hadt hft hlenυ hf, n =>
      .adtStruct n h₀ h₁ hone (hadt.stampAt (n + 1)) hft hlenυ fun k hk =>
        (hf k hk).stampAt
          (n + 1 + hadt.npromo
            + sumAbove τf.length (fun j hj => (hf j hj).npromo) k)

/-- The entry stamping for `SubtypeVT`. -/
def SubtypeVT.stampAt {D : DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx} {p : Variance}
    {a b : Value} : SubtypeVT D Δ Γ p a b → Nat → SubtypeVT D Δ Γ p a b
  | .covariant h, n => .covariant (h.stampAt n)
  | .contravariant h, n => .contravariant (h.stampAt n)
  | .invariant h h', n => .invariant (h.stampAt n) (h'.stampAt (n + h.npromo))

/-- The entry stamping for `ForgettableT`.  A forgettability derivation carries
    subtyping derivations at its mutable borrows, so it can hold unfolding
    nodes. -/
def ForgettableT.stampAt {D : DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx}
    {inside : Bool} {v : Value} :
    ForgettableT D Δ Γ inside v → Nat → ForgettableT D Δ Γ inside v
  | .var h ht himp, _ => .var h ht himp
  | .box h hf, n => .box h (hf.stampAt n)
  | .tuple (τs := τs) h hs, n =>
      .tuple h fun i hi =>
        (hs i hi).stampAt
          (n + sumAbove τs.length (fun j hj => (hs j hj).npromo) i)
  | .lit h, _ => .lit h
  | .mutBorrow h hsub hf, n =>
      .mutBorrow h (hsub.stampAt n) (hf.stampAt (n + hsub.npromo))
  | .mutBorrowEndable h hsub, n => .mutBorrowEndable h (hsub.stampAt n)
  | .shrBorrow h, _ => .shrBorrow h
  | .mutLoan h hf hor, n => .mutLoan h (hf.stampAt n) hor
  | .shrLoan h hf hor, n => .shrLoan h (hf.stampAt n) hor
  | .adt (τs := τs) (C := C) h hlenα hlenτ hforget hins hlft hs, n =>
      .adt h hlenα hlenτ hforget hins hlft fun j hj ins_j hc =>
        (hs j hj ins_j hc).stampAt
          (n + sumAbove τs.length (fun i hi =>
            match hc' : C.vars[i]? with
            | some (some ins_i) => (hs i hi ins_i hc').npromo
            | _ => 0) j)
  | .cons (υs := υs) h hlenα hlenτ hn hlenυ hs, n =>
      .cons h hlenα hlenτ hn hlenυ fun k hk =>
        (hs k hk).stampAt
          (n + sumAbove υs.length (fun j hj => (hs j hj).npromo) k)
  | .struct (τf := τf) h hlenα hlenτ hone hft hs, n =>
      .struct h hlenα hlenτ hone hft fun k hk =>
        (hs k hk).stampAt
          (n + sumAbove τf.length (fun j hj => (hs j hj).npromo) k)
  | .bot h, _ => .bot h

end

mutual

/-- Context weakening preserves the size of a `SubtypeT` derivation. -/
theorem SubtypeT.size_mono {D : DeclCtx} {Δ : TyVarCtx} {Γ Γ' : LftCtx} {a b : Value} :
    ∀ (h : SubtypeT D Δ Γ a b) (hΓ : Ctx.Le Γ Γ'), (h.mono hΓ).size = h.size
  | .refl _, _ => rfl
  | .mutBorrow _ _ _ hp hc, hΓ => by
      simp only [SubtypeT.mono, SubtypeT.size, hp.size_mono hΓ, hc.size_mono hΓ]
  | .shrBorrow _ _ _ _, _ => rfl
  | .mutLoan _ _ _ h, hΓ => by
      simp only [SubtypeT.mono, SubtypeT.size, h.size_mono hΓ]
  | .shrLoan _ _ _ h, hΓ => by
      simp only [SubtypeT.mono, SubtypeT.size, h.size_mono hΓ]
  | .box _ _ h, hΓ => by
      simp only [SubtypeT.mono, SubtypeT.size, h.size_mono hΓ]
  | .tuple _ _ _ hs, hΓ => by
      simp only [SubtypeT.mono, SubtypeT.size]
      exact congrArg _ (sumUpTo_congr fun i hi => (hs i hi).size_mono hΓ)
  | .bot _ _ hf _, hΓ => by
      simp only [SubtypeT.mono, SubtypeT.size, hf.size_mono hΓ]
  | .mutBorrowDeadRight _ _ hf _ _, hΓ => by
      simp only [SubtypeT.mono, SubtypeT.size, hf.size_mono hΓ]
  | .shrBorrowDeadRight _ _ hf _, hΓ => by
      simp only [SubtypeT.mono, SubtypeT.size, hf.size_mono hΓ]
  | .mutLoanDeadLeft _ _ _ h, hΓ => by
      simp only [SubtypeT.mono, SubtypeT.size, h.size_mono hΓ]
  | .shrLoanDeadLeft _ _ _ h, hΓ => by
      simp only [SubtypeT.mono, SubtypeT.size, h.size_mono hΓ]
  | .mutLoanRight _ _ h hf, hΓ => by
      simp only [SubtypeT.mono, SubtypeT.size, h.size_mono (hΓ.kill _),
        hf.size_mono hΓ]
  | .mutLoanSame _ _ h, hΓ => by
      simp only [SubtypeT.mono, SubtypeT.size, h.size_mono hΓ]
  | .shrLoanRight _ _ h, hΓ => by
      simp only [SubtypeT.mono, SubtypeT.size, h.size_mono hΓ]
  | .adt _ _ _ _ _ hτ, hΓ => by
      simp only [SubtypeT.mono, SubtypeT.size]
      exact congrArg _ (sumUpTo_congr fun j hj => (hτ j hj).size_mono hΓ)
  | .cons _ _ hadt _ hf, hΓ => by
      simp only [SubtypeT.mono, SubtypeT.size, hadt.size_mono hΓ,
        sumUpTo_congr fun k hk => (hf k hk).size_mono hΓ]
  | .consAdt _ _ _ hadt _ _ _ hf, hΓ => by
      simp only [SubtypeT.mono, SubtypeT.size, hadt.size_mono hΓ,
        sumUpTo_congr fun k hk => (hf k hk).size_mono hΓ]
  | .adtStruct _ _ _ _ hadt _ _ hf, hΓ => by
      simp only [SubtypeT.mono, SubtypeT.size, hadt.size_mono hΓ,
        sumUpTo_congr fun k hk => (hf k hk).size_mono hΓ]

/-- Context weakening preserves the size of a `SubtypeVT` derivation. -/
theorem SubtypeVT.size_mono {D : DeclCtx} {Δ : TyVarCtx} {Γ Γ' : LftCtx}
    {p : Variance} {a b : Value} :
    ∀ (h : SubtypeVT D Δ Γ p a b) (hΓ : Ctx.Le Γ Γ'), (h.mono hΓ).size = h.size
  | .covariant h, hΓ => by
      simp only [SubtypeVT.mono, SubtypeVT.size, h.size_mono hΓ]
  | .contravariant h, hΓ => by
      simp only [SubtypeVT.mono, SubtypeVT.size, h.size_mono hΓ]
  | .invariant h h', hΓ => by
      simp only [SubtypeVT.mono, SubtypeVT.size, h.size_mono hΓ, h'.size_mono hΓ]

/-- Context weakening preserves the size of a `ForgettableT` derivation. -/
theorem ForgettableT.size_mono {D : DeclCtx} {Δ : TyVarCtx} {Γ Γ' : LftCtx}
    {inside : Bool} {v : Value} :
    ∀ (h : ForgettableT D Δ Γ inside v) (hΓ : Ctx.Le Γ Γ'),
      (h.mono hΓ).size = h.size
  | .var _ _ _, _ => rfl
  | .box _ hf, hΓ => by
      simp only [ForgettableT.mono, ForgettableT.size, hf.size_mono hΓ]
  | .tuple _ hs, hΓ => by
      simp only [ForgettableT.mono, ForgettableT.size]
      exact congrArg _ (sumUpTo_congr fun i hi => (hs i hi).size_mono hΓ)
  | .lit _, _ => rfl
  | .mutBorrow _ hsub hf, hΓ => by
      simp only [ForgettableT.mono, ForgettableT.size, hsub.size_mono (hΓ.kill _),
        hf.size_mono hΓ]
  | .mutBorrowEndable _ hsub, hΓ => by
      simp only [ForgettableT.mono, ForgettableT.size, hsub.size_mono hΓ]
  | .shrBorrow _, _ => rfl
  | .mutLoan _ hf _, hΓ => by
      simp only [ForgettableT.mono, ForgettableT.size, hf.size_mono hΓ]
  | .shrLoan _ hf _, hΓ => by
      simp only [ForgettableT.mono, ForgettableT.size, hf.size_mono hΓ]
  | .adt (C := C) _ _ _ _ _ _ hs, hΓ => by
      simp only [ForgettableT.mono, ForgettableT.size]
      refine congrArg _ (sumUpTo_congr fun j hj => ?_)
      split
      case _ ins_j hc => exact (hs j hj ins_j hc).size_mono hΓ
      case _ => rfl
  | .cons _ _ _ _ _ hs, hΓ => by
      simp only [ForgettableT.mono, ForgettableT.size]
      exact congrArg _ (sumUpTo_congr fun k hk => (hs k hk).size_mono hΓ)
  | .struct _ _ _ _ _ hs, hΓ => by
      simp only [ForgettableT.mono, ForgettableT.size]
      exact congrArg _ (sumUpTo_congr fun k hk => (hs k hk).size_mono hΓ)
  | .bot _, _ => rfl

end

mutual

/-- Context weakening preserves the ADT-unfolding count of a `SubtypeT`
    derivation. -/
theorem SubtypeT.npromo_mono {D : DeclCtx} {Δ : TyVarCtx} {Γ Γ' : LftCtx}
    {a b : Value} :
    ∀ (h : SubtypeT D Δ Γ a b) (hΓ : Ctx.Le Γ Γ'), (h.mono hΓ).npromo = h.npromo
  | .refl _, _ => rfl
  | .mutBorrow _ _ _ hp hc, hΓ => by
      simp only [SubtypeT.mono, SubtypeT.npromo, hp.npromo_mono hΓ,
        hc.npromo_mono hΓ]
  | .shrBorrow _ _ _ _, _ => rfl
  | .mutLoan _ _ _ h, hΓ => by
      simp only [SubtypeT.mono, SubtypeT.npromo, h.npromo_mono hΓ]
  | .shrLoan _ _ _ h, hΓ => by
      simp only [SubtypeT.mono, SubtypeT.npromo, h.npromo_mono hΓ]
  | .box _ _ h, hΓ => by
      simp only [SubtypeT.mono, SubtypeT.npromo, h.npromo_mono hΓ]
  | .tuple _ _ _ hs, hΓ => by
      simp only [SubtypeT.mono, SubtypeT.npromo]
      exact sumUpTo_congr fun i hi => (hs i hi).npromo_mono hΓ
  | .bot _ _ hf _, hΓ => by
      simp only [SubtypeT.mono, SubtypeT.npromo, hf.npromo_mono hΓ]
  | .mutBorrowDeadRight _ _ hf _ _, hΓ => by
      simp only [SubtypeT.mono, SubtypeT.npromo, hf.npromo_mono hΓ]
  | .shrBorrowDeadRight _ _ hf _, hΓ => by
      simp only [SubtypeT.mono, SubtypeT.npromo, hf.npromo_mono hΓ]
  | .mutLoanDeadLeft _ _ _ h, hΓ => by
      simp only [SubtypeT.mono, SubtypeT.npromo, h.npromo_mono hΓ]
  | .shrLoanDeadLeft _ _ _ h, hΓ => by
      simp only [SubtypeT.mono, SubtypeT.npromo, h.npromo_mono hΓ]
  | .mutLoanRight _ _ h hf, hΓ => by
      simp only [SubtypeT.mono, SubtypeT.npromo, h.npromo_mono (hΓ.kill _),
        hf.npromo_mono hΓ]
  | .mutLoanSame _ _ h, hΓ => by
      simp only [SubtypeT.mono, SubtypeT.npromo, h.npromo_mono hΓ]
  | .shrLoanRight _ _ h, hΓ => by
      simp only [SubtypeT.mono, SubtypeT.npromo, h.npromo_mono hΓ]
  | .adt _ _ _ _ _ hτ, hΓ => by
      simp only [SubtypeT.mono, SubtypeT.npromo]
      exact sumUpTo_congr fun j hj => (hτ j hj).npromo_mono hΓ
  | .cons _ _ hadt _ hf, hΓ => by
      simp only [SubtypeT.mono, SubtypeT.npromo, hadt.npromo_mono hΓ,
        sumUpTo_congr fun k hk => (hf k hk).npromo_mono hΓ]
  | .consAdt _ _ _ hadt _ _ _ hf, hΓ => by
      simp only [SubtypeT.mono, SubtypeT.npromo, hadt.npromo_mono hΓ,
        sumUpTo_congr fun k hk => (hf k hk).npromo_mono hΓ]
  | .adtStruct _ _ _ _ hadt _ _ hf, hΓ => by
      simp only [SubtypeT.mono, SubtypeT.npromo, hadt.npromo_mono hΓ,
        sumUpTo_congr fun k hk => (hf k hk).npromo_mono hΓ]

/-- Context weakening preserves the ADT-unfolding count of a `SubtypeVT`
    derivation. -/
theorem SubtypeVT.npromo_mono {D : DeclCtx} {Δ : TyVarCtx} {Γ Γ' : LftCtx}
    {p : Variance} {a b : Value} :
    ∀ (h : SubtypeVT D Δ Γ p a b) (hΓ : Ctx.Le Γ Γ'),
      (h.mono hΓ).npromo = h.npromo
  | .covariant h, hΓ => by
      simp only [SubtypeVT.mono, SubtypeVT.npromo, h.npromo_mono hΓ]
  | .contravariant h, hΓ => by
      simp only [SubtypeVT.mono, SubtypeVT.npromo, h.npromo_mono hΓ]
  | .invariant h h', hΓ => by
      simp only [SubtypeVT.mono, SubtypeVT.npromo, h.npromo_mono hΓ,
        h'.npromo_mono hΓ]

/-- Context weakening preserves the ADT-unfolding count of a `ForgettableT`
    derivation. -/
theorem ForgettableT.npromo_mono {D : DeclCtx} {Δ : TyVarCtx} {Γ Γ' : LftCtx}
    {inside : Bool} {v : Value} :
    ∀ (h : ForgettableT D Δ Γ inside v) (hΓ : Ctx.Le Γ Γ'),
      (h.mono hΓ).npromo = h.npromo
  | .var _ _ _, _ => rfl
  | .box _ hf, hΓ => by
      simp only [ForgettableT.mono, ForgettableT.npromo, hf.npromo_mono hΓ]
  | .tuple _ hs, hΓ => by
      simp only [ForgettableT.mono, ForgettableT.npromo]
      exact sumUpTo_congr fun i hi => (hs i hi).npromo_mono hΓ
  | .lit _, _ => rfl
  | .mutBorrow _ hsub hf, hΓ => by
      simp only [ForgettableT.mono, ForgettableT.npromo,
        hsub.npromo_mono (hΓ.kill _), hf.npromo_mono hΓ]
  | .mutBorrowEndable _ hsub, hΓ => by
      simp only [ForgettableT.mono, ForgettableT.npromo, hsub.npromo_mono hΓ]
  | .shrBorrow _, _ => rfl
  | .mutLoan _ hf _, hΓ => by
      simp only [ForgettableT.mono, ForgettableT.npromo, hf.npromo_mono hΓ]
  | .shrLoan _ hf _, hΓ => by
      simp only [ForgettableT.mono, ForgettableT.npromo, hf.npromo_mono hΓ]
  | .adt _ _ _ _ _ _ hs, hΓ => by
      simp only [ForgettableT.mono, ForgettableT.npromo]
      refine sumUpTo_congr fun j hj => ?_
      split
      case _ ins_j hc => exact (hs j hj ins_j hc).npromo_mono hΓ
      case _ => rfl
  | .cons _ _ _ _ _ hs, hΓ => by
      simp only [ForgettableT.mono, ForgettableT.npromo]
      exact sumUpTo_congr fun k hk => (hs k hk).npromo_mono hΓ
  | .struct _ _ _ _ _ hs, hΓ => by
      simp only [ForgettableT.mono, ForgettableT.npromo]
      exact sumUpTo_congr fun k hk => (hs k hk).npromo_mono hΓ
  | .bot _, _ => rfl

end

/-! ### The splitting lemmas

These are what makes the measure work where a height-based one cannot. -/

/-- **`Subtype-MutableBorrow` splits into disjoint halves.**  Rebuilding
    `Forgettable-MutableBorrow` through a mutable borrow needs the chain
    `σ_c ≤ τ_c ≤ τ_p ≤ σ_p`, whose outer two links are the promise and the
    current premises of the *same* node.  Measured by size they are disjoint, so
    the chain is strictly smaller than what it came from — where measured by
    height each of them is only one level down and the chain looks like a
    doubling. -/
theorem SubtypeT.size_mutBorrow_split {D : DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx}
    {v₀ v₁ : Value} {α β : Option Lifetime} {τ_p τ'_p τ_c τ'_c : Value}
    (h₀ : v₀ = .mutBorrow α τ_p τ_c) (h₁ : v₁ = .mutBorrow β τ'_p τ'_c)
    (hle : LftGe Γ α β) (hp : SubtypeT D Δ Γ τ'_p τ_p)
    (hc : SubtypeT D Δ Γ τ_c τ'_c) :
    hp.size + hc.size < (SubtypeT.mutBorrow h₀ h₁ hle hp hc).size := by
  simp only [SubtypeT.size]
  omega

/-- The same for the two premises of `Forgettable-MutableBorrow`. -/
theorem ForgettableT.size_mutBorrow_split {D : DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx}
    {inside : Bool} {v : Value} {β : Option Lifetime} {τ_p τ_c : Value}
    (h : v = .mutBorrow β τ_p τ_c) (hsub : SubtypeT D Δ (Γ.kill β) τ_c τ_p)
    (hf : ForgettableT D Δ Γ true τ_c) :
    hsub.size + hf.size < (ForgettableT.mutBorrow (inside := inside) h hsub hf).size := by
  simp only [ForgettableT.size]
  omega

/-- The ADT type-argument premises of `Subtype-Adt` are disjoint, so their sizes
    sum to less than the size of the rule application.  This is what orders
    `Subtype-Adt ∘ Subtype-Adt-Struct`: the promoted argument carries exactly
    these premises. -/
theorem SubtypeT.size_adt_args {D : DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx}
    {v₀ v₁ : Value} {T : String} {αs αs' : List (Option Lifetime)}
    {τs τs' : List Value} (h₀ : v₀ = .adt T αs τs) (h₁ : v₁ = .adt T αs' τs')
    (hlenα : αs.length = αs'.length)
    (hα : ∀ i (hi : i < αs.length),
      LftComp Γ ((D.lookup T).lftVariance i) αs[i] αs'[i])
    (hlenτ : τs.length = τs'.length)
    (hτ : ∀ j (hj : j < τs.length),
      SubtypeVT D Δ Γ ((D.lookup T).tyVarVariance j) τs[j] τs'[j]) :
    (sumUpTo τs.length fun j hj => (hτ j hj).size) <
      (SubtypeT.adt h₀ h₁ hlenα hα hlenτ hτ).size := by
  simp only [SubtypeT.size]
  omega

/-! ### The two transitions `comp₁` has to order

Entering a substitution block and promoting one both consume an ADT-unfolding
node, and they are the only transitions that inflate the other components.
Since `npromo` counts the node itself, both are strict by definition. -/

/-- **`Subtype-Adt-Struct` pays for entering a block.**  Everything the
    construction keeps — the header premise and the field premises — is a strict
    sub-derivation, and the node itself is an ADT-unfolding node that is
    consumed. -/
theorem SubtypeT.npromo_adtStruct_lt {D : DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx}
    {v₀ v₁ : Value} {T : String} {αs αs' : List (Option Lifetime)}
    {τs τs' υs τf : List Value} {s : Nat} {h₀ h₁ hone hft hlenυ} {hadt hf} :
    (hadt.npromo + sumUpTo τf.length fun k hk => (hf k hk).npromo) <
      (SubtypeT.adtStruct (D := D) (Δ := Δ) (Γ := Γ) (v₀ := v₀) (v₁ := v₁)
        (T := T) (αs := αs) (αs' := αs') (τs := τs) (τs' := τs') (υs := υs)
        (τf := τf) s h₀ h₁ hone hadt hft hlenυ hf).npromo := by
  simp only [SubtypeT.npromo]
  omega

/-- **`Subtype-Cons-Adt` pays for entering a block**, on the other side. -/
theorem SubtypeT.npromo_consAdt_lt {D : DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx}
    {v₀ v₁ : Value} {T : String} {n : Nat} {αs αs' : List (Option Lifetime)}
    {τs τs' υs τf : List Value} {s : Nat} {h₀ h₁ hn hft hlenυ} {hadt hf} :
    (hadt.npromo + sumUpTo υs.length fun k hk => (hf k hk).npromo) <
      (SubtypeT.consAdt (D := D) (Δ := Δ) (Γ := Γ) (v₀ := v₀) (v₁ := v₁)
        (T := T) (n := n) (αs := αs) (αs' := αs') (τs := τs) (τs' := τs')
        (υs := υs) (τf := τf) s h₀ h₁ hadt hn hft hlenυ hf).npromo := by
  simp only [SubtypeT.npromo]
  omega

/-- **`Subtype-Adt` is neutral.**  Its type-argument premises are exactly what a
    block's premise family is, so turning the node into a block moves its
    ADT-unfolding nodes rather than adding any. -/
theorem SubtypeT.npromo_adt_args {D : DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx}
    {v₀ v₁ : Value} {T : String} {αs αs' : List (Option Lifetime)}
    {τs τs' : List Value} (h₀ : v₀ = .adt T αs τs) (h₁ : v₁ = .adt T αs' τs')
    (hlenα : αs.length = αs'.length)
    (hα : ∀ i (hi : i < αs.length),
      LftComp Γ ((D.lookup T).lftVariance i) αs[i] αs'[i])
    (hlenτ : τs.length = τs'.length)
    (hτ : ∀ j (hj : j < τs.length),
      SubtypeVT D Δ Γ ((D.lookup T).tyVarVariance j) τs[j] τs'[j]) :
    (sumUpTo τs.length fun j hj => (hτ j hj).npromo) =
      (SubtypeT.adt h₀ h₁ hlenα hα hlenτ hτ).npromo := rfl

/-- The ADT-unfolding nodes a `Gen` holds.

    `subst` holds its premise family; `declSub` holds nothing at all, because its
    justification lives in `Prop` — which is exactly why it is safe to create one
    from the declaration in the middle of the construction (§26). -/
noncomputable def Gen.npromo {D : DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx}
    {p : Variance} {a b : Value} : Gen D Δ Γ p a b → Nat
  | .base h => h.npromo
  | .subst T_d _ _ _ _ _ _ _ _ _ _ _ ps =>
      sumUpTo T_d.typeVars.length fun i hi => (ps i hi).npromo
  | .declSub _ _ _ _ _ _ _ _ _ _ _ _ _ => 0
  | .flip g => g.npromo
  | .both g g' => g.npromo + g'.npromo

/-- The ADT-unfolding nodes an `FGen` holds. -/
noncomputable def FGen.npromo {D : DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx}
    {ins : Bool} {v : Value} : FGen D Δ Γ ins v → Nat
  | .base h => h.npromo
  | .subst T_d _ _ _ _ C _ _ _ _ qs _ =>
      sumUpTo T_d.typeVars.length fun i hi =>
        match hc : C.vars[i]? with
        | some (some b) => (qs i hi b hc).npromo
        | _ => 0

/-- **The two halves of an invariant premise are disjoint.**  Trivial as
    arithmetic, load-bearing as a fact: it is what lets the measure charge a
    premise family once even though the sandwich uses a shared parameter at both
    polarities.  By `Variance.eq_invariant_of_le_reverse` such a parameter is
    declared `invariant`, so its premise is this node, and the two uses take the
    two halves. -/
theorem SubtypeVT.npromo_invariant_split {D : DeclCtx} {Δ : TyVarCtx}
    {Γ : LftCtx} {a b : Value} (h : SubtypeT D Δ Γ a b) (h' : SubtypeT D Δ Γ b a) :
    h.npromo + h'.npromo = (SubtypeVT.invariant h h').npromo := rfl

/-! ### Charging a premise by polarity

A substitution block uses each premise in **one direction**, the one its own
polarity selects.  The sandwich puts two blocks over the *same* family into one
chain — the current side at `p`, the promise side at `p.reverse` — so a per-element
charge that counted the whole premise would charge the family twice.

`npromoAt` charges only the half a block at polarity `p` can use.  By
`Variance.eq_invariant_of_le_reverse` a parameter reachable at both polarities is
declared `invariant`, so its premise is a `SubtypeVT.invariant` node with two
halves, and the two blocks charge one each: disjoint, and summing to exactly the
premise's own count (`npromoAt_add_reverse`).

This is what makes `comp₁` a plain sum over chain elements.  See §32 and §36 of
`reports/report-main-subtype-trans-height-bound.md`. -/

/-- The ADT-unfolding nodes of the half of a premise that a block at polarity `p`
    can use. -/
def SubtypeVT.npromoAt {D : DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx} {v : Variance}
    {a b : Value} (p : Variance) : SubtypeVT D Δ Γ v a b → Nat
  | .covariant h => match p with | .contravariant => 0 | _ => h.npromo
  | .contravariant h => match p with | .covariant => 0 | _ => h.npromo
  | .invariant h h' =>
      match p with
      | .covariant => h.npromo
      | .contravariant => h'.npromo
      | .invariant => h.npromo + h'.npromo

/-- A charge at any polarity is bounded by the premise's own count. -/
theorem SubtypeVT.npromoAt_le {D : DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx}
    {v : Variance} {a b : Value} (p : Variance) (h : SubtypeVT D Δ Γ v a b) :
    h.npromoAt p ≤ h.npromo := by
  cases h <;> cases p <;> simp [SubtypeVT.npromoAt, SubtypeVT.npromo]

/-- **The two polarities charge disjoint halves.**  The current and promise sides
    of a sandwich together cost exactly one premise, not two — which is why a
    per-element sum does not double-charge a shared family. -/
theorem SubtypeVT.npromoAt_add_reverse {D : DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx}
    {v : Variance} {a b : Value} (p : Variance) (h : SubtypeVT D Δ Γ v a b)
    (hp : p ≠ .invariant) :
    h.npromoAt p + h.npromoAt p.reverse ≤ h.npromo := by
  cases h <;> cases p <;>
    simp_all [SubtypeVT.npromoAt, SubtypeVT.npromo, Variance.reverse]
  omega

/-- Context weakening preserves the charge. -/
theorem SubtypeVT.npromoAt_mono {D : DeclCtx} {Δ : TyVarCtx} {Γ Γ' : LftCtx}
    {v : Variance} {a b : Value} (p : Variance) (h : SubtypeVT D Δ Γ v a b)
    (hΓ : Ctx.Le Γ Γ') : (h.mono hΓ).npromoAt p = h.npromoAt p := by
  cases h <;> cases p <;>
    simp [SubtypeVT.mono, SubtypeVT.npromoAt, SubtypeT.npromo_mono]

/-- **`comp₁`'s per-element charge.**  A `base` element holds a whole derivation;
    a `subst` element holds only the half of each premise its own polarity can
    use; a `declSub` element holds nothing, its justification being in `Prop`.

    Charging blocks by polarity is what lets `comp₁` be a plain sum over a chain
    even though the sandwich puts two blocks over the *same* family into one
    chain: they sit at opposite polarities and charge disjoint halves
    (`SubtypeVT.npromoAt_add_reverse`). -/
noncomputable def Gen.npromoAt {D : DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx}
    {p : Variance} {a b : Value} : Gen D Δ Γ p a b → Nat
  | .base h => h.npromo
  | .subst T_d _ _ _ _ _ _ _ _ _ _ _ ps =>
      sumUpTo T_d.typeVars.length fun i hi => (ps i hi).npromoAt p
  | .declSub _ _ _ _ _ _ _ _ _ _ _ _ _ => 0
  | .flip g => g.npromoAt
  | .both g g' => g.npromoAt + g'.npromoAt

/-- The charge is bounded by what the element actually holds. -/
theorem Gen.npromoAt_le_npromo {D : DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx}
    {p : Variance} {a b : Value} (g : Gen D Δ Γ p a b) :
    g.npromoAt ≤ g.npromo := by
  induction g with
  | base _ => exact Nat.le_refl _
  | subst _ _ _ _ _ _ _ _ _ _ _ _ ps =>
      simp only [Gen.npromoAt, Gen.npromo]
      exact sumUpTo_le fun i hi => (ps i hi).npromoAt_le _
  | declSub _ _ _ _ _ _ _ _ _ _ _ _ _ => exact Nat.zero_le _
  | flip _ ih => exact ih
  | both _ _ ih ih' =>
      simp only [Gen.npromoAt, Gen.npromo]
      omega

/-- **`comp₁`.**  The chain's total charge. -/
noncomputable def GenChain.npromoAt {D : DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx}
    {p : Variance} {a b : Value} : GenChain D Δ Γ p a b → Nat
  | .single g => g.npromoAt
  | .cons g c => g.npromoAt + c.npromoAt

/-! ## The measure on symbolic derivations

`Gen.realSize` is the total size of the *real* derivations a `Gen` carries, and
`Gen.declSize` the size of its declared type.  Together with the corresponding
sums over a chain they are the two components of the measure. -/

/-- The total size of the real derivations a `Gen` carries: the derivation
    itself, or the type-argument premises of the substitution block. -/
noncomputable def Gen.realSize {D : DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx} {p : Variance}
    {a b : Value} : Gen D Δ Γ p a b → Nat
  | .base h => h.size
  | .subst T_d _ _ _ _ _ _ _ _ _ _ _ ps =>
      sumUpTo T_d.typeVars.length fun i hi => (ps i hi).size
  | .declSub _ _ _ _ _ _ _ _ _ _ _ _ _ => 0
  | .flip g => g.realSize
  | .both g g' => g.realSize + g'.realSize

/-- The size of the declared type a `Gen` carries; `0` for a real derivation.
    No recursion is needed: `Gen` does not nest, because substitution composes
    (see the header of `BC.Proofs.SubtypeTGen`). -/
noncomputable def Gen.declSize {D : DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx}
    {p : Variance} {a b : Value} : Gen D Δ Γ p a b → Nat
  | .base _ => 0
  | .subst _ σ _ _ _ _ _ _ _ _ _ _ _ => sizeOf σ
  | .declSub _ σ_c σ_p _ _ _ _ _ _ _ _ _ _ => sizeOf σ_c + sizeOf σ_p
  | .flip g => g.declSize
  | .both g g' => g.declSize + g'.declSize

/-- The first component of the measure, over a chain. -/
noncomputable def GenChain.realSize {D : DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx} {p : Variance}
    {a b : Value} : GenChain D Δ Γ p a b → Nat
  | .single g => g.realSize
  | .cons g c => g.realSize + c.realSize

/-- The second component of the measure, over a chain. -/
noncomputable def GenChain.declSize {D : DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx}
    {p : Variance} {a b : Value} : GenChain D Δ Γ p a b → Nat
  | .single g => g.declSize
  | .cons g c => g.declSize + c.declSize

theorem Gen.realSize_mono {D : DeclCtx} {Δ : TyVarCtx} {Γ Γ' : LftCtx}
    {p : Variance} {a b : Value} (g : Gen D Δ Γ p a b) (hΓ : Ctx.Le Γ Γ') :
    (g.mono hΓ).realSize = g.realSize := by
  induction g with
  | base h => simp only [Gen.mono, Gen.realSize, h.size_mono hΓ]
  | subst _ _ _ _ _ _ _ _ _ _ _ _ ps =>
      simp only [Gen.mono, Gen.realSize]
      exact sumUpTo_congr fun i hi => (ps i hi).size_mono hΓ
  | declSub _ _ _ _ _ _ _ _ _ _ _ _ _ => rfl
  | flip _ ih => simp only [Gen.mono, Gen.realSize, ih]
  | both _ _ ih ih' => simp only [Gen.mono, Gen.realSize, ih, ih']

theorem Gen.declSize_mono {D : DeclCtx} {Δ : TyVarCtx} {Γ Γ' : LftCtx}
    {p : Variance} {a b : Value} (g : Gen D Δ Γ p a b) (hΓ : Ctx.Le Γ Γ') :
    (g.mono hΓ).declSize = g.declSize := by
  induction g with
  | base _ => rfl
  | subst _ _ _ _ _ _ _ _ _ _ _ _ _ => simp [Gen.mono, Gen.declSize]
  | declSub _ _ _ _ _ _ _ _ _ _ _ _ _ => rfl
  | flip _ ih => simp only [Gen.mono, Gen.declSize, ih]
  | both _ _ ih ih' => simp only [Gen.mono, Gen.declSize, ih, ih']

/-- The size of the declared type an `FGen` carries; `0` for a real
    derivation. -/
noncomputable def FGen.declSize {D : DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx}
    {ins : Bool} {v : Value} : FGen D Δ Γ ins v → Nat
  | .base _ => 0
  | .subst _ σ _ _ _ _ _ _ _ _ _ _ => sizeOf σ

/-- The total size of the real derivations an `FGen` carries: the derivation
    itself, or the forget clause's type-argument premises. -/
noncomputable def FGen.realSize {D : DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx}
    {ins : Bool} {v : Value} : FGen D Δ Γ ins v → Nat
  | .base h => h.size
  | .subst T_d _ _ _ _ C _ _ _ _ qs _ =>
      sumUpTo T_d.typeVars.length fun i hi =>
        match hc : C.vars[i]? with
        | some (some b) => (qs i hi b hc).size
        | _ => 0

theorem FGen.declSize_mono {D : DeclCtx} {Δ : TyVarCtx} {Γ Γ' : LftCtx}
    {ins : Bool} {v : Value} (g : FGen D Δ Γ ins v) (hΓ : Ctx.Le Γ Γ') :
    (g.mono hΓ).declSize = g.declSize := by
  induction g with
  | base _ => rfl
  | subst _ _ _ _ _ _ _ _ _ _ _ _ => rfl

theorem FGen.realSize_mono {D : DeclCtx} {Δ : TyVarCtx} {Γ Γ' : LftCtx}
    {ins : Bool} {v : Value} (g : FGen D Δ Γ ins v) (hΓ : Ctx.Le Γ Γ') :
    (g.mono hΓ).realSize = g.realSize := by
  induction g with
  | base h => simp only [FGen.mono, FGen.realSize, h.size_mono hΓ]
  | subst _ _ _ _ _ _ _ _ _ _ qs _ =>
      simp only [FGen.mono, FGen.realSize]
      refine sumUpTo_congr fun i hi => ?_
      split <;> rename_i b hc
      · exact (qs i hi b hc).size_mono hΓ
      · rfl

/-- **Unfolding a substitution block at a type variable does not increase the
    first component.**  The block is replaced by one of the very premises it
    carries. -/
theorem Gen.realSize_subst_arg_le {D : DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx}
    {p : Variance} {T_d : TypeDecl} {σ : Value}
    {αs αs' : List (Option Lifetime)} {τs τs' : List Value}
    {hv hwf har hα hτsh hok} {ps} (i : Nat) (hi : i < T_d.typeVars.length) :
    (ps i hi).size ≤
      (Gen.subst (D := D) (Δ := Δ) (Γ := Γ) (p := p) T_d σ αs αs' τs τs'
        hv hwf har hα hτsh hok ps).realSize := by
  simp only [Gen.realSize]
  exact le_sumUpTo (fun i hi => (ps i hi).size) i hi

/-- **… and it removes the declared type altogether**, which is what orders that
    step: the premise that replaces the block is a real derivation, and real
    derivations carry no declared type. -/
theorem Gen.declSize_base {D : DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx}
    {p : Variance} {a b : Value} (h : SubtypeVT D Δ Γ p a b) :
    (Gen.base h).declSize = 0 := rfl

theorem Gen.declSize_subst {D : DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx}
    {p : Variance} {T_d : TypeDecl} {σ : Value}
    {αs αs' : List (Option Lifetime)} {τs τs' : List Value}
    {hv hwf har hα hτsh hok} {ps} :
    (Gen.subst (D := D) (Δ := Δ) (Γ := Γ) (p := p) T_d σ αs αs' τs τs'
      hv hwf har hα hτsh hok ps).declSize = sizeOf σ := rfl



/-! ## The premise pool

The measure that survives the search charges a premise `p̄ⱼ` to the substitution
block's **pool** while it is only inside the block, and to the **chain** once
some chain element descends from it — never to both.  That is what makes the
transition which moves a premise out of a block weight-neutral, and it is the
point on which every earlier candidate failed.

`Value.declVars` is the set of premises a declared type can still reach, and
`Value.declOccW` the same weighted by *occurrences*, which is the second
component of the measure.  A set cannot be inflated by substitution, which is
why the first component uses `declVars` and tolerates the promotion step;
`declOccW` can be inflated, which is why it sits below.

See §17 of `reports/report-main-subtype-trans-height-bound.md`. -/

mutual

/-- The indices of the type parameters of `T_d` that occur in a declared type.

    A *set*: substitution can duplicate occurrences of a parameter but can never
    introduce one that was not already there, which is what makes the first
    component of the measure survive the promotion step. -/
def Value.declVars (T_d : TypeDecl) : Value → List Nat
  | .lit _ => []
  | .var a =>
      (List.range T_d.typeVars.length).filter fun i => T_d.tyVarName i = a
  | .tuple σs => Values.declVars T_d σs
  | .mutBorrow _ σ_p σ_c => Value.declVars T_d σ_p ∪ Value.declVars T_d σ_c
  | .shrBorrow _ σ => Value.declVars T_d σ
  | .mutLoan _ σ => Value.declVars T_d σ
  | .shrLoan _ σ => Value.declVars T_d σ
  | .box σ => Value.declVars T_d σ
  | .adt _ _ σs => Values.declVars T_d σs
  | .cons _ _ _ σs υs => Values.declVars T_d σs ∪ Values.declVars T_d υs
  | .bot σ => Value.declVars T_d σ

def Values.declVars (T_d : TypeDecl) : List Value → List Nat
  | [] => []
  | σ :: σs => Value.declVars T_d σ ∪ Values.declVars T_d σs

end

mutual

/-- The premise mass a declared type can still consume, charged once per
    *occurrence* of a type parameter.  `w i` is the weight of the `i`-th
    premise.

    Unlike `Value.declVars`, this **can** be inflated by substitution — a field
    type may use a parameter several times — which is why it is the *second*
    component of the measure and not the first. -/
def Value.declOccW (T_d : TypeDecl) (w : Nat → Nat) : Value → Nat
  | .lit _ => 0
  | .var a =>
      ((List.range T_d.typeVars.length).filter fun i => T_d.tyVarName i = a).foldr
        (fun i n => w i + n) 0
  | .tuple σs => Values.declOccW T_d w σs
  | .mutBorrow _ σ_p σ_c => Value.declOccW T_d w σ_p + Value.declOccW T_d w σ_c
  | .shrBorrow _ σ => Value.declOccW T_d w σ
  | .mutLoan _ σ => Value.declOccW T_d w σ
  | .shrLoan _ σ => Value.declOccW T_d w σ
  | .box σ => Value.declOccW T_d w σ
  | .adt _ _ σs => Values.declOccW T_d w σs
  | .cons _ _ _ σs υs => Values.declOccW T_d w σs + Values.declOccW T_d w υs
  | .bot σ => Value.declOccW T_d w σ

def Values.declOccW (T_d : TypeDecl) (w : Nat → Nat) : List Value → Nat
  | [] => 0
  | σ :: σs => Value.declOccW T_d w σ + Values.declOccW T_d w σs

end

/-- **`comp₃`'s per-element charge.**  A real derivation costs its size; a block
    costs the premise mass its declared type can still consume, charged once per
    *occurrence* of a type variable; a `declSub` element costs nothing, its
    declared types being `comp₂`'s business.

    Occurrences, not a set: a block hands out a premise once per occurrence, and
    the only steps that inflate the count — entering a block and promoting one —
    are paid for by `comp₁`. -/
noncomputable def Gen.mass {D : DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx}
    {p : Variance} {a b : Value} : Gen D Δ Γ p a b → Nat
  | .base h => h.size
  | .subst T_d σ _ _ _ _ _ _ _ _ _ _ ps =>
      Value.declOccW T_d
        (fun i => if hi : i < T_d.typeVars.length then (ps i hi).size else 0) σ
  | .declSub _ _ _ _ _ _ _ _ _ _ _ _ _ => 0
  | .flip g => g.mass
  | .both g g' => g.mass + g'.mass

/-- **`comp₂`.**  The declared types the chain's symbolic elements carry. -/
noncomputable def GenChain.decl {D : DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx}
    {p : Variance} {a b : Value} : GenChain D Δ Γ p a b → Nat
  | .single g => g.declSize
  | .cons g c => g.declSize + c.decl

/-- **`comp₃`.** -/
noncomputable def GenChain.mass {D : DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx}
    {p : Variance} {a b : Value} : GenChain D Δ Γ p a b → Nat
  | .single g => g.mass
  | .cons g c => g.mass + c.mass

/-- **The measure.**  Lexicographic: `GenChain.npromoAt`, then the declared types
    the chain's symbolic elements carry, then the mass.

    ⚠ **This is not the recursion key, and its first component is not `comp₁`.**
    Two orderings coexist deliberately:

    * the key the construction actually recurses on is
      `(c.comp₁, c.decl, c.mass)` (`ComposeRec`, `ForgetBack.lean`), whose first
      component is `GenChain.comp₁ = DerivSkel.card c.nodes` — the *card of the
      node set*, `SubtypeTNodes.lean`;
    * `GenChain.measure`'s first component is `GenChain.npromoAt`, the older
      polarity-split **sum**, which `SubtypeTWitness.npromoAt_rises` proves can rise
      across an ADT-argument descent.

    Both survive because the bridge that joins them,
    `MLt.of_card_le_of_descends_normalised`, takes the card bound separately and
    **discards the first component of the `Descends`/`MLe` it is handed**.  So
    `measure` is only ever read on its last two components, where `npromoAt` is
    harmless; it is what `Descends`, `MLe` and `Normalised` are stated in.

    On those last two components: `comp₂`/`comp₃` are inflated only by entering a
    substitution block and by promoting one, and each of those consumes an
    ADT-unfolding node — which is what the *key*'s `comp₁` pays for. -/
noncomputable def GenChain.measure {D : DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx}
    {p : Variance} {a b : Value} (c : GenChain D Δ Γ p a b) : Nat × Nat × Nat :=
  (c.npromoAt, c.decl, c.mass)

/-- **The measure of a single element**, in the same shape as a chain's. -/
noncomputable def Gen.measure {D : DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx}
    {p : Variance} {a b : Value} (g : Gen D Δ Γ p a b) : Nat × Nat × Nat :=
  (g.npromoAt, g.declSize, g.mass)

@[simp] theorem GenChain.measure_single {D : DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx}
    {p : Variance} {a b : Value} (g : Gen D Δ Γ p a b) :
    (GenChain.single g).measure = g.measure := rfl

@[simp] theorem GenChain.measure_cons {D : DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx}
    {p : Variance} {a b c : Value} (g : Gen D Δ Γ p a b)
    (t : GenChain D Δ Γ p b c) :
    (GenChain.cons g t).measure =
      (g.measure.1 + t.measure.1, g.measure.2.1 + t.measure.2.1,
        g.measure.2.2 + t.measure.2.2) := rfl

/-! ### The forgettability state's measure

`ForgetState.measure` used to live here, with `c.npromoAt + hf.npromo` as its
first component.  Since the stamped-measure migration reached the `F` side it is
the **card of the node set** the state can still reach, so it is defined in
`BC.Proofs.SubtypeTNodes` alongside `GenChain.comp₁` — `DerivSkel` is not in
scope in this module. -/

/-- Building the lexicographic comparison `termination_by` needs, from the
    three-way case analysis every recursive call performs: either `comp₁` drops,
    or it ties and `comp₂` drops, or both tie and `comp₃` drops. -/
theorem measureLt {a₁ a₂ a₃ b₁ b₂ b₃ : Nat}
    (h : a₁ < b₁ ∨ (a₁ = b₁ ∧ (a₂ < b₂ ∨ (a₂ = b₂ ∧ a₃ < b₃)))) :
    Prod.Lex (· < ·) (Prod.Lex (· < ·) (· < ·))
      (a₁, a₂, a₃) (b₁, b₂, b₃) := by
  rcases h with h | ⟨he, h⟩
  · exact Prod.Lex.left _ _ h
  · subst he
    refine Prod.Lex.right _ ?_
    rcases h with h | ⟨he', h⟩
    · exact Prod.Lex.left _ _ h
    · subst he'; exact Prod.Lex.right _ h

/-! ### Stating a decrease

Every step of the construction proves the same three-way disjunction, and always
in one of three shapes: `comp₁` drops; `comp₁` does not rise and `comp₂` drops;
neither rises and `comp₃` drops.  `MLt` names the disjunction and the three
constructors below turn those shapes into it, so that a step only ever has to
exhibit plain (in)equalities on the three components. -/

/-- **The decrease every recursive call of the construction proves.** -/
def MLt (m m' : Nat × Nat × Nat) : Prop :=
  m.1 < m'.1 ∨ (m.1 = m'.1 ∧ (m.2.1 < m'.2.1 ∨ (m.2.1 = m'.2.1 ∧ m.2.2 < m'.2.2)))

/-- `comp₁` alone orders the step. -/
theorem MLt.of_lt₁ {m m' : Nat × Nat × Nat} (h : m.1 < m'.1) : MLt m m' :=
  Or.inl h

/-- `comp₁` does not rise and `comp₂` orders the step. -/
theorem MLt.of_lt₂ {m m' : Nat × Nat × Nat} (h₁ : m.1 ≤ m'.1)
    (h₂ : m.2.1 < m'.2.1) : MLt m m' := by
  rcases Nat.lt_or_ge m.1 m'.1 with h | h
  · exact Or.inl h
  · exact Or.inr ⟨Nat.le_antisymm h₁ h, Or.inl h₂⟩

/-- Neither `comp₁` nor `comp₂` rises and `comp₃` orders the step. -/
theorem MLt.of_lt₃ {m m' : Nat × Nat × Nat} (h₁ : m.1 ≤ m'.1)
    (h₂ : m.2.1 ≤ m'.2.1) (h₃ : m.2.2 < m'.2.2) : MLt m m' := by
  rcases Nat.lt_or_ge m.1 m'.1 with h | h
  · exact Or.inl h
  refine Or.inr ⟨Nat.le_antisymm h₁ h, ?_⟩
  rcases Nat.lt_or_ge m.2.1 m'.2.1 with h' | h'
  · exact Or.inl h'
  · exact Or.inr ⟨Nat.le_antisymm h₂ h', h₃⟩

/-- The form `termination_by` needs. -/
theorem MLt.toLex {m m' : Nat × Nat × Nat} (h : MLt m m') :
    Prod.Lex (· < ·) (Prod.Lex (· < ·) (· < ·)) m m' := measureLt h

/-! ### Stating a descent

A *descent* — replacing a chain by the chain of one of its premises — never
raises any of the three components, and lowers `comp₂` or `comp₃`.  Which of the
two depends on the element: a real derivation shrinks (`comp₃`), a substitution
block loses a layer of its declared type (`comp₂`) while its premise mass stays
exactly the same.  `Descends` is that common postcondition, it adds
componentwise, and it implies `MLt`. -/

/-- **What one descent step gives.** -/
def Descends (m m' : Nat × Nat × Nat) : Prop :=
  m.1 ≤ m'.1 ∧ m.2.1 ≤ m'.2.1 ∧ m.2.2 ≤ m'.2.2 ∧
    (m.2.1 < m'.2.1 ∨ m.2.2 < m'.2.2)

theorem Descends.toMLt {m m' : Nat × Nat × Nat} (h : Descends m m') :
    MLt m m' := by
  obtain ⟨h₁, h₂, h₃, h₄⟩ := h
  rcases h₄ with h₄ | h₄
  · exact MLt.of_lt₂ h₁ h₄
  · exact MLt.of_lt₃ h₁ h₂ h₄

/-! ### Stating a normalisation step

Normalisation is *not* a descent.  `GenChain.handOut` strictly drops `comp₂`, but
it can **raise `comp₃`**: materialising a premise over a type variable, a literal
or `⊥` creates a real derivation of size 2 or 3 where the block charged the mass
of a `declOccW` of `0` (§45.12 of
`reports/report-main-subtype-trans-height-bound.md`).  So a normalisation step
gives only a *lexicographic* `≤` on the last two components — which is exactly
enough: a descent is lexicographically strict there, so descending and then
renormalising still orders the recursion. -/

/-- **What normalisation gives.**  `comp₁` does not rise, and the pair
    `(comp₂, comp₃)` does not rise lexicographically. -/
def MLe (m m' : Nat × Nat × Nat) : Prop :=
  m.1 ≤ m'.1 ∧ (m.2.1 < m'.2.1 ∨ (m.2.1 = m'.2.1 ∧ m.2.2 ≤ m'.2.2))

theorem MLe.rfl (m : Nat × Nat × Nat) : MLe m m :=
  ⟨Nat.le_refl _, Or.inr ⟨_root_.rfl, Nat.le_refl _⟩⟩

theorem MLe.trans {m m' m'' : Nat × Nat × Nat} (h : MLe m m') (h' : MLe m' m'') :
    MLe m m'' := by
  simp only [MLe] at h h' ⊢; omega

/-- The shape `GenChain.handOut` produces: `comp₂` strictly drops, `comp₃`
    unconstrained. -/
theorem MLe.of_lt₂ {m m' : Nat × Nat × Nat} (h₁ : m.1 ≤ m'.1)
    (h₂ : m.2.1 < m'.2.1) : MLe m m' := ⟨h₁, Or.inl h₂⟩

/-- The shape `GenChain.dropRefls` produces: nothing rises. -/
theorem MLe.of_le {m m' : Nat × Nat × Nat} (h₁ : m.1 ≤ m'.1)
    (h₂ : m.2.1 ≤ m'.2.1) (h₃ : m.2.2 ≤ m'.2.2) : MLe m m' := by
  simp only [MLe]; omega

/-- **A descent followed by renormalisation still orders the recursion.**  This
    is why `compose` may normalise at the head of every call: the descent it then
    performs is measured against the state it was *given*, not against the
    normalised one. -/
theorem Descends.trans_MLe {m m' m'' : Nat × Nat × Nat}
    (h : Descends m m') (h' : MLe m' m'') : MLt m m'' := by
  simp only [Descends] at h; simp only [MLe] at h'; simp only [MLt]; omega

/-- The same, when the descent is stated as an `MLt` (the ADT field case, where
    only `comp₁` moves). -/
theorem MLt.trans_MLe {m m' m'' : Nat × Nat × Nat}
    (h : MLt m m') (h' : MLe m' m'') : MLt m m'' := by
  simp only [MLt] at h ⊢; simp only [MLe] at h'; omega

/-- Descents add componentwise, which is how a chain's descent is assembled from
    its elements'. -/
theorem Descends.add {m₁ m₁' m₂ m₂' : Nat × Nat × Nat}
    (h₁ : Descends m₁ m₁') (h₂ : Descends m₂ m₂') :
    Descends (m₁.1 + m₂.1, m₁.2.1 + m₂.2.1, m₁.2.2 + m₂.2.2)
      (m₁'.1 + m₂'.1, m₁'.2.1 + m₂'.2.1, m₁'.2.2 + m₂'.2.2) := by
  simp only [Descends] at h₁ h₂ ⊢
  omega

/-! ## Refuted candidates

`comp₁` was first the size of the **union** of the ADT-unfolding node sets of the
derivations a state holds, which needed the state to carry pairwise-disjoint
*root* derivations and, for every derivation it also holds, the root containing
it (§22.3, §30).  Charging by polarity replaces it: a per-element sum is equal to
that union, because the only way two elements can reach the same premise is the
sandwich, and there they sit at opposite polarities and take disjoint halves
(`SubtypeVT.npromoAt_add_reverse`, §36–§39).  No roots are needed.

An earlier candidate still — charging a premise to a *pool* while nothing on the
chain descends from it and to the chain once something does — was recorded here
as a `MeasureState` record with four step lemmas.  It is **refuted** (§20, §21)
and has been removed so that nothing can be built on it.  §33 of
`reports/report-main-subtype-trans-height-bound.md` lists eleven such candidates;
read it before proposing another. -/

end BorrowCheck.BC
