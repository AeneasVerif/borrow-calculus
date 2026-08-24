/-
  BorrowCheck.BC.Proofs.Transitivity.MutLoanRight — the `Subtype-MutableLoan-Right`
  chain view.

  The fourth and last forget-back-gated rule (§42.6 of
  `reports/report-nodes-gate-agent.md`).  Unlike `Subtype-Bot` and the two
  `…-Dead-Right` rules — which carry *only* a `ForgettableT` and are therefore
  served by `GenChain.forgetGateBack?` alone — `Subtype-MutableLoan-Right`
  carries a **subtyping premise at the killed context** `Γ.kill α` as well, so
  composing a chain that ends in it needs a genuine `GC` child.

  This module builds that child.  The two halves are deliberately separate:

  * **here**, `GenChain.asMutLoanRight?` walks to the chain's last element and
    returns the content chain `a → τ'` **already transported to `Γ.kill α`** —
    the front elements by `Gen.mono (Ctx.Le.kill_self Γ α)`, the last one by the
    rule's own premise.  That transport is what removes the need for a
    `GenChain.snoc`/`append`: the `cons`-recursion re-prepends the (weakened)
    front elements as it unwinds, exactly as `GenChain.asMutLoanSame?` does.
  * **in `ForgetBack.lean`**, `GenChain.mutLoanRightForget?` transports the
    rule's `ForgettableT` premise from the last element's left end back to the
    chain's, through `forgetBack`.

  Keeping them apart is a module-ordering necessity: `GenChain.Reachable` must
  name the `GC` child, so the view producing it has to precede
  `SubtypeTReachable`, while `forgetBack` follows it.
-/
import BorrowCheck.BC.Proofs.Transitivity.GenNodes

namespace BorrowCheck.BC

/-! ## The element view

The last element of the chain applies `Subtype-MutableLoan-Right`:

```
    SubtypeT D Δ (Γ.kill α) τ τ'    ForgettableT D Δ Γ true τ
    ─────────────────────────────────────────────────────────
              SubtypeT D Δ Γ τ (.mutLoan α τ')
```

so the view exposes both premises, plus a **builder closure** (§40.1) that
re-applies the rule at a new left end `x` given the two premises there.  The
closure is what lets the handler stay variance-polymorphic: only the `covariant`
arm is filled, and at the other two variances the same right end reads as a
*left* end of the reversed derivation — a different rule set, answered `none`. -/

/-- **A single derivation, viewed as `Subtype-MutableLoan-Right`.**  `none` on
    every other rule, and at every variance but `covariant`.

    The subtyping premise is returned at `Γ.kill α`; the builder takes a
    replacement for it (at the same killed context) together with a
    `ForgettableT` at the new left end. -/
def SubtypeVT.descMutLoanRight? {D : DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx}
    {p : Variance} {a b : Value} (h : SubtypeVT D Δ Γ p a b) :
    Option ((α : Option Lifetime) ×' (τ' : Value) ×'
      ({x : Value} → SubtypeVT D Δ (Γ.kill α) p x τ' →
        ForgettableT D Δ Γ true x → SubtypeVT D Δ Γ p x b) ×'
      PLift (b = .mutLoan α τ') ×' ForgettableT D Δ Γ true a ×'
      { h' : SubtypeVT D Δ (Γ.kill α) p a τ' //
        h'.npromo ≤ h.npromo ∧ h'.size < h.size ∧ h'.nodes.Sublist h.nodes }) := by
  cases h with
  | covariant h₀ =>
      cases h₀ with
      | mutLoanRight hv hv' hsub hfrg =>
          subst hv
          exact some ⟨_, _,
            fun {_} hx hfx => (SubtypeVT.castEnds rfl hv'.symm
              (.covariant (.mutLoanRight rfl rfl hx.out_cov hfx))).1,
            ⟨hv'⟩, hfrg,
            ⟨.covariant hsub,
              by simp only [SubtypeVT.npromo, SubtypeT.npromo]; omega,
              by simp only [SubtypeVT.size, SubtypeT.size]; omega,
              by simp only [SubtypeVT.nodes_covariant]
                 rw [SubtypeT.nodes_mutLoanRight]
                 exact List.sublist_append_left _ _⟩⟩
      | _ => exact none
  | contravariant _ => exact none
  | invariant _ _ => exact none

/-- The last element of a chain, viewed as a mutable-loan introduction at the
    killed context.  Only a `base` element can be one.

    ⚠ Kept **variance-polymorphic**: `cases` on a `Gen` at a fixed variance fails
    on the `flip` constructor (§41.6). -/
noncomputable def Gen.asMutLoanRightLast? {D : DeclCtx} {Δ : TyVarCtx}
    {Γ : LftCtx} {p : Variance} {a b : Value} (g : Gen D Δ Γ p a b) :
    Option ((α : Option Lifetime) ×' (τ' : Value) ×'
      ({x : Value} → SubtypeVT D Δ (Γ.kill α) p x τ' →
        ForgettableT D Δ Γ true x → SubtypeVT D Δ Γ p x b) ×'
      PLift (b = .mutLoan α τ') ×' ForgettableT D Δ Γ true a ×'
      { g' : Gen D Δ (Γ.kill α) p a τ' //
        Descends g'.measure g.measure ∧ g'.nodes.Sublist g.nodes }) := by
  cases g with
  | base h =>
      exact h.descMutLoanRight?.map (fun w =>
        ⟨w.1, w.2.1, w.2.2.1, w.2.2.2.1, w.2.2.2.2.1, .base w.2.2.2.2.2.1, by
          refine ⟨?_, ?_⟩
          · simp only [Gen.measure, Gen.npromoAt, Gen.declSize, Gen.mass,
              Descends]
            exact ⟨w.2.2.2.2.2.2.1, Nat.le_refl _,
              Nat.le_of_lt w.2.2.2.2.2.2.2.1, Or.inr w.2.2.2.2.2.2.2.1⟩
          · simpa only [Gen.nodes] using w.2.2.2.2.2.2.2.2⟩)
  | subst _ _ _ _ _ _ _ _ _ _ _ _ _ => exact none
  | declSub _ _ _ _ _ _ _ _ _ _ _ _ _ => exact none
  | flip _ => exact none
  | both _ _ => exact none

/-! ## The chain view

The content chain lives at `Γ.kill α`, so the front elements are weakened as
they are re-prepended.  The measure and the node list are both invariant under
that weakening (`Gen.npromoAt_mono`, `Gen.declSize_mono`, `Gen.mass_mono`,
`Gen.nodes_mono`), so the bounds go through exactly as in the unkilled case. -/

/-- Extending a chain's front by a **weakened** `cons g` preserves a `Descends`
    on the tail — the killed-context analogue of `Descends.consChain`. -/
theorem Descends.consChainMono {D : DeclCtx} {Δ : TyVarCtx} {Γ Γ' : LftCtx}
    {p : Variance} {a m b b' : Value} (g : Gen D Δ Γ p a m) (hΓ : Ctx.Le Γ Γ')
    {c' : GenChain D Δ Γ' p m b'} {t : GenChain D Δ Γ p m b}
    (h : Descends c'.measure t.measure) :
    Descends (GenChain.cons (g.mono hΓ) c').measure (GenChain.cons g t).measure := by
  simp only [GenChain.measure_cons, Gen.measure, g.npromoAt_mono hΓ,
    g.declSize_mono hΓ, g.mass_mono hΓ]
  simp only [Descends, GenChain.measure] at h ⊢
  omega

/-! ### §64 — measure invariance of chain weakening

Row 3 needs the *whole tail* weakened, not just the front element.
`GenChain.measure_mono` is **pre-existing** (`Step/Loans.lean:309`); only the
element-level statement was missing. -/

/-- **Weakening a single element does not move its measure.** -/
theorem Gen.measure_mono {D : DeclCtx} {Δ : TyVarCtx} {Γ Γ' : LftCtx}
    {p : Variance} {a b : Value} (g : Gen D Δ Γ p a b) (hΓ : Ctx.Le Γ Γ') :
    (g.mono hΓ).measure = g.measure := by
  simp only [Gen.measure, g.npromoAt_mono hΓ, g.declSize_mono hΓ,
    g.mass_mono hΓ]

/-! ### §64 — Row 3: `Subtype-MutableLoan-Right` followed by COMPARISONS

§63.10.3(3) read this row as a **context** obligation and concluded that "the
only two routes are (i) `forgetBack` carrying the gate across the element, or
(ii) a `Ctx.Le` strengthening that does not exist".

⚠ **Route (ii) exists.**  `Ctx.Le.kill_le` (`Proofs/Subtyping.lean:1288`) says
exactly `LftLe Γ α β → Ctx.Le (Γ.kill α) (Γ.kill β)`, which is what transports
`Subtype-MutableLoan-Right`'s premise from the loan it created to the outer
lifetime of a following `Subtype-MutableLoan` comparison.  The row is therefore
**not** a context problem.

What it is instead is a **measure** problem at the *pair* level: the transport is
a commuting conversion that moves the gate one place right at **equal** total
size (`mutLoanRight _ _ h hf ↦ 1 + h.size + hf.size` and `SubtypeT.size_mono`
preserves `h.size`), so `SubtypeT.PairRewrite`'s `hsize : … < …` cannot carry it
and `SubtypeT.pairRewrite?` is the wrong home — the same lesson as §63.3, in the
opposite direction.

The right home is the **chain** view, where the gate does not move at all: the
comparisons after it are absorbed by `GenChain.asMutLoan?` in one step, and the
whole run is weakened to `Γ.kill β` at once.  Concretely, `asMutLoanRight?`'s
`cons` case gains a second alternative — if the tail is not itself gated but the
*head* is the gate and the tail is a structural comparison chain, read the loan
off the tail's right end.  The view's **type is unchanged**, so
`GenChain.Reachable.mutLoanRight` and `composeMutLoanRight` need no edit at all:
the new child is reachable by the very same constructor.

Which rules can actually follow the gate is settled by the same enumeration row
2 uses (`SubtypeT.botSucc_of_bot_left`'s method): `Subtype-MutableLoan-Right`
concludes at `&mut^α τ'`, and of the rules admitting a `&mut` left endpoint,
`-Dead-Left` is §62.2 row 4 (already in the scan), the three introductions are
read at the chain's *last* element, `-Refl` is removed by `NoRefl`, the gates are
row 4 — leaving **`Subtype-MutableLoan` alone**, which is what this handles. -/

/-- **Shifting the gate to the comparison's outer lifetime.**  Cases on the
    variance only — `Subtype-MutableLoan-Right` is a covariant rule, and at the
    other two variances `asMutLoanRightLast?` is `none` anyway, so declining
    there loses nothing.

    Returns the context weakening `Ctx.Le (Γ.kill α) (Γ.kill β)` supplied by
    `Ctx.Le.kill_le`, together with the builder that re-applies the rule at `β`. -/
noncomputable def Gen.mutLoanRightShift? {D : DeclCtx} {Δ : TyVarCtx}
    {Γ : LftCtx} {p : Variance} {b : Value} (α β : Option Lifetime)
    (τ'' : Value) (hb : b = .mutLoan β τ'')
    (hlc : LftComp Γ p.reverse α β) :
    Option (PLift (Ctx.Le (Γ.kill α) (Γ.kill β)) ×'
      ({x : Value} → SubtypeVT D Δ (Γ.kill β) p x τ'' →
        ForgettableT D Δ Γ true x → SubtypeVT D Δ Γ p x b)) := by
  cases p with
  | covariant =>
      exact some ⟨⟨Ctx.Le.kill_le hlc⟩, fun {_} hx hfx =>
        (SubtypeVT.castEnds rfl hb.symm
          (.covariant (.mutLoanRight rfl rfl hx.out_cov hfx))).1⟩
  | contravariant => exact none
  | invariant => exact none

/-- **The whole chain ends in `Subtype-MutableLoan-Right`.**  Reaches the last
    element by a `cons`-recursion, weakening each front element to `Γ.kill α` as
    it is re-prepended, and returns the content chain `a → τ'` at the killed
    context together with the builder closure, `b = .mutLoan α τ'`, and the
    measure/node bounds that order the recursion.

    ⚠ Since §64 the `cons` case has a **second alternative** (row 3): when the
    tail is not gated but the head *is* the gate and the tail is a structural
    `Subtype-MutableLoan` chain `&mut^α τ' → &mut^β τ''`, the loan is read off
    the tail's right end instead.  The gate's premise moves from `Γ.kill α` to
    `Γ.kill β` by `Ctx.Le.kill_le`, and the comparison chain from `Γ` to
    `Γ.kill β` by `Ctx.Le.kill_self`; both weakenings leave the measure and the
    node list fixed, so the bounds are the same `Descends.add` as everywhere
    else.

    The rule's `ForgettableT` premise is **not** returned here — it sits at the
    gate element's left end, and moving it to the chain's is `forgetBack`'s job
    (`GenChain.mutLoanRightForget?`, `ForgetBack.lean`). -/
noncomputable def GenChain.asMutLoanRight? {D : DeclCtx} {Δ : TyVarCtx}
    {Γ : LftCtx} {p : Variance} : {a b : Value} → (c : GenChain D Δ Γ p a b) →
    Option ((α : Option Lifetime) ×' (τ' : Value) ×'
      ({x : Value} → SubtypeVT D Δ (Γ.kill α) p x τ' →
        ForgettableT D Δ Γ true x → SubtypeVT D Δ Γ p x b) ×'
      PLift (b = .mutLoan α τ') ×'
      { c' : GenChain D Δ (Γ.kill α) p a τ' //
        Descends c'.measure c.measure ∧ c'.nodes.Sublist c.nodes })
  | _, _, .single g =>
      match g.asMutLoanRightLast? with
      | none => none
      | some w =>
          some ⟨w.1, w.2.1, w.2.2.1, w.2.2.2.1, .single w.2.2.2.2.2.1,
            w.2.2.2.2.2.2.1, w.2.2.2.2.2.2.2⟩
  | _, _, .cons g t =>
      match t.asMutLoanRight? with
      | some w =>
          some ⟨w.1, w.2.1, w.2.2.1, w.2.2.2.1,
            .cons (g.mono (Ctx.Le.kill_self Γ w.1)) w.2.2.2.2.1,
            Descends.consChainMono g (Ctx.Le.kill_self Γ w.1) w.2.2.2.2.2.1,
            by simp only [GenChain.nodes, Gen.nodes_mono]
               exact append_sublist_append (List.Sublist.refl _)
                 w.2.2.2.2.2.2⟩
      | none =>
          match g.asMutLoanRightLast?, t.asMutLoan? with
          | some wg, some wt => by
              have hmid : Value.mutLoan wg.1 wg.2.1
                  = Value.mutLoan wt.1 wt.2.1 :=
                wg.2.2.2.1.down.symm.trans wt.2.2.2.2.1.down
              have hα : wg.1 = wt.1 := by injection hmid
              have hτ : wg.2.1 = wt.2.1 := by injection hmid
              exact match Gen.mutLoanRightShift? (D := D) (Δ := Δ) (Γ := Γ)
                  (p := p) (b := _) wg.1 wt.2.2.1 wt.2.2.2.1
                  wt.2.2.2.2.2.1.down
                  (by rw [hα]; exact wt.2.2.2.2.2.2.1.down) with
                | none => none
                | some hs =>
                    some ⟨wt.2.2.1, wt.2.2.2.1, hs.2, wt.2.2.2.2.2.1,
                      .cons ((wg.2.2.2.2.2.1).mono hs.1.down)
                        (GenChain.castLeft hτ.symm
                          ((wt.2.2.2.2.2.2.2.1).mono
                            (Ctx.Le.kill_self Γ wt.2.2.1))).1,
                      by simp only [GenChain.measure_cons, Gen.measure_mono,
                           (GenChain.castLeft hτ.symm
                             ((wt.2.2.2.2.2.2.2.1).mono
                               (Ctx.Le.kill_self Γ wt.2.2.1))).2.1,
                           GenChain.measure_mono]
                         exact Descends.add wg.2.2.2.2.2.2.1
                           wt.2.2.2.2.2.2.2.2.1,
                      by simp only [GenChain.nodes, Gen.nodes_mono,
                           (GenChain.castLeft hτ.symm
                             ((wt.2.2.2.2.2.2.2.1).mono
                               (Ctx.Le.kill_self Γ wt.2.2.1))).2.2,
                           GenChain.nodes_mono]
                         exact append_sublist_append wg.2.2.2.2.2.2.2
                           wt.2.2.2.2.2.2.2.2.2⟩
          | _, _ => none

/-! ## §64 — the element facts

Row 2 of §63.10.3 needs to know that a `Subtype-MutableLoan-Right` element *is*
seen by this view, and that the chain view lifts over `cons`.  Both are the same
shape as their `Step/Loans.lean` counterparts; the positive element fact needs
§62.6's two tactic tokens because `descMutLoanRight?` `subst`s `hv`. -/

/-- **A `Subtype-MutableLoan-Right` element IS a gated loan introduction.**
    ⚠ Not `rfl`: `descMutLoanRight?` `subst`s `hv`. -/
theorem Gen.asMutLoanRightLast?_isSome_mutLoanRight {D : DeclCtx} {Δ : TyVarCtx}
    {Γ : LftCtx} {a b : Value} {α : Option Lifetime} {τ τ' : Value}
    (hv : a = τ) (hv' : b = .mutLoan α τ')
    (hsub : SubtypeT D Δ (Γ.kill α) τ τ') (hfrg : ForgettableT D Δ Γ true τ) :
    (Gen.asMutLoanRightLast? (Gen.base (Γ := Γ) (p := .covariant)
      (.covariant (.mutLoanRight hv hv' hsub hfrg)))).isSome = true := by
  subst hv; subst hv'; rfl

/-- A one-element chain ending in the gated introduction is one. -/
theorem GenChain.asMutLoanRight?_isSome_single {D : DeclCtx} {Δ : TyVarCtx}
    {Γ : LftCtx} {p : Variance} {a b : Value} (g : Gen D Δ Γ p a b)
    (hg : g.asMutLoanRightLast?.isSome = true) :
    (GenChain.asMutLoanRight? (GenChain.single g)).isSome = true := by
  simp only [GenChain.asMutLoanRight?]
  cases hc : g.asMutLoanRightLast? with
  | none => rw [hc] at hg; exact absurd hg (by simp)
  | some w => rfl

/-- **The gated introduction view lifts over `cons` unconditionally** — it reads
    the *last* element and re-prepends the front, weakened to `Γ.kill α`. -/
theorem GenChain.asMutLoanRight?_isSome_cons {D : DeclCtx} {Δ : TyVarCtx}
    {Γ : LftCtx} {p : Variance} {a m b : Value} (g : Gen D Δ Γ p a m)
    (t : GenChain D Δ Γ p m b) (ht : t.asMutLoanRight?.isSome = true) :
    (GenChain.asMutLoanRight? (GenChain.cons g t)).isSome = true := by
  simp only [GenChain.asMutLoanRight?]
  cases hc : t.asMutLoanRight? with
  | none => rw [hc] at ht; exact absurd ht (by simp)
  | some w => rfl

/-! ## §69 — R1: the same rule at **`contravariant`**

§68.3 recorded `Subtype-MutableLoan-Right` at `contravariant` as residue **R1**,
"no view reads it", because `SubtypeVT.descMutLoanRight?` is `covariant`-only by
construction.  ⚠ That is right about `descMutLoanRight?` and wrong about the
*rule*: the reduction §55 found for the three bare-forgettability gates applies
here verbatim.

A `contravariant` chain `a → b` denotes `SubtypeT D Δ Γ b a`, whose **right** end
is `a` — the chain's *left* endpoint.  So the rule that concludes the composite
is the one the chain's **first** element applies, and `a = &mut^α τ'`.  Reading
it there gives, at the element's right end `m`, the rule's two premises
`SubtypeT D Δ (Γ.kill α) m τ'` and `ForgettableT D Δ Γ true m`; the composite
needs the same two at `b`, and

* the **subtyping** premise travels by *reversing the tail*: `t` runs `m → b` at
  `contravariant`, i.e. denotes `b ≤ … ≤ m`, so `GenChain.reverseAux` — the
  accumulator lift of `Gen.flip`, which is exactly the `snoc` this needs and the
  development does not have — folds it in front of the single element
  `m → τ'` and yields a **covariant** chain `b → τ'` at `Γ.kill α`.  The tail is
  weakened to `Γ.kill α` first, by `Ctx.Le.kill_self`, exactly as the covariant
  view re-prepends its front elements;
* the **forgettability** premise travels by `forgetBack` on `t.reverse`, which is
  literally what `GenChain.forgetGateFront?` already does (`ForgetBack.lean`).

So there is no contravariant copy of anything: one element view, one accumulator
reversal, and the covariant `F` machinery unchanged. -/

/-- Reversal with an accumulator does not move `comp₁`. -/
theorem GenChain.reverseAux_npromoAt {D : DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx}
    {p : Variance} {d : Value} : {m b : Value} → (t : GenChain D Δ Γ p m b) →
    (acc : GenChain D Δ Γ p.reverse m d) →
    (GenChain.reverseAux t acc).npromoAt = t.npromoAt + acc.npromoAt
  | _, _, .single g, acc => by
      simp only [GenChain.reverseAux, GenChain.npromoAt, Gen.npromoAt]
  | _, _, .cons g t, acc => by
      rw [GenChain.reverseAux, GenChain.reverseAux_npromoAt t (.cons g.flip acc)]
      simp only [GenChain.npromoAt, Gen.npromoAt]
      omega

/-- …nor `comp₂`. -/
theorem GenChain.reverseAux_decl {D : DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx}
    {p : Variance} {d : Value} : {m b : Value} → (t : GenChain D Δ Γ p m b) →
    (acc : GenChain D Δ Γ p.reverse m d) →
    (GenChain.reverseAux t acc).decl = t.decl + acc.decl
  | _, _, .single g, acc => by
      simp only [GenChain.reverseAux, GenChain.decl, Gen.declSize]
  | _, _, .cons g t, acc => by
      rw [GenChain.reverseAux, GenChain.reverseAux_decl t (.cons g.flip acc)]
      simp only [GenChain.decl, Gen.declSize]
      omega

/-- …nor `comp₃`. -/
theorem GenChain.reverseAux_mass {D : DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx}
    {p : Variance} {d : Value} : {m b : Value} → (t : GenChain D Δ Γ p m b) →
    (acc : GenChain D Δ Γ p.reverse m d) →
    (GenChain.reverseAux t acc).mass = t.mass + acc.mass
  | _, _, .single g, acc => by
      simp only [GenChain.reverseAux, GenChain.mass, Gen.mass]
  | _, _, .cons g t, acc => by
      rw [GenChain.reverseAux, GenChain.reverseAux_mass t (.cons g.flip acc)]
      simp only [GenChain.mass, Gen.mass]
      omega

/-- **Reversal permutes the node occurrences**, it does not lose or add any.
    ⚠ Only a `Perm`, never a `Sublist`: the elements come out in the opposite
    order.  `GenChain.Fresh` survives it (`GenChain.Fresh.of_subperm`). -/
theorem GenChain.reverseAux_nodes_perm {D : DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx}
    {p : Variance} {d : Value} : {m b : Value} → (t : GenChain D Δ Γ p m b) →
    (acc : GenChain D Δ Γ p.reverse m d) →
    (GenChain.reverseAux t acc).nodes.Perm (t.nodes ++ acc.nodes)
  | _, _, .single g, acc => by
      simp only [GenChain.reverseAux, GenChain.nodes, Gen.nodes]
      exact List.Perm.refl _
  | _, _, .cons g t, acc => by
      refine List.Perm.trans
        (GenChain.reverseAux_nodes_perm t (.cons g.flip acc)) ?_
      simp only [GenChain.nodes, Gen.nodes]
      rw [← List.append_assoc]
      exact List.Perm.append_right _ List.perm_append_comm

/-! ### §76 — ROUTE-INDEPENDENT CHAIN ALGEBRA

⚠ **Everything in this section is independent of how the contravariant and
invariant polarities are eventually covered.**  It was written while building a
`Subtype-MutableLoan-Right` mirror arm at `contravariant` (§75); that arm has
been **retired**, because reversing a contravariant chain to `covariant` and
flip-pushing it lands on §64's covariant row-3 shape, which is already claimed.
These eleven declarations are the part of that work that survives the retirement,
and they close two gaps the development had on its own merits.

**Gap 1 — there is no `snoc`.**  `SubtypeTGen.lean:427` records it: "there is
none, and a `GenChain` has no empty case for one to recurse into".
`GenChain.append` (`SubtypeTGen.lean:440`) is the only concatenation.

⚠ `GenChain.append_nodes`, `append_decl` and `append_mass` **do exist** — in
`Transitivity/ForgetCoverage.lean:3566–3596`, i.e. in the *main* tree, not in
`Scratch/`.  They are nevertheless unusable here: `ForgetCoverage` is strictly
**downstream** of this module (`ForgetCoverage → CovBaseResidue → … →
ComposeArms → ForgetBack → SubtypeTReachable → MutLoanRight`).  `append_npromoAt`
exists **nowhere**.  So the situation is *"exists but out of scope"*, not *"does
not exist"*.  The four `snoc_*` facts below are exact equalities.

**Gap 2 — `GenChain.reverse` had no measure lemmas**, only `reverseAux` did
(§69, above).  ⚠ That matters: a design that covers `composeFuel`'s body at
`covariant` only, by reversing contravariant chains, needs a **fourth**
(polarity-rank) measure component *precisely because reversal is exactly
measure-flat* — all three components equal, and the node list only permuted.
`reverse_measure_flat` and `reverse_comp₁_flat` are that justification, and they
were not previously available in the form the argument needs.

**Proper long-term home** for both families: beside `GenChain.append` and
`GenChain.reverse` in `SubtypeTGen.lean`, with `ForgetCoverage`'s three
`append_*` copies deleted.  They are here because that is where `reverseAux`'s
own measure lemmas already live (§69), and because moving them would touch
modules other workstreams hold. -/

/-- **Extending a chain on the right by one element.**  The `snoc` §41's module
    header records the development as lacking; `GenChain.append` supplies it. -/
def GenChain.snoc {D : DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx} {p : Variance}
    {a b d : Value} (c : GenChain D Δ Γ p a b) (g : Gen D Δ Γ p b d) :
    GenChain D Δ Γ p a d :=
  c.append (.single g)

/-- `snoc` does not move `comp₁`; it adds the new element's charge. -/
theorem GenChain.snoc_npromoAt {D : DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx}
    {p : Variance} {d : Value} : {a b : Value} → (c : GenChain D Δ Γ p a b) →
    (g : Gen D Δ Γ p b d) → (c.snoc g).npromoAt = c.npromoAt + g.npromoAt
  | _, _, .single e, g => by
      simp only [GenChain.snoc, GenChain.append, GenChain.npromoAt]
  | _, _, .cons e s, g => by
      have ih := GenChain.snoc_npromoAt s g
      simp only [GenChain.snoc, GenChain.append, GenChain.npromoAt] at ih ⊢
      omega

/-- …nor `comp₂`. -/
theorem GenChain.snoc_decl {D : DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx}
    {p : Variance} {d : Value} : {a b : Value} → (c : GenChain D Δ Γ p a b) →
    (g : Gen D Δ Γ p b d) → (c.snoc g).decl = c.decl + g.declSize
  | _, _, .single e, g => by
      simp only [GenChain.snoc, GenChain.append, GenChain.decl]
  | _, _, .cons e s, g => by
      have ih := GenChain.snoc_decl s g
      simp only [GenChain.snoc, GenChain.append, GenChain.decl] at ih ⊢
      omega

/-- …nor `comp₃`. -/
theorem GenChain.snoc_mass {D : DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx}
    {p : Variance} {d : Value} : {a b : Value} → (c : GenChain D Δ Γ p a b) →
    (g : Gen D Δ Γ p b d) → (c.snoc g).mass = c.mass + g.mass
  | _, _, .single e, g => by
      simp only [GenChain.snoc, GenChain.append, GenChain.mass]
  | _, _, .cons e s, g => by
      have ih := GenChain.snoc_mass s g
      simp only [GenChain.snoc, GenChain.append, GenChain.mass] at ih ⊢
      omega

/-- **`snoc` appends the new element's nodes**, exactly — no permutation is
    needed, unlike `reverseAux`. -/
theorem GenChain.snoc_nodes {D : DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx}
    {p : Variance} {d : Value} : {a b : Value} → (c : GenChain D Δ Γ p a b) →
    (g : Gen D Δ Γ p b d) → (c.snoc g).nodes = c.nodes ++ g.nodes
  | _, _, .single e, g => by
      simp only [GenChain.snoc, GenChain.append, GenChain.nodes]
  | _, _, .cons e s, g => by
      have ih := GenChain.snoc_nodes s g
      simp only [GenChain.snoc, GenChain.append, GenChain.nodes] at ih ⊢
      rw [ih, List.append_assoc]

/-! #### §76 — `GenChain.reverse` is exactly measure-flat

The four `reverseAux_*` lemmas above (§69) are stated for the *accumulator*.
`GenChain.reverse` itself had none.  These four lift them, and the two
corollaries are the ones a polarity-rank measure component needs. -/

/-- Reversal does not move `comp₁`. -/
theorem GenChain.reverse_npromoAt {D : DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx}
    {p : Variance} :
    ∀ {a b : Value} (c : GenChain D Δ Γ p a b),
      c.reverse.npromoAt = c.npromoAt
  | _, _, .single g => by
      simp only [GenChain.reverse, GenChain.npromoAt, Gen.npromoAt]
  | _, _, .cons g t => by
      simp only [GenChain.reverse, GenChain.reverseAux_npromoAt,
        GenChain.npromoAt, Gen.npromoAt]
      omega

/-- …nor `comp₂`. -/
theorem GenChain.reverse_decl {D : DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx}
    {p : Variance} :
    ∀ {a b : Value} (c : GenChain D Δ Γ p a b), c.reverse.decl = c.decl
  | _, _, .single g => by
      simp only [GenChain.reverse, GenChain.decl, Gen.declSize]
  | _, _, .cons g t => by
      simp only [GenChain.reverse, GenChain.reverseAux_decl, GenChain.decl,
        Gen.declSize]
      omega

/-- …nor `comp₃`. -/
theorem GenChain.reverse_mass {D : DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx}
    {p : Variance} :
    ∀ {a b : Value} (c : GenChain D Δ Γ p a b), c.reverse.mass = c.mass
  | _, _, .single g => by
      simp only [GenChain.reverse, GenChain.mass, Gen.mass]
  | _, _, .cons g t => by
      simp only [GenChain.reverse, GenChain.reverseAux_mass, GenChain.mass,
        Gen.mass]
      omega

/-- **Reversal permutes the node occurrences**, it does not lose or add any —
    the top-level analogue of `GenChain.reverseAux_nodes_perm`. -/
theorem GenChain.reverse_nodes_perm {D : DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx}
    {p : Variance} :
    ∀ {a b : Value} (c : GenChain D Δ Γ p a b), c.reverse.nodes.Perm c.nodes
  | _, _, .single g => by
      simp only [GenChain.reverse, GenChain.nodes, Gen.nodes]
      exact List.Perm.refl _
  | _, _, .cons g t => by
      refine List.Perm.trans
        (GenChain.reverseAux_nodes_perm t (.single g.flip)) ?_
      simp only [GenChain.nodes, Gen.nodes]
      exact List.perm_append_comm

/-- **…so `comp₁` is flat too**, by antisymmetry over the permutation. -/
theorem GenChain.reverse_comp₁_flat {D : DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx}
    {p : Variance} {a b : Value} (c : GenChain D Δ Γ p a b) :
    c.reverse.comp₁ = c.comp₁ :=
  Nat.le_antisymm
    (DerivSkel.card_le_card_of_subset (GenChain.reverse_nodes_perm c).subset)
    (DerivSkel.card_le_card_of_subset
      (GenChain.reverse_nodes_perm c).symm.subset)

/-- ⚠⚠ **The whole measure is flat under reversal.**  Nothing is paid, so a
    reversing step is **not** orderable by `MLt`: `MLt` demands a strict drop
    somewhere and `MLe.rfl` is the strongest thing available here.  Any design
    that reverses a chain inside `composeFuel` therefore needs an additional
    measure component, and — because reversal leaves all three of
    `(comp₁, comp₂, comp₃)` *equal* — that component can only be ordered
    lexicographically **after** them. -/
theorem GenChain.reverse_measure_flat {D : DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx}
    {p : Variance} {a b : Value} (c : GenChain D Δ Γ p a b) :
    c.reverse.measure = c.measure := by
  simp only [GenChain.measure, GenChain.reverse_npromoAt, GenChain.reverse_decl,
    GenChain.reverse_mass]

/-- **A single derivation, viewed as `Subtype-MutableLoan-Right` at the chain's
    FRONT.**  The mirror of `SubtypeVT.descMutLoanRight?`: `none` on every other
    rule, and at every variance but `contravariant`.

    The subtyping premise is returned at `Γ.kill α` **and at `p.reverse`** — the
    polarity the reversed tail runs at, so that the two compose without a cast.
    The builder takes a replacement for it at a new *right* end `x` together with
    a `ForgettableT` there. -/
def SubtypeVT.descMutLoanRightFirst? {D : DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx}
    {p : Variance} {a b : Value} (h : SubtypeVT D Δ Γ p a b) :
    Option ((α : Option Lifetime) ×' (τ' : Value) ×'
      ({x : Value} → SubtypeVT D Δ (Γ.kill α) p.reverse x τ' →
        ForgettableT D Δ Γ true x → SubtypeVT D Δ Γ p a x) ×'
      PLift (a = .mutLoan α τ') ×' ForgettableT D Δ Γ true b ×'
      { h' : SubtypeVT D Δ (Γ.kill α) p.reverse b τ' //
        h'.npromo ≤ h.npromo ∧ h'.size < h.size ∧ h'.nodes.Sublist h.nodes }) := by
  cases h with
  | covariant _ => exact none
  | contravariant h₀ =>
      cases h₀ with
      | mutLoanRight hv hv' hsub hfrg =>
          subst hv
          exact some ⟨_, _,
            fun {_} hx hfx => (SubtypeVT.castEnds hv'.symm rfl
              (.contravariant (.mutLoanRight rfl rfl hx.out_cov hfx))).1,
            ⟨hv'⟩, hfrg,
            ⟨.covariant hsub,
              by simp only [SubtypeVT.npromo, SubtypeT.npromo]; omega,
              by simp only [SubtypeVT.size, SubtypeT.size]; omega,
              by simp only [Variance.reverse, SubtypeVT.nodes_covariant,
                   SubtypeVT.nodes_contravariant]
                 rw [SubtypeT.nodes_mutLoanRight]
                 exact List.sublist_append_left _ _⟩⟩
      | _ => exact none
  | invariant _ _ => exact none

/-- The first element of a chain, viewed as a mutable-loan introduction at the
    killed context.  Only a `base` element can be one.

    ⚠ Kept **variance-polymorphic**: `cases` on a `Gen` at a fixed variance fails
    on the `flip` constructor (§41.6). -/
noncomputable def Gen.asMutLoanRightFirst? {D : DeclCtx} {Δ : TyVarCtx}
    {Γ : LftCtx} {p : Variance} {a b : Value} (g : Gen D Δ Γ p a b) :
    Option ((α : Option Lifetime) ×' (τ' : Value) ×'
      ({x : Value} → SubtypeVT D Δ (Γ.kill α) p.reverse x τ' →
        ForgettableT D Δ Γ true x → SubtypeVT D Δ Γ p a x) ×'
      PLift (a = .mutLoan α τ') ×' ForgettableT D Δ Γ true b ×'
      { g' : Gen D Δ (Γ.kill α) p.reverse b τ' //
        Descends g'.measure g.measure ∧ g'.nodes.Sublist g.nodes }) := by
  cases g with
  | base h =>
      exact h.descMutLoanRightFirst?.map (fun w =>
        ⟨w.1, w.2.1, w.2.2.1, w.2.2.2.1, w.2.2.2.2.1, .base w.2.2.2.2.2.1, by
          refine ⟨?_, ?_⟩
          · simp only [Gen.measure, Gen.npromoAt, Gen.declSize, Gen.mass,
              Descends]
            exact ⟨w.2.2.2.2.2.2.1, Nat.le_refl _,
              Nat.le_of_lt w.2.2.2.2.2.2.2.1, Or.inr w.2.2.2.2.2.2.2.1⟩
          · simpa only [Gen.nodes] using w.2.2.2.2.2.2.2.2⟩)
  | subst _ _ _ _ _ _ _ _ _ _ _ _ _ => exact none
  | declSub _ _ _ _ _ _ _ _ _ _ _ _ _ => exact none
  | flip _ => exact none
  | both _ _ => exact none

/-- **The whole chain BEGINS with `Subtype-MutableLoan-Right`.**  One head match,
    then the tail reversed in front of the rule's own premise.

    ⚠ Not recursive, unlike `GenChain.asMutLoanRight?`: the gate sits at the
    chain's head, so *this view* has nothing to search for — the same asymmetry
    `GenChain.forgetGateFront?` has against `GenChain.forgetGateBack?`.

    ⭐⭐ **RULE 39 — NAME YOUR PARTNER.  This view is the HEAD-ONLY half of a
    head-only/scan PAIR.**  Its scanning partner is
    `GenChain.asMutLoanRightFirstScan?` (immediately below), which *is* recursive
    and finds a `mutLoanRight` gate at depth ≥ 2.  ⛔ **`composeMutLoanRightContra`
    guards on the SCAN, not on this view**, and `ViewFires`' contravariant arm is
    `headIsGated ∨ (GenChain.asMutLoanRightFirstScan? c).isSome`.
    ⚠ **Do not infer anything about the ARM from this view's non-recursiveness.**
    A statement that is true of `asMutLoanRightFirst?` — including "head-only", and
    every `= none` fact resting on it — need not be true of the arm, and reading it
    as if it were cost this development two retracted results.

    The rule's `ForgettableT` premise is **not** returned here — it sits at the
    head element's right end, and moving it to the chain's is `forgetBack`'s job
    (`GenChain.mutLoanRightForgetFront?`, `ForgetBack.lean`). -/
noncomputable def GenChain.asMutLoanRightFirst? {D : DeclCtx} {Δ : TyVarCtx}
    {Γ : LftCtx} {p : Variance} : {a b : Value} → (c : GenChain D Δ Γ p a b) →
    Option ((α : Option Lifetime) ×' (τ' : Value) ×'
      ({x : Value} → SubtypeVT D Δ (Γ.kill α) p.reverse x τ' →
        ForgettableT D Δ Γ true x → SubtypeVT D Δ Γ p a x) ×'
      PLift (a = .mutLoan α τ') ×'
      { c' : GenChain D Δ (Γ.kill α) p.reverse b τ' //
        Descends c'.measure c.measure ∧ c'.nodes.Subperm c.nodes })
  | _, _, .single g =>
      match g.asMutLoanRightFirst? with
      | none => none
      | some w =>
          some ⟨w.1, w.2.1, w.2.2.1, w.2.2.2.1, .single w.2.2.2.2.2.1,
            w.2.2.2.2.2.2.1, w.2.2.2.2.2.2.2.subperm⟩
  | _, _, .cons g t =>
      match g.asMutLoanRightFirst? with
      | none => none
      | some w => by
          refine some ⟨w.1, w.2.1, w.2.2.1, w.2.2.2.1,
            GenChain.reverseAux (t.mono (Ctx.Le.kill_self Γ w.1))
              (.single w.2.2.2.2.2.1), ?_, ?_⟩
          · have hd := w.2.2.2.2.2.2.1
            simp only [Descends, GenChain.measure,
              Gen.measure, GenChain.reverseAux_npromoAt, GenChain.reverseAux_decl,
              GenChain.reverseAux_mass, GenChain.npromoAt_mono,
              GenChain.decl_mono, GenChain.mass_mono, GenChain.npromoAt,
              GenChain.decl, GenChain.mass] at hd ⊢
            omega
          · refine List.Subperm.trans
              (GenChain.reverseAux_nodes_perm
                (t.mono (Ctx.Le.kill_self Γ w.1)) _).subperm ?_
            simp only [GenChain.nodes, GenChain.nodes_mono]
            refine List.Subperm.trans
              (List.Subperm.append (List.Subperm.refl _)
                (w.2.2.2.2.2.2.2.subperm)) ?_
            exact List.perm_append_comm.subperm


/-! ### §69b — the SCANNING contravariant front view (promoted from
    `Scratch/ContraScan.lean`, §75/§79).  Same return type as
    `GenChain.asMutLoanRightFirst?`; extends it from HEAD-ONLY to SCANNING so a
    contravariant `mutLoanRight` gate behind comparisons is still found.  Lives
    here (upstream of `Scratch/GlobalCoverage`) so the coverage marker
    `gatedAtClaimedEnd` can name it without a `Scratch/`→`Scratch/` edge. -/

/-- **Re-applying the rule at the chain's own left end.**  `some` at
    `contravariant` only.  Returns the context weakening supplied by
    `Ctx.Le.kill_le` together with the builder. -/
noncomputable def Gen.mutLoanRightFirstShift? {p : Variance} {a : Value}
    (α β : Option Lifetime) (σ : Value) (ha : a = .mutLoan α σ)
    (hlc : LftComp Γ p.reverse α β) :
    Option (PLift (Ctx.Le (Γ.kill β) (Γ.kill α)) ×'
      ({x : Value} → SubtypeVT D Δ (Γ.kill α) p.reverse x σ →
        ForgettableT D Δ Γ true x → SubtypeVT D Δ Γ p a x)) := by
  cases p with
  | covariant => exact none
  | contravariant =>
      exact some ⟨⟨Ctx.Le.kill_le (show LftLe Γ β α from hlc)⟩, fun {_} hx hfx =>
        (SubtypeVT.castEnds ha.symm rfl
          (.contravariant (.mutLoanRight rfl rfl hx.out_cov hfx))).1⟩
  | invariant => exact none

/-- ✅ **ADOPTED (was "THE PROPOSAL").**  `GenChain.asMutLoanRightFirst?` extended
    from HEAD-ONLY to SCANNING.  Identical return type; identical behaviour
    wherever the shipped head-only view answers `some` (§5).

    ⛔ RETIRED — this docstring read *"⚠⚠ **THE PROPOSAL.**"*  It is no longer a
    proposal: this declaration lives in the **main** tree, `composeMutLoanRightContra`
    guards on it, `GlobalCoverage.GenChain.ViewFires`' contravariant arm is
    `headIsGated ∨ (GenChain.asMutLoanRightFirstScan? c).isSome`,
    `NoDeclSub.chain_asMutLoanRightFirstScan?_uses` is proved, and
    `GenChain.Reachable` has a constructor for its child. -/
noncomputable def GenChain.asMutLoanRightFirstScan? {p : Variance} :
    {a b : Value} → (c : GenChain D Δ Γ p a b) →
    Option ((α : Option Lifetime) ×' (τ' : Value) ×'
      ({x : Value} → SubtypeVT D Δ (Γ.kill α) p.reverse x τ' →
        ForgettableT D Δ Γ true x → SubtypeVT D Δ Γ p a x) ×'
      PLift (a = .mutLoan α τ') ×'
      { c' : GenChain D Δ (Γ.kill α) p.reverse b τ' //
        Descends c'.measure c.measure ∧ c'.nodes.Subperm c.nodes })
  | _, _, .single g =>
      match g.asMutLoanRightFirst? with
      | none => none
      | some w =>
          some ⟨w.1, w.2.1, w.2.2.1, w.2.2.2.1, .single w.2.2.2.2.2.1,
            w.2.2.2.2.2.2.1, w.2.2.2.2.2.2.2.subperm⟩
  | _, _, .cons g t =>
      match g.asMutLoanRightFirst? with
      | none =>
          -- ⚠⚠ THE NEW ARM: the gate is deeper in the chain.
          match g.asMutLoanB?, GenChain.asMutLoanRightFirstScan? t with
          | some wg, some wt => by
              have hmid : Value.mutLoan wg.2.2.1 wg.2.2.2.1
                  = Value.mutLoan wt.1 wt.2.1 :=
                wg.2.2.2.2.2.1.down.symm.trans wt.2.2.2.1.down
              have hα : wg.2.2.1 = wt.1 := by injection hmid
              have hτ : wg.2.2.2.1 = wt.2.1 := by injection hmid
              exact match Gen.mutLoanRightFirstShift? (D := D) (Δ := Δ) (Γ := Γ)
                  (p := p) (a := _) wg.1 wt.1 wg.2.1 wg.2.2.2.2.1.down
                  (by rw [← hα]; exact wg.2.2.2.2.2.2.1.down) with
                | none => none
                | some hs =>
                    some ⟨wg.1, wg.2.1, hs.2, wg.2.2.2.2.1,
                      GenChain.snoc (wt.2.2.2.2.1.mono hs.1.down)
                        (Gen.castEnds hτ rfl
                          ((wg.2.2.2.2.2.2.2.1.flip).mono
                            (Ctx.Le.kill_self Γ wg.1))).1,
                      by
                        have hdt := wt.2.2.2.2.2.1
                        have hdg := wg.2.2.2.2.2.2.2.2.1
                        simp only [Descends, GenChain.measure, Gen.measure,
                          GenChain.snoc_npromoAt, GenChain.snoc_decl,
                          GenChain.snoc_mass, GenChain.npromoAt_mono,
                          GenChain.decl_mono, GenChain.mass_mono,
                          GenChain.npromoAt, GenChain.decl, GenChain.mass,
                          (Gen.castEnds hτ rfl
                            ((wg.2.2.2.2.2.2.2.1.flip).mono
                              (Ctx.Le.kill_self Γ wg.1))).2.2.2.2.1,
                          (Gen.castEnds hτ rfl
                            ((wg.2.2.2.2.2.2.2.1.flip).mono
                              (Ctx.Le.kill_self Γ wg.1))).2.2.2.2.2.1,
                          (Gen.castEnds hτ rfl
                            ((wg.2.2.2.2.2.2.2.1.flip).mono
                              (Ctx.Le.kill_self Γ wg.1))).2.2.2.2.2.2,
                          Gen.npromoAt_mono, Gen.declSize_mono, Gen.mass_mono,
                          Gen.npromoAt, Gen.declSize, Gen.mass] at hdt hdg ⊢
                        omega,
                      by
                        rw [GenChain.snoc_nodes]
                        simp only [GenChain.nodes, GenChain.nodes_mono,
                          (Gen.castEnds hτ rfl
                            ((wg.2.2.2.2.2.2.2.1.flip).mono
                              (Ctx.Le.kill_self Γ wg.1))).2.2.2.1,
                          Gen.nodes_mono, Gen.nodes]
                        exact List.Subperm.trans
                          (List.Subperm.append wt.2.2.2.2.2.2
                            wg.2.2.2.2.2.2.2.2.2.subperm)
                          List.perm_append_comm.subperm⟩
          | _, _ => none
      | some w => by
          refine some ⟨w.1, w.2.1, w.2.2.1, w.2.2.2.1,
            GenChain.reverseAux (t.mono (Ctx.Le.kill_self Γ w.1))
              (.single w.2.2.2.2.2.1), ?_, ?_⟩
          · have hd := w.2.2.2.2.2.2.1
            simp only [Descends, GenChain.measure,
              Gen.measure, GenChain.reverseAux_npromoAt, GenChain.reverseAux_decl,
              GenChain.reverseAux_mass, GenChain.npromoAt_mono,
              GenChain.decl_mono, GenChain.mass_mono, GenChain.npromoAt,
              GenChain.decl, GenChain.mass] at hd ⊢
            omega
          · refine List.Subperm.trans
              (GenChain.reverseAux_nodes_perm
                (t.mono (Ctx.Le.kill_self Γ w.1)) _).subperm ?_
            simp only [GenChain.nodes, GenChain.nodes_mono]
            refine List.Subperm.trans
              (List.Subperm.append (List.Subperm.refl _)
                (w.2.2.2.2.2.2.2.subperm)) ?_
            exact List.perm_append_comm.subperm


/-! ### §69 — the element facts for the front view

The mirror of §64's, and the third **unconditional** chain lift in the
development: because the gate sits at the chain's *head*, the `cons` lift asks
nothing of the tail at all. -/

/-- **A contravariant `Subtype-MutableLoan-Right` element IS a gated loan
    introduction read at the front.**  ⚠ Not `rfl`: `descMutLoanRightFirst?`
    `subst`s `hv`. -/
theorem Gen.asMutLoanRightFirst?_isSome_mutLoanRight {D : DeclCtx} {Δ : TyVarCtx}
    {Γ : LftCtx} {a b : Value} {α : Option Lifetime} {τ τ' : Value}
    (hv : b = τ) (hv' : a = .mutLoan α τ')
    (hsub : SubtypeT D Δ (Γ.kill α) τ τ') (hfrg : ForgettableT D Δ Γ true τ) :
    (Gen.asMutLoanRightFirst? (Gen.base (Γ := Γ) (p := .contravariant)
      (.contravariant (.mutLoanRight hv hv' hsub hfrg)))).isSome = true := by
  subst hv; subst hv'; rfl

/-- A one-element chain beginning with the gated introduction is one. -/
theorem GenChain.asMutLoanRightFirst?_isSome_single {D : DeclCtx} {Δ : TyVarCtx}
    {Γ : LftCtx} {p : Variance} {a b : Value} (g : Gen D Δ Γ p a b)
    (hg : g.asMutLoanRightFirst?.isSome = true) :
    (GenChain.asMutLoanRightFirst? (GenChain.single g)).isSome = true := by
  simp only [GenChain.asMutLoanRightFirst?]
  cases hc : g.asMutLoanRightFirst? with
  | none => rw [hc] at hg; exact absurd hg (by simp)
  | some w => rfl

/-- **The front view lifts over `cons` unconditionally** — it reads the *first*
    element and folds the reversed tail in front of that element's own premise,
    so the tail is never inspected. -/
theorem GenChain.asMutLoanRightFirst?_isSome_cons {D : DeclCtx} {Δ : TyVarCtx}
    {Γ : LftCtx} {p : Variance} {a m b : Value} (g : Gen D Δ Γ p a m)
    (t : GenChain D Δ Γ p m b) (hg : g.asMutLoanRightFirst?.isSome = true) :
    (GenChain.asMutLoanRightFirst? (GenChain.cons g t)).isSome = true := by
  simp only [GenChain.asMutLoanRightFirst?]
  cases hc : g.asMutLoanRightFirst? with
  | none => rw [hc] at hg; exact absurd hg (by simp)
  | some w => rfl

end BorrowCheck.BC
