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
      cases hh : h.descMutLoanRight? with
      | none => exact none
      | some w =>
          obtain ⟨α, τ', build, hb, hfrg, hin, hnp, hsz, hnd⟩ := w
          exact some ⟨α, τ', build, hb, hfrg, .base hin, by
            refine ⟨?_, ?_⟩
            · simp only [Gen.measure, Gen.npromoAt, Gen.declSize, Gen.mass, Descends]
              exact ⟨hnp, Nat.le_refl _, Nat.le_of_lt hsz, Or.inr hsz⟩
            · simpa only [Gen.nodes] using hnd⟩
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

/-- **The whole chain ends in `Subtype-MutableLoan-Right`.**  Reaches the last
    element by a `cons`-recursion, weakening each front element to `Γ.kill α` as
    it is re-prepended, and returns the content chain `a → τ'` at the killed
    context together with the builder closure, `b = .mutLoan α τ'`, and the
    measure/node bounds that order the recursion.

    The rule's `ForgettableT` premise is **not** returned here — it sits at the
    last element's left end, and moving it to the chain's is `forgetBack`'s job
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
      | none => none
      | some w => by
          obtain ⟨α, τ', build, hb, c', hdesc, hnodes⟩ := w
          exact some ⟨α, τ', build, hb,
            .cons (g.mono (Ctx.Le.kill_self Γ α)) c',
            Descends.consChainMono g (Ctx.Le.kill_self Γ α) hdesc,
            by simp only [GenChain.nodes, Gen.nodes_mono]
               exact append_sublist_append (List.Sublist.refl _) hnodes⟩

end BorrowCheck.BC
