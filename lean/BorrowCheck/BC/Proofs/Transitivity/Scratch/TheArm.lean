import BorrowCheck.BC.Proofs.Transitivity.Scratch.ForgetBackChainR

/-! # ⛔⛔⛔ THE ARM ITSELF — `composeFuel`'s CASCADE FALL-THROUGH, WITH ITS FULL BINDER LIST

Every route this session explored terminates here: `SubtypeTCompose.lean:2114`, `| none => sorry`.
This module states **what the missing arm must produce and from what**, so that a fresh session can
start **from the arm** instead of from the map.

⛔ **`SubtypeTCompose.lean` is a protected file and is NOT modified.**  The type below is stated
here, in `Scratch/`, from a read of the source.

## §A THE HOST, verbatim (`SubtypeTCompose.lean:1976`)

```lean
noncomputable def composeFuel (n₁ n₂ n₃ : Nat) {D : DeclCtx} {Δ : TyVarCtx}
    {Γ : LftCtx} {p : Variance} {a b : Value} (hD : D.WellFormed)
    (hwa : a.WellFormed D Δ) (hwb : b.WellFormed D Δ)
    (c : GenChain D Δ Γ p a b) (hr : c.Reachable) (hf : c.Fresh)
    (h₁ : c.comp₁ ≤ n₁) (h₂ : c.decl ≤ n₂) (h₃ : c.mass ≤ n₃) :
    SubtypeVT D Δ Γ p a b :=
  match GenChain.normaliseFullFlip (c.decl + 1) c (Nat.lt_succ_self _) with
  | .inl g => g.1.denote
  | .inr w => …cascade…   | none => sorry        -- ⛔ line 2114
termination_by (n₁, n₂, n₃)
```

## §B WHAT IS IN SCOPE AT THE `sorry`

1. `hD`, `hwa`, `hwb`, `c`, `hr : c.Reachable`, `hf : c.Fresh`, `h₁ h₂ h₃` — the host's own binders.
2. ⭐ **`w`** — the **right** injection of `GenChain.normaliseFullFlip`, i.e. (`PushFlip.lean:350`,
   verbatim) a
   ```lean
   { c' : GenChain D Δ Γ p a b //
       MLe c'.measure c.measure ∧ c'.Normal ∧ c'.NoRefl ∧
       (∀ s ∈ c'.roots, Roots.Covers c.roots s) ∧ c'.nodes.Subperm c.nodes ∧
       c'.FlipFree ∧ ∀ S : GenKinds, c.AllUses S → c'.AllUses S }
   ```
   ⇒ ⭐⭐ the chain is **Normal, NoRefl, FlipFree**, root-covered and node-subperm'd, at a measure
   `MLe` the original's.  ⛔ **These are the arm's real hypotheses and they are usually forgotten.**
3. ⭐ **the recursion**, in the shape every sibling arm takes it:
   `fun c' hr' hf' hwa' hwb' hlt => composeFuel c'.comp₁ c'.decl c'.mass hD hwa' hwb' c' hr' hf' …`
   — i.e. exactly `ForgetBack.ComposeRec D Δ (c.comp₁, c.decl, c.mass)`, whose `MLt` premise is
   discharged at each call site by `fuelLt hlt h₁ h₂ h₃`.
4. ⛔ **the residue**: every preceding view returned `none`.

## §C ⭐⭐⭐ THE ARM, AS A TYPE

`MissingArm` (§1) is the fall-through's obligation with **all four** groups present.  ⭐ Note what it
is **not**: it is *not* `SubtypeVT` from nothing — it is `SubtypeVT` from a **normalised,
refl-free, flip-free** chain **plus a recursion callable strictly below**, on the residue where
nineteen views have already declined.

## §D ⭐ WHAT IS NOW KNOWN THAT WAS NOT, WHEN THIS ARM WAS LAST LOOKED AT

* ✅ **`Reachable`/`Fresh` are available at the shape the consumer builds** — and the sibling
  obligation's missing `Reachable` is a *consumer-side accident*, repairable at zero cost
  (`ForgetBackR.of_subtype_of_forgetBackR`).
* ⭐ **`comp₁` is a SET cardinality** (`DerivSkel.card = l.dedup.length`) ⇒ **duplication cannot
  raise it**; whether it strictly **drops** at the ADT rules is the live question.
* ⛔ **The value rank is unbounded at `Cons-Adt`/`Adt-Struct`** and **no arithmetic combination of
  value sizes survives** (`AdtValueDescent.FieldTypesBelowAdt`).
* ⛔ **A derivation rank cannot be attached to a `Prop`-quantified statement at all**
  (`RankErasure`, by `rfl`) — so the rank must live on the `Type` mirror, which is where
  `composeFuel` already is.
* ⛔ **The `Prop`-level structural route is dead by CONTENT** — at the four `Forgettable`-premise
  rules the `PartnerForget` residue **is the conjunct itself** (`PartnerForgetRows`).
* ⛔ **The forget-back cone is not an escape**: `forgetBackFuel` takes `gc : FrozenGC`, and
  `FrozenGC` carries `gcRec : ComposeRec` (`ForgetBackFuelDep`) ⇒ ⭐ **it routes back to this arm.**

⇒ ⭐⭐⭐ **Everything routes here.  This is the one arm.**
-/

namespace BorrowCheck.BC
namespace TheArm

/-! ## §1 — THE MISSING ARM, WITH ITS FULL BINDER LIST -/

/-- ⛔⛔⛔ **`composeFuel`'s cascade fall-through, as a type.**

    ⚠ Read the binder list, not the conclusion: the chain arrives **normalised**
    (`w`), the recursion arrives **callable strictly below** (`rec`), and the
    residue arrives as *"every view declined"* — which is the parameter
    `hResidue`, left abstract here because enumerating the nineteen views is
    `Scratch/Coverage.lean`'s job, not this statement's.

    ⭐ Instantiating `hResidue := fun _ => True` gives the **unconditional** arm —
    ⛔ strictly harder, and **not** what the cascade needs. -/
def MissingArm
    (hResidue : ∀ {D : DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx} {p : Variance}
      {a b : Value}, GenChain D Δ Γ p a b → Prop) : Type :=
  ∀ {D : DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx} {p : Variance} {a b : Value},
    D.WellFormed → a.WellFormed D Δ → b.WellFormed D Δ →
    (c : GenChain D Δ Γ p a b) → c.Reachable → c.Fresh →
    -- ⭐ the normalised witness, exactly `normaliseFullFlip`'s right injection
    (c' : GenChain D Δ Γ p a b) →
    MLe c'.measure c.measure → c'.Normal → c'.NoRefl → c'.FlipFree →
    (∀ s ∈ c'.roots, Roots.Covers c.roots s) →
    c'.nodes.Subperm c.nodes →
    (∀ S : GenKinds, c.AllUses S → c'.AllUses S) →
    -- ⛔ the residue: every preceding view declined
    hResidue c' →
    -- ⭐ the recursion, callable strictly below the host's own measure
    ComposeRec D Δ (c.comp₁, c.decl, c.mass) →
    SubtypeVT D Δ Γ p a b

/-- ⭐ The recursion parameter's shape, named on its own so the next reader does not
    have to reconstruct it from a call site: it is **exactly** the `ComposeRec`
    that `FrozenGC` carries, at the host's own measure. -/
def armRecShape (D : DeclCtx) (Δ : TyVarCtx) (m : Nat × Nat × Nat) : Type :=
  ComposeRec D Δ m

/-! ## §2 — ⛔ WHY I DID NOT ATTEMPT TO WRITE IT

⚠ The instruction was explicit: *"do not attempt to write it if it is not writable — a precisely
stated arm with its binder list is the deliverable."*

⛔ **It is not writable from what this lane has.**  The conclusion is `SubtypeVT D Δ Γ p a b` for a
chain on which **nineteen views have declined**, and the only tools that produce a `SubtypeVT` from
a chain are (i) the views themselves — all declined by hypothesis — and (ii) the recursion, which
requires exhibiting a **strictly smaller** chain that still denotes the same endpoints.  ⇒ ⭐ the
arm's content is precisely **a twentieth view**: a decomposition of a *normal, refl-free, flip-free*
chain that no existing view matches.
⛔ Constructing one is a **coverage** result, and coverage is `Scratch/Coverage.lean`'s and
laneScanW's territory, not this lane's.

## §3 ⭐ THE ONE QUESTION THAT WOULD MOVE IT
> ⭐ **Does `comp₁` strictly DROP at the ADT-unfolding rules?**
`comp₁` is a **set** cardinality, so duplication cannot raise it (laneScanW).  ⭐ If it strictly
drops there, the lexicographic first component pays at exactly the two rules where the value rank is
**provably unbounded** — ⇒ the measure question closes, and the arm becomes a coverage question
alone.  ⛔ If it ties, the arm needs a second component that does not exist.

⛔ **Doctrine 21**: `MissingArm` is a **statement**, not an inhabitant, and nothing here inhabits it.
-/

end TheArm
end BorrowCheck.BC

section Audit
#print axioms BorrowCheck.BC.TheArm.MissingArm
#print axioms BorrowCheck.BC.TheArm.armRecShape
end Audit
