/-
  Scratch.FreshAppend — the missing `Fresh` maintenance lemma for concatenation,
  and whether its hypothesis is available where it is needed.

  ⚠ `GenChain.Fresh.of_subperm` / `of_sublist` (`SubtypeTNodes.lean:1433, 1440`)
  are the only `Fresh` maintenance lemmas in the development and **both go
  downward**.  `FrozenGC.splice?` demands `k.Fresh` of a chain built by
  `GenChain.append` from three pieces of different provenance.
-/
import BorrowCheck.BC.Proofs.Transitivity.SubtypeTCompose

namespace BorrowCheck.BC
namespace FreshAppend

/-! ## §1 — the lemma.  It is easy; that was never the hard part. -/

/-- `GenChain.append` concatenates node lists.  ⚠ The development proves
    **nothing** about `GenChain.append` (measured: 10 users, 0 theorems); this is
    the first. -/
theorem GenChain.nodes_append {D : DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx}
    {p : Variance} : {a b d : Value} → (c₁ : GenChain D Δ Γ p a b) →
    (c₂ : GenChain D Δ Γ p b d) →
    (c₁.append c₂).nodes = c₁.nodes ++ c₂.nodes
  | _, _, _, .single g, c₂ => by
      simp only [GenChain.append, GenChain.nodes]
  | _, _, _, .cons g s, c₂ => by
      simp only [GenChain.append, GenChain.nodes, GenChain.nodes_append s c₂,
        List.append_assoc]

theorem GenChain.stamps_append {D : DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx}
    {p : Variance} {a b d : Value} (c₁ : GenChain D Δ Γ p a b)
    (c₂ : GenChain D Δ Γ p b d) :
    (c₁.append c₂).stamps = c₁.stamps ++ c₂.stamps := by
  simp only [GenChain.stamps, GenChain.nodes_append, DerivSkel.stamps,
    List.map_append]

/-- ✅ **THE MISSING LEMMA.**  Concatenation preserves `Fresh` exactly when the
    two stamp lists are disjoint. -/
theorem GenChain.Fresh.append {D : DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx}
    {p : Variance} {a b d : Value} {c₁ : GenChain D Δ Γ p a b}
    {c₂ : GenChain D Δ Γ p b d} (h₁ : c₁.Fresh) (h₂ : c₂.Fresh)
    (hd : ∀ x ∈ c₁.stamps, ∀ y ∈ c₂.stamps, x ≠ y) : (c₁.append c₂).Fresh := by
  simp only [GenChain.Fresh, GenChain.stamps_append]
  exact List.nodup_append.mpr ⟨h₁, h₂, hd⟩

/-- …and the converse, so the hypothesis is not merely sufficient: a `Fresh`
    concatenation **forces** the disjointness.  ⚠ So there is no weaker
    hypothesis to look for. -/
theorem GenChain.Fresh.append_iff {D : DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx}
    {p : Variance} {a b d : Value} (c₁ : GenChain D Δ Γ p a b)
    (c₂ : GenChain D Δ Γ p b d) :
    (c₁.append c₂).Fresh ↔
      c₁.Fresh ∧ c₂.Fresh ∧ ∀ x ∈ c₁.stamps, ∀ y ∈ c₂.stamps, x ≠ y := by
  simp only [GenChain.Fresh, GenChain.stamps_append]
  exact List.nodup_append

/-! ## §2 — is the hypothesis AVAILABLE at `splice?`'s three-piece append?

`k = ccw.1.append (.cons (Gen.base (.covariant hend)) pc.reverse)`.
Three pieces: the **current** half and the **promise** half, both extracted from
the entry chain `c`; and `hend`, which comes from the **forgettability
derivation** `hf`, not from `c` at all. -/

section Availability
variable {D : DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx} {α : Option Lifetime}
  {τp τc τp' τc' : Value} (hlc : LftGe Γ α α)
  (hp : SubtypeT D Δ Γ τp' τp) (hc : SubtypeT D Δ Γ τc τc')

/-- The entry chain, as in `Scratch/SpliceGuard.lean`. -/
def cE : GenChain D Δ Γ .covariant (.mutBorrow α τp τc) (.mutBorrow α τp' τc') :=
  .single (.base (.covariant (.mutBorrow rfl rfl hlc hp hc)))

/-- ✅ Its nodes are exactly the two premises', in order. -/
theorem cE_nodes : (cE hlc hp hc).nodes = hp.nodes ++ hc.nodes := by
  simp only [cE, GenChain.nodes, Gen.nodes, SubtypeVT.nodes_covariant,
    SubtypeT.nodes, SubtypeT.skel, DerivSkel.nodes_ordinary .mutBorrow rfl,
    List.map_cons, List.map_nil, List.flatten_cons, List.flatten_nil,
    List.append_nil]

/-- ✅✅ **The two CHAIN-DERIVED pieces are disjoint, and it follows from
    `c.Fresh` alone.**  So for those two the hypothesis of §1 is available —
    and the same argument serves the split's two halves, which are likewise
    both extracted from one `Fresh` parent. -/
theorem halves_disjoint (hfr : (cE hlc hp hc).Fresh) :
    ∀ x ∈ DerivSkel.stamps hp.nodes, ∀ y ∈ DerivSkel.stamps hc.nodes,
      x ≠ y := by
  have h : (DerivSkel.stamps (hp.nodes ++ hc.nodes)).Nodup := by
    simpa only [GenChain.Fresh, GenChain.stamps, cE_nodes] using hfr
  simp only [DerivSkel.stamps, List.map_append] at h
  exact (List.nodup_append.mp h).2.2

end Availability

/-! ## §3 — the middle piece: the hypothesis is NOT available, and why

`k`'s third stamp block is `hend.nodes`, drawn from the **forgettability**
derivation `hf`, which is not part of the chain `c` at all.

📐 **CONSTR.**  The development joins the two provenances in exactly one place —

```
ForgetState.nodes c hf = c.nodes ++ hf.nodes      -- SubtypeTNodes.lean:1002-1005
```

— and that join is consumed **only** through `DerivSkel.card`
(`ForgetState.comp₁`, `:1009-1012`), i.e. a count of **distinct** nodes, which
is insensitive to duplication.  It is never consumed through `Nodup`.  ⚠ There is
no `Fresh`-style predicate for a forget state anywhere in the development.

So the disjointness `hf`'s stamps would need is not merely unproved: the one
construct that brings `c` and `hf` together is built on a measure chosen so that
it **does not need it**.

`GenChain.Fresh.append_iff` above shows the disjointness is **necessary**, not
just sufficient — so there is no weaker hypothesis to retreat to.  What would
close it is a *stamping discipline covering the forgettability derivation*: the
birth stamps are assigned once by the entry stamping
(`SubtypeT.consAdt`'s and `adtStruct`'s carried `(s : Nat)`), and nothing states
that a `ForgettableT` premise reachable from the gate draws from the same
disjoint supply.

⚠ **I did not build a colliding witness.**  It would need a declaration with a
constructor, two `consAdt` derivations carrying the same stamp — one inside the
chain, one inside `hf` — and that is a construction, not a check.  What is
established here is that **nothing prevents it**. -/

end FreshAppend
end BorrowCheck.BC
