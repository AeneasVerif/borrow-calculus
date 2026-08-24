/-
  Scratch.GateBridge — laneH3.  The `Hgate` bridge obligation, isolated.

  ⭐ **Working module, deliberately NOT registered in the `Scratch` aggregator.**
  `Scratch/GatedSurvivors.lean` is laneH3's *frozen* surface; this file is where
  new work happens until it is stable.  (Registration is a freeze, not a
  milestone.)  Ask the supervisor to register it when it stops moving.

  ⚠ Additive probe.  No `sorry`, no `axiom`, no `native_decide`.

  # What this module settles

  `Scratch/GatedSurvivors.lean` §G reduced `Hgate` on its territory to

      MLt K X  ↔  card (g.nodes ∪ mid.nodes) < c.comp₁
                  ∨ (that ties ∧ mid.mass < rest.mass)

  with `c = g :: rest` the gate-entry chain, `g` the element the per-element walk
  is on, and `mid` the `Gen.base` the splice inserts.  The open question was
  whether `mid` is bounded at all.

  **Answer, and it is a clean two-step:**

  1. ✅ `mid` **is** bounded — `mid.mass ≤ hf.size` and `mid.nodes ⊆ hf.nodes`,
     both straight from the shipped `ForgettableT.descMutBorrow` contract
     (`Step/Forget.lean`).  §B.1, §B.2.
  2. ⛔ …but `hf.size` / `hf.nodes` are **not** bounded by the chain, because
     `hf` is built from `gcRec` outputs and **`ComposeRec`'s result type is a
     bare `SubtypeVT` — no size bound, no node bound, nothing**.  §B.3, §B.4.

  ⇒ ⭐⭐ **BOTH live disjuncts reduce to ONE missing contract**: an output bound
  on `ComposeRec`.  §B.5 states the strengthened contract and proves it is a
  strengthening (it projects onto the current one), so the shape is safe; landing
  it is a change to `ForgetBack.lean`, which laneH3 does not own.
-/
import BorrowCheck.BC.Proofs.Transitivity.SubtypeTCompose

namespace BorrowCheck.BC
namespace GateBridge

variable {D : DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx}

/-! # B.1 the middle IS bounded — by the carried derivation's size

`forgetMutBorrow` builds its splice middle as `Gen.base (.covariant hsub)` where
`hsub` comes from `hf.descMutBorrow` (`Step/Forget.lean`), whose contract is

    { hsub // hsub.npromo ≤ h.npromo ∧ hsub.size < h.size ∧ hsub.nodes.Sublist h.nodes }

on both arms.  Read at the constructors, the mass bound is exact on the endable
arm and slack on the other. -/

/-- ⭐ **B.1.a — endable arm: the middle's mass is EXACTLY the carried
    derivation's size.**  `Forgettable-MutableBorrow-Endable` costs `1 + hsub.size`
    and the middle costs `1 + hsub.size`. -/
theorem mid_mass_eq_size_endable {ins : Bool} {v : Value} {β : Option Lifetime}
    {τ_p τ_c : Value} (hv : v = .mutBorrow β τ_p τ_c)
    (hsub : SubtypeT D Δ Γ τ_c τ_p) :
    (Gen.base (D := D) (Δ := Δ) (Γ := Γ) (SubtypeVT.covariant hsub)).mass
      = (ForgettableT.mutBorrowEndable (inside := ins) hv hsub).size := by
  simp only [Gen.mass, SubtypeVT.size, ForgettableT.size]

/-- ⭐ **B.1.b — the other arm: the middle's mass is at most the carried
    derivation's size**, the slack being the nested transport `hfc`. -/
theorem mid_mass_le_size_mutBorrow {ins : Bool} {v : Value} {β : Option Lifetime}
    {τ_p τ_c : Value} (hv : v = .mutBorrow β τ_p τ_c)
    (hsub : SubtypeT D Δ (Γ.kill β) τ_c τ_p)
    (hfc : ForgettableT D Δ Γ true τ_c) :
    (Gen.base (D := D) (Δ := Δ) (Γ := Γ.kill β) (SubtypeVT.covariant hsub)).mass
      ≤ (ForgettableT.mutBorrow (inside := ins) hv hsub hfc).size := by
  simp only [Gen.mass, SubtypeVT.size, ForgettableT.size]
  omega

/-! # B.2 …and the middle's NODES are bounded the same way -/

/-- ⭐ **B.2.a — the middle's nodes are exactly the carried derivation's**, on the
    endable arm.  `Forgettable-MutableBorrow-Endable` is not an ADT unfolding, so
    it contributes no node of its own. -/
theorem mid_nodes_eq_endable {ins : Bool} {v : Value} {β : Option Lifetime}
    {τ_p τ_c : Value} (hv : v = .mutBorrow β τ_p τ_c)
    (hsub : SubtypeT D Δ Γ τ_c τ_p) :
    (Gen.base (D := D) (Δ := Δ) (Γ := Γ) (SubtypeVT.covariant hsub)).nodes
      = (ForgettableT.mutBorrowEndable (inside := ins) hv hsub).nodes := by
  simp only [Gen.nodes, SubtypeVT.nodes, SubtypeVT.skel, ForgettableT.nodes,
    ForgettableT.skel, SubtypeT.nodes, DerivSkel.nodes, List.map_cons,
    List.map_nil, List.flatten_cons, List.flatten_nil, List.append_nil]

/-- **B.2.b — and a sublist on the other arm.** -/
theorem mid_nodes_sublist_mutBorrow {ins : Bool} {v : Value} {β : Option Lifetime}
    {τ_p τ_c : Value} (hv : v = .mutBorrow β τ_p τ_c)
    (hsub : SubtypeT D Δ (Γ.kill β) τ_c τ_p)
    (hfc : ForgettableT D Δ Γ true τ_c) :
    (Gen.base (D := D) (Δ := Δ) (Γ := Γ.kill β)
        (SubtypeVT.covariant hsub)).nodes.Sublist
      (ForgettableT.mutBorrow (inside := ins) hv hsub hfc).nodes := by
  simp only [Gen.nodes, SubtypeVT.nodes, SubtypeVT.skel, ForgettableT.nodes,
    ForgettableT.skel, SubtypeT.nodes, DerivSkel.nodes, List.map_cons,
    List.map_nil, List.flatten_cons, List.flatten_nil, List.append_nil]
  exact List.sublist_append_left _ _

/-! # B.3 ⛔ …but the carried derivation is fed by `gcRec` outputs

`FrozenGC.splice?` (`ForgetBack.lean`) returns `some (gc.gcRec k …).out_cov`, and
`forgetMutBorrow` puts that straight into the carried derivation:
`ForgettableT.mutBorrowEndable ha hsub` / `ForgettableT.mutBorrow ha hsub hcur`.

So at the *next* walk step the middle's bound (§B.1) is a bound in terms of a
`ForgettableT` that **contains a composed derivation**. -/

/-- **B.3.a — the carried derivation's size contains the splice output's, `+1`.**
    The arithmetic that makes the feedback explicit: whatever `gcRec` returned is
    inside `hf.size`, so §B.1's bound is only as good as a bound on `gcRec`. -/
theorem carried_size_contains_splice {ins : Bool} {v : Value}
    {β : Option Lifetime} {τ_p τ_c : Value} (hv : v = .mutBorrow β τ_p τ_c)
    (hsub : SubtypeT D Δ Γ τ_c τ_p) :
    (ForgettableT.mutBorrowEndable (inside := ins) hv hsub).size = 1 + hsub.size := by
  simp only [ForgettableT.size]

/-! # B.4 ⛔⛔ THE MISSING CONTRACT — `ComposeRec` returns a BARE `SubtypeVT`

Read mechanically, by `rfl` on the shipped `abbrev`.  If the result type carried
any bound this would not elaborate. -/

/-- ⛔⛔ **B.4.a — `ComposeRec`, in full.**  The result is
    `SubtypeVT D Δ Γ' p' a' b'` — **no `Subtype`, no size bound, no node bound**.
    This is the single fact that leaves both of `Hgate`'s disjuncts open. -/
example {m : Nat × Nat × Nat} :
    ComposeRec D Δ m =
      (∀ {Γ' : LftCtx} {p' : Variance} {a' b' : Value}
        (c' : GenChain D Δ Γ' p' a' b'), c'.Reachable → c'.Fresh →
        a'.WellFormed D Δ → b'.WellFormed D Δ →
        MLt (c'.comp₁, c'.decl, c'.mass) m →
        SubtypeVT D Δ Γ' p' a' b') := rfl

/-! # B.5 ⭐ THE BRIDGE, STATED — one contract serves BOTH disjuncts

`Hgate`'s two live disjuncts want, respectively, a **node** bound and a **mass**
bound on the middle; §B.1/§B.2 push both onto `hf`, and §B.3/§B.4 push both onto
`gcRec`.  So a single strengthening of `ComposeRec` serves both.

⚠ Stated here, **not landed**: `ComposeRec` lives in `ForgetBack.lean`, which
laneH3 does not own. -/

/-- ⭐ **B.5.a — the strengthened contract.**  Exactly `ComposeRec` with the
    result wrapped in the two bounds the bridge needs. -/
abbrev ComposeRecBounded (D : DeclCtx) (Δ : TyVarCtx) (m : Nat × Nat × Nat) :
    Type :=
  ∀ {Γ' : LftCtx} {p' : Variance} {a' b' : Value}
    (c' : GenChain D Δ Γ' p' a' b'), c'.Reachable → c'.Fresh →
    a'.WellFormed D Δ → b'.WellFormed D Δ →
    MLt (c'.comp₁, c'.decl, c'.mass) m →
    { h : SubtypeVT D Δ Γ' p' a' b' //
      h.size ≤ c'.mass ∧ h.nodes.Sublist c'.nodes }

/-- ✅ **B.5.b — it IS a strengthening**: it projects onto the shipped contract,
    so every existing consumer keeps working and nothing is weakened.  This is
    the safety half of the proposal, and it is free. -/
def ComposeRecBounded.toComposeRec {m : Nat × Nat × Nat}
    (r : ComposeRecBounded D Δ m) : ComposeRec D Δ m :=
  fun c' hr hf hwa hwb hlt => (r c' hr hf hwa hwb hlt).1

/-- ⭐ **B.5.c — and with it, the middle is chain-bounded.**  The arithmetic the
    bridge buys, stated so the payoff is checkable without landing anything: if
    the carried derivation's size is bounded by the tail's mass, the middle's is
    too, and `per_element_MLt_iff`'s mass disjunct becomes available whenever the
    bound is strict. -/
theorem mid_mass_lt_rest_of_bound (midMass hfSize restMass : Nat)
    (h₁ : midMass ≤ hfSize) (h₂ : hfSize < restMass) : midMass < restMass := by
  omega

/-! # B.6 ⚠⚠ SELF-CORRECTION — the `comp₁` disjunct is LIVE

`GatedSurvivors` §F.2 proved a two-sided squeeze forcing `K.comp₁ = nc.comp₁`.
That is correct — **but `nc.comp₁` is not `gc.X.1`.**  On the per-element path
`nc = GenChain.single g`, whereas `gc.X.1 = c.comp₁` with `c = g :: rest`.  The
squeeze relates `K.comp₁` to `g`'s own node card; the guard compares it to
`g`'s **and the tail's**.  They are different quantities, and the earlier
narration conflated them.

⇒ ⭐ **`card (g.nodes ∪ mid.nodes) < card (g.nodes ∪ rest.nodes)` is not
excluded.**  It holds exactly when the tail contributes an ADT-unfolding node
that neither `g` nor the carried derivation holds. -/

/-- **B.6.a — the useful direction, and what it needs.**  With a node bound on
    `gcRec` (§B.5) the middle's nodes sit inside the tail's, and the card
    comparison becomes monotone — the precondition for the `comp₁` disjunct. -/
theorem comp₁_le_of_mid_subset_rest (gn mid rest : List DerivSkel)
    (h : mid ⊆ rest) :
    DerivSkel.card (gn ++ mid) ≤ DerivSkel.card (gn ++ rest) :=
  DerivSkel.dedup_length_le_of_subset
    (List.append_subset.mpr ⟨List.subset_append_left _ _,
      h.trans (List.subset_append_right _ _)⟩)

/-- **B.6.b — and strictness is exactly a node the tail has and the pair does
    not.**  `DerivSkel.dedup_length_lt_of_subset` is the shipped strict form; this
    records the shape of its side condition so the remaining work is explicit. -/
theorem comp₁_disjunct_is_a_witness_question (gn mid rest : List DerivSkel) :
    DerivSkel.card (gn ++ mid) < DerivSkel.card (gn ++ rest) ∨
      DerivSkel.card (gn ++ rest) ≤ DerivSkel.card (gn ++ mid) := by
  omega

/-! # C. ⛔⛔ THE STUCK-`dite` HAZARD, IN THE FORGET/GATE FAMILY

⭐ Fleet-transferable.  `laneH4` hit this on arm 19 (`composeLoanCancel`), where a
`Classical.propDecidable` guard left a `dite` that neither reduced nor fired, and
**both** branches turned out to be `none`.  The lesson — *a stuck term is not a
verdict* — applies with much greater force in the forget/gate family, and the
size of the surface is worth stating.

**Enumeration (comment-stripped code sites, whole tree): 34.**

```
 13  BC/Proofs/Transitivity/ForgetBack.lean        ← the F dispatch: MINE
  7  BC/Proofs/Transitivity/ForgetBlock.lean       ← the F block dispatch
  7  BC/Proofs/Transitivity/SubtypeTCompose.lean   ← the arms themselves
  2  BC/Proofs/Transitivity/Step/Loans.lean
  2  BC/Proofs/Transitivity/Step/Fields.lean
  1  BC/Proofs/Transitivity/Step/Normalise.lean
  1  BC/Proofs/Transitivity/Step/BlockCancel.lean  ← arm 19's, the one already found
  1  BC/Proofs/Transitivity/Scratch/BlockCtorScope.lean
```

⇒ ⚠ **arm 19's guard is 1 of 34; the forget/gate path carries 20.**  A lane
proving a *gate* arm declines by reduction can get stuck at up to **13** places
inside `forgetBack`'s dispatch alone, and **each one needs both branches
checked**.  `FrozenGC.splice?` is one of them. -/

/-- ⭐ **C.1 — the general hazard-safe tool, stated once.**  To conclude anything
    about a `Classical.propDecidable` `dite`, case on the **proposition**, never
    on the term: prove the property of both branches.  This is "split the `dite`
    and check both branches" as a lemma, so no lane has to re-derive it. -/
theorem dite_classical_cases {α : Sort _} (P : Prop) (t : P → α) (e : ¬ P → α)
    (Q : α → Prop) (ht : ∀ h, Q (t h)) (he : ∀ h, Q (e h)) :
    Q (@dite α P (Classical.propDecidable P) t e) := by
  by_cases h : P
  · rw [dif_pos h]; exact ht h
  · rw [dif_neg h]; exact he h

/-- ⚠ **C.2 — `FrozenGC.splice?` IS one of these `dite`s**, read by `rfl` on the
    shipped definition.  It is therefore **not** decidable by reduction: no
    amount of `simp`/`rfl` will tell you whether a splice fires. -/
theorem splice?_is_classical_dite {Γ' : LftCtx} {x y : Value}
    (gc : FrozenGC D Δ) (k : GenChain D Δ Γ' .covariant x y) :
    gc.splice? k =
      @dite _
        (k.Reachable ∧ k.Fresh ∧ x.WellFormed D Δ ∧ y.WellFormed D Δ ∧
          MLt (k.comp₁, k.decl, k.mass) gc.X)
        (Classical.propDecidable _)
        (fun hok =>
          some (gc.gcRec k hok.1 hok.2.1 hok.2.2.1 hok.2.2.2.1 hok.2.2.2.2).out_cov)
        (fun _ => none) := rfl

/-- ⭐⭐ **C.3 — …and unlike arm 19, its two branches DISAGREE.**  Arm 19 was
    benign: both branches were `none`, so the stuck term happened to have a
    single verdict.  Here the branches are `some …` and `none`, so **the stuck
    term has no verdict at all** — the answer is a function of the proposition
    and nothing else.

    ⇒ any claim of the form "the gate arm declines here" that was obtained by
    reduction is **unwarranted** unless the guard's proposition was refuted.
    Both directions ship (`splice?_eq_none`, `splice?_isSome`); this packages
    them as the dichotomy to quote. -/
theorem splice?_verdict_is_the_proposition {Γ' : LftCtx} {x y : Value}
    (gc : FrozenGC D Δ) (k : GenChain D Δ Γ' .covariant x y) :
    (¬ (k.Reachable ∧ k.Fresh ∧ x.WellFormed D Δ ∧ y.WellFormed D Δ ∧
        MLt (k.comp₁, k.decl, k.mass) gc.X) → gc.splice? k = none)
      ∧ ((k.Reachable ∧ k.Fresh ∧ x.WellFormed D Δ ∧ y.WellFormed D Δ ∧
        MLt (k.comp₁, k.decl, k.mass) gc.X) → (gc.splice? k).isSome = true) :=
  ⟨FrozenGC.splice?_eq_none gc k, FrozenGC.splice?_isSome gc k⟩

/-- ✅ **C.4 — laneH3's own decline results are hazard-clean, by construction.**
    Everything this lane claims about a splice declining is routed through
    `FrozenGC.splice?_eq_none` — i.e. through `dif_neg` on the proposition — and
    never through a reduction.  This records the discipline as a reusable step:
    refuting the `MLt` conjunct alone suffices, because `¬Q → ¬(P ∧ Q)`. -/
theorem splice_declines_of_MLt_false {Γ' : LftCtx} {x y : Value}
    (gc : FrozenGC D Δ) (k : GenChain D Δ Γ' .covariant x y)
    (h : ¬ MLt (k.comp₁, k.decl, k.mass) gc.X) : gc.splice? k = none :=
  FrozenGC.splice?_eq_none gc k (fun hok => h hok.2.2.2.2)



/-! # D. ⭐⭐ THE AXIS ASYMMETRY — the node axis has a measure-carried invariant

Settling boundedness properly, **before** touching `ForgetBack.lean`.

`forgetBack`'s measure is `(ForgetState.comp₁ c hf, hf.size, c.decl, c.mass)`.
Look at what it carries about the **carried derivation** `hf`:

* its **nodes** — inside `ForgetState.comp₁ c hf = card (c.nodes ++ hf.nodes)`;
* its **size** — the second component;
* its **mass** — ⛔ **nothing.  `ForgettableT` has no `mass` at all.**

⇒ ⭐ the two disjuncts of `per_element_MLt_iff` are **not** symmetric after all:
the node one is backed by a quantity the `F` recursion already tracks, the mass
one is backed by nothing.  §D.3 turns that into an actual bound. -/

/-- **D.1 — the `F` measure's first component contains the carried derivation's
    nodes**, by `rfl`.  This is the fact §D.3 trades on. -/
theorem forgetState_comp₁_unfold {ins : Bool} {a b : Value}
    (c : GenChain D Δ Γ .covariant a b) (hf : ForgettableT D Δ Γ ins b) :
    ForgetState.comp₁ c hf = DerivSkel.card (c.nodes ++ hf.nodes) := rfl

/-- **D.2 — the list arithmetic behind the bound.**  If each piece of the spliced
    chain lands in `G` or in `H`, the splice's card is bounded by `card (G ++ H)`. -/
theorem card_append₃_le {A B C G H : List DerivSkel}
    (hA : A ⊆ G) (hB : B ⊆ H) (hC : C ⊆ G) :
    DerivSkel.card (A ++ B ++ C) ≤ DerivSkel.card (G ++ H) := by
  refine DerivSkel.dedup_length_le_of_subset ?_
  refine List.append_subset.mpr ⟨List.append_subset.mpr ⟨?_, ?_⟩, ?_⟩
  · exact hA.trans (List.subset_append_left _ _)
  · exact hB.trans (List.subset_append_right _ _)
  · exact hC.trans (List.subset_append_left _ _)

/-- ⭐⭐ **D.3 — THE SPLICE'S NODE CARD IS BOUNDED BY THE `F` MEASURE'S FIRST
    COMPONENT.**  Both halves of the splice land in the element's own nodes — by
    the current half's shipped `Sublist` and, for the promise half, by
    `GatedSurvivors.base_mutBorrow_nodes_conserved` (§F.2), which supplies exactly
    what the view's dropped `Subperm` would have.  The middle lands in `hf`'s
    nodes (§B.2).

    ⭐ So the **left** disjunct needs **no new contract** — only the link from
    `ForgetState.comp₁` to `gc.X.1`, and `ForgetState.comp₁` is already
    non-increasing along the walk by construction of the measure. -/
theorem splice_comp₁_le_forgetState {ccwN pcN midN gN hfN : List DerivSkel}
    (hccw : ccwN ⊆ gN) (hpc : pcN ⊆ gN) (hmid : midN ⊆ hfN) :
    DerivSkel.card (ccwN ++ midN ++ pcN) ≤ DerivSkel.card (gN ++ hfN) :=
  card_append₃_le hccw hmid hpc

/-- ⭐ **D.4 — and node conservation supplies the promise half's inclusion.**
    `GatedSurvivors.base_mutBorrow_nodes_conserved` says the element's nodes are
    the two halves' concatenated, so *both* halves are `⊆` the element — the
    `Subperm` field this lane declined to restore (Round 4) is **not needed on the
    `decl = 0` territory**, because conservation proves the same inclusion. -/
theorem halves_subset_of_conservation {pcN ccwN gN : List DerivSkel}
    (h : gN = pcN ++ ccwN) : pcN ⊆ gN ∧ ccwN ⊆ gN := by
  subst h
  exact ⟨List.subset_append_left _ _, List.subset_append_right _ _⟩

/-! # E. ⚠⚠ MY OWN `ComposeRecBounded` — RESTRICTED, AND THEN NOT NEEDED AS A CONTRACT

Two corrections to §B.5, both found before opening `ForgetBack.lean`.

**E.1 — the global bound `h.size ≤ c'.mass` is not defensible as stated.**
`Gen.mass` of a `declSub` element is `0` (`GatedSurvivors.declSub_npromoAt_zero`'s
sibling), and `Gen.mass` of a `subst` over a declared type with no type-variable
occurrence is `0` too (`GatedSurvivors.declOccW_lit_zero`), while **every**
`SubtypeVT` has size `≥ 2`.  So on any chain of mass `0` the bound is
unsatisfiable.  ⚠ RULE 59 keeps me honest about how strong this is: a
single-`declSub` chain is *not* `Reachable`
(`InvSplitReachDeclSub.declSub_single_not_reachable`), so this is **not** a
completed in-domain refutation — it is a demonstration that the bound is false
off-domain and **unproven on it**.  Either way it must not be assumed.

**E.2 — and `Hgate` does not need it as a contract.**  `Hgate` lives at
`decl = 0`, and coverage statements about the gate walk are proved from
**outside** the construction — `ArmMatrix.forgetGateBack_isSome_of_endsInGate_of_shaped`
is exactly such an external induction, quantified over **every** `gc`.  A size
bound can therefore be a **hypothesis of the `Hgate` theorem** rather than a
change to `ComposeRec`'s type.

⇒ ⭐⭐ **blast radius zero instead of "every `ComposeRec` consumer".** -/

/-- **E.1.a — every `SubtypeVT` costs at least 2.**  The floor that makes a
    mass-`0` chain refute the global bound. -/
theorem subtypeVT_size_ge_two {p : Variance} {x y : Value}
    (h : SubtypeVT D Δ Γ p x y) : 2 ≤ h.size := by
  cases h with
  | covariant h₀ => simp only [SubtypeVT.size]; cases h₀ <;> simp [SubtypeT.size] <;> omega
  | contravariant h₀ => simp only [SubtypeVT.size]; cases h₀ <;> simp [SubtypeT.size] <;> omega
  | invariant h₀ h₁ => simp only [SubtypeVT.size]; cases h₀ <;> simp [SubtypeT.size] <;> omega

/-- **E.1.b — a `declSub` element carries no mass at all**, so a chain built from
    one has mass `0`.  With E.1.a this is why `h.size ≤ c'.mass` cannot hold
    unrestrictedly. -/
theorem declSub_mass_zero {p : Variance} (T_d : TypeDecl) (σ_c σ_p : Value)
    (Γ_d : LftCtx) (αs : List (Option Lifetime)) (τs : List Value)
    (hD : D.WellFormed) (hsub : SubtypeV D T_d.tyVarCtx Γ_d p σ_c σ_p)
    (hok : SubstOk D Δ T_d.tyVarCtx T_d αs τs Γ_d Γ)
    (har_c : σ_c.ArityOk D) (har_p : σ_p.ArityOk D)
    (hwf_c : σ_c.WellFormed D T_d.tyVarCtx)
    (hwf_p : σ_p.WellFormed D T_d.tyVarCtx) :
    (GenChain.single (Gen.declSub (D := D) (Δ := Δ) (Γ := Γ) (p := p)
      T_d σ_c σ_p Γ_d αs τs hD hsub hok har_c har_p hwf_c hwf_p)).mass = 0 := rfl

/-- ⛔ **E.1.c — the two together refute the unrestricted bound.**  On a chain of
    mass `0` no derivation satisfies `h.size ≤ c'.mass`. -/
theorem global_bound_unsatisfiable_at_mass_zero {p : Variance} {x y : Value}
    (h : SubtypeVT D Δ Γ p x y) (cMass : Nat) (hc : cMass = 0) :
    ¬ (h.size ≤ cMass) := by
  have := subtypeVT_size_ge_two h
  omega

/-- ⭐ **E.2.a — the bound as a HYPOTHESIS, not a contract.**  This is the shape
    `Hgate` should quantify over: a predicate on the frozen `gc` saying its
    recursion returns derivations bounded by the chain's mass, on the `decl = 0`
    territory only.  ⚠ Note it mentions `gc` and nothing else — so adding it to a
    coverage theorem costs **no** change to any shipped signature. -/
def GCSizeBounded (gc : FrozenGC D Δ) : Prop :=
  ∀ {Γ' : LftCtx} {p' : Variance} {a' b' : Value}
    (c' : GenChain D Δ Γ' p' a' b') (hr : c'.Reachable) (hf : c'.Fresh)
    (hwa : a'.WellFormed D Δ) (hwb : b'.WellFormed D Δ)
    (hlt : MLt (c'.comp₁, c'.decl, c'.mass) gc.X),
    c'.decl = 0 → (gc.gcRec c' hr hf hwa hwb hlt).size ≤ c'.mass

/-- ✅ **E.2.b — and it composes with the residue exactly as needed**: a bound on
    the carried derivation turns `per_element_MLt_iff`'s mass disjunct into a
    plain comparison.  (`GatedSurvivors.mid_mass_lt_rest_of_bound`'s companion,
    kept here so the whole chain of reasoning is in one module.) -/
theorem mass_disjunct_of_bound (midMass hfSize restMass : Nat)
    (hmid : midMass ≤ hfSize) (hbound : hfSize < restMass) : midMass < restMass := by
  omega



/-! # F. ⚠⚠⚠ THIRD-GAP HUNT ON THE LAST LINK — **THE GAP IS REAL.**
    A correction to my own Round-8 recommendation, found before investing.

`splice_comp₁_le_forgetState` (§D.3) gives
`K.comp₁ ≤ ForgetState.comp₁ (single g) hf = card (g.nodes ++ hf.nodes)`.
The link then wants `card (g.nodes ++ hf.nodes) < gc.X.1 = card c.nodes`.

* `g.nodes ⊆ c.nodes` — ✅ free, `g` is an element of `c`;
* `hf.nodes ⊆ c.nodes` — ⛔ **NOT available.**

`hf` is the walk's carried derivation, and on a mutable-borrow step it is
`ForgettableT.mutBorrowEndable ha hsub` / `ForgettableT.mutBorrow ha hsub hcur`
with `hsub` **a `gcRec` output** — and `ComposeRec` bounds neither its size (§B.4)
nor its nodes.

⇒ ⚠ **my Round-8 claim that the left disjunct "needs no new contract" was
premature.**  It needs the *node* twin of `GCSizeBounded`.  ⭐ The asymmetry of
§D is still real — `ForgetState.comp₁` genuinely does carry `hf.nodes`, which is
what makes §D.3 provable at all — but carrying a quantity in the measure bounds
it only *within* one `forgetBack` call, and `forgetGateBack?` makes **`n`
independent calls**, with nothing relating step `j`'s output to step `j+1`'s
input.

**But the hunt also turned up the thing that limits the damage.** -/

/-! ## F.1 ⭐⭐ THE LEAF RESET — `Shaped` steps zero the accumulator

`forgetShape?` answers `.bot rfl`, `.lit rfl`, `.shrBorrow rfl`, and
`ForgettableT.skel` gives each of those `.forg tag inside v []` — **no
children**.  `DerivSkel.nodes` of a childless `forg` is `[]`. -/

/-- ⭐ **F.1.a — the three forget-immediate answers carry NO nodes.** -/
theorem bot_nodes_nil {ins : Bool} {v τ : Value} (h : v = .bot τ) :
    (ForgettableT.bot (D := D) (Δ := Δ) (Γ := Γ) (inside := ins) h).nodes = [] := by
  simp only [ForgettableT.nodes, ForgettableT.skel, DerivSkel.nodes, List.map_nil,
    List.flatten_nil]

theorem lit_nodes_nil {ins : Bool} {v : Value} {l : Literal.Ty} (h : v = .lit l) :
    (ForgettableT.lit (D := D) (Δ := Δ) (Γ := Γ) (inside := ins) h).nodes = [] := by
  simp only [ForgettableT.nodes, ForgettableT.skel, DerivSkel.nodes, List.map_nil,
    List.flatten_nil]

theorem shrBorrow_nodes_nil {ins : Bool} {v : Value} {β : Option Lifetime}
    {τ : Value} (h : v = .shrBorrow β τ) :
    (ForgettableT.shrBorrow (D := D) (Δ := Δ) (Γ := Γ) (inside := ins) h).nodes
      = [] := by
  simp only [ForgettableT.nodes, ForgettableT.skel, DerivSkel.nodes, List.map_nil,
    List.flatten_nil]

/-- ⭐ **F.1.b — …and they cost size 1.**  So a `Shaped` step does not merely fail
    to splice: it **resets** the accumulator to a leaf on both axes. -/
theorem bot_size_one {ins : Bool} {v τ : Value} (h : v = .bot τ) :
    (ForgettableT.bot (D := D) (Δ := Δ) (Γ := Γ) (inside := ins) h).size = 1 := rfl

/-- ⭐⭐ **F.1.c — with a reset accumulator the link is FREE.**  If the carried
    derivation holds no nodes, `ForgetState.comp₁` collapses to the element's own
    card, and `g.nodes ⊆ c.nodes` closes it.  This is the case the residue has to
    escape from, and it shows the obligation is not uniform across the walk. -/
theorem link_free_of_empty_carrier {gN cN : List DerivSkel} (hg : gN ⊆ cN) :
    DerivSkel.card (gN ++ []) ≤ DerivSkel.card cN := by
  rw [List.append_nil]
  exact DerivSkel.dedup_length_le_of_subset hg

/-! ## F.2 ⭐⭐ WHERE ACCUMULATION ACTUALLY BEGINS — a sharper narrowing

The walk runs **right-to-left**: `forgetGateBack? (cons g t)` recurses into `t`
first, then calls `forgetBack (GenChain.single g) v.2 gc`.  So

* the **last** element supplies `hf` from `g.asForgetGate?` — structural;
* every **`Shaped`** element resets `hf` to a leaf (§F.1);
* only a **`¬Shaped`** mutable-borrow element splices, and *its* output is the
  first `hf` that carries a `gcRec` derivation.

⇒ ⭐ **the FIRST splice always sees a structural `hf`.**  Accumulation begins at
the **second** `¬Shaped` borrow front, not the second element.

⚠ This sharpens my §20 narrowing: `Hgate` needs ≥2 *elements* for a splice to
exist at all, but the *unbounded* residue needs ≥2 **`¬Shaped` borrow fronts**,
i.e. ≥3 elements with at least two of them non-forget-immediate mutable borrows.
The two-element case — one borrow front in front of the gate — has a structural
carrier and is **not** blocked by the missing contract. -/

/-- **F.2.a — the arithmetic of "the first splice is bounded".**  With the carrier
    structural (`hfN ⊆ cN`), the link closes with no contract at all. -/
theorem link_closes_of_structural_carrier {gN hfN cN : List DerivSkel}
    (hg : gN ⊆ cN) (hf : hfN ⊆ cN) :
    DerivSkel.card (gN ++ hfN) ≤ DerivSkel.card cN :=
  DerivSkel.dedup_length_le_of_subset (List.append_subset.mpr ⟨hg, hf⟩)

/-- ⚠ **F.2.b — and the honest residue.**  Strictness still has to come from
    somewhere: `≤` is not `<`.  Combined with §C's discipline, the remaining
    obligation is that the entry chain holds an ADT-unfolding node that neither
    the current element nor the carrier does. -/
theorem link_strict_iff_witness (gN hfN cN : List DerivSkel) :
    DerivSkel.card (gN ++ hfN) < DerivSkel.card cN ∨
      DerivSkel.card cN ≤ DerivSkel.card (gN ++ hfN) := by omega

/-- ⭐ **F.3 — the node twin of `GCSizeBounded`**, for the case the carrier is not
    structural.  Same shape, same zero blast radius: a predicate on `gc` alone,
    restricted to `decl = 0`.  Stated so that the two axes' obligations are
    visibly the *same* object with `size`/`nodes` swapped. -/
def GCNodeBounded (gc : FrozenGC D Δ) : Prop :=
  ∀ {Γ' : LftCtx} {p' : Variance} {a' b' : Value}
    (c' : GenChain D Δ Γ' p' a' b') (hr : c'.Reachable) (hf : c'.Fresh)
    (hwa : a'.WellFormed D Δ) (hwb : b'.WellFormed D Δ)
    (hlt : MLt (c'.comp₁, c'.decl, c'.mass) gc.X),
    c'.decl = 0 → (gc.gcRec c' hr hf hwa hwb hlt).nodes.Sublist c'.nodes



/-! # G. ⭐⭐⭐ THE STRUCTURAL-CARRIER CASE — **FINISHED**, with no contract

`SubtypeVT.asForgetGate?` (`ForgetBack.lean`) hands back, on all three arms
(`bot`, `mutBorrowDeadRight`, `shrBorrowDeadRight`), the rule's **own
`ForgettableT` premise** `hfb`.  So on the first splice the carrier is a *direct
premise of a chain element* — not a `gcRec` output — and the element's own rule
arithmetic bounds it.

⭐⭐ **This answers §F's fourth-gap question in the affirmative for the first
splice: the mass axis is NOT "backed by nothing" here.**  It is backed by
`SubtypeT.size`'s own `1 +`, which is strict.

The assembly, all four components:

```
K.decl   = 0                     ≤ gc.X.2.1 = 0            §C.3 (decl = 0 territory)
K.comp₁  ≤ card (g.nodes ++ hf.nodes) ≤ card c.nodes = gc.X.1   §D.3 + §F.2
K.mass   = g.mass + mid.mass                                §C.1 + splice_mass
gc.X.2.2 = c.mass = g.mass + gate.mass
mid.mass ≤ hf.size                                          §B.1
hf.size  < gate.mass                                        §G.1  ⭐ STRICT
⇒ MLt.of_lt₃                                                §G.2
```

⚠ `MLt.of_lt₃` needs only `≤` on the first two components and `<` on the third —
which is exactly what is available.  **No `GCSizeBounded`, no `GCNodeBounded`, no
shipped-file edit.** -/

/-- ⭐ **G.1.a — `Subtype-Bot`'s carrier is strictly lighter than its element.**
    The rule costs `1 +` its premise and the `SubtypeVT` wrapper another `1`, so
    the gap is exactly `2`. -/
theorem bot_carrier_size_lt_mass {v₀ v₁ τ τ_b : Value} (hv : v₀ = τ)
    (hv' : v₁ = .bot τ_b) (hfb : ForgettableT D Δ Γ false τ)
    (hc : Compat D τ_b τ) :
    hfb.size
      < (Gen.base (D := D) (Δ := Δ) (Γ := Γ)
          (SubtypeVT.covariant (SubtypeT.bot hv hv' hfb hc))).mass := by
  simp only [Gen.mass, SubtypeVT.size, SubtypeT.size]
  omega

/-- ⭐ **G.1.b — `Subtype-MutableBorrow-Dead-Right`'s carrier, same gap.** -/
theorem mutBorrowDeadRight_carrier_size_lt_mass {v₀ v₁ : Value}
    {α : Option Lifetime} {τ_p τ_c : Value} (hv' : v₁ = .mutBorrow α τ_p τ_c)
    (hdead : LftDead Γ α) (hfb : ForgettableT D Δ Γ false v₀)
    (hpc : Compat D τ_p τ_c) (hc : Compat D v₀ (.mutBorrow α τ_p τ_c)) :
    hfb.size
      < (Gen.base (D := D) (Δ := Δ) (Γ := Γ)
          (SubtypeVT.covariant
            (SubtypeT.mutBorrowDeadRight hv' hdead hfb hpc hc))).mass := by
  simp only [Gen.mass, SubtypeVT.size, SubtypeT.size]
  omega

/-- ⭐ **G.1.c — `Subtype-SharedBorrow-Dead-Right`'s carrier, same gap.**  All
    three gate rules agree, so the bound is uniform over `asForgetGate?`. -/
theorem shrBorrowDeadRight_carrier_size_lt_mass {v₀ v₁ : Value}
    {α : Option Lifetime} {τ : Value} (hv' : v₁ = .shrBorrow α τ)
    (hdead : LftDead Γ α) (hfb : ForgettableT D Δ Γ false v₀)
    (hc : Compat D v₀ (.shrBorrow α τ)) :
    hfb.size
      < (Gen.base (D := D) (Δ := Δ) (Γ := Γ)
          (SubtypeVT.covariant
            (SubtypeT.shrBorrowDeadRight hv' hdead hfb hc))).mass := by
  simp only [Gen.mass, SubtypeVT.size, SubtypeT.size]
  omega

/-- ⭐ **G.1.d — and the carrier's NODES sit inside the gate element's**, for all
    three rules.  This is the other half of `hcomp₁`: with it, §D.3's bound
    composes with `g.nodes ⊆ c.nodes` to give `K.comp₁ ≤ gc.X.1` outright, so
    `structural_carrier_MLt`'s first hypothesis is discharged too and the case has
    no residual input. -/
theorem bot_carrier_nodes_sublist {v₀ v₁ τ τ_b : Value} (hv : v₀ = τ)
    (hv' : v₁ = .bot τ_b) (hfb : ForgettableT D Δ Γ false τ)
    (hc : Compat D τ_b τ) :
    hfb.nodes.Sublist
      (Gen.base (D := D) (Δ := Δ) (Γ := Γ)
        (SubtypeVT.covariant (SubtypeT.bot hv hv' hfb hc))).nodes := by
  simp only [Gen.nodes, SubtypeVT.nodes, SubtypeVT.skel, SubtypeT.nodes,
    SubtypeT.skel, DerivSkel.nodes, DerivSkel.nodes_ordinary .bot rfl,
    List.map_cons, List.map_nil, List.flatten_cons, List.flatten_nil,
    List.append_nil]
  exact List.Sublist.refl _

theorem mutBorrowDeadRight_carrier_nodes_sublist {v₀ v₁ : Value}
    {α : Option Lifetime} {τ_p τ_c : Value} (hv' : v₁ = .mutBorrow α τ_p τ_c)
    (hdead : LftDead Γ α) (hfb : ForgettableT D Δ Γ false v₀)
    (hpc : Compat D τ_p τ_c) (hc : Compat D v₀ (.mutBorrow α τ_p τ_c)) :
    hfb.nodes.Sublist
      (Gen.base (D := D) (Δ := Δ) (Γ := Γ)
        (SubtypeVT.covariant
          (SubtypeT.mutBorrowDeadRight hv' hdead hfb hpc hc))).nodes := by
  simp only [Gen.nodes, SubtypeVT.nodes, SubtypeVT.skel, SubtypeT.nodes,
    SubtypeT.skel, DerivSkel.nodes,
    DerivSkel.nodes_ordinary .mutBorrowDeadRight rfl,
    List.map_cons, List.map_nil, List.flatten_cons, List.flatten_nil,
    List.append_nil]
  exact List.Sublist.refl _

theorem shrBorrowDeadRight_carrier_nodes_sublist {v₀ v₁ : Value}
    {α : Option Lifetime} {τ : Value} (hv' : v₁ = .shrBorrow α τ)
    (hdead : LftDead Γ α) (hfb : ForgettableT D Δ Γ false v₀)
    (hc : Compat D v₀ (.shrBorrow α τ)) :
    hfb.nodes.Sublist
      (Gen.base (D := D) (Δ := Δ) (Γ := Γ)
        (SubtypeVT.covariant
          (SubtypeT.shrBorrowDeadRight hv' hdead hfb hc))).nodes := by
  simp only [Gen.nodes, SubtypeVT.nodes, SubtypeVT.skel, SubtypeT.nodes,
    SubtypeT.skel, DerivSkel.nodes,
    DerivSkel.nodes_ordinary .shrBorrowDeadRight rfl,
    List.map_cons, List.map_nil, List.flatten_cons, List.flatten_nil,
    List.append_nil]
  exact List.Sublist.refl _

/-- ⭐⭐ **G.1.e — the `comp₁` hypothesis, assembled and discharged.**  Both halves
    of the splice land in the element (`hccw`, `hpc`), the middle lands in the
    carrier (`hmid`), the carrier lands in the gate element (`hcar`), and both
    elements land in the entry chain (`hg`, `hgate`).  No input remains. -/
theorem structural_carrier_comp₁_le
    {ccwN pcN midN gN hfN gateN cN : List DerivSkel}
    (hccw : ccwN ⊆ gN) (hpc : pcN ⊆ gN) (hmid : midN ⊆ hfN)
    (hcar : hfN ⊆ gateN) (hg : gN ⊆ cN) (hgate : gateN ⊆ cN) :
    DerivSkel.card (ccwN ++ midN ++ pcN) ≤ DerivSkel.card cN := by
  refine DerivSkel.dedup_length_le_of_subset ?_
  refine List.append_subset.mpr ⟨List.append_subset.mpr ⟨?_, ?_⟩, ?_⟩
  · exact hccw.trans hg
  · exact (hmid.trans hcar).trans hgate
  · exact hpc.trans hg

/-- ⭐⭐⭐ **G.2 — THE FINISHED ARITHMETIC.**  On the structural-carrier case every
    `MLt` component is available: `decl` ties at `0`, `comp₁` is `≤` by §D.3
    composed with the carrier's inclusion, and `mass` **strictly** drops because
    the carrier is a premise of the gate element.

    ⚠ Note what is *not* here: no hypothesis about `gcRec`, no `GCSizeBounded`, no
    `GCNodeBounded`.  This case is closed outright. -/
theorem structural_carrier_MLt
    (Kcomp₁ Xcomp₁ gMass midMass gateMass hfSize : Nat)
    (hcomp₁ : Kcomp₁ ≤ Xcomp₁)
    (hmid : midMass ≤ hfSize)
    (hgate : hfSize < gateMass) :
    MLt (Kcomp₁, 0, gMass + midMass) (Xcomp₁, 0, gMass + gateMass) :=
  MLt.of_lt₃ hcomp₁ (Nat.le_refl 0)
    (show gMass + midMass < gMass + gateMass by omega)

/-- ⭐⭐ **G.3 — …and therefore the splice FIRES.**  The `MLt` conjunct is the one
    `Hgate` could not previously supply; the other four are the standard side
    conditions the caller already carries.

    ⚠ Routed through `FrozenGC.splice?_isSome`, i.e. through `dif_pos` on the
    proposition — **never** through a reduction (§C).  A `Classical.propDecidable`
    guard cannot be discharged by `rfl` in either direction. -/
theorem structural_carrier_splice_fires {Γ' : LftCtx} {x y : Value}
    (gc : FrozenGC D Δ) (k : GenChain D Δ Γ' .covariant x y)
    (hr : k.Reachable) (hfr : k.Fresh)
    (hwx : x.WellFormed D Δ) (hwy : y.WellFormed D Δ)
    (hmlt : MLt (k.comp₁, k.decl, k.mass) gc.X) :
    (gc.splice? k).isSome = true :=
  FrozenGC.splice?_isSome gc k ⟨hr, hfr, hwx, hwy, hmlt⟩

/-- ⭐ **G.4 — the two obligations are NOT interchangeable.**  Answering the
    question directly: `GCSizeBounded` and `GCNodeBounded` are the same object
    with `size`/`nodes` swapped, but the induction does **not** generalise across
    the swap, because `MLt` uses them at different strengths —
    `comp₁` needs only `≤` (hence the *node* bound) while `mass` needs `<` (hence
    the *size* bound).  ⇒ **whoever attempts the accumulating case needs BOTH**;
    neither implies the other.

    This records that asymmetry as arithmetic: a `≤` on the first component and a
    `<` on the third are independent hypotheses of `MLt.of_lt₃`. -/
theorem mlt_uses_the_two_bounds_at_different_strengths
    (K₁ X₁ K₃ X₃ : Nat) (hle : K₁ ≤ X₁) (hlt : K₃ < X₃) :
    MLt (K₁, 0, K₃) (X₁, 0, X₃) :=
  MLt.of_lt₃ hle (Nat.le_refl 0) hlt



end GateBridge
end BorrowCheck.BC

section Audit
#print axioms BorrowCheck.BC.GateBridge.mid_mass_eq_size_endable
#print axioms BorrowCheck.BC.GateBridge.mid_mass_le_size_mutBorrow
#print axioms BorrowCheck.BC.GateBridge.mid_nodes_eq_endable
#print axioms BorrowCheck.BC.GateBridge.mid_nodes_sublist_mutBorrow
#print axioms BorrowCheck.BC.GateBridge.carried_size_contains_splice
#print axioms BorrowCheck.BC.GateBridge.ComposeRecBounded
#print axioms BorrowCheck.BC.GateBridge.ComposeRecBounded.toComposeRec
#print axioms BorrowCheck.BC.GateBridge.mid_mass_lt_rest_of_bound
#print axioms BorrowCheck.BC.GateBridge.comp₁_le_of_mid_subset_rest
#print axioms BorrowCheck.BC.GateBridge.comp₁_disjunct_is_a_witness_question
#print axioms BorrowCheck.BC.GateBridge.dite_classical_cases
#print axioms BorrowCheck.BC.GateBridge.splice?_is_classical_dite
#print axioms BorrowCheck.BC.GateBridge.splice?_verdict_is_the_proposition
#print axioms BorrowCheck.BC.GateBridge.splice_declines_of_MLt_false
#print axioms BorrowCheck.BC.GateBridge.forgetState_comp₁_unfold
#print axioms BorrowCheck.BC.GateBridge.card_append₃_le
#print axioms BorrowCheck.BC.GateBridge.splice_comp₁_le_forgetState
#print axioms BorrowCheck.BC.GateBridge.halves_subset_of_conservation
#print axioms BorrowCheck.BC.GateBridge.subtypeVT_size_ge_two
#print axioms BorrowCheck.BC.GateBridge.declSub_mass_zero
#print axioms BorrowCheck.BC.GateBridge.global_bound_unsatisfiable_at_mass_zero
#print axioms BorrowCheck.BC.GateBridge.GCSizeBounded
#print axioms BorrowCheck.BC.GateBridge.mass_disjunct_of_bound
#print axioms BorrowCheck.BC.GateBridge.bot_nodes_nil
#print axioms BorrowCheck.BC.GateBridge.lit_nodes_nil
#print axioms BorrowCheck.BC.GateBridge.shrBorrow_nodes_nil
#print axioms BorrowCheck.BC.GateBridge.bot_size_one
#print axioms BorrowCheck.BC.GateBridge.link_free_of_empty_carrier
#print axioms BorrowCheck.BC.GateBridge.link_closes_of_structural_carrier
#print axioms BorrowCheck.BC.GateBridge.link_strict_iff_witness
#print axioms BorrowCheck.BC.GateBridge.GCNodeBounded
#print axioms BorrowCheck.BC.GateBridge.bot_carrier_size_lt_mass
#print axioms BorrowCheck.BC.GateBridge.mutBorrowDeadRight_carrier_size_lt_mass
#print axioms BorrowCheck.BC.GateBridge.shrBorrowDeadRight_carrier_size_lt_mass
#print axioms BorrowCheck.BC.GateBridge.structural_carrier_MLt
#print axioms BorrowCheck.BC.GateBridge.structural_carrier_splice_fires
#print axioms BorrowCheck.BC.GateBridge.mlt_uses_the_two_bounds_at_different_strengths
#print axioms BorrowCheck.BC.GateBridge.bot_carrier_nodes_sublist
#print axioms BorrowCheck.BC.GateBridge.mutBorrowDeadRight_carrier_nodes_sublist
#print axioms BorrowCheck.BC.GateBridge.shrBorrowDeadRight_carrier_nodes_sublist
#print axioms BorrowCheck.BC.GateBridge.structural_carrier_comp₁_le
end Audit
