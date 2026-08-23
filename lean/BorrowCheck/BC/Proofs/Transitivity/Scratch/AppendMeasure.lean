import BorrowCheck.BC.Proofs.Transitivity.Scratch.ForgetTotalProve

/-!
  BorrowCheck.BC.Proofs.Transitivity.Scratch.AppendMeasure —
  **the measure lemmas for `GenChain.append` that the budget argument needs.**

  Context.  `hT` = `Coverage.ForgetBackTotalOn allBase` is FALSE as literally stated
  (the budget `gc` is universally quantified; `Scratch/ForgetTotalRefute.lean` refutes it
  at `gc = zeroGC`).  The provable object is the **budget-aware** restatement, in which
  `gc.X` is the enclosing chain's own measure `(c.comp₁, c.decl, c.mass)` — which is what
  the sole consumer, `Hole16.cov_composeForgetGate_of_endsInGate`, actually supplies.

  Proving that restatement reduces to a **measure domination** question: on the `allBase`
  domain `c.decl = 0`, so `gc.splice?`'s decl-drop free case is structurally unavailable and
  the residual `MLt` must be met on `comp₁`/`mass` of the *built* spliced chain.

  ⚠ **Correction to `report-laneep-forget-total-prove.md` §(e)(1).**  Those `append_*` facts
  are NOT all missing.  Verified at source, in scope:
  * `GenChain.append_nodes`      — `Scratch/ForgetCoverage.lean:3566` (also `InvSplit.lean:297`)
  * `GenChain.append_decl`       — `Scratch/ForgetCoverage.lean:3577`
  * `GenChain.append_mass`       — `Scratch/ForgetCoverage.lean:3587`
  * `GenChain.append_fresh_iff`  — `Scratch/ForgetCoverage.lean:3601`
  Genuinely absent: `append_comp₁` (supplied here) and `append_reachable`.

  ## What this module lands
  * `append_comp₁_eq` / `comp₁_le_append_left`/`_right` / `append_comp₁_le` — the
    `comp₁`-over-`append` facts (`comp₁ = DerivSkel.card ∘ nodes`, so they follow from
    `append_nodes` plus the shipped set-cardinality lemmas).
  * `comp₁_le_of_nodes_subset` — the shape the real argument uses: the spliced chain's nodes
    are a subset of the entering chain's, so `comp₁` cannot rise.
  * `mlt_measure_of_decl_zero` / `mlt_of_allBase_comp₁_mass` — the arithmetic reduction: with
    both `decl` components `0` (the `allBase` fact `chain_decl_eq_zero_of_allBase`), the `MLt`
    obligation is exactly `k.comp₁ < c.comp₁ ∨ (k.comp₁ ≤ c.comp₁ ∧ k.mass < c.mass)`.

  ⚠ `append_reachable` is **NOT on the `MLt` path** — `MLt` is a pure measure condition on the
  triple `(comp₁, decl, mass)`.  It is only needed for the *other* `gc.splice?` conjunct
  `k.Reachable`, which `ForgetCoverage.lean` §44/§4219 records as possibly not even statable
  across an append.  See the report.

  Additive, `Scratch/` only.  No `sorry`, no `axiom`, no `native_decide`.
-/

namespace BorrowCheck.BC
namespace AppendMeasure

open BorrowCheck.BC.ForgetTotalProve
open BorrowCheck.BC.Coverage

variable {D : DeclCtx} {Δ : TyVarCtx}

/-! ## 1. `DerivSkel.card` is subadditive over concatenation -/

/-- The node-set cardinality of a concatenation is at most the sum: a set union
    cannot exceed the sum of the parts. -/
theorem card_append_le (l l' : List DerivSkel) :
    DerivSkel.card (l ++ l') ≤ DerivSkel.card l + DerivSkel.card l' := by
  simp only [DerivSkel.card, ← List.card_toFinset, List.toFinset_append]
  exact Finset.card_union_le _ _

/-! ## 2. `comp₁` over `append` -/

/-- **`comp₁` reads the concatenated node list.**  `comp₁ = DerivSkel.card ∘ nodes`
    and `append_nodes` concatenates, so this is immediate. -/
theorem append_comp₁_eq {Γ : LftCtx} {p : Variance} {a b d : Value}
    (s : GenChain D Δ Γ p a b) (t : GenChain D Δ Γ p b d) :
    (s.append t).comp₁ = DerivSkel.card (s.nodes ++ t.nodes) := by
  simp only [GenChain.comp₁, GenChain.append_nodes]

/-- Growing a chain on the right cannot shrink its node set: `comp₁` is monotone
    in the left factor. -/
theorem comp₁_le_append_left {Γ : LftCtx} {p : Variance} {a b d : Value}
    (s : GenChain D Δ Γ p a b) (t : GenChain D Δ Γ p b d) :
    s.comp₁ ≤ (s.append t).comp₁ := by
  simp only [GenChain.comp₁, GenChain.append_nodes]
  exact DerivSkel.card_le_card_of_subset (List.subset_append_left _ _)

/-- …and monotone in the right factor. -/
theorem comp₁_le_append_right {Γ : LftCtx} {p : Variance} {a b d : Value}
    (s : GenChain D Δ Γ p a b) (t : GenChain D Δ Γ p b d) :
    t.comp₁ ≤ (s.append t).comp₁ := by
  simp only [GenChain.comp₁, GenChain.append_nodes]
  exact DerivSkel.card_le_card_of_subset (List.subset_append_right _ _)

/-- **`comp₁` over `append` is subadditive.** -/
theorem append_comp₁_le {Γ : LftCtx} {p : Variance} {a b d : Value}
    (s : GenChain D Δ Γ p a b) (t : GenChain D Δ Γ p b d) :
    (s.append t).comp₁ ≤ s.comp₁ + t.comp₁ := by
  rw [append_comp₁_eq]
  simpa only [GenChain.comp₁] using card_append_le s.nodes t.nodes

/-- ⭐ **The shape the real budget argument uses.**  When the built spliced
    chain's nodes are a subset of the entering chain's, its `comp₁` cannot rise.
    This is `DerivSkel.card`'s monotonicity, and it is how the splice's `comp₁`
    conjunct is meant to be discharged (the spliced chain reuses the entering
    chain's derivations). -/
theorem comp₁_le_of_nodes_subset {Γ Γ' : LftCtx} {p p' : Variance}
    {a b x y : Value} (k : GenChain D Δ Γ' p' x y) (c : GenChain D Δ Γ p a b)
    (h : k.nodes ⊆ c.nodes) : k.comp₁ ≤ c.comp₁ := by
  simp only [GenChain.comp₁]
  exact DerivSkel.card_le_card_of_subset h

/-! ## 3. The `MLt` obligation on the `allBase` domain reduces to `comp₁`/`mass` -/

/-- **The measure reduction.**  With both `decl` (`comp₂`) components `0`, the
    lexicographic `MLt` collapses to its first and third components: either
    `comp₁` drops, or `comp₁` does not rise and `mass` drops. -/
theorem mlt_measure_of_decl_zero {n₁ n₂ n₃ m₁ m₂ m₃ : Nat}
    (hn₂ : n₂ = 0) (hm₂ : m₂ = 0)
    (h : n₁ < m₁ ∨ (n₁ ≤ m₁ ∧ n₃ < m₃)) :
    MLt (n₁, n₂, n₃) (m₁, m₂, m₃) := by
  subst hn₂; subst hm₂
  rcases h with h | ⟨h1, h3⟩
  · exact MLt.of_lt₁ h
  · exact MLt.of_lt₃ h1 (Nat.le_refl 0) h3

/-- ⭐ **The `MLt` obligation for the splice, specialised to the `allBase`
    domain.**  Both chains are `allBase`, so both `decl` charges are `0`
    (`chain_decl_eq_zero_of_allBase`), and the whole residue is the
    `comp₁`/`mass` comparison.  `k` is the built spliced chain, `c` the enclosing
    chain whose measure is `gc.X`.

    This is the exact point at which the budget argument becomes arithmetic: what
    remains for the consumer (statement side, `laneer`) to supply is the
    `comp₁`/`mass` comparison itself — typically `k.nodes ⊆ c.nodes` (⇒
    `k.comp₁ ≤ c.comp₁` via `comp₁_le_of_nodes_subset`) together with
    `k.mass < c.mass`. -/
theorem mlt_of_allBase_comp₁_mass {Γ Γ' : LftCtx} {p' : Variance}
    {a b x y : Value} (k : GenChain D Δ Γ' p' x y)
    (c : GenChain D Δ Γ .covariant a b)
    (hk : k.AllUses GenKinds.allBase) (hc : c.AllUses GenKinds.allBase)
    (h : k.comp₁ < c.comp₁ ∨ (k.comp₁ ≤ c.comp₁ ∧ k.mass < c.mass)) :
    MLt (k.comp₁, k.decl, k.mass) (c.comp₁, c.decl, c.mass) :=
  mlt_measure_of_decl_zero
    (chain_decl_eq_zero_of_allBase k hk)
    (chain_decl_eq_zero_of_allBase c hc) h

/-! ## 4. The spliced chain's `comp₁` is bounded by the F-state, not the bare chain

  ⚠ Route (i) — `(hf.descMutBorrow gate).nodes = []` — is FALSE in general: the
  gate the splice inserts is `Gen.base (.covariant hend.1)` where `hend.1` is the
  forgettability's own subtyping premise, and `ForgettableT.descMutBorrow`
  (`Step/Forget.lean:171`) guarantees only `hend.1.nodes.Sublist hf.nodes`, which
  is non-empty whenever that premise unfolds an ADT.  So the gate genuinely
  carries `hf`-derived nodes, and the correct budget bound is against the
  **F-state** node set `ForgetState.nodes c hf = c.nodes ++ hf.nodes`, not the
  bare chain `c.nodes`.  That is route (ii). -/

/-- `comp₁` of any chain whose nodes sit inside the F-state node set is bounded
    by the F-state's `comp₁`. -/
theorem comp₁_le_forgetState_of_nodes_subset {Γ Γ' : LftCtx} {p' : Variance}
    {ins : Bool} {a b x y : Value} (k : GenChain D Δ Γ' p' x y)
    (c : GenChain D Δ Γ .covariant a b) (hf : ForgettableT D Δ Γ ins b)
    (h : k.nodes ⊆ ForgetState.nodes c hf) :
    k.comp₁ ≤ ForgetState.comp₁ c hf := by
  simp only [GenChain.comp₁, ForgetState.comp₁]
  exact DerivSkel.card_le_card_of_subset h

/-- ⭐ **The spliced chain's nodes sit inside the F-state.**  The splice inserts a
    `Gen.base` gate between a current-half chain `s` and a promise-half chain `t`.
    If both halves' nodes are within the enclosing chain `c` and the gate's nodes
    are within `hf` (which is exactly what `asMutBorrowBlkF?`'s `Sublist` bundles
    and `descMutBorrow`'s `Sublist hf.nodes` supply), then the whole spliced
    chain's nodes are within `ForgetState.nodes c hf`. -/
theorem spliced_nodes_subset_forgetState {Γ Γ' : LftCtx} {p' : Variance}
    {ins : Bool} {a b x m₁ m₂ y : Value}
    (s : GenChain D Δ Γ' p' x m₁) (hg : SubtypeVT D Δ Γ' p' m₁ m₂)
    (t : GenChain D Δ Γ' p' m₂ y)
    (c : GenChain D Δ Γ .covariant a b) (hf : ForgettableT D Δ Γ ins b)
    (hs : s.nodes ⊆ c.nodes) (hgn : hg.nodes ⊆ hf.nodes) (ht : t.nodes ⊆ c.nodes) :
    (s.append (.cons (Gen.base hg) t)).nodes ⊆ ForgetState.nodes c hf := by
  rw [Coverage.GenChain.append_nodes]
  simp only [GenChain.nodes, Gen.nodes, ForgetState.nodes]
  rw [List.append_subset, List.append_subset]
  exact ⟨hs.trans (List.subset_append_left _ _),
    hgn.trans (List.subset_append_right _ _),
    ht.trans (List.subset_append_left _ _)⟩

/-- ⭐⭐ **The headline route-(ii) measure fact.**  The spliced chain's `comp₁` is
    bounded by the F-state `comp₁` — the quantity `forgetBackFuel` already
    recurses on (`ForgetState.comp₁ c hf`).  This is what a budget-aware `gc.X.1`
    must dominate; the bare `GenChain.comp₁ c` does **not** suffice (it omits
    `hf`, whose nodes the gate carries). -/
theorem spliced_comp₁_le_forgetState {Γ Γ' : LftCtx} {p' : Variance}
    {ins : Bool} {a b x m₁ m₂ y : Value}
    (s : GenChain D Δ Γ' p' x m₁) (hg : SubtypeVT D Δ Γ' p' m₁ m₂)
    (t : GenChain D Δ Γ' p' m₂ y)
    (c : GenChain D Δ Γ .covariant a b) (hf : ForgettableT D Δ Γ ins b)
    (hs : s.nodes ⊆ c.nodes) (hgn : hg.nodes ⊆ hf.nodes) (ht : t.nodes ⊆ c.nodes) :
    (s.append (.cons (Gen.base hg) t)).comp₁ ≤ ForgetState.comp₁ c hf :=
  comp₁_le_forgetState_of_nodes_subset _ c hf
    (spliced_nodes_subset_forgetState s hg t c hf hs hgn ht)

/-- **The spliced chain's mass, decomposed.**  `mass` is additive over `append`
    and `cons`, and a `Gen.base` gate contributes its derivation's `size`.  This
    is the ingredient for the `mass`-strictness half of `MLt` (Obligation 2). -/
theorem spliced_mass_eq {Γ' : LftCtx} {p' : Variance} {x m₁ m₂ y : Value}
    (s : GenChain D Δ Γ' p' x m₁) (hg : SubtypeVT D Δ Γ' p' m₁ m₂)
    (t : GenChain D Δ Γ' p' m₂ y) :
    (s.append (.cons (Gen.base hg) t)).mass = s.mass + (hg.size + t.mass) := by
  rw [Coverage.GenChain.append_mass]
  simp only [GenChain.mass, Gen.mass]

/-- ⭐ **The bridge from the F-state `comp₁` back to a bare chain `comp₁`.**  If
    both the current chain `c` and the carried forgettability `hf` have their
    nodes inside a larger chain `C`, then `ForgetState.comp₁ c hf ≤ C.comp₁`.
    Chained after `spliced_comp₁_le_forgetState`, this closes the `comp₁` half of
    the `MLt` obligation against the *bare* consumer budget `gc.X.1 = C.comp₁` —
    **no interface change needed** — provided the single node-flow fact
    `hf.nodes ⊆ C.nodes` holds (the transported forgettability introduces no node
    outside the entering chain).  That fact is the exact pivot handed to the
    statement side; if it fails, the budget must instead be `ForgetState.comp₁`. -/
theorem forgetState_comp₁_le_comp₁_of_nodes_subset {Γ ΓC : LftCtx}
    {pC : Variance} {ins : Bool} {a b aC bC : Value}
    (c : GenChain D Δ Γ .covariant a b) (hf : ForgettableT D Δ Γ ins b)
    (C : GenChain D Δ ΓC pC aC bC)
    (hc : c.nodes ⊆ C.nodes) (hhf : hf.nodes ⊆ C.nodes) :
    ForgetState.comp₁ c hf ≤ C.comp₁ := by
  simp only [ForgetState.comp₁, ForgetState.nodes, GenChain.comp₁]
  refine DerivSkel.card_le_card_of_subset ?_
  rw [List.append_subset]
  exact ⟨hc, hhf⟩

/-! ## §7 — ⭐⭐ THE BUDGET TEST READS THE **PREVIOUS** GC OUTPUT (`laneep3`, TASK 18)

The gate walk (`GenChain.forgetGateBack?`, `ForgetBack.lean:1613`) threads the result of
`forgetBack (GenChain.single g) hf gc` as the **next** element's `hf`.  At a mutable-borrow
element that result is `ForgettableT.mutBorrowEndable ha hsub` with
`hsub = (gc.gcRec k …).out_cov` (`forgetMutBorrow`, `:1386-1391`; `FrozenGC.splice?`, `:1348`),
and `ForgettableT.descMutBorrow` hands **that same `hsub`** back at the next step
(`Step/Forget.lean:203-210`).  So the chain the next splice tests,
`k = s.append (.cons (Gen.base (.covariant hsub)) t)`, literally embeds the previous
recursion's output as an element — while the budget `gc.X` is frozen once at gate entry
(RULE 48) and is independent of the recursion.

The three lemmas below are the machine-checked core of that observation: **once the previous
output's `size` reaches the frozen budget's mass component, the next splice declines** — no
matter what the chain looks like.  Since `ComposeRec`'s codomain is a bare `SubtypeVT`
(`ForgetBack.lean:302-307`) and `GatedGuardResidual` quantifies over `rec` universally
(`Scratch/Assembly.lean:327-338`), it follows that `composeForgetGate … rec |>.isSome` is
**not a function of the chain**, and no exclusion lemma phrased on the chain alone can prove
H3.  See `reports/report-laneep-forget-total-prove.md` §18.5. -/

/-- **`MLt` fails as soon as no component strictly drops.**  `MLt`
    (`SubtypeTMeasure.lean:1063`) is lexicographic, so a triple that is
    componentwise `≥` the budget is not below it. -/
theorem mlt_false_of_ge {n₁ n₂ n₃ : Nat} {X : Nat × Nat × Nat}
    (h₁ : X.1 ≤ n₁) (h₂ : X.2.1 ≤ n₂) (h₃ : X.2.2 ≤ n₃) :
    ¬ MLt (n₁, n₂, n₃) X := by
  simp only [MLt]
  omega

/-- **…and then the splice declines**, whatever the chain is. -/
theorem splice_none_of_measure_ge {Γ' : LftCtx} {x y : Value}
    (gc : FrozenGC D Δ) (k : GenChain D Δ Γ' .covariant x y)
    (h₁ : gc.X.1 ≤ k.comp₁) (h₂ : gc.X.2.1 ≤ k.decl) (h₃ : gc.X.2.2 ≤ k.mass) :
    gc.splice? k = none :=
  FrozenGC.splice?_eq_none gc k (fun hok => mlt_false_of_ge h₁ h₂ h₃ hok.2.2.2.2)

/-- ⭐ **The spliced chain's mass strictly dominates the gate derivation it embeds.**
    `mass` is additive over `append`/`cons` and `Gen.mass (.base h) = h.size`, and the
    covariant wrapper costs one more. -/
theorem gate_size_lt_spliced_mass {Γ' : LftCtx} {x m₁ m₂ y : Value}
    (s : GenChain D Δ Γ' .covariant x m₁) (hsub : SubtypeT D Δ Γ' m₁ m₂)
    (t : GenChain D Δ Γ' .covariant m₂ y) :
    hsub.size < (s.append (.cons (Gen.base (SubtypeVT.covariant hsub)) t)).mass := by
  have hw : (SubtypeVT.covariant hsub : SubtypeVT D Δ Γ' .covariant m₁ m₂).size
      = 1 + hsub.size := rfl
  rw [spliced_mass_eq, hw]
  omega

/-- ⭐⭐ **THE HEADLINE.**  If the derivation spliced in as the gate — which, in the gate
    walk, *is* the previous `gc.gcRec` output — has `size` at least the frozen budget's mass
    component, the splice **declines**, and hence so does `forgetMutBorrow` and the whole
    walk.  The chain `s`/`t` is arbitrary: the decline is caused by the recursion's output,
    not by any property of the chain. -/
theorem splice_none_of_gate_size_ge_budget {Γ' : LftCtx} {x m₁ m₂ y : Value}
    (gc : FrozenGC D Δ) (s : GenChain D Δ Γ' .covariant x m₁)
    (hsub : SubtypeT D Δ Γ' m₁ m₂) (t : GenChain D Δ Γ' .covariant m₂ y)
    (h₁ : gc.X.1 ≤ (s.append (.cons (Gen.base (SubtypeVT.covariant hsub)) t)).comp₁)
    (h₂ : gc.X.2.1 ≤ (s.append (.cons (Gen.base (SubtypeVT.covariant hsub)) t)).decl)
    (h₃ : gc.X.2.2 ≤ hsub.size) :
    gc.splice? (s.append (.cons (Gen.base (SubtypeVT.covariant hsub)) t)) = none :=
  splice_none_of_measure_ge gc _ h₁ h₂
    (Nat.le_of_lt (Nat.lt_of_le_of_lt h₃ (gate_size_lt_spliced_mass s hsub t)))

/-- ⭐ **The all-`base`, ADT-free instance — the shape a witness should use.**  On a chain
    with no ADT-unfold occurrence, `comp₁ = DerivSkel.card [] = 0` and `decl = 0` on both
    sides, so the whole lexicographic `MLt` collapses to the single `Nat` comparison
    `k.mass < gc.X.2.2` and the two side hypotheses above are `Nat.le_refl`-trivial. -/
theorem splice_none_of_gate_size_ge_budget_of_zero {Γ' : LftCtx} {x m₁ m₂ y : Value}
    (gc : FrozenGC D Δ) (s : GenChain D Δ Γ' .covariant x m₁)
    (hsub : SubtypeT D Δ Γ' m₁ m₂) (t : GenChain D Δ Γ' .covariant m₂ y)
    (h₁ : gc.X.1 = 0) (h₂ : gc.X.2.1 = 0) (h₃ : gc.X.2.2 ≤ hsub.size) :
    gc.splice? (s.append (.cons (Gen.base (SubtypeVT.covariant hsub)) t)) = none :=
  splice_none_of_gate_size_ge_budget gc s hsub t (h₁ ▸ Nat.zero_le _)
    (h₂ ▸ Nat.zero_le _) h₃

/-! ## §8 — ⭐ THE POSITIVE COUNTERPART: WHAT MAKES THE SPLICE **FIRE** (`laneep3`, TASK 23)

§7 gives the negative (*big previous output ⇒ decline*).  This is its dual, and it is the tool
the "≤1 mutable-borrow front element ⇒ `k.mass < c.mass`" conjecture actually needs: it reduces
*"the splice fires"* to **three bounds on the three spliced pieces**, so whoever proves those
bounds gets the firing for free — for **every** `rec`.

⚠ `MLt` is lexicographic, so `≤` on the first two components plus a **strict** drop in the third
suffices; that is `mlt_of_le_le_lt`.  See `reports/report-laneep-forget-total-prove.md` §23 for
why the third bound is currently unavailable: `MutBorrowChainBlkF` (`Step/Loans.lean:1693-1700`)
carries **no mass bound at all** on either chain half. -/

/-- **`MLt` from `≤`, `≤`, `<`.**  The lexicographic order only needs the strict drop in the last
    component once the earlier two do not rise. -/
theorem mlt_of_le_le_lt {n₁ n₂ n₃ : Nat} {X : Nat × Nat × Nat}
    (h₁ : n₁ ≤ X.1) (h₂ : n₂ ≤ X.2.1) (h₃ : n₃ < X.2.2) : MLt (n₁, n₂, n₃) X := by
  simp only [MLt]
  omega

/-- ⭐⭐ **The splice FIRES as soon as the three pieces are bounded** — independently of `rec`.
    The mass hypothesis is stated on the *pieces* (`s.mass`, `hsub.size`, `t.mass`) rather than on
    the assembled chain, because that is the form in which the missing bounds would be supplied:
    `s`/`t` are the `asMutBorrowBlkF?` halves and `hsub` is the gate derivation. -/
theorem splice_isSome_of_pieces {Γ' : LftCtx} {x m₁ m₂ y : Value}
    (gc : FrozenGC D Δ) (s : GenChain D Δ Γ' .covariant x m₁)
    (hsub : SubtypeT D Δ Γ' m₁ m₂) (t : GenChain D Δ Γ' .covariant m₂ y)
    (hR : (s.append (.cons (Gen.base (SubtypeVT.covariant hsub)) t)).Reachable)
    (hF : (s.append (.cons (Gen.base (SubtypeVT.covariant hsub)) t)).Fresh)
    (hx : x.WellFormed D Δ) (hy : y.WellFormed D Δ)
    (h₁ : (s.append (.cons (Gen.base (SubtypeVT.covariant hsub)) t)).comp₁ ≤ gc.X.1)
    (h₂ : (s.append (.cons (Gen.base (SubtypeVT.covariant hsub)) t)).decl ≤ gc.X.2.1)
    (h₃ : s.mass + (1 + hsub.size + t.mass) < gc.X.2.2) :
    (gc.splice? (s.append (.cons (Gen.base (SubtypeVT.covariant hsub)) t))).isSome = true := by
  refine FrozenGC.splice?_isSome gc _ ⟨hR, hF, hx, hy, ?_⟩
  refine mlt_of_le_le_lt h₁ h₂ ?_
  have hw : (SubtypeVT.covariant hsub : SubtypeVT D Δ Γ' .covariant m₁ m₂).size
      = 1 + hsub.size := rfl
  rw [spliced_mass_eq, hw]
  omega

end AppendMeasure
end BorrowCheck.BC

section Audit
#print axioms BorrowCheck.BC.AppendMeasure.card_append_le
#print axioms BorrowCheck.BC.AppendMeasure.append_comp₁_eq
#print axioms BorrowCheck.BC.AppendMeasure.append_comp₁_le
#print axioms BorrowCheck.BC.AppendMeasure.comp₁_le_of_nodes_subset
#print axioms BorrowCheck.BC.AppendMeasure.mlt_of_allBase_comp₁_mass
#print axioms BorrowCheck.BC.AppendMeasure.comp₁_le_forgetState_of_nodes_subset
#print axioms BorrowCheck.BC.AppendMeasure.spliced_comp₁_le_forgetState
#print axioms BorrowCheck.BC.AppendMeasure.spliced_mass_eq
#print axioms BorrowCheck.BC.AppendMeasure.forgetState_comp₁_le_comp₁_of_nodes_subset
#print axioms BorrowCheck.BC.AppendMeasure.mlt_false_of_ge
#print axioms BorrowCheck.BC.AppendMeasure.splice_none_of_measure_ge
#print axioms BorrowCheck.BC.AppendMeasure.gate_size_lt_spliced_mass
#print axioms BorrowCheck.BC.AppendMeasure.splice_none_of_gate_size_ge_budget
#print axioms BorrowCheck.BC.AppendMeasure.splice_none_of_gate_size_ge_budget_of_zero
#print axioms BorrowCheck.BC.AppendMeasure.mlt_of_le_le_lt
#print axioms BorrowCheck.BC.AppendMeasure.splice_isSome_of_pieces
end Audit
