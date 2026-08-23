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
end Audit
