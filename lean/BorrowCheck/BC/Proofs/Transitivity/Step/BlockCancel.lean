/-
  BorrowCheck.BC.Proofs.Transitivity.Step.BlockCancel — **the borrow-mirror
  contraction, with blocks read.**

  `Gen.pairContract?` (`Step/Loans.lean:3009`) is **base-only in every arm**:
  its `subst`, `declSub`, `flip` and `both` cases all `exact none`.  So the
  adjacent pair

      [ base[Subtype-SharedBorrow-Dead-Right] , subst[.shrBorrow] ]

  — a dead-right shared-borrow gate followed by a *block* over a `.shrBorrow`
  declared type — is not contracted, and reaches `composeFuel`'s fall-through.

  It needs **no inversion of `Subtype`**: `Value.substDecl` is head-preserving,
  so the block already *is* a shared-borrow comparison, exactly as
  `Gen.asShrBorrowBlk?` (`Step/Loans.lean:1763`) relies on.

  ⚠ **`comp₃` is charged nothing.**  The contracted element **reuses the gate's
  own `ForgettableT` premise verbatim**, so its `Gen.mass` is literally the left
  element's and `PairContract.hdesc`'s third component is an equality with slack
  `h.mass ≥ 0`.  The whole step is carried by `comp₂`, which drops from the
  block's `sizeOf σ ≥ 1` to `0`.  `Descends` is **not** lexicographic
  (`SubtypeTMeasure.lean:1109`), so this matters: a contraction that charged
  `comp₃` anything would be refuted outright.  See
  `Scratch/BlockCtorScope.lean` Part H (`gapB_descends`, `gapB_slack`,
  `gapB_mass_plus_one_fails`) for the arithmetic, machine-checked.

  **Additive.**  Nothing here replaces `Gen.pairContract?`; `pairContractBlk?`
  delegates to it on every shape it does not itself handle, so it is provably
  never weaker (`Gen.pairContractBlk?_isSome_of_pairContract?`).  The chain view
  `GenChain.asLoanCancelBlk?` is likewise a sibling of
  `GenChain.asLoanCancel?`, not a replacement.
-/
import BorrowCheck.BC.Proofs.Transitivity.Step.Loans

namespace BorrowCheck.BC

/-- Move a `Gen`'s **right** endpoint along an equation, keeping its measure and
    its node list.  The mirror of `Gen.castLeft` (`Step/Loans.lean:2516`), which
    moves the left one; both are `subst` plus `rfl`. -/
def Gen.castRightEq {D : DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx} {p : Variance}
    {x y y' : Value} (hy : y = y') (g : Gen D Δ Γ p x y) :
    { g' : Gen D Δ Γ p x y' //
      g'.measure = g.measure ∧ g'.nodes = g.nodes } := by
  subst hy; exact ⟨g, rfl, rfl⟩

/-- **The borrow-mirror contraction against a block**, at `covariant`.

    ⚠ Two devices keep this out of the dependent-elimination swamp:

    * the block side is read by the **existing** `Gen.asShrBorrowBlk?`
      (`Step/Loans.lean:1763`) rather than by `cases`, so `h` is never
      destructed and `Value.substDecl` never has to be unified with a
      constructor application;
    * the strictness the contraction owes is `0 < h.declSize`, which is a
      **decidable `Nat` proposition** — no classical guard, and it is exactly
      "the right element is a block", true for `subst` *and* `declSub`.

    Nothing is materialised: `h`'s `Gen` is never turned into a `base`, and the
    contracted element reuses the gate's own `ForgettableT` premise, so
    `comp₃` is charged **nothing**. -/
noncomputable def Gen.contractShrBlk? {D : DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx}
    {p : Variance} {a m b : Value} (hD : D.WellFormed) (hwa : a.WellFormed D Δ)
    (g : Gen D Δ Γ p a m) (h : Gen D Δ Γ p m b) :
    Option { r : PairContract D Δ Γ p a b g.measure h.measure g.nodes h.nodes //
      ∀ S : GenKinds, r.elem.Uses S } := by
  -- the right element must be a block: that is what makes `comp₂` strict
  refine dite (0 < h.declSize) (fun hpos => ?_) (fun _ => none)
  -- ⚠ read the block's shared-borrow shape with `asShrBorrowF?`, which sees
  -- through one `Gen.flip` — so a `flip (subst …)` shared-borrow block (which
  -- `asShrBorrowBlk?` misses, `:1861`, but `HasElemView`/`asShrBorrow?` admit)
  -- is contracted rather than stranded.  The payload type is identical to
  -- `asShrBorrowBlk?`'s, so the construction and the `comp₂`-strict measure
  -- obligation below (which uses only `hpos : 0 < h.declSize`) are unchanged;
  -- `Gen.declSize (.flip g) = g.declSize` keeps the guard true on a flipped block.
  refine Option.bind h.asShrBorrowF? (fun w => ?_)
  cases g with
  | base hg =>
      cases hg with
      | covariant hgt =>
          cases hgt with
          | shrBorrowDeadRight hvm hd hf hc =>
              -- the gate's middle shape and the block's must agree
              have heq := w.2.2.2.2.1.down.symm.trans hvm
              injection heq with hα hτ
              subst hα; subst hτ
              refine some ⟨⟨.base (.covariant
                (.shrBorrowDeadRight w.2.2.2.2.2.1.down ?_ hf ?_)), ?_, ?_⟩,
                ?_⟩
              · exact LftDead.leDead hd w.2.2.2.2.2.2.1.down
              · have hwm : m.WellFormed D Δ :=
                  (Subtype.wellFormed_iff hD
                    (SubtypeT.shrBorrowDeadRight hvm hd hf hc).toProp).mp hwa
                have hcm : Compat D m b :=
                  Subtype.toCompat hD h.denote.out_cov.toProp hwm
                exact w.2.2.2.2.2.1.down ▸ Compat.trans hc (hvm ▸ hcm)
              · simp only [Gen.measure, Gen.npromoAt, Gen.declSize, Gen.mass,
                  Descends, SubtypeVT.npromo, SubtypeVT.size, SubtypeT.npromo,
                  SubtypeT.size]
                exact ⟨Nat.le_add_right _ _, Nat.le_add_right _ _,
                  Nat.le_add_right _ _, Or.inl (by omega)⟩
              · simp only [Gen.nodes, SubtypeVT.nodes_covariant, SubtypeT.nodes,
                  SubtypeT.skel,
                  DerivSkel.nodes_ordinary .shrBorrowDeadRight rfl,
                  List.map_cons, List.map_nil, List.flatten_cons,
                  List.flatten_nil, List.append_nil]
                exact (List.Sublist.refl _).trans (List.sublist_append_left _ _)
              · intro S
                simp only [Gen.Uses]
          | _ => exact none
      | contravariant _ => exact none
      | invariant _ _ => exact none
  | subst _ _ _ _ _ _ _ _ _ _ _ _ _ => exact none
  | declSub _ _ _ _ _ _ _ _ _ _ _ _ _ => exact none
  | flip _ => exact none
  | both _ _ => exact none

/-! ## The additive entry points

Neither definition below replaces anything.  `Gen.pairContractBlk?` tries the
**shipped** `Gen.pairContract?` first and only then the block arm, so it is
never weaker by construction (`pairContractBlk?_isSome_of_pairContract?`, whose
proof is a `split`).  `GenChain.asLoanCancelBlk?` is a sibling of
`GenChain.asLoanCancel?` with the same signature, so wiring it in is a
one-token change at the call site. -/

/-- **The contraction, blocks included.**  Signature-identical to
    `Gen.pairContract?`; the well-formedness facts the block arm needs are
    supplied by the same **classical guard** the shipped view already uses for
    its own two, so no caller changes. -/
noncomputable def Gen.pairContractBlk? {D : DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx}
    {p : Variance} {a m b : Value} (g : Gen D Δ Γ p a m) (h : Gen D Δ Γ p m b) :
    Option (PairContract D Δ Γ p a b g.measure h.measure g.nodes h.nodes) :=
  match g.pairContract? h with
  | some r => some r
  | none =>
      @dite _ (D.WellFormed ∧ a.WellFormed D Δ) (Classical.propDecidable _)
        (fun hw => (Gen.contractShrBlk? hw.1 hw.2 g h).map (·.1))
        (fun _ => none)

/-- ✅ **Never weaker than the shipped view.** -/
theorem Gen.pairContractBlk?_isSome_of_pairContract? {D : DeclCtx}
    {Δ : TyVarCtx} {Γ : LftCtx} {p : Variance} {a m b : Value}
    (g : Gen D Δ Γ p a m) (h : Gen D Δ Γ p m b)
    (hgh : (g.pairContract? h).isSome = true) :
    (g.pairContractBlk? h).isSome = true := by
  simp only [Gen.pairContractBlk?]
  cases hc : g.pairContract? h with
  | none => rw [hc] at hgh; exact absurd hgh (by simp)
  | some r => rfl

/-- **`Gen.contractShrBlk?` fires only against a shared-borrow block.**  The
    definition binds `h.asShrBorrowF?` before it looks at `g` at all, so a
    block over any other value — a `mutLoan`, say — sends it to `none`
    irrespective of the left element.  This is what keeps the *negative*
    residue facts true after the flip-arm repoint: a chain whose block reads no
    shared borrow (even through one `flip`) still reaches the fall-through. -/
theorem Gen.contractShrBlk?_eq_none_of_noShrBorrow {D : DeclCtx} {Δ : TyVarCtx}
    {Γ : LftCtx} {p : Variance} {a m b : Value} (hD : D.WellFormed)
    (hwa : a.WellFormed D Δ) (g : Gen D Δ Γ p a m) (h : Gen D Δ Γ p m b)
    (hs : h.asShrBorrowF? = none) :
    Gen.contractShrBlk? hD hwa g h = none := by
  simp only [Gen.contractShrBlk?]
  split
  · rw [hs]; rfl
  · rfl

/-- **The additive view is `none` exactly where the shipped one is, on a
    non-shared-borrow block.**  Pairs with `pairContract_none_of_blockR` to
    re-establish a `= none` fact against `Gen.pairContractBlk?`. -/
theorem Gen.pairContractBlk?_eq_none_of_noShrBorrow {D : DeclCtx} {Δ : TyVarCtx}
    {Γ : LftCtx} {p : Variance} {a m b : Value} (g : Gen D Δ Γ p a m)
    (h : Gen D Δ Γ p m b) (hpc : g.pairContract? h = none)
    (hs : h.asShrBorrowF? = none) :
    g.pairContractBlk? h = none := by
  simp only [Gen.pairContractBlk?, hpc]
  split
  · next hw =>
      rw [Gen.contractShrBlk?_eq_none_of_noShrBorrow hw.1 hw.2 g h hs]; rfl
  · rfl

/-- **A source that is not a shared borrow is invisible to `Gen.asShrBorrowF?`.**
    Read straight off the view's own payload, which carries
    `PLift (a = .shrBorrow α τ_a)` (the flip arm re-derives it for the flipped
    endpoint), so this needs no unfolding and holds of an *abstract* `g`. -/
theorem Gen.asShrBorrowF?_eq_none_of_src_ne {D : DeclCtx} {Δ : TyVarCtx}
    {Γ : LftCtx} {p : Variance} {a b : Value} (g : Gen D Δ Γ p a b)
    (h : ∀ (α : Option Lifetime) (τ : Value), a ≠ .shrBorrow α τ) :
    g.asShrBorrowF? = none := by
  cases hq : g.asShrBorrowF? with
  | none => rfl
  | some w => exact absurd w.2.2.2.2.1.down (h _ _)

/-- **A block whose source is not a shared borrow is invisible to
    `Gen.asShrBorrowBlk?`.**  Read straight off the view's own payload, which
    carries `PLift (a = .shrBorrow α τ_a)` — so this needs no unfolding and
    holds of an *abstract* `g`, which is what the residue facts quantify over. -/
theorem Gen.asShrBorrowBlk?_eq_none_of_src_ne {D : DeclCtx} {Δ : TyVarCtx}
    {Γ : LftCtx} {p : Variance} {a b : Value} (g : Gen D Δ Γ p a b)
    (h : ∀ (α : Option Lifetime) (τ : Value), a ≠ .shrBorrow α τ) :
    g.asShrBorrowBlk? = none := by
  cases hq : g.asShrBorrowBlk? with
  | none => rfl
  | some w => exact absurd w.2.2.2.2.1.down (h _ _)

/-- **The chain-level segment scan, blocks included.**  A verbatim copy of
    `GenChain.asLoanCancel?` (`Step/Loans.lean:3115`) with `pairContract?`
    replaced by `pairContractBlk?`; `pairStep?` is untouched. -/
noncomputable def GenChain.asLoanCancelBlk? {D : DeclCtx} {Δ : TyVarCtx}
    {Γ : LftCtx} {p : Variance} : {a b : Value} → (c : GenChain D Δ Γ p a b) →
    Option { c' : GenChain D Δ Γ p a b //
      Descends c'.measure c.measure ∧ c'.nodes.Sublist c.nodes }
  | _, _, .single _ => none
  | _, _, .cons g (.single h) =>
      match g.pairStep? h with
      | none =>
          match g.pairContractBlk? h with
          | none => none
          | some r =>
              some ⟨.single r.elem, by
                simp only [GenChain.measure_cons, GenChain.measure_single]
                exact r.hdesc, by
                simp only [GenChain.nodes]
                exact r.nelem⟩
      | some r =>
          some ⟨.cons r.left (.single r.right), by
            simp only [GenChain.measure_cons, GenChain.measure_single]
            exact r.hdesc, by
            simp only [GenChain.nodes]
            exact append_sublist_append r.nleft r.nright⟩
  | _, _, .cons g (.cons h t) =>
      match g.pairStep? h with
      | some r =>
          some ⟨.cons r.left (.cons r.right t), by
            simp only [GenChain.measure_cons]
            have h₁ := r.hdesc
            simp only [Descends, Gen.measure] at h₁ ⊢
            omega, by
            simp only [GenChain.nodes]
            exact append_sublist_append r.nleft
              (append_sublist_append r.nright (List.Sublist.refl _))⟩
      | none =>
          match g.pairContractBlk? h with
          | some r =>
              some ⟨.cons r.elem t, by
                simp only [GenChain.measure_cons]
                have h₁ := r.hdesc
                simp only [Descends, Gen.measure] at h₁ ⊢
                omega, by
                simp only [GenChain.nodes, ← List.append_assoc]
                exact append_sublist_append r.nelem (List.Sublist.refl _)⟩
          | none =>
          match GenChain.asLoanCancelBlk? (GenChain.cons h t) with
          | none => none
          | some v =>
              some ⟨.cons g v.1, Descends.consChain g v.2.1, by
                simp only [GenChain.nodes]
                exact append_sublist_append (List.Sublist.refl _) v.2.2⟩

/-- ✅✅ **The chain view is never weaker either.**  Whatever
    `GenChain.asLoanCancel?` claims, `GenChain.asLoanCancelBlk?` claims — so
    every existing coverage fact stated against the shipped view survives the
    repoint **with its statement unchanged**.  This is the chain-level form of
    `Gen.pairContractBlk?_isSome_of_pairContract?`, and it is what makes the
    landing genuinely additive rather than merely differently-shaped. -/
theorem GenChain.asLoanCancelBlk?_isSome_of_asLoanCancel? {D : DeclCtx}
    {Δ : TyVarCtx} {Γ : LftCtx} {p : Variance} : {a b : Value} →
    (c : GenChain D Δ Γ p a b) →
    c.asLoanCancel?.isSome = true → c.asLoanCancelBlk?.isSome = true
  | _, _, .single _, hs => by
      simp [GenChain.asLoanCancel?] at hs
  | _, _, .cons g (.single h), hs => by
      cases hps : g.pairStep? h with
      | some r => simp [GenChain.asLoanCancelBlk?, hps]
      | none =>
          cases hpc : g.pairContract? h with
          | none => simp [GenChain.asLoanCancel?, hps, hpc] at hs
          | some r =>
              have hb := Gen.pairContractBlk?_isSome_of_pairContract? g h
                (by rw [hpc]; rfl)
              cases hpb : g.pairContractBlk? h with
              | none => rw [hpb] at hb; exact absurd hb (by simp)
              | some _ => simp [GenChain.asLoanCancelBlk?, hps, hpb]
  | _, _, .cons g (.cons h t), hs => by
      cases hps : g.pairStep? h with
      | some r => simp [GenChain.asLoanCancelBlk?, hps]
      | none =>
          cases hpb : g.pairContractBlk? h with
          | some _ => simp [GenChain.asLoanCancelBlk?, hps, hpb]
          | none =>
              cases hpc : g.pairContract? h with
              | some r =>
                  have hb := Gen.pairContractBlk?_isSome_of_pairContract? g h
                    (by rw [hpc]; rfl)
                  rw [hpb] at hb; exact absurd hb (by simp)
              | none =>
                  cases hrec : GenChain.asLoanCancel? (GenChain.cons h t) with
                  | none => simp [GenChain.asLoanCancel?, hps, hpc, hrec] at hs
                  | some u =>
                      have hb2 :=
                        GenChain.asLoanCancelBlk?_isSome_of_asLoanCancel?
                          (GenChain.cons h t) (by rw [hrec]; rfl)
                      cases hrb : GenChain.asLoanCancelBlk? (GenChain.cons h t) with
                      | none => rw [hrb] at hb2; exact absurd hb2 (by simp)
                      | some _ =>
                          simp [GenChain.asLoanCancelBlk?, hps, hpb, hrb]

/-- **The block-aware scan lifts over `cons`**, mirror of
    `GenChain.asLoanCancel?_isSome_cons` (`Step/Loans.lean:3772`) with
    `pairContract?` → `pairContractBlk?`. -/
theorem GenChain.asLoanCancelBlk?_isSome_cons {D : DeclCtx} {Δ : TyVarCtx}
    {Γ : LftCtx} {p : Variance} {a m : Value} (g : Gen D Δ Γ p a m) :
    {b : Value} → (t : GenChain D Δ Γ p m b) →
    t.asLoanCancelBlk?.isSome = true →
    (GenChain.asLoanCancelBlk? (GenChain.cons g t)).isSome = true
  | _, .single h, ht => by
      simp only [GenChain.asLoanCancelBlk?] at ht
      exact absurd ht (by simp)
  | _, .cons h t', ht => by
      simp only [GenChain.asLoanCancelBlk?]
      cases hs : g.pairStep? h with
      | some r => rfl
      | none =>
          cases hcn : g.pairContractBlk? h with
          | some r => rfl
          | none =>
              cases hr : GenChain.asLoanCancelBlk? (GenChain.cons h t') with
              | none => rw [hr] at ht; exact absurd ht (by simp)
              | some v => rfl

end BorrowCheck.BC
