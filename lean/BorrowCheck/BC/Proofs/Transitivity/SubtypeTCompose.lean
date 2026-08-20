/-
  BorrowCheck.BC.Proofs.Transitivity.SubtypeTCompose — the construction itself.

  Three mutually recursive functions over a chain of symbolic derivations,
  specified by `children_GC` / `children_F` / `children_FG` in
  `reports/genchain_model.py` and ordered by

      GenChain.measure c = (c.npromoAt, c.decl, c.mass)

  lexicographically.  They are written in **fuel form** — one `Nat` per
  component — matching `Subtype.trans` (`BC/Proofs/Transitivity.lean`) and
  `SharedSubtype.trans` (`BC/Proofs/SharedTransitivity.lean`), and avoiding a
  well-founded relation through three mutually recursive `Type`-valued
  functions.  `ComposeChain.ofFuel` / `ForgetBackChain.ofFuel`
  (`BC.Proofs.SubtypeTTrans`) supply the fuel from the state's own measure, so
  nothing is lost.

  The fuel triple is consumed exactly as the measure is ordered:

  * `comp₁` drops   → `compose n₁ _ _`      (first component decreases)
  * `comp₂` drops   → `compose (n₁+1) n₂ _` (first ties, second decreases)
  * `comp₃` drops   → `compose (n₁+1) (n₂+1) n₃`

  and the remaining components are re-supplied from the new state's own measure,
  which is what makes the lexicographic order work with plain `Nat` fuel.
-/
import BorrowCheck.BC.Proofs.Transitivity.Step.Normalise
import BorrowCheck.BC.Proofs.Transitivity.Step.Shapes
import BorrowCheck.BC.Proofs.Transitivity.Step.Forget
import BorrowCheck.BC.Proofs.Transitivity.Step.Adt
import BorrowCheck.BC.Proofs.Transitivity.Step.Loans
import BorrowCheck.BC.Proofs.Transitivity.Step.Fields
import BorrowCheck.BC.Proofs.Transitivity.SubtypeTRooted
import BorrowCheck.BC.Proofs.Transitivity.SubtypeTTrans
import BorrowCheck.BC.Proofs.Transitivity.ForgetBack
import BorrowCheck.BC.Proofs.Transitivity.GenNodes

namespace BorrowCheck.BC

/-! ## Rebuilding a structural rule at a variance

The descents (`GenChain.asBox?`, `asTuple?`, …) take a chain apart; these put the
answer back together.  They are the exact converses of `SubtypeVT.descBox` /
`SubtypeVT.descTuple`, and they are where `Subtype-Box` and `Subtype-Tuple` are
applied. -/

/-- `Subtype-Box`, at any variance. -/
def SubtypeVT.mkBox {D : DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx} {p : Variance}
    {τ τ' : Value} (h : SubtypeVT D Δ Γ p τ τ') :
    SubtypeVT D Δ Γ p (.box τ) (.box τ') := by
  cases p
  · exact .covariant (.box rfl rfl h.out_cov)
  · exact .contravariant (.box rfl rfl h.out_contra)
  · exact .invariant (.box rfl rfl h.out_inv.1) (.box rfl rfl h.out_inv.2)

/-- `Subtype-Tuple`, at any variance. -/
def SubtypeVT.mkTuple {D : DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx} {p : Variance}
    {σs σs' : List Value} (hlen : σs.length = σs'.length)
    (cs : ∀ i (hi : i < σs.length) (hi' : i < σs'.length),
      SubtypeVT D Δ Γ p σs[i] σs'[i]) :
    SubtypeVT D Δ Γ p (.tuple σs) (.tuple σs') := by
  cases p
  · exact .covariant (.tuple rfl rfl hlen fun i hi =>
      (cs i hi (by omega)).out_cov)
  · exact .contravariant (.tuple rfl rfl hlen.symm fun i hi =>
      (cs i (by omega) hi).out_contra)
  · exact .invariant
      (.tuple rfl rfl hlen fun i hi => (cs i hi (by omega)).out_inv.1)
      (.tuple rfl rfl hlen.symm fun i hi => (cs i (by omega) hi).out_inv.2)

/-! ## Ordering the recursion

The fuel is the measure's own triple, bounded from above; a recursive call is
made with the *new* state's measure, and the decrease is exactly `MLt`.  Passing
`≤` bounds rather than `<` is what removes every arithmetic side condition at a
call site: the caller passes `Nat.le_refl`, and `fuelLt` turns the `MLt` the
descent produced into the lexicographic decrease. -/

/-- **The decrease a recursive call has to exhibit.**  `MLt` on the two states,
    plus the caller's bounds, gives the lexicographic drop of the fuel triple.

    It works because `≤lex` is implied by componentwise `≤`: the state is
    lex-below its fuel, and the new state is lex-below the state. -/
theorem fuelLt {d₁ d₂ d₃ c₁ c₂ c₃ n₁ n₂ n₃ : Nat}
    (h : MLt (d₁, d₂, d₃) (c₁, c₂, c₃))
    (h₁ : c₁ ≤ n₁) (h₂ : c₂ ≤ n₂) (h₃ : c₃ ≤ n₃) :
    Prod.Lex (· < ·) (Prod.Lex (· < ·) (· < ·)) (d₁, d₂, d₃) (n₁, n₂, n₃) := by
  refine measureLt ?_
  simp only [MLt] at h
  omega

/-- **The header case's decrease.**  The type-argument descent is measured
    against the *header* chain, and the header chain is bounded componentwise by
    the normalised chain; composing the two keeps the strictness, whatever the
    first component does — which is why the header view may report a
    `Descends` with a dummy `0` there. -/
theorem descends_of_header {n d₂ m₂ d₁ m₁ d₀ m₀ : Nat}
    (h : Descends (0, d₂, m₂) (0, d₁, m₁)) (hd : d₁ ≤ d₀) (hm : m₁ ≤ m₀) :
    Descends (n, d₂, m₂) (n, d₀, m₀) := by
  simp only [Descends] at h ⊢
  omega

/-- **The decrease a rewired recursive call exhibits.**  With `comp₁` now the
    *card* of the ADT-unfolding node set, an ordinary descent's `comp₁` is bounded
    by the state's own (`hc1`, from the descent's `…_comp₁_le` composed with the
    normalisation's node subset), while the descent's `Descends` and the
    normalisation's `MLe` — read on the `npromoAt` measure, whose first component
    this lemma discards entirely — supply the `comp₂`/`comp₃` strictness.  One
    `omega`. -/
theorem MLt.of_card_le_of_descends_normalised
    {c₁ n₁ x dd dm y nd nm z gd gm : Nat} (hc1 : c₁ ≤ n₁)
    (hd : Descends (x, dd, dm) (y, nd, nm))
    (hn : MLe (y, nd, nm) (z, gd, gm)) :
    MLt (c₁, dd, dm) (n₁, gd, gm) := by
  simp only [Descends] at hd
  simp only [MLe] at hn
  simp only [MLt]
  omega

/-! ## The construction, one declaration per case

`compose` normalises, then dispatches on the shape the chain's two endpoints
share (`GenChain.shape_eq`).  Every descent is measured against the state
`compose` was *given*, not against the normalised one — `Descends.trans_MLe` is
what makes that legitimate, and it is why `GenChain.normaliseFull` has to report
an `MLe` rather than a componentwise bound.

**Each case is its own declaration**, taking the recursive call as a parameter
(`ComposeRec`) whose argument is the `MLt` the step exhibits.  That keeps every
case independently elaborable — `composeFuel` with three cases inlined already
took 53 s — and it collapses `decreasing_by` to *one goal per case*, always
`exact fuelLt hlt h₁ h₂ h₃`, instead of the unpredictable
one-per-occurrence-after-the-matcher count of §47.3. -/


/-- **The recursive call, as a parameter.**  A case may call it on any state
    whose measure is `MLt`-below the one it was given; the fuel arithmetic is
    `composeFuel`'s business and no case sees it. -/
abbrev ComposeRec (D : DeclCtx) (Δ : TyVarCtx) (m : Nat × Nat × Nat) : Type :=
  ∀ {Γ' : LftCtx} {p' : Variance} {a' b' : Value}
    (c' : GenChain D Δ Γ' p' a' b'), c'.Reachable → a'.WellFormed D Δ →
    b'.WellFormed D Δ → MLt (c'.comp₁, c'.decl, c'.mass) m →
    SubtypeVT D Δ Γ' p' a' b'


/-- **The box case.**  `none` when the chain is not a chain of boxes. -/
noncomputable def composeBox {D : DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx}
    {p : Variance} {a b : Value} (hwa : a.WellFormed D Δ)
    (hwb : b.WellFormed D Δ) (c : GenChain D Δ Γ p a b) (hr : c.Reachable)
    (w : Normalised c) (rec : ComposeRec D Δ (c.comp₁, c.decl, c.mass)) :
    Option (SubtypeVT D Δ Γ p a b) :=
  match hbox : GenChain.asBox? w.1 w.2.2.2.1 with
  | none => none
  | some v =>
      some (SubtypeVT.castEnds (v.2.2.1.down).symm (v.2.2.2.1.down).symm
        (SubtypeVT.mkBox
          (rec v.2.2.2.2.1
            (GenChain.Reachable.box w.1 (.normalise c hr w) w.2.2.2.1 v
              (Option.mem_def.mpr hbox))
            (Value.WellFormed.box_iff.mp (v.2.2.1.down ▸ hwa))
            (Value.WellFormed.box_iff.mp (v.2.2.2.1.down ▸ hwb))
            (MLt.of_card_le_of_descends_normalised
              (Nat.le_trans
                (GenChain.asBox?_comp₁_le w.1 w.2.2.2.1 v (Option.mem_def.mpr hbox))
                (GenChain.comp₁_le_of_nodes_subset w.2.2.2.2.2))
              v.2.2.2.2.2.1 w.2.1)))).1

/-- **The tuple case**, one recursive call per component. -/
noncomputable def composeTuple {D : DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx}
    {p : Variance} {a b : Value} (hwa : a.WellFormed D Δ)
    (hwb : b.WellFormed D Δ) (c : GenChain D Δ Γ p a b) (hr : c.Reachable)
    (w : Normalised c) (rec : ComposeRec D Δ (c.comp₁, c.decl, c.mass)) :
    Option (SubtypeVT D Δ Γ p a b) :=
  match htup : GenChain.asTuple? w.1 w.2.2.2.1 with
  | none => none
  | some v =>
      some (SubtypeVT.castEnds (v.2.2.1.down).symm (v.2.2.2.1.down).symm
        (SubtypeVT.mkTuple v.2.2.2.2.1 fun i hi hi' =>
          rec (v.2.2.2.2.2.1 i hi hi')
            (GenChain.Reachable.tuple w.1 (.normalise c hr w) w.2.2.2.1 v
              (Option.mem_def.mpr htup) i hi hi')
            (Value.WellFormed.tuple_iff.mp (v.2.2.1.down ▸ hwa) _
              (List.getElem_mem hi))
            (Value.WellFormed.tuple_iff.mp (v.2.2.2.1.down ▸ hwb) _
              (List.getElem_mem hi'))
            (MLt.of_card_le_of_descends_normalised
              (Nat.le_trans
                (GenChain.asTuple?_comp₁_le w.1 w.2.2.2.1 v
                  (Option.mem_def.mpr htup) i hi hi')
                (GenChain.comp₁_le_of_nodes_subset w.2.2.2.2.2))
              (v.2.2.2.2.2.2 i hi hi').1 w.2.1))).1

/-- **The ADT header case**: both endpoints are *folded* ADTs, so `Subtype-Adt`
    is rebuilt from one recursive call per type argument.

    The two descents compose: `GenChain.asAdtHeader?` gives the `adt ≤ adt` chain
    with componentwise `≤` on all three components and a covering clause, and
    `GenChain.asAdtArg?` descends *that* into the type arguments, reporting the
    `comp₂`/`comp₃` half of `Descends` — never a `Descends` on `npromoAt`, which
    is false (`SubtypeTWitness.comp₁_rises`) — plus its own covering clause.
    `descends_of_header` glues the two.

    `none` when the chain is not an ADT chain, when some element of the header
    chain is not an `adt ≤ adt` comparison, or when either endpoint is a
    *constructor* value — that last case is the field case, which is blocked on
    §21 of `reports/report-trans-proof-agent.md`. -/
noncomputable def composeAdt {D : DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx}
    {p : Variance} {a b : Value} (hwa : a.WellFormed D Δ)
    (hwb : b.WellFormed D Δ) (c : GenChain D Δ Γ p a b) (hr : c.Reachable)
    (w : Normalised c) (rec : ComposeRec D Δ (c.comp₁, c.decl, c.mass)) :
    Option (SubtypeVT D Δ Γ p a b) :=
  match hhdr : GenChain.asAdtHeader? w.1 with
  | none => none
  | some hd =>
  match harg : GenChain.asAdtArg? hd.hdr with
  | none => none
  | some ar =>
      @dite _ (a = Value.adt ar.1 ar.2.1 ar.2.2.1 ∧
          b = Value.adt ar.1 ar.2.2.2.1 ar.2.2.2.2.1)
        (Classical.propDecidable _)
        (fun hf =>
          some (SubtypeVT.castEnds hf.1.symm hf.2.symm
            (SubtypeVT.adtV ar.2.2.2.2.2.2.2.hlenα
              (fun i hi =>
                ar.2.2.2.2.2.2.2.hα i hi (ar.2.2.2.2.2.2.2.hlenα ▸ hi))
              ar.2.2.2.2.2.2.2.hlenτ
              (fun j hj =>
                rec (ar.2.2.2.2.2.2.2.args j hj
                      (ar.2.2.2.2.2.2.2.hlenτ ▸ hj))
                  (GenChain.Reachable.adtArg hd.hdr
                    (.adtHeader w.1 (.normalise c hr w) hd
                      (Option.mem_def.mpr hhdr))
                    ar (Option.mem_def.mpr harg) j hj
                    (ar.2.2.2.2.2.2.2.hlenτ ▸ hj))
                  ((Value.WellFormed.adt_iff.mp (hf.1 ▸ hwa)).2 _
                    (List.getElem_mem hj))
                  ((Value.WellFormed.adt_iff.mp (hf.2 ▸ hwb)).2 _
                    (List.getElem_mem (ar.2.2.2.2.2.2.2.hlenτ ▸ hj)))
                  (MLt.of_card_le_of_descends_normalised
                    (Nat.le_trans
                      (Nat.le_trans
                        (GenChain.asAdtArg?_comp₁_le hd.hdr ar
                          (Option.mem_def.mpr harg) j hj
                          (ar.2.2.2.2.2.2.2.hlenτ ▸ hj))
                        (GenChain.asAdtHeader?_comp₁_le w.1 hd
                          (Option.mem_def.mpr hhdr)))
                      (GenChain.comp₁_le_of_nodes_subset w.2.2.2.2.2))
                    (descends_of_header
                      (ar.2.2.2.2.2.2.2.hdesc j hj
                        (ar.2.2.2.2.2.2.2.hlenτ ▸ hj))
                      hd.hdecl hd.hmass)
                    w.2.1)))).1)
        (fun _ => none)

/-- **The mutable-loan case.**  When every element of the normalised chain is a
    structural `Subtype-MutableLoan`, the whole chain descends into the loan
    contents, the per-element lifetime constraints compose by `LftComp.trans`,
    and `Subtype-MutableLoan` is rebuilt at the running variance by
    `SubtypeVT.mutLoanV`.  A loan layer holds no ADT-unfolding node of its own,
    so the content chain's `comp₁` is bounded by the state's exactly as in the
    box case, and the tail pays (`Descends`) because peeling a loan strictly
    shrinks the derivation.  `none` when some element is not a structural loan —
    that is the introduction / elimination / `⊥` cases, handled elsewhere. -/
noncomputable def composeMutLoan {D : DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx}
    {p : Variance} {a b : Value} (hwa : a.WellFormed D Δ)
    (hwb : b.WellFormed D Δ) (c : GenChain D Δ Γ p a b) (hr : c.Reachable)
    (w : Normalised c) (rec : ComposeRec D Δ (c.comp₁, c.decl, c.mass)) :
    Option (SubtypeVT D Δ Γ p a b) :=
  match hml : GenChain.asMutLoan? w.1 with
  | none => none
  | some v =>
      some (SubtypeVT.castEnds (v.2.2.2.2.1.down).symm (v.2.2.2.2.2.1.down).symm
        (SubtypeVT.mutLoanV v.2.2.2.2.2.2.1.down
          (rec v.2.2.2.2.2.2.2.1
            (GenChain.Reachable.mutLoan w.1 (.normalise c hr w) v
              (Option.mem_def.mpr hml))
            (Value.WellFormed.mutLoan_iff.mp (v.2.2.2.2.1.down ▸ hwa))
            (Value.WellFormed.mutLoan_iff.mp (v.2.2.2.2.2.1.down ▸ hwb))
            (MLt.of_card_le_of_descends_normalised
              (Nat.le_trans (m := (w.1).comp₁)
                (DerivSkel.card_le_card_of_subset v.2.2.2.2.2.2.2.2.2)
                (GenChain.comp₁_le_of_nodes_subset w.2.2.2.2.2))
              v.2.2.2.2.2.2.2.2.1 w.2.1)))).1

/-- **The shared-loan case.**  The exact mirror of `composeMutLoan`, over
    `Subtype-SharedLoan`. -/
noncomputable def composeShrLoan {D : DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx}
    {p : Variance} {a b : Value} (hwa : a.WellFormed D Δ)
    (hwb : b.WellFormed D Δ) (c : GenChain D Δ Γ p a b) (hr : c.Reachable)
    (w : Normalised c) (rec : ComposeRec D Δ (c.comp₁, c.decl, c.mass)) :
    Option (SubtypeVT D Δ Γ p a b) :=
  match hsl : GenChain.asShrLoan? w.1 with
  | none => none
  | some v =>
      some (SubtypeVT.castEnds (v.2.2.2.2.1.down).symm (v.2.2.2.2.2.1.down).symm
        (SubtypeVT.shrLoanV v.2.2.2.2.2.2.1.down
          (rec v.2.2.2.2.2.2.2.1
            (GenChain.Reachable.shrLoan w.1 (.normalise c hr w) v
              (Option.mem_def.mpr hsl))
            (Value.WellFormed.shrLoan_iff.mp (v.2.2.2.2.1.down ▸ hwa))
            (Value.WellFormed.shrLoan_iff.mp (v.2.2.2.2.2.1.down ▸ hwb))
            (MLt.of_card_le_of_descends_normalised
              (Nat.le_trans (m := (w.1).comp₁)
                (DerivSkel.card_le_card_of_subset v.2.2.2.2.2.2.2.2.2)
                (GenChain.comp₁_le_of_nodes_subset w.2.2.2.2.2))
              v.2.2.2.2.2.2.2.2.1 w.2.1)))).1

/-- **The mutable-borrow case — the sandwich.**  When every element of the
    normalised chain is a structural `Subtype-MutableBorrow`, the chain descends
    into **two** content chains — the promise chain at `p.reverse` and the current
    chain at `p` — and `SubtypeVT.mutBorrowV` reassembles them.  The two recursions
    are ordered **independently**, each on its own `Descends` against the same
    parent measure; `SubtypeT.nodes_mutBorrow` guarantees the parent's nodes are
    exactly `hp.nodes ++ hc.nodes`, so neither side's `comp₁` can double the
    charge.  `none` when some element is not a structural borrow (or is invariant,
    which `descMutBorrow?` answers `none`). -/
noncomputable def composeMutBorrow {D : DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx}
    {p : Variance} {a b : Value} (hwa : a.WellFormed D Δ)
    (hwb : b.WellFormed D Δ) (c : GenChain D Δ Γ p a b) (hr : c.Reachable)
    (w : Normalised c) (rec : ComposeRec D Δ (c.comp₁, c.decl, c.mass)) :
    Option (SubtypeVT D Δ Γ p a b) :=
  match hmb : GenChain.asMutBorrow? w.1 with
  | none => none
  | some v => by
      have hrpc : (v.2.2.2.2.2.2.2.2.2.1.1).Reachable :=
        GenChain.Reachable.mutBorrowPromise w.1 (.normalise c hr w) v
          (Option.mem_def.mpr hmb)
      have hrcc : (v.2.2.2.2.2.2.2.2.2.2.1).Reachable :=
        GenChain.Reachable.mutBorrowCurrent w.1 (.normalise c hr w) v
          (Option.mem_def.mpr hmb)
      obtain ⟨α, τp, τc, β, τ'p, τ'c, ha, hb, hlft,
        ⟨pc, pcd, pcn⟩, ⟨cc, ccd, ccn⟩⟩ := v
      have hwa' := Value.WellFormed.mutBorrow_iff.mp (ha.down ▸ hwa)
      have hwb' := Value.WellFormed.mutBorrow_iff.mp (hb.down ▸ hwb)
      exact some (SubtypeVT.castEnds ha.down.symm hb.down.symm
        (SubtypeVT.mutBorrowV hlft.down
          (rec pc hrpc hwa'.2.1 hwb'.2.1
            (MLt.of_card_le_of_descends_normalised
              (Nat.le_trans (m := (w.1).comp₁)
                (DerivSkel.card_le_card_of_subset pcn)
                (GenChain.comp₁_le_of_nodes_subset w.2.2.2.2.2))
              pcd w.2.1))
          (rec cc hrcc hwa'.2.2 hwb'.2.2
            (MLt.of_card_le_of_descends_normalised
              (Nat.le_trans (m := (w.1).comp₁)
                (DerivSkel.card_le_card_of_subset ccn)
                (GenChain.comp₁_le_of_nodes_subset w.2.2.2.2.2))
              ccd w.2.1)))).1

/-- **The shared-borrow case.**  `Subtype-SharedBorrow`'s premise is a
    `SharedSubtype`, whose transitivity is standalone, so this needs **no**
    recursion into `compose`: `GenChain.asShrBorrow?` returns a closure that folds
    `SharedSubtype.trans` across the chain once `D` and the left value are known
    well-formed, and `SubtypeVT.shrBorrowV` wraps the result.  Threads `hD`
    (unused by the other cases). -/
noncomputable def composeShrBorrow {D : DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx}
    {p : Variance} {a b : Value} (hD : D.WellFormed) (hwa : a.WellFormed D Δ)
    (c : GenChain D Δ Γ p a b) (w : Normalised c) :
    Option (SubtypeVT D Δ Γ p a b) :=
  match GenChain.asShrBorrow? w.1 with
  | none => none
  | some v => by
      obtain ⟨α, τa, β, τb, ha, hb, hlft, fss⟩ := v
      exact some (SubtypeVT.castEnds ha.down.symm hb.down.symm
        (SubtypeVT.shrBorrowV hlft.down
          (fss hD (Value.WellFormed.shrBorrow_iff.mp (ha.down ▸ hwa))))).1

/-- **The mutable-loan-introduction case (`Subtype-MutableLoan-Same`).**  When the
    chain's **last** element introduces a mutable loan on the right at
    `covariant`, `asMutLoanSame?` peels it to the content chain `a → τ'` (front
    unchanged), one recursive call rebuilds `a ≤ τ'`, and `Subtype-MutableLoan-Same`
    reintroduces the loan.  The introduced layer holds no ADT-unfolding node, so
    the content chain's `comp₁` is bounded by the state's, and the tail pays
    (`Descends`) because dropping the introduced loan strictly shrinks the mass.
    `none` at other variances (the last element reclassifies) or when the last
    element is not a `-Same` introduction.  All three variances: at `covariant`
    the last element is a `-Same` introduction, at `contravariant` a
    `-Dead-Left` elimination of the reversed derivation, at `invariant` both —
    the `build` closure (from `asMutLoanSame?`) absorbs the variance-specific
    reconstruction. -/
noncomputable def composeMutLoanSame {D : DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx}
    {p : Variance} {a b : Value} (hwa : a.WellFormed D Δ)
    (hwb : b.WellFormed D Δ) (c : GenChain D Δ Γ p a b) (hr : c.Reachable)
    (w : Normalised c) (rec : ComposeRec D Δ (c.comp₁, c.decl, c.mass)) :
    Option (SubtypeVT D Δ Γ p a b) :=
  match hmls : GenChain.asMutLoanSame? w.1 with
  | none => none
  | some v => by
      have hrc' : (v.2.2.2.2.1).Reachable :=
        GenChain.Reachable.mutLoanSame w.1 (.normalise c hr w) v
          (Option.mem_def.mpr hmls)
      obtain ⟨α, τ', build, hb, c', hdesc, hnodes⟩ := v
      exact some (build
        (rec c' hrc' hwa
          (Value.WellFormed.mutLoan_iff.mp (hb.down ▸ hwb))
          (MLt.of_card_le_of_descends_normalised
            (Nat.le_trans (m := (w.1).comp₁)
              (DerivSkel.card_le_card_of_subset hnodes)
              (GenChain.comp₁_le_of_nodes_subset w.2.2.2.2.2))
            hdesc w.2.1)))

/-- **The shared-loan-introduction case (`Subtype-SharedLoan-Right`).**  The exact
    mirror of `composeMutLoanSame` over `Subtype-SharedLoan-Right`. -/
noncomputable def composeShrLoanRight {D : DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx}
    {p : Variance} {a b : Value} (hwa : a.WellFormed D Δ)
    (hwb : b.WellFormed D Δ) (c : GenChain D Δ Γ p a b) (hr : c.Reachable)
    (w : Normalised c) (rec : ComposeRec D Δ (c.comp₁, c.decl, c.mass)) :
    Option (SubtypeVT D Δ Γ p a b) :=
  match hslr : GenChain.asShrLoanRight? w.1 with
  | none => none
  | some v => by
      have hrc' : (v.2.2.2.2.1).Reachable :=
        GenChain.Reachable.shrLoanRight w.1 (.normalise c hr w) v
          (Option.mem_def.mpr hslr)
      obtain ⟨α, τ', build, hb, c', hdesc, hnodes⟩ := v
      exact some (build
        (rec c' hrc' hwa
          (Value.WellFormed.shrLoan_iff.mp (hb.down ▸ hwb))
          (MLt.of_card_le_of_descends_normalised
            (Nat.le_trans (m := (w.1).comp₁)
              (DerivSkel.card_le_card_of_subset hnodes)
              (GenChain.comp₁_le_of_nodes_subset w.2.2.2.2.2))
            hdesc w.2.1)))

/-- **The mutable dead-loan-elimination case (`Subtype-MutableLoan-Dead-Left`).**
    When the chain's **first** element peels a mutable loan off the left,
    `asMutLoanDeadLeft?` drops it to the content chain `τ → b` (the rest of the
    chain unchanged), one recursive call rebuilds `τ ≤ b`, and the `build` closure
    re-attaches the loan.  The peeled layer holds no ADT-unfolding node, so the
    content chain's `comp₁` is bounded by the state's, and the tail pays
    (`Descends`) because dropping the loan strictly shrinks the mass.  All three
    variances: `covariant` is the dead-left elimination, `contravariant` reads as
    a `-Same` introduction, `invariant` both; `none` when the contravariant
    reading is the forget-back-gated `-Right` rule. -/
noncomputable def composeMutLoanDeadLeft {D : DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx}
    {p : Variance} {a b : Value} (hwa : a.WellFormed D Δ)
    (hwb : b.WellFormed D Δ) (c : GenChain D Δ Γ p a b) (hr : c.Reachable)
    (w : Normalised c) (rec : ComposeRec D Δ (c.comp₁, c.decl, c.mass)) :
    Option (SubtypeVT D Δ Γ p a b) :=
  match hmldl : GenChain.asMutLoanDeadLeft? w.1 with
  | none => none
  | some v => by
      have hrc' : (v.2.2.2.2.1).Reachable :=
        GenChain.Reachable.mutLoanDeadLeft w.1 (.normalise c hr w) v
          (Option.mem_def.mpr hmldl)
      obtain ⟨α, τ, build, ha, c', hdesc, hnodes⟩ := v
      exact some (build
        (rec c' hrc'
          (Value.WellFormed.mutLoan_iff.mp (ha.down ▸ hwa))
          hwb
          (MLt.of_card_le_of_descends_normalised
            (Nat.le_trans (m := (w.1).comp₁)
              (DerivSkel.card_le_card_of_subset hnodes)
              (GenChain.comp₁_le_of_nodes_subset w.2.2.2.2.2))
            hdesc w.2.1)))

/-- **The shared dead-loan-elimination case (`Subtype-SharedLoan-Dead-Left`).**
    The exact mirror of `composeMutLoanDeadLeft`; shared loans have no
    forget-back-gated reading, so all three variances land. -/
noncomputable def composeShrLoanDeadLeft {D : DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx}
    {p : Variance} {a b : Value} (hwa : a.WellFormed D Δ)
    (hwb : b.WellFormed D Δ) (c : GenChain D Δ Γ p a b) (hr : c.Reachable)
    (w : Normalised c) (rec : ComposeRec D Δ (c.comp₁, c.decl, c.mass)) :
    Option (SubtypeVT D Δ Γ p a b) :=
  match hsldl : GenChain.asShrLoanDeadLeft? w.1 with
  | none => none
  | some v => by
      have hrc' : (v.2.2.2.2.1).Reachable :=
        GenChain.Reachable.shrLoanDeadLeft w.1 (.normalise c hr w) v
          (Option.mem_def.mpr hsldl)
      obtain ⟨α, τ, build, ha, c', hdesc, hnodes⟩ := v
      exact some (build
        (rec c' hrc'
          (Value.WellFormed.shrLoan_iff.mp (ha.down ▸ hwa))
          hwb
          (MLt.of_card_le_of_descends_normalised
            (Nat.le_trans (m := (w.1).comp₁)
              (DerivSkel.card_le_card_of_subset hnodes)
              (GenChain.comp₁_le_of_nodes_subset w.2.2.2.2.2))
            hdesc w.2.1)))

/-- **The forget-back-gated cases (`Subtype-Bot`,
    `Subtype-MutableBorrow-Dead-Right`, `Subtype-SharedBorrow-Dead-Right`).**
    The chain's last element applies a rule whose only premise about its left
    value is a `ForgettableT`; `GenChain.forgetGateBack?` transports that premise
    back to the chain's left end through `forgetBack`, and re-applies the rule
    there through the builder closure it returns, with `Compat.refl` for the
    (now trivial) compatibility between the left end and itself.

    This handler makes **no** recursive call into `composeFuel` — the whole
    recursion it performs is on the forgettability side, which terminates on its
    own measure — so it adds no `decreasing_by` goal.  Covariant only: at the
    other variances the same right end reads as a *left* end of the reversed
    derivation, a different (and disjoint) analysis. -/
noncomputable def composeForgetGate {D : DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx}
    {p : Variance} {a b : Value} (hD : D.WellFormed) (hwa : a.WellFormed D Δ)
    (c : GenChain D Δ Γ p a b) (w : Normalised c) :
    Option (SubtypeVT D Δ Γ p a b) := by
  cases p with
  | covariant =>
      exact match GenChain.forgetGateBack? hD w.1 hwa with
        | none => none
        | some v => some (v.1 v.2 (Compat.refl rfl))
  | contravariant => exact none
  | invariant => exact none

/-- **Composing a chain of symbolic derivations**, in fuel form.

    The state is a plain `GenChain` and `comp₁` is `DerivSkel.card c.nodes` — the
    number of *distinct* ADT-unfolding nodes the chain can still reach (§17/§18 of
    `reports/report-nodes-gate-agent.md`).  An ordinary descent never adds such a
    node, and normalisation only removes them, so `comp₁` does not rise across a
    recursive call; `MLt.of_card_le_of_descends_normalised` composes that card
    bound with the descent's `Descends` and the normalisation's `MLe`.  Only
    block birth, in the ADT *field* case, moves `comp₁`, and it moves it *down*.

    The body is now pure dispatch: normalise, then try each case in turn.  The
    single remaining `sorry` is the loans / borrows / `⊥` shapes and the
    unfolded-ADT shapes. -/
noncomputable def composeFuel (n₁ n₂ n₃ : Nat) {D : DeclCtx} {Δ : TyVarCtx}
    {Γ : LftCtx} {p : Variance} {a b : Value} (hD : D.WellFormed)
    (hwa : a.WellFormed D Δ) (hwb : b.WellFormed D Δ)
    (c : GenChain D Δ Γ p a b) (hr : c.Reachable)
    (h₁ : c.comp₁ ≤ n₁) (h₂ : c.decl ≤ n₂)
    (h₃ : c.mass ≤ n₃) :
    SubtypeVT D Δ Γ p a b :=
  match GenChain.normaliseFull (c.decl + 1) c (Nat.lt_succ_self _) with
  | .inl g => g.1.denote
  | .inr w =>
      match composeBox hwa hwb c hr w
          (fun c' hr' hwa' hwb' hlt =>
            composeFuel c'.comp₁ c'.decl c'.mass
              hD hwa' hwb' c' hr' (Nat.le_refl _) (Nat.le_refl _) (Nat.le_refl _)) with
      | some r => r
      | none =>
      match composeTuple hwa hwb c hr w
          (fun c' hr' hwa' hwb' hlt =>
            composeFuel c'.comp₁ c'.decl c'.mass
              hD hwa' hwb' c' hr' (Nat.le_refl _) (Nat.le_refl _) (Nat.le_refl _)) with
      | some r => r
      | none =>
      match composeAdt hwa hwb c hr w
          (fun c' hr' hwa' hwb' hlt =>
            composeFuel c'.comp₁ c'.decl c'.mass
              hD hwa' hwb' c' hr' (Nat.le_refl _) (Nat.le_refl _) (Nat.le_refl _)) with
      | some r => r
      | none =>
      match composeMutLoan hwa hwb c hr w
          (fun c' hr' hwa' hwb' hlt =>
            composeFuel c'.comp₁ c'.decl c'.mass
              hD hwa' hwb' c' hr' (Nat.le_refl _) (Nat.le_refl _) (Nat.le_refl _)) with
      | some r => r
      | none =>
      match composeShrLoan hwa hwb c hr w
          (fun c' hr' hwa' hwb' hlt =>
            composeFuel c'.comp₁ c'.decl c'.mass
              hD hwa' hwb' c' hr' (Nat.le_refl _) (Nat.le_refl _) (Nat.le_refl _)) with
      | some r => r
      | none =>
      match composeMutBorrow hwa hwb c hr w
          (fun c' hr' hwa' hwb' hlt =>
            composeFuel c'.comp₁ c'.decl c'.mass
              hD hwa' hwb' c' hr' (Nat.le_refl _) (Nat.le_refl _) (Nat.le_refl _)) with
      | some r => r
      | none =>
      match composeShrBorrow hD hwa c w with
      | some r => r
      | none =>
      match composeMutLoanSame hwa hwb c hr w
          (fun c' hr' hwa' hwb' hlt =>
            composeFuel c'.comp₁ c'.decl c'.mass
              hD hwa' hwb' c' hr' (Nat.le_refl _) (Nat.le_refl _) (Nat.le_refl _)) with
      | some r => r
      | none =>
      match composeShrLoanRight hwa hwb c hr w
          (fun c' hr' hwa' hwb' hlt =>
            composeFuel c'.comp₁ c'.decl c'.mass
              hD hwa' hwb' c' hr' (Nat.le_refl _) (Nat.le_refl _) (Nat.le_refl _)) with
      | some r => r
      | none =>
      match composeMutLoanDeadLeft hwa hwb c hr w
          (fun c' hr' hwa' hwb' hlt =>
            composeFuel c'.comp₁ c'.decl c'.mass
              hD hwa' hwb' c' hr' (Nat.le_refl _) (Nat.le_refl _) (Nat.le_refl _)) with
      | some r => r
      | none =>
      match composeShrLoanDeadLeft hwa hwb c hr w
          (fun c' hr' hwa' hwb' hlt =>
            composeFuel c'.comp₁ c'.decl c'.mass
              hD hwa' hwb' c' hr' (Nat.le_refl _) (Nat.le_refl _) (Nat.le_refl _)) with
      | some r => r
      | none =>
      match composeForgetGate hD hwa c w with
      | some r => r
      | none => sorry
termination_by (n₁, n₂, n₃)
decreasing_by
  · exact fuelLt hlt h₁ h₂ h₃
  · exact fuelLt hlt h₁ h₂ h₃
  · exact fuelLt hlt h₁ h₂ h₃
  · exact fuelLt hlt h₁ h₂ h₃
  · exact fuelLt hlt h₁ h₂ h₃
  · exact fuelLt hlt h₁ h₂ h₃
  · exact fuelLt hlt h₁ h₂ h₃
  · exact fuelLt hlt h₁ h₂ h₃
  · exact fuelLt hlt h₁ h₂ h₃
  · exact fuelLt hlt h₁ h₂ h₃

/-! ## The contract, discharged

`composeFuel` has exactly the shape `ComposeFuel` asks for, so
`ComposeChain.ofFuel` gives the contract and `Subtype.trans_of_compose` the
theorem — which is what removes the `sorry` in `BC.Proofs.Transitivity`. -/

/-- `composeFuel` *is* the fuel form the contract asks for. -/
noncomputable def composeChain : ComposeChain := ComposeChain.ofFuel composeFuel

/-- **Transitivity of subtyping**, from the construction. -/
theorem Subtype.transOfCompose {D : DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx}
    {a b c : Value} (hD : D.WellFormed) (hwa : a.WellFormed D Δ)
    (h₀ : Subtype D Δ Γ a b) (h₁ : Subtype D Δ Γ b c) : Subtype D Δ Γ a c :=
  Subtype.trans_of_compose composeChain hD hwa h₀ h₁

end BorrowCheck.BC
