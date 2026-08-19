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

/-- What `GenChain.normaliseFull` hands a dispatch case: the same endpoints, a
    lexicographic `≤` on the last two components, `Normal`, `NoRefl`, and a
    covering clause back to the state's own chain. -/
abbrev Normalised {D : DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx} {p : Variance}
    {a b : Value} (c : GenChain D Δ Γ p a b) : Type :=
  { c' : GenChain D Δ Γ p a b //
    MLe c'.measure c.measure ∧ c'.Normal ∧ c'.NoRefl ∧
    ∀ s ∈ c'.roots, Roots.Covers c.roots s }

/-- **The recursive call, as a parameter.**  A case may call it on any state
    whose measure is `MLt`-below the one it was given; the fuel arithmetic is
    `composeFuel`'s business and no case sees it. -/
abbrev ComposeRec (D : DeclCtx) (Δ : TyVarCtx) (m : Nat × Nat × Nat) : Type :=
  ∀ {Γ' : LftCtx} {p' : Variance} {a' b' : Value}
    (st' : RootedChain D Δ Γ' p' a' b'), a'.WellFormed D Δ →
    b'.WellFormed D Δ → MLt st'.measure m → SubtypeVT D Δ Γ' p' a' b'

/-- **The box case.**  `none` when the chain is not a chain of boxes. -/
noncomputable def composeBox {D : DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx}
    {p : Variance} {a b : Value} (hwa : a.WellFormed D Δ)
    (hwb : b.WellFormed D Δ) (st : RootedChain D Δ Γ p a b)
    (w : Normalised st.chain) (rec : ComposeRec D Δ st.measure) :
    Option (SubtypeVT D Δ Γ p a b) :=
  match GenChain.asBox? w.1 w.2.2.2.1 with
  | none => none
  | some v =>
      some (SubtypeVT.castEnds (v.2.2.1.down).symm (v.2.2.2.1.down).symm
        (SubtypeVT.mkBox
          (rec (st.descend v.2.2.2.2.1
                (GenChain.covers_trans v.2.2.2.2.2.2 w.2.2.2.2))
            (Value.WellFormed.box_iff.mp (v.2.2.1.down ▸ hwa))
            (Value.WellFormed.box_iff.mp (v.2.2.2.1.down ▸ hwb))
            (RootedChain.mlt_of_descends_normalised v.2.2.2.2.2.1 w.2.1)))).1

/-- **The tuple case**, one recursive call per component. -/
noncomputable def composeTuple {D : DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx}
    {p : Variance} {a b : Value} (hwa : a.WellFormed D Δ)
    (hwb : b.WellFormed D Δ) (st : RootedChain D Δ Γ p a b)
    (w : Normalised st.chain) (rec : ComposeRec D Δ st.measure) :
    Option (SubtypeVT D Δ Γ p a b) :=
  match GenChain.asTuple? w.1 w.2.2.2.1 with
  | none => none
  | some v =>
      some (SubtypeVT.castEnds (v.2.2.1.down).symm (v.2.2.2.1.down).symm
        (SubtypeVT.mkTuple v.2.2.2.2.1 fun i hi hi' =>
          rec (st.descend (v.2.2.2.2.2.1 i hi hi')
                (GenChain.covers_trans (v.2.2.2.2.2.2 i hi hi').2 w.2.2.2.2))
            (Value.WellFormed.tuple_iff.mp (v.2.2.1.down ▸ hwa) _
              (List.getElem_mem hi))
            (Value.WellFormed.tuple_iff.mp (v.2.2.2.1.down ▸ hwb) _
              (List.getElem_mem hi'))
            (RootedChain.mlt_of_descends_normalised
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
    (hwb : b.WellFormed D Δ) (st : RootedChain D Δ Γ p a b)
    (w : Normalised st.chain) (rec : ComposeRec D Δ st.measure) :
    Option (SubtypeVT D Δ Γ p a b) :=
  match GenChain.asAdtHeader? w.1 with
  | none => none
  | some hd =>
  match GenChain.asAdtArg? hd.hdr with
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
                rec (st.descend
                      (ar.2.2.2.2.2.2.2.args j hj
                        (ar.2.2.2.2.2.2.2.hlenτ ▸ hj))
                      (GenChain.covers_trans
                        (GenChain.covers_trans
                          (ar.2.2.2.2.2.2.2.hroots j hj
                            (ar.2.2.2.2.2.2.2.hlenτ ▸ hj))
                          hd.hroots)
                        w.2.2.2.2))
                  ((Value.WellFormed.adt_iff.mp (hf.1 ▸ hwa)).2 _
                    (List.getElem_mem hj))
                  ((Value.WellFormed.adt_iff.mp (hf.2 ▸ hwb)).2 _
                    (List.getElem_mem (ar.2.2.2.2.2.2.2.hlenτ ▸ hj)))
                  (RootedChain.mlt_of_descends_normalised
                    (descends_of_header
                      (ar.2.2.2.2.2.2.2.hdesc j hj
                        (ar.2.2.2.2.2.2.2.hlenτ ▸ hj))
                      hd.hdecl hd.hmass)
                    w.2.1)))).1)
        (fun _ => none)

/-- **Composing a chain of symbolic derivations**, in fuel form.

    The state is a `RootedChain`: the chain plus the roots that cover it, with
    `comp₁` read off the *roots* rather than off the chain (§55 of
    `reports/report-main-subtype-trans-height-bound.md`).  An ordinary descent
    keeps the root list, so `RootedChain.descend` is the only state transition
    used here and `comp₁` is literally the same number on both sides — which is
    what `RootedChain.mlt_of_descends_normalised` exploits.  Only block birth,
    in the ADT *field* case, will move `comp₁`, and it moves it *down*.

    The body is now pure dispatch: normalise, then try each case in turn.  The
    single remaining `sorry` is the loans / borrows / `⊥` shapes and the
    unfolded-ADT shapes. -/
noncomputable def composeFuel (n₁ n₂ n₃ : Nat) {D : DeclCtx} {Δ : TyVarCtx}
    {Γ : LftCtx} {p : Variance} {a b : Value} (hD : D.WellFormed)
    (hwa : a.WellFormed D Δ) (hwb : b.WellFormed D Δ)
    (st : RootedChain D Δ Γ p a b)
    (h₁ : Roots.npromo st.roots ≤ n₁) (h₂ : st.chain.decl ≤ n₂)
    (h₃ : st.chain.mass ≤ n₃) :
    SubtypeVT D Δ Γ p a b :=
  match GenChain.normaliseFull (st.chain.decl + 1) st.chain (Nat.lt_succ_self _) with
  | .inl g => g.1.denote
  | .inr w =>
      match composeBox hwa hwb st w
          (fun st' hwa' hwb' hlt =>
            composeFuel (Roots.npromo st'.roots) st'.chain.decl st'.chain.mass
              hD hwa' hwb' st' (Nat.le_refl _) (Nat.le_refl _) (Nat.le_refl _)) with
      | some r => r
      | none =>
      match composeTuple hwa hwb st w
          (fun st' hwa' hwb' hlt =>
            composeFuel (Roots.npromo st'.roots) st'.chain.decl st'.chain.mass
              hD hwa' hwb' st' (Nat.le_refl _) (Nat.le_refl _) (Nat.le_refl _)) with
      | some r => r
      | none =>
      match composeAdt hwa hwb st w
          (fun st' hwa' hwb' hlt =>
            composeFuel (Roots.npromo st'.roots) st'.chain.decl st'.chain.mass
              hD hwa' hwb' st' (Nat.le_refl _) (Nat.le_refl _) (Nat.le_refl _)) with
      | some r => r
      | none => sorry
termination_by (n₁, n₂, n₃)
decreasing_by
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
