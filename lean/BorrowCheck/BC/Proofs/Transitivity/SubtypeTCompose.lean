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
    (c' : GenChain D Δ Γ' p' a' b'), c'.Reachable → c'.Fresh → a'.WellFormed D Δ →
    b'.WellFormed D Δ → MLt (c'.comp₁, c'.decl, c'.mass) m →
    SubtypeVT D Δ Γ' p' a' b'


/-- **The box case.**  `none` when the chain is not a chain of boxes. -/
noncomputable def composeBox {D : DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx}
    {p : Variance} {a b : Value} (hwa : a.WellFormed D Δ)
    (hwb : b.WellFormed D Δ) (c : GenChain D Δ Γ p a b) (hr : c.Reachable)
    (hf : c.Fresh) (w : Normalised c)
    (rec : ComposeRec D Δ (c.comp₁, c.decl, c.mass)) :
    Option (SubtypeVT D Δ Γ p a b) :=
  match hbox : GenChain.asBox? w.1 w.2.2.2.1 with
  | none => none
  | some v =>
      some (SubtypeVT.castEnds (v.2.2.1.down).symm (v.2.2.2.1.down).symm
        (SubtypeVT.mkBox
          (rec v.2.2.2.2.1
            (GenChain.Reachable.box w.1 (.normalise c hr w) w.2.2.2.1 v
              (Option.mem_def.mpr hbox))
            (GenChain.Fresh.of_sublist
              (GenChain.asBox?_nodes_subset w.1 w.2.2.2.1 v
                (Option.mem_def.mpr hbox))
              (Normalised.fresh w hf))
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
    (hf : c.Fresh) (w : Normalised c)
    (rec : ComposeRec D Δ (c.comp₁, c.decl, c.mass)) :
    Option (SubtypeVT D Δ Γ p a b) :=
  match htup : GenChain.asTuple? w.1 w.2.2.2.1 with
  | none => none
  | some v =>
      some (SubtypeVT.castEnds (v.2.2.1.down).symm (v.2.2.2.1.down).symm
        (SubtypeVT.mkTuple v.2.2.2.2.1 fun i hi hi' =>
          rec (v.2.2.2.2.2.1 i hi hi')
            (GenChain.Reachable.tuple w.1 (.normalise c hr w) w.2.2.2.1 v
              (Option.mem_def.mpr htup) i hi hi')
            (GenChain.Fresh.of_sublist
              (GenChain.asTuple?_nodes_subset w.1 w.2.2.2.1 v
                (Option.mem_def.mpr htup) i hi hi')
              (Normalised.fresh w hf))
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
    (hf : c.Fresh) (w : Normalised c)
    (rec : ComposeRec D Δ (c.comp₁, c.decl, c.mass)) :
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
        (fun hab =>
          some (SubtypeVT.castEnds hab.1.symm hab.2.symm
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
                  (GenChain.Fresh.of_subperm
                    (List.Subperm.trans
                      (GenChain.asAdtArg?_nodes_subset hd.hdr ar
                        (Option.mem_def.mpr harg) j hj
                        (ar.2.2.2.2.2.2.2.hlenτ ▸ hj))
                      (GenChain.asAdtHeader?_nodes_subset w.1 hd
                        (Option.mem_def.mpr hhdr)).subperm)
                    (Normalised.fresh w hf))
                  ((Value.WellFormed.adt_iff.mp (hab.1 ▸ hwa)).2 _
                    (List.getElem_mem hj))
                  ((Value.WellFormed.adt_iff.mp (hab.2 ▸ hwb)).2 _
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

/-! ## The ADT field case

`composeAdt` answers `none` as soon as an endpoint is a *constructor* value, and
that is the field case (§20.1 of `reports/report-nodes-gate-agent.md`): the chain
unfolds an ADT, **consumes** the `Subtype-Cons-Adt` / `Subtype-Adt-Struct` node
that did the unfolding, and recurses on the fields.

Two views of the same normalised chain supply the reconstruction.
`GenChain.asAdtHeader?` → `GenChain.asAdtArg?` composes the `adt ≤ adt` premise
that all three ADT rules share — that is `composeHeader`, and it is
`composeAdt`'s own term with the endpoint `dite` removed, since here the
endpoints are *not* both folded.  `GenChain.asAdtField?` supplies the per-field
chains.

The measure is the whole point of the stamp migration.  The field descent is the
one descent that is not tail-strict, so it must pay in `comp₁`; it does, through
`GenChain.field_descent`, which needs the **split** of the parent's node
occurrences around the consumed one.  The split is *false* at
`Gen.asAdtField?`'s two block branches (`consAdtFields` / `adtAdtFields` consume
nothing), so it cannot be a field of `AdtFieldsG` / `AdtFieldsChain` (§51.3) and
is taken here, at the dispatch, as a `Classical.propDecidable` guard: when the
descent really does consume an occurrence the case fires, and when it does not —
an all-block chain, where `comp₁` provably does not move — it declines and the
shape stays in `composeFuel`'s fallback. -/

/-- A `HasAdtFields` presentation determines the value's ADT arguments.  This is
    what identifies the *field* view and the *header* view of one endpoint. -/
theorem Value.HasAdtFields.hasAdtArgs {D : DeclCtx} {v : Value} {T : String}
    {αs : List (Option Lifetime)} {τs : List Value} {n : Nat} {fs : List Value}
    (h : v.HasAdtFields D T αs τs n fs) : v.HasAdtArgs T αs τs := by
  rcases h with ⟨hv, _⟩ | ⟨υs, hv, _⟩
  · exact Or.inl hv
  · exact Or.inr ⟨n, υs, hv⟩

/-- Well-formedness of an ADT-family value gives well-formedness of its *folded*
    form — for a constructor value that is `Value.WellFormed.cons_iff`'s first
    conjunct.  The field case needs it because its endpoints need not be folded,
    while the header premise it rebuilds is stated on the folded values. -/
theorem Value.HasAdtArgs.wellFormed_adt {D : DeclCtx} {Δ : TyVarCtx} {v : Value}
    {T : String} {αs : List (Option Lifetime)} {τs : List Value}
    (h : v.HasAdtArgs T αs τs) (hwf : v.WellFormed D Δ) :
    (Value.adt T αs τs).WellFormed D Δ := by
  rcases h with hv | ⟨n, υs, hv⟩
  · exact hv ▸ hwf
  · exact (Value.WellFormed.cons_iff.mp (hv ▸ hwf)).1

/-- **The constructor index the field case dispatches at**: the one named by
    whichever endpoint is a constructor value.  `composeAdt` has already
    answered `none`, so at least one of them is (§20.1); `0` is a harmless
    default, since `GenChain.asAdtField?` then simply fails. -/
def Value.fieldCtor : Value → Value → Nat
  | .cons _ n _ _ _, _ => n
  | _, .cons _ n _ _ _ => n
  | _, _ => 0

/-- **The composed ADT header of a field-case chain**: the folded arguments of
    the two endpoints, together with the `adt ≤ adt` derivation the three
    ADT-unfolding rules take as a premise. -/
structure AdtHeaderOut (D : DeclCtx) (Δ : TyVarCtx) (Γ : LftCtx) (p : Variance)
    (a b : Value) : Type where
  T : String
  αs : List (Option Lifetime)
  τs : List Value
  αs' : List (Option Lifetime)
  τs' : List Value
  ha : a.HasAdtArgs T αs τs
  hb : b.HasAdtArgs T αs' τs'
  hdr : SubtypeVT D Δ Γ p (.adt T αs τs) (.adt T αs' τs')

/-- **Composing the ADT header**, one recursive call per type argument.  This is
    `composeAdt`'s inner term verbatim — same two descents, same
    `descends_of_header` glue, same freshness transport (`Subperm`, because the
    type-argument descent is the variance-reversing one, §51.2) — with the
    endpoint `dite` dropped: the field case's endpoints are exactly the ones
    that fail it.

    **Two routes, tried in order.**  The header chain an element hands over is a
    *nested* premise, so it is **not** covered by the state's `NoRefl`: the only
    two rules that can conclude `adt T α⃗ τ⃗ ≤ adt T α⃗' τ⃗'` are `Subtype-Adt` and
    `Subtype-Refl` (every other rule pins one endpoint to a different value
    former), and `SubtypeVT.asAdt?` — hence `GenChain.asAdtArg?` — answers `none`
    on the reflexive one.  So a chain element like
    `Subtype-Cons ⟨…, hadt := Subtype-Refl, …⟩` makes the *argument* descent fail
    even though the *header* view succeeded.

    The fix needs no new machinery: reflexivity elements are exactly what
    `GenChain.normaliseFull` drops.  When dropping them leaves a **single**
    element the header is that element's own denotation (`Gen.denote`) — no
    recursive call, hence no measure obligation at all.  Only when a genuinely
    multi-element chain survives does the type-argument descent run, and it then
    runs on `hd.hdr` exactly as before, so the measure plumbing is untouched.
    (Running it on the *normalised* chain instead would need componentwise
    `decl`/`mass` bounds, which `normaliseFull` deliberately does not report —
    §56.1.) -/
noncomputable def composeHeader {D : DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx}
    {p : Variance} {a b : Value} (hwa : a.WellFormed D Δ)
    (hwb : b.WellFormed D Δ) (c : GenChain D Δ Γ p a b) (hr : c.Reachable)
    (hf : c.Fresh) (w : Normalised c)
    (rec : ComposeRec D Δ (c.comp₁, c.decl, c.mass)) :
    Option (AdtHeaderOut D Δ Γ p a b) :=
  match hhdr : GenChain.asAdtHeader? w.1 with
  | none => none
  | some hd =>
  match GenChain.normaliseFull (hd.hdr.decl + 1) hd.hdr (Nat.lt_succ_self _) with
  | .inl g =>
      some
        { T := hd.T, αs := hd.αs, τs := hd.τs
          αs' := hd.αs', τs' := hd.τs'
          ha := hd.ha
          hb := hd.hb
          hdr := g.1.denote }
  | .inr _ =>
  match harg : GenChain.asAdtArg? hd.hdr with
  | none => none
  | some ar => by
      obtain ⟨T, αs, τs, αs', τs', hLp, hRp, ac⟩ := ar
      injection hLp.down with hT hαs hτs
      injection hRp.down with _ hαs' hτs'
      subst hT; subst hαs; subst hτs; subst hαs'; subst hτs'
      exact some
        { T := hd.T, αs := hd.αs, τs := hd.τs
          αs' := hd.αs', τs' := hd.τs'
          ha := hd.ha
          hb := hd.hb
          hdr := SubtypeVT.adtV ac.hlenα
            (fun i hi => ac.hα i hi (ac.hlenα ▸ hi))
            ac.hlenτ
            (fun j hj =>
              rec (ac.args j hj (ac.hlenτ ▸ hj))
                (GenChain.Reachable.adtArg hd.hdr
                  (.adtHeader w.1 (.normalise c hr w) hd
                    (Option.mem_def.mpr hhdr))
                  ⟨hd.T, hd.αs, hd.τs, hd.αs', hd.τs', hLp, hRp, ac⟩
                  (Option.mem_def.mpr harg) j hj (ac.hlenτ ▸ hj))
                (GenChain.Fresh.of_subperm
                  (List.Subperm.trans
                    (GenChain.asAdtArg?_nodes_subset hd.hdr
                      ⟨hd.T, hd.αs, hd.τs, hd.αs', hd.τs', hLp, hRp, ac⟩
                      (Option.mem_def.mpr harg) j hj (ac.hlenτ ▸ hj))
                    (GenChain.asAdtHeader?_nodes_subset w.1 hd
                      (Option.mem_def.mpr hhdr)).subperm)
                  (Normalised.fresh w hf))
                (by
                  exact (Value.WellFormed.adt_iff.mp
                    (Value.HasAdtArgs.wellFormed_adt hd.ha hwa)).2 _
                    (List.getElem_mem hj))
                (by
                  exact (Value.WellFormed.adt_iff.mp
                    (Value.HasAdtArgs.wellFormed_adt hd.hb hwb)).2 _
                    (List.getElem_mem (ac.hlenτ ▸ hj)))
                (MLt.of_card_le_of_descends_normalised
                  (Nat.le_trans
                    (Nat.le_trans
                      (GenChain.asAdtArg?_comp₁_le hd.hdr
                        ⟨hd.T, hd.αs, hd.τs, hd.αs', hd.τs', hLp, hRp, ac⟩
                        (Option.mem_def.mpr harg) j hj (ac.hlenτ ▸ hj))
                      (GenChain.asAdtHeader?_comp₁_le w.1 hd
                        (Option.mem_def.mpr hhdr)))
                    (GenChain.comp₁_le_of_nodes_subset w.2.2.2.2.2))
                  (descends_of_header
                    (ac.hdesc j hj (ac.hlenτ ▸ hj))
                    hd.hdecl hd.hmass)
                  w.2.1)) }

/-- Reading the header derivation at the *field* view's arguments.  The two
    views describe the same two endpoints, so `Value.HasAdtArgs.args_eq`
    identifies their declarations and argument lists. -/
def AdtHeaderOut.atFields {D : DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx}
    {p : Variance} {a b : Value} (hdo : AdtHeaderOut D Δ Γ p a b)
    {T : String} {ctor : Nat} {αs αs' : List (Option Lifetime)}
    {τs τs' left right : List Value}
    (ha : a.HasAdtFields D T αs τs ctor left)
    (hb : b.HasAdtFields D T αs' τs' ctor right) :
    SubtypeVT D Δ Γ p (.adt T αs τs) (.adt T αs' τs') := by
  have hA := ha.hasAdtArgs.args_eq hdo.ha
  have hB := hb.hasAdtArgs.args_eq hdo.hb
  rw [hA.1, hA.2.1, hA.2.2, hB.2.1, hB.2.2]
  exact hdo.hdr

/-- **`Subtype-Cons-Adt` at a variance, without the single-constructor
    hypothesis.**  For a multi-constructor enum `adt ≤ cons` does not hold at
    all — `Subtype-Adt-Struct` is a *struct* rule — so only the covariant
    reading of a `cons`/`adt` field pair exists.  That is a calculus fact, not a
    limitation of `SubtypeVT.consAdtV`, which needs the struct hypothesis
    precisely because its contravariant and invariant branches emit
    `Subtype-Adt-Struct`.

    One node, so one stamp. -/
def SubtypeVT.consAdtCov {D : DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx}
    {p : Variance} {T : String} {n : Nat} {αs αs' : List (Option Lifetime)}
    {τs τs' υs τf : List Value} (s : Nat)
    (hadt : SubtypeVT D Δ Γ p (.adt T αs τs) (.adt T αs' τs'))
    (hn : n < (D.lookup T).constructors.length)
    (hfld : (D.lookup T).fieldTypes n αs' τs' = τf)
    (hlen : υs.length = τf.length)
    (h : ∀ k (hk : k < υs.length), SubtypeVT D Δ Γ p υs[k] τf[k]) :
    Option (SubtypeVT D Δ Γ p (.cons T n αs τs υs) (.adt T αs' τs')) := by
  cases p
  · exact some (.covariant
      (.consAdt s rfl rfl hadt.out_cov hn hfld hlen fun k hk => (h k hk).out_cov))
  · exact none
  · exact none

/-- **The mirror of `consAdtCov`**: an `adt`/`cons` field pair at a
    multi-constructor enum reads only *contravariantly*, where the rule emitted
    is again `Subtype-Cons-Adt`, read backwards. -/
def SubtypeVT.adtStructContra {D : DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx}
    {p : Variance} {T : String} {n : Nat} {αs αs' : List (Option Lifetime)}
    {τs τs' υs τf : List Value} (s : Nat)
    (hadt : SubtypeVT D Δ Γ p (.adt T αs τs) (.adt T αs' τs'))
    (hn : n < (D.lookup T).constructors.length)
    (hfld : (D.lookup T).fieldTypes n αs τs = τf)
    (hlen : τf.length = υs.length)
    (h : ∀ k (hk : k < τf.length), SubtypeVT D Δ Γ p τf[k] υs[k]) :
    Option (SubtypeVT D Δ Γ p (.adt T αs τs) (.cons T n αs' τs' υs)) := by
  cases p
  · exact none
  · exact some (.contravariant
      (.consAdt s rfl rfl hadt.out_contra hn hfld hlen.symm
        fun k hk => (h k (by omega)).out_contra))
  · exact none

/-- The `Prop` disjunction `Value.HasAdtFields` is exhaustive in exactly two
    shapes, so ruling out the constructor one *determines* the folded one.  This
    is what makes `SubtypeVT.mkAdtFields`'s dispatch total on shapes with only
    one decidable test per endpoint. -/
theorem Value.HasAdtFields.adt_of_not_cons {D : DeclCtx} {v : Value}
    {T : String} {αs : List (Option Lifetime)} {τs : List Value} {n : Nat}
    {fs : List Value} (h : v.HasAdtFields D T αs τs n fs)
    (hn : ¬ (v = Value.cons T n αs τs fs)) :
    v = Value.adt T αs τs ∧ (D.lookup T).fieldTypes n αs τs = fs := by
  rcases h with ⟨hv, hfs⟩ | ⟨υs, hv, hfs⟩
  · exact ⟨hv, hfs.symm⟩
  · exact absurd (by rw [hfs]; exact hv) hn

/-- **The field case's reconstruction term** — measure-free, and the whole of
    §20.1's map.  `Value.HasAdtFields` accepts a value in two ways (folded, or a
    constructor application), so there are four combinations, dispatched by
    `Classical.propDecidable` because `HasAdtFields` is a `Prop` disjunction and
    the answer is data:

    * **(cons, cons)** → `Subtype-Cons`, at a variance as `SubtypeVT.consV`;
    * **(cons, adt)** → `Subtype-Cons-Adt`, as `SubtypeVT.consAdtV` for a struct
      and `SubtypeVT.consAdtCov` otherwise (⚠ at `contravariant` the pair
      reverses and the rule emitted is `Subtype-Adt-Struct`; `invariant` needs
      both — that is what `consAdtV` does, and why it needs *two* stamps);
    * **(adt, cons)** → `Subtype-Adt-Struct`, as `SubtypeVT.adtStructV` /
      `SubtypeVT.adtStructContra`;
    * **(adt, adt)** → not a field case at all: both endpoints are folded, so the
      header derivation *is* the answer.

    The constructor-index bound `n < (D.lookup T).constructors.length` that
    `Subtype-Cons-Adt` demands is read off `Value.WellFormed.cons_iff` at the
    endpoint that is a constructor value, exactly as §20.1 predicted. -/
noncomputable def SubtypeVT.mkAdtFields {D : DeclCtx} {Δ : TyVarCtx}
    {Γ : LftCtx} {p : Variance} {a b : Value} {T : String} {ctor : Nat}
    {αs αs' : List (Option Lifetime)} {τs τs' left right : List Value}
    (hwa : a.WellFormed D Δ) (hwb : b.WellFormed D Δ)
    (ha : a.HasAdtFields D T αs τs ctor left)
    (hb : b.HasAdtFields D T αs' τs' ctor right)
    (hlen : left.length = right.length)
    (hadt : SubtypeVT D Δ Γ p (.adt T αs τs) (.adt T αs' τs'))
    (hfs : ∀ k (hk : k < left.length) (hk' : k < right.length),
      SubtypeVT D Δ Γ p left[k] right[k]) :
    Option (SubtypeVT D Δ Γ p a b) :=
  @dite _ (a = Value.cons T ctor αs τs left) (Classical.propDecidable _)
    (fun hac =>
      @dite _ (b = Value.cons T ctor αs' τs' right) (Classical.propDecidable _)
        (fun hbc =>
          some (SubtypeVT.castEnds hac.symm hbc.symm
            (SubtypeVT.consV hadt hlen fun k hk => hfs k hk (hlen ▸ hk))).1)
        (fun hnb =>
          @dite _ ((D.lookup T).constructors.length = 1)
            (Classical.propDecidable _)
            (fun hstruct =>
              some (SubtypeVT.castEnds hac.symm (hb.adt_of_not_cons hnb).1.symm
                (SubtypeVT.consAdtV hadt.npromo (hadt.npromo + 1) hadt hstruct
                  (Value.WellFormed.cons_iff.mp (hac ▸ hwa)).2.1.1
                  (hb.adt_of_not_cons hnb).2 hlen
                  (fun k hk => hfs k hk (hlen ▸ hk)))).1)
            (fun _ =>
              (SubtypeVT.consAdtCov hadt.npromo hadt
                (Value.WellFormed.cons_iff.mp (hac ▸ hwa)).2.1.1
                (hb.adt_of_not_cons hnb).2 hlen
                (fun k hk => hfs k hk (hlen ▸ hk))).map
                (fun t => (SubtypeVT.castEnds hac.symm
                  (hb.adt_of_not_cons hnb).1.symm t).1))))
    (fun hna =>
      @dite _ (b = Value.cons T ctor αs' τs' right) (Classical.propDecidable _)
        (fun hbc =>
          @dite _ ((D.lookup T).constructors.length = 1)
            (Classical.propDecidable _)
            (fun hstruct =>
              some (SubtypeVT.castEnds (ha.adt_of_not_cons hna).1.symm hbc.symm
                (SubtypeVT.adtStructV hadt.npromo (hadt.npromo + 1) hadt hstruct
                  (Value.WellFormed.cons_iff.mp (hbc ▸ hwb)).2.1.1
                  (ha.adt_of_not_cons hna).2 hlen
                  (fun k hk => hfs k hk (hlen ▸ hk)))).1)
            (fun _ =>
              (SubtypeVT.adtStructContra hadt.npromo hadt
                (Value.WellFormed.cons_iff.mp (hbc ▸ hwb)).2.1.1
                (ha.adt_of_not_cons hna).2 hlen
                (fun k hk => hfs k hk (hlen ▸ hk))).map
                (fun t => (SubtypeVT.castEnds (ha.adt_of_not_cons hna).1.symm
                  hbc.symm t).1)))
        (fun hnb =>
          some (SubtypeVT.castEnds (ha.adt_of_not_cons hna).1.symm
            (hb.adt_of_not_cons hnb).1.symm hadt).1))

/-! ### The second route into the field case: the **tail** pays on an all-`base`
    chain

§78 (A) recorded that `AdtFieldsChain` carries no `decl`/`mass` bound and that
none can be recovered by unfolding, so the field descent has no `Descends` and
`comp₁`-strict is the only route.  That is exactly right **for arbitrary
chains**, and the reason it is right is named in §78 (B): the obstruction is the
*block*.  `Gen.adtAdtFields` (promotion) raises both tail components and
`Gen.declSubAdtFields?` can raise `comp₂`, so no *uniform* bound exists.

But the obstruction is confined to blocks.  On an element that is a real
derivation the two tail components are **completely determined**:
`Gen.declSize (.base h) = 0` and `Gen.mass (.base h) = h.size`, and
`AdtFieldsV.hsize` — carried since the view was written — says every field
premise is *strictly smaller* than the derivation it came from.  So on a chain
**all** of whose elements are `base` the field descent satisfies

> `comp₂` stays `0` and `comp₃` strictly drops,

which is `Descends (0, ·, ·) (0, ·, ·)` — precisely the shape
`MLt.of_card_le_of_descends_normalised` consumes, and precisely the tail-drop
§20.3's first row already attributed to `Gen.baseAdtFields?`.  It needs **no**
consumed node, hence no split, hence no stamp: it is an *independent* route into
the field case, disjoint in mechanism from §52's.

The two predicates below are stated exactly as `GenChain.HasPromotion` /
`GenChain.ConsumesUnfold` are, and the two theorems are the element-level and
chain-level halves of that bound. -/

/-- **An element that is a real derivation** — the complement of a *block*.
    `.subst`/`.declSub` are the blocks; `.flip`/`.both` are excluded here
    deliberately, because the construction never builds one (`Gen.fieldBlock`,
    `Gen.fieldBlockContra` and `Gen.fieldBlockInv` — the only sites that create
    a block, a `flip` or a `both` — have no call site), so nothing is lost and
    the two extra cases would each need their own tail bound. -/
def Gen.IsBase {D : DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx} {p : Variance}
    {a b : Value} : Gen D Δ Γ p a b → Prop
  | .base _ => True
  | _ => False

/-- **Every element of the chain is a real derivation.**  Mirrors
    `GenChain.ConsumesUnfold`'s shape. -/
def GenChain.AllBase {D : DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx} {p : Variance} :
    {a b : Value} → GenChain D Δ Γ p a b → Prop
  | _, _, .single g => g.IsBase
  | _, _, .cons g c => g.IsBase ∧ GenChain.AllBase c

/-- **The compose entry is all-`base`** — two `base` elements
    (`Subtype.trans_of_compose`), the same chain `GenChain.Reachable.entry`
    concludes on. -/
theorem GenChain.entry_allBase {D : DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx}
    {a b c : Value} (h₀ : SubtypeVT D Δ Γ .covariant a b)
    (h₁ : SubtypeVT D Δ Γ .covariant b c) :
    (GenChain.cons (Gen.base h₀) (.single (Gen.base h₁))).AllBase :=
  ⟨trivial, trivial⟩

/-- **An all-`base` chain is already `Normal`.**  `Gen.handOut?` fires only on a
    `subst` block over a type variable, a literal or `⊥`, so it has nothing to
    hand out here.  Normalisation on such a chain is therefore *pure*
    reflexivity-dropping, which only ever removes elements. -/
theorem GenChain.Normal.of_allBase {D : DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx}
    {p : Variance} : {a b : Value} → (c : GenChain D Δ Γ p a b) →
    c.AllBase → c.Normal
  | _, _, .single g, hab => by
      cases g with
      | base h => rfl
      | subst _ _ _ _ _ _ _ _ _ _ _ _ _ =>
          exact absurd hab (by simp [GenChain.AllBase, Gen.IsBase])
      | declSub _ _ _ _ _ _ _ _ _ _ _ _ _ =>
          exact absurd hab (by simp [GenChain.AllBase, Gen.IsBase])
      | flip _ => exact absurd hab (by simp [GenChain.AllBase, Gen.IsBase])
      | both _ _ => exact absurd hab (by simp [GenChain.AllBase, Gen.IsBase])
  | _, _, .cons g c, hab => by
      refine ⟨?_, GenChain.Normal.of_allBase c hab.2⟩
      cases g with
      | base h => rfl
      | subst _ _ _ _ _ _ _ _ _ _ _ _ _ =>
          exact absurd hab.1 (by simp [Gen.IsBase])
      | declSub _ _ _ _ _ _ _ _ _ _ _ _ _ =>
          exact absurd hab.1 (by simp [Gen.IsBase])
      | flip _ => exact absurd hab.1 (by simp [Gen.IsBase])
      | both _ _ => exact absurd hab.1 (by simp [Gen.IsBase])

/-- Casting a chain's endpoints keeps every element as it was. -/
theorem GenChain.castEnds_allBase {D : DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx}
    {p : Variance} {x x' y y' : Value} (hx : x = x') (hy : y = y')
    (c : GenChain D Δ Γ p x y) (h : c.AllBase) :
    (GenChain.castEnds hx hy c).1.AllBase := by
  subst hx; subst hy; exact h

/-- **The field descent of a `base` element yields `base` elements.** -/
theorem Gen.asAdtField?_isBase_of_isBase {D : DeclCtx} {Δ : TyVarCtx}
    {Γ : LftCtx} {p : Variance} {a b : Value} (hD : D.WellFormed) (ctor : Nat)
    (g : Gen D Δ Γ p a b) (hb : g.IsBase) :
    ∀ w ∈ g.asAdtField? hD ctor,
      ∀ k (hk : k < w.left.length) (hk' : k < w.right.length),
        (w.fs k hk hk').IsBase := by
  cases g with
  | base h =>
      intro w hw
      have hbase : Gen.asAdtField? hD ctor (Gen.base h) =
          Gen.baseAdtFields? ctor h := rfl
      rw [hbase] at hw
      simp only [Gen.baseAdtFields?] at hw
      split at hw
      · simp at hw
      · rename_i v hh
        split at hw
        · rename_i hcc
          subst hcc
          rw [Option.mem_def] at hw
          injection hw with hw'
          subst hw'
          intro k hk hk'
          show (Gen.base (v.fs k hk hk')).IsBase
          trivial
        · simp at hw
  | subst _ _ _ _ _ _ _ _ _ _ _ _ _ => exact absurd hb (by simp [Gen.IsBase])
  | declSub _ _ _ _ _ _ _ _ _ _ _ _ _ => exact absurd hb (by simp [Gen.IsBase])
  | flip _ => exact absurd hb (by simp [Gen.IsBase])
  | both _ _ => exact absurd hb (by simp [Gen.IsBase])

/-- **All-`base` is CLOSED under the field descent.**  So the second route is not
    a one-shot: once a chain is all-`base`, every field child is too, and the
    field recursion can take it again — the tail pays at every level.  With
    `GenChain.entry_allBase` this is what makes the route usable from the compose
    entry downwards. -/
theorem GenChain.asAdtField?_allBase_of_allBase {D : DeclCtx} {Δ : TyVarCtx}
    {Γ : LftCtx} {p : Variance} (hD : D.WellFormed) (ctor : Nat) :
    {a b : Value} → (c : GenChain D Δ Γ p a b) → c.AllBase →
    ∀ w ∈ c.asAdtField? hD ctor,
      ∀ k (hk : k < w.left.length) (hk' : k < w.right.length),
        (w.fs k hk hk').AllBase
  | _, _, .single g, hab, w, hw => by
      simp only [GenChain.asAdtField?] at hw
      cases hg : g.asAdtField? hD ctor with
      | none => rw [hg] at hw; simp at hw
      | some v =>
          rw [hg] at hw
          rw [Option.mem_def] at hw
          injection hw with hw'
          subst hw'
          intro k hk hk'
          show (GenChain.single (v.fs k hk hk')).AllBase
          exact Gen.asAdtField?_isBase_of_isBase hD ctor g hab v
            (Option.mem_def.mpr hg) k hk hk'
  | _, _, .cons g c, hab, w, hw => by
      simp only [GenChain.asAdtField?] at hw
      cases hg : g.asAdtField? hD ctor with
      | none => rw [hg] at hw; simp at hw
      | some wg =>
          cases hc : GenChain.asAdtField? hD ctor c with
          | none => rw [hg, hc] at hw; simp at hw
          | some v =>
              rw [hg, hc] at hw
              rw [Option.mem_def] at hw
              injection hw with hw'
              subst hw'
              intro k hk hk'
              have hk₁ : k < wg.left.length := hk
              have hk₂ : k < v.right.length := hk'
              have hwl : wg.left.length = wg.right.length := wg.hlen
              have hvl : v.left.length = v.right.length := v.hlen
              have hml : wg.right.length = v.left.length := by
                rw [(wg.hb.eq v.ha rfl).2.2.2]
              refine ⟨?_, ?_⟩
              · exact Gen.asAdtField?_isBase_of_isBase hD ctor g hab.1 wg
                  (Option.mem_def.mpr hg) k hk₁ (by omega)
              · exact GenChain.castEnds_allBase _ _ _
                  (GenChain.asAdtField?_allBase_of_allBase hD ctor c hab.2 v
                    (Option.mem_def.mpr hc) k (by omega) hk₂)

/-- **The tail bound at a single `base` element.**  `comp₂` is `0` on both sides
    and `comp₃` strictly drops, straight out of `AdtFieldsV.hsize`.

    ⚠ As in `Gen.consumesUnfold_base`, the element-level `Gen.asAdtField?` has no
    equation lemmas but *does* reduce definitionally at the `.base` head, and
    `Gen.baseAdtFields?`'s `match`/`dite` are opened with `split at`. -/
theorem Gen.asAdtField?_descends_of_isBase {D : DeclCtx} {Δ : TyVarCtx}
    {Γ : LftCtx} {p : Variance} {a b : Value} (hD : D.WellFormed) (ctor : Nat)
    (g : Gen D Δ Γ p a b) (hb : g.IsBase) :
    ∀ w ∈ g.asAdtField? hD ctor,
      ∀ k (hk : k < w.left.length) (hk' : k < w.right.length),
        (w.fs k hk hk').declSize = 0 ∧ (w.fs k hk hk').mass < g.mass := by
  cases g with
  | base h =>
      intro w hw
      have hbase : Gen.asAdtField? hD ctor (Gen.base h) =
          Gen.baseAdtFields? ctor h := rfl
      rw [hbase] at hw
      simp only [Gen.baseAdtFields?] at hw
      split at hw
      · simp at hw
      · rename_i v hh
        split at hw
        · rename_i hcc
          subst hcc
          rw [Option.mem_def] at hw
          injection hw with hw'
          subst hw'
          intro k hk hk'
          refine ⟨?_, ?_⟩
          · show (Gen.base (v.fs k hk hk')).declSize = 0
            rfl
          · show (Gen.base (v.fs k hk hk')).mass < (Gen.base h).mass
            simp only [Gen.mass]
            exact v.hsize k hk hk'
        · simp at hw
  | subst _ _ _ _ _ _ _ _ _ _ _ _ _ => exact absurd hb (by simp [Gen.IsBase])
  | declSub _ _ _ _ _ _ _ _ _ _ _ _ _ => exact absurd hb (by simp [Gen.IsBase])
  | flip _ => exact absurd hb (by simp [Gen.IsBase])
  | both _ _ => exact absurd hb (by simp [Gen.IsBase])

/-- **The tail bound at the chain level.**  `comp₂` is `0` on the field child and
    `comp₃` strictly drops, for every field, on an all-`base` chain.

    A clean structural induction: unlike the element-level view, the chain-level
    `GenChain.asAdtField?` reduces under `simp`, and `GenChain.castEnds` already
    reports that it preserves `decl` and `mass`. -/
theorem GenChain.asAdtField?_descends_of_allBase {D : DeclCtx} {Δ : TyVarCtx}
    {Γ : LftCtx} {p : Variance} (hD : D.WellFormed) (ctor : Nat) :
    {a b : Value} → (c : GenChain D Δ Γ p a b) → c.AllBase →
    ∀ w ∈ c.asAdtField? hD ctor,
      ∀ k (hk : k < w.left.length) (hk' : k < w.right.length),
        (w.fs k hk hk').decl = 0 ∧ (w.fs k hk hk').mass < c.mass
  | _, _, .single g, hab, w, hw => by
      simp only [GenChain.asAdtField?] at hw
      cases hg : g.asAdtField? hD ctor with
      | none => rw [hg] at hw; simp at hw
      | some v =>
          rw [hg] at hw
          rw [Option.mem_def] at hw
          injection hw with hw'
          subst hw'
          intro k hk hk'
          obtain ⟨hd, hm⟩ :=
            Gen.asAdtField?_descends_of_isBase hD ctor g hab v
              (Option.mem_def.mpr hg) k hk hk'
          refine ⟨?_, ?_⟩
          · show (GenChain.single (v.fs k hk hk')).decl = 0
            simpa only [GenChain.decl] using hd
          · show (GenChain.single (v.fs k hk hk')).mass < (GenChain.single g).mass
            simpa only [GenChain.mass] using hm
  | _, _, .cons g c, hab, w, hw => by
      simp only [GenChain.asAdtField?] at hw
      cases hg : g.asAdtField? hD ctor with
      | none => rw [hg] at hw; simp at hw
      | some wg =>
          cases hc : GenChain.asAdtField? hD ctor c with
          | none => rw [hg, hc] at hw; simp at hw
          | some v =>
              rw [hg, hc] at hw
              rw [Option.mem_def] at hw
              injection hw with hw'
              subst hw'
              intro k hk hk'
              have hk₁ : k < wg.left.length := hk
              have hk₂ : k < v.right.length := hk'
              have hwl : wg.left.length = wg.right.length := wg.hlen
              have hvl : v.left.length = v.right.length := v.hlen
              have hml : wg.right.length = v.left.length := by
                rw [(wg.hb.eq v.ha rfl).2.2.2]
              obtain ⟨hd, hm⟩ :=
                Gen.asAdtField?_descends_of_isBase hD ctor g hab.1 wg
                  (Option.mem_def.mpr hg) k hk₁ (by omega)
              obtain ⟨hd', hm'⟩ :=
                GenChain.asAdtField?_descends_of_allBase hD ctor c hab.2 v
                  (Option.mem_def.mpr hc) k (by omega) hk₂
              have hcd := (GenChain.castEnds (x' := wg.right[k]'(by omega))
                (by simp only [(wg.hb.eq v.ha rfl).2.2.2]) rfl
                (v.fs k (by omega) hk')).2.2.1
              have hcm := (GenChain.castEnds (x' := wg.right[k]'(by omega))
                (by simp only [(wg.hb.eq v.ha rfl).2.2.2]) rfl
                (v.fs k (by omega) hk')).2.2.2.1
              refine ⟨?_, ?_⟩
              · show (GenChain.cons (wg.fs k hk _)
                  (GenChain.castEnds _ _ (v.fs k _ hk')).1).decl = 0
                simp only [GenChain.decl]
                omega
              · show (GenChain.cons (wg.fs k hk _)
                  (GenChain.castEnds _ _ (v.fs k _ hk')).1).mass <
                    (GenChain.cons g c).mass
                simp only [GenChain.mass]
                omega

/-- **The field recursion's decrease, from *either* route.**  Left disjunct: the
    descent consumes an occurrence, so `comp₁` is strictly below the normalised
    chain's and hence below the state's (§52).  Right disjunct: the chain is
    all-`base`, so `comp₁` merely does not rise while the **tail** pays —
    `comp₂` stays `0` and `comp₃` strictly drops — which is exactly the
    `Descends` shape `MLt.of_card_le_of_descends_normalised` glues to the
    normalisation's `MLe`.

    The two disjuncts are independent: neither implies the other, and the
    all-`base` route needs no split, no consumed node and no birth stamp. -/
theorem composeField_mlt {D : DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx}
    {p : Variance} {a b : Value} {ctor : Nat} (hD : D.WellFormed)
    {c : GenChain D Δ Γ p a b} (hf : c.Fresh) (w : Normalised c)
    (v : AdtFieldsChain D Δ Γ p a b ctor (w.1).npromoAt (w.1).roots (w.1).nodes)
    (hv : v ∈ GenChain.asAdtField? hD ctor w.1)
    (hg : (∃ l₁ x l₂, (w.1).nodes = l₁ ++ x :: l₂ ∧
            ∀ k (hk : k < v.left.length) (hk' : k < v.right.length),
              (v.fs k hk hk').nodes.Subperm (l₁ ++ l₂)) ∨ (w.1).AllBase)
    (k : Nat) (hk : k < v.left.length) (hk' : k < v.right.length) :
    MLt ((v.fs k hk hk').comp₁, (v.fs k hk hk').decl, (v.fs k hk hk').mass)
      (c.comp₁, c.decl, c.mass) := by
  rcases hg with hsp | hab
  · obtain ⟨l₁, x, l₂, hsplit, hsub⟩ := hsp
    exact MLt.of_lt₁ (Nat.lt_of_lt_of_le
      (GenChain.field_descent (Normalised.fresh w hf) hsplit (hsub k hk hk')).2
      (GenChain.comp₁_le_of_nodes_subset w.2.2.2.2.2))
  · obtain ⟨hd, hm⟩ :=
      GenChain.asAdtField?_descends_of_allBase hD ctor w.1 hab v hv k hk hk'
    have hdes : Descends
        ((w.1).npromoAt, (v.fs k hk hk').decl, (v.fs k hk hk').mass)
        ((w.1).npromoAt, (w.1).decl, (w.1).mass) := by
      refine ⟨Nat.le_refl _, ?_, ?_, Or.inr hm⟩
      · simp only [hd]; exact Nat.zero_le _
      · exact Nat.le_of_lt hm
    have hmle : MLe ((w.1).npromoAt, (w.1).decl, (w.1).mass)
        (c.npromoAt, c.decl, c.mass) := w.2.1
    have hcard : (v.fs k hk hk').comp₁ ≤ (w.1).comp₁ :=
      DerivSkel.card_le_card_of_subset (v.hnodes k hk hk').subset
    exact MLt.of_card_le_of_descends_normalised
      (Nat.le_trans hcard (GenChain.comp₁_le_of_nodes_subset w.2.2.2.2.2))
      hdes hmle

/-- **The ADT field case.**  The chain unfolds an ADT and recurses on its
    fields; the charge is paid either by the unfolding node the descent
    consumes, or — when the chain is all-`base` — by the tail.

    `none` when the chain is not field-descendable at the dispatched constructor
    index, when its header does not compose, or when **neither** route applies:
    the descent consumes no occurrence *and* some element is a block
    (`Gen.consAdtFields` / `Gen.adtAdtFields` / `Gen.declSubAdtFields?`).  In
    that last case `comp₁` provably does not move and the tail is unbounded, so
    the shape stays in `composeFuel`'s fallback; §51.3 is why this cannot be
    decided inside `AdtFieldsChain`. -/
noncomputable def composeField {D : DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx}
    {p : Variance} {a b : Value} (hD : D.WellFormed) (hwa : a.WellFormed D Δ)
    (hwb : b.WellFormed D Δ) (c : GenChain D Δ Γ p a b) (hr : c.Reachable)
    (hf : c.Fresh) (w : Normalised c)
    (rec : ComposeRec D Δ (c.comp₁, c.decl, c.mass)) :
    Option (SubtypeVT D Δ Γ p a b) :=
  match composeHeader hwa hwb c hr hf w rec with
  | none => none
  | some hdo =>
  match hfld : GenChain.asAdtField? hD (Value.fieldCtor a b) w.1 with
  | none => none
  | some v =>
      @dite _ ((∃ l₁ x l₂, (w.1).nodes = l₁ ++ x :: l₂ ∧
          ∀ k (hk : k < v.left.length) (hk' : k < v.right.length),
            (v.fs k hk hk').nodes.Subperm (l₁ ++ l₂)) ∨ (w.1).AllBase)
        (Classical.propDecidable _)
        (fun hsp =>
          SubtypeVT.mkAdtFields hwa hwb v.ha v.hb v.hlen
            (hdo.atFields v.ha v.hb)
            (fun k hk hk' =>
              rec (v.fs k hk hk')
                (GenChain.Reachable.adtField w.1 (.normalise c hr w) hD
                  (Value.fieldCtor a b) v (Option.mem_def.mpr hfld) k hk hk')
                (GenChain.Fresh.of_sublist (v.hnodes k hk hk')
                  (Normalised.fresh w hf))
                (Value.HasAdtFields.wellFormed hD v.ha hwa k hk)
                (Value.HasAdtFields.wellFormed hD v.hb hwb k hk')
                (composeField_mlt hD hf w v (Option.mem_def.mpr hfld) hsp
                  k hk hk')))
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
    (hf : c.Fresh) (w : Normalised c)
    (rec : ComposeRec D Δ (c.comp₁, c.decl, c.mass)) :
    Option (SubtypeVT D Δ Γ p a b) :=
  match hml : GenChain.asMutLoan? w.1 with
  | none => none
  | some v =>
      some (SubtypeVT.castEnds (v.2.2.2.2.1.down).symm (v.2.2.2.2.2.1.down).symm
        (SubtypeVT.mutLoanV v.2.2.2.2.2.2.1.down
          (rec v.2.2.2.2.2.2.2.1
            (GenChain.Reachable.mutLoan w.1 (.normalise c hr w) v
              (Option.mem_def.mpr hml))
            (GenChain.Fresh.of_sublist v.2.2.2.2.2.2.2.2.2
              (Normalised.fresh w hf))
            (Value.WellFormed.mutLoan_iff.mp (v.2.2.2.2.1.down ▸ hwa))
            (Value.WellFormed.mutLoan_iff.mp (v.2.2.2.2.2.1.down ▸ hwb))
            (MLt.of_card_le_of_descends_normalised
              (Nat.le_trans (m := (w.1).comp₁)
                (DerivSkel.card_le_card_of_subset v.2.2.2.2.2.2.2.2.2.subset)
                (GenChain.comp₁_le_of_nodes_subset w.2.2.2.2.2))
              v.2.2.2.2.2.2.2.2.1 w.2.1)))).1

/-- **The shared-loan case.**  The exact mirror of `composeMutLoan`, over
    `Subtype-SharedLoan`. -/
noncomputable def composeShrLoan {D : DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx}
    {p : Variance} {a b : Value} (hwa : a.WellFormed D Δ)
    (hwb : b.WellFormed D Δ) (c : GenChain D Δ Γ p a b) (hr : c.Reachable)
    (hf : c.Fresh) (w : Normalised c)
    (rec : ComposeRec D Δ (c.comp₁, c.decl, c.mass)) :
    Option (SubtypeVT D Δ Γ p a b) :=
  match hsl : GenChain.asShrLoan? w.1 with
  | none => none
  | some v =>
      some (SubtypeVT.castEnds (v.2.2.2.2.1.down).symm (v.2.2.2.2.2.1.down).symm
        (SubtypeVT.shrLoanV v.2.2.2.2.2.2.1.down
          (rec v.2.2.2.2.2.2.2.1
            (GenChain.Reachable.shrLoan w.1 (.normalise c hr w) v
              (Option.mem_def.mpr hsl))
            (GenChain.Fresh.of_sublist v.2.2.2.2.2.2.2.2.2
              (Normalised.fresh w hf))
            (Value.WellFormed.shrLoan_iff.mp (v.2.2.2.2.1.down ▸ hwa))
            (Value.WellFormed.shrLoan_iff.mp (v.2.2.2.2.2.1.down ▸ hwb))
            (MLt.of_card_le_of_descends_normalised
              (Nat.le_trans (m := (w.1).comp₁)
                (DerivSkel.card_le_card_of_subset v.2.2.2.2.2.2.2.2.2.subset)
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
    (hf : c.Fresh) (w : Normalised c)
    (rec : ComposeRec D Δ (c.comp₁, c.decl, c.mass)) :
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
          (rec pc hrpc (GenChain.Fresh.of_subperm pcn (Normalised.fresh w hf))
            hwa'.2.1 hwb'.2.1
            (MLt.of_card_le_of_descends_normalised
              (Nat.le_trans (m := (w.1).comp₁)
                (DerivSkel.card_le_card_of_subset pcn.subset)
                (GenChain.comp₁_le_of_nodes_subset w.2.2.2.2.2))
              pcd w.2.1))
          (rec cc hrcc (GenChain.Fresh.of_sublist ccn (Normalised.fresh w hf))
            hwa'.2.2 hwb'.2.2
            (MLt.of_card_le_of_descends_normalised
              (Nat.le_trans (m := (w.1).comp₁)
                (DerivSkel.card_le_card_of_subset ccn.subset)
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
    (hf : c.Fresh) (w : Normalised c)
    (rec : ComposeRec D Δ (c.comp₁, c.decl, c.mass)) :
    Option (SubtypeVT D Δ Γ p a b) :=
  match hmls : GenChain.asMutLoanSame? w.1 with
  | none => none
  | some v => by
      have hrc' : (v.2.2.2.2.1).Reachable :=
        GenChain.Reachable.mutLoanSame w.1 (.normalise c hr w) v
          (Option.mem_def.mpr hmls)
      obtain ⟨α, τ', build, hb, c', hdesc, hnodes⟩ := v
      exact some (build
        (rec c' hrc' (GenChain.Fresh.of_sublist hnodes (Normalised.fresh w hf)) hwa
          (Value.WellFormed.mutLoan_iff.mp (hb.down ▸ hwb))
          (MLt.of_card_le_of_descends_normalised
            (Nat.le_trans (m := (w.1).comp₁)
              (DerivSkel.card_le_card_of_subset hnodes.subset)
              (GenChain.comp₁_le_of_nodes_subset w.2.2.2.2.2))
            hdesc w.2.1)))

/-- **The shared-loan-introduction case (`Subtype-SharedLoan-Right`).**  The exact
    mirror of `composeMutLoanSame` over `Subtype-SharedLoan-Right`. -/
noncomputable def composeShrLoanRight {D : DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx}
    {p : Variance} {a b : Value} (hwa : a.WellFormed D Δ)
    (hwb : b.WellFormed D Δ) (c : GenChain D Δ Γ p a b) (hr : c.Reachable)
    (hf : c.Fresh) (w : Normalised c)
    (rec : ComposeRec D Δ (c.comp₁, c.decl, c.mass)) :
    Option (SubtypeVT D Δ Γ p a b) :=
  match hslr : GenChain.asShrLoanRight? w.1 with
  | none => none
  | some v => by
      have hrc' : (v.2.2.2.2.1).Reachable :=
        GenChain.Reachable.shrLoanRight w.1 (.normalise c hr w) v
          (Option.mem_def.mpr hslr)
      obtain ⟨α, τ', build, hb, c', hdesc, hnodes⟩ := v
      exact some (build
        (rec c' hrc' (GenChain.Fresh.of_sublist hnodes (Normalised.fresh w hf)) hwa
          (Value.WellFormed.shrLoan_iff.mp (hb.down ▸ hwb))
          (MLt.of_card_le_of_descends_normalised
            (Nat.le_trans (m := (w.1).comp₁)
              (DerivSkel.card_le_card_of_subset hnodes.subset)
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
    (hf : c.Fresh) (w : Normalised c)
    (rec : ComposeRec D Δ (c.comp₁, c.decl, c.mass)) :
    Option (SubtypeVT D Δ Γ p a b) :=
  match hmldl : GenChain.asMutLoanDeadLeft? w.1 with
  | none => none
  | some v => by
      have hrc' : (v.2.2.2.2.1).Reachable :=
        GenChain.Reachable.mutLoanDeadLeft w.1 (.normalise c hr w) v
          (Option.mem_def.mpr hmldl)
      obtain ⟨α, τ, build, ha, c', hdesc, hnodes⟩ := v
      exact some (build
        (rec c' hrc' (GenChain.Fresh.of_sublist hnodes (Normalised.fresh w hf))
          (Value.WellFormed.mutLoan_iff.mp (ha.down ▸ hwa))
          hwb
          (MLt.of_card_le_of_descends_normalised
            (Nat.le_trans (m := (w.1).comp₁)
              (DerivSkel.card_le_card_of_subset hnodes.subset)
              (GenChain.comp₁_le_of_nodes_subset w.2.2.2.2.2))
            hdesc w.2.1)))

/-- **The shared dead-loan-elimination case (`Subtype-SharedLoan-Dead-Left`).**
    The exact mirror of `composeMutLoanDeadLeft`; shared loans have no
    forget-back-gated reading, so all three variances land. -/
noncomputable def composeShrLoanDeadLeft {D : DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx}
    {p : Variance} {a b : Value} (hwa : a.WellFormed D Δ)
    (hwb : b.WellFormed D Δ) (c : GenChain D Δ Γ p a b) (hr : c.Reachable)
    (hf : c.Fresh) (w : Normalised c)
    (rec : ComposeRec D Δ (c.comp₁, c.decl, c.mass)) :
    Option (SubtypeVT D Δ Γ p a b) :=
  match hsldl : GenChain.asShrLoanDeadLeft? w.1 with
  | none => none
  | some v => by
      have hrc' : (v.2.2.2.2.1).Reachable :=
        GenChain.Reachable.shrLoanDeadLeft w.1 (.normalise c hr w) v
          (Option.mem_def.mpr hsldl)
      obtain ⟨α, τ, build, ha, c', hdesc, hnodes⟩ := v
      exact some (build
        (rec c' hrc' (GenChain.Fresh.of_sublist hnodes (Normalised.fresh w hf))
          (Value.WellFormed.shrLoan_iff.mp (ha.down ▸ hwa))
          hwb
          (MLt.of_card_le_of_descends_normalised
            (Nat.le_trans (m := (w.1).comp₁)
              (DerivSkel.card_le_card_of_subset hnodes.subset)
              (GenChain.comp₁_le_of_nodes_subset w.2.2.2.2.2))
            hdesc w.2.1)))

/-- **The fourth forget-back-gated case (`Subtype-MutableLoan-Right`).**  The
    chain's last element introduces a mutable loan on the right whose comparison
    holds only once `α` is dead, so the rule has **two** premises to rebuild at
    the chain's left end:

    * the subtyping premise, at `Γ.kill α` — `GenChain.asMutLoanRight?` weakens
      the front of the chain there (`Ctx.Le.kill_self`) and hands back the
      content chain `a → τ'`, which one recursive call composes.  Weakening moves
      neither the measure nor the node list, so the `Descends` and the `comp₁`
      bound are the ordinary ones;
    * the forgettability premise, at `Γ` — `GenChain.mutLoanRightForget?`
      transports it back through `forgetBack`.

    Unlike `composeForgetGate` this **does** recurse, so it carries a
    `Reachable` obligation (`GenChain.Reachable.mutLoanRight`, the one descent
    that changes the lifetime context) and a `decreasing_by` goal.  Covariant
    only: at the other variances the same right end reads as a *left* end of the
    reversed derivation. -/
noncomputable def composeMutLoanRight {D : DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx}
    {p : Variance} {a b : Value} (hwa : a.WellFormed D Δ)
    (hwb : b.WellFormed D Δ) (c : GenChain D Δ Γ p a b) (hr : c.Reachable)
    (hf : c.Fresh) (w : Normalised c)
    (rec : ComposeRec D Δ (c.comp₁, c.decl, c.mass)) :
    Option (SubtypeVT D Δ Γ p a b) := by
  cases p with
  | covariant =>
      exact match GenChain.mutLoanRightForget? w.1 with
        | none => none
        | some hfa =>
          match hmlr : GenChain.asMutLoanRight? w.1 with
          | none => none
          | some v => by
              have hrc' : (v.2.2.2.2.1).Reachable :=
                GenChain.Reachable.mutLoanRight w.1 (.normalise c hr w) v
                  (Option.mem_def.mpr hmlr)
              obtain ⟨α, τ', build, hb, c', hdesc, hnodes⟩ := v
              exact some (build
                (rec c' hrc'
                  (GenChain.Fresh.of_sublist hnodes (Normalised.fresh w hf)) hwa
                  (Value.WellFormed.mutLoan_iff.mp (hb.down ▸ hwb))
                  (MLt.of_card_le_of_descends_normalised
                    (Nat.le_trans (m := (w.1).comp₁)
                      (DerivSkel.card_le_card_of_subset hnodes.subset)
                      (GenChain.comp₁_le_of_nodes_subset w.2.2.2.2.2))
                    hdesc w.2.1))
                hfa)
  | contravariant => exact none
  | invariant => exact none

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

/-- **The forget-back-gated cases at `contravariant`.**  A contravariant chain
    `a → b` denotes `b ≤ a`, whose right end is the chain's *left* endpoint, so
    the rule that concludes the composite is the one the chain's **first**
    element applies.  `GenChain.forgetGateFront?` reads it there, transports its
    `ForgettableT` premise from that element's right end to the chain's right end
    through `forgetBack` **on the reversed tail** (`GenChain.reverse`, which turns
    the contravariant tail into the covariant chain the `F` machinery expects),
    and re-applies the rule with `b` as its forgettable value.

    Like `composeForgetGate` this makes no recursive call into `composeFuel`, so
    it adds no `decreasing_by` goal. -/
noncomputable def composeForgetGateContra {D : DeclCtx} {Δ : TyVarCtx}
    {Γ : LftCtx} {p : Variance} {a b : Value} (hD : D.WellFormed)
    (hwb : b.WellFormed D Δ) (c : GenChain D Δ Γ p a b) (w : Normalised c) :
    Option (SubtypeVT D Δ Γ p a b) := by
  cases p with
  | covariant => exact none
  | contravariant =>
      exact match GenChain.forgetGateFront? hD w.1 hwb with
        | none => none
        | some v => some (v.1 v.2 (Compat.refl rfl))
  | invariant => exact none

/-- **The forget-back-gated cases at `invariant`.**  An invariant chain has to
    supply both directions, and both are ordinary *covariant* gate readings once
    the chain is projected: `w.1.covHalf` runs `a → b` and
    `w.1.reverse.covHalf` runs `b → a`, so `GenChain.forgetGateBack?` — the
    covariant handler's own view — answers each in turn and `SubtypeVT.invariant`
    glues them.

    Both halves must fire.  That is a real restriction, not an artefact: an
    invariant chain whose *last* element is `Subtype-Bot` need not have any
    gated rule in the other direction, and then there is nothing to build.

    No recursive call into `composeFuel`, hence no `decreasing_by` goal. -/
noncomputable def composeForgetGateInv {D : DeclCtx} {Δ : TyVarCtx}
    {Γ : LftCtx} {p : Variance} {a b : Value} (hD : D.WellFormed)
    (hwa : a.WellFormed D Δ) (hwb : b.WellFormed D Δ)
    (c : GenChain D Δ Γ p a b) (w : Normalised c) :
    Option (SubtypeVT D Δ Γ p a b) := by
  cases p with
  | covariant => exact none
  | contravariant => exact none
  | invariant =>
      exact match GenChain.forgetGateBack? hD w.1.covHalf hwa,
          GenChain.forgetGateBack? hD w.1.reverse.covHalf hwb with
        | some v, some v' =>
            some (.invariant (v.1 v.2 (Compat.refl rfl)).out_cov
              (v'.1 v'.2 (Compat.refl rfl)).out_cov)
        | _, _ => none

/-- **Composing a chain of symbolic derivations**, in fuel form.

    The state is a plain `GenChain` and `comp₁` is `DerivSkel.card c.nodes` — the
    number of *distinct* ADT-unfolding nodes the chain can still reach (§17/§18 of
    `reports/report-nodes-gate-agent.md`).  An ordinary descent never adds such a
    node, and normalisation only removes them, so `comp₁` does not rise across a
    recursive call; `MLt.of_card_le_of_descends_normalised` composes that card
    bound with the descent's `Descends` and the normalisation's `MLe`.  Only
    block birth, in the ADT *field* case, moves `comp₁`, and it moves it *down*.

    The body is pure dispatch: normalise, then try each case in turn.  Since
    §52 the **ADT field case** is among them (`composeField`), so the remaining
    `sorry` no longer covers any field shape whose descent consumes an
    unfolding node; since §53 it does not cover an **all-`base`** field
    chain either, where the *tail* pays (`composeField_mlt`'s right disjunct);
    and since §54/§55 it covers **none** of the four forget-back-gated rules at
    any of the three variances (`composeMutLoanRight`, `composeForgetGate`,
    `composeForgetGateContra`, `composeForgetGateInv`), as long as `forgetBack`
    can carry the premise across the chain.
    What is left in it is: a chain whose normalised form matches none of the
    fifteen views at all; a field-descendable chain that consumes nothing **and**
    holds a *block* (`Gen.consAdtFields` / `Gen.adtAdtFields` /
    `Gen.declSubAdtFields?`), where `comp₁` provably does not move and the tail
    is unbounded — a shape the construction never builds, since the only sites
    that create a block (`Gen.fieldBlock`, `Gen.fieldBlockContra`,
    `Gen.fieldBlockInv`) have no call site; a **field chain holding a
    `Subtype-Adt` element**, whose field view is `none` because `Subtype-Adt` is
    folded on both sides and has no field premises (§56.3); and a gated rule
    whose `forgetBack` transport cannot cross some element of the chain (a
    mutable borrow, a constructor value, a type variable, a dead-left loan peel,
    or a folded ADT that `forgetAdt` declines — `Forgettable-Struct` or an
    invariant selected type argument; since the `F` measure's own migration to
    `ForgetState.comp₁` it no longer declines an argument chain for raising
    `npromoAt`). -/
noncomputable def composeFuel (n₁ n₂ n₃ : Nat) {D : DeclCtx} {Δ : TyVarCtx}
    {Γ : LftCtx} {p : Variance} {a b : Value} (hD : D.WellFormed)
    (hwa : a.WellFormed D Δ) (hwb : b.WellFormed D Δ)
    (c : GenChain D Δ Γ p a b) (hr : c.Reachable) (hf : c.Fresh)
    (h₁ : c.comp₁ ≤ n₁) (h₂ : c.decl ≤ n₂)
    (h₃ : c.mass ≤ n₃) :
    SubtypeVT D Δ Γ p a b :=
  match GenChain.normaliseFull (c.decl + 1) c (Nat.lt_succ_self _) with
  | .inl g => g.1.denote
  | .inr w =>
      match composeBox hwa hwb c hr hf w
          (fun c' hr' hf' hwa' hwb' hlt =>
            composeFuel c'.comp₁ c'.decl c'.mass
              hD hwa' hwb' c' hr' hf'
              (Nat.le_refl _) (Nat.le_refl _) (Nat.le_refl _)) with
      | some r => r
      | none =>
      match composeTuple hwa hwb c hr hf w
          (fun c' hr' hf' hwa' hwb' hlt =>
            composeFuel c'.comp₁ c'.decl c'.mass
              hD hwa' hwb' c' hr' hf'
              (Nat.le_refl _) (Nat.le_refl _) (Nat.le_refl _)) with
      | some r => r
      | none =>
      match composeAdt hwa hwb c hr hf w
          (fun c' hr' hf' hwa' hwb' hlt =>
            composeFuel c'.comp₁ c'.decl c'.mass
              hD hwa' hwb' c' hr' hf'
              (Nat.le_refl _) (Nat.le_refl _) (Nat.le_refl _)) with
      | some r => r
      | none =>
      match composeField hD hwa hwb c hr hf w
          (fun c' hr' hf' hwa' hwb' hlt =>
            composeFuel c'.comp₁ c'.decl c'.mass
              hD hwa' hwb' c' hr' hf'
              (Nat.le_refl _) (Nat.le_refl _) (Nat.le_refl _)) with
      | some r => r
      | none =>
      match composeMutLoan hwa hwb c hr hf w
          (fun c' hr' hf' hwa' hwb' hlt =>
            composeFuel c'.comp₁ c'.decl c'.mass
              hD hwa' hwb' c' hr' hf'
              (Nat.le_refl _) (Nat.le_refl _) (Nat.le_refl _)) with
      | some r => r
      | none =>
      match composeShrLoan hwa hwb c hr hf w
          (fun c' hr' hf' hwa' hwb' hlt =>
            composeFuel c'.comp₁ c'.decl c'.mass
              hD hwa' hwb' c' hr' hf'
              (Nat.le_refl _) (Nat.le_refl _) (Nat.le_refl _)) with
      | some r => r
      | none =>
      match composeMutBorrow hwa hwb c hr hf w
          (fun c' hr' hf' hwa' hwb' hlt =>
            composeFuel c'.comp₁ c'.decl c'.mass
              hD hwa' hwb' c' hr' hf'
              (Nat.le_refl _) (Nat.le_refl _) (Nat.le_refl _)) with
      | some r => r
      | none =>
      match composeShrBorrow hD hwa c w with
      | some r => r
      | none =>
      match composeMutLoanSame hwa hwb c hr hf w
          (fun c' hr' hf' hwa' hwb' hlt =>
            composeFuel c'.comp₁ c'.decl c'.mass
              hD hwa' hwb' c' hr' hf'
              (Nat.le_refl _) (Nat.le_refl _) (Nat.le_refl _)) with
      | some r => r
      | none =>
      match composeShrLoanRight hwa hwb c hr hf w
          (fun c' hr' hf' hwa' hwb' hlt =>
            composeFuel c'.comp₁ c'.decl c'.mass
              hD hwa' hwb' c' hr' hf'
              (Nat.le_refl _) (Nat.le_refl _) (Nat.le_refl _)) with
      | some r => r
      | none =>
      match composeMutLoanDeadLeft hwa hwb c hr hf w
          (fun c' hr' hf' hwa' hwb' hlt =>
            composeFuel c'.comp₁ c'.decl c'.mass
              hD hwa' hwb' c' hr' hf'
              (Nat.le_refl _) (Nat.le_refl _) (Nat.le_refl _)) with
      | some r => r
      | none =>
      match composeShrLoanDeadLeft hwa hwb c hr hf w
          (fun c' hr' hf' hwa' hwb' hlt =>
            composeFuel c'.comp₁ c'.decl c'.mass
              hD hwa' hwb' c' hr' hf'
              (Nat.le_refl _) (Nat.le_refl _) (Nat.le_refl _)) with
      | some r => r
      | none =>
      match composeMutLoanRight hwa hwb c hr hf w
          (fun c' hr' hf' hwa' hwb' hlt =>
            composeFuel c'.comp₁ c'.decl c'.mass
              hD hwa' hwb' c' hr' hf'
              (Nat.le_refl _) (Nat.le_refl _) (Nat.le_refl _)) with
      | some r => r
      | none =>
      match composeForgetGate hD hwa c w with
      | some r => r
      | none =>
      match composeForgetGateContra hD hwb c w with
      | some r => r
      | none =>
      match composeForgetGateInv hD hwa hwb c w with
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

/-! ### The split, at a single derivation

The two ADT-*unfolding* rules put their own node first
(`DerivSkel.nodes_unfold`), and state their fields as premises, so their field
view consumes exactly that head occurrence: `l₁ = []`.  `Subtype-Cons` does not —
it is not an unfolding rule and holds no node of its own — which is why the split
is a property of the rule and not of `SubtypeT.adtFields?`. -/

/-- **A derivation whose field view consumes one of its node occurrences.** -/
def SubtypeT.ConsumesUnfold {D : DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx}
    {a b : Value} (h : SubtypeT D Δ Γ a b) : Prop :=
  ∀ w ∈ h.adtFields?,
    ∃ l₁ x l₂, h.nodes = l₁ ++ x :: l₂ ∧
      ∀ k (hk : k < w.left.length) (hk' : k < w.right.length),
        (w.fs k hk hk').nodes.Subperm (l₁ ++ l₂)

/-- The same, at a variance. -/
def SubtypeVT.ConsumesUnfold {D : DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx}
    {p : Variance} {a b : Value} (h : SubtypeVT D Δ Γ p a b) : Prop :=
  ∀ w ∈ h.adtFields?,
    ∃ l₁ x l₂, h.nodes = l₁ ++ x :: l₂ ∧
      ∀ k (hk : k < w.left.length) (hk' : k < w.right.length),
        (w.fs k hk hk').nodes.Subperm (l₁ ++ l₂)

/-- **`Subtype-Cons-Adt` consumes its own node.**  Its `nodes` is
    `x :: (premises' nodes)` and its field view hands back exactly those
    premises, so the split is `l₁ = []`. -/
theorem SubtypeT.consumesUnfold_consAdt {D : DeclCtx} {Δ : TyVarCtx}
    {Γ : LftCtx} {v₀ v₁ : Value} {T : String} {n : Nat}
    {αs αs' : List (Option Lifetime)} {τs τs' υs τf : List Value} (s : Nat)
    (hv : v₀ = .cons T n αs τs υs) (hv' : v₁ = .adt T αs' τs')
    (hadt : SubtypeT D Δ Γ (.adt T αs τs) (.adt T αs' τs'))
    (hn : n < (D.lookup T).constructors.length)
    (hft : (D.lookup T).fieldTypes n αs' τs' = τf)
    (hlenυ : υs.length = τf.length)
    (hf : ∀ k (hk : k < υs.length), SubtypeT D Δ Γ υs[k] τf[k]) :
    (SubtypeT.consAdt s hv hv' hadt hn hft hlenυ hf).ConsumesUnfold := by
  intro w hw
  simp only [SubtypeT.adtFields?] at hw
  rw [Option.mem_def] at hw
  injection hw with hw'
  subst hw'
  refine ⟨[], DerivSkel.sub .consAdt s v₀ v₁
      (hadt.skel :: listUpTo υs.length fun k hk => (hf k hk).skel),
    ((hadt.skel :: listUpTo υs.length fun k hk => (hf k hk).skel).map
      DerivSkel.nodes).flatten, ?_, ?_⟩
  · simp only [SubtypeT.nodes, SubtypeT.skel,
      DerivSkel.nodes_unfold .consAdt rfl, List.nil_append]
  · intro k hk _
    show ((hf k hk).nodes).Subperm _
    simp only [List.nil_append, SubtypeT.nodes]
    exact (sublist_flatten_map_nodes_of_mem
      (List.mem_cons_of_mem _
        (mem_listUpTo (fun k hk => (hf k hk).skel) k hk))).subperm

/-- **`Subtype-Adt-Struct` consumes its own node** — the mirror. -/
theorem SubtypeT.consumesUnfold_adtStruct {D : DeclCtx} {Δ : TyVarCtx}
    {Γ : LftCtx} {v₀ v₁ : Value} {T : String}
    {αs αs' : List (Option Lifetime)} {τs τs' υs τf : List Value} (s : Nat)
    (hv : v₀ = .adt T αs τs) (hv' : v₁ = .cons T 0 αs' τs' υs)
    (hone : (D.lookup T).constructors.length = 1)
    (hadt : SubtypeT D Δ Γ (.adt T αs τs) (.adt T αs' τs'))
    (hft : (D.lookup T).fieldTypes 0 αs τs = τf)
    (hlenυ : τf.length = υs.length)
    (hf : ∀ k (hk : k < τf.length), SubtypeT D Δ Γ τf[k] υs[k]) :
    (SubtypeT.adtStruct s hv hv' hone hadt hft hlenυ hf).ConsumesUnfold := by
  intro w hw
  simp only [SubtypeT.adtFields?] at hw
  rw [Option.mem_def] at hw
  injection hw with hw'
  subst hw'
  refine ⟨[], DerivSkel.sub .adtStruct s v₀ v₁
      (hadt.skel :: listUpTo τf.length fun k hk => (hf k hk).skel),
    ((hadt.skel :: listUpTo τf.length fun k hk => (hf k hk).skel).map
      DerivSkel.nodes).flatten, ?_, ?_⟩
  · simp only [SubtypeT.nodes, SubtypeT.skel,
      DerivSkel.nodes_unfold .adtStruct rfl, List.nil_append]
  · intro k hk _
    show ((hf k hk).nodes).Subperm _
    simp only [List.nil_append, SubtypeT.nodes]
    exact (sublist_flatten_map_nodes_of_mem
      (List.mem_cons_of_mem _
        (mem_listUpTo (fun k hk => (hf k hk).skel) k hk))).subperm

/-- Reading a consuming derivation covariantly still consumes. -/
theorem SubtypeVT.consumesUnfold_covariant {D : DeclCtx} {Δ : TyVarCtx}
    {Γ : LftCtx} {a b : Value} (h₀ : SubtypeT D Δ Γ a b)
    (hc : h₀.ConsumesUnfold) :
    (SubtypeVT.covariant h₀).ConsumesUnfold := by
  intro w hw
  simp only [SubtypeVT.adtFields?] at hw
  cases hh : h₀.adtFields? with
  | none => rw [hh] at hw; simp at hw
  | some v =>
      rw [hh] at hw
      rw [Option.mem_def] at hw
      injection hw with hw'
      subst hw'
      obtain ⟨l₁, x, l₂, hsplit, hsub⟩ := hc v (Option.mem_def.mpr hh)
      refine ⟨l₁, x, l₂, ?_, ?_⟩
      · rw [SubtypeVT.nodes_covariant]
        exact hsplit
      · intro k hk hk'
        show (SubtypeVT.covariant (v.fs k hk hk')).nodes.Subperm _
        rw [SubtypeVT.nodes_covariant]
        exact hsub k hk hk'

/-- …and so does reading it contravariantly: `SubtypeVT.contravariant` keeps the
    node list and only swaps the two field lists. -/
theorem SubtypeVT.consumesUnfold_contravariant {D : DeclCtx} {Δ : TyVarCtx}
    {Γ : LftCtx} {a b : Value} (h₀ : SubtypeT D Δ Γ b a)
    (hc : h₀.ConsumesUnfold) :
    (SubtypeVT.contravariant h₀).ConsumesUnfold := by
  intro w hw
  simp only [SubtypeVT.adtFields?] at hw
  cases hh : h₀.adtFields? with
  | none => rw [hh] at hw; simp at hw
  | some v =>
      rw [hh] at hw
      rw [Option.mem_def] at hw
      injection hw with hw'
      subst hw'
      obtain ⟨l₁, x, l₂, hsplit, hsub⟩ := hc v (Option.mem_def.mpr hh)
      refine ⟨l₁, x, l₂, ?_, ?_⟩
      · rw [SubtypeVT.nodes_contravariant]
        exact hsplit
      · intro k hk hk'
        show (SubtypeVT.contravariant (v.fs k hk' hk)).nodes.Subperm _
        rw [SubtypeVT.nodes_contravariant]
        exact hsub k hk' hk

/-! ### The split, lifted from one element to the chain

`GenChain.field_descent` needs the parent's node occurrences split around the one
the descent **consumes**.  §51.3 records why this cannot be a field of
`AdtFieldsG`: it is *false* at the two block branches (`Gen.consAdtFields` /
`Gen.adtAdtFields` return a node list equal to the parent's).  It is instead a
property of the *particular* element, and the theorem below lifts it: **one**
element of the chain that really applies `Subtype-Cons-Adt` / `Subtype-Adt-Struct`
suffices, because every other element contributes a plain `Sublist` and
`List.Subperm` composes over `++`.

`GenChain.asAdtField?_split` is exactly the hypothesis `composeField`'s guard
tests, so proving `GenChain.ConsumesUnfold` for a chain proves the guard. -/

/-- **An element whose field view consumes one of its own node occurrences.** -/
def Gen.ConsumesUnfold {D : DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx} {p : Variance}
    {a b : Value} (hD : D.WellFormed) (ctor : Nat) (g : Gen D Δ Γ p a b) : Prop :=
  ∀ w ∈ g.asAdtField? hD ctor,
    ∃ l₁ x l₂, g.nodes = l₁ ++ x :: l₂ ∧
      ∀ k (hk : k < w.left.length) (hk' : k < w.right.length),
        (w.fs k hk hk').nodes.Subperm (l₁ ++ l₂)

/-- **Some element of the chain consumes an occurrence.**  Mirrors
    `GenChain.HasPromotion`'s shape. -/
def GenChain.ConsumesUnfold {D : DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx}
    {p : Variance} (hD : D.WellFormed) (ctor : Nat) :
    {a b : Value} → GenChain D Δ Γ p a b → Prop
  | _, _, .single g => g.ConsumesUnfold hD ctor
  | _, _, .cons g c => g.ConsumesUnfold hD ctor ∨ GenChain.ConsumesUnfold hD ctor c

/-- **The split, at the chain level.**  One consuming element anywhere in the
    chain gives the whole chain's occurrences a split around the consumed one,
    with every field child a `Subperm` of what is left — precisely
    `GenChain.field_descent`'s two hypotheses, and precisely the guard
    `composeField` tests. -/
theorem GenChain.asAdtField?_split {D : DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx}
    {p : Variance} (hD : D.WellFormed) (ctor : Nat) :
    {a b : Value} → (c : GenChain D Δ Γ p a b) →
    GenChain.ConsumesUnfold hD ctor c →
    ∀ w ∈ c.asAdtField? hD ctor,
      ∃ l₁ x l₂, c.nodes = l₁ ++ x :: l₂ ∧
        ∀ k (hk : k < w.left.length) (hk' : k < w.right.length),
          (w.fs k hk hk').nodes.Subperm (l₁ ++ l₂)
  | _, _, .single g, hcu, w, hw => by
      simp only [GenChain.asAdtField?] at hw
      cases hg : g.asAdtField? hD ctor with
      | none => rw [hg] at hw; simp at hw
      | some v =>
          rw [hg] at hw
          rw [Option.mem_def] at hw
          injection hw with hw'
          subst hw'
          obtain ⟨l₁, x, l₂, hsplit, hsub⟩ :=
            hcu v (Option.mem_def.mpr hg)
          refine ⟨l₁, x, l₂, ?_, ?_⟩
          · simpa only [GenChain.nodes] using hsplit
          · intro k hk hk'
            show (GenChain.single (v.fs k hk hk')).nodes.Subperm _
            simpa only [GenChain.nodes] using hsub k hk hk'
  | _, _, .cons g c, hcu, w, hw => by
      simp only [GenChain.asAdtField?] at hw
      cases hg : g.asAdtField? hD ctor with
      | none => rw [hg] at hw; simp at hw
      | some wg =>
          cases hc : GenChain.asAdtField? hD ctor c with
          | none => rw [hg, hc] at hw; simp at hw
          | some v =>
              rw [hg, hc] at hw
              rw [Option.mem_def] at hw
              injection hw with hw'
              subst hw'
              rcases hcu with hcg | hcc
              · obtain ⟨l₁, x, l₂, hsplit, hsub⟩ := hcg wg (Option.mem_def.mpr hg)
                refine ⟨l₁, x, l₂ ++ c.nodes, ?_, ?_⟩
                · simp only [GenChain.nodes, hsplit, List.append_assoc,
                    List.cons_append]
                · intro k hk hk'
                  show ((wg.fs k hk _).nodes ++
                    (GenChain.castEnds _ _ (v.fs k _ hk')).1.nodes).Subperm _
                  rw [GenChain.castEnds_nodes, ← List.append_assoc]
                  exact append_subperm_append (hsub k hk _)
                    (v.hnodes k _ hk').subperm
              · obtain ⟨l₁, x, l₂, hsplit, hsub⟩ :=
                  GenChain.asAdtField?_split hD ctor c hcc v
                    (Option.mem_def.mpr hc)
                refine ⟨g.nodes ++ l₁, x, l₂, ?_, ?_⟩
                · simp only [GenChain.nodes, hsplit, List.append_assoc]
                · intro k hk hk'
                  show ((wg.fs k hk _).nodes ++
                    (GenChain.castEnds _ _ (v.fs k _ hk')).1.nodes).Subperm _
                  rw [GenChain.castEnds_nodes, List.append_assoc]
                  exact append_subperm_append (wg.hnodes k hk _).subperm
                    (hsub k _ hk')

/-- **A `base` element consumes exactly when its derivation does.**  ⚠ The
    element-level `Gen.asAdtField?` has no equation lemmas, but at the `.base`
    head it reduces definitionally (`rfl`) — the blanket opacity claim of §30 is
    false, and this is where it matters. -/
theorem Gen.consumesUnfold_base {D : DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx}
    {p : Variance} {a b : Value} (hD : D.WellFormed) (ctor : Nat)
    (h : SubtypeVT D Δ Γ p a b) (hc : h.ConsumesUnfold) :
    (Gen.base h).ConsumesUnfold hD ctor := by
  intro w hw
  have hbase : Gen.asAdtField? hD ctor (Gen.base h) = Gen.baseAdtFields? ctor h :=
    rfl
  rw [hbase] at hw
  simp only [Gen.baseAdtFields?] at hw
  split at hw
  · simp at hw
  · rename_i v hh
    split at hw
    · rename_i hcc
      subst hcc
      rw [Option.mem_def] at hw
      injection hw with hw'
      subst hw'
      obtain ⟨l₁, x, l₂, hsplit, hsub⟩ := hc v (Option.mem_def.mpr hh)
      refine ⟨l₁, x, l₂, ?_, ?_⟩
      · simpa only [Gen.nodes] using hsplit
      · intro k hk hk'
        show (Gen.base (v.fs k hk hk')).nodes.Subperm _
        simpa only [Gen.nodes] using hsub k hk hk'
    · simp at hw

end BorrowCheck.BC
