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
import BorrowCheck.BC.Proofs.Transitivity.FrontWalk
import BorrowCheck.BC.Proofs.Transitivity.NoDeclSub
import BorrowCheck.BC.Proofs.Transitivity.Scratch.HeaderReach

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

/-- **The `comp₂`-only variant.**  When the descent's own `comp₂` strictly drops
    there is no need for a bound on `comp₃`: `MLe` never lets `comp₂` fall across
    normalisation, so `dd < nd ≤ gd` already orders the step.  This is what the
    cons-shaped field route reports. -/
theorem MLt.of_card_le_of_decl_lt_normalised
    {c₁ n₁ dd dm y nd nm z gd gm : Nat} (hc1 : c₁ ≤ n₁) (hd : dd < nd)
    (hn : MLe (y, nd, nm) (z, gd, gm)) :
    MLt (c₁, dd, dm) (n₁, gd, gm) := by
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
(`ComposeRec`, stated in `ForgetBack` since §78 so that `forgetBack` can name it)
whose argument is the `MLt` the step exhibits.  That keeps every case
independently elaborable — `composeFuel` with three cases inlined already
took 53 s — and it collapses `decreasing_by` to *one goal per case*, always
`exact fuelLt hlt h₁ h₂ h₃`, instead of the unpredictable
one-per-occurrence-after-the-matcher count of §47.3. -/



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
                (GenChain.comp₁_le_of_nodes_subperm w.2.2.2.2.2.1))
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
                (GenChain.comp₁_le_of_nodes_subperm w.2.2.2.2.2.1))
              (v.2.2.2.2.2.2 i hi hi').1 w.2.1))).1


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
    multi-element chain survives does the type-argument descent run, and it runs
    on the **normalised** chain — `GenChain.normaliseFullFlip`'s `.inr` payload
    `wn.1`, which is what `GenChain.asAdtArg?` is applied to — *not* on `hd.hdr`.

    ⛔ RETIRED — the parenthetical that used to close this docstring said that
    running the descent on the normalised chain "would need componentwise
    `decl`/`mass` bounds, which `normaliseFull` deliberately does not report
    (§56.1)", and on that ground asserted the descent had to stay on `hd.hdr`.
    ⭐ **Option 2 is exactly what landed, so the objection is answered, and the
    docstring argued against its own implementation until this was corrected.**
    `GenChain.normaliseFullFlip` reports `MLe c'.measure c.measure` — the
    lexicographic `≤` on the whole `(comp₁, decl, mass)` triple — together with
    `c'.nodes.Subperm c.nodes`, and those two clauses are precisely what the
    `rec` call below consumes: the node clause becomes the `comp₁` bound through
    `GenChain.comp₁_le_of_nodes_subperm`, and the `MLe` composes by `MLe.trans`
    with the header view's own `hnpromo`/`hdecl`/`hmass` into
    `MLt.of_card_le_of_descends_normalised`.  A *componentwise* report is not
    needed, so its absence is not an obstruction. -/
noncomputable def composeHeader {D : DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx}
    {p : Variance} {a b : Value} (hwa : a.WellFormed D Δ)
    (hwb : b.WellFormed D Δ) (c : GenChain D Δ Γ p a b) (hr : c.Reachable)
    (hf : c.Fresh) (w : Normalised c)
    (rec : ComposeRec D Δ (c.comp₁, c.decl, c.mass)) :
    Option (AdtHeaderOut D Δ Γ p a b) :=
  match hhdr : GenChain.asAdtHeader? w.1 with
  | none => none
  | some hd =>
  match hnf : GenChain.normaliseFullFlip (hd.hdr.decl + 1) hd.hdr
      (Nat.lt_succ_self _) with
  | .inl g =>
      some
        { T := hd.T, αs := hd.αs, τs := hd.τs
          αs' := hd.αs', τs' := hd.τs'
          ha := hd.ha
          hb := hd.hb
          hdr := g.1.denote }
  | .inr wn =>
  match harg : GenChain.asAdtArg? wn.1 with
  | none => by
      have hcu : c.AllUses NoDeclSub.NDS :=
        NoDeclSub.reachable_allUses_noDeclSub_uncond hr
      have hwu : w.1.AllUses NoDeclSub.NDS :=
        w.2.2.2.2.2.2.2 NoDeclSub.NDS hcu
      have hdu : hd.hdr.AllUses NoDeclSub.NDS :=
        NoDeclSub.chain_asAdtHeader?_uses w.1 hwu hd
          (Option.mem_def.mpr hhdr)
      have hfire :=
        HeaderReach.asAdtArg?_isSome_of_asAdtHeader?_nds w.1 hhdr hdu hnf
      rw [harg] at hfire
      simp at hfire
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
                (GenChain.Reachable.adtArg wn.1
                  (GenChain.Reachable.normalise hd.hdr
                    (.adtHeader w.1 (.normalise c hr w) hd
                      (Option.mem_def.mpr hhdr))
                    wn)
                  ⟨hd.T, hd.αs, hd.τs, hd.αs', hd.τs', hLp, hRp, ac⟩
                  (Option.mem_def.mpr harg) j hj (ac.hlenτ ▸ hj))
                (GenChain.Fresh.of_subperm
                  (List.Subperm.trans
                    (List.Subperm.trans
                      (GenChain.asAdtArg?_nodes_subset wn.1
                        ⟨hd.T, hd.αs, hd.τs, hd.αs', hd.τs', hLp, hRp, ac⟩
                        (Option.mem_def.mpr harg) j hj (ac.hlenτ ▸ hj))
                      wn.2.2.2.2.2.1)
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
                      (Nat.le_trans
                        (GenChain.asAdtArg?_comp₁_le wn.1
                          ⟨hd.T, hd.αs, hd.τs, hd.αs', hd.τs', hLp, hRp, ac⟩
                          (Option.mem_def.mpr harg) j hj (ac.hlenτ ▸ hj))
                        (GenChain.comp₁_le_of_nodes_subperm wn.2.2.2.2.2.1))
                      (GenChain.asAdtHeader?_comp₁_le w.1 hd
                        (Option.mem_def.mpr hhdr)))
                    (GenChain.comp₁_le_of_nodes_subperm w.2.2.2.2.2.1))
                  (descends_of_header
                    (ac.hdesc j hj (ac.hlenτ ▸ hj)) (le_refl _) (le_refl _))
                  (MLe.trans
                    (MLe.trans wn.2.1
                      (MLe.of_le (m := hd.hdr.measure) (m' := w.1.measure)
                        hd.hnpromo hd.hdecl hd.hmass))
                    w.2.1))) }

/-- **The ADT header case**: both endpoints are *folded* ADTs, so `Subtype-Adt`
    is rebuilt from one recursive call per type argument.

    Since §61.1 this is `composeHeader` plus the endpoint test, rather than a
    second copy of `composeHeader`'s term.  The two used to differ in exactly one
    respect — `composeHeader` **normalises the header chain** before descending
    it (§110.1) and `composeAdt` did not — and that difference was a residual
    shape in `composeFuel`'s fallback: a chain of two folded ADTs, one of whose
    elements states its `adt ≤ adt` premise by `Subtype-Refl`, made
    `GenChain.asAdtArg?` answer `none` even though `GenChain.asAdtHeader?` had
    succeeded, so `composeAdt` declined, `composeField` declined too (neither
    endpoint is a constructor value), and the chain fell through.  Routing
    through `composeHeader` gives that shape the `.inl` branch — the normalised
    header is a single element, whose `Gen.denote` *is* the premise — and costs
    nothing, since `composeHeader` is `composeAdt`'s own term with the endpoint
    `dite` removed.

    `none` when the chain is not an ADT chain, when the normalised header chain
    still has an element that is not an `adt ≤ adt` comparison, or when either
    endpoint is not *folded* — that last case is the field case. -/
noncomputable def composeAdt {D : DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx}
    {p : Variance} {a b : Value} (hwa : a.WellFormed D Δ)
    (hwb : b.WellFormed D Δ) (c : GenChain D Δ Γ p a b) (hr : c.Reachable)
    (hf : c.Fresh) (w : Normalised c)
    (rec : ComposeRec D Δ (c.comp₁, c.decl, c.mass)) :
    Option (SubtypeVT D Δ Γ p a b) :=
  match composeHeader hwa hwb c hr hf w rec with
  | none => none
  | some hdo =>
      @dite _ (a = Value.adt hdo.T hdo.αs hdo.τs ∧
          b = Value.adt hdo.T hdo.αs' hdo.τs')
        (Classical.propDecidable _)
        (fun hab =>
          some (SubtypeVT.castEnds hab.1.symm hab.2.symm hdo.hdr).1)
        (fun _ => none)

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
chain-level halves of that bound.

⚠ `GenChain.ConsumesUnfold` and the rest of the split family now live in
`Step/Fields.lean`, beside `GenChain.asAdtField?` itself; they were moved down
so that the forgettability side, which sits *below* this module, can reach
them. -/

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
    `GenChain.ConsumesUnfold`'s shape (`Step/Fields.lean`). -/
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

/-! ### The refinement the `Gen.fieldBlock` wiring forces

Since a `Subtype-Adt` `base` element gives birth to **blocks**
(`Gen.adtBlockFields?`), `Gen.IsBase` is no longer strong enough to make the
field descent tail-strict: the two theorems below were *false* of a `base` at
`Subtype-Adt`, whose field children are `subst` elements over a declared field
type, not `base` elements over a premise.

They remain true on the strictly smaller antecedent §114.3 names: a `base`
whose rule is one `SubtypeT.adtFields?` accepts — equivalently, a `base` that is
**not** a `Subtype-Adt`, since `adtFields?` answers `some` exactly on
`Subtype-Cons`, `Subtype-Cons-Adt` and `Subtype-Adt-Struct`.  `Gen.IsBase` and
`GenChain.AllBase` are kept unchanged above, because `GenChain.entry_allBase`
and `GenChain.Normal.of_allBase` are still true of them and are still the facts
they state; what moves to the refined predicate is exactly the field-descent
family and `composeField`'s guard. -/

/-- **A `base` element whose rule the field view accepts** — i.e. a `base` that
    is not a `Subtype-Adt`.  The three rules `SubtypeT.adtFields?` accepts are
    `Subtype-Cons`, `Subtype-Cons-Adt` and `Subtype-Adt-Struct`, and all three
    state their fields as premises, so the field children are again `base`. -/
def Gen.IsBaseUnfold {D : DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx} {p : Variance}
    {a b : Value} : Gen D Δ Γ p a b → Prop
  | .base h => (h.adtFields?).isSome = true
  | _ => False

/-- Every element of the chain is such a `base`. -/
def GenChain.AllBaseUnfold {D : DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx}
    {p : Variance} : {a b : Value} → GenChain D Δ Γ p a b → Prop
  | _, _, .single g => g.IsBaseUnfold
  | _, _, .cons g c => g.IsBaseUnfold ∧ GenChain.AllBaseUnfold c

/-- The refined predicate is a refinement: it still forces every element to be a
    `base`. -/
theorem Gen.IsBase.of_isBaseUnfold {D : DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx}
    {p : Variance} {a b : Value} : (g : Gen D Δ Γ p a b) →
    g.IsBaseUnfold → g.IsBase
  | .base _, _ => trivial
  | .subst _ _ _ _ _ _ _ _ _ _ _ _ _, h => absurd h (by simp [Gen.IsBaseUnfold])
  | .declSub _ _ _ _ _ _ _ _ _ _ _ _ _, h =>
      absurd h (by simp [Gen.IsBaseUnfold])
  | .flip _, h => absurd h (by simp [Gen.IsBaseUnfold])
  | .both _ _, h => absurd h (by simp [Gen.IsBaseUnfold])

theorem GenChain.AllBase.of_allBaseUnfold {D : DeclCtx} {Δ : TyVarCtx}
    {Γ : LftCtx} {p : Variance} : {a b : Value} → (c : GenChain D Δ Γ p a b) →
    c.AllBaseUnfold → c.AllBase
  | _, _, .single g, h => Gen.IsBase.of_isBaseUnfold g h
  | _, _, .cons g c, h =>
      ⟨Gen.IsBase.of_isBaseUnfold g h.1, GenChain.AllBase.of_allBaseUnfold c h.2⟩

/-- Casting a chain's endpoints keeps every element as it was. -/
theorem GenChain.castEnds_allBaseUnfold {D : DeclCtx} {Δ : TyVarCtx}
    {Γ : LftCtx} {p : Variance} {x x' y y' : Value} (hx : x = x') (hy : y = y')
    (c : GenChain D Δ Γ p x y) (h : c.AllBaseUnfold) :
    (GenChain.castEnds hx hy c).1.AllBaseUnfold := by
  subst hx; subst hy; exact h

/-- **The field descent of a `base` element yields `base` elements.** -/
theorem Gen.asAdtField?_isBase_of_isBase {D : DeclCtx} {Δ : TyVarCtx}
    {Γ : LftCtx} {p : Variance} {a b : Value} (hD : D.WellFormed) (ctor : Nat)
    (g : Gen D Δ Γ p a b) (hb : g.IsBaseUnfold) :
    ∀ w ∈ g.asAdtField? hD ctor,
      ∀ k (hk : k < w.left.length) (hk' : k < w.right.length),
        (w.fs k hk hk').IsBase := by
  cases g with
  | base h =>
      intro w hw
      have hs : (h.adtFields?).isSome = true := hb
      have hbase : Gen.asAdtField? hD ctor (Gen.base h) =
          Gen.baseAdtFields? ctor h := rfl
      rw [hbase] at hw
      simp only [Gen.baseAdtFields?] at hw
      split at hw
      · rename_i hh
        rw [hh] at hs
        exact absurd hs (by simp)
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
  | subst _ _ _ _ _ _ _ _ _ _ _ _ _ =>
      exact absurd hb (by simp [Gen.IsBaseUnfold])
  | declSub _ _ _ _ _ _ _ _ _ _ _ _ _ =>
      exact absurd hb (by simp [Gen.IsBaseUnfold])
  | flip _ => exact absurd hb (by simp [Gen.IsBaseUnfold])
  | both _ _ => exact absurd hb (by simp [Gen.IsBaseUnfold])

/-- **All-`base` is CLOSED under the field descent.**  So the second route is not
    a one-shot: once a chain is all-`base`, every field child is too, and the
    field recursion can take it again — the tail pays at every level.  With
    `GenChain.entry_allBase` this is what makes the route usable from the compose
    entry downwards. -/
theorem GenChain.asAdtField?_allBase_of_allBase {D : DeclCtx} {Δ : TyVarCtx}
    {Γ : LftCtx} {p : Variance} (hD : D.WellFormed) (ctor : Nat) :
    {a b : Value} → (c : GenChain D Δ Γ p a b) → c.AllBaseUnfold →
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
    (g : Gen D Δ Γ p a b) (hb : g.IsBaseUnfold) :
    ∀ w ∈ g.asAdtField? hD ctor,
      ∀ k (hk : k < w.left.length) (hk' : k < w.right.length),
        (w.fs k hk hk').declSize = 0 ∧ (w.fs k hk hk').mass < g.mass := by
  cases g with
  | base h =>
      intro w hw
      have hs : (h.adtFields?).isSome = true := hb
      have hbase : Gen.asAdtField? hD ctor (Gen.base h) =
          Gen.baseAdtFields? ctor h := rfl
      rw [hbase] at hw
      simp only [Gen.baseAdtFields?] at hw
      split at hw
      · rename_i hh
        rw [hh] at hs
        exact absurd hs (by simp)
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
  | subst _ _ _ _ _ _ _ _ _ _ _ _ _ =>
      exact absurd hb (by simp [Gen.IsBaseUnfold])
  | declSub _ _ _ _ _ _ _ _ _ _ _ _ _ =>
      exact absurd hb (by simp [Gen.IsBaseUnfold])
  | flip _ => exact absurd hb (by simp [Gen.IsBaseUnfold])
  | both _ _ => exact absurd hb (by simp [Gen.IsBaseUnfold])

/-- **The tail bound at the chain level.**  `comp₂` is `0` on the field child and
    `comp₃` strictly drops, for every field, on an all-`base` chain.

    A clean structural induction: unlike the element-level view, the chain-level
    `GenChain.asAdtField?` reduces under `simp`, and `GenChain.castEnds` already
    reports that it preserves `decl` and `mass`. -/
theorem GenChain.asAdtField?_descends_of_allBase {D : DeclCtx} {Δ : TyVarCtx}
    {Γ : LftCtx} {p : Variance} (hD : D.WellFormed) (ctor : Nat) :
    {a b : Value} → (c : GenChain D Δ Γ p a b) → c.AllBaseUnfold →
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

/-! ### The cons-shaped route: `fieldCurrent_declSize_lt`, lifted to chains

`Scratch/FieldBlockWall.lean` proves — in general, not on an instance — that
descending a block over a **constructor-valued** declared type into its `k`-th
field replaces that declared type by `υs[k]`, a strict subterm, so `comp₂`
strictly drops.  What the field case needs is that fact at the *chain* level,
and paired with the two other rows a `.cons`-ended non-consuming chain can hold:
a `base` at a rule the field view accepts, whose child is again a `base`
(`declSize = 0` on both sides), and a further cons-shaped block.

Together they give the third route into `composeField`: `comp₁` does not rise
(`AdtFieldsChain`'s carried `hnodes`), `comp₂` strictly drops, and `MLt.of_lt₂`
discharges the step. -/

/-- **A block over a constructor-valued declared type.**  The one row of the
    element table whose field descent strictly *shrinks* the declared type. -/
def Gen.IsConsBlock {D : DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx} {p : Variance}
    {a b : Value} : Gen D Δ Γ p a b → Prop
  | .subst _ σ _ _ _ _ _ _ _ _ _ _ _ => σ.IsCons
  | _ => False

/-- **An element whose field descent does not raise `comp₂`.**  Either a `base`
    at a rule `SubtypeT.adtFields?` accepts — its children are `base`s, so
    `declSize` stays `0` — or a cons-shaped block. -/
def Gen.DeclNonRaising {D : DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx} {p : Variance}
    {a b : Value} : Gen D Δ Γ p a b → Prop
  | .base h => (h.adtFields?).isSome = true
  | .subst _ σ _ _ _ _ _ _ _ _ _ _ _ => σ.IsCons
  | _ => False

theorem Gen.DeclNonRaising.of_isConsBlock {D : DeclCtx} {Δ : TyVarCtx}
    {Γ : LftCtx} {p : Variance} {a b : Value} :
    (g : Gen D Δ Γ p a b) → g.IsConsBlock → g.DeclNonRaising
  | .subst _ _ _ _ _ _ _ _ _ _ _ _ _, h => h
  | .base _, h => absurd h (by simp [Gen.IsConsBlock])
  | .declSub _ _ _ _ _ _ _ _ _ _ _ _ _, h => absurd h (by simp [Gen.IsConsBlock])
  | .flip _, h => absurd h (by simp [Gen.IsConsBlock])
  | .both _ _, h => absurd h (by simp [Gen.IsConsBlock])

/-- **The element-level lift.**  `Gen.consAdtFields` hands out `Gen.fieldCurrent`
    at each field, whose declared type is `υs[k]` — a strict subterm of the
    element's own `.cons U m β⃗ σ⃗ υ⃗`. -/
theorem Gen.subst_cons_asAdtField?_declSize_lt {D : DeclCtx} {Δ : TyVarCtx}
    {Γ : LftCtx} {p : Variance} {T_d : TypeDecl} {U : String} {m : Nat}
    {βs : List (Option Lifetime)} {σs υs : List Value}
    {αs αs' : List (Option Lifetime)} {τs τs' : List Value}
    (hD : D.WellFormed) (ctor : Nat)
    (hv : WfVariance D false p T_d (.cons U m βs σs υs))
    (hwf : (Value.cons U m βs σs υs).WellFormed D T_d.boundTyVarCtx)
    (har : (Value.cons U m βs σs υs).ArityOk D)
    (hα : ∀ l (hl : l < T_d.lifetimes.length),
      LftComp Γ (T_d.lifetimes[l]).variance
        (T_d.lftArg αs (T_d.lifetimes[l]).name)
        (T_d.lftArg αs' (T_d.lifetimes[l]).name))
    (hτsh : ∀ j (hj : j < T_d.typeVars.length),
      SharedSubtypeV D Δ Γ (T_d.typeVars[j]).variance
        ((T_d.tyArg τs (T_d.typeVars[j]).name).getD (.var (T_d.typeVars[j]).name))
        ((T_d.tyArg τs' (T_d.typeVars[j]).name).getD (.var (T_d.typeVars[j]).name)))
    (hok : SubstWfOk D T_d Δ τs τs')
    (ps : ∀ i, i < T_d.typeVars.length →
      SubtypeVT D Δ Γ (T_d.tyVarVariance i)
        ((T_d.tyArg τs (T_d.tyVarName i)).getD (.var (T_d.tyVarName i)))
        ((T_d.tyArg τs' (T_d.tyVarName i)).getD (.var (T_d.tyVarName i)))) :
    ∀ w ∈ (Gen.subst T_d (.cons U m βs σs υs) αs αs' τs τs' hv hwf har hα hτsh
      hok ps).asAdtField? hD ctor,
      ∀ k (hk : k < w.left.length) (hk' : k < w.right.length),
        (w.fs k hk hk').declSize <
          (Gen.subst T_d (.cons U m βs σs υs) αs αs' τs τs' hv hwf har hα hτsh
            hok ps).declSize := by
  intro w hw
  have he : (Gen.subst T_d (.cons U m βs σs υs) αs αs' τs τs' hv hwf har hα
      hτsh hok ps).asAdtField? hD ctor =
      if h : m = ctor then some (h ▸ Gen.consAdtFields hv hwf hα hτsh hok ps)
      else none := rfl
  rw [he] at hw
  split at hw
  · rename_i hm
    subst hm
    rw [Option.mem_def] at hw
    injection hw with hw'
    subst hw'
    intro k hk hk'
    have hk₀ : k < (Gen.consAdtFields hv hwf hα hτsh hok ps).left.length := hk
    have hkυ : k < υs.length := by simpa [Gen.consAdtFields] using hk₀
    show (Gen.castParts _ _
      (Gen.fieldCurrent hv hwf hα hτsh hok ps k hkυ).1).1.declSize < _
    refine Nat.lt_of_le_of_lt (Nat.le_of_eq (Gen.castParts _ _ _).2.2.1) ?_
    show sizeOf (υs[k]) < sizeOf (Value.cons U m βs σs υs)
    have h := List.sizeOf_lt_of_mem (List.getElem_mem hkυ)
    simp only [Value.cons.sizeOf_spec]
    omega
  · simp at hw

/-- **The element-level bound, by row.**  Strict at a cons-shaped block. -/
theorem Gen.asAdtField?_declSize_lt_of_isConsBlock {D : DeclCtx} {Δ : TyVarCtx}
    {Γ : LftCtx} {p : Variance} (hD : D.WellFormed) (ctor : Nat) :
    {a b : Value} → (g : Gen D Δ Γ p a b) → g.IsConsBlock →
    ∀ w ∈ g.asAdtField? hD ctor,
      ∀ k (hk : k < w.left.length) (hk' : k < w.right.length),
        (w.fs k hk hk').declSize < g.declSize := by
  intro a b g hcb
  cases g with
  | base _ => exact absurd hcb (by simp [Gen.IsConsBlock])
  | declSub _ _ _ _ _ _ _ _ _ _ _ _ _ =>
      exact absurd hcb (by simp [Gen.IsConsBlock])
  | flip _ => exact absurd hcb (by simp [Gen.IsConsBlock])
  | both _ _ => exact absurd hcb (by simp [Gen.IsConsBlock])
  | subst T_d σ αs αs' τs τs' hv hwf har hα hτsh hok ps =>
      cases σ with
      | cons U m βs σs υs =>
          exact Gen.subst_cons_asAdtField?_declSize_lt hD ctor hv hwf har hα
            hτsh hok ps
      | lit _ => exact absurd hcb (by simp [Gen.IsConsBlock, Value.IsCons])
      | var _ => exact absurd hcb (by simp [Gen.IsConsBlock, Value.IsCons])
      | tuple _ => exact absurd hcb (by simp [Gen.IsConsBlock, Value.IsCons])
      | mutBorrow _ _ _ =>
          exact absurd hcb (by simp [Gen.IsConsBlock, Value.IsCons])
      | shrBorrow _ _ =>
          exact absurd hcb (by simp [Gen.IsConsBlock, Value.IsCons])
      | mutLoan _ _ => exact absurd hcb (by simp [Gen.IsConsBlock, Value.IsCons])
      | shrLoan _ _ => exact absurd hcb (by simp [Gen.IsConsBlock, Value.IsCons])
      | box _ => exact absurd hcb (by simp [Gen.IsConsBlock, Value.IsCons])
      | adt _ _ _ => exact absurd hcb (by simp [Gen.IsConsBlock, Value.IsCons])
      | bot _ => exact absurd hcb (by simp [Gen.IsConsBlock, Value.IsCons])

/-- …and non-raising at a `base` the field view accepts, whose children are again
    `base`s. -/
theorem Gen.asAdtField?_declSize_le_of_declNonRaising {D : DeclCtx}
    {Δ : TyVarCtx} {Γ : LftCtx} {p : Variance} (hD : D.WellFormed) (ctor : Nat) :
    {a b : Value} → (g : Gen D Δ Γ p a b) → g.DeclNonRaising →
    ∀ w ∈ g.asAdtField? hD ctor,
      ∀ k (hk : k < w.left.length) (hk' : k < w.right.length),
        (w.fs k hk hk').declSize ≤ g.declSize := by
  intro a b g hnr
  cases g with
  | base h =>
      intro w hw k hk hk'
      exact Nat.le_of_eq
        ((Gen.asAdtField?_descends_of_isBase hD ctor (Gen.base h) hnr w hw
          k hk hk').1)
  | declSub _ _ _ _ _ _ _ _ _ _ _ _ _ =>
      exact absurd hnr (by simp [Gen.DeclNonRaising])
  | flip _ => exact absurd hnr (by simp [Gen.DeclNonRaising])
  | both _ _ => exact absurd hnr (by simp [Gen.DeclNonRaising])
  | subst T_d σ αs αs' τs τs' hv hwf har hα hτsh hok ps =>
      cases σ with
      | cons U m βs σs υs =>
          intro w hw k hk hk'
          exact Nat.le_of_lt
            (Gen.subst_cons_asAdtField?_declSize_lt hD ctor hv hwf har hα hτsh
              hok ps w hw k hk hk')
      | lit _ => exact absurd hnr (by simp [Gen.DeclNonRaising, Value.IsCons])
      | var _ => exact absurd hnr (by simp [Gen.DeclNonRaising, Value.IsCons])
      | tuple _ => exact absurd hnr (by simp [Gen.DeclNonRaising, Value.IsCons])
      | mutBorrow _ _ _ =>
          exact absurd hnr (by simp [Gen.DeclNonRaising, Value.IsCons])
      | shrBorrow _ _ =>
          exact absurd hnr (by simp [Gen.DeclNonRaising, Value.IsCons])
      | mutLoan _ _ =>
          exact absurd hnr (by simp [Gen.DeclNonRaising, Value.IsCons])
      | shrLoan _ _ =>
          exact absurd hnr (by simp [Gen.DeclNonRaising, Value.IsCons])
      | box _ => exact absurd hnr (by simp [Gen.DeclNonRaising, Value.IsCons])
      | adt _ _ _ =>
          exact absurd hnr (by simp [Gen.DeclNonRaising, Value.IsCons])
      | bot _ => exact absurd hnr (by simp [Gen.DeclNonRaising, Value.IsCons])

/-- Every element of the chain leaves `comp₂` alone or lowers it. -/
def GenChain.AllDeclNonRaising {D : DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx}
    {p : Variance} : {a b : Value} → GenChain D Δ Γ p a b → Prop
  | _, _, .single g => g.DeclNonRaising
  | _, _, .cons g c => g.DeclNonRaising ∧ GenChain.AllDeclNonRaising c

/-- Some element of the chain is a cons-shaped block, so `comp₂` strictly
    drops. -/
def GenChain.HasConsBlock {D : DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx}
    {p : Variance} : {a b : Value} → GenChain D Δ Γ p a b → Prop
  | _, _, .single g => g.IsConsBlock
  | _, _, .cons g c => g.IsConsBlock ∨ GenChain.HasConsBlock c

/-- **The chain-level lift, non-strict half.** -/
theorem GenChain.asAdtField?_decl_le_of_allDeclNonRaising {D : DeclCtx}
    {Δ : TyVarCtx} {Γ : LftCtx} {p : Variance} (hD : D.WellFormed)
    (ctor : Nat) :
    {a b : Value} → (c : GenChain D Δ Γ p a b) → c.AllDeclNonRaising →
    ∀ w ∈ c.asAdtField? hD ctor,
      ∀ k (hk : k < w.left.length) (hk' : k < w.right.length),
        (w.fs k hk hk').decl ≤ c.decl
  | _, _, .single g, hnr, w, hw => by
      simp only [GenChain.asAdtField?] at hw
      cases hg : g.asAdtField? hD ctor with
      | none => rw [hg] at hw; simp at hw
      | some v =>
          rw [hg] at hw
          rw [Option.mem_def] at hw
          injection hw with hw'
          subst hw'
          intro k hk hk'
          show (GenChain.single (v.fs k hk hk')).decl ≤ (GenChain.single g).decl
          simp only [GenChain.decl]
          exact Gen.asAdtField?_declSize_le_of_declNonRaising hD ctor g hnr v
            (Option.mem_def.mpr hg) k hk hk'
  | _, _, .cons g c, hnr, w, hw => by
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
              have h₁ := Gen.asAdtField?_declSize_le_of_declNonRaising hD ctor g
                hnr.1 wg (Option.mem_def.mpr hg) k hk (by omega)
              have h₂ := GenChain.asAdtField?_decl_le_of_allDeclNonRaising hD
                ctor c hnr.2 v (Option.mem_def.mpr hc) k (by omega) hk'
              have hcd := (GenChain.castEnds (x' := wg.right[k]'(by omega))
                (by simp only [(wg.hb.eq v.ha rfl).2.2.2]) rfl
                (v.fs k (by omega) hk')).2.2.1
              show (GenChain.cons (wg.fs k hk _)
                (GenChain.castEnds _ _ (v.fs k _ hk')).1).decl ≤
                  (GenChain.cons g c).decl
              simp only [GenChain.decl]
              omega

/-- **The chain-level lift, strict half.**  One cons-shaped block anywhere in an
    otherwise non-raising chain makes `comp₂` strictly drop — the analogue of
    `GenChain.asAdtField?_split` (`Step/Fields.lean`) for the tail rather than
    for `comp₁`. -/
theorem GenChain.asAdtField?_decl_lt_of_hasConsBlock {D : DeclCtx}
    {Δ : TyVarCtx} {Γ : LftCtx} {p : Variance} (hD : D.WellFormed)
    (ctor : Nat) :
    {a b : Value} → (c : GenChain D Δ Γ p a b) → c.AllDeclNonRaising →
    c.HasConsBlock →
    ∀ w ∈ c.asAdtField? hD ctor,
      ∀ k (hk : k < w.left.length) (hk' : k < w.right.length),
        (w.fs k hk hk').decl < c.decl
  | _, _, .single g, _, hcb, w, hw => by
      simp only [GenChain.asAdtField?] at hw
      cases hg : g.asAdtField? hD ctor with
      | none => rw [hg] at hw; simp at hw
      | some v =>
          rw [hg] at hw
          rw [Option.mem_def] at hw
          injection hw with hw'
          subst hw'
          intro k hk hk'
          show (GenChain.single (v.fs k hk hk')).decl < (GenChain.single g).decl
          simp only [GenChain.decl]
          exact Gen.asAdtField?_declSize_lt_of_isConsBlock hD ctor g hcb v
            (Option.mem_def.mpr hg) k hk hk'
  | _, _, .cons g c, hnr, hcb, w, hw => by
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
              have hcd := (GenChain.castEnds (x' := wg.right[k]'(by omega))
                (by simp only [(wg.hb.eq v.ha rfl).2.2.2]) rfl
                (v.fs k (by omega) hk')).2.2.1
              have hgoal : (Gen.declSize (wg.fs k hk (by omega)) +
                  GenChain.decl (v.fs k (by omega) hk')) <
                    g.declSize + c.decl := by
                rcases hcb with hcbg | hcbc
                · have h₁ := Gen.asAdtField?_declSize_lt_of_isConsBlock hD ctor g
                    hcbg wg (Option.mem_def.mpr hg) k hk (by omega)
                  have h₂ := GenChain.asAdtField?_decl_le_of_allDeclNonRaising hD
                    ctor c hnr.2 v (Option.mem_def.mpr hc) k (by omega) hk'
                  omega
                · have h₁ := Gen.asAdtField?_declSize_le_of_declNonRaising hD
                    ctor g hnr.1 wg (Option.mem_def.mpr hg) k hk (by omega)
                  have h₂ := GenChain.asAdtField?_decl_lt_of_hasConsBlock hD ctor
                    c hnr.2 hcbc v (Option.mem_def.mpr hc) k (by omega) hk'
                  omega
              show (GenChain.cons (wg.fs k hk _)
                (GenChain.castEnds _ _ (v.fs k _ hk')).1).decl <
                  (GenChain.cons g c).decl
              simp only [GenChain.decl]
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
              (v.fs k hk hk').nodes.Subperm (l₁ ++ l₂)) ∨ (w.1).AllBaseUnfold ∨
            ((w.1).AllDeclNonRaising ∧ (w.1).HasConsBlock))
    (k : Nat) (hk : k < v.left.length) (hk' : k < v.right.length) :
    MLt ((v.fs k hk hk').comp₁, (v.fs k hk hk').decl, (v.fs k hk hk').mass)
      (c.comp₁, c.decl, c.mass) := by
  rcases hg with hsp | hab | hcb
  · obtain ⟨l₁, x, l₂, hsplit, hsub⟩ := hsp
    exact MLt.of_lt₁ (Nat.lt_of_lt_of_le
      (GenChain.field_descent (Normalised.fresh w hf) hsplit (hsub k hk hk')).2
      (GenChain.comp₁_le_of_nodes_subperm w.2.2.2.2.2.1))
  case inr.inr =>
    have hlt := GenChain.asAdtField?_decl_lt_of_hasConsBlock hD ctor w.1 hcb.1
      hcb.2 v hv k hk hk'
    have hmle : MLe ((w.1).npromoAt, (w.1).decl, (w.1).mass)
        (c.npromoAt, c.decl, c.mass) := w.2.1
    have hcard : (v.fs k hk hk').comp₁ ≤ (w.1).comp₁ :=
      DerivSkel.card_le_card_of_subset (v.hnodes k hk hk').subset
    exact MLt.of_card_le_of_decl_lt_normalised
      (Nat.le_trans hcard (GenChain.comp₁_le_of_nodes_subperm w.2.2.2.2.2.1))
      hlt hmle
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
      (Nat.le_trans hcard (GenChain.comp₁_le_of_nodes_subperm w.2.2.2.2.2.1))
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
            (v.fs k hk hk').nodes.Subperm (l₁ ++ l₂)) ∨ (w.1).AllBaseUnfold ∨
          ((w.1).AllDeclNonRaising ∧ (w.1).HasConsBlock))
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
                (GenChain.comp₁_le_of_nodes_subperm w.2.2.2.2.2.1))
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
                (GenChain.comp₁_le_of_nodes_subperm w.2.2.2.2.2.1))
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
  | some v =>
      some (SubtypeVT.castEnds v.2.2.2.2.2.2.1.down.symm
        v.2.2.2.2.2.2.2.1.down.symm
        (SubtypeVT.mutBorrowV v.2.2.2.2.2.2.2.2.1.down
          (rec v.2.2.2.2.2.2.2.2.2.1.1
            (GenChain.Reachable.mutBorrowPromise w.1 (.normalise c hr w) v
              (Option.mem_def.mpr hmb))
            (GenChain.Fresh.of_subperm v.2.2.2.2.2.2.2.2.2.1.2.2
              (Normalised.fresh w hf))
            (Value.WellFormed.mutBorrow_iff.mp
              (v.2.2.2.2.2.2.1.down ▸ hwa)).2.1
            (Value.WellFormed.mutBorrow_iff.mp
              (v.2.2.2.2.2.2.2.1.down ▸ hwb)).2.1
            (MLt.of_card_le_of_descends_normalised
              (Nat.le_trans (m := (w.1).comp₁)
                (DerivSkel.card_le_card_of_subset
                  v.2.2.2.2.2.2.2.2.2.1.2.2.subset)
                (GenChain.comp₁_le_of_nodes_subperm w.2.2.2.2.2.1))
              v.2.2.2.2.2.2.2.2.2.1.2.1 w.2.1))
          (rec v.2.2.2.2.2.2.2.2.2.2.1
            (GenChain.Reachable.mutBorrowCurrent w.1 (.normalise c hr w) v
              (Option.mem_def.mpr hmb))
            (GenChain.Fresh.of_sublist v.2.2.2.2.2.2.2.2.2.2.2.2
              (Normalised.fresh w hf))
            (Value.WellFormed.mutBorrow_iff.mp
              (v.2.2.2.2.2.2.1.down ▸ hwa)).2.2
            (Value.WellFormed.mutBorrow_iff.mp
              (v.2.2.2.2.2.2.2.1.down ▸ hwb)).2.2
            (MLt.of_card_le_of_descends_normalised
              (Nat.le_trans (m := (w.1).comp₁)
                (DerivSkel.card_le_card_of_subset
                  v.2.2.2.2.2.2.2.2.2.2.2.2.subset)
                (GenChain.comp₁_le_of_nodes_subperm w.2.2.2.2.2.1))
              v.2.2.2.2.2.2.2.2.2.2.2.1 w.2.1)))).1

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
  | some v =>
      some (v.2.2.1
        (rec v.2.2.2.2.1
          (GenChain.Reachable.mutLoanSame w.1 (.normalise c hr w) v
            (Option.mem_def.mpr hmls))
          (GenChain.Fresh.of_sublist v.2.2.2.2.2.2 (Normalised.fresh w hf)) hwa
          (Value.WellFormed.mutLoan_iff.mp (v.2.2.2.1.down ▸ hwb))
          (MLt.of_card_le_of_descends_normalised
            (Nat.le_trans (m := (w.1).comp₁)
              (DerivSkel.card_le_card_of_subset v.2.2.2.2.2.2.subset)
              (GenChain.comp₁_le_of_nodes_subperm w.2.2.2.2.2.1))
            v.2.2.2.2.2.1 w.2.1)))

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
  | some v =>
      some (v.2.2.1
        (rec v.2.2.2.2.1
          (GenChain.Reachable.shrLoanRight w.1 (.normalise c hr w) v
            (Option.mem_def.mpr hslr))
          (GenChain.Fresh.of_sublist v.2.2.2.2.2.2 (Normalised.fresh w hf)) hwa
          (Value.WellFormed.shrLoan_iff.mp (v.2.2.2.1.down ▸ hwb))
          (MLt.of_card_le_of_descends_normalised
            (Nat.le_trans (m := (w.1).comp₁)
              (DerivSkel.card_le_card_of_subset v.2.2.2.2.2.2.subset)
              (GenChain.comp₁_le_of_nodes_subperm w.2.2.2.2.2.1))
            v.2.2.2.2.2.1 w.2.1)))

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
  | some v =>
      some (v.2.2.1
        (rec v.2.2.2.2.1
          (GenChain.Reachable.mutLoanDeadLeft w.1 (.normalise c hr w) v
            (Option.mem_def.mpr hmldl))
          (GenChain.Fresh.of_sublist v.2.2.2.2.2.2 (Normalised.fresh w hf))
          (Value.WellFormed.mutLoan_iff.mp (v.2.2.2.1.down ▸ hwa))
          hwb
          (MLt.of_card_le_of_descends_normalised
            (Nat.le_trans (m := (w.1).comp₁)
              (DerivSkel.card_le_card_of_subset v.2.2.2.2.2.2.subset)
              (GenChain.comp₁_le_of_nodes_subperm w.2.2.2.2.2.1))
            v.2.2.2.2.2.1 w.2.1)))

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
  | some v =>
      some (v.2.2.1
        (rec v.2.2.2.2.1
          (GenChain.Reachable.shrLoanDeadLeft w.1 (.normalise c hr w) v
            (Option.mem_def.mpr hsldl))
          (GenChain.Fresh.of_sublist v.2.2.2.2.2.2 (Normalised.fresh w hf))
          (Value.WellFormed.shrLoan_iff.mp (v.2.2.2.1.down ▸ hwa))
          hwb
          (MLt.of_card_le_of_descends_normalised
            (Nat.le_trans (m := (w.1).comp₁)
              (DerivSkel.card_le_card_of_subset v.2.2.2.2.2.2.subset)
              (GenChain.comp₁_le_of_nodes_subperm w.2.2.2.2.2.1))
            v.2.2.2.2.2.1 w.2.1)))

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
      exact match GenChain.mutLoanRightForgetOr?
          ⟨(c.comp₁, c.decl, c.mass), rec⟩ w.1 with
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
                      (GenChain.comp₁_le_of_nodes_subperm w.2.2.2.2.2.1))
                    hdesc w.2.1))
                hfa)
  | contravariant => exact none
  | invariant => exact none

/-- **The SCANNING transport for `Subtype-MutableLoan-Right` at `contravariant`**
    (D22-contra landing, Option A §434).  Identical to
    `GenChain.mutLoanRightForgetFrontWalk?` (`FrontWalk.lean`) except the `cons`
    `none` branch **recurses into the tail** instead of declining, so a
    `mutLoanRight` gate behind a comparison (depth ≥ 2 — the class the scanning
    view `GenChain.asMutLoanRightFirstScan?` claims) is still reached.  ⚠ It keeps
    `GenChain.forgetFrontWalkOr?` at the gate — **not** the raw `forgetBack
    t.reverse` of `GenChain.mutLoanRightForgetFront?` — so it is total under
    `Coverage.ForgetBackTotalOn allBase` on *every* chain (element-wise walk over
    all-`base` singletons), which is what lets the contravariant residual close at
    parity with the covariant side (same `hT`), rather than under a stronger
    tail-all-`base` condition.  Lives here (owned) rather than in `FrontWalk.lean`
    to respect lane ownership. -/
noncomputable def GenChain.mutLoanRightForgetFrontScanWalk? {D : DeclCtx}
    {Δ : TyVarCtx} {Γ : LftCtx} (gc : FrozenGC D Δ) :
    {a b : Value} → (c : GenChain D Δ Γ .contravariant a b) →
    Option (ForgettableT D Δ Γ true b)
  | _, _, .single g =>
      match g.asMutLoanRightFirst? with
      | none => none
      | some w => some w.2.2.2.2.1
  | _, _, .cons g t =>
      match g.asMutLoanRightFirst? with
      | none => GenChain.mutLoanRightForgetFrontScanWalk? gc t
      | some w => GenChain.forgetFrontWalkOr? gc t w.2.2.2.2.1

/-- **`Subtype-MutableLoan-Right` at `contravariant`** (§69.6 — residue R1).

    A contravariant chain `a → b` denotes `b ≤ a`, so the rule that concludes the
    composite is the one the chain's **first** element applies and
    `a = &mut^α τ'`.  `GenChain.asMutLoanRightFirst?` reads it there and returns
    the child chain **already reversed and already transported to `Γ.kill α`**:
    the tail runs `m → b` at `contravariant`, i.e. denotes `b ≤ … ≤ m`, and
    `GenChain.reverseAux` folds it in front of the rule's own premise `m → τ'` to
    give a *covariant* chain `b → τ'`.  That accumulator reversal is the `snoc`
    the development does not have, and it is why no new chain constructor was
    needed.

    `GenChain.mutLoanRightForgetFront?` moves the rule's `ForgettableT` premise
    from `m` to `b` through `forgetBack` on `t.reverse` — the same covariant `F`
    machinery `composeForgetGateContra` reuses.

    Like `composeMutLoanRight` this **does** recurse, so it carries a `Reachable`
    obligation (`GenChain.Reachable.mutLoanRightFront`) and a `decreasing_by`
    goal.  `contravariant` only. -/
noncomputable def composeMutLoanRightContra {D : DeclCtx} {Δ : TyVarCtx}
    {Γ : LftCtx} {p : Variance} {a b : Value} (hwa : a.WellFormed D Δ)
    (hwb : b.WellFormed D Δ) (c : GenChain D Δ Γ p a b) (hr : c.Reachable)
    (hf : c.Fresh) (w : Normalised c)
    (rec : ComposeRec D Δ (c.comp₁, c.decl, c.mass)) :
    Option (SubtypeVT D Δ Γ p a b) := by
  cases p with
  | covariant => exact none
  | contravariant =>
      exact match GenChain.mutLoanRightForgetFrontScanWalk?
          ⟨(c.comp₁, c.decl, c.mass), rec⟩ w.1 with
        | none => none
        | some hfb =>
          match hmlr : GenChain.asMutLoanRightFirstScan? w.1 with
          | none => none
          | some v => by
              have hrc' : (v.2.2.2.2.1).Reachable :=
                GenChain.Reachable.mutLoanRightFront w.1 (.normalise c hr w) v
                  (Option.mem_def.mpr hmlr)
              obtain ⟨α, τ', build, ha, c', hdesc, hnodes⟩ := v
              exact some (build
                (rec c' hrc'
                  (GenChain.Fresh.of_subperm hnodes (Normalised.fresh w hf))
                  hwb
                  (Value.WellFormed.mutLoan_iff.mp (ha.down ▸ hwa))
                  (MLt.of_card_le_of_descends_normalised
                    (Nat.le_trans (m := (w.1).comp₁)
                      (DerivSkel.card_le_card_of_subset hnodes.subset)
                      (GenChain.comp₁_le_of_nodes_subperm w.2.2.2.2.2.1))
                    hdesc w.2.1))
                hfb)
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
    (c : GenChain D Δ Γ p a b) (w : Normalised c)
    (rec : ComposeRec D Δ (c.comp₁, c.decl, c.mass)) :
    Option (SubtypeVT D Δ Γ p a b) := by
  cases p with
  | covariant =>
      exact match GenChain.forgetGateBackOr? hD ⟨(c.comp₁, c.decl, c.mass), rec⟩
          w.1 hwa with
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
    (hwb : b.WellFormed D Δ) (c : GenChain D Δ Γ p a b) (w : Normalised c)
    (rec : ComposeRec D Δ (c.comp₁, c.decl, c.mass)) :
    Option (SubtypeVT D Δ Γ p a b) := by
  cases p with
  | covariant => exact none
  | contravariant =>
      exact match GenChain.forgetGateFrontWalk? hD ⟨(c.comp₁, c.decl, c.mass), rec⟩
          w.1 hwb with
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
    (c : GenChain D Δ Γ p a b) (w : Normalised c)
    (rec : ComposeRec D Δ (c.comp₁, c.decl, c.mass)) :
    Option (SubtypeVT D Δ Γ p a b) := by
  cases p with
  | covariant => exact none
  | contravariant => exact none
  | invariant =>
      exact match
          GenChain.forgetGateBack? hD ⟨(c.comp₁, c.decl, c.mass), rec⟩
            w.1.covHalf hwa,
          GenChain.forgetGateBack? hD ⟨(c.comp₁, c.decl, c.mass), rec⟩
            w.1.reverse.covHalf hwb with
        | some v, some v' =>
            some (.invariant (v.1 v.2 (Compat.refl rfl)).out_cov
              (v'.1 v'.2 (Compat.refl rfl)).out_cov)
        | _, _ => none

/-- **`Subtype-MutableLoan-Right` at `invariant` (Lane C, H4).**  The mixed
    invariant shape `⊥ Y → &mut(⊥ Y)` (`mutLoanRight` half + forget-gate half) is
    read by no covariant/contravariant gate arm.  This arm glues the two covariant
    halves of the STRUCTURAL split `InvSplit.covHalfS`:

    * the `a→b` half is read by `GenChain.asMutLoanRight?` /
      `mutLoanRightForgetOr?` on `covHalfS w.1` and **recurses** into the loan
      child (like `composeMutLoanRight`) — its `Reachable` obligation is the new
      `GenChain.Reachable.covHalfMutLoanRight` constructor, and its `decreasing_by`
      is discharged INLINE from `InvSplit.covHalfS_{nodes,decl,mass}` + the child's
      `Descends` (`npromoAt`-free — see `InvGatedProbe.q5_decreasing`);
    * the `b→a` half is the forget-gate reading of `w.1.reverse.covHalf`, exactly
      as `composeForgetGateInv` (no recursion).

    ⚠ The `a→b` half MUST read `InvSplit.covHalfS` (structural), NOT
    `GenChain.covHalf` (denote): only the structural split has the measure bounds
    the recursion needs.  `invariant` only. -/
noncomputable def composeMutLoanRightInv {D : DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx}
    {p : Variance} {a b : Value} (hD : D.WellFormed) (hwa : a.WellFormed D Δ)
    (hwb : b.WellFormed D Δ) (c : GenChain D Δ Γ p a b) (hr : c.Reachable)
    (hf : c.Fresh) (w : Normalised c)
    (rec : ComposeRec D Δ (c.comp₁, c.decl, c.mass)) :
    Option (SubtypeVT D Δ Γ p a b) := by
  cases p with
  | covariant => exact none
  | contravariant => exact none
  | invariant =>
      exact match GenChain.forgetGateBack? hD ⟨(c.comp₁, c.decl, c.mass), rec⟩
          w.1.reverse.covHalf hwb with
        | none => none
        | some v' =>
          match GenChain.mutLoanRightForgetOr? ⟨(c.comp₁, c.decl, c.mass), rec⟩
              (InvSplit.GenChain.covHalfS w.1) with
          | none => none
          | some hfa =>
            match hmlr : GenChain.asMutLoanRight? (InvSplit.GenChain.covHalfS w.1) with
            | none => none
            | some vmlr => by
                have hrc' : (vmlr.2.2.2.2.1).Reachable :=
                  GenChain.Reachable.covHalfMutLoanRight w.1 (.normalise c hr w) vmlr
                    (Option.mem_def.mpr hmlr)
                obtain ⟨α, τ', build, hb, c', hdesc, hnodes⟩ := vmlr
                have hcard : c'.comp₁ ≤ c.comp₁ :=
                  Nat.le_trans (DerivSkel.card_le_card_of_subset hnodes.subset)
                    (Nat.le_trans (DerivSkel.card_le_card_of_subset
                        (InvSplit.GenChain.covHalfS_nodes w.1).subset)
                      (GenChain.comp₁_le_of_nodes_subperm w.2.2.2.2.2.1))
                have hdecl := InvSplit.GenChain.covHalfS_decl w.1
                have hmass := InvSplit.GenChain.covHalfS_mass w.1
                have hmle := w.2.1
                have hmlt : MLt (c'.comp₁, c'.decl, c'.mass) (c.comp₁, c.decl, c.mass) := by
                  simp only [Descends, GenChain.measure] at hdesc
                  simp only [MLe, GenChain.measure] at hmle
                  simp only [MLt]
                  omega
                exact some (.invariant
                  (build (rec c' hrc'
                    (GenChain.Fresh.of_sublist
                      (hnodes.trans (InvSplit.GenChain.covHalfS_nodes w.1))
                      (Normalised.fresh w hf))
                    hwa
                    (Value.WellFormed.mutLoan_iff.mp (hb.down ▸ hwb))
                    hmlt) hfa).out_cov
                  (v'.1 v'.2 (Compat.refl rfl)).out_cov)

/-- **The segment-scanning local-rewrite case (§61.4, generalised in §62).**
    Every other loan case reads an *end* of the chain; this one **scans** it, and
    fires on the first adjacent pair that admits a local rewrite — a pair of
    derivations with the same endpoints, no more unfolding nodes and strictly
    smaller total size (`Gen.pairStep?` / `GenChain.asLoanCancel?`).

    Four rewrites, plus the three shared-loan mirrors of the first three
    (`Step/Loans.lean`):

    * an introduction followed by the matching elimination — the §61.4
      *cancellation*, which is replaced by the two premises;
    * an introduction followed by a loan-to-loan **comparison** — the
      introduction commutes one place to the right;
    * a comparison followed by an elimination — the elimination commutes one
      place to the left, at the outer lifetime, which `LftDead.leDead` supplies;
    * `Subtype-MutableLoan-Right` followed by the matching elimination — the
      gated premise comes back from `Γ.kill α` to `Γ` by `Ctx.Le.kill_dead`, and
      the forgettability premise is discarded.

    The last three are commuting conversions, and iterating them is what closes
    the **family** rather than one member of it: an introduction is driven to the
    chain's last element, where `asMutLoanSame?` fires; an elimination to its
    first, where `asMutLoanDeadLeft?` fires; and the cancellation fires when the
    two meet.  `Scratch/LoanGap.lean` machine-checks both ends of that story:
    `the_gap` (the cancellation shape) and `the_second_gap` (the commuting shape
    §61.5 left open), on each of which every *other* view answers `none`.

    Exactly one recursive call, on a chain with the **same endpoints and the same
    context** — the only descent of which that is true.  It is ordered because a
    local rewrite shrinks the pair's total mass strictly and can only shrink the
    node list, so `GenChain.asLoanCancel?` reports a plain `Descends`. -/
noncomputable def composeLoanCancel {D : DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx}
    {p : Variance} {a b : Value} (hwa : a.WellFormed D Δ)
    (hwb : b.WellFormed D Δ) (c : GenChain D Δ Γ p a b) (hr : c.Reachable)
    (hf : c.Fresh) (w : Normalised c)
    (rec : ComposeRec D Δ (c.comp₁, c.decl, c.mass)) :
    Option (SubtypeVT D Δ Γ p a b) :=
  match hlc : GenChain.asLoanCancelBlk? w.1 with
  | none => none
  | some v =>
      some (rec v.1
        (GenChain.Reachable.loanCancelBlk w.1 (.normalise c hr w) v
          (Option.mem_def.mpr hlc))
        (GenChain.Fresh.of_sublist v.2.2 (Normalised.fresh w hf)) hwa hwb
        (MLt.of_card_le_of_descends_normalised
          (Nat.le_trans (m := (w.1).comp₁)
            (DerivSkel.card_le_card_of_subset v.2.2.subset)
            (GenChain.comp₁_le_of_nodes_subperm w.2.2.2.2.2.1))
          v.2.1 w.2.1))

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
    Since §60 a **`Subtype-Adt` `base` element also has a field view**
    (`Gen.adtBlockFields?`): it gives birth to blocks over the declared field
    types, exactly as `Gen.adtAdtFields` does for a `subst` over a folded ADT.
    So the shape §56.3 recorded — a field chain holding a `Subtype-Adt` element,
    whose view was `none` — now reaches `composeField`'s guard rather than this
    fallback, and closes there whenever some element consumes, whenever the
    chain is all-`base`-at-an-accepted-rule, or whenever it is cons-shaped with a
    block over a constructor-valued declared type.

    Since §62 the **sixteenth** case is a *segment scan* rather than a single
    middle-pair view (`composeLoanCancel` / `GenChain.asLoanCancel?`): it fires on
    the first adjacent pair admitting a local rewrite, and its two commuting
    conversions drive a loan introduction to the chain's last element and a loan
    elimination to its first, where the end-reading views already fire.  That
    closes the **whole** mutable- and shared-loan middle-rule family, of which
    §61.4 had closed one member; `Scratch/LoanGap.lean` machine-checks the two
    smallest instances.  It also absorbs one forget-back-gated shape without
    calling `forgetBack`: `Subtype-MutableLoan-Right` immediately followed by the
    elimination of the loan it created.

    What is left in it is: a chain whose normalised form matches none of the
    sixteen views at all; a field-descendable chain that consumes nothing **and**
    holds a *promotion* block (`Gen.adtAdtFields`, or the `Subtype-Adt` arm),
    where `comp₁` provably does not move and the tail rises — §78's wall,
    machine-checked in `Scratch/FieldBlockWall.lean`, and unreachable through
    `composeField` because such a chain has folded ADT endpoints on both sides
    and so belongs to `composeAdt`, which is tried first;
    `Subtype-MutableLoan-Right` in the middle followed by anything other than the
    matching elimination, whose premise lives at `Γ.kill α` and cannot be brought
    back; the **`invariant`** instance of the borrow mirror (§63.4); and a gated
    rule whose `forgetBack` transport cannot cross some element of the chain (a
    mutable borrow, a constructor value, a type variable, a dead-left loan peel,
    or a folded ADT that `forgetAdt` declines — `Forgettable-Struct` or an
    invariant selected type argument; since the `F` measure's own migration to
    `ForgetState.comp₁` it no longer declines an argument chain for raising
    `npromoAt`).

    Since §63 **two** rows came out.  The **borrow mirror** of the loan family —
    `Subtype-MutableBorrow-Dead-Right` or `-SharedBorrow-Dead-Right` in the
    middle, followed by the matching congruence — is absorbed by
    `composeLoanCancel`, at `covariant` and `contravariant`: it is a
    *contraction* (`Gen.pairContract?`), collapsing the pair to one element, not
    a rewrite, because the composite gate carries the same forgettability premise
    and so the pair's total `size` cannot drop under any replacement *pair*.  And
    a field chain whose `AdtBlockOk` cannot be certified is no longer a case at
    all: `AdtBlockOk` **is** endpoint well-formedness plus an in-range
    constructor index, and `Gen.wellFormed_iff` / `GenChain.wellFormed_iff`
    recover the former from `hwa` alone — nothing needed threading.

    ⚠ On the **mutable-loan fragment** the fallback is now provably unreachable:
    `GenChain.mutLoanFragment_covered` (`Step/Loans.lean`) shows that on a chain
    every element of which is a covariant `base` at `Subtype-MutableLoan`,
    `-MutableLoan-Same` or `-MutableLoan-Dead-Left`, one of `composeMutLoan`,
    `composeMutLoanSame`, `composeMutLoanDeadLeft`, `composeLoanCancel` fires.
    That is the development's first coverage theorem; see §63.10 of
    `reports/report-nodes-gate-agent.md` for what a *global* one still needs. -/
noncomputable def composeFuel (n₁ n₂ n₃ : Nat) {D : DeclCtx} {Δ : TyVarCtx}
    {Γ : LftCtx} {p : Variance} {a b : Value} (hD : D.WellFormed)
    (hwa : a.WellFormed D Δ) (hwb : b.WellFormed D Δ)
    (c : GenChain D Δ Γ p a b) (hr : c.Reachable) (hf : c.Fresh)
    (h₁ : c.comp₁ ≤ n₁) (h₂ : c.decl ≤ n₂)
    (h₃ : c.mass ≤ n₃) :
    SubtypeVT D Δ Γ p a b :=
  match GenChain.normaliseFullFlip (c.decl + 1) c (Nat.lt_succ_self _) with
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
      match composeMutLoanRightContra hwa hwb c hr hf w
          (fun c' hr' hf' hwa' hwb' hlt =>
            composeFuel c'.comp₁ c'.decl c'.mass
              hD hwa' hwb' c' hr' hf'
              (Nat.le_refl _) (Nat.le_refl _) (Nat.le_refl _)) with
      | some r => r
      | none =>
      match composeForgetGate hD hwa c w
          (fun c' hr' hf' hwa' hwb' hlt =>
            composeFuel c'.comp₁ c'.decl c'.mass
              hD hwa' hwb' c' hr' hf'
              (Nat.le_refl _) (Nat.le_refl _) (Nat.le_refl _)) with
      | some r => r
      | none =>
      match composeForgetGateContra hD hwb c w
          (fun c' hr' hf' hwa' hwb' hlt =>
            composeFuel c'.comp₁ c'.decl c'.mass
              hD hwa' hwb' c' hr' hf'
              (Nat.le_refl _) (Nat.le_refl _) (Nat.le_refl _)) with
      | some r => r
      | none =>
      match composeForgetGateInv hD hwa hwb c w
          (fun c' hr' hf' hwa' hwb' hlt =>
            composeFuel c'.comp₁ c'.decl c'.mass
              hD hwa' hwb' c' hr' hf'
              (Nat.le_refl _) (Nat.le_refl _) (Nat.le_refl _)) with
      | some r => r
      | none =>
      match composeMutLoanRightInv hD hwa hwb c hr hf w
          (fun c' hr' hf' hwa' hwb' hlt =>
            composeFuel c'.comp₁ c'.decl c'.mass
              hD hwa' hwb' c' hr' hf'
              (Nat.le_refl _) (Nat.le_refl _) (Nat.le_refl _)) with
      | some r => r
      | none =>
      match composeLoanCancel hwa hwb c hr hf w
          (fun c' hr' hf' hwa' hwb' hlt =>
            composeFuel c'.comp₁ c'.decl c'.mass
              hD hwa' hwb' c' hr' hf'
              (Nat.le_refl _) (Nat.le_refl _) (Nat.le_refl _)) with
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

/-! ## The three facts §6 of `reports/report-fieldblock-assessment.md` left argued

The `Gen.fieldBlock` wiring rests on three claims that report records as
*argued, not machine-checked*:

1. **element-table completeness** — every non-consuming `asAdtField?`-able
   element has the same value shape on both sides;
2. **the gluing induction** — a `.cons`-ended non-consuming chain is all
   cons-shaped;
3. **`Gen.declSub`'s uninhabitedness** — the only shape-bridging row has no
   creation site.

They are proved below, in the form Lean can state.  (1) is
`Gen.asAdtField?_shape_eq_or_bridging`, (2) is
`GenChain.asAdtField?_allConsEnds_of_noBridging`, and (3) is
`GenChain.asAdtField?_noDeclSub` together with `GenChain.entry_noDeclSub`: Lean
cannot quantify over "the source tree", but it *can* say that the entry holds no
`declSub` and that the field descent never creates one, which is the whole
content of the grep. -/

/-- **The two *unfolding* rules** — the two that consume, and the only two
    `SubtypeT` rules whose two endpoints have different shapes while still
    presenting fields. -/
def SubtypeT.IsUnfold {D : DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx} {a b : Value} :
    SubtypeT D Δ Γ a b → Prop
  | .consAdt _ _ _ _ _ _ _ _ => True
  | .adtStruct _ _ _ _ _ _ _ _ => True
  | _ => False

/-- The same, at a variance. -/
def SubtypeVT.IsUnfold {D : DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx} {p : Variance}
    {a b : Value} : SubtypeVT D Δ Γ p a b → Prop
  | .covariant h => h.IsUnfold
  | .contravariant h => h.IsUnfold
  | .invariant h h' => h.IsUnfold ∨ h'.IsUnfold

/-- **A *bridging* element**: one that may relate a constructor value to a folded
    ADT.  Exactly the last row of §3's table (`Gen.declSub`) plus the two
    unfolding `base` rows — and the latter two *consume*, which is what
    `composeField`'s left disjunct pays with. -/
def Gen.Bridging {D : DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx} {p : Variance}
    {a b : Value} : Gen D Δ Γ p a b → Prop
  | .base h => h.IsUnfold
  | .subst _ _ _ _ _ _ _ _ _ _ _ _ _ => False
  | .declSub _ _ _ _ _ _ _ _ _ _ _ _ _ => True
  | .flip g => g.Bridging
  | .both g g' => g.Bridging ∨ g'.Bridging

/-- **Fact 1, at the `SubtypeT` level.**  `SubtypeT.adtFields?` accepts exactly
    `Subtype-Cons`, `Subtype-Cons-Adt` and `Subtype-Adt-Struct`; the first has a
    constructor value on both sides and the other two are the unfolding rules. -/
theorem SubtypeT.adtFields?_shape_eq_or_isUnfold {D : DeclCtx} {Δ : TyVarCtx}
    {Γ : LftCtx} {a b : Value} (h : SubtypeT D Δ Γ a b)
    (hs : (h.adtFields?).isSome = true) : (a.IsCons ↔ b.IsCons) ∨ h.IsUnfold := by
  cases h with
  | cons hv hv' _ _ _ =>
      refine Or.inl ?_
      subst hv; subst hv'
      simp [Value.IsCons]
  | consAdt _ _ _ _ _ _ _ _ => exact Or.inr trivial
  | adtStruct _ _ _ _ _ _ _ _ => exact Or.inr trivial
  | adt hv hv' _ _ _ _ =>
      refine Or.inl ?_
      subst hv; subst hv'
      simp [Value.IsCons]
  | refl _ => exact absurd hs (by simp [SubtypeT.adtFields?])
  | mutBorrow _ _ _ _ _ => exact absurd hs (by simp [SubtypeT.adtFields?])
  | shrBorrow _ _ _ _ => exact absurd hs (by simp [SubtypeT.adtFields?])
  | mutLoan _ _ _ _ => exact absurd hs (by simp [SubtypeT.adtFields?])
  | shrLoan _ _ _ _ => exact absurd hs (by simp [SubtypeT.adtFields?])
  | box _ _ _ => exact absurd hs (by simp [SubtypeT.adtFields?])
  | tuple _ _ _ _ => exact absurd hs (by simp [SubtypeT.adtFields?])
  | bot _ _ _ _ => exact absurd hs (by simp [SubtypeT.adtFields?])
  | mutBorrowDeadRight _ _ _ _ _ => exact absurd hs (by simp [SubtypeT.adtFields?])
  | shrBorrowDeadRight _ _ _ _ => exact absurd hs (by simp [SubtypeT.adtFields?])
  | mutLoanDeadLeft _ _ _ _ => exact absurd hs (by simp [SubtypeT.adtFields?])
  | shrLoanDeadLeft _ _ _ _ => exact absurd hs (by simp [SubtypeT.adtFields?])
  | mutLoanRight _ _ _ _ => exact absurd hs (by simp [SubtypeT.adtFields?])
  | mutLoanSame _ _ _ => exact absurd hs (by simp [SubtypeT.adtFields?])
  | shrLoanRight _ _ _ => exact absurd hs (by simp [SubtypeT.adtFields?])

/-- **Fact 1, at a variance.** -/
theorem SubtypeVT.adtFields?_shape_eq_or_isUnfold {D : DeclCtx} {Δ : TyVarCtx}
    {Γ : LftCtx} {p : Variance} {a b : Value} (h : SubtypeVT D Δ Γ p a b)
    (hs : (h.adtFields?).isSome = true) :
    (a.IsCons ↔ b.IsCons) ∨ h.IsUnfold := by
  cases h with
  | covariant h₀ =>
      have hs₀ : (h₀.adtFields?).isSome = true := by
        cases hh : h₀.adtFields? with
        | none => rw [show SubtypeVT.adtFields? (SubtypeVT.covariant h₀) = none by
              simp only [SubtypeVT.adtFields?, hh]] at hs; simp at hs
        | some _ => rfl
      exact SubtypeT.adtFields?_shape_eq_or_isUnfold h₀ hs₀
  | contravariant h₀ =>
      have hs₀ : (h₀.adtFields?).isSome = true := by
        cases hh : h₀.adtFields? with
        | none =>
            rw [show SubtypeVT.adtFields? (SubtypeVT.contravariant h₀) = none by
              simp only [SubtypeVT.adtFields?, hh]] at hs; simp at hs
        | some _ => rfl
      rcases SubtypeT.adtFields?_shape_eq_or_isUnfold h₀ hs₀ with h | h
      · exact Or.inl h.symm
      · exact Or.inr h
  | invariant h₀ h₁ =>
      have hs₀ : (h₀.adtFields?).isSome = true := by
        cases hh : h₀.adtFields? with
        | none =>
            rw [show SubtypeVT.adtFields? (SubtypeVT.invariant h₀ h₁) = none by
              simp only [SubtypeVT.adtFields?, hh]] at hs; simp at hs
        | some _ => rfl
      rcases SubtypeT.adtFields?_shape_eq_or_isUnfold h₀ hs₀ with h | h
      · exact Or.inl h
      · exact Or.inr (Or.inl h)

/-- **Fact 1, at the block arm.**  The new `Subtype-Adt` row has a *folded* ADT on
    both sides, so it does not bridge.  The two `.adt` facts are **carried** by
    `Gen.adtBlockFields?` rather than recovered from it: the element-level
    dispatch has no equation lemmas, and this is the fifth place in the
    development where carrying beats unfolding. -/
theorem Gen.adtBlockFields?_shape_eq {D : DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx}
    {p : Variance} {a b : Value} (ctor : Nat) (h : SubtypeVT D Δ Γ p a b)
    (hs : ((Gen.adtBlockFields? ctor h).map (·.1)).isSome = true) :
    a.IsCons ↔ b.IsCons := by
  cases hh : Gen.adtBlockFields? ctor h with
  | none => rw [hh] at hs; simp at hs
  | some v =>
      obtain ⟨⟨T, βs, σs, ha⟩, ⟨T', βs', σs', hb⟩⟩ := v.2
      subst ha; subst hb
      simp [Value.IsCons]

/-- A block over a **constructor-valued** declared type has `.cons` endpoints. -/
theorem Value.substDecl_cons_isCons (T_d : TypeDecl) (U : String) (m : Nat)
    (βs : List (Option Lifetime)) (σs υs : List Value)
    (αs : List (Option Lifetime)) (τs : List Value) :
    ((Value.cons U m βs σs υs).substDecl T_d αs τs).IsCons := by
  rw [Value.substDecl]; exact True.intro

/-- A block over a **folded** declared type never has a `.cons` endpoint. -/
theorem Value.substDecl_adt_not_isCons (T_d : TypeDecl) (U : String)
    (βs : List (Option Lifetime)) (σs : List Value)
    (αs : List (Option Lifetime)) (τs : List Value) :
    ¬ ((Value.adt U βs σs).substDecl T_d αs τs).IsCons := by
  rw [Value.substDecl]; exact id

/-- **Fact 1 — element-table completeness.**  Every element with a field view
    either has the same `.cons`-ness on both sides, or is a bridging element: a
    `base` at one of the two unfolding rules (which *consume*, so
    `composeField`'s left disjunct pays), or one holding a `Gen.declSub`.

    This is §3's table, stated and proved rather than read off the dispatch. -/
theorem Gen.asAdtField?_shape_eq_or_bridging {D : DeclCtx} {Δ : TyVarCtx}
    {Γ : LftCtx} (hD : D.WellFormed) (ctor : Nat) {p : Variance} {a b : Value}
    (g : Gen D Δ Γ p a b) (hs : (g.asAdtField? hD ctor).isSome = true) :
    (a.IsCons ↔ b.IsCons) ∨ g.Bridging := by
  induction g with
  | base h =>
      have hbase : Gen.asAdtField? hD ctor (Gen.base h) =
          Gen.baseAdtFields? ctor h := rfl
      rw [hbase] at hs
      simp only [Gen.baseAdtFields?] at hs
      split at hs
      · exact Or.inl (Gen.adtBlockFields?_shape_eq ctor h hs)

      · rename_i v hh
        have hs₀ : (h.adtFields?).isSome = true := by rw [hh]; rfl
        exact SubtypeVT.adtFields?_shape_eq_or_isUnfold h hs₀
  | subst T_d σ αs αs' τs τs' hv hwf har hα hτsh hok ps =>
      cases σ with
      | cons U m βs σs υs =>
          exact Or.inl (iff_of_true (Value.substDecl_cons_isCons _ _ _ _ _ _ _ _)
            (Value.substDecl_cons_isCons _ _ _ _ _ _ _ _))
      | adt U βs σs =>
          exact Or.inl (iff_of_false
            (Value.substDecl_adt_not_isCons _ _ _ _ _ _)
            (Value.substDecl_adt_not_isCons _ _ _ _ _ _))
      | lit l =>
          rw [show Gen.asAdtField? hD ctor
            (Gen.subst T_d (.lit l) αs αs' τs τs' hv hwf har hα hτsh hok ps)
              = none from rfl] at hs
          simp at hs
      | var n =>
          rw [show Gen.asAdtField? hD ctor
            (Gen.subst T_d (.var n) αs αs' τs τs' hv hwf har hα hτsh hok ps)
              = none from rfl] at hs
          simp at hs
      | tuple σs =>
          rw [show Gen.asAdtField? hD ctor
            (Gen.subst T_d (.tuple σs) αs αs' τs τs' hv hwf har hα hτsh hok ps)
              = none from rfl] at hs
          simp at hs
      | mutBorrow α σp σc =>
          rw [show Gen.asAdtField? hD ctor
            (Gen.subst T_d (.mutBorrow α σp σc) αs αs' τs τs' hv hwf har hα hτsh
              hok ps) = none from rfl] at hs
          simp at hs
      | shrBorrow α σ₀ =>
          rw [show Gen.asAdtField? hD ctor
            (Gen.subst T_d (.shrBorrow α σ₀) αs αs' τs τs' hv hwf har hα hτsh
              hok ps) = none from rfl] at hs
          simp at hs
      | mutLoan α σ₀ =>
          rw [show Gen.asAdtField? hD ctor
            (Gen.subst T_d (.mutLoan α σ₀) αs αs' τs τs' hv hwf har hα hτsh
              hok ps) = none from rfl] at hs
          simp at hs
      | shrLoan α σ₀ =>
          rw [show Gen.asAdtField? hD ctor
            (Gen.subst T_d (.shrLoan α σ₀) αs αs' τs τs' hv hwf har hα hτsh
              hok ps) = none from rfl] at hs
          simp at hs
      | box σ₀ =>
          rw [show Gen.asAdtField? hD ctor
            (Gen.subst T_d (.box σ₀) αs αs' τs τs' hv hwf har hα hτsh hok ps)
              = none from rfl] at hs
          simp at hs
      | bot σ₀ =>
          rw [show Gen.asAdtField? hD ctor
            (Gen.subst T_d (.bot σ₀) αs αs' τs τs' hv hwf har hα hτsh hok ps)
              = none from rfl] at hs
          simp at hs
  | declSub _ _ _ _ _ _ _ _ _ _ _ _ _ => exact Or.inr trivial
  | flip g ih =>
      have he : Gen.asAdtField? hD ctor (Gen.flip g) =
          (Gen.asAdtField? hD ctor g).map AdtFieldsG.flip := rfl
      rw [he] at hs
      have hg : (Gen.asAdtField? hD ctor g).isSome = true := by
        cases hh : Gen.asAdtField? hD ctor g with
        | none =>
            rw [hh, Option.map_none] at hs
            exact Bool.noConfusion hs
        | some _ => rfl
      rcases ih hg with h | h
      · exact Or.inl h.symm
      · exact Or.inr h
  | both g g' ih ih' =>
      have he : Gen.asAdtField? hD ctor (Gen.both g g') =
          match Gen.asAdtField? hD ctor g, Gen.asAdtField? hD ctor g' with
          | some w, some v => some (AdtFieldsG.both w v)
          | _, _ => none := rfl
      rw [he] at hs
      have hg : (Gen.asAdtField? hD ctor g).isSome = true := by
        cases hh : Gen.asAdtField? hD ctor g with
        | none => rw [hh] at hs; simp at hs
        | some _ => rfl
      rcases ih hg with h | h
      · exact Or.inl h
      · exact Or.inr (Or.inl h)

/-- **No element of the chain bridges the two shapes.** -/
def GenChain.NoBridging {D : DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx}
    {p : Variance} : {a b : Value} → GenChain D Δ Γ p a b → Prop
  | _, _, .single g => ¬ g.Bridging
  | _, _, .cons g c => ¬ g.Bridging ∧ GenChain.NoBridging c

/-- **Every element of the chain has constructor values at both ends.** -/
def GenChain.AllConsEnds {D : DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx}
    {p : Variance} : {a b : Value} → GenChain D Δ Γ p a b → Prop
  | a, b, .single _ => a.IsCons ∧ b.IsCons
  | a, _, .cons _ c => a.IsCons ∧ GenChain.AllConsEnds c

/-- **Fact 2 — the gluing induction.**  Adjacent elements share the value between
    them, so shape-homogeneity of each row (Fact 1) forces homogeneity of the
    whole chain: a field-descendable chain with no bridging element and a `.cons`
    left endpoint is **all cons-shaped**.

    This is the step §6 of the assessment calls "straightforward structural
    induction on `GenChain`; not written". -/
theorem GenChain.asAdtField?_allConsEnds_of_noBridging {D : DeclCtx}
    {Δ : TyVarCtx} {Γ : LftCtx} (hD : D.WellFormed) (ctor : Nat)
    {p : Variance} :
    {a b : Value} → (c : GenChain D Δ Γ p a b) → c.NoBridging →
    (c.asAdtField? hD ctor).isSome = true → a.IsCons → c.AllConsEnds
  | a, b, .single g, hnb, hs, ha => by
      have hg : (g.asAdtField? hD ctor).isSome = true := by
        cases hh : g.asAdtField? hD ctor with
        | none =>
            rw [show GenChain.asAdtField? hD ctor (GenChain.single g) = none by
              simp only [GenChain.asAdtField?, hh]] at hs
            exact Bool.noConfusion hs
        | some _ => rfl
      rcases Gen.asAdtField?_shape_eq_or_bridging hD ctor g hg with hiff | hbr
      · exact ⟨ha, hiff.mp ha⟩
      · exact absurd hbr hnb
  | a, b, .cons g c, hnb, hs, ha => by
      have hg : (g.asAdtField? hD ctor).isSome = true := by
        cases hh : g.asAdtField? hD ctor with
        | none =>
            rw [show GenChain.asAdtField? hD ctor (GenChain.cons g c) = none by
              simp only [GenChain.asAdtField?, hh]] at hs
            exact Bool.noConfusion hs
        | some _ => rfl
      have hc : (GenChain.asAdtField? hD ctor c).isSome = true := by
        cases hh : GenChain.asAdtField? hD ctor c with
        | none =>
            cases hh' : g.asAdtField? hD ctor with
            | none => rw [hh'] at hg; exact Bool.noConfusion hg
            | some wg =>
                rw [show GenChain.asAdtField? hD ctor (GenChain.cons g c) = none by
                  simp only [GenChain.asAdtField?, hh, hh']] at hs
                exact Bool.noConfusion hs
        | some _ => rfl
      rcases Gen.asAdtField?_shape_eq_or_bridging hD ctor g hg with hiff | hbr
      · exact ⟨ha, GenChain.asAdtField?_allConsEnds_of_noBridging hD ctor c
          hnb.2 hc (hiff.mp ha)⟩
      · exact absurd hbr hnb.1

/-! ### Fact 3 — `Gen.declSub`

Lean cannot state "the constructor has no creation site": that is a property of
the *source tree*, not of the theory.  What it can state is the two halves that
carry the argument.

The first is already above: `Gen.Bridging` is *defined* as "a `base` at one of
the two unfolding rules, or an element holding a `Gen.declSub`", and Fact 1
proves that every other row has the same shape on both sides.  So `declSub` is
machine-checked to be the **only** non-consuming bridging row — the content of
§3's last table row.

The second is that the compose entry holds none, below.  The remaining half — no
call site anywhere creates one from nothing — stays a (re-run) exhaustive grep:
eight occurrences of the constructor, at `SubtypeTGen.lean:217` (`mono`),
`Step/Shapes.lean:277/678/688/697` (box/tuple), `Step/Adt.lean:421/1230`
(header/args) and `Step/Fields.lean` (`Gen.fieldDeclSub`), every one of which
*descends* an existing `declSub`. -/

/-- An element that holds no `Gen.declSub`. -/
def Gen.NoDeclSub {D : DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx} {p : Variance}
    {a b : Value} : Gen D Δ Γ p a b → Prop
  | .base _ => True
  | .subst _ _ _ _ _ _ _ _ _ _ _ _ _ => True
  | .declSub _ _ _ _ _ _ _ _ _ _ _ _ _ => False
  | .flip g => g.NoDeclSub
  | .both g g' => g.NoDeclSub ∧ g'.NoDeclSub

/-- A chain that holds no `Gen.declSub`. -/
def GenChain.NoDeclSub {D : DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx}
    {p : Variance} : {a b : Value} → GenChain D Δ Γ p a b → Prop
  | _, _, .single g => g.NoDeclSub
  | _, _, .cons g c => g.NoDeclSub ∧ GenChain.NoDeclSub c

/-- **The compose entry holds no `declSub`** — it is two `base` elements. -/
theorem GenChain.entry_noDeclSub {D : DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx}
    {a b c : Value} (h₀ : SubtypeVT D Δ Γ .covariant a b)
    (h₁ : SubtypeVT D Δ Γ .covariant b c) :
    (GenChain.cons (Gen.base h₀) (.single (Gen.base h₁))).NoDeclSub :=
  ⟨trivial, trivial⟩

/-- An element that holds a `base` at one of the two *unfolding* rules — the two
    that consume. -/
def Gen.HasUnfoldBase {D : DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx} {p : Variance}
    {a b : Value} : Gen D Δ Γ p a b → Prop
  | .base h => h.IsUnfold
  | .subst _ _ _ _ _ _ _ _ _ _ _ _ _ => False
  | .declSub _ _ _ _ _ _ _ _ _ _ _ _ _ => False
  | .flip g => g.HasUnfoldBase
  | .both g g' => g.HasUnfoldBase ∨ g'.HasUnfoldBase

/-- **A `declSub`-free element bridges only through an unfolding rule** — i.e.
    only when it *consumes*, which is what `composeField`'s left disjunct pays
    with.  Together with Fact 1 this is the precise sense in which the bridge is
    closed: `Gen.declSub` is the only row that could relate a constructor value
    to a folded ADT without paying, and a chain that holds none cannot. -/
theorem Gen.hasUnfoldBase_of_bridging_of_noDeclSub {D : DeclCtx} {Δ : TyVarCtx}
    {Γ : LftCtx} {p : Variance} {a b : Value} :
    (g : Gen D Δ Γ p a b) → g.NoDeclSub → g.Bridging → g.HasUnfoldBase
  | .base _, _, h => h
  | .subst _ _ _ _ _ _ _ _ _ _ _ _ _, _, h => h
  | .declSub _ _ _ _ _ _ _ _ _ _ _ _ _, hnd, _ => absurd hnd id
  | .flip g, hnd, h => Gen.hasUnfoldBase_of_bridging_of_noDeclSub g hnd h
  | .both g g', hnd, h => by
      rcases h with h | h
      · exact Or.inl (Gen.hasUnfoldBase_of_bridging_of_noDeclSub g hnd.1 h)
      · exact Or.inr (Gen.hasUnfoldBase_of_bridging_of_noDeclSub g' hnd.2 h)

/-! ## §END-READ SERVE — ⛔ SUPERSEDED BY R1 (an alternative route that was NOT taken)

  ⛔ **The programme this section was built for is dead.**  It was additive support for
  `Hendread` (`EndReadResidual`): a **new-named** covariant view
  `GenChain.asMutLoanSameEnd?` that reads a `mutLoanSame` introduction PAST a
  trailing mutable-loan block, so that `ViewFires`' 9th disjunct could be **repointed**
  to it to serve `endReadFires`.
  ⭐ **That repoint never happened and is no longer wanted.**  R1 took the other route
  and folded `GenChain.endReadArm?` into the *shipped* `GenChain.asMutLoanSame?`
  (`Step/Loans.lean`), so disjunct 9 serves the `[…, intro, block]` shape with no
  repoint at all, and `Hendread`/H7 is discharged by `EndReadReduce.endReadResidual`
  (with `EndReadReduce.endReadResidualNormal` behind it) — **not** by anything below.
  `Assembly.globalCoverageA` supplies that witness directly and no longer takes
  `Hendread` as a hypothesis.

  ⚠ Read what follows as *a construction that was superseded*, not as live support for
  H7.  It is kept because it still elaborates and because `Scratch/Route2Reach.lean`
  and `Scratch/EndElimServe.lean` still cite it; **nothing on the mainline path does.**

  ⛔⛔ **DO NOT DELETE THIS SECTION — "dead since R1" IS TRUE OF THE PATH, FALSE OF THE
  BUILD.**  It was proposed for removal as dead code; `laneA1` checked every consumer
  before touching anything and the removal would turn `lake build Scratch` **red**.
  `GenChain.asMutLoanSameEnd?` is not merely *cited* — it is **applied in proof terms**
  by `Scratch/EndReadServe.lean` (`asMutLoanSameEnd?_isSome_intro_block`,
  `asMutLoanSameEnd?_isSome_cons`, `asMutLoanSameEnd?_isSome_of_endReadFiresMLB`, which
  `simp only [GenChain.asMutLoanSameEnd?]` on this very definition), and it occurs in
  the *statements* of `Route2Reach.asMutLoanSameEnd?_isSome_of_endReadFires_normal` and
  of `EndElimServe`'s §T-series.  All three modules are imported by the `Scratch`
  aggregator, i.e. by half of the acceptance check.
  ⭐ The sentence above is right about the **mainline**: nothing that discharges the
  `composeFuel` fall-through reads this section.  ⚠ "Unused by the proof" and
  "unreachable in the build graph" are different properties, and only the first holds.
  Retiring it means retiring `EndReadServe` and `Route2Reach`'s §T-series with it — a
  three-module change, not a deletion.

  Placed here (upstream of `ViewFires` in `GlobalCoverage`, which reaches this file via
  `BlockAdjacency`) because at the time the shipped `GenChain.asMutLoanSame?` read only
  the LAST element and could not see the intro behind the block.  The certificate
  mirrors `Hole8.endRead_cert_of_introBlock` (§392); it is duplicated here rather than
  imported because `Hole8` is downstream.

  ⛔ RETIRED — "Shipped `asMutLoanSame?` is UNTOUCHED — every negative fact stays
  literally true."  R1 **did** touch it: the `cons` case gained a second alternative, so
  a `= none` fact about a two-element run now needs both premises of
  `GenChain.asMutLoanSame?_cons_single_eq_none`.  Do not rely on that sentence. -/

/-- The measure sum row of the end-read construction (`Descends.add`). -/
theorem GenChain.measureTableSum_endRead {D : DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx}
    {p : Variance} {a τ' τ'' m b : Value}
    (g : Gen D Δ Γ p a m) (blk : Gen D Δ Γ p m b)
    (g_prem : Gen D Δ Γ p a τ') (content_blk : Gen D Δ Γ p τ' τ'')
    (hbase : Descends g_prem.measure g.measure)
    (hcontent : Descends content_blk.measure blk.measure) :
    Descends (GenChain.cons g_prem (GenChain.single content_blk)).measure
             (GenChain.cons g (GenChain.single blk)).measure := by
  simp only [GenChain.measure_cons, GenChain.measure_single]
  exact Descends.add hbase hcontent

/-- The end-read certificate on a covariant `[intro, block]` pair — the payload the
    extended `GenChain.asMutLoanSameEnd?` returns.  Mirror of
    `Hole8.endRead_cert_of_introBlock`. -/
noncomputable def GenChain.endReadCert_introBlock {D : DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx}
    {a m b : Value} {α_g : Option Lifetime} {τg : Value}
    (g : Gen D Δ Γ .covariant a m) (g_prem : Gen D Δ Γ .covariant a τg)
    (hgm : m = .mutLoan α_g τg)
    (hg_desc : Descends g_prem.measure g.measure)
    (hg_nodes : g_prem.nodes.Sublist g.nodes)
    {α_b β : Option Lifetime} {τ τ' : Value}
    (blk : Gen D Δ Γ .covariant m b) (content : Gen D Δ Γ .covariant τ τ')
    (hbm : m = .mutLoan α_b τ) (hbb : b = .mutLoan β τ')
    (hb_desc : Descends content.measure blk.measure)
    (hb_nodes : content.nodes.Sublist blk.nodes) :
    ((β' : Option Lifetime) ×' (τ'' : Value) ×'
      ({x : Value} → SubtypeVT D Δ Γ .covariant x τ'' →
        SubtypeVT D Δ Γ .covariant x b) ×'
      PLift (b = .mutLoan β' τ'') ×'
      { c' : GenChain D Δ Γ .covariant a τ'' //
        Descends c'.measure (GenChain.cons g (GenChain.single blk)).measure ∧
        c'.nodes.Sublist (GenChain.cons g (GenChain.single blk)).nodes }) := by
  rw [hgm] at hbm
  injection hbm with _ hτ
  subst hτ
  refine ⟨β, τ', fun {x} hh =>
      (SubtypeVT.castEnds rfl hbb.symm
        (.covariant (.mutLoanSame rfl rfl hh.out_cov))).1,
    ⟨hbb⟩,
    GenChain.cons g_prem (GenChain.single content), ?_, ?_⟩
  · exact GenChain.measureTableSum_endRead g blk g_prem content hg_desc hb_desc
  · simp only [GenChain.nodes]
    exact append_sublist_append hg_nodes hb_nodes

/-- The end-read certificate, derived from the two SHIPPED view `isSome` facts.
    Mirror of `Hole8.endRead_of_views`. -/
noncomputable def GenChain.endReadOfViews {D : DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx}
    {a m b : Value}
    (g : Gen D Δ Γ .covariant a m) (blk : Gen D Δ Γ .covariant m b)
    (hg : g.asMutLoanSameLast?.isSome = true)
    (hbk : blk.asMutLoanBlk?.isSome = true) :
    ((β' : Option Lifetime) ×' (τ'' : Value) ×'
      ({x : Value} → SubtypeVT D Δ Γ .covariant x τ'' →
        SubtypeVT D Δ Γ .covariant x b) ×'
      PLift (b = .mutLoan β' τ'') ×'
      { c' : GenChain D Δ Γ .covariant a τ'' //
        Descends c'.measure (GenChain.cons g (GenChain.single blk)).measure ∧
        c'.nodes.Sublist (GenChain.cons g (GenChain.single blk)).nodes }) := by
  cases hgv : g.asMutLoanSameLast? with
  | none => rw [hgv] at hg; exact absurd hg (by simp)
  | some wg =>
    cases hbv : blk.asMutLoanBlk? with
    | none => rw [hbv] at hbk; exact absurd hbk (by simp)
    | some wb =>
      obtain ⟨_α_g, _τg, _fn_g, hgm, g_prem, hg_desc, hg_nodes⟩ := wg
      obtain ⟨_α_b, _τ, _β, _τ', hbm, hbb, _hlc, content, hb_desc, hb_nodes⟩ := wb
      exact GenChain.endReadCert_introBlock g g_prem hgm.down hg_desc hg_nodes
        blk content hbm.down hbb.down hb_desc hb_nodes

/-- **The extended covariant end-read view.**  Identical to `GenChain.asMutLoanSame?`
    except its `cons` `none`-branch, on a `[intro, block]` tail, reads the intro past
    the trailing mutable-loan block via `GenChain.endReadOfViews`.  Covariant-only:
    the end-read certificate is `Subtype-MutableLoan-Same`, which is covariant. -/
noncomputable def GenChain.asMutLoanSameEnd? {D : DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx} :
    {a b : Value} → (c : GenChain D Δ Γ .covariant a b) →
    Option ((α : Option Lifetime) ×' (τ' : Value) ×'
      ({x : Value} → SubtypeVT D Δ Γ .covariant x τ' → SubtypeVT D Δ Γ .covariant x b) ×'
      PLift (b = .mutLoan α τ') ×'
      { c' : GenChain D Δ Γ .covariant a τ' //
        Descends c'.measure c.measure ∧ c'.nodes.Sublist c.nodes })
  | _, _, .single g =>
      match g.asMutLoanSameLast? with
      | none => none
      | some w =>
          some ⟨w.1, w.2.1, w.2.2.1, w.2.2.2.1, .single w.2.2.2.2.1,
            w.2.2.2.2.2.1, w.2.2.2.2.2.2⟩
  | _, _, .cons g t =>
      match GenChain.asMutLoanSameEnd? t with
      | some w =>
          some ⟨w.1, w.2.1, w.2.2.1, w.2.2.2.1, .cons g w.2.2.2.2.1,
            Descends.consChain g w.2.2.2.2.2.1,
            by simp only [GenChain.nodes]
               exact append_sublist_append (List.Sublist.refl _) w.2.2.2.2.2.2⟩
      | none =>
          match t with
          | .single blk =>
              match hg : g.asMutLoanSameLast?, hb : blk.asMutLoanBlk? with
              | some _, some _ =>
                  some (GenChain.endReadOfViews g blk (by rw [hg]; rfl) (by rw [hb]; rfl))
              | _, _ => none
          | .cons _ _ => none

end BorrowCheck.BC
