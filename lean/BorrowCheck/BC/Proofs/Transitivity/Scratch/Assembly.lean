import BorrowCheck.BC.Proofs.Transitivity.Scratch.GlobalCoverage
import BorrowCheck.BC.Proofs.Transitivity.Scratch.HoleCompare
import BorrowCheck.BC.Proofs.Transitivity.Scratch.Hole6And10
import BorrowCheck.BC.Proofs.Transitivity.Scratch.HoleExcl
import BorrowCheck.BC.Proofs.Transitivity.Scratch.HoleField
import BorrowCheck.BC.Proofs.Transitivity.Scratch.IntroResidualD
import BorrowCheck.BC.Proofs.Transitivity.Scratch.HoleGateInv
import BorrowCheck.BC.Proofs.Transitivity.Scratch.Hole11Fuse
-- ⭐ R9/H7: supplies `EndReadReduce.endReadResidual`, which INHABITS
-- `EndReadResidual` outright, so `globalCoverageA` no longer carries `Hendread`
-- as a hypothesis.  ⚠ Acyclic: nothing in this module's cone
-- (`Route2Reach → BlockAdjacency/EndReadServe → Hole8 → GlobalCoverage`) imports
-- `Assembly` — verified by transitive-closure computation, not by inspection.
import BorrowCheck.BC.Proofs.Transitivity.Scratch.EndReadReduce

/-! # The `viewFires` assembly, with `HOLE 12` and `HOLE 13` WIRED IN

⚠⚠ **Why this module exists at all.**  `HoleCompare.hole12` and
`HoleCompare.hole13` are *proved*, but `HoleCompare` **imports**
`GlobalCoverage`, so `GlobalCoverage.GenChain.viewFires` cannot cite them — its
two `exact sorry`s (`HOLE 12` at `:1432`, `HOLE 13` at `:1444`) are unclosable
*in place* for a purely structural reason.  This module restates `viewFires`
downstream of both and wires them.

✅ **What that buys.**  The two holes stop being open proof obligations and
become **named residual hypotheses**, each of which is some *other* hole.  The
point of the exercise is to find out **exactly** which residuals the assembly
needs and in what form — the project record notes that attempting the assembly
is how nine of `GlobalCoverage`'s statement bugs were found.
-/

namespace BorrowCheck.BC
namespace Assembly

open GlobalCoverage HoleCompare

variable {D : DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx} {p : Variance}

/-! ## The residuals, as explicit universally-quantified hypotheses

Each is stated at the `cons` decomposition, because that is where `hole12` and
`hole13` consume it. -/

/-- ⛔⛔ **Residual A — FALSE AS STATED, and DISCHARGED in its true form.**

    `GenChain.asAdtField?` is a **UNIFORM WALK** (`Step/Fields.lean:2297`: its
    `.cons` arm needs `some, some`), so the chain fires disjunct 4 only when
    **every** element does — head included.  An arbitrary head with an ADT
    endpoint need not be `asAdtField?`-able, so the bare `∀` is false.

    ✅ **With `hc : Gen.IsCmp g hnr.1` — which the caller always has — it is
    TRUE, and it discharges via DISJUNCT 3 (`asAdtHeader?`), never disjunct 4**:
    `asAdtField? ⇒ asAdtHeader?` (`HoleField.genChain_asAdtField?_imp_asAdtHeader?`),
    a comparison head reads the shared ADT value as a header
    (`cmp_view_agree_adtHeader`), and `uniform_cons_adtHeader` glues them.
    ⚠ **That routing is exactly why the `cons → adt` wall does not bite here**:
    a head that is header-able but not field-able is admissible.
    ⇒ kept only as documentation; `HoleField.fieldResidual` replaces it. -/
abbrev FieldResidual (D : DeclCtx) (Δ : TyVarCtx) (Γ : LftCtx) (p : Variance)
    (hD : D.WellFormed) (ctor : Nat) : Prop :=
  ∀ {a m b : Value} (g : Gen D Δ Γ p a m) (t : GenChain D Δ Γ p m b)
    (hnr : (GenChain.cons g t).NoRefl),
    (t.asAdtField? hD ctor).isSome = true →
    (GenChain.cons g t).ViewFires hnr hD ctor

/-- **Residual B — `HOLE 12`'s gate discharger, off `covariant`.**

    ⚠⚠ **This is the shape D21 changed.**  It used to be needed only at
    `contravariant`; since `gatedAtClaimedEnd`'s invariant arm became
    `headIsGated ∧ lastIsGated`, the tail alone no longer supplies the marker at
    `invariant` either, so the residual is `p ≠ .covariant`.

    ⭐⭐ **laneH1 — THREE HYPOTHESES ADDED (`hwa`, `hff`, `hc`), RULE-57-SOUND.**
    The endpoint-intersection route needs the head's *comparison* view (to pin
    the shared endpoint `m`), the chain's left-endpoint well-formedness (which is
    `Gen.pairContract?`'s classical `dite` guard, `Step/Loans.lean`) and
    `FlipFree` on the head (because `Gen.pairContract?` fires only on a pair of
    `Gen.base` elements while `Gen.asMutBorrowB?` also reads `Gen.flip`).
    ⚠ RULE 72 checked: `Hgated` has exactly **two** call sites, both in this file
    (`viewFiresA`'s and `viewFiresAQ`'s comparison branch), and at both `hwa` is
    a parameter of the `cons` match, `hff` is `hff'.1`, and `hc` comes straight
    out of `elem_quadrichotomy`/`elem_quintichotomy`.  So this is an ADDITION of
    hypotheses every existing caller already holds, not a narrowing.

    ⭐ **What it buys.**  With them, `GateResidual` at `contravariant` reduces to
    a single residue — the two dead-borrow rows — by
    `GatedReduce.gateResidual_contra_of_borrowRow`
    (`Scratch/GatedReduce.lean`, axiom-clean): the scan case is
    `GateResidualContra.gateResidual_mutLoanRight`, the `asMutLoanRightLast?` and
    `asForgetGate?` head gates are covariant-only, the `asMutLoanRightFirst?`
    head gate folds into the scan case, and the `Bot` row of the
    `[gate, congruence]` endpoint table is **vacuous**
    (`GatedEndpoints.cmp_gateFirst_intersection`). -/
abbrev GateResidual (D : DeclCtx) (Δ : TyVarCtx) (Γ : LftCtx) (p : Variance)
    (hD : D.WellFormed) (ctor : Nat) : Prop :=
  ∀ {a m b : Value} (g : Gen D Δ Γ p a m) (t : GenChain D Δ Γ p m b)
    (hnr : (GenChain.cons g t).NoRefl),
    a.WellFormed D Δ → g.pushFlip? = none → Gen.IsCmp g hnr.1 →
    p = .contravariant → t.gatedAtClaimedEnd →
    (GenChain.cons g t).ViewFires hnr hD ctor

/-- ⛔⛔ **Residual C, RESTATED — the old `PairResidual` was FALSE.**

    It read `∀ g t, t.headIsElim → GenChain.headMoves g t`, quantified over
    **every** head `g` with no `IsCmp` premise, and
    `Hole6And10.pairResidual_not_universal` refutes it (`g` a `flip`
    comparison, `t = single elim`: `headMoves = PairMoves = false`).
    ⛔ **Another supervisor error of the same kind as residual D**: written off
    `hole12`'s slot without asking what could supply it.

    ✅ **The true obligation is ELEMENT-LEVEL EXCLUSIVITY**, and it discharges
    the slot *contextually* — at the call site `hc : Gen.IsCmp g hnr.1` is in
    scope and `NoStrandedElim` already HANDS BACK `headMoves g t` as a
    disjunct, so only the other disjunct must be killed.
    ⚠ This is `GlobalCoverage.isElim_excl`'s first conjunct — i.e. **HOLE 2,
    which has no other consumer.** ✅ **No `pairStep?`, no `IsMutLoanRule`, no
    variance analysis: the whole "covariant-only" gap of `HOLE 10` evaporates,
    and `HOLE 10` need never be proved.** -/
abbrev ExclResidual (D : DeclCtx) (Δ : TyVarCtx) (Γ : LftCtx) (p : Variance) : Prop :=
  ∀ {a b : Value} (g : Gen D Δ Γ p a b) (hnr : g.isRefl? = none),
    Gen.IsElim g → ¬ Gen.IsCmp g hnr

/-- ✅✅ **…AND IT IS NOT A RESIDUAL AT ALL — `HOLE 1`/`HOLE 2` ARE PROVED.**
    `GlobalCoverage.HoleExcl.isElim_excl` (`Scratch/HoleExcl.lean:91`) is
    `sorryAx`-free, so the obligation discharges outright and `viewFiresA` takes
    no exclusivity hypothesis. ⚠ `HOLE 1`/`HOLE 2` had **zero references** in
    the tree and looked retired; they were in fact the ONLY ingredient the
    comparison branch needed. -/
theorem exclResidual : ExclResidual D Δ Γ p :=
  fun g hnr he => (GlobalCoverage.HoleExcl.isElim_excl g hnr he).1

/-- ⛔⛔ **Residual D — REFUTED, and now SUPERSEDED. Kept only as documentation.**

    Refuted twice: as a bare `∀` (`Hole8.introResidual_refuted` — `headIsIntro`
    reads the FIRST element, the end-reads read the LAST), and again when
    restricted to `t.NoStrandedIntro`
    (`IntroResidualD.introResidual_restricted_false` — the chain
    `[mutLoanSame, mutLoan]` satisfies `NoStrandedIntro` **via the `headMoves`
    escape hatch** yet ends in a comparison, so both end-reads decline).

    ✅ **The TRUE form adds a THIRD disjunct and needs nothing else**:
    `IntroResidualD.introResidual_loanCancel` —
    `t.NoStrandedIntro → t.headIsIntro → asMutLoanSame? ∨ asShrLoanRight? ∨ asLoanCancel?`
    — by induction: the intro either walks to the last element (end-read fires)
    or a pair along the way moves (`asLoanCancel?` fires). **All three targets are
    already `ViewFires` disjuncts.**
    ✅ `IntroResidualD.hole13'` consumes the 3-way form, and
    `introBranch_discharged` closes `viewFiresA`'s intro branch with **only
    `NoStrandedIntro` in scope**. ⇒ **no shipped-view widening is required.** -/
abbrev IntroResidual (D : DeclCtx) (Δ : TyVarCtx) (Γ : LftCtx) (p : Variance) : Prop :=
  ∀ {m b : Value} (t : GenChain D Δ Γ p m b),
    t.headIsIntro →
    t.asMutLoanSame?.isSome = true ∨ t.asShrLoanRight?.isSome = true

/-! ## The assembly -/

/-- ✅✅ **`GenChain.viewFires` with `HOLE 12` and `HOLE 13` DISCHARGED.**

    Compare `GlobalCoverage.GenChain.viewFires`: identical statement, except
    that its two `exact sorry`s are replaced by the four residuals above.  ⚠ The
    `single` case and the `IsElim` / `IsGated` cases are cited unchanged from
    `GlobalCoverage`, so this really is only the two holes.

    ⚠⚠ Note the induction does **not** need `Reachable` — `GlobalCoverage`'s
    `HOLE 12` docstring worries at length about getting `t.Reachable` from
    `(cons g t).Reachable` and calls the weakening "the honest fix".  **That
    weakening has already happened**: `viewFires` takes `Normal`, `FlipFree`,
    `AllUses NDS`, `AllElemView`, `NoStrandedIntro`, `NoStrandedElim`, all six of
    which are elementwise and restrict to the tail definitionally.  The
    docstring is stale on this point. -/
theorem viewFiresA (hD : D.WellFormed) (ctor : Nat)
    (Hgated : GateResidual D Δ Γ p hD ctor)
    (Hendread : EndReadResidual D Δ Γ p hD ctor)
    (Hendelim : EndElimResidual D Δ Γ p hD ctor) :
    {a b : Value} → (c : GenChain D Δ Γ p a b) → (hnr : c.NoRefl) →
    a.WellFormed D Δ →
    c.Normal → c.FlipFree → c.AllUses NoDeclSub.NDS →
    c.AllElemView hnr → c.NoStrandedIntro → c.NoStrandedElim →
    c.ViewFires hnr hD ctor
  | _, _, .single g, hnr, _, _, _, _, hev, _, _ =>
      viewFires_single g hD ctor hnr hev
  | _, _, .cons g t, hnr, hwa, hn, hff, hr, hev, hsi, hse => by
      have hev' : Gen.HasElemView g hnr.1 ∧ t.AllElemView hnr.2 := hev
      have hsi' : (Gen.IsIntro g → t.headIsIntro ∨ GenChain.headMoves g t ∨
          (GenChain.cons g t).endReadFires) ∧
          t.NoStrandedIntro := hsi
      have hse' : (t.headIsElim → Gen.IsElim g ∨ GenChain.headMoves g t ∨
          (GenChain.cons g t).endElimFires) ∧
          t.NoStrandedElim := hse
      have hn' : g.handOut? = none ∧ t.Normal := hn
      have hff' : g.pushFlip? = none ∧ t.FlipFree := hff
      have hr' : Gen.Uses g NoDeclSub.NDS ∧ t.AllUses NoDeclSub.NDS := hr
      rcases elem_quadrichotomy g hnr.1 hev'.1 with hc | hi | he | hgt
      · -- ⚠ **HOLE 12 — the head is a COMPARISON.**  Now `hole12`, with the
        -- tail's answer supplied by the induction hypothesis.
        --
        -- ⭐ **Lane B admit-and-serve.**  The `hse` witness's surviving non-mover
        -- is a `flip(subst)` (`Gen.IsCmp`), so it is handled *here*, not in a
        -- block branch.  If the pair fires the served `endElimFires` certificate
        -- the coverage residual `Hendelim` discharges it directly; otherwise the
        -- widened `hse'.1` still hands back `headMoves g t` (a comparison head is
        -- never an elim, and `¬ endElimFires` kills the third disjunct), which is
        -- exactly the `Hpair` the unchanged `hole12` wants.
        by_cases hend : (GenChain.cons g t).endElimFires
        · exact Hendelim (GenChain.cons g t) hnr hend
        · exact hole12 g t hD ctor hnr hc
            (viewFiresA hD ctor Hgated Hendread Hendelim t hnr.2
              (GenChain.wellFormed_mid hD g t hwa)
              hn'.2 hff'.2 hr'.2 hev'.2 hsi'.2 hse'.2)
            (fun h => HoleField.fieldResidual g t hD ctor hnr hc h)
            -- ✅ **INVARIANT IS DISCHARGED OUTRIGHT** (`HoleGateInv.gateResidual_inv`):
            -- all four gate views' invariant arms are `none`, so `headIsGated` —
            -- and hence the marker — is UNSATISFIABLE at invariant.
            --
            -- ⚠⚠ **CONTRAVARIANT REMAINS A RESIDUAL, AND IT IS *OPEN* — NOT FALSE.**
            -- ⛔ This comment previously read "PROVED FALSE … (`ContraScanGate.
            -- gateResidual_contra_false`)".  **That theorem does not exist.**  A
            -- recursive grep returns three hits and all three are COMMENTS
            -- (`ContraScanGate.lean:122`, `:140` — the latter prefixes it `git:`,
            -- i.e. it names a *deleted* declaration — and this line).  The ⛔
            -- verdict outlived the evidence that justified it, and while it stood
            -- it read as machine-checked and convinced readers H1 was dead.
            --
            -- ⭐ What `ContraScanGate` actually proves now is the **opposite sign,
            -- on one instance**: `gateResidual_contra_holds_on_witness` (`:142`,
            -- axiom-audited) shows that after D22's scan-aware marker the very
            -- shape that used to be the counterexample — a mutLoan comparison in
            -- front of a `mutLoanRight` gate, which is exactly what `hole12` hands
            -- to `Hgated` — now **fires** `ViewFires`, via the fifteenth disjunct's
            -- `asMutLoanRightFirstScan?` side (`witness_viewFires`).
            --
            -- ⚠ Be precise about what that does and does not settle: it is
            -- `_holds_on_witness`, a POSITIVE on a SINGLE witness, not a general
            -- proof of `GateResidual` at contravariant.  ⇒ **H1 is OPEN**: the
            -- refutation is gone and the general statement is unproved.
            -- `laneep3` has an endpoint-intersection route (`Gen.IsCmp` pins `g`'s
            -- right endpoint `m`; the gate at `t`'s head pins the same `m`; `Bot`
            -- is then vacuous and the two borrow rows are served) needed
            -- `hc : Gen.IsCmp g hnr.1` and `hwa` added to `GateResidual`.
            -- ⭐ **laneH1: DONE** — both are supplied here, and
            -- `GatedReduce.gateResidual_contra_of_borrowRow` now reduces
            -- `GateResidual` at contravariant to the two dead-borrow rows alone.
            (fun hp h => by
              by_cases hinv : p = .invariant
              · subst hinv
                exact absurd h.1 (HoleGateInv.inv_not_headIsGated t rfl)
              · refine Hgated g t hnr hwa hff'.1 hc ?_ h
                cases p <;> first
                  | rfl
                  | exact absurd rfl hp
                  | exact absurd rfl hinv)
            (fun h => ((hse'.1 h).resolve_left
              (fun he => exclResidual g hnr.1 he hc)).resolve_right hend)
      · -- **HOLE 13 — the head is an INTRODUCTION.**
        -- ✅ Residual D is discharged from `NoStrandedIntro`, plus the
        -- `EndReadResidual` (`Hendread`) that serves the new `endReadFires`
        -- disjunct (Lane A admit-and-serve).
        exact IntroResidualD.introBranch_discharged g t hD ctor hnr hn Hendread hi
          hsi'.1 hsi'.2
      · exact firstRead_cons g t hD ctor hnr he
      · -- ✅✅ **THE LAST `sorryAx`, DISCHARGED.**  `GlobalCoverage.gated_cons` is
        -- FALSE as stated (`Hole11.not_viewFires`); `Hole11Fuse.gated_cons_ext`
        -- is the caller-suppliable form, and every hypothesis it needs is in
        -- scope here: the tail's answer from the induction, `t.FlipFree` from
        -- `hff'.2`, and chain-start well-formedness from `hwa`.
        exact Hole11Fuse.gated_cons_ext g t hD ctor hnr hgt
          (viewFiresA hD ctor Hgated Hendread Hendelim t hnr.2
            (GenChain.wellFormed_mid hD g t hwa)
            hn'.2 hff'.2 hr'.2 hev'.2 hsi'.2 hse'.2)
          hff'.2 hwa

/-- ⭐⭐ **`viewFiresA`, WIDENED TO THE QUINTICHOTOMY (Lane C, H4).**

    Identical induction; the hypothesis `AllElemView` is weakened to
    `AllElemViewQ` (fifteen shipped views **or** the invariant-halves marker) and
    the conclusion gains the escape disjunct `c.HoldsInvGated`.

    ⚠⚠ **Why the marker is chain-level and not head-only.**  The two branches
    that consume the induction hypothesis (comparison head, gated head) get back
    `t.ViewFires ∨ t.HoldsInvGated`.  On the right they must hand the marker up
    through the `cons`, which `holdsInvGated_cons_of_tail` does definitionally —
    a *head*-keyed marker could not be re-derived there, which is exactly why the
    earlier `headIsInvGated` design does not survive this step.

    ⚠ `viewFiresA` is left byte-identical; this is a strictly additive sibling. -/
theorem viewFiresAQ (hD : D.WellFormed) (ctor : Nat)
    (Hgated : GateResidual D Δ Γ p hD ctor)
    (Hendread : EndReadResidual D Δ Γ p hD ctor)
    (Hendelim : EndElimResidual D Δ Γ p hD ctor) :
    {a b : Value} → (c : GenChain D Δ Γ p a b) → (hnr : c.NoRefl) →
    a.WellFormed D Δ →
    c.Normal → c.FlipFree → c.AllUses NoDeclSub.NDS →
    c.AllElemViewQ hnr → c.NoStrandedIntro → c.NoStrandedElim →
    c.ViewFires hnr hD ctor ∨ c.HoldsInvGated
  | _, _, .single g, hnr, _, _, _, _, hev, _, _ =>
      viewFires_singleQ g hD ctor hnr hev
  | _, _, .cons g t, hnr, hwa, hn, hff, hr, hev, hsi, hse => by
      have hev' : Gen.HasElemViewQ g hnr.1 ∧ t.AllElemViewQ hnr.2 := hev
      have hsi' : (Gen.IsIntro g → t.headIsIntro ∨ GenChain.headMoves g t ∨
          (GenChain.cons g t).endReadFires) ∧
          t.NoStrandedIntro := hsi
      have hse' : (t.headIsElim → Gen.IsElim g ∨ GenChain.headMoves g t ∨
          (GenChain.cons g t).endElimFires) ∧
          t.NoStrandedElim := hse
      have hn' : g.handOut? = none ∧ t.Normal := hn
      have hff' : g.pushFlip? = none ∧ t.FlipFree := hff
      have hr' : Gen.Uses g NoDeclSub.NDS ∧ t.AllUses NoDeclSub.NDS := hr
      have htail : t.ViewFires hnr.2 hD ctor ∨ t.HoldsInvGated :=
        viewFiresAQ hD ctor Hgated Hendread Hendelim t hnr.2
          (GenChain.wellFormed_mid hD g t hwa)
          hn'.2 hff'.2 hr'.2 hev'.2 hsi'.2 hse'.2
      rcases elem_quintichotomy g hnr.1 hev'.1 with hc | hi | he | hgt | hig
      · -- **The head is a COMPARISON** — `viewFiresA`'s `HOLE 12` branch, with
        -- the invariant-gated tail routed out first.
        rcases htail with hvt | hvt
        · by_cases hend : (GenChain.cons g t).endElimFires
          · exact Or.inl (Hendelim (GenChain.cons g t) hnr hend)
          · exact Or.inl (hole12 g t hD ctor hnr hc hvt
              (fun h => HoleField.fieldResidual g t hD ctor hnr hc h)
              (fun hp h => by
                by_cases hinv : p = .invariant
                · subst hinv
                  exact absurd h.1 (HoleGateInv.inv_not_headIsGated t rfl)
                · refine Hgated g t hnr hwa hff'.1 hc ?_ h
                  cases p <;> first
                    | rfl
                    | exact absurd rfl hp
                    | exact absurd rfl hinv)
              (fun h => ((hse'.1 h).resolve_left
                (fun he => exclResidual g hnr.1 he hc)).resolve_right hend))
        · exact Or.inr (holdsInvGated_cons_of_tail g t hvt)
      · -- **The head is an INTRODUCTION** — no induction hypothesis needed.
        exact Or.inl (IntroResidualD.introBranch_discharged g t hD ctor hnr hn Hendread hi
          hsi'.1 hsi'.2)
      · -- **The head is an ELIMINATION** — no induction hypothesis needed.
        exact Or.inl (firstRead_cons g t hD ctor hnr he)
      · -- **The head is GATED** — `Hole11Fuse.gated_cons_ext`, tail routed as above.
        rcases htail with hvt | hvt
        · exact Or.inl (Hole11Fuse.gated_cons_ext g t hD ctor hnr hgt hvt hff'.2 hwa)
        · exact Or.inr (holdsInvGated_cons_of_tail g t hvt)
      · -- ⭐ **The head is INVARIANT-GATED** — the new escape, taken directly.
        exact Or.inr (holdsInvGated_cons_of_head g t hig)

end Assembly
end BorrowCheck.BC

/-! # §2 — `HOLE 17`: crossing from the fifteen VIEWS to the NINETEEN GUARDS

⚠⚠ **`HOLE 14` is not open.**  `GlobalCoverage.guard_isSome_of_view` proves only
the `composeBox` member, but `Scratch/HoleGuards.lean` carries **all twelve**:
`_tuple`, `_mutLoan`, `_shrLoan`, `_mutBorrow`, `_shrBorrow`, `_mutLoanSame`,
`_shrLoanRight`, `_mutLoanDeadLeft`, `_shrLoanDeadLeft`, `_loanCancel`, plus the
relocated `composeMutLoanRightContra_isSome_of_view_of_walk`.  So twelve of the
fifteen disjuncts cross for free, and this section wires them.

✅ **What is left is exactly three residuals**, and each is a hole someone owns.
-/

namespace BorrowCheck.BC
namespace Assembly

open GlobalCoverage

variable {D : DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx} {p : Variance} {a b : Value}

/-- **Residual E — `HOLE 15`.**  The ADT pair.

    ⛔⛔ **FLAGGED, NOT FIXED — the `harg` this docstring discusses is NOT a
    parameter of the abbrev below.**  `AdtResidual` takes `hwa hwb c hr hf w rec
    ctor` and the header/field disjunction; there is no
    `harg : (GenChain.asAdtArg? w.1).isSome = true` anywhere in it.  ⚠ **This note
    is not a request to add one** — the residual as stated is *stronger* than an
    `harg`-carrying version, so the omission is safe in direction, but whether the
    intended statement carries `harg` is a **statement question for a proof lane**
    and prose must not settle it.  Read the rest of this docstring as being about
    that question, not as a description of the signature below.

    ⛔ **RULE 71 — CITATION CORRECTED, WITHOUT OVERCORRECTING.**  This used to
    say `harg` "is NECESSARY", citing a machine-checked refutation
    `hole15_false_on_wall`.  ⛔ **That theorem is RETIRED**
    (`Scratch/HoleGuards.lean`, §RETIRED): `composeHeader` now reads the
    *normalised* `wn.1`, not the un-normalised `hd.hdr`, so the refl-induced
    `cons → adt` wall it was about no longer arises.
    ⚠ **This does NOT show `harg` is unnecessary** — only that the evidence named
    here is gone.  The independent reason to want it stands and is checkable at
    source: `Value.HasAdtArgs` (`Step/Adt.lean`, "folded or not") lets
    `asAdtHeader?` admit `cons` values that `GenChain.asAdtArg?` refuses, so the
    header view alone does not hand `composeHeader` what it needs.
    ⇒ **The obligation to re-establish `harg`'s necessity against the `wn.1` gate
    is OPEN.**  The live characterisations to argue it from are
    `HoleGuards.composeHeader_isSome_of_asAdtArg_some` and
    `HoleGuards.hole15_conclusion_imp_composeHeader`. -/
abbrev AdtResidual (D : DeclCtx) (Δ : TyVarCtx) (Γ : LftCtx) (p : Variance)
    (hD : D.WellFormed) : Prop :=
  ∀ {a b : Value} (hwa : a.WellFormed D Δ) (hwb : b.WellFormed D Δ)
    (c : GenChain D Δ Γ p a b) (hr : c.Reachable) (hf : c.Fresh)
    (w : Normalised c) (rec : ComposeRec D Δ (c.comp₁, c.decl, c.mass)) (ctor : Nat),
    ((GenChain.asAdtHeader? w.1).isSome = true ∨
      (w.1.asAdtField? hD ctor).isSome = true) →
    (composeAdt hwa hwb c hr hf w rec).isSome = true ∨
      (composeField hD hwa hwb c hr hf w rec).isSome = true

/-- **Residual F — `HOLE 16`.**  The gated guards, five members.  ⚠ Stated with
    the **polarity-aware** marker, not the polarity-blind
    `headIsGated ∨ lastIsGated` that `GlobalCoverage.gatedGuard_isSome` still
    carries — the blind form is what made that statement false. -/
abbrev GatedGuardResidual (D : DeclCtx) (Δ : TyVarCtx) (Γ : LftCtx) (p : Variance)
    (hD : D.WellFormed) : Prop :=
  ∀ {a b : Value} (hwa : a.WellFormed D Δ) (hwb : b.WellFormed D Δ)
    (c : GenChain D Δ Γ p a b) (hr : c.Reachable) (hf : c.Fresh)
    (w : Normalised c) (rec : ComposeRec D Δ (c.comp₁, c.decl, c.mass)),
    (w.1.gatedAtClaimedEnd ∨ (GenChain.asMutLoanRight? w.1).isSome = true) →
    (composeMutLoanRight hwa hwb c hr hf w rec).isSome = true ∨
    (composeMutLoanRightContra hwa hwb c hr hf w rec).isSome = true ∨
    (composeForgetGate hD hwa c w rec).isSome = true ∨
    (composeForgetGateContra hD hwb c w rec).isSome = true ∨
    (composeForgetGateInv hD hwa hwb c w rec).isSome = true

/-- ⭐ **Residual H — `HOLE 16` at INVARIANT (Lane C, H4).**  The two claimant
    arms of the invariant-halves marker `GenChain.HoldsInvGated`.

    ⚠⚠ **Deliberately SEPARATE from `GatedGuardResidual`.**  `Gen.IsGated` is
    *unsatisfiable* at invariant (`HoleGateInv.inv_not_headIsGated`), and three
    landed proofs depend on that vacuity — including Lane F's invariant
    discharge of `GatedGuardResidual` itself.  Folding the invariant marker into
    `Hgate` would destroy all three; a separate residual costs one hypothesis
    and preserves them byte-for-byte.

    Two members, matching `Gen.IsInvGated`'s two clauses:

    * both halves read a forget gate ⇒ the shipped `composeForgetGateInv`
      (invariant `bot` / `mutBorrowDeadRight` / `shrBorrowDeadRight`);
    * the `a→b` half reads `Subtype-MutableLoan-Right` and the `b→a` half a
      forget gate ⇒ `composeMutLoanRightInv` (the MIXED shape).

    ⚠ Takes `hr` and `hf`: unlike the four polarity-blind gate arms,
    `composeMutLoanRightInv` **recurses** into the loan child, so it needs the
    chain's reachability and freshness certificates.

    ⛔⛔⛔ **STATUS: FALSE AS STATED — REFUTED, axiom-clean (laneH4).**
    `InvGatedServe.invGatedResidualStmt_false` builds a `Reachable`, `Fresh`,
    self-normalising invariant chain (`InvGatedServe.ceChain`) that satisfies
    `HoldsInvGated` and on which **both** arms answer `none` for every `rec`.

    ⛔ **And the obvious repair does not work either.**
    `InvGatedServe.invGatedResidualStmtQ_false` refutes the version strengthened
    with the spine's `hev`: `InvGatedServe.ceChain2` additionally satisfies
    `GenChain.AllElemViewQ` (`InvGatedServe.ceChain2_allElemViewQ`).

    ⭐ **The cause.**  `HoldsInvGated` is an EXISTENTIAL over chain positions,
    but both arms read `GenChain.forgetGateBack? … c.reverse.covHalf`, and
    `GenChain.forgetGateBack?` demands the gate at that chain's **last** element
    — i.e., after `GenChain.reverse`, at the original chain's **HEAD**.  A marker
    witnessed in the TAIL gives the arms nothing.  ⚠ `viewFiresAQ`'s
    comparison-head branch emits exactly that shape
    (`Or.inr (holdsInvGated_cons_of_tail g t hvt)`), so the gap is not academic.

    ⛔⛔⛔ **AND THE DEFECT IS NOT CONFINED TO THIS ABBREV.**
    `InvGatedDispatch.ce2_dispatch_gap` shows that **all NINETEEN arms decline**
    on `InvGatedServe.ceChain2` — a chain satisfying every non-residual
    hypothesis of `globalCoverageA` (`Reachable`, `Fresh`, `w.1 = c`,
    `AllElemViewQ`, `NoStrandedIntro`, `NoStrandedElim`).  Hence
    `InvGatedDispatch.globalCoverageA_residuals_jointly_unsatisfiable`: the FIVE
    residuals `Hgated`, `Hadt`, `Hgate`, `Hinvgate`, `Hendelim` **cannot all be
    true**.

    ⇒ `globalCoverageA` is proved and stays proved, but the programme of
    discharging its hypotheses cannot succeed as stated.  No restatement of this
    abbrev, and no change to the marker or to `viewFiresAQ`, can help: there is
    **no arm to route `ceChain2` to**.  The dispatch needs a new or widened arm.
    See `reports/report-laneH4-invgate.md`. -/
abbrev InvGatedResidual (D : DeclCtx) (Δ : TyVarCtx) (Γ : LftCtx) (p : Variance)
    (hD : D.WellFormed) : Prop :=
  ∀ {a b : Value} (hwa : a.WellFormed D Δ) (hwb : b.WellFormed D Δ)
    (c : GenChain D Δ Γ p a b) (hr : c.Reachable) (hf : c.Fresh)
    (w : Normalised c) (rec : ComposeRec D Δ (c.comp₁, c.decl, c.mass)),
    w.1.HoldsInvGated →
    (composeForgetGateInv hD hwa hwb c w rec).isSome = true ∨
    (composeMutLoanRightInv hD hwa hwb c hr hf w rec).isSome = true

/-- **Residual G — the `asLoanCancel?` / `asLoanCancelBlk?` bridge.**

    ⚠⚠ **A one-member mismatch that only the assembly exposes.**
    `GenChain.ViewFires`' fourteenth disjunct is `asLoanCancel?`, but the guard
    lemma `HoleGuards.guard_isSome_of_view_loanCancel` — and `composeLoanCancel`
    itself — read **`asLoanCancelBlk?`**.  `HoleGuards.lean:252` flags this:
    "the other ten match `ViewFires` on the nose". -/
abbrev LoanCancelBridge (D : DeclCtx) (Δ : TyVarCtx) (Γ : LftCtx) (p : Variance) : Prop :=
  ∀ {a b : Value} (c : GenChain D Δ Γ p a b),
    c.asLoanCancel?.isSome = true → (GenChain.asLoanCancelBlk? c).isSome = true

/-- ⚠ **Positional plumbing only.**  `Hgate`'s five members sit at positions
    13–17 of the nineteen-way disjunction, in the same order, so both of its
    call sites share this one re-association.  ⚠ Lane C H4 grew the disjunction
    to nineteen by inserting `composeMutLoanRightInv` at position 18; positions
    13–17 are unmoved, so this proof is unchanged. -/
theorem gateInject (hD : D.WellFormed)
    (Hgate : GatedGuardResidual D Δ Γ p hD)
    (hwa : a.WellFormed D Δ) (hwb : b.WellFormed D Δ)
    (c : GenChain D Δ Γ p a b) (hr : c.Reachable) (hf : c.Fresh)
    (w : Normalised c) (rec : ComposeRec D Δ (c.comp₁, c.decl, c.mass))
    (h : w.1.gatedAtClaimedEnd ∨ (GenChain.asMutLoanRight? w.1).isSome = true) :
    (composeBox hwa hwb c hr hf w rec).isSome = true ∨
    (composeTuple hwa hwb c hr hf w rec).isSome = true ∨
    (composeAdt hwa hwb c hr hf w rec).isSome = true ∨
    (composeField hD hwa hwb c hr hf w rec).isSome = true ∨
    (composeMutLoan hwa hwb c hr hf w rec).isSome = true ∨
    (composeShrLoan hwa hwb c hr hf w rec).isSome = true ∨
    (composeMutBorrow hwa hwb c hr hf w rec).isSome = true ∨
    (composeShrBorrow hD hwa c w).isSome = true ∨
    (composeMutLoanSame hwa hwb c hr hf w rec).isSome = true ∨
    (composeShrLoanRight hwa hwb c hr hf w rec).isSome = true ∨
    (composeMutLoanDeadLeft hwa hwb c hr hf w rec).isSome = true ∨
    (composeShrLoanDeadLeft hwa hwb c hr hf w rec).isSome = true ∨
    (composeMutLoanRight hwa hwb c hr hf w rec).isSome = true ∨
    (composeMutLoanRightContra hwa hwb c hr hf w rec).isSome = true ∨
    (composeForgetGate hD hwa c w rec).isSome = true ∨
    (composeForgetGateContra hD hwb c w rec).isSome = true ∨
    (composeForgetGateInv hD hwa hwb c w rec).isSome = true ∨
    (composeMutLoanRightInv hD hwa hwb c hr hf w rec).isSome = true ∨
    (composeLoanCancel hwa hwb c hr hf w rec).isSome = true := by
  rcases Hgate hwa hwb c hr hf w rec h with h'|h'|h'|h'|h'
  · exact Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inr <|
      Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inl h'
  · exact Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inr <|
      Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inl h'
  · exact Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inr <|
      Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inl h'
  · exact Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inr <|
      Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inl h'
  · exact Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inr <|
      Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inr <|
      Or.inl h'

/-- ✅✅ **`HOLE 17` — the view/guard crossing, ASSEMBLED.**

    Given the fifteen-way `ViewFires` answer on `w.1`, produce the nineteen-way
    guard disjunction `composeFuel`'s fall-through needs.  ⚠ Twelve members are
    cited from `HoleGuards`; the other three are the residuals above.  The
    nineteenth (`composeMutLoanRightInv`) is unreachable from `ViewFires` alone —
    it is served by `Hinvgate` in `globalCoverageA`.

    ⚠ **`Hcancel : LoanCancelBridge` was REMOVED** (Lane C, supervisor-approved).
    It had been dead since the D14 repoint pointed `ViewFires`' 14th disjunct at
    `asLoanCancelBlk?` directly — the branch cites
    `HoleGuards.guard_isSome_of_view_loanCancel`, which reads that view already.
    `LoanCancelBridge` and its unconditional discharge `loanCancelBridge` are
    KEPT below: they remain a true, axiom-clean record of a residual that was
    never open, and §4's docstring is the lesson attached to it. -/
theorem guardsOfViewFires (hD : D.WellFormed) (ctor : Nat)
    (Hadt : AdtResidual D Δ Γ p hD)
    (Hgate : GatedGuardResidual D Δ Γ p hD)
    (hwa : a.WellFormed D Δ) (hwb : b.WellFormed D Δ)
    (c : GenChain D Δ Γ p a b) (hr : c.Reachable) (hf : c.Fresh)
    (w : Normalised c) (rec : ComposeRec D Δ (c.comp₁, c.decl, c.mass))
    (hvf : w.1.ViewFires w.2.2.2.1 hD ctor) :
    (composeBox hwa hwb c hr hf w rec).isSome = true ∨
    (composeTuple hwa hwb c hr hf w rec).isSome = true ∨
    (composeAdt hwa hwb c hr hf w rec).isSome = true ∨
    (composeField hD hwa hwb c hr hf w rec).isSome = true ∨
    (composeMutLoan hwa hwb c hr hf w rec).isSome = true ∨
    (composeShrLoan hwa hwb c hr hf w rec).isSome = true ∨
    (composeMutBorrow hwa hwb c hr hf w rec).isSome = true ∨
    (composeShrBorrow hD hwa c w).isSome = true ∨
    (composeMutLoanSame hwa hwb c hr hf w rec).isSome = true ∨
    (composeShrLoanRight hwa hwb c hr hf w rec).isSome = true ∨
    (composeMutLoanDeadLeft hwa hwb c hr hf w rec).isSome = true ∨
    (composeShrLoanDeadLeft hwa hwb c hr hf w rec).isSome = true ∨
    (composeMutLoanRight hwa hwb c hr hf w rec).isSome = true ∨
    (composeMutLoanRightContra hwa hwb c hr hf w rec).isSome = true ∨
    (composeForgetGate hD hwa c w rec).isSome = true ∨
    (composeForgetGateContra hD hwb c w rec).isSome = true ∨
    (composeForgetGateInv hD hwa hwb c w rec).isSome = true ∨
    (composeMutLoanRightInv hD hwa hwb c hr hf w rec).isSome = true ∨
    (composeLoanCancel hwa hwb c hr hf w rec).isSome = true := by
  rcases hvf with h|h|h|h|h|h|h|h|h|h|h|h|h|h|h
  · exact Or.inl (guard_isSome_of_view hwa hwb c hr hf w rec h)
  · exact Or.inr <| Or.inl (guard_isSome_of_view_tuple hwa hwb c hr hf w rec h)
  · rcases Hadt hwa hwb c hr hf w rec ctor (Or.inl h) with h'|h'
    · exact Or.inr <| Or.inr <| Or.inl h'
    · exact Or.inr <| Or.inr <| Or.inr <| Or.inl h'
  · rcases Hadt hwa hwb c hr hf w rec ctor (Or.inr h) with h'|h'
    · exact Or.inr <| Or.inr <| Or.inl h'
    · exact Or.inr <| Or.inr <| Or.inr <| Or.inl h'
  · exact Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inl
      (guard_isSome_of_view_mutLoan hwa hwb c hr hf w rec h)
  · exact Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inl
      (guard_isSome_of_view_shrLoan hwa hwb c hr hf w rec h)
  · exact Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inl
      (guard_isSome_of_view_mutBorrow hwa hwb c hr hf w rec h)
  · exact Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inl
      (guard_isSome_of_view_shrBorrow hD hwa c w h)
  · exact Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inl
      (guard_isSome_of_view_mutLoanSame hwa hwb c hr hf w rec h)
  · exact Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inr <|
      Or.inr <| Or.inl (guard_isSome_of_view_shrLoanRight hwa hwb c hr hf w rec h)
  · exact Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inr <|
      Or.inr <| Or.inr <| Or.inl (guard_isSome_of_view_mutLoanDeadLeft hwa hwb c hr hf w rec h)
  · exact Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inr <|
      Or.inr <| Or.inr <| Or.inr <| Or.inl
      (guard_isSome_of_view_shrLoanDeadLeft hwa hwb c hr hf w rec h)
  · exact gateInject hD Hgate hwa hwb c hr hf w rec (Or.inr h)
  · exact Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inr <|
      Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inr <|
      Or.inr
      -- ⚠ D14 REPOINT: `ViewFires`' 14th disjunct is now `asLoanCancelBlk?`
      -- directly — exactly what `guard_isSome_of_view_loanCancel` reads — so the
      -- `asLoanCancel? → asLoanCancelBlk?` bridge is no longer needed here.
      -- ⚠ Lane C H4: `composeLoanCancel` moved from position 18 to 19 when
      -- `composeMutLoanRightInv` was inserted after `composeForgetGateInv`.
      (guard_isSome_of_view_loanCancel hwa hwb c hr hf w rec h)
  · exact gateInject hD Hgate hwa hwb c hr hf w rec (Or.inl h)



/-! # §4 — Residual G, DISCHARGED

⚠⚠ **A mismatch that exists in no `sorry` anywhere.**  `GenChain.ViewFires`'
fourteenth disjunct is `asLoanCancel?`, while `composeLoanCancel` and
`HoleGuards.guard_isSome_of_view_loanCancel` both read `asLoanCancelBlk?`.
`HoleGuards.lean:252` noticed it ("the other ten match `ViewFires` on the nose")
but left it; only forcing the assembly to typecheck makes it unavoidable.

✅ It is TRUE and cheap: the two definitions are verbatim copies bar
`pairContract?` → `pairContractBlk?`, and
`Gen.pairContractBlk?_isSome_of_pairContract?` (`Step/BlockCancel.lean:136`)
already says the element-level view is never weaker. -/

-- ⛔⛔ **I PROVED THIS AND IT ALREADY SHIPPED.**  The chain-level bridge is
-- `GenChain.asLoanCancelBlk?_isSome_of_asLoanCancel?`
-- (**[SRC] `Step/BlockCancel.lean:249`**), sorryAx-free, `p`-polymorphic, with
-- NO side hypotheses — so it crosses disjunct 14 unconditionally at every
-- variance.  My duplicate is deleted and the shipped one cited.
-- ⚠ **Lesson, and it is the same one I had been broadcasting: GREP FOR THE
-- STATEMENT BEFORE PROVING IT.**  Residual G was never open — it only looked
-- open because it corresponds to no `sorry`.

/-- ✅✅ **Residual G is discharged unconditionally.** -/
theorem loanCancelBridge : LoanCancelBridge D Δ Γ p :=
  fun c h => GenChain.asLoanCancelBlk?_isSome_of_asLoanCancel? c h

/-! # §3 — `globalCoverageA`: the two halves composed

⚠ This is `GlobalCoverage.GenChain.globalCoverage`'s conclusion, reached from
`viewFiresA` + `guardsOfViewFires`, with every remaining obligation NAMED. -/

/-- ✅✅✅ **THE GLOBAL COVERAGE THEOREM, modulo SEVEN named residuals.**

    ⚠⚠ **What this measures.**  `composeFuel`'s fall-through needs exactly this
    disjunction.  Everything between it and here — the fifteen-way chain
    induction, the twelve pure-view guard crossings, the positional plumbing — is
    now DONE.  What is left is the seven hypotheses below, plus the single
    `sorryAx` that `gated_cons` still contributes to `viewFiresA`.

    ⚠ `w.1.AllUses NoDeclSub.NDS` is NOT a hypothesis: it is derived, via
    `Normalised`'s last field, from `NoDeclSub.reachable_allUses_noDeclSub_uncond`
    on `c`.  That is the "`Reachable` weakening" `HOLE 12`'s docstring calls the
    honest fix, already in force.

    ⭐⭐ **Lane C, H4 — the conclusion is NINETEEN-way and `hev` is WEAKER.**
    `composeMutLoanRightInv` is disjunct 18, inserted after `composeForgetGateInv`
    and before `composeLoanCancel` to match `composeFuel`'s dispatch order.  The
    element-view hypothesis is now `AllElemViewQ` — the fifteen shipped views
    **or** the invariant-halves marker — which is a strictly WEAKER demand
    (`GlobalCoverage.allElemViewQ_of_allElemView` converts any old supplier), and
    it is what makes the theorem true on the invariant `mutLoanRight` shape that
    all fifteen shipped element views decline
    (`InvPolarityProbe.invMutLoanRight_not_hasElemView`).  The new escape is
    served by `Hinvgate`.

    ⭐⭐ **R9/H7 — `Hendread` IS GONE, and this is a REDUCTION, not a deferral.**
    `EndReadResidual` now carries `(hn : c.Normal)` (`GlobalCoverage.lean:923`),
    and `EndReadReduce.endReadResidual hD ctor` **inhabits** it outright — proved,
    axiom-clean, at arbitrary polarity, with no leftover obligation.  So the
    hypothesis is supplied *here* rather than demanded of the caller: the residual
    count drops **8 → 7**.  ⚠ Contrast every other `H…` below, each of which is
    still an open obligation someone owes; `Hendread` is the first one CLOSED.

    ⚠ `viewFiresAQ` still takes an `EndReadResidual` parameter — deliberately.  It
    is the `rec`-free induction and is reused by lanes that want to instantiate it
    differently; only the *assembly* commits to the shipped witness. -/
theorem globalCoverageA (hD : D.WellFormed) (ctor : Nat)
    (Hgated : GateResidual D Δ Γ p hD ctor)
    (Hadt   : AdtResidual D Δ Γ p hD)
    (Hgate  : GatedGuardResidual D Δ Γ p hD)
    (Hinvgate : InvGatedResidual D Δ Γ p hD)
    (Hendelim : EndElimResidual D Δ Γ p hD ctor)
    (hwa : a.WellFormed D Δ) (hwb : b.WellFormed D Δ)
    (c : GenChain D Δ Γ p a b) (hr : c.Reachable) (hf : c.Fresh)
    (w : Normalised c) (rec : ComposeRec D Δ (c.comp₁, c.decl, c.mass))
    (hev : w.1.AllElemViewQ w.2.2.2.1)
    (hsi : w.1.NoStrandedIntro) (hse : w.1.NoStrandedElim) :
    (composeBox hwa hwb c hr hf w rec).isSome = true ∨
    (composeTuple hwa hwb c hr hf w rec).isSome = true ∨
    (composeAdt hwa hwb c hr hf w rec).isSome = true ∨
    (composeField hD hwa hwb c hr hf w rec).isSome = true ∨
    (composeMutLoan hwa hwb c hr hf w rec).isSome = true ∨
    (composeShrLoan hwa hwb c hr hf w rec).isSome = true ∨
    (composeMutBorrow hwa hwb c hr hf w rec).isSome = true ∨
    (composeShrBorrow hD hwa c w).isSome = true ∨
    (composeMutLoanSame hwa hwb c hr hf w rec).isSome = true ∨
    (composeShrLoanRight hwa hwb c hr hf w rec).isSome = true ∨
    (composeMutLoanDeadLeft hwa hwb c hr hf w rec).isSome = true ∨
    (composeShrLoanDeadLeft hwa hwb c hr hf w rec).isSome = true ∨
    (composeMutLoanRight hwa hwb c hr hf w rec).isSome = true ∨
    (composeMutLoanRightContra hwa hwb c hr hf w rec).isSome = true ∨
    (composeForgetGate hD hwa c w rec).isSome = true ∨
    (composeForgetGateContra hD hwb c w rec).isSome = true ∨
    (composeForgetGateInv hD hwa hwb c w rec).isSome = true ∨
    (composeMutLoanRightInv hD hwa hwb c hr hf w rec).isSome = true ∨
    (composeLoanCancel hwa hwb c hr hf w rec).isSome = true := by
  rcases viewFiresAQ hD ctor Hgated (EndReadReduce.endReadResidual hD ctor) Hendelim
      w.1 w.2.2.2.1 hwa
      w.2.2.1 w.2.2.2.2.2.2.1
      (w.2.2.2.2.2.2.2 NoDeclSub.NDS (NoDeclSub.reachable_allUses_noDeclSub_uncond hr))
      hev hsi hse with hvf | hig
  · exact guardsOfViewFires hD ctor Hadt Hgate hwa hwb c hr hf w rec hvf
  · -- ⭐ The invariant-halves escape, served by `Hinvgate`'s two arms at
    -- positions 17 (`composeForgetGateInv`) and 18 (`composeMutLoanRightInv`).
    rcases Hinvgate hwa hwb c hr hf w rec hig with h | h
    · exact Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inr <|
        Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inl h
    · exact Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inr <|
        Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inr <|
        Or.inr <| Or.inl h

end Assembly
end BorrowCheck.BC

section Audit
#print axioms BorrowCheck.BC.Assembly.viewFiresA
#print axioms BorrowCheck.BC.Assembly.viewFiresAQ
#print axioms BorrowCheck.BC.Assembly.guardsOfViewFires
#print axioms BorrowCheck.BC.Assembly.loanCancelBridge
#print axioms BorrowCheck.BC.Assembly.globalCoverageA
end Audit
