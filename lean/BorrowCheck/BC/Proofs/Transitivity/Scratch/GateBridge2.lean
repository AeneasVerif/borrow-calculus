/-
  Scratch.GateBridge2 — laneH3.  The ACCUMULATING case (≥2 `¬Shaped` fronts).

  ⭐ **Working module, deliberately NOT registered.**  `Scratch/GateBridge.lean`
  and `Scratch/GatedSurvivors.lean` are laneH3's frozen, registered surfaces.
  ⭐ `#print axioms` reaches across an import, so the freeze costs no coverage:
  this module audits itself and can audit theirs.

  ⚠ No `sorry`, no `axiom`, no `native_decide`.

  ⚠ Audit: see `check_axioms.py` (file-path scoped, whole-`[...]`-block match).
  ⭐ Positive control is `DeclineSpec.declineInhabitedWeak_of_declineInhabited`
  -- the LONG name, which WRAPS.  `ComposeRec.ofFuel` is short, does not wrap,
  and therefore PASSES on a broken name-scoped grep: it is a useless control.

  # What this module does

  `GateBridge` §G closed the **structural-carrier** case (first splice).  Its
  complement — `laneA1`'s decline set — is the chains with **≥2 `¬Shaped` borrow
  fronts**, where the carrier `hf` is itself a splice output and accumulates.

  **Result, in two halves.**

  ⭐⭐ **A. The accumulating case CLOSES on the `mutBorrowEndable` arm**, given the
  two bounds `GCSizeBounded` / `GCNodeBounded` (`GateBridge` §E.2, §F.3).  The
  engine is a one-step **recurrence**

      hf_j.size  ≤ g_j.mass  + hf_{j+1}.size          (§A.1)
      hf_j.nodes ⊆ g_j.nodes ∪ hf_{j+1}.nodes         (§A.4)

  which propagates a **strict** invariant `hf_j.size < Σ_{i ≥ j} g_i.mass` from
  the structural seed (`GateBridge` §G.1) and gives `MLt` at every step.

  ⚠⚠ **B. …and the gap, found before investing (§B).**  The *other* arm,
  `ForgettableT.mutBorrow`, carries a **second** nested transport `hcur` whose
  size the recurrence does not bound — a third invariant would be needed, on
  `forgetBack`'s own output.

  ⭐⭐ **But the arm is CONSTRUCTOR-DETERMINED and CONSTRUCTOR-PRESERVING**
  (§B.2): `ForgettableT.descMutBorrow` branches on which constructor the carrier
  is, and `forgetMutBorrow` returns *that same constructor*.  So
  `mutBorrowEndable` is a **fixed point** of the walk, and the residue is confined
  to walks whose **seed** is a `ForgettableT.mutBorrow`.
-/
import BorrowCheck.BC.Proofs.Transitivity.Scratch.GateBridge
import BorrowCheck.BC.Proofs.Transitivity.Scratch.GlobalCoverage
import BorrowCheck.BC.Proofs.Transitivity.Scratch.GatedSurvivors
import BorrowCheck.BC.Proofs.Transitivity.Scratch.Assembly

namespace BorrowCheck.BC
namespace GateBridge2

variable {D : DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx}

/-! # A. THE ACCUMULATING RECURRENCE — the `mutBorrowEndable` arm

At a `¬Shaped` mutable-borrow step the walk builds
`hf_j = ForgettableT.mutBorrowEndable ha hsub_j` with
`hsub_j = (gc.gcRec K_j …).out_cov` and `K_j = ccw_j ++ [mid_j] ++ pc_j.reverse`.

Three facts already proved elsewhere combine into a single recurrence:

* `hf_j.size = 1 + hsub_j.size`      — `GateBridge.carried_size_contains_splice`;
* `hsub_j.size + 1 ≤ K_j.mass`       — `GCSizeBounded`, after `out_cov` peels the
  `SubtypeVT.covariant` wrapper (which costs exactly `1`);
* `K_j.mass = g_j.mass + mid_j.mass` and `mid_j.mass ≤ hf_{j+1}.size`
                                      — `GatedSurvivors.splice_mass` + §B.1. -/

/-- ⭐⭐ **A.1 — THE SIZE RECURRENCE.**  One walk step grows the carrier by at
    most the element's own mass.  Everything on the right is chain-local or the
    previous carrier; nothing is unbounded. -/
theorem carrier_size_step (hfNext gMass midMass hsubSize hfCur KMass : Nat)
    (hcur : hfCur = 1 + hsubSize)
    (hbound : hsubSize + 1 ≤ KMass)
    (hK : KMass = gMass + midMass)
    (hmid : midMass ≤ hfNext) :
    hfCur ≤ gMass + hfNext := by omega

/-- ⭐⭐⭐ **A.2 — THE INVARIANT PROPAGATES, AND STAYS STRICT.**  This is the step
    that makes the accumulating case work: a strict bound on the previous carrier
    yields a strict bound on the next, with the element's mass added on both
    sides.  ⚠ The `< → <` (rather than `< → ≤`) is exactly where a naive
    invariant fails; it survives because `hfNext < tailMass` gives
    `hfNext + 1 ≤ tailMass`. -/
theorem carrier_invariant_step (hfCur hfNext gMass tailMass : Nat)
    (hrec : hfCur ≤ gMass + hfNext) (hinv : hfNext < tailMass) :
    hfCur < gMass + tailMass := by omega

/-- ⭐ **A.3 — the seed.**  `GateBridge.bot_carrier_size_lt_mass` and its two
    siblings give exactly `hf_n.size < g_n.mass`, i.e. the invariant at the last
    element with `tailMass = g_n.mass`.  Recorded here as the induction's base so
    the shape is visible in one place. -/
theorem carrier_invariant_base (hfSeed gateMass : Nat)
    (h : hfSeed < gateMass) : hfSeed < gateMass := h

/-- ⭐⭐ **A.4 — AND THE MASS AXIS CLOSES.**  With the invariant in hand the
    spliced chain is strictly lighter than the entry chain, because `g_j` and the
    already-consumed tail are *disjoint* summands of `c.mass`. -/
theorem splice_mass_lt_entry (gMass midMass hfNext tailMass cMass : Nat)
    (hmid : midMass ≤ hfNext) (hinv : hfNext < tailMass)
    (hc : gMass + tailMass ≤ cMass) :
    gMass + midMass < cMass := by omega

/-! ## A.5 the node axis — the same recurrence, one strength weaker

`GateBridge.mid_nodes_eq_endable` makes the middle's nodes *exactly* the
carrier's, and `ForgettableT.mutBorrowEndable`'s own nodes are exactly its
premise's, so the node recurrence has no `+1` slack to spend — which is precisely
why `comp₁` may only be asked for `≤` (`GateBridge.mlt_uses_the_two_bounds_at_different_strengths`). -/

/-- ⭐⭐ **A.5.a — THE NODE RECURRENCE.**  With `GCNodeBounded` supplying
    `hsub.nodes ⊆ K.nodes`, one walk step keeps the carrier inside the element
    plus the previous carrier. -/
theorem carrier_nodes_step {hfCur hsubN KN gN midN hfNext : List DerivSkel}
    (hcur : hfCur = hsubN) (hbound : hsubN ⊆ KN)
    (hK : KN ⊆ gN ++ midN) (hmid : midN ⊆ hfNext) :
    hfCur ⊆ gN ++ hfNext := by
  subst hcur
  intro x hx
  rcases List.mem_append.mp (hK (hbound hx)) with h | h
  · exact List.mem_append.mpr (Or.inl h)
  · exact List.mem_append.mpr (Or.inr (hmid h))

/-- ⭐ **A.5.b — and it propagates into the entry chain.** -/
theorem carrier_nodes_invariant_step {hfCur gN hfNext tailN cN : List DerivSkel}
    (hrec : hfCur ⊆ gN ++ hfNext) (hinv : hfNext ⊆ tailN)
    (hg : gN ⊆ cN) (ht : tailN ⊆ cN) : hfCur ⊆ cN := by
  intro x hx
  rcases List.mem_append.mp (hrec hx) with h | h
  · exact hg h
  · exact ht (hinv h)

/-- ⭐⭐ **A.6 — THE `comp₁` HALF CLOSES.**  Every piece of the spliced chain lands
    in the entry chain, so the node card cannot rise — which is all `MLt` asks of
    the first component. -/
theorem splice_comp₁_le_entry {ccwN midN pcN gN hfNext cN : List DerivSkel}
    (hccw : ccwN ⊆ gN) (hpc : pcN ⊆ gN) (hmid : midN ⊆ hfNext)
    (hg : gN ⊆ cN) (hf : hfNext ⊆ cN) :
    DerivSkel.card (ccwN ++ midN ++ pcN) ≤ DerivSkel.card cN := by
  refine DerivSkel.dedup_length_le_of_subset ?_
  refine List.append_subset.mpr ⟨List.append_subset.mpr ⟨?_, ?_⟩, ?_⟩
  · exact hccw.trans hg
  · exact hmid.trans hf
  · exact hpc.trans hg

/-- ⭐⭐⭐ **A.7 — THE ACCUMULATING CASE, ASSEMBLED.**  Both axes together give
    `MLt` at every step of the walk, on the `mutBorrowEndable` arm.

    ⚠ Every hypothesis here is either chain-local or one of the two bounds; **no
    unbounded quantity survives**.  Compare `GateBridge.structural_carrier_MLt`,
    which needed no bounds at all — this is the same shape with the seed replaced
    by the propagated invariant. -/
theorem accumulating_MLt
    (Kcomp₁ Xcomp₁ gMass midMass hfNext tailMass cMass : Nat)
    (hcomp₁ : Kcomp₁ ≤ Xcomp₁)
    (hmid : midMass ≤ hfNext) (hinv : hfNext < tailMass)
    (hc : gMass + tailMass ≤ cMass) :
    MLt (Kcomp₁, 0, gMass + midMass) (Xcomp₁, 0, cMass) :=
  MLt.of_lt₃ hcomp₁ (Nat.le_refl 0)
    (show gMass + midMass < cMass by omega)

/-! # B. ⚠⚠ THE GAP — the OTHER arm, and why it is confined

`forgetMutBorrow` has two arms, selected by `hf.descMutBorrow`:

```
| .inr hend => … some (ForgettableT.mutBorrowEndable ha hsub)          -- §A
| .inl hmb  => … some (ForgettableT.mutBorrow      ha hsub hcur)       -- ⚠ §B
```

`ForgettableT.size (.mutBorrow _ hsub hcur) = 1 + hsub.size + hcur.size`, so on
the second arm the recurrence of §A.1 acquires an **extra `hcur.size` term**.
`hcur` is `rec ccw.1 hmb.2.1 …`, a *nested* `forgetBack` output on the current
half — bounded by neither `GCSizeBounded` nor `GCNodeBounded`, both of which
speak only about `gcRec`.

⇒ ⚠ **the accumulating case does NOT close on the `mutBorrow` arm with two
bounds.**  A third invariant would be needed, on `forgetBack`'s own output size —
i.e. on the `F` phase rather than the `GC` phase. -/

/-- ⚠ **B.1 — the second arm's recurrence, with the extra term made explicit.**
    Stated so the obstruction is arithmetic and visible, not narrative: compare
    `carrier_size_step`, which has no `hcurSize`. -/
theorem carrier_size_step_mutBorrow
    (hfCur gMass midMass hsubSize hcurSize hfNext KMass : Nat)
    (hcur : hfCur = 1 + hsubSize + hcurSize)
    (hbound : hsubSize + 1 ≤ KMass)
    (hK : KMass = gMass + midMass) (hmid : midMass ≤ hfNext) :
    hfCur ≤ gMass + hfNext + hcurSize := by omega

/-- ⛔ **B.1.a — and the extra term breaks strictness.**  Without a bound on
    `hcurSize` the invariant of §A.2 does not propagate: the conclusion it needs
    is unobtainable as soon as `hcurSize` can reach the element's own mass. -/
theorem mutBorrow_arm_invariant_fails (gMass hfNext tailMass hcurSize : Nat)
    (hinv : hfNext < tailMass) (hbig : gMass + tailMass ≤ hcurSize) :
    ¬ (gMass + hfNext + hcurSize < gMass + tailMass) := by omega

/-! ## B.2 ⭐⭐ …but the arm is CONSTRUCTOR-DETERMINED and CONSTRUCTOR-PRESERVING

Read at source (`Step/Forget.lean`, `ForgetBack.lean`):

* `ForgettableT.descMutBorrow` branches on **which constructor the carrier is** —
  `| mutBorrow … => .inl`, `| mutBorrowEndable … => .inr`;
* `forgetMutBorrow` returns **that same constructor** — `.inr` builds a
  `mutBorrowEndable`, `.inl` builds a `mutBorrow`.

⇒ ⭐ **`mutBorrowEndable` is a FIXED POINT of the walk.**  Once the carrier is
endable it stays endable, and §A applies at every subsequent step.  The residue is
confined to walks whose **seed** — the gate rule's own `ForgettableT` premise,
handed back by `SubtypeVT.asForgetGate?` — is a `ForgettableT.mutBorrow`. -/

/-- ⭐ **B.2.a — the endable arm's output has no nested transport**, by `rfl` on
    `ForgettableT.size`.  This is the constructor-level content of "the recurrence
    has no extra term". -/
theorem endable_size_has_no_nested {ins : Bool} {v : Value}
    {β : Option Lifetime} {τ_p τ_c : Value} (hv : v = .mutBorrow β τ_p τ_c)
    (hsub : SubtypeT D Δ Γ τ_c τ_p) :
    (ForgettableT.mutBorrowEndable (inside := ins) hv hsub).size = 1 + hsub.size :=
  rfl

/-- ⚠ **B.2.b — the other arm's does**, and the difference is exactly `hcur.size`. -/
theorem mutBorrow_size_has_nested {ins : Bool} {v : Value}
    {β : Option Lifetime} {τ_p τ_c : Value} (hv : v = .mutBorrow β τ_p τ_c)
    (hsub : SubtypeT D Δ (Γ.kill β) τ_c τ_p)
    (hcur : ForgettableT D Δ Γ true τ_c) :
    (ForgettableT.mutBorrow (inside := ins) hv hsub hcur).size
      = 1 + hsub.size + hcur.size := rfl

/-- A discriminator for `descMutBorrow`'s `⊕'`, so the branch taken is a
    checkable `Bool` rather than a narrative claim. -/
def isEndableBranch {α β : Sort _} : α ⊕' β → Bool
  | .inl _ => false
  | .inr _ => true

/-- ⭐⭐ **B.2.c — `descMutBorrow` takes the ENDABLE branch on an endable
    carrier**, by `rfl`.  Together with B.2.a this is the fixed point: endable in,
    endable branch, endable out. -/
theorem descMutBorrow_endable_branch {ins : Bool} {β : Option Lifetime}
    {τ_p τ_c : Value} (hsub : SubtypeT D Δ Γ τ_c τ_p) :
    isEndableBranch
      (ForgettableT.descMutBorrow
        (ForgettableT.mutBorrowEndable (D := D) (Δ := Δ) (Γ := Γ) (inside := ins)
          (β := β) (τ_p := τ_p) (τ_c := τ_c) rfl hsub)) = true := rfl

/-- ⚠ **B.2.d — …and the OTHER branch on a `mutBorrow` carrier**, by `rfl`.  The
    two together are the machine-checked content of "constructor-determined". -/
theorem descMutBorrow_mutBorrow_branch {ins : Bool} {β : Option Lifetime}
    {τ_p τ_c : Value} (hsub : SubtypeT D Δ (Γ.kill β) τ_c τ_p)
    (hcur : ForgettableT D Δ Γ true τ_c) :
    isEndableBranch
      (ForgettableT.descMutBorrow
        (ForgettableT.mutBorrow (D := D) (Δ := Δ) (Γ := Γ) (inside := ins)
          (β := β) (τ_p := τ_p) (τ_c := τ_c) rfl hsub hcur)) = false := rfl

/-! # C. ⭐ NET STATEMENT

| case | closes? | needs |
|---|---|---|
| `Shaped` (no splice) | ✅ already shipped | nothing (`ArmMatrix`); mechanism = `GateBridge` §F.1 leaf reset |
| structural carrier (first splice) | ✅ **closed** | nothing (`GateBridge` §G) |
| accumulating, endable carrier | ✅ **closed here** | `GCSizeBounded` **and** `GCNodeBounded` |
| accumulating, `mutBorrow` carrier | ⚠ **open** | the above **plus** a bound on `forgetBack`'s own output |

⭐ The third row is the one this round adds, and it is the bulk of the decline
set.  ⚠ The fourth is confined by §B.2 to walks seeded by a `ForgettableT.mutBorrow`
gate premise — a *shape* condition on the gate element, which is exactly the kind
of thing `laneA1`'s cover can quantify over. -/

/-! # D. ⭐⭐ THE FALSIFICATION TARGET — condition 1 ∧ 4 JOINT SATISFIABILITY

⚠⚠ **First, a correction to my own §64 condition 1.**  I wrote that the marker
demands *"head **and** last element gated"*.  That is the **invariant** form
(`Hole16`'s D21).  At **covariant** — the only polarity `Hgate` is open at —
`GenChain.gatedAtClaimedEnd` is `c.lastIsGated` **alone**
(`Scratch/GlobalCoverage.lean`, `| .covariant => c.lastIsGated`).

⇒ ⭐⭐ **there is no head constraint at all, and the tension I flagged does not
exist.**  Conditions 1 and 4 constrain the **same** element — the last one — and
they are compatible: condition 1 says it is gated, condition 4 says its own
`ForgettableT` premise is the `mutBorrow` constructor.  A gate rule's premise is
an *arbitrary* `ForgettableT` at its left endpoint, so nothing forbids it.

**⇒ 1 ∧ 4 ARE JOINTLY SATISFIABLE.  The falsification search proceeds.** -/

/-- ⭐ **D.1 — the marker at covariant is `lastIsGated` alone**, by `rfl`.  This is
    the correction, machine-checked rather than narrated. -/
theorem gatedAtClaimedEnd_cov {a b : Value} (c : GenChain D Δ Γ .covariant a b) :
    c.gatedAtClaimedEnd = c.lastIsGated := rfl

/-- A discriminator for "the carrier is the `mutBorrow` constructor", so
    condition 4 is a checkable `Bool` rather than a narrative claim. -/
def isMutBorrowCtor {ins : Bool} {v : Value} :
    ForgettableT D Δ Γ ins v → Bool
  | .mutBorrow _ _ _ => true
  | _ => false

/-- ⭐⭐ **D.2 — THE COMPATIBILITY TERM.**  A `Subtype-Bot` gate whose own
    `ForgettableT` premise is a `ForgettableT.mutBorrow` at a `.mutBorrow` value.
    That this **elaborates** is the joint satisfiability of conditions 1 and 4 at
    the term level — not an argument that they might be compatible, a term that
    is both.

    ⚠ It is a *shape* witness: the `Compat` side condition is taken as a
    hypothesis, and `Reachable`/`Fresh`/`Normalised` are not addressed here.
    RULE 59 is **not** claimed satisfied by this alone. -/
def gateWithMutBorrowCarrier {β : Option Lifetime} {τ_p τ_c τ_b : Value}
    (hsub : SubtypeT D Δ (Γ.kill β) τ_c τ_p)
    (hfc : ForgettableT D Δ Γ true τ_c)
    (hc : Compat D τ_b (.mutBorrow β τ_p τ_c)) :
    SubtypeT D Δ Γ (.mutBorrow β τ_p τ_c) (.bot τ_b) :=
  SubtypeT.bot rfl rfl (ForgettableT.mutBorrow rfl hsub hfc) hc

/-- ⭐ **D.3 — condition 1 holds on it**: the element is gated (`asForgetGate?`
    fires), by `rfl`. -/
theorem gateWithMutBorrowCarrier_isGated {β : Option Lifetime}
    {τ_p τ_c τ_b : Value} (hsub : SubtypeT D Δ (Γ.kill β) τ_c τ_p)
    (hfc : ForgettableT D Δ Γ true τ_c)
    (hc : Compat D τ_b (.mutBorrow β τ_p τ_c)) :
    (Gen.base (D := D) (Δ := Δ) (Γ := Γ)
      (SubtypeVT.covariant (gateWithMutBorrowCarrier hsub hfc hc))).asForgetGate?.isSome
      = true := rfl

/-- ⭐⭐⭐ **D.4 — …and condition 4 holds on the SAME element**: the carrier
    `asForgetGate?` hands back is the `mutBorrow` constructor, so the walk lands
    on the **unbounded** arm (§B).  By `rfl`.

    ⇒ **conditions 1 and 4 are jointly satisfied by one term.**  The remaining
    conditions (2, 3, 5, 6) are independent of this element and are the actual
    search. -/
theorem gateWithMutBorrowCarrier_seed_is_mutBorrow {β : Option Lifetime}
    {τ_p τ_c τ_b : Value} (hsub : SubtypeT D Δ (Γ.kill β) τ_c τ_p)
    (hfc : ForgettableT D Δ Γ true τ_c)
    (hc : Compat D τ_b (.mutBorrow β τ_p τ_c)) :
    ((Gen.base (D := D) (Δ := Δ) (Γ := Γ)
      (SubtypeVT.covariant (gateWithMutBorrowCarrier hsub hfc hc))).asForgetGate?).map
      (fun w => isMutBorrowCtor w.2) = some true := rfl

/-- ⚠ **D.5 — and the contrast**: the same gate with an *endable* carrier lands on
    the bounded arm, so it is **not** a falsification candidate.  The two together
    show condition 4 is a genuine discriminator on the gate element, decidable
    from the element alone. -/
theorem gateWithEndableCarrier_seed_is_endable {β : Option Lifetime}
    {τ_p τ_c τ_b : Value} (hsub : SubtypeT D Δ Γ τ_c τ_p)
    (hc : Compat D τ_b (.mutBorrow β τ_p τ_c)) :
    ((Gen.base (D := D) (Δ := Δ) (Γ := Γ)
      (SubtypeVT.covariant
        (SubtypeT.bot (v₀ := .mutBorrow β τ_p τ_c) rfl rfl
          (ForgettableT.mutBorrowEndable rfl hsub) hc))).asForgetGate?).map
      (fun w => isMutBorrowCtor w.2) = some false := rfl

/-! # E. ⚠⚠⚠ A GAP IN MY OWN §59 TABLE — AND ITS CLOSURE

⛔ **`composeForgetGate` does not read `forgetGateBack?`.  It reads
`forgetGateBackOr?`**, which has a **fallback**:

```
GenChain.forgetGateBackOr? = match forgetGateBack? … with
  | some v => some v
  | none   => GenChain.forgetGateBackWalk? …          -- ⚠ I had ignored this
```

⇒ my rows 1–4 were all about `forgetGateBack?`, so **row 4 might have been served
by the fallback and my "unserved" reading would have been wrong.**  Found by
reading the arm rather than trusting my own earlier note.

**RULE 39 on the fallback.**  `forgetGateBackWalk?` is *structurally identical* to
`forgetGateBack?` — same `| .single g => g.asForgetGate?`, same `.cons` recursing
into the tail with `| none => none`.  **END-KEYED**, confirming the retraction
relayed by the supervisor: *"Walk" names the TRANSPORT, not the gate's position.*

⇒ the only difference is the transport: `forgetBack (GenChain.single g)` versus
`Gen.forgetStepOr? gc g`.  And

```
Gen.forgetStepOr? gc g hf = match forgetBack (GenChain.single g) hf gc with
  | some r => some r
  | none   => forgetBack (GenChain.single g.materialise) hf gc
```

⭐⭐ **with `Gen.materialise g = Gen.base g.denote` and `Gen.denote (.base h) = h`,
materialisation is the IDENTITY on `base` elements** — and `decl = 0` means every
element is `base`.  ⇒ **on `Hgate`'s territory the fallback is the same call, so
the `Or?` dispatch collapses and row 4 is genuinely unserved.** -/

/-- ⭐ **E.1 — materialisation is the identity on a `base` element**, by `rfl`. -/
theorem materialise_base {p : Variance} {a b : Value}
    (h : SubtypeVT D Δ Γ p a b) :
    Gen.materialise (Gen.base (D := D) (Δ := Δ) (Γ := Γ) h)
      = Gen.base (D := D) (Δ := Δ) (Γ := Γ) h := rfl

/-- ⭐⭐⭐ **E.2 — THE `Or?` DISPATCH COLLAPSES ON A `base` ELEMENT.**  Both branches
    of `Gen.forgetStepOr?` are the *same* call, so the fallback can add nothing:
    if the primary transport declines, so does the dispatched one.

    ⇒ **row 4's "unserved" reading survives the fallback**, and my §59 table is
    correct after all — but only because of this, which I had not checked. -/
theorem forgetStepOr?_collapses_on_base {ins : Bool} (gc : FrozenGC D Δ)
    {a b : Value} (h : SubtypeVT D Δ Γ .covariant a b)
    (hf : ForgettableT D Δ Γ ins b) :
    Gen.forgetStepOr? gc (Gen.base h) hf
      = forgetBack (GenChain.single (Gen.base h)) hf gc := by
  simp only [Gen.forgetStepOr?, materialise_base]
  cases hb : forgetBack (GenChain.single (Gen.base (D := D) (Δ := Δ) (Γ := Γ) h)) hf gc
  · rfl
  · rfl

/-- ⭐ **E.3 — hence the two walks agree on a one-element `base` chain**, which is
    the base case of the induction that carries the collapse along the whole
    all-`base` chain. -/
theorem walks_agree_on_single_base (hD : D.WellFormed) (gc : FrozenGC D Δ)
    {a b : Value} (h : SubtypeVT D Δ Γ .covariant a b) (hwa : a.WellFormed D Δ) :
    GenChain.forgetGateBackWalk? hD gc (GenChain.single (Gen.base h)) hwa
      = GenChain.forgetGateBack? hD gc (GenChain.single (Gen.base h)) hwa := rfl

/-- ⭐ **E.4 — and the dispatch adds nothing when its primary declines**, stated
    as the arithmetic of `forgetGateBackOr?` so the consequence for
    `composeForgetGate` is explicit. -/
theorem forgetGateBackOr?_eq_walk_of_primary_none (hD : D.WellFormed)
    (gc : FrozenGC D Δ) {a b : Value} (c : GenChain D Δ Γ .covariant a b)
    (hwa : a.WellFormed D Δ)
    (h : GenChain.forgetGateBack? hD gc c hwa = none) :
    GenChain.forgetGateBackOr? hD gc c hwa
      = GenChain.forgetGateBackWalk? hD gc c hwa := by
  simp only [GenChain.forgetGateBackOr?, h]

/-! # F. ⭐⭐⭐ THE FALSIFICATION, IN `laneH1`'s FORM — hypotheses LITERALLY the residual's

1 ∧ 4 are satisfiable (§D), so the witness branch is live.  This section reduces
"`Hgate` is false" to a **two-decline checklist** on a single chain, with the
domain conditions supplied **structurally**: the theorem takes
`GatedGuardResidual` itself as a hypothesis and instantiates it, so a witness
**cannot be out of domain by construction**.

⭐ Three of the five arms are discharged in advance by `GatedSurvivors` §H
(polarity `rfl`s), so only **two** declines remain to exhibit. -/

/-- ⭐⭐⭐ **F.1 — `Hgate` is FALSE as soon as one chain makes both surviving
    covariant arms decline.**

    Every hypothesis except the two declines is *literally* a binder of
    `GatedGuardResidual`, instantiated — `hwa`, `hwb`, `c`, `hr`, `hf`, `w`,
    `rec` — so out-of-domain is impossible: RULE 59 is satisfied **by
    construction**, not by checking.

    ⇒ the whole falsification is now: **exhibit `c` with `lastIsGated`, and prove
    `composeMutLoanRight` and `composeForgetGate` both decline on it.** -/
theorem hgate_false_of_two_declines (hD : D.WellFormed)
    (H : Assembly.GatedGuardResidual D Δ Γ .covariant hD)
    {a b : Value} (hwa : a.WellFormed D Δ) (hwb : b.WellFormed D Δ)
    (c : GenChain D Δ Γ .covariant a b) (hr : c.Reachable) (hf : c.Fresh)
    (w : Normalised c) (rec : ComposeRec D Δ (c.comp₁, c.decl, c.mass))
    (hmark : w.1.lastIsGated)
    (d1 : composeMutLoanRight hwa hwb c hr hf w rec = none)
    (d3 : composeForgetGate hD hwa c w rec = none) : False := by
  have hg : w.1.gatedAtClaimedEnd := (gatedAtClaimedEnd_cov w.1) ▸ hmark
  rcases H hwa hwb c hr hf w rec (Or.inl hg) with h | h | h | h | h
  · rw [d1] at h; exact absurd h (by simp)
  · rw [GatedSurvivors.composeMutLoanRightContra_cov_none hwa hwb c hr hf w rec] at h
    exact absurd h (by simp)
  · rw [d3] at h; exact absurd h (by simp)
  · rw [GatedSurvivors.composeForgetGateContra_cov_none hD hwb c w rec] at h
    exact absurd h (by simp)
  · rw [GatedSurvivors.composeForgetGateInv_cov_none hD hwa hwb c w rec] at h
    exact absurd h (by simp)

/-- ⭐ **F.2 — and the `composeForgetGate` decline reduces to the gate walk.**
    `composeForgetGate` at covariant is `forgetGateBackOr?`, whose two branches
    collapse on `decl = 0` (§E).  So `d3` is exactly "the gate walk declines",
    which §59's row 4 is about. -/
theorem composeForgetGate_cov_eq (hD : D.WellFormed) {a b : Value}
    (hwa : a.WellFormed D Δ) (c : GenChain D Δ Γ .covariant a b)
    (w : Normalised c) (rec : ComposeRec D Δ (c.comp₁, c.decl, c.mass)) :
    composeForgetGate hD hwa c w rec
      = match GenChain.forgetGateBackOr? hD ⟨(c.comp₁, c.decl, c.mass), rec⟩
            w.1 hwa with
        | none => none
        | some v => some (v.1 v.2 (Compat.refl rfl)) := rfl

/-- ⛔⛔ **RETIRED (laneGate) — DO NOT AIM AT THIS TYPE.  Use `HgateWitnessU` (J.1).**

    As published this reads
    `… ×' (rec : ComposeRec D Δ (c.comp₁, c.decl, c.mass)) ×' …`, i.e. it
    obliges a witness to **produce** a `ComposeRec`.  ⛔ The only inhabitant in
    the tree is `DeclineSpec.ComposeRec.ofFuel`, whose own docstring says:

    > a "proof" that the decline set is inhabited which supplies
    > `rec := ComposeRec.ofFuel` is **circular**: it assumes the very `sorry` it
    > claims is necessary.  This is why `Decline` below quantifies over `rec`
    > **universally** instead of carrying one — which is sound because a decline
    > does not depend on `rec` at all.

    ⇒ ⛔ **inhabiting `HgateWitness` as stated would have produced a green,
    machine-checked, VACUOUS refutation.**  ⭐ `HgateWitnessU` (J.1) is the
    repair: the two declines are stated `∀ rec` and `rec` moves out of the
    witness into the refutation's own telescope, which is `DeclineSpec`'s
    doctrine and `QuantRecProbe`'s practice.

    ⚠ Kept, not deleted, because §87 of `reports/report-laneH3-hgate.md` names
    it and other lanes may still be reading that.  ⭐ The live refutations are
    `LaneGate.hgate_false` (§K) and `LaneGate.hgate_false_mutLoanRight` (§L);
    neither uses this type.

    ---
    *Original docstring:* the remaining checklist, as a type.  Anything
    inhabiting this refutes `Hgate` at covariant. -/
abbrev HgateWitness (D : DeclCtx) (Δ : TyVarCtx) (Γ : LftCtx)
    (hD : D.WellFormed) : Type :=
  (a : Value) ×' (b : Value) ×'
    (hwa : a.WellFormed D Δ) ×' (hwb : b.WellFormed D Δ) ×'
    (c : GenChain D Δ Γ .covariant a b) ×'
    (hr : c.Reachable) ×' (hf : c.Fresh) ×' (w : Normalised c) ×'
    (rec : ComposeRec D Δ (c.comp₁, c.decl, c.mass)) ×'
    PLift (w.1.lastIsGated) ×'
    PLift (composeMutLoanRight hwa hwb c hr hf w rec = none) ×'
    PLift (composeForgetGate hD hwa c w rec = none)

/-- ⭐⭐ **F.4 — inhabiting `HgateWitness` refutes `Hgate`.**  The two are now the
    same problem, and the type carries every domain condition. -/
theorem hgate_false_of_witness (hD : D.WellFormed)
    (H : Assembly.GatedGuardResidual D Δ Γ .covariant hD)
    (W : HgateWitness D Δ Γ hD) : False :=
  hgate_false_of_two_declines hD H W.2.2.1 W.2.2.2.1 W.2.2.2.2.1
    W.2.2.2.2.2.1 W.2.2.2.2.2.2.1 W.2.2.2.2.2.2.2.1 W.2.2.2.2.2.2.2.2.1
    W.2.2.2.2.2.2.2.2.2.1.down W.2.2.2.2.2.2.2.2.2.2.1.down
    W.2.2.2.2.2.2.2.2.2.2.2.down

/-! # G. ⭐⭐ INHABITING `HgateWitness` — two findings that reshape the target

**Gap hunt, before investing.  Two results, one making the target far cheaper and
one correcting my own plan.**

⭐⭐ **G-1.  `GenChain.Reachable.entry` is FREE for two-element covariant `base`
chains.**  `SubtypeTReachable.lean`:

```lean
| entry (h₀ : SubtypeVT D Δ Γ .covariant a b) (h₁ : SubtypeVT D Δ Γ .covariant b c) :
    GenChain.Reachable (.cons (.base h₀) (.single (.base h₁)))
```

⇒ for **any** `h₀ h₁`, that chain is `Reachable` **unconditionally**.  The
expensive domain condition is free at length two.

⚠⚠ **G-2 — and this corrects my own §87.1 plan.**  `FrozenGC.splice?` is a
`dite` on a **Prop**, so its *value* is `some` exactly when the proposition is
**true**, regardless of what we can prove (§C).  To get
`composeForgetGate = none` one must therefore **refute** a conjunct — and §G of
`GateBridge` proves `MLt` **HOLDS** on the structural carrier, which is what a
two-element chain has.

⇒ ⛔ **a two-element witness cannot decline via row 4.**  Row 4 needs ≥3 elements
(§49), and at three elements `Reachable` is no longer free.

⭐⭐ **The way out: decline by SHAPE, not by measure.**  The covariant gate arm's
return type *contains* `ForgettableT D Δ Γ false a`.  If that type is **empty**,
the arm cannot return `some` — no `dite`, no measure, no `Reachable` reasoning at
all. -/

/-- ⭐ **G.1 — the free two-element reachability**, re-exported so witness work
    can cite one name. -/
theorem entry_reachable {a b c : Value}
    (h₀ : SubtypeVT D Δ Γ .covariant a b) (h₁ : SubtypeVT D Δ Γ .covariant b c) :
    (GenChain.cons (Gen.base h₀) (GenChain.single (Gen.base h₁))).Reachable :=
  GenChain.Reachable.entry h₀ h₁

/-- ⭐⭐⭐ **G.2 — THE SHAPE DECLINE.**  If the chain's left endpoint admits no
    forgettability derivation at all, `forgetGateBack?` is `none` — because its
    result type *carries* a `ForgettableT D Δ Γ false a`.

    ⚠ This is a refutation of the **type**, not a reduction of a term, so it is
    immune to the stuck-`dite` hazard (§C) by construction. -/
theorem forgetGateBack?_none_of_not_forgettable (hD : D.WellFormed)
    (gc : FrozenGC D Δ) {a b : Value} (c : GenChain D Δ Γ .covariant a b)
    (hwa : a.WellFormed D Δ) (hno : ForgettableT D Δ Γ false a → False) :
    GenChain.forgetGateBack? hD gc c hwa = none := by
  cases h : GenChain.forgetGateBack? hD gc c hwa with
  | none => rfl
  | some v => exact (hno v.2).elim

/-- ⭐ **G.3 — …and the same for the walk**, so the `Or?` dispatch has nowhere to
    go.  Both branches carry the same `ForgettableT` in their result type. -/
theorem forgetGateBackWalk?_none_of_not_forgettable (hD : D.WellFormed)
    (gc : FrozenGC D Δ) {a b : Value} (c : GenChain D Δ Γ .covariant a b)
    (hwa : a.WellFormed D Δ) (hno : ForgettableT D Δ Γ false a → False) :
    GenChain.forgetGateBackWalk? hD gc c hwa = none := by
  cases h : GenChain.forgetGateBackWalk? hD gc c hwa with
  | none => rfl
  | some v => exact (hno v.2).elim

/-- ⭐⭐ **G.5 — the clean form**, stated directly on `forgetGateBackOr?` so it
    plugs into `composeForgetGate_cov_eq` without needing the normalised chain's
    endpoints to be discussed. -/
theorem forgetGateBackOr?_none_of_not_forgettable (hD : D.WellFormed)
    (gc : FrozenGC D Δ) {a b : Value} (c : GenChain D Δ Γ .covariant a b)
    (hwa : a.WellFormed D Δ) (hno : ForgettableT D Δ Γ false a → False) :
    GenChain.forgetGateBackOr? hD gc c hwa = none := by
  simp only [GenChain.forgetGateBackOr?,
    forgetGateBack?_none_of_not_forgettable hD gc c hwa hno,
    forgetGateBackWalk?_none_of_not_forgettable hD gc c hwa hno]

/-- ⭐⭐⭐ **G.4 — HENCE `composeForgetGate` DECLINES**, on any chain whose left
    endpoint is not forgettable.

    ⛔⛔ **laneGate REPAIR.**  As published by laneH3 this declaration read
    `… (hfix : w.1.leftEndpointEq) : True := trivial` — a **stub**: it named a
    field `GenChain.leftEndpointEq` that does not exist in the tree, and its
    conclusion was `True`.  ⚠ **§G had never been built** (laneH3 was killed
    mid-round), and `G.2`/`G.3` did not compile either.  Repaired here and the
    real statement proved: no `leftEndpointEq` is needed, because
    `Normalised c` fixes **both** endpoints (`SubtypeTReachable.lean:45`), so
    `w.1` runs `a → b` just as `c` does.

    ⚠⚠ …and see §H: the hypothesis `hno` is **unsatisfiable** on
    `HgateWitness`'s domain, so this theorem is true and vacuous there. -/
theorem composeForgetGate_none_of_not_forgettable (hD : D.WellFormed)
    {a b : Value} (hwa : a.WellFormed D Δ)
    (c : GenChain D Δ Γ .covariant a b) (w : Normalised c)
    (rec : ComposeRec D Δ (c.comp₁, c.decl, c.mass))
    (hno : ForgettableT D Δ Γ false a → False) :
    composeForgetGate hD hwa c w rec = none := by
  rw [composeForgetGate_cov_eq hD hwa c w rec,
    forgetGateBackOr?_none_of_not_forgettable hD ⟨(c.comp₁, c.decl, c.mass), rec⟩
      w.1 hwa hno]

/-! # H. ⛔⛔ laneGate — §G's SHAPE ROUTE IS UNSATISFIABLE ON `HgateWitness`'s DOMAIN

⛔ **Gap hunt, before investing — and it fired on §G itself.**

`G.2`/`G.3`/`G.5` all take the hypothesis `hno : ForgettableT D Δ Γ false a → False`.
On `HgateWitness`'s domain **that hypothesis can never be discharged**, because:

1. `w.1.lastIsGated` splits (`Hole16.cov_lastIsGated_cases`, unconditional) into
   `GenChain.EndsInGate` or `GenChain.HoldsMutLoanRight`;
2. in the `EndsInGate` branch the **last element's own rule premise** is a
   `ForgettableT D Δ Γ false m` — all three gate rules (`SubtypeT.bot`,
   `.mutBorrowDeadRight`, `.shrBorrowDeadRight`) carry one (`SubtypeT.lean:84-107`);
3. **forgettability is preserved backwards along subtyping**, so it reaches `a`.

Step 3 is `Forgettable.of_subtype` (`BC/Proofs/Transitivity.lean:549`) — shipped
and proved.  ⚠⚠ **BUT `Forgettable.of_subtype` is proved *via* `Subtype.trans`,
which is `Subtype.transOfCompose`, which is `composeFuel` — the very declaration
that carries the `sorry` this whole lane exists to remove.**  So citing it here
would be exactly the circularity `DeclineSpec` §1 warns about for
`ComposeRec.ofFuel`.

⭐ **Therefore H.1 takes backwards-preservation as an explicit hypothesis
`hpres`, and stays `sorryAx`-free.**  The honest reading of the result is:

> ⭐⭐⭐ **any inhabitant of `HgateWitness` built by §G's shape route is
> simultaneously a counterexample to `Forgettable.of_subtype`, hence to
> `Subtype.trans`, hence to the main theorem.**  It would not show "`Hgate` is
> the third false residual"; it would show the *target* is false.

⇒ ⛔ **the shape route must be abandoned, and the abandonment is principled.**

⚠ I also reached this conclusion structurally *before* finding the theorem, by
exhausting all 19 `SubtypeT` and all 13 `ForgettableT` constructors for a step
out of a non-`false`-forgettable value into a `false`-forgettable one.  Exactly
two asymmetries exist, and the development closes both:
`Subtype-Cons-Adt` (value-driven `Forgettable-Cons` versus declaration-driven
`Forgettable-Adt`) — closed by `TypeDecl.WfForgettable`, which obliges every
declared field of a `forget`-carrying declaration to be forgettable; and
`Forgettable-MutableBorrow`'s premise sitting at `Γ.kill β` — closed in the
*opposite* direction to the obvious guess, because `SubtypeT.mutBorrow` demands
`LftGe Γ α β`, so `LftDead.leDead` makes `β` dead in `Γ.kill α` and the source's
obligation is the **easier** one. -/

/-- ⭐⭐ **H.1 — backwards forgettability reaches the chain's left end.**  The
    induction is `forgetGateBack?`'s own: walk to the last element, read its
    rule premise, then cross the prefix one element at a time, carrying
    well-formedness with `Subtype.wellFormed_compat` exactly as the shipped walk
    does.

    ⚠ `hpres` is the *hypothesis form* of `Forgettable.of_subtype`; see the
    section note for why it is not cited directly. -/
theorem forgettable_left_of_endsInGate (hD : D.WellFormed)
    (hpres : ∀ {x y : Value}, x.WellFormed D Δ → SubtypeVT D Δ Γ .covariant x y →
      ForgettableT D Δ Γ false y → Nonempty (ForgettableT D Δ Γ false x)) :
    ∀ {a b : Value} (c : GenChain D Δ Γ .covariant a b), c.EndsInGate →
      ∀ (_ : a.WellFormed D Δ), Nonempty (ForgettableT D Δ Γ false a) := by
  intro a b c
  induction c with
  | single g =>
      intro hg _
      cases hq : g.asForgetGate? with
      | none =>
          simp only [GenChain.EndsInGate, hq] at hg
          exact absurd hg (by simp)
      | some v => exact ⟨v.2⟩
  | cons g t ih =>
      intro hg hwa
      have hwm := (Subtype.wellFormed_compat hD g.denote.out_cov.toProp).1.mp hwa
      obtain ⟨hfm⟩ := ih hg hwm
      exact hpres hwa g.denote hfm

/-- ⭐⭐⭐ **H.2 — `hno` IS UNSATISFIABLE whenever the chain ends in a gate.**
    So §G's `forgetGateBack?_none_of_not_forgettable` and its two siblings,
    though true, are **vacuous on `HgateWitness`'s domain**. -/
theorem shape_route_vacuous_on_endsInGate (hD : D.WellFormed)
    (hpres : ∀ {x y : Value}, x.WellFormed D Δ → SubtypeVT D Δ Γ .covariant x y →
      ForgettableT D Δ Γ false y → Nonempty (ForgettableT D Δ Γ false x))
    {a b : Value} (c : GenChain D Δ Γ .covariant a b) (hg : c.EndsInGate)
    (hwa : a.WellFormed D Δ) (hno : ForgettableT D Δ Γ false a → False) : False := by
  obtain ⟨h⟩ := forgettable_left_of_endsInGate hD hpres c hg hwa
  exact hno h

/-! # I. ⭐⭐⭐ THE DICHOTOMY — the target is ONE object, in both branches

With §H closing the shape route, `HgateWitness` splits cleanly on
`GenChain.EndsInGate`, and **the two branches trade which obligation is free**.

| branch | condition (4) `composeForgetGate = none` | condition (3) `composeMutLoanRight = none` |
|---|---|---|
| ⭐ `¬ EndsInGate` (so `lastIsGated` via `asMutLoanRightLast?`) | **FREE** — `forgetGateBackOr_none_of_not_endsInGate` (I.0.c), for every `gc`, hence every `rec` | ⛔ **NOT free by shape** (I.3), so it needs `mutLoanRightForgetOr? = none` |
| `EndsInGate` | needs a `forgetBack` decline across the prefix | ⭐ free by shape when the right endpoint is not a `.mutLoan` |

⇒ ⭐⭐ **both branches bottom out in the SAME object**: a decline of
`forgetBack (GenChain.single g) hf gc` on the chain's FRONT element — at
`ins = false` in the `EndsInGate` branch and at `ins = true` in the other.
⚠ Note this is *not* §59 row 4's splice: a **structural** front-element decline
does the job, and it sidesteps the stuck-`dite` hazard entirely. -/

/-! ## I.0.0 ⚠⚠ **laneGate: THREE FACTS INLINED, TWO IMPORTS DROPPED**

⭐ This module now imports **only** `GateBridge`, `GlobalCoverage`,
`GatedSurvivors` and `Assembly` — the four laneH3 had.  The three imports I
added (`ArmMatrix`, `Hole16`, `CascadeDecline`) are gone; their six facts are
reproved here, verbatim, in ~40 lines.

⛔ **Why**: `ArmMatrix` was broken under me mid-session by the contraction
lane's `Gen.pairContractBlk?_eq_none_of_noShrBorrow` signature change, and it was
one of four channel-2 casualties in the tree that day.  ⭐ **A module that is
about to be FROZEN should not be able to be broken by a lane it has no
relationship with.**  Dependency surface is shed *before* registration, not
after. -/

/-- Inlined from `Hole16`: the two FRONT views are `none` at covariant. -/
theorem cov_asForgetGateFirst_none {p : Variance} {a b : Value}
    (g : Gen D Δ Γ p a b) (hp : p = .covariant) : g.asForgetGateFirst? = none := by
  cases g with
  | base h => subst hp; cases h with | covariant h₀ => rfl
  | subst _ _ _ _ _ _ _ _ _ _ _ _ _ => rfl
  | declSub _ _ _ _ _ _ _ _ _ _ _ _ _ => rfl
  | flip _ => rfl
  | both _ _ => rfl

theorem cov_asMutLoanRightFirst_none {p : Variance} {a b : Value}
    (g : Gen D Δ Γ p a b) (hp : p = .covariant) :
    g.asMutLoanRightFirst? = none := by
  cases g with
  | base h => subst hp; cases h with | covariant h₀ => rfl
  | subst _ _ _ _ _ _ _ _ _ _ _ _ _ => rfl
  | declSub _ _ _ _ _ _ _ _ _ _ _ _ _ => rfl
  | flip _ => rfl
  | both _ _ => rfl

/-- Inlined from `Hole16`: a gated covariant element is read by one of the two
    END views — ⛔ **RULE 39**: the FRONT views are dead at this polarity. -/
theorem cov_isGated_cases {p : Variance} {a b : Value} (g : Gen D Δ Γ p a b)
    (hp : p = .covariant) (hg : Gen.IsGated g) :
    g.asMutLoanRightLast?.isSome = true ∨ g.asForgetGate?.isSome = true := by
  rcases hg with h | h | h | h
  · exact Or.inl h
  · exact Or.inr h
  · rw [cov_asForgetGateFirst_none g hp] at h; exact absurd h (by simp)
  · rw [cov_asMutLoanRightFirst_none g hp] at h; exact absurd h (by simp)

/-- Inlined from `Hole16`: the covariant marker decomposition. -/
theorem cov_lastIsGated_cases :
    ∀ {a b : Value} (c : GenChain D Δ Γ .covariant a b),
      c.lastIsGated → GenChain.EndsInGate c ∨ GenChain.HoldsMutLoanRight c
  | _, _, .single g, hg => by
      rcases cov_isGated_cases g rfl hg with h | h
      · exact Or.inr h
      · exact Or.inl h
  | _, _, .cons g t, hg => by
      rcases cov_lastIsGated_cases t hg with h | h
      · exact Or.inl h
      · exact Or.inr (Or.inl h)

/-- Inlined from `CascadeDecline`: arm 12 declines when its **view** declines.
    ⚠ Not uniform — it `cases p` first, so the variance split precedes the two
    `split`s. -/
theorem composeMutLoanRight_eq_none_of_view {p : Variance} {a b : Value}
    (hwa : a.WellFormed D Δ) (hwb : b.WellFormed D Δ)
    (c : GenChain D Δ Γ p a b) (hr : c.Reachable) (hf : c.Fresh)
    (w : Normalised c) (rec : ComposeRec D Δ (c.comp₁, c.decl, c.mass))
    (hv : (w.1).asMutLoanRight? = none) :
    composeMutLoanRight hwa hwb c hr hf w rec = none := by
  cases p with
  | contravariant => rfl
  | invariant => rfl
  | covariant =>
      unfold composeMutLoanRight
      dsimp only
      split
      · rfl
      · split
        · rfl
        · rename_i h; rw [hv] at h; exact absurd h (by simp)

/-- ⭐ **I.0.a — the covariant gate walk is END-KEYED, so a chain that does not
    END in a gate is declined** — for every `gc`, hence every `rec`.

    ⚠⚠ **laneGate: INLINED, not imported.**  This is `ArmMatrix`'s
    `forgetGateBack_eq_none_of_not_endsInGate`, reproved here verbatim.  I had
    imported `Scratch/ArmMatrix.lean` for it; the **contraction lane is actively
    churning that module** (`Gen.pairContractBlk?_eq_none_of_noShrBorrow`'s
    signature changed under me mid-session and broke `ArmMatrix.lean:227`).
    ⭐ Three short inductions are cheaper than a dependency on a file another
    lane is rewriting — and this lane's results are about the **forget** family,
    which the contraction repair does not touch. -/
theorem forgetGateBack_none_of_not_endsInGate (hD : D.WellFormed)
    (gc : FrozenGC D Δ) :
    ∀ {a b : Value} (c : GenChain D Δ Γ .covariant a b), ¬ c.EndsInGate →
      ∀ (hwa : a.WellFormed D Δ), GenChain.forgetGateBack? hD gc c hwa = none := by
  intro a b c
  induction c with
  | single g =>
      intro hne hwa
      simp only [GenChain.EndsInGate] at hne
      cases hg : g.asForgetGate? with
      | none => simpa only [GenChain.forgetGateBack?] using hg
      | some v => rw [hg] at hne; exact absurd rfl hne
  | cons g t ih =>
      intro hne hwa
      simp only [GenChain.EndsInGate] at hne
      simp only [GenChain.forgetGateBack?, ih hne _]

/-- ⭐ **I.0.b — the same for the fallback walk.**  ⛔ **RULE 39**: the name says
    `…Walk?` and the docstring says *"walks to the chain's last element"*, and it
    is **END-KEYED** — the `.cons` none-branch decides, and it declines.  The two
    walks share their `.single` base case, so neither can rescue the other. -/
theorem forgetGateBackWalk_none_of_not_endsInGate (hD : D.WellFormed)
    (gc : FrozenGC D Δ) :
    ∀ {a b : Value} (c : GenChain D Δ Γ .covariant a b), ¬ c.EndsInGate →
      ∀ (hwa : a.WellFormed D Δ),
        GenChain.forgetGateBackWalk? hD gc c hwa = none := by
  intro a b c
  induction c with
  | single g =>
      intro hne hwa
      simp only [GenChain.EndsInGate] at hne
      cases hg : g.asForgetGate? with
      | none => simpa only [GenChain.forgetGateBackWalk?] using hg
      | some v => rw [hg] at hne; exact absurd rfl hne
  | cons g t ih =>
      intro hne hwa
      simp only [GenChain.EndsInGate] at hne
      simp only [GenChain.forgetGateBackWalk?, ih hne _]

/-- ⭐ **I.0.c — hence the dispatched view declines.** -/
theorem forgetGateBackOr_none_of_not_endsInGate (hD : D.WellFormed)
    (gc : FrozenGC D Δ) {a b : Value} (c : GenChain D Δ Γ .covariant a b)
    (hne : ¬ c.EndsInGate) (hwa : a.WellFormed D Δ) :
    GenChain.forgetGateBackOr? hD gc c hwa = none := by
  simp only [GenChain.forgetGateBackOr?,
    forgetGateBack_none_of_not_endsInGate hD gc c hne hwa,
    forgetGateBackWalk_none_of_not_endsInGate hD gc c hne hwa]

/-- ⭐⭐ **I.1 — condition (4) is FREE off the gate branch**, and `rec`-free.
    Stated on `composeForgetGate` so it plugs straight into `HgateWitness`. -/
theorem composeForgetGate_none_of_not_endsInGate (hD : D.WellFormed) {a b : Value}
    (hwa : a.WellFormed D Δ) (c : GenChain D Δ Γ .covariant a b)
    (w : Normalised c) (rec : ComposeRec D Δ (c.comp₁, c.decl, c.mass))
    (hne : ¬ (w.1).EndsInGate) :
    composeForgetGate hD hwa c w rec = none := by
  rw [composeForgetGate_cov_eq hD hwa c w rec,
    forgetGateBackOr_none_of_not_endsInGate hD
      ⟨(c.comp₁, c.decl, c.mass), rec⟩ w.1 hne hwa]

/-- ⭐ **I.2 — off the gate branch the marker must be a `Subtype-MutableLoan-Right`
    reading**, by `Hole16.cov_lastIsGated_cases`. -/
theorem holdsMutLoanRight_of_lastIsGated_of_not_endsInGate {a b : Value}
    (c : GenChain D Δ Γ .covariant a b) (hmark : c.lastIsGated)
    (hne : ¬ c.EndsInGate) : GenChain.HoldsMutLoanRight c :=
  (cov_lastIsGated_cases c hmark).elim (fun h => absurd h hne) id

/-- ⛔⛔ **I.3 — …and then `asMutLoanRight?` CANNOT decline.**  The gate at the
    last element is read by `asMutLoanRight?`'s `.single` base case and the
    `.cons` case propagates it unchanged, so the cheap shape route to condition
    (3) — `GateBridge2.composeMutLoanRight_eq_none_of_view` — is **closed** in
    exactly the branch where condition (4) is free.

    ⇒ ⭐ **the two obligations cannot both be discharged by shape.**  This is the
    fact that makes the front-element `forgetBack` decline unavoidable. -/
theorem asMutLoanRight?_isSome_of_lastIsGated_of_not_endsInGate :
    ∀ {a b : Value} (c : GenChain D Δ Γ .covariant a b), c.lastIsGated →
      ¬ c.EndsInGate → (c.asMutLoanRight?).isSome = true := by
  intro a b c
  induction c with
  | single g =>
      intro hmark hne
      simp only [GenChain.EndsInGate] at hne
      rcases cov_isGated_cases g rfl hmark with h | h
      · cases hq : g.asMutLoanRightLast? with
        | none => rw [hq] at h; exact absurd h (by simp)
        | some v => simp only [GenChain.asMutLoanRight?, hq]; rfl
      · exact absurd h hne
  | cons g t ih =>
      intro hmark hne
      have h := ih hmark hne
      cases hq : t.asMutLoanRight? with
      | none => rw [hq] at h; exact absurd h (by simp)
      | some w => simp only [GenChain.asMutLoanRight?, hq]; rfl

/-! # J. ⛔⛔ A SECOND GAP — `HgateWitness` CARRIES `rec` EXISTENTIALLY

`HgateWitness` (F.3) has `(rec : ComposeRec D Δ (c.comp₁, c.decl, c.mass)) ×' …`,
so inhabiting it obliges the witness to **produce** a `ComposeRec`.

⛔ The only inhabitant in the tree is `DeclineSpec.ComposeRec.ofFuel`, and its own
docstring says it in terms this lane must not ignore:

> ⛔⛔ **AXIOM WARNING** … a "proof" that the decline set is inhabited which
> supplies `rec := ComposeRec.ofFuel` is **circular**: it assumes the very
> `sorry` it claims is necessary.  This is why `Decline` below quantifies over
> `rec` **universally** instead of carrying one — which is sound because a
> decline does not depend on `rec` at all.

⭐ `DeclineSpec` §1 also proves *why* it is sound: `rec` reaches the guards only
through `FrozenGC.X = (c.comp₁, c.decl, c.mass)`, a function of `c` alone.

⇒ ⭐⭐ **`HgateWitnessU` below is `HgateWitness` with `rec` moved from the witness
into the refutation's own telescope**, matching `DeclineSpec`'s doctrine and
`QuantRecProbe`'s practice.  Nothing about the declines changes; what changes is
that the witness no longer has to manufacture the recursion it is refuting. -/

/-- ⭐⭐ **J.1 — the `rec`-universal witness type.**  Identical to `HgateWitness`
    except that the two declines are stated for **every** `rec` and the witness
    carries none. -/
abbrev HgateWitnessU (D : DeclCtx) (Δ : TyVarCtx) (Γ : LftCtx)
    (hD : D.WellFormed) : Type :=
  (a : Value) ×' (b : Value) ×'
    (hwa : a.WellFormed D Δ) ×' (hwb : b.WellFormed D Δ) ×'
    (c : GenChain D Δ Γ .covariant a b) ×'
    (hr : c.Reachable) ×' (hf : c.Fresh) ×' (w : Normalised c) ×'
    PLift (w.1.lastIsGated) ×'
    PLift (∀ rec : ComposeRec D Δ (c.comp₁, c.decl, c.mass),
      composeMutLoanRight hwa hwb c hr hf w rec = none) ×'
    PLift (∀ rec : ComposeRec D Δ (c.comp₁, c.decl, c.mass),
      composeForgetGate hD hwa c w rec = none)

/-- ⭐⭐ **J.2 — and it still refutes `Hgate`.**  The `rec` the residual has to be
    instantiated at is an **input** here, not something the witness builds — so
    no `sorryAx` enters through the recursion parameter.  This is exactly
    `QuantRecProbe.coverageProvider_empty_false`'s discipline. -/
theorem hgate_false_of_two_declines_forall_rec (hD : D.WellFormed)
    (H : Assembly.GatedGuardResidual D Δ Γ .covariant hD)
    {a b : Value} (hwa : a.WellFormed D Δ) (hwb : b.WellFormed D Δ)
    (c : GenChain D Δ Γ .covariant a b) (hr : c.Reachable) (hf : c.Fresh)
    (w : Normalised c) (hmark : w.1.lastIsGated)
    (d1 : ∀ rec : ComposeRec D Δ (c.comp₁, c.decl, c.mass),
      composeMutLoanRight hwa hwb c hr hf w rec = none)
    (d3 : ∀ rec : ComposeRec D Δ (c.comp₁, c.decl, c.mass),
      composeForgetGate hD hwa c w rec = none)
    (rec : ComposeRec D Δ (c.comp₁, c.decl, c.mass)) : False :=
  hgate_false_of_two_declines hD H hwa hwb c hr hf w rec hmark (d1 rec) (d3 rec)


/-! # K. ⭐ THE WITNESS — probe -/

namespace LaneGate

/-- Two field-less constructors, and a forget clause that asks nothing of the
    (absent) type parameters. -/
def tdW : TypeDecl where
  lifetimes := []
  typeVars := []
  constructors := [⟨[]⟩, ⟨[]⟩]
  move := none
  forget := some ⟨false, []⟩
  «end» := []
  lifetimeConstraints := ∅

def DW : DeclCtx := ⟨fun s => if s = "T" then some tdW else none⟩

theorem DW_lookup : DW.lookup "T" = tdW := by
  simp [DeclCtx.lookup, DW]

def aW : Value := .cons "T" 1 [] [] []
def mW : Value := .adt "T" [] []

/-- The carrier: a `Forgettable-Adt`, deliberately **not** `Forgettable-Struct`. -/
def hfmW : ForgettableT DW Δ Γ false mW :=
  ForgettableT.adt (v := mW) (T := "T") (C := ⟨false, []⟩) (αs := []) (τs := [])
    rfl (by rw [DW_lookup]; rfl) (by rw [DW_lookup]; rfl)
    (by rw [DW_lookup]; rfl)
    (fun h => absurd h (by simp))
    ⟨[], rfl, (fun i hi => absurd hi (by simp)),
      (fun c hc => by rw [DW_lookup] at hc; exact absurd hc (by simp [tdW]))⟩
    (fun j hj => absurd hj (by simp))

/-- The front element: `Subtype-Cons-Adt` at constructor index **1**. -/
def gW : SubtypeT DW Δ Γ aW mW :=
  SubtypeT.consAdt (T := "T") (n := 1) (αs := []) (αs' := []) (τs := []) (τs' := [])
    (υs := []) (τf := []) 0 rfl rfl (SubtypeT.refl rfl)
    (by rw [DW_lookup]; simp [tdW])
    (by rw [DW_lookup]; rfl)
    rfl (fun k hk => absurd hk (by simp))

/-- The chain element. -/
def genW : Gen DW Δ Γ .covariant aW mW := Gen.base (SubtypeVT.covariant (gW (Δ := Δ) (Γ := Γ)))

theorem forgetBack_none_of_dispatch_none {D : DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx}
    {ins : Bool} {a b : Value}
    (c : GenChain D Δ Γ .covariant a b) (hf : ForgettableT D Δ Γ ins b)
    (gc : FrozenGC D Δ)
    (hshape : forgetShape? (D := D) (Δ := Δ) (Γ := Γ) (ins := ins) a = none)
    (hne : a ≠ b)
    (hdisp : ∀ (nc : GenChain D Δ Γ .covariant a b) (hnr : nc.NoRefl)
      (hle : MLe nc.measure c.measure) (hnd : nc.nodes.Sublist c.nodes)
      (rc : ForgetRec D Δ (ForgetState.comp₁ c hf, hf.size, c.decl, c.mass)),
      forgetDispatch c nc hnr hf hle hnd gc rc = none) :
    forgetBack c hf gc = none := by
  rw [forgetBack, forgetBackFuel, hshape]
  simp only []
  split
  · rename_i g _
    split
    · rename_i hab _
      exact absurd hab.down hne
    · exact hdisp _ _ _ _ _
  · exact hdisp _ _ _ _ _

-- ⛔ DEAD SCAFFOLD REMOVED (laneRec).  An earlier probe stated the dispatch
-- decline for a **generic** `nc` and left it `sorry`.  That statement is not the
-- one the front-element decline needs — and is not generally true, since
-- `forgetDispatch` on an arbitrary `nc` may take a firing arm — so it was never
-- discharged.  The real result is proved for the specific witness `nc = single
-- genW` by K.2 (`dispatch_is_unfold_arm`) → K.5 (`forgetUnfoldFront_genW_none`),
-- assembled in K.7 (`forgetBack_genW_none`); none of them referenced this probe.
-- Removing it restores the module's `sorry`-free invariant (docstring §top).

example : forgetFront (D := DW) (Δ := Δ) (Γ := Γ) (ins := false)
    (GenChain.single genW) = none := by rfl

/-- ⭐⭐⭐ **K.2 — TWELVE OF THE THIRTEEN DISPATCH ARMS DECLINE BY `rfl`.**
    On the witness element (`Subtype-Cons-Adt`, endpoints `.cons T 1 … → .adt T …`)
    every arm before the last is refused by its own chain view — the value shapes
    simply do not match — so the whole dispatch **is** its final arm.

    ⭐ `forgetFront` is included: `asForgetGate?`'s three rules all fix the
    element's RIGHT endpoint (`.bot` / `.mutBorrow` / `.shrBorrow`), and ours is
    an `.adt`. -/
theorem dispatch_is_unfold_arm {ins : Bool} (gc : FrozenGC DW Δ)
    (c : GenChain DW Δ Γ .covariant aW mW) (hf : ForgettableT DW Δ Γ ins mW)
    (hnr : (GenChain.single (genW (Δ := Δ) (Γ := Γ))).NoRefl)
    (hle : MLe (GenChain.single (genW (Δ := Δ) (Γ := Γ))).measure c.measure)
    (hnd : (GenChain.single (genW (Δ := Δ) (Γ := Γ))).nodes.Sublist c.nodes)
    (rc : ForgetRec DW Δ (ForgetState.comp₁ c hf, hf.size, c.decl, c.mass)) :
    forgetDispatch c (GenChain.single genW) hnr hf hle hnd gc rc
      = forgetUnfoldFront c (GenChain.single genW) hf hle hnd rc := rfl

/-- ⭐⭐⭐ **K.3 — THE SHIPPED ALGORITHM'S OWN DOCUMENTED DECLINE, isolated.**
    `ForgettableT.unfoldFields?` answers `none` whenever the target is a folded
    `.adt` and the constructor index is **not** `0`: its first classical guard
    (`b = .cons …`) is refuted by the value's head, and its second
    (`b = .adt … ∧ ctor = 0`) by the index.

    ⛔ **The guards are `Classical.propDecidable` `dite`s** — so, per this lane's
    caution #1, the proof **refutes the propositions**; it never reduces the
    terms.  Both are refuted outright, so no verdict is left stuck. -/
theorem unfoldFields?_none_of_ctor_ne_zero {D : DeclCtx} {Δ : TyVarCtx}
    {Γ : LftCtx} {ins : Bool} {b : Value} {T : String}
    {αs' : List (Option Lifetime)} {τs' : List Value} {ctor : Nat}
    {right : List Value}
    (hb : b.HasAdtFields D T αs' τs' ctor right)
    (hf : ForgettableT D Δ Γ ins b) (hctor : ctor ≠ 0)
    (hnc : b ≠ .cons T ctor αs' τs' right) :
    ForgettableT.unfoldFields? hb hf = none := by
  unfold ForgettableT.unfoldFields?
  rw [dif_neg hnc, dif_neg (fun h => hctor h.2)]

/-- ⭐ **K.4 — and the witness element's constructor index is `1`.**  Read off
    the view's own `HasAdtFields` payload, so it needs nothing about how
    `asUnfoldFront?` computed it. -/
theorem ctor_of_hasAdtFields_aW {T : String} {αs : List (Option Lifetime)}
    {τs : List Value} {ctor : Nat} {left : List Value}
    (ha : aW.HasAdtFields DW T αs τs ctor left) : ctor = 1 := by
  rcases ha with ⟨hv, _⟩ | ⟨υs, hv, _⟩
  · exact absurd hv (by simp [aW])
  · simp only [aW] at hv; exact (Value.cons.injEq .. ▸ hv).2.1.symm

/-- ⭐⭐⭐ **K.5 — THE LAST ARM DECLINES.**  `asUnfoldFront?` fires (the element
    *is* an unfolding comparison), and then `ForgettableT.unfoldFields?` refuses
    it — the shipped algorithm's own documented gap (`ForgetBack.lean:818`). -/
theorem forgetUnfoldFront_genW_none {ins : Bool} (c : GenChain DW Δ Γ .covariant aW mW)
    (hf : ForgettableT DW Δ Γ ins mW)
    (hle : MLe (GenChain.single (genW (Δ := Δ) (Γ := Γ))).measure c.measure)
    (hnd : (GenChain.single (genW (Δ := Δ) (Γ := Γ))).nodes.Sublist c.nodes)
    (rc : ForgetRec DW Δ (ForgetState.comp₁ c hf, hf.size, c.decl, c.mass)) :
    forgetUnfoldFront c (GenChain.single genW) hf hle hnd rc = none := by
  simp only [forgetUnfoldFront]
  split
  · rfl
  · rename_i v hv
    have hctor : v.ctor ≠ 0 := by rw [ctor_of_hasAdtFields_aW v.ha]; simp
    rw [unfoldFields?_none_of_ctor_ne_zero v.hb hf hctor (by simp [mW])]

/-- ⭐ **K.6 — normalisation is the identity on the witness element**, by `rfl`.
    ⚠ This is the one step that could not be made `nc`-generic: `forgetFront`
    reads the HEAD element, whose right endpoint is an *intermediate* value on a
    multi-element chain, so a value-shape argument does not cover every possible
    normalisation output.  On a **one-element** chain it does not have to. -/
theorem normaliseFull_genW :
    GenChain.normaliseFull ((GenChain.single (genW (Δ := Δ) (Γ := Γ))).decl + 1)
        (GenChain.single genW) (Nat.lt_succ_self _)
      = PSum.inl ⟨genW, MLe.rfl _, List.Sublist.refl _⟩ := rfl

/-- ⭐⭐⭐ **K.7 — THE FRONT-ELEMENT DECLINE, ASSEMBLED.**  `forgetBack` refuses
    to carry ANY forgettability back across the witness element, for **every**
    carrier and **every** `gc` — hence for every `rec`.

    ⭐ Nothing here is a measure argument and nothing is a stuck term: the leaf
    reset does not fire (`.cons` is not `.bot`/`.lit`/`.shrBorrow`), normalisation
    is the identity (K.6), the `isRefl?` shortcut is refuted through its
    `PLift (a = b)` payload, twelve dispatch arms decline by `rfl` (K.2), and the
    thirteenth is refuted at its two classical guards' **propositions** (K.3). -/
theorem forgetBack_genW_none {ins : Bool} (gc : FrozenGC DW Δ)
    (hf : ForgettableT DW Δ Γ ins mW) :
    forgetBack (GenChain.single (genW (Δ := Δ) (Γ := Γ))) hf gc = none := by
  rw [forgetBack, forgetBackFuel,
    show forgetShape? (D := DW) (Δ := Δ) (Γ := Γ) (ins := ins) aW = none from rfl]
  simp only []
  rw [normaliseFull_genW]
  simp only []
  split
  · rename_i hab _
    exact absurd hab.down (by simp [aW, mW])
  · rw [dispatch_is_unfold_arm gc _ _ _ _ _ _, forgetUnfoldFront_genW_none]

/-! ## K.8 — the chain, and the two `HgateWitness` declines on it -/

/-- The gate: `Subtype-Bot`, whose own `ForgettableT` premise **is** `hfmW`. -/
def bW : Value := .bot mW

def gateW : SubtypeT DW Δ Γ mW bW :=
  SubtypeT.bot (v₀ := mW) (τ_b := mW) rfl rfl (hfmW (Δ := Δ) (Γ := Γ))
    (Compat.refl rfl)

def genGateW : Gen DW Δ Γ .covariant mW bW :=
  Gen.base (SubtypeVT.covariant (gateW (Δ := Δ) (Γ := Γ)))

/-- ⭐ The witness chain: `.cons T 1 … → .adt T … → ⊥`. -/
def chainW : GenChain DW Δ Γ .covariant aW bW :=
  .cons (genW (Δ := Δ) (Γ := Γ)) (.single (genGateW (Δ := Δ) (Γ := Γ)))

/-- ⭐ **Condition (2)** — the last element is gated, by `rfl`. -/
theorem chainW_lastIsGated : (chainW (Δ := Δ) (Γ := Γ)).lastIsGated :=
  Or.inr (Or.inl rfl)

/-- ⭐ …and it is gated as a **forget gate**, so this is §I's `EndsInGate`
    branch: condition (3) is the one that is free here, and condition (4) is the
    one the front-element decline pays for. -/
theorem chainW_endsInGate : (chainW (Δ := Δ) (Γ := Γ)).EndsInGate := rfl

/-- ⭐⭐ **Condition (3), FREE BY SHAPE.**  `asMutLoanRight?`'s payload carries
    `PLift (b = .mutLoan α τ')`, and this chain's right endpoint is `⊥`. -/
theorem chainW_asMutLoanRight_none :
    (chainW (Δ := Δ) (Γ := Γ)).asMutLoanRight? = none := by
  cases h : (chainW (Δ := Δ) (Γ := Γ)).asMutLoanRight? with
  | none => rfl
  | some v => exact absurd v.2.2.2.1.down (by simp [bW])

/-- ⭐⭐⭐ **Condition (4), PAID BY THE FRONT-ELEMENT DECLINE.**  The gate walk
    finds the gate at the last element — its premise is literally `hfmW` — and
    then cannot carry it back across the `Subtype-Cons-Adt` front element. -/
theorem chainW_forgetGateBack_none (hD : DW.WellFormed) (gc : FrozenGC DW Δ)
    (hwa : aW.WellFormed DW Δ) :
    GenChain.forgetGateBack? hD gc (chainW (Δ := Δ) (Γ := Γ)) hwa = none := by
  simp only [chainW, GenChain.forgetGateBack?]
  split
  · rfl
  · rename_i v _
    rw [forgetBack_genW_none gc v.2]

/-- ⭐ …and the fallback walk declines too: on `base` elements
    `Gen.forgetStepOr?` **is** `forgetBack` (§E.2), so the `Or?` dispatch has
    nowhere to go. -/
theorem chainW_forgetGateBackWalk_none (hD : DW.WellFormed) (gc : FrozenGC DW Δ)
    (hwa : aW.WellFormed DW Δ) :
    GenChain.forgetGateBackWalk? hD gc (chainW (Δ := Δ) (Γ := Γ)) hwa = none := by
  simp only [chainW, GenChain.forgetGateBackWalk?]
  split
  · rfl
  · rename_i v _
    rw [genW, forgetStepOr?_collapses_on_base gc _ v.2, ← genW,
      forgetBack_genW_none gc v.2]

/-- ⭐⭐ **Condition (4), on the dispatched view.** -/
theorem chainW_forgetGateBackOr_none (hD : DW.WellFormed) (gc : FrozenGC DW Δ)
    (hwa : aW.WellFormed DW Δ) :
    GenChain.forgetGateBackOr? hD gc (chainW (Δ := Δ) (Γ := Γ)) hwa = none := by
  simp only [GenChain.forgetGateBackOr?, chainW_forgetGateBack_none hD gc hwa,
    chainW_forgetGateBackWalk_none hD gc hwa]

/-! ## K.9 — the normalisation certificates -/

theorem chainW_normal : (chainW (Δ := Δ) (Γ := Γ)).Normal := ⟨rfl, rfl⟩
theorem chainW_noRefl : (chainW (Δ := Δ) (Γ := Γ)).NoRefl := ⟨rfl, rfl⟩
theorem chainW_flipFree : (chainW (Δ := Δ) (Γ := Γ)).FlipFree := ⟨rfl, rfl⟩

/-- ⭐ The identity normalisation witness, inlined rather than imported from
    `PairMovesBridge` so this module takes no further dependency. -/
noncomputable def wW : Normalised (chainW (Δ := Δ) (Γ := Γ)) :=
  ⟨chainW, MLe.rfl _, chainW_normal, chainW_noRefl,
    (chainW (Δ := Δ) (Γ := Γ)).covers_self, List.Subperm.refl _,
    chainW_flipFree, fun _ h => h⟩

theorem wW_val : (wW (Δ := Δ) (Γ := Γ)).1 = chainW := rfl

/-- ⭐⭐⭐ **CONDITION (4) ON THE ARM ITSELF — for EVERY `rec`.** -/
theorem chainW_composeForgetGate_none (hD : DW.WellFormed)
    (hwa : aW.WellFormed DW Δ)
    (rec : ComposeRec DW Δ ((chainW (Δ := Δ) (Γ := Γ)).comp₁,
      (chainW (Δ := Δ) (Γ := Γ)).decl, (chainW (Δ := Δ) (Γ := Γ)).mass)) :
    composeForgetGate hD hwa (chainW (Δ := Δ) (Γ := Γ)) wW rec = none := by
  rw [composeForgetGate_cov_eq hD hwa _ wW rec, wW_val,
    chainW_forgetGateBackOr_none hD _ hwa]

/-- ⭐⭐⭐ **CONDITION (3) ON THE ARM ITSELF — for EVERY `rec`**, by shape. -/
theorem chainW_composeMutLoanRight_none (hwa : aW.WellFormed DW Δ)
    (hwb : bW.WellFormed DW Δ) (hr : (chainW (Δ := Δ) (Γ := Γ)).Reachable)
    (hf : (chainW (Δ := Δ) (Γ := Γ)).Fresh)
    (rec : ComposeRec DW Δ ((chainW (Δ := Δ) (Γ := Γ)).comp₁,
      (chainW (Δ := Δ) (Γ := Γ)).decl, (chainW (Δ := Δ) (Γ := Γ)).mass)) :
    composeMutLoanRight hwa hwb (chainW (Δ := Δ) (Γ := Γ)) hr hf wW rec = none :=
  GateBridge2.composeMutLoanRight_eq_none_of_view hwa hwb _ hr hf wW rec
    (by rw [wW_val]; exact chainW_asMutLoanRight_none)

/-! ## K.10 — the remaining domain conditions, and the refutation -/

theorem DW_mem_iff (T : String) : DW.Mem T ↔ T = "T" := by
  simp [DeclCtx.Mem, DW]

/-- ⭐ **The declaration is well formed** — every clause of `TypeDecl.WellFormed`
    quantifies over the constructors' **fields**, and both constructors are
    field-less, so `WfForgettable`, `WfMoveable`, `WfVarianceCond`,
    `WellFormedCtors` and `WfLftConstraints` are all vacuous. -/
theorem DW_wellFormed : DW.WellFormed := by
  intro T hT
  rw [DW_mem_iff] at hT
  subst hT
  rw [DW_lookup]
  refine ⟨⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩, ?_, ?_, ?_, ?_, ?_⟩ <;>
    simp [tdW, TypeDecl.WellFormedCtors,
      TypeDecl.WfVarianceCond, TypeDecl.WfMoveable, TypeDecl.WfForgettable,
      TypeDecl.WfLftConstraints]

theorem mW_wellFormed : mW.WellFormed DW Δ := by
  simp [mW, Value.WellFormed, DW_mem_iff, DW_lookup, tdW]

theorem aW_wellFormed : aW.WellFormed DW Δ := by
  simp [aW, Value.WellFormed, DW_mem_iff, DW_lookup, tdW, TypeDecl.fieldTypes,
    TypeDecl.ctor]

theorem bW_wellFormed : bW.WellFormed DW Δ := by
  simp only [bW, Value.WellFormed]
  exact mW_wellFormed (Δ := Δ)

/-- ⭐ `Reachable` is FREE at length two (laneH3's G-1). -/
theorem chainW_reachable : (chainW (Δ := Δ) (Γ := Γ)).Reachable :=
  GenChain.Reachable.entry _ _

theorem chainW_fresh : (chainW (Δ := Δ) (Γ := Γ)).Fresh := by
  simp [GenChain.Fresh, GenChain.stamps, GenChain.nodes, Gen.nodes,
    SubtypeVT.nodes, SubtypeVT.skel, SubtypeT.skel, ForgettableT.skel,
    chainW, genW, gW, genGateW, gateW, hfmW, DerivSkel.nodes, DerivSkel.stamps,
    SubTag.isUnfold, listUpTo]

/-- ⭐⭐⭐ **`Hgate` IS FALSE ON `chainW`** — given only the domain conditions the
    residual itself supplies (`hD`, `hwa`, `hwb`) and one `ComposeRec` at the
    chain's own measure, which is an **input** here and not something the witness
    manufactures (§J). -/
theorem hgate_false_on_chainW (hD : DW.WellFormed)
    (H : Assembly.GatedGuardResidual DW Δ Γ .covariant hD)
    (hwa : aW.WellFormed DW Δ) (hwb : bW.WellFormed DW Δ)
    (rec : ComposeRec DW Δ ((chainW (Δ := Δ) (Γ := Γ)).comp₁,
      (chainW (Δ := Δ) (Γ := Γ)).decl, (chainW (Δ := Δ) (Γ := Γ)).mass)) :
    False :=
  GateBridge2.hgate_false_of_two_declines_forall_rec hD H hwa hwb
    (chainW (Δ := Δ) (Γ := Γ)) chainW_reachable chainW_fresh wW
    (by rw [wW_val]; exact chainW_lastIsGated)
    (fun r => chainW_composeMutLoanRight_none hwa hwb _ _ r)
    (fun r => chainW_composeForgetGate_none hD hwa r) rec

/-- ⭐⭐⭐⭐ **THE CAPSTONE — `Hgate` IS FALSE.**

    `GatedGuardResidual` at covariant is refuted at a concrete, fully well-formed
    state: a two-element `base` chain

        `T⟨⟩::C₁()  ≤  T⟨⟩  ≤  ⊥`

    over a declaration with two field-less constructors and a `forget` clause.
    Every domain condition is discharged:

    | binder | discharged by |
    |---|---|
    | `hD` | `DW_wellFormed` — all six `TypeDecl.WellFormed` clauses are vacuous on field-less constructors |
    | `hwa` / `hwb` | `aW_wellFormed` / `bW_wellFormed` |
    | `hr` | `chainW_reachable` — `GenChain.Reachable.entry`, **free** at length two |
    | `hf` | `chainW_fresh` — one node, one stamp |
    | `w` | `wW`, the identity normalisation witness |
    | marker | `chainW_lastIsGated` — the last element is `Subtype-Bot` |
    | arm 12 | `chainW_composeMutLoanRight_none` — **by shape**: the right endpoint is `⊥`, not a `.mutLoan` |
    | arm 15 | `chainW_composeForgetGate_none` — the gate walk finds the gate and then **cannot carry its premise back** across `Subtype-Cons-Adt` |
    | arms 13/16/17 | `GatedSurvivors` §H's polarity `rfl`s, through `hgate_false_of_two_declines` |

    ⭐⭐ **`rec` is an INPUT, not a component of the witness** (§J).  Supplying
    `DeclineSpec.ComposeRec.ofFuel` here would be circular; quantifying over it
    is sound because a decline never depends on it
    (`DeclineSpec` §1: `rec` reaches the guards only through
    `FrozenGC.X = (c.comp₁, c.decl, c.mass)`, a function of `c` alone).

    ⛔ **What breaks it**: `ForgettableT.unfoldFields?` learning to serve a
    `Subtype-Cons-Adt` element at a non-zero constructor index — the repair named
    at `ForgetBack.lean:818` as `FGen`/`FG`.  Declared as this lane's single
    decline dependency. -/
theorem hgate_false
    (H : Assembly.GatedGuardResidual DW Δ Γ .covariant DW_wellFormed)
    (rec : ComposeRec DW Δ ((chainW (Δ := Δ) (Γ := Γ)).comp₁,
      (chainW (Δ := Δ) (Γ := Γ)).decl, (chainW (Δ := Δ) (Γ := Γ)).mass)) :
    False :=
  hgate_false_on_chainW DW_wellFormed H aW_wellFormed bW_wellFormed rec

end LaneGate


/-! # L. ⭐⭐⭐ THE SECOND, INDEPENDENT REFUTATION — the `¬ EndsInGate` branch

§8's dichotomy has two branches and §K took the `EndsInGate` one.  ⭐ This
section takes the **other**, and the point is not novelty but **robustness**:
§K's witness carries a declared decline dependency (`FGen`/`FG`, §20), and a
second refutation on the *other* branch survives repairs that the first does not.

⭐ **The machinery is reused verbatim.**  `forgetBack_genW_none` was deliberately
generalised over the carrier's `ins` flag and over `gc`, so the very same
front-element decline pays for the other arm here — at `ins = true` instead of
`ins = false`.

⭐ **What swaps over:**

| | §K (`EndsInGate`) | §L (`¬ EndsInGate`) |
|---|---|---|
| last element | `Subtype-Bot` (a forget gate) | `Subtype-MutableLoan-Right` |
| marker | `Gen.IsGated` disjunct 2 | `Gen.IsGated` disjunct **1** |
| arm 15 (cond. 4) | paid by the front-element decline | ⭐ **FREE** (`composeForgetGate_none_of_not_endsInGate`, I.1) |
| arm 12 (cond. 3) | ⭐ free by shape (`b = ⊥`) | paid by the front-element decline, through `mutLoanRightForgetOr?` |

⚠ I.3 proves the shape route to condition (3) is **closed** here, so the walk
decline is not a convenience — it is the only way. -/

/-- ⭐ **Arm 12 declines when its WALK declines**, even though its view fires.
    The mirror of `GateBridge2.composeMutLoanRight_eq_none_of_view`, which
    only covers the view; `ForgetTotalBudget`'s table names this second exit
    (*"on covariant, the WALK can decline even when the view fires"*) but no
    module had stated it. -/
theorem composeMutLoanRight_eq_none_of_walk {a b : Value}
    (hwa : a.WellFormed D Δ) (hwb : b.WellFormed D Δ)
    (c : GenChain D Δ Γ .covariant a b) (hr : c.Reachable) (hf : c.Fresh)
    (w : Normalised c) (rec : ComposeRec D Δ (c.comp₁, c.decl, c.mass))
    (hv : GenChain.mutLoanRightForgetOr? ⟨(c.comp₁, c.decl, c.mass), rec⟩ w.1
      = none) :
    composeMutLoanRight hwa hwb c hr hf w rec = none := by
  unfold composeMutLoanRight
  dsimp only
  split
  · rfl
  · rename_i h; rw [hv] at h; exact absurd h (by simp)

namespace LaneGate

/-- The same `Forgettable-Adt` carrier, at `inside = true`. -/
def hfmTrueW : ForgettableT DW Δ Γ true mW :=
  ForgettableT.adt (v := mW) (T := "T") (C := ⟨false, []⟩) (αs := []) (τs := [])
    rfl (by rw [DW_lookup]; rfl) (by rw [DW_lookup]; rfl)
    (by rw [DW_lookup]; rfl)
    (fun _ => rfl)
    ⟨[], rfl, (fun i hi => absurd hi (by simp)),
      (fun c hc => by rw [DW_lookup] at hc; exact absurd hc (by simp [tdW]))⟩
    (fun j hj => absurd hj (by simp))

def bW2 : Value := .mutLoan none mW

/-- The second witness's last element: `Subtype-MutableLoan-Right`, whose own
    `ForgettableT … true` premise is `hfmTrueW`.  ⭐ `α = none` makes
    `Γ.kill α = Γ`, so the rule's subtyping premise is `refl`. -/
def gMLRW : SubtypeT DW Δ Γ mW bW2 :=
  SubtypeT.mutLoanRight (v₀ := mW) (v₁ := bW2) (α := none) (τ := mW) (τ' := mW)
    rfl rfl (SubtypeT.refl rfl) (hfmTrueW (Δ := Δ) (Γ := Γ))

def genMLRW : Gen DW Δ Γ .covariant mW bW2 :=
  Gen.base (SubtypeVT.covariant (gMLRW (Δ := Δ) (Γ := Γ)))

/-- ⭐ The second witness chain: `T⟨⟩::C₁() → T⟨⟩ → &mut-loan T⟨⟩`. -/
def chainW2 : GenChain DW Δ Γ .covariant aW bW2 :=
  .cons (genW (Δ := Δ) (Γ := Γ)) (.single (genMLRW (Δ := Δ) (Γ := Γ)))

/-- ⭐ **Condition (2)** — gated through `Gen.IsGated`'s **first** disjunct. -/
theorem chainW2_lastIsGated : (chainW2 (Δ := Δ) (Γ := Γ)).lastIsGated :=
  Or.inl rfl

/-- ⭐⭐ …and **NOT** through a forget gate: this is §8's other branch. -/
theorem chainW2_not_endsInGate : ¬ (chainW2 (Δ := Δ) (Γ := Γ)).EndsInGate := by
  intro h
  simp only [chainW2, GenChain.EndsInGate,
    show (genMLRW (Δ := Δ) (Γ := Γ)).asForgetGate? = none from rfl] at h
  exact absurd h (by simp)

end LaneGate


namespace LaneGate

/-! ## L.2 — the `Subtype-MutableLoan-Right` transport declines, both walks -/

/-- ⭐⭐ The shipped transport: it **finds** the rule's `ForgettableT … true`
    premise at the last element, and then cannot carry it back across the
    `Subtype-Cons-Adt` front element.  ⭐ Same `forgetBack_genW_none` as §K, now
    at `ins = true` — which is exactly why that lemma was generalised. -/
theorem chainW2_mutLoanRightForget_none (gc : FrozenGC DW Δ) :
    GenChain.mutLoanRightForget? gc (chainW2 (Δ := Δ) (Γ := Γ)) = none := by
  simp only [chainW2, GenChain.mutLoanRightForget?]
  split
  · rename_i hfm _
    exact forgetBack_genW_none gc hfm
  · rw [show (genW (Δ := Δ) (Γ := Γ)).asMutLoanRightLast? = none from rfl]

/-- ⭐ …and the fallback walk, through §E.2's `base` collapse. -/
theorem chainW2_mutLoanRightForgetWalk_none (gc : FrozenGC DW Δ) :
    GenChain.mutLoanRightForgetWalk? gc (chainW2 (Δ := Δ) (Γ := Γ)) = none := by
  simp only [chainW2, GenChain.mutLoanRightForgetWalk?]
  split
  · rename_i hfm _
    rw [genW, forgetStepOr?_collapses_on_base gc _ hfm, ← genW,
      forgetBack_genW_none gc hfm]
  · rw [show (genW (Δ := Δ) (Γ := Γ)).asMutLoanRightLast? = none from rfl]

theorem chainW2_mutLoanRightForgetOr_none (gc : FrozenGC DW Δ) :
    GenChain.mutLoanRightForgetOr? gc (chainW2 (Δ := Δ) (Γ := Γ)) = none := by
  simp only [GenChain.mutLoanRightForgetOr?,
    chainW2_mutLoanRightForget_none gc, chainW2_mutLoanRightForgetWalk_none gc]

/-! ## L.3 — the domain conditions, and the second refutation -/

theorem chainW2_normal : (chainW2 (Δ := Δ) (Γ := Γ)).Normal := ⟨rfl, rfl⟩
theorem chainW2_noRefl : (chainW2 (Δ := Δ) (Γ := Γ)).NoRefl := ⟨rfl, rfl⟩
theorem chainW2_flipFree : (chainW2 (Δ := Δ) (Γ := Γ)).FlipFree := ⟨rfl, rfl⟩

noncomputable def wW2 : Normalised (chainW2 (Δ := Δ) (Γ := Γ)) :=
  ⟨chainW2, MLe.rfl _, chainW2_normal, chainW2_noRefl,
    (chainW2 (Δ := Δ) (Γ := Γ)).covers_self, List.Subperm.refl _,
    chainW2_flipFree, fun _ h => h⟩

theorem wW2_val : (wW2 (Δ := Δ) (Γ := Γ)).1 = chainW2 := rfl

/-- ⭐⭐⭐ **CONDITION (3) — for every `rec`**, through the walk rather than the
    view.  ⚠ The view here **fires** (I.3 proves it must), so this is the only
    available exit. -/
theorem chainW2_composeMutLoanRight_none (hwa : aW.WellFormed DW Δ)
    (hwb : bW2.WellFormed DW Δ) (hr : (chainW2 (Δ := Δ) (Γ := Γ)).Reachable)
    (hf : (chainW2 (Δ := Δ) (Γ := Γ)).Fresh)
    (rec : ComposeRec DW Δ ((chainW2 (Δ := Δ) (Γ := Γ)).comp₁,
      (chainW2 (Δ := Δ) (Γ := Γ)).decl, (chainW2 (Δ := Δ) (Γ := Γ)).mass)) :
    composeMutLoanRight hwa hwb (chainW2 (Δ := Δ) (Γ := Γ)) hr hf wW2 rec
      = none :=
  GateBridge2.composeMutLoanRight_eq_none_of_walk hwa hwb _ hr hf wW2 rec
    (by rw [wW2_val]; exact chainW2_mutLoanRightForgetOr_none _)

/-- ⭐⭐ **CONDITION (4) — FREE**, by the view-level END-KEYED decline (I.0.c). -/
theorem chainW2_composeForgetGate_none (hD : DW.WellFormed)
    (hwa : aW.WellFormed DW Δ)
    (rec : ComposeRec DW Δ ((chainW2 (Δ := Δ) (Γ := Γ)).comp₁,
      (chainW2 (Δ := Δ) (Γ := Γ)).decl, (chainW2 (Δ := Δ) (Γ := Γ)).mass)) :
    composeForgetGate hD hwa (chainW2 (Δ := Δ) (Γ := Γ)) wW2 rec = none :=
  GateBridge2.composeForgetGate_none_of_not_endsInGate hD hwa _ wW2 rec
    (by rw [wW2_val]; exact chainW2_not_endsInGate)

theorem chainW2_reachable : (chainW2 (Δ := Δ) (Γ := Γ)).Reachable :=
  GenChain.Reachable.entry _ _

theorem chainW2_fresh : (chainW2 (Δ := Δ) (Γ := Γ)).Fresh := by
  simp [GenChain.Fresh, GenChain.stamps, GenChain.nodes, Gen.nodes,
    SubtypeVT.nodes, SubtypeVT.skel, SubtypeT.skel, ForgettableT.skel,
    chainW2, genW, gW, genMLRW, gMLRW, hfmTrueW, DerivSkel.nodes,
    DerivSkel.stamps, SubTag.isUnfold, listUpTo]

theorem bW2_wellFormed : bW2.WellFormed DW Δ := by
  simp only [bW2, Value.WellFormed]
  exact mW_wellFormed (Δ := Δ)

/-- ⭐⭐⭐⭐ **THE SECOND CAPSTONE — `Hgate` IS FALSE, INDEPENDENTLY OF §K's
    DECLINE DEPENDENCY'S BRANCH.**

    Same declaration, same front element, **different last element and different
    surviving arm**.  ⭐ Where §K's witness pays for arm 15 and gets arm 12 free,
    this one pays for arm 12 and gets arm 15 free — so the two refutations
    exercise *disjoint* halves of the covariant gate cell.

    ⚠ **Honest scope**: both still route through the same front-element decline
    (`forgetBack_genW_none`), so both die if `ForgettableT.unfoldFields?` learns
    to serve a `Subtype-Cons-Adt` at a non-zero constructor index.  What this
    second witness buys is independence from **everything downstream of the
    marker** — the gate-walk half, `EndsInGate`, `asMutLoanRight?`'s propagation
    and the END-KEYED walk decline (I.0) are all on different sides in the two
    proofs. -/
theorem hgate_false_mutLoanRight
    (H : Assembly.GatedGuardResidual DW Δ Γ .covariant DW_wellFormed)
    (rec : ComposeRec DW Δ ((chainW2 (Δ := Δ) (Γ := Γ)).comp₁,
      (chainW2 (Δ := Δ) (Γ := Γ)).decl, (chainW2 (Δ := Δ) (Γ := Γ)).mass)) :
    False :=
  GateBridge2.hgate_false_of_two_declines_forall_rec DW_wellFormed H
    aW_wellFormed bW2_wellFormed (chainW2 (Δ := Δ) (Γ := Γ))
    chainW2_reachable chainW2_fresh wW2
    (by rw [wW2_val]; exact chainW2_lastIsGated)
    (fun r => chainW2_composeMutLoanRight_none aW_wellFormed bW2_wellFormed _ _ r)
    (fun r => chainW2_composeForgetGate_none DW_wellFormed aW_wellFormed r) rec

end LaneGate


/-! # M. ⛔⛔ `Coverage.ForgetBackTotalOn allBase` — REFUTED **AT EVERY BUDGET**

⚠⚠ **DECAY-LAW CORRECTION TO MY OWN §19, made before anyone relied on it.**
I wrote that this lane "refutes `hT`".  ⛔ **`hT` was ALREADY known false** and I
should have grepped before claiming novelty:

* `Scratch/AppendMeasure.lean:7` — *"`hT` = `Coverage.ForgetBackTotalOn allBase`
  is FALSE as literally stated (the budget `gc` is universally quantified;
  `Scratch/ForgetTotalRefute.lean` refutes it at `gc = zeroGC`)"*;
* `Scratch/ScanWalkTotal.lean:18` — *"the `hT` consumed here is the ORIGINAL
  `Coverage.ForgetBackTotalOn`, which is REFUTED as a statement."*

⭐⭐⭐ **But what IS new is the thing those two modules are counting on.**  The
known refutation is **budget-induced**: it works by handing `forgetBack` an
exhausted `gc`, so `FrozenGC.splice?` declines.  The repair in flight is
therefore a *budget-aware* restatement — `AppendMeasure.lean:7` again:

> The provable object is the **budget-aware** restatement, in which `gc.X` is the
> enclosing chain's own measure `(c.comp₁, c.decl, c.mass)` — which is what the
> sole consumer, `Hole16.cov_composeForgetGate_of_endsInGate`, actually supplies.

⛔⛔ **That repair does not work on the all-`base` domain, and §K proves it.**
`forgetBack_genW_none` holds for **every** `gc` — the budget is a bound variable
of the theorem, never used — because the decline happens at `forgetUnfoldFront`,
a **missing dispatch arm**, and the splice is never reached.  ⇒ **no restatement
of the budget can rescue `ForgetBackTotalOn` at `allBase`.**

⭐ And this is precisely the refutation `ForgetTotalProbe` §3 asked for and
declined to attempt:

> **To complete a refutation one needs a chain `c` and an `hf` such that**
> 1. `c` is in the domain `P` actually used — `fun c => c.AllUses GenKinds.allBase`, and
> 2. every non-splice arm of `forgetBack` declines on `c`, so the splice is forced.
> **[I]** (2) is the work … I have not done it.

⭐ (2) is `dispatch_is_unfold_arm` plus K.3, and the result is stronger than the
ask: the splice is not *forced*, it is **never reached**. -/

namespace LaneGate

theorem singleGenW_allBase :
    (GenChain.single (genW (Δ := Δ) (Γ := Γ))).AllUses GenKinds.allBase :=
  trivial

/-- ⭐⭐⭐ **`hT` FAILS AT EVERY BUDGET, on a chain in its own declared domain.**
    ⚠ Note `gc` is an *argument*: the caller may pick any budget it likes,
    including the enclosing chain's own measure, and the witness still declines. -/
theorem forgetBackTotalOn_allBase_false {Γ : LftCtx} (gc : FrozenGC DW Δ) :
    ¬ Coverage.ForgetBackTotalOn (D := DW) (Δ := Δ)
        (fun {_ _ _} c => c.AllUses GenKinds.allBase) := by
  intro hT
  have h := hT (GenChain.single (genW (Δ := Δ) (Γ := Γ)))
    (hfmW (Δ := Δ) (Γ := Γ)) gc singleGenW_allBase
  rw [forgetBack_genW_none gc (hfmW (Δ := Δ) (Γ := Γ))] at h
  exact absurd h (by simp)

end LaneGate


/-! # N. ⭐⭐⭐ A **THIRD** ROUTE — and this one retires the decline dependency

⛔⛔ **CORRECTION FIRST, because the supervisor is about to broadcast it:**
§L's `¬EndsInGate` route does **NOT** make the refutation independent of the
`FGen`/`FG` repair.  I said so in §25 and I say it again here: **both** §K and §L
route through the *same* front-element decline `forgetBack_genW_none`, whose
engine is `ForgettableT.unfoldFields?`.  §L buys independence from everything
**downstream of the marker** — nothing more.

⭐⭐ **THIS section is the one that retires the dependency**, by declining at a
**different arm with a different repair**: `forgetAdt`'s variance guard.

```
match hf.adtView with
| .struct … => none
| .adt C … =>
    @dite _ (∀ j hj hj' ij, C.vars[j]? = some (some ij) →
               (D.lookup T).tyVarVariance j = .covariant)
      (Classical.propDecidable _) (fun hG => …) (fun _ => none)   -- ⭐ HERE
```

⭐⭐⭐ **`TypeDecl.WfForgettable` forbids a selected parameter from being
`contravariant` — it does NOT forbid `invariant`** (`DeclWellFormed.lean:252-255`).
And `forgetAdt`'s guard demands `= .covariant`.  ⇒ **an INVARIANT selected type
parameter is well-formed and makes the guard FALSE.**

⛔ Caution #1 again: the guard is a classical `dite` with `some`/`none` branches,
so the proof **refutes the proposition** (exhibit `j = 0`) and never reduces the
term. -/

namespace LaneGate

/-- ⭐ One **invariant** type parameter, selected by the forget clause at
    `inside = false`; two field-less constructors so no `Forgettable-Struct`
    derivation exists. -/
def tdV : TypeDecl where
  lifetimes := []
  typeVars := [⟨"a", .invariant⟩]
  constructors := [⟨[]⟩, ⟨[]⟩]
  move := none
  forget := some ⟨false, [some false]⟩
  «end» := [false]
  lifetimeConstraints := ∅

def DV : DeclCtx := ⟨fun s => if s = "V" then some tdV else none⟩

theorem DV_lookup : DV.lookup "V" = tdV := by simp [DeclCtx.lookup, DV]

def aV : Value := .adt "V" [] [.lit .i32]

/-- The front element: `Subtype-Adt` at an **invariant** argument position. -/
def gV : SubtypeT DV Δ Γ aV aV :=
  SubtypeT.adt (T := "V") (αs := []) (αs' := []) (τs := [.lit .i32])
    (τs' := [.lit .i32]) rfl rfl rfl (fun i hi => absurd hi (by simp)) rfl
    (fun j hj => by
      have hj0 : j = 0 := Nat.lt_one_iff.mp (by simpa using hj)
      subst hj0
      -- ⭐ **cast-free**: `(DV.lookup "V").tyVarVariance 0` and
      -- `[.lit .i32][0]` both reduce definitionally, so `exact` unifies
      -- directly.  ⛔ An intervening `rw` would insert a `cast`, and
      -- `(cast h X).skel` does not reduce — which is what blocked
      -- `chainV.Fresh`.
      exact SubtypeVT.invariant (SubtypeT.refl rfl) (SubtypeT.refl rfl))

def genV : Gen DV Δ Γ .covariant aV aV :=
  Gen.base (SubtypeVT.covariant (gV (Δ := Δ) (Γ := Γ)))

/-- ⭐⭐⭐ **N.1 — `forgetAdt` DECLINES on an INVARIANT selected parameter.**
    The arm's own classical guard demands `tyVarVariance j = .covariant`;
    `TypeDecl.WfForgettable` only forbids `.contravariant`.  ⇒ this declaration
    is well formed and the guard is **false**.

    ⛔ Caution #1: the guard is `@dite _ P (Classical.propDecidable _)` with
    `some`/`none` branches.  The proof **refutes `P`** by exhibiting `j = 0`; it
    never reduces the term. -/
theorem forgetAdt_genV_none {ins : Bool} (c : GenChain DV Δ Γ .covariant aV aV)
    (hf : ForgettableT DV Δ Γ ins aV)
    (hle : MLe (GenChain.single (genV (Δ := Δ) (Γ := Γ))).measure c.measure)
    (hnd : (GenChain.single (genV (Δ := Δ) (Γ := Γ))).nodes.Sublist c.nodes)
    (rc : ForgetRec DV Δ (ForgetState.comp₁ c hf, hf.size, c.decl, c.mass)) :
    forgetAdt c (GenChain.single genV) hf hle hnd rc = none := by
  simp only [forgetAdt]
  split
  · rfl
  · rename_i ar heq
    obtain ⟨T, αs, τs, αs', τs', hA, hB, ac⟩ := ar
    have h1 := hA.down
    have h2 := hB.down
    simp only [aV, Value.adt.injEq] at h1 h2
    obtain ⟨rfl, rfl, rfl⟩ := h1
    obtain ⟨-, h2a, h2b⟩ := h2
    subst h2a
    subst h2b
    dsimp only
    split
    · rfl
    · rename_i C hlenα hlenτ hC hins hlft qs hn hsz hqnd heq2
      have hCV : C = ⟨false, [some false]⟩ := by
        rw [DV_lookup] at hC; exact (Option.some.inj hC).symm
      subst hCV
      refine dif_neg (fun hG => ?_)
      have h0 := hG 0 (by simp) (by simp) false rfl
      rw [DV_lookup] at h0
      simp [tdV, TypeDecl.tyVarVariance] at h0

/-- ⭐ **N.2 — normalisation is the identity on this element too**, by `rfl`. -/
theorem normaliseFull_genV :
    GenChain.normaliseFull ((GenChain.single (genV (Δ := Δ) (Γ := Γ))).decl + 1)
        (GenChain.single genV) (Nat.lt_succ_self _)
      = PSum.inl ⟨genV, MLe.rfl _, List.Sublist.refl _⟩ := rfl

/-- ⭐ **N.2.a — the `Forgettable-Struct` arm declines, BY PAYLOAD.**
    `AdtStructFieldsG` carries `b = .cons T 0 …`; this chain's right endpoint is
    an `.adt`.  ⭐ Refuting the payload avoids computing the view, which is what
    `rfl`/`unfold` cannot do here without a definitional blow-up. -/
theorem forgetStructFront_genV_none {ins : Bool}
    (c : GenChain DV Δ Γ .covariant aV aV) (hf : ForgettableT DV Δ Γ ins aV)
    (hle : MLe (GenChain.single (genV (Δ := Δ) (Γ := Γ))).measure c.measure)
    (hnd : (GenChain.single (genV (Δ := Δ) (Γ := Γ))).nodes.Sublist c.nodes)
    (rc : ForgetRec DV Δ (ForgetState.comp₁ c hf, hf.size, c.decl, c.mass)) :
    forgetStructFront c (GenChain.single genV) hf hle hnd rc = none := by
  simp only [forgetStructFront]
  split
  · rfl
  · rename_i v _
    obtain ⟨T, αs, τs, αs', τs', ha, hb, hlenα, hlenτ, hone, fs, hnodes⟩ := v
    have hT : T = "V" := by
      simp only [aV, Value.adt.injEq] at ha; exact ha.1.symm
    subst hT
    rw [DV_lookup] at hone
    simp [tdV] at hone

/-- ⭐⭐ **N.2.b — `ForgettableT.unfoldFields?` declines when the declaration has
    more than one constructor.**  Its second guard sends an `.adt` target to
    `hf.adtView`; the `.adt` view answers `none` outright, and the `.struct` view
    carries `hone : constructors.length = 1`, which two constructors refute.

    ⛔ Caution #1: both guards are classical `dite`s — the propositions are
    refuted, the terms are never reduced. -/
theorem unfoldFields?_none_of_not_single_ctor {D : DeclCtx} {Δ : TyVarCtx}
    {Γ : LftCtx} {ins : Bool} {b : Value} {T : String}
    {αs' : List (Option Lifetime)} {τs' : List Value} {ctor : Nat}
    {right : List Value}
    (hb : b.HasAdtFields D T αs' τs' ctor right)
    (hf : ForgettableT D Δ Γ ins b)
    (hnc : b ≠ .cons T ctor αs' τs' right)
    (hone : (D.lookup T).constructors.length ≠ 1) :
    ForgettableT.unfoldFields? hb hf = none := by
  unfold ForgettableT.unfoldFields?
  rw [dif_neg hnc]
  split
  · rename_i h
    obtain ⟨hbeq, hc0⟩ := h
    subst hc0
    subst hbeq
    dsimp only
    split
    · rcases hb with ⟨-, hr⟩ | ⟨υs, hv, -⟩
      · subst hr; rfl
      · exact absurd hv (by simp)
    · rename_i τf hlenα hlenτ hone' hft fsf hn hsz hndF heq2
      exact absurd hone' hone
  · rfl

/-- ⭐ **N.2.c — hence the `Subtype-Cons-Adt` arm declines here too.** -/
theorem forgetUnfoldFront_genV_none {ins : Bool}
    (c : GenChain DV Δ Γ .covariant aV aV) (hf : ForgettableT DV Δ Γ ins aV)
    (hle : MLe (GenChain.single (genV (Δ := Δ) (Γ := Γ))).measure c.measure)
    (hnd : (GenChain.single (genV (Δ := Δ) (Γ := Γ))).nodes.Sublist c.nodes)
    (rc : ForgetRec DV Δ (ForgetState.comp₁ c hf, hf.size, c.decl, c.mass)) :
    forgetUnfoldFront c (GenChain.single genV) hf hle hnd rc = none := by
  simp only [forgetUnfoldFront]
  split
  · rfl
  · rename_i v _
    have hT : v.T = "V" := by
      rcases v.ha with ⟨hv, _⟩ | ⟨υs, hv, _⟩
      · simp only [aV, Value.adt.injEq] at hv; exact hv.1.symm
      · exact absurd hv (by simp [aV])
    rw [unfoldFields?_none_of_not_single_ctor v.hb hf (by simp [aV])
      (by rw [hT, DV_lookup]; simp [tdV])]

theorem isRefl?_genV_none :
    (genV (Δ := Δ) (Γ := Γ)).isRefl? = none := rfl

/-- ⭐⭐ **N.2.d — the WHOLE dispatch declines** on this element.

    ⚠ The eleven arms before `forgetAdt` are each `rfl`-`none` (value shapes),
    but the cascade does **not** collapse by a single `rfl` the way §K's did —
    because `forgetAdt` itself is not `rfl`-`none`, so the `match` never reduces
    past it.  ⭐ Putting the eleven in the context as hypotheses and letting
    `simp only` rewrite them **inside** the unfolded cascade is what closes it;
    a hand-written `match` on the right-hand side does not, because it elaborates
    to a *different* auxiliary matcher than `forgetDispatch`'s own. -/
theorem dispatch_genV_none {ins : Bool} (gc : FrozenGC DV Δ)
    (c : GenChain DV Δ Γ .covariant aV aV) (hf : ForgettableT DV Δ Γ ins aV)
    (hnr : (GenChain.single (genV (Δ := Δ) (Γ := Γ))).NoRefl)
    (hle : MLe (GenChain.single (genV (Δ := Δ) (Γ := Γ))).measure c.measure)
    (hnd : (GenChain.single (genV (Δ := Δ) (Γ := Γ))).nodes.Sublist c.nodes)
    (rc : ForgetRec DV Δ (ForgetState.comp₁ c hf, hf.size, c.decl, c.mass)) :
    forgetDispatch c (GenChain.single genV) hnr hf hle hnd gc rc = none := by
  have h_forgetFront : forgetFront (D := DV) (Δ := Δ) (Γ := Γ) (ins := ins)
      (a := aV) (b := aV) (GenChain.single genV) = none := by rfl
  have h_forgetBox : forgetBox c (GenChain.single genV) hnr hf hle hnd rc = none := by rfl
  have h_forgetTuple : forgetTuple c (GenChain.single genV) hnr hf hle hnd rc = none := by rfl
  have h_forgetMutLoan : forgetMutLoan c (GenChain.single genV) hf hle hnd rc = none := by rfl
  have h_forgetShrLoan : forgetShrLoan c (GenChain.single genV) hf hle hnd rc = none := by rfl
  have h_forgetMutLoanSame : forgetMutLoanSame c (GenChain.single genV) hf hle hnd rc = none := by rfl
  have h_forgetShrLoanRight : forgetShrLoanRight c (GenChain.single genV) hf hle hnd rc = none := by rfl
  have h_forgetMutBorrow : forgetMutBorrow c (GenChain.single genV) hf hle hnd gc rc = none := by rfl
  have h_forgetMutLoanDeadLeft : forgetMutLoanDeadLeft c (GenChain.single genV) hf hle hnd rc = none := by rfl
  have h_forgetShrLoanDeadLeft : forgetShrLoanDeadLeft c (GenChain.single genV) hf hle hnd rc = none := by rfl
  have h_forgetMutLoanRightFront : forgetMutLoanRightFront c (GenChain.single genV) hf hle hnd rc = none := by rfl
  simp only [forgetDispatch, h_forgetFront, h_forgetBox, h_forgetTuple,
    h_forgetMutLoan, h_forgetShrLoan, h_forgetMutLoanSame, h_forgetShrLoanRight,
    h_forgetMutBorrow, h_forgetMutLoanDeadLeft, h_forgetShrLoanDeadLeft,
    h_forgetMutLoanRightFront, forgetAdt_genV_none c hf hle hnd rc,
    forgetStructFront_genV_none c hf hle hnd rc,
    forgetUnfoldFront_genV_none c hf hle hnd rc]

theorem isRefl?_genV_none' :
    (genV (Δ := Δ) (Γ := Γ)).isRefl? = none := rfl

/-- ⭐⭐⭐ **N.3 — THE SECOND, DISJOINT FRONT-ELEMENT DECLINE.**  `forgetBack`
    refuses to cross this element for **every** carrier and **every** budget, and
    it does so at `forgetAdt`'s **variance guard** — *not* at
    `ForgettableT.unfoldFields?`.

    ⭐ `a = b` here, so the `isRefl?` shortcut is refuted by the **derivation**
    (`Subtype-Adt` is not `Subtype-Refl`), not by the endpoints. -/
theorem forgetBack_genV_none {ins : Bool} (gc : FrozenGC DV Δ)
    (hf : ForgettableT DV Δ Γ ins aV) :
    forgetBack (GenChain.single (genV (Δ := Δ) (Γ := Γ))) hf gc = none := by
  rw [forgetBack, forgetBackFuel,
    show forgetShape? (D := DV) (Δ := Δ) (Γ := Γ) (ins := ins) aV = none from rfl]
  simp only []
  rw [normaliseFull_genV]
  simp only []
  split
  · rename_i hab hg
    rw [isRefl?_genV_none] at hg
    exact absurd hg (by simp)
  · exact dispatch_genV_none gc _ hf _ _ _ _

/-! ## N.4 — the third witness chain, and a refutation on a DISJOINT dependency -/

def hfV : ForgettableT DV Δ Γ false aV :=
  ForgettableT.adt (v := aV) (T := "V") (C := ⟨false, [some false]⟩) (αs := [])
    (τs := [.lit .i32])
    rfl (by rw [DV_lookup]; rfl) (by rw [DV_lookup]; rfl)
    (by rw [DV_lookup]; rfl)
    (fun h => absurd h (by simp))
    ⟨[], rfl, (fun i hi => absurd hi (by simp)),
      (fun c hc => by rw [DV_lookup] at hc; exact absurd hc (by simp [tdV]))⟩
    (fun j hj ij hij => by
      have hj0 : j = 0 := Nat.lt_one_iff.mp (by simpa using hj)
      subst hj0
      exact ForgettableT.lit rfl)

def bV : Value := .bot aV

def gateV : SubtypeT DV Δ Γ aV bV :=
  SubtypeT.bot (v₀ := aV) (τ_b := aV) rfl rfl (hfV (Δ := Δ) (Γ := Γ))
    (Compat.refl rfl)

def genGateV : Gen DV Δ Γ .covariant aV bV :=
  Gen.base (SubtypeVT.covariant (gateV (Δ := Δ) (Γ := Γ)))

def chainV : GenChain DV Δ Γ .covariant aV bV :=
  .cons (genV (Δ := Δ) (Γ := Γ)) (.single (genGateV (Δ := Δ) (Γ := Γ)))

theorem chainV_lastIsGated : (chainV (Δ := Δ) (Γ := Γ)).lastIsGated :=
  Or.inr (Or.inl rfl)

theorem chainV_asMutLoanRight_none :
    (chainV (Δ := Δ) (Γ := Γ)).asMutLoanRight? = none := by
  cases h : (chainV (Δ := Δ) (Γ := Γ)).asMutLoanRight? with
  | none => rfl
  | some v => exact absurd v.2.2.2.1.down (by simp [bV])

theorem chainV_forgetGateBack_none (hD : DV.WellFormed) (gc : FrozenGC DV Δ)
    (hwa : aV.WellFormed DV Δ) :
    GenChain.forgetGateBack? hD gc (chainV (Δ := Δ) (Γ := Γ)) hwa = none := by
  simp only [chainV, GenChain.forgetGateBack?]
  split
  · rfl
  · rename_i v _
    rw [forgetBack_genV_none gc v.2]

theorem chainV_forgetGateBackWalk_none (hD : DV.WellFormed) (gc : FrozenGC DV Δ)
    (hwa : aV.WellFormed DV Δ) :
    GenChain.forgetGateBackWalk? hD gc (chainV (Δ := Δ) (Γ := Γ)) hwa = none := by
  simp only [chainV, GenChain.forgetGateBackWalk?]
  split
  · rfl
  · rename_i v _
    rw [genV, forgetStepOr?_collapses_on_base gc _ v.2, ← genV,
      forgetBack_genV_none gc v.2]

theorem chainV_forgetGateBackOr_none (hD : DV.WellFormed) (gc : FrozenGC DV Δ)
    (hwa : aV.WellFormed DV Δ) :
    GenChain.forgetGateBackOr? hD gc (chainV (Δ := Δ) (Γ := Γ)) hwa = none := by
  simp only [GenChain.forgetGateBackOr?, chainV_forgetGateBack_none hD gc hwa,
    chainV_forgetGateBackWalk_none hD gc hwa]

theorem chainV_normal : (chainV (Δ := Δ) (Γ := Γ)).Normal := ⟨rfl, rfl⟩
theorem chainV_noRefl : (chainV (Δ := Δ) (Γ := Γ)).NoRefl := ⟨rfl, rfl⟩
theorem chainV_flipFree : (chainV (Δ := Δ) (Γ := Γ)).FlipFree := ⟨rfl, rfl⟩

noncomputable def wV : Normalised (chainV (Δ := Δ) (Γ := Γ)) :=
  ⟨chainV, MLe.rfl _, chainV_normal, chainV_noRefl,
    (chainV (Δ := Δ) (Γ := Γ)).covers_self, List.Subperm.refl _,
    chainV_flipFree, fun _ h => h⟩

theorem wV_val : (wV (Δ := Δ) (Γ := Γ)).1 = chainV := rfl

theorem chainV_composeForgetGate_none (hD : DV.WellFormed)
    (hwa : aV.WellFormed DV Δ)
    (rec : ComposeRec DV Δ ((chainV (Δ := Δ) (Γ := Γ)).comp₁,
      (chainV (Δ := Δ) (Γ := Γ)).decl, (chainV (Δ := Δ) (Γ := Γ)).mass)) :
    composeForgetGate hD hwa (chainV (Δ := Δ) (Γ := Γ)) wV rec = none := by
  rw [composeForgetGate_cov_eq hD hwa _ wV rec, wV_val,
    chainV_forgetGateBackOr_none hD _ hwa]

theorem chainV_composeMutLoanRight_none (hwa : aV.WellFormed DV Δ)
    (hwb : bV.WellFormed DV Δ) (hr : (chainV (Δ := Δ) (Γ := Γ)).Reachable)
    (hf : (chainV (Δ := Δ) (Γ := Γ)).Fresh)
    (rec : ComposeRec DV Δ ((chainV (Δ := Δ) (Γ := Γ)).comp₁,
      (chainV (Δ := Δ) (Γ := Γ)).decl, (chainV (Δ := Δ) (Γ := Γ)).mass)) :
    composeMutLoanRight hwa hwb (chainV (Δ := Δ) (Γ := Γ)) hr hf wV rec = none :=
  GateBridge2.composeMutLoanRight_eq_none_of_view hwa hwb _ hr hf wV rec
    (by rw [wV_val]; exact chainV_asMutLoanRight_none)

theorem chainV_reachable : (chainV (Δ := Δ) (Γ := Γ)).Reachable :=
  GenChain.Reachable.entry _ _

theorem DV_mem_iff (T : String) : DV.Mem T ↔ T = "V" := by
  simp [DeclCtx.Mem, DV]

theorem DV_wellFormed : DV.WellFormed := by
  intro T hT
  rw [DV_mem_iff] at hT
  subst hT
  rw [DV_lookup]
  refine ⟨⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩, ?_, ?_, ?_, ?_, ?_⟩ <;>
    simp [tdV, TypeDecl.WellFormedCtors, TypeDecl.WfVarianceCond,
      TypeDecl.WfMoveable, TypeDecl.WfForgettable, TypeDecl.WfLftConstraints]

theorem aV_wellFormed : aV.WellFormed DV Δ := by
  simp [aV, Value.WellFormed, DV_mem_iff, DV_lookup, tdV]

theorem bV_wellFormed : bV.WellFormed DV Δ := by
  simp only [bV, Value.WellFormed]
  exact aV_wellFormed (Δ := Δ)

theorem chainV_fresh : (chainV (Δ := Δ) (Γ := Γ)).Fresh := by
  simp [GenChain.Fresh, GenChain.stamps, GenChain.nodes, Gen.nodes,
    SubtypeVT.nodes, SubtypeVT.skel, SubtypeT.skel, ForgettableT.skel,
    chainV, genV, gV, genGateV, gateV, hfV, DerivSkel.nodes, DerivSkel.stamps,
    SubTag.isUnfold, listUpTo]
  split <;> simp [DerivSkel.nodes]

/-- ⭐⭐⭐ **THE THIRD CAPSTONE — `Hgate` is false at a THIRD, differently-guarded
    front element.**

    The front element declines at **`forgetAdt`'s variance guard**, refuted by an
    **invariant** clause-selected type parameter — which `TypeDecl.WfForgettable`
    permits (`DeclWellFormed.lean:252-255` forbids only `.contravariant`).  That
    guard's repair is disjoint from `FGen`/`FG`; and `forgetStructFront` declines
    here for a third independent reason (`V` declares **two** constructors,
    refuting `Forgettable-Struct`'s `hone : constructors.length = 1` in all three
    places that demand it).

    ⛔⛔ **BUT DO NOT CALL THIS "INDEPENDENT OF THE `FGen` DEPENDENCY". I checked,
    and it is not — my PROOF still routes through `ForgettableT.unfoldFields?`.**
    Measured by dependency closure, with the §K capstone as control:

    ```
    hgate_false            reached=2896  hT=0  unfoldFields?=7
    hgate_false_mutLoanRight reached=2894 hT=0 unfoldFields?=7
    hgate_false_variance   reached=2900  hT=0  unfoldFields?=7   ⛔ same
    ```

    ⭐ **The FACT is plausibly disjoint; the PROOF is not.**
    `GenChain.asUnfoldFront?` should be `none` on a `Subtype-Adt` element —
    `SubtypeT.adtFields?` reads `Subtype-Cons` / `-Cons-Adt` / `-Adt-Struct`, not
    `Subtype-Adt` — in which case `forgetUnfoldFront` declines *without*
    `unfoldFields?` at all.  ⚠ **I could not prove that**: `unfold`+`rfl` on the
    view is a definitional blow-up (it ran >10 min before I killed it), so
    `forgetUnfoldFront_genV_none` goes the long way round, through
    `unfoldFields?_none_of_not_single_ctor`.

    ⇒ ⭐ **What §N buys, stated exactly**: a repair to `unfoldFields?`'s
    `ctor ≠ 0` branch kills §K and §L but **not** this; a repair to `forgetAdt`'s
    variance condition kills this but **not** §K/§L.  ⛔ A repair that serves the
    `Forgettable-Adt` target — which is what `ForgetBack.lean:818` names as
    `FGen`/`FG` — would still threaten all three **as currently proved**.
    ⭐ **Closing that last gap is one lemma: `asUnfoldFront? (single genV) = none`,
    proved by refuting the view's payload rather than computing it.** -/
theorem hgate_false_variance
    (H : Assembly.GatedGuardResidual DV Δ Γ .covariant DV_wellFormed)
    (rec : ComposeRec DV Δ ((chainV (Δ := Δ) (Γ := Γ)).comp₁,
      (chainV (Δ := Δ) (Γ := Γ)).decl, (chainV (Δ := Δ) (Γ := Γ)).mass)) :
    False :=
  GateBridge2.hgate_false_of_two_declines_forall_rec DV_wellFormed H
    aV_wellFormed bV_wellFormed (chainV (Δ := Δ) (Γ := Γ))
    chainV_reachable chainV_fresh wV
    (by rw [wV_val]; exact chainV_lastIsGated)
    (fun r => chainV_composeMutLoanRight_none aV_wellFormed bV_wellFormed _ _ r)
    (fun r => chainV_composeForgetGate_none DV_wellFormed aV_wellFormed r) rec

end LaneGate

/-! ## laneGate — the imported facts §H/§I lean on, audited

⭐ All three are `sorryAx`-free, so §H's and §I's own audit lines mean what they
say.

⛔⛔ **And the contrast, machine-checked out of band** (this module is *below*
`BC/Proofs/Transitivity.lean` in the import graph, so `#print axioms` cannot
reach those names from here; the check was run with the import in place):

```
'BorrowCheck.BC.Subtype.trans'          depends on axioms: [propext, sorryAx, Classical.choice, Quot.sound]
'BorrowCheck.BC.Subtype.transOfCompose' depends on axioms: [propext, sorryAx, Classical.choice, Quot.sound]
'BorrowCheck.BC.Forgettable.of_subtype' depends on axioms: [propext, sorryAx, Classical.choice, Quot.sound]
```

⇒ ⭐ that is exactly why `forgettable_left_of_endsInGate` takes `hpres` as a
hypothesis instead of citing `Forgettable.of_subtype`. -/
section LaneGateAudit
#print axioms BorrowCheck.BC.GateBridge2.cov_lastIsGated_cases
#print axioms BorrowCheck.BC.GateBridge2.forgetGateBackOr_none_of_not_endsInGate
#print axioms BorrowCheck.BC.GateBridge2.composeMutLoanRight_eq_none_of_view
#print axioms BorrowCheck.BC.GateBridge2.forgettable_left_of_endsInGate
#print axioms BorrowCheck.BC.GateBridge2.shape_route_vacuous_on_endsInGate
#print axioms BorrowCheck.BC.GateBridge2.composeForgetGate_none_of_not_endsInGate
#print axioms BorrowCheck.BC.GateBridge2.asMutLoanRight?_isSome_of_lastIsGated_of_not_endsInGate
#print axioms BorrowCheck.BC.GateBridge2.hgate_false_of_two_declines_forall_rec
#print axioms BorrowCheck.BC.GateBridge2.LaneGate.forgetBack_none_of_dispatch_none
#print axioms BorrowCheck.BC.GateBridge2.LaneGate.dispatch_is_unfold_arm
#print axioms BorrowCheck.BC.GateBridge2.LaneGate.unfoldFields?_none_of_ctor_ne_zero
#print axioms BorrowCheck.BC.GateBridge2.LaneGate.forgetBack_genW_none
#print axioms BorrowCheck.BC.GateBridge2.LaneGate.chainW_composeForgetGate_none
#print axioms BorrowCheck.BC.GateBridge2.LaneGate.chainW_composeMutLoanRight_none
#print axioms BorrowCheck.BC.GateBridge2.LaneGate.DW_wellFormed
#print axioms BorrowCheck.BC.GateBridge2.LaneGate.hgate_false
#print axioms BorrowCheck.BC.GateBridge2.composeMutLoanRight_eq_none_of_walk
#print axioms BorrowCheck.BC.GateBridge2.LaneGate.chainW2_not_endsInGate
#print axioms BorrowCheck.BC.GateBridge2.LaneGate.chainW2_mutLoanRightForgetOr_none
#print axioms BorrowCheck.BC.GateBridge2.LaneGate.chainW2_composeMutLoanRight_none
#print axioms BorrowCheck.BC.GateBridge2.LaneGate.chainW2_composeForgetGate_none
#print axioms BorrowCheck.BC.GateBridge2.LaneGate.hgate_false_mutLoanRight
#print axioms BorrowCheck.BC.GateBridge2.LaneGate.forgetBackTotalOn_allBase_false
#print axioms BorrowCheck.BC.GateBridge2.LaneGate.forgetAdt_genV_none
#print axioms BorrowCheck.BC.GateBridge2.LaneGate.normaliseFull_genV
#print axioms BorrowCheck.BC.GateBridge2.LaneGate.forgetStructFront_genV_none
#print axioms BorrowCheck.BC.GateBridge2.LaneGate.unfoldFields?_none_of_not_single_ctor
#print axioms BorrowCheck.BC.GateBridge2.LaneGate.forgetUnfoldFront_genV_none
#print axioms BorrowCheck.BC.GateBridge2.LaneGate.dispatch_genV_none
#print axioms BorrowCheck.BC.GateBridge2.LaneGate.forgetBack_genV_none
#print axioms BorrowCheck.BC.GateBridge2.LaneGate.chainV_composeForgetGate_none
#print axioms BorrowCheck.BC.GateBridge2.LaneGate.chainV_composeMutLoanRight_none
#print axioms BorrowCheck.BC.GateBridge2.LaneGate.DV_wellFormed
#print axioms BorrowCheck.BC.GateBridge2.LaneGate.chainV_fresh
#print axioms BorrowCheck.BC.GateBridge2.LaneGate.hgate_false_variance
end LaneGateAudit

end GateBridge2
end BorrowCheck.BC
