/-
  BorrowCheck.BC.Proofs.Transitivity.SubtypeTGhost — the replacement for `comp₁`.

  `Gen.npromoAt` charges a substitution block at **its own polarity**, taking one
  half of each type-argument premise.  `BC.Proofs.SubtypeTWitness` proves that
  charge **rises** when a block is descended into an ADT argument at a
  contravariant parameter (`comp₁_rises`), because `WfVariance-Adt` checks that
  argument at `p.compose (tyVarVariance j)` and the descendant then reads the
  *other* half.  Since `comp₁` is the first component of a lexicographic measure,
  that is fatal.

  Six candidates were tested on `reports/genchain_model_v2.py` — 86 563
  transitions across two block-exercising drivers, plus five hand-built
  transitions chosen to isolate the steps that matter.  Each of the three
  polarity- or reference-based candidates is refuted by exactly one of them:

  | candidate | refuted by |
  |---|---|
  | charge at the block's polarity (`Gen.npromoAt`, today) | the ADT-argument descent (§48) |
  | charge at the occurrence-polarity join | the `fmutBorrow` sandwich (§49) |
  | charge each family that a *block* refers to | handing out the last block of a family (§32.5) |

  What appeared to survive is §32.8's proposal: **charge a premise family once,
  in full, for as long as the state refers to it at all**, where "refers to it"
  includes holding a premise that was handed out of it.  That is what this module
  defines.

  ⚠ **IT IS NOT VALIDATED.**  A review of the model found that the suppression
  has a hole: a transition that moves a sub-derivation out of the chain into the
  *forgettability* slot (`ForgetState.measure`'s `hf.npromo`, and the
  `Subtype-Bot` / `…-Dead-Right` / `Subtype-MutableLoan-Right` cases that produce
  it) charges that derivation again while its family is still charged, and
  `comp₁` rises.  The model's drivers cannot generate it because their premise
  families are built only from `Subtype-Cons-Adt` / `Subtype-Adt-Struct` / `refl`
  nodes, so no family ever contains one of those rules.  See §52 of
  `reports/report-main-subtype-trans-height-bound.md`.

  Nothing here should be built on until that hole is closed.  The definitions are
  kept because the *shape* of the answer — a family charged once, carried by the
  state, with the elements that draw on it charged nothing — survived every other
  test, and because the module records precisely what has to be repaired.

  ## What that costs, and why it is affordable

  The charge is no longer a per-element sum: a family referred to by two elements
  — which is exactly what the sandwich does — must be charged *once*.  Family
  identity is not decidable (a family contains derivations), so the state carries
  its families **explicitly**, and the elements that refer to one are charged
  nothing.  `GenState` below is that pair.

  Nothing forces a family out of the list, so `comp₁` can only fall when the
  construction chooses to drop one — which is always sound, and never required.
  The obligation "every symbolic element's family is in the list" is a *proof*
  obligation of the construction, not part of the measure; the measure is total
  and monotone whatever the list contains.
-/
import BorrowCheck.BC.Proofs.Transitivity.SubtypeTMeasure

namespace BorrowCheck.BC

/-! ## Premise families -/

/-- **A premise family**: the type-argument premises of one `Subtype-Adt` node,
    which is the only thing that ever creates one (`Gen.fieldBlock`).

    It is the unit `comp₁` charges.  Its two argument lists are part of it
    because the premises' types mention them. -/
structure Family (D : DeclCtx) (Δ : TyVarCtx) (Γ : LftCtx) : Type where
  /-- The declaration the family's premises instantiate. -/
  T_d : TypeDecl
  /-- The left argument list. -/
  τs : List Value
  /-- The right argument list. -/
  τs' : List Value
  /-- One premise per type parameter, at the parameter's **declared** variance —
      exactly as `Subtype-Adt` states them, and exactly what `Gen.subst` carries. -/
  ps : ∀ i, i < T_d.typeVars.length →
    SubtypeVT D Δ Γ (T_d.tyVarVariance i)
      ((T_d.tyArg τs (T_d.tyVarName i)).getD (.var (T_d.tyVarName i)))
      ((T_d.tyArg τs' (T_d.tyVarName i)).getD (.var (T_d.tyVarName i)))

/-- **What a family costs.**  Both halves of every premise, once.

    Contrast `Gen.npromoAt`'s `subst` case, `sumUpTo … fun i hi =>
    (ps i hi).npromoAt p`, which reads only the half the block's polarity
    selects — and so changes when the block is descended into an ADT argument at
    a contravariant parameter.  This does not read a polarity at all, which is
    the entire point. -/
noncomputable def Family.charge {D : DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx}
    (f : Family D Δ Γ) : Nat :=
  sumUpTo f.T_d.typeVars.length fun i hi => (f.ps i hi).npromo

/-- The charge of a list of families. -/
noncomputable def Families.charge {D : DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx} :
    List (Family D Δ Γ) → Nat
  | [] => 0
  | f :: fs => f.charge + Families.charge fs

theorem Families.charge_le_cons {D : DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx}
    (f : Family D Δ Γ) (fs : List (Family D Δ Γ)) :
    Families.charge fs ≤ Families.charge (f :: fs) := by
  simp only [Families.charge]; omega

/-! ## The charge the elements carry

A symbolic element carries **nothing**: its content is a premise of a family, and
the family is charged by the state.  Only a real derivation is charged, and it is
charged in full — there is no half to select. -/

/-- **What the elements of a chain cost.**  A real derivation costs its
    `npromo`; every symbolic element costs nothing, because whatever it can reach
    belongs to a family the state charges.

    `flip` and `both` are additive, as in `Gen.npromoAt`: `flip` is the same
    derivation read backwards and `both` is two independent elements. -/
noncomputable def Gen.baseCharge {D : DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx}
    {p : Variance} {a b : Value} : Gen D Δ Γ p a b → Nat
  | .base h => h.npromo
  | .subst _ _ _ _ _ _ _ _ _ _ _ _ _ => 0
  | .declSub _ _ _ _ _ _ _ _ _ _ _ _ _ => 0
  | .flip g => g.baseCharge
  | .both g g' => g.baseCharge + g'.baseCharge

/-- The same, over a chain. -/
noncomputable def GenChain.baseCharge {D : DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx}
    {p : Variance} {a b : Value} : GenChain D Δ Γ p a b → Nat
  | .single g => g.baseCharge
  | .cons g c => g.baseCharge + c.baseCharge

@[simp] theorem GenChain.baseCharge_single {D : DeclCtx} {Δ : TyVarCtx}
    {Γ : LftCtx} {p : Variance} {a b : Value} (g : Gen D Δ Γ p a b) :
    (GenChain.single g).baseCharge = g.baseCharge := rfl

@[simp] theorem GenChain.baseCharge_cons {D : DeclCtx} {Δ : TyVarCtx}
    {Γ : LftCtx} {p : Variance} {a b c : Value} (g : Gen D Δ Γ p a b)
    (t : GenChain D Δ Γ p b c) :
    (GenChain.cons g t).baseCharge = g.baseCharge + t.baseCharge := rfl

/-- A symbolic element is charged nothing, whatever its polarity — which is what
    makes the ADT-argument descent free. -/
theorem Gen.baseCharge_subst {D : DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx}
    {p : Variance} (T_d : TypeDecl) (σ : Value) (αs αs' : List (Option Lifetime))
    (τs τs' : List Value) (hv : WfVariance D false p T_d σ)
    (hwf : σ.WellFormed D T_d.boundTyVarCtx) (har : σ.ArityOk D) (hα) (hτsh)
    (hok : SubstWfOk D T_d Δ τs τs') (ps) :
    (Gen.subst (D := D) (Δ := Δ) (Γ := Γ) T_d σ αs αs' τs τs' hv hwf har hα hτsh
      hok ps).baseCharge = 0 := rfl

/-! ## The state

The chain together with the families it refers to.  `comp₁` reads both. -/

/-- **The state the construction recurses on.**  A chain, and the premise
    families it refers to.

    The families are carried rather than recovered from the elements because
    family identity is not decidable — a family holds derivations — and because a
    family must survive the disappearance of the last element that refers to it:
    handing out the final premise of a family leaves a real derivation whose
    content the family already paid for, and charging it again is exactly the
    failure the `fam` candidate exhibits (§32.5). -/
structure GenState (D : DeclCtx) (Δ : TyVarCtx) (Γ : LftCtx) (p : Variance)
    (a b : Value) : Type where
  /-- The chain proper. -/
  chain : GenChain D Δ Γ p a b
  /-- The premise families the chain's symbolic elements draw on. -/
  fams : List (Family D Δ Γ)

/-- **`comp₁`, replacing `GenChain.npromoAt`.** -/
noncomputable def GenState.comp₁ {D : DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx}
    {p : Variance} {a b : Value} (s : GenState D Δ Γ p a b) : Nat :=
  Families.charge s.fams + s.chain.baseCharge

/-- **Dropping a family is always sound.**  Nothing obliges the construction to
    keep one, and dropping can only lower `comp₁` — which is why the list never
    has to be pruned to stay correct, only to make an inequality tight. -/
theorem GenState.comp₁_drop {D : DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx}
    {p : Variance} {a b : Value} (c : GenChain D Δ Γ p a b)
    (f : Family D Δ Γ) (fs : List (Family D Δ Γ)) :
    (GenState.mk c fs).comp₁ ≤ (GenState.mk c (f :: fs)).comp₁ := by
  simp only [GenState.comp₁, Families.charge]
  omega

/-- **A chain that holds no real derivation costs only its families.** -/
theorem GenState.comp₁_of_symbolic {D : DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx}
    {p : Variance} {a b : Value} (s : GenState D Δ Γ p a b)
    (h : s.chain.baseCharge = 0) : s.comp₁ = Families.charge s.fams := by
  simp only [GenState.comp₁, h, Nat.add_zero]

/-! ## Why the descent that broke `Gen.npromoAt` is free

`SubtypeTWitness.comp₁_rises` exhibits a block over `σ = adt Tc ⟨a0⟩` at
`covariant` whose ADT-argument descendant sits at `contravariant`, with the
parent charged `0` and the child `1`.  Both blocks are `Gen.subst … ps` over the
*same* family, and `Gen.baseCharge` gives a `subst` element `0` regardless — so
under `comp₁` the two states differ only in their family lists, which the descent
does not touch.

That is not a theorem to prove but a property of the definition, and it is worth
stating as one so that it cannot be lost: **no descent of a symbolic element can
move `comp₁`**, because a symbolic element contributes nothing to it. -/

/-- **Replacing one symbolic element by another leaves `comp₁` alone.**  Every
    descent of a block — into a box, a tuple, a mutable borrow's two sides, or an
    **ADT argument at any polarity** — is an instance. -/
theorem GenState.comp₁_symbolic_swap {D : DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx}
    {p q : Variance} {a b a' b' : Value} (g : Gen D Δ Γ p a b)
    (g' : Gen D Δ Γ q a' b') (fs : List (Family D Δ Γ))
    (hg : g.baseCharge = 0) (hg' : g'.baseCharge = 0) :
    (GenState.mk (.single g) fs).comp₁ = (GenState.mk (.single g') fs).comp₁ := by
  simp only [GenState.comp₁, GenChain.baseCharge_single, hg, hg']

end BorrowCheck.BC
