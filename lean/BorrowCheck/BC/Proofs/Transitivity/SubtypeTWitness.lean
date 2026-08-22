/-
  BorrowCheck.BC.Proofs.Transitivity.SubtypeTWitness — machine-checked witnesses for the
  measure's failure modes.

  The Python model (`reports/genchain_model_v2.py`) is a cheap refutation tool,
  but it is an *abstraction*, and three wrong diagnoses have already been traced
  to places where it did not match the calculus (§43, §47, §48 of
  `reports/report-main-subtype-trans-height-bound.md`).  A witness built from the
  real definitions has no such gap: it is the calculus.

  This module holds one witness, for the blocker of §48.

  ## What §48 claims

  `Gen.npromoAt` charges a substitution block at **its own** polarity, and
  `SubtypeVT.npromoAt` selects *one half* of each type-argument premise.  But
  `WfVariance-Adt` checks the `j`-th argument of a declared ADT at
  `p.compose ((D.lookup U).tyVarVariance j)`, so descending a block into an ADT
  argument **changes its polarity** — and the descendant then charges the *other*
  half.  `comp₁` is the first component of a lexicographic measure, so if it can
  rise, the recursion is not ordered.

  The three lemmas below establish exactly that, with nothing assumed:

  * `polarity_flips` — a well-formed declaration exists whose field type is an
    ADT at a contravariant parameter, so that a block born at `covariant` (the
    only polarity `TypeDecl.WfVarianceCond` checks a field type at) has its ADT
    argument checked at `contravariant`;
  * `charge_gap` — a type-argument premise exists whose `covariant` charge is `0`
    and whose `contravariant` charge is `1`;
  * `npromoAt_rises` — putting the two together: the descendant's charge exceeds
    the parent's.
-/
import BorrowCheck.BC.Proofs.Transitivity.SubtypeTMeasure

namespace BorrowCheck.BC
namespace Witness

/-! ## The declarations

`Tc` has a single type variable, `a0`, occurring on the **promise** side of a
mutable borrow.  `WfVariance-MutBorrow` checks the promise at `p.reverse`, so
`a0` is declared `contravariant` — and the declaration is well formed, which is
what `tc_wfVariance` below states. -/

/-- `type Tc⟨a0^-⟩ = C(&mut ρ a0 ())`. -/
def tcDecl : TypeDecl where
  lifetimes := []
  typeVars := [⟨"a0", .contravariant⟩]
  constructors := [⟨[.mutBorrow none (.var "a0") (.tuple [])]⟩]
  move := none
  forget := none
  «end» := [false]
  lifetimeConstraints := ∅

/-- `type T0 = C()`: a single constructor with no fields.  Its only role is to
    provide a value pair related by `Subtype-Cons-Adt`, i.e. a derivation with an
    ADT-unfolding node. -/
def t0Decl : TypeDecl where
  lifetimes := []
  typeVars := []
  constructors := [⟨[]⟩]
  move := none
  forget := none
  «end» := []
  lifetimeConstraints := ∅

/-- `type Tb⟨a0^-⟩ = C(Tc⟨a0⟩)`.

    This is the declaration a substitution block runs over.  Its single field
    type is `σ` below — an **ADT at a contravariant parameter**, which is what
    makes the descent flip polarity. -/
def tbDecl : TypeDecl where
  lifetimes := []
  typeVars := [⟨"a0", .contravariant⟩]
  constructors := [⟨[.adt "Tc" [] [.var "a0"]]⟩]
  move := none
  forget := none
  «end» := [false]
  lifetimeConstraints := ∅

/-- The declaration context. -/
def D : DeclCtx :=
  ⟨fun T =>
    if T = "Tc" then some tcDecl
    else if T = "T0" then some t0Decl
    else if T = "Tb" then some tbDecl
    else none⟩

@[simp] theorem lookup_Tc : D.lookup "Tc" = tcDecl := rfl
@[simp] theorem lookup_T0 : D.lookup "T0" = t0Decl := rfl

/-- The declared field type a block is born over. -/
def σ : Value := .adt "Tc" [] [.var "a0"]

/-! ## The polarity flips

`Tc`'s only parameter is declared `contravariant`, so `WfVariance-Adt` checks
`σ`'s argument at `covariant.compose contravariant = contravariant`. -/

/-- `Tc`'s parameter is contravariant. -/
theorem tc_variance : tcDecl.tyVarVariance 0 = .contravariant := rfl

/-- **The composed polarity is `contravariant`.**  This is the whole mechanism:
    a block over `σ` at `covariant` descends into a block at `contravariant`. -/
theorem polarity_flips :
    Variance.compose .covariant ((D.lookup "Tc").tyVarVariance 0)
      = .contravariant := rfl

/-- **The declaration is well formed at the variance discipline.**  `σ` really
    can be a declared field type: `TypeDecl.WfVarianceCond` checks field types at
    `covariant`, and this is that check, discharged. -/
theorem tb_wfVariance : WfVariance D false .covariant tbDecl σ := by
  refine WfVariance.adt (U := "Tc") (αs := []) (τs := [.var "a0"]) rfl rfl
    (by intro i hi; simp at hi) rfl ?_
  intro j hj
  have hj' : j = 0 := by simpa using hj
  subst hj'
  exact WfVariance.var (i := 0) (by simp [tbDecl]) rfl rfl rfl

/-- …and so `tbDecl` satisfies `TypeDecl.WfVarianceCond`: it is a legitimate
    declaration, not an artefact. -/
theorem tb_wfVarianceCond : tbDecl.WfVarianceCond D := by
  intro C hC τ hτ
  have : C = ⟨[σ]⟩ := by simpa [tbDecl, σ] using hC
  subst this
  have : τ = σ := by simpa using hτ
  subst this
  exact tb_wfVariance

/-! ## The charge gap

A premise declared `contravariant` is a `SubtypeVT.contravariant` node, and
`SubtypeVT.npromoAt` gives it charge `0` at `covariant` and its full count at
`contravariant`.  Any derivation with an ADT-unfolding node makes the gap
non-trivial; the smallest is `Subtype-Cons-Adt` on `T0`. -/

/-- `T0()` — the constructor value. -/
def consT0 : Value := .cons "T0" 0 [] [] []

/-- `T0` — the folded value. -/
def adtT0 : Value := .adt "T0" [] []

/-- `Subtype-Cons-Adt` from `T0()` to `T0`: one ADT-unfolding node. -/
def unfold {Δ : TyVarCtx} {Γ : LftCtx} : SubtypeT D Δ Γ consT0 adtT0 :=
  .consAdt 0 rfl rfl (.adt rfl rfl rfl (by intro i hi; simp at hi) rfl
      (by intro j hj; simp at hj))
    (by simp [t0Decl]) rfl (by simp [TypeDecl.fieldTypes, t0Decl, TypeDecl.ctor])
    (by intro k hk; simp at hk)

/-- It carries exactly one ADT-unfolding node. -/
theorem unfold_npromo {Δ : TyVarCtx} {Γ : LftCtx} :
    (unfold (Δ := Δ) (Γ := Γ)).npromo = 1 := rfl

/-- The type-argument premise: a `contravariant` comparison whose single
    derivation is `unfold`. -/
def premise {Δ : TyVarCtx} {Γ : LftCtx} :
    SubtypeVT D Δ Γ .contravariant adtT0 consT0 :=
  .contravariant unfold

/-- **The gap.**  The very same premise is charged `0` by a block at `covariant`
    and `1` by a block at `contravariant`. -/
theorem charge_gap {Δ : TyVarCtx} {Γ : LftCtx} :
    (premise (Δ := Δ) (Γ := Γ)).npromoAt .covariant = 0 ∧
      (premise (Δ := Δ) (Γ := Γ)).npromoAt .contravariant = 1 :=
  ⟨rfl, rfl⟩

/-! ## The two blocks, and the rise

`σ` is well formed and has the declared arity, so a substitution block over it
can be built; the remaining side conditions (`SharedSubtypeV` for each parameter,
and `SubstWfOk`, which needs `D.WellFormed`) are taken as hypotheses.  **None of
them appears in `Gen.npromoAt`**, so assuming them costs the argument nothing —
they only witness that the two blocks are objects the construction could hold. -/

/-- The type-argument premise family: one premise, at `contravariant`. -/
def ps {Δ : TyVarCtx} {Γ : LftCtx} : ∀ i, i < tbDecl.typeVars.length →
    SubtypeVT D Δ Γ (tbDecl.tyVarVariance i)
      ((tbDecl.tyArg [adtT0] (tbDecl.tyVarName i)).getD (.var (tbDecl.tyVarName i)))
      ((tbDecl.tyArg [consT0] (tbDecl.tyVarName i)).getD (.var (tbDecl.tyVarName i)))
  | 0, _ => premise
  | _ + 1, h => absurd h (by simp [tbDecl])

/-- `σ` is well formed at the declaration's binders. -/
theorem σ_wf : σ.WellFormed D tbDecl.boundTyVarCtx := by
  rw [σ, Value.WellFormed]
  refine ⟨⟨by simp [DeclCtx.Mem, D], rfl, rfl⟩, ?_⟩
  intro τ hτ
  have : τ = .var "a0" := by simpa using hτ
  subst this
  rw [Value.WellFormed]
  simp [TypeDecl.boundTyVarCtx, TypeDecl.boundTypeVars, tbDecl]

/-- …and has the declared arity. -/
theorem σ_arity : σ.ArityOk D := ⟨rfl, trivial, trivial⟩

/-- The argument of `σ`, at the polarity `WfVariance-Adt` checks it at. -/
theorem var_wfVariance : WfVariance D false .contravariant tbDecl (.var "a0") :=
  WfVariance.var (i := 0) (by simp [tbDecl]) rfl rfl rfl

/-- **`comp₁` rises.**  The parent is a block over `σ` at `covariant`; the child
    is what descending it into `σ`'s ADT argument produces — the *same* premise
    family, over the declared type `.var "a0"`, at `contravariant`
    (`polarity_flips`).  The parent is charged `0` and the child `1`.

    ⚠ **The old name `comp₁_rises` was misleading and was corrected (§258).**
    What rises is `GenChain.npromoAt`, the polarity-split **sum** and the first
    component of `GenChain.measure`.  It is **not** `GenChain.comp₁`, which since
    the migration is `DerivSkel.card c.nodes` — a *set* — and which this witness
    says nothing about; a set does not rise across a descent, and that is exactly
    why the migration happened.

    The superseded docstring said: "`Gen.npromoAt` is `comp₁`'s per-element
    charge and `comp₁` is the first component of `GenChain.measure`, so this
    single step makes the measure increase."  Both clauses were true before the
    migration and are false after it — `comp₁` is no longer `npromoAt`'s
    aggregate, and `comp₁` is not `GenChain.measure`'s first component.

    The result itself is unaffected and remains load-bearing: it is the
    refutation that forced the migration, and it is why
    `MLt.of_card_le_of_descends_normalised` **discards** the first component of
    the `Descends`/`MLe` it is handed.  The descent pays only `comp₂`:
    `sizeOf (.var "a0") < sizeOf σ`. -/
theorem npromoAt_rises {Δ : TyVarCtx} {Γ : LftCtx}
    (hτsh : ∀ j (hj : j < tbDecl.typeVars.length),
      SharedSubtypeV D Δ Γ (tbDecl.typeVars[j]).variance
        ((tbDecl.tyArg [adtT0] (tbDecl.typeVars[j]).name).getD
          (.var (tbDecl.typeVars[j]).name))
        ((tbDecl.tyArg [consT0] (tbDecl.typeVars[j]).name).getD
          (.var (tbDecl.typeVars[j]).name)))
    (hok : SubstWfOk D tbDecl Δ [adtT0] [consT0]) :
    (Gen.subst (D := D) (Δ := Δ) (Γ := Γ) tbDecl σ [] [] [adtT0] [consT0]
        tb_wfVariance σ_wf σ_arity (by intro l hl; simp [tbDecl] at hl)
        hτsh hok ps).npromoAt = 0 ∧
      (Gen.subst (D := D) (Δ := Δ) (Γ := Γ) tbDecl (.var "a0") [] []
        [adtT0] [consT0] var_wfVariance
        (by rw [Value.WellFormed];
            simp [TypeDecl.boundTyVarCtx, TypeDecl.boundTypeVars, tbDecl])
        trivial (by intro l hl; simp [tbDecl] at hl)
        hτsh hok ps).npromoAt = 1 := by
  constructor
  · simp only [Gen.npromoAt, tbDecl]
    rfl
  · simp only [Gen.npromoAt, tbDecl]
    rfl

/-- The step the rise happens at is a genuine descent: it strictly decreases
    `comp₂`, which is why nothing else can pay for it. -/
theorem decl_size_drops : sizeOf (Value.var "a0") < sizeOf σ := by
  simp only [σ, Value.adt.sizeOf_spec, Value.var.sizeOf_spec,
    List.cons.sizeOf_spec, List.nil.sizeOf_spec]
  omega

/-! ## The replacement charge, on the same witness

`npromoAt_rises` refutes charging a block at *its own polarity*.  The candidate that
replaces it charges a **premise family** as a whole — both halves of every
premise — once, for as long as any element of the state refers to it *or descends
from it*.  It is `measure_ghost` in `reports/genchain_model_v2.py`, where it
survives 86 563 model transitions and all five targeted transitions, and it is
§32.8's proposal.

The point of the definition is that it does not read a polarity at all, so the
descent that breaks the old charge cannot move it.  On this witness: the parent
and the child carry the *same* family, so the charge is the same. -/

/-- **The family charge.**  A premise family costs both halves of every premise,
    once — not the half a polarity selects.

    Compare `Gen.npromoAt`'s `subst` case, which is
    `sumUpTo … fun i hi => (ps i hi).npromoAt p`. -/
noncomputable def famCharge {Δ : TyVarCtx} {Γ : LftCtx} (T_d : TypeDecl)
    {τs τs' : List Value}
    (ps : ∀ i, i < T_d.typeVars.length →
      SubtypeVT D Δ Γ (T_d.tyVarVariance i)
        ((T_d.tyArg τs (T_d.tyVarName i)).getD (.var (T_d.tyVarName i)))
        ((T_d.tyArg τs' (T_d.tyVarName i)).getD (.var (T_d.tyVarName i)))) :
    Nat :=
  sumUpTo T_d.typeVars.length fun i hi => (ps i hi).npromo

/-- **The family charge does not move at the step that breaks the old one.**

    There is nothing to prove: `npromoAt_rises` builds both blocks from the *same*
    `ps`, and `famCharge` is a function of `T_d` and `ps` alone.  That is the
    whole design — the old charge could move because it re-read the family at the
    descendant's polarity, and a charge that never reads a polarity cannot.

    Its value here is `1`: the family holds exactly one ADT-unfolding node,
    counted once however many blocks refer to it. -/
theorem famCharge_value {Δ : TyVarCtx} {Γ : LftCtx} :
    famCharge (Δ := Δ) (Γ := Γ) tbDecl (τs := [adtT0]) (τs' := [consT0]) ps
      = 1 := rfl

/-- **The two charges disagree on this witness.**  The old one reads `0` where
    the family holds `1`, because the block's polarity selects the empty half —
    and that is the slack the descendant then consumes. -/
theorem charges_disagree {Δ : TyVarCtx} {Γ : LftCtx}
    (hτsh : ∀ j (hj : j < tbDecl.typeVars.length),
      SharedSubtypeV D Δ Γ (tbDecl.typeVars[j]).variance
        ((tbDecl.tyArg [adtT0] (tbDecl.typeVars[j]).name).getD
          (.var (tbDecl.typeVars[j]).name))
        ((tbDecl.tyArg [consT0] (tbDecl.typeVars[j]).name).getD
          (.var (tbDecl.typeVars[j]).name)))
    (hok : SubstWfOk D tbDecl Δ [adtT0] [consT0]) :
    (Gen.subst (D := D) (Δ := Δ) (Γ := Γ) tbDecl σ [] [] [adtT0] [consT0]
        tb_wfVariance σ_wf σ_arity (by intro l hl; simp [tbDecl] at hl)
        hτsh hok ps).npromoAt <
      famCharge (Δ := Δ) (Γ := Γ) tbDecl (τs := [adtT0]) (τs' := [consT0]) ps := by
  have h0 := (npromoAt_rises (Δ := Δ) (Γ := Γ) hτsh hok).1
  have h1 : famCharge (Δ := Δ) (Γ := Γ) tbDecl (τs := [adtT0])
      (τs' := [consT0]) ps = 1 := famCharge_value
  omega

end Witness
end BorrowCheck.BC
