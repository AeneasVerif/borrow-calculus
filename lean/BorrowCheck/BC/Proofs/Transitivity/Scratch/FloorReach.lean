/-
  Scratch.FloorReach — is the "covariant residue floor" reachable?

  Additive probe.  Not imported by `BorrowCheck.BC`.  No `sorry`, no `axiom`,
  no `native_decide`.

  The question: the measured covariant residue floor (99 / 1 473 / 18 912 at
  chain lengths ≤2 / ≤3 / ≤4) was reported to consist entirely of five shapes,
  every one of which carries a `Gen.declSub` element.  Does
  `NoDeclSub.reachable_allUses_noDeclSub_uncond` make all of them unreachable?
-/
import BorrowCheck.BC.Proofs.Transitivity.NoDeclSub
import BorrowCheck.BC.Proofs.Transitivity.SubtypeTCompose

namespace BorrowCheck.BC
namespace FloorReach

open NoDeclSub

variable {D : DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx}

/-! ## 1. The flag really is the second field, and it really is `False`. -/

example : GenKinds.noDeclSub.subst = True := rfl
example : GenKinds.noDeclSub.declSub = False := rfl
example : GenKinds.noDeclSub.flip = True := rfl
example : GenKinds.noDeclSub.both = True := rfl
example : (NDS : GenKinds) = GenKinds.noDeclSub := rfl

/-! ## 2. `Uses NDS` rejects a `declSub`, bare or wrapped. -/

/-- A bare `declSub` element never satisfies `Uses NDS`.  Universally quantified
    over all thirteen premises of the constructor. -/
theorem declSub_not_uses {p : Variance} (T_d : TypeDecl) (σ_c σ_p : Value)
    (Γ_d : LftCtx) (αs : List (Option Lifetime)) (τs : List Value)
    (hD : D.WellFormed) (hsub : SubtypeV D T_d.tyVarCtx Γ_d p σ_c σ_p)
    (hok : SubstOk D Δ T_d.tyVarCtx T_d αs τs Γ_d Γ)
    (har_c : σ_c.ArityOk D) (har_p : σ_p.ArityOk D)
    (hwf_c : σ_c.WellFormed D T_d.tyVarCtx)
    (hwf_p : σ_p.WellFormed D T_d.tyVarCtx) :
    ¬ (Gen.declSub (D := D) (Δ := Δ) (Γ := Γ) (p := p) T_d σ_c σ_p Γ_d αs τs
        hD hsub hok har_c har_p hwf_c hwf_p).Uses NDS :=
  id

/-- `flip` is transparent to the rejection: `Gen.Uses` recurses through it. -/
theorem flip_declSub_not_uses {p : Variance} (T_d : TypeDecl) (σ_c σ_p : Value)
    (Γ_d : LftCtx) (αs : List (Option Lifetime)) (τs : List Value)
    (hD : D.WellFormed) (hsub : SubtypeV D T_d.tyVarCtx Γ_d p σ_c σ_p)
    (hok : SubstOk D Δ T_d.tyVarCtx T_d αs τs Γ_d Γ)
    (har_c : σ_c.ArityOk D) (har_p : σ_p.ArityOk D)
    (hwf_c : σ_c.WellFormed D T_d.tyVarCtx)
    (hwf_p : σ_p.WellFormed D T_d.tyVarCtx) :
    ¬ (Gen.flip (Gen.declSub (D := D) (Δ := Δ) (Γ := Γ) (p := p)
        T_d σ_c σ_p Γ_d αs τs hD hsub hok har_c har_p hwf_c hwf_p)).Uses NDS :=
  fun h => h.2

/-! ## 3. The floor's shape: `[base[X], declSub[X,X]]`.

    The five reported survivors differ only in which rule the `base` head
    applies and which head the two declared types share; all five have the same
    *element-constructor* skeleton, which is the only thing `AllUses` reads.  So
    one generic theorem covers all five, for **every** instantiation. -/

/-- A two-element chain whose second element is a `declSub` never satisfies
    `AllUses NDS` — whatever the `base` head is. -/
theorem floorShape_not_allUses {p : Variance} {a : Value}
    (T_d : TypeDecl) (σ_c σ_p : Value)
    (Γ_d : LftCtx) (αs : List (Option Lifetime)) (τs : List Value)
    (hD : D.WellFormed) (hsub : SubtypeV D T_d.tyVarCtx Γ_d p σ_c σ_p)
    (hok : SubstOk D Δ T_d.tyVarCtx T_d αs τs Γ_d Γ)
    (har_c : σ_c.ArityOk D) (har_p : σ_p.ArityOk D)
    (hwf_c : σ_c.WellFormed D T_d.tyVarCtx)
    (hwf_p : σ_p.WellFormed D T_d.tyVarCtx)
    (h : SubtypeVT D Δ Γ p a (σ_c.substDecl T_d αs τs)) :
    ¬ (GenChain.cons (Gen.base h)
        (GenChain.single (Gen.declSub T_d σ_c σ_p Γ_d αs τs
          hD hsub hok har_c har_p hwf_c hwf_p))).AllUses NDS :=
  fun hu => hu.2

/-- ✅ **The floor shape is not `Reachable`.**  This is the whole question, at
    the shape the measurement reported. -/
theorem floorShape_not_reachable {p : Variance} {a : Value}
    (T_d : TypeDecl) (σ_c σ_p : Value)
    (Γ_d : LftCtx) (αs : List (Option Lifetime)) (τs : List Value)
    (hD : D.WellFormed) (hsub : SubtypeV D T_d.tyVarCtx Γ_d p σ_c σ_p)
    (hok : SubstOk D Δ T_d.tyVarCtx T_d αs τs Γ_d Γ)
    (har_c : σ_c.ArityOk D) (har_p : σ_p.ArityOk D)
    (hwf_c : σ_c.WellFormed D T_d.tyVarCtx)
    (hwf_p : σ_p.WellFormed D T_d.tyVarCtx)
    (h : SubtypeVT D Δ Γ p a (σ_c.substDecl T_d αs τs)) :
    ¬ (GenChain.cons (Gen.base h)
        (GenChain.single (Gen.declSub T_d σ_c σ_p Γ_d αs τs
          hD hsub hok har_c har_p hwf_c hwf_p))).Reachable :=
  fun hr => floorShape_not_allUses T_d σ_c σ_p Γ_d αs τs hD hsub hok
    har_c har_p hwf_c hwf_p h
    (NoDeclSub.reachable_allUses_noDeclSub_uncond hr)

/-- The mirror shape `[declSub[X,X], base[X]]` — the residue row recorded at
    `report-blockctor-scope.md:405` — is unreachable for the same reason. -/
theorem floorShapeMirror_not_reachable {p : Variance} {b : Value}
    (T_d : TypeDecl) (σ_c σ_p : Value)
    (Γ_d : LftCtx) (αs : List (Option Lifetime)) (τs : List Value)
    (hD : D.WellFormed) (hsub : SubtypeV D T_d.tyVarCtx Γ_d p σ_c σ_p)
    (hok : SubstOk D Δ T_d.tyVarCtx T_d αs τs Γ_d Γ)
    (har_c : σ_c.ArityOk D) (har_p : σ_p.ArityOk D)
    (hwf_c : σ_c.WellFormed D T_d.tyVarCtx)
    (hwf_p : σ_p.WellFormed D T_d.tyVarCtx)
    (h : SubtypeVT D Δ Γ p (σ_p.substDecl T_d αs τs) b) :
    ¬ (GenChain.cons (Gen.declSub T_d σ_c σ_p Γ_d αs τs
          hD hsub hok har_c har_p hwf_c hwf_p)
        (GenChain.single (Gen.base h))).Reachable :=
  fun hr => (NoDeclSub.reachable_allUses_noDeclSub_uncond hr).1

/-! ## 4. ⚠ The chain `composeFuel` actually dispatches on.

    `composeFuel` takes `hr : c.Reachable`, but every one of the eighteen guards
    runs on `w.1`, the `Normalised` witness `normaliseFullFlip` returns — see
    e.g. `composeMutLoan`, `match hml : GenChain.asMutLoan? w.1`
    (`SubtypeTCompose.lean:1325`).  So the residue is a statement about `w.1`,
    not about `c`.  Both routes to `w.1.AllUses NDS` are checked here. -/

/-- Route 1 — via the `Reachable.normalise` constructor. -/
theorem dispatched_reachable {p : Variance} {a b : Value}
    {c : GenChain D Δ Γ p a b} (hr : c.Reachable) (w : Normalised c) :
    w.1.Reachable :=
  .normalise c hr w

/-- Route 1, continued. -/
theorem dispatched_noDeclSub {p : Variance} {a b : Value}
    {c : GenChain D Δ Γ p a b} (hr : c.Reachable) (w : Normalised c) :
    w.1.AllUses NDS :=
  NoDeclSub.reachable_allUses_noDeclSub_uncond (.normalise c hr w)

/-- Route 2 — via `Normalised`'s **seventh** clause, which transports every
    `GenKinds` invariant.  Independent of the `Reachable` constructor. -/
theorem dispatched_noDeclSub' {p : Variance} {a b : Value}
    {c : GenChain D Δ Γ p a b} (hr : c.Reachable) (w : Normalised c) :
    w.1.AllUses NDS :=
  w.2.2.2.2.2.2.2 NDS (NoDeclSub.reachable_allUses_noDeclSub_uncond hr)

/-- ✅✅ **The dispatch point itself.**  Stated on `normaliseFullFlip`'s own
    result, at `composeFuel`'s own fuel `c.decl + 1`: in the `.inr` branch — the
    only branch that consults a guard, and hence the only branch that can fall
    through to the `sorry` — the dispatched chain is `Reachable` **and** carries
    no `declSub`. -/
theorem dispatch_point {p : Variance} {a b : Value}
    {c : GenChain D Δ Γ p a b} (hr : c.Reachable) :
    match GenChain.normaliseFullFlip (c.decl + 1) c (Nat.lt_succ_self _) with
    | .inl _ => True
    | .inr w => w.1.Reachable ∧ w.1.AllUses NDS := by
  cases GenChain.normaliseFullFlip (c.decl + 1) c (Nat.lt_succ_self _) with
  | inl g => trivial
  | inr w =>
      exact ⟨dispatched_reachable hr w, dispatched_noDeclSub hr w⟩

/-- The same, for an arbitrary fuel — so nothing hangs on the particular
    `c.decl + 1`. -/
theorem dispatch_point_any_fuel {p : Variance} {a b : Value}
    {c : GenChain D Δ Γ p a b} (hr : c.Reachable) (n : Nat) (hn : c.decl < n) :
    match GenChain.normaliseFullFlip n c hn with
    | .inl _ => True
    | .inr w => w.1.Reachable ∧ w.1.AllUses NDS := by
  cases GenChain.normaliseFullFlip n c hn with
  | inl g => trivial
  | inr w =>
      exact ⟨dispatched_reachable hr w, dispatched_noDeclSub hr w⟩

/-! ## 5. Is the theorem vacuous?

    Two ways it could be: `Reachable` could be empty, or `AllUses NDS` could be
    true of everything.  Neither holds. -/

/-- `Reachable` is inhabited — concretely, at the compose entry, with no
    hypotheses at all beyond a declaration context. -/
theorem reachable_nonempty (D : DeclCtx) (Δ : TyVarCtx) (Γ : LftCtx)
    (v : Value) :
    GenChain.Reachable
      (GenChain.cons
        (Gen.base (D := D) (Δ := Δ) (Γ := Γ)
          (SubtypeVT.covariant (SubtypeT.refl (v₀ := v) (τ := v) rfl)))
        (GenChain.single
          (Gen.base (SubtypeVT.covariant (SubtypeT.refl (v₀ := v) (τ := v) rfl))))) :=
  .entry _ _

/-- And that inhabitant does satisfy `AllUses NDS`, as it must. -/
example (D : DeclCtx) (Δ : TyVarCtx) (Γ : LftCtx) (v : Value) :
    (GenChain.cons
        (Gen.base (D := D) (Δ := Δ) (Γ := Γ)
          (SubtypeVT.covariant (SubtypeT.refl (v₀ := v) (τ := v) rfl)))
        (GenChain.single
          (Gen.base (SubtypeVT.covariant
            (SubtypeT.refl (v₀ := v) (τ := v) rfl))))).AllUses NDS :=
  NoDeclSub.reachable_allUses_noDeclSub_uncond (reachable_nonempty D Δ Γ v)

/-- `AllUses NDS` is **not** true of every chain — so the theorem is not an
    unfolding of `True`.  Premised on the mere existence of one `declSub`
    element, i.e. on the constructor's thirteen premises being satisfiable at
    *some* instance. -/
theorem allUses_NDS_not_trivial {p : Variance} {a : Value}
    (T_d : TypeDecl) (σ_c σ_p : Value)
    (Γ_d : LftCtx) (αs : List (Option Lifetime)) (τs : List Value)
    (hD : D.WellFormed) (hsub : SubtypeV D T_d.tyVarCtx Γ_d p σ_c σ_p)
    (hok : SubstOk D Δ T_d.tyVarCtx T_d αs τs Γ_d Γ)
    (har_c : σ_c.ArityOk D) (har_p : σ_p.ArityOk D)
    (hwf_c : σ_c.WellFormed D T_d.tyVarCtx)
    (hwf_p : σ_p.WellFormed D T_d.tyVarCtx)
    (h : SubtypeVT D Δ Γ p a (σ_c.substDecl T_d αs τs)) :
    ¬ (∀ {D' : DeclCtx} {Δ' : TyVarCtx} {Γ' : LftCtx} {p' : Variance}
        {a' b' : Value} (c : GenChain D' Δ' Γ' p' a' b'), c.AllUses NDS) := by
  intro hall
  exact floorShape_not_allUses T_d σ_c σ_p Γ_d αs τs hD hsub hok
    har_c har_p hwf_c hwf_p h (hall _)

/-! ## 6. ⚠ Which polarities does `Reachable` actually reach?

    Relevant because the residue that survives the `declSub` cut is **not**
    uniform across polarity.  The compose entry is covariant, but the
    `mutLoanRightFront` descent concludes at `p.reverse`
    (`GenChain.asMutLoanRightFirst?`, `MutLoanRight.lean:637`), so a covariant
    reachable chain has contravariant reachable children. -/

example : Variance.covariant.reverse = Variance.contravariant := rfl
example : Variance.contravariant.reverse = Variance.covariant := rfl

/-- The `Gen.both` constructor produces an **invariant** element out of two
    covariant ones, so invariant chains are in the language too. -/
example {a b : Value} (g : Gen D Δ Γ .covariant a b)
    (g' : Gen D Δ Γ .covariant b a) :
    Gen D Δ Γ .invariant a b := .both g g'

section PolarityCheck
open GenChain
-- The descent whose child is at the *reverse* polarity: note `p.reverse` in the
-- payload's type.  At `p = .covariant` the child chain is CONTRAVARIANT.
#check @GenChain.Reachable.mutLoanRightFront
#check @GenChain.asMutLoanRightFirst?

/-- Typed witness that the payload's chain really is indexed at `p.reverse` and
    at `Γ.kill α`: this `example` would not typecheck otherwise. -/
example {p : Variance} {a b : Value} (c : GenChain D Δ Γ p a b)
    (v : (α : Option Lifetime) ×' (τ' : Value) ×'
      ({x : Value} → SubtypeVT D Δ (Γ.kill α) p.reverse x τ' →
        ForgettableT D Δ Γ true x → SubtypeVT D Δ Γ p a x) ×'
      PLift (a = Value.mutLoan α τ') ×'
      { c' : GenChain D Δ (Γ.kill α) p.reverse b τ' //
        Descends c'.measure c.measure ∧ c'.nodes.Subperm c.nodes })
    (_hv : v ∈ c.asMutLoanRightFirst?) :
    GenChain D Δ (Γ.kill v.1) p.reverse b v.2.1 := v.2.2.2.2.1
end PolarityCheck

end FloorReach
end BorrowCheck.BC

/-! ## 6. Axiom audit.  ⚠ Re-run after every edit: a failed edit makes Lean
    insert `sorryAx`, and `#print axioms` would then report it. -/

section Audit
open BorrowCheck.BC
#print axioms BorrowCheck.BC.NoDeclSub.reachable_allUses_noDeclSub_uncond
#print axioms BorrowCheck.BC.NoDeclSub.reachable_allUses_noDeclSub
#print axioms BorrowCheck.BC.FloorReach.declSub_not_uses
#print axioms BorrowCheck.BC.FloorReach.flip_declSub_not_uses
#print axioms BorrowCheck.BC.FloorReach.floorShape_not_allUses
#print axioms BorrowCheck.BC.FloorReach.floorShape_not_reachable
#print axioms BorrowCheck.BC.FloorReach.floorShapeMirror_not_reachable
#print axioms BorrowCheck.BC.FloorReach.dispatched_reachable
#print axioms BorrowCheck.BC.FloorReach.dispatched_noDeclSub
#print axioms BorrowCheck.BC.FloorReach.dispatched_noDeclSub'
#print axioms BorrowCheck.BC.FloorReach.dispatch_point
#print axioms BorrowCheck.BC.FloorReach.dispatch_point_any_fuel
#print axioms BorrowCheck.BC.FloorReach.reachable_nonempty
#print axioms BorrowCheck.BC.FloorReach.allUses_NDS_not_trivial
end Audit
