/-
  Scratch.SplitCheck — **a scratch experiment, not part of the construction.**

  Independent check of the parallel workstream's claim that invariant chains can
  be *derived* by a structural split rather than dispatched.

  ⚠ `Gen.halvesS` is not in this clone.  For a `base` element the structural
  split is forced and needs no definition of theirs:
      base (.invariant h₀ h₁)  ↦  (base (.covariant h₀), base (.covariant h₁))
  and every one of the sixteen letters of `Scratch/VarianceRepairs.lean` is a
  `base`.  For a two-element invariant chain
      [ inv(r₀|r₁), inv(r₂|r₃) ]   over   a → m → b
  the forward half is the covariant chain `[r₀, r₂] : a → b` and the backward
  half is `[r₃, r₁] : b → m → a` (reversed).  So the whole 16×16 question
  reduces to: **which of the sixteen COVARIANT pairs are claimed?**
-/
import BorrowCheck.BC.Proofs.Transitivity.SubtypeTCompose

namespace BorrowCheck.BC
namespace SplitCheck

def D : DeclCtx := ⟨fun _ => none⟩
abbrev Δ : TyVarCtx := TyVarCtx.empty
abbrev Γ : LftCtx := LftCtx.empty
def u : Value := .lit .i32
def uL : Value := .mutLoan none u

def dCmp  : SubtypeT D Δ Γ uL uL := .mutLoan rfl rfl (LftLe.refl rfl) (.refl rfl)
def dSame : SubtypeT D Δ Γ uL uL :=
  .mutLoanSame rfl rfl (.mutLoanDeadLeft rfl rfl .empty (.refl rfl))
def dDead : SubtypeT D Δ Γ uL uL :=
  .mutLoanDeadLeft rfl rfl .empty (.mutLoanSame rfl rfl (.refl rfl))
def dRight : SubtypeT D Δ Γ uL uL :=
  .mutLoanRight rfl rfl (.mutLoanDeadLeft rfl rfl .empty (.refl rfl))
    (.mutLoan rfl (.lit rfl) (Or.inl rfl))

/-- A two-element **covariant** chain from two of the four derivations. -/
def cc (x y : SubtypeT D Δ Γ uL uL) : GenChain D Δ Γ .covariant uL uL :=
  .cons (.base (.covariant x)) (.single (.base (.covariant y)))

def el (x : SubtypeT D Δ Γ uL uL) : Gen D Δ Γ .covariant uL uL :=
  .base (.covariant x)

/-! ## The sixteen covariant pairs.  Each line names the view that claims it. -/

theorem p_Cmp_Cmp     : (GenChain.asMutLoan?        (cc dCmp  dCmp )).isSome = true := rfl
theorem p_Cmp_Same    : (GenChain.asMutLoanSame?    (cc dCmp  dSame)).isSome = true := rfl
theorem p_Cmp_Right   : (GenChain.asMutLoanRight?   (cc dCmp  dRight)).isSome = true := rfl
theorem p_Cmp_Dead    : (GenChain.asLoanCancel?   (cc dCmp  dDead)).isSome = true := rfl

theorem p_Same_Cmp    : (GenChain.asLoanCancel?   (cc dSame dCmp )).isSome = true := rfl
theorem p_Same_Same   : (GenChain.asMutLoanSame?    (cc dSame dSame)).isSome = true := rfl
theorem p_Same_Right  : (GenChain.asMutLoanRight?   (cc dSame dRight)).isSome = true := rfl
theorem p_Same_Dead   : (GenChain.asLoanCancel?   (cc dSame dDead)).isSome = true := rfl

theorem p_Right_Cmp   : (GenChain.asMutLoanRight?   (cc dRight dCmp)).isSome = true := rfl
theorem p_Right_Same  : (GenChain.asMutLoanSame?    (cc dRight dSame)).isSome = true := rfl
theorem p_Right_Right : (GenChain.asMutLoanRight?   (cc dRight dRight)).isSome = true := rfl
theorem p_Right_Dead  : (GenChain.asLoanCancel?   (cc dRight dDead)).isSome = true := rfl

theorem p_Dead_Cmp    : (GenChain.asMutLoanDeadLeft? (cc dDead dCmp)).isSome = true := rfl
theorem p_Dead_Same   : (GenChain.asMutLoanDeadLeft? (cc dDead dSame)).isSome = true := rfl
theorem p_Dead_Right  : (GenChain.asMutLoanDeadLeft? (cc dDead dRight)).isSome = true := rfl
theorem p_Dead_Dead   : (GenChain.asMutLoanDeadLeft? (cc dDead dDead)).isSome = true := rfl

/-! ## Negative control — the file really elaborates, and `isSome = true` is not
free.  `asShrLoan?` must decline a mutable-loan chain. -/

theorem neg_control : (GenChain.asShrLoan? (cc dCmp dCmp)) = none := rfl

/-- ⚠ …and a POSITIVE control that would fail if `rfl` were proving anything:
    the mirror question at `invariant`, where the same pair is NOT claimed. -/
theorem neg_control_inv :
    (GenChain.asMutLoan? (GenChain.cons
      (Gen.base (D := D) (Δ := Δ) (Γ := Γ) (.invariant dCmp dCmp))
      (.single (Gen.base (.invariant dCmp dSame))))) = none := rfl


/-! ## The CONTRAVARIANT claim: does `reverse` really reduce it to covariant?

My problem-1 residue, closed: `[mutLoan comparison, mutLoanRight gate]` at
`contravariant`. -/

def cM : GenChain D Δ Γ .contravariant uL uL :=
  .cons (.base (.contravariant dCmp)) (.single (.base (.contravariant dRight)))

/-- ✅ It is the residue: the contravariant gate view declines it. -/
theorem cM_uncovered : (GenChain.asMutLoanRightFirst? cM) = none := rfl

/-- ✅ `Variance.reverse .contravariant` **is** `.covariant`, definitionally. -/
theorem reverse_contra : Variance.reverse .contravariant = .covariant := rfl

/-- ⚠⚠ **BUT the reversed chain is STILL declined** — `GenChain.reverse` builds
    `Gen.flip` elements, and `Gen.asMutLoanRightLast?` answers `none` on a
    `flip` by construction (`MutLoanRight.lean`, `| flip _ => exact none`). -/
theorem cM_reverse_still_uncovered :
    (GenChain.asMutLoanRight? cM.reverse) = none := rfl

/-- …and the *flip-free* chain with the same two rules in the same order IS
    claimed — this is `p_Right_Cmp`, the covariant row-3 shape.  So the gap
    between them is exactly the `flip`. -/
theorem cM_reverse_target_claimed :
    (GenChain.asMutLoanRight? (cc dRight dCmp)).isSome = true := rfl


/-- ✅ **Normalisation closes the gap.**  `Gen.pushFlip?` rewrites
    `.flip (.base h) ↦ .base h.reverseVariance` (`PushFlip.lean:107`), and at
    `contravariant` that base is the covariant one.  `composeFuel` runs
    `normaliseFullFlip`, whose `Normalised` payload carries `FlipFree`, **before**
    dispatching — so in situ the reversed chain arrives flip-free. -/
theorem flip_base_pushes :
    (Gen.flip (Gen.base (D := D) (Δ := Δ) (Γ := Γ) (p := .contravariant)
      (.contravariant dCmp))).pushFlip?.map (·.1)
      = some (Gen.base (SubtypeVT.covariant dCmp)) := rfl

#print axioms cM_reverse_still_uncovered
#print axioms flip_base_pushes

#print axioms p_Cmp_Dead
#print axioms p_Dead_Dead
#print axioms neg_control

end SplitCheck
end BorrowCheck.BC
