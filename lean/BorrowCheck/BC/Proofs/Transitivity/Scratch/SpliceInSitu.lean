/-
  Scratch.SpliceInSitu — ⚠ a CORRECTION to `Scratch/SpliceGuard.lean`'s
  operational reading.

  `SpliceGuard.closed_guard_fails` is true as stated: with `gc.X` set to the
  crossed chain's OWN triple, `MLt` fails.  ⚠ But that instantiation does not
  arise.  `GenChain.forgetGateBack?` crosses **one element at a time**
  (`ForgetBack.lean:1615`), while `gc.X` is frozen at the **whole dispatch
  chain's** triple (`composeForgetGate`, `SubtypeTCompose.lean:1668`).  The rest
  of the chain is slack.

  This module measures that slack.
-/
import BorrowCheck.BC.Proofs.Transitivity.SubtypeTCompose

namespace BorrowCheck.BC
namespace SpliceInSitu

variable {D : DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx} {α : Option Lifetime}
  {τp τc τp' τc' τb : Value}

/-- The element `forgetBack` must cross: a structural mutable borrow. -/
def g₁ (hlc : LftGe Γ α α) (hp : SubtypeT D Δ Γ τp' τp)
    (hc : SubtypeT D Δ Γ τc τc') :
    Gen D Δ Γ .covariant (.mutBorrow α τp τc) (.mutBorrow α τp' τc') :=
  .base (.covariant (.mutBorrow rfl rfl hlc hp hc))

/-- The forgettability premise the gate carries, `-Endable` branch. -/
def hfE (hend : SubtypeT D Δ Γ τc' τp') :
    ForgettableT D Δ Γ false (.mutBorrow α τp' τc') :=
  .mutBorrowEndable rfl hend

/-- The gate element: `Subtype-Bot`, whose own premise is that forgettability. -/
def g₂ (hend : SubtypeT D Δ Γ τc' τp')
    (hcp : Compat D τb (.mutBorrow α τp' τc')) :
    Gen D Δ Γ .covariant (.mutBorrow α τp' τc') (.bot τb) :=
  .base (.covariant (.bot rfl rfl (hfE hend) hcp))

/-- **The dispatch chain**: two `base` elements, no block anywhere.  This is the
    shape `composeForgetGate` runs on. -/
def c2 (hlc : LftGe Γ α α) (hp : SubtypeT D Δ Γ τp' τp)
    (hc : SubtypeT D Δ Γ τc τc') (hend : SubtypeT D Δ Γ τc' τp')
    (hcp : Compat D τb (.mutBorrow α τp' τc')) :
    GenChain D Δ Γ .covariant (.mutBorrow α τp τc) (.bot τb) :=
  .cons (g₁ hlc hp hc) (.single (g₂ hend hcp))

/-- The chain the splice builds when crossing `g₁` (endable branch). -/
def kSpl (hp : SubtypeT D Δ Γ τp' τp) (hc : SubtypeT D Δ Γ τc τc')
    (hend : SubtypeT D Δ Γ τc' τp') : GenChain D Δ Γ .covariant τc τp :=
  (GenChain.single (Gen.base (SubtypeVT.covariant hc))).append
    (.cons (Gen.base (SubtypeVT.covariant hend))
      (GenChain.single (Gen.base (SubtypeVT.contravariant hp))).reverse)

/-! ## The slack -/

/-- ⚠⚠ **THE CORRECTION.**  In situ the spliced chain is **lighter** than the
    frozen entry triple, by **exactly 2** — and the `2` is independent of every
    premise size.  So `MLt`'s `mass` component goes the RIGHT way and the splice
    **fires**. -/
theorem inSitu_margin (hlc : LftGe Γ α α) (hp : SubtypeT D Δ Γ τp' τp)
    (hc : SubtypeT D Δ Γ τc τc') (hend : SubtypeT D Δ Γ τc' τp')
    (hcp : Compat D τb (.mutBorrow α τp' τc')) :
    (kSpl hp hc hend).mass + 2 = (c2 hlc hp hc hend hcp).mass := by
  simp only [kSpl, c2, g₁, g₂, hfE, GenChain.append, GenChain.reverse,
    GenChain.reverseAux, GenChain.mass, Gen.mass, Gen.flip, SubtypeVT.size,
    SubtypeT.size, ForgettableT.size]
  omega

/-- `decl` ties at `0` — every element is a `base`. -/
theorem inSitu_decl (hlc : LftGe Γ α α) (hp : SubtypeT D Δ Γ τp' τp)
    (hc : SubtypeT D Δ Γ τc τc') (hend : SubtypeT D Δ Γ τc' τp')
    (hcp : Compat D τb (.mutBorrow α τp' τc')) :
    (kSpl hp hc hend).decl = (c2 hlc hp hc hend hcp).decl := rfl

/-- ✅✅ **So the guard HOLDS in situ**, given the `comp₁` tie. -/
theorem inSitu_guard_holds (hlc : LftGe Γ α α) (hp : SubtypeT D Δ Γ τp' τp)
    (hc : SubtypeT D Δ Γ τc τc') (hend : SubtypeT D Δ Γ τc' τp')
    (hcp : Compat D τb (.mutBorrow α τp' τc'))
    (hcomp : (kSpl hp hc hend).comp₁ = (c2 hlc hp hc hend hcp).comp₁) :
    MLt ((kSpl hp hc hend).comp₁, (kSpl hp hc hend).decl,
         (kSpl hp hc hend).mass)
        ((c2 hlc hp hc hend hcp).comp₁, (c2 hlc hp hc hend hcp).decl,
         (c2 hlc hp hc hend hcp).mass) := by
  have hm := inSitu_margin hlc hp hc hend hcp
  have hd := inSitu_decl hlc hp hc hend hcp
  simp only [MLt]
  omega

/-! ## §2 — the other two gate rules.  `SubtypeT.size` is `1 + hf.size` for all
three bare-forgettability gates (`SubtypeTMeasure.lean:70-72`), so the margin is
the same **2**. -/

def g₂mbdr (hend : SubtypeT D Δ Γ τc' τp') (hdead : LftDead Γ α)
    (hpc : Compat D τp' τc')
    (hcp : Compat D (.mutBorrow α τp' τc') (.mutBorrow α τp' τc')) :
    Gen D Δ Γ .covariant (.mutBorrow α τp' τc') (.mutBorrow α τp' τc') :=
  .base (.covariant (.mutBorrowDeadRight rfl hdead (hfE hend) hpc hcp))

def c2mbdr (hlc : LftGe Γ α α) (hp : SubtypeT D Δ Γ τp' τp)
    (hc : SubtypeT D Δ Γ τc τc') (hend : SubtypeT D Δ Γ τc' τp')
    (hdead : LftDead Γ α) (hpc : Compat D τp' τc')
    (hcp : Compat D (.mutBorrow α τp' τc') (.mutBorrow α τp' τc')) :
    GenChain D Δ Γ .covariant (.mutBorrow α τp τc) (.mutBorrow α τp' τc') :=
  .cons (g₁ hlc hp hc) (.single (g₂mbdr hend hdead hpc hcp))

/-- ✅ **Same margin, 2** — the `-MutableBorrow-Dead-Right` gate. -/
theorem inSitu_margin_mbdr (hlc : LftGe Γ α α) (hp : SubtypeT D Δ Γ τp' τp)
    (hc : SubtypeT D Δ Γ τc τc') (hend : SubtypeT D Δ Γ τc' τp')
    (hdead : LftDead Γ α) (hpc : Compat D τp' τc')
    (hcp : Compat D (.mutBorrow α τp' τc') (.mutBorrow α τp' τc')) :
    (kSpl hp hc hend).mass + 2
      = (c2mbdr hlc hp hc hend hdead hpc hcp).mass := by
  simp only [kSpl, c2mbdr, g₁, g₂mbdr, hfE, GenChain.append, GenChain.reverse,
    GenChain.reverseAux, GenChain.mass, Gen.mass, Gen.flip, SubtypeVT.size,
    SubtypeT.size, ForgettableT.size]
  omega

/-! ## §3 — ⚠⚠ TWO borrows to cross: the margin STOPS being constant

`GenChain.forgetGateBack?` crosses one element at a time, and after crossing the
**inner** borrow the forgettability it carries forward is
`ForgettableT.mutBorrowEndable ha hsub` where `hsub` is the *splice's own output*
`gc.gcRec k …` (`ForgetBack.lean:1384`).

⚠ **Nothing in the measure bounds `hsub.size`.**  `MLt` orders the recursive
call, not the size of what it returns.  So on the **second** crossing the carried
premise is of unbounded size, and the constant margin of §1 is gone. -/

def gGate (hend₂ : SubtypeT D Δ Γ τc' τp')
    (hcp : Compat D τb (.mutBorrow α τp' τc')) :
    Gen D Δ Γ .covariant (.mutBorrow α τp' τc') (.bot τb) :=
  .base (.covariant (.bot rfl rfl (hfE hend₂) hcp))

/-- A chain with **two** structural mutable borrows before the gate. -/
def c3 (hlc : LftGe Γ α α) (hp₁ : SubtypeT D Δ Γ τp' τp)
    (hc₁ : SubtypeT D Δ Γ τc τc') (hp₂ : SubtypeT D Δ Γ τp' τp')
    (hc₂ : SubtypeT D Δ Γ τc' τc') (hend₂ : SubtypeT D Δ Γ τc' τp')
    (hcp : Compat D τb (.mutBorrow α τp' τc')) :
    GenChain D Δ Γ .covariant (.mutBorrow α τp τc) (.bot τb) :=
  .cons (g₁ hlc hp₁ hc₁)
    (.cons (g₁ hlc hp₂ hc₂) (.single (gGate hend₂ hcp)))

/-- ⚠⚠⚠ **The guard on the OUTER crossing fails once the transported premise is
    large enough** — and the threshold is explicit.  `hsub` is what the inner
    splice returned; the measure says nothing about its size. -/
theorem outer_guard_fails_when_transport_grows
    (hlc : LftGe Γ α α) (hp₁ : SubtypeT D Δ Γ τp' τp)
    (hc₁ : SubtypeT D Δ Γ τc τc') (hp₂ : SubtypeT D Δ Γ τp' τp')
    (hc₂ : SubtypeT D Δ Γ τc' τc') (hend₂ : SubtypeT D Δ Γ τc' τp')
    (hcp : Compat D τb (.mutBorrow α τp' τc'))
    (hsub : SubtypeT D Δ Γ τc' τp')
    (hbig : hsub.size ≥ 4 + hp₂.size + hc₂.size + hend₂.size)
    (hdecl : (kSpl hp₁ hc₁ hsub).decl
      = (c3 hlc hp₁ hc₁ hp₂ hc₂ hend₂ hcp).decl)
    (hcomp : (kSpl hp₁ hc₁ hsub).comp₁
      = (c3 hlc hp₁ hc₁ hp₂ hc₂ hend₂ hcp).comp₁) :
    ¬ MLt ((kSpl hp₁ hc₁ hsub).comp₁, (kSpl hp₁ hc₁ hsub).decl,
           (kSpl hp₁ hc₁ hsub).mass)
        ((c3 hlc hp₁ hc₁ hp₂ hc₂ hend₂ hcp).comp₁,
         (c3 hlc hp₁ hc₁ hp₂ hc₂ hend₂ hcp).decl,
         (c3 hlc hp₁ hc₁ hp₂ hc₂ hend₂ hcp).mass) := by
  have hm : (kSpl hp₁ hc₁ hsub).mass
      = 3 + hp₁.size + hc₁.size + hsub.size := by
    simp only [kSpl, GenChain.append, GenChain.reverse, GenChain.reverseAux,
      GenChain.mass, Gen.mass, Gen.flip, SubtypeVT.size]
    omega
  have hn : (c3 hlc hp₁ hc₁ hp₂ hc₂ hend₂ hcp).mass
      = 7 + hp₁.size + hc₁.size + hp₂.size + hc₂.size + hend₂.size := by
    simp only [c3, g₁, gGate, hfE, GenChain.mass, Gen.mass, SubtypeVT.size,
      SubtypeT.size, ForgettableT.size]
    omega
  simp only [MLt]
  omega

#print axioms inSitu_margin_mbdr
#print axioms outer_guard_fails_when_transport_grows
#print axioms inSitu_margin
#print axioms inSitu_guard_holds

end SpliceInSitu
end BorrowCheck.BC
