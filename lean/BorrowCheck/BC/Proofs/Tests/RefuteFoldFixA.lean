module

public import BorrowCheck.BC.Reorganization
public import BorrowCheck.BC.Proofs.Lifetime

@[expose] public section

/-! Scratch (never imported, never committed): `reports/refute-fold-fix.md` §3.
Closest candidate against formulation (i) of the fold fix, `endable(𝒟, Δ, Γ, Ω)` on the input
of Reorg-Subtype-Exists: a BC-dead borrow whose content holds a *live* loan (of the reborrow
`y`, lifetime `κ`), yet whose kill-step holds, because its promised type is `⊥(Box<u32>)` and
the loan sits under a `Box` (Forgettable-Box sets `inside`).

```text
c : Box<Box<u32>>;  x = &mut *c   (promised type chosen as ⊥(Box<u32>), Rv-MutableBorrow)
y = &mut **x;  weaken x to ∅;  s = S::C(move c)        S { ∃'a. C(Box<mut_loan 'a ⊥(Box<u32>)>) }
fold s hiding η                 ← (i) holds here (`fold_input_endable`)
```

So (i) does *not* give "no live loan in the content of a hidden lifetime's dependents".
It is benign: the callee sees that content at type `⊥(Box<u32>)` and can only overwrite or move
it (LLBC: `overwritable(box) = true`, `Moveable-Box`), i.e. leak the box that `y` points into. -/

namespace BorrowCheck.BC.Tests.RefuteFoldFix

def η : Lifetime := ⟨"h"⟩
def κ : Lifetime := ⟨"k"⟩

def u32 : Value := .lit (.int .u32)

/-- `main`'s context at the fold: `η` (to be hidden) and `κ` (the reborrow `y`) live,
    unconstrained. -/
def Γfold : LftCtx where
  live := {η, κ}
  frozen := ∅
  constraints := ∅
  frozenLive := by simp
  liveValid := by simp

/-- `x : &∅ mut (⊥(Box<u32>) | Box<mut_loan κ u32>)`. -/
def xPoison : Value := .mutBorrow none (.bot (.box u32)) (.box (.mutLoan (some κ) u32))

/-- `s : S.C{Box<mut_loan η ⊥(Box<u32>)>}`. -/
def sC : Value := .cons "S" 0 [] [.box (.mutLoan (some η) (.bot (.box u32)))]

/-- Input environment of the fold (`Α = {η}`). -/
def Ωfold : Env := ⟨[("s", sC), ("y", .mutBorrow (some κ) u32 u32), ("x", xPoison),
  ("c", .bot (.box (.box u32)))]⟩

/-- The kill-step `Box<mut_loan κ u32> ≤ ⊥(Box<u32>)` holds while `κ` is live
    (Subtype-Bot, Forgettable-Box, Forgettable-MutableLoan with `inside = true`). -/
theorem killstep_bot (D : DeclCtx) (Δ : TyVarCtx) :
    Subtype D Δ Γfold ∅ (.box (.mutLoan (some κ) u32)) (.bot (.box u32)) :=
  .bot rfl rfl
    (.box rfl (.mutLoan (β := some κ) rfl (.lit rfl) (.inl rfl)))
    (.box rfl rfl (.symm (.mutLoan (α := some κ) rfl (.refl rfl))))
    (fun h => nomatch h)

theorem κ_live : κ ∈ Γfold.live := by simp [Γfold]

/-- **(i) holds at the fold**, although `x`'s content holds the live loan of `y`. -/
theorem fold_input_endable (D : DeclCtx) (Δ : TyVarCtx) : Endable D Δ Γfold Ωfold := by
  intro p hp
  simp only [Ωfold, List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl
  · exact .cons rfl (fun k hk => by
      match k, hk with
      | 0, _ => exact .box rfl (.mutLoan (α := some η) rfl (.bot rfl)))
  · exact .mutBorrow (α := some κ) rfl (fun hd => absurd κ_live (LftDead.not_live hd))
      (.lit rfl)
  · exact .mutBorrow (α := none) rfl (fun _ => killstep_bot D Δ)
      (.box rfl (.mutLoan (α := some κ) rfl (.lit rfl)))
  · exact .bot rfl

#print axioms fold_input_endable

end BorrowCheck.BC.Tests.RefuteFoldFix
