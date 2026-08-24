/-
  BorrowCheck.BC.Proofs.Transitivity.Scratch.DecideScaling —
  **a scratch experiment, not part of the construction.**

  How big a closed finite check the Lean **kernel** (`decide`, not
  `native_decide`) will take, at the sizes the letter alphabet of `composeFuel`'s
  eighteen guards would need.  Pure timing harness: it mentions no `Gen`,
  `GenChain` or view.  No `sorry`, no `axiom`, no `native_decide`.

  ⛔ RETIRED — "eighteen guards".  `composeFuel` has **nineteen**
  (`composeMutLoanRightInv`, position 18).  ⚠ Load-bearing here, unlike in most files
  that carry this staleness: the whole point of the harness is a *size* estimate, and
  the alphabet the strategy needs grows with the guard count — so every figure below
  is a measurement of the eighteen-guard model and is an **under**-estimate of the
  nineteen-guard one.
-/
set_option maxRecDepth 100000

namespace DecideScaling

/-! ## The guard model — the three kinds the strategy claims -/

def inS (v x : Nat) : Bool := (x % (v + 2)) == 0
def firstSet (x : Nat) : Bool := x % 5 == 1
def lastSet (x : Nat) : Bool := x % 5 == 2
def pairR (x y : Nat) : Bool := (x + y) % 3 == 0

def anyS (x : Nat) : Bool :=
  inS 0 x || inS 1 x || inS 2 x || inS 3 x ||
  inS 4 x || inS 5 x || inS 6 x || inS 7 x

/-- Deliberately true everywhere, so the kernel evaluates the whole square
    instead of short-circuiting on a counterexample. -/
def firesPair (x y : Nat) : Bool :=
  pairR x y || firstSet x || lastSet y || anyS x || anyS y || true

def firesTriple (x y z : Nat) : Bool :=
  pairR x y || pairR y z || firstSet x || lastSet z || anyS y || true

end DecideScaling
