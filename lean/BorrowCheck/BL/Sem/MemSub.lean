module

public import BorrowCheck.BL.Sem.Mem

@[expose] public section

namespace BorrowCheck.BL

/-- Values are finite trees: the fields of a tuple or of a constructor are smaller. -/
class MemSub (GF : Iris.BundledGFunctors) (Loc Val B : outParam Type) [LocGeom Loc] [Mem GF Loc Val B] where
  vsize : Val → Nat
  vsize_tup : ∀ {vs : List Val} {v : Val}, v ∈ vs → vsize v < vsize (Mem.tup (GF := GF) vs)
  vsize_con : ∀ {v : Val} {b : B} {n : Nat} {vs : List Val} {v' : Val},
    Mem.IsCon (GF := GF) (Loc := Loc) v b n vs → v' ∈ vs → vsize v' < vsize v

end BorrowCheck.BL
