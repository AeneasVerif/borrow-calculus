module

public import BorrowCheck.BC.Proofs.Symbols
public import BorrowCheck.BC.Proofs.Path

@[expose] public section

namespace BorrowCheck.BC

theorem Ty.PlaceProj.toRead {Γ : LftCtx} {τ τ' : Ty}
    {P : List Proj} {k : Capa} {Pi : PathElems}
    (h : Ty.PlaceProj Γ τ P k τ' Pi) : Ty.Read τ Pi τ' := by
  induction h with
  | base hp he hPi => exact .emptyOld hPi he
  | derefBox hv hp hPi hs ih => exact .derefBox hv hPi ih
  | derefMutBorrow hv hp hPi hk hs ih => exact .mutBorrow (α := some _) hv hPi ih
  | derefShrBorrow hv hp hPi hk hs ih => exact .shrBorrow (α := some _) hv hPi ih
  | enterMutLoan hv hd hp hPi hs ih => exact .mutLoan hv hPi ih
  | enterShrLoan hv hk hp hPi hs ih => exact .shrLoan hv hPi ih
  | enterResLoan hv hl hk hp hPi hs ih => exact .resLoan hv hPi ih
  | fieldTuple hv hg hp hPi hs ih => exact .fieldTupleOld hv hg hPi ih
  | fieldCons hv hg hp hPi hs ih => exact .fieldConsOld hv hg hPi ih

theorem Env.PlaceProj.toRead {Γ : LftCtx} {Ω : Env} {p : Place}
    {k : Capa} {τ : Ty} {π : Path}
    (h : Env.PlaceProj Γ Ω p k τ π) : Env.Read Ω π τ := by
  cases h with
  | base hf hl ha hπ =>
      subst π
      exact .baseOld hl ha.toRead

theorem Env.PlaceProj.det {Γ : LftCtx} {Ω : Env} {p : Place}
    {k : Capa} {τ τ' : Ty} {π : Path}
    (h : Env.PlaceProj Γ Ω p k τ π) (h' : Env.PlaceProj Γ Ω p k τ' π) :
    τ = τ' :=
  h.toRead.det h'.toRead

end BorrowCheck.BC
