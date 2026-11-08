module

public import BorrowCheck.BC.Proofs.Symbols
public import BorrowCheck.BC.Proofs.Path

@[expose] public section

namespace BorrowCheck.BC

theorem Access.toRead {Γ : LftCtx} {τ τ' : Value}
    {P : List Proj} {k : Capa} {Pi : PathElems}
    (h : Access Γ τ P k τ' Pi) : Read τ Pi τ' := by
  induction h with
  | base hp he hPi => exact .baseOld hPi he
  | derefBox hv hp hPi hs ih => exact .derefBox hv hPi ih
  | derefMutBorrow hv hp hPi hk hs ih => exact .derefMutBorrow (α := some _) hv hPi ih
  | derefSharedBorrow hv hp hPi hk hs ih => exact .derefShrBorrow (α := some _) hv hPi ih
  | enterMutableLoan hv hd hp hPi hs ih => exact .mutLoan hv hPi ih
  | enterSharedLoan hv hk hp hPi hs ih => exact .shrLoan hv hPi ih
  | enterReservedLoan hv hl hk hp hPi hs ih => exact .resLoan hv hPi ih
  | fieldTuple hv hg hp hPi hs ih => exact .fieldTupleOld hv hg hPi ih
  | fieldCons hv hg hp hPi hs ih => exact .fieldConsOld hv hg hPi ih

theorem EnvAccess.toRead {Γ : LftCtx} {Ω : Env} {p : Place}
    {k : Capa} {τ : Value} {π : Path}
    (h : EnvAccess Γ Ω p k τ π) : EnvRead Ω π τ := by
  cases h with
  | base hf hl ha hπ =>
      subst π
      exact .baseOld hl ha.toRead

theorem EnvAccess.det {Γ : LftCtx} {Ω : Env} {p : Place}
    {k : Capa} {τ τ' : Value} {π : Path}
    (h : EnvAccess Γ Ω p k τ π) (h' : EnvAccess Γ Ω p k τ' π) :
    τ = τ' :=
  h.toRead.det h'.toRead

end BorrowCheck.BC
