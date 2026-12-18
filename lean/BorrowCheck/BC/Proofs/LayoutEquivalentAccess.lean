module

public import BorrowCheck.BC.Proofs.LayoutEquivalent

@[expose] public section

namespace BorrowCheck.BC

theorem Ty.LayoutEquivalent.access {D : DeclCtx} {v w : Ty}
    (h : LayoutEquivalent D v w) {Γ : LftCtx} {P : List Proj} {k : Capa}
    {τ : Ty} {Pi : PathElems} (ha : Ty.PlaceProj Γ w P k τ Pi) :
    ∃ υ, Ty.PlaceProj Γ v P k υ Pi ∧ LayoutEquivalent D υ τ := by
  induction h generalizing P k τ Pi with
  | refl he => subst he; exact ⟨_, ha, .refl rfl⟩
  | tuple hv hw hlen hs ih =>
      subst hv; subst hw
      cases ha with
      | base hp ht hpi =>
          subst ht
          exact ⟨_, .baseOld hp rfl hpi, .tuple rfl rfl hlen hs⟩
      | fieldTuple he hg hp hpi ha =>
          cases he
          obtain ⟨hi, hget⟩ := List.getElem?_eq_some_iff.mp hg
          obtain ⟨υ, hυ, hr⟩ := ih _ (by omega) (hget ▸ ha)
          exact ⟨υ, .fieldTupleOld rfl (List.getElem?_eq_getElem (by omega)) hp hpi hυ, hr⟩
      | derefBox he | derefMutBorrow he | derefShrBorrow he | enterMutLoan he
      | enterShrLoan he | enterResLoan he | fieldCons he => cases he
  | mutBorrow hv hw hp hc ihp ihc =>
      subst hv; subst hw
      cases ha with
      | base hP ht hPi =>
          subst ht
          exact ⟨_, .baseOld hP rfl hPi, .mutBorrow rfl rfl hp hc⟩
      | derefMutBorrow he hP hPi hk ha =>
          cases he
          obtain ⟨υ, hυ, hr⟩ := ihc ha
          exact ⟨υ, .derefMutBorrowOld rfl hP hPi hk hυ, hr⟩
      | derefBox he | derefShrBorrow he | enterMutLoan he
      | enterShrLoan he | enterResLoan he | fieldTuple he | fieldCons he => cases he
  | shrBorrow hv hw h ih =>
      subst hv; subst hw
      cases ha with
      | base hP ht hPi =>
          subst ht
          exact ⟨_, .baseOld hP rfl hPi, .shrBorrow rfl rfl h⟩
      | derefShrBorrow he hP hPi hk ha =>
          cases he
          obtain ⟨υ, hυ, hr⟩ := ih ha
          exact ⟨υ, .derefShrBorrowOld rfl hP hPi hk hυ, hr⟩
      | derefBox he | derefMutBorrow he | enterMutLoan he
      | enterShrLoan he | enterResLoan he | fieldTuple he | fieldCons he => cases he
  | mutLoan hv hw h ih =>
      subst hv; subst hw
      cases ha with
      | base hP ht hPi =>
          subst ht
          exact ⟨_, .baseOld hP rfl hPi, .mutLoan rfl rfl h⟩
      | enterMutLoan he hd hP hPi ha =>
          cases he
          obtain ⟨υ, hυ, hr⟩ := ih ha
          exact ⟨υ, .enterMutLoanOld rfl hd hP hPi hυ, hr⟩
      | derefBox he | derefMutBorrow he | derefShrBorrow he
      | enterShrLoan he | enterResLoan he | fieldTuple he | fieldCons he => cases he
  | shrLoan hv hw h ih =>
      subst hv; subst hw
      cases ha with
      | base hP ht hPi =>
          subst ht
          exact ⟨_, .baseOld hP rfl hPi, .shrLoan rfl rfl h⟩
      | enterShrLoan he hk hP hPi ha =>
          cases he
          obtain ⟨υ, hυ, hr⟩ := ih ha
          exact ⟨υ, .enterShrLoanOld rfl hk hP hPi hυ, hr⟩
      | derefBox he | derefMutBorrow he | derefShrBorrow he
      | enterMutLoan he | enterResLoan he | fieldTuple he | fieldCons he => cases he
  | resBorrow hv hw hp hf ihp ihf =>
      subst hv; subst hw
      cases ha with
      | base hP ht hPi =>
          subst ht
          exact ⟨_, .baseOld hP rfl hPi, .resBorrow rfl rfl hp hf⟩
      | derefBox he | derefMutBorrow he | derefShrBorrow he | enterMutLoan he
      | enterShrLoan he | enterResLoan he | fieldTuple he | fieldCons he => cases he
  | resLoan hv hw hp hc hf ihp ihc ihf =>
      subst hv; subst hw
      cases ha with
      | base hP ht hPi =>
          subst ht
          exact ⟨_, .baseOld hP rfl hPi, .resLoan rfl rfl hp hc hf⟩
      | enterResLoan he hl hk hP hPi ha =>
          cases he
          obtain ⟨υ, hυ, hr⟩ := ihc ha
          exact ⟨υ, .enterResLoanOld rfl hl hk hP hPi hυ, hr⟩
      | derefBox he | derefMutBorrow he | derefShrBorrow he
      | enterMutLoan he | enterShrLoan he | fieldTuple he | fieldCons he => cases he
  | box hv hw h ih =>
      subst hv; subst hw
      cases ha with
      | base hP ht hPi =>
          subst ht
          exact ⟨_, .baseOld hP rfl hPi, .box rfl rfl h⟩
      | derefBox he hP hPi ha =>
          cases he
          obtain ⟨υ, hυ, hr⟩ := ih ha
          exact ⟨υ, .derefBox rfl hP hPi hυ, hr⟩
      | derefMutBorrow he | derefShrBorrow he | enterMutLoan he
      | enterShrLoan he | enterResLoan he | fieldTuple he | fieldCons he => cases he
  | adt hv hw hd hlen hs ih =>
      subst hv; subst hw
      cases ha with
      | base hP ht hPi =>
          subst ht
          exact ⟨_, .baseOld hP rfl hPi, .adt rfl rfl hd hlen hs⟩
      | derefBox he | derefMutBorrow he | derefShrBorrow he | enterMutLoan he
      | enterShrLoan he | enterResLoan he | fieldTuple he | fieldCons he => cases he
  | cons hv hw hlent ht hlen hs ih =>
      subst hv; subst hw
      cases ha with
      | base hP hτ hPi =>
          subst hτ
          exact ⟨_, .baseOld hP rfl hPi, .cons rfl rfl hlent ht hlen hs⟩
      | fieldCons he hg hP hPi ha =>
          cases he
          obtain ⟨hi, hget⟩ := List.getElem?_eq_some_iff.mp hg
          obtain ⟨υ, hυ, hr⟩ := ih _ (by omega) (hget ▸ ha)
          exact ⟨υ, .fieldConsOld rfl (List.getElem?_eq_getElem (by omega)) hP hPi hυ, hr⟩
      | derefBox he | derefMutBorrow he | derefShrBorrow he | enterMutLoan he
      | enterShrLoan he | enterResLoan he | fieldTuple he => cases he
  | bot hv hw hc =>
      subst hv; subst hw
      cases ha with
      | base hP ht hPi =>
          subst ht
          exact ⟨_, .baseOld hP rfl hPi, .bot rfl rfl hc⟩
      | derefBox he | derefMutBorrow he | derefShrBorrow he | enterMutLoan he
      | enterShrLoan he | enterResLoan he | fieldTuple he | fieldCons he => cases he
  | fnPtr hv hw hlen hs h ihs ih =>
      subst hv; subst hw
      cases ha with
      | base hP ht hPi =>
          subst ht
          exact ⟨_, .baseOld hP rfl hPi, .fnPtr rfl rfl hlen hs h⟩
      | derefBox he | derefMutBorrow he | derefShrBorrow he | enterMutLoan he
      | enterShrLoan he | enterResLoan he | fieldTuple he | fieldCons he => cases he
  | ifThenElse hv hw ha hb iha ihb =>
      subst hv; subst hw
      cases ha with
      | base hP ht hPi =>
          subst ht
          exact ⟨_, .baseOld hP rfl hPi, .ifThenElse rfl rfl ha hb⟩
      | derefBox he | derefMutBorrow he | derefShrBorrow he | enterMutLoan he
      | enterShrLoan he | enterResLoan he | fieldTuple he | fieldCons he => cases he
  | variants hv hw hlenτ hτs hV hnone hlenυ hs ih =>
      subst hv; subst hw
      cases ha with
      | base hP ht hPi =>
          subst ht
          exact ⟨_, .baseOld hP rfl hPi, .variants rfl rfl hlenτ hτs hV hnone hlenυ hs⟩
      | derefBox he | derefMutBorrow he | derefShrBorrow he | enterMutLoan he
      | enterShrLoan he | enterResLoan he | fieldTuple he | fieldCons he => cases he

end BorrowCheck.BC
