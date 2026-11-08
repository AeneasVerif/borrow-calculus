module

public import BorrowCheck.BC.Proofs.LayoutEquivalent

@[expose] public section

namespace BorrowCheck.BC

theorem Value.LayoutEquivalent.access {D : DeclCtx} {v w : Value}
    (h : LayoutEquivalent D v w) {Γ : LftCtx} {P : List Proj} {k : Capa}
    {τ : Value} {Pi : PathElems} (ha : Access Γ w P k τ Pi) :
    ∃ υ, Access Γ v P k υ Pi ∧ LayoutEquivalent D υ τ := by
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
      | derefBox he | derefMutBorrow he | derefSharedBorrow he | enterMutableLoan he
      | enterSharedLoan he | enterReservedLoan he | fieldCons he => cases he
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
      | derefBox he | derefSharedBorrow he | enterMutableLoan he
      | enterSharedLoan he | enterReservedLoan he | fieldTuple he | fieldCons he => cases he
  | shrBorrow hv hw h ih =>
      subst hv; subst hw
      cases ha with
      | base hP ht hPi =>
          subst ht
          exact ⟨_, .baseOld hP rfl hPi, .shrBorrow rfl rfl h⟩
      | derefSharedBorrow he hP hPi hk ha =>
          cases he
          obtain ⟨υ, hυ, hr⟩ := ih ha
          exact ⟨υ, .derefSharedBorrowOld rfl hP hPi hk hυ, hr⟩
      | derefBox he | derefMutBorrow he | enterMutableLoan he
      | enterSharedLoan he | enterReservedLoan he | fieldTuple he | fieldCons he => cases he
  | mutLoan hv hw h ih =>
      subst hv; subst hw
      cases ha with
      | base hP ht hPi =>
          subst ht
          exact ⟨_, .baseOld hP rfl hPi, .mutLoan rfl rfl h⟩
      | enterMutableLoan he hd hP hPi ha =>
          cases he
          obtain ⟨υ, hυ, hr⟩ := ih ha
          exact ⟨υ, .enterMutableLoanOld rfl hd hP hPi hυ, hr⟩
      | derefBox he | derefMutBorrow he | derefSharedBorrow he
      | enterSharedLoan he | enterReservedLoan he | fieldTuple he | fieldCons he => cases he
  | shrLoan hv hw h ih =>
      subst hv; subst hw
      cases ha with
      | base hP ht hPi =>
          subst ht
          exact ⟨_, .baseOld hP rfl hPi, .shrLoan rfl rfl h⟩
      | enterSharedLoan he hk hP hPi ha =>
          cases he
          obtain ⟨υ, hυ, hr⟩ := ih ha
          exact ⟨υ, .enterSharedLoanOld rfl hk hP hPi hυ, hr⟩
      | derefBox he | derefMutBorrow he | derefSharedBorrow he
      | enterMutableLoan he | enterReservedLoan he | fieldTuple he | fieldCons he => cases he
  | resBorrow hv hw hp hf ihp ihf =>
      subst hv; subst hw
      cases ha with
      | base hP ht hPi =>
          subst ht
          exact ⟨_, .baseOld hP rfl hPi, .resBorrow rfl rfl hp hf⟩
      | derefBox he | derefMutBorrow he | derefSharedBorrow he | enterMutableLoan he
      | enterSharedLoan he | enterReservedLoan he | fieldTuple he | fieldCons he => cases he
  | resLoan hv hw hp hc hf ihp ihc ihf =>
      subst hv; subst hw
      cases ha with
      | base hP ht hPi =>
          subst ht
          exact ⟨_, .baseOld hP rfl hPi, .resLoan rfl rfl hp hc hf⟩
      | enterReservedLoan he hl hk hP hPi ha =>
          cases he
          obtain ⟨υ, hυ, hr⟩ := ihc ha
          exact ⟨υ, .enterReservedLoanOld rfl hl hk hP hPi hυ, hr⟩
      | derefBox he | derefMutBorrow he | derefSharedBorrow he
      | enterMutableLoan he | enterSharedLoan he | fieldTuple he | fieldCons he => cases he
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
      | derefMutBorrow he | derefSharedBorrow he | enterMutableLoan he
      | enterSharedLoan he | enterReservedLoan he | fieldTuple he | fieldCons he => cases he
  | adt hv hw hd hlen hs ih =>
      subst hv; subst hw
      cases ha with
      | base hP ht hPi =>
          subst ht
          exact ⟨_, .baseOld hP rfl hPi, .adt rfl rfl hd hlen hs⟩
      | derefBox he | derefMutBorrow he | derefSharedBorrow he | enterMutableLoan he
      | enterSharedLoan he | enterReservedLoan he | fieldTuple he | fieldCons he => cases he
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
      | derefBox he | derefMutBorrow he | derefSharedBorrow he | enterMutableLoan he
      | enterSharedLoan he | enterReservedLoan he | fieldTuple he => cases he
  | bot hv hw hc =>
      subst hv; subst hw
      cases ha with
      | base hP ht hPi =>
          subst ht
          exact ⟨_, .baseOld hP rfl hPi, .bot rfl rfl hc⟩
      | derefBox he | derefMutBorrow he | derefSharedBorrow he | enterMutableLoan he
      | enterSharedLoan he | enterReservedLoan he | fieldTuple he | fieldCons he => cases he
  | fnPtr hv hw hlen hs h ihs ih =>
      subst hv; subst hw
      cases ha with
      | base hP ht hPi =>
          subst ht
          exact ⟨_, .baseOld hP rfl hPi, .fnPtr rfl rfl hlen hs h⟩
      | derefBox he | derefMutBorrow he | derefSharedBorrow he | enterMutableLoan he
      | enterSharedLoan he | enterReservedLoan he | fieldTuple he | fieldCons he => cases he
  | ifThenElse hv hw ha hb iha ihb =>
      subst hv; subst hw
      cases ha with
      | base hP ht hPi =>
          subst ht
          exact ⟨_, .baseOld hP rfl hPi, .ifThenElse rfl rfl ha hb⟩
      | derefBox he | derefMutBorrow he | derefSharedBorrow he | enterMutableLoan he
      | enterSharedLoan he | enterReservedLoan he | fieldTuple he | fieldCons he => cases he

end BorrowCheck.BC
