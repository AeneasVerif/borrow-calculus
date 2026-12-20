module

public import BorrowCheck.LLBCA.Proofs.Path

@[expose] public section

namespace BorrowCheck.LLBCA

theorem Read.write_self {v old : Value} {P : PathElems} (h : Read v P old) :
    Write v P old v := by
  induction h with
  | ifThenElse hv hP hr ih => exact .ifThenElse hv hP hv ih
  | base hP hv => exact .base hP hv.symm
  | var hv hP hr ih => exact .var hv hP hv ih
  | derefBox hv hP hr ih => exact .derefBox hv hP hv ih
  | derefMutBorrow hv hP hr ih => exact .derefMutBorrow hv hP hv ih
  | pinnedMutBorrow hv hP hr ih => exact .pinnedMutBorrow hv hP hv ih
  | cyclicMutBorrow hv hP hr ih => exact .cyclicMutBorrow hv hP hv ih
  | virtualMutLoan hv hP hr ih => exact .virtualMutLoan hv hP hv ih
  | fakeMutLoan hv hP hr ih => exact .fakeMutLoan hv hP hv ih
  | resLoan hv hP hr ih => exact .resLoan hv hP hv ih
  | activatedResLoan hv hP hr ih => exact .activatedResLoan hv hP hv ih
  | activatedResBorrow hv hP hr ih => exact .activatedResBorrow hv hP hv ih
  | cyclicResLoan hv hP hr ih => exact .cyclicResLoan hv hP hv ih
  | shrLoan hv hP hr ih => exact .shrLoan hv hP hv ih
  | bot hv hP hr ih => exact .bot hv hP hv ih
  | deadMutBorrow hv hP hr ih => exact .deadMutBorrow hv hP hv ih
  | deadShrBorrow hv hP hr ih => exact .deadShrBorrow hv hP hv ih
  | @fieldTuple v old vi vs i P Q hv hg hP hr ih =>
      have hset : vs.set i vi = vs := by
        obtain ⟨hi, he⟩ := List.getElem?_eq_some_iff.mp hg
        rw [← he, List.set_getElem_self]
      exact .fieldTuple hv hg hP (by rw [hset]; exact hv) ih
  | @fieldAdt v old vi T n cons αs ts vs _ _ _ i P Q hv hg hP hr ih =>
      have hset : vs.set i vi = vs := by
        obtain ⟨hi, he⟩ := List.getElem?_eq_some_iff.mp hg
        rw [← he, List.set_getElem_self]
      exact .fieldAdt hv hg hP (by rw [hset]; exact hv) ih
  | @fieldVariants v old vi T n ts vs V i P Q hv hg hP hr ih =>
      have hset : vs.set i vi = vs := by
        obtain ⟨hi, he⟩ := List.getElem?_eq_some_iff.mp hg
        rw [← he, List.set_getElem_self]
      exact .fieldVariants hv hg hP (by rw [hset]; exact hv) ih

theorem Write.replace {w out₁ out₂ n₁ n₂ : Value}
    {P : PathElems}
    (h₁ : Write w P n₁ out₁)
    (h₂ : Write w P n₂ out₂) :
    Write out₁ P n₂ out₂ := by
  induction h₁ generalizing out₂ n₂ with
  | ifThenElse he hP hout hi ih =>
      subst he
      subst hout
      cases h₂ with
      | ifThenElse he₂ hP₂ hout₂ hw₂ =>
          cases he₂
          injection hP₂.symm.trans hP with hhead htail
          subst htail
          exact .ifThenElse rfl hP hout₂ (ih hw₂)
      | base hp => simp_all
      | var hv | derefBox hv | derefMutBorrow hv
      | cyclicMutBorrow hv | pinnedMutBorrow hv | virtualMutLoan hv
      | fakeMutLoan hv | bot hv | deadMutBorrow hv | deadShrBorrow hv | shrLoan hv
      | fieldTuple hv | fieldAdt hv | fieldVariants hv
      | resLoan hv | cyclicResLoan hv | activatedResLoan hv | activatedResBorrow hv =>
          cases hv
  | resLoan he hP hout hi ih =>
      subst he
      subst hout
      cases h₂ with
      | resLoan he₂ hP₂ hout₂ hw₂ =>
          cases he₂
          injection hP₂.symm.trans hP with hhead htail
          subst htail
          exact .resLoan rfl hP hout₂ (ih hw₂)
      | _ => simp_all
  | cyclicResLoan he hP hout hi ih =>
      subst he
      subst hout
      cases h₂ with
      | cyclicResLoan he₂ hP₂ hout₂ hw₂ =>
          cases he₂
          injection hP₂.symm.trans hP with hhead htail
          subst htail
          exact .cyclicResLoan rfl hP hout₂ (ih hw₂)
      | _ => simp_all
  | activatedResLoan he hP hout hi ih =>
      subst he
      subst hout
      cases h₂ with
      | activatedResLoan he₂ hP₂ hout₂ hw₂ =>
          cases he₂
          injection hP₂.symm.trans hP with hhead htail
          subst htail
          exact .activatedResLoan rfl hP hout₂ (ih hw₂)
      | _ => simp_all
  | activatedResBorrow he hP hout hi ih =>
      subst he
      subst hout
      cases h₂ with
      | activatedResBorrow he₂ hP₂ hout₂ hw₂ =>
          cases he₂
          injection hP₂.symm.trans hP with hhead htail
          subst htail
          exact .activatedResBorrow rfl hP hout₂ (ih hw₂)
      | _ => simp_all
  | base hP hout =>
      subst hP
      subst hout
      cases h₂ with
      | base hP hout =>
          exact Write.base hP hout
      | _ => simp only [reduceCtorEq] at *
  | var he hP hout _ ih =>
      subst he
      subst hout
      cases h₂ with
      | var he₂ hP₂ hout₂ hw₂ =>
          cases he₂
          injection hP₂.symm.trans hP with _ eP
          subst eP
          subst out₂
          exact .var rfl hP rfl (ih hw₂)
      | _ => simp_all
  | derefBox he hP hout _ ih =>
      subst he
      subst hout
      cases h₂ with
      | derefBox he₂ hP₂ hout₂ hw₂ =>
          cases he₂
          injection hP₂.symm.trans hP with _ eP
          subst eP
          exact Write.derefBox rfl hP hout₂ (ih hw₂)
      | _ => simp_all
  | derefMutBorrow he hP hout _ ih =>
      subst he
      subst hout
      cases h₂ with
      | derefMutBorrow he₂ hP₂ hout₂ hw₂ =>
          cases he₂
          injection hP₂.symm.trans hP with _ eP
          subst eP
          exact Write.derefMutBorrow rfl hP hout₂ (ih hw₂)
      | _ => simp_all
  | cyclicMutBorrow he hP hout _ ih =>
      subst he
      subst hout
      cases h₂ with
      | cyclicMutBorrow he₂ hP₂ hout₂ hw₂ =>
          cases he₂
          injection hP₂.symm.trans hP with _ eP
          subst eP
          exact Write.cyclicMutBorrow rfl hP hout₂ (ih hw₂)
      | _ => simp_all
  | pinnedMutBorrow he hP hout _ ih =>
      subst he
      subst hout
      cases h₂ with
      | pinnedMutBorrow he₂ hP₂ hout₂ hw₂ =>
          cases he₂
          injection hP₂.symm.trans hP with _ eP
          subst eP
          exact Write.pinnedMutBorrow rfl hP hout₂ (ih hw₂)
      | _ => simp_all
  | virtualMutLoan he hP hout _ ih =>
      subst he
      subst hout
      cases h₂ with
      | virtualMutLoan he₂ hP₂ hout₂ hw₂ =>
          cases he₂
          injection hP₂.symm.trans hP with _ eP
          subst eP
          exact Write.virtualMutLoan rfl hP hout₂ (ih hw₂)
      | _ => simp_all
  | fakeMutLoan he hP hout _ ih =>
      subst he
      subst hout
      cases h₂ with
      | fakeMutLoan he₂ hP₂ hout₂ hw₂ =>
          cases he₂
          injection hP₂.symm.trans hP with _ eP
          subst eP
          exact Write.fakeMutLoan rfl hP hout₂ (ih hw₂)
      | _ => simp_all
  | bot he hP hout _ ih =>
      subst he
      subst hout
      cases h₂ with
      | bot he₂ hP₂ hout₂ hw₂ =>
          cases he₂
          injection hP₂.symm.trans hP with _ eP
          subst eP
          exact Write.bot rfl hP hout₂ (ih hw₂)
      | _ => simp_all
  | deadMutBorrow he hP hout _ ih =>
      subst he
      subst hout
      cases h₂ with
      | deadMutBorrow he₂ hP₂ hout₂ hw₂ =>
          cases he₂
          injection hP₂.symm.trans hP with _ eP
          subst eP
          exact Write.deadMutBorrow rfl hP hout₂ (ih hw₂)
      | _ => simp_all
  | deadShrBorrow he hP hout _ ih =>
      subst he
      subst hout
      cases h₂ with
      | deadShrBorrow he₂ hP₂ hout₂ hw₂ =>
          cases he₂
          injection hP₂.symm.trans hP with _ eP
          subst eP
          exact Write.deadShrBorrow rfl hP hout₂ (ih hw₂)
      | _ => simp_all
  | shrLoan he hP hout _ ih =>
      subst he
      subst hout
      cases h₂ with
      | shrLoan he₂ hP₂ hout₂ hw₂ =>
          cases he₂
          injection hP₂.symm.trans hP with _ eP
          subst eP
          exact Write.shrLoan rfl hP hout₂ (ih hw₂)
      | _ => simp_all
  | fieldTuple he hlookup hP hout _ ih =>
      subst he
      subst hout
      cases h₂ with
      | fieldTuple he₂ hlookup₂ hP₂ hout₂ hw₂ =>
          cases he₂
          injection hP₂.symm.trans hP with hiEq eP
          injection hiEq with hiEq'
          subst hiEq'
          subst eP
          have hcomponent :=
            Option.some.inj (hlookup.symm.trans hlookup₂)
          subst_vars
          obtain ⟨hi, hget⟩ :=
            List.getElem?_eq_some_iff.mp hlookup
          exact Write.fieldTuple rfl (by
            simp [hi]) hP (by simp) (ih hw₂)
      | _ => simp_all
  | fieldAdt he hlookup hP hout _ ih =>
      subst he
      subst hout
      cases h₂ with
      | fieldAdt he₂ hlookup₂ hP₂ hout₂ hw₂ =>
          cases he₂
          injection hP₂.symm.trans hP with hiEq eP
          injection hiEq with hiEq'
          subst hiEq'
          subst eP
          have hcomponent :=
            Option.some.inj (hlookup.symm.trans hlookup₂)
          subst_vars
          obtain ⟨hi, hget⟩ :=
            List.getElem?_eq_some_iff.mp hlookup
          exact Write.fieldAdt rfl (by
            simp [hi]) hP (by simp) (ih hw₂)
      | _ => simp_all
  | fieldVariants he hlookup hP hout _ ih =>
      subst he
      subst hout
      cases h₂ with
      | fieldVariants he₂ hlookup₂ hP₂ hout₂ hw₂ =>
          cases he₂
          injection hP₂.symm.trans hP with hiEq eP
          injection hiEq with hiEq'
          subst hiEq'
          subst eP
          have hcomponent :=
            Option.some.inj (hlookup.symm.trans hlookup₂)
          subst_vars
          obtain ⟨hi, hget⟩ :=
            List.getElem?_eq_some_iff.mp hlookup
          exact Write.fieldVariants rfl (by
            simp [hi]) hP (by simp) (ih hw₂)
      | _ => simp_all

end BorrowCheck.LLBCA

end
