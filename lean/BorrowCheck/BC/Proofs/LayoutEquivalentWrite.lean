module

public import BorrowCheck.BC.Proofs.LayoutEquivalentAccess

@[expose] public section

namespace BorrowCheck.BC

theorem Ty.Write.layoutEquivalent_new {D : DeclCtx} {v new out new' : Ty}
    {P : PathElems} (hw : Ty.Write v P new out)
    (hn : Ty.LayoutEquivalent D new' new) :
    ∃ out', Ty.Write v P new' out' ∧ Ty.LayoutEquivalent D out' out := by
  induction hw with
  | empty hp ho =>
      subst ho
      exact ⟨_, .emptyOld hp rfl, hn⟩
  | derefBox hv hp ho hw ih =>
      obtain ⟨out', hw', hr⟩ := ih hn
      exact ⟨_, .derefBox hv hp rfl hw', .box rfl ho hr⟩
  | mutBorrow hv hp ho hw ih =>
      obtain ⟨out', hw', hr⟩ := ih hn
      exact ⟨_, .mutBorrow hv hp rfl hw', .mutBorrow rfl ho (.refl rfl) hr⟩
  | shrBorrow hv hp ho hw ih =>
      obtain ⟨out', hw', hr⟩ := ih hn
      exact ⟨_, .shrBorrow hv hp rfl hw', .shrBorrow rfl ho hr⟩
  | mutLoan hv hp ho hw ih =>
      obtain ⟨out', hw', hr⟩ := ih hn
      exact ⟨_, .mutLoan hv hp rfl hw', .mutLoan rfl ho hr⟩
  | shrLoan hv hp ho hw ih =>
      obtain ⟨out', hw', hr⟩ := ih hn
      exact ⟨_, .shrLoan hv hp rfl hw', .shrLoan rfl ho hr⟩
  | resLoan hv hp ho hw ih =>
      obtain ⟨out', hw', hr⟩ := ih hn
      exact ⟨_, .resLoan hv hp rfl hw', .resLoan rfl ho (.refl rfl) hr (.refl rfl)⟩
  | fieldTuple hv hg hp ho hw ih =>
      obtain ⟨out', hw', hr⟩ := ih hn
      exact ⟨_, .fieldTupleOld hv hg hp rfl hw', .tuple rfl ho (by simp)
        (.set rfl (fun _ _ => .refl rfl) _ hr)⟩
  | fieldCons hv hg hp ho hw ih =>
      obtain ⟨out', hw', hr⟩ := ih hn
      exact ⟨_, .fieldConsOld hv hg hp rfl hw', .cons rfl ho rfl (fun _ _ => .refl)
        (by simp) (.set rfl (fun _ _ => .refl rfl) _ hr)⟩

theorem Ty.LayoutEquivalent.write {D : DeclCtx} {v w : Ty}
    (h : LayoutEquivalent D v w) {P : PathElems} {new new' out : Ty}
    (hn : LayoutEquivalent D new' new) (hwrite : Ty.Write w P new out) :
    ∃ out', Ty.Write v P new' out' ∧ LayoutEquivalent D out' out := by
  induction h generalizing P out with
  | refl he => subst he; exact hwrite.layoutEquivalent_new hn
  | tuple hv hw hlen hs ih =>
      subst hv; subst hw
      cases hwrite with
      | empty hp ho =>
          subst ho
          exact ⟨_, .emptyOld hp rfl, hn⟩
      | fieldTuple he hg hp ho hw =>
          cases he
          obtain ⟨hi, hget⟩ := List.getElem?_eq_some_iff.mp hg
          obtain ⟨out', hw', hr⟩ := ih _ (by omega) (hget ▸ hw)
          exact ⟨_, .fieldTupleOld rfl (List.getElem?_eq_getElem (by omega)) hp rfl hw',
            .tuple rfl ho (by simpa only [List.length_set] using hlen) (.set hlen hs _ hr)⟩
      | derefBox he | mutBorrow he | shrBorrow he | mutLoan he
      | shrLoan he | resLoan he | fieldCons he => cases he
  | mutBorrow hv hw hp hc ihp ihc =>
      subst hv; subst hw
      cases hwrite with
      | empty hP ho =>
          subst ho
          exact ⟨_, .emptyOld hP rfl, hn⟩
      | mutBorrow he hP ho hw =>
          cases he
          obtain ⟨out', hw', hr⟩ := ihc hw
          exact ⟨_, .mutBorrow rfl hP rfl hw', .mutBorrow rfl ho hp hr⟩
      | derefBox he | shrBorrow he | mutLoan he
      | shrLoan he | resLoan he | fieldTuple he | fieldCons he => cases he
  | shrBorrow hv hw h ih =>
      subst hv; subst hw
      cases hwrite with
      | empty hP ho =>
          subst ho
          exact ⟨_, .emptyOld hP rfl, hn⟩
      | shrBorrow he hP ho hw =>
          cases he
          obtain ⟨out', hw', hr⟩ := ih hw
          exact ⟨_, .shrBorrow rfl hP rfl hw', .shrBorrow rfl ho hr⟩
      | derefBox he | mutBorrow he | mutLoan he
      | shrLoan he | resLoan he | fieldTuple he | fieldCons he => cases he
  | mutLoan hv hw h ih =>
      subst hv; subst hw
      cases hwrite with
      | empty hP ho =>
          subst ho
          exact ⟨_, .emptyOld hP rfl, hn⟩
      | mutLoan he hP ho hw =>
          cases he
          obtain ⟨out', hw', hr⟩ := ih hw
          exact ⟨_, .mutLoan rfl hP rfl hw', .mutLoan rfl ho hr⟩
      | derefBox he | mutBorrow he | shrBorrow he
      | shrLoan he | resLoan he | fieldTuple he | fieldCons he => cases he
  | shrLoan hv hw h ih =>
      subst hv; subst hw
      cases hwrite with
      | empty hP ho =>
          subst ho
          exact ⟨_, .emptyOld hP rfl, hn⟩
      | shrLoan he hP ho hw =>
          cases he
          obtain ⟨out', hw', hr⟩ := ih hw
          exact ⟨_, .shrLoan rfl hP rfl hw', .shrLoan rfl ho hr⟩
      | derefBox he | mutBorrow he | shrBorrow he
      | mutLoan he | resLoan he | fieldTuple he | fieldCons he => cases he
  | resBorrow hv hw hp hf ihp ihf =>
      subst hv; subst hw
      cases hwrite with
      | empty hP ho =>
          subst ho
          exact ⟨_, .emptyOld hP rfl, hn⟩
      | derefBox he | mutBorrow he | shrBorrow he | mutLoan he
      | shrLoan he | resLoan he | fieldTuple he | fieldCons he => cases he
  | resLoan hv hw hp hc hf ihp ihc ihf =>
      subst hv; subst hw
      cases hwrite with
      | empty hP ho =>
          subst ho
          exact ⟨_, .emptyOld hP rfl, hn⟩
      | resLoan he hP ho hw =>
          cases he
          obtain ⟨out', hw', hr⟩ := ihc hw
          exact ⟨_, .resLoan rfl hP rfl hw', .resLoan rfl ho hp hr hf⟩
      | derefBox he | mutBorrow he | shrBorrow he
      | mutLoan he | shrLoan he | fieldTuple he | fieldCons he => cases he
  | box hv hw h ih =>
      subst hv; subst hw
      cases hwrite with
      | empty hP ho =>
          subst ho
          exact ⟨_, .emptyOld hP rfl, hn⟩
      | derefBox he hP ho hw =>
          cases he
          obtain ⟨out', hw', hr⟩ := ih hw
          exact ⟨_, .derefBox rfl hP rfl hw', .box rfl ho hr⟩
      | mutBorrow he | shrBorrow he | mutLoan he
      | shrLoan he | resLoan he | fieldTuple he | fieldCons he => cases he
  | adt hv hw hd hlen hs ih =>
      subst hv; subst hw
      cases hwrite with
      | empty hP ho =>
          subst ho
          exact ⟨_, .emptyOld hP rfl, hn⟩
      | derefBox he | mutBorrow he | shrBorrow he | mutLoan he
      | shrLoan he | resLoan he | fieldTuple he | fieldCons he => cases he
  | cons hv hw hlent ht hlen hs ih =>
      subst hv; subst hw
      cases hwrite with
      | empty hP ho =>
          subst ho
          exact ⟨_, .emptyOld hP rfl, hn⟩
      | fieldCons he hg hP ho hw =>
          cases he
          obtain ⟨hi, hget⟩ := List.getElem?_eq_some_iff.mp hg
          obtain ⟨out', hw', hr⟩ := ih _ (by omega) (hget ▸ hw)
          exact ⟨_, .fieldConsOld rfl (List.getElem?_eq_getElem (by omega)) hP rfl hw',
            .cons rfl ho hlent ht (by simpa only [List.length_set] using hlen)
              (.set hlen hs _ hr)⟩
      | derefBox he | mutBorrow he | shrBorrow he | mutLoan he
      | shrLoan he | resLoan he | fieldTuple he => cases he
  | bot hv hw hc =>
      subst hv; subst hw
      cases hwrite with
      | empty hP ho =>
          subst ho
          exact ⟨_, .emptyOld hP rfl, hn⟩
      | derefBox he | mutBorrow he | shrBorrow he | mutLoan he
      | shrLoan he | resLoan he | fieldTuple he | fieldCons he => cases he
  | fnPtr hv hw hlen hs h ihs ih =>
      subst hv; subst hw
      cases hwrite with
      | empty hP ho =>
          subst ho
          exact ⟨_, .emptyOld hP rfl, hn⟩
      | derefBox he | mutBorrow he | shrBorrow he | mutLoan he
      | shrLoan he | resLoan he | fieldTuple he | fieldCons he => cases he
  | ifThenElse hv hw ha hb iha ihb =>
      subst hv; subst hw
      cases hwrite with
      | empty hP ho =>
          subst ho
          exact ⟨_, .emptyOld hP rfl, hn⟩
      | derefBox he | mutBorrow he | shrBorrow he | mutLoan he
      | shrLoan he | resLoan he | fieldTuple he | fieldCons he => cases he
  | variants hv hw _ _ _ _ _ _ _ =>
      subst hv; subst hw
      cases hwrite with
      | empty hP ho =>
          subst ho
          exact ⟨_, .emptyOld hP rfl, hn⟩
      | derefBox he | mutBorrow he | shrBorrow he | mutLoan he
      | shrLoan he | resLoan he | fieldTuple he | fieldCons he => cases he

theorem Env.LayoutEquivalent.update {D : DeclCtx} {Ω Ω' : Env}
    (h : LayoutEquivalent D Ω Ω') (i : Nat) {v w : Ty}
    (hv : Ty.LayoutEquivalent D v w) :
    LayoutEquivalent D (Ω.update i v) (Ω'.update i w) := by
  have hlen := h.length_eq
  by_cases hi : i < Ω.bindings.length
  · have hi' : i < Ω'.bindings.length := by omega
    have hp := h.get hi hi'
    simp only [List.get_eq_getElem] at hp
    unfold LayoutEquivalent Env.update
    simp only [List.getElem?_eq_getElem hi, List.getElem?_eq_getElem hi']
    apply List.forall₂_of_length_eq_of_get
    · simpa only [List.length_set] using hlen
    · intro j hj hj'
      simp only [List.get_eq_getElem]
      by_cases he : i = j
      · subst j
        simp only [List.getElem_set_self]
        exact ⟨hp.1, hv⟩
      · have hj₀ : j < Ω.bindings.length := by simpa only [List.length_set] using hj
        have hj₁ : j < Ω'.bindings.length := by omega
        simpa only [List.getElem_set_ne he, List.get_eq_getElem] using h.get hj₀ hj₁
  · have hi' : ¬ i < Ω'.bindings.length := by omega
    simpa only [Env.update, List.getElem?_eq_none (Nat.le_of_not_gt hi),
      List.getElem?_eq_none (Nat.le_of_not_gt hi')] using h

theorem Env.LayoutEquivalent.access {D : DeclCtx} {Ω Ω' : Env}
    (h : LayoutEquivalent D Ω Ω') {Γ : LftCtx} {p : Place} {k : Capa}
    {τ : Ty} {π : Path} (ha : Env.PlaceProj Γ Ω' p k τ π) :
    ∃ υ, Env.PlaceProj Γ Ω p k υ π ∧ Ty.LayoutEquivalent D υ τ := by
  cases ha with
  | base hpos hl ha hπ =>
      obtain ⟨v, hv, hr⟩ := h.symm.lookup hl
      obtain ⟨υ, hυ, hτ⟩ := hr.symm.access ha
      exact ⟨υ, .baseOld ((h.findVarPos _).trans hpos) hv hυ hπ, hτ⟩

theorem Env.LayoutEquivalent.write {D : DeclCtx} {Ω Ω' : Env}
    (h : LayoutEquivalent D Ω Ω') {π : Path} {new new' : Ty} {out : Env}
    (hn : Ty.LayoutEquivalent D new' new) (hw : Env.Write Ω' π new out) :
    ∃ out', Env.Write Ω π new' out' ∧ LayoutEquivalent D out' out := by
  cases hw with
  | base hl hw ho =>
      obtain ⟨v, hv, hr⟩ := h.symm.lookup hl
      obtain ⟨out', hw', hr'⟩ := hr.symm.write hn hw
      exact ⟨_, .baseOld hv hw' rfl, ho ▸ h.update π.pos hr'⟩

end BorrowCheck.BC
