module

public import BorrowCheck.LLBCA.Proofs.Sim.Refinement.Current.CurrentViewsTyping
public import BorrowCheck.LLBCA.Proofs.Sim.BorrowGraph.BorrowDep

@[expose] public section

namespace BorrowCheck.LLBCA

def Env.CurrentViews (D : BC.DeclCtx) (Γ_s : BC.LftCtx) (Ω Ω' : Env) : Prop :=
  ∀ i : Nat, Option.Rel (fun x y : Binder × Value =>
    x.1 = y.1 ∧ LLBCA.CurrentViews D Γ_s x.2 y.2) Ω.bindings[i]? Ω'.bindings[i]?

theorem Env.CurrentViews.symm {D : BC.DeclCtx} {Γ_s : BC.LftCtx} {Ω Ω' : Env}
    (h : Env.CurrentViews D Γ_s Ω Ω') : Env.CurrentViews D Γ_s Ω' Ω := by
  intro i
  have hp := h i
  cases hv : Ω.bindings[i]? with
  | none =>
      rw [hv] at hp
      cases hw : Ω'.bindings[i]? with
      | none => exact .none
      | some p =>
          rw [hw] at hp
          cases hp
  | some p =>
      rw [hv] at hp
      cases hw : Ω'.bindings[i]? with
      | none =>
          rw [hw] at hp
          cases hp
      | some q =>
          rw [hw] at hp
          cases hp with
          | some hr => exact .some ⟨hr.1.symm, hr.2.symm⟩

theorem Env.CurrentViews.update {D : BC.DeclCtx} {Γ_s : BC.LftCtx}
    {Ω : Env} {i : Nat} {b : Binder} {v w : Value}
    (hget : Ω.bindings[i]? = some (b, v)) (h : LLBCA.CurrentViews D Γ_s v w) :
    Env.CurrentViews D Γ_s Ω (Ω.update i w) := by
  intro j
  rw [Env.bindings_update Ω i w hget]
  by_cases hij : i = j
  · subst j
    have hi := (List.getElem?_eq_some_iff.mp hget).1
    have hget' : (Ω.bindings.set i (b, w))[i]? = some (b, w) := by simp [hi]
    rw [hget, hget']
    exact .some ⟨rfl, h⟩
  · have heq : (Ω.bindings.set i (b, w))[j]? = Ω.bindings[j]? := by simp [hij]
    rw [heq]
    cases Ω.bindings[j]? with
    | none => exact .none
    | some entry => exact .some ⟨rfl, LLBCA.CurrentViews.refl entry.2⟩

theorem Env.CurrentViews.lookup {D : BC.DeclCtx} {Γ_s : BC.LftCtx}
    {Ω Ω' : Env} {i : Nat} {v : Value}
    (h : Env.CurrentViews D Γ_s Ω Ω') (hv : Ω.lookup i = some v) :
    ∃ w, Ω'.lookup i = some w ∧ LLBCA.CurrentViews D Γ_s v w := by
  obtain ⟨⟨b, old⟩, hget, heq⟩ := Option.map_eq_some_iff.mp hv
  simp only at heq
  subst old
  have hp := h i
  rw [hget] at hp
  cases hget' : Ω'.bindings[i]? with
  | none =>
      rw [hget'] at hp
      cases hp
  | some entry =>
      obtain ⟨b', w⟩ := entry
      rw [hget'] at hp
      cases hp with
      | some hp => exact ⟨w, by simp only [Env.lookup, hget', Option.map_some], hp.2⟩

theorem Env.CurrentViews.read {D : BC.DeclCtx} {Γ_s : BC.LftCtx}
    {Ω Ω' : Env} {π : Path} {v : Value}
    (h : Env.CurrentViews D Γ_s Ω Ω') (hv : EnvRead Ω π v) :
    ∃ w, EnvRead Ω' π w ∧ LLBCA.CurrentViews D Γ_s v w := by
  cases hv with
  | base hlook hr =>
      obtain ⟨root, hlook', hroot⟩ := h.lookup hlook
      obtain ⟨w, hr', hrel⟩ := hroot.read hr
      exact ⟨w, .base hlook' hr', hrel⟩

theorem Env.CurrentViews.read_back {D : BC.DeclCtx} {Γ_s : BC.LftCtx}
    {Ω Ω' : Env} {π : Path} {w : Value}
    (h : Env.CurrentViews D Γ_s Ω Ω') (hw : EnvRead Ω' π w) :
    ∃ v, EnvRead Ω π v ∧ LLBCA.CurrentViews D Γ_s v w := by
  obtain ⟨v, hv, hrel⟩ := h.symm.read hw
  exact ⟨v, hv, hrel.symm⟩

theorem Env.CurrentViews.loanUnique
    {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ Γ_s : BC.LftCtx} {Ω Ω' : Env}
    {allowDead : Bool} (h : Env.CurrentViews D Γ_s Ω Ω')
    (hwf : Env.WellFormed D Δ Γ Ω allowDead)
    {π π' : Path} {ℓ : LoanId} {v w : Value}
    (hv : EnvRead Ω' π v) (hw : EnvRead Ω' π' w)
    (hid : v.loanId = some ℓ) (hid' : w.loanId = some ℓ) : π' = π := by
  obtain ⟨v₀, hv₀, hrel⟩ := h.read_back hv
  obtain ⟨w₀, hw₀, hrel'⟩ := h.read_back hw
  exact hwf.loanUnique hv₀ hw₀ ((congrArg Prod.fst hrel.ids).symm.trans hid)
    ((congrArg Prod.fst hrel'.ids).symm.trans hid')

theorem Env.CurrentViews.borrowUnique
    {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ Γ_s : BC.LftCtx} {Ω Ω' : Env}
    {allowDead : Bool} (h : Env.CurrentViews D Γ_s Ω Ω')
    (hwf : Env.WellFormed D Δ Γ Ω allowDead)
    {π π' : Path} {ℓ : LoanId} {v w : Value}
    (hv : EnvRead Ω' π v) (hw : EnvRead Ω' π' w)
    (hid : v.mutBorrowId = some ℓ) (hid' : w.mutBorrowId = some ℓ) : π' = π := by
  obtain ⟨v₀, hv₀, hrel⟩ := h.read_back hv
  obtain ⟨w₀, hw₀, hrel'⟩ := h.read_back hw
  exact hwf.borrowUnique hv₀ hw₀ ((congrArg Prod.snd hrel.ids).symm.trans hid)
    ((congrArg Prod.snd hrel'.ids).symm.trans hid')

theorem CurrentViews.borrowRecognizer {D : BC.DeclCtx} {Γ_s : BC.LftCtx}
    {v w : Value} (h : CurrentViews D Γ_s v w) :
    Option.Rel (fun x y : LoanId × Value =>
      x.1 = y.1 ∧ CurrentViews D Γ_s x.2 y.2)
      v.toBorrowCurrent w.toBorrowCurrent := by
  unfold CurrentViews at h
  split at h
  case h_3 =>
      have hid := congrArg Prod.fst h.1
      exact .some ⟨hid, h.2⟩
  case h_1 | h_2 | h_4 | h_5 | h_6 | h_7 => exact .none
  case h_8 =>
      cases h
      cases v.toBorrowCurrent with
      | none => exact .none
      | some p => exact .some ⟨rfl, CurrentViews.refl p.2⟩

theorem CurrentViews.borrow_back {D : BC.DeclCtx} {Γ_s : BC.LftCtx}
    {v w w_c : Value} {ℓ : LoanId} (h : CurrentViews D Γ_s v w)
    (hw : w.toBorrowCurrent = some (ℓ, w_c)) :
    ∃ v_c, v.toBorrowCurrent = some (ℓ, v_c) ∧ CurrentViews D Γ_s v_c w_c := by
  have hp := h.borrowRecognizer
  rw [hw] at hp
  cases hv : v.toBorrowCurrent with
  | none =>
      rw [hv] at hp
      cases hp
  | some p =>
      obtain ⟨k, v_c⟩ := p
      rw [hv] at hp
      cases hp with
      | some hp =>
          have hid : k = ℓ := hp.1
          subst k
          exact ⟨v_c, rfl, hp.2⟩

theorem CurrentViews.loanRecognizer {D : BC.DeclCtx} {Γ_s : BC.LftCtx}
    {v w : Value} (h : CurrentViews D Γ_s v w) :
    w.toMutOrCyclicLoan = v.toMutOrCyclicLoan := by
  unfold CurrentViews at h
  split at h
  case h_1 | h_2 | h_3 | h_4 | h_5 | h_6 | h_7 => rfl
  case h_8 =>
      cases h
      rfl

theorem Env.CurrentViews.directBorrowDep_back
    {D : BC.DeclCtx} {Γ_s : BC.LftCtx} {Ω Ω' : Env}
    {ℓ ℓ' : LoanId} {n : Nat}
    (h : Env.CurrentViews D Γ_s Ω Ω') (hd : DirectBorrowDep Ω' ℓ ℓ' n) :
    DirectBorrowDep Ω ℓ ℓ' n := by
  cases hd with
  | borrow hroot hborrow hread htarget hn =>
      obtain ⟨root, hroot₀, hrel⟩ := h.read_back hroot
      obtain ⟨v, hborrow₀, hv⟩ := hrel.borrow_back hborrow
      obtain ⟨target, hread₀, ht⟩ := hv.read_back hread
      exact .borrow hroot₀ hborrow₀ hread₀ ((congrArg Prod.snd ht.ids).symm.trans htarget) hn
  | loan hroot hborrow hread htarget hn =>
      obtain ⟨root, hroot₀, hrel⟩ := h.read_back hroot
      obtain ⟨v, hborrow₀, hv⟩ := hrel.borrow_back hborrow
      obtain ⟨target, hread₀, ht⟩ := hv.read_back hread
      exact .loan hroot₀ hborrow₀ hread₀ (ht.loanRecognizer.symm.trans htarget) hn

theorem Env.CurrentViews.borrowDep_back
    {D : BC.DeclCtx} {Γ_s : BC.LftCtx} {Ω Ω' : Env}
    {ℓ ℓ' : LoanId} {n : Nat}
    (h : Env.CurrentViews D Γ_s Ω Ω') (hd : BorrowDep Ω' ℓ ℓ' n) :
    BorrowDep Ω ℓ ℓ' n := by
  induction hd with
  | single hd => exact .single (h.directBorrowDep_back hd)
  | trans hn hd₀ hd₁ ih₀ ih₁ => exact .trans hn ih₀ ih₁

theorem Env.CurrentViews.borrowDepAcyclic
    {D : BC.DeclCtx} {Γ_s : BC.LftCtx} {Ω Ω' : Env}
    (h : Env.CurrentViews D Γ_s Ω Ω') (ha : Ω.BorrowDepAcyclic) :
    Ω'.BorrowDepAcyclic := by
  intro ℓ n hd
  exact ha (h.borrowDep_back hd)

theorem CurrentViewsList.lookup {D : BC.DeclCtx} {Γ_s : BC.LftCtx}
    {vs ws : List Value} {i : Nat} {v : Value}
    (h : CurrentViewsList D Γ_s vs ws) (hv : vs[i]? = some v) :
    ∃ w, ws[i]? = some w ∧ CurrentViews D Γ_s v w := by
  have hp := h.getElem? i
  rw [hv] at hp
  cases hw : ws[i]? with
  | none =>
      rw [hw] at hp
      cases hp
  | some w =>
      rw [hw] at hp
      cases hp with
      | some hr => exact ⟨w, rfl, hr⟩

theorem Env.CurrentViews.placeEval
    {D : BC.DeclCtx} {Γ Γ_s : BC.LftCtx} {Ω Ω' : Env}
    {π π' : Path} {v w out : Value} {P : Projs} {k : Capa}
    (hΩ : Env.CurrentViews D Γ_s Ω Ω') (hrel : LLBCA.CurrentViews D Γ_s v w)
    (h : PlaceEval Γ Ω π v P k out π') :
    ∃ out', PlaceEval Γ Ω' π w P k out' π' ∧ LLBCA.CurrentViews D Γ_s out out' := by
  induction h generalizing w with
  | ifThenElse hv hi ih =>
      subst_vars
      obtain ⟨out', he, ho⟩ := ih (LLBCA.CurrentViews.refl _)
      exact ⟨out', .ifThenElse rfl he, ho⟩
  | enterReservedLoan hv hk hi ih =>
      subst_vars
      obtain ⟨out', he, ho⟩ := ih (LLBCA.CurrentViews.refl _)
      exact ⟨out', .enterReservedLoan rfl hk he, ho⟩
  | enterActivatedResLoan hv hi ih =>
      subst_vars
      obtain ⟨out', he, ho⟩ := ih (LLBCA.CurrentViews.refl _)
      exact ⟨out', .enterActivatedResLoan rfl he, ho⟩
  | enterActivatedResBorrow hv hi ih =>
      subst_vars
      obtain ⟨out', he, ho⟩ := ih (LLBCA.CurrentViews.refl _)
      exact ⟨out', .enterActivatedResBorrow rfl he, ho⟩
  | cyclicResBorrow hv hp hk hl hi ih =>
      subst_vars
      obtain ⟨loan, hl', hloan⟩ := hΩ.read hl
      have heq := hloan.invert
      subst loan
      obtain ⟨out', he, ho⟩ := ih (LLBCA.CurrentViews.refl _)
      exact ⟨out', .cyclicResBorrow rfl rfl hk hl' he, ho⟩
  | base hp hv =>
      subst_vars
      exact ⟨w, .base rfl rfl, hrel⟩
  | derefBox hv hp hr ih =>
      subst_vars
      obtain ⟨c, rfl, hc⟩ := hrel.invert
      obtain ⟨out', he, ho⟩ := ih hc
      exact ⟨out', .derefBox rfl rfl he, ho⟩
  | derefMutBorrow hv hp hk hr ih =>
      subst_vars
      obtain ⟨c, rfl, hc⟩ := hrel.invert
      obtain ⟨out', he, ho⟩ := ih hc
      exact ⟨out', .derefMutBorrow rfl rfl hk he, ho⟩
  | derefPinnedMutBorrow hv hp hk hr ih =>
      subst_vars
      obtain ⟨out', he, ho⟩ := ih (LLBCA.CurrentViews.refl _)
      exact ⟨out', .derefPinnedMutBorrow rfl rfl hk he, ho⟩
  | derefMutBorrowDerefCapa hv hp hk hle hr ih =>
      subst_vars
      obtain ⟨c, rfl, hc⟩ := hrel.invert
      obtain ⟨out', he, ho⟩ := ih hc
      exact ⟨out', .derefMutBorrowDerefCapa rfl rfl rfl hle he, ho⟩
  | derefShrBorrow hv hl hk hr ih =>
      subst_vars
      obtain ⟨σ, rfl, hs⟩ := hrel.invert
      obtain ⟨loan, hl', hloan⟩ := hΩ.read hl
      obtain ⟨c, rfl, hc⟩ := hloan.invert
      obtain ⟨out', he, ho⟩ := ih hc
      exact ⟨out', .derefShrBorrow rfl hl' hk he, ho⟩
  | enterSharedLoan hv hk hr ih =>
      subst_vars
      obtain ⟨c, rfl, hc⟩ := hrel.invert
      obtain ⟨out', he, ho⟩ := ih hc
      exact ⟨out', .enterSharedLoan rfl hk he, ho⟩
  | enterVirtualMutLoan hv hk hr ih =>
      subst_vars
      obtain ⟨out', he, ho⟩ := ih (LLBCA.CurrentViews.refl _)
      exact ⟨out', .enterVirtualMutLoan rfl hk he, ho⟩
  | enterFakeMutLoan hv hr ih =>
      subst_vars
      obtain ⟨c, rfl, hc⟩ := hrel.invert
      obtain ⟨out', he, ho⟩ := ih hc
      exact ⟨out', .enterFakeMutLoan rfl he, ho⟩
  | cyclicMutLoan hv hb hr ih =>
      subst_vars
      obtain ⟨borrow, hb', hborrow⟩ := hΩ.read hb
      have heq := hborrow.invert
      subst borrow
      obtain ⟨out', he, ho⟩ := ih (LLBCA.CurrentViews.refl _)
      exact ⟨out', .cyclicMutLoan rfl hb' he, ho⟩
  | enterVirtualBottom hv hr ih =>
      subst_vars
      obtain ⟨out', he, ho⟩ := ih (LLBCA.CurrentViews.refl _)
      exact ⟨out', .enterVirtualBottom rfl he, ho⟩
  | enterDeadMutBorrow hv hr ih =>
      subst_vars
      obtain ⟨out', he, ho⟩ := ih (LLBCA.CurrentViews.refl _)
      exact ⟨out', .enterDeadMutBorrow rfl he, ho⟩
  | enterDeadShrBorrow hv hr ih =>
      subst_vars
      obtain ⟨out', he, ho⟩ := ih (LLBCA.CurrentViews.refl _)
      exact ⟨out', .enterDeadShrBorrow rfl he, ho⟩
  | fieldTuple hv hget hp hr ih =>
      subst_vars
      obtain ⟨cs, rfl, hcs⟩ := hrel.invert
      obtain ⟨c, hget', hc⟩ := hcs.lookup hget
      obtain ⟨out', he, ho⟩ := ih hc
      exact ⟨out', .fieldTuple rfl hget' rfl he, ho⟩
  | fieldAdt hv hget hp hr ih =>
      subst_vars
      obtain ⟨cs, _, _, _, rfl, hcs, -⟩ := hrel.adt
      obtain ⟨c, hget', hc⟩ := hcs.lookup hget
      obtain ⟨out', he, ho⟩ := ih hc
      exact ⟨out', .fieldAdt rfl hget' rfl he, ho⟩
  | fieldVariants hv hget hp hr ih =>
      subst_vars
      obtain ⟨out', he, ho⟩ := ih (LLBCA.CurrentViews.refl _)
      exact ⟨out', .fieldVariants rfl hget rfl he, ho⟩

end BorrowCheck.LLBCA

end
