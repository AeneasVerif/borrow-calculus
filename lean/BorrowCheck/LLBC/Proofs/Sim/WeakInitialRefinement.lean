module

public import BorrowCheck.LLBC.Proofs.Sim.WeakRefinement
public import BorrowCheck.LLBCA.Proofs.Sim.Refinement.RefinementViews

@[expose] public section

namespace BorrowCheck.LLBCA

theorem Read.write_self {v old : Value} {P : PathElems} (h : Read v P old) :
    Write v P old v := by
  induction h with
  | base hP hv => exact .base hP hv.symm
  | var hv hP hr ih => exact .var hv hP hv ih
  | derefBox hv hP hr ih => exact .derefBox hv hP hv ih
  | derefMutBorrow hv hP hr ih => exact .derefMutBorrow hv hP hv ih
  | deadMutBorrow hv hP hr ih => exact .deadMutBorrow hv hP hv ih
  | deadShrBorrow hv hP hr ih => exact .deadShrBorrow hv hP hv ih
  | cyclicMutBorrow hv hP hr ih => exact .cyclicMutBorrow hv hP hv ih
  | virtualMutLoan hv hP hr ih => exact .virtualMutLoan hv hP hv ih
  | fakeMutLoan hv hP hr ih => exact .fakeMutLoan hv hP hv ih
  | shrLoan hv hP hr ih => exact .shrLoan hv hP hv ih
  | bot hv hP hr ih => exact .bot hv hP hv ih
  | @fieldTuple v old vi vs i P Q hv hg hP hr ih =>
      have hset : vs.set i vi = vs := by
        obtain ⟨hi, he⟩ := List.getElem?_eq_some_iff.mp hg
        rw [← he, List.set_getElem_self]
      exact .fieldTuple hv hg hP (by rw [hset]; exact hv) ih
  | @fieldAdt v old vi T n cons αs ts vs i P Q hv hg hP hr ih =>
      have hset : vs.set i vi = vs := by
        obtain ⟨hi, he⟩ := List.getElem?_eq_some_iff.mp hg
        rw [← he, List.set_getElem_self]
      exact .fieldAdt hv hg hP (by rw [hset]; exact hv) ih

/- Bookkeeping for a read above, or disjoint from, an actual physical write.
   This is not a state invariant or an additional refinement judgement. -/
private abbrev LeafWriteChange (old new v w : Value) : Prop :=
  v = w ∨ ∃ P, Read v P old ∧ Write v P new w

private theorem LeafWriteChange.symm {old new v w : Value}
    (h : LeafWriteChange old new v w) : LeafWriteChange new old w v := by
  rcases h with he | ⟨P, hr, hw⟩
  · exact .inl he.symm
  · exact .inr ⟨P, hw.readback, hw.replace hr.write_self⟩

private theorem Write.read_change {source target old new : Value} {P Q : PathElems}
    (hw : Write source P new target) (hr : Read source P old)
    (hleaf : ∀ e, new.childAt e = none) {w : Value} (hq : Read target Q w) :
    ∃ v, Read source Q v ∧ LeafWriteChange old new v w := by
  by_cases hQP : Q <+: P
  · obtain ⟨R, hP⟩ := PathElems.isPrefix_exists_append hQP
    subst P
    obtain ⟨v, w', hread, hinner, houter⟩ := hw.split
    have he := hq.det houter.readback
    subst w'
    obtain ⟨u, hu, hu'⟩ := hr.split
    have he := hu.det hread
    subst u
    exact ⟨v, hread, .inr ⟨R, hu', hinner⟩⟩
  · by_cases hPQ : P <+: Q
    · obtain ⟨R, hQ⟩ := PathElems.isPrefix_exists_append hPQ
      subst Q
      obtain ⟨u, hu, hu'⟩ := hq.split
      have he := hu.det hw.readback
      subst u
      obtain ⟨rfl, he⟩ := OperandSafety.read_leaf_self hleaf hu'
      exact (hQP (by simp)).elim
    · exact ⟨w, (hw.read_disjoint_value ⟨hPQ, hQP⟩).mp hq, .inl rfl⟩

private theorem LeafWriteChange.read_back {old new v w u : Value} {P : PathElems}
    (h : LeafWriteChange old new v w) (hn : ∀ e, new.childAt e = none)
    (hr : Read w P u) : ∃ u₀, Read v P u₀ ∧ LeafWriteChange old new u₀ u := by
  rcases h with rfl | ⟨Q, hread, hwrite⟩
  · exact ⟨u, hr, .inl rfl⟩
  · exact hwrite.read_change hread hn hr

private theorem LeafWriteChange.read {old new v w u : Value} {P : PathElems}
    (h : LeafWriteChange old new v w) (ho : ∀ e, old.childAt e = none)
    (hr : Read v P u) : ∃ u', Read w P u' ∧ LeafWriteChange old new u u' := by
  obtain ⟨u', hr', hchange⟩ := LeafWriteChange.read_back (LeafWriteChange.symm h) ho hr
  exact ⟨u', hr', LeafWriteChange.symm hchange⟩

private theorem Write.root_ids {old new v w : Value} {P : PathElems}
    (hw : Write v P new w) (hr : Read v P old)
    (hl : old.loanId = new.loanId) (hb : old.mutBorrowId = new.mutBorrowId) :
    v.loanId = w.loanId ∧ v.mutBorrowId = w.mutBorrowId := by
  cases hw with
  | base hP hout =>
      subst P; subst w
      have he := hr.det (.base rfl rfl)
      subst old
      exact ⟨hl, hb⟩
  | var hv hP hout | derefBox hv hP hout | derefMutBorrow hv hP hout
  | deadMutBorrow hv hP hout | deadShrBorrow hv hP hout | cyclicMutBorrow hv hP hout
  | virtualMutLoan hv hP hout | fakeMutLoan hv hP hout | shrLoan hv hP hout | bot hv hP hout =>
      subst v; subst w
      exact ⟨rfl, rfl⟩
  | fieldTuple hv hg hP hout | fieldAdt hv hg hP hout =>
      subst v; subst w
      exact ⟨rfl, rfl⟩

private theorem LeafWriteChange.ids {old new v w : Value}
    (h : LeafWriteChange old new v w)
    (hl : old.loanId = new.loanId) (hb : old.mutBorrowId = new.mutBorrowId) :
    v.loanId = w.loanId ∧ v.mutBorrowId = w.mutBorrowId := by
  rcases h with rfl | ⟨P, hr, hw⟩
  · exact ⟨rfl, rfl⟩
  · exact hw.root_ids hr hl hb

private theorem LeafWriteChange.mutLoan_back {old : Value} {v : Value}
    {ℓ : LoanId} {P : Projs} {α₀ : Lifetime} {τ₀ τ : BC.Value} {α : Option Lifetime}
    {vis : Bool} {k : LoanId} {β₀ β : Lifetime} {tf : BC.Value} {ts : List BC.Value}
    (h : LeafWriteChange old (.shrBorrow ℓ P α₀ τ₀ α τ) v (.mutLoan vis k β₀ β tf ts)) :
    v = .mutLoan vis k β₀ β tf ts := by
  rcases h with he | ⟨Q, hr, hw⟩
  · exact he
  · have he := (OperandSafety.read_leaf_self (by simp [Value.childAt]) hw.readback).2
    cases he

private theorem LeafWriteChange.cyclicLoan_back {old : Value} {v : Value}
    {ℓ : LoanId} {P : Projs} {α₀ : Lifetime} {τ₀ τ : BC.Value} {α : Option Lifetime}
    {vis : Bool} {k : LoanId} {β : Option Lifetime} {tf : BC.Value} {ts : List BC.Value}
    (h : LeafWriteChange old (.shrBorrow ℓ P α₀ τ₀ α τ) v (.cyclicMutLoan vis k β tf ts)) :
    v = .cyclicMutLoan vis k β tf ts := by
  rcases h with he | ⟨Q, hr, hw⟩
  · exact he
  · have he := (OperandSafety.read_leaf_self (by simp [Value.childAt]) hw.readback).2
    cases he

private theorem LeafWriteChange.mutBorrow_back {v w : Value}
    {ℓ : LoanId} {P : Projs} {α₀ : Lifetime} {τ₀ τ'₀ τ : BC.Value} {α : Option Lifetime}
    {k : LoanId} {β₀ : Lifetime} {β : Option Lifetime} {tp : BC.Value}
    (h : LeafWriteChange (.shrBorrow ℓ P α₀ τ₀ α τ) (.shrBorrow ℓ P α₀ τ'₀ α τ)
      v (.mutBorrow k β₀ β tp w)) :
    ∃ u, v = .mutBorrow k β₀ β tp u ∧ u.toBC = w.toBC := by
  rcases h with rfl | ⟨Q, hr, hw⟩
  · exact ⟨w, rfl, rfl⟩
  · cases hw with
    | base hP hout => cases hout
    | derefMutBorrow hv hP hout hw =>
        simp only [Value.mutBorrow.injEq] at hout
        obtain ⟨rfl, rfl, rfl, rfl, rfl⟩ := hout
        subst v; subst Q
        exact ⟨_, rfl, (hw.toBC_congr (hr.after_child rfl)
          (by simp only [Value.toBC])).symm⟩
    | var hv hP hout | derefBox hv hP hout | deadMutBorrow hv hP hout
    | deadShrBorrow hv hP hout | cyclicMutBorrow hv hP hout | virtualMutLoan hv hP hout
    | fakeMutLoan hv hP hout | shrLoan hv hP hout | bot hv hP hout => cases hout
    | fieldTuple hv hg hP hout | fieldAdt hv hg hP hout => cases hout

private theorem LeafWriteChange.cyclicBorrow_back {v w : Value}
    {ℓ : LoanId} {P : Projs} {α₀ : Lifetime} {τ₀ τ'₀ τ : BC.Value} {α : Option Lifetime}
    {k : LoanId} {β : Option Lifetime} {tp tc : BC.Value}
    (h : LeafWriteChange (.shrBorrow ℓ P α₀ τ₀ α τ) (.shrBorrow ℓ P α₀ τ'₀ α τ)
      v (.cyclicMutBorrow k β tp tc w)) :
    ∃ u, v = .cyclicMutBorrow k β tp tc u ∧ u.toBC = w.toBC := by
  rcases h with rfl | ⟨Q, hr, hw⟩
  · exact ⟨w, rfl, rfl⟩
  · cases hw with
    | base hP hout => cases hout
    | cyclicMutBorrow hv hP hout hw =>
        simp only [Value.cyclicMutBorrow.injEq] at hout
        obtain ⟨rfl, rfl, rfl, rfl, rfl⟩ := hout
        subst v; subst Q
        exact ⟨_, rfl, (hw.toBC_congr (hr.after_child rfl)
          (by simp only [Value.toBC])).symm⟩
    | var hv hP hout | derefBox hv hP hout | derefMutBorrow hv hP hout
    | deadShrBorrow hv hP hout | deadMutBorrow hv hP hout | virtualMutLoan hv hP hout
    | fakeMutLoan hv hP hout | shrLoan hv hP hout | bot hv hP hout => cases hout
    | fieldTuple hv hg hP hout | fieldAdt hv hg hP hout => cases hout

private theorem EnvRead.leaf_change {Ω Ω' : Env} {old new : Value}
    (hR : ∀ i, Option.Rel (LeafWriteChange old new) (Ω.lookup i) (Ω'.lookup i))
    (ho : ∀ e, old.childAt e = none)
    {π : Path} {v : Value} (hr : EnvRead Ω π v) :
    ∃ w, EnvRead Ω' π w ∧ LeafWriteChange old new v w := by
  cases hr with
  | base hl hr =>
      have h := hR π.pos
      rw [hl] at h
      cases hl' : Ω'.lookup π.pos with
      | none =>
          rw [hl'] at h
          cases h
      | some w =>
          rw [hl'] at h
          cases h with
          | some hs =>
              obtain ⟨u, hu, hrel⟩ := LeafWriteChange.read hs ho hr
              exact ⟨u, .base hl' hu, hrel⟩

private theorem EnvRead.leaf_change_back {Ω Ω' : Env} {old new : Value}
    (hR : ∀ i, Option.Rel (LeafWriteChange old new) (Ω.lookup i) (Ω'.lookup i))
    (hn : ∀ e, new.childAt e = none)
    {π : Path} {w : Value} (hr : EnvRead Ω' π w) :
    ∃ v, EnvRead Ω π v ∧ LeafWriteChange old new v w := by
  cases hr with
  | base hl hr =>
      have h := hR π.pos
      rw [hl] at h
      cases hl' : Ω.lookup π.pos with
      | none =>
          rw [hl'] at h
          cases h
      | some v =>
          rw [hl'] at h
          cases h with
          | some hs =>
              obtain ⟨u, hu, hrel⟩ := LeafWriteChange.read_back hs hn hr
              exact ⟨u, .base hl' hu, hrel⟩

private theorem initial_change_weak
    {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : BC.LftCtx} {Ω Ω' : Env}
    {ℓ : LoanId} {P : Projs} {α₀ : Lifetime} {τ₀ τ'₀ τ : BC.Value} {α : Option Lifetime}
    (hs : Ω.WeakWellFormed D Δ Γ)
    (hR : ∀ i, Option.Rel
      (LeafWriteChange (.shrBorrow ℓ P α₀ τ₀ α τ) (.shrBorrow ℓ P α₀ τ'₀ α τ))
      (Ω.lookup i) (Ω'.lookup i))
    (hb : ∀ p ∈ Ω'.bindings, p.2.WeakWellFormed D Δ) :
    Ω'.WeakWellFormed D Δ Γ := by
  have ho : ∀ e, (Value.shrBorrow ℓ P α₀ τ₀ α τ).childAt e = none := by simp [Value.childAt]
  have hn : ∀ e, (Value.shrBorrow ℓ P α₀ τ'₀ α τ).childAt e = none := by simp [Value.childAt]
  refine ⟨hs.declsWf, hs.tyVarsWf, hb, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro π π' k v v' hr hr' hid hid'
    obtain ⟨v₀, h₀, hR₀⟩ := hr.leaf_change_back hR hn
    obtain ⟨v₁, h₁, hR₁⟩ := hr'.leaf_change_back hR hn
    exact hs.loanUnique h₀ h₁ ((LeafWriteChange.ids hR₀ rfl rfl).1.trans hid)
      ((LeafWriteChange.ids hR₁ rfl rfl).1.trans hid')
  · intro π π' k v v' hr hr' hid hid'
    obtain ⟨v₀, h₀, hR₀⟩ := hr.leaf_change_back hR hn
    obtain ⟨v₁, h₁, hR₁⟩ := hr'.leaf_change_back hR hn
    exact hs.borrowUnique h₀ h₁ ((LeafWriteChange.ids hR₀ rfl rfl).2.trans hid)
      ((LeafWriteChange.ids hR₁ rfl rfl).2.trans hid')
  · intro π vis k β₀ β tf ts hr
    obtain ⟨v₀, h₀, hR₀⟩ := hr.leaf_change_back hR hn
    cases LeafWriteChange.mutLoan_back hR₀
    obtain ⟨π_b, γ₀, γ, tp, vc, hborrow, hc⟩ := hs.mlToMb h₀
    obtain ⟨v', hr', hR'⟩ := hborrow.leaf_change hR ho
    obtain ⟨vc', rfl, hcomp⟩ := LeafWriteChange.mutBorrow_back (LeafWriteChange.symm hR')
    exact ⟨π_b, γ₀, γ, tp, vc', hr', hc⟩
  · intro π k β₀ β tp vc hr
    obtain ⟨v₀, h₀, hR₀⟩ := hr.leaf_change_back hR hn
    obtain ⟨vc₀, rfl, hcomp⟩ := LeafWriteChange.mutBorrow_back hR₀
    obtain ⟨π_l, vis, γ₀, γ, tf, ts, hl, hc⟩ := hs.mbToMl h₀
    obtain ⟨v', hr', hR'⟩ := hl.leaf_change hR ho
    cases LeafWriteChange.mutLoan_back (LeafWriteChange.symm hR')
    exact ⟨π_l, vis, γ₀, γ, tf, ts, hr', hc⟩
  · intro π vis k β tf ts hr
    obtain ⟨v₀, h₀, hR₀⟩ := hr.leaf_change_back hR hn
    cases LeafWriteChange.cyclicLoan_back hR₀
    obtain ⟨π_b, γ, tp, tc, vc, hborrow, hc⟩ := hs.cmlToCmb h₀
    obtain ⟨v', hr', hR'⟩ := hborrow.leaf_change hR ho
    obtain ⟨vc', rfl, hcomp⟩ := LeafWriteChange.cyclicBorrow_back (LeafWriteChange.symm hR')
    refine ⟨π_b, γ, tp, tc, vc', hr', ?_⟩
    change BC.Compat D vc'.toBC tf
    rw [hcomp]
    exact hc
  · intro π k β tp tc vc hr
    obtain ⟨v₀, h₀, hR₀⟩ := hr.leaf_change_back hR hn
    obtain ⟨vc₀, rfl, hcomp⟩ := LeafWriteChange.cyclicBorrow_back hR₀
    obtain ⟨π_l, vis, γ, tf, ts, hl, hc⟩ := hs.cmbToCml h₀
    obtain ⟨v', hr', hR'⟩ := hl.leaf_change hR ho
    cases LeafWriteChange.cyclicLoan_back (LeafWriteChange.symm hR')
    refine ⟨π_l, vis, γ, tf, ts, hr', ?_⟩
    change BC.Compat D vc.toBC tf
    rw [← hcomp]
    exact hc

private theorem initial_change_closed
    {Ω Ω' : Env} {ℓ : LoanId} {P : Projs} {α₀ : Lifetime}
    {τ₀ τ'₀ τ : BC.Value} {α : Option Lifetime}
    (hs : Ω.ClosedCycles)
    (hR : ∀ i, Option.Rel
      (LeafWriteChange (.shrBorrow ℓ P α₀ τ₀ α τ) (.shrBorrow ℓ P α₀ τ'₀ α τ))
      (Ω.lookup i) (Ω'.lookup i)) : Ω'.ClosedCycles := by
  intro π vis k β tf ts hr
  obtain ⟨v₀, h₀, hR₀⟩ := hr.leaf_change_back hR (by simp [Value.childAt])
  cases LeafWriteChange.cyclicLoan_back hR₀
  obtain ⟨π_b, γ, tp, tc, vc, hb, hprefix⟩ := hs h₀
  obtain ⟨v', hb', hR'⟩ := hb.leaf_change hR (by simp [Value.childAt])
  obtain ⟨vc', rfl, hcomp⟩ := LeafWriteChange.cyclicBorrow_back (LeafWriteChange.symm hR')
  exact ⟨π_b, γ, tp, tc, vc', hb', hprefix⟩

theorem RawDirectRefine.initial_preservation
    {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : BC.LftCtx} {Ω Ω' : Env}
    {i : Nat} {v w : Value} {P : PathElems} {ℓ : LoanId} {Q : Projs}
    {α₀ : Lifetime} {τ₀ τ'₀ τ : BC.Value} {α : Option Lifetime}
    (hl : Ω.lookup i = some v) (hr : Read v P (.shrBorrow ℓ Q α₀ τ₀ α τ))
    (hc : BC.Compat D τ₀ τ'₀)
    (hw : Write v P (.shrBorrow ℓ Q α₀ τ'₀ α τ) w)
    (he : EnvWrite Ω ⟨i, []⟩ w Ω') (hs : LLBC.SimInv D Δ Γ Ω) :
    LLBC.SimInv D Δ Γ Ω' := by
  have heq := he.det (.base hl (.base rfl rfl) rfl)
  subst Ω'
  have hread : EnvRead Ω ⟨i, P⟩ (.shrBorrow ℓ Q α₀ τ₀ α τ) := .base hl hr
  have hwrite : EnvWrite Ω ⟨i, P⟩ (.shrBorrow ℓ Q α₀ τ'₀ α τ) (Ω.update i w) :=
    .base hl hw rfl
  have hold := hs.1.read hread
  have hnew : (Value.shrBorrow ℓ Q α₀ τ'₀ α τ).WeakWellFormed D Δ :=
    ⟨hc.symm.trans hold.1, (BC.Compat.wellFormed_iff hs.1.declsWf hc).mp hold.2.1, hold.2.2⟩
  have hcompat : BC.Compat D (Value.shrBorrow ℓ Q α₀ τ₀ α τ).toBC
      (Value.shrBorrow ℓ Q α₀ τ'₀ α τ).toBC := .refl (by simp only [Value.toBC])
  have hbindings := hwrite.weak_bindings hs.1.declsWf hs.1.tyVarsWf hs.1.bindingsWf
    hnew hread hcompat
  have hR : ∀ j, Option.Rel
      (LeafWriteChange (.shrBorrow ℓ Q α₀ τ₀ α τ) (.shrBorrow ℓ Q α₀ τ'₀ α τ))
      (Ω.lookup j) ((Ω.update i w).lookup j) := by
    intro j
    by_cases hji : j = i
    · subst j
      rw [Env.lookup_update_self hl, hl]
      exact .some (.inr ⟨P, hr, hw⟩)
    · rw [Env.lookup_update_ne (Ne.symm hji)]
      cases hj : Ω.lookup j with
      | none => exact .none
      | some u => exact .some (.inl rfl)
  exact ⟨initial_change_weak hs.1 hR hbindings, initial_change_closed hs.2 hR⟩

theorem RawDirectRefine.weak_preservation
    {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : BC.LftCtx} {Ω Ω' : Env}
    (h : RawDirectRefine D Δ Γ Ω Ω') (hs : LLBC.SimInv D Δ Γ Ω) :
    LLBC.SimInv D Δ Γ Ω' := by
  cases h with
  | physical hl hsub hw => exact RawDirectRefine.physical_preservation hl hsub hw hs
  | initial hl hr hc hw he => exact RawDirectRefine.initial_preservation hl hr hc hw he hs
  | current hl hr hc hw he => exact RawDirectRefine.current_preservation hl hr hc hw he hs
  | cyclic hl hr hw => exact RawDirectRefine.cyclic_preservation hl hr hw hs

end BorrowCheck.LLBCA

end
