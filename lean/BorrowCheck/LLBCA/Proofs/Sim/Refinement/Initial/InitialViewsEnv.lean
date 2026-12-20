module

public import BorrowCheck.LLBCA.Proofs.Sim.Refinement.Initial.InitialViews
public import BorrowCheck.LLBCA.Proofs.Sim.Environment.Invariant
public import BorrowCheck.LLBCA.Proofs.Sim.BorrowGraph.BorrowDep

@[expose] public section

namespace BorrowCheck.LLBCA

/-- Binding positions and bare binders are fixed while initial views decrease. -/
def Env.InitialViews (D : BC.DeclCtx) (Δ : TyVarCtx) (Γ : BC.LftCtx)
    (Ω Ω' : Env) : Prop :=
  ∀ i : Nat, Option.Rel (fun x y : Binder × Value =>
    x.1 = y.1 ∧ LLBCA.InitialViews D Δ Γ x.2 y.2) Ω.bindings[i]? Ω'.bindings[i]?

mutual
/-- Initial-view changes keep the hidden lifetimes. -/
theorem InitialViews.hidden_eq {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : BC.LftCtx}
    {v w : Value} (h : LLBCA.InitialViews D Δ Γ v w) : w.hidden = v.hidden := by
  unfold LLBCA.InitialViews at h
  split at h
  case h_1 =>
      obtain ⟨hh, hc⟩ := h
      cases hh
      simp only [Value.hidden, InitialViews.hidden_eq hc]
  case h_2 => simp only [Value.hidden, InitialViewsList.hidden_eq h]
  case h_3 => simp only [Value.hidden, InitialViews.hidden_eq h]
  case h_4 | h_5 | h_6 | h_7 | h_8 | h_9 | h_12 | h_13 | h_14 | h_15 | h_16 | h_17 | h_18
    | h_19 =>
      obtain ⟨hh, hc⟩ := h
      cases hh
      simp only [Value.hidden, InitialViews.hidden_eq hc]
  case h_10 =>
      obtain ⟨hh, -⟩ := h
      cases hh
      simp only [Value.hidden]
  case h_11 =>
      obtain ⟨hh, hc⟩ := h
      cases hh
      simp only [Value.hidden, InitialViewsList.hidden_eq hc]
  case h_20 =>
      obtain ⟨hh, hc⟩ := h
      cases hh
      simp only [Value.hidden, InitialViewsList.hidden_eq hc]
  case h_21 =>
      cases h
      rfl
termination_by sizeOf v

theorem InitialViewsList.hidden_eq {D : BC.DeclCtx} {Δ : TyVarCtx}
    {Γ : BC.LftCtx} {vs ws : List Value} (h : InitialViewsList D Δ Γ vs ws) :
    Values.hidden ws = Values.hidden vs := by
  cases vs with
  | nil =>
      cases ws with
      | nil => rfl
      | cons w ws => cases h
  | cons v vs =>
      cases ws with
      | nil => cases h
      | cons w ws =>
          simp only [Values.hidden, InitialViews.hidden_eq h.1, InitialViewsList.hidden_eq h.2]
termination_by sizeOf vs
end

mutual
/-- Initial-view changes keep the initial lifetimes BC sees. -/
theorem InitialViews.initLfts_eq {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : BC.LftCtx}
    {v w : Value} (h : LLBCA.InitialViews D Δ Γ v w) : w.initLfts = v.initLfts := by
  unfold LLBCA.InitialViews at h
  split at h
  case h_2 => simp only [Value.initLfts, InitialViewsList.initLfts_eq h]
  case h_3 => simp only [Value.initLfts, InitialViews.initLfts_eq h]
  case h_4 | h_8 | h_9 | h_13 | h_17 =>
      obtain ⟨hh, hc⟩ := h
      cases hh
      simp only [Value.initLfts, InitialViews.initLfts_eq hc]
  case h_1 | h_5 | h_6 | h_7 | h_10 | h_12 | h_14 | h_15 | h_16 | h_18 | h_19 =>
      obtain ⟨hh, -⟩ := h
      cases hh
      simp only [Value.initLfts]
  case h_11 =>
      obtain ⟨hh, hc⟩ := h
      cases hh
      rename_i T n cons αs τs vs ηs ζ φ ws
      cases cons with
      | false => simp only [Value.initLfts]
      | true => simp only [Value.initLfts, InitialViewsList.initLfts_eq hc]
  case h_20 =>
      obtain ⟨hh, hc⟩ := h
      cases hh
      simp only [Value.initLfts, InitialViewsList.initLfts_eq hc]
  case h_21 =>
      cases h
      rfl
termination_by sizeOf v

theorem InitialViewsList.initLfts_eq {D : BC.DeclCtx} {Δ : TyVarCtx}
    {Γ : BC.LftCtx} {vs ws : List Value} (h : InitialViewsList D Δ Γ vs ws) :
    Values.initLfts ws = Values.initLfts vs := by
  cases vs with
  | nil =>
      cases ws with
      | nil => rfl
      | cons w ws => cases h
  | cons v vs =>
      cases ws with
      | nil => cases h
      | cons w ws =>
          simp only [Values.initLfts, InitialViews.initLfts_eq h.1,
            InitialViewsList.initLfts_eq h.2]
termination_by sizeOf vs
end

theorem Env.InitialViews.hidden_eq {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : BC.LftCtx}
    {Ω Ω' : Env} (h : Env.InitialViews D Δ Γ Ω Ω') : Ω'.hidden = Ω.hidden := by
  have key : ∀ (l₁ l₂ : List (Binder × Value)),
      (∀ i : Nat, Option.Rel (fun x y : Binder × Value =>
        x.1 = y.1 ∧ LLBCA.InitialViews D Δ Γ x.2 y.2) l₁[i]? l₂[i]?) →
      l₂.flatMap (fun (_, v) => v.hidden) = l₁.flatMap (fun (_, v) => v.hidden) := by
    intro l₁
    induction l₁ with
    | nil =>
        intro l₂ hl
        cases l₂ with
        | nil => rfl
        | cons y ys => cases hl 0
    | cons x xs ih =>
        intro l₂ hl
        cases l₂ with
        | nil => cases hl 0
        | cons y ys =>
            have h0 := hl 0
            simp only [List.getElem?_cons_zero] at h0
            cases h0 with
            | some hr =>
                simp only [List.flatMap_cons, LLBCA.InitialViews.hidden_eq hr.2,
                  ih ys (fun i => by simpa using hl (i + 1))]
  exact key Ω.bindings Ω'.bindings h

mutual
theorem InitialViews.folds_eq {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : BC.LftCtx}
    {v w : Value} (h : LLBCA.InitialViews D Δ Γ v w) : w.folds = v.folds := by
  unfold LLBCA.InitialViews at h
  split at h
  case h_1 =>
      obtain ⟨hh, hc⟩ := h
      cases hh
      simp only [Value.folds, InitialViews.folds_eq hc]
  case h_2 => simp only [Value.folds, InitialViewsList.folds_eq h]
  case h_3 => simp only [Value.folds, InitialViews.folds_eq h]
  case h_4 | h_5 | h_6 | h_7 | h_8 | h_9 | h_12 | h_13 | h_14 | h_15 | h_16 | h_17 | h_18
    | h_19 =>
      obtain ⟨hh, hc⟩ := h
      cases hh
      simp only [Value.folds, InitialViews.folds_eq hc]
  case h_10 =>
      obtain ⟨hh, -⟩ := h
      cases hh
      simp only [Value.folds]
  case h_11 =>
      obtain ⟨hh, hc⟩ := h
      cases hh
      simp only [Value.folds, InitialViewsList.folds_eq hc]
  case h_20 =>
      obtain ⟨hh, hc⟩ := h
      cases hh
      simp only [Value.folds, InitialViewsList.folds_eq hc]
  case h_21 =>
      cases h
      rfl
termination_by sizeOf v

theorem InitialViewsList.folds_eq {D : BC.DeclCtx} {Δ : TyVarCtx}
    {Γ : BC.LftCtx} {vs ws : List Value} (h : InitialViewsList D Δ Γ vs ws) :
    Values.folds ws = Values.folds vs := by
  cases vs with
  | nil =>
      cases ws with
      | nil => rfl
      | cons w ws => cases h
  | cons v vs =>
      cases ws with
      | nil => cases h
      | cons w ws =>
          simp only [Values.folds, InitialViews.folds_eq h.1, InitialViewsList.folds_eq h.2]
termination_by sizeOf vs
end

theorem Env.InitialViews.folds_eq {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : BC.LftCtx}
    {Ω Ω' : Env} (h : Env.InitialViews D Δ Γ Ω Ω') : Ω'.folds = Ω.folds := by
  have key : ∀ (l₁ l₂ : List (Binder × Value)),
      (∀ i : Nat, Option.Rel (fun x y : Binder × Value =>
        x.1 = y.1 ∧ LLBCA.InitialViews D Δ Γ x.2 y.2) l₁[i]? l₂[i]?) →
      l₂.flatMap (fun (_, v) => v.folds) = l₁.flatMap (fun (_, v) => v.folds) := by
    intro l₁
    induction l₁ with
    | nil =>
        intro l₂ hl
        cases l₂ with
        | nil => rfl
        | cons y ys => cases hl 0
    | cons x xs ih =>
        intro l₂ hl
        cases l₂ with
        | nil => cases hl 0
        | cons y ys =>
            have h0 := hl 0
            simp only [List.getElem?_cons_zero] at h0
            cases h0 with
            | some hr =>
                simp only [List.flatMap_cons, LLBCA.InitialViews.folds_eq hr.2,
                  ih ys (fun i => by simpa using hl (i + 1))]
  exact key Ω.bindings Ω'.bindings h

theorem Env.InitialViews.hctx_eq {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : BC.LftCtx}
    {Ω Ω' : Env} (h : Env.InitialViews D Δ Γ Ω Ω') (Ξ : BC.LftCtx)
    (hu : Ω'.upConstraints = Ω.upConstraints := by rfl) :
    Env.hctx Ξ Ω' = Env.hctx Ξ Ω :=
  Env.hctx_eq_of_folds h.folds_eq hu

theorem Env.InitialViews.update {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : BC.LftCtx}
    {Ω : Env} {i : Nat} {b : Binder} {v w : Value}
    (hget : Ω.bindings[i]? = some (b, v)) (h : LLBCA.InitialViews D Δ Γ v w) :
    Env.InitialViews D Δ Γ Ω (Ω.update i w) := by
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
    | some entry => exact .some ⟨rfl, LLBCA.InitialViews.refl entry.2⟩

theorem Env.InitialViews.lookup {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : BC.LftCtx}
    {Ω Ω' : Env} {i : Nat} {v : Value}
    (h : Env.InitialViews D Δ Γ Ω Ω') (hv : Ω.lookup i = some v) :
    ∃ w, Ω'.lookup i = some w ∧ LLBCA.InitialViews D Δ Γ v w := by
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
      | some hp =>
          exact ⟨w, by simp only [Env.lookup, hget', Option.map_some], hp.2⟩

theorem Env.InitialViews.lookup_back
    {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : BC.LftCtx}
    {Ω Ω' : Env} {i : Nat} {w : Value}
    (h : Env.InitialViews D Δ Γ Ω Ω') (hw : Ω'.lookup i = some w) :
    ∃ v, Ω.lookup i = some v ∧ LLBCA.InitialViews D Δ Γ v w := by
  obtain ⟨⟨b, old⟩, hget', heq⟩ := Option.map_eq_some_iff.mp hw
  simp only at heq
  subst old
  have hp := h i
  rw [hget'] at hp
  cases hget : Ω.bindings[i]? with
  | none =>
      rw [hget] at hp
      cases hp
  | some entry =>
      obtain ⟨b', v⟩ := entry
      rw [hget] at hp
      cases hp with
      | some hp =>
          exact ⟨v, by simp only [Env.lookup, hget, Option.map_some], hp.2⟩

theorem Env.InitialViews.mono {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ Γ' : BC.LftCtx}
    {Ω Ω' : Env} (hΓ : BC.Ctx.Le Γ Γ') (h : Env.InitialViews D Δ Γ Ω Ω') :
    Env.InitialViews D Δ Γ' Ω Ω' :=
  fun i => by
    have hi := h i
    revert hi
    cases Ω.bindings[i]? <;> cases Ω'.bindings[i]? <;> intro hi
    · exact .none
    · cases hi
    · cases hi
    · cases hi with
      | some hp => exact .some ⟨hp.1, hp.2.mono hΓ⟩

theorem Env.InitialViews.read {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : BC.LftCtx}
    {Ω Ω' : Env} {π : Path} {v : Value}
    (h : Env.InitialViews D Δ Γ Ω Ω') (hv : EnvRead Ω π v) :
    ∃ w, EnvRead Ω' π w ∧ LLBCA.InitialViews D Δ Γ v w := by
  cases hv with
  | base hlook hr =>
      obtain ⟨root, hlook', hroot⟩ := h.lookup hlook
      obtain ⟨w, hr', hrel⟩ := hroot.read hr
      exact ⟨w, .base hlook' hr', hrel⟩

theorem Env.InitialViews.read_back {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : BC.LftCtx}
    {Ω Ω' : Env} {π : Path} {w : Value}
    (h : Env.InitialViews D Δ Γ Ω Ω') (hw : EnvRead Ω' π w) :
    ∃ v, EnvRead Ω π v ∧ LLBCA.InitialViews D Δ Γ v w := by
  cases hw with
  | base hlook hr =>
      obtain ⟨root, hlook', hroot⟩ := h.lookup_back hlook
      obtain ⟨v, hr', hrel⟩ := hroot.read_back hr
      exact ⟨v, .base hlook' hr', hrel⟩

/-- Pointwise initial changes cannot merge or duplicate runtime loans. -/
theorem Env.InitialViews.loanUnique
    {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ Γw : BC.LftCtx} {Ω Ω' : Env}
    {allowDead : Bool} (h : Env.InitialViews D Δ Γ Ω Ω')
    (hwf : Env.WellFormed D Δ Γw Ω allowDead)
    {π π' : Path} {ℓ : LoanId} {v w : Value}
    (hv : EnvRead Ω' π v) (hw : EnvRead Ω' π' w)
    (hid : v.loanId = some ℓ) (hid' : w.loanId = some ℓ) : π' = π := by
  obtain ⟨v₀, hv₀, hrel⟩ := h.read_back hv
  obtain ⟨w₀, hw₀, hrel'⟩ := h.read_back hw
  exact hwf.loanUnique hv₀ hw₀ ((congrArg Prod.fst hrel.ids).symm.trans hid)
    ((congrArg Prod.fst hrel'.ids).symm.trans hid')

theorem Env.InitialViews.borrowUnique
    {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ Γw : BC.LftCtx} {Ω Ω' : Env}
    {allowDead : Bool} (h : Env.InitialViews D Δ Γ Ω Ω')
    (hwf : Env.WellFormed D Δ Γw Ω allowDead)
    {π π' : Path} {ℓ : LoanId} {v w : Value}
    (hv : EnvRead Ω' π v) (hw : EnvRead Ω' π' w)
    (hid : v.mutBorrowId = some ℓ) (hid' : w.mutBorrowId = some ℓ) : π' = π := by
  obtain ⟨v₀, hv₀, hrel⟩ := h.read_back hv
  obtain ⟨w₀, hw₀, hrel'⟩ := h.read_back hw
  exact hwf.borrowUnique hv₀ hw₀ ((congrArg Prod.snd hrel.ids).symm.trans hid)
    ((congrArg Prod.snd hrel'.ids).symm.trans hid')

theorem InitialViews.borrowRecognizer
    {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : BC.LftCtx}
    {v w : Value} (h : InitialViews D Δ Γ v w) :
    Option.Rel (fun x y : LoanId × Value =>
      x.1 = y.1 ∧ InitialViews D Δ Γ x.2 y.2)
      v.toBorrowCurrent w.toBorrowCurrent := by
  unfold InitialViews at h
  split at h
  case h_4 =>
      have hid := congrArg Prod.fst h.1
      exact .some ⟨hid, h.2⟩
  case h_5 =>
      have hid := congrArg Prod.fst h.1
      exact .some ⟨hid, h.2⟩
  case h_6 =>
      have hid := congrArg Prod.fst h.1
      exact .some ⟨hid, h.2⟩
  case h_13 | h_16 =>
      have hid := congrArg (fun p => p.2.1) h.1
      exact .some ⟨hid, h.2⟩
  case h_1 | h_2 | h_3 | h_7 | h_8 | h_9 | h_10 | h_11 | h_12 | h_14 | h_15 | h_17 | h_18
    | h_19 | h_20 =>
      exact .none
  case h_21 =>
      cases h
      cases v.toBorrowCurrent with
      | none => exact .none
      | some p => exact .some ⟨rfl, InitialViews.refl p.2⟩

theorem InitialViews.borrow_back
    {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : BC.LftCtx}
    {v w w_c : Value} {ℓ : LoanId} (h : InitialViews D Δ Γ v w)
    (hw : w.toBorrowCurrent = some (ℓ, w_c)) :
    ∃ v_c, v.toBorrowCurrent = some (ℓ, v_c) ∧ InitialViews D Δ Γ v_c w_c := by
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

theorem InitialViews.loanRecognizer
    {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : BC.LftCtx}
    {v w : Value} (h : InitialViews D Δ Γ v w) :
    w.toMutOrCyclicLoan = v.toMutOrCyclicLoan := by
  unfold InitialViews at h
  split at h
  case h_1 | h_2 | h_3 | h_4 | h_5 | h_6 | h_7 | h_8 | h_9 | h_10 | h_11 | h_12 | h_14 | h_15 | h_17
    | h_18 | h_19 | h_20 =>
      rfl
  case h_13 | h_16 =>
      have hid := congrArg (fun p => p.2.1) h.1
      simpa only [Value.toMutOrCyclicLoan] using congrArg some hid.symm
  case h_21 =>
      cases h
      rfl

/-- Initial-view changes preserve every counted direct edge, not just its
    unweighted endpoints or the zero-distance fragment. -/
theorem Env.InitialViews.directBorrowDep_back
    {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : BC.LftCtx} {Ω Ω' : Env}
    {ℓ ℓ' : LoanId} {n : Nat}
    (h : Env.InitialViews D Δ Γ Ω Ω') (hd : DirectBorrowDep Ω' ℓ ℓ' n) :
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

theorem Env.InitialViews.borrowDep_back
    {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : BC.LftCtx} {Ω Ω' : Env}
    {ℓ ℓ' : LoanId} {n : Nat}
    (h : Env.InitialViews D Δ Γ Ω Ω') (hd : BorrowDep Ω' ℓ ℓ' n) :
    BorrowDep Ω ℓ ℓ' n := by
  induction hd with
  | single hd => exact .single (h.directBorrowDep_back hd)
  | trans hn hd₀ hd₁ ih₀ ih₁ => exact .trans hn ih₀ ih₁

theorem Env.InitialViews.borrowDepAcyclic
    {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : BC.LftCtx} {Ω Ω' : Env}
    (h : Env.InitialViews D Δ Γ Ω Ω') (ha : Ω.BorrowDepAcyclic) :
    Ω'.BorrowDepAcyclic := by
  intro ℓ n hd
  exact ha (h.borrowDep_back hd)

end BorrowCheck.LLBCA

end
