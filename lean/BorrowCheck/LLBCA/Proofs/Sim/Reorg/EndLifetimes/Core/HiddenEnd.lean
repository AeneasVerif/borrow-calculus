module

public import BorrowCheck.LLBCA.Proofs.Sim.Reorg.EndLifetimes.Core.Basic
public import BorrowCheck.LLBCA.Proofs.Sim.Environment.HiddenTransport
public import BorrowCheck.LLBCA.Proofs.Sim.Environment.CyclicSetsEq
public import BorrowCheck.LLBCA.Proofs.Sim.Environment.EnlargePreserve
public import BorrowCheck.LLBCA.Proofs.Sim.Environment.AnchorsContained
public import BorrowCheck.LLBCA.Proofs.Typing.TransportLiveSubtypeBackward

@[expose] public section

/-! # `hidden_wf_end` across the runtime steps of `Reorg-EndLifetimes`

Every `ReorgEnd` step keeps the hidden list of the environment up to a permutation (it rewrites
lifetimes in place, or moves a borrowed value to its loan through subtyping, which keeps the
hidden lists of the folded values), adds no lifetime to the BC view of a named binding, and sets
no fold anchor. -/

namespace BorrowCheck.LLBCA

/-- Subtyping keeps the hidden lists: Subtype-Adt keeps `η⃗`, and every other rule keeps or
    moves its content. -/
theorem Subtype.hidden_eq {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : BC.LftCtx} {Α : BC.LftSet}
    {Λ : Finset LoanId} {v v' : Value} (hs : Subtype D Δ Γ Α Λ v v') :
    v'.hidden = v.hidden := by
  apply Subtype.rec (t := hs)
    (motive := fun _ _ v v' _ => v'.hidden = v.hidden)
  case refl => intros; subst_vars; rfl
  case transRule =>
    intro _ _ _ _ _ _ _ ih₀ ih₁
    exact ih₁.trans ih₀
  case virtualMutLoanDeadLeft =>
    intro _ _ v v' v_inner _ _ τ_f τ_s vl hv _ hlen h0 hlast _ _ ih
    subst hv
    have hall : ∀ i (hi : i < vl.length), vl[i].hidden = v_inner.hidden := by
      intro i hi
      induction i with
      | zero => exact h0 ▸ rfl
      | succ i ihi => exact (ih i (by simp at hlen ⊢; omega)).trans (ihi (by omega))
    simp only [Value.hidden]
    exact hlast ▸ hall _ (by simp at hlen ⊢; omega)
  case tuple =>
    intro _ _ v v' vs vs' hv hv' hlen _ ih
    subst hv hv'
    simp only [Value.hidden]
    exact Values.hidden_eq_of_get hlen fun k hk _ => ih k hk
  case adt =>
    intro _ _ v v' _ _ _ _ _ _ _ _ vs vs' _ _ _ _ _ hv hv' _ _ _ _ _ _ _ _ _ hlen _ _ ih
    subst hv hv'
    simp only [Value.hidden]
    rw [Values.hidden_eq_of_get hlen fun k hk _ => ih k hk]
  case variants =>
    intro _ _ _ _ _ _ _ _ _ vs vs' _ _ _ hv hv' _ _ _ _ _ _ _ _ _ _ _ _ _ hlen _ ih
    subst hv hv'
    simp only [Value.hidden]
    exact Values.hidden_eq_of_get hlen fun k hk _ => ih k hk
  case consVariants =>
    intro _ _ _ _ _ _ _ _ vs vs' _ hv hv' _ _ _ _ hlen _ ih
    subst hv hv'
    simp only [Value.hidden, List.nil_append]
    exact Values.hidden_eq_of_get hlen fun k hk _ => ih k hk
  case variantsCons =>
    intro _ _ _ _ _ _ _ _ vs vs' _ hv hv' _ _ _ hlen _ ih
    subst hv hv'
    simp only [Value.hidden, List.nil_append]
    exact Values.hidden_eq_of_get hlen fun k hk _ => ih k hk
  case variantsAdt =>
    intro _ _ _ _ _ _ _ _ _ _ _ vs vs' _ hv hv' _ _ hlen _ _ _ _ _ _ _ ih
    subst hv hv'
    simp only [Value.hidden, List.nil_append]
    exact Values.hidden_eq_of_get hlen fun k hk _ => ih k hk
  case deadMutBorrow | deadShrBorrow =>
    intros
    subst_vars
    cases ‹Option Value› with
    | none => simp only [Value.hidden]
    | some _ => simp only [Value.hidden]
  case literalValue | mutBorrow | cyclicMutBorrow | pinnedMutBorrow | shrBorrow
      | mutLoan | cyclicMutLoan | virtualMutLoan | fakeMutLoan
      | fakeMutLoanDeadLeft | shrLoan | resBorrow | cyclicResBorrow | activatedResBorrow
      | activatedResBorrowLeft | activatedResBorrowRight | resLoan | cyclicResLoan
      | activatedResLoan | activatedResLoanLeft | activatedResLoanRight | box | fnPtr | bot
      | botBotEmpty | botBotValue | shrLoanDeadLeft | virtualMutLoanRight | fakeMutLoanRight
      | shrLoanRight | symbolicElim | symbolicSubtype | ifThenElse | deadMutBorrowValue
      | deadShrBorrowValue | mutBorrowDeadRight | shrBorrowDeadRight =>
    intros
    subst_vars
    simp_all only [Value.hidden]

/-- **P5 for subtyping.** Subtyping keeps the anchor pairs: Subtype-Adt keeps `η⃗` and drops the
    fold anchor only of an unfolded value, whose hidden list is then empty. -/
theorem Subtype.anchorList_eq {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : BC.LftCtx} {Α : BC.LftSet}
    {Λ : Finset LoanId} {v v' : Value} (hs : Subtype D Δ Γ Α Λ v v') :
    v'.anchorList = v.anchorList := by
  apply Subtype.rec (t := hs)
    (motive := fun _ _ v v' _ => v'.anchorList = v.anchorList)
  case refl => intros; subst_vars; rfl
  case transRule =>
    intro _ _ _ _ _ _ _ ih₀ ih₁
    exact ih₁.trans ih₀
  case virtualMutLoanDeadLeft =>
    intro _ _ v v' v_inner _ _ τ_f τ_s vl hv _ hlen h0 hlast _ _ ih
    subst hv
    have hall : ∀ i (hi : i < vl.length), vl[i].anchorList = v_inner.anchorList := by
      intro i hi
      induction i with
      | zero => exact h0 ▸ rfl
      | succ i ihi => exact (ih i (by simp at hlen ⊢; omega)).trans (ihi (by omega))
    simp only [Value.anchorList, Value.folds] at hall ⊢
    exact hlast ▸ hall _ (by simp at hlen ⊢; omega)
  case tuple =>
    intro _ _ v v' vs vs' hv hv' hlen _ ih
    subst hv hv'
    have := Values.anchorList_eq_of_get hlen fun k hk _ => ih k hk
    simpa only [Value.anchorList, Values.anchorList, Value.folds] using this
  case adt =>
    intro _ _ v v' _ _ cns cns' _ _ _ _ vs vs' ηs ζ ζ' _ _ hv hv' _ _ _ _ _ hη _ hζ _ hlen _ _ ih
    subst hv hv'
    have hfields := Values.anchorList_eq_of_get hlen fun k hk _ => ih k hk
    simp only [Values.anchorList] at hfields
    simp only [Value.anchorList, Value.folds, List.flatMap_cons, hfields]
    congr 1
    subst hζ
    by_cases hc : cns' = true
    · rcases ηs with _ | ⟨η, ηs⟩
      · rw [if_pos hc]
        cases ζ with
        | none => rfl
        | some z => rfl
      · have h := (hη (List.cons_ne_nil η ηs)).2
        rw [hc] at h
        exact absurd h (by decide)
    · simp [hc]
  case variants =>
    intro _ _ _ _ _ _ _ _ _ vs vs' _ _ _ hv hv' _ _ _ _ _ _ _ _ _ _ _ _ _ hlen _ ih
    subst hv hv'
    have hfields := Values.anchorList_eq_of_get hlen fun k hk _ => ih k hk
    simp only [Values.anchorList] at hfields
    simp only [Value.anchorList, Value.folds, List.flatMap_cons, hfields]
  case consVariants =>
    intro _ _ _ _ _ _ _ _ vs vs' _ hv hv' _ _ _ _ hlen _ ih
    subst hv hv'
    have hfields := Values.anchorList_eq_of_get hlen fun k hk _ => ih k hk
    simp only [Values.anchorList] at hfields
    simp only [Value.anchorList, Value.folds, List.flatMap_cons, hfields]
  case variantsCons =>
    intro _ _ _ _ _ _ _ _ vs vs' _ hv hv' _ _ _ hlen _ ih
    subst hv hv'
    have hfields := Values.anchorList_eq_of_get hlen fun k hk _ => ih k hk
    simp only [Values.anchorList] at hfields
    simp only [Value.anchorList, Value.folds, List.flatMap_cons, hfields]
  case variantsAdt =>
    intro _ _ _ _ _ _ _ _ _ _ _ vs vs' _ hv hv' _ _ hlen _ _ _ _ _ _ _ ih
    subst hv hv'
    have hfields := Values.anchorList_eq_of_get hlen fun k hk _ => ih k hk
    simp only [Values.anchorList] at hfields
    simp only [Value.anchorList, Value.folds, List.flatMap_cons, hfields]
  case deadMutBorrow | deadShrBorrow =>
    intros
    subst_vars
    cases ‹Option Value› with
    | none => simp only [Value.anchorList, Value.folds]
    | some _ => simp only [Value.anchorList, Value.folds]
  case literalValue | mutBorrow | cyclicMutBorrow | pinnedMutBorrow | shrBorrow
      | mutLoan | cyclicMutLoan | virtualMutLoan | fakeMutLoan
      | fakeMutLoanDeadLeft | shrLoan | resBorrow | cyclicResBorrow | activatedResBorrow
      | activatedResBorrowLeft | activatedResBorrowRight | resLoan | cyclicResLoan
      | activatedResLoan | activatedResLoanLeft | activatedResLoanRight | box | fnPtr | bot
      | botBotEmpty | botBotValue | shrLoanDeadLeft | virtualMutLoanRight | fakeMutLoanRight
      | shrLoanRight | symbolicElim | symbolicSubtype | ifThenElse | deadMutBorrowValue
      | deadShrBorrowValue | mutBorrowDeadRight | shrBorrowDeadRight =>
    intros
    subst_vars
    simp_all only [Value.anchorList, Value.folds]

/-- **P5 for subtyped-value sequences.** -/
theorem subtypedValSequence.anchorList_eq {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : BC.LftCtx}
    {Α : BC.LftSet} : ∀ {Λ : Finset LoanId} {v : Value} {τs : List BC.Ty} {v_f : Value},
    subtypedValSequence D Δ Γ Α Λ v τs v_f → v_f.anchorList = v.anchorList
  | _, _, [], _, h => h ▸ rfl
  | _, _, _ :: _, _, ⟨_, hs, _, _, hrest⟩ =>
      (subtypedValSequence.anchorList_eq hrest).trans hs.anchorList_eq

/-- A subtyped-value sequence keeps the hidden list. -/
theorem subtypedValSequence.hidden_eq {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : BC.LftCtx}
    {Α : BC.LftSet} : ∀ {Λ : Finset LoanId} {v : Value} {τs : List BC.Ty} {v_f : Value},
    subtypedValSequence D Δ Γ Α Λ v τs v_f → v_f.hidden = v.hidden
  | _, _, [], _, h => h ▸ rfl
  | _, _, _ :: _, _, ⟨_, hs, _, _, hrest⟩ =>
      (subtypedValSequence.hidden_eq hrest).trans hs.hidden_eq

/-- The end of a subtyped-value sequence converts to the latest view of the sequence. -/
theorem subtypedValSequence.toBC_latest {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : BC.LftCtx}
    {Α : BC.LftSet} : ∀ {Λ : Finset LoanId} {v : Value} {τ : BC.Ty} {τs : List BC.Ty}
    {v_f : Value},
    subtypedValSequence D Δ Γ Α Λ v (τ :: τs) v_f → v_f.toBC = latestFuture τ τs
  | _, _, _, [], _, ⟨_, _, hto, _, hrest⟩ => by
      simp only [subtypedValSequence] at hrest
      subst hrest
      exact hto
  | _, _, _, τ' :: τs, _, ⟨_, _, _, _, hrest⟩ => by
      have h := subtypedValSequence.toBC_latest (τ := τ') (τs := τs) hrest
      simpa only [latestFuture] using h

/-- An environment write exchanges the hidden lifetimes of the overwritten and written
    values. -/
theorem EnvWrite.hidden_perm {Ω Ω' : Env} {π : Path} {old new : Value}
    (hw : EnvWrite Ω π new Ω') (hr : EnvRead Ω π old) :
    (Ω'.hidden ++ old.hidden).Perm (Ω.hidden ++ new.hidden) := by
  cases hw with
  | @base root out hl hwv hΩ =>
      subst hΩ
      cases hr with
      | base hl' hinner =>
          have he := Option.some.inj (hl'.symm.trans hl)
          subst he
          have h := Env.hidden_swap_perm hl hinner hwv
          exact (List.perm_append_comm.trans h).trans List.perm_append_comm

/-- A write whose new value has no BC lifetime beyond those of the overwritten one adds no
    lifetime to the BC view of the written root. -/
theorem Write.toBC_lifetimes_mono {source target new old : Value} {P : PathElems}
    (hwrite : Write source P new target) (hread : Read source P old)
    (hsub : new.toBC.lifetimes ⊆ old.toBC.lifetimes) :
    target.toBC.lifetimes ⊆ source.toBC.lifetimes := by
  rcases hwrite.toBC_lifetimes_visible hread with h | h
  · exact h
  · intro a ha
    rcases Finset.mem_union.mp (hwrite.toBC_lifetimes_subset ha) with ha | ha
    · exact ha
    · exact h (hsub ha)

/-- The named bindings after a write have BC views whose lifetimes are among those of the
    named bindings before, when the written value has no BC lifetime beyond the overwritten
    one's. -/
theorem EnvWrite.namedToBC_mono {Ω Ω' : Env} {π : Path} {old new : Value}
    (hw : EnvWrite Ω π new Ω') (hr : EnvRead Ω π old)
    (hsub : new.toBC.lifetimes ⊆ old.toBC.lifetimes) :
    ∀ x v', (BC.Binder.named x, v') ∈ Ω'.bindings →
      ∃ v, (BC.Binder.named x, v) ∈ Ω.bindings ∧ v'.toBC.lifetimes ⊆ v.toBC.lifetimes := by
  cases hw with
  | @base root out hl hwv hΩ =>
      subst hΩ
      cases hr with
      | base hl' hinner =>
          have he := Option.some.inj (hl'.symm.trans hl)
          subst he
          obtain ⟨⟨b, r⟩, hget, hv⟩ := Option.map_eq_some_iff.mp hl
          simp only at hv
          subst hv
          intro x v' hp
          rw [Env.bindings_update _ _ _ hget] at hp
          rcases List.mem_or_eq_of_mem_set hp with hp | heq
          · exact ⟨v', hp, Finset.Subset.refl _⟩
          · simp only [Prod.mk.injEq] at heq
            obtain ⟨rfl, rfl⟩ := heq
            exact ⟨_, List.mem_of_getElem? hget, hwv.toBC_lifetimes_mono hinner hsub⟩

/-- A read below a child of a value read in the environment is a read of that child. -/
theorem EnvRead.child_read {Ω : Env} {π : Path} {c content r : Value} {e : PathElem}
    {Q : PathElems} (hc : EnvRead Ω π c) (hch : c.childAt e = some content)
    (hr : EnvRead Ω (π ++ (e :: Q)) r) : Read content Q r := by
  cases hc with
  | base hlook hcValue =>
      cases hr with
      | base hlook' hreadValue =>
          change Ω.lookup π.pos = some _ at hlook'
          change Read _ (π.projs ++ (e :: Q)) r at hreadValue
          rw [hlook] at hlook'
          injection hlook'
          subst_vars
          obtain ⟨mid, hhead, htail⟩ := hreadValue.split
          have hmid := Read.det hhead hcValue
          subst mid
          rw [Read.cons_iff] at htail
          obtain ⟨child, hchild, hinner⟩ := htail
          rw [hch] at hchild
          cases hchild
          exact hinner

/-- A read along a path without bottoms of an environment whose bindings have dead fold anchors
    has dead fold anchors. -/
theorem EnvRead.anchorsDead_of_not_bot {Ξ : BC.LftCtx} {Ω : Env} {π : Path} {v : Value}
    (hr : EnvRead Ω π v) (hbot : PathElem.bot ∉ π.projs)
    (hall : ∀ b v, (b, v) ∈ Ω.bindings → v.AnchorsDead Ξ) : v.AnchorsDead Ξ := by
  cases hr with
  | base hl hinner =>
      obtain ⟨⟨b, r⟩, hget, hv⟩ := Option.map_eq_some_iff.mp hl
      simp only at hv
      subst hv
      exact hinner.anchorsDead hbot (hall _ _ (List.mem_of_getElem? hget))

theorem BC.LftVar.freeLifetimes_ofOpt_sub {α β : Option Lifetime} (h : α = none ∨ α = β) :
    BC.LftVar.freeLifetimes (BC.LftVar.ofOpt α) ⊆ BC.LftVar.freeLifetimes (BC.LftVar.ofOpt β) := by
  rcases h with rfl | rfl
  · intro a ha
    simp [BC.LftVar.freeLifetimes, BC.LftVar.toFree?] at ha
  · exact Finset.Subset.refl _

theorem BC.LftCtx.endLft_cases (Γ : BC.LftCtx) (α : Option Lifetime) :
    Γ.endLft α = none ∨ Γ.endLft α = α := by
  unfold BC.LftCtx.endLft
  split
  · exact .inl rfl
  · exact .inr rfl

/-- What one `ReorgEnd` step keeps of `hidden_wf_end`: the hidden list up to a permutation, the
    lifetimes of the BC views of the named bindings and dead fold anchors. The contained fold
    anchors are kept only by the steps whose subtyped sequences keep them (`Env.ContainedStep`). -/
structure Env.HiddenEndStep (Ξ : BC.LftCtx) (Ω Ω' : Env) : Prop where
  perm : Ω'.hidden.Perm Ω.hidden
  anchorsPerm : Ω'.anchors.Perm Ω.anchors
  named : ∀ x v', (BC.Binder.named x, v') ∈ Ω'.bindings →
    ∃ v, (BC.Binder.named x, v) ∈ Ω.bindings ∧ v'.toBC.lifetimes ⊆ v.toBC.lifetimes
  anchors : (∀ b v, (b, v) ∈ Ω.bindings → v.AnchorsDead Ξ) →
    (∀ b v, (b, v) ∈ Ω.bindings → v.AnchorsContained Ξ) →
    ∀ b v, (b, v) ∈ Ω'.bindings → v.AnchorsDead Ξ
  upEq : Ω'.upConstraints = Ω.upConstraints

/-- A step keeps the contained fold anchors in `Ξ`. -/
def Env.ContainedStep (Ξ : BC.LftCtx) (Ω Ω' : Env) : Prop :=
  (∀ b v, (b, v) ∈ Ω.bindings → v.AnchorsDead Ξ) →
    (∀ b v, (b, v) ∈ Ω.bindings → v.AnchorsContained Ξ) →
    ∀ b v, (b, v) ∈ Ω'.bindings → v.AnchorsContained Ξ

/-- A step writing one value in place. -/
theorem Env.HiddenEndStep.single {Ξ : BC.LftCtx} {Ω Ω' : Env} {π : Path} {old new : Value}
    (hr : EnvRead Ω π old) (hw : EnvWrite Ω π new Ω')
    (hh : new.hidden = old.hidden) (ha : new.anchorList.Perm old.anchorList)
    (hsub : new.toBC.lifetimes ⊆ old.toBC.lifetimes)
    (hnd : ∀ α : Option Lifetime, old.AnchorsDead (Ξ.killOpt α) → new.AnchorsDead (Ξ.killOpt α)) :
    Env.HiddenEndStep Ξ Ω Ω' where
  perm := by
    have h := hw.hidden_perm hr
    rw [hh] at h
    exact (List.perm_append_right_iff _).mp h
  anchorsPerm :=
    (List.perm_append_right_iff _).mp ((hw.anchors_perm hr).trans (ha.append_left _))
  named := hw.namedToBC_mono hr hsub
  anchors := fun hall _ => hw.anchorsDead (by
    by_cases hb : PathElem.bot ∈ π.projs
    · exact .inl hb
    · exact .inr (hnd none (hr.anchorsDead_of_not_bot hb hall))) hall
  upEq := by
    cases hw with
    | base _ _ hΩ => subst hΩ; rfl

/-- A step writing one value in place keeps the contained fold anchors when the written value
    does. -/
theorem Env.ContainedStep.single {Ξ : BC.LftCtx} {Ω Ω' : Env} {π : Path} {old new : Value}
    (hr : EnvRead Ω π old) (hw : EnvWrite Ω π new Ω')
    (hnd : ∀ α : Option Lifetime, old.AnchorsDead (Ξ.killOpt α) → new.AnchorsDead (Ξ.killOpt α))
    (hnc : old.AnchorsContained Ξ → new.AnchorsContained Ξ) :
    Env.ContainedStep Ξ Ω Ω' := fun _ hallC =>
  hw.anchorsContained hr (hnc (hr.anchorsContained hallC)) hnd hallC

/-- A step writing two values, the second one possibly carrying the content dropped by the
    first. -/
theorem Env.HiddenEndStep.double {Ξ : BC.LftCtx} {Ω Ω₁ Ω₂ : Env} {π₀ π₁ : Path}
    {old₀ new₀ old₁ new₁ : Value}
    (hr₀ : EnvRead Ω π₀ old₀) (hw₀ : EnvWrite Ω π₀ new₀ Ω₁)
    (hr₁ : EnvRead Ω₁ π₁ old₁) (hw₁ : EnvWrite Ω₁ π₁ new₁ Ω₂)
    (hh : (new₀.hidden ++ new₁.hidden).Perm (old₀.hidden ++ old₁.hidden))
    (ha : (new₀.anchorList ++ new₁.anchorList).Perm (old₀.anchorList ++ old₁.anchorList))
    (hsub₀ : new₀.toBC.lifetimes ⊆ old₀.toBC.lifetimes)
    (hsub₁ : new₁.toBC.lifetimes ⊆ old₁.toBC.lifetimes)
    (hnew₀ : (∀ b v, (b, v) ∈ Ω.bindings → v.AnchorsContained Ξ) →
      ∀ α : Option Lifetime, new₀.AnchorsDead (Ξ.killOpt α))
    (hnew₁ : (∀ b v, (b, v) ∈ Ω.bindings → v.AnchorsContained Ξ) →
      ∀ α : Option Lifetime, new₁.AnchorsDead (Ξ.killOpt α)) :
    Env.HiddenEndStep Ξ Ω Ω₂ where
  perm := by
    have e₀ := hw₀.hidden_perm hr₀
    have e₁ := hw₁.hidden_perm hr₁
    rw [List.perm_iff_count] at e₀ e₁ hh ⊢
    intro a
    have h₀ := e₀ a
    have h₁ := e₁ a
    have h₂ := hh a
    simp only [List.count_append] at h₀ h₁ h₂
    omega
  anchorsPerm := by
    have e₀ := hw₀.anchors_perm hr₀
    have e₁ := hw₁.anchors_perm hr₁
    rw [List.perm_iff_count] at e₀ e₁ ha ⊢
    intro a
    have h₀ := e₀ a
    have h₁ := e₁ a
    have h₂ := ha a
    simp only [List.count_append] at h₀ h₁ h₂
    omega
  named := by
    intro x v₂ hp
    obtain ⟨v₁, hp₁, hs₁⟩ := hw₁.namedToBC_mono hr₁ hsub₁ x v₂ hp
    obtain ⟨v, hp₀, hs₀⟩ := hw₀.namedToBC_mono hr₀ hsub₀ x v₁ hp₁
    exact ⟨v, hp₀, hs₁.trans hs₀⟩
  anchors := fun hall hallC => hw₁.anchorsDead (.inr (hnew₁ hallC none))
    (hw₀.anchorsDead (.inr (hnew₀ hallC none)) hall)
  upEq := by
    cases hw₀ with
    | base _ _ h₁ =>
        subst h₁
        cases hw₁ with
        | base _ _ h₂ => subst h₂; rfl

/-- A step writing two values keeps the contained fold anchors when both written values do. -/
theorem Env.ContainedStep.double {Ξ : BC.LftCtx} {Ω Ω₁ Ω₂ : Env} {π₀ π₁ : Path}
    {old₀ new₀ old₁ new₁ : Value}
    (hr₀ : EnvRead Ω π₀ old₀) (hw₀ : EnvWrite Ω π₀ new₀ Ω₁)
    (hr₁ : EnvRead Ω₁ π₁ old₁) (hw₁ : EnvWrite Ω₁ π₁ new₁ Ω₂)
    (hnew₀ : (∀ b v, (b, v) ∈ Ω.bindings → v.AnchorsContained Ξ) →
      new₀.AnchorsContained Ξ ∧ ∀ α : Option Lifetime, new₀.AnchorsDead (Ξ.killOpt α))
    (hnew₁ : (∀ b v, (b, v) ∈ Ω.bindings → v.AnchorsContained Ξ) →
      new₁.AnchorsContained Ξ ∧ ∀ α : Option Lifetime, new₁.AnchorsDead (Ξ.killOpt α)) :
    Env.ContainedStep Ξ Ω Ω₂ := fun _ hallC =>
  hw₁.anchorsContained hr₁ (hnew₁ hallC).1 (fun α _ => (hnew₁ hallC).2 α)
    (hw₀.anchorsContained hr₀ (hnew₀ hallC).1 (fun α _ => (hnew₀ hallC).2 α) hallC)

/-- The containers whose content a `ReorgEnd` step moves elsewhere: a mutable or pinned mutable
    borrow with a dead initial lifetime (`-Kill`), a cyclic mutable borrow
    (`ReorgEnd-CyclicMutableBorrow`), a reserved loan with a dead initial lifetime
    (`ReorgEnd-ReservedBorrow-Activate`) and a cyclic reserved loan
    (`ReorgEnd-CyclicReservedBorrow`). -/
def Value.MovedContainer (Ξ : BC.LftCtx) : Value → Prop
  | .mutBorrow _ α₀ _ _ _ _ => BC.LftDead Ξ (some α₀)
  | .pinnedMutBorrow _ α₀ _ _ _ _ _ => BC.LftDead Ξ (some α₀)
  | .cyclicMutBorrow .. => True
  | .resLoan _ _ α₀ _ _ _ _ _ _ _ _ => BC.LftDead Ξ (some α₀)
  | .cyclicResLoan .. => True
  | _ => False

/-- The content of a container moved by a step has dead fold anchors, wherever the container
    lies (`anchors_contained`, *Contained fold anchors*): `kill(Ξ, α₀)` is `Ξ` when `α₀` is
    dead in `Ξ`. -/
theorem Value.MovedContainer.anchorsDead {Ξ : BC.LftCtx} {c : Value} (hc : c.MovedContainer Ξ)
    (hcont : c.AnchorsContained Ξ) : c.AnchorsDead Ξ := by
  cases c with
  | mutBorrow ℓ α₀ α τ_p_0 τ_p v =>
      have h := hcont.1
      rwa [BC.LftCtx.kill_eq_of_dead hc] at h
  | pinnedMutBorrow ℓ α₀ β_c τ_p_0 τ_p τ_c v =>
      have h := hcont.1
      rwa [BC.LftCtx.kill_eq_of_dead hc] at h
  | resLoan res ℓ α₀ α τ_p v vis β₀ β τ_f τs =>
      have h := hcont.1
      rwa [BC.LftCtx.kill_eq_of_dead hc] at h
  | cyclicMutBorrow => exact hcont.1
  | cyclicResLoan => exact hcont.1
  | lit | var | tuple | mutLoan | deadMutBorrow | cyclicMutLoan | virtualMutLoan | fakeMutLoan
  | shrLoan | shrBorrow | deadShrBorrow | resBorrow | activatedResBorrow | cyclicResBorrow
  | activatedResLoan | box | adt | variants | bot | fnPtr | ifThenElse => exact hc.elim

/-- `lifetimes` of a BC mutable borrow whose lifetime is dropped and whose current view loses
    lifetimes. -/
theorem BC.Ty.lifetimes_mutBorrow_sub {α β : Option Lifetime} {τ_p τ_c τ'_c : BC.Ty}
    (hα : α = none ∨ α = β) (hc : τ'_c.lifetimes ⊆ τ_c.lifetimes) :
    (BC.Ty.mutBorrow (BC.LftVar.ofOpt α) τ_p τ'_c).lifetimes ⊆
      (BC.Ty.mutBorrow (BC.LftVar.ofOpt β) τ_p τ_c).lifetimes := by
  simp only [BC.Ty.lifetimes]
  exact Finset.union_subset_union
    (Finset.union_subset_union (BC.LftVar.freeLifetimes_ofOpt_sub hα) (Finset.Subset.refl _)) hc

/-- Inclusion of the lifetimes of two BC views that only differ by lifetimes dropped to `∅`. -/
macro "bcsub" : tactic => `(tactic| (
  simp (config := { failIfUnchanged := false }) only [Bool.false_eq_true, ↓reduceIte,
    Bool.and_true, Bool.and_false, Bool.true_and, Bool.false_and, Option.isSome_some,
    Option.isSome_none, Option.isNone_some, Option.isNone_none, Option.getD_some,
    Option.getD_none, Bool.not_true, Bool.not_false]
  first
  | exact fun _ h => h
  | ((try simp only [Value.toBC, BC.LftVar.monadLift_eq_ofOpt])
     first
     | exact Finset.Subset.refl _
     | (intro a ha
        simp (config := { failIfUnchanged := false }) only [Value.toBC, BC.Ty.lifetimes,
          BC.LftVar.monadLift_eq_ofOpt, Finset.mem_union, BC.LftVar.freeLifetimes,
          BC.LftVar.ofOpt_none, BC.LftVar.ofOpt_some, BC.LftVar.toFree?, Option.toList,
          List.toFinset_nil, List.toFinset_cons, Finset.notMem_empty, Finset.mem_insert, or_false,
          false_or] at ha ⊢
        first | tauto | aesop))))

/-- The hidden lists, the lifetimes of the named BC views and the dead fold
    anchors across an enlargement of the stored cyclic sets. -/
theorem Env.HiddenEndStep.of_cyclicSetsEq {Ξ : BC.LftCtx} {Ω Ω' : Env}
    (h : Env.CyclicSetsEq Ω Ω') : Env.HiddenEndStep Ξ Ω Ω' where
  perm := by rw [h.hidden]
  anchorsPerm := by rw [Env.anchors, Env.anchors, h.folds]
  named := by
    intro x v' hp
    obtain ⟨v, hv, he⟩ := h.mem_bindings hp
    refine ⟨v, hv, ?_⟩
    rw [← Value.toBC_eraseCyclicSets v', he, Value.toBC_eraseCyclicSets]
  anchors := by
    intro hall _ b v' hp
    obtain ⟨v, hv, he⟩ := h.mem_bindings hp
    rw [← Value.anchorsDead_eraseCyclicSets, he, Value.anchorsDead_eraseCyclicSets]
    exact hall _ _ hv
  upEq := h.upConstraints

/-- An enlargement of the stored cyclic sets keeps the contained fold anchors. -/
theorem Env.ContainedStep.of_cyclicSetsEq {Ξ : BC.LftCtx} {Ω Ω' : Env}
    (h : Env.CyclicSetsEq Ω Ω') : Env.ContainedStep Ξ Ω Ω' := by
  intro _ hallC b v' hp
  obtain ⟨v, hv, he⟩ := h.mem_bindings hp
  rw [← Value.anchorsContained_eraseCyclicSets, he, Value.anchorsContained_eraseCyclicSets]
  exact hallC _ _ hv

/-- The content moved by a give-back keeps, through its subtyped sequence, dead fold anchors in
    every `kill(Ξ, α^?)` and its contained fold anchors. -/
theorem Value.MovedContainer.sequence {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ Ξ : BC.LftCtx}
    {Α : BC.LftSet} {Λ : Finset LoanId} {v_c v_f : Value} {τs : List BC.Ty}
    (hseq : subtypedValSequence D Δ Γ Α Λ v_c τs v_f)
    (hkeep : v_c.ACKept v_f) (h : v_c.AnchorsDead Ξ ∧ v_c.AnchorsContained Ξ) :
    v_f.AnchorsContained Ξ ∧ ∀ α : Option Lifetime, v_f.AnchorsDead (Ξ.killOpt α) :=
  ⟨(hkeep h.1).2 h.2, fun α => (hseq.anchors h.1).kill α⟩

/-- A give-back (`ReorgEnd-MutableBorrow-Kill`, `-PinnedMutableBorrow-Kill`,
    `ReorgEnd-CyclicMutableBorrow`, …) keeps the contained fold anchors when its subtyped sequence
    keeps them: the container `c` at `π_b` becomes `new_b`, and the content `v_c` of `c`, restored
    to `v_f`, is written as `new_l` at `π_l`. -/
theorem Env.ContainedStep.giveBack {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ Ξ : BC.LftCtx}
    {Α : BC.LftSet} {Λ : Finset LoanId} {τs : List BC.Ty} {Ω Ω₁ Ω₂ : Env} {π_b π_l : Path}
    {c new_b old_l new_l v_c v_f : Value}
    (hb : EnvRead Ω π_b c) (hw₀ : EnvWrite Ω π_b new_b Ω₁)
    (hnb : new_b.AnchorsContained Ξ ∧ ∀ α : Option Lifetime, new_b.AnchorsDead (Ξ.killOpt α))
    (hl : EnvRead Ω₁ π_l old_l) (hw₁ : EnvWrite Ω₁ π_l new_l Ω₂)
    (hmove : c.AnchorsContained Ξ → v_c.AnchorsDead Ξ ∧ v_c.AnchorsContained Ξ)
    (hseq : subtypedValSequence D Δ Γ Α Λ v_c τs v_f) (hkeep : v_c.ACKept v_f)
    (hnew : ∀ {Γa : BC.LftCtx}, (v_f.AnchorsDead Γa → new_l.AnchorsDead Γa) ∧
      (v_f.AnchorsContained Γa → new_l.AnchorsContained Γa)) :
    Env.ContainedStep Ξ Ω Ω₂ :=
  .double hb hw₀ hl hw₁ (fun _ => hnb) fun hallC =>
    have h := Value.MovedContainer.sequence hseq hkeep (hmove (hb.anchorsContained hallC))
    ⟨hnew.2 h.1, fun α => hnew.1 (h.2 α)⟩

/-- `ReorgEnd-VirtualMutableLoan` keeps the contained fold anchors when its subtyped sequence
    keeps them: the content of the virtual loan has dead fold anchors in `kill(Ξ, α₀) = Ξ`
    (`anchors_contained`, *Contained fold anchors*). -/
theorem Env.ContainedStep.virtualMutLoan {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ Ξ : BC.LftCtx}
    {Α : BC.LftSet} {Λ : Finset LoanId} {τs τs' : List BC.Ty} {Ω Ω' : Env} {π : Path}
    {α₀ α : Lifetime} {α' : Option Lifetime} {v v_f : Value} {τ_f : BC.Ty}
    (hr : EnvRead Ω π (.virtualMutLoan α₀ α v τ_f τs)) (hα₀ : BC.LftDead Ξ (some α₀))
    (hseq : subtypedValSequence D Δ Γ Α Λ v τs' v_f) (hkeep : v.ACKept v_f)
    (hw : EnvWrite Ω π (.fakeMutLoan α' v_f) Ω') : Env.ContainedStep Ξ Ω Ω' :=
  .single hr hw (fun _ h => hseq.anchors h) fun h => by
    have hd := h.1
    rw [BC.LftCtx.kill_eq_of_dead hα₀] at hd
    exact (hkeep hd).2 h.2

/-- `ReorgEnd-MutableBorrow-Cyclic` and `ReorgEnd-PinnedMutableBorrow-Cyclic` keep the contained
    fold anchors: the content `v` of the dead borrow `c`, its loan turned into a cyclic one, is
    written as the content `v'` of the cyclic borrow. -/
theorem Env.ContainedStep.cyclicBorrow {Ξ : BC.LftCtx} {Ω Ω' : Env} {π_b : Path}
    {P_l : PathElems} {vis : Bool} {ℓ : LoanId} {α₀ α_l : Lifetime} {α'_l : Option Lifetime}
    {τ_p_0 τ_p τ_c_0 τ_c τ_f : BC.Ty} {τs : List BC.Ty} {c v v' : Value}
    (hb : EnvRead Ω π_b c)
    (hw : EnvWrite Ω π_b (.cyclicMutBorrow ℓ ∅ none τ_p_0 τ_p τ_c_0 τ_c v') Ω')
    (hri : Read v P_l (.mutLoan vis ℓ α₀ α_l τ_f τs))
    (hwi : Write v P_l (.cyclicMutLoan vis ℓ ∅ α'_l τ_f τs) v')
    (hnd : ∀ α : Option Lifetime, c.AnchorsDead (Ξ.killOpt α) → v.AnchorsDead (Ξ.killOpt α))
    (hmove : c.AnchorsContained Ξ → v.AnchorsDead Ξ ∧ v.AnchorsContained Ξ) :
    Env.ContainedStep Ξ Ω Ω' :=
  .single hb hw (fun α h => hwi.anchorsDead trivial (hnd α h)) fun h =>
    ⟨hwi.anchorsDead trivial (hmove h).1,
      hwi.anchorsContained hri trivial (fun _ _ => trivial) (hmove h).2⟩

/-- **Every `ReorgEnd` step keeps the hidden list up to a permutation, adds no lifetime to the
    BC view of a named binding, and keeps the fold anchors dead and contained, in every context
    `K` with the live lifetimes of the step's context `Ξ`.** -/
theorem DirectReorgEnd.hiddenEndStep {D : BC.DeclCtx} {Δ : TyVarCtx} {Ξ K : BC.LftCtx}
    {Ω Ω' : Env} (hK : ∀ x, x ∈ K.live ↔ x ∈ Ξ.live) (hstep : DirectReorgEnd D Δ Ξ Ω Ω') :
    Env.HiddenEndStep K Ω Ω' := by
  have hdK : ∀ {a : Option Lifetime}, BC.LftDead Ξ a → BC.LftDead K a := fun h => by
    cases h with
    | dead hdeq hn => cases hdeq; exact .dead rfl fun hl => hn ((hK _).mp hl)
    | emptyDead hdeq => cases hdeq; exact .emptyDead rfl
  cases hstep with
  | deadMutBorrow hr hw =>
      cases ‹Option Value› with
      | none =>
          exact .single hr hw rfl (.refl _) (by bcsub) (fun _ _ => trivial)
      | some _ => exact .single hr hw rfl (.refl _) (by bcsub) (fun _ _ => trivial)
  | deadShrBorrow hr hw =>
      cases ‹Option Value› with
      | none =>
          exact .single hr hw rfl (.refl _) (by bcsub) (fun _ _ => trivial)
      | some _ => exact .single hr hw rfl (.refl _) (by bcsub) (fun _ _ => trivial)
  | shrBorrowKeep hr _ _ hw =>
      exact .single hr hw rfl (.refl _) (by bcsub) (fun _ _ => trivial)
  | shrBorrowKill hr _ hw =>
      exact .single hr hw rfl (.refl _) (by bcsub) (fun _ _ => trivial)
  | @shrLoan π vis ℓ α v hr _ hw =>
      exact .single hr hw rfl (.refl _) (by cases vis with | false | true => bcsub) (fun _ => id)
  | mutBorrowKeep hr _ _ hw => exact .single hr hw rfl (.refl _) (by bcsub) (fun _ => id)
  | pinnedMutBorrowReset hr _ hw => exact .single hr hw rfl (.refl _) (by bcsub) (fun _ => id)
  | @mutBorrowKill π_b π_l π_src vis_l ℓ α₀ α_l α α'_l τ_p_0 τ_p τ_f τs v_c v_f v_src Ω₁ Α_l
      P_src hb hl hdisj hα₀ hsplit hw₀ _ _ hseq hw₁ =>
      have hto := hseq.toBC_latest
      have hA := hseq.anchorList_eq
      simp only [Value.anchorList] at hA
      refine .double hb hw₀ ((hw₀.read_disjoint hdisj).mpr hl) hw₁ ?_ ?_
        (by bcsub) ?_
        (fun _ _ => trivial) (fun hallC => ?_)
      · cases vis_l with | false | true => simp [Value.hidden, hseq.hidden_eq]
      · cases vis_l with | false | true => simp [Value.anchorList, Value.folds, hA]
      · cases vis_l with
        | false | true =>
          simp only [Bool.false_eq_true, ↓reduceIte, Value.toBC, hto]
          rcases hsplit with ⟨-, rfl⟩ | ⟨-, rfl⟩
          · bcsub
          · bcsub
      · have hcont := hb.anchorsContained hallC
        have hd : v_c.AnchorsDead K :=
          Value.MovedContainer.anchorsDead (c := .mutBorrow ℓ α₀ α τ_p_0 τ_p v_c) (hdK hα₀) hcont
        have h : ∀ α : Option Lifetime, v_f.AnchorsDead (K.killOpt α) :=
          fun α => (hseq.anchors hd).kill α
        cases vis_l with | false | true => exact h
  | @virtualMutLoan π_l π_src α₀ α α' v v_f v_src τ_f τs Α_l P_src hr hα₀ hsplit _ _ hseq hw =>
      have hto := hseq.toBC_latest
      have hA := hseq.anchorList_eq
      simp only [Value.anchorList] at hA
      refine .single hr hw (by simp [Value.hidden, hseq.hidden_eq])
        (by simp [Value.anchorList, Value.folds, hA]) ?_
        (fun _ h => hseq.anchors h)
      simp only [Value.toBC, hto]
      rcases hsplit with ⟨-, rfl⟩ | ⟨-, rfl⟩
      · bcsub
      · bcsub
  | fakeMutLoan hr _ hw => exact .single hr hw rfl (.refl _) (by bcsub) (fun _ => id)
  | cyclicMutBorrowKeep hr hw => exact .single hr hw rfl (.refl _) (by bcsub) (fun _ => id)
  | @cyclicMutLoan π vis ℓ Α_c α τ_f τs hr _ hw =>
      exact .single hr hw rfl (.refl _) (by cases vis with | false | true => bcsub)
        (fun _ _ => trivial)
  | @mutBorrowCyclic π_b π_l vis_l ℓ Α_c α₀ α_l α α'_l τ_p_0 τ_p τ_f τs v_c v'_c hb hl hα₀
      hsplit hwi hw =>
      have hri : Read v_c π_l (.mutLoan vis_l ℓ α₀ α_l τ_f τs) := hb.child_read rfl hl
      have hh : v'_c.hidden = v_c.hidden :=
        hwi.hidden_eq fun r hr => by rw [Read.det hr hri]; rfl
      have ha : v'_c.anchorList.Perm v_c.anchorList :=
        hwi.anchorList_perm fun r hr => by rw [Read.det hr hri]; exact .refl _
      have hv : v'_c.toBC.lifetimes ⊆ v_c.toBC.lifetimes := hwi.toBC_lifetimes_mono hri (by
        cases vis_l with
        | false | true =>
          rcases hsplit with ⟨-, rfl⟩ | ⟨-, rfl⟩
          · bcsub
          · bcsub)
      exact .single hb hw hh ha (by
        simp only [Value.toBC, BC.LftVar.monadLift_eq_ofOpt]
        exact BC.Ty.lifetimes_mutBorrow_sub (.inl rfl) hv)
        (fun _ h => hwi.anchorsDead trivial h)
  | @pinnedMutBorrowKill π_b π_l π_src vis_l ℓ α₀ α_l β_c α'_l τ_p_0 τ_p τ_c τ_f τs v_c v_f v_src Ω₁
      Α_l P_src hb hl hdisj hα₀ hsplit hw₀ _ _ hseq hw₁ =>
      have hto := hseq.toBC_latest
      have hA := hseq.anchorList_eq
      simp only [Value.anchorList] at hA
      refine .double hb hw₀ ((hw₀.read_disjoint hdisj).mpr hl) hw₁ ?_ ?_ (by bcsub) ?_
        (fun _ _ => trivial) (fun hallC => ?_)
      · cases vis_l with | false | true => simp [Value.hidden, hseq.hidden_eq]
      · cases vis_l with | false | true => simp [Value.anchorList, Value.folds, hA]
      · cases vis_l with
        | false | true =>
          simp only [Bool.false_eq_true, ↓reduceIte, Value.toBC, hto]
          rcases hsplit with ⟨-, rfl⟩ | ⟨-, rfl⟩
          · bcsub
          · bcsub
      · have hcont := hb.anchorsContained hallC
        have hd : v_c.AnchorsDead K :=
          Value.MovedContainer.anchorsDead (c := .pinnedMutBorrow ℓ α₀ β_c τ_p_0 τ_p τ_c v_c) (hdK hα₀) hcont
        have h : ∀ α : Option Lifetime, v_f.AnchorsDead (K.killOpt α) :=
          fun α => (hseq.anchors hd).kill α
        cases vis_l with | false | true => exact h
  | @pinnedMutBorrowCyclic π_b π_l vis_l ℓ Α_c α₀ α_l β_c α'_l τ_p_0 τ_p τ_c τ_f τs v_c v'_c hb hl
      hα₀ hsplit hwi hw =>
      have hri : Read v_c π_l (.mutLoan vis_l ℓ α₀ α_l τ_f τs) := hb.child_read rfl hl
      have hh : v'_c.hidden = v_c.hidden :=
        hwi.hidden_eq fun r hr => by rw [Read.det hr hri]; rfl
      have ha : v'_c.anchorList.Perm v_c.anchorList :=
        hwi.anchorList_perm fun r hr => by rw [Read.det hr hri]; exact .refl _
      exact .single hb hw hh ha (by bcsub) (fun _ h => hwi.anchorsDead trivial h)
  | @cyclicMutBorrow π_b π_l π_src vis_l ℓ Α_c α_l β τ_p_0 τ_p τ_c_0 τ_c τ_f τs v_c v_f v_src Ω₁
      Α_l P_src hb hl hdisj hw₀ _ _ hseq hw₁ =>
      have hto := hseq.toBC_latest
      have hA := hseq.anchorList_eq
      simp only [Value.anchorList] at hA
      refine .double hb hw₀ ((hw₀.read_disjoint hdisj).mpr hl) hw₁ ?_ ?_
        (by bcsub) ?_
        (fun _ _ => trivial) (fun hallC => ?_)
      · cases vis_l with | false | true => simp [Value.hidden, hseq.hidden_eq]
      · cases vis_l with | false | true => simp [Value.anchorList, Value.folds, hA]
      · cases vis_l with
        | false | true =>
            simp only [Bool.false_eq_true, ↓reduceIte, Value.toBC, hto]
            bcsub
      · have hcont := hb.anchorsContained hallC
        have h : ∀ α : Option Lifetime, v_f.AnchorsDead (K.killOpt α) :=
          fun α => (hseq.anchors hcont.1).kill α
        cases vis_l with | false | true => exact h
  | @resBorrowKeep π res ℓ α₀ α β₀ β τ_p τ_f_0 τ_f τs hr _ _ hw =>
      exact .single hr hw rfl (.refl _) (by cases res with | false | true => bcsub)
        (fun _ _ => trivial)
  | @resBorrowActivate π_l π_b π_src res_l res_b vis vis' ℓ α₀ α_b β₀ β'_l α_l β_b β_l τ_p_l
      τ_f_l τ_p_b τ_f_b_0 τ_f_b τ_s_l τ_s_b v_c v_p v_b v'_b v_l v'_l v''_l v_src Ω₁ P_src Α_b
      hl hb hα₀ hdisj _ _ hseq hvb hv'b hβ' hvis' hvl hv'l hv''l hw₀ hw₁ =>
      subst hvb hv'b hβ' hvis' hvl hv'l hv''l
      have hto := hseq.toBC_latest
      have hA := hseq.anchorList_eq
      simp only [Value.anchorList] at hA
      refine .double hl hw₀ ((hw₀.read_disjoint hdisj).mpr hb) hw₁ ?_ ?_ ?_ ?_
        (fun _ => ?_) (fun hallC => ?_)
      · cases res_l with
        | false | true =>
          cases res_b with
          | false | true =>
            cases vis with
            | false | true =>
              cases β_l with | none | some => simp [Value.hidden, hseq.hidden_eq]
      · cases res_l with
        | false | true =>
          cases res_b with
          | false | true =>
            cases vis with
            | false | true =>
              cases β_l with | none | some => simp [Value.anchorList, Value.folds, hA]
      · cases res_l with
        | false | true => cases vis with | false | true => cases β_l with | none | some => bcsub
      · cases res_b with
        | false | true =>
            simp only [Bool.false_eq_true, ↓reduceIte, Value.toBC, hto]
            bcsub
      · cases res_l with
        | false | true =>
          cases vis with
          | false | true =>
            cases β_l with | none | some => simp [Value.AnchorsDead]
      · have hcont := hl.anchorsContained hallC
        have hd₀ : v_c.AnchorsDead K :=
          Value.MovedContainer.anchorsDead
            (c := .resLoan res_l ℓ α₀ α_l τ_p_l v_c vis β₀ β_l τ_f_l τ_s_l) (hdK hα₀) hcont
        have hd : ∀ α : Option Lifetime, v_p.AnchorsDead (K.killOpt α) :=
          fun α => (hseq.anchors hd₀).kill α
        cases res_b
        · exact hd
        · exact hd
  | @resBorrowCyclic π_l Pi_b res_l res_b vis vis' ℓ Α_c α₀ α_b β₀ β'_l α_l β_b β_l τ_p_l τ_f_l
      τ_p_b τ_f_b_0 τ_f_b τ_s_l τ_s_b v_c v'_c v_b v'_b v_l v'_l v''_l hl hrb hα₀ hvb hv'b hwi
      hβ' hvis' hvl hv'l hv''l hw =>
      subst hvb hv'b hβ' hvis' hvl hv'l hv''l
      have hh : v'_c.hidden = v_c.hidden :=
        hwi.hidden_eq fun r hr => by rw [Read.det hr hrb]; cases res_b with | false | true => rfl
      have ha : v'_c.anchorList.Perm v_c.anchorList :=
        hwi.anchorList_perm fun r hr => by rw [Read.det hr hrb]; cases res_b with | false | true => exact .refl _
      simp only [Value.anchorList] at ha
      have hv : v'_c.toBC.lifetimes ⊆ v_c.toBC.lifetimes :=
        hwi.toBC_lifetimes_mono hrb (by cases res_b with | false | true => bcsub)
      have hwd : ∀ {K : BC.LftCtx}, v_c.AnchorsDead K → v'_c.AnchorsDead K :=
        fun hc => hwi.anchorsDead (by cases res_b with | false | true => trivial) hc
      refine .single hl hw ?_ ?_ ?_ ?_
      · cases res_l with
        | false | true =>
            cases vis with | false | true => cases β_l with | none | some => simp [Value.hidden, hh]
      · cases res_l with
        | false | true =>
            cases vis with
            | false | true =>
                cases β_l with | none | some => simpa [Value.anchorList, Value.folds] using ha
      · cases res_l with
        | false =>
          cases vis with
          | false | true =>
            cases β_l with
            | none | some =>
              simp only [Value.toBC, BC.Ty.lifetimes, Bool.false_eq_true, ↓reduceIte,
                Bool.and_true, Bool.and_false, Option.isSome_some, Option.isSome_none,
                Option.isNone_some, Option.isNone_none, Option.getD_some, Option.getD_none]
              exact Finset.Subset.refl _
        | true =>
          cases vis with
          | false | true =>
            cases β_l with
            | none | some =>
              simp only [Value.toBC, BC.Ty.lifetimes, Bool.false_eq_true, ↓reduceIte,
                Bool.and_true, Bool.and_false, Option.isSome_some, Option.isSome_none,
                Option.isNone_some, Option.isNone_none, Option.getD_some, Option.getD_none]
              exact Finset.union_subset_union (Finset.union_subset_union
                (Finset.union_subset_union (Finset.Subset.refl _) hv) (Finset.Subset.refl _))
                (Finset.Subset.refl _)
      · intro _ hc
        have hc' : v'_c.AnchorsDead _ := hwd hc
        cases res_l with
        | false | true =>
            cases vis with
            | false | true => cases β_l with | none | some => simpa [Value.AnchorsDead] using hc'
  | @cyclicResBorrow π_l π_b π_src vis ℓ Α_c β₀ β β_b τ_f τ_b_0 τ_b τ_p τs τs' v_c v_p v_src Ω₁
      P_src Α_b hl hb hdisj _ _ hseq hw₀ hw₁ =>
      have hto := hseq.toBC_latest
      have hA := hseq.anchorList_eq
      simp only [Value.anchorList] at hA
      refine .double hl hw₀ ((hw₀.read_disjoint hdisj).mpr hb) hw₁ ?_ ?_ (by cases vis with | false | true => bcsub) ?_
        (fun _ _ => trivial) (fun hallC => ?_)
      · simp [Value.hidden, hseq.hidden_eq]
      · simp [Value.anchorList, Value.folds, hA]
      · simp only [Value.toBC, hto]
        bcsub
      · exact fun α => (hseq.anchors (hl.anchorsContained hallC).1).kill α
  | @cyclicResBorrowMutReturn π_l π_src Pi_b vis ℓ Α_c β₀ β_l β_b β'_l τ_f τ_b_0 τ_b τ_p τs τs'
      v_c v'_c v_p v_f v'_f v_src P_src Α_l hl hrb hβ₀ hwi hseq₁ _ _ hseq₂ hβ' hv'f hw =>
      subst hβ' hv'f
      have hto := hseq₂.toBC_latest
      have hh : v'_c.hidden = v_c.hidden :=
        hwi.hidden_eq fun r hr => by rw [Read.det hr hrb]; rfl
      have ha : v'_c.anchorList.Perm v_c.anchorList :=
        hwi.anchorList_perm fun r hr => by rw [Read.det hr hrb]; exact .refl _
      have hA₁ := hseq₁.anchorList_eq
      have hA₂ := hseq₂.anchorList_eq
      simp only [Value.anchorList] at ha hA₁ hA₂
      refine .single hl hw ?_ ?_ ?_ ?_
      · cases vis with | false | true => simp [Value.hidden, hseq₂.hidden_eq, hseq₁.hidden_eq, hh]
      · cases vis with | false | true => simpa [Value.anchorList, Value.folds, hA₁, hA₂] using ha
      · cases vis
        · simp only [Bool.false_eq_true, ↓reduceIte, Value.toBC, hto]
          exact Finset.Subset.refl _
        · simp only [↓reduceIte]
          rcases BC.LftCtx.endLft_cases Ξ (some β_l) with h | h
          · simp only [Value.toBC, hto, h]
            bcsub
          · simp only [Value.toBC, hto, h]
            bcsub
      · intro _ hc
        have hc' := hseq₂.anchors (hseq₁.anchors (hwi.anchorsDead trivial hc))
        cases vis with | false | true => simpa [Value.AnchorsDead] using hc'
  | cyclicResBorrowKeep hr _ _ hw =>
      exact .single hr hw rfl (.refl _) (by bcsub) (fun _ _ => trivial)
  | @activatedResBorrow π α α' β β' τ_p τ_f v_b hr hα hβ hw =>
      subst hα hβ
      refine .single hr hw rfl (.refl _) ?_ (fun _ => id)
      rcases BC.LftCtx.endLft_cases Ξ α with h | h
      · rw [h]
        rcases BC.LftCtx.endLft_cases Ξ β with h' | h'
        · rw [h']
          bcsub
        · rw [h']
          bcsub
      · rw [h]
        rcases BC.LftCtx.endLft_cases Ξ β with h' | h'
        · rw [h']
          bcsub
        · rw [h']
  | @resLoanKeep π res vis ℓ α₀ β₀ α β τ_p τ_f τs v_c hr _ _ hw =>
      exact .single hr hw rfl (.refl _) (by cases res with | false | true => cases vis with | false | true => bcsub) (fun _ => id)
  | @activatedResLoan π α α' β β' τ_p τ_c τ_f v_l hr hα hβ hw =>
      subst hα hβ
      refine .single hr hw rfl (.refl _) ?_ (fun _ => id)
      rcases BC.LftCtx.endLft_cases Ξ α with h | h
      · rw [h]
        rcases BC.LftCtx.endLft_cases Ξ β with h' | h'
        · rw [h']
          bcsub
        · rw [h']
          bcsub
      · rw [h]
        rcases BC.LftCtx.endLft_cases Ξ β with h' | h'
        · rw [h']
          bcsub
        · rw [h']
  | enlargeCyclicSets h => exact .of_cyclicSetsEq h.cyclicSetsEq

/-- Every `ReorgEnd` step keeps the hidden list up to a permutation. -/
theorem DirectReorgEnd.hidden_perm {D : BC.DeclCtx} {Δ : TyVarCtx} {Ξ : BC.LftCtx} {Ω Ω' : Env}
    (hstep : DirectReorgEnd D Δ Ξ Ω Ω') : Ω'.hidden.Perm Ω.hidden :=
  (DirectReorgEnd.hiddenEndStep (K := Ξ) (fun _ => Iff.rfl) hstep).perm

/-- A step keeping the hidden list up to a permutation and the contained fold anchors keeps
    `hidden_wf_end`. -/
theorem Env.HiddenEndStep.hiddenWfEnd {Γ : BC.LftCtx} {Alpha : Finset Lifetime} {Ω Ω' : Env}
    (h : Env.HiddenWfEnd Γ Alpha Ω)
    (hs : Env.HiddenEndStep (Env.hctx (Γ.kill Alpha) Ω) Ω Ω')
    (hc : Env.ContainedStep (Env.hctx (Γ.kill Alpha) Ω) Ω Ω') :
    (∀ a, a ∈ Ω'.hidden ↔ a ∈ Ω.hidden) ∧ Env.HiddenWfEnd Γ Alpha Ω' := by
  have hmem : ∀ a, a ∈ Ω'.hidden ↔ a ∈ Ω.hidden := fun _ => hs.perm.mem_iff
  obtain ⟨hnd, hdisj, hnamed, hanc, hcont⟩ := h
  have hset : Ω'.hidden.toFinset = Ω.hidden.toFinset := by
    ext a
    simp only [List.mem_toFinset, hmem]
  refine ⟨hmem, hs.perm.nodup_iff.mpr hnd, hset ▸ hdisj, ?_, ?_, ?_⟩
  · intro x v' hp
    obtain ⟨v, hv, hsub⟩ := hs.named x v' hp
    rw [hset]
    apply Finset.eq_empty_of_forall_notMem
    intro a ha
    obtain ⟨hah, hav⟩ := Finset.mem_inter.mp ha
    have h0 := hnamed x v hv
    exact Finset.notMem_empty a (h0 ▸ Finset.mem_inter.mpr ⟨hah, hsub hav⟩)
  · rw [Env.hctx_congr (fun _ => hs.perm.mem_iff) (fun _ => hs.anchorsPerm.mem_iff) hs.upEq]
    exact hs.anchors hanc hcont
  · rw [Env.hctx_congr (fun _ => hs.perm.mem_iff) (fun _ => hs.anchorsPerm.mem_iff) hs.upEq]
    exact hc hanc hcont

/-- **P5.** A step keeping the hidden lifetimes and the anchor pairs up to permutation keeps
    `Γ^Ω`. -/
theorem Env.HiddenEndStep.hctx_eq {Ξ Γ : BC.LftCtx} {Ω Ω' : Env} (hs : Env.HiddenEndStep Ξ Ω Ω') :
    Env.hctx Γ Ω' = Env.hctx Γ Ω :=
  Env.hctx_congr (fun _ => hs.perm.mem_iff) (fun _ => hs.anchorsPerm.mem_iff) hs.upEq

/-- A `HiddenEndStep` preserves `Env.UpWf`. -/
theorem Env.HiddenEndStep.upWf {Ξ Γ : BC.LftCtx} {Ω Ω' : Env} (hs : Env.HiddenEndStep Ξ Ω Ω')
    (h : Env.UpWf Γ Ω) : Env.UpWf Γ Ω' :=
  h.congr (by rw [hs.upEq]) (fun _ hx => hs.perm.mem_iff.mpr hx)
    (fun _ hp => hs.anchorsPerm.mem_iff.mp hp)
    (fun x v' hb _ hβ => let ⟨v, hv, hsub⟩ := hs.named x v' hb; ⟨x, v, hv, hsub hβ⟩)

/-- One `DirectReorgEnd` step preserves `Env.UpWf`. -/
theorem DirectReorgEnd.upWf {D : BC.DeclCtx} {Δ : TyVarCtx} {Ξ Γ : BC.LftCtx} {Ω Ω' : Env}
    (hstep : DirectReorgEnd D Δ Ξ Ω Ω') (h : Env.UpWf Γ Ω) : Env.UpWf Γ Ω' :=
  (DirectReorgEnd.hiddenEndStep (K := Ξ) (fun _ => Iff.rfl) hstep).upWf h

/-- One `DirectReorgEnd` step preserves `Env.UpWf Γ Ω ∧ ∀ c ∈ Ω.upConstraints, c.longer ∈ K.live`. -/
theorem DirectReorgEnd.upWfPair {D : BC.DeclCtx} {Δ : TyVarCtx} {Ξ Γ K : BC.LftCtx} {Ω Ω' : Env}
    (hstep : DirectReorgEnd D Δ Ξ Ω Ω')
    (h : Env.UpWf Γ Ω ∧ ∀ c ∈ Ω.upConstraints, c.longer ∈ K.live) :
    Env.UpWf Γ Ω' ∧ ∀ c ∈ Ω'.upConstraints, c.longer ∈ K.live :=
  have hs := DirectReorgEnd.hiddenEndStep (K := Ξ) (fun _ => Iff.rfl) hstep
  ⟨hs.upWf h.1, fun c hc => h.2 c (hs.upEq ▸ hc)⟩

/-- A `ReorgEnd` run preserves `Env.UpWf`. -/
theorem ReorgEnd.upWf {D : BC.DeclCtx} {Δ : TyVarCtx} {Ξ Γ : BC.LftCtx} {Ω Ω' : Env}
    (hstep : ReorgEnd D Δ Ξ Ω Ω') (h : Env.UpWf Γ Ω) : Env.UpWf Γ Ω' := by
  induction hstep with
  | refl => exact h
  | tail _ hlast ih => exact hlast.upWf ih

/-- A `ReorgEnd` run preserves `Env.UpWf Γ Ω ∧ ∀ c ∈ Ω.upConstraints, c.longer ∈ K.live`. -/
theorem ReorgEnd.upWfPair {D : BC.DeclCtx} {Δ : TyVarCtx} {Ξ Γ K : BC.LftCtx} {Ω Ω' : Env}
    (hstep : ReorgEnd D Δ Ξ Ω Ω')
    (h : Env.UpWf Γ Ω ∧ ∀ c ∈ Ω.upConstraints, c.longer ∈ K.live) :
    Env.UpWf Γ Ω' ∧ ∀ c ∈ Ω'.upConstraints, c.longer ∈ K.live := by
  induction hstep with
  | refl => exact h
  | tail _ hlast ih => exact hlast.upWfPair ih

/-- **P5 (`hidden` and `anchors` invariant along `jreorgend`).** The runtime steps of
    `Reorg-EndLifetimes` keep `Γ^Ω`, in every context `Ξ` and for every `Γ`. -/
theorem ReorgEnd.hctx_eq {D : BC.DeclCtx} {Δ : TyVarCtx} {Ξ Γ : BC.LftCtx} {Ω Ω' : Env}
    (hstep : ReorgEnd D Δ Ξ Ω Ω') : Env.hctx Γ Ω' = Env.hctx Γ Ω := by
  induction hstep with
  | refl => rfl
  | tail _ hlast ih =>
      exact (DirectReorgEnd.hiddenEndStep (K := Ξ) (fun _ => Iff.rfl) hlast).hctx_eq.trans ih

/-- `anchors_acyclic` (L10) is antitone in the anchor pairs: a sub-relation of an acyclic
    relation is acyclic. -/
theorem Env.AnchorsAcyclic.mono {Ω Ω' : Env} (h : Ω.AnchorsAcyclic)
    (hsub : ∀ p ∈ Ω'.anchors, p ∈ Ω.anchors) : Ω'.AnchorsAcyclic :=
  by
  have key : ∀ {a b : Lifetime}, Relation.TransGen (fun a b => (a, b) ∈ Ω'.anchors) a b →
      Relation.TransGen (fun a b => (a, b) ∈ Ω.anchors) a b := by
    intro a b hc
    induction hc with
    | single hab => exact .single (hsub _ hab)
    | tail _ hab ih => exact .tail ih (hsub _ hab)
  exact fun ζ hc => h ζ (key hc)

/-- `Env.AnchorsAcyclic.mono` at the alias, which is reducible to the real body. -/
theorem Env.AnchorsAcyclicW.mono {Ω Ω' : Env} (h : Env.AnchorsAcyclicW Ω)
    (hsub : ∀ p ∈ Ω'.anchors, p ∈ Ω.anchors) : Env.AnchorsAcyclicW Ω' :=
  .ofReal (Env.AnchorsAcyclic.mono h.real hsub)

/-- **L10 along `jreorgend`.** The runtime steps of `Reorg-EndLifetimes` keep the anchor pairs
    (up to permutation), hence `anchors_acyclic`. -/
theorem ReorgEnd.anchorsAcyclicW {D : BC.DeclCtx} {Δ : TyVarCtx} {Ξ : BC.LftCtx} {Ω Ω' : Env}
    (hstep : ReorgEnd D Δ Ξ Ω Ω') (h : Env.AnchorsAcyclicW Ω) : Env.AnchorsAcyclicW Ω' := by
  induction hstep with
  | refl => exact h
  | tail _ hlast ih =>
      exact ih.mono fun p hp =>
        ((DirectReorgEnd.hiddenEndStep (K := Ξ) (fun _ => Iff.rfl) hlast).anchorsPerm.mem_iff).mp hp

/-- **L10 along one `jreorgend` step.** -/
theorem DirectReorgEnd.anchorsAcyclicW {D : BC.DeclCtx} {Δ : TyVarCtx} {Ξ : BC.LftCtx}
    {Ω Ω' : Env} (hstep : DirectReorgEnd D Δ Ξ Ω Ω') (h : Env.AnchorsAcyclicW Ω) :
    Env.AnchorsAcyclicW Ω' :=
  ReorgEnd.anchorsAcyclicW (.single hstep) h

/-- An environment without hidden lifetimes has no anchor pair. -/
theorem Env.anchors_eq_nil_of_hidden {Ω : Env} (h : Ω.hidden = []) : Ω.anchors = [] := by
  rw [Env.anchors_eq_flatMap, List.flatMap_eq_nil_iff]
  intro p hp
  exact Value.anchorList_eq_nil_of_hidden (List.eq_nil_iff_forall_not_mem.mpr fun a ha => by
    have := Env.hidden_of_mem_bindings hp ha
    rw [h] at this
    exact List.not_mem_nil this)

/-- `anchors_acyclic` (L10) of an environment without anchor pairs. -/
theorem Env.AnchorsAcyclic.of_anchors_nil {Ω : Env} (h : Ω.anchors = []) : Ω.AnchorsAcyclic := by
  intro ζ hc
  cases hc with
  | single hab => simp [h] at hab
  | tail _ hab => simp [h] at hab

/-- L10 at the alias for an environment without hidden lifetimes (body-independent proof). -/
theorem Env.AnchorsAcyclicW.of_hidden_nil {Ω : Env} (h : Ω.hidden = []) :
    Env.AnchorsAcyclicW Ω :=
  .ofReal (Env.AnchorsAcyclic.of_anchors_nil (Env.anchors_eq_nil_of_hidden h))

/-- `hidden_pinned` conjunct 2 (L7.2) for an environment without hidden lifetimes: vacuous. -/
theorem Env.HiddenPinned2.of_hidden_nil {Γ : BC.LftCtx} {Ω : Env} (h : Ω.hidden = []) :
    Env.HiddenPinned2 Γ Ω := by
  intro _ _ _ _ _ _ _ _ _ hhid
  rw [h] at hhid
  exact absurd hhid List.not_mem_nil

/-- L7.2 at the alias for an environment without hidden lifetimes (body-independent proof). -/
theorem Env.HiddenPinned2W.of_hidden_nil {Γ : BC.LftCtx} {Ω : Env} (h : Ω.hidden = []) :
    Env.HiddenPinned2W Γ Ω :=
  .ofReal (Env.HiddenPinned2.of_hidden_nil h)

/-- L10 at the alias across an update keeping the anchor pairs as a set. -/
theorem Env.AnchorsAcyclicW.of_anchors_iff {Ω Ω' : Env} (h : Env.AnchorsAcyclicW Ω)
    (hanc : ∀ p, p ∈ Ω'.anchors ↔ p ∈ Ω.anchors) : Env.AnchorsAcyclicW Ω' :=
  h.mono fun p hp => (hanc p).mp hp

end BorrowCheck.LLBCA

end
