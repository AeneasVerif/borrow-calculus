module

public import BorrowCheck.LLBCA.Proofs.Sim.Reorg.EndLifetimes.Core.Basic
public import BorrowCheck.LLBCA.Proofs.Sim.Environment.HiddenTransport
public import BorrowCheck.LLBCA.Proofs.Sim.Environment.CyclicSetsEq
public import BorrowCheck.LLBCA.Proofs.Sim.Environment.EnlargePreserve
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
  all_goals
    intros
    subst_vars
    simp_all only [Value.hidden]

/-- A subtyped-value sequence keeps the hidden list. -/
theorem subtypedValSequence.hidden_eq {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : BC.LftCtx}
    {Α : BC.LftSet} : ∀ {Λ : Finset LoanId} {v : Value} {τs : List BC.Value} {v_f : Value},
    subtypedValSequence D Δ Γ Α Λ v τs v_f → v_f.hidden = v.hidden
  | _, _, [], _, h => h ▸ rfl
  | _, _, _ :: _, _, ⟨_, hs, _, _, hrest⟩ =>
      (subtypedValSequence.hidden_eq hrest).trans hs.hidden_eq

/-- The end of a subtyped-value sequence converts to the latest view of the sequence. -/
theorem subtypedValSequence.toBC_latest {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : BC.LftCtx}
    {Α : BC.LftSet} : ∀ {Λ : Finset LoanId} {v : Value} {τ : BC.Value} {τs : List BC.Value}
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

/-- A write below a bottom keeps the fold anchors dead: a bottom's content is not checked. -/
theorem Write.anchorsDead_of_bot {Γ : BC.LftCtx} {w w' nt : Value} {P : PathElems}
    (h : Write w P nt w') (hP : PathElem.bot ∈ P) : w.AnchorsDead Γ → w'.AnchorsDead Γ := by
  induction h with
  | base hP' _ => subst hP'; simp at hP
  | bot hv _ hout _ _ => subst hv hout; intro; trivial
  | var hv hP' hout _ ih | derefBox hv hP' hout _ ih | derefMutBorrow hv hP' hout _ ih
  | pinnedMutBorrow hv hP' hout _ ih | cyclicMutBorrow hv hP' hout _ ih
  | virtualMutLoan hv hP' hout _ ih | fakeMutLoan hv hP' hout _ ih | shrLoan hv hP' hout _ ih
  | activatedResBorrow hv hP' hout _ ih | resLoan hv hP' hout _ ih
  | activatedResLoan hv hP' hout _ ih | cyclicResLoan hv hP' hout _ ih
  | ifThenElse hv hP' hout _ ih =>
      subst hv hP' hout
      exact ih (by simpa using hP)
  | fieldTuple hv hl hP' hout _ ih =>
      subst hv hP' hout
      intro ha
      obtain ⟨hi, hget⟩ := List.getElem?_eq_some_iff.mp hl
      exact Values.AnchorsDead.set ha
        (ih (by simpa using hP) (hget ▸ Values.AnchorsDead.get ha _ hi))
  | fieldAdt hv hl hP' hout _ ih =>
      subst hv hP' hout
      rintro ⟨hζ, ha⟩
      obtain ⟨hi, hget⟩ := List.getElem?_eq_some_iff.mp hl
      exact ⟨hζ, Values.AnchorsDead.set ha
        (ih (by simpa using hP) (hget ▸ Values.AnchorsDead.get ha _ hi))⟩

/-- An environment write keeps every binding's fold anchors dead when it writes below a bottom
    or writes a value whose fold anchors are dead. -/
theorem EnvWrite.anchorsDead {Γ : BC.LftCtx} {Ω Ω' : Env} {π : Path} {new : Value}
    (hw : EnvWrite Ω π new Ω')
    (hnew : PathElem.bot ∈ π.projs ∨ new.AnchorsDead Γ)
    (hall : ∀ b v, (b, v) ∈ Ω.bindings → v.AnchorsDead Γ) :
    ∀ b v, (b, v) ∈ Ω'.bindings → v.AnchorsDead Γ := by
  cases hw with
  | @base root out hl hwv hΩ =>
      subst hΩ
      obtain ⟨⟨b₀, r⟩, hget, hv⟩ := Option.map_eq_some_iff.mp hl
      simp only at hv
      subst hv
      intro b v hp
      rw [Env.bindings_update _ _ _ hget] at hp
      rcases List.mem_or_eq_of_mem_set hp with hp | heq
      · exact hall b v hp
      · simp only [Prod.mk.injEq] at heq
        obtain ⟨rfl, rfl⟩ := heq
        have hroot := hall _ _ (List.mem_of_getElem? hget)
        rcases hnew with hbot | hnew
        · exact hwv.anchorsDead_of_bot hbot hroot
        · exact hwv.anchorsDead hnew hroot

mutual
theorem Value.anchorsDead_eraseCyclicSets {Γ : BC.LftCtx} :
    ∀ (v : Value), v.eraseCyclicSets.AnchorsDead Γ = v.AnchorsDead Γ
  | .var _ v => by
      simp only [Value.eraseCyclicSets, Value.AnchorsDead, Value.anchorsDead_eraseCyclicSets v]
  | .tuple vs => by
      simp only [Value.eraseCyclicSets, Value.AnchorsDead, Values.anchorsDead_eraseCyclicSets vs]
  | .mutBorrow _ _ _ _ _ v => by
      simp only [Value.eraseCyclicSets, Value.AnchorsDead, Value.anchorsDead_eraseCyclicSets v]
  | .pinnedMutBorrow _ _ _ _ _ v => by
      simp only [Value.eraseCyclicSets, Value.AnchorsDead, Value.anchorsDead_eraseCyclicSets v]
  | .cyclicMutBorrow _ _ _ _ _ _ _ v => by
      simp only [Value.eraseCyclicSets, Value.AnchorsDead, Value.anchorsDead_eraseCyclicSets v]
  | .virtualMutLoan _ _ v _ _ => by
      simp only [Value.eraseCyclicSets, Value.AnchorsDead, Value.anchorsDead_eraseCyclicSets v]
  | .fakeMutLoan _ v => by
      simp only [Value.eraseCyclicSets, Value.AnchorsDead, Value.anchorsDead_eraseCyclicSets v]
  | .shrLoan _ _ _ v => by
      simp only [Value.eraseCyclicSets, Value.AnchorsDead, Value.anchorsDead_eraseCyclicSets v]
  | .activatedResBorrow _ _ _ _ v => by
      simp only [Value.eraseCyclicSets, Value.AnchorsDead, Value.anchorsDead_eraseCyclicSets v]
  | .resLoan _ _ _ _ _ v _ _ _ _ _ => by
      simp only [Value.eraseCyclicSets, Value.AnchorsDead, Value.anchorsDead_eraseCyclicSets v]
  | .activatedResLoan _ _ _ _ _ v => by
      simp only [Value.eraseCyclicSets, Value.AnchorsDead, Value.anchorsDead_eraseCyclicSets v]
  | .cyclicResLoan _ _ _ _ _ _ _ v => by
      simp only [Value.eraseCyclicSets, Value.AnchorsDead, Value.anchorsDead_eraseCyclicSets v]
  | .box v => by
      simp only [Value.eraseCyclicSets, Value.AnchorsDead, Value.anchorsDead_eraseCyclicSets v]
  | .ifThenElse _ _ v _ _ => by
      simp only [Value.eraseCyclicSets, Value.AnchorsDead, Value.anchorsDead_eraseCyclicSets v]
  | .adt _ _ _ _ _ vs _ _ _ => by
      simp only [Value.eraseCyclicSets, Value.AnchorsDead, Values.anchorsDead_eraseCyclicSets vs]
  | .bot (some v) _ => by simp only [Value.eraseCyclicSets, Value.AnchorsDead]
  | .cyclicMutLoan .. | .cyclicResBorrow .. | .bot none _ | .lit .. | .mutLoan .. | .shrBorrow ..
  | .deadMutBorrow .. | .deadShrBorrow .. | .resBorrow .. | .fnPtr .. => by
      simp only [Value.eraseCyclicSets, Value.AnchorsDead]

theorem Values.anchorsDead_eraseCyclicSets {Γ : BC.LftCtx} :
    ∀ (vs : List Value),
      Values.AnchorsDead Γ (Values.eraseCyclicSets vs) = Values.AnchorsDead Γ vs
  | [] => rfl
  | v :: vs => by
      simp only [Values.eraseCyclicSets, Values.AnchorsDead, Value.anchorsDead_eraseCyclicSets v,
        Values.anchorsDead_eraseCyclicSets vs]
end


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
    lifetimes of the BC views of the named bindings, and dead fold anchors. -/
structure Env.HiddenEndStep (Ξ : BC.LftCtx) (Ω Ω' : Env) : Prop where
  perm : Ω'.hidden.Perm Ω.hidden
  named : ∀ x v', (BC.Binder.named x, v') ∈ Ω'.bindings →
    ∃ v, (BC.Binder.named x, v) ∈ Ω.bindings ∧ v'.toBC.lifetimes ⊆ v.toBC.lifetimes
  anchors : (∀ b v, (b, v) ∈ Ω.bindings → v.AnchorsDead Ξ) →
    ∀ b v, (b, v) ∈ Ω'.bindings → v.AnchorsDead Ξ

/-- A step writing one value in place. -/
theorem Env.HiddenEndStep.single {Ξ : BC.LftCtx} {Ω Ω' : Env} {π : Path} {old new : Value}
    (hr : EnvRead Ω π old) (hw : EnvWrite Ω π new Ω')
    (hh : new.hidden = old.hidden) (hsub : new.toBC.lifetimes ⊆ old.toBC.lifetimes)
    (hanc : old.AnchorsDead Ξ → new.AnchorsDead Ξ) : Env.HiddenEndStep Ξ Ω Ω' where
  perm := by
    have h := hw.hidden_perm hr
    rw [hh] at h
    exact (List.perm_append_right_iff _).mp h
  named := hw.namedToBC_mono hr hsub
  anchors := fun hall => hw.anchorsDead (by
    by_cases hb : PathElem.bot ∈ π.projs
    · exact .inl hb
    · exact .inr (hanc (hr.anchorsDead_of_not_bot hb hall))) hall

/-- A step writing two values, the second one possibly carrying the content dropped by the
    first. -/
theorem Env.HiddenEndStep.double {Ξ : BC.LftCtx} {Ω Ω₁ Ω₂ : Env} {π₀ π₁ : Path}
    {old₀ new₀ old₁ new₁ : Value}
    (hr₀ : EnvRead Ω π₀ old₀) (hw₀ : EnvWrite Ω π₀ new₀ Ω₁)
    (hr₁ : EnvRead Ω₁ π₁ old₁) (hw₁ : EnvWrite Ω₁ π₁ new₁ Ω₂)
    (hh : (new₀.hidden ++ new₁.hidden).Perm (old₀.hidden ++ old₁.hidden))
    (hsub₀ : new₀.toBC.lifetimes ⊆ old₀.toBC.lifetimes)
    (hsub₁ : new₁.toBC.lifetimes ⊆ old₁.toBC.lifetimes)
    (hanc₀ : (∀ b v, (b, v) ∈ Ω.bindings → v.AnchorsDead Ξ) →
      PathElem.bot ∈ π₀.projs ∨ new₀.AnchorsDead Ξ)
    (hanc₁ : (∀ b v, (b, v) ∈ Ω.bindings → v.AnchorsDead Ξ) →
      PathElem.bot ∈ π₁.projs ∨ new₁.AnchorsDead Ξ) : Env.HiddenEndStep Ξ Ω Ω₂ where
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
  named := by
    intro x v₂ hp
    obtain ⟨v₁, hp₁, hs₁⟩ := hw₁.namedToBC_mono hr₁ hsub₁ x v₂ hp
    obtain ⟨v, hp₀, hs₀⟩ := hw₀.namedToBC_mono hr₀ hsub₀ x v₁ hp₁
    exact ⟨v, hp₀, hs₁.trans hs₀⟩
  anchors := fun hall => hw₁.anchorsDead (hanc₁ hall) (hw₀.anchorsDead (hanc₀ hall) hall)

/-- The containers whose content a `ReorgEnd` step moves elsewhere: a mutable or pinned mutable
    borrow with a dead initial lifetime (`-Kill`), a cyclic mutable borrow
    (`ReorgEnd-CyclicMutableBorrow`), a reserved loan with a dead initial lifetime
    (`ReorgEnd-ReservedBorrow-Activate`) and a cyclic reserved loan
    (`ReorgEnd-CyclicReservedBorrow`). -/
def Value.MovedContainer (Ξ : BC.LftCtx) : Value → Prop
  | .mutBorrow _ α₀ _ _ _ _ => BC.LftDead Ξ (some α₀)
  | .pinnedMutBorrow _ α₀ _ _ _ _ => BC.LftDead Ξ (some α₀)
  | .cyclicMutBorrow .. => True
  | .resLoan _ _ α₀ _ _ _ _ _ _ _ _ => BC.LftDead Ξ (some α₀)
  | .cyclicResLoan .. => True
  | _ => False

/-- TODO(selfref): a give-back may move the content of a container below a bottom to a position
    that is not below one (`doc/Proofs/llbca.typ`, § Self-referential values, *During lifetime
    ending*: "a give-back may expose the content of a bottom"). `anchors_dead` does not look
    inside bottoms, so the fold anchors of the moved content are unconstrained by
    `hidden_wf_end`. The reference argues that they are dead because the container's initial
    lifetime is dead and the anchors of its content are below it; neither fact is recorded by
    an invariant (no `Value.WellFormed` clause relates a fold anchor to an enclosing borrow, and
    `ReorgEnd-CyclicMutableBorrow` and `ReorgEnd-CyclicReservedBorrow` have no deadness premise).
    Missing: an invariant on the contents of bottoms ("every fold anchor in the content of a
    container lies below its initial lifetime"), or `anchors_dead` extended to bottom contents
    with its phase-entry establishment. -/
theorem Value.MovedContainer.anchorsDead_below_bot_selfref {Ξ : BC.LftCtx} {Ω : Env} {π : Path}
    {c : Value} (_hr : EnvRead Ω π c) (_hbot : PathElem.bot ∈ π.projs)
    (_hc : c.MovedContainer Ξ) : c.AnchorsDead Ξ := by
  sorry

/-- The content of a container moved by a step has dead fold anchors. -/
theorem Value.MovedContainer.anchorsDead {Ξ : BC.LftCtx} {Ω : Env} {π : Path} {c : Value}
    (hr : EnvRead Ω π c) (hc : c.MovedContainer Ξ)
    (hall : ∀ b v, (b, v) ∈ Ω.bindings → v.AnchorsDead Ξ) : c.AnchorsDead Ξ := by
  by_cases hb : PathElem.bot ∈ π.projs
  · exact Value.MovedContainer.anchorsDead_below_bot_selfref hr hb hc
  · exact hr.anchorsDead_of_not_bot hb hall


/-- `lifetimes` of a BC mutable borrow whose lifetime is dropped and whose current view loses
    lifetimes. -/
theorem BC.Value.lifetimes_mutBorrow_sub {α β : Option Lifetime} {τ_p τ_c τ'_c : BC.Value}
    (hα : α = none ∨ α = β) (hc : τ'_c.lifetimes ⊆ τ_c.lifetimes) :
    (BC.Value.mutBorrow (BC.LftVar.ofOpt α) τ_p τ'_c).lifetimes ⊆
      (BC.Value.mutBorrow (BC.LftVar.ofOpt β) τ_p τ_c).lifetimes := by
  simp only [BC.Value.lifetimes]
  exact Finset.union_subset_union
    (Finset.union_subset_union (BC.LftVar.freeLifetimes_ofOpt_sub hα) (Finset.Subset.refl _)) hc

/-- Inclusion of the lifetimes of two BC views that only differ by lifetimes dropped to `∅`. -/
macro "bcsub" : tactic => `(tactic| (
  simp (config := { failIfUnchanged := false }) only [Bool.false_eq_true, ↓reduceIte,
    Bool.and_true, Bool.and_false, Bool.true_and, Bool.false_and, Option.isSome_some,
    Option.isSome_none, Option.isNone_some, Option.isNone_none, Option.getD_some,
    Option.getD_none, Bool.not_true, Bool.not_false] <;>
  first
  | exact fun _ h => h
  | ((try simp only [Value.toBC, BC.LftVar.monadLift_eq_ofOpt]) <;>
  first
  | exact Finset.Subset.refl _
  | (intro a ha
     simp (config := { failIfUnchanged := false }) only [Value.toBC, BC.Value.lifetimes, BC.LftVar.monadLift_eq_ofOpt, Finset.mem_union,
       BC.LftVar.freeLifetimes, BC.LftVar.ofOpt_none, BC.LftVar.ofOpt_some, BC.LftVar.toFree?,
       Option.toList, List.toFinset_nil, List.toFinset_cons, Finset.notMem_empty,
       Finset.mem_insert, or_false, false_or] at ha ⊢
     first | tauto | aesop))))

/-- The hidden lists, the lifetimes of the named BC views and the dead fold anchors across an
    enlargement of the stored cyclic sets. -/
theorem Env.HiddenEndStep.of_cyclicSetsEq {Ξ : BC.LftCtx} {Ω Ω' : Env}
    (h : Env.CyclicSetsEq Ω Ω') : Env.HiddenEndStep Ξ Ω Ω' where
  perm := by rw [h.hidden]
  named := by
    intro x v' hp
    obtain ⟨v, hv, he⟩ := h.mem_bindings hp
    refine ⟨v, hv, ?_⟩
    rw [← Value.toBC_eraseCyclicSets v', he, Value.toBC_eraseCyclicSets]
  anchors := by
    intro hall b v' hp
    obtain ⟨v, hv, he⟩ := h.mem_bindings hp
    rw [← Value.anchorsDead_eraseCyclicSets, he, Value.anchorsDead_eraseCyclicSets]
    exact hall _ _ hv

/-- **Every `ReorgEnd` step keeps the hidden list up to a permutation, adds no lifetime to the
    BC view of a named binding, and keeps the fold anchors dead.** -/
theorem DirectReorgEnd.hiddenEndStep {D : BC.DeclCtx} {Δ : TyVarCtx} {Ξ : BC.LftCtx}
    {Ω Ω' : Env} (hstep : DirectReorgEnd D Δ Ξ Ω Ω') : Env.HiddenEndStep Ξ Ω Ω' := by
  cases hstep with
  | deadMutBorrow hr hw => exact .single hr hw rfl (by bcsub) (fun _ => trivial)
  | deadShrBorrow hr hw => exact .single hr hw rfl (by bcsub) (fun _ => trivial)
  | shrBorrowKeep hr _ _ hw => exact .single hr hw rfl (by bcsub) (fun _ => trivial)
  | shrBorrowKill hr _ hw => exact .single hr hw rfl (by bcsub) (fun _ => trivial)
  | @shrLoan π vis ℓ α v hr _ hw =>
      exact .single hr hw rfl (by cases vis <;> bcsub) id
  | mutBorrowKeep hr _ _ hw => exact .single hr hw rfl (by bcsub) id
  | @mutBorrowKill π_b π_l π_src vis_l ℓ α₀ α_l α α'_l τ_p_0 τ_p τ_f τs v_c v_f v_src Ω₁ Α_l
      P_src hb hl hdisj hα₀ hsplit hw₀ _ _ hseq hw₁ =>
      have hto := hseq.toBC_latest
      refine .double hb hw₀ ((hw₀.read_disjoint hdisj).mpr hl) hw₁ ?_
        (by bcsub) ?_
        (fun _ => .inr trivial) (fun hall => .inr ?_)
      · cases vis_l <;> simp [Value.hidden, hseq.hidden_eq]
      · cases vis_l <;> simp only [Bool.false_eq_true, ↓reduceIte, Value.toBC, hto] <;>
          rcases hsplit with ⟨-, rfl⟩ | ⟨-, rfl⟩ <;> bcsub
      · have hc : v_c.AnchorsDead Ξ := Value.MovedContainer.anchorsDead (c :=
          .mutBorrow ℓ α₀ α τ_p_0 τ_p v_c) hb hα₀ hall
        cases vis_l <;> exact hseq.anchorsDead hc
  | @virtualMutLoan π_l π_src α₀ α α' v v_f v_src τ_f τs Α_l P_src hr hα₀ hsplit _ _ hseq hw =>
      have hto := hseq.toBC_latest
      refine .single hr hw (by simp [Value.hidden, hseq.hidden_eq]) ?_ hseq.anchorsDead
      simp only [Value.toBC, hto]
      rcases hsplit with ⟨-, rfl⟩ | ⟨-, rfl⟩ <;> bcsub
  | fakeMutLoan hr _ hw => exact .single hr hw rfl (by bcsub) id
  | cyclicMutBorrowKeep hr hw => exact .single hr hw rfl (by bcsub) id
  | @cyclicMutLoan π vis ℓ Α_c α τ_f τs hr _ hw =>
      exact .single hr hw rfl (by cases vis <;> bcsub) (fun _ => trivial)
  | @mutBorrowCyclic π_b π_l vis_l ℓ Α_c α₀ α_l α α'_l τ_p_0 τ_p τ_f τs v_c v'_c hb hl hα₀
      hsplit hwi hw =>
      have hri : Read v_c π_l (.mutLoan vis_l ℓ α₀ α_l τ_f τs) := hb.child_read rfl hl
      have hh : v'_c.hidden = v_c.hidden :=
        hwi.hidden_eq fun r hr => by rw [Read.det hr hri]; rfl
      have hv : v'_c.toBC.lifetimes ⊆ v_c.toBC.lifetimes := hwi.toBC_lifetimes_mono hri (by
        cases vis_l <;> rcases hsplit with ⟨-, rfl⟩ | ⟨-, rfl⟩ <;> bcsub)
      exact .single hb hw hh (by
        simp only [Value.toBC, BC.LftVar.monadLift_eq_ofOpt]
        exact BC.Value.lifetimes_mutBorrow_sub (.inl rfl) hv)
        (fun h => hwi.anchorsDead trivial h)
  | @pinnedMutBorrowKill π_b π_l π_src vis_l ℓ α₀ α_l α'_l τ_p_0 τ_p τ_c τ_f τs v_c v_f v_src Ω₁
      Α_l P_src hb hl hdisj hα₀ hsplit hw₀ _ _ hseq hw₁ =>
      have hto := hseq.toBC_latest
      refine .double hb hw₀ ((hw₀.read_disjoint hdisj).mpr hl) hw₁ ?_ (by bcsub) ?_
        (fun _ => .inr trivial) (fun hall => .inr ?_)
      · cases vis_l <;> simp [Value.hidden, hseq.hidden_eq]
      · cases vis_l <;> simp only [Bool.false_eq_true, ↓reduceIte, Value.toBC, hto] <;>
          rcases hsplit with ⟨-, rfl⟩ | ⟨-, rfl⟩ <;> bcsub
      · have hc : v_c.AnchorsDead Ξ := Value.MovedContainer.anchorsDead (c :=
          .pinnedMutBorrow ℓ α₀ τ_p_0 τ_p τ_c v_c) hb hα₀ hall
        cases vis_l <;> exact hseq.anchorsDead hc
  | @pinnedMutBorrowCyclic π_b π_l vis_l ℓ Α_c α₀ α_l α'_l τ_p_0 τ_p τ_c τ_f τs v_c v'_c hb hl
      hα₀ hsplit hwi hw =>
      have hri : Read v_c π_l (.mutLoan vis_l ℓ α₀ α_l τ_f τs) := hb.child_read rfl hl
      have hh : v'_c.hidden = v_c.hidden :=
        hwi.hidden_eq fun r hr => by rw [Read.det hr hri]; rfl
      exact .single hb hw hh (by bcsub) (fun h => hwi.anchorsDead trivial h)
  | @cyclicMutBorrow π_b π_l π_src vis_l ℓ Α_c α_l β τ_p_0 τ_p τ_c_0 τ_c τ_f τs v_c v_f v_src Ω₁
      Α_l P_src hb hl hdisj hw₀ _ _ hseq hw₁ =>
      have hto := hseq.toBC_latest
      refine .double hb hw₀ ((hw₀.read_disjoint hdisj).mpr hl) hw₁ ?_
        (by bcsub) ?_
        (fun _ => .inr trivial) (fun hall => .inr ?_)
      · cases vis_l <;> simp [Value.hidden, hseq.hidden_eq]
      · cases vis_l <;> simp only [Bool.false_eq_true, ↓reduceIte, Value.toBC, hto] <;> bcsub
      · have hc : v_c.AnchorsDead Ξ := Value.MovedContainer.anchorsDead (c :=
          .cyclicMutBorrow ℓ Α_c β τ_p_0 τ_p τ_c_0 τ_c v_c) hb trivial hall
        cases vis_l <;> exact hseq.anchorsDead hc
  | @resBorrowKeep π res ℓ α₀ α β₀ β τ_p τ_f_0 τ_f τs hr _ _ hw =>
      exact .single hr hw rfl (by cases res <;> bcsub) (fun _ => trivial)
  | @resBorrowActivate π_l π_b π_src res_l res_b vis vis' ℓ α₀ α_b β₀ β'_l α_l β_b β_l τ_p_l
      τ_f_l τ_p_b τ_f_b_0 τ_f_b τ_s_l τ_s_b v_c v_p v_b v'_b v_l v'_l v''_l v_src Ω₁ P_src Α_b
      hl hb hα₀ hdisj _ _ hseq hvb hv'b hβ' hvis' hvl hv'l hv''l hw₀ hw₁ =>
      subst hvb hv'b hβ' hvis' hvl hv'l hv''l
      have hto := hseq.toBC_latest
      refine .double hl hw₀ ((hw₀.read_disjoint hdisj).mpr hb) hw₁ ?_ ?_ ?_
        (fun _ => .inr ?_) (fun hall => .inr ?_)
      · cases res_l <;> cases res_b <;> cases vis <;> cases β_l <;>
          simp [Value.hidden, hseq.hidden_eq]
      · cases res_l <;> cases vis <;> cases β_l <;> bcsub
      · cases res_b <;> simp only [Bool.false_eq_true, ↓reduceIte, Value.toBC, hto] <;> bcsub
      · cases res_l <;> cases vis <;> cases β_l <;> simp [Value.AnchorsDead]
      · have hc : v_c.AnchorsDead Ξ := Value.MovedContainer.anchorsDead (c :=
          .resLoan res_l ℓ α₀ α_l τ_p_l v_c vis β₀ β_l τ_f_l τ_s_l) hl hα₀ hall
        cases res_b <;> simpa [Value.AnchorsDead] using hseq.anchorsDead hc
  | @resBorrowCyclic π_l Pi_b res_l res_b vis vis' ℓ Α_c α₀ α_b β₀ β'_l α_l β_b β_l τ_p_l τ_f_l
      τ_p_b τ_f_b_0 τ_f_b τ_s_l τ_s_b v_c v'_c v_b v'_b v_l v'_l v''_l hl hrb hα₀ hvb hv'b hwi
      hβ' hvis' hvl hv'l hv''l hw =>
      subst hvb hv'b hβ' hvis' hvl hv'l hv''l
      have hh : v'_c.hidden = v_c.hidden :=
        hwi.hidden_eq fun r hr => by rw [Read.det hr hrb]; cases res_b <;> rfl
      have hv : v'_c.toBC.lifetimes ⊆ v_c.toBC.lifetimes :=
        hwi.toBC_lifetimes_mono hrb (by cases res_b <;> bcsub)
      refine .single hl hw ?_ ?_ ?_
      · cases res_l <;> cases vis <;> cases β_l <;> simp [Value.hidden, hh]
      · cases res_l <;> cases vis <;> cases β_l <;>
          simp only [Value.toBC, BC.Value.lifetimes, Bool.false_eq_true, ↓reduceIte, Bool.and_true,
            Bool.and_false, Option.isSome_some, Option.isSome_none, Option.isNone_some,
            Option.isNone_none, Option.getD_some, Option.getD_none] <;>
          first
          | exact Finset.Subset.refl _
          | exact Finset.union_subset_union (Finset.union_subset_union
              (Finset.union_subset_union (Finset.Subset.refl _) hv) (Finset.Subset.refl _))
              (Finset.Subset.refl _)
      · intro hc
        have hc' : v'_c.AnchorsDead _ := hwi.anchorsDead (by cases res_b <;> trivial) hc
        cases res_l <;> cases vis <;> cases β_l <;> simpa [Value.AnchorsDead] using hc'
  | @cyclicResBorrow π_l π_b π_src vis ℓ Α_c β₀ β β_b τ_f τ_b_0 τ_b τ_p τs τs' v_c v_p v_src Ω₁
      P_src Α_b hl hb hdisj _ _ hseq hw₀ hw₁ =>
      have hto := hseq.toBC_latest
      refine .double hl hw₀ ((hw₀.read_disjoint hdisj).mpr hb) hw₁ ?_ (by cases vis <;> bcsub) ?_
        (fun _ => .inr trivial) (fun hall => .inr ?_)
      · simp [Value.hidden, hseq.hidden_eq]
      · simp only [Value.toBC, hto]
        bcsub
      · have hc : v_c.AnchorsDead Ξ := Value.MovedContainer.anchorsDead (c :=
          .cyclicResLoan vis ℓ Α_c β₀ β τ_f τs v_c) hl trivial hall
        exact hseq.anchorsDead hc
  | @cyclicResBorrowMutReturn π_l π_src Pi_b vis ℓ Α_c β₀ β_l β_b β'_l τ_f τ_b_0 τ_b τ_p τs τs'
      v_c v'_c v_p v_f v'_f v_src P_src Α_l hl hrb hβ₀ hwi hseq₁ _ _ hseq₂ hβ' hv'f hw =>
      subst hβ' hv'f
      have hto := hseq₂.toBC_latest
      have hh : v'_c.hidden = v_c.hidden :=
        hwi.hidden_eq fun r hr => by rw [Read.det hr hrb]; rfl
      refine .single hl hw ?_ ?_ ?_
      · cases vis <;> simp [Value.hidden, hseq₂.hidden_eq, hseq₁.hidden_eq, hh]
      · cases vis
        · simp only [Bool.false_eq_true, ↓reduceIte, Value.toBC, hto]
          exact Finset.Subset.refl _
        · simp only [↓reduceIte]
          rcases BC.LftCtx.endLft_cases Ξ (some β_l) with h | h <;>
            simp only [Value.toBC, hto, h] <;> bcsub
      · intro hc
        have hc' := hseq₂.anchorsDead (hseq₁.anchorsDead (hwi.anchorsDead trivial hc))
        cases vis <;> simpa [Value.AnchorsDead] using hc'
  | cyclicResBorrowKeep hr _ _ hw => exact .single hr hw rfl (by bcsub) (fun _ => trivial)
  | @activatedResBorrow π α α' β β' τ_p τ_f v_b hr hα hβ hw =>
      subst hα hβ
      refine .single hr hw rfl ?_ id
      rcases BC.LftCtx.endLft_cases Ξ α with h | h <;> rw [h] <;>
        rcases BC.LftCtx.endLft_cases Ξ β with h' | h' <;> rw [h'] <;> bcsub
  | @resLoanKeep π res vis ℓ α₀ β₀ α β τ_p τ_f τs v_c hr _ _ hw =>
      exact .single hr hw rfl (by cases res <;> cases vis <;> bcsub) id
  | @activatedResLoan π α α' β β' τ_p τ_c τ_f v_l hr hα hβ hw =>
      subst hα hβ
      refine .single hr hw rfl ?_ id
      rcases BC.LftCtx.endLft_cases Ξ α with h | h <;> rw [h] <;>
        rcases BC.LftCtx.endLft_cases Ξ β with h' | h' <;> rw [h'] <;> bcsub
  | enlargeCyclicSets h => exact .of_cyclicSetsEq h.cyclicSetsEq

/-- A step keeping the hidden list up to a permutation keeps `hidden_wf_end`. -/
theorem Env.HiddenEndStep.hiddenWfEnd {Γ : BC.LftCtx} {Alpha : Finset Lifetime} {Ω Ω' : Env}
    (h : Env.HiddenWfEnd Γ Alpha Ω)
    (hs : Env.HiddenEndStep ((Γ.killSet Alpha).extend Ω.hidden []) Ω Ω') :
    (∀ a, a ∈ Ω'.hidden ↔ a ∈ Ω.hidden) ∧ Env.HiddenWfEnd Γ Alpha Ω' := by
  have hmem : ∀ a, a ∈ Ω'.hidden ↔ a ∈ Ω.hidden := fun _ => hs.perm.mem_iff
  obtain ⟨hnd, hdisj, hnamed, hanc⟩ := h
  have hset : Ω'.hidden.toFinset = Ω.hidden.toFinset := by
    ext a
    simp only [List.mem_toFinset, hmem]
  refine ⟨hmem, hs.perm.nodup_iff.mpr hnd, hset ▸ hdisj, ?_, ?_⟩
  · intro x v' hp
    obtain ⟨v, hv, hsub⟩ := hs.named x v' hp
    rw [hset]
    apply Finset.eq_empty_of_forall_notMem
    intro a ha
    obtain ⟨hah, hav⟩ := Finset.mem_inter.mp ha
    have h0 := hnamed x v hv
    exact Finset.notMem_empty a (h0 ▸ Finset.mem_inter.mpr ⟨hah, hsub hav⟩)
  · rw [BC.LftCtx.extend_nil_congr _ hmem]
    exact hs.anchors hanc

/-- The runtime steps of `Reorg-EndLifetimes`, run in `Ξ = kill(Γ, Α) ∪ {hidden(Ω), ∅}`, keep the
    hidden lifetimes (as a set) and `hidden_wf_end(Γ, Α, Ω)`. -/
theorem Env.HiddenWfEnd.reorgEnd_selfref {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : BC.LftCtx}
    {Alpha : Finset Lifetime} {Ω Ω' : Env}
    (hstep : ReorgEnd D Δ ((Γ.killSet Alpha).extend Ω.hidden []) Ω Ω')
    (h : Env.HiddenWfEnd Γ Alpha Ω) :
    (∀ a, a ∈ Ω'.hidden ↔ a ∈ Ω.hidden) ∧ Env.HiddenWfEnd Γ Alpha Ω' := by
  induction hstep with
  | refl => exact ⟨fun _ => Iff.rfl, h⟩
  | tail _ hlast ih =>
      obtain ⟨hmem₁, h₁⟩ := ih
      rw [← BC.LftCtx.extend_nil_congr (Γ.killSet Alpha) hmem₁] at hlast
      obtain ⟨hmem₂, h₂⟩ := (DirectReorgEnd.hiddenEndStep hlast).hiddenWfEnd h₁
      exact ⟨fun a => (hmem₂ a).trans (hmem₁ a), h₂⟩

end BorrowCheck.LLBCA

end
