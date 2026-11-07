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

mutual
theorem Value.anchorsContained_eraseCyclicSets {Γ : BC.LftCtx} :
    ∀ (v : Value), v.eraseCyclicSets.AnchorsContained Γ = v.AnchorsContained Γ
  | .var _ v => by
      simp only [Value.eraseCyclicSets, Value.AnchorsContained,
        Value.anchorsContained_eraseCyclicSets v]
  | .tuple vs => by
      simp only [Value.eraseCyclicSets, Value.AnchorsContained,
        Values.anchorsContained_eraseCyclicSets vs]
  | .mutBorrow _ _ _ _ _ v => by
      simp only [Value.eraseCyclicSets, Value.AnchorsContained, Value.anchorsDead_eraseCyclicSets v,
        Value.anchorsContained_eraseCyclicSets v]
  | .pinnedMutBorrow _ _ _ _ _ v => by
      simp only [Value.eraseCyclicSets, Value.AnchorsContained, Value.anchorsDead_eraseCyclicSets v,
        Value.anchorsContained_eraseCyclicSets v]
  | .cyclicMutBorrow _ _ _ _ _ _ _ v => by
      simp only [Value.eraseCyclicSets, Value.AnchorsContained, Value.anchorsDead_eraseCyclicSets v,
        Value.anchorsContained_eraseCyclicSets v]
  | .virtualMutLoan _ _ v _ _ => by
      simp only [Value.eraseCyclicSets, Value.AnchorsContained,
        Value.anchorsContained_eraseCyclicSets v]
  | .fakeMutLoan _ v => by
      simp only [Value.eraseCyclicSets, Value.AnchorsContained,
        Value.anchorsContained_eraseCyclicSets v]
  | .shrLoan _ _ _ v => by
      simp only [Value.eraseCyclicSets, Value.AnchorsContained,
        Value.anchorsContained_eraseCyclicSets v]
  | .activatedResBorrow _ _ _ _ v => by
      simp only [Value.eraseCyclicSets, Value.AnchorsContained,
        Value.anchorsContained_eraseCyclicSets v]
  | .resLoan _ _ _ _ _ v _ _ _ _ _ => by
      simp only [Value.eraseCyclicSets, Value.AnchorsContained, Value.anchorsDead_eraseCyclicSets v,
        Value.anchorsContained_eraseCyclicSets v]
  | .activatedResLoan _ _ _ _ _ v => by
      simp only [Value.eraseCyclicSets, Value.AnchorsContained,
        Value.anchorsContained_eraseCyclicSets v]
  | .cyclicResLoan _ _ _ _ _ _ _ v => by
      simp only [Value.eraseCyclicSets, Value.AnchorsContained, Value.anchorsDead_eraseCyclicSets v,
        Value.anchorsContained_eraseCyclicSets v]
  | .box v => by
      simp only [Value.eraseCyclicSets, Value.AnchorsContained,
        Value.anchorsContained_eraseCyclicSets v]
  | .ifThenElse _ _ v _ _ => by
      simp only [Value.eraseCyclicSets, Value.AnchorsContained,
        Value.anchorsContained_eraseCyclicSets v]
  | .adt _ _ _ _ _ vs _ _ _ => by
      simp only [Value.eraseCyclicSets, Value.AnchorsContained,
        Values.anchorsContained_eraseCyclicSets vs]
  | .bot (some v) _ => by
      simp only [Value.eraseCyclicSets, Value.AnchorsContained,
        Value.anchorsContained_eraseCyclicSets v]
  | .cyclicMutLoan .. | .cyclicResBorrow .. | .bot none _ | .lit .. | .mutLoan .. | .shrBorrow ..
  | .deadMutBorrow .. | .deadShrBorrow .. | .resBorrow .. | .fnPtr .. => by
      simp only [Value.eraseCyclicSets, Value.AnchorsContained]

theorem Values.anchorsContained_eraseCyclicSets {Γ : BC.LftCtx} :
    ∀ (vs : List Value),
      Values.AnchorsContained Γ (Values.eraseCyclicSets vs) = Values.AnchorsContained Γ vs
  | [] => rfl
  | v :: vs => by
      simp only [Values.eraseCyclicSets, Values.AnchorsContained,
        Value.anchorsContained_eraseCyclicSets v, Values.anchorsContained_eraseCyclicSets vs]
end

theorem Values.AnchorsContained.get {Γ : BC.LftCtx} :
    ∀ {vs : List Value}, Values.AnchorsContained Γ vs →
      ∀ k (hk : k < vs.length), vs[k].AnchorsContained Γ
  | _ :: _, h, 0, _ => h.1
  | _ :: _, h, k + 1, hk => Values.AnchorsContained.get h.2 k (by simpa using hk)

theorem Values.AnchorsContained.of_get {Γ : BC.LftCtx} :
    ∀ {vs : List Value}, (∀ k (hk : k < vs.length), vs[k].AnchorsContained Γ) →
      Values.AnchorsContained Γ vs
  | [], _ => trivial
  | _ :: _, h =>
      ⟨h 0 (by simp), Values.AnchorsContained.of_get fun k hk => h (k + 1) (by simpa using hk)⟩

theorem Values.AnchorsContained.set {Γ : BC.LftCtx} {vs : List Value} {i : Nat} {x : Value}
    (h : Values.AnchorsContained Γ vs) (hx : x.AnchorsContained Γ) :
    Values.AnchorsContained Γ (vs.set i x) := by
  refine Values.AnchorsContained.of_get fun k hk => ?_
  by_cases hki : i = k
  · subst hki
    rw [List.getElem_set_self]
    exact hx
  · rw [List.getElem_set_ne hki]
    exact Values.AnchorsContained.get h k (by simpa using hk)

mutual
/-- Fold anchors dead in `Γ` are dead in every context killing more lifetimes. -/
theorem Value.AnchorsDead.mono {Γ Γ' : BC.LftCtx}
    (hd : ∀ ζ, BC.LftDead Γ ζ → BC.LftDead Γ' ζ) :
    ∀ {v : Value}, v.AnchorsDead Γ → v.AnchorsDead Γ'
  | .lit _ _, _ => trivial
  | .var _ v, h => Value.AnchorsDead.mono hd (v := v) h
  | .tuple vs, h => Values.AnchorsDead.mono hd (vs := vs) h
  | .mutLoan .., _ => trivial
  | .mutBorrow _ _ _ _ _ v, h => Value.AnchorsDead.mono hd (v := v) h
  | .pinnedMutBorrow _ _ _ _ _ v, h => Value.AnchorsDead.mono hd (v := v) h
  | .deadMutBorrow .., _ => trivial
  | .cyclicMutLoan .., _ => trivial
  | .cyclicMutBorrow _ _ _ _ _ _ _ v, h => Value.AnchorsDead.mono hd (v := v) h
  | .virtualMutLoan _ _ v _ _, h => Value.AnchorsDead.mono hd (v := v) h
  | .fakeMutLoan _ v, h => Value.AnchorsDead.mono hd (v := v) h
  | .shrLoan _ _ _ v, h => Value.AnchorsDead.mono hd (v := v) h
  | .shrBorrow .., _ => trivial
  | .deadShrBorrow .., _ => trivial
  | .resBorrow .., _ => trivial
  | .activatedResBorrow _ _ _ _ v, h => Value.AnchorsDead.mono hd (v := v) h
  | .cyclicResBorrow .., _ => trivial
  | .resLoan _ _ _ _ _ v _ _ _ _ _, h => Value.AnchorsDead.mono hd (v := v) h
  | .activatedResLoan _ _ _ _ _ v, h => Value.AnchorsDead.mono hd (v := v) h
  | .cyclicResLoan _ _ _ _ _ _ _ v, h => Value.AnchorsDead.mono hd (v := v) h
  | .box v, h => Value.AnchorsDead.mono hd (v := v) h
  | .adt _ _ _ _ _ vs _ ζ _, ⟨hζ, h⟩ => ⟨hd ζ hζ, Values.AnchorsDead.mono hd (vs := vs) h⟩
  | .bot _ _, _ => trivial
  | .fnPtr .., _ => trivial
  | .ifThenElse _ _ v _ _, h => Value.AnchorsDead.mono hd (v := v) h

theorem Values.AnchorsDead.mono {Γ Γ' : BC.LftCtx}
    (hd : ∀ ζ, BC.LftDead Γ ζ → BC.LftDead Γ' ζ) :
    ∀ {vs : List Value}, Values.AnchorsDead Γ vs → Values.AnchorsDead Γ' vs
  | [], _ => trivial
  | _ :: _, ⟨h, hs⟩ => ⟨Value.AnchorsDead.mono hd h, Values.AnchorsDead.mono hd hs⟩
end

/-- Fold anchors dead in `Γ` are dead in `kill(Γ, α^?)`. -/
theorem Value.AnchorsDead.kill {Γ : BC.LftCtx} {v : Value} (α : Option Lifetime)
    (h : v.AnchorsDead Γ) : v.AnchorsDead (Γ.kill α) :=
  h.mono fun _ hζ => hζ.kill_mono α

open Classical in
/-- A lifetime dead in `kill(K, α)` is dead in `kill(kill(K, Α'), α)`: a derivation of `ζ ≤ α`
    survives the kill of `Α'` unless `ζ` is killed with it. -/
theorem BC.LftDead.kill_killSet {K : BC.LftCtx} (A : Finset Lifetime) {a : Lifetime}
    {ζ : Option Lifetime} (h : BC.LftDead (K.kill (some a)) ζ) :
    BC.LftDead ((K.killSet A).kill (some a)) ζ := by
  cases ζ with
  | none => exact .empty
  | some z =>
      refine .mem fun hl => ?_
      obtain ⟨hlA, hnle⟩ := BC.LftLive.kill_some_iff.mp hl
      have hzK : BC.LftLive K z := (Finset.mem_filter.mp hlA).1
      cases h with
      | mem hn => exact hnle ((BC.LftLive.le_of_not_live_kill hzK hn).killSet_mono A)

mutual
/-- Contained fold anchors survive killing more lifetimes. -/
theorem Value.AnchorsContained.killSet {K : BC.LftCtx} (A : Finset Lifetime) :
    ∀ {v : Value}, v.AnchorsContained K → v.AnchorsContained (K.killSet A)
  | .lit _ _, _ => trivial
  | .var _ v, h => Value.AnchorsContained.killSet A (v := v) h
  | .tuple vs, h => Values.AnchorsContained.killSet A (vs := vs) h
  | .mutLoan .., _ => trivial
  | .mutBorrow _ _ _ _ _ v, h =>
      ⟨h.1.mono fun _ hζ => BC.LftDead.kill_killSet A hζ, Value.AnchorsContained.killSet A (v := v) h.2⟩
  | .pinnedMutBorrow _ _ _ _ _ v, h =>
      ⟨h.1.mono fun _ hζ => BC.LftDead.kill_killSet A hζ, Value.AnchorsContained.killSet A (v := v) h.2⟩
  | .deadMutBorrow .., _ => trivial
  | .cyclicMutLoan .., _ => trivial
  | .cyclicMutBorrow _ _ _ _ _ _ _ v, h =>
      ⟨h.1.mono fun _ hζ => BC.LftDead.killSet_mono A hζ,
        Value.AnchorsContained.killSet A (v := v) h.2⟩
  | .virtualMutLoan _ _ v _ _, h => Value.AnchorsContained.killSet A (v := v) h
  | .fakeMutLoan _ v, h => Value.AnchorsContained.killSet A (v := v) h
  | .shrLoan _ _ _ v, h => Value.AnchorsContained.killSet A (v := v) h
  | .shrBorrow .., _ => trivial
  | .deadShrBorrow .., _ => trivial
  | .resBorrow .., _ => trivial
  | .activatedResBorrow _ _ _ _ v, h => Value.AnchorsContained.killSet A (v := v) h
  | .cyclicResBorrow .., _ => trivial
  | .resLoan _ _ _ _ _ v _ _ _ _ _, h =>
      ⟨h.1.mono fun _ hζ => BC.LftDead.kill_killSet A hζ, Value.AnchorsContained.killSet A (v := v) h.2⟩
  | .activatedResLoan _ _ _ _ _ v, h => Value.AnchorsContained.killSet A (v := v) h
  | .cyclicResLoan _ _ _ _ _ _ _ v, h =>
      ⟨h.1.mono fun _ hζ => BC.LftDead.killSet_mono A hζ,
        Value.AnchorsContained.killSet A (v := v) h.2⟩
  | .box v, h => Value.AnchorsContained.killSet A (v := v) h
  | .adt _ _ _ _ _ vs _ _ _, h => Values.AnchorsContained.killSet A (vs := vs) h
  | .bot none _, _ => trivial
  | .bot (some v) _, h => Value.AnchorsContained.killSet A (v := v) h
  | .fnPtr .., _ => trivial
  | .ifThenElse _ _ v _ _, h => Value.AnchorsContained.killSet A (v := v) h

theorem Values.AnchorsContained.killSet {K : BC.LftCtx} (A : Finset Lifetime) :
    ∀ {vs : List Value}, Values.AnchorsContained K vs → Values.AnchorsContained (K.killSet A) vs
  | [], _ => trivial
  | _ :: _, ⟨h, hs⟩ =>
      ⟨Value.AnchorsContained.killSet A h, Values.AnchorsContained.killSet A hs⟩
end

/-- TODO(selfref): `anchors_contained(Γ ∪ {hidden(Ω), ∅}, v)` for every binding is a conjunct of
    the simulation invariant (`doc/Proofs/llbca.typ`, § Self-referential values, *Contained fold
    anchors*) that `Env.SimInvariant` does not carry yet. Missing: the field and its preservation
    by every simulated step (argument in `reports/bc3-r2w1-q6.md`, Round 7, Checkpoint R7-1);
    Reorg-Forget-MutableBorrow needs the borrow-free fold paths of the simulated BC step (the
    LLBCα rule has no such premise), and call entry needs, in the callee context, the anchors of
    a caller's forgotten borrow to stay below its initial lifetime. -/
theorem Env.SimInvariant.anchorsContained_selfref {D : BC.DeclCtx} {Δ : TyVarCtx}
    {Γ : BC.LftCtx} {Ω : Env} (hinv : Env.SimInvariant D Δ Γ [] Ω) :
    ∀ b v, (b, v) ∈ Ω.bindings → v.AnchorsContained (Γ.extend Ω.hidden []) := by
  sorry

/-- At the entry of `Reorg-EndLifetimes`, the contained fold anchors of the simulation invariant
    hold in `kill(Γ, Α) ∪ {hidden(Ω), ∅}`. -/
theorem Env.SimInvariant.anchorsContained_end {D : BC.DeclCtx} {Δ : TyVarCtx}
    {Γ : BC.LftCtx} {Ω : Env} (hinv : Env.SimInvariant D Δ Γ [] Ω)
    (hX : ∀ x ∈ Ω.hidden, x ∉ Γ.live) (Alpha : Finset Lifetime) :
    ∀ b v, (b, v) ∈ Ω.bindings →
      v.AnchorsContained ((Γ.killSet Alpha).extend Ω.hidden []) := by
  intro b v hv
  have h := (hinv.anchorsContained_selfref b v hv).killSet (Alpha.filter (· ∉ Ω.hidden))
  rwa [BC.LftCtx.killSet_extend_nil hX (fun a ha => (Finset.mem_filter.mp ha).2),
    BC.LftCtx.killSet_filter_not_mem hX] at h

/-- Subtyping sets no fold anchor and keeps the contained fold anchors, in every context. -/
theorem Subtype.anchors {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : BC.LftCtx} {Α : BC.LftSet}
    {Λ : Finset LoanId} {v v' : Value} (hs : Subtype D Δ Γ Α Λ v v') :
    (∀ {Γa : BC.LftCtx}, v.AnchorsDead Γa → v'.AnchorsDead Γa) ∧
      (∀ {Γa : BC.LftCtx}, v.AnchorsContained Γa → v'.AnchorsContained Γa) := by
  apply Subtype.rec (t := hs)
    (motive := fun _ _ v v' _ => (∀ {Γa : BC.LftCtx}, v.AnchorsDead Γa → v'.AnchorsDead Γa) ∧
      (∀ {Γa : BC.LftCtx}, v.AnchorsContained Γa → v'.AnchorsContained Γa))
  case refl => intros; subst_vars; exact ⟨id, id⟩
  case transRule =>
    intro _ _ _ _ _ _ _ ih₀ ih₁
    exact ⟨fun h => ih₁.1 (ih₀.1 h), fun h => ih₁.2 (ih₀.2 h)⟩
  case literalValue | mutLoan | cyclicMutLoan | deadMutBorrow | shrBorrow | deadShrBorrow
  | resBorrow | cyclicResBorrow | fnPtr | botBotEmpty | symbolicElim | symbolicSubtype =>
    intros
    subst_vars
    exact ⟨fun _ => trivial, fun _ => trivial⟩
  case bot | botBotValue =>
    intros
    subst_vars
    rename_i ih
    exact ⟨fun _ => trivial, fun h => ih.2 h⟩
  case cyclicMutBorrow | pinnedMutBorrow | cyclicResLoan =>
    intros
    subst_vars
    exact ⟨id, id⟩
  case mutBorrow | resLoan =>
    intros
    subst_vars
    rename_i ih
    exact ⟨fun h => ih.1 h, fun h => ⟨ih.1 h.1, ih.2 h.2⟩⟩
  case virtualMutLoan | fakeMutLoan | shrLoan | activatedResBorrow | activatedResLoan | box
  | ifThenElse | fakeMutLoanDeadLeft | shrLoanDeadLeft | activatedResBorrowLeft
  | activatedResLoanLeft | virtualMutLoanRight | fakeMutLoanRight =>
    intros
    subst_vars
    rename_i ih
    exact ⟨fun h => ih.1 h, fun h => ih.2 h⟩
  case shrLoanRight =>
    intro _ _ v v' _ _ _ _ _ hv hv' _ _ _ _ ih
    subst hv hv'
    exact ⟨fun h => ih.1 h, fun h => ih.2 h⟩
  case activatedResBorrowRight | activatedResLoanRight =>
    intros
    subst_vars
    exact ⟨id, id⟩
  case virtualMutLoanDeadLeft =>
    intro _ _ v v' v_inner _ _ τ_f τ_s vl hv _ hlen h0 hlast _ _ ih
    subst hv
    have hall : ∀ i (hi : i < vl.length),
        (∀ {Γa : BC.LftCtx}, v_inner.AnchorsDead Γa → vl[i].AnchorsDead Γa) ∧
          (∀ {Γa : BC.LftCtx}, v_inner.AnchorsContained Γa → vl[i].AnchorsContained Γa) := by
      intro i hi
      induction i with
      | zero => exact h0 ▸ ⟨id, id⟩
      | succ i ihi =>
          exact ⟨fun h => (ih i (by simp at hlen ⊢; omega)).1 ((ihi (by omega)).1 h),
            fun h => (ih i (by simp at hlen ⊢; omega)).2 ((ihi (by omega)).2 h)⟩
    have hl := hall (τ_f :: τ_s).length (by simp at hlen ⊢; omega)
    rw [hlast] at hl
    exact ⟨fun h => hl.1 h, fun h => hl.2 h⟩
  case tuple =>
    intro _ _ v v' vs vs' hv hv' hlen _ ih
    subst hv hv'
    exact ⟨fun h => Values.AnchorsDead.of_get fun k hk =>
        (ih k (by omega)).1 (Values.AnchorsDead.get h k (by omega)),
      fun h => Values.AnchorsContained.of_get fun k hk =>
        (ih k (by omega)).2 (Values.AnchorsContained.get h k (by omega))⟩
  case adt =>
    intro _ _ v v' _ _ _ cons' _ _ _ _ vs vs' _ _ _ _ _ hv hv' _ _ _ _ _ _ _ hζ _ hlen _ _ ih
    subst hv hv' hζ
    refine ⟨fun h => ⟨?_, Values.AnchorsDead.of_get fun k hk =>
        (ih k (by omega)).1 (Values.AnchorsDead.get h.2 k (by omega))⟩,
      fun h => Values.AnchorsContained.of_get fun k hk =>
        (ih k (by omega)).2 (Values.AnchorsContained.get h k (by omega))⟩
    cases cons' with
    | true => exact BC.LftDead.empty
    | false => exact h.1

/-- A subtyped-value sequence sets no fold anchor and keeps the contained fold anchors. -/
theorem subtypedValSequence.anchors {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : BC.LftCtx}
    {Α : BC.LftSet} : ∀ {Λ : Finset LoanId} {v : Value} {τs : List BC.Value} {v_f : Value},
    subtypedValSequence D Δ Γ Α Λ v τs v_f →
      (∀ {Γa : BC.LftCtx}, v.AnchorsDead Γa → v_f.AnchorsDead Γa) ∧
        (∀ {Γa : BC.LftCtx}, v.AnchorsContained Γa → v_f.AnchorsContained Γa)
  | _, _, [], _, h => h ▸ ⟨id, id⟩
  | _, _, _ :: _, _, ⟨_, hs, _, _, hrest⟩ =>
      have h₁ := hs.anchors
      have h₂ := subtypedValSequence.anchors hrest
      ⟨fun h => h₂.1 (h₁.1 h), fun h => h₂.2 (h₁.2 h)⟩

/-- A read keeps the contained fold anchors. -/
theorem Read.anchorsContained {Γ : BC.LftCtx} {w r : Value} {P : PathElems} (h : Read w P r) :
    w.AnchorsContained Γ → r.AnchorsContained Γ := by
  induction h with
  | base _ hv => subst hv; exact id
  | var hv hp _ ih | derefBox hv hp _ ih | virtualMutLoan hv hp _ ih | fakeMutLoan hv hp _ ih
  | shrLoan hv hp _ ih | activatedResBorrow hv hp _ ih | activatedResLoan hv hp _ ih
  | ifThenElse hv hp _ ih | bot hv hp _ ih =>
      subst hv hp
      exact ih
  | derefMutBorrow hv hp _ ih | pinnedMutBorrow hv hp _ ih | cyclicMutBorrow hv hp _ ih
  | resLoan hv hp _ ih | cyclicResLoan hv hp _ ih =>
      subst hv hp
      exact fun h => ih h.2
  | fieldTuple hv hl hp _ ih | fieldAdt hv hl hp _ ih =>
      subst hv hp
      intro ha
      obtain ⟨hi, hget⟩ := List.getElem?_eq_some_iff.mp hl
      exact ih (hget ▸ Values.AnchorsContained.get ha _ hi)

/-- A write keeps the fold anchors dead when the written value has dead anchors wherever the
    overwritten one has. -/
theorem Write.anchorsDead_of_read {Γ : BC.LftCtx} {w w' nt old : Value} {P : PathElems}
    (h : Write w P nt w') (hr : Read w P old)
    (hnd : old.AnchorsDead Γ → nt.AnchorsDead Γ) : w.AnchorsDead Γ → w'.AnchorsDead Γ := by
  by_cases hb : PathElem.bot ∈ P
  · exact h.anchorsDead_of_bot hb
  · exact fun hw => h.anchorsDead (hnd (hr.anchorsDead hb hw)) hw

/-- A write keeps the contained fold anchors when the written value keeps them and has dead
    anchors in every `kill(Γ, α^?)` in which the overwritten one has (the contexts in which the
    enclosing containers check their contents). -/
theorem Write.anchorsContained {Γ : BC.LftCtx} {w w' nt old : Value} {P : PathElems}
    (h : Write w P nt w') (hr : Read w P old) (hnc : nt.AnchorsContained Γ)
    (hnd : ∀ α : Option Lifetime, old.AnchorsDead (Γ.kill α) → nt.AnchorsDead (Γ.kill α)) :
    w.AnchorsContained Γ → w'.AnchorsContained Γ := by
  induction h generalizing old with
  | base hp hout =>
      subst hp hout
      intro
      exact hnc
  | var hv hp hout hw ih | derefBox hv hp hout hw ih | virtualMutLoan hv hp hout hw ih
  | fakeMutLoan hv hp hout hw ih | bot hv hp hout hw ih | shrLoan hv hp hout hw ih
  | activatedResBorrow hv hp hout hw ih | activatedResLoan hv hp hout hw ih
  | ifThenElse hv hp hout hw ih =>
      subst hv hp hout
      exact ih (hr.after_child rfl) hnc hnd
  | derefMutBorrow hv hp hout hw ih | pinnedMutBorrow hv hp hout hw ih
  | resLoan hv hp hout hw ih =>
      subst hv hp hout
      have hr' := hr.after_child rfl
      exact fun hc => ⟨hw.anchorsDead_of_read hr' (hnd _) hc.1, ih hr' hnc hnd hc.2⟩
  | cyclicMutBorrow hv hp hout hw ih | cyclicResLoan hv hp hout hw ih =>
      subst hv hp hout
      have hr' := hr.after_child rfl
      exact fun hc => ⟨hw.anchorsDead_of_read hr' (hnd none) hc.1, ih hr' hnc hnd hc.2⟩
  | @fieldTuple v v_n out v_i v_i' vs i projs Pi hv hl hp hout hw ih =>
      subst hv hp hout
      intro ha
      obtain ⟨hi, hget⟩ := List.getElem?_eq_some_iff.mp hl
      have hr' := hr.after_child (child := v_i) (by simp [Value.childAt, hl])
      exact Values.AnchorsContained.set ha
        (ih hr' hnc hnd (hget ▸ Values.AnchorsContained.get ha _ hi))
  | @fieldAdt v v_n out υ_f υ' T n cons αs? τs υs ηs ζ φ f projs Pi hv hl hp hout hw ih =>
      subst hv hp hout
      intro ha
      obtain ⟨hi, hget⟩ := List.getElem?_eq_some_iff.mp hl
      have hr' := hr.after_child (child := υ_f) (by simp [Value.childAt, hl])
      exact Values.AnchorsContained.set ha
        (ih hr' hnc hnd (hget ▸ Values.AnchorsContained.get ha _ hi))

/-- An environment write keeps every binding's contained fold anchors under the conditions of
    `Write.anchorsContained`. -/
theorem EnvWrite.anchorsContained {Γ : BC.LftCtx} {Ω Ω' : Env} {π : Path} {old new : Value}
    (hw : EnvWrite Ω π new Ω') (hr : EnvRead Ω π old) (hnc : new.AnchorsContained Γ)
    (hnd : ∀ α : Option Lifetime, old.AnchorsDead (Γ.kill α) → new.AnchorsDead (Γ.kill α))
    (hall : ∀ b v, (b, v) ∈ Ω.bindings → v.AnchorsContained Γ) :
    ∀ b v, (b, v) ∈ Ω'.bindings → v.AnchorsContained Γ := by
  cases hw with
  | @base root out hl hwv hΩ =>
      subst hΩ
      cases hr with
      | base hl' hinner =>
          have he := Option.some.inj (hl'.symm.trans hl)
          subst he
          obtain ⟨⟨b₀, r⟩, hget, hv⟩ := Option.map_eq_some_iff.mp hl
          simp only at hv
          subst hv
          intro b v hp
          rw [Env.bindings_update _ _ _ hget] at hp
          rcases List.mem_or_eq_of_mem_set hp with hp | heq
          · exact hall b v hp
          · simp only [Prod.mk.injEq] at heq
            obtain ⟨rfl, rfl⟩ := heq
            exact hwv.anchorsContained hinner hnc hnd (hall _ _ (List.mem_of_getElem? hget))

/-- A value read in an environment whose bindings keep their contained fold anchors keeps
    them. -/
theorem EnvRead.anchorsContained {Γ : BC.LftCtx} {Ω : Env} {π : Path} {v : Value}
    (hr : EnvRead Ω π v) (hall : ∀ b v, (b, v) ∈ Ω.bindings → v.AnchorsContained Γ) :
    v.AnchorsContained Γ := by
  cases hr with
  | base hl hinner =>
      obtain ⟨⟨b, r⟩, hget, hv⟩ := Option.map_eq_some_iff.mp hl
      simp only at hv
      subst hv
      exact hinner.anchorsContained (hall _ _ (List.mem_of_getElem? hget))

/-- The content of a reserved loan read in an environment with contained fold anchors has dead
    fold anchors once the loan's initial lifetime is dead. -/
theorem EnvRead.resLoan_anchorsDead {Γ : BC.LftCtx} {Ω : Env} {π : Path} {res vis : Bool}
    {ℓ : LoanId} {α₀ β₀ : Lifetime} {α_l β_l : Option Lifetime} {p_l f_l : BC.Value}
    {ts_l : List BC.Value} {current : Value}
    (hr : EnvRead Ω π (.resLoan res ℓ α₀ α_l p_l current vis β₀ β_l f_l ts_l))
    (hall : ∀ b v, (b, v) ∈ Ω.bindings → v.AnchorsContained Γ)
    (hdead : BC.LftDead Γ (some α₀)) : current.AnchorsDead Γ := by
  have h := (hr.anchorsContained hall).1
  rwa [BC.LftCtx.kill_eq_of_dead hdead] at h

/-- The content of a mutable borrow read in an environment with contained fold anchors has dead
    fold anchors once the borrow's initial lifetime is dead. -/
theorem EnvRead.mutBorrow_anchorsDead {Γ : BC.LftCtx} {Ω : Env} {π : Path} {ℓ : LoanId}
    {α₀ : Lifetime} {α : Option Lifetime} {τ_0 τ : BC.Value} {v : Value}
    (hr : EnvRead Ω π (.mutBorrow ℓ α₀ α τ_0 τ v))
    (hall : ∀ b v, (b, v) ∈ Ω.bindings → v.AnchorsContained Γ)
    (hdead : BC.LftDead Γ (some α₀)) : v.AnchorsDead Γ := by
  have h := (hr.anchorsContained hall).1
  rwa [BC.LftCtx.kill_eq_of_dead hdead] at h

/-- The content of a pinned mutable borrow read in an environment with contained fold anchors
    has dead fold anchors once the borrow's initial lifetime is dead. -/
theorem EnvRead.pinnedMutBorrow_anchorsDead {Γ : BC.LftCtx} {Ω : Env} {π : Path} {ℓ : LoanId}
    {α₀ : Lifetime} {τ_0 τ τ_c : BC.Value} {v : Value}
    (hr : EnvRead Ω π (.pinnedMutBorrow ℓ α₀ τ_0 τ τ_c v))
    (hall : ∀ b v, (b, v) ∈ Ω.bindings → v.AnchorsContained Γ)
    (hdead : BC.LftDead Γ (some α₀)) : v.AnchorsDead Γ := by
  have h := (hr.anchorsContained hall).1
  rwa [BC.LftCtx.kill_eq_of_dead hdead] at h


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

/-- TODO(selfref): P8 (`reports/bc3-p8-route.md`, §3). A value
    read during Reorg-EndLifetimes has its fold anchors dead in `kill(Γ, Α) ∪ {hidden(Ω), ∅}`.
    Proved for reads without bottoms (`hidden_wf_end`, `EnvRead.anchorsDead_of_not_bot`). **Open
    below a bottom**: `anchors_dead` stops at bottoms and `anchors_contained` only constrains the
    contents of MB, PMB, RL, CMB and CRL, so a fold anchor below a bottom outside such a content is
    unconstrained by the invariant. -/
theorem EnvRead.anchorsDead_end {Γ : BC.LftCtx} {Alpha : Finset Lifetime} {Ω : Env} {π : Path}
    {v : Value} (hhw : Env.HiddenWfEnd Γ Alpha Ω) (hr : EnvRead Ω π v) :
    v.AnchorsDead ((Γ.killSet Alpha).extend Ω.hidden []) := by
  by_cases hbot : PathElem.bot ∈ π.projs
  · sorry
  · exact hr.anchorsDead_of_not_bot hbot hhw.2.2.2.1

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
    lifetimes of the BC views of the named bindings, dead fold anchors and contained fold
    anchors. -/
structure Env.HiddenEndStep (Ξ : BC.LftCtx) (Ω Ω' : Env) : Prop where
  perm : Ω'.hidden.Perm Ω.hidden
  named : ∀ x v', (BC.Binder.named x, v') ∈ Ω'.bindings →
    ∃ v, (BC.Binder.named x, v) ∈ Ω.bindings ∧ v'.toBC.lifetimes ⊆ v.toBC.lifetimes
  anchors : (∀ b v, (b, v) ∈ Ω.bindings → v.AnchorsDead Ξ) →
    (∀ b v, (b, v) ∈ Ω.bindings → v.AnchorsContained Ξ) →
    ∀ b v, (b, v) ∈ Ω'.bindings → v.AnchorsDead Ξ
  contained : (∀ b v, (b, v) ∈ Ω.bindings → v.AnchorsContained Ξ) →
    ∀ b v, (b, v) ∈ Ω'.bindings → v.AnchorsContained Ξ

/-- A step writing one value in place. -/
theorem Env.HiddenEndStep.single {Ξ : BC.LftCtx} {Ω Ω' : Env} {π : Path} {old new : Value}
    (hr : EnvRead Ω π old) (hw : EnvWrite Ω π new Ω')
    (hh : new.hidden = old.hidden) (hsub : new.toBC.lifetimes ⊆ old.toBC.lifetimes)
    (hnd : ∀ α : Option Lifetime, old.AnchorsDead (Ξ.kill α) → new.AnchorsDead (Ξ.kill α))
    (hnc : old.AnchorsContained Ξ → new.AnchorsContained Ξ) : Env.HiddenEndStep Ξ Ω Ω' where
  perm := by
    have h := hw.hidden_perm hr
    rw [hh] at h
    exact (List.perm_append_right_iff _).mp h
  named := hw.namedToBC_mono hr hsub
  anchors := fun hall _ => hw.anchorsDead (by
    by_cases hb : PathElem.bot ∈ π.projs
    · exact .inl hb
    · exact .inr (hnd none (hr.anchorsDead_of_not_bot hb hall))) hall
  contained := fun hallC =>
    hw.anchorsContained hr (hnc (hr.anchorsContained hallC)) hnd hallC

/-- A step writing two values, the second one possibly carrying the content dropped by the
    first. -/
theorem Env.HiddenEndStep.double {Ξ : BC.LftCtx} {Ω Ω₁ Ω₂ : Env} {π₀ π₁ : Path}
    {old₀ new₀ old₁ new₁ : Value}
    (hr₀ : EnvRead Ω π₀ old₀) (hw₀ : EnvWrite Ω π₀ new₀ Ω₁)
    (hr₁ : EnvRead Ω₁ π₁ old₁) (hw₁ : EnvWrite Ω₁ π₁ new₁ Ω₂)
    (hh : (new₀.hidden ++ new₁.hidden).Perm (old₀.hidden ++ old₁.hidden))
    (hsub₀ : new₀.toBC.lifetimes ⊆ old₀.toBC.lifetimes)
    (hsub₁ : new₁.toBC.lifetimes ⊆ old₁.toBC.lifetimes)
    (hnew₀ : (∀ b v, (b, v) ∈ Ω.bindings → v.AnchorsContained Ξ) →
      new₀.AnchorsContained Ξ ∧ ∀ α : Option Lifetime, new₀.AnchorsDead (Ξ.kill α))
    (hnew₁ : (∀ b v, (b, v) ∈ Ω.bindings → v.AnchorsContained Ξ) →
      new₁.AnchorsContained Ξ ∧ ∀ α : Option Lifetime, new₁.AnchorsDead (Ξ.kill α)) :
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
  named := by
    intro x v₂ hp
    obtain ⟨v₁, hp₁, hs₁⟩ := hw₁.namedToBC_mono hr₁ hsub₁ x v₂ hp
    obtain ⟨v, hp₀, hs₀⟩ := hw₀.namedToBC_mono hr₀ hsub₀ x v₁ hp₁
    exact ⟨v, hp₀, hs₁.trans hs₀⟩
  anchors := fun hall hallC => hw₁.anchorsDead (.inr ((hnew₁ hallC).2 none))
    (hw₀.anchorsDead (.inr ((hnew₀ hallC).2 none)) hall)
  contained := fun hallC => hw₁.anchorsContained hr₁ (hnew₁ hallC).1
    (fun α _ => (hnew₁ hallC).2 α)
    (hw₀.anchorsContained hr₀ (hnew₀ hallC).1 (fun α _ => (hnew₀ hallC).2 α) hallC)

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

/-- The content of a container moved by a step has dead fold anchors, wherever the container
    lies (`anchors_contained`, *Contained fold anchors*): `kill(Ξ, α₀)` is `Ξ` when `α₀` is
    dead in `Ξ`. -/
theorem Value.MovedContainer.anchorsDead {Ξ : BC.LftCtx} {c : Value} (hc : c.MovedContainer Ξ)
    (hcont : c.AnchorsContained Ξ) : c.AnchorsDead Ξ := by
  cases c with
  | mutBorrow ℓ α₀ α τ_p_0 τ_p v =>
      have h := hcont.1
      rwa [BC.LftCtx.kill_eq_of_dead hc] at h
  | pinnedMutBorrow ℓ α₀ τ_p_0 τ_p τ_c v =>
      have h := hcont.1
      rwa [BC.LftCtx.kill_eq_of_dead hc] at h
  | resLoan res ℓ α₀ α τ_p v vis β₀ β τ_f τs =>
      have h := hcont.1
      rwa [BC.LftCtx.kill_eq_of_dead hc] at h
  | cyclicMutBorrow => exact hcont.1
  | cyclicResLoan => exact hcont.1
  | lit | var | tuple | mutLoan | deadMutBorrow | cyclicMutLoan | virtualMutLoan | fakeMutLoan
  | shrLoan | shrBorrow | deadShrBorrow | resBorrow | activatedResBorrow | cyclicResBorrow
  | activatedResLoan | box | adt | bot | fnPtr | ifThenElse => exact hc.elim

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

/-- The hidden lists, the lifetimes of the named BC views and the dead and contained fold
    anchors across an enlargement of the stored cyclic sets. -/
theorem Env.HiddenEndStep.of_cyclicSetsEq {Ξ : BC.LftCtx} {Ω Ω' : Env}
    (h : Env.CyclicSetsEq Ω Ω') : Env.HiddenEndStep Ξ Ω Ω' where
  perm := by rw [h.hidden]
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
  contained := by
    intro hallC b v' hp
    obtain ⟨v, hv, he⟩ := h.mem_bindings hp
    rw [← Value.anchorsContained_eraseCyclicSets, he, Value.anchorsContained_eraseCyclicSets]
    exact hallC _ _ hv

/-- The content moved by a give-back keeps, through its subtyped sequence, dead fold anchors in
    every `kill(Ξ, α^?)` and its contained fold anchors. -/
theorem Value.MovedContainer.sequence {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ Ξ : BC.LftCtx}
    {Α : BC.LftSet} {Λ : Finset LoanId} {v_c v_f : Value} {τs : List BC.Value}
    (hseq : subtypedValSequence D Δ Γ Α Λ v_c τs v_f)
    (h : v_c.AnchorsDead Ξ ∧ v_c.AnchorsContained Ξ) :
    v_f.AnchorsContained Ξ ∧ ∀ α : Option Lifetime, v_f.AnchorsDead (Ξ.kill α) :=
  ⟨hseq.anchors.2 h.2, fun α => (hseq.anchors.1 h.1).kill α⟩

/-- **Every `ReorgEnd` step keeps the hidden list up to a permutation, adds no lifetime to the
    BC view of a named binding, and keeps the fold anchors dead and contained.** -/
theorem DirectReorgEnd.hiddenEndStep {D : BC.DeclCtx} {Δ : TyVarCtx} {Ξ : BC.LftCtx}
    {Ω Ω' : Env} (hstep : DirectReorgEnd D Δ Ξ Ω Ω') : Env.HiddenEndStep Ξ Ω Ω' := by
  cases hstep with
  | deadMutBorrow hr hw =>
      exact .single hr hw rfl (by bcsub) (fun _ _ => trivial) (fun _ => trivial)
  | deadShrBorrow hr hw =>
      exact .single hr hw rfl (by bcsub) (fun _ _ => trivial) (fun _ => trivial)
  | shrBorrowKeep hr _ _ hw =>
      exact .single hr hw rfl (by bcsub) (fun _ _ => trivial) (fun _ => trivial)
  | shrBorrowKill hr _ hw =>
      exact .single hr hw rfl (by bcsub) (fun _ _ => trivial) (fun _ => trivial)
  | @shrLoan π vis ℓ α v hr _ hw =>
      exact .single hr hw rfl (by cases vis <;> bcsub) (fun _ => id) id
  | mutBorrowKeep hr _ _ hw => exact .single hr hw rfl (by bcsub) (fun _ => id) id
  | @mutBorrowKill π_b π_l π_src vis_l ℓ α₀ α_l α α'_l τ_p_0 τ_p τ_f τs v_c v_f v_src Ω₁ Α_l
      P_src hb hl hdisj hα₀ hsplit hw₀ _ _ hseq hw₁ =>
      have hto := hseq.toBC_latest
      refine .double hb hw₀ ((hw₀.read_disjoint hdisj).mpr hl) hw₁ ?_
        (by bcsub) ?_
        (fun _ => ⟨trivial, fun _ => trivial⟩) (fun hallC => ?_)
      · cases vis_l <;> simp [Value.hidden, hseq.hidden_eq]
      · cases vis_l <;> simp only [Bool.false_eq_true, ↓reduceIte, Value.toBC, hto] <;>
          rcases hsplit with ⟨-, rfl⟩ | ⟨-, rfl⟩ <;> bcsub
      · have hcont := hb.anchorsContained hallC
        have hd : v_c.AnchorsDead Ξ :=
          Value.MovedContainer.anchorsDead (c := .mutBorrow ℓ α₀ α τ_p_0 τ_p v_c) hα₀ hcont
        have h := Value.MovedContainer.sequence hseq ⟨hd, hcont.2⟩
        cases vis_l <;> exact h
  | @virtualMutLoan π_l π_src α₀ α α' v v_f v_src τ_f τs Α_l P_src hr hα₀ hsplit _ _ hseq hw =>
      have hto := hseq.toBC_latest
      refine .single hr hw (by simp [Value.hidden, hseq.hidden_eq]) ?_
        (fun _ h => hseq.anchors.1 h) (fun h => hseq.anchors.2 h)
      simp only [Value.toBC, hto]
      rcases hsplit with ⟨-, rfl⟩ | ⟨-, rfl⟩ <;> bcsub
  | fakeMutLoan hr _ hw => exact .single hr hw rfl (by bcsub) (fun _ => id) id
  | cyclicMutBorrowKeep hr hw => exact .single hr hw rfl (by bcsub) (fun _ => id) id
  | @cyclicMutLoan π vis ℓ Α_c α τ_f τs hr _ hw =>
      exact .single hr hw rfl (by cases vis <;> bcsub) (fun _ _ => trivial) (fun _ => trivial)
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
        (fun _ h => hwi.anchorsDead trivial h)
        (fun h => by
          have hd := h.1
          rw [BC.LftCtx.kill_eq_of_dead hα₀] at hd
          exact ⟨hwi.anchorsDead trivial hd,
            hwi.anchorsContained hri trivial (fun _ _ => trivial) h.2⟩)
  | @pinnedMutBorrowKill π_b π_l π_src vis_l ℓ α₀ α_l α'_l τ_p_0 τ_p τ_c τ_f τs v_c v_f v_src Ω₁
      Α_l P_src hb hl hdisj hα₀ hsplit hw₀ _ _ hseq hw₁ =>
      have hto := hseq.toBC_latest
      refine .double hb hw₀ ((hw₀.read_disjoint hdisj).mpr hl) hw₁ ?_ (by bcsub) ?_
        (fun _ => ⟨trivial, fun _ => trivial⟩) (fun hallC => ?_)
      · cases vis_l <;> simp [Value.hidden, hseq.hidden_eq]
      · cases vis_l <;> simp only [Bool.false_eq_true, ↓reduceIte, Value.toBC, hto] <;>
          rcases hsplit with ⟨-, rfl⟩ | ⟨-, rfl⟩ <;> bcsub
      · have hcont := hb.anchorsContained hallC
        have hd : v_c.AnchorsDead Ξ :=
          Value.MovedContainer.anchorsDead (c := .pinnedMutBorrow ℓ α₀ τ_p_0 τ_p τ_c v_c) hα₀ hcont
        have h := Value.MovedContainer.sequence hseq ⟨hd, hcont.2⟩
        cases vis_l <;> exact h
  | @pinnedMutBorrowCyclic π_b π_l vis_l ℓ Α_c α₀ α_l α'_l τ_p_0 τ_p τ_c τ_f τs v_c v'_c hb hl
      hα₀ hsplit hwi hw =>
      have hri : Read v_c π_l (.mutLoan vis_l ℓ α₀ α_l τ_f τs) := hb.child_read rfl hl
      have hh : v'_c.hidden = v_c.hidden :=
        hwi.hidden_eq fun r hr => by rw [Read.det hr hri]; rfl
      exact .single hb hw hh (by bcsub) (fun _ h => hwi.anchorsDead trivial h)
        (fun h => by
          have hd := h.1
          rw [BC.LftCtx.kill_eq_of_dead hα₀] at hd
          exact ⟨hwi.anchorsDead trivial hd,
            hwi.anchorsContained hri trivial (fun _ _ => trivial) h.2⟩)
  | @cyclicMutBorrow π_b π_l π_src vis_l ℓ Α_c α_l β τ_p_0 τ_p τ_c_0 τ_c τ_f τs v_c v_f v_src Ω₁
      Α_l P_src hb hl hdisj hw₀ _ _ hseq hw₁ =>
      have hto := hseq.toBC_latest
      refine .double hb hw₀ ((hw₀.read_disjoint hdisj).mpr hl) hw₁ ?_
        (by bcsub) ?_
        (fun _ => ⟨trivial, fun _ => trivial⟩) (fun hallC => ?_)
      · cases vis_l <;> simp [Value.hidden, hseq.hidden_eq]
      · cases vis_l <;> simp only [Bool.false_eq_true, ↓reduceIte, Value.toBC, hto] <;> bcsub
      · have hcont := hb.anchorsContained hallC
        have h := Value.MovedContainer.sequence hseq hcont
        cases vis_l <;> exact h
  | @resBorrowKeep π res ℓ α₀ α β₀ β τ_p τ_f_0 τ_f τs hr _ _ hw =>
      exact .single hr hw rfl (by cases res <;> bcsub) (fun _ _ => trivial) (fun _ => trivial)
  | @resBorrowActivate π_l π_b π_src res_l res_b vis vis' ℓ α₀ α_b β₀ β'_l α_l β_b β_l τ_p_l
      τ_f_l τ_p_b τ_f_b_0 τ_f_b τ_s_l τ_s_b v_c v_p v_b v'_b v_l v'_l v''_l v_src Ω₁ P_src Α_b
      hl hb hα₀ hdisj _ _ hseq hvb hv'b hβ' hvis' hvl hv'l hv''l hw₀ hw₁ =>
      subst hvb hv'b hβ' hvis' hvl hv'l hv''l
      have hto := hseq.toBC_latest
      refine .double hl hw₀ ((hw₀.read_disjoint hdisj).mpr hb) hw₁ ?_ ?_ ?_
        (fun _ => ?_) (fun hallC => ?_)
      · cases res_l <;> cases res_b <;> cases vis <;> cases β_l <;>
          simp [Value.hidden, hseq.hidden_eq]
      · cases res_l <;> cases vis <;> cases β_l <;> bcsub
      · cases res_b <;> simp only [Bool.false_eq_true, ↓reduceIte, Value.toBC, hto] <;> bcsub
      · cases res_l <;> cases vis <;> cases β_l <;>
          simp [Value.AnchorsDead, Value.AnchorsContained]
      · have hcont := hl.anchorsContained hallC
        have hd₀ : v_c.AnchorsDead Ξ :=
          Value.MovedContainer.anchorsDead
            (c := .resLoan res_l ℓ α₀ α_l τ_p_l v_c vis β₀ β_l τ_f_l τ_s_l) hα₀ hcont
        obtain ⟨hc, hd⟩ := Value.MovedContainer.sequence hseq ⟨hd₀, hcont.2⟩
        have hmb : (Value.mutBorrow ℓ β₀ β_b τ_f_b_0 τ_f_b v_p).AnchorsContained Ξ :=
          ⟨(hd none).kill _, hc⟩
        cases res_b
        · exact ⟨hmb, hd⟩
        · exact ⟨hmb, hd⟩
  | @resBorrowCyclic π_l Pi_b res_l res_b vis vis' ℓ Α_c α₀ α_b β₀ β'_l α_l β_b β_l τ_p_l τ_f_l
      τ_p_b τ_f_b_0 τ_f_b τ_s_l τ_s_b v_c v'_c v_b v'_b v_l v'_l v''_l hl hrb hα₀ hvb hv'b hwi
      hβ' hvis' hvl hv'l hv''l hw =>
      subst hvb hv'b hβ' hvis' hvl hv'l hv''l
      have hh : v'_c.hidden = v_c.hidden :=
        hwi.hidden_eq fun r hr => by rw [Read.det hr hrb]; cases res_b <;> rfl
      have hv : v'_c.toBC.lifetimes ⊆ v_c.toBC.lifetimes :=
        hwi.toBC_lifetimes_mono hrb (by cases res_b <;> bcsub)
      have hwd : ∀ {K : BC.LftCtx}, v_c.AnchorsDead K → v'_c.AnchorsDead K :=
        fun hc => hwi.anchorsDead (by cases res_b <;> trivial) hc
      refine .single hl hw ?_ ?_ ?_ ?_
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
      · intro _ hc
        have hc' : v'_c.AnchorsDead _ := hwd hc
        cases res_l <;> cases vis <;> cases β_l <;> simpa [Value.AnchorsDead] using hc'
      · intro hc
        have hd := hc.1
        rw [BC.LftCtx.kill_eq_of_dead hα₀] at hd
        have hcrl : v'_c.AnchorsDead Ξ ∧ v'_c.AnchorsContained Ξ :=
          ⟨hwd hd, hwi.anchorsContained hrb (by cases res_b <;> trivial) (fun _ _ => by
            cases res_b <;> trivial) hc.2⟩
        cases res_l <;> cases vis <;> cases β_l <;>
          simpa [Value.AnchorsContained] using hcrl
  | @cyclicResBorrow π_l π_b π_src vis ℓ Α_c β₀ β β_b τ_f τ_b_0 τ_b τ_p τs τs' v_c v_p v_src Ω₁
      P_src Α_b hl hb hdisj _ _ hseq hw₀ hw₁ =>
      have hto := hseq.toBC_latest
      refine .double hl hw₀ ((hw₀.read_disjoint hdisj).mpr hb) hw₁ ?_ (by cases vis <;> bcsub) ?_
        (fun _ => ⟨trivial, fun _ => trivial⟩) (fun hallC => ?_)
      · simp [Value.hidden, hseq.hidden_eq]
      · simp only [Value.toBC, hto]
        bcsub
      · obtain ⟨hc, hd⟩ := Value.MovedContainer.sequence hseq (hl.anchorsContained hallC)
        exact ⟨⟨(hd none).kill _, hc⟩, hd⟩
  | @cyclicResBorrowMutReturn π_l π_src Pi_b vis ℓ Α_c β₀ β_l β_b β'_l τ_f τ_b_0 τ_b τ_p τs τs'
      v_c v'_c v_p v_f v'_f v_src P_src Α_l hl hrb hβ₀ hwi hseq₁ _ _ hseq₂ hβ' hv'f hw =>
      subst hβ' hv'f
      have hto := hseq₂.toBC_latest
      have hh : v'_c.hidden = v_c.hidden :=
        hwi.hidden_eq fun r hr => by rw [Read.det hr hrb]; rfl
      refine .single hl hw ?_ ?_ ?_ ?_
      · cases vis <;> simp [Value.hidden, hseq₂.hidden_eq, hseq₁.hidden_eq, hh]
      · cases vis
        · simp only [Bool.false_eq_true, ↓reduceIte, Value.toBC, hto]
          exact Finset.Subset.refl _
        · simp only [↓reduceIte]
          rcases BC.LftCtx.endLft_cases Ξ (some β_l) with h | h <;>
            simp only [Value.toBC, hto, h] <;> bcsub
      · intro _ hc
        have hc' := hseq₂.anchors.1 (hseq₁.anchors.1 (hwi.anchorsDead trivial hc))
        cases vis <;> simpa [Value.AnchorsDead] using hc'
      · intro hc
        have hc' := hseq₂.anchors.2 (hseq₁.anchors.2
          (hwi.anchorsContained hrb trivial (fun _ _ => trivial) hc.2))
        cases vis <;> simpa [Value.AnchorsContained] using hc'
  | cyclicResBorrowKeep hr _ _ hw =>
      exact .single hr hw rfl (by bcsub) (fun _ _ => trivial) (fun _ => trivial)
  | @activatedResBorrow π α α' β β' τ_p τ_f v_b hr hα hβ hw =>
      subst hα hβ
      refine .single hr hw rfl ?_ (fun _ => id) id
      rcases BC.LftCtx.endLft_cases Ξ α with h | h <;> rw [h] <;>
        rcases BC.LftCtx.endLft_cases Ξ β with h' | h' <;> rw [h'] <;> bcsub
  | @resLoanKeep π res vis ℓ α₀ β₀ α β τ_p τ_f τs v_c hr _ _ hw =>
      exact .single hr hw rfl (by cases res <;> cases vis <;> bcsub) (fun _ => id) id
  | @activatedResLoan π α α' β β' τ_p τ_c τ_f v_l hr hα hβ hw =>
      subst hα hβ
      refine .single hr hw rfl ?_ (fun _ => id) id
      rcases BC.LftCtx.endLft_cases Ξ α with h | h <;> rw [h] <;>
        rcases BC.LftCtx.endLft_cases Ξ β with h' | h' <;> rw [h'] <;> bcsub
  | enlargeCyclicSets h => exact .of_cyclicSetsEq h.cyclicSetsEq

/-- A step keeping the hidden list up to a permutation keeps `hidden_wf_end`. -/
theorem Env.HiddenEndStep.hiddenWfEnd {Γ : BC.LftCtx} {Alpha : Finset Lifetime} {Ω Ω' : Env}
    (h : Env.HiddenWfEnd Γ Alpha Ω)
    (hs : Env.HiddenEndStep ((Γ.killSet Alpha).extend Ω.hidden []) Ω Ω') :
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
  · rw [BC.LftCtx.extend_nil_congr _ hmem]
    exact hs.anchors hanc hcont
  · rw [BC.LftCtx.extend_nil_congr _ hmem]
    exact hs.contained hcont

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
