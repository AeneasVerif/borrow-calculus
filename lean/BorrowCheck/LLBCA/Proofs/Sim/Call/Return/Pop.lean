module

public import BorrowCheck.LLBCA.Proofs.Sim.Call.Entry.EntryReloc
public import BorrowCheck.LLBCA.Proofs.Typing.ForgettableToBC
public import BorrowCheck.LLBCA.Proofs.Sim.Environment.FramingRule

@[expose] public section

namespace BorrowCheck.LLBCA.Call

theorem popFrame_values (Ω : Env) :
    Ω.popFrame.bindings.map Prod.snd = Ω.bindings.map Prod.snd := by
  cases Ω with
  | mk es =>
      induction es with
      | nil => rfl
      | cons e es ih =>
          cases e with
          | frame => rfl
          | binding b v =>
              change v :: (Env.mk es).popFrame.bindings.map Prod.snd =
                v :: (Env.mk es).bindings.map Prod.snd
              exact congrArg (List.cons v) ih

theorem popFrame_image (Ω : Env) : Ω.popFrame.toBC = Ω.outFrames.toBC := by
  cases Ω with
  | mk es =>
      induction es with
      | nil => rfl
      | cons e es ih =>
          cases e with
          | frame => rfl
          | binding b v =>
              change (Env.consAnon v (Env.mk es).popFrame).toBC =
                (Env.mk es).outFrames.toBC
              simpa only [Env.toBC, Env.curFrame_consAnon, Env.bindings_consAnon,
                bindingsToBC, List.filterMap_cons] using ih

theorem popFrame_outer_subset (Ω : Env) :
    Ω.popFrame.outFrames.bindings ⊆ Ω.outFrames.bindings := by
  cases Ω with
  | mk es =>
      induction es with
      | nil => simp [Env.popFrame, Env.popFrameElems, Env.outFrames, Env.bindings]
      | cons e es ih =>
          cases e with
          | frame =>
              intro p hp
              exact Env.mem_bindings_of_mem_outFrames hp
          | binding b v =>
              exact ih

theorem popFrame_named_mem (Ω : Env) {x : String} {v : Value}
    (h : (BC.Binder.named x, v) ∈ Ω.popFrame.bindings) :
    (BC.Binder.named x, v) ∈ Ω.bindings := by
  cases Ω with
  | mk es =>
      induction es with
      | nil => exact h
      | cons e es ih =>
          cases e with
          | frame =>
              change (BC.Binder.named x, v) ∈ (Env.mk es).bindings at h
              exact h
          | binding b w =>
              change (BC.Binder.named x, v) ∈ (Env.consAnon w (Env.mk es).popFrame).bindings at h
              simp only [Env.bindings_consAnon, List.mem_cons, Prod.mk.injEq, reduceCtorEq,
                false_and, false_or] at h
              change (BC.Binder.named x, v) ∈ (EnvElem.binding b w :: es).filterMap _
              simp only [List.filterMap_cons, List.mem_cons]
              exact Or.inr (ih h)

theorem popFrame_droppable {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx} {Ω : Env}
    (hcur : ∀ p ∈ Ω.curFrame.bindings, Forgettable D Δ Γ ∅ false p.2)
    (hdrop : Env.AnonDroppable D Δ Γ Ω) :
    Env.AnonDroppable D Δ Γ Ω.popFrame := by
  cases Ω with
  | mk es =>
      induction es with
      | nil =>
          intro b v hm hb
          simp [Env.popFrame, Env.popFrameElems, Env.bindings] at hm
      | cons e es ih =>
          cases e with
          | frame =>
              intro b v hm hb
              exact hdrop hm hb
          | binding b₀ v₀ =>
              have hv₀ : Forgettable D Δ Γ ∅ false v₀ :=
                hcur (b₀, v₀) (by simp [Env.curFrame, Env.bindings])
              have hc : ∀ p ∈ (Env.mk es).curFrame.bindings,
                  Forgettable D Δ Γ ∅ false p.2 := by
                intro p hp
                apply hcur p
                change p ∈ (b₀, v₀) :: (Env.mk es).curFrame.bindings
                exact List.mem_cons_of_mem _ hp
              have hd : Env.AnonDroppable D Δ Γ (Env.mk es) := by
                intro b v hm hb
                apply hdrop ?_ hb
                change (b, v) ∈ (b₀, v₀) :: (Env.mk es).bindings
                exact List.mem_cons_of_mem _ hm
              have ht : Env.AnonDroppable D Δ Γ (Env.mk es).popFrame := ih hc hd
              intro b v hm hb
              change (b, v) ∈ (.anon, v₀) :: (Env.mk es).popFrame.bindings at hm
              rcases List.mem_cons.mp hm with heq | hm
              · cases heq
                exact hv₀
              · exact ht hm hb

private theorem read_of_values_eq {Ω Ω' : Env}
    (h : Ω'.bindings.map Prod.snd = Ω.bindings.map Prod.snd) {π : Path} {v : Value} :
    EnvRead Ω' π v ↔ EnvRead Ω π v := by
  have hl : Ω'.lookup π.pos = Ω.lookup π.pos := by
    simpa [Env.lookup] using congrArg (fun vs => vs[π.pos]?) h
  constructor
  · intro hr
    cases hr with
    | base hlookup hread => exact .base (hl.symm.trans hlookup) hread
  · intro hr
    cases hr with
    | base hlookup hread => exact .base (hl.trans hlookup) hread

/-- Equality of the complete physical value list preserves every environment
    obligation, including symbolic agreement in hidden and held values. -/
private theorem wellFormed_of_values_eq {D : BC.DeclCtx} {Δ : TyVarCtx}
    {Γ : LftCtx} {Ω Ω' : Env}
    (hv : Ω'.bindings.map Prod.snd = Ω.bindings.map Prod.snd)
    (hw : Env.WellFormedAndLive D Δ Γ Ω) :
    Env.WellFormedAndLive D Δ Γ Ω' := by
  have back {π : Path} {v : Value} (hr : EnvRead Ω' π v) : EnvRead Ω π v :=
    (read_of_values_eq hv).mp hr
  have forward {π : Path} {v : Value} (hr : EnvRead Ω π v) : EnvRead Ω' π v :=
    (read_of_values_eq hv).mpr hr
  have values {p : Binder × Value} (hp : p ∈ Ω'.bindings) :
      ∃ q ∈ Ω.bindings, p.2 = q.2 := by
    have hm : p.2 ∈ Ω.bindings.map Prod.snd := by
      rw [← hv]
      exact List.mem_map.mpr ⟨p, hp, rfl⟩
    obtain ⟨q, hq, he⟩ := List.mem_map.mp hm
    exact ⟨q, hq, he.symm⟩
  refine {
    declsWf := hw.declsWf
    tyVarsWf := hw.tyVarsWf
    bindingsWf := ?_
    mlToMb := ?_
    mbToMl := ?_
    cmlToCmb := ?_
    cmbToCml := ?_
    rlToRb := ?_
    rbToRl := ?_
    crlToCrb := ?_
    crbToCrl := ?_
    loanUnique := ?_
    borrowUnique := ?_
    sbToSl := ?_
    symbolicAgreement := fun h₀ h₁ => hw.symbolicAgreement (back h₀) (back h₁)
    symbolicConditionalAgreement := fun h₀ h₁ =>
      hw.symbolicConditionalAgreement (back h₀) (back h₁)
    conditionalAgreement := fun h₀ h₁ =>
      hw.conditionalAgreement (back h₀) (back h₁)
    allLive := ?_ }
  · intro p hp
    obtain ⟨q, hq, he⟩ := values hp
    rw [he]
    exact hw.bindingsWf q hq
  · intro π vis ℓ α₀ α f fs hr
    obtain ⟨π', β₀, β, p₀, p, v, hr', hrel⟩ := hw.mlToMb (back hr)
    exact ⟨π', β₀, β, p₀, p, v, forward hr', hrel⟩
  · intro π ℓ α₀ α p₀ p v hr
    obtain ⟨π', vis, β₀, β, f, fs, hr', hrel⟩ := hw.mbToMl (back hr)
    exact ⟨π', vis, β₀, β, f, fs, forward hr', hrel⟩
  · intro π vis ℓ Α_c α f fs hr
    obtain ⟨π', β, p₀, p, c₀, c, v, hr', hty⟩ := hw.cmlToCmb (back hr)
    exact ⟨π', β, p₀, p, c₀, c, v, forward hr', hty⟩
  · intro π ℓ Α_c β p₀ p c₀ c v hr
    obtain ⟨π', vis, α, f, fs, hr', hty⟩ := hw.cmbToCml (back hr)
    exact ⟨π', vis, α, f, fs, forward hr', hty⟩
  · intro π res vis ℓ α₀ β₀ β α p f fs v hr
    obtain ⟨π', res', α', β', p', f₀', f', fs', hr', hp, hf⟩ := hw.rlToRb (back hr)
    exact ⟨π', res', α', β', p', f₀', f', fs', forward hr', hp, hf⟩
  · intro π res ℓ α₀ α β₀ β p f₀ f fs hr
    obtain ⟨π', res', vis, α', β', p', f', fs', v, hr', hp, hf⟩ := hw.rbToRl (back hr)
    exact ⟨π', res', vis, α', β', p', f', fs', v, forward hr', hp, hf⟩
  · intro π vis ℓ Α_c β₀ β f fs v hr
    obtain ⟨π', β', f₀', f', p, fs', hr', hty, hf⟩ := hw.crlToCrb (back hr)
    exact ⟨π', β', f₀', f', p, fs', forward hr', hty, hf⟩
  · intro π ℓ Α_c β₀ β f₀ f p fs hr
    obtain ⟨π', vis, β', f', fs', v, hr', hty, hf⟩ := hw.crbToCrl (back hr)
    exact ⟨π', vis, β', f', fs', v, forward hr', hty, hf⟩
  · intro π π' ℓ v v' hr hr' hi hi'
    exact hw.loanUnique (back hr) (back hr') hi hi'
  · intro π π' ℓ v v' hr hr' hi hi'
    exact hw.borrowUnique (back hr) (back hr') hi hi'
  · intro π ℓ α₀ τ₀ α τ hr
    obtain ⟨π_l, vis, β, v_l, hr', hle, hsub⟩ := hw.sbToSl (back hr)
    exact ⟨π_l, vis, β, v_l, forward hr', hle, hsub⟩
  · intro p hp
    obtain ⟨q, hq, he⟩ := values hp
    rw [he]
    exact hw.allLive q hq

/-- `lists(Ω)` only depends on the values of the bindings. -/
theorem Env.hiddenLists_eq_of_values_eq {Ω Ω' : Env}
    (hv : Ω'.bindings.map Prod.snd = Ω.bindings.map Prod.snd) :
    Ω'.hiddenLists = Ω.hiddenLists := by
  have key : ∀ {A B : Env}, B.bindings.map Prod.snd = A.bindings.map Prod.snd →
      B.hiddenLists ⊆ A.hiddenLists := by
    intro A B hAB η hη
    obtain ⟨p, hp, hηp⟩ := Env.mem_hiddenLists.mp hη
    have hmem : p.2 ∈ A.bindings.map Prod.snd := hAB ▸ List.mem_map_of_mem hp
    obtain ⟨q, hq, hqp⟩ := List.mem_map.mp hmem
    exact Env.mem_hiddenLists.mpr ⟨q, hq, hqp ▸ hηp⟩
  exact Finset.Subset.antisymm (key hv) (key hv.symm)

/-- **The framing rule (held form) transports across a frame pop.** -/
theorem Env.OuterFramesViewFrozen.popFrame_held {Γ : LftCtx} {held : List Value} {Ω : Env}
    (h : Env.OuterFramesViewFrozen Γ (Env.consAnonList held Ω)) :
    Env.OuterFramesViewFrozen Γ (Env.consAnonList held Ω.popFrame) := by
  have hv : (Env.consAnonList held Ω.popFrame).bindings.map Prod.snd =
      (Env.consAnonList held Ω).bindings.map Prod.snd := by
    clear h
    induction held with
    | nil => exact popFrame_values Ω
    | cons v held ih => exact congrArg (v :: ·) ih
  refine h.of_subset (subset_refl _)
    (Finset.sdiff_subset_sdiff (subset_refl _) (Env.hiddenLists_eq_of_values_eq hv).le) ?_
  intro x v hmem
  rw [Env.outFrames_consAnonList] at hmem ⊢
  exact popFrame_outer_subset Ω hmem

/-- `Env.OuterFramesViewFrozen.popFrame_held` for the third conjunct of the framing rule. -/
theorem Env.OuterFramesInitsKept.popFrame_held {Γ : LftCtx} {held : List Value} {Ω : Env}
    (h : Env.OuterFramesInitsKept Γ (Env.consAnonList held Ω)) :
    Env.OuterFramesInitsKept Γ (Env.consAnonList held Ω.popFrame) := by
  have hv : (Env.consAnonList held Ω.popFrame).bindings.map Prod.snd =
      (Env.consAnonList held Ω).bindings.map Prod.snd := by
    clear h
    induction held with
    | nil => exact popFrame_values Ω
    | cons v held ih => exact congrArg (v :: ·) ih
  refine h.of_subset (subset_refl _)
    (Finset.sdiff_subset_sdiff (subset_refl _) (Env.hiddenLists_eq_of_values_eq hv).le) ?_
  intro x v hmem
  rw [Env.outFrames_consAnonList] at hmem ⊢
  exact popFrame_outer_subset Ω hmem

/-- Held values stay outside the exiting frame's droppability obligation,
while their links participate in the full invariant and counted acyclicity. -/
theorem popFrame_invariant_held {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx}
    {held : List Value} {Ω : Env}
    (h : Env.SimInvariant D Δ Γ held Ω)
    (hc : ∀ p ∈ Ω.curFrame.bindings, Forgettable D Δ Γ ∅ false p.2) :
    Env.SimInvariant D Δ Γ held Ω.popFrame := by
  have hv : (Env.consAnonList held Ω.popFrame).bindings.map Prod.snd =
      (Env.consAnonList held Ω).bindings.map Prod.snd := by
    clear h
    induction held with
    | nil => exact popFrame_values Ω
    | cons v held ih => exact congrArg (v :: ·) ih
  have hfw : ∀ {π v}, EnvRead (Env.consAnonList held Ω) π v →
      EnvRead (Env.consAnonList held Ω.popFrame) (rootPath id π) v := by
    intro π v hr
    exact (read_of_values_eq hv).mpr hr
  have hbw : ∀ {π v}, v.loans ≠ [] → EnvRead (Env.consAnonList held Ω.popFrame) π v →
      ∃ π₀, EnvRead (Env.consAnonList held Ω) π₀ v ∧ rootPath id π₀ = π := by
    intro π v hn hr
    exact ⟨π, (read_of_values_eq hv).mp hr, rfl⟩
  have hw' := wellFormed_of_values_eq hv h.core.wellFormedAndLive
  have hcl' : (Env.consAnonList held Ω.popFrame).ClosedCycles :=
    closedCycles_relocate id h.closedCycles hfw hbw
  refine ⟨⟨hw', popFrame_droppable hc h.core.anonDroppable,
    Env.OuterFramesViewFrozen.popFrame_held h.core.outerView,
    Env.OuterFramesInitsKept.popFrame_held h.core.outerKept, ?_⟩, hcl',
    acyclic_relocate id h.borrowDepAcyclic hbw⟩
  · exact h.core.hiddenWf.transfer id Function.injective_id
      (fun hr => (read_of_values_eq hv).mp hr)
      (fun x v hm => Env.consAnonList_named_mem.mpr
        (popFrame_named_mem Ω (Env.consAnonList_named_mem.mp hm)))

/-- At a fixed lifetime context, popping retains the full invariant and
    counted acyclicity once the exiting frame's values are droppable. -/
theorem popFrame_invariant {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx} {Ω : Env}
    (h : Env.SimInvariant D Δ Γ [] Ω)
    (hc : ∀ p ∈ Ω.curFrame.bindings, Forgettable D Δ Γ ∅ false p.2) :
    Env.SimInvariant D Δ Γ [] Ω.popFrame := by
  simpa only [Env.consAnonList_nil] using popFrame_invariant_held h hc

theorem current_droppable_of_binding_bottoms
    {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx} {Ω : Env}
    (hD : D.WellFormed)
    (hw : ∀ p ∈ Ω.bindings, p.2.WellFormed D Δ Γ ∅)
    {Γv : BC.LftCtx} (hval : Env.AllValidLifetimes Γv Ω)
    (hd : Env.AnonDroppable D Δ Γ Ω)
    (hfree : ∀ p ∈ Ω.bindings, p.2.ListsFree Γ.toLftCtx)
    (hb : ∀ x v, (.named x, v) ∈ Ω.curFrame.bindings → ∃ τ, v.toBC = .bot τ) :
    ∀ p ∈ Ω.curFrame.bindings, Forgettable D Δ Γ ∅ false p.2 := by
  rintro ⟨b, v⟩ hp
  have hm := Env.mem_bindings_of_mem_curFrame hp
  cases b with
  | anon => exact hd hm rfl
  | named x =>
      obtain ⟨τ, ht⟩ := hb x v hp
      exact Forgettable.of_toBC hD (hw _ hm) (hval _ hm) (hfree _ hm) ht (.bot rfl)

/-- The BC bottom facts after moving the output give the concrete
    droppability required by pop; virtual retained values are not discarded. -/
theorem current_droppable_of_named_bottoms
    {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx} {Ω : Env}
    (hw : Env.WellFormed D Δ Γ Ω) {Γv : BC.LftCtx} (hval : Env.AllValidLifetimes Γv Ω)
    (hd : Env.AnonDroppable D Δ Γ Ω) (hhid : Env.HiddenWf Γ Ω)
    (hb : ∀ x v, (.named x, v) ∈ Ω.curFrame.bindings → ∃ τ, v.toBC = .bot τ) :
    ∀ p ∈ Ω.curFrame.bindings, Forgettable D Δ Γ ∅ false p.2 := by
  exact current_droppable_of_binding_bottoms hw.declsWf hw.bindingsWf hval hd
    (fun _ hp => hhid.listsFree_of_mem hp) hb

end BorrowCheck.LLBCA.Call

end
