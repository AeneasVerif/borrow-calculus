module

public import BorrowCheck.LLBCA.Proofs.Sim.Call.Entry.EntryReloc
public import BorrowCheck.LLBCA.Proofs.Typing.ForgettableToBC
public import BorrowCheck.LLBCA.Proofs.Sim.Environment.HiddenConsAnon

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

theorem popFrame_droppable {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx} {Ω : Env}
    (hcur : ∀ p ∈ Ω.curFrame.bindings, Forgettable₀ D Δ (.ext Γ) ∅ false p.2)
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
              have hv₀ : Forgettable₀ D Δ (.ext Γ) ∅ false v₀ :=
                hcur (b₀, v₀) (by simp [Env.curFrame, Env.bindings])
              have hc : ∀ p ∈ (Env.mk es).curFrame.bindings,
                  Forgettable₀ D Δ (.ext Γ) ∅ false p.2 := by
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
    cmbContent := fun hr => by
      obtain ⟨π', vis, α, f, fs, hr', hty⟩ := hw.cmbContent (back hr)
      exact ⟨π', vis, α, f, fs, forward hr', hty⟩
    crlContent := fun hr => by
      obtain ⟨π', β', f₀', f', p, fs', hr', hty⟩ := hw.crlContent (back hr)
      exact ⟨π', β', f₀', f', p, fs', forward hr', hty⟩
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
    obtain ⟨π_l, vis, β, v_l, hr', hle, U, hαU, hU, hsub⟩ := hw.sbToSl (back hr)
    exact ⟨π_l, vis, β, v_l, forward hr', hle, U, hαU,
      hU.relocateAll fun hr => ⟨_, forward hr⟩, hsub⟩
  · intro p hp
    obtain ⟨q, hq, he⟩ := values hp
    rw [he]
    exact hw.allLive q hq

private theorem hiddenOf_of_values_eq {Ω Ω' : Env}
    (hv : Ω'.bindings.map Prod.snd = Ω.bindings.map Prod.snd) :
    Ω'.hiddenOf = Ω.hiddenOf := by
  have key : ∀ (l : List (Binder × Value)),
      l.foldl (fun acc bv => acc + bv.2.hiddenOf) (0 : Multiset Lifetime) =
        (l.map Prod.snd).foldl (fun acc v => acc + v.hiddenOf) 0 := by
    intro l
    rw [List.foldl_map]
  simp only [Env.hiddenOf]
  rw [key, key, hv]

/-- `hidden_wf` depends only on the values of the environment and on its named
    bindings. -/
private theorem hiddenWf_of_values_eq {D : BC.DeclCtx} {Γ : LftCtx} {Ω Ω' : Env}
    (hv : Ω'.bindings.map Prod.snd = Ω.bindings.map Prod.snd)
    (hnamed : ∀ x w, (.named x, w) ∈ Ω'.bindings → (.named x, w) ∈ Ω.bindings)
    (h : HiddenWf D Γ Ω) : HiddenWf D Γ Ω' := by
  obtain ⟨hdecl, ⟨hnodup, hdisj, hsub⟩, hnamedH⟩ := h
  refine ⟨fun π T n cons αs τs vs ηs hr =>
      hdecl π T n cons αs τs vs ηs ((read_of_values_eq hv).mp hr),
    ⟨fun π T n cons αs τs vs ηs hr =>
      hnodup π T n cons αs τs vs ηs ((read_of_values_eq hv).mp hr),
    fun π π' T T' n n' cons cons' αs αs' τs τs' vs vs' ηs ηs' hr hr' hne =>
      hdisj π π' T T' n n' cons cons' αs αs' τs τs' vs vs' ηs ηs'
        ((read_of_values_eq hv).mp hr) ((read_of_values_eq hv).mp hr') hne,
    (hiddenOf_of_values_eq hv).symm ▸ hsub⟩,
    fun x w hm => hnamedH x w (hnamed x w hm)⟩

/-- `hidden_constraints_valid` depends only on the values and the anonymous bindings of the
    environment. -/
private theorem hiddenConstraintsValid_of_values_eq {Γ : LftCtx} {Ω Ω' : Env}
    (hv : Ω'.bindings.map Prod.snd = Ω.bindings.map Prod.snd)
    (hanon : ∀ {w : Value}, (.anon, w) ∈ Ω.bindings → (.anon, w) ∈ Ω'.bindings)
    (h : HiddenConstraintsValid Γ Ω) : HiddenConstraintsValid Γ Ω' :=
  HiddenConstraintsValid.of_allReads (fun {π _} hr => ⟨π, (read_of_values_eq hv).mpr hr⟩) hanon h

/-- Popping a frame keeps the anonymous bindings. -/
private theorem popFrame_anon (Ω : Env) :
    ∀ w, (.anon, w) ∈ Ω.bindings → (.anon, w) ∈ Ω.popFrame.bindings := by
  cases Ω with
  | mk es =>
      induction es with
      | nil =>
          intro w hm
          simp [Env.bindings] at hm
      | cons e es ih =>
          cases e with
          | frame =>
              intro w hm
              simpa [Env.popFrame, Env.popFrameElems, Env.bindings] using hm
          | binding b v =>
              intro w hm
              simp only [Env.bindings, List.filterMap_cons, List.mem_cons] at hm
              simp only [Env.popFrame, Env.popFrameElems, Env.bindings, List.filterMap_cons,
                List.mem_cons]
              rcases hm with he | hm
              · obtain ⟨-, rfl⟩ := Prod.mk.inj he
                exact Or.inl rfl
              · exact Or.inr (ih w hm)

/-- Popping a frame anonymizes the current frame, so its named bindings were
    already named bindings. -/
private theorem popFrame_named (Ω : Env) :
    ∀ x w, (.named x, w) ∈ Ω.popFrame.bindings → (.named x, w) ∈ Ω.bindings := by
  cases Ω with
  | mk es =>
      induction es with
      | nil =>
          intro x w hm
          simp [Env.popFrame, Env.popFrameElems, Env.bindings] at hm
      | cons e es ih =>
          cases e with
          | frame =>
              intro x w hm
              simpa [Env.popFrame, Env.popFrameElems, Env.bindings] using hm
          | binding b v =>
              intro x w hm
              have hm' : (.named x, w) ∈ (Env.mk es).popFrame.bindings := by
                simpa [Env.popFrame, Env.popFrameElems, Env.bindings] using hm
              have hin := ih x w hm'
              simp only [Env.bindings, List.filterMap_cons, List.mem_cons] at hin ⊢
              exact Or.inr hin

/-- Held values stay outside the exiting frame's droppability obligation,
while their links participate in the full invariant and counted acyclicity. -/
theorem popFrame_invariant_held {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx}
    {held : List Value} {Ω : Env}
    (h : Env.SimInvariant D Δ Γ held Ω)
    (hc : ∀ p ∈ Ω.curFrame.bindings, Forgettable₀ D Δ (.ext Γ) ∅ false p.2) :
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
  have hnamed : ∀ x w, (.named x, w) ∈ (Env.consAnonList held Ω.popFrame).bindings →
      (.named x, w) ∈ (Env.consAnonList held Ω).bindings := by
    intro x w hm
    simp only [Env.bindings_consAnonList, List.mem_append, List.mem_map] at hm ⊢
    rcases hm with ⟨_, _, he⟩ | hm
    · cases he
    · exact Or.inr (popFrame_named Ω x w hm)
  refine ⟨⟨hw', popFrame_droppable hc h.core.anonDroppable, ?_⟩, hcl',
    acyclic_relocate id h.borrowDepAcyclic hbw, hiddenWf_of_values_eq hv hnamed h.hiddenWf,
    hiddenConstraintsValid_of_values_eq hv (fun hm => by
      simp only [Env.bindings_consAnonList, List.mem_append] at hm ⊢
      rcases hm with hm | hm
      · exact Or.inl hm
      · exact Or.inr (popFrame_anon Ω _ hm)) h.hiddenConstraintsValid,
    h.cyclicSetsCovered.of_envRead_iff (read_of_values_eq hv),
    h.shcClosed.of_read_imp (fun hr => ⟨_, (read_of_values_eq hv).mp hr⟩)⟩
  intro p hp
  exact h.core.outerFrozen p (popFrame_outer_subset Ω hp)

/-- At a fixed lifetime context, popping retains the full invariant and
    counted acyclicity once the exiting frame's values are droppable. -/
theorem popFrame_invariant {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx} {Ω : Env}
    (h : Env.SimInvariant D Δ Γ [] Ω)
    (hc : ∀ p ∈ Ω.curFrame.bindings, Forgettable₀ D Δ (.ext Γ) ∅ false p.2) :
    Env.SimInvariant D Δ Γ [] Ω.popFrame := by
  simpa only [Env.consAnonList_nil] using popFrame_invariant_held h hc

theorem current_droppable_of_binding_bottoms
    {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx} {Ω : Env}
    (hD : D.WellFormed)
    (hw : ∀ p ∈ Ω.bindings, p.2.WellFormed D Δ Γ ∅)
    (hd : Env.AnonDroppable D Δ Γ Ω)
    (hb : ∀ x v, (.named x, v) ∈ Ω.curFrame.bindings → ∃ τ, v.toBC = .bot τ)
    (hdist : ∀ p ∈ Ω.bindings, p.2.HiddenDistinct)
    (hhid : ∀ p ∈ Ω.bindings, ∀ a ∈ p.2.hiddenOf, a ∈ Γ.hidden) :
    ∀ p ∈ Ω.curFrame.bindings, Forgettable₀ D Δ (.ext Γ) ∅ false p.2 := by
  rintro ⟨b, v⟩ hp
  have hm := Env.mem_bindings_of_mem_curFrame hp
  cases b with
  | anon => exact hd hm rfl
  | named x =>
      obtain ⟨τ, ht⟩ := hb x v hp
      exact Forgettable.of_toBC hD (hw _ hm) (hdist _ hm) (hhid _ hm) (fun _ h => by cases h)
        (fun a ha => by simp [BC.Value.lifetimes] at ha) ht (.bot rfl)

/-- The BC bottom facts after moving the output give the concrete
    droppability required by pop; virtual retained values are not discarded. -/
theorem current_droppable_of_named_bottoms
    {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx} {Ω : Env}
    (hw : Env.WellFormed D Δ Γ Ω)
    (hd : Env.AnonDroppable D Δ Γ Ω)
    (hb : ∀ x v, (.named x, v) ∈ Ω.curFrame.bindings → ∃ τ, v.toBC = .bot τ)
    (hdist : ∀ p ∈ Ω.bindings, p.2.HiddenDistinct)
    (hhid : ∀ p ∈ Ω.bindings, ∀ a ∈ p.2.hiddenOf, a ∈ Γ.hidden) :
    ∀ p ∈ Ω.curFrame.bindings, Forgettable₀ D Δ (.ext Γ) ∅ false p.2 := by
  exact current_droppable_of_binding_bottoms hw.declsWf hw.bindingsWf hd hb hdist hhid

end BorrowCheck.LLBCA.Call

end
