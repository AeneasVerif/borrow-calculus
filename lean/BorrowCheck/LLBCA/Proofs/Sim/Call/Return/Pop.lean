module

public import BorrowCheck.LLBCA.Proofs.Sim.Call.Entry.EntryReloc
public import BorrowCheck.LLBCA.Proofs.Typing.ForgettableToBC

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

theorem popFrame_droppable {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : BC.LftCtx} {Ω : Env}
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

/-- Held values stay outside the exiting frame's droppability obligation,
while their links participate in the full invariant and counted acyclicity. -/
theorem popFrame_invariant_held {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : BC.LftCtx}
    {held : List Value} {Ω : Env}
    (h : Env.SimInvariant D Δ Γ held Ω)
    (ha : (Env.consAnonList held Ω).BorrowDepAcyclic)
    (hc : ∀ p ∈ Ω.curFrame.bindings, Forgettable D Δ Γ ∅ false p.2) :
    Env.SimInvariant D Δ Γ held Ω.popFrame ∧
    (Env.consAnonList held Ω.popFrame).BorrowDepAcyclic := by
  have hv : (Env.consAnonList held Ω.popFrame).bindings.map Prod.snd =
      (Env.consAnonList held Ω).bindings.map Prod.snd := by
    clear h ha
    induction held with
    | nil => exact popFrame_values Ω
    | cons v held ih => exact congrArg (v :: ·) ih
  have hw := h.core.wellFormedAndLive
  have hfw : ∀ {π v}, EnvRead (Env.consAnonList held Ω) π v →
      EnvRead (Env.consAnonList held Ω.popFrame) (rootPath id π) v := by
    intro π v hr
    exact (read_of_values_eq hv).mpr hr
  have hbw : ∀ {π v}, v.loans ≠ [] → EnvRead (Env.consAnonList held Ω.popFrame) π v →
      ∃ π₀, EnvRead (Env.consAnonList held Ω) π₀ v ∧ rootPath id π₀ = π := by
    intro π v hn hr
    exact ⟨π, (read_of_values_eq hv).mp hr, rfl⟩
  have hvalues : ∀ p ∈ (Env.consAnonList held Ω.popFrame).bindings,
      ∃ q ∈ (Env.consAnonList held Ω).bindings, p.2 = q.2 := by
    intro p hp
    have hm : p.2 ∈ (Env.consAnonList held Ω).bindings.map Prod.snd := by
      rw [← hv]
      exact List.mem_map.mpr ⟨p, hp, rfl⟩
    obtain ⟨q, hq, heq⟩ := List.mem_map.mp hm
    exact ⟨q, hq, heq.symm⟩
  have hwt : ∀ p ∈ (Env.consAnonList held Ω.popFrame).bindings,
      p.2.WellFormed D Δ Γ ∅ := by
    intro p hp
    obtain ⟨q, hq, heq⟩ := hvalues p hp
    rw [heq]
    exact hw.bindingsWf q hq
  have hlt : Env.AllValidLifetimes Γ (Env.consAnonList held Ω.popFrame) := by
    intro p hp
    obtain ⟨q, hq, heq⟩ := hvalues p hp
    rw [heq]
    exact hw.allLive q hq
  have hw' := wellFormed_relocate id hw hwt hlt hfw hbw
  have hcl' : (Env.consAnonList held Ω.popFrame).ClosedCycles :=
    closedCycles_relocate id h.closedCycles hfw hbw
  refine ⟨⟨⟨hw', popFrame_droppable hc h.core.anonDroppable, ?_⟩, hcl'⟩,
    acyclic_relocate id ha hbw⟩
  intro p hp
  exact h.core.outerFrozen p (popFrame_outer_subset Ω hp)

/-- At a fixed lifetime context, popping retains the full invariant and
    counted acyclicity once the exiting frame's values are droppable. -/
theorem popFrame_invariant {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : BC.LftCtx} {Ω : Env}
    (h : Env.SimInvariant D Δ Γ [] Ω) (ha : Ω.BorrowDepAcyclic)
    (hc : ∀ p ∈ Ω.curFrame.bindings, Forgettable D Δ Γ ∅ false p.2) :
    Env.SimInvariant D Δ Γ [] Ω.popFrame ∧ Ω.popFrame.BorrowDepAcyclic := by
  simpa only [Env.consAnonList_nil] using popFrame_invariant_held h ha hc

theorem current_droppable_of_binding_bottoms
    {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : BC.LftCtx} {Ω : Env}
    (hD : D.WellFormed)
    (hw : ∀ p ∈ Ω.bindings, p.2.WellFormed D Δ Γ ∅)
    (hd : Env.AnonDroppable D Δ Γ Ω)
    (hb : ∀ x v, (.named x, v) ∈ Ω.curFrame.bindings → ∃ τ, ToBC v (.bot τ)) :
    ∀ p ∈ Ω.curFrame.bindings, Forgettable D Δ Γ ∅ false p.2 := by
  rintro ⟨b, v⟩ hp
  have hm := Env.mem_bindings_of_mem_curFrame hp
  cases b with
  | anon => exact hd hm rfl
  | named x =>
      obtain ⟨τ, ht⟩ := hb x v hp
      exact Forgettable.of_toBC hD (hw _ hm) ht (.bot rfl)

/-- The BC bottom facts after moving the output give the concrete
    droppability required by pop; virtual retained values are not discarded. -/
theorem current_droppable_of_named_bottoms
    {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : BC.LftCtx} {Ω : Env}
    (hw : Env.WellFormed D Δ Γ Ω) (hd : Env.AnonDroppable D Δ Γ Ω)
    (hb : ∀ x v, (.named x, v) ∈ Ω.curFrame.bindings → ∃ τ, ToBC v (.bot τ)) :
    ∀ p ∈ Ω.curFrame.bindings, Forgettable D Δ Γ ∅ false p.2 := by
  exact current_droppable_of_binding_bottoms hw.declsWf hw.bindingsWf hd hb

end BorrowCheck.LLBCA.Call

end
