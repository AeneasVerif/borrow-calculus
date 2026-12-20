module

public import BorrowCheck.LLBCA.Proofs.Sim.Environment.KitSteps
public import BorrowCheck.LLBCA.Proofs.Sim.Environment.AnchorsContained
public import BorrowCheck.LLBCA.Proofs.Sim.Call.Entry.EntryReloc
public import BorrowCheck.LLBCA.Proofs.Typing.ForgettableToBC
public import BorrowCheck.LLBCA.Proofs.Sim.Environment.PinnedTransport
public import BorrowCheck.LLBCA.Proofs.Sim.Call.Frame.Stage7Fields
public import BorrowCheck.LLBCA.Proofs.Sim.Call.R2cKitB
public import BorrowCheck.LLBCA.Proofs.Sim.Environment.HeldLanded
public import BorrowCheck.LLBCA.Proofs.Sim.Environment.PromiseKit
public import BorrowCheck.LLBCA.Proofs.Sim.Environment.ViewFact107Pre
public import BorrowCheck.LLBCA.Proofs.Sim.Environment.MembersUnexposedBasic

@[expose] public section

namespace BorrowCheck.LLBCA.Call

theorem popFrame_values (Ω : Env) :
    Ω.popFrame.bindings.map Prod.snd = Ω.bindings.map Prod.snd := by
  cases Ω with
  | mk es U =>
      induction es with
      | nil => rfl
      | cons e es ih =>
          cases e with
          | frame => rfl
          | binding b v =>
              change v :: (Env.mk es U).popFrame.bindings.map Prod.snd =
                v :: (Env.mk es U).bindings.map Prod.snd
              exact congrArg (List.cons v) ih

theorem popFrame_image (Ω : Env) : Ω.popFrame.toBC = Ω.outFrames.toBC := by
  cases Ω with
  | mk es U =>
      induction es with
      | nil => rfl
      | cons e es ih =>
          cases e with
          | frame => rfl
          | binding b v =>
              change (Env.consAnon v (Env.mk es U).popFrame).toBC =
                (Env.mk es U).outFrames.toBC
              simpa only [Env.toBC, Env.curFrame_consAnon, Env.bindings_consAnon,
                bindingsToBC, List.filterMap_cons] using ih

theorem popFrame_outer_subset (Ω : Env) :
    Ω.popFrame.outFrames.bindings ⊆ Ω.outFrames.bindings := by
  cases Ω with
  | mk es U =>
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
  | mk es U =>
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
              have hc : ∀ p ∈ (Env.mk es U).curFrame.bindings,
                  Forgettable D Δ Γ ∅ false p.2 := by
                intro p hp
                apply hcur p
                change p ∈ (b₀, v₀) :: (Env.mk es U).curFrame.bindings
                exact List.mem_cons_of_mem _ hp
              have hd : Env.AnonDroppable D Δ Γ (Env.mk es U) := by
                intro b v hm hb
                apply hdrop ?_ hb
                change (b, v) ∈ (b₀, v₀) :: (Env.mk es U).bindings
                exact List.mem_cons_of_mem _ hm
              have ht : Env.AnonDroppable D Δ Γ (Env.mk es U).popFrame := ih hc hd
              intro b v hm hb
              change (b, v) ∈ (.anon, v₀) :: (Env.mk es U).popFrame.bindings at hm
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

private theorem hidden_of_values_eq {Ω Ω' : Env}
    (hv : Ω'.bindings.map Prod.snd = Ω.bindings.map Prod.snd) : Ω'.hidden = Ω.hidden := by
  have hfm : ∀ Ω₀ : Env, Ω₀.hidden = (Ω₀.bindings.map Prod.snd).flatMap Value.hidden := by
    intro Ω₀
    simp only [Env.hidden, List.flatMap_map]
  rw [hfm, hfm, hv]

theorem anchors_of_values_eq {Ω Ω' : Env}
    (hv : Ω'.bindings.map Prod.snd = Ω.bindings.map Prod.snd) : Ω'.anchors = Ω.anchors := by
  have hfm : ∀ Ω₀ : Env, Ω₀.anchors = ((Ω₀.bindings.map Prod.snd).flatMap Value.folds).flatMap
      foldAnchors := by
    intro Ω₀
    simp only [Env.anchors, Env.folds, List.flatMap_map]
  rw [hfm, hfm, hv]

private theorem popFrame_named_mem {Ω : Env} {x : String} {v : Value}
    (h : (BC.Binder.named x, v) ∈ Ω.popFrame.bindings) :
    (BC.Binder.named x, v) ∈ Ω.bindings := by
  cases Ω with
  | mk es U =>
      induction es with
      | nil => simp [Env.popFrame, Env.popFrameElems, Env.bindings] at h
      | cons e es ih =>
          cases e with
          | frame =>
              simpa [Env.popFrame, Env.popFrameElems, Env.bindings] using h
          | binding b w =>
              simp only [Env.popFrame, Env.popFrameElems, Env.bindings, List.filterMap_cons,
                List.mem_cons, Prod.mk.injEq, reduceCtorEq, false_and, false_or] at h ⊢
              exact Or.inr (ih h)

/-- A binding outside the current frame keeps its binder and its value when the frame is
    popped. -/
private theorem popFrame_getElem?_outside {Ω : Env} {i : Nat} {p : Binder × Value}
    (hi : Ω.curFrame.bindings.length ≤ i) (h : Ω.bindings[i]? = some p) :
    Ω.popFrame.bindings[i]? = some p := by
  cases Ω with
  | mk es U =>
      induction es generalizing i with
      | nil => simp [Env.bindings] at h
      | cons e es ih =>
          cases e with
          | frame =>
              simpa [Env.popFrame, Env.popFrameElems, Env.bindings] using h
          | binding b w =>
              cases i with
              | zero => simp [Env.curFrame, Env.bindings] at hi
              | succ i =>
                  have hi' : (Env.mk es U).curFrame.bindings.length ≤ i := by
                    simpa [Env.curFrame, Env.bindings] using hi
                  have h' : (Env.mk es U).bindings[i]? = some p := by
                    simpa [Env.bindings] using h
                  simpa [Env.popFrame, Env.popFrameElems, Env.bindings] using ih hi' h'

/-- A named binding of the popped environment is the binding at the same position before the
    pop. -/
private theorem popFrame_named_getElem? {Ω : Env} {i : Nat} {x : String} {v : Value}
    (h : Ω.popFrame.bindings[i]? = some (BC.Binder.named x, v)) :
    Ω.bindings[i]? = some (BC.Binder.named x, v) := by
  cases Ω with
  | mk es U =>
      induction es generalizing i with
      | nil => simp [Env.popFrame, Env.popFrameElems, Env.bindings] at h
      | cons e es ih =>
          cases e with
          | frame =>
              simpa [Env.popFrame, Env.popFrameElems, Env.bindings] using h
          | binding b w =>
              cases i with
              | zero => simp [Env.popFrame, Env.popFrameElems, Env.bindings] at h
              | succ i =>
                  have h' : (Env.mk es U).popFrame.bindings[i]? = some (BC.Binder.named x, v) := by
                    simpa [Env.popFrame, Env.popFrameElems, Env.bindings] using h
                  simpa [Env.bindings] using ih h'

/-- Popping a frame only grows the current frame. -/
private theorem curFrame_length_le_popFrame (Ω : Env) :
    Ω.curFrame.bindings.length ≤ Ω.popFrame.curFrame.bindings.length := by
  cases Ω with
  | mk es U =>
      induction es with
      | nil => simp [Env.curFrame, Env.popFrame, Env.popFrameElems, Env.bindings]
      | cons e es ih =>
          cases e with
          | frame => simp [Env.curFrame, Env.bindings]
          | binding b w =>
              simpa [Env.curFrame, Env.popFrame, Env.popFrameElems, Env.bindings] using ih

/-- The bindings outside the current frame of the popped environment are kept at their
    positions (round m9). -/
private theorem popFrame_outer_getElem? (Ω : Env) {j : Nat}
    (hj : Ω.popFrame.curFrame.bindings.length ≤ j) : Ω.popFrame.bindings[j]? = Ω.bindings[j]? := by
  cases Ω with
  | mk es U =>
      induction es generalizing j with
      | nil => simp [Env.popFrame, Env.popFrameElems, Env.bindings]
      | cons e es ih =>
          cases e with
          | frame => simp [Env.popFrame, Env.popFrameElems, Env.bindings]
          | binding b w =>
              cases j with
              | zero => simp [Env.curFrame, Env.popFrame, Env.popFrameElems, Env.bindings] at hj
              | succ j =>
                  have hj' : (Env.mk es U).popFrame.curFrame.bindings.length ≤ j := by
                    simpa [Env.curFrame, Env.popFrame, Env.popFrameElems, Env.bindings] using hj
                  simpa [Env.popFrame, Env.popFrameElems, Env.bindings] using ih hj'

/-- **The kill-step fields across a step whose outer positions are outer positions of the source
    with the same bindings** (round m9: the frame pop, which merges the current frame into the
    next; generalizes `Env.OuterProtKillForms.sameOuter_tuD`). -/
theorem Env.OuterProtKillForms.outerSub_pop {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : BC.LftCtx}
    {E E' : Env} (h : Env.OuterProtKillForms D Δ Γ E)
    (hs : ∀ j, E'.curFrame.bindings.length ≤ j →
      E.curFrame.bindings.length ≤ j ∧ E'.bindings[j]? = E.bindings[j]?)
    (hH : ∀ a, a ∈ E'.hidden ↔ a ∈ E.hidden) (hA : ∀ p, p ∈ E'.anchors ↔ p ∈ E.anchors)
    (hU : E'.upConstraints = E.upConstraints := by rfl) :
    Env.OuterProtKillForms D Δ Γ E' := by
  have hK : Env.hctx Γ E' = Env.hctx Γ E := Env.hctx_congr hH hA hU
  have hP : Env.prot Γ E' = Env.prot Γ E := Env.prot_congr_perm rfl hA
  have hF : Env.frz Γ E' = Env.frz Γ E := by
    unfold Env.frz
    exact Finset.Subset.antisymm
      (Env.reach_mono_of_anchors subset_rfl fun p hp => (hA p).mp hp)
      (Env.reach_mono_of_anchors subset_rfl fun p hp => (hA p).mpr hp)
  intro π_b ℓ α₀ a τ_p_0 τ_p w hr hfold ho hvis hh hp hnf
  obtain ⟨hle, hb⟩ := hs _ ho
  have hread : ∀ {ρ : Path} {y : Value}, ρ.pos = π_b.pos → (EnvRead E' ρ y ↔ EnvRead E ρ y) :=
    fun hρ => by rw [EnvRead.iff_bindings, EnvRead.iff_bindings, hρ, hb]
  rw [hK]
  rw [hP] at hp
  rw [hF] at hnf
  refine h π_b ℓ α₀ a τ_p_0 τ_p w ((hread rfl).mp hr) ?_ hle ?_
    (List.mem_toFinset.mpr ((hH α₀).mp (List.mem_toFinset.mp hh))) hp hnf
  · rintro ⟨π_f, e, S, T, n, αs, τs, υs, ηs, ζ, φ, hpos, hprojs, hrQ, hm⟩
    refine hfold ⟨π_f, e, S, T, n, αs, τs, υs, ηs, ζ, φ, hpos, hprojs,
      (hread hpos).mpr hrQ, ?_⟩
    rwa [Env.chain_congr_perm hH hA α₀]
  · rintro ⟨x, v, hv, hvv⟩
    exact hvis ⟨x, v, by rw [hb]; exact hv, hvv⟩

/-- **P2-K-H across a step whose outer positions are outer positions of the source with the same
    bindings** (round m287A; twin of `Env.OuterProtKillForms.outerSub_pop`). -/
theorem Env.OuterProtKillFormsH_m281I.outerSub_pop {D : BC.DeclCtx} {Δ : TyVarCtx}
    {Γ : BC.LftCtx} {E E' : Env} (h : Env.OuterProtKillFormsH_m281I D Δ Γ E)
    (hs : ∀ j, E'.curFrame.bindings.length ≤ j →
      E.curFrame.bindings.length ≤ j ∧ E'.bindings[j]? = E.bindings[j]?)
    (hH : ∀ a, a ∈ E'.hidden ↔ a ∈ E.hidden) (hA : ∀ p, p ∈ E'.anchors ↔ p ∈ E.anchors)
    (hU : E'.upConstraints = E.upConstraints := by rfl) :
    Env.OuterProtKillFormsH_m281I D Δ Γ E' := by
  have hK : Env.hctx Γ E' = Env.hctx Γ E := Env.hctx_congr hH hA hU
  have hP : Env.prot Γ E' = Env.prot Γ E := Env.prot_congr_perm rfl hA
  have hF : Env.frz Γ E' = Env.frz Γ E := by
    unfold Env.frz
    exact Finset.Subset.antisymm
      (Env.reach_mono_of_anchors subset_rfl fun p hp => (hA p).mp hp)
      (Env.reach_mono_of_anchors subset_rfl fun p hp => (hA p).mpr hp)
  intro π_b ℓ α₀ a τ_p_0 τ_p w hr ho hvis ha hp hnf hne
  obtain ⟨hle, hb⟩ := hs _ ho
  have hread : ∀ {ρ : Path} {y : Value}, ρ.pos = π_b.pos → (EnvRead E' ρ y ↔ EnvRead E ρ y) :=
    fun hρ => by rw [EnvRead.iff_bindings, EnvRead.iff_bindings, hρ, hb]
  rw [hK]
  rw [hP] at hp
  rw [hF] at hnf
  refine h π_b ℓ α₀ a τ_p_0 τ_p w ((hread rfl).mp hr) hle ?_
    (List.mem_toFinset.mpr ((hH a).mp (List.mem_toFinset.mp ha))) hp hnf hne
  rintro ⟨x, v, hv, hvv⟩
  exact hvis ⟨x, v, by rw [hb]; exact hv, hvv⟩

/-- **The gate G₂ across a step whose outer positions are outer positions of the source with the
    same bindings** (round m9). -/
theorem Env.FksViewKillProt.outerSub_pop {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : BC.LftCtx}
    {E E' : Env} (h : Env.FksViewKillProt D Δ Γ E)
    (hs : ∀ j, E'.curFrame.bindings.length ≤ j →
      E.curFrame.bindings.length ≤ j ∧ E'.bindings[j]? = E.bindings[j]?)
    (hH : ∀ a, a ∈ E'.hidden ↔ a ∈ E.hidden) (hA : ∀ p, p ∈ E'.anchors ↔ p ∈ E.anchors)
    (hU : E'.upConstraints = E.upConstraints := by rfl) :
    Env.FksViewKillProt D Δ Γ E' := by
  have hK : Env.hctx Γ E' = Env.hctx Γ E := Env.hctx_congr hH hA hU
  intro π_b ℓ α₀ a τ_p_0 τ_p w hr hvis ho hh ha hf
  obtain ⟨hle, hb⟩ := hs _ ho
  have hread : EnvRead E' π_b (.mutBorrow ℓ α₀ (some a) τ_p_0 τ_p w) ↔
      EnvRead E π_b (.mutBorrow ℓ α₀ (some a) τ_p_0 τ_p w) := by
    rw [EnvRead.iff_bindings, EnvRead.iff_bindings, hb]
  rw [hK]
  refine h _ ℓ α₀ a τ_p_0 τ_p w (hread.mp hr) ?_ hle
    (List.mem_toFinset.mpr ((hH α₀).mp (List.mem_toFinset.mp hh)))
    (fun hm => ha (List.mem_toFinset.mpr ((hH a).mpr (List.mem_toFinset.mp hm)))) hf
  rintro ⟨x, v, hv, hvv⟩
  exact hvis ⟨x, v, by rw [hb]; exact hv, hvv⟩

private theorem consAnonList_popFrame (held : List Value) (Ω : Env) :
    Env.consAnonList held Ω.popFrame = (Env.consAnonList held Ω).popFrame := by
  induction held with
  | nil => rfl
  | cons w held ih =>
      change Env.consAnon w (Env.consAnonList held Ω.popFrame) =
        ⟨Env.popFrameElems (.binding .anon w :: (Env.consAnonList held Ω).elems),
          (Env.consAnonList held Ω).upConstraints⟩
      rw [ih]
      rfl

/-- **`popFrame` drops no value** (I-CHAINCUT, `reports/bc3-inv-chaincut.md` §0): the hidden
    list, the anchors and every anchor chain are unchanged. -/
theorem popFrame_chain (Ω : Env) (α₀ : Lifetime) :
    Ω.popFrame.hidden = Ω.hidden ∧ Ω.popFrame.anchors = Ω.anchors ∧
      Env.chain Ω.popFrame α₀ = Env.chain Ω α₀ := by
  have hv := popFrame_values Ω
  have hh := hidden_of_values_eq hv
  have ha := anchors_of_values_eq hv
  exact ⟨hh, ha, Env.chain_congr hh ha α₀⟩

/-- **`loans_landed` across `popFrame`** at a fixed `Γ`, with held values on top (I-CHAINCUT):
    a named binding of the popped environment is named before at the same index (the callee's
    bindings become anonymous), the current frame only grows, and the landing reads the
    environment only through anchor chains, which are unchanged. -/
theorem loansLanded_popFrame {D : BC.DeclCtx} {Γ : BC.LftCtx} {held : List Value} {Ω : Env}
    (h : Env.LoansLanded D Γ (Env.consAnonList held Ω)) :
    Env.LoansLanded D Γ (Env.consAnonList held Ω.popFrame) := by
  rw [consAnonList_popFrame]
  intro i x root P α₀ hb hl hc
  obtain ⟨hh, -, hch⟩ := popFrame_chain (Env.consAnonList held Ω) α₀
  have hc' : α₀ ∈ (Env.consAnonList held Ω).hidden ∨
      ((Env.consAnonList held Ω).curFrame.bindings.length ≤ i ∧ α₀ ∉ Γ.frozen) := by
    rcases hc with hc | ⟨hi, hf⟩
    · exact .inl (hh ▸ hc)
    · exact .inr ⟨(curFrame_length_le_popFrame _).trans hi, hf⟩
  rcases h i x root P α₀ (popFrame_named_getElem? hb) hl hc' with
    h₁ | h₁ | h₁ | ⟨Q, e, S, T, n, αs, τs, υs, ηs, ζ, φ, hP, hr, hη⟩
  · exact .inl h₁
  · exact .inr (.inl h₁)
  · exact .inr (.inr (.inl h₁))
  · refine .inr (.inr (.inr ⟨Q, e, S, T, n, αs, τs, υs, ηs, ζ, φ, hP, hr, ?_⟩))
    rw [hch]
    exact hη

/-- **The stored `loans_landed` (frames below the current one) across `popFrame`** (round m90I):
    as `loansLanded_popFrame`, for the outer clause only (an outer binding of the popped environment
    is an outer binding before). -/
theorem loansLandedOuter_popFrame_m90I {D : BC.DeclCtx} {Γ : BC.LftCtx} {held : List Value}
    {Ω : Env} (h : Env.LoansLandedOuter D Γ (Env.consAnonList held Ω)) :
    Env.LoansLandedOuter D Γ (Env.consAnonList held Ω.popFrame) := by
  rw [consAnonList_popFrame]
  intro i x root P α₀ hb hl hle hc
  obtain ⟨hh, -, hch⟩ := popFrame_chain (Env.consAnonList held Ω) α₀
  have hc' : α₀ ∈ (Env.consAnonList held Ω).hidden ∨ α₀ ∉ Γ.frozen := by
    rcases hc with hc | hf
    · exact .inl (hh ▸ hc)
    · exact .inr hf
  rcases h i x root P α₀ (popFrame_named_getElem? hb) hl
      ((curFrame_length_le_popFrame _).trans hle) hc' with
    h₁ | h₁ | h₁ | ⟨Q, e, S, T, n, αs, τs, υs, ηs, ζ, φ, hP, hr, hη⟩
  · exact .inl h₁
  · exact .inr (.inl h₁)
  · exact .inr (.inr (.inl h₁))
  · refine .inr (.inr (.inr ⟨Q, e, S, T, n, αs, τs, υs, ηs, ζ, φ, hP, hr, ?_⟩))
    rw [hch]
    exact hη

/-- **The stored `promise_landed` across `popFrame`** (round m90I), the outer clause only. -/
theorem promiseLandedOuter_popFrame_m90I {D : BC.DeclCtx} {Γ : BC.LftCtx} {held : List Value}
    {Ω : Env} (h : Env.PromiseLandedOuter D Γ (Env.consAnonList held Ω)) :
    Env.PromiseLandedOuter D Γ (Env.consAnonList held Ω.popFrame) := by
  rw [consAnonList_popFrame]
  intro i x root S ℓ α₀ α τ_p_0 τ_p w X a hb hr hle hsub hexp hl ha
  have hle' := (curFrame_length_le_popFrame (Env.consAnonList held Ω)).trans hle
  have hsub' : Env.PromiseSubject Γ (Env.consAnonList held Ω) i α₀ α := by
    rcases hsub with (h₁ | ⟨b, hbα, h₂⟩) | ⟨-, h₃⟩
    · exact .inl (.inl ((popFrame_chain (Env.consAnonList held Ω) α₀).1 ▸ h₁))
    · exact .inl (.inr ⟨b, hbα, (popFrame_chain (Env.consAnonList held Ω) b).1 ▸ h₂⟩)
    · exact .inr ⟨hle', h₃⟩
  have hc := popFrame_chain (Env.consAnonList held Ω) a
  have ha' : a ∈ (Env.consAnonList held Ω).hidden ∨ a ∉ Γ.frozen := by
    rcases ha with h₁ | h₁
    · exact .inl (hc.1 ▸ h₁)
    · exact .inr h₁
  exact (h i x root S ℓ α₀ α τ_p_0 τ_p w X a (popFrame_named_getElem? hb) hr hle' hsub' hexp hl
    ha').of_chain (by rw [hc.2.2])

/-- **`held_loans_landed` across `popFrame`**: the held values are unchanged, and so are the
    hidden lifetimes and anchor pairs the landing reads. -/
theorem heldLoansLanded_popFrame {D : BC.DeclCtx} {held : List Value} {Ω : Env}
    (h : Env.HeldLoansLanded D held Ω) : Env.HeldLoansLanded D held Ω.popFrame := by
  have hv := popFrame_values (Env.consAnonList held Ω)
  rw [← consAnonList_popFrame] at hv
  refine Env.HeldLoansLanded.of_landed (E := Env.consAnonList held Ω)
    (fun a => by rw [hidden_of_values_eq hv]) (fun p hp => by rwa [anchors_of_values_eq hv])
    fun k v P α₀ hk hl hα => h k v P α₀ hk hl hα

/-- **`promise_landed` across `popFrame`** (K11″ K-KIT): the named bindings stay at their
    indices, outside the current frame if they were, and the hidden lifetimes and anchor chains
    are kept. -/
theorem promiseLanded_popFrame {D : BC.DeclCtx} {Γ : BC.LftCtx} {held : List Value} {Ω : Env}
    (h : Env.PromiseLandedInv D Γ (Env.consAnonList held Ω)) :
    Env.PromiseLandedInv D Γ (Env.consAnonList held Ω.popFrame) := by
  rw [consAnonList_popFrame]
  refine h.of_named (fun i x root hb => ⟨i, popFrame_named_getElem? hb,
    fun hi => (curFrame_length_le_popFrame _).trans hi⟩) (fun a ha => ?_) fun a => ?_
  · rwa [(popFrame_chain (Env.consAnonList held Ω) a).1] at ha
  · rw [(popFrame_chain (Env.consAnonList held Ω) a).2.2]

/-- **`held_promise_landed` across `popFrame`**: the held values are unchanged, and so are the
    hidden lifetimes and anchor chains the promise reads. -/
theorem heldPromiseLanded_popFrame {D : BC.DeclCtx} {held : List Value} {Ω : Env}
    (h : Env.HeldPromiseLanded D held Ω) : Env.HeldPromiseLanded D held Ω.popFrame := by
  intro k v S ℓ α₀ α τ_p_0 τ_p w X a hk hr hsub hexp hl ha
  have hc := popFrame_chain (Env.consAnonList held Ω) a
  rw [consAnonList_popFrame] at hsub ha ⊢
  rw [hc.1] at hsub ha
  exact (h k v S ℓ α₀ α τ_p_0 τ_p w X a hk hr hsub hexp hl ha).of_chain (by rw [hc.2.2])

private theorem anchors_mono_pop {Ω Ω' : Env} (h : ∀ p ∈ Ω.bindings, p ∈ Ω'.bindings)
    {a : Lifetime × Lifetime} (ha : a ∈ Ω.anchors) : a ∈ Ω'.anchors := by
  simp only [Env.anchors, Env.folds, List.mem_flatMap] at ha ⊢
  obtain ⟨f, ⟨p, hp, hf⟩, ha⟩ := ha
  exact ⟨f, ⟨p, h p hp, hf⟩, ha⟩

private theorem hidden_mono_pop {Ω Ω' : Env} (h : ∀ p ∈ Ω.bindings, p ∈ Ω'.bindings)
    {x : Lifetime} (hx : x ∈ Ω.hidden) : x ∈ Ω'.hidden := by
  simp only [Env.hidden, List.mem_flatMap] at hx ⊢
  obtain ⟨p, hp, hx⟩ := hx
  exact ⟨p, h p hp, hx⟩

/-- Chains only grow when bindings are added (I-CHAINCUT `InvCC.chain_mono`). -/
theorem chain_mono_pop {Ω Ω' : Env} (h : ∀ p ∈ Ω.bindings, p ∈ Ω'.bindings) (α₀ : Lifetime) :
    Env.chain Ω α₀ ⊆ Env.chain Ω' α₀ := by
  intro ζ hζ
  rw [Env.mem_chain] at hζ ⊢
  induction hζ with
  | single hab => exact .single ⟨anchors_mono_pop h hab.1, hidden_mono_pop h hab.2⟩
  | tail _ hab ih => exact .tail ih ⟨anchors_mono_pop h hab.1, hidden_mono_pop h hab.2⟩

/-- **The chain an outer loan's landing reads inside the callee is included in the chain of the
    popped environment** (I-CHAINCUT): `Env.OuterLoansLandedD` at depth 1 reads it in
    `Ω.outFrames`, whose bindings all remain after the pop. -/
theorem chain_outFrames_sub_popFrame (Ω : Env) (α₀ : Lifetime) :
    Env.chain Ω.outFrames α₀ ⊆ Env.chain Ω.popFrame α₀ := by
  rw [(popFrame_chain Ω α₀).2.2]
  refine chain_mono_pop (fun p hp => ?_) α₀
  rw [Env.outFrames_bindings] at hp
  rw [Env.bindings_eq_curFrame_append]
  exact List.mem_append_right _ hp

/-- Equality of the complete physical value list preserves every environment
    obligation, including symbolic agreement in hidden and held values. -/
private theorem wellFormed_of_values_eq {D : BC.DeclCtx} {Δ : TyVarCtx}
    {Γ : BC.LftCtx} {Ω Ω' : Env}
    (hv : Ω'.bindings.map Prod.snd = Ω.bindings.map Prod.snd)
    (hw : Env.WellFormedAndLive D Δ Γ Ω)
    (hU : Ω'.upConstraints = Ω.upConstraints := by rfl) :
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
  have hW : Env.hctx Γ Ω' = Env.hctx Γ Ω :=
    id (Env.hctx_congr (fun _ => by rw [hidden_of_values_eq hv])
      (fun _ => by rw [anchors_of_values_eq hv]) hU)
  have hhid : Ω'.hidden = Ω.hidden := hidden_of_values_eq hv
  refine {
    declsWf := hw.declsWf
    tyVarsWf := hw.tyVarsWf
    bindingsWf := ?_
    mlToMbH := ?_
    mbToMlH := ?_
    cmlToCmbH := ?_
    cmbToCmlH := ?_
    rlToRbH := ?_
    rbToRlH := ?_
    crlToCrbH := ?_
    crbToCrlH := ?_
    loanUnique := ?_
    borrowUnique := ?_
    sbToSlH := ?_
    symbolicAgreement := fun h₀ h₁ => hw.symbolicAgreement (back h₀) (back h₁)
    symbolicConditionalAgreement := fun h₀ h₁ =>
      hw.symbolicConditionalAgreement (back h₀) (back h₁)
    conditionalAgreement := fun h₀ h₁ =>
      hw.conditionalAgreement (back h₀) (back h₁)
    allLive := ?_ }
  · simp only [hW]
    intro p hp
    obtain ⟨q, hq, he⟩ := values hp
    rw [he]
    exact hw.bindingsWf q hq
  · simp only [hW]
    intro π vis ℓ α₀ α f fs hr
    obtain ⟨π', β₀, β, p₀, p, v, hr', hrel⟩ := hw.mlToMbH (back hr)
    exact ⟨π', β₀, β, p₀, p, v,
      hr'.imp forward (Exists.imp fun _ h => forward h), hrel⟩
  · simp only [hW]
    intro π ℓ α₀ α p₀ p v hr
    obtain ⟨π', vis, β₀, β, f, fs, hr', hrel⟩ := hw.mbToMlH (back hr)
    exact ⟨π', vis, β₀, β, f, fs, forward hr', hrel⟩
  · simp only [hW]
    intro π vis ℓ Α_c α f fs hr
    obtain ⟨π', β, p₀, p, c₀, c, v, hr', hty⟩ := hw.cmlToCmbH (back hr)
    exact ⟨π', β, p₀, p, c₀, c, v, forward hr', hty⟩
  · simp only [hW]
    intro π ℓ Α_c β p₀ p c₀ c v hr
    obtain ⟨π', vis, α, f, fs, hr', hty⟩ := hw.cmbToCmlH (back hr)
    exact ⟨π', vis, α, f, fs, forward hr', hty⟩
  · simp only [hW]
    intro π res vis ℓ α₀ β₀ β α p f fs v hr
    obtain ⟨π', res', α', β', p', f₀', f', fs', hr', hp, hf⟩ := hw.rlToRbH (back hr)
    exact ⟨π', res', α', β', p', f₀', f', fs', forward hr', hp, hf⟩
  · simp only [hW]
    intro π res ℓ α₀ α β₀ β p f₀ f fs hr
    obtain ⟨π', res', vis, α', β', p', f', fs', v, hr', hp, hf⟩ := hw.rbToRlH (back hr)
    exact ⟨π', res', vis, α', β', p', f', fs', v, forward hr', hp, hf⟩
  · simp only [hW]
    intro π vis ℓ Α_c β₀ β f fs v hr
    obtain ⟨π', β', f₀', f', p, fs', hr', hty, hf⟩ := hw.crlToCrbH (back hr)
    exact ⟨π', β', f₀', f', p, fs', forward hr', hty, hf⟩
  · simp only [hW]
    intro π ℓ Α_c β₀ β f₀ f p fs hr
    obtain ⟨π', vis, β', f', fs', v, hr', hty, hf⟩ := hw.crbToCrlH (back hr)
    exact ⟨π', vis, β', f', fs', v, forward hr', hty, hf⟩
  · intro π π' ℓ v v' hr hr' hi hi'
    exact hw.loanUnique (back hr) (back hr') hi hi'
  · intro π π' ℓ v v' hr hr' hi hi'
    exact hw.borrowUnique (back hr) (back hr') hi hi'
  · simp only [hW]
    intro π ℓ α₀ τ₀ α τ hr
    obtain ⟨π_l, vis, β, v_l, hr', hle, hsub⟩ := hw.sbToSlH (back hr)
    exact ⟨π_l, vis, β, v_l, forward hr', hle, hsub⟩
  · unfold Env.AllValidLifetimes
    simp only [Value.AllValidLifetimes.hctx_iff]
    rw [hhid]
    intro p hp
    obtain ⟨q, hq, he⟩ := values hp
    rw [he]
    exact Value.AllValidLifetimes.hctx_iff.mp <| hw.allLive q hq

/-- A hidden initial lifetime of a visible mutable borrow is protected (`hidden_pinned`). -/
private theorem Env.HiddenPinned.mem_prot_of_visible {Γ : BC.LftCtx} {Ω : Env}
    (hp : Ω.HiddenPinned Γ) {π : Path} {ℓ : LoanId} {α₀ : Lifetime} {α : Option Lifetime}
    {τ_p_0 τ_p : BC.Ty} {w : Value} (hr : EnvRead Ω π (.mutBorrow ℓ α₀ α τ_p_0 τ_p w))
    (hv : Ω.VisiblePath π) (hα : α₀ ∈ Ω.hidden) : α₀ ∈ Env.prot Γ Ω := by
  obtain ⟨x, root, hget, hvis⟩ := hv
  cases hr with
  | @base root' hl hread =>
      have hroot : root' = root := by
        unfold Env.lookup at hl
        rw [hget] at hl
        exact (Option.some.inj hl).symm
      subst hroot
      exact hp x root' (List.mem_of_getElem? hget)
        (Finset.mem_inter.mpr ⟨List.mem_toFinset.mpr hα, hread.mutBorrow_initLft hvis⟩)

/-- `Env.InsideFoldedHiding.of_prefixReads` for the chain exemption, along a map that keeps the
    anchor chain. -/
private theorem Env.InsideFoldedHidingChain.of_prefixReads {Ω Ω' : Env} {π π' : Path}
    {α₀ : Lifetime}
    (hmap : ∀ (Q : PathElems) (e : PathElem) (S : PathElems) (T : String) (n : Nat)
      (αs : Option AdtHeader) (τs : List BC.Ty) (υs : List Value)
      (ηs : List Lifetime) (ζ : Option Lifetime) (φ : Bool),
      π.projs = Q ++ e :: S → EnvRead Ω ⟨π.pos, Q⟩ (.adt T n false αs τs υs ηs ζ φ) →
      ∃ Q' e' S', π'.projs = Q' ++ e' :: S' ∧
        EnvRead Ω' ⟨π'.pos, Q'⟩ (.adt T n false αs τs υs ηs ζ φ))
    (hC : ∀ η, η ∈ Env.chain Ω α₀ → η ∈ Env.chain Ω' α₀)
    (h : Ω.InsideFoldedHidingChain π α₀) : Ω'.InsideFoldedHidingChain π' α₀ := by
  obtain ⟨⟨k, Q⟩, e, S, T, n, αs, τs, υs, ηs, ζ, φ, hpos, hprojs, hr, hη⟩ := h
  simp only at hpos
  subst hpos
  obtain ⟨Q', e', S', hprojs', hr'⟩ := hmap Q e S T n αs τs υs ηs ζ φ hprojs hr
  exact ⟨⟨π'.pos, Q'⟩, e', S', T, n, αs, τs, υs, ηs, ζ, φ, rfl, hprojs', hr',
    hη.imp_right fun ⟨η, hm, hc⟩ => ⟨η, hm, hC η hc⟩⟩

/-- **The E2 family across the frame pop** (R2c, w1; route K at a fixed context `Γ`). The pop keeps
    every position, value, hidden lifetime and anchor; it only merges the exiting frame into the
    frame below (the callee's named bindings become anonymous). `dead_forms_outer` and
    `pinned_dead_forms` move as they are (an outside subject of the target is an outside subject
    of the source). (`unfit_frozen` is derived, `Env.SimInvariant.unfitFrozen`: the former residue
    R-POP-UF is gone; `dead_forms` is derived too: the former residue
    R-POP-DF is gone; its derivation, unreached, was deleted in round m215B.) -/
theorem popFrame_e2_family {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : BC.LftCtx}
    {held : List Value} {Ω : Env} (h : Env.SimInvariant D Δ Γ held Ω)
    (hkT : Env.SimKitB D Δ Γ (Env.consAnonList held Ω.popFrame)) :
    Env.SimKitH D Δ Γ held Ω.popFrame := by
  have hv : (Env.consAnonList held Ω.popFrame).bindings.map Prod.snd =
      (Env.consAnonList held Ω).bindings.map Prod.snd := by
    clear h hkT
    induction held with
    | nil => exact popFrame_values Ω
    | cons v held ih => exact congrArg (v :: ·) ih
  have hhid := hidden_of_values_eq hv
  have hanc := anchors_of_values_eq hv
  have hW : Env.hctx Γ (Env.consAnonList held Ω.popFrame) = Env.hctx Γ (Env.consAnonList held Ω) :=
    Env.hctx_congr (fun _ => by rw [hhid]) (fun _ => by rw [hanc]) (by simp)
  have hfrz : Env.frz Γ (Env.consAnonList held Ω.popFrame) =
      Env.frz Γ (Env.consAnonList held Ω) := by
    unfold Env.frz
    exact Env.prot_congr (Γ := ⟨Γ.frozen, Γ.frozen, ∅, fun _ h => h, fun c h => by simp at h⟩)
      (Γ' := ⟨Γ.frozen, Γ.frozen, ∅, fun _ h => h, fun c h => by simp at h⟩) rfl hhid hanc
  have hout : ∀ {π : Path}, (Env.consAnonList held Ω.popFrame).OutsideCurFrame π →
      (Env.consAnonList held Ω).OutsideCurFrame π := fun ho => by
    rw [consAnonList_popFrame] at ho
    exact (curFrame_length_le_popFrame _).trans ho
  have hIF : ∀ {π : Path} {α₀ : Lifetime},
      ¬ (Env.consAnonList held Ω.popFrame).InsideFoldedHidingChain π α₀ →
      ¬ (Env.consAnonList held Ω).InsideFoldedHidingChain π α₀ := fun hn hi =>
    hn (Env.InsideFoldedHidingChain.of_prefixReads
      (fun Q e S _ _ _ _ _ _ _ _ hQ hrQ => ⟨Q, e, S, hQ, (read_of_values_eq hv).mpr hrQ⟩)
      (fun η hη => by simpa only [Env.chain_congr hhid hanc] using hη) hi)
  refine ⟨hkT.pmbAnchorsHidden, hkT.phiFoldExists, .of_deadFormsOuter ?_⟩
  intro π_b ℓ α₀ τ_p_0 τ_p w hr hx ho
  rw [hW, hfrz]
  exact h.deadFormsOuter π_b ℓ α₀ τ_p_0 τ_p w ((read_of_values_eq hv).mp hr) (hIF hx) (hout ho)

private theorem popFrame_named_getElem_le? (Ω : Env) {i : Nat} {x : String} {v : Value}
    (hg : Ω.popFrame.bindings[i]? = some (.named x, v)) :
    Ω.curFrame.bindings.length ≤ i ∧ Ω.bindings[i]? = some (.named x, v) := by
  cases Ω with
  | mk es U =>
      induction es generalizing i with
      | nil => simp [Env.popFrame, Env.popFrameElems, Env.bindings] at hg
      | cons e es ih =>
          cases e with
          | frame =>
              refine ⟨Nat.zero_le i, ?_⟩
              simpa [Env.popFrame, Env.popFrameElems, Env.bindings] using hg
          | binding b w =>
              cases i with
              | zero => simp [Env.popFrame, Env.popFrameElems, Env.bindings] at hg
              | succ j =>
                  have hg' : (Env.mk es U).popFrame.bindings[j]? = some (.named x, v) := by
                    simpa [Env.popFrame, Env.popFrameElems, Env.bindings] using hg
                  obtain ⟨hle, hbg⟩ := ih hg'
                  refine ⟨?_, ?_⟩
                  · change (Env.mk es U).curFrame.bindings.length + 1 ≤ j + 1
                    omega
                  · simpa [Env.bindings] using hbg

private theorem foldedSpineAlong_of_pinnableAlong_mb {Γ : BC.LftCtx} {H : Lifetime → Prop}
    {ℓ : LoanId} {α₀ b : Lifetime} {τ_p_0 τ_p : BC.Ty} {u : Value} (hnf : b ∉ Γ.frozen) :
    ∀ {v : Value} {P : PathElems},
      Read v P (.mutBorrow ℓ α₀ (some b) τ_p_0 τ_p u) →
      v.PinnableAlong H P →
      (∀ Q name w, Read v Q (.var name w) → w.Frozen Γ) →
      v.FoldedSpineAlong P
  | _, [], _, _, _ => trivial
  | v, e :: P', hr, hp, hvar => by
      obtain ⟨c, hc, hrc⟩ := Read.cons_iff.mp hr
      have hp_c : c.PinnableAlong H P' := fun Q₁ e' Q₂ y hQ hrQ =>
        hp (e :: Q₁) e' Q₂ y (by rw [hQ]; rfl) (Read.cons_iff.mpr ⟨c, hc, hrQ⟩)
      have hvar_c : ∀ Q name w, Read c Q (.var name w) → w.Frozen Γ := fun Q name w hQ =>
        hvar (e :: Q) name w (Read.cons_iff.mpr ⟨c, hc, hQ⟩)
      have ih := foldedSpineAlong_of_pinnableAlong_mb hnf hrc hp_c hvar_c
      cases v with
      | box w =>
          cases e with
          | deref =>
              simp only [Value.childAt, Option.some.injEq] at hc
              subst hc
              exact ih
          | var | loan | cycle | bot | field _ | ifThenElse => simp [Value.childAt] at hc
      | mutBorrow _ _ _ _ _ w =>
          cases e with
          | deref =>
              simp only [Value.childAt, Option.some.injEq] at hc
              subst hc
              exact ih
          | var | loan | cycle | bot | field _ | ifThenElse => simp [Value.childAt] at hc
      | tuple vs =>
          cases e with
          | field j =>
              simp only [Value.childAt] at hc
              exact ⟨c, hc, ih⟩
          | var | deref | loan | cycle | bot | ifThenElse => simp [Value.childAt] at hc
      | adt _ _ _ _ _ vs _ _ _ =>
          cases e with
          | field j =>
              simp only [Value.childAt] at hc
              exact ⟨c, hc, ih⟩
          | var | deref | loan | cycle | bot | ifThenElse => simp [Value.childAt] at hc
      | variants _ _ _ vs _ =>
          cases e with
          | field j =>
              simp only [Value.childAt] at hc
              exact ⟨c, hc, ih⟩
          | var | deref | loan | cycle | bot | ifThenElse => simp [Value.childAt] at hc
      | fakeMutLoan _ w =>
          cases e with
          | loan =>
              simp only [Value.childAt, Option.some.injEq] at hc
              subst hc
              exact ih
          | var | deref | cycle | bot | field _ | ifThenElse => simp [Value.childAt] at hc
      | shrLoan _ _ _ w =>
          cases e with
          | loan =>
              simp only [Value.childAt, Option.some.injEq] at hc
              subst hc
              exact ih
          | var | deref | cycle | bot | field _ | ifThenElse => simp [Value.childAt] at hc
      | resLoan res _ _ _ _ w _ _ _ _ _ =>
          cases res with
          | false => exact (hp [] e P' _ rfl (.base rfl rfl) trivial).elim
          | true =>
              cases e with
              | loan =>
                  simp only [Value.childAt, Option.some.injEq] at hc
                  subst hc
                  exact ih
              | var | deref | cycle | bot | field _ | ifThenElse => simp [Value.childAt] at hc
      | activatedResLoan _ _ _ _ _ w =>
          cases e with
          | loan =>
              simp only [Value.childAt, Option.some.injEq] at hc
              subst hc
              exact ih
          | var | deref | cycle | bot | field _ | ifThenElse => simp [Value.childAt] at hc
      | activatedResBorrow _ _ _ _ w =>
          cases e with
          | loan =>
              simp only [Value.childAt, Option.some.injEq] at hc
              subst hc
              exact ih
          | var | deref | cycle | bot | field _ | ifThenElse => simp [Value.childAt] at hc
      | ifThenElse _ _ w _ _ =>
          cases e with
          | ifThenElse =>
              simp only [Value.childAt, Option.some.injEq] at hc
              subst hc
              exact ih
          | var | deref | loan | cycle | bot | field _ => simp [Value.childAt] at hc
      | var name w =>
          cases e with
          | var =>
              simp only [Value.childAt, Option.some.injEq] at hc
              subst hc
              have hfz := Value.Frozen.read (hvar [] name w (.base rfl rfl)) hrc
              exact (hnf hfz.2.1).elim
          | deref | loan | cycle | bot | field _ | ifThenElse => simp [Value.childAt] at hc
      | bot | deadMutBorrow | deadShrBorrow | pinnedMutBorrow
      | cyclicMutBorrow | cyclicResLoan | virtualMutLoan =>
          exact (hp [] e P' _ rfl (.base rfl rfl) trivial).elim
      | lit | mutLoan | cyclicMutLoan | shrBorrow | resBorrow
      | cyclicResBorrow | fnPtr =>
          simp [Value.childAt] at hc

/-- Held values stay outside the exiting frame's droppability obligation,
while their links participate in the full invariant and counted acyclicity. -/
theorem popFrame_invariant_held {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : BC.LftCtx}
    {held : List Value} {Ω : Env}
    (h : Env.SimInvariant D Δ Γ held Ω)
    (hc : ∀ p ∈ Ω.curFrame.bindings,
      Forgettable D Δ (Env.hctx Γ (Env.consAnonList held Ω)) ∅ false p.2) :
    Env.SimInvariant D Δ Γ held Ω.popFrame := by
  have hv : (Env.consAnonList held Ω.popFrame).bindings.map Prod.snd =
      (Env.consAnonList held Ω).bindings.map Prod.snd := by
    clear h hc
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
  have hU : (Env.consAnonList held Ω.popFrame).upConstraints =
      (Env.consAnonList held Ω).upConstraints := by simp
  have hw' := wellFormed_of_values_eq hv h.core.wellFormedAndLive hU
  have hcl' : (Env.consAnonList held Ω.popFrame).ClosedCycles :=
    closedCycles_relocate id h.closedCycles hfw hbw
  have hhid := hidden_of_values_eq hv
  have hW : Env.hctx Γ (Env.consAnonList held Ω.popFrame) = Env.hctx Γ (Env.consAnonList held Ω) :=
    id (Env.hctx_congr (fun _ => by rw [hhid])
      (fun _ => by rw [anchors_of_values_eq hv]) hU)
  have hnamed : ∀ x v, (BC.Binder.named x, v) ∈ (Env.consAnonList held Ω.popFrame).bindings →
      (BC.Binder.named x, v) ∈ (Env.consAnonList held Ω).bindings := by
    clear h hv hfw hbw hw' hcl' hhid hc hW hU
    intro x v hm
    induction held with
    | nil => exact popFrame_named_mem hm
    | cons w held ih =>
        simp only [Env.consAnonList, Env.consAnon, Env.bindings, List.filterMap_cons,
          List.mem_cons, Prod.mk.injEq, reduceCtorEq, false_and, false_or] at hm ⊢
        exact ih hm
  have hvals : ∀ b v, (b, v) ∈ (Env.consAnonList held Ω.popFrame).bindings →
      ∃ b', (b', v) ∈ (Env.consAnonList held Ω).bindings := by
    intro b v hm
    have hm' : v ∈ (Env.consAnonList held Ω).bindings.map Prod.snd := by
      rw [← hv]
      exact List.mem_map.mpr ⟨(b, v), hm, rfl⟩
    obtain ⟨⟨b', v'⟩, hq, he⟩ := List.mem_map.mp hm'
    exact ⟨b', by simpa [← he] using hq⟩
  have hhw : Env.HiddenWf Γ (Env.consAnonList held Ω.popFrame) := by
    obtain ⟨hnd, hdisj, hnm, hanc⟩ := h.hiddenWf
    refine ⟨hhid ▸ hnd, hhid ▸ hdisj, fun x v hm => hhid ▸ hnm x v (hnamed x v hm), ?_⟩
    intro b v hm
    obtain ⟨b', hq⟩ := hvals b v hm
    exact hanc b' v hq
  have hpl : Env.PinnedLinks D Δ Γ (Env.consAnonList held Ω.popFrame) := by
    intro π_b ℓ α₀ β_c τ_p_0 τ_p τ_c v_c hr
    obtain ⟨π₀, hr₀, rfl⟩ := hbw (by simp [Value.loans]) hr
    obtain ⟨π_l, vis, α_l, τ_f, τs, hl, hsub, hty⟩ := h.pinnedLinks _ _ _ _ _ _ _ _ hr₀
    refine ⟨rootPath id π_l, vis, α_l, τ_f, τs, hfw hl, ?_, ?_⟩
    · simp only [hW]
      exact hsub
    · simp only [hW]
      exact hty
  have hP : Env.prot Γ (Env.consAnonList held Ω.popFrame) =
      Env.prot Γ (Env.consAnonList held Ω) :=
    Env.prot_congr rfl hhid (anchors_of_values_eq hv)
  have hprem : ∀ {π : Path} {ℓ : LoanId} {α₀ : Lifetime} {α : Option Lifetime}
      {τ_p_0 τ_p : BC.Ty} {w : Value},
      EnvRead (Env.consAnonList held Ω.popFrame) π (.mutBorrow ℓ α₀ α τ_p_0 τ_p w) →
      (α₀ ∈ (Env.consAnonList held Ω.popFrame).hidden.toFinset \
          Env.prot Γ (Env.consAnonList held Ω.popFrame) ∨
        ((Env.consAnonList held Ω.popFrame).OutsideCurFrame π ∧
          α₀ ∉ Γ.frozen ∪ (Env.consAnonList held Ω.popFrame).hidden.toFinset)) →
      (¬ (Env.consAnonList held Ω.popFrame).InsideFoldedHidingChain π α₀) →
      (α₀ ∈ (Env.consAnonList held Ω).hidden.toFinset \ Env.prot Γ (Env.consAnonList held Ω) ∨
        ((Env.consAnonList held Ω).OutsideCurFrame π ∧
          α₀ ∉ Γ.frozen ∪ (Env.consAnonList held Ω).hidden.toFinset)) ∧
      (¬ (Env.consAnonList held Ω).InsideFoldedHidingChain π α₀) := by
    intro π ℓ α₀ α τ_p_0 τ_p w hr hcond hfold
    rw [hP, hhid] at hcond
    have hout : (Env.consAnonList held Ω.popFrame).OutsideCurFrame π →
        (Env.consAnonList held Ω).OutsideCurFrame π := fun ho => by
      rw [consAnonList_popFrame] at ho
      exact (curFrame_length_le_popFrame _).trans ho
    refine ⟨?_, fun hi => hfold (Env.InsideFoldedHidingChain.of_prefixReads
        (fun Q e S _ _ _ _ _ _ _ _ hP hrQ => ⟨Q, e, S, hP, (read_of_values_eq hv).mpr hrQ⟩)
        (fun η hη => by simpa only [Env.chain_congr hhid (anchors_of_values_eq hv)] using hη) hi)⟩
    rcases hcond with hh | ⟨ho, hf⟩
    · exact Or.inl hh
    · exact Or.inr ⟨hout ho, hf⟩
  have hfks : Env.FrozenKillStepsHeld D Δ Γ held.length (Env.consAnonList held Ω.popFrame) := by
    have hfks₀ := h.frozenKillSteps
    refine ⟨?_, ?_⟩
    · rintro π ℓ α₀ α τ_p_0 τ_p w ⟨hr, hnv, hcond, hfold⟩
      have hr₀ := (read_of_values_eq hv).mp hr
      obtain ⟨hcond₀, hfold₀⟩ := hprem hr hcond hfold
      have hnv₀ : ¬ (Env.consAnonList held Ω).VisiblePath π := by
        intro hvis
        rcases hcond with hh | ⟨ho, -⟩
        · simp only [hP] at hh; rw [hhid] at hh
          obtain ⟨hh, hnp⟩ := Finset.mem_sdiff.mp hh
          exact hnp (Env.HiddenPinned.mem_prot_of_visible h.hiddenPinned hr₀ hvis
            (List.mem_toFinset.mp hh))
        · rw [consAnonList_popFrame] at hnv ho
          obtain ⟨x, v, hget, hvv⟩ := hvis
          exact hnv ⟨x, v, popFrame_getElem?_outside ((curFrame_length_le_popFrame _).trans ho)
            hget, hvv⟩
      simp only [hW]
      obtain ⟨hn, hs⟩ := hfks₀.1 π ℓ α₀ α τ_p_0 τ_p w ⟨hr₀, hnv₀, hcond₀, hfold₀⟩
      exact ⟨fun hα => hn (hα.imp_right (Env.InsideFoldedNotHiding.of_reads
        (fun hρ => (read_of_values_eq hv).mp hρ) (fun ⟨x, v, hget, hvv⟩ =>
          ⟨x, v, popFrame_named_getElem? (consAnonList_popFrame held Ω ▸ hget), hvv⟩))), hs⟩
    · intro π ℓ α₀ α τ_p_0 τ_p w hr hcond hfold hi
      obtain ⟨hcond₀, hfold₀⟩ := hprem hr hcond hfold
      simp only [hW]
      refine hfks₀.2 π ℓ α₀ α τ_p_0 τ_p w ((read_of_values_eq hv).mp hr) hcond₀
        hfold₀ ?_
      obtain ⟨π_f, k, S, T, n, αs, τs, υs, ηs, ζ, φ, υ, v, hpos, hQ, hlt, hb, hvf, hrf, hη, hυ,
        hvυ⟩ := hi
      refine ⟨π_f, k, S, T, n, αs, τs, υs, ηs, ζ, φ, υ, v, hpos, hQ, hlt, ?_, hvf,
        (read_of_values_eq hv).mp hrf, hη, hυ, hvυ⟩
      rw [← Env.consAnonList_bindings_getElem?_held hlt]
      rw [hpos] at hb ⊢
      exact hb
  /- FKS v2 (design v17.1 lemma 27): the pop keeps every position and value; a subject borrow of
     the popped environment is one of the source at the same path. -/
  have hsubj : ∀ {π : Path} {α₀ : Lifetime},
      Env.FksSubject Γ (Env.consAnonList held Ω.popFrame) π α₀ →
      Env.FksSubject Γ (Env.consAnonList held Ω) π α₀ := by
    intro π α₀ hc
    unfold Env.FksSubject at hc ⊢
    rw [hP, hhid] at hc
    rcases hc with hh | ⟨ho, hf⟩
    · exact Or.inl hh
    · refine Or.inr ⟨?_, hf⟩
      rw [consAnonList_popFrame] at ho
      exact (curFrame_length_le_popFrame _).trans ho
  have hnvO : ∀ {π : Path}, (Env.consAnonList held Ω.popFrame).OutsideCurFrame π →
      ¬ (Env.consAnonList held Ω.popFrame).VisiblePath π →
      ¬ (Env.consAnonList held Ω).VisiblePath π := by
    intro π ho hnv hvis
    rw [consAnonList_popFrame] at hnv ho
    obtain ⟨x, v, hget, hvv⟩ := hvis
    exact hnv ⟨x, v, popFrame_getElem?_outside ((curFrame_length_le_popFrame _).trans ho)
      hget, hvv⟩
  have hfks2 : Env.FrozenKillStepsHeld2 D Δ Γ held.length (Env.consAnonList held Ω.popFrame) := by
    refine h.fks2.transport' hW ?_ ?_
    · intro π ℓ α₀ α τ_p_0 τ_p w hr hnv hc
      have hr₀ := (read_of_values_eq hv).mp hr
      have hc₀ := hsubj hc
      refine ⟨π, w, hr₀, rfl, ?_, hc₀, fun hi => ?_, fun hl => ?_⟩
      · intro hvis
        rcases hc with hh | ⟨ho, -⟩
        · rw [hP, hhid] at hh
          obtain ⟨hh, hnp⟩ := Finset.mem_sdiff.mp hh
          exact hnp (Env.HiddenPinned.mem_prot_of_visible h.hiddenPinned hr₀ hvis
            (List.mem_toFinset.mp hh))
        · exact hnvO ho hnv hvis
      · exact Env.InsideFoldedHidingChain.of_prefixReads
          (fun Q e S _ _ _ _ _ _ _ _ hP' hrQ => ⟨Q, e, S, hP', (read_of_values_eq hv).mpr hrQ⟩)
          (fun η hη => by simpa only [Env.chain_congr hhid (anchors_of_values_eq hv)] using hη) hi
      · rcases hl with hl | hl | ⟨hh, hl | hl⟩
        · exact .inl (Env.InsideFoldedNotHiding.of_reads
            (fun hρ => (read_of_values_eq hv).mp hρ) (fun ⟨x, v, hget, hvv⟩ =>
              ⟨x, v, popFrame_named_getElem? (consAnonList_popFrame held Ω ▸ hget), hvv⟩) hl)
        · obtain ⟨π_f, k, S, T, n, αs, τs, υs, ηs, ζ, φ, υ, v, hpos, hQ, hlt, hb, hvf, hrf, hη,
            hυ, hvυ⟩ := hl
          refine .inr (.inl ⟨π_f, k, S, T, n, αs, τs, υs, ηs, ζ, φ, υ, v, hpos, hQ, hlt, ?_, hvf,
            (read_of_values_eq hv).mp hrf, hη, hυ, hvυ⟩)
          rw [← Env.consAnonList_bindings_getElem?_held hlt]
          exact hb
        · refine .inr (.inr ⟨by rw [← hhid]; exact hh, .inl ?_⟩)
          obtain ⟨x, v, hget, hrv⟩ := hl
          exact ⟨x, v, popFrame_named_getElem? (consAnonList_popFrame held Ω ▸ hget), hrv⟩
        · refine .inr (.inr ⟨by rw [← hhid]; exact hh, .inr ?_⟩)
          exact hl.of_bindings fun i hi => Env.consAnonList_bindings_getElem?_held hi
    · intro π ℓ α₀ α τ_p_0 τ_p w hr hnv ho hh hαh
      refine ⟨π, w, (read_of_values_eq hv).mp hr, rfl, hnvO ho hnv, ?_, by rwa [← hhid],
        by rwa [← hhid]⟩
      rw [consAnonList_popFrame] at ho
      exact (curFrame_length_le_popFrame _).trans ho
  have hvf : Env.VarPayloadsFrozen Γ (Env.consAnonList held Ω.popFrame) :=
    h.varFrozen.of_payloads_eq (by
      have := congrArg (List.map Call.varPayloads) hv
      simpa only [List.map_map, Function.comp_def] using this)
  have hp2T : Env.HiddenPinned2W Γ (Env.consAnonList held Ω.popFrame) :=
    h.hiddenPinned2.of_named (fun x v hm => .inl (hnamed x v hm)) (fun a ha => by rwa [hhid] at ha)
      (fun a ha => by rwa [hhid]) (fun p hp => by rwa [anchors_of_values_eq hv]) subset_rfl
  have hkT : Env.SimKitB D Δ Γ (Env.consAnonList held Ω.popFrame) :=
    h.kitB.of_values_eq hv (fun a => by rw [hhid]) (fun p => by rw [anchors_of_values_eq hv]) hU
  have hpre : Env.SimInvariant.PreFlip D Δ Γ held Ω.popFrame := by
    refine ⟨⟨hw', by
        simp only [hW]
        exact popFrame_droppable hc h.core.anonDroppable, ?_, ?_⟩, hcl',
      acyclic_relocate id h.borrowDepAcyclic hbw, hhw,
      fun x v hm => by
        rw [Env.prot_congr rfl (hidden_of_values_eq hv) (anchors_of_values_eq hv), hhid]
        exact h.hiddenPinned x v (hnamed x v hm), hpl, hfks,
      h.outerRevealedCovered.of_outFrames_hctx (fun q hq => by
        rw [Env.outFrames_consAnonList] at hq ⊢
        exact popFrame_outer_subset Ω hq) (fun a => by rw [hhid])
        (id (Env.hctx_congr (fun _ => by rw [hhid])
          (fun _ => by rw [anchors_of_values_eq hv]) hU)),
      h.anchorsContained.of_subset (fun a => by rw [hhid])
        (fun p hp => by rw [anchors_of_values_eq hv]; exact hp) hvals,
        hp2T,
        h.anchorsAcyclic.of_anchors fun p hp => by rwa [anchors_of_values_eq hv] at hp,
        Env.FrozenKillSteps2W.ofReal hfks2,
        by rw [consAnonList_popFrame]; exact h.upWf.popFrame⟩
    exact (h.core.outerFrozen.stored.consAnonList (fun q hq => popFrame_outer_subset Ω hq)).toOuterFrozen
      (Env.hctx_frozen_le_of_eq (Env.hctx_congr (fun _ => by rw [hhid])
        (fun _ => by rw [anchors_of_values_eq hv]) hU))
    exact (h.core.outerAnch.stored.consAnonList (fun q hq => popFrame_outer_subset Ω hq)).toStored
      (Env.hctx_frozen_le_of_eq (Env.hctx_congr (fun _ => by rw [hhid])
        (fun _ => by rw [anchors_of_values_eq hv]) hU))
  exact hpre.toSimBO_m90I hvf hkT (popFrame_e2_family h hkT)
    (h.hiddenWfHeld.of_hidden (fun a ha => hhid ▸ ha) fun v hv _ ha => ⟨v, hv, ha⟩)
    (loansLandedOuter_popFrame_m90I h.loansLandedOuter)
    (promiseLandedOuter_popFrame_m90I h.promiseLandedOuter)
    (hks := by
      have hs : ∀ j, (Env.consAnonList held Ω.popFrame).curFrame.bindings.length ≤ j →
          (Env.consAnonList held Ω).curFrame.bindings.length ≤ j ∧
            (Env.consAnonList held Ω.popFrame).bindings[j]? =
              (Env.consAnonList held Ω).bindings[j]? := fun j hj => by
        rw [consAnonList_popFrame] at hj ⊢
        exact ⟨(curFrame_length_le_popFrame _).trans hj, popFrame_outer_getElem? _ hj⟩
      exact ⟨Env.OuterProtKillForms.outerSub_pop h.outerProtKillForms hs (fun a => by rw [hhid])
          (fun p => by rw [anchors_of_values_eq hv]) hU,
        Env.FksViewKillProt.outerSub_pop h.fksViewKillProt hs (fun a => by rw [hhid])
          (fun p => by rw [anchors_of_values_eq hv]) hU,
        Env.OuterProtKillFormsH_m281I.outerSub_pop h.outerProtKillFormsH hs
          (fun a => by rw [hhid]) (fun p => by rw [anchors_of_values_eq hv]) hU⟩)
    /- `fks_view_hid` (round m114D): every value stays at its position; the callee's bindings
       turning anonymous is harmless (a subject's view is hidden, so it is never visible) -/
    (hfva := Env.FksViewHidUnprot_m112D.of_values_m114D h.core.wellFormedAndLive h.hiddenWf
      h.fksViewHidUnprot (fun j => by rw [← List.getElem?_map, ← List.getElem?_map, hv])
      (fun a => by rw [hhid]) (fun p => by rw [anchors_of_values_eq hv]) hU)
    /- round m248B: `outer_unexposed` across the pop (the region outside the current frame only
       shrinks; values and anchor pairs kept) -/
    (hou := h.outerUnexposed.of_outerSub_m248B
      (fun j hj => by
        rw [consAnonList_popFrame] at hj ⊢
        exact ⟨(curFrame_length_le_popFrame _).trans hj, popFrame_outer_getElem? _ hj⟩)
      (Env.memLfts_m210C_subset_m244B subset_rfl subset_rfl
        (fun p => by rw [anchors_of_values_eq hv])))
    /- round m354A: `outer_nf_syn` across the pop (likewise: the region outside the current frame
       only shrinks, values, hidden lifetimes and anchor pairs kept) -/
    (hnf := h.outerNFSyn.of_outerMap
      (fun j hj => by
        rw [consAnonList_popFrame] at hj ⊢
        exact ⟨j, (curFrame_length_le_popFrame _).trans hj, popFrame_outer_getElem? _ hj⟩)
      subset_rfl (Env.frz_sub_of_iff_m367B subset_rfl (fun p => by rw [anchors_of_values_eq hv]))
      (Env.chain_sub_of_iff_m354A (fun a => by rw [hhid])
        (fun p => by rw [anchors_of_values_eq hv])))
    /- round m367B: `outer_mb_syn` across the pop (likewise; `frz` kept with the anchor pairs) -/
    /- round m418B: `rb_hidden_eq` across the pop (every value stays at its position, the hidden
       lifetimes are kept) -/
    (hrb := fun π res ℓ a₀ α τ_p τs b₀ β g f hr hh =>
      h.rbHiddenEq π res ℓ a₀ α τ_p τs b₀ β g f ((read_of_values_eq hv).mp hr)
        (by rwa [hhid] at hh))
    (hmb := h.outerMbSyn.of_outerMap
      (fun j hj => by
        rw [consAnonList_popFrame] at hj ⊢
        exact ⟨j, (curFrame_length_le_popFrame _).trans hj, popFrame_outer_getElem? _ hj⟩)
      subset_rfl (Env.frz_sub_of_iff_m367B subset_rfl (fun p => by rw [anchors_of_values_eq hv]))
      (Env.chain_sub_of_iff_m354A (fun a => by rw [hhid])
        (fun p => by rw [anchors_of_values_eq hv])))
    (hpin2V := by
      intro π ℓ α₀ b τ_p_0 τ_p w hr _ hpin hb
      by_contra hnp
      obtain ⟨x, root, hget, hpa⟩ := hpin
      rw [consAnonList_popFrame] at hget
      obtain ⟨hle, hget₀⟩ := popFrame_named_getElem_le? (Env.consAnonList held Ω) hget
      have hr₀ := (read_of_values_eq hv).mp hr
      have hroot : Read root π.projs (.mutBorrow ℓ α₀ (some b) τ_p_0 τ_p w) := by
        cases hr₀ with
        | base hl hrd =>
            simp only [Env.lookup, hget₀, Option.map_some, Option.some.injEq] at hl
            cases hl
            exact hrd
      have hb₀ : b ∈ (Env.consAnonList held Ω).hidden := hhid ▸ hb
      have hnfz : b ∉ Γ.frozen := fun hfz => h.hiddenWf.not_live b hb₀ (Γ.frozenLive hfz)
      have hnfrz : b ∉ Env.frz Γ (Env.consAnonList held Ω) := fun hfrz =>
        hnp (hP.symm ▸ Env.frz_subset_prot _ _ hfrz)
      have hsp : root.FoldedSpineAlong π.projs :=
        foldedSpineAlong_of_pinnableAlong_mb hnfz hroot hpa fun Q name u hQ =>
          h.varFrozen (BC.Binder.named x, root) (List.mem_of_getElem? hget₀) hQ
      rcases (h.outerMbSyn π.pos x root π.projs ℓ α₀ (some b) τ_p_0 τ_p w hle hget₀ hroot).2
          b rfl hnfz hnfrz with hns | hfc
      · exact hns hsp
      · obtain ⟨P₁, e, P₂, T, n, hdr, τs, vs, ηs, ζ, φ, hPe, hrP₁, hmem⟩ := hfc
        have hch : (Env.consAnonList held Ω.popFrame).chain b =
            (Env.consAnonList held Ω).chain b :=
          Env.chain_congr_perm (fun _ => by rw [hhid]) (fun _ => by rw [anchors_of_values_eq hv]) b
        refine hpa P₁ e P₂ _ hPe hrP₁ ?_
        rcases hmem with hbh | ⟨η, hη, hηc⟩
        · exact ⟨b, hbh, .inl rfl⟩
        · exact ⟨η, hη, .inr (hch.symm ▸ hηc)⟩)
    (hhpin2V := h.heldHiddenPinned2V.of_consAnonList_eq (fun _ => by rw [hhid])
      (fun _ => by rw [anchors_of_values_eq hv]))

/-- At a fixed lifetime context, popping retains the full invariant and
    counted acyclicity once the exiting frame's values are droppable. -/
theorem popFrame_invariant {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : BC.LftCtx} {Ω : Env}
    (h : Env.SimInvariant D Δ Γ [] Ω)
    (hc : ∀ p ∈ Ω.curFrame.bindings, Forgettable D Δ (Env.hctx Γ Ω) ∅ false p.2) :
    Env.SimInvariant D Δ Γ [] Ω.popFrame := by
  simpa only [Env.consAnonList_nil] using popFrame_invariant_held h hc

theorem current_droppable_of_binding_bottoms
    {D : BC.DeclCtx} {Δ : TyVarCtx} {K : BC.LftCtx} {Ω : Env}
    (hD : D.WellFormed)
    (hw : ∀ p ∈ Ω.bindings, p.2.WellFormed D Δ K ∅)
    {Γv : BC.LftCtx} (hval : ∀ p ∈ Ω.bindings, p.2.AllValidLifetimes Γv)
    (hd : Env.AnonDroppable D Δ K Ω)
    (hb : ∀ x v, (.named x, v) ∈ Ω.curFrame.bindings → ∃ τ, v.toBC = .bot τ)
    (hHL : ∀ p ∈ Ω.bindings, p.2.HiddenLive K)
    (hanc : ∀ p ∈ Ω.bindings, p.2.AnchorsDead K) :
    ∀ p ∈ Ω.curFrame.bindings, Forgettable D Δ K ∅ false p.2 := by
  rintro ⟨b, v⟩ hp
  have hm := Env.mem_bindings_of_mem_curFrame hp
  cases b with
  | anon => exact hd hm rfl
  | named x =>
      obtain ⟨τ, ht⟩ := hb x v hp
      exact Forgettable.of_toBC hD (hw _ hm) (hval _ hm) ht (.bot rfl) (hHL _ hm) (hanc _ hm)

/-- The BC bottom facts after moving the output give the concrete
    droppability required by pop; virtual retained values are not discarded. -/
theorem current_droppable_of_named_bottoms
    {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : BC.LftCtx} {Ω : Env}
    (hw : Env.WellFormed D Δ Γ Ω) {Γv : BC.LftCtx} (hval : Env.AllValidLifetimes Γv Ω)
    (hd : Env.AnonDroppable D Δ (Env.hctx Γ Ω) Ω)
    (hb : ∀ x v, (.named x, v) ∈ Ω.curFrame.bindings → ∃ τ, v.toBC = .bot τ)
    (hhw : Env.HiddenWf Γ Ω) :
    ∀ p ∈ Ω.curFrame.bindings, Forgettable D Δ (Env.hctx Γ Ω) ∅ false p.2 := by
  exact current_droppable_of_binding_bottoms hw.declsWf hw.bindingsWf (fun p hp => hval p hp)
    hd hb (fun p hp η hη => (Env.hctx_live_mem_iff _ _ η).2
      (Or.inr (List.mem_flatMap.mpr ⟨p, hp, hη⟩)))
    (fun p hp => (hhw.2.2.2 p.1 p.2 hp).anchorsDead)

end BorrowCheck.LLBCA.Call

end
