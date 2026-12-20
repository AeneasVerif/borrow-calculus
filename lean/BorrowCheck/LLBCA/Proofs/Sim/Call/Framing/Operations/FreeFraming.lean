module

public import BorrowCheck.LLBCA.Proofs.Sim.Environment.RbHiddenEqInv418
public import BorrowCheck.LLBCA.Proofs.Sim.Environment.OuterLandingTransport98
public import BorrowCheck.LLBCA.Proofs.Sim.Environment.AnchorsContained
public import BorrowCheck.LLBCA.Proofs.Sim.Call.Framing.Operations.AssignFraming
public import BorrowCheck.LLBCA.Proofs.Sim.Call.Frame.HeldKits
public import BorrowCheck.BC.Proofs.SymbolsCompat
public import BorrowCheck.BC.Proofs.SymbolsSubtyping
public import BorrowCheck.LLBCA.Proofs.Sim.Call.Frame.Stage7Fields
public import BorrowCheck.LLBCA.Proofs.Sim.Call.R2cKitB
public import BorrowCheck.LLBCA.Proofs.Sim.Call.Framing.KitE2Call
public import BorrowCheck.LLBCA.Proofs.Sim.Environment.FksCorr208
public import BorrowCheck.LLBCA.Proofs.Sim.Call.Frame.LandedWrite

@[expose] public section

namespace BorrowCheck.LLBCA.Call

/-- The payload type read by a namespaced free operation is well formed in
the original declaration and type-variable contexts, and closed. -/
theorem free_payload_wellFormed_of_namespace {D : BC.DeclCtx} {Δ : TyVarCtx}
    {Γ : BC.LftCtx}
    {Ω : Env} {ν : SymbolicId → SymbolicId} {p : BC.Place}
    {τ : BC.Ty} {π : BC.Path}
    (hwf : Env.WellFormedAndLive D Δ Γ Ω)
    (hacc : BC.Env.PlaceProj Γ (Ω.toBCWithSymbolicIds ν) p .mut (.box τ) π) :
    τ.WellFormedL D Δ.toBC ∧ τ.Closed := by
  have hbox : (BC.Ty.box τ).WellFormedL D Δ.toBC ∧ (BC.Ty.box τ).Closed := by
    cases hacc with
    | @base i root Pi hfind hlook haccess hpath =>
        have hfind₀ : Ω.toBC.pos p.var = some i := by
          simpa only [Env.toBCWithSymbolicIds, BC.Env.findVarPos_substSymbolicIds] using hfind
        cases hlook₀ : Ω.toBC.lookup i with
        | none =>
            simp only [Env.toBCWithSymbolicIds, BC.Env.lookup_substSymbolicIds,
              hlook₀, Option.map_none, reduceCtorEq] at hlook
        | some raw =>
            have hroot : raw.substSymbolicIds ν = root := by
              simpa only [Env.toBCWithSymbolicIds, BC.Env.lookup_substSymbolicIds,
                hlook₀, Option.map_some, Option.some.injEq] using hlook
            obtain ⟨j, v, hfind_v, hlook_v, hto⟩ := Env.toBC_resolve hfind₀ hlook₀
            obtain ⟨b, hmem⟩ := Env.mem_bindings_of_lookup hlook_v
            have hv := (hwf.bindingsWf (b, v) hmem).toBC
            have hraw : raw.WellFormedL D Δ.toBC := hto ▸ hv
            have hrawc : raw.Closed :=
              hto ▸ ((hwf.bindingsWf (b, v) hmem).weak hwf.declsWf).toBC_closed
            exact ⟨haccess.wellFormed (hroot ▸ hraw.substSymbolicIds (BC.Ty.ClosedIn.toLCv hrawc) ν),
              haccess.closed (hroot ▸ BC.Ty.ClosedIn.substSymbolicIds ν hrawc)⟩
  exact ⟨BC.Ty.WellFormedL.box_iff.mp hbox.1, hbox.2⟩

/-- Compatibility of a free operation survives pulling its accessed type back
through a namespace, while the bottom layout remains unchanged. -/
theorem free_compat_of_namespace {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : BC.LftCtx}
    {Ω : Env} {ν : SymbolicId → SymbolicId} {p : BC.Place}
    {τ τ_b : BC.Ty} {π : BC.Path}
    (hwf : Env.WellFormedAndLive D Δ Γ Ω)
    (hacc : BC.Env.PlaceProj Γ (Ω.toBCWithSymbolicIds ν) p .mut (.box τ) π)
    (hcompat : BC.Compat D τ_b (.box τ)) (ρ : SymbolicId → SymbolicId) :
    BC.Compat D τ_b (.box (τ.substSymbolicIds ρ)) := by
  obtain ⟨hτw, hτc⟩ := free_payload_wellFormed_of_namespace hwf hacc
  have hbox := BC.Ty.WellFormedL.box_iff.mpr hτw
  simpa only [BC.Ty.substSymbolicIds] using
    hcompat.trans (hbox.compat_substSymbolicIds (BC.Ty.ClosedIn.toLCv hτc) ρ)

/-- FKS v2 across the unboxing of the anonymous value on top of the stack, with no held value
    (twin of `Env.selfrefFields_consAnon_unbox`): the paths into the content lose their `deref`;
    the top binding is anonymous and not held, so it asks no live form. -/
theorem Env.FrozenKillStepsHeld2.consAnon_unbox_zero {D : BC.DeclCtx} {Δ : TyVarCtx}
    {Γ : BC.LftCtx} {Ω : Env} {v : Value}
    (hf : Env.FrozenKillStepsHeld2 D Δ Γ 0 (Env.consAnon (.box v) Ω)) :
    Env.FrozenKillStepsHeld2 D Δ Γ 0 (Env.consAnon v Ω) := by
  have hH : ∀ a, a ∈ (Env.consAnon v Ω).hidden ↔ a ∈ (Env.consAnon (.box v) Ω).hidden := by
    intro a
    simp only [Env.hidden_consAnon, Value.hidden]
  have hHf : ∀ a, a ∈ (Env.consAnon v Ω).hidden.toFinset ↔
      a ∈ (Env.consAnon (.box v) Ω).hidden.toFinset := fun a => by
    simp only [List.mem_toFinset, hH]
  have hW : Env.hctx Γ (Env.consAnon v Ω) = Env.hctx Γ (Env.consAnon (.box v) Ω) :=
    id (Env.hctx_eq_of_folds (by simp only [Env.folds_consAnon, Value.folds]))
  have hbox : ∀ {S : PathElems} {r : Value},
      Read v S r ↔ Read (.box v) (PathElem.deref :: S) r := fun {S r} => by
    rw [Read.cons_iff]
    simp [Value.childAt]
  have hA : ∀ p ∈ (Env.consAnon (.box v) Ω).anchors, p ∈ (Env.consAnon v Ω).anchors :=
    fun p hp => by simpa only [Env.anchors_consAnon, Value.anchorList, Value.folds] using hp
  have hA' : ∀ p ∈ (Env.consAnon v Ω).anchors, p ∈ (Env.consAnon (.box v) Ω).anchors :=
    fun p hp => by simpa only [Env.anchors_consAnon, Value.anchorList, Value.folds] using hp
  have hP : Env.prot Γ (Env.consAnon v Ω) = Env.prot Γ (Env.consAnon (.box v) Ω) :=
    Env.prot_congr rfl (by simp only [Env.hidden_consAnon, Value.hidden])
      (by simp only [Env.anchors_consAnon, Value.anchorList, Value.folds])
  have hch := fun α₀ => Env.chain_mono (fun x hx => (hH x).mpr hx) hA α₀
  have hsubj : ∀ {π : Path} {α₀ : Lifetime}, Env.FksSubject Γ (Env.consAnon v Ω) π α₀ →
      Env.FksSubject Γ (Env.consAnon (.box v) Ω) π α₀ := fun hc => by
    unfold Env.FksSubject at hc ⊢
    rw [← hP]
    simp only [Finset.mem_sdiff, Finset.mem_union, hHf] at hc ⊢
    exact hc
  refine hf.transport' hW ?_ ?_
  · intro π' ℓ α₀ α τ_p_0 τ_p w hr hnv hcond
    obtain ⟨k, P⟩ := π'
    cases k with
    | zero =>
        refine ⟨⟨0, PathElem.deref :: P⟩,
          w, consAnon_envRead_zero.mpr (hbox.mp (consAnon_envRead_zero.mp hr)), rfl,
          Env.not_visiblePath_consAnon_zero, hsubj hcond,
          Env.InsideFoldedHidingChain.transport (hch _) fun _ => Env.insideFoldedHiding_consAnon_unbox,
          fun hl => ?_⟩
        exfalso
        rcases hl with hl | hl | ⟨-, hl | hl⟩
        · exact Env.not_insideFoldedNotHiding_consAnon_zero hl
        · exact absurd (Env.insideFoldedNotHidingHeld_consAnon_zero'.mp hl).1 (Nat.lt_irrefl 0)
        · exact Env.not_revealablePath_consAnon_zero hl
        · obtain ⟨_, hlt, -⟩ := hl
          exact Nat.not_lt_zero _ hlt
    | succ k =>
        refine ⟨⟨k + 1, P⟩, w, consAnon_envRead_succ.mpr (consAnon_envRead_succ.mp hr), rfl,
          by rwa [Env.visiblePath_consAnon_succ] at hnv ⊢, ?_, fun hi => ?_, fun hl => ?_⟩
        · unfold Env.FksSubject at hcond ⊢
          rw [Env.outsideCurFrame_consAnon_succ] at hcond ⊢
          rw [← hP]
          simp only [Finset.mem_sdiff, Finset.mem_union, hHf] at hcond ⊢
          exact hcond
        · exact Env.InsideFoldedHidingChain.transport (hch _) (fun _ hi =>
            Env.insideFoldedHiding_consAnon_succ.mpr (Env.insideFoldedHiding_consAnon_succ.mp hi)) hi
        · rcases hl with hl | hl | ⟨hh, hl | hl⟩
          · exact .inl (Env.insideFoldedNotHiding_consAnon_succ.mpr
              (Env.insideFoldedNotHiding_consAnon_succ.mp hl))
          · obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, hpos, -, hlt, -⟩ := hl
            exact absurd hlt (Nat.not_lt_zero _)
          · exact .inr (.inr ⟨(hHf _).mp hh, .inl (Env.revealablePath_consAnon_succ.mpr
              (Env.revealablePath_consAnon_succ.mp hl))⟩)
          · obtain ⟨_, hlt, -⟩ := hl
            exact absurd hlt (Nat.not_lt_zero _)
  · intro π' ℓ α₀ α τ_p_0 τ_p w hr hnv hout hh hα
    obtain ⟨k, P⟩ := π'
    cases k with
    | zero => exact absurd hout Env.not_outsideCurFrame_consAnon_zero
    | succ k =>
        exact ⟨⟨k + 1, P⟩, w, consAnon_envRead_succ.mpr (consAnon_envRead_succ.mp hr), rfl,
          by rwa [Env.visiblePath_consAnon_succ] at hnv ⊢,
          by rwa [Env.outsideCurFrame_consAnon_succ] at hout ⊢,
          fun hm => hh ((hHf _).mpr hm), fun hm => hα ((hHf _).mpr hm)⟩

/-- Moving the content of a box out to the stack and leaving a bottom preserves the
    self-referential invariants. -/
theorem Env.selfrefFields_free {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : BC.LftCtx}
    {Ω Ω₁ : Env} {π : Path} {v : Value} {τ_b : BC.Ty}
    (hr : EnvRead Ω π (.box v)) (hwl : EnvWrite Ω π (.bot none τ_b) Ω₁)
    (hvis : Ω.VisiblePath π)
    (h : (Env.consAnonList [] Ω).HiddenPinned Γ ∧
      Env.PinnedLinks D Δ Γ (Env.consAnonList [] Ω) ∧
      Env.FrozenKillStepsHeld D Δ Γ 0 (Env.consAnonList [] Ω)) :
    (Ω₁.pushAnon v).HiddenPinned Γ ∧ Env.PinnedLinks D Δ Γ (Ω₁.pushAnon v) ∧
      Env.FrozenKillStepsHeld D Δ Γ 0 (Ω₁.pushAnon v) := by
  have h' := Env.selfrefFields_consAnon_unbox (Env.selfrefFields_move hr hwl hvis h)
  exact ⟨h'.1, h'.2.1, h'.2.2.mono (Nat.zero_le _)⟩

/-- The actual free operation retains the box contents anonymously, without
altering any caller frame or any original opaque payload. -/
theorem free_realization {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ₀ Γ : BC.LftCtx}
    {Ω : Env} {n : Nat} {p : BC.Place} {τ τ_b : BC.Ty} {π_r : BC.Path}
    {Ω_r' : BC.Env}
    (hinv : Env.SimInvariant D Δ Γ [] Ω)
    (hvars : ∀ b ∈ Ω.bindings, ∀ {P name w},
      Read b.2 P (.var name w) → w.Frozen Γ₀)
    (hacc : BC.Env.PlaceProj Γ Ω.toBC p .mut (.box τ) π_r)
    (hdrop : BC.Forgettable D Δ.toBC Γ ∅ false τ)
    (hcompat : BC.Compat D τ_b (.box τ)) (hwb : τ_b.WellFormed D Δ.toBC)
    (hwr : BC.Env.Write Ω.toBC π_r (.bot τ_b) Ω_r') :
    ∃ Ω', EvalStmt D Δ Γ Ω n (.free p) (.state .unit Γ Ω') ∧
      Env.SimInvariant D Δ Γ [] Ω' ∧ Ω'.toBC = Ω_r' ∧
      Ω'.outFrames = Ω.outFrames ∧
      (∀ b ∈ Ω'.bindings, ∀ {P name w},
        Read b.2 P (.var name w) → w.Frozen Γ₀) := by
  obtain ⟨i_r, Pi⟩ := π_r
  have hinv₀ := hinv
  obtain ⟨⟨hwf, hanon, hfrozen, hanch⟩, hclosed, hacyc, hhw, hpin, hlinks, hfks⟩ := hinv
  have hD := hwf.declsWf
  have hnb : PathElem.bot ∉ BC.PathElems.toLLBCA Pi :=
    BC.PathElems.bot_not_mem_toLLBCA Pi
  have hnc : PathElem.cycle ∉ BC.PathElems.toLLBCA Pi :=
    BC.PathElems.cycle_not_mem_toLLBCA Pi
  obtain ⟨v_box, i_l, hpl, hto_box, hal_box, hup, hmut⟩ :=
    access_toBC_mut_supported hwf hhw hclosed hacc
  have hwf_box : v_box.WellFormed D Δ (Env.hctx Γ Ω) ∅ :=
    hmut.wellFormed hwf.bindingsWf (place_envRead hpl)
  have hal_boxW : v_box.AllValidLifetimes (Env.hctx Γ Ω) :=
    Value.AllValidLifetimes.hctx_iff.mpr (by simpa only [Env.consAnonList_nil] using hal_box)
  obtain ⟨v, rfl, hto_v⟩ :=
    (toBC_box_inv hwf_box.fnPtrShaped hto_box).resolve_right
      (fun h => by
        rcases h with hm | hc | hs | hr
        · exact hidden_absurd_empty hclosed hnc (place_envRead hpl) hwf_box hal_boxW (.inl hm)
        · exact hidden_absurd_empty hclosed hnc (place_envRead hpl) hwf_box hal_boxW (.inr (.inl hc))
        · exact hidden_absurd_empty hclosed hnc (place_envRead hpl) hwf_box hal_boxW (.inr (.inr hs))
        · exact hr.not_plain hwf_box hal_boxW trivial)
  have hwf_v : v.WellFormed D Δ (Env.hctx Γ Ω) ∅ := hwf_box
  have hvis : ∀ a ∈ τ.lifetimes, a ∉ Ω.hidden := by
    have h := BC.EnvAccess.not_mem_hidden (held := []) hhw hacc
    intro a ha
    exact h a (by simpa only [BC.Ty.lifetimes] using ha)
  have hforget_v : Forgettable D Δ (Env.hctx Γ Ω) ∅ false v :=
    Forgettable.of_toBC_hctx hD hwf_v hal_box hvis hto_v hdrop
      ((place_envRead hpl).hiddenLive_hctx Γ)
      ((place_envRead hpl).anchorsDead_of_hiddenWf hhw hnb)
  obtain ⟨Ω₁, hwl⟩ := writeExists_of_place hpl (.bot none τ_b)
  have hΩ₁ : Ω₁.toBC = Ω_r' :=
    envWrite_toBC hpl hacc hwl hwr (by simp only [Value.toBC]) hclosed hmut hup
  have hwfMoved : Env.WellFormedAndLive D Δ Γ (Env.consAnon (.box v) Ω₁) :=
    wf_move_relocate hwf hto_box hcompat hwb hwl hup hmut hnb
  have hclosedMoved : Env.ClosedCycles (Env.consAnon (.box v) Ω₁) :=
    Env.ClosedCycles.movePlace hclosed hpl hwl
      (Value.ClosedCycles.bot (by simp))
  have hclosedOut : Env.ClosedCycles (Ω₁.pushAnon v) := by
    have hcons : Env.ClosedCycles (Env.consAnon v Ω₁) :=
      Env.ClosedCycles.consAnon hclosedMoved.tail_consAnon
        (Value.ClosedCycles.unbox (Env.ClosedCycles.head_consAnon hclosedMoved))
    simpa only [Env.pushAnon, Env.consAnon] using hcons
  have hout := write_outFrames_current
    (mutable_place_current hwf.toWellFormed hclosed hpl) hwl
  have hnvar := place_no_var hwf.toWellFormed
      (by simpa only [Env.consAnonList_nil] using hinv₀.varFrozen) hclosed hpl (by simp) (by simp)
  have hv : ∀ b ∈ (Ω₁.pushAnon v).bindings, ∀ {P name w},
      Read b.2 P (.var name w) → w.Frozen Γ₀ :=
    consAnon_var_frozen
      (read_payloads_var_frozen hvars (place_envRead hpl) (by simp [varPayloads]))
      (write_var_frozen_no_var hvars hwl hnvar
        (empty_payloads_var_frozen (by simp [varPayloads])))
  have hvf : Env.VarPayloadsFrozen Γ (Env.consAnonList [] (Ω₁.pushAnon v)) := by
    have h₀ : Env.VarPayloadsFrozen Γ Ω := by
      simpa only [Env.consAnonList_nil] using hinv₀.varFrozen
    have h₁ := (h₀.write hwl hnvar (by simp [Call.varPayloads])).consAnon (v := v)
      fun w hw => h₀.read (place_envRead hpl) w (by simpa [Call.varPayloads] using hw)
    simpa only [Env.consAnonList_nil, Env.pushAnon, Env.consAnon] using h₁
  have hcompat_v : BC.Compat D τ_b (.box v.toBC) := by
    simpa only [hto_v] using hcompat
  have hself := Env.selfrefFields_free (place_envRead hpl) hwl
    (Env.visiblePath_of_mutable (Place.findVarPos_of_closed hpl hclosed) hmut hup hnb)
    ⟨hpin, hlinks, hfks⟩
  have hf2 : Env.FrozenKillStepsHeld2 D Δ Γ 0 (Env.consAnonList [] (Ω₁.pushAnon v)) := by
    have h0 : Env.FrozenKillStepsHeld2 D Δ Γ 0 Ω := by
      simpa only [Env.consAnonList_nil, List.length_nil] using hinv₀.frozenKillSteps2.real
    have h1 := (h0.moveOut (place_envRead hpl) hwl
      (Env.visiblePath_of_mutable (Place.findVarPos_of_closed hpl hclosed) hmut hup hnb)
      (fun e => by cases e with | deref | loan | cycle | bot | var | field | ifThenElse => rfl) (fun h => by cases h) rfl
      (by simpa only [Env.consAnonList_nil] using hpin)).mono_held (Nat.zero_le _)
    simpa only [Env.consAnonList_nil, Env.pushAnon, Env.consAnon] using Env.FrozenKillStepsHeld2.consAnon_unbox_zero h1
  have hhidPush : ∀ a, a ∈ (Ω₁.pushAnon v).hidden ↔ a ∈ Ω.hidden := by
    intro a
    have h := Env.mem_hidden_movePlace (place_envRead hpl) hwl (by simp only [Value.hidden])
      (show v.hidden = (Value.box v).hidden from rfl) a
    simpa [Env.consAnonList, Env.hidden, Env.bindings_pushAnon, Env.hidden_consAnon] using h
  have hU_eq : (Env.consAnon v Ω₁).upConstraints = Ω.upConstraints := by
    cases hwl with | base _ _ hΩ₁ => subst hΩ₁; simp [Env.consAnon]
  have hH : Env.hctx Γ (Ω₁.pushAnon v) = Env.hctx Γ Ω := by
    simpa only [Env.pushAnon, Env.consAnon, Env.consAnonList_nil] using
      Env.hctx_movePlaceWith Γ (place_envRead hpl) hwl (by simp only [Value.hidden])
        (by simp [Value.folds])
  have hanc7 : ∀ p, p ∈ (Env.consAnonList [] (Ω₁.pushAnon v)).anchors ↔ p ∈ Ω.anchors := by
    intro p
    have e : (Env.consAnonList [] (Ω₁.pushAnon v)).anchors =
        (Env.consAnon (.box v) Ω₁).anchors := by
      change (Env.consAnon v Ω₁).anchors = _
      rw [Env.anchors_consAnon, Env.anchors_consAnon]
      simp [Value.anchorList, Value.folds]
    rw [e]
    exact Env.anchors_movePlace (place_envRead hpl) hwl (by simp only [Value.hidden]) p
  have hp2T : Env.HiddenPinned2W Γ (Env.consAnonList [] (Ω₁.pushAnon v)) :=
    (show Env.HiddenPinned2W Γ Ω by simpa only [Env.consAnonList_nil] using
      hinv₀.hiddenPinned2).write_noMB hwl
      (fun _ _ _ _ _ _ _ => Value.not_read_mutBorrow_bot)
      (fun x root hm => by
        simp only [Env.consAnonList_nil, Env.bindings_pushAnon, List.mem_cons,
          Prod.mk.injEq, reduceCtorEq, false_and, false_or] at hm
        exact hm)
      (fun a ha => (hhidPush a).mp (by simpa only [Env.consAnonList_nil] using ha))
      (fun a ha => by simpa only [Env.consAnonList_nil] using (hhidPush a).mpr ha)
      (fun p hp => (hanc7 p).mpr hp)
  have hkT : Env.SimKitB D Δ Γ (Env.consAnonList [] (Ω₁.pushAnon v)) :=
    Env.SimKitB.movePush (Ω₀ := Ω) (u := v) hinv₀.kitB (place_envRead hpl) hwl
      (Env.visiblePath_of_mutable (Place.findVarPos_of_closed hpl hclosed) hmut hup hnb)
      hhidPush hanc7
      (fun e => by cases e with | deref | loan | cycle | bot | var | field | ifThenElse => rfl)
      (fun _ _ _ _ _ _ _ h => by cases h) (fun _ _ _ _ _ _ _ _ h => by cases h)
      (.inr (.inr ⟨.deref, fun e c => by cases e with | deref | loan | cycle | bot | var | field | ifThenElse => simp [Value.childAt, eq_comm], rfl⟩))
  /- The kit of the target (no bridge): `dead_forms` is state-local; the subjects of
     `dead_forms_outer` and `pinned_dead_forms` are those of the source: the box's content `v`, now
     pushed, is read below the place (`Env.e2Corr_envWriteHead_cE2`). -/
  have hvisP := Env.visiblePath_of_mutable (Place.findVarPos_of_closed hpl hclosed) hmut hup hnb
  have hwfT : Env.WellFormedAndLive D Δ Γ (Env.consAnonList [] (Ω₁.pushAnon v)) :=
    Env.WellFormedAndLive.pushAnon_of_consAnon (wf_consAnon_unbox hwfMoved)
  have hhwT : Env.HiddenWf Γ (Env.consAnonList [] (Ω₁.pushAnon v)) := by
    simpa only [Env.pushAnon, Env.consAnon, Env.consAnonList] using
      hhw.writePlace_selfref (w := v) (place_envRead hpl) (hpl.cycleFreePath hclosed) hnb hwl
        (by simp only [Value.hidden, List.nil_append, List.Perm.refl])
        (fun h => ⟨trivial, h⟩) (by simp [Value.toBC, BC.Ty.lifetimes])
  have hhidT : ∀ a, a ∈ (Env.consAnon v Ω₁).hidden ↔ a ∈ Ω.hidden := hhidPush
  have hancT : ∀ p, p ∈ (Env.consAnon v Ω₁).anchors ↔ p ∈ Ω.anchors := hanc7
  have hcorr := Env.e2Corr_envWriteHead_cE2 (E := Ω) (o := 0) (h' := v) (fun j => rfl) rfl hwl
    hvisP (mutable_place_current hwf.toWellFormed hclosed hpl)
    (fun α₀ => Env.chain_congr_perm hhidT hancT α₀)
    (by
      obtain ⟨xr, rootr, hbr, hvr⟩ := hvisP
      have hrr : Read rootr (BC.PathElems.toLLBCA Pi) (.box v) := by
        obtain ⟨b', v', hb', hrd⟩ := EnvRead.iff_bindings.mp (place_envRead hpl)
        simp only at hb'
        rw [hbr] at hb'
        obtain ⟨-, rfl⟩ := Prod.mk.inj (Option.some.inj hb')
        exact hrd
      exact ⟨i_l, _, rootr, BC.PathElems.toLLBCA Pi ++ [.deref], hbr,
        hrr.append (Read.derefBox rfl rfl (.base rfl rfl)),
        Value.VisibleAlong.append hvr hrr (by simp [Value.VisibleAlong])⟩)
    (.inr fun _ _ _ _ _ _ => Value.not_read_mutBorrow_bot)
  have hE2 := Env.DeadFormsOuter.of_perm_w2 (Γ := Γ) (D := D) (Δ := Δ)
    (by simpa only [Env.consAnonList_nil] using hinv₀.deadFormsOuter) hhidT hancT hcorr hU_eq
  /- F‴ₕ (round m208A): the box's content is pushed, the place overwritten by `⊥`
     (`Env.fksCorr_envWriteHead_m208A`). -/
  have hfvaT : Env.FksViewHidUnprot_m112D D Δ Γ (Env.consAnonList [] (Ω₁.pushAnon v)) := by
    rw [Env.consAnonList_nil]
    refine (show Env.FksViewHidUnprot_m112D D Δ Γ Ω by
        simpa only [Env.consAnonList_nil] using hinv₀.fksViewHidUnprot).of_corr_m208A
      (by simpa only [Env.consAnonList_nil] using hinv₀.hiddenPinned) hhw hhidT hancT
      (Env.fksCorr_envWriteHead_m208A (E := Ω) (o := 0) (h' := v) (fun j => rfl) hwl hvisP
        (fun α₀ => Env.chain_congr_perm hhidT hancT α₀) (.inl ?_)
        (.inr fun _ _ _ _ _ _ _ h => absurd h Value.not_read_mutBorrow_bot)) hU_eq
    obtain ⟨xr, rootr, hbr, hvr⟩ := hvisP
    have hrr : Read rootr (BC.PathElems.toLLBCA Pi) (.box v) := by
      obtain ⟨b', v', hb', hrd⟩ := EnvRead.iff_bindings.mp (place_envRead hpl)
      simp only at hb'
      rw [hbr] at hb'
      obtain ⟨-, rfl⟩ := Prod.mk.inj (Option.some.inj hb')
      exact hrd
    exact ⟨i_l, _, rootr, BC.PathElems.toLLBCA Pi ++ [.deref], hbr,
      hrr.append (Read.derefBox rfl rfl (.base rfl rfl)),
      Value.VisibleAlong.append hvr hrr (by simp [Value.VisibleAlong])⟩
  have hkhT : Env.SimKitH D Δ Γ [] (Ω₁.pushAnon v) :=
    ⟨hkT.pmbAnchorsHidden, hkT.phiFoldExists, .of_deadFormsOuter hE2⟩
  /- The freed value becomes a persistent anonymous binding (no held value). -/
  have hsn : Env.SameNamedTuD (Env.consAnonList [] Ω) (Env.consAnonList [v] Ω₁) :=
    Env.SameNamedTuD.freeWrite_tuD (place_envRead hpl) hwl
      (mutable_place_current hwf.toWellFormed hclosed hpl)
  /- The stored landing clauses (round m98I): the free writes in the current frame and pushes the
     content; the frames below are untouched. -/
  obtain ⟨hlo, hplo⟩ := hinv₀.outerShift_m98I (held' := []) (Ω' := Ω₁.pushAnon v) hsn.out hhidPush
    fun p hp => (hanc7 p).mpr hp
  have hks : Env.SimKitKS D Δ Γ [] (Ω₁.pushAnon v) :=
    Env.SimKitKS.of_outer_tuD (held := []) hinv₀.kitKS_tuD
      (Env.outer_of_outFrames_tuD ((Env.outFrames_consAnonList [v] Ω₁).trans hout)) hhidPush
      hanc7 hU_eq
  /- round m248B: `outer_unexposed` (the free writes in the current frame) -/
  have houT : Env.MembersUnexposed_m210C D Γ (Env.consAnonList [] (Ω₁.pushAnon v)) :=
    hinv₀.outerUnexposed.of_outFrames_anchors_m244B
      ((Env.outFrames_consAnonList [v] Ω₁).trans hout) subset_rfl subset_rfl hanc7
  /- round m354A: `outer_nf_syn` likewise -/
  have hnfT : Env.OuterNFSyn_m349I Γ (Env.consAnonList [] (Ω₁.pushAnon v)) :=
    hinv₀.outerNFSyn.of_outFramesIff_m354A ((Env.outFrames_consAnonList [v] Ω₁).trans hout)
      subset_rfl hhidPush hanc7
  have hmbT : Env.OuterMbSyn_m353I Γ (Env.consAnonList [] (Ω₁.pushAnon v)) :=
    hinv₀.outerMbSyn.of_outFramesIff_m367B ((Env.outFrames_consAnonList [v] Ω₁).trans hout)
      subset_rfl hhidPush hanc7
  refine ⟨Ω₁.pushAnon v,
    .free rfl hpl (hforget_v.mono (Env.hctx_le_hctx Γ Ω)
      fun η _ hη => by
        rw [Env.hctx_live, Finset.mem_union, List.mem_toFinset]
        exact (Env.hctx_live_mem_iff Γ Ω η).mp hη)
      hcompat_v
      (hinv₀.overwritable_box_payload_hctx hpl hforget_v) hwl rfl rfl,
    Env.SimInvariant.PreFlip.toSimBO_m90I (hvf := hvf) (hk := hkT) (hkh := hkhT)
      (hhh := Env.HeldHiddenWf.nil _) (hlo := hlo) (hplo := hplo)
      (hks := hks) (hfva := hfvaT) (hou := houT) (hnf := hnfT) (hmb := hmbT)
      /- round m418B: `rb_hidden_eq` (the box's place gets `⊥`, its content is pushed) -/
      (hrb := by
        rw [Env.consAnonList_nil]
        have h₀ : Env.RbHiddenEq Ω := hinv₀.rbNil_m418B
        exact h₀.writePush hwl .botNone ((h₀.envRead (place_envRead hpl)).read
          (Read.derefBox rfl rfl (.base rfl rfl))) fun a ha => (hhidPush a).mp ha)
      (hpin2V := by
        simpa only [Env.consAnonList_nil, Env.pushAnon, Env.consAnon] using
          (show Env.CurHiddenPinned2V Γ Ω by
            simpa only [Env.consAnonList_nil] using hinv₀.curHiddenPinned2V).writePush hwl
            (fun _ _ _ _ _ _ _ h => Value.not_read_mutBorrow_bot h) hhidT hancT) ⟨⟨hwfT,
      (id (by simpa only [Env.consAnonList_nil] using hH)) ▸
        (Env.AnonDroppable.pushAnon (hanon.write_place hpl hclosed hwl) hforget_v),
      by simpa only [Env.pushAnon, Env.consAnon, Env.consAnonList] using
        (hfrozen.stored.movePlaceWith (w := v) hpl hclosed hwl).toOuterFrozen
          (Env.hctx_frozen_le_of_eq
            (Env.hctx_movePlaceWith Γ (place_envRead hpl) hwl (by simp only [Value.hidden])
              (by simp [Value.folds]))),
      (by
        simpa only [Env.pushAnon, Env.consAnon, Env.consAnonList] using
          (hanch.stored.movePlaceWith (w := v) hpl hclosed hwl).toStored
            (Env.hctx_frozen_le_of_eq
              (Env.hctx_movePlaceWith Γ (place_envRead hpl) hwl (by simp only [Value.hidden])
                (by simp [Value.folds]))))⟩,
      hclosedOut, Env.BorrowDepAcyclic.free_relocate hacyc hmut hwl, hhwT,
      hself.1, hself.2.1, hself.2.2,
      Env.OuterRevealedCovered.of_outFrames_hctx (Ω := Ω) hinv₀.outerRevealedCovered
        (fun q hq => by
          change q ∈ (Ω₁.pushAnon v).outFrames.bindings at hq
          rwa [show (Ω₁.pushAnon v).outFrames = Ω₁.outFrames from rfl, hout] at hq)
        (fun a => by simpa only [Env.consAnonList_nil] using hhidPush a)
        (id (by simpa only [Env.consAnonList_nil] using hH)),
      by simpa only [Env.pushAnon, Env.consAnon, Env.consAnonList] using
        Env.AnchorsContained.writePush (w := v) (show Env.AnchorsContained Γ Ω from
          hinv₀.anchorsContained) (place_envRead hpl) hwl trivial (fun _ _ => trivial)
          ((place_envRead hpl).anchorsContained (show Env.AnchorsContained Γ Ω from
            hinv₀.anchorsContained)) (fun a => by
              simpa [Env.hidden, Env.bindings_pushAnon, Env.hidden_consAnon] using
                hhidPush a) (List.sublist_append_right _ _).subperm,
                hp2T,
      (show Env.AnchorsAcyclicW Ω by simpa only [Env.consAnonList_nil] using
        hinv₀.anchorsAcyclic).of_anchors fun p hp => (hanc7 p).mp hp,
      Env.FrozenKillSteps2W.ofReal hf2,
      by
        have hup₀ : Env.UpWf Γ Ω := by simpa only [Env.consAnonList_nil] using hinv₀.upWf
        have hU : (Env.consAnonList [] (Ω₁.pushAnon v)).upConstraints = Ω.upConstraints := by
          cases hwl with | base _ _ hΩ₁ => subst hΩ₁; simp [Env.pushAnon]
        refine ⟨fun c hc => ?_, fun c hc β hle x u hm => ?_, fun β hβ c hc hr => ?_⟩
        · have hc₀ : c ∈ Ω.upConstraints := hU ▸ hc
          exact ⟨List.mem_toFinset.mpr ((hhidPush c.shorter).mpr (List.mem_toFinset.mp (hup₀.1 c hc₀).1)),
            (hup₀.1 c hc₀).2⟩
        · have hc₀ : c ∈ Ω.upConstraints := hU ▸ hc
          simp only [Env.consAnonList_nil, Env.bindings_pushAnon, List.mem_cons, Prod.mk.injEq,
            reduceCtorEq, false_and, false_or] at hm
          cases hwl with
          | @base root new hlook hwr_v hΩ₁ =>
              subst hΩ₁
              obtain ⟨⟨b₀, w₀⟩, hget₀, heq⟩ := Option.map_eq_some_iff.mp hlook
              change w₀ = root at heq
              subst heq
              simp only [Env.consAnonList_nil] at hget₀ hm
              rw [Env.bindings_update Ω i_l new hget₀] at hm
              rcases List.mem_or_eq_of_mem_set hm with hm₀ | heq'
              · exact hup₀.2.1 c hc₀ β hle x u hm₀
              · injection heq' with hb₀ hu
                subst hb₀
                subst hu
                intro hβ
                have hsub_l := Write.toBC_lifetimes_subset hwr_v hβ
                simp only [Value.toBC, BC.Ty.lifetimes, Finset.union_empty] at hsub_l
                exact hup₀.2.1 c hc₀ β hle x w₀ (List.mem_of_getElem? hget₀) hsub_l
        · have hc₀ : c ∈ Ω.upConstraints := hU ▸ hc
          exact hup₀.2.2 β hβ c hc₀
            (Env.reach_mono_of_anchors subset_rfl (fun p hp => (hanc7 p).mp hp) hr)⟩,
    ?_, hout, hv⟩
  simpa using hΩ₁

/-- Pull back the access and bottom write of a namespaced free operation.
    Bottom layouts are not renamed. Forward write determinism recovers the
    exact output without assuming its symbolic ids lie in the input image. -/
theorem free_access_write_of_namespace {Γ : BC.LftCtx} {Ω : Env}
    {ν : SymbolicId → SymbolicId} {p : BC.Place} {τ τ_b : BC.Ty}
    {π : BC.Path} {Ω_r' : BC.Env}
    (hinj : Function.Injective ν)
    (hacc : BC.Env.PlaceProj Γ (Ω.toBCWithSymbolicIds ν) p .mut (.box τ) π)
    (hwr : BC.Env.Write (Ω.toBCWithSymbolicIds ν) π (.bot τ_b) Ω_r') :
    ∃ ρ : SymbolicId → SymbolicId, Function.LeftInverse ρ ν ∧
      BC.Env.PlaceProj Γ Ω.toBC p .mut (.box (τ.substSymbolicIds ρ)) π ∧
      BC.Env.Write Ω.toBC π (.bot τ_b) (Ω_r'.substSymbolicIds ρ) ∧
      (Ω_r'.substSymbolicIds ρ).substSymbolicIds ν = Ω_r' := by
  classical
  obtain ⟨ρ, hρ⟩ := hinj.hasLeftInverse
  have hid : ρ ∘ ν = id := funext hρ
  have ha : BC.Env.PlaceProj Γ Ω.toBC p .mut (.box (τ.substSymbolicIds ρ)) π := by
    simpa only [Env.toBCWithSymbolicIds, BC.Env.substSymbolicIds_comp, hid,
      BC.Env.substSymbolicIds_id, BC.Ty.substSymbolicIds] using hacc.substSymbolicIds ρ
  have hw : BC.Env.Write Ω.toBC π (.bot τ_b) (Ω_r'.substSymbolicIds ρ) := by
    simpa only [Env.toBCWithSymbolicIds, BC.Env.substSymbolicIds_comp, hid,
      BC.Env.substSymbolicIds_id, BC.Ty.substSymbolicIds] using hwr.substSymbolicIds ρ
  refine ⟨ρ, hρ, ha, hw, ?_⟩
  have hback : BC.Env.Write (Ω.toBCWithSymbolicIds ν) π (.bot τ_b)
      ((Ω_r'.substSymbolicIds ρ).substSymbolicIds ν) := by
    simpa only [Env.toBCWithSymbolicIds, BC.Ty.substSymbolicIds] using hw.substSymbolicIds ν
  exact BC.Env.Write.det hback hwr

/-- A namespaced free executes on the original runtime environment, retaining
    its physical namespace, caller frames, and frozen opaque payloads. -/
theorem free_realization_of_namespace {D : BC.DeclCtx} {Δ : TyVarCtx}
    {Γ₀ Γ : BC.LftCtx} {Ω : Env} {ν : SymbolicId → SymbolicId}
    {n : Nat} {p : BC.Place} {τ τ_b : BC.Ty} {π : BC.Path} {Ω_r' : BC.Env}
    (hinj : Function.Injective ν)
    (hinv : Env.SimInvariant D Δ Γ [] Ω)
    (hvars : ∀ b ∈ Ω.bindings, ∀ {P name w},
      Read b.2 P (.var name w) → w.Frozen Γ₀)
    (hacc : BC.Env.PlaceProj Γ (Ω.toBCWithSymbolicIds ν) p .mut (.box τ) π)
    (hdrop : BC.Forgettable D Δ.toBC Γ ∅ false τ)
    (hcompat : BC.Compat D τ_b (.box τ))
    (hwr : BC.Env.Write (Ω.toBCWithSymbolicIds ν) π (.bot τ_b) Ω_r') :
    ∃ Ω', EvalStmt D Δ Γ Ω n (.free p) (.state .unit Γ Ω') ∧
      Env.SimInvariant D Δ Γ [] Ω' ∧ Ω'.toBCWithSymbolicIds ν = Ω_r' ∧
      Ω'.outFrames = Ω.outFrames ∧
      (∀ b ∈ Ω'.bindings, ∀ {P name w},
        Read b.2 P (.var name w) → w.Frozen Γ₀) := by
  obtain ⟨ρ, hρ, hacc₀, hwr₀, hback⟩ :=
    free_access_write_of_namespace hinj hacc hwr
  have hwf := hinv.core.wellFormedAndLive
  obtain ⟨hτwf, hτc⟩ := free_payload_wellFormed_of_namespace hwf hacc
  have hdrop₀ := hdrop.substSymbolicIds_of_compatRec hwf.declsWf
    (fun hw hl => hw.compat_substSymbolicIds hl ρ) hτwf hτc
  have hcompat₀ := free_compat_of_namespace hwf hacc hcompat ρ
  obtain ⟨Ω', heval, hinv', himage, hframes, hvars'⟩ :=
    free_realization hinv hvars hacc₀ hdrop₀ hcompat₀
      (hcompat.wf_bwd hwf.declsWf (BC.Ty.WellFormed.box_iff.mpr
        (BC.Ty.WellFormed.iff_closed_L.mpr ⟨hτc, hτwf⟩))) hwr₀
  refine ⟨Ω', heval, hinv', ?_, hframes, hvars'⟩
  unfold Env.toBCWithSymbolicIds
  rw [himage, hback]

end BorrowCheck.LLBCA.Call
