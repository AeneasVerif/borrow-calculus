module

public import BorrowCheck.LLBCA.Proofs.Sim.Call.Framing.Operations.AssignFraming
public import BorrowCheck.BC.Proofs.SymbolsCompat
public import BorrowCheck.BC.Proofs.SymbolsSubtyping

@[expose] public section

namespace BorrowCheck.LLBCA.Call

/-- The payload type read by a namespaced free operation is well formed in
the original declaration and type-variable contexts, and closed. -/
theorem free_payload_wellFormed_of_namespace {D : BC.DeclCtx} {Δ : TyVarCtx}
    {Γ : LftCtx}
    {Ω : Env} {ν : SymbolId → SymbolId} {p : BC.Place}
    {τ : BC.Value} {π : BC.Path}
    (hwf : Env.WellFormedAndLive D Δ Γ Ω)
    (hacc : BC.EnvAccess Γ (Ω.toBCWithSymbols ν) p .mut (.box τ) π) :
    τ.WellFormedL D Δ.toBC ∧ τ.Closed := by
  have hbox : (BC.Value.box τ).WellFormedL D Δ.toBC ∧ (BC.Value.box τ).Closed := by
    cases hacc with
    | @base i root Pi hfind hlook haccess hpath =>
        have hfind₀ : Ω.toBC.findVarPos p.var = some i := by
          simpa only [Env.toBCWithSymbols, BC.Env.findVarPos_substSymbols] using hfind
        cases hlook₀ : Ω.toBC.lookup i with
        | none =>
            simp only [Env.toBCWithSymbols, BC.Env.lookup_substSymbols,
              hlook₀, Option.map_none, reduceCtorEq] at hlook
        | some raw =>
            have hroot : raw.substSymbols ν = root := by
              simpa only [Env.toBCWithSymbols, BC.Env.lookup_substSymbols,
                hlook₀, Option.map_some, Option.some.injEq] using hlook
            obtain ⟨j, v, hfind_v, hlook_v, hto⟩ := Env.toBC_resolve hfind₀ hlook₀
            obtain ⟨b, hmem⟩ := Env.mem_bindings_of_lookup hlook_v
            have hv := (hwf.bindingsWf (b, v) hmem).toBC
            have hraw : raw.WellFormedL D Δ.toBC := hto ▸ hv
            have hrawc : raw.Closed :=
              hto ▸ ((hwf.bindingsWf (b, v) hmem).weak hwf.declsWf).toBC_closed
            exact ⟨haccess.wellFormed (hroot ▸ hraw.substSymbols (BC.Value.ClosedIn.toLCv hrawc) ν),
              haccess.closed (hroot ▸ BC.Value.ClosedIn.substSymbols ν hrawc)⟩
  exact ⟨BC.Value.WellFormedL.box_iff.mp hbox.1, hbox.2⟩

/-- Compatibility of a free operation survives pulling its accessed type back
through a namespace, while the bottom layout remains unchanged. -/
theorem free_compat_of_namespace {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx}
    {Ω : Env} {ν : SymbolId → SymbolId} {p : BC.Place}
    {τ τ_b : BC.Value} {π : BC.Path}
    (hwf : Env.WellFormedAndLive D Δ Γ Ω)
    (hacc : BC.EnvAccess Γ (Ω.toBCWithSymbols ν) p .mut (.box τ) π)
    (hcompat : BC.Compat D τ_b (.box τ)) (ρ : SymbolId → SymbolId) :
    BC.Compat D τ_b (.box (τ.substSymbols ρ)) := by
  obtain ⟨hτw, hτc⟩ := free_payload_wellFormed_of_namespace hwf hacc
  have hbox := BC.Value.WellFormedL.box_iff.mpr hτw
  simpa only [BC.Value.substSymbols] using
    hcompat.trans (hbox.compat_substSymbols (BC.Value.ClosedIn.toLCv hτc) ρ)

/-- Unboxing the anonymous head preserves `hidden_wf`: the reads of the payload are the
    reads below the box. -/
theorem Env.HiddenWf.consAnon_unbox {Γ : LftCtx} {Ω : Env} {v : Value}
    (h : Env.HiddenWf Γ (Env.consAnon (.box v) Ω)) :
    Env.HiddenWf Γ (Env.consAnon v Ω) := by
  refine h.transfer (fun π => if π.pos = 0 then ⟨0, .deref :: π.projs⟩ else π) ?_ ?_ ?_
  · intro π π' he
    rcases π with ⟨j, P⟩
    rcases π' with ⟨j', P'⟩
    cases j with
    | zero =>
        cases j' with
        | zero =>
            simp only [↓reduceIte, Path.mk.injEq, List.cons.injEq, true_and] at he
            rw [he]
        | succ j' => simp at he
    | succ j =>
        cases j' with
        | zero => simp at he
        | succ j' => simpa using he
  · intro π w hr
    rcases π with ⟨j, P⟩
    cases j with
    | zero =>
        simpa using consAnon_envRead_zero.mpr
          (Read.cons_iff.mpr ⟨v, rfl, consAnon_envRead_zero.mp hr⟩)
    | succ j => simpa using consAnon_envRead_succ.mpr (consAnon_envRead_succ.mp hr)
  · intro x w hm
    simp only [Env.bindings_consAnon, List.mem_cons, Prod.mk.injEq, reduceCtorEq,
      false_and, false_or] at hm ⊢
    exact hm

/-- The actual free operation retains the box contents anonymously, without
altering any caller frame or any original opaque payload. -/
theorem free_realization {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ₀ Γ : LftCtx}
    {Ω : Env} {n : Nat} {p : BC.Place} {τ τ_b : BC.Value} {π_r : BC.Path}
    {Ω_r' : BC.Env}
    (hinv : Env.SimInvariant D Δ Γ [] Ω)
    (hvars : ∀ b ∈ Ω.bindings, ∀ {P name w},
      Read b.2 P (.var name w) → w.FrozenValue Γ₀)
    (hacc : BC.EnvAccess Γ Ω.toBC p .mut (.box τ) π_r)
    (hdrop : BC.Forgettable D Δ.toBC Γ ∅ false τ)
    (hcompat : BC.Compat D τ_b (.box τ)) (hwb : τ_b.WellFormed D Δ.toBC)
    (hwr : BC.EnvWrite Ω.toBC π_r (.bot τ_b) Ω_r') :
    ∃ Ω', EvalStmt D Δ Γ Ω n (.free p) (.state .unit Γ Ω') ∧
      Env.SimInvariant D Δ Γ [] Ω' ∧ Ω'.toBC = Ω_r' ∧
      Ω'.outFrames = Ω.outFrames ∧
      (∀ b ∈ Ω'.bindings, ∀ {P name w},
        Read b.2 P (.var name w) → w.FrozenValue Γ₀) := by
  obtain ⟨i_r, Pi⟩ := π_r
  have hinv₀ := hinv
  obtain ⟨⟨hwf, hanon, hview, hkept, hhid⟩, hclosed, hacyc⟩ := hinv
  have hD := hwf.declsWf
  have hnb : PathElem.bot ∉ BC.PathElems.toLLBCA Pi :=
    BC.PathElems.bot_not_mem_toLLBCA Pi
  have hnc : PathElem.cycle ∉ BC.PathElems.toLLBCA Pi :=
    BC.PathElems.cycle_not_mem_toLLBCA Pi
  obtain ⟨v_box, i_l, hpl, hto_box, hal_box, hup, hmut⟩ :=
    access_toBC_mut_supported hwf hclosed hacc
  have hwf_box : v_box.WellFormed D Δ Γ ∅ :=
    hmut.wellFormed hwf.bindingsWf (place_envRead hpl)
  obtain ⟨v, rfl, hto_v⟩ :=
    (toBC_box_inv hwf_box.fnPtrShaped hto_box).resolve_right
      (fun h => by
        rcases h with hm | hc | hs | hr
        · exact hidden_absurd_empty hclosed hnc (place_envRead hpl) hwf_box hal_box (.inl hm)
        · exact hidden_absurd_empty hclosed hnc (place_envRead hpl) hwf_box hal_box (.inr (.inl hc))
        · exact hidden_absurd_empty hclosed hnc (place_envRead hpl) hwf_box hal_box (.inr (.inr hs))
        · exact hr.not_plain hwf_box hal_box trivial)
  have hwf_v : v.WellFormed D Δ Γ ∅ := hwf_box
  have hforget_v : Forgettable D Δ Γ ∅ false v :=
    Forgettable.of_toBC hD hwf_v hal_box
      ((Env.HiddenWf.listsFree (Ω := Ω) hhid (place_envRead hpl)).of_subset
        Value.hiddenLists_box.ge) hto_v hdrop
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
  have hnvar := place_no_var hwf.toWellFormed hinv₀.core.hiddenWf.1.1 hclosed hpl (by simp) (by simp)
  have hv : ∀ b ∈ (Ω₁.pushAnon v).bindings, ∀ {P name w},
      Read b.2 P (.var name w) → w.FrozenValue Γ₀ :=
    consAnon_var_frozen
      (read_payloads_var_frozen hvars (place_envRead hpl) (by simp [varPayloads]))
      (write_var_frozen_no_var hvars hwl hnvar
        (empty_payloads_var_frozen (by simp [varPayloads])))
  have hlt := mutable_place_current hwf.toWellFormed hclosed hpl
  have hvLists : v.hiddenLists ⊆ Ω.hiddenLists := by
    have h := (place_envRead hpl).hiddenLists_subset
    rwa [Value.hiddenLists_box] at h
  have hcompat_v : BC.Compat D τ_b (.box v.toBC) := by
    simpa only [hto_v] using hcompat
  refine ⟨Ω₁.pushAnon v,
    .free rfl hpl hforget_v hcompat_v
      (hinv₀.overwritable_box_payload hpl hforget_v) hwl rfl rfl,
    ⟨⟨Env.WellFormedAndLive.pushAnon_of_consAnon (wf_consAnon_unbox hwfMoved),
      Env.AnonDroppable.pushAnon (hanon.write_place hpl hclosed hwl) hforget_v,
      hview.writeHold hwl hlt (Value.hiddenLists_botNone_subset τ_b _) hvLists,
      hkept.writeHold hwl hlt (Value.hiddenLists_botNone_subset τ_b _) hvLists,
      by
        have hmove := Env.HiddenWf.move (by simpa only [Env.consAnonList_nil] using hhid)
          (place_envRead hpl) hwl
        simpa only [Env.consAnonList_nil, Env.pushAnon, Env.consAnon] using
          Env.HiddenWf.consAnon_unbox hmove⟩,
      hclosedOut, Env.BorrowDepAcyclic.free_relocate hacyc hmut hwl⟩,
    ?_, hout, hv⟩
  simpa using hΩ₁

/-- Pull back the access and bottom write of a namespaced free operation.
    Bottom layouts are not renamed. Forward write determinism recovers the
    exact output without assuming its symbols lie in the input image. -/
theorem free_access_write_of_namespace {Γ : BC.LftCtx} {Ω : Env}
    {ν : SymbolId → SymbolId} {p : BC.Place} {τ τ_b : BC.Value}
    {π : BC.Path} {Ω_r' : BC.Env}
    (hinj : Function.Injective ν)
    (hacc : BC.EnvAccess Γ (Ω.toBCWithSymbols ν) p .mut (.box τ) π)
    (hwr : BC.EnvWrite (Ω.toBCWithSymbols ν) π (.bot τ_b) Ω_r') :
    ∃ ρ : SymbolId → SymbolId, Function.LeftInverse ρ ν ∧
      BC.EnvAccess Γ Ω.toBC p .mut (.box (τ.substSymbols ρ)) π ∧
      BC.EnvWrite Ω.toBC π (.bot τ_b) (Ω_r'.substSymbols ρ) ∧
      (Ω_r'.substSymbols ρ).substSymbols ν = Ω_r' := by
  classical
  obtain ⟨ρ, hρ⟩ := hinj.hasLeftInverse
  have hid : ρ ∘ ν = id := funext hρ
  have ha : BC.EnvAccess Γ Ω.toBC p .mut (.box (τ.substSymbols ρ)) π := by
    simpa only [Env.toBCWithSymbols, BC.Env.substSymbols_comp, hid,
      BC.Env.substSymbols_id, BC.Value.substSymbols] using hacc.substSymbols ρ
  have hw : BC.EnvWrite Ω.toBC π (.bot τ_b) (Ω_r'.substSymbols ρ) := by
    simpa only [Env.toBCWithSymbols, BC.Env.substSymbols_comp, hid,
      BC.Env.substSymbols_id, BC.Value.substSymbols] using hwr.substSymbols ρ
  refine ⟨ρ, hρ, ha, hw, ?_⟩
  have hback : BC.EnvWrite (Ω.toBCWithSymbols ν) π (.bot τ_b)
      ((Ω_r'.substSymbols ρ).substSymbols ν) := by
    simpa only [Env.toBCWithSymbols, BC.Value.substSymbols] using hw.substSymbols ν
  exact BC.EnvWrite.det hback hwr

/-- A namespaced free executes on the original runtime environment, retaining
    its physical namespace, caller frames, and frozen opaque payloads. -/
theorem free_realization_of_namespace {D : BC.DeclCtx} {Δ : TyVarCtx}
    {Γ₀ Γ : LftCtx} {Ω : Env} {ν : SymbolId → SymbolId}
    {n : Nat} {p : BC.Place} {τ τ_b : BC.Value} {π : BC.Path} {Ω_r' : BC.Env}
    (hinj : Function.Injective ν)
    (hinv : Env.SimInvariant D Δ Γ [] Ω)
    (hvars : ∀ b ∈ Ω.bindings, ∀ {P name w},
      Read b.2 P (.var name w) → w.FrozenValue Γ₀)
    (hacc : BC.EnvAccess Γ (Ω.toBCWithSymbols ν) p .mut (.box τ) π)
    (hdrop : BC.Forgettable D Δ.toBC Γ ∅ false τ)
    (hcompat : BC.Compat D τ_b (.box τ))
    (hwr : BC.EnvWrite (Ω.toBCWithSymbols ν) π (.bot τ_b) Ω_r') :
    ∃ Ω', EvalStmt D Δ Γ Ω n (.free p) (.state .unit Γ Ω') ∧
      Env.SimInvariant D Δ Γ [] Ω' ∧ Ω'.toBCWithSymbols ν = Ω_r' ∧
      Ω'.outFrames = Ω.outFrames ∧
      (∀ b ∈ Ω'.bindings, ∀ {P name w},
        Read b.2 P (.var name w) → w.FrozenValue Γ₀) := by
  obtain ⟨ρ, hρ, hacc₀, hwr₀, hback⟩ :=
    free_access_write_of_namespace hinj hacc hwr
  have hwf := hinv.core.wellFormedAndLive
  obtain ⟨hτwf, hτc⟩ := free_payload_wellFormed_of_namespace hwf hacc
  have hdrop₀ := hdrop.substSymbols_of_compatRec hwf.declsWf
    (fun hw hl => hw.compat_substSymbols hl ρ) hτwf hτc
  have hcompat₀ := free_compat_of_namespace hwf hacc hcompat ρ
  obtain ⟨Ω', heval, hinv', himage, hframes, hvars'⟩ :=
    free_realization hinv hvars hacc₀ hdrop₀ hcompat₀
      (hcompat.wf_bwd hwf.declsWf (BC.Value.WellFormed.box_iff.mpr
        (BC.Value.WellFormed.iff_closed_L.mpr ⟨hτc, hτwf⟩))) hwr₀
  refine ⟨Ω', heval, hinv', ?_, hframes, hvars'⟩
  unfold Env.toBCWithSymbols
  rw [himage, hback]

end BorrowCheck.LLBCA.Call
