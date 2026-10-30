module

public import BorrowCheck.LLBCA.Proofs.Sim.Call.Framing.Operations.AssignFraming
public import BorrowCheck.BC.Proofs.SymbolsCompat
public import BorrowCheck.BC.Proofs.SymbolsSubtyping
public import BorrowCheck.LLBCA.Proofs.Sim.Environment.WrapWriteWalk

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
            have hv := (hwf.bindingsWf (b, v) hmem).toBC (hD := hwf.declsWf)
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

/-- The actual free operation retains the box contents anonymously, without
altering any caller frame or any original opaque payload. -/
theorem free_realization {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ₀ : BC.LftCtx} {Γ : LftCtx}
    {Ω : Env} {n : Nat} {p : BC.Place} {τ τ_b : BC.Value} {π_r : BC.Path}
    {Ω_r' : BC.Env}
    (hinv : Env.SimInvariant D Δ Γ [] Ω)
    (hvars : ∀ b ∈ Ω.bindings, ∀ {P name w},
      Read b.2 P (.var name w) → w.Frozen (payloadBase Γ₀ Γ.hidden))
    (hacc : BC.EnvAccess Γ Ω.toBC p .mut (.box τ) π_r)
    (hdrop : BC.Forgettable D Δ.toBC Γ ∅ false τ)
    (hcompat : BC.Compat D τ_b (.box τ)) (hwb : τ_b.WellFormed D Δ.toBC)
    (hwr : BC.EnvWrite Ω.toBC π_r (.bot τ_b) Ω_r') :
    ∃ Ω', EvalStmt D Δ Γ Ω n (.free p) (.state .unit Γ Ω') ∧
      Env.SimInvariant D Δ Γ [] Ω' ∧ Ω'.toBC = Ω_r' ∧
      Ω'.outFrames = Ω.outFrames ∧
      (∀ b ∈ Ω'.bindings, ∀ {P name w},
        Read b.2 P (.var name w) → w.Frozen (payloadBase Γ₀ Γ.hidden)) := by
  obtain ⟨i_r, Pi⟩ := π_r
  have hinv₀ := hinv
  obtain ⟨⟨hwf, hanon, hfrozen⟩, hclosed, hacyc, -, -⟩ := hinv
  have hD := hwf.declsWf
  obtain ⟨v_box₀, i_l, Pi_l₀, hpl₀, hto_box₀, hal_box₀, hup₀, hmut₀, hreal₀⟩ :=
    access_toBC_mut_supported hwf hclosed hacc
  obtain ⟨v_box, Q, hpl, hto_peel, hng, hup, hmut, hreal, hal_peel⟩ :=
    Place.peelGhost hpl₀ hup₀ hmut₀ hreal₀
  have hto_box := hto_peel.trans hto_box₀
  have hal_box := hal_peel hal_box₀
  have hnb := Value.RealizesPath.env_bot_not_mem hreal (place_envRead hpl)
  have hnc := Value.RealizesPath.env_cycle_not_mem hreal (place_envRead hpl)
  have hwf_box : v_box.WellFormed D Δ Γ ∅ :=
    hmut.wellFormed hwf.bindingsWf (place_envRead hpl)
  obtain ⟨v, rfl, hto_v⟩ :=
    (toBC_box_inv hwf_box.fnPtrShaped hto_box).resolve_right
      (fun h => by
        rcases h with hm | hc | hs | hr | hg
        · exact hidden_absurd_empty hclosed hnc (place_envRead hpl) hwf_box hal_box (.inl hm)
        · exact hidden_absurd_empty hclosed hnc (place_envRead hpl) hwf_box hal_box (.inr (.inl hc))
        · exact hidden_absurd_empty hclosed hnc (place_envRead hpl) hwf_box hal_box (.inr (.inr hs))
        · exact hr.not_plain hwf_box hal_box trivial
        · obtain ⟨w, ηs, hv, -⟩ := hg
          exact hng w ηs hv)
  have hwf_v : v.WellFormed D Δ Γ ∅ := hwf_box
  have hforget_v : Forgettable₀ D Δ (.ext Γ) ∅ false v :=
    Forgettable.of_toBC hD hwf_v
      (((show HiddenWf D Γ Ω by simpa [Env.consAnonList] using hinv₀.hiddenWf).hiddenDistinct
        (place_envRead hpl)).read (.derefBox rfl rfl (.base rfl rfl)))
      (Read.hiddenOf_mem
        ((show HiddenWf D Γ Ω by simpa [Env.consAnonList] using hinv₀.hiddenWf).hiddenOf_hidden
          (place_envRead hpl)) (.derefBox rfl rfl (.base rfl rfl)))
      (fun _ h => by cases h)
      (fun a ha => hinv₀.envAccess_hiddenFree (ν := id)
        (by simpa only [Env.toBCWithSymbols_id] using hacc) a
        (by simpa only [BC.Value.lifetimes] using ha))
      hto_v hdrop.toExt
  obtain ⟨Ω₁, hwl⟩ := writeExists_of_place hpl (.bot none τ_b)
  have hΩ₁ : Ω₁.toBC = Ω_r' :=
    envWrite_toBC hpl hacc hwl hwr (by simp only [Value.toBC]) hclosed hmut hup hreal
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
  have hnvar := place_no_var hwf.toWellFormed hclosed hpl (by simp) (by simp)
  have hv : ∀ b ∈ (Ω₁.pushAnon v).bindings, ∀ {P name w},
      Read b.2 P (.var name w) → w.Frozen (payloadBase Γ₀ Γ.hidden) :=
    consAnon_var_frozen
      (read_payloads_var_frozen hvars (place_envRead hpl) (by simp [varPayloads]))
      (write_var_frozen_no_var hvars hwl hnvar
        (empty_payloads_var_frozen (by simp [varPayloads])))
  have hcompat_v : BC.Compat D τ_b (.box v.toBC) := by
    simpa only [hto_v] using hcompat
  refine ⟨Ω₁.pushAnon v,
    .free rfl hpl hforget_v hcompat_v
      (hinv₀.overwritable_box_payload hpl hforget_v) hwl rfl rfl,
    ⟨⟨Env.WellFormedAndLive.pushAnon_of_consAnon (wf_consAnon_unbox hwfMoved),
      Env.AnonDroppable.pushAnon (hanon.write_place hpl hclosed hwl) hforget_v,
      Env.OuterFramesFrozen.pushAnon (hfrozen.write_place hpl hclosed hwl) _⟩,
      hclosedOut, Env.BorrowDepAcyclic.free_relocate hacyc hmut hwl, ?_, ?_, ?_, ?_⟩,
    ?_, hout, hv⟩
  · have hh : HiddenWf D Γ Ω := by simpa [Env.consAnonList] using hinv₀.hiddenWf
    simpa only [Env.consAnonList, Env.pushAnon, Env.consAnon] using
      HiddenWf.moveOut (Q := [.deref]) (place_envRead hpl) (.derefBox rfl rfl (.base rfl rfl))
        hwl hh
  · have hh : HiddenConstraintsValid Γ Ω := by
      simpa [Env.consAnonList] using hinv₀.hiddenConstraintsValid
    cases place_envRead hpl with
    | base hlr _ =>
        simpa only [Env.consAnonList, Env.pushAnon, Env.consAnon] using
          HiddenConstraintsValid.moveOut (Q := [.deref]) hlr (hmut _ hlr)
            (.derefBox rfl rfl (.base rfl rfl)) (fun _ _ _ _ _ h => Read.box_shrLoan_prefix h)
            (fun _ _ _ _ _ _ _ _ _ h => Read.box_prefix h (fun he => by cases he))
            (fun _ _ _ _ _ _ _ _ _ h => Read.box_prefix h (fun he => by cases he))
            hwl (Env.binder_ne_anon_of_findVarPos (Place.findVarPos_of_closed hpl hclosed)) hh
  · have hcc : CyclicSetsCovered Γ Ω := by
      simpa [Env.consAnonList] using hinv₀.cyclicSetsCovered
    cases place_envRead hpl with
    | base hlr hrd =>
        simpa only [Env.consAnonList, Env.pushAnon, Env.consAnon] using
          CyclicSetsCovered.moveOutEnv (D := [.deref]) (W' := []) (y := v) hlr
            ((hmut _ hlr).append (.derefBox rfl rfl (.base rfl rfl))) hrd hwl
            (fun S w hS => by
              cases S with
              | nil => exact Or.inl List.nil_prefix
              | cons e S =>
                  obtain ⟨c, hc, -⟩ := Read.cons_iff.mp hS
                  cases e with
                  | deref => exact Or.inr ⟨S, rfl⟩
                  | var | loan | cycle | bot | field | ifThenElse =>
                      simp [Value.childAt] at hc)
            (.base rfl rfl) (fun _ _ _ _ => List.nil_prefix)
            (fun _ _ hr => by
              rw [Read.leaf_eq (fun _ => rfl) hr]
              exact id)
            hcc
  · have hsc : ShcClosed Γ Ω := by
      simpa [Env.consAnonList] using hinv₀.shcClosed
    cases place_envRead hpl with
    | base hlr _ =>
        simpa only [Env.consAnonList, Env.pushAnon, Env.consAnon] using
          ShcClosed.swap hlr (hmut _ hlr)
            (fun R _ _ _ _ _ hr => ⟨.deref :: R, .derefBox rfl rfl hr⟩)
            (fun R _ _ _ _ hr => ⟨.deref :: R, .derefBox rfl rfl hr⟩) hwl
            (hsc.consAnon (fun _ _ _ _ _ _ hr => by cases Read.leaf_eq (fun _ => rfl) hr)
              (fun _ _ _ _ _ hr => by cases Read.leaf_eq (fun _ => rfl) hr))
  · simpa using hΩ₁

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
    {Γ₀ : BC.LftCtx} {Γ : LftCtx} {Ω : Env} {ν : SymbolId → SymbolId}
    {n : Nat} {p : BC.Place} {τ τ_b : BC.Value} {π : BC.Path} {Ω_r' : BC.Env}
    (hinj : Function.Injective ν)
    (hinv : Env.SimInvariant D Δ Γ [] Ω)
    (hvars : ∀ b ∈ Ω.bindings, ∀ {P name w},
      Read b.2 P (.var name w) → w.Frozen (payloadBase Γ₀ Γ.hidden))
    (haccBC : BC.EnvAccess Γ.toBC (Ω.toBCWithSymbols ν) p .mut (.box τ) π)
    (hdropBC : BC.Forgettable D Δ.toBC Γ.toBC ∅ false τ)
    (hcompat : BC.Compat D τ_b (.box τ))
    (hwr : BC.EnvWrite (Ω.toBCWithSymbols ν) π (.bot τ_b) Ω_r') :
    ∃ Ω', EvalStmt D Δ Γ Ω n (.free p) (.state .unit Γ Ω') ∧
      Env.SimInvariant D Δ Γ [] Ω' ∧ Ω'.toBCWithSymbols ν = Ω_r' ∧
      Ω'.outFrames = Ω.outFrames ∧
      (∀ b ∈ Ω'.bindings, ∀ {P name w},
        Read b.2 P (.var name w) → w.Frozen (payloadBase Γ₀ Γ.hidden)) := by
  have hacc : BC.EnvAccess Γ (Ω.toBCWithSymbols ν) p .mut (.box τ) π :=
    hinv.envAccess_of_toBC (Or.inl rfl) haccBC
  have hdrop : BC.Forgettable D Δ.toBC Γ ∅ false τ := by
    have hfree := hinv.envAccess_hiddenFree haccBC
    obtain ⟨hτwf, hτc⟩ := free_payload_wellFormed_of_namespace hinv.core.wellFormedAndLive hacc
    exact LftCtx.forgettable_of_toBC hinv.core.wellFormedAndLive.declsWf
      (fun x hx => hfree x (by simpa only [BC.Value.lifetimes] using hx)) hτwf hτc hdropBC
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
