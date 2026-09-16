module

public import BorrowCheck.LLBCA.Proofs.Sim.Call.Source.SourceCalls
public import BorrowCheck.LLBCA.Proofs.Sim.Call.Entry.ArgumentsFraming
public import BorrowCheck.LLBCA.Proofs.Sim.Call.Entry.EntryFraming
public import BorrowCheck.LLBCA.Proofs.Sim.Call.Return.OutputFraming
public import BorrowCheck.LLBCA.Proofs.Sim.Call.Return.ReturnFraming
public import BorrowCheck.LLBCA.Proofs.Sim.Call.Return.Destination
public import BorrowCheck.LLBCA.Proofs.Sim.Call.Entry.Normalize
public import BorrowCheck.LLBCA.Proofs.Sim.Call.Entry.InputTyping
public import BorrowCheck.LLBCA.Proofs.Sim.Call.Instantiation.Instantiation

@[expose] public section

namespace BorrowCheck.LLBCA.Call

/-- Actual CALL construction from a strictly smaller-fuel source-body IH.
Every framing premise is built from this call's clauses and held arguments. -/
theorem call_realization_step
    {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ₀ Γ : BC.LftCtx} {Ω : Env} {n : Nat}
    {s : BC.Statement} {p₀ : BC.Place} {f₀ : String}
    {αs₀ : List Lifetime} {τs₀ : List BC.Value} {ops₀ : List BC.Operand}
    {Out : Set BC.Outcome}
    (hD : D.WellFormed)
    (hbchk : ∀ f f_d, D.HasFunDecl f f_d →
      ∀ hwf : f_d.WellFormed D, f_d.BorrowChecks D hwf)
    (hLower : ∀ m, m < n → SourceBlockAt D Δ Γ₀ m)
    (hShape : s = .call p₀ f₀ αs₀ τs₀ ops₀)
    (hty : TyVarCtx.WellFormed D Δ Γ₀)
    (hf₀ : Γ₀.frozen ⊆ Γ.frozen) (hcs₀ : Γ₀.constraints ⊆ Γ.constraints)
    (hinv : Env.SimInvariant D Δ Γ [] Ω) (ha : Ω.BorrowDepAcyclic)
    (hvars : ∀ q ∈ Ω.bindings, ∀ {P name w}, Read q.2 P (.var name w) → w.Frozen Γ₀)
    (hbc : BC.EvalStmt D Δ.toBC Γ Ω.toBC s Out) :
    ∃ out, EvalStmt D Δ Γ Ω n s out ∧
      Outcome.Sim D Δ Out out ∧ OutcomeFrame Γ₀ Ω out := by
  cases hbc with
  | assign he => exact absurd (hShape.symm.trans he) (by simp)
  | abort he => exact absurd (hShape.symm.trans he) (by simp)
  | nop he => exact absurd (hShape.symm.trans he) (by simp)
  | «return» he => exact absurd (hShape.symm.trans he) (by simp)
  | «break» he => exact absurd (hShape.symm.trans he) (by simp)
  | «continue» he => exact absurd (hShape.symm.trans he) (by simp)
  | free he => exact absurd (hShape.symm.trans he) (by simp)
  | switch he => exact absurd (hShape.symm.trans he) (by simp)
  | matchCons he => exact absurd (hShape.symm.trans he) (by simp)
  | matchAdt he => exact absurd (hShape.symm.trans he) (by simp)
  | loop he => exact absurd (hShape.symm.trans he) (by simp)
  | @call Γ Ω_bc s Out p f αs τs ops f_d m τ_out τ_dest π_dest Ω' Ωs υs
      hs hdecl hlenα hlenτ hmops hminputs hαs hτs hwargs heargs hconstraints
      hmove hforget hstart hops hargs hout hacc hdrop hcompat hwrite hOut =>
      cases n with
      | zero => exact ⟨.outOfFuel, .callOutOfFuel hs rfl rfl, trivial, trivial⟩
      | succ n' =>
          have hsteps : ∀ k < ops.length, ∀ op, ops[k]? = some op →
              BC.EvalOp D Δ.toBC Γ (Ωs k) op (υs k) (Ωs (k + 1)) := by
            simpa only [hmops] using hops
          obtain ⟨Ωls, values, hlstart, hchain, hstages, htypes⟩ :=
            arguments_sim_framed hf₀ (fun c hc => .assum (hcs₀ hc)) hty
              hstart hsteps hinv ha hvars
          have hwf := hD.2 f f_d hdecl
          obtain ⟨σ, hσlft, hσty, hfresh, hfallback⟩ :=
            exists_freshSubst_with_type_fallback f_d Γ αs τs (Ωls ops.length)
              hwf.1 hwf.2.1 hlenα hlenτ
          have hcontext := callee_context_morphism hwf hσlft hconstraints hfresh
          have hcontextEq := callee_liftContext_equiv hwf hσlft hαs hcontext
          have hdeclared := declared_types_subst_wellFormed hD hwf hlenτ hσty hwargs
          have hinputTypes := arguments_have_instantiated_types hwf hσlft hσty htypes
            (by simpa only [hmops] using hargs)
          have hinputTypesCaller : ∀ k < ops.length, ∀ x τ,
              f_d.inputs[k]? = some (x, τ) →
                HasType D Δ Γ ∅ (values k) (τ.subst σ) := by
            intro k hk x τ hget
            exact input_hasType_subst hwf hσlft hσty hget
              ⟨υs k, htypes k hk, hargs k (by simpa only [hmops] using hk) x τ hget⟩
          have hleninputs : ops.length = f_d.inputs.length := hmops.symm.trans hminputs
          obtain ⟨hresidual, hargInv, hargAcyc, hargFrame, hargVars⟩ :=
            hstages ops.length (Nat.le_refl _)
          have hentrySource : Env.SimInvariant D Δ Γ
              ((List.range f_d.inputs.length).map values).reverse (Ωls ops.length) := by
            simpa only [hleninputs] using hargInv
          have hentryAcyc : (Env.consAnonList
              ((List.range f_d.inputs.length).map values).reverse (Ωls ops.length)).BorrowDepAcyclic := by
            intro ℓ n hd
            exact hargAcyc (by simpa only [hleninputs] using hd)
          have hentryVars : ∀ b ∈ (Env.consAnonList
              ((List.range f_d.inputs.length).map values).reverse (Ωls ops.length)).bindings,
              ∀ {P name w}, Read b.2 P (.var name w) → w.Frozen Γ₀ := by
            simpa only [hleninputs] using hargVars
          obtain ⟨hentry, hentryAc⟩ := callee_entry (f_d := f_d) (σ := σ)
            hentrySource hentryAcyc hdeclared
          have hinputDeclared : ∀ k < f_d.inputs.length, ∀ x τ,
              f_d.inputs[k]? = some (x, τ) →
                HasType D Δ Γ.freeze ∅ (values k) (τ.subst σ) := by
            rw [← hleninputs]
            exact hinputTypes
          have hsignatureLive : ∀ τ ∈ f_d.inputs.map Prod.snd,
              (τ.subst σ).AllValidLifetimes Γ.freeze := by
            intro τ hτ
            exact BC.Value.AllValidLifetimes.monoLive
              (Γ := Γ) (Γ' := Γ.freeze) (fun _ hα => hα)
              (signature_subst_allValid hwf hσlft hσty hαs hτs (List.mem_append_left _ hτ))
          obtain ⟨Ω_c, Ω_e, hentrySubtype, hentryFrame, hi_e, ha_e, hb_e, hf_e, hv_e⟩ :=
            declared_entry_framed hentry hentryAc (callee_entry_held_var_frozen hentryVars)
              hinputDeclared hsignatureLive
          have hentryImage : Ω_e.toBC = substEnv σ f_d.env :=
            hb_e.trans (declaredEnv_eq_substEnv f_d σ)
          have hci : ∀ q ∈ (Ωls ops.length).bindings, q.2.ConsIndexed := by
            intro q hq
            exact Value.WellFormed.consIndexed _
              (hargInv.core.wellFormedAndLive.bindingsWf q (mem_consAnonList_of_mem hq))
          have hΓ₀ : Γ₀.frozen ⊆ Γ.live := fun α hα => Γ.frozenLive (hf₀ hα)
          have htransport := callee_sourceTransport hD hwf hlenτ.symm hσlft hσty hfallback
            hfresh hwargs hτs heargs hmove hforget hΓ₀ hci
          have hsig : ∀ α ∈ f_d.lifetimes,
              α ∈ (f_d.lftCtx hwf.validLftCtx).frozen :=
            fun α hα => List.mem_toFinset.mpr hα
          have hi_lift := hi_e.equiv hcontextEq.1 hcontextEq.2
          have hsaved : FrameTransport (Ωls ops.length) Ω_e.outFrames := by
            rw [hf_e]
            exact FrameTransport.refl _
          obtain ⟨Out_b, hbodyBC, hbodyOut⟩ := hbchk f f_d hdecl hwf
          obtain ⟨o_b, hbodyLift, hbodyResult⟩ :=
            hLower n' (Nat.lt_succ_self _) htransport hty hΓ₀ hcs₀ hsig
              (funDecl_env_wellFormed hwf) hi_lift ha_e hentryImage hv_e hsaved hbodyBC
          have hprefix : Reorg D Δ Γ.freeze Ω_e
              (liftContext Γ (f_d.lftCtx hwf.validLftCtx) σ.applyLft) Ω_e :=
            Reorg.single (.equiv hcontextEq.1 hcontextEq.2 rfl)
          have hbodyExec := hbodyLift.reorg_prefix hprefix
          cases o_b with
          | outOfFuel =>
              exact ⟨.outOfFuel,
                .callBodyStop (σ := σ) (Ωs := Ωls) (υs := values) (m := ops.length)
                  (Ω_c := Ω_c) (Ω_e := Ω_e)
                  hs rfl hdecl hlenα hlenτ hwargs rfl hleninputs hσlft hσty hlstart hchain
                  hinputTypesCaller hfresh rfl hentrySubtype hentryFrame hbodyExec
                  (Or.inr (by simp only [Outcome.isOutOfFuel])), trivial, trivial⟩
          | abort =>
              refine ⟨.abort,
                .callBodyStop (σ := σ) (Ωs := Ωls) (υs := values) (m := ops.length)
                  (Ω_c := Ω_c) (Ω_e := Ω_e)
                  hs rfl hdecl hlenα hlenτ hwargs rfl hleninputs hσlft hσty hlstart hchain
                  hinputTypesCaller hfresh rfl hentrySubtype hentryFrame hbodyExec
                  (Or.inl (by simp only [Outcome.isAbort])), ?_, trivial⟩
              rw [hOut]
              exact Set.mem_insert _ _
          | state r Γ_b Ω_b =>
              obtain ⟨⟨hi_b, ha_b, hsource_b⟩, hf_b, hv_b⟩ := hbodyResult
              obtain ⟨Ξ_s, Ω_s, hmem_s, hΓ_b, hΩ_b, hsig_s, hw_s⟩ := hsource_b.preimage
              rcases hbodyOut _ hmem_s with habort |
                ⟨Ξ_r, Ω_r, he, hbottoms, houtput, hreturnCtx⟩
              · cases habort
              · injection he with hr hΞ hΩ
                subst r; subst Ξ_r; subst Ω_r
                have hreturnLe : Γ_b.Le Γ.freeze := by
                  rw [hΓ_b]
                  have hl := liftContext_le (Ξ' := f_d.lftCtx hwf.validLftCtx) hσlft hfresh
                    (fun α hα => List.mem_toFinset.mpr hα) hreturnCtx
                  exact ⟨fun α hα => hcontextEq.2.1 α (hl.1 α hα),
                    fun α hα => hcontextEq.2.2.1 α (hl.2.1 α hα),
                    fun α β he => hcontextEq.2.2.2 α β (hl.2.2 α β he)⟩
                obtain ⟨τ_o, hlookup_o, hsub_o⟩ := houtput
                obtain ⟨j_s, hfind_s, hget_s⟩ := bc_lookupVar_resolve hlookup_o
                have hw_o := hw_s (BC.outVar, τ_o) (List.mem_of_getElem? hget_s)
                have hw_output : f_d.output.WellFormed D f_d.tyVarCtx :=
                  hwf.2.2.2.2.2.2.2.2.2.1 f_d.output
                    (List.mem_append_right _ (List.mem_singleton_self _))
                have houtputType : f_d.output.subst σ = τ_out :=
                  (subst_eq_substFunDecl_of_signature hwf hσlft hσty
                    (List.mem_append_right _ (List.mem_singleton_self _))).trans hout.symm
                have hlookup_b : Ω_b.toBC.lookupVar BC.outVar = some (τ_o.subst σ) := by
                  rw [hΩ_b, substEnv_lookupVar, hlookup_o]
                  rfl
                have hsub_b : BC.Subtype D Δ.toBC Γ_b ∅ (τ_o.subst σ) τ_out := by
                  rw [hΓ_b, ← houtputType]
                  simpa only [Finset.image_empty] using
                    callee_subtype_subst hD hσlft hσty hfresh
                      (fun α hα => Ξ_s.frozenLive (hsig_s α hα)) hwargs hτs hforget
                      hw_o.arityOk hw_output.arityOk hsub_o
                have hvalid_output : τ_out.AllValidLifetimes Γ_b := by
                  rw [← houtputType]
                  exact BC.Value.AllValidLifetimes.monoLive
                    (Γ := Γ) (Γ' := Γ_b)
                    (fun α hα => (lftCtx_le_live_iff hreturnLe α).mpr hα)
                    (signature_subst_allValid hwf hσlft hσty hαs hτs
                      (List.mem_append_right _ (List.mem_singleton_self _)))
                have hmove_output : τ_out.isMoveable D Δ.toBC := by
                  rw [← houtputType]
                  exact callee_moveable_subst hσty hmove hwf.2.2.2.2.2.2.2.2.2.2.2.1
                obtain ⟨i_o, j_o, v_o, v_out, Ω_w, Ω_r, hindex_o, hplace_o, hsub_out,
                  hto_out, hwrite_out, hmove_out, hi_r, ha_r, himage_r, hframe_r, hv_r⟩ :=
                  widen_move_named_root_framed hi_b ha_b hv_b hlookup_b hsub_b
                    hvalid_output hmove_output
                have hbottoms_b : ∀ x τ, (x, τ) ∈ f_d.inputs ++ f_d.locals →
                    ∃ τ', Ω_b.toBC.lookupVar x = some (.bot τ') := by
                  intro x τ hp
                  obtain ⟨τ', hbot⟩ := hbottoms x τ hp
                  refine ⟨τ'.subst σ, ?_⟩
                  rw [hΩ_b, substEnv_lookupVar, hbot]
                  simp only [Option.map_some, BC.Value.subst]
                have hdrop_r := (return_frame_cleanup_held hwf hentrySubtype hbodyExec
                  hwrite_out hmove_out hi_r ha_r hbottoms_b hindex_o himage_r).1
                have hframe : FrameTransport (Ωls ops.length) Ω_r.outFrames := by
                  rw [hframe_r]
                  exact hsaved.trans hf_b
                obtain ⟨hi_p, ha_p, hb_p, hf_p, hv_p⟩ :=
                  restore_call_return_framed hreturnLe hf₀ hargInv.core.wellFormedAndLive.tyVarsWf
                    hv_r hframe hargInv.core.outerFrozen hi_r ha_r hdrop_r
                have hacc_p : BC.EnvAccess Γ Ω_r.popFrame.toBC p .mut τ_dest π_dest := by
                  rw [hb_p, hresidual]
                  simpa only [hmops] using hacc
                have hwrite_p : BC.EnvWrite Ω_r.popFrame.toBC π_dest τ_out Ω' := by
                  rw [hb_p, hresidual]
                  simpa only [hmops] using hwrite
                obtain ⟨v_dest, π_l, Ω_f, hplace_dest, hforget_dest, hto_dest, hcompat_dest,
                  hwrite_dest, hi_f, ha_f, hb_f, hf_f, hv_f⟩ :=
                  store_held_result hi_p ha_p hv_p hto_out hmove_output
                    hacc_p hdrop hcompat hwrite_p
                refine ⟨.state .unit Γ (Ω_f.pushAnon v_dest), ?_, ⟨hi_f, ha_f, ?_⟩, ?_, hv_f⟩
                · exact .callBodyReturn (σ := σ) (Ωs := Ωls) (υs := values) (m := ops.length)
                    (Ω_c := Ω_c) (Ω_e := Ω_e)
                    hs rfl hdecl hlenα hlenτ hwargs rfl hleninputs hσlft hσty hlstart hchain
                    hinputTypesCaller hfresh rfl
                    hentrySubtype hentryFrame hbodyExec hreturnLe hplace_o hsub_out hwrite_out
                    hmove_out hdrop_r rfl hplace_dest hto_dest hcompat_dest hforget_dest
                    hwrite_dest rfl rfl
                · rw [hOut, hb_f]
                  exact Set.mem_insert_of_mem _ (Set.mem_singleton _)
                · rw [hf_f, ← hargFrame]
                  exact hf_p

theorem call_frozen_induction_step
    {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ₀ : BC.LftCtx}
    (hD : D.WellFormed)
    (hbchk : ∀ f f_d, D.HasFunDecl f f_d →
      ∀ hwf : f_d.WellFormed D, f_d.BorrowChecks D hwf) :
    CallFrozenInductionStep D Δ Γ₀ := by
  intro n hLower Γ Ω p f αs τs ops Out hty hf hc hi ha hv hbc
  exact call_realization_step hD hbchk hLower rfl hty hf hc hi ha hv hbc

end BorrowCheck.LLBCA.Call
