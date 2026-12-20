module

public import BorrowCheck.LLBCA.Proofs.Sim.Environment.RbHiddenEqInv418
public import BorrowCheck.LLBCA.Proofs.Sim.Environment.AnchorsContained
public import BorrowCheck.LLBCA.Proofs.Sim.Call.Return.HeldRestoreAcyclic
public import BorrowCheck.LLBCA.Proofs.Sim.Call.Frame.HeldKits
public import BorrowCheck.LLBCA.Proofs.Sim.Call.Framing.Operations.AssignFraming
import all BorrowCheck.LLBCA.Proofs.Sim.Assign.Assign
public import BorrowCheck.LLBCA.Proofs.WfCtxP3
public import BorrowCheck.LLBCA.Proofs.Sim.Call.Frame.Stage7Fields
public import BorrowCheck.LLBCA.Proofs.Sim.Call.R2cKitB
public import BorrowCheck.LLBCA.Proofs.Sim.Call.Framing.KitE2Call
public import BorrowCheck.LLBCA.Proofs.Sim.Environment.FksCorr208
public import BorrowCheck.LLBCA.Proofs.Sim.Call.Frame.LandedWrite
public import BorrowCheck.LLBCA.Proofs.Sim.Environment.OuterLandingTransport98

@[expose] public section

namespace BorrowCheck.LLBCA.Call

open private Env.HiddenWf.assign Env.mem_hidden_swap Env.hidden_pushAnon
  from BorrowCheck.LLBCA.Proofs.Sim.Assign.Assign

/-- `Env.HiddenPinned2.assign` at the alias. -/
private theorem Env.HiddenPinned2W.assign_held {Γ : BC.LftCtx} {Ω₁ : Env} {i : Nat}
    {root out v_rv v_dest : Value} {P : PathElems}
    (h : Env.HiddenPinned2W Γ (Env.consAnon v_rv Ω₁)) (hheld : Env.HeldPinned2 Γ [v_rv] Ω₁)
    (hl : Ω₁.lookup i = some root) (hr : Read root P v_dest) (hw : Write root P v_rv out) :
    Env.HiddenPinned2W Γ (Env.consAnon v_dest (Ω₁.update i out)) :=
  .ofReal (Env.HiddenPinned2.assign h.real hheld hl hr hw)

/-- Store the already-selected held result at the actual caller destination.
No rvalue evaluation or reorganization is inserted into this runtime step. -/
theorem store_held_result
    {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ₀ Γ : BC.LftCtx}
    {Ω : Env} {v : Value} {τ τ_dest : BC.Ty} {p : BC.Place}
    {π_dest : BC.Path} {Ω_r' : BC.Env}
    (hinv : Env.SimInvariant D Δ Γ [v] Ω) (hheld : Env.HeldPinned Γ [v] Ω)
    (hheld2 : Env.HeldPinned2 Γ [v] Ω)
    (hvars : ∀ b ∈ (Env.consAnonList [v] Ω).bindings, ∀ {P name w},
      Read b.2 P (.var name w) → w.Frozen Γ₀)
    (hval : ∀ a ∈ v.toBC.lifetimes, a ∈ Γ.lifetimes)
    (hto : v.toBC = τ) (hm : τ.Moveable D Δ.toBC)
    (hacc : BC.Env.PlaceProj Γ Ω.toBC p .mut τ_dest π_dest)
    (hdrop : BC.Forgettable D Δ.toBC Γ ∅ false τ_dest)
    (hcompat : BC.Compat D τ τ_dest)
    (hwr : BC.Env.Write Ω.toBC π_dest τ Ω_r')
    (hup_v : ∀ c ∈ Ω.upConstraints, ∀ β, BC.LftLe Γ (some c.longer) (some β) →
      β ∉ v.toBC.lifetimes) :
    ∃ (old : Value) (π : Path) (Ω_w : Env),
      Place Γ Ω p .mut old π ∧
      Forgettable D Δ (Env.hctx Γ (Env.consAnonList [v] Ω)) ∅ false old ∧
      old.toBC = τ_dest ∧ Compat D v old ∧ EnvWrite Ω π v Ω_w ∧ Ω.VisiblePath π ∧
      Env.SimInvariant D Δ Γ [] (Ω_w.pushAnon old) ∧
      (Ω_w.pushAnon old).toBC = Ω_r' ∧ (Ω_w.pushAnon old).outFrames = Ω.outFrames ∧
      (∀ b ∈ (Ω_w.pushAnon old).bindings, ∀ {P name w},
        Read b.2 P (.var name w) → w.Frozen Γ₀) := by
  have hD := hinv.core.wellFormedAndLive.declsWf
  have hclosed : Env.ClosedCycles (Env.consAnonList [v] Ω) := hinv.closedCycles
  have hwf := hinv.core.wellFormedAndLive
  obtain ⟨i, Pi⟩ := π_dest
  have hnb := BC.PathElems.bot_not_mem_toLLBCA Pi
  obtain ⟨old, i_l, hpl, hto_old, hal_old, hup, hmut⟩ :=
    access_toBC_mut_held_supported (held := [v]) hwf hinv.hiddenWf
      (Env.ClosedCycles.tail_consAnon hclosed) hacc
  have hfindOut := hpl.findVarPos_of_closed (Env.ClosedCycles.tail_consAnon hclosed)
  cases hpl with
  | @base i_root root hfind hlook hpe =>
      have hpos : i_root = i_l := Option.some.inj (hfind.symm.trans hfindOut)
      subst i_root
      have hread := place_mut_read hmut hlook
      have hw_old : old.WellFormed D Δ (Env.hctx Γ (Env.consAnonList [v] Ω)) ∅ := by
        obtain ⟨q, hq, hvalue⟩ := Option.map_eq_some_iff.mp hlook
        have hroot := hwf.bindingsWf q (by
          simp only [Env.consAnonList, Env.consAnon, Env.bindings_cons_binding, List.mem_cons]
          exact Or.inr (List.mem_of_getElem? hq))
        rw [hvalue] at hroot
        exact hroot.mutRead hread
      obtain ⟨q, hq, hvalue⟩ := Option.map_eq_some_iff.mp hlook
      have hqmem : q ∈ (Env.consAnonList [v] Ω).bindings := by
        simp only [Env.consAnonList, Env.consAnon, Env.bindings_cons_binding, List.mem_cons]
        exact Or.inr (List.mem_of_getElem? hq)
      have hrq : Read q.2 (BC.PathElems.toLLBCA Pi) old := by
        rw [hvalue]
        exact hread.toRead
      have hforget : Forgettable D Δ (Env.hctx Γ (Env.consAnonList [v] Ω)) ∅ false old :=
        Forgettable.of_toBC_hctx hD hw_old hal_old
          (BC.EnvAccess.not_mem_hidden hinv.hiddenWf hacc) hto_old hdrop
          (fun η hη => (Env.hctx_live_mem_iff Γ _ η).2
            (Or.inr (List.mem_flatMap.mpr ⟨_, hqmem, hrq.hidden_subset η hη⟩)))
          (Read.anchorsDead_of_binding hinv.hiddenWf hqmem hrq hnb)
      have hc : Compat D v old := by
        simpa only [Compat, hto, hto_old] using hcompat
      have hp : Place Γ Ω p .mut old ⟨i_l, BC.PathElems.toLLBCA Pi⟩ :=
        .base hfind hlook hpe
      have hsafe := hp.cycleSafe hclosed.tail_consAnon ⟨by simp, by simp⟩
      obtain ⟨Ω_w, hwl⟩ := writeExists_of_place hp v
      have himage := envWrite_toBC hp hacc hwl hwr hto hclosed.tail_consAnon hmut hup
      obtain ⟨Ω_b, hbot⟩ := writeExists_of_place hp (.bot none τ_dest)
      have hwMoved : Env.WellFormedAndLive D Δ Γ (Env.consAnon old (Env.consAnon v Ω_b)) :=
        wf_move_relocate hwf
          hto_old (.refl) (hto_old ▸ (hw_old.weak hD).toBCWF) (hbot.consAnonList (held := [v]))
          (Env.UnfoldedPath.consAnonList (held := [v]) hup) (hmut.consAnonList (held := [v])) hnb
      have hwSwapped := hwMoved.swap_heads
      cases hwl with
      | @base root new hlook_new hwrite_new hΩ_w =>
          have hroot := Option.some.inj (hlook.symm.trans hlook_new)
          subst root
          cases hbot with
          | @base root bot hlook_bot hwrite_bot hΩ_b =>
              have hroot := Option.some.inj (hlook.symm.trans hlook_bot)
              subst root
              subst Ω_w; subst Ω_b
              have hreadNew : MutRead new (BC.PathElems.toLLBCA Pi) v :=
                hread.write_new hwrite_new
              have hlookNew : (Env.consAnon old (Ω.update i_l new)).lookup (i_l + 1) = some new :=
                (consAnon_lookup_succ old (Ω.update i_l new) i_l).trans
                  (Env.lookup_update_self hlook)
              have hrestore : EnvWrite (Env.consAnon old (Ω.update i_l new))
                  ⟨i_l + 1, BC.PathElems.toLLBCA Pi⟩ (.bot none τ_dest)
                  (Env.consAnon old (Ω.update i_l bot)) := by
                exact .base hlookNew (hwrite_new.replace hwrite_bot)
                  (calc
                    Env.consAnon old (Ω.update i_l bot) =
                        Env.consAnon old ((Ω.update i_l new).update i_l bot) := by
                      rw [Env.update_override]
                    _ = (Env.consAnon old (Ω.update i_l new)).update (i_l + 1) bot :=
                      (update_consAnon old (Ω.update i_l new) i_l bot).symm)
              have hwRestored :=
                wf_move_restore hwSwapped hlookNew hreadNew hto
                  (BC.Compat.toShape hcompat).symm hrestore hnb
                  (Value.UnfoldedPath.write hwrite_new (hup _ hlook))
              have hwrite : EnvWrite Ω ⟨i_l, BC.PathElems.toLLBCA Pi⟩ v (Ω.update i_l new) :=
                .base hlook_new hwrite_new rfl
              have hacyc : ((Ω.update i_l new).pushAnon old).BorrowDepAcyclic :=
                held_moveable_write_acyclic hinv hto hm hp hwrite
              have hclosedOld : Value.ClosedCycles old :=
                hsafe.2
              have hclosedValue : Value.ClosedCycles v := Env.ClosedCycles.head_consAnon hclosed
              have hclosedUpdated : Env.ClosedCycles (Ω.update i_l new) :=
                Env.ClosedCycles.writeAt (Env.ClosedCycles.tail_consAnon hclosed)
                  hlook hwrite_new hclosedValue (hsafe.1 _ hlook)
              have hclosedOut : Env.ClosedCycles ((Ω.update i_l new).pushAnon old) := by
                have hcons : Env.ClosedCycles (Env.consAnon old (Ω.update i_l new)) :=
                  Env.ClosedCycles.consAnon hclosedUpdated hclosedOld
                simpa only [Env.pushAnon, Env.consAnon] using hcons
              have hhidSwap := Env.mem_hidden_swap hlook hread.toRead hwrite_new
              have hself := Env.selfrefFields_assign hlook hread hwrite_new
                (Env.visiblePath_of_mutable hfind hmut hup (BC.PathElems.bot_not_mem_toLLBCA Pi))
                (Env.lt_curFrame_length_of_findVarPos hfind) hheld
                ⟨hinv.hiddenPinned, hinv.pinnedLinks, hinv.frozenKillSteps⟩
              have hhctx : Env.hctx Γ (Env.consAnonList [] ((Ω.update i_l new).pushAnon old)) =
                  Env.hctx Γ (Env.consAnonList [v] Ω) :=
                Env.hctx_eq_of_folds_mem fun f => by
                  have hp := Env.folds_swap_perm hlook hread.toRead hwrite_new
                  have e₁ : (Env.consAnonList [] ((Ω.update i_l new).pushAnon
                      old)).folds = old.folds ++ (Ω.update i_l new).folds := by
                    simp [Env.folds]
                  have e₂ : (Env.consAnonList [v] Ω).folds = v.folds ++ Ω.folds :=
                    Env.folds_consAnon v Ω
                  rw [e₁, e₂]
                  exact hp.mem_iff
              have hvf : Env.VarPayloadsFrozen Γ
                  (Env.consAnonList [] ((Ω.update i_l new).pushAnon old)) := by
                have h₀ : Env.VarPayloadsFrozen Γ Ω := hinv.varFrozen.of_consAnonList
                have h₁ := (h₀.write hwrite (MutRead.var_not_mem (hmut _ hlook))
                  hinv.varFrozen.top).consAnon (h₀.read ⟨hlook, hread.toRead⟩)
                simpa only [Env.consAnonList_nil, Env.pushAnon, Env.consAnon] using h₁
              have hp2T : Env.HiddenPinned2W Γ
                  (Env.consAnonList [] ((Ω.update i_l new).pushAnon old)) := by
                simpa only [Env.consAnonList_nil, Env.pushAnon, Env.consAnon, List.length_nil] using
                  Env.HiddenPinned2W.assign_held
                    (show Env.HiddenPinned2W Γ (Env.consAnon v Ω) from hinv.hiddenPinned2)
                    hheld2 hlook hread.toRead hwrite_new
              have hkT : Env.SimKitB D Δ Γ (Env.consAnonList [] ((Ω.update i_l new).pushAnon old)) :=
                Env.SimKitB.swapPlace (Ω := Ω) (π := ⟨i_l, BC.PathElems.toLLBCA Pi⟩)
                  hinv.kitB ⟨hlook, hread.toRead⟩ hwrite
                  (Env.visiblePath_of_mutable hfind hmut hup (BC.PathElems.bot_not_mem_toLLBCA Pi))
                  hhidSwap
                  (fun q => by
                    have h := Env.folds_swap_perm hlook hread.toRead hwrite_new
                    simp only [Env.anchors, Env.folds_consAnon]
                    exact (h.flatMap_right _).mem_iff)
              have hpre : Env.SimInvariant.PreFlip D Δ Γ [] ((Ω.update i_l new).pushAnon old) :=
                ⟨⟨Env.WellFormedAndLive.pushAnon_of_consAnon hwRestored,
                  (id hhctx).symm ▸
                    (Env.AnonDroppable.pushAnon
                      (Env.AnonDroppable.write_place hinv.core.anonDroppable hp
                        hclosed.tail_consAnon hwrite) hforget),
                  (hinv.core.outerFrozen.stored.of_outFrames (fun q hq => by
                      change q ∈ (Ω.update i_l new).outFrames.bindings at hq
                      rw [Env.outFrames_write_place hp hclosed.tail_consAnon hwrite] at hq
                      exact hq)).toOuterFrozen (Env.hctx_frozen_le_of_eq
                        (Env.hctx_eq_of_folds_mem fun f => by
                          have hp := Env.folds_swap_perm hlook hread.toRead hwrite_new
                          have e₁ : (Env.consAnonList [] ((Ω.update i_l new).pushAnon
                              old)).folds = old.folds ++ (Ω.update i_l new).folds := by
                            simp [Env.folds]
                          have e₂ : (Env.consAnonList [v] Ω).folds = v.folds ++ Ω.folds :=
                            Env.folds_consAnon v Ω
                          rw [e₁, e₂]
                          exact hp.mem_iff)), (hinv.core.outerAnch.stored.of_outFrames (fun q hq => by
                      change q ∈ (Ω.update i_l new).outFrames.bindings at hq
                      rw [Env.outFrames_write_place hp hclosed.tail_consAnon hwrite] at hq
                      exact hq)).toStored (Env.hctx_frozen_le_of_eq
                        (Env.hctx_eq_of_folds_mem fun f => by
                          have hp := Env.folds_swap_perm hlook hread.toRead hwrite_new
                          have e₁ : (Env.consAnonList [] ((Ω.update i_l new).pushAnon
                              old)).folds = old.folds ++ (Ω.update i_l new).folds := by
                            simp [Env.folds]
                          have e₂ : (Env.consAnonList [v] Ω).folds = v.folds ++ Ω.folds :=
                            Env.folds_consAnon v Ω
                          rw [e₁, e₂]
                          exact hp.mem_iff))⟩,
                  hclosedOut, hacyc,
                  Env.HiddenWf.assign hinv.hiddenWf hlook hread.toRead hwrite_new
                    (BC.PathElems.bot_not_mem_toLLBCA Pi)
                    (hinv.hiddenWf.held_toBC_of_valid hval),
                  hself.1, hself.2.1, hself.2.2,
                  hinv.outerRevealedCovered.of_outFrames_hctx (fun q hq => by
                      change q ∈ (Ω.update i_l new).outFrames.bindings at hq
                      rw [Env.outFrames_write_place hp hclosed.tail_consAnon hwrite] at hq
                      exact hq)
                    (fun a => by
                      change a ∈ ((Ω.update i_l new).pushAnon old).hidden ↔
                        a ∈ (Env.consAnon v Ω).hidden
                      rw [← hhidSwap a, Env.hidden_pushAnon, Env.hidden_consAnon])
                    (id hhctx),
                  Env.AnchorsContained.assign hinv.anchorsContained hinv.hiddenWf hlook
                    hread.toRead hwrite_new,
                  hp2T,
                  hinv.anchorsAcyclic.of_anchors (Env.anchors_mem_of_folds fun f hf => by
                    have hp := Env.folds_swap_perm hlook hread.toRead hwrite_new
                    have e₁ : (Env.consAnonList [] ((Ω.update i_l new).pushAnon
                        old)).folds = old.folds ++ (Ω.update i_l new).folds := by
                      simp [Env.folds]
                    have e₂ : (Env.consAnonList [v] Ω).folds = v.folds ++ Ω.folds :=
                      Env.folds_consAnon v Ω
                    rw [e₁] at hf
                    rw [e₂]
                    exact hp.mem_iff.mp hf),
                  Env.FrozenKillSteps2W.ofReal (by
                    simpa only [Env.consAnonList_nil, Env.pushAnon, Env.consAnon, List.length_nil] using
                      Env.FrozenKillStepsHeld2.assign hlook hread hwrite_new
                        (Env.visiblePath_of_mutable hfind hmut hup
                          (BC.PathElems.bot_not_mem_toLLBCA Pi))
                        (Env.lt_curFrame_length_of_findVarPos hfind) hinv.hiddenPinned
                        hinv.fks2),
                  by
                    have hup₀ := hinv.upWf
                    have hU : (Env.consAnonList [] ((Ω.update i_l new).pushAnon old)).upConstraints =
                        (Env.consAnonList [v] Ω).upConstraints := by simp
                    have hA : ∀ p, p ∈ ((Ω.update i_l new).pushAnon old).anchors ↔
                        p ∈ (Env.consAnon v Ω).anchors := fun p => by
                      have h := Env.folds_swap_perm hlook hread.toRead hwrite_new
                      simp only [Env.anchors, Env.folds_consAnon]
                      exact (h.flatMap_right _).mem_iff
                    refine ⟨fun c hc => ?_, fun c hc β hle x_b u hm => ?_, fun β hβ c hc hr' => ?_⟩
                    · have hc₀ : c ∈ (Env.consAnonList [v] Ω).upConstraints := hU ▸ hc
                      exact ⟨List.mem_toFinset.mpr ((hhidSwap c.shorter).mpr
                          (List.mem_toFinset.mp (hup₀.1 c hc₀).1)), (hup₀.1 c hc₀).2⟩
                    · have hc₀ : c ∈ (Env.consAnonList [v] Ω).upConstraints := hU ▸ hc
                      have hcΩ : c ∈ Ω.upConstraints := by
                        simpa only [Env.upConstraints_consAnonList] using hc₀
                      simp only [Env.consAnonList_nil, Env.bindings_pushAnon, List.mem_cons,
                        Prod.mk.injEq, reduceCtorEq, false_and, false_or] at hm
                      obtain ⟨b₀, hget₀⟩ : ∃ b₀, Ω.bindings[i_l]? = some (b₀, root) := by
                        obtain ⟨⟨b₀, w₀⟩, hg, he⟩ := Option.map_eq_some_iff.mp hlook
                        simp only at he
                        subst he
                        exact ⟨b₀, hg⟩
                      rw [Env.bindings_update Ω i_l new hget₀] at hm
                      rcases List.mem_or_eq_of_mem_set hm with hm₀ | heq
                      · exact hup₀.2.1 c hc₀ β hle x_b u (by
                          simp only [Env.consAnonList, Env.bindings_consAnon]
                          exact List.mem_cons_of_mem _ hm₀)
                      · injection heq with hb₀ hu
                        subst hb₀
                        subst hu
                        intro hβ
                        have hsub_l := Write.toBC_lifetimes_subset hwrite_new hβ
                        rcases Finset.mem_union.mp hsub_l with h1 | h2
                        · exact hup₀.2.1 c hc₀ β hle x_b root (by
                            simp only [Env.consAnonList, Env.bindings_consAnon]
                            exact List.mem_cons_of_mem _ (List.mem_of_getElem? hget₀)) h1
                        · exact hup_v c hcΩ β hle h2
                    · have hc₀ : c ∈ (Env.consAnonList [v] Ω).upConstraints := hU ▸ hc
                      exact hup₀.2.2 β hβ c hc₀
                        (Env.reach_mono_of_anchors subset_rfl (fun p hp => (hA p).mp hp) hr')⟩
              /- The kit of the target (no bridge): `dead_forms` is state-local; the subjects of
                 `dead_forms_outer` and `pinned_dead_forms` are those of the source, through the
                 swap (`Env.e2Corr_writeHead_cE2`). -/
              have hvisP := Env.visiblePath_of_mutable hfind hmut hup
                (BC.PathElems.bot_not_mem_toLLBCA Pi)
              obtain ⟨xr, rootr, hbr, hvr⟩ := hvisP
              have hrr : rootr = root := by
                have h₁ : Ω.lookup i_l = some rootr := by simp [Env.lookup, hbr]
                exact Option.some.inj (h₁.symm.trans hlook)
              subst hrr
              have hAswap : ∀ q, q ∈ (Env.consAnon old (Ω.update i_l new)).anchors ↔
                  q ∈ (Env.consAnon v Ω).anchors := fun q => by
                have h := Env.folds_swap_perm hlook hread.toRead hwrite_new
                simp only [Env.anchors, Env.folds_consAnon]
                exact (h.flatMap_right _).mem_iff
              have hcorr := Env.e2Corr_writeHead_cE2 (E := Env.consAnon v Ω) (o := 1)
                (fun j => by simp) (by simp [Env.consAnon]; rfl) hbr
                (Env.lt_curFrame_length_of_findVarPos hfind) hwrite_new hvr
                (fun α₀ => Env.chain_congr_perm hhidSwap hAswap α₀)
                ⟨i_l + 1, _, rootr, BC.PathElems.toLLBCA Pi, by simpa using hbr, hread.toRead, hvr⟩
                (.inl ⟨0, .anon, v, [], by simp, .base rfl rfl, Value.visibleAlong_nil _⟩)
              have hE2 := Env.DeadFormsOuter.of_perm_w2 (Γ := Γ) (D := D) (Δ := Δ)
                (show Env.DeadFormsOuter D Δ Γ (Env.consAnon v Ω) from hinv.deadFormsOuter)
                hhidSwap hAswap hcorr
              have hks : Env.SimKitKS D Δ Γ [] ((Ω.update i_l new).pushAnon old) :=
                hinv.kitKS_tuD.of_outer_tuD
                  (Env.outer_consAnon_update_tuD (Env.lt_curFrame_length_of_findVarPos hfind))
                  hhidSwap hAswap
              /- The stored landing clauses (round m98I, LL-HS/EC): the store writes in the
                 current frame and swaps the held value for the old one; the frames below are
                 untouched, the hidden lifetimes and anchor pairs are kept. -/
              have hshift := Env.outer_consAnon_update_tuD (a := old) (b := v) (n := new)
                (Env.lt_curFrame_length_of_findVarPos hfind)
              have hlo : Env.LoansLandedOuter D Γ
                  (Env.consAnonList [] ((Ω.update i_l new).pushAnon old)) :=
                Env.LoansLandedOuter.of_shiftEq_m98I (Ω := Env.consAnon v Ω)
                  hinv.loansLandedOuter hshift hhidSwap fun p hp => (hAswap p).mpr hp
              have hplo : Env.PromiseLandedOuter D Γ
                  (Env.consAnonList [] ((Ω.update i_l new).pushAnon old)) :=
                Env.PromiseLandedOuter.of_shiftEq_m98I (Ω := Env.consAnon v Ω)
                  hinv.promiseLandedOuter hshift hhidSwap fun p hp => (hAswap p).mpr hp
              /- F‴ₕ (round m208A): the swap (`Env.fksCorr_writeHead_m208A`). -/
              have hfvaT : Env.FksViewHidUnprot_m112D D Δ Γ
                  (Env.consAnonList [] ((Ω.update i_l new).pushAnon old)) :=
                hinv.fksViewHidUnprot.of_corr_m208A hinv.hiddenPinned hinv.hiddenWf hhidSwap hAswap
                  (Env.fksCorr_writeHead_m208A (E := Env.consAnon v Ω) (o := 1)
                    (fun j => by simp) hbr hwrite_new hvr
                    (fun α₀ => Env.chain_congr_perm hhidSwap hAswap α₀)
                    (.inl ⟨i_l + 1, _, rootr, BC.PathElems.toLLBCA Pi, by simpa using hbr,
                      hread.toRead, hvr⟩)
                    (.inl ⟨0, .anon, v, [], by simp, .base rfl rfl, Value.visibleAlong_nil _⟩))
              obtain ⟨hout, hv⟩ := assign_write_framed hinv hvars hp hwrite
              /- round m248B: `outer_unexposed` (the store writes in the current frame and swaps
                 the held value for the old one; frames below and anchor pairs kept) -/
              have houT : Env.MembersUnexposed_m210C D Γ
                  (Env.consAnonList [] ((Ω.update i_l new).pushAnon old)) :=
                hinv.outerUnexposed.of_outFrames_anchors_m244B
                  (hout.trans (Env.outFrames_consAnonList [v] Ω).symm) subset_rfl subset_rfl
                  hAswap
              /- round m354A: `outer_nf_syn` likewise -/
              have hnfT : Env.OuterNFSyn_m349I Γ
                  (Env.consAnonList [] ((Ω.update i_l new).pushAnon old)) :=
                hinv.outerNFSyn.of_outFramesIff_m354A
                  (hout.trans (Env.outFrames_consAnonList [v] Ω).symm) subset_rfl hhidSwap hAswap
              have hmbT : Env.OuterMbSyn_m353I Γ
                  (Env.consAnonList [] ((Ω.update i_l new).pushAnon old)) :=
                hinv.outerMbSyn.of_outFramesIff_m367B
                  (hout.trans (Env.outFrames_consAnonList [v] Ω).symm) subset_rfl hhidSwap hAswap
              have hi : Env.SimInvariant D Δ Γ [] ((Ω.update i_l new).pushAnon old) :=
                hpre.toSimBO_m90I hvf hkT ⟨hkT.pmbAnchorsHidden, hkT.phiFoldExists,
                  .of_deadFormsOuter hE2⟩ (Env.HeldHiddenWf.nil _) hlo hplo (hks := hks)
                  (hfva := hfvaT) (hou := houT) (hnf := hnfT) (hmb := hmbT)
                  /- round m418B: `rb_hidden_eq` (the held value is written at the destination, the
                     old value pushed) -/
                  (hrb := by
                    rw [Env.consAnonList_nil]
                    have hE : Env.RbHiddenEq (Env.consAnon v Ω) := hinv.rbHiddenEq
                    obtain ⟨b₀, hmem₀⟩ := Env.mem_bindings_of_lookup hlook
                    have hroot := hE.value (p := (b₀, _)) (by
                      rw [Env.bindings_consAnon]
                      exact List.mem_cons_of_mem _ hmem₀)
                    refine Env.RbHiddenEq.of_values (Env.consAnon v Ω).hidden (fun p hp => ?_)
                      fun a ha => (hhidSwap a).mp ha
                    rw [Env.bindings_pushAnon] at hp
                    rcases List.mem_cons.mp hp with rfl | hp
                    · exact hroot.read hread.toRead
                    · rcases Env.mem_bindings_update_m418B hp with h' | h'
                      · exact hE.value (p := p) (by rw [Env.bindings_consAnon]; exact List.mem_cons_of_mem _ h')
                      · exact h' ▸ hroot.write (hE.value (p := (.anon, v)) (by
                          rw [Env.bindings_consAnon]
                          exact List.mem_cons_self ..)) hwrite_new)
                  (hpin2V := by
                    simpa only [Env.consAnonList_nil, Env.pushAnon, Env.consAnon] using
                      (show Env.CurHiddenPinned2V Γ (Env.consAnon v Ω) from
                        hinv.curHiddenPinned2V).assign hinv.heldHiddenPinned2V hlook
                        hread.toRead hwrite_new)
              refine ⟨old, _, Ω.update i_l new, hp, hforget, hto_old, hc, hwrite,
                Env.visiblePath_of_mutable hfind hmut hup (BC.PathElems.bot_not_mem_toLLBCA Pi),
                hi, ?_, hout, hv⟩
              simpa using himage

end BorrowCheck.LLBCA.Call
