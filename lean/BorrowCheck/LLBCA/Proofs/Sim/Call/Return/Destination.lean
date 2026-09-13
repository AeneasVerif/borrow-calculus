module

public import BorrowCheck.LLBCA.Proofs.Sim.Call.Return.HeldRestoreAcyclic
public import BorrowCheck.LLBCA.Proofs.Sim.Call.Framing.Operations.AssignFraming

@[expose] public section

namespace BorrowCheck.LLBCA.Call

/-- Store the already-selected held result at the actual caller destination.
No rvalue evaluation or reorganization is inserted into this runtime step. -/
theorem store_held_result
    {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ₀ Γ : BC.LftCtx}
    {Ω : Env} {v : Value} {τ τ_dest : BC.Value} {p : BC.Place}
    {π_dest : BC.Path} {Ω_r' : BC.Env}
    (hinv : Env.SimInvariant D Δ Γ [v] Ω)
    (ha : (Env.consAnonList [v] Ω).BorrowDepAcyclic)
    (hvars : ∀ b ∈ (Env.consAnonList [v] Ω).bindings, ∀ {P name w},
      Read b.2 P (.var name w) → w.Frozen Γ₀)
    (hto : ToBC v τ) (hm : τ.isMoveable D Δ.toBC)
    (hacc : BC.EnvAccess Γ Ω.toBC p .mut τ_dest π_dest)
    (hdrop : BC.Forgettable D Δ.toBC Γ ∅ false τ_dest)
    (hcompat : BC.Compat D τ τ_dest)
    (hwr : BC.EnvWrite Ω.toBC π_dest τ Ω_r') :
    ∃ (old : Value) (π : Path) (Ω_w : Env),
      Place Γ Ω p .mut old π ∧ Forgettable D Δ Γ ∅ false old ∧
      ToBC old τ_dest ∧ Compat D v old ∧ EnvWrite Ω π v Ω_w ∧
      Env.SimInvariant D Δ Γ [] (Ω_w.pushAnon old) ∧
      (Ω_w.pushAnon old).BorrowDepAcyclic ∧
      (Ω_w.pushAnon old).toBC = Ω_r' ∧ (Ω_w.pushAnon old).outFrames = Ω.outFrames ∧
      (∀ b ∈ (Ω_w.pushAnon old).bindings, ∀ {P name w},
        Read b.2 P (.var name w) → w.Frozen Γ₀) := by
  have hD := hinv.core.wellFormedAndLive.declsWf
  have hclosed : Env.ClosedCycles (Env.consAnonList [v] Ω) := hinv.closedCycles
  have hwf := hinv.core.wellFormedAndLive
  obtain ⟨i, Pi⟩ := π_dest
  have hnb := BC.PathElems.bot_not_mem_toLLBCA Pi
  have hnc := BC.PathElems.cycle_not_mem_toLLBCA Pi
  obtain ⟨old, i_l, hpl, hto_old, hal_old, hup⟩ :=
    access_toBC_mut_held (held := [v]) hwf (Env.ClosedCycles.tail_consAnon hclosed) hacc
  cases hpl with
  | base hfind hlook hpe =>
      rcases place_mut_read hpe rfl with ⟨Pi₀, hπ, hread⟩ | hcyc
      case inr => exact absurd hcyc hnc
      simp only [Path.mk.injEq, List.nil_append] at hπ
      obtain ⟨rfl, rfl⟩ := hπ
      have hreadHeld : EnvRead (Env.consAnonList [v] Ω)
          ⟨i_l + 1, BC.PathElems.toLLBCA Pi⟩ old :=
        .base ((consAnon_lookup_succ v Ω i_l).trans hlook) hread.toRead
      have hw_old : old.WellFormed D Δ Γ ∅ := by
        obtain ⟨q, hq, hvalue⟩ := Option.map_eq_some_iff.mp hlook
        have hroot := hwf.bindingsWf q (by
          simp only [Env.consAnonList, Env.consAnon, Env.bindings_cons_binding, List.mem_cons]
          exact Or.inr (List.mem_of_getElem? hq))
        rw [hvalue] at hroot
        exact hroot.mutRead hread
      have hforget : Forgettable D Δ Γ ∅ false old :=
        Forgettable.of_toBC hD hw_old hto_old hdrop
      have hc : Compat D v old := ⟨τ, τ_dest, hto, hto_old, hcompat⟩
      have hp : Place Γ Ω p .mut old ⟨i_l, BC.PathElems.toLLBCA Pi⟩ :=
        .base hfind hlook hpe
      obtain ⟨Ω_w, hwl⟩ := writeExists_of_place hp v
      have himage := envWrite_toBC hp hacc hwl hwr hto
        (fun q hq => Value.WellFormed.consIndexed _
          (hwf.bindingsWf q (by
            simp only [Env.consAnonList, Env.consAnon, Env.bindings_cons_binding, List.mem_cons]
            exact Or.inr hq)))
      obtain ⟨Ω_b, hbot⟩ := writeExists_of_place hp (.bot none τ_dest)
      have hwMoved : Env.WellFormedAndLive D Δ Γ (Env.consAnon old (Env.consAnon v Ω_b)) :=
        wf_move_relocate hwf (place_mut_lift (held := [v]) hp)
          hto_old (.refl rfl) (hbot.consAnonList (held := [v]))
          (Env.UnfoldedPath.consAnonList (held := [v]) hup) hnb hnc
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
                held_moveable_write_acyclic hinv ha hto hm hp hwrite
              have hclosedOld : Value.ClosedCycles old :=
                Env.ClosedCycles.envRead hclosed hreadHeld hnc
              have hclosedValue : Value.ClosedCycles v := Env.ClosedCycles.head_consAnon hclosed
              have hclosedUpdated : Env.ClosedCycles (Ω.update i_l new) :=
                Env.ClosedCycles.writeAt (Env.ClosedCycles.tail_consAnon hclosed)
                  hlook hwrite_new hclosedValue hnc
              have hclosedOut : Env.ClosedCycles ((Ω.update i_l new).pushAnon old) := by
                have hcons : Env.ClosedCycles (Env.consAnon old (Ω.update i_l new)) :=
                  Env.ClosedCycles.consAnon hclosedUpdated hclosedOld
                intro π_l vis ℓ α τ_f τs hreadLoan
                obtain ⟨π_b, β, τ_p, τ_c, v_c, hborrow, hpre⟩ :=
                  hcons hreadLoan.pushAnon_to_consAnon
                exact ⟨π_b, β, τ_p, τ_c, v_c, hborrow.consAnon_to_pushAnon, hpre⟩
              have hi : Env.SimInvariant D Δ Γ [] ((Ω.update i_l new).pushAnon old) :=
                ⟨⟨Env.WellFormedAndLive.pushAnon_of_consAnon hwRestored,
                  Env.AnonDroppable.pushAnon
                    (Env.AnonDroppable.write_place hinv.core.anonDroppable hp hnc hwrite) hforget,
                  Env.OuterFramesFrozen.pushAnon (hinv.core.outerFrozen.write_place hp hnc hwrite) _⟩,
                  hclosedOut⟩
              obtain ⟨hout, hv⟩ := assign_write_framed hinv hvars hp hwrite
              refine ⟨old, _, Ω.update i_l new, hp, hforget, hto_old, hc, hwrite,
                hi, hacyc, ?_, hout, hv⟩
              simpa using himage

end BorrowCheck.LLBCA.Call
