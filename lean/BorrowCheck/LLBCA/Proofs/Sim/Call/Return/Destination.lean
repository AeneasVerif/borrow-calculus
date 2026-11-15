module

public import BorrowCheck.LLBCA.Proofs.Sim.Call.Return.HeldRestoreAcyclic
public import BorrowCheck.LLBCA.Proofs.Sim.Call.Framing.Operations.AssignFraming

@[expose] public section

namespace BorrowCheck.LLBCA.Call

/-- Store the already-selected held result at the actual caller destination.
No rvalue evaluation or reorganization is inserted into this runtime step. -/
theorem store_held_result
    {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ₀ Γ : LftCtx}
    {Ω : Env} {v : Value} {τ τ_dest : BC.Value} {p : BC.Place}
    {π_dest : BC.Path} {Ω_r' : BC.Env}
    (hinv : Env.SimInvariant D Δ Γ [v] Ω) (hvH : v.toBC.lifetimes ∩ Γ.hidden = ∅)
    (hvars : ∀ b ∈ (Env.consAnonList [v] Ω).bindings, ∀ {P name w},
      Read b.2 P (.var name w) → w.FrozenValue Γ₀)
    (hto : v.toBC = τ) (hm : τ.isMoveable D Δ.toBC)
    (hacc : BC.EnvAccess Γ Ω.toBC p .mut τ_dest π_dest)
    (hdrop : BC.Forgettable D Δ.toBC Γ ∅ false τ_dest)
    (hcompat : BC.Compat D τ τ_dest)
    (hwr : BC.EnvWrite Ω.toBC π_dest τ Ω_r') :
    ∃ (old : Value) (π : Path) (Ω_w : Env),
      Place Γ Ω p .mut old π ∧ Forgettable D Δ Γ ∅ false old ∧
      old.toBC = τ_dest ∧ Compat D v old ∧ EnvWrite Ω π v Ω_w ∧
      Env.SimInvariant D Δ Γ [] (Ω_w.pushAnon old) ∧
      (Ω_w.pushAnon old).toBC = Ω_r' ∧ (Ω_w.pushAnon old).outFrames = Ω.outFrames ∧
      (∀ b ∈ (Ω_w.pushAnon old).bindings, ∀ {P name w},
        Read b.2 P (.var name w) → w.FrozenValue Γ₀) := by
  have hD := hinv.core.wellFormedAndLive.declsWf
  have hclosed : Env.ClosedCycles (Env.consAnonList [v] Ω) := hinv.closedCycles
  have hwf := hinv.core.wellFormedAndLive
  obtain ⟨i, Pi⟩ := π_dest
  have hnb := BC.PathElems.bot_not_mem_toLLBCA Pi
  obtain ⟨old, i_l, hpl, hto_old, hal_old, hup, hmut⟩ :=
    access_toBC_mut_held_supported (held := [v]) hwf (Env.ClosedCycles.tail_consAnon hclosed) hacc
  have hfindOut := hpl.findVarPos_of_closed (Env.ClosedCycles.tail_consAnon hclosed)
  cases hpl with
  | @base i_root root hfind hlook hpe =>
      have hpos : i_root = i_l := Option.some.inj (hfind.symm.trans hfindOut)
      subst i_root
      have hread := place_mut_read hmut hlook
      have hw_old : old.WellFormed D Δ Γ ∅ := by
        obtain ⟨q, hq, hvalue⟩ := Option.map_eq_some_iff.mp hlook
        have hroot := hwf.bindingsWf q (by
          simp only [Env.consAnonList, Env.consAnon, Env.bindings_cons_binding, List.mem_cons]
          exact Or.inr (List.mem_of_getElem? hq))
        rw [hvalue] at hroot
        exact hroot.mutRead hread
      have hforget : Forgettable D Δ Γ ∅ false old :=
        Forgettable.of_toBC hD hw_old hal_old
          (hinv.core.hiddenWf.listsFree (π := ⟨i_l + 1, BC.PathElems.toLLBCA Pi⟩)
            (EnvRead.base ((consAnon_lookup_succ v Ω i_l).trans hlook) hread.toRead))
          hto_old hdrop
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
          hto_old (.refl rfl) (hto_old ▸ (hw_old.weak hD).toBCWF) (hbot.consAnonList (held := [v]))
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
                held_moveable_write_acyclic hinv hvH hto hm hp hwrite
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
              obtain ⟨hout, hv⟩ := assign_write_framed hinv hvars hp hwrite
              have hlistsD : ((Ω.update i_l new).pushAnon old).hiddenLists ⊆
                  (Env.consAnonList [v] Ω).hiddenLists := by
                intro η hη
                obtain ⟨q, hq, hηq⟩ := Env.mem_hiddenLists.mp hη
                rw [Env.bindings_pushAnon] at hq
                rcases List.mem_cons.mp hq with rfl | hq
                · exact Env.mem_hiddenLists_consAnonList.mpr
                    (Or.inr ((place_envRead hp).hiddenLists_subset hηq))
                · rcases Finset.mem_union.mp
                    (hwrite.hiddenLists_subset (Env.mem_hiddenLists.mpr ⟨q, hq, hηq⟩)) with h | h
                  · exact Env.mem_hiddenLists_consAnonList.mpr (Or.inr h)
                  · exact Env.mem_hiddenLists_consAnonList.mpr (Or.inl ⟨v, by simp, h⟩)
              have hXD : Γ.hidden \ (Env.consAnonList [v] Ω).hiddenLists ⊆
                  Γ.hidden \ ((Ω.update i_l new).pushAnon old).hiddenLists :=
                Finset.sdiff_subset_sdiff (subset_refl _) hlistsD
              have hmemD : ∀ (x : String) (w : Value),
                  (.named x, w) ∈ ((Ω.update i_l new).pushAnon old).outFrames.bindings →
                  (.named x, w) ∈ (Env.consAnonList [v] Ω).outFrames.bindings := by
                intro x w hm
                rw [hout] at hm
                rwa [Env.outFrames_consAnonList]
              have hi : Env.SimInvariant D Δ Γ [] ((Ω.update i_l new).pushAnon old) :=
                ⟨⟨Env.WellFormedAndLive.pushAnon_of_consAnon hwRestored,
                  Env.AnonDroppable.pushAnon
                    (Env.AnonDroppable.write_place hinv.core.anonDroppable hp
                      hclosed.tail_consAnon hwrite) hforget,
                  hinv.core.outerView.of_subset (subset_refl _) hXD hmemD,
                  hinv.core.outerKept.of_subset (subset_refl _) hXD hmemD,
                  by
                    have hhid₁ : Env.HiddenWf Γ (Env.consAnon v Ω) := hinv.core.hiddenWf
                    have h3 : ∀ x w, (BC.Binder.named x, w) ∈ Ω.bindings →
                        w.toBC.lifetimes ∩ Γ.hidden = ∅ := fun x w hm =>
                      hhid₁.2.2 x w (by
                        rw [Env.bindings_consAnon]
                        exact List.mem_cons_of_mem _ hm)
                    exact hhid₁.swapInto (EnvRead.base hlook hread.toRead) hwrite
                      (Env.namedAvoid_update_union h3 hlook
                        (hwrite_new.toBC_lifetimes_subset hread.toRead) hvH)⟩,
                  hclosedOut, hacyc⟩
              refine ⟨old, _, Ω.update i_l new, hp, hforget, hto_old, hc, hwrite,
                hi, ?_, hout, hv⟩
              simpa using himage

end BorrowCheck.LLBCA.Call
