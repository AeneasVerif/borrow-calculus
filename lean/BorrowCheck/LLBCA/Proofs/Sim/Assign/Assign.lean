module

public import BorrowCheck.LLBCA.Proofs.Sim.Assign.AssignReloc
public import BorrowCheck.BC.EvalStatement
public import BorrowCheck.LLBCA.Proofs.Sim.Reorg.Subtype
public import BorrowCheck.LLBCA.Proofs.Sim.Operand.ConsWf
public import BorrowCheck.LLBCA.Proofs.Sim.Acyclic

@[expose] public section

namespace BorrowCheck.LLBCA

open BorrowCheck.BC (LftCtx)

/-- Realize assignment using supplied primitive choices and retain their
proof-local endpoint property through the actual destination write. -/
theorem assign_sim_realization {Δ : TyVarCtx} {Γ : LftCtx} {n : Nat} {Ω : Env}
    {s : BC.Statement} {p₀ : BC.Place} {rv₀ : BC.Rvalue}
    {P : Env → Prop}
    (hchoose : ∀ {Ω rv τ Ω_r'},
      BC.EvalRv D Δ.toBC Γ Ω.toBC rv τ Ω_r' →
      Env.SimInvariant D Δ Γ [] Ω → Ω.BorrowDepAcyclic → P Ω →
      ∃ Ω' v, EvalRv D Δ Γ Ω rv v Ω' ∧ Env.SimInvariant D Δ Γ [v] Ω' ∧
        Ω'.toBC = Ω_r' ∧ ToBC v τ ∧ P (Env.consAnon v Ω'))
    (hfinish : ∀ {Ω Ω' p v old π},
      Env.SimInvariant D Δ Γ [v] Ω → P (Env.consAnon v Ω) →
      Place Γ Ω p .mut old π → EnvWrite Ω π v Ω' → P (Ω'.pushAnon old))
    (hs : s = .assign p₀ rv₀) (hD : D.WellFormed) :
    Env.SimInvariant D Δ Γ [] Ω → Ω.BorrowDepAcyclic →
    ∀ Out, BC.EvalStmt D Δ.toBC Γ Ω.toBC s Out → P Ω →
      ∃ Ω', EvalStmt D Δ Γ Ω n s (.state .unit Γ Ω') ∧
        Outcome.Sim D Δ Out (.state .unit Γ Ω') ∧ P Ω' := by
  intro hinv hacyc Out hbc hP
  cases hbc with
  | @abort _ _ _ _ hs' _ => exact absurd (hs.symm.trans hs') (by simp)
  | @nop _ _ _ _ hs' _ => exact absurd (hs.symm.trans hs') (by simp)
  | @«return» _ _ _ _ hs' _ => exact absurd (hs.symm.trans hs') (by simp)
  | @«break» _ _ _ _ _ hs' _ => exact absurd (hs.symm.trans hs') (by simp)
  | @«continue» _ _ _ _ _ hs' _ => exact absurd (hs.symm.trans hs') (by simp)
  | @free _ _ _ _ _ _ _ _ _ hs' _ _ _ _ _ =>
      exact absurd (hs.symm.trans hs') (by simp)
  | @switch _ _ _ _ _ _ _ _ _ _ _ hs' _ _ _ _ _ _ =>
      exact absurd (hs.symm.trans hs') (by simp)
  | matchCons hs' _ _ _ _ =>
      exact absurd (hs.symm.trans hs') (by simp)
  | matchAdt hs' _ _ _ _ _ _ _ =>
      exact absurd (hs.symm.trans hs') (by simp)
  | @loop _ _ _ _ _ _ _ _ hs' _ _ _ _ _ _ =>
      exact absurd (hs.symm.trans hs') (by simp)
  | @call _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ hs'
      _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ =>
      exact absurd (hs.symm.trans hs') (by simp)
  | @assign _ _ _ _ p rv τ_rv Ω_r₁ τ_dest π_dest Ω_r₂
      hs' hrv hacc hdrop hcompat hwr hOut =>
      subst hs'
      subst hOut
      obtain ⟨Ω₁, v_rv, hrv_l, hinv₁, hΩ₁, hto_rv, hP₁⟩ :=
        hchoose hrv hinv hacyc hP
      rw [← hΩ₁] at hacc hwr
      have hcore₁ := hinv₁.core
      have hclosed₁ :
          Env.ClosedCycles (Env.consAnonList [v_rv] Ω₁) := hinv₁.closedCycles
      obtain ⟨hwf₁, hanon₁, hfrozen₁⟩ := hcore₁
      obtain ⟨i, Pi⟩ := π_dest
      obtain ⟨v_dest, i_l, hpl, hto_dest, hal_dest, hup⟩ :=
        access_toBC_mut_held (held := [v_rv]) hwf₁
          (Env.ClosedCycles.tail_consAnon hclosed₁) hacc
      cases hpl with
      | base hfind hlook_dest hpe =>
          rcases place_mut_read hpe rfl with
            ⟨Pi₀, hπ, hread_dest⟩ | hcyc
          case inr => exact absurd hcyc (BC.PathElems.cycle_not_mem_toLLBCA Pi)
          simp only [Path.mk.injEq, List.nil_append] at hπ
          obtain ⟨rfl, rfl⟩ := hπ
          have hlookHeld :
              (Env.consAnon v_rv Ω₁).lookup (i_l + 1) =
                some _ :=
            (consAnon_lookup_succ v_rv Ω₁ i_l).trans
              hlook_dest
          have hreadHeld :
              EnvRead (Env.consAnonList [v_rv] Ω₁)
                ⟨i_l + 1, BC.PathElems.toLLBCA Pi⟩ v_dest := by
            change EnvRead (Env.consAnon v_rv Ω₁)
              ⟨i_l + 1, BC.PathElems.toLLBCA Pi⟩ v_dest
            exact EnvRead.base hlookHeld hread_dest.toRead
          -- A `.mut` place never enters a shared loan, so the accessed value is
          -- well formed at the *ambient* index `∅`, not merely at some index;
          -- `Forgettable.of_toBC` ties the two indices, and `hdrop` is at `∅`.
          have hwf_dest : v_dest.WellFormed D Δ Γ ∅ := by
            obtain ⟨p, hget, hvalue⟩ :=
              Option.map_eq_some_iff.mp hlook_dest
            have hrootWf := hwf₁.bindingsWf p (by
              simp only [Env.consAnonList, Env.consAnon,
                Env.bindings_cons_binding, List.mem_cons]
              exact Or.inr (List.mem_of_getElem? hget))
            rw [hvalue] at hrootWf
            exact hrootWf.mutRead hread_dest
          have hforget_dest :
              Forgettable D Δ Γ ∅ false v_dest :=
            Forgettable.of_toBC hD hwf_dest hto_dest hdrop
          have hcompat_l : Compat D v_rv v_dest :=
            ⟨τ_rv, τ_dest, hto_rv, hto_dest, hcompat⟩
          obtain ⟨Ω₂, hwl⟩ :=
            writeExists_of_place
              (.base hfind hlook_dest hpe) v_rv
          have hΩ₂ :=
            envWrite_toBC
              (.base hfind hlook_dest hpe)
              hacc hwl hwr hto_rv
              (fun q hq =>
                Value.WellFormed.consIndexed _
                  (hwf₁.bindingsWf q (by
                    simp only [Env.consAnonList, Env.consAnon,
                      Env.bindings_cons_binding, List.mem_cons]
                    exact Or.inr hq)))
          have hwf_v : v_rv.WellFormed D Δ Γ ∅ :=
            hwf₁.bindingsWf
              (.anon, v_rv)
              (by simp [Env.consAnonList, Env.consAnon])
          have hal_v : v_rv.AllValidLifetimes Γ :=
            hwf₁.allLive
              (.anon, v_rv)
              (by simp [Env.consAnonList, Env.consAnon])
          obtain ⟨Ω_b, hbot⟩ :=
            writeExists_of_place
              (.base hfind hlook_dest hpe)
              (.bot none τ_dest)
          have hplHeld :=
            place_mut_lift (held := [v_rv])
              (.base hfind hlook_dest hpe)
          have hbotHeld :=
            hbot.consAnonList (held := [v_rv])
          have hwfMoved :
              Env.WellFormedAndLive D Δ Γ
                (Env.consAnon v_dest
                  (Env.consAnon v_rv Ω_b)) := by
            change WellFormedVal D Δ Γ v_dest
              (Env.consAnonList [v_rv] Ω_b)
            exact wf_move_relocate hwf₁ hplHeld
              hto_dest (BC.Compat.refl rfl) hbotHeld
              (Env.UnfoldedPath.consAnonList (held := [v_rv]) hup)
              (BC.PathElems.bot_not_mem_toLLBCA Pi) (BC.PathElems.cycle_not_mem_toLLBCA Pi)
          have hwfSwapped := hwfMoved.swap_heads
          cases hwl with
          | @base old_new out_new hlook_new
              hwrite_new hΩ₂ =>
              have hrootNew :=
                Option.some.inj
                  (hlook_dest.symm.trans hlook_new)
              subst hrootNew
              cases hbot with
              | @base old_bot out_bot hlook_bot
                  hwrite_bot hΩ_b =>
                  have hrootBot :=
                    Option.some.inj
                      (hlook_dest.symm.trans hlook_bot)
                  subst hrootBot
                  subst hΩ₂
                  subst hΩ_b
                  have hreadNew :
                      MutRead out_new (BC.PathElems.toLLBCA Pi) v_rv :=
                    hread_dest.write_new hwrite_new
                  have hlookNew :
                      (Env.consAnon v_dest
                        (Ω₁.update i_l out_new)).lookup
                          (i_l + 1) = some out_new :=
                    (consAnon_lookup_succ v_dest
                      (Ω₁.update i_l out_new) i_l).trans
                      (Env.lookup_update_self hlook_dest)
                  have hwriteRestore :
                      Write out_new (BC.PathElems.toLLBCA Pi)
                        (.bot none τ_dest) out_bot :=
                    hwrite_new.replace hwrite_bot
                  have hrestore :
                      EnvWrite
                        (Env.consAnon v_dest
                          (Ω₁.update i_l out_new))
                        ⟨i_l + 1, BC.PathElems.toLLBCA Pi⟩
                        (.bot none τ_dest)
                        (Env.consAnon v_dest
                          (Ω₁.update i_l out_bot)) := by
                    exact EnvWrite.base hlookNew
                      hwriteRestore
                      (calc
                        Env.consAnon v_dest
                            (Ω₁.update i_l out_bot) =
                          Env.consAnon v_dest
                            ((Ω₁.update i_l out_new).update
                              i_l out_bot) := by
                                rw [Env.update_override]
                        _ =
                          (Env.consAnon v_dest
                            (Ω₁.update i_l out_new)).update
                              (i_l + 1) out_bot :=
                          (update_consAnon v_dest
                            (Ω₁.update i_l out_new)
                            i_l out_bot).symm)
                  have hwfRestored :=
                    wf_move_restore hwfSwapped hlookNew
                      hreadNew hto_rv
                      (BC.Compat.toShape hcompat).symm
                      hrestore (BC.PathElems.bot_not_mem_toLLBCA Pi)
                      (Value.UnfoldedPath.write hwrite_new
                        (hup _ hlook_dest))
                  have hPOut := hfinish hinv₁ hP₁
                    (.base hfind hlook_dest hpe)
                    (EnvWrite.base hlook_new hwrite_new rfl)
                  refine ⟨
                    (Ω₁.update i_l out_new).pushAnon v_dest,
                    EvalStmt.assign rfl hrv_l
                      (.base hfind hlook_dest hpe)
                      hforget_dest hto_dest hcompat_l
                      (EnvWrite.base hlook_new hwrite_new rfl)
                      rfl rfl,
                    ⟨?_,
                    Env.BorrowDepAcyclic.assign_restore hD hinv hacyc hrv_l
                      hinv₁ (.base hfind hlook_dest hpe)
                      (BC.PathElems.bot_not_mem_toLLBCA Pi)
                      (BC.PathElems.cycle_not_mem_toLLBCA Pi)
                      (EnvWrite.base hlook_new hwrite_new rfl),
                    by
                      simp only [Set.mem_singleton_iff,
                        BC.Outcome.state.injEq, true_and]
                      simpa using hΩ₂⟩, hPOut⟩
                  have hclosedDest : Value.ClosedCycles v_dest :=
                    Env.ClosedCycles.envRead hclosed₁ hreadHeld
                      (BC.PathElems.cycle_not_mem_toLLBCA Pi)
                  have hclosedRv : Value.ClosedCycles v_rv :=
                    Env.ClosedCycles.head_consAnon hclosed₁
                  have hclosedUpdated :
                      Env.ClosedCycles (Ω₁.update i_l out_new) :=
                    Env.ClosedCycles.writeAt
                      (Env.ClosedCycles.tail_consAnon hclosed₁)
                      hlook_dest hwrite_new hclosedRv
                      (BC.PathElems.cycle_not_mem_toLLBCA Pi)
                  have hclosedOut :
                      Env.ClosedCycles
                        ((Ω₁.update i_l out_new).pushAnon
                          v_dest) := by
                    have hcons :
                        Env.ClosedCycles
                          (Env.consAnon v_dest
                            (Ω₁.update i_l out_new)) :=
                      Env.ClosedCycles.consAnon
                        hclosedUpdated hclosedDest
                    intro π_l vis ℓ α τ_f τs hreadLoan
                    obtain ⟨π_b, β, τ_p, τ_c, v_c, hborrow, hpre⟩ :=
                      hcons hreadLoan.pushAnon_to_consAnon
                    exact ⟨π_b, β, τ_p, τ_c, v_c,
                      hborrow.consAnon_to_pushAnon, hpre⟩
                  exact ⟨⟨
                    Env.WellFormedAndLive.pushAnon_of_consAnon
                      hwfRestored,
                    Env.AnonDroppable.pushAnon
                      (hanon₁.write_place
                        (.base hfind hlook_dest hpe)
                        (BC.PathElems.cycle_not_mem_toLLBCA Pi)
                        (EnvWrite.base hlook_new
                          hwrite_new rfl))
                      hforget_dest,
                    Env.OuterFramesFrozen.pushAnon
                      (hfrozen₁.write_place
                        (.base hfind hlook_dest hpe)
                        (BC.PathElems.cycle_not_mem_toLLBCA Pi)
                        (EnvWrite.base hlook_new
                          hwrite_new rfl)) _⟩,
                    hclosedOut⟩

/-- **`Eval-Assign` simulates.**

    BC statement evaluation produces a *set* of outcomes
    (`doc/BC/13-statements.typ`), and an assignment always succeeds with the
    singleton `{((), Γ, Ω₂)}`; the LLBC^α rule produces the single outcome
    `((), Γ, Ω')`, so the obligation is to land on that one BC outcome.

    The hypothesis `hs` pins `s` down to an assignment, and the remaining BC
    statement rules are discharged by contradiction. The fuel index `n` is
    irrelevant here: an assignment neither loops nor calls. -/
theorem assign_sim {Δ : TyVarCtx} {Γ : LftCtx} {n : Nat} {Ω : Env}
    {s : BC.Statement} {p₀ : BC.Place} {rv₀ : BC.Rvalue}
    (hs : s = .assign p₀ rv₀) (hD : D.WellFormed) :
    StmtSim D Δ Γ n Ω s := by
  have hchoose : ∀ {Ω rv τ Ω_r'},
      BC.EvalRv D Δ.toBC Γ Ω.toBC rv τ Ω_r' →
      Env.SimInvariant D Δ Γ [] Ω → Ω.BorrowDepAcyclic → True →
      ∃ Ω' v, EvalRv D Δ Γ Ω rv v Ω' ∧ Env.SimInvariant D Δ Γ [v] Ω' ∧
        Ω'.toBC = Ω_r' ∧ ToBC v τ ∧ True := by
    intro Ω rv τ Ω_r' hbc hinv ha hP
    obtain ⟨Ω', v, he, hi, hb, ht⟩ := rvalue_sim hbc hinv ha hD
    exact ⟨Ω', v, he, hi, hb, ht, hP⟩
  intro hinv ha Out hbc
  obtain ⟨Ω', he, hi, hP⟩ :=
    assign_sim_realization (P := fun _ => True) hchoose
      (fun _ hP _ _ => hP) hs hD hinv ha Out hbc trivial
  exact ⟨.state .unit Γ Ω', he, hi⟩

end BorrowCheck.LLBCA

end
