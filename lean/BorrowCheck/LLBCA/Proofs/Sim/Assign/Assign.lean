import BorrowCheck.LLBCA.Proofs.Sim.Assign.Acyclic

namespace BorrowCheck.LLBCA

open BorrowCheck.BC (LftCtx)

theorem assign_sim {Δ : TyVarCtx} {Γ : LftCtx} {Ω : Env} {s : BC.Statement}
    {Ω_r' : BC.Env}
    (hinv : Env.SimInvariant D Δ Γ [] Ω)
    (hbc : BC.EvalStmt D Δ.toBC Γ Ω.toBC s Ω_r')
    (hD : D.WellFormed) :
    StmtSim D Δ Γ Ω s Ω_r' := by
  cases hbc with
  | @assign p rv τ_rv Ω_r₁ τ_dest π_dest Ω_r₂
      hs hrv hacc hdrop hcompat hwr hΩ =>
      subst hs
      subst hΩ
      obtain ⟨Ω₁, v_rv, hrv_l, hinv₁, hΩ₁, hto_rv⟩ :=
        rvalue_sim hrv hinv hD
      rw [← hΩ₁] at hacc hwr
      obtain ⟨hcore₁, hacyc₁⟩ := hinv₁
      obtain ⟨hwf₁, hanon₁⟩ := hcore₁
      obtain ⟨i, Pi⟩ := π_dest
      obtain ⟨v_dest, i_l, hpl, hto_dest, hal_dest, hup⟩ :=
        access_toBC_mut_held (held := [v_rv]) hwf₁ hacc
      cases hpl with
      | base hfind hlook_dest hpe =>
          obtain ⟨Pi₀, hπ, hread_dest⟩ :=
            place_mut_read hpe rfl
          simp only [BC.Path.mk.injEq, List.nil_append] at hπ
          obtain ⟨rfl, rfl⟩ := hπ
          have hlookHeld :
              (Env.consAnon v_rv Ω₁).lookup (i_l + 1) =
                some _ :=
            (consAnon_lookup_succ v_rv Ω₁ i_l).trans
              hlook_dest
          have hreadHeld :
              EnvRead (Env.consAnonList [v_rv] Ω₁)
                ⟨i_l + 1, Pi⟩ v_dest := by
            change EnvRead (Env.consAnon v_rv Ω₁)
              ⟨i_l + 1, Pi⟩ v_dest
            exact EnvRead.base hlookHeld hread_dest.toRead
          have hwf_dest : v_dest.WellFormed D Δ Γ :=
            hwf₁.wellFormed_of_envRead hreadHeld
          have hforget_dest :
              Forgettable D Δ Γ false v_dest :=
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
                      List.mem_cons]
                    exact Or.inr hq)))
          have hwf_v : v_rv.WellFormed D Δ Γ :=
            hwf₁.bindingsWf
              (⟨.anon, .bot (.lit .bool)⟩, v_rv)
              (by simp [Env.consAnonList, Env.consAnon])
          have hal_v : v_rv.AllLive Γ :=
            hwf₁.allLive
              (⟨.anon, .bot (.lit .bool)⟩, v_rv)
              (by simp [Env.consAnonList, Env.consAnon])
          have hsafeShape : v_rv.toBC.AssignmentSafe := by
            rw [hto_rv.toBC_eq]
            exact hrv.result_assignmentSafe
          have hsafe_rv : v_rv.AssignmentSafe :=
            Value.assignmentSafe_of_wellFormed
            hwf₁.lftWf hwf_v hal_v hsafeShape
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
              hto_dest hbotHeld
              (Env.UnfoldedPath.consAnonList (held := [v_rv]) hup)
              hacc.bot_not_mem
          have hacycMoved :
              (Env.consAnon v_dest
                (Env.consAnon v_rv Ω_b)).BorrowAcyclic := by
            change
              (Env.consAnon v_dest
                (Env.consAnonList [v_rv] Ω_b)).BorrowAcyclic
            exact hacyc₁.move_relocate hplHeld hbotHeld
          have hwfSwapped := hwfMoved.swap_heads
          have hacycSwapped :=
            hacycMoved.swap_heads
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
                      MutRead out_new Pi v_rv :=
                    hread_dest.write_new hwrite_new
                  have hlookNew :
                      (Env.consAnon v_dest
                        (Ω₁.update i_l out_new)).lookup
                          (i_l + 1) = some out_new :=
                    (consAnon_lookup_succ v_dest
                      (Ω₁.update i_l out_new) i_l).trans
                      (Env.lookup_update_self hlook_dest)
                  have hwriteRestore :
                      Write out_new Pi
                        (.bot none τ_dest) out_bot :=
                    hwrite_new.replace hwrite_bot
                  have hrestore :
                      EnvWrite
                        (Env.consAnon v_dest
                          (Ω₁.update i_l out_new))
                        ⟨i_l + 1, Pi⟩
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
                                rw [Env.update_override
                                  hlook_dest]
                        _ =
                          (Env.consAnon v_dest
                            (Ω₁.update i_l out_new)).update
                              (i_l + 1) out_bot :=
                          (update_consAnon v_dest
                            (Ω₁.update i_l out_new)
                            i_l out_bot).symm)
                  have hwfRestored :=
                    wf_move_restore hwfSwapped hlookNew
                      hreadNew hto_rv hsafe_rv
                      (BC.Compat.toShape hcompat).symm
                      hrestore hacc.bot_not_mem hacc.var_not_mem
                      (Value.UnfoldedPath.write hwrite_new
                        (hup _ hlook_dest))
                  have hacycRestored :=
                    hacycSwapped.move_restore
                      hwfSwapped hwfRestored hlookNew
                      hreadNew hsafe_rv hrestore
                      hacc.bot_not_mem
                  refine ⟨
                    (Ω₁.update i_l out_new).pushAnon
                      τ_dest v_dest,
                    EvalStmt.assign rfl hrv_l
                      (.base hfind hlook_dest hpe)
                      hto_dest hforget_dest
                      hdrop hcompat_l
                      (EnvWrite.base hlook_new hwrite_new rfl)
                      rfl,
                    ?_, by simpa using hΩ₂⟩
                  exact ⟨⟨
                    Env.WellFormedAndLive.pushAnon_of_consAnon
                      hwfRestored,
                    Env.AnonDroppable.pushAnon
                      (hanon₁.write_place
                        (.base hfind hlook_dest hpe)
                        (EnvWrite.base hlook_new
                          hwrite_new rfl))
                      hforget_dest⟩,
                    hacycRestored.pushAnon_of_consAnon⟩

end BorrowCheck.LLBCA
