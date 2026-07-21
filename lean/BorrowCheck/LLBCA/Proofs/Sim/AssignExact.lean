import BorrowCheck.LLBCA.Proofs.Sim.Rvalue.Exact
import BorrowCheck.BC.EvalStatement

namespace BorrowCheck.LLBCA

open BorrowCheck.BC (LftCtx)

/-- Exact conversion preserves assignability. -/
theorem toBC_isAssignable {v : Value} {τ : BC.Value} (h : ToBC v τ) :
    v.isAssignable = τ.isAssignable := by
  induction h with
  | lit hv hτ => subst hv; subst hτ; rfl
  | pair hv hτ _ _ ih₁ ih₂ =>
      subst hv; subst hτ
      simp only [Value.isAssignable, BC.Value.isAssignable, ih₁, ih₂]
  | mutLoan hv hτ => subst hv; subst hτ; rfl
  | mutBorrow hv _ hτ _ => subst hv; subst hτ; rfl
  | virtualMutLoan hv hτ => subst hv; subst hτ; rfl
  | shrLoan hv _ hτ _ => subst hv; subst hτ; rfl
  | shrBorrow hv hτ => subst hv; subst hτ; rfl
  | box hv _ hτ ih => subst hv; subst hτ; simp [Value.isAssignable, BC.Value.isAssignable, ih]
  | bot hv hτ => subst hv; subst hτ; rfl

@[simp] theorem Env.toBC_pushAnon (Ω : Env) (τ : BC.Value) (v : Value) :
    (Ω.pushAnon τ v).toBC = Ω.toBC := by
  rfl

theorem Env.AnonDroppable.pushAnon {Γ : LftCtx} {Ω : Env} {τ : BC.Value} {v : Value}
    (h : Env.AnonDroppable Γ Ω) (hdrop : HasType Γ v (.bot τ)) :
    Env.AnonDroppable Γ (Ω.pushAnon τ v) := by
  intro b w hmem hAnon
  simp only [Env.pushAnon, List.mem_cons] at hmem
  rcases hmem with hhead | htail
  · injection hhead with hb hw
    subst b; subst w
    exact ⟨τ, hdrop⟩
  · exact h htail hAnon

theorem EnvRead.pushAnon_to_consAnon {Ω : Env} {τ : BC.Value} {v r : Value}
    {π : BC.Path} (h : EnvRead (Ω.pushAnon τ v) π r) :
    EnvRead (Env.consAnon v Ω) π r := by
  cases h with
  | base hlook hread =>
      exact EnvRead.base (by
        obtain ⟨i, P⟩ := π
        cases i <;> exact hlook) hread

theorem Env.VmlTyped.assign_swap {Γ : LftCtx} {Ω Ω' : Env} {p : BC.Place}
    {v_rv v_dest : Value} {i : Nat} {Pi : BC.PathElems} {τ_dest : BC.Value}
    (hvml : Env.VmlTyped Γ (Env.consAnon v_rv Ω))
    (hpl : Place Ω p .mut v_dest ⟨i, Pi⟩)
    (hwr : EnvWrite Ω ⟨i, Pi⟩ v_rv Ω') :
    Env.VmlTyped Γ (Ω'.pushAnon τ_dest v_dest) := by
  cases hpl with
  | base hfind hlook hpe =>
      obtain ⟨Pi₀, hπ, hread_dest⟩ := place_mut_read hpe rfl
      simp only [BC.Path.mk.injEq, List.nil_append] at hπ
      obtain ⟨rfl, rfl⟩ := hπ
      cases hwr with
      | base hlook_w hwrite hΩ' =>
          have hroot := Option.some.inj (hlook.symm.trans hlook_w)
          subst hroot
          subst hΩ'
          intro π α w τ hread
          have hread' := EnvRead.pushAnon_to_consAnon hread
          obtain ⟨pos, R⟩ := π
          cases pos with
          | zero =>
              rw [consAnon_envRead_zero] at hread'
              have hold : EnvRead Ω ⟨i, Pi ++ R⟩ (.virtualMutLoan α w τ) :=
                EnvRead.base hlook (hread_dest.toRead.append hread')
              exact hvml ((consAnon_envRead_succ (v := v_rv)).mpr hold)
          | succ k =>
              rw [consAnon_envRead_succ] at hread'
              by_cases hk : k = i
              · subst k
                cases hread' with
                | base hlook' hread_out =>
                    rw [Env.lookup_update_self hlook_w] at hlook'
                    injection hlook' with hout
                    subst hout
                    rcases write_readI hwrite hread_out with
                      ⟨hdis, hread_old⟩ |
                      ⟨St, hR, hread_new⟩ |
                      ⟨St, hPi, hSt, mid, hread_mid, hwrite_mid⟩
                    · exact hvml ((consAnon_envRead_succ (v := v_rv)).mpr
                        (EnvRead.base hlook hread_old))
                    · subst hR
                      exact hvml ((consAnon_envRead_zero).mpr hread_new)
                    · have hpre : R <+: Pi := ⟨St, hPi.symm⟩
                      have hne : R ≠ Pi := by
                        rintro rfl
                        exact hSt (by simpa using hPi.symm)
                      have hdesc :=
                        ancestor_descendable hread_dest hread_mid hpre hne
                      rcases write_out_descendable hwrite_mid hSt hdesc with
                        ⟨x, hx⟩ | ⟨a, b, c, d, hx⟩ |
                        ⟨x, σ, hx⟩ | ⟨a, b, hx⟩ <;>
                        simp at hx
              · cases hread' with
                | base hlook' hread_out =>
                    rw [Env.lookup_update_ne (fun heq => hk heq.symm)] at hlook'
                    exact hvml ((consAnon_envRead_succ (v := v_rv)).mpr
                      (EnvRead.base hlook' hread_out))

/-- Exact assignment simulation.

    The held-prefix exact access bridge permits destination access in bare `Ω₁` while using the
    stronger invariant on `consAnon v_rv Ω₁`. The remaining blocker is the final relocation
    theorem: writing `v_rv` into the destination and pushing the displaced `v_dest` anonymously
    must preserve `WellFormed` and `VmlTyped` by swapping their two logical locations. -/
theorem assign_sim_exact {Γ : LftCtx} {Ω : Env} {s : BC.Statement}
    {Γ' : LftCtx} {Ω_r' : BC.Env}
    (hinv : Env.SimInvariant Γ [] Ω)
    (hbc : BC.EvalStmt Γ Ω.toBC s Γ' Ω_r') :
    ExactStmtSim Γ Ω s Γ' Ω_r' := by
  cases hbc with
  | @assign p rv τ_rv Ω_r₁ τ_dest π_dest Ω_r₂
      hs hrv hacc hassign hdrop hcompat hwr hΓ hΩ =>
      subst hs; subst hΓ; subst hΩ
      obtain ⟨Ω₁, v_rv, hrv_l, hinv₁, hΩ₁, hto_rv⟩ :=
        rvalue_sim_exact hrv hinv
      rw [← hΩ₁] at hacc hwr
      obtain ⟨hwf₁, hvml₁, hanon₁⟩ := hinv₁
      obtain ⟨i, Pi⟩ := π_dest
      obtain ⟨v_dest, i_l, hpl, hto_dest, hal_dest⟩ :=
        access_sim_mut_exact_held (held := [v_rv]) hwf₁ hacc
      have hassign_dest : v_dest.isAssignable = true := by
        rw [toBC_isAssignable hto_dest]
        exact hassign
      have hcompat_l : Compat v_rv v_dest :=
        ⟨τ_rv, τ_dest, hto_rv, hto_dest, hcompat⟩
      obtain ⟨Ω₂, hwl⟩ := writeExists_of_place hpl v_rv
      have hΩ₂ := envWrite_exact hpl hacc hwl hwr hto_rv
      refine ⟨Ω₂.pushAnon τ_dest v_dest,
        EvalStmt.assign rfl hrv_l hpl hassign_dest hto_dest hdrop hcompat_l hwl rfl rfl,
        ?_, by simpa using hΩ₂⟩
      refine ⟨?_, ?_, ?_⟩
      · -- Blocker: assignment swap relocation for `WellFormed`.
        sorry
      · change Env.VmlTyped Γ' (Ω₂.pushAnon τ_dest v_dest)
        change Env.VmlTyped Γ' (Env.consAnon v_rv Ω₁) at hvml₁
        exact hvml₁.assign_swap hpl hwl
      · exact Env.AnonDroppable.pushAnon
          (hanon₁.write_place hpl hwl) ⟨τ_dest, hto_dest, hdrop⟩

end BorrowCheck.LLBCA
