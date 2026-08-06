import BorrowCheck.LLBCA.Proofs.Sim.Access

namespace BorrowCheck.LLBCA

open BorrowCheck.BC (PathElems)

private theorem WriteRead.derefBox_inv {v out : Value} {Pi : PathElems}
    (h : WriteRead (.box v) (.deref :: Pi) out) :
    WriteRead v Pi out := by
  cases h with
  | base hPi hout => simp_all
  | derefBox hv hPi hinner => simp_all
  | derefMutBorrow hv hPi hinner => simp_all
  | shrLoan hv hPi hinner => simp_all
  | fakeMutLoan hv hPi hinner => simp_all
  | virtualBottom hv hPi hinner => simp_all
  | fieldFst hv hPi hinner => simp_all
  | fieldSnd hv hPi hinner => simp_all

private theorem WriteRead.derefMutBorrow_inv
    {ℓ : LoanId} {α₀ : Lifetime} {α : Option Lifetime}
    {τ_p : BC.Value} {v out : Value} {Pi : PathElems}
    (h : WriteRead (.mutBorrow ℓ α₀ α τ_p v) (.deref :: Pi) out) :
    WriteRead v Pi out := by
  cases h with
  | base hPi hout => simp_all
  | derefBox hv hPi hinner => simp_all
  | derefMutBorrow hv hPi hinner => simp_all
  | shrLoan hv hPi hinner => simp_all
  | fakeMutLoan hv hPi hinner => simp_all
  | virtualBottom hv hPi hinner => simp_all
  | fieldFst hv hPi hinner => simp_all
  | fieldSnd hv hPi hinner => simp_all

private theorem WriteRead.shrLoan_inv
    {ℓ : LoanId} {α : Option Lifetime}
    {v out : Value} {Pi : PathElems}
    (h : WriteRead (.shrLoan ℓ α v) (.loan :: Pi) out) :
    WriteRead v Pi out := by
  cases h with
  | base hPi hout => simp_all
  | derefBox hv hPi hinner => simp_all
  | derefMutBorrow hv hPi hinner => simp_all
  | shrLoan hv hPi hinner => simp_all
  | fakeMutLoan hv hPi hinner => simp_all
  | virtualBottom hv hPi hinner => simp_all
  | fieldFst hv hPi hinner => simp_all
  | fieldSnd hv hPi hinner => simp_all

private theorem WriteRead.fakeMutLoan_inv
    {α : Option Lifetime} {v out : Value} {Pi : PathElems}
    (h : WriteRead (.fakeMutLoan α v) (.loan :: Pi) out) :
    WriteRead v Pi out := by
  cases h with
  | base hPi hout => simp_all
  | derefBox hv hPi hinner => simp_all
  | derefMutBorrow hv hPi hinner => simp_all
  | shrLoan hv hPi hinner => simp_all
  | fakeMutLoan hv hPi hinner => simp_all
  | virtualBottom hv hPi hinner => simp_all
  | fieldFst hv hPi hinner => simp_all
  | fieldSnd hv hPi hinner => simp_all

private theorem WriteRead.fieldFst_inv
    {v₁ v₂ out : Value} {Pi : PathElems}
    (h : WriteRead (.pair v₁ v₂) (.fst :: Pi) out) :
    WriteRead v₁ Pi out := by
  cases h with
  | base hPi hout => simp_all
  | derefBox hv hPi hinner => simp_all
  | derefMutBorrow hv hPi hinner => simp_all
  | shrLoan hv hPi hinner => simp_all
  | fakeMutLoan hv hPi hinner => simp_all
  | virtualBottom hv hPi hinner => simp_all
  | fieldFst hv hPi hinner => simp_all
  | fieldSnd hv hPi hinner => simp_all

private theorem WriteRead.fieldSnd_inv
    {v₁ v₂ out : Value} {Pi : PathElems}
    (h : WriteRead (.pair v₁ v₂) (.snd :: Pi) out) :
    WriteRead v₂ Pi out := by
  cases h with
  | base hPi hout => simp_all
  | derefBox hv hPi hinner => simp_all
  | derefMutBorrow hv hPi hinner => simp_all
  | shrLoan hv hPi hinner => simp_all
  | fakeMutLoan hv hPi hinner => simp_all
  | virtualBottom hv hPi hinner => simp_all
  | fieldFst hv hPi hinner => simp_all
  | fieldSnd hv hPi hinner => simp_all

theorem write_toBC_along_access {Γ : BC.LftCtx}
    {nv old_l new_l : Value} {nt old_r new_r new_r' : BC.Value}
    {P : BC.Projs} {Pi : PathElems} {k : BC.Capa} {read_l : Value}
    (hacc : BC.Access Γ old_r P k nt Pi)
    (hk : k = .mut ∨ k = .noShrDeref)
    (hto_old : ToBC old_l old_r) (hto_new : ToBC nv new_r)
    (hread : WriteRead old_l Pi read_l)
    (hwl : Write old_l Pi nv new_l)
    (hwr : BC.Write old_r Pi new_r new_r') :
    ToBC new_l new_r' := by
  induction hacc generalizing old_l new_l new_r' read_l with
  | base hP hnt hPi =>
      subst hP
      subst hnt
      subst hPi
      cases hwl with
      | base _ hout =>
          subst hout
          cases hwr with
          | base _ hout =>
              subst hout
              exact hto_new
          | derefBox _ hp _ _ => simp at hp
          | derefMutBorrow _ hp _ _ => simp at hp
          | derefShrBorrow _ hp _ _ => simp at hp
          | mutLoan _ hp _ _ => simp at hp
          | shrLoan _ hp _ _ => simp at hp
          | fieldFst _ hp _ _ => simp at hp
          | fieldSnd _ hp _ _ => simp at hp
      | derefBox _ hp _ _ => simp at hp
      | derefMutBorrow _ hp _ _ => simp at hp
      | deadMutBorrow _ hp _ _ => simp at hp
      | deadShrBorrow _ hp _ _ => simp at hp
      | virtualMutLoan _ hp _ _ => simp at hp
      | fakeMutLoan _ hp _ _ => simp at hp
      | bot _ hp _ _ => simp at hp
      | shrLoan _ hp _ _ => simp at hp
      | fieldFst _ hp _ _ => simp at hp
      | fieldSnd _ hp _ _ => simp at hp
  | derefBox hv hP hPi _ ih =>
      subst hv
      subst hP
      subst hPi
      obtain ⟨v_inner, rfl, hto_inner⟩ := toBC_box_inv hto_old
      cases hwl with
      | derefBox hvl hpL hout hwl' =>
          injection hvl with hv
          subst hv
          injection hpL with _ hPi
          subst hPi
          subst hout
          cases hwr with
          | derefBox hvr hpr hout hwr' =>
              injection hvr with hτ
              subst hτ
              injection hpr with _ hPiR
              subst hPiR
              subst hout
              exact ToBC.box rfl
                (ih hk hto_inner hread.derefBox_inv hwl' hwr') rfl
          | base hp _ => simp at hp
          | derefMutBorrow h _ _ _ => simp at h
          | derefShrBorrow h _ _ _ => simp at h
          | mutLoan h _ _ _ => simp at h
          | shrLoan h _ _ _ => simp at h
          | fieldFst h _ _ _ => simp at h
          | fieldSnd h _ _ _ => simp at h
      | base hp _ => simp at hp
      | derefMutBorrow h _ _ _ => simp at h
      | deadMutBorrow h _ _ _ => simp at h
      | deadShrBorrow h _ _ _ => simp at h
      | virtualMutLoan h _ _ _ => simp at h
      | fakeMutLoan h _ _ _ => simp at h
      | bot h _ _ _ => simp at h
      | shrLoan h _ _ _ => simp at h
      | fieldFst h _ _ _ => simp at h
      | fieldSnd h _ _ _ => simp at h
  | enterMutableLoan hv hdead hP hPi hinner ih =>
      subst hv
      subst hP
      subst hPi
      rcases toBC_mutLoan_inv hto_old with
        ⟨ℓ, α₀, α, τ_f, τs, rfl, rfl, hlatest⟩ |
        ⟨α₀, α, v_inner, τ_f, τs, rfl, rfl, hlatest⟩ |
        ⟨v_inner, rfl, hto_inner⟩
      · cases hread with
        | base hPi hout => simp_all
        | derefBox hv hPi hinner => simp_all
        | derefMutBorrow hv hPi hinner => simp_all
        | shrLoan hv hPi hinner => simp_all
        | fakeMutLoan hv hPi hinner => simp_all
        | virtualBottom hv hPi hinner => simp_all
        | fieldFst hv hPi hinner => simp_all
        | fieldSnd hv hPi hinner => simp_all
      · cases hread with
        | base hPi hout => simp_all
        | derefBox hv hPi hinner => simp_all
        | derefMutBorrow hv hPi hinner => simp_all
        | shrLoan hv hPi hinner => simp_all
        | fakeMutLoan hv hPi hinner => simp_all
        | virtualBottom hv hPi hinner => simp_all
        | fieldFst hv hPi hinner => simp_all
        | fieldSnd hv hPi hinner => simp_all
      · cases hwl with
        | fakeMutLoan hvl hpL hout hwl' =>
            injection hvl with hα hv
            subst hα
            subst hv
            injection hpL with _ hPi
            subst hPi
            subst hout
            cases hwr with
            | mutLoan hvr hpR hout hwr' =>
                injection hvr with hα hτ
                subst hα
                subst hτ
                injection hpR with _ hPiR
                subst hPiR
                subst hout
                exact ToBC.fakeMutLoan rfl
                  (ih hk hto_inner
                    hread.fakeMutLoan_inv hwl' hwr') rfl
            | _ => simp_all
        | _ => simp_all
  | derefMutBorrow hv hP hPi _ _ ih =>
      subst hv
      subst hP
      subst hPi
      rcases toBC_mutBorrow_inv hto_old with
        ⟨ℓ, α₀, v_cur, rfl, hto_cur⟩ | ⟨v_inner, rfl⟩
      · cases hwl with
        | derefMutBorrow hvl hpL hout hwl' =>
            injection hvl with hℓ hα₀ hα hτ hcur
            subst hℓ
            subst hα₀
            subst hα
            subst hτ
            subst hcur
            injection hpL with _ hPi
            subst hPi
            subst hout
            cases hwr with
            | derefMutBorrow hvr hpr hout hwr' =>
                injection hvr with hαR hpR hcR
                subst hαR
                subst hpR
                subst hcR
                injection hpr with _ hPiR
                subst hPiR
                subst hout
                exact ToBC.mutBorrow rfl
                  (ih hk hto_cur
                    hread.derefMutBorrow_inv hwl' hwr') rfl
            | base hp _ => simp at hp
            | derefBox h _ _ _ => simp at h
            | derefShrBorrow h _ _ _ => simp at h
            | mutLoan h _ _ _ => simp at h
            | shrLoan h _ _ _ => simp at h
            | fieldFst h _ _ _ => simp at h
            | fieldSnd h _ _ _ => simp at h
        | base hp _ => simp at hp
        | derefBox h _ _ _ => simp at h
        | deadMutBorrow h _ _ _ => simp at h
        | deadShrBorrow h _ _ _ => simp at h
        | virtualMutLoan h _ _ _ => simp at h
        | fakeMutLoan h _ _ _ => simp at h
        | bot h _ _ _ => simp at h
        | shrLoan h _ _ _ => simp at h
        | fieldFst h _ _ _ => simp at h
        | fieldSnd h _ _ _ => simp at h
      · cases hwl with
        | base hp _ => simp at hp
        | derefBox h _ _ _ => simp at h
        | derefMutBorrow h _ _ _ => simp at h
        | deadMutBorrow _ hp _ _ => simp at hp
        | deadShrBorrow h _ _ _ => simp at h
        | virtualMutLoan h _ _ _ => simp at h
        | fakeMutLoan h _ _ _ => simp at h
        | bot h _ _ _ => simp at h
        | shrLoan h _ _ _ => simp at h
        | fieldFst h _ _ _ => simp at h
        | fieldSnd h _ _ _ => simp at h
  | derefSharedBorrow _ _ _ hallow _ _ =>
      rcases hk with hk | hk
      · subst hk
        rcases hallow with h | ⟨β, h, _⟩
        · cases h
        · cases h
      · subst hk
        rcases hallow with h | ⟨β, h, _⟩
        · cases h
        · cases h
  | enterSharedLoan hv hkne hP hPi _ ih =>
      rcases hk with hk | hk
      · exact absurd hk hkne
      · subst hv
        subst hP
        subst hPi
        obtain ⟨ℓ, v_inner, rfl, hto_inner⟩ :=
          toBC_shrLoan_inv hto_old
        cases hwl with
        | shrLoan hvl hpL hout hwl' =>
            injection hvl with hℓ hα hv
            subst hℓ
            subst hα
            subst hv
            injection hpL with _ hPi
            subst hPi
            subst hout
            cases hwr with
            | shrLoan hvr hpR hout hwr' =>
                injection hvr with hα hτ
                subst hα
                subst hτ
                injection hpR with _ hPiR
                subst hPiR
                subst hout
                exact ToBC.shrLoan rfl
                  (ih (Or.inr hk) hto_inner
                    hread.shrLoan_inv hwl' hwr') rfl
            | base hp _ => simp at hp
            | derefBox h _ _ _ => simp at h
            | derefMutBorrow h _ _ _ => simp at h
            | derefShrBorrow h _ _ _ => simp at h
            | mutLoan h _ _ _ => simp at h
            | fieldFst h _ _ _ => simp at h
            | fieldSnd h _ _ _ => simp at h
        | base hp _ => simp at hp
        | derefBox h _ _ _ => simp at h
        | derefMutBorrow h _ _ _ => simp at h
        | deadMutBorrow h _ _ _ => simp at h
        | deadShrBorrow h _ _ _ => simp at h
        | virtualMutLoan h _ _ _ => simp at h
        | fakeMutLoan h _ _ _ => simp at h
        | bot h _ _ _ => simp at h
        | fieldFst h _ _ _ => simp at h
        | fieldSnd h _ _ _ => simp at h
  | fieldFst hv hP hPi _ ih =>
      subst hv
      subst hP
      subst hPi
      obtain ⟨v₁, v₂, rfl, hto₁, hto₂⟩ := toBC_pair_inv hto_old
      cases hwl with
      | fieldFst hvl hpL hout hwl' =>
          injection hvl with hv₁ hv₂
          subst hv₁
          subst hv₂
          injection hpL with _ hPi
          subst hPi
          subst hout
          cases hwr with
          | fieldFst hvr hpr hout hwr' =>
              injection hvr with hτ₁ hτ₂
              subst hτ₁
              subst hτ₂
              injection hpr with _ hPiR
              subst hPiR
              subst hout
              exact ToBC.pair rfl rfl
                (ih hk hto₁
                  hread.fieldFst_inv hwl' hwr') hto₂
          | base hp _ => simp at hp
          | derefBox h _ _ _ => simp at h
          | derefMutBorrow h _ _ _ => simp at h
          | derefShrBorrow h _ _ _ => simp at h
          | mutLoan h _ _ _ => simp at h
          | shrLoan h _ _ _ => simp at h
          | fieldSnd _ hp _ _ => simp at hp
      | base hp _ => simp at hp
      | derefBox h _ _ _ => simp at h
      | derefMutBorrow h _ _ _ => simp at h
      | deadMutBorrow h _ _ _ => simp at h
      | deadShrBorrow h _ _ _ => simp at h
      | virtualMutLoan h _ _ _ => simp at h
      | fakeMutLoan h _ _ _ => simp at h
      | bot h _ _ _ => simp at h
      | shrLoan h _ _ _ => simp at h
      | fieldSnd _ hp _ _ => simp at hp
  | fieldSnd hv hP hPi _ ih =>
      subst hv
      subst hP
      subst hPi
      obtain ⟨v₁, v₂, rfl, hto₁, hto₂⟩ := toBC_pair_inv hto_old
      cases hwl with
      | fieldSnd hvl hpL hout hwl' =>
          injection hvl with hv₁ hv₂
          subst hv₁
          subst hv₂
          injection hpL with _ hPiL
          subst hPiL
          subst hout
          cases hwr with
          | fieldSnd hvr hpr hout hwr' =>
              injection hvr with hτ₁ hτ₂
              subst hτ₁
              subst hτ₂
              injection hpr with _ hPiR
              subst hPiR
              subst hout
              exact ToBC.pair rfl rfl hto₁
                (ih hk hto₂
                  hread.fieldSnd_inv hwl' hwr')
          | base hp _ => simp at hp
          | derefBox h _ _ _ => simp at h
          | derefMutBorrow h _ _ _ => simp at h
          | derefShrBorrow h _ _ _ => simp at h
          | mutLoan h _ _ _ => simp at h
          | shrLoan h _ _ _ => simp at h
          | fieldFst _ hp _ _ => simp at hp
      | base hp _ => simp at hp
      | derefBox h _ _ _ => simp at h
      | derefMutBorrow h _ _ _ => simp at h
      | deadMutBorrow h _ _ _ => simp at h
      | deadShrBorrow h _ _ _ => simp at h
      | virtualMutLoan h _ _ _ => simp at h
      | fakeMutLoan h _ _ _ => simp at h
      | bot h _ _ _ => simp at h
      | shrLoan h _ _ _ => simp at h
      | fieldFst _ hp _ _ => simp at hp

theorem envWrite_toBC {Ω Ω_l' : Env} {Ω_r' : BC.Env} {p : BC.Place}
    {i_l i_r : Nat} {Pi : PathElems} {v nv : Value}
    {τ nt : BC.Value}
    (hpl : Place Γ Ω p .mut v ⟨i_l, Pi⟩)
    (hacc : BC.EnvAccess Γ Ω.toBC p .mut τ ⟨i_r, Pi⟩)
    (hwl : EnvWrite Ω ⟨i_l, Pi⟩ nv Ω_l')
    (hwr : BC.EnvWrite Ω.toBC ⟨i_r, Pi⟩ nt Ω_r')
    (hto_new : ToBC nv nt) :
    Ω_l'.toBC = Ω_r' := by
  cases hacc with
  | @base i_r0 σ Pi0 hfind_r hlook_r hacc_inner hpath =>
      simp only [BC.Path.mk.injEq] at hpath
      obtain ⟨hir, hPi⟩ := hpath
      subst hir
      subst hPi
      obtain ⟨i, w, hfind, hlook, hto_eq⟩ :=
        Ω.toBC_resolve hfind_r hlook_r
      cases hpl with
      | @base i_l source hfind_l hlook_l hpe =>
          obtain ⟨Pi_l, hpath_l, hread_l⟩ :=
            placeEval_writeRead hpe (Or.inl rfl)
          simp only [BC.Path.mk.injEq, List.nil_append] at hpath_l
          obtain ⟨hil, hPi_l⟩ := hpath_l
          subst hil
          subst hPi_l
          have hi : i = i_l :=
            Option.some.inj (hfind.symm.trans hfind_l)
          subst i
          have hsource : source = w :=
            Option.some.inj (hlook_l.symm.trans hlook)
          subst source
          cases hwl with
          | @base old_l out_l hlook_wl hwrite_l hΩl =>
              have hold_l : w = old_l :=
                Option.some.inj (hlook.symm.trans hlook_wl)
              subst old_l
              cases hwr with
              | @base old_r out_r hlook_wr hwrite_r hΩr =>
                  subst hΩl
                  subst hΩr
                  have hσ :=
                    Option.some.inj (hlook_r.symm.trans hlook_wr)
                  subst old_r
                  have hto_old : ToBC w σ := by
                    have ht := ToBC.total w
                    rw [hto_eq] at ht
                    exact ht
                  have hto_out :=
                    write_toBC_along_access hacc_inner (Or.inl rfl)
                      hto_old hto_new hread_l hwrite_l hwrite_r
                  obtain ⟨b_l, hget_l, hbval⟩ :=
                    Option.map_eq_some_iff.mp hlook_wl
                  obtain ⟨b_r, hget_r, hbrval⟩ :=
                    Option.map_eq_some_iff.mp hlook_wr
                  obtain ⟨x_r, old_r⟩ := b_r
                  subst hbval
                  subst hbrval
                  have hx : x_r = p.var := by
                    rw [BC.Env.findVarPos,
                      List.findIdx?_eq_some_iff_getElem] at hfind_r
                    obtain ⟨hlt, hp, _⟩ := hfind_r
                    have hget :
                        Ω.toBC.bindings[i_r] = (x_r, old_r) :=
                      Option.some.inj
                        ((List.getElem?_eq_getElem hlt).symm.trans hget_r)
                    rw [hget] at hp
                    simpa using hp
                  subst x_r
                  have hupd := bindingsToBC_update hto_out.toBC_eq
                    hfind_l hget_l hfind_r hget_r
                  change Ω.bindings[i_l]? = some b_l at hget_l
                  have hget_r' :
                      (bindingsToBC Ω.bindings)[i_r]? =
                        some (p.var, old_r) := hget_r
                  unfold Env.toBC Env.update BC.Env.update
                  simp only [hget_l, hget_r']
                  exact congrArg BC.Env.mk hupd

end BorrowCheck.LLBCA
