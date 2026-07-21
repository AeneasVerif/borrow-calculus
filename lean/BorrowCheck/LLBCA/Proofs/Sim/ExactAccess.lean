import BorrowCheck.LLBCA.Proofs.Sim.ExactEnv
import BorrowCheck.LLBCA.Proofs.Sim.AccessSim
import BorrowCheck.LLBCA.Proofs.Sim.Operand.OpCopy
import BorrowCheck.LLBCA.Proofs.Sim.MoveInfra
import BorrowCheck.LLBCA.Proofs.Sim.Rvalue.SharedAccess
import BorrowCheck.LLBCA.Proofs.Sim.Operand.HeldValues

namespace BorrowCheck.LLBCA

open BorrowCheck.BC (LftCtx Path PathElem PathElems)

theorem bcAccess_allLive {Γ : LftCtx} {σ τ : BC.Value} {P : BC.Projs}
    {k : BC.Capa} {Pi : PathElems}
    (h : BC.Access σ P k τ Pi) (hal : BCValueAllLive Γ σ) :
    BCValueAllLive Γ τ := by
  induction h with
  | base hP hτ hPi =>
      subst hP; subst hτ; subst hPi
      exact hal
  | derefBox hv hP hPi _ ih =>
      subst hv; subst hP; subst hPi
      exact ih hal
  | derefMutBorrow hv hP hPi _ ih =>
      subst hv; subst hP; subst hPi
      exact ih hal.2.2
  | derefSharedBorrow hv hP hPi _ ih =>
      subst hv; subst hP; subst hPi
      exact ih hal.2
  | enterSharedLoan hv hk hP hPi _ ih =>
      subst hv; subst hP; subst hPi
      exact ih hal.2
  | fieldFst hv hP hPi _ ih =>
      subst hv; subst hP; subst hPi
      exact ih hal.1
  | fieldSnd hv hP hPi _ ih =>
      subst hv; subst hP; subst hPi
      exact ih hal.2

theorem bcCopy_allLive {Γ : LftCtx} {σ τ : BC.Value}
    (h : BC.Copy σ τ) (hal : BCValueAllLive Γ σ) :
    BCValueAllLive Γ τ := by
  induction h with
  | lit hv hτ =>
      subst hv; subst hτ
      trivial
  | shrBorrow hv hτ =>
      subst hv; subst hτ
      exact hal
  | pair hv hτ _ _ ih₁ ih₂ =>
      subst hv; subst hτ
      exact ⟨ih₁ hal.1, ih₂ hal.2⟩
  | shrLoan hv _ ih =>
      subst hv
      exact ih hal.2

theorem placeEval_sim_mut_exact {Ω : Env} {σ : BC.Value} {P : BC.Projs}
    {k : BC.Capa} {τ : BC.Value} {Pi : PathElems}
    (hacc : BC.Access σ P k τ Pi) :
    k = .mut → ∀ (v : Value) (pre : Path), ToBC v σ →
      ∃ v', PlaceEval Ω pre v P .mut v' ⟨pre.pos, pre.projs ++ Pi⟩ ∧ ToBC v' τ := by
  induction hacc with
  | base hP hτ hPi =>
      intro _ v pre hto
      subst hP; subst hτ; subst hPi
      exact ⟨v, by simpa using PlaceEval.base (Ω := Ω) (π := pre) rfl rfl, hto⟩
  | derefBox hv hP hPi _ ih =>
      intro hk v pre hto
      subst hv; subst hP; subst hPi
      obtain ⟨v_inner, rfl, hto_inner⟩ := toBC_box_inv hto
      obtain ⟨v', hpe, hto'⟩ :=
        ih hk v_inner (pre ++ [PathElem.deref]) hto_inner
      exact ⟨v', by simpa [List.append_assoc] using
        PlaceEval.derefBox (Ω := Ω) (π := pre) rfl rfl hpe, hto'⟩
  | derefMutBorrow hv hP hPi _ ih =>
      intro hk v pre hto
      subst hv; subst hP; subst hPi
      obtain ⟨ℓ, v_cur, rfl, hto_cur⟩ := toBC_mutBorrow_inv hto
      obtain ⟨v', hpe, hto'⟩ :=
        ih hk v_cur (pre ++ [PathElem.deref]) hto_cur
      exact ⟨v', by simpa [List.append_assoc] using
        PlaceEval.derefMutBorrow (Ω := Ω) (π := pre) rfl rfl hpe, hto'⟩
  | derefSharedBorrow _ _ _ _ _ =>
      intro hk
      simp at hk
  | enterSharedLoan _ hkne _ _ _ _ =>
      intro hk
      exact absurd hk hkne
  | fieldFst hv hP hPi _ ih =>
      intro hk v pre hto
      subst hv; subst hP; subst hPi
      obtain ⟨v₁, v₂, rfl, hto₁, hto₂⟩ := toBC_pair_inv hto
      obtain ⟨v', hpe, hto'⟩ :=
        ih hk v₁ (pre ++ [PathElem.fst]) hto₁
      exact ⟨v', by simpa [List.append_assoc] using
        PlaceEval.fieldFst (Ω := Ω) (π := pre) rfl rfl hpe, hto'⟩
  | fieldSnd hv hP hPi _ ih =>
      intro hk v pre hto
      subst hv; subst hP; subst hPi
      obtain ⟨v₁, v₂, rfl, hto₁, hto₂⟩ := toBC_pair_inv hto
      obtain ⟨v', hpe, hto'⟩ :=
        ih hk v₂ (pre ++ [PathElem.snd]) hto₂
      exact ⟨v', by simpa [List.append_assoc] using
        PlaceEval.fieldSnd (Ω := Ω) (π := pre) rfl rfl hpe, hto'⟩

theorem access_sim_mut_exact {Γ : LftCtx} {Ω : Env} {p : BC.Place}
    {τ : BC.Value} {i_r : Nat} {Pi : PathElems}
    (hwf : Env.WellFormed Γ Ω)
    (hbc : BC.EnvAccess Ω.toBC p .mut τ ⟨i_r, Pi⟩) :
    ∃ v i_l, Place Ω p .mut v ⟨i_l, Pi⟩ ∧ ToBC v τ ∧ Value.AllLive Γ v := by
  cases hbc with
  | base hfind hlook hacc hpath =>
      simp only [Path.mk.injEq] at hpath
      obtain ⟨_, hPi⟩ := hpath
      subst hPi
      obtain ⟨i_l, v_bind, hf_l, hl_l, hto_eq⟩ := Ω.toBC_resolve hfind hlook
      obtain ⟨pr, hpr, hpr2⟩ := Option.map_eq_some_iff.mp hl_l
      have hal : Value.AllLive Γ v_bind :=
        hpr2 ▸ hwf.allLive pr (List.mem_of_getElem? hpr)
      have hto : ToBC v_bind _ := ToBC.total v_bind
      rw [hto_eq] at hto
      obtain ⟨v, hpe, hto_v⟩ :=
        placeEval_sim_mut_exact hacc rfl v_bind ⟨i_l, []⟩ hto
      obtain ⟨Pi', hpath, hread⟩ := placeEval_mut_read hpe rfl
      exact ⟨v, i_l, Place.base hf_l hl_l (by simpa using hpe), hto_v,
        Value.AllLive.read hal hread⟩

/-- Immutable exact-environment access still returns a typed value: shared-borrow dereference
    follows the matching loan, whose value is related to (not definitionally equal to) the stored
    borrow type. -/
theorem access_sim_immut_exactEnv {Γ : LftCtx} {Ω : Env} {p : BC.Place}
    {τ : BC.Value} {i_r : Nat} {Pi : PathElems}
    (hwf : Env.WellFormed Γ Ω)
    (hbc : BC.EnvAccess Ω.toBC p .immut τ ⟨i_r, Pi⟩) :
    ∃ v π, Place Ω p .immut v π ∧ HasType Γ v τ ∧ Value.AllLive Γ v := by
  cases hbc with
  | base hfind hlook hacc hpath =>
      obtain ⟨i_l, v_bind, hf_l, hl_l, hto_eq⟩ := Ω.toBC_resolve hfind hlook
      obtain ⟨pr, hpr, hpr2⟩ := Option.map_eq_some_iff.mp hl_l
      have hal : Value.AllLive Γ v_bind :=
        hpr2 ▸ hwf.allLive pr (List.mem_of_getElem? hpr)
      have hto : ToBC v_bind _ := ToBC.total v_bind
      rw [hto_eq] at hto
      have hty : HasType Γ v_bind _ := ⟨_, hto, BC.Subtype.refl rfl⟩
      obtain ⟨v, π, hpe, hty', hal'⟩ :=
        placeEval_sim_read hwf hacc rfl v_bind ⟨i_l, []⟩ hty hal
      exact ⟨v, π, Place.base hf_l hl_l hpe, hty', hal'⟩

theorem exactAccess_allLive {Γ : LftCtx} {Ω : Env} {p : BC.Place}
    {τ : BC.Value} {i_r : Nat} {Pi : PathElems}
    (hwf : Env.WellFormed Γ Ω)
    (hbc : BC.EnvAccess Ω.toBC p .immut τ ⟨i_r, Pi⟩) :
    BCValueAllLive Γ τ := by
  cases hbc with
  | base hfind hlook hacc hpath =>
      obtain ⟨i_l, v_bind, hf_l, hl_l, hto_eq⟩ := Ω.toBC_resolve hfind hlook
      obtain ⟨pr, hpr, hpr2⟩ := Option.map_eq_some_iff.mp hl_l
      have hal : Value.AllLive Γ v_bind :=
        hpr2 ▸ hwf.allLive pr (List.mem_of_getElem? hpr)
      have hto : ToBC v_bind _ := ToBC.total v_bind
      rw [hto_eq] at hto
      exact bcAccess_allLive hacc (toBC_allLive hal hto)

theorem access_sim_noShrDeref_exactEnv {Γ : LftCtx} {Ω : Env} {p : BC.Place}
    {τ : BC.Value} {i_r : Nat} {Pi : PathElems}
    (hwf : Env.WellFormed Γ Ω)
    (hbc : BC.EnvAccess Ω.toBC p .noShrDeref τ ⟨i_r, Pi⟩) :
    ∃ v π, Place Ω p .noShrDeref v π ∧ HasType Γ v τ ∧ Value.AllLive Γ v := by
  cases hbc with
  | base hfind hlook hacc hpath =>
      obtain ⟨i_l, v_bind, hf_l, hl_l, hto_eq⟩ := Ω.toBC_resolve hfind hlook
      obtain ⟨pr, hpr, hpr2⟩ := Option.map_eq_some_iff.mp hl_l
      have hal : Value.AllLive Γ v_bind :=
        hpr2 ▸ hwf.allLive pr (List.mem_of_getElem? hpr)
      have hto : ToBC v_bind _ := ToBC.total v_bind
      rw [hto_eq] at hto
      have hty : HasType Γ v_bind _ := ⟨_, hto, BC.Subtype.refl rfl⟩
      obtain ⟨v, π, hpe, hty', hal'⟩ :=
        placeEval_sim_shared hwf hacc rfl v_bind ⟨i_l, []⟩ hty hal
      exact ⟨v, π, Place.base hf_l hl_l hpe, hty', hal'⟩

theorem placeEval_sim_noShrDeref_exact {Ω : Env} {σ : BC.Value} {P : BC.Projs}
    {k : BC.Capa} {τ : BC.Value} {Pi : PathElems}
    (hacc : BC.Access σ P k τ Pi) :
    k = .noShrDeref → ∀ (v : Value) (pre : Path), ToBC v σ →
      ∃ v', PlaceEval Ω pre v P .noShrDeref v'
        ⟨pre.pos, pre.projs ++ Pi⟩ ∧ ToBC v' τ := by
  induction hacc with
  | base hP hτ hPi =>
      intro hk v pre hto
      subst hP; subst hτ; subst hPi
      exact ⟨v, by simpa using PlaceEval.base (Ω := Ω) (π := pre) rfl rfl, hto⟩
  | derefBox hv hP hPi _ ih =>
      intro hk v pre hto
      subst hv; subst hP; subst hPi
      obtain ⟨v_inner, rfl, hto_inner⟩ := toBC_box_inv hto
      obtain ⟨v', hpe, hto'⟩ :=
        ih hk v_inner (pre ++ [PathElem.deref]) hto_inner
      exact ⟨v', by simpa [List.append_assoc] using
        PlaceEval.derefBox (Ω := Ω) (π := pre) rfl rfl hpe, hto'⟩
  | derefMutBorrow hv hP hPi _ ih =>
      intro hk v pre hto
      subst hv; subst hP; subst hPi
      obtain ⟨ℓ, v_cur, rfl, hto_cur⟩ := toBC_mutBorrow_inv hto
      obtain ⟨v', hpe, hto'⟩ :=
        ih hk v_cur (pre ++ [PathElem.deref]) hto_cur
      exact ⟨v', by simpa [List.append_assoc] using
        PlaceEval.derefMutBorrow (Ω := Ω) (π := pre) rfl rfl hpe, hto'⟩
  | derefSharedBorrow _ _ _ _ _ =>
      intro hk
      simp at hk
  | enterSharedLoan hv hk hP hPi _ ih =>
      intro hk' v pre hto
      subst hv; subst hP; subst hPi
      obtain ⟨ℓ, v_inner, rfl, hto_inner⟩ := toBC_shrLoan_inv hto
      obtain ⟨v', hpe, hto'⟩ :=
        ih hk' v_inner (pre ++ [PathElem.loan]) hto_inner
      exact ⟨v', by simpa [List.append_assoc] using
        PlaceEval.enterSharedLoan (Ω := Ω) (π := pre) rfl (by decide) hpe, hto'⟩
  | fieldFst hv hP hPi _ ih =>
      intro hk v pre hto
      subst hv; subst hP; subst hPi
      obtain ⟨v₁, v₂, rfl, hto₁, hto₂⟩ := toBC_pair_inv hto
      obtain ⟨v', hpe, hto'⟩ :=
        ih hk v₁ (pre ++ [PathElem.fst]) hto₁
      exact ⟨v', by simpa [List.append_assoc] using
        PlaceEval.fieldFst (Ω := Ω) (π := pre) rfl rfl hpe, hto'⟩
  | fieldSnd hv hP hPi _ ih =>
      intro hk v pre hto
      subst hv; subst hP; subst hPi
      obtain ⟨v₁, v₂, rfl, hto₁, hto₂⟩ := toBC_pair_inv hto
      obtain ⟨v', hpe, hto'⟩ :=
        ih hk v₂ (pre ++ [PathElem.snd]) hto₂
      exact ⟨v', by simpa [List.append_assoc] using
        PlaceEval.fieldSnd (Ω := Ω) (π := pre) rfl rfl hpe, hto'⟩

theorem access_sim_noShrDeref_exact {Γ : LftCtx} {Ω : Env} {p : BC.Place}
    {τ : BC.Value} {i_r : Nat} {Pi : PathElems}
    (hwf : Env.WellFormed Γ Ω)
    (hbc : BC.EnvAccess Ω.toBC p .noShrDeref τ ⟨i_r, Pi⟩) :
    ∃ v i_l, Place Ω p .noShrDeref v ⟨i_l, Pi⟩ ∧
      ToBC v τ ∧ Value.AllLive Γ v := by
  cases hbc with
  | base hfind hlook hacc hpath =>
      simp only [Path.mk.injEq] at hpath
      obtain ⟨_, hPi⟩ := hpath
      subst hPi
      obtain ⟨i_l, v_bind, hf_l, hl_l, hto_eq⟩ := Ω.toBC_resolve hfind hlook
      obtain ⟨pr, hpr, hpr2⟩ := Option.map_eq_some_iff.mp hl_l
      have hal : Value.AllLive Γ v_bind :=
        hpr2 ▸ hwf.allLive pr (List.mem_of_getElem? hpr)
      have hto : ToBC v_bind _ := ToBC.total v_bind
      rw [hto_eq] at hto
      obtain ⟨v, hpe, hto_v⟩ :=
        placeEval_sim_noShrDeref_exact hacc rfl v_bind ⟨i_l, []⟩ hto
      obtain ⟨Pi', hpath, hread⟩ := placeEval_shared_read hpe rfl
      exact ⟨v, i_l, Place.base hf_l hl_l (by simpa using hpe), hto_v,
        Value.AllLive.read hal hread⟩

theorem access_sim_mut_exact_held {Γ : LftCtx} {Ω : Env} {held : List Value}
    {p : BC.Place} {τ : BC.Value} {i_r : Nat} {Pi : PathElems}
    (hwf : Env.WellFormed Γ (Env.consAnonList held Ω))
    (hbc : BC.EnvAccess Ω.toBC p .mut τ ⟨i_r, Pi⟩) :
    ∃ v i_l, Place Ω p .mut v ⟨i_l, Pi⟩ ∧ ToBC v τ ∧ Value.AllLive Γ v := by
  cases hbc with
  | base hfind hlook hacc hpath =>
      simp only [Path.mk.injEq] at hpath
      obtain ⟨_, hPi⟩ := hpath
      subst hPi
      obtain ⟨i_l, v_bind, hf_l, hl_l, hto_eq⟩ := Ω.toBC_resolve hfind hlook
      obtain ⟨pr, hpr, hpr2⟩ := Option.map_eq_some_iff.mp hl_l
      have hal : Value.AllLive Γ v_bind :=
        hpr2 ▸ hwf.allLive pr (mem_consAnonList_of_mem (List.mem_of_getElem? hpr))
      have hto : ToBC v_bind _ := ToBC.total v_bind
      rw [hto_eq] at hto
      obtain ⟨v, hpe, hto_v⟩ :=
        placeEval_sim_mut_exact hacc rfl v_bind ⟨i_l, []⟩ hto
      obtain ⟨Pi', hpath, hread⟩ := placeEval_mut_read hpe rfl
      exact ⟨v, i_l, Place.base hf_l hl_l (by simpa using hpe), hto_v,
        Value.AllLive.read hal hread⟩

end BorrowCheck.LLBCA
