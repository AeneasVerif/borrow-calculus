import BorrowCheck.LLBCA.Proofs.Sim.Environment
import BorrowCheck.LLBCA.Proofs.Sim.TypeInversion
import BorrowCheck.LLBCA.Proofs.Sim.Place
import BorrowCheck.LLBCA.Proofs.Sim.Operand.Held

namespace BorrowCheck.LLBCA

open BorrowCheck.BC (LftCtx Path PathElem PathElems)

theorem _root_.BorrowCheck.BC.Access.bot_not_mem {Γ : LftCtx}
    {σ τ : BC.Value} {P : BC.Projs}
    {k : BC.Capa} {Pi : PathElems}
    (h : BC.Access Γ σ P k τ Pi) : PathElem.bot ∉ Pi := by
  induction h with
  | base hP hτ hPi =>
      subst hP
      subst hτ
      subst hPi
      simp
  | derefBox hv hP hPi _ ih =>
      subst hv
      subst hP
      subst hPi
      simpa using ih
  | derefMutBorrow hv hP hPi _ _ ih =>
      subst hv
      subst hP
      subst hPi
      simpa using ih
  | derefSharedBorrow hv hP hPi _ _ ih =>
      subst hv
      subst hP
      subst hPi
      simpa using ih
  | enterMutableLoan hv hdead hP hPi _ ih =>
      subst hv
      subst hP
      subst hPi
      simpa using ih
  | enterSharedLoan hv hk hP hPi _ ih =>
      subst hv
      subst hP
      subst hPi
      simpa using ih
  | fieldFst hv hP hPi _ ih =>
      subst hv
      subst hP
      subst hPi
      simpa using ih
  | fieldSnd hv hP hPi _ ih =>
      subst hv
      subst hP
      subst hPi
      simpa using ih

theorem _root_.BorrowCheck.BC.EnvAccess.bot_not_mem {Γ : LftCtx}
    {Ω : BC.Env} {p : BC.Place} {k : BC.Capa}
    {τ : BC.Value} {π : Path}
    (h : BC.EnvAccess Γ Ω p k τ π) : PathElem.bot ∉ π.projs := by
  cases h with
  | base hfind hlook hacc hπ =>
      subst hπ
      exact hacc.bot_not_mem

theorem placeEval_toBC_mut {Γ : LftCtx} {Ω : Env}
    {σ : BC.Value} {P : BC.Projs} {k : BC.Capa}
    {τ : BC.Value} {Pi : PathElems}
    (hΓ : LftCtxWellFormed Γ)
    (hacc : BC.Access Γ σ P k τ Pi) :
    k = .mut → ∀ (v : Value) (pre : Path),
      v.WellFormed Γ → Value.AllValidLifetimes Γ v → ToBC v σ →
      ∃ v', PlaceEval Γ Ω pre v P .mut v'
        ⟨pre.pos, pre.projs ++ Pi⟩ ∧ ToBC v' τ := by
  induction hacc with
  | base hP hτ hPi =>
      intro _ v pre _ _ hto
      subst hP
      subst hτ
      subst hPi
      exact ⟨v, by simpa using
        PlaceEval.base (Ω := Ω) (π := pre) rfl rfl, hto⟩
  | derefBox hv hP hPi _ ih =>
      intro hk v pre hwf hal hto
      subst hv
      subst hP
      subst hPi
      obtain ⟨v_inner, rfl, hto_inner⟩ := toBC_box_inv hto
      obtain ⟨v', hpe, hto'⟩ :=
        ih hk v_inner (pre ++ [PathElem.deref]) hwf hal hto_inner
      exact ⟨v', by simpa [List.append_assoc] using
        PlaceEval.derefBox (Ω := Ω) (π := pre) rfl rfl hpe, hto'⟩
  | derefMutBorrow hv hP hPi _ _ ih =>
      intro hk v pre hwf hal hto
      subst hv
      subst hP
      subst hPi
      rcases toBC_mutBorrow_inv hto with
        ⟨ℓ, α₀, v_cur, rfl, hto_cur⟩ | ⟨v_inner, rfl⟩
      · obtain ⟨v', hpe, hto'⟩ :=
          ih hk v_cur (pre ++ [PathElem.deref])
            hwf.2.2 hal.2.2.2 hto_cur
        refine ⟨v', ?_, hto'⟩
        simpa [List.append_assoc] using
          PlaceEval.derefMutBorrow (Ω := Ω) (π := pre)
            (v := .mutBorrow ℓ α₀ _ _ v_cur)
            rfl rfl (Or.inl rfl) hpe
      · cases v_inner with
        | none =>
            exact (hΓ.not_live_of_dead hwf.2 hal.1).elim
        | some v_inner =>
            exact (hΓ.not_live_of_dead hwf.2.1 hal.1).elim
  | derefSharedBorrow _ _ _ hallow _ _ =>
      intro hk
      subst hk
      rcases hallow with h | ⟨β, h, _⟩
      · cases h
      · cases h
  | enterMutableLoan hv hdead hP hPi _ ih =>
      intro hk v pre hwf hal hto
      subst hv
      subst hP
      subst hPi
      rcases toBC_mutLoan_inv hto with
        ⟨ℓ, α₀, α, τ_f, τs, rfl, rfl, hlatest⟩ |
        ⟨α₀, α, v_inner, τ_f, τs, rfl, rfl, hlatest⟩ |
        ⟨v_inner, rfl, hto_inner⟩
      · exact (hΓ.not_live_of_dead hdead hal.2.1).elim
      · exact (hΓ.not_live_of_dead hdead hal.2.1).elim
      · obtain ⟨v', hpe, hto'⟩ :=
          ih hk v_inner (pre ++ [PathElem.loan])
            hwf hal.2 hto_inner
        exact ⟨v', by simpa [List.append_assoc] using
          PlaceEval.enterFakeMutLoan (Ω := Ω) (π := pre) rfl hpe,
          hto'⟩
  | enterSharedLoan _ hkne _ _ _ _ =>
      intro hk
      exact absurd hk hkne
  | fieldFst hv hP hPi _ ih =>
      intro hk v pre hwf hal hto
      subst hv
      subst hP
      subst hPi
      obtain ⟨v₁, v₂, rfl, hto₁, hto₂⟩ := toBC_pair_inv hto
      obtain ⟨v', hpe, hto'⟩ :=
        ih hk v₁ (pre ++ [PathElem.fst]) hwf.1 hal.1 hto₁
      exact ⟨v', by simpa [List.append_assoc] using
        PlaceEval.fieldFst (Ω := Ω) (π := pre) rfl rfl hpe, hto'⟩
  | fieldSnd hv hP hPi _ ih =>
      intro hk v pre hwf hal hto
      subst hv
      subst hP
      subst hPi
      obtain ⟨v₁, v₂, rfl, hto₁, hto₂⟩ := toBC_pair_inv hto
      obtain ⟨v', hpe, hto'⟩ :=
        ih hk v₂ (pre ++ [PathElem.snd]) hwf.2 hal.2 hto₂
      exact ⟨v', by simpa [List.append_assoc] using
        PlaceEval.fieldSnd (Ω := Ω) (π := pre) rfl rfl hpe, hto'⟩

theorem access_toBC_mut {Γ : LftCtx} {Ω : Env} {p : BC.Place}
    {τ : BC.Value} {i_r : Nat} {Pi : PathElems}
    (hwf : Env.WellFormedAndLive Γ Ω)
    (hbc : BC.EnvAccess Γ Ω.toBC p .mut τ ⟨i_r, Pi⟩) :
    ∃ v i_l, Place Γ Ω p .mut v ⟨i_l, Pi⟩ ∧
      ToBC v τ ∧ Value.AllLive Γ v := by
  cases hbc with
  | base hfind hlook hacc hpath =>
      simp only [Path.mk.injEq] at hpath
      obtain ⟨_, hPi⟩ := hpath
      subst hPi
      obtain ⟨i_l, v_bind, hf_l, hl_l, hto_eq⟩ :=
        Ω.toBC_resolve hfind hlook
      obtain ⟨pr, hpr, hpr2⟩ := Option.map_eq_some_iff.mp hl_l
      have hal : Value.AllLive Γ v_bind :=
        hpr2 ▸ hwf.allLive pr (List.mem_of_getElem? hpr)
      have hwell : v_bind.WellFormed Γ :=
        hpr2 ▸ hwf.bindingsWf pr (List.mem_of_getElem? hpr)
      have hto : ToBC v_bind _ := ToBC.total v_bind
      rw [hto_eq] at hto
      obtain ⟨v, hpe, hto_v⟩ :=
        placeEval_toBC_mut hwf.lftWf hacc rfl v_bind
          ⟨i_l, []⟩ hwell hal hto
      obtain ⟨Pi', hpath, hread⟩ := placeEval_mut_read hpe rfl
      exact ⟨v, i_l, .base hf_l hl_l (by simpa using hpe),
        hto_v, Value.AllLive.read hal hread⟩

theorem access_toBC_mut_held {Γ : LftCtx} {Ω : Env}
    {held : List Value} {p : BC.Place} {τ : BC.Value}
    {i_r : Nat} {Pi : PathElems}
    (hwf : Env.WellFormedAndLive Γ (Env.consAnonList held Ω))
    (hbc : BC.EnvAccess Γ Ω.toBC p .mut τ ⟨i_r, Pi⟩) :
    ∃ v i_l, Place Γ Ω p .mut v ⟨i_l, Pi⟩ ∧
      ToBC v τ ∧ Value.AllLive Γ v := by
  cases hbc with
  | base hfind hlook hacc hpath =>
      simp only [Path.mk.injEq] at hpath
      obtain ⟨_, hPi⟩ := hpath
      subst hPi
      obtain ⟨i_l, v_bind, hf_l, hl_l, hto_eq⟩ :=
        Ω.toBC_resolve hfind hlook
      obtain ⟨pr, hpr, hpr2⟩ := Option.map_eq_some_iff.mp hl_l
      have hal : Value.AllLive Γ v_bind :=
        hpr2 ▸ hwf.allLive pr
          (mem_consAnonList_of_mem (List.mem_of_getElem? hpr))
      have hwell : v_bind.WellFormed Γ :=
        hpr2 ▸ hwf.bindingsWf pr
          (mem_consAnonList_of_mem (List.mem_of_getElem? hpr))
      have hto : ToBC v_bind _ := ToBC.total v_bind
      rw [hto_eq] at hto
      obtain ⟨v, hpe, hto_v⟩ :=
        placeEval_toBC_mut hwf.lftWf hacc rfl v_bind
          ⟨i_l, []⟩ hwell hal hto
      obtain ⟨Pi', hpath, hread⟩ := placeEval_mut_read hpe rfl
      exact ⟨v, i_l, .base hf_l hl_l (by simpa using hpe),
        hto_v, Value.AllLive.read hal hread⟩

theorem bcAccess_allLive {Γ : LftCtx} {σ τ : BC.Value}
    {P : BC.Projs} {k : BC.Capa} {Pi : PathElems}
    (h : BC.Access Γ σ P k τ Pi)
    (hal : BCValueAllLive Γ σ) :
    BCValueAllLive Γ τ := by
  induction h with
  | base hP hτ hPi =>
      subst hP; subst hτ; subst hPi
      exact hal
  | derefBox hv hP hPi _ ih =>
      subst hv; subst hP; subst hPi
      exact ih hal
  | derefMutBorrow hv hP hPi _ _ ih =>
      subst hv; subst hP; subst hPi
      exact ih hal.2.2
  | derefSharedBorrow hv hP hPi _ _ ih =>
      subst hv; subst hP; subst hPi
      exact ih hal.2
  | enterMutableLoan hv hdead hP hPi _ ih =>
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

theorem access_toBC_allLive {Γ : LftCtx} {Ω : Env} {p : BC.Place}
    {τ : BC.Value} {i_r : Nat} {Pi : PathElems}
    (hwf : Env.WellFormedAndLive Γ Ω)
    (hbc : BC.EnvAccess Γ Ω.toBC p .immut τ ⟨i_r, Pi⟩) :
    BCValueAllLive Γ τ := by
  cases hbc with
  | base hfind hlook hacc hpath =>
      obtain ⟨i_l, v_bind, hf_l, hl_l, hto_eq⟩ :=
        Ω.toBC_resolve hfind hlook
      obtain ⟨pr, hpr, hpr2⟩ :=
        Option.map_eq_some_iff.mp hl_l
      have hal : Value.AllLive Γ v_bind :=
        hpr2 ▸ hwf.allLive pr (List.mem_of_getElem? hpr)
      have hto : ToBC v_bind _ := ToBC.total v_bind
      rw [hto_eq] at hto
      exact bcAccess_allLive hacc (toBC_allLive hal hto)

end BorrowCheck.LLBCA
