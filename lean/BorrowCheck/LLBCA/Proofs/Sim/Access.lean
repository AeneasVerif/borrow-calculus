import BorrowCheck.LLBCA.Proofs.Sim.Environment
import BorrowCheck.LLBCA.Proofs.Sim.TypeInversion
import BorrowCheck.LLBCA.Proofs.Sim.Operand.Copy
import BorrowCheck.LLBCA.Proofs.Sim.Place
import BorrowCheck.LLBCA.Proofs.Sim.Rvalue.SharedPlace
import BorrowCheck.LLBCA.Proofs.Sim.Operand.Held

namespace BorrowCheck.LLBCA

open BorrowCheck.BC (LftCtx Path PathElem PathElems)

theorem _root_.BorrowCheck.BC.Access.bot_not_mem {Γ : LftCtx}
    {σ τ : BC.Value} {P : BC.Projs}
    {k : BC.Capa} {Pi : PathElems}
    (h : BC.Access Γ σ P k τ Pi) : PathElem.bot ∉ Pi := by
  induction h with
  | base hP hτ hPi => subst hP; subst hτ; subst hPi; simp
  | derefBox hv hP hPi _ ih =>
      subst hv; subst hP; subst hPi
      simpa using ih
  | @derefMutBorrow v₀ τ₀ α τ_p τ_c ps P₀ ps' Pi₀ k₀
      hv hP hPi _ _ ih =>
      subst hv; subst hP; subst hPi
      simpa using ih
  | derefSharedBorrow hv hP hPi _ _ ih =>
      subst hv; subst hP; subst hPi
      simpa using ih
  | enterSharedLoan hv hk hP hPi _ ih =>
      subst hv; subst hP; subst hPi
      simpa using ih
  | fieldFst hv hP hPi _ ih =>
      subst hv; subst hP; subst hPi
      simpa using ih
  | fieldSnd hv hP hPi _ ih =>
      subst hv; subst hP; subst hPi
      simpa using ih

theorem _root_.BorrowCheck.BC.EnvAccess.bot_not_mem {Γ : LftCtx}
    {Ω : BC.Env} {p : BC.Place} {k : BC.Capa}
    {τ : BC.Value} {π : Path}
    (h : BC.EnvAccess Γ Ω p k τ π) : PathElem.bot ∉ π.projs := by
  cases h with
  | base hfind hlook hacc hπ =>
      subst hπ
      exact hacc.bot_not_mem

theorem bcAccess_allLive {Γ : LftCtx} {σ τ : BC.Value} {P : BC.Projs}
    {k : BC.Capa} {Pi : PathElems}
    (h : BC.Access Γ σ P k τ Pi) (hal : BCValueAllLive Γ σ) :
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

theorem placeEval_toBC_mut {Γ : LftCtx} {Ω : Env} {σ : BC.Value} {P : BC.Projs}
    {k : BC.Capa} {τ : BC.Value} {Pi : PathElems}
    (hacc : BC.Access Γ σ P k τ Pi) :
    k = .mut → ∀ (v : Value) (pre : Path), ToBC v σ →
      ∃ v', PlaceEval Γ Ω pre v P .mut v' ⟨pre.pos, pre.projs ++ Pi⟩ ∧ ToBC v' τ := by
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
  | @derefMutBorrow v₀ τ₀ α τ_p τ_c ps P₀ ps' Pi₀ k₀
      hv hP hPi _ _ ih =>
      intro hk v pre hto
      subst hv; subst hP; subst hPi
      obtain ⟨ℓ, v_cur, rfl, hto_cur⟩ := toBC_mutBorrow_inv hto
      obtain ⟨v', hpe, hto'⟩ :=
        ih hk v_cur (pre ++ [PathElem.deref]) hto_cur
      have hpe' := PlaceEval.derefMutBorrow (Ω := Ω) (π := pre)
        (v := .mutBorrow ℓ α τ_p v_cur) (ℓ := ℓ) (β := α)
        (τ_p := τ_p) rfl rfl (by exact Or.inl rfl) hpe
      refine ⟨v', ?_, hto'⟩
      simpa [List.append_assoc] using hpe'
  | derefSharedBorrow _ _ _ hallow _ _ =>
      intro hk
      subst hk
      rcases hallow with h | ⟨β, h, _⟩
      · cases h
      · cases h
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

theorem access_toBC_mut {Γ : LftCtx} {Ω : Env} {p : BC.Place}
    {τ : BC.Value} {i_r : Nat} {Pi : PathElems}
    (hwf : Env.WellFormedAndLive Γ Ω)
    (hbc : BC.EnvAccess Γ Ω.toBC p .mut τ ⟨i_r, Pi⟩) :
    ∃ v i_l, Place Γ Ω p .mut v ⟨i_l, Pi⟩ ∧ ToBC v τ ∧ Value.AllLive Γ v := by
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
        placeEval_toBC_mut hacc rfl v_bind ⟨i_l, []⟩ hto
      obtain ⟨Pi', hpath, hread⟩ := placeEval_mut_read hpe rfl
      exact ⟨v, i_l, Place.base hf_l hl_l (by simpa using hpe), hto_v,
        Value.AllLive.read hal hread⟩

theorem access_toBC_allLive {Γ : LftCtx} {Ω : Env} {p : BC.Place}
    {τ : BC.Value} {i_r : Nat} {Pi : PathElems}
    (hwf : Env.WellFormedAndLive Γ Ω)
    (hbc : BC.EnvAccess Γ Ω.toBC p .immut τ ⟨i_r, Pi⟩) :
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

theorem access_toBC_noShrDeref_typed {Γ : LftCtx} {Ω : Env} {p : BC.Place}
    {τ : BC.Value} {i_r : Nat} {Pi : PathElems}
    (hwf : Env.WellFormedAndLive Γ Ω)
    (hbc : BC.EnvAccess Γ Ω.toBC p .noShrDeref τ ⟨i_r, Pi⟩) :
    ∃ v π, Place Γ Ω p .noShrDeref v π ∧ HasType Γ Ω v τ ∧
      Value.AllLive Γ v ∧
      PathElem.bot ∉ π.projs := by
  cases hbc with
  | base hfind hlook hacc hpath =>
      obtain ⟨i_l, v_bind, hf_l, hl_l, hto_eq⟩ := Ω.toBC_resolve hfind hlook
      obtain ⟨pr, hpr, hpr2⟩ := Option.map_eq_some_iff.mp hl_l
      have hal : Value.AllLive Γ v_bind :=
        hpr2 ▸ hwf.allLive pr (List.mem_of_getElem? hpr)
      have hto : ToBC v_bind _ := ToBC.total v_bind
      rw [hto_eq] at hto
      have hty : HasType Γ Ω v_bind _ :=
        .intro (.refl rfl) hto
      have hpre : PathElem.bot ∉ (⟨i_l, []⟩ : Path).projs := List.not_mem_nil
      obtain ⟨v, π, hpe, hty', hal', hnoBot⟩ :=
        placeEval_sim_shared hwf hacc (toBC_allLive hal hto) rfl
          v_bind ⟨i_l, []⟩ hpre hty hal
      exact ⟨v, π, Place.base hf_l hl_l hpe, hty', hal', hnoBot⟩

theorem placeEval_toBC_noShrDeref {Γ : LftCtx} {Ω : Env}
    {σ : BC.Value} {P : BC.Projs}
    {k : BC.Capa} {τ : BC.Value} {Pi : PathElems}
    (hacc : BC.Access Γ σ P k τ Pi) :
    k = .noShrDeref → ∀ (v : Value) (pre : Path), ToBC v σ →
      ∃ v', PlaceEval Γ Ω pre v P .noShrDeref v'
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
  | @derefMutBorrow v₀ τ₀ α τ_p τ_c ps P₀ ps' Pi₀ k₀
      hv hP hPi _ _ ih =>
      intro hk v pre hto
      subst hv; subst hP; subst hPi
      obtain ⟨ℓ, v_cur, rfl, hto_cur⟩ := toBC_mutBorrow_inv hto
      obtain ⟨v', hpe, hto'⟩ :=
        ih hk v_cur (pre ++ [PathElem.deref]) hto_cur
      have hpe' := PlaceEval.derefMutBorrow (Ω := Ω) (π := pre)
        (v := .mutBorrow ℓ α τ_p v_cur) (ℓ := ℓ) (β := α)
        (τ_p := τ_p) rfl rfl
        (by exact Or.inr (Or.inr rfl)) hpe
      refine ⟨v', ?_, hto'⟩
      simpa [List.append_assoc] using hpe'
  | derefSharedBorrow _ _ _ hallow _ _ =>
      intro hk
      subst hk
      rcases hallow with h | ⟨β, h, _⟩
      · cases h
      · cases h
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

theorem access_toBC_noShrDeref {Γ : LftCtx} {Ω : Env} {p : BC.Place}
    {τ : BC.Value} {i_r : Nat} {Pi : PathElems}
    (hwf : Env.WellFormedAndLive Γ Ω)
    (hbc : BC.EnvAccess Γ Ω.toBC p .noShrDeref τ ⟨i_r, Pi⟩) :
    ∃ v i_l, Place Γ Ω p .noShrDeref v ⟨i_l, Pi⟩ ∧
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
        placeEval_toBC_noShrDeref hacc rfl v_bind ⟨i_l, []⟩ hto
      obtain ⟨Pi', hpath, hread⟩ := placeEval_shared_read hpe rfl
      exact ⟨v, i_l, Place.base hf_l hl_l (by simpa using hpe), hto_v,
        Value.AllLive.read hal hread⟩

theorem access_toBC_mut_held {Γ : LftCtx} {Ω : Env} {held : List Value}
    {p : BC.Place} {τ : BC.Value} {i_r : Nat} {Pi : PathElems}
    (hwf : Env.WellFormedAndLive Γ (Env.consAnonList held Ω))
    (hbc : BC.EnvAccess Γ Ω.toBC p .mut τ ⟨i_r, Pi⟩) :
    ∃ v i_l, Place Γ Ω p .mut v ⟨i_l, Pi⟩ ∧ ToBC v τ ∧ Value.AllLive Γ v := by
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
        placeEval_toBC_mut hacc rfl v_bind ⟨i_l, []⟩ hto
      obtain ⟨Pi', hpath, hread⟩ := placeEval_mut_read hpe rfl
      exact ⟨v, i_l, Place.base hf_l hl_l (by simpa using hpe), hto_v,
        Value.AllLive.read hal hread⟩

end BorrowCheck.LLBCA
