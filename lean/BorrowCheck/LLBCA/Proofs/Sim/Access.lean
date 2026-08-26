import BorrowCheck.LLBCA.Proofs.Sim.Environment
import BorrowCheck.LLBCA.Proofs.Sim.TypeInversion
import BorrowCheck.LLBCA.Proofs.Sim.Place
import BorrowCheck.LLBCA.Proofs.Sim.Operand.Held
import BorrowCheck.LLBCA.Proofs.Typing.LatestFuture

namespace BorrowCheck.LLBCA

open BorrowCheck.BC (LftCtx Path PathElem PathElems)

private theorem BC.Values.AllLive.of_getElem?
    {Γ : LftCtx} {τs : List BC.Value} {i : Nat} {τ : BC.Value}
    (hal : BC.Values.AllLive Γ τs)
    (hget : τs[i]? = some τ) :
    τ.AllLive Γ := by
  induction τs generalizing i with
  | nil => simp at hget
  | cons head tail ih =>
      cases i with
      | zero =>
          simp only [List.getElem?_cons_zero,
            Option.some.injEq] at hget
          subst head
          exact hal.1
      | succ i =>
          simp only [List.getElem?_cons_succ] at hget
          exact ih hal.2 hget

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
  | fieldTuple hv hlookup hP hPi _ ih =>
      subst hv
      subst hP
      subst hPi
      simpa using ih

  | fieldCons hv hlookup hP hPi _ ih =>
      subst hv
      subst hP
      subst hPi
      simpa using ih

theorem _root_.BorrowCheck.BC.Access.var_not_mem {Γ : LftCtx}
    {σ τ : BC.Value} {P : BC.Projs}
    {k : BC.Capa} {Pi : PathElems}
    (h : BC.Access Γ σ P k τ Pi) : PathElem.var ∉ Pi := by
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
  | fieldTuple hv hlookup hP hPi _ ih =>
      subst hv
      subst hP
      subst hPi
      simpa using ih

  | fieldCons hv hlookup hP hPi _ ih =>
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

theorem _root_.BorrowCheck.BC.EnvAccess.var_not_mem {Γ : LftCtx}
    {Ω : BC.Env} {p : BC.Place} {k : BC.Capa}
    {τ : BC.Value} {π : Path}
    (h : BC.EnvAccess Γ Ω p k τ π) :
    PathElem.var ∉ π.projs := by
  cases h with
  | base hfind hlook hacc hπ =>
      subst hπ
      exact hacc.var_not_mem

theorem placeEval_toBC_mut {Δ : TyVarCtx} {Γ : LftCtx} {Ω : Env}
    {σ : BC.Value} {P : BC.Projs} {k : BC.Capa}
    {τ : BC.Value} {Pi : PathElems}
    (hΓ : LftCtxWellFormed Γ)
    (hacc : BC.Access Γ σ P k τ Pi) :
    k = .mut → ∀ (v : Value) (pre : Path),
      v.WellFormed D Δ Γ → Value.AllValidLifetimes Γ v → ToBC v σ →
      ∃ v', PlaceEval Γ Ω pre v P .mut v'
        ⟨pre.pos, pre.projs ++ Pi⟩ ∧ ToBC v' τ ∧
        v.UnfoldedPath Pi := by
  induction hacc with
  | base hP hτ hPi =>
      intro _ v pre _ _ hto
      subst hP
      subst hτ
      subst hPi
      exact ⟨v, by simpa using
        PlaceEval.base (Ω := Ω) (π := pre) rfl rfl, hto, .nil rfl⟩
  | derefBox hv hP hPi _ ih =>
      intro hk v pre hwf hal hto
      subst hv
      subst hP
      subst hPi
      rcases toBC_box_inv hto with ⟨v_inner, rfl, hto_inner⟩ | hhidden
      · obtain ⟨v', hpe, hto', hup⟩ :=
          ih hk v_inner (pre ++ [PathElem.deref]) hwf hal hto_inner
        exact ⟨v', by simpa [List.append_assoc] using
          PlaceEval.derefBox (Ω := Ω) (π := pre) rfl rfl hpe, hto',
          .step rfl rfl (by simp) hup⟩
      · /- ToBc-MutLoan-Hidden gives a hidden mutable loan an arbitrary BC image,
           so it is a possible source of a BC box; but its current lifetime is
           dead while every lifetime of an accessed value is live. -/
        exact (hhidden.absurd hΓ hwf hal).elim
  | derefMutBorrow hv hP hPi _ _ ih =>
      intro hk v pre hwf hal hto
      subst hv
      subst hP
      subst hPi
      rcases toBC_mutBorrow_inv hto with
        ⟨ℓ, α₀, v_cur, rfl, hto_cur⟩ | ⟨v_inner, rfl⟩ | hhidden
      · obtain ⟨v', hpe, hto', hup⟩ :=
          ih hk v_cur (pre ++ [PathElem.deref])
            hwf.2.2.1 hal.2.2.2 hto_cur
        refine ⟨v', ?_, hto', .step rfl rfl (by simp) hup⟩
        simpa [List.append_assoc] using
          PlaceEval.derefMutBorrow (Ω := Ω) (π := pre)
            (v := .mutBorrow ℓ α₀ _ _ v_cur)
            rfl rfl (Or.inl rfl) hpe
      · cases v_inner with
        | none =>
            exact (hΓ.not_live_of_dead hwf.2.1 hal.1).elim
        | some v_inner =>
            exact (hΓ.not_live_of_dead hwf.2.1 hal.1).elim
      · /- ToBc-MutLoan-Hidden: a hidden loan could also produce this BC image,
           but its current lifetime is dead and `AllValidLifetimes` needs it
           live. -/
        exact (hhidden.absurd hΓ hwf hal).elim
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
        ⟨v_inner, rfl, hto_inner⟩ | hhidden
      · exact (hΓ.not_live_of_dead hdead hal.2.1).elim
      · exact (hΓ.not_live_of_dead hdead hal.2.1).elim
      · obtain ⟨v', hpe, hto', hup⟩ :=
          ih hk v_inner (pre ++ [PathElem.loan])
            hwf hal.2 hto_inner
        exact ⟨v', by simpa [List.append_assoc] using
          PlaceEval.enterFakeMutLoan (Ω := Ω) (π := pre) rfl hpe,
          hto', .step rfl rfl (by simp) hup⟩
      · /- ToBc-MutLoan-Hidden: a hidden loan's BC image is unconstrained, so it
           may also be a BC mutable loan; it is refuted the same way. -/
        exact (hhidden.absurd hΓ hwf hal).elim
  | enterSharedLoan _ hkne _ _ _ _ =>
      intro hk
      exact absurd hk hkne
  | fieldTuple hv hlookup hP hPi _ ih =>
      rename_i component target types index rest pi capa
      intro hk v pre hwf hal hto
      subst hv
      subst hP
      subst hPi
      rcases toBC_tuple_inv hto with ⟨vs, rfl, hlen, htos⟩ | hhidden
      · obtain ⟨hi, hget⟩ := List.getElem?_eq_some_iff.mp hlookup
        have hiVs : component < vs.length := by omega
        have htoComponent := htos component hiVs hi
        rw [hget] at htoComponent
        obtain ⟨v', hpe, hto', hup⟩ :=
          ih hk vs[component] (pre ++ [PathElem.field component])
            (Values.WellFormed.get hwf component hiVs)
            (Values.AllValidLifetimes.get hal component hiVs)
            htoComponent
        refine ⟨v', ?_, hto',
          .step rfl (by simp [Value.childAt]) (by simp) hup⟩
        simpa [List.append_assoc] using
          PlaceEval.fieldTuple (Ω := Ω) (π := pre) rfl
            (List.getElem?_eq_getElem hiVs) rfl hpe
      · /- ToBc-MutLoan-Hidden: a hidden loan may present a BC tuple, and is
           refuted by the dead/live clash on its current lifetime. -/
        exact (hhidden.absurd hΓ hwf hal).elim

  | @fieldCons _ target _ _ _ _ _ _ component _ _ _ _ _
      hv hlookup hP hPi _ ih =>
      intro hk v pre hwf hal hto
      subst hv
      subst hP
      subst hPi
      rcases toBC_cons_inv hto with ⟨vs, rfl, hlen, htos⟩ | hhidden
      · obtain ⟨hi, hget⟩ := List.getElem?_eq_some_iff.mp hlookup
        have hiVs : component < vs.length := by omega
        have htoComponent := htos component hiVs hi
        rw [hget] at htoComponent
        simp only [Value.WellFormed] at hwf
        simp only [Value.AllValidLifetimes] at hal
        obtain ⟨v', hpe, hto', hup⟩ :=
          ih hk vs[component] (pre ++ [PathElem.field component])
            (Values.WellFormed.get hwf.2.1 component hiVs)
            (Values.AllValidLifetimes.get hal.2.2 component hiVs)
            htoComponent
        refine ⟨v', ?_, hto',
          .step rfl (by simp [Value.childAt]) (fun hv _ => by
              injection hv with _ hn hc _ _ _
              subst hn
              subst hc
              exact ⟨rfl, rfl⟩) hup⟩
        simpa [List.append_assoc] using
          PlaceEval.fieldAdt (Ω := Ω) (π := pre) rfl
            (List.getElem?_eq_getElem hiVs) rfl hpe
      · /- ToBc-MutLoan-Hidden: a hidden loan may present a BC constructor
           application, and is refuted the same way. -/
        exact (hhidden.absurd hΓ hwf hal).elim

theorem access_toBC_mut {Δ : TyVarCtx} {Γ : LftCtx} {Ω : Env} {p : BC.Place}
    {τ : BC.Value} {i_r : Nat} {Pi : PathElems}
    (hwf : Env.WellFormedAndLive D Δ Γ Ω)
    (hbc : BC.EnvAccess Γ Ω.toBC p .mut τ ⟨i_r, Pi⟩) :
    ∃ v i_l, Place Γ Ω p .mut v ⟨i_l, Pi⟩ ∧
      ToBC v τ ∧ Value.AllLive Γ v ∧
      Env.UnfoldedPath Ω ⟨i_l, Pi⟩ := by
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
      have hwell : v_bind.WellFormed D Δ Γ :=
        hpr2 ▸ hwf.bindingsWf pr (List.mem_of_getElem? hpr)
      have hto : ToBC v_bind _ :=
        ToBC.total (Value.WellFormed.consIndexed _ hwell)
      rw [hto_eq] at hto
      obtain ⟨v, hpe, hto_v, hup⟩ :=
        placeEval_toBC_mut hwf.lftWf hacc rfl v_bind
          ⟨i_l, []⟩ hwell hal hto
      obtain ⟨Pi', hpath, hread⟩ := placeEval_mut_read hpe rfl
      refine ⟨v, i_l, .base hf_l hl_l (by simpa using hpe),
        hto_v, Value.AllLive.read hal hread, ?_⟩
      intro root hroot
      have : root = v_bind :=
        Option.some.inj (hroot.symm.trans hl_l)
      subst this
      exact hup

theorem access_toBC_mut_held {Δ : TyVarCtx} {Γ : LftCtx} {Ω : Env}
    {held : List Value} {p : BC.Place} {τ : BC.Value}
    {i_r : Nat} {Pi : PathElems}
    (hwf : Env.WellFormedAndLive D Δ Γ (Env.consAnonList held Ω))
    (hbc : BC.EnvAccess Γ Ω.toBC p .mut τ ⟨i_r, Pi⟩) :
    ∃ v i_l, Place Γ Ω p .mut v ⟨i_l, Pi⟩ ∧
      ToBC v τ ∧ Value.AllLive Γ v ∧
      Env.UnfoldedPath Ω ⟨i_l, Pi⟩ := by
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
      have hwell : v_bind.WellFormed D Δ Γ :=
        hpr2 ▸ hwf.bindingsWf pr
          (mem_consAnonList_of_mem (List.mem_of_getElem? hpr))
      have hto : ToBC v_bind _ :=
        ToBC.total (Value.WellFormed.consIndexed _ hwell)
      rw [hto_eq] at hto
      obtain ⟨v, hpe, hto_v, hup⟩ :=
        placeEval_toBC_mut hwf.lftWf hacc rfl v_bind
          ⟨i_l, []⟩ hwell hal hto
      obtain ⟨Pi', hpath, hread⟩ := placeEval_mut_read hpe rfl
      refine ⟨v, i_l, .base hf_l hl_l (by simpa using hpe),
        hto_v, Value.AllLive.read hal hread, ?_⟩
      intro root hroot
      have : root = v_bind :=
        Option.some.inj (hroot.symm.trans hl_l)
      subst this
      exact hup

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
  | fieldTuple hv hlookup hP hPi _ ih =>
      rename_i component target types index rest pi capa
      subst hv; subst hP; subst hPi
      exact ih (BC.Values.AllLive.of_getElem? hal hlookup)

  | fieldCons hv hlookup hP hPi _ ih =>
      subst hv; subst hP; subst hPi
      simp only [BCValueAllLive, BC.Value.AllLive] at hal
      exact ih (BC.Values.AllLive.of_getElem? hal.2.2 hlookup)

theorem access_toBC_allLive {Δ : TyVarCtx} {Γ : LftCtx} {Ω : Env} {p : BC.Place}
    {τ : BC.Value} {i_r : Nat} {Pi : PathElems}
    (hwf : Env.WellFormedAndLive D Δ Γ Ω)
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
      have hwell : v_bind.WellFormed D Δ Γ :=
        hpr2 ▸ hwf.bindingsWf pr (List.mem_of_getElem? hpr)
      have hto : ToBC v_bind _ :=
        ToBC.total (Value.WellFormed.consIndexed _ hwell)
      rw [hto_eq] at hto
      exact bcAccess_allLive hacc (toBC_allLive hal hto)

end BorrowCheck.LLBCA
