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

/-- BC has no `cycle` projection rule (only LLBCα's cyclic mutable borrow is
    entered through one), so a BC access path never mentions one. -/
theorem _root_.BorrowCheck.BC.Access.cycle_not_mem {Γ : LftCtx}
    {σ τ : BC.Value} {P : BC.Projs}
    {k : BC.Capa} {Pi : PathElems}
    (h : BC.Access Γ σ P k τ Pi) : PathElem.cycle ∉ Pi := by
  induction h with
  | base hP hτ hPi =>
      subst hP
      subst hτ
      subst hPi
      simp
  | derefBox hv hP hPi _ ih
  | derefMutBorrow hv hP hPi _ _ ih
  | derefSharedBorrow hv hP hPi _ _ ih
  | enterMutableLoan hv _ hP hPi _ ih
  | enterSharedLoan hv _ hP hPi _ ih
  | fieldTuple hv _ hP hPi _ ih
  | fieldCons hv _ hP hPi _ ih =>
      subst hv
      subst hP
      subst hPi
      simpa using ih

theorem _root_.BorrowCheck.BC.EnvAccess.cycle_not_mem {Γ : LftCtx}
    {Ω : BC.Env} {p : BC.Place} {k : BC.Capa}
    {τ : BC.Value} {π : Path}
    (h : BC.EnvAccess Γ Ω p k τ π) : PathElem.cycle ∉ π.projs := by
  cases h with
  | base hfind hlook hacc hπ =>
      subst hπ
      exact hacc.cycle_not_mem

/-- **Under `Env.ClosedCycles`, BC can never reach a cyclic mutable loan.**

    A cyclic mutable loan lies inside its own cyclic mutable borrow, and a
    cyclic mutable borrow's retained value is hidden from BC (`Value.toBC` maps
    it to a plain mutable borrow), so it can only be entered through a `cycle`
    projection.  Any path that avoids `cycle` therefore cannot end on a cyclic
    mutable loan — which is what makes the hidden-cyclic alternative of the
    `ToBC` inversions refutable *here*, where the concrete-loan refutation
    (dead vs. live) fails because a cyclic loan's lifetime is optional. -/
theorem Env.ClosedCycles.cyclicMutLoan_absurd {Ω : Env} {π : Path}
    (hclosed : Env.ClosedCycles Ω) (hnc : PathElem.cycle ∉ π.projs)
    {vis : Bool} {ℓ : LoanId} {α : Option Lifetime}
    {τ_f : BC.Value} {τs : List BC.Value}
    (hread : EnvRead Ω π (.cyclicMutLoan vis ℓ α τ_f τs)) : False := by
  obtain ⟨π_b, β, τ_p, τ_c, v_c, _, hpos, hprefix⟩ := hclosed hread
  exact hnc (hprefix.subset (by simp))

/-- The hidden-loan alternatives of the `ToBC` inversions, refuted together: a
    hidden concrete mutable loan by the dead/live clash on its current lifetime,
    a hidden *cyclic* one — whose lifetime is optional, so that clash is
    unavailable — by `Env.ClosedCycles`. -/
theorem hiddenLoan_absurd {Δ : TyVarCtx} {Γ : LftCtx} {Ω : Env} {π : Path}
    {v : Value} {τ : BC.Value}
    (hΓ : LftCtxWellFormed Γ) (hclosed : Env.ClosedCycles Ω)
    (hnc : PathElem.cycle ∉ π.projs) (hread : EnvRead Ω π v)
    (hwf : v.WellFormed D Δ Γ) (hal : Value.AllValidLifetimes Γ v)
    (h : v.HiddenMutLoan τ ∨ v.HiddenCyclicMutLoan τ) : False := by
  rcases h with hhid | hcyc
  · exact hhid.absurd hΓ hwf hal
  · obtain ⟨ℓ, α, τ_f, τs, rfl, -⟩ := hcyc
    exact hclosed.cyclicMutLoan_absurd hnc hread

theorem placeEval_toBC_mut {Δ : TyVarCtx} {Γ : LftCtx} {Ω : Env}
    {σ : BC.Value} {P : BC.Projs} {k : BC.Capa}
    {τ : BC.Value} {Pi : PathElems}
    (hΓ : LftCtxWellFormed Γ) (hclosed : Env.ClosedCycles Ω)
    (hacc : BC.Access Γ σ P k τ Pi) :
    k = .mut → ∀ (v : Value) (pre : Path),
      EnvRead Ω pre v → PathElem.cycle ∉ pre.projs →
      v.WellFormed D Δ Γ → Value.AllValidLifetimes Γ v → ToBC v σ →
      ∃ v', PlaceEval Γ Ω pre v P .mut v'
        ⟨pre.pos, pre.projs ++ Pi⟩ ∧ ToBC v' τ ∧
        v.UnfoldedPath Pi ∧ Read v Pi v' := by
  induction hacc with
  | base hP hτ hPi =>
      intro _ v pre _ _ _ _ hto
      subst hP
      subst hτ
      subst hPi
      exact ⟨v, by simpa using
        PlaceEval.base (Ω := Ω) (π := pre) rfl rfl, hto, .nil rfl,
        .base rfl rfl⟩
  | derefBox hv hP hPi _ ih =>
      intro hk v pre hread hnc hwf hal hto
      subst hv
      subst hP
      subst hPi
      rcases toBC_box_inv hto with ⟨v_inner, rfl, hto_inner⟩ | hhidden
      · obtain ⟨v', hpe, hto', hup, hrd⟩ :=
          ih hk v_inner (pre ++ [PathElem.deref])
            (by
              obtain ⟨pos, projs⟩ := pre
              exact hread.append (Read.derefBox rfl rfl (.base rfl rfl)))
            (by simpa using hnc) hwf hal hto_inner
        exact ⟨v', by simpa [List.append_assoc] using
          PlaceEval.derefBox (Ω := Ω) (π := pre) rfl rfl hpe, hto',
          .step rfl rfl (by simp) hup, .derefBox rfl rfl hrd⟩
      · exact (hiddenLoan_absurd hΓ hclosed hnc hread hwf hal hhidden).elim
  | derefMutBorrow hv hP hPi _ _ ih =>
      intro hk v pre hread hnc hwf hal hto
      subst hv
      subst hP
      subst hPi
      rcases toBC_mutBorrow_inv hto with
        ⟨ℓ, α₀, v_cur, rfl, hto_cur⟩ | ⟨v_inner, rfl⟩ | ⟨ℓ, v_c, rfl⟩ | hhidden
      · obtain ⟨v', hpe, hto', hup, hrd⟩ :=
          ih hk v_cur (pre ++ [PathElem.deref])
            (by
              obtain ⟨pos, projs⟩ := pre
              exact hread.append (Read.derefMutBorrow rfl rfl (.base rfl rfl)))
            (by simpa using hnc)
            hwf.2.2.1 hal.2.2.2 hto_cur
        refine ⟨v', ?_, hto', .step rfl rfl (by simp) hup,
          .derefMutBorrow rfl rfl hrd⟩
        simpa [List.append_assoc] using
          PlaceEval.derefMutBorrow (Ω := Ω) (π := pre)
            (v := .mutBorrow ℓ α₀ _ _ v_cur)
            rfl rfl (Or.inl rfl) hpe
      · cases v_inner with
        | none =>
            exact (hΓ.not_live_of_dead hwf.2.1 hal.1).elim
        | some v_inner =>
            exact (hΓ.not_live_of_dead hwf.2.1 hal.1).elim
      · /- A cyclic mutable borrow is a *dead* borrow, so it is refuted exactly
           like a dead mutable borrow: its lifetime is dead by well-formedness
           and live by `Value.AllValidLifetimes`. -/
        exact (hΓ.not_live_of_dead hwf.2.1 hal.1).elim
      · exact (hiddenLoan_absurd hΓ hclosed hnc hread hwf hal hhidden).elim
  | derefSharedBorrow _ _ _ hallow _ _ =>
      intro hk
      subst hk
      rcases hallow with h | ⟨β, h, _⟩
      · cases h
      · cases h
  | enterMutableLoan hv hdead hP hPi _ ih =>
      intro hk v pre hread hnc hwf hal hto
      subst hv
      subst hP
      subst hPi
      rcases toBC_mutLoan_inv hto with
        ⟨ℓ, α₀, α, τ_f, τs, rfl, rfl, hlatest⟩ |
        ⟨ℓ, α, τ_f, τs, rfl, rfl, hlatest⟩ |
        ⟨α₀, α, v_inner, τ_f, τs, rfl, rfl, hlatest⟩ |
        ⟨v_inner, rfl, hto_inner⟩ | hhidden
      · exact (hΓ.not_live_of_dead hdead hal.2.1).elim
      · /- A *visible* cyclic mutable loan cannot be refuted by the dead/live
           clash — its lifetime is optional — but `Env.ClosedCycles` puts it
           inside its own cyclic mutable borrow, which BC cannot enter. -/
        exact (hclosed.cyclicMutLoan_absurd hnc hread).elim
      · exact (hΓ.not_live_of_dead hdead hal.2.1).elim
      · obtain ⟨v', hpe, hto', hup, hrd⟩ :=
          ih hk v_inner (pre ++ [PathElem.loan])
            (by
              obtain ⟨pos, projs⟩ := pre
              exact hread.append (Read.fakeMutLoan rfl rfl (.base rfl rfl)))
            (by simpa using hnc)
            hwf hal.2 hto_inner
        exact ⟨v', by simpa [List.append_assoc] using
          PlaceEval.enterFakeMutLoan (Ω := Ω) (π := pre) rfl hpe,
          hto', .step rfl rfl (by simp) hup, .fakeMutLoan rfl rfl hrd⟩
      · exact (hiddenLoan_absurd hΓ hclosed hnc hread hwf hal hhidden).elim
  | enterSharedLoan _ hkne _ _ _ _ =>
      intro hk
      exact absurd hk hkne
  | fieldTuple hv hlookup hP hPi _ ih =>
      rename_i component target types index rest pi capa
      intro hk v pre hread hnc hwf hal hto
      subst hv
      subst hP
      subst hPi
      rcases toBC_tuple_inv hto with ⟨vs, rfl, hlen, htos⟩ | hhidden
      · obtain ⟨hi, hget⟩ := List.getElem?_eq_some_iff.mp hlookup
        have hiVs : component < vs.length := by omega
        have htoComponent := htos component hiVs hi
        rw [hget] at htoComponent
        obtain ⟨v', hpe, hto', hup, hrd⟩ :=
          ih hk vs[component] (pre ++ [PathElem.field component])
            (by
              obtain ⟨pos, projs⟩ := pre
              exact hread.append (Read.fieldTuple rfl
                (List.getElem?_eq_getElem hiVs) rfl (.base rfl rfl)))
            (by simpa using hnc)
            (Values.WellFormed.get hwf component hiVs)
            (Values.AllValidLifetimes.get hal component hiVs)
            htoComponent
        refine ⟨v', ?_, hto',
          .step rfl (by simp [Value.childAt]) (by simp) hup,
          .fieldTuple rfl (List.getElem?_eq_getElem hiVs) rfl hrd⟩
        simpa [List.append_assoc] using
          PlaceEval.fieldTuple (Ω := Ω) (π := pre) rfl
            (List.getElem?_eq_getElem hiVs) rfl hpe
      · exact (hiddenLoan_absurd hΓ hclosed hnc hread hwf hal hhidden).elim

  | @fieldCons _ target _ _ _ _ _ _ component _ _ _ _ _
      hv hlookup hP hPi _ ih =>
      intro hk v pre hread hnc hwf hal hto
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
        obtain ⟨v', hpe, hto', hup, hrd⟩ :=
          ih hk vs[component] (pre ++ [PathElem.field component])
            (by
              obtain ⟨pos, projs⟩ := pre
              exact hread.append (Read.fieldAdt rfl
                (List.getElem?_eq_getElem hiVs) rfl (.base rfl rfl)))
            (by simpa using hnc)
            (Values.WellFormed.get hwf.2.1 component hiVs)
            (Values.AllValidLifetimes.get hal.2.2 component hiVs)
            htoComponent
        refine ⟨v', ?_, hto',
          .step rfl (by simp [Value.childAt]) (fun hv _ => by
              injection hv with _ hn hc _ _ _
              subst hn
              subst hc
              exact ⟨rfl, rfl⟩) hup,
          .fieldAdt rfl (List.getElem?_eq_getElem hiVs) rfl hrd⟩
        simpa [List.append_assoc] using
          PlaceEval.fieldAdt (Ω := Ω) (π := pre) rfl
            (List.getElem?_eq_getElem hiVs) rfl hpe
      · exact (hiddenLoan_absurd hΓ hclosed hnc hread hwf hal hhidden).elim

theorem access_toBC_mut {Δ : TyVarCtx} {Γ : LftCtx} {Ω : Env} {p : BC.Place}
    {τ : BC.Value} {i_r : Nat} {Pi : PathElems}
    (hwf : Env.WellFormedAndLive D Δ Γ Ω) (hclosed : Env.ClosedCycles Ω)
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
      obtain ⟨v, hpe, hto_v, hup, hread⟩ :=
        placeEval_toBC_mut hwf.lftWf hclosed hacc rfl v_bind
          ⟨i_l, []⟩ (EnvRead.base hl_l (.base rfl rfl)) (by simp)
          hwell hal hto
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
    (hclosed : Env.ClosedCycles Ω)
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
      obtain ⟨v, hpe, hto_v, hup, hread⟩ :=
        placeEval_toBC_mut hwf.lftWf hclosed hacc rfl v_bind
          ⟨i_l, []⟩ (EnvRead.base hl_l (.base rfl rfl)) (by simp)
          hwell hal hto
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
