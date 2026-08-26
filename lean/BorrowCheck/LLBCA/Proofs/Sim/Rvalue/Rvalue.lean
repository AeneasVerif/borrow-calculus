import BorrowCheck.LLBCA.Proofs.Sim.Operand
import BorrowCheck.LLBCA.Proofs.Sim.Rvalue.SharedAccess
import BorrowCheck.LLBCA.Proofs.Sim.Rvalue.MutBorrowReloc
import BorrowCheck.LLBCA.Proofs.Sim.Rvalue.SharedReloc

namespace BorrowCheck.LLBCA

open BorrowCheck.BC (LftCtx Path LftLive LftGe)

/-- The value held at the head of a core simulation environment is well formed
    and all its lifetimes are live in the *same* `Γ`, so it can never be a
    mutable loan hidden from the BC view. -/
theorem Env.CoreSimInvariant.head_hiddenMutLoan_elim {Δ : TyVarCtx}
    {Γ : LftCtx} {Ω : Env} {v : Value} {τ : BC.Value}
    (hinv : Env.CoreSimInvariant D Δ Γ [v] Ω)
    (hhidden : v.HiddenMutLoan τ) :
    False :=
  hhidden.absurd hinv.1.lftWf
    (hinv.1.bindingsWf (⟨.anon, .bot (.lit .bool)⟩, v)
      (by simp [Env.consAnonList, Env.consAnon]))
    (hinv.1.allLive (⟨.anon, .bot (.lit .bool)⟩, v)
      (by simp [Env.consAnonList, Env.consAnon]))

theorem toBC_lit_inv {v : Value} {τ_lit : BC.Literal.Ty}
    (h : ToBC v (.lit τ_lit)) :
    (∃ lv : Literal, v = .lit lv ∧ lv.toType = .lit τ_lit) ∨
    v.HiddenMutLoan (.lit τ_lit) := by
  cases h with
  | lit hv hτ => exact Or.inl ⟨_, hv, hτ.symm⟩
  | mutLoanHidden hv hτ =>
      exact Or.inr ⟨_, _, _, _, _, hv, hτ.symm⟩
  | var _ hτ => simp at hτ
  | tuple _ hτ _ _ => simp at hτ
  | mutLoanVisible _ hτ => simp at hτ
  | mutBorrow _ _ hτ => simp at hτ
  | deadMutBorrow _ hτ => simp at hτ
  | virtualMutLoan _ hτ => simp at hτ
  | fakeMutLoan _ _ hτ => simp at hτ
  | shrLoan _ _ hτ => simp at hτ
  | shrBorrow _ hτ => simp at hτ
  | deadShrBorrow _ hτ => simp at hτ
  | box _ _ hτ => simp at hτ
  | bot _ hτ => simp at hτ
  | adt =>
      simp_all
  | cons =>
      simp_all

theorem simInvariant_tail_lit {Δ : TyVarCtx} {Γ : LftCtx} {Ω : Env}
    {lv : Literal}
    (h : Env.CoreSimInvariant D Δ Γ [.lit lv] Ω) :
    Env.CoreSimInvariant D Δ Γ [] Ω := by
  obtain ⟨hwf, hanon⟩ := h
  refine ⟨?_, hanon⟩
  simpa [Env.consAnonList] using
    wf_tail_loanFree hwf (by simp [Value.loans])

theorem rvOp_sim {Δ : TyVarCtx} {Γ : LftCtx} {Ω : Env} {o : BC.Operand}
    {τ : BC.Value} {Ω_r' : BC.Env}
    (h : CoreOpSim D Δ Γ Ω o τ Ω_r') :
    CoreRvSim D Δ Γ Ω (.op o) τ Ω_r' := by
  obtain ⟨Ω', v, he, hinv, hΩ, hto⟩ := h
  exact ⟨Ω', v, EvalRv.op rfl he, hinv, hΩ, hto⟩

theorem rvBoolNeg_sim {Δ : TyVarCtx} {Γ : LftCtx} {Ω : Env} {o : BC.Operand}
    {Ω_r' : BC.Env}
    (hinv : Env.CoreSimInvariant D Δ Γ [] Ω)
    (ho : BC.EvalOp D Δ.toBC Γ Ω.toBC o (.lit .bool) Ω_r') :
    CoreRvSim D Δ Γ Ω (.unOp .neg o) (.lit .bool) Ω_r' := by
  obtain ⟨Ω', v, he, hinv', hΩ, hto⟩ :=
    operand_core_sim ho hinv
  obtain ⟨lv, hv, hty⟩ :=
    (toBC_lit_inv hto).resolve_right
      (Env.CoreSimInvariant.head_hiddenMutLoan_elim hinv')
  subst hv
  obtain ⟨b, rfl⟩ : ∃ b, lv = .bool b := by
    cases lv with
    | bool b => exact ⟨b, rfl⟩
    | u32 _ => simp [BC.Literal.Val.toType, BC.Literal.Val.ty] at hty
    | i32 _ => simp [BC.Literal.Val.toType, BC.Literal.Val.ty] at hty
  obtain ⟨hwf, hanon⟩ := hinv'
  have hwfΩ : Env.WellFormedAndLive D Δ Γ Ω' := by
    simpa [Env.consAnonList] using
      wf_tail_loanFree hwf (by simp [Value.loans])
  refine ⟨Ω', .lit (.bool (!b)), EvalRv.boolNeg rfl he rfl,
    ?_, hΩ, ToBC.lit rfl rfl⟩
  refine ⟨?_, hanon⟩
  simpa [Env.consAnonList] using
    wf_consAnon_loanFree hwfΩ rfl (by trivial) (by trivial)

theorem rvU32Add_sim {Δ : TyVarCtx} {Γ : LftCtx} {Ω : Env}
    {o₁ o₂ : BC.Operand} {Ω_r₁ Ω_r' : BC.Env}
    (hinv : Env.CoreSimInvariant D Δ Γ [] Ω)
    (ho₁ : BC.EvalOp D Δ.toBC Γ Ω.toBC o₁ (.lit .u32) Ω_r₁)
    (ho₂ : BC.EvalOp D Δ.toBC Γ Ω_r₁ o₂ (.lit .u32) Ω_r') :
    CoreRvSim D Δ Γ Ω (.binOp .add o₁ o₂) (.lit .u32) Ω_r' := by
  obtain ⟨Ω₁, v₁, he₁, hinv₁, hΩ₁, hto₁⟩ :=
    operand_core_sim ho₁ hinv
  obtain ⟨lv₁, hv₁, hty₁⟩ :=
    (toBC_lit_inv hto₁).resolve_right
      (Env.CoreSimInvariant.head_hiddenMutLoan_elim hinv₁)
  subst hv₁
  obtain ⟨n, rfl⟩ : ∃ n, lv₁ = .u32 n := by
    cases lv₁ with
    | u32 n => exact ⟨n, rfl⟩
    | bool _ => simp [BC.Literal.Val.toType, BC.Literal.Val.ty] at hty₁
    | i32 _ => simp [BC.Literal.Val.toType, BC.Literal.Val.ty] at hty₁
  have hinv₁' := simInvariant_tail_lit hinv₁
  rw [← hΩ₁] at ho₂
  obtain ⟨Ω₂, v₂, he₂, hinv₂, hΩ₂, hto₂⟩ :=
    operand_core_sim ho₂ hinv₁'
  obtain ⟨lv₂, hv₂, hty₂⟩ :=
    (toBC_lit_inv hto₂).resolve_right
      (Env.CoreSimInvariant.head_hiddenMutLoan_elim hinv₂)
  subst hv₂
  obtain ⟨m, rfl⟩ : ∃ m, lv₂ = .u32 m := by
    cases lv₂ with
    | u32 m => exact ⟨m, rfl⟩
    | bool _ => simp [BC.Literal.Val.toType, BC.Literal.Val.ty] at hty₂
    | i32 _ => simp [BC.Literal.Val.toType, BC.Literal.Val.ty] at hty₂
  obtain ⟨hwf₂, hanon₂⟩ := hinv₂
  have hwfΩ₂ : Env.WellFormedAndLive D Δ Γ Ω₂ := by
    simpa [Env.consAnonList] using
      wf_tail_loanFree hwf₂ (by simp [Value.loans])
  refine ⟨Ω₂, .lit (.u32 (n + m)),
    EvalRv.u32Add rfl he₁ he₂ rfl, ?_, hΩ₂, ToBC.lit rfl rfl⟩
  refine ⟨?_, hanon₂⟩
  simpa [Env.consAnonList] using
    wf_consAnon_loanFree hwfΩ₂ rfl (by trivial) (by trivial)

theorem rvNew_sim {Δ : TyVarCtx} {Γ : LftCtx} {Ω : Env} {o : BC.Operand}
    {τ : BC.Value} {Ω_r' : BC.Env}
    (hinv : Env.CoreSimInvariant D Δ Γ [] Ω)
    (ho : BC.EvalOp D Δ.toBC Γ Ω.toBC o τ Ω_r') :
    CoreRvSim D Δ Γ Ω (.new o) (.box τ) Ω_r' := by
  obtain ⟨Ω', v, he, hinv', hΩ, hto⟩ :=
    operand_core_sim ho hinv
  obtain ⟨hwf, hanon⟩ := hinv'
  refine ⟨Ω', .box v, EvalRv.new rfl he rfl,
    ⟨by simpa [Env.consAnonList] using wf_consAnon_box hwf, hanon⟩,
    hΩ, ToBC.box rfl hto rfl⟩

theorem rvMutBorrow_sim {Δ : TyVarCtx} {Γ : LftCtx} {Ω : Env} {p : BC.Place}
    {τ_p τ_c : BC.Value} {π : Path} {α β : Lifetime}
    {Ω_r' : BC.Env}
    (hinv : Env.CoreSimInvariant D Δ Γ [] Ω)
    (hacc : BC.EnvAccess Γ Ω.toBC p .mut τ_c π)
    (hcompat : BC.Compat D τ_p τ_c)
    (hwfτ : BC.Value.AllLive Γ τ_p)
    (hβ : LftLive Γ β) (hαβ : LftGe Γ (some α) (some β))
    (hwr : BC.EnvWrite Ω.toBC π (.mutLoan (some α) τ_p) Ω_r') :
    CoreRvSim D Δ Γ Ω (.mutBorrow p)
      (.mutBorrow (some β) τ_p τ_c) Ω_r' := by
  obtain ⟨hwfHeld, hanon⟩ := hinv
  have hwf : Env.WellFormedAndLive D Δ Γ Ω := by
    simpa [Env.consAnonList] using hwfHeld
  obtain ⟨i, Pi⟩ := π
  obtain ⟨v_c, i_l, hpl, hto, hal, hup⟩ :=
    access_toBC_mut hwf hacc
  have hα : LftLive Γ α :=
    hwf.lftWf.live_of_ge hβ hαβ
  obtain ⟨ℓ, hfreshSet⟩ :=
    exists_freshLoanSet Ω.loanSet
  have hfresh : Ω.FreshLoan ℓ := by
    unfold Env.FreshLoan
    simpa [Env.loanSet] using hfreshSet
  obtain ⟨Ω', hwrite⟩ :=
    writeExists_of_place hpl
      (.mutLoan true ℓ α α τ_p [])
  let target :=
    Value.mutBorrow ℓ α (some β) τ_p v_c
  refine ⟨Ω', target,
    EvalRv.mutBorrow rfl hpl hto hcompat hwfτ
      hβ hαβ hfresh hwrite rfl,
    ?_,
    envWrite_toBC hpl hacc hwrite hwr
      (ToBC.mutLoanVisible rfl rfl)
      (fun q hq => Value.WellFormed.consIndexed _ (hwf.bindingsWf q hq)),
    ToBC.mutBorrow rfl hto rfl⟩
  refine ⟨?_, hanon.write_place hpl hwrite⟩
  simpa [Env.consAnonList, target, WellFormedVal] using
    BorrowCheck.LLBCA.wf_mutBorrow_relocate
      hwf hpl hto hwfτ hcompat
      hα hβ hαβ hfresh hwrite hup hacc.bot_not_mem

theorem rvShrBorrowFresh_sim {Δ : TyVarCtx} {Γ : LftCtx} {Ω : Env} {p : BC.Place}
    {τ_a τ_l τ_c : BC.Value} {π : Path} {α β : Lifetime}
    {Ω_r' : BC.Env}
    (hinv : Env.CoreSimInvariant D Δ Γ [] Ω)
    (hacc : BC.EnvAccess Γ Ω.toBC p .noShrDeref τ_a π)
    (hβ : LftLive Γ β) (hαβ : LftGe Γ (some α) (some β))
    (hsub : BC.Subtype D Δ.toBC Γ τ_a τ_l)
    (hss : BC.SharedSubtype D Δ.toBC Γ τ_l τ_c)
    (hal_l : BC.Value.AllLive Γ τ_l)
    (hal_c : BC.Value.AllLive Γ τ_c)
    (hwr : BC.EnvWrite Ω.toBC π (.shrLoan (some α) τ_l) Ω_r')
    (hD : D.WellFormed) :
    CoreRvSim D Δ Γ Ω (.shrBorrow p) (.shrBorrow (some β) τ_c) Ω_r' := by
  obtain ⟨hwfHeld, hanon⟩ := hinv
  have hwf : Env.WellFormedAndLive D Δ Γ Ω := by
    simpa [Env.consAnonList] using hwfHeld
  obtain ⟨i, Pi⟩ := π
  obtain ⟨v_a, i_l, hpl, hto_a, hal_a, hup⟩ :=
    BorrowCheck.LLBCA.access_toBC_noShrDeref
      hwf hacc
  obtain ⟨ρ, hread_a⟩ := hpl.envRead
  have hwf_a : v_a.WellFormed D Δ Γ :=
    hwf.wellTyped_of_envRead hread_a
  have hmut_a : v_a.MutBorrowLinked D Δ Γ Ω :=
    hwf.mutBorrowLinked_of_envRead hread_a
  have hshared_a : v_a.SharedBorrowLinked D Δ Γ Ω :=
    hwf.sharedBorrowLinked_of_envRead hread_a
  obtain ⟨v_l, hsub_l, hto_l, hal_v_l, hwf_l,
      hmutLoan_l, hmut_l, hshared_l⟩ :=
    BC.Subtype.retargetValue hwf.lftWf hsub
      hwf hto_a hal_a hwf_a hmut_a hshared_a
      hread_a.loanSet_subset hal_l hD
  have hrel_l : SharedSubtypeVT D Δ Γ v_l τ_c := by
    have hrefl : SharedSubtypeVT D Δ Γ v_l τ_l := by
      rw [← hto_l.toBC_eq]
      exact hwf_l.shared_toBC hD
    exact SharedSubtypeVT.trans hD hwf_l hrefl hss
  have hwfτc : BC.Value.WellFormed D Δ.toBC τ_c :=
    (BC.SharedSubtype.wellFormed_compat hD hss).1.mp
      (hto_l.toBC_eq ▸ hwf_l.toBC)
  obtain ⟨ℓ, hfresh⟩ :=
    exists_freshLoanSet (Ω.loanSet ∪ v_l.loanSet)
  have hfreshΩ : Ω.FreshLoan ℓ := by
    intro hmem
    exact hfresh (Finset.mem_union.mpr
      (Or.inl (by simpa [Env.loanSet] using hmem)))
  have hfreshValue : ℓ ∉ v_l.loanSet := by
    intro hmem
    exact hfresh (Finset.mem_union.mpr (Or.inr hmem))
  obtain ⟨Ω', hwrite⟩ :=
    writeExists_of_place_shared hpl
      (.shrLoan ℓ (some α) v_l)
  have hα : LftLive Γ α :=
    hwf.lftWf.live_of_ge hβ hαβ
  have hwf' : Env.WellFormedAndLive D Δ Γ Ω' :=
    sharedLoan_write_preserves
      hwf hpl hsub_l hal_v_l hmut_l hshared_l
      hα hfreshΩ hfreshValue hwrite hup hacc.bot_not_mem
      hacc.var_not_mem
  let target :=
    Value.shrBorrow ℓ [] β τ_c (some β) τ_c
  have hwfTarget : target.WellFormed D Δ Γ :=
    ⟨BC.LftLe.refl rfl, BC.SharedSubtype.refl rfl, hwfτc, hwfτc⟩
  have halTarget : target.AllValidLifetimes Γ :=
    ⟨hβ, hal_c, by simpa [BC.LftLiveOpt] using hβ,
      hal_c⟩
  have hwfResult :
      Env.WellFormedAndLive D Δ Γ
        (Env.consAnon target Ω') := by
    apply wf_consAnon_shrBorrow_existing
      hwf' hwfTarget halTarget
    exact ⟨⟨i_l, Pi⟩,
      ⟨i_l, Pi ++ [BC.PathElem.loan]⟩,
      some α, v_l, v_l,
      hwrite.read_written, hαβ,
      PlaceEval.base rfl rfl, hrel_l⟩
  refine ⟨Ω', target,
    EvalRv.shrBorrowFresh rfl hpl hβ hαβ
      hsub_l hrel_l hal_v_l hal_c hfreshΩ
      hfreshValue hwrite rfl,
    ?_,
    envWrite_toBC_noShrDeref
      hpl hacc hwrite hwr
      (ToBC.shrLoan rfl hto_l rfl)
      (fun q hq => Value.WellFormed.consIndexed _ (hwf.bindingsWf q hq)),
    ToBC.shrBorrow rfl rfl⟩
  exact ⟨by
    simpa [Env.consAnonList, target] using hwfResult,
    hanon.write_place_shared hpl hwrite⟩

theorem rvShrBorrowBorrow_sim {Δ : TyVarCtx} {Γ : LftCtx} {Ω : Env} {p : BC.Place}
    {P : BC.Projs} {α β : Lifetime} {τ_l τ_a τ_c : BC.Value}
    {π_b : Path} {Pi : BC.PathElems}
    (hinv : Env.CoreSimInvariant D Δ Γ [] Ω)
    (hacc : BC.EnvAccess Γ Ω.toBC p .immut
      (.shrBorrow (some α) τ_l) π_b)
    (hβ : LftLive Γ β) (hαβ : LftGe Γ (some α) (some β))
    (hproj : BC.Access Γ τ_l P (.deref β) τ_a Pi)
    (hss : BC.SharedSubtype D Δ.toBC Γ τ_a τ_c)
    (hal_c : BC.Value.AllLive Γ τ_c) :
    CoreRvSim D Δ Γ Ω (.shrBorrow (p ++ .deref :: P))
      (.shrBorrow (some β) τ_c) Ω.toBC := by
  obtain ⟨hwfHeld, hanon⟩ := hinv
  have hwf : Env.WellFormedAndLive D Δ Γ Ω := by
    simpa [Env.consAnonList] using hwfHeld
  obtain ⟨v, π₀, ρ₀, hpl₀, hrel₀, hread₀, hal₀⟩ :=
    access_shared hwf hacc
  have halAccess := access_toBC_allLive hwf hacc
  have hαlive : LftLive Γ α := by
    have h := halAccess.1
    change LftLive Γ α at h
    exact h
  obtain ⟨ℓ, P_b, α₀, τ₀, currentα, τ_b,
      π_b', ρ_b, π_l, π_a, γ, v_l, v_a,
      hpl, _, hα₀α, hread_b, hloan,
      hγα, hpePrefix, hrel_a⟩ :=
    hpl₀.normalize_sharedBorrow hwf hrel₀ hal₀ hαlive
  have hwfτl : BC.Value.WellFormed D Δ.toBC τ_l :=
    BC.Value.WellFormed.shrBorrow_iff.mp
      (hrel₀.wellFormed hwf.declsWf
        (hwf.wellFormed_of_envRead hread₀))
  have hwfτa : BC.Value.WellFormed D Δ.toBC τ_a :=
    hproj.wellFormed hwfτl
  have hα₀β : LftGe Γ (some α₀) (some β) :=
    BC.LftLe.trans hαβ hα₀α
  have hread_l :
      EnvRead Ω (π_l ++ [BC.PathElem.loan]) v_l :=
    hloan.append
      (Read.shrLoan rfl rfl (Read.base rfl rfl))
  obtain ⟨ρ_a, hread_a⟩ :=
    hpePrefix.envRead_output hread_l
  obtain ⟨v_out, π', hpe, hrel_out, hal_out⟩ :=
    placeEval_shared_subtype hwf hproj
      (.deref β rfl rfl) v_a hrel_a
      P rfl τ_l rfl π_a ρ_a
      (hwf.allLive_read hread_a)
      halAccess.2 hread_a
  have hrel_c :=
    SharedSubtypeVT.trans hwf.declsWf
      (hwf.wellFormed_of_envRead
        (hpe.envRead_output hread_a).choose_spec)
      hrel_out hss
  have hγβ : LftGe Γ γ (some β) :=
    BC.LftLe.trans hαβ hγα
  have hpeFull :
      PlaceEval Γ Ω (π_l ++ [BC.PathElem.loan])
        v_l (P_b ++ P) (.deref β) v_out π' :=
    (hpePrefix.deref_mono hαβ).then hpe
  let target :=
    Value.shrBorrow ℓ (P_b ++ P) β τ_c
      (some β) τ_c
  have hwfτc : BC.Value.WellFormed D Δ.toBC τ_c :=
    (BC.SharedSubtype.wellFormed_compat hwf.declsWf hss).1.mp hwfτa
  have hwfTarget : target.WellFormed D Δ Γ :=
    ⟨BC.LftLe.refl rfl, BC.SharedSubtype.refl rfl, hwfτc, hwfτc⟩
  have halTarget : target.AllValidLifetimes Γ :=
    ⟨hβ, hal_c, by simpa [BC.LftLiveOpt] using hβ,
      hal_c⟩
  have hwfResult :
      Env.WellFormedAndLive D Δ Γ
        (Env.consAnon target Ω) :=
    wf_consAnon_shrBorrow_existing
      hwf hwfTarget halTarget
      ⟨π_l, π', γ, v_l, v_out,
        hloan, hγβ, hpeFull, hrel_c⟩
  refine ⟨Ω, target,
    EvalRv.shrBorrowBorrow rfl hpl hloan hβ hα₀β
      hpeFull hrel_c hal_c rfl,
    ?_, rfl, ToBC.shrBorrow rfl rfl⟩
  exact ⟨by
    simpa [Env.consAnonList, target] using hwfResult,
    hanon⟩

theorem rvShrBorrowLoan_sim {Δ : TyVarCtx} {Γ : LftCtx} {Ω : Env} {p : BC.Place}
    {P : BC.Projs} {α β : Lifetime} {τ_l τ_a τ_c : BC.Value}
    {π : Path} {Pi : BC.PathElems}
    (hinv : Env.CoreSimInvariant D Δ Γ [] Ω)
    (hacc : BC.EnvAccess Γ Ω.toBC p .noShrDeref
      (.shrLoan (some α) τ_l) π)
    (hβ : LftLive Γ β) (hαβ : LftGe Γ (some α) (some β))
    (hproj : BC.Access Γ τ_l P (.deref β) τ_a Pi)
    (hss : BC.SharedSubtype D Δ.toBC Γ τ_a τ_c)
    (hal_c : BC.Value.AllLive Γ τ_c) :
    CoreRvSim D Δ Γ Ω (.shrBorrow (p ++ P))
      (.shrBorrow (some β) τ_c) Ω.toBC := by
  obtain ⟨hwfHeld, hanon⟩ := hinv
  have hwf : Env.WellFormedAndLive D Δ Γ Ω := by
    simpa [Env.consAnonList] using hwfHeld
  obtain ⟨i, Pi_p⟩ := π
  obtain ⟨v, i_l, hpl, hto, hal, _hup⟩ :=
    BorrowCheck.LLBCA.access_toBC_noShrDeref hwf hacc
  obtain ⟨ρ_l, hEl⟩ := hpl.envRead
  obtain ⟨ℓ, v_l, rfl, hto_l⟩ :=
    (toBC_shrLoan_inv hto).resolve_right
      (fun hhidden => hhidden.absurd hwf.lftWf
        (hwf.wellFormed_of_envRead hEl)
        (hwf.allLive_of_envRead hEl))
  have halAccess : BC.Value.AllLive Γ (.shrLoan (some α) τ_l) :=
    toBC_allLive hal hto
  have hread_l :
      EnvRead Ω (ρ_l ++ [BC.PathElem.loan]) v_l :=
    hEl.append (Read.shrLoan rfl rfl (Read.base rfl rfl))
  have hrel_l : SharedSubtypeVT D Δ Γ v_l τ_l := by
    rw [← hto_l.toBC_eq]
    exact (hwf.wellFormed_of_envRead hread_l).shared_toBC hwf.declsWf
  obtain ⟨v_out, π', hpe, hrel_out, hal_out⟩ :=
    placeEval_shared_subtype hwf hproj
      (.deref β rfl rfl) v_l hrel_l
      P rfl τ_l rfl
      (ρ_l ++ [BC.PathElem.loan])
      (ρ_l ++ [BC.PathElem.loan])
      (hwf.allLive_read hread_l) halAccess.2 hread_l
  have hrel_c :=
    SharedSubtypeVT.trans hwf.declsWf
      (hwf.wellFormed_of_envRead
        (hpe.envRead_output hread_l).choose_spec)
      hrel_out hss
  obtain ⟨π_eval, hpe_eval⟩ :=
    hpe.rebase ((⟨i_l, Pi_p⟩ : BC.Path) ++ [BC.PathElem.loan])
  let target :=
    Value.shrBorrow ℓ P β τ_c (some β) τ_c
  have hwfτc : BC.Value.WellFormed D Δ.toBC τ_c :=
    hrel_c.wellFormed hwf.declsWf
      (hwf.wellFormed_of_envRead
        (hpe.envRead_output hread_l).choose_spec)
  have hwtTarget : target.WellFormed D Δ Γ :=
    ⟨.refl rfl, .refl rfl, hwfτc, hwfτc⟩
  have halTarget : target.AllValidLifetimes Γ :=
    ⟨hβ, hal_c, by simpa [BC.LftLiveOpt] using hβ, hal_c⟩
  have hwfTarget :
      Env.WellFormedAndLive D Δ Γ (Env.consAnon target Ω) :=
    wf_consAnon_shrBorrow_existing
      hwf hwtTarget halTarget
      ⟨ρ_l, π', some α, v_l, v_out, hEl,
        hαβ, hpe, hrel_c⟩
  refine ⟨Ω, target,
    EvalRv.shrBorrowLoan rfl hpl hβ hαβ hpe_eval
      hrel_c hal_c rfl,
    ?_, rfl, ToBC.shrBorrow rfl rfl⟩
  exact ⟨by
    simpa [target, Env.consAnonList] using hwfTarget, hanon⟩

theorem rvalue_core_sim {Δ : TyVarCtx} {Γ : LftCtx} {Ω : Env} {rv : BC.Rvalue}
    {τ : BC.Value} {Ω_r' : BC.Env}
    (hbc : BC.EvalRv D Δ.toBC Γ Ω.toBC rv τ Ω_r')
    (hinv : Env.CoreSimInvariant D Δ Γ [] Ω)
    (hD : D.WellFormed) :
    CoreRvSim D Δ Γ Ω rv τ Ω_r' := by
  cases hbc with
  | op hrv ho =>
      subst hrv
      exact rvOp_sim (operand_core_sim ho hinv)
  | mutBorrow hrv hacc hcompat hwfτ hβ hαβ hwr hτ =>
      subst hrv
      subst hτ
      exact rvMutBorrow_sim hinv hacc hcompat hwfτ hβ hαβ hwr
  | shrBorrowFresh hrv hacc hβ hαβ hsub hss hal_l hal_c hwr hτ =>
      subst hrv
      subst hτ
      exact rvShrBorrowFresh_sim hinv hacc hβ hαβ
        hsub hss hal_l hal_c hwr hD
  | shrBorrowBorrow hrv hacc hβ hαβ hproj hss hal_c hτ hΩ =>
      subst hrv
      subst hτ
      subst hΩ
      exact rvShrBorrowBorrow_sim hinv hacc hβ hαβ hproj hss hal_c
  | shrBorrowLoan hrv hacc hβ hαβ hproj hss hal_c hτ hΩ =>
      subst hrv
      subst hτ
      subst hΩ
      exact rvShrBorrowLoan_sim hinv hacc hβ hαβ hproj hss hal_c
  | boolNeg hrv ho hτ =>
      subst hrv
      subst hτ
      exact rvBoolNeg_sim hinv ho
  | u32Add hrv ho₁ ho₂ hτ =>
      subst hrv
      subst hτ
      exact rvU32Add_sim hinv ho₁ ho₂
  | new hrv ho hτ =>
      subst hrv
      subst hτ
      exact rvNew_sim hinv ho

end BorrowCheck.LLBCA
