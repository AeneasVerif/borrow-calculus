module

public import BorrowCheck.LLBCA.Proofs.Sim.Operand
public import BorrowCheck.LLBCA.Proofs.Sim.Rvalue.SharedAccess
public import BorrowCheck.LLBCA.Proofs.Sim.Rvalue.SharedNormalize
public import BorrowCheck.LLBCA.Proofs.Sim.Rvalue.MutBorrowReloc
public import BorrowCheck.LLBCA.Proofs.Sim.Rvalue.SharedReloc

@[expose] public section

namespace BorrowCheck.LLBCA

open BorrowCheck.BC (LftCtx LftLive LftGe)

/-- The value held at the head of a simulation environment is well formed and
    all its lifetimes are live in the *same* `Γ`, so it can never be a mutable
    loan hidden from the BC view; and WF-CYCLE — the head is read at the
    `cycle`-free path `⟨0, []⟩` — rules out a hidden *cyclic* mutable loan, whose
    optional lifetime escapes the dead/live clash. -/
theorem Env.SimInvariant.head_hiddenMutLoan_elim {Δ : TyVarCtx}
    {Γ : LftCtx} {Ω : Env} {v : Value} {τ : BC.Value}
    (hinv : Env.SimInvariant D Δ Γ [v] Ω)
    (hhidden : v.HiddenMutLoan τ ∨ v.HiddenCyclicMutLoan τ) :
    False :=
  hiddenLoan_absurd (Ω := Env.consAnonList [v] Ω) (π := ⟨0, []⟩)
    hinv.1.1.lftWf hinv.2 (by simp)
    (EnvRead.base rfl (.base rfl rfl))
    (hinv.1.1.bindingsWf (⟨.anon, .bot (.lit .bool)⟩, v)
      (by simp [Env.consAnonList, Env.consAnon]))
    (hinv.1.1.allLive (⟨.anon, .bot (.lit .bool)⟩, v)
      (by simp [Env.consAnonList, Env.consAnon]))
    hhidden

theorem toBC_lit_inv {v : Value} {τ_lit : BC.Literal.Ty}
    (h : ToBC v (.lit τ_lit)) :
    (∃ lv : Literal, v = .lit lv ∧ lv.toType = .lit τ_lit) ∨
    (v.HiddenMutLoan (.lit τ_lit) ∨ v.HiddenCyclicMutLoan (.lit τ_lit)) := by
  cases h with
  | lit hv hτ => exact Or.inl ⟨_, hv, hτ.symm⟩
  | mutLoanHidden hv hτ =>
      exact Or.inr (Or.inl ⟨_, _, _, _, _, hv, hτ.symm⟩)
  | cyclicMutLoanHidden hv hτ =>
      exact Or.inr (Or.inr ⟨_, _, _, _, hv, hτ.symm⟩)
  | cyclicMutLoanVisible _ hτ => simp at hτ
  | cyclicMutBorrow _ hτ => simp at hτ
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
      simp only [reduceCtorEq] at *
  | cons =>
      simp only [reduceCtorEq] at *

theorem simInvariant_tail_lit {Δ : TyVarCtx} {Γ : LftCtx} {Ω : Env}
    {lv : Literal}
    (h : Env.SimInvariant D Δ Γ [.lit lv] Ω) :
    Env.SimInvariant D Δ Γ [] Ω := by
  obtain ⟨⟨hwf, hanon⟩, hclosed⟩ := h
  refine ⟨⟨?_, hanon⟩, ?_⟩
  · simpa [Env.consAnonList] using
      wf_tail_loanFree hwf (by simp [Value.loans])
  · intro π_l vis ℓ α τ_f τs hread
    exact (Env.ClosedCycles.tail_consAnonList
      (held := [Value.lit lv]) hclosed) hread

theorem rvOp_sim {Δ : TyVarCtx} {Γ : LftCtx} {Ω : Env} {o : BC.Operand}
    {τ : BC.Value} {Ω_r' : BC.Env}
    (h : OpSim D Δ Γ Ω o τ Ω_r') :
    RvSim D Δ Γ Ω (.op o) τ Ω_r' := by
  obtain ⟨Ω', v, he, hinv, _, hΩ, hto⟩ := h
  exact ⟨Ω', v, EvalRv.op rfl he, hinv, hΩ, hto⟩

theorem rvBoolNeg_sim {Δ : TyVarCtx} {Γ : LftCtx} {Ω : Env} {o : BC.Operand}
    {Ω_r' : BC.Env}
    (hinv : Env.SimInvariant D Δ Γ [] Ω) (hacyc : Ω.BorrowDepAcyclic)
    (ho : BC.EvalOp D Δ.toBC Γ Ω.toBC o (.lit .bool) Ω_r') :
    RvSim D Δ Γ Ω (.unOp .neg o) (.lit .bool) Ω_r' := by
  obtain ⟨Ω', v, he, hinv', _, hΩ, hto⟩ :=
    operand_sim ho hinv hacyc
  obtain ⟨lv, hv, hty⟩ :=
    (toBC_lit_inv hto).resolve_right
      (Env.SimInvariant.head_hiddenMutLoan_elim hinv')
  subst hv
  obtain ⟨b, rfl⟩ : ∃ b, lv = .bool b := by
    cases lv with
    | bool b => exact ⟨b, rfl⟩
    | u32 _ => simp [BC.Literal.Val.toType, BC.Literal.Val.ty] at hty
    | i32 _ => simp [BC.Literal.Val.toType, BC.Literal.Val.ty] at hty
  obtain ⟨⟨hwf, hanon⟩, hclosed'⟩ := hinv'
  have hwfΩ : Env.WellFormedAndLive D Δ Γ Ω' := by
    simpa [Env.consAnonList] using
      wf_tail_loanFree hwf (by simp [Value.loans])
  refine ⟨Ω', .lit (.bool (!b)), EvalRv.boolNeg rfl he rfl,
    ?_, hΩ, ToBC.lit rfl rfl⟩
  refine ⟨⟨?_, hanon⟩, ?_⟩
  · simpa [Env.consAnonList] using
      wf_consAnon_loanFree hwfΩ rfl (by trivial) (by trivial)
  · intro π_l vis ℓ α τ_f τs hread
    exact Env.ClosedCycles.consAnon (w := Value.lit (.bool (!b)))
      hclosed'.tail_consAnonList Value.ClosedCycles.lit hread

theorem rvU32Add_sim {Δ : TyVarCtx} {Γ : LftCtx} {Ω : Env}
    {o₁ o₂ : BC.Operand} {Ω_r₁ Ω_r' : BC.Env}
    (hinv : Env.SimInvariant D Δ Γ [] Ω) (hacyc : Ω.BorrowDepAcyclic)
    (ho₁ : BC.EvalOp D Δ.toBC Γ Ω.toBC o₁ (.lit .u32) Ω_r₁)
    (ho₂ : BC.EvalOp D Δ.toBC Γ Ω_r₁ o₂ (.lit .u32) Ω_r') :
    RvSim D Δ Γ Ω (.binOp .add o₁ o₂) (.lit .u32) Ω_r' := by
  obtain ⟨Ω₁, v₁, he₁, hinv₁, hacyc₁, hΩ₁, hto₁⟩ :=
    operand_sim ho₁ hinv hacyc
  obtain ⟨lv₁, hv₁, hty₁⟩ :=
    (toBC_lit_inv hto₁).resolve_right
      (Env.SimInvariant.head_hiddenMutLoan_elim hinv₁)
  subst hv₁
  obtain ⟨n, rfl⟩ : ∃ n, lv₁ = .u32 n := by
    cases lv₁ with
    | u32 n => exact ⟨n, rfl⟩
    | bool _ => simp [BC.Literal.Val.toType, BC.Literal.Val.ty] at hty₁
    | i32 _ => simp [BC.Literal.Val.toType, BC.Literal.Val.ty] at hty₁
  have hinv₁' := simInvariant_tail_lit hinv₁
  have hacyc₁' : Ω₁.BorrowDepAcyclic :=
    Env.BorrowDepAcyclic.tail_consAnonList (held := [Value.lit (.u32 n)])
      hacyc₁
  rw [← hΩ₁] at ho₂
  obtain ⟨Ω₂, v₂, he₂, hinv₂, _, hΩ₂, hto₂⟩ :=
    operand_sim ho₂ hinv₁' hacyc₁'
  obtain ⟨lv₂, hv₂, hty₂⟩ :=
    (toBC_lit_inv hto₂).resolve_right
      (Env.SimInvariant.head_hiddenMutLoan_elim hinv₂)
  subst hv₂
  obtain ⟨m, rfl⟩ : ∃ m, lv₂ = .u32 m := by
    cases lv₂ with
    | u32 m => exact ⟨m, rfl⟩
    | bool _ => simp [BC.Literal.Val.toType, BC.Literal.Val.ty] at hty₂
    | i32 _ => simp [BC.Literal.Val.toType, BC.Literal.Val.ty] at hty₂
  obtain ⟨⟨hwf₂, hanon₂⟩, hclosed₂⟩ := hinv₂
  have hwfΩ₂ : Env.WellFormedAndLive D Δ Γ Ω₂ := by
    simpa [Env.consAnonList] using
      wf_tail_loanFree hwf₂ (by simp [Value.loans])
  refine ⟨Ω₂, .lit (.u32 (n + m)),
    EvalRv.u32Add rfl he₁ he₂ rfl, ?_, hΩ₂, ToBC.lit rfl rfl⟩
  refine ⟨⟨?_, hanon₂⟩, ?_⟩
  · simpa [Env.consAnonList] using
      wf_consAnon_loanFree hwfΩ₂ rfl (by trivial) (by trivial)
  · intro π_l vis ℓ α τ_f τs hread
    exact Env.ClosedCycles.consAnon (w := Value.lit (.u32 (n + m)))
      hclosed₂.tail_consAnonList Value.ClosedCycles.lit hread

theorem rvNew_sim {Δ : TyVarCtx} {Γ : LftCtx} {Ω : Env} {o : BC.Operand}
    {τ : BC.Value} {Ω_r' : BC.Env}
    (hinv : Env.SimInvariant D Δ Γ [] Ω) (hacyc : Ω.BorrowDepAcyclic)
    (ho : BC.EvalOp D Δ.toBC Γ Ω.toBC o τ Ω_r') :
    RvSim D Δ Γ Ω (.new o) (.box τ) Ω_r' := by
  obtain ⟨Ω', v, he, hinv', _, hΩ, hto⟩ :=
    operand_sim ho hinv hacyc
  obtain ⟨⟨hwf, hanon⟩, hclosed'⟩ := hinv'
  refine ⟨Ω', .box v, EvalRv.new rfl he rfl,
    ⟨⟨by simpa [Env.consAnonList] using wf_consAnon_box hwf, hanon⟩, ?_⟩,
    hΩ, ToBC.box rfl hto rfl⟩
  intro π_l vis ℓ α τ_f τs hread
  exact Env.ClosedCycles.consAnon (w := Value.box v)
    hclosed'.tail_consAnonList
    (Value.ClosedCycles.box hclosed'.head_consAnon) hread

theorem rvMutBorrow_sim {Δ : TyVarCtx} {Γ : LftCtx} {Ω : Env} {p : BC.Place}
    {τ_p τ_c : BC.Value} {π : BC.Path} {α β : Lifetime}
    {Ω_r' : BC.Env}
    (hinv : Env.SimInvariant D Δ Γ [] Ω)
    (hacc : BC.EnvAccess Γ Ω.toBC p .mut τ_c π)
    (hcompat : BC.Compat D τ_p τ_c)
    (hwfτ : BC.Value.AllValidLifetimes Γ τ_p)
    (hβ : LftLive Γ β) (hαβ : LftGe Γ (some α) (some β))
    (hwr : BC.EnvWrite Ω.toBC π (.mutLoan (some α) τ_p) Ω_r') :
    RvSim D Δ Γ Ω (.mutBorrow p)
      (.mutBorrow (some β) τ_p τ_c) Ω_r' := by
  obtain ⟨⟨hwfHeld, hanon⟩, hclosed⟩ := hinv
  have hwf : Env.WellFormedAndLive D Δ Γ Ω := by
    simpa [Env.consAnonList] using hwfHeld
  obtain ⟨i, Pi⟩ := π
  obtain ⟨v_c, i_l, hpl, hto, hal, hup⟩ :=
    access_toBC_mut hwf hclosed hacc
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
  have hnc : PathElem.cycle ∉ BC.PathElems.toLLBCA Pi :=
    BC.PathElems.cycle_not_mem_toLLBCA Pi
  refine ⟨⟨?_, hanon.write_place hpl hnc hwrite⟩, ?_⟩
  · simpa [Env.consAnonList, target, WellFormedVal] using
      BorrowCheck.LLBCA.wf_mutBorrow_relocate
        hwf hpl hto hwfτ hcompat
        hα hβ hαβ hfresh hwrite hup
        (BC.PathElems.bot_not_mem_toLLBCA Pi) hnc
  · have hmove :
        Env.ClosedCycles (Env.consAnon v_c Ω') :=
      Env.ClosedCycles.movePlace hclosed hpl hnc hwrite
        Value.ClosedCycles.mutLoan
    intro π_l vis ℓ' α' τ_f τs hread
    exact Env.ClosedCycles.consAnon (w := target)
      hmove.tail_consAnon
      (Value.ClosedCycles.mutBorrow hmove.head_consAnon) hread

theorem rvShrBorrowFresh_sim {Δ : TyVarCtx} {Γ : LftCtx} {Ω : Env} {p : BC.Place}
    {τ_a τ_l τ_c : BC.Value} {π : BC.Path} {α β : Lifetime}
    {Ω_r' : BC.Env}
    (hinv : Env.SimInvariant D Δ Γ [] Ω)
    (hacc : BC.EnvAccess Γ Ω.toBC p .noShrDeref τ_a π)
    (hβ : LftLive Γ β) (hαβ : LftGe Γ (some α) (some β))
    (hsub : BC.Subtype D Δ.toBC Γ τ_a τ_l)
    (hss : BC.SharedSubtype D Δ.toBC Γ τ_l τ_c)
    (hal_l : BC.Value.AllValidLifetimes Γ τ_l)
    (hal_c : BC.Value.AllValidLifetimes Γ τ_c)
    (hwr : BC.EnvWrite Ω.toBC π (.shrLoan (some α) τ_l) Ω_r')
    (hD : D.WellFormed) :
    RvSim D Δ Γ Ω (.shrBorrow p) (.shrBorrow (some β) τ_c) Ω_r' := by
  obtain ⟨⟨hwfHeld, hanon⟩, hclosed⟩ := hinv
  have hwf : Env.WellFormedAndLive D Δ Γ Ω := by
    simpa [Env.consAnonList] using hwfHeld
  obtain ⟨i, Pi⟩ := π
  obtain ⟨v_a, i_l, hpl, hto_a, hal_a, hup⟩ :=
    BorrowCheck.LLBCA.access_toBC_noShrDeref
      hwf hclosed hacc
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
    writeExists_of_place_shared hclosed hpl
      (.shrLoan ℓ (some α) v_l)
  have hα : LftLive Γ α :=
    hwf.lftWf.live_of_ge hβ hαβ
  have hwf' : Env.WellFormedAndLive D Δ Γ Ω' :=
    sharedLoan_write_preserves
      hwf hclosed hpl hsub_l hal_v_l hmut_l hshared_l
      hα hfreshΩ hfreshValue hwrite hup
      (BC.PathElems.bot_not_mem_toLLBCA Pi)
      (BC.PathElems.var_not_mem_toLLBCA Pi)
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
    exact ⟨⟨i_l, BC.PathElems.toLLBCA Pi⟩,
      ⟨i_l, BC.PathElems.toLLBCA Pi ++ [PathElem.loan]⟩,
      some α, v_l, v_l,
      hwrite.read_written, hαβ,
      PlaceEval.base rfl rfl, hrel_l⟩
  refine ⟨Ω', target,
    EvalRv.shrBorrowFresh rfl hpl hβ hαβ
      hsub_l hrel_l hal_v_l hal_c hfreshΩ
      hfreshValue hwrite rfl,
    ?_,
    envWrite_toBC_noShrDeref
      hclosed hpl hacc hwrite hwr
      (ToBC.shrLoan rfl hto_l rfl)
      (fun q hq => Value.WellFormed.consIndexed _ (hwf.bindingsWf q hq)),
    ToBC.shrBorrow rfl rfl⟩
  refine ⟨⟨by
    simpa [Env.consAnonList, target] using hwfResult,
    hanon.write_place_shared hclosed hpl hwrite⟩, ?_⟩
  have hreadPl : EnvRead Ω ⟨i_l, BC.PathElems.toLLBCA Pi⟩ v_a :=
    place_noShrDeref_envRead hclosed hpl
  have hccA : Value.ClosedCycles v_a :=
    Env.ClosedCycles.envRead hclosed hreadPl
      (BC.PathElems.cycle_not_mem_toLLBCA Pi)
  have hclosed' : Env.ClosedCycles Ω' :=
    Env.ClosedCycles.envWrite hclosed hwrite
      (Value.ClosedCycles.shrLoan (hsub_l.closedCycles hccA))
      (BC.PathElems.cycle_not_mem_toLLBCA Pi)
  intro π_l vis ℓ' α' τ_f τs hread
  exact Env.ClosedCycles.consAnon (w := target) hclosed'
    Value.ClosedCycles.shrBorrow hread

theorem rvShrBorrowBorrow_sim {Δ : TyVarCtx} {Γ : LftCtx} {Ω : Env} {p : BC.Place}
    {P : BC.Projs} {α β : Lifetime} {τ_l τ_a τ_c : BC.Value}
    {π_b : BC.Path} {Pi : BC.PathElems}
    (hinv : Env.SimInvariant D Δ Γ [] Ω) (hacyc : Ω.BorrowDepAcyclic)
    (hacc : BC.EnvAccess Γ Ω.toBC p .immut
      (.shrBorrow (some α) τ_l) π_b)
    (hβ : LftLive Γ β) (hαβ : LftGe Γ (some α) (some β))
    (hproj : BC.Access Γ τ_l P (.deref β) τ_a Pi)
    (hss : BC.SharedSubtype D Δ.toBC Γ τ_a τ_c)
    (hal_c : BC.Value.AllValidLifetimes Γ τ_c) :
    RvSim D Δ Γ Ω (.shrBorrow (p ++ .deref :: P))
      (.shrBorrow (some β) τ_c) Ω.toBC := by
  obtain ⟨⟨hwfHeld, hanon⟩, hclosed⟩ := hinv
  have hwf : Env.WellFormedAndLive D Δ Γ Ω := by
    simpa [Env.consAnonList] using hwfHeld
  obtain ⟨v, π₀, ρ₀, hpl₀, hrel₀, hread₀, hal₀⟩ :=
    access_shared hwf hacyc hacc
  have halAccess := access_toBC_allLive hwf hacc
  have hαlive : LftLive Γ α := by
    have h := halAccess.1
    change LftLive Γ α at h
    exact h
  obtain ⟨ℓ, P_b, α₀, τ₀, currentα, τ_b,
      π_b', ρ_b, π_l, π_a, γ, v_l, v_a,
      hpl, _, hα₀α, hread_b, hloan,
      hγα, hpePrefix, hrel_a⟩ :=
    hpl₀.normalize_sharedBorrow hwf hacyc hrel₀ hal₀ hαlive
  have hwfτl : BC.Value.WellFormed D Δ.toBC τ_l :=
    BC.Value.WellFormed.shrBorrow_iff.mp
      (hrel₀.wellFormed hwf.declsWf
        (hwf.wellFormed_of_envRead hread₀))
  have hwfτa : BC.Value.WellFormed D Δ.toBC τ_a :=
    hproj.wellFormed hwfτl
  have hα₀β : LftGe Γ (some α₀) (some β) :=
    BC.LftLe.trans hαβ hα₀α
  have hread_l :
      EnvRead Ω (π_l ++ [PathElem.loan]) v_l :=
    hloan.append
      (Read.shrLoan rfl rfl (Read.base rfl rfl))
  obtain ⟨ρ_a, hread_a⟩ :=
    hpePrefix.envRead_output hread_l
  obtain ⟨v_out, π', hpe, hrel_out, hal_out⟩ :=
    placeEval_shared_subtype hwf hacyc hproj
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
      PlaceEval Γ Ω (π_l ++ [PathElem.loan])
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
  refine ⟨⟨by
    simpa [Env.consAnonList, target] using hwfResult,
    hanon⟩, ?_⟩
  intro π_l vis ℓ' α' τ_f τs hread
  exact Env.ClosedCycles.consAnon (w := target) hclosed
    Value.ClosedCycles.shrBorrow hread

theorem rvShrBorrowLoan_sim {Δ : TyVarCtx} {Γ : LftCtx} {Ω : Env} {p : BC.Place}
    {P : BC.Projs} {α β : Lifetime} {τ_l τ_a τ_c : BC.Value}
    {π : BC.Path} {Pi : BC.PathElems}
    (hinv : Env.SimInvariant D Δ Γ [] Ω) (hacyc : Ω.BorrowDepAcyclic)
    (hacc : BC.EnvAccess Γ Ω.toBC p .noShrDeref
      (.shrLoan (some α) τ_l) π)
    (hβ : LftLive Γ β) (hαβ : LftGe Γ (some α) (some β))
    (hproj : BC.Access Γ τ_l P (.deref β) τ_a Pi)
    (hss : BC.SharedSubtype D Δ.toBC Γ τ_a τ_c)
    (hal_c : BC.Value.AllValidLifetimes Γ τ_c) :
    RvSim D Δ Γ Ω (.shrBorrow (p ++ P))
      (.shrBorrow (some β) τ_c) Ω.toBC := by
  obtain ⟨⟨hwfHeld, hanon⟩, hclosed⟩ := hinv
  have hwf : Env.WellFormedAndLive D Δ Γ Ω := by
    simpa [Env.consAnonList] using hwfHeld
  obtain ⟨i, Pi_p⟩ := π
  obtain ⟨v, i_l, hpl, hto, hal, _hup⟩ :=
    BorrowCheck.LLBCA.access_toBC_noShrDeref hwf hclosed hacc
  have hEl : EnvRead Ω ⟨i_l, BC.PathElems.toLLBCA Pi_p⟩ v :=
    place_noShrDeref_envRead hclosed hpl
  have hncl :
      PathElem.cycle ∉ (⟨i_l, BC.PathElems.toLLBCA Pi_p⟩ : Path).projs :=
    BC.PathElems.cycle_not_mem_toLLBCA Pi_p
  obtain ⟨ℓ, v_l, rfl, hto_l⟩ :=
    (toBC_shrLoan_inv hto).resolve_right
      (fun hhidden => hiddenLoan_absurd hwf.lftWf hclosed hncl hEl
        (hwf.wellFormed_of_envRead hEl)
        (hwf.allLive_of_envRead hEl) hhidden)
  have halAccess : BC.Value.AllValidLifetimes Γ (.shrLoan (some α) τ_l) :=
    toBC_allLive hal hto
  have hread_l :
      EnvRead Ω ((⟨i_l, BC.PathElems.toLLBCA Pi_p⟩ : Path) ++ [PathElem.loan]) v_l :=
    hEl.append (Read.shrLoan rfl rfl (Read.base rfl rfl))
  have hrel_l : SharedSubtypeVT D Δ Γ v_l τ_l := by
    rw [← hto_l.toBC_eq]
    exact (hwf.wellFormed_of_envRead hread_l).shared_toBC hwf.declsWf
  obtain ⟨v_out, π', hpe, hrel_out, hal_out⟩ :=
    placeEval_shared_subtype hwf hacyc hproj
      (.deref β rfl rfl) v_l hrel_l
      P rfl τ_l rfl
      ((⟨i_l, BC.PathElems.toLLBCA Pi_p⟩ : Path) ++ [PathElem.loan])
      ((⟨i_l, BC.PathElems.toLLBCA Pi_p⟩ : Path) ++ [PathElem.loan])
      (hwf.allLive_read hread_l) halAccess.2 hread_l
  have hrel_c :=
    SharedSubtypeVT.trans hwf.declsWf
      (hwf.wellFormed_of_envRead
        (hpe.envRead_output hread_l).choose_spec)
      hrel_out hss
  obtain ⟨π_eval, hpe_eval⟩ :=
    hpe.rebase ((⟨i_l, BC.PathElems.toLLBCA Pi_p⟩ : Path) ++ [PathElem.loan])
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
      ⟨⟨i_l, BC.PathElems.toLLBCA Pi_p⟩, π', some α, v_l, v_out, hEl,
        hαβ, hpe, hrel_c⟩
  refine ⟨Ω, target,
    EvalRv.shrBorrowLoan rfl hpl hβ hαβ hpe_eval
      hrel_c hal_c rfl,
    ?_, rfl, ToBC.shrBorrow rfl rfl⟩
  refine ⟨⟨by
    simpa [target, Env.consAnonList] using hwfTarget, hanon⟩, ?_⟩
  intro π_l vis ℓ' α' τ_f' τs' hread
  exact Env.ClosedCycles.consAnon (w := target) hclosed
    Value.ClosedCycles.shrBorrow hread

theorem rvalue_sim {Δ : TyVarCtx} {Γ : LftCtx} {Ω : Env} {rv : BC.Rvalue}
    {τ : BC.Value} {Ω_r' : BC.Env}
    (hbc : BC.EvalRv D Δ.toBC Γ Ω.toBC rv τ Ω_r')
    (hinv : Env.SimInvariant D Δ Γ [] Ω) (hacyc : Ω.BorrowDepAcyclic)
    (hD : D.WellFormed) :
    RvSim D Δ Γ Ω rv τ Ω_r' := by
  cases hbc with
  | op hrv ho =>
      subst hrv
      exact rvOp_sim (operand_sim ho hinv hacyc)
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
      exact rvShrBorrowBorrow_sim hinv hacyc hacc hβ hαβ hproj hss hal_c
  | shrBorrowLoan hrv hacc hβ hαβ hproj hss hal_c hτ hΩ =>
      subst hrv
      subst hτ
      subst hΩ
      exact rvShrBorrowLoan_sim hinv hacyc hacc hβ hαβ hproj hss hal_c
  | boolNeg hrv ho hτ =>
      subst hrv
      subst hτ
      exact rvBoolNeg_sim hinv hacyc ho
  | u32Add hrv ho₁ ho₂ hτ =>
      subst hrv
      subst hτ
      exact rvU32Add_sim hinv hacyc ho₁ ho₂
  | new hrv ho hτ =>
      subst hrv
      subst hτ
      exact rvNew_sim hinv hacyc ho

end BorrowCheck.LLBCA

end
