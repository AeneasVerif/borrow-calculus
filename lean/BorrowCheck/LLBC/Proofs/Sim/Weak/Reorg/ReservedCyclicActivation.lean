module

public import BorrowCheck.LLBC.Proofs.Sim.Weak.Reorg.RuntimeSequence
public import BorrowCheck.LLBCA.Proofs.Sim.Reorg.EndLifetimes.Transform.TransformReservedCyclicActivate

@[expose] public section

namespace BorrowCheck.LLBCA

theorem Env.activateCyclic_weak
    {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : BC.LftCtx} {Ω Ω' : Env}
    {π_l : Path} {P : PathElems} {res res_b vis : Bool} {ℓ : LoanId} {α₀ α_b β₀ : Lifetime}
    {β_l α_l β_b : Option Lifetime} {p_l f_l p_b f_b_0 f_b : BC.Value} {ts_l ts_b : List BC.Value}
    {Α_c : BC.LftSet} {current cut : Value}
    (hs : Ω.WeakWellFormed D Δ Γ)
    (hloan : EnvRead Ω π_l (.resLoan res ℓ α₀ α_l p_l current vis β₀ β_l f_l ts_l))
    (hborrow : Read current P (.resBorrow res_b ℓ α₀ α_b p_b ts_b β₀ β_b f_b_0 f_b))
    (hcut : Write current P
      (if res_b then
        .activatedResBorrow (some α_b) (latestFuture p_b ts_b) β_b f_b
          (.cyclicResBorrow ℓ Α_c β₀ β_b f_b_0 f_b p_b ts_b)
      else .cyclicResBorrow ℓ Α_c β₀ β_b f_b_0 f_b p_b ts_b) cut)
    (hwrite : EnvWrite Ω π_l
      (if res then .activatedResLoan α_l p_l cut.toBC β_l (latestFuture f_l ts_l)
        (.activationCyclicResLoan vis ℓ Α_c β₀ β_l f_l ts_l cut)
      else .activationCyclicResLoan vis ℓ Α_c β₀ β_l f_l ts_l cut) Ω') :
    Ω'.WeakWellFormed D Δ Γ := by
  have hwLoan := hs.read hloan
  have hwBorrow := hwLoan.1.read hborrow
  have hcutImage :
      (if res_b then
        Value.activatedResBorrow (some α_b) (latestFuture p_b ts_b) β_b f_b
          (.cyclicResBorrow ℓ Α_c β₀ β_b f_b_0 f_b p_b ts_b)
      else .cyclicResBorrow ℓ Α_c β₀ β_b f_b_0 f_b p_b ts_b).toBC =
      (Value.resBorrow res_b ℓ α₀ α_b p_b ts_b β₀ β_b f_b_0 f_b).toBC := by
    cases res_b with
    | false => simp only [Bool.false_eq_true, ↓reduceIte, Value.toBC]
    | true => simp only [↓reduceIte, Value.toBC]; rfl
  have hto := hcut.toBC_congr hborrow hcutImage
  have hnewBorrow :
      (if res_b then
        Value.activatedResBorrow (some α_b) (latestFuture p_b ts_b) β_b f_b
          (.cyclicResBorrow ℓ Α_c β₀ β_b f_b_0 f_b p_b ts_b)
      else .cyclicResBorrow ℓ Α_c β₀ β_b f_b_0 f_b p_b ts_b).WeakWellFormed D Δ := by
    cases res_b with
    | false => exact ⟨hwBorrow.1.symm, hwBorrow.2.2.1, hwBorrow.2.2.2.1, hwBorrow.2.2.2.2.1,
          hwBorrow.2.1, hwBorrow.2.2.2.2.2⟩
    | true =>
        refine ⟨?_, ⟨hwBorrow.1.symm, hwBorrow.2.2.1, hwBorrow.2.2.2.1, hwBorrow.2.2.2.2.1,
          hwBorrow.2.1, hwBorrow.2.2.2.2.2⟩, ?_⟩
        · simpa only [Value.toBC, Option.bind_eq_bind, Option.bind_some, Option.pure_def] using hwBorrow.toBCWF
        · exact .refl (by simp [Value.toBC])
  have hwCut := hcut.weakWellFormed hs.declsWf hs.tyVarsWf hwLoan.1 hnewBorrow hborrow
    (.refl hcutImage.symm)
  have hnewLoan : (Value.activationCyclicResLoan vis ℓ Α_c β₀ β_l f_l ts_l cut).WeakWellFormed D Δ :=
    Value.activationCyclicResLoan_weakWellFormed hwCut hwLoan.2.2.2.2
  have hrootImage :
      (if res then Value.activatedResLoan α_l p_l cut.toBC β_l (latestFuture f_l ts_l)
        (.activationCyclicResLoan vis ℓ Α_c β₀ β_l f_l ts_l cut)
      else .activationCyclicResLoan vis ℓ Α_c β₀ β_l f_l ts_l cut).toBC =
      (Value.resLoan res ℓ α₀ α_l p_l current vis β₀ β_l f_l ts_l).toBC := by
    cases res with
    | false =>
        cases vis with
        | false => simp [Value.toBC]
        | true => simp [Value.toBC]
    | true => simp [Value.toBC, hto]
  have hwRoot : (if res then Value.activatedResLoan α_l p_l cut.toBC β_l (latestFuture f_l ts_l)
        (.activationCyclicResLoan vis ℓ Α_c β₀ β_l f_l ts_l cut)
      else .activationCyclicResLoan vis ℓ Α_c β₀ β_l f_l ts_l cut).WeakWellFormed D Δ := by
    cases res with
    | false => exact hnewLoan
    | true =>
        refine ⟨?_, hnewLoan, ?_⟩
        · simpa only [Value.toBC, hto] using hwLoan.toBCWF
        · cases vis with
          | true => exact .refl (by simp)
          | false =>
              change BC.Compat D (Value.activationCyclicResLoan false ℓ Α_c β₀ β_l f_l ts_l cut).toBC
                (.mutLoan β_l (latestFuture f_l ts_l))
              simp only [Value.activationCyclicResLoan_toBC, Bool.false_eq_true, ↓reduceIte]
              exact (BC.Compat.mutLoan rfl (.refl rfl)).symm
  have hb := hwrite.weak_bindings hs.declsWf hs.tyVarsWf hs.bindingsWf hwRoot hloan
    (.refl hrootImage.symm)
  have hborrowEnv := hloan.append (.resLoan rfl rfl hborrow)
  refine ⟨hs.declsWf, hs.tyVarsWf, hb, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro π π' k v v' hr hr' hi hi'
    obtain ⟨ρ, u, hu, hid, hpath⟩ :=
      activation_owner_origin hloan hborrow hcut hto hwrite (side := true) hr hi
    obtain ⟨ρ', u', hu', hid', hpath'⟩ :=
      activation_owner_origin hloan hborrow hcut hto hwrite (side := true) hr' hi'
    have he := hs.loanUnique hu hu' hid hid'
    subst ρ'
    exact hpath'.trans hpath.symm
  · intro π π' k v v' hr hr' hi hi'
    obtain ⟨ρ, u, hu, hid, hpath⟩ :=
      activation_owner_origin hloan hborrow hcut hto hwrite (side := false) hr hi
    obtain ⟨ρ', u', hu', hid', hpath'⟩ :=
      activation_owner_origin hloan hborrow hcut hto hwrite (side := false) hr' hi'
    have he := hs.borrowUnique hu hu' hid hid'
    subst ρ'
    exact hpath'.trans hpath.symm
  · intro π vis₀ k a₀ a f ts hr
    rcases Env.activateCyclic_endpoint_origin hloan hborrow hcut hto hwrite hr
        (by simp [Value.activationEndpoint]) with he | he | ⟨ρ, u, hu, he⟩
    · cases he
    · cases he
    · have huEq := Value.activationEndpoint_mutLoan he
      subst u
      obtain ⟨π_b, b₀, b, p₀, p, c, hbr, hc⟩ := hs.mlToMb hu
      rcases hbr with hbr | ⟨τ_c, hβ, hbr⟩
      · obtain ⟨ρ_b, after, hbr', he'⟩ :=
          Env.activateCyclic_endpoint_target hloan hborrow hcut hto hwrite hbr
            (by intro he; cases he) (by intro he; cases he)
        obtain ⟨c', rfl, -⟩ := Value.activationEndpoint_mutBorrow he'
        exact ⟨ρ_b, b₀, b, p₀, p, c', Or.inl hbr', hc⟩
      · obtain ⟨ρ_b, after, hbr', he'⟩ :=
          Env.activateCyclic_endpoint_target hloan hborrow hcut hto hwrite hbr
            (by intro he; cases he) (by intro he; cases he)
        obtain ⟨c', rfl, -⟩ := Value.activationEndpoint_pinnedMutBorrow he'
        exact ⟨ρ_b, b₀, b, p₀, p, c', Or.inr ⟨τ_c, hβ, hbr'⟩, hc⟩
  · intro π k b₀ b p₀ p c hr
    rcases Env.activateCyclic_endpoint_origin hloan hborrow hcut hto hwrite hr
        (by simp [Value.activationEndpoint]) with he | he | ⟨ρ, u, hu, he⟩
    · cases he
    · cases he
    · obtain ⟨c₀, rfl, hc₀⟩ := Value.activationEndpoint_mutBorrow he
      obtain ⟨π_l, vis₀, a₀, a, f, ts, hl, hc⟩ := hs.mbToMl hu
      obtain ⟨ρ_l, after, hl', he'⟩ :=
        Env.activateCyclic_endpoint_target hloan hborrow hcut hto hwrite hl
          (by intro he; cases he) (by intro he; cases he)
      have hafter := Value.activationEndpoint_mutLoan he'
      subst after
      exact ⟨ρ_l, vis₀, a₀, a, f, ts, hl', hc⟩
  · intro π vis₀ k A a f ts hr
    rcases Env.activateCyclic_endpoint_origin hloan hborrow hcut hto hwrite hr
        (by simp [Value.activationEndpoint]) with he | he | ⟨ρ, u, hu, he⟩
    · cases he
    · cases he
    · have huEq := Value.activationEndpoint_cyclicMutLoan he
      subst u
      obtain ⟨π_b, b, p₀, p, c₀, c, body, hbr, hc⟩ := hs.cmlToCmb hu
      obtain ⟨ρ_b, after, hbr', he'⟩ :=
        Env.activateCyclic_endpoint_target hloan hborrow hcut hto hwrite hbr
          (by intro he; cases he) (by intro he; cases he)
      obtain ⟨body', rfl, hc'⟩ := Value.activationEndpoint_cyclicMutBorrow he'
      exact ⟨ρ_b, b, p₀, p, c₀, c, body', hbr', by simpa only [CompatType, hc'] using hc⟩
  · intro π k A b p₀ p c₀ c body hr
    rcases Env.activateCyclic_endpoint_origin hloan hborrow hcut hto hwrite hr
        (by simp [Value.activationEndpoint]) with he | he | ⟨ρ, u, hu, he⟩
    · cases he
    · cases he
    · obtain ⟨body₀, rfl, hc₀⟩ := Value.activationEndpoint_cyclicMutBorrow he
      obtain ⟨π_l, vis₀, a, f, ts, hl, hc⟩ := hs.cmbToCml hu
      obtain ⟨ρ_l, after, hl', he'⟩ :=
        Env.activateCyclic_endpoint_target hloan hborrow hcut hto hwrite hl
          (by intro he; cases he) (by intro he; cases he)
      have hafter := Value.activationEndpoint_cyclicMutLoan he'
      subst after
      exact ⟨ρ_l, vis₀, a, f, ts, hl', by simpa only [CompatType, hc₀] using hc⟩

  · intros; rename_i hl hr
    rcases Env.activateCyclic_endpoint_origin hloan hborrow hcut hto hwrite hl
        (by simp [Value.activationEndpoint]) with he | he | ⟨ρ_l, vl, hl₀, he_l⟩
    · cases he
    · cases he
    · obtain ⟨c₀, rfl, hc⟩ := Value.activationEndpoint_resLoan he_l
      rcases Env.activateCyclic_endpoint_origin hloan hborrow hcut hto hwrite hr
          (by simp [Value.activationEndpoint]) with he | he | ⟨ρ_b, vb, hb₀, he_b⟩
      · cases he
      · cases he
      · have he := Value.activationEndpoint_resBorrow he_b
        subst vb
        exact hs.rlRbCompat hl₀ hb₀
  · intros; rename_i hl hr
    rcases Env.activateCyclic_endpoint_origin hloan hborrow hcut hto hwrite hl
        (by simp [Value.activationEndpoint]) with he | he | ⟨ρ_l, vl, hl₀, he_l⟩
    · cases he
      rcases Env.activateCyclic_endpoint_origin hloan hborrow hcut hto hwrite hr
          (by simp [Value.activationEndpoint]) with he | he | ⟨ρ_b, vb, hb₀, he_b⟩
      · cases he
      · cases he
        exact hs.rlRbCompat hloan hborrowEnv
      · have he := Value.activationEndpoint_cyclicResBorrow he_b
        subst vb
        have hpath := hs.borrowUnique hborrowEnv hb₀ rfl rfl
        rw [hpath] at hb₀
        have he := hborrowEnv.det hb₀
        cases he
    · cases he
    · obtain ⟨c₀, rfl, hc⟩ := Value.activationEndpoint_cyclicResLoan he_l
      rcases Env.activateCyclic_endpoint_origin hloan hborrow hcut hto hwrite hr
          (by simp [Value.activationEndpoint]) with he | he | ⟨ρ_b, vb, hb₀, he_b⟩
      · cases he
      · cases he
        have hpath := hs.loanUnique hloan hl₀ rfl rfl
        rw [hpath] at hl₀
        have he := hloan.det hl₀
        cases he
      · have he := Value.activationEndpoint_cyclicResBorrow he_b
        subst vb
        exact hs.crlCrbCompat hl₀ hb₀

end BorrowCheck.LLBCA

end
