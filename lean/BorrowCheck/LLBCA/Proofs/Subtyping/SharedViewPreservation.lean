import BorrowCheck.LLBCA.Proofs.Subtyping.SharedSubtypeTrans
import BorrowCheck.LLBCA.Proofs.Subtyping.ToBC

namespace BorrowCheck.LLBCA

open BorrowCheck.BC (LftCtx)

private theorem ctxLe_refl (Γ : LftCtx) : BC.Ctx.Le Γ Γ :=
  ⟨subset_rfl, fun _ hdead => BC.LftDead.mem hdead⟩

private theorem ctxLe_trans {Γ Δ Θ : LftCtx}
    (hΓΔ : BC.Ctx.Le Γ Δ) (hΔΘ : BC.Ctx.Le Δ Θ) :
    BC.Ctx.Le Γ Θ :=
  ⟨Set.Subset.trans hΓΔ.1 hΔΘ.1,
    fun x hdead => hΔΘ.lftDead (hΓΔ.2 x hdead)⟩

private theorem Value.WellFormed.subtype_of_le
    {Γ Δ : LftCtx} {Λ : Finset LoanId}
    {v v' : Value} (hΓΔ : BC.Ctx.Le Γ Δ)
    (hwf : v.WellFormed Δ)
    (hsub : Subtype Γ Λ v v') :
    v'.WellFormed Δ := by
  revert hwf
  apply Subtype.rec (t := hsub)
    (motive_1 := fun _ v v' _ =>
      v.WellFormed Δ → v'.WellFormed Δ)
    (motive_2 := fun _ _ _ _ => True)
  case refl =>
    intros
    subst_vars
    assumption
  case transRule =>
    intro Λ v₀ v₁ v₂ h₀₁ h₁₂ ih₀₁ ih₁₂ hwf
    exact ih₁₂ (ih₀₁ hwf)
  case mutBorrow =>
    intro Λ v v' ℓ α₀ α β τ_p τ'_p v_c v'_c
      hv hv' hα hpromise hsubInner ih hwf
    subst v
    subst v'
    rcases hwf with ⟨hlft, hcompat, hwfInner⟩
    exact ⟨BC.LftLe.trans (hΓΔ.lftLe hα) hlft,
      (hcompat.subtype hsubInner).compat
        (BC.Compat.symm hpromise.toCompat),
      ih hwfInner⟩
  case deadMutBorrow =>
    intro Λ v v' α β τ_p τ'_p τ_c τ'_c v_inner
      hv hv' hα hpromise hcurrent hwf
    subst v
    subst v'
    cases v_inner with
    | none =>
        exact ⟨BC.Compat.trans hpromise.toCompat
            (BC.Compat.trans hwf.1 hcurrent.toCompat),
          BC.LftDead.leDead hwf.2 (hΓΔ.lftLe hα)⟩
    | some v_inner =>
        have hbc : BC.Subtype Δ
            (.mutBorrow α τ_p τ_c) (.mutBorrow β τ'_p τ'_c) :=
          .mutBorrow rfl rfl (hΓΔ.lftLe hα)
            (hpromise.mono hΓΔ) (hcurrent.mono hΓΔ)
        exact ⟨BC.Compat.trans hpromise.toCompat
            (BC.Compat.trans hwf.1 hcurrent.toCompat),
          BC.LftDead.leDead hwf.2.1 (hΓΔ.lftLe hα),
          hwf.2.2.1.compat hbc.toCompat,
          hwf.2.2.2.1, hwf.2.2.2.2⟩
  case shrBorrow =>
    intro Λ v v' ℓ P α₀ τ₀ α β τ τ'
      hv hv' hα hshared hwf
    subst v
    subst v'
    exact ⟨BC.LftLe.trans (hΓΔ.lftLe hα) hwf.1,
      BC.SharedSubtype.trans hwf.2 (hshared.mono hΓΔ)⟩
  case deadShrBorrow =>
    intro Λ v v' α β τ τ' v_inner hv hv' hα hshared hwf
    subst v
    subst v'
    cases v_inner with
    | none => exact BC.LftDead.leDead hwf (hΓΔ.lftLe hα)
    | some v_inner =>
        exact ⟨BC.LftDead.leDead hwf.1 (hΓΔ.lftLe hα),
          hwf.2.1.compat
            (BC.Compat.shrBorrow rfl rfl hshared.toCompat),
          hwf.2.2.1, hwf.2.2.2⟩
  case mutLoan =>
    intro Λ v v' ℓ α₀ α β τ_f τs τs'
      hv hv' hα hprefix hseq hwf
    subst v
    subst v'
    exact ⟨BC.LftLe.trans hwf.1 (hΓΔ.lftLe hα),
      hseq.mono hΓΔ⟩
  case virtualMutLoan =>
    intro Λ v v' v_inner v'_inner α₀ α β τ_f τ_v
      τs τs' hv hv' hα hprefix hsubInner hseq hto hbase
      hforget ih _ hwf
    subst v
    subst v'
    exact ⟨ih hwf.1,
      BC.LftLe.trans hwf.2.1 (hΓΔ.lftLe hα),
      ⟨τ_v, hto, hbase.mono (hΓΔ.kill (some α₀))⟩,
      hseq.mono hΓΔ, hforget.mono hΓΔ⟩
  case fakeMutLoan =>
    intro Λ v v' v_inner v'_inner α β
      hv hv' hα hsubInner ih hwf
    subst v
    subst v'
    exact ih hwf
  case fakeMutLoanDeadLeft =>
    intro Λ v v' v_inner α hv hdead hsubInner ih hwf
    subst v
    exact ih hwf
  case shrLoan =>
    intro Λ v v' v_inner v'_inner ℓ α β
      hv hv' hα hsubInner ih hwf
    subst v
    subst v'
    exact ih hwf
  case shrLoanDeadLeft =>
    intro Λ v v' v_inner ℓ α hv hdead hsubInner ih hwf
    subst v
    exact ih hwf
  case box =>
    intro Λ v v' v_inner v'_inner hv hv' hsubInner ih hwf
    subst v
    subst v'
    exact ih hwf
  case pair =>
    intro Λ v v' v₁ v₂ v'₁ v'₂ hv hv' hsub₁ hsub₂ ih₁ ih₂ hwf
    subst v
    subst v'
    exact ⟨ih₁ hwf.1, ih₂ hwf.2⟩
  case bot =>
    intro Λ v v' v_inner v'_inner τ_b hv hv' hsubInner
      hforget hcompat ih _ hwf
    subst v
    subst v'
    exact ⟨hforget.mono hΓΔ, hcompat, ih hwf⟩
  case botBotEmpty =>
    intros
    subst_vars
    trivial
  case botBotSameValue =>
    intro Λ v v' v_inner τ τ_b τ_v hv hv' hcompat hto
      hinnerCompat hwf
    subst v
    subst v'
    exact ⟨hwf.1, ⟨τ_v, hto, hinnerCompat⟩, hwf.2.2⟩
  case botBotValue =>
    intro Λ v v' v_inner w_inner τ τ' hv hv' hcompat hsubInner
      hforget hinnerCompat ih _ hwf
    subst v
    subst v'
    exact ⟨hforget.mono hΓΔ, hinnerCompat, ih hwf.2.2⟩
  case mutBorrowDeadRight =>
    intro Λ v v' α τ_p τ_c hv' hdead
      hforget hpc hcompat _ hwf
    subst v'
    exact ⟨hpc, hΓΔ.lftDead hdead, hcompat,
      hforget.mono hΓΔ, hwf⟩
  case shrBorrowDeadRight =>
    intro Λ v v' α τ hv' hdead
      hforget hcompat _ hwf
    subst v'
    exact ⟨hΓΔ.lftDead hdead, hcompat,
      hforget.mono hΓΔ, hwf⟩
  case virtualMutLoanRight =>
    intro Λ v v' v_inner v'_inner α τ_f τ_v τs
      hv hv' hlive hsubInner hforget hto hbase hseq ih _ hwf
    subst v
    subst v'
    exact ⟨ih hwf, BC.LftLe.refl rfl,
      ⟨τ_v, hto, hbase.mono (hΓΔ.kill (some α))⟩,
      hseq.mono hΓΔ, hforget.mono hΓΔ⟩
  case fakeMutLoanRight =>
    intro Λ v v' v_inner v'_inner α hv hv' hsubInner ih hwf
    subst v
    subst v'
    exact ih hwf
  case shrLoanRight =>
    intro Λ v v' v_inner v'_inner ℓ α hv hv' hfresh
      hsubInner ih hwf
    subst v
    subst v'
    exact ih hwf
  case virtualMutLoanDeadLeft =>
    intro Λ v v' v_inner α₀ α τ_f τ_seq vl
      hv hdead hlen hfirst hlast hsubs htos ih hwf
    subst v
    have hchain : ∀ i, i ≤ (τ_f :: τ_seq).length →
        (vl[i]?.getD default).WellFormed Δ := by
      intro i hi
      induction i with
      | zero =>
          simpa [hfirst] using hwf.1
      | succ i ihIndex =>
          exact ih i (Nat.lt_of_succ_le hi)
            (ihIndex (Nat.le_of_succ_le hi))
    have hlastWf :=
      hchain (τ_f :: τ_seq).length (Nat.le_refl _)
    have hlastEq :
        vl[(τ_f :: τ_seq).length]?.getD default = v' := by
      rw [hlast]
      rfl
    rw [hlastEq] at hlastWf
    exact hlastWf
  case lit => intros; trivial
  case pair => intros; trivial
  case mutBorrow => intros; trivial
  case deadMutBorrow => intros; trivial
  case mutLoan => intros; trivial
  case virtualMutLoan => intros; trivial
  case fakeMutLoan => intros; trivial
  case shrLoan => intros; trivial
  case shrBorrow => intros; trivial
  case deadShrBorrow => intros; trivial
  case box => intros; trivial
  case bot => intros; trivial

theorem Value.WellFormed.subtype {Γ : LftCtx} {Λ : Finset LoanId}
    {v v' : Value} (hwf : v.WellFormed Γ)
    (hsub : Subtype Γ Λ v v') :
    v'.WellFormed Γ :=
  Value.WellFormed.subtype_of_le (ctxLe_refl Γ) hwf hsub

private theorem sizeOf_lt_rightWrapper {v out : Value}
    (h :
      (∃ τ, out = .bot (some v) τ) ∨
      (∃ α₀ α τ_f τs, out = .virtualMutLoan α₀ α v τ_f τs) ∨
      (∃ α, out = .fakeMutLoan α v) ∨
      (∃ ℓ α, out = .shrLoan ℓ α v)) :
    sizeOf v < sizeOf out := by
  rcases h with ⟨τ, rfl⟩ | ⟨α₀, α, τ_f, τs, rfl⟩ |
      ⟨α, rfl⟩ | ⟨ℓ, α, rfl⟩
  · simp_wf
    omega
  · simp_wf
    omega
  · simp_wf
    omega
  · simp_wf
    omega

private theorem SharedSubtypeVT.chain_from_stored_view
    {Γ Δ : LftCtx}
    {Λ : Finset LoanId} {views : List BC.Value}
    {vl : List Value} {v₀ v_f : Value}
    {τ_view τ : BC.Value}
    (hfirst : vl[0]? = some v₀)
    (hlast : vl[views.length]? = some v_f)
    (hsubs : ∀ i, i < views.length →
      Subtype Γ Λ
        (vl[i]?.getD default)
        (vl[i + 1]?.getD default))
    (htos : ∀ i, i < views.length →
      ToBC
        (vl[i + 1]?.getD default)
        (views[i]?.getD default))
    (hsteps : ∀ i, i < views.length →
      Value.WellFormed Δ (vl[i]?.getD default) →
      SharedSubtypeVT Δ (vl[i]?.getD default) τ →
      SharedSubtypeVT Δ (vl[i + 1]?.getD default) τ)
    (hΓΔ : BC.Ctx.Le Γ Δ)
    (hwf₀ : v₀.WellFormed Δ)
    (hmem : τ_view ∈ views)
    (hanchor : ∀ {w : Value}, w.WellFormed Δ →
      ToBC w τ_view → SharedSubtypeVT Δ w τ) :
    SharedSubtypeVT Δ v_f τ := by
  have hwfs : ∀ i, i ≤ views.length →
      Value.WellFormed Δ (vl[i]?.getD default) := by
    intro i hi
    induction i with
    | zero =>
        simpa [hfirst] using hwf₀
    | succ i ih =>
        exact Value.WellFormed.subtype_of_le hΓΔ
          (ih (Nat.le_of_succ_le hi))
          (hsubs i (Nat.lt_of_succ_le hi))
  obtain ⟨j, hj, hget⟩ := List.mem_iff_getElem.mp hmem
  have hto := htos j hj
  have hviewEq : views[j]?.getD default = τ_view := by
    rw [List.getElem?_eq_getElem hj, hget]
    rfl
  rw [hviewEq] at hto
  have hanchor : SharedSubtypeVT Δ
      (vl[j + 1]?.getD default) τ :=
    hanchor (hwfs (j + 1) (by omega)) (hviewEq ▸ hto)
  have hafter : ∀ k, j + 1 ≤ k → k ≤ views.length →
      SharedSubtypeVT Δ (vl[k]?.getD default) τ := by
    intro k hjk hk
    induction k with
    | zero => omega
    | succ k ih =>
        by_cases heq : k + 1 = j + 1
        · simpa [heq] using hanchor
        · exact hsteps k (by omega)
            (hwfs k (by omega))
            (ih (by omega) (by omega))
  have hfinal := hafter views.length (by omega) (Nat.le_refl _)
  have hlastEq : vl[views.length]?.getD default = v_f := by
    rw [hlast]
    rfl
  rw [hlastEq] at hfinal
  exact hfinal

private theorem SharedSubtypeVT.subtype_structural {Γ Δ : LftCtx}
    {Λ : Finset LoanId} {v v' : Value} {τ : BC.Value}
    (hΓΔ : BC.Ctx.Le Γ Δ)
    (hwf : v.WellFormed Δ)
    (hshared : SharedSubtypeVT Δ v τ)
    (hsub : Subtype Γ Λ v v') :
    SharedSubtypeVT Δ v' τ := by
  have key : ∀ fuel, ∀ {Γ Δ : LftCtx} {Λ : Finset LoanId}
      {v v' : Value} {τ : BC.Value},
      sizeOf τ < fuel →
      BC.Ctx.Le Γ Δ →
      v.WellFormed Δ →
      SharedSubtypeVT Δ v τ →
      Subtype Γ Λ v v' →
      SharedSubtypeVT Δ v' τ := by
    intro fuel
    induction fuel with
    | zero =>
        intro Γ Δ Λ v v' τ hsize
        omega
    | succ fuel ihFuel =>
      intro Γ Δ Λ v v' τ hsize hΓΔ hwf hshared hsub
      revert Δ τ hsize hΓΔ hwf hshared
      apply Subtype.rec (t := hsub)
        (motive_1 := fun _ v v' _ =>
          ∀ Δ τ, sizeOf τ < fuel + 1 →
            BC.Ctx.Le Γ Δ →
            v.WellFormed Δ →
            SharedSubtypeVT Δ v τ → SharedSubtypeVT Δ v' τ)
        (motive_2 := fun _ _ _ _ => True)
      case refl =>
        intro Λ v v' hv Δ τ hsize hΓΔ hwf hshared
        subst v'
        exact hshared
      case transRule =>
        intro Λ v₀ v₁ v₂ h₀₁ h₁₂ ih₀₁ ih₁₂
          Δ τ hsize hΓΔ hwf hshared
        have hshared₁ := ih₀₁ Δ τ hsize hΓΔ hwf hshared
        have hwf₁ :=
          Value.WellFormed.subtype_of_le hΓΔ hwf h₀₁
        exact ih₁₂ Δ τ hsize hΓΔ hwf₁ hshared₁
      case mutBorrow =>
        intro Λ v v' ℓ α₀ α β τ_p τ'_p v_c v'_c
          hv hv' hα hpromise hsubInner ih
          Δ τ hsize hΓΔ hwf hshared
        subst v
        subst v'
        cases hshared with
        | mutBorrow hsource hτ hge hcompat hinner =>
            injection hsource
            subst_vars
            refine .mutBorrow rfl rfl hge
              (BC.Compat.trans hpromise.toCompat hcompat)
              ?_
            exact ih Δ _ (by
              simp only [BC.Value.mutBorrow.sizeOf_spec] at hsize
              omega) hΓΔ hwf.2.2 hinner
        | bot hτ hcompat =>
            exact .bot hτ
              (hcompat.subtype
                (.mutBorrow rfl rfl hα hpromise hsubInner))
        | mutLoanRight hτ hinner =>
            refine .mutLoanRight hτ ?_
            exact ihFuel (by
              rw [hτ] at hsize
              simp only [BC.Value.mutLoan.sizeOf_spec] at hsize
              omega)
              (ctxLe_trans hΓΔ (BC.Ctx.Le.kill_self Δ _))
              (hwf.mono (BC.Ctx.Le.kill_self Δ _)) hinner
                (.mutBorrow rfl rfl hα hpromise hsubInner)
        | shrLoanDeadRight hτ hdead hinner =>
            refine .shrLoanDeadRight hτ hdead ?_
            exact ihFuel (by
              rw [hτ] at hsize
              simp only [BC.Value.shrLoan.sizeOf_spec] at hsize
              omega) hΓΔ hwf hinner
                (.mutBorrow rfl rfl hα hpromise hsubInner)
        | mutBorrowDeadRight hτ hdead hcompat =>
            exact .mutBorrowDeadRight hτ hdead
              (hcompat.subtype
                (.mutBorrow rfl rfl hα hpromise hsubInner))
        | shrBorrowDeadRight hτ hdead hcompat =>
            exact .shrBorrowDeadRight hτ hdead
              (hcompat.subtype
                (.mutBorrow rfl rfl hα hpromise hsubInner))
        | lit hv _ => simp at hv
        | pair hv _ _ _ => simp at hv
        | deadMutBorrow hv _ _ _ _ => simp at hv
        | deadMutBorrowSkip hv _ => simp at hv
        | shrBorrow hv _ _ _ => simp at hv
        | deadShrBorrow hv _ _ _ => simp at hv
        | deadShrBorrowSkip hv _ => simp at hv
        | mutLoan hv _ _ _ => simp at hv
        | virtualMutLoan hv _ _ _ => simp at hv
        | fakeMutLoan hv _ _ _ => simp at hv
        | virtualMutLoanSkip hv _ => simp at hv
        | fakeMutLoanSkip hv _ => simp at hv
        | shrLoan hv _ _ _ => simp at hv
        | box hv _ _ => simp at hv
        | botBot hv _ _ => simp at hv
        | botEnter hv _ => simp at hv
        | shrLoanLeft hv _ => simp at hv
      case deadMutBorrow =>
        intro Λ v v' α β τ_p τ'_p τ_c τ'_c v_inner hv hv' hα
          hpromise hcurrent Δ τ hsize hΓΔ hwf hshared
        subst v
        subst v'
        have hsubSelf : Subtype Γ Λ
            (.deadMutBorrow α τ_p τ_c v_inner)
            (.deadMutBorrow β τ'_p τ'_c v_inner) :=
          .deadMutBorrow rfl rfl hα hpromise hcurrent
        have hsourceDead : BC.LftDead Δ α := by
          cases v_inner with
          | none => exact hwf.2
          | some v_inner => exact hwf.2.1
        cases hshared with
        | deadMutBorrow hsource hτ hge hcompat hinner =>
            injection hsource
            subst_vars
            exact .mutBorrowDeadRight rfl
              (BC.LftDead.leDead hsourceDead hge)
              ((SharedSubtypeVT.toCompat hwf
                (.deadMutBorrow rfl rfl hge hcompat hinner)).subtype hsubSelf)
        | deadMutBorrowSkip hsource hinner =>
            cases v_inner with
            | none => simp at hsource
            | some v_inner =>
                injection hsource with _ _ _ hopt
                injection hopt with hinnerEq
                subst hinnerEq
                exact .deadMutBorrowSkip rfl hinner
        | bot hτ hcompat => exact .bot hτ (hcompat.subtype hsubSelf)
        | mutLoanRight hτ hinner =>
            refine .mutLoanRight hτ ?_
            exact ihFuel (by
              rw [hτ] at hsize
              simp only [BC.Value.mutLoan.sizeOf_spec] at hsize
              omega)
              (ctxLe_trans hΓΔ (BC.Ctx.Le.kill_self Δ _))
              (hwf.mono (BC.Ctx.Le.kill_self Δ _)) hinner hsubSelf
        | shrLoanDeadRight hτ hdead hinner =>
            refine .shrLoanDeadRight hτ hdead ?_
            exact ihFuel (by
              rw [hτ] at hsize
              simp only [BC.Value.shrLoan.sizeOf_spec] at hsize
              omega) hΓΔ hwf hinner hsubSelf
        | mutBorrowDeadRight hτ hdead hcompat =>
            exact .mutBorrowDeadRight hτ hdead (hcompat.subtype hsubSelf)
        | shrBorrowDeadRight hτ hdead hcompat =>
            exact .shrBorrowDeadRight hτ hdead (hcompat.subtype hsubSelf)
        | lit hv _ => simp at hv
        | pair hv _ _ _ => simp at hv
        | mutBorrow hv _ _ _ _ => simp at hv
        | shrBorrow hv _ _ _ => simp at hv
        | deadShrBorrow hv _ _ _ => simp at hv
        | deadShrBorrowSkip hv _ => simp at hv
        | mutLoan hv _ _ _ => simp at hv
        | virtualMutLoan hv _ _ _ => simp at hv
        | fakeMutLoan hv _ _ _ => simp at hv
        | virtualMutLoanSkip hv _ => simp at hv
        | fakeMutLoanSkip hv _ => simp at hv
        | shrLoan hv _ _ _ => simp at hv
        | box hv _ _ => simp at hv
        | botBot hv _ _ => simp at hv
        | botEnter hv _ => simp at hv
        | shrLoanLeft hv _ => simp at hv
      case shrBorrow =>
        intro Λ v v' ℓ P α₀ τ₀ α β τ_b τ'_b hv hv' hα hstored
          Δ τ hsize hΓΔ hwf hshared
        subst v
        subst v'
        cases hshared with
        | shrBorrow hsource hτ hge hview =>
            injection hsource
            subst_vars
            exact .shrBorrow rfl rfl hge hview
        | bot hτ hcompat =>
            exact .bot hτ
              (hcompat.subtype
                (Subtype.shrBorrow (Λ := Λ) rfl rfl hα hstored))
        | mutLoanRight hτ hinner =>
            refine .mutLoanRight hτ ?_
            exact ihFuel (by
              rw [hτ] at hsize
              simp only [BC.Value.mutLoan.sizeOf_spec] at hsize
              omega)
              (ctxLe_trans hΓΔ (BC.Ctx.Le.kill_self Δ _))
              (hwf.mono (BC.Ctx.Le.kill_self Δ _)) hinner
              (Subtype.shrBorrow (Λ := Λ) rfl rfl hα hstored)
        | shrLoanDeadRight hτ hdead hinner =>
            refine .shrLoanDeadRight hτ hdead ?_
            exact ihFuel (by
              rw [hτ] at hsize
              simp only [BC.Value.shrLoan.sizeOf_spec] at hsize
              omega) hΓΔ hwf hinner
                (Subtype.shrBorrow (Λ := Λ) rfl rfl hα hstored)
        | mutBorrowDeadRight hτ hdead hcompat =>
            exact .mutBorrowDeadRight hτ hdead
              (hcompat.subtype
                (Subtype.shrBorrow (Λ := Λ) rfl rfl hα hstored))
        | shrBorrowDeadRight hτ hdead hcompat =>
            exact .shrBorrowDeadRight hτ hdead
              (hcompat.subtype
                (Subtype.shrBorrow (Λ := Λ) rfl rfl hα hstored))
        | lit hv _ => simp at hv
        | pair hv _ _ _ => simp at hv
        | mutBorrow hv _ _ _ _ => simp at hv
        | deadMutBorrow hv _ _ _ _ => simp at hv
        | deadMutBorrowSkip hv _ => simp at hv
        | deadShrBorrow hv _ _ _ => simp at hv
        | deadShrBorrowSkip hv _ => simp at hv
        | mutLoan hv _ _ _ => simp at hv
        | virtualMutLoan hv _ _ _ => simp at hv
        | fakeMutLoan hv _ _ _ => simp at hv
        | virtualMutLoanSkip hv _ => simp at hv
        | fakeMutLoanSkip hv _ => simp at hv
        | shrLoan hv _ _ _ => simp at hv
        | box hv _ _ => simp at hv
        | botBot hv _ _ => simp at hv
        | botEnter hv _ => simp at hv
        | shrLoanLeft hv _ => simp at hv
      case deadShrBorrow =>
        intro Λ v v' α β τ_b τ'_b v_inner hv hv' hα hstored
          Δ τ hsize hΓΔ hwf hshared
        subst v
        subst v'
        have hsubSelf : Subtype Γ Λ
            (.deadShrBorrow α τ_b v_inner)
            (.deadShrBorrow β τ'_b v_inner) :=
          .deadShrBorrow rfl rfl hα hstored
        have hdeadSource : BC.LftDead Δ α :=
          match v_inner with
          | none => hwf
          | some _ => hwf.1
        cases hshared with
        | deadShrBorrow hsource hτ hge hview =>
            injection hsource
            subst_vars
            exact .shrBorrowDeadRight rfl
              (BC.LftDead.leDead hdeadSource hge)
              ((SharedSubtypeVT.toCompat hwf
                (.deadShrBorrow rfl rfl hge hview)).subtype hsubSelf)
        | deadShrBorrowSkip hsource hinner =>
            cases v_inner with
            | none => simp at hsource
            | some v_inner =>
                injection hsource with _ _ hopt
                injection hopt with hinnerEq
                subst hinnerEq
                exact .deadShrBorrowSkip rfl hinner
        | bot hτ hcompat =>
            exact .bot hτ (hcompat.subtype hsubSelf)
        | mutLoanRight hτ hinner =>
            refine .mutLoanRight hτ ?_
            exact ihFuel (by
              rw [hτ] at hsize
              simp only [BC.Value.mutLoan.sizeOf_spec] at hsize
              omega)
              (ctxLe_trans hΓΔ (BC.Ctx.Le.kill_self Δ _))
              (hwf.mono (BC.Ctx.Le.kill_self Δ _)) hinner hsubSelf
        | shrLoanDeadRight hτ hdead hinner =>
            refine .shrLoanDeadRight hτ hdead ?_
            exact ihFuel (by
              rw [hτ] at hsize
              simp only [BC.Value.shrLoan.sizeOf_spec] at hsize
              omega) hΓΔ hwf hinner hsubSelf
        | mutBorrowDeadRight hτ hdead hcompat =>
            exact .mutBorrowDeadRight hτ hdead (hcompat.subtype hsubSelf)
        | shrBorrowDeadRight hτ hdead hcompat =>
            exact .shrBorrowDeadRight hτ hdead (hcompat.subtype hsubSelf)
        | lit hv _ => simp at hv
        | pair hv _ _ _ => simp at hv
        | mutBorrow hv _ _ _ _ => simp at hv
        | deadMutBorrow hv _ _ _ _ => simp at hv
        | deadMutBorrowSkip hv _ => simp at hv
        | shrBorrow hv _ _ _ => simp at hv
        | mutLoan hv _ _ _ => simp at hv
        | virtualMutLoan hv _ _ _ => simp at hv
        | fakeMutLoan hv _ _ _ => simp at hv
        | virtualMutLoanSkip hv _ => simp at hv
        | fakeMutLoanSkip hv _ => simp at hv
        | shrLoan hv _ _ _ => simp at hv
        | box hv _ _ => simp at hv
        | botBot hv _ _ => simp at hv
        | botEnter hv _ => simp at hv
        | shrLoanLeft hv _ => simp at hv
      case mutLoan =>
        intro Λ v v' ℓ α₀ α β τ_f τs τs' hv hv' hα hprefix
          hseq Δ τ hsize hΓΔ hwf hshared
        subst v
        subst v'
        have hsubSelf : Subtype Γ Λ
            (.mutLoan ℓ α₀ α τ_f τs)
            (.mutLoan ℓ α₀ β τ_f τs') :=
          .mutLoan rfl rfl hα hprefix hseq
        cases hshared with
        | mutLoan hsource hge hmem hview =>
            injection hsource
            subst_vars
            obtain ⟨suffix, rfl⟩ := hprefix
            exact .mutLoan rfl hge
              (by
                simp only [List.mem_cons, List.mem_append] at hmem ⊢
                rcases hmem with hmem | hmem
                · exact Or.inl hmem
                · exact Or.inr (Or.inl hmem))
              hview
        | bot hτ hcompat =>
            exact .bot hτ (hcompat.subtype hsubSelf)
        | mutLoanRight hτ hinner =>
            refine .mutLoanRight hτ ?_
            exact ihFuel (by
              rw [hτ] at hsize
              simp only [BC.Value.mutLoan.sizeOf_spec] at hsize
              omega)
              (ctxLe_trans hΓΔ (BC.Ctx.Le.kill_self Δ _))
              (hwf.mono (BC.Ctx.Le.kill_self Δ _)) hinner hsubSelf
        | shrLoanDeadRight hτ hdead hinner =>
            refine .shrLoanDeadRight hτ hdead ?_
            exact ihFuel (by
              rw [hτ] at hsize
              simp only [BC.Value.shrLoan.sizeOf_spec] at hsize
              omega) hΓΔ hwf hinner hsubSelf
        | mutBorrowDeadRight hτ hdead hcompat =>
            exact .mutBorrowDeadRight hτ hdead
              (hcompat.subtype hsubSelf)
        | shrBorrowDeadRight hτ hdead hcompat =>
            exact .shrBorrowDeadRight hτ hdead
              (hcompat.subtype hsubSelf)
        | lit hv _ => simp at hv
        | pair hv _ _ _ => simp at hv
        | mutBorrow hv _ _ _ _ => simp at hv
        | deadMutBorrow hv _ _ _ _ => simp at hv
        | deadMutBorrowSkip hv _ => simp at hv
        | shrBorrow hv _ _ _ => simp at hv
        | deadShrBorrow hv _ _ _ => simp at hv
        | deadShrBorrowSkip hv _ => simp at hv
        | virtualMutLoan hv _ _ _ => simp at hv
        | fakeMutLoan hv _ _ _ => simp at hv
        | virtualMutLoanSkip hv _ => simp at hv
        | fakeMutLoanSkip hv _ => simp at hv
        | shrLoan hv _ _ _ => simp at hv
        | box hv _ _ => simp at hv
        | botBot hv _ _ => simp at hv
        | botEnter hv _ => simp at hv
        | shrLoanLeft hv _ => simp at hv
      case virtualMutLoan =>
        intro Λ v v' v_inner v'_inner α₀ α β τ_f τ_v τs τs'
          hv hv' hα hprefix hsubInner hseq hto hbase hforget ih _
          Δ τ hsize hΓΔ hwf hshared
        subst v
        subst v'
        cases hshared with
        | virtualMutLoan hsource hge hmem hview =>
            injection hsource
            subst_vars
            obtain ⟨suffix, rfl⟩ := hprefix
            exact .virtualMutLoan rfl hge
              (by
                simp only [List.mem_cons, List.mem_append] at hmem ⊢
                rcases hmem with hmem | hmem
                · exact Or.inl hmem
                · exact Or.inr (Or.inl hmem))
              hview
        | virtualMutLoanSkip hsource hinner =>
            injection hsource
            subst_vars
            exact .virtualMutLoanSkip rfl
              (ih Δ τ hsize hΓΔ hwf.1 hinner)
        | bot hτ hcompat =>
            exact .bot hτ
              (hcompat.subtype
                (.virtualMutLoan rfl rfl hα hprefix hsubInner hseq
                  hto hbase hforget))
        | mutLoanRight hτ hinner =>
            refine .mutLoanRight hτ ?_
            exact ihFuel (by
              rw [hτ] at hsize
              simp only [BC.Value.mutLoan.sizeOf_spec] at hsize
              omega)
              (ctxLe_trans hΓΔ (BC.Ctx.Le.kill_self Δ _))
              (hwf.mono (BC.Ctx.Le.kill_self Δ _)) hinner
                (.virtualMutLoan rfl rfl hα hprefix hsubInner hseq
                  hto hbase hforget)
        | shrLoanDeadRight hτ hdead hinner =>
            refine .shrLoanDeadRight hτ hdead ?_
            exact ihFuel (by
              rw [hτ] at hsize
              simp only [BC.Value.shrLoan.sizeOf_spec] at hsize
              omega) hΓΔ hwf hinner
                (.virtualMutLoan rfl rfl hα hprefix hsubInner hseq
                  hto hbase hforget)
        | mutBorrowDeadRight hτ hdead hcompat =>
            exact .mutBorrowDeadRight hτ hdead
              (hcompat.subtype
                (.virtualMutLoan rfl rfl hα hprefix hsubInner hseq
                  hto hbase hforget))
        | shrBorrowDeadRight hτ hdead hcompat =>
            exact .shrBorrowDeadRight hτ hdead
              (hcompat.subtype
                (.virtualMutLoan rfl rfl hα hprefix hsubInner hseq
                  hto hbase hforget))
        | lit hv _ => simp at hv
        | pair hv _ _ _ => simp at hv
        | mutBorrow hv _ _ _ _ => simp at hv
        | deadMutBorrow hv _ _ _ _ => simp at hv
        | deadMutBorrowSkip hv _ => simp at hv
        | shrBorrow hv _ _ _ => simp at hv
        | deadShrBorrow hv _ _ _ => simp at hv
        | deadShrBorrowSkip hv _ => simp at hv
        | mutLoan hv _ _ _ => simp at hv
        | fakeMutLoan hv _ _ _ => simp at hv
        | fakeMutLoanSkip hv _ => simp at hv
        | shrLoan hv _ _ _ => simp at hv
        | box hv _ _ => simp at hv
        | botBot hv _ _ => simp at hv
        | botEnter hv _ => simp at hv
        | shrLoanLeft hv _ => simp at hv
      case fakeMutLoan =>
        intro Λ v v' v_inner v'_inner α β hv hv' hα hsubInner ih
          Δ τ hsize hΓΔ hwf hshared
        subst v
        subst v'
        cases hshared with
        | fakeMutLoan hsource hτ hge hinner =>
            injection hsource
            subst_vars
            exact .mutLoanRight rfl (.fakeMutLoanSkip rfl
              (ih (Δ.kill _) _ (by
                simp only [BC.Value.mutLoan.sizeOf_spec] at hsize
                omega)
                (ctxLe_trans hΓΔ (BC.Ctx.Le.kill_self Δ _))
                (hwf.mono (BC.Ctx.Le.kill_self Δ _))
                (hinner.mono (BC.Ctx.Le.kill_self Δ _))))
        | fakeMutLoanSkip hsource hinner =>
            injection hsource
            subst_vars
            exact .fakeMutLoanSkip rfl
              (ih Δ τ hsize hΓΔ hwf hinner)
        | bot hτ hcompat =>
            exact .bot hτ
              (hcompat.subtype (.fakeMutLoan rfl rfl hα hsubInner))
        | mutLoanRight hτ hinner =>
            refine .mutLoanRight hτ ?_
            exact ihFuel (by
              rw [hτ] at hsize
              simp only [BC.Value.mutLoan.sizeOf_spec] at hsize
              omega)
              (ctxLe_trans hΓΔ (BC.Ctx.Le.kill_self Δ _))
              (hwf.mono (BC.Ctx.Le.kill_self Δ _)) hinner
              (.fakeMutLoan rfl rfl hα hsubInner)
        | shrLoanDeadRight hτ hdead hinner =>
            refine .shrLoanDeadRight hτ hdead ?_
            exact ihFuel (by
              rw [hτ] at hsize
              simp only [BC.Value.shrLoan.sizeOf_spec] at hsize
              omega) hΓΔ hwf hinner
              (.fakeMutLoan rfl rfl hα hsubInner)
        | mutBorrowDeadRight hτ hdead hcompat =>
            exact .mutBorrowDeadRight hτ hdead
              (hcompat.subtype (.fakeMutLoan rfl rfl hα hsubInner))
        | shrBorrowDeadRight hτ hdead hcompat =>
            exact .shrBorrowDeadRight hτ hdead
              (hcompat.subtype (.fakeMutLoan rfl rfl hα hsubInner))
        | lit hv _ => simp at hv
        | pair hv _ _ _ => simp at hv
        | mutBorrow hv _ _ _ _ => simp at hv
        | deadMutBorrow hv _ _ _ _ => simp at hv
        | deadMutBorrowSkip hv _ => simp at hv
        | shrBorrow hv _ _ _ => simp at hv
        | deadShrBorrow hv _ _ _ => simp at hv
        | deadShrBorrowSkip hv _ => simp at hv
        | mutLoan hv _ _ _ => simp at hv
        | virtualMutLoan hv _ _ _ => simp at hv
        | virtualMutLoanSkip hv _ => simp at hv
        | shrLoan hv _ _ _ => simp at hv
        | box hv _ _ => simp at hv
        | botBot hv _ _ => simp at hv
        | botEnter hv _ => simp at hv
        | shrLoanLeft hv _ => simp at hv
      case virtualMutLoanDeadLeft =>
        intro Λ v v' v_inner α₀ α τ_f τs vl
          hv hdead hlen hfirst hlast hsubs htos ih
          Δ τ hsize hΓΔ hwf hshared
        subst v
        have hsubSelf : Subtype Γ Λ
            (.virtualMutLoan α₀ α v_inner τ_f τs) v' :=
          .virtualMutLoanDeadLeft vl rfl hdead
            hlen hfirst hlast hsubs htos
        have hwfs : ∀ i, i ≤ (τ_f :: τs).length →
            Value.WellFormed Δ (vl[i]?.getD default) := by
          intro i hi
          induction i with
          | zero =>
              simpa [hfirst] using hwf.1
          | succ i ihIndex =>
              exact Value.WellFormed.subtype_of_le hΓΔ
                (ihIndex (Nat.le_of_succ_le hi))
                (hsubs i (Nat.lt_of_succ_le hi))
        have hlastEq :
            vl[(τ_f :: τs).length]?.getD default = v' := by
          rw [hlast]
          rfl
        cases hshared with
        | virtualMutLoan hsource hge hmem hview =>
            injection hsource with heqα₀ heqα heqv heqτ heqτs
            cases heqα₀
            cases heqα
            cases heqv
            cases heqτ
            cases heqτs
            have hsharedMid := SharedSubtypeVT.chain_from_stored_view
              hfirst hlast hsubs htos
              (fun i hi hwfi hsharedi =>
                ih i hi Δ τ hsize hΓΔ hwfi hsharedi)
              hΓΔ hwf.1 hmem
              (fun hwfa htoa => by
                have hexact := hwfa.shared_toBC
                rw [htoa.toBC_eq] at hexact
                exact SharedSubtypeVT.trans hwfa
                  (.mutLoanRight rfl
                    (hexact.mono (BC.Ctx.Le.kill_self Δ _)))
                  hview)
            exact hsharedMid
        | virtualMutLoanSkip hsource hinner =>
            injection hsource with heqα₀ heqα heqv heqτ heqτs
            cases heqv
            have hsharedChain : ∀ i, i ≤ (τ_f :: τs).length →
                SharedSubtypeVT Δ (vl[i]?.getD default) τ := by
              intro i hi
              induction i with
              | zero =>
                  simpa [hfirst] using hinner
              | succ i ihIndex =>
                  exact ih i (Nat.lt_of_succ_le hi)
                    Δ τ hsize hΓΔ
                    (hwfs i (Nat.le_of_succ_le hi))
                    (ihIndex (Nat.le_of_succ_le hi))
            have hfinal :=
              hsharedChain (τ_f :: τs).length (Nat.le_refl _)
            rw [hlastEq] at hfinal
            exact hfinal
        | bot hτ hcompat =>
            exact .bot hτ (hcompat.subtype hsubSelf)
        | mutLoanRight hτ hinner =>
            refine .mutLoanRight hτ ?_
            exact ihFuel (by
              rw [hτ] at hsize
              simp only [BC.Value.mutLoan.sizeOf_spec] at hsize
              omega)
              (ctxLe_trans hΓΔ (BC.Ctx.Le.kill_self Δ _))
              (hwf.mono (BC.Ctx.Le.kill_self Δ _)) hinner hsubSelf
        | shrLoanDeadRight hτ hdead' hinner =>
            refine .shrLoanDeadRight hτ hdead' ?_
            exact ihFuel (by
              rw [hτ] at hsize
              simp only [BC.Value.shrLoan.sizeOf_spec] at hsize
              omega) hΓΔ hwf hinner hsubSelf
        | mutBorrowDeadRight hτ hdead hcompat =>
            exact .mutBorrowDeadRight hτ hdead
              (hcompat.subtype hsubSelf)
        | shrBorrowDeadRight hτ hdead hcompat =>
            exact .shrBorrowDeadRight hτ hdead
              (hcompat.subtype hsubSelf)
        | lit hv _ => simp at hv
        | pair hv _ _ _ => simp at hv
        | mutBorrow hv _ _ _ _ => simp at hv
        | deadMutBorrow hv _ _ _ _ => simp at hv
        | deadMutBorrowSkip hv _ => simp at hv
        | shrBorrow hv _ _ _ => simp at hv
        | deadShrBorrow hv _ _ _ => simp at hv
        | deadShrBorrowSkip hv _ => simp at hv
        | mutLoan hv _ _ _ => simp at hv
        | fakeMutLoan hv _ _ _ => simp at hv
        | fakeMutLoanSkip hv _ => simp at hv
        | shrLoan hv _ _ _ => simp at hv
        | box hv _ _ => simp at hv
        | botBot hv _ _ => simp at hv
        | botEnter hv _ => simp at hv
        | shrLoanLeft hv _ => simp at hv
      case fakeMutLoanDeadLeft =>
        intro Λ v v' v_inner α hv hdead hsubInner ih
          Δ τ hsize hΓΔ hwf hshared
        subst v
        cases hshared with
        | fakeMutLoan hsource hτ hge hinner =>
            injection hsource
            subst_vars
            exact .mutLoanRight rfl
              (ih (Δ.kill _) _ (by
                simp only [BC.Value.mutLoan.sizeOf_spec] at hsize
                omega)
                (ctxLe_trans hΓΔ (BC.Ctx.Le.kill_self Δ _))
                (hwf.mono (BC.Ctx.Le.kill_self Δ _))
                (hinner.mono (BC.Ctx.Le.kill_self Δ _)))
        | fakeMutLoanSkip hsource hinner =>
            injection hsource
            subst_vars
            exact ih Δ τ hsize hΓΔ hwf hinner
        | bot hτ hcompat =>
            exact .bot hτ
              (hcompat.subtype
                (.fakeMutLoanDeadLeft rfl hdead hsubInner))
        | mutLoanRight hτ hinner =>
            refine .mutLoanRight hτ ?_
            exact ihFuel (by
              rw [hτ] at hsize
              simp only [BC.Value.mutLoan.sizeOf_spec] at hsize
              omega)
              (ctxLe_trans hΓΔ (BC.Ctx.Le.kill_self Δ _))
              (hwf.mono (BC.Ctx.Le.kill_self Δ _)) hinner
                (.fakeMutLoanDeadLeft rfl hdead hsubInner)
        | shrLoanDeadRight hτ hdead' hinner =>
            refine .shrLoanDeadRight hτ hdead' ?_
            exact ihFuel (by
              rw [hτ] at hsize
              simp only [BC.Value.shrLoan.sizeOf_spec] at hsize
              omega) hΓΔ hwf hinner
                (.fakeMutLoanDeadLeft rfl hdead hsubInner)
        | mutBorrowDeadRight hτ hdeadTarget hcompat =>
            exact .mutBorrowDeadRight hτ hdeadTarget
              (hcompat.subtype
                (.fakeMutLoanDeadLeft rfl hdead hsubInner))
        | shrBorrowDeadRight hτ hdeadTarget hcompat =>
            exact .shrBorrowDeadRight hτ hdeadTarget
              (hcompat.subtype
                (.fakeMutLoanDeadLeft rfl hdead hsubInner))
        | lit hv _ => simp at hv
        | pair hv _ _ _ => simp at hv
        | mutBorrow hv _ _ _ _ => simp at hv
        | deadMutBorrow hv _ _ _ _ => simp at hv
        | deadMutBorrowSkip hv _ => simp at hv
        | shrBorrow hv _ _ _ => simp at hv
        | deadShrBorrow hv _ _ _ => simp at hv
        | deadShrBorrowSkip hv _ => simp at hv
        | mutLoan hv _ _ _ => simp at hv
        | virtualMutLoan hv _ _ _ => simp at hv
        | virtualMutLoanSkip hv _ => simp at hv
        | shrLoan hv _ _ _ => simp at hv
        | box hv _ _ => simp at hv
        | botBot hv _ _ => simp at hv
        | botEnter hv _ => simp at hv
        | shrLoanLeft hv _ => simp at hv
      case shrLoan =>
        intro Λ v v' v_inner v'_inner ℓ α β hv hv' hα hsubInner ih
          Δ τ hsize hΓΔ hwf hshared
        subst v
        subst v'
        cases hshared with
        | shrLoan hsource hτ hge hinner =>
            injection hsource
            subst_vars
            exact .shrLoan rfl rfl
              (BC.LftLe.trans hge (hΓΔ.lftLe hα))
              (ih Δ _ (by
                simp only [BC.Value.shrLoan.sizeOf_spec] at hsize
                omega) hΓΔ hwf hinner)
        | shrLoanLeft hsource hinner =>
            injection hsource
            subst_vars
            exact .shrLoanLeft rfl
              (ih Δ τ hsize hΓΔ hwf hinner)
        | bot hτ hcompat =>
            exact .bot hτ
              (hcompat.subtype (.shrLoan rfl rfl hα hsubInner))
        | mutLoanRight hτ hinner =>
            refine .mutLoanRight hτ ?_
            exact ihFuel (by
              rw [hτ] at hsize
              simp only [BC.Value.mutLoan.sizeOf_spec] at hsize
              omega)
              (ctxLe_trans hΓΔ (BC.Ctx.Le.kill_self Δ _))
              (hwf.mono (BC.Ctx.Le.kill_self Δ _)) hinner
              (.shrLoan rfl rfl hα hsubInner)
        | shrLoanDeadRight hτ hdead hinner =>
            refine .shrLoanDeadRight hτ hdead ?_
            exact ihFuel (by
              rw [hτ] at hsize
              simp only [BC.Value.shrLoan.sizeOf_spec] at hsize
              omega) hΓΔ hwf hinner
              (.shrLoan rfl rfl hα hsubInner)
        | mutBorrowDeadRight hτ hdead hcompat =>
            exact .mutBorrowDeadRight hτ hdead
              (hcompat.subtype (.shrLoan rfl rfl hα hsubInner))
        | shrBorrowDeadRight hτ hdead hcompat =>
            exact .shrBorrowDeadRight hτ hdead
              (hcompat.subtype (.shrLoan rfl rfl hα hsubInner))
        | lit hv _ => simp at hv
        | pair hv _ _ _ => simp at hv
        | mutBorrow hv _ _ _ _ => simp at hv
        | deadMutBorrow hv _ _ _ _ => simp at hv
        | deadMutBorrowSkip hv _ => simp at hv
        | shrBorrow hv _ _ _ => simp at hv
        | deadShrBorrow hv _ _ _ => simp at hv
        | deadShrBorrowSkip hv _ => simp at hv
        | mutLoan hv _ _ _ => simp at hv
        | virtualMutLoan hv _ _ _ => simp at hv
        | fakeMutLoan hv _ _ _ => simp at hv
        | virtualMutLoanSkip hv _ => simp at hv
        | fakeMutLoanSkip hv _ => simp at hv
        | box hv _ _ => simp at hv
        | botBot hv _ _ => simp at hv
        | botEnter hv _ => simp at hv
      case shrLoanDeadLeft =>
        intro Λ v v' v_inner ℓ α hv hdead hsubInner ih
          Δ τ hsize hΓΔ hwf hshared
        subst v
        cases hshared with
        | shrLoan hsource hτ hge hinner =>
            injection hsource
            subst_vars
            exact .shrLoanDeadRight rfl
              (BC.LftDead.leDead (hΓΔ.lftDead hdead) hge)
              (ih Δ _ (by
                simp only [BC.Value.shrLoan.sizeOf_spec] at hsize
                omega) hΓΔ hwf hinner)
        | shrLoanLeft hsource hinner =>
            injection hsource
            subst_vars
            exact ih Δ τ hsize hΓΔ hwf hinner
        | bot hτ hcompat =>
            exact .bot hτ
              (hcompat.subtype
                (.shrLoanDeadLeft rfl hdead hsubInner))
        | mutLoanRight hτ hinner =>
            refine .mutLoanRight hτ ?_
            exact ihFuel (by
              rw [hτ] at hsize
              simp only [BC.Value.mutLoan.sizeOf_spec] at hsize
              omega)
              (ctxLe_trans hΓΔ (BC.Ctx.Le.kill_self Δ _))
              (hwf.mono (BC.Ctx.Le.kill_self Δ _)) hinner
                (.shrLoanDeadLeft rfl hdead hsubInner)
        | shrLoanDeadRight hτ hdead' hinner =>
            refine .shrLoanDeadRight hτ hdead' ?_
            exact ihFuel (by
              rw [hτ] at hsize
              simp only [BC.Value.shrLoan.sizeOf_spec] at hsize
              omega) hΓΔ hwf hinner
                (.shrLoanDeadLeft rfl hdead hsubInner)
        | mutBorrowDeadRight hτ hdeadTarget hcompat =>
            exact .mutBorrowDeadRight hτ hdeadTarget
              (hcompat.subtype
                (.shrLoanDeadLeft rfl hdead hsubInner))
        | shrBorrowDeadRight hτ hdeadTarget hcompat =>
            exact .shrBorrowDeadRight hτ hdeadTarget
              (hcompat.subtype
                (.shrLoanDeadLeft rfl hdead hsubInner))
        | lit hv _ => simp at hv
        | pair hv _ _ _ => simp at hv
        | mutBorrow hv _ _ _ _ => simp at hv
        | deadMutBorrow hv _ _ _ _ => simp at hv
        | deadMutBorrowSkip hv _ => simp at hv
        | shrBorrow hv _ _ _ => simp at hv
        | deadShrBorrow hv _ _ _ => simp at hv
        | deadShrBorrowSkip hv _ => simp at hv
        | mutLoan hv _ _ _ => simp at hv
        | virtualMutLoan hv _ _ _ => simp at hv
        | fakeMutLoan hv _ _ _ => simp at hv
        | virtualMutLoanSkip hv _ => simp at hv
        | fakeMutLoanSkip hv _ => simp at hv
        | box hv _ _ => simp at hv
        | botBot hv _ _ => simp at hv
        | botEnter hv _ => simp at hv
      case box =>
        intro Λ v v' v_inner v'_inner hv hv' hsubInner ih
          Δ τ hsize hΓΔ hwf hshared
        subst v
        subst v'
        cases hshared with
        | box hsource hτ hinner =>
            injection hsource
            subst_vars
            refine .box rfl rfl ?_
            exact ih Δ _ (by
              simp only [BC.Value.box.sizeOf_spec] at hsize
              omega) hΓΔ hwf hinner
        | bot hτ hcompat =>
            exact .bot hτ
              (hcompat.subtype (.box rfl rfl hsubInner))
        | mutLoanRight hτ hinner =>
            refine .mutLoanRight hτ ?_
            exact ihFuel (by
              rw [hτ] at hsize
              simp only [BC.Value.mutLoan.sizeOf_spec] at hsize
              omega)
              (ctxLe_trans hΓΔ (BC.Ctx.Le.kill_self Δ _))
              (hwf.mono (BC.Ctx.Le.kill_self Δ _)) hinner
              (.box rfl rfl hsubInner)
        | shrLoanDeadRight hτ hdead hinner =>
            refine .shrLoanDeadRight hτ hdead ?_
            exact ihFuel (by
              rw [hτ] at hsize
              simp only [BC.Value.shrLoan.sizeOf_spec] at hsize
              omega) hΓΔ hwf hinner (.box rfl rfl hsubInner)
        | mutBorrowDeadRight hτ hdead hcompat =>
            exact .mutBorrowDeadRight hτ hdead
              (hcompat.subtype (.box rfl rfl hsubInner))
        | shrBorrowDeadRight hτ hdead hcompat =>
            exact .shrBorrowDeadRight hτ hdead
              (hcompat.subtype (.box rfl rfl hsubInner))
        | lit hv _ => simp at hv
        | pair hv _ _ _ => simp at hv
        | mutBorrow hv _ _ _ _ => simp at hv
        | deadMutBorrow hv _ _ _ _ => simp at hv
        | deadMutBorrowSkip hv _ => simp at hv
        | shrBorrow hv _ _ _ => simp at hv
        | deadShrBorrow hv _ _ _ => simp at hv
        | deadShrBorrowSkip hv _ => simp at hv
        | mutLoan hv _ _ _ => simp at hv
        | virtualMutLoan hv _ _ _ => simp at hv
        | fakeMutLoan hv _ _ _ => simp at hv
        | virtualMutLoanSkip hv _ => simp at hv
        | fakeMutLoanSkip hv _ => simp at hv
        | shrLoan hv _ _ _ => simp at hv
        | botBot hv _ _ => simp at hv
        | botEnter hv _ => simp at hv
        | shrLoanLeft hv _ => simp at hv
      case pair =>
        intro Λ v v' v₁ v₂ v'₁ v'₂ hv hv' hsub₁ hsub₂
          ih₁ ih₂ Δ τ hsize hΓΔ hwf hshared
        subst v
        subst v'
        cases hshared with
        | pair hsource hτ hshared₁ hshared₂ =>
            injection hsource
            subst_vars
            refine .pair rfl rfl ?_ ?_
            · exact ih₁ Δ _ (by
                simp only [BC.Value.pair.sizeOf_spec] at hsize
                omega) hΓΔ hwf.1 hshared₁
            · exact ih₂ Δ _ (by
                simp only [BC.Value.pair.sizeOf_spec] at hsize
                omega) hΓΔ hwf.2 hshared₂
        | bot hτ hcompat =>
            exact .bot hτ
              (hcompat.subtype (.pair rfl rfl hsub₁ hsub₂))
        | mutLoanRight hτ hinner =>
            refine .mutLoanRight hτ ?_
            exact ihFuel (by
              rw [hτ] at hsize
              simp only [BC.Value.mutLoan.sizeOf_spec] at hsize
              omega)
              (ctxLe_trans hΓΔ (BC.Ctx.Le.kill_self Δ _))
              (hwf.mono (BC.Ctx.Le.kill_self Δ _)) hinner
              (.pair rfl rfl hsub₁ hsub₂)
        | shrLoanDeadRight hτ hdead hinner =>
            refine .shrLoanDeadRight hτ hdead ?_
            exact ihFuel (by
              rw [hτ] at hsize
              simp only [BC.Value.shrLoan.sizeOf_spec] at hsize
              omega) hΓΔ hwf hinner
              (.pair rfl rfl hsub₁ hsub₂)
        | mutBorrowDeadRight hτ hdead hcompat =>
            exact .mutBorrowDeadRight hτ hdead
              (hcompat.subtype (.pair rfl rfl hsub₁ hsub₂))
        | shrBorrowDeadRight hτ hdead hcompat =>
            exact .shrBorrowDeadRight hτ hdead
              (hcompat.subtype (.pair rfl rfl hsub₁ hsub₂))
        | lit hv _ => simp at hv
        | mutBorrow hv _ _ _ _ => simp at hv
        | deadMutBorrow hv _ _ _ _ => simp at hv
        | deadMutBorrowSkip hv _ => simp at hv
        | shrBorrow hv _ _ _ => simp at hv
        | deadShrBorrow hv _ _ _ => simp at hv
        | deadShrBorrowSkip hv _ => simp at hv
        | mutLoan hv _ _ _ => simp at hv
        | virtualMutLoan hv _ _ _ => simp at hv
        | fakeMutLoan hv _ _ _ => simp at hv
        | virtualMutLoanSkip hv _ => simp at hv
        | fakeMutLoanSkip hv _ => simp at hv
        | shrLoan hv _ _ _ => simp at hv
        | box hv _ _ => simp at hv
        | botBot hv _ _ => simp at hv
        | botEnter hv _ => simp at hv
        | shrLoanLeft hv _ => simp at hv
      case bot =>
        intro Λ v v' v_inner v'_inner τ_b hv hv' hsubInner
          hforget hcompat ih _ Δ τ hsize hΓΔ hwf hshared
        subst v
        subst v'
        exact .botEnter rfl
          (ih Δ τ hsize hΓΔ hwf hshared)
      case botBotEmpty =>
        intro Λ v v' τ₀ τ₁ hv hv' hcompat
          Δ τ hsize hΓΔ hwf hshared
        subst v
        subst v'
        have hsubSelf : Subtype Γ Λ
            (.bot none τ₀) (.bot none τ₁) :=
          .botBotEmpty rfl rfl hcompat
        cases hshared with
        | botBot hsource hτ hview =>
            injection hsource
            subst_vars
            exact .botBot rfl rfl
              (BC.Compat.trans (BC.Compat.symm hcompat) hview)
        | bot hτ hview =>
            exact .bot hτ (hview.subtype hsubSelf)
        | mutLoanRight hτ hinner =>
            refine .mutLoanRight hτ ?_
            exact ihFuel (by
              rw [hτ] at hsize
              simp only [BC.Value.mutLoan.sizeOf_spec] at hsize
              omega)
              (ctxLe_trans hΓΔ (BC.Ctx.Le.kill_self Δ _))
              (hwf.mono (BC.Ctx.Le.kill_self Δ _)) hinner hsubSelf
        | shrLoanDeadRight hτ hdead hinner =>
            refine .shrLoanDeadRight hτ hdead ?_
            exact ihFuel (by
              rw [hτ] at hsize
              simp only [BC.Value.shrLoan.sizeOf_spec] at hsize
              omega) hΓΔ hwf hinner hsubSelf
        | mutBorrowDeadRight hτ hdead hview =>
            exact .mutBorrowDeadRight hτ hdead (hview.subtype hsubSelf)
        | shrBorrowDeadRight hτ hdead hview =>
            exact .shrBorrowDeadRight hτ hdead (hview.subtype hsubSelf)
        | botEnter hsource _ => simp at hsource
        | lit hv _ => simp at hv
        | pair hv _ _ _ => simp at hv
        | mutBorrow hv _ _ _ _ => simp at hv
        | deadMutBorrow hv _ _ _ _ => simp at hv
        | deadMutBorrowSkip hv _ => simp at hv
        | shrBorrow hv _ _ _ => simp at hv
        | deadShrBorrow hv _ _ _ => simp at hv
        | deadShrBorrowSkip hv _ => simp at hv
        | mutLoan hv _ _ _ => simp at hv
        | virtualMutLoan hv _ _ _ => simp at hv
        | fakeMutLoan hv _ _ _ => simp at hv
        | virtualMutLoanSkip hv _ => simp at hv
        | fakeMutLoanSkip hv _ => simp at hv
        | shrLoan hv _ _ _ => simp at hv
        | box hv _ _ => simp at hv
        | shrLoanLeft hv _ => simp at hv
      case botBotSameValue =>
        intro Λ v v' v_inner τ₀ τ₁ τ_v hv hv' hcompat hto
          hinnerCompat Δ τ hsize hΓΔ hwf hshared
        subst v
        subst v'
        have hsubSelf : Subtype Γ Λ
            (.bot (some v_inner) τ₀) (.bot (some v_inner) τ₁) :=
          .botBotSameValue rfl rfl hcompat hto hinnerCompat
        cases hshared with
        | botBot hsource hτ hview =>
            injection hsource
            subst_vars
            exact .botBot rfl rfl
              (BC.Compat.trans (BC.Compat.symm hcompat) hview)
        | botEnter hsource hinner =>
            injection hsource with heqv heqτ
            injection heqv
            subst_vars
            exact .botEnter rfl hinner
        | bot hτ hview =>
            exact .bot hτ (hview.subtype hsubSelf)
        | mutLoanRight hτ hinner =>
            refine .mutLoanRight hτ ?_
            exact ihFuel (by
              rw [hτ] at hsize
              simp only [BC.Value.mutLoan.sizeOf_spec] at hsize
              omega)
              (ctxLe_trans hΓΔ (BC.Ctx.Le.kill_self Δ _))
              (hwf.mono (BC.Ctx.Le.kill_self Δ _)) hinner hsubSelf
        | shrLoanDeadRight hτ hdead hinner =>
            refine .shrLoanDeadRight hτ hdead ?_
            exact ihFuel (by
              rw [hτ] at hsize
              simp only [BC.Value.shrLoan.sizeOf_spec] at hsize
              omega) hΓΔ hwf hinner hsubSelf
        | mutBorrowDeadRight hτ hdead hview =>
            exact .mutBorrowDeadRight hτ hdead (hview.subtype hsubSelf)
        | shrBorrowDeadRight hτ hdead hview =>
            exact .shrBorrowDeadRight hτ hdead (hview.subtype hsubSelf)
        | lit hv _ => simp at hv
        | pair hv _ _ _ => simp at hv
        | mutBorrow hv _ _ _ _ => simp at hv
        | deadMutBorrow hv _ _ _ _ => simp at hv
        | deadMutBorrowSkip hv _ => simp at hv
        | shrBorrow hv _ _ _ => simp at hv
        | deadShrBorrow hv _ _ _ => simp at hv
        | deadShrBorrowSkip hv _ => simp at hv
        | mutLoan hv _ _ _ => simp at hv
        | virtualMutLoan hv _ _ _ => simp at hv
        | fakeMutLoan hv _ _ _ => simp at hv
        | virtualMutLoanSkip hv _ => simp at hv
        | fakeMutLoanSkip hv _ => simp at hv
        | shrLoan hv _ _ _ => simp at hv
        | box hv _ _ => simp at hv
        | shrLoanLeft hv _ => simp at hv
      case botBotValue =>
        intro Λ v v' v_inner w_inner τ₀ τ₁ hv hv' hcompat
          hsubInner hforget hinnerCompat ih _
          Δ τ hsize hΓΔ hwf hshared
        subst v
        subst v'
        have hsubSelf : Subtype Γ Λ
            (.bot (some v_inner) τ₀) (.bot (some w_inner) τ₁) :=
          .botBotValue rfl rfl hcompat hsubInner hforget hinnerCompat
        cases hshared with
        | botBot hsource hτ hview =>
            injection hsource
            subst_vars
            exact .botBot rfl rfl
              (BC.Compat.trans (BC.Compat.symm hcompat) hview)
        | botEnter hsource hinner =>
            injection hsource with heqv heqτ
            injection heqv
            subst_vars
            exact .botEnter rfl
              (ih Δ τ hsize hΓΔ hwf.2.2 hinner)
        | bot hτ hview =>
            exact .bot hτ (hview.subtype hsubSelf)
        | mutLoanRight hτ hinner =>
            refine .mutLoanRight hτ ?_
            exact ihFuel (by
              rw [hτ] at hsize
              simp only [BC.Value.mutLoan.sizeOf_spec] at hsize
              omega)
              (ctxLe_trans hΓΔ (BC.Ctx.Le.kill_self Δ _))
              (hwf.mono (BC.Ctx.Le.kill_self Δ _)) hinner hsubSelf
        | shrLoanDeadRight hτ hdead hinner =>
            refine .shrLoanDeadRight hτ hdead ?_
            exact ihFuel (by
              rw [hτ] at hsize
              simp only [BC.Value.shrLoan.sizeOf_spec] at hsize
              omega) hΓΔ hwf hinner hsubSelf
        | mutBorrowDeadRight hτ hdead hview =>
            exact .mutBorrowDeadRight hτ hdead (hview.subtype hsubSelf)
        | shrBorrowDeadRight hτ hdead hview =>
            exact .shrBorrowDeadRight hτ hdead (hview.subtype hsubSelf)
        | lit hv _ => simp at hv
        | pair hv _ _ _ => simp at hv
        | mutBorrow hv _ _ _ _ => simp at hv
        | deadMutBorrow hv _ _ _ _ => simp at hv
        | deadMutBorrowSkip hv _ => simp at hv
        | shrBorrow hv _ _ _ => simp at hv
        | deadShrBorrow hv _ _ _ => simp at hv
        | deadShrBorrowSkip hv _ => simp at hv
        | mutLoan hv _ _ _ => simp at hv
        | virtualMutLoan hv _ _ _ => simp at hv
        | fakeMutLoan hv _ _ _ => simp at hv
        | virtualMutLoanSkip hv _ => simp at hv
        | fakeMutLoanSkip hv _ => simp at hv
        | shrLoan hv _ _ _ => simp at hv
        | box hv _ _ => simp at hv
        | shrLoanLeft hv _ => simp at hv
      case mutBorrowDeadRight =>
        intro Λ v v' α τ_p τ_c hv' hdead
          hforget hpc hcompat _
          Δ τ hsize hΓΔ hwf hshared
        exact .deadMutBorrowSkip hv'
          hshared
      case shrBorrowDeadRight =>
        intro Λ v v' α τ_b hv' hdead
          hforget hcompat _
          Δ τ hsize hΓΔ hwf hshared
        exact .deadShrBorrowSkip hv'
          hshared
      case virtualMutLoanRight =>
        intro Λ v v' v_inner v'_inner α τ_f τ_v τs hv hv'
          hlive hsubInner hforget hto hbase hseq ih _
          Δ τ hsize hΓΔ hwf hshared
        subst v
        subst v'
        exact .virtualMutLoanSkip rfl
          (ih Δ τ hsize hΓΔ hwf hshared)
      case fakeMutLoanRight =>
        intro Λ v v' v_inner v'_inner α hv hv' hsubInner ih
          Δ τ hsize hΓΔ hwf hshared
        subst v
        subst v'
        exact .fakeMutLoanSkip rfl
          (ih Δ τ hsize hΓΔ hwf hshared)
      case shrLoanRight =>
        intro Λ v v' v_inner v'_inner ℓ α hv hv' hfresh
          hsubInner ih Δ τ hsize hΓΔ hwf hshared
        subst v
        subst v'
        exact .shrLoanLeft rfl
          (ih Δ τ hsize hΓΔ hwf hshared)
      case lit => intros; trivial
      case pair => intros; trivial
      case mutBorrow => intros; trivial
      case deadMutBorrow => intros; trivial
      case mutLoan => intros; trivial
      case virtualMutLoan => intros; trivial
      case fakeMutLoan => intros; trivial
      case shrLoan => intros; trivial
      case shrBorrow => intros; trivial
      case deadShrBorrow => intros; trivial
      case box => intros; trivial
      case bot => intros; trivial
  exact key (sizeOf τ + 1) (by omega) hΓΔ hwf hshared hsub

/-- Ordinary LLBCα subtyping preserves every shared view of a well-formed value.

This is one of the the key theorems to prove that ending a (virtual) mutable loan is sound:
when doing so we have to make sure the shared views over the mutable loan are preserved.
The idea (and it is actually used in the proof of the theorem itself) is that when ending
the (virtual) mutable loan, we can update the hidden/given back value through subtyping
by making it go through the chain of future views stored in the loan. As subtyping preserves
shared views, we know that the final value we derive will respect all the intermediate shared
views we saved in the snapshot. -/
theorem SharedSubtypeVT.subtype {Γ : LftCtx} {Λ : Finset LoanId}
    {v v' : Value} {τ : BC.Value}
    (hwf : v.WellFormed Γ)
    (hshared : SharedSubtypeVT Γ v τ)
    (hsub : Subtype Γ Λ v v') :
    SharedSubtypeVT Γ v' τ :=
  SharedSubtypeVT.subtype_structural (ctxLe_refl Γ) hwf hshared hsub

end BorrowCheck.LLBCA
