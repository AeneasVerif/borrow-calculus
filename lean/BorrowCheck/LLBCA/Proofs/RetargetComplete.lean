import BorrowCheck.LLBCA.Proofs.Retarget
import BorrowCheck.LLBCA.Proofs.Retarget
import BorrowCheck.LLBCA.Proofs.Sim.Operand.Copy
import BorrowCheck.LLBCA.Proofs.Subtyping.SharedViewPreservation

namespace BorrowCheck.LLBCA

open BorrowCheck.BC (LftCtx)

private structure Value.RetargetResult (Γ : LftCtx) (Ω : Env)
    (Λ : Finset LoanId) (source : Value) (targetTy : BC.Value) where
  target : Value
  sub : Subtype Γ Λ source target
  toBC : ToBC target targetTy
  allLive : Value.AllValidLifetimes Γ target
  wellFormed : Value.WellFormed Γ target
  mutBorrowLinked : target.MutBorrowLinked Γ Ω
  sharedBorrowLinked : target.SharedBorrowLinked Γ Ω

private theorem Value.RetargetResult.toRetargets
    {Γ : LftCtx} {Ω : Env} {Λ : Finset LoanId}
    {source : Value} {targetTy : BC.Value}
    (h : Value.RetargetResult Γ Ω Λ source targetTy) :
    Value.Retargets Γ Ω Λ source targetTy :=
  ⟨h.target, h.sub, h.toBC, h.allLive, h.wellFormed,
    h.wellFormed.mutLoanLinked, h.mutBorrowLinked,
    h.sharedBorrowLinked⟩

private theorem Forgettable.of_toBC
    {Γ : LftCtx} {track : Option Lifetime} {inside : Bool}
    {v : Value} {τ : BC.Value}
    (hΓ : LftCtxWellFormed Γ)
    (hal : Value.AllValidLifetimes Γ v)
    (hwt : v.WellFormed Γ) (hto : ToBC v τ)
    (h : BC.Forgettable Γ track inside τ) :
    Forgettable Γ track inside v := by
  have key : ∀ n, ∀ {track : Option Lifetime} {inside : Bool}
      {v : Value} {τ : BC.Value},
      Value.AllValidLifetimes Γ v → v.WellFormed Γ → ToBC v τ →
      BC.Forgettable Γ track inside τ → sizeOf τ < n →
      Forgettable Γ track inside v := by
    intro n
    induction n with
    | zero =>
        intro track inside v τ hal hwt hto h hsize
        omega
    | succ n ih =>
      intro track inside v τ hal hwt hto h hsize
      cases h with
      | box hτ hinner =>
          subst hτ
          obtain ⟨v_inner, rfl, hto_inner⟩ := toBC_box_inv hto
          exact .box rfl
            (ih hal hwt hto_inner hinner (by simp_all; omega))
      | pair hτ h₀ h₁ =>
          subst hτ
          obtain ⟨v₀, v₁, rfl, hto₀, hto₁⟩ := toBC_pair_inv hto
          exact .pair rfl
            (ih hal.1 hwt.1 hto₀ h₀ (by simp_all; omega))
            (ih hal.2 hwt.2 hto₁ h₁ (by simp_all; omega))
      | lit hτ =>
          subst hτ
          cases hto with
          | lit hv hty => exact .lit hv
          | _ => simp_all
      | mutBorrow hτ hsub hinner =>
          subst hτ
          rcases toBC_mutBorrow_inv hto with
            ⟨ℓ, α₀, v_cur, rfl, hto_cur⟩ | ⟨v_inner, rfl⟩
          · exact .mutBorrow rfl hto_cur hsub
              (ih hal.2.2.2 hwt.2.2 hto_cur hinner
                (by simp_all; omega))
          · exact .deadMutBorrow rfl
              (.mutBorrow rfl hsub hinner)
      | shrBorrow hτ =>
          subst hτ
          rcases toBC_shrBorrow_inv hto with
            ⟨ℓ, P, α₀, τ₀, rfl⟩ | ⟨v_inner, rfl⟩
          · exact .shrBorrow rfl
          · exact .deadShrBorrow rfl
      | mutLoan hτ hinner hallow =>
          subst hτ
          rcases toBC_mutLoan_inv hto with
            ⟨ℓ, α₀, α, τ_f, τs, rfl, rfl, hlatest⟩ |
            ⟨α₀, α, v_inner, τ_f, τs, rfl, rfl, hlatest⟩ |
            ⟨v_inner, rfl, hto_inner⟩
          · subst hlatest
            exact .mutLoan rfl (.mutLoan rfl hinner hallow)
          · subst hlatest
            cases inside with
            | false =>
                rcases hallow with hfalse | hdead
                · simp at hfalse
                · exact (hΓ.not_live_of_dead hdead hal.2.1).elim
            | true =>
                exact .virtualMutLoan rfl
                  (.mutLoan rfl hinner hallow)
                  hwt.2.2.2.2.retrack
          · exact .fakeMutLoan rfl hallow
              (ih hal.2 hwt hto_inner hinner (by simp_all; omega))
      | shrLoan hτ hinner hallow =>
          subst hτ
          obtain ⟨ℓ, v_inner, rfl, hto_inner⟩ := toBC_shrLoan_inv hto
          exact .shrLoan rfl hallow
            (ih hal.2 hwt hto_inner hinner (by simp_all; omega))
      | bot hτ =>
          subst hτ
          cases hto with
          | bot hv hty => exact .bot hv
          | lit _ hty => simp [BC.Literal.Val.toType] at hty
          | pair _ hty _ _ => simp at hty
          | mutLoan _ hty => simp at hty
          | mutBorrow _ _ hty => simp at hty
          | deadMutBorrow _ hty => simp at hty
          | virtualMutLoan _ hty => simp at hty
          | fakeMutLoan _ _ hty => simp at hty
          | shrLoan _ _ hty => simp at hty
          | shrBorrow _ hty => simp at hty
          | deadShrBorrow _ hty => simp at hty
          | box _ _ hty => simp at hty
  exact key (sizeOf τ + 1) hal hwt hto h (Nat.lt_succ_self _)

private theorem subtypeSequence.append_one
    {Γ : LftCtx} {τ_f τ' : BC.Value} {τs : List BC.Value}
    (hseq : subtypeSequence Γ τ_f τs)
    (hsub : BC.Subtype Γ (latestFuture τ_f τs) τ') :
    subtypeSequence Γ τ_f (τs ++ [τ']) := by
  induction τs generalizing τ_f with
  | nil => exact ⟨hsub, trivial⟩
  | cons τ τs ih =>
      exact ⟨hseq.1, ih hseq.2 hsub⟩

private theorem BC.Value.sizeOf_lt_shrLoan
    {α : Option Lifetime} {τ : BC.Value} :
    sizeOf τ < sizeOf (BC.Value.shrLoan α τ) := by
  simp_wf
  omega

@[simp] private theorem Nat.sub_one_lt_of_lt
    {m n : Nat} (h : m < n) : n - 1 < n :=
  Nat.sub_lt (Nat.zero_lt_of_lt h) (by omega)

set_option maxHeartbeats 1000000 in
private theorem BC.Subtype.retargetValueAux
    {Γ : LftCtx} {τ targetTy : BC.Value}
    {Ω : Env} {ρ : BC.Path} {Λ : Finset LoanId} {v : Value}
    (rank sourceRank : Nat)
    (hrank : sizeOf targetTy < rank)
    (hsourceRank : sizeOf v < sourceRank)
    (hΓ : LftCtxWellFormed Γ) (hsub : BC.Subtype Γ τ targetTy)
    (hwf : Env.WellFormedAndLive Γ Ω)
    (hread : EnvRead Ω ρ v)
    (hto : ToBC v τ)
    (hal : Value.AllValidLifetimes Γ v)
    (hwt : Value.WellFormed Γ v)
    (hmutb : v.MutBorrowLinked Γ Ω)
    (hshared : v.SharedBorrowLinked Γ Ω)
    (hvalid : v.loanSet ⊆ Λ)
    (hal' : BC.Value.AllLive Γ targetTy) :
    Value.Retargets Γ Ω Λ v targetTy := by
  cases hsub with
  | refl heq =>
      subst heq
      exact ⟨v, .refl rfl, hto, hal, hwt,
        hwt.mutLoanLinked, hmutb, hshared⟩
  | box hv ht hinner =>
      subst hv
      subst ht
      obtain ⟨v_inner, rfl, hto_inner⟩ := toBC_box_inv hto
      have hread_inner := hread.append
        (Read.derefBox rfl rfl (Read.base rfl rfl))
      obtain ⟨target, hsub_t, hto_t, hal_t, hwt_t,
        hmutl_t, hmutb_t, hshared_t⟩ :=
        BC.Subtype.retargetValueAux (rank - 1) sourceRank
        (by simp_all; omega) (by simp_all; omega) hΓ hinner
        hwf hread_inner hto_inner hal hwt
        (by
          intro Q ℓ α₀ α τ_p v_c hr
          exact hmutb (Read.derefBox rfl rfl hr))
        (by
          intro Q ℓ P α₀ τ₀ α τ hr
          exact hshared (Read.derefBox rfl rfl hr))
        hvalid hal'
      exact ⟨.box target, .box rfl rfl hsub_t,
        .box rfl hto_t rfl, hal_t, hwt_t,
        (by
          intro Q ℓ α₀ α τ_f τs hr
          cases hr with
          | derefBox hv _ hr =>
              injection hv with hv
              subst hv
              exact hmutl_t hr
          | _ => simp_all), (by
            intro Q ℓ α₀ α τ_p v_c hr
            cases hr with
            | derefBox hv _ hr =>
                injection hv with hv
                subst hv
                exact hmutb_t hr
            | _ => simp_all), (by
            intro Q ℓ P α₀ τ₀ α τ hr
            cases hr with
            | derefBox hv _ hr =>
                injection hv with hv
                subst hv
                exact hshared_t hr
            | _ => simp_all)⟩
  | pair hv ht hleft hright =>
      subst hv
      subst ht
      obtain ⟨v₀, v₁, rfl, hto₀, hto₁⟩ := toBC_pair_inv hto
      have hvalid₀ : v₀.loanSet ⊆ Λ ∪ v₁.loanSet := by
        intro ℓ hℓ
        exact Finset.mem_union.mpr (Or.inl
          (hvalid (by simp [Value.loanSet_pair, hℓ])))
      obtain ⟨target₀, hsub₀, hto_t₀, hal_t₀, hwt_t₀,
        hmutl_t₀, hmutb_t₀, hshared_t₀⟩ :=
        BC.Subtype.retargetValueAux (rank - 1) sourceRank
        (by simp_all; omega) (by simp_all; omega) hΓ hleft
        (Λ := Λ ∪ v₁.loanSet)
        hwf (hread.append
          (Read.fieldFst rfl rfl (Read.base rfl rfl)))
        hto₀ hal.1 hwt.1
        (by
          intro Q ℓ α₀ α τ_p v_c hr
          exact hmutb (Read.fieldFst rfl rfl hr))
        (by
          intro Q ℓ P α₀ τ₀ α τ hr
          exact hshared (Read.fieldFst rfl rfl hr))
        hvalid₀ hal'.1
      have hvalid₁ : v₁.loanSet ⊆
          (Λ ∪ v₀.loanSet) ∪ target₀.loanSet := by
        intro ℓ hℓ
        exact Finset.mem_union.mpr (Or.inl
          (Finset.mem_union.mpr (Or.inl
            (hvalid (by simp [Value.loanSet_pair, hℓ])))))
      obtain ⟨target₁, hsub₁, hto_t₁, hal_t₁, hwt_t₁,
        hmutl_t₁, hmutb_t₁, hshared_t₁⟩ :=
        BC.Subtype.retargetValueAux (rank - 1) sourceRank
        (by simp_all; omega) (by simp_all; omega) hΓ hright
        (Λ := (Λ ∪ v₀.loanSet) ∪ target₀.loanSet)
        hwf (hread.append
          (Read.fieldSnd rfl rfl (Read.base rfl rfl)))
        hto₁ hal.2 hwt.2
        (by
          intro Q ℓ α₀ α τ_p v_c hr
          exact hmutb (Read.fieldSnd rfl rfl hr))
        (by
          intro Q ℓ P α₀ τ₀ α τ hr
          exact hshared (Read.fieldSnd rfl rfl hr))
        hvalid₁ hal'.2
      exact ⟨.pair target₀ target₁,
        .pair rfl rfl hsub₀ hsub₁,
        .pair rfl rfl hto_t₀ hto_t₁,
        ⟨hal_t₀, hal_t₁⟩, ⟨hwt_t₀, hwt_t₁⟩,
        (by
          intro Q ℓ α₀ α τ_f τs hr
          cases hr with
          | fieldFst hv _ hr =>
              injection hv with hv₀ hv₁
              subst hv₀
              exact hmutl_t₀ hr
          | fieldSnd hv _ hr =>
              injection hv with hv₀ hv₁
              subst hv₁
              exact hmutl_t₁ hr
          | _ => simp_all), (by
            intro Q ℓ α₀ α τ_p v_c hr
            cases hr with
            | fieldFst hv _ hr =>
                injection hv with hv₀ hv₁
                subst hv₀
                exact hmutb_t₀ hr
            | fieldSnd hv _ hr =>
                injection hv with hv₀ hv₁
                subst hv₁
                exact hmutb_t₁ hr
            | _ => simp_all), (by
            intro Q ℓ P α₀ τ₀ α τ hr
            cases hr with
            | fieldFst hv _ hr =>
                injection hv with hv₀ hv₁
                subst hv₀
                exact hshared_t₀ hr
            | fieldSnd hv _ hr =>
                injection hv with hv₀ hv₁
                subst hv₁
                exact hshared_t₁ hr
            | _ => simp_all)⟩
  | shrLoan hv ht hle hinner =>
      subst hv
      subst ht
      obtain ⟨ℓ, v_inner, rfl, hto_inner⟩ := toBC_shrLoan_inv hto
      have hvalid_inner : v_inner.loanSet ⊆ insert ℓ Λ := by
        intro k hk
        exact Finset.mem_insert.mpr (Or.inr
          (hvalid (by simp [Value.loanSet_shrLoan, hk])))
      obtain ⟨target, hsub_t, hto_t, hal_t, hwt_t,
        hmutl_t, hmutb_t, hshared_t⟩ :=
        BC.Subtype.retargetValueAux (rank - 1) sourceRank
        (by simp_all; omega) (by simp_all; omega) hΓ hinner
        (Λ := insert ℓ Λ)
          hwf (hread.append
            (Read.shrLoan rfl rfl (Read.base rfl rfl)))
          hto_inner hal.2 hwt
          (by
            intro Q k α₀ α τ_p v_c hr
            exact hmutb (Read.shrLoan rfl rfl hr))
          (by
            intro Q k P α₀ τ₀ α τ hr
            exact hshared (Read.shrLoan rfl rfl hr))
          hvalid_inner hal'.2
      have hsub_out : Subtype Γ Λ
          (.shrLoan ℓ _ v_inner) (.shrLoan ℓ _ target) :=
        .shrLoan rfl rfl hle hsub_t
      have hwt_out := hwt.subtype hsub_out
      exact ⟨.shrLoan ℓ _ target, hsub_out,
        .shrLoan rfl hto_t rfl, ⟨hal'.1, hal_t⟩, hwt_out,
        hwt_out.mutLoanLinked, (by
          intro Q k α₀ α τ_p v_c hr
          cases hr with
          | shrLoan hv _ hr =>
              injection hv with _ _ hv
              subst hv
              exact hmutb_t hr
          | _ => simp_all), (by
          intro Q k P α₀ τ₀ α τ hr
          cases hr with
          | shrLoan hv _ hr =>
              injection hv with _ _ hv
              subst hv
              exact hshared_t hr
          | _ => simp_all)⟩
  | shrBorrow hv ht hle hinner =>
      rename_i α β τ τ'
      subst hv
      subst ht
      rcases toBC_shrBorrow_inv hto with
        ⟨ℓ, P, α₀, τ₀, rfl⟩ | ⟨v_inner, rfl⟩
      · have hsub_out : Subtype Γ Λ
          (.shrBorrow ℓ P α₀ τ₀ α τ)
          (.shrBorrow ℓ P α₀ τ₀ β τ') :=
          .shrBorrow rfl rfl hle hinner
        have hwt_out := hwt.subtype hsub_out
        have hshared_out : Value.SharedBorrowLinked Γ Ω
            (.shrBorrow ℓ P α₀ τ₀ β τ') := by
          intro Q k P' β₀ σ₀ β σ hr
          cases hr with
          | base hQ heq =>
              subst hQ
              injection heq with _ _ _ _ _ _
              subst_vars
              exact hshared (Read.base rfl rfl)
          | _ => simp_all
        exact ⟨.shrBorrow ℓ P α₀ τ₀ β τ', hsub_out,
          .shrBorrow rfl rfl,
          ⟨hal.1, hal.2.1, hal'.1, hal'.2⟩, hwt_out,
          hwt_out.mutLoanLinked, (by
            intro Q k α₀ α τ_p v_c hr
            cases hr <;> simp_all), hshared_out⟩
      · cases v_inner with
        | none =>
            have hsub_out : Subtype Γ Λ
                (.deadShrBorrow α τ none)
                (.deadShrBorrow β τ' none) :=
              .deadShrBorrow rfl rfl hle hinner
            have hwt_out := hwt.subtype hsub_out
            exact ⟨.deadShrBorrow β τ' none, hsub_out,
              .deadShrBorrow rfl rfl,
              ⟨hal'.1, hal'.2⟩, hwt_out,
              hwt_out.mutLoanLinked, (by
                intro Q k α₀ α τ_p v_c hr
                cases hr <;> simp_all), (by
                intro Q k P α₀ τ₀ α τ hr
                cases hr <;> simp_all)⟩
        | some w =>
            have hsub_out : Subtype Γ Λ
                (.deadShrBorrow α τ (some w))
                (.deadShrBorrow β τ' (some w)) :=
              .deadShrBorrow rfl rfl hle hinner
            have hwt_out := hwt.subtype hsub_out
            exact ⟨.deadShrBorrow β τ' (some w), hsub_out,
              .deadShrBorrow rfl rfl,
              ⟨hal'.1, hal'.2, hal.2.2⟩, hwt_out,
              hwt_out.mutLoanLinked, (by
                intro Q k α₀ α τ_p v_c hr
                cases hr with
                | deadShrBorrow hv _ hr =>
                    injection hv with _ _ hw
                    injection hw with hw
                    subst hw
                    exact hmutb (Read.deadShrBorrow rfl rfl hr)
                | _ => simp_all), (by
                intro Q k P α₀ τ₀ α τ hr
                cases hr with
                | deadShrBorrow hv _ hr =>
                    injection hv with _ _ hw
                    injection hw with hw
                    subst hw
                    exact hshared (Read.deadShrBorrow rfl rfl hr)
                | _ => simp_all)⟩
  | mutBorrow hv ht hle hpromise hcurrent =>
      rename_i α β τ_p τ'_p τ_c τ'_c
      subst hv
      subst ht
      rcases toBC_mutBorrow_inv hto with
        ⟨ℓ, α₀, v_cur, rfl, hto_cur⟩ | ⟨v_inner, rfl⟩
      · have hvalid_cur : v_cur.loanSet ⊆ insert ℓ Λ := by
          intro k hk
          exact Finset.mem_insert.mpr (Or.inr
            (hvalid (by simp [Value.loanSet_mutBorrow, hk])))
        obtain ⟨target, hsub_t, hto_t, hal_t, hwt_t,
          hmutl_t, hmutb_t, hshared_t⟩ :=
          BC.Subtype.retargetValueAux (rank - 1) sourceRank
            (by simp_all; omega) (by simp_all; omega) hΓ hcurrent
            (Λ := insert ℓ Λ)
            hwf (hread.append
              (Read.derefMutBorrow rfl rfl (Read.base rfl rfl)))
            hto_cur hal.2.2.2 hwt.2.2
            (by
              intro Q k α₀' α' τ_p' v_c hr
              exact hmutb (Read.derefMutBorrow rfl rfl hr))
            (by
              intro Q k P α₀' τ₀ α' τ hr
              exact hshared (Read.derefMutBorrow rfl rfl hr))
            hvalid_cur hal'.2.2
        have hsub_out : Subtype Γ Λ
            (.mutBorrow ℓ α₀ α τ_p v_cur)
            (.mutBorrow ℓ α₀ β τ'_p target) :=
          .mutBorrow rfl rfl hle hpromise hsub_t
        have hwt_out := hwt.subtype hsub_out
        have hmutb_out : Value.MutBorrowLinked Γ Ω
            (.mutBorrow ℓ α₀ β τ'_p target) := by
          intro Q k α₀' α' σ_p v_c hr
          cases hr with
          | base hQ heq =>
              subst hQ
              injection heq with hk hα₀ hβ hσ hv
              subst_vars
              obtain ⟨π_l, α_l₀, α_l, τ_f, τs,
                hloan, hrel⟩ := hmutb (Read.base rfl rfl)
              exact ⟨π_l, α_l₀, α_l, τ_f, τs, hloan,
                ⟨hrel.1, BC.Subtype.trans hpromise hrel.2⟩⟩
          | derefMutBorrow hv _ hr =>
              injection hv with _ _ _ _ hv
              subst hv
              exact hmutb_t hr
          | _ => simp_all
        exact ⟨.mutBorrow ℓ α₀ β τ'_p target, hsub_out,
          .mutBorrow rfl hto_t rfl,
          ⟨hal.1, hal'.1, hal'.2.1, hal_t⟩, hwt_out,
          hwt_out.mutLoanLinked, hmutb_out, (by
            intro Q k P α₀' τ₀ α' τ hr
            cases hr with
            | derefMutBorrow hv _ hr =>
                injection hv with _ _ _ _ hv
                subst hv
                exact hshared_t hr
            | _ => simp_all)⟩
      · cases v_inner with
        | none =>
            have hsub_out : Subtype Γ Λ
                (.deadMutBorrow α τ_p τ_c none)
                (.deadMutBorrow β τ'_p τ'_c none) :=
              .deadMutBorrow rfl rfl hle hpromise hcurrent
            have hwt_out := hwt.subtype hsub_out
            exact ⟨.deadMutBorrow β τ'_p τ'_c none, hsub_out,
              .deadMutBorrow rfl rfl,
              ⟨hal'.1, hal'.2.1, hal'.2.2⟩, hwt_out,
              hwt_out.mutLoanLinked, (by
                intro Q k α₀ α τ_p v_c hr
                cases hr <;> simp_all), (by
                intro Q k P α₀ τ₀ α τ hr
                cases hr <;> simp_all)⟩
        | some w =>
            have hsub_out : Subtype Γ Λ
                (.deadMutBorrow α τ_p τ_c (some w))
                (.deadMutBorrow β τ'_p τ'_c (some w)) :=
              .deadMutBorrow rfl rfl hle hpromise hcurrent
            have hwt_out := hwt.subtype hsub_out
            exact ⟨.deadMutBorrow β τ'_p τ'_c (some w), hsub_out,
              .deadMutBorrow rfl rfl,
              ⟨hal'.1, hal'.2.1, hal'.2.2, hal.2.2.2⟩, hwt_out,
              hwt_out.mutLoanLinked, (by
                intro Q k α₀ α τ_p v_c hr
                cases hr with
                | deadMutBorrow hv _ hr =>
                    injection hv with _ _ _ hw
                    injection hw with hw
                    subst hw
                    exact hmutb (Read.deadMutBorrow rfl rfl hr)
                | _ => simp_all), (by
                intro Q k P α₀ τ₀ α τ hr
                cases hr with
                | deadMutBorrow hv _ hr =>
                    injection hv with _ _ _ hw
                    injection hw with hw
                    subst hw
                    exact hshared (Read.deadMutBorrow rfl rfl hr)
                | _ => simp_all)⟩
  | bot hv ht hforget hc =>
      subst hv
      subst ht
      have hforget' := Forgettable.of_toBC hΓ hal hwt hto hforget
      have hcompat : CompatType v _ :=
        ⟨_, hto, BC.Compat.symm hc⟩
      have hsub_out : Subtype Γ Λ v (.bot (some v) _) :=
        .bot rfl rfl (.refl rfl) hforget' hcompat
      have hwt_out : Value.WellFormed Γ (.bot (some v) _) :=
        ⟨hforget', hcompat, hwt⟩
      exact ⟨.bot (some v) _, hsub_out, .bot rfl rfl,
        hal, hwt_out, hwt_out.mutLoanLinked, (by
          intro Q k α₀ α τ_p v_c hr
          cases hr with
          | bot hv _ hr =>
              injection hv with hv _
              injection hv with hv
              subst hv
              exact hmutb hr
          | _ => simp_all), (by
          intro Q k P α₀ τ₀ α τ hr
          cases hr with
          | bot hv _ hr =>
              injection hv with hv _
              injection hv with hv
              subst hv
              exact hshared hr
          | _ => simp_all)⟩
  | mutLoanRight hv ht hinner hforget =>
      rename_i α τ τ'
      subst hv
      subst ht
      cases α with
      | none =>
          obtain ⟨target, hsub_t, hto_t, hal_t, hwt_t,
            hmutl_t, hmutb_t, hshared_t⟩ :=
            BC.Subtype.retargetValueAux (rank - 1) sourceRank
              (by simp_all; omega) hsourceRank hΓ hinner
              hwf hread hto hal hwt hmutb hshared hvalid hal'.2
          have hsub_out : Subtype Γ Λ v (.fakeMutLoan none target) :=
            .fakeMutLoanRight rfl rfl hsub_t
          have hwt_out := hwt.subtype hsub_out
          exact ⟨.fakeMutLoan none target, hsub_out,
            .fakeMutLoan rfl hto_t rfl,
            ⟨trivial, hal_t⟩, hwt_out, hwt_out.mutLoanLinked,
            (by
              intro Q k α₀ α τ_p v_c hr
              cases hr with
              | fakeMutLoan hv _ hr =>
                  injection hv with _ hv
                  subst hv
                  exact hmutb_t hr
              | _ => simp_all), (by
              intro Q k P α₀ τ₀ α τ hr
              cases hr with
              | fakeMutLoan hv _ hr =>
                  injection hv with _ hv
                  subst hv
                  exact hshared_t hr
              | _ => simp_all)⟩
      | some α =>
          have hforget' :=
            Forgettable.of_toBC hΓ hal hwt hto hforget
          have hsub_out : Subtype Γ Λ v
              (.virtualMutLoan α α v τ' []) :=
            .virtualMutLoanRight rfl rfl hal'.1 (.refl rfl)
              hforget' hto hinner trivial
          have hwt_out : Value.WellFormed Γ
              (.virtualMutLoan α α v τ' []) :=
            ⟨hwt, .refl rfl, ⟨_, hto, hinner⟩, trivial, hforget'⟩
          exact ⟨.virtualMutLoan α α v τ' [], hsub_out,
            .virtualMutLoan rfl rfl,
            ⟨hal'.1, hal'.1, hal, hal'.2, by simp⟩,
            hwt_out, hwt_out.mutLoanLinked, (by
              intro Q k α₀ α' τ_p v_c hr
              cases hr with
              | virtualMutLoan hv _ hr =>
                  injection hv with _ _ hv _ _
                  subst hv
                  exact hmutb hr
              | _ => simp_all), (by
              intro Q k P α₀ τ₀ α' τ hr
              cases hr with
              | virtualMutLoan hv _ hr =>
                  injection hv with _ _ hv _ _
                  subst hv
                  exact hshared hr
              | _ => simp_all)⟩
  | mutLoanSame hv ht hinner =>
      rename_i α τ τ'
      subst hv
      subst ht
      obtain ⟨target, hsub_t, hto_t, hal_t, hwt_t,
        hmutl_t, hmutb_t, hshared_t⟩ :=
        BC.Subtype.retargetValueAux (rank - 1) sourceRank
          (by simp_all; omega) hsourceRank hΓ hinner
          hwf hread hto hal hwt hmutb hshared
          hvalid hal'.2
      have hsub_out : Subtype Γ Λ v (.fakeMutLoan α target) :=
        .fakeMutLoanRight rfl rfl hsub_t
      have hwt_out := hwt.subtype hsub_out
      exact ⟨.fakeMutLoan α target, hsub_out,
        .fakeMutLoan rfl hto_t rfl,
        ⟨hal'.1, hal_t⟩, hwt_out, hwt_out.mutLoanLinked,
        (by
          intro Q k α₀ α' τ_p v_c hr
          cases hr with
          | fakeMutLoan hv _ hr =>
              injection hv with _ hv
              subst hv
              exact hmutb_t hr
          | _ => simp_all), (by
          intro Q k P α₀ τ₀ α' τ hr
          cases hr with
          | fakeMutLoan hv _ hr =>
              injection hv with _ hv
              subst hv
              exact hshared_t hr
          | _ => simp_all)⟩
  | shrLoanRight hv ht hinner =>
      rename_i α τ τ'
      subst hv
      subst ht
      obtain ⟨ℓ, hℓ⟩ := exists_freshLoanSet Λ
      obtain ⟨target, hsub_t, hto_t, hal_t, hwt_t,
        hmutl_t, hmutb_t, hshared_t⟩ :=
        BC.Subtype.retargetValueAux (rank - 1) sourceRank
          (by simp_all; omega) hsourceRank hΓ hinner
          (Λ := insert ℓ Λ)
          hwf hread hto hal hwt hmutb hshared
          (Finset.Subset.trans hvalid
            (Finset.subset_insert _ _)) hal'.2
      have hsub_out : Subtype Γ Λ v (.shrLoan ℓ α target) :=
        .shrLoanRight rfl rfl hℓ
          (fun hmem => hℓ (hvalid hmem)) hsub_t
      have hwt_out := hwt.subtype hsub_out
      exact ⟨.shrLoan ℓ α target, hsub_out,
        .shrLoan rfl hto_t rfl, ⟨hal'.1, hal_t⟩,
        hwt_out, hwt_out.mutLoanLinked, (by
          intro Q k α₀ α' τ_p v_c hr
          cases hr with
          | shrLoan hv _ hr =>
              injection hv with _ _ hv
              subst hv
              exact hmutb_t hr
          | _ => simp_all), (by
          intro Q k P α₀ τ₀ α' τ hr
          cases hr with
          | shrLoan hv _ hr =>
              injection hv with _ _ hv
              subst hv
              exact hshared_t hr
          | _ => simp_all)⟩
  | mutLoan hv ht hle hinner =>
      rename_i α β τ τ'
      subst hv
      subst ht
      rcases toBC_mutLoan_inv hto with
        ⟨ℓ, α₀, α', τ_f, τs, rfl, hα, hlatest⟩ |
        ⟨α₀, α', v_inner, τ_f, τs, rfl, hα, hlatest⟩ |
        ⟨v_inner, rfl, hto_inner⟩
      · subst hα
        cases β with
        | none =>
            exact (hΓ.not_le_none hal.2.1 hle).elim
        | some β =>
            have hseq := subtypeSequence.append_one hwt.2
              (hlatest ▸ hinner)
            have hsub_out : Subtype Γ Λ
                (.mutLoan ℓ α₀ α' τ_f τs)
                (.mutLoan ℓ α₀ β τ_f (τs ++ [τ'])) :=
              .mutLoan rfl rfl hle ⟨[τ'], rfl⟩ hseq
            have hwt_out := hwt.subtype hsub_out
            exact ⟨.mutLoan ℓ α₀ β τ_f (τs ++ [τ']),
              hsub_out, .mutLoan rfl (by
                simp [latestFuture_append, latestFuture]),
              ⟨hal.1, hal'.1, hal.2.2.1, by
                intro σ hσ
                simp at hσ
                rcases hσ with hσ | rfl
                · exact hal.2.2.2 σ hσ
                · exact hal'.2⟩,
              hwt_out, hwt_out.mutLoanLinked, (by
                intro Q k α₀ α τ_p v_c hr
                cases hr <;> simp_all), (by
                intro Q k P α₀ τ₀ α τ hr
                cases hr <;> simp_all)⟩
      · subst hα
        cases β with
        | none =>
            exact (hΓ.not_le_none hal.2.1 hle).elim
        | some β =>
            have hseq := subtypeSequence.append_one hwt.2.2.2.1
              (hlatest ▸ hinner)
            obtain ⟨τ_v, hto_v, hbase⟩ := hwt.2.2.1
            have hsub_out : Subtype Γ Λ
                (.virtualMutLoan α₀ α' v_inner τ_f τs)
                (.virtualMutLoan α₀ β v_inner τ_f (τs ++ [τ'])) :=
              .virtualMutLoan rfl rfl hle ⟨[τ'], rfl⟩
                (.refl rfl) hseq hto_v hbase hwt.2.2.2.2
            have hwt_out := hwt.subtype hsub_out
            exact ⟨.virtualMutLoan α₀ β v_inner τ_f (τs ++ [τ']),
              hsub_out, .virtualMutLoan rfl (by
                simp [latestFuture_append, latestFuture]),
              ⟨hal.1, hal'.1, hal.2.2.1, hal.2.2.2.1, by
                intro σ hσ
                simp at hσ
                rcases hσ with hσ | rfl
                · exact hal.2.2.2.2 σ hσ
                · exact hal'.2⟩,
              hwt_out, hwt_out.mutLoanLinked, (by
                intro Q k α_b₀ α_b τ_p v_c hr
                cases hr with
                | virtualMutLoan hv _ hr =>
                    injection hv with _ _ hv _ _
                    subst hv
                    exact hmutb
                      (Read.virtualMutLoan rfl rfl hr)
                | _ => simp_all), (by
                intro Q k P α_b₀ τ₀ α_b τ_b hr
                cases hr with
                | virtualMutLoan hv _ hr =>
                    injection hv with _ _ hv _ _
                    subst hv
                    exact hshared
                      (Read.virtualMutLoan rfl rfl hr)
                | _ => simp_all)⟩
      · obtain ⟨target, hsub_t, hto_t, hal_t, hwt_t,
          hmutl_t, hmutb_t, hshared_t⟩ :=
          BC.Subtype.retargetValueAux (rank - 1) sourceRank
            (by simp_all; omega) (by simp_all; omega) hΓ hinner
            hwf (hread.append
              (Read.fakeMutLoan rfl rfl (Read.base rfl rfl)))
            hto_inner hal.2 hwt
            (by
              intro Q k α₀ α τ_p v_c hr
              exact hmutb (Read.fakeMutLoan rfl rfl hr))
            (by
              intro Q k P α₀ τ₀ α τ hr
              exact hshared (Read.fakeMutLoan rfl rfl hr))
            hvalid hal'.2
        have hsub_out : Subtype Γ Λ
            (.fakeMutLoan α v_inner) (.fakeMutLoan β target) :=
          .fakeMutLoan rfl rfl hle hsub_t
        have hwt_out := hwt.subtype hsub_out
        exact ⟨.fakeMutLoan β target, hsub_out,
          .fakeMutLoan rfl hto_t rfl, ⟨hal'.1, hal_t⟩,
          hwt_out, hwt_out.mutLoanLinked, (by
            intro Q k α₀ α τ_p v_c hr
            cases hr with
            | fakeMutLoan hv _ hr =>
                injection hv with _ hv
                subst hv
                exact hmutb_t hr
            | _ => simp_all), (by
            intro Q k P α₀ τ₀ α τ hr
            cases hr with
            | fakeMutLoan hv _ hr =>
                injection hv with _ hv
                subst hv
                exact hshared_t hr
            | _ => simp_all)⟩
  | mutLoanDeadLeft hv ht hdead hinner =>
      rename_i α τ τ'
      subst hv
      subst ht
      rcases toBC_mutLoan_inv hto with
        ⟨ℓ, α₀, α', τ_f, τs, rfl, hα, hlatest⟩ |
        ⟨α₀, α', v_inner, τ_f, τs, rfl, hα, hlatest⟩ |
        ⟨v_inner, rfl, hto_inner⟩
      · subst hα
        exact (hΓ.not_live_of_dead hdead hal.2.1).elim
      · subst hα
        exact (hΓ.not_live_of_dead hdead hal.2.1).elim
      · obtain ⟨target, hsub_t, hto_t, hal_t, hwt_t,
          hmutl_t, hmutb_t, hshared_t⟩ :=
          BC.Subtype.retargetValueAux rank (sourceRank - 1)
            hrank (by simp_all; omega) hΓ hinner
            hwf (hread.append
              (Read.fakeMutLoan rfl rfl (Read.base rfl rfl)))
            hto_inner hal.2 hwt
            (by
              intro Q k α₀ α τ_p v_c hr
              exact hmutb (Read.fakeMutLoan rfl rfl hr))
            (by
              intro Q k P α₀ τ₀ α τ hr
              exact hshared (Read.fakeMutLoan rfl rfl hr))
            hvalid hal'
        exact ⟨target,
          .fakeMutLoanDeadLeft rfl hdead hsub_t,
          hto_t, hal_t, hwt_t, hmutl_t, hmutb_t, hshared_t⟩
  | shrLoanDeadLeft hv ht hdead hinner =>
      rename_i α τ τ'
      subst hv
      subst ht
      obtain ⟨ℓ, v_inner, rfl, hto_inner⟩ := toBC_shrLoan_inv hto
      cases α with
      | some α =>
          exact (hΓ.not_live_of_dead hdead hal.1).elim
      | none =>
          obtain ⟨target, hsub_t, hto_t, hal_t, hwt_t,
            hmutl_t, hmutb_t, hshared_t⟩ :=
            BC.Subtype.retargetValueAux rank (sourceRank - 1)
              hrank (by simp_all; omega) hΓ hinner
              (Λ := insert ℓ Λ)
              hwf (hread.append
                (Read.shrLoan rfl rfl (Read.base rfl rfl)))
              hto_inner hal.2 hwt
              (by
                intro Q k α₀ α τ_p v_c hr
                exact hmutb (Read.shrLoan rfl rfl hr))
              (by
                intro Q k P α₀ τ₀ α τ hr
                exact hshared (Read.shrLoan rfl rfl hr))
              (by
                intro k hk
                exact Finset.mem_insert.mpr (Or.inr
                  (hvalid (by simp [Value.loanSet_shrLoan, hk]))))
              hal'
          exact ⟨target,
            .shrLoanDeadLeft rfl hdead hsub_t,
            hto_t, hal_t, hwt_t, hmutl_t, hmutb_t, hshared_t⟩
  | mutBorrowDeadRight ht hdead hforget hpc hcompat =>
      subst ht
      have hforget' := Forgettable.of_toBC hΓ hal hwt hto hforget
      have hcompat' : CompatType v (.mutBorrow _ _ _) :=
        ⟨_, hto, hcompat⟩
      have hsub_out : Subtype Γ Λ v
          (.deadMutBorrow _ _ _ (some v)) :=
        .mutBorrowDeadRight rfl hdead hforget' hpc hcompat'
      have hwt_out := hwt.subtype hsub_out
      exact ⟨.deadMutBorrow _ _ _ (some v), hsub_out,
        .deadMutBorrow rfl rfl,
        ⟨hal'.1, hal'.2.1, hal'.2.2, hal⟩,
        hwt_out, hwt_out.mutLoanLinked, (by
          intro Q k α₀ α τ_p v_c hr
          cases hr with
          | deadMutBorrow hv _ hr =>
              injection hv with _ _ _ hv
              injection hv with hv
              subst hv
              exact hmutb hr
          | _ => simp_all), (by
          intro Q k P α₀ τ₀ α τ hr
          cases hr with
          | deadMutBorrow hv _ hr =>
              injection hv with _ _ _ hv
              injection hv with hv
              subst hv
              exact hshared hr
          | _ => simp_all)⟩
  | shrBorrowDeadRight ht hdead hforget hcompat =>
      subst ht
      have hforget' := Forgettable.of_toBC hΓ hal hwt hto hforget
      have hcompat' : CompatType v (.shrBorrow _ _) :=
        ⟨_, hto, hcompat⟩
      have hsub_out : Subtype Γ Λ v
          (.deadShrBorrow _ _ (some v)) :=
        .shrBorrowDeadRight rfl hdead hforget' hcompat'
      have hwt_out := hwt.subtype hsub_out
      exact ⟨.deadShrBorrow _ _ (some v), hsub_out,
        .deadShrBorrow rfl rfl, ⟨hal'.1, hal'.2, hal⟩,
        hwt_out, hwt_out.mutLoanLinked, (by
          intro Q k α₀ α τ_p v_c hr
          cases hr with
          | deadShrBorrow hv _ hr =>
              injection hv with _ _ hv
              injection hv with hv
              subst hv
              exact hmutb hr
          | _ => simp_all), (by
          intro Q k P α₀ τ₀ α τ hr
          cases hr with
          | deadShrBorrow hv _ hr =>
              injection hv with _ _ hv
              injection hv with hv
              subst hv
              exact hshared hr
          | _ => simp_all)⟩
termination_by (rank, sourceRank)
decreasing_by
  try decreasing_tactic
  exact Prod.Lex.left _ _ (Nat.sub_one_lt_of_lt hrank)
  exact Prod.Lex.left _ _ (Nat.sub_one_lt_of_lt hrank)
  exact Prod.Lex.left _ _ (Nat.sub_one_lt_of_lt hrank)
  exact Prod.Lex.left _ _ (Nat.sub_one_lt_of_lt hrank)
  exact Prod.Lex.left _ _ (Nat.sub_one_lt_of_lt hrank)
  exact Prod.Lex.right _ (Nat.sub_one_lt_of_lt hsourceRank)
  exact Prod.Lex.right _ (Nat.sub_one_lt_of_lt hsourceRank)
  exact Prod.Lex.left _ _ (Nat.sub_one_lt_of_lt hrank)
  exact Prod.Lex.left _ _ (Nat.sub_one_lt_of_lt hrank)
  exact Prod.Lex.left _ _ (Nat.sub_one_lt_of_lt hrank)

theorem BC.Subtype.retargetValue
    {Γ : LftCtx} {τ τ' : BC.Value}
    (hΓ : LftCtxWellFormed Γ) (hsub : BC.Subtype Γ τ τ') :
    ∀ {Ω : Env} {ρ : BC.Path} {Λ : Finset LoanId} {v : Value},
      Env.WellFormedAndLive Γ Ω →
      EnvRead Ω ρ v →
      ToBC v τ →
      Value.AllValidLifetimes Γ v →
      Value.WellFormed Γ v →
      v.MutBorrowLinked Γ Ω →
      v.SharedBorrowLinked Γ Ω →
      v.loanSet ⊆ Λ →
      BC.Value.AllLive Γ τ' →
      Value.Retargets Γ Ω Λ v τ' := by
  intro Ω ρ Λ v hwf hread hto hal hwt hmutb hshared hvalid hal'
  exact BC.Subtype.retargetValueAux (sizeOf τ' + 1)
    (sizeOf v + 1) (Nat.lt_succ_self _) (Nat.lt_succ_self _)
    hΓ hsub
    hwf hread hto hal hwt hmutb hshared
    hvalid hal'

end BorrowCheck.LLBCA

/-
ARCHIVED OBSOLETE PROOF MODULE

import BorrowCheck.LLBCA.Proofs.Retarget

namespace BorrowCheck.LLBCA

open BorrowCheck.BC (LftCtx)

theorem BC.Subtype.retargetValue {Γ : LftCtx} {τ τ' : BC.Value}
    (hΓ : LftCtxWellFormed Γ) (hsub : BC.Subtype Γ τ τ') :
    ∀ {Ω : Env} {ρ : BC.Path} {Λ : Finset LoanId} {v : Value},
      Env.WellFormedAndLive Γ Ω →
      EnvRead Ω ρ v →
      ToBC v τ →
      Value.AllLive Γ v →
      Value.WellFormed Γ v →
      v.MutLoanLinked Γ →
      v.MutBorrowLinked Γ Ω →
      v.SharedBorrowLinked Γ Ω →
      v.loanSet ⊆ Λ →
      BC.Value.AllLive Γ τ' →
      Value.Retargets Γ Ω Λ v τ' := by
  /- INCOMPLETE PROOF: completeness must be rebuilt for the current `Subtype`
     constructors and environment-free `Value.WellFormed`. -/
  sorry

theorem BC.Subtype.retargetValueCore {Γ : LftCtx} {τ τ' : BC.Value}
    (hΓ : LftCtxWellFormed Γ) (hsub : BC.Subtype Γ τ τ') :
    ∀ {Ω : Env} {ρ : BC.Path} {Λ : Finset LoanId} {v : Value},
      Env.WellFormedAndLive Γ Ω →
      EnvRead Ω ρ v →
      ToBC v τ →
      Value.AllLive Γ v →
      Value.WellFormed Γ v →
      v.MutLoanLinked Γ →
      v.MutBorrowLinked Γ Ω →
      v.SharedBorrowLinked Γ Ω →
      v.loanSet ⊆ Λ →
      BC.Value.AllLive Γ τ' →
      Value.CoreRetargets Γ Ω Λ v τ' := by
  /- INCOMPLETE PROOF: same completeness obligation as `retargetValue`, without
     requiring target annotation liveness. -/
  sorry

end BorrowCheck.LLBCA

/-
ARCHIVED PRE-REPAIR PROOF BODY

import BorrowCheck.LLBCA.Proofs.Retarget
import BorrowCheck.LLBCA.Proofs.Sim.Operand.Copy

namespace BorrowCheck.LLBCA

open BorrowCheck.BC (LftCtx)

theorem Value.sharedSubtypeVT_toBC {Γ : LftCtx} {Ω : Env}
    {v : Value}
    (hvml : v.VmlLinked Γ)
    (hmut : v.MutLoanLinked Γ)
    (hborrow : v.MutBorrowLinked Γ Ω)
    (hshared : v.SharedBorrowLinked Γ Ω) :
    SharedSubtypeVT Γ Ω v v.toBC := by
  induction hsize : sizeOf v using Nat.strong_induction_on generalizing v with
  | h n ih =>
    cases v with
    | lit lv =>
        exact .lit rfl rfl rfl
    | pair v₀ v₁ =>
        exact .pair rfl rfl
          (ih (sizeOf v₀) (by simp at hsize ⊢; omega)
            (Value.VmlLinked.of_pair_fst hvml)
            (by
              intro Q ℓ α_s α τ_s τ_f hread
              exact hmut (Read.fieldFst rfl rfl hread))
            (by
              intro Q ℓ β τ_p v_c hread
              exact hborrow (Read.fieldFst rfl rfl hread))
            (by
              intro Q ℓ P α τ hread
              exact hshared (Read.fieldFst rfl rfl hread))
            rfl)
          (ih (sizeOf v₁) (by simp at hsize ⊢; omega)
            (Value.VmlLinked.of_pair_snd hvml)
            (by
              intro Q ℓ α_s α τ_s τ_f hread
              exact hmut (Read.fieldSnd rfl rfl hread))
            (by
              intro Q ℓ β τ_p v_c hread
              exact hborrow (Read.fieldSnd rfl rfl hread))
            (by
              intro Q ℓ P α τ hread
              exact hshared (Read.fieldSnd rfl rfl hread))
            rfl)
    | mutLoan ℓ α_s α τ_s τ_f =>
        obtain ⟨hle, _, hrel⟩ := hmut (Read.base rfl rfl)
        exact .mutLoan rfl rfl hle hrel
    | mutBorrow ℓ β τ_p v_c =>
        obtain ⟨π_l, α_s, α, τ_s, τ_f, hloan, hle⟩ :=
          hborrow (Read.base rfl rfl)
        exact .mutBorrow rfl rfl hloan hle BC.Compat.refl
          (ih (sizeOf v_c) (by simp at hsize ⊢; omega)
            (Value.VmlLinked.of_mutBorrow hvml)
            (by
              intro Q ℓ α_s α τ_s τ_f hread
              exact hmut (Read.derefMutBorrow rfl rfl hread))
            (by
              intro Q ℓ β τ_p v_c hread
              exact hborrow (Read.derefMutBorrow rfl rfl hread))
            (by
              intro Q ℓ P α τ hread
              exact hshared (Read.derefMutBorrow rfl rfl hread))
            rfl)
    | virtualMutLoan α_s α v_inner τ_s τ_f =>
        obtain ⟨hle, _, hrel⟩ := hvml (Read.base rfl rfl)
        exact .virtualMutLoan rfl rfl hle hrel
    | shrLoan ℓ α v_inner =>
        exact .shrLoan rfl rfl (BC.LftLe.refl rfl)
          (ih (sizeOf v_inner) (by simp at hsize ⊢; omega)
            (Value.VmlLinked.of_shrLoan hvml)
            (by
              intro Q k α_s β τ_s τ_f hread
              exact hmut (Read.shrLoan rfl rfl hread))
            (by
              intro Q k β τ_p v_c hread
              exact hborrow (Read.shrLoan rfl rfl hread))
            (by
              intro Q k P β τ hread
              exact hshared (Read.shrLoan rfl rfl hread))
            rfl)
    | shrBorrow ℓ P α τ =>
        obtain ⟨π_l, π', β, v_l, v', hloan, hle, hpe, hrel⟩ :=
          hshared (Read.base rfl rfl)
        exact .shrBorrow rfl rfl hloan hpe hrel hle
    | box v_inner =>
        exact .box rfl rfl
          (ih (sizeOf v_inner) (by simp at hsize ⊢; omega)
            (Value.VmlLinked.of_box hvml)
            (by
              intro Q ℓ α_s α τ_s τ_f hread
              exact hmut (Read.derefBox rfl rfl hread))
            (by
              intro Q ℓ β τ_p v_c hread
              exact hborrow (Read.derefBox rfl rfl hread))
            (by
              intro Q ℓ P α τ hread
              exact hshared (Read.derefBox rfl rfl hread))
            rfl)
    | bot inner τ =>
        exact .botBot rfl rfl BC.Compat.refl

private theorem toBC_bot_inv {v : Value} {τ : BC.Value}
    (h : ToBC v (.bot τ)) :
    ∃ inner, v = .bot inner τ := by
  cases h with
  | bot hv hτ =>
      injection hτ
      subst_vars
      exact ⟨_, rfl⟩
  | _ => simp_all [BC.Literal.Val.toType]

private theorem Forgettable.of_none
    {Γ : LftCtx} {Ω : Env} {v : Value}
    (h : Forgettable Γ Ω none v) :
    ∀ track, Forgettable Γ Ω track v := by
  induction hsize : sizeOf v using Nat.strong_induction_on
      generalizing Γ v with
  | h n ih =>
    intro track
    cases h with
    | lit hv => exact .lit hv
    | pair hv h₀ h₁ =>
        subst hv
        exact .pair rfl
          (ih _ (by simp at hsize ⊢; omega) h₀ rfl track)
          (ih _ (by simp at hsize ⊢; omega) h₁ rfl track)
    | mutLoan hv hforget =>
        exact .mutLoan hv
          (BC.Forgettable.of_none (α := track) hforget)
    | mutBorrow hv hloan hty hinner =>
        exact .mutBorrow hv hloan hty hinner
    | @virtualMutLoanOuter _ _ _ v_inner α_s α τ_s τ_f
        hv hforget hinner =>
        subst hv
        cases track with
        | none =>
            exact .virtualMutLoanOuter rfl hforget hinner
        | some β =>
            exact .virtualMutLoanInner rfl
              (BC.Forgettable.of_none hforget)
              (ih _ (by simp at hsize ⊢; omega)
                hinner rfl (some β))
    | shrLoan hv hto hforget hinner =>
        subst hv
        exact .shrLoan rfl hto
          (BC.Forgettable.of_none (α := track) hforget)
          (ih _ (by simp at hsize ⊢; omega) hinner rfl track)
    | shrBorrow hv => exact .shrBorrow hv
    | box hv hinner =>
        subst hv
        exact .box rfl
          (ih _ (by simp at hsize ⊢; omega) hinner rfl track)
    | botNone hv => exact .botNone hv
    | botSome hv hinner =>
        subst hv
        exact .botSome rfl
          (ih _ (by simp at hsize ⊢; omega) hinner rfl track)

set_option maxHeartbeats 1000000 in
private theorem Env.WellFormedAndLive.reachableForgettable
    {Γ : LftCtx} {Ω : Env} {ρ : BC.Path} {v : Value}
    {track : Option Lifetime} {τ : BC.Value}
    (hwf : Env.WellFormedAndLive Γ Ω) (hread : EnvRead Ω ρ v)
    (hvml : v.VmlTyped Γ Ω)
    (hto : ToBC v τ) (hforgetBC : BC.Forgettable Γ track τ) :
    Forgettable Γ Ω track v := by
  sorry
/-
  cases hforgetBC with
  | box hτ hinner =>
      subst hτ
      obtain ⟨v_inner, rfl, hto_inner⟩ := toBC_box_inv hto
      exact .box rfl
        (Env.WellFormedAndLive.reachableForgettable hwf
          (hread.append (Read.derefBox rfl rfl (Read.base rfl rfl)))
          (Value.VmlTyped.of_box (Γ := Γ) (Ω := Ω) hvml)
          hto_inner hinner)
  | pair hτ h₀ h₁ =>
      subst hτ
      obtain ⟨v₀, v₁, rfl, hto₀, hto₁⟩ := toBC_pair_inv hto
      exact .pair rfl
        (Env.WellFormedAndLive.reachableForgettable hwf (hread.append
          (Read.fieldFst rfl rfl (Read.base rfl rfl)))
          (Value.VmlTyped.of_pair_fst (Γ := Γ) (Ω := Ω) hvml)
          hto₀ h₀)
        (Env.WellFormedAndLive.reachableForgettable hwf (hread.append
          (Read.fieldSnd rfl rfl (Read.base rfl rfl)))
          (Value.VmlTyped.of_pair_snd (Γ := Γ) (Ω := Ω) hvml)
          hto₁ h₁)
  | lit hτ =>
      subst hτ
      cases hto with
      | lit hv hty => exact .lit hv
      | _ => simp_all [BC.Literal.Val.toType]
  | @mutBorrow Γ track τ β τ_p τ_c hτ hcur hforget =>
      subst hτ
      obtain ⟨ℓ, v_c, rfl, hto_c⟩ := toBC_mutBorrow_inv hto
      obtain ⟨π_l, α_s, α, τ_s, τ_f, τ_c', hloan,
          hto_c', hdisj, hrel⟩ := hwf.mbToMl hread
      have hτc : τ_c' = τ_c := ToBC.det hto_c' hto_c
      subst hτc
      have hctx : BC.Ctx.Le (Γ.kill β) ((Γ.kill β).kill α) :=
        BC.Ctx.Le.kill_self (Γ.kill β) α
      have hctxΓ : BC.Ctx.Le Γ ((Γ.kill β).kill α) :=
        ⟨Set.Subset.rfl, fun δ hdead =>
          ((BC.LftDead.mem hdead).kill_mono β).kill_mono α⟩
      have hfuture :
          BC.Subtype ((Γ.kill β).kill α) v_c.toBC τ_f := by
        rw [hto_c.toBC_eq]
        exact BC.Subtype.trans
          (hcur.mono hctx)
          ((BC.Subtype.trans hrel.1 hrel.2.1).mono hctxΓ)
      exact .mutBorrow rfl hloan hfuture
        (Env.WellFormedAndLive.reachableForgettable hwf (hread.append
          (Read.derefMutBorrow rfl rfl (Read.base rfl rfl)))
          (Value.VmlTyped.of_mutBorrow (Γ := Γ) (Ω := Ω) hvml)
          hto_c hforget)
  | shrBorrow hτ =>
      subst hτ
      obtain ⟨ℓ, P, rfl⟩ := toBC_shrBorrow_inv hto
      exact .shrBorrow rfl
  | mutLoanOuter hτ hinner hdead =>
      subst hτ
      rcases toBC_mutLoan_inv hto with
        ⟨ℓ, α_s, τ_s, rfl⟩ | ⟨α_s, v_inner, τ_s, rfl⟩
      · exact .mutLoan rfl (.mutLoanOuter rfl hinner hdead)
      · exact .virtualMutLoan rfl
          (.mutLoanOuter rfl hinner hdead)
          (Env.WellFormedAndLive.reachableForgettable hwf (hread.append
            (Read.virtualMutLoan rfl rfl (Read.base rfl rfl)))
            (Value.VmlTyped.of_virtualMutLoan (Γ := Γ) (Ω := Ω) hvml)
            (hvml (Read.base rfl rfl)) hinner)
  | mutLoanInner hτ hinner =>
      subst hτ
      rcases toBC_mutLoan_inv hto with
        ⟨ℓ, α_s, τ_s, rfl⟩ | ⟨α_s, v_inner, τ_s, rfl⟩
      · exact .mutLoan rfl (.mutLoanInner rfl hinner)
      · exact .virtualMutLoan rfl
          (.mutLoanInner rfl hinner)
          (Env.WellFormedAndLive.reachableForgettable hwf (hread.append
            (Read.virtualMutLoan rfl rfl (Read.base rfl rfl)))
            (Value.VmlTyped.of_virtualMutLoan (Γ := Γ) (Ω := Ω) hvml)
            (hvml (Read.base rfl rfl)) hinner)
  | shrLoanOuter hτ hinner hdead =>
      subst hτ
      obtain ⟨ℓ, v_inner, rfl, hto_inner⟩ := toBC_shrLoan_inv hto
      exact .shrLoan rfl hto_inner
        (.shrLoanOuter rfl hinner hdead)
        (Env.WellFormedAndLive.reachableForgettable hwf (hread.append
          (Read.shrLoan rfl rfl (Read.base rfl rfl)))
          (Value.VmlTyped.of_shrLoan (Γ := Γ) (Ω := Ω) hvml)
          hto_inner hinner)
  | shrLoanInner hτ hinner =>
      subst hτ
      obtain ⟨ℓ, v_inner, rfl, hto_inner⟩ := toBC_shrLoan_inv hto
      exact .shrLoan rfl hto_inner
        (.shrLoanInner rfl hinner)
        (Env.WellFormedAndLive.reachableForgettable hwf (hread.append
          (Read.shrLoan rfl rfl (Read.base rfl rfl)))
          (Value.VmlTyped.of_shrLoan (Γ := Γ) (Ω := Ω) hvml)
          hto_inner hinner)
  | bot hτ =>
      subst hτ
      obtain ⟨v_inner, rfl⟩ := toBC_bot_inv hto
      cases v_inner with
      | none => exact .botNone rfl
      | some v_inner =>
          exact .botSome rfl
            ((hwf.virtualBottomForgettable hread).of_none track)
termination_by sizeOf v + sizeOf τ
decreasing_by
  all_goals simp_all
  all_goals omega
-/

set_option maxHeartbeats 1000000 in
private theorem BC.Subtype.retargetValueAux {Γ : LftCtx} {τ τ' : BC.Value}
    (hΓ : LftCtxWellFormed Γ) (hsub : BC.Subtype Γ τ τ')
    (fuel : Nat) (hsize : sizeOf τ' < fuel) :
    ∀ {Ω : Env} {ρ : BC.Path} {Λ : Finset LoanId} {v : Value},
      Env.WellFormedAndLive Γ Ω →
      EnvRead Ω ρ v →
      ToBC v τ →
      Value.AllLive Γ v →
      Value.WellFormed Γ Ω v →
      v.VmlLinked Γ →
      v.VmlTyped Γ Ω →
      v.MutLoanLinked Γ →
      v.MutBorrowLinked Γ Ω →
      v.loanSet ⊆ Λ →
      BC.Value.AllLive Γ τ' →
      Value.Retargets Γ Ω Λ v τ' := by
  -- INCOMPLETE PROOF: mutable-loan branches recurse in `Γ.kill β`, but this helper
  -- fixes the outer `Γ` and its well-formedness/reachability evidence.
  -- Generalize the recursive state over the active lifetime context.
  sorry
/-
  intro Ω ρ Λ v hwf hread hto hal hwt hlink hvml hmut hborrow hvalid hal'
  cases hsub with
  | refl he =>
      subst he
      simpa [hto.toBC_eq] using
        (Value.RetargetResult.refl (Λ := Λ)
          hal hwt hlink hvml hmut).toRetargets
  | bot hv ht hforget hc =>
      subst hv; subst ht
      exact (Value.RetargetResult.toBot (Λ := Λ) hal hwt hlink hvml hmut
        (hwf.reachableForgettable hread hvml hto hforget)
        hto hforget (BC.Compat.symm hc)).toRetargets
  | mutBorrowDeadRight ht hdead _ _ =>
      subst ht
      exact absurd hal'.1 (lftDead_not_live hΓ hdead)
  | shrBorrowDeadRight ht hdead _ _ =>
      subst ht
      exact absurd hal'.1 (lftDead_not_live hΓ hdead)
  | mutLoanDeadLeft hv ht hdead hinner =>
      subst hv
      rcases toBC_mutLoan_inv hto with ⟨_, _, _, hveq⟩ | ⟨_, hveq⟩
      · subst hveq
        exact absurd hal.2.1 (lftDead_not_live hΓ hdead)
      · rcases hveq with ⟨_, _, hveq⟩
        subst hveq
        exact absurd hal.2.1 (lftDead_not_live hΓ hdead)
  | shrLoanDeadLeft hv ht hdead hinner =>
      subst hv
      obtain ⟨_, _, hveq, _⟩ := toBC_shrLoan_inv hto
      subst hveq
      exact absurd hal.1 (lftDead_not_live hΓ hdead)
  | @mutLoanRight _ _ _ α τ τ' hv ht hinner hforget =>
      subst hv; subst ht
      obtain ⟨target, hsub_t, hto_t, hal_t, hwt_t,
          hlink_t, hvml_t, hmut_t⟩ :=
        BC.Subtype.retargetValueAux hΓ hinner (fuel - 1)
          (by simp_all [BC.Value.mutLoan.sizeOf_spec]; omega)
          hwf hread hto hal hwt hlink hvml hmut hborrow
          hvalid hal'.2
      have hborrow_t : target.MutBorrowLinked Γ Ω :=
        hsub_t.mutBorrowLinked hborrow
      have hshared_t : target.SharedBorrowLinked Γ Ω :=
        hsub_t.sharedBorrowLinked hshared
      have hsharedVT : SharedSubtypeVT Γ Ω target τ' := by
        rw [← hto_t.toBC_eq]
        exact target.sharedSubtypeVT_toBC
          hlink_t hmut_t hborrow_t hshared_t
      have hforget' : Forgettable Γ Ω (some α) v :=
        hwf.reachableForgettable hread hvml hto hforget
      exact (Value.RetargetResult.mutLoanRight
        { target := target, sub := hsub_t, toBC := hto_t,
          allLive := hal_t, wellFormed := hwt_t,
          vmlLinked := hlink_t, vmlTyped := hvml_t,
          mutLoanLinked := hmut_t }
        hsharedVT hforget'
        hal'.1 hal'.2).toRetargets
  | @shrBorrow _ _ _ α β τ τ' hv ht hle hinner =>
      subst hv; subst ht
      obtain ⟨ℓ, P, hveq⟩ := toBC_shrBorrow_inv hto
      subst hveq
      exact (Value.RetargetResult.shrBorrow (Λ := Λ)
        hle hinner hal'.1 hal'.2).toRetargets
  | @mutLoan _ _ _ α β τ τ' hv ht hle hinner =>
      subst hv; subst ht
      rcases toBC_mutLoan_inv hto with
        ⟨ℓ, α_s, τ_s, hveq⟩ | ⟨α_s, v_inner, τ_s, hveq⟩
      · subst hveq
        obtain ⟨hle_s, hreg, hshared⟩ := hmut (Read.base rfl rfl)
        obtain ⟨τ'_s, heq, htarget, hshared', hal_s', hfields_s'⟩ :=
          retargetSharedFuture hΓ.2 hinner hreg hshared
        exact (Value.RetargetResult.mutLoan (Λ := Λ)
          hle_s hle heq htarget hshared' hinner
          hal.1 hal'.1 (hal_s' hal.2.2.1 hal'.2) hal'.2).toRetargets
      · subst hveq
        obtain ⟨hle_s, hreg, hshared⟩ := hlink (Read.base rfl rfl)
        obtain ⟨τ'_s, heq, htarget, hshared', hal_s', hfields_s'⟩ :=
          retargetSharedFuture hΓ.2 hinner hreg hshared
        obtain ⟨target, hsub_t, hto_t, hal_t, hwt_t,
            hlink_t, hvml_t, hmut_t⟩ :=
          BC.Subtype.retargetValueAux hΓ hinner (fuel - 1)
            (by simp_all [BC.Value.mutLoan.sizeOf_spec]; omega)
            hwf
            (hread.append
              (Read.virtualMutLoan rfl rfl (Read.base rfl rfl)))
            (hvml (Read.base rfl rfl))
            hal.2.2.1 (Value.WellFormed.of_virtualMutLoan hwt)
            (Value.VmlLinked.of_virtualMutLoan hlink)
            (Value.VmlTyped.of_virtualMutLoan (Γ := Γ) (Ω := Ω) hvml)
            (by
              intro Q k γ_s γ σ_s σ_f hr
              exact hmut (Read.virtualMutLoan rfl rfl hr))
            (by
              intro Q k β τ_p v_c hr
              exact hborrow (Read.virtualMutLoan rfl rfl hr))
            (by
              intro k hk
              exact hvalid (by
                rw [Value.loanSet_virtualMutLoan]
                exact hk))
            hal'.2
        exact (Value.RetargetResult.virtualMutLoan
          { target := target, sub := hsub_t, toBC := hto_t,
            allLive := hal_t, wellFormed := hwt_t,
            vmlLinked := hlink_t, vmlTyped := hvml_t,
            mutLoanLinked := hmut_t }
          hle_s hle heq htarget hshared' hinner
          hal.1 hal'.1 (hal_s' hal.2.2.2.1 hal'.2)
          hal'.2).toRetargets
  | box hv ht hinner =>
      subst hv; subst ht
      obtain ⟨v_inner, rfl, hto_inner⟩ := toBC_box_inv hto
      obtain ⟨target, hsub_t, hto_t, hal_t, hwt_t, hlink_t, hvml_t, hmut_t⟩ :=
        BC.Subtype.retargetValueAux hΓ hinner (fuel - 1)
          (by simp_all [BC.Value.box.sizeOf_spec]; omega)
          hwf (hread.append
            (Read.derefBox rfl rfl (Read.base rfl rfl)))
          hto_inner hal (Value.WellFormed.of_box hwt)
          (Value.VmlLinked.of_box hlink)
          (Value.VmlTyped.of_box (Γ := Γ) (Ω := Ω) hvml)
          (by
            intro Q k α_s α τ_s τ_f hr
            exact hmut (Read.derefBox rfl rfl hr))
          (by
            intro Q k β τ_p v_c hr
            exact hborrow (Read.derefBox rfl rfl hr))
          hvalid hal'
      exact (Value.RetargetResult.box
        { target := target, sub := hsub_t, toBC := hto_t,
          allLive := hal_t, wellFormed := hwt_t, vmlLinked := hlink_t,
          vmlTyped := hvml_t,
          mutLoanLinked := hmut_t }).toRetargets
  | @shrLoan _ _ _ α β τ τ' hv ht hle hinner =>
      subst hv; subst ht
      obtain ⟨ℓ, v_inner, hveq, hto_inner⟩ := toBC_shrLoan_inv hto
      subst hveq
      have hvalid_inner : v_inner.loanSet ⊆ Λ := by
        intro k hk
        exact hvalid (by
          rw [Value.loanSet_shrLoan]
          exact Finset.mem_insert.mpr (Or.inr hk))
      obtain ⟨target, hsub_t, hto_t, hal_t, hwt_t, hlink_t, hvml_t, hmut_t⟩ :=
        BC.Subtype.retargetValueAux hΓ hinner (fuel - 1)
          (by simp_all [BC.Value.shrLoan.sizeOf_spec]; omega)
          hwf (hread.append
            (Read.shrLoan rfl rfl (Read.base rfl rfl)))
          hto_inner hal.2 (Value.WellFormed.of_shrLoan hwt)
          (Value.VmlLinked.of_shrLoan hlink)
          (Value.VmlTyped.of_shrLoan (Γ := Γ) (Ω := Ω) hvml)
          (by
            intro Q k α_s γ τ_s τ_f hr
            exact hmut (Read.shrLoan rfl rfl hr))
          (by
            intro Q k γ τ_p v_c hr
            exact hborrow (Read.shrLoan rfl rfl hr))
          hvalid_inner hal'.2
      exact (Value.RetargetResult.shrLoan
        { target := target, sub := hsub_t, toBC := hto_t,
          allLive := hal_t, wellFormed := hwt_t, vmlLinked := hlink_t,
          vmlTyped := hvml_t,
          mutLoanLinked := hmut_t }
        hle hal'.1).toRetargets
  | pair hv ht h₁ h₂ =>
      subst hv; subst ht
      obtain ⟨v₁, v₂, hveq, hto₁, hto₂⟩ := toBC_pair_inv hto
      subst hveq
      obtain ⟨hwt₁, hwt₂⟩ := Value.WellFormed.of_pair hwt
      have hvalid₁ : v₁.loanSet ⊆ Λ := by
        intro k hk
        exact hvalid (by rw [Value.loanSet_pair]; exact Finset.mem_union.mpr (Or.inl hk))
      obtain ⟨target₁, hsub₁, hto_t₁, hal_t₁, hwt_t₁,
          hlink_t₁, hvml_t₁, hmut_t₁⟩ :=
        BC.Subtype.retargetValueAux hΓ h₁ (fuel - 1)
          (by simp_all [BC.Value.pair.sizeOf_spec]; omega)
          hwf (hread.append
            (Read.fieldFst rfl rfl (Read.base rfl rfl)))
          hto₁ hal.1 hwt₁ (Value.VmlLinked.of_pair_fst hlink)
          (Value.VmlTyped.of_pair_fst (Γ := Γ) (Ω := Ω) hvml)
          (by
            intro Q k α_s α τ_s τ_f hr
            exact hmut (Read.fieldFst rfl rfl hr))
          (by
            intro Q k β τ_p v_c hr
            exact hborrow (Read.fieldFst rfl rfl hr))
          hvalid₁ hal'.1
      have hvalid₂ : v₂.loanSet ⊆ Λ ∪ target₁.loanSet := by
        intro k hk
        exact Finset.mem_union.mpr (Or.inl
          (hvalid (by rw [Value.loanSet_pair]; exact Finset.mem_union.mpr (Or.inr hk))))
      obtain ⟨target₂, hsub₂, hto_t₂, hal_t₂, hwt_t₂,
          hlink_t₂, hvml_t₂, hmut_t₂⟩ :=
        BC.Subtype.retargetValueAux hΓ h₂ (fuel - 1)
          (by simp_all [BC.Value.pair.sizeOf_spec]; omega)
          hwf (hread.append
            (Read.fieldSnd rfl rfl (Read.base rfl rfl)))
          hto₂ hal.2 hwt₂ (Value.VmlLinked.of_pair_snd hlink)
          (Value.VmlTyped.of_pair_snd (Γ := Γ) (Ω := Ω) hvml)
          (by
            intro Q k α_s α τ_s τ_f hr
            exact hmut (Read.fieldSnd rfl rfl hr))
          (by
            intro Q k β τ_p v_c hr
            exact hborrow (Read.fieldSnd rfl rfl hr))
          hvalid₂ hal'.2
      exact (Value.RetargetResult.pair
        { target := target₁, sub := hsub₁, toBC := hto_t₁,
          allLive := hal_t₁, wellFormed := hwt_t₁, vmlLinked := hlink_t₁,
          vmlTyped := hvml_t₁,
          mutLoanLinked := hmut_t₁ }
        { target := target₂, sub := hsub₂, toBC := hto_t₂,
          allLive := hal_t₂, wellFormed := hwt_t₂, vmlLinked := hlink_t₂,
          vmlTyped := hvml_t₂,
          mutLoanLinked := hmut_t₂ }).toRetargets
  | @shrLoanRight _ _ _ α τ τ' hv ht hinner =>
      subst hv; subst ht
      obtain ⟨ℓ, hfresh⟩ := exists_freshLoanSet Λ
      have hvalid' : v.loanSet ⊆ insert ℓ Λ :=
        Finset.Subset.trans hvalid (Finset.subset_insert _ _)
      obtain ⟨target, hsub_t, hto_t, hal_t, hwt_t, hlink_t, hvml_t, hmut_t⟩ :=
        BC.Subtype.retargetValueAux hΓ hinner (fuel - 1)
          (by simp_all [BC.Value.shrLoan.sizeOf_spec]; omega)
          hwf hread hto hal hwt hlink hvml hmut hborrow
          hvalid' hal'.2
      exact (Value.RetargetResult.shrLoanRight
        { target := target, sub := hsub_t, toBC := hto_t,
          allLive := hal_t, wellFormed := hwt_t, vmlLinked := hlink_t,
          vmlTyped := hvml_t,
          mutLoanLinked := hmut_t }
        hfresh hal'.1).toRetargets
  | @mutBorrow _ _ _ α β τ_p τ'_p τ_c τ'_c
      hv ht hle hpromise hcurrent =>
      subst hv; subst ht
      obtain ⟨ℓ, v_cur, hveq, hto_cur⟩ := toBC_mutBorrow_inv hto
      subst hveq
      obtain ⟨τ_wt, hty_cur, hcompat_cur, hwt_cur⟩ :=
        Value.WellFormed.mutBorrow_info hwt
      have hcompat_actual : BC.Compat τ_c τ_wt := by
        rw [← hto_cur.toBC_eq]
        exact hty_cur.toBCCompatible
      obtain ⟨π_l, α_s, α_l, τ_s, τ_f, hloan, hborrow_lft⟩ :=
        hborrow (Read.base rfl rfl)
      have hvalid_cur : v_cur.loanSet ⊆ Λ := by
        intro k hk
        exact hvalid (by
          rw [Value.loanSet_mutBorrow]
          exact Finset.mem_insert.mpr (Or.inr hk))
      obtain ⟨target, hsub_t, hto_t, hal_t, hwt_t,
          hlink_t, hvml_t, hmut_t⟩ :=
        BC.Subtype.retargetValueAux hΓ hcurrent (fuel - 1)
          (by simp_all [BC.Value.mutBorrow.sizeOf_spec]; omega)
          hwf (hread.append
            (Read.derefMutBorrow rfl rfl (Read.base rfl rfl)))
          hto_cur hal.2.2 hwt_cur
          (Value.VmlLinked.of_mutBorrow hlink)
          (Value.VmlTyped.of_mutBorrow (Γ := Γ) (Ω := Ω) hvml)
          (by
            intro Q k α_s α τ_s τ_f hr
            exact hmut (Read.derefMutBorrow rfl rfl hr))
          (by
            intro Q k γ τ_p v_c hr
            exact hborrow (Read.derefMutBorrow rfl rfl hr))
          hvalid_cur hal'.2.2
      have hcompat_target : BC.Compat τ'_c τ'_p := by
        exact BC.Compat.trans
          (BC.Compat.symm (BC.Subtype.toCompat hcurrent))
          (BC.Compat.trans hcompat_actual
            (BC.Compat.trans hcompat_cur
              (BC.Compat.symm (BC.Subtype.toCompat hpromise))))
      exact (Value.RetargetResult.mutBorrow
        { target := target, sub := hsub_t, toBC := hto_t,
          allLive := hal_t, wellFormed := hwt_t, vmlLinked := hlink_t,
          vmlTyped := hvml_t,
          mutLoanLinked := hmut_t }
        hloan hle hpromise hal'.1 hal'.2.1 hcompat_target).toRetargets
termination_by fuel
decreasing_by
  repeat' exact Nat.sub_lt_self (by decide) (Nat.succ_le_iff.mpr (Nat.zero_lt_of_lt hsize))
-/

theorem BC.Subtype.retargetValue {Γ : LftCtx} {τ τ' : BC.Value}
    (hΓ : LftCtxWellFormed Γ) (hsub : BC.Subtype Γ τ τ') :
    ∀ {Ω : Env} {ρ : BC.Path} {Λ : Finset LoanId} {v : Value},
      Env.WellFormedAndLive Γ Ω →
      EnvRead Ω ρ v →
      ToBC v τ →
      Value.AllLive Γ v →
      Value.WellFormed Γ Ω v →
      v.VmlLinked Γ →
      v.VmlTyped Γ Ω →
      v.MutLoanLinked Γ →
      v.MutBorrowLinked Γ Ω →
      v.loanSet ⊆ Λ →
      BC.Value.AllLive Γ τ' →
      Value.Retargets Γ Ω Λ v τ' := by
  exact BC.Subtype.retargetValueAux hΓ hsub (sizeOf τ' + 1)
    (Nat.lt_succ_self _)

set_option maxHeartbeats 1000000 in
/-- Liveness-free retargeting completeness for intermediate reorganization states. -/
private theorem BC.Subtype.retargetValueCoreAux {Γ : LftCtx} {τ τ' : BC.Value}
    (hΓ : LftCtxWellFormed Γ) (hsub : BC.Subtype Γ τ τ')
    (fuel : Nat) (hsize : sizeOf τ' < fuel) :
    ∀ {Ω : Env} {ρ : BC.Path} {Λ : Finset LoanId} {v : Value},
      Env.WellFormedAndLive Γ Ω →
      EnvRead Ω ρ v →
      ToBC v τ →
      Value.AllLive Γ v →
      Value.WellFormed Γ Ω v →
      v.VmlLinked Γ →
      v.VmlTyped Γ Ω →
      v.MutLoanLinked Γ →
      v.MutBorrowLinked Γ Ω →
      v.loanSet ⊆ Λ →
      BC.Value.AllLive Γ τ' →
      Value.CoreRetargets Γ Ω Λ v τ' := by
  intro Ω ρ Λ v hwf hread hto hal hwt hlink hvml hmut hborrow hvalid hal'
  obtain ⟨target, hsub_t, hto_t, hal_t, hwt_t,
      hlink_t, hvml_t, hmut_t⟩ :=
    BC.Subtype.retargetValue hΓ hsub hwf hread hto hal hwt
      hlink hvml hmut hborrow hvalid hal'
  exact ⟨target, hsub_t, hto_t, hal_t.fieldsLive,
    hwt_t, hlink_t, hvml_t, hmut_t⟩
/-
  intro Ω ρ Λ v hwf hread hto hal hwt hlink hvml hmut hborrow hvalid hal'
  cases hsub with
  | refl he =>
      subst he
      exact ⟨v, Subtype.refl rfl, hto, hal, hwt, hlink, hvml, hmut⟩
  | bot hv ht hforget hc =>
      subst hv; subst ht
      have hforget' : Forgettable Γ Ω none v :=
        hwf.reachableForgettable hread hvml hto hforget
      have hwt' : Value.WellFormed Γ Ω (.bot (some v) _) :=
        Value.WellFormed.bot rfl (by
          intro w hw
          simp only [Option.mem_def] at hw
          injection hw with hw
          subst w
          exact hforget') (by
          intro w hw
          simp only [Option.mem_def] at hw
          injection hw with hw
          subst w
          exact ⟨_, hto, BC.Compat.symm hc⟩) (by
          intro w hw
          simp only [Option.mem_def] at hw
          injection hw with hw
          subst w
          exact hwt)
      exact ⟨.bot (some v) _, Subtype.bot rfl rfl
        (Subtype.refl rfl) hforget' hto hforget
        (BC.Compat.symm hc),
        ToBC.bot rfl rfl, hal, hwt',
        Value.VmlLinked.bot hlink, Value.VmlTyped.bot hvml, by
          intro P ℓ α_s α τ_s τ_f hread
          cases hread with
          | bot hv _ hr =>
              injection hv with h _
              injection h with h
              subst h
              exact hmut hr
          | _ => simp_all⟩
  | mutBorrowDeadRight ht hdead _ _ =>
      subst ht
      exact absurd hal'.1 (lftDead_not_live hΓ hdead)
  | shrBorrowDeadRight ht hdead _ _ =>
      subst ht
      exact absurd hal' (lftDead_not_live hΓ hdead)
  | mutLoanDeadLeft hv ht hdead hinner =>
      subst hv
      rcases toBC_mutLoan_inv hto with ⟨_, _, _, hveq⟩ | ⟨_, hveq⟩
      · subst hveq
        exact absurd hal.2 (lftDead_not_live hΓ hdead)
      · rcases hveq with ⟨_, _, hveq⟩
        subst hveq
        exact absurd hal.2.1 (lftDead_not_live hΓ hdead)
  | shrLoanDeadLeft hv ht hdead hinner =>
      subst hv
      obtain ⟨_, _, hveq, _⟩ := toBC_shrLoan_inv hto
      subst hveq
      exact absurd hal.1 (lftDead_not_live hΓ hdead)
  | @mutLoanRight _ _ _ α τ τ' hv ht hinner hforget =>
      subst hv; subst ht
      have hty : HasType Γ Ω v τ' :=
        hwf.reachableHasType_trans hread
          (.intro (.refl rfl) hto) hinner
      have hsharedVT : SharedSubtypeVT Γ Ω v τ' := by
        rw [← hto.toBC_eq]
        exact v.sharedSubtypeVT_toBC hlink hmut hborrow hshared
      have hforget' : Forgettable Γ Ω (some α) v :=
        hwf.reachableForgettable hread hvml hto hforget
      exact ⟨.virtualMutLoan α α v τ' τ',
        Subtype.mutLoanRight rfl rfl (BC.LftLe.refl rfl)
          (Subtype.refl rfl) hto (.refl rfl) hsharedVT
          (BC.Subtype.refl rfl) (BC.SharedSubtype.refl rfl) hty hforget',
        ToBC.virtualMutLoan rfl rfl,
        ⟨hal', hal', hal⟩,
        Value.WellFormed.virtualMutLoan rfl hwt,
        Value.VmlLinked.virtualMutLoan hlink
          (BC.LftLe.refl rfl) (BC.Subtype.refl rfl)
          (BC.SharedSubtype.refl rfl),
        Value.VmlTyped.virtualMutLoan hvml hty, by
            intro Q ℓ α_s β τ_s τ_f hread
            cases hread with
            | virtualMutLoan hv _ hr =>
                injection hv with _ _ ev _ _
                subst ev
                exact hmut hr
            | _ => simp_all⟩
  | @shrBorrow _ _ _ α β τ τ' hv ht hle hinner =>
      subst hv; subst ht
      obtain ⟨ℓ, P, hveq⟩ := toBC_shrBorrow_inv hto
      subst hveq
      exact ⟨.shrBorrow ℓ P β τ', Subtype.shrBorrow rfl rfl hle hinner,
        ToBC.shrBorrow rfl rfl, hal', Value.WellFormed.shrBorrow rfl,
        Value.VmlLinked.shrBorrow, Value.VmlTyped.shrBorrow, by
          intro Q k α_s α τ_s τ_f hread
          cases hread <;> simp_all⟩
  | @mutLoan _ _ _ α β τ τ' hv ht hle hinner =>
      subst hv; subst ht
      rcases toBC_mutLoan_inv hto with
        ⟨ℓ, α_s, τ_s, hveq⟩ | ⟨α_s, v_inner, τ_s, hveq⟩
      · subst hveq
        obtain ⟨hle_s, hreg, hshared⟩ := hmut (Read.base rfl rfl)
        obtain ⟨τ'_s, heq, htarget, hshared', _, _⟩ :=
          retargetSharedFuture hΓ.2 hinner hreg hshared
        refine ⟨.mutLoan ℓ α_s β τ'_s τ',
          Subtype.mutLoan rfl rfl hle heq
            htarget hinner,
          ToBC.mutLoan rfl rfl, ⟨hal.1, hal'⟩,
          Value.WellFormed.mutLoan rfl, Value.VmlLinked.mutLoan,
          Value.VmlTyped.mutLoan, ?_⟩
        · intro Q k γ_s γ σ_s σ_f hread
          cases hread with
          | base hQ hv =>
              injection hv
              subst_vars
              exact ⟨BC.LftLe.trans hle_s hle, htarget, hshared'⟩
          | _ => simp_all
      · subst hveq
        obtain ⟨hle_s, hreg, hshared⟩ := hlink (Read.base rfl rfl)
        obtain ⟨τ'_s, heq, htarget, hshared', _, _⟩ :=
          retargetSharedFuture hΓ.2 hinner hreg hshared
        have hty : HasType Γ Ω v_inner τ' :=
          hwf.reachableHasType_trans
            (hread.append
              (Read.virtualMutLoan rfl rfl (Read.base rfl rfl)))
            (hvml (Read.base rfl rfl)) hinner
        refine ⟨.virtualMutLoan α_s β v_inner τ'_s τ',
          Subtype.virtualMutLoan rfl rfl hle heq htarget hshared'
            hinner (Subtype.refl rfl) hty,
          ToBC.virtualMutLoan rfl rfl, ⟨hal.1, hal', hal.2.2⟩,
          Value.WellFormed.virtualMutLoan rfl (Value.WellFormed.of_virtualMutLoan hwt),
          Value.VmlLinked.virtualMutLoan
            (Value.VmlLinked.of_virtualMutLoan hlink)
            (BC.LftLe.trans hle_s hle) htarget hshared',
          Value.VmlTyped.virtualMutLoan
            (Value.VmlTyped.of_virtualMutLoan hvml) hty, ?_⟩
        · intro Q k γ_s γ σ_s σ_f hread
          cases hread with
          | virtualMutLoan hv _ hr =>
              injection hv with _ _ ev _ _
              subst ev
              exact hmut (Read.virtualMutLoan rfl rfl hr)
          | _ => simp_all
  | box hv ht hinner =>
      subst hv; subst ht
      obtain ⟨v_inner, rfl, hto_inner⟩ := toBC_box_inv hto
      obtain ⟨target, hsub_t, hto_t, hal_t, hwt_t, hlink_t,
          hvml_t, hmut_t⟩ :=
        BC.Subtype.retargetValueCoreAux hΓ hinner (fuel - 1)
          (by simp_all [BC.Value.box.sizeOf_spec]; omega)
          hwf (hread.append
            (Read.derefBox rfl rfl (Read.base rfl rfl)))
          hto_inner hal (Value.WellFormed.of_box hwt)
          (Value.VmlLinked.of_box hlink)
          (Value.VmlTyped.of_box hvml)
          (by
            intro Q k α_s α τ_s τ_f hr
            exact hmut (Read.derefBox rfl rfl hr))
          (by
            intro Q k β τ_p v_c hr
            exact hborrow (Read.derefBox rfl rfl hr))
          hvalid
          hal'
      exact ⟨.box target, Subtype.box rfl rfl hsub_t,
        ToBC.box rfl hto_t rfl, hal_t, Value.WellFormed.box rfl hwt_t,
        Value.VmlLinked.box hlink_t, Value.VmlTyped.box hvml_t, by
          intro Q k α_s α τ_s τ_f hread
          cases hread with
          | derefBox hv _ hr =>
              injection hv with ev
              subst ev
              exact hmut_t hr
          | _ => simp_all⟩
  | @shrLoan _ _ _ α β τ τ' hv ht hle hinner =>
      subst hv; subst ht
      obtain ⟨ℓ, v_inner, hveq, hto_inner⟩ := toBC_shrLoan_inv hto
      subst hveq
      have hvalid_inner : v_inner.loanSet ⊆ Λ := by
        intro k hk
        exact hvalid (by
          rw [Value.loanSet_shrLoan]
          exact Finset.mem_insert.mpr (Or.inr hk))
      obtain ⟨target, hsub_t, hto_t, hal_t, hwt_t, hlink_t,
          hvml_t, hmut_t⟩ :=
        BC.Subtype.retargetValueCoreAux hΓ hinner (fuel - 1)
          (by simp_all [BC.Value.shrLoan.sizeOf_spec]; omega)
          hwf (hread.append
            (Read.shrLoan rfl rfl (Read.base rfl rfl)))
          hto_inner hal.2 (Value.WellFormed.of_shrLoan hwt)
          (Value.VmlLinked.of_shrLoan hlink)
          (Value.VmlTyped.of_shrLoan hvml)
          (by
            intro Q k α_s γ τ_s τ_f hr
            exact hmut (Read.shrLoan rfl rfl hr))
          (by
            intro Q k γ τ_p v_c hr
            exact hborrow (Read.shrLoan rfl rfl hr))
          hvalid_inner
          hal'.2
      exact ⟨.shrLoan ℓ β target, Subtype.shrLoan rfl rfl hle hsub_t,
        ToBC.shrLoan rfl hto_t rfl, ⟨hal'.1, hal_t⟩,
        Value.WellFormed.shrLoan rfl hwt_t,
        Value.VmlLinked.shrLoan hlink_t, Value.VmlTyped.shrLoan hvml_t, by
          intro Q k α_s γ τ_s τ_f hread
          cases hread with
          | shrLoan hv _ hr =>
              injection hv with _ _ ev
              subst ev
              exact hmut_t hr
          | _ => simp_all⟩
  | pair hv ht h₁ h₂ =>
      subst hv; subst ht
      obtain ⟨v₁, v₂, hveq, hto₁, hto₂⟩ := toBC_pair_inv hto
      subst hveq
      obtain ⟨hwt₁, hwt₂⟩ := Value.WellFormed.of_pair hwt
      have hvalid₁ : v₁.loanSet ⊆ Λ := by
        intro k hk
        exact hvalid (by rw [Value.loanSet_pair]; exact Finset.mem_union.mpr (Or.inl hk))
      obtain ⟨target₁, hsub₁, hto_t₁, hal_t₁, hwt_t₁, hlink_t₁,
          hvml_t₁, hmut_t₁⟩ :=
        BC.Subtype.retargetValueCoreAux hΓ h₁ (fuel - 1)
          (by simp_all [BC.Value.pair.sizeOf_spec]; omega)
          hwf (hread.append
            (Read.fieldFst rfl rfl (Read.base rfl rfl)))
          hto₁ hal.1 hwt₁ (Value.VmlLinked.of_pair_fst hlink)
          (Value.VmlTyped.of_pair_fst hvml)
          (by
            intro Q k α_s α τ_s τ_f hr
            exact hmut (Read.fieldFst rfl rfl hr))
          (by
            intro Q k β τ_p v_c hr
            exact hborrow (Read.fieldFst rfl rfl hr))
          hvalid₁
          hal'.1
      have hvalid₂ : v₂.loanSet ⊆ Λ ∪ target₁.loanSet := by
        intro k hk
        exact Finset.mem_union.mpr (Or.inl
          (hvalid (by rw [Value.loanSet_pair]; exact Finset.mem_union.mpr (Or.inr hk))))
      obtain ⟨target₂, hsub₂, hto_t₂, hal_t₂, hwt_t₂, hlink_t₂,
          hvml_t₂, hmut_t₂⟩ :=
        BC.Subtype.retargetValueCoreAux hΓ h₂ (fuel - 1)
          (by simp_all [BC.Value.pair.sizeOf_spec]; omega)
          hwf (hread.append
            (Read.fieldSnd rfl rfl (Read.base rfl rfl)))
          hto₂ hal.2 hwt₂ (Value.VmlLinked.of_pair_snd hlink)
          (Value.VmlTyped.of_pair_snd hvml)
          (by
            intro Q k α_s α τ_s τ_f hr
            exact hmut (Read.fieldSnd rfl rfl hr))
          (by
            intro Q k β τ_p v_c hr
            exact hborrow (Read.fieldSnd rfl rfl hr))
          hvalid₂
          hal'.2
      exact ⟨.pair target₁ target₂, Subtype.pair rfl rfl hsub₁ hsub₂,
        ToBC.pair rfl rfl hto_t₁ hto_t₂, ⟨hal_t₁, hal_t₂⟩,
        Value.WellFormed.pair rfl hwt_t₁ hwt_t₂,
        Value.VmlLinked.pair hlink_t₁ hlink_t₂,
        Value.VmlTyped.pair hvml_t₁ hvml_t₂, by
          intro Q k α_s α τ_s τ_f hread
          cases hread with
          | fieldFst hv _ hr =>
              injection hv with ev₁ ev₂
              subst ev₁
              exact hmut_t₁ hr
          | fieldSnd hv _ hr =>
              injection hv with ev₁ ev₂
              subst ev₂
              exact hmut_t₂ hr
          | _ => simp_all⟩
  | @shrLoanRight _ _ _ α τ τ' hv ht hinner =>
      subst hv; subst ht
      obtain ⟨ℓ, hfresh⟩ := exists_freshLoanSet Λ
      have hvalid' : v.loanSet ⊆ insert ℓ Λ :=
        Finset.Subset.trans hvalid (Finset.subset_insert _ _)
      obtain ⟨target, hsub_t, hto_t, hal_t, hwt_t, hlink_t,
          hvml_t, hmut_t⟩ :=
        BC.Subtype.retargetValueCoreAux hΓ hinner (fuel - 1)
          (by simp_all [BC.Value.shrLoan.sizeOf_spec]; omega)
          hwf hread hto hal hwt hlink hvml hmut hborrow
          hvalid' hal'.2
      exact ⟨.shrLoan ℓ α target,
        Subtype.shrLoanRight rfl rfl hfresh hsub_t,
        ToBC.shrLoan rfl hto_t rfl, ⟨hal'.1, hal_t⟩,
        Value.WellFormed.shrLoan rfl hwt_t,
        Value.VmlLinked.shrLoan hlink_t, Value.VmlTyped.shrLoan hvml_t, by
          intro Q k α_s β τ_s τ_f hread
          cases hread with
          | shrLoan hv _ hr =>
              injection hv with _ _ ev
              subst ev
              exact hmut_t hr
          | _ => simp_all⟩
  | @mutBorrow _ _ _ α β τ_p τ'_p τ_c τ'_c
      hv ht hle hpromise hcurrent =>
      subst hv; subst ht
      obtain ⟨ℓ, v_cur, hveq, hto_cur⟩ := toBC_mutBorrow_inv hto
      subst hveq
      obtain ⟨τ_wt, hty_cur, hcompat_cur, hwt_cur⟩ :=
        Value.WellFormed.mutBorrow_info hwt
      have hcompat_actual : BC.Compat τ_c τ_wt := by
        rw [← hto_cur.toBC_eq]
        exact hty_cur.toBCCompatible
      obtain ⟨π_l, α_s, α_l, τ_s, τ_f, hloan, hborrow_lft⟩ :=
        hborrow (Read.base rfl rfl)
      have hvalid_cur : v_cur.loanSet ⊆ Λ := by
        intro k hk
        exact hvalid (by
          rw [Value.loanSet_mutBorrow]
          exact Finset.mem_insert.mpr (Or.inr hk))
      obtain ⟨target, hsub_t, hto_t, hal_t, hwt_t, hlink_t,
          hvml_t, hmut_t⟩ :=
        BC.Subtype.retargetValueCoreAux hΓ hcurrent (fuel - 1)
          (by simp_all [BC.Value.mutBorrow.sizeOf_spec]; omega)
          hwf (hread.append
            (Read.derefMutBorrow rfl rfl (Read.base rfl rfl)))
          hto_cur hal.2 hwt_cur
          (Value.VmlLinked.of_mutBorrow hlink)
          (Value.VmlTyped.of_mutBorrow hvml)
          (by
            intro Q k α_s γ τ_s τ_f hr
            exact hmut (Read.derefMutBorrow rfl rfl hr))
          (by
            intro Q k γ τ_p v_c hr
            exact hborrow (Read.derefMutBorrow rfl rfl hr))
          hvalid_cur
          hal'.2
      have hcompat_target : BC.Compat τ'_c τ'_p := by
        exact BC.Compat.trans
          (BC.Compat.symm (BC.Subtype.toCompat hcurrent))
          (BC.Compat.trans hcompat_actual
            (BC.Compat.trans hcompat_cur
              (BC.Compat.symm (BC.Subtype.toCompat hpromise))))
      exact ⟨.mutBorrow ℓ β τ'_p target,
        Subtype.mutBorrow rfl rfl hloan hle
          hpromise hsub_t,
        ToBC.mutBorrow rfl hto_t rfl, ⟨hal'.1, hal_t⟩,
        Value.WellFormed.mutBorrow rfl
          (.intro (.refl rfl) hto_t)
          hcompat_target
          hwt_t,
        Value.VmlLinked.mutBorrow hlink_t,
        Value.VmlTyped.mutBorrow hvml_t, by
          intro Q k α_s γ τ_s τ_f hread
          cases hread with
          | derefMutBorrow hv _ hr =>
              injection hv with _ _ _ ev
              subst ev
              exact hmut_t hr
          | _ => simp_all⟩

termination_by fuel
decreasing_by
  repeat' exact Nat.sub_lt_self (by decide) (Nat.succ_le_iff.mpr (Nat.zero_lt_of_lt hsize))
-/

/-- Liveness-free retargeting completeness for intermediate reorganization states. -/
theorem BC.Subtype.retargetValueCore {Γ : LftCtx} {τ τ' : BC.Value}
    (hΓ : LftCtxWellFormed Γ) (hsub : BC.Subtype Γ τ τ') :
    ∀ {Ω : Env} {ρ : BC.Path} {Λ : Finset LoanId} {v : Value},
      Env.WellFormedAndLive Γ Ω →
      EnvRead Ω ρ v →
      ToBC v τ →
      Value.AllLive Γ v →
      Value.WellFormed Γ Ω v →
      v.VmlLinked Γ →
      v.VmlTyped Γ Ω →
      v.MutLoanLinked Γ →
      v.MutBorrowLinked Γ Ω →
      v.loanSet ⊆ Λ →
      BC.Value.AllLive Γ τ' →
      Value.CoreRetargets Γ Ω Λ v τ' := by
  exact BC.Subtype.retargetValueCoreAux hΓ hsub (sizeOf τ' + 1)
    (Nat.lt_succ_self _)

end BorrowCheck.LLBCA

-/

-/
