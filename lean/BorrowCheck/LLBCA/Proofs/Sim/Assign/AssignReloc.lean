module

public import BorrowCheck.LLBCA.Proofs.Sim.Rvalue
public import BorrowCheck.LLBCA.Proofs.Typing.ForgettableToBC
public import BorrowCheck.LLBCA.Proofs.Typing.Shape
public import BorrowCheck.BC.Proofs.Basic

@[expose] public section

namespace BorrowCheck.LLBCA

open BorrowCheck.BC (LftCtx)

def HeadSwapCorr (source target : Path) : Prop :=
  (∃ Q, source = ⟨0, Q⟩ ∧ target = ⟨1, Q⟩) ∨
  (∃ Q, source = ⟨1, Q⟩ ∧ target = ⟨0, Q⟩) ∨
  (∃ i Q, source = ⟨i + 2, Q⟩ ∧
    target = ⟨i + 2, Q⟩)

theorem HeadSwapCorr.symm {source target : Path}
    (h : HeadSwapCorr source target) :
    HeadSwapCorr target source := by
  rcases h with ⟨Q, rfl, rfl⟩ |
      ⟨Q, rfl, rfl⟩ | ⟨i, Q, rfl, rfl⟩
  · exact Or.inr (Or.inl ⟨Q, rfl, rfl⟩)
  · exact Or.inl ⟨Q, rfl, rfl⟩
  · exact Or.inr (Or.inr ⟨i, Q, rfl, rfl⟩)

theorem HeadSwapCorr.append {source target : Path}
    (h : HeadSwapCorr source target) (e : PathElem) :
    HeadSwapCorr (source ++ [e]) (target ++ [e]) := by
  rcases h with ⟨Q, rfl, rfl⟩ |
      ⟨Q, rfl, rfl⟩ | ⟨i, Q, rfl, rfl⟩
  · exact Or.inl ⟨Q ++ [e], rfl, rfl⟩
  · exact Or.inr (Or.inl ⟨Q ++ [e], rfl, rfl⟩)
  · exact Or.inr (Or.inr
      ⟨i, Q ++ [e], rfl, rfl⟩)

private theorem headSwapCorr_prefix {source₀ target₀ source₁ target₁ : Path}
    (h₀ : HeadSwapCorr source₀ target₀)
    (h₁ : HeadSwapCorr source₁ target₁)
    (hprefix : Path.IsPrefix source₀ source₁) :
    Path.IsPrefix target₀ target₁ := by
  grind [HeadSwapCorr, Path.IsPrefix]

private theorem headSwapCorr_disjoint
    {source₀ target₀ source₁ target₁ : Path}
    (h₀ : HeadSwapCorr source₀ target₀)
    (h₁ : HeadSwapCorr source₁ target₁)
    (hdisjoint : Path.Disjoint source₀ source₁) :
    Path.Disjoint target₀ target₁ := by
  exact ⟨fun h =>
      hdisjoint.1
        (headSwapCorr_prefix h₀.symm h₁.symm h),
    fun h =>
      hdisjoint.2
        (headSwapCorr_prefix h₁.symm h₀.symm h)⟩

theorem headSwapCorr_inj {source target₀ target₁ : Path}
    (h₀ : HeadSwapCorr source target₀)
    (h₁ : HeadSwapCorr source target₁) :
    target₀ = target₁ := by
  grind [HeadSwapCorr]

theorem envRead_swap_heads {a b r : Value} {Ω : Env}
    {source : Path}
    (hread :
      EnvRead (Env.consAnon a (Env.consAnon b Ω))
        source r) :
    ∃ target,
      HeadSwapCorr source target ∧
      EnvRead (Env.consAnon b (Env.consAnon a Ω))
        target r := by
  obtain ⟨i, Q⟩ := source
  cases i with
  | zero =>
      rw [consAnon_envRead_zero] at hread
      exact ⟨⟨1, Q⟩, Or.inl ⟨Q, rfl, rfl⟩,
        (consAnon_envRead_succ).mpr
          ((consAnon_envRead_zero).mpr hread)⟩
  | succ i =>
      cases i with
      | zero =>
          rw [consAnon_envRead_succ,
            consAnon_envRead_zero] at hread
          exact ⟨⟨0, Q⟩,
            Or.inr (Or.inl ⟨Q, rfl, rfl⟩),
            (consAnon_envRead_zero).mpr hread⟩
      | succ i =>
          rw [consAnon_envRead_succ,
            consAnon_envRead_succ] at hread
          exact ⟨⟨i + 2, Q⟩,
            Or.inr (Or.inr
              ⟨i, Q, by congr, rfl⟩),
            (consAnon_envRead_succ).mpr
              ((consAnon_envRead_succ).mpr hread)⟩

private theorem PlaceEval.swap_heads {Γ : LftCtx}
    {a b v out : Value} {Ω : Env}
    {source sourceOut target : Path}
    {P : Projs} {capa : Capa}
    (hcorr : HeadSwapCorr source target)
    (hpe :
      PlaceEval Γ
        (Env.consAnon a (Env.consAnon b Ω))
        source v P capa out sourceOut) :
    ∃ targetOut,
      HeadSwapCorr sourceOut targetOut ∧
      PlaceEval Γ
        (Env.consAnon b (Env.consAnon a Ω))
        target v P capa out targetOut := by
  induction hpe generalizing target with
  | ifThenElse hv hi ih =>
      obtain ⟨out, hc, hp⟩ := ih (hcorr.append .ifThenElse)
      exact ⟨out, hc, .ifThenElse hv hp⟩
  | enterReservedLoan hv hk hi ih =>
      obtain ⟨out, hc, hp⟩ := ih (hcorr.append .loan)
      exact ⟨out, hc, .enterReservedLoan hv hk hp⟩
  | enterActivatedResLoan hv hi ih =>
      obtain ⟨out, hc, hp⟩ := ih (hcorr.append .loan)
      exact ⟨out, hc, .enterActivatedResLoan hv hp⟩
  | enterActivatedResBorrow hv hi ih =>
      obtain ⟨out, hc, hp⟩ := ih (hcorr.append .loan)
      exact ⟨out, hc, .enterActivatedResBorrow hv hp⟩
  | cyclicResBorrow hv hP hk hl hi ih =>
      obtain ⟨targetLoan, hcorrLoan, hl'⟩ := envRead_swap_heads hl
      obtain ⟨out, hc, hp⟩ := ih (hcorrLoan.append .loan)
      exact ⟨out, hc, .cyclicResBorrow hv hP hk hl' hp⟩
  | base hP hv =>
      exact ⟨target, hcorr, .base hP hv⟩
  | derefBox hv hP hinner ih =>
      obtain ⟨targetOut, hcorrOut, hpe⟩ :=
        ih (hcorr.append .deref)
      exact ⟨targetOut, hcorrOut,
        .derefBox hv hP hpe⟩
  | derefMutBorrow hv hP hallow hinner ih =>
      obtain ⟨targetOut, hcorrOut, hpe⟩ :=
        ih (hcorr.append .deref)
      exact ⟨targetOut, hcorrOut,
        .derefMutBorrow hv hP hallow hpe⟩
  | derefPinnedMutBorrow hv hP hallow hinner ih =>
      obtain ⟨targetOut, hcorrOut, hpe⟩ :=
        ih (hcorr.append .deref)
      exact ⟨targetOut, hcorrOut,
        .derefPinnedMutBorrow hv hP hallow hpe⟩
  | derefMutBorrowDerefCapa hv hP hk hle hinner ih =>
      obtain ⟨targetOut, hcorrOut, hpe⟩ :=
        ih (hcorr.append .deref)
      exact ⟨targetOut, hcorrOut,
        .derefMutBorrowDerefCapa hv hP hk hle hpe⟩
  | derefShrBorrow hv hloan hallow hinner ih =>
      obtain ⟨targetLoan, hcorrLoan, hloan'⟩ :=
        envRead_swap_heads hloan
      obtain ⟨targetOut, hcorrOut, hpe⟩ :=
        ih (hcorrLoan.append .loan)
      exact ⟨targetOut, hcorrOut,
        .derefShrBorrow hv hloan' hallow hpe⟩
  | enterSharedLoan hv hk hinner ih =>
      obtain ⟨targetOut, hcorrOut, hpe⟩ :=
        ih (hcorr.append .loan)
      exact ⟨targetOut, hcorrOut,
        .enterSharedLoan hv hk hpe⟩
  | enterVirtualMutLoan hv hallow hinner ih =>
      obtain ⟨targetOut, hcorrOut, hpe⟩ :=
        ih (hcorr.append .loan)
      exact ⟨targetOut, hcorrOut,
        .enterVirtualMutLoan hv hallow hpe⟩
  | enterFakeMutLoan hv hinner ih =>
      obtain ⟨targetOut, hcorrOut, hpe⟩ :=
        ih (hcorr.append .loan)
      exact ⟨targetOut, hcorrOut,
        .enterFakeMutLoan hv hpe⟩
  | cyclicMutLoan hv hborrow hinner ih =>
      obtain ⟨targetBorrow, hcorrBorrow, hborrow'⟩ :=
        envRead_swap_heads hborrow
      obtain ⟨targetOut, hcorrOut, hpe⟩ :=
        ih (hcorrBorrow.append .cycle)
      exact ⟨targetOut, hcorrOut,
        .cyclicMutLoan hv hborrow' hpe⟩
  | enterVirtualBottom hv hinner ih =>
      obtain ⟨targetOut, hcorrOut, hpe⟩ :=
        ih (hcorr.append .bot)
      exact ⟨targetOut, hcorrOut,
        .enterVirtualBottom hv hpe⟩
  | enterDeadShrBorrow hv hinner ih =>
      obtain ⟨targetOut, hcorrOut, hpe⟩ :=
        ih (hcorr.append .bot)
      exact ⟨targetOut, hcorrOut,
        .enterDeadShrBorrow hv hpe⟩
  | enterDeadMutBorrow hv hinner ih =>
      obtain ⟨targetOut, hcorrOut, hpe⟩ :=
        ih (hcorr.append .bot)
      exact ⟨targetOut, hcorrOut,
        .enterDeadMutBorrow hv hpe⟩
  | fieldTuple hv hlookup hP hinner ih =>
      rename_i innerSource innerOut root component output vs index
        projs rest capa'
      obtain ⟨targetOut, hcorrOut, hpe⟩ :=
        ih (hcorr.append (.field index))
      exact ⟨targetOut, hcorrOut,
        .fieldTuple hv hlookup hP hpe⟩

  | fieldAdt hv hlookup hP hinner ih =>
      rename_i innerSource innerOut root component output vs index
        projs rest capa'
      obtain ⟨targetOut, hcorrOut, hpe⟩ :=
        ih (hcorr.append (.field index))
      exact ⟨targetOut, hcorrOut,
        .fieldAdt hv hlookup hP hpe⟩
  | fieldVariants hv hlookup hP hinner ih =>
      rename_i innerSource innerOut root component output vs index
        projs rest capa'
      obtain ⟨targetOut, hcorrOut, hpe⟩ :=
        ih (hcorr.append (.field index))
      exact ⟨targetOut, hcorrOut,
        .fieldVariants hv hlookup hP hpe⟩

/-- The path map underlying `HeadSwapCorr`. -/
private def headSwapPath (π : Path) : Path :=
  ⟨if π.pos = 0 then 1 else if π.pos = 1 then 0 else π.pos, π.projs⟩

private theorem HeadSwapCorr.eq_headSwapPath {source target : Path}
    (h : HeadSwapCorr source target) : target = headSwapPath source := by
  rcases h with ⟨Q, rfl, rfl⟩ | ⟨Q, rfl, rfl⟩ | ⟨i, Q, rfl, rfl⟩
  · rfl
  · rfl
  · simp [headSwapPath]

private theorem headSwapPath_append (π : Path) (e : PathElem) :
    headSwapPath (π ++ [e]) = headSwapPath π ++ [e] := rfl

theorem Env.WellFormedAndLive.swap_heads {Δ : TyVarCtx}
    {Γ : LftCtx} {a b : Value} {Ω : Env}
    (hwf :
      Env.WellFormedAndLive D Δ Γ
        (Env.consAnon a (Env.consAnon b Ω))) :
    Env.WellFormedAndLive D Δ Γ
      (Env.consAnon b (Env.consAnon a Ω)) := by
  have hreserved : (Env.consAnon b (Env.consAnon a Ω)).ReservedPairs D Δ
      (Env.hctx Γ (Env.consAnon a (Env.consAnon b Ω))) :=
    hwf.toWellFormed.reservedPairs_hctx.relocate
      (fun _ hr => by obtain ⟨π, hc, hπ⟩ := envRead_swap_heads hr; exact ⟨π, hπ⟩)
      (fun _ hr => by obtain ⟨π, hc, hπ⟩ := envRead_swap_heads hr; exact ⟨π, hπ⟩)
  have hhid := BC.LftCtx.extend_nil_congr Γ (X := (Env.consAnon b (Env.consAnon a Ω)).hidden) (Y := (Env.consAnon a (Env.consAnon b Ω)).hidden) (fun x => by simp only [Env.hidden, Env.bindings_consAnon, List.flatMap_cons, List.mem_append]; tauto)
  have hW : Env.hctx Γ (Env.consAnon b (Env.consAnon a Ω)) =
      Env.hctx Γ (Env.consAnon a (Env.consAnon b Ω)) :=
    id (Env.hctx_eq_of_folds_mem fun f => by
      simp only [Env.folds_consAnon, List.mem_append]
      tauto)
  refine {
    declsWf := hwf.declsWf
    tyVarsWf := hwf.tyVarsWf
    bindingsWf := ?_
    mlToMbH := ?_
    mbToMlH := ?_
    cmlToCmbH := ?_
    cmbToCmlH := ?_
    rlToRbH := by rw [hW]; exact hreserved.rlToRb
    rbToRlH := by rw [hW]; exact hreserved.rbToRl
    crlToCrbH := by rw [hW]; exact hreserved.crlToCrb
    crbToCrlH := by rw [hW]; exact hreserved.crbToCrl
    loanUnique := ?_
    borrowUnique := ?_
    sbToSlH := ?_
    allLive := ?_
    symbolicAgreement := fun hr hr' => by
      obtain ⟨π, hc, hs⟩ := envRead_swap_heads hr
      obtain ⟨π', hc', hs'⟩ := envRead_swap_heads hr'
      exact hwf.symbolicAgreement hs hs'
    symbolicConditionalAgreement := fun hr hr' => by
      obtain ⟨π, hc, hs⟩ := envRead_swap_heads hr
      obtain ⟨π', hc', hs'⟩ := envRead_swap_heads hr'
      exact hwf.symbolicConditionalAgreement hs hs'
    conditionalAgreement := fun hr hr' => by
      obtain ⟨π, hc, hs⟩ := envRead_swap_heads hr
      obtain ⟨π', hc', hs'⟩ := envRead_swap_heads hr'
      exact hwf.conditionalAgreement hs hs'
  }
  · rw [hW]
    intro entry hmem
    simp only [Env.bindings_consAnon, List.mem_cons] at hmem ⊢
    rcases hmem with rfl | rfl | hmem
    · exact hwf.bindingsWf _ (by simp [Env.consAnon])
    · exact hwf.bindingsWf _ (by simp [Env.consAnon])
    · exact hwf.bindingsWf entry
        (by simp [Env.consAnon, hmem])
  · rw [hW]
    intro π_l vis ℓ α_l₀ α_l τ_f τs hloan
    obtain ⟨source_l, hcorr_l, hloanSource⟩ :=
      envRead_swap_heads hloan
    obtain ⟨source_b, α_b₀, α_b, τ_p_0, τ_p, current,
        hborrowSource, hrelated⟩ :=
      hwf.mlToMbH hloanSource
    rcases hborrowSource with hborrowSource | ⟨τ_c, hborrowSource⟩
    · obtain ⟨π_b, hcorr_b, hborrow⟩ :=
        envRead_swap_heads hborrowSource
      exact ⟨π_b, α_b₀, α_b, τ_p_0, τ_p, current, Or.inl hborrow, hrelated⟩
    · obtain ⟨π_b, hcorr_b, hborrow⟩ :=
        envRead_swap_heads hborrowSource
      exact ⟨π_b, α_b₀, α_b, τ_p_0, τ_p, current, Or.inr ⟨τ_c, hborrow⟩, hrelated⟩
  · rw [hW]
    intro π_b ℓ α_b₀ α_b τ_p_0 τ_p current hborrow
    obtain ⟨source_b, hcorr_b, hborrowSource⟩ :=
      envRead_swap_heads hborrow
    obtain ⟨source_l, vis_l, α_l₀, α_l, τ_f, τs,
        hloanSource, hrelated⟩ :=
      hwf.mbToMlH hborrowSource
    obtain ⟨π_l, hcorr_l, hloan⟩ :=
      envRead_swap_heads hloanSource
    exact ⟨π_l, vis_l, α_l₀, α_l, τ_f, τs, hloan, hrelated⟩
  · rw [hW]
    intro π_l vis ℓ Α_c α τ_f τs hloan
    obtain ⟨source_l, hcorr_l, hloanSource⟩ :=
      envRead_swap_heads hloan
    obtain ⟨source_b, β, τ_p_0, τ_p, τ_c_0, τ_c, v_c,
        hborrowSource, htype⟩ :=
      hwf.cmlToCmbH hloanSource
    obtain ⟨π_b, hcorr_b, hborrow⟩ :=
      envRead_swap_heads hborrowSource
    exact ⟨π_b, β, τ_p_0, τ_p, τ_c_0, τ_c, v_c, hborrow, htype⟩
  · rw [hW]
    intro π_b ℓ Α_c β τ_p_0 τ_p τ_c_0 τ_c v_c hborrow
    obtain ⟨source_b, hcorr_b, hborrowSource⟩ :=
      envRead_swap_heads hborrow
    obtain ⟨source_l, vis, α, τ_f, τs, hloanSource, htype⟩ :=
      hwf.cmbToCmlH hborrowSource
    obtain ⟨π_l, hcorr_l, hloan⟩ :=
      envRead_swap_heads hloanSource
    exact ⟨π_l, vis, α, τ_f, τs, hloan, htype⟩
  · intro π₀ π₁ ℓ v v' hread₀ hread₁ hid₀ hid₁
    obtain ⟨source₀, hcorr₀, hsource₀⟩ :=
      envRead_swap_heads hread₀
    obtain ⟨source₁, hcorr₁, hsource₁⟩ :=
      envRead_swap_heads hread₁
    have heq := hwf.loanUnique hsource₀ hsource₁ hid₀ hid₁
    subst source₁
    exact (headSwapCorr_inj
      hcorr₀.symm hcorr₁.symm).symm
  · intro π₀ π₁ ℓ v v' hread₀ hread₁ hid₀ hid₁
    obtain ⟨source₀, hcorr₀, hsource₀⟩ :=
      envRead_swap_heads hread₀
    obtain ⟨source₁, hcorr₁, hsource₁⟩ :=
      envRead_swap_heads hread₁
    have heq := hwf.borrowUnique hsource₀ hsource₁ hid₀ hid₁
    subst source₁
    exact (headSwapCorr_inj
      hcorr₀.symm hcorr₁.symm).symm
  · rw [hW]
    intro π_b ℓ α₀ τ₀ α τ hborrow
    obtain ⟨source_b, hcorr_b, hborrowSource⟩ :=
      envRead_swap_heads hborrow
    obtain ⟨source_l, vis, β, v_l, hloanSource, hle, hshared⟩ :=
      hwf.sbToSlH hborrowSource
    obtain ⟨π_l, -, hloan⟩ :=
      envRead_swap_heads hloanSource
    exact ⟨π_l, vis, β, v_l, hloan, hle, hshared⟩
  · unfold Env.AllValidLifetimes
    simp only [Value.AllValidLifetimes.hctx_iff]
    rw [hhid]
    intro entry hmem
    simp only [Env.bindings_consAnon, List.mem_cons] at hmem ⊢
    rcases hmem with rfl | rfl | hmem
    · exact Value.AllValidLifetimes.hctx_iff.mp (hwf.allLive (.anon, b) (by simp [Env.consAnon]))
    · exact Value.AllValidLifetimes.hctx_iff.mp (hwf.allLive (.anon, a) (by simp [Env.consAnon]))
    · exact Value.AllValidLifetimes.hctx_iff.mp <| hwf.allLive entry
        (by simp [Env.consAnon, hmem])

theorem EnvRead.consAnon_to_pushAnon
    {Ω : Env} {v r : Value} {π : Path}
    (hread : EnvRead (Env.consAnon v Ω) π r) :
    EnvRead (Ω.pushAnon v) π r := by
  cases hread with
  | base hlook hinner =>
      exact EnvRead.base (by
        obtain ⟨i, Q⟩ := π
        cases i with
        | zero => exact hlook
        | succ i => exact hlook) hinner

theorem EnvRead.pushAnon_to_consAnon
    {Ω : Env} {v r : Value} {π : Path}
    (hread : EnvRead (Ω.pushAnon v) π r) :
    EnvRead (Env.consAnon v Ω) π r := by
  cases hread with
  | base hlook hinner =>
      exact EnvRead.base (by
        obtain ⟨i, Q⟩ := π
        cases i with
        | zero => exact hlook
        | succ i => exact hlook) hinner

private theorem PlaceEval.consAnon_to_pushAnon
    {Γ : LftCtx} {Ω : Env}
    {head v out : Value} {π π' : Path}
    {P : Projs} {capa : Capa}
    (hpe :
      PlaceEval Γ (Env.consAnon head Ω)
        π v P capa out π') :
    PlaceEval Γ (Ω.pushAnon head)
      π v P capa out π' := by
  induction hpe with
  | ifThenElse hv hi ih => exact .ifThenElse hv ih
  | enterReservedLoan hv hk hi ih => exact .enterReservedLoan hv hk ih
  | enterActivatedResLoan hv hi ih => exact .enterActivatedResLoan hv ih
  | enterActivatedResBorrow hv hi ih => exact .enterActivatedResBorrow hv ih
  | cyclicResBorrow hv hP hk hl hi ih =>
      exact .cyclicResBorrow hv hP hk hl.consAnon_to_pushAnon ih
  | base hP hv => exact .base hP hv
  | derefBox hv hP hinner ih => exact .derefBox hv hP ih
  | derefMutBorrow hv hP hallow hinner ih =>
      exact .derefMutBorrow hv hP hallow ih
  | derefMutBorrowDerefCapa hv hP hk hle hinner ih =>
      exact .derefMutBorrowDerefCapa hv hP hk hle ih
  | derefPinnedMutBorrow hv hP hallow hinner ih =>
      exact .derefPinnedMutBorrow hv hP hallow ih
  | derefShrBorrow hv hloan hallow hinner ih =>
      exact .derefShrBorrow hv
        hloan.consAnon_to_pushAnon hallow ih
  | enterSharedLoan hv hk hinner ih =>
      exact .enterSharedLoan hv hk ih
  | enterVirtualMutLoan hv hallow hinner ih =>
      exact .enterVirtualMutLoan hv hallow ih
  | enterFakeMutLoan hv hinner ih =>
      exact .enterFakeMutLoan hv ih
  | cyclicMutLoan hv hborrow hinner ih =>
      exact .cyclicMutLoan hv
        hborrow.consAnon_to_pushAnon ih
  | enterVirtualBottom hv hinner ih =>
      exact .enterVirtualBottom hv ih
  | enterDeadShrBorrow hv hinner ih =>
      exact .enterDeadShrBorrow hv ih
  | enterDeadMutBorrow hv hinner ih =>
      exact .enterDeadMutBorrow hv ih
  | fieldTuple hv hlookup hP hinner ih =>
      exact .fieldTuple hv hlookup hP ih

  | fieldAdt hv hlookup hP hinner ih =>
      exact .fieldAdt hv hlookup hP ih
  | fieldVariants hv hlookup hP hinner ih =>
      exact .fieldVariants hv hlookup hP ih

theorem Env.WellFormedAndLive.pushAnon_of_consAnon {Δ : TyVarCtx}
    {Γ : LftCtx} {Ω : Env} {v : Value}
    (hwf :
      Env.WellFormedAndLive D Δ Γ (Env.consAnon v Ω)) :
    Env.WellFormedAndLive D Δ Γ (Ω.pushAnon v) := by
  have hreserved : (Ω.pushAnon v).ReservedPairs D Δ (Env.hctx Γ (Env.consAnon v Ω)) :=
    hwf.toWellFormed.reservedPairs_hctx.relocate
      (fun _ hr => ⟨_, hr.pushAnon_to_consAnon⟩)
      (fun _ hr => ⟨_, hr.consAnon_to_pushAnon⟩)
  have hhid := BC.LftCtx.extend_nil_congr Γ (X := (Ω.pushAnon v).hidden) (Y := (Env.consAnon v Ω).hidden) (fun x => by simp only [Env.hidden, Env.bindings_consAnon, Env.bindings_pushAnon, List.flatMap_cons, List.mem_append])
  have hW : Env.hctx Γ (Ω.pushAnon v) = Env.hctx Γ (Env.consAnon v Ω) :=
    id (Env.hctx_eq_of_folds_mem fun f => by
      simp only [Env.folds, Env.bindings_consAnon, Env.bindings_pushAnon, List.flatMap_cons,
        List.mem_append])
  refine {
    declsWf := hwf.declsWf
    tyVarsWf := hwf.tyVarsWf
    bindingsWf := ?_
    mlToMbH := ?_
    mbToMlH := ?_
    cmlToCmbH := ?_
    cmbToCmlH := ?_
    rlToRbH := by rw [hW]; exact hreserved.rlToRb
    rbToRlH := by rw [hW]; exact hreserved.rbToRl
    crlToCrbH := by rw [hW]; exact hreserved.crlToCrb
    crbToCrlH := by rw [hW]; exact hreserved.crbToCrl
    loanUnique := ?_
    borrowUnique := ?_
    sbToSlH := ?_
    allLive := ?_
    symbolicAgreement := fun hr hr' =>
      hwf.symbolicAgreement hr.pushAnon_to_consAnon hr'.pushAnon_to_consAnon
    symbolicConditionalAgreement := fun hr hr' =>
      hwf.symbolicConditionalAgreement hr.pushAnon_to_consAnon hr'.pushAnon_to_consAnon
    conditionalAgreement := fun hr hr' =>
      hwf.conditionalAgreement hr.pushAnon_to_consAnon hr'.pushAnon_to_consAnon
  }
  · rw [hW]
    intro entry hmem
    simp only [Env.bindings_pushAnon, List.mem_cons] at hmem
    rcases hmem with rfl | hmem
    · exact hwf.bindingsWf
        (.anon, v)
        (by simp [Env.consAnon])
    · exact hwf.bindingsWf entry
        (by simp [Env.consAnon, hmem])
  · rw [hW]
    intro π_l vis ℓ α_l₀ α_l τ_f τs hloan
    obtain ⟨π_b, α_b₀, α_b, τ_p_0, τ_p, current,
        hborrow, hrelated⟩ :=
      hwf.mlToMbH hloan.pushAnon_to_consAnon
    exact ⟨π_b, α_b₀, α_b, τ_p_0, τ_p, current,
      hborrow.imp (fun h => h.consAnon_to_pushAnon)
        (fun ⟨τ_c, h⟩ => ⟨τ_c, h.consAnon_to_pushAnon⟩), hrelated⟩
  · rw [hW]
    intro π_b ℓ α_b₀ α_b τ_p_0 τ_p current hborrow
    obtain ⟨π_l, vis_l, α_l₀, α_l, τ_f, τs,
        hloan, hrelated⟩ :=
      hwf.mbToMlH hborrow.pushAnon_to_consAnon
    exact ⟨π_l, vis_l, α_l₀, α_l, τ_f, τs,
      hloan.consAnon_to_pushAnon, hrelated⟩
  · rw [hW]
    intro π_l vis ℓ Α_c α τ_f τs hloan
    obtain ⟨π_b, β, τ_p_0, τ_p, τ_c_0, τ_c, v_c, hborrow, htype⟩ :=
      hwf.cmlToCmbH hloan.pushAnon_to_consAnon
    exact ⟨π_b, β, τ_p_0, τ_p, τ_c_0, τ_c, v_c,
      hborrow.consAnon_to_pushAnon, htype⟩
  · rw [hW]
    intro π_b ℓ Α_c β τ_p_0 τ_p τ_c_0 τ_c v_c hborrow
    obtain ⟨π_l, vis, α, τ_f, τs, hloan, htype⟩ :=
      hwf.cmbToCmlH hborrow.pushAnon_to_consAnon
    exact ⟨π_l, vis, α, τ_f, τs,
      hloan.consAnon_to_pushAnon, htype⟩
  · intro π₀ π₁ ℓ v v' hread₀ hread₁ hid₀ hid₁
    exact hwf.loanUnique
      hread₀.pushAnon_to_consAnon
      hread₁.pushAnon_to_consAnon hid₀ hid₁
  · intro π₀ π₁ ℓ v v' hread₀ hread₁ hid₀ hid₁
    exact hwf.borrowUnique
      hread₀.pushAnon_to_consAnon
      hread₁.pushAnon_to_consAnon hid₀ hid₁
  · rw [hW]
    intro π_b ℓ α₀ τ₀ α τ_b hborrow
    obtain ⟨π_l, vis, β, v_l, hloan, hle, hshared⟩ :=
      hwf.sbToSlH hborrow.pushAnon_to_consAnon
    exact ⟨π_l, vis, β, v_l, hloan.consAnon_to_pushAnon, hle, hshared⟩
  · unfold Env.AllValidLifetimes
    simp only [Value.AllValidLifetimes.hctx_iff]
    rw [hhid]
    intro entry hmem
    simp only [Env.bindings_pushAnon, List.mem_cons] at hmem
    rcases hmem with rfl | hmem
    · exact Value.AllValidLifetimes.hctx_iff.mp <| hwf.allLive
        (.anon, v)
        (by simp [Env.consAnon])
    · exact Value.AllValidLifetimes.hctx_iff.mp <| hwf.allLive entry
        (by simp [Env.consAnon, hmem])

theorem Env.AnonDroppable.pushAnon {Δ : TyVarCtx}
    {Γ : LftCtx} {Ω : Env} {v : Value}
    (hdrop : Env.AnonDroppable D Δ Γ Ω)
    (hv : Forgettable D Δ Γ ∅ false v) :
    Env.AnonDroppable D Δ Γ (Ω.pushAnon v) := by
  intro b value hmem hAnon
  simp only [Env.bindings_pushAnon, List.mem_cons] at hmem
  rcases hmem with hhead | htail
  · injection hhead with hb hvalue
    subst b
    subst value
    exact hv
  · exact hdrop htail hAnon

theorem Relocated.source_inj {i : Nat} {Pi : PathElems}
    {σ σ' ρ : Path}
    (h : Relocated i Pi σ ρ) (h' : Relocated i Pi σ' ρ) :
    σ = σ' := by
  rcases h with hs | ⟨hi, Q, hP, hρ⟩
  · rcases h' with hs' | ⟨_, Q', _, hρ'⟩
    · have heq : (⟨σ.pos + 1, σ.projs⟩ : Path) =
          ⟨σ'.pos + 1, σ'.projs⟩ := hs.symm.trans hs'
      obtain ⟨p, P⟩ := σ
      obtain ⟨p', P'⟩ := σ'
      injection heq with hpos hprojs
      have hp : p = p' := Nat.succ.inj (by simpa using hpos)
      subst p'
      congr
    · have heq : (⟨σ.pos + 1, σ.projs⟩ : Path) = ⟨0, Q'⟩ :=
        hs.symm.trans hρ'
      have hpos := congrArg Path.pos heq
      simp at hpos
  · rcases h' with hs' | ⟨hi', Q', hP', hρ'⟩
    · have heq : (⟨0, Q⟩ : Path) = ⟨σ'.pos + 1, σ'.projs⟩ :=
        hρ.symm.trans hs'
      have hpos := congrArg Path.pos heq
      simp at hpos
    · have heq : (⟨0, Q⟩ : Path) = ⟨0, Q'⟩ := hρ.symm.trans hρ'
      injection heq with _ hQ
      obtain ⟨p, P⟩ := σ
      obtain ⟨p', P'⟩ := σ'
      simp only at hi hi' hP hP'
      have hp : p = p' := hi.trans hi'.symm
      subst p'
      congr
      rw [hP, hP', hQ]

private theorem reloc_shift_under_disj {Ω : Env} {v w w' r : Value}
    {i : Nat} {Pi : PathElems} {τ_v : BC.Ty}
    {σ σ' ρ : Path}
    (hlook : Ω.lookup i = some w)
    (hread_v : MutRead w Pi v)
    (hwrite : Write w Pi (.bot none τ_v) w')
    (hnd : (∀ x, r ≠ .box x) ∧
      (∀ a b c d₀ d e, r ≠ .mutBorrow a b c d₀ d e) ∧
      (∀ x τ, r ≠ .bot (some x) τ) ∧
      (∀ vs, r ≠ .tuple vs) ∧
      (∀ α x, r ≠ .fakeMutLoan α x) ∧
      (∀ T n? cons αs τs vs {ηs ζ φ},
        r ≠ .adt T n? cons αs τs vs ηs ζ φ))
    (hnotBot : ∀ x τ, r ≠ .bot x τ)
    (hread : EnvRead Ω σ r)
    (hshift : σ' = ⟨σ.pos + 1, σ.projs⟩)
    (hread' : EnvRead (Env.consAnon v (Ω.update i w')) σ' r)
    (hunderPos : ρ.pos = i) (Q : PathElems)
    (hunderProjs : ρ.projs = Pi ++ Q)
    (hres : ∀ ℓ a₀ a p c vis b₀ b f ts,
      r ≠ .resLoan true ℓ a₀ a p c vis b₀ b f ts) :
    Path.Disjoint σ ρ := by
  obtain ⟨j, L⟩ := σ
  obtain ⟨k, R⟩ := ρ
  simp only at hshift hunderPos hunderProjs
  subst k
  subst R
  rw [hshift] at hread'
  have hnotUnder : ¬ (j = i ∧ Pi <+: L) := by
    rintro ⟨rfl, ⟨S, rfl⟩⟩
    have hbot := Eread_underPi_bot hlook hwrite hread'
    exact absurd hbot (hnotBot none _)
  have hnotAncestor : ¬ (j = i ∧ L <+: Pi) := by
    rintro ⟨rfl, hpre⟩
    have hne : L ≠ Pi := by
      rintro rfl
      exact hnotUnder ⟨rfl, List.prefix_rfl⟩
    cases hread with
    | base hl hr =>
        rw [hlook] at hl
        injection hl with e
        subst e
        rcases ancestor_descendable hread_v hr hpre hne with
          ⟨x, hx⟩ |
          ⟨a, b, c, d₀, d, e, hx⟩ |
          ⟨x, τ, hx⟩ |
          ⟨vs, hx⟩ |
          ⟨T_f, n?_f, cons_f, αs_f, τs_f, vs_f, hx⟩ |
          ⟨α, x, hx⟩ |
          ⟨ℓ, a₀, a, p, c, vis, b₀, b, f, ts, hx⟩
        · exact absurd hx (hnd.1 x)
        · exact absurd hx (hnd.2.1 a b c d₀ d e)
        · exact absurd hx (hnd.2.2.1 x τ)
        · exact absurd hx (hnd.2.2.2.1 vs)
        · obtain ⟨ηs_f, ζ_f, φ_f, hx⟩ := hx
          exact absurd hx (hnd.2.2.2.2.2 T_f n?_f cons_f αs_f τs_f vs_f)
        · exact absurd hx (hnd.2.2.2.2.1 α x)
        · exact hres ℓ a₀ a p c vis b₀ b f ts hx
  simp only [Path.Disjoint, Path.IsPrefix]
  constructor
  · rintro ⟨hji, hpre⟩
    have hPi : Pi <+: Pi ++ Q := ⟨Q, rfl⟩
    rcases List.prefix_or_prefix_of_prefix hpre hPi with
      hLPi | hPiL
    · exact hnotAncestor ⟨hji, hLPi⟩
    · exact hnotUnder ⟨hji, hPiL⟩
  · rintro ⟨hij, hpre⟩
    exact hnotUnder ⟨hij.symm,
      List.IsPrefix.trans ⟨Q, rfl⟩ hpre⟩

private theorem reloc_disj_reflect_simple {Ω : Env}
    {v w w' r₁ r₂ : Value}
    {i : Nat} {Pi : PathElems} {τ_v : BC.Ty}
    {σ₁ σ₁' σ₂ σ₂' : Path}
    (hlook : Ω.lookup i = some w)
    (hread_v : MutRead w Pi v)
    (hwrite : Write w Pi (.bot none τ_v) w')
    (hnd₁ : (∀ x, r₁ ≠ .box x) ∧
      (∀ a b c d₀ d e, r₁ ≠ .mutBorrow a b c d₀ d e) ∧
      (∀ x τ, r₁ ≠ .bot (some x) τ) ∧
      (∀ vs, r₁ ≠ .tuple vs) ∧
      (∀ α x, r₁ ≠ .fakeMutLoan α x) ∧
      (∀ T n? cons αs τs vs {ηs ζ φ},
        r₁ ≠ .adt T n? cons αs τs vs ηs ζ φ))
    (hnd₂ : (∀ x, r₂ ≠ .box x) ∧
      (∀ a b c d₀ d e, r₂ ≠ .mutBorrow a b c d₀ d e) ∧
      (∀ x τ, r₂ ≠ .bot (some x) τ) ∧
      (∀ vs, r₂ ≠ .tuple vs) ∧
      (∀ α x, r₂ ≠ .fakeMutLoan α x) ∧
      (∀ T n? cons αs τs vs {ηs ζ φ},
        r₂ ≠ .adt T n? cons αs τs vs ηs ζ φ))
    (hnotBot₁ : ∀ x τ, r₁ ≠ .bot x τ)
    (hnotBot₂ : ∀ x τ, r₂ ≠ .bot x τ)
    (h₁ : EnvRead Ω σ₁ r₁)
    (h₂ : EnvRead Ω σ₂ r₂)
    (hrel₁ : Relocated i Pi σ₁ σ₁')
    (hrel₂ : Relocated i Pi σ₂ σ₂')
    (h₁' : EnvRead (Env.consAnon v (Ω.update i w')) σ₁' r₁)
    (h₂' : EnvRead (Env.consAnon v (Ω.update i w')) σ₂' r₂)
    (hdisjoint : Path.Disjoint σ₁' σ₂')
    (hres₁ : ∀ ℓ a₀ a p c vis b₀ b f ts,
      r₁ ≠ .resLoan true ℓ a₀ a p c vis b₀ b f ts)
    (hres₂ : ∀ ℓ a₀ a p c vis b₀ b f ts,
      r₂ ≠ .resLoan true ℓ a₀ a p c vis b₀ b f ts) :
    Path.Disjoint σ₁ σ₂ := by
  rcases hrel₁ with hs₁ | ⟨hi₁, Q₁, hP₁, hρ₁⟩
  · rcases hrel₂ with hs₂ | ⟨hi₂, Q₂, hP₂, -⟩
    · subst hs₁
      subst hs₂
      simpa [Path.Disjoint, Path.IsPrefix] using hdisjoint
    · exact reloc_shift_under_disj hlook hread_v hwrite
        hnd₁ hnotBot₁ h₁ hs₁ h₁' hi₂ Q₂ hP₂ hres₁
  · rcases hrel₂ with hs₂ | ⟨hi₂, Q₂, hP₂, hρ₂⟩
    · have hd := reloc_shift_under_disj hlook hread_v hwrite
        hnd₂ hnotBot₂ h₂ hs₂ h₂' hi₁ Q₁ hP₁ hres₂
      exact ⟨hd.2, hd.1⟩
    · obtain ⟨p₁, P₁⟩ := σ₁
      obtain ⟨p₂, P₂⟩ := σ₂
      simp only at hi₁ hi₂ hP₁ hP₂ hρ₁ hρ₂
      subst p₁
      subst p₂
      subst P₁
      subst P₂
      rw [hρ₁, hρ₂] at hdisjoint
      simpa [Path.Disjoint, Path.IsPrefix,
        List.prefix_self_append_iff] using hdisjoint

theorem Write.replace {w out₁ out₂ n₁ n₂ : Value}
    {P : PathElems}
    (h₁ : Write w P n₁ out₁)
    (h₂ : Write w P n₂ out₂) :
    Write out₁ P n₂ out₂ := by
  induction h₁ generalizing out₂ n₂ with
  | ifThenElse he hP hout hi ih =>
      subst he
      subst hout
      cases h₂ with
      | ifThenElse he₂ hP₂ hout₂ hw₂ =>
          cases he₂
          injection hP₂.symm.trans hP with hhead htail
          subst htail
          exact .ifThenElse rfl hP hout₂ (ih hw₂)
      | base hp => simp_all
      | var hv | derefBox hv | derefMutBorrow hv
      | cyclicMutBorrow hv | pinnedMutBorrow hv | virtualMutLoan hv
      | fakeMutLoan hv | bot hv | deadMutBorrow hv | deadShrBorrow hv | shrLoan hv
      | fieldTuple hv | fieldAdt hv | fieldVariants hv
      | resLoan hv | cyclicResLoan hv | activatedResLoan hv | activatedResBorrow hv =>
          cases hv
  | resLoan he hP hout hi ih =>
      subst he
      subst hout
      cases h₂ with
      | resLoan he₂ hP₂ hout₂ hw₂ =>
          cases he₂
          injection hP₂.symm.trans hP with hhead htail
          subst htail
          exact .resLoan rfl hP hout₂ (ih hw₂)
      | _ => simp_all
  | cyclicResLoan he hP hout hi ih =>
      subst he
      subst hout
      cases h₂ with
      | cyclicResLoan he₂ hP₂ hout₂ hw₂ =>
          cases he₂
          injection hP₂.symm.trans hP with hhead htail
          subst htail
          exact .cyclicResLoan rfl hP hout₂ (ih hw₂)
      | _ => simp_all
  | activatedResLoan he hP hout hi ih =>
      subst he
      subst hout
      cases h₂ with
      | activatedResLoan he₂ hP₂ hout₂ hw₂ =>
          cases he₂
          injection hP₂.symm.trans hP with hhead htail
          subst htail
          exact .activatedResLoan rfl hP hout₂ (ih hw₂)
      | _ => simp_all
  | activatedResBorrow he hP hout hi ih =>
      subst he
      subst hout
      cases h₂ with
      | activatedResBorrow he₂ hP₂ hout₂ hw₂ =>
          cases he₂
          injection hP₂.symm.trans hP with hhead htail
          subst htail
          exact .activatedResBorrow rfl hP hout₂ (ih hw₂)
      | _ => simp_all
  | base hP hout =>
      subst hP
      subst hout
      cases h₂ with
      | base hP hout =>
          exact Write.base hP hout
      | _ => simp only [reduceCtorEq] at *
  | var he hP hout _ ih =>
      subst he
      subst hout
      cases h₂ with
      | var he₂ hP₂ hout₂ hw₂ =>
          cases he₂
          injection hP₂.symm.trans hP with _ eP
          subst eP
          subst out₂
          exact .var rfl hP rfl (ih hw₂)
      | _ => simp_all
  | derefBox he hP hout _ ih =>
      subst he
      subst hout
      cases h₂ with
      | derefBox he₂ hP₂ hout₂ hw₂ =>
          cases he₂
          injection hP₂.symm.trans hP with _ eP
          subst eP
          exact Write.derefBox rfl hP hout₂ (ih hw₂)
      | _ => simp_all
  | derefMutBorrow he hP hout _ ih =>
      subst he
      subst hout
      cases h₂ with
      | derefMutBorrow he₂ hP₂ hout₂ hw₂ =>
          cases he₂
          injection hP₂.symm.trans hP with _ eP
          subst eP
          exact Write.derefMutBorrow rfl hP hout₂ (ih hw₂)
      | _ => simp_all
  | cyclicMutBorrow he hP hout _ ih =>
      subst he
      subst hout
      cases h₂ with
      | cyclicMutBorrow he₂ hP₂ hout₂ hw₂ =>
          cases he₂
          injection hP₂.symm.trans hP with _ eP
          subst eP
          exact Write.cyclicMutBorrow rfl hP hout₂ (ih hw₂)
      | _ => simp_all
  | pinnedMutBorrow he hP hout _ ih =>
      subst he
      subst hout
      cases h₂ with
      | pinnedMutBorrow he₂ hP₂ hout₂ hw₂ =>
          cases he₂
          injection hP₂.symm.trans hP with _ eP
          subst eP
          exact Write.pinnedMutBorrow rfl hP hout₂ (ih hw₂)
      | _ => simp_all
  | virtualMutLoan he hP hout _ ih =>
      subst he
      subst hout
      cases h₂ with
      | virtualMutLoan he₂ hP₂ hout₂ hw₂ =>
          cases he₂
          injection hP₂.symm.trans hP with _ eP
          subst eP
          exact Write.virtualMutLoan rfl hP hout₂ (ih hw₂)
      | _ => simp_all
  | fakeMutLoan he hP hout _ ih =>
      subst he
      subst hout
      cases h₂ with
      | fakeMutLoan he₂ hP₂ hout₂ hw₂ =>
          cases he₂
          injection hP₂.symm.trans hP with _ eP
          subst eP
          exact Write.fakeMutLoan rfl hP hout₂ (ih hw₂)
      | _ => simp_all
  | bot he hP hout _ ih =>
      subst he
      subst hout
      cases h₂ with
      | bot he₂ hP₂ hout₂ hw₂ =>
          cases he₂
          injection hP₂.symm.trans hP with _ eP
          subst eP
          exact Write.bot rfl hP hout₂ (ih hw₂)
      | _ => simp_all
  | deadMutBorrow he hP hout _ ih =>
      subst he
      subst hout
      cases h₂ with
      | deadMutBorrow he₂ hP₂ hout₂ hw₂ =>
          cases he₂
          injection hP₂.symm.trans hP with _ eP
          subst eP
          exact Write.deadMutBorrow rfl hP hout₂ (ih hw₂)
      | _ => simp_all
  | deadShrBorrow he hP hout _ ih =>
      subst he
      subst hout
      cases h₂ with
      | deadShrBorrow he₂ hP₂ hout₂ hw₂ =>
          cases he₂
          injection hP₂.symm.trans hP with _ eP
          subst eP
          exact Write.deadShrBorrow rfl hP hout₂ (ih hw₂)
      | _ => simp_all
  | shrLoan he hP hout _ ih =>
      subst he
      subst hout
      cases h₂ with
      | shrLoan he₂ hP₂ hout₂ hw₂ =>
          cases he₂
          injection hP₂.symm.trans hP with _ eP
          subst eP
          exact Write.shrLoan rfl hP hout₂ (ih hw₂)
      | _ => simp_all
  | fieldTuple he hlookup hP hout _ ih =>
      subst he
      subst hout
      cases h₂ with
      | fieldTuple he₂ hlookup₂ hP₂ hout₂ hw₂ =>
          cases he₂
          injection hP₂.symm.trans hP with hiEq eP
          injection hiEq with hiEq'
          subst hiEq'
          subst eP
          have hcomponent :=
            Option.some.inj (hlookup.symm.trans hlookup₂)
          subst_vars
          obtain ⟨hi, hget⟩ :=
            List.getElem?_eq_some_iff.mp hlookup
          exact Write.fieldTuple rfl (by
            simp [hi]) hP (by simp) (ih hw₂)
      | _ => simp_all

  | fieldAdt he hlookup hP hout _ ih =>
      subst he
      subst hout
      cases h₂ with
      | fieldAdt he₂ hlookup₂ hP₂ hout₂ hw₂ =>
          cases he₂
          injection hP₂.symm.trans hP with hiEq eP
          injection hiEq with hiEq'
          subst hiEq'
          subst eP
          have hcomponent :=
            Option.some.inj (hlookup.symm.trans hlookup₂)
          subst_vars
          obtain ⟨hi, hget⟩ :=
            List.getElem?_eq_some_iff.mp hlookup
          exact Write.fieldAdt rfl (by
            simp [hi]) hP (by simp) (ih hw₂)
      | _ => simp_all
  | fieldVariants he hlookup hP hout _ ih =>
      subst he
      subst hout
      cases h₂ with
      | fieldVariants he₂ hlookup₂ hP₂ hout₂ hw₂ =>
          cases he₂
          injection hP₂.symm.trans hP with hiEq eP
          injection hiEq with hiEq'
          subst hiEq'
          subst eP
          have hcomponent :=
            Option.some.inj (hlookup.symm.trans hlookup₂)
          subst_vars
          obtain ⟨hi, hget⟩ :=
            List.getElem?_eq_some_iff.mp hlookup
          exact Write.fieldVariants rfl (by
            simp [hi]) hP (by simp) (ih hw₂)
      | _ => simp_all

theorem MutRead.write_new {w old new out : Value}
    {P : PathElems}
    (hread : MutRead w P old)
    (hwrite : Write w P new out) :
    MutRead out P new := by
  induction hread generalizing out with
  | base hP hold =>
      subst hP
      subst hold
      cases hwrite with
      | base hP hout =>
          exact MutRead.base hP hout.symm
      | _ => simp only [reduceCtorEq] at *
  | derefBox he hP _ ih =>
      subst he
      cases hwrite with
      | derefBox he₂ hP₂ hout hw₂ =>
          cases he₂
          injection hP₂.symm.trans hP with _ eP
          subst eP
          exact MutRead.derefBox hout hP (ih hw₂)
      | _ => simp_all
  | derefMutBorrow he hP _ ih =>
      subst he
      cases hwrite with
      | derefMutBorrow he₂ hP₂ hout hw₂ =>
          cases he₂
          injection hP₂.symm.trans hP with _ eP
          subst eP
          exact MutRead.derefMutBorrow hout hP (ih hw₂)
      | _ => simp_all
  | fakeMutLoan he hP _ ih =>
      subst he
      cases hwrite with
      | fakeMutLoan he₂ hP₂ hout hw₂ =>
          cases he₂
          injection hP₂.symm.trans hP with _ eP
          subst eP
          exact MutRead.fakeMutLoan hout hP (ih hw₂)
      | _ => simp_all
  | resLoan he hP _ ih =>
      subst he
      cases hwrite with
      | resLoan he₂ hP₂ hout hw₂ =>
          cases he₂
          injection hP₂.symm.trans hP with _ eP
          subst eP
          exact MutRead.resLoan hout hP (ih hw₂)
      | _ => simp_all
  | virtualBottom he hP _ ih =>
      subst he
      cases hwrite with
      | bot he₂ hP₂ hout hw₂ =>
          cases he₂
          injection hP₂.symm.trans hP with _ eP
          subst eP
          exact MutRead.virtualBottom hout hP (ih hw₂)
      | _ => simp_all
  | fieldTuple he hlookup hP _ ih =>
      subst he
      cases hwrite with
      | fieldTuple he₂ hlookup₂ hP₂ hout hw₂ =>
          cases he₂
          injection hP₂.symm.trans hP with hiEq eP
          injection hiEq with hiEq'
          subst hiEq'
          subst eP
          have hcomponent :=
            Option.some.inj (hlookup.symm.trans hlookup₂)
          subst_vars
          obtain ⟨hi, hget⟩ :=
            List.getElem?_eq_some_iff.mp hlookup
          exact MutRead.fieldTuple rfl (by
            simp [hi]) hP (ih hw₂)
      | _ => simp_all

  | fieldAdt he hlookup hP _ ih =>
      subst he
      cases hwrite with
      | fieldAdt he₂ hlookup₂ hP₂ hout hw₂ =>
          cases he₂
          injection hP₂.symm.trans hP with hiEq eP
          injection hiEq with hiEq'
          subst hiEq'
          subst eP
          have hcomponent :=
            Option.some.inj (hlookup.symm.trans hlookup₂)
          subst_vars
          obtain ⟨hi, hget⟩ :=
            List.getElem?_eq_some_iff.mp hlookup
          exact MutRead.fieldAdt rfl (by
            simp [hi]) hP (ih hw₂)
      | _ => simp_all

theorem MutRead.write_self {w old : Value} {P : PathElems}
    (hread : MutRead w P old) :
    Write w P old w := by
  induction hread with
  | base hP hold =>
      subst hP
      subst hold
      exact Write.base rfl rfl
  | derefBox he hP _ ih =>
      subst he
      exact Write.derefBox rfl hP rfl ih
  | derefMutBorrow he hP _ ih =>
      subst he
      exact Write.derefMutBorrow rfl hP rfl ih
  | fakeMutLoan he hP _ ih =>
      subst he
      exact Write.fakeMutLoan rfl hP rfl ih
  | resLoan he hP _ ih =>
      subst he
      exact Write.resLoan rfl hP rfl ih
  | virtualBottom he hP _ ih =>
      subst he
      exact Write.bot rfl hP rfl ih
  | fieldTuple he hlookup hP _ ih =>
      subst he
      obtain ⟨hi, hget⟩ := List.getElem?_eq_some_iff.mp hlookup
      exact Write.fieldTuple rfl hlookup hP
        (by
          rw [← hget]
          exact congrArg Value.tuple
            (List.set_getElem_self _ _ hi).symm) ih

  | fieldAdt he hlookup hP _ ih =>
      subst he
      obtain ⟨hi, hget⟩ := List.getElem?_eq_some_iff.mp hlookup
      exact Write.fieldAdt rfl hlookup hP
        (by
          rw [← hget]
          congr 1
          exact (List.set_getElem_self _ _ hi).symm) ih

private theorem list_forall_restore {P : Value → Prop}
    {bl : List (Binder × Value)} {i : Nat} {b : Binder} {w w' : Value}
    (hget : bl[i]? = some (b, w))
    (hall : ∀ q ∈ bl.set i (b, w'), P q.2)
    (hw : P w) :
    ∀ q ∈ bl, P q.2 := by
  induction bl generalizing i with
  | nil => simp at hget
  | cons head tail ih =>
      obtain ⟨b₀, v₀⟩ := head
      cases i with
      | zero =>
          simp only [List.getElem?_cons_zero, Option.some.injEq,
            Prod.mk.injEq] at hget
          obtain ⟨rfl, rfl⟩ := hget
          simp only [List.set_cons_zero, List.mem_cons] at hall
          intro q hq
          rcases List.mem_cons.mp hq with rfl | hq
          · exact hw
          · exact hall q (Or.inr hq)
      | succ i =>
          simp only [List.getElem?_cons_succ] at hget
          simp only [List.set_cons_succ, List.mem_cons] at hall
          intro q hq
          rcases List.mem_cons.mp hq with rfl | hq
          · exact hall _ (Or.inl rfl)
          · exact ih hget (fun r hr => hall r (Or.inr hr)) q hq

theorem update_forall_restore {P : Value → Prop}
    {Ω : Env} {i : Nat} {b : Binder} {w w' : Value}
    (hget : Ω.bindings[i]? = some (b, w))
    (hall : ∀ q ∈ (Ω.update i w').bindings, P q.2)
    (hw : P w) :
    ∀ q ∈ Ω.bindings, P q.2 := by
  rw [Env.bindings_update Ω i w' hget] at hall
  exact list_forall_restore hget hall hw

theorem PlaceEval.reloc_in {Γ : LftCtx} {Ω : Env}
    {v w w' : Value} {i : Nat} {Pi : PathElems}
    {τ_v : BC.Ty}
    (hlook : Ω.lookup i = some w)
    (hread_v : MutRead w Pi v)
    (hwrite : Write w Pi (.bot none τ_v) w')
    {σ ρ ρ' : Path} {u u' : Value}
    {P : BC.Projs} {k : Capa}
    (hrel : Relocated i Pi σ ρ)
    (h : PlaceEval Γ (Env.consAnon v (Ω.update i w'))
      ρ u P k u' ρ') :
    ∃ σ', Relocated i Pi σ' ρ' ∧
      PlaceEval Γ Ω σ u P k u' σ' := by
  induction h generalizing σ with
  | ifThenElse hv hi ih =>
      obtain ⟨σ', hr, hp⟩ := ih (hrel.append .ifThenElse)
      exact ⟨σ', hr, .ifThenElse hv hp⟩
  | enterReservedLoan hv hk hi ih =>
      obtain ⟨σ', hr, hp⟩ := ih (hrel.append .loan)
      exact ⟨σ', hr, .enterReservedLoan hv hk hp⟩
  | enterActivatedResLoan hv hi ih =>
      obtain ⟨σ', hr, hp⟩ := ih (hrel.append .loan)
      exact ⟨σ', hr, .enterActivatedResLoan hv hp⟩
  | enterActivatedResBorrow hv hi ih =>
      obtain ⟨σ', hr, hp⟩ := ih (hrel.append .loan)
      exact ⟨σ', hr, .enterActivatedResBorrow hv hp⟩
  | cyclicResBorrow hv hP hk hl hi ih =>
      obtain ⟨σ_l, hr_l, hl'⟩ := reloc_in_simple hlook hread_v hwrite (by simp) hl
      obtain ⟨σ', hr, hp⟩ := ih (hr_l.append .loan)
      exact ⟨σ', hr, .cyclicResBorrow hv hP hk hl' hp⟩
  | base hP hu =>
      exact ⟨σ, hrel, .base hP hu⟩
  | derefBox hu hP _ ih =>
      obtain ⟨σ', hrel', hpe⟩ :=
        ih (hrel.append .deref)
      exact ⟨σ', hrel', .derefBox hu hP hpe⟩
  | derefMutBorrow hu hP hallow _ ih =>
      obtain ⟨σ', hrel', hpe⟩ :=
        ih (hrel.append .deref)
      exact ⟨σ', hrel',
        .derefMutBorrow hu hP hallow hpe⟩
  | derefMutBorrowDerefCapa hu hP hk hle _ ih =>
      obtain ⟨σ', hrel', hpe⟩ :=
        ih (hrel.append .deref)
      exact ⟨σ', hrel',
        .derefMutBorrowDerefCapa hu hP hk hle hpe⟩
  | derefPinnedMutBorrow hu hP hallow _ ih =>
      obtain ⟨σ', hrel', hpe⟩ :=
        ih (hrel.append .deref)
      exact ⟨σ', hrel',
        .derefPinnedMutBorrow hu hP hallow hpe⟩
  | derefShrBorrow hu hloan hallow _ ih =>
      obtain ⟨σ_l, hrel_l, hloan'⟩ :=
        reloc_in_simple hlook hread_v hwrite
          ⟨by simp, by simp, by simp, by simp, by simp⟩ hloan
      obtain ⟨σ', hrel', hpe⟩ :=
        ih (hrel_l.append .loan)
      exact ⟨σ', hrel',
        .derefShrBorrow hu hloan' hallow hpe⟩
  | enterSharedLoan hu hk _ ih =>
      obtain ⟨σ', hrel', hpe⟩ :=
        ih (hrel.append .loan)
      exact ⟨σ', hrel',
        .enterSharedLoan hu hk hpe⟩
  | enterVirtualMutLoan hu hallow _ ih =>
      obtain ⟨σ', hrel', hpe⟩ :=
        ih (hrel.append .loan)
      exact ⟨σ', hrel',
        .enterVirtualMutLoan hu hallow hpe⟩
  | enterFakeMutLoan hu _ ih =>
      obtain ⟨σ', hrel', hpe⟩ :=
        ih (hrel.append .loan)
      exact ⟨σ', hrel',
        .enterFakeMutLoan hu hpe⟩
  | cyclicMutLoan hu hborrow _ ih =>
      obtain ⟨σ_b, hrel_b, hborrow'⟩ :=
        reloc_in_simple hlook hread_v hwrite
          ⟨by simp, by simp, by simp, by simp, by simp⟩ hborrow
      obtain ⟨σ', hrel', hpe⟩ :=
        ih (hrel_b.append .cycle)
      exact ⟨σ', hrel',
        .cyclicMutLoan hu hborrow' hpe⟩
  | enterVirtualBottom hu _ ih =>
      obtain ⟨σ', hrel', hpe⟩ :=
        ih (hrel.append .bot)
      exact ⟨σ', hrel',
        .enterVirtualBottom hu hpe⟩
  | enterDeadShrBorrow hu _ ih =>
      obtain ⟨σ', hrel', hpe⟩ :=
        ih (hrel.append .bot)
      exact ⟨σ', hrel',
        .enterDeadShrBorrow hu hpe⟩
  | enterDeadMutBorrow hu _ ih =>
      obtain ⟨σ', hrel', hpe⟩ :=
        ih (hrel.append .bot)
      exact ⟨σ', hrel',
        .enterDeadMutBorrow hu hpe⟩
  | fieldTuple hu hlookup hP _ ih =>
      rename_i index projs rest capa hinner
      obtain ⟨σ', hrel', hpe⟩ :=
        ih (hrel.append (.field index))
      exact ⟨σ', hrel',
        .fieldTuple hu hlookup hP hpe⟩

  | fieldAdt hu hlookup hP _ ih =>
      rename_i index projs rest capa hinner
      obtain ⟨σ', hrel', hpe⟩ :=
        ih (hrel.append (.field index))
      exact ⟨σ', hrel',
        .fieldAdt hu hlookup hP hpe⟩
  | fieldVariants hu hlookup hP _ ih =>
      rename_i index projs rest capa hinner
      obtain ⟨σ', hrel', hpe⟩ :=
        ih (hrel.append (.field index))
      exact ⟨σ', hrel',
        .fieldVariants hu hlookup hP hpe⟩

/-- Loan heads exclude the ordinary mutable-spine constructors; pending
    reserved loans are handled separately because their currents may change. -/
private theorem loanId_notDescendable' {r : Value} {ℓ : LoanId}
    (h : r.loanId = some ℓ) :
    (∀ x, r ≠ .box x) ∧
    (∀ ℓ' α₀ α τ_p_0 τ_p current, r ≠ .mutBorrow ℓ' α₀ α τ_p_0 τ_p current) ∧
    (∀ value τ, r ≠ .bot value τ) ∧
    (∀ vs, r ≠ .tuple vs) ∧
    (∀ α value, r ≠ .fakeMutLoan α value) ∧
    (∀ T n? cons αs τs vs {ηs ζ φ}, r ≠ .adt T n? cons αs τs vs ηs ζ φ) := by
  rcases Value.loanId_eq_some_iff.mp h with
    ⟨vis, α₀, α, τ_f, τs, rfl⟩ | ⟨vis, A, α, τ_f, τs, rfl⟩ | ⟨vis, α, v, rfl⟩ |
    ⟨res, a₀, a, p, c, vis, b₀, b, f, ts, rfl⟩ | ⟨vis, A, b₀, b, f, ts, c, rfl⟩
  · simp
  · simp
  · simp
  · simp
  · simp

theorem reloc_out_loan {Ω Ω' : Env} {v w r : Value}
    {i : Nat} {Pi : PathElems} {τ_v : BC.Ty} {source : Path}
    {ℓ : LoanId}
    (hlook : Ω.lookup i = some w)
    (hreadV : MutRead w Pi v)
    (hwrite : EnvWrite Ω ⟨i, Pi⟩ (.bot none τ_v) Ω')
    (hid : r.loanId = some ℓ)
    (hread : EnvRead Ω source r) :
    ∃ target after, Relocated i Pi source target ∧
      EnvRead (Env.consAnon v Ω') target after ∧ after.loanId = some ℓ := by
  rcases Value.loanId_eq_some_iff.mp hid with
    ⟨vis, α₀, α, τ_f, τs, rfl⟩ | ⟨vis, A, α, τ_f, τs, rfl⟩ | ⟨vis, α, c, rfl⟩ |
    ⟨res, a₀, a, p, c, vis, b₀, b, f, ts, rfl⟩ | ⟨vis, A, b₀, b, f, ts, c, rfl⟩
  · obtain ⟨target, hrel, ht⟩ :=
      reloc_out_simple hlook hreadV hwrite (loanId_notDescendable' rfl) hread
    exact ⟨target, _, hrel, ht, rfl⟩
  · obtain ⟨target, hrel, ht⟩ :=
      reloc_out_simple hlook hreadV hwrite (loanId_notDescendable' rfl) hread
    exact ⟨target, _, hrel, ht, rfl⟩
  · obtain ⟨target, hrel, ht⟩ :=
      reloc_out_simple hlook hreadV hwrite (loanId_notDescendable' rfl) hread
    exact ⟨target, _, hrel, ht, rfl⟩
  · obtain ⟨target, current, hrel, ht⟩ := reloc_out_resLoan hlook hreadV hwrite hread
    exact ⟨target, _, hrel, ht, rfl⟩
  · obtain ⟨target, hrel, ht⟩ :=
      reloc_out_simple hlook hreadV hwrite (loanId_notDescendable' rfl) hread
    exact ⟨target, _, hrel, ht, rfl⟩

/-- Push a mutable-borrow read (ordinary or cyclic) forward into the relocated
    environment. An ordinary borrow may have to change its current value — the
    moved-out region may sit inside it — so only the identifier is preserved. -/
theorem reloc_out_borrow {Ω Ω' : Env} {v w r : Value}
    {i : Nat} {Pi : PathElems} {τ_v : BC.Ty} {source : Path}
    {ℓ : LoanId}
    (hlook : Ω.lookup i = some w)
    (hreadV : MutRead w Pi v)
    (hwrite : EnvWrite Ω ⟨i, Pi⟩ (.bot none τ_v) Ω')
    (hid : r.mutBorrowId = some ℓ)
    (hread : EnvRead Ω source r) :
    ∃ target r', Relocated i Pi source target ∧
      EnvRead (Env.consAnon v Ω') target r' ∧
      r'.mutBorrowId = some ℓ := by
  rcases Value.mutBorrowId_eq_some_iff.mp hid with
    ⟨α₀, α, τ_p_0, τ_p, w₀, rfl⟩ | ⟨A, β, _, τ_p, _, τ_c, w₀, rfl⟩ |
    ⟨res_b, a₀, a, p, ts, b₀, b, f₀, f, rfl⟩ | ⟨A, b₀, b, f₀, f, p, ts, rfl⟩ |
    ⟨a₀, β_c, q₀, q, c, w₀, rfl⟩
  · obtain ⟨target, current', hrel, htgt⟩ :=
      reloc_out_mutBorrow hlook hreadV hwrite hread
    exact ⟨target, _, hrel, htgt, rfl⟩
  · obtain ⟨target, hrel, htgt⟩ :=
      reloc_out_simple hlook hreadV hwrite (by simp) hread
    exact ⟨target, _, hrel, htgt, rfl⟩
  · obtain ⟨target, hrel, htgt⟩ :=
      reloc_out_simple hlook hreadV hwrite (by simp) hread
    exact ⟨target, _, hrel, htgt, rfl⟩
  · obtain ⟨target, hrel, htgt⟩ :=
      reloc_out_simple hlook hreadV hwrite
        ⟨by simp, by simp, by simp, by simp, by simp, by simp⟩ hread
    exact ⟨target, _, hrel, htgt, rfl⟩
  · obtain ⟨target, hrel, htgt⟩ :=
      reloc_out_simple hlook hreadV hwrite (by simp) hread
    exact ⟨target, _, hrel, htgt, rfl⟩

theorem wf_move_restore {Δ : TyVarCtx} {Γ : LftCtx} {Ω Ω' : Env}
    {w v : Value} {i : Nat} {Pi : PathElems}
    {τ_v τ_h : BC.Ty}
    (hwf : Env.WellFormedAndLive D Δ Γ (Env.consAnon v Ω'))
    (hlook : Ω.lookup i = some w)
    (hread_v : MutRead w Pi v)
    (hto : v.toBC = τ_v)
    (hshape : τ_h.shape = τ_v.shape)
    (hwr : EnvWrite Ω ⟨i, Pi⟩ (.bot none τ_h) Ω')
    (hnoBot : PathElem.bot ∉ Pi)
    (hpath : w.UnfoldedPath Pi) :
    Env.WellFormedAndLive D Δ Γ Ω := by
  obtain ⟨w', hwrite, hΩ'⟩ :
      ∃ w', Write w Pi (.bot none τ_h) w' ∧
        Ω' = Ω.update i w' := by
    cases hwr with
    | base hlook_w hwrite hΩ' =>
        obtain rfl : w = _ :=
          Option.some.inj (hlook.symm.trans hlook_w)
        exact ⟨_, hwrite, hΩ'⟩
  subst hΩ'
  have hhid : Γ.extend Ω.hidden [] = Γ.extend (Env.consAnon v (Ω.update i w')).hidden [] :=
    (BC.LftCtx.extend_nil_congr Γ (Env.mem_hidden_move hlook hread_v.toRead hwrite rfl)).symm
  have hW : Env.hctx Γ Ω = Env.hctx Γ (Env.consAnon v (Ω.update i w')) :=
    (id (Env.hctx_move Γ hlook hread_v.toRead hwrite (by simp [Value.folds]))).symm
  have hB : ∀ p ∈ (Env.consAnon v (Ω.update i w')).bindings,
      p.2.WellFormed D Δ (Env.hctx Γ Ω) ∅ := by
    rw [hW]
    exact hwf.bindingsWf
  have hL : ∀ p ∈ (Env.consAnon v (Ω.update i w')).bindings,
      p.2.AllValidLifetimes (Γ.extend Ω.hidden []) := by
    rw [hhid]
    exact fun r hr => Value.AllValidLifetimes.hctx_iff.mp (hwf.allLive r hr)
  have hwr' :
      EnvWrite Ω ⟨i, Pi⟩ (.bot none τ_h)
        (Ω.update i w') :=
    EnvWrite.base hlook hwrite rfl
  obtain ⟨b, hbmem⟩ :
      ∃ b, Ω.bindings[i]? = some (b, w) := by
    have h := hlook
    unfold Env.lookup at h
    rcases hb : Ω.bindings[i]? with _ | ⟨b, x⟩
    · rw [hb] at h
      simp at h
    · rw [hb] at h
      simp only [Option.map_some] at h
      injection h with hx
      subst hx
      exact ⟨b, rfl⟩
  obtain ⟨b', hbmem'⟩ :
      ∃ b', (Ω.update i w').bindings[i]? =
        some (b', w') := by
    have h : (Ω.update i w').lookup i = some w' :=
      Env.lookup_update_self hlook
    unfold Env.lookup at h
    rcases hb : (Ω.update i w').bindings[i]? with
      _ | ⟨b', x⟩
    · rw [hb] at h
      simp at h
    · rw [hb] at h
      simp only [Option.map_some] at h
      injection h with hx
      subst hx
      exact ⟨b', rfl⟩
  have hmem' :
      (b', w') ∈ (Ω.update i w').bindings :=
    List.mem_of_getElem? hbmem'
  have hwf_v : v.WellFormed D Δ (Env.hctx Γ Ω) ∅ :=
    hB
      (.anon, v)
      (by simp [Env.consAnon])
  have hal_v : v.AllValidLifetimes (Γ.extend Ω.hidden []) :=
    hL
      (.anon, v)
      (by simp [Env.consAnon])
  have hwf_w' : w'.WellFormed D Δ (Env.hctx Γ Ω) ∅ :=
    hB (b', w')
      (List.mem_cons_of_mem _ hmem')
  have hal_w' : w'.AllValidLifetimes (Γ.extend Ω.hidden []) :=
    hL (b', w')
      (List.mem_cons_of_mem _ hmem')
  have hreverse : Write w' Pi v w :=
    hwrite.replace hread_v.write_self
  have hreadBot :
      MutRead w' Pi (.bot none τ_h) :=
    hread_v.write_new hwrite
  have hvShape : v.toBC.shape = τ_h.shape :=
    (congrArg BC.Ty.shape hto).trans
      hshape.symm
  have hwf_w : w.WellFormed D Δ (Env.hctx Γ Ω) ∅ :=
    Value.WellFormed.write_pres hwf_w' hreverse
      hreadBot hwf_v
      (by simpa [Value.toBC, BC.Ty.shape] using hvShape)
      hnoBot (Value.UnfoldedPath.write hwrite hpath) hwf.declsWf
  have hal_w : w.AllValidLifetimes (Γ.extend Ω.hidden []) :=
    Value.AllValidLifetimes.write hal_w' hreverse hal_v
  have hbindingsWf :
      ∀ q ∈ Ω.bindings, q.2.WellFormed D Δ (Env.hctx Γ Ω) ∅ :=
    update_forall_restore (P := fun x => x.WellFormed D Δ (Env.hctx Γ Ω) ∅) hbmem
      (fun q hq =>
        hB q
          (List.mem_cons_of_mem _ hq))
      hwf_w
  have hallLive :
      ∀ q ∈ Ω.bindings, q.2.AllValidLifetimes (Γ.extend Ω.hidden []) :=
    update_forall_restore hbmem
      (fun q hq =>
        hL q
          (List.mem_cons_of_mem _ hq))
      hal_w
  have hhid := hhid
  refine {
    declsWf := hwf.declsWf
    tyVarsWf := hwf.tyVarsWf
    bindingsWf := hbindingsWf
    mlToMbH := ?_
    mbToMlH := ?_
    cmlToCmbH := ?_
    cmbToCmlH := ?_
    rlToRbH := by
      rw [hW]
      intro π res vis k a₀ b₀ b a p f ts c hr
      obtain ⟨π', c', hπ, hr'⟩ := reloc_out_resLoan hlook hread_v hwr' hr
      obtain ⟨ρ', res_b, ab, bb, pb, fb₀, fb, tsb, hb', hp, hf⟩ := hwf.rlToRbH hr'
      obtain ⟨ρ, hρ, hb⟩ := reloc_in_simple hlook hread_v hwrite (by simp) hb'
      exact ⟨ρ, res_b, ab, bb, pb, fb₀, fb, tsb, hb, hp, hf⟩
    rbToRlH := by
      rw [hW]
      intro π res_b k a₀ a b₀ b p f₀ f ts hr
      obtain ⟨π', hπ, hr'⟩ := reloc_out_simple hlook hread_v hwr' (by simp) hr
      obtain ⟨ρ', res, vis, al, bl, pl, fl, tsl, c, hl', hp, hf⟩ := hwf.rbToRlH hr'
      obtain ⟨ρ, c', hρ, hl⟩ := reloc_in_resLoan hlook hread_v hwrite hl'
      exact ⟨ρ, res, vis, al, bl, pl, fl, tsl, c', hl, hp, hf⟩
    crlToCrbH := by
      rw [hW]
      intro π vis k A b₀ b f ts c hr
      obtain ⟨π', hπ, hr'⟩ := reloc_out_simple hlook hread_v hwr' (by simp) hr
      obtain ⟨ρ', bb, fb₀, fb, p, tsb, hb', ht, hf⟩ := hwf.crlToCrbH hr'
      obtain ⟨ρ, hρ, hb⟩ := reloc_in_simple hlook hread_v hwrite (by simp) hb'
      exact ⟨ρ, bb, fb₀, fb, p, tsb, hb, ht, hf⟩
    crbToCrlH := by
      rw [hW]
      intro π k A b₀ b f₀ f p ts hr
      obtain ⟨π', hπ, hr'⟩ := reloc_out_simple hlook hread_v hwr' (by simp) hr
      obtain ⟨ρ', vis, bl, fl, tsl, c, hl', ht, hf⟩ := hwf.crbToCrlH hr'
      obtain ⟨ρ, hρ, hl⟩ := reloc_in_simple hlook hread_v hwrite (by simp) hl'
      exact ⟨ρ, vis, bl, fl, tsl, c, hl, ht, hf⟩
    loanUnique := ?_
    borrowUnique := ?_
    sbToSlH := ?_
    allLive := (fun r hr => Value.AllValidLifetimes.hctx_iff.mpr (hallLive r hr))
    symbolicAgreement := fun hr hr' => by
      obtain ⟨π, hc, hs⟩ := reloc_out_simple hlook hread_v hwr' (by simp) hr
      obtain ⟨π', hc', hs'⟩ := reloc_out_simple hlook hread_v hwr' (by simp) hr'
      exact hwf.symbolicAgreement hs hs'
    symbolicConditionalAgreement := fun hr hr' => by
      obtain ⟨π, hc, hs⟩ := reloc_out_simple hlook hread_v hwr' (by simp) hr
      obtain ⟨π', hc', hs'⟩ := reloc_out_simple hlook hread_v hwr' (by simp) hr'
      exact hwf.symbolicConditionalAgreement hs hs'
    conditionalAgreement := fun hr hr' => by
      obtain ⟨π, hc, hs⟩ := reloc_out_simple hlook hread_v hwr' (by simp) hr
      obtain ⟨π', hc', hs'⟩ := reloc_out_simple hlook hread_v hwr' (by simp) hr'
      exact hwf.conditionalAgreement hs hs'
  }
  · rw [hW]
    intro π_l vis ℓ α_l₀ α_l τ_f τs hloan
    obtain ⟨π_l', hrel_l, hloan'⟩ :=
      reloc_out_simple hlook hread_v hwr'
        ⟨by simp, by simp, by simp, by simp, by simp⟩ hloan
    obtain ⟨π_b', α_b₀, α_b, τ_p_0, τ_p, v'_cur,
        hborrow', hrelated⟩ :=
      hwf.mlToMbH hloan'
    rcases hborrow' with hborrow' | ⟨τ_c, hborrow'⟩
    · obtain ⟨π_b, v_cur, hrel_b, hborrow⟩ :=
        reloc_in_mutBorrow hlook hread_v hwrite
          hborrow'
      exact ⟨π_b, α_b₀, α_b, τ_p_0, τ_p, v_cur,
        Or.inl hborrow, hrelated⟩
    · obtain ⟨π_b, hrel_b, hborrow⟩ :=
        reloc_in_simple hlook hread_v hwrite (by simp) hborrow'
      exact ⟨π_b, α_b₀, α_b, τ_p_0, τ_p, v'_cur,
        Or.inr ⟨τ_c, hborrow⟩, hrelated⟩
  · rw [hW]
    intro π_b ℓ α_b₀ α_b τ_p_0 τ_p v_cur hborrow
    obtain ⟨π_b', v'_cur, hrel_b, hborrow'⟩ :=
      reloc_out_mutBorrow hlook hread_v hwr'
        hborrow
    obtain ⟨π_l', vis_l, α_l₀, α_l, τ_f, τs,
        hloan', hrelated⟩ :=
      hwf.mbToMlH hborrow'
    obtain ⟨π_l, hrel_l, hloan⟩ :=
      reloc_in_simple hlook hread_v hwrite
        ⟨by simp, by simp, by simp, by simp, by simp⟩ hloan'
    exact ⟨π_l, vis_l, α_l₀, α_l, τ_f, τs,
      hloan, hrelated⟩
  · rw [hW]
    intro π_l vis ℓ Α_c α τ_f τs hloan
    obtain ⟨π_l', hrel_l, hloan'⟩ :=
      reloc_out_simple hlook hread_v hwr'
        ⟨by simp, by simp, by simp, by simp, by simp, by simp⟩ hloan
    obtain ⟨π_b', β, τ_p_0, τ_p, τ_c_0, τ_c, v_c, hborrow', htype⟩ :=
      hwf.cmlToCmbH hloan'
    obtain ⟨π_b, hrel_b, hborrow⟩ :=
      reloc_in_simple hlook hread_v hwrite
        ⟨by simp, by simp, by simp, by simp, by simp, by simp⟩ hborrow'
    exact ⟨π_b, β, τ_p_0, τ_p, τ_c_0, τ_c, v_c, hborrow, htype⟩
  · rw [hW]
    intro π_b ℓ Α_c β τ_p_0 τ_p τ_c_0 τ_c v_c hborrow
    obtain ⟨π_b', hrel_b, hborrow'⟩ :=
      reloc_out_simple hlook hread_v hwr'
        ⟨by simp, by simp, by simp, by simp, by simp, by simp⟩ hborrow
    obtain ⟨π_l', vis, α, τ_f, τs, hloan', htype⟩ :=
      hwf.cmbToCmlH hborrow'
    obtain ⟨π_l, hrel_l, hloan⟩ :=
      reloc_in_simple hlook hread_v hwrite
        ⟨by simp, by simp, by simp, by simp, by simp, by simp⟩ hloan'
    exact ⟨π_l, vis, α, τ_f, τs, hloan, htype⟩
  · intro π₀ π₁ ℓ r₀ r₁ hread₀ hread₁ hid₀ hid₁
    obtain ⟨ρ₀, r'₀, hrel₀, htarget₀, hid'₀⟩ :=
      reloc_out_loan hlook hread_v hwr' hid₀ hread₀
    obtain ⟨ρ₁, r'₁, hrel₁, htarget₁, hid'₁⟩ :=
      reloc_out_loan hlook hread_v hwr' hid₁ hread₁
    have heq := hwf.loanUnique htarget₀ htarget₁ hid'₀ hid'₁
    subst ρ₁
    exact (hrel₀.source_inj hrel₁).symm
  · intro π₀ π₁ ℓ r₀ r₁ hread₀ hread₁ hid₀ hid₁
    obtain ⟨ρ₀, r'₀, hrel₀, htarget₀, hid'₀⟩ :=
      reloc_out_borrow hlook hread_v hwr' hid₀ hread₀
    obtain ⟨ρ₁, r'₁, hrel₁, htarget₁, hid'₁⟩ :=
      reloc_out_borrow hlook hread_v hwr' hid₁ hread₁
    have heq := hwf.borrowUnique htarget₀ htarget₁ hid'₀ hid'₁
    subst ρ₁
    exact (hrel₀.source_inj hrel₁).symm
  · rw [hW]
    intro π_b ℓ α₀ τ₀ α τ hborrow
    obtain ⟨π_b', hrel_b, hborrow'⟩ :=
      reloc_out_simple hlook hread_v hwr'
        ⟨by simp, by simp, by simp, by simp, by simp⟩ hborrow
    obtain ⟨π_l', vis, β, v_l, hloan', hle, hshared⟩ :=
      hwf.sbToSlH hborrow'
    obtain ⟨π_l, -, hloan⟩ :=
      reloc_in_simple hlook hread_v hwrite
        ⟨by simp, by simp, by simp, by simp, by simp⟩ hloan'
    exact ⟨π_l, vis, β, v_l, hloan, hle, hshared⟩

@[simp] theorem Env.toBC_pushAnon
    (Ω : Env) (v : Value) :
    (Ω.pushAnon v).toBC = Ω.toBC := by
  rfl

theorem EnvWrite.consAnonList {Ω Ω' : Env}
    {held : List Value} {i : Nat}
    {Pi : PathElems} {v : Value}
    (h : EnvWrite Ω ⟨i, Pi⟩ v Ω') :
    EnvWrite (Env.consAnonList held Ω)
      ⟨held.length + i, Pi⟩ v
      (Env.consAnonList held Ω') := by
  cases h with
  | base hlook hwrite hΩ =>
      subst hΩ
      exact EnvWrite.base
        ((lookup_consAnonList held Ω i).trans hlook)
        hwrite
        (update_consAnonList held Ω i _).symm

end BorrowCheck.LLBCA

end
