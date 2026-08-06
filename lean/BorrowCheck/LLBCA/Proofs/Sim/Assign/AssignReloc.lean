import BorrowCheck.LLBCA.Proofs.Sim.Rvalue

namespace BorrowCheck.LLBCA

open BorrowCheck.BC (LftCtx Path PathElem PathElems)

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

theorem headSwapCorr_prefix {source₀ target₀ source₁ target₁ : Path}
    (h₀ : HeadSwapCorr source₀ target₀)
    (h₁ : HeadSwapCorr source₁ target₁)
    (hprefix : BC.Path.IsPrefix source₀ source₁) :
    BC.Path.IsPrefix target₀ target₁ := by
  grind [HeadSwapCorr, BC.Path.IsPrefix]

theorem headSwapCorr_disjoint
    {source₀ target₀ source₁ target₁ : Path}
    (h₀ : HeadSwapCorr source₀ target₀)
    (h₁ : HeadSwapCorr source₁ target₁)
    (hdisjoint : BC.Path.Disjoint source₀ source₁) :
    BC.Path.Disjoint target₀ target₁ := by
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

theorem PlaceEval.swap_heads {Γ : LftCtx}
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
  | derefMutBorrowDerefCapa hv hP hk hle hinner ih =>
      obtain ⟨targetOut, hcorrOut, hpe⟩ :=
        ih (hcorr.append .deref)
      exact ⟨targetOut, hcorrOut,
        .derefMutBorrowDerefCapa hv hP hk hle hpe⟩
  | derefShrBorrow hv hloan hP hallow hinner ih =>
      obtain ⟨targetLoan, hcorrLoan, hloan'⟩ :=
        envRead_swap_heads hloan
      obtain ⟨targetOut, hcorrOut, hpe⟩ :=
        ih (hcorrLoan.append .loan)
      exact ⟨targetOut, hcorrOut,
        .derefShrBorrow hv hloan' hP hallow hpe⟩
  | enterDeadMutBorrow hv hallow hinner ih =>
      obtain ⟨targetOut, hcorrOut, hpe⟩ :=
        ih (hcorr.append .bot)
      exact ⟨targetOut, hcorrOut,
        .enterDeadMutBorrow hv hallow hpe⟩
  | enterDeadShrBorrow hv hallow hinner ih =>
      obtain ⟨targetOut, hcorrOut, hpe⟩ :=
        ih (hcorr.append .bot)
      exact ⟨targetOut, hcorrOut,
        .enterDeadShrBorrow hv hallow hpe⟩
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
  | enterVirtualBottom hv hinner ih =>
      obtain ⟨targetOut, hcorrOut, hpe⟩ :=
        ih (hcorr.append .bot)
      exact ⟨targetOut, hcorrOut,
        .enterVirtualBottom hv hpe⟩
  | fieldFst hv hP hinner ih =>
      obtain ⟨targetOut, hcorrOut, hpe⟩ :=
        ih (hcorr.append .fst)
      exact ⟨targetOut, hcorrOut,
        .fieldFst hv hP hpe⟩
  | fieldSnd hv hP hinner ih =>
      obtain ⟨targetOut, hcorrOut, hpe⟩ :=
        ih (hcorr.append .snd)
      exact ⟨targetOut, hcorrOut,
        .fieldSnd hv hP hpe⟩

theorem Env.WellFormedAndLive.swap_heads
    {Γ : LftCtx} {a b : Value} {Ω : Env}
    (hwf :
      Env.WellFormedAndLive Γ
        (Env.consAnon a (Env.consAnon b Ω))) :
    Env.WellFormedAndLive Γ
      (Env.consAnon b (Env.consAnon a Ω)) := by
  refine {
    lftWf := hwf.lftWf
    bindingsWf := ?_
    mlToMb := ?_
    mbToMl := ?_
    mlUnique := ?_
    mbUnique := ?_
    slUnique := ?_
    sbToSl := ?_
    allLive := ?_
  }
  · intro entry hmem
    simp only [Env.consAnon, List.mem_cons] at hmem ⊢
    rcases hmem with rfl | rfl | hmem
    · exact hwf.bindingsWf _ (by simp [Env.consAnon])
    · exact hwf.bindingsWf _ (by simp [Env.consAnon])
    · exact hwf.bindingsWf entry
        (by simp [Env.consAnon, hmem])
  · intro π_l ℓ α_l₀ α_l τ_f τs hloan
    obtain ⟨source_l, hcorr_l, hloanSource⟩ :=
      envRead_swap_heads hloan
    obtain ⟨source_b, α_b₀, α_b, τ_p, current,
        hborrowSource, hdisjoint, hrelated⟩ :=
      hwf.mlToMb hloanSource
    obtain ⟨π_b, hcorr_b, hborrow⟩ :=
      envRead_swap_heads hborrowSource
    exact ⟨π_b, α_b₀, α_b, τ_p, current,
      hborrow,
      headSwapCorr_disjoint
        hcorr_l.symm hcorr_b hdisjoint,
      hrelated⟩
  · intro π_b ℓ α_b₀ α_b τ_p current hborrow
    obtain ⟨source_b, hcorr_b, hborrowSource⟩ :=
      envRead_swap_heads hborrow
    obtain ⟨source_l, α_l₀, α_l, τ_f, τs,
        hloanSource, hdisjoint, hrelated⟩ :=
      hwf.mbToMl hborrowSource
    obtain ⟨π_l, hcorr_l, hloan⟩ :=
      envRead_swap_heads hloanSource
    exact ⟨π_l, α_l₀, α_l, τ_f, τs,
      hloan,
      headSwapCorr_disjoint
        hcorr_l hcorr_b.symm hdisjoint,
      hrelated⟩
  · intro π₀ π₁ ℓ α₀ α α'₀ α' τ_f τ'_f
      τs τs' hread₀ hread₁
    obtain ⟨source₀, hcorr₀, hsource₀⟩ :=
      envRead_swap_heads hread₀
    obtain ⟨source₁, hcorr₁, hsource₁⟩ :=
      envRead_swap_heads hread₁
    have heq := hwf.mlUnique hsource₀ hsource₁
    subst source₁
    exact (headSwapCorr_inj
      hcorr₀.symm hcorr₁.symm).symm
  · intro π₀ π₁ ℓ α₀ α'₀ α α' τ_p τ'_p
      current current' hread₀ hread₁
    obtain ⟨source₀, hcorr₀, hsource₀⟩ :=
      envRead_swap_heads hread₀
    obtain ⟨source₁, hcorr₁, hsource₁⟩ :=
      envRead_swap_heads hread₁
    have heq := hwf.mbUnique hsource₀ hsource₁
    subst source₁
    exact (headSwapCorr_inj
      hcorr₀.symm hcorr₁.symm).symm
  · intro π₀ π₁ ℓ α α' value value' hread₀ hread₁
    obtain ⟨source₀, hcorr₀, hsource₀⟩ :=
      envRead_swap_heads hread₀
    obtain ⟨source₁, hcorr₁, hsource₁⟩ :=
      envRead_swap_heads hread₁
    have heq := hwf.slUnique hsource₀ hsource₁
    subst source₁
    exact (headSwapCorr_inj
      hcorr₀.symm hcorr₁.symm).symm
  · intro π_b ℓ P α₀ τ₀ α τ hborrow
    obtain ⟨source_b, hcorr_b, hborrowSource⟩ :=
      envRead_swap_heads hborrow
    obtain ⟨source_l, sourceOut, β, v_l, value,
        hloanSource, hdisjoint, hle, hpe, hshared⟩ :=
      hwf.sbToSl hborrowSource
    obtain ⟨π_l, hcorr_l, hloan⟩ :=
      envRead_swap_heads hloanSource
    obtain ⟨π', hcorrOut, hpe'⟩ :=
      hpe.swap_heads (hcorr_l.append .loan)
    exact ⟨π_l, π', β, v_l, value, hloan,
      headSwapCorr_disjoint
        hcorr_l hcorr_b.symm hdisjoint,
      hle, hpe', hshared⟩
  · intro entry hmem
    simp only [Env.consAnon, List.mem_cons] at hmem ⊢
    rcases hmem with rfl | rfl | hmem
    · exact hwf.allLive _ (by simp [Env.consAnon])
    · exact hwf.allLive _ (by simp [Env.consAnon])
    · exact hwf.allLive entry
        (by simp [Env.consAnon, hmem])

theorem EnvRead.consAnon_to_pushAnon
    {Ω : Env} {τ : BC.Value} {v r : Value} {π : Path}
    (hread : EnvRead (Env.consAnon v Ω) π r) :
    EnvRead (Ω.pushAnon τ v) π r := by
  cases hread with
  | base hlook hinner =>
      exact EnvRead.base (by
        obtain ⟨i, Q⟩ := π
        cases i with
        | zero => exact hlook
        | succ i => exact hlook) hinner

theorem EnvRead.pushAnon_to_consAnon
    {Ω : Env} {τ : BC.Value} {v r : Value} {π : Path}
    (hread : EnvRead (Ω.pushAnon τ v) π r) :
    EnvRead (Env.consAnon v Ω) π r := by
  cases hread with
  | base hlook hinner =>
      exact EnvRead.base (by
        obtain ⟨i, Q⟩ := π
        cases i with
        | zero => exact hlook
        | succ i => exact hlook) hinner

theorem PlaceEval.consAnon_to_pushAnon
    {Γ : LftCtx} {Ω : Env} {τ : BC.Value}
    {head v out : Value} {π π' : Path}
    {P : Projs} {capa : Capa}
    (hpe :
      PlaceEval Γ (Env.consAnon head Ω)
        π v P capa out π') :
    PlaceEval Γ (Ω.pushAnon τ head)
      π v P capa out π' := by
  induction hpe with
  | base hP hv => exact .base hP hv
  | derefBox hv hP hinner ih => exact .derefBox hv hP ih
  | derefMutBorrow hv hP hallow hinner ih =>
      exact .derefMutBorrow hv hP hallow ih
  | derefMutBorrowDerefCapa hv hP hk hle hinner ih =>
      exact .derefMutBorrowDerefCapa hv hP hk hle ih
  | derefShrBorrow hv hloan hP hallow hinner ih =>
      exact .derefShrBorrow hv
        hloan.consAnon_to_pushAnon hP hallow ih
  | enterDeadMutBorrow hv hallow hinner ih =>
      exact .enterDeadMutBorrow hv hallow ih
  | enterDeadShrBorrow hv hallow hinner ih =>
      exact .enterDeadShrBorrow hv hallow ih
  | enterSharedLoan hv hk hinner ih =>
      exact .enterSharedLoan hv hk ih
  | enterVirtualMutLoan hv hallow hinner ih =>
      exact .enterVirtualMutLoan hv hallow ih
  | enterFakeMutLoan hv hinner ih =>
      exact .enterFakeMutLoan hv ih
  | enterVirtualBottom hv hinner ih =>
      exact .enterVirtualBottom hv ih
  | fieldFst hv hP hinner ih => exact .fieldFst hv hP ih
  | fieldSnd hv hP hinner ih => exact .fieldSnd hv hP ih

theorem Env.WellFormedAndLive.pushAnon_of_consAnon
    {Γ : LftCtx} {Ω : Env} {τ : BC.Value} {v : Value}
    (hwf :
      Env.WellFormedAndLive Γ (Env.consAnon v Ω)) :
    Env.WellFormedAndLive Γ (Ω.pushAnon τ v) := by
  refine {
    lftWf := hwf.lftWf
    bindingsWf := ?_
    mlToMb := ?_
    mbToMl := ?_
    mlUnique := ?_
    mbUnique := ?_
    slUnique := ?_
    sbToSl := ?_
    allLive := ?_
  }
  · intro entry hmem
    simp only [Env.pushAnon, List.mem_cons] at hmem
    rcases hmem with rfl | hmem
    · exact hwf.bindingsWf
        (⟨.anon, .bot (.lit .bool)⟩, v)
        (by simp [Env.consAnon])
    · exact hwf.bindingsWf entry
        (by simp [Env.consAnon, hmem])
  · intro π_l ℓ α_l₀ α_l τ_f τs hloan
    obtain ⟨π_b, α_b₀, α_b, τ_p, current,
        hborrow, hdisjoint, hrelated⟩ :=
      hwf.mlToMb hloan.pushAnon_to_consAnon
    exact ⟨π_b, α_b₀, α_b, τ_p, current,
      hborrow.consAnon_to_pushAnon,
      hdisjoint, hrelated⟩
  · intro π_b ℓ α_b₀ α_b τ_p current hborrow
    obtain ⟨π_l, α_l₀, α_l, τ_f, τs,
        hloan, hdisjoint, hrelated⟩ :=
      hwf.mbToMl hborrow.pushAnon_to_consAnon
    exact ⟨π_l, α_l₀, α_l, τ_f, τs,
      hloan.consAnon_to_pushAnon,
      hdisjoint, hrelated⟩
  · intro π₀ π₁ ℓ α₀ α α'₀ α' τ_f τ'_f
      τs τs' hread₀ hread₁
    exact hwf.mlUnique
      hread₀.pushAnon_to_consAnon
      hread₁.pushAnon_to_consAnon
  · intro π₀ π₁ ℓ α₀ α'₀ α α' τ_p τ'_p
      current current' hread₀ hread₁
    exact hwf.mbUnique
      hread₀.pushAnon_to_consAnon
      hread₁.pushAnon_to_consAnon
  · intro π₀ π₁ ℓ α α' value value' hread₀ hread₁
    exact hwf.slUnique
      hread₀.pushAnon_to_consAnon
      hread₁.pushAnon_to_consAnon
  · intro π_b ℓ P α₀ τ₀ α τ_b hborrow
    obtain ⟨π_l, π', β, v_l, out, hloan,
        hdisjoint, hle, hpe, hshared⟩ :=
      hwf.sbToSl hborrow.pushAnon_to_consAnon
    exact ⟨π_l, π', β, v_l, out,
      hloan.consAnon_to_pushAnon,
      hdisjoint, hle,
      hpe.consAnon_to_pushAnon, hshared⟩
  · intro entry hmem
    simp only [Env.pushAnon, List.mem_cons] at hmem
    rcases hmem with rfl | hmem
    · exact hwf.allLive
        (⟨.anon, .bot (.lit .bool)⟩, v)
        (by simp [Env.consAnon])
    · exact hwf.allLive entry
        (by simp [Env.consAnon, hmem])

theorem Env.AnonDroppable.pushAnon
    {Γ : LftCtx} {Ω : Env} {τ : BC.Value} {v : Value}
    (hdrop : Env.AnonDroppable Γ Ω)
    (hv : Forgettable Γ none false v) :
    Env.AnonDroppable Γ (Ω.pushAnon τ v) := by
  intro b value hmem hAnon
  simp only [Env.pushAnon, List.mem_cons] at hmem
  rcases hmem with hhead | htail
  · injection hhead with hb hvalue
    subst b
    subst value
    exact hv
  · exact hdrop htail hAnon

inductive Value.AssignmentSafe : Value → Prop where
  | lit : AssignmentSafe (.lit lv)
  | pair : AssignmentSafe v₁ → AssignmentSafe v₂ →
      AssignmentSafe (.pair v₁ v₂)
  | mutBorrow : AssignmentSafe (.mutBorrow ℓ α₀ α τ_p v)
  | deadMutBorrowNone :
      AssignmentSafe (.deadMutBorrow α τ_p τ_c none)
  | deadMutBorrowSome : AssignmentSafe v →
      AssignmentSafe (.deadMutBorrow α τ_p τ_c (some v))
  | fakeMutLoan : AssignmentSafe v → AssignmentSafe (.fakeMutLoan α v)
  | shrLoan : AssignmentSafe v → AssignmentSafe (.shrLoan ℓ α v)
  | shrBorrow : AssignmentSafe (.shrBorrow ℓ P α₀ τ₀ α τ)
  | deadShrBorrowNone : AssignmentSafe (.deadShrBorrow α τ none)
  | deadShrBorrowSome : AssignmentSafe v →
      AssignmentSafe (.deadShrBorrow α τ (some v))
  | box : AssignmentSafe (.box v)
  | botNone : AssignmentSafe (.bot none τ)
  | botSome : AssignmentSafe v → AssignmentSafe (.bot (some v) τ)

theorem Value.assignmentSafe_of_forgettable
    {Γ : LftCtx} {α : Option Lifetime} {v : Value}
    (hΓ : LftCtxWellFormed Γ)
    (hwf : v.WellFormed Γ)
    (hforget : Forgettable Γ α false v)
    (hal : Value.AllLive Γ v) :
    v.AssignmentSafe := by
  cases hforget with
  | lit hv =>
      subst hv
      exact .lit
  | pair hv hforget₁ hforget₂ =>
      subst hv
      exact .pair
        (Value.assignmentSafe_of_forgettable
          hΓ hwf.1 hforget₁ hal.1)
        (Value.assignmentSafe_of_forgettable
          hΓ hwf.2 hforget₂ hal.2)
  | mutBorrow hv _ _ _ =>
      subst hv
      exact .mutBorrow
  | deadMutBorrow hv _ =>
      rename_i β τ_p τ_c v_inner
      subst hv
      cases τ_c with
      | none =>
          exact .deadMutBorrowNone
      | some v =>
          exact .deadMutBorrowSome
            (Value.assignmentSafe_of_forgettable
              hΓ hwf.2.2.2.2 hwf.2.2.2.1 hal.2.2.2)
  | mutLoan hv hforgetBC =>
      subst hv
      cases hforgetBC with
      | mutLoan he _ hallow =>
          injection he
          subst_vars
          rcases hallow with hfalse | hdead
          · simp at hfalse
          · exact (hΓ.not_live_of_dead hdead hal.2.1).elim
      | _ => simp_all
  | virtualMutLoan hv hforgetBC _ =>
      subst hv
      cases hforgetBC with
      | mutLoan he _ hallow =>
          injection he
          subst_vars
          rcases hallow with hfalse | hdead
          · simp at hfalse
          · exact (hΓ.not_live_of_dead hdead hal.2.1).elim
      | _ => simp_all
  | fakeMutLoan hv _ hforget =>
      subst hv
      exact .fakeMutLoan
        (Value.assignmentSafe_of_forgettable
          hΓ hwf hforget hal.2)
  | shrLoan hv _ hforget =>
      subst hv
      exact .shrLoan
        (Value.assignmentSafe_of_forgettable
          hΓ hwf hforget hal.2)
  | shrBorrow hv =>
      subst hv
      exact .shrBorrow
  | deadShrBorrow hv =>
      rename_i β τ v_inner
      subst hv
      cases v_inner with
      | none =>
          exact .deadShrBorrowNone
      | some v =>
          exact .deadShrBorrowSome
            (Value.assignmentSafe_of_forgettable
              hΓ hwf.2.2.2 hwf.2.2.1 hal.2.2)
  | box hv _ =>
      subst hv
      exact .box
  | bot hv =>
      rename_i v_inner τ
      subst hv
      cases v_inner with
      | none =>
          exact .botNone
      | some v =>
          exact .botSome
            (Value.assignmentSafe_of_forgettable
              hΓ hwf.2.2 hwf.1 hal)
termination_by sizeOf v

theorem Value.assignmentSafe_of_wellFormed {Γ : LftCtx} {v : Value}
    (hΓ : LftCtxWellFormed Γ)
    (hwf : v.WellFormed Γ)
    (hal : Value.AllLive Γ v)
    (hmove : v.isMoveable = true) :
    v.AssignmentSafe := by
  cases v with
  | lit =>
      exact .lit
  | pair v₁ v₂ =>
      simp only [Value.WellFormed, Value.AllLive, Value.isMoveable,
        Bool.and_eq_true] at hwf hal hmove
      exact .pair
        (Value.assignmentSafe_of_wellFormed hΓ hwf.1 hal.1 hmove.1)
        (Value.assignmentSafe_of_wellFormed hΓ hwf.2 hal.2 hmove.2)
  | mutLoan =>
      simp at hmove
  | mutBorrow =>
      exact .mutBorrow
  | deadMutBorrow =>
      rename_i v_inner
      cases v_inner with
      | none =>
          exact .deadMutBorrowNone
      | some v =>
          exact .deadMutBorrowSome
            (Value.assignmentSafe_of_forgettable
              hΓ hwf.2.2.2.2 hwf.2.2.2.1 hal.2.2.2)
  | virtualMutLoan =>
      simp at hmove
  | fakeMutLoan =>
      simp at hmove
  | shrLoan =>
      simp at hmove
  | shrBorrow =>
      exact .shrBorrow
  | deadShrBorrow =>
      rename_i v_inner
      cases v_inner with
      | none =>
          exact .deadShrBorrowNone
      | some v =>
          exact .deadShrBorrowSome
            (Value.assignmentSafe_of_forgettable
              hΓ hwf.2.2.2 hwf.2.2.1 hal.2.2)
  | box =>
      exact .box
  | bot v_inner τ =>
      cases v_inner with
      | none =>
          exact .botNone
      | some v =>
          exact .botSome
            (Value.assignmentSafe_of_forgettable
              hΓ hwf.2.2 hwf.1 hal)
termination_by sizeOf v

theorem CompatType.toBC_shape {v : Value} {τ : BC.Value}
    (h : CompatType v τ) :
    v.toBC.shape = τ.shape := by
  obtain ⟨τ_v, hto, hcompat⟩ := h
  exact congrArg BC.Value.shape hto.toBC_eq |>.trans hcompat.toShape

theorem HasType.toBC_shape {Γ : LftCtx} {v : Value} {τ : BC.Value}
    (h : HasType Γ v τ) :
    v.toBC.shape = τ.shape := by
  obtain ⟨τ_v, hto, hsub⟩ := h
  exact congrArg BC.Value.shape hto.toBC_eq |>.trans
    hsub.toCompat.toShape

theorem subtypeSequence.latestFuture_shape {Γ : LftCtx}
    {τ_f : BC.Value} {τs : List BC.Value}
    (h : subtypeSequence Γ τ_f τs) :
    (latestFuture τ_f τs).shape = τ_f.shape := by
  induction τs generalizing τ_f with
  | nil =>
      rfl
  | cons τ τs ih =>
      exact (ih h.2).trans h.1.toCompat.toShape.symm

theorem Read.toBC_shape_size_le {Γ : LftCtx}
    {v r : Value} {P : BC.PathElems}
    (h : Read v P r) (hwf : v.WellFormed Γ) :
    sizeOf r.toBC.shape ≤ sizeOf v.toBC.shape := by
  induction h with
  | base _ hv =>
      subst hv
      exact Nat.le_refl _
  | derefBox hv _ _ ih =>
      subst hv
      have hle := ih hwf
      simp [Value.toBC, BC.Value.shape] at hle ⊢
      omega
  | derefMutBorrow hv _ _ ih =>
      subst hv
      have hle := ih hwf.2.2
      simp [Value.toBC, BC.Value.shape] at hle ⊢
      omega
  | deadMutBorrow hv _ _ ih =>
      subst hv
      have hle := ih hwf.2.2.2.2
      have hshape := CompatType.toBC_shape hwf.2.2.1
      rw [hshape] at hle
      simpa [Value.toBC, BC.Value.shape] using hle
  | deadShrBorrow hv _ _ ih =>
      subst hv
      have hle := ih hwf.2.2.2
      have hshape := CompatType.toBC_shape hwf.2.1
      rw [hshape] at hle
      simpa [Value.toBC, BC.Value.shape] using hle
  | virtualMutLoan hv _ _ ih =>
      subst hv
      have hle := ih hwf.1
      have hinnerShape := HasType.toBC_shape hwf.2.2.1
      have hfutureShape :=
        subtypeSequence.latestFuture_shape hwf.2.2.2.1
      rw [hinnerShape, ← hfutureShape] at hle
      simpa [Value.toBC, BC.Value.shape] using hle
  | fakeMutLoan hv _ _ ih =>
      subst hv
      have hle := ih hwf
      simpa [Value.toBC, BC.Value.shape] using hle
  | bot hv _ _ ih =>
      subst hv
      have hle := ih hwf.2.2
      have hshape := CompatType.toBC_shape hwf.2.1
      rw [hshape] at hle
      simpa [Value.toBC, BC.Value.shape] using hle
  | shrLoan hv _ _ ih =>
      subst hv
      have hle := ih hwf
      simpa [Value.toBC, BC.Value.shape] using hle
  | fieldFst hv _ _ ih =>
      subst hv
      have hle := ih hwf.1
      simp [Value.toBC, BC.Value.shape] at hle ⊢
      omega
  | fieldSnd hv _ _ ih =>
      subst hv
      have hle := ih hwf.2
      simp [Value.toBC, BC.Value.shape] at hle ⊢
      omega

theorem Value.AssignmentSafe.mutLoan_shape_lt {Γ : LftCtx}
    {v : Value} {Q : BC.PathElems} {ℓ : LoanId}
    {α₀ α : Lifetime} {τ_f : BC.Value} {τs : List BC.Value}
    (hsafe : v.AssignmentSafe)
    (hread : Read v Q (.mutLoan ℓ α₀ α τ_f τs))
    (hwf : v.WellFormed Γ) :
    sizeOf (latestFuture τ_f τs).shape <
      sizeOf v.toBC.shape := by
  induction hsafe generalizing Q with
  | lit =>
      cases hread with
      | base _ hv => simp_all
      | _ => simp_all
  | pair _ _ =>
      cases hread with
      | fieldFst hv _ hinner =>
          injection hv
          subst_vars
          have hle := hinner.toBC_shape_size_le hwf.1
          simp [Value.toBC, BC.Value.shape] at hle ⊢
          omega
      | fieldSnd hv _ hinner =>
          injection hv
          subst_vars
          have hle := hinner.toBC_shape_size_le hwf.2
          simp [Value.toBC, BC.Value.shape] at hle ⊢
          omega
      | _ => simp_all
  | mutBorrow =>
      cases hread with
      | derefMutBorrow hv _ hinner =>
          injection hv
          subst_vars
          have hle := hinner.toBC_shape_size_le hwf.2.2
          simp [Value.toBC, BC.Value.shape] at hle ⊢
          omega
      | _ => simp_all
  | deadMutBorrowNone =>
      cases hread with
      | base _ hv => simp_all
      | _ => simp_all
  | deadMutBorrowSome _ ih =>
      cases hread with
      | deadMutBorrow hv _ hinner =>
          cases hv
          have hlt := ih hinner hwf.2.2.2.2
          have hshape := CompatType.toBC_shape hwf.2.2.1
          rw [hshape] at hlt
          simpa [Value.toBC, BC.Value.shape] using hlt
      | _ => simp_all
  | fakeMutLoan _ ih =>
      cases hread with
      | fakeMutLoan hv _ hinner =>
          injection hv
          subst_vars
          simpa [Value.toBC, BC.Value.shape] using ih hinner hwf
      | _ => simp_all
  | shrLoan _ ih =>
      cases hread with
      | shrLoan hv _ hinner =>
          injection hv
          subst_vars
          simpa [Value.toBC, BC.Value.shape] using ih hinner hwf
      | _ => simp_all
  | shrBorrow =>
      cases hread with
      | base _ hv => simp_all
      | _ => simp_all
  | deadShrBorrowNone =>
      cases hread with
      | base _ hv => simp_all
      | _ => simp_all
  | deadShrBorrowSome _ ih =>
      cases hread with
      | deadShrBorrow hv _ hinner =>
          cases hv
          have hlt := ih hinner hwf.2.2.2
          have hshape := CompatType.toBC_shape hwf.2.1
          rw [hshape] at hlt
          simpa [Value.toBC, BC.Value.shape] using hlt
      | _ => simp_all
  | box =>
      cases hread with
      | derefBox hv _ hinner =>
          injection hv
          subst_vars
          have hle := hinner.toBC_shape_size_le hwf
          simp [Value.toBC, BC.Value.shape] at hle ⊢
          omega
      | _ => simp_all
  | botNone =>
      cases hread with
      | base _ hv => simp_all
      | _ => simp_all
  | botSome _ ih =>
      cases hread with
      | bot hv _ hinner =>
          cases hv
          have hlt := ih hinner hwf.2.2
          have hshape := CompatType.toBC_shape hwf.2.1
          rw [hshape] at hlt
          simpa [Value.toBC, BC.Value.shape] using hlt
      | _ => simp_all

theorem MutRead.toBC_shape_size_le_noBot {v r : Value} {P : BC.PathElems}
    (h : MutRead v P r) (hnoBot : BC.PathElem.bot ∉ P) :
    sizeOf r.toBC.shape ≤ sizeOf v.toBC.shape := by
  induction h with
  | base _ hv =>
      subst hv
      exact Nat.le_refl _
  | derefBox hv hP _ ih =>
      subst hv
      have hle := ih (by simpa [hP] using hnoBot)
      simp [Value.toBC, BC.Value.shape] at hle ⊢
      omega
  | derefMutBorrow hv hP _ ih =>
      subst hv
      have hle := ih (by simpa [hP] using hnoBot)
      simp [Value.toBC, BC.Value.shape] at hle ⊢
      omega
  | fakeMutLoan hv hP _ ih =>
      subst hv
      have hle := ih (by simpa [hP] using hnoBot)
      simp [Value.toBC, BC.Value.shape] at hle ⊢
      omega
  | virtualBottom _ hP _ _ =>
      exact (hnoBot (by rw [hP]; simp)).elim
  | fieldFst hv hP _ ih =>
      subst hv
      have hle := ih (by simpa [hP] using hnoBot)
      simp [Value.toBC, BC.Value.shape] at hle ⊢
      omega
  | fieldSnd hv hP _ ih =>
      subst hv
      have hle := ih (by simpa [hP] using hnoBot)
      simp [Value.toBC, BC.Value.shape] at hle ⊢
      omega

theorem Relocated.source_inj {i : Nat} {Pi : BC.PathElems}
    {σ σ' ρ : BC.Path}
    (h : Relocated i Pi σ ρ) (h' : Relocated i Pi σ' ρ) :
    σ = σ' := by
  rcases h with hs | ⟨hi, Q, hP, hρ⟩
  · rcases h' with hs' | ⟨_, Q', _, hρ'⟩
    · have heq : (⟨σ.pos + 1, σ.projs⟩ : BC.Path) =
          ⟨σ'.pos + 1, σ'.projs⟩ := hs.symm.trans hs'
      obtain ⟨p, P⟩ := σ
      obtain ⟨p', P'⟩ := σ'
      injection heq with hpos hprojs
      have hp : p = p' := Nat.succ.inj (by simpa using hpos)
      subst p'
      congr
    · have heq : (⟨σ.pos + 1, σ.projs⟩ : BC.Path) = ⟨0, Q'⟩ :=
        hs.symm.trans hρ'
      have hpos := congrArg BC.Path.pos heq
      simp at hpos
  · rcases h' with hs' | ⟨hi', Q', hP', hρ'⟩
    · have heq : (⟨0, Q⟩ : BC.Path) = ⟨σ'.pos + 1, σ'.projs⟩ :=
        hρ.symm.trans hs'
      have hpos := congrArg BC.Path.pos heq
      simp at hpos
    · have heq : (⟨0, Q⟩ : BC.Path) = ⟨0, Q'⟩ := hρ.symm.trans hρ'
      injection heq with _ hQ
      obtain ⟨p, P⟩ := σ
      obtain ⟨p', P'⟩ := σ'
      simp only at hi hi' hP hP'
      have hp : p = p' := hi.trans hi'.symm
      subst p'
      congr
      rw [hP, hP', hQ]

theorem reloc_disj_reflect_matching {Γ : LftCtx} {Ω : Env}
    {w w' v : Value} {i : Nat} {Pi : BC.PathElems} {τ_h : BC.Value}
    {π_l π_l' π_b π_b' : BC.Path} {ℓ : LoanId}
    {α_l₀ α_l α_b₀ : Lifetime} {α_b : Option Lifetime}
    {τ_f τ_p : BC.Value} {τs : List BC.Value}
    {v_cur v'_cur : Value}
    (hlook : Ω.lookup i = some w)
    (hread_v : MutRead w Pi v)
    (hsafe : v.AssignmentSafe)
    (hwf_v : v.WellFormed Γ)
    (hnoBot : BC.PathElem.bot ∉ Pi)
    (hwrite : Write w Pi (.bot none τ_h) w')
    (hloan : EnvRead Ω π_l
      (.mutLoan ℓ α_l₀ α_l τ_f τs))
    (hborrow : EnvRead Ω π_b
      (.mutBorrow ℓ α_b₀ α_b τ_p v_cur))
    (hcurShape : v_cur.toBC.shape = τ_p.shape)
    (hrelated : relatedMutb Γ α_l₀ α_b₀ τ_f τ_p)
    (hrel_l : Relocated i Pi π_l π_l')
    (hrel_b : Relocated i Pi π_b π_b')
    (hloan' : EnvRead (Env.consAnon v (Ω.update i w')) π_l'
      (.mutLoan ℓ α_l₀ α_l τ_f τs))
    (hborrow' : EnvRead (Env.consAnon v (Ω.update i w')) π_b'
      (.mutBorrow ℓ α_b₀ α_b τ_p v'_cur))
    (hdisjoint : BC.Path.Disjoint π_l' π_b') :
    BC.Path.Disjoint π_l π_b := by
  rcases hrel_l with hls | ⟨hli, Ql, hlP, hl'⟩
  · rcases hrel_b with hbs | ⟨hbi, Qb, hbP, hb'⟩
    · subst hls
      subst hbs
      simpa [BC.Path.Disjoint, BC.Path.IsPrefix] using hdisjoint
    · obtain ⟨j, L⟩ := π_l
      obtain ⟨jb, B⟩ := π_b
      simp only at hbi hbP hls hb'
      subst jb
      subst B
      rw [hls] at hloan' hdisjoint
      rw [hb'] at hborrow' hdisjoint
      have hnotUnder : ¬ (j = i ∧ Pi <+: L) := by
        rintro ⟨rfl, ⟨S, rfl⟩⟩
        have hbot := Eread_underPi_bot hlook hwrite hloan'
        simp at hbot
      have hnotAncestor : ¬ (j = i ∧ L <+: Pi) := by
        rintro ⟨rfl, hpre⟩
        have hne : L ≠ Pi := by
          rintro rfl
          exact hnotUnder ⟨rfl, List.prefix_rfl⟩
        cases hloan with
        | base hl hr =>
            rw [hlook] at hl
            injection hl with he
            subst he
            rcases ancestor_descendable hread_v hr hpre hne with
              ⟨x, hx⟩ |
              ⟨a, b, c, d, e, hx⟩ |
              ⟨x, σ, hx⟩ |
              ⟨a, b, hx⟩ |
              ⟨α, x, hx⟩
            · simp at hx
            · simp at hx
            · simp at hx
            · simp at hx
            · simp at hx
      simp only [BC.Path.Disjoint, BC.Path.IsPrefix]
      constructor
      · rintro ⟨hji, hpre⟩
        have hPi : Pi <+: Pi ++ Qb := ⟨Qb, rfl⟩
        rcases List.prefix_or_prefix_of_prefix hpre hPi with
          hLPi | hPiL
        · exact hnotAncestor ⟨hji, hLPi⟩
        · exact hnotUnder ⟨hji, hPiL⟩
      · rintro ⟨hij, hpre⟩
        exact hnotUnder ⟨hij.symm,
          List.IsPrefix.trans ⟨Qb, rfl⟩ hpre⟩
  · rcases hrel_b with hbs | ⟨hbi, Qb, hbP, hb'⟩
    · obtain ⟨j, B⟩ := π_b
      simp only at hli hlP hl' hbs
      rw [hl'] at hloan' hdisjoint
      rw [hbs] at hborrow' hdisjoint
      have hloan_v :
          Read v Ql (.mutLoan ℓ α_l₀ α_l τ_f τs) := by
        rw [consAnon_envRead_zero] at hloan'
        exact hloan'
      have hnotUnder : ¬ (j = i ∧ Pi <+: B) := by
        rintro ⟨rfl, ⟨S, rfl⟩⟩
        have hbot := Eread_underPi_bot hlook hwrite hborrow'
        simp at hbot
      have hnotAncestor : ¬ (j = i ∧ B <+: Pi) := by
        rintro ⟨rfl, hpre⟩
        have hne : B ≠ Pi := by
          rintro rfl
          exact hnotUnder ⟨rfl, List.prefix_rfl⟩
        obtain ⟨S, hPi⟩ := hpre
        have hSne : S ≠ [] := by
          rintro rfl
          apply hne
          simpa using hPi
        have hnoBotS : BC.PathElem.bot ∉ S := by
          intro hm
          apply hnoBot
          rw [← hPi]
          exact List.mem_append_right _ hm
        rw [← hPi] at hread_v
        obtain ⟨mid, hprefix, htail⟩ := hread_v.split
        cases hborrow with
        | base hl hr =>
            rw [hlook] at hl
            injection hl with he
            subst he
            have hmid := Read.det hprefix.toRead hr
            subst mid
            cases htail with
            | derefMutBorrow he hP hcur =>
                injection he
                subst_vars
                have hle :=
                  hcur.toBC_shape_size_le_noBot
                    (by simpa using hnoBotS)
                have hlt :=
                  hsafe.mutLoan_shape_lt hloan_v hwf_v
                have hwfLoan := hwf_v.read hloan_v
                have hfutureShape :=
                  subtypeSequence.latestFuture_shape hwfLoan.2
                have hpromiseFutureShape :=
                  hrelated.2.toCompat.toShape
                rw [hcurShape, hpromiseFutureShape,
                  ← hfutureShape] at hle
                omega
            | base hP _ =>
                exact absurd hP hSne
            | _ => simp_all
      simp only [BC.Path.Disjoint, BC.Path.IsPrefix]
      constructor
      · rintro ⟨hij, hpre⟩
        exact hnotUnder ⟨hij.symm.trans hli,
          List.IsPrefix.trans ⟨Ql, hlP.symm⟩ hpre⟩
      · rintro ⟨hji, hpre⟩
        have hPi : Pi <+: π_l.projs := ⟨Ql, hlP.symm⟩
        rcases List.prefix_or_prefix_of_prefix hpre hPi with
          hBPi | hPiB
        · exact hnotAncestor ⟨hji.trans hli, hBPi⟩
        · exact hnotUnder ⟨hji.trans hli, hPiB⟩
    · obtain ⟨jl, L⟩ := π_l
      obtain ⟨jb, B⟩ := π_b
      simp only at hli hbi hlP hbP hl' hb'
      subst jl
      subst jb
      subst L
      subst B
      rw [hl', hb'] at hdisjoint
      simpa [BC.Path.Disjoint, BC.Path.IsPrefix,
        List.prefix_self_append_iff] using hdisjoint

theorem reloc_shift_under_disj {Ω : Env} {v w w' r : Value}
    {i : Nat} {Pi : BC.PathElems} {τ_v : BC.Value}
    {σ σ' ρ ρ' : BC.Path}
    (hlook : Ω.lookup i = some w)
    (hread_v : MutRead w Pi v)
    (hwrite : Write w Pi (.bot none τ_v) w')
    (hnd : (∀ x, r ≠ .box x) ∧
      (∀ a b c d e, r ≠ .mutBorrow a b c d e) ∧
      (∀ x τ, r ≠ .bot (some x) τ) ∧
      (∀ a b, r ≠ .pair a b) ∧
      (∀ α x, r ≠ .fakeMutLoan α x))
    (hnotBot : ∀ x τ, r ≠ .bot x τ)
    (hread : EnvRead Ω σ r)
    (hshift : σ' = ⟨σ.pos + 1, σ.projs⟩)
    (hread' : EnvRead (Env.consAnon v (Ω.update i w')) σ' r)
    (hunderPos : ρ.pos = i) (Q : BC.PathElems)
    (hunderProjs : ρ.projs = Pi ++ Q)
    (_hunderOut : ρ' = ⟨0, Q⟩) :
    BC.Path.Disjoint σ ρ := by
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
          ⟨a, b, c, d, e, hx⟩ |
          ⟨x, τ, hx⟩ |
          ⟨a, b, hx⟩ |
          ⟨α, x, hx⟩
        · exact absurd hx (hnd.1 x)
        · exact absurd hx (hnd.2.1 a b c d e)
        · exact absurd hx (hnd.2.2.1 x τ)
        · exact absurd hx (hnd.2.2.2.1 a b)
        · exact absurd hx (hnd.2.2.2.2 α x)
  simp only [BC.Path.Disjoint, BC.Path.IsPrefix]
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

theorem reloc_disj_reflect_simple {Ω : Env}
    {v w w' r₁ r₂ : Value}
    {i : Nat} {Pi : BC.PathElems} {τ_v : BC.Value}
    {σ₁ σ₁' σ₂ σ₂' : BC.Path}
    (hlook : Ω.lookup i = some w)
    (hread_v : MutRead w Pi v)
    (hwrite : Write w Pi (.bot none τ_v) w')
    (hnd₁ : (∀ x, r₁ ≠ .box x) ∧
      (∀ a b c d e, r₁ ≠ .mutBorrow a b c d e) ∧
      (∀ x τ, r₁ ≠ .bot (some x) τ) ∧
      (∀ a b, r₁ ≠ .pair a b) ∧
      (∀ α x, r₁ ≠ .fakeMutLoan α x))
    (hnd₂ : (∀ x, r₂ ≠ .box x) ∧
      (∀ a b c d e, r₂ ≠ .mutBorrow a b c d e) ∧
      (∀ x τ, r₂ ≠ .bot (some x) τ) ∧
      (∀ a b, r₂ ≠ .pair a b) ∧
      (∀ α x, r₂ ≠ .fakeMutLoan α x))
    (hnotBot₁ : ∀ x τ, r₁ ≠ .bot x τ)
    (hnotBot₂ : ∀ x τ, r₂ ≠ .bot x τ)
    (h₁ : EnvRead Ω σ₁ r₁)
    (h₂ : EnvRead Ω σ₂ r₂)
    (hrel₁ : Relocated i Pi σ₁ σ₁')
    (hrel₂ : Relocated i Pi σ₂ σ₂')
    (h₁' : EnvRead (Env.consAnon v (Ω.update i w')) σ₁' r₁)
    (h₂' : EnvRead (Env.consAnon v (Ω.update i w')) σ₂' r₂)
    (hdisjoint : BC.Path.Disjoint σ₁' σ₂') :
    BC.Path.Disjoint σ₁ σ₂ := by
  rcases hrel₁ with hs₁ | ⟨hi₁, Q₁, hP₁, hρ₁⟩
  · rcases hrel₂ with hs₂ | ⟨hi₂, Q₂, hP₂, hρ₂⟩
    · subst hs₁
      subst hs₂
      simpa [BC.Path.Disjoint, BC.Path.IsPrefix] using hdisjoint
    · exact reloc_shift_under_disj hlook hread_v hwrite
        hnd₁ hnotBot₁ h₁ hs₁ h₁' hi₂ Q₂ hP₂ hρ₂
  · rcases hrel₂ with hs₂ | ⟨hi₂, Q₂, hP₂, hρ₂⟩
    · have hd := reloc_shift_under_disj hlook hread_v hwrite
        hnd₂ hnotBot₂ h₂ hs₂ h₂' hi₁ Q₁ hP₁ hρ₁
      exact ⟨hd.2, hd.1⟩
    · obtain ⟨p₁, P₁⟩ := σ₁
      obtain ⟨p₂, P₂⟩ := σ₂
      simp only at hi₁ hi₂ hP₁ hP₂ hρ₁ hρ₂
      subst p₁
      subst p₂
      subst P₁
      subst P₂
      rw [hρ₁, hρ₂] at hdisjoint
      simpa [BC.Path.Disjoint, BC.Path.IsPrefix,
        List.prefix_self_append_iff] using hdisjoint

theorem Write.replace {w out₁ out₂ n₁ n₂ : Value}
    {P : BC.PathElems}
    (h₁ : Write w P n₁ out₁)
    (h₂ : Write w P n₂ out₂) :
    Write out₁ P n₂ out₂ := by
  induction h₁ generalizing out₂ n₂ with
  | base hP hout =>
      subst hP
      subst hout
      cases h₂ with
      | base hP hout =>
          exact Write.base hP hout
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
  | fieldFst he hP hout _ ih =>
      subst he
      subst hout
      cases h₂ with
      | fieldFst he₂ hP₂ hout₂ hw₂ =>
          cases he₂
          injection hP₂.symm.trans hP with _ eP
          subst eP
          exact Write.fieldFst rfl hP hout₂ (ih hw₂)
      | _ => simp_all
  | fieldSnd he hP hout _ ih =>
      subst he
      subst hout
      cases h₂ with
      | fieldSnd he₂ hP₂ hout₂ hw₂ =>
          cases he₂
          injection hP₂.symm.trans hP with _ eP
          subst eP
          exact Write.fieldSnd rfl hP hout₂ (ih hw₂)
      | _ => simp_all

theorem MutRead.write_new {w old new out : Value}
    {P : BC.PathElems}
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
      | _ => simp_all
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
  | virtualBottom he hP _ ih =>
      subst he
      cases hwrite with
      | bot he₂ hP₂ hout hw₂ =>
          cases he₂
          injection hP₂.symm.trans hP with _ eP
          subst eP
          exact MutRead.virtualBottom hout hP (ih hw₂)
      | _ => simp_all
  | fieldFst he hP _ ih =>
      subst he
      cases hwrite with
      | fieldFst he₂ hP₂ hout hw₂ =>
          cases he₂
          injection hP₂.symm.trans hP with _ eP
          subst eP
          exact MutRead.fieldFst hout hP (ih hw₂)
      | _ => simp_all
  | fieldSnd he hP _ ih =>
      subst he
      cases hwrite with
      | fieldSnd he₂ hP₂ hout hw₂ =>
          cases he₂
          injection hP₂.symm.trans hP with _ eP
          subst eP
          exact MutRead.fieldSnd hout hP (ih hw₂)
      | _ => simp_all

theorem MutRead.write_self {w old : Value} {P : BC.PathElems}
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
  | virtualBottom he hP _ ih =>
      subst he
      exact Write.bot rfl hP rfl ih
  | fieldFst he hP _ ih =>
      subst he
      exact Write.fieldFst rfl hP rfl ih
  | fieldSnd he hP _ ih =>
      subst he
      exact Write.fieldSnd rfl hP rfl ih

theorem update_forall_restore {P : Value → Prop}
    {Ω : Env} {i : Nat} {b : TypedBinder} {w w' : Value}
    (hget : Ω.bindings[i]? = some (b, w))
    (hall : ∀ q ∈ (Ω.update i w').bindings, P q.2)
    (hw : P w) :
    ∀ q ∈ Ω.bindings, P q.2 := by
  obtain ⟨bindings⟩ := Ω
  induction bindings generalizing i b w with
  | nil =>
      simp at hget
  | cons head tail ih =>
      cases i with
      | zero =>
          obtain ⟨b₀, v₀⟩ := head
          simp only [List.getElem?_cons_zero, Option.some.injEq,
            Prod.mk.injEq] at hget
          obtain ⟨rfl, rfl⟩ := hget
          change ∀ q ∈ (b₀, w') :: tail, P q.2 at hall
          simp only [List.mem_cons] at hall ⊢
          intro q hq
          rcases hq with rfl | hq
          · exact hw
          · exact hall q (Or.inr hq)
      | succ i =>
          obtain ⟨b₀, v₀⟩ := head
          simp only [List.getElem?_cons_succ] at hget
          simp only [Env.update, List.getElem?_cons_succ,
            List.mem_cons] at hall ⊢
          cases htail : tail[i]? with
          | none =>
              rw [htail] at hget
              simp at hget
          | some bt =>
              rw [htail] at hget
              have hbt : bt = (b, w) := Option.some.inj hget
              subst hbt
              simp [htail] at hall
              intro q hq
              rcases hq with rfl | hq
              · exact hall.1
              · have hallTail :
                    ∀ q ∈
                      (({ bindings := tail } : Env).update i w').bindings,
                      P q.2 := by
                    simpa [Env.update, htail] using hall.2
                exact ih hw htail hallTail q hq

theorem PlaceEval.reloc_in {Γ : LftCtx} {Ω : Env}
    {v w w' : Value} {i : Nat} {Pi : BC.PathElems}
    {τ_v : BC.Value}
    (hlook : Ω.lookup i = some w)
    (hread_v : MutRead w Pi v)
    (hwrite : Write w Pi (.bot none τ_v) w')
    {σ ρ ρ' : BC.Path} {u u' : Value}
    {P : BC.Projs} {k : Capa}
    (hrel : Relocated i Pi σ ρ)
    (h : PlaceEval Γ (Env.consAnon v (Ω.update i w'))
      ρ u P k u' ρ') :
    ∃ σ', Relocated i Pi σ' ρ' ∧
      PlaceEval Γ Ω σ u P k u' σ' := by
  induction h generalizing σ with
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
  | derefShrBorrow hu hloan hPk hallow _ ih =>
      obtain ⟨σ_l, hrel_l, hloan'⟩ :=
        reloc_in_simple hlook hread_v hwrite
          ⟨by simp, by simp, by simp, by simp, by simp⟩ hloan
      obtain ⟨σ', hrel', hpe⟩ :=
        ih (hrel_l.append .loan)
      exact ⟨σ', hrel',
        .derefShrBorrow hu hloan' hPk hallow hpe⟩
  | enterDeadMutBorrow hu hallow _ ih =>
      obtain ⟨σ', hrel', hpe⟩ :=
        ih (hrel.append .bot)
      exact ⟨σ', hrel',
        .enterDeadMutBorrow hu hallow hpe⟩
  | enterDeadShrBorrow hu hallow _ ih =>
      obtain ⟨σ', hrel', hpe⟩ :=
        ih (hrel.append .bot)
      exact ⟨σ', hrel',
        .enterDeadShrBorrow hu hallow hpe⟩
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
  | enterVirtualBottom hu _ ih =>
      obtain ⟨σ', hrel', hpe⟩ :=
        ih (hrel.append .bot)
      exact ⟨σ', hrel',
        .enterVirtualBottom hu hpe⟩
  | fieldFst hu hP _ ih =>
      obtain ⟨σ', hrel', hpe⟩ :=
        ih (hrel.append .fst)
      exact ⟨σ', hrel',
        .fieldFst hu hP hpe⟩
  | fieldSnd hu hP _ ih =>
      obtain ⟨σ', hrel', hpe⟩ :=
        ih (hrel.append .snd)
      exact ⟨σ', hrel',
        .fieldSnd hu hP hpe⟩

theorem wf_move_restore {Γ : LftCtx} {Ω Ω' : Env}
    {w v : Value} {i : Nat} {Pi : BC.PathElems}
    {τ_v τ_h : BC.Value}
    (hwf : Env.WellFormedAndLive Γ (Env.consAnon v Ω'))
    (hlook : Ω.lookup i = some w)
    (hread_v : MutRead w Pi v)
    (hto : ToBC v τ_v)
    (hsafe : v.AssignmentSafe)
    (hshape : τ_h.shape = τ_v.shape)
    (hwr : EnvWrite Ω ⟨i, Pi⟩ (.bot none τ_h) Ω')
    (hnoBot : BC.PathElem.bot ∉ Pi) :
    Env.WellFormedAndLive Γ Ω := by
  obtain ⟨w', hwrite, hΩ'⟩ :
      ∃ w', Write w Pi (.bot none τ_h) w' ∧
        Ω' = Ω.update i w' := by
    cases hwr with
    | base hlook_w hwrite hΩ' =>
        obtain rfl : w = _ :=
          Option.some.inj (hlook.symm.trans hlook_w)
        exact ⟨_, hwrite, hΩ'⟩
  subst hΩ'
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
  have hwf_v : v.WellFormed Γ :=
    hwf.bindingsWf
      (⟨.anon, .bot (.lit .bool)⟩, v)
      (by simp [Env.consAnon])
  have hal_v : v.AllLive Γ :=
    hwf.allLive
      (⟨.anon, .bot (.lit .bool)⟩, v)
      (by simp [Env.consAnon])
  have hwf_w' : w'.WellFormed Γ :=
    hwf.bindingsWf (b', w')
      (List.mem_cons_of_mem _ hmem')
  have hal_w' : w'.AllLive Γ :=
    hwf.allLive (b', w')
      (List.mem_cons_of_mem _ hmem')
  have hreverse : Write w' Pi v w :=
    hwrite.replace hread_v.write_self
  have hreadBot :
      MutRead w' Pi (.bot none τ_h) :=
    hread_v.write_new hwrite
  have hvShape : v.toBC.shape = τ_h.shape :=
    (congrArg BC.Value.shape hto.toBC_eq).trans
      hshape.symm
  have hwf_w : w.WellFormed Γ :=
    Value.WellFormed.write_pres hwf_w' hreverse
      hreadBot hwf_v
      (by simpa [Value.toBC, BC.Value.shape] using hvShape)
      hnoBot
  have hal_w : w.AllLive Γ :=
    Value.AllLive.write hal_w' hreverse hal_v
  have hbindingsWf :
      ∀ q ∈ Ω.bindings, q.2.WellFormed Γ :=
    update_forall_restore hbmem
      (fun q hq =>
        hwf.bindingsWf q
          (List.mem_cons_of_mem _ hq))
      hwf_w
  have hallLive :
      ∀ q ∈ Ω.bindings, q.2.AllLive Γ :=
    update_forall_restore hbmem
      (fun q hq =>
        hwf.allLive q
          (List.mem_cons_of_mem _ hq))
      hal_w
  have sourceReadWf :
      ∀ {π : BC.Path} {r : Value},
        EnvRead Ω π r → r.WellFormed Γ := by
    intro π r hread
    cases hread with
    | base hlook_r hinner =>
        obtain ⟨binding, hget, hvalue⟩ :=
          Option.map_eq_some_iff.mp hlook_r
        have hroot :=
          hbindingsWf binding
            (List.mem_of_getElem? hget)
        rw [hvalue] at hroot
        exact hroot.read hinner
  refine {
    lftWf := hwf.lftWf
    bindingsWf := hbindingsWf
    mlToMb := ?_
    mbToMl := ?_
    mlUnique := ?_
    mbUnique := ?_
    slUnique := ?_
    sbToSl := ?_
    allLive := hallLive
  }
  · intro π_l ℓ α_l₀ α_l τ_f τs hloan
    obtain ⟨π_l', hrel_l, hloan'⟩ :=
      reloc_out_simple hlook hread_v hwr'
        ⟨by simp, by simp, by simp, by simp, by simp⟩ hloan
    obtain ⟨π_b', α_b₀, α_b, τ_p, v'_cur,
        hborrow', hdisjoint', hrelated⟩ :=
      hwf.mlToMb hloan'
    obtain ⟨π_b, v_cur, hrel_b, hborrow⟩ :=
      reloc_in_mutBorrow hlook hread_v hwrite
        hborrow'
    have hwfBorrow := sourceReadWf hborrow
    have hcurShape :=
      CompatType.toBC_shape hwfBorrow.2.1
    have hdisjoint :=
      reloc_disj_reflect_matching hlook hread_v hsafe
        hwf_v hnoBot hwrite hloan hborrow
        hcurShape hrelated hrel_l hrel_b
        hloan' hborrow' hdisjoint'
    exact ⟨π_b, α_b₀, α_b, τ_p, v_cur,
      hborrow, hdisjoint, hrelated⟩
  · intro π_b ℓ α_b₀ α_b τ_p v_cur hborrow
    obtain ⟨π_b', v'_cur, hrel_b, hborrow'⟩ :=
      reloc_out_mutBorrow hlook hread_v hwr'
        hborrow
    obtain ⟨π_l', α_l₀, α_l, τ_f, τs,
        hloan', hdisjoint', hrelated⟩ :=
      hwf.mbToMl hborrow'
    obtain ⟨π_l, hrel_l, hloan⟩ :=
      reloc_in_simple hlook hread_v hwrite
        ⟨by simp, by simp, by simp, by simp, by simp⟩ hloan'
    have hwfBorrow := sourceReadWf hborrow
    have hcurShape :=
      CompatType.toBC_shape hwfBorrow.2.1
    have hdisjoint :=
      reloc_disj_reflect_matching hlook hread_v hsafe
        hwf_v hnoBot hwrite hloan hborrow
        hcurShape hrelated hrel_l hrel_b
        hloan' hborrow' hdisjoint'
    exact ⟨π_l, α_l₀, α_l, τ_f, τs,
      hloan, hdisjoint, hrelated⟩
  · intro π₀ π₁ ℓ α₀ α α'₀ α' τ_f τ'_f
      τs τs' hread₀ hread₁
    obtain ⟨ρ₀, hrel₀, htarget₀⟩ :=
      reloc_out_simple hlook hread_v hwr'
        ⟨by simp, by simp, by simp, by simp, by simp⟩ hread₀
    obtain ⟨ρ₁, hrel₁, htarget₁⟩ :=
      reloc_out_simple hlook hread_v hwr'
        ⟨by simp, by simp, by simp, by simp, by simp⟩ hread₁
    have heq := hwf.mlUnique htarget₀ htarget₁
    subst ρ₁
    exact (hrel₀.source_inj hrel₁).symm
  · intro π₀ π₁ ℓ α₀ α'₀ α α' τ_p τ'_p
      current current' hread₀ hread₁
    obtain ⟨ρ₀, targetCurrent₀, hrel₀, htarget₀⟩ :=
      reloc_out_mutBorrow hlook hread_v hwr' hread₀
    obtain ⟨ρ₁, targetCurrent₁, hrel₁, htarget₁⟩ :=
      reloc_out_mutBorrow hlook hread_v hwr' hread₁
    have heq := hwf.mbUnique htarget₀ htarget₁
    subst ρ₁
    exact (hrel₀.source_inj hrel₁).symm
  · intro π₀ π₁ ℓ α α' value value' hread₀ hread₁
    obtain ⟨ρ₀, hrel₀, htarget₀⟩ :=
      reloc_out_simple hlook hread_v hwr'
        ⟨by simp, by simp, by simp, by simp, by simp⟩ hread₀
    obtain ⟨ρ₁, hrel₁, htarget₁⟩ :=
      reloc_out_simple hlook hread_v hwr'
        ⟨by simp, by simp, by simp, by simp, by simp⟩ hread₁
    have heq := hwf.slUnique htarget₀ htarget₁
    subst ρ₁
    exact (hrel₀.source_inj hrel₁).symm
  · intro π_b ℓ P α₀ τ₀ α τ hborrow
    obtain ⟨π_b', hrel_b, hborrow'⟩ :=
      reloc_out_simple hlook hread_v hwr'
        ⟨by simp, by simp, by simp, by simp, by simp⟩ hborrow
    obtain ⟨π_l', π_out', β, v_l, v_out,
        hloan', hdisjoint', hle, hpe', hshared⟩ :=
      hwf.sbToSl hborrow'
    obtain ⟨π_l, hrel_l, hloan⟩ :=
      reloc_in_simple hlook hread_v hwrite
        ⟨by simp, by simp, by simp, by simp, by simp⟩ hloan'
    obtain ⟨π_out, hrel_out, hpe⟩ :=
      hpe'.reloc_in hlook hread_v hwrite
        (hrel_l.append .loan)
    have hdisjoint :=
      reloc_disj_reflect_simple hlook hread_v hwrite
        ⟨by simp, by simp, by simp, by simp, by simp⟩
        ⟨by simp, by simp, by simp, by simp, by simp⟩
        (by simp) (by simp)
        hloan hborrow hrel_l hrel_b
        hloan' hborrow' hdisjoint'
    exact ⟨π_l, π_out, β, v_l, v_out,
      hloan, hdisjoint, hle, hpe, hshared⟩

theorem Forgettable.of_toBC
    {Γ : LftCtx} {track : Option Lifetime} {inside : Bool}
    {v : Value} {τ : BC.Value}
    (hΓ : LftCtxWellFormed Γ)
    (hal : Value.AllLive Γ v)
    (hwf : v.WellFormed Γ)
    (hto : ToBC v τ)
    (hforget : BC.Forgettable Γ track inside τ) :
    Forgettable Γ track inside v := by
  have key : ∀ n, ∀ {track : Option Lifetime}
      {inside : Bool} {v : Value} {τ : BC.Value},
      Value.AllLive Γ v → v.WellFormed Γ → ToBC v τ →
      BC.Forgettable Γ track inside τ → sizeOf τ < n →
      Forgettable Γ track inside v := by
    intro n
    induction n with
    | zero =>
        intro track inside v τ hal hwf hto hforget hsize
        omega
    | succ n ih =>
        intro track inside v τ hal hwf hto hforget hsize
        cases hforget with
        | box hτ hinner =>
            subst hτ
            obtain ⟨v_inner, rfl, hto_inner⟩ :=
              toBC_box_inv hto
            exact .box rfl
              (ih hal hwf hto_inner hinner
                (by simp_all; omega))
        | pair hτ h₀ h₁ =>
            subst hτ
            obtain ⟨v₀, v₁, rfl, hto₀, hto₁⟩ :=
              toBC_pair_inv hto
            exact .pair rfl
              (ih hal.1 hwf.1 hto₀ h₀
                (by simp_all; omega))
              (ih hal.2 hwf.2 hto₁ h₁
                (by simp_all; omega))
        | lit hτ =>
            subst hτ
            cases hto with
            | lit hv _ =>
                exact .lit hv
            | _ => simp_all
        | mutBorrow hτ hsub hinner =>
            subst hτ
            rcases toBC_mutBorrow_inv hto with
              ⟨ℓ, α₀, v_cur, rfl, hto_cur⟩ |
              ⟨v_inner, rfl⟩
            · exact .mutBorrow rfl hto_cur hsub
                (ih hal.2.2.2 hwf.2.2 hto_cur hinner
                  (by simp_all; omega))
            · exact .deadMutBorrow rfl
                (.mutBorrow rfl hsub hinner)
        | shrBorrow hτ =>
            subst hτ
            rcases toBC_shrBorrow_inv hto with
              ⟨ℓ, P, α₀, τ₀, rfl⟩ |
              ⟨v_inner, rfl⟩
            · exact .shrBorrow rfl
            · exact .deadShrBorrow rfl
        | mutLoan hτ hinner hallow =>
            subst hτ
            rcases toBC_mutLoan_inv hto with
              ⟨ℓ, α₀, α, τ_f, τs, rfl, rfl, hlatest⟩ |
              ⟨α₀, α, v_inner, τ_f, τs,
                rfl, rfl, hlatest⟩ |
              ⟨v_inner, rfl, hto_inner⟩
            · subst hlatest
              exact .mutLoan rfl
                (.mutLoan rfl hinner hallow)
            · subst hlatest
              cases inside with
              | false =>
                  rcases hallow with hfalse | hdead
                  · simp at hfalse
                  · exact
                      (hΓ.not_live_of_dead hdead hal.2.1).elim
              | true =>
                  exact .virtualMutLoan rfl
                    (.mutLoan rfl hinner hallow)
                    hwf.2.2.2.2.retrack
            · exact .fakeMutLoan rfl hallow
                (ih hal.2 hwf hto_inner hinner
                  (by simp_all; omega))
        | shrLoan hτ hinner hallow =>
            subst hτ
            obtain ⟨ℓ, v_inner, rfl, hto_inner⟩ :=
              toBC_shrLoan_inv hto
            exact .shrLoan rfl hallow
              (ih hal.2 hwf hto_inner hinner
                (by simp_all; omega))
        | bot hτ =>
            subst hτ
            cases hto with
            | bot hv _ =>
                exact .bot hv
            | lit _ hty =>
                simp [BC.Literal.Val.toType] at hty
            | pair _ hty _ _ =>
                simp at hty
            | mutLoan _ hty =>
                simp at hty
            | mutBorrow _ _ hty =>
                simp at hty
            | deadMutBorrow _ hty =>
                simp at hty
            | virtualMutLoan _ hty =>
                simp at hty
            | fakeMutLoan _ _ hty =>
                simp at hty
            | shrLoan _ _ hty =>
                simp at hty
            | shrBorrow _ hty =>
                simp at hty
            | deadShrBorrow _ hty =>
                simp at hty
            | box _ _ hty =>
                simp at hty
  exact key (sizeOf τ + 1) hal hwf hto hforget
    (Nat.lt_succ_self _)

theorem toBC_isAssignable {v : Value} {τ : BC.Value}
    (h : ToBC v τ) :
    v.isAssignable = τ.isAssignable := by
  induction h with
  | lit hv hτ =>
      subst hv
      subst hτ
      rfl
  | pair hv hτ _ _ ih₁ ih₂ =>
      subst hv
      subst hτ
      simp only [Value.isAssignable, BC.Value.isAssignable,
        ih₁, ih₂]
  | mutLoan hv hτ =>
      subst hv
      subst hτ
      rfl
  | mutBorrow hv _ hτ _ =>
      subst hv
      subst hτ
      rfl
  | deadMutBorrow hv hτ =>
      subst hv
      subst hτ
      rfl
  | virtualMutLoan hv hτ =>
      subst hv
      subst hτ
      rfl
  | fakeMutLoan hv _ hτ _ =>
      subst hv
      subst hτ
      rfl
  | shrLoan hv _ hτ _ =>
      subst hv
      subst hτ
      rfl
  | shrBorrow hv hτ =>
      subst hv
      subst hτ
      rfl
  | deadShrBorrow hv hτ =>
      subst hv
      subst hτ
      rfl
  | box hv _ hτ ih =>
      subst hv
      subst hτ
      simpa [Value.isAssignable, BC.Value.isAssignable] using ih
  | bot hv hτ =>
      subst hv
      subst hτ
      rfl

theorem Env.update_override {Ω : Env} {i : Nat}
    {old a b : Value}
    (hlook : Ω.lookup i = some old) :
    (Ω.update i a).update i b = Ω.update i b := by
  unfold Env.lookup at hlook
  rcases h : Ω.bindings[i]? with _ | ⟨binder, value⟩
  · rw [h] at hlook
    simp at hlook
  · have hlt : i < Ω.bindings.length :=
      (List.getElem?_eq_some_iff.mp h).1
    unfold Env.update
    rw [h]
    simp [hlt]

@[simp] theorem Env.toBC_pushAnon
    (Ω : Env) (τ : BC.Value) (v : Value) :
    (Ω.pushAnon τ v).toBC = Ω.toBC := by
  rfl

theorem EnvWrite.consAnonList {Ω Ω' : Env}
    {held : List Value} {i : Nat}
    {Pi : BC.PathElems} {v : Value}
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

theorem _root_.BorrowCheck.BC.Copy.target_moveable
    {τ τ' : BC.Value}
    (h : BC.Copy τ τ') :
    τ'.isMoveable = true := by
  induction h with
  | lit hτ hτ' =>
      subst hτ
      subst hτ'
      rfl
  | shrBorrow hτ hτ' =>
      subst hτ
      subst hτ'
      rfl
  | pair hτ hτ' _ _ ih₁ ih₂ =>
      subst hτ
      subst hτ'
      simp [BC.Value.isMoveable, ih₁, ih₂]
  | shrLoan hτ _ ih =>
      subst hτ
      exact ih

theorem _root_.BorrowCheck.BC.EvalOp.result_moveable
    {Γ : LftCtx} {Ω Ω' : BC.Env}
    {op : BC.Operand} {τ : BC.Value}
    (h : BC.EvalOp Γ Ω op τ Ω') :
    τ.isMoveable = true := by
  induction h with
  | move hop _ hmove _ =>
      subst hop
      exact hmove
  | copy hop _ hcopy hΩ =>
      subst hop
      subst hΩ
      exact hcopy.target_moveable
  | lit hop hτ hΩ =>
      subst hop
      subst hτ
      subst hΩ
      simp [BC.Literal.Val.toType,
        BC.Value.isMoveable]
  | pair hop hτ _ _ ih₁ ih₂ =>
      subst hop
      subst hτ
      simp [BC.Value.isMoveable, ih₁, ih₂]

theorem _root_.BorrowCheck.BC.EvalRv.result_moveable
    {Γ : LftCtx} {Ω Ω' : BC.Env}
    {rv : BC.Rvalue} {τ : BC.Value}
    (h : BC.EvalRv Γ Ω rv τ Ω') :
    τ.isMoveable = true := by
  cases h with
  | op _ hop =>
      exact hop.result_moveable
  | mutBorrow _ _ _ _ _ _ _ hτ =>
      subst hτ
      rfl
  | shrBorrowFresh _ _ _ _ _ _ _ _ _ hτ =>
      subst hτ
      rfl
  | shrBorrowBorrow _ _ _ _ _ _ _ hτ hΩ =>
      subst hτ
      subst hΩ
      rfl
  | shrBorrowLoan _ _ _ _ _ _ _ hτ hΩ =>
      subst hτ
      subst hΩ
      rfl
  | boolNeg _ _ hτ =>
      subst hτ
      rfl
  | u32Add _ _ _ hτ =>
      subst hτ
      rfl
  | new _ _ hτ =>
      subst hτ
      rfl

end BorrowCheck.LLBCA
