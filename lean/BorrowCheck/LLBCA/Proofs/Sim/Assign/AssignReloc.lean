import BorrowCheck.LLBCA.Proofs.Sim.Rvalue
import BorrowCheck.LLBCA.Proofs.Typing.ForgettableToBC
import BorrowCheck.LLBCA.Proofs.Typing.Shape

namespace BorrowCheck.LLBCA

open BorrowCheck.BC (LftCtx Path PathElem PathElems)

private theorem BC.Shape.getElem_size_lt (ss : List BC.Shape)
    (i : Nat) (hi : i < ss.length) :
    sizeOf ss[i] < sizeOf (BC.Shape.tuple ss) := by
  have get_size : sizeOf ss[i] < 1 + sizeOf ss := by
    induction ss generalizing i with
    | nil => simp at hi
    | cons s ss ih =>
        cases i with
        | zero =>
            simp
            omega
        | succ i =>
            simp only [List.getElem_cons_succ]
            have hi' : i < ss.length := by simpa using hi
            have hlt := ih i hi'
            simp only [List.cons.sizeOf_spec]
            omega
  simpa only [BC.Shape.tuple.sizeOf_spec] using get_size

/-- Proof-only shape used by assignment preservation. A type variable retains
one structural layer above its concrete shape, so descending through `↓var`
strictly decreases while a `Var a v` and a bottom annotated by `a` have the
same rank. -/
def _root_.BorrowCheck.BC.Shape.assignmentShape
    (Δ : TyVarCtx) : BC.Shape → BC.Shape
  | .lit l => .lit l
  | .var name =>
      match Δ.types name with
      | some τ => .box τ.shape
      | none => .var name
  | .tuple ss => .tuple (ss.map (BC.Shape.assignmentShape Δ))
  | .mutBorrow p c =>
      .mutBorrow (BC.Shape.assignmentShape Δ p)
        (BC.Shape.assignmentShape Δ c)
  | .shrBorrow s => .shrBorrow (BC.Shape.assignmentShape Δ s)
  | .box s => .box (BC.Shape.assignmentShape Δ s)
  | .adt T ss => .adt T (ss.map (BC.Shape.assignmentShape Δ))

def Value.assignmentShape (_D : BC.DeclCtx) (Δ : TyVarCtx) (v : Value) : BC.Shape :=
  BC.Shape.assignmentShape Δ v.toBC.shape

def _root_.BorrowCheck.BC.Value.assignmentShape
    (Δ : TyVarCtx) (τ : BC.Value) : BC.Shape :=
  BC.Shape.assignmentShape Δ τ.shape

theorem _root_.BorrowCheck.BC.Value.assignmentShape_eq_of_hasNoVariable {Δ : TyVarCtx}
    {τ : BC.Value} (h : τ.hasNoVariable) :
    τ.assignmentShape Δ = τ.shape := by
  induction τ using BC.Value.induct with
  | lit =>
      simp [BC.Value.assignmentShape, BC.Value.shape,
        BC.Shape.assignmentShape]
  | var =>
      simp only [BC.Value.hasNoVariable] at h
  | tuple τs ih =>
      simp only [BC.Value.hasNoVariable] at h
      simp only [BC.Value.assignmentShape, BC.Value.shape,
        BC.Shape.assignmentShape, List.map_map]
      congr 1
      apply List.ext_getElem
      · simp
      · intro i hi hi'
        have hiτ : i < τs.length := by simpa using hi
        simp only [List.getElem_map, Function.comp_apply]
        exact ih τs[i] (List.getElem_mem hiτ)
          (h τs[i] (List.getElem_mem hiτ))
  | mutBorrow α τ_p τ_c ihp ihc =>
      simp only [BC.Value.hasNoVariable] at h
      simp only [BC.Value.assignmentShape, BC.Value.shape,
        BC.Shape.assignmentShape]
      change
        (BC.Value.assignmentShape Δ τ_p).mutBorrow
            (BC.Value.assignmentShape Δ τ_c) =
          τ_p.shape.mutBorrow τ_c.shape
      rw [ihp h.1, ihc h.2]
  | shrBorrow α τ ih =>
      simp only [BC.Value.hasNoVariable] at h
      simp only [BC.Value.assignmentShape, BC.Value.shape,
        BC.Shape.assignmentShape]
      change (BC.Value.assignmentShape Δ τ).shrBorrow =
        τ.shape.shrBorrow
      rw [ih h]
  | mutLoan α τ ih =>
      simp only [BC.Value.hasNoVariable] at h
      simp only [BC.Value.assignmentShape, BC.Value.shape]
      exact ih h
  | shrLoan α τ ih =>
      simp only [BC.Value.hasNoVariable] at h
      simp only [BC.Value.assignmentShape, BC.Value.shape]
      exact ih h
  | box τ ih =>
      simp only [BC.Value.hasNoVariable] at h
      simp only [BC.Value.assignmentShape, BC.Value.shape,
        BC.Shape.assignmentShape]
      change (BC.Value.assignmentShape Δ τ).box = τ.shape.box
      rw [ih h]
  | bot τ ih =>
      simp only [BC.Value.hasNoVariable] at h
      simp only [BC.Value.assignmentShape, BC.Value.shape]
      exact ih h
  | adt T αs τs ih =>
      simp only [BC.Value.hasNoVariable] at h
      simp only [BC.Value.assignmentShape, BC.Value.shape,
        BC.Shape.assignmentShape, List.map_map]
      congr 1
      apply List.ext_getElem
      · simp
      · intro i hi hi'
        have hiτ : i < τs.length := by simpa using hi
        simp only [List.getElem_map, Function.comp_apply]
        exact ih τs[i] (List.getElem_mem hiτ)
          (h τs[i] (List.getElem_mem hiτ))
  | cons T n αs τs υs ihτ ihυ =>
      simp only [BC.Value.hasNoVariable] at h
      simp only [BC.Value.assignmentShape, BC.Value.shape,
        BC.Shape.assignmentShape, List.map_map]
      congr 1
      apply List.ext_getElem
      · simp
      · intro i hi hi'
        have hiτ : i < τs.length := by simpa using hi
        simp only [List.getElem_map, Function.comp_apply]
        exact ihτ τs[i] (List.getElem_mem hiτ)
          (h.1 τs[i] (List.getElem_mem hiτ))

private theorem BC.valuesMoveable_of_get
    {D : BC.DeclCtx} {Δ : BC.TyVarCtx} {τs : List BC.Value}
    (h : ∀ i (hi : i < τs.length),
      τs[i].isMoveable D Δ) :
    BC.valuesMoveable D Δ τs := by
  intro τ hmem
  obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hmem
  exact h i hi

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

theorem Env.WellFormedAndLive.swap_heads {Δ : TyVarCtx}
    {Γ : LftCtx} {a b : Value} {Ω : Env}
    (hwf :
      Env.WellFormedAndLive D Δ Γ
        (Env.consAnon a (Env.consAnon b Ω))) :
    Env.WellFormedAndLive D Δ Γ
      (Env.consAnon b (Env.consAnon a Ω)) := by
  refine {
    lftWf := hwf.lftWf
    declsWf := hwf.declsWf
    tyVarsConcrete := hwf.tyVarsConcrete
    tyVarsFrozen := hwf.tyVarsFrozen
    tyVarsCopy := hwf.tyVarsCopy
    tyVarsMove := hwf.tyVarsMove
    tyVarsForget := hwf.tyVarsForget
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
  · intro π_l vis ℓ α_l₀ α_l τ_f τs hloan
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
    obtain ⟨source_l, vis_l, α_l₀, α_l, τ_f, τs,
        hloanSource, hdisjoint, hrelated⟩ :=
      hwf.mbToMl hborrowSource
    obtain ⟨π_l, hcorr_l, hloan⟩ :=
      envRead_swap_heads hloanSource
    exact ⟨π_l, vis_l, α_l₀, α_l, τ_f, τs,
      hloan,
      headSwapCorr_disjoint
        hcorr_l hcorr_b.symm hdisjoint,
      hrelated⟩
  · intro π₀ π₁ vis vis' ℓ α₀ α α'₀ α' τ_f τ'_f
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
        hloanSource, hle, hpe, hshared⟩ :=
      hwf.sbToSl hborrowSource
    obtain ⟨π_l, hcorr_l, hloan⟩ :=
      envRead_swap_heads hloanSource
    obtain ⟨π', hcorrOut, hpe'⟩ :=
      hpe.swap_heads (hcorr_l.append .loan)
    exact ⟨π_l, π', β, v_l, value, hloan,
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
  | fieldTuple hv hlookup hP hinner ih =>
      exact .fieldTuple hv hlookup hP ih

  | fieldAdt hv hlookup hP hinner ih =>
      exact .fieldAdt hv hlookup hP ih

theorem Env.WellFormedAndLive.pushAnon_of_consAnon {Δ : TyVarCtx}
    {Γ : LftCtx} {Ω : Env} {τ : BC.Value} {v : Value}
    (hwf :
      Env.WellFormedAndLive D Δ Γ (Env.consAnon v Ω)) :
    Env.WellFormedAndLive D Δ Γ (Ω.pushAnon τ v) := by
  refine {
    lftWf := hwf.lftWf
    declsWf := hwf.declsWf
    tyVarsConcrete := hwf.tyVarsConcrete
    tyVarsFrozen := hwf.tyVarsFrozen
    tyVarsCopy := hwf.tyVarsCopy
    tyVarsMove := hwf.tyVarsMove
    tyVarsForget := hwf.tyVarsForget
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
  · intro π_l vis ℓ α_l₀ α_l τ_f τs hloan
    obtain ⟨π_b, α_b₀, α_b, τ_p, current,
        hborrow, hdisjoint, hrelated⟩ :=
      hwf.mlToMb hloan.pushAnon_to_consAnon
    exact ⟨π_b, α_b₀, α_b, τ_p, current,
      hborrow.consAnon_to_pushAnon,
      hdisjoint, hrelated⟩
  · intro π_b ℓ α_b₀ α_b τ_p current hborrow
    obtain ⟨π_l, vis_l, α_l₀, α_l, τ_f, τs,
        hloan, hdisjoint, hrelated⟩ :=
      hwf.mbToMl hborrow.pushAnon_to_consAnon
    exact ⟨π_l, vis_l, α_l₀, α_l, τ_f, τs,
      hloan.consAnon_to_pushAnon,
      hdisjoint, hrelated⟩
  · intro π₀ π₁ vis vis' ℓ α₀ α α'₀ α' τ_f τ'_f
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
        hle, hpe, hshared⟩ :=
      hwf.sbToSl hborrow.pushAnon_to_consAnon
    exact ⟨π_l, π', β, v_l, out,
      hloan.consAnon_to_pushAnon,
      hle,
      hpe.consAnon_to_pushAnon, hshared⟩
  · intro entry hmem
    simp only [Env.pushAnon, List.mem_cons] at hmem
    rcases hmem with rfl | hmem
    · exact hwf.allLive
        (⟨.anon, .bot (.lit .bool)⟩, v)
        (by simp [Env.consAnon])
    · exact hwf.allLive entry
        (by simp [Env.consAnon, hmem])

theorem Env.AnonDroppable.pushAnon {Δ : TyVarCtx}
    {Γ : LftCtx} {Ω : Env} {τ : BC.Value} {v : Value}
    (hdrop : Env.AnonDroppable D Δ Γ Ω)
    (hv : Forgettable D Δ Γ false v) :
    Env.AnonDroppable D Δ Γ (Ω.pushAnon τ v) := by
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
  | var : AssignmentSafe (.var name v)
  | tuple :
      (∀ i (hi : i < vs.length), AssignmentSafe vs[i]) →
      AssignmentSafe (.tuple vs)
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
  -- Mirrors `ToBC`: a value seen as a constructor application converts to
  -- `BC.Value.cons`, whose `BC.Value.AssignmentSafe` clause quantifies over the
  -- fields, whereas a folded ADT converts to `BC.Value.adt`, whose clause is
  -- `True`.  Guarding by `cons = true` keeps the two sides in step.
  | adt :
      (cons = true → ∀ i (hi : i < vs.length), AssignmentSafe vs[i]) →
      AssignmentSafe (.adt T n? cons αs τs vs)
  | botNone : AssignmentSafe (.bot none τ)
  | botSome : AssignmentSafe v → AssignmentSafe (.bot (some v) τ)

def _root_.BorrowCheck.BC.Value.AssignmentSafe : BC.Value → Prop
  | .lit _ => True
  | .var _ => True
  | .tuple τs => ∀ τ ∈ τs, τ.AssignmentSafe
  | .mutBorrow .. => True
  | .shrBorrow .. => True
  -- as for moveability, a loan for the empty lifetime can never be claimed, so
  -- overwriting the place is as safe as overwriting the value under it
  | .mutLoan α τ => α = none ∧ τ.AssignmentSafe
  | .shrLoan α τ => α = none ∧ τ.AssignmentSafe
  | .box _ => True
  | .adt _ _ _ => True
  | .cons _ _ _ _ υs => ∀ υ ∈ υs, υ.AssignmentSafe
  | .bot _ => True

private theorem valuesMoveable_get {Δ : TyVarCtx} {vs : List Value}
    (h : valuesMoveable Δ vs) (i : Nat) (hi : i < vs.length) :
    vs[i].isMoveable Δ :=
  h vs[i] (List.getElem_mem hi)

theorem Value.assignmentSafe_of_forgettable {Δ : TyVarCtx}
    {Γ : LftCtx} {v : Value}
    (hΓ : LftCtxWellFormed Γ)
    (hwf : v.WellFormed D Δ Γ)
    (hforget : Forgettable D Δ Γ false v)
    (hal : Value.AllLive Γ v) :
    v.AssignmentSafe := by
  cases hforget with
  | var hv _ =>
      subst hv
      exact .var
  | lit hv =>
      subst hv
      exact .lit
  | tuple hv hcomponents =>
      subst hv
      exact .tuple (fun i hi =>
        Value.assignmentSafe_of_forgettable hΓ
          (Values.WellFormed.get hwf i hi)
          (hcomponents i hi)
          (Values.AllValidLifetimes.get hal i hi))
  | mutBorrow hv _ _ _ =>
      subst hv
      exact .mutBorrow
  | mutBorrowEndable hv _ _ =>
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
              hΓ hwf.2.2.2.2.1 hwf.2.2.2.1 hal.2.2.2)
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
              hΓ hwf.2.2.2.1 hwf.2.2.1 hal.2.2)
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
              hΓ hwf.2.2.1 hwf.1 hal)
  | adt hv _ _ _ _ _ _ hfields =>
      subst hv
      exact .adt (fun _ i hi =>
        Value.assignmentSafe_of_forgettable hΓ
          (Values.WellFormed.get hwf.2.1 i hi)
          (hfields i hi)
          (Values.AllValidLifetimes.get hal.2.2 i hi))
termination_by sizeOf v
decreasing_by
  all_goals subst_vars
  all_goals first
    | exact Value.getElem_size_lt _ _ (by assumption)
    | (have := Values.getElem_sizeOf_lt _ _ (by assumption)
       simp only [Value.adt.sizeOf_spec]
       omega)
    | decreasing_tactic

theorem Value.assignmentSafe_of_wellFormed {Δ : TyVarCtx} {Γ : LftCtx} {v : Value}
    (hΓ : LftCtxWellFormed Γ)
    (hwf : v.WellFormed D Δ Γ)
    (hal : Value.AllLive Γ v)
    (hmove : v.toBC.AssignmentSafe) :
    v.AssignmentSafe := by
  cases v with
  | lit =>
      exact .lit
  | var =>
      exact .var
  | tuple vs =>
      simp only [Value.WellFormed, Value.AllLive, Value.toBC,
        BC.Value.AssignmentSafe] at hwf hal hmove
      exact .tuple (fun i hi =>
        Value.assignmentSafe_of_wellFormed hΓ
          (Values.WellFormed.get hwf i hi)
          (Values.AllValidLifetimes.get hal i hi)
          (hmove vs[i].toBC
            (List.mem_map.mpr ⟨vs[i], List.getElem_mem hi, rfl⟩)))
  | mutLoan vis =>
      cases vis with
      | true =>
          /- ToBc-MutLoan-Visible: the BC image is a mutable loan, which is never
             assignment safe. -/
          simp [Value.toBC, BC.Value.AssignmentSafe] at hmove
      | false =>
          /- ToBc-MutLoan-Hidden: the BC image is an arbitrary value, so nothing
             is refuted there; a hidden loan's current lifetime is dead by
             well-formedness and live by `Value.AllValidLifetimes`, both in
             `Γ`. -/
          exact absurd hal.2.1 (hΓ.not_live_of_dead (hwf.2.1 rfl))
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
              hΓ hwf.2.2.2.2.1 hwf.2.2.2.1 hal.2.2.2)
  | virtualMutLoan =>
      simp [Value.toBC, BC.Value.AssignmentSafe] at hmove
  | fakeMutLoan =>
      simp only [Value.toBC, BC.Value.AssignmentSafe] at hmove
      exact .fakeMutLoan
        (Value.assignmentSafe_of_wellFormed hΓ hwf hal.2 hmove.2)
  | shrLoan =>
      simp only [Value.toBC, BC.Value.AssignmentSafe] at hmove
      exact .shrLoan
        (Value.assignmentSafe_of_wellFormed hΓ hwf hal.2 hmove.2)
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
              hΓ hwf.2.2.2.1 hwf.2.2.1 hal.2.2)
  | box =>
      exact .box
  | bot v_inner τ =>
      cases v_inner with
      | none =>
          exact .botNone
      | some v =>
          exact .botSome
            (Value.assignmentSafe_of_forgettable
              hΓ hwf.2.2.1 hwf.1 hal)
  | adt T n? cons αs τs vs =>
      obtain ⟨⟨_, _, _, nn, hnn, _, _⟩, hfieldsWf⟩ := hwf
      refine .adt (fun hcons i hi => ?_)
      obtain ⟨n, hn⟩ : ∃ n, n? = some n := ⟨nn, hnn⟩
      subst hn
      subst hcons
      simp only [Value.toBC, BC.Value.AssignmentSafe] at hmove
      exact Value.assignmentSafe_of_wellFormed hΓ
        (Values.WellFormed.get hfieldsWf.1 i hi)
        (Values.AllValidLifetimes.get hal.2.2 i hi)
        (hmove vs[i].toBC
          (List.mem_map.mpr ⟨vs[i], List.getElem_mem hi, rfl⟩))
termination_by sizeOf v
decreasing_by
  all_goals subst_vars
  all_goals first
    | exact Value.getElem_size_lt _ _ (by assumption)
    | (have := Values.getElem_sizeOf_lt _ _ (by assumption)
       simp only [Value.adt.sizeOf_spec]
       omega)
    | (simp only [Value.fakeMutLoan.sizeOf_spec, Value.shrLoan.sizeOf_spec]; omega)

theorem Read.assignmentShape_size_le {Δ : TyVarCtx} {Γ : LftCtx}
    {v r : Value} {P : BC.PathElems}
    (h : Read v P r) (hwf : v.WellFormed D Δ Γ)
    (hconcrete : ∀ {name : String} {τ : BC.Value},
      Δ.types name = some τ → τ.hasNoVariable) :
    sizeOf (r.assignmentShape D Δ) ≤ sizeOf (v.assignmentShape D Δ) := by
  induction h with
  | base _ hv =>
      subst hv
      exact Nat.le_refl _
  | var hv hP hinner ih =>
      rename_i output inner name projs Pi
      subst hv
      subst hP
      simp only [Value.WellFormed] at hwf
      obtain ⟨τ, hlookup, hwfInner, htype, _⟩ := hwf
      have hle := ih hwfInner
      have hinnerShape :
          inner.assignmentShape D Δ = τ.shape := by
        unfold Value.assignmentShape
        rw [htype.toBC_shape]
        exact BC.Value.assignmentShape_eq_of_hasNoVariable
          (hconcrete hlookup)
      unfold Value.assignmentShape at hle
      change BC.Shape.assignmentShape Δ inner.toBC.shape = τ.shape at hinnerShape
      rw [hinnerShape] at hle
      simp [Value.assignmentShape, Value.toBC, BC.Value.shape,
        BC.Shape.assignmentShape, hlookup]
      omega
  | derefBox hv hP _ ih =>
      subst hv
      have hle := ih hwf
      simp [Value.assignmentShape, Value.toBC, BC.Value.shape,
        BC.Shape.assignmentShape] at hle ⊢
      omega
  | derefMutBorrow hv hP _ ih =>
      subst hv
      have hle := ih hwf.2.2.1
      simp [Value.assignmentShape, Value.toBC, BC.Value.shape,
        BC.Shape.assignmentShape] at hle ⊢
      omega
  | deadMutBorrow hv hP _ ih =>
      subst hv
      have hle := ih hwf.2.2.2.2.1
      have hshape := congrArg (BC.Shape.assignmentShape Δ)
        (CompatType.toBC_shape hwf.2.2.1)
      unfold Value.assignmentShape at hle
      rw [hshape] at hle
      simpa [Value.assignmentShape, Value.toBC, BC.Value.shape,
        BC.Shape.assignmentShape] using hle
  | deadShrBorrow hv hP _ ih =>
      subst hv
      have hle := ih hwf.2.2.2.1
      have hshape := congrArg (BC.Shape.assignmentShape Δ)
        (CompatType.toBC_shape hwf.2.1)
      unfold Value.assignmentShape at hle
      rw [hshape] at hle
      simpa [Value.assignmentShape, Value.toBC, BC.Value.shape,
        BC.Shape.assignmentShape] using hle
  | virtualMutLoan hv hP _ ih =>
      subst hv
      have hle := ih hwf.1
      have hinnerShape := congrArg (BC.Shape.assignmentShape Δ)
        (HasType.toBC_shape hwf.2.2.1)
      have hfutureShape := congrArg (BC.Shape.assignmentShape Δ)
        (subtypeSequence.latestFuture_shape hwf.2.2.2.1)
      unfold Value.assignmentShape at hle
      rw [hinnerShape, ← hfutureShape] at hle
      simpa [Value.assignmentShape, BC.Value.assignmentShape,
        Value.toBC, BC.Value.shape] using hle
  | fakeMutLoan hv hP _ ih =>
      subst hv
      have hle := ih hwf
      simpa [Value.assignmentShape, Value.toBC, BC.Value.shape] using hle
  | bot hv hP _ ih =>
      subst hv
      have hle := ih hwf.2.2.1
      have hshape := congrArg (BC.Shape.assignmentShape Δ)
        (CompatType.toBC_shape hwf.2.1)
      unfold Value.assignmentShape at hle
      rw [hshape] at hle
      simpa [Value.assignmentShape, Value.toBC, BC.Value.shape] using hle
  | shrLoan hv hP _ ih =>
      subst hv
      have hle := ih hwf
      simpa [Value.assignmentShape, Value.toBC, BC.Value.shape] using hle
  | fieldTuple hv hlookup hP _ ih =>
      rename_i component vs index projs rest hread
      subst hv
      obtain ⟨hi, hget⟩ := List.getElem?_eq_some_iff.mp hlookup
      have hwf_i := Values.WellFormed.get hwf _ hi
      rw [hget] at hwf_i
      have hle := ih hwf_i
      have hcomponentLt :=
        BC.Shape.getElem_size_lt
          (vs.map (Value.assignmentShape D Δ)) _ (by simpa using hi)
      simp only [List.getElem_map] at hcomponentLt
      rw [hget] at hcomponentLt
      change sizeOf (component.assignmentShape D Δ) <
        sizeOf (BC.Shape.tuple
          (vs.map (Value.assignmentShape D Δ))) at hcomponentLt
      have htuple :
          (Value.tuple vs).assignmentShape D Δ =
            BC.Shape.tuple (vs.map (Value.assignmentShape D Δ)) := by
        simp [Value.assignmentShape, Value.toBC, BC.Value.shape,
          BC.Shape.assignmentShape, Function.comp_def]
      rw [htuple]
      omega

  | fieldAdt =>
      -- BLOCKER (structural): the assignment measure cannot see ADT fields.
      --
      -- `Value.assignmentShape D Δ v` is `BC.Shape.assignmentShape Δ v.toBC.shape`,
      -- and `BC.Value.shape` maps *both* ADT forms to `.adt T (τs.map shape)`:
      -- only the *type arguments* survive, never the field values.  So reading
      -- into a field of an LLBCα ADT relates a field's shape to a shape that
      -- does not contain it, and neither `≤` nor `<` holds in general.
      --
      -- Minimal counterexample for the `≤` direction.  Declare
      --   struct S⟨X⟩ { C_0(((X, X), (X, X))) }
      -- and take `v = S.C_0⟨⟩(bool)(w)` where the single field value `w` is the
      -- nested pair.  Then
      --   v.assignmentShape = .adt "S" [.lit bool]
      --   w.assignmentShape = .tuple [.tuple [lit, lit], .tuple [lit, lit]]
      -- and `sizeOf w.assignmentShape > sizeOf v.assignmentShape`; widening the
      -- declared field type makes the gap arbitrarily large.  The `cons = true`
      -- case is no better: `BC.Value.shape (.cons T n αs τs υs)` is also
      -- `.adt T (τs.map shape)` and discards `υs`.
      --
      -- REFUTED SUGGESTION.  An earlier note here proposed replacing the
      -- shape-based measure by an LLBCα-level rank recursing on the *value*,
      -- with `.adt … vs ↦ 1 + Σ rank vs[i]` and
      -- `.mutLoan _ _ _ τ_f τs ↦ sizeOf (BC.Shape.assignmentShape Δ
      -- (latestFuture τ_f τs).shape)`.  That does repair the three lemmas here,
      -- but it breaks `DirectBorrowDep.rank_le` (`Sim/Assign/Acyclic.lean`,
      -- `mutLoan` branch), so it is not a fix.  The two requirements are
      -- incompatible:
      --
      --   (R1) reading descends into ADT fields, so the rank must dominate the
      --        rank of every field value;
      --   (R2) a mutable loan and the mutable borrow that owns it live in
      --        *different* places of the environment and are related only
      --        through their BC types (`CompatType` + `latestFuture_shape`), so
      --        the rank must be a function `g` of the value's BC type alone.
      --
      -- Together they force `g(τ_f.shape) ≤ g(adt T (τ̄.map shape))` for every
      -- declared field type `τ_f`.  A recursive declaration such as
      -- `struct List⟨X⟩ { Nil | Cons(X, Box(List⟨X⟩)) }` then demands
      -- `g(box(adt List [X])) ≤ g(adt List [X])`, while `Read`'s `derefBox`
      -- demands `g(adt List [X]) ≤ g(box(adt List [X]))`: `g` would have to be
      -- constant along the recursion, which no `sizeOf`-like measure is.
      --
      -- So closing this needs a genuinely different acyclicity argument (for
      -- instance an explicit well-founded order on loan ids maintained by the
      -- operational semantics), which is an invariant-level design decision.
      sorry
/-- BC's shape function erases a mutable-loan wrapper, so a mutable loan's BC
    image has the shape of its latest future view whether `ToBc-MutLoan-Visible`
    or `ToBc-MutLoan-Hidden` applies. -/
theorem Value.toBC_shape_mutLoan {vis : Bool} {ℓ : LoanId}
    {α₀ α : Lifetime} {τ_f : BC.Value} {τs : List BC.Value} :
    (Value.mutLoan vis ℓ α₀ α τ_f τs).toBC.shape =
      (latestFuture τ_f τs).shape := by
  cases vis with
  | true => simp [Value.toBC, BC.Value.shape]
  | false => simp [Value.toBC]

private theorem Value.AssignmentSafe.mutLoan_shape_lt_aux {Δ : TyVarCtx} {Γ : LftCtx}
    {v r : Value} {Q : BC.PathElems} {vis : Bool} {ℓ : LoanId}
    {α₀ α : Lifetime} {τ_f : BC.Value} {τs : List BC.Value}
    (hsafe : v.AssignmentSafe)
    (hread : Read v Q r)
    (hwf : v.WellFormed D Δ Γ)
    (hconcrete : ∀ {name : String} {τ : BC.Value},
      Δ.types name = some τ → τ.hasNoVariable)
    (hr : r = .mutLoan vis ℓ α₀ α τ_f τs) :
    sizeOf ((latestFuture τ_f τs).assignmentShape Δ) <
      sizeOf (v.assignmentShape D Δ) := by
  induction hread generalizing vis ℓ α₀ α τ_f τs with
  | base hQ hv =>
      subst hQ
      subst hv
      subst hr
      cases hsafe
  | var hv hQ hinner ih =>
      rename_i output inner name projs Pi
      subst hv
      subst hQ
      simp only [Value.WellFormed] at hwf
      obtain ⟨τ, hlookup, hwfInner, htype, _⟩ := hwf
      have hle := hinner.assignmentShape_size_le hwfInner hconcrete
      unfold Value.assignmentShape at hle
      rw [hr, Value.toBC_shape_mutLoan] at hle
      have hinnerShape :
          inner.assignmentShape D Δ = τ.shape := by
        unfold Value.assignmentShape
        rw [htype.toBC_shape]
        exact BC.Value.assignmentShape_eq_of_hasNoVariable
          (hconcrete hlookup)
      change BC.Shape.assignmentShape Δ inner.toBC.shape = τ.shape at hinnerShape
      rw [hinnerShape] at hle
      simp [Value.assignmentShape, Value.toBC, BC.Value.shape,
        BC.Shape.assignmentShape, BC.Value.assignmentShape, hlookup] at hle ⊢
      omega
  | derefBox hv hQ hinner ih =>
      subst hv
      have hle := hinner.assignmentShape_size_le hwf hconcrete
      unfold Value.assignmentShape at hle
      rw [hr, Value.toBC_shape_mutLoan] at hle
      simp [Value.assignmentShape, Value.toBC, BC.Value.shape,
        BC.Shape.assignmentShape, BC.Value.assignmentShape] at hle ⊢
      omega
  | derefMutBorrow hv hQ hinner ih =>
      subst hv
      have hle := hinner.assignmentShape_size_le hwf.2.2.1 hconcrete
      unfold Value.assignmentShape at hle
      rw [hr, Value.toBC_shape_mutLoan] at hle
      simp [Value.assignmentShape, Value.toBC, BC.Value.shape,
        BC.Shape.assignmentShape, BC.Value.assignmentShape] at hle ⊢
      omega
  | deadMutBorrow hv hQ hinner ih =>
      subst hv
      cases hsafe with
      | deadMutBorrowSome hsafeInner =>
          have hlt := ih hsafeInner hwf.2.2.2.2.1 hr
          have hshape := congrArg (BC.Shape.assignmentShape Δ)
            (CompatType.toBC_shape hwf.2.2.1)
          unfold Value.assignmentShape at hlt
          rw [hshape] at hlt
          simpa [Value.assignmentShape, Value.toBC, BC.Value.shape,
            BC.Value.assignmentShape] using hlt
  | deadShrBorrow hv hQ hinner ih =>
      subst hv
      cases hsafe with
      | deadShrBorrowSome hsafeInner =>
          have hlt := ih hsafeInner hwf.2.2.2.1 hr
          have hshape := congrArg (BC.Shape.assignmentShape Δ)
            (CompatType.toBC_shape hwf.2.1)
          unfold Value.assignmentShape at hlt
          rw [hshape] at hlt
          simpa [Value.assignmentShape, Value.toBC, BC.Value.shape,
            BC.Value.assignmentShape] using hlt
  | virtualMutLoan hv hQ hinner ih =>
      subst hv
      cases hsafe
  | fakeMutLoan hv hQ hinner ih =>
      subst hv
      cases hsafe with
      | fakeMutLoan hsafeInner =>
          simpa [Value.assignmentShape, Value.toBC, BC.Value.shape,
            BC.Value.assignmentShape] using
            ih hsafeInner hwf hr
  | bot hv hQ hinner ih =>
      subst hv
      cases hsafe with
      | botSome hsafeInner =>
          have hlt := ih hsafeInner hwf.2.2.1 hr
          have hshape := congrArg (BC.Shape.assignmentShape Δ)
            (CompatType.toBC_shape hwf.2.1)
          unfold Value.assignmentShape at hlt
          rw [hshape] at hlt
          simpa [Value.assignmentShape, Value.toBC, BC.Value.shape,
            BC.Value.assignmentShape] using hlt
  | shrLoan hv hQ hinner ih =>
      subst hv
      cases hsafe with
      | shrLoan hsafeInner =>
          simpa [Value.assignmentShape, Value.toBC, BC.Value.shape,
            BC.Value.assignmentShape] using
            ih hsafeInner hwf hr
  | fieldTuple hv hlookup hQ hinner ih =>
      rename_i output component components index projs Pi
      subst hv
      cases hsafe with
      | tuple hsafeComponents =>
          obtain ⟨hi, hget⟩ := List.getElem?_eq_some_iff.mp hlookup
          have hwfInner := Values.WellFormed.get hwf _ hi
          rw [hget] at hwfInner
          have hsafeInner := hsafeComponents _ hi
          rw [hget] at hsafeInner
          have hlt := ih hsafeInner hwfInner hr
          have hcomponentLt :=
            BC.Shape.getElem_size_lt
              (components.map (Value.assignmentShape D Δ)) _
                (by simpa using hi)
          simp only [List.getElem_map] at hcomponentLt
          rw [hget] at hcomponentLt
          change sizeOf (component.assignmentShape D Δ) <
            sizeOf (BC.Shape.tuple
              (components.map (Value.assignmentShape D Δ))) at hcomponentLt
          have htuple :
              (Value.tuple components).assignmentShape D Δ =
                BC.Shape.tuple
                  (components.map (Value.assignmentShape D Δ)) := by
            simp [Value.assignmentShape, Value.toBC, BC.Value.shape,
              BC.Shape.assignmentShape, Function.comp_def]
          rw [htuple]
          omega

  | fieldAdt =>
      -- BLOCKER (structural): the assignment measure cannot see ADT fields.
      --
      -- `Value.assignmentShape D Δ v` is `BC.Shape.assignmentShape Δ v.toBC.shape`,
      -- and `BC.Value.shape` maps *both* ADT forms to `.adt T (τs.map shape)`:
      -- only the *type arguments* survive, never the field values.  So reading
      -- into a field of an LLBCα ADT relates a field's shape to a shape that
      -- does not contain it, and neither `≤` nor `<` holds in general.
      --
      -- Minimal counterexample for the `≤` direction.  Declare
      --   struct S⟨X⟩ { C_0(((X, X), (X, X))) }
      -- and take `v = S.C_0⟨⟩(bool)(w)` where the single field value `w` is the
      -- nested pair.  Then
      --   v.assignmentShape = .adt "S" [.lit bool]
      --   w.assignmentShape = .tuple [.tuple [lit, lit], .tuple [lit, lit]]
      -- and `sizeOf w.assignmentShape > sizeOf v.assignmentShape`; widening the
      -- declared field type makes the gap arbitrarily large.  The `cons = true`
      -- case is no better: `BC.Value.shape (.cons T n αs τs υs)` is also
      -- `.adt T (τs.map shape)` and discards `υs`.
      --
      -- REFUTED SUGGESTION.  An earlier note here proposed replacing the
      -- shape-based measure by an LLBCα-level rank recursing on the *value*,
      -- with `.adt … vs ↦ 1 + Σ rank vs[i]` and
      -- `.mutLoan _ _ _ τ_f τs ↦ sizeOf (BC.Shape.assignmentShape Δ
      -- (latestFuture τ_f τs).shape)`.  That does repair the three lemmas here,
      -- but it breaks `DirectBorrowDep.rank_le` (`Sim/Assign/Acyclic.lean`,
      -- `mutLoan` branch), so it is not a fix.  The two requirements are
      -- incompatible:
      --
      --   (R1) reading descends into ADT fields, so the rank must dominate the
      --        rank of every field value;
      --   (R2) a mutable loan and the mutable borrow that owns it live in
      --        *different* places of the environment and are related only
      --        through their BC types (`CompatType` + `latestFuture_shape`), so
      --        the rank must be a function `g` of the value's BC type alone.
      --
      -- Together they force `g(τ_f.shape) ≤ g(adt T (τ̄.map shape))` for every
      -- declared field type `τ_f`.  A recursive declaration such as
      -- `struct List⟨X⟩ { Nil | Cons(X, Box(List⟨X⟩)) }` then demands
      -- `g(box(adt List [X])) ≤ g(adt List [X])`, while `Read`'s `derefBox`
      -- demands `g(adt List [X]) ≤ g(box(adt List [X]))`: `g` would have to be
      -- constant along the recursion, which no `sizeOf`-like measure is.
      --
      -- So closing this needs a genuinely different acyclicity argument (for
      -- instance an explicit well-founded order on loan ids maintained by the
      -- operational semantics), which is an invariant-level design decision.
      sorry
theorem Value.AssignmentSafe.mutLoan_shape_lt {Δ : TyVarCtx} {Γ : LftCtx}
    {v : Value} {Q : BC.PathElems} {vis : Bool} {ℓ : LoanId}
    {α₀ α : Lifetime} {τ_f : BC.Value} {τs : List BC.Value}
    (hsafe : v.AssignmentSafe)
    (hread : Read v Q (.mutLoan vis ℓ α₀ α τ_f τs))
    (hwf : v.WellFormed D Δ Γ)
    (hconcrete : ∀ {name : String} {τ : BC.Value},
      Δ.types name = some τ → τ.hasNoVariable) :
    sizeOf ((latestFuture τ_f τs).assignmentShape Δ) <
      sizeOf (v.assignmentShape D Δ) :=
  hsafe.mutLoan_shape_lt_aux hread hwf hconcrete rfl

theorem MutRead.assignmentShape_size_le_noBot {Δ : TyVarCtx}
    {v r : Value} {P : BC.PathElems}
    (h : MutRead v P r) (hnoBot : BC.PathElem.bot ∉ P) :
    sizeOf (r.assignmentShape D Δ) ≤ sizeOf (v.assignmentShape D Δ) := by
  induction h with
  | base _ hv =>
      subst hv
      exact Nat.le_refl _
  | derefBox hv hP _ ih =>
      subst hv
      have hle := ih (by simpa [hP] using hnoBot)
      simp [Value.assignmentShape, Value.toBC, BC.Value.shape,
        BC.Shape.assignmentShape] at hle ⊢
      omega
  | derefMutBorrow hv hP _ ih =>
      subst hv
      have hle := ih (by simpa [hP] using hnoBot)
      simp [Value.assignmentShape, Value.toBC, BC.Value.shape,
        BC.Shape.assignmentShape] at hle ⊢
      omega
  | fakeMutLoan hv hP _ ih =>
      subst hv
      have hle := ih (by simpa [hP] using hnoBot)
      simpa [Value.assignmentShape, Value.toBC, BC.Value.shape] using hle
  | virtualBottom _ hP _ _ =>
      exact (hnoBot (by rw [hP]; simp)).elim
  | fieldTuple hv hlookup hP _ ih =>
      rename_i component output vs index projs rest hinner
      subst hv
      obtain ⟨hi, hget⟩ := List.getElem?_eq_some_iff.mp hlookup
      have hle := ih (by simpa [hP] using hnoBot)
      have hcomponentLt :=
        BC.Shape.getElem_size_lt
          (vs.map (Value.assignmentShape D Δ)) _ (by simpa using hi)
      simp only [List.getElem_map] at hcomponentLt
      rw [hget] at hcomponentLt
      change sizeOf (component.assignmentShape D Δ) <
        sizeOf (BC.Shape.tuple
          (vs.map (Value.assignmentShape D Δ))) at hcomponentLt
      have htuple :
          (Value.tuple vs).assignmentShape D Δ =
            BC.Shape.tuple (vs.map (Value.assignmentShape D Δ)) := by
        simp [Value.assignmentShape, Value.toBC, BC.Value.shape,
          BC.Shape.assignmentShape, Function.comp_def]
      rw [htuple]
      omega

  | fieldAdt =>
      -- BLOCKER (structural): the assignment measure cannot see ADT fields.
      --
      -- `Value.assignmentShape D Δ v` is `BC.Shape.assignmentShape Δ v.toBC.shape`,
      -- and `BC.Value.shape` maps *both* ADT forms to `.adt T (τs.map shape)`:
      -- only the *type arguments* survive, never the field values.  So reading
      -- into a field of an LLBCα ADT relates a field's shape to a shape that
      -- does not contain it, and neither `≤` nor `<` holds in general.
      --
      -- Minimal counterexample for the `≤` direction.  Declare
      --   struct S⟨X⟩ { C_0(((X, X), (X, X))) }
      -- and take `v = S.C_0⟨⟩(bool)(w)` where the single field value `w` is the
      -- nested pair.  Then
      --   v.assignmentShape = .adt "S" [.lit bool]
      --   w.assignmentShape = .tuple [.tuple [lit, lit], .tuple [lit, lit]]
      -- and `sizeOf w.assignmentShape > sizeOf v.assignmentShape`; widening the
      -- declared field type makes the gap arbitrarily large.  The `cons = true`
      -- case is no better: `BC.Value.shape (.cons T n αs τs υs)` is also
      -- `.adt T (τs.map shape)` and discards `υs`.
      --
      -- REFUTED SUGGESTION.  An earlier note here proposed replacing the
      -- shape-based measure by an LLBCα-level rank recursing on the *value*,
      -- with `.adt … vs ↦ 1 + Σ rank vs[i]` and
      -- `.mutLoan _ _ _ τ_f τs ↦ sizeOf (BC.Shape.assignmentShape Δ
      -- (latestFuture τ_f τs).shape)`.  That does repair the three lemmas here,
      -- but it breaks `DirectBorrowDep.rank_le` (`Sim/Assign/Acyclic.lean`,
      -- `mutLoan` branch), so it is not a fix.  The two requirements are
      -- incompatible:
      --
      --   (R1) reading descends into ADT fields, so the rank must dominate the
      --        rank of every field value;
      --   (R2) a mutable loan and the mutable borrow that owns it live in
      --        *different* places of the environment and are related only
      --        through their BC types (`CompatType` + `latestFuture_shape`), so
      --        the rank must be a function `g` of the value's BC type alone.
      --
      -- Together they force `g(τ_f.shape) ≤ g(adt T (τ̄.map shape))` for every
      -- declared field type `τ_f`.  A recursive declaration such as
      -- `struct List⟨X⟩ { Nil | Cons(X, Box(List⟨X⟩)) }` then demands
      -- `g(box(adt List [X])) ≤ g(adt List [X])`, while `Read`'s `derefBox`
      -- demands `g(adt List [X]) ≤ g(box(adt List [X]))`: `g` would have to be
      -- constant along the recursion, which no `sizeOf`-like measure is.
      --
      -- So closing this needs a genuinely different acyclicity argument (for
      -- instance an explicit well-founded order on loan ids maintained by the
      -- operational semantics), which is an invariant-level design decision.
      sorry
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

theorem reloc_disj_reflect_matching {Δ : TyVarCtx} {Γ : LftCtx} {Ω : Env}
    {w w' v : Value} {i : Nat} {Pi : BC.PathElems} {τ_h : BC.Value}
    {π_l π_l' π_b π_b' : BC.Path} {vis_l : Bool} {ℓ : LoanId}
    {α_l₀ α_l α_b₀ : Lifetime} {α_b : Option Lifetime}
    {τ_f τ_p : BC.Value} {τs : List BC.Value}
    {v_cur v'_cur : Value}
    (hlook : Ω.lookup i = some w)
    (hread_v : MutRead w Pi v)
    (hsafe : v.AssignmentSafe)
    (hwf_v : v.WellFormed D Δ Γ)
    (hconcrete : ∀ {name : String} {τ : BC.Value},
      Δ.types name = some τ → τ.hasNoVariable)
    (hnoBot : BC.PathElem.bot ∉ Pi)
    (hnoVar : BC.PathElem.var ∉ Pi)
    (hwrite : Write w Pi (.bot none τ_h) w')
    (hloan : EnvRead Ω π_l
      (.mutLoan vis_l ℓ α_l₀ α_l τ_f τs))
    (hborrow : EnvRead Ω π_b
      (.mutBorrow ℓ α_b₀ α_b τ_p v_cur))
    (hcurShape : v_cur.toBC.shape = τ_p.shape)
    (hrelated : relatedMutb D Δ Γ α_l₀ α_b₀ τ_f τ_p)
    (hrel_l : Relocated i Pi π_l π_l')
    (hrel_b : Relocated i Pi π_b π_b')
    (hloan' : EnvRead (Env.consAnon v (Ω.update i w')) π_l'
      (.mutLoan vis_l ℓ α_l₀ α_l τ_f τs))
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
              ⟨vs, hx⟩ |
              ⟨T_f, n?_f, cons_f, αs_f, τs_f, vs_f, hx⟩ |
              ⟨α, x, hx⟩
            · simp at hx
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
          Read v Ql (.mutLoan vis_l ℓ α_l₀ α_l τ_f τs) := by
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
        have hnoVarS : BC.PathElem.var ∉ S := by
          intro hm
          apply hnoVar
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
                  hcur.assignmentShape_size_le_noBot (D := D) (Δ := Δ)
                    (by simpa using hnoBotS)
                have hlt :=
                  hsafe.mutLoan_shape_lt hloan_v hwf_v hconcrete
                have hwfLoan := hwf_v.read hloan_v
                have hfutureShape :=
                  subtypeSequence.latestFuture_shape hwfLoan.2.2.1
                have hpromiseFutureShape :=
                  BC.Subtype.toShape hrelated.2
                have hcurShape' := congrArg
                  (BC.Shape.assignmentShape Δ) hcurShape
                have hpromiseFutureShape' := congrArg
                  (BC.Shape.assignmentShape Δ) hpromiseFutureShape
                have hfutureShape' := congrArg
                  (BC.Shape.assignmentShape Δ) hfutureShape
                unfold Value.assignmentShape at hle
                unfold BC.Value.assignmentShape Value.assignmentShape at hlt
                rw [hcurShape', hpromiseFutureShape',
                  ← hfutureShape'] at hle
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
      (∀ vs, r ≠ .tuple vs) ∧
      (∀ α x, r ≠ .fakeMutLoan α x) ∧
      (∀ T n? cons αs τs vs,
        r ≠ .adt T n? cons αs τs vs))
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
          ⟨vs, hx⟩ |
          ⟨T_f, n?_f, cons_f, αs_f, τs_f, vs_f, hx⟩ |
          ⟨α, x, hx⟩
        · exact absurd hx (hnd.1 x)
        · exact absurd hx (hnd.2.1 a b c d e)
        · exact absurd hx (hnd.2.2.1 x τ)
        · exact absurd hx (hnd.2.2.2.1 vs)
        · exact absurd hx (hnd.2.2.2.2.2 T_f n?_f cons_f αs_f τs_f vs_f)
        · exact absurd hx (hnd.2.2.2.2.1 α x)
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
      (∀ vs, r₁ ≠ .tuple vs) ∧
      (∀ α x, r₁ ≠ .fakeMutLoan α x) ∧
      (∀ T n? cons αs τs vs,
        r₁ ≠ .adt T n? cons αs τs vs))
    (hnd₂ : (∀ x, r₂ ≠ .box x) ∧
      (∀ a b c d e, r₂ ≠ .mutBorrow a b c d e) ∧
      (∀ x τ, r₂ ≠ .bot (some x) τ) ∧
      (∀ vs, r₂ ≠ .tuple vs) ∧
      (∀ α x, r₂ ≠ .fakeMutLoan α x) ∧
      (∀ T n? cons αs τs vs,
        r₂ ≠ .adt T n? cons αs τs vs))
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

theorem wf_move_restore {Δ : TyVarCtx} {Γ : LftCtx} {Ω Ω' : Env}
    {w v : Value} {i : Nat} {Pi : BC.PathElems}
    {τ_v τ_h : BC.Value}
    (hwf : Env.WellFormedAndLive D Δ Γ (Env.consAnon v Ω'))
    (hlook : Ω.lookup i = some w)
    (hread_v : MutRead w Pi v)
    (hto : ToBC v τ_v)
    (hsafe : v.AssignmentSafe)
    (hshape : τ_h.shape = τ_v.shape)
    (hwr : EnvWrite Ω ⟨i, Pi⟩ (.bot none τ_h) Ω')
    (hnoBot : BC.PathElem.bot ∉ Pi)
    (hnoVar : BC.PathElem.var ∉ Pi)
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
  have hwf_v : v.WellFormed D Δ Γ :=
    hwf.bindingsWf
      (⟨.anon, .bot (.lit .bool)⟩, v)
      (by simp [Env.consAnon])
  have hal_v : v.AllLive Γ :=
    hwf.allLive
      (⟨.anon, .bot (.lit .bool)⟩, v)
      (by simp [Env.consAnon])
  have hwf_w' : w'.WellFormed D Δ Γ :=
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
  have hwf_w : w.WellFormed D Δ Γ :=
    Value.WellFormed.write_pres hwf_w' hreverse
      hreadBot hwf_v
      (by simpa [Value.toBC, BC.Value.shape] using hvShape)
      hnoBot (Value.UnfoldedPath.write hwrite hpath)
  have hal_w : w.AllLive Γ :=
    Value.AllLive.write hal_w' hreverse hal_v
  have hbindingsWf :
      ∀ q ∈ Ω.bindings, q.2.WellFormed D Δ Γ :=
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
        EnvRead Ω π r → r.WellFormed D Δ Γ := by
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
    declsWf := hwf.declsWf
    tyVarsConcrete := hwf.tyVarsConcrete
    tyVarsFrozen := hwf.tyVarsFrozen
    tyVarsCopy := hwf.tyVarsCopy
    tyVarsMove := hwf.tyVarsMove
    tyVarsForget := hwf.tyVarsForget
    bindingsWf := hbindingsWf
    mlToMb := ?_
    mbToMl := ?_
    mlUnique := ?_
    mbUnique := ?_
    slUnique := ?_
    sbToSl := ?_
    allLive := hallLive
  }
  · intro π_l vis ℓ α_l₀ α_l τ_f τs hloan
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
        hwf_v hwf.tyVarsConcrete hnoBot hnoVar hwrite hloan hborrow
        hcurShape hrelated hrel_l hrel_b
        hloan' hborrow' hdisjoint'
    exact ⟨π_b, α_b₀, α_b, τ_p, v_cur,
      hborrow, hdisjoint, hrelated⟩
  · intro π_b ℓ α_b₀ α_b τ_p v_cur hborrow
    obtain ⟨π_b', v'_cur, hrel_b, hborrow'⟩ :=
      reloc_out_mutBorrow hlook hread_v hwr'
        hborrow
    obtain ⟨π_l', vis_l, α_l₀, α_l, τ_f, τs,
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
        hwf_v hwf.tyVarsConcrete hnoBot hnoVar hwrite hloan hborrow
        hcurShape hrelated hrel_l hrel_b
        hloan' hborrow' hdisjoint'
    exact ⟨π_l, vis_l, α_l₀, α_l, τ_f, τs,
      hloan, hdisjoint, hrelated⟩
  · intro π₀ π₁ vis vis' ℓ α₀ α α'₀ α' τ_f τ'_f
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
        hloan', hle, hpe', hshared⟩ :=
      hwf.sbToSl hborrow'
    obtain ⟨π_l, hrel_l, hloan⟩ :=
      reloc_in_simple hlook hread_v hwrite
        ⟨by simp, by simp, by simp, by simp, by simp⟩ hloan'
    obtain ⟨π_out, hrel_out, hpe⟩ :=
      hpe'.reloc_in hlook hread_v hwrite
        (hrel_l.append .loan)
    exact ⟨π_l, π_out, β, v_l, v_out,
      hloan, hle, hpe, hshared⟩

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

theorem _root_.BorrowCheck.BC.Value.AssignmentSafe.of_moveable
    {D : BC.DeclCtx} {Δ : BC.TyVarCtx} {τ : BC.Value}
    (h : τ.isMoveable D Δ) :
    τ.AssignmentSafe := by
  cases τ with
  | lit =>
      simp only [BC.Value.AssignmentSafe]
  | var =>
      simp only [BC.Value.AssignmentSafe]
  | tuple τs =>
      simp only [BC.Value.isMoveable, BC.Value.AssignmentSafe] at h ⊢
      intro τ hmem
      have hcomp : ∀ (xs : List BC.Value), BC.Values.isMoveable D Δ xs →
          ∀ x ∈ xs, x.isMoveable D Δ := by
        intro xs
        induction xs with
        | nil => intro _ x hx; simp at hx
        | cons y ys ih =>
            intro hxs x hx
            rcases List.mem_cons.mp hx with rfl | hx
            · exact hxs.1
            · exact ih hxs.2 x hx
      exact BC.Value.AssignmentSafe.of_moveable (hcomp τs h τ hmem)
  | mutBorrow =>
      simp only [BC.Value.AssignmentSafe]
  | shrBorrow =>
      simp only [BC.Value.AssignmentSafe]
  | mutLoan α τ =>
      simp only [BC.Value.isMoveable] at h
      simp only [BC.Value.AssignmentSafe]
      exact ⟨h.1, BC.Value.AssignmentSafe.of_moveable h.2⟩
  | shrLoan α τ =>
      simp only [BC.Value.isMoveable] at h
      simp only [BC.Value.AssignmentSafe]
      exact ⟨h.1, BC.Value.AssignmentSafe.of_moveable h.2⟩
  | box =>
      simp only [BC.Value.AssignmentSafe]
  | bot =>
      simp only [BC.Value.AssignmentSafe]
  | adt =>
      -- `BC.Value.AssignmentSafe` is `True` for a folded ADT.
      simp only [BC.Value.AssignmentSafe]
  | cons T n αs τs υs =>
      simp only [BC.Value.isMoveable, BC.Value.AssignmentSafe] at h ⊢
      intro υ hmem
      have hcomp : ∀ (xs : List BC.Value), BC.Values.isMoveable D Δ xs →
          ∀ x ∈ xs, x.isMoveable D Δ := by
        intro xs
        induction xs with
        | nil => intro _ x hx; simp at hx
        | cons y ys ih =>
            intro hxs x hx
            rcases List.mem_cons.mp hx with rfl | hx
            · exact hxs.1
            · exact ih hxs.2 x hx
      exact BC.Value.AssignmentSafe.of_moveable (hcomp υs h υ hmem)
termination_by sizeOf τ
decreasing_by
  all_goals subst_vars
  all_goals first
    | (obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hmem
       first
       | exact BC.Value.getElem_size_lt _ _ hi
       | (have := BC.Values.getElem_sizeOf_lt _ _ hi; simp at *; omega))
    | (simp only [BC.Value.mutLoan.sizeOf_spec, BC.Value.shrLoan.sizeOf_spec]; omega)

theorem _root_.BorrowCheck.BC.Copy.target_assignmentSafe
    {Δ : BC.TyVarCtx} {τ τ' : BC.Value}
    (h : BC.Copy Δ τ τ') :
    τ'.AssignmentSafe := by
  induction h with
  | lit hτ hτ' =>
      subst hτ
      subst hτ'
      simp only [BC.Value.AssignmentSafe]
  | var hτ hτ' _ =>
      subst hτ
      subst hτ'
      simp only [BC.Value.AssignmentSafe]
  | shrBorrow hτ hτ' =>
      subst hτ
      subst hτ'
      simp only [BC.Value.AssignmentSafe]
  | tuple hτ hτ' hlen hcomponents ih =>
      subst hτ
      subst hτ'
      simp only [BC.Value.AssignmentSafe]
      intro τ hmem
      obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hmem
      exact ih i (by omega)
  | shrLoan hτ _ ih =>
      subst hτ
      exact ih

theorem _root_.BorrowCheck.BC.EvalOp.result_assignmentSafe
    {D : BC.DeclCtx} {Δ : BC.TyVarCtx} {Γ : LftCtx} {Ω Ω' : BC.Env}
    {op : BC.Operand} {τ : BC.Value}
    (h : BC.EvalOp D Δ Γ Ω op τ Ω') :
    τ.AssignmentSafe := by
  induction h with
  | move hop _ hmove _ =>
      subst hop
      exact BC.Value.AssignmentSafe.of_moveable hmove
  | copy hop _ hcopy hΩ =>
      subst hop
      subst hΩ
      exact hcopy.target_assignmentSafe
  | lit hop hτ hΩ =>
      subst hop
      subst hτ
      subst hΩ
      simp only [BC.Literal.Val.toType, BC.Value.AssignmentSafe]
  | tuple hop hτ henvs hfirst hlast htypes hcomponents ih =>
      subst hop
      subst hτ
      simp only [BC.Value.AssignmentSafe]
      intro τ hmem
      obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hmem
      exact ih i (by omega)
  | cons hop hτ hmem hn hlenα hlenτ hαsLive hτargsLive hτargsWf henvs
      hfirst hlast htypes hcomponents hfields hlenf hcompat ih =>
      subst hop
      subst hτ
      simp only [BC.Value.AssignmentSafe]
      intro υ hmem
      obtain ⟨k, hk, rfl⟩ := List.getElem_of_mem hmem
      exact ih k (by omega)

theorem _root_.BorrowCheck.BC.EvalRv.result_assignmentSafe
    {D : BC.DeclCtx} {Δ : BC.TyVarCtx} {Γ : LftCtx} {Ω Ω' : BC.Env}
    {rv : BC.Rvalue} {τ : BC.Value}
    (h : BC.EvalRv D Δ Γ Ω rv τ Ω') :
    τ.AssignmentSafe := by
  cases h with
  | op _ hop =>
      exact hop.result_assignmentSafe
  | mutBorrow _ _ _ _ _ _ _ hτ =>
      subst hτ
      simp only [BC.Value.AssignmentSafe]
  | shrBorrowFresh _ _ _ _ _ _ _ _ _ hτ =>
      subst hτ
      simp only [BC.Value.AssignmentSafe]
  | shrBorrowBorrow _ _ _ _ _ _ _ hτ hΩ =>
      subst hτ
      subst hΩ
      simp only [BC.Value.AssignmentSafe]
  | shrBorrowLoan _ _ _ _ _ _ _ hτ hΩ =>
      subst hτ
      subst hΩ
      simp only [BC.Value.AssignmentSafe]
  | boolNeg _ _ hτ =>
      subst hτ
      simp only [BC.Value.AssignmentSafe]
  | u32Add _ _ _ hτ =>
      subst hτ
      simp only [BC.Value.AssignmentSafe]
  | new _ _ hτ =>
      subst hτ
      simp only [BC.Value.AssignmentSafe]

end BorrowCheck.LLBCA
