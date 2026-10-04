module

public import BorrowCheck.LLBCA.Proofs.Sim.Call.Framing.Support.SupportedCyclicAccess
public import BorrowCheck.LLBCA.Proofs.Sim.Paths.CoherentInitialProjection
public import BorrowCheck.LLBCA.Proofs.Sim.Paths.CurrentConstructorStep
public import BorrowCheck.LLBCA.Proofs.Sim.Refinement.Constructors.SourceConstructorRefines
public import BorrowCheck.LLBCA.Proofs.Sim.Refinement.Constructors.SourceConstructorPullback
public import BorrowCheck.LLBCA.Proofs.Typing.ReservedCurrent

@[expose] public section

namespace BorrowCheck.LLBCA

theorem PlaceEval.sharedPreparationChild_adt
    {Γ : BC.LftCtx} {Ω : Env} {pre π : Path} {v child : Value}
    {Q : Projs} {e : PathElem} {T : String} {n : Nat} {cons : Bool}
    {αs : Option (List (Option Lifetime))} {τs : List BC.Value} {vs : List Value}
    (hp : PlaceEval Γ Ω pre v Q .immut (.adt T n cons αs τs vs) π)
    (he : v.sharedPreparationChild = some (e, child)) :
    PlaceEval Γ Ω (pre ++ [e]) child Q .immut (.adt T n cons αs τs vs) π := by
  cases hp with
  | ifThenElse hv hp =>
      subst hv
      simp only [Value.sharedPreparationChild, Value.preparationChild, reduceCtorEq] at he
  | base hQ hv =>
      subst hv
      simp only [Value.sharedPreparationChild, Value.preparationChild, reduceCtorEq] at he
  | enterSharedLoan hv hk hp | enterFakeMutLoan hv hp | enterVirtualMutLoan hv hk hp
  | enterDeadMutBorrow hv hk hp | enterDeadShrBorrow hv hk hp | enterVirtualBottom hv hp
  | enterActivatedResLoan hv hp | enterActivatedResBorrow hv hp =>
      subst hv
      simp only [Value.sharedPreparationChild, Value.preparationChild,
        Option.some.injEq, Prod.mk.injEq] at he
      obtain ⟨rfl, rfl⟩ := he
      exact hp
  | derefBox hv hQ hp | derefMutBorrow hv hQ hk hp
  | derefMutBorrowDerefCapa hv hQ hk hle hp | derefShrBorrow hv hl hQ hk hp
  | cyclicMutLoan hv hb hp | fieldTuple hv hi hQ hp | fieldAdt hv hi hQ hp
  | enterReservedLoan hv hk hp | cyclicResBorrow hv hQ hk hl hp =>
      subst hv
      simp only [Value.sharedPreparationChild, Value.preparationChild, reduceCtorEq] at he

theorem Call.SupportedMatchPreparation.source_initial_pullback
    {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : BC.LftCtx} {Ω Ω' : Env}
    {pre : Path} {v w : Value} {initial base refined target : BC.Value}
    (hprep : Call.SupportedMatchPreparation D Δ Γ S Ω Ω')
    (hinv : Env.SimInvariant D Δ Γ S [] Ω)
    (hr : EnvRead Ω pre v) (hold : SharedSubtypeVT D Δ Γ S v initial)
    (hw : initial.WellFormed D Δ.toBC) (hl : initial.AllValidLifetimes Γ)
    (hlb : base.AllValidLifetimes Γ)
    (hb : BC.SharedSubtype D Δ.toBC Γ initial base)
    (hctor : BC.SourceConstructorRefines D Γ base refined)
    (hr' : EnvRead Ω' pre w) (hnew : SharedSubtypeVT D Δ Γ S w refined)
    (ht : BC.SharedSubtype D Δ.toBC Γ refined target) :
    ∃ η, SharedSubtypeVT D Δ Γ S w η ∧
      BC.SharedSubtype D Δ.toBC Γ η initial ∧ BC.SharedSubtype D Δ.toBC Γ η target ∧
      (∀ Ξ, initial.AllValidLifetimes Ξ → η.AllValidLifetimes Ξ) ∧
      (∀ Ξ, BCValueAllFrozenDeep Ξ initial → BCValueAllFrozenDeep Ξ η) ∧
      BC.SourceConstructorRefines D Γ initial η := by
  obtain ⟨w₀, hr₀, hold₀⟩ := hprep.preparation.shared_observation hinv hr hold
  cases hr₀.det hr'
  have hi := hprep.refinement.preserves hinv
  have hwf : Env.WellFormedAndLive D Δ Γ S Ω' := by
    simpa only [Env.consAnonList_nil] using hi.core.wellFormedAndLive
  obtain ⟨η, hc, hv, hs⟩ := SharedSubtypeVT.source_constructor_pullback
    hwf hi.borrowDepAcyclic hr' hw hl hlb hb hctor hold₀ hnew
  obtain ⟨hlife, hfrozen⟩ := hc.initial_support hwf.declsWf hw
  exact ⟨η, hv, hc.sharedSubtype hwf.declsWf hw, .transRule hs ht, hlife, hfrozen, hc⟩

theorem MatchPreparation.read_resLoan
    {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : BC.LftCtx} {Ω Ω' : Env}
    {pre : Path} {res vis : Bool} {ℓ : LoanId} {a₀ b₀ : Lifetime}
    {β α : Option Lifetime} {p f : BC.Value} {ts : List BC.Value} {current : Value}
    (h : MatchPreparation D Δ Γ S Ω Ω')
    (hr : EnvRead Ω pre (.resLoan res ℓ a₀ α p current vis b₀ β f ts)) :
    ∃ w, EnvRead Ω' pre (.resLoan res ℓ a₀ α p w vis b₀ β f ts) := by
  have hi {v w} (h : InitialViews D Δ Γ S v w)
      (hp : ∃ c, v = .resLoan res ℓ a₀ α p c vis b₀ β f ts) :
      ∃ c, w = .resLoan res ℓ a₀ α p c vis b₀ β f ts := by
    obtain ⟨c, rfl⟩ := hp
    obtain ⟨d, rfl, hd⟩ := h.invert
    exact ⟨d, rfl⟩
  have hc {v w} (h : CyclicRepr D Δ Γ v w)
      (hp : ∃ c, v = .resLoan res ℓ a₀ α p c vis b₀ β f ts) :
      ∃ c, w = .resLoan res ℓ a₀ α p c vis b₀ β f ts := by
    obtain ⟨c, rfl⟩ := hp
    obtain ⟨d, rfl, hd⟩ := h.invert
    exact ⟨d, rfl⟩
  obtain ⟨w, hr', c, rfl⟩ := h.read_property hi hc hr ⟨current, rfl⟩
  exact ⟨c, hr'⟩

theorem SharedSubtypeVT.pending_current
    {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : BC.LftCtx} {Α : BC.LftSet}
    {res vis allow : Bool} {ℓ : LoanId} {a₀ b₀ a : Lifetime}
    {β α b : Option Lifetime} {p f promise current future : BC.Value}
    {ts : List BC.Value} {v_c : Value}
    (hD : D.WellFormed)
    (hw : (Value.resLoan res ℓ a₀ α p v_c vis b₀ β f ts).WellFormed D Δ Γ S Α allow)
    (hl : (Value.resLoan res ℓ a₀ α p v_c vis b₀ β f ts).AllValidLifetimes Γ)
    (ha : BC.LftLive Γ a)
    (hguard : Value.GuardsKnown S v_c)
    (hs : SharedSubtypeVT D Δ Γ S (.resLoan res ℓ a₀ α p v_c vis b₀ β f ts)
      (.resLoan (some a) promise current b future)) :
    ∃ view promise₀, view ∈ f :: ts ∧ BC.LftGe Γ (some a₀) (some a) ∧
      BC.LftLe Γ (some b₀) b ∧ BC.Compat D p promise₀ ∧
      BC.Compat D (S.resolve promise₀) (S.resolve promise) ∧
      SharedSubtypeVT D Δ Γ S v_c current ∧
      ResolvedSharedSubtype D Δ.toBC Γ S view future := by
  have htw := (BC.Value.WellFormed.resLoan_iff.mp (hs.wellFormed hD hw)).2.2.2.1
  cases hs with
  | resLoan hv hα hβ hp hc hm hs =>
      cases hv
      have hn : ¬ BC.LftDead Γ _ := fun hd => (hd.leDead hβ).not_live hl.2.2.1
      simp only [ResolvedSharedSubtype, SymbolFacts.resolve] at hs
      obtain ⟨hα', hβ', hp', hc', hf'⟩ := hs.live_reserved_current ha hn
      exact ⟨_, _, hm, .trans hα' hα, .trans hβ hβ', hp, hp',
        SharedSubtypeVT.trans_resolved hD hw.2.2.2.1 hguard hc hc' htw, hf'⟩
  | resLoanDeadRight ht hd hp hc hi =>
      cases ht
      exact (hd.not_live ha).elim
  | resBorrowDeadRight ht => cases ht
  | symbolicElim hv | symbolicSubtype hv | ifThenElseTrue hv
  | ifThenElseFalse hv | ifThenElseElim hv | ifThenElseKnownElim hv => cases hv
  | ifThenElseKnownIntroTrue ht | ifThenElseKnownIntroFalse ht => cases ht
  | lit hv | var hv | tuple hv | mutBorrow hv | cyclicMutBorrow hv
  | deadMutBorrow hv | deadMutBorrowSkip hv | shrBorrow hv | deadShrBorrow hv
  | deadShrBorrowSkip hv | mutLoan hv | virtualMutLoan hv | cyclicMutLoan hv
  | fakeMutLoan hv | virtualMutLoanSkip hv | fakeMutLoanSkip hv | shrLoan hv
  | box hv | botBot hv | botEnter hv | adt hv | cons hv | bot hv
  | shrLoanLeft hv | resBorrow hv | cyclicResLoan hv | cyclicResBorrow hv
  | activatedResLoan hv | activatedResBorrow hv | activatedResLoanSkip hv
  | activatedResBorrowSkip hv => cases hv
  | mutLoanRight ht | shrLoanRight ht | mutBorrowDeadRight ht | shrBorrowDeadRight ht => cases ht

theorem Call.SupportedMatchPreparation.lift_pending_current
    {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : BC.LftCtx} {Ω Ω' : Env}
    {pre : Path} {res vis : Bool} {ℓ : LoanId} {a₀ b₀ a : Lifetime}
    {β α b a' b' : Option Lifetime} {p f promise current future promise' future' η target : BC.Value}
    {ts : List BC.Value} {v_c w : Value}
    (hprep : Call.SupportedMatchPreparation D Δ Γ S Ω Ω')
    (hinv : Env.SimInvariant D Δ Γ S [] Ω)
    (hr : EnvRead Ω pre (.resLoan res ℓ a₀ α p v_c vis b₀ β f ts))
    (hview : SharedSubtypeVT D Δ Γ S (.resLoan res ℓ a₀ α p v_c vis b₀ β f ts)
      (.resLoan (some a) promise current b future))
    (ha : BC.LftLive Γ a)
    (hwread : EnvRead Ω' (pre ++ [PathElem.loan]) w)
    (hnew : SharedSubtypeVT D Δ Γ S w η)
    (hbelow : BC.SharedSubtype D Δ.toBC Γ η current)
    (htarget : BC.SharedSubtype D Δ.toBC Γ η target)
    (hα : BC.LftGe Γ (some a) a') (hβ : BC.LftLe Γ b b')
    (hp : BC.Compat D promise promise')
    (hf : BC.SharedSubtype D Δ.toBC Γ future future')
    (hl : ∀ Ξ, current.AllValidLifetimes Ξ → η.AllValidLifetimes Ξ)
    (hfr : ∀ Ξ, BCValueAllFrozenDeep Ξ current → BCValueAllFrozenDeep Ξ η) :
    EnvRead Ω' pre (.resLoan res ℓ a₀ α p w vis b₀ β f ts) ∧
      SharedSubtypeVT D Δ Γ S (.resLoan res ℓ a₀ α p w vis b₀ β f ts)
        (.resLoan (some a) promise η b future) ∧
      BC.SharedSubtype D Δ.toBC Γ (.resLoan (some a) promise η b future)
        (.resLoan (some a) promise current b future) ∧
      BC.SharedSubtype D Δ.toBC Γ (.resLoan (some a) promise η b future)
        (.resLoan a' promise' target b' future') ∧
      (∀ Ξ, (BC.Value.resLoan (some a) promise current b future).AllValidLifetimes Ξ →
        (BC.Value.resLoan (some a) promise η b future).AllValidLifetimes Ξ) ∧
      (∀ Ξ, BCValueAllFrozenDeep Ξ (.resLoan (some a) promise current b future) →
        BCValueAllFrozenDeep Ξ (.resLoan (some a) promise η b future)) ∧
      Env.SimInvariant D Δ Γ S [] Ω' ∧ Ω'.toBC = Ω.toBC := by
  have hwf : Env.WellFormedAndLive D Δ Γ S Ω := by
    simpa only [Env.consAnonList_nil] using hinv.core.wellFormedAndLive
  have hvw := Env.wellFormed_read_at hwf.bindingsWf hr
  obtain ⟨view, promise₀, hm, hα₀, hβ₀, hp₀, hpr, -, hf₀⟩ :=
    hview.pending_current hwf.declsWf hvw (hwf.allLive_of_envRead hr) ha
      (hwf.guardsKnown (hr.append (Read.resLoan rfl rfl (.base rfl rfl))))
  obtain ⟨w', hr'⟩ := hprep.preparation.read_resLoan hr
  cases (hr'.append (.resLoan rfl rfl (.base rfl rfl))).det hwread
  have hbelowWhole : BC.SharedSubtype D Δ.toBC Γ (.resLoan (some a) promise η b future)
      (.resLoan (some a) promise current b future) :=
    .resLoan rfl rfl (.refl rfl) (.refl rfl) (.refl rfl) hbelow (.refl rfl)
  have hwhole : BC.Value.WellFormed D Δ.toBC (.resLoan (some a) promise η b future) :=
    (BC.SharedSubtype.wellFormed_iff hwf.declsWf hbelowWhole).mpr
      (hview.wellFormed hwf.declsWf hvw)
  simp only [ResolvedSharedSubtype] at hf₀
  refine ⟨hr', .resLoan rfl hα₀ hβ₀ hp₀ hnew hm
      (by
        simp only [ResolvedSharedSubtype, SymbolFacts.resolve]
        exact .resLoan rfl rfl (.refl rfl) (.refl rfl) hpr (.refl rfl) hf₀) hwhole,
    hbelowWhole,
    .resLoan rfl rfl hα hβ hp htarget hf, ?_, ?_,
    hprep.refinement.preserves hinv, hprep.toBC_eq⟩
  · intro Ξ h
    exact ⟨h.1, h.2.1, h.2.2.1, hl Ξ h.2.2.2.1, h.2.2.2.2⟩
  · intro Ξ h
    simp only [BCValueAllFrozenDeep] at h ⊢
    exact ⟨h.1, h.2.1, h.2.2.1, hfr Ξ h.2.2.2.1, h.2.2.2.2⟩

/-- Prepare the constructor actually selected in a pending loan's current.
    The resulting view retains the original initial header and both source
    and selected-write bounds; no target preparation is assumed. -/
theorem EnvRead.prepare_pending_current_constructor
    {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : BC.LftCtx} {Ω : Env}
    {pre π : Path} {res vis cons : Bool} {ℓ : LoanId} {a₀ b₀ a a' : Lifetime}
    {β α b b' : Option Lifetime} {p f promise future promise' future' σ' : BC.Value}
    {suffix : List BC.Value} {v_c : Value}
    {T : String} {T_d : BC.TypeDecl} {c : Nat}
    {αs βs : List (Option Lifetime)} {αs_v : Option (List (Option Lifetime))}
    {τs σs τs_v : List BC.Value} {vs : List Value}
    (hinv : Env.SimInvariant D Δ Γ S [] Ω)
    (hr : EnvRead Ω pre (.resLoan res ℓ a₀ α p v_c vis b₀ β f suffix))
    (hview : SharedSubtypeVT D Δ Γ S (.resLoan res ℓ a₀ α p v_c vis b₀ β f suffix)
      (.resLoan (some a) promise (.adt T αs τs) b future))
    (hli : (BC.Value.resLoan (some a) promise (.adt T αs τs) b future).AllValidLifetimes Γ)
    (hsub : BC.SharedSubtype D Δ.toBC Γ
      (.resLoan (some a) promise (.adt T αs τs) b future)
      (.resLoan (some a') promise' (.adt T βs σs) b' future'))
    (ha' : BC.LftLive Γ a') (hT : D.HasTypeDecl T T_d) (hc : c < T_d.constructors.length)
    (hp : PlaceEval Γ Ω pre (.resLoan res ℓ a₀ α p v_c vis b₀ β f suffix) [] .immut
      (.adt T c cons αs_v τs_v vs) π)
    (hwrite : BC.Write (.resLoan (some a') promise' (.adt T βs σs) b' future')
      [BC.PathElem.loan] (.cons T c σs (T_d.fieldTypes c βs σs)) σ') :
    ∃ Ω' w, Call.SupportedMatchPreparation D Δ Γ S Ω Ω' ∧
      BC.SourceConstructorRefines D Γ
        (.resLoan (some a) promise (.adt T αs τs) b future)
        (.resLoan (some a) promise (.cons T c τs (T_d.fieldTypes c αs τs)) b future) ∧
      BC.CurrentConstructorStep D Γ
        (.resLoan (some a) promise (.adt T αs τs) b future)
        (.resLoan (some a) promise (.cons T c τs (T_d.fieldTypes c αs τs)) b future) ∧
      EnvRead Ω' pre (.resLoan res ℓ a₀ α p w vis b₀ β f suffix) ∧
      SharedSubtypeVT D Δ Γ S (.resLoan res ℓ a₀ α p w vis b₀ β f suffix)
        (.resLoan (some a) promise (.cons T c τs (T_d.fieldTypes c αs τs)) b future) ∧
      BC.SharedSubtype D Δ.toBC Γ
        (.resLoan (some a) promise (.cons T c τs (T_d.fieldTypes c αs τs)) b future)
        (.resLoan (some a) promise (.adt T αs τs) b future) ∧
      BC.SharedSubtype D Δ.toBC Γ
        (.resLoan (some a) promise (.cons T c τs (T_d.fieldTypes c αs τs)) b future)
        σ' ∧
      (∀ Ξ, (BC.Value.resLoan (some a) promise (.adt T αs τs) b future).AllValidLifetimes Ξ →
        (BC.Value.resLoan (some a) promise (.cons T c τs (T_d.fieldTypes c αs τs)) b future).AllValidLifetimes Ξ) ∧
      (∀ Ξ, BCValueAllFrozenDeep Ξ (.resLoan (some a) promise (.adt T αs τs) b future) →
        BCValueAllFrozenDeep Ξ (.resLoan (some a) promise (.cons T c τs (T_d.fieldTypes c αs τs)) b future)) ∧
      Env.SimInvariant D Δ Γ S [] Ω' ∧ Ω'.toBC = Ω.toBC := by
  obtain ⟨out, rfl, hchildWrite⟩ := hwrite.cons_inv
  have hout := hchildWrite.nil_inv
  subst out
  have hwf : Env.WellFormedAndLive D Δ Γ S Ω := by
    simpa only [Env.consAnonList_nil] using hinv.core.wellFormedAndLive
  have hvw := Env.wellFormed_read_at hwf.bindingsWf hr
  have hvl := hwf.allLive_of_envRead hr
  obtain ⟨view, promise₀, hm, hα₀, hβ₀, hp₀, hpr, hc₀, hf₀⟩ :=
    hview.pending_current hwf.declsWf hvw hvl hli.1
      (hwf.guardsKnown (hr.append (Read.resLoan rfl rfl (.base rfl rfl))))
  have hbn : ¬ BC.LftDead Γ b := fun hd => (hd.leDead hβ₀).not_live hvl.2.2.1
  obtain ⟨hα, hβ, hpromise, hcurrent, hfuture⟩ := hsub.live_reserved_current ha' hbn
  have hpc : PlaceEval Γ Ω (pre ++ [PathElem.loan]) v_c [] .immut
      (.adt T c cons αs_v τs_v vs) π := by
    cases hp with
    | enterReservedLoan hv hk hp => cases hv; exact hp
    | base hQ hv => cases hv
    | derefBox hv | derefMutBorrow hv | derefMutBorrowDerefCapa hv
    | enterSharedLoan hv | enterFakeMutLoan hv | enterVirtualMutLoan hv
    | enterDeadMutBorrow hv | enterDeadShrBorrow hv | enterVirtualBottom hv
    | cyclicMutLoan hv | cyclicResBorrow hv | fieldTuple hv | fieldAdt hv
    | enterActivatedResLoan hv | enterActivatedResBorrow hv | ifThenElse hv => cases hv
  have hrchild := hr.append (Read.resLoan rfl rfl (.base rfl rfl))
  obtain ⟨Ω', w, hprep, hr', hnew, hi, heq⟩ :=
    Call.prepare_shared_constructor_supported hinv hpc hrchild hT hc₀
  have hwc := hc₀.wellFormed hwf.declsWf hvw.2.2.2.1
  obtain ⟨hbelow, htarget, hlife⟩ :=
    hcurrent.constructor_common_refinement_of_subtype hwf.declsWf hT hc hwc
  have hstep : BC.CurrentConstructorStep D Γ
      (.resLoan (some a) promise (.adt T αs τs) b future)
      (.resLoan (some a) promise (.cons T c τs (T_d.fieldTypes c αs τs)) b future) :=
    ⟨T, T_d, c, αs, τs, [], [BC.PathElem.loan], hT, hc,
      .enterReservedLoan rfl hli.1 (.inr (.inl rfl)) rfl rfl (.base rfl rfl rfl),
      .resLoan rfl rfl rfl (.base rfl rfl)⟩
  have hco : BC.AccessCoherent D Δ.toBC Γ
      (.resLoan (some a) promise (.adt T αs τs) b future) :=
    hwf.accessCoherent hinv.borrowDepAcyclic hr hview
  exact ⟨Ω', w, hprep, .of_currentStep hstep hli hco, hstep,
    hprep.lift_pending_current hinv hr hview hli.1 hr' hnew
    hbelow htarget hα hβ hpromise hfuture hlife
      (fun Ξ h => h.constructor hwf.declsWf hT hc hwc)⟩

end BorrowCheck.LLBCA

end
