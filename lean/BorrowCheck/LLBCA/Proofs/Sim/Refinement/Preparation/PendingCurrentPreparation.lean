module

public import BorrowCheck.LLBCA.Proofs.Sim.Call.Framing.Support.SupportedCyclicAccess
public import BorrowCheck.LLBCA.Proofs.Sim.Paths.CoherentInitialProjection
public import BorrowCheck.LLBCA.Proofs.Sim.Paths.CurrentConstructorStep
public import BorrowCheck.LLBCA.Proofs.Sim.Refinement.Constructors.SourceConstructorRefines
public import BorrowCheck.LLBCA.Proofs.Sim.Refinement.Constructors.SourceConstructorPullback
public import BorrowCheck.LLBCA.Proofs.Typing.ReservedCurrent
public import BorrowCheck.LLBCA.Proofs.Sim.Paths.BCUnfold

@[expose] public section

namespace BorrowCheck.LLBCA

theorem PlaceEval.sharedPreparationChild_adt
    {Γ : LftCtx} {Ω : Env} {pre π : Path} {v child : Value}
    {Q : Projs} {e : PathElem} {T : String} {n : Nat} {cons : Bool}
    {αs : Option (List (Option Lifetime))} {τs : List BC.Value} {vs : List Value}
    {ηs : List Lifetime}
    (hp : PlaceEval Γ Ω pre v Q .immut (.adt T n cons αs τs vs ηs) π)
    (he : v.sharedPreparationChild = some (e, child)) :
    PlaceEval Γ Ω (pre ++ [e]) child Q .immut (.adt T n cons αs τs vs ηs) π := by
  cases hp with
  | ifThenElse hv hp =>
      subst hv
      simp only [Value.sharedPreparationChild, Value.preparationChild, reduceCtorEq] at he
  | base hQ hv =>
      subst hv
      simp only [Value.sharedPreparationChild, Value.preparationChild, reduceCtorEq] at he
  | enterSharedLoan hv hk hp | enterFakeMutLoan hv hp | enterVirtualMutLoan hv hk hp
  | enterVirtualBottom hv hp
  | enterActivatedResLoan hv hp | enterActivatedResBorrow hv hp | enterGhost hv hp =>
      subst hv
      simp only [Value.sharedPreparationChild, Value.preparationChild,
        Option.some.injEq, Prod.mk.injEq] at he
      obtain ⟨rfl, rfl⟩ := he
      exact hp
  | derefBox hv hQ hp | derefMutBorrow hv hQ hk hp
  | derefMutBorrowDerefCapa hv hQ hk hle hp | derefShrBorrow hv hl hk hp
  | cyclicMutLoan hv hb hp | fieldTuple hv hi hQ hp | fieldAdt hv hi hQ hp
  | enterReservedLoan hv hk hp | cyclicResBorrow hv hQ hk hl hp =>
      subst hv
      simp only [Value.sharedPreparationChild, Value.preparationChild, reduceCtorEq] at he

theorem Call.SupportedMatchPreparation.source_initial_pullback
    {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx} {m : BC.ExtSubtypeMode} {Ω Ω' : Env}
    {pre : Path} {v w : Value} {initial base refined target : BC.Value}
    (hprep : Call.SupportedMatchPreparation D Δ Γ Ω Ω')
    (hinv : Env.SimInvariant D Δ Γ [] Ω) (hm : ExtModeLive Γ m)
    (hr : EnvRead Ω pre v) (hold : SharedSubtypeVT D Δ Γ m v initial)
    (hw : initial.WellFormedV D Δ.toBC) (hl : initial.AllValidLifetimes Γ)
    (hlb : base.AllValidLifetimes Γ)
    (hb : BC.SharedSubtype D Δ.toBC Γ initial base)
    (hctor : BC.SourceConstructorRefines D Γ base refined)
    (hr' : EnvRead Ω' pre w) (hnew : SharedSubtypeVT D Δ Γ m w refined)
    (ht : BC.SharedSubtype D Δ.toBC Γ refined target) :
    ∃ η, SharedSubtypeVT D Δ Γ m w η ∧
      BC.SharedSubtype D Δ.toBC Γ η initial ∧ BC.SharedSubtype D Δ.toBC Γ η target ∧
      (∀ Ξ, initial.AllValidLifetimes Ξ → η.AllValidLifetimes Ξ) ∧
      (∀ Ξ, BCValueAllFrozenDeep Ξ initial → BCValueAllFrozenDeep Ξ η) ∧
      BC.SourceConstructorRefines D Γ initial η := by
  obtain ⟨w₀, hr₀, hold₀⟩ := hprep.preparation.shared_observation hinv hm.1 hr hold
  cases hr₀.det hr'
  have hi := hprep.refinement.preserves hinv
  have hwf : Env.WellFormedAndLive D Δ Γ Ω' := by
    simpa only [Env.consAnonList_nil] using hi.core.wellFormedAndLive
  obtain ⟨η, hc, hv, hs⟩ := SharedSubtypeVT.source_constructor_pullback
    hwf hi.borrowDepAcyclic hr' hm hl hlb ((hb.closed_iff hwf.declsWf).mp hw.closed) hb hctor
    hold₀ hnew
  have hwfΩ : Env.WellFormedAndLive D Δ Γ Ω := by
    simpa only [Env.consAnonList_nil] using hinv.core.wellFormedAndLive
  have hwF : initial.WellFormed D Δ.toBC :=
    hold.wellFormedWF hwfΩ.declsWf (Env.wellFormed_read_at hwfΩ.bindingsWf hr hwfΩ.declsWf)
  obtain ⟨hlife, hfrozen⟩ := hc.initial_supportRec hwf.declsWf hwF
  exact ⟨η, hv, hc.sharedSubtypeRec hwf.declsWf hwF, .transRule hs ht, hlife, hfrozen, hc⟩

theorem MatchPreparation.read_resLoan
    {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx} {Ω Ω' : Env}
    {pre : Path} {res vis : Bool} {ℓ : LoanId} {a₀ b₀ : Lifetime}
    {β α : Option Lifetime} {p f : BC.Value} {ts : List BC.Value} {current : Value}
    (h : MatchPreparation D Δ Γ Ω Ω')
    (hr : EnvRead Ω pre (.resLoan res ℓ a₀ α p current vis b₀ β f ts)) :
    ∃ w xs, EnvRead Ω' pre (.resLoan res ℓ a₀ α p w vis b₀ β f (ts ++ xs)) := by
  have hi {v w} (h : InitialViews D Δ Γ v w)
      (hp : ∃ c xs, v = .resLoan res ℓ a₀ α p c vis b₀ β f (ts ++ xs)) :
      ∃ c xs, w = .resLoan res ℓ a₀ α p c vis b₀ β f (ts ++ xs) := by
    obtain ⟨c, xs, rfl⟩ := hp
    obtain ⟨d, rfl, hd⟩ := h.invert
    exact ⟨d, xs, rfl⟩
  have hc {v w} (h : CyclicRepr D Δ Γ v w)
      (hp : ∃ c xs, v = .resLoan res ℓ a₀ α p c vis b₀ β f (ts ++ xs)) :
      ∃ c xs, w = .resLoan res ℓ a₀ α p c vis b₀ β f (ts ++ xs) := by
    obtain ⟨c, xs, rfl⟩ := hp
    obtain ⟨d, ts', rfl, ⟨ys, rfl, -⟩, hd⟩ := h.invert
    exact ⟨d, xs ++ ys, by rw [List.append_assoc]⟩
  obtain ⟨w, hr', c, xs, rfl⟩ := h.read_property hi hc hr ⟨current, [], by rw [List.append_nil]⟩
  exact ⟨c, xs, hr'⟩



theorem Call.SupportedMatchPreparation.lift_pending_current
    {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx} {m : BC.ExtSubtypeMode} {Ω Ω' : Env}
    {pre : Path} {res vis : Bool} {ℓ : LoanId} {a₀ b₀ a : Lifetime}
    {β α : Option Lifetime} {b a' b' : Option Lifetime}
    {p f promise current future promise' future' η target : BC.Value}
    {ts : List BC.Value} {v_c w : Value}
    (hprep : Call.SupportedMatchPreparation D Δ Γ Ω Ω')
    (hinv : Env.SimInvariant D Δ Γ [] Ω) (hm : ExtModeLive Γ m)
    (hr : EnvRead Ω pre (.resLoan res ℓ a₀ α p v_c vis b₀ β f ts))
    (hview : SharedSubtypeVT D Δ Γ m (.resLoan res ℓ a₀ α p v_c vis b₀ β f ts)
      (.resLoan (some a) promise current b future))
    (ha : BC.LftLive Γ a)
    (hwread : EnvRead Ω' (pre ++ [PathElem.loan]) w)
    (hnew : SharedSubtypeVT D Δ Γ m.strict w η)
    (hbelow : BC.SharedSubtype D Δ.toBC Γ η current)
    (htarget : BC.SharedSubtype D Δ.toBC Γ η target)
    (hα : BC.LftGe Γ (some a) a') (hβ : BC.LftLe Γ b b')
    (hp : BC.Compat D promise promise')
    (hf : BC.SharedSubtype D Δ.toBC Γ future future')
    (hl : ∀ Ξ, current.AllValidLifetimes Ξ → η.AllValidLifetimes Ξ)
    (hfr : ∀ Ξ, BCValueAllFrozenDeep Ξ current → BCValueAllFrozenDeep Ξ η) :
    ∃ xs, EnvRead Ω' pre (.resLoan res ℓ a₀ α p w vis b₀ β f (ts ++ xs)) ∧
      SharedSubtypeVT D Δ Γ m (.resLoan res ℓ a₀ α p w vis b₀ β f (ts ++ xs))
        (.resLoan (some a) promise η b future) ∧
      BC.SharedSubtype D Δ.toBC Γ (.resLoan (some a) promise η b future)
        (.resLoan (some a) promise current b future) ∧
      BC.SharedSubtype D Δ.toBC Γ (.resLoan (some a) promise η b future)
        (.resLoan a' promise' target b' future') ∧
      (∀ Ξ, (BC.Value.resLoan (some a) promise current b future).AllValidLifetimes Ξ →
        (BC.Value.resLoan (some a) promise η b future).AllValidLifetimes Ξ) ∧
      (∀ Ξ, BCValueAllFrozenDeep Ξ (.resLoan (some a) promise current b future) →
        BCValueAllFrozenDeep Ξ (.resLoan (some a) promise η b future)) ∧
      Env.SimInvariant D Δ Γ [] Ω' ∧ Ω'.toBC = Ω.toBC := by
  have hwf : Env.WellFormedAndLive D Δ Γ Ω := by
    simpa only [Env.consAnonList_nil] using hinv.core.wellFormedAndLive
  have hvF := BC.Value.WellFormed.resLoan_iff.mp
    (hview.wellFormedWF hwf.declsWf (Env.wellFormed_read_at hwf.bindingsWf hr hwf.declsWf))
  obtain ⟨view, hmem, hα₀, hβ₀, hp₀, -, hf₀⟩ :=
    hview.pending_current hwf.declsWf hm (Env.wellFormed_read_at hwf.bindingsWf hr hwf.declsWf)
      (hwf.allLive_of_envRead hr) ha
  obtain ⟨w', xs, hr'⟩ := hprep.preparation.read_resLoan hr
  cases (hr'.append (.resLoan rfl rfl (.base rfl rfl))).det hwread
  have hm' : view ∈ f :: (ts ++ xs) := by
    rcases List.mem_cons.mp hmem with hv | hv
    · rw [hv]
      exact List.mem_cons_self
    · exact List.mem_cons_of_mem _ (List.mem_append_left _ hv)
  have hext : BC.ExtSubtype D Δ.toBC (.ext Γ) ∅ m
      (.resLoan (some a) promise η b view) (.resLoan (some a) promise η b future) :=
    .sharedResLoan (α := some a) (α' := some a) (β := b) (β' := b) rfl rfl hm.1 (.refl rfl) (.refl rfl)
      ⟨BC.ExtLftCtx.notForbidden_ext _ _, BC.ExtLftCtx.notForbidden_ext _ _,
        BC.ExtLftCtx.notForbidden_ext _ _, BC.ExtLftCtx.notForbidden_ext _ _⟩
      (BC.Compat.refl rfl) (BC.ExtSubtype.refl_ext _)
      (by rw [BC.ExtLftCtx.seal_ext]; exact hf₀)
  refine ⟨xs, hr', .resLoan rfl hα₀ hβ₀ hp₀ hnew hm' hext,
    .resLoan (α := some a) (α' := some a) (β := b) (β' := b) rfl rfl (.refl rfl) (.refl rfl)
      (.refl rfl) hbelow.of_empty_alpha (.refl rfl),
    .sharedResLoan rfl (α := some a) (β := b) rfl rfl hα hβ hp htarget.of_empty_alpha hf, ?_,
        ?_,
    hprep.refinement.preserves hinv, hprep.toBC_eq⟩
  · intro Ξ h
    exact (BC.Value.AllValidLifetimes.ofUnfoldStep ⟨h.unfoldStep.1, h.unfoldStep.2.1, h.unfoldStep.2.2.1, hl Ξ h.unfoldStep.2.2.2.1, h.unfoldStep.2.2.2.2⟩)
  · intro Ξ h
    simp only [BCValueAllFrozenDeep] at h ⊢
    exact ⟨h.1, h.2.1, h.2.2.1, hfr Ξ h.2.2.2.1, h.2.2.2.2⟩

end BorrowCheck.LLBCA

end
