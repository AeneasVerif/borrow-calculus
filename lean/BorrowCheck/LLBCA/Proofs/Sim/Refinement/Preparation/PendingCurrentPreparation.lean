module

public import BorrowCheck.LLBCA.Proofs.Sim.Call.Framing.Support.SupportedCyclicAccess
public import BorrowCheck.LLBCA.Proofs.Sim.Paths.CoherentInitialProjection
public import BorrowCheck.LLBCA.Proofs.Sim.Paths.CurrentConstructorStep
public import BorrowCheck.LLBCA.Proofs.Sim.Refinement.Constructors.SourceConstructorRefines
public import BorrowCheck.LLBCA.Proofs.Sim.Refinement.Constructors.SourceConstructorPullback
public import BorrowCheck.LLBCA.Proofs.Typing.ReservedCurrent
public import BorrowCheck.LLBCA.Proofs.Sim.Paths.BCUnfold
public import BorrowCheck.LLBCA.Proofs.WfCtxP3

@[expose] public section

namespace BorrowCheck.LLBCA

theorem PlaceEval.sharedPreparationChild_adt
    {Γ : BC.LftCtx} {Ω : Env} {pre π : Path} {v child : Value}
    {Q : Projs} {e : PathElem} {T : String} {n : Nat} {out : Value}
    (hp : PlaceEval Γ Ω pre v Q .immut out π) (hleaf : out.ConsLeaf T n)
    (he : v.sharedPreparationChild = some (e, child)) :
    PlaceEval Γ Ω (pre ++ [e]) child Q .immut out π := by
  cases hp with
  | ifThenElse hv hp =>
      subst hv
      simp only [Value.sharedPreparationChild, Value.preparationChild, reduceCtorEq] at he
  | base hQ hv =>
      subst hv
      rcases hleaf with ⟨cons, αs, τs, vs, ηs, ζ, φ, rfl⟩ | ⟨τs, vs, V, rfl⟩
      · simp only [Value.sharedPreparationChild, Value.preparationChild, reduceCtorEq] at he
      · simp only [Value.sharedPreparationChild, Value.preparationChild, reduceCtorEq] at he
  | enterSharedLoan hv hk hp | enterFakeMutLoan hv hp | enterVirtualMutLoan hv hk hp
  | enterDeadMutBorrow hv hp | enterDeadShrBorrow hv hp | enterVirtualBottom hv hp
  | enterActivatedResLoan hv hp | enterActivatedResBorrow hv hp =>
      subst hv
      simp only [Value.sharedPreparationChild, Value.preparationChild,
        Option.some.injEq, Prod.mk.injEq] at he
      obtain ⟨rfl, rfl⟩ := he
      exact hp
  | derefBox hv hQ hp | derefMutBorrow hv hQ hk hp | derefPinnedMutBorrow hv hQ hk hp
  | derefMutBorrowDerefCapa hv hQ hk hle hp | derefShrBorrow hv hl hk hp
  | cyclicMutLoan hv hb hp | fieldTuple hv hi hQ hp | fieldAdt hv hi hQ hp
  | fieldVariants hv hi hQ hp | enterReservedLoan hv hk hp | cyclicResBorrow hv hQ hk hl hp =>
      subst hv
      simp only [Value.sharedPreparationChild, Value.preparationChild, reduceCtorEq] at he

/-- Pull a source-constructor refinement back to the initial view `initial` of a value through a
    preparation. Every relation is in `Γ ∪ {hidden(Ω), ∅}`, where the initial views live. -/
theorem Call.SupportedMatchPreparation.source_initial_pullback
    {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : BC.LftCtx} {Ω Ω' : Env}
    {pre : Path} {v w : Value} {initial base refined target : BC.Ty}
    (hprep : Call.SupportedMatchPreparation D Δ Γ Ω Ω')
    (hinv : Env.SimInvariant D Δ Γ [] Ω)
    (hr : EnvRead Ω pre v) (hold : SharedSubtypeVT D Δ (Env.hctx Γ Ω) v initial)
    (hw : initial.WellFormedV D Δ.toBC) (hl : initial.ValidLifetimes (Env.hctx Γ Ω))
    (hlb : base.ValidLifetimes (Env.hctx Γ Ω))
    (hb : BC.SharedSubtype D Δ.toBC (Env.hctx Γ Ω) initial base)
    (hctor : BC.SourceConstructorRefines D (Env.hctx Γ Ω) base refined)
    (hr' : EnvRead Ω' pre w) (hnew : SharedSubtypeVT D Δ (Env.hctx Γ Ω) w refined)
    (ht : BC.SharedSubtype D Δ.toBC (Env.hctx Γ Ω) refined target) :
    ∃ η, SharedSubtypeVT D Δ (Env.hctx Γ Ω) w η ∧
      BC.SharedSubtype D Δ.toBC (Env.hctx Γ Ω) η initial ∧
      BC.SharedSubtype D Δ.toBC (Env.hctx Γ Ω) η target ∧
      (∀ Ξ, initial.ValidLifetimes Ξ → η.ValidLifetimes Ξ) ∧
      (∀ Ξ, BCValueAllFrozenDeep Ξ initial → BCValueAllFrozenDeep Ξ η) ∧
      BC.SourceConstructorRefines D (Env.hctx Γ Ω) initial η := by
  obtain ⟨w₀, hr₀, hold₀⟩ :=
    hprep.preparation.shared_observation_le hinv (BC.Ctx.Le.refl _) hr hold
  cases hr₀.det hr'
  have hi := hprep.refinement.preserves hinv
  have hwf : Env.WellFormedAndLive D Δ Γ Ω' := by
    simpa only [Env.consAnonList_nil] using hi.core.wellFormedAndLive
  have hwfH : Env.WellFormedAndLive D Δ (Env.hctx Γ Ω) Ω' := by
    have h := hwf.hctx_self (by simpa only [Env.consAnonList_nil] using hi.hiddenWf.not_live)
    simpa only [hprep.refinement.hctx_eq hinv.core.wellFormedAndLive.declsWf] using h
  obtain ⟨η, hc, hv, hs⟩ := SharedSubtypeVT.source_constructor_pullback hwfH
    (by rw [← hprep.refinement.hctx_eq hinv.core.wellFormedAndLive.declsWf, Env.hctx_idem])
    hi.borrowDepAcyclic hr' hl hlb
    ((hb.closed_iff hwf.declsWf).mp hw.closed) hb hctor hold₀ hnew
  have hwfΩ : Env.WellFormedAndLive D Δ Γ Ω := by
    simpa only [Env.consAnonList_nil] using hinv.core.wellFormedAndLive
  have hwF : initial.WellFormed D Δ.toBC :=
    hold.wellFormedWF hwfΩ.declsWf (Env.wellFormed_read_at hwfΩ.bindingsWf hr hwfΩ.declsWf)
  obtain ⟨hlife, hfrozen⟩ := hc.initial_supportRec hwf.declsWf hwF
  exact ⟨η, hv, hc.sharedSubtypeRec hwf.declsWf hwF, BC.SubtypeM.trans hs ht, hlife, hfrozen, hc⟩

theorem MatchPreparation.read_resLoan
    {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : BC.LftCtx} {Ω Ω' : Env}
    {pre : Path} {res vis : Bool} {ℓ : LoanId} {a₀ b₀ : Lifetime}
    {β α : Option Lifetime} {p f : BC.Ty} {ts : List BC.Ty} {current : Value}
    (h : MatchPreparation D Δ Γ Ω Ω')
    (hr : EnvRead Ω pre (.resLoan res ℓ a₀ α p current vis b₀ β f ts)) :
    ∃ w xs, EnvRead Ω' pre (.resLoan res ℓ a₀ α p w vis b₀ β f (ts ++ xs)) := by
  have hi {Γ' v w} (h : InitialViews D Δ Γ' v w)
      (hp : ∃ c xs, v = .resLoan res ℓ a₀ α p c vis b₀ β f (ts ++ xs)) :
      ∃ c xs, w = .resLoan res ℓ a₀ α p c vis b₀ β f (ts ++ xs) := by
    obtain ⟨c, xs, rfl⟩ := hp
    obtain ⟨d, rfl, hd⟩ := h.invert
    exact ⟨d, xs, rfl⟩
  have hc {Γ_s v w} (h : CyclicRepr D Δ Γ_s v w)
      (hp : ∃ c xs, v = .resLoan res ℓ a₀ α p c vis b₀ β f (ts ++ xs)) :
      ∃ c xs, w = .resLoan res ℓ a₀ α p c vis b₀ β f (ts ++ xs) := by
    obtain ⟨c, xs, rfl⟩ := hp
    obtain ⟨d, ts', rfl, ⟨ys, rfl, -⟩, hd⟩ := h.invert
    exact ⟨d, xs ++ ys, by rw [List.append_assoc]⟩
  obtain ⟨w, hr', c, xs, rfl⟩ := h.read_property hi hc hr ⟨current, [], by rw [List.append_nil]⟩
  exact ⟨c, xs, hr'⟩



theorem Call.SupportedMatchPreparation.lift_pending_current
    {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : BC.LftCtx} {Ω Ω' : Env}
    {pre : Path} {res vis : Bool} {ℓ : LoanId} {a₀ b₀ a : Lifetime}
    {β α : Option Lifetime} {b a' b' : Option Lifetime}
    {p f promise current future promise' future' η target : BC.Ty}
    {ts : List BC.Ty} {v_c w : Value}
    (hprep : Call.SupportedMatchPreparation D Δ Γ Ω Ω')
    (hinv : Env.SimInvariant D Δ Γ [] Ω)
    (hr : EnvRead Ω pre (.resLoan res ℓ a₀ α p v_c vis b₀ β f ts))
    (hview : SharedSubtypeVT D Δ (Env.hctx Γ Ω)
      (.resLoan res ℓ a₀ α p v_c vis b₀ β f ts)
      (.resLoan (some a) promise current b future))
    (ha : BC.LftLive (Env.hctx Γ Ω) a)
    (hwread : EnvRead Ω' (pre ++ [PathElem.loan]) w)
    (hnew : SharedSubtypeVT D Δ (Env.hctx Γ Ω) w η)
    (hbelow : BC.SharedSubtype D Δ.toBC (Env.hctx Γ Ω) η current)
    (htarget : BC.SharedSubtype D Δ.toBC (Env.hctx Γ Ω) η target)
    (hα : BC.LftGe (Env.hctx Γ Ω) (some a) a')
    (hβ : BC.LftLe (Env.hctx Γ Ω) b b')
    (hp : BC.Compat D promise promise')
    (hf : BC.SharedSubtype D Δ.toBC (Env.hctx Γ Ω) future future')
    (hl : ∀ Ξ, current.ValidLifetimes Ξ → η.ValidLifetimes Ξ)
    (hfr : ∀ Ξ, BCValueAllFrozenDeep Ξ current → BCValueAllFrozenDeep Ξ η) :
    ∃ xs, EnvRead Ω' pre (.resLoan res ℓ a₀ α p w vis b₀ β f (ts ++ xs)) ∧
      SharedSubtypeVT D Δ (Env.hctx Γ Ω)
        (.resLoan res ℓ a₀ α p w vis b₀ β f (ts ++ xs))
        (.resLoan (some a) promise η b future) ∧
      BC.SharedSubtype D Δ.toBC (Env.hctx Γ Ω) (.resLoan (some a) promise η b future)
        (.resLoan (some a) promise current b future) ∧
      BC.SharedSubtype D Δ.toBC (Env.hctx Γ Ω) (.resLoan (some a) promise η b future)
        (.resLoan a' promise' target b' future') ∧
      (∀ Ξ, (BC.Ty.resLoan (some a) promise current b future).ValidLifetimes Ξ →
        (BC.Ty.resLoan (some a) promise η b future).ValidLifetimes Ξ) ∧
      (∀ Ξ, BCValueAllFrozenDeep Ξ (.resLoan (some a) promise current b future) →
        BCValueAllFrozenDeep Ξ (.resLoan (some a) promise η b future)) ∧
      Env.SimInvariant D Δ Γ [] Ω' ∧ Ω'.toBC = Ω.toBC := by
  have hwf : Env.WellFormedAndLive D Δ Γ Ω := by
    simpa only [Env.consAnonList_nil] using hinv.core.wellFormedAndLive
  have hvF := BC.Ty.WellFormed.resLoan_iff.mp
    (hview.wellFormedWF hwf.declsWf (Env.wellFormed_read_at hwf.bindingsWf hr hwf.declsWf))
  obtain ⟨view, hm, hα₀, hβ₀, hp₀, hc₀, hf₀⟩ :=
    hview.pending_current hwf.declsWf (Env.wellFormed_read_at hwf.bindingsWf hr hwf.declsWf)
      (hwf.allLive_read_hctx hr) ha
  obtain ⟨w', xs, hr'⟩ := hprep.preparation.read_resLoan hr
  cases (hr'.append (.resLoan rfl rfl (.base rfl rfl))).det hwread
  have hm' : view ∈ f :: (ts ++ xs) := by
    rcases List.mem_cons.mp hm with hv | hv
    · rw [hv]
      exact List.mem_cons_self
    · exact List.mem_cons_of_mem _ (List.mem_append_left _ hv)
  refine ⟨xs, hr', .resLoan rfl hα₀ hβ₀ hp₀ hnew hm'
      (.resLoan rfl rfl (.refl) (.refl) (.refl) (.refl) hf₀),
    .resLoan (α := some a) (α' := some a) (β := b) (β' := b) rfl rfl (.refl) (.refl)
      (.refl) hbelow.of_empty_alpha (.refl),
    .sharedResLoan rfl (α := some a) (β := b) rfl rfl hα hβ hp htarget.of_empty_alpha hf, ?_,
        ?_,
    hprep.refinement.preserves hinv, hprep.toBC_eq⟩
  · intro Ξ h
    exact (BC.Ty.ValidLifetimes.ofUnfoldStep ⟨h.unfoldStep.1, h.unfoldStep.2.1, h.unfoldStep.2.2.1, hl Ξ h.unfoldStep.2.2.2.1, h.unfoldStep.2.2.2.2⟩)
  · intro Ξ h
    simp only [BCValueAllFrozenDeep] at h ⊢
    exact ⟨h.1, h.2.1, h.2.2.1, hfr Ξ h.2.2.2.1, h.2.2.2.2⟩

end BorrowCheck.LLBCA

end
