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
    {Γ : BC.LftCtx} {Ω : Env} {pre π : Path} {v child : Value}
    {Q : Projs} {e : PathElem} {T : String} {n : Nat} {cons : Bool}
    {αs : Option (List (Option Lifetime))} {τs : List BC.Value} {vs : List Value}
    (hp : PlaceEval Γ Ω pre v Q .immut (.adt T n cons αs τs vs ηs ζ φ) π)
    (he : v.sharedPreparationChild = some (e, child)) :
    PlaceEval Γ Ω (pre ++ [e]) child Q .immut (.adt T n cons αs τs vs ηs ζ φ) π := by
  cases hp with
  | ifThenElse hv hp =>
      subst hv
      simp only [Value.sharedPreparationChild, Value.preparationChild, reduceCtorEq] at he
  | base hQ hv =>
      subst hv
      simp only [Value.sharedPreparationChild, Value.preparationChild, reduceCtorEq] at he
  | enterSharedLoan hv hk hp | enterFakeMutLoan hv hp | enterVirtualMutLoan hv hk hp
  | enterVirtualBottom hv hp
  | enterActivatedResLoan hv hp | enterActivatedResBorrow hv hp =>
      subst hv
      simp only [Value.sharedPreparationChild, Value.preparationChild,
        Option.some.injEq, Prod.mk.injEq] at he
      obtain ⟨rfl, rfl⟩ := he
      exact hp
  | derefBox hv hQ hp | derefMutBorrow hv hQ hk hp | derefPinnedMutBorrow hv hQ hk hp
  | derefMutBorrowDerefCapa hv hQ hk hle hp | derefShrBorrow hv hl hk hp
  | cyclicMutLoan hv hb hp | fieldTuple hv hi hQ hp | fieldAdt hv hi hQ hp
  | enterReservedLoan hv hk hp | cyclicResBorrow hv hQ hk hl hp =>
      subst hv
      simp only [Value.sharedPreparationChild, Value.preparationChild, reduceCtorEq] at he

/-- `SharedSubtypeVT.source_constructor_pullback` with its facts and result in `Γ`: the shared
    core of the value is read in `Γ ∪ {hidden(Ω), ∅}` and its view lowered to `Γ`. -/
theorem SharedSubtypeVT.source_constructor_pullback_lower
    {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : BC.LftCtx} {Ω : Env}
    {pre : Path} {v : Value} {initial base target : BC.Value}
    (hwf : Env.WellFormedAndLive D Δ Γ Ω) (hacyc : Ω.BorrowDepAcyclic)
    (hr : EnvRead Ω pre v) (hli : initial.AllValidLifetimes Γ)
    (hlb : base.AllValidLifetimes Γ) (hbc : base.Closed)
    (hbase : BC.SharedSubtype D Δ.toBC Γ initial base)
    (hctor : BC.SourceConstructorRefines D Γ base target)
    (hold : SharedSubtypeVT D Δ Γ v initial) (hnew : SharedSubtypeVT D Δ Γ v target) :
    ∃ ζ, BC.SourceConstructorRefines D Γ initial ζ ∧
      SharedSubtypeVT D Δ Γ v ζ ∧ BC.SharedSubtype D Δ.toBC Γ ζ target := by
  have hD := hwf.declsWf
  have hvw := Env.wellFormed_read_at hwf.bindingsWf hr hwf.declsWf
  have hvl := hwf.allLive_read_selfref hr
  have hle := BC.Ctx.Le.extend_nil Γ Ω.hidden
  have hσ := (v.sharedCore_shared D Δ _ hvw).mono hle
  have hcold := hold.toSharedCore_le hD hvw hle
  have hicl : initial.Closed := (hcold.closed_iff hD).mp (hvw.weak hD).sharedCore_closed
  obtain ⟨ζ, hc, hs, ht⟩ := hctor.pullback hD (hold.wellFormedWF hD hvw) hicl hli hlb hbc
    (Value.sharedCore_allLive hvl) (hwf.accessCoherent hacyc hr hσ)
    ((hvw.weak hD).sharedCore_wf hD) hbase hcold (hnew.toSharedCore_le hD hvw hle)
  exact ⟨ζ, hc, hσ.trans hD hvw hs, ht⟩

theorem Call.SupportedMatchPreparation.source_initial_pullback
    {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : BC.LftCtx} {Ω Ω' : Env}
    {pre : Path} {v w : Value} {initial base refined target : BC.Value}
    (hprep : Call.SupportedMatchPreparation D Δ Γ Ω Ω')
    (hinv : Env.SimInvariant D Δ Γ [] Ω)
    (hr : EnvRead Ω pre v) (hold : SharedSubtypeVT D Δ Γ v initial)
    (hw : initial.WellFormedV D Δ.toBC) (hl : initial.AllValidLifetimes Γ)
    (hlb : base.AllValidLifetimes Γ)
    (hb : BC.SharedSubtype D Δ.toBC Γ initial base)
    (hctor : BC.SourceConstructorRefines D Γ base refined)
    (hr' : EnvRead Ω' pre w) (hnew : SharedSubtypeVT D Δ Γ w refined)
    (ht : BC.SharedSubtype D Δ.toBC Γ refined target) :
    ∃ η, SharedSubtypeVT D Δ Γ w η ∧
      BC.SharedSubtype D Δ.toBC Γ η initial ∧ BC.SharedSubtype D Δ.toBC Γ η target ∧
      (∀ Ξ, initial.AllValidLifetimes Ξ → η.AllValidLifetimes Ξ) ∧
      (∀ Ξ, BCValueAllFrozenDeep Ξ initial → BCValueAllFrozenDeep Ξ η) ∧
      BC.SourceConstructorRefines D Γ initial η := by
  obtain ⟨w₀, hr₀, hold₀⟩ := hprep.preparation.shared_observation hinv hr hold
  cases hr₀.det hr'
  have hi := hprep.refinement.preserves hinv
  have hwf : Env.WellFormedAndLive D Δ Γ Ω' := by
    simpa only [Env.consAnonList_nil] using hi.core.wellFormedAndLive
  obtain ⟨η, hc, hv, hs⟩ := SharedSubtypeVT.source_constructor_pullback_lower
    hwf hi.borrowDepAcyclic hr' hl hlb ((hb.closed_iff hwf.declsWf).mp hw.closed) hb hctor
    hold₀ hnew
  have hwfΩ : Env.WellFormedAndLive D Δ Γ Ω := by
    simpa only [Env.consAnonList_nil] using hinv.core.wellFormedAndLive
  have hwF : initial.WellFormed D Δ.toBC :=
    hold.wellFormedWF hwfΩ.declsWf (Env.wellFormed_read_at hwfΩ.bindingsWf hr hwfΩ.declsWf)
  obtain ⟨hlife, hfrozen⟩ := hc.initial_supportRec hwf.declsWf hwF
  exact ⟨η, hv, hc.sharedSubtypeRec hwf.declsWf hwF, .transRule hs ht, hlife, hfrozen, hc⟩

theorem MatchPreparation.read_resLoan
    {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : BC.LftCtx} {Ω Ω' : Env}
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
    {p f promise current future promise' future' η target : BC.Value}
    {ts : List BC.Value} {v_c w : Value}
    (hprep : Call.SupportedMatchPreparation D Δ Γ Ω Ω')
    (hinv : Env.SimInvariant D Δ Γ [] Ω)
    (hr : EnvRead Ω pre (.resLoan res ℓ a₀ α p v_c vis b₀ β f ts))
    (hview : SharedSubtypeVT D Δ Γ (.resLoan res ℓ a₀ α p v_c vis b₀ β f ts)
      (.resLoan (some a) promise current b future))
    (ha : BC.LftLive Γ a)
    (hwread : EnvRead Ω' (pre ++ [PathElem.loan]) w)
    (hnew : SharedSubtypeVT D Δ Γ w η)
    (hbelow : BC.SharedSubtype D Δ.toBC Γ η current)
    (htarget : BC.SharedSubtype D Δ.toBC Γ η target)
    (hα : BC.LftGe Γ (some a) a') (hβ : BC.LftLe Γ b b')
    (hp : BC.Compat D promise promise')
    (hf : BC.SharedSubtype D Δ.toBC Γ future future')
    (hl : ∀ Ξ, current.AllValidLifetimes Ξ → η.AllValidLifetimes Ξ)
    (hfr : ∀ Ξ, BCValueAllFrozenDeep Ξ current → BCValueAllFrozenDeep Ξ η) :
    ∃ xs, EnvRead Ω' pre (.resLoan res ℓ a₀ α p w vis b₀ β f (ts ++ xs)) ∧
      SharedSubtypeVT D Δ Γ (.resLoan res ℓ a₀ α p w vis b₀ β f (ts ++ xs))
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
  obtain ⟨view, hm, hα₀, hβ₀, hp₀, hc₀, hf₀⟩ :=
    hview.pending_current hwf.declsWf (Env.wellFormed_read_at hwf.bindingsWf hr hwf.declsWf)
      (hwf.allLive_read_selfref hr) ha
  obtain ⟨w', xs, hr'⟩ := hprep.preparation.read_resLoan hr
  cases (hr'.append (.resLoan rfl rfl (.base rfl rfl))).det hwread
  have hm' : view ∈ f :: (ts ++ xs) := by
    rcases List.mem_cons.mp hm with hv | hv
    · rw [hv]
      exact List.mem_cons_self
    · exact List.mem_cons_of_mem _ (List.mem_append_left _ hv)
  refine ⟨xs, hr', .resLoan rfl hα₀ hβ₀ hp₀ hnew hm'
      (.resLoan rfl rfl (.refl rfl) (.refl rfl) (.refl rfl) (.refl rfl) hf₀),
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
    (hinv : Env.SimInvariant D Δ Γ [] Ω)
    (hr : EnvRead Ω pre (.resLoan res ℓ a₀ α p v_c vis b₀ β f suffix))
    (hview : SharedSubtypeVT D Δ Γ (.resLoan res ℓ a₀ α p v_c vis b₀ β f suffix)
      (.resLoan (some a) promise (.adt T αs τs) b future))
    (hli : (BC.Value.resLoan (some a) promise (.adt T αs τs) b future).AllValidLifetimes Γ)
    (hsub : BC.SharedSubtype D Δ.toBC Γ
      (.resLoan (some a) promise (.adt T αs τs) b future)
      (.resLoan (some a') promise' (.adt T βs σs) b' future'))
    (ha' : BC.LftLive Γ a') (hT : D.HasTypeDecl T T_d) (hc : c < T_d.constructors.length)
    (hex : T_d.ctorExists c = [])
    (hp : PlaceEval (Γ.extend Ω.hidden []) Ω pre (.resLoan res ℓ a₀ α p v_c vis b₀ β f suffix)
      [] .immut (.adt T c cons αs_v τs_v vs ηs ζ φ) π)
    (hwrite : BC.Write (.resLoan (some a') promise' (.adt T βs σs) b' future')
      [BC.PathElem.loan] (.cons T c σs (T_d.fieldTypes c βs σs [])) σ') :
    ∃ Ω' w xs, Call.SupportedMatchPreparation D Δ Γ Ω Ω' ∧
      BC.SourceConstructorRefines D Γ
        (.resLoan (some a) promise (.adt T αs τs) b future)
        (.resLoan (some a) promise (.cons T c τs (T_d.fieldTypes c αs τs [])) b future) ∧
      BC.CurrentConstructorStep D Γ
        (.resLoan (some a) promise (.adt T αs τs) b future)
        (.resLoan (some a) promise (.cons T c τs (T_d.fieldTypes c αs τs [])) b future) ∧
      EnvRead Ω' pre (.resLoan res ℓ a₀ α p w vis b₀ β f (suffix ++ xs)) ∧
      SharedSubtypeVT D Δ Γ (.resLoan res ℓ a₀ α p w vis b₀ β f (suffix ++ xs))
        (.resLoan (some a) promise (.cons T c τs (T_d.fieldTypes c αs τs [])) b future) ∧
      BC.SharedSubtype D Δ.toBC Γ
        (.resLoan (some a) promise (.cons T c τs (T_d.fieldTypes c αs τs [])) b future)
        (.resLoan (some a) promise (.adt T αs τs) b future) ∧
      BC.SharedSubtype D Δ.toBC Γ
        (.resLoan (some a) promise (.cons T c τs (T_d.fieldTypes c αs τs [])) b future)
        σ' ∧
      (∀ Ξ, (BC.Value.resLoan (some a) promise (.adt T αs τs) b future).AllValidLifetimes Ξ →
        (BC.Value.resLoan (some a) promise (.cons T c τs (T_d.fieldTypes c αs τs [])) b future).AllValidLifetimes Ξ) ∧
      (∀ Ξ, BCValueAllFrozenDeep Ξ (.resLoan (some a) promise (.adt T αs τs) b future) →
        BCValueAllFrozenDeep Ξ (.resLoan (some a) promise (.cons T c τs (T_d.fieldTypes c αs τs [])) b future)) ∧
      Env.SimInvariant D Δ Γ [] Ω' ∧ Ω'.toBC = Ω.toBC := by
  obtain ⟨out, rfl, hchildWrite⟩ := hwrite.cons_inv
  have hout := hchildWrite.nil_inv
  subst out
  have hwf : Env.WellFormedAndLive D Δ Γ Ω := by
    simpa only [Env.consAnonList_nil] using hinv.core.wellFormedAndLive
  have hvw := Env.wellFormed_read_at hwf.bindingsWf hr hwf.declsWf
  have hvl := hwf.allLive_read_selfref hr
  obtain ⟨view, hm, hα₀, hβ₀, hp₀, hc₀, hf₀⟩ :=
    hview.pending_current hwf.declsWf hvw hvl (BC.LftLiveOptV_free.mp hli.unfoldStep.1)
  rw [coeLft_eq_map] at hc₀
  have hbn : ¬ BC.LftDead Γ b := fun hd => (hd.leDead hβ₀).not_live hvl.2.2.1
  obtain ⟨hα, hβ, hpromise, hcurrent, hfuture⟩ :=
    hsub.live_reserved_current hwf.declsWf (α := some a) (β := b) (β' := b') ha' hbn
  rw [coeLft_eq_map, coeLft_eq_map] at hcurrent
  have hpc : PlaceEval (Γ.extend Ω.hidden []) Ω (pre ++ [PathElem.loan]) v_c [] .immut
      (.adt T c cons αs_v τs_v vs ηs ζ φ) π := by
    cases hp with
    | enterReservedLoan hv hk hp => cases hv; exact hp
    | base hQ hv => cases hv
    | derefBox hv | derefMutBorrow hv | derefMutBorrowDerefCapa hv | derefPinnedMutBorrow hv
    | enterSharedLoan hv | enterFakeMutLoan hv | enterVirtualMutLoan hv
    | enterVirtualBottom hv
    | cyclicMutLoan hv | cyclicResBorrow hv | fieldTuple hv | fieldAdt hv
    | enterActivatedResLoan hv | enterActivatedResBorrow hv | ifThenElse hv => cases hv
  have hrchild := hr.append (Read.resLoan rfl rfl (.base rfl rfl))
  have hwc := hc₀.wellFormed hwf.declsWf hvw.2.2.2.1
  have hc₀H := (hwf.sharedRead_selfref hrchild).2.2 _ (by
      have h := hli.unfoldStep.2.2.2.1
      rwa [coeLft_eq_map] at h)
    (BC.Value.WellFormed.closed _ (hc₀.wellFormedWF hwf.declsWf hvw.2.2.2.1)) hc₀
  obtain ⟨Ω', w, hprep, hr', hnewH, hi, heq⟩ :=
    Call.prepare_shared_constructor_supported hinv hpc hrchild hT hex hc₀H
  have hnew := hnewH.mono (BC.Ctx.Le.extend_nil Γ Ω.hidden)
  obtain ⟨hbelow, htarget, hlife⟩ :=
    hcurrent.constructor_common_refinement_of_subtype hwf.declsWf hT hc hex
      (hc₀.wellFormedWF hwf.declsWf hvw.2.2.2.1)
  have hstep : BC.CurrentConstructorStep D Γ
      (.resLoan (some a) promise (.adt T αs τs) b future)
      (.resLoan (some a) promise (.cons T c τs (T_d.fieldTypes c αs τs [])) b future) :=
    ⟨T, T_d, c, αs, τs, [], [BC.PathElem.loan], hT, hc, hex,
      .enterReservedLoan (α := some a) (β := b) rfl (BC.LftLiveOptV_free.mp hli.unfoldStep.1)
        (.inr (.inl rfl)) rfl rfl (.base rfl (by rw [coeLft_eq_map]) rfl),
      .resLoan (α := some a) (β := b) rfl rfl rfl (.base rfl rfl)⟩
  have hco : BC.AccessCoherent D Δ.toBC Γ
      (.resLoan (some a) promise (.adt T αs τs) b future) :=
    hwf.accessCoherent hinv.borrowDepAcyclic hr hview
  rw [← coeLft_eq_map αs] at hbelow hlife
  obtain ⟨xs, hlift⟩ := hprep.lift_pending_current hinv hr hview
    (BC.LftLiveOptV_free.mp hli.unfoldStep.1) hr' hnew
    hbelow htarget hα hβ
    (hpromise (BC.Value.WellFormed.resLoan_iff.mp
      (hsub.wf_fwd hwf.declsWf (hview.wellFormedWF hwf.declsWf hvw))).2.2.1)
    hfuture hlife
      (fun Ξ h => by
        rw [coeLft_eq_map] at h
        exact h.constructor hwf.declsWf hT hc hex hwc)
  exact ⟨Ω', w, xs, hprep, .of_currentStep hstep hli hco
    (hview.wellFormedWF hwf.declsWf hvw), hstep, hlift⟩

end BorrowCheck.LLBCA

end
