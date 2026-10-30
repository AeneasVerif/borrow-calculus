module

public import BorrowCheck.LLBCA.Proofs.Sim.Refinement.Constructors.SourceConstructorRefines
public import BorrowCheck.LLBCA.Proofs.Sim.Refinement.Constructors.ConstructorPullback
public import BorrowCheck.LLBCA.Proofs.Typing.CoherentReservedCurrent
public import BorrowCheck.LLBCA.Proofs.Sim.Refinement.Constructors.CoherentConstructorView
public import BorrowCheck.LLBCA.Proofs.Typing.SharedCore
public import BorrowCheck.LLBCA.Proofs.Sim.Paths.SourceDepth
public import BorrowCheck.LLBCA.Proofs.Sim.Paths.BCUnfold
public import BorrowCheck.LLBCA.Proofs.Typing.WeakViewWellFormed

@[expose] public section

namespace BorrowCheck.BC

def SourceConstructorRefines.Pullback (D : DeclCtx) (Δ : TyVarCtx) (Γ : LftCtx)
    (base target : Value) : Prop :=
  ∀ {initial source : Value}, initial.WellFormed D Δ → initial.Closed →
    initial.AllValidLifetimes Γ → base.AllValidLifetimes Γ → base.Closed →
    source.AllValidLifetimes Γ → AccessCoherent D Δ Γ source → source.WellFormed D Δ →
    SharedSubtype D Δ Γ initial base → SharedSubtype D Δ Γ source initial →
    SharedSubtype D Δ Γ source target →
    ∃ ζ, SourceConstructorRefines D Γ initial ζ ∧ SharedSubtype D Δ Γ source ζ ∧
      SharedSubtype D Δ Γ ζ target

private theorem values_closed_mem :
    ∀ {τs : List Value}, Values.ClosedIn [] τs → ∀ τ ∈ τs, τ.Closed
  | [], _, _, hτ => by simp at hτ
  | σ :: σs, h, τ, hτ => by
      rcases List.mem_cons.mp hτ with rfl | hτ
      · exact h.1
      · exact values_closed_mem h.2 τ hτ

/-- The reserved current of a well-formed type is well formed. -/
theorem Value.reservedCurrent_wellFormed {D : DeclCtx} {Δ : TyVarCtx} :
    ∀ {source current : Value}, source.WellFormed D Δ → source.reservedCurrent = some current →
      current.WellFormed D Δ
  | .mutLoan _ c, _, h, he => reservedCurrent_wellFormed (Value.WellFormed.mutLoan_iff.mp h).1 he
  | .shrLoan _ c, _, h, he => reservedCurrent_wellFormed (Value.WellFormed.shrLoan_iff.mp h).1 he
  | .resLoan _ _ _ none f, _, h, he =>
      reservedCurrent_wellFormed (Value.WellFormed.resLoan_iff.mp h).2.2.2.2.1 he
  | .resLoan _ _ c (some _) _, _, h, he => by
      cases Option.some.inj he
      exact (Value.WellFormed.resLoan_iff.mp h).2.2.2.1
  | .lit _, _, _, he | .var _, _, _, he | .tuple _, _, _, he | .adt .., _, _, he
  | .cons .., _, _, he | .box _, _, _, he | .mutBorrow .., _, _, he | .shrBorrow .., _, _, he
  | .resBorrow .., _, _, he | .bot _, _, _, he | .symbolic .., _, _, he
  | .ifThenElse .., _, _, he | .fnPtr .., _, _, he => by simp [Value.reservedCurrent] at he

theorem SourceConstructorRefines.pullback_legacy
    {D : DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx} {base target : Value}
    (hD : D.WellFormed) (h : ConstructorRefines D base target) :
    Pullback D Δ Γ base target := by
  intro initial source hw hicl hli hlb hbc hls hco hsW hb hs ht
  obtain ⟨ζ, hc, hv, ht⟩ := hb.constructor_pullback hD hw hicl hli hlb hbc h hs ht hsW
  exact ⟨ζ, .legacy hc, hv, ht⟩

theorem SourceConstructorRefines.pullback_trans
    {D : DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx} {base middle target : Value}
    (hD : D.WellFormed)
    (h₀ : SourceConstructorRefines D Γ base middle)
    (h₁ : SourceConstructorRefines D Γ middle target)
    (ih₀ : Pullback D Δ Γ base middle) (ih₁ : Pullback D Δ Γ middle target) :
    Pullback D Δ Γ base target := by
  intro initial source hw hicl hli hlb hbc hls hco hsW hb hs ht
  have hwb : base.WellFormed D Δ := hb.wf_fwd hD hw
  have hwm := h₀.wellFormed hD hwb
  have hlm := (h₀.initial_supportRec hD hwb).1 Γ hlb
  obtain ⟨ζ₀, hc₀, hs₀, ht₀⟩ := ih₀ hw hicl hli hlb hbc hls hco hsW hb hs
    (.transRule ht (h₁.sharedSubtypeRec hD hwm))
  have hw₀ := hc₀.wellFormed hD hw
  have hcl₀ := ((hc₀.sharedSubtypeRec (Γ := Γ) hD hw).closed_iff hD).mpr hicl
  have hl₀ := (hc₀.initial_supportRec hD hw).1 Γ hli
  obtain ⟨ζ₁, hc₁, hs₁, ht₁⟩ := ih₁ hw₀ hcl₀ hl₀ hlm hwm.closed hls hco hsW ht₀ hs₀ ht
  exact ⟨ζ₁, .trans hc₀ hc₁, hs₁, ht₁⟩

theorem SourceConstructorRefines.pullback_reserved
    {D : DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx}
    {a b : Lifetime} {p f old new initial source : Value}
    (hD : D.WellFormed) (ha : LftLive Γ a) (hb : LftLiveOpt Γ (some b))
    (h : SourceConstructorRefines D Γ old new) (ih : Pullback D Δ Γ old new)
    (hw : initial.WellFormed D Δ) (hicl : initial.Closed) (hli : initial.AllValidLifetimes Γ)
    (hlb : (Value.resLoan (some a) p old (some b) f).AllValidLifetimes Γ)
    (hbc : (Value.resLoan (some a) p old (some b) f).Closed)
    (hls : source.AllValidLifetimes Γ) (hco : AccessCoherent D Δ Γ source) (hsW : source.WellFormed D Δ)
    (hbase : SharedSubtype D Δ Γ initial (.resLoan (some a) p old (some b) f))
    (hold : SharedSubtype D Δ Γ source initial)
    (hnew : SharedSubtype D Δ Γ source (.resLoan (some a) p new (some b) f)) :
    ∃ ζ, SourceConstructorRefines D Γ initial ζ ∧ SharedSubtype D Δ Γ source ζ ∧
      SharedSubtype D Δ Γ ζ (.resLoan (some a) p new (some b) f) := by
  have hci : AccessCoherent D Δ Γ initial := hco.mono hold
  rcases hbase.live_reserved_source hD (β := some b) ha with ⟨α, p₀, c₀, β, f₀, rfl⟩ | hml | hsl
  · cases β with
    | none =>
        have hαn := hci.resLoan_empty_observer_var hli hicl.1
        cases α with
        | some α => simp at hαn
        | none =>
        have hh := Value.WellFormed.resLoan_iff.mp hw
        have forward : SharedSubtype D Δ Γ (.resLoan none p₀ c₀ none f₀) f₀ :=
          .transRule (.sharedResLoanActivate rfl (α := none) (β := none) rfl rfl .empty hh.1
              (hh.1.symm.trans hh.2.1))
            (.mutLoanDeadLeft (α := none) rfl rfl (by decide) .empty (.refl rfl))
        have backward : SharedSubtype D Δ Γ f₀ (.resLoan none p₀ c₀ none f₀) :=
          .transRule (.sharedMutLoanRight rfl (α := none) rfl rfl (.refl rfl))
            (.resLoanDeadRight (α := none) (β := none) rfl rfl (by decide) .empty hh.1
              (hh.1.symm.trans hh.2.1))
        obtain ⟨ζ, hc, hs, ht⟩ :=
          pullback_reserved hD ha hb h ih hh.2.2.2.2.1 hicl.2.2.2.2 hli.unfoldStep.2.2.2.2 hlb
            hbc hls hco hsW (.transRule backward hbase) (.transRule hold forward) hnew
        have hζ := hc.sharedSubtypeRec hD hh.2.2.2.2.1
        have hcompat := hζ.toCompatRec_target hD hh.2.2.2.2.1.toL
        have hwrapped := hc.resLoanFuture (a := none) (p := p₀) (c := c₀)
        have hwrappedW := hwrapped.wellFormed hD hw
        exact ⟨_, hwrapped, .transRule
          (.sharedMutLoanRight rfl (α := none) rfl rfl (hs.mono (Ctx.Le.kill_self Γ none)))
          (.resLoanDeadRight (α := none) (β := none) rfl rfl (by decide) .empty hh.1
            (hh.1.symm.trans (hh.2.1.trans hcompat.symm))),
          .transRule ((InitialLoanPath.resLoan (α := none) (β := none) rfl .empty
            (.refl rfl)).toShared hwrappedW) ht⟩
    | some β =>
        have hn : ¬ LftDead Γ (some β) :=
          LftLiveOpt.not_dead (LftLiveOptV_free.mp hli.unfoldStep.2.1)
        obtain ⟨hα, hβ, hp, hc₀, hf⟩ := hbase.live_reserved_current hD (β' := some b) ha hn
        cases α with
        | none => exact ((LftDead.empty.leDead hα).not_live ha).elim
        | some α =>
            obtain ⟨s, he, hdepth, hsw, hsl, hsc, hs, rebuild⟩ :=
              hold.coherent_reserved_current (b := some β) hD hsW hls hco
                (LftLiveOptV_free.mp hli.unfoldStep.1)
            obtain ⟨s', he', hdepth', hsw', hsl', hsc', hs', rebuild'⟩ :=
              hnew.coherent_reserved_current (b := some b) hD hsW hls hco ha
            cases Option.some.inj (he.symm.trans he')
            obtain ⟨ζ, hζ, hsource, htarget⟩ :=
              ih (Value.WellFormed.resLoan_iff.mp hw).2.2.2.1 hicl.2.2.1 hli.unfoldStep.2.2.2.1
                hlb.unfoldStep.2.2.2.1 hbc.2.2.1 hsl hsc
                (Value.reservedCurrent_wellFormed hsW he) hc₀ hs hs'
            exact ⟨_, .resLoanCurrent (LftLiveOptV_free.mp hli.unfoldStep.1)
                (LftLiveOptV_free.mp hli.unfoldStep.2.1) hζ, rebuild ζ hsource,
              .sharedResLoan rfl rfl rfl hα hβ
                (hp (Value.WellFormed.resLoan_iff.mp (hbase.wf_fwd hD hw)).2.2.1)
                htarget.of_empty_alpha hf⟩
  · obtain ⟨α, child, rfl⟩ := hml
    have hd : LftDead Γ α := by
      by_contra hn
      have blocked : LLBCA.SharedReservedRoot D Δ Γ false none (.tuple []) (.mutLoan α child) :=
        fun hd => (hn (by rwa [LftVar.toFree?_monadLift] at hd)).elim
      have ho := LLBCA.SharedReservedRoot.transport hbase blocked
      rcases ho.1 with hd | ho
      · exact hd.not_live ha
      · cases ho.1
    cases α with
    | some α => exact (LftLiveOpt.not_dead (LftLiveOptV_free.mp hli.unfoldStep.1) hd).elim
    | none =>
        obtain ⟨ζ, hc, hs, ht⟩ := pullback_reserved hD ha hb h ih
          (Value.WellFormed.mutLoan_iff.mp hw).1 hicl.2 hli.unfoldStep.2 hlb hbc hls hco hsW
          (.transRule (.sharedMutLoanRight rfl (α := none) rfl rfl (.refl rfl)) hbase)
          (.transRule hold (.mutLoanDeadLeft (α := none) rfl rfl (by decide) .empty (.refl rfl)))
              hnew
        exact ⟨_, .mutLoan hc, .sharedMutLoanRight rfl (α := none) rfl rfl
            (hs.mono (Ctx.Le.kill_self Γ none)),
          .mutLoanDeadLeft (α := none) rfl rfl (by decide) .empty ht⟩
  · obtain ⟨α, child, rfl⟩ := hsl
    obtain ⟨ζ, hc, hs, ht⟩ := pullback_reserved hD ha hb h ih
      (Value.WellFormed.shrLoan_iff.mp hw).1 hicl.2 hli.unfoldStep.2 hlb hbc hls hco hsW
      (.transRule (.shrLoanRight rfl rfl (.refl rfl)) hbase)
      (.transRule hold (.sharedShrLoanLeft rfl rfl rfl (.refl rfl))) hnew
    exact ⟨_, .shrLoan hc, .shrLoanRight rfl rfl hs.of_empty_alpha, .sharedShrLoanLeft rfl rfl rfl
        ht⟩
termination_by sizeOf initial

private theorem pullback_initial_loans
    {D : DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx} {base target initial source : Value}
    (hD : D.WellFormed) (hhead : base.ConstructorHead)
    (direct : ∀ {initial source : Value}, initial.WellFormed D Δ → initial.Closed →
      initial.AllValidLifetimes Γ → base.AllValidLifetimes Γ → base.Closed →
      source.AllValidLifetimes Γ → AccessCoherent D Δ Γ source → source.WellFormed D Δ →
      SharedSubtype D Δ Γ initial base → SharedSubtype D Δ Γ source initial →
      SharedSubtype D Δ Γ source target →
      (∀ α c, initial ≠ .mutLoan α c) →
      (∀ α c, initial ≠ .shrLoan α c) →
      (∀ α p c β f, initial ≠ .resLoan α p c β f) →
      ∃ ζ, SourceConstructorRefines D Γ initial ζ ∧ SharedSubtype D Δ Γ source ζ ∧
        SharedSubtype D Δ Γ ζ target)
    (hw : initial.WellFormed D Δ) (hicl : initial.Closed) (hli : initial.AllValidLifetimes Γ)
    (hlb : base.AllValidLifetimes Γ) (hbc : base.Closed)
    (hls : source.AllValidLifetimes Γ)
    (hco : AccessCoherent D Δ Γ source) (hsW : source.WellFormed D Δ)
    (hbase : SharedSubtype D Δ Γ initial base) (hold : SharedSubtype D Δ Γ source initial)
    (hnew : SharedSubtype D Δ Γ source target) :
    ∃ ζ, SourceConstructorRefines D Γ initial ζ ∧ SharedSubtype D Δ Γ source ζ ∧
      SharedSubtype D Δ Γ ζ target := by
  classical
  by_cases hm : ∃ α c, initial = .mutLoan α c
  · obtain ⟨α, c, rfl⟩ := hm
    have hd := hbase.constructor_mutLoan_dead rfl hlb hhead
    rcases α with _ | ⟨α⟩ | b
    · obtain ⟨ζ, hc, hs, ht⟩ := pullback_initial_loans hD hhead direct
        (Value.WellFormed.mutLoan_iff.mp hw).1 hicl.2 hli.unfoldStep.2 hlb hbc hls hco hsW
        (.transRule (.sharedMutLoanRight rfl (α := none) rfl rfl (.refl rfl)) hbase)
        (.transRule hold (.mutLoanDeadLeft (α := none) rfl rfl (by decide) .empty (.refl rfl))) hnew
      exact ⟨_, .mutLoan hc, .sharedMutLoanRight rfl (α := none) rfl rfl
          (hs.mono (Ctx.Le.kill_self Γ none)),
        .mutLoanDeadLeft (α := none) rfl rfl (by decide) .empty ht⟩
    · exact (LftLiveOpt.not_dead (LftLiveOptV_free.mp hli.unfoldStep.1) hd).elim
    · exact (LftLiveOptV_bound hli.unfoldStep.1).elim
  by_cases hsl : ∃ α c, initial = .shrLoan α c
  · obtain ⟨α, c, rfl⟩ := hsl
    obtain ⟨a₀, rfl⟩ := LftVar.exists_monadLift_of_closed hicl.1
    obtain ⟨ζ, hc, hs, ht⟩ := pullback_initial_loans hD hhead direct
      (Value.WellFormed.shrLoan_iff.mp hw).1 hicl.2 hli.unfoldStep.2 hlb hbc hls hco hsW
      (.transRule (.shrLoanRight rfl rfl (.refl rfl)) hbase)
      (.transRule hold (.sharedShrLoanLeft rfl rfl rfl (.refl rfl))) hnew
    exact ⟨_, .shrLoan hc, .shrLoanRight rfl rfl hs.of_empty_alpha, .sharedShrLoanLeft rfl rfl rfl
        ht⟩
  by_cases hrl : ∃ α p c β f, initial = .resLoan α p c β f
  · obtain ⟨α, p, c, β, f, rfl⟩ := hrl
    have hd := hbase.constructor_resLoan_dead rfl hlb hhead
    rcases β with _ | ⟨β⟩ | b
    · have hci : AccessCoherent D Δ Γ (.resLoan α p c none f) := hco.mono hold
      obtain rfl := hci.resLoan_empty_observer_var hli hicl.1
      have hh := Value.WellFormed.resLoan_iff.mp hw
      have forward : SharedSubtype D Δ Γ (.resLoan none p c none f) f :=
        (InitialLoanPath.resLoan (α := none) (β := none) rfl .empty (.refl rfl)).toShared hw
      have backward : SharedSubtype D Δ Γ f (.resLoan none p c none f) :=
        .transRule (.sharedMutLoanRight rfl (α := none) rfl rfl (.refl rfl))
          (.resLoanDeadRight (α := none) (β := none) rfl rfl (by decide) .empty hh.1
            (hh.1.symm.trans hh.2.1))
      obtain ⟨ζ, hc, hs, ht⟩ := pullback_initial_loans hD hhead direct
        hh.2.2.2.2.1 hicl.2.2.2.2 hli.unfoldStep.2.2.2.2 hlb hbc hls hco hsW
        (.transRule backward hbase) (.transRule hold forward) hnew
      have hζ := hc.sharedSubtypeRec hD hh.2.2.2.2.1
      have hcompat := hζ.toCompatRec_target hD hh.2.2.2.2.1.toL
      have hwrapped := hc.resLoanFuture (a := none) (p := p) (c := c)
      have hww := hwrapped.wellFormed hD hw
      exact ⟨_, hwrapped, .transRule
          (.sharedMutLoanRight rfl (α := none) rfl rfl (hs.mono (Ctx.Le.kill_self Γ none)))
        (.resLoanDeadRight (α := none) (β := none) rfl rfl (by decide) .empty hh.1
          (hh.1.symm.trans (hh.2.1.trans hcompat.symm))),
        .transRule ((InitialLoanPath.resLoan (α := none) (β := none) rfl .empty
          (.refl rfl)).toShared hww) ht⟩
    · exact (LftLiveOpt.not_dead (LftLiveOptV_free.mp hli.unfoldStep.2.1) hd).elim
    · exact (LftLiveOptV_bound hli.unfoldStep.2.1).elim
  exact direct hw hicl hli hlb hbc hls hco hsW hbase hold hnew
    (by simpa only [not_exists] using hm) (by simpa only [not_exists] using hsl)
    (by simpa only [not_exists] using hrl)
termination_by sizeOf initial

theorem SourceConstructorRefines.pullback_box
    {D : DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx} {old new : Value}
    (hD : D.WellFormed) (ih : Pullback D Δ Γ old new) :
    Pullback D Δ Γ (.box old) (.box new) := by
  intro initial source hw hicl hli hlb hbc hls hco hsW hbase hold hnew
  apply pullback_initial_loans (base := .box old) hD trivial ?_ hw hicl hli hlb hbc hls hco hsW hbase hold hnew
  intro initial source hw hicl hli hlb hbc hls hco hsW hbase hold hnew hm hsl hrl
  obtain ⟨i, rfl, hb⟩ := hbase.box_source hm hsl hrl
  obtain ⟨s, he, hn, hs⟩ := hold.box_source_view hsW
  obtain ⟨s', he', hn', hs'⟩ := hnew.box_source_view hsW
  cases Value.box.inj (he.symm.trans he')
  have hslive := Value.accessHead_allLive hls
  rw [he] at hslive
  rw [Value.AllValidLifetimes_box] at hslive hli hlb
  have hsc : AccessCoherent D Δ Γ (.box s) := hco.mono hn
  obtain ⟨ζ, hc, hv, ht⟩ := ih (Value.WellFormed.box_iff.mp hw) hicl
    hli hlb hbc hslive hsc.box (Value.WellFormed.box_iff.mp (hn.wf_fwd hD hsW)) hb hs hs'
  exact ⟨_, .box hc, .transRule hn (.box rfl rfl hv), .box rfl rfl ht⟩


theorem accessHead_borrowCurrent (v : Value) :
    (accessHead v).borrowCurrent = v.borrowCurrent := by
  cases v with
  | mutLoan α c | shrLoan α c => exact accessHead_borrowCurrent c
  | resLoan α p c β f => exact accessHead_borrowCurrent f
  | lit | symbolic | ifThenElse | var | tuple | mutBorrow | shrBorrow | resBorrow
  | box | adt | cons | bot | fnPtr => rfl

theorem SourceConstructorRefines.pullback_mutBorrow
    {D : DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx} {a : Lifetime} {p old new : Value}
    (hD : D.WellFormed) (ih : Pullback D Δ Γ old new) :
    Pullback D Δ Γ (.mutBorrow (some a) p old) (.mutBorrow (some a) p new) := by
  intro initial source hw hicl hli hlb hbc hls hco hsW hbase hold hnew
  apply pullback_initial_loans (base := .mutBorrow (some a) p old)
    hD trivial ?_ hw hicl hli hlb hbc hls hco hsW hbase hold hnew
  intro initial source hw hicl hli hlb hbc hls hco hsW hbase hold hnew hm hsl hrl
  classical
  have hslc : source.LCv [] := Value.ClosedIn.toLCv ((hold.closed_iff hD).mpr hicl)
  by_cases hrb : ∃ α p β f, initial = .resBorrow α p β f
  · obtain ⟨α, p₀, β, f₀, rfl⟩ := hrb
    obtain ⟨a₁, rfl⟩ := LftVar.exists_monadLift_of_closed hicl.1
    obtain ⟨b₁, rfl⟩ := LftVar.exists_monadLift_of_closed hicl.2.2.1
    obtain ⟨hd, hβ, hf, hp⟩ := hbase.resBorrow_view (LftLiveOptV_free.mp hlb.unfoldStep.1)
    cases a₁ with
    | some α => exact (LftLiveOpt.not_dead (LftLiveOptV_free.mp hli.unfoldStep.1) hd).elim
    | none =>
        cases b₁ with
        | none =>
            exact ((LftDead.empty.leDead hβ).not_live (LftLiveOptV_free.mp hlb.unfoldStep.1)).elim
        | some β =>
            obtain ⟨s, he, hs, rebuild⟩ :=
              hold.resBorrow_initial_projectionRec hD hsW hslc
              (LftLiveOptV_free.mp hli.unfoldStep.2.1)
            obtain ⟨s', he', hs'⟩ := hnew.borrowCurrent (LftLiveOptV_free.mp hlb.unfoldStep.1)
            cases Option.some.inj (he.symm.trans he')
            have hslive := Value.borrowCurrent_allValid hls he
            have hview : SharedSubtype D Δ Γ source (.mutBorrow (some β) f₀ p₀) :=
              .transRule hold (.resBorrowActivate (α := none) (β := some β) rfl rfl (by decide)
                  .empty)
            obtain ⟨γ, q, x, hhead, hn, hγ, hq, hx⟩ :=
              hview.mutBorrow_source_view hsW (LftLiveOptV_free.mp hli.unfoldStep.2.1)
            have heq : some x = some s := by
              simpa only [hhead, Value.borrowCurrent] using
                (accessHead_borrowCurrent source).trans he
            cases Option.some.inj heq
            have hheadLive := Value.accessHead_allLive hls
            rw [hhead] at hheadLive
            have hcmb : AccessCoherent D Δ Γ (.mutBorrow (some γ) q s) := hco.mono hn
            have hsc : AccessCoherent D Δ Γ s :=
              hcmb.mutBorrow hheadLive
            obtain ⟨ζ, hc, hv, ht⟩ := ih (Value.WellFormed.resBorrow_iff.mp hw).2.1 hicl.2.1
              hli.unfoldStep.2.2.1 hlb.unfoldStep.2.2 hbc.2.2 hslive hsc
              (Value.borrowCurrent_wellFormed hsW he) hp hs hs'
            exact ⟨_, .resBorrowCurrent hc, rebuild ζ hv,
              .transRule (.resBorrowActivate (α := none) (β := some β) rfl rfl (by decide) .empty)
                (.mutBorrow rfl rfl hβ hf ht.of_empty_alpha)⟩
  have hrb : ∀ α p β f, initial ≠ .resBorrow α p β f := by simpa only [not_exists] using hrb
  obtain ⟨α, q, i, rfl, hα, hp, hb⟩ :=
    hbase.mutBorrow_source (LftLiveOpt.not_dead (LftLiveOptV_free.mp hlb.unfoldStep.1)) hm hsl hrl hrb
  obtain ⟨β, r, s, he, hn, hβ, hq, hs⟩ := hold.mutBorrow_source_view hsW
    (LftLiveOptV_free.mp hli.unfoldStep.1)
  obtain ⟨β', r', s', he', hn', hβ', hq', hs'⟩ := hnew.mutBorrow_source_view hsW (LftLiveOptV_free.mp hlb.unfoldStep.1)
  obtain ⟨heβ, rfl, rfl⟩ := Value.mutBorrow.inj (he.symm.trans he')
  cases Option.some.inj heβ
  have hslive := Value.accessHead_allLive hls
  rw [he] at hslive
  have hsc : AccessCoherent D Δ Γ (.mutBorrow (some β) r s) := hco.mono hn
  obtain ⟨ζ, hc, hv, ht⟩ := ih (Value.WellFormed.mutBorrow_iff.mp hw).2.2.1 hicl.2.2
    hli.unfoldStep.2.2 hlb.unfoldStep.2.2 hbc.2.2 hslive.unfoldStep.2.2
    (hsc.mutBorrow hslive)
    (Value.WellFormed.mutBorrow_iff.mp (hn.wf_fwd hD hsW)).2.2.1 hb hs hs'
  exact ⟨_, .mutBorrow hc,
    .transRule hn (.mutBorrow rfl rfl hβ hq
        hv.of_empty_alpha),
    .mutBorrow rfl rfl hα hp
        ht.of_empty_alpha⟩

theorem SourceConstructorRefines.pullback_shrBorrow
    {D : DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx} {a : Lifetime} {old new : Value}
    (hD : D.WellFormed) (ih : Pullback D Δ Γ old new) :
    Pullback D Δ Γ (.shrBorrow (some a) old) (.shrBorrow (some a) new) := by
  intro initial source hw hicl hli hlb hbc hls hco hsW hbase hold hnew
  apply pullback_initial_loans (base := .shrBorrow (some a) old)
    hD trivial ?_ hw hicl hli hlb hbc hls hco hsW hbase hold hnew
  intro initial source hw hicl hli hlb hbc hls hco hsW hbase hold hnew hm hsl hrl
  obtain ⟨α, i, rfl, hα, hb⟩ :=
    hbase.shrBorrow_source (LftLiveOpt.not_dead (LftLiveOptV_free.mp hlb.unfoldStep.1)) hm hsl hrl
  obtain ⟨β, s, he, hn, hβ, hs⟩ := hold.shrBorrow_source_view hsW
    (LftLiveOptV_free.mp hli.unfoldStep.1)
  obtain ⟨β', s', he', hn', hβ', hs'⟩ := hnew.shrBorrow_source_view hsW (LftLiveOptV_free.mp hlb.unfoldStep.1)
  obtain ⟨heβ, rfl⟩ := Value.shrBorrow.inj (he.symm.trans he')
  cases Option.some.inj heβ
  have hslive := Value.accessHead_allLive hls
  rw [he] at hslive
  have hsc : AccessCoherent D Δ Γ (.shrBorrow (some β) s) := hco.mono hn
  obtain ⟨ζ, hc, hv, ht⟩ := ih (Value.WellFormed.shrBorrow_iff.mp hw).1 hicl.2
    hli.unfoldStep.2 hlb.unfoldStep.2 hbc.2 hslive.unfoldStep.2 (hsc.shrBorrow hslive)
    (Value.WellFormed.shrBorrow_iff.mp (hn.wf_fwd hD hsW)).1 hb hs hs'
  exact ⟨_, .shrBorrow hc, .transRule hn (.shrBorrow rfl rfl hβ hv),
    .shrBorrow rfl rfl hα ht⟩

theorem SourceConstructorRefines.pullback_mutLoan
    {D : DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx} {old new : Value}
    (ih : Pullback D Δ Γ old new) :
    Pullback D Δ Γ (.mutLoan none old) (.mutLoan none new) := by
  intro initial source hw hicl hli hlb hbc hls hco hsW hbase hold hnew
  obtain ⟨ζ, hc, hv, ht⟩ := ih hw hicl hli hlb.unfoldStep.2 hbc.2 hls hco hsW
    (.transRule hbase (.mutLoanDeadLeft (α := none) rfl rfl (by decide) .empty (.refl rfl))) hold
    (.transRule hnew (.mutLoanDeadLeft (α := none) rfl rfl (by decide) .empty (.refl rfl)))
  exact ⟨ζ, hc, hv, .sharedMutLoanRight rfl (α := none) rfl rfl (ht.mono (Ctx.Le.kill_self Γ none))⟩

theorem SourceConstructorRefines.pullback_shrLoan
    {D : DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx} {a : Option LftVar} {old new : Value}
    (ih : Pullback D Δ Γ old new) :
    Pullback D Δ Γ (.shrLoan a old) (.shrLoan a new) := by
  intro initial source hw hicl hli hlb hbc hls hco hsW hbase hold hnew
  obtain ⟨a₀, rfl⟩ := LftVar.exists_monadLift_of_closed hbc.1
  obtain ⟨ζ, hc, hv, ht⟩ := ih hw hicl hli hlb.unfoldStep.2 hbc.2 hls hco hsW
    (.transRule hbase (.sharedShrLoanLeft rfl rfl rfl (.refl rfl))) hold
    (.transRule hnew (.sharedShrLoanLeft rfl rfl rfl (.refl rfl)))
  exact ⟨ζ, hc, hv, .shrLoanRight rfl rfl ht.of_empty_alpha⟩

theorem SourceConstructorRefines.pullback_resLoanFuture
    {D : DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx} {a : Option LftVar} {p c old new : Value}
    (hD : D.WellFormed) (h : SourceConstructorRefines D Γ old new)
    (ih : Pullback D Δ Γ old new) :
    Pullback D Δ Γ (.resLoan a p c none old) (.resLoan a p c none new) := by
  intro initial source hw hicl hli hlb hbc hls hco hsW hbase hold hnew
  have hcb : AccessCoherent D Δ Γ (.resLoan a p c none old) := hco.mono (.transRule hold hbase)
  obtain rfl := hcb.resLoan_empty_observer_var hlb hbc.1
  have hwb : (Value.resLoan none p c none old).WellFormed D Δ := hbase.wf_fwd hD hw
  have hwt := (h.resLoanFuture (a := none) (p := p) (c := c)).wellFormed hD hwb
  obtain ⟨ζ, hc, hv, ht⟩ := ih hw hicl hli hlb.unfoldStep.2.2.2.2 hbc.2.2.2.2 hls hco hsW
    (.transRule hbase ((InitialLoanPath.resLoan (α := none) (β := none) rfl .empty
      (.refl rfl)).toShared hwb)) hold
    (.transRule hnew ((InitialLoanPath.resLoan (α := none) (β := none) rfl .empty
      (.refl rfl)).toShared hwt))
  have hh := Value.WellFormed.resLoan_iff.mp hwt
  exact ⟨ζ, hc, hv, .transRule
    (.sharedMutLoanRight rfl (α := none) rfl rfl (ht.mono (Ctx.Le.kill_self Γ none)))
    (.resLoanDeadRight (α := none) (β := none) rfl rfl (by decide) .empty hh.1 (hh.1.symm.trans
        hh.2.1))⟩

theorem SourceConstructorRefines.pullback_resBorrowCurrent
    {D : DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx} {b : LftVar} {f old new : Value}
    (hD : D.WellFormed) (ih : Pullback D Δ Γ old new) :
    Pullback D Δ Γ (.resBorrow none old (some b) f) (.resBorrow none new (some b) f) := by
  intro initial source hw hicl hli hlb hbc hls hco hsW hbase hold hnew
  obtain ⟨b, rfl⟩ := LftVar.free_of_LC_nil hbc.2.2.1
  obtain ⟨ζ, hc, hv, ht⟩ := pullback_mutBorrow (p := f) hD ih hw hicl hli
    (BC.Value.AllValidLifetimes.ofUnfoldStep ⟨hlb.unfoldStep.2.1, hlb.unfoldStep.2.2.2, hlb.unfoldStep.2.2.1⟩) ⟨hbc.2.2.1, hbc.2.2.2, hbc.2.1⟩ hls hco hsW
    (.transRule hbase (.resBorrowActivate (α := none) (β := some b) rfl rfl (by decide) .empty))
        hold
    (.transRule hnew (.resBorrowActivate (α := none) (β := some b) rfl rfl (by decide) .empty))
  exact ⟨ζ, hc, hv, .transRule ht (.resBorrowRight (α := none) (β := some b) rfl rfl)⟩

theorem SourceConstructorRefines.pullback_tuple
    {D : DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx} {vs : List Value} {i : Nat} {new : Value}
    (hD : D.WellFormed) (hi : i < vs.length) (ih : Pullback D Δ Γ vs[i] new) :
    Pullback D Δ Γ (.tuple vs) (.tuple (vs.set i new)) := by
  intro initial source hw hicl hli hlb hbc hls hco hsW hbase hold hnew
  apply pullback_initial_loans (base := .tuple vs)
    hD trivial ?_ hw hicl hli hlb hbc hls hco hsW hbase hold hnew
  intro initial source hw hicl hli hlb hbc hls hco hsW hbase hold hnew hm hsl hrl
  obtain ⟨is, rfl, hlen, hb⟩ := hbase.tuple_source hm hsl hrl
  obtain ⟨ss, he, hn, hs⟩ := hold.tuple_source_view hsW
  obtain ⟨ss', he', hn', hs'⟩ := hnew.tuple_source_view hsW
  cases Value.tuple.inj (he.symm.trans he')
  have hlenS := hs.length_eq
  have hii : i < is.length := by omega
  have his : i < ss.length := by omega
  have hslive := Value.accessHead_allLive hls
  rw [he] at hslive
  have hsc : AccessCoherent D Δ Γ (.tuple ss) := hco.mono hn
  have hnewi : SharedSubtype D Δ Γ ss[i] new := by
    simpa only [List.get_eq_getElem, List.getElem_set_self] using
      hs'.get (i := i) his (by simpa using hi)
  obtain ⟨ζ, hc, hv, ht⟩ := ih
    ((Value.WellFormed.tuple_iff.mp hw) _ (List.getElem_mem hii))
    (values_closed_mem hicl _ (List.getElem_mem hii))
    (Values.AllValidLifetimes.getElem hli.unfoldStep i hii)
    (Values.AllValidLifetimes.getElem hlb.unfoldStep i hi)
    (Values.LC_iff.mp hbc _ (List.getElem_mem hi))
    (Values.AllValidLifetimes.getElem hslive.unfoldStep i his)
    (hsc.tuple_field his hslive.unfoldStep)
    (Value.WellFormed.tuple_iff.mp (hn.wf_fwd hD hsW) _ (List.getElem_mem his))
    (hb i hii) (hs.get (i := i) his hii) hnewi
  refine ⟨_, .tuple_at hii hc, .transRule hn
    (.tuple rfl rfl (by simpa using hlenS) ?_),
    .tuple rfl rfl (by simpa using hlen) (SharedSubtype.set_pair hlen hb ht)⟩
  intro j hj
  by_cases hij : i = j
  · subst j
    simpa only [List.getElem_set_self] using hv
  · simp only [List.getElem_set, if_neg hij]
    exact hs.get hj (by omega)

theorem SourceConstructorRefines.pullback_cons
    {D : DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx} {T : String} {n : Nat}
    {args vs : List Value} {i : Nat} {new : Value}
    (hD : D.WellFormed) (hi : i < vs.length) (ih : Pullback D Δ Γ vs[i] new) :
    Pullback D Δ Γ (.cons T n args vs) (.cons T n args (vs.set i new)) := by
  intro initial source hw hicl hli hlb hbc hls hco hsW hbase hold hnew
  apply pullback_initial_loans (base := .cons T n args vs)
    hD trivial ?_ hw hicl hli hlb hbc hls hco hsW hbase hold hnew
  intro initial source hw hicl hli hlb hbc hls hco hsW hbase hold hnew hm hsl hrl
  have finish {is iargs : List Value}
      (hcinit : ConstructorRefines D initial (.cons T n iargs is))
      (hforward : SharedSubtype D Δ Γ initial (.cons T n iargs is))
      (hbackward : SharedSubtype D Δ Γ (.cons T n iargs is) initial)
      (hlin : (Value.cons T n iargs is).AllValidLifetimes Γ) :
      ∃ ζ, SourceConstructorRefines D Γ initial ζ ∧ SharedSubtype D Δ Γ source ζ ∧
        SharedSubtype D Δ Γ ζ (.cons T n args (vs.set i new)) := by
    have hwin := hcinit.wellFormed hD hw
    have hicl' := ((hcinit.sharedSubtypeRec (Γ := Γ) hD hw).closed_iff hD).mpr hicl
    have hbase' : BC.SharedSubtype _ _ _ _ _ := SubtypeM.transRule hbackward hbase
    have hold' : BC.SharedSubtype _ _ _ _ _ := SubtypeM.transRule hold hforward
    obtain ⟨_, _, hbargs, hbfields⟩ := hbase'.cons_components hD hwin
    have hscl : source.Closed := (hold.closed_iff hD).mpr hicl
    have hwsF := hsW
    obtain ⟨sargs, ss, hsf, hsb, hslive⟩ :=
      hold'.coherent_cons_viewRec hD hwsF hscl hls hco hlin
    have hswn := hsf.wf_fwd hD hwsF
    have hswcl := (hsf.closed_iff hD).mp hscl
    obtain ⟨_, _, hsargs, hsfields⟩ :=
      (show BC.SharedSubtype _ _ _ _ _ from SubtypeM.transRule hsb hold').cons_components hD hswn
    obtain ⟨_, _, hnargs, hnfields⟩ :=
      (show BC.SharedSubtype _ _ _ _ _ from SubtypeM.transRule hsb hnew).cons_components hD hswn
    have hlenI := hbfields.length_eq
    have hlenS := hsfields.length_eq
    have hii : i < is.length := by omega
    have his : i < ss.length := by omega
    have hsc : AccessCoherent D Δ Γ (.cons T n sargs ss) := hco.mono hsf
    have hn : SharedSubtype D Δ Γ ss[i] new := by
      simpa only [List.get_eq_getElem, List.getElem_set_self] using
        hnfields.get (i := i) his (by simpa using hi)
    obtain ⟨ζ, hc, hv, ht⟩ := ih
      ((Value.WellFormed.cons_iff.mp hwin).2.2 _ (List.getElem_mem hii))
      (values_closed_mem hicl'.2 _ (List.getElem_mem hii))
      (Values.AllValidLifetimes.getElem hlin.unfoldStep i hii)
      (Values.AllValidLifetimes.getElem hlb.unfoldStep i hi)
      (Values.LC_iff.mp hbc.2 _ (List.getElem_mem hi))
      (Values.AllValidLifetimes.getElem hslive.unfoldStep i his)
      (hsc.cons_field his hslive.unfoldStep)
      ((Value.WellFormed.cons_iff.mp hswn).2.2 _ (List.getElem_mem his))
      (hbfields.get (i := i) hii hi)
      (hsfields.get (i := i) his hii) hn
    have hargsS := hsargs.length_eq
    have hargsI := hbargs.length_eq
    refine ⟨_, .trans (.legacy hcinit) (.cons_at hii hc),
      .transRule hsf (.cons rfl rfl hargsS (fun j hj => hsargs.get hj (by omega))
        (by simpa using hlenS) ?_),
      .cons rfl rfl hargsI (fun j hj => hbargs.get hj (by omega))
        (by simpa using hlenI)
        (SharedSubtype.set_pair hlenI (fun j hj => hbfields.get hj (by omega)) ht)⟩
    intro j hj
    by_cases hij : i = j
    · subst j
      simpa only [List.getElem_set_self] using hv
    · simp only [List.getElem_set, if_neg hij]
      exact hsfields.get hj (by omega)
  rcases hbase.cons_source_head hm hsl with hadt | hcons | hreserved
  · obtain ⟨U, as, ts, rfl⟩ := hadt
    obtain ⟨as, rfl⟩ := LftVar.exists_map_ofOpt_of_closed hicl.1
    obtain ⟨rfl, Td, hT, hone, rfl, hex, hargs, hfields⟩ :=
      hbase.folded_cons_components hD hw
    have hlen : as.length = Td.lifetimes.length := by
      obtain ⟨⟨Td', hd, hα, hτ⟩, hts⟩ := Value.WellFormedL.adt_iff.mp hw.toL
      cases hT.unique hd
      simpa only [List.length_map] using hα.symm
    have hforward : SharedSubtype D Δ Γ (.adt U (as.map LftVar.ofOpt) ts)
        (.cons U 0 ts (Td.fieldTypes 0 as ts [])) :=
      .adtStruct rfl rfl hT hlen hone hex rfl (fun _ _ => .refl rfl) rfl rfl
        (fun _ _ => .refl rfl)
    obtain ⟨hbackward, htarget, hvalid⟩ :=
      SharedSubtype.constructor_common_refinement_of_subtype (.refl rfl)
        (Γ := Γ) (c := 0) hD hT (by omega) hex hw
    exact finish (.fold hT (by omega)) hforward hbackward (hvalid Γ hli)
  · obtain ⟨U, k, ts, fs, rfl⟩ := hcons
    obtain ⟨rfl, rfl, hargs, hfields⟩ := hbase.cons_components hD hw
    exact finish (.refl D _) (.refl rfl) (.refl rfl) hli
  · obtain ⟨α, p, c, β, f, he⟩ := hreserved
    exact (hrl α p c β f he).elim

theorem SourceConstructorRefines.pullback
    {D : DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx} {base target : Value}
    (hD : D.WellFormed) (h : SourceConstructorRefines D Γ base target) :
    Pullback D Δ Γ base target := by
  induction h using SourceConstructorRefines.shapeRec with
  | legacy h => exact pullback_legacy hD h
  | resLoanCurrent ha hb h ih => exact pullback_reserved hD ha hb h ih
  | box h ih => exact pullback_box hD ih
  | mutBorrow h ih => exact pullback_mutBorrow hD ih
  | shrBorrow h ih => exact pullback_shrBorrow hD ih
  | mutLoan h ih => exact pullback_mutLoan ih
  | shrLoan h ih => exact pullback_shrLoan ih
  | tuple_at hi h ih => exact pullback_tuple hD hi ih
  | cons_at hi h ih => exact pullback_cons hD hi ih
  | resLoanFuture h ih => exact pullback_resLoanFuture hD h ih
  | resBorrowCurrent h ih => exact pullback_resBorrowCurrent hD ih
  | trans h₀ h₁ ih₀ ih₁ => exact pullback_trans hD h₀ h₁ ih₀ ih₁

end BorrowCheck.BC

namespace BorrowCheck.LLBCA

theorem SharedSubtypeVT.pending_current
    {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx} {m : BC.ExtSubtypeMode} {Α : BC.LftSet}
    {res vis allow : Bool} {ℓ : LoanId} {a₀ b₀ a : Lifetime}
    {β α : Option Lifetime} {b : Option Lifetime} {p f promise current future : BC.Value}
    {ts : List BC.Value} {v_c : Value}
    (hD : D.WellFormed) (hm : ExtModeLive Γ m)
    (hw : (Value.resLoan res ℓ a₀ α p v_c vis b₀ β f ts).WellFormed D Δ Γ Α allow)
    (hl : (Value.resLoan res ℓ a₀ α p v_c vis b₀ β f ts).AllValidLifetimes Γ)
    (ha : BC.LftLive Γ a)
    (hs : SharedSubtypeVT D Δ Γ m (.resLoan res ℓ a₀ α p v_c vis b₀ β f ts)
      (.resLoan (some a) promise current b future)) :
    ∃ view, view ∈ f :: ts ∧ BC.LftGe Γ (some a₀) (some a) ∧
      BC.LftLe Γ (some b₀) b ∧ BC.Compat D p promise ∧
      (∃ mc, ExtModeLive Γ mc ∧ SharedSubtypeVT D Δ Γ mc v_c current) ∧
      BC.ExtSubtype D Δ.toBC (.ext Γ) ∅ .sharedStrict view future := by
  generalize hv₀ : Value.resLoan res ℓ a₀ α p v_c vis b₀ β f ts = v at hs
  generalize ht₀ : BC.Value.resLoan (some a) promise current b future = τ at hs
  induction hs with
  | resLoan hv hα hβ hp hc hmem hs =>
      -- TODO(exadt-w3): needs the extended counterpart of
      -- `SharedSubtype.live_reserved_current` (inversion of
      -- ExtSubtype-Shared-ReservedLoan(-Exists) through ExtSubtype-Trans in a live shared
      -- mode, at a live observer `a` and a non-dead future lifetime): lifetime bounds,
      -- compatible promises, the current view (composed with the child view in
      -- `strict(m)`) and the future view in `shared-strict`.
      sorry
  | resLoanExists hv hρ hα hβ hp hc hmem hs =>
      -- TODO(exadt-w3): as for SharedSubtype-ReservedLoan (extended
      -- `live_reserved_current`), the child view being in `cross(Γ, m, α')`.
      sorry
  | resLoanDeadRight ht hd hp hc hi =>
      subst ht₀
      injection ht with h₁
      rw [BC.LftVar.some_free_eq_monadLift] at h₁
      subst h₁
      exact (hd.not_live ha).elim
  | symbolicElim hv | symbolicSubtype hv | ifThenElseTrue hv
  | ifThenElseFalse hv =>
      subst hv₀
      cases hv
  | lit hv | var hv | tuple hv | mutBorrow hv | mutBorrowExists hv | cyclicMutBorrow hv
  | cyclicMutBorrowExists hv | deadMutBorrow hv | deadMutBorrowExists hv | shrBorrow hv
  | deadShrBorrow hv
  | mutLoan hv | mutLoanExists hv | virtualMutLoan hv | virtualMutLoanExists hv | cyclicMutLoan hv
  | fakeMutLoan hv | fakeMutLoanExists hv | virtualMutLoanSkip hv | fakeMutLoanSkip hv
  | shrLoan hv
  | box hv | botBot hv | botEnter hv | adt hv | adtView hv | cons hv
  | shrLoanLeft hv | resBorrow hv | resBorrowExists hv | cyclicResLoan hv
  | cyclicResLoanExists hv | cyclicResBorrow hv | cyclicResBorrowExists hv
  | activatedResLoan hv | activatedResBorrow hv | activatedResLoanSkip hv
  | activatedResBorrowSkip hv | fnPtr hv | ghost hv =>
      subst hv₀
      cases hv
  | existsSubsume =>
      /- TODO(exadt-w1): SharedSubtype-Exists-Subsume: `v ⊑ τ₁` with `τ₁ ≤ τ` in
         `shared-exists(ρ^?)`, `τ` a reserved loan type. Needs the statement generalised to a
         view followed by a BC chain (modes decreasing outwards through the SharedSubtype-Lower
         nodes) and the head inversion of that chain at a reserved loan (loans above it,
         ExtSubtype-ReservedLoan and the shared reserved-loan steps), with mode liveness
         (`ExtModeLive`). -/
      sorry
  | resBorrowRight ht | bot ht | mutLoanRight ht
  | shrLoanRight ht =>
      subst ht₀
      cases ht
  | lower hρ hle _ ih =>
      have hm' : ExtModeLive _ (.sharedExists _) :=
        ⟨BC.ExtSubtypeMode.isShared_sharedExists _,
          fun _ h hd => by cases h; exact hm.2 _ hρ (hd.leDead hle)⟩
      exact ih hm' hw hl ha hv₀ ht₀

/-- The LLBCα pullback of a source-constructor refinement `base → target`:
    every value having shared views `initial ⊑ base` and `target` has a shared
    view refining `initial` and bounding `target`. The shared core of the value
    is a common all-valid lower bound of both views, so the BC pullback
    applies to it. -/
theorem SharedSubtypeVT.source_constructor_pullback
    {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx} {m : BC.ExtSubtypeMode} {Ω : Env}
    {pre : Path} {v : Value} {initial base target : BC.Value}
    (hwf : Env.WellFormedAndLive D Δ Γ Ω) (hacyc : Ω.BorrowDepAcyclic)
    (hr : EnvRead Ω pre v) (hm : ExtModeLive Γ m) (hli : initial.AllValidLifetimes Γ)
    (hlb : base.AllValidLifetimes Γ) (hbc : base.Closed)
    (hbase : BC.SharedSubtype D Δ.toBC Γ initial base)
    (hctor : BC.SourceConstructorRefines D Γ base target)
    (hold : SharedSubtypeVT D Δ Γ m v initial) (hnew : SharedSubtypeVT D Δ Γ m v target) :
    ∃ ζ, BC.SourceConstructorRefines D Γ initial ζ ∧
      SharedSubtypeVT D Δ Γ m v ζ ∧ BC.SharedSubtype D Δ.toBC Γ ζ target := by
  -- TODO(exadt-w3): the shared core of the value bounds its views only by EXTENDED
  -- subtyping in a pinned context (`SharedSubtypeVT.toSharedCore`), while
  -- `BC.SourceConstructorRefines.pullback` is stated for PLAIN shared subtyping; needs
  -- the extended source-constructor pullback (as `BC.ExtSubtype.constructor_pullback`,
  -- ConstructorPullback) in the pinned context of the shared core.
  sorry

end BorrowCheck.LLBCA


end
