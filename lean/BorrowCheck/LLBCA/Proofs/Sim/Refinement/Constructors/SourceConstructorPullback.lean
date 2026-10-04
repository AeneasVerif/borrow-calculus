module

public import BorrowCheck.LLBCA.Proofs.Sim.Refinement.Constructors.SourceConstructorRefines
public import BorrowCheck.LLBCA.Proofs.Sim.Refinement.Constructors.ConstructorPullback
public import BorrowCheck.LLBCA.Proofs.Typing.CoherentReservedCurrent
public import BorrowCheck.LLBCA.Proofs.Sim.Refinement.Constructors.CoherentConstructorView
public import BorrowCheck.LLBCA.Proofs.Typing.SharedCore

@[expose] public section

namespace BorrowCheck.BC

def SourceConstructorRefines.Pullback (D : DeclCtx) (Δ : TyVarCtx) (Γ : LftCtx)
    (base target : Value) : Prop :=
  ∀ {initial source : Value}, initial.WellFormed D Δ →
    initial.AllValidLifetimes Γ → base.AllValidLifetimes Γ →
    source.AllValidLifetimes Γ → AccessCoherent D Δ Γ source →
    SharedSubtype D Δ Γ initial base → SharedSubtype D Δ Γ source initial →
    SharedSubtype D Δ Γ source target →
    ∃ ζ, SourceConstructorRefines D Γ initial ζ ∧ SharedSubtype D Δ Γ source ζ ∧
      SharedSubtype D Δ Γ ζ target

theorem SourceConstructorRefines.pullback_legacy
    {D : DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx} {base target : Value}
    (hD : D.WellFormed) (h : ConstructorRefines D base target) :
    Pullback D Δ Γ base target := by
  intro initial source hw hli hlb hls hco hb hs ht
  obtain ⟨ζ, hc, hv, ht⟩ := hb.constructor_pullback hD hw hli hlb h hs ht
  exact ⟨ζ, .legacy hc, hv, ht⟩

theorem SourceConstructorRefines.pullback_trans
    {D : DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx} {base middle target : Value}
    (hD : D.WellFormed)
    (h₀ : SourceConstructorRefines D Γ base middle)
    (h₁ : SourceConstructorRefines D Γ middle target)
    (ih₀ : Pullback D Δ Γ base middle) (ih₁ : Pullback D Δ Γ middle target) :
    Pullback D Δ Γ base target := by
  intro initial source hw hli hlb hls hco hb hs ht
  have hwb := (hb.wellFormed_iff hD).mp hw
  have hwm := ((h₀.sharedSubtype hD hwb).wellFormed_iff hD).mpr hwb
  have hlm := (h₀.initial_support hD hwb).1 Γ hlb
  obtain ⟨ζ₀, hc₀, hs₀, ht₀⟩ := ih₀ hw hli hlb hls hco hb hs
    (.transRule ht (h₁.sharedSubtype hD hwm))
  have hw₀ := ((hc₀.sharedSubtype hD hw).wellFormed_iff hD).mpr hw
  have hl₀ := (hc₀.initial_support hD hw).1 Γ hli
  obtain ⟨ζ₁, hc₁, hs₁, ht₁⟩ := ih₁ hw₀ hl₀ hlm hls hco ht₀ hs₀ ht
  exact ⟨ζ₁, .trans hc₀ hc₁, hs₁, ht₁⟩

theorem SourceConstructorRefines.pullback_reserved
    {D : DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx}
    {a b : Lifetime} {p f old new initial source : Value}
    (hD : D.WellFormed) (ha : LftLive Γ a) (hb : LftLive Γ b)
    (h : SourceConstructorRefines D Γ old new) (ih : Pullback D Δ Γ old new)
    (hw : initial.WellFormed D Δ) (hli : initial.AllValidLifetimes Γ)
    (hlb : (Value.resLoan (some a) p old (some b) f).AllValidLifetimes Γ)
    (hls : source.AllValidLifetimes Γ) (hco : AccessCoherent D Δ Γ source)
    (hbase : SharedSubtype D Δ Γ initial (.resLoan (some a) p old (some b) f))
    (hold : SharedSubtype D Δ Γ source initial)
    (hnew : SharedSubtype D Δ Γ source (.resLoan (some a) p new (some b) f)) :
    ∃ ζ, SourceConstructorRefines D Γ initial ζ ∧ SharedSubtype D Δ Γ source ζ ∧
      SharedSubtype D Δ Γ ζ (.resLoan (some a) p new (some b) f) := by
  have hci : AccessCoherent D Δ Γ initial := hco.mono hold
  have hws := (hold.wellFormed_iff hD).mpr hw
  rcases hbase.live_reserved_source ha with ⟨α, p₀, c₀, β, f₀, rfl⟩ | hml | hsl
  · cases β with
    | none =>
        obtain rfl := hci.resLoan_empty_observer hli
        have hh := Value.WellFormed.resLoan_iff.mp hw
        have forward : SharedSubtype D Δ Γ (.resLoan none p₀ c₀ none f₀) f₀ :=
          .transRule (.resLoanActivate rfl rfl .empty hh.1 (hh.1.symm.trans hh.2.1))
            (.mutLoanDeadLeft rfl rfl .empty (.refl rfl))
        have backward : SharedSubtype D Δ Γ f₀ (.resLoan none p₀ c₀ none f₀) :=
          .transRule (.mutLoanRight rfl rfl (.refl rfl))
            (.resLoanDeadRight rfl rfl .empty hh.1 (hh.1.symm.trans hh.2.1))
        obtain ⟨ζ, hc, hs, ht⟩ :=
          pullback_reserved hD ha hb h ih hh.2.2.2.2 hli.2.2.2.2 hlb hls hco
            (.transRule backward hbase) (.transRule hold forward) hnew
        have hζ := hc.sharedSubtype hD hh.2.2.2.2
        have hcompat := hζ.toCompat_target hD hh.2.2.2.2
        have hwrapped := hc.resLoanFuture (a := none) (p := p₀) (c := c₀)
        have hwrappedW := ((hwrapped.sharedSubtype hD hw).wellFormed_iff hD).mpr hw
        exact ⟨_, hwrapped, .transRule (.mutLoanRight rfl rfl (hs.mono (Ctx.Le.kill_self Γ none)))
          (.resLoanDeadRight rfl rfl .empty hh.1
            (hh.1.symm.trans (hh.2.1.trans hcompat.symm))),
          .transRule ((InitialLoanPath.resLoan rfl .empty (.refl rfl)).toShared hwrappedW) ht⟩
    | some β =>
        have hn : ¬ LftDead Γ (some β) := fun hd => hd.not_live hli.2.1
        obtain ⟨hα, hβ, hp, hc₀, hf⟩ := hbase.live_reserved_current ha hn
        cases α with
        | none => exact ((LftDead.empty.leDead hα).not_live ha).elim
        | some α =>
            obtain ⟨s, he, hdepth, hsw, hsl, hsc, hs, rebuild⟩ :=
              hold.coherent_reserved_current hD hws hls hco hli.1
            obtain ⟨s', he', hdepth', hsw', hsl', hsc', hs', rebuild'⟩ :=
              hnew.coherent_reserved_current hD hws hls hco ha
            cases Option.some.inj (he.symm.trans he')
            obtain ⟨ζ, hζ, hsource, htarget⟩ :=
              ih (Value.WellFormed.resLoan_iff.mp hw).2.2.2.1 hli.2.2.2.1
                hlb.2.2.2.1 hsl hsc hc₀ hs hs'
            exact ⟨_, .resLoanCurrent hli.1 hli.2.1 hζ, rebuild ζ hsource,
              .resLoan rfl rfl hα hβ hp htarget hf⟩
  · obtain ⟨α, child, rfl⟩ := hml
    have hd : LftDead Γ α := by
      by_contra hn
      have blocked : LLBCA.SharedReservedRoot D Δ Γ false none (.tuple []) (.mutLoan α child) :=
        fun hd => (hn hd).elim
      have ho := LLBCA.SharedReservedRoot.transport hbase blocked
      rcases ho.1 with hd | ho
      · exact hd.not_live ha
      · cases ho.1
    cases α with
    | some α => exact (hd.not_live hli.1).elim
    | none =>
        obtain ⟨ζ, hc, hs, ht⟩ := pullback_reserved hD ha hb h ih
          (Value.WellFormed.mutLoan_iff.mp hw) hli.2 hlb hls hco
          (.transRule (.mutLoanRight rfl rfl (.refl rfl)) hbase)
          (.transRule hold (.mutLoanDeadLeft rfl rfl .empty (.refl rfl))) hnew
        exact ⟨_, .mutLoan hc, .mutLoanRight rfl rfl (hs.mono (Ctx.Le.kill_self Γ none)),
          .mutLoanDeadLeft rfl rfl .empty ht⟩
  · obtain ⟨α, child, rfl⟩ := hsl
    obtain ⟨ζ, hc, hs, ht⟩ := pullback_reserved hD ha hb h ih
      (Value.WellFormed.shrLoan_iff.mp hw) hli.2 hlb hls hco
      (.transRule (.shrLoanRight rfl rfl (.refl rfl)) hbase)
      (.transRule hold (.shrLoanLeft rfl rfl (.refl rfl))) hnew
    exact ⟨_, .shrLoan hc, .shrLoanRight rfl rfl hs, .shrLoanLeft rfl rfl ht⟩
termination_by sizeOf initial

private theorem pullback_initial_loans
    {D : DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx} {base target initial source : Value}
    (hD : D.WellFormed) (hhead : base.ConstructorHead)
    (direct : ∀ {initial source : Value}, initial.WellFormed D Δ →
      initial.AllValidLifetimes Γ → base.AllValidLifetimes Γ →
      source.AllValidLifetimes Γ → AccessCoherent D Δ Γ source →
      SharedSubtype D Δ Γ initial base → SharedSubtype D Δ Γ source initial →
      SharedSubtype D Δ Γ source target →
      (∀ α c, initial ≠ .mutLoan α c) →
      (∀ α c, initial ≠ .shrLoan α c) →
      (∀ α p c β f, initial ≠ .resLoan α p c β f) →
      ∃ ζ, SourceConstructorRefines D Γ initial ζ ∧ SharedSubtype D Δ Γ source ζ ∧
        SharedSubtype D Δ Γ ζ target)
    (hw : initial.WellFormed D Δ) (hli : initial.AllValidLifetimes Γ)
    (hlb : base.AllValidLifetimes Γ) (hls : source.AllValidLifetimes Γ)
    (hco : AccessCoherent D Δ Γ source)
    (hbase : SharedSubtype D Δ Γ initial base) (hold : SharedSubtype D Δ Γ source initial)
    (hnew : SharedSubtype D Δ Γ source target) :
    ∃ ζ, SourceConstructorRefines D Γ initial ζ ∧ SharedSubtype D Δ Γ source ζ ∧
      SharedSubtype D Δ Γ ζ target := by
  classical
  by_cases hm : ∃ α c, initial = .mutLoan α c
  · obtain ⟨α, c, rfl⟩ := hm
    have hd := hbase.constructor_mutLoan_dead rfl hlb hhead
    cases α with
    | some α => exact (hd.not_live hli.1).elim
    | none =>
        obtain ⟨ζ, hc, hs, ht⟩ := pullback_initial_loans hD hhead direct
          (Value.WellFormed.mutLoan_iff.mp hw) hli.2 hlb hls hco
          (.transRule (.mutLoanRight rfl rfl (.refl rfl)) hbase)
          (.transRule hold (.mutLoanDeadLeft rfl rfl .empty (.refl rfl))) hnew
        exact ⟨_, .mutLoan hc, .mutLoanRight rfl rfl (hs.mono (Ctx.Le.kill_self Γ none)),
          .mutLoanDeadLeft rfl rfl .empty ht⟩
  by_cases hsl : ∃ α c, initial = .shrLoan α c
  · obtain ⟨α, c, rfl⟩ := hsl
    obtain ⟨ζ, hc, hs, ht⟩ := pullback_initial_loans hD hhead direct
      (Value.WellFormed.shrLoan_iff.mp hw) hli.2 hlb hls hco
      (.transRule (.shrLoanRight rfl rfl (.refl rfl)) hbase)
      (.transRule hold (.shrLoanLeft rfl rfl (.refl rfl))) hnew
    exact ⟨_, .shrLoan hc, .shrLoanRight rfl rfl hs, .shrLoanLeft rfl rfl ht⟩
  by_cases hrl : ∃ α p c β f, initial = .resLoan α p c β f
  · obtain ⟨α, p, c, β, f, rfl⟩ := hrl
    have hd := hbase.constructor_resLoan_dead rfl hlb hhead
    cases β with
    | some β => exact (hd.not_live hli.2.1).elim
    | none =>
        have hci : AccessCoherent D Δ Γ (.resLoan α p c none f) := hco.mono hold
        obtain rfl := hci.resLoan_empty_observer hli
        have hh := Value.WellFormed.resLoan_iff.mp hw
        have forward : SharedSubtype D Δ Γ (.resLoan none p c none f) f :=
          (InitialLoanPath.resLoan rfl .empty (.refl rfl)).toShared hw
        have backward : SharedSubtype D Δ Γ f (.resLoan none p c none f) :=
          .transRule (.mutLoanRight rfl rfl (.refl rfl))
            (.resLoanDeadRight rfl rfl .empty hh.1 (hh.1.symm.trans hh.2.1))
        obtain ⟨ζ, hc, hs, ht⟩ := pullback_initial_loans hD hhead direct
          hh.2.2.2.2 hli.2.2.2.2 hlb hls hco
          (.transRule backward hbase) (.transRule hold forward) hnew
        have hζ := hc.sharedSubtype hD hh.2.2.2.2
        have hcompat := hζ.toCompat_target hD hh.2.2.2.2
        have hwrapped := hc.resLoanFuture (a := none) (p := p) (c := c)
        have hww := ((hwrapped.sharedSubtype hD hw).wellFormed_iff hD).mpr hw
        exact ⟨_, hwrapped, .transRule (.mutLoanRight rfl rfl (hs.mono (Ctx.Le.kill_self Γ none)))
          (.resLoanDeadRight rfl rfl .empty hh.1 (hh.1.symm.trans (hh.2.1.trans hcompat.symm))),
          .transRule ((InitialLoanPath.resLoan rfl .empty (.refl rfl)).toShared hww) ht⟩
  exact direct hw hli hlb hls hco hbase hold hnew
    (by simpa only [not_exists] using hm) (by simpa only [not_exists] using hsl)
    (by simpa only [not_exists] using hrl)
termination_by sizeOf initial

theorem SourceConstructorRefines.pullback_box
    {D : DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx} {old new : Value}
    (hD : D.WellFormed) (ih : Pullback D Δ Γ old new) :
    Pullback D Δ Γ (.box old) (.box new) := by
  intro initial source hw hli hlb hls hco hbase hold hnew
  apply pullback_initial_loans (base := .box old) hD trivial ?_ hw hli hlb hls hco hbase hold hnew
  intro initial source hw hli hlb hls hco hbase hold hnew hm hsl hrl
  obtain ⟨i, rfl, hb⟩ := hbase.box_source hm hsl hrl
  have hws := (hold.wellFormed_iff hD).mpr hw
  obtain ⟨s, he, hn, hs⟩ := hold.box_source_view hws
  obtain ⟨s', he', hn', hs'⟩ := hnew.box_source_view hws
  cases Value.box.inj (he.symm.trans he')
  have hslive := Value.accessHead_allLive hls
  rw [he] at hslive
  simp only [Value.AllValidLifetimes] at hslive hli hlb
  have hsc : AccessCoherent D Δ Γ (.box s) := hco.mono hn
  obtain ⟨ζ, hc, hv, ht⟩ := ih (Value.WellFormed.box_iff.mp hw)
    hli hlb hslive hsc.box hb hs hs'
  exact ⟨_, .box hc, .transRule hn (.box rfl rfl hv), .box rfl rfl ht⟩

theorem accessHead_borrowCurrent (v : Value) :
    (accessHead v).borrowCurrent = v.borrowCurrent := by
  cases v with
  | mutLoan α c | shrLoan α c => exact accessHead_borrowCurrent c
  | resLoan α p c β f => exact accessHead_borrowCurrent f
  | lit | symbolic | ifThenElse | var | tuple | mutBorrow | shrBorrow | resBorrow
  | box | adt | cons | bot => rfl

theorem SourceConstructorRefines.pullback_mutBorrow
    {D : DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx} {a : Lifetime} {p old new : Value}
    (hD : D.WellFormed) (ih : Pullback D Δ Γ old new) :
    Pullback D Δ Γ (.mutBorrow (some a) p old) (.mutBorrow (some a) p new) := by
  intro initial source hw hli hlb hls hco hbase hold hnew
  apply pullback_initial_loans (base := .mutBorrow (some a) p old)
    hD trivial ?_ hw hli hlb hls hco hbase hold hnew
  intro initial source hw hli hlb hls hco hbase hold hnew hm hsl hrl
  classical
  have hws := (hold.wellFormed_iff hD).mpr hw
  by_cases hrb : ∃ α p β f, initial = .resBorrow α p β f
  · obtain ⟨α, p₀, β, f₀, rfl⟩ := hrb
    obtain ⟨hd, hβ, hf, hp⟩ := hbase.resBorrow_view hlb.1
    cases α with
    | some α => exact (hd.not_live hli.1).elim
    | none =>
        cases β with
        | none => exact ((LftDead.empty.leDead hβ).not_live hlb.1).elim
        | some β =>
            obtain ⟨s, he, hs, rebuild⟩ := hold.resBorrow_initial_projection hws hli.2.1
            obtain ⟨s', he', hs'⟩ := hnew.borrowCurrent hlb.1
            cases Option.some.inj (he.symm.trans he')
            have hslive := Value.borrowCurrent_allValid hls he
            have hview : SharedSubtype D Δ Γ source (.mutBorrow (some β) f₀ p₀) :=
              .transRule hold (.resBorrowActivate rfl rfl .empty)
            obtain ⟨γ, q, x, hhead, hn, hγ, hq, hx⟩ :=
              hview.mutBorrow_source_view hD hws hli.2.1
            have heq : some x = some s := by
              simpa only [hhead, Value.borrowCurrent] using
                (accessHead_borrowCurrent source).trans he
            cases Option.some.inj heq
            have hheadLive := Value.accessHead_allLive hls
            rw [hhead] at hheadLive
            have hcmb : AccessCoherent D Δ Γ (.mutBorrow (some γ) q s) := hco.mono hn
            have hsc : AccessCoherent D Δ Γ s := hcmb.mutBorrow hheadLive
            obtain ⟨ζ, hc, hv, ht⟩ := ih (Value.WellFormed.resBorrow_iff.mp hw).2.1
              hli.2.2.1 hlb.2.2 hslive hsc hp hs hs'
            exact ⟨_, .resBorrowCurrent hc, rebuild ζ hv,
              .transRule (.resBorrowActivate rfl rfl .empty)
                (.mutBorrow rfl rfl hβ hf ht)⟩
  have hrb : ∀ α p β f, initial ≠ .resBorrow α p β f := by simpa only [not_exists] using hrb
  obtain ⟨α, q, i, rfl, hα, hp, hb⟩ := hbase.mutBorrow_source hD hw hlb.1 hm hsl hrl hrb
  obtain ⟨β, r, s, he, hn, hβ, hq, hs⟩ := hold.mutBorrow_source_view hD hws hli.1
  obtain ⟨β', r', s', he', hn', hβ', hq', hs'⟩ := hnew.mutBorrow_source_view hD hws hlb.1
  obtain ⟨heβ, rfl, rfl⟩ := Value.mutBorrow.inj (he.symm.trans he')
  cases Option.some.inj heβ
  have hslive := Value.accessHead_allLive hls
  rw [he] at hslive
  have hsc : AccessCoherent D Δ Γ (.mutBorrow (some β) r s) := hco.mono hn
  obtain ⟨ζ, hc, hv, ht⟩ := ih (Value.WellFormed.mutBorrow_iff.mp hw).2.2
    hli.2.2 hlb.2.2 hslive.2.2 (hsc.mutBorrow hslive) hb hs hs'
  exact ⟨_, .mutBorrow hc, .transRule hn (.mutBorrow rfl rfl hβ hq hv),
    .mutBorrow rfl rfl hα hp ht⟩

theorem SourceConstructorRefines.pullback_shrBorrow
    {D : DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx} {a : Lifetime} {old new : Value}
    (hD : D.WellFormed) (ih : Pullback D Δ Γ old new) :
    Pullback D Δ Γ (.shrBorrow (some a) old) (.shrBorrow (some a) new) := by
  intro initial source hw hli hlb hls hco hbase hold hnew
  apply pullback_initial_loans (base := .shrBorrow (some a) old)
    hD trivial ?_ hw hli hlb hls hco hbase hold hnew
  intro initial source hw hli hlb hls hco hbase hold hnew hm hsl hrl
  have hws := (hold.wellFormed_iff hD).mpr hw
  obtain ⟨α, i, rfl, hα, hb⟩ := hbase.shrBorrow_source hlb.1 hm hsl hrl
  obtain ⟨β, s, he, hn, hβ, hs⟩ := hold.shrBorrow_source_view hws hli.1
  obtain ⟨β', s', he', hn', hβ', hs'⟩ := hnew.shrBorrow_source_view hws hlb.1
  obtain ⟨heβ, rfl⟩ := Value.shrBorrow.inj (he.symm.trans he')
  cases Option.some.inj heβ
  have hslive := Value.accessHead_allLive hls
  rw [he] at hslive
  have hsc : AccessCoherent D Δ Γ (.shrBorrow (some β) s) := hco.mono hn
  obtain ⟨ζ, hc, hv, ht⟩ := ih (Value.WellFormed.shrBorrow_iff.mp hw)
    hli.2 hlb.2 hslive.2 (hsc.shrBorrow hslive) hb hs hs'
  exact ⟨_, .shrBorrow hc, .transRule hn (.shrBorrow rfl rfl hβ hv),
    .shrBorrow rfl rfl hα ht⟩

theorem SourceConstructorRefines.pullback_mutLoan
    {D : DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx} {old new : Value}
    (ih : Pullback D Δ Γ old new) :
    Pullback D Δ Γ (.mutLoan none old) (.mutLoan none new) := by
  intro initial source hw hli hlb hls hco hbase hold hnew
  obtain ⟨ζ, hc, hv, ht⟩ := ih hw hli hlb.2 hls hco
    (.transRule hbase (.mutLoanDeadLeft rfl rfl .empty (.refl rfl))) hold
    (.transRule hnew (.mutLoanDeadLeft rfl rfl .empty (.refl rfl)))
  exact ⟨ζ, hc, hv, .mutLoanRight rfl rfl (ht.mono (Ctx.Le.kill_self Γ none))⟩

theorem SourceConstructorRefines.pullback_shrLoan
    {D : DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx} {a : Option Lifetime} {old new : Value}
    (ih : Pullback D Δ Γ old new) :
    Pullback D Δ Γ (.shrLoan a old) (.shrLoan a new) := by
  intro initial source hw hli hlb hls hco hbase hold hnew
  obtain ⟨ζ, hc, hv, ht⟩ := ih hw hli hlb.2 hls hco
    (.transRule hbase (.shrLoanLeft rfl rfl (.refl rfl))) hold
    (.transRule hnew (.shrLoanLeft rfl rfl (.refl rfl)))
  exact ⟨ζ, hc, hv, .shrLoanRight rfl rfl ht⟩

theorem SourceConstructorRefines.pullback_resLoanFuture
    {D : DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx} {a : Option Lifetime} {p c old new : Value}
    (hD : D.WellFormed) (h : SourceConstructorRefines D Γ old new)
    (ih : Pullback D Δ Γ old new) :
    Pullback D Δ Γ (.resLoan a p c none old) (.resLoan a p c none new) := by
  intro initial source hw hli hlb hls hco hbase hold hnew
  have hcb : AccessCoherent D Δ Γ (.resLoan a p c none old) := hco.mono (.transRule hold hbase)
  obtain rfl := hcb.resLoan_empty_observer hlb
  have hwb := (hbase.wellFormed_iff hD).mp hw
  have hwt := ((h.resLoanFuture.sharedSubtype hD hwb).wellFormed_iff hD).mpr hwb
  obtain ⟨ζ, hc, hv, ht⟩ := ih hw hli hlb.2.2.2.2 hls hco
    (.transRule hbase ((InitialLoanPath.resLoan rfl .empty (.refl rfl)).toShared hwb)) hold
    (.transRule hnew ((InitialLoanPath.resLoan rfl .empty (.refl rfl)).toShared hwt))
  have hh := Value.WellFormed.resLoan_iff.mp hwt
  exact ⟨ζ, hc, hv, .transRule (.mutLoanRight rfl rfl (ht.mono (Ctx.Le.kill_self Γ none)))
    (.resLoanDeadRight rfl rfl .empty hh.1 (hh.1.symm.trans hh.2.1))⟩

theorem SourceConstructorRefines.pullback_resBorrowCurrent
    {D : DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx} {b : Lifetime} {f old new : Value}
    (hD : D.WellFormed) (ih : Pullback D Δ Γ old new) :
    Pullback D Δ Γ (.resBorrow none old (some b) f) (.resBorrow none new (some b) f) := by
  intro initial source hw hli hlb hls hco hbase hold hnew
  obtain ⟨ζ, hc, hv, ht⟩ := pullback_mutBorrow (p := f) hD ih hw hli
    ⟨hlb.2.1, hlb.2.2.2, hlb.2.2.1⟩ hls hco
    (.transRule hbase (.resBorrowActivate rfl rfl .empty)) hold
    (.transRule hnew (.resBorrowActivate rfl rfl .empty))
  exact ⟨ζ, hc, hv, .transRule ht (.resBorrowDeadRight rfl rfl .empty)⟩

theorem SourceConstructorRefines.pullback_tuple
    {D : DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx} {vs : List Value} {i : Nat} {new : Value}
    (hD : D.WellFormed) (hi : i < vs.length) (ih : Pullback D Δ Γ vs[i] new) :
    Pullback D Δ Γ (.tuple vs) (.tuple (vs.set i new)) := by
  intro initial source hw hli hlb hls hco hbase hold hnew
  apply pullback_initial_loans (base := .tuple vs)
    hD trivial ?_ hw hli hlb hls hco hbase hold hnew
  intro initial source hw hli hlb hls hco hbase hold hnew hm hsl hrl
  obtain ⟨is, rfl, hlen, hb⟩ := hbase.tuple_source hm hsl hrl
  have hws := (hold.wellFormed_iff hD).mpr hw
  obtain ⟨ss, he, hn, hs⟩ := hold.tuple_source_view hws
  obtain ⟨ss', he', hn', hs'⟩ := hnew.tuple_source_view hws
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
    (Values.AllValidLifetimes.getElem hli i hii)
    (Values.AllValidLifetimes.getElem hlb i hi)
    (Values.AllValidLifetimes.getElem hslive i his)
    (hsc.tuple_field his hslive) (hb i hii) (hs.get (i := i) his hii) hnewi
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
  intro initial source hw hli hlb hls hco hbase hold hnew
  apply pullback_initial_loans (base := .cons T n args vs)
    hD trivial ?_ hw hli hlb hls hco hbase hold hnew
  intro initial source hw hli hlb hls hco hbase hold hnew hm hsl hrl
  have finish {is iargs : List Value}
      (hcinit : ConstructorRefines D initial (.cons T n iargs is))
      (hforward : SharedSubtype D Δ Γ initial (.cons T n iargs is))
      (hbackward : SharedSubtype D Δ Γ (.cons T n iargs is) initial)
      (hlin : (Value.cons T n iargs is).AllValidLifetimes Γ) :
      ∃ ζ, SourceConstructorRefines D Γ initial ζ ∧ SharedSubtype D Δ Γ source ζ ∧
        SharedSubtype D Δ Γ ζ (.cons T n args (vs.set i new)) := by
    have hwin := (hforward.wellFormed_iff hD).mp hw
    have hbase' := SharedSubtype.transRule hbackward hbase
    have hold' := SharedSubtype.transRule hold hforward
    obtain ⟨_, _, hbargs, hbfields⟩ := hbase'.cons_components hD hwin
    have hws := (hold.wellFormed_iff hD).mpr hw
    obtain ⟨sargs, ss, hsf, hsb, hslive⟩ :=
      hold'.coherent_cons_view hD hws hls hco hlin
    have hswn := (hsf.wellFormed_iff hD).mp hws
    obtain ⟨_, _, hsargs, hsfields⟩ :=
      (SharedSubtype.transRule hsb hold').cons_components hD hswn
    obtain ⟨_, _, hnargs, hnfields⟩ :=
      (SharedSubtype.transRule hsb hnew).cons_components hD hswn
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
      (Values.AllValidLifetimes.getElem hlin i hii)
      (Values.AllValidLifetimes.getElem hlb i hi)
      (Values.AllValidLifetimes.getElem hslive i his)
      (hsc.cons_field his hslive) (hbfields.get (i := i) hii hi)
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
    obtain ⟨rfl, Td, hT, hone, rfl, hargs, hfields⟩ := hbase.folded_cons_components hD hw
    have hlen : as.length = Td.lifetimes.length := by
      obtain ⟨⟨Td', hd, hα, hτ⟩, hts⟩ := Value.WellFormed.adt_iff.mp hw
      cases hT.unique hd
      exact hα.symm
    have hforward : SharedSubtype D Δ Γ (.adt U as ts) (.cons U 0 ts (Td.fieldTypes 0 as ts)) :=
      .adtStruct rfl rfl hT hlen hone rfl (fun _ _ => .refl rfl) rfl rfl (fun _ _ => .refl rfl)
    obtain ⟨hbackward, htarget, hvalid⟩ :=
      (SharedSubtype.refl rfl).constructor_common_refinement_of_subtype
        (Γ := Γ) (c := 0) hD hT (by omega) hw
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

/-- The LLBCα pullback of a source-constructor refinement `base → target`:
    every value having shared views `initial ⊑ base` and `target` has a shared
    view refining `initial` and bounding `target`. Unlike the BC
    `SourceConstructorRefines.Pullback`, the common source is the value itself:
    the inactive branches of two views of a conditional need not have a common
    BC lower bound. -/
def SourceConstructorPullbackVT (D : BC.DeclCtx) (Δ : TyVarCtx) (Γ : BC.LftCtx) (Ω : Env)
    (base target : BC.Value) : Prop :=
  ∀ {pre : Path} {v : Value} {initial : BC.Value}, EnvRead Ω pre v →
    initial.WellFormed D Δ.toBC → initial.AllValidLifetimes Γ → base.AllValidLifetimes Γ →
    BC.SharedSubtype D Δ.toBC Γ initial base →
    SharedSubtypeVT D Δ Γ v initial → SharedSubtypeVT D Δ Γ v target →
    ∃ ζ, BC.SourceConstructorRefines D Γ initial ζ ∧
      SharedSubtypeVT D Δ Γ v ζ ∧ BC.SharedSubtype D Δ.toBC Γ ζ target

/-- Values whose shared core retains one value child structurally. -/
def Value.CoreStructural : Value → Prop
  | .box _ | .tuple _ | .mutBorrow .. | .adt .. | .resLoan .. => True
  | _ => False

private theorem Value.coreChild_read {v c : Value} (h : v.coreChild = some c) :
    ∃ e, Read v [e] c := by
  unfold Value.coreChild at h
  split at h
  next => cases h; exact ⟨_, .deadMutBorrow rfl rfl (.base rfl rfl)⟩
  next => cases h; exact ⟨_, .deadShrBorrow rfl rfl (.base rfl rfl)⟩
  next => cases h; exact ⟨_, .virtualMutLoan rfl rfl (.base rfl rfl)⟩
  next => cases h; exact ⟨_, .fakeMutLoan rfl rfl (.base rfl rfl)⟩
  next => cases h; exact ⟨_, .shrLoan rfl rfl (.base rfl rfl)⟩
  next => cases h; exact ⟨_, .activatedResLoan rfl rfl (.base rfl rfl)⟩
  next => cases h; exact ⟨_, .activatedResBorrow rfl rfl (.base rfl rfl)⟩
  next => cases h; exact ⟨_, .bot rfl rfl (.base rfl rfl)⟩
  next => cases h

/-- Every value is a core leaf, a transparent wrapper, a conditional, or retains
    a child structurally. -/
private theorem Value.core_cases (v : Value) :
    v.CoreLeaf ∨ (∃ c, v.coreChild = some c) ∨
      (∃ s b c o, v = .ifThenElse s b c o) ∨ v.CoreStructural := by
  cases hc : v.coreChild with
  | some c => exact .inr (.inl ⟨c, rfl⟩)
  | none =>
      cases v with
      | ifThenElse s b c o => exact .inr (.inr (.inl ⟨s, b, c, o, rfl⟩))
      | box | tuple | mutBorrow | adt | resLoan =>
          exact .inr (.inr (.inr (by simp only [Value.CoreStructural])))
      | lit | var | cyclicMutBorrow | shrBorrow | deadMutBorrow | deadShrBorrow | mutLoan
      | virtualMutLoan | fakeMutLoan | shrLoan | cyclicMutLoan | resBorrow | cyclicResBorrow
      | cyclicResLoan | activatedResLoan | activatedResBorrow | bot =>
          exact .inl (by simp only [Value.CoreLeaf]; exact hc)

/-- The head of a core view of a conditional or of a structural value other
    than a reserved loan is neither a loan nor a reservation. -/
private theorem CoreView.nonloan_head {D : BC.DeclCtx} {Δ : TyVarCtx} {v : Value}
    {κ : BC.Value} (h : CoreView D Δ v κ)
    (hv : (∃ s b c o, v = .ifThenElse s b c o) ∨
      (v.CoreStructural ∧ ∀ res ℓ a₀ α p c vis b₀ β f ts,
        v ≠ .resLoan res ℓ a₀ α p c vis b₀ β f ts)) :
    (∀ α c, κ ≠ .mutLoan α c) ∧ (∀ α c, κ ≠ .shrLoan α c) ∧
      (∀ α p c β f, κ ≠ .resLoan α p c β f) := by
  cases h with
  | core he =>
      subst he
      rcases hv with ⟨s, b, c, o, rfl⟩ | ⟨hs, hr⟩
      · cases b with
        | false => simp [Value.sharedCore]
        | true => simp [Value.sharedCore]
      · cases v with
        | box | tuple | mutBorrow | adt => simp [Value.sharedCore]
        | resLoan res ℓ a₀ α p c vis b₀ β f ts => exact (hr _ _ _ _ _ _ _ _ _ _ _ rfl).elim
        | lit | var | cyclicMutBorrow | shrBorrow | deadMutBorrow | deadShrBorrow | mutLoan
        | virtualMutLoan | fakeMutLoan | shrLoan | cyclicMutLoan | resBorrow | cyclicResBorrow
        | cyclicResLoan | activatedResLoan | activatedResBorrow | bot | ifThenElse =>
            simp only [Value.CoreStructural] at hs
  | wrapper hc h =>
      rcases hv with ⟨s, b, c, o, rfl⟩ | ⟨hs, hr⟩
      · simp only [Value.coreChild, reduceCtorEq] at hc
      · cases v with
        | box | tuple | mutBorrow | adt | resLoan => simp only [Value.coreChild, reduceCtorEq] at hc
        | lit | var | cyclicMutBorrow | shrBorrow | deadMutBorrow | deadShrBorrow | mutLoan
        | virtualMutLoan | fakeMutLoan | shrLoan | cyclicMutLoan | resBorrow | cyclicResBorrow
        | cyclicResLoan | activatedResLoan | activatedResBorrow | bot | ifThenElse =>
            simp only [Value.CoreStructural] at hs
  | box hv' hκ => subst hκ; simp
  | mutBorrow hv' hκ => subst hκ; simp
  | tuple hv' hκ => subst hκ; simp
  | adt hv' hκ => subst hκ; simp
  | resLoan hv' hκ =>
      subst hv'
      rcases hv with ⟨s, b, c, o, he⟩ | ⟨hs, hr⟩
      · cases he
      · exact (hr _ _ _ _ _ _ _ _ _ _ _ rfl).elim
  | @ifThenElse v c κ κc τ ρ s b hv' h hc hρ hκ =>
      subst hκ
      cases b with
      | false => simp
      | true => simp

/-- A value whose core views have no loan head has no shared view with a live
    reserved-current head. -/
private theorem SharedSubtypeVT.not_live_reserved {D : BC.DeclCtx} {Δ : TyVarCtx}
    {Γ : BC.LftCtx} {Α : BC.LftSet} {allow : Bool} {v : Value} {a : Lifetime}
    {p c f : BC.Value} {β : Option Lifetime}
    (hD : D.WellFormed) (hw : v.WellFormed D Δ Γ Α allow)
    (hs : SharedSubtypeVT D Δ Γ v (.resLoan (some a) p c β f)) (ha : BC.LftLive Γ a)
    (hv : (∃ s b c o, v = .ifThenElse s b c o) ∨
      (v.CoreStructural ∧ ∀ res ℓ a₀ α p c vis b₀ β f ts,
        v ≠ .resLoan res ℓ a₀ α p c vis b₀ β f ts)) : False := by
  obtain ⟨κ, hcv, hκ⟩ := hs.coreView hD hw (.refl _)
  obtain ⟨hm, hsl, hrl⟩ := hcv.nonloan_head hv
  rcases hκ.live_reserved_source ha with ⟨a', p', c', b', f', he⟩ | ⟨a', c', he⟩ |
      ⟨a', c', he⟩
  · exact hrl _ _ _ _ _ he
  · exact hm _ _ he
  · exact hsl _ _ he

/-- The BC pullback applies whenever a shared view of the value is a common
    all-valid lower bound of both views. -/
private theorem source_pullback_of_common
    {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : BC.LftCtx} {Ω : Env} {pre : Path} {v : Value}
    {initial base target σ : BC.Value}
    (hwf : Env.WellFormedAndLive D Δ Γ Ω) (hacyc : Ω.BorrowDepAcyclic)
    (hr : EnvRead Ω pre v)
    (hP : BC.SourceConstructorRefines.Pullback D Δ.toBC Γ base target)
    (hw : initial.WellFormed D Δ.toBC) (hli : initial.AllValidLifetimes Γ)
    (hlb : base.AllValidLifetimes Γ) (hbase : BC.SharedSubtype D Δ.toBC Γ initial base)
    (hσ : SharedSubtypeVT D Δ Γ v σ) (hσl : σ.AllValidLifetimes Γ)
    (hσi : BC.SharedSubtype D Δ.toBC Γ σ initial) (hσt : BC.SharedSubtype D Δ.toBC Γ σ target) :
    ∃ ζ, BC.SourceConstructorRefines D Γ initial ζ ∧
      SharedSubtypeVT D Δ Γ v ζ ∧ BC.SharedSubtype D Δ.toBC Γ ζ target := by
  have hvw := Env.wellFormed_read_at hwf.bindingsWf hr
  obtain ⟨ζ, hc, hs, ht⟩ :=
    hP hw hli hlb hσl (hwf.accessCoherent hacyc hr hσ) hbase hσi hσt
  exact ⟨ζ, hc, hσ.trans hwf.declsWf hvw hs, ht⟩

/-- For a core leaf, both views are bounded by the shared core. -/
private theorem source_pullback_leaf
    {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : BC.LftCtx} {Ω : Env} {pre : Path} {v : Value}
    {initial base target : BC.Value}
    (hwf : Env.WellFormedAndLive D Δ Γ Ω) (hacyc : Ω.BorrowDepAcyclic)
    (hr : EnvRead Ω pre v) (hleaf : v.CoreLeaf)
    (hP : BC.SourceConstructorRefines.Pullback D Δ.toBC Γ base target)
    (hw : initial.WellFormed D Δ.toBC) (hli : initial.AllValidLifetimes Γ)
    (hlb : base.AllValidLifetimes Γ) (hbase : BC.SharedSubtype D Δ.toBC Γ initial base)
    (hold : SharedSubtypeVT D Δ Γ v initial) (hnew : SharedSubtypeVT D Δ Γ v target) :
    ∃ ζ, BC.SourceConstructorRefines D Γ initial ζ ∧
      SharedSubtypeVT D Δ Γ v ζ ∧ BC.SharedSubtype D Δ.toBC Γ ζ target := by
  have hD := hwf.declsWf
  have hvw := Env.wellFormed_read_at hwf.bindingsWf hr
  obtain ⟨κ, hcv, hκ⟩ := hold.coreView hD hvw (.refl _)
  obtain ⟨κ', hcv', hκ'⟩ := hnew.coreView hD hvw (.refl _)
  rw [hcv.eq_sharedCore hleaf] at hκ
  rw [hcv'.eq_sharedCore hleaf] at hκ'
  exact source_pullback_of_common hwf hacyc hr hP hw hli hlb hbase
    (v.sharedCore_shared D Δ Γ hvw) (Value.sharedCore_allLive (hwf.allLive_of_envRead hr))
    hκ hκ'

/-- Peeling for constructor-headed refinements: transparent wrappers of the
    value, conditionals, core leaves and loans around the initial view are
    handled uniformly; `direct` handles structural values against
    non-loan initial views. -/
private theorem source_pullback_constructor
    {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : BC.LftCtx} {Ω : Env}
    (hwf : Env.WellFormedAndLive D Δ Γ Ω) (hacyc : Ω.BorrowDepAcyclic)
    {base target : BC.Value}
    (hctor : BC.SourceConstructorRefines D Γ base target)
    (hheadB : base.ConstructorHead) (hheadT : target.ConstructorHead)
    (direct : ∀ {pre : Path} {v : Value} {initial : BC.Value}, EnvRead Ω pre v →
      v.CoreStructural →
      (∀ α c, initial ≠ .mutLoan α c) → (∀ α c, initial ≠ .shrLoan α c) →
      (∀ α p c β f, initial ≠ .resLoan α p c β f) →
      initial.WellFormed D Δ.toBC → initial.AllValidLifetimes Γ → base.AllValidLifetimes Γ →
      target.AllValidLifetimes Γ →
      BC.SharedSubtype D Δ.toBC Γ initial base →
      SharedSubtypeVT D Δ Γ v initial → SharedSubtypeVT D Δ Γ v target →
      ∃ ζ, BC.SourceConstructorRefines D Γ initial ζ ∧
        SharedSubtypeVT D Δ Γ v ζ ∧ BC.SharedSubtype D Δ.toBC Γ ζ target) :
    SourceConstructorPullbackVT D Δ Γ Ω base target := by
  have hD := hwf.declsWf
  have hP : BC.SourceConstructorRefines.Pullback D Δ.toBC Γ base target := hctor.pullback hD
  suffices key : ∀ m {pre : Path} {v : Value} {initial : BC.Value},
      sizeOf v + sizeOf initial = m → EnvRead Ω pre v →
      initial.WellFormed D Δ.toBC → initial.AllValidLifetimes Γ → base.AllValidLifetimes Γ →
      BC.SharedSubtype D Δ.toBC Γ initial base →
      SharedSubtypeVT D Δ Γ v initial → SharedSubtypeVT D Δ Γ v target →
      ∃ ζ, BC.SourceConstructorRefines D Γ initial ζ ∧
        SharedSubtypeVT D Δ Γ v ζ ∧ BC.SharedSubtype D Δ.toBC Γ ζ target from
    fun {_ _ _} hr hw hli hlb hbase hold hnew => key _ rfl hr hw hli hlb hbase hold hnew
  intro m
  induction m using Nat.strong_induction_on with
  | _ m ih =>
  intro pre v initial hm hr hw hli hlb hbase hold hnew
  have hvw := Env.wellFormed_read_at hwf.bindingsWf hr
  have hwb := (hbase.wellFormed_iff hD).mp hw
  have hlt := (hctor.initial_support hD hwb).1 Γ hlb
  have hheadI := hbase.constructor_head hli hlb hheadB
  rcases v.core_cases with hleaf | ⟨c, hcc⟩ | ⟨s, b, c, o, rfl⟩ | hstruct
  · exact source_pullback_leaf hwf hacyc hr hleaf hP hw hli hlb hbase hold hnew
  · obtain ⟨e, hread⟩ := Value.coreChild_read hcc
    have hsize := Value.coreChild_size hcc
    obtain ⟨ζ, hc, hs, ht⟩ := ih _ (by omega) rfl (hr.append hread) hw hli hlb hbase
      (hold.coreChild_skip hD hcc hvw) (hnew.coreChild_skip hD hcc hvw)
    exact ⟨ζ, hc, Value.coreChild_lift hcc hvw (fun _ => hs), ht⟩
  · exact (hnew.conditional_not_constructorHead rfl hlt hheadT).elim
  by_cases hmI : ∃ α i, initial = .mutLoan α i
  · obtain ⟨α, i, rfl⟩ := hmI
    cases α with
    | some α => exact hheadI.elim
    | none =>
        have hwi := BC.Value.WellFormed.mutLoan_iff.mp hw
        obtain ⟨ζ, hc, hs, ht⟩ := ih _ (by simp only [BC.Value.mutLoan.sizeOf_spec] at hm; omega)
          rfl hr hwi hli.2 hlb (.transRule (.mutLoanRight rfl rfl (.refl rfl)) hbase)
          (hold.trans hD hvw (.mutLoanDeadLeft rfl rfl .empty (.refl rfl))) hnew
        exact ⟨_, .mutLoan hc, .mutLoanRight rfl (hs.mono (BC.Ctx.Le.kill_self Γ none)),
          .mutLoanDeadLeft rfl rfl .empty ht⟩
  by_cases hsI : ∃ α i, initial = .shrLoan α i
  · obtain ⟨α, i, rfl⟩ := hsI
    have hwi := BC.Value.WellFormed.shrLoan_iff.mp hw
    obtain ⟨ζ, hc, hs, ht⟩ := ih _ (by simp only [BC.Value.shrLoan.sizeOf_spec] at hm; omega)
      rfl hr hwi hli.2 hlb (.transRule (.shrLoanRight rfl rfl (.refl rfl)) hbase)
      (hold.trans hD hvw (.shrLoanLeft rfl rfl (.refl rfl))) hnew
    exact ⟨_, .shrLoan hc, .shrLoanRight rfl hs, .shrLoanLeft rfl rfl ht⟩
  by_cases hrI : ∃ α p c β f, initial = .resLoan α p c β f
  · obtain ⟨α, p, c, β, f, rfl⟩ := hrI
    have hd := hbase.constructor_resLoan_dead rfl hlb hheadB
    cases β with
    | some β => exact (hd.not_live hli.2.1).elim
    | none =>
        have hci : BC.AccessCoherent D Δ.toBC Γ (.resLoan α p c none f) :=
          hwf.accessCoherent hacyc hr hold
        obtain rfl := hci.resLoan_empty_observer hli
        have hh := BC.Value.WellFormed.resLoan_iff.mp hw
        have forward : BC.SharedSubtype D Δ.toBC Γ (.resLoan none p c none f) f :=
          (BC.InitialLoanPath.resLoan rfl .empty (.refl rfl)).toShared hw
        have backward : BC.SharedSubtype D Δ.toBC Γ f (.resLoan none p c none f) :=
          .transRule (.mutLoanRight rfl rfl (.refl rfl))
            (.resLoanDeadRight rfl rfl .empty hh.1 (hh.1.symm.trans hh.2.1))
        obtain ⟨ζ, hc, hs, ht⟩ := ih _ (by simp only [BC.Value.resLoan.sizeOf_spec] at hm; omega)
          rfl hr hh.2.2.2.2 hli.2.2.2.2 hlb (.transRule backward hbase)
          (hold.trans hD hvw forward) hnew
        have hζ := hc.sharedSubtype hD hh.2.2.2.2
        have hcompat := hζ.toCompat_target hD hh.2.2.2.2
        have hwrapped := hc.resLoanFuture (a := none) (p := p) (c := c)
        have hww := ((hwrapped.sharedSubtype hD hw).wellFormed_iff hD).mpr hw
        exact ⟨_, hwrapped,
          .resLoanDeadRight rfl .empty hh.1 (hh.1.symm.trans (hh.2.1.trans hcompat.symm))
            (.mutLoanRight rfl (hs.mono (BC.Ctx.Le.kill_self Γ none))),
          .transRule ((BC.InitialLoanPath.resLoan rfl .empty (.refl rfl)).toShared hww) ht⟩
  exact direct hr hstruct (by simpa only [not_exists] using hmI)
    (by simpa only [not_exists] using hsI) (by simpa only [not_exists] using hrI)
    hw hli hlb hlt hbase hold hnew

private theorem Value.CoreStructural.exclusions {v : Value} (h : v.CoreStructural) :
    (∀ e c, v.preparationChild ≠ some (e, c)) ∧
      (∀ vis ℓ α f s, v ≠ .cyclicMutLoan vis ℓ α f s) ∧
      (∀ α p c β f child, v ≠ .activatedResLoan α p c β f child) ∧
      (∀ α p β f child, v ≠ .activatedResBorrow α p β f child) ∧
      ¬ ∃ s b c o, v = .ifThenElse s b c o := by
  cases v with
  | box | tuple | mutBorrow | adt | resLoan =>
      simp [Value.preparationChild]
  | lit | var | cyclicMutBorrow | shrBorrow | deadMutBorrow | deadShrBorrow | mutLoan
  | virtualMutLoan | fakeMutLoan | shrLoan | cyclicMutLoan | resBorrow | cyclicResBorrow
  | cyclicResLoan | activatedResLoan | activatedResBorrow | bot | ifThenElse =>
      simp only [Value.CoreStructural] at h

private theorem source_pullback_box
    {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : BC.LftCtx} {Ω : Env}
    (hwf : Env.WellFormedAndLive D Δ Γ Ω) (hacyc : Ω.BorrowDepAcyclic)
    {old new : BC.Value} (h : BC.SourceConstructorRefines D Γ old new)
    (ih : SourceConstructorPullbackVT D Δ Γ Ω old new) :
    SourceConstructorPullbackVT D Δ Γ Ω (.box old) (.box new) := by
  apply source_pullback_constructor hwf hacyc h.box trivial trivial
  intro pre v initial hr hstruct hmI hsI hrI hw hli hlb hlt hbase hold hnew
  have hvw := Env.wellFormed_read_at hwf.bindingsWf hr
  have hvl := hwf.allLive_of_envRead hr
  obtain ⟨hpc, hcy, hal, hab, hite⟩ := hstruct.exclusions
  obtain ⟨i, rfl, hbi⟩ := hbase.box_source hmI hsI hrI
  obtain ⟨child, rfl⟩ := hnew.constructor_source hvw hvl hlt trivial hpc hcy hal hab hite
  obtain ⟨ζ, hc, hs, ht⟩ := ih (hr.append (Read.derefBox rfl rfl (.base rfl rfl)))
    (BC.Value.WellFormed.box_iff.mp hw) hli hlb hbi hold.box_components hnew.box_components
  exact ⟨_, .box hc, .box rfl rfl hs, .box rfl rfl ht⟩

private theorem source_pullback_mutBorrow
    {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : BC.LftCtx} {Ω : Env}
    (hwf : Env.WellFormedAndLive D Δ Γ Ω) (hacyc : Ω.BorrowDepAcyclic)
    {a : Lifetime} {p old new : BC.Value} (h : BC.SourceConstructorRefines D Γ old new)
    (ih : SourceConstructorPullbackVT D Δ Γ Ω old new) :
    SourceConstructorPullbackVT D Δ Γ Ω (.mutBorrow (some a) p old) (.mutBorrow (some a) p new) := by
  apply source_pullback_constructor hwf hacyc h.mutBorrow trivial trivial
  intro pre v initial hr hstruct hmI hsI hrI hw hli hlb hlt hbase hold hnew
  have hD := hwf.declsWf
  have hvw := Env.wellFormed_read_at hwf.bindingsWf hr
  have hvl := hwf.allLive_of_envRead hr
  obtain ⟨hpc, hcy, hal, hab, hite⟩ := hstruct.exclusions
  rcases hnew.constructor_source hvw hvl hlt trivial hpc hcy hal hab hite with
    ⟨ℓ, α₀, α, promise, child, rfl⟩ | ⟨ℓ, α, promise, current, child, rfl⟩ |
    ⟨ℓ, β₀, β, future, promise, suffix, rfl⟩
  · have hread : Read (.mutBorrow ℓ α₀ α promise child) [PathElem.deref] child :=
      .derefMutBorrow rfl rfl (.base rfl rfl)
    obtain ⟨hgeT, hpT, hsT⟩ := hnew.mutBorrow_components hlb.1
    by_cases hrb : ∃ α' p' β f, initial = .resBorrow α' p' β f
    · obtain ⟨α', p', β, f, rfl⟩ := hrb
      obtain ⟨hd, hβ, hf, hp⟩ := hbase.resBorrow_view hlb.1
      cases α' with
      | some α' => exact (hd.not_live hli.1).elim
      | none =>
          cases β with
          | none => exact ((BC.LftDead.empty.leDead hβ).not_live hlb.1).elim
          | some β =>
              have hmut := hold.trans hD hvw (.resBorrowActivate rfl rfl .empty)
              obtain ⟨hgeS, hpS, hsI⟩ := hmut.mutBorrow_components hli.2.1
              obtain ⟨ζ, hc, hs, ht⟩ := ih (hr.append hread)
                (BC.Value.WellFormed.resBorrow_iff.mp hw).2.1 hli.2.2.1 hlb.2.2 hp hsI hsT
              exact ⟨_, .resBorrowCurrent hc, .resBorrowDeadRight rfl (.mutBorrow rfl rfl hgeS hpS hs),
                .transRule (.resBorrowActivate rfl rfl .empty) (.mutBorrow rfl rfl hβ hf ht)⟩
    have hrbI : ∀ α' p' β f, initial ≠ .resBorrow α' p' β f := by simpa only [not_exists] using hrb
    obtain ⟨a', q, i, rfl, hge, hq, hbi⟩ := hbase.mutBorrow_source hD hw hlb.1 hmI hsI hrI hrbI
    obtain ⟨hgeS, hpS, hsI⟩ := hold.mutBorrow_components hli.1
    obtain ⟨ζ, hc, hs, ht⟩ := ih (hr.append hread)
      (BC.Value.WellFormed.mutBorrow_iff.mp hw).2.2 hli.2.2 hlb.2.2 hbi hsI hsT
    exact ⟨_, .mutBorrow hc, .mutBorrow rfl rfl hgeS hpS hs, .mutBorrow rfl rfl hge hq ht⟩
  · simp only [Value.CoreStructural] at hstruct
  · simp only [Value.CoreStructural] at hstruct

private theorem source_pullback_shrBorrow
    {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : BC.LftCtx} {Ω : Env}
    (hwf : Env.WellFormedAndLive D Δ Γ Ω) (hacyc : Ω.BorrowDepAcyclic)
    {a : Lifetime} {old new : BC.Value} (h : BC.SourceConstructorRefines D Γ old new) :
    SourceConstructorPullbackVT D Δ Γ Ω (.shrBorrow (some a) old) (.shrBorrow (some a) new) := by
  apply source_pullback_constructor hwf hacyc h.shrBorrow trivial trivial
  intro pre v initial hr hstruct hmI hsI hrI hw hli hlb hlt hbase hold hnew
  have hvw := Env.wellFormed_read_at hwf.bindingsWf hr
  have hvl := hwf.allLive_of_envRead hr
  obtain ⟨hpc, hcy, hal, hab, hite⟩ := hstruct.exclusions
  obtain ⟨ℓ, P, α₀, stored, α, current, rfl⟩ :=
    hnew.constructor_source hvw hvl hlt trivial hpc hcy hal hab hite
  simp only [Value.CoreStructural] at hstruct

private theorem source_pullback_tuple
    {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : BC.LftCtx} {Ω : Env}
    (hwf : Env.WellFormedAndLive D Δ Γ Ω) (hacyc : Ω.BorrowDepAcyclic)
    {vs : List BC.Value} {i : Nat} {new : BC.Value} (hi : i < vs.length)
    (h : BC.SourceConstructorRefines D Γ vs[i] new)
    (ih : SourceConstructorPullbackVT D Δ Γ Ω vs[i] new) :
    SourceConstructorPullbackVT D Δ Γ Ω (.tuple vs) (.tuple (vs.set i new)) := by
  apply source_pullback_constructor hwf hacyc (.tuple_at hi h) trivial trivial
  intro pre v initial hr hstruct hmI hsI hrI hw hli hlb hlt hbase hold hnew
  have hvw := Env.wellFormed_read_at hwf.bindingsWf hr
  have hvl := hwf.allLive_of_envRead hr
  obtain ⟨hpc, hcy, hal, hab, hite⟩ := hstruct.exclusions
  obtain ⟨is, rfl, hlenIB, hbi⟩ := hbase.tuple_source hmI hsI hrI
  obtain ⟨values, rfl⟩ := hnew.constructor_source hvw hvl hlt trivial hpc hcy hal hab hite
  obtain ⟨hlenVI, hsI'⟩ := hold.tuple_fields
  obtain ⟨hlenVT, hsT⟩ := hnew.tuple_fields
  have hii : i < is.length := by omega
  have hiv : i < values.length := by omega
  have hnewi : SharedSubtypeVT D Δ Γ values[i] new := by
    simpa only [List.getElem_set_self] using hsT i hiv
  obtain ⟨ζ, hc, hs, ht⟩ := ih
    (hr.append (Read.fieldTuple rfl (List.getElem?_eq_getElem hiv) rfl (.base rfl rfl)))
    ((BC.Value.WellFormed.tuple_iff.mp hw) _ (List.getElem_mem hii))
    (BC.Values.AllValidLifetimes.getElem hli i hii)
    (BC.Values.AllValidLifetimes.getElem hlb i hi)
    (hbi i hii) (hsI' i hiv) hnewi
  refine ⟨_, .tuple_at hii hc, .tuple rfl rfl (by simp only [List.length_set]; omega) ?_,
    .tuple rfl rfl (by simp only [List.length_set]; omega) (BC.SharedSubtype.set_pair hlenIB hbi ht)⟩
  intro j hj
  by_cases hij : i = j
  · subst j
    simpa only [List.getElem_set_self] using hs
  · simp only [List.getElem_set, if_neg hij]
    exact hsI' j hj

private theorem source_pullback_cons
    {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : BC.LftCtx} {Ω : Env}
    (hwf : Env.WellFormedAndLive D Δ Γ Ω) (hacyc : Ω.BorrowDepAcyclic)
    {T : String} {n : Nat} {args vs : List BC.Value} {i : Nat} {new : BC.Value}
    (hi : i < vs.length) (h : BC.SourceConstructorRefines D Γ vs[i] new)
    (ih : SourceConstructorPullbackVT D Δ Γ Ω vs[i] new) :
    SourceConstructorPullbackVT D Δ Γ Ω (.cons T n args vs) (.cons T n args (vs.set i new)) := by
  apply source_pullback_constructor hwf hacyc (.cons_at hi h) trivial trivial
  intro pre v initial hr hstruct hmI hsI hrI hw hli hlb hlt hbase hold hnew
  have hD := hwf.declsWf
  have hvw := Env.wellFormed_read_at hwf.bindingsWf hr
  have hvl := hwf.allLive_of_envRead hr
  obtain ⟨hpc, hcy, hal, hab, hite⟩ := hstruct.exclusions
  obtain ⟨τs, initialFields, hform, hbase', hnorm⟩ :=
    hbase.cons_pullback_form hD hw hmI hsI hrI (BC.SharedSubtype.refl rfl) hbase
  obtain ⟨cons, αv, τv, values, rfl⟩ :=
    hnew.constructor_source hvw hvl hlt trivial hpc hcy hal hab hite
  have hold' := hold.trans hD hvw hnorm
  have hw' := ((hform.sharedSubtype (Γ := Γ) hD hw).wellFormed_iff hD).mpr hw
  have hli' := (hform.initial_support hD hw).1 Γ hli
  obtain ⟨-, -, hlenτ, hheader, hlenIB, hbi⟩ := hbase'.structural_components hD hw' hlb
  obtain ⟨hlenArgsI, hcompI, hlenVI, hsI'⟩ := hold'.cons_fields
  obtain ⟨hlenArgsT, hcompT, hlenVT, hsT⟩ := hnew.cons_fields
  have hii : i < initialFields.length := by omega
  have hiv : i < values.length := by omega
  have hnewi : SharedSubtypeVT D Δ Γ values[i] new := by
    simpa only [List.getElem_set_self] using hsT i hiv
  obtain ⟨ζ, hc, hs, ht⟩ := ih
    (hr.append (Read.fieldAdt rfl (List.getElem?_eq_getElem hiv) rfl (.base rfl rfl)))
    ((BC.Value.WellFormed.cons_iff.mp hw').2.2 _ (List.getElem_mem hii))
    (BC.Values.AllValidLifetimes.getElem hli' i hii)
    (BC.Values.AllValidLifetimes.getElem hlb i hi)
    (hbi i hii) (hsI' i hiv) hnewi
  refine ⟨_, .trans (.legacy hform) (.cons_at hii hc),
    .cons rfl rfl hlenArgsI hcompI (by simp only [List.length_set]; omega) ?_,
    .cons rfl rfl hlenτ hheader (by simp only [List.length_set]; omega)
      (BC.SharedSubtype.set_pair hlenIB hbi ht)⟩
  intro j hj
  by_cases hij : i = j
  · subst j
    simpa only [List.getElem_set_self] using hs
  · simp only [List.getElem_set, if_neg hij]
    exact hsI' j hj

private theorem SharedSubtypeVT.pending_current_view
    {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : BC.LftCtx} {Α : BC.LftSet}
    {res vis allow : Bool} {ℓ : LoanId} {a₀ b₀ a : Lifetime}
    {β α b : Option Lifetime} {p f promise current future : BC.Value}
    {ts : List BC.Value} {v_c : Value}
    (hD : D.WellFormed)
    (hw : (Value.resLoan res ℓ a₀ α p v_c vis b₀ β f ts).WellFormed D Δ Γ Α allow)
    (hl : (Value.resLoan res ℓ a₀ α p v_c vis b₀ β f ts).AllValidLifetimes Γ)
    (ha : BC.LftLive Γ a)
    (hs : SharedSubtypeVT D Δ Γ (.resLoan res ℓ a₀ α p v_c vis b₀ β f ts)
      (.resLoan (some a) promise current b future)) :
    ∃ view, view ∈ f :: ts ∧ BC.LftGe Γ (some a₀) (some a) ∧
      BC.LftLe Γ (some b₀) b ∧ BC.Compat D p promise ∧
      SharedSubtypeVT D Δ Γ v_c current ∧
      BC.SharedSubtype D Δ.toBC Γ view future := by
  cases hs with
  | resLoan hv hα hβ hp hc hm hs =>
      cases hv
      have hn : ¬ BC.LftDead Γ _ := fun hd => (hd.leDead hβ).not_live hl.2.2.1
      obtain ⟨hα', hβ', hp', hc', hf'⟩ := hs.live_reserved_current ha hn
      exact ⟨_, hm, .trans hα' hα, .trans hβ hβ', hp.trans hp',
        hc.trans hD hw.2.2.2.1 hc', hf'⟩
  | resLoanDeadRight ht hd hp hc hi =>
      cases ht
      exact (hd.not_live ha).elim
  | resBorrowDeadRight ht => cases ht
  | symbolicElim hv | symbolicSubtype hv | ifThenElseTrue hv
  | ifThenElseFalse hv => cases hv
  | lit hv | var hv | tuple hv | mutBorrow hv | cyclicMutBorrow hv
  | deadMutBorrow hv | deadMutBorrowSkip hv | shrBorrow hv | deadShrBorrow hv
  | deadShrBorrowSkip hv | mutLoan hv | virtualMutLoan hv | cyclicMutLoan hv
  | fakeMutLoan hv | virtualMutLoanSkip hv | fakeMutLoanSkip hv | shrLoan hv
  | box hv | botBot hv | botEnter hv | adt hv | cons hv | bot hv
  | shrLoanLeft hv | resBorrow hv | cyclicResLoan hv | cyclicResBorrow hv
  | activatedResLoan hv | activatedResBorrow hv | activatedResLoanSkip hv
  | activatedResBorrowSkip hv => cases hv
  | mutLoanRight ht | shrLoanRight ht | mutBorrowDeadRight ht | shrBorrowDeadRight ht => cases ht

private theorem source_pullback_resLoanCurrent
    {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : BC.LftCtx} {Ω : Env}
    (hwf : Env.WellFormedAndLive D Δ Γ Ω) (hacyc : Ω.BorrowDepAcyclic)
    {a b : Lifetime} {p f old new : BC.Value} (ha : BC.LftLive Γ a) (hb : BC.LftLive Γ b)
    (h : BC.SourceConstructorRefines D Γ old new)
    (ih : SourceConstructorPullbackVT D Δ Γ Ω old new) :
    SourceConstructorPullbackVT D Δ Γ Ω (.resLoan (some a) p old (some b) f)
      (.resLoan (some a) p new (some b) f) := by
  have hD := hwf.declsWf
  have hctor : BC.SourceConstructorRefines D Γ (.resLoan (some a) p old (some b) f)
      (.resLoan (some a) p new (some b) f) := .resLoanCurrent ha hb h
  have hP : BC.SourceConstructorRefines.Pullback D Δ.toBC Γ _ _ := hctor.pullback hD
  suffices key : ∀ m {pre : Path} {v : Value} {initial : BC.Value},
      sizeOf v + sizeOf initial = m → EnvRead Ω pre v →
      initial.WellFormed D Δ.toBC → initial.AllValidLifetimes Γ →
      (BC.Value.resLoan (some a) p old (some b) f).AllValidLifetimes Γ →
      BC.SharedSubtype D Δ.toBC Γ initial (.resLoan (some a) p old (some b) f) →
      SharedSubtypeVT D Δ Γ v initial →
      SharedSubtypeVT D Δ Γ v (.resLoan (some a) p new (some b) f) →
      ∃ ζ, BC.SourceConstructorRefines D Γ initial ζ ∧
        SharedSubtypeVT D Δ Γ v ζ ∧
        BC.SharedSubtype D Δ.toBC Γ ζ (.resLoan (some a) p new (some b) f) from
    fun {_ _ _} hr hw hli hlb hbase hold hnew => key _ rfl hr hw hli hlb hbase hold hnew
  intro m
  induction m using Nat.strong_induction_on with
  | _ m ih' =>
  intro pre v initial hm hr hw hli hlb hbase hold hnew
  have hvw := Env.wellFormed_read_at hwf.bindingsWf hr
  have hvl := hwf.allLive_of_envRead hr
  rcases v.core_cases with hleaf | ⟨c, hcc⟩ | hite | hstruct
  · exact source_pullback_leaf hwf hacyc hr hleaf hP hw hli hlb hbase hold hnew
  · obtain ⟨e, hread⟩ := Value.coreChild_read hcc
    have hsize := Value.coreChild_size hcc
    obtain ⟨ζ, hc, hs, ht⟩ := ih' _ (by omega) rfl (hr.append hread) hw hli hlb hbase
      (hold.coreChild_skip hD hcc hvw) (hnew.coreChild_skip hD hcc hvw)
    exact ⟨ζ, hc, Value.coreChild_lift hcc hvw (fun _ => hs), ht⟩
  · exact (hnew.not_live_reserved hD hvw ha (.inl hite)).elim
  rcases hbase.live_reserved_source ha with ⟨α', p', c', β', f', rfl⟩ | ⟨α, i, rfl⟩ |
      ⟨α, i, rfl⟩
  · cases β' with
    | none =>
        have hci : BC.AccessCoherent D Δ.toBC Γ (.resLoan α' p' c' none f') :=
          hwf.accessCoherent hacyc hr hold
        obtain rfl := hci.resLoan_empty_observer hli
        have hh := BC.Value.WellFormed.resLoan_iff.mp hw
        have forward : BC.SharedSubtype D Δ.toBC Γ (.resLoan none p' c' none f') f' :=
          (BC.InitialLoanPath.resLoan rfl .empty (.refl rfl)).toShared hw
        have backward : BC.SharedSubtype D Δ.toBC Γ f' (.resLoan none p' c' none f') :=
          .transRule (.mutLoanRight rfl rfl (.refl rfl))
            (.resLoanDeadRight rfl rfl .empty hh.1 (hh.1.symm.trans hh.2.1))
        obtain ⟨ζ, hc, hs, ht⟩ := ih' _ (by simp only [BC.Value.resLoan.sizeOf_spec] at hm; omega)
          rfl hr hh.2.2.2.2 hli.2.2.2.2 hlb (.transRule backward hbase)
          (hold.trans hD hvw forward) hnew
        have hζ := hc.sharedSubtype hD hh.2.2.2.2
        have hcompat := hζ.toCompat_target hD hh.2.2.2.2
        have hwrapped := hc.resLoanFuture (a := none) (p := p') (c := c')
        have hww := ((hwrapped.sharedSubtype hD hw).wellFormed_iff hD).mpr hw
        exact ⟨_, hwrapped,
          .resLoanDeadRight rfl .empty hh.1 (hh.1.symm.trans (hh.2.1.trans hcompat.symm))
            (.mutLoanRight rfl (hs.mono (BC.Ctx.Le.kill_self Γ none))),
          .transRule ((BC.InitialLoanPath.resLoan rfl .empty (.refl rfl)).toShared hww) ht⟩
    | some β' =>
        have hn : ¬ BC.LftDead Γ (some β') := fun hd => hd.not_live hli.2.1
        obtain ⟨hα, hβ, hp, hc₀, hf⟩ := hbase.live_reserved_current ha hn
        cases α' with
        | none => exact ((BC.LftDead.empty.leDead hα).not_live ha).elim
        | some α' =>
            cases v with
            | resLoan res ℓ a₀ αv pv vc vis b₀ βv fv ts =>
                obtain ⟨view, hm₀, hα₀, hβ₀, hp₀, hcI, hf₀⟩ :=
                  hold.pending_current_view hD hvw hvl hli.1
                obtain ⟨-, -, -, -, -, hcT, -⟩ := hnew.pending_current_view hD hvw hvl ha
                obtain ⟨ζ, hcζ, hs, ht⟩ := ih (hr.append (Read.resLoan rfl rfl (.base rfl rfl)))
                  (BC.Value.WellFormed.resLoan_iff.mp hw).2.2.2.1 hli.2.2.2.1 hlb.2.2.2.1
                  hc₀ hcI hcT
                exact ⟨_, .resLoanCurrent hli.1 hli.2.1 hcζ,
                  .resLoan rfl hα₀ hβ₀ hp₀ hs hm₀
                    (.resLoan rfl rfl (.refl rfl) (.refl rfl) (.refl rfl) (.refl rfl) hf₀),
                  .resLoan rfl rfl hα hβ hp ht hf⟩
            | box | tuple | mutBorrow | adt =>
                exact (hnew.not_live_reserved hD hvw ha
                  (.inr ⟨hstruct, by simp⟩)).elim
            | lit | var | cyclicMutBorrow | shrBorrow | deadMutBorrow | deadShrBorrow | mutLoan
            | virtualMutLoan | fakeMutLoan | shrLoan | cyclicMutLoan | resBorrow
            | cyclicResBorrow | cyclicResLoan | activatedResLoan | activatedResBorrow | bot
            | ifThenElse =>
                simp only [Value.CoreStructural] at hstruct
  · have hd : BC.LftDead Γ α := by
      by_contra hn
      have blocked : SharedReservedRoot D Δ.toBC Γ false none (.tuple []) (.mutLoan α i) :=
        fun hd => (hn hd).elim
      have ho := SharedReservedRoot.transport hbase blocked
      rcases ho.1 with hd | ho
      · exact hd.not_live ha
      · cases ho.1
    cases α with
    | some α => exact (hd.not_live hli.1).elim
    | none =>
        obtain ⟨ζ, hc, hs, ht⟩ := ih' _ (by simp only [BC.Value.mutLoan.sizeOf_spec] at hm; omega)
          rfl hr (BC.Value.WellFormed.mutLoan_iff.mp hw) hli.2 hlb
          (.transRule (.mutLoanRight rfl rfl (.refl rfl)) hbase)
          (hold.trans hD hvw (.mutLoanDeadLeft rfl rfl .empty (.refl rfl))) hnew
        exact ⟨_, .mutLoan hc, .mutLoanRight rfl (hs.mono (BC.Ctx.Le.kill_self Γ none)),
          .mutLoanDeadLeft rfl rfl .empty ht⟩
  · obtain ⟨ζ, hc, hs, ht⟩ := ih' _ (by simp only [BC.Value.shrLoan.sizeOf_spec] at hm; omega)
      rfl hr (BC.Value.WellFormed.shrLoan_iff.mp hw) hli.2 hlb
      (.transRule (.shrLoanRight rfl rfl (.refl rfl)) hbase)
      (hold.trans hD hvw (.shrLoanLeft rfl rfl (.refl rfl))) hnew
    exact ⟨_, .shrLoan hc, .shrLoanRight rfl hs, .shrLoanLeft rfl rfl ht⟩

private theorem source_pullback
    {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : BC.LftCtx} {Ω : Env}
    (hwf : Env.WellFormedAndLive D Δ Γ Ω) (hacyc : Ω.BorrowDepAcyclic)
    {base target : BC.Value} (hctor : BC.SourceConstructorRefines D Γ base target) :
    SourceConstructorPullbackVT D Δ Γ Ω base target := by
  have hD := hwf.declsWf
  induction hctor using BC.SourceConstructorRefines.shapeRec with
  | legacy h =>
      intro pre v initial hr hw hli hlb hbase hold hnew
      obtain ⟨ζ, hc, hs, ht⟩ := SharedSubtypeVT.constructor_pullback hwf hr hw hli hlb hbase h
        hold hnew
      exact ⟨ζ, .legacy hc, hs, ht⟩
  | resLoanCurrent ha hb h ih => exact source_pullback_resLoanCurrent hwf hacyc ha hb h ih
  | box h ih => exact source_pullback_box hwf hacyc h ih
  | mutBorrow h ih => exact source_pullback_mutBorrow hwf hacyc h ih
  | shrBorrow h ih => exact source_pullback_shrBorrow hwf hacyc h
  | tuple_at hi h ih => exact source_pullback_tuple hwf hacyc hi h ih
  | cons_at hi h ih => exact source_pullback_cons hwf hacyc hi h ih
  | mutLoan h ih =>
      intro pre v initial hr hw hli hlb hbase hold hnew
      have hvw := Env.wellFormed_read_at hwf.bindingsWf hr
      obtain ⟨ζ, hc, hs, ht⟩ := ih hr hw hli hlb.2
        (.transRule hbase (.mutLoanDeadLeft rfl rfl .empty (.refl rfl))) hold
        (hnew.trans hD hvw (.mutLoanDeadLeft rfl rfl .empty (.refl rfl)))
      exact ⟨ζ, hc, hs, .mutLoanRight rfl rfl (ht.mono (BC.Ctx.Le.kill_self Γ none))⟩
  | shrLoan h ih =>
      intro pre v initial hr hw hli hlb hbase hold hnew
      have hvw := Env.wellFormed_read_at hwf.bindingsWf hr
      obtain ⟨ζ, hc, hs, ht⟩ := ih hr hw hli hlb.2
        (.transRule hbase (.shrLoanLeft rfl rfl (.refl rfl))) hold
        (hnew.trans hD hvw (.shrLoanLeft rfl rfl (.refl rfl)))
      exact ⟨ζ, hc, hs, .shrLoanRight rfl rfl ht⟩
  | @resLoanFuture a p c old new h ih =>
      intro pre v initial hr hw hli hlb hbase hold hnew
      have hvw := Env.wellFormed_read_at hwf.bindingsWf hr
      have hci : BC.AccessCoherent D Δ.toBC Γ initial := hwf.accessCoherent hacyc hr hold
      have hcb : BC.AccessCoherent D Δ.toBC Γ (.resLoan a p c none old) := hci.mono hbase
      obtain rfl := hcb.resLoan_empty_observer hlb
      have hwb := (hbase.wellFormed_iff hD).mp hw
      have hwt := ((h.resLoanFuture.sharedSubtype hD hwb).wellFormed_iff hD).mpr hwb
      obtain ⟨ζ, hc, hs, ht⟩ := ih hr hw hli hlb.2.2.2.2
        (.transRule hbase ((BC.InitialLoanPath.resLoan rfl .empty (.refl rfl)).toShared hwb)) hold
        (hnew.trans hD hvw ((BC.InitialLoanPath.resLoan rfl .empty (.refl rfl)).toShared hwt))
      have hh := BC.Value.WellFormed.resLoan_iff.mp hwt
      exact ⟨ζ, hc, hs, .transRule (.mutLoanRight rfl rfl (ht.mono (BC.Ctx.Le.kill_self Γ none)))
        (.resLoanDeadRight rfl rfl .empty hh.1 (hh.1.symm.trans hh.2.1))⟩
  | resBorrowCurrent h ih =>
      intro pre v initial hr hw hli hlb hbase hold hnew
      have hvw := Env.wellFormed_read_at hwf.bindingsWf hr
      obtain ⟨ζ, hc, hs, ht⟩ := source_pullback_mutBorrow hwf hacyc h ih hr hw hli
        ⟨hlb.2.1, hlb.2.2.2, hlb.2.2.1⟩
        (.transRule hbase (.resBorrowActivate rfl rfl .empty)) hold
        (hnew.trans hD hvw (.resBorrowActivate rfl rfl .empty))
      exact ⟨ζ, hc, hs, .transRule ht (.resBorrowDeadRight rfl rfl .empty)⟩
  | trans h₀ h₁ ih₀ ih₁ =>
      intro pre v initial hr hw hli hlb hbase hold hnew
      have hvw := Env.wellFormed_read_at hwf.bindingsWf hr
      have hwb := (hbase.wellFormed_iff hD).mp hw
      have hwm := ((h₀.sharedSubtype hD hwb).wellFormed_iff hD).mpr hwb
      have hlm := (h₀.initial_support hD hwb).1 Γ hlb
      obtain ⟨ζ₀, hc₀, hs₀, ht₀⟩ := ih₀ hr hw hli hlb hbase hold
        (hnew.trans hD hvw (h₁.sharedSubtype hD hwm))
      have hw₀ := ((hc₀.sharedSubtype hD hw).wellFormed_iff hD).mpr hw
      have hl₀ := (hc₀.initial_support hD hw).1 Γ hli
      obtain ⟨ζ₁, hc₁, hs₁, ht₁⟩ := ih₁ hr hw₀ hl₀ hlm ht₀ hs₀ hnew
      exact ⟨ζ₁, .trans hc₀ hc₁, hs₁, ht₁⟩

theorem SharedSubtypeVT.source_constructor_pullback
    {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : BC.LftCtx} {Ω : Env}
    {pre : Path} {v : Value} {initial base target : BC.Value}
    (hwf : Env.WellFormedAndLive D Δ Γ Ω) (hacyc : Ω.BorrowDepAcyclic)
    (hr : EnvRead Ω pre v)
    (hw : initial.WellFormed D Δ.toBC) (hli : initial.AllValidLifetimes Γ)
    (hlb : base.AllValidLifetimes Γ)
    (hbase : BC.SharedSubtype D Δ.toBC Γ initial base)
    (hctor : BC.SourceConstructorRefines D Γ base target)
    (hold : SharedSubtypeVT D Δ Γ v initial) (hnew : SharedSubtypeVT D Δ Γ v target) :
    ∃ ζ, BC.SourceConstructorRefines D Γ initial ζ ∧
      SharedSubtypeVT D Δ Γ v ζ ∧ BC.SharedSubtype D Δ.toBC Γ ζ target :=
  source_pullback hwf hacyc hctor hr hw hli hlb hbase hold hnew

end BorrowCheck.LLBCA


end
