module

public import BorrowCheck.LLBCA.Proofs.Sim.Refinement.Constructors.SourceConstructorRefines
public import BorrowCheck.LLBCA.Proofs.Sim.Refinement.Constructors.ConstructorPullback
public import BorrowCheck.LLBCA.Proofs.Typing.CoherentReservedCurrent
public import BorrowCheck.LLBCA.Proofs.Sim.Refinement.Constructors.CoherentConstructorView
public import BorrowCheck.LLBCA.Proofs.Typing.SharedCore
public import BorrowCheck.LLBCA.Proofs.Sim.Paths.SourceDepth
public import BorrowCheck.LLBCA.Proofs.Sim.Paths.BCUnfold

@[expose] public section

namespace BorrowCheck.BC

open BorrowCheck.LLBCA (SharedSubtypeMixed AccessCoherentMixed)

/-- The pullback of a source-constructor refinement `base → target` with a mixed source side:
    the two views of the source are `⊢_G ≤ˢ` comparisons, the base comparison and the
    pulled-back bound stay BC's in the skeleton `Γ`. -/
def SourceConstructorRefines.Pullback (D : DeclCtx) (Δ : LLBCA.TyVarCtx) (Γ : LLBCA.LftCtx)
    (G Gb : Finset Lifetime) (base target : Value) : Prop :=
  ∀ {initial source : Value}, initial.WellFormedV D Δ.toBC → initial.Closed →
    initial.AllValidLifetimes Γ.toLftCtx → base.AllValidLifetimes Γ.toLftCtx → base.Closed →
    source.AllValidLifetimes Γ.toLftCtx → AccessCoherentMixed D Δ Γ G source →
    SharedSubtypeMixed D Δ Γ Gb .circ initial base → SharedSubtypeMixed D Δ Γ G .circ source initial →
    SharedSubtypeMixed D Δ Γ G .circ source target →
    ∃ ζ, SourceConstructorRefines D Γ.toLftCtx initial ζ ∧ SharedSubtypeMixed D Δ Γ G .circ source ζ ∧
      SharedSubtypeMixed D Δ Γ Gb .circ ζ target

private theorem set_pairM {D : DeclCtx} {Δ : LLBCA.TyVarCtx} {Γ : LLBCA.LftCtx}
    {G : Finset Lifetime} {vs ws : List Value} {new new' : Value} {i : Nat}
    (hlen : vs.length = ws.length)
    (hs : ∀ j (hj : j < vs.length), SharedSubtypeMixed D Δ Γ G .circ vs[j] ws[j])
    (hn : SharedSubtypeMixed D Δ Γ G .circ new new') :
    ∀ j (hj : j < (vs.set i new).length),
      SharedSubtypeMixed D Δ Γ G .circ (vs.set i new)[j]
        ((ws.set i new')[j]'(by simpa only [List.length_set, ← hlen] using hj)) := by
  intro j hj
  by_cases hji : j = i
  · subst j
    simpa only [List.getElem_set_self] using hn
  · simp only [List.getElem_set, if_neg (Ne.symm hji)]
    exact hs j (by simpa only [List.length_set] using hj)

private theorem values_closed_mem :
    ∀ {τs : List Value}, Values.ClosedIn [] τs → ∀ τ ∈ τs, τ.Closed
  | [], _, _, hτ => by simp at hτ
  | σ :: σs, h, τ, hτ => by
      rcases List.mem_cons.mp hτ with rfl | hτ
      · exact h.1
      · exact values_closed_mem h.2 τ hτ

theorem SourceConstructorRefines.pullback_legacy
    {D : DeclCtx} {Δ : LLBCA.TyVarCtx} {Γ : LLBCA.LftCtx} {G Gb : Finset Lifetime} {base target : Value}
    (hD : D.WellFormed) (hG : Gb ⊆ G) (h : ConstructorRefines D base target) :
    Pullback D Δ Γ G Gb base target := by
  intro initial source hw hicl hli hlb hbc hls hco hb hs ht
  obtain ⟨ζ, hc, hv, ht⟩ := SharedSubtypeMixed.constructor_pullback_mixed hD hG hw hicl hli hlb hbc hb h hs ht
  exact ⟨ζ, .legacy hc, hv, ht⟩

theorem SourceConstructorRefines.pullback_trans
    {D : DeclCtx} {Δ : LLBCA.TyVarCtx} {Γ : LLBCA.LftCtx} {G Gb : Finset Lifetime} {base middle target : Value}
    (hD : D.WellFormed)
    (h₀ : SourceConstructorRefines D Γ.toLftCtx base middle)
    (h₁ : SourceConstructorRefines D Γ.toLftCtx middle target)
    (ih₀ : Pullback D Δ Γ G Gb base middle) (ih₁ : Pullback D Δ Γ G Gb middle target) :
    Pullback D Δ Γ G Gb base target := by
  intro initial source hw hicl hli hlb hbc hls hco hb hs ht
  have hwb : base.WellFormedV D Δ.toBC := ⟨hbc, (hb.wellFormedL_iff hD).mp hw.toL⟩
  have hwm := h₀.wellFormedV hD hwb
  have hlm := (h₀.initial_supportRec hD hwb).1 Γ.toLftCtx hlb
  obtain ⟨ζ₀, hc₀, hs₀, ht₀⟩ := ih₀ hw hicl hli hlb hbc hls hco hb hs
    (.transRule ht (.of_bc (h₁.sharedSubtypeRec hD hwm)))
  have hw₀ := hc₀.wellFormedV hD hw
  have hcl₀ := ((hc₀.sharedSubtypeRec (Γ := Γ.toLftCtx) hD hw).closed_iff hD).mpr hicl
  have hl₀ := (hc₀.initial_supportRec hD hw).1 Γ.toLftCtx hli
  obtain ⟨ζ₁, hc₁, hs₁, ht₁⟩ := ih₁ hw₀ hcl₀ hl₀ hlm hwm.1 hls hco ht₀ hs₀ ht
  exact ⟨ζ₁, .trans hc₀ hc₁, hs₁, ht₁⟩

theorem SourceConstructorRefines.pullback_reserved
    {D : DeclCtx} {Δ : LLBCA.TyVarCtx} {Γ : LLBCA.LftCtx} {G Gb : Finset Lifetime}
    {a b : Lifetime} {p f old new initial source : Value}
    (hD : D.WellFormed) (hG : Gb ⊆ G) (ha : LftLive Γ.toLftCtx a) (hb : LftLiveOpt Γ.toLftCtx (some b))
    (h : SourceConstructorRefines D Γ.toLftCtx old new) (ih : Pullback D Δ Γ G Gb old new)
    (hw : initial.WellFormedV D Δ.toBC) (hicl : initial.Closed) (hli : initial.AllValidLifetimes Γ.toLftCtx)
    (hlb : (Value.resLoan (some a) p old (some b) f).AllValidLifetimes Γ.toLftCtx)
    (hbc : (Value.resLoan (some a) p old (some b) f).Closed)
    (hls : source.AllValidLifetimes Γ.toLftCtx) (hco : AccessCoherentMixed D Δ Γ G source)
    (hbase : SharedSubtypeMixed D Δ Γ Gb .circ initial (.resLoan (some a) p old (some b) f))
    (hold : SharedSubtypeMixed D Δ Γ G .circ source initial)
    (hnew : SharedSubtypeMixed D Δ Γ G .circ source (.resLoan (some a) p new (some b) f)) :
    ∃ ζ, SourceConstructorRefines D Γ.toLftCtx initial ζ ∧ SharedSubtypeMixed D Δ Γ G .circ source ζ ∧
      SharedSubtypeMixed D Δ Γ Gb .circ ζ (.resLoan (some a) p new (some b) f) := by
  have hci : AccessCoherentMixed D Δ Γ G initial := hco.mono hold
  have hws := (hold.wellFormedL_iff hD).mpr hw.toL
  have hslc : source.LCv [] := Value.ClosedIn.toLCv ((hold.closed_iff hD).mpr hicl)
  rcases hbase.live_reserved_source (β := some b) ha with ⟨α, p₀, c₀, β, f₀, rfl⟩ | hml | hsl
  · cases β with
    | none =>
        have hαn := hci.resLoan_empty_observer_var hli hw.1.1
        cases α with
        | some α => simp at hαn
        | none =>
        have hh := Value.WellFormedV.resLoan_iff.mp hw
        have forward : SharedSubtypeMixed D Δ Γ G .circ (.resLoan none p₀ c₀ none f₀) f₀ :=
          .transRule (.resLoanActivate (α := none) (β := none) rfl rfl .empty hh.1
              (hh.1.symm.trans hh.2.1))
            (.mutLoanDeadLeft (α := none) rfl rfl .empty (.refl rfl))
        have backward : SharedSubtypeMixed D Δ Γ Gb .circ f₀ (.resLoan none p₀ c₀ none f₀) :=
          .transRule (.mutLoanRight (α := none) rfl rfl (.refl rfl))
            (.resLoanDeadRight (α := none) (β := none) rfl rfl .empty hh.1
              (hh.1.symm.trans hh.2.1))
        obtain ⟨ζ, hc, hs, ht⟩ :=
          pullback_reserved hD hG ha hb h ih hh.2.2.2.2.1 hicl.2.2.2.2 hli.unfoldStep.2.2.2.2 hlb
            hbc hls hco (.transRule backward hbase) (.transRule hold forward) hnew
        have hζ := hc.sharedSubtypeRec hD hh.2.2.2.2.1
        have hcompat := hζ.toCompatRec_target hD hh.2.2.2.2.1.2
        have hwrapped := hc.resLoanFuture (a := none) (p := p₀) (c := c₀)
        have hwrappedW := hwrapped.wellFormedV hD hw
        exact ⟨_, hwrapped, .transRule
          (.mutLoanRight (α := none) rfl rfl (by rw [LLBCA.LftCtx.kill_none]; exact hs))
          (.resLoanDeadRight (α := none) (β := none) rfl rfl .empty hh.1
            (hh.1.symm.trans (hh.2.1.trans hcompat.symm))),
          .transRule (.of_bc ((InitialLoanPath.resLoan (α := none) (β := none) rfl .empty
            (.refl rfl)).toSharedRec hwrappedW.2)) ht⟩
    | some β =>
        have hn : ¬ LftDead Γ.toLftCtx (some β) :=
          LftLiveOpt.not_dead (LftLiveOptV_free.mp hli.unfoldStep.2.1)
        obtain ⟨hα, hβ, hp, hc₀, hf⟩ := hbase.live_reserved_current (β' := some b) ha hn
        cases α with
        | none => exact ((LftDead.empty.leDead hα).not_live ha).elim
        | some α =>
            obtain ⟨s, he, hdepth, hsw, hsl, hsc, hs, rebuild⟩ :=
              hold.coherent_reserved_currentL (b := some β) hD hws hls hco
                (LftLiveOptV_free.mp hli.unfoldStep.1)
            obtain ⟨s', he', hdepth', hsw', hsl', hsc', hs', rebuild'⟩ :=
              hnew.coherent_reserved_currentL (b := some b) hD hws hls hco ha
            cases Option.some.inj (he.symm.trans he')
            obtain ⟨ζ, hζ, hsource, htarget⟩ :=
              ih (Value.WellFormedV.resLoan_iff.mp hw).2.2.2.1 hicl.2.2.1 hli.unfoldStep.2.2.2.1
                hlb.unfoldStep.2.2.2.1 hbc.2.2.1 hsl hsc hc₀ hs hs'
            exact ⟨_, .resLoanCurrent (LftLiveOptV_free.mp hli.unfoldStep.1)
                (LftLiveOptV_free.mp hli.unfoldStep.2.1) hζ, rebuild ζ hsource,
              .resLoan rfl rfl hα hβ hp htarget hf⟩
  · obtain ⟨α, child, rfl⟩ := hml
    have hd : LftDead Γ.toLftCtx α := by
      by_contra hn
      have blocked : LLBCA.SharedReservedRoot D Δ Γ Gb false none (.tuple []) (.mutLoan α child) :=
        fun hd => (hn (by rwa [LftVar.toFree?_monadLift] at hd)).elim
      have ho := LLBCA.SharedReservedRoot.transport hbase blocked
      rcases ho.1 with hd | ho
      · exact hd.not_live ha
      · cases ho.1
    cases α with
    | some α => exact (LftLiveOpt.not_dead (LftLiveOptV_free.mp hli.unfoldStep.1) hd).elim
    | none =>
        obtain ⟨ζ, hc, hs, ht⟩ := pullback_reserved hD hG ha hb h ih
          (Value.WellFormedV.mutLoan_iff.mp hw).1 hicl.2 hli.unfoldStep.2 hlb hbc hls hco
          (.transRule (.mutLoanRight (α := none) rfl rfl (.refl rfl)) hbase)
          (.transRule hold (.mutLoanDeadLeft (α := none) rfl rfl .empty (.refl rfl))) hnew
        exact ⟨_, .mutLoan hc, .mutLoanRight (α := none) rfl rfl
            (by rw [LLBCA.LftCtx.kill_none]; exact hs),
          .mutLoanDeadLeft (α := none) rfl rfl .empty ht⟩
  · obtain ⟨α, child, rfl⟩ := hsl
    obtain ⟨ζ, hc, hs, ht⟩ := pullback_reserved hD hG ha hb h ih
      (Value.WellFormedV.shrLoan_iff.mp hw).1 hicl.2 hli.unfoldStep.2 hlb hbc hls hco
      (.transRule (.shrLoanRight rfl rfl (.refl rfl)) hbase)
      (.transRule hold (.shrLoanLeft rfl rfl (.refl rfl))) hnew
    exact ⟨_, .shrLoan hc, .shrLoanRight rfl rfl hs, .shrLoanLeft rfl rfl ht⟩
termination_by sizeOf initial

private theorem pullback_initial_loans
    {D : DeclCtx} {Δ : LLBCA.TyVarCtx} {Γ : LLBCA.LftCtx} {G Gb : Finset Lifetime} {base target initial source : Value}
    (hD : D.WellFormed) (hG : Gb ⊆ G) (hhead : base.ConstructorHead)
    (direct : ∀ {initial source : Value}, initial.WellFormedV D Δ.toBC → initial.Closed →
      initial.AllValidLifetimes Γ.toLftCtx → base.AllValidLifetimes Γ.toLftCtx → base.Closed →
      source.AllValidLifetimes Γ.toLftCtx → AccessCoherentMixed D Δ Γ G source →
      SharedSubtypeMixed D Δ Γ Gb .circ initial base → SharedSubtypeMixed D Δ Γ G .circ source initial →
      SharedSubtypeMixed D Δ Γ G .circ source target →
      (∀ α c, initial ≠ .mutLoan α c) →
      (∀ α c, initial ≠ .shrLoan α c) →
      (∀ α p c β f, initial ≠ .resLoan α p c β f) →
      ∃ ζ, SourceConstructorRefines D Γ.toLftCtx initial ζ ∧ SharedSubtypeMixed D Δ Γ G .circ source ζ ∧
        SharedSubtypeMixed D Δ Γ Gb .circ ζ target)
    (hw : initial.WellFormedV D Δ.toBC) (hicl : initial.Closed) (hli : initial.AllValidLifetimes Γ.toLftCtx)
    (hlb : base.AllValidLifetimes Γ.toLftCtx) (hbc : base.Closed)
    (hls : source.AllValidLifetimes Γ.toLftCtx)
    (hco : AccessCoherentMixed D Δ Γ G source)
    (hbase : SharedSubtypeMixed D Δ Γ Gb .circ initial base) (hold : SharedSubtypeMixed D Δ Γ G .circ source initial)
    (hnew : SharedSubtypeMixed D Δ Γ G .circ source target) :
    ∃ ζ, SourceConstructorRefines D Γ.toLftCtx initial ζ ∧ SharedSubtypeMixed D Δ Γ G .circ source ζ ∧
      SharedSubtypeMixed D Δ Γ Gb .circ ζ target := by
  classical
  by_cases hm : ∃ α c, initial = .mutLoan α c
  · obtain ⟨α, c, rfl⟩ := hm
    have hd := hbase.constructor_mutLoan_dead rfl hlb hhead
    rcases α with _ | ⟨α⟩ | b
    · obtain ⟨ζ, hc, hs, ht⟩ := pullback_initial_loans hD hG hhead direct
        (Value.WellFormedV.mutLoan_iff.mp hw).1 hicl.2 hli.unfoldStep.2 hlb hbc hls hco
        (.transRule (.mutLoanRight (α := none) rfl rfl (.refl rfl)) hbase)
        (.transRule hold (.mutLoanDeadLeft (α := none) rfl rfl .empty (.refl rfl))) hnew
      exact ⟨_, .mutLoan hc, .mutLoanRight (α := none) rfl rfl
          (by rw [LLBCA.LftCtx.kill_none]; exact hs),
        .mutLoanDeadLeft (α := none) rfl rfl .empty ht⟩
    · exact (LftLiveOpt.not_dead (LftLiveOptV_free.mp hli.unfoldStep.1) hd).elim
    · exact (LftLiveOptV_bound hli.unfoldStep.1).elim
  by_cases hsl : ∃ α c, initial = .shrLoan α c
  · obtain ⟨α, c, rfl⟩ := hsl
    obtain ⟨a₀, rfl⟩ := LftVar.exists_monadLift_of_closed hicl.1
    obtain ⟨ζ, hc, hs, ht⟩ := pullback_initial_loans hD hG hhead direct
      (Value.WellFormedV.shrLoan_iff.mp hw).1 hicl.2 hli.unfoldStep.2 hlb hbc hls hco
      (.transRule (.shrLoanRight rfl rfl (.refl rfl)) hbase)
      (.transRule hold (.shrLoanLeft rfl rfl (.refl rfl))) hnew
    exact ⟨_, .shrLoan hc, .shrLoanRight rfl rfl hs, .shrLoanLeft rfl rfl ht⟩
  by_cases hrl : ∃ α p c β f, initial = .resLoan α p c β f
  · obtain ⟨α, p, c, β, f, rfl⟩ := hrl
    have hd := hbase.constructor_resLoan_dead rfl hlb hhead
    rcases β with _ | ⟨β⟩ | b
    · have hci : AccessCoherentMixed D Δ Γ G (.resLoan α p c none f) := hco.mono hold
      obtain rfl := hci.resLoan_empty_observer_var hli hw.1.1
      have hh := Value.WellFormedV.resLoan_iff.mp hw
      have forward : SharedSubtype D Δ.toBC Γ.toLftCtx (.resLoan none p c none f) f :=
        (InitialLoanPath.resLoan (α := none) (β := none) rfl .empty (.refl rfl)).toSharedRec hw.2
      have backward : SharedSubtypeMixed D Δ Γ Gb .circ f (.resLoan none p c none f) :=
        .transRule (.mutLoanRight (α := none) rfl rfl (.refl rfl))
          (.resLoanDeadRight (α := none) (β := none) rfl rfl .empty hh.1
            (hh.1.symm.trans hh.2.1))
      obtain ⟨ζ, hc, hs, ht⟩ := pullback_initial_loans hD hG hhead direct
        hh.2.2.2.2.1 hicl.2.2.2.2 hli.unfoldStep.2.2.2.2 hlb hbc hls hco
        (.transRule backward hbase) (.transRule hold (.of_bc forward)) hnew
      have hζ := hc.sharedSubtypeRec hD hh.2.2.2.2.1
      have hcompat := hζ.toCompatRec_target hD hh.2.2.2.2.1.2
      have hwrapped := hc.resLoanFuture (a := none) (p := p) (c := c)
      have hww := hwrapped.wellFormedV hD hw
      exact ⟨_, hwrapped, .transRule
          (.mutLoanRight (α := none) rfl rfl (by rw [LLBCA.LftCtx.kill_none]; exact hs))
        (.resLoanDeadRight (α := none) (β := none) rfl rfl .empty hh.1
          (hh.1.symm.trans (hh.2.1.trans hcompat.symm))),
        .transRule (.of_bc ((InitialLoanPath.resLoan (α := none) (β := none) rfl .empty
          (.refl rfl)).toSharedRec hww.2)) ht⟩
    · exact (LftLiveOpt.not_dead (LftLiveOptV_free.mp hli.unfoldStep.2.1) hd).elim
    · exact (LftLiveOptV_bound hli.unfoldStep.2.1).elim
  exact direct hw hicl hli hlb hbc hls hco hbase hold hnew
    (by simpa only [not_exists] using hm) (by simpa only [not_exists] using hsl)
    (by simpa only [not_exists] using hrl)
termination_by sizeOf initial

theorem SourceConstructorRefines.pullback_box
    {D : DeclCtx} {Δ : LLBCA.TyVarCtx} {Γ : LLBCA.LftCtx} {G Gb : Finset Lifetime} {old new : Value}
    (hD : D.WellFormed) (hG : Gb ⊆ G) (ih : Pullback D Δ Γ G Gb old new) :
    Pullback D Δ Γ G Gb (.box old) (.box new) := by
  intro initial source hw hicl hli hlb hbc hls hco hbase hold hnew
  apply pullback_initial_loans (base := .box old) hD hG trivial ?_ hw hicl hli hlb hbc hls hco hbase hold hnew
  intro initial source hw hicl hli hlb hbc hls hco hbase hold hnew hm hsl hrl
  obtain ⟨i, rfl, hb⟩ := hbase.box_source hm hsl hrl
  have hws := (hold.wellFormedL_iff hD).mpr hw.toL
  have hslc : source.LCv [] := Value.ClosedIn.toLCv ((hold.closed_iff hD).mpr hicl)
  obtain ⟨s, he, hn, hs⟩ := hold.box_source_viewRec hws hslc
  obtain ⟨s', he', hn', hs'⟩ := hnew.box_source_viewRec hws hslc
  cases Value.box.inj (he.symm.trans he')
  have hslive := Value.accessHead_allLive hls
  rw [he] at hslive
  rw [Value.AllValidLifetimes_box] at hslive hli hlb
  have hsc : AccessCoherentMixed D Δ Γ G (.box s) := hco.mono hn
  obtain ⟨ζ, hc, hv, ht⟩ := ih (Value.WellFormedV.box_iff.mp hw) hicl
    hli hlb hbc hslive hsc.box hb hs hs'
  exact ⟨_, .box hc, .transRule hn (.box rfl rfl hv), .box rfl rfl ht⟩


theorem accessHead_borrowCurrent (v : Value) :
    (accessHead v).borrowCurrent = v.borrowCurrent := by
  cases v with
  | mutLoan α c | shrLoan α c => exact accessHead_borrowCurrent c
  | resLoan α p c β f => exact accessHead_borrowCurrent f
  | lit | symbolic | ifThenElse | var | tuple | mutBorrow | shrBorrow | resBorrow
  | box | adt | cons | bot | fnPtr => rfl

theorem SourceConstructorRefines.pullback_mutBorrow
    {D : DeclCtx} {Δ : LLBCA.TyVarCtx} {Γ : LLBCA.LftCtx} {G Gb : Finset Lifetime} {a : Lifetime} {p old new : Value}
    (hD : D.WellFormed) (hG : Gb ⊆ G) (ih : Pullback D Δ Γ G Gb old new) :
    Pullback D Δ Γ G Gb (.mutBorrow (some a) p old) (.mutBorrow (some a) p new) := by
  intro initial source hw hicl hli hlb hbc hls hco hbase hold hnew
  apply pullback_initial_loans (base := .mutBorrow (some a) p old)
    hD hG trivial ?_ hw hicl hli hlb hbc hls hco hbase hold hnew
  intro initial source hw hicl hli hlb hbc hls hco hbase hold hnew hm hsl hrl
  classical
  have hws := (hold.wellFormedL_iff hD).mpr hw.toL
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
            obtain ⟨s, he, hs, rebuild⟩ := hold.resBorrow_initial_projectionRec hws hslc
              (LftLiveOptV_free.mp hli.unfoldStep.2.1)
            obtain ⟨s', he', hs'⟩ := hnew.borrowCurrent (LftLiveOptV_free.mp hlb.unfoldStep.1)
            cases Option.some.inj (he.symm.trans he')
            have hslive := Value.borrowCurrent_allValid hls he
            have hview : SharedSubtypeMixed D Δ Γ G .circ source (.mutBorrow (some β) f₀ p₀) :=
              .transRule hold (.resBorrowActivate (α := none) (β := some β) rfl rfl .empty)
            obtain ⟨γ, q, x, hhead, hn, hγ, hq, hx⟩ :=
              hview.mutBorrow_source_viewRec hws hslc (LftLiveOptV_free.mp hli.unfoldStep.2.1)
            have heq : some x = some s := by
              simpa only [hhead, Value.borrowCurrent] using
                (accessHead_borrowCurrent source).trans he
            cases Option.some.inj heq
            have hheadLive := Value.accessHead_allLive hls
            rw [hhead] at hheadLive
            have hcmb : AccessCoherentMixed D Δ Γ G (.mutBorrow (some γ) q s) := hco.mono hn
            have hsc : AccessCoherentMixed D Δ Γ G s := hcmb.mutBorrow hheadLive
            obtain ⟨ζ, hc, hv, ht⟩ := ih (Value.WellFormedV.resBorrow_iff.mp hw).2.1 hicl.2.1
              hli.unfoldStep.2.2.1 hlb.unfoldStep.2.2 hbc.2.2 hslive hsc hp hs hs'
            exact ⟨_, .resBorrowCurrent hc, rebuild ζ hv,
              .transRule (.resBorrowActivate (α := none) (β := some β) rfl rfl .empty)
                (.mutBorrow rfl rfl hβ hf ht)⟩
  have hrb : ∀ α p β f, initial ≠ .resBorrow α p β f := by simpa only [not_exists] using hrb
  obtain ⟨α, q, i, rfl, hα, hp, hb⟩ :=
    hbase.mutBorrow_source (LftLiveOpt.not_dead (LftLiveOptV_free.mp hlb.unfoldStep.1)) hm hsl hrl hrb
  obtain ⟨β, r, s, he, hn, hβ, hq, hs⟩ := hold.mutBorrow_source_viewRec hws hslc
    (LftLiveOptV_free.mp hli.unfoldStep.1)
  obtain ⟨β', r', s', he', hn', hβ', hq', hs'⟩ := hnew.mutBorrow_source_viewRec hws hslc (LftLiveOptV_free.mp hlb.unfoldStep.1)
  obtain ⟨heβ, rfl, rfl⟩ := Value.mutBorrow.inj (he.symm.trans he')
  cases Option.some.inj heβ
  have hslive := Value.accessHead_allLive hls
  rw [he] at hslive
  have hsc : AccessCoherentMixed D Δ Γ G (.mutBorrow (some β) r s) := hco.mono hn
  obtain ⟨ζ, hc, hv, ht⟩ := ih (Value.WellFormedV.mutBorrow_iff.mp hw).2.2.1 hicl.2.2
    hli.unfoldStep.2.2 hlb.unfoldStep.2.2 hbc.2.2 hslive.unfoldStep.2.2 (hsc.mutBorrow hslive) hb hs hs'
  exact ⟨_, .mutBorrow hc, .transRule hn (.mutBorrow rfl rfl hβ hq hv),
    .mutBorrow rfl rfl hα hp ht⟩

theorem SourceConstructorRefines.pullback_shrBorrow
    {D : DeclCtx} {Δ : LLBCA.TyVarCtx} {Γ : LLBCA.LftCtx} {G Gb : Finset Lifetime} {a : Lifetime} {old new : Value}
    (hD : D.WellFormed) (hG : Gb ⊆ G) (ih : Pullback D Δ Γ G Gb old new) :
    Pullback D Δ Γ G Gb (.shrBorrow (some a) old) (.shrBorrow (some a) new) := by
  intro initial source hw hicl hli hlb hbc hls hco hbase hold hnew
  apply pullback_initial_loans (base := .shrBorrow (some a) old)
    hD hG trivial ?_ hw hicl hli hlb hbc hls hco hbase hold hnew
  intro initial source hw hicl hli hlb hbc hls hco hbase hold hnew hm hsl hrl
  have hws := (hold.wellFormedL_iff hD).mpr hw.toL
  have hslc : source.LCv [] := Value.ClosedIn.toLCv ((hold.closed_iff hD).mpr hicl)
  obtain ⟨α, i, rfl, hα, hb⟩ :=
    hbase.shrBorrow_source (LftLiveOpt.not_dead (LftLiveOptV_free.mp hlb.unfoldStep.1)) hm hsl hrl
  obtain ⟨β, s, he, hn, hβ, hs⟩ := hold.shrBorrow_source_viewRec hws hslc
    (LftLiveOptV_free.mp hli.unfoldStep.1)
  obtain ⟨β', s', he', hn', hβ', hs'⟩ := hnew.shrBorrow_source_viewRec hws hslc (LftLiveOptV_free.mp hlb.unfoldStep.1)
  obtain ⟨heβ, rfl⟩ := Value.shrBorrow.inj (he.symm.trans he')
  cases Option.some.inj heβ
  have hslive := Value.accessHead_allLive hls
  rw [he] at hslive
  have hsc : AccessCoherentMixed D Δ Γ G (.shrBorrow (some β) s) := hco.mono hn
  obtain ⟨ζ, hc, hv, ht⟩ := ih (Value.WellFormedV.shrBorrow_iff.mp hw).1 hicl.2
    hli.unfoldStep.2 hlb.unfoldStep.2 hbc.2 hslive.unfoldStep.2 (hsc.shrBorrow hslive) hb hs hs'
  exact ⟨_, .shrBorrow hc, .transRule hn (.shrBorrow rfl rfl hβ hv),
    .shrBorrow rfl rfl hα ht⟩

theorem SourceConstructorRefines.pullback_mutLoan
    {D : DeclCtx} {Δ : LLBCA.TyVarCtx} {Γ : LLBCA.LftCtx} {G Gb : Finset Lifetime} {old new : Value}
    (ih : Pullback D Δ Γ G Gb old new) :
    Pullback D Δ Γ G Gb (.mutLoan none old) (.mutLoan none new) := by
  intro initial source hw hicl hli hlb hbc hls hco hbase hold hnew
  obtain ⟨ζ, hc, hv, ht⟩ := ih hw hicl hli hlb.unfoldStep.2 hbc.2 hls hco
    (.transRule hbase (.mutLoanDeadLeft (α := none) rfl rfl .empty (.refl rfl))) hold
    (.transRule hnew (.mutLoanDeadLeft (α := none) rfl rfl .empty (.refl rfl)))
  exact ⟨ζ, hc, hv, .mutLoanRight (α := none) rfl rfl (by rw [LLBCA.LftCtx.kill_none]; exact ht)⟩

theorem SourceConstructorRefines.pullback_shrLoan
    {D : DeclCtx} {Δ : LLBCA.TyVarCtx} {Γ : LLBCA.LftCtx} {G Gb : Finset Lifetime} {a : Option LftVar} {old new : Value}
    (ih : Pullback D Δ Γ G Gb old new) :
    Pullback D Δ Γ G Gb (.shrLoan a old) (.shrLoan a new) := by
  intro initial source hw hicl hli hlb hbc hls hco hbase hold hnew
  obtain ⟨a₀, rfl⟩ := LftVar.exists_monadLift_of_closed hbc.1
  obtain ⟨ζ, hc, hv, ht⟩ := ih hw hicl hli hlb.unfoldStep.2 hbc.2 hls hco
    (.transRule hbase (.shrLoanLeft rfl rfl (.refl rfl))) hold
    (.transRule hnew (.shrLoanLeft rfl rfl (.refl rfl)))
  exact ⟨ζ, hc, hv, .shrLoanRight rfl rfl ht⟩

theorem SourceConstructorRefines.pullback_resLoanFuture
    {D : DeclCtx} {Δ : LLBCA.TyVarCtx} {Γ : LLBCA.LftCtx} {G Gb : Finset Lifetime} {a : Option LftVar} {p c old new : Value}
    (hD : D.WellFormed) (hG : Gb ⊆ G) (h : SourceConstructorRefines D Γ.toLftCtx old new)
    (ih : Pullback D Δ Γ G Gb old new) :
    Pullback D Δ Γ G Gb (.resLoan a p c none old) (.resLoan a p c none new) := by
  intro initial source hw hicl hli hlb hbc hls hco hbase hold hnew
  have hcb : AccessCoherentMixed D Δ Γ G (.resLoan a p c none old) := hco.mono (.transRule hold (hbase.mono (Ctx.Le.refl _) (Ctx.Le.killSet_subset _ hG)))
  obtain rfl := hcb.resLoan_empty_observer_var hlb hbc.1
  have hwb : (Value.resLoan none p c none old).WellFormedV D Δ.toBC :=
    ⟨hbc, (hbase.wellFormedL_iff hD).mp hw.toL⟩
  have hwt := (h.resLoanFuture (a := none) (p := p) (c := c)).wellFormedV hD hwb
  obtain ⟨ζ, hc, hv, ht⟩ := ih hw hicl hli hlb.unfoldStep.2.2.2.2 hbc.2.2.2.2 hls hco
    (.transRule hbase (.of_bc ((InitialLoanPath.resLoan (α := none) (β := none) rfl .empty
      (.refl rfl)).toSharedRec hwb.2))) hold
    (.transRule hnew (.of_bc ((InitialLoanPath.resLoan (α := none) (β := none) rfl .empty
      (.refl rfl)).toSharedRec hwt.2)))
  have hh := Value.WellFormedV.resLoan_iff.mp hwt
  exact ⟨ζ, hc, hv, .transRule
    (.mutLoanRight (α := none) rfl rfl (by rw [LLBCA.LftCtx.kill_none]; exact ht))
    (.resLoanDeadRight (α := none) (β := none) rfl rfl .empty hh.1 (hh.1.symm.trans hh.2.1))⟩

theorem SourceConstructorRefines.pullback_resBorrowCurrent
    {D : DeclCtx} {Δ : LLBCA.TyVarCtx} {Γ : LLBCA.LftCtx} {G Gb : Finset Lifetime} {b : LftVar} {f old new : Value}
    (hD : D.WellFormed) (hG : Gb ⊆ G) (ih : Pullback D Δ Γ G Gb old new) :
    Pullback D Δ Γ G Gb (.resBorrow none old (some b) f) (.resBorrow none new (some b) f) := by
  intro initial source hw hicl hli hlb hbc hls hco hbase hold hnew
  obtain ⟨b, rfl⟩ := LftVar.free_of_LC_nil hbc.2.2.1
  obtain ⟨ζ, hc, hv, ht⟩ := pullback_mutBorrow (p := f) hD hG ih hw hicl hli
    (BC.Value.AllValidLifetimes.ofUnfoldStep ⟨hlb.unfoldStep.2.1, hlb.unfoldStep.2.2.2, hlb.unfoldStep.2.2.1⟩) ⟨hbc.2.2.1, hbc.2.2.2, hbc.2.1⟩ hls hco
    (.transRule hbase (.resBorrowActivate (α := none) (β := some b) rfl rfl .empty)) hold
    (.transRule hnew (.resBorrowActivate (α := none) (β := some b) rfl rfl .empty))
  exact ⟨ζ, hc, hv, .transRule ht (.resBorrowRight (α := none) (β := some b) rfl rfl)⟩

theorem SourceConstructorRefines.pullback_tuple
    {D : DeclCtx} {Δ : LLBCA.TyVarCtx} {Γ : LLBCA.LftCtx} {G Gb : Finset Lifetime} {vs : List Value} {i : Nat} {new : Value}
    (hD : D.WellFormed) (hG : Gb ⊆ G) (hi : i < vs.length) (ih : Pullback D Δ Γ G Gb vs[i] new) :
    Pullback D Δ Γ G Gb (.tuple vs) (.tuple (vs.set i new)) := by
  intro initial source hw hicl hli hlb hbc hls hco hbase hold hnew
  apply pullback_initial_loans (base := .tuple vs)
    hD hG trivial ?_ hw hicl hli hlb hbc hls hco hbase hold hnew
  intro initial source hw hicl hli hlb hbc hls hco hbase hold hnew hm hsl hrl
  obtain ⟨is, rfl, hlen, hb⟩ := hbase.tuple_source hm hsl hrl
  have hws := (hold.wellFormedL_iff hD).mpr hw.toL
  have hslc : source.LCv [] := Value.ClosedIn.toLCv ((hold.closed_iff hD).mpr hicl)
  obtain ⟨ss, he, hn, hs⟩ := hold.tuple_source_viewRec hws hslc
  obtain ⟨ss', he', hn', hs'⟩ := hnew.tuple_source_viewRec hws hslc
  cases Value.tuple.inj (he.symm.trans he')
  have hlenS := hs.length_eq
  have hii : i < is.length := by omega
  have his : i < ss.length := by omega
  have hslive := Value.accessHead_allLive hls
  rw [he] at hslive
  have hsc : AccessCoherentMixed D Δ Γ G (.tuple ss) := hco.mono hn
  have hnewi : SharedSubtypeMixed D Δ Γ G .circ ss[i] new := by
    simpa only [List.get_eq_getElem, List.getElem_set_self] using
      hs'.get (i := i) his (by simpa using hi)
  obtain ⟨ζ, hc, hv, ht⟩ := ih
    ((Value.WellFormedV.tuple_iff.mp hw) _ (List.getElem_mem hii))
    (values_closed_mem hicl _ (List.getElem_mem hii))
    (Values.AllValidLifetimes.getElem hli.unfoldStep i hii)
    (Values.AllValidLifetimes.getElem hlb.unfoldStep i hi)
    (Values.LC_iff.mp hbc _ (List.getElem_mem hi))
    (Values.AllValidLifetimes.getElem hslive.unfoldStep i his)
    (hsc.tuple_field his hslive.unfoldStep) (hb i hii) (hs.get (i := i) his hii) hnewi
  refine ⟨_, .tuple_at hii hc, .transRule hn
    (.tuple rfl rfl (by simpa using hlenS) ?_),
    .tuple rfl rfl (by simpa using hlen) (set_pairM hlen hb ht)⟩
  intro j hj
  by_cases hij : i = j
  · subst j
    simpa only [List.getElem_set_self] using hv
  · simp only [List.getElem_set, if_neg hij]
    exact hs.get hj (by omega)

theorem SourceConstructorRefines.pullback_cons
    {D : DeclCtx} {Δ : LLBCA.TyVarCtx} {Γ : LLBCA.LftCtx} {G Gb : Finset Lifetime} {T : String} {n : Nat}
    {args vs : List Value} {i : Nat} {new : Value}
    (hD : D.WellFormed) (hG : Gb ⊆ G) (hi : i < vs.length) (ih : Pullback D Δ Γ G Gb vs[i] new) :
    Pullback D Δ Γ G Gb (.cons T n args vs) (.cons T n args (vs.set i new)) := by
  intro initial source hw hicl hli hlb hbc hls hco hbase hold hnew
  apply pullback_initial_loans (base := .cons T n args vs)
    hD hG trivial ?_ hw hicl hli hlb hbc hls hco hbase hold hnew
  intro initial source hw hicl hli hlb hbc hls hco hbase hold hnew hm hsl hrl
  have finish {is iargs : List Value}
      (hcinit : ConstructorRefines D initial (.cons T n iargs is))
      (hforward : SharedSubtype D Δ.toBC Γ.toLftCtx initial (.cons T n iargs is))
      (hbackward : SharedSubtypeMixed D Δ Γ Gb .circ (.cons T n iargs is) initial)
      (hlin : (Value.cons T n iargs is).AllValidLifetimes Γ.toLftCtx) :
      ∃ ζ, SourceConstructorRefines D Γ.toLftCtx initial ζ ∧ SharedSubtypeMixed D Δ Γ G .circ source ζ ∧
        SharedSubtypeMixed D Δ Γ Gb .circ ζ (.cons T n args (vs.set i new)) := by
    have hwin := hcinit.wellFormedV hD hw
    have hicl' := ((hcinit.sharedSubtypeRec (Γ := Γ.toLftCtx) hD hw).closed_iff hD).mpr hicl
    have hbase' := SharedSubtypeMixed.transRule hbackward hbase
    have hold' := SharedSubtypeMixed.transRule hold (.of_bc hforward)
    obtain ⟨_, _, hbargs, hbfields⟩ := hbase'.cons_components hD hwin.toL hicl'
    have hws := (hold.wellFormedL_iff hD).mpr hw.toL
    have hscl : source.Closed := (hold.closed_iff hD).mpr hicl
    obtain ⟨sargs, ss, hsf, hsb, hslive⟩ :=
      hold'.coherent_cons_viewRec hD hws hscl hls hco hlin
    have hswn := (hsf.wellFormedL_iff hD).mp hws
    have hswcl := (hsf.closed_iff hD).mp hscl
    obtain ⟨_, _, hsargs, hsfields⟩ :=
      (SharedSubtypeMixed.transRule hsb hold').cons_components hD hswn hswcl
    obtain ⟨_, _, hnargs, hnfields⟩ :=
      (SharedSubtypeMixed.transRule hsb hnew).cons_components hD hswn hswcl
    have hlenI := hbfields.length_eq
    have hlenS := hsfields.length_eq
    have hii : i < is.length := by omega
    have his : i < ss.length := by omega
    have hsc : AccessCoherentMixed D Δ Γ G (.cons T n sargs ss) := hco.mono hsf
    have hn : SharedSubtypeMixed D Δ Γ G .circ ss[i] new := by
      simpa only [List.get_eq_getElem, List.getElem_set_self] using
        hnfields.get (i := i) his (by simpa using hi)
    obtain ⟨ζ, hc, hv, ht⟩ := ih
      ((Value.WellFormedV.cons_iff.mp hwin).2.2 _ (List.getElem_mem hii))
      (values_closed_mem hicl'.2 _ (List.getElem_mem hii))
      (Values.AllValidLifetimes.getElem hlin.unfoldStep i hii)
      (Values.AllValidLifetimes.getElem hlb.unfoldStep i hi)
      (Values.LC_iff.mp hbc.2 _ (List.getElem_mem hi))
      (Values.AllValidLifetimes.getElem hslive.unfoldStep i his)
      (hsc.cons_field his hslive.unfoldStep) (hbfields.get (i := i) hii hi)
      (hsfields.get (i := i) his hii) hn
    have hargsS := hsargs.length_eq
    have hargsI := hbargs.length_eq
    refine ⟨_, .trans (.legacy hcinit) (.cons_at hii hc),
      .transRule hsf (.cons rfl rfl hargsS (fun j hj => hsargs.get hj (by omega))
        (by simpa using hlenS) ?_),
      .cons rfl rfl hargsI (fun j hj => hbargs.get hj (by omega))
        (by simpa using hlenI)
        (set_pairM hlenI (fun j hj => hbfields.get hj (by omega)) ht)⟩
    intro j hj
    by_cases hij : i = j
    · subst j
      simpa only [List.getElem_set_self] using hv
    · simp only [List.getElem_set, if_neg hij]
      exact hsfields.get hj (by omega)
  rcases hbase.toKill.cons_source_head hm hsl with hadt | hcons | hreserved
  · obtain ⟨U, as, ts, rfl⟩ := hadt
    obtain ⟨as, rfl⟩ := LftVar.exists_map_ofOpt_of_closed hicl.1
    obtain ⟨rfl, Td, hT, hone, rfl, hargs, hfields⟩ :=
      hbase.folded_cons_components hD hw.toL hicl
    have hlen : as.length = Td.lifetimes.length := by
      obtain ⟨⟨Td', hd, hα, hτ⟩, hts⟩ := Value.WellFormedL.adt_iff.mp hw.toL
      cases hT.unique hd
      simpa only [List.length_map] using hα.symm
    have hforward : SharedSubtype D Δ.toBC Γ.toLftCtx (.adt U (as.map LftVar.ofOpt) ts)
        (.cons U 0 ts (Td.fieldTypes 0 as ts)) :=
      .adtStruct rfl rfl hT hlen hone rfl (fun _ _ => .refl rfl) rfl rfl (fun _ _ => .refl rfl)
    obtain ⟨hbackward, htarget, hvalid⟩ :=
      (SharedSubtype.refl rfl).constructor_common_refinement_of_subtype
        (Γ := Γ.toLftCtx) (c := 0) hD hT (by omega) hw.toL hicl
    exact finish (.fold hT (by omega)) hforward (.of_bc hbackward) (hvalid Γ.toLftCtx hli)
  · obtain ⟨U, k, ts, fs, rfl⟩ := hcons
    obtain ⟨rfl, rfl, hargs, hfields⟩ := hbase.cons_components hD hw.toL hicl
    exact finish (.refl D _) (.refl rfl) (.refl rfl) hli
  · obtain ⟨α, p, c, β, f, he⟩ := hreserved
    exact (hrl α p c β f he).elim

theorem SourceConstructorRefines.pullback
    {D : DeclCtx} {Δ : LLBCA.TyVarCtx} {Γ : LLBCA.LftCtx} {G Gb : Finset Lifetime} {base target : Value}
    (hD : D.WellFormed) (hG : Gb ⊆ G) (h : SourceConstructorRefines D Γ.toLftCtx base target) :
    Pullback D Δ Γ G Gb base target := by
  induction h using SourceConstructorRefines.shapeRec with
  | legacy h => exact pullback_legacy hD hG h
  | resLoanCurrent ha hb h ih => exact pullback_reserved hD hG ha hb h ih
  | box h ih => exact pullback_box hD hG ih
  | mutBorrow h ih => exact pullback_mutBorrow hD hG ih
  | shrBorrow h ih => exact pullback_shrBorrow hD hG ih
  | mutLoan h ih => exact pullback_mutLoan ih
  | shrLoan h ih => exact pullback_shrLoan ih
  | tuple_at hi h ih => exact pullback_tuple hD hG hi ih
  | cons_at hi h ih => exact pullback_cons hD hG hi ih
  | resLoanFuture h ih => exact pullback_resLoanFuture hD hG h ih
  | resBorrowCurrent h ih => exact pullback_resBorrowCurrent hD hG ih
  | trans h₀ h₁ ih₀ ih₁ => exact pullback_trans hD h₀ h₁ ih₀ ih₁

end BorrowCheck.BC

namespace BorrowCheck.LLBCA

theorem SharedSubtypeVT.pending_current
    {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : LLBCA.LftCtx} {Α : BC.LftSet}
    {res vis allow : Bool} {ℓ : LoanId} {a₀ b₀ a : Lifetime}
    {β α : Option Lifetime} {b : Option Lifetime} {p f promise current future : BC.Value}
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
      SharedSubtypeGhost D Δ Γ view future := by
  cases hs with
  | resLoan hv hα hβ hp hc hm hs =>
      cases hv
      have hn : ¬ BC.LftDead Γ _ := fun hd => (hd.leDead hβ).not_live hl.2.2.1
      obtain ⟨hα', hβ', hp', hc', hf'⟩ := hs.live_reserved_current ha hn
      exact ⟨_, hm, .trans hα' hα, .trans hβ hβ', hp.trans hp',
        hc.transGhost hD hw.2.2.2.1 hc', hf'⟩
  | resLoanDeadRight ht hd hp hc hi =>
      injection ht with h₁
      rw [BC.LftVar.some_free_eq_monadLift] at h₁
      subst h₁
      exact (hd.not_live ha).elim
  | resBorrowRight ht => cases ht
  | symbolicElim hv | symbolicSubtype hv | ifThenElseTrue hv
  | ifThenElseFalse hv => cases hv
  | lit hv | var hv | tuple hv | mutBorrow hv | cyclicMutBorrow hv
  | deadMutBorrow hv | shrBorrow hv | deadShrBorrow hv
  | mutLoan hv | virtualMutLoan hv | cyclicMutLoan hv
  | fakeMutLoan hv | virtualMutLoanSkip hv | fakeMutLoanSkip hv | shrLoan hv
  | box hv | botBot hv | botEnter hv | adt hv | cons hv | bot hv
  | shrLoanLeft hv | resBorrow hv | cyclicResLoan hv | cyclicResBorrow hv
  | activatedResLoan hv | activatedResBorrow hv | activatedResLoanSkip hv
  | activatedResBorrowSkip hv | fnPtr hv => cases hv
  | mutLoanRight ht | shrLoanRight ht => cases ht

/-- The value-level pullback of a source-constructor refinement `base → target`: every
    value read in `Ω` whose shared views are `initial ⊑_Gb base` and `target` has a shared
    view refining `initial` and bounding `target`. Unlike `BC.SourceConstructorRefines.Pullback`,
    the two views keep their common origin, the value itself, so the function pointers it
    holds are compared through their own pins (R5). -/
def SourceConstructorPullbackVT (D : BC.DeclCtx) (Δ : TyVarCtx) (Γ : LLBCA.LftCtx) (Ω : Env)
    (Gb : Finset Lifetime) (base target : BC.Value) : Prop :=
  ∀ {pre : Path} {v : Value} {initial : BC.Value}, EnvRead Ω pre v →
    initial.WellFormedV D Δ.toBC → initial.AllValidLifetimes Γ →
    base.AllValidLifetimes Γ → base.Closed →
    SharedSubtypeMixed D Δ Γ Gb .circ initial base →
    SharedSubtypeVT D Δ Γ v initial → SharedSubtypeVT D Δ Γ v target →
    ∃ ζ, BC.SourceConstructorRefines D Γ initial ζ ∧
      SharedSubtypeVT D Δ Γ v ζ ∧ SharedSubtypeMixed D Δ Γ Gb .circ ζ target

/-- Without function-pointer values, the shared core of the value is a common all-valid
    `⊢_ghost` lower bound of both views, and the type-level pullback applies to it. -/
private theorem pullbackVT_noFnPtr
    {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : LLBCA.LftCtx} {Gb : Finset Lifetime} {Ω : Env}
    {pre : Path} {v : Value} {initial base target : BC.Value}
    (hwf : Env.WellFormedAndLive D Δ Γ Ω) (hacyc : Ω.BorrowDepAcyclic) (hG : Gb ⊆ Γ.ghosts)
    (hctor : BC.SourceConstructorRefines D Γ base target)
    (hr : EnvRead Ω pre v) (hn : v.NoFnPtr)
    (hw : initial.WellFormedV D Δ.toBC) (hli : initial.AllValidLifetimes Γ)
    (hlb : base.AllValidLifetimes Γ) (hbc : base.Closed)
    (hbase : SharedSubtypeMixed D Δ Γ Gb .circ initial base)
    (hold : SharedSubtypeVT D Δ Γ v initial) (hnew : SharedSubtypeVT D Δ Γ v target) :
    ∃ ζ, BC.SourceConstructorRefines D Γ initial ζ ∧
      SharedSubtypeVT D Δ Γ v ζ ∧ SharedSubtypeMixed D Δ Γ Gb .circ ζ target := by
  have hD := hwf.declsWf
  have hvw := Env.wellFormed_read_at hwf.bindingsWf hr
  have hσ := v.sharedCore_shared D Δ Γ hvw
  have hicl : initial.Closed := SharedSubtypeVTP.closed hD hvw hold
  obtain ⟨ζ, hc, hs, ht⟩ := hctor.pullback hD hG hw hicl hli hlb hbc
    (Value.sharedCore_allLive (hwf.allLive_of_envRead hr)) (hwf.accessCoherentGhost hacyc hr hσ)
    hbase (hold.toSharedCore_le_of_noFnPtr hD hvw hn (.refl _) (.refl _))
    (hnew.toSharedCore_le_of_noFnPtr hD hvw hn (.refl _) (.refl _))
  exact ⟨ζ, hc, hσ.transGhost hD hvw hs, ht⟩

private theorem pullbackVT_legacy
    {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : LLBCA.LftCtx} {Gb : Finset Lifetime} {Ω : Env}
    {base target : BC.Value}
    (hwf : Env.WellFormedAndLive D Δ Γ Ω) (hG : Gb ⊆ Γ.ghosts)
    (h : BC.ConstructorRefines D base target) :
    SourceConstructorPullbackVT D Δ Γ Ω Gb base target := by
  intro pre v initial hr hw hli hlb hbc hbase hold hnew
  obtain ⟨ζ, hc, hv, ht⟩ :=
    SharedSubtypeVT.constructor_pullback hwf hr hG hw hli hlb hbc hbase h hold hnew
  exact ⟨ζ, .legacy hc, hv, ht⟩

private theorem pullbackVT_trans
    {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : LLBCA.LftCtx} {Gb : Finset Lifetime} {Ω : Env}
    {base middle target : BC.Value}
    (hwf : Env.WellFormedAndLive D Δ Γ Ω)
    (h₀ : BC.SourceConstructorRefines D Γ base middle)
    (h₁ : BC.SourceConstructorRefines D Γ middle target)
    (ih₀ : SourceConstructorPullbackVT D Δ Γ Ω Gb base middle)
    (ih₁ : SourceConstructorPullbackVT D Δ Γ Ω Gb middle target) :
    SourceConstructorPullbackVT D Δ Γ Ω Gb base target := by
  intro pre v initial hr hw hli hlb hbc hbase hold hnew
  have hD := hwf.declsWf
  have hvw := Env.wellFormed_read_at hwf.bindingsWf hr
  have hwb : base.WellFormedV D Δ.toBC := ⟨hbc, (hbase.wellFormedL_iff hD).mp hw.toL⟩
  have hwm := h₀.wellFormedV hD hwb
  have hlm := (h₀.initial_supportRec hD hwb).1 Γ.toLftCtx hlb
  obtain ⟨ζ₀, hc₀, hs₀, ht₀⟩ := ih₀ hr hw hli hlb hbc hbase hold
    (SharedSubtypeVTP.trans hD hvw hnew (h₁.sharedSubtypeRec hD hwm))
  have hw₀ := hc₀.wellFormedV hD hw
  have hl₀ := (hc₀.initial_supportRec hD hw).1 Γ.toLftCtx hli
  obtain ⟨ζ₁, hc₁, hs₁, ht₁⟩ := ih₁ hr hw₀ hl₀ hlm hwm.1 ht₀ hs₀ hnew
  exact ⟨ζ₁, .trans hc₀ hc₁, hs₁, ht₁⟩

private theorem pullbackVT_mutLoan
    {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : LLBCA.LftCtx} {Gb : Finset Lifetime} {Ω : Env}
    {old new : BC.Value}
    (hwf : Env.WellFormedAndLive D Δ Γ Ω) (ih : SourceConstructorPullbackVT D Δ Γ Ω Gb old new) :
    SourceConstructorPullbackVT D Δ Γ Ω Gb (.mutLoan none old) (.mutLoan none new) := by
  intro pre v initial hr hw hli hlb hbc hbase hold hnew
  have hD := hwf.declsWf
  have hvw := Env.wellFormed_read_at hwf.bindingsWf hr
  obtain ⟨ζ, hc, hv, ht⟩ := ih hr hw hli hlb.unfoldStep.2 hbc.2
    (.transRule hbase (.mutLoanDeadLeft (α := none) rfl rfl .empty (.refl rfl))) hold
    (SharedSubtypeVTP.trans hD hvw hnew
      (BC.SharedSubtype.mutLoanDeadLeft (α := none) rfl rfl (.empty) (.refl rfl)))
  exact ⟨ζ, hc, hv, .mutLoanRight (α := none) rfl rfl
    (by rw [LLBCA.LftCtx.kill_none]; exact ht)⟩

private theorem pullbackVT_shrLoan
    {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : LLBCA.LftCtx} {Gb : Finset Lifetime} {Ω : Env}
    {a : Option BC.LftVar} {old new : BC.Value}
    (hwf : Env.WellFormedAndLive D Δ Γ Ω) (ih : SourceConstructorPullbackVT D Δ Γ Ω Gb old new) :
    SourceConstructorPullbackVT D Δ Γ Ω Gb (.shrLoan a old) (.shrLoan a new) := by
  intro pre v initial hr hw hli hlb hbc hbase hold hnew
  have hD := hwf.declsWf
  have hvw := Env.wellFormed_read_at hwf.bindingsWf hr
  obtain ⟨a₀, rfl⟩ := BC.LftVar.exists_monadLift_of_closed hbc.1
  obtain ⟨ζ, hc, hv, ht⟩ := ih hr hw hli hlb.unfoldStep.2 hbc.2
    (.transRule hbase (.shrLoanLeft rfl rfl (.refl rfl))) hold
    (SharedSubtypeVTP.trans hD hvw hnew (BC.SharedSubtype.shrLoanLeft rfl rfl (.refl rfl)))
  exact ⟨ζ, hc, hv, .shrLoanRight rfl rfl ht⟩

private theorem pullbackVT_resLoanFuture
    {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : LLBCA.LftCtx} {Gb : Finset Lifetime} {Ω : Env}
    {a : Option BC.LftVar} {p c old new : BC.Value}
    (hwf : Env.WellFormedAndLive D Δ Γ Ω) (hacyc : Ω.BorrowDepAcyclic) (hG : Gb ⊆ Γ.ghosts)
    (h : BC.SourceConstructorRefines D Γ old new)
    (ih : SourceConstructorPullbackVT D Δ Γ Ω Gb old new) :
    SourceConstructorPullbackVT D Δ Γ Ω Gb (.resLoan a p c none old) (.resLoan a p c none new) := by
  intro pre v initial hr hw hli hlb hbc hbase hold hnew
  have hD := hwf.declsWf
  have hvw := Env.wellFormed_read_at hwf.bindingsWf hr
  have hcb : AccessCoherentMixed D Δ Γ Γ.ghosts (.resLoan a p c none old) :=
    AccessCoherentMixed.mono (hwf.accessCoherentGhost hacyc hr hold)
      (hbase.mono (BC.Ctx.Le.refl _) (BC.Ctx.Le.killSet_subset _ hG))
  obtain rfl := hcb.resLoan_empty_observer_var hlb hbc.1
  have hwb : (BC.Value.resLoan none p c none old).WellFormedV D Δ.toBC :=
    ⟨hbc, (hbase.wellFormedL_iff hD).mp hw.toL⟩
  have hwt := (h.resLoanFuture (a := none) (p := p) (c := c)).wellFormedV hD hwb
  obtain ⟨ζ, hc, hv, ht⟩ := ih hr hw hli hlb.unfoldStep.2.2.2.2 hbc.2.2.2.2
    (.transRule hbase (.of_bc ((BC.InitialLoanPath.resLoan (α := none) (β := none) rfl .empty
      (.refl rfl)).toSharedRec hwb.2))) hold
    (SharedSubtypeVTP.trans hD hvw hnew ((BC.InitialLoanPath.resLoan (α := none) (β := none) rfl
      .empty (.refl rfl)).toSharedRec hwt.2))
  have hh := BC.Value.WellFormedV.resLoan_iff.mp hwt
  exact ⟨ζ, hc, hv, .transRule
    (.mutLoanRight (α := none) rfl rfl (by rw [LLBCA.LftCtx.kill_none]; exact ht))
    (.resLoanDeadRight (α := none) (β := none) rfl rfl .empty hh.1 (hh.1.symm.trans hh.2.1))⟩

/-- The LLBCα pullback of a source-constructor refinement `base → target`:
    every value having shared views `initial ⊑ base` and `target` has a shared
    view refining `initial` and bounding `target`. Without function-pointer values, the shared
    core of the value is a common all-valid `⊢_ghost` lower bound of both views, so the
    mixed-source pullback applies to it. The base comparison and the bound are
    `⊢_Gb ≤ˢ` comparisons for some `Gb ⊆ Γ.ghosts`. -/
theorem SharedSubtypeVT.source_constructor_pullback_mixed
    {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : LLBCA.LftCtx} {Gb : Finset Lifetime} {Ω : Env}
    {pre : Path} {v : Value} {initial base target : BC.Value}
    (hwf : Env.WellFormedAndLive D Δ Γ Ω) (hacyc : Ω.BorrowDepAcyclic)
    (hr : EnvRead Ω pre v) (hG : Gb ⊆ Γ.ghosts)
    (hw : initial.WellFormedV D Δ.toBC) (hli : initial.AllValidLifetimes Γ)
    (hlb : base.AllValidLifetimes Γ) (hbc : base.Closed)
    (hbase : SharedSubtypeMixed D Δ Γ Gb .circ initial base)
    (hctor : BC.SourceConstructorRefines D Γ base target)
    (hold : SharedSubtypeVT D Δ Γ v initial) (hnew : SharedSubtypeVT D Δ Γ v target) :
    ∃ ζ, BC.SourceConstructorRefines D Γ initial ζ ∧
      SharedSubtypeVT D Δ Γ v ζ ∧ SharedSubtypeMixed D Δ Γ Gb .circ ζ target := by
  have hD := hwf.declsWf
  have hvw := Env.wellFormed_read_at hwf.bindingsWf hr
  have hσ := v.sharedCore_shared D Δ Γ hvw
  have hicl : initial.Closed :=
    SharedSubtypeVTP.closed hD hvw hold
  by_cases hn : v.NoFnPtr
  · obtain ⟨ζ, hc, hs, ht⟩ := hctor.pullback hD hG hw hicl hli hlb hbc
      (Value.sharedCore_allLive (hwf.allLive_of_envRead hr)) (hwf.accessCoherentGhost hacyc hr hσ)
      hbase (hold.toSharedCore_le_of_noFnPtr hD hvw hn (.refl _) (.refl _))
      (hnew.toSharedCore_le_of_noFnPtr hD hvw hn (.refl _) (.refl _))
    exact ⟨ζ, hc, hσ.transGhost hD hvw hs, ht⟩
  · /- PN-TODO(R5-pullback): `v` holds a function-pointer value (or a dead/cyclic mutable
       borrow, whose pinned current is only compared up to its function-pointer types, RC-20).
       The shared core is then no lower bound of the two views (R5: two pins of a pointer are
       independent), so `SourceConstructorRefines.pullback` has no common source. The statement
       is believed true: at a pointer leaf, the refinement keeps the leaf of `base`, which is
       above the leaf of `initial` (`hbase`), so `initial`'s leaf is a lower bound of both views
       there. Missing: a common lower bound taking its pointer leaves from `initial` (a view of
       `v` agreeing with the shared core outside the pointers), and its comparison with `target`,
       which follows `hbase` and `hctor` position-wise (see `reports/pC5-log.md`). -/
    sorry

/-- `SharedSubtypeVT.source_constructor_pullback_mixed` for a BC base comparison and bound. -/
theorem SharedSubtypeVT.source_constructor_pullback
    {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : LLBCA.LftCtx} {Ω : Env}
    {pre : Path} {v : Value} {initial base target : BC.Value}
    (hwf : Env.WellFormedAndLive D Δ Γ Ω) (hacyc : Ω.BorrowDepAcyclic)
    (hr : EnvRead Ω pre v)
    (hw : initial.WellFormedV D Δ.toBC) (hli : initial.AllValidLifetimes Γ)
    (hlb : base.AllValidLifetimes Γ) (hbc : base.Closed)
    (hbase : BC.SharedSubtype D Δ.toBC Γ initial base)
    (hctor : BC.SourceConstructorRefines D Γ base target)
    (hold : SharedSubtypeVT D Δ Γ v initial) (hnew : SharedSubtypeVT D Δ Γ v target) :
    ∃ ζ, BC.SourceConstructorRefines D Γ initial ζ ∧
      SharedSubtypeVT D Δ Γ v ζ ∧ BC.SharedSubtype D Δ.toBC Γ ζ target := by
  obtain ⟨ζ, hc, hs, ht⟩ := source_constructor_pullback_mixed (Gb := ∅) hwf hacyc hr
    (Finset.empty_subset _) hw hli hlb hbc (.of_bc hbase) hctor hold hnew
  exact ⟨ζ, hc, hs, ht.toBC_empty⟩

end BorrowCheck.LLBCA


end
