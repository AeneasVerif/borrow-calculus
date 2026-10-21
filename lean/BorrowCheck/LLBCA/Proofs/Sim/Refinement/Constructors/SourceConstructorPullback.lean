module

public import BorrowCheck.LLBCA.Proofs.Sim.Refinement.Constructors.SourceConstructorRefines
public import BorrowCheck.LLBCA.Proofs.Sim.Refinement.Constructors.ConstructorPullback
public import BorrowCheck.LLBCA.Proofs.Typing.CoherentReservedCurrent
public import BorrowCheck.LLBCA.Proofs.Sim.Refinement.Constructors.CoherentConstructorView
public import BorrowCheck.LLBCA.Proofs.Typing.SharedCore
public import BorrowCheck.LLBCA.Proofs.Sim.Paths.SourceDepth
public import BorrowCheck.LLBCA.Proofs.Sim.Paths.BCUnfold
public import BorrowCheck.LLBCA.Proofs.Ghost.MixedTransportGrow

@[expose] public section

namespace BorrowCheck.BC

open BorrowCheck.LLBCA (SharedSubtypeMixed AccessCoherentMixed)

/-- The pullback of a source-constructor refinement `base → target` with a mixed source side:
    the two views of the source are `⊢_G^ε ≤ˢ` comparisons, the base comparison and the
    pulled-back bound are `⊢_Gb^εb ≤ˢ` comparisons. -/
def SourceConstructorRefines.Pullback (D : DeclCtx) (Δ : LLBCA.TyVarCtx) (Γ : LLBCA.LftCtx)
    (G Gb : Finset Lifetime) (base target : Value) (ε εb : LLBCA.Polarity := .circ) : Prop :=
  ∀ {initial source : Value}, initial.WellFormedV D Δ.toBC → initial.Closed →
    initial.AllValidLifetimes Γ.toLftCtx → base.AllValidLifetimes Γ.toLftCtx → base.Closed →
    source.AllValidLifetimes Γ.toLftCtx → AccessCoherentMixed D Δ Γ G source ε →
    SharedSubtypeMixed D Δ Γ Gb εb initial base → SharedSubtypeMixed D Δ Γ G ε source initial →
    SharedSubtypeMixed D Δ Γ G ε source target →
    ∃ ζ, SourceConstructorRefines D Γ.toLftCtx initial ζ ∧ SharedSubtypeMixed D Δ Γ G ε source ζ ∧
      SharedSubtypeMixed D Δ Γ Gb εb ζ target

/-- The polarities of `SourceConstructorRefines.Pullback` (proof-only): `Gb ⊆ G`, neither is
    `+`, and the base comparisons are source-side comparisons. -/
structure SourceConstructorRefines.PullbackPol (D : DeclCtx) (Δ : LLBCA.TyVarCtx)
    (Γ : LLBCA.LftCtx) (G Gb : Finset Lifetime) (ε εb : LLBCA.Polarity) : Prop where
  sub : Gb ⊆ G
  notPos : ∀ Γ_b, ε ≠ .pos Γ_b
  notPosB : ∀ Γ_b, εb ≠ .pos Γ_b
  grow : ∀ {x y : Value}, SharedSubtypeMixed D Δ Γ Gb εb x y → SharedSubtypeMixed D Δ Γ G ε x y

/-- The `∘` instance of `SourceConstructorRefines.PullbackPol`. -/
theorem SourceConstructorRefines.PullbackPol.circ {D : DeclCtx} {Δ : LLBCA.TyVarCtx}
    {Γ : LLBCA.LftCtx} {G Gb : Finset Lifetime} (hG : Gb ⊆ G) :
    PullbackPol D Δ Γ G Gb .circ .circ :=
  ⟨hG, (fun _ h => nomatch h), (fun _ h => nomatch h),
    (fun h => h.mono (Ctx.Le.refl _) (Ctx.Le.killSet_subset _ hG))⟩

private theorem set_pairM {D : DeclCtx} {Δ : LLBCA.TyVarCtx} {Γ : LLBCA.LftCtx}
    {G : Finset Lifetime} {ε : LLBCA.Polarity} {vs ws : List Value} {new new' : Value} {i : Nat}
    (hlen : vs.length = ws.length)
    (hs : ∀ j (hj : j < vs.length), SharedSubtypeMixed D Δ Γ G ε vs[j] ws[j])
    (hn : SharedSubtypeMixed D Δ Γ G ε new new') :
    ∀ j (hj : j < (vs.set i new).length),
      SharedSubtypeMixed D Δ Γ G ε (vs.set i new)[j]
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
    {D : DeclCtx} {Δ : LLBCA.TyVarCtx} {Γ : LLBCA.LftCtx} {G Gb : Finset Lifetime} {ε εb : LLBCA.Polarity} {base target : Value}
    (hD : D.WellFormed) (hG : SourceConstructorRefines.PullbackPol D Δ Γ G Gb ε εb) (h : ConstructorRefines D base target) :
    Pullback D Δ Γ G Gb base target ε εb := by
  intro initial source hw hicl hli hlb hbc hls hco hb hs ht
  obtain ⟨ζ, hc, hv, ht⟩ := SharedSubtypeMixed.constructor_pullback_pol hD hG.sub hw hicl hli hlb hbc hb h hs ht
    hG.notPos hG.notPosB hG.grow
  exact ⟨ζ, .legacy hc, hv, ht⟩

theorem SourceConstructorRefines.pullback_trans
    {D : DeclCtx} {Δ : LLBCA.TyVarCtx} {Γ : LLBCA.LftCtx} {G Gb : Finset Lifetime} {ε εb : LLBCA.Polarity} {base middle target : Value}
    (hD : D.WellFormed) (hG : SourceConstructorRefines.PullbackPol D Δ Γ G Gb ε εb)
    (h₀ : SourceConstructorRefines D Γ.toLftCtx base middle)
    (h₁ : SourceConstructorRefines D Γ.toLftCtx middle target)
    (ih₀ : Pullback D Δ Γ G Gb base middle ε εb) (ih₁ : Pullback D Δ Γ G Gb middle target ε εb) :
    Pullback D Δ Γ G Gb base target ε εb := by
  intro initial source hw hicl hli hlb hbc hls hco hb hs ht
  have hwb : base.WellFormedV D Δ.toBC := ⟨hbc, (hb.wellFormedL_iff_pol hD).mp hw.toL⟩
  have hwm := h₀.wellFormedV hD hwb
  have hlm := (h₀.initial_supportRec hD hwb).1 Γ.toLftCtx hlb
  obtain ⟨ζ₀, hc₀, hs₀, ht₀⟩ := ih₀ hw hicl hli hlb hbc hls hco hb hs
    (.transRule ht (.of_bc_le_pol hG.notPos (h₁.sharedSubtypeRec hD hwm) (Ctx.Le.refl _)))
  have hw₀ := hc₀.wellFormedV hD hw
  have hcl₀ := ((hc₀.sharedSubtypeRec (Γ := Γ.toLftCtx) hD hw).closed_iff hD).mpr hicl
  have hl₀ := (hc₀.initial_supportRec hD hw).1 Γ.toLftCtx hli
  obtain ⟨ζ₁, hc₁, hs₁, ht₁⟩ := ih₁ hw₀ hcl₀ hl₀ hlm hwm.1 hls hco ht₀ hs₀ ht
  exact ⟨ζ₁, .trans hc₀ hc₁, hs₁, ht₁⟩

theorem SourceConstructorRefines.pullback_reserved
    {D : DeclCtx} {Δ : LLBCA.TyVarCtx} {Γ : LLBCA.LftCtx} {G Gb : Finset Lifetime} {ε εb : LLBCA.Polarity}
    {a b : Lifetime} {p f old new initial source : Value}
    (hD : D.WellFormed) (hG : SourceConstructorRefines.PullbackPol D Δ Γ G Gb ε εb) (ha : LftLive Γ.toLftCtx a) (hb : LftLiveOpt Γ.toLftCtx (some b))
    (h : SourceConstructorRefines D Γ.toLftCtx old new) (ih : Pullback D Δ Γ G Gb old new ε εb)
    (hw : initial.WellFormedV D Δ.toBC) (hicl : initial.Closed) (hli : initial.AllValidLifetimes Γ.toLftCtx)
    (hlb : (Value.resLoan (some a) p old (some b) f).AllValidLifetimes Γ.toLftCtx)
    (hbc : (Value.resLoan (some a) p old (some b) f).Closed)
    (hls : source.AllValidLifetimes Γ.toLftCtx) (hco : AccessCoherentMixed D Δ Γ G source ε)
    (hbase : SharedSubtypeMixed D Δ Γ Gb εb initial (.resLoan (some a) p old (some b) f))
    (hold : SharedSubtypeMixed D Δ Γ G ε source initial)
    (hnew : SharedSubtypeMixed D Δ Γ G ε source (.resLoan (some a) p new (some b) f)) :
    ∃ ζ, SourceConstructorRefines D Γ.toLftCtx initial ζ ∧ SharedSubtypeMixed D Δ Γ G ε source ζ ∧
      SharedSubtypeMixed D Δ Γ Gb εb ζ (.resLoan (some a) p new (some b) f) := by
  have hci : AccessCoherentMixed D Δ Γ G initial ε := hco.mono hold
  have hws := (hold.wellFormedL_iff_pol hD ((hold.closed_iff_pol hD).mpr hicl)).mpr hw.toL
  have hslc : source.LCv [] := Value.ClosedIn.toLCv ((hold.closed_iff_pol hD).mpr hicl)
  rcases hbase.live_reserved_source (β := some b) ha with ⟨α, p₀, c₀, β, f₀, rfl⟩ | hml | hsl
  · cases β with
    | none =>
        have hαn := hci.resLoan_empty_observer_var hli hw.1.1 hG.notPos
        cases α with
        | some α => simp at hαn
        | none =>
        have hh := Value.WellFormedV.resLoan_iff.mp hw
        have forward : SharedSubtypeMixed D Δ Γ G ε (.resLoan none p₀ c₀ none f₀) f₀ :=
          .transRule (.resLoanActivate (α := none) (β := none) rfl rfl .empty hh.1
              (hh.1.symm.trans hh.2.1))
            (.mutLoanDeadLeft (α := none) rfl rfl .empty (.refl rfl))
        have backward : SharedSubtypeMixed D Δ Γ Gb εb f₀ (.resLoan none p₀ c₀ none f₀) :=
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
          .transRule (.of_bc_le_pol hG.notPosB ((InitialLoanPath.resLoan (α := none) (β := none) rfl .empty
            (.refl rfl)).toSharedRec hwrappedW.2) (Ctx.Le.refl _)) ht⟩
    | some β =>
        have hn : ¬ LftDead Γ.toLftCtx (some β) :=
          LftLiveOpt.not_dead (LftLiveOptV_free.mp hli.unfoldStep.2.1)
        obtain ⟨hα, hβ, hp, hc₀, hf⟩ := hbase.live_reserved_current (β' := some b) ha hn
        cases α with
        | none => exact ((LftDead.empty.leDead hα).not_live ha).elim
        | some α =>
            obtain ⟨s, he, hdepth, hsw, hsl, hsc, hs, rebuild⟩ :=
              hold.coherent_reserved_currentL (hεp := hG.notPos) (b := some β) hD hws hls hco
                (LftLiveOptV_free.mp hli.unfoldStep.1)
            obtain ⟨s', he', hdepth', hsw', hsl', hsc', hs', rebuild'⟩ :=
              hnew.coherent_reserved_currentL (hεp := hG.notPos) (b := some b) hD hws hls hco ha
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
    {D : DeclCtx} {Δ : LLBCA.TyVarCtx} {Γ : LLBCA.LftCtx} {G Gb : Finset Lifetime} {ε εb : LLBCA.Polarity} {base target initial source : Value}
    (hD : D.WellFormed) (hG : SourceConstructorRefines.PullbackPol D Δ Γ G Gb ε εb) (hhead : base.ConstructorHead)
    (direct : ∀ {initial source : Value}, initial.WellFormedV D Δ.toBC → initial.Closed →
      initial.AllValidLifetimes Γ.toLftCtx → base.AllValidLifetimes Γ.toLftCtx → base.Closed →
      source.AllValidLifetimes Γ.toLftCtx → AccessCoherentMixed D Δ Γ G source ε →
      SharedSubtypeMixed D Δ Γ Gb εb initial base → SharedSubtypeMixed D Δ Γ G ε source initial →
      SharedSubtypeMixed D Δ Γ G ε source target →
      (∀ α c, initial ≠ .mutLoan α c) →
      (∀ α c, initial ≠ .shrLoan α c) →
      (∀ α p c β f, initial ≠ .resLoan α p c β f) →
      ∃ ζ, SourceConstructorRefines D Γ.toLftCtx initial ζ ∧ SharedSubtypeMixed D Δ Γ G ε source ζ ∧
        SharedSubtypeMixed D Δ Γ Gb εb ζ target)
    (hw : initial.WellFormedV D Δ.toBC) (hicl : initial.Closed) (hli : initial.AllValidLifetimes Γ.toLftCtx)
    (hlb : base.AllValidLifetimes Γ.toLftCtx) (hbc : base.Closed)
    (hls : source.AllValidLifetimes Γ.toLftCtx)
    (hco : AccessCoherentMixed D Δ Γ G source ε)
    (hbase : SharedSubtypeMixed D Δ Γ Gb εb initial base) (hold : SharedSubtypeMixed D Δ Γ G ε source initial)
    (hnew : SharedSubtypeMixed D Δ Γ G ε source target) :
    ∃ ζ, SourceConstructorRefines D Γ.toLftCtx initial ζ ∧ SharedSubtypeMixed D Δ Γ G ε source ζ ∧
      SharedSubtypeMixed D Δ Γ Gb εb ζ target := by
  classical
  by_cases hm : ∃ α c, initial = .mutLoan α c
  · obtain ⟨α, c, rfl⟩ := hm
    have hd := hbase.pkill.constructor_mutLoan_dead rfl hlb hhead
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
    have hd := hbase.pkill.constructor_resLoan_dead rfl hlb hhead
    rcases β with _ | ⟨β⟩ | b
    · have hci : AccessCoherentMixed D Δ Γ G (.resLoan α p c none f) ε := hco.mono hold
      obtain rfl := hci.resLoan_empty_observer_var hli hw.1.1 hG.notPos
      have hh := Value.WellFormedV.resLoan_iff.mp hw
      have forward : SharedSubtype D Δ.toBC Γ.toLftCtx (.resLoan none p c none f) f :=
        (InitialLoanPath.resLoan (α := none) (β := none) rfl .empty (.refl rfl)).toSharedRec hw.2
      have backward : SharedSubtypeMixed D Δ Γ Gb εb f (.resLoan none p c none f) :=
        .transRule (.mutLoanRight (α := none) rfl rfl (.refl rfl))
          (.resLoanDeadRight (α := none) (β := none) rfl rfl .empty hh.1
            (hh.1.symm.trans hh.2.1))
      obtain ⟨ζ, hc, hs, ht⟩ := pullback_initial_loans hD hG hhead direct
        hh.2.2.2.2.1 hicl.2.2.2.2 hli.unfoldStep.2.2.2.2 hlb hbc hls hco
        (.transRule backward hbase) (.transRule hold (.of_bc_le_pol hG.notPos forward (Ctx.Le.refl _))) hnew
      have hζ := hc.sharedSubtypeRec hD hh.2.2.2.2.1
      have hcompat := hζ.toCompatRec_target hD hh.2.2.2.2.1.2
      have hwrapped := hc.resLoanFuture (a := none) (p := p) (c := c)
      have hww := hwrapped.wellFormedV hD hw
      exact ⟨_, hwrapped, .transRule
          (.mutLoanRight (α := none) rfl rfl (by rw [LLBCA.LftCtx.kill_none]; exact hs))
        (.resLoanDeadRight (α := none) (β := none) rfl rfl .empty hh.1
          (hh.1.symm.trans (hh.2.1.trans hcompat.symm))),
        .transRule (.of_bc_le_pol hG.notPosB ((InitialLoanPath.resLoan (α := none) (β := none) rfl .empty
          (.refl rfl)).toSharedRec hww.2) (Ctx.Le.refl _)) ht⟩
    · exact (LftLiveOpt.not_dead (LftLiveOptV_free.mp hli.unfoldStep.2.1) hd).elim
    · exact (LftLiveOptV_bound hli.unfoldStep.2.1).elim
  exact direct hw hicl hli hlb hbc hls hco hbase hold hnew
    (by simpa only [not_exists] using hm) (by simpa only [not_exists] using hsl)
    (by simpa only [not_exists] using hrl)
termination_by sizeOf initial

theorem SourceConstructorRefines.pullback_box
    {D : DeclCtx} {Δ : LLBCA.TyVarCtx} {Γ : LLBCA.LftCtx} {G Gb : Finset Lifetime} {ε εb : LLBCA.Polarity} {old new : Value}
    (hD : D.WellFormed) (hG : SourceConstructorRefines.PullbackPol D Δ Γ G Gb ε εb) (ih : Pullback D Δ Γ G Gb old new ε εb) :
    Pullback D Δ Γ G Gb (.box old) (.box new) ε εb := by
  intro initial source hw hicl hli hlb hbc hls hco hbase hold hnew
  apply pullback_initial_loans (base := .box old) hD hG trivial ?_ hw hicl hli hlb hbc hls hco hbase hold hnew
  intro initial source hw hicl hli hlb hbc hls hco hbase hold hnew hm hsl hrl
  obtain ⟨i, rfl, hb⟩ := hbase.box_source hm hsl hrl
  have hws := (hold.wellFormedL_iff_pol hD ((hold.closed_iff_pol hD).mpr hicl)).mpr hw.toL
  have hslc : source.LCv [] := Value.ClosedIn.toLCv ((hold.closed_iff_pol hD).mpr hicl)
  obtain ⟨s, he, hn, hs⟩ := hold.box_source_viewRec (hεp := hG.notPos) hws hslc
  obtain ⟨s', he', hn', hs'⟩ := hnew.box_source_viewRec (hεp := hG.notPos) hws hslc
  cases Value.box.inj (he.symm.trans he')
  have hslive := Value.accessHead_allLive hls
  rw [he] at hslive
  rw [Value.AllValidLifetimes_box] at hslive hli hlb
  have hsc : AccessCoherentMixed D Δ Γ G (.box s) ε := hco.mono hn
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
    {D : DeclCtx} {Δ : LLBCA.TyVarCtx} {Γ : LLBCA.LftCtx} {G Gb : Finset Lifetime} {ε εb : LLBCA.Polarity} {a : Lifetime} {p old new : Value}
    (hD : D.WellFormed) (hG : SourceConstructorRefines.PullbackPol D Δ Γ G Gb ε εb) (ih : Pullback D Δ Γ G Gb old new ε εb) :
    Pullback D Δ Γ G Gb (.mutBorrow (some a) p old) (.mutBorrow (some a) p new) ε εb := by
  intro initial source hw hicl hli hlb hbc hls hco hbase hold hnew
  apply pullback_initial_loans (base := .mutBorrow (some a) p old)
    hD hG trivial ?_ hw hicl hli hlb hbc hls hco hbase hold hnew
  intro initial source hw hicl hli hlb hbc hls hco hbase hold hnew hm hsl hrl
  classical
  have hws := (hold.wellFormedL_iff_pol hD ((hold.closed_iff_pol hD).mpr hicl)).mpr hw.toL
  have hslc : source.LCv [] := Value.ClosedIn.toLCv ((hold.closed_iff_pol hD).mpr hicl)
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
            have hview : SharedSubtypeMixed D Δ Γ G ε source (.mutBorrow (some β) f₀ p₀) :=
              .transRule hold (.resBorrowActivate (α := none) (β := some β) rfl rfl .empty)
            obtain ⟨γ, q, x, hhead, hn, hγ, hq, hx⟩ :=
              hview.mutBorrow_source_viewRec (hεp := hG.notPos) hws hslc (LftLiveOptV_free.mp hli.unfoldStep.2.1)
            have heq : some x = some s := by
              simpa only [hhead, Value.borrowCurrent] using
                (accessHead_borrowCurrent source).trans he
            cases Option.some.inj heq
            have hheadLive := Value.accessHead_allLive hls
            rw [hhead] at hheadLive
            have hcmb : AccessCoherentMixed D Δ Γ G (.mutBorrow (some γ) q s) ε := hco.mono hn
            have hsc : AccessCoherentMixed D Δ Γ G s ε := hcmb.mutBorrow hheadLive
            obtain ⟨ζ, hc, hv, ht⟩ := ih (Value.WellFormedV.resBorrow_iff.mp hw).2.1 hicl.2.1
              hli.unfoldStep.2.2.1 hlb.unfoldStep.2.2 hbc.2.2 hslive hsc hp hs hs'
            exact ⟨_, .resBorrowCurrent hc, rebuild ζ hv,
              .transRule (.resBorrowActivate (α := none) (β := some β) rfl rfl .empty)
                (.mutBorrow rfl rfl hβ hf ht)⟩
  have hrb : ∀ α p β f, initial ≠ .resBorrow α p β f := by simpa only [not_exists] using hrb
  obtain ⟨α, q, i, rfl, hα, hp, hb⟩ :=
    hbase.mutBorrow_source (LftLiveOpt.not_dead (LftLiveOptV_free.mp hlb.unfoldStep.1)) hm hsl hrl hrb
  obtain ⟨β, r, s, he, hn, hβ, hq, hs⟩ := hold.mutBorrow_source_viewRec (hεp := hG.notPos) hws hslc
    (LftLiveOptV_free.mp hli.unfoldStep.1)
  obtain ⟨β', r', s', he', hn', hβ', hq', hs'⟩ := hnew.mutBorrow_source_viewRec (hεp := hG.notPos) hws hslc (LftLiveOptV_free.mp hlb.unfoldStep.1)
  obtain ⟨heβ, rfl, rfl⟩ := Value.mutBorrow.inj (he.symm.trans he')
  cases Option.some.inj heβ
  have hslive := Value.accessHead_allLive hls
  rw [he] at hslive
  have hsc : AccessCoherentMixed D Δ Γ G (.mutBorrow (some β) r s) ε := hco.mono hn
  obtain ⟨ζ, hc, hv, ht⟩ := ih (Value.WellFormedV.mutBorrow_iff.mp hw).2.2.1 hicl.2.2
    hli.unfoldStep.2.2 hlb.unfoldStep.2.2 hbc.2.2 hslive.unfoldStep.2.2 (hsc.mutBorrow hslive) hb hs hs'
  exact ⟨_, .mutBorrow hc, .transRule hn (.mutBorrow rfl rfl hβ hq hv),
    .mutBorrow rfl rfl hα hp ht⟩

theorem SourceConstructorRefines.pullback_shrBorrow
    {D : DeclCtx} {Δ : LLBCA.TyVarCtx} {Γ : LLBCA.LftCtx} {G Gb : Finset Lifetime} {ε εb : LLBCA.Polarity} {a : Lifetime} {old new : Value}
    (hD : D.WellFormed) (hG : SourceConstructorRefines.PullbackPol D Δ Γ G Gb ε εb) (ih : Pullback D Δ Γ G Gb old new ε εb) :
    Pullback D Δ Γ G Gb (.shrBorrow (some a) old) (.shrBorrow (some a) new) ε εb := by
  intro initial source hw hicl hli hlb hbc hls hco hbase hold hnew
  apply pullback_initial_loans (base := .shrBorrow (some a) old)
    hD hG trivial ?_ hw hicl hli hlb hbc hls hco hbase hold hnew
  intro initial source hw hicl hli hlb hbc hls hco hbase hold hnew hm hsl hrl
  have hws := (hold.wellFormedL_iff_pol hD ((hold.closed_iff_pol hD).mpr hicl)).mpr hw.toL
  have hslc : source.LCv [] := Value.ClosedIn.toLCv ((hold.closed_iff_pol hD).mpr hicl)
  obtain ⟨α, i, rfl, hα, hb⟩ :=
    hbase.shrBorrow_source (LftLiveOpt.not_dead (LftLiveOptV_free.mp hlb.unfoldStep.1)) hm hsl hrl
  obtain ⟨β, s, he, hn, hβ, hs⟩ := hold.shrBorrow_source_viewRec (hεp := hG.notPos) hws hslc
    (LftLiveOptV_free.mp hli.unfoldStep.1)
  obtain ⟨β', s', he', hn', hβ', hs'⟩ := hnew.shrBorrow_source_viewRec (hεp := hG.notPos) hws hslc (LftLiveOptV_free.mp hlb.unfoldStep.1)
  obtain ⟨heβ, rfl⟩ := Value.shrBorrow.inj (he.symm.trans he')
  cases Option.some.inj heβ
  have hslive := Value.accessHead_allLive hls
  rw [he] at hslive
  have hsc : AccessCoherentMixed D Δ Γ G (.shrBorrow (some β) s) ε := hco.mono hn
  obtain ⟨ζ, hc, hv, ht⟩ := ih (Value.WellFormedV.shrBorrow_iff.mp hw).1 hicl.2
    hli.unfoldStep.2 hlb.unfoldStep.2 hbc.2 hslive.unfoldStep.2 (hsc.shrBorrow hslive) hb hs hs'
  exact ⟨_, .shrBorrow hc, .transRule hn (.shrBorrow rfl rfl hβ hv),
    .shrBorrow rfl rfl hα ht⟩

theorem SourceConstructorRefines.pullback_mutLoan
    {D : DeclCtx} {Δ : LLBCA.TyVarCtx} {Γ : LLBCA.LftCtx} {G Gb : Finset Lifetime} {ε εb : LLBCA.Polarity} {old new : Value}
    (ih : Pullback D Δ Γ G Gb old new ε εb) :
    Pullback D Δ Γ G Gb (.mutLoan none old) (.mutLoan none new) ε εb := by
  intro initial source hw hicl hli hlb hbc hls hco hbase hold hnew
  obtain ⟨ζ, hc, hv, ht⟩ := ih hw hicl hli hlb.unfoldStep.2 hbc.2 hls hco
    (.transRule hbase (.mutLoanDeadLeft (α := none) rfl rfl .empty (.refl rfl))) hold
    (.transRule hnew (.mutLoanDeadLeft (α := none) rfl rfl .empty (.refl rfl)))
  exact ⟨ζ, hc, hv, .mutLoanRight (α := none) rfl rfl (by rw [LLBCA.LftCtx.kill_none]; exact ht)⟩

theorem SourceConstructorRefines.pullback_shrLoan
    {D : DeclCtx} {Δ : LLBCA.TyVarCtx} {Γ : LLBCA.LftCtx} {G Gb : Finset Lifetime} {ε εb : LLBCA.Polarity} {a : Option LftVar} {old new : Value}
    (ih : Pullback D Δ Γ G Gb old new ε εb) :
    Pullback D Δ Γ G Gb (.shrLoan a old) (.shrLoan a new) ε εb := by
  intro initial source hw hicl hli hlb hbc hls hco hbase hold hnew
  obtain ⟨a₀, rfl⟩ := LftVar.exists_monadLift_of_closed hbc.1
  obtain ⟨ζ, hc, hv, ht⟩ := ih hw hicl hli hlb.unfoldStep.2 hbc.2 hls hco
    (.transRule hbase (.shrLoanLeft rfl rfl (.refl rfl))) hold
    (.transRule hnew (.shrLoanLeft rfl rfl (.refl rfl)))
  exact ⟨ζ, hc, hv, .shrLoanRight rfl rfl ht⟩

theorem SourceConstructorRefines.pullback_resLoanFuture
    {D : DeclCtx} {Δ : LLBCA.TyVarCtx} {Γ : LLBCA.LftCtx} {G Gb : Finset Lifetime} {ε εb : LLBCA.Polarity} {a : Option LftVar} {p c old new : Value}
    (hD : D.WellFormed) (hG : SourceConstructorRefines.PullbackPol D Δ Γ G Gb ε εb) (h : SourceConstructorRefines D Γ.toLftCtx old new)
    (ih : Pullback D Δ Γ G Gb old new ε εb) :
    Pullback D Δ Γ G Gb (.resLoan a p c none old) (.resLoan a p c none new) ε εb := by
  intro initial source hw hicl hli hlb hbc hls hco hbase hold hnew
  have hcb : AccessCoherentMixed D Δ Γ G (.resLoan a p c none old) ε := hco.mono (.transRule hold (hG.grow hbase))
  obtain rfl := hcb.resLoan_empty_observer_var hlb hbc.1 hG.notPos
  have hwb : (Value.resLoan none p c none old).WellFormedV D Δ.toBC :=
    ⟨hbc, (hbase.wellFormedL_iff_pol hD).mp hw.toL⟩
  have hwt := (h.resLoanFuture (a := none) (p := p) (c := c)).wellFormedV hD hwb
  obtain ⟨ζ, hc, hv, ht⟩ := ih hw hicl hli hlb.unfoldStep.2.2.2.2 hbc.2.2.2.2 hls hco
    (.transRule hbase (.of_bc_le_pol hG.notPosB ((InitialLoanPath.resLoan (α := none) (β := none) rfl .empty
      (.refl rfl)).toSharedRec hwb.2) (Ctx.Le.refl _))) hold
    (.transRule hnew (.of_bc_le_pol hG.notPos ((InitialLoanPath.resLoan (α := none) (β := none) rfl .empty
      (.refl rfl)).toSharedRec hwt.2) (Ctx.Le.refl _)))
  have hh := Value.WellFormedV.resLoan_iff.mp hwt
  exact ⟨ζ, hc, hv, .transRule
    (.mutLoanRight (α := none) rfl rfl (by rw [LLBCA.LftCtx.kill_none]; exact ht))
    (.resLoanDeadRight (α := none) (β := none) rfl rfl .empty hh.1 (hh.1.symm.trans hh.2.1))⟩

theorem SourceConstructorRefines.pullback_resBorrowCurrent
    {D : DeclCtx} {Δ : LLBCA.TyVarCtx} {Γ : LLBCA.LftCtx} {G Gb : Finset Lifetime} {ε εb : LLBCA.Polarity} {b : LftVar} {f old new : Value}
    (hD : D.WellFormed) (hG : SourceConstructorRefines.PullbackPol D Δ Γ G Gb ε εb) (ih : Pullback D Δ Γ G Gb old new ε εb) :
    Pullback D Δ Γ G Gb (.resBorrow none old (some b) f) (.resBorrow none new (some b) f) ε εb := by
  intro initial source hw hicl hli hlb hbc hls hco hbase hold hnew
  obtain ⟨b, rfl⟩ := LftVar.free_of_LC_nil hbc.2.2.1
  obtain ⟨ζ, hc, hv, ht⟩ := pullback_mutBorrow (p := f) hD hG ih hw hicl hli
    (BC.Value.AllValidLifetimes.ofUnfoldStep ⟨hlb.unfoldStep.2.1, hlb.unfoldStep.2.2.2, hlb.unfoldStep.2.2.1⟩) ⟨hbc.2.2.1, hbc.2.2.2, hbc.2.1⟩ hls hco
    (.transRule hbase (.resBorrowActivate (α := none) (β := some b) rfl rfl .empty)) hold
    (.transRule hnew (.resBorrowActivate (α := none) (β := some b) rfl rfl .empty))
  exact ⟨ζ, hc, hv, .transRule ht (.resBorrowRight (α := none) (β := some b) rfl rfl)⟩

theorem SourceConstructorRefines.pullback_tuple
    {D : DeclCtx} {Δ : LLBCA.TyVarCtx} {Γ : LLBCA.LftCtx} {G Gb : Finset Lifetime} {ε εb : LLBCA.Polarity} {vs : List Value} {i : Nat} {new : Value}
    (hD : D.WellFormed) (hG : SourceConstructorRefines.PullbackPol D Δ Γ G Gb ε εb) (hi : i < vs.length) (ih : Pullback D Δ Γ G Gb vs[i] new ε εb) :
    Pullback D Δ Γ G Gb (.tuple vs) (.tuple (vs.set i new)) ε εb := by
  intro initial source hw hicl hli hlb hbc hls hco hbase hold hnew
  apply pullback_initial_loans (base := .tuple vs)
    hD hG trivial ?_ hw hicl hli hlb hbc hls hco hbase hold hnew
  intro initial source hw hicl hli hlb hbc hls hco hbase hold hnew hm hsl hrl
  obtain ⟨is, rfl, hlen, hb⟩ := hbase.tuple_source hm hsl hrl
  have hws := (hold.wellFormedL_iff_pol hD ((hold.closed_iff_pol hD).mpr hicl)).mpr hw.toL
  have hslc : source.LCv [] := Value.ClosedIn.toLCv ((hold.closed_iff_pol hD).mpr hicl)
  obtain ⟨ss, he, hn, hs⟩ := hold.tuple_source_viewRec (hεp := hG.notPos) hws hslc
  obtain ⟨ss', he', hn', hs'⟩ := hnew.tuple_source_viewRec (hεp := hG.notPos) hws hslc
  cases Value.tuple.inj (he.symm.trans he')
  have hlenS := hs.length_eq
  have hii : i < is.length := by omega
  have his : i < ss.length := by omega
  have hslive := Value.accessHead_allLive hls
  rw [he] at hslive
  have hsc : AccessCoherentMixed D Δ Γ G (.tuple ss) ε := hco.mono hn
  have hnewi : SharedSubtypeMixed D Δ Γ G ε ss[i] new := by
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
    {D : DeclCtx} {Δ : LLBCA.TyVarCtx} {Γ : LLBCA.LftCtx} {G Gb : Finset Lifetime} {ε εb : LLBCA.Polarity} {T : String} {n : Nat}
    {args vs : List Value} {i : Nat} {new : Value}
    (hD : D.WellFormed) (hG : SourceConstructorRefines.PullbackPol D Δ Γ G Gb ε εb) (hi : i < vs.length) (ih : Pullback D Δ Γ G Gb vs[i] new ε εb) :
    Pullback D Δ Γ G Gb (.cons T n args vs) (.cons T n args (vs.set i new)) ε εb := by
  intro initial source hw hicl hli hlb hbc hls hco hbase hold hnew
  apply pullback_initial_loans (base := .cons T n args vs)
    hD hG trivial ?_ hw hicl hli hlb hbc hls hco hbase hold hnew
  intro initial source hw hicl hli hlb hbc hls hco hbase hold hnew hm hsl hrl
  have finish {is iargs : List Value}
      (hcinit : ConstructorRefines D initial (.cons T n iargs is))
      (hforward : SharedSubtype D Δ.toBC Γ.toLftCtx initial (.cons T n iargs is))
      (hbackward : SharedSubtypeMixed D Δ Γ Gb εb (.cons T n iargs is) initial)
      (hlin : (Value.cons T n iargs is).AllValidLifetimes Γ.toLftCtx) :
      ∃ ζ, SourceConstructorRefines D Γ.toLftCtx initial ζ ∧ SharedSubtypeMixed D Δ Γ G ε source ζ ∧
        SharedSubtypeMixed D Δ Γ Gb εb ζ (.cons T n args (vs.set i new)) := by
    have hwin := hcinit.wellFormedV hD hw
    have hicl' := ((hcinit.sharedSubtypeRec (Γ := Γ.toLftCtx) hD hw).closed_iff hD).mpr hicl
    have hbase' := SharedSubtypeMixed.transRule hbackward hbase
    have hold' := SharedSubtypeMixed.transRule hold (.of_bc_le_pol hG.notPos hforward (Ctx.Le.refl _))
    obtain ⟨_, _, hbargs, hbfields⟩ := hbase'.cons_components (hεp := hG.notPosB) hD hwin.toL hicl'
    have hws := (hold.wellFormedL_iff_pol hD ((hold.closed_iff_pol hD).mpr hicl)).mpr hw.toL
    have hscl : source.Closed := (hold.closed_iff_pol hD).mpr hicl
    obtain ⟨sargs, ss, hsf, hsb, hslive⟩ :=
      hold'.coherent_cons_viewRec hD hws hscl hls hco hlin (hεp := hG.notPos)
    have hswn := (hsf.wellFormedL_iff_pol hD hscl).mp hws
    have hswcl := (hsf.closed_iff_pol hD).mp hscl
    obtain ⟨_, _, hsargs, hsfields⟩ :=
      (SharedSubtypeMixed.transRule hsb hold').cons_components (hεp := hG.notPos) hD hswn hswcl
    obtain ⟨_, _, hnargs, hnfields⟩ :=
      (SharedSubtypeMixed.transRule hsb hnew).cons_components (hεp := hG.notPos) hD hswn hswcl
    have hlenI := hbfields.length_eq
    have hlenS := hsfields.length_eq
    have hii : i < is.length := by omega
    have his : i < ss.length := by omega
    have hsc : AccessCoherentMixed D Δ Γ G (.cons T n sargs ss) ε := hco.mono hsf
    have hn : SharedSubtypeMixed D Δ Γ G ε ss[i] new := by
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
  rcases hbase.pkill.toKill.cons_source_head hm hsl with hadt | hcons | hreserved
  · obtain ⟨U, as, ts, rfl⟩ := hadt
    obtain ⟨as, rfl⟩ := LftVar.exists_map_ofOpt_of_closed hicl.1
    obtain ⟨rfl, Td, hT, hone, rfl, hargs, hfields⟩ :=
      hbase.folded_cons_components (hεp := hG.notPosB) hD hw.toL hicl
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
    exact finish (.fold hT (by omega)) hforward (.of_bc_le_pol hG.notPosB hbackward (Ctx.Le.refl _)) (hvalid Γ.toLftCtx hli)
  · obtain ⟨U, k, ts, fs, rfl⟩ := hcons
    obtain ⟨rfl, rfl, hargs, hfields⟩ := hbase.cons_components (hεp := hG.notPosB) hD hw.toL hicl
    exact finish (.refl D _) (.refl rfl) (.refl rfl) hli
  · obtain ⟨α, p, c, β, f, he⟩ := hreserved
    exact (hrl α p c β f he).elim

theorem SourceConstructorRefines.pullback
    {D : DeclCtx} {Δ : LLBCA.TyVarCtx} {Γ : LLBCA.LftCtx} {G Gb : Finset Lifetime} {ε εb : LLBCA.Polarity} {base target : Value}
    (hD : D.WellFormed) (hG : SourceConstructorRefines.PullbackPol D Δ Γ G Gb ε εb) (h : SourceConstructorRefines D Γ.toLftCtx base target) :
    Pullback D Δ Γ G Gb base target ε εb := by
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
  | trans h₀ h₁ ih₀ ih₁ => exact pullback_trans hD hG h₀ h₁ ih₀ ih₁

end BorrowCheck.BC

namespace BorrowCheck.LLBCA

/-- The values whose shared core bounds their views at `±Γ` (proof-only, RC-18): the leaves
    whose views are comparisons of their stored types. A mutable borrow is not among them: the
    promise premise of its views is read at `∘`. -/
def Value.PmCore : Value → Prop
  | .shrBorrow _ _ _ _ _ => True
  | .resBorrow _ _ _ _ _ _ _ _ _ _ => True
  | .cyclicResBorrow _ _ _ _ _ _ _ _ => True
  | .cyclicMutLoan _ _ _ _ _ _ => True
  | _ => False

/-- **The shared core of a `PmCore` value lies below its views at `±Γ_b`**, read in a context
    `Γ` obtained from the protection context `Γ_b` by killing lifetimes (RC-18). -/
theorem SharedSubtypeVTP.pmCore_le {D : BC.DeclCtx} {Δ : TyVarCtx}
    {Γ_b Γ : LLBCA.LftCtx} {v : Value} {τ : BC.Value} (h : SharedSubtypeVTP Γ_b D Δ Γ v τ)
    (hD : D.WellFormed) :
    ∀ {Α : BC.LftSet} {allow : Bool}, v.PmCore → v.WellFormed D Δ Γ_b Α allow →
      BC.Ctx.Le Γ_b.toLftCtx Γ.toLftCtx → GhostsShrink Γ_b Γ →
      SharedSubtypeGhostPol D Δ Γ (.pm Γ_b) (v.sharedCore D) τ := by
  induction h with
  | shrBorrow hv ht hα hs =>
      intro Α allow hn hw hΓ hK
      subst hv ht
      simp only [Value.sharedCore]
      exact .shrBorrow rfl rfl hα hs
  | resBorrow hv hα hβ hm hf hs =>
      intro Α allow hn hw hΓ hK
      subst hv
      simp only [Value.sharedCore]
      have hp := (hw.2.2.2.2.1.mem_subtypePm hm).toSharedRecPol hD hw.2.2.2.2.2.2.2.1.toL
      have hp' : SharedSubtypeGhostPol D Δ _ (.pm Γ_b) _ _ :=
        SharedSubtypeGhostPol.transport_pm hp hΓ hK.2 hK.1 ProtT.refl_sub
      exact .transRule (.resBorrow rfl rfl hα hβ hp' hf) hs
  | cyclicResBorrow hv ht hβ hm hf hs =>
      intro Α allow hn hw hΓ hK
      subst hv ht
      simp only [Value.sharedCore]
      have hp := (hw.2.2.2.2.1.mem_subtypePm hm).toSharedRecPol hD hw.2.2.2.2.2.2.1.toL
      have hp' : SharedSubtypeGhostPol D Δ _ (.pm Γ_b) _ _ :=
        SharedSubtypeGhostPol.transport_pm hp hΓ hK.2 hK.1 ProtT.refl_sub
      exact .mutBorrow rfl rfl hβ hf (.transRule hp' hs)
  | cyclicMutLoan hv hm hs =>
      intro Α allow hn hw hΓ hK
      subst hv
      simp only [Value.sharedCore]
      have hf := (hw.2.2.1.mem_subtypePm hm).toSharedRecPol hD hw.2.2.2.1.toL
      have hf' : SharedSubtypeGhostPol D Δ _ (.pm Γ_b) _ _ :=
        SharedSubtypeGhostPol.transport_pm hf hΓ hK.2 hK.1 ProtT.refl_sub
      exact .transRule (.mutLoanRight rfl rfl (hf'.kill_mono_pm _)) hs
  | mutLoanRight ht hs ih =>
      intro Α allow hn hw hΓ hK
      subst ht
      exact .mutLoanRight rfl rfl (SharedSubtypeMixed.transport_polG (ih hn hw (by
          rw [LftCtx.toLftCtx_kill]; exact hΓ.trans (BC.Ctx.Le.kill_self _ _)) (hK.kill _))
        (BC.Ctx.Le.refl _) (KillSub.of_le_sub (BC.Ctx.Le.refl _) (LftCtx.ghosts_kill_sub _ _))
        ⟨Γ_b, rfl, ProtT.refl_sub, fun x hx => Finset.mem_union_right _
          (BC.LftCtx.live_sub_lifetimes _ _ (Γ_b.ghostsLive (hK.1 hx)))⟩)
  | shrLoanRight ht hs ih =>
      intro Α allow hn hw hΓ hK
      subst ht
      exact .shrLoanRight rfl rfl (ih hn hw hΓ hK)
  | resLoanDeadRight ht hd hp hf hi ih =>
      intro Α allow hn hw hΓ hK
      subst ht
      exact .transRule (ih hn hw hΓ hK) (.resLoanDeadRight rfl rfl hd hp hf)
  | resBorrowRight ht hi ih =>
      intro Α allow hn hw hΓ hK
      subst ht
      exact .transRule (ih hn hw hΓ hK)
        (.transRule (.resBorrowRight rfl rfl)
          (.resBorrow rfl rfl (.deadLe .empty) (.refl rfl) (.refl rfl) (.refl rfl)))
  | bot ht hc =>
      intro Α allow hn hw hΓ hK
      subst ht
      exact .bot rfl rfl ((Value.sharedCore_compat_toBC hD hw).trans hc)
  | lit hv | var hv | tuple hv | mutBorrow hv | cyclicMutBorrow hv | deadMutBorrow hv
  | deadShrBorrow hv | mutLoan hv | virtualMutLoan hv | fakeMutLoan hv
  | virtualMutLoanSkip hv | fakeMutLoanSkip hv | shrLoan hv | box hv | botBot hv | botEnter hv
  | adt hv | cons hv | shrLoanLeft hv | fnPtr hv | resLoan hv | cyclicResLoan hv
  | activatedResLoan hv | activatedResBorrow hv | activatedResLoanSkip hv
  | activatedResBorrowSkip hv | symbolicElim hv | symbolicSubtype hv | ifThenElseTrue hv
  | ifThenElseFalse hv =>
      intro Α allow hn
      subst hv
      exact hn.elim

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
      SharedSubtypeGhostPol D Δ Γ (.pm Γ) view future := by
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

/-- The base side of the value-level pullback (proof-only): `Gb ⊆ Γ.ghosts`, the polarity `εb`
    of the base comparison is not `+`, and its comparisons are comparisons of views, at `±Γ`
    (RC-18). The two instances are BC's (`Gb = ∅`, `∘`) and the views' (`Gb = Γ.ghosts`, `±Γ`). -/
structure PullbackBase (D : BC.DeclCtx) (Δ : TyVarCtx) (Γ : LLBCA.LftCtx) (Gb : Finset Lifetime)
    (εb : Polarity) : Prop where
  sub : Gb ⊆ Γ.ghosts
  notPos : ∀ Γ_b, εb ≠ .pos Γ_b
  grow : ∀ {x y : BC.Value}, SharedSubtypeMixed D Δ Γ Gb εb x y →
    SharedSubtypeGhostPol D Δ Γ (.pm Γ) x y

/-- The value-level pullback of a source-constructor refinement `base → target`: every
    value read in `Ω` whose shared views are `initial ⊑_Gb base` and `target` has a shared
    view refining `initial` and bounding `target`. Unlike `BC.SourceConstructorRefines.Pullback`,
    the two views keep their common origin, the value itself, so the function pointers it
    holds are compared through their own pins (R5). -/
def SourceConstructorPullbackVT (D : BC.DeclCtx) (Δ : TyVarCtx) (Γ : LLBCA.LftCtx) (Ω : Env)
    (Gb : Finset Lifetime) (εb : Polarity) (base target : BC.Value) : Prop :=
  ∀ {pre : Path} {v : Value} {initial : BC.Value}, EnvRead Ω pre v →
    initial.WellFormedV D Δ.toBC → initial.AllValidLifetimes Γ →
    base.AllValidLifetimes Γ → base.Closed →
    SharedSubtypeMixed D Δ Γ Gb εb initial base →
    SharedSubtypeVT D Δ Γ v initial → SharedSubtypeVT D Δ Γ v target →
    ∃ ζ, BC.SourceConstructorRefines D Γ initial ζ ∧
      SharedSubtypeVT D Δ Γ v ζ ∧ SharedSubtypeMixed D Δ Γ Gb εb ζ target

/-- At a `PmCore` value, the shared core is a common all-valid lower bound of both views at
    `±Γ`, and the type-level pullback applies to it. -/
private theorem pullbackVT_pmCore
    {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : LLBCA.LftCtx} {Gb : Finset Lifetime} {εb : Polarity} {Ω : Env}
    {pre : Path} {v : Value} {initial base target : BC.Value}
    (hwf : Env.WellFormedAndLive D Δ Γ Ω) (hacyc : Ω.BorrowDepAcyclic) (hG : PullbackBase D Δ Γ Gb εb)
    (hctor : BC.SourceConstructorRefines D Γ base target)
    (hr : EnvRead Ω pre v) (hn : v.PmCore)
    (hw : initial.WellFormedV D Δ.toBC) (hli : initial.AllValidLifetimes Γ)
    (hlb : base.AllValidLifetimes Γ) (hbc : base.Closed)
    (hbase : SharedSubtypeMixed D Δ Γ Gb εb initial base)
    (hold : SharedSubtypeVT D Δ Γ v initial) (hnew : SharedSubtypeVT D Δ Γ v target) :
    ∃ ζ, BC.SourceConstructorRefines D Γ initial ζ ∧
      SharedSubtypeVT D Δ Γ v ζ ∧ SharedSubtypeMixed D Δ Γ Gb εb ζ target := by
  have hD := hwf.declsWf
  have hvw := Env.wellFormed_read_at hwf.bindingsWf hr
  have hσ := v.sharedCore_shared D Δ Γ hvw
  have hicl : initial.Closed := SharedSubtypeVTP.closed hD hvw hold
  have hK : GhostsShrink Γ Γ := ⟨subset_rfl, GhostsDropDead.of_sub subset_rfl⟩
  have hpol : BC.SourceConstructorRefines.PullbackPol D Δ Γ Γ.ghosts Gb (.pm Γ) εb :=
    ⟨hG.sub, (fun _ h => nomatch h), hG.notPos, hG.grow⟩
  obtain ⟨ζ, hc, hs, ht⟩ := hctor.pullback hD hpol hw hicl hli hlb hbc
    (Value.sharedCore_allLive (hwf.allLive_of_envRead hr))
    (AccessCoherentPm.toMixed (hwf.accessCoherentGhost hacyc hr hσ)) hbase
    (hold.pmCore_le hD hn hvw (BC.Ctx.Le.refl _) hK)
    (hnew.pmCore_le hD hn hvw (BC.Ctx.Le.refl _) hK)
  exact ⟨ζ, hc, hσ.transGhost hD hvw hs, ht⟩

private theorem pullbackVT_legacy
    {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : LLBCA.LftCtx} {Gb : Finset Lifetime} {εb : Polarity} {Ω : Env}
    {base target : BC.Value}
    (hwf : Env.WellFormedAndLive D Δ Γ Ω) (hG : PullbackBase D Δ Γ Gb εb)
    (h : BC.ConstructorRefines D base target) :
    SourceConstructorPullbackVT D Δ Γ Ω Gb εb base target := by
  intro pre v initial hr hw hli hlb hbc hbase hold hnew
  obtain ⟨ζ, hc, hv, ht⟩ :=
    SharedSubtypeVT.constructor_pullback_mixed hwf hr hG.sub hw hli hlb hbc hbase h hold hnew
      hG.notPos hG.grow
  exact ⟨ζ, .legacy hc, hv, ht⟩

private theorem pullbackVT_trans
    {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : LLBCA.LftCtx} {Gb : Finset Lifetime} {εb : Polarity} {Ω : Env}
    {base middle target : BC.Value}
    (hwf : Env.WellFormedAndLive D Δ Γ Ω)
    (h₀ : BC.SourceConstructorRefines D Γ base middle)
    (h₁ : BC.SourceConstructorRefines D Γ middle target)
    (ih₀ : SourceConstructorPullbackVT D Δ Γ Ω Gb εb base middle)
    (ih₁ : SourceConstructorPullbackVT D Δ Γ Ω Gb εb middle target) :
    SourceConstructorPullbackVT D Δ Γ Ω Gb εb base target := by
  intro pre v initial hr hw hli hlb hbc hbase hold hnew
  have hD := hwf.declsWf
  have hvw := Env.wellFormed_read_at hwf.bindingsWf hr
  have hwb : base.WellFormedV D Δ.toBC := ⟨hbc, (hbase.pkill.wellFormedL_iff hD).mp hw.toL⟩
  have hwm := h₀.wellFormedV hD hwb
  have hlm := (h₀.initial_supportRec hD hwb).1 Γ.toLftCtx hlb
  obtain ⟨ζ₀, hc₀, hs₀, ht₀⟩ := ih₀ hr hw hli hlb hbc hbase hold
    (SharedSubtypeVTP.trans hD hvw hnew (h₁.sharedSubtypeRec hD hwm))
  have hw₀ := hc₀.wellFormedV hD hw
  have hl₀ := (hc₀.initial_supportRec hD hw).1 Γ.toLftCtx hli
  obtain ⟨ζ₁, hc₁, hs₁, ht₁⟩ := ih₁ hr hw₀ hl₀ hlm hwm.1 ht₀ hs₀ hnew
  exact ⟨ζ₁, .trans hc₀ hc₁, hs₁, ht₁⟩

private theorem pullbackVT_mutLoan
    {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : LLBCA.LftCtx} {Gb : Finset Lifetime} {εb : Polarity} {Ω : Env}
    {old new : BC.Value}
    (hwf : Env.WellFormedAndLive D Δ Γ Ω) (ih : SourceConstructorPullbackVT D Δ Γ Ω Gb εb old new) :
    SourceConstructorPullbackVT D Δ Γ Ω Gb εb (.mutLoan none old) (.mutLoan none new) := by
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
    {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : LLBCA.LftCtx} {Gb : Finset Lifetime} {εb : Polarity} {Ω : Env}
    {a : Option BC.LftVar} {old new : BC.Value}
    (hwf : Env.WellFormedAndLive D Δ Γ Ω) (ih : SourceConstructorPullbackVT D Δ Γ Ω Gb εb old new) :
    SourceConstructorPullbackVT D Δ Γ Ω Gb εb (.shrLoan a old) (.shrLoan a new) := by
  intro pre v initial hr hw hli hlb hbc hbase hold hnew
  have hD := hwf.declsWf
  have hvw := Env.wellFormed_read_at hwf.bindingsWf hr
  obtain ⟨a₀, rfl⟩ := BC.LftVar.exists_monadLift_of_closed hbc.1
  obtain ⟨ζ, hc, hv, ht⟩ := ih hr hw hli hlb.unfoldStep.2 hbc.2
    (.transRule hbase (.shrLoanLeft rfl rfl (.refl rfl))) hold
    (SharedSubtypeVTP.trans hD hvw hnew (BC.SharedSubtype.shrLoanLeft rfl rfl (.refl rfl)))
  exact ⟨ζ, hc, hv, .shrLoanRight rfl rfl ht⟩

private theorem pullbackVT_resLoanFuture
    {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : LLBCA.LftCtx} {Gb : Finset Lifetime} {εb : Polarity} {Ω : Env}
    {a : Option BC.LftVar} {p c old new : BC.Value}
    (hwf : Env.WellFormedAndLive D Δ Γ Ω) (hacyc : Ω.BorrowDepAcyclic) (hG : PullbackBase D Δ Γ Gb εb)
    (h : BC.SourceConstructorRefines D Γ old new)
    (ih : SourceConstructorPullbackVT D Δ Γ Ω Gb εb old new) :
    SourceConstructorPullbackVT D Δ Γ Ω Gb εb (.resLoan a p c none old) (.resLoan a p c none new) := by
  intro pre v initial hr hw hli hlb hbc hbase hold hnew
  have hD := hwf.declsWf
  have hvw := Env.wellFormed_read_at hwf.bindingsWf hr
  have hcb : AccessCoherentPm D Δ Γ (.resLoan a p c none old) :=
    AccessCoherentPm.mono (hwf.accessCoherentGhost hacyc hr hold) (hG.grow hbase)
  obtain rfl := hcb.resLoan_empty_observer_var hlb hbc.1
  have hwb : (BC.Value.resLoan none p c none old).WellFormedV D Δ.toBC :=
    ⟨hbc, (hbase.pkill.wellFormedL_iff hD).mp hw.toL⟩
  have hwt := (h.resLoanFuture (a := none) (p := p) (c := c)).wellFormedV hD hwb
  obtain ⟨ζ, hc, hv, ht⟩ := ih hr hw hli hlb.unfoldStep.2.2.2.2 hbc.2.2.2.2
    (.transRule hbase (.of_bc_le_pol hG.notPos ((BC.InitialLoanPath.resLoan (α := none)
      (β := none) rfl .empty (.refl rfl)).toSharedRec hwb.2) (BC.Ctx.Le.refl _))) hold
    (SharedSubtypeVTP.trans hD hvw hnew ((BC.InitialLoanPath.resLoan (α := none) (β := none) rfl
      .empty (.refl rfl)).toSharedRec hwt.2))
  have hh := BC.Value.WellFormedV.resLoan_iff.mp hwt
  exact ⟨ζ, hc, hv, .transRule
    (.mutLoanRight (α := none) rfl rfl (by rw [LLBCA.LftCtx.kill_none]; exact ht))
    (.resLoanDeadRight (α := none) (β := none) rfl rfl .empty hh.1 (hh.1.symm.trans hh.2.1))⟩

/-- The common reductions of the value-level pullback at a constructor-headed base: `PmCore` values
    (`pullbackVT_pmCore`), loans of the initial view, and the
    transparent runtime wrappers of the value. The remaining structural cases are `direct`. -/
private theorem pullbackVT_prelude
    {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : LLBCA.LftCtx} {Gb : Finset Lifetime} {εb : Polarity} {Ω : Env}
    {base target : BC.Value} {pre : Path} {v : Value} {initial : BC.Value}
    (hwf : Env.WellFormedAndLive D Δ Γ Ω) (hacyc : Ω.BorrowDepAcyclic) (hG : PullbackBase D Δ Γ Gb εb)
    (hhead : base.ConstructorHead) (hctor : BC.SourceConstructorRefines D Γ base target)
    (direct : ∀ {pre : Path} {v : Value} {initial : BC.Value}, EnvRead Ω pre v →
      initial.WellFormedV D Δ.toBC → initial.AllValidLifetimes Γ →
      base.AllValidLifetimes Γ → base.Closed →
      SharedSubtypeMixed D Δ Γ Gb εb initial base →
      SharedSubtypeVT D Δ Γ v initial → SharedSubtypeVT D Δ Γ v target →
      ¬ v.PmCore → initial.ConstructorHead → target.ConstructorHead →
      (∀ e child, v.preparationChild ≠ some (e, child)) →
      (∀ vis ℓ A α future suffix, v ≠ .cyclicMutLoan vis ℓ A α future suffix) →
      (∀ α p c β f child, v ≠ .activatedResLoan α p c β f child) →
      (∀ α p β f child, v ≠ .activatedResBorrow α p β f child) →
      (¬ ∃ s b child other₀ other, v = .ifThenElse s b child other₀ other) →
      (∀ α c, initial ≠ .mutLoan α c) → (∀ α c, initial ≠ .shrLoan α c) →
      (∀ α p c β f, initial ≠ .resLoan α p c β f) →
      ∃ ζ, BC.SourceConstructorRefines D Γ initial ζ ∧
        SharedSubtypeVT D Δ Γ v ζ ∧ SharedSubtypeMixed D Δ Γ Gb εb ζ target)
    (hr : EnvRead Ω pre v)
    (hw : initial.WellFormedV D Δ.toBC) (hli : initial.AllValidLifetimes Γ)
    (hlb : base.AllValidLifetimes Γ) (hbc : base.Closed)
    (hbase : SharedSubtypeMixed D Δ Γ Gb εb initial base)
    (hold : SharedSubtypeVT D Δ Γ v initial) (hnew : SharedSubtypeVT D Δ Γ v target) :
    ∃ ζ, BC.SourceConstructorRefines D Γ initial ζ ∧
      SharedSubtypeVT D Δ Γ v ζ ∧ SharedSubtypeMixed D Δ Γ Gb εb ζ target := by
  classical
  have hD := hwf.declsWf
  have hvw := Env.wellFormed_read_at hwf.bindingsWf hr
  by_cases hn : v.PmCore
  · exact pullbackVT_pmCore hwf hacyc hG hctor hr hn hw hli hlb hbc hbase hold hnew
  have hicl : initial.Closed := SharedSubtypeVTP.closed hD hvw hold
  have hwb : base.WellFormedV D Δ.toBC := ⟨hbc, (hbase.pkill.wellFormedL_iff hD).mp hw.toL⟩
  have hlt := (hctor.initial_supportRec hD hwb).1 Γ.toLftCtx hlb
  have hheadT := (hctor.sharedSubtypeRec hD hwb).constructor_head hlt hlb hhead
  have hheadI := hbase.pkill.constructor_head hli hlb hhead
  have hconditional : ¬ ∃ s b child other₀ other, v = .ifThenElse s b child other₀ other := by
    rintro ⟨s, b, child, pin, other, rfl⟩
    exact hnew.conditional_not_constructorHead rfl hlt hheadT
  by_cases hm : ∃ α c, initial = .mutLoan α c
  · obtain ⟨α, inner, rfl⟩ := hm
    cases α with
    | some α => exact hheadI.elim
    | none =>
        have hwi := (BC.Value.WellFormedV.mutLoan_iff.mp hw).1
        have hs := SharedSubtypeVTP.trans hD hvw hold
          (BC.SharedSubtype.mutLoanDeadLeft (α := none) rfl rfl (.empty) (.refl rfl))
        obtain ⟨ζ, hc, hs, ht⟩ := pullbackVT_prelude hwf hacyc hG hhead hctor direct hr hwi
          hli.unfoldStep.2 hlb hbc
          (.transRule (.mutLoanRight (α := none) rfl rfl (.refl rfl)) hbase) hs hnew
        exact ⟨_, .mutLoan hc,
          .mutLoanRight (α := none) rfl (by rw [LLBCA.LftCtx.kill_none]; exact hs),
          .mutLoanDeadLeft (α := none) rfl rfl .empty ht⟩
  by_cases hsl : ∃ α c, initial = .shrLoan α c
  · obtain ⟨α, inner, rfl⟩ := hsl
    obtain ⟨a₀, rfl⟩ := BC.LftVar.exists_monadLift_of_closed hicl.1
    have hwi := (BC.Value.WellFormedV.shrLoan_iff.mp hw).1
    have hs := SharedSubtypeVTP.trans hD hvw hold
      (BC.SharedSubtype.shrLoanLeft rfl rfl (.refl rfl))
    obtain ⟨ζ, hc, hs, ht⟩ := pullbackVT_prelude hwf hacyc hG hhead hctor direct hr hwi
      hli.unfoldStep.2 hlb hbc (.transRule (.shrLoanRight rfl rfl (.refl rfl)) hbase) hs hnew
    exact ⟨_, .shrLoan hc, .shrLoanRight rfl hs, .shrLoanLeft rfl rfl ht⟩
  by_cases hrl : ∃ α p c β f, initial = .resLoan α p c β f
  · obtain ⟨α, p, c, β, f, rfl⟩ := hrl
    cases β with
    | some β => exact hheadI.elim
    | none =>
        obtain rfl := AccessCoherentPm.resLoan_empty_observer_var
          (hwf.accessCoherentGhost hacyc hr hold) hli hicl.1
        have hh := BC.Value.WellFormedV.resLoan_iff.mp hw
        have hforward : BC.SharedSubtype D Δ.toBC Γ f (.resLoan none p c none f) :=
          .transRule (.mutLoanRight (α := none) rfl rfl (.refl rfl))
            (.resLoanDeadRight (α := none) (β := none) rfl rfl .empty hh.1
              (hh.1.symm.trans hh.2.1))
        have hback := (BC.InitialLoanPath.resLoan (Γ := Γ) (α := none) (β := none) rfl .empty
          (.refl rfl)).toSharedRec hw.2
        have hs := SharedSubtypeVTP.trans hD hvw hold hback
        obtain ⟨ζ, hc, hv, ht⟩ := pullbackVT_prelude hwf hacyc hG hhead hctor direct hr
          hh.2.2.2.2.1 hli.unfoldStep.2.2.2.2 hlb hbc (.transRule (.of_bc_le_pol hG.notPos hforward (BC.Ctx.Le.refl _)) hbase) hs hnew
        have hζ := hc.sharedSubtypeRec (Γ := Γ.toLftCtx) hD hh.2.2.2.2.1
        have hcomp := hζ.toCompatRec hD (hv.wellFormed hD hvw)
        have hcf := (hh.1.symm.trans hh.2.1).trans hcomp.symm
        exact ⟨_, hc.resLoanFuture,
          .resLoanDeadRight (α := none) (β := none) rfl .empty hh.1 hcf
            (.mutLoanRight (α := none) rfl (by rw [LLBCA.LftCtx.kill_none]; exact hv)),
          .transRule (.resLoanActivate (α := none) (β := none) rfl rfl .empty hh.1 hcf)
            (.mutLoanDeadLeft (α := none) rfl rfl .empty ht)⟩
  by_cases hactiveL : ∃ α p c β f child, v = .activatedResLoan α p c β f child
  · obtain ⟨α, p, c, β, f, child, rfl⟩ := hactiveL
    have hs := hold.activatedResLoan_constructor hli hheadI hw.toL
    have ht := hnew.activatedResLoan_constructor hlt hheadT (hnew.wellFormed hD hvw)
    obtain ⟨ζ, hc, hs, ht⟩ := pullbackVT_prelude hwf hacyc hG hhead hctor direct
      (hr.append (.activatedResLoan rfl rfl (.base rfl rfl))) hw hli hlb hbc hbase hs ht
    exact ⟨ζ, hc, .activatedResLoanSkip rfl hs, ht⟩
  by_cases hactiveB : ∃ α p β f child, v = .activatedResBorrow α p β f child
  · obtain ⟨α, p, β, f, child, rfl⟩ := hactiveB
    have hs := hold.activatedResBorrow_constructor hli hheadI hw.toL
    have ht := hnew.activatedResBorrow_constructor hlt hheadT (hnew.wellFormed hD hvw)
    obtain ⟨ζ, hc, hs, ht⟩ := pullbackVT_prelude hwf hacyc hG hhead hctor direct
      (hr.append (.activatedResBorrow rfl rfl (.base rfl rfl))) hw hli hlb hbc hbase hs ht
    exact ⟨ζ, hc, .activatedResBorrowSkip rfl hs, ht⟩
  have hvl := hwf.allLive_of_envRead hr
  by_cases hchild : ∃ e child, v.preparationChild = some (e, child)
  · obtain ⟨e, child, hdesc⟩ := hchild
    have hs := hold.constructor_child hdesc hvw hvl hli hheadI
    have ht := hnew.constructor_child hdesc hvw hvl hlt hheadT
    have hsize := Value.preparationChild_size hdesc
    obtain ⟨ζ, hc, hs, ht⟩ := pullbackVT_prelude hwf hacyc hG hhead hctor direct
      (hr.append (Value.preparationChild_read hdesc)) hw hli hlb hbc hbase hs ht
    exact ⟨ζ, hc, hs.preparation_parent hdesc, ht⟩
  exact direct hr hw hli hlb hbc hbase hold hnew hn hheadI hheadT
    (fun e child he => hchild ⟨e, child, he⟩)
    (fun vis ℓ A α future suffix he => hn (by subst he; trivial))
    (fun α p c β f child he => hactiveL ⟨α, p, c, β, f, child, he⟩)
    (fun α p β f child he => hactiveB ⟨α, p, β, f, child, he⟩) hconditional
    (fun α c he => hm ⟨α, c, he⟩) (fun α c he => hsl ⟨α, c, he⟩)
    (fun α p c β f he => hrl ⟨α, p, c, β, f, he⟩)
termination_by sizeOf initial + sizeOf v
decreasing_by
  all_goals
    remove_invImage_assumptions
    subst_vars
    simp_wf
  all_goals omega

private theorem pullbackVT_box
    {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : LLBCA.LftCtx} {Gb : Finset Lifetime} {εb : Polarity} {Ω : Env}
    {old new : BC.Value}
    (hwf : Env.WellFormedAndLive D Δ Γ Ω) (hacyc : Ω.BorrowDepAcyclic) (hG : PullbackBase D Δ Γ Gb εb)
    (h : BC.SourceConstructorRefines D Γ old new)
    (ih : SourceConstructorPullbackVT D Δ Γ Ω Gb εb old new) :
    SourceConstructorPullbackVT D Δ Γ Ω Gb εb (.box old) (.box new) := by
  intro pre v initial hr hw hli hlb hbc hbase hold hnew
  apply pullbackVT_prelude (base := .box old) hwf hacyc hG trivial h.box ?_ hr hw hli hlb hbc hbase hold hnew
  intro pre v initial hr hw hli hlb hbc hbase hold hnew hn hheadI hheadT hnc hncy hna hnb
    hconditional hm hsl hrl
  have hD := hwf.declsWf
  have hvw := Env.wellFormed_read_at hwf.bindingsWf hr
  have hvl := hwf.allLive_of_envRead hr
  obtain ⟨i, rfl, hbi⟩ := hbase.box_source hm hsl hrl
  obtain ⟨child, rfl⟩ := hold.constructor_source hvw hvl hli hheadI hnc hncy hna hnb hconditional
  obtain ⟨ζ, hc, hs, ht⟩ := ih (hr.append (Read.derefBox rfl rfl (.base rfl rfl)))
    (BC.Value.WellFormedV.box_iff.mp hw) hli.unfoldStep hlb.unfoldStep hbc hbi
    hold.box_components hnew.box_components
  exact ⟨_, .box hc, .box rfl rfl hs, .box rfl rfl ht⟩

private theorem pullbackVT_mutBorrow
    {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : LLBCA.LftCtx} {Gb : Finset Lifetime} {εb : Polarity} {Ω : Env}
    {a : Lifetime} {q old new : BC.Value}
    (hwf : Env.WellFormedAndLive D Δ Γ Ω) (hacyc : Ω.BorrowDepAcyclic) (hG : PullbackBase D Δ Γ Gb εb)
    (h : BC.SourceConstructorRefines D Γ old new)
    (ih : SourceConstructorPullbackVT D Δ Γ Ω Gb εb old new) :
    SourceConstructorPullbackVT D Δ Γ Ω Gb εb (.mutBorrow (some a) q old)
      (.mutBorrow (some a) q new) := by
  intro pre v initial hr hw hli hlb hbc hbase hold hnew
  apply pullbackVT_prelude (base := .mutBorrow (some a) q old) hwf hacyc hG trivial
    (h.mutBorrow (a := a) (p := q)) ?_ hr hw hli hlb
    hbc hbase hold hnew
  intro pre v initial hr hw hli hlb hbc hbase hold hnew hn hheadI hheadT hnc hncy hna hnb
    hconditional hm hsl hrl
  have hD := hwf.declsWf
  have hvw := Env.wellFormed_read_at hwf.bindingsWf hr
  have hvl := hwf.allLive_of_envRead hr
  classical
  have hicl : initial.Closed := SharedSubtypeVTP.closed hD hvw hold
  by_cases hrb : ∃ α p β f, initial = .resBorrow α p β f
  · obtain ⟨α, p, β, f, rfl⟩ := hrb
    obtain ⟨a₀, rfl⟩ := BC.LftVar.exists_monadLift_of_closed hicl.1
    obtain ⟨b₁, rfl⟩ := BC.LftVar.exists_monadLift_of_closed hicl.2.2.1
    obtain ⟨hd, hβ, hf, hp⟩ := hbase.resBorrow_view (BC.LftLiveOptV_free.mp hlb.unfoldStep.1)
    rcases b₁ with _ | β
    · exact ((BC.LftDead.empty.leDead hβ).not_live
        (BC.LftLiveOptV_free.mp hlb.unfoldStep.1)).elim
    change SharedSubtypeVT D Δ Γ v (.resBorrow _ p (some (.free β)) f) at hold
    have hmutable : SharedSubtypeVT D Δ Γ v (.mutBorrow (some (.free β)) f p) := by
          cases hold with
          | symbolicElim he ht | symbolicSubtype he ht | ifThenElseTrue he ht
          | ifThenElseFalse he ht => cases ht
          | resBorrowRight ht hi =>
              injection ht with h₁ h₂ h₃ h₄
              rw [BC.LftVar.some_free_eq_monadLift] at h₃
              subst h₂ h₃ h₄
              exact hi
          | resBorrow he ha hb hm hf hs =>
              subst v
              exact (hn trivial).elim
          | cyclicMutLoan he hm hs =>
              subst v
              exact (hncy _ _ _ _ _ _ rfl).elim
          | activatedResLoanSkip he hi =>
              subst v
              exact (hna _ _ _ _ _ _ rfl).elim
          | activatedResBorrow he ht hi | activatedResBorrowSkip he hi =>
              subst v
              exact (hnb _ _ _ _ _ rfl).elim
          | virtualMutLoanSkip he hi
          | fakeMutLoanSkip he hi | botEnter he hi | shrLoanLeft he hi =>
              subst v
              exact (hnc _ _ rfl).elim
          | mutLoan he hle hm hs | virtualMutLoan he hle hm hs | cyclicResLoan he hle hm hs =>
              subst v
              exact (((hs.mutLoan_to_resBorrow_dead (BC.LftLiveOptV_free.mp hli.unfoldStep.2.1)).leDead hle).not_live hvl.1).elim
          | resLoan he hge hle hc hi hm hs =>
              subst v
              exact (((hs.resLoan_to_resBorrow_dead (BC.LftLiveOptV_free.mp hli.unfoldStep.2.1)).leDead hle).not_live hvl.2.2.1).elim
          | lit he ht => cases ht
          | var he ht | mutBorrow he ht | cyclicMutBorrow he ht | deadMutBorrow he ht
          | shrBorrow he ht | deadShrBorrow he ht | fakeMutLoan he ht | shrLoan he ht
          | cyclicResBorrow he ht | activatedResLoan he ht | box he ht | tuple he ht
          | botBot he ht | adt he ht | cons he ht => cases ht
          | fnPtr he ht => cases ht
          | resLoanDeadRight ht | bot ht | mutLoanRight ht | shrLoanRight ht => cases ht
    have hlm : (BC.Value.mutBorrow (some (.free β)) f p).AllValidLifetimes Γ :=
      BC.Value.AllValidLifetimes.ofUnfoldStep
        ⟨hli.unfoldStep.2.1, hli.unfoldStep.2.2.2, hli.unfoldStep.2.2.1⟩
    obtain ⟨ℓ, α₀, α', promise₀, promise, child, rfl⟩ | ⟨ℓ, A, α', promise₀, promise, current₀,
        current, child, rfl⟩ | ⟨ℓ, A, β₀, β', future₀, future, promise, suffix, rfl⟩ :=
      hmutable.constructor_source hvw hvl hlm trivial hnc hncy hna hnb hconditional
    · obtain ⟨hgeS, hpS, hsI⟩ := hmutable.mutBorrow_components
      obtain ⟨-, -, hsT⟩ := hnew.mutBorrow_components
      obtain ⟨ζ, hc, hv, ht⟩ := ih (hr.append (Read.derefMutBorrow rfl rfl (.base rfl rfl)))
        (BC.Value.WellFormedV.resBorrow_iff.mp hw).2.1 hli.unfoldStep.2.2.1 hlb.unfoldStep.2.2
        hbc.2.2 hp hsI hsT
      cases a₀ with
      | some α => exact (BC.LftLiveOpt.not_dead (BC.LftLiveOptV_free.mp hli.unfoldStep.1) hd).elim
      | none =>
          exact ⟨_, .resBorrowCurrent hc, .resBorrowRight (α := none) (β := some β) rfl
            (.mutBorrow rfl rfl hgeS hpS hv),
            .transRule (.resBorrowActivate (α := none) (β := some _) rfl rfl .empty)
              (.mutBorrow rfl rfl hβ hf ht)⟩
    · obtain ⟨hgeS, -, -⟩ := SharedSubtypeVT.cmb_components hmutable
      exact absurd ((hvw.2.1.leDead hgeS).leDead hβ)
        (BC.LftLiveOpt.not_dead (BC.LftLiveOptV_free.mp hlb.unfoldStep.1))
    · exact (hn trivial).elim
  have hrb : ∀ α p β f, initial ≠ .resBorrow α p β f := by simpa only [not_exists] using hrb
  obtain ⟨α, p, i, rfl, hα, hp, hb⟩ :=
    hbase.mutBorrow_source (BC.LftLiveOpt.not_dead (BC.LftLiveOptV_free.mp hlb.unfoldStep.1))
      hm hsl hrl hrb
  obtain ⟨ℓ, α₀, α', promise₀, promise, child, rfl⟩ | ⟨ℓ, A, α', promise₀, promise, current₀,
      current, child, rfl⟩ | ⟨ℓ, A, β₀, β', future₀, future, promise, suffix, rfl⟩ :=
    hold.constructor_source hvw hvl hli hheadI hnc hncy hna hnb hconditional
  · obtain ⟨hgeS, hpS, hsI⟩ := hold.mutBorrow_components
    obtain ⟨-, -, hsT⟩ := hnew.mutBorrow_components
    obtain ⟨ζ, hc, hv, ht⟩ := ih (hr.append (Read.derefMutBorrow rfl rfl (.base rfl rfl)))
      (BC.Value.WellFormedV.mutBorrow_iff.mp hw).2.2.1 hli.unfoldStep.2.2 hlb.unfoldStep.2.2
      hbc.2.2 hb hsI hsT
    exact ⟨_, .mutBorrow hc, .mutBorrow rfl rfl hgeS hpS hv, .mutBorrow rfl rfl hα hp ht⟩
  · obtain ⟨hgeS, -, -⟩ := SharedSubtypeVT.cmb_components hold
    exact absurd ((hvw.2.1.leDead hgeS).leDead hα)
      (BC.LftLiveOpt.not_dead (BC.LftLiveOptV_free.mp hlb.unfoldStep.1))
  · exact (hn trivial).elim

private theorem pullbackVT_shrBorrow
    {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : LLBCA.LftCtx} {Gb : Finset Lifetime} {εb : Polarity} {Ω : Env}
    {a : Lifetime} {old new : BC.Value}
    (hwf : Env.WellFormedAndLive D Δ Γ Ω) (hacyc : Ω.BorrowDepAcyclic) (hG : PullbackBase D Δ Γ Gb εb)
    (h : BC.SourceConstructorRefines D Γ old new) :
    SourceConstructorPullbackVT D Δ Γ Ω Gb εb (.shrBorrow (some a) old) (.shrBorrow (some a) new) := by
  intro pre v initial hr hw hli hlb hbc hbase hold hnew
  apply pullbackVT_prelude (base := .shrBorrow (some a) old) hwf hacyc hG trivial
    (h.shrBorrow (a := a)) ?_ hr hw hli hlb hbc hbase
    hold hnew
  intro pre v initial hr hw hli hlb hbc hbase hold hnew hn hheadI hheadT hnc hncy hna hnb
    hconditional hm hsl hrl
  have hD := hwf.declsWf
  have hvw := Env.wellFormed_read_at hwf.bindingsWf hr
  have hvl := hwf.allLive_of_envRead hr
  obtain ⟨α, i, rfl, hα, hb⟩ :=
    hbase.shrBorrow_source (BC.LftLiveOpt.not_dead (BC.LftLiveOptV_free.mp hlb.unfoldStep.1))
      hm hsl hrl
  obtain ⟨ℓ, α₀, stored, α', current, rfl⟩ :=
    hold.constructor_source hvw hvl hli hheadI hnc hncy hna hnb hconditional
  exact (hn trivial).elim

private theorem pullbackVT_tuple
    {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : LLBCA.LftCtx} {Gb : Finset Lifetime} {εb : Polarity} {Ω : Env}
    {vs : List BC.Value} {i : Nat} {new : BC.Value}
    (hwf : Env.WellFormedAndLive D Δ Γ Ω) (hacyc : Ω.BorrowDepAcyclic) (hG : PullbackBase D Δ Γ Gb εb)
    (hi : i < vs.length) (h : BC.SourceConstructorRefines D Γ vs[i] new)
    (ih : SourceConstructorPullbackVT D Δ Γ Ω Gb εb vs[i] new) :
    SourceConstructorPullbackVT D Δ Γ Ω Gb εb (.tuple vs) (.tuple (vs.set i new)) := by
  intro pre v initial hr hw hli hlb hbc hbase hold hnew
  apply pullbackVT_prelude (base := .tuple vs) hwf hacyc hG trivial (h.tuple_at hi) ?_ hr hw hli hlb hbc hbase
    hold hnew
  intro pre v initial hr hw hli hlb hbc hbase hold hnew hn hheadI hheadT hnc hncy hna hnb
    hconditional hm hsl hrl
  have hD := hwf.declsWf
  have hvw := Env.wellFormed_read_at hwf.bindingsWf hr
  have hvl := hwf.allLive_of_envRead hr
  have hicl : initial.Closed := SharedSubtypeVTP.closed hD hvw hold
  obtain ⟨is, rfl, hlen, hb⟩ := hbase.tuple_source hm hsl hrl
  obtain ⟨values, rfl⟩ := hold.constructor_source hvw hvl hli hheadI hnc hncy hna hnb hconditional
  obtain ⟨hlenVI, hsI⟩ := hold.tuple_fields
  obtain ⟨hlenVT, hsT⟩ := hnew.tuple_fields
  have hii : i < is.length := by omega
  have hiv : i < values.length := by omega
  have hnewi : SharedSubtypeVT D Δ Γ values[i] new := by
    simpa only [List.getElem_set_self] using hsT i hiv
  obtain ⟨ζ, hc, hv, ht⟩ :=
    ih (hr.append (Read.fieldTuple rfl (List.getElem?_eq_getElem hiv) rfl (.base rfl rfl)))
      ((BC.Value.WellFormedV.tuple_iff.mp hw) _ (List.getElem_mem hii))
      (BC.Values.AllValidLifetimes.getElem hli.unfoldStep i hii)
      (BC.Values.AllValidLifetimes.getElem hlb.unfoldStep i hi)
      (BC.Values.LC_iff.mp hbc _ (List.getElem_mem hi)) (hb i hii) (hsI i hiv) hnewi
  refine ⟨_, .tuple_at hii hc, .tuple rfl rfl (by simpa using hlenVI) ?_,
    .tuple rfl rfl (by simpa using hlen) (BC.set_pairM hlen hb ht)⟩
  intro j hj
  by_cases hij : i = j
  · subst j
    simpa only [List.getElem_set_self] using hv
  · simp only [List.getElem_set, if_neg hij]
    exact hsI j hj

private theorem pullbackVT_cons
    {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : LLBCA.LftCtx} {Gb : Finset Lifetime} {εb : Polarity} {Ω : Env}
    {T : String} {n : Nat} {args vs : List BC.Value} {i : Nat} {new : BC.Value}
    (hwf : Env.WellFormedAndLive D Δ Γ Ω) (hacyc : Ω.BorrowDepAcyclic) (hG : PullbackBase D Δ Γ Gb εb)
    (hi : i < vs.length) (h : BC.SourceConstructorRefines D Γ vs[i] new)
    (ih : SourceConstructorPullbackVT D Δ Γ Ω Gb εb vs[i] new) :
    SourceConstructorPullbackVT D Δ Γ Ω Gb εb (.cons T n args vs)
      (.cons T n args (vs.set i new)) := by
  intro pre v initial hr hw hli hlb hbc hbase hold hnew
  apply pullbackVT_prelude (base := .cons T n args vs) hwf hacyc hG trivial (h.cons_at hi) ?_ hr
    hw hli hlb hbc hbase hold hnew
  intro pre v initial hr hw hli hlb hbc hbase hold hnew hn hheadI hheadT hnc hncy hna hnb
    hconditional hm hsl hrl
  have hD := hwf.declsWf
  have hvw := Env.wellFormed_read_at hwf.bindingsWf hr
  have hvl := hwf.allLive_of_envRead hr
  have hicl : initial.Closed := SharedSubtypeVTP.closed hD hvw hold
  have finish {is iargs : List BC.Value}
      (hcinit : BC.ConstructorRefines D initial (.cons T n iargs is))
      (hforward : BC.SharedSubtype D Δ.toBC Γ initial (.cons T n iargs is))
      (hbackward : SharedSubtypeMixed D Δ Γ Gb εb (.cons T n iargs is) initial)
      (hlin : (BC.Value.cons T n iargs is).AllValidLifetimes Γ) :
      ∃ ζ, BC.SourceConstructorRefines D Γ initial ζ ∧ SharedSubtypeVT D Δ Γ v ζ ∧
        SharedSubtypeMixed D Δ Γ Gb εb ζ (.cons T n args (vs.set i new)) := by
    have hwin := hcinit.wellFormedV hD hw
    have hicl' := ((hcinit.sharedSubtypeRec (Γ := Γ.toLftCtx) hD hw).closed_iff hD).mpr hicl
    have hbase' := SharedSubtypeMixed.transRule hbackward hbase
    obtain ⟨_, _, hbargs, hbfields⟩ := hbase'.cons_components (hεp := hG.notPos) hD hwin.toL hicl'
    have hold' := SharedSubtypeVTP.trans hD hvw hold hforward
    obtain ⟨cons, αv, τv, values, rfl⟩ :=
      SharedSubtypeVT.constructor_source hvw hvl hlin trivial hnc hncy hna hnb hconditional hold'
    obtain ⟨hlenArgsI, hcompI, hlenVI, hsI⟩ := hold'.cons_fields
    obtain ⟨-, -, hlenVT, hsT⟩ := hnew.cons_fields
    have hlenI := hbfields.length_eq
    have hii : i < is.length := by omega
    have hiv : i < values.length := by omega
    have hnewi : SharedSubtypeVT D Δ Γ values[i] new := by
      simpa only [List.getElem_set_self] using hsT i hiv
    obtain ⟨ζ, hc, hv, ht⟩ :=
      ih (hr.append (Read.fieldAdt rfl (List.getElem?_eq_getElem hiv) rfl (.base rfl rfl)))
        ((BC.Value.WellFormedV.cons_iff.mp hwin).2.2 _ (List.getElem_mem hii))
        (BC.Values.AllValidLifetimes.getElem hlin.unfoldStep i hii)
        (BC.Values.AllValidLifetimes.getElem hlb.unfoldStep i hi)
        (BC.Values.LC_iff.mp hbc.2 _ (List.getElem_mem hi))
        (hbfields.get (i := i) hii hi) (hsI i hiv) hnewi
    have hargsI := hbargs.length_eq
    refine ⟨_, .trans (.legacy hcinit) (.cons_at hii hc),
      .cons rfl rfl hlenArgsI hcompI (by simpa using hlenVI) ?_,
      .cons rfl rfl hargsI (fun j hj => hbargs.get hj (by omega)) (by simpa using hlenI)
        (BC.set_pairM hlenI (fun j hj => hbfields.get hj (by omega)) ht)⟩
    intro j hj
    by_cases hij : i = j
    · subst j
      simpa only [List.getElem_set_self] using hv
    · simp only [List.getElem_set, if_neg hij]
      exact hsI j hj
  rcases hbase.pkill.toKill.cons_source_head hm hsl with hadt | hcons | hreserved
  · obtain ⟨U, as, ts, rfl⟩ := hadt
    obtain ⟨as, rfl⟩ := BC.LftVar.exists_map_ofOpt_of_closed hicl.1
    obtain ⟨rfl, Td, hT, hone, rfl, hargs, hfields⟩ :=
      hbase.folded_cons_components (hεp := hG.notPos) hD hw.toL hicl
    have hlen : as.length = Td.lifetimes.length := by
      obtain ⟨⟨Td', hd, hα, hτ⟩, hts⟩ := BC.Value.WellFormedL.adt_iff.mp hw.toL
      cases hT.unique hd
      simpa only [List.length_map] using hα.symm
    have hforward : BC.SharedSubtype D Δ.toBC Γ (.adt U (as.map BC.LftVar.ofOpt) ts)
        (.cons U 0 ts (Td.fieldTypes 0 as ts)) :=
      .adtStruct rfl rfl hT hlen hone rfl (fun _ _ => .refl rfl) rfl rfl (fun _ _ => .refl rfl)
    obtain ⟨hbackward, htarget, hvalid⟩ :=
      (BC.SharedSubtype.refl rfl).constructor_common_refinement_of_subtype
        (Γ := Γ.toLftCtx) (c := 0) hD hT (by omega) hw.toL hicl
    exact finish (.fold hT (by omega)) hforward (.of_bc_le_pol hG.notPos hbackward (BC.Ctx.Le.refl _))
      (hvalid Γ.toLftCtx hli)
  · obtain ⟨U, k, ts, fs, rfl⟩ := hcons
    obtain ⟨rfl, rfl, hargs, hfields⟩ := hbase.cons_components (hεp := hG.notPos) hD hw.toL hicl
    exact finish (.refl D _) (.refl rfl) (.refl rfl) hli
  · obtain ⟨α, p, c, β, f, he⟩ := hreserved
    exact (hrl α p c β f he).elim

/-- A transparent runtime wrapper with a reserved view whose loan is live shows that view on
    its child. -/
private theorem SharedSubtypeVT.reserved_wrapper_child
    {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : LLBCA.LftCtx} {v child : Value} {a : Lifetime}
    {p c f : BC.Value} {b : Option Lifetime}
    (hvl : v.AllValidLifetimes Γ) (ha : BC.LftLive Γ a)
    (hwrap : (∃ e, v.preparationChild = some (e, child)) ∨
      (∃ α τ_p τ_c β τ_f, v = .activatedResLoan α τ_p τ_c β τ_f child) ∨
      (∃ α τ_p β τ_f, v = .activatedResBorrow α τ_p β τ_f child))
    (h : SharedSubtypeVT D Δ Γ v (.resLoan (some (.free a)) p c b f)) :
    SharedSubtypeVT D Δ Γ child (.resLoan (some (.free a)) p c b f) := by
  cases h with
  | symbolicElim he ht | symbolicSubtype he ht | ifThenElseTrue he ht
  | ifThenElseFalse he ht => cases ht
  | resLoan he hge hle hc hi hm hs =>
      subst he
      simp [Value.preparationChild] at hwrap
  | mutLoan he hle hm hs | cyclicResLoan he hle hm hs | resBorrow he _ _ hm hle hs
  | cyclicMutLoan he hm hs =>
      subst he
      simp [Value.preparationChild] at hwrap
  | virtualMutLoan he hle hm hs =>
      subst he
      exact (((SharedSubtypeMixed.live_reserved_mutLoan_dead ha hs).leDead hle).not_live
        hvl.1).elim
  | activatedResLoan he ht hd hc hs hi | resLoanDeadRight ht hd hc hs hi =>
      injection ht with h₁
      rw [BC.LftVar.some_free_eq_monadLift] at h₁
      subst h₁
      exact (hd.not_live ha).elim
  | activatedResLoanSkip he hi | activatedResBorrowSkip he hi | virtualMutLoanSkip he hi
  | fakeMutLoanSkip he hi | botEnter he hi | shrLoanLeft he hi =>
      subst he
      simp [Value.preparationChild] at hwrap
      subst hwrap
      exact hi
  | lit he ht => cases ht
  | var he ht | mutBorrow he ht | cyclicMutBorrow he ht | deadMutBorrow he ht
  | shrBorrow he ht | deadShrBorrow he ht | fakeMutLoan he ht | shrLoan he ht
  | cyclicResBorrow he ht | activatedResBorrow he ht | box he ht | tuple he ht
  | botBot he ht | adt he ht | cons he ht => cases ht
  | fnPtr he ht => cases ht
  | resBorrowRight ht | bot ht | mutLoanRight ht | shrLoanRight ht => cases ht

private theorem pullbackVT_reserved
    {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : LLBCA.LftCtx} {Gb : Finset Lifetime} {εb : Polarity} {Ω : Env}
    {a b : Lifetime} {p f old new : BC.Value} {pre : Path} {v : Value} {initial : BC.Value}
    (hwf : Env.WellFormedAndLive D Δ Γ Ω) (hacyc : Ω.BorrowDepAcyclic) (hG : PullbackBase D Δ Γ Gb εb)
    (ha : BC.LftLive Γ a) (hb : BC.LftLiveOpt Γ (some b))
    (h : BC.SourceConstructorRefines D Γ old new)
    (ih : SourceConstructorPullbackVT D Δ Γ Ω Gb εb old new)
    (hr : EnvRead Ω pre v)
    (hw : initial.WellFormedV D Δ.toBC) (hli : initial.AllValidLifetimes Γ)
    (hlb : (BC.Value.resLoan (some a) p old (some b) f).AllValidLifetimes Γ)
    (hbc : (BC.Value.resLoan (some a) p old (some b) f).Closed)
    (hbase : SharedSubtypeMixed D Δ Γ Gb εb initial (.resLoan (some a) p old (some b) f))
    (hold : SharedSubtypeVT D Δ Γ v initial)
    (hnew : SharedSubtypeVT D Δ Γ v (.resLoan (some a) p new (some b) f)) :
    ∃ ζ, BC.SourceConstructorRefines D Γ initial ζ ∧ SharedSubtypeVT D Δ Γ v ζ ∧
      SharedSubtypeMixed D Δ Γ Gb εb ζ (.resLoan (some a) p new (some b) f) := by
  classical
  have hD := hwf.declsWf
  have hvw := Env.wellFormed_read_at hwf.bindingsWf hr
  have hvl := hwf.allLive_of_envRead hr
  by_cases hn : v.PmCore
  · exact pullbackVT_pmCore hwf hacyc hG (.resLoanCurrent ha hb h) hr hn hw hli hlb hbc hbase
      hold hnew
  have hicl : initial.Closed := SharedSubtypeVTP.closed hD hvw hold
  rcases hbase.live_reserved_source (β := some b) ha with ⟨α, p₀, c₀, β, f₀, rfl⟩ | hml | hsl
  · cases β with
    | none =>
        have hαn := AccessCoherentPm.resLoan_empty_observer_var
          (hwf.accessCoherentGhost hacyc hr hold) hli hw.1.1
        cases α with
        | some α => simp at hαn
        | none =>
        have hh := BC.Value.WellFormedV.resLoan_iff.mp hw
        have backward : SharedSubtypeMixed D Δ Γ Gb εb f₀ (.resLoan none p₀ c₀ none f₀) :=
          .transRule (.mutLoanRight (α := none) rfl rfl (.refl rfl))
            (.resLoanDeadRight (α := none) (β := none) rfl rfl .empty hh.1
              (hh.1.symm.trans hh.2.1))
        have hback := (BC.InitialLoanPath.resLoan (Γ := Γ) (α := none) (β := none) rfl .empty
          (.refl rfl)).toSharedRec hw.2
        obtain ⟨ζ, hc, hs, ht⟩ := pullbackVT_reserved hwf hacyc hG ha hb h ih hr hh.2.2.2.2.1
          hli.unfoldStep.2.2.2.2 hlb hbc (.transRule backward hbase)
          (SharedSubtypeVTP.trans hD hvw hold hback) hnew
        have hζ := hc.sharedSubtypeRec (Γ := Γ.toLftCtx) hD hh.2.2.2.2.1
        have hcomp := hζ.toCompatRec hD (hs.wellFormed hD hvw)
        have hcf := (hh.1.symm.trans hh.2.1).trans hcomp.symm
        have hwrapped := hc.resLoanFuture (a := none) (p := p₀) (c := c₀)
        have hwrappedW := hwrapped.wellFormedV hD hw
        exact ⟨_, hwrapped,
          .resLoanDeadRight (α := none) (β := none) rfl .empty hh.1 hcf
            (.mutLoanRight (α := none) rfl (by rw [LLBCA.LftCtx.kill_none]; exact hs)),
          .transRule (.of_bc_le_pol hG.notPos ((BC.InitialLoanPath.resLoan (α := none)
            (β := none) rfl .empty (.refl rfl)).toSharedRec hwrappedW.2) (BC.Ctx.Le.refl _)) ht⟩
    | some β =>
        have hn' : ¬ BC.LftDead Γ (some β) :=
          BC.LftLiveOpt.not_dead (BC.LftLiveOptV_free.mp hli.unfoldStep.2.1)
        obtain ⟨hα, hβ, hp, hc₀, hf⟩ := hbase.live_reserved_current (β' := some b) ha hn'
        cases α with
        | none => exact ((BC.LftDead.empty.leDead hα).not_live ha).elim
        | some α =>
        have hαl : BC.LftLive Γ α := BC.LftLiveOptV_free.mp hli.unfoldStep.1
        change SharedSubtypeVT D Δ Γ v (.resLoan (some (.free α)) p₀ c₀ (some β) f₀) at hold
        change SharedSubtypeVT D Δ Γ v (.resLoan (some (.free a)) p new (some b) f) at hnew
        by_cases hres : ∃ res ℓ a₀ α₁ τ_p v_c vis b₀ β₁ τ_f ts,
            v = .resLoan res ℓ a₀ α₁ τ_p v_c vis b₀ β₁ τ_f ts
        · obtain ⟨res, ℓ, a₀, α₁, τ_p, v_c, vis, b₀, β₁, τ_f, ts, rfl⟩ := hres
          obtain ⟨view, hm, hge, hle, hcp, hcur, hfut⟩ := hold.pending_current (b := some β) hD hvw hvl hαl
          obtain ⟨-, -, -, -, -, hcurT, -⟩ := hnew.pending_current (b := some b) hD hvw hvl ha
          have hh := BC.Value.WellFormedV.resLoan_iff.mp hw
          obtain ⟨ζ, hc, hv, ht⟩ := ih (hr.append (.resLoan rfl rfl (.base rfl rfl))) hh.2.2.2.1
            hli.unfoldStep.2.2.2.1 hlb.unfoldStep.2.2.2.1 hbc.2.2.1 hc₀ hcur hcurT
          exact ⟨_, .resLoanCurrent hαl (BC.LftLiveOptV_free.mp hli.unfoldStep.2.1) hc,
            .resLoan rfl hge hle hcp hv hm
              (.resLoan rfl rfl (.refl rfl) (.refl rfl) (BC.Compat.refl rfl) (.refl rfl) hfut),
            .resLoan rfl rfl hα hβ hp ht hf⟩
        by_cases hwrap : ∃ child, (∃ e, v.preparationChild = some (e, child)) ∨
            (∃ α τ_p τ_c β τ_f, v = .activatedResLoan α τ_p τ_c β τ_f child) ∨
            (∃ α τ_p β τ_f, v = .activatedResBorrow α τ_p β τ_f child)
        · obtain ⟨child, hwc⟩ := hwrap
          have hs := SharedSubtypeVT.reserved_wrapper_child (b := some β) hvl hαl hwc hold
          have ht := SharedSubtypeVT.reserved_wrapper_child (b := some b) hvl ha hwc hnew
          rcases hwc with ⟨e, hdesc⟩ | ⟨α', τ_p, τ_c, β', τ_f, rfl⟩ | ⟨α', τ_p, β', τ_f, rfl⟩
          · have hsize := Value.preparationChild_size hdesc
            obtain ⟨ζ, hc, hv, ht⟩ := pullbackVT_reserved hwf hacyc hG ha hb h ih
              (hr.append (Value.preparationChild_read hdesc)) hw hli hlb hbc hbase hs ht
            exact ⟨ζ, hc, hv.preparation_parent hdesc, ht⟩
          · obtain ⟨ζ, hc, hv, ht⟩ := pullbackVT_reserved hwf hacyc hG ha hb h ih
              (hr.append (.activatedResLoan rfl rfl (.base rfl rfl))) hw hli hlb hbc hbase hs ht
            exact ⟨ζ, hc, .activatedResLoanSkip rfl hv, ht⟩
          · obtain ⟨ζ, hc, hv, ht⟩ := pullbackVT_reserved hwf hacyc hG ha hb h ih
              (hr.append (.activatedResBorrow rfl rfl (.base rfl rfl))) hw hli hlb hbc hbase hs ht
            exact ⟨ζ, hc, .activatedResBorrowSkip rfl hv, ht⟩
        exfalso
        cases hold with
        | symbolicElim he ht | symbolicSubtype he ht | ifThenElseTrue he ht
        | ifThenElseFalse he ht => cases ht
        | resLoan he hge hle hc hi hm hs =>
            exact hres ⟨_, _, _, _, _, _, _, _, _, _, _, he⟩
        | mutLoan he hle hm hs | cyclicResLoan he hle hm hs =>
            subst he
            exact ((SharedSubtypeMixed.live_reserved_mutLoan_dead (b := some β) hαl hs).leDead hle).not_live
              hvl.1
        | virtualMutLoan he hle hm hs =>
            subst he
            exact hwrap ⟨_, .inl ⟨_, rfl⟩⟩
        | resBorrow he _ _ hm hle hs | cyclicMutLoan he hm hs =>
            subst he
            exact hn trivial
        | activatedResLoan he ht hd hc hs hi | resLoanDeadRight ht hd hc hs hi =>
            injection ht with h₁
            rw [BC.LftVar.some_free_eq_monadLift] at h₁
            subst h₁
            exact hd.not_live hαl
        | activatedResLoanSkip he hi =>
            subst he
            exact hwrap ⟨_, .inr (.inl ⟨_, _, _, _, _, rfl⟩)⟩
        | activatedResBorrowSkip he hi =>
            subst he
            exact hwrap ⟨_, .inr (.inr ⟨_, _, _, _, rfl⟩)⟩
        | virtualMutLoanSkip he hi | fakeMutLoanSkip he hi | botEnter he hi | shrLoanLeft he hi =>
            subst he
            exact hwrap ⟨_, .inl ⟨_, rfl⟩⟩
        | lit he ht => cases ht
        | var he ht | mutBorrow he ht | cyclicMutBorrow he ht | deadMutBorrow he ht
        | shrBorrow he ht | deadShrBorrow he ht | fakeMutLoan he ht | shrLoan he ht
        | cyclicResBorrow he ht | activatedResBorrow he ht | box he ht | tuple he ht
        | botBot he ht | adt he ht | cons he ht => cases ht
        | fnPtr he ht => cases ht
        | resBorrowRight ht | bot ht | mutLoanRight ht | shrLoanRight ht => cases ht
  · obtain ⟨α, child, rfl⟩ := hml
    have hd : BC.LftDead Γ α := by
      by_contra hn
      have blocked : SharedReservedRoot D Δ Γ Gb false none (.tuple []) (.mutLoan α child) :=
        fun hd => (hn (by rwa [BC.LftVar.toFree?_monadLift] at hd)).elim
      have ho := SharedReservedRoot.transport hbase blocked
      rcases ho.1 with hd | ho
      · exact hd.not_live ha
      · cases ho.1
    cases α with
    | some α =>
        exact (BC.LftLiveOpt.not_dead (BC.LftLiveOptV_free.mp hli.unfoldStep.1) hd).elim
    | none =>
        obtain ⟨ζ, hc, hs, ht⟩ := pullbackVT_reserved hwf hacyc hG ha hb h ih hr
          (BC.Value.WellFormedV.mutLoan_iff.mp hw).1 hli.unfoldStep.2 hlb hbc
          (.transRule (.mutLoanRight (α := none) rfl rfl (.refl rfl)) hbase)
          (SharedSubtypeVTP.trans hD hvw hold
            (BC.SharedSubtype.mutLoanDeadLeft (α := none) rfl rfl .empty (.refl rfl))) hnew
        exact ⟨_, .mutLoan hc,
          .mutLoanRight (α := none) rfl (by rw [LLBCA.LftCtx.kill_none]; exact hs),
          .mutLoanDeadLeft (α := none) rfl rfl .empty ht⟩
  · obtain ⟨α, child, rfl⟩ := hsl
    obtain ⟨ζ, hc, hs, ht⟩ := pullbackVT_reserved hwf hacyc hG ha hb h ih hr
      (BC.Value.WellFormedV.shrLoan_iff.mp hw).1 hli.unfoldStep.2 hlb hbc
      (.transRule (.shrLoanRight rfl rfl (.refl rfl)) hbase)
      (SharedSubtypeVTP.trans hD hvw hold (BC.SharedSubtype.shrLoanLeft rfl rfl (.refl rfl))) hnew
    exact ⟨_, .shrLoan hc, .shrLoanRight rfl hs, .shrLoanLeft rfl rfl ht⟩
termination_by sizeOf initial + sizeOf v
decreasing_by
  all_goals
    remove_invImage_assumptions
    subst_vars
    simp_wf
  all_goals omega

private theorem pullbackVT_resBorrowCurrent
    {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : LLBCA.LftCtx} {Gb : Finset Lifetime} {εb : Polarity} {Ω : Env}
    {b : BC.LftVar} {f old new : BC.Value}
    (hwf : Env.WellFormedAndLive D Δ Γ Ω) (hacyc : Ω.BorrowDepAcyclic) (hG : PullbackBase D Δ Γ Gb εb)
    (h : BC.SourceConstructorRefines D Γ old new)
    (ih : SourceConstructorPullbackVT D Δ Γ Ω Gb εb old new) :
    SourceConstructorPullbackVT D Δ Γ Ω Gb εb (.resBorrow none old (some b) f)
      (.resBorrow none new (some b) f) := by
  intro pre v initial hr hw hli hlb hbc hbase hold hnew
  have hD := hwf.declsWf
  have hvw := Env.wellFormed_read_at hwf.bindingsWf hr
  obtain ⟨b, rfl⟩ := BC.LftVar.free_of_LC_nil hbc.2.2.1
  obtain ⟨ζ, hc, hv, ht⟩ := pullbackVT_mutBorrow (q := f) hwf hacyc hG h ih hr hw hli
    (BC.Value.AllValidLifetimes.ofUnfoldStep
      ⟨hlb.unfoldStep.2.1, hlb.unfoldStep.2.2.2, hlb.unfoldStep.2.2.1⟩)
    ⟨hbc.2.2.1, hbc.2.2.2, hbc.2.1⟩
    (.transRule hbase (.resBorrowActivate (α := none) (β := some b) rfl rfl .empty)) hold
    (SharedSubtypeVTP.trans hD hvw hnew
      (BC.SharedSubtype.resBorrowActivate (α := none) (β := some b) rfl rfl .empty))
  exact ⟨ζ, hc, hv, .transRule ht (.resBorrowRight (α := none) (β := some b) rfl rfl)⟩

/-- **Value-level pullback of a source-constructor refinement**, by induction on the
    refinement. The recursion follows the value along the refined path: function pointers, and
    dead or cyclic mutable borrows, are never on that path (their views have no live constructor
    head), so they are only compared through the views of `initial`, never through a common
    type-level source (R5). -/
theorem _root_.BorrowCheck.BC.SourceConstructorRefines.pullbackVT
    {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : LLBCA.LftCtx} {Gb : Finset Lifetime} {εb : Polarity} {Ω : Env}
    {base target : BC.Value}
    (hwf : Env.WellFormedAndLive D Δ Γ Ω) (hacyc : Ω.BorrowDepAcyclic) (hG : PullbackBase D Δ Γ Gb εb)
    (h : BC.SourceConstructorRefines D Γ base target) :
    SourceConstructorPullbackVT D Δ Γ Ω Gb εb base target := by
  induction h using BC.SourceConstructorRefines.shapeRec with
  | legacy h => exact pullbackVT_legacy hwf hG h
  | resLoanCurrent ha hb h ih =>
      intro pre v initial hr hw hli hlb hbc hbase hold hnew
      exact pullbackVT_reserved hwf hacyc hG ha hb h ih hr hw hli hlb hbc hbase hold hnew
  | box h ih => exact pullbackVT_box hwf hacyc hG h ih
  | mutBorrow h ih => exact pullbackVT_mutBorrow hwf hacyc hG h ih
  | shrBorrow h ih => exact pullbackVT_shrBorrow hwf hacyc hG h
  | mutLoan h ih => exact pullbackVT_mutLoan hwf ih
  | shrLoan h ih => exact pullbackVT_shrLoan hwf ih
  | tuple_at hi h ih => exact pullbackVT_tuple hwf hacyc hG hi h ih
  | cons_at hi h ih => exact pullbackVT_cons hwf hacyc hG hi h ih
  | resLoanFuture h ih => exact pullbackVT_resLoanFuture hwf hacyc hG h ih
  | resBorrowCurrent h ih => exact pullbackVT_resBorrowCurrent hwf hacyc hG h ih
  | trans h₀ h₁ ih₀ ih₁ => exact pullbackVT_trans hwf h₀ h₁ ih₀ ih₁

/-- The LLBCα pullback of a source-constructor refinement `base → target`:
    every value having shared views `initial ⊑ base` and `target` has a shared
    view refining `initial` and bounding `target` (`BC.SourceConstructorRefines.pullbackVT`).
    The base comparison and the bound are `⊢_Gb ≤ˢ` comparisons for some `Gb ⊆ Γ.ghosts`, at a
    polarity `εb` whose comparisons are views at `±Γ` (`PullbackBase`). -/
theorem SharedSubtypeVT.source_constructor_pullback_mixed
    {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : LLBCA.LftCtx} {Gb : Finset Lifetime} {εb : Polarity} {Ω : Env}
    {pre : Path} {v : Value} {initial base target : BC.Value}
    (hwf : Env.WellFormedAndLive D Δ Γ Ω) (hacyc : Ω.BorrowDepAcyclic)
    (hr : EnvRead Ω pre v) (hG : Gb ⊆ Γ.ghosts)
    (hw : initial.WellFormedV D Δ.toBC) (hli : initial.AllValidLifetimes Γ)
    (hlb : base.AllValidLifetimes Γ) (hbc : base.Closed)
    (hbase : SharedSubtypeMixed D Δ Γ Gb εb initial base)
    (hctor : BC.SourceConstructorRefines D Γ base target)
    (hold : SharedSubtypeVT D Δ Γ v initial) (hnew : SharedSubtypeVT D Δ Γ v target)
    (hεbp : ∀ Γ_b, εb ≠ .pos Γ_b)
    (hgrow : ∀ {x y : BC.Value}, SharedSubtypeMixed D Δ Γ Gb εb x y →
      SharedSubtypeGhostPol D Δ Γ (.pm Γ) x y) :
    ∃ ζ, BC.SourceConstructorRefines D Γ initial ζ ∧
      SharedSubtypeVT D Δ Γ v ζ ∧ SharedSubtypeMixed D Δ Γ Gb εb ζ target :=
  hctor.pullbackVT hwf hacyc ⟨hG, hεbp, hgrow⟩ hr hw hli hlb hbc hbase hold hnew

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
    (Finset.empty_subset _) hw hli hlb hbc (.of_bc hbase) hctor hold hnew (fun _ h => nomatch h)
    (fun h => .of_bc_pm h.toBC_empty)
  exact ⟨ζ, hc, hs, ht.toBC_empty⟩

end BorrowCheck.LLBCA


end
